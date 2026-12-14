/-
Lean's own header readers and character classes, for `oracle.rs` beside this
file. Run with plain `lean --run` (no Lake). With no argument it reads one
path per line on standard input, as a JSON string, and prints one JSON object
per path with each reader's reading; with `texts`, each JSON string is the
text itself; with `keywords`, it prints the header parser's identifier-shaped
tokens and token table; with `classes`, the character classes the native
reader ports.

A reading is `{"header": {"module", "prelude", "imports"}}`, each import
`{"name": [components], "meta", "all", "exported"}`; `{"error": message}`
when the reader refuses; or `{"unusable": reason}` when its result cannot be
projected: syntax the projection does not know (an antiquotation), or an
invariant of the projection broken. A panic of Lean's own ends the process
when the caller sets `LEAN_ABORT_ON_PANIC=1`; every line is flushed as it is
written, so the caller knows which input it was.
-/
import Lean
open Lean

/-- A name's components, outermost first. -/
def components : Name → Except String (List String)
  | .anonymous => pure []
  | .str p s => return (← components p) ++ [s]
  | .num .. => throw "a numeric name component"

def importJson (i : Import) : Except String Json := do
  let name ← components i.module
  if name.isEmpty then throw "an anonymous module name"
  return Json.mkObj [("name", toJson name), ("meta", toJson i.isMeta),
    ("all", toJson i.importAll), ("exported", toJson i.isExported)]

def headerJson (isModule prelude : Bool) (imports : Array Import) : Except String Json := do
  return Json.mkObj [("module", toJson isModule), ("prelude", toJson prelude),
    ("imports", toJson (← imports.mapM importJson))]

/-- A refusal, an unusable reading, or a header. -/
def reading : Except String (Except String Json) → Json
  | .error message => Json.mkObj [("error", toJson message)]
  | .ok (.error reason) => Json.mkObj [("unusable", toJson reason)]
  | .ok (.ok header) => Json.mkObj [("header", header)]

/-- Lake's reader: `ParseImports.main`, the core of `parseImports'`. Its
prelude decision is taken by Lake's own keyword parser at Lake's own cursor;
without `prelude`, the implicit `Init` pair Lake puts first is checked, then
dropped. -/
def lake (input : String) : Json :=
  let s₀ := ParseImports.whitespace input {}
  let s := ParseImports.main input s₀
  reading <| match s.error? with
  | some message => .error message
  | none => .ok do
    let afterModule := ParseImports.keywordCore "module" (ParseImports.setIsModule false)
      (ParseImports.setIsModule true) input s₀
    let marked := ParseImports.keywordCore "prelude" (fun _ st => { st with isModule := false })
      (fun _ st => { st with isModule := true }) input afterModule
    if marked.isModule then
      headerJson s.isModule true s.imports
    else
      let implicitInit : Array Import := #[{ module := `Init }, { module := `Init, isMeta := true }]
      if s.imports.extract 0 2 != implicitInit then
        throw "Lake's implicit Init pair is not first"
      headerJson s.isModule false (s.imports.extract 2 s.imports.size)

set_option linter.unusedVariables false in
/-- The elaborator's header as syntax this projection knows, or why not: an
antiquotation stands where `HeaderSyntax.imports` expects a header, an import
or a name, which it would answer with a panic or an anonymous name. -/
def project (header : Elab.HeaderSyntax) : Except String Json := do
  match header with
  | `(Parser.Module.header| $[module%$moduleTk]? $[prelude%$preludeTk]? $importsStx*) =>
    for command in importsStx do
      match command with
      | `(Parser.Module.import| $[public%$publicTk]? $[meta%$metaTk]? import $[all%$allTk]? $mod) =>
        if mod.getId.isAnonymous then throw "an antiquotation where a name stands"
      | _ => throw "an antiquotation where an import stands"
    headerJson moduleTk.isSome preludeTk.isSome
      (Elab.HeaderSyntax.imports header (includeInit := false))
  | _ => throw "an antiquotation where the header stands"

/-- The elaborator's reader, `Parser.parseHeader`. -/
def elaborator (input : String) : IO Json := do
  let (header, _, messages) ← Parser.parseHeader (Parser.mkInputContext input "<input>")
  if messages.hasErrors then
    let texts ← messages.toList.mapM (·.toString)
    return reading (.error (String.intercalate "; " texts))
  return reading (.ok (project header))

/-- The identifier-shaped tokens of the header parser's token table, which
the elaborator reads as keywords where a module name is expected. -/
def keywords : IO (Array String) := do
  let tokens := Parser.Module.updateTokens (Parser.getTokenTable (← mkEmptyEnvironment))
  let identifier (token : String) := (token.splitOn ".").all fun part =>
    match part.toList with
    | first :: rest => isIdFirst first && rest.all isIdRest
    | [] => false
  return ((tokens.findPrefix "").filter identifier).qsort (· < ·)

-- Whether the native reader's first-token rule holds for the token table:
-- no token holds whitespace, none continues an identifier character with a
-- dash or a slash, and none extends the two doc comment openers.
def firstTokenSafe : IO Bool := do
  let tokens := (Parser.Module.updateTokens (Parser.getTokenTable (← mkEmptyEnvironment))).findPrefix ""
  return tokens.all fun token =>
    let chars := token.toList
    !chars.any Char.isWhitespace &&
    (chars.zip chars.tail).all (fun (a, b) => !(isIdRest a && (b == '-' || b == '/'))) &&
    (!(token.startsWith "/--" || token.startsWith "/-!") || token == "/--" || token == "/-!")

/-- The maximal runs of Unicode scalars on which `p` holds, each `[first,
last]`, a run broken by the surrogates, which are no scalars. -/
def ranges (p : Char → Bool) : Json := Id.run do
  let mut out : Array Json := #[]
  let mut start : Option Nat := none
  for n in [0:0x110000] do
    let holds := n.isValidChar && p (Char.ofNat n)
    match start, holds with
    | none, true => start := some n
    | some first, false =>
      out := out.push (Json.arr #[toJson first, toJson (n - 1)])
      start := none
    | _, _ => pure ()
  if let some first := start then
    out := out.push (Json.arr #[toJson first, toJson 0x10FFFF])
  return Json.arr out

/-- Every character class the native reader ports, by Lean's own name. -/
def classes : Json :=
  Json.mkObj [
    ("isIdFirst", ranges isIdFirst),
    ("isIdRest", ranges isIdRest),
    ("isLetterLike", ranges isLetterLike),
    ("isSubScriptAlnum", ranges isSubScriptAlnum),
    ("isIdBeginEscape", ranges isIdBeginEscape),
    ("isIdEndEscape", ranges isIdEndEscape),
    ("Char.isWhitespace", ranges Char.isWhitespace),
    ("Char.isAlpha", ranges Char.isAlpha),
    ("Char.isDigit", ranges Char.isDigit),
    ("Char.isHexDigit", ranges Char.isHexDigit)]

/-- Both readings of one text, as one JSON object. -/
def readings (input : String) : IO (List (String × Json)) := do
  return [("lake", lake input), ("lean", ← elaborator input)]

def main (args : List String) : IO Unit := do
  let stdout ← IO.getStdout
  if args == ["keywords"] then
    let tokens := (Parser.Module.updateTokens (Parser.getTokenTable (← mkEmptyEnvironment))).findPrefix ""
    IO.println (Json.mkObj [("keywords", toJson (← keywords)),
      ("tokens", toJson (tokens.qsort (· < ·))),
      ("first_token_safe", toJson (← firstTokenSafe))]).compress
    return
  if args == ["classes"] then
    IO.println classes.compress
    return
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    if args == ["texts"] then
      let input ← IO.ofExcept (Json.parse line >>= fromJson? (α := String))
      stdout.putStrLn (Json.mkObj (← readings input)).compress
    else
      let path ← IO.ofExcept (Json.parse line >>= fromJson? (α := String))
      let bytes ← IO.FS.readBinFile path
      let fields ← match String.fromUTF8? bytes with
        | some input => readings input
        | none =>
          let refused := Json.mkObj [("error", toJson "not UTF-8")]
          pure [("lake", refused), ("lean", refused)]
      stdout.putStrLn (Json.mkObj (("file", toJson path) :: fields)).compress
    stdout.flush
