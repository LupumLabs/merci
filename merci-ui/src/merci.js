// merci.dev: search, tally filters, deep links, and run history over rendered
// rows. Without this script every group and row still opens by hand.
//
// A query is words separated by spaces. A row matches when it matches every
// word: `is:<token>` against the row's tokens, `in:<group>` against its
// group, anything else as a substring of its text. Matching groups open,
// others close, and a row whose match lies past its summary opens with the
// matching lines tinted.
//
// Runs: each `status.json` a project page is served with is recorded as a
// run of the current tenant, and each run shows what changed since the run
// before it. Tenants and runs live in this browser's storage for now; the
// store below is the interface a server-backed store will implement.
//
// The functions named `merci*` are pure and run under Node in the tests.

// Lowercases one code point at a time and keeps any code point whose lowercase
// has another UTF-16 length, such as U+0130, as it is. The folded text is
// then exactly as long as the original, so an offset found in one is the
// same offset in the other and every search range fits its text node.
function merciFold(text) {
  let out = "";
  for (const char of text) {
    const lower = char.toLowerCase();
    out += lower.length === char.length ? lower : char;
  }
  return out;
}

const MERCI_STATUS_SCHEMA = 1;
/** Claim standings, weakest first, as `status.json` spells them. */
const MERCI_CLAIM_ORDER = ["unsupported", "model-only", "open", "suspended", "supported"];
const MERCI_VERDICTS = [null, "pass", "open", "fail", "refused"];
const MERCI_FRESHNESS = ["current", "stale", "never-run"];
const MERCI_MAX_TEXT = 4096;
const MERCI_MAX_RUNS = 200;
const MERCI_TENANT = /^[a-z0-9][a-z0-9-]{0,39}$/;
const MERCI_PROJECT = /^[A-Za-z0-9][A-Za-z0-9._-]{0,159}$/;
const MERCI_RUN_ID = /^[0-9a-f]{64}$/;
const MERCI_HOLDS = "pass, current";

function merciText(value) {
  return typeof value === "string" && value.length > 0 && value.length <= MERCI_MAX_TEXT;
}

// What a run keeps of a status document: enough to say what changed, at a
// fraction of the size. Throws on anything that is not a status document.
function merciSnapshot(status) {
  const fail = (what) => {
    throw new Error(`not a merci status document: ${what}`);
  };
  const text = (value, what) => (merciText(value) ? value : fail(what));
  const list = (value, what) => (Array.isArray(value) ? value : fail(what));
  const record = (value, what) => (value && typeof value === "object" ? value : fail(what));
  record(status, "not an object");
  if (status.schema !== MERCI_STATUS_SCHEMA) fail(`schema ${String(status.schema)}`);
  const project = text(status.project, "project");
  if (!MERCI_PROJECT.test(project)) fail("project");
  return {
    project,
    revision: text(status.revision, "revision"),
    claims: list(status.claims, "claims").map((claim) => {
      record(claim, "claim");
      if (!MERCI_CLAIM_ORDER.includes(claim.status)) fail("claim status");
      return [text(claim.id, "claim id"), claim.status];
    }),
    evidence: list(status.evidence, "evidence").map((check) => {
      record(check, "check");
      if (!MERCI_VERDICTS.includes(check.verdict)) fail("verdict");
      if (!MERCI_FRESHNESS.includes(check.freshness)) fail("freshness");
      return [text(check.id, "check id"), check.verdict, check.freshness];
    }),
    sorry: list(status.sorry, "sorry").map((site) => {
      record(site, "sorry");
      const where = site.declaration !== undefined
        ? text(site.declaration, "declaration")
        : `${text(site.module, "module")}:${Number(site.line)}:${Number(site.column)}`;
      return `${text(site.evidence, "sorry check")} ${where}`;
    }),
    files: list(status.files, "files").map((file) => {
      record(file, "file");
      return [text(file.path, "path"), text(file.sha256, "sha256")];
    }),
  };
}

// The shape `merciSnapshot` produces, checked again on what storage returns.
function merciValidSnapshot(snapshot) {
  const rows = (value, check) => Array.isArray(value) && value.every((row) => Array.isArray(row) && check(row));
  return Boolean(snapshot) && typeof snapshot === "object" &&
    merciText(snapshot.project) && MERCI_PROJECT.test(snapshot.project) && merciText(snapshot.revision) &&
    rows(snapshot.claims, ([id, status]) => merciText(id) && MERCI_CLAIM_ORDER.includes(status)) &&
    rows(snapshot.evidence, ([id, verdict, fresh]) =>
      merciText(id) && MERCI_VERDICTS.includes(verdict) && MERCI_FRESHNESS.includes(fresh)) &&
    Array.isArray(snapshot.sorry) && snapshot.sorry.every(merciText) &&
    rows(snapshot.files, ([path, sha]) => merciText(path) && merciText(sha));
}

function merciValidRun(run) {
  return Boolean(run) && typeof run === "object" && typeof run.id === "string" && MERCI_RUN_ID.test(run.id) &&
    Number.isFinite(run.seen) && (run.source === "site" || run.source === "import") &&
    merciValidSnapshot(run.snapshot);
}

/** A check's standing as one comparable string, such as `pass, current`. */
function merciCheckState(row) {
  return row[1] === null ? row[2] : `${row[1]}, ${row[2]}`;
}

// What changed from one snapshot to the next. A claim that weakens or
// disappears, a check that stops passing, or a new sorry is a regression.
function merciDiff(before, after) {
  const rank = (status) => MERCI_CLAIM_ORDER.indexOf(status);
  const pairs = (old, now, value) => {
    const was = new Map(old.map((row) => [row[0], value(row)]));
    const is = new Map(now.map((row) => [row[0], value(row)]));
    const out = [];
    for (const [id, next] of is) {
      if (was.get(id) !== next) out.push({ id, before: was.has(id) ? was.get(id) : null, after: next });
    }
    for (const [id, prev] of was) if (!is.has(id)) out.push({ id, before: prev, after: null });
    return out.sort((x, y) => (x.id < y.id ? -1 : x.id > y.id ? 1 : 0));
  };
  const claims = pairs(before.claims, after.claims, (row) => row[1]);
  const evidence = pairs(before.evidence, after.evidence, merciCheckState);
  const files = pairs(before.files, after.files, (row) => row[1]);
  const had = new Set(before.sorry);
  const has = new Set(after.sorry);
  const sorry = {
    added: after.sorry.filter((site) => !had.has(site)),
    removed: before.sorry.filter((site) => !has.has(site)),
  };
  const revision = before.revision === after.revision ? null : { before: before.revision, after: after.revision };
  const regressed = claims.some((c) => c.after === null || (c.before !== null && rank(c.after) < rank(c.before))) ||
    evidence.some((e) => e.before === MERCI_HOLDS && e.after !== MERCI_HOLDS) ||
    sorry.added.length > 0;
  const improved = claims.some((c) => c.before !== null && c.after !== null && rank(c.after) > rank(c.before)) ||
    evidence.some((e) => e.after === MERCI_HOLDS && e.before !== MERCI_HOLDS) ||
    sorry.removed.length > 0;
  const empty = revision === null && claims.length + evidence.length + files.length +
    sorry.added.length + sorry.removed.length === 0;
  return { revision, claims, evidence, files, sorry, regressed, improved, empty };
}

// Tenants and their runs in a Storage such as localStorage. Reads tolerate a
// missing, blocked, or corrupted store and return what is valid; writes
// report failure instead of throwing. Runs are kept per tenant and project,
// oldest first, at most MERCI_MAX_RUNS; a full store keeps the newest.
function merciStore(storage) {
  const PREFIX = "merci/v1";
  const LOCAL = { id: "local", name: "This browser" };
  const read = (key) => {
    try {
      const raw = storage ? storage.getItem(key) : null;
      return raw === null ? undefined : JSON.parse(raw);
    } catch {
      return undefined;
    }
  };
  const write = (key, value) => {
    try {
      if (!storage) return false;
      storage.setItem(key, JSON.stringify(value));
      return true;
    } catch {
      return false;
    }
  };
  const runsKey = (tenant, project) => `${PREFIX}/tenants/${tenant}/projects/${project}/runs`;
  const usable = (tenant, project) => typeof tenant === "string" && MERCI_TENANT.test(tenant) &&
    typeof project === "string" && MERCI_PROJECT.test(project);

  function tenants() {
    const stored = read(`${PREFIX}/tenants`);
    const named = Array.isArray(stored)
      ? stored.filter((tenant) => tenant && typeof tenant === "object" && typeof tenant.id === "string" &&
        MERCI_TENANT.test(tenant.id) && tenant.id !== LOCAL.id &&
        typeof tenant.name === "string" && tenant.name.length > 0 && tenant.name.length <= 80)
      : [];
    return [LOCAL, ...named];
  }

  function addTenant(name) {
    const clean = String(name).trim().slice(0, 80);
    if (!clean) return null;
    const base = merciFold(clean).replace(/[^a-z0-9]+/g, "-").replace(/^-+|-+$/g, "").slice(0, 32) || "tenant";
    const all = tenants();
    const taken = new Set(all.map((tenant) => tenant.id));
    let id = base;
    for (let n = 2; taken.has(id); n += 1) id = `${base}-${n}`;
    return write(`${PREFIX}/tenants`, [...all.slice(1), { id, name: clean }]) ? id : null;
  }

  function current() {
    const id = read(`${PREFIX}/tenant`);
    return tenants().some((tenant) => tenant.id === id) ? id : LOCAL.id;
  }

  function select(id) {
    return tenants().some((tenant) => tenant.id === id) && write(`${PREFIX}/tenant`, id);
  }

  function runs(tenant, project) {
    if (!usable(tenant, project)) return [];
    const stored = read(runsKey(tenant, project));
    return Array.isArray(stored)
      ? stored.filter((run) => merciValidRun(run) && run.snapshot.project === project)
        .sort((a, b) => a.seen - b.seen)
      : [];
  }

  function add(tenant, project, run) {
    if (!usable(tenant, project) || !merciValidRun(run) || run.snapshot.project !== project) {
      return { added: false, stored: false, dropped: 0 };
    }
    const list = runs(tenant, project);
    if (list.some((item) => item.id === run.id)) return { added: false, stored: true, dropped: 0 };
    list.push(run);
    list.sort((a, b) => a.seen - b.seen);
    let kept = list.slice(Math.max(0, list.length - MERCI_MAX_RUNS));
    while (!write(runsKey(tenant, project), kept)) {
      if (kept.length <= 1) return { added: false, stored: false, dropped: 0 };
      kept = kept.slice(Math.floor(kept.length / 2));
    }
    return { added: kept.includes(run), stored: true, dropped: list.length - kept.length };
  }

  function remove(tenant, project, id) {
    const list = runs(tenant, project);
    const kept = list.filter((run) => run.id !== id);
    return kept.length < list.length && write(runsKey(tenant, project), kept);
  }

  return { tenants, addTenant, current, select, runs, add, remove };
}

// Runs one change to stored tenants or runs at a time across this browser's
// tabs: each change reads a whole list and writes it back, so two at once
// would lose one. `locks` is `navigator.locks`; without Web Locks the change
// runs directly.
function merciLocked(locks, change) {
  return locks && typeof locks.request === "function"
    ? locks.request("merci/v1", { mode: "exclusive" }, change)
    : Promise.resolve().then(change);
}

(() => {
  "use strict";
  if (typeof document === "undefined") return;
  const input = document.getElementById("q");
  if (!input) return;
  input.hidden = false;
  const found = document.getElementById("found");
  const top = document.getElementById("top");
  const marking = typeof CSS !== "undefined" && "highlights" in CSS && typeof Highlight === "function";
  const MAX_RANGES = 4000;
  let groups = [];
  let rows = [];
  let tallies = [];
  let saved = null;

  // Rows and tallies are read again whenever script adds some.
  function reindex() {
    groups = [...document.querySelectorAll(".group")];
    rows = [...document.querySelectorAll(".row")].map((el) => {
      const summary = el.tagName === "DETAILS" ? el.querySelector(":scope > summary") : el;
      return {
        el,
        group: el.closest(".group")?.id ?? "",
        tokens: new Set((el.dataset.is || "").split(" ").filter(Boolean)),
        text: merciFold(el.textContent),
        head: merciFold(summary.textContent),
      };
    });
    tallies = [...document.querySelectorAll(".tally[data-is]")];
  }

  function parse(query) {
    const words = { terms: [], tokens: [], groups: [] };
    for (const word of merciFold(query).split(/\s+/).filter(Boolean)) {
      if (word.startsWith("is:") && word.length > 3) words.tokens.push(word.slice(3));
      else if (word.startsWith("in:") && word.length > 3) words.groups.push(word.slice(3));
      else words.terms.push(word);
    }
    return words;
  }

  function matches(row, q) {
    return (q.groups.length === 0 || q.groups.includes(row.group)) &&
      q.tokens.every((token) => row.tokens.has(token)) &&
      q.terms.every((term) => row.text.includes(term));
  }

  function ranges(root, terms, out) {
    const walker = document.createTreeWalker(root, NodeFilter.SHOW_TEXT);
    for (let node = walker.nextNode(); node && out.length < MAX_RANGES; node = walker.nextNode()) {
      const text = merciFold(node.data);
      for (const term of terms) {
        for (let at = text.indexOf(term); at >= 0 && out.length < MAX_RANGES; at = text.indexOf(term, at + term.length)) {
          const range = new Range();
          range.setStart(node, at);
          range.setEnd(node, at + term.length);
          out.push(range);
        }
      }
    }
  }

  function query(tally) {
    return `in:${tally.dataset.in} is:${tally.dataset.is}`;
  }

  function recount(active) {
    for (const tally of tallies) {
      const count = rows.filter((row) => row.group === tally.dataset.in &&
        row.tokens.has(tally.dataset.is) && (!active || !row.el.hidden)).length;
      tally.querySelector("b").textContent = String(count);
      tally.querySelector(".noun").textContent = count === 1 ? tally.dataset.one : tally.dataset.many;
      tally.classList.toggle("zero", active && count === 0);
      tally.classList.toggle("on", input.value.trim() === query(tally));
    }
  }

  function apply() {
    const q = parse(input.value);
    const active = q.terms.length + q.tokens.length + q.groups.length > 0;
    if (active && !saved) {
      saved = new Map([...document.querySelectorAll("details")].map((el) => [el, el.open]));
    }
    for (const el of document.querySelectorAll(".unit.hit")) el.classList.remove("hit");
    const hits = [];
    for (const row of rows) {
      const ok = !active || matches(row, q);
      row.el.hidden = !ok;
      if (active && ok) hits.push(row);
    }
    for (const group of groups) {
      const mine = rows.filter((row) => row.group === group.id);
      const shown = mine.filter((row) => !row.el.hidden).length;
      const count = group.querySelector(":scope > summary .count");
      if (count) count.textContent = active ? `${shown} of ${mine.length}` : String(mine.length);
      group.classList.toggle("empty", active && shown === 0);
      if (active) group.open = shown > 0;
    }
    if (!active && saved) {
      for (const [el, open] of saved) if (el.isConnected) el.open = open;
      saved = null;
    }
    const marked = [];
    if (active && q.terms.length > 0) {
      for (const row of hits) {
        if (row.el.tagName === "DETAILS" && !q.terms.every((term) => row.head.includes(term))) {
          row.el.open = true;
        }
        for (const unit of row.el.querySelectorAll(".unit")) {
          const text = merciFold(unit.textContent);
          if (q.terms.some((term) => text.includes(term))) unit.classList.add("hit");
        }
        if (row.el.classList.contains("unit") && q.terms.some((term) => row.head.includes(term))) {
          row.el.classList.add("hit");
        }
        if (marking) ranges(row.el, q.terms, marked);
      }
    } else if (active && hits.length <= 3) {
      for (const row of hits) if (row.el.tagName === "DETAILS") row.el.open = true;
    }
    if (marking) CSS.highlights.set("merci", new Highlight(...marked));
    recount(active);
    found.textContent = active ? `${hits.length} ${hits.length === 1 ? "row" : "rows"}` : "";
  }

  let pending = 0;
  input.addEventListener("input", () => {
    cancelAnimationFrame(pending);
    pending = requestAnimationFrame(apply);
  });
  input.addEventListener("keydown", (event) => {
    if (event.key === "Escape") {
      input.value = "";
      apply();
      input.blur();
    }
  });
  document.addEventListener("keydown", (event) => {
    const target = event.target;
    const typing = target instanceof HTMLInputElement || target instanceof HTMLTextAreaElement ||
      target instanceof HTMLSelectElement || target.isContentEditable;
    if (event.key === "/" && !typing && !event.metaKey && !event.ctrlKey && !event.altKey) {
      event.preventDefault();
      input.focus();
      input.select();
    }
  });

  function reveal(id) {
    const el = id && document.getElementById(id);
    if (!el) return;
    if (el.hidden || el.closest("[hidden]")) {
      input.value = "";
      apply();
    }
    for (let at = el; at; at = at.parentElement) if (at.tagName === "DETAILS") at.open = true;
    el.scrollIntoView({ block: "start" });
    const line = el.tagName === "DETAILS" ? el.querySelector(":scope > summary") : el;
    line.classList.remove("flash");
    void line.offsetWidth;
    line.classList.add("flash");
  }
  function fromHash() {
    try {
      reveal(decodeURIComponent(location.hash.slice(1)));
    } catch {
      // A malformed hash names nothing.
    }
  }
  window.addEventListener("hashchange", fromHash);
  document.addEventListener("click", (event) => {
    const tally = event.target.closest?.(".tally[data-is]");
    if (tally) {
      event.preventDefault();
      input.value = input.value.trim() === query(tally) ? "" : query(tally);
      apply();
      const group = document.getElementById(tally.dataset.in);
      if (group && input.value) group.scrollIntoView({ block: "start" });
      return;
    }
    const link = event.target.closest?.("a[href^='#']");
    if (link && link.getAttribute("href") === location.hash) {
      event.preventDefault();
      fromHash();
    }
    const hash = event.target.closest?.(".hash[data-full]");
    if (hash && navigator.clipboard) {
      navigator.clipboard.writeText(hash.dataset.full).then(
        () => { found.textContent = "copied"; setTimeout(() => { if (found.textContent === "copied") apply(); }, 1200); },
        () => {},
      );
    }
  });

  // Rows land below the sticky header when scrolled to.
  const offset = () => document.documentElement.style.setProperty("--top", `${top.offsetHeight + 8}px`);
  offset();
  if (typeof ResizeObserver === "function") new ResizeObserver(offset).observe(top);

  reindex();
  recount(false);
  fromHash();

  // Every value shown here came from storage or an imported file, so it is
  // set as text, never parsed as markup.
  function el(tag, attributes = {}, ...children) {
    const node = document.createElement(tag);
    for (const [name, value] of Object.entries(attributes)) {
      if (value !== undefined && value !== null && value !== false) node.setAttribute(name, value === true ? "" : value);
    }
    for (const child of children.flat()) {
      if (child !== null && child !== undefined) node.append(child);
    }
    return node;
  }

  const MARKS = { supported: "holds", suspended: "pending", open: "gap", "model-only": "partial", unsupported: "fails" };
  const mark = (status) => el("span", { class: `mark m-${MARKS[status] ?? "pending"}`, "aria-hidden": "true" });
  const standing = (status) => (status === null
    ? el("span", { class: "none" }, "absent")
    : el("span", { class: "brief" }, mark(status), status.replace("-", " ")));
  const when = (ms) => {
    const date = new Date(ms);
    const two = (n) => String(n).padStart(2, "0");
    return `${date.getFullYear()}-${two(date.getMonth() + 1)}-${two(date.getDate())} ${two(date.getHours())}:${two(date.getMinutes())}`;
  };
  const plural = (n, one, many) => `${n} ${n === 1 ? one : many}`;

  async function digest(text) {
    const bytes = await crypto.subtle.digest("SHA-256", new TextEncoder().encode(text));
    return [...new Uint8Array(bytes)].map((byte) => byte.toString(16).padStart(2, "0")).join("");
  }

  function storage() {
    try {
      return window.localStorage;
    } catch {
      return null;
    }
  }

  // `expected` is the digest of the status document this page was built
  // with; only that exact document is recorded as this build's run.
  async function runs(project, expected) {
    if (!MERCI_PROJECT.test(project)) return;
    const store = merciStore(storage());
    const locks = typeof navigator !== "undefined" ? navigator.locks : undefined;
    // The tenant this page shows and acts for. Another tab choosing another
    // tenant changes what new pages open with, never this one.
    let active = store.current();
    const tenantOf = () => (store.tenants().some((item) => item.id === active) ? active : "local");
    const hashing = typeof crypto !== "undefined" && crypto.subtle;
    const note = el("span", { class: "note", role: "status" });
    const say = (text) => { note.textContent = text; };

    const picker = el("select", { "aria-label": "Tenant" });
    const name = el("input", { type: "text", maxlength: "80", placeholder: "Tenant name", "aria-label": "Tenant name" });
    const create = el("form", { class: "inline", hidden: true }, name,
      el("button", { type: "submit" }, "Create"),
      el("button", { type: "button", class: "quiet", "data-cancel": "" }, "Cancel"));
    const open = el("button", { type: "button" }, "New tenant");
    const files = el("input", { type: "file", accept: ".json,application/json", multiple: true });
    const bar = el("div", { class: "runbar" },
      el("label", { class: "field" }, el("span", { class: "k" }, "tenant"), picker),
      open, create,
      el("label", { class: "button" }, "Import status.json", files),
      note);
    const count = el("span", { class: "count" }, "0");
    const list = el("div", { class: "runs" });
    const group = el("details", { class: "group", id: "runs" },
      el("summary", {}, el("h2", {}, "Runs"), count),
      el("div", { class: "rows" }, bar,
        el("div", { class: "cols head c-run", "aria-hidden": "true" },
          el("span"), el("span", {}, "revision"), el("span", {}, "recorded"), el("span", {}, "changes"), el("span", {}, "source")),
        list));
    const anchor = document.getElementById("move") ?? document.getElementById("claims");
    if (anchor) anchor.after(group);
    else document.querySelector("main").prepend(group);

    function render() {
      const tenant = tenantOf();
      picker.replaceChildren(...store.tenants().map((item) =>
        el("option", { value: item.id, selected: item.id === tenant }, item.name)));
      const history = store.runs(tenant, project);
      count.textContent = String(history.length);
      const items = history.map((run, index) => {
        const diff = index === 0 ? null : merciDiff(history[index - 1].snapshot, run.snapshot);
        return row(tenant, run, diff, index === history.length - 1);
      });
      list.replaceChildren(...items.reverse());
      if (history.length === 0) {
        list.append(el("p", { class: "none empty-runs" }, hashing
          ? "No runs yet for this tenant. Serve the page over HTTP, or import status.json files."
          : "Runs need a secure context (https or localhost) to fingerprint status.json."));
      }
      header(history);
      reindex();
      apply();
      // The group did not exist when the page first read its hash.
      if (location.hash.startsWith("#run")) fromHash();
    }

    function row(tenant, run, diff, latest) {
      const tokens = ["run", run.source];
      if (latest) tokens.push("latest");
      let changes;
      if (diff === null) {
        tokens.push("first");
        changes = el("span", { class: "none" }, "first run");
      } else if (diff.empty) {
        tokens.push("unchanged");
        changes = el("span", { class: "none" }, "no change");
      } else {
        if (diff.regressed) tokens.push("regressed");
        if (diff.improved) tokens.push("improved");
        const parts = [];
        if (diff.claims.length) parts.push(plural(diff.claims.length, "claim", "claims"));
        if (diff.evidence.length) parts.push(plural(diff.evidence.length, "check", "checks"));
        if (diff.sorry.added.length) parts.push(`sorry +${diff.sorry.added.length}`);
        if (diff.sorry.removed.length) parts.push(`sorry -${diff.sorry.removed.length}`);
        if (diff.files.length) parts.push(plural(diff.files.length, "file", "files"));
        changes = el("span", { class: "list" },
          diff.regressed ? el("span", { class: "worse" }, "regressed") : null,
          diff.improved ? el("span", { class: "better" }, "improved") : null,
          el("span", {}, parts.join(", ") || "revision only"));
      }
      const id = `run-${run.id.slice(0, 16)}`;
      const summary = el("summary", { class: "cols unit c-run" },
        // A run is marked by the direction of its change: a regression fails,
        // an improvement holds, and no change or a first run is unmarked.
        diff === null || diff.empty
          ? el("span", { class: "mark", "aria-hidden": "true" })
          : mark(diff.regressed ? "unsupported" : diff.improved ? "supported" : "suspended"),
        el("code", { class: "id", title: run.snapshot.revision }, run.snapshot.revision.slice(0, 12)),
        el("span", {}, when(run.seen)),
        changes,
        el("span", { class: "state" }, run.source === "site" ? "this site" : "imported"));
      const facts = el("dl", { class: "facts" });
      const fact = (label, ...value) => facts.append(el("dt", {}, label), el("dd", {}, ...value));
      fact("run", el("code", { class: "hash", "data-full": run.id, title: `sha256 ${run.id}` }, run.id.slice(0, 12)));
      if (diff && diff.revision) {
        fact("revision", el("span", { class: "line" }, el("code", {}, diff.revision.before.slice(0, 12)),
          el("span", { class: "k" }, "to"), el("code", {}, diff.revision.after.slice(0, 12))));
      }
      if (diff && diff.claims.length) {
        fact("claims", el("span", { class: "list" }, diff.claims.map((change) =>
          el("span", { class: "unit line" }, el("a", { class: "ref", href: `#claim-${change.id}` }, el("code", {}, change.id)),
            standing(change.before), el("span", { class: "k" }, "to"), standing(change.after)))));
      }
      if (diff && diff.evidence.length) {
        fact("checks", el("span", { class: "list" }, diff.evidence.map((change) =>
          el("span", { class: "unit line" }, el("a", { class: "ref", href: `#evidence-${change.id}` }, el("code", {}, change.id)),
            el("span", { class: "brief" }, change.before ?? "absent"), el("span", { class: "k" }, "to"),
            el("span", { class: "brief" }, change.after ?? "absent")))));
      }
      if (diff && diff.sorry.added.length) {
        fact("new sorry", el("span", { class: "list" }, diff.sorry.added.map((site) => el("code", { class: "unit" }, site))));
      }
      if (diff && diff.sorry.removed.length) {
        fact("closed sorry", el("span", { class: "list" }, diff.sorry.removed.map((site) => el("code", { class: "unit" }, site))));
      }
      if (diff && diff.files.length) {
        fact("files", el("span", { class: "list" }, diff.files.map((change) => el("code", { class: "unit" }, change.id))));
      }
      fact("standing", el("span", { class: "list" },
        MERCI_CLAIM_ORDER.slice().reverse().map((status) => {
          const n = run.snapshot.claims.filter(([, s]) => s === status).length;
          return n ? el("span", { class: "brief" }, mark(status), `${n} ${status.replace("-", " ")}`) : null;
        }),
        el("span", { class: "brief" }, `${run.snapshot.sorry.length} sorry`)));
      const removal = el("button", { type: "button", class: "quiet" }, "Remove run");
      removal.addEventListener("click", async () => {
        if (removal.dataset.armed !== "yes") {
          removal.dataset.armed = "yes";
          removal.textContent = "Remove from this tenant";
          return;
        }
        if (await merciLocked(locks, () => store.remove(tenant, project, run.id))) render();
        else say("This browser refused to change its storage.");
      });
      fact("", removal);
      return el("details", { class: "row", id, "data-is": tokens.join(" ") }, summary, el("div", { class: "body" }, facts));
    }

    // The header counts regressed runs among what needs attention; the
    // group itself counts all runs.
    function header(history) {
      for (const old of document.querySelectorAll(".tally[data-in='runs']")) old.remove();
      const nav = document.querySelector(".status");
      if (!nav || history.length === 0) return;
      const tally = (token, one, many, state, markClass, attention) => el("a",
        { class: `tally${attention ? " attention" : ""}`, href: "#runs", "data-in": "runs", "data-is": token, "data-one": one, "data-many": many },
        el("span", { class: `mark ${markClass}`, "aria-hidden": "true" }), el("b", {}, "0"), " ",
        el("span", { class: "noun" }, many), ` ${state}`);
      const regressed = history.some((run, index) => index > 0 && merciDiff(history[index - 1].snapshot, run.snapshot).regressed);
      if (regressed) nav.prepend(tally("regressed", "run", "runs", "regressed", "m-gap", true));
    }

    // The tenant is fixed by the caller before its first await, so switching
    // tenants while a run is fingerprinted cannot move it.
    async function record(tenant, text, source, seen, build = null) {
      const snapshot = merciSnapshot(JSON.parse(text));
      if (snapshot.project !== project) return { skipped: `it describes ${snapshot.project}` };
      const id = await digest(text);
      if (build !== null && id !== build) return { skipped: "it is from another build of this page" };
      const run = { id, seen, source, snapshot };
      return merciLocked(locks, () => store.add(tenant, project, run));
    }

    picker.addEventListener("change", () => {
      active = picker.value;
      if (!store.select(active)) say("This browser refused to store the tenant choice.");
      render();
    });
    open.addEventListener("click", () => {
      create.hidden = false;
      open.hidden = true;
      name.focus();
    });
    create.addEventListener("click", (event) => {
      if (event.target.closest("[data-cancel]")) {
        create.hidden = true;
        open.hidden = false;
      }
    });
    create.addEventListener("submit", async (event) => {
      event.preventDefault();
      const id = await merciLocked(locks, () => store.addTenant(name.value));
      if (id === null) {
        say(name.value.trim() ? "This browser refused to store the tenant." : "Name the tenant first.");
        return;
      }
      active = id;
      store.select(id);
      name.value = "";
      create.hidden = true;
      open.hidden = false;
      say(`Created tenant ${id}.`);
      render();
    });
    files.addEventListener("change", async () => {
      if (!hashing) {
        say("Importing needs a secure context (https or localhost).");
        return;
      }
      const tenant = tenantOf();
      let added = 0;
      const skipped = [];
      for (const file of files.files) {
        try {
          if (file.size > 8 * 1024 * 1024) throw new Error("larger than 8 MiB");
          const result = await record(tenant, await file.text(), "import", file.lastModified || Date.now());
          if (result.skipped) skipped.push(`${file.name}: ${result.skipped}`);
          else if (!result.stored) skipped.push(`${file.name}: storage refused it`);
          else if (result.added) added += 1;
          else skipped.push(`${file.name}: already recorded`);
        } catch (error) {
          skipped.push(`${file.name}: ${error.message}`);
        }
      }
      files.value = "";
      say(`Imported ${plural(added, "run", "runs")}${skipped.length ? `; skipped ${skipped.join("; ")}` : ""}.`);
      render();
    });

    render();
    if (!hashing) return;
    if (!MERCI_RUN_ID.test(expected)) {
      say("This page names no status document, so this build was not recorded.");
      return;
    }
    const tenant = tenantOf();
    try {
      const response = await fetch("status.json", { cache: "no-cache" });
      if (!response.ok) throw new Error(`status.json: HTTP ${response.status}`);
      const result = await record(tenant, await response.text(), "site", Date.now(), expected);
      if (result.skipped) {
        say(`This build was not recorded: status.json ${result.skipped}.`);
        return;
      }
      if (result.added && result.dropped) say(`Recorded this build; dropped the ${plural(result.dropped, "oldest run", "oldest runs")}.`);
      else if (!result.stored) say("This browser refused to store this build's run.");
      if (result.added) render();
    } catch (error) {
      say(`This build was not recorded: ${error.message}.`);
    }
  }

  // Last, so every helper above is initialized before runs use them.
  const main = document.querySelector("main[data-project]");
  if (main) runs(main.dataset.project, main.dataset.statusSha256 ?? "");
})();
