/-!
# Append-only ledger publication, crash recovery, and checkpoint ratcheting

Formal model of the single-commit-point generation protocol implemented in
`src/ledger.rs`:
- immutable generation snapshots `entries.<size>.jsonl`,
- single atomic commit pointer `head.json` recording `committedSize`,
- deterministic crash recovery before or after the head swing,
- `run_id` uniqueness preservation,
- append-only checkpoint ratcheting and anti-rollback / anti-equivocation,
- preflight-bound checked append soundness.

Every theorem here is proved purely in Lean 4 core with zero external
dependencies and zero extra axioms.
-/

namespace Merci.Ledger.Protocol

/-- One committed ledger entry carrying a unique `runId` and canonical payload. -/
structure Entry (Id Payload : Type) where
  runId : Id
  payload : Payload
  deriving DecidableEq, Repr

/-- Committed sequence of entries in ascending leaf index order. -/
abbrev Log (Id Payload : Type) := List (Entry Id Payload)

/-- Every committed entry in `log` has a distinct `runId`. -/
def UniqueRunIds {Id Payload : Type} (log : Log Id Payload) : Prop :=
  (log.map Entry.runId).Nodup

/-- `cur` is a valid append-only extension of `old` (equal or strictly longer). -/
def Extends {Id Payload : Type} (old cur : Log Id Payload) : Prop :=
  ∃ suffix : Log Id Payload, cur = old ++ suffix

/-- Reflexivity of append-only extension. -/
theorem extends_refl {Id Payload : Type} (log : Log Id Payload) :
    Extends log log :=
  ⟨[], by simp⟩

/-- Transitivity of append-only extension. -/
theorem extends_trans {Id Payload : Type} {a b c : Log Id Payload}
    (hab : Extends a b) (hbc : Extends b c) :
    Extends a c := by
  rcases hab with ⟨s1, rfl⟩
  rcases hbc with ⟨s2, rfl⟩
  exact ⟨s1 ++ s2, by simp [List.append_assoc]⟩

/-- Append-only extension never shrinks a log. -/
theorem extends_length_le {Id Payload : Type} {old cur : Log Id Payload}
    (h : Extends old cur) :
    old.length ≤ cur.length := by
  rcases h with ⟨suffix, rfl⟩
  simp

/-- Equal-length extension forces identical logs (basis of same-size
equivocation detection). -/
theorem extends_eq_of_length_eq {Id Payload : Type} {old cur : Log Id Payload}
    (h : Extends old cur) (hLen : cur.length = old.length) :
    cur = old := by
  rcases h with ⟨suffix, rfl⟩
  simp at hLen
  simp [hLen]

/-- Antisymmetry of append-only extension. -/
theorem extends_antisymm {Id Payload : Type} {a b : Log Id Payload}
    (hab : Extends a b) (hba : Extends b a) :
    a = b := by
  have hLe1 := extends_length_le hab
  have hLe2 := extends_length_le hba
  have hEq : b.length = a.length := Nat.le_antisymm hLe2 hLe1
  exact (extends_eq_of_length_eq hab hEq).symm

/-- Rollback (`cur.length < old.length`) cannot satisfy `Extends`. -/
theorem not_extends_of_rollback {Id Payload : Type} {old cur : Log Id Payload}
    (hRollback : cur.length < old.length) :
    ¬ Extends old cur := by
  intro hExt
  have hLe := extends_length_le hExt
  exact Nat.not_lt_of_ge hLe hRollback

/-- Same-size equivocation (`cur.length = old.length ∧ cur ≠ old`) cannot
satisfy `Extends`. -/
theorem not_extends_of_equivocation {Id Payload : Type} {old cur : Log Id Payload}
    (hLen : cur.length = old.length) (hNe : cur ≠ old) :
    ¬ Extends old cur := by
  intro hExt
  exact hNe (extends_eq_of_length_eq hExt hLen)

private theorem nodup_append_singleton {α : Type} {xs : List α} {x : α}
    (hNodup : xs.Nodup) (hFresh : x ∉ xs) :
    (xs ++ [x]).Nodup := by
  induction xs with
  | nil =>
      simp
  | cons a rest ih =>
      simp only [List.cons_append, List.nodup_cons] at hNodup ⊢
      have hNe : a ≠ x := by
        intro hEq
        exact hFresh (by simp [hEq])
      have hNotInRest : x ∉ rest := by
        intro hIn
        exact hFresh (by simp [hIn])
      constructor
      · intro hIn
        simp only [List.mem_append, List.mem_singleton] at hIn
        rcases hIn with hRest | hEq
        · exact hNodup.1 hRest
        · exact hNe hEq
      · exact ih hNodup.2 hNotInRest

/-- Appending an entry with a fresh `runId` preserves `UniqueRunIds` and
produces a strict append-only extension. -/
theorem append_preserves_unique_and_extends {Id Payload : Type}
    (log : Log Id Payload)
    (entry : Entry Id Payload)
    (hUnique : UniqueRunIds log)
    (hFresh : entry.runId ∉ log.map Entry.runId) :
    UniqueRunIds (log ++ [entry]) ∧
      Extends log (log ++ [entry]) ∧
      (log ++ [entry]).length = log.length + 1 := by
  refine ⟨?_, ⟨[entry], rfl⟩, by simp⟩
  unfold UniqueRunIds at hUnique ⊢
  rw [List.map_append]
  exact nodup_append_singleton hUnique hFresh

/-- On-disk state of a generation-addressed ledger directory (`head.json` plus
the map `size -> Option (entries.<size>.jsonl)`). -/
structure DiskState (Id Payload : Type) where
  committedSize : Nat
  generations : Nat → Option (Log Id Payload)

/-- Structural invariant of a valid on-disk ledger: the generation named by
`head.json` exists, has length `committedSize`, and has unique `runId`s. -/
def ValidDisk {Id Payload : Type} (s : DiskState Id Payload) : Prop :=
  ∃ log, s.generations s.committedSize = some log ∧
    log.length = s.committedSize ∧
    UniqueRunIds log

/-- Logical active log read by `load_and_verify` (the generation referenced by
`head.json`). -/
def activeLog {Id Payload : Type} (s : DiskState Id Payload) : Option (Log Id Payload) :=
  s.generations s.committedSize

/-- Initial empty ledger produced by `init_ledger` (`entries.0.jsonl` + `head.json`). -/
def initDisk (Id Payload : Type) : DiskState Id Payload where
  committedSize := 0
  generations := fun n => if n == 0 then some [] else none

/-- `initDisk` satisfies `ValidDisk` with the empty active log. -/
theorem initDisk_valid (Id Payload : Type) :
    ValidDisk (initDisk Id Payload) ∧ activeLog (initDisk Id Payload) = some [] := by
  refine ⟨⟨[], by simp [initDisk, UniqueRunIds]⟩, by simp [activeLog, initDisk]⟩

/-- Step 1 of `append_receipt_bytes`: write immutable `entries.<N + 1>.jsonl`
without modifying `head.json` or `entries.<N>.jsonl`. -/
def publishNextGen {Id Payload : Type}
    (s : DiskState Id Payload)
    (nextLog : Log Id Payload) : DiskState Id Payload where
  committedSize := s.committedSize
  generations := fun n =>
    if n = s.committedSize + 1 then some nextLog else s.generations n

/-- Step 2 of `append_receipt_bytes`: single atomic commit point swinging
`head.json` from `N` to `N + 1`. -/
def swingHead {Id Payload : Type} (s : DiskState Id Payload) : DiskState Id Payload where
  committedSize := s.committedSize + 1
  generations := s.generations

/-- Step 3 of `append_receipt_bytes`: best-effort unlink of superseded
generation `entries.<N>.jsonl` after `head.json` points to `N + 1`. -/
def reclaimPrevGen {Id Payload : Type}
    (s : DiskState Id Payload)
    (prevSize : Nat) : DiskState Id Payload where
  committedSize := s.committedSize
  generations := fun n =>
    if n = prevSize then none else s.generations n

/-- Orphan cleanup before step 1: removes every generation other than the
currently committed one while leaving `entries.<committedSize>.jsonl` untouched. -/
def cleanupOrphans {Id Payload : Type} (s : DiskState Id Payload) : DiskState Id Payload where
  committedSize := s.committedSize
  generations := fun n =>
    if n = s.committedSize then s.generations n else none

/-- Crash safety before the head swing: writing `entries.<N + 1>.jsonl` and
crashing before updating `head.json` leaves `activeLog` and `ValidDisk`
completely unchanged, and `cleanupOrphans` restores a clean single-generation
directory with the exact same active log. -/
theorem crash_before_head_swing_preserves_active_log {Id Payload : Type}
    (s : DiskState Id Payload)
    (nextLog : Log Id Payload)
    (hValid : ValidDisk s) :
    activeLog (publishNextGen s nextLog) = activeLog s ∧
      ValidDisk (publishNextGen s nextLog) ∧
      activeLog (cleanupOrphans (publishNextGen s nextLog)) = activeLog s ∧
      ValidDisk (cleanupOrphans (publishNextGen s nextLog)) := by
  have hActive1 : activeLog (publishNextGen s nextLog) = activeLog s := by
    simp [activeLog, publishNextGen]
  have hActive2 : activeLog (cleanupOrphans (publishNextGen s nextLog)) = activeLog s := by
    simp [activeLog, cleanupOrphans, publishNextGen]
  rcases hValid with ⟨log, hGen, hLen, hUniq⟩
  refine ⟨hActive1, ?_, hActive2, ?_⟩
  · exact ⟨log, by simpa [publishNextGen] using hGen, hLen, hUniq⟩
  · exact ⟨log, by simpa [cleanupOrphans, publishNextGen] using hGen, hLen, hUniq⟩

/-- Atomic head-swing commit and post-commit reclamation: after `publishNextGen`
and `swingHead`, `activeLog` becomes `oldLog ++ [entry]`, remains `ValidDisk`,
extends `oldLog`, and stays unchanged across `reclaimPrevGen`. -/
theorem head_swing_commits_and_extends {Id Payload : Type}
    (s : DiskState Id Payload)
    (oldLog : Log Id Payload)
    (entry : Entry Id Payload)
    (_hGen : s.generations s.committedSize = some oldLog)
    (hLen : oldLog.length = s.committedSize)
    (hUnique : UniqueRunIds oldLog)
    (hFresh : entry.runId ∉ oldLog.map Entry.runId) :
    let s1 := publishNextGen s (oldLog ++ [entry])
    let s2 := swingHead s1
    let s3 := reclaimPrevGen s2 s.committedSize
    activeLog s2 = some (oldLog ++ [entry]) ∧
      ValidDisk s2 ∧
      Extends oldLog (oldLog ++ [entry]) ∧
      activeLog s3 = some (oldLog ++ [entry]) ∧
      ValidDisk s3 := by
  obtain ⟨hNextUniq, hExt, hNextLen⟩ :=
    append_preserves_unique_and_extends oldLog entry hUnique hFresh
  have hLenNext : (oldLog ++ [entry]).length = s.committedSize + 1 := by
    rw [hNextLen, hLen]
  refine ⟨?_, ?_, hExt, ?_, ?_⟩
  · simp [activeLog, swingHead, publishNextGen]
  · refine ⟨oldLog ++ [entry], ?_, hLenNext, hNextUniq⟩
    simp [swingHead, publishNextGen]
  · simp [activeLog, reclaimPrevGen, swingHead, publishNextGen]
  · refine ⟨oldLog ++ [entry], ?_, hLenNext, hNextUniq⟩
    simp [reclaimPrevGen, swingHead, publishNextGen]

/-- Checkpoint ratcheting soundness: advancing a checkpoint from `cp0` to `cp1`
and then to `cp2` preserves append-only history from `cp0` to `cp2`, while
rejecting rollbacks and same-size equivocations. -/
theorem ratchet_transitive_and_anti_rollback {Id Payload : Type}
    (cp0 cp1 cp2 : Log Id Payload)
    (h01 : Extends cp0 cp1)
    (h12 : Extends cp1 cp2) :
    Extends cp0 cp2 ∧
      cp0.length ≤ cp2.length ∧
      (∀ bad : Log Id Payload, bad.length < cp2.length → ¬ Extends cp2 bad) ∧
      (∀ fork : Log Id Payload, fork.length = cp2.length → fork ≠ cp2 → ¬ Extends cp2 fork) := by
  have h02 := extends_trans h01 h12
  refine ⟨h02, extends_length_le h02, ?_, ?_⟩
  · intro bad hLt
    exact not_extends_of_rollback hLt
  · intro fork hEq hNe
    exact not_extends_of_equivocation hEq hNe

/-- Preflight-bound checked commit soundness (`preflight_append` followed by
`append_receipt_bytes_checked`): if preflight observed `log0`, concurrent valid
commits extended it to `log1` (`Extends log0 log1`), and the final exclusive
commit checks `Extends log0 log1` and freshness of `entry.runId`, then the
resulting log extends both `log0` and `log1` and preserves `UniqueRunIds`. -/
theorem preflight_checked_commit_sound {Id Payload : Type}
    (log0 log1 : Log Id Payload)
    (entry : Entry Id Payload)
    (hExt01 : Extends log0 log1)
    (hUnique1 : UniqueRunIds log1)
    (hFresh1 : entry.runId ∉ log1.map Entry.runId) :
    let log2 := log1 ++ [entry]
    UniqueRunIds log2 ∧
      Extends log0 log2 ∧
      Extends log1 log2 ∧
      entry.runId ∉ log0.map Entry.runId := by
  obtain ⟨hUniq2, hExt12, _⟩ :=
    append_preserves_unique_and_extends log1 entry hUnique1 hFresh1
  have hExt02 := extends_trans hExt01 hExt12
  have hFresh0 : entry.runId ∉ log0.map Entry.runId := by
    rcases hExt01 with ⟨suffix, rfl⟩
    intro hIn0
    apply hFresh1
    rw [List.map_append]
    exact List.mem_append_left _ hIn0
  exact ⟨hUniq2, hExt02, hExt12, hFresh0⟩

/-- Write a target generation snapshot at size `targetSize` (typically after
`cleanupOrphans` has cleared non-active generations), replacing only slot
`targetSize` and leaving `committedSize` and all other slots untouched. -/
def publishGenAt {Id Payload : Type}
    (s : DiskState Id Payload)
    (targetSize : Nat)
    (targetLog : Log Id Payload) : DiskState Id Payload where
  committedSize := s.committedSize
  generations := fun n =>
    if n = targetSize then some targetLog else s.generations n

/-- Single atomic commit point swinging `head.json` directly to `targetSize`. -/
def swingHeadTo {Id Payload : Type}
    (s : DiskState Id Payload)
    (targetSize : Nat) : DiskState Id Payload where
  committedSize := targetSize
  generations := s.generations

/-- Multi-entry suffix sync soundness (`sync_ledger`): when `srcLog` strictly
extends `dstLog` (`dstLog.length < srcLog.length`) and has unique `runId`s,
reclaiming orphans and publishing generation `srcLog.length` preserves `dstLog`
on crash before `swingHeadTo`, commits `srcLog` atomically on `swingHeadTo`,
preserves `ValidDisk`, and remains unchanged across `reclaimPrevGen`. -/
theorem sync_step_sound {Id Payload : Type}
    (dst : DiskState Id Payload)
    (dstLog srcLog : Log Id Payload)
    (hGen : dst.generations dst.committedSize = some dstLog)
    (hLenDst : dstLog.length = dst.committedSize)
    (hUniqueDst : UniqueRunIds dstLog)
    (hExt : Extends dstLog srcLog)
    (hStrict : dstLog.length < srcLog.length)
    (hUniqueSrc : UniqueRunIds srcLog) :
    let targetSize := srcLog.length
    let s0 := cleanupOrphans dst
    let s1 := publishGenAt s0 targetSize srcLog
    let s2 := swingHeadTo s1 targetSize
    let s3 := reclaimPrevGen s2 dst.committedSize
    activeLog s1 = some dstLog ∧
      ValidDisk s1 ∧
      activeLog s2 = some srcLog ∧
      ValidDisk s2 ∧
      Extends dstLog srcLog ∧
      activeLog s3 = some srcLog ∧
      ValidDisk s3 := by
  have hNe : dst.committedSize ≠ srcLog.length := by
    rw [← hLenDst]
    exact Nat.ne_of_lt hStrict
  have hNeSym : srcLog.length ≠ dst.committedSize := hNe.symm
  refine ⟨?_, ?_, ?_, ?_, hExt, ?_, ?_⟩
  · simp [activeLog, publishGenAt, cleanupOrphans, hNe, hGen]
  · refine ⟨dstLog, ?_, hLenDst, hUniqueDst⟩
    simp [publishGenAt, cleanupOrphans, hNe, hGen]
  · simp [activeLog, swingHeadTo, publishGenAt]
  · refine ⟨srcLog, ?_, rfl, hUniqueSrc⟩
    simp [swingHeadTo, publishGenAt]
  · simp [activeLog, reclaimPrevGen, swingHeadTo, publishGenAt, hNeSym]
  · refine ⟨srcLog, ?_, rfl, hUniqueSrc⟩
    simp [reclaimPrevGen, swingHeadTo, publishGenAt, hNeSym]

/-- Fork precludes sync: if two logs disagree at any shared leaf index `i`,
neither log is an append-only extension of the other. -/
theorem fork_precludes_sync {Id Payload : Type}
    (a b : Log Id Payload)
    (i : Nat)
    (x y : Entry Id Payload)
    (ha : a[i]? = some x)
    (hb : b[i]? = some y)
    (hne : x ≠ y) :
    ¬ Extends a b ∧ ¬ Extends b a := by
  have hElemEq : ∀ {p q : Log Id Payload} {u v : Entry Id Payload},
      Extends p q → p[i]? = some u → q[i]? = some v → u = v := by
    intro p q u v hExt hp hq
    rcases hExt with ⟨suffix, rfl⟩
    have hi : i < p.length := by
      cases hLt : decide (i < p.length) with
      | true => exact of_decide_eq_true hLt
      | false =>
          have hGe : p.length ≤ i := Nat.le_of_not_lt (of_decide_eq_false hLt)
          rw [List.getElem?_eq_none hGe] at hp
          cases hp
    rw [List.getElem?_append_left hi] at hq
    rw [hp] at hq
    injection hq
  exact ⟨fun hab => hne (hElemEq hab ha hb), fun hba => hne (hElemEq hba hb ha).symm⟩

end Merci.Ledger.Protocol
