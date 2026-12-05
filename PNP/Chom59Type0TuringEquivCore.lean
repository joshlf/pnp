/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Chom59PhraseStructureCore
import Mathlib.Computability.PartrecBasis
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Num.Basic
import Mathlib.Tactic.FinCases

/-!
# Chomsky (1959) Type-0 Unrestricted Grammars ↔ Turing Machines (`RE`) Equivalence

This module proves the full bidirectional equivalence between Chomsky's Type-0 unrestricted
phrase-structure grammars (`PNP.Chom59PhraseStructureCore.IsType0Lang`), concrete single-tape
deterministic Turing machines (`ChomTM` / `IsTMRecognizable`), and Mathlib's recursively
enumerable predicates (`REPred`), formalizing Chomsky's (1959) characterization of Type-0 languages
(*On certain formal properties of grammars*, Information and Control 2(2):137–167, June 1959,
`doi:10.1016/s0019-9958(59)90362-6`).

## Main Constructions and Theorems

1. **Single-Tape Deterministic Turing Machine (`ChomTM Q Γ α`):**
   - Bi-infinite tape configuration `TMCfg Q Γ` represented as `(state, left, head, right)` with
     explicit boundary extension on `blank`, deterministic transition function
     `delta : Q → Γ → Option (Q × Γ × ChomDir)`, acceptance `Accepts M w`, and language class
     `IsTMRecognizable L`.
2. **Three-Phase Compiler `TM → Type-0` (`tmToType0`, `tmToType0_lang_eq`, `chom59_tm_to_type0`):**
   - **Phase 1 (Input Generation & Rewind):** Nondeterministically generates
     `[⊢, (a₁, embed a₁), ..., (aₙ, embed aₙ), ⊣]` storing an immutable copy of the input word on
     track 1 and the working tape on track 2, then rewinds a single control head to cell `0`.
   - **Phase 2 (TM Simulation):** Local 2- and 3-symbol phrase-structure rules faithfully simulate
     every transition `(q, s) ↦ (q', s', L/R/S)` on track 2, extending the tape with fresh
     `(none, blank)` cells whenever the head moves past `⊢` or `⊣`.
   - **Phase 3 (Accepting Cleanup):** Upon entering `M.accept`, the control symbol sweeps left to
     `⊢`, then sweeps right projecting every `(some a, s)` to terminal `Sym.term a` and erasing
     `(none, s)` and both end-markers.
   - Soundness is proved via a 7-stage invariant `ValidForm` preserving the unique control symbol
     invariant; completeness follows by direct 3-phase derivation construction.
3. **`Type-0 → REPred` (`chom59_type0_is_re`):**
   - Reindexes any finite Type-0 grammar onto `Fin m` / `Fin k` and proves the indexed step-trace
     evaluator `applyPSteps` is primitive recursive (`Primrec`), yielding `REPred (· ∈ G.lang)`.
4. **`REPred → ChomTM` (`chom59_re_to_tm`):**
   - Encodes words over `Fin k` via a prefix-free binary code matching Mathlib's
     `PartrecToTM2.trList` and `TM2to1.trInit`, builds an explicit single-tape `ChomTM`
     preprocessor feeding into Mathlib's finite-support `PartrecToTM2` → `TM2to1` → `TM1to0`
     single-tape Turing machine pipeline, and proves exact acceptance equivalence.
5. **Unified Three-Way Equivalence (`chom59_type0_iff_tm`, `chom59_type0_iff_re`,
   `chom59_tm_iff_re`):**
   - `IsType0Lang L ↔ IsTMRecognizable L ↔ REPred (· ∈ L)`.
-/

namespace PNP.Chom59Type0TuringEquivCore

open PNP.Chom59PhraseStructureCore

/-! ## Section 1: Single-Tape Deterministic Turing Machine (`ChomTM`) -/

/-- Head motion direction for a single-tape deterministic Turing machine (`left`, `right`, `stay`). -/
inductive ChomDir : Type
  | left
  | right
  | stay
  deriving DecidableEq, Repr

/-- Equivalence `ChomDir ≃ Fin 3`. -/
def chomDirEquivFin3 : ChomDir ≃ Fin 3 where
  toFun
    | .left => 0
    | .right => 1
    | .stay => 2
  invFun
    | ⟨0, _⟩ => .left
    | ⟨1, _⟩ => .right
    | ⟨2, _⟩ => .stay
  left_inv d := by cases d <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeChomDir : Fintype ChomDir :=
  Fintype.ofEquiv (Fin 3) chomDirEquivFin3.symm

/-- A concrete single-tape deterministic Turing machine with finite control state type `Q`,
finite tape alphabet `Γ`, and input alphabet `α`. -/
structure ChomTM (Q Γ α : Type*) where
  -- Distinguished blank tape symbol.
  blank : Γ
  -- Embedding of input alphabet symbols into the tape alphabet.
  embed : α → Γ
  -- Initial control state.
  start : Q
  -- Accepting control state.
  accept : Q
  -- Deterministic partial transition table `(q, s) ↦ some (q', s', dir)` (halts on `none`).
  delta : Q → Γ → Option (Q × Γ × ChomDir)

/-- Instantaneous configuration of `ChomTM Q Γ α`: `left` stores cells strictly to the left of
the head in right-to-left order (`left.head?` is immediately left of the head), `head` is the
symbol under the head, and `right` stores cells strictly to the right in left-to-right order. -/
structure TMCfg (Q Γ : Type*) where
  -- Current finite-control state.
  state : Q
  -- Tape cells strictly to the left of the head (head-nearest first).
  left : List Γ
  -- Tape symbol currently scanned by the head.
  head : Γ
  -- Tape cells strictly to the right of the head (head-nearest first).
  right : List Γ
  deriving DecidableEq, Repr

/-- Initial configuration of `M` on input word `w : List α`. -/
def ChomTM.init {Q Γ α : Type*} (M : ChomTM Q Γ α) : List α → TMCfg Q Γ
  | [] => ⟨M.start, [], M.blank, []⟩
  | a :: w => ⟨M.start, [], M.embed a, w.map M.embed⟩

/-- Single deterministic step of `M`, extending the tape with `M.blank` whenever moving past the
allocated `left` or `right` boundary. -/
def ChomTM.step {Q Γ α : Type*} (M : ChomTM Q Γ α) (c : TMCfg Q Γ) : Option (TMCfg Q Γ) :=
  match M.delta c.state c.head with
  | none => none
  | some (q', s', .stay) => some ⟨q', c.left, s', c.right⟩
  | some (q', s', .right) =>
      match c.right with
      | [] => some ⟨q', s' :: c.left, M.blank, []⟩
      | r :: rs => some ⟨q', s' :: c.left, r, rs⟩
  | some (q', s', .left) =>
      match c.left with
      | [] => some ⟨q', [], M.blank, s' :: c.right⟩
      | l :: ls => some ⟨q', ls, l, s' :: c.right⟩

/-- One-step reachability relation of `M`. -/
def ChomTM.StepRel {Q Γ α : Type*} (M : ChomTM Q Γ α) (c₁ c₂ : TMCfg Q Γ) : Prop :=
  M.step c₁ = some c₂

/-- Multi-step reachability relation of `M`. -/
def ChomTM.Reaches {Q Γ α : Type*} (M : ChomTM Q Γ α) (c₁ c₂ : TMCfg Q Γ) : Prop :=
  Relation.ReflTransGen M.StepRel c₁ c₂

/-- `M` accepts word `w` if some configuration with `state = M.accept` is reachable from
`M.init w`. -/
def ChomTM.Accepts {Q Γ α : Type*} (M : ChomTM Q Γ α) (w : List α) : Prop :=
  ∃ c : TMCfg Q Γ, M.Reaches (M.init w) c ∧ c.state = M.accept

/-- Language recognized by `M`. -/
def ChomTM.lang {Q Γ α : Type*} (M : ChomTM Q Γ α) : Language α :=
  { w : List α | M.Accepts w }

/-- Language class of Turing-machine-recognizable (`RE`) languages over alphabet `α`. -/
def IsTMRecognizable {α : Type*} (L : Language α) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (M : ChomTM Q Γ α), M.lang = L

/-! ## Section 2: Chomsky (1959) Theorem 1 — Three-Phase `TM → Type-0` Compiler -/

/-- Nonterminal alphabet of the 3-phase Type-0 grammar `tmToType0 M`. -/
inductive TMNT (Q Γ α : Type*) : Type _
  | initS
  | lmark
  | rmark
  | genMore
  | genEnd
  | state (q : Q)
  | cell (orig : Option α) (work : Γ)
  | cleanL
  | cleanR
  deriving DecidableEq, Repr

/-- Equivalence encoding `TMNT Q Γ α` into a finite sum type. -/
def tmntEquivSum (Q Γ α : Type*) :
    TMNT Q Γ α ≃ (Fin 7 ⊕ Q) ⊕ (Option α × Γ) where
  toFun
    | .initS => Sum.inl (Sum.inl 0)
    | .lmark => Sum.inl (Sum.inl 1)
    | .rmark => Sum.inl (Sum.inl 2)
    | .genMore => Sum.inl (Sum.inl 3)
    | .genEnd => Sum.inl (Sum.inl 4)
    | .cleanL => Sum.inl (Sum.inl 5)
    | .cleanR => Sum.inl (Sum.inl 6)
    | .state q => Sum.inl (Sum.inr q)
    | .cell o s => Sum.inr (o, s)
  invFun
    | Sum.inl (Sum.inl ⟨0, _⟩) => .initS
    | Sum.inl (Sum.inl ⟨1, _⟩) => .lmark
    | Sum.inl (Sum.inl ⟨2, _⟩) => .rmark
    | Sum.inl (Sum.inl ⟨3, _⟩) => .genMore
    | Sum.inl (Sum.inl ⟨4, _⟩) => .genEnd
    | Sum.inl (Sum.inl ⟨5, _⟩) => .cleanL
    | Sum.inl (Sum.inl ⟨6, _⟩) => .cleanR
    | Sum.inl (Sum.inr q) => .state q
    | Sum.inr (o, s) => .cell o s
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (i | q) | ⟨o, s⟩
    · fin_cases i <;> rfl
    · rfl
    · rfl

instance instFintypeTMNT {Q Γ α : Type*} [Fintype Q] [Fintype Γ] [Fintype α] :
    Fintype (TMNT Q Γ α) :=
  Fintype.ofEquiv ((Fin 7 ⊕ Q) ⊕ (Option α × Γ)) (tmntEquivSum Q Γ α).symm

/-- Predicate identifying the unique active control nonterminal in any sentential form of
`tmToType0 M`. -/
def isCtrlSym {Q Γ α : Type*} : Sym (TMNT Q Γ α) α → Bool
  | .nt .initS => true
  | .nt .genMore => true
  | .nt .genEnd => true
  | .nt (.state _) => true
  | .nt .cleanL => true
  | .nt .cleanR => true
  | _ => false

/-- Convenience constructor for a grammar tape-cell symbol `(o, s)`. -/
def cellSym {Q Γ α : Type*} (o : Option α) (s : Γ) : Sym (TMNT Q Γ α) α :=
  .nt (.cell o s)

/-- Track-1 projection extracting the original input letters from a list of `(Option α × Γ)` cells. -/
def track1 {Γ α : Type*} (cells : List (Option α × Γ)) : List α :=
  cells.filterMap Prod.fst

/-- `track1` distributes over list concatenation. -/
@[simp] theorem track1_append {Γ α : Type*} (u v : List (Option α × Γ)) :
    track1 (u ++ v) = track1 u ++ track1 v := by
  simp [track1]

/-- `track1` on the empty list is empty. -/
@[simp] theorem track1_nil {Γ α : Type*} : track1 ([] : List (Option α × Γ)) = [] := rfl

/-- `track1` on a cons cell extracts `Option.toList c.1` followed by `track1 R`. -/
@[simp] theorem track1_cons {Γ α : Type*} (c : Option α × Γ) (R : List (Option α × Γ)) :
    track1 (c :: R) = c.1.toList ++ track1 R := by
  cases c with
  | mk o s => cases o <;> rfl

/-- `track1` on a list of `(some a, f a)` cells recovers the original word. -/
@[simp] theorem track1_map_some {Γ α : Type*} (f : α → Γ) (ws : List α) :
    track1 (ws.map fun a => (some a, f a)) = ws := by
  induction ws with
  | nil => rfl
  | cons a ws ih => simp [ih]

/-- `track1` drops `(none, s)` cells. -/
@[simp] theorem track1_cons_none {Γ α : Type*} (s : Γ) (R : List (Option α × Γ)) :
    track1 ((none, s) :: R) = track1 R := rfl

/-- Changing track 2 of a tape cell leaves `track1` invariant. -/
@[simp] theorem track1_cons_snd {Γ α : Type*} (c : Option α × Γ) (s' : Γ)
    (R : List (Option α × Γ)) :
    track1 ((c.1, s') :: R) = track1 (c :: R) := by
  cases c with
  | mk o s => cases o <;> rfl

/-- Changing track 2 of a singleton tape cell leaves `track1` invariant. -/
@[simp] theorem track1_singleton_snd {Γ α : Type*} (c : Option α × Γ) (s' : Γ) :
    track1 [(c.1, s')] = track1 [c] :=
  track1_cons_snd c s' []

/-- Lifting a list of `(Option α × Γ)` pairs into grammar symbols. -/
def liftCells {Q Γ α : Type*} (cells : List (Option α × Γ)) : List (Sym (TMNT Q Γ α) α) :=
  cells.map fun p => cellSym p.1 p.2

/-- `liftCells` distributes over list concatenation. -/
@[simp] theorem liftCells_append {Q Γ α : Type*} (u v : List (Option α × Γ)) :
    liftCells (Q := Q) (u ++ v) = liftCells u ++ liftCells v := by
  simp [liftCells]

/-- No lifted cell symbol is a control symbol. -/
theorem isCtrlSym_liftCells_false {Q Γ α : Type*} (cells : List (Option α × Γ))
    {x : Sym (TMNT Q Γ α) α} (hx : x ∈ liftCells (Q := Q) cells) :
    isCtrlSym x = false := by
  rcases List.mem_map.1 hx with ⟨⟨o, s⟩, -, rfl⟩
  rfl

/-- No terminal symbol is a control symbol. -/
theorem isCtrlSym_term_false {Q Γ α : Type*} (w : List α)
    {x : Sym (TMNT Q Γ α) α} (hx : x ∈ w.map (Sym.term (N := TMNT Q Γ α))) :
    isCtrlSym x = false := by
  rcases List.mem_map.1 hx with ⟨a, -, rfl⟩
  rfl

/-- Helper lemma: if a list `u` splits as `a ++ [c] ++ b` where `c` is the ONLY symbol satisfying
`isCtrlSym`, and also splits as `p ++ (l₁ ++ [c'] ++ l₂) ++ s` where `isCtrlSym c' = true`, then
the control symbols coincide and `a = p ++ l₁`, `b = l₂ ++ s`. -/
theorem unique_ctrl_split {Q Γ α : Type*}
    {a b p l₁ l₂ s : List (Sym (TMNT Q Γ α) α)} {c c' : Sym (TMNT Q Γ α) α}
    (ha : ∀ x ∈ a, isCtrlSym x = false)
    (_hc : isCtrlSym c = true)
    (hb : ∀ x ∈ b, isCtrlSym x = false)
    (hc' : isCtrlSym c' = true)
    (heq : a ++ [c] ++ b = p ++ (l₁ ++ [c'] ++ l₂) ++ s) :
    a = p ++ l₁ ∧ c = c' ∧ b = l₂ ++ s := by
  have h1 : a ++ c :: b = (p ++ l₁) ++ c' :: (l₂ ++ s) := by
    simpa [List.append_assoc] using heq
  have hlen : a.length = (p ++ l₁).length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget2 := congrArg (fun l => l[(p ++ l₁).length]?) h1
      have hr2 : ((p ++ l₁) ++ c' :: (l₂ ++ s))[(p ++ l₁).length]? = some c' := by
        rw [List.getElem?_append_right (le_refl _)]; simp
      have hl2 : (a ++ c :: b)[(p ++ l₁).length]? = b[(p ++ l₁).length - a.length - 1]? := by
        rw [List.getElem?_append_right (Nat.le_of_lt hlt)]
        have hpos : (p ++ l₁).length - a.length = ((p ++ l₁).length - a.length - 1) + 1 := by omega
        rw [hpos]
        simp
      rw [hl2, hr2] at hget2
      have hc'mem : c' ∈ b := List.mem_of_getElem? hget2
      have hf := hb c' hc'mem
      rw [hc'] at hf; cases hf
    · have hget := congrArg (fun l => l[(p ++ l₁).length]?) h1
      have hl : (a ++ c :: b)[(p ++ l₁).length]? = some a[(p ++ l₁).length] := by
        rw [List.getElem?_append_left hgt]; simp
      have hr : ((p ++ l₁) ++ c' :: (l₂ ++ s))[(p ++ l₁).length]? = some c' := by
        rw [List.getElem?_append_right (le_refl _)]; simp
      rw [hl, hr] at hget
      have hc'eq : a[(p ++ l₁).length] = c' := Option.some.inj hget
      have hc'mem : c' ∈ a := hc'eq ▸ List.getElem_mem hgt
      have hf := ha c' hc'mem
      rw [hc'] at hf; cases hf
  have ha_eq : a = p ++ l₁ := by
    have := congrArg (List.take a.length) h1
    rw [List.take_left, hlen, List.take_left] at this
    exact this
  rw [ha_eq] at h1
  have hrest := List.append_cancel_left h1
  simp only [List.cons.injEq] at hrest
  exact ⟨ha_eq, hrest.1, hrest.2⟩

/-- All tape-cell pairs `(o, s) : Option α × Γ`. -/
noncomputable def allCells (Γ α : Type*) [Fintype Γ] [Fintype α] : List (Option α × Γ) :=
  (Finset.univ : Finset (Option α × Γ)).toList

/-- Exact rule list of the 3-phase Type-0 grammar `tmToType0 M`. Every rule contains a unique
control nonterminal on its left-hand side. -/
noncomputable def tmToType0Rules {Q Γ α : Type*} [Fintype Q] [Fintype Γ] [Fintype α]
    (M : ChomTM Q Γ α) : List (PSRule (TMNT Q Γ α) α) := by
  classical
  let cells := allCells Γ α
  let syms := (Finset.univ : Finset α).toList
  let qs := (Finset.univ : Finset Q).toList
  -- Phase 1: Input generation & rewind
  let p1Init : List (PSRule (TMNT Q Γ α) α) :=
    [⟨[.nt .initS], [.nt .lmark, .nt .genMore]⟩]
  let p1Gen : List (PSRule (TMNT Q Γ α) α) :=
    syms.map fun a => ⟨[.nt .genMore], [cellSym (some a) (M.embed a), .nt .genMore]⟩
  let p1End : List (PSRule (TMNT Q Γ α) α) :=
    [⟨[.nt .genMore], [.nt .genEnd, .nt .rmark]⟩]
  let p1Rewind : List (PSRule (TMNT Q Γ α) α) :=
    cells.map fun c => ⟨[cellSym c.1 c.2, .nt .genEnd], [.nt .genEnd, cellSym c.1 c.2]⟩
  let p1StartNonEmpty : List (PSRule (TMNT Q Γ α) α) :=
    cells.map fun c =>
      ⟨[.nt .lmark, .nt .genEnd, cellSym c.1 c.2],
       [.nt .lmark, .nt (.state M.start), cellSym c.1 c.2]⟩
  let p1StartEmpty : List (PSRule (TMNT Q Γ α) α) :=
    [⟨[.nt .lmark, .nt .genEnd, .nt .rmark],
      [.nt .lmark, .nt (.state M.start), cellSym none M.blank, .nt .rmark]⟩]
  -- Phase 2: Faithful single-tape TM simulation
  let p2Stay : List (PSRule (TMNT Q Γ α) α) :=
    qs.flatMap fun q => cells.flatMap fun c =>
      match M.delta q c.2 with
      | some (q', s', .stay) =>
          [⟨[.nt (.state q), cellSym c.1 c.2], [.nt (.state q'), cellSym c.1 s']⟩]
      | _ => []
  let p2RightInner : List (PSRule (TMNT Q Γ α) α) :=
    qs.flatMap fun q => cells.flatMap fun c₁ => cells.flatMap fun c₂ =>
      match M.delta q c₁.2 with
      | some (q', s', .right) =>
          [⟨[.nt (.state q), cellSym c₁.1 c₁.2, cellSym c₂.1 c₂.2],
            [cellSym c₁.1 s', .nt (.state q'), cellSym c₂.1 c₂.2]⟩]
      | _ => []
  let p2RightBound : List (PSRule (TMNT Q Γ α) α) :=
    qs.flatMap fun q => cells.flatMap fun c₁ =>
      match M.delta q c₁.2 with
      | some (q', s', .right) =>
          [⟨[.nt (.state q), cellSym c₁.1 c₁.2, .nt .rmark],
            [cellSym c₁.1 s', .nt (.state q'), cellSym none M.blank, .nt .rmark]⟩]
      | _ => []
  let p2LeftInner : List (PSRule (TMNT Q Γ α) α) :=
    qs.flatMap fun q => cells.flatMap fun c₀ => cells.flatMap fun c₁ =>
      match M.delta q c₁.2 with
      | some (q', s', .left) =>
          [⟨[cellSym c₀.1 c₀.2, .nt (.state q), cellSym c₁.1 c₁.2],
            [.nt (.state q'), cellSym c₀.1 c₀.2, cellSym c₁.1 s']⟩]
      | _ => []
  let p2LeftBound : List (PSRule (TMNT Q Γ α) α) :=
    qs.flatMap fun q => cells.flatMap fun c₁ =>
      match M.delta q c₁.2 with
      | some (q', s', .left) =>
          [⟨[.nt .lmark, .nt (.state q), cellSym c₁.1 c₁.2],
            [.nt .lmark, .nt (.state q'), cellSym none M.blank, cellSym c₁.1 s']⟩]
      | _ => []
  -- Phase 3: Accepting cleanup
  let p3Start : List (PSRule (TMNT Q Γ α) α) :=
    [⟨[.nt (.state M.accept)], [.nt .cleanL]⟩]
  let p3SweepL : List (PSRule (TMNT Q Γ α) α) :=
    cells.map fun c => ⟨[cellSym c.1 c.2, .nt .cleanL], [.nt .cleanL, cellSym c.1 c.2]⟩
  let p3Turn : List (PSRule (TMNT Q Γ α) α) :=
    [⟨[.nt .lmark, .nt .cleanL], [.nt .cleanR]⟩]
  let p3Emit : List (PSRule (TMNT Q Γ α) α) :=
    cells.map fun c =>
      match c.1 with
      | some a => ⟨[.nt .cleanR, cellSym (some a) c.2], [.term a, .nt .cleanR]⟩
      | none => ⟨[.nt .cleanR, cellSym none c.2], [.nt .cleanR]⟩
  let p3Finish : List (PSRule (TMNT Q Γ α) α) :=
    [⟨[.nt .cleanR, .nt .rmark], []⟩]
  exact p1Init ++ p1Gen ++ p1End ++ p1Rewind ++ p1StartNonEmpty ++ p1StartEmpty ++
    p2Stay ++ p2RightInner ++ p2RightBound ++ p2LeftInner ++ p2LeftBound ++
    p3Start ++ p3SweepL ++ p3Turn ++ p3Emit ++ p3Finish

/-- Explicit 3-phase Type-0 grammar `tmToType0 M` simulating Turing machine `M`. -/
noncomputable def tmToType0 {Q Γ α : Type*} [Fintype Q] [Fintype Γ] [Fintype α]
    (M : ChomTM Q Γ α) : PSGrammar (TMNT Q Γ α) α where
  start := .initS
  rules := tmToType0Rules M
  lhs_has_nt := by
    intro r hr
    unfold tmToType0Rules at hr
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton] at hr
    rcases hr with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · rw [h]; exact ⟨.initS, by simp⟩
    · rcases h with ⟨a, -, rfl⟩; exact ⟨.genMore, by simp⟩
    · rw [h]; exact ⟨.genMore, by simp⟩
    · rcases h with ⟨c, -, rfl⟩; exact ⟨.genEnd, by simp⟩
    · rcases h with ⟨c, -, rfl⟩; exact ⟨.genEnd, by simp⟩
    · rw [h]; exact ⟨.genEnd, by simp⟩
    · rcases h with ⟨q, -, c, -, h⟩
      cases hd : M.delta q c.2 with
      | none => simp [hd] at h
      | some val =>
          rcases val with ⟨q', s', d⟩
          cases d <;> simp [hd] at h
          rw [h]; exact ⟨.state q, by simp⟩
    · rcases h with ⟨q, -, c₁, -, c₂, -, h⟩
      cases hd : M.delta q c₁.2 with
      | none => simp [hd] at h
      | some val =>
          rcases val with ⟨q', s', d⟩
          cases d <;> simp [hd] at h
          rw [h]; exact ⟨.state q, by simp⟩
    · rcases h with ⟨q, -, c₁, -, h⟩
      cases hd : M.delta q c₁.2 with
      | none => simp [hd] at h
      | some val =>
          rcases val with ⟨q', s', d⟩
          cases d <;> simp [hd] at h
          rw [h]; exact ⟨.state q, by simp⟩
    · rcases h with ⟨q, -, c₀, -, c₁, -, h⟩
      cases hd : M.delta q c₁.2 with
      | none => simp [hd] at h
      | some val =>
          rcases val with ⟨q', s', d⟩
          cases d <;> simp [hd] at h
          rw [h]; exact ⟨.state q, by simp⟩
    · rcases h with ⟨q, -, c₁, -, h⟩
      cases hd : M.delta q c₁.2 with
      | none => simp [hd] at h
      | some val =>
          rcases val with ⟨q', s', d⟩
          cases d <;> simp [hd] at h
          rw [h]; exact ⟨.state q, by simp⟩
    · rw [h]; exact ⟨.state M.accept, by simp⟩
    · rcases h with ⟨c, -, rfl⟩; exact ⟨.cleanL, by simp⟩
    · rw [h]; exact ⟨.cleanL, by simp⟩
    · rcases h with ⟨c, -, h⟩
      cases ho : c.1 with
      | none => simp [ho] at h; rw [← h]; exact ⟨.cleanR, by simp⟩
      | some a => simp [ho] at h; rw [← h]; exact ⟨.cleanR, by simp⟩
    · rw [h]; exact ⟨.cleanR, by simp⟩

/-- Helper: every cell pair `(o, s)` belongs to `allCells Γ α`. -/
theorem mem_allCells {Γ α : Type*} [Fintype Γ] [Fintype α] (c : Option α × Γ) :
    c ∈ allCells Γ α := by
  simp [allCells]

/-- Phase-1 completeness: generating the input cells `w.map (fun a => (some a, M.embed a))`. -/
theorem tmToType0_phase1_gen {Q Γ α : Type*} [Fintype Q] [Fintype Γ] [Fintype α]
    (M : ChomTM Q Γ α) (w : List α) :
    Derives (tmToType0 M) [.nt .lmark, .nt .genMore]
      ([.nt .lmark] ++ liftCells (Q := Q) (w.map fun a => (some a, M.embed a)) ++ [.nt .genMore]) := by
  induction w using List.reverseRecOn with
  | nil => exact derives_refl _ _
  | append_singleton u a ih =>
      have hrule : ⟨[.nt .genMore], [cellSym (some a) (M.embed a), .nt .genMore]⟩ ∈
          (tmToType0 M).rules := by
        unfold tmToType0 tmToType0Rules
        simp only [List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
        left; left; left; left; left; left; left; left; left; left; left; left; left; left; right
        exact ⟨a, rfl⟩
      have hstep : Step (tmToType0 M)
          ([.nt .lmark] ++ liftCells (Q := Q) (u.map fun x => (some x, M.embed x)) ++ [.nt .genMore])
          ([.nt .lmark] ++ liftCells (Q := Q) ((u ++ [a]).map fun x => (some x, M.embed x)) ++
            [.nt .genMore]) :=
        ⟨[.nt .lmark] ++ liftCells (Q := Q) (u.map fun x => (some x, M.embed x)), [], _, hrule,
          by simp, by simp [liftCells, List.append_assoc]⟩
      exact derives_trans ih (derives_single hstep)

/-- Phase-1 completeness: rewinding `genEnd` left across `u`. -/
theorem tmToType0_phase1_rewind {Q Γ α : Type*} [Fintype Q] [Fintype Γ] [Fintype α]
    (M : ChomTM Q Γ α) (u v : List (Option α × Γ)) :
    Derives (tmToType0 M)
      ([.nt .lmark] ++ liftCells (Q := Q) u ++ [.nt .genEnd] ++ liftCells v ++ [.nt .rmark])
      ([.nt .lmark, .nt .genEnd] ++ liftCells (u ++ v) ++ [.nt .rmark]) := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
      simpa [liftCells, List.append_assoc] using derives_refl (tmToType0 M) _
  | append_singleton u' c ih =>
      have hrule : ⟨[cellSym c.1 c.2, .nt .genEnd], [.nt .genEnd, cellSym c.1 c.2]⟩ ∈
          (tmToType0 M).rules := by
        simp [tmToType0, tmToType0Rules, mem_allCells]
      have hstep : Step (tmToType0 M)
          ([.nt .lmark] ++ liftCells (Q := Q) (u' ++ [c]) ++ [.nt .genEnd] ++ liftCells v ++
            [.nt .rmark])
          ([.nt .lmark] ++ liftCells (Q := Q) u' ++ [.nt .genEnd] ++ liftCells (c :: v) ++
            [.nt .rmark]) :=
        ⟨[.nt .lmark] ++ liftCells (Q := Q) u', liftCells v ++ [.nt .rmark], _, hrule,
          by simp [liftCells, List.append_assoc], by simp [liftCells, List.append_assoc]⟩
      simpa [List.append_assoc] using derives_trans (derives_single hstep) (ih (c :: v))

/-- Phase-2 completeness: every single TM step `M.step cfg = some cfg'` is simulated in one
derivation step of `tmToType0 M` while preserving `track1`. -/
theorem tmToType0_phase2_step {Q Γ α : Type*} [Fintype Q] [Fintype Γ] [Fintype α]
    (M : ChomTM Q Γ α) {cfg cfg' : TMCfg Q Γ} (hstep : M.StepRel cfg cfg')
    {L R : List (Option α × Γ)} {c : Option α × Γ}
    (hL : (L.map Prod.snd).reverse = cfg.left)
    (hH : c.2 = cfg.head)
    (hR : R.map Prod.snd = cfg.right) :
    ∃ L' c' R',
      (L'.map Prod.snd).reverse = cfg'.left ∧
      c'.2 = cfg'.head ∧
      R'.map Prod.snd = cfg'.right ∧
      track1 (L' ++ [c'] ++ R') = track1 (L ++ [c] ++ R) ∧
      Step (tmToType0 M)
        ([.nt .lmark] ++ liftCells (Q := Q) L ++ [.nt (.state cfg.state), cellSym c.1 c.2] ++
          liftCells R ++ [.nt .rmark])
        ([.nt .lmark] ++ liftCells (Q := Q) L' ++ [.nt (.state cfg'.state), cellSym c'.1 c'.2] ++
          liftCells R' ++ [.nt .rmark]) := by
  unfold ChomTM.StepRel ChomTM.step at hstep
  cases hd : M.delta cfg.state cfg.head with
  | none => simp [hd] at hstep
  | some val =>
      rcases val with ⟨q', s', dir⟩
      rw [hd] at hstep
      have hd_c : M.delta cfg.state c.2 = some (q', s', dir) := hH ▸ hd
      cases dir with
      | stay =>
          simp only [Option.some.injEq] at hstep
          subst hstep
          have hrule : ⟨[.nt (.state cfg.state), cellSym c.1 c.2],
              [.nt (.state q'), cellSym c.1 s']⟩ ∈ (tmToType0 M).rules := by
            unfold tmToType0 tmToType0Rules
            simp only [List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
              true_and]
            left; left; left; left; left; left; left; left; left; right
            exact ⟨cfg.state, c, mem_allCells c, by simp [hd_c]⟩
          refine ⟨L, (c.1, s'), R, hL, rfl, hR, by simp, ?_⟩
          exact ⟨[.nt .lmark] ++ liftCells L, liftCells R ++ [.nt .rmark], _, hrule,
            by simp [List.append_assoc], by simp [List.append_assoc]⟩
      | right =>
          cases hRcase : R with
          | nil =>
              have hcfgR : cfg.right = [] := by simpa [hRcase] using hR.symm
              simp only [hcfgR, Option.some.injEq] at hstep
              subst hstep
              have hrule : ⟨[.nt (.state cfg.state), cellSym c.1 c.2, .nt .rmark],
                  [cellSym c.1 s', .nt (.state q'), cellSym none M.blank, .nt .rmark]⟩ ∈
                  (tmToType0 M).rules := by
                unfold tmToType0 tmToType0Rules
                simp only [List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                  true_and]
                left; left; left; left; left; left; left; right
                exact ⟨cfg.state, c, mem_allCells c, by simp [hd_c]⟩
              refine ⟨L ++ [(c.1, s')], (none, M.blank), [], ?_, rfl, rfl,
                by simp, ?_⟩
              · simp [← hL]
              · exact ⟨[.nt .lmark] ++ liftCells L, [], _, hrule,
                  by simp [liftCells, List.append_assoc], by simp [liftCells, List.append_assoc]⟩
          | cons c₂ R' =>
              have hcfgR : cfg.right = c₂.2 :: R'.map Prod.snd := by
                simpa [hRcase] using hR.symm
              simp only [hcfgR, Option.some.injEq] at hstep
              subst hstep
              have hrule : ⟨[.nt (.state cfg.state), cellSym c.1 c.2, cellSym c₂.1 c₂.2],
                  [cellSym c.1 s', .nt (.state q'), cellSym c₂.1 c₂.2]⟩ ∈
                  (tmToType0 M).rules := by
                unfold tmToType0 tmToType0Rules
                simp only [List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                  true_and]
                left; left; left; left; left; left; left; left; right
                exact ⟨cfg.state, c, mem_allCells c, c₂, mem_allCells c₂, by simp [hd_c]⟩
              refine ⟨L ++ [(c.1, s')], c₂, R', ?_, rfl, rfl,
                by simp [List.append_assoc], ?_⟩
              · simp [← hL]
              · exact ⟨[.nt .lmark] ++ liftCells L, liftCells R' ++ [.nt .rmark], _, hrule,
                  by simp [liftCells, List.append_assoc], by simp [liftCells, List.append_assoc]⟩
      | left =>
          cases hLcase : L using List.reverseRecOn with
          | nil =>
              have hcfgL : cfg.left = [] := by simpa [hLcase] using hL.symm
              simp only [hcfgL, Option.some.injEq] at hstep
              subst hstep
              have hrule : ⟨[.nt .lmark, .nt (.state cfg.state), cellSym c.1 c.2],
                  [.nt .lmark, .nt (.state q'), cellSym none M.blank, cellSym c.1 s']⟩ ∈
                  (tmToType0 M).rules := by
                unfold tmToType0 tmToType0Rules
                simp only [List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                  true_and]
                left; left; left; left; left; right
                exact ⟨cfg.state, c, mem_allCells c, by simp [hd_c]⟩
              refine ⟨[], (none, M.blank), (c.1, s') :: R, rfl, rfl, by simp [hR],
                by simp, ?_⟩
              exact ⟨[], liftCells R ++ [.nt .rmark], _, hrule,
                by simp [liftCells], by simp [liftCells]⟩
          | append_singleton L' c₀ =>
              have hcfgL : cfg.left = c₀.2 :: (L'.map Prod.snd).reverse := by
                simpa [hLcase] using hL.symm
              simp only [hcfgL, Option.some.injEq] at hstep
              subst hstep
              have hrule : ⟨[cellSym c₀.1 c₀.2, .nt (.state cfg.state), cellSym c.1 c.2],
                  [.nt (.state q'), cellSym c₀.1 c₀.2, cellSym c.1 s']⟩ ∈
                  (tmToType0 M).rules := by
                unfold tmToType0 tmToType0Rules
                simp only [List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                  true_and]
                left; left; left; left; left; left; right
                exact ⟨cfg.state, c₀, mem_allCells c₀, c, mem_allCells c, by simp [hd_c]⟩
              refine ⟨L', c₀, (c.1, s') :: R, rfl, rfl, by simp [hR],
                by simp [List.append_assoc], ?_⟩
              exact ⟨[.nt .lmark] ++ liftCells L', liftCells R ++ [.nt .rmark], _, hrule,
                by simp [liftCells, List.append_assoc], by simp [liftCells, List.append_assoc]⟩

/-- Phase-3 completeness: sweeping `cleanL` left across `u`. -/
theorem tmToType0_phase3_cleanL {Q Γ α : Type*} [Fintype Q] [Fintype Γ] [Fintype α]
    (M : ChomTM Q Γ α) (u v : List (Option α × Γ)) :
    Derives (tmToType0 M)
      ([.nt .lmark] ++ liftCells (Q := Q) u ++ [.nt .cleanL] ++ liftCells v ++ [.nt .rmark])
      ([.nt .lmark, .nt .cleanL] ++ liftCells (u ++ v) ++ [.nt .rmark]) := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
      simpa [liftCells, List.append_assoc] using derives_refl (tmToType0 M) _
  | append_singleton u' c ih =>
      have hrule : ⟨[cellSym c.1 c.2, .nt .cleanL], [.nt .cleanL, cellSym c.1 c.2]⟩ ∈
          (tmToType0 M).rules := by
        simp [tmToType0, tmToType0Rules, mem_allCells]
      have hstep : Step (tmToType0 M)
          ([.nt .lmark] ++ liftCells (Q := Q) (u' ++ [c]) ++ [.nt .cleanL] ++ liftCells v ++
            [.nt .rmark])
          ([.nt .lmark] ++ liftCells (Q := Q) u' ++ [.nt .cleanL] ++ liftCells (c :: v) ++
            [.nt .rmark]) :=
        ⟨[.nt .lmark] ++ liftCells u', liftCells v ++ [.nt .rmark], _, hrule,
          by simp [liftCells, List.append_assoc], by simp [liftCells, List.append_assoc]⟩
      simpa [List.append_assoc] using derives_trans (derives_single hstep) (ih (c :: v))

/-- Phase-3 completeness: sweeping `cleanR` right across `v` emits `(track1 v).map Sym.term`
and erases `⊣`. -/
theorem tmToType0_phase3_cleanR {Q Γ α : Type*} [Fintype Q] [Fintype Γ] [Fintype α]
    (M : ChomTM Q Γ α) (v : List (Option α × Γ)) :
    Derives (tmToType0 M)
      ([.nt .cleanR] ++ liftCells (Q := Q) v ++ [.nt .rmark])
      ((track1 v).map Sym.term) := by
  induction v with
  | nil =>
      have hrule : ⟨[.nt .cleanR, .nt .rmark], []⟩ ∈ (tmToType0 M).rules := by
        simp [tmToType0, tmToType0Rules]
      exact derives_single ⟨[], [], _, hrule, by simp [liftCells], by simp [track1]⟩
  | cons c rest ih =>
      cases ho : c.1 with
      | none =>
          have hrule : ⟨[.nt .cleanR, cellSym none c.2], [.nt .cleanR]⟩ ∈
              (tmToType0 M).rules := by
            unfold tmToType0 tmToType0Rules
            simp only [List.mem_append, List.mem_map]
            left; right
            refine ⟨c, mem_allCells c, ?_⟩
            simp [ho]
          have hstep : Step (tmToType0 M)
              ([.nt .cleanR] ++ liftCells (Q := Q) (c :: rest) ++ [.nt .rmark])
              ([.nt .cleanR] ++ liftCells (Q := Q) rest ++ [.nt .rmark]) :=
            ⟨[], liftCells rest ++ [.nt .rmark], _, hrule,
              by simp [liftCells, ho], by simp⟩
          simpa [track1, ho] using derives_trans (derives_single hstep) ih
      | some a =>
          have hrule : ⟨[.nt .cleanR, cellSym (some a) c.2], [.term a, .nt .cleanR]⟩ ∈
              (tmToType0 M).rules := by
            unfold tmToType0 tmToType0Rules
            simp only [List.mem_append, List.mem_map]
            left; right
            refine ⟨c, mem_allCells c, ?_⟩
            simp [ho]
          have hstep : Step (tmToType0 M)
              ([.nt .cleanR] ++ liftCells (Q := Q) (c :: rest) ++ [.nt .rmark])
              ([.term a] ++ ([.nt .cleanR] ++ liftCells (Q := Q) rest ++ [.nt .rmark])) :=
            ⟨[], liftCells rest ++ [.nt .rmark], _, hrule,
              by simp [liftCells, ho], by simp⟩
          have htail : Derives (tmToType0 M)
              ([.term a] ++ ([.nt .cleanR] ++ liftCells (Q := Q) rest ++ [.nt .rmark]))
              ([.term a] ++ (track1 rest).map Sym.term) := by
            simpa using derives_context [.term a] [] ih
          simpa [track1, ho] using derives_trans (derives_single hstep) htail

/-- Completeness of `tmToType0 M`: every word accepted by `M` is generated by `tmToType0 M`. -/
theorem tmToType0_complete {Q Γ α : Type*} [Fintype Q] [Fintype Γ] [Fintype α]
    (M : ChomTM Q Γ α) {w : List α} (hacc : M.Accepts w) :
    w ∈ (tmToType0 M).lang := by
  change Derives (tmToType0 M) [.nt .initS] (w.map Sym.term)
  -- Phase 1: `[initS] →* [⊢, state M.start, c₀, ..., ⊣]`
  have hInitRule : ⟨[.nt .initS], [.nt .lmark, .nt .genMore]⟩ ∈ (tmToType0 M).rules := by
    simp [tmToType0, tmToType0Rules]
  have hEndRule : ⟨[.nt .genMore], [.nt .genEnd, .nt .rmark]⟩ ∈ (tmToType0 M).rules := by
    simp [tmToType0, tmToType0Rules]
  let wCells : List (Option α × Γ) := w.map fun a => (some a, M.embed a)
  have hp1_to_rew : Derives (tmToType0 M) [.nt .initS]
      ([.nt .lmark, .nt .genEnd] ++ liftCells wCells ++ [.nt .rmark]) := by
    have h1 : Derives (tmToType0 M) [.nt .initS] [.nt .lmark, .nt .genMore] :=
      derives_single ⟨[], [], _, hInitRule, rfl, rfl⟩
    have h2 := tmToType0_phase1_gen M w
    have h3 : Step (tmToType0 M)
        ([.nt .lmark] ++ liftCells wCells ++ [.nt .genMore])
        ([.nt .lmark] ++ liftCells wCells ++ [.nt .genEnd] ++ liftCells [] ++ [.nt .rmark]) :=
      ⟨[.nt .lmark] ++ liftCells wCells, [], _, hEndRule, by simp, by simp [liftCells]⟩
    have h4 := tmToType0_phase1_rewind M wCells []
    simpa [List.append_nil] using derives_trans (derives_trans (derives_trans h1 h2) (derives_single h3)) h4
  -- Spawn `M.start` at cell 0 (distinguishing `w = []` vs `w = a :: ws`)
  have hphase1 : ∃ c₀ R₀,
      c₀.2 = (M.init w).head ∧
      R₀.map Prod.snd = (M.init w).right ∧
      track1 ([c₀] ++ R₀) = w ∧
      Derives (tmToType0 M) [.nt .initS]
        ([.nt .lmark] ++ liftCells (Q := Q) [] ++
          [.nt (.state (M.init w).state), cellSym c₀.1 c₀.2] ++ liftCells R₀ ++ [.nt .rmark]) := by
    cases w with
    | nil =>
        have hStartEmpty : ⟨[.nt .lmark, .nt .genEnd, .nt .rmark],
            [.nt .lmark, .nt (.state M.start), cellSym none M.blank, .nt .rmark]⟩ ∈
            (tmToType0 M).rules := by
          simp [tmToType0, tmToType0Rules]
        refine ⟨(none, M.blank), [], rfl, rfl, rfl, ?_⟩
        have hstep : Step (tmToType0 M)
            ([.nt .lmark, .nt .genEnd] ++ liftCells wCells ++ [.nt .rmark])
            ([.nt .lmark, .nt (.state M.start), cellSym none M.blank, .nt .rmark]) :=
          ⟨[], [], _, hStartEmpty, by simp [wCells, liftCells], by simp⟩
        simpa [ChomTM.init, liftCells] using derives_trans hp1_to_rew (derives_single hstep)
    | cons a ws =>
        have hStartNE : ⟨[.nt .lmark, .nt .genEnd, cellSym (some a) (M.embed a)],
            [.nt .lmark, .nt (.state M.start), cellSym (some a) (M.embed a)]⟩ ∈
            (tmToType0 M).rules := by
          simp [tmToType0, tmToType0Rules, mem_allCells]
        refine ⟨(some a, M.embed a), ws.map (fun b => (some b, M.embed b)), rfl, ?_, ?_, ?_⟩
        · simp [ChomTM.init]
        · simp
        · have hstep : Step (tmToType0 M)
              ([.nt .lmark, .nt .genEnd] ++ liftCells wCells ++ [.nt .rmark])
              ([.nt .lmark, .nt (.state M.start), cellSym (some a) (M.embed a)] ++
                liftCells (ws.map fun b => (some b, M.embed b)) ++ [.nt .rmark]) :=
            ⟨[], liftCells (ws.map fun b => (some b, M.embed b)) ++ [.nt .rmark], _, hStartNE,
              by simp [wCells, liftCells], by simp⟩
          simpa [ChomTM.init, liftCells] using
            derives_trans hp1_to_rew (derives_single hstep)
  rcases hphase1 with ⟨c₀, R₀, hH₀, hR₀, hT₀, hd1⟩
  -- Phase 2: Induct over `M.Reaches (M.init w) cfg`
  rcases hacc with ⟨cfg_acc, hreach, hstate_acc⟩
  have hphase2 : ∀ cfg, M.Reaches (M.init w) cfg →
      ∃ L c R,
        (L.map Prod.snd).reverse = cfg.left ∧
        c.2 = cfg.head ∧
        R.map Prod.snd = cfg.right ∧
        track1 (L ++ [c] ++ R) = w ∧
        Derives (tmToType0 M) [.nt .initS]
          ([.nt .lmark] ++ liftCells (Q := Q) L ++
            [.nt (.state cfg.state), cellSym c.1 c.2] ++ liftCells R ++ [.nt .rmark]) := by
    intro cfg hr
    induction hr with
    | refl =>
        have hL₀ : (([ ] : List (Option α × Γ)).map Prod.snd).reverse = (M.init w).left := by
          cases w <;> rfl
        exact ⟨[], c₀, R₀, hL₀, hH₀, hR₀, by simpa using hT₀, hd1⟩
    | tail _ hstep ih =>
        rcases ih with ⟨L, c, R, hL, hH, hR, hT, hd⟩
        rcases tmToType0_phase2_step M hstep hL hH hR with
          ⟨L', c', R', hL', hH', hR', hT', hst⟩
        exact ⟨L', c', R', hL', hH', hR', hT'.trans hT, derives_trans hd (derives_single hst)⟩
  rcases hphase2 cfg_acc hreach with ⟨L, c, R, -, -, -, hT, hd2⟩
  -- Phase 3: `state M.accept → cleanL →* cleanR →* w.map Sym.term`
  have hP3Start : ⟨[.nt (.state M.accept)], [.nt .cleanL]⟩ ∈ (tmToType0 M).rules := by
    simp [tmToType0, tmToType0Rules]
  have hP3Turn : ⟨[.nt .lmark, .nt .cleanL], [.nt .cleanR]⟩ ∈ (tmToType0 M).rules := by
    simp [tmToType0, tmToType0Rules]
  rw [hstate_acc] at hd2
  have hs1 : Step (tmToType0 M)
      ([.nt .lmark] ++ liftCells (Q := Q) L ++ [.nt (.state M.accept), cellSym c.1 c.2] ++
        liftCells R ++ [.nt .rmark])
      ([.nt .lmark] ++ liftCells (Q := Q) L ++ [.nt .cleanL] ++ liftCells (c :: R) ++ [.nt .rmark]) :=
    ⟨[.nt .lmark] ++ liftCells L, [cellSym c.1 c.2] ++ liftCells R ++ [.nt .rmark], _, hP3Start,
      by simp [List.append_assoc], by simp [liftCells, List.append_assoc]⟩
  have hs2 := tmToType0_phase3_cleanL M L (c :: R)
  have hs3 : Step (tmToType0 M)
      ([.nt .lmark, .nt .cleanL] ++ liftCells (L ++ (c :: R)) ++ [.nt .rmark])
      ([.nt .cleanR] ++ liftCells (L ++ (c :: R)) ++ [.nt .rmark]) :=
    ⟨[], liftCells (L ++ (c :: R)) ++ [.nt .rmark], _, hP3Turn, by simp, by simp⟩
  have hs4 := tmToType0_phase3_cleanR M (L ++ (c :: R))
  have hTw : track1 (L ++ (c :: R)) = w := by simpa [List.append_assoc] using hT
  rw [hTw] at hs4
  exact derives_trans (derives_trans (derives_trans (derives_trans hd2 (derives_single hs1)) hs2)
    (derives_single hs3)) hs4

/-- Seven-stage soundness invariant for every sentential form reachable in `tmToType0 M`. -/
inductive ValidForm {Q Γ α : Type*} (M : ChomTM Q Γ α) : List (Sym (TMNT Q Γ α) α) → Prop
  | init : ValidForm M [.nt .initS]
  | gen (w : List α) :
      ValidForm M ([.nt .lmark] ++ liftCells (Q := Q) (w.map fun a => (some a, M.embed a)) ++
        [.nt .genMore])
  | rewind (u v : List (Option α × Γ)) (w : List α) :
      u ++ v = w.map (fun a => (some a, M.embed a)) →
      ValidForm M ([.nt .lmark] ++ liftCells (Q := Q) u ++ [.nt .genEnd] ++ liftCells v ++
        [.nt .rmark])
  | sim (w : List α) (cfg : TMCfg Q Γ) (L R : List (Option α × Γ)) (c : Option α × Γ) :
      M.Reaches (M.init w) cfg →
      (L.map Prod.snd).reverse = cfg.left →
      c.2 = cfg.head →
      R.map Prod.snd = cfg.right →
      track1 (L ++ [c] ++ R) = w →
      ValidForm M ([.nt .lmark] ++ liftCells (Q := Q) L ++
        [.nt (.state cfg.state), cellSym c.1 c.2] ++ liftCells R ++ [.nt .rmark])
  | cleanL (w : List α) (u v : List (Option α × Γ)) :
      M.Accepts w →
      track1 (u ++ v) = w →
      ValidForm M ([.nt .lmark] ++ liftCells (Q := Q) u ++ [.nt .cleanL] ++ liftCells v ++
        [.nt .rmark])
  | cleanR (w p : List α) (v : List (Option α × Γ)) :
      M.Accepts w →
      p ++ track1 v = w →
      ValidForm M (p.map Sym.term ++ [.nt .cleanR] ++ liftCells (Q := Q) v ++ [.nt .rmark])
  | done (w : List α) :
      M.Accepts w →
      ValidForm M (w.map Sym.term)

/-- Helper: every list `[.nt .lmark] ++ liftCells u` has `isCtrlSym = false` everywhere. -/
theorem no_ctrl_lmark_cells {Q Γ α : Type*} (u : List (Option α × Γ)) :
    ∀ x ∈ ([.nt .lmark] ++ liftCells (Q := Q) u : List (Sym (TMNT Q Γ α) α)),
      isCtrlSym x = false := by
  intro x hx
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with rfl | h
  · rfl
  · exact isCtrlSym_liftCells_false u h

/-- Helper: every list `liftCells v ++ [.nt .rmark]` has `isCtrlSym = false` everywhere. -/
theorem no_ctrl_cells_rmark {Q Γ α : Type*} (v : List (Option α × Γ)) :
    ∀ x ∈ (liftCells (Q := Q) v ++ [.nt .rmark] : List (Sym (TMNT Q Γ α) α)),
      isCtrlSym x = false := by
  intro x hx
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with h | rfl
  · exact isCtrlSym_liftCells_false v h
  · rfl

/-- Helper: if `lmark` does not appear in `liftCells u`, then `liftCells` is injective. -/
theorem liftCells_injective {Q Γ α : Type*} :
    Function.Injective (liftCells (Q := Q) (Γ := Γ) (α := α)) := by
  refine List.map_injective_iff.2 ?_
  intro ⟨o₁, s₁⟩ ⟨o₂, s₂⟩ h
  simp only [cellSym, Sym.nt.injEq, TMNT.cell.injEq] at h
  exact Prod.ext h.1 h.2

/-- Helper: splitting a `liftCells u` suffix `[cellSym c.1 c.2]` off `[.nt .lmark] ++ liftCells u`. -/
theorem lmark_liftCells_eq_append_cell {Q Γ α : Type*} {u : List (Option α × Γ)}
    {p : List (Sym (TMNT Q Γ α) α)} {c : Option α × Γ}
    (h : [.nt .lmark] ++ liftCells (Q := Q) u = p ++ [cellSym c.1 c.2]) :
    ∃ u', u = u' ++ [c] ∧ p = [.nt .lmark] ++ liftCells u' := by
  cases u using List.reverseRecOn with
  | nil =>
      have := congrArg List.getLast? h
      simp [liftCells, cellSym] at this
  | append_singleton u' c' =>
      have h' : ([.nt .lmark] ++ liftCells (Q := Q) u') ++ [cellSym c'.1 c'.2] =
          p ++ [cellSym c.1 c.2] := by
        simpa [liftCells, List.append_assoc] using h
      have hlast := congrArg List.getLast? h'
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq, cellSym, Sym.nt.injEq, TMNT.cell.injEq] at hlast
      have hcc' : c' = c := Prod.ext hlast.1 hlast.2
      subst hcc'
      have hpref := List.append_cancel_right h'
      exact ⟨u', rfl, hpref.symm⟩

/-- Helper: splitting a `liftCells v` prefix `[cellSym c.1 c.2]` off `liftCells v ++ [.nt .rmark]`. -/
theorem liftCells_rmark_eq_cell_append {Q Γ α : Type*} {v : List (Option α × Γ)}
    {s : List (Sym (TMNT Q Γ α) α)} {c : Option α × Γ}
    (h : liftCells (Q := Q) v ++ [.nt .rmark] = [cellSym c.1 c.2] ++ s) :
    ∃ v', v = c :: v' ∧ s = liftCells v' ++ [.nt .rmark] := by
  cases v with
  | nil => simp [liftCells, cellSym] at h
  | cons c' v' =>
      simp only [liftCells, List.map_cons, List.cons_append, List.nil_append,
        List.cons.injEq, cellSym, Sym.nt.injEq, TMNT.cell.injEq] at h
      have hcc' : c' = c := Prod.ext h.1.1 h.1.2
      subst hcc'
      exact ⟨v', rfl, h.2.symm⟩

/-- Helper: `liftCells v ++ [.nt .rmark] = [.nt .rmark] ++ s` implies `v = []` and `s = []`. -/
theorem liftCells_rmark_eq_rmark_append {Q Γ α : Type*} {v : List (Option α × Γ)}
    {s : List (Sym (TMNT Q Γ α) α)}
    (h : liftCells (Q := Q) v ++ [.nt .rmark] = [.nt .rmark] ++ s) :
    v = [] ∧ s = [] := by
  cases v with
  | nil => simp [liftCells] at h; exact ⟨rfl, h⟩
  | cons c v' => simp [liftCells, cellSym] at h

/-- Helper: `[.nt .lmark] ++ liftCells u = p ++ [.nt .lmark]` implies `u = []` and `p = []`. -/
theorem lmark_liftCells_eq_append_lmark {Q Γ α : Type*} {u : List (Option α × Γ)}
    {p : List (Sym (TMNT Q Γ α) α)}
    (h : [.nt .lmark] ++ liftCells (Q := Q) u = p ++ [.nt .lmark]) :
    u = [] ∧ p = [] := by
  cases u using List.reverseRecOn with
  | nil =>
      simp only [liftCells, List.map_nil, List.append_nil] at h
      have hlen := congrArg List.length h
      simp at hlen
      exact ⟨rfl, hlen⟩
  | append_singleton u' c =>
      have h' : ([.nt .lmark] ++ liftCells (Q := Q) u') ++ [cellSym c.1 c.2] =
          p ++ [.nt .lmark] := by
        simpa [liftCells, List.append_assoc] using h
      have hlast := congrArg List.getLast? h'
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq, cellSym] at hlast
      cases hlast

/-- Every rule of `tmToType0 M` decomposes its LHS as `l₁ ++ [ctrl] ++ l₂` with `isCtrlSym ctrl = true`. -/
theorem tmToType0_rule_cases {Q Γ α : Type*} [Fintype Q] [Fintype Γ] [Fintype α]
    (M : ChomTM Q Γ α) {r : PSRule (TMNT Q Γ α) α} (hr : r ∈ (tmToType0 M).rules) :
    (r = ⟨[.nt .initS], [.nt .lmark, .nt .genMore]⟩) ∨
    (∃ a : α, r = ⟨[.nt .genMore], [cellSym (some a) (M.embed a), .nt .genMore]⟩) ∨
    (r = ⟨[.nt .genMore], [.nt .genEnd, .nt .rmark]⟩) ∨
    (∃ c : Option α × Γ, r = ⟨[cellSym c.1 c.2, .nt .genEnd], [.nt .genEnd, cellSym c.1 c.2]⟩) ∨
    (∃ c : Option α × Γ, r = ⟨[.nt .lmark, .nt .genEnd, cellSym c.1 c.2],
      [.nt .lmark, .nt (.state M.start), cellSym c.1 c.2]⟩) ∨
    (r = ⟨[.nt .lmark, .nt .genEnd, .nt .rmark],
      [.nt .lmark, .nt (.state M.start), cellSym none M.blank, .nt .rmark]⟩) ∨
    (∃ (q q' : Q) (s' : Γ) (c : Option α × Γ), M.delta q c.2 = some (q', s', .stay) ∧
      r = ⟨[.nt (.state q), cellSym c.1 c.2], [.nt (.state q'), cellSym c.1 s']⟩) ∨
    (∃ (q q' : Q) (s' : Γ) (c₁ c₂ : Option α × Γ), M.delta q c₁.2 = some (q', s', .right) ∧
      r = ⟨[.nt (.state q), cellSym c₁.1 c₁.2, cellSym c₂.1 c₂.2],
        [cellSym c₁.1 s', .nt (.state q'), cellSym c₂.1 c₂.2]⟩) ∨
    (∃ (q q' : Q) (s' : Γ) (c₁ : Option α × Γ), M.delta q c₁.2 = some (q', s', .right) ∧
      r = ⟨[.nt (.state q), cellSym c₁.1 c₁.2, .nt .rmark],
        [cellSym c₁.1 s', .nt (.state q'), cellSym none M.blank, .nt .rmark]⟩) ∨
    (∃ (q q' : Q) (s' : Γ) (c₀ c₁ : Option α × Γ), M.delta q c₁.2 = some (q', s', .left) ∧
      r = ⟨[cellSym c₀.1 c₀.2, .nt (.state q), cellSym c₁.1 c₁.2],
        [.nt (.state q'), cellSym c₀.1 c₀.2, cellSym c₁.1 s']⟩) ∨
    (∃ (q q' : Q) (s' : Γ) (c₁ : Option α × Γ), M.delta q c₁.2 = some (q', s', .left) ∧
      r = ⟨[.nt .lmark, .nt (.state q), cellSym c₁.1 c₁.2],
        [.nt .lmark, .nt (.state q'), cellSym none M.blank, cellSym c₁.1 s']⟩) ∨
    (r = ⟨[.nt (.state M.accept)], [.nt .cleanL]⟩) ∨
    (∃ c : Option α × Γ, r = ⟨[cellSym c.1 c.2, .nt .cleanL], [.nt .cleanL, cellSym c.1 c.2]⟩) ∨
    (r = ⟨[.nt .lmark, .nt .cleanL], [.nt .cleanR]⟩) ∨
    (∃ (a : α) (s : Γ), r = ⟨[.nt .cleanR, cellSym (some a) s], [.term a, .nt .cleanR]⟩) ∨
    (∃ s : Γ, r = ⟨[.nt .cleanR, cellSym none s], [.nt .cleanR]⟩) ∨
    (r = ⟨[.nt .cleanR, .nt .rmark], []⟩) := by
  unfold tmToType0 tmToType0Rules at hr
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton] at hr
  rcases hr with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact Or.inl h
  · rcases h with ⟨a, -, rfl⟩; exact Or.inr (Or.inl ⟨a, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · rcases h with ⟨c, -, rfl⟩; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩)))
  · rcases h with ⟨c, -, rfl⟩; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · rcases h with ⟨q, -, c, -, h⟩
    cases hd : M.delta q c.2 with
    | none => simp [hd] at h
    | some val =>
        rcases val with ⟨q', s', d⟩; cases d <;> simp [hd] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, q', s', c, hd, h⟩))))))
  · rcases h with ⟨q, -, c₁, -, c₂, -, h⟩
    cases hd : M.delta q c₁.2 with
    | none => simp [hd] at h
    | some val =>
        rcases val with ⟨q', s', d⟩; cases d <;> simp [hd] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨q, q', s', c₁, c₂, hd, h⟩)))))))
  · rcases h with ⟨q, -, c₁, -, h⟩
    cases hd : M.delta q c₁.2 with
    | none => simp [hd] at h
    | some val =>
        rcases val with ⟨q', s', d⟩; cases d <;> simp [hd] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨q, q', s', c₁, hd, h⟩))))))))
  · rcases h with ⟨q, -, c₀, -, c₁, -, h⟩
    cases hd : M.delta q c₁.2 with
    | none => simp [hd] at h
    | some val =>
        rcases val with ⟨q', s', d⟩; cases d <;> simp [hd] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨q, q', s', c₀, c₁, hd, h⟩)))))))))
  · rcases h with ⟨q, -, c₁, -, h⟩
    cases hd : M.delta q c₁.2 with
    | none => simp [hd] at h
    | some val =>
        rcases val with ⟨q', s', d⟩; cases d <;> simp [hd] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨q, q', s', c₁, hd, h⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl h)))))))))))
  · rcases h with ⟨c, -, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
  · rcases h with ⟨c, -, h⟩
    cases ho : c.1 with
    | some a =>
        simp [ho] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, c.2, h.symm⟩))))))))))))))
    | none =>
        simp [ho] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c.2, h.symm⟩)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))))))

/-- Every single derivation step of `tmToType0 M` preserves `ValidForm M`. -/
theorem validForm_step {Q Γ α : Type*} [Fintype Q] [Fintype Γ] [Fintype α]
    (M : ChomTM Q Γ α) {u v : List (Sym (TMNT Q Γ α) α)}
    (hu : ValidForm M u) (hstep : Step (tmToType0 M) u v) : ValidForm M v := by
  rcases hstep with ⟨p, s, r, hr, hsplit, rfl⟩
  have hcases := tmToType0_rule_cases M hr
  -- Dispatch by the unique control symbol in `u`!
  cases hu with
  | init =>
      have hpin : ∀ l₁ l₂ c', isCtrlSym c' = true →
          [.nt .initS] = p ++ (l₁ ++ [c'] ++ l₂) ++ s →
          p = [] ∧ l₁ = [] ∧ c' = .nt .initS ∧ l₂ = [] ∧ s = [] := by
        intro l₁ l₂ c' hc' heq
        have h' := unique_ctrl_split (a := []) (b := []) (c := .nt .initS)
          (by simp) rfl (by simp) hc' (by simpa using heq)
        rcases h' with ⟨hpl, hc, hls⟩
        have hp : p = [] := (List.append_eq_nil_iff.1 hpl.symm).1
        have hl1 : l₁ = [] := (List.append_eq_nil_iff.1 hpl.symm).2
        have hl2 : l₂ = [] := (List.append_eq_nil_iff.1 hls.symm).1
        have hs : s = [] := (List.append_eq_nil_iff.1 hls.symm).2
        exact ⟨hp, hl1, hc.symm, hl2, hs⟩
      rcases hcases with rfl | ⟨a, rfl⟩ | rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl |
        ⟨q, q', s', c, -, rfl⟩ | ⟨q, q', s', c₁, c₂, -, rfl⟩ | ⟨q, q', s', c₁, -, rfl⟩ |
        ⟨q, q', s', c₀, c₁, -, rfl⟩ | ⟨q, q', s', c₁, -, rfl⟩ | rfl | ⟨c, rfl⟩ | rfl |
        ⟨a, s₀, rfl⟩ | ⟨s₀, rfl⟩ | rfl
      · rcases hpin [] [] (.nt .initS) rfl (by simpa using hsplit) with ⟨rfl, -, -, -, rfl⟩
        simpa [liftCells] using ValidForm.gen (M := M) []
      all_goals
        first
        | (rcases hpin [] [] _ rfl (by simpa using hsplit) with ⟨-, -, hc, -, -⟩; cases hc)
        | (rcases hpin [_] [] _ rfl (by simpa using hsplit) with ⟨-, hl1, -, -, -⟩; cases hl1)
        | (rcases hpin [_] [_] _ rfl (by simpa using hsplit) with ⟨-, hl1, -, -, -⟩; cases hl1)
        | (rcases hpin [] [_] _ rfl (by simpa using hsplit) with ⟨-, -, hc, -, -⟩; cases hc)
        | (rcases hpin [] [_, _] _ rfl (by simpa using hsplit) with ⟨-, -, hc, -, -⟩; cases hc)
  | gen w =>
      let cells := w.map (fun a => (some a, M.embed a))
      have hpin : ∀ l₁ l₂ c', isCtrlSym c' = true →
          ([.nt .lmark] ++ liftCells (Q := Q) cells ++ [.nt .genMore]) =
            p ++ (l₁ ++ [c'] ++ l₂) ++ s →
          [.nt .lmark] ++ liftCells (Q := Q) cells = p ++ l₁ ∧
          c' = .nt .genMore ∧ [] = l₂ ++ s := by
        intro l₁ l₂ c' hc' heq
        have h' := unique_ctrl_split (a := [.nt .lmark] ++ liftCells cells) (b := [])
          (c := .nt .genMore) (no_ctrl_lmark_cells cells) rfl (by simp) hc'
          (by simpa [List.append_assoc] using heq)
        exact ⟨h'.1, h'.2.1.symm, h'.2.2⟩
      rcases hcases with rfl | ⟨a, rfl⟩ | rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl |
        ⟨q, q', s', c, -, rfl⟩ | ⟨q, q', s', c₁, c₂, -, rfl⟩ | ⟨q, q', s', c₁, -, rfl⟩ |
        ⟨q, q', s', c₀, c₁, -, rfl⟩ | ⟨q, q', s', c₁, -, rfl⟩ | rfl | ⟨c, rfl⟩ | rfl |
        ⟨a, s₀, rfl⟩ | ⟨s₀, rfl⟩ | rfl
      · rcases hpin [] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [] [] (.nt .genMore) rfl (by simpa using hsplit) with ⟨hp, -, hs⟩
        simp only [List.append_nil] at hp
        simp only [List.nil_append] at hs
        rw [← hp, ← hs]
        simpa [cells, liftCells, List.append_assoc] using ValidForm.gen (M := M) (w ++ [a])
      · rcases hpin [] [] (.nt .genMore) rfl (by simpa using hsplit) with ⟨hp, -, hs⟩
        simp only [List.append_nil] at hp
        simp only [List.nil_append] at hs
        rw [← hp, ← hs]
        simpa [cells, liftCells, List.append_assoc] using
          ValidForm.rewind (M := M) cells [] w (by simp [cells])
      all_goals
        first
        | (rcases hpin [] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc)
        | (rcases hpin [_] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc)
        | (rcases hpin [_] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc)
        | (rcases hpin [] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc)
        | (rcases hpin [] [_, _] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc)
  | rewind u v w huv =>
      have hpin : ∀ l₁ l₂ c', isCtrlSym c' = true →
          ([.nt .lmark] ++ liftCells (Q := Q) u ++ [.nt .genEnd] ++ liftCells v ++ [.nt .rmark]) =
            p ++ (l₁ ++ [c'] ++ l₂) ++ s →
          [.nt .lmark] ++ liftCells (Q := Q) u = p ++ l₁ ∧
          c' = .nt .genEnd ∧ liftCells (Q := Q) v ++ [.nt .rmark] = l₂ ++ s := by
        intro l₁ l₂ c' hc' heq
        have h' := unique_ctrl_split (a := [.nt .lmark] ++ liftCells u)
          (b := liftCells v ++ [.nt .rmark]) (c := .nt .genEnd)
          (no_ctrl_lmark_cells u) rfl (no_ctrl_cells_rmark v) hc'
          (by simpa [List.append_assoc] using heq)
        exact ⟨h'.1, h'.2.1.symm, h'.2.2⟩
      rcases hcases with rfl | ⟨a, rfl⟩ | rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl |
        ⟨q, q', s', c, -, rfl⟩ | ⟨q, q', s', c₁, c₂, -, rfl⟩ | ⟨q, q', s', c₁, -, rfl⟩ |
        ⟨q, q', s', c₀, c₁, -, rfl⟩ | ⟨q, q', s', c₁, -, rfl⟩ | rfl | ⟨c, rfl⟩ | rfl |
        ⟨a, s₀, rfl⟩ | ⟨s₀, rfl⟩ | rfl
      · rcases hpin [] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · -- `[cell c, genEnd] → [genEnd, cell c]`
        rcases hpin [cellSym c.1 c.2] [] (.nt .genEnd) rfl (by simpa using hsplit) with
          ⟨hp, -, hs⟩
        rcases lmark_liftCells_eq_append_cell hp with ⟨u', rfl, rfl⟩
        simp only [List.nil_append] at hs
        rw [← hs]
        have huv' : u' ++ (c :: v) = w.map (fun a => (some a, M.embed a)) := by
          simpa [List.append_assoc] using huv
        simpa [liftCells, List.append_assoc] using ValidForm.rewind (M := M) u' (c :: v) w huv'
      · -- `[lmark, genEnd, cell c] → [lmark, state start, cell c]`
        rcases hpin [.nt .lmark] [cellSym c.1 c.2] (.nt .genEnd) rfl (by simpa using hsplit) with
          ⟨hp, -, hs⟩
        rcases lmark_liftCells_eq_append_lmark hp with ⟨rfl, rfl⟩
        rcases liftCells_rmark_eq_cell_append hs with ⟨v', rfl, rfl⟩
        simp only [List.nil_append] at huv
        cases w with
        | nil => simp at huv
        | cons a ws =>
            simp only [List.map_cons, List.cons.injEq] at huv
            rcases huv with ⟨rfl, rfl⟩
            have hT : track1 ([] ++ [(some a, M.embed a)] ++
                ws.map (fun b => (some b, M.embed b))) = a :: ws := by
              simp
            simpa [liftCells, ChomTM.init] using
              ValidForm.sim (M := M) (a :: ws) (M.init (a :: ws)) []
                (ws.map fun b => (some b, M.embed b)) (some a, M.embed a)
                Relation.ReflTransGen.refl rfl rfl
                (by simp [ChomTM.init]) hT
      · -- `[lmark, genEnd, rmark] → [lmark, state start, (none, blank), rmark]`
        rcases hpin [.nt .lmark] [.nt .rmark] (.nt .genEnd) rfl (by simpa using hsplit) with
          ⟨hp, -, hs⟩
        rcases lmark_liftCells_eq_append_lmark hp with ⟨rfl, rfl⟩
        rcases liftCells_rmark_eq_rmark_append hs with ⟨rfl, rfl⟩
        simp only [List.nil_append] at huv
        have hw : w = [] := by
          cases w with
          | nil => rfl
          | cons _ _ => simp at huv
        subst hw
        simpa [liftCells, ChomTM.init, List.append_assoc] using
          ValidForm.sim (M := M) [] (M.init []) [] [] (none, M.blank)
            Relation.ReflTransGen.refl rfl rfl rfl rfl
      all_goals
        first
        | (rcases hpin [] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc)
        | (rcases hpin [_] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc)
        | (rcases hpin [_] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc)
        | (rcases hpin [] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc)
        | (rcases hpin [] [_, _] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc)
  | sim w cfg L R c hreach hL hH hR hT =>
      have hpin : ∀ l₁ l₂ c', isCtrlSym c' = true →
          ([.nt .lmark] ++ liftCells (Q := Q) L ++
            [.nt (.state cfg.state), cellSym c.1 c.2] ++ liftCells R ++ [.nt .rmark]) =
            p ++ (l₁ ++ [c'] ++ l₂) ++ s →
          [.nt .lmark] ++ liftCells (Q := Q) L = p ++ l₁ ∧
          c' = .nt (.state cfg.state) ∧
          liftCells (Q := Q) (c :: R) ++ [.nt .rmark] = l₂ ++ s := by
        intro l₁ l₂ c' hc' heq
        have h' := unique_ctrl_split (a := [.nt .lmark] ++ liftCells L)
          (b := liftCells (c :: R) ++ [.nt .rmark]) (c := .nt (.state cfg.state))
          (no_ctrl_lmark_cells L) rfl (no_ctrl_cells_rmark (c :: R)) hc'
          (by simpa [liftCells, List.append_assoc] using heq)
        exact ⟨h'.1, h'.2.1.symm, h'.2.2⟩
      rcases hcases with rfl | ⟨a, rfl⟩ | rfl | ⟨c₀, rfl⟩ | ⟨c₀, rfl⟩ | rfl |
        ⟨q, q', s', c₁, hdelta, rfl⟩ | ⟨q, q', s', c₁, c₂, hdelta, rfl⟩ |
        ⟨q, q', s', c₁, hdelta, rfl⟩ | ⟨q, q', s', c₀, c₁, hdelta, rfl⟩ |
        ⟨q, q', s', c₁, hdelta, rfl⟩ | rfl | ⟨c₀, rfl⟩ | rfl |
        ⟨a, s₀, rfl⟩ | ⟨s₀, rfl⟩ | rfl
      · rcases hpin [] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [_] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [_] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [_] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · -- p2Stay
        rcases hpin [] [cellSym c₁.1 c₁.2] (.nt (.state q)) rfl (by simpa using hsplit) with
          ⟨hp, hq, hs⟩
        have hq' : q = cfg.state := TMNT.state.inj (Sym.nt.inj hq)
        subst hq'
        simp only [List.append_nil] at hp
        rcases liftCells_rmark_eq_cell_append hs with ⟨R', hR', rfl⟩
        simp only [List.cons.injEq] at hR'
        rcases hR' with ⟨rfl, rfl⟩
        have hst : M.StepRel cfg ⟨q', cfg.left, s', cfg.right⟩ := by
          unfold ChomTM.StepRel ChomTM.step
          rw [← hH, hdelta]
        rw [← hp]
        simpa [List.append_assoc] using ValidForm.sim (M := M) w
          ⟨q', cfg.left, s', cfg.right⟩ L R (c.1, s')
          (Relation.ReflTransGen.tail hreach hst) hL rfl hR
          (by simpa using hT)
      · -- p2RightInner
        rcases hpin [] [cellSym c₁.1 c₁.2, cellSym c₂.1 c₂.2] (.nt (.state q)) rfl
            (by simpa [List.append_assoc] using hsplit) with ⟨hp, hq, hs⟩
        have hq' : q = cfg.state := TMNT.state.inj (Sym.nt.inj hq)
        subst hq'
        simp only [List.append_nil] at hp
        have hs1 : liftCells (Q := Q) (c :: R) ++ [.nt .rmark] =
            [cellSym c₁.1 c₁.2] ++ ([cellSym c₂.1 c₂.2] ++ s) := by
          simpa [List.append_assoc] using hs
        rcases liftCells_rmark_eq_cell_append hs1 with ⟨R1, hR1, hs2⟩
        simp only [List.cons.injEq] at hR1
        rcases hR1 with ⟨rfl, rfl⟩
        rcases liftCells_rmark_eq_cell_append hs2.symm with ⟨R', rfl, rfl⟩
        have hst : M.StepRel cfg ⟨q', s' :: cfg.left, c₂.2, R'.map Prod.snd⟩ := by
          unfold ChomTM.StepRel ChomTM.step
          rw [← hH, hdelta, ← hR]
          simp
        rw [← hp]
        simpa [liftCells, List.append_assoc] using ValidForm.sim (M := M) w
          ⟨q', s' :: cfg.left, c₂.2, R'.map Prod.snd⟩ (L ++ [(c.1, s')]) R' c₂
          (Relation.ReflTransGen.tail hreach hst) (by simp [← hL]) rfl rfl
          (by simpa [List.append_assoc] using hT)
      · -- p2RightBound
        rcases hpin [] [cellSym c₁.1 c₁.2, .nt .rmark] (.nt (.state q)) rfl
            (by simpa [List.append_assoc] using hsplit) with ⟨hp, hq, hs⟩
        have hq' : q = cfg.state := TMNT.state.inj (Sym.nt.inj hq)
        subst hq'
        simp only [List.append_nil] at hp
        have hs1 : liftCells (Q := Q) (c :: R) ++ [.nt .rmark] =
            [cellSym c₁.1 c₁.2] ++ ([.nt .rmark] ++ s) := by
          simpa [List.append_assoc] using hs
        rcases liftCells_rmark_eq_cell_append hs1 with ⟨R1, hR1, hs2⟩
        simp only [List.cons.injEq] at hR1
        rcases hR1 with ⟨rfl, rfl⟩
        rcases liftCells_rmark_eq_rmark_append hs2.symm with ⟨rfl, rfl⟩
        have hst : M.StepRel cfg ⟨q', s' :: cfg.left, M.blank, []⟩ := by
          unfold ChomTM.StepRel ChomTM.step
          rw [← hH, hdelta, ← hR]
          simp
        rw [← hp]
        simpa [liftCells, List.append_assoc] using ValidForm.sim (M := M) w
          ⟨q', s' :: cfg.left, M.blank, []⟩ (L ++ [(c.1, s')]) [] (none, M.blank)
          (Relation.ReflTransGen.tail hreach hst) (by simp [← hL]) rfl rfl
          (by simpa using hT)
      · -- p2LeftInner
        rcases hpin [cellSym c₀.1 c₀.2] [cellSym c₁.1 c₁.2] (.nt (.state q)) rfl
            (by simpa using hsplit) with ⟨hp, hq, hs⟩
        have hq' : q = cfg.state := TMNT.state.inj (Sym.nt.inj hq)
        subst hq'
        rcases lmark_liftCells_eq_append_cell hp with ⟨L', rfl, rfl⟩
        rcases liftCells_rmark_eq_cell_append hs with ⟨R1, hR1, rfl⟩
        simp only [List.cons.injEq] at hR1
        rcases hR1 with ⟨rfl, rfl⟩
        have hL' : cfg.left = c₀.2 :: (L'.map Prod.snd).reverse := by simpa using hL.symm
        have hst : M.StepRel cfg ⟨q', (L'.map Prod.snd).reverse, c₀.2, s' :: cfg.right⟩ := by
          unfold ChomTM.StepRel ChomTM.step
          rw [← hH, hdelta, hL']
        simpa [liftCells, List.append_assoc] using ValidForm.sim (M := M) w
          ⟨q', (L'.map Prod.snd).reverse, c₀.2, s' :: cfg.right⟩ L' ((c.1, s') :: R) c₀
          (Relation.ReflTransGen.tail hreach hst) rfl rfl (by simp [hR])
          (by simpa [List.append_assoc] using hT)
      · -- p2LeftBound
        rcases hpin [.nt .lmark] [cellSym c₁.1 c₁.2] (.nt (.state q)) rfl
            (by simpa using hsplit) with ⟨hp, hq, hs⟩
        have hq' : q = cfg.state := TMNT.state.inj (Sym.nt.inj hq)
        subst hq'
        rcases lmark_liftCells_eq_append_lmark hp with ⟨rfl, rfl⟩
        rcases liftCells_rmark_eq_cell_append hs with ⟨R1, hR1, rfl⟩
        simp only [List.cons.injEq] at hR1
        rcases hR1 with ⟨rfl, rfl⟩
        have hL' : cfg.left = [] := by simpa using hL.symm
        have hst : M.StepRel cfg ⟨q', [], M.blank, s' :: cfg.right⟩ := by
          unfold ChomTM.StepRel ChomTM.step
          rw [← hH, hdelta, hL']
        simpa [liftCells, List.append_assoc] using ValidForm.sim (M := M) w
          ⟨q', [], M.blank, s' :: cfg.right⟩ [] ((c.1, s') :: R) (none, M.blank)
          (Relation.ReflTransGen.tail hreach hst) rfl rfl (by simp [hR])
          (by simpa using hT)
      · -- p3Start (`state M.accept → cleanL`)
        rcases hpin [] [] (.nt (.state M.accept)) rfl (by simpa using hsplit) with ⟨hp, hq, hs⟩
        have hq' : M.accept = cfg.state := TMNT.state.inj (Sym.nt.inj hq)
        simp only [List.append_nil] at hp
        simp only [List.nil_append] at hs
        rw [← hp, ← hs]
        have hacc : M.Accepts w := ⟨cfg, hreach, hq'.symm⟩
        simpa [List.append_assoc] using ValidForm.cleanL (M := M) w L (c :: R) hacc
          (by simpa [List.append_assoc] using hT)
      all_goals
        first
        | (rcases hpin [_] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc)
        | (rcases hpin [] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc)
  | cleanL w u v hacc hT =>
      have hpin : ∀ l₁ l₂ c', isCtrlSym c' = true →
          ([.nt .lmark] ++ liftCells (Q := Q) u ++ [.nt .cleanL] ++ liftCells v ++ [.nt .rmark]) =
            p ++ (l₁ ++ [c'] ++ l₂) ++ s →
          [.nt .lmark] ++ liftCells (Q := Q) u = p ++ l₁ ∧
          c' = .nt .cleanL ∧ liftCells (Q := Q) v ++ [.nt .rmark] = l₂ ++ s := by
        intro l₁ l₂ c' hc' heq
        have h' := unique_ctrl_split (a := [.nt .lmark] ++ liftCells u)
          (b := liftCells v ++ [.nt .rmark]) (c := .nt .cleanL)
          (no_ctrl_lmark_cells u) rfl (no_ctrl_cells_rmark v) hc'
          (by simpa [List.append_assoc] using heq)
        exact ⟨h'.1, h'.2.1.symm, h'.2.2⟩
      rcases hcases with rfl | ⟨a, rfl⟩ | rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl |
        ⟨q, q', s', c, -, rfl⟩ | ⟨q, q', s', c₁, c₂, -, rfl⟩ | ⟨q, q', s', c₁, -, rfl⟩ |
        ⟨q, q', s', c₀, c₁, -, rfl⟩ | ⟨q, q', s', c₁, -, rfl⟩ | rfl | ⟨c, rfl⟩ | rfl |
        ⟨a, s₀, rfl⟩ | ⟨s₀, rfl⟩ | rfl
      · rcases hpin [] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [_] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [_] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [_] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [] [_, _] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [] [_, _] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [_] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [_] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · -- p3SweepL
        rcases hpin [cellSym c.1 c.2] [] (.nt .cleanL) rfl (by simpa using hsplit) with
          ⟨hp, -, hs⟩
        rcases lmark_liftCells_eq_append_cell hp with ⟨u', rfl, rfl⟩
        simp only [List.nil_append] at hs
        rw [← hs]
        simpa [liftCells, List.append_assoc] using ValidForm.cleanL (M := M) w u' (c :: v) hacc
          (by simpa [List.append_assoc] using hT)
      · -- p3Turn
        rcases hpin [.nt .lmark] [] (.nt .cleanL) rfl (by simpa using hsplit) with ⟨hp, -, hs⟩
        rcases lmark_liftCells_eq_append_lmark hp with ⟨rfl, rfl⟩
        simp only [List.nil_append] at hs hT
        rw [← hs]
        simpa [List.append_assoc] using ValidForm.cleanR (M := M) w [] v hacc (by simpa using hT)
      · rcases hpin [] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
  | cleanR w pref v hacc hT =>
      have hpin : ∀ l₁ l₂ c', isCtrlSym c' = true →
          (pref.map Sym.term ++ [.nt .cleanR] ++ liftCells (Q := Q) v ++ [.nt .rmark]) =
            p ++ (l₁ ++ [c'] ++ l₂) ++ s →
          pref.map Sym.term = p ++ l₁ ∧
          c' = .nt .cleanR ∧ liftCells (Q := Q) v ++ [.nt .rmark] = l₂ ++ s := by
        intro l₁ l₂ c' hc' heq
        have h' := unique_ctrl_split (a := pref.map Sym.term)
          (b := liftCells v ++ [.nt .rmark]) (c := .nt .cleanR)
          (fun x hx => isCtrlSym_term_false pref hx) rfl (no_ctrl_cells_rmark v) hc'
          (by simpa [List.append_assoc] using heq)
        exact ⟨h'.1, h'.2.1.symm, h'.2.2⟩
      rcases hcases with rfl | ⟨a, rfl⟩ | rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl |
        ⟨q, q', s', c, -, rfl⟩ | ⟨q, q', s', c₁, c₂, -, rfl⟩ | ⟨q, q', s', c₁, -, rfl⟩ |
        ⟨q, q', s', c₀, c₁, -, rfl⟩ | ⟨q, q', s', c₁, -, rfl⟩ | rfl | ⟨c, rfl⟩ | rfl |
        ⟨a, s₀, rfl⟩ | ⟨s₀, rfl⟩ | rfl
      · rcases hpin [] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [_] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [_] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [_] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [] [_, _] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [] [_, _] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [_] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [_] [_] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [_] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · rcases hpin [_] [] _ rfl (by simpa using hsplit) with ⟨-, hc, -⟩; cases hc
      · -- p3Emit (some a)
        rcases hpin [] [cellSym (some a) s₀] (.nt .cleanR) rfl (by simpa using hsplit) with
          ⟨hp, -, hs⟩
        simp only [List.append_nil] at hp
        rcases liftCells_rmark_eq_cell_append (c := (some a, s₀)) hs with ⟨v', rfl, rfl⟩
        rw [← hp]
        simpa [List.map_append, List.append_assoc] using
          ValidForm.cleanR (M := M) w (pref ++ [a]) v' hacc
            (by simpa [track1, List.append_assoc] using hT)
      · -- p3Emit none
        rcases hpin [] [cellSym none s₀] (.nt .cleanR) rfl (by simpa using hsplit) with
          ⟨hp, -, hs⟩
        simp only [List.append_nil] at hp
        rcases liftCells_rmark_eq_cell_append (c := (none, s₀)) hs with ⟨v', rfl, rfl⟩
        rw [← hp]
        simpa [List.append_assoc] using
          ValidForm.cleanR (M := M) w pref v' hacc (by simpa [track1] using hT)
      · -- p3Finish
        rcases hpin [] [.nt .rmark] (.nt .cleanR) rfl (by simpa using hsplit) with ⟨hp, -, hs⟩
        simp only [List.append_nil] at hp
        rcases liftCells_rmark_eq_rmark_append hs with ⟨rfl, rfl⟩
        simp only [track1, List.filterMap_nil, List.append_nil] at hT
        subst hT
        rw [← hp]
        simpa using ValidForm.done (M := M) pref hacc
  | done w _ =>
      exact False.elim (no_step_from_terminals ⟨p, s, r, hr, hsplit, rfl⟩)

/-- Soundness of `tmToType0 M`: every terminal word generated by `tmToType0 M` is accepted by `M`. -/
theorem tmToType0_sound {Q Γ α : Type*} [Fintype Q] [Fintype Γ] [Fintype α]
    (M : ChomTM Q Γ α) {w : List α} (hmem : w ∈ (tmToType0 M).lang) :
    M.Accepts w := by
  have hvalid : ValidForm M (w.map Sym.term) := by
    suffices ∀ u, Derives (tmToType0 M) [.nt .initS] u → ValidForm M u from this _ hmem
    intro u hd
    induction hd with
    | refl => exact ValidForm.init
    | tail _ hstep ih => exact validForm_step M ih hstep
  generalize heq : w.map (Sym.term (N := TMNT Q Γ α)) = u at hvalid
  have hno_nt : ∀ A : TMNT Q Γ α, Sym.nt A ∉ u := by
    intro A hA
    rw [← heq] at hA
    rcases List.mem_map.1 hA with ⟨a, -, ha⟩; cases ha
  cases hvalid with
  | init => exact False.elim (hno_nt .initS (by simp))
  | gen _ => exact False.elim (hno_nt .lmark (by simp))
  | rewind _ _ _ _ => exact False.elim (hno_nt .lmark (by simp))
  | sim _ _ _ _ _ _ _ _ _ _ => exact False.elim (hno_nt .lmark (by simp))
  | cleanL _ _ _ _ _ => exact False.elim (hno_nt .lmark (by simp))
  | cleanR _ _ _ _ _ => exact False.elim (hno_nt .cleanR (by simp))
  | done w' hacc =>
      have hw : w = w' := List.map_injective_iff.2 (fun _ _ h => Sym.term.inj h) heq
      exact hw ▸ hacc

/-- **Exact Soundness & Completeness of the 3-Phase `TM → Type-0` Compiler:**
`(tmToType0 M).lang = M.lang`. -/
theorem tmToType0_lang_eq {Q Γ α : Type*} [Fintype Q] [Fintype Γ] [Fintype α]
    (M : ChomTM Q Γ α) :
    (tmToType0 M).lang = M.lang := by
  ext w
  exact ⟨tmToType0_sound M, tmToType0_complete M⟩

/-- **Chomsky (1959) Theorem 1 (`TM → Type-0`):** every Turing-machine-recognizable language over
a finite alphabet is generated by a finite Type-0 unrestricted phrase-structure grammar. -/
theorem chom59_tm_to_type0 {α : Type} [Fintype α] [DecidableEq α] {L : Language α}
    (h : IsTMRecognizable L) : IsType0Lang L := by
  rcases h with ⟨Q, Γ, hFQ, hDQ, hFG, hDG, M, rfl⟩
  exact ⟨TMNT Q Γ α, inferInstance, inferInstance, tmToType0 M, trivial, tmToType0_lang_eq M⟩

/-! ## Section 3: `Type-0 → REPred` via Primitive-Recursive Derivation Verification -/

/-- Execute one indexed phrase-structure step `(ruleIdx, pos)` on a sentential form over
`ℕ ⊕ ℕ` (nonterminals encoded as `Sum.inl`, terminals as `Sum.inr`). -/
def applyRawStep (rules : List (List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ)))
    (u : List (ℕ ⊕ ℕ)) (step : ℕ × ℕ) : Option (List (ℕ ⊕ ℕ)) :=
  match rules[step.1]? with
  | none => none
  | some r =>
      if (u.drop step.2).take r.1.length = r.1 then
        some (u.take step.2 ++ r.2 ++ u.drop (step.2 + r.1.length))
      else none

/-- Execute a list of indexed rewrite steps starting from `u`. -/
def applyRawSteps (rules : List (List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ)))
    (start : List (ℕ ⊕ ℕ)) (steps : List (ℕ × ℕ)) : Option (List (ℕ ⊕ ℕ)) :=
  steps.foldl (fun acc st => acc.bind (fun u => applyRawStep rules u st)) (some start)

/-- `applyRawStep rules` is primitive recursive in `(u, step)`. -/
theorem applyRawStep_primrec (rules : List (List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ))) :
    Primrec₂ (applyRawStep rules) := by
  unfold applyRawStep
  have hget : Primrec (fun p : List (ℕ ⊕ ℕ) × (ℕ × ℕ) => rules[p.2.1]?) :=
    Primrec.list_getElem?.comp (Primrec.const rules) (Primrec.fst.comp Primrec.snd)
  have hbody : Primrec₂ (fun (p : List (ℕ ⊕ ℕ) × (ℕ × ℕ))
      (r : List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ)) =>
      if (p.1.drop p.2.2).take r.1.length = r.1 then
        some (p.1.take p.2.2 ++ r.2 ++ p.1.drop (p.2.2 + r.1.length))
      else none) := by
    have hu : Primrec (fun x : (List (ℕ ⊕ ℕ) × (ℕ × ℕ)) × (List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ)) => x.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hpos : Primrec (fun x : (List (ℕ ⊕ ℕ) × (ℕ × ℕ)) × (List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ)) => x.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hlhs : Primrec (fun x : (List (ℕ ⊕ ℕ) × (ℕ × ℕ)) × (List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ)) => x.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hrhs : Primrec (fun x : (List (ℕ ⊕ ℕ) × (ℕ × ℕ)) × (List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ)) => x.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hlen : Primrec (fun x : (List (ℕ ⊕ ℕ) × (ℕ × ℕ)) × (List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ)) => x.2.1.length) :=
      Primrec.list_length.comp hlhs
    have hdrop1 : Primrec (fun x : (List (ℕ ⊕ ℕ) × (ℕ × ℕ)) × (List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ)) => x.1.1.drop x.1.2.2) :=
      Primrec.list_drop.comp hpos hu
    have htake1 : Primrec (fun x : (List (ℕ ⊕ ℕ) × (ℕ × ℕ)) × (List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ)) =>
        (x.1.1.drop x.1.2.2).take x.2.1.length) :=
      Primrec.list_take.comp hlen hdrop1
    have hcond : PrimrecPred (fun x : (List (ℕ ⊕ ℕ) × (ℕ × ℕ)) × (List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ)) =>
        (x.1.1.drop x.1.2.2).take x.2.1.length = x.2.1) :=
      Primrec.eq.comp htake1 hlhs
    have htakep : Primrec (fun x : (List (ℕ ⊕ ℕ) × (ℕ × ℕ)) × (List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ)) =>
        x.1.1.take x.1.2.2) :=
      Primrec.list_take.comp hpos hu
    have hdrop2 : Primrec (fun x : (List (ℕ ⊕ ℕ) × (ℕ × ℕ)) × (List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ)) =>
        x.1.1.drop (x.1.2.2 + x.2.1.length)) :=
      Primrec.list_drop.comp (Primrec.nat_add.comp hpos hlen) hu
    have hres : Primrec (fun x : (List (ℕ ⊕ ℕ) × (ℕ × ℕ)) × (List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ)) =>
        some (x.1.1.take x.1.2.2 ++ x.2.2 ++ x.1.1.drop (x.1.2.2 + x.2.1.length))) :=
      Primrec.option_some.comp
        (Primrec.list_append.comp (Primrec.list_append.comp htakep hrhs) hdrop2)
    exact Primrec.ite hcond hres (Primrec.const none)
  exact (Primrec.option_bind hget hbody).of_eq fun p => by
    cases h : rules[p.2.1]? <;> simp [h, Option.bind]

/-- `applyRawSteps rules start` is primitive recursive in `steps`. -/
theorem applyRawSteps_primrec (rules : List (List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ)))
    (start : List (ℕ ⊕ ℕ)) :
    Primrec (applyRawSteps rules start) := by
  unfold applyRawSteps
  have hstep : Primrec₂ (fun (_ : List (ℕ × ℕ)) (p : Option (List (ℕ ⊕ ℕ)) × (ℕ × ℕ)) =>
      p.1.bind (fun u => applyRawStep rules u p.2)) := by
    have hacc : Primrec (fun x : List (ℕ × ℕ) × Option (List (ℕ ⊕ ℕ)) × (ℕ × ℕ) => x.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hact : Primrec₂ (fun (x : List (ℕ × ℕ) × Option (List (ℕ ⊕ ℕ)) × (ℕ × ℕ))
        (u : List (ℕ ⊕ ℕ)) => applyRawStep rules u x.2.2) :=
      (applyRawStep_primrec rules).comp Primrec.snd
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    exact Primrec.option_bind hacc hact
  exact Primrec.list_foldl Primrec.id (Primrec.const (some start)) hstep

/-- Encode a grammar symbol over `N` and `α` into `ℕ ⊕ ℕ` using embeddings into `ℕ`. -/
def encodeSym {N α : Type*} (eN : N → ℕ) (eα : α → ℕ) : Sym N α → ℕ ⊕ ℕ
  | .nt A => Sum.inl (eN A)
  | .term a => Sum.inr (eα a)

/-- `encodeSym eN eα` is injective whenever `eN` and `eα` are injective. -/
theorem encodeSym_injective {N α : Type*} {eN : N → ℕ} {eα : α → ℕ}
    (hN : Function.Injective eN) (hα : Function.Injective eα) :
    Function.Injective (encodeSym eN eα) := by
  intro x y h
  cases x <;> cases y <;> simp [encodeSym] at h
  · exact congrArg Sym.nt (hN h)
  · exact congrArg Sym.term (hα h)

/-- Encode a grammar's rule list into raw `ℕ ⊕ ℕ` rules. -/
def encodeRules {N α : Type*} (eN : N → ℕ) (eα : α → ℕ) (G : PSGrammar N α) :
    List (List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ)) :=
  G.rules.map fun r => (r.lhs.map (encodeSym eN eα), r.rhs.map (encodeSym eN eα))

/-- Exact step equivalence between `Step G u v` and `∃ st, applyRawStep (encodeRules ...) ... = some ...`. -/
theorem applyRawStep_iff_step {N α : Type*} {eN : N → ℕ} {eα : α → ℕ}
    (hN : Function.Injective eN) (hα : Function.Injective eα)
    (G : PSGrammar N α) (u : List (Sym N α)) (v' : List (ℕ ⊕ ℕ)) :
    (∃ st : ℕ × ℕ, applyRawStep (encodeRules eN eα G) (u.map (encodeSym eN eα)) st = some v') ↔
    ∃ v : List (Sym N α), v' = v.map (encodeSym eN eα) ∧ Step G u v := by
  have hinj : Function.Injective (encodeSym eN eα) := encodeSym_injective hN hα
  have hmap_inj : Function.Injective (List.map (encodeSym eN eα)) :=
    List.map_injective_iff.2 hinj
  constructor
  · rintro ⟨⟨ri, pos⟩, hst⟩
    unfold applyRawStep at hst
    cases hget : (encodeRules eN eα G)[ri]? with
    | none => simp [hget] at hst
    | some rr =>
        simp only [hget] at hst
        split_ifs at hst with hmatch
        simp only [Option.some.injEq] at hst
        have hget_G : ri < G.rules.length := by
          have := (List.getElem?_eq_some_iff.1 hget).1
          simpa [encodeRules] using this
        have hrr : rr = ((G.rules[ri]).lhs.map (encodeSym eN eα),
            (G.rules[ri]).rhs.map (encodeSym eN eα)) := by
          have := (List.getElem?_eq_some_iff.1 hget).2
          simpa [encodeRules] using this.symm
        rw [hrr] at hmatch hst
        simp only [List.length_map] at hmatch hst
        have hmatch' : (u.drop pos).take (G.rules[ri]).lhs.length = (G.rules[ri]).lhs := by
          apply hmap_inj
          simpa [List.map_drop, List.map_take] using hmatch
        refine ⟨u.take pos ++ (G.rules[ri]).rhs ++ u.drop (pos + (G.rules[ri]).lhs.length),
          ?_, ?_⟩
        · rw [← hst]
          simp [List.map_append, List.map_take, List.map_drop]
        · refine ⟨u.take pos, u.drop (pos + (G.rules[ri]).lhs.length), G.rules[ri],
            List.getElem_mem hget_G, ?_, rfl⟩
          have h1 : u = u.take pos ++ u.drop pos := (List.take_append_drop pos u).symm
          have h2 : u.drop pos = (G.rules[ri]).lhs ++ u.drop (pos + (G.rules[ri]).lhs.length) := by
            have h2' := (List.take_append_drop (G.rules[ri]).lhs.length (u.drop pos)).symm
            rw [hmatch', List.drop_drop] at h2'
            exact h2'
          calc u = u.take pos ++ u.drop pos := h1
            _ = u.take pos ++ ((G.rules[ri]).lhs ++ u.drop (pos + (G.rules[ri]).lhs.length)) := by
                rw [h2]
            _ = u.take pos ++ (G.rules[ri]).lhs ++ u.drop (pos + (G.rules[ri]).lhs.length) := by
                simp [List.append_assoc]
  · rintro ⟨v, rfl, p, s, r, hr, rfl, rfl⟩
    rcases List.getElem_of_mem hr with ⟨ri, hri, rfl⟩
    refine ⟨(ri, p.length), ?_⟩
    unfold applyRawStep
    have hget : (encodeRules eN eα G)[ri]? =
        some ((G.rules[ri]).lhs.map (encodeSym eN eα),
          (G.rules[ri]).rhs.map (encodeSym eN eα)) := by
      rw [List.getElem?_eq_getElem (by simpa [encodeRules] using hri)]
      simp [encodeRules]
    simp only [hget, List.length_map, List.map_append]
    have hdrop : (p.map (encodeSym eN eα) ++ (G.rules[ri]).lhs.map (encodeSym eN eα) ++
        s.map (encodeSym eN eα)).drop p.length =
        (G.rules[ri]).lhs.map (encodeSym eN eα) ++ s.map (encodeSym eN eα) := by
      rw [List.append_assoc, show p.length = (p.map (encodeSym eN eα)).length by simp,
        List.drop_left]
    have htake : ((p.map (encodeSym eN eα) ++ (G.rules[ri]).lhs.map (encodeSym eN eα) ++
        s.map (encodeSym eN eα)).drop p.length).take (G.rules[ri]).lhs.length =
        (G.rules[ri]).lhs.map (encodeSym eN eα) := by
      rw [hdrop, show (G.rules[ri]).lhs.length =
        ((G.rules[ri]).lhs.map (encodeSym eN eα)).length by simp, List.take_left]
    have htakep : (p.map (encodeSym eN eα) ++ (G.rules[ri]).lhs.map (encodeSym eN eα) ++
        s.map (encodeSym eN eα)).take p.length = p.map (encodeSym eN eα) := by
      rw [List.append_assoc, show p.length = (p.map (encodeSym eN eα)).length by simp,
        List.take_left]
    have hdropps : (p.map (encodeSym eN eα) ++ (G.rules[ri]).lhs.map (encodeSym eN eα) ++
        s.map (encodeSym eN eα)).drop (p.length + (G.rules[ri]).lhs.length) =
        s.map (encodeSym eN eα) := by
      rw [show p.length + (G.rules[ri]).lhs.length =
        (p.map (encodeSym eN eα) ++ (G.rules[ri]).lhs.map (encodeSym eN eα)).length by simp,
        List.drop_left]
    rw [htake, htakep, hdropps]
    simp

/-- Multi-step equivalence between `Derives G u v` and `∃ steps, applyRawSteps ... steps = some ...`. -/
theorem applyRawSteps_iff_derives {N α : Type*} {eN : N → ℕ} {eα : α → ℕ}
    (hN : Function.Injective eN) (hα : Function.Injective eα)
    (G : PSGrammar N α) (u v : List (Sym N α)) :
    (∃ steps : List (ℕ × ℕ),
      applyRawSteps (encodeRules eN eα G) (u.map (encodeSym eN eα)) steps =
        some (v.map (encodeSym eN eα))) ↔
    Derives G u v := by
  have hmap_inj : Function.Injective (List.map (encodeSym eN eα)) :=
    List.map_injective_iff.2 (encodeSym_injective hN hα)
  constructor
  · rintro ⟨steps, hsteps⟩
    have hex : ∀ (ss : List (ℕ × ℕ)) (w' : List (ℕ ⊕ ℕ)),
        applyRawSteps (encodeRules eN eα G) (u.map (encodeSym eN eα)) ss = some w' →
        ∃ w : List (Sym N α), w' = w.map (encodeSym eN eα) ∧ Derives G u w := by
      intro ss
      induction ss using List.reverseRecOn with
      | nil =>
          intro w' hw'
          simp only [applyRawSteps, List.foldl_nil, Option.some.injEq] at hw'
          exact ⟨u, hw'.symm, derives_refl G u⟩
      | append_singleton ss' st' ih' =>
          intro w' hw'
          unfold applyRawSteps at hw'
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hw'
          cases hp : ss'.foldl
              (fun acc s => acc.bind (fun x => applyRawStep (encodeRules eN eα G) x s))
              (some (u.map (encodeSym eN eα))) with
          | none => simp [hp] at hw'
          | some m' =>
              simp only [hp, Option.bind_some] at hw'
              rcases ih' m' hp with ⟨m, rfl, hm⟩
              rcases (applyRawStep_iff_step hN hα G m w').1 ⟨st', hw'⟩ with ⟨w, rfl, hst⟩
              exact ⟨w, rfl, derives_trans hm (derives_single hst)⟩
    rcases hex steps (v.map (encodeSym eN eα)) hsteps with ⟨v₂, hv₂, hder⟩
    have hv : v = v₂ := hmap_inj hv₂
    exact hv ▸ hder
  · intro hder
    induction hder with
    | refl => exact ⟨[], rfl⟩
    | tail _ hstep ih =>
        rename_i mid v' _
        rcases ih with ⟨steps, hsteps⟩
        rcases (applyRawStep_iff_step hN hα G mid (v'.map (encodeSym eN eα))).2
          ⟨v', rfl, hstep⟩ with ⟨st, hst⟩
        refine ⟨steps ++ [st], ?_⟩
        unfold applyRawSteps at hsteps ⊢
        rw [List.foldl_append, hsteps]
        simpa using hst

/-- **Type-0 → `REPred` (`chom59_type0_is_re`):** every Type-0 phrase-structure grammar over a
finite `Primcodable` alphabet generates a recursively enumerable language (`REPred`). -/
theorem chom59_type0_is_re {α : Type*} [Fintype α] [DecidableEq α] [Primcodable α]
    {L : Language α} (h : IsType0Lang L) : REPred (fun w : List α => w ∈ L) := by
  rcases h with ⟨N, hFN, hDN, G, -, rfl⟩
  let eN : N → ℕ := fun A => (Fintype.equivFin N A).val
  let eα : α → ℕ := Encodable.encode
  have hN : Function.Injective eN := fun _ _ h => (Fintype.equivFin N).injective (Fin.ext h)
  have hα : Function.Injective eα := Encodable.encode_injective
  let rules := encodeRules eN eα G
  let start : List (ℕ ⊕ ℕ) := [Sum.inl (eN G.start)]
  have hmap_prim : Primrec (fun w : List α => w.map (fun a => (Sum.inr (eα a) : ℕ ⊕ ℕ))) :=
    Primrec.list_map Primrec.id (Primrec.sumInr.comp (Primrec.encode.comp Primrec.snd))
  have hcheck : PrimrecPred (fun p : List α × List (ℕ × ℕ) =>
      applyRawSteps rules start p.2 = some (p.1.map (fun a => (Sum.inr (eα a) : ℕ ⊕ ℕ)))) :=
    Primrec.eq.comp
      ((applyRawSteps_primrec rules start).comp Primrec.snd)
      (Primrec.option_some.comp (hmap_prim.comp Primrec.fst))
  let checkBool : List α × ℕ → Bool := fun p =>
    (Encodable.decode (α := List (ℕ × ℕ)) p.2).casesOn false
      (fun steps => decide (applyRawSteps rules start steps =
        some (p.1.map (fun a => (Sum.inr (eα a) : ℕ ⊕ ℕ)))))
  have hdec : Primrec (fun p : List α × ℕ => Encodable.decode (α := List (ℕ × ℕ)) p.2) :=
    Primrec.decode.comp Primrec.snd
  have hstepB : Primrec₂ (fun (p : List α × ℕ) (steps : List (ℕ × ℕ)) =>
      decide (applyRawSteps rules start steps =
        some (p.1.map (fun a => (Sum.inr (eα a) : ℕ ⊕ ℕ))))) :=
    (Primrec.ite (hcheck.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (Primrec.const true) (Primrec.const false)).of_eq fun x => by
        by_cases hc : applyRawSteps rules start x.2 =
          some (x.1.1.map (fun a => (Sum.inr (eα a) : ℕ ⊕ ℕ))) <;> simp [hc]
  have hbool : Primrec checkBool := Primrec.option_casesOn hdec (Primrec.const false) hstepB
  have hrf : Partrec (fun w : List α => Nat.rfind (fun n : ℕ => Part.some (checkBool (w, n)))) :=
    Partrec.rfind (p := fun w n => Part.some (checkBool (w, n))) hbool.to_comp.partrec
  refine hrf.dom_re.of_eq fun w => ?_
  have hmap_eq : w.map (fun a => (Sum.inr (eα a) : ℕ ⊕ ℕ)) =
      (w.map (Sym.term (N := N))).map (encodeSym eN eα) := by
    simp [List.map_map, Function.comp_def, encodeSym]
  have hstart_eq : start = ([.nt G.start] : List (Sym N α)).map (encodeSym eN eα) := by
    simp [start, encodeSym]
  constructor
  · intro hdom
    rcases Part.dom_iff_mem.1 hdom with ⟨n, hn⟩
    have ht : checkBool (w, n) = true := by
      have hspec := Nat.rfind_spec hn
      simpa using hspec
    dsimp only [checkBool] at ht
    cases hdn : Encodable.decode (α := List (ℕ × ℕ)) n with
    | none => rw [hdn] at ht; cases ht
    | some steps =>
        rw [hdn] at ht
        simp only [decide_eq_true_eq] at ht
        rw [hstart_eq, hmap_eq] at ht
        exact (applyRawSteps_iff_derives hN hα G [.nt G.start] (w.map Sym.term)).1 ⟨steps, ht⟩
  · intro hmem
    rcases (applyRawSteps_iff_derives hN hα G [.nt G.start] (w.map Sym.term)).2 hmem with
      ⟨steps, hsteps⟩
    rw [← hstart_eq, ← hmap_eq] at hsteps
    exact Nat.rfind_dom.2 ⟨Encodable.encode steps, by
        simp only [Part.mem_some_iff]
        dsimp only [checkBool]
        rw [Encodable.encodek]
        change true = decide (applyRawSteps rules start steps = _)
        rw [show applyRawSteps rules start steps =
          some (List.map (fun a => Sum.inr (eα a)) w) from hsteps]
        simp only [decide_true],
      fun _ => trivial⟩

/-! ## Section 4: `REPred → ChomTM` via Prefix-Free Preprocessor + Mathlib `TM0` Pipeline -/

/-- Prefix-free binary encoding of a single letter `a : Fin k`: `[true]` followed by `a.val`
`false`s. -/
def bitsOfFin {k : ℕ} (a : Fin k) : List Bool :=
  true :: List.replicate a.val false

/-- Prefix-free encoding of a word `w : List (Fin k)` into a bit list. -/
def wordToBits {k : ℕ} (w : List (Fin k)) : List Bool :=
  w.flatMap bitsOfFin

/-- Encode a bit list as a `PosNum` (LSB first, terminated by a leading `PosNum.one`). -/
def bitsToPosNum : List Bool → PosNum
  | [] => .one
  | false :: bs => .bit0 (bitsToPosNum bs)
  | true :: bs => .bit1 (bitsToPosNum bs)

/-- Canonical primitive-recursive injection `List (Fin k) → ℕ` matching `PartrecToTM2.trPosNum`. -/
def encodeFinWord {k : ℕ} (w : List (Fin k)) : ℕ :=
  (bitsToPosNum (wordToBits w) : ℕ)

/-- Mapping `Bool` to Mathlib's `PartrecToTM2.Γ'` binary digits. -/
def boolToTM2Sym : Bool → Turing.PartrecToTM2.Γ'
  | false => .bit0
  | true => .bit1

/-- Exact identity between `PartrecToTM2.trPosNum (bitsToPosNum bs)` and `bs.map boolToTM2Sym ++ [.bit1]`. -/
theorem trPosNum_bitsToPosNum (bs : List Bool) :
    Turing.PartrecToTM2.trPosNum (bitsToPosNum bs) =
      bs.map boolToTM2Sym ++ [.bit1] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      cases b <;> simp [bitsToPosNum, Turing.PartrecToTM2.trPosNum, boolToTM2Sym, ih]

/-- Exact identity for `PartrecToTM2.trNat (encodeFinWord w)`. -/
theorem trNat_encodeFinWord {k : ℕ} (w : List (Fin k)) :
    Turing.PartrecToTM2.trNat (encodeFinWord w) =
      (wordToBits w).map boolToTM2Sym ++ [.bit1] := by
  unfold encodeFinWord Turing.PartrecToTM2.trNat
  have hcast : ((bitsToPosNum (wordToBits w) : ℕ) : Num) = Num.pos (bitsToPosNum (wordToBits w)) := by
    simp
  rw [hcast, Turing.PartrecToTM2.trNum, trPosNum_bitsToPosNum]

/-- `bitsToPosNum` is injective. -/
theorem bitsToPosNum_injective : Function.Injective bitsToPosNum := by
  intro bs₁ bs₂ h
  induction bs₁ generalizing bs₂ with
  | nil =>
      cases bs₂ with
      | nil => rfl
      | cons b bs₂ => cases b <;> simp [bitsToPosNum] at h
  | cons b₁ bs₁ ih =>
      cases bs₂ with
      | nil => cases b₁ <;> simp [bitsToPosNum] at h
      | cons b₂ bs₂ =>
          cases b₁ <;> cases b₂ <;> simp [bitsToPosNum] at h
          · exact congrArg (List.cons false) (ih h)
          · exact congrArg (List.cons true) (ih h)

/-- Helper: counting leading `false`s uniquely recovers `a.val` from `bitsOfFin a ++ rest` when
`rest` is empty or starts with `true`. -/
theorem bitsOfFin_append_inj {k : ℕ} {a b : Fin k} {u v : List Bool}
    (hu : u = [] ∨ u.head? = some true)
    (hv : v = [] ∨ v.head? = some true)
    (heq : bitsOfFin a ++ u = bitsOfFin b ++ v) :
    a = b ∧ u = v := by
  simp only [bitsOfFin, List.cons_append, List.cons.injEq, true_and] at heq
  have hval : a.val = b.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l => l[a.val]?) heq
      have hl : (List.replicate a.val false ++ u)[a.val]? = u[0]? := by
        rw [List.getElem?_append_right (by simp)]
        simp
      have hr : (List.replicate b.val false ++ v)[a.val]? = some false := by
        rw [List.getElem?_append_left (by simpa using hlt)]
        simp [hlt]
      rw [hl, hr] at hget
      rcases hu with rfl | hhead
      · simp at hget
      · rw [← List.head?_eq_getElem?] at hget
        rw [hhead] at hget; cases hget
    · have hget := congrArg (fun l => l[b.val]?) heq
      have hl : (List.replicate a.val false ++ u)[b.val]? = some false := by
        rw [List.getElem?_append_left (by simpa using hgt)]
        simp [hgt]
      have hr : (List.replicate b.val false ++ v)[b.val]? = v[0]? := by
        rw [List.getElem?_append_right (by simp)]
        simp
      rw [hl, hr] at hget
      rcases hv with rfl | hhead
      · simp at hget
      · rw [← List.head?_eq_getElem?] at hget
        rw [hhead] at hget; cases hget
  have hab : a = b := Fin.ext hval
  subst hab
  exact ⟨rfl, List.append_cancel_left heq⟩

/-- `wordToBits` always produces either `[]` or a list starting with `true`. -/
theorem wordToBits_nil_or_head_true {k : ℕ} (w : List (Fin k)) :
    wordToBits w = [] ∨ (wordToBits w).head? = some true := by
  cases w with
  | nil => left; rfl
  | cons a ws => right; simp [wordToBits, bitsOfFin]

/-- `encodeFinWord` is injective on `List (Fin k)`. -/
theorem encodeFinWord_injective {k : ℕ} : Function.Injective (encodeFinWord (k := k)) := by
  intro w₁ w₂ h
  unfold encodeFinWord at h
  have hpos : bitsToPosNum (wordToBits w₁) = bitsToPosNum (wordToBits w₂) := by
    exact_mod_cast h
  have hbits : wordToBits w₁ = wordToBits w₂ := bitsToPosNum_injective hpos
  clear h hpos
  induction w₁ generalizing w₂ with
  | nil =>
      cases w₂ with
      | nil => rfl
      | cons b ws₂ => simp [wordToBits, bitsOfFin] at hbits
  | cons a ws₁ ih =>
      cases w₂ with
      | nil => simp [wordToBits, bitsOfFin] at hbits
      | cons b ws₂ =>
          simp only [wordToBits, List.flatMap_cons] at hbits
          rcases bitsOfFin_append_inj (wordToBits_nil_or_head_true ws₁)
              (wordToBits_nil_or_head_true ws₂) hbits with ⟨rfl, hrest⟩
          exact congrArg (List.cons a) (ih hrest)

/-- Explicit arithmetic recursion for `bitsToPosNum` as a natural number (avoiding `PosNum` in
`Primrec` proofs). -/
def bitsToNat : List Bool → ℕ
  | [] => 1
  | false :: bs => 2 * bitsToNat bs
  | true :: bs => 2 * bitsToNat bs + 1

/-- `(bitsToPosNum bs : ℕ) = bitsToNat bs`. -/
theorem bitsToPosNum_nat (bs : List Bool) : (bitsToPosNum bs : ℕ) = bitsToNat bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | false =>
          dsimp only [bitsToPosNum, bitsToNat]
          rw [PosNum.cast_bit0, ih, two_mul]
      | true =>
          dsimp only [bitsToPosNum, bitsToNat]
          rw [PosNum.cast_bit1, ih, two_mul]

/-- `bitsToNat` is primitive recursive (`Primrec`). -/
theorem bitsToNat_primrec : Primrec bitsToNat := by
  have hstep : Primrec₂ (fun (_ : List Bool) (p : Bool × List Bool × ℕ) =>
      cond p.1 (2 * p.2.2 + 1) (2 * p.2.2)) := by
    have hb : Primrec (fun x : List Bool × Bool × List Bool × ℕ => x.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hacc : Primrec (fun x : List Bool × Bool × List Bool × ℕ => x.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have h2 : Primrec (fun x : List Bool × Bool × List Bool × ℕ => 2 * x.2.2.2) :=
      Primrec.nat_mul.comp (Primrec.const 2) hacc
    exact Primrec.cond hb (Primrec.succ.comp h2) h2
  refine (Primrec.list_rec Primrec.id (Primrec.const 1) hstep).of_eq fun bs => ?_
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      cases b <;> dsimp only [bitsToNat] <;> rw [← ih] <;> rfl

/-- `encodeFinWord` is primitive recursive (`Primrec`) on `List (Fin k)`. -/
theorem encodeFinWord_primrec (k : ℕ) : Primrec (encodeFinWord (k := k)) := by
  have hbitsOfFin : Primrec₂ (fun (_ : List (Fin k)) (a : Fin k) => bitsOfFin a) := by
    have hval : Primrec (fun x : List (Fin k) × Fin k => x.2.val) :=
      (Primrec.encode.comp Primrec.snd).of_eq fun _ => rfl
    have hrep : Primrec (fun n : ℕ => List.replicate n false) := by
      have hcons : Primrec₂ (fun (_ : ℕ) (p : ℕ × List Bool) => false :: p.2) :=
        Primrec.list_cons.comp (Primrec.const false) (Primrec.snd.comp Primrec.snd)
      have hrec := (Primrec.nat_rec (Primrec.const ([] : List Bool)) hcons).comp
        Primrec.id Primrec.id
      refine hrec.of_eq fun n => ?_
      induction n with
      | zero => rfl
      | succ n ih =>
          change false :: (Nat.rec [] (fun m IH => false :: IH) n) = false :: List.replicate n false
          exact congrArg (List.cons false) ih
    exact Primrec.list_cons.comp (Primrec.const true) (hrep.comp hval)
  have hw2b : Primrec (wordToBits (k := k)) :=
    Primrec.list_flatMap Primrec.id hbitsOfFin
  exact (bitsToNat_primrec.comp hw2b).of_eq fun w => (bitsToPosNum_nat (wordToBits w)).symm

/-- Type abbreviation for the `TM0` tape alphabet coming from Mathlib's `PartrecToTM2` → `TM2to1`
pipeline. -/
abbrev TM0Sym := Turing.TM2to1.Γ' Turing.PartrecToTM2.K' (fun _ => Turing.PartrecToTM2.Γ')

/-- Lift a `PartrecToTM2.Γ'` symbol into `TM0Sym` with given bottom flag `b`. -/
def mkTM0Sym (b : Bool) (g : Turing.PartrecToTM2.Γ') : TM0Sym :=
  (b, Function.update (fun _ => none) Turing.PartrecToTM2.K'.main (some g))

/-- Notice `mkTM0Sym b g ≠ default` for all `b, g`. -/
theorem mkTM0Sym_ne_default (b : Bool) (g : Turing.PartrecToTM2.Γ') :
    mkTM0Sym b g ≠ (default : TM0Sym) := by
  intro h
  have h2 := congrArg (fun x : TM0Sym => x.2 Turing.PartrecToTM2.K'.main) h
  simp [mkTM0Sym] at h2

/-- Exact formula for `TM2to1.trInit K'.main (PartrecToTM2.trList [encodeFinWord w])`. -/
theorem trInit_trList_encodeFinWord {k : ℕ} (w : List (Fin k)) :
    Turing.TM2to1.trInit (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
      (Turing.PartrecToTM2.trList [encodeFinWord w]) =
    mkTM0Sym true .cons :: mkTM0Sym false .bit1 ::
      ((wordToBits w).reverse.map fun b => mkTM0Sym false (boolToTM2Sym b)) := by
  have hrev : (Turing.PartrecToTM2.trList [encodeFinWord w]).reverse =
      .cons :: .bit1 :: (wordToBits w).reverse.map boolToTM2Sym := by
    simp [Turing.PartrecToTM2.trList, trNat_encodeFinWord, List.map_reverse]
  have h1 : Turing.TM2to1.trInit (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
      (Turing.PartrecToTM2.trList [encodeFinWord w]) =
      mkTM0Sym true .cons :: mkTM0Sym false .bit1 ::
        ((wordToBits w).reverse.map boolToTM2Sym).map (mkTM0Sym false) := by
    unfold Turing.TM2to1.trInit
    rw [hrev]
    rfl
  rw [h1]
  simp only [List.map_map, Function.comp_def]

/-- Explicit equivalence `Turing.PartrecToTM2.Γ' ≃ Fin 4`. -/
def tm2GammaEquiv : Turing.PartrecToTM2.Γ' ≃ Fin 4 where
  toFun
    | .consₗ => 0
    | .cons => 1
    | .bit0 => 2
    | .bit1 => 3
  invFun
    | ⟨0, _⟩ => .consₗ
    | ⟨1, _⟩ => .cons
    | ⟨2, _⟩ => .bit0
    | ⟨3, _⟩ => .bit1
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance for `Turing.PartrecToTM2.Γ'`. -/
instance instFintypeTM2Gamma : Fintype Turing.PartrecToTM2.Γ' :=
  Fintype.ofEquiv (Fin 4) tm2GammaEquiv.symm

/-- `DecidableEq` instance for `Turing.PartrecToTM2.Γ'`. -/
instance instDecidableEqTM2Gamma : DecidableEq Turing.PartrecToTM2.Γ' :=
  tm2GammaEquiv.decidableEq

/-- Explicit equivalence between `TM0Sym` and a 5-tuple of finite types. -/
def tm0SymEquiv : TM0Sym ≃
    Bool × Option Turing.PartrecToTM2.Γ' × Option Turing.PartrecToTM2.Γ' ×
      Option Turing.PartrecToTM2.Γ' × Option Turing.PartrecToTM2.Γ' where
  toFun x := (x.1, x.2 .main, x.2 .rev, x.2 .aux, x.2 .stack)
  invFun t :=
    (t.1, fun
      | .main => t.2.1
      | .rev => t.2.2.1
      | .aux => t.2.2.2.1
      | .stack => t.2.2.2.2)
  left_inv x := by
    rcases x with ⟨b, f⟩
    dsimp only
    congr 1
    funext k
    cases k <;> rfl
  right_inv t := by
    rcases t with ⟨b, a, c, d, e⟩
    rfl

/-- `Fintype` instance for `TM0Sym`. -/
instance instFintypeTM0Sym : Fintype TM0Sym :=
  Fintype.ofEquiv _ tm0SymEquiv.symm

/-- `DecidableEq` instance for `TM0Sym`. -/
instance instDecidableEqTM0Sym : DecidableEq TM0Sym :=
  tm0SymEquiv.decidableEq

/-- Tape alphabet of the combined preprocessor + `TM0` simulator `ChomTM`:
- `tm0 s`: a `TM0Sym` symbol (`tm0 default` is the machine's blank symbol!),
- `inp a`: an unread input letter `a : Fin k`,
- `consumed`: a temporary marker for input cells already copied leftward. -/
inductive PrepTape (k : ℕ) : Type
  | tm0 (s : TM0Sym)
  | inp (a : Fin k)
  | consumed
  deriving DecidableEq

/-- Equivalence `PrepTape k ≃ TM0Sym ⊕ Option (Fin k)`. -/
def prepTapeEquiv (k : ℕ) : PrepTape k ≃ TM0Sym ⊕ Option (Fin k) where
  toFun
    | .tm0 s => Sum.inl s
    | .inp a => Sum.inr (some a)
    | .consumed => Sum.inr none
  invFun
    | Sum.inl s => .tm0 s
    | Sum.inr (some a) => .inp a
    | Sum.inr none => .consumed
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with s | (_ | a) <;> rfl

instance instFintypePrepTape (k : ℕ) : Fintype (PrepTape k) :=
  Fintype.ofEquiv (TM0Sym ⊕ Option (Fin k)) (prepTapeEquiv k).symm

/-- Project `PrepTape k` to `TM0Sym` (mapping non-`tm0` symbols to `default`). -/
def projTM0 {k : ℕ} : PrepTape k → TM0Sym
  | .tm0 s => s
  | _ => default

/-- Control states of the combined preprocessor + `TM0` simulator `ChomTM` over a finite supported
state set `S : Finset Λ`. -/
inductive PrepState (k : ℕ) {Λ : Type*} (S : Finset Λ) : Type _
  | seekInput
  | goLeft (a : Fin k)
  | writeZeros (rem : Fin (k + 1))
  | cleanConsumed
  | goLeftFinal
  | writeCons
  | runTM0 (q : { q : Λ // q ∈ S })
  | accept
  deriving DecidableEq

/-- Equivalence `PrepState k S` to a finite sum type. -/
def prepStateEquiv (k : ℕ) {Λ : Type*} (S : Finset Λ) :
    PrepState k S ≃ (Fin 5 ⊕ Fin k) ⊕ (Fin (k + 1) ⊕ { q : Λ // q ∈ S }) where
  toFun
    | .seekInput => Sum.inl (Sum.inl 0)
    | .cleanConsumed => Sum.inl (Sum.inl 1)
    | .goLeftFinal => Sum.inl (Sum.inl 2)
    | .writeCons => Sum.inl (Sum.inl 3)
    | .accept => Sum.inl (Sum.inl 4)
    | .goLeft a => Sum.inl (Sum.inr a)
    | .writeZeros r => Sum.inr (Sum.inl r)
    | .runTM0 q => Sum.inr (Sum.inr q)
  invFun
    | Sum.inl (Sum.inl ⟨0, _⟩) => .seekInput
    | Sum.inl (Sum.inl ⟨1, _⟩) => .cleanConsumed
    | Sum.inl (Sum.inl ⟨2, _⟩) => .goLeftFinal
    | Sum.inl (Sum.inl ⟨3, _⟩) => .writeCons
    | Sum.inl (Sum.inl ⟨4, _⟩) => .accept
    | Sum.inl (Sum.inr a) => .goLeft a
    | Sum.inr (Sum.inl r) => .writeZeros r
    | Sum.inr (Sum.inr q) => .runTM0 q
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (i | a) | (r | q)
    · fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl

instance instFintypePrepState (k : ℕ) {Λ : Type*} [DecidableEq Λ] (S : Finset Λ) :
    Fintype (PrepState k S) :=
  Fintype.ofEquiv _ (prepStateEquiv k S).symm

/-- Build the concrete single-tape `ChomTM` that converts input `w : List (Fin k)` on the tape
into `TM2to1.trInit K'.main (PartrecToTM2.trList [encodeFinWord w])` and then simulates a
finite-support Mathlib `TM0.Machine TM0Sym Λ` starting at `default ∈ S`, entering `.accept` iff
the `TM0` halts. -/
def prepAndRunTM0 (k : ℕ) {Λ : Type*} [Inhabited Λ] [DecidableEq Λ]
    (M₀ : Turing.TM0.Machine TM0Sym Λ) (S : Finset Λ)
    (hS : Turing.TM0.Supports M₀ (S : Set Λ)) :
    ChomTM (PrepState k S) (PrepTape k) (Fin k) where
  blank := .tm0 default
  embed a := .inp a
  start := .seekInput
  accept := .accept
  delta q s :=
    match q with
    | .seekInput =>
        match s with
        | .inp a => some (.goLeft a, .consumed, .left)
        | .tm0 t =>
            if t = default then some (.cleanConsumed, .tm0 default, .left)
            else some (.seekInput, .tm0 t, .right)
        | .consumed => some (.seekInput, .consumed, .right)
    | .goLeft a =>
        match s with
        | .tm0 t =>
            if t = default then
              some (.writeZeros ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩,
                .tm0 (mkTM0Sym false .bit1), .left)
            else some (.goLeft a, .tm0 t, .left)
        | .consumed => some (.goLeft a, .consumed, .left)
        | .inp b => some (.goLeft a, .inp b, .left)
    | .writeZeros rem =>
        match rem with
        | ⟨0, _⟩ => some (.seekInput, s, .right)
        | ⟨r + 1, hr⟩ =>
            some (.writeZeros ⟨r, Nat.lt_of_succ_lt hr⟩,
              .tm0 (mkTM0Sym false .bit0), .left)
    | .cleanConsumed =>
        match s with
        | .consumed => some (.cleanConsumed, .tm0 default, .left)
        | .tm0 t =>
            if t = default then some (.writeCons, .tm0 (mkTM0Sym false .bit1), .left)
            else some (.goLeftFinal, .tm0 t, .left)
        | .inp b => some (.cleanConsumed, .inp b, .left)
    | .goLeftFinal =>
        match s with
        | .tm0 t =>
            if t = default then some (.writeCons, .tm0 (mkTM0Sym false .bit1), .left)
            else some (.goLeftFinal, .tm0 t, .left)
        | _ => some (.goLeftFinal, s, .left)
    | .writeCons =>
        some (.runTM0 ⟨default, hS.1⟩, .tm0 (mkTM0Sym true .cons), .stay)
    | .runTM0 ⟨q₀, hq₀⟩ =>
        let sym := projTM0 s
        match htr : M₀ q₀ sym with
        | none => some (.accept, s, .stay)
        | some (q', stmt) =>
            have hq' : q' ∈ S := hS.2 (by rw [htr]; rfl) hq₀
            match stmt with
            | .write g => some (.runTM0 ⟨q', hq'⟩, .tm0 g, .stay)
            | .move .left => some (.runTM0 ⟨q', hq'⟩, s, .left)
            | .move .right => some (.runTM0 ⟨q', hq'⟩, s, .right)
    | .accept => none

/-- Helper: map a `ChomTM` tape configuration `(left, head, right)` over `PrepTape k` to a
Mathlib `Turing.Tape TM0Sym`. -/
def cfgToTM0Tape {k : ℕ} {Q : Type*} (c : TMCfg Q (PrepTape k)) : Turing.Tape TM0Sym :=
  ⟨projTM0 c.head, Turing.ListBlank.mk (c.left.map projTM0), Turing.ListBlank.mk (c.right.map projTM0)⟩

/-- Helper: `cfgToTM0Tape` commutes with `write`, `move .left`, and `move .right`. -/
theorem cfgToTM0Tape_move_left {k : ℕ} {Q : Type*} (q q' : Q) (L : List (PrepTape k))
    (h : PrepTape k) (R : List (PrepTape k)) :
    cfgToTM0Tape (match L with
      | [] => ⟨q', [], .tm0 default, h :: R⟩
      | l :: ls => ⟨q', ls, l, h :: R⟩) =
    (cfgToTM0Tape (⟨q, L, h, R⟩ : TMCfg Q (PrepTape k))).move .left := by
  cases L with
  | nil =>
      change (⟨default, Turing.ListBlank.mk [], Turing.ListBlank.mk (projTM0 h :: R.map projTM0)⟩ :
        Turing.Tape TM0Sym) = _
      simp [cfgToTM0Tape, Turing.Tape.move, Turing.ListBlank.head_mk, Turing.ListBlank.tail_mk,
        Turing.ListBlank.cons_mk]
  | cons l ls =>
      simp [cfgToTM0Tape, Turing.Tape.move, Turing.ListBlank.head_mk, Turing.ListBlank.tail_mk,
        Turing.ListBlank.cons_mk]

/-- Helper: `cfgToTM0Tape` commutes with `move .right`. -/
theorem cfgToTM0Tape_move_right {k : ℕ} {Q : Type*} (q q' : Q) (L : List (PrepTape k))
    (h : PrepTape k) (R : List (PrepTape k)) :
    cfgToTM0Tape (match R with
      | [] => ⟨q', h :: L, .tm0 default, []⟩
      | r :: rs => ⟨q', h :: L, r, rs⟩) =
    (cfgToTM0Tape (⟨q, L, h, R⟩ : TMCfg Q (PrepTape k))).move .right := by
  cases R with
  | nil =>
      change (⟨default, Turing.ListBlank.mk (projTM0 h :: L.map projTM0), Turing.ListBlank.mk []⟩ :
        Turing.Tape TM0Sym) = _
      simp [cfgToTM0Tape, Turing.Tape.move, Turing.ListBlank.head_mk, Turing.ListBlank.tail_mk,
        Turing.ListBlank.cons_mk]
  | cons r rs =>
      simp [cfgToTM0Tape, Turing.Tape.move, Turing.ListBlank.head_mk, Turing.ListBlank.tail_mk,
        Turing.ListBlank.cons_mk]

/-- Helper: `ListBlank.mk (l ++ List.replicate n default) = ListBlank.mk l`. -/
theorem listBlank_mk_append_replicate_default {Γ : Type*} [Inhabited Γ]
    (l : List Γ) (n : ℕ) :
    Turing.ListBlank.mk (l ++ List.replicate n default) = Turing.ListBlank.mk l := by
  apply Turing.ListBlank.ext
  intro i
  simp only [Turing.ListBlank.nth_mk]
  by_cases hi : i < l.length
  · rw [List.getI_eq_getElem _ (by simp; omega), List.getElem_append_left hi,
      List.getI_eq_getElem _ hi]
  · have hge : l.length ≤ i := Nat.le_of_not_lt hi
    rw [List.getI_eq_default _ hge]
    by_cases hi2 : i < (l ++ List.replicate n default).length
    · rw [List.getI_eq_getElem _ hi2, List.getElem_append_right hge, List.getElem_replicate]
    · rw [List.getI_eq_default _ (Nat.le_of_not_lt hi2)]

/-- Helper: deterministic step simulation in `runTM0` mode matches `TM0.step M₀` step-for-step,
reaching `.accept` iff `(StateTransition.eval (TM0.step M₀) c₀).Dom`. -/
theorem prepAndRunTM0_sim_iff {k : ℕ} {Λ : Type*} [Inhabited Λ] [DecidableEq Λ]
    (M₀ : Turing.TM0.Machine TM0Sym Λ) (S : Finset Λ)
    (hS : Turing.TM0.Supports M₀ (S : Set Λ))
    (c : TMCfg (PrepState k S) (PrepTape k)) (q₀ : { q : Λ // q ∈ S })
    (hcq : c.state = .runTM0 q₀) :
    (∃ c_acc, (prepAndRunTM0 k M₀ S hS).Reaches c c_acc ∧ c_acc.state = .accept) ↔
    (StateTransition.eval (Turing.TM0.step M₀) ⟨q₀.1, cfgToTM0Tape c⟩).Dom := by
  let M := prepAndRunTM0 k M₀ S hS
  have hstep_sim : ∀ (cfg : TMCfg (PrepState k S) (PrepTape k)) (q : { q : Λ // q ∈ S }),
      cfg.state = .runTM0 q →
      (M₀ q.1 (cfgToTM0Tape cfg).1 = none →
        ∃ c', M.StepRel cfg c' ∧ c'.state = .accept) ∧
      (∀ q' stmt, M₀ q.1 (cfgToTM0Tape cfg).1 = some (q', stmt) →
        ∃ (hq' : q' ∈ S) (c' : TMCfg (PrepState k S) (PrepTape k)),
          M.StepRel cfg c' ∧ c'.state = .runTM0 ⟨q', hq'⟩ ∧
          Turing.TM0.step M₀ ⟨q.1, cfgToTM0Tape cfg⟩ = some ⟨q', cfgToTM0Tape c'⟩) := by
    intro cfg q hst
    rcases cfg with ⟨st, L, h, R⟩
    simp only at hst; subst hst
    have hdelta_none : M₀ q.1 (projTM0 h) = none →
        M.delta (.runTM0 q) h = some (.accept, h, .stay) := by
      intro hnone
      unfold M prepAndRunTM0
      dsimp only
      split
      · rfl
      · rename_i hsome; rw [hnone] at hsome; cases hsome
    have hdelta_some : ∀ q' stmt, M₀ q.1 (projTM0 h) = some (q', stmt) →
        ∃ hq' : q' ∈ S, M.delta (.runTM0 q) h =
          match stmt with
          | .write g => some (.runTM0 ⟨q', hq'⟩, .tm0 g, .stay)
          | .move .left => some (.runTM0 ⟨q', hq'⟩, h, .left)
          | .move .right => some (.runTM0 ⟨q', hq'⟩, h, .right) := by
      intro q' stmt hsome
      have hq' : q' ∈ S := hS.2 (by rw [hsome]; rfl) q.2
      refine ⟨hq', ?_⟩
      unfold M prepAndRunTM0
      dsimp only
      split
      · rename_i hnone; rw [hsome] at hnone; cases hnone
      · rename_i q'' stmt'' htr
        rw [hsome] at htr
        have heq := Option.some.inj htr
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        cases stmt with
        | write _ => rfl
        | move d => cases d <;> rfl
    constructor
    · intro hnone
      refine ⟨⟨.accept, L, h, R⟩, ?_, rfl⟩
      unfold ChomTM.StepRel ChomTM.step
      rw [hdelta_none (by simpa [cfgToTM0Tape] using hnone)]
    · intro q' stmt hsome
      have hsome' : M₀ q.1 (projTM0 h) = some (q', stmt) := by simpa [cfgToTM0Tape] using hsome
      rcases hdelta_some q' stmt hsome' with ⟨hq', hdel⟩
      cases stmt with
      | write g =>
          refine ⟨hq', ⟨.runTM0 ⟨q', hq'⟩, L, .tm0 g, R⟩, ?_, rfl, ?_⟩
          · unfold ChomTM.StepRel ChomTM.step; rw [hdel]
          · unfold Turing.TM0.step; dsimp only; rw [hsome]; rfl
      | move d =>
          cases d with
          | left =>
              let c' : TMCfg (PrepState k S) (PrepTape k) :=
                match L with
                | [] => ⟨.runTM0 ⟨q', hq'⟩, [], .tm0 default, h :: R⟩
                | l :: ls => ⟨.runTM0 ⟨q', hq'⟩, ls, l, h :: R⟩
              refine ⟨hq', c', ?_, ?_, ?_⟩
              · unfold ChomTM.StepRel ChomTM.step; rw [hdel]; cases L <;> rfl
              · cases L <;> rfl
              · simp only [Turing.TM0.step, hsome, Option.map_some, Option.some.injEq]
                congr 1
                dsimp only [c']
                cases L with
                | nil =>
                    exact (cfgToTM0Tape_move_left (PrepState.runTM0 q)
                      (PrepState.runTM0 ⟨q', hq'⟩) [] h R).symm
                | cons l ls =>
                    exact (cfgToTM0Tape_move_left (PrepState.runTM0 q)
                      (PrepState.runTM0 ⟨q', hq'⟩) (l :: ls) h R).symm
          | right =>
              let c' : TMCfg (PrepState k S) (PrepTape k) :=
                match R with
                | [] => ⟨.runTM0 ⟨q', hq'⟩, h :: L, .tm0 default, []⟩
                | r :: rs => ⟨.runTM0 ⟨q', hq'⟩, h :: L, r, rs⟩
              refine ⟨hq', c', ?_, ?_, ?_⟩
              · unfold ChomTM.StepRel ChomTM.step; rw [hdel]; cases R <;> rfl
              · cases R <;> rfl
              · simp only [Turing.TM0.step, hsome, Option.map_some, Option.some.injEq]
                congr 1
                dsimp only [c']
                cases R with
                | nil =>
                    exact (cfgToTM0Tape_move_right (PrepState.runTM0 q)
                      (PrepState.runTM0 ⟨q', hq'⟩) L h []).symm
                | cons r rs =>
                    exact (cfgToTM0Tape_move_right (PrepState.runTM0 q)
                      (PrepState.runTM0 ⟨q', hq'⟩) L h (r :: rs)).symm
  -- Deterministic uniqueness of `M.StepRel`
  have hdet : ∀ a b₁ b₂, M.StepRel a b₁ → M.StepRel a b₂ → b₁ = b₂ := by
    intro a b₁ b₂ h1 h2
    unfold ChomTM.StepRel at h1 h2
    rw [h1] at h2; exact Option.some.inj h2
  -- No step leaves `.accept`
  have hno_acc : ∀ a b, a.state = .accept → ¬ M.StepRel a b := by
    intro a b ha hst
    unfold ChomTM.StepRel ChomTM.step M prepAndRunTM0 at hst
    rw [ha] at hst; simp at hst
  constructor
  · rintro ⟨c_acc, hreach, hacc⟩
    suffices ∀ cfg₁ cfg₂, M.Reaches cfg₁ cfg₂ → cfg₂.state = .accept →
        ∀ q : { q : Λ // q ∈ S }, cfg₁.state = .runTM0 q →
        (StateTransition.eval (Turing.TM0.step M₀) ⟨q.1, cfgToTM0Tape cfg₁⟩).Dom by
      exact this c c_acc hreach hacc q₀ hcq
    intro cfg₁ cfg₂ hr hacc₂
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl =>
        intro q hq
        rw [hq] at hacc₂; cases hacc₂
    | head hst hrest ih =>
        rename_i a b
        intro q hq
        cases htr : M₀ q.1 (cfgToTM0Tape a).1 with
        | none =>
            have hmem : ⟨q.1, cfgToTM0Tape a⟩ ∈
                StateTransition.eval (Turing.TM0.step M₀) ⟨q.1, cfgToTM0Tape a⟩ := by
              rw [StateTransition.mem_eval]
              exact ⟨Relation.ReflTransGen.refl, by simp [Turing.TM0.step, htr]⟩
            exact Part.dom_iff_mem.2 ⟨_, hmem⟩
        | some val =>
            rcases val with ⟨q', stmt⟩
            rcases (hstep_sim a q hq).2 q' stmt htr with ⟨hq', c', hst', hc'q, htm0⟩
            have hbc : b = c' := hdet a b c' hst hst'
            subst hbc
            have hdom' := ih ⟨q', hq'⟩ hc'q
            have hreach1 : StateTransition.Reaches (Turing.TM0.step M₀)
                ⟨q.1, cfgToTM0Tape a⟩ ⟨q', cfgToTM0Tape b⟩ :=
              Relation.ReflTransGen.single htm0
            rwa [StateTransition.reaches_eval hreach1]
  · intro hdom
    rcases Part.dom_iff_mem.1 hdom with ⟨cf, hcf⟩
    rw [StateTransition.mem_eval] at hcf
    rcases hcf with ⟨hreach0, hhalt0⟩
    suffices ∀ t₁ t₂, StateTransition.Reaches (Turing.TM0.step M₀) t₁ t₂ →
        Turing.TM0.step M₀ t₂ = none →
        ∀ (cfg : TMCfg (PrepState k S) (PrepTape k)) (q : { q : Λ // q ∈ S }),
          cfg.state = .runTM0 q → t₁ = ⟨q.1, cfgToTM0Tape cfg⟩ →
          ∃ c_acc, M.Reaches cfg c_acc ∧ c_acc.state = .accept by
      exact this _ _ hreach0 hhalt0 c q₀ hcq rfl
    intro t₁ t₂ hr0 hh0
    induction hr0 using Relation.ReflTransGen.head_induction_on with
    | refl =>
        intro cfg q hq ht1
        subst ht1
        have hnone : M₀ q.1 (cfgToTM0Tape cfg).1 = none := by
          unfold Turing.TM0.step at hh0
          cases htr : M₀ q.1 (cfgToTM0Tape cfg).1 with
          | none => rfl
          | some _ => simp [htr] at hh0
        rcases (hstep_sim cfg q hq).1 hnone with ⟨c', hst', hacc'⟩
        exact ⟨c', Relation.ReflTransGen.single hst', hacc'⟩
    | head hst0 hrest0 ih =>
        rename_i t₁' t_mid
        intro cfg q hq ht1
        subst ht1
        cases htr : M₀ q.1 (cfgToTM0Tape cfg).1 with
        | none =>
            have : Turing.TM0.step M₀ ⟨q.1, cfgToTM0Tape cfg⟩ = none := by
              simp [Turing.TM0.step, htr]
            rw [this] at hst0; cases hst0
        | some val =>
            rcases val with ⟨q', stmt⟩
            rcases (hstep_sim cfg q hq).2 q' stmt htr with ⟨hq', c', hst', hc'q, htm0⟩
            rw [htm0] at hst0
            have hbeq : t_mid = ⟨q', cfgToTM0Tape c'⟩ := (Option.some.inj hst0).symm
            rcases ih c' ⟨q', hq'⟩ hc'q hbeq with ⟨c_acc, hr', hacc'⟩
            exact ⟨c_acc, Relation.ReflTransGen.head hst' hr', hacc'⟩

/-- Helper: walking left in `goLeft a` across non-blank cells `L` with trailing blank padding
`List.replicate m (.tm0 default)` on the far left. -/
theorem prep_walk_goLeft {k : ℕ} {Λ : Type*} [Inhabited Λ] [DecidableEq Λ]
    (M₀ : Turing.TM0.Machine TM0Sym Λ) (S : Finset Λ)
    (hS : Turing.TM0.Supports M₀ (S : Set Λ)) (a : Fin k) :
    ∀ (L R : List (PrepTape k)) (m : ℕ) (h : PrepTape k),
      (∀ x ∈ L, x ≠ .tm0 default) → h ≠ .tm0 default →
      (prepAndRunTM0 k M₀ S hS).Reaches
        ⟨.goLeft a, L ++ List.replicate m (.tm0 default), h, R⟩
        ⟨.goLeft a, List.replicate (m - 1) (.tm0 default), .tm0 default, L.reverse ++ h :: R⟩ := by
  intro L
  induction L with
  | nil =>
      intro R m h _ hh
      cases m with
      | zero =>
          refine Relation.ReflTransGen.single ?_
          unfold ChomTM.StepRel ChomTM.step prepAndRunTM0
          dsimp only
          cases h with
          | tm0 t =>
              have hne : t ≠ default := fun he => hh (congrArg PrepTape.tm0 he)
              simp only [hne, ↓reduceIte]
              rfl
          | inp b => rfl
          | consumed => rfl
      | succ m =>
          refine Relation.ReflTransGen.single ?_
          unfold ChomTM.StepRel ChomTM.step prepAndRunTM0
          dsimp only
          cases h with
          | tm0 t =>
              have hne : t ≠ default := fun he => hh (congrArg PrepTape.tm0 he)
              simp only [hne, ↓reduceIte, List.nil_append, List.replicate_succ, Nat.add_sub_cancel]
              rfl
          | inp b => simp [List.replicate_succ]
          | consumed => simp [List.replicate_succ]
  | cons l ls ih =>
      intro R m h hL hh
      have hstep : (prepAndRunTM0 k M₀ S hS).StepRel
          ⟨.goLeft a, (l :: ls) ++ List.replicate m (.tm0 default), h, R⟩
          ⟨.goLeft a, ls ++ List.replicate m (.tm0 default), l, h :: R⟩ := by
        unfold ChomTM.StepRel ChomTM.step prepAndRunTM0
        dsimp only
        cases h with
        | tm0 t =>
            have hne : t ≠ default := fun he => hh (congrArg PrepTape.tm0 he)
            simp only [hne, ↓reduceIte, List.cons_append]
        | inp b => rfl
        | consumed => rfl
      have hrest := ih (h :: R) m l (fun x hx => hL x (List.mem_cons_of_mem _ hx))
        (hL l List.mem_cons_self)
      have hrev : ls.reverse ++ l :: h :: R = (l :: ls).reverse ++ h :: R := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev] at hrest
      exact Relation.ReflTransGen.head hstep hrest

/-- Helper: writing `r` copies of `.tm0 (mkTM0Sym false .bit0)` moving left from blank-padded
left tape `List.replicate m (.tm0 default)` in `writeZeros`. -/
theorem prep_writeZeros {k : ℕ} {Λ : Type*} [Inhabited Λ] [DecidableEq Λ]
    (M₀ : Turing.TM0.Machine TM0Sym Λ) (S : Finset Λ)
    (hS : Turing.TM0.Supports M₀ (S : Set Λ)) :
    ∀ (r : ℕ) (hr : r < k + 1) (m : ℕ) (R : List (PrepTape k)),
      (prepAndRunTM0 k M₀ S hS).Reaches
        ⟨.writeZeros ⟨r, hr⟩, List.replicate m (.tm0 default), .tm0 default, R⟩
        ⟨.writeZeros ⟨0, Nat.zero_lt_succ k⟩, List.replicate (m - r) (.tm0 default), .tm0 default,
          List.replicate r (.tm0 (mkTM0Sym false .bit0)) ++ R⟩ := by
  intro r
  induction r with
  | zero => intro _ m R; exact Relation.ReflTransGen.refl
  | succ r ih =>
      intro hr m R
      have hstep : (prepAndRunTM0 k M₀ S hS).StepRel
          ⟨.writeZeros ⟨r + 1, hr⟩, List.replicate m (.tm0 default), .tm0 default, R⟩
          ⟨.writeZeros ⟨r, Nat.lt_of_succ_lt hr⟩, List.replicate (m - 1) (.tm0 default),
            .tm0 default, .tm0 (mkTM0Sym false .bit0) :: R⟩ := by
        unfold ChomTM.StepRel ChomTM.step prepAndRunTM0
        cases m <;> simp [List.replicate_succ]
      have hrest := ih (Nat.lt_of_succ_lt hr) (m - 1) (.tm0 (mkTM0Sym false .bit0) :: R)
      have hsub : m - 1 - r = m - (r + 1) := by omega
      rw [hsub] at hrest
      have hrep : List.replicate r (.tm0 (mkTM0Sym false .bit0)) ++
          .tm0 (mkTM0Sym false .bit0) :: R =
          List.replicate (r + 1) (.tm0 (mkTM0Sym false .bit0)) ++ R := by
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]
      rw [hrep] at hrest
      exact Relation.ReflTransGen.head hstep hrest

/-- Helper: walking right in `seekInput` across non-blank non-`inp` symbols `mid`. -/
theorem prep_walk_seekInput {k : ℕ} {Λ : Type*} [Inhabited Λ] [DecidableEq Λ]
    (M₀ : Turing.TM0.Machine TM0Sym Λ) (S : Finset Λ)
    (hS : Turing.TM0.Supports M₀ (S : Set Λ)) :
    ∀ (mid L R : List (PrepTape k)),
      (∀ x ∈ mid, x ≠ .tm0 default ∧ ∀ a, x ≠ .inp a) →
      (prepAndRunTM0 k M₀ S hS).Reaches
        ⟨.seekInput, L, match mid ++ R with | [] => .tm0 default | x :: _ => x,
          match mid ++ R with | [] => [] | _ :: xs => xs⟩
        ⟨.seekInput, mid.reverse ++ L, match R with | [] => .tm0 default | x :: _ => x,
          match R with | [] => [] | _ :: xs => xs⟩ := by
  intro mid
  induction mid with
  | nil => intro L R _; exact Relation.ReflTransGen.refl
  | cons m ms ih =>
      intro L R hmid
      have hm := hmid m List.mem_cons_self
      have hstep : (prepAndRunTM0 k M₀ S hS).StepRel
          ⟨.seekInput, L, m, ms ++ R⟩
          ⟨.seekInput, m :: L, match ms ++ R with | [] => .tm0 default | x :: _ => x,
            match ms ++ R with | [] => [] | _ :: xs => xs⟩ := by
        unfold ChomTM.StepRel ChomTM.step prepAndRunTM0
        cases m with
        | inp a => exact False.elim (hm.2 a rfl)
        | consumed => cases hms : ms ++ R <;> rfl
        | tm0 t =>
            have hne : t ≠ default := fun he => hm.1 (congrArg PrepTape.tm0 he)
            dsimp only
            cases hms : ms ++ R <;> simp only [hne, ↓reduceIte]
      have hrest := ih (m :: L) R (fun x hx => hmid x (List.mem_cons_of_mem _ hx))
      have hrev : ms.reverse ++ m :: L = (m :: ms).reverse ++ L := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev] at hrest
      exact Relation.ReflTransGen.head hstep hrest

/-- Helper: erasing `n + 1` `.consumed` cells moving left in `cleanConsumed`. -/
theorem prep_erase_consumed {k : ℕ} {Λ : Type*} [Inhabited Λ] [DecidableEq Λ]
    (M₀ : Turing.TM0.Machine TM0Sym Λ) (S : Finset Λ)
    (hS : Turing.TM0.Supports M₀ (S : Set Λ)) :
    ∀ (n : ℕ) (L R : List (PrepTape k)),
      (prepAndRunTM0 k M₀ S hS).Reaches
        ⟨.cleanConsumed, List.replicate n .consumed ++ L, .consumed, R⟩
        ⟨.cleanConsumed, L.tail, L.headD (.tm0 default),
          List.replicate (n + 1) (.tm0 default) ++ R⟩ := by
  intro n
  induction n with
  | zero =>
      intro L R
      cases L with
      | nil =>
          refine Relation.ReflTransGen.single ?_
          unfold ChomTM.StepRel ChomTM.step prepAndRunTM0
          rfl
      | cons l ls =>
          refine Relation.ReflTransGen.single ?_
          unfold ChomTM.StepRel ChomTM.step prepAndRunTM0
          rfl
  | succ n ih =>
      intro L R
      have hstep : (prepAndRunTM0 k M₀ S hS).StepRel
          ⟨.cleanConsumed, List.replicate (n + 1) .consumed ++ L, .consumed, R⟩
          ⟨.cleanConsumed, List.replicate n .consumed ++ L, .consumed, .tm0 default :: R⟩ := by
        unfold ChomTM.StepRel ChomTM.step prepAndRunTM0
        simp only [List.replicate_succ, List.cons_append]
      have hrest := ih L (.tm0 default :: R)
      have hrep : List.replicate (n + 1) (.tm0 default) ++ .tm0 default :: R =
          List.replicate (n + 2) (.tm0 default) ++ R := by
        simp [List.replicate_succ', List.append_assoc]
      rw [hrep] at hrest
      exact Relation.ReflTransGen.head hstep hrest

/-- Helper: walking left in `goLeftFinal` across non-blank `tm0` symbols with trailing blank
padding `List.replicate m (.tm0 default)`. -/
theorem prep_walk_goLeftFinal {k : ℕ} {Λ : Type*} [Inhabited Λ] [DecidableEq Λ]
    (M₀ : Turing.TM0.Machine TM0Sym Λ) (S : Finset Λ)
    (hS : Turing.TM0.Supports M₀ (S : Set Λ)) :
    ∀ (L R : List (PrepTape k)) (m : ℕ) (h : PrepTape k),
      (∀ x ∈ L, ∃ t : TM0Sym, x = .tm0 t ∧ t ≠ default) →
      (∃ t : TM0Sym, h = .tm0 t ∧ t ≠ default) →
      (prepAndRunTM0 k M₀ S hS).Reaches
        ⟨.goLeftFinal, L ++ List.replicate m (.tm0 default), h, R⟩
        ⟨.goLeftFinal, List.replicate (m - 1) (.tm0 default), .tm0 default, L.reverse ++ h :: R⟩ := by
  intro L
  induction L with
  | nil =>
      rintro R m _ _ ⟨t, rfl, ht⟩
      cases m with
      | zero =>
          refine Relation.ReflTransGen.single ?_
          unfold ChomTM.StepRel ChomTM.step prepAndRunTM0
          dsimp only
          simp only [ht, ↓reduceIte]
          rfl
      | succ m =>
          refine Relation.ReflTransGen.single ?_
          unfold ChomTM.StepRel ChomTM.step prepAndRunTM0
          dsimp only
          simp only [ht, ↓reduceIte, List.nil_append, List.replicate_succ, Nat.add_sub_cancel]
          rfl
  | cons l ls ih =>
      rintro R m _ hL ⟨t, rfl, ht⟩
      have hstep : (prepAndRunTM0 k M₀ S hS).StepRel
          ⟨.goLeftFinal, (l :: ls) ++ List.replicate m (.tm0 default), .tm0 t, R⟩
          ⟨.goLeftFinal, ls ++ List.replicate m (.tm0 default), l, .tm0 t :: R⟩ := by
        unfold ChomTM.StepRel ChomTM.step prepAndRunTM0
        dsimp only
        simp only [ht, ↓reduceIte, List.cons_append]
      have hrest := ih (.tm0 t :: R) m l (fun x hx => hL x (List.mem_cons_of_mem _ hx))
        (hL l List.mem_cons_self)
      have hrev : ls.reverse ++ l :: .tm0 t :: R = (l :: ls).reverse ++ .tm0 t :: R := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev] at hrest
      exact Relation.ReflTransGen.head hstep hrest

/-- Full preprocessing correctness: `prepAndRunTM0` transforms input `w : List (Fin k)` into the
exact `TM0` initial tape for `TM2to1.trInit K'.main (PartrecToTM2.trList [encodeFinWord w])` and
enters `.runTM0 ⟨default, hS.1⟩`. -/
theorem prepAndRunTM0_reaches_tm0_init {k : ℕ} {Λ : Type*} [Inhabited Λ] [DecidableEq Λ]
    (M₀ : Turing.TM0.Machine TM0Sym Λ) (S : Finset Λ)
    (hS : Turing.TM0.Supports M₀ (S : Set Λ)) (w : List (Fin k)) :
    ∃ c : TMCfg (PrepState k S) (PrepTape k),
      (prepAndRunTM0 k M₀ S hS).Reaches ((prepAndRunTM0 k M₀ S hS).init w) c ∧
      c.state = .runTM0 ⟨default, hS.1⟩ ∧
      cfgToTM0Tape c = Turing.Tape.mk₁
        (Turing.TM2to1.trInit (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
          (Turing.PartrecToTM2.trList [encodeFinWord w])) := by
  let M := prepAndRunTM0 k M₀ S hS
  let encBits : List (Fin k) → List (PrepTape k) := fun u =>
    (wordToBits u).map fun b => .tm0 (mkTM0Sym false (boolToTM2Sym b))
  have henc_ne : ∀ u x, x ∈ encBits u → ∃ t : TM0Sym, x = .tm0 t ∧ t ≠ default := by
    intro u x hx
    rcases List.mem_map.1 hx with ⟨b, -, rfl⟩
    exact ⟨mkTM0Sym false (boolToTM2Sym b), rfl, mkTM0Sym_ne_default _ _⟩
  -- Main loop invariant: for any prefix `u`, suffix `v`, and trailing blank count `m`,
  -- processing `v` reaches `seekInput` at the right blank with `u ++ v` encoded.
  let headInp : List (Fin k) → PrepTape k := fun v =>
    match v with | [] => .tm0 default | a :: _ => .inp a
  let tailInp : List (Fin k) → List (PrepTape k) := fun v =>
    match v with | [] => [] | _ :: vs => vs.map PrepTape.inp
  have hloop : ∀ (v u : List (Fin k)) (m : ℕ),
      ∃ m' : ℕ, M.Reaches
        ⟨.seekInput,
          (List.replicate u.length .consumed ++ encBits u) ++ List.replicate m (.tm0 default),
          headInp v, tailInp v⟩
        ⟨.seekInput,
          (List.replicate (u ++ v).length .consumed ++ encBits (u ++ v)) ++
            List.replicate m' (.tm0 default),
          .tm0 default, []⟩ := by
    intro v
    induction v with
    | nil =>
        intro u m
        refine ⟨m, ?_⟩
        rw [List.append_nil]
        exact Relation.ReflTransGen.refl
    | cons a vs ih =>
        intro u m
        let L_cur := List.replicate u.length .consumed ++ encBits u
        have hL_ne : ∀ x ∈ L_cur, x ≠ .tm0 default := by
          intro x hx
          simp only [L_cur, List.mem_append, List.mem_replicate] at hx
          rcases hx with ⟨-, rfl⟩ | hx'
          · intro h; cases h
          · rcases henc_ne u x hx' with ⟨t, rfl, ht⟩
            intro h; exact ht (PrepTape.tm0.inj h)
        -- Step 1 + Step 2: consume `a`, walk left across `L_cur` to first blank
        have h12 : M.Reaches
            ⟨.seekInput, L_cur ++ List.replicate m (.tm0 default), .inp a, vs.map PrepTape.inp⟩
            ⟨.goLeft a, List.replicate (m - 1) (.tm0 default), .tm0 default,
              L_cur.reverse ++ .consumed :: vs.map PrepTape.inp⟩ := by
          cases hLc : L_cur with
          | nil =>
              cases m with
              | zero =>
                  refine Relation.ReflTransGen.single ?_
                  unfold ChomTM.StepRel ChomTM.step M prepAndRunTM0
                  simp
              | succ m =>
                  refine Relation.ReflTransGen.single ?_
                  unfold ChomTM.StepRel ChomTM.step M prepAndRunTM0
                  simp [List.replicate_succ]
          | cons l ls =>
              have hs1 : M.StepRel
                  ⟨.seekInput, (l :: ls) ++ List.replicate m (.tm0 default), .inp a,
                    vs.map PrepTape.inp⟩
                  ⟨.goLeft a, ls ++ List.replicate m (.tm0 default), l,
                    .consumed :: vs.map PrepTape.inp⟩ := by
                unfold ChomTM.StepRel ChomTM.step M prepAndRunTM0
                simp
              have hl_ne : l ≠ .tm0 default := hL_ne l (by rw [hLc]; exact List.mem_cons_self)
              have hls_ne : ∀ x ∈ ls, x ≠ .tm0 default := fun x hx =>
                hL_ne x (by rw [hLc]; exact List.mem_cons_of_mem _ hx)
              have hs2 := prep_walk_goLeft M₀ S hS a ls (.consumed :: vs.map PrepTape.inp) m l
                hls_ne hl_ne
              have hrev : ls.reverse ++ l :: .consumed :: vs.map PrepTape.inp =
                  (l :: ls).reverse ++ .consumed :: vs.map PrepTape.inp := by
                simp [List.reverse_cons, List.append_assoc]
              rw [hrev] at hs2
              exact Relation.ReflTransGen.head hs1 hs2
        -- Step 3: write `.bit1`, move left into `writeZeros a.val`
        have hs3 : M.StepRel
            ⟨.goLeft a, List.replicate (m - 1) (.tm0 default), .tm0 default,
              L_cur.reverse ++ .consumed :: vs.map PrepTape.inp⟩
            ⟨.writeZeros ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩,
              List.replicate (m - 1 - 1) (.tm0 default), .tm0 default,
              .tm0 (mkTM0Sym false .bit1) :: (L_cur.reverse ++ .consumed :: vs.map PrepTape.inp)⟩ := by
          unfold ChomTM.StepRel ChomTM.step M prepAndRunTM0
          dsimp only
          generalize m - 1 = k'
          cases k' <;> simp only [↓reduceIte, List.replicate_zero, List.replicate_succ,
            Nat.zero_sub, Nat.add_sub_cancel]
        -- Step 4: write `a.val` `.bit0`s moving left
        have hs4 := prep_writeZeros M₀ S hS a.val (Nat.lt_succ_of_lt a.isLt) (m - 1 - 1)
          (.tm0 (mkTM0Sym false .bit1) :: (L_cur.reverse ++ .consumed :: vs.map PrepTape.inp))
        -- Step 5: `writeZeros 0` steps right onto first written bit, pushing one `.tm0 default` onto left
        let writtenA : List (PrepTape k) :=
          List.replicate a.val (.tm0 (mkTM0Sym false .bit0)) ++ [.tm0 (mkTM0Sym false .bit1)]
        let mid : List (PrepTape k) := writtenA ++ L_cur.reverse ++ [.consumed]
        have hmid_eq : List.replicate a.val (.tm0 (mkTM0Sym false .bit0)) ++
            .tm0 (mkTM0Sym false .bit1) :: (L_cur.reverse ++ .consumed :: vs.map PrepTape.inp) =
            mid ++ vs.map PrepTape.inp := by
          simp [mid, writtenA, List.append_assoc]
        have hmid_ne : mid ≠ [] := by simp [mid, writtenA]
        let m₁ := (m - 1 - 1 - a.val) + 1
        have hs5 : M.StepRel
            ⟨.writeZeros ⟨0, Nat.zero_lt_succ k⟩,
              List.replicate (m - 1 - 1 - a.val) (.tm0 default), .tm0 default,
              mid ++ vs.map PrepTape.inp⟩
            ⟨.seekInput, List.replicate m₁ (.tm0 default),
              match mid ++ vs.map PrepTape.inp with | [] => .tm0 default | x :: _ => x,
              match mid ++ vs.map PrepTape.inp with | [] => [] | _ :: xs => xs⟩ := by
          unfold ChomTM.StepRel ChomTM.step M prepAndRunTM0
          cases hmv : mid ++ vs.map PrepTape.inp with
          | nil => exact False.elim (hmid_ne (List.append_eq_nil_iff.1 hmv).1)
          | cons x xs => simp [m₁, List.replicate_succ]
        -- Step 6: walk right across `mid` in `seekInput`
        have hmid_ok : ∀ x ∈ mid, x ≠ .tm0 default ∧ ∀ b, x ≠ .inp b := by
          intro x hx
          simp only [mid, writtenA, List.mem_append, List.mem_replicate, List.mem_singleton,
            List.mem_reverse] at hx
          rcases hx with (((⟨-, rfl⟩ | rfl) | hL) | rfl)
          · exact ⟨fun h => mkTM0Sym_ne_default _ _ (PrepTape.tm0.inj h), fun _ h => by cases h⟩
          · exact ⟨fun h => mkTM0Sym_ne_default _ _ (PrepTape.tm0.inj h), fun _ h => by cases h⟩
          · simp only [L_cur, List.mem_append, List.mem_replicate] at hL
            rcases hL with ⟨-, rfl⟩ | hx'
            · exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
            · rcases henc_ne u x hx' with ⟨t, rfl, ht⟩
              exact ⟨fun h => ht (PrepTape.tm0.inj h), fun _ h => by cases h⟩
          · exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
        have hs6 := prep_walk_seekInput M₀ S hS mid (List.replicate m₁ (.tm0 default))
          (vs.map PrepTape.inp) hmid_ok
        have hmid_rev : mid.reverse =
            List.replicate (u ++ [a]).length .consumed ++ encBits (u ++ [a]) := by
          have hwA : writtenA.reverse = (bitsOfFin a).map (fun b => .tm0 (mkTM0Sym false (boolToTM2Sym b))) := by
            simp [writtenA, bitsOfFin, boolToTM2Sym]
          simp only [mid, List.reverse_append, List.reverse_singleton, List.reverse_reverse,
            List.append_assoc, L_cur, List.length_append, List.length_singleton,
            List.replicate_succ, List.singleton_append, encBits, wordToBits, List.flatMap_append,
            List.flatMap_singleton, List.map_append]
          rw [hwA]
        -- Combine steps 1–6 and apply `ih (u ++ [a]) m₁`!
        have hstep_all : M.Reaches
            ⟨.seekInput, L_cur ++ List.replicate m (.tm0 default), .inp a, vs.map PrepTape.inp⟩
            ⟨.seekInput,
              (List.replicate (u ++ [a]).length .consumed ++ encBits (u ++ [a])) ++
                List.replicate m₁ (.tm0 default),
              headInp vs, tailInp vs⟩ := by
          have h34 : M.Reaches
              ⟨.goLeft a, List.replicate (m - 1) (.tm0 default), .tm0 default,
                L_cur.reverse ++ .consumed :: vs.map PrepTape.inp⟩
              ⟨.writeZeros ⟨0, Nat.zero_lt_succ k⟩,
                List.replicate (m - 1 - 1 - a.val) (.tm0 default), .tm0 default,
                mid ++ vs.map PrepTape.inp⟩ := by
            rw [← hmid_eq]
            exact Relation.ReflTransGen.head hs3 hs4
          have h56 := Relation.ReflTransGen.head hs5 hs6
          rw [hmid_rev] at h56
          have hvs_match : (match vs.map PrepTape.inp with | [] => .tm0 default | x :: _ => x) =
              headInp vs := by
            cases vs <;> rfl
          have hvs_tail : (match vs.map PrepTape.inp with | [] => [] | _ :: xs => xs) =
              tailInp vs := by
            cases vs <;> rfl
          rw [hvs_match, hvs_tail] at h56
          exact Relation.ReflTransGen.trans (Relation.ReflTransGen.trans h12 h34) h56
        rcases ih (u ++ [a]) m₁ with ⟨m', hrest⟩
        have hcat : (u ++ [a]) ++ vs = u ++ (a :: vs) := by simp [List.append_assoc]
        rw [hcat] at hrest
        exact ⟨m', Relation.ReflTransGen.trans hstep_all hrest⟩
  -- Run `hloop w [] 0` from `M.init w`!
  rcases hloop w [] 0 with ⟨m', hrun⟩
  have hrun' : M.Reaches (M.init w)
      ⟨.seekInput,
        (List.replicate w.length .consumed ++ encBits w) ++ List.replicate m' (.tm0 default),
        .tm0 default, []⟩ := by
    have hinit_eq : M.init w =
        ⟨.seekInput,
          (List.replicate ([] : List (Fin k)).length .consumed ++ encBits []) ++
            List.replicate 0 (.tm0 default),
          headInp w, tailInp w⟩ := by
      cases w <;> rfl
    rw [hinit_eq]
    have hnil : ([] : List (Fin k)) ++ w = w := rfl
    simpa only [hnil] using hrun
  clear hrun
  have hrun := hrun'
  cases hw : w with
  | nil =>
      rw [hw] at hrun
      simp only [List.length_nil, List.replicate_zero, List.nil_append, encBits, wordToBits,
        List.flatMap_nil, List.map_nil] at hrun
      have ha1 : M.StepRel
          ⟨.seekInput, List.replicate m' (.tm0 default), .tm0 default, []⟩
          ⟨.cleanConsumed, List.replicate (m' - 1) (.tm0 default), .tm0 default, [.tm0 default]⟩ := by
        unfold ChomTM.StepRel ChomTM.step M prepAndRunTM0
        dsimp only
        cases m' <;> simp only [↓reduceIte, List.replicate_zero, List.replicate_succ,
          Nat.zero_sub, Nat.add_sub_cancel]
      have ha2 : M.StepRel
          ⟨.cleanConsumed, List.replicate (m' - 1) (.tm0 default), .tm0 default, [.tm0 default]⟩
          ⟨.writeCons, List.replicate (m' - 1 - 1) (.tm0 default), .tm0 default,
            [.tm0 (mkTM0Sym false .bit1), .tm0 default]⟩ := by
        unfold ChomTM.StepRel ChomTM.step M prepAndRunTM0
        dsimp only
        generalize m' - 1 = k'
        cases k' <;> simp only [↓reduceIte, List.replicate_zero, List.replicate_succ,
          Nat.zero_sub, Nat.add_sub_cancel]
      have ha3 : M.StepRel
          ⟨.writeCons, List.replicate (m' - 1 - 1) (.tm0 default), .tm0 default,
            [.tm0 (mkTM0Sym false .bit1), .tm0 default]⟩
          ⟨.runTM0 ⟨default, hS.1⟩, List.replicate (m' - 1 - 1) (.tm0 default),
            .tm0 (mkTM0Sym true .cons), [.tm0 (mkTM0Sym false .bit1), .tm0 default]⟩ := by
        unfold ChomTM.StepRel ChomTM.step M prepAndRunTM0
        simp
      refine ⟨⟨.runTM0 ⟨default, hS.1⟩, List.replicate (m' - 1 - 1) (.tm0 default),
        .tm0 (mkTM0Sym true .cons), [.tm0 (mkTM0Sym false .bit1), .tm0 default]⟩,
        Relation.ReflTransGen.trans hrun
          (Relation.ReflTransGen.head ha1 (Relation.ReflTransGen.head ha2
            (Relation.ReflTransGen.single ha3))),
        rfl, ?_⟩
      rw [trInit_trList_encodeFinWord]
      simp only [wordToBits, List.flatMap_nil, List.reverse_nil, List.map_nil, cfgToTM0Tape,
        projTM0, Turing.Tape.mk₁, Turing.Tape.mk₂, Turing.Tape.mk', Turing.ListBlank.head_mk,
        Turing.ListBlank.tail_mk, List.map_replicate, List.map_cons, List.map_nil,
        List.headI_cons, List.tail_cons]
      have hL0 : Turing.ListBlank.mk (List.replicate (m' - 1 - 1) (default : TM0Sym)) =
          Turing.ListBlank.mk [] := by
        simpa using listBlank_mk_append_replicate_default ([] : List TM0Sym) (m' - 1 - 1)
      have hR0 : Turing.ListBlank.mk [mkTM0Sym false .bit1, (default : TM0Sym)] =
          Turing.ListBlank.mk [mkTM0Sym false .bit1] := by
        simpa using listBlank_mk_append_replicate_default [mkTM0Sym false .bit1] 1
      rw [hL0, hR0]
  | cons a₀ ws =>
      rw [hw] at hrun
      have ha1 : M.StepRel
          ⟨.seekInput,
            (List.replicate (a₀ :: ws).length .consumed ++ encBits (a₀ :: ws)) ++
              List.replicate m' (.tm0 default),
            .tm0 default, []⟩
          ⟨.cleanConsumed,
            List.replicate ws.length .consumed ++
              (encBits (a₀ :: ws) ++ List.replicate m' (.tm0 default)),
            .consumed, [.tm0 default]⟩ := by
        unfold ChomTM.StepRel ChomTM.step M prepAndRunTM0
        dsimp only
        simp only [↓reduceIte, List.length_cons, List.replicate_succ, List.cons_append,
          List.append_assoc]
      have ha2 := prep_erase_consumed M₀ S hS ws.length
        (encBits (a₀ :: ws) ++ List.replicate m' (.tm0 default)) [.tm0 default]
      let restEnc : List (PrepTape k) :=
        (List.replicate a₀.val false ++ wordToBits ws).map fun b =>
          .tm0 (mkTM0Sym false (boolToTM2Sym b))
      have henc_cons : encBits (a₀ :: ws) = .tm0 (mkTM0Sym false .bit1) :: restEnc := by
        simp [encBits, wordToBits, bitsOfFin, boolToTM2Sym, restEnc]
      have hrestEnc_ne : ∀ x ∈ restEnc, ∃ t : TM0Sym, x = .tm0 t ∧ t ≠ default := by
        intro x hx
        rcases List.mem_map.1 hx with ⟨b, -, rfl⟩
        exact ⟨mkTM0Sym false (boolToTM2Sym b), rfl, mkTM0Sym_ne_default _ _⟩
      let tailBlanks : List (PrepTape k) :=
        List.replicate (ws.length + 1) (.tm0 default) ++ [.tm0 default]
      have ha3 : M.StepRel
          ⟨.cleanConsumed, restEnc ++ List.replicate m' (.tm0 default),
            .tm0 (mkTM0Sym false .bit1), tailBlanks⟩
          ⟨.goLeftFinal, (restEnc ++ List.replicate m' (PrepTape.tm0 default)).tail,
            (restEnc ++ List.replicate m' (PrepTape.tm0 default)).headD (PrepTape.tm0 default),
            .tm0 (mkTM0Sym false .bit1) :: tailBlanks⟩ := by
        unfold ChomTM.StepRel ChomTM.step M prepAndRunTM0
        dsimp only
        cases restEnc ++ List.replicate m' (PrepTape.tm0 default) <;>
          simp only [mkTM0Sym_ne_default, ↓reduceIte, List.tail_nil, List.headD_nil,
            List.tail_cons, List.headD_cons]
      have ha4 : M.Reaches
          ⟨.goLeftFinal, (restEnc ++ List.replicate m' (PrepTape.tm0 default)).tail,
            (restEnc ++ List.replicate m' (PrepTape.tm0 default)).headD (PrepTape.tm0 default),
            .tm0 (mkTM0Sym false .bit1) :: tailBlanks⟩
          ⟨.goLeftFinal, List.replicate (m' - 1) (.tm0 default), .tm0 default,
            (encBits (a₀ :: ws)).reverse ++ tailBlanks⟩ := by
        cases hrc : restEnc with
        | nil =>
            cases m' with
            | zero =>
                rw [henc_cons, hrc]
                exact Relation.ReflTransGen.refl
            | succ m' =>
                rw [henc_cons, hrc]
                simp only [List.nil_append, List.replicate_succ, List.tail_cons, List.headD_cons,
                  Nat.add_sub_cancel, List.reverse_cons, List.reverse_nil, List.nil_append,
                  List.singleton_append]
                exact Relation.ReflTransGen.refl
        | cons r₀ rs =>
            have hr0 := hrestEnc_ne r₀ (by rw [hrc]; exact List.mem_cons_self)
            have hrs : ∀ x ∈ rs, ∃ t : TM0Sym, x = .tm0 t ∧ t ≠ default := fun x hx =>
              hrestEnc_ne x (by rw [hrc]; exact List.mem_cons_of_mem _ hx)
            have hw4 := prep_walk_goLeftFinal M₀ S hS rs (.tm0 (mkTM0Sym false .bit1) :: tailBlanks)
              m' r₀ hrs hr0
            rw [henc_cons, hrc]
            have hrev : rs.reverse ++ r₀ :: .tm0 (mkTM0Sym false .bit1) :: tailBlanks =
                (.tm0 (mkTM0Sym false .bit1) :: r₀ :: rs).reverse ++ tailBlanks := by
              simp [List.reverse_cons, List.append_assoc]
            rw [hrev] at hw4
            exact hw4
      have ha5 : M.StepRel
          ⟨.goLeftFinal, List.replicate (m' - 1) (.tm0 default), .tm0 default,
            (encBits (a₀ :: ws)).reverse ++ tailBlanks⟩
          ⟨.writeCons, List.replicate (m' - 1 - 1) (.tm0 default), .tm0 default,
            .tm0 (mkTM0Sym false .bit1) :: ((encBits (a₀ :: ws)).reverse ++ tailBlanks)⟩ := by
        unfold ChomTM.StepRel ChomTM.step M prepAndRunTM0
        dsimp only
        generalize m' - 1 = k'
        cases k' <;> simp only [↓reduceIte, List.replicate_zero, List.replicate_succ,
          Nat.zero_sub, Nat.add_sub_cancel]
      have ha6 : M.StepRel
          ⟨.writeCons, List.replicate (m' - 1 - 1) (.tm0 default), .tm0 default,
            .tm0 (mkTM0Sym false .bit1) :: ((encBits (a₀ :: ws)).reverse ++ tailBlanks)⟩
          ⟨.runTM0 ⟨default, hS.1⟩, List.replicate (m' - 1 - 1) (.tm0 default),
            .tm0 (mkTM0Sym true .cons),
            .tm0 (mkTM0Sym false .bit1) :: ((encBits (a₀ :: ws)).reverse ++ tailBlanks)⟩ := by
        unfold ChomTM.StepRel ChomTM.step M prepAndRunTM0
        simp
      have ha2' : M.Reaches
          ⟨.cleanConsumed,
            List.replicate ws.length .consumed ++
              (encBits (a₀ :: ws) ++ List.replicate m' (.tm0 default)),
            .consumed, [.tm0 default]⟩
          ⟨.cleanConsumed, restEnc ++ List.replicate m' (.tm0 default),
            .tm0 (mkTM0Sym false .bit1), tailBlanks⟩ := by
        simpa [henc_cons, tailBlanks] using ha2
      refine ⟨⟨.runTM0 ⟨default, hS.1⟩, List.replicate (m' - 1 - 1) (.tm0 default),
        .tm0 (mkTM0Sym true .cons),
        .tm0 (mkTM0Sym false .bit1) :: ((encBits (a₀ :: ws)).reverse ++ tailBlanks)⟩,
        Relation.ReflTransGen.trans hrun
          (Relation.ReflTransGen.head ha1
            (Relation.ReflTransGen.trans ha2'
              (Relation.ReflTransGen.head ha3
                (Relation.ReflTransGen.trans ha4
                  (Relation.ReflTransGen.head ha5 (Relation.ReflTransGen.single ha6)))))),
        rfl, ?_⟩
      rw [trInit_trList_encodeFinWord]
      simp only [cfgToTM0Tape, projTM0, Turing.Tape.mk₁, Turing.Tape.mk₂, Turing.Tape.mk',
        Turing.ListBlank.head_mk, Turing.ListBlank.tail_mk, List.headI_cons, List.tail_cons,
        List.map_replicate, List.map_cons, List.map_nil, List.map_append, List.map_reverse,
        encBits, List.map_map, Function.comp_def, tailBlanks]
      have hL0 : Turing.ListBlank.mk (List.replicate (m' - 1 - 1) (default : TM0Sym)) =
          Turing.ListBlank.mk [] := by
        simpa using listBlank_mk_append_replicate_default ([] : List TM0Sym) (m' - 1 - 1)
      have hR0 : Turing.ListBlank.mk (mkTM0Sym false .bit1 ::
          (((wordToBits (a₀ :: ws)).map fun b => mkTM0Sym false (boolToTM2Sym b)).reverse ++
            (List.replicate (ws.length + 1) (default : TM0Sym) ++ [(default : TM0Sym)]))) =
          Turing.ListBlank.mk (mkTM0Sym false .bit1 ::
            ((wordToBits (a₀ :: ws)).reverse.map fun b => mkTM0Sym false (boolToTM2Sym b))) := by
        have hrep : List.replicate (ws.length + 1) (default : TM0Sym) ++ [(default : TM0Sym)] =
            List.replicate (ws.length + 2) (default : TM0Sym) := by
          simp [List.replicate_succ']
        rw [hrep, ← List.map_reverse]
        have hcons_app : ∀ (x : TM0Sym) (l r : List TM0Sym), x :: (l ++ r) = (x :: l) ++ r :=
          fun _ _ _ => rfl
        rw [hcons_app]
        exact listBlank_mk_append_replicate_default _ _
      rw [hL0, hR0]
      congr 1
      simp [List.map_reverse]

/-- Exact acceptance equivalence for `prepAndRunTM0`: `prepAndRunTM0 k M₀ S hS` accepts `w` iff
`TM0.eval M₀ (TM2to1.trInit K'.main (PartrecToTM2.trList [encodeFinWord w]))` terminates. -/
theorem prepAndRunTM0_accepts_iff {k : ℕ} {Λ : Type*} [Inhabited Λ] [DecidableEq Λ]
    (M₀ : Turing.TM0.Machine TM0Sym Λ) (S : Finset Λ)
    (hS : Turing.TM0.Supports M₀ (S : Set Λ)) (w : List (Fin k)) :
    (prepAndRunTM0 k M₀ S hS).Accepts w ↔
    (Turing.TM0.eval M₀
      (Turing.TM2to1.trInit (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
        (Turing.PartrecToTM2.trList [encodeFinWord w]))).Dom := by
  let M := prepAndRunTM0 k M₀ S hS
  rcases prepAndRunTM0_reaches_tm0_init M₀ S hS w with ⟨c, hreach, hst, htape⟩
  -- Determinism of `M`
  have hdet : ∀ a b₁ b₂, M.StepRel a b₁ → M.StepRel a b₂ → b₁ = b₂ := by
    intro a b₁ b₂ h1 h2
    unfold ChomTM.StepRel at h1 h2
    rw [h1] at h2; exact Option.some.inj h2
  -- No step leaves `.accept`, and `hreach` never passes through `.accept` because `c.state = .runTM0 _`!
  have hno_acc : ∀ a b, a.state = .accept → ¬ M.StepRel a b := by
    intro a b ha hst'
    unfold ChomTM.StepRel ChomTM.step M prepAndRunTM0 at hst'
    rw [ha] at hst'; simp at hst'
  have hreach_total : ∀ x y z, M.Reaches x y → M.Reaches x z → M.Reaches y z ∨ M.Reaches z y := by
    intro x y z hxy
    induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl => intro hxz; left; exact hxz
    | head hst1 _ ih =>
        intro hxz
        cases Relation.ReflTransGen.cases_head hxz with
        | inl heq => subst heq; right; exact Relation.ReflTransGen.head hst1 ‹_›
        | inr hxz' =>
            rcases hxz' with ⟨w', hst2, hrest⟩
            have hw' := hdet _ _ _ hst1 hst2
            subst hw'
            exact ih hrest
  have hacc_from_c : M.Accepts w ↔ ∃ c_acc, M.Reaches c c_acc ∧ c_acc.state = .accept := by
    constructor
    · rintro ⟨c_acc, hrc, hacc⟩
      rcases hreach_total _ c c_acc hreach hrc with hcc | hacc_c
      · exact ⟨c_acc, hcc, hacc⟩
      · cases Relation.ReflTransGen.cases_head hacc_c with
        | inl heq => rw [← heq] at hst; rw [hst] at hacc; cases hacc
        | inr hbad =>
            rcases hbad with ⟨next, hst', -⟩
            exact False.elim (hno_acc c_acc next hacc hst')
    · rintro ⟨c_acc, hcc, hacc⟩
      exact ⟨c_acc, Relation.ReflTransGen.trans hreach hcc, hacc⟩
  rw [hacc_from_c, prepAndRunTM0_sim_iff M₀ S hS c ⟨default, hS.1⟩ hst, htape]
  simp [Turing.TM0.eval, Turing.TM0.init]

/-- Transporting a `ChomTM` across an equivalence of input alphabets `e : α ≃ β`. -/
def ChomTM.reindexAlpha {Q Γ α β : Type*} (M : ChomTM Q Γ β) (e : α ≃ β) : ChomTM Q Γ α where
  blank := M.blank
  embed a := M.embed (e a)
  start := M.start
  accept := M.accept
  delta := M.delta

/-- `ChomTM.reindexAlpha` preserves acceptance along `w.map e`. -/
theorem ChomTM.reindexAlpha_accepts {Q Γ α β : Type*} (M : ChomTM Q Γ β) (e : α ≃ β)
    (w : List α) :
    (M.reindexAlpha e).Accepts w ↔ M.Accepts (w.map e) := by
  have hinit : (M.reindexAlpha e).init w = M.init (w.map e) := by
    cases w with
    | nil => rfl
    | cons a ws => simp [ChomTM.init, ChomTM.reindexAlpha]
  have hstep : (M.reindexAlpha e).StepRel = M.StepRel := rfl
  simp only [ChomTM.Accepts, ChomTM.Reaches, hinit, hstep]
  rfl

/-- **`REPred → ChomTM` (`chom59_re_to_tm`):** every recursively enumerable language over a finite
`Primcodable` alphabet is recognized by a concrete single-tape deterministic Turing machine. -/
theorem chom59_re_to_tm {α : Type} [Fintype α] [DecidableEq α] [Primcodable α]
    {L : Language α} (hre : REPred (fun w : List α => w ∈ L)) :
    IsTMRecognizable L := by
  classical
  let k := Fintype.card α
  let e : α ≃ Fin k := Fintype.equivFin α
  let Lfin : Language (Fin k) := { u | u.map e.symm ∈ L }
  have he_symm_prim : Primrec (fun i : Fin k => e.symm i) := by
    let tbl : List α := (List.finRange k).map e.symm
    by_cases hk : k = 0
    · rw [Primrec]
      exact Nat.Primrec.zero.of_eq fun n => by
        cases hn : Encodable.decode (α := Fin k) n with
        | none => rfl
        | some i => exact absurd (lt_of_lt_of_eq i.isLt hk) (Nat.not_lt_zero _)
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      let dflt : α := e.symm ⟨0, hkpos⟩
      refine ((Primrec.list_getD dflt).comp (Primrec.const tbl)
        ((Primrec.encode.comp Primrec.id).of_eq fun _ => rfl)).of_eq fun i => ?_
      have hidx : Encodable.encode i = i.val := rfl
      simp [tbl, List.getD_eq_getElem?_getD, hidx]
  have hmap_symm_prim : Primrec (fun u : List (Fin k) => u.map e.symm) :=
    Primrec.list_map Primrec.id (he_symm_prim.comp Primrec.snd)
  have hre_fin : REPred (fun u : List (Fin k) => u ∈ Lfin) := by
    unfold REPred at hre ⊢
    exact (hre.comp hmap_symm_prim.to_comp).of_eq fun u => rfl
  let findWord : ℕ →. List (Fin k) := fun n =>
    (Nat.rfindOpt fun m : ℕ =>
      match Encodable.decode (α := List (Fin k)) m with
      | some u => if encodeFinWord u = n then some u else none
      | none => none)
  have hfind_part : Partrec findWord := by
    have hdec : Primrec (fun p : ℕ × ℕ => Encodable.decode (α := List (Fin k)) p.2) :=
      Primrec.decode.comp Primrec.snd
    have hchk : Primrec₂ (fun (p : ℕ × ℕ) (u : List (Fin k)) =>
        if encodeFinWord u = p.1 then some u else none) :=
      Primrec.ite (Primrec.eq.comp ((encodeFinWord_primrec k).comp Primrec.snd)
          (Primrec.fst.comp Primrec.fst))
        (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
    have hopt : Primrec (fun p : ℕ × ℕ =>
        (Encodable.decode (α := List (Fin k)) p.2).bind
          (fun u => if encodeFinWord u = p.1 then some u else none)) :=
      Primrec.option_bind hdec hchk
    exact (Partrec.rfindOpt hopt.to_comp.to₂).of_eq fun n => by
      congr 1; funext m
      cases Encodable.decode (α := List (Fin k)) m <;> rfl
  let gNat : ℕ →. ℕ := fun n =>
    (findWord n).bind fun u =>
      (Part.assert (u ∈ Lfin) fun _ => Part.some ()).map (fun _ => 0)
  have hg_part : Partrec gNat :=
    hfind_part.bind ((hre_fin.map (Computable.const (0 : ℕ)).to₂).comp Computable.snd)
  have hg_dom : ∀ u : List (Fin k), (gNat (encodeFinWord u)).Dom ↔ u ∈ Lfin := by
    intro u
    have hfind_dom : (findWord (encodeFinWord u)).Dom := by
      unfold findWord
      rw [Nat.rfindOpt_dom]
      exact ⟨Encodable.encode u, u, by simp [Encodable.encodek]⟩
    have hfind_eq : findWord (encodeFinWord u) = Part.some u := by
      refine Part.eq_some_iff.2 ?_
      rcases Part.dom_iff_mem.1 hfind_dom with ⟨u', hu'⟩
      have hspec := Nat.rfindOpt_spec hu'
      rcases hspec with ⟨m, hm⟩
      cases hdm : Encodable.decode (α := List (Fin k)) m with
      | none => simp [hdm] at hm
      | some w' =>
          simp only [hdm] at hm
          split_ifs at hm with heq
          · have hwu : w' = u' := Option.some.inj hm
            subst hwu
            have huu' : w' = u := encodeFinWord_injective heq
            subst huu'
            exact hu'
          · simp at hm
    simp [gNat, hfind_eq, Part.dom_iff_mem]
  have hg_vec : @Nat.Partrec' 1 (fun v => gNat v.head) := Nat.Partrec'.part_iff₁.2 hg_part
  rcases Turing.ToPartrec.Code.exists_code hg_vec with ⟨code, hcode⟩
  -- Pin `Inhabited Turing.PartrecToTM2.Λ'` to the entry label `trNormal code Cont'.halt`!
  let instInh2 : Inhabited Turing.PartrecToTM2.Λ' :=
    ⟨Turing.PartrecToTM2.trNormal code Turing.PartrecToTM2.Cont'.halt⟩
  let M2 := Turing.PartrecToTM2.tr
  let S2 := Turing.PartrecToTM2.codeSupp code Turing.PartrecToTM2.Cont'.halt
  let hS2 : @Turing.TM2.Supports _ _ _ _ instInh2 M2 S2 :=
    Turing.PartrecToTM2.tr_supports code Turing.PartrecToTM2.Cont'.halt
  let M1 := Turing.TM2to1.tr M2
  let S1 := Turing.TM2to1.trSupp M2 S2
  let instInh1 : Inhabited (Turing.TM2to1.Λ' Turing.PartrecToTM2.K'
      (fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.Λ' (Option Turing.PartrecToTM2.Γ')) :=
    ⟨Turing.TM2to1.Λ'.normal instInh2.default⟩
  let hS1 : @Turing.TM1.Supports _ _ _ instInh1 M1 S1 :=
    @Turing.TM2to1.tr_supports _ _ _ _ _ M2 instInh2 _ hS2
  let M0 := Turing.TM1to0.tr M1
  let S0 := Turing.TM1to0.trStmts M1 S1
  let instInh0 : Inhabited (Turing.TM1to0.Λ' M1) :=
    ⟨(some (M1 instInh1.default), default)⟩
  let hS0 : @Turing.TM0.Supports _ _ instInh0 M0 (S0 : Set _) :=
    @Turing.TM1to0.tr_supports _ _ instInh1 _ _ M1 _ _ hS1
  let Mfin := @prepAndRunTM0 k _ instInh0 _ M0 S0 hS0
  let Mα := Mfin.reindexAlpha e
  refine ⟨PrepState k S0, PrepTape k, inferInstance, inferInstance, inferInstance, inferInstance,
    Mα, ?_⟩
  ext w
  change Mα.Accepts w ↔ w ∈ L
  rw [ChomTM.reindexAlpha_accepts, @prepAndRunTM0_accepts_iff k _ instInh0 _ M0 S0 hS0]
  dsimp only [M0, M1]
  rw [@Turing.TM1to0.tr_eval _ _ instInh1 _ _ M1 _,
    @Turing.TM2to1.tr_eval_dom _ _ _ _ _ M2 instInh2 _]
  have hinit_eq : @Turing.TM2.init Turing.PartrecToTM2.K' (fun _ => Turing.PartrecToTM2.Γ')
      Turing.PartrecToTM2.Λ' (Option Turing.PartrecToTM2.Γ') instInh2 _ _
      Turing.PartrecToTM2.K'.main (Turing.PartrecToTM2.trList [encodeFinWord (w.map e)]) =
      Turing.PartrecToTM2.init code [encodeFinWord (w.map e)] := by
    unfold Turing.TM2.init Turing.PartrecToTM2.init
    congr 1
    funext idx
    cases idx <;> rfl
  have htm2_eq : (@Turing.TM2.eval _ _ _ _ instInh2 _ _ M2 Turing.PartrecToTM2.K'.main
      (Turing.PartrecToTM2.trList [encodeFinWord (w.map e)])).Dom ↔
      (code.eval [encodeFinWord (w.map e)]).Dom := by
    unfold Turing.TM2.eval
    dsimp only [Part.map]
    rw [hinit_eq]
    have hev := Turing.PartrecToTM2.tr_eval code [encodeFinWord (w.map e)]
    rw [hev]
    rfl
  rw [htm2_eq]
  have hcv := hcode ⟨[encodeFinWord (w.map e)], rfl⟩
  change code.eval [encodeFinWord (w.map e)] = pure <$> gNat (encodeFinWord (w.map e)) at hcv
  rw [hcv]
  change (gNat (encodeFinWord (w.map e))).Dom ↔ _
  rw [hg_dom (w.map e)]
  show (w.map e).map e.symm ∈ L ↔ w ∈ L
  simp

/-! ## Section 5: Unified Three-Way Characterization (`Type0 ↔ TM ↔ REPred`) -/

/-- **Chomsky (1959) Type-0 ↔ Turing Machine equivalence:** over any finite `Primcodable`
alphabet `α`, a language is generated by a Type-0 unrestricted phrase-structure grammar iff it is
recognized by a single-tape deterministic Turing machine. -/
theorem chom59_type0_iff_tm {α : Type} [Fintype α] [DecidableEq α] [Primcodable α]
    (L : Language α) : IsType0Lang L ↔ IsTMRecognizable L :=
  ⟨fun h => chom59_re_to_tm (chom59_type0_is_re h), chom59_tm_to_type0⟩

/-- **Chomsky (1959) Type-0 ↔ `REPred` equivalence:** over any finite `Primcodable` alphabet `α`,
a language is Type-0 iff its membership predicate is recursively enumerable (`REPred`). -/
theorem chom59_type0_iff_re {α : Type} [Fintype α] [DecidableEq α] [Primcodable α]
    (L : Language α) : IsType0Lang L ↔ REPred (fun w : List α => w ∈ L) :=
  ⟨chom59_type0_is_re, fun h => chom59_tm_to_type0 (chom59_re_to_tm h)⟩

/-- **Turing Machine ↔ `REPred` equivalence:** over any finite `Primcodable` alphabet `α`,
a language is recognized by a `ChomTM` iff its membership predicate is `REPred`. -/
theorem chom59_tm_iff_re {α : Type} [Fintype α] [DecidableEq α] [Primcodable α]
    (L : Language α) : IsTMRecognizable L ↔ REPred (fun w : List α => w ∈ L) :=
  ⟨fun h => chom59_type0_is_re (chom59_tm_to_type0 h), chom59_re_to_tm⟩

end PNP.Chom59Type0TuringEquivCore
