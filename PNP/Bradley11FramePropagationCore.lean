/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Bradley11RelativeInductiveCore

/-!
# Proof-Obligation Blocking, Inductive Generalization & Clause Propagation (Bradley 2011 IC3/PDR)

This module formalizes the core operational primitives of Aaron R. Bradley's IC3 algorithm
(*SAT-Based Model Checking without Unrolling*, VMCAI 2011, LNCS 6538, pp. 70–87,
`doi:10.1007/978-3-642-18275-4_7`; see also Een–Mishchenko–Brayton FMCAD 2011 PDR and Bradley
SAT 2012 *Understanding IC3*) and proves that every primitive preserves all five Bradley
frame-trace invariants:

1. **Total Frame Cardinality Measure (`totalFrameCard`):**
   - Sums `predCard states F` across all frames in the trace, providing the strict well-founded
     progress measure for clause strengthening (`totalFrameCard_strengthenUpTo_lt`).
2. **Proof Obligations & Predecessor Extraction (`Oblig`, `ValidOblig`, `findRelPredecessor`):**
   - A proof obligation `(s, i, suffix)` pairs a state `s` to be blocked at frame `i` with a
     concrete witness suffix reaching a `¬P` state.
   - `findRelPredecessor` searches `F_{i-1}` for a strict predecessor `p ≠ s` of `s`: returning
     `some p` produces a predecessor obligation at level `i - 1`, while returning `none` (when
     `I s = false`) certifies `RelInd ts F_{i-1} (blockPoint s)` (`findRelPredecessor_none_relInd`).
   - Executable `checkRelInd` and `findCTI` are proved exact on any `CompleteEnum states`.
3. **Frame Strengthening & Inductive Generalization (`strengthenUpTo`, `generalizeBitClause`):**
   - `strengthenUpTo frames j c` intersects frames `F_0, …, F_j` with `c`.
   - **Five-Invariant Preservation (`frameTrace_strengthenUpTo`,
     `frameTrace_strengthenUpTo_fiveInvariants`):** Whenever `RelInd ts F_j c` holds, strengthening
     `F_0, …, F_{j+1}` with `c` preserves `F_0 = I`, monotonicity, safety, step
     over-approximation, and `ReachInAtMost` containment while strictly shrinking `totalFrameCard`
     whenever `c` excludes a state in `F_{j+1}`.
   - **Greedy Literal-Dropping Inductive Generalization (`generalizeBitClause`):** Drops literals
     from a bitvector blocking clause while preserving `RelInd ts F`, proving both subclause
     strengthening (`generalizeBitClause_subclause`) and relative inductiveness
     (`generalizeBitClause_relInd`).
4. **Frontier Extension, Clause Propagation & Fixpoint Detection (`openFrame`,
   `propagateClauses`, `findFixpointFrame`):**
   - `openFrame` appends `F_{k+1} = P` once `Post T F_k ⊆ P` (`frameTrace_openFrame`).
   - `propagateClauses` sweeps `i = 0, …, k - 1`, pushing every relatively inductive blocking
     clause from `F_i` into `F_{i+1}` while preserving all five Bradley invariants and never
     increasing `totalFrameCard` (`propagateClauses_preserves`).
   - `findFixpointFrame` detects adjacent containment `F_{i+1} ⊆ F_i` and is guaranteed to
     succeed whenever `frames.length > states.length + 1` (`findFixpointFrame_some_of_pigeonhole`).
-/

namespace PNP.Bradley11FramePropagationCore

open PNP.Bradley11RelativeInductiveCore

/-! ## Section 1: Total Frame Cardinality Progress Measure -/

/-- Sum of `predCard states F` over all frames `F` in `frames`. -/
def totalFrameCard {S : Type} (states : List S) : List (StatePred S) → ℕ
  | [] => 0
  | F :: rest => predCard states F + totalFrameCard states rest

/-- Upper bound: `totalFrameCard states frames ≤ frames.length * states.length`. -/
theorem totalFrameCard_le {S : Type} (states : List S) :
    ∀ frames : List (StatePred S), totalFrameCard states frames ≤ frames.length * states.length
  | [] => Nat.zero_le _
  | F :: rest => by
    have hF := predCard_le_length states F
    have hrest := totalFrameCard_le states rest
    simp only [totalFrameCard, List.length_cons, Nat.succ_mul]
    omega

/-- Pointwise monotonicity of `totalFrameCard` across equal-length frame traces. -/
theorem totalFrameCard_mono {S : Type} (states : List S) :
    ∀ {fs₁ fs₂ : List (StatePred S)} (hlen : fs₁.length = fs₂.length),
      (∀ (i : ℕ) (hi : i < fs₁.length),
        predSub (fs₁[i]'hi) (fs₂[i]'(hlen ▸ hi))) →
      totalFrameCard states fs₁ ≤ totalFrameCard states fs₂
  | [], [], _, _ => Nat.le_refl 0
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | F₁ :: r₁, F₂ :: r₂, hlen, hsub => by
    have hlen' : r₁.length = r₂.length := by simpa using hlen
    have h0 : predSub F₁ F₂ := hsub 0 (Nat.zero_lt_succ _)
    have hr : ∀ (i : ℕ) (hi : i < r₁.length), predSub (r₁[i]'hi) (r₂[i]'(hlen' ▸ hi)) :=
      fun i hi => hsub (i + 1) (Nat.succ_lt_succ hi)
    have hhead := predCard_mono states h0
    have htail := totalFrameCard_mono states hlen' hr
    simp only [totalFrameCard]
    omega

/-- Strict decrease of `totalFrameCard` when `fs₁ ⊆ fs₂` pointwise and some frame `j` strictly
loses a state `s ∈ states`. -/
theorem totalFrameCard_lt_of_witness {S : Type} (states : List S) :
    ∀ {fs₁ fs₂ : List (StatePred S)} (hlen : fs₁.length = fs₂.length),
      (∀ (i : ℕ) (hi : i < fs₁.length),
        predSub (fs₁[i]'hi) (fs₂[i]'(hlen ▸ hi))) →
      ∀ (j : ℕ) (hj : j < fs₁.length) (s : S),
        s ∈ states → (fs₁[j]'hj) s = false → (fs₂[j]'(hlen ▸ hj)) s = true →
        totalFrameCard states fs₁ < totalFrameCard states fs₂
  | [], [], _, _, _, hj, _, _, _, _ => by simp at hj
  | _ :: _, [], hlen, _, _, _, _, _, _, _ => by simp at hlen
  | [], _ :: _, hlen, _, _, _, _, _, _, _ => by simp at hlen
  | F₁ :: r₁, F₂ :: r₂, hlen, hsub, 0, _, s, hs, h1, h2 => by
    have hlen' : r₁.length = r₂.length := by simpa using hlen
    have h0 : predSub F₁ F₂ := hsub 0 (Nat.zero_lt_succ _)
    have hr : ∀ (i : ℕ) (hi : i < r₁.length), predSub (r₁[i]'hi) (r₂[i]'(hlen' ▸ hi)) :=
      fun i hi => hsub (i + 1) (Nat.succ_lt_succ hi)
    have hhead := predCard_lt_of_sub_and_witness states h0 hs h1 h2
    have htail := totalFrameCard_mono states hlen' hr
    simp only [totalFrameCard]
    omega
  | F₁ :: r₁, F₂ :: r₂, hlen, hsub, j + 1, hj, s, hs, h1, h2 => by
    have hlen' : r₁.length = r₂.length := by simpa using hlen
    have h0 : predSub F₁ F₂ := hsub 0 (Nat.zero_lt_succ _)
    have hr : ∀ (i : ℕ) (hi : i < r₁.length), predSub (r₁[i]'hi) (r₂[i]'(hlen' ▸ hi)) :=
      fun i hi => hsub (i + 1) (Nat.succ_lt_succ hi)
    have hhead := predCard_mono states h0
    have htail := totalFrameCard_lt_of_witness states hlen' hr j (Nat.lt_of_succ_lt_succ hj) s hs h1 h2
    simp only [totalFrameCard]
    omega

/-! ## Section 2: Proof Obligations & Predecessor Extraction -/

/-- An IC3 proof obligation `(state, level, suffix)`: `state` must be blocked at frame `level`,
and `state :: suffix` is a concrete transition path leading to a state violating `P`. -/
structure Oblig (S : Type) where
  -- State (or singleton cube) to block.
  state : S
  -- Target frame index `i` at which `state` must be excluded.
  level : ℕ
  -- Witness suffix path from `state` to a `¬P` state.
  suffix : List S

/-- Soundness invariant on a proof obligation `ob` relative to `ts` and `frames`. -/
structure ValidOblig {S : Type} (ts : FinTS S) (frames : List (StatePred S))
    (ob : Oblig S) : Prop where
  -- Frame level is in bounds.
  level_lt : ob.level < frames.length
  -- `ob.state :: ob.suffix` is a valid transition path of `ts`.
  path_valid : ValidPath ts (ob.state :: ob.suffix)
  -- The last state of `ob.state :: ob.suffix` violates `ts.prop`.
  bad_last : ts.prop ((ob.state :: ob.suffix).getLast (List.cons_ne_nil _ _)) = false

/-- If a valid proof obligation's state is initial, `ob.state :: ob.suffix` is a concrete
counterexample trace. -/
theorem validOblig_counterexample_of_init {S : Type} {ts : FinTS S}
    {frames : List (StatePred S)} {ob : Oblig S}
    (hv : ValidOblig ts frames ob) (hinit : ts.init ob.state = true) :
    ValidCounterexample ts (ob.state :: ob.suffix) where
  nonempty := List.cons_ne_nil _ _
  init_head := hinit
  valid_path := hv.path_valid
  bad_last := hv.bad_last

/-- Prepending a predecessor `p` with `ts.trans p ob.state = true` yields a valid proof obligation
at level `ob.level - 1`. -/
theorem validOblig_predecessor {S : Type} {ts : FinTS S}
    {frames : List (StatePred S)} {ob : Oblig S}
    (hv : ValidOblig ts frames ob) {p : S} (ht : ts.trans p ob.state = true) :
    ValidOblig ts frames ⟨p, ob.level - 1, ob.state :: ob.suffix⟩ where
  level_lt := Nat.lt_of_le_of_lt (Nat.sub_le ob.level 1) hv.level_lt
  path_valid := ⟨ht, hv.path_valid⟩
  bad_last := by
    simpa [List.getLast_cons (List.cons_ne_nil ob.state ob.suffix)] using hv.bad_last

/-- A one-step CTI `(s, s')` at frame `k` (`T s s' ∧ ¬P s'`) constructs a valid proof obligation
`⟨s, k, [s']⟩`. -/
theorem validOblig_of_cti {S : Type} {ts : FinTS S} {frames : List (StatePred S)}
    {k : ℕ} (hk : k < frames.length) {s s' : S}
    (ht : ts.trans s s' = true) (hbad : ts.prop s' = false) :
    ValidOblig ts frames ⟨s, k, [s']⟩ where
  level_lt := hk
  path_valid := ⟨ht, trivial⟩
  bad_last := hbad

/-- `ValidOblig` depends on `frames` only through its length. -/
theorem validOblig_of_length_eq {S : Type} {ts : FinTS S}
    {fs₁ fs₂ : List (StatePred S)} {ob : Oblig S}
    (hv : ValidOblig ts fs₁ ob) (hlen : fs₂.length = fs₁.length) :
    ValidOblig ts fs₂ ob where
  level_lt := by rw [hlen]; exact hv.level_lt
  path_valid := hv.path_valid
  bad_last := hv.bad_last

/-- Boolean predicate identifying strict relative predecessors of `s` inside frame `F`:
`p ∈ F ∧ p ≠ s ∧ T p s`. -/
def relPrePred {S : Type} [DecidableEq S] (ts : FinTS S) (F : StatePred S) (s : S) :
    StatePred S :=
  fun p => F p && blockPoint s p && ts.trans p s

/-- Executable search for a strict relative predecessor `p ∈ F` (`p ≠ s`) of `s`. -/
def findRelPredecessor {S : Type} [DecidableEq S] (states : List S) (ts : FinTS S)
    (F : StatePred S) (s : S) : Option S :=
  states.find? (relPrePred ts F s)

/-- Soundness of `findRelPredecessor = some p`: `p ∈ F`, `p ≠ s`, and `T p s`. -/
theorem findRelPredecessor_some {S : Type} [DecidableEq S] {states : List S} {ts : FinTS S}
    {F : StatePred S} {s p : S} (h : findRelPredecessor states ts F s = some p) :
    F p = true ∧ p ≠ s ∧ ts.trans p s = true := by
  have hpred : relPrePred ts F s p = true := List.find?_some h
  simp only [relPrePred, Bool.and_eq_true, blockPoint_eq_true] at hpred
  exact ⟨hpred.1.1, hpred.1.2, hpred.2⟩

/-- Completeness of `findRelPredecessor = none`: when `ts.init s = false` on a complete
enumeration, absence of a relative predecessor certifies `RelInd ts F (blockPoint s)`. -/
theorem findRelPredecessor_none_relInd {S : Type} [DecidableEq S] {states : List S}
    (hcomp : CompleteEnum states) {ts : FinTS S} {F : StatePred S} {s : S}
    (hni : ts.init s = false) (hnone : findRelPredecessor states ts F s = none) :
    RelInd ts F (blockPoint s) := by
  rw [relInd_pointBlock_iff]
  refine ⟨hni, ?_⟩
  intro p hFp hpne
  have hfalse : ¬ relPrePred ts F s p = true := List.find?_eq_none.mp hnone p (hcomp p)
  cases ht : ts.trans p s with
  | false => rfl
  | true =>
    have htrue : relPrePred ts F s p = true := by
      simp [relPrePred, hFp, hpne, ht]
    exact absurd htrue hfalse

/-- Executable checker for relative inductiveness `RelInd ts F c` over state list `states`. -/
def checkRelInd {S : Type} (states : List S) (ts : FinTS S) (F c : StatePred S) : Bool :=
  states.all (fun s => !ts.init s || c s) &&
  states.all (fun s => !(F s && c s) || states.all (fun s' => !ts.trans s s' || c s'))

/-- Exact correctness of `checkRelInd` on any complete state enumeration `states`. -/
theorem checkRelInd_eq_true_iff {S : Type} {states : List S} (hcomp : CompleteEnum states)
    (ts : FinTS S) (F c : StatePred S) :
    checkRelInd states ts F c = true ↔ RelInd ts F c := by
  unfold checkRelInd
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨hinit, hstep⟩
    refine ⟨?_, ?_⟩
    · intro s hs
      rcases hinit s (hcomp s) with hni | hc
      · rw [hs] at hni; cases hni
      · exact hc
    · intro s s' hF hc ht
      rcases hstep s (hcomp s) with hfc | hall
      · rw [hF, hc] at hfc; cases hfc
      · rcases hall s' (hcomp s') with hnt | hc'
        · rw [ht] at hnt; cases hnt
        · exact hc'
  · intro hrel
    refine ⟨?_, ?_⟩
    · intro s _
      cases hi : ts.init s with
      | false => exact Or.inl rfl
      | true => exact Or.inr (hrel.init_sub s hi)
    · intro s _
      cases hF : F s <;> cases hc : c s
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · right
        intro s' _
        cases ht : ts.trans s s' with
        | false => exact Or.inl rfl
        | true => exact Or.inr (hrel.step_rel s s' hF hc ht)

/-- Executable search for a counterexample to induction `(s, s')` with `s ∈ F`, `T s s'`, and
`¬P s'`. -/
def findCTI {S : Type} (states : List S) (ts : FinTS S) (F : StatePred S) : Option (S × S) :=
  states.findSome? fun s =>
    if F s then
      match states.find? (fun s' => ts.trans s s' && !ts.prop s') with
      | some s' => some (s, s')
      | none => none
    else
      none

/-- Soundness of `findCTI = some (s, s')`: `F s = true`, `T s s' = true`, and `P s' = false`. -/
theorem findCTI_some {S : Type} {states : List S} {ts : FinTS S} {F : StatePred S} {s s' : S}
    (h : findCTI states ts F = some (s, s')) :
    F s = true ∧ ts.trans s s' = true ∧ ts.prop s' = false := by
  unfold findCTI at h
  rcases List.exists_of_findSome?_eq_some h with ⟨x, _, hx⟩
  cases hFx : F x with
  | false => simp [hFx] at hx
  | true =>
    simp only [hFx, ↓reduceIte] at hx
    cases hf : states.find? (fun y => ts.trans x y && !ts.prop y) with
    | none => simp [hf] at hx
    | some y =>
      simp only [hf, Option.some.injEq, Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, rfl⟩
      have hy := List.find?_some hf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
      exact ⟨hFx, hy.1, hy.2⟩

/-- Helper: if `l.findSome? f = none`, then `f x = none` for every `x ∈ l`. -/
private theorem findSome?_eq_none_of_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, l.findSome? f = none → ∀ x ∈ l, f x = none
  | [], _, _, hx => by cases hx
  | a :: as, h, x, hx => by
    simp only [List.findSome?_cons] at h
    cases hfa : f a with
    | some b => simp [hfa] at h
    | none =>
      simp only [hfa] at h
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hfa
      · exact findSome?_eq_none_of_mem h x hxs

/-- Completeness of `findCTI = none`: on a complete enumeration, no state in `F` transitions to
a `¬P` state (`Post T F ⊆ P`). -/
theorem findCTI_none {S : Type} {states : List S} (hcomp : CompleteEnum states)
    {ts : FinTS S} {F : StatePred S} (hnone : findCTI states ts F = none) :
    ∀ s s' : S, F s = true → ts.trans s s' = true → ts.prop s' = true := by
  intro s s' hFs ht
  have h1 := findSome?_eq_none_of_mem hnone s (hcomp s)
  simp only [hFs, ↓reduceIte] at h1
  cases hf : states.find? (fun y => ts.trans s y && !ts.prop y) with
  | some y => simp [hf] at h1
  | none =>
    have hy := List.find?_eq_none.mp hf s' (hcomp s')
    cases hp : ts.prop s' with
    | true => rfl
    | false =>
      simp [ht, hp] at hy

/-! ## Section 3: Frame Strengthening & Inductive Generalization -/

/-- Strengthens frames `F_0, …, F_j` pointwise by conjoining clause `c`, leaving frames `> j`
unchanged. -/
def strengthenUpTo {S : Type} : List (StatePred S) → ℕ → StatePred S → List (StatePred S)
  | [], _, _ => []
  | F :: rest, 0, c => predAnd F c :: rest
  | F :: rest, j + 1, c => predAnd F c :: strengthenUpTo rest j c

/-- `strengthenUpTo` preserves frame-trace length. -/
@[simp] theorem strengthenUpTo_length {S : Type} (frames : List (StatePred S)) (j : ℕ)
    (c : StatePred S) : (strengthenUpTo frames j c).length = frames.length := by
  induction frames generalizing j with
  | nil => rfl
  | cons F rest ih =>
    cases j with
    | zero => rfl
    | succ j => simp [strengthenUpTo, ih]

/-- Indexing characterization of `strengthenUpTo`: frame `m` is conjoined with `c` iff `m ≤ j`. -/
theorem strengthenUpTo_getElem {S : Type} :
    ∀ (frames : List (StatePred S)) (j m : ℕ) (hm : m < frames.length) (c : StatePred S),
      (strengthenUpTo frames j c)[m]'(by rw [strengthenUpTo_length]; exact hm) =
        if m ≤ j then predAnd (frames[m]'hm) c else frames[m]'hm
  | [], _, _, hm, _ => by simp at hm
  | F :: rest, 0, 0, _, c => by simp [strengthenUpTo]
  | F :: rest, 0, m + 1, _, c => by simp [strengthenUpTo]
  | F :: rest, j + 1, 0, _, c => by simp [strengthenUpTo]
  | F :: rest, j + 1, m + 1, hm, c => by
    have hm' : m < rest.length := Nat.lt_of_succ_lt_succ hm
    simpa [strengthenUpTo, Nat.succ_le_succ_iff] using
      strengthenUpTo_getElem rest j m hm' c

/-- Every frame after `strengthenUpTo` is a subset of the corresponding original frame. -/
theorem strengthenUpTo_sub {S : Type} (frames : List (StatePred S)) (j : ℕ) (c : StatePred S)
    (m : ℕ) (hm : m < frames.length) :
    predSub ((strengthenUpTo frames j c)[m]'(by rw [strengthenUpTo_length]; exact hm))
      (frames[m]'hm) := by
  intro s hs
  rw [strengthenUpTo_getElem frames j m hm c] at hs
  split at hs
  · simp only [predAnd, Bool.and_eq_true] at hs
    exact hs.1
  · exact hs

/-- Strengthening never increases `totalFrameCard`. -/
theorem totalFrameCard_strengthenUpTo_le {S : Type} (states : List S)
    (frames : List (StatePred S)) (j : ℕ) (c : StatePred S) :
    totalFrameCard states (strengthenUpTo frames j c) ≤ totalFrameCard states frames := by
  refine totalFrameCard_mono states (strengthenUpTo_length frames j c) ?_
  intro i hi
  have hi' : i < frames.length := by rwa [strengthenUpTo_length] at hi
  exact strengthenUpTo_sub frames j c i hi'

/-- Strict progress: if `frames[j] s = true` and `c s = false` for `s ∈ states`, then
`strengthenUpTo frames j c` strictly decreases `totalFrameCard`. -/
theorem totalFrameCard_strengthenUpTo_lt {S : Type} (states : List S)
    (frames : List (StatePred S)) {j : ℕ} (hj : j < frames.length) (c : StatePred S)
    {s : S} (hs : s ∈ states) (hFj : (frames[j]'hj) s = true) (hcs : c s = false) :
    totalFrameCard states (strengthenUpTo frames j c) < totalFrameCard states frames := by
  have hj' : j < (strengthenUpTo frames j c).length := by rw [strengthenUpTo_length]; exact hj
  refine totalFrameCard_lt_of_witness states (strengthenUpTo_length frames j c) ?_ j hj' s hs ?_ hFj
  · intro i hi
    have hi' : i < frames.length := by rwa [strengthenUpTo_length] at hi
    exact strengthenUpTo_sub frames j c i hi'
  · rw [strengthenUpTo_getElem frames j j hj c]
    simp [predAnd, hcs]

/-- **Bradley Strengthening Invariant Preservation Theorem (`frameTrace_strengthenUpTo`):**
If `FrameTrace ts frames` and `c` is inductive relative to `F_j` (`j + 1 < frames.length`), then
strengthening `F_0, …, F_{j+1}` with `c` preserves all Bradley frame-trace invariants. -/
theorem frameTrace_strengthenUpTo {S : Type} {ts : FinTS S} {frames : List (StatePred S)}
    (htr : FrameTrace ts frames) {j : ℕ} (hj : j + 1 < frames.length) {c : StatePred S}
    (hrel : RelInd ts (frames[j]'(Nat.lt_of_succ_lt hj)) c) :
    FrameTrace ts (strengthenUpTo frames (j + 1) c) where
  nonempty := by rw [strengthenUpTo_length]; exact htr.nonempty
  init_eq s := by
    rw [strengthenUpTo_getElem frames (j + 1) 0 htr.nonempty c]
    simp only [Nat.zero_le, ↓reduceIte, predAnd, htr.init_eq s]
    cases hi : ts.init s with
    | false => rfl
    | true => simp [hrel.init_sub s hi]
  monotone m hm s hs := by
    have hm' : m + 1 < frames.length := by rwa [strengthenUpTo_length] at hm
    have hm0 : m < frames.length := Nat.lt_of_succ_lt hm'
    rw [strengthenUpTo_getElem frames (j + 1) m hm0 c] at hs
    rw [strengthenUpTo_getElem frames (j + 1) (m + 1) hm' c]
    by_cases hle : m + 1 ≤ j + 1
    · have hle0 : m ≤ j + 1 := Nat.le_of_succ_le hle
      simp only [hle0, hle, ↓reduceIte, predAnd, Bool.and_eq_true] at hs ⊢
      exact ⟨htr.monotone m hm' s hs.1, hs.2⟩
    · simp only [hle, ↓reduceIte]
      by_cases hle0 : m ≤ j + 1
      · simp only [hle0, ↓reduceIte, predAnd, Bool.and_eq_true] at hs
        exact htr.monotone m hm' s hs.1
      · simp only [hle0, ↓reduceIte] at hs
        exact htr.monotone m hm' s hs
  safe m hm s hs := by
    have hm' : m < frames.length := by rwa [strengthenUpTo_length] at hm
    exact htr.safe m hm' s (strengthenUpTo_sub frames (j + 1) c m hm' s hs)
  step_overapprox m hm s s' hs ht := by
    have hm' : m + 1 < frames.length := by rwa [strengthenUpTo_length] at hm
    have hm0 : m < frames.length := Nat.lt_of_succ_lt hm'
    rw [strengthenUpTo_getElem frames (j + 1) m hm0 c] at hs
    rw [strengthenUpTo_getElem frames (j + 1) (m + 1) hm' c]
    by_cases hle : m + 1 ≤ j + 1
    · have hmj : m ≤ j := Nat.le_of_succ_le_succ hle
      have hle0 : m ≤ j + 1 := Nat.le_trans hmj (Nat.le_succ j)
      simp only [hle0, hle, ↓reduceIte, predAnd, Bool.and_eq_true] at hs ⊢
      have hFj : (frames[j]'(Nat.lt_of_succ_lt hj)) s = true :=
        frameTrace_mono_le htr hmj (Nat.lt_of_succ_lt hj) s hs.1
      exact ⟨htr.step_overapprox m hm' s s' hs.1 ht, hrel.step_rel s s' hFj hs.2 ht⟩
    · simp only [hle, ↓reduceIte]
      have hsF : (frames[m]'hm0) s = true := by
        split at hs
        · simp only [predAnd, Bool.and_eq_true] at hs; exact hs.1
        · exact hs
      exact htr.step_overapprox m hm' s s' hsF ht

/-- Explicit five-invariant form of `frameTrace_strengthenUpTo`. -/
theorem frameTrace_strengthenUpTo_fiveInvariants {S : Type} {ts : FinTS S}
    {frames : List (StatePred S)} (h5 : FiveFrameInvariants ts frames)
    {j : ℕ} (hj : j + 1 < frames.length) {c : StatePred S}
    (hrel : RelInd ts (frames[j]'(Nat.lt_of_succ_lt hj)) c) :
    FiveFrameInvariants ts (strengthenUpTo frames (j + 1) c) :=
  (frameTrace_iff_fiveInvariants ts _).mp
    (frameTrace_strengthenUpTo ((frameTrace_iff_fiveInvariants ts frames).mpr h5) hj hrel)

/-- Point-blocking strengthening at frame `j`: intersects `F_0, …, F_j` with `blockPoint s`. -/
def blockStateAt {S : Type} [DecidableEq S] (frames : List (StatePred S)) (j : ℕ) (s : S) :
    List (StatePred S) :=
  strengthenUpTo frames j (blockPoint s)

/-- `blockStateAt` preserves all five Bradley invariants when `blockPoint s` is inductive
relative to `F_j`. -/
theorem frameTrace_blockStateAt {S : Type} [DecidableEq S] {ts : FinTS S}
    {frames : List (StatePred S)} (htr : FrameTrace ts frames)
    {j : ℕ} (hj : j + 1 < frames.length) {s : S}
    (hrel : RelInd ts (frames[j]'(Nat.lt_of_succ_lt hj)) (blockPoint s)) :
    FrameTrace ts (blockStateAt frames (j + 1) s) :=
  frameTrace_strengthenUpTo htr hj hrel

/-- Greedy literal-dropping loop for inductive generalization of a bitvector clause `cl`:
iterates over indices `0 .. idx`, removing any literal whose omission preserves `RelInd ts F`. -/
def generalizeBitClauseAux {m : ℕ} (ts : FinTS (BitState m)) (F : StatePred (BitState m)) :
    ℕ → Clause m → Clause m
  | 0, cl => cl
  | k + 1, cl =>
    let cl' := cl.eraseIdx k
    let next := if checkRelInd (allBitStates m) ts F (evalClause cl') then cl' else cl
    generalizeBitClauseAux ts F k next

/-- Inductive generalization of a propositional bitvector clause `cl` relative to frame `F`. -/
def generalizeBitClause {m : ℕ} (ts : FinTS (BitState m)) (F : StatePred (BitState m))
    (cl : Clause m) : Clause m :=
  generalizeBitClauseAux ts F cl.length cl

/-- Every element of `l.eraseIdx k` belongs to `l`. -/
private theorem mem_of_mem_eraseIdx {α : Type} :
    ∀ (l : List α) (k : ℕ) (x : α), x ∈ l.eraseIdx k → x ∈ l
  | [], _, _, hx => by simp at hx
  | _ :: xs, 0, _, hx => List.mem_cons_of_mem _ hx
  | a :: xs, k + 1, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (mem_of_mem_eraseIdx xs k x hx')

/-- Helper: `generalizeBitClauseAux` produces a subclause of its input. -/
private theorem generalizeBitClauseAux_subclause {m : ℕ} (ts : FinTS (BitState m))
    (F : StatePred (BitState m)) :
    ∀ (k : ℕ) (cl : Clause m) (l : Lit m),
      l ∈ generalizeBitClauseAux ts F k cl → l ∈ cl
  | 0, _, _, hl => hl
  | k + 1, cl, l, hl => by
    dsimp only [generalizeBitClauseAux] at hl
    split at hl
    · exact mem_of_mem_eraseIdx cl k l (generalizeBitClauseAux_subclause ts F k (cl.eraseIdx k) l hl)
    · exact generalizeBitClauseAux_subclause ts F k cl l hl

/-- **Inductive Generalization Subclause Strengthening:**
`generalizeBitClause` returns a subclause of `cl`, so it blocks every state blocked by `cl`
(and potentially strictly more states). -/
theorem generalizeBitClause_subclause {m : ℕ} (ts : FinTS (BitState m))
    (F : StatePred (BitState m)) (cl : Clause m) :
    (∀ l ∈ generalizeBitClause ts F cl, l ∈ cl) ∧
    predSub (evalClause (generalizeBitClause ts F cl)) (evalClause cl) := by
  have hsub : ∀ l ∈ generalizeBitClause ts F cl, l ∈ cl :=
    generalizeBitClauseAux_subclause ts F cl.length cl
  exact ⟨hsub, subclause_implies hsub⟩

/-- Helper: `generalizeBitClauseAux` preserves `RelInd ts F`. -/
private theorem generalizeBitClauseAux_relInd {m : ℕ} (ts : FinTS (BitState m))
    (F : StatePred (BitState m)) :
    ∀ (k : ℕ) (cl : Clause m),
      RelInd ts F (evalClause cl) → RelInd ts F (evalClause (generalizeBitClauseAux ts F k cl))
  | 0, _, hrel => hrel
  | k + 1, cl, hrel => by
    dsimp only [generalizeBitClauseAux]
    cases hchk : checkRelInd (allBitStates m) ts F (evalClause (cl.eraseIdx k)) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact generalizeBitClauseAux_relInd ts F k cl hrel
    | true =>
      simp only [↓reduceIte]
      have hrel' : RelInd ts F (evalClause (cl.eraseIdx k)) :=
        (checkRelInd_eq_true_iff (completeEnum_allBitStates m) ts F _).mp hchk
      exact generalizeBitClauseAux_relInd ts F k (cl.eraseIdx k) hrel'

/-- **Inductive Generalization Soundness:**
If `cl` is inductive relative to `F`, then its generalization `generalizeBitClause ts F cl`
remains inductive relative to `F`. -/
theorem generalizeBitClause_relInd {m : ℕ} (ts : FinTS (BitState m))
    (F : StatePred (BitState m)) (cl : Clause m) (hrel : RelInd ts F (evalClause cl)) :
    RelInd ts F (evalClause (generalizeBitClause ts F cl)) :=
  generalizeBitClauseAux_relInd ts F cl.length cl hrel

/-- Strengthening a bitvector `FrameTrace` with an inductively generalized blocking clause
preserves all five Bradley trace invariants. -/
theorem frameTrace_strengthen_generalized {m : ℕ} {ts : FinTS (BitState m)}
    {frames : List (StatePred (BitState m))} (htr : FrameTrace ts frames)
    {j : ℕ} (hj : j + 1 < frames.length) {cl : Clause m}
    (hrel : RelInd ts (frames[j]'(Nat.lt_of_succ_lt hj)) (evalClause cl)) :
    FrameTrace ts (strengthenUpTo frames (j + 1)
      (evalClause (generalizeBitClause ts (frames[j]'(Nat.lt_of_succ_lt hj)) cl))) :=
  frameTrace_strengthenUpTo htr hj (generalizeBitClause_relInd ts _ cl hrel)

/-! ## Section 4: Opening a New Frontier Frame & Clause Propagation -/

/-- Opens a new frontier frame `F_{k+1} = P` at the end of `frames`. -/
def openFrame {S : Type} (ts : FinTS S) (frames : List (StatePred S)) : List (StatePred S) :=
  frames ++ [ts.prop]

/-- `openFrame` increases trace length by `1`. -/
@[simp] theorem openFrame_length {S : Type} (ts : FinTS S) (frames : List (StatePred S)) :
    (openFrame ts frames).length = frames.length + 1 := by
  simp [openFrame]

/-- Helper: indexing `openFrame ts frames` below `frames.length` returns `frames[i]`. -/
private theorem openFrame_getElem_lt {S : Type} (ts : FinTS S) (frames : List (StatePred S))
    (i : ℕ) (hi : i < frames.length) :
    (openFrame ts frames)[i]'(by rw [openFrame_length]; omega) = frames[i]'hi := by
  unfold openFrame
  exact List.getElem_append_left hi

/-- Helper: indexing `openFrame ts frames` at `frames.length` returns `ts.prop`. -/
private theorem openFrame_getElem_last {S : Type} (ts : FinTS S) (frames : List (StatePred S)) :
    (openFrame ts frames)[frames.length]'(by rw [openFrame_length]; omega) = ts.prop := by
  unfold openFrame
  simp

/-- **Frontier Extension Invariant Preservation (`frameTrace_openFrame`):**
Once the frontier `F_k` (`k = frames.length - 1`) has no transition into `¬P` (`Post T F_k ⊆ P`),
appending `F_{k+1} = P` preserves all five Bradley trace invariants. -/
theorem frameTrace_openFrame {S : Type} {ts : FinTS S} {frames : List (StatePred S)}
    (htr : FrameTrace ts frames)
    (hpost : ∀ s s' : S,
      (frames[frames.length - 1]'(Nat.sub_lt htr.nonempty Nat.zero_lt_one)) s = true →
      ts.trans s s' = true → ts.prop s' = true) :
    FrameTrace ts (openFrame ts frames) where
  nonempty := by rw [openFrame_length]; omega
  init_eq s := by
    rw [openFrame_getElem_lt ts frames 0 htr.nonempty]
    exact htr.init_eq s
  monotone i hi s hs := by
    have hiLen : i + 1 < frames.length + 1 := by rwa [openFrame_length] at hi
    by_cases hlt : i + 1 < frames.length
    · have hi0 : i < frames.length := Nat.lt_of_succ_lt hlt
      rw [openFrame_getElem_lt ts frames i hi0] at hs
      rw [openFrame_getElem_lt ts frames (i + 1) hlt]
      exact htr.monotone i hlt s hs
    · have hi0 : i < frames.length := by omega
      have heq : i + 1 = frames.length := by omega
      rw [openFrame_getElem_lt ts frames i hi0] at hs
      have hlast : (openFrame ts frames)[i + 1]'hi = ts.prop := by
        simpa [heq] using openFrame_getElem_last ts frames
      rw [hlast]
      exact htr.safe i hi0 s hs
  safe i hi s hs := by
    have hiLen : i < frames.length + 1 := by rwa [openFrame_length] at hi
    by_cases hlt : i < frames.length
    · rw [openFrame_getElem_lt ts frames i hlt] at hs
      exact htr.safe i hlt s hs
    · have heq : i = frames.length := by omega
      have hlast : (openFrame ts frames)[i]'hi = ts.prop := by
        simpa [heq] using openFrame_getElem_last ts frames
      rw [hlast] at hs
      exact hs
  step_overapprox i hi s s' hs ht := by
    have hiLen : i + 1 < frames.length + 1 := by rwa [openFrame_length] at hi
    by_cases hlt : i + 1 < frames.length
    · have hi0 : i < frames.length := Nat.lt_of_succ_lt hlt
      rw [openFrame_getElem_lt ts frames i hi0] at hs
      rw [openFrame_getElem_lt ts frames (i + 1) hlt]
      exact htr.step_overapprox i hlt s s' hs ht
    · have hi0 : i < frames.length := by omega
      have heq : i + 1 = frames.length := by omega
      have hieq : i = frames.length - 1 := by omega
      rw [openFrame_getElem_lt ts frames i hi0] at hs
      have hlast : (openFrame ts frames)[i + 1]'hi = ts.prop := by
        simpa [heq] using openFrame_getElem_last ts frames
      rw [hlast]
      subst hieq
      exact hpost s s' hs ht

/-- Single-clause propagation: pushes clause `c` from frame `i` to `i + 1` whenever
`RelInd ts F_i c` holds. -/
theorem frameTrace_propagateClause {S : Type} {ts : FinTS S} {frames : List (StatePred S)}
    (htr : FrameTrace ts frames) {i : ℕ} (hi : i + 1 < frames.length) {c : StatePred S}
    (hrel : RelInd ts (frames[i]'(Nat.lt_of_succ_lt hi)) c) :
    FrameTrace ts (strengthenUpTo frames (i + 1) c) :=
  frameTrace_strengthenUpTo htr hi hrel

/-- Attempts to propagate the point-blocking clause `blockPoint s` from frame `i` to frame `i + 1`
when `s ∉ F_i`, `s ∈ F_{i+1}`, `s ∉ I`, and `s` has no relative predecessor in `F_i`. -/
def propagateStateAt {S : Type} [DecidableEq S] (states : List S) (ts : FinTS S)
    (frames : List (StatePred S)) (i : ℕ) (s : S) : List (StatePred S) :=
  if hi : i + 1 < frames.length then
    let Fi := frames[i]'(Nat.lt_of_succ_lt hi)
    let Fi1 := frames[i + 1]'hi
    if !Fi s && Fi1 s && !ts.init s then
      match findRelPredecessor states ts Fi s with
      | none => strengthenUpTo frames (i + 1) (blockPoint s)
      | some _ => frames
    else
      frames
  else
    frames

/-- `propagateStateAt` preserves frame-trace length, `FrameTrace`, and never increases
`totalFrameCard`. -/
theorem propagateStateAt_preserves {S : Type} [DecidableEq S] {states : List S}
    (hcomp : CompleteEnum states) {ts : FinTS S} {frames : List (StatePred S)}
    (htr : FrameTrace ts frames) (i : ℕ) (s : S) :
    let frames' := propagateStateAt states ts frames i s
    frames'.length = frames.length ∧
    FrameTrace ts frames' ∧
    totalFrameCard states frames' ≤ totalFrameCard states frames := by
  dsimp only [propagateStateAt]
  split
  · next hi =>
    split
    · next hcond =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      cases hpred : findRelPredecessor states ts (frames[i]'(Nat.lt_of_succ_lt hi)) s with
      | some _ => exact ⟨rfl, htr, Nat.le_refl _⟩
      | none =>
        have hrel : RelInd ts (frames[i]'(Nat.lt_of_succ_lt hi)) (blockPoint s) :=
          findRelPredecessor_none_relInd hcomp hcond.2 hpred
        exact ⟨strengthenUpTo_length frames (i + 1) (blockPoint s),
          frameTrace_strengthenUpTo htr hi hrel,
          totalFrameCard_strengthenUpTo_le states frames (i + 1) (blockPoint s)⟩
    · exact ⟨rfl, htr, Nat.le_refl _⟩
  · exact ⟨rfl, htr, Nat.le_refl _⟩

/-- Sweeps a candidate list `cands` of states to propagate blocking clauses from frame `i` to
frame `i + 1`. -/
def propagateFrameLoop {S : Type} [DecidableEq S] (states : List S) (ts : FinTS S) (i : ℕ) :
    List S → List (StatePred S) → List (StatePred S)
  | [], frames => frames
  | s :: rest, frames =>
    propagateFrameLoop states ts i rest (propagateStateAt states ts frames i s)

/-- `propagateFrameLoop` preserves length, `FrameTrace`, and never increases `totalFrameCard`. -/
theorem propagateFrameLoop_preserves {S : Type} [DecidableEq S] {states : List S}
    (hcomp : CompleteEnum states) {ts : FinTS S} (i : ℕ) :
    ∀ (cands : List S) (frames : List (StatePred S)),
      FrameTrace ts frames →
      let frames' := propagateFrameLoop states ts i cands frames
      frames'.length = frames.length ∧
      FrameTrace ts frames' ∧
      totalFrameCard states frames' ≤ totalFrameCard states frames
  | [], frames, htr => ⟨rfl, htr, Nat.le_refl _⟩
  | s :: rest, frames, htr => by
    have h1 := propagateStateAt_preserves hcomp htr i s
    have h2 := propagateFrameLoop_preserves hcomp i rest
      (propagateStateAt states ts frames i s) h1.2.1
    exact ⟨h2.1.trans h1.1, h2.2.1, Nat.le_trans h2.2.2 h1.2.2⟩

/-- Full clause-propagation sweep across frames `i = 0, …, k - 1`. -/
def propagateClausesAux {S : Type} [DecidableEq S] (states : List S) (ts : FinTS S) :
    ℕ → ℕ → List (StatePred S) → List (StatePred S)
  | _, 0, frames => frames
  | i, rem + 1, frames =>
    propagateClausesAux states ts (i + 1) rem (propagateFrameLoop states ts i states frames)

/-- Executes Bradley's clause-propagation phase across all frames `0 .. frames.length - 2`. -/
def propagateClauses {S : Type} [DecidableEq S] (states : List S) (ts : FinTS S)
    (frames : List (StatePred S)) : List (StatePred S) :=
  propagateClausesAux states ts 0 (frames.length - 1) frames

/-- Helper: `propagateClausesAux` preserves length, `FrameTrace`, and `totalFrameCard ≤`. -/
private theorem propagateClausesAux_preserves {S : Type} [DecidableEq S] {states : List S}
    (hcomp : CompleteEnum states) {ts : FinTS S} :
    ∀ (i rem : ℕ) (frames : List (StatePred S)),
      FrameTrace ts frames →
      let frames' := propagateClausesAux states ts i rem frames
      frames'.length = frames.length ∧
      FrameTrace ts frames' ∧
      totalFrameCard states frames' ≤ totalFrameCard states frames
  | _, 0, frames, htr => ⟨rfl, htr, Nat.le_refl _⟩
  | i, rem + 1, frames, htr => by
    have h1 := propagateFrameLoop_preserves hcomp i states frames htr
    have h2 := propagateClausesAux_preserves hcomp (i + 1) rem _ h1.2.1
    exact ⟨h2.1.trans h1.1, h2.2.1, Nat.le_trans h2.2.2 h1.2.2⟩

/-- **Bradley Clause-Propagation Invariant Preservation Theorem (`propagateClauses_preserves`):**
`propagateClauses` preserves trace length, all five Bradley invariants (`FrameTrace` /
`FiveFrameInvariants`), and never increases `totalFrameCard`. -/
theorem propagateClauses_preserves {S : Type} [DecidableEq S] {states : List S}
    (hcomp : CompleteEnum states) {ts : FinTS S} {frames : List (StatePred S)}
    (htr : FrameTrace ts frames) :
    let frames' := propagateClauses states ts frames
    frames'.length = frames.length ∧
    FrameTrace ts frames' ∧
    FiveFrameInvariants ts frames' ∧
    totalFrameCard states frames' ≤ totalFrameCard states frames := by
  have h := propagateClausesAux_preserves hcomp 0 (frames.length - 1) frames htr
  exact ⟨h.1, h.2.1, (frameTrace_iff_fiveInvariants ts _).mp h.2.1, h.2.2⟩

/-! ## Section 5: Executable Fixpoint Frame Detection -/

/-- Executable Boolean inclusion test `A ⊆ B` along `states`. -/
def isSubPredBool {S : Type} (states : List S) (A B : StatePred S) : Bool :=
  states.all (fun s => !A s || B s)

/-- Exactness of `isSubPredBool` on any complete state enumeration `states`. -/
theorem isSubPredBool_eq_true_iff {S : Type} {states : List S} (hcomp : CompleteEnum states)
    (A B : StatePred S) : isSubPredBool states A B = true ↔ predSub A B := by
  unfold isSubPredBool predSub
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h s hAs
    rcases h s (hcomp s) with hna | hBs
    · rw [hAs] at hna; cases hna
    · exact hBs
  · intro h s _
    cases hAs : A s with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h s hAs)

/-- Scans frames starting at `i` for an index `j` with `F_{j+1} ⊆ F_j`. -/
def findFixpointFrameAux {S : Type} (states : List S) :
    ℕ → List (StatePred S) → Option ℕ
  | _, [] => none
  | _, [_] => none
  | i, F₀ :: F₁ :: rest =>
    if isSubPredBool states F₁ F₀ then some i
    else findFixpointFrameAux states (i + 1) (F₁ :: rest)

/-- Executable fixpoint detector returning an index `i` with `F_{i+1} ⊆ F_i` if one exists. -/
def findFixpointFrame {S : Type} (states : List S) (frames : List (StatePred S)) : Option ℕ :=
  findFixpointFrameAux states 0 frames

/-- Helper soundness of `findFixpointFrameAux`. -/
private theorem findFixpointFrameAux_some {S : Type} {states : List S}
    (hcomp : CompleteEnum states) :
    ∀ (base : ℕ) (frames : List (StatePred S)) (k : ℕ),
      findFixpointFrameAux states base frames = some k →
      ∃ (j : ℕ) (hj : j + 1 < frames.length),
        k = base + j ∧ predSub (frames[j + 1]'hj) (frames[j]'(Nat.lt_of_succ_lt hj))
  | _, [], _, h => by simp [findFixpointFrameAux] at h
  | _, [_], _, h => by simp [findFixpointFrameAux] at h
  | base, F₀ :: F₁ :: rest, k, h => by
    dsimp only [findFixpointFrameAux] at h
    cases hsub : isSubPredBool states F₁ F₀ with
    | true =>
      simp only [hsub, ↓reduceIte, Option.some.injEq] at h
      refine ⟨0, by simp, by omega, ?_⟩
      exact (isSubPredBool_eq_true_iff hcomp F₁ F₀).mp hsub
    | false =>
      simp only [hsub, Bool.false_eq_true, ↓reduceIte] at h
      rcases findFixpointFrameAux_some hcomp (base + 1) (F₁ :: rest) k h with
        ⟨j, hj, hk, hp⟩
      refine ⟨j + 1, Nat.succ_lt_succ hj, by omega, hp⟩

/-- Soundness of `findFixpointFrame = some i`: certifies `i + 1 < frames.length` and
`F_{i+1} ⊆ F_i`, yielding `IndInvBool ts F_i` and `Safe ts`. -/
theorem findFixpointFrame_some {S : Type} {states : List S} (hcomp : CompleteEnum states)
    {ts : FinTS S} {frames : List (StatePred S)} (htr : FrameTrace ts frames) {i : ℕ}
    (h : findFixpointFrame states frames = some i) :
    ∃ (hi : i + 1 < frames.length),
      predSub (frames[i + 1]'hi) (frames[i]'(Nat.lt_of_succ_lt hi)) ∧
      IndInvBool ts (frames[i]'(Nat.lt_of_succ_lt hi)) ∧ Safe ts := by
  rcases findFixpointFrameAux_some hcomp 0 frames i h with ⟨j, hj, hij, hsub⟩
  have heq : j = i := by omega
  subst heq
  have hfix := frameTrace_fixpoint_indInv htr hj hsub
  exact ⟨hj, hsub, hfix.1, hfix.2⟩

/-- Helper completeness of `findFixpointFrameAux`. -/
private theorem findFixpointFrameAux_ne_none_of_exists {S : Type} {states : List S}
    (hcomp : CompleteEnum states) :
    ∀ (base : ℕ) (frames : List (StatePred S)) (j : ℕ) (hj : j + 1 < frames.length),
      predSub (frames[j + 1]'hj) (frames[j]'(Nat.lt_of_succ_lt hj)) →
      findFixpointFrameAux states base frames ≠ none
  | _, [], _, hj, _ => by simp at hj
  | _, [_], _, hj, _ => by simp at hj
  | base, F₀ :: F₁ :: rest, 0, _, hsub => by
    dsimp only [findFixpointFrameAux]
    have ht : isSubPredBool states F₁ F₀ = true :=
      (isSubPredBool_eq_true_iff hcomp F₁ F₀).mpr hsub
    simp [ht]
  | base, F₀ :: F₁ :: rest, j + 1, hj, hsub => by
    dsimp only [findFixpointFrameAux]
    cases hchk : isSubPredBool states F₁ F₀ with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact findFixpointFrameAux_ne_none_of_exists hcomp (base + 1) (F₁ :: rest) j
        (Nat.lt_of_succ_lt_succ hj) hsub

/-- **Pigeonhole Completeness of `findFixpointFrame`:**
Whenever a valid `FrameTrace` has strictly more than `states.length + 1` frames,
`findFixpointFrame` necessarily returns `some i`. -/
theorem findFixpointFrame_some_of_pigeonhole {S : Type} {states : List S}
    (hcomp : CompleteEnum states) {ts : FinTS S} {frames : List (StatePred S)}
    (htr : FrameTrace ts frames) (hlen : states.length + 1 < frames.length) :
    ∃ i : ℕ, findFixpointFrame states frames = some i := by
  rcases frameTrace_pigeonhole_fixpoint hcomp htr hlen with ⟨j, hj, hsub⟩
  have hne : findFixpointFrame states frames ≠ none :=
    findFixpointFrameAux_ne_none_of_exists hcomp 0 frames j hj hsub
  cases h : findFixpointFrame states frames with
  | none => exact absurd h hne
  | some i => exact ⟨i, rfl⟩

end PNP.Bradley11FramePropagationCore
