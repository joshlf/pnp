/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Computability.Language
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order

/-!
# Ramadge–Wonham (1987) Supervisory Control: Controllability & Supremal Controllable Sublanguages

This module formalizes the language-theoretic foundations of discrete-event supervisory control
introduced by P. J. Ramadge and W. M. Wonham, *Supervisory Control of a Class of Discrete Event
Processes*, *SIAM J. Control Optim.* 25(1):206–230 (1987), `doi:10.1137/0325013`.

## Main Definitions & Results

1. **Prefix Closure & Natural Projection (`prefixClosure`, `IsPrefixClosed`, `proj`, `projLang`,
   `invProjLang`):**
   - Complete closure-operator properties of `prefixClosure` on `Language Σ`, including preservation
     under arbitrary unions (`prefixClosure_sUnion`) and interaction with natural event projection
     `proj A : List Σ → List Σ` (deletion of events outside `A : Finset Σ`).
2. **Discrete-Event Plants & Controllability (`DESPlant`, `DESAutomaton`, `IsControllable`):**
   - A plant `(L, Lm, Σuc)` specifies a prefix-closed generated language `L`, a marked behavior
     `Lm ⊆ L`, and uncontrollable events `Σuc`.
   - `IsControllable L Σuc K` holds iff `prefixClosure K · Σuc ∩ L ⊆ prefixClosure K`
     (`isControllable_iff_concat_inter_subset`).
   - Closure of controllability under arbitrary unions (`isControllable_sUnion`) and closure of
     prefix-closed controllability under arbitrary intersections
     (`isControllable_sInter_of_prefixClosed`).
3. **Supervisory Control & Supervisor Existence (`Supervisor`, `closedLoopLang`,
   `rw87_supervisor_existence_prefixClosed`, `rw87_nonblocking_supervisor_existence`):**
   - Full-observation admissible supervisors `f : List Σ → Set Σ` (`Σuc ⊆ f s`) induce a
     prefix-closed, controllable closed-loop language `closedLoopLang L f ⊆ L`.
   - **Ramadge–Wonham (1987) Supervisor Existence Theorem (Prefix-Closed Case):** a nonempty
     sublanguage `K ⊆ L` is realized as `closedLoopLang L f = K` by some admissible supervisor `f`
     iff `K` is prefix-closed and controllable (`rw87_supervisor_existence_prefixClosed`).
   - **Ramadge–Wonham (1987) Nonblocking Supervisor Existence Theorem (Marked Case):** a nonempty
     sublanguage `K ⊆ Lm` is realized as `closedLoopLang L f ∩ Lm = K` by a nonblocking admissible
     supervisor `f` (`prefixClosure (closedLoopLang L f ∩ Lm) = closedLoopLang L f`) iff `K` is
     controllable and `Lm`-closed (`rw87_nonblocking_supervisor_existence`).
4. **Unique Supremal Controllable Sublanguage (`supC`, `supC_unique`, `isPrefixClosed_supC`,
   `supC_eq_greatest_fixedPoint`):**
   - `supC L Σuc K := ⋃₀ { M | M ⊆ K ∧ IsControllable L Σuc M }` is the unique largest controllable
     sublanguage of `K`, preserves prefix-closedness (`isPrefixClosed_supC`), forms an interior
     operator (`supC_subset`, `supC_mono`, `supC_idem`), and coincides with the greatest fixed point
     of the prefix-invariant uncontrollable-extension operator on prefix-closed specifications.
5. **Concrete Finite-State Witness (`rw87_concrete_uncontrollable_supC_witness`):**
   - Explicit 3-event plant witnessing strict shrinkage `supC L Σuc K ⊊ K` when an uncontrollable
     event escapes the legal specification.

## Scope & Prior-Art Boundary

This module develops supervisory control (controllability, supervisors, closed-loop languages,
nonblocking synthesis, and supremal controllable sublanguages) from scratch over Mathlib's
`Language` and `DFA`, remaining strictly disjoint from untimed automaton parallel composition and
fault-diagnosability formalizations in external libraries.
-/

set_option autoImplicit false

namespace PNP.RamadgeWonhamControllabilityCore

/-! ## Section 1: Prefix Closure & Natural Event Projection -/

section PrefixAndProjection

/-- A formal language over alphabet `α`: a set of finite words (`Set (List α)`),
definitionally equal to Mathlib's `Language α` with full `Set` lattice instances. -/
abbrev DESLang (α : Type*) : Type _ := Set (List α)

variable {α : Type*}

/-- The prefix closure of a language `K ⊆ Σ*`: all words `u` that extend to some word in `K`. -/
def prefixClosure (K : DESLang α) : DESLang α :=
  { u | ∃ v : List α, u ++ v ∈ K }

/-- A language `K ⊆ Σ*` is prefix-closed if every prefix of a word in `K` also lies in `K`. -/
def IsPrefixClosed (K : DESLang α) : Prop :=
  ∀ w ∈ K, ∀ u : List α, u <+: w → u ∈ K

/-- Membership in `prefixClosure K` unfolded in terms of `List.IsPrefix`. -/
theorem mem_prefixClosure_iff {K : DESLang α} {u : List α} :
    u ∈ prefixClosure K ↔ ∃ w ∈ K, u <+: w := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨u ++ v, hv, ⟨v, rfl⟩⟩
  · rintro ⟨w, hw, v, rfl⟩
    exact ⟨v, hw⟩

/-- Every language is contained in its prefix closure. -/
theorem subset_prefixClosure (K : DESLang α) : K ⊆ prefixClosure K := by
  intro w hw
  exact ⟨[], by simpa using hw⟩

/-- `prefixClosure` is monotone with respect to language inclusion. -/
theorem prefixClosure_mono {K₁ K₂ : DESLang α} (h : K₁ ⊆ K₂) :
    prefixClosure K₁ ⊆ prefixClosure K₂ := by
  rintro u ⟨v, hv⟩
  exact ⟨v, h hv⟩

/-- The prefix closure of any language is prefix-closed. -/
theorem isPrefixClosed_prefixClosure (K : DESLang α) : IsPrefixClosed (prefixClosure K) := by
  intro w hw u hu
  rcases hw with ⟨v, hv⟩
  rcases hu with ⟨t, rfl⟩
  exact ⟨t ++ v, by simpa [List.append_assoc] using hv⟩

/-- A language equals its prefix closure iff it is prefix-closed. -/
theorem prefixClosure_eq_self_iff {K : DESLang α} :
    prefixClosure K = K ↔ IsPrefixClosed K := by
  constructor
  · intro h
    rw [← h]
    exact isPrefixClosed_prefixClosure K
  · intro h
    apply Set.Subset.antisymm
    · rintro u ⟨v, hv⟩
      exact h (u ++ v) hv u ⟨v, rfl⟩
    · exact subset_prefixClosure K

/-- If `K` is prefix-closed, then `prefixClosure K = K`. -/
theorem IsPrefixClosed.prefixClosure_eq {K : DESLang α} (h : IsPrefixClosed K) :
    prefixClosure K = K :=
  prefixClosure_eq_self_iff.mpr h

/-- `prefixClosure` is idempotent. -/
theorem prefixClosure_idem (K : DESLang α) :
    prefixClosure (prefixClosure K) = prefixClosure K :=
  (isPrefixClosed_prefixClosure K).prefixClosure_eq

/-- The empty language is prefix-closed and has empty prefix closure. -/
theorem prefixClosure_empty : prefixClosure (∅ : DESLang α) = ∅ := by
  ext u
  simp [prefixClosure]

/-- The empty language is prefix-closed. -/
theorem isPrefixClosed_empty : IsPrefixClosed (∅ : DESLang α) :=
  prefixClosure_eq_self_iff.mp prefixClosure_empty

/-- Any nonempty prefix-closed language contains the empty word `[]`. -/
theorem IsPrefixClosed.nil_mem {K : DESLang α} (hK : IsPrefixClosed K) (hne : K.Nonempty) :
    ([] : List α) ∈ K := by
  rcases hne with ⟨w, hw⟩
  exact hK w hw [] (List.nil_prefix)

/-- Prefix closure distributes over arbitrary unions (`⋃₀`). -/
theorem prefixClosure_sUnion (ℱ : Set (DESLang α)) :
    prefixClosure (⋃₀ ℱ) = ⋃ K ∈ ℱ, prefixClosure K := by
  ext u
  constructor
  · rintro ⟨v, K, hK, huv⟩
    exact Set.mem_biUnion hK ⟨v, huv⟩
  · intro hu
    rcases Set.mem_iUnion₂.mp hu with ⟨K, hK, v, huv⟩
    exact ⟨v, K, hK, huv⟩

/-- Prefix closure distributes over indexed unions (`⋃`). -/
theorem prefixClosure_iUnion {ι : Type*} (F : ι → DESLang α) :
    prefixClosure (⋃ i, F i) = ⋃ i, prefixClosure (F i) := by
  ext u
  simp only [prefixClosure, Set.mem_ofPred_eq, Set.mem_iUnion]
  exact exists_comm

/-- Prefix closure distributes over binary union. -/
theorem prefixClosure_union (K₁ K₂ : DESLang α) :
    prefixClosure (K₁ ∪ K₂) = prefixClosure K₁ ∪ prefixClosure K₂ := by
  ext u
  simp [prefixClosure, exists_or]

/-- Arbitrary intersections of prefix-closed languages are prefix-closed. -/
theorem isPrefixClosed_sInter {ℱ : Set (DESLang α)}
    (h : ∀ K ∈ ℱ, IsPrefixClosed K) : IsPrefixClosed (⋂₀ ℱ) := by
  intro w hw u hu K hK
  exact h K hK w (hw K hK) u hu

/-- Binary intersection of prefix-closed languages is prefix-closed. -/
theorem isPrefixClosed_inter {K₁ K₂ : DESLang α}
    (h₁ : IsPrefixClosed K₁) (h₂ : IsPrefixClosed K₂) : IsPrefixClosed (K₁ ∩ K₂) := by
  intro w hw u hu
  exact ⟨h₁ w hw.1 u hu, h₂ w hw.2 u hu⟩

/-- Arbitrary unions of prefix-closed languages are prefix-closed. -/
theorem isPrefixClosed_sUnion {ℱ : Set (DESLang α)}
    (h : ∀ K ∈ ℱ, IsPrefixClosed K) : IsPrefixClosed (⋃₀ ℱ) := by
  intro w hw u hu
  rcases hw with ⟨K, hK, hwK⟩
  exact ⟨K, hK, h K hK w hwK u hu⟩

/-- Natural projection onto a finite subalphabet `A : Finset Σ`: erases all events outside `A`,
preserving the order of events in `A`. -/
def proj [DecidableEq α] (A : Finset α) (w : List α) : List α :=
  w.filter fun a => a ∈ A

/-- Image of a language under natural projection `proj A`. -/
def projLang [DecidableEq α] (A : Finset α) (L : DESLang α) : DESLang α :=
  proj A '' L

/-- Inverse natural projection of a language `M` under `proj A`. -/
def invProjLang [DecidableEq α] (A : Finset α) (M : DESLang α) : DESLang α :=
  { w | proj A w ∈ M }

variable [DecidableEq α]

/-- Natural projection of the empty word is the empty word. -/
@[simp]
theorem proj_nil (A : Finset α) : proj A ([] : List α) = [] := rfl

/-- Natural projection of a cons word keeps `a` iff `a ∈ A`. -/
theorem proj_cons (A : Finset α) (a : α) (w : List α) :
    proj A (a :: w) = if a ∈ A then a :: proj A w else proj A w := by
  by_cases ha : a ∈ A <;> simp [proj, ha]

/-- Natural projection of a singleton word. -/
theorem proj_singleton (A : Finset α) (a : α) :
    proj A [a] = if a ∈ A then [a] else [] := by
  by_cases ha : a ∈ A <;> simp [proj, ha]

/-- Natural projection is a monoid homomorphism on words. -/
theorem proj_append (A : Finset α) (u v : List α) :
    proj A (u ++ v) = proj A u ++ proj A v := by
  simp [proj, List.filter_append]

/-- Every letter appearing in `proj A w` belongs to `A`. -/
theorem mem_of_mem_proj {A : Finset α} {w : List α} {a : α} (h : a ∈ proj A w) : a ∈ A := by
  simp [proj] at h
  exact h.2

/-- If every letter of `w` lies in `A`, then `proj A w = w`. -/
theorem proj_eq_self {A : Finset α} {w : List α} (h : ∀ a ∈ w, a ∈ A) : proj A w = w := by
  induction w with
  | nil => rfl
  | cons a tl ih =>
    have ha : a ∈ A := h a List.mem_cons_self
    have htl : ∀ b ∈ tl, b ∈ A := fun b hb => h b (List.mem_cons_of_mem a hb)
    simp [proj_cons, ha, ih htl]

/-- Composing two natural projections projects onto the intersection of their alphabets. -/
theorem proj_proj (A B : Finset α) (w : List α) :
    proj A (proj B w) = proj (A ∩ B) w := by
  induction w with
  | nil => rfl
  | cons a tl ih =>
    by_cases hB : a ∈ B
    · by_cases hA : a ∈ A
      · simp [proj_cons, hA, hB, ih]
      · simp [proj_cons, hA, hB, ih]
    · have hAB : a ∉ A ∩ B := by simp [hB]
      simp [proj_cons, hB, hAB, ih]

/-- Natural projection is idempotent. -/
theorem proj_idem (A : Finset α) (w : List α) : proj A (proj A w) = proj A w := by
  rw [proj_proj, Finset.inter_self]

/-- Natural projection preserves the prefix relation. -/
theorem proj_prefix_mono (A : Finset α) {u w : List α} (h : u <+: w) :
    proj A u <+: proj A w := by
  rcases h with ⟨v, rfl⟩
  exact ⟨proj A v, (proj_append A u v).symm⟩

/-- Every prefix of `proj A w` is `proj A u` for some prefix `u` of `w`. -/
theorem exists_prefix_proj_eq (A : Finset α) {w t : List α} (ht : t <+: proj A w) :
    ∃ u : List α, u <+: w ∧ proj A u = t := by
  induction w generalizing t with
  | nil =>
    simp only [proj_nil, List.prefix_nil] at ht
    exact ⟨[], List.prefix_rfl, by simp [ht]⟩
  | cons a tl ih =>
    by_cases ha : a ∈ A
    · rw [proj_cons, ite_eq_left_iff.mpr (fun h => False.elim (h ha))] at ht
      cases t with
      | nil => exact ⟨[], List.nil_prefix, rfl⟩
      | cons b t' =>
        rcases ht with ⟨r, hr⟩
        simp only [List.cons_append, List.cons.injEq] at hr
        rcases hr with ⟨hba, hr'⟩
        subst hba
        rcases ih ⟨r, hr'⟩ with ⟨u, hu, hpu⟩
        exact ⟨b :: u, List.cons_prefix_cons.mpr ⟨rfl, hu⟩, by simp [proj_cons, ha, hpu]⟩
    · rw [proj_cons, ite_eq_right_iff.mpr (fun h => False.elim (ha h))] at ht
      rcases ih ht with ⟨u, hu, hpu⟩
      exact ⟨a :: u, List.cons_prefix_cons.mpr ⟨rfl, hu⟩, by simp [proj_cons, ha, hpu]⟩

/-- Natural projection preserves prefix-closedness. -/
theorem isPrefixClosed_projLang (A : Finset α) {L : DESLang α} (hL : IsPrefixClosed L) :
    IsPrefixClosed (projLang A L) := by
  rintro _ ⟨w, hw, rfl⟩ t ht
  rcases exists_prefix_proj_eq A ht with ⟨u, hu, rfl⟩
  exact ⟨u, hL w hw u hu, rfl⟩

/-- Inverse natural projection preserves prefix-closedness. -/
theorem isPrefixClosed_invProjLang (A : Finset α) {M : DESLang α} (hM : IsPrefixClosed M) :
    IsPrefixClosed (invProjLang A M) := by
  intro w hw u hu
  exact hM (proj A w) hw (proj A u) (proj_prefix_mono A hu)

/-- Natural projection commutes with prefix closure. -/
theorem projLang_prefixClosure (A : Finset α) (L : DESLang α) :
    projLang A (prefixClosure L) = prefixClosure (projLang A L) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, ⟨v, huv⟩, rfl⟩
    exact ⟨proj A v, u ++ v, huv, proj_append A u v⟩
  · rintro t ⟨r, w, hw, heq⟩
    have ht : t <+: proj A w := ⟨r, heq.symm⟩
    rcases exists_prefix_proj_eq A ht with ⟨u, hu, rfl⟩
    exact ⟨u, mem_prefixClosure_iff.mpr ⟨w, hw, hu⟩, rfl⟩

/-- Natural projection distributes over arbitrary unions. -/
theorem projLang_sUnion (A : Finset α) (ℱ : Set (DESLang α)) :
    projLang A (⋃₀ ℱ) = ⋃ K ∈ ℱ, projLang A K := by
  ext t
  simp only [projLang, Set.mem_image, Set.mem_sUnion, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨w, ⟨K, hK, hwK⟩, rfl⟩
    exact ⟨K, hK, w, hwK, rfl⟩
  · rintro ⟨K, hK, w, hwK, rfl⟩
    exact ⟨w, ⟨K, hK, hwK⟩, rfl⟩

/-- Inverse natural projection distributes over arbitrary unions. -/
theorem invProjLang_sUnion (A : Finset α) (ℱ : Set (DESLang α)) :
    invProjLang A (⋃₀ ℱ) = ⋃ K ∈ ℱ, invProjLang A K := by
  ext w
  simp [invProjLang]

end PrefixAndProjection

/-! ## Section 2: Discrete-Event Plants & Ramadge–Wonham Controllability -/

section PlantsAndControllability

variable {α : Type*}

/-- A discrete-event plant in the Ramadge–Wonham (1987) language framework: a prefix-closed
generated behavior `L` containing `[]`, a marked behavior `Lm ⊆ L`, and a distinguished set
`uncontrollable` of uncontrollable events `Σuc ⊆ Σ`. -/
structure DESPlant (α : Type*) where
  -- Prefix-closed generated behavior `L(G)`.
  L : DESLang α
  -- Marked behavior `Lm(G) ⊆ L(G)`.
  Lm : DESLang α
  -- Uncontrollable event subset `Σuc ⊆ Σ`.
  uncontrollable : Set α
  -- `L(G)` is prefix-closed.
  prefixClosed_L : IsPrefixClosed L
  -- The empty trace is generated.
  nil_mem_L : [] ∈ L
  -- Every marked trace is generated.
  Lm_subset_L : Lm ⊆ L

/-- Controllable events of a plant `G`: the complement `Σc = Σ \ Σuc`. -/
def DESPlant.controllable (G : DESPlant α) : Set α :=
  G.uncontrollableᶜ

/-- A finite-state partial-transition discrete-event automaton generating a prefix-closed language
`L(G)` (all reachable valid words) and marked language `Lm(G)` (words reaching `marked`). -/
structure DESAutomaton (α : Type*) (Q : Type*) where
  -- Partial transition function `δ : Q → Σ → Option Q`.
  step : Q → α → Option Q
  -- Initial state `q₀`.
  start : Q
  -- Set of marked states `Qm ⊆ Q`.
  marked : Set Q
  -- Uncontrollable events `Σuc ⊆ Σ`.
  uncontrollable : Set α

/-- Multi-step partial evaluation of a `DESAutomaton` from state `q` along word `w`. -/
def DESAutomaton.evalFrom {Q : Type*} (G : DESAutomaton α Q) : Q → List α → Option Q
  | q, [] => some q
  | q, a :: w => (G.step q a).bind fun q' => G.evalFrom q' w

/-- `DESAutomaton.evalFrom` distributes over word concatenation. -/
theorem DESAutomaton.evalFrom_append {Q : Type*} (G : DESAutomaton α Q)
    (q : Q) (u v : List α) :
    G.evalFrom q (u ++ v) = (G.evalFrom q u).bind fun q' => G.evalFrom q' v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, evalFrom]
    cases G.step q a with
    | none => rfl
    | some q' => exact ih q'

/-- Generated language `L(G)` of a `DESAutomaton`: all words along which `evalFrom` is defined. -/
def DESAutomaton.generatedLang {Q : Type*} (G : DESAutomaton α Q) : DESLang α :=
  { w | (G.evalFrom G.start w).isSome }

/-- Marked language `Lm(G)` of a `DESAutomaton`: words reaching a state in `G.marked`. -/
def DESAutomaton.markedLang {Q : Type*} (G : DESAutomaton α Q) : DESLang α :=
  { w | ∃ q ∈ G.marked, G.evalFrom G.start w = some q }

/-- The generated language of any `DESAutomaton` is prefix-closed. -/
theorem DESAutomaton.isPrefixClosed_generatedLang {Q : Type*} (G : DESAutomaton α Q) :
    IsPrefixClosed G.generatedLang := by
  intro w hw u hu
  rcases hu with ⟨v, rfl⟩
  change (G.evalFrom G.start (u ++ v)).isSome at hw
  rw [G.evalFrom_append] at hw
  change (G.evalFrom G.start u).isSome
  cases h : G.evalFrom G.start u with
  | none => simp [h] at hw
  | some q' => rfl

/-- Bridge converting any `DESAutomaton` into a language-level `DESPlant`. -/
def DESAutomaton.toPlant {Q : Type*} (G : DESAutomaton α Q) : DESPlant α where
  L := G.generatedLang
  Lm := G.markedLang
  uncontrollable := G.uncontrollable
  prefixClosed_L := G.isPrefixClosed_generatedLang
  nil_mem_L := rfl
  Lm_subset_L := by
    rintro w ⟨q, _, hq⟩
    change (G.evalFrom G.start w).isSome
    simp [hq]

/-- **Ramadge–Wonham (1987) Controllability:** a language `K` is controllable with respect to
plant language `L` and uncontrollable event set `Σuc` when no prefix in `prefixClosure K` can be
extended inside `L` by an uncontrollable event `σ ∈ Σuc` without remaining in `prefixClosure K`. -/
def IsControllable (L : DESLang α) (Euc : Set α) (K : DESLang α) : Prop :=
  ∀ s ∈ prefixClosure K, ∀ σ ∈ Euc, s ++ [σ] ∈ L → s ++ [σ] ∈ prefixClosure K

/-- Standard language-equation characterization of controllability:
`prefixClosure K · Σuc ∩ L ⊆ prefixClosure K`. -/
theorem isControllable_iff_concat_inter_subset (L : DESLang α) (Euc : Set α) (K : DESLang α) :
    IsControllable L Euc K ↔
      { w | ∃ s ∈ prefixClosure K, ∃ σ ∈ Euc, w = s ++ [σ] } ∩ L ⊆ prefixClosure K := by
  constructor
  · rintro h w ⟨⟨s, hs, σ, hσ, rfl⟩, hwL⟩
    exact h s hs σ hσ hwL
  · intro h s hs σ hσ hsL
    exact h ⟨⟨s, hs, σ, hσ, rfl⟩, hsL⟩

/-- For a prefix-closed language `K`, controllability simplifies to direct invariance under
uncontrollable extensions in `L`. -/
theorem isControllable_iff_of_prefixClosed {L K : DESLang α} {Euc : Set α}
    (hK : IsPrefixClosed K) :
    IsControllable L Euc K ↔ ∀ s ∈ K, ∀ σ ∈ Euc, s ++ [σ] ∈ L → s ++ [σ] ∈ K := by
  simp [IsControllable, hK.prefixClosure_eq]

/-- A language `K` is controllable iff its prefix closure `prefixClosure K` is controllable. -/
theorem isControllable_prefixClosure_iff (L : DESLang α) (Euc : Set α) (K : DESLang α) :
    IsControllable L Euc (prefixClosure K) ↔ IsControllable L Euc K := by
  simp [IsControllable, prefixClosure_idem]

/-- The empty language is always controllable. -/
theorem isControllable_empty (L : DESLang α) (Euc : Set α) : IsControllable L Euc ∅ := by
  intro s hs
  rw [prefixClosure_empty] at hs
  exact False.elim hs

/-- The full plant language `L` is controllable whenever `L` is prefix-closed. -/
theorem isControllable_self {L : DESLang α} (hL : IsPrefixClosed L) (Euc : Set α) :
    IsControllable L Euc L := by
  rw [isControllable_iff_of_prefixClosed hL]
  intro _ _ _ _ hsL
  exact hsL

/-- Controllability is closed under arbitrary unions (`⋃₀`) — the key lattice property underlying
existence of the unique supremal controllable sublanguage (Ramadge–Wonham 1987). -/
theorem isControllable_sUnion {L : DESLang α} {Euc : Set α} {ℱ : Set (DESLang α)}
    (h : ∀ K ∈ ℱ, IsControllable L Euc K) :
    IsControllable L Euc (⋃₀ ℱ) := by
  intro s hs σ hσ hsL
  rw [prefixClosure_sUnion] at hs ⊢
  rcases Set.mem_iUnion₂.mp hs with ⟨K, hK, hsK⟩
  exact Set.mem_biUnion hK (h K hK s hsK σ hσ hsL)

/-- Controllability is closed under indexed unions (`⋃`). -/
theorem isControllable_iUnion {ι : Type*} {L : DESLang α} {Euc : Set α} {F : ι → DESLang α}
    (h : ∀ i, IsControllable L Euc (F i)) :
    IsControllable L Euc (⋃ i, F i) := by
  intro s hs σ hσ hsL
  rw [prefixClosure_iUnion] at hs ⊢
  rcases Set.mem_iUnion.mp hs with ⟨i, hsi⟩
  exact Set.mem_iUnion.mpr ⟨i, h i s hsi σ hσ hsL⟩

/-- Controllability is closed under binary union. -/
theorem isControllable_union {L : DESLang α} {Euc : Set α} {K₁ K₂ : DESLang α}
    (h₁ : IsControllable L Euc K₁) (h₂ : IsControllable L Euc K₂) :
    IsControllable L Euc (K₁ ∪ K₂) := by
  intro s hs σ hσ hsL
  rw [prefixClosure_union] at hs ⊢
  rcases hs with hs₁ | hs₂
  · exact Or.inl (h₁ s hs₁ σ hσ hsL)
  · exact Or.inr (h₂ s hs₂ σ hσ hsL)

/-- Arbitrary intersections of **prefix-closed** controllable languages remain prefix-closed and
controllable. -/
theorem isControllable_sInter_of_prefixClosed {L : DESLang α} {Euc : Set α}
    {ℱ : Set (DESLang α)}
    (hpc : ∀ K ∈ ℱ, IsPrefixClosed K)
    (hctrl : ∀ K ∈ ℱ, IsControllable L Euc K) :
    IsControllable L Euc (⋂₀ ℱ) := by
  have hpcInt : IsPrefixClosed (⋂₀ ℱ) := isPrefixClosed_sInter hpc
  rw [isControllable_iff_of_prefixClosed hpcInt]
  intro s hs σ hσ hsL K hK
  exact (isControllable_iff_of_prefixClosed (hpc K hK)).mp (hctrl K hK) s (hs K hK) σ hσ hsL

end PlantsAndControllability

/-! ## Section 3: Supervisory Control & Ramadge–Wonham (1987) Supervisor Existence Theorems -/

section SupervisoryControl

variable {α : Type*}

/-- A full-observation admissible supervisor for uncontrollable event set `Σuc`: after observing
history `s : List Σ`, it outputs an enabled event set `enable s ⊆ Σ` that always includes every
uncontrollable event `σ ∈ Σuc`. -/
structure Supervisor (α : Type*) (Euc : Set α) where
  -- Control pattern `f(s) ⊆ Σ` enabled after trace `s`.
  enable : List α → Set α
  -- Admissibility: uncontrollable events can never be disabled.
  admissible : ∀ s : List α, Euc ⊆ enable s

/-- Inductive membership predicate for the closed-loop generated language `L(f / G)` of plant
language `L` under supervisor `f`. -/
inductive ClosedLoopMem (L : DESLang α) {Euc : Set α} (f : Supervisor α Euc) : List α → Prop where
  | nil : [] ∈ L → ClosedLoopMem L f []
  | snoc {s : List α} {σ : α} :
      ClosedLoopMem L f s → σ ∈ f.enable s → s ++ [σ] ∈ L → ClosedLoopMem L f (s ++ [σ])

/-- Closed-loop generated language `L(f / G)` of plant language `L` under supervisor `f`:
starts at `[]` (if `[] ∈ L`) and extends `s` by `σ` whenever `σ ∈ f.enable s` and `s ++ [σ] ∈ L`. -/
def closedLoopLang (L : DESLang α) {Euc : Set α} (f : Supervisor α Euc) : DESLang α :=
  { w | ClosedLoopMem L f w }

/-- Base-case constructor for `closedLoopLang`: `[] ∈ closedLoopLang L f` whenever `[] ∈ L`. -/
theorem closedLoopLang.nil {L : DESLang α} {Euc : Set α} {f : Supervisor α Euc}
    (h0 : [] ∈ L) : [] ∈ closedLoopLang L f :=
  ClosedLoopMem.nil h0

/-- Step constructor for `closedLoopLang`: extends `s` by `σ` when enabled and valid in `L`. -/
theorem closedLoopLang.snoc {L : DESLang α} {Euc : Set α} {f : Supervisor α Euc}
    {s : List α} {σ : α} (hs : s ∈ closedLoopLang L f) (hσ : σ ∈ f.enable s)
    (hsL : s ++ [σ] ∈ L) : s ++ [σ] ∈ closedLoopLang L f :=
  ClosedLoopMem.snoc hs hσ hsL

/-- Every trace generated in closed loop belongs to the open-loop plant language `L`. -/
theorem closedLoopLang_subset_L {L : DESLang α} {Euc : Set α} (f : Supervisor α Euc) :
    closedLoopLang L f ⊆ L := by
  intro w hw
  induction hw with
  | nil h0 => exact h0
  | snoc _ _ hL => exact hL

/-- Helper: every immediate prefix of a closed-loop trace lies in the closed-loop language. -/
theorem closedLoopLang_dropLast {L : DESLang α} {Euc : Set α} {f : Supervisor α Euc}
    {s : List α} {σ : α} (h : s ++ [σ] ∈ closedLoopLang L f) :
    s ∈ closedLoopLang L f ∧ σ ∈ f.enable s := by
  generalize hw : s ++ [σ] = w at h
  cases h with
  | nil => simp at hw
  | snoc hs hσ _ =>
    rename_i s' σ'
    have hpair := List.append_inj_left' hw rfl
    have hlast := List.append_inj_right' hw rfl
    simp only [List.cons.injEq, and_true] at hlast
    subst hpair; subst hlast
    exact ⟨hs, hσ⟩

/-- The closed-loop language `closedLoopLang L f` is always prefix-closed. -/
theorem isPrefixClosed_closedLoopLang {L : DESLang α} {Euc : Set α} (f : Supervisor α Euc) :
    IsPrefixClosed (closedLoopLang L f) := by
  intro w hw u hu
  rcases hu with ⟨v, rfl⟩
  induction v using List.reverseRecOn with
  | nil => simpa using hw
  | append_singleton v a ih =>
    rw [← List.append_assoc] at hw
    exact ih (closedLoopLang_dropLast hw).1

/-- The closed-loop language of any admissible supervisor is controllable with respect to
`(L, Σuc)`. -/
theorem isControllable_closedLoopLang {L : DESLang α} {Euc : Set α} (f : Supervisor α Euc) :
    IsControllable L Euc (closedLoopLang L f) := by
  rw [isControllable_iff_of_prefixClosed (isPrefixClosed_closedLoopLang f)]
  intro s hs σ hσ hsL
  exact closedLoopLang.snoc hs (f.admissible s hσ) hsL

/-- Any uncontrollable extension path from a closed-loop trace remains in the closed-loop
language. -/
theorem closedLoopLang_append_uncontrollable {L : DESLang α} (hL : IsPrefixClosed L)
    {Euc : Set α} (f : Supervisor α Euc) {s u : List α}
    (hs : s ∈ closedLoopLang L f) (hu : ∀ σ ∈ u, σ ∈ Euc) (hsuL : s ++ u ∈ L) :
    s ++ u ∈ closedLoopLang L f := by
  induction u using List.reverseRecOn with
  | nil => simpa using hs
  | append_singleton u a ih =>
    have hprefix : s ++ u <+: s ++ (u ++ [a]) := by
      rw [← List.append_assoc]
      exact ⟨[a], rfl⟩
    have hsu : s ++ u ∈ closedLoopLang L f :=
      ih (fun σ hσ => hu σ (List.mem_append_left [a] hσ)) (hL _ hsuL _ hprefix)
    have ha : a ∈ Euc := hu a (List.mem_append_right u List.mem_cons_self)
    rw [← List.append_assoc] at hsuL ⊢
    exact closedLoopLang.snoc hsu (f.admissible (s ++ u) ha) hsuL

/-- Monotonicity of `closedLoopLang` in the supervisor's enabled event sets. -/
theorem closedLoopLang_mono {L : DESLang α} {Euc : Set α}
    {f₁ f₂ : Supervisor α Euc} (h : ∀ s, f₁.enable s ⊆ f₂.enable s) :
    closedLoopLang L f₁ ⊆ closedLoopLang L f₂ := by
  intro w hw
  induction hw with
  | nil h0 => exact closedLoopLang.nil h0
  | snoc _ hσ hL ih => exact closedLoopLang.snoc ih (h _ hσ) hL

/-- Canonical Ramadge–Wonham supervisor realizing a prefix-closed controllable specification `K`:
enables all uncontrollable events together with those events keeping the trace inside `K`. -/
def canonicalSupervisor (Euc : Set α) (K : DESLang α) : Supervisor α Euc where
  enable s := Euc ∪ { σ | s ++ [σ] ∈ K }
  admissible _ _ hσ := Or.inl hσ

/-- **Ramadge–Wonham (1987) Supervisor Existence Theorem (Prefix-Closed Specifications):**
Let `L` be a prefix-closed plant language and `K ⊆ L` be nonempty. There exists an admissible
supervisor `f` satisfying `closedLoopLang L f = K` iff `K` is prefix-closed and controllable with
respect to `(L, Σuc)`. -/
theorem rw87_supervisor_existence_prefixClosed {L K : DESLang α} {Euc : Set α}
    (hKsub : K ⊆ L) (hKne : K.Nonempty) :
    (∃ f : Supervisor α Euc, closedLoopLang L f = K) ↔
      IsPrefixClosed K ∧ IsControllable L Euc K := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨isPrefixClosed_closedLoopLang f, isControllable_closedLoopLang f⟩
  · rintro ⟨hKpc, hKctrl⟩
    refine ⟨canonicalSupervisor Euc K, ?_⟩
    apply Set.Subset.antisymm
    · intro w hw
      induction hw with
      | nil _ => exact hKpc.nil_mem hKne
      | snoc _ hσ hsL ih =>
        rcases hσ with huc | hinK
        · exact (isControllable_iff_of_prefixClosed hKpc).mp hKctrl _ ih _ huc hsL
        · exact hinK
    · intro w hw
      induction w using List.reverseRecOn with
      | nil => exact closedLoopLang.nil (hKsub hw)
      | append_singleton s σ ih =>
        have hsK : s ∈ K := hKpc (s ++ [σ]) hw s ⟨[σ], rfl⟩
        exact closedLoopLang.snoc (ih hsK) (Or.inr hw) (hKsub hw)

/-- `Lm`-closedness (relative closedness of `K` in marked language `Lm`):
`prefixClosure K ∩ Lm = K`. -/
def IsLmClosed (Lm K : DESLang α) : Prop :=
  prefixClosure K ∩ Lm = K

/-- A supervisor `f` is **nonblocking** for plant `(L, Lm)` if every generated closed-loop trace
can be extended to a marked closed-loop trace:
`prefixClosure (closedLoopLang L f ∩ Lm) = closedLoopLang L f`. -/
def IsNonblocking (L Lm : DESLang α) {Euc : Set α} (f : Supervisor α Euc) : Prop :=
  prefixClosure (closedLoopLang L f ∩ Lm) = closedLoopLang L f

/-- **Ramadge–Wonham (1987) Nonblocking Supervisor Existence Theorem (Marked Behavior):**
Let `G` be a discrete-event plant and `K ⊆ G.Lm` be nonempty. There exists a nonblocking
admissible supervisor `f` achieving marked closed-loop behavior `closedLoopLang G.L f ∩ G.Lm = K`
iff `K` is controllable with respect to `(G.L, G.uncontrollable)` and `G.Lm`-closed. -/
theorem rw87_nonblocking_supervisor_existence (G : DESPlant α) {K : DESLang α}
    (hKsub : K ⊆ G.Lm) (hKne : K.Nonempty) :
    (∃ f : Supervisor α G.uncontrollable,
        IsNonblocking G.L G.Lm f ∧ closedLoopLang G.L f ∩ G.Lm = K) ↔
      IsControllable G.L G.uncontrollable K ∧ IsLmClosed G.Lm K := by
  constructor
  · rintro ⟨f, hnb, hmark⟩
    have hpc : prefixClosure K = closedLoopLang G.L f := by
      rw [← hmark, hnb]
    constructor
    · rw [← isControllable_prefixClosure_iff, hpc]
      exact isControllable_closedLoopLang f
    · unfold IsLmClosed
      rw [hpc, hmark]
  · rintro ⟨hctrl, hlmc⟩
    have hpcSub : prefixClosure K ⊆ G.L := by
      rintro u ⟨v, hv⟩
      exact G.prefixClosed_L (u ++ v) (G.Lm_subset_L (hKsub hv)) u ⟨v, rfl⟩
    have hpcNe : (prefixClosure K).Nonempty := hKne.mono (subset_prefixClosure K)
    have hpcCtrl : IsControllable G.L G.uncontrollable (prefixClosure K) :=
      (isControllable_prefixClosure_iff G.L G.uncontrollable K).mpr hctrl
    obtain ⟨f, hf⟩ :=
      (rw87_supervisor_existence_prefixClosed hpcSub hpcNe).mpr
        ⟨isPrefixClosed_prefixClosure K, hpcCtrl⟩
    refine ⟨f, ?_, ?_⟩
    · unfold IsNonblocking
      rw [hf, hlmc]
    · rw [hf, hlmc]

end SupervisoryControl

/-! ## Section 4: Unique Supremal Controllable Sublanguage `supC` -/

section SupremalControllable

variable {α : Type*}

/-- The family of controllable sublanguages of `K` with respect to `(L, Σuc)`. -/
def controllableSublanguages (L : DESLang α) (Euc : Set α) (K : DESLang α) :
    Set (DESLang α) :=
  { M | M ⊆ K ∧ IsControllable L Euc M }

/-- **Supremal Controllable Sublanguage (`supC`):** the union of all controllable sublanguages
of `K` with respect to `(L, Σuc)` (Wonham & Ramadge 1987). -/
def supC (L : DESLang α) (Euc : Set α) (K : DESLang α) : DESLang α :=
  ⋃₀ controllableSublanguages L Euc K

/-- `supC L Σuc K` is contained in `K`. -/
theorem supC_subset (L : DESLang α) (Euc : Set α) (K : DESLang α) :
    supC L Euc K ⊆ K := by
  rintro w ⟨M, ⟨hMK, _⟩, hwM⟩
  exact hMK hwM

/-- `supC L Σuc K` is controllable with respect to `(L, Σuc)`. -/
theorem supC_controllable (L : DESLang α) (Euc : Set α) (K : DESLang α) :
    IsControllable L Euc (supC L Euc K) :=
  isControllable_sUnion fun _ hM => hM.2

/-- Universality of `supC`: every controllable sublanguage `M ⊆ K` satisfies `M ⊆ supC L Σuc K`. -/
theorem subset_supC {L K M : DESLang α} {Euc : Set α}
    (hMK : M ⊆ K) (hMctrl : IsControllable L Euc M) :
    M ⊆ supC L Euc K :=
  Set.subset_sUnion_of_mem ⟨hMK, hMctrl⟩

/-- Uniqueness of the supremal controllable sublanguage: any controllable sublanguage `S ⊆ K`
containing every controllable sublanguage of `K` equals `supC L Σuc K`. -/
theorem supC_unique {L K S : DESLang α} {Euc : Set α}
    (hSK : S ⊆ K) (hSctrl : IsControllable L Euc S)
    (hmax : ∀ M, M ⊆ K → IsControllable L Euc M → M ⊆ S) :
    S = supC L Euc K :=
  Set.Subset.antisymm (subset_supC hSK hSctrl) (hmax _ (supC_subset L Euc K) (supC_controllable L Euc K))

/-- `supC` is monotone in the specification `K`. -/
theorem supC_mono {L K₁ K₂ : DESLang α} {Euc : Set α} (h : K₁ ⊆ K₂) :
    supC L Euc K₁ ⊆ supC L Euc K₂ :=
  subset_supC ((supC_subset L Euc K₁).trans h) (supC_controllable L Euc K₁)

/-- `supC` is idempotent. -/
theorem supC_idem (L : DESLang α) (Euc : Set α) (K : DESLang α) :
    supC L Euc (supC L Euc K) = supC L Euc K :=
  Set.Subset.antisymm
    (supC_subset L Euc (supC L Euc K))
    (subset_supC Set.Subset.rfl (supC_controllable L Euc K))

/-- `supC L Σuc K = K` iff `K` is already controllable. -/
theorem supC_eq_self_iff {L K : DESLang α} {Euc : Set α} :
    supC L Euc K = K ↔ IsControllable L Euc K := by
  constructor
  · intro h
    rw [← h]
    exact supC_controllable L Euc K
  · intro h
    exact Set.Subset.antisymm (supC_subset L Euc K) (subset_supC Set.Subset.rfl h)

/-- Prefix-closedness preservation: if `K` is prefix-closed, then `supC L Σuc K` is also
prefix-closed. -/
theorem isPrefixClosed_supC {L K : DESLang α} {Euc : Set α} (hK : IsPrefixClosed K) :
    IsPrefixClosed (supC L Euc K) := by
  have hpcSub : prefixClosure (supC L Euc K) ⊆ K := by
    calc prefixClosure (supC L Euc K)
      _ ⊆ prefixClosure K := prefixClosure_mono (supC_subset L Euc K)
      _ = K := hK.prefixClosure_eq
  have hpcCtrl : IsControllable L Euc (prefixClosure (supC L Euc K)) :=
    (isControllable_prefixClosure_iff L Euc (supC L Euc K)).mpr (supC_controllable L Euc K)
  have hEq : prefixClosure (supC L Euc K) = supC L Euc K :=
    Set.Subset.antisymm (subset_supC hpcSub hpcCtrl) (subset_prefixClosure _)
  exact prefixClosure_eq_self_iff.mp hEq

/-- One-step controllable-prefix fixed-point operator `Ω_{L, Σuc, K}` on languages: keeps words
`s ∈ K` all of whose prefixes have every uncontrollable extension in `L` remaining in `X`. -/
def controllableOp (L : DESLang α) (Euc : Set α) (K X : DESLang α) : DESLang α :=
  { s ∈ K | ∀ u : List α, u <+: s → ∀ σ ∈ Euc, u ++ [σ] ∈ L → u ++ [σ] ∈ X }

/-- `controllableOp L Σuc K` is monotone in `X`. -/
theorem controllableOp_mono (L : DESLang α) (Euc : Set α) (K : DESLang α) :
    Monotone (controllableOp L Euc K) := by
  intro X₁ X₂ hX s ⟨hsK, hs⟩
  exact ⟨hsK, fun u hu σ hσ huL => hX (hs u hu σ hσ huL)⟩

/-- Any post-fixed point `X ⊆ controllableOp L Σuc K X` with `X` prefix-closed is controllable
and contained in `K`. -/
theorem supC_eq_greatest_fixedPoint {L K : DESLang α} {Euc : Set α}
    (hK : IsPrefixClosed K) :
    supC L Euc K = controllableOp L Euc K (supC L Euc K) ∧
      ∀ X : DESLang α, X ⊆ controllableOp L Euc K X → X ⊆ supC L Euc K := by
  have hpcS : IsPrefixClosed (supC L Euc K) := isPrefixClosed_supC hK
  have hctrlS := (isControllable_iff_of_prefixClosed hpcS).mp (supC_controllable L Euc K)
  constructor
  · apply Set.Subset.antisymm
    · intro s hs
      refine ⟨supC_subset L Euc K hs, fun u hu σ hσ huL => ?_⟩
      exact hctrlS u (hpcS s hs u hu) σ hσ huL
    · intro s ⟨hsK, hs⟩
      -- Every element of `controllableOp L Σuc K (supC L Σuc K)` has prefix closure inside `K`
      -- and is controllable when joined with `supC L Σuc K`.
      have hsub : controllableOp L Euc K (supC L Euc K) ⊆ K := fun _ hx => hx.1
      have hpcOp : IsPrefixClosed (controllableOp L Euc K (supC L Euc K)) := by
        intro w ⟨hwK, hw⟩ u hu
        exact ⟨hK w hwK u hu, fun t ht σ hσ htL => hw t (ht.trans hu) σ hσ htL⟩
      have hctrlOp : IsControllable L Euc (controllableOp L Euc K (supC L Euc K)) := by
        rw [isControllable_iff_of_prefixClosed hpcOp]
        intro w ⟨_, hw⟩ σ hσ hwL
        have hmemS : w ++ [σ] ∈ supC L Euc K := hw w List.prefix_rfl σ hσ hwL
        exact ⟨supC_subset L Euc K hmemS, fun u hu τ hτ huL => hctrlS u (hpcS _ hmemS u hu) τ hτ huL⟩
      exact subset_supC hsub hctrlOp ⟨hsK, hs⟩
  · intro X hX
    have hXsub : X ⊆ K := fun s hs => (hX hs).1
    have hpcSub : prefixClosure X ⊆ K := by
      rintro u ⟨v, hv⟩
      exact hK (u ++ v) (hXsub hv) u ⟨v, rfl⟩
    have hpcCtrl : IsControllable L Euc (prefixClosure X) := by
      rw [isControllable_iff_of_prefixClosed (isPrefixClosed_prefixClosure X)]
      intro u hu σ hσ huL
      rcases hu with ⟨v, hv⟩
      have hstep : u ++ [σ] ∈ X := (hX hv).2 u ⟨v, rfl⟩ σ hσ huL
      exact subset_prefixClosure X hstep
    exact (subset_prefixClosure X).trans (subset_supC hpcSub hpcCtrl)

/-- **Optimality of `supC` for Prefix-Closed Specifications:** for prefix-closed `K ⊆ L`,
`supC L Σuc K` is the unique largest closed-loop behavior achievable inside `K` by any admissible
supervisor (when nonempty). -/
theorem rw87_optimal_supervisor_prefixClosed {L K : DESLang α} {Euc : Set α}
    (hK : IsPrefixClosed K) (hKsub : K ⊆ L) (hne : (supC L Euc K).Nonempty) :
    (∃ f : Supervisor α Euc, closedLoopLang L f = supC L Euc K) ∧
      ∀ f : Supervisor α Euc, closedLoopLang L f ⊆ K →
        closedLoopLang L f ⊆ supC L Euc K := by
  constructor
  · exact (rw87_supervisor_existence_prefixClosed
      ((supC_subset L Euc K).trans hKsub) hne).mpr
      ⟨isPrefixClosed_supC hK, supC_controllable L Euc K⟩
  · intro f hf
    exact subset_supC hf (isControllable_closedLoopLang f)

end SupremalControllable

/-! ## Section 5: Concrete Finite-State Controllability & `supC` Witness -/

section ConcreteWitness

/-- Three-event alphabet for the concrete Ramadge–Wonham controllability witness. -/
inductive RWEvent : Type
  | a
  | b
  | u
  deriving DecidableEq, Repr

/-- Plant language `L = {[], [a], [a, u], [b]}` where `u` is uncontrollable and `[a, u]` escapes
the legal specification `K = {[], [a], [b]}`. -/
def rwPlantL : DESLang RWEvent :=
  { w | w = [] ∨ w = [.a] ∨ w = [.a, .u] ∨ w = [.b] }

/-- Legal prefix-closed specification `K = {[], [a], [b]}` forbidding `[a, u]`. -/
def rwSpecK : DESLang RWEvent :=
  { w | w = [] ∨ w = [.a] ∨ w = [.b] }

/-- Uncontrollable event set `{u}`. -/
def rwUnctrl : Set RWEvent := { RWEvent.u }

/-- Exact supremal controllable sublanguage `{[], [b]}`: disabling `a` at `[]` prevents the
uncontrollable escape `[a, u]`. -/
def rwExpectedSupC : DESLang RWEvent :=
  { w | w = [] ∨ w = [.b] }

/-- `rwPlantL` is prefix-closed. -/
theorem rwPlantL_isPrefixClosed : IsPrefixClosed rwPlantL := by
  intro w hw u hu
  rcases hu with ⟨v, rfl⟩
  rcases hw with h | h | h | h
  · rcases List.append_eq_nil_iff.mp h with ⟨rfl, _⟩
    exact Or.inl rfl
  · cases u with
    | nil => exact Or.inl rfl
    | cons x u' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      rcases List.append_eq_nil_iff.mp h' with ⟨rfl, _⟩
      exact Or.inr (Or.inl rfl)
  · cases u with
    | nil => exact Or.inl rfl
    | cons x u' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      cases u' with
      | nil => exact Or.inr (Or.inl rfl)
      | cons y u'' =>
        simp only [List.cons_append, List.cons.injEq] at h'
        rcases h' with ⟨rfl, h''⟩
        rcases List.append_eq_nil_iff.mp h'' with ⟨rfl, _⟩
        exact Or.inr (Or.inr (Or.inl rfl))
  · cases u with
    | nil => exact Or.inl rfl
    | cons x u' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      rcases List.append_eq_nil_iff.mp h' with ⟨rfl, _⟩
      exact Or.inr (Or.inr (Or.inr rfl))

/-- `rwSpecK` is prefix-closed. -/
theorem rwSpecK_isPrefixClosed : IsPrefixClosed rwSpecK := by
  intro w hw u hu
  rcases hu with ⟨v, rfl⟩
  rcases hw with h | h | h
  · rcases List.append_eq_nil_iff.mp h with ⟨rfl, _⟩
    exact Or.inl rfl
  · cases u with
    | nil => exact Or.inl rfl
    | cons x u' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      rcases List.append_eq_nil_iff.mp h' with ⟨rfl, _⟩
      exact Or.inr (Or.inl rfl)
  · cases u with
    | nil => exact Or.inl rfl
    | cons x u' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      rcases List.append_eq_nil_iff.mp h' with ⟨rfl, _⟩
      exact Or.inr (Or.inr rfl)

/-- `rwExpectedSupC` is prefix-closed. -/
theorem rwExpectedSupC_isPrefixClosed : IsPrefixClosed rwExpectedSupC := by
  intro w hw u hu
  rcases hu with ⟨v, rfl⟩
  rcases hw with h | h
  · rcases List.append_eq_nil_iff.mp h with ⟨rfl, _⟩
    exact Or.inl rfl
  · cases u with
    | nil => exact Or.inl rfl
    | cons x u' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      rcases List.append_eq_nil_iff.mp h' with ⟨rfl, _⟩
      exact Or.inr rfl

/-- Concrete Ramadge–Wonham witness: `rwSpecK` is NOT controllable because `[a] ∈ rwSpecK` extends
by uncontrollable `u` to `[a, u] ∈ rwPlantL \ rwSpecK`, while `supC rwPlantL rwUnctrl rwSpecK`
strictly shrinks to `{[], [b]}` and is realized by an admissible supervisor. -/
theorem rw87_concrete_uncontrollable_supC_witness :
    ¬ IsControllable rwPlantL rwUnctrl rwSpecK ∧
    supC rwPlantL rwUnctrl rwSpecK = rwExpectedSupC ∧
    (∃ f : Supervisor RWEvent rwUnctrl, closedLoopLang rwPlantL f = rwExpectedSupC) := by
  have hnot : ¬ IsControllable rwPlantL rwUnctrl rwSpecK := by
    intro hctrl
    have hmem : [RWEvent.a, RWEvent.u] ∈ rwSpecK :=
      (isControllable_iff_of_prefixClosed rwSpecK_isPrefixClosed).mp hctrl
        [.a] (Or.inr (Or.inl rfl)) .u rfl (Or.inr (Or.inr (Or.inl rfl)))
    rcases hmem with h | h | h <;> cases h
  have hsubE : rwExpectedSupC ⊆ rwSpecK := by
    rintro w (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  have hctrlE : IsControllable rwPlantL rwUnctrl rwExpectedSupC := by
    rw [isControllable_iff_of_prefixClosed rwExpectedSupC_isPrefixClosed]
    intro s hs σ hσ hsL
    have hσeq : σ = RWEvent.u := hσ
    subst hσeq
    rcases hs with rfl | rfl
    · rcases hsL with h | h | h | h <;> cases h
    · rcases hsL with h | h | h | h <;> cases h
  have hsup : supC rwPlantL rwUnctrl rwSpecK = rwExpectedSupC := by
    apply Set.Subset.antisymm
    · intro w hw
      have hpcS : IsPrefixClosed (supC rwPlantL rwUnctrl rwSpecK) :=
        isPrefixClosed_supC rwSpecK_isPrefixClosed
      have hctrlS := (isControllable_iff_of_prefixClosed hpcS).mp
        (supC_controllable rwPlantL rwUnctrl rwSpecK)
      have hwK : w ∈ rwSpecK := supC_subset rwPlantL rwUnctrl rwSpecK hw
      rcases hwK with rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso
        have hau : [RWEvent.a, RWEvent.u] ∈ supC rwPlantL rwUnctrl rwSpecK :=
          hctrlS [.a] hw .u rfl (Or.inr (Or.inr (Or.inl rfl)))
        have hauK : [RWEvent.a, RWEvent.u] ∈ rwSpecK :=
          supC_subset rwPlantL rwUnctrl rwSpecK hau
        rcases hauK with h | h | h <;> cases h
      · exact Or.inr rfl
    · exact subset_supC hsubE hctrlE
  have hex : ∃ f : Supervisor RWEvent rwUnctrl, closedLoopLang rwPlantL f = rwExpectedSupC := by
    have hEsubL : rwExpectedSupC ⊆ rwPlantL := by
      rintro w (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
    exact (rw87_supervisor_existence_prefixClosed hEsubL ⟨[], Or.inl rfl⟩).mpr
      ⟨rwExpectedSupC_isPrefixClosed, hctrlE⟩
  exact ⟨hnot, hsup, hex⟩

end ConcreteWitness

/-! ## Section 6: Ramadge–Wonham (1987) Core Synthesis -/

/-- **Ramadge–Wonham (1987) Core Synthesis (`ramadge_wonham87_core_synthesis`):**
bundles the prefix-closed and nonblocking marked supervisor existence theorems, uniqueness and
greatest-fixed-point characterization of `supC`, and the concrete strict-shrinkage witness. -/
theorem ramadge_wonham87_core_synthesis :
    (∀ {α : Type} {L K : DESLang α} {Euc : Set α},
      K ⊆ L → K.Nonempty →
        ((∃ f : Supervisor α Euc, closedLoopLang L f = K) ↔
          IsPrefixClosed K ∧ IsControllable L Euc K)) ∧
    (∀ {α : Type} (G : DESPlant α) {K : DESLang α},
      K ⊆ G.Lm → K.Nonempty →
        ((∃ f : Supervisor α G.uncontrollable,
            IsNonblocking G.L G.Lm f ∧ closedLoopLang G.L f ∩ G.Lm = K) ↔
          IsControllable G.L G.uncontrollable K ∧ IsLmClosed G.Lm K)) ∧
    (∀ {α : Type} {L K : DESLang α} {Euc : Set α},
      IsPrefixClosed K →
        supC L Euc K = controllableOp L Euc K (supC L Euc K) ∧
          ∀ X : DESLang α, X ⊆ controllableOp L Euc K X → X ⊆ supC L Euc K) ∧
    (¬ IsControllable rwPlantL rwUnctrl rwSpecK ∧
      supC rwPlantL rwUnctrl rwSpecK = rwExpectedSupC ∧
      (∃ f : Supervisor RWEvent rwUnctrl, closedLoopLang rwPlantL f = rwExpectedSupC)) :=
  ⟨fun hsub hne => rw87_supervisor_existence_prefixClosed hsub hne,
   fun {_} G {_} hsub hne => rw87_nonblocking_supervisor_existence G hsub hne,
   fun hK => supC_eq_greatest_fixedPoint hK,
   rw87_concrete_uncontrollable_supC_witness⟩

end PNP.RamadgeWonhamControllabilityCore
