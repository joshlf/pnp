/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ColcombetL20ProjectiveCore

/-!
# The unambiguous separator and the separation theorem (Colcombet–Lombardy 2020, Section 3.4)

This module completes the formalization of Thomas Colcombet and Sylvain Lombardy,
*"Unambiguous Separators for Tropical Tree Automata"*, *STACS 2020*, LIPIcs 154, Art. 32
(`doi:10.4230/LIPIcs.STACS.2020.32`, `arXiv:1910.02164v1`).

## Main results

1. **Representative maps.** `IsRepMap M pol k sr` says that `sr P s = some (t, x)` gives a
   term `t` of height at most `k` refining `s` for `P` with shift `x`, and that `sr P s` is
   defined whenever `P` is productive. Any such map works, canonical or not.
   `srSearch` is a computable one: it searches the list of terms of height at most `k` and a
   finite set of candidate shifts (`refines_cand` shows the candidates suffice).
2. **The automaton `A_sep` (`sepAuto`).** States are pairs `(P, t)` with `height t ≤ k`
   (the paper's `R` component is `Reach(t)` and is left implicit). The final states are
   repaired: `(F, t)` is final iff `Reach(t)` contains a final **max** state, where the paper
   asks for any final state; the paper's version gives final weight `⟦A_max⟧(t) = ⊥` as soon
   as `L(A_max) ⊊ L(A_min)` (`paper_final_weight_undefined`).
3. **Lemmas 13–15.** `lemma13_exists_run`, `lemma13_unique_run`, `sepAuto_unambiguous`
   (with `sepAuto_no_accepting_run`: the paper's claim that every term has an accepting run
   is false), `lemma14_refines`, and `lemma15_correct`.
4. **Theorem 2** (`theorem2_separator`, `theorem2_exists`): for a max-plus automaton `A_max`
   and a min-plus automaton `A_min` over an Archimedean linearly ordered abelian group with
   `⟦A_max⟧ ≤ ⟦A_min⟧`, the computable automaton `separator A_max A_min` is unambiguous, has
   the support of `A_max`, and satisfies `⟦A_max⟧ ≤ ⟦A_sep⟧ ≤ ⟦A_min⟧`. No equal-support
   assumption (the paper's footnote 4) is needed. **Theorem 1** (Lombardy–Mairesse, for
   trees) follows as `theorem1_lombardy_mairesse`.
5. **State count.** `card_sepState`: `A_sep` has exactly `2^|Q| · termCount A k` states.
   The bound `2^|Q| · a^(c^k)` of Section 3.4 rests on `|Terms_{≤ k}| ≤ a^(c^k)`, which fails
   for words (`termCount_unary`) and for binary trees (`termCount_bin_three`:
   `81610 > 4^(2^3) = 65536`).
6. **Negative controls.** `reachable_not_productive` (the typo `P₀ ∈ Reachable` in Lemma 11
   matters, and an optimal run to every `p ∈ P₀` need not exist).

The word case of Lombardy–Mairesse (Theorem 1 of the paper) is the special case of an alphabet
of unary letters and one constant. We do not build a bridge to the word-automaton modules
`PNP.RS59FiniteAutomataCore` or `PNP.PetrovOkhotin2NFAtoUFACore`: they are Boolean automata,
and importing them would enlarge this development's dependency cone without adding content.
-/

set_option autoImplicit false

namespace PNP.ColcombetL20

open RankedAlphabet Term

namespace TreeAuto

/-! ## Section 1: Polarized semantics -/

section PolSem

variable {G A Q : Type} [RankedAlphabet A] [Fintype Q] [DecidableEq Q]
variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
variable (M : TreeAuto G A Q) (pol : Q → Bool)

/-- `M` with its final states restricted to those satisfying `f`. Runs are unchanged. -/
def restrictFinal (f : Q → Bool) : TreeAuto G A Q :=
  { M with final := fun q => M.final q && f q }

omit [IsOrderedAddMonoid G] in
/-- Restricting final states does not change runs. -/
theorem runSet_restrictFinal (f : Q → Bool) (t : Term A) :
    (M.restrictFinal f).runSet t = M.runSet t := by
  induction t with
  | node a ch ih =>
    have e : (fun i => (M.restrictFinal f).runSet (ch i)) = fun i => M.runSet (ch i) :=
      funext ih
    change (M.restrictFinal f).stepRuns a (fun i => (M.restrictFinal f).runSet (ch i)) =
      M.stepRuns a (fun i => M.runSet (ch i))
    rw [e]
    rfl

/-- The max-plus semantics of the max part: the best accepting run to a final max state. -/
def semMaxPol (t : Term A) : Option G := (M.restrictFinal pol).semMax t

/-- The min-plus semantics of the min part: the best accepting run to a final min state. -/
def semMinPol (t : Term A) : Option G := (M.restrictFinal fun q => !pol q).semMin t

omit [IsOrderedAddMonoid G] in
/-- Accepting weights of the restricted automaton. -/
theorem mem_accSet_restrict {f : Q → Bool} {t : Term A} {v : G} :
    v ∈ (M.restrictFinal f).accSet t ↔
      ∃ q w, (q, w) ∈ M.runSet t ∧ M.final q = true ∧ f q = true ∧ v = w + M.fwt q := by
  rw [mem_accSet, runSet_restrictFinal]
  simp only [restrictFinal, Bool.and_eq_true]
  constructor
  · rintro ⟨q, w, h, ⟨h1, h2⟩, rfl⟩
    exact ⟨q, w, h, h1, h2, rfl⟩
  · rintro ⟨q, w, h, h1, h2, rfl⟩
    exact ⟨q, w, h, ⟨h1, h2⟩, rfl⟩

omit [IsOrderedAddMonoid G] in
/-- An accepting max run bounds `semMaxPol` from below. -/
theorem semMaxPol_of_run {t : Term A} {p : Q} {w : G} (h : (p, w) ∈ M.runSet t)
    (hf : M.final p = true) (hp : pol p = true) :
    ∃ m, M.semMaxPol pol t = some m ∧ w + M.fwt p ≤ m := by
  have hmem : w + M.fwt p ∈ (M.restrictFinal pol).accSet t :=
    (M.mem_accSet_restrict).2 ⟨p, w, h, hf, hp, rfl⟩
  have hne : ((M.restrictFinal pol).accSet t).Nonempty := ⟨_, hmem⟩
  refine ⟨_, (semMax_eq_some _).2 ⟨Finset.max'_mem _ hne, fun u hu => Finset.le_max' _ u hu⟩,
    Finset.le_max' _ _ hmem⟩

omit [IsOrderedAddMonoid G] in
/-- A defined `semMaxPol` is realized by an accepting max run. -/
theorem run_of_semMaxPol {t : Term A} {m : G} (h : M.semMaxPol pol t = some m) :
    ∃ p w, (p, w) ∈ M.runSet t ∧ M.final p = true ∧ pol p = true ∧ m = w + M.fwt p :=
  (M.mem_accSet_restrict).1 ((semMax_eq_some _).1 h).1

omit [IsOrderedAddMonoid G] in
/-- A defined `semMinPol` is realized by an accepting min run. -/
theorem run_of_semMinPol {t : Term A} {m : G} (h : M.semMinPol pol t = some m) :
    ∃ q w, (q, w) ∈ M.runSet t ∧ M.final q = true ∧ pol q = false ∧ m = w + M.fwt q := by
  obtain ⟨q, w, h1, h2, h3, h4⟩ := (M.mem_accSet_restrict).1 ((semMin_eq_some _).1 h).1
  exact ⟨q, w, h1, h2, by simpa using h3, h4⟩

omit [IsOrderedAddMonoid G] in
/-- `semMaxPol t` is defined iff some final max state is reachable in `t`. -/
theorem semMaxPol_isSome {t : Term A} :
    (M.semMaxPol pol t).isSome ↔ ∃ r ∈ M.reach t, M.final r = true ∧ pol r = true := by
  rw [semMaxPol, semMax_isSome]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨q, w, h, hf, hp, -⟩ := (M.mem_accSet_restrict).1 hv
    exact ⟨q, M.mem_reach.2 ⟨w, h⟩, hf, hp⟩
  · rintro ⟨r, hr, hf, hp⟩
    obtain ⟨w, h⟩ := M.mem_reach.1 hr
    exact ⟨_, (M.mem_accSet_restrict).2 ⟨r, w, h, hf, hp, rfl⟩⟩

end PolSem

/-! ## Section 2: Representative maps and a computable one -/

section RepMap

variable {G A Q : Type} [RankedAlphabet A] [Fintype Q] [DecidableEq Q]
variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
variable (M : TreeAuto G A Q) (pol : Q → Bool)

/-- A representative map `sr_P` for bound `k`: whenever `sr P s = some (t, x)`, the term `t`
has height at most `k` and refines `s` for `P` with shift `x`; and `sr P s` is defined for
productive `P`. The construction of `A_sep` is correct for every such map. -/
def IsRepMap (k : ℕ) (sr : Finset Q → Term A → Option (Term A × G)) : Prop :=
  (∀ P s t x, sr P s = some (t, x) → t.height ≤ k ∧ M.Refines pol P s t x) ∧
    ∀ P s, M.IsProductive P → ∃ t x, sr P s = some (t, x)

/-- The finite set of candidate shifts for refining `s` by `t`: `0` and all differences of
weights of runs over `s` and `t` to the same state. -/
def candShifts (s t : Term A) : Finset G :=
  insert 0 (((M.runSet s ×ˢ M.runSet t).filter fun yz => yz.1.1 = yz.2.1).image
    fun yz => yz.1.2 - yz.2.2)

omit [IsOrderedAddMonoid G] in
/-- Differences of matching run weights are candidates. -/
theorem sub_mem_candShifts {s t : Term A} {p : Q} {w w' : G} (h : (p, w) ∈ M.runSet s)
    (h' : (p, w') ∈ M.runSet t) : w - w' ∈ M.candShifts s t := by
  refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨((p, w), (p, w')), ?_, rfl⟩)
  exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h, h'⟩, rfl⟩

variable {M pol}

/-- **Candidate shifts suffice.** If `t` refines `s` for `P` with some shift, then it does so
with a candidate shift. -/
theorem refines_cand {P : Finset Q} {s t : Term A} {y : G} (h : M.Refines pol P s t y) :
    ∃ x ∈ M.candShifts s t, M.Refines pol P s t x := by
  classical
  set C := M.candShifts s t
  have h0 : (0 : G) ∈ C := Finset.mem_insert_self _ _
  by_cases hL : (C.filter fun c => c ≤ y).Nonempty
  · refine ⟨(C.filter fun c => c ≤ y).max' hL,
      (Finset.mem_filter.1 (Finset.max'_mem _ hL)).1, ?_⟩
    have hxy := (Finset.mem_filter.1 (Finset.max'_mem _ hL)).2
    refine Refines.mk' h.1 (fun p w hw hp hpp => ?_) (fun q w hw hq hqq => ?_)
    · obtain ⟨w', h', le⟩ := h.max_run hw hp hpp
      refine ⟨w', h', ?_⟩
      have hc : w - w' ∈ C.filter fun c => c ≤ y :=
        Finset.mem_filter.2 ⟨M.sub_mem_candShifts hw h',
          sub_le_iff_le_add.2 (by rw [add_comm]; exact le)⟩
      have := Finset.le_max' _ _ hc
      rw [sub_le_iff_le_add] at this
      rwa [add_comm]
    · obtain ⟨w', h', le⟩ := h.min_run hw hq hqq
      exact ⟨w', h', le_trans (add_le_add_right hxy w') le⟩
  · have hC : C.Nonempty := ⟨0, h0⟩
    refine ⟨C.min' hC, Finset.min'_mem _ _, ?_⟩
    refine Refines.mk' h.1 (fun p w hw hp hpp => ?_) (fun q w hw hq hqq => ?_)
    · obtain ⟨w', h', le⟩ := h.max_run hw hp hpp
      exact absurd ⟨w - w', Finset.mem_filter.2 ⟨M.sub_mem_candShifts hw h',
        sub_le_iff_le_add.2 (by rw [add_comm]; exact le)⟩⟩ hL
    · obtain ⟨w', h', le⟩ := h.min_run hw hq hqq
      refine ⟨w', h', ?_⟩
      have := Finset.min'_le _ _ (M.sub_mem_candShifts hw h')
      rw [le_sub_iff_add_le, add_comm] at this
      exact this

variable (M pol)

/-- The candidate shifts that work. -/
def goodShifts (P : Finset Q) (s t : Term A) : Finset G :=
  (M.candShifts s t).filter fun x => M.Refines pol P s t x

variable [DecidableEq A] [LetterEnum A]

/-- **A computable representative map.** Search the list of terms of height at most `k` for
the first `t` with a working candidate shift, and return the least such shift. -/
def srSearch (k : ℕ) (P : Finset Q) (s : Term A) : Option (Term A × G) :=
  match (boundedList k).find? (fun t => decide (M.goodShifts pol P s t).Nonempty) with
  | some t =>
    if h : (M.goodShifts pol P s t).Nonempty then some (t, (M.goodShifts pol P s t).min' h)
    else none
  | none => none

omit [IsOrderedAddMonoid G] [DecidableEq A] in
/-- `srSearch` is sound. -/
theorem srSearch_sound (k : ℕ) (P : Finset Q) (s t : Term A) (x : G)
    (h : M.srSearch pol k P s = some (t, x)) : t.height ≤ k ∧ M.Refines pol P s t x := by
  unfold srSearch at h
  split at h
  · rename_i t' ht'
    split_ifs at h with hne
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(mem_boundedList k t').1 (List.mem_of_find?_eq_some ht'),
      (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2⟩
  · exact absurd h (by simp)

omit [DecidableEq A] in
/-- `srSearch` succeeds whenever some term of height at most `k` refines `s` for `P`. -/
theorem srSearch_complete (k : ℕ) (P : Finset Q) (s : Term A)
    (h : ∃ t y, t.height ≤ k ∧ M.Refines pol P s t y) :
    ∃ t x, M.srSearch pol k P s = some (t, x) := by
  obtain ⟨t, y, hk, hr⟩ := h
  obtain ⟨x, hx, hrx⟩ := refines_cand hr
  have hsome : ((boundedList k).find? fun t => decide (M.goodShifts pol P s t).Nonempty).isSome :=
    List.find?_isSome.2 ⟨t, (mem_boundedList k t).2 hk,
      decide_eq_true ⟨x, Finset.mem_filter.2 ⟨hx, hrx⟩⟩⟩
  unfold srSearch
  split
  · rename_i t' ht'
    have := List.find?_some ht'
    rw [decide_eq_true_eq] at this
    split_ifs
    exact ⟨_, _, rfl⟩
  · rename_i hn
    rw [hn] at hsome
    exact absurd hsome (by simp)

omit [DecidableEq A] in
/-- **`srSearch` is a representative map** for the pumping bound `pumpK Q`, by Corollary 12. -/
theorem srSearch_isRepMap [IsArchimedeanOrderedAddGroup G] (hpol : M.PolResp pol)
    (hsep : M.PolSep pol) : M.IsRepMap pol (pumpK Q) (M.srSearch pol (pumpK Q)) :=
  ⟨M.srSearch_sound pol _, fun P s hP => M.srSearch_complete pol _ P s (M.cor12 pol hpol hsep hP s)⟩

end RepMap

/-! ## Section 3: The automaton `A_sep` -/

section Sep

variable {G A Q : Type} [RankedAlphabet A] [Fintype Q] [DecidableEq Q]
variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
variable [DecidableEq A] [LetterEnum A]

variable (A Q) in
/-- The states of `A_sep`: pairs `(P, t)` with `height t ≤ k`. -/
abbrev SepState (k : ℕ) : Type := {x : Finset Q × Term A // x.2.height ≤ k}

/-- `SepState A Q k` is finite. -/
instance sepStateFintype (k : ℕ) : Fintype (SepState A Q k) :=
  Fintype.subtype (Finset.univ ×ˢ (boundedList k).toFinset) fun x => by
    simp [mem_boundedList]

variable (M : TreeAuto G A Q) (pol : Q → Bool) (k : ℕ)
variable (sr : Finset Q → Term A → Option (Term A × G))

/-- **The separating automaton `A_sep`** (Section 3.4, with repaired final states). A
transition `((P₀, t₀), …, a, (P, t))` with weight `x` is present when
`Pᵢ = prodStep a Reach(t•) P i` for every `i` and `sr P (a(t₀, …)) = some (t, x)`.
A state `(P, t)` is final when `P = F` and `Reach(t)` contains a final max state; its final
weight is `⟦A_max⟧(t)`. -/
def sepAuto : TreeAuto G A (SepState A Q k) where
  trans a qs q :=
    decide (∀ i, (qs i).1.1 = M.prodStep a (fun j => M.reach (qs j).1.2) q.1.1 i) &&
      match sr q.1.1 (.node a fun i => (qs i).1.2) with
      | some (t, _) => decide (t = q.1.2)
      | none => false
  wt a qs q :=
    match sr q.1.1 (.node a fun i => (qs i).1.2) with
    | some (_, x) => x
    | none => 0
  final q := decide (q.1.1 = M.finals ∧ ∃ r ∈ M.reach q.1.2, M.final r = true ∧ pol r = true)
  fwt q := (M.semMaxPol pol q.1.2).getD 0

omit [IsOrderedAddMonoid G] [LetterEnum A] in
/-- Unpacking the transitions of `A_sep`. -/
theorem sepAuto_trans {a : A} {qs : Fin (rank a) → SepState A Q k} {q : SepState A Q k} :
    (M.sepAuto pol k sr).trans a qs q = true ↔
      (∀ i, (qs i).1.1 = M.prodStep a (fun j => M.reach (qs j).1.2) q.1.1 i) ∧
        ∃ x, sr q.1.1 (.node a fun i => (qs i).1.2) = some (q.1.2, x) := by
  simp only [sepAuto, Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr Iff.rfl
  cases h : sr q.1.1 (.node a fun i => (qs i).1.2) with
  | none => simp
  | some p =>
    obtain ⟨t, x⟩ := p
    simp only [decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun e => ⟨x, e, rfl⟩, fun ⟨_, e, _⟩ => e⟩

omit [IsOrderedAddMonoid G] [LetterEnum A] in
/-- The weight of a transition of `A_sep` is the shift returned by `sr`. -/
theorem sepAuto_wt {a : A} {qs : Fin (rank a) → SepState A Q k} {q : SepState A Q k}
    {t : Term A} {x : G} (h : sr q.1.1 (.node a fun i => (qs i).1.2) = some (t, x)) :
    (M.sepAuto pol k sr).wt a qs q = x := by
  simp only [sepAuto, h]

omit [IsOrderedAddMonoid G] [LetterEnum A] in
/-- Final states of `A_sep`. -/
theorem sepAuto_final {q : SepState A Q k} :
    (M.sepAuto pol k sr).final q = true ↔
      q.1.1 = M.finals ∧ ∃ r ∈ M.reach q.1.2, M.final r = true ∧ pol r = true := by
  simp [sepAuto]

variable {M pol k sr}

omit [IsOrderedAddMonoid G] [LetterEnum A] in
/-- Every run of `A_sep` over `s` reaches a state `(P, t)` with `Reach(t) = Reach(s)`. -/
theorem sepAuto_run_reach (hsr : M.IsRepMap pol k sr) :
    ∀ {s : Term A} {q : SepState A Q k}, (M.sepAuto pol k sr).Run s q → M.reach q.1.2 = M.reach s
  | _, _, .node (a := a) (ch := ch) qs q htr sub => by
    obtain ⟨-, x, hx⟩ := (M.sepAuto_trans pol k sr).1 htr
    rw [← (hsr.1 _ _ _ _ hx).2.1, M.reach_node, M.reach_node]
    congr 1
    funext j
    exact sepAuto_run_reach hsr (sub j)

omit [IsOrderedAddMonoid G] [LetterEnum A] in
/-- **Lemma 13 (existence, repaired).** For every productive `P` and every term `s` there is
a run of `A_sep` over `s` to a state of the form `(P, t)`. (The paper also claims an
*accepting* run on every term; see `sepAuto_no_accepting_run`.) -/
theorem lemma13_exists_run (hsr : M.IsRepMap pol k sr) :
    ∀ (s : Term A) (P : Finset Q), M.IsProductive P →
      ∃ q : SepState A Q k, q.1.1 = P ∧ Nonempty ((M.sepAuto pol k sr).Run s q) := by
  intro s
  induction s with
  | node a ch ih =>
    intro P hP
    have hPi : ∀ i, M.IsProductive (M.prodStep a (fun j => M.reach (ch j)) P i) := by
      intro i
      obtain ⟨c, rfl⟩ := hP
      refine ⟨c ++ [⟨a, i, ch⟩], ?_⟩
      rw [M.prodSet_snoc]
    have hsub := fun i => ih i _ (hPi i)
    choose qs hqs hrun using hsub
    obtain ⟨t, x, hx⟩ := hsr.2 P (.node a fun i => (qs i).1.2) hP
    let q : SepState A Q k := ⟨(P, t), (hsr.1 _ _ _ _ hx).1⟩
    have hreach : ∀ j, M.reach (qs j).1.2 = M.reach (ch j) :=
      fun j => sepAuto_run_reach hsr (hrun j).some
    have htr : (M.sepAuto pol k sr).trans a qs q = true := by
      refine (M.sepAuto_trans pol k sr).2 ⟨fun i => ?_, x, hx⟩
      rw [hqs i]
      congr 1
      funext j
      exact (hreach j).symm
    exact ⟨q, rfl, ⟨Run.node qs q htr fun i => (hrun i).some⟩⟩

omit [IsOrderedAddMonoid G] [LetterEnum A] in
/-- **Lemma 13 (uniqueness).** Two runs of `A_sep` over the same term reaching states with the
same `P` component are equal. This holds for every representative map, canonical or not. -/
theorem lemma13_unique_run (hsr : M.IsRepMap pol k sr) (s : Term A) (q₁ q₂ : SepState A Q k)
    (r₁ : (M.sepAuto pol k sr).Run s q₁) (r₂ : (M.sepAuto pol k sr).Run s q₂)
    (h : q₁.1.1 = q₂.1.1) : (⟨q₁, r₁⟩ : Σ q, (M.sepAuto pol k sr).Run s q) = ⟨q₂, r₂⟩ := by
  refine Run.sigma_eq_of_key _ (fun q => q.1.1)
    (fun a ch P i => M.prodStep a (fun j => M.reach (ch j)) P i) ?_ ?_ s q₁ q₂ r₁ r₂ h
  · intro a ch qs q htr sub i
    rw [((M.sepAuto_trans pol k sr).1 htr).1 i]
    congr 1
    funext j
    exact sepAuto_run_reach hsr (sub j)
  · intro a ch qs q₁ q₂ h₁ h₂ _ hk
    obtain ⟨-, x₁, hx₁⟩ := (M.sepAuto_trans pol k sr).1 h₁
    obtain ⟨-, x₂, hx₂⟩ := (M.sepAuto_trans pol k sr).1 h₂
    rw [hk, hx₂, Option.some.injEq, Prod.mk.injEq] at hx₁
    exact Subtype.ext (Prod.ext hk hx₁.1.symm)

omit [IsOrderedAddMonoid G] [LetterEnum A] in
/-- **`A_sep` is unambiguous.** -/
theorem sepAuto_unambiguous (hsr : M.IsRepMap pol k sr) : (M.sepAuto pol k sr).Unambiguous := by
  intro s q q' r r' hf hf'
  refine lemma13_unique_run hsr s q q' r r' ?_
  rw [((M.sepAuto_final pol k sr).1 hf).1, ((M.sepAuto_final pol k sr).1 hf').1]

omit [LetterEnum A] in
/-- **Lemma 14.** If `ρ` is a run of `A_sep` over `s` to `(P, t)`, then `t` refines `s` for
`P` with shift `weight(ρ)`. -/
theorem lemma14_refines (hsr : M.IsRepMap pol k sr) (hpol : M.PolResp pol) :
    ∀ {s : Term A} {q : SepState A Q k} (r : (M.sepAuto pol k sr).Run s q),
      M.Refines pol q.1.1 s q.1.2 r.weight
  | _, _, .node (a := a) (ch := ch) qs q htr sub => by
    obtain ⟨hP, x, hx⟩ := (M.sepAuto_trans pol k sr).1 htr
    have hch : ∀ i, M.Refines pol (M.prodStep a (fun j => M.reach (qs j).1.2) q.1.1 i)
        (ch i) (qs i).1.2 (sub i).weight := fun i => hP i ▸ lemma14_refines hsr hpol (sub i)
    have h8 := M.lemma8_refines_node pol hpol (ts := fun i => (qs i).1.2) hch
    have h2 := refines_trans h8 (hsr.1 _ _ _ _ hx).2
    rw [Run.weight_node, M.sepAuto_wt pol k sr hx, add_comm]
    exact h2

/-- **Lemma 15 (correctness).** For every term `s`: `⟦A_max⟧(s) ≤ ⟦A_sep⟧(s)` (both `-∞` when
undefined), `⟦A_sep⟧(s) ≤ ⟦A_min⟧(s)` (whenever both are defined), and `⟦A_sep⟧(s)` is
defined exactly when `⟦A_max⟧(s)` is. -/
theorem lemma15_correct (hsr : M.IsRepMap pol k sr) (hpol : M.PolResp pol)
    (hsep : M.PolSep pol) (s : Term A) :
    OptLeBot (M.semMaxPol pol s) ((M.sepAuto pol k sr).semMax s) ∧
      OptLe ((M.sepAuto pol k sr).semMax s) (M.semMinPol pol s) ∧
      (((M.sepAuto pol k sr).semMax s).isSome ↔ (M.semMaxPol pol s).isSome) := by
  set S := M.sepAuto pol k sr
  obtain ⟨q, hqP, ⟨r⟩⟩ := lemma13_exists_run hsr s M.finals M.finals_productive
  set W := r.weight
  set t := q.1.2
  have hRef : M.Refines pol M.finals s t W := hqP ▸ lemma14_refines hsr hpol r
  have hreach : M.reach t = M.reach s := sepAuto_run_reach hsr r
  have hrun : (q, W) ∈ S.runSet s := (S.mem_runSet_iff_run s q W).2 ⟨r, rfl⟩
  -- every accepting weight of `A_sep` on `s` comes from the run `r`
  have hacc : ∀ v, v ∈ S.accSet s ↔ S.final q = true ∧ v = W + S.fwt q := by
    intro v
    rw [mem_accSet]
    constructor
    · rintro ⟨q', w', h', hf', rfl⟩
      obtain ⟨r', rfl⟩ := (S.mem_runSet_iff_run s q' w').1 h'
      have e := lemma13_unique_run hsr s q' q r' r
        (by rw [((M.sepAuto_final pol k sr).1 hf').1, hqP])
      cases e
      exact ⟨hf', rfl⟩
    · rintro ⟨hf, rfl⟩
      exact ⟨q, W, hrun, hf, rfl⟩
  have hsem : ∀ v, S.semMax s = some v ↔ S.final q = true ∧ v = W + S.fwt q := by
    intro v
    rw [semMax_eq_some]
    constructor
    · rintro ⟨hv, -⟩
      exact (hacc v).1 hv
    · rintro ⟨hf, rfl⟩
      refine ⟨(hacc _).2 ⟨hf, rfl⟩, fun u hu => ?_⟩
      rw [((hacc u).1 hu).2]
  have hfinal : S.final q = true ↔ ∃ r ∈ M.reach s, M.final r = true ∧ pol r = true := by
    rw [M.sepAuto_final pol k sr, ← hreach]
    exact ⟨fun h => h.2, fun h => ⟨hqP, h⟩⟩
  -- `fwt q = ⟦A_max⟧(t)` when `q` is final
  have hfwt : S.final q = true → ∃ m, M.semMaxPol pol t = some m ∧ S.fwt q = m := by
    intro hf
    obtain ⟨r', hr', hf', hp'⟩ := (hfinal.1 hf)
    obtain ⟨w', h'⟩ := M.mem_reach.1 (hreach ▸ hr')
    obtain ⟨m, hm, -⟩ := M.semMaxPol_of_run pol h' hf' hp'
    exact ⟨m, hm, by simp [S, sepAuto, t, hm]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨p, w, hw, hf, hp, rfl⟩ := M.run_of_semMaxPol pol ha
    have hfq : S.final q = true := hfinal.2 ⟨p, M.mem_reach.2 ⟨w, hw⟩, hf, hp⟩
    obtain ⟨m, hm, hfm⟩ := hfwt hfq
    refine ⟨W + S.fwt q, (hsem _).2 ⟨hfq, rfl⟩, ?_⟩
    obtain ⟨w', h', le⟩ := hRef.max_run hw (M.mem_finals.2 hf) hp
    obtain ⟨m', hm', hle⟩ := M.semMaxPol_of_run pol h' hf hp
    rw [hm] at hm'
    cases hm'
    rw [hfm]
    calc w + M.fwt p ≤ w' + W + M.fwt p := add_le_add_left le _
      _ = W + (w' + M.fwt p) := by rw [add_comm w' W, add_assoc]
      _ ≤ W + m := add_le_add_right hle W
  · intro v b hv hb
    obtain ⟨hfq, rfl⟩ := (hsem v).1 hv
    obtain ⟨m, hm, hfm⟩ := hfwt hfq
    obtain ⟨p₁, w₁, h₁, hf₁, hp₁, rfl⟩ := M.run_of_semMaxPol pol hm
    obtain ⟨q₂, w₂, h₂, hf₂, hp₂, rfl⟩ := M.run_of_semMinPol pol hb
    obtain ⟨w₂', h₂', le⟩ := hRef.min_run h₂ (M.mem_finals.2 hf₂) hp₂
    have hs := hsep t p₁ q₂ w₁ w₂' h₁ h₂' hf₁ hf₂ hp₁ hp₂
    rw [hfm]
    calc W + (w₁ + M.fwt p₁) ≤ W + (w₂' + M.fwt q₂) := add_le_add_right hs W
      _ = w₂' + W + M.fwt q₂ := by rw [add_comm w₂' W, add_assoc]
      _ ≤ w₂ + M.fwt q₂ := add_le_add_left le _
  · rw [M.semMaxPol_isSome pol]
    constructor
    · intro h
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
      exact hfinal.1 ((hsem v).1 hv).1
    · intro h
      exact Option.isSome_iff_exists.2 ⟨_, (hsem _).2 ⟨hfinal.2 h, rfl⟩⟩

omit [IsOrderedAddMonoid G] in
/-- **Negative control for Lemma 13.** The paper asserts that on every input term there is an
accepting run of `A_sep`. In fact, when no final max state is reachable in `s`, `A_sep` has no
accepting run over `s` (although it has a unique run to a state `(F, t)`). -/
theorem sepAuto_no_accepting_run (hsr : M.IsRepMap pol k sr) {s : Term A}
    (hs : ¬ ∃ r ∈ M.reach s, M.final r = true ∧ pol r = true) :
    (M.sepAuto pol k sr).accSet s = ∅ ∧
      ∃ q : SepState A Q k, q.1.1 = M.finals ∧ Nonempty ((M.sepAuto pol k sr).Run s q) := by
  refine ⟨?_, lemma13_exists_run hsr s M.finals M.finals_productive⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨q, w, h, hf, -⟩ := (mem_accSet _).1 hv
  obtain ⟨r, rfl⟩ := ((M.sepAuto pol k sr).mem_runSet_iff_run s q w).1 h
  obtain ⟨-, r', hr', hf', hp'⟩ := (M.sepAuto_final pol k sr).1 hf
  exact hs ⟨r', sepAuto_run_reach hsr r ▸ hr', hf', hp'⟩

omit [DecidableEq Q] in
/-- **Exact state count.** `A_sep` has exactly `2^|Q| · termCount A k` states. -/
theorem card_sepState [Fintype A] (k : ℕ) :
    Fintype.card (SepState A Q k) = 2 ^ Fintype.card Q * termCount A k := by
  rw [← card_bounded_subtype k, ← Fintype.card_finset, ← Fintype.card_prod]
  refine Fintype.card_congr
    { toFun := fun x => (x.1.1, ⟨x.1.2, x.2⟩)
      invFun := fun y => ⟨(y.1, y.2.1), y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Sep

end TreeAuto

/-! ## Section 4: Theorem 2 for a max-plus and a min-plus automaton -/

section Main

open TreeAuto

variable {G A Qx Qn : Type} [RankedAlphabet A] [DecidableEq A] [LetterEnum A]
variable [Fintype Qx] [DecidableEq Qx] [Fintype Qn] [DecidableEq Qn] [Fintype (Qx ⊕ Qn)]
variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
variable (Mx : TreeAuto G A Qx) (Mn : TreeAuto G A Qn)

omit [DecidableEq A] [LetterEnum A] [IsOrderedAddMonoid G] [Fintype Qn] in
/-- The max part of the union has the semantics of `A_max`. -/
theorem union_semMaxPol (t : Term A) :
    (union Mx Mn).semMaxPol Sum.isLeft t = Mx.semMax t := by
  have e : ((union Mx Mn).restrictFinal Sum.isLeft).accSet t = Mx.accSet t := by
    ext v
    rw [mem_accSet_restrict, mem_accSet]
    constructor
    · rintro ⟨q, w, h, hf, hp, rfl⟩
      cases q with
      | inl q => exact ⟨q, w, (mem_runSet_union_inl Mx Mn t q w).1 h, hf, rfl⟩
      | inr q => exact absurd hp (by simp)
    · rintro ⟨q, w, h, hf, rfl⟩
      exact ⟨.inl q, w, (mem_runSet_union_inl Mx Mn t q w).2 h, hf, rfl, rfl⟩
  unfold semMaxPol semMax
  simp only [e]

omit [DecidableEq A] [LetterEnum A] [IsOrderedAddMonoid G] [Fintype Qx] in
/-- The min part of the union has the semantics of `A_min`. -/
theorem union_semMinPol (t : Term A) :
    (union Mx Mn).semMinPol Sum.isLeft t = Mn.semMin t := by
  have e : ((union Mx Mn).restrictFinal fun q => !q.isLeft).accSet t = Mn.accSet t := by
    ext v
    rw [mem_accSet_restrict, mem_accSet]
    constructor
    · rintro ⟨q, w, h, hf, hp, rfl⟩
      cases q with
      | inl q => exact absurd hp (by simp)
      | inr q => exact ⟨q, w, (mem_runSet_union_inr Mx Mn t q w).1 h, hf, rfl⟩
    · rintro ⟨q, w, h, hf, rfl⟩
      exact ⟨.inr q, w, (mem_runSet_union_inr Mx Mn t q w).2 h, hf, rfl, rfl⟩
  unfold semMinPol semMin
  simp only [e]

omit [DecidableEq A] [LetterEnum A] [IsOrderedAddMonoid G] [Fintype Qx] [DecidableEq Qx]
  [Fintype Qn] [DecidableEq Qn] [Fintype (Qx ⊕ Qn)] [AddCommGroup G] [LinearOrder G] in
/-- The union respects polarity. -/
theorem union_polResp : (union Mx Mn).PolResp Sum.isLeft :=
  fun _ _ _ h i => union_trans_isLeft Mx Mn h i

omit [DecidableEq A] [LetterEnum A] [IsOrderedAddMonoid G] in
/-- `⟦A_max⟧ ≤ ⟦A_min⟧` gives the polarized separation hypothesis for the union. -/
theorem union_polSep (h : ∀ t, OptLe (Mx.semMax t) (Mn.semMin t)) :
    (union Mx Mn).PolSep Sum.isLeft := by
  intro t p q w₁ w₂ h₁ h₂ hf₁ hf₂ hp hq
  cases p with
  | inr p => exact absurd hp (by simp)
  | inl p =>
  cases q with
  | inl q => exact absurd hq (by simp)
  | inr q =>
  have r₁ := (mem_runSet_union_inl Mx Mn t p w₁).1 h₁
  have r₂ := (mem_runSet_union_inr Mx Mn t q w₂).1 h₂
  have m₁ : w₁ + Mx.fwt p ∈ Mx.accSet t := Mx.mem_accSet.2 ⟨p, w₁, r₁, hf₁, rfl⟩
  have m₂ : w₂ + Mn.fwt q ∈ Mn.accSet t := Mn.mem_accSet.2 ⟨q, w₂, r₂, hf₂, rfl⟩
  have hx : Mx.semMax t = some ((Mx.accSet t).max' ⟨_, m₁⟩) :=
    (semMax_eq_some _).2 ⟨Finset.max'_mem _ _, fun u hu => Finset.le_max' _ u hu⟩
  have hn : Mn.semMin t = some ((Mn.accSet t).min' ⟨_, m₂⟩) :=
    (semMin_eq_some _).2 ⟨Finset.min'_mem _ _, fun u hu => Finset.min'_le _ u hu⟩
  exact (Finset.le_max' _ _ m₁).trans ((h t _ _ hx hn).trans (Finset.min'_le _ _ m₂))

/-- **The separator** for `A_max` and `A_min`, as an explicit computable automaton:
`A_sep` built from the union, the polarity `Sum.isLeft`, the pumping bound
`pumpK (Qx ⊕ Qn)`, and the search-based representative map. -/
def separator : TreeAuto G A (SepState A (Qx ⊕ Qn) (pumpK (Qx ⊕ Qn))) :=
  (union Mx Mn).sepAuto Sum.isLeft (pumpK (Qx ⊕ Qn))
    ((union Mx Mn).srSearch Sum.isLeft (pumpK (Qx ⊕ Qn)))

/-- **Theorem 2 (separation for tropical tree automata).** Let `A_max` be a max-plus and
`A_min` a min-plus tree automaton over an Archimedean linearly ordered abelian group with
`⟦A_max⟧ ≤ ⟦A_min⟧` (wherever both are defined). Then `separator A_max A_min` is an
unambiguous tropical automaton (its max-plus and min-plus semantics agree) such that
`⟦A_max⟧ ≤ ⟦A_sep⟧ ≤ ⟦A_min⟧`, and `⟦A_sep⟧` has the same support as `⟦A_max⟧`. -/
theorem theorem2_separator [IsArchimedeanOrderedAddGroup G]
    (h : ∀ t, OptLe (Mx.semMax t) (Mn.semMin t)) :
    (separator Mx Mn).Unambiguous ∧ ∀ t : Term A,
      OptLeBot (Mx.semMax t) ((separator Mx Mn).semMax t) ∧
      OptLe ((separator Mx Mn).semMax t) (Mn.semMin t) ∧
      (separator Mx Mn).semMax t = (separator Mx Mn).semMin t ∧
      (((separator Mx Mn).semMax t).isSome ↔ (Mx.semMax t).isSome) := by
  have hpol := union_polResp Mx Mn
  have hsep := union_polSep Mx Mn h
  have hsr := (union Mx Mn).srSearch_isRepMap Sum.isLeft hpol hsep
  have hun : (separator Mx Mn).Unambiguous := sepAuto_unambiguous hsr
  refine ⟨hun, fun t => ?_⟩
  obtain ⟨h1, h2, h3⟩ := lemma15_correct hsr hpol hsep t
  rw [union_semMaxPol] at h1 h3
  rw [union_semMinPol] at h2
  exact ⟨h1, h2, hun.semMax_eq_semMin t, h3⟩

omit [Fintype (Qx ⊕ Qn)] in
/-- **Theorem 2, existential form**, with no assumption on the state types beyond finiteness:
there is an unambiguous tropical automaton separating `⟦A_max⟧ ≤ ⟦A_min⟧`. -/
theorem theorem2_exists [IsArchimedeanOrderedAddGroup G]
    (h : ∀ t, OptLe (Mx.semMax t) (Mn.semMin t)) :
    ∃ (Qs : Type) (_ : Fintype Qs) (_ : DecidableEq Qs) (As : TreeAuto G A Qs),
      As.Unambiguous ∧ ∀ t : Term A,
        OptLeBot (Mx.semMax t) (As.semMax t) ∧ OptLe (As.semMax t) (Mn.semMin t) ∧
        As.semMax t = As.semMin t ∧ ((As.semMax t).isSome ↔ (Mx.semMax t).isSome) := by
  let _i : Fintype (Qx ⊕ Qn) := fintypeSum
  exact ⟨_, inferInstance, inferInstance, separator Mx Mn, theorem2_separator Mx Mn h⟩

omit [Fintype (Qx ⊕ Qn)] in
/-- **Theorem 1 (Lombardy–Mairesse, for trees).** A function computed both by a max-plus and
by a min-plus tree automaton (with the same support) is computed by an unambiguous tropical
automaton. Words are the special case of unary letters plus one constant. -/
theorem theorem1_lombardy_mairesse [IsArchimedeanOrderedAddGroup G]
    (h : ∀ t, Mx.semMax t = Mn.semMin t) :
    ∃ (Qs : Type) (_ : Fintype Qs) (_ : DecidableEq Qs) (As : TreeAuto G A Qs),
      As.Unambiguous ∧ ∀ t, As.semMax t = Mx.semMax t := by
  have hle : ∀ t, OptLe (Mx.semMax t) (Mn.semMin t) := by
    intro t a b ha hb
    rw [h t, hb] at ha
    cases ha
    exact le_rfl
  obtain ⟨Qs, i1, i2, As, hun, hs⟩ := theorem2_exists Mx Mn hle
  refine ⟨Qs, i1, i2, As, hun, fun t => ?_⟩
  obtain ⟨h1, h2, -, h4⟩ := hs t
  cases hx : Mx.semMax t with
  | none =>
    cases hA : As.semMax t with
    | none => rfl
    | some v =>
      have := h4.1 (by rw [hA]; rfl)
      rw [hx] at this
      exact absurd this (by simp)
  | some a =>
    obtain ⟨b, hb, hab⟩ := h1 a hx
    have hba := h2 b a hb (by rw [← h t, hx])
    rw [hb, le_antisymm hba hab]

end Main

/-! ## Section 5: Negative controls and the state-count bound -/

section Controls

open TreeAuto

/-- A one-letter alphabet with a single constant `c`: there are no non-trivial contexts. -/
inductive ConstAlpha : Type where
  -- The constant.
  | c
  deriving DecidableEq

instance : RankedAlphabet ConstAlpha := ⟨fun _ => 0⟩

/-- An automaton over `ConstAlpha`: the constant reaches state `false`, and only `true` is
final. -/
def constAuto : TreeAuto ℤ ConstAlpha Bool where
  trans _ _ q := !q
  wt _ _ _ := 0
  final q := q
  fwt _ := 0

/-- The only term over `ConstAlpha`. -/
def leafC : Term ConstAlpha := .node .c fun i => i.elim0

/-- **Negative control for Lemma 11.** A reachable set need not be productive: `{false}` is
reachable but not productive in `constAuto`, so Lemma 11's quantification over
`P₀ ∈ Reachable` gives no context `d` with `Prod(d) = P₀`. Moreover the productive set
`{true}` contains a state with no run over the leaf, so an "optimal run to every `p ∈ P₀`"
need not exist; only states of `P₀ ∩ Reach(s)` can be used. -/
theorem reachable_not_productive :
    constAuto.IsReachable {false} ∧ ¬ constAuto.IsProductive {false} ∧
      constAuto.IsProductive {true} ∧ ∀ w, (true, w) ∉ constAuto.runSet leafC := by
  have hctx : ∀ c : Ctx ConstAlpha, c = [] := by
    intro c
    cases c with
    | nil => rfl
    | cons e _ => exact e.i.elim0
  have hprod : ∀ c : Ctx ConstAlpha, constAuto.prodSet c = {true} := by
    intro c
    rw [hctx c, prodSet_nil]
    ext q
    cases q <;> decide
  have hrun : ∀ q w, (q, w) ∈ constAuto.runSet leafC ↔ q = false ∧ w = 0 := by
    intro q w
    rw [leafC, mem_runSet_node]
    constructor
    · rintro ⟨qs, ws, -, ht, rfl⟩
      refine ⟨by simpa [constAuto] using ht, ?_⟩
      simp only [constAuto, zero_add]
      exact Finset.sum_eq_zero fun i _ => i.elim0
    · rintro ⟨rfl, rfl⟩
      exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, rfl,
        by simp only [constAuto, zero_add]; exact (Finset.sum_eq_zero fun i _ => i.elim0).symm⟩
  refine ⟨⟨leafC, ?_⟩, ?_, ⟨[], hprod []⟩, fun w h => by simpa using (hrun true w).1 h⟩
  · ext q
    rw [mem_reach]
    simp only [hrun, exists_eq_right, Finset.mem_singleton]
  · rintro ⟨c, hc⟩
    rw [hprod c] at hc
    exact absurd (Finset.singleton_inj.1 hc) (by decide)

/-- A max-plus automaton with no final states: `L(A_max) = ∅`. -/
def emptyMax : TreeAuto ℤ ConstAlpha Unit where
  trans _ _ _ := true
  wt _ _ _ := 0
  final _ := false
  fwt _ := 0

/-- A min-plus automaton accepting every term with weight `0`. -/
def fullMin : TreeAuto ℤ ConstAlpha Unit where
  trans _ _ _ := true
  wt _ _ _ := 0
  final _ := true
  fwt _ := 0

/-- **Negative control for the final states of `A_sep` (Section 3.4).** With
`L(A_max) = ∅ ⊊ L(A_min)` the hypothesis `⟦A_max⟧ ≤ ⟦A_min⟧` holds, the leaf is accepted by
`A_min`, so the paper's final-state condition `Reach(t) ∩ F ≠ ∅` holds for the state of the
leaf; but the paper's final weight `⟦A_max⟧(t)` is undefined for every term `t`. The repaired
condition (a final **max** state in `Reach(t)`) avoids this. -/
theorem paper_final_weight_undefined :
    (∀ t, OptLe (emptyMax.semMax t) (fullMin.semMin t)) ∧
      (∀ t, emptyMax.semMax t = none) ∧ fullMin.semMin leafC = some 0 := by
  have hnone : ∀ t, emptyMax.semMax t = none := by
    intro t
    unfold semMax
    split_ifs with hne
    · obtain ⟨v, hv⟩ := hne
      obtain ⟨_, _, _, hf, _⟩ := emptyMax.mem_accSet.1 hv
      exact absurd hf (by simp [emptyMax])
    · rfl
  refine ⟨fun t a b ha _ => (by rw [hnone t] at ha; cases ha), hnone, ?_⟩
  have hrun : ((), (0 : ℤ)) ∈ fullMin.runSet leafC :=
    fullMin.mem_runSet_node.2 ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, rfl,
      by simp only [fullMin, zero_add]; exact (Finset.sum_eq_zero fun i _ => i.elim0).symm⟩
  have hmem : (0 : ℤ) ∈ fullMin.accSet leafC :=
    fullMin.mem_accSet.2 ⟨(), 0, hrun, rfl, by simp [fullMin]⟩
  refine (semMin_eq_some _).2 ⟨hmem, fun u hu => ?_⟩
  obtain ⟨q, w, h, -, rfl⟩ := fullMin.mem_accSet.1 hu
  rw [leafC, mem_runSet_node] at h
  obtain ⟨qs, ws, -, -, rfl⟩ := h
  simp only [fullMin, zero_add, add_zero]
  exact le_of_eq (Finset.sum_eq_zero fun i _ => i.elim0).symm

instance : Fintype UnaryAlpha :=
  ⟨{.e, .a}, fun x => by cases x <;> simp⟩

/-- Over the word alphabet `{e, a}` there are exactly `k + 1` terms of height at most `k`. -/
theorem termCount_unary : ∀ k : ℕ, termCount UnaryAlpha k = k + 1
  | 0 => rfl
  | k + 1 => by
    rw [termCount, termCount_unary k]
    change (k + 1) ^ 0 + ((k + 1) ^ 1 + 0) = k + 1 + 1
    rw [pow_zero, pow_one]
    omega

/-- **Falsification of `|Terms_{≤ k}| ≤ a^(c^k)` for words** (`a = 2` letters, maximal rank
`c = 1`): for every `k ≥ 2` there are `k + 1 > 2 = a^(c^k)` terms of height at most `k`. -/
theorem termCount_unary_gt (k : ℕ) (hk : 2 ≤ k) : 2 ^ (1 ^ k) < termCount UnaryAlpha k := by
  rw [termCount_unary, Nat.one_pow]
  omega

/-- A binary alphabet: two constants and two binary letters. -/
inductive BinAlpha : Type where
  -- A constant.
  | c₀
  -- A constant.
  | c₁
  -- A binary letter.
  | f₀
  -- A binary letter.
  | f₁
  deriving DecidableEq

instance : RankedAlphabet BinAlpha := ⟨fun | .c₀ => 0 | .c₁ => 0 | .f₀ => 2 | .f₁ => 2⟩

instance : Fintype BinAlpha :=
  ⟨{.c₀, .c₁, .f₀, .f₁}, fun x => by cases x <;> simp⟩

/-- **Falsification of `|Terms_{≤ k}| ≤ a^(c^k)` for binary trees** (`a = 4`, `c = 2`,
`k = 3`): there are `81610` terms of height at most `3`, more than `4^(2^3) = 65536`. -/
theorem termCount_bin_three : termCount BinAlpha 3 = 81610 ∧ 4 ^ (2 ^ 3) < termCount BinAlpha 3 :=
  by decide

end Controls

end PNP.ColcombetL20
