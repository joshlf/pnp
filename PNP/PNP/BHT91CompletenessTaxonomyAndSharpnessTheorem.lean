/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BHT91DisjunctiveCompletenessHierarchyCore

/-!
# Buhrman–Homer–Torenvliet (1991) Completeness Taxonomy, `P ≠ NP` Bridge, and Sharpness

This module assembles the full nondeterministic exponential-time completeness taxonomy of
Harry Buhrman, Steven Homer, and Leen Torenvliet (1991), *"Completeness for nondeterministic
complexity classes"*, *Mathematical Systems Theory* **24**(3):179–200
(`doi:10.1007/bf02090397`), together with the direct `P` vs `NP` consequence, structural sharpness
theorems, and executable `decide` witnesses.

## Main Results

1. **Full `NEXP` and `NE` Completeness Taxonomies
   (`bht91_nexp_completeness_taxonomy`, `bht91_ne_completeness_taxonomy`):**
   - `1-tt`-completeness, `1-d`-completeness, and `m`-completeness coincide on both `InNEXP` and
     `InNE`.
   - `2-d`-completeness strictly extends `1-tt`-completeness (and hence `m`-completeness) on both
     `InNEXP` and `InNE`.
   - For every `k ≥ 1`, `(k + 1)`-disjunctive completeness strictly extends `k`-disjunctive
     completeness on both `InNEXP` and `InNE`.
   - Polynomial-time Turing completeness strictly extends many-one completeness on both `InNEXP`
     and `InNE`.
2. **Direct `P ≠ NP` Consequence (`bht91_np_completeness_sep_implies_P_ne_NP`):**
   If `P = NP`, then every nontrivial language `A ∈ InNP` is already `≤_m^p`-complete for `InNP`.
   Consequently, separating `≤_T^p`-completeness, `≤_{tt}^p`-completeness, `≤_{2-d}^p`-completeness,
   or `≤_{1-tt}^p`-completeness from `≤_m^p`-completeness on any nontrivial language in `InNP`
   immediately implies `P ≠ NP`.
3. **Sharpness Theorems:**
   - **Nontriviality Sharpness (`bht91_nontriviality_sharpness`):** Both trivial sets `∅` and
     `{0, 1}*` are `≤_{1-tt}^p`-complete and `≤_T^p`-complete for `InP` (using zero oracle queries),
     yet neither is `≤_m^p`-complete for `InP`, showing that nontriviality is strictly necessary
     in the `P = NP` collapse theorem.
   - **Pigeonhole Tightness (`bht91_pigeonhole_tightness`):** While any query list of size at most
     `k` misses at least one of the `k + 1` tagged copies of `z`, a query list of size `k + 1` can
     simultaneously cover all `k + 1` tagged copies of `z`, breaking `(k + 1)`-disjunctive survival.
   - **Four-Operation `1-tt` Diagonalization Analysis (`selfRefDiagonalStep_forces_idBit`):**
     Models the four-entry `OneTTOp` diagonal step directly, explaining why `constFalse`,
     `constTrue`, and `negBit` each yield an immediate contradiction using only positive membership
     in `A ∈ InNEXP`, forcing `idBit` without any `NEXP = co-NEXP` assumption.
4. **Executable `decide` Witnesses:** Concrete verification of `(k + 1)`-copy pigeonhole survival
   for `k = 1, 2, 3`, tight `(k + 1)`-element kill sets for `k = 1, 2`, and the complete 16-entry
   four-operation `1-tt` self-referential truth table.
-/

namespace PNP.BHT91

/-! ## Section 1: Complete `NEXP` and `NE` Completeness Taxonomies -/

/-- Three-way collapse on `InNEXP`: `≤_{1-tt}^p`-completeness, `≤_{1-d}^p`-completeness, and
`≤_m^p`-completeness coincide for every language `A`. -/
theorem bht91_nexp_1tt_1d_manyOne_collapse (A : Lang) :
    (IsCompleteFor InNEXP PolyOneTTRed A ↔ IsCompleteFor InNEXP PolyManyOneRed A) ∧
    (IsCompleteFor InNEXP (PolyKDisjRed 1) A ↔ IsCompleteFor InNEXP PolyManyOneRed A) := by
  refine ⟨bht91_nexp_1tt_complete_iff_manyOne_complete A, ?_⟩
  constructor
  · intro h1d
    have h1tt : IsCompleteFor InNEXP PolyOneTTRed A :=
      ⟨h1d.1, fun L hL => polyKDisj1_to_oneTT (h1d.2 L hL)⟩
    exact (bht91_nexp_1tt_complete_iff_manyOne_complete A).mp h1tt
  · intro hm
    exact ⟨hm.1, fun L hL => polyManyOneRed_to_kDisj1 (hm.2 L hL)⟩

/-- Three-way collapse on `InNE`: `≤_{1-tt}^p`-completeness, `≤_{1-d}^p`-completeness, and
`≤_m^p`-completeness coincide for every language `A`. -/
theorem bht91_ne_1tt_1d_manyOne_collapse (A : Lang) :
    (IsCompleteFor InNE PolyOneTTRed A ↔ IsCompleteFor InNE PolyManyOneRed A) ∧
    (IsCompleteFor InNE (PolyKDisjRed 1) A ↔ IsCompleteFor InNE PolyManyOneRed A) := by
  refine ⟨bht91_ne_1tt_complete_iff_manyOne_complete A, ?_⟩
  constructor
  · intro h1d
    have h1tt : IsCompleteFor InNE PolyOneTTRed A :=
      ⟨h1d.1, fun L hL => polyKDisj1_to_oneTT (h1d.2 L hL)⟩
    exact (bht91_ne_1tt_complete_iff_manyOne_complete A).mp h1tt
  · intro hm
    exact ⟨hm.1, fun L hL => polyManyOneRed_to_kDisj1 (hm.2 L hL)⟩

/-- **Flagship Theorem (`bht91_nexp_completeness_taxonomy`):**
Packages the full Buhrman–Homer–Torenvliet (1991) completeness taxonomy for `InNEXP`:
1. `≤_{1-tt}^p`-completeness, `≤_{1-d}^p`-completeness, and `≤_m^p`-completeness coincide;
2. `≤_{2-d}^p`-completeness strictly extends `≤_{1-tt}^p`-completeness;
3. for every `k ≥ 1`, `≤_{(k+1)-d}^p`-completeness strictly extends `≤_{k-d}^p`-completeness;
4. `≤_T^p`-completeness strictly extends `≤_m^p`-completeness. -/
theorem bht91_nexp_completeness_taxonomy :
    (∀ A : Lang,
      (IsCompleteFor InNEXP PolyOneTTRed A ↔ IsCompleteFor InNEXP PolyManyOneRed A) ∧
      (IsCompleteFor InNEXP (PolyKDisjRed 1) A ↔ IsCompleteFor InNEXP PolyManyOneRed A)) ∧
    (∃ A : Lang,
      IsCompleteFor InNEXP (PolyKDisjRed 2) A ∧ ¬ IsCompleteFor InNEXP PolyOneTTRed A) ∧
    (∀ k : Nat, 1 ≤ k → ∃ A : Lang,
      IsCompleteFor InNEXP (PolyKDisjRed (k + 1)) A ∧ ¬ IsCompleteFor InNEXP (PolyKDisjRed k) A) ∧
    (∃ A : Lang,
      IsCompleteFor InNEXP PolyTuringRed A ∧ ¬ IsCompleteFor InNEXP PolyManyOneRed A) := by
  obtain ⟨A2, h2d, _, _, _, hT, hnot1tt, hnotm⟩ := bht91_nexp_manyOne_strict_lt_2disj
  exact ⟨bht91_nexp_1tt_1d_manyOne_collapse, ⟨A2, h2d, hnot1tt⟩, bht91_nexp_kp1_disj_not_k_disj,
    ⟨A2, hT, hnotm⟩⟩

/-- **Flagship Theorem (`bht91_ne_completeness_taxonomy`):**
Exact `InNE` analog of `bht91_nexp_completeness_taxonomy`, establishing the `1-tt = 1-d = m`
collapse, the `1-tt ⊊ 2-d` jump, the infinite strict `k-d ⊊ (k+1)-d` hierarchy, and the
`m ⊊ T` completeness separation on `InNE`. -/
theorem bht91_ne_completeness_taxonomy :
    (∀ A : Lang,
      (IsCompleteFor InNE PolyOneTTRed A ↔ IsCompleteFor InNE PolyManyOneRed A) ∧
      (IsCompleteFor InNE (PolyKDisjRed 1) A ↔ IsCompleteFor InNE PolyManyOneRed A)) ∧
    (∃ A : Lang,
      IsCompleteFor InNE (PolyKDisjRed 2) A ∧ ¬ IsCompleteFor InNE PolyOneTTRed A) ∧
    (∀ k : Nat, 1 ≤ k → ∃ A : Lang,
      IsCompleteFor InNE (PolyKDisjRed (k + 1)) A ∧ ¬ IsCompleteFor InNE (PolyKDisjRed k) A) ∧
    (∃ A : Lang,
      IsCompleteFor InNE PolyTuringRed A ∧ ¬ IsCompleteFor InNE PolyManyOneRed A) := by
  obtain ⟨A2, h2d, _, _, _, hT, hnot1tt, hnotm⟩ := bht91_ne_manyOne_strict_lt_2disj
  exact ⟨bht91_ne_1tt_1d_manyOne_collapse, ⟨A2, h2d, hnot1tt⟩, bht91_ne_kp1_disj_not_k_disj,
    ⟨A2, hT, hnotm⟩⟩

/-- Every `≤_{k-d}^p`-complete language for a class `C` is automatically `≤_{(k+1)-d}^p`-,
`≤_{k-tt}^p`-, `≤_d^p`-, `≤_{tt}^p`-, and `≤_T^p`-complete for `C`. -/
theorem isCompleteFor_kDisj_upward_closure {C : Lang → Prop} {k : Nat} {A : Lang}
    (h : IsCompleteFor C (PolyKDisjRed k) A) :
    IsCompleteFor C (PolyKDisjRed (k + 1)) A ∧
    IsCompleteFor C (PolyKBttRed k) A ∧
    IsCompleteFor C PolyDisjRed A ∧
    IsCompleteFor C PolyTTRed A ∧
    IsCompleteFor C PolyTuringRed A :=
  ⟨⟨h.1, fun L hL => polyKDisj_mono (Nat.le_succ k) (h.2 L hL)⟩,
   ⟨h.1, fun L hL => polyKDisj_to_kBtt (h.2 L hL)⟩,
   ⟨h.1, fun L hL => polyKDisj_to_disj (h.2 L hL)⟩,
   ⟨h.1, fun L hL => polyDisj_to_tt (polyKDisj_to_disj (h.2 L hL))⟩,
   ⟨h.1, fun L hL => polyTT_to_turing (polyDisj_to_tt (polyKDisj_to_disj (h.2 L hL)))⟩⟩

/-- Combined lattice ladder on `InNEXP`: pairs the complete upward reducibility inclusion chain
with the unconditional strict separations at every bounded disjunctive level `k ≥ 1`. -/
theorem bht91_nexp_reducibility_ladder :
    (∀ A B : Lang, PolyManyOneRed A B → PolyKDisjRed 1 A B) ∧
    (∀ A B : Lang, PolyKDisjRed 1 A B → PolyOneTTRed A B) ∧
    (∀ A B : Lang, PolyOneTTRed A B → PolyKBttRed 2 A B) ∧
    (∀ k : Nat, ∀ A B : Lang, PolyKDisjRed k A B → PolyKDisjRed (k + 1) A B) ∧
    (∀ k : Nat, ∀ A B : Lang, PolyKDisjRed k A B → PolyDisjRed A B) ∧
    (∀ A B : Lang, PolyDisjRed A B → PolyTTRed A B) ∧
    (∀ A B : Lang, PolyTTRed A B → PolyTuringRed A B) ∧
    (∀ k : Nat, 1 ≤ k → ∃ A : Lang,
      IsCompleteFor InNEXP (PolyKDisjRed (k + 1)) A ∧ ¬ IsCompleteFor InNEXP (PolyKDisjRed k) A) :=
  ⟨fun _ _ => polyManyOneRed_to_kDisj1,
   fun _ _ => polyKDisj1_to_oneTT,
   fun _ _ h => polyKBtt_mono (by decide : 1 ≤ 2) (polyOneTT_to_kBtt1 h),
   fun _ _ _ h => polyKDisj_mono (Nat.le_succ _) h,
   fun _ _ _ => polyKDisj_to_disj,
   fun _ _ => polyDisj_to_tt,
   fun _ _ => polyTT_to_turing,
   bht91_nexp_kp1_disj_not_k_disj⟩

/-! ## Section 2: `NP` Completeness Collapse and Direct `P ≠ NP` Consequence -/

/-- A language `A` is nontrivial (`∅ ⊊ A ⊊ {0, 1}*`) iff it rejects at least one word `w₀` and
accepts at least one word `w₁`. -/
def NontrivialLang (A : Lang) : Prop :=
  (∃ w₀ : Word, A w₀ = false) ∧ (∃ w₁ : Word, A w₁ = true)

/-- The empty language `∅ := fun _ => false`. -/
def emptyLang : Lang := fun _ => false

/-- The universal language `{0, 1}* := fun _ => true`. -/
def allWordsLang : Lang := fun _ => true

/-- `emptyLang` is not nontrivial. -/
theorem not_nontrivial_emptyLang : ¬ NontrivialLang emptyLang := by
  rintro ⟨_, ⟨w₁, hw₁⟩⟩; cases hw₁

/-- `allWordsLang` is not nontrivial. -/
theorem not_nontrivial_allWordsLang : ¬ NontrivialLang allWordsLang := by
  rintro ⟨⟨w₀, hw₀⟩, _⟩; cases hw₀

/-- Every language in `InP` many-one reduces to every nontrivial language `A`. -/
theorem inP_nontrivial_manyOne_red {L A : Lang} (hL : InP L) (hA : NontrivialLang A) :
    PolyManyOneRed L A := by
  obtain ⟨f, hf⟩ := hL
  obtain ⟨⟨w₀, hw₀⟩, ⟨w₁, hw₁⟩⟩ := hA
  refine ⟨PolyFn.ite f (PolyFn.const w₁) (PolyFn.const w₀), fun x => ?_⟩
  simp only [PolyFn.ite, PolyFn.const]
  rw [hf x]
  cases L x <;> simp [hw₀, hw₁]

/-- Every nontrivial language in `InP` is `≤_m^p`-complete for `InP`. -/
theorem inP_nontrivial_manyOne_complete {A : Lang} (hA : InP A) (hnt : NontrivialLang A) :
    IsCompleteFor InP PolyManyOneRed A :=
  ⟨hA, fun _ hL => inP_nontrivial_manyOne_red hL hnt⟩

/-- If `P = NP`, then every nontrivial language `A ∈ InNP` is already `≤_m^p`-complete for `InNP`. -/
theorem p_eq_np_implies_nontrivial_np_manyOne_complete
    (hPeqNP : ∀ L : Lang, InNP L → InP L) {A : Lang}
    (hA : InNP A) (hnt : NontrivialLang A) :
    IsCompleteFor InNP PolyManyOneRed A :=
  ⟨hA, fun L hL => inP_nontrivial_manyOne_red (hPeqNP L hL) hnt⟩

/-- Under `P = NP`, all polynomial-time completeness notions from `≤_m^p` through `≤_T^p`
collapse on every nontrivial language `A ∈ InNP`. -/
theorem p_eq_np_implies_np_completeness_collapse_on_nontrivial
    (hPeqNP : ∀ L : Lang, InNP L → InP L) {A : Lang}
    (hA : InNP A) (hnt : NontrivialLang A) :
    (IsCompleteFor InNP PolyTuringRed A ↔ IsCompleteFor InNP PolyManyOneRed A) ∧
    (IsCompleteFor InNP PolyTTRed A ↔ IsCompleteFor InNP PolyManyOneRed A) ∧
    (IsCompleteFor InNP (PolyKDisjRed 2) A ↔ IsCompleteFor InNP PolyManyOneRed A) ∧
    (IsCompleteFor InNP PolyOneTTRed A ↔ IsCompleteFor InNP PolyManyOneRed A) := by
  have hm : IsCompleteFor InNP PolyManyOneRed A :=
    p_eq_np_implies_nontrivial_np_manyOne_complete hPeqNP hA hnt
  have h1d : IsCompleteFor InNP (PolyKDisjRed 1) A :=
    ⟨hm.1, fun L hL => polyManyOneRed_to_kDisj1 (hm.2 L hL)⟩
  have h1tt : IsCompleteFor InNP PolyOneTTRed A :=
    ⟨hm.1, fun L hL => polyKDisj1_to_oneTT (h1d.2 L hL)⟩
  have hup := isCompleteFor_kDisj_upward_closure h1d
  exact ⟨⟨fun _ => hm, fun _ => hup.2.2.2.2⟩,
         ⟨fun _ => hm, fun _ => hup.2.2.2.1⟩,
         ⟨fun _ => hm, fun _ => hup.1⟩,
         ⟨fun _ => hm, fun _ => h1tt⟩⟩

/-- Existence of any nontrivial language `A ∈ InNP` that is not `≤_m^p`-complete for `InNP`
implies `P ≠ NP` (`∃ L, InNP L ∧ ¬ InP L`). -/
theorem nontrivial_np_not_manyOne_complete_implies_P_ne_NP {A : Lang}
    (hA : InNP A) (hnt : NontrivialLang A) (hnotm : ¬ IsCompleteFor InNP PolyManyOneRed A) :
    ∃ L : Lang, InNP L ∧ ¬ InP L := by
  by_contra hno
  have hPeqNP : ∀ L : Lang, InNP L → InP L := fun L hL => by
    by_contra hnotP
    exact hno ⟨L, hL, hnotP⟩
  exact hnotm (p_eq_np_implies_nontrivial_np_manyOne_complete hPeqNP hA hnt)

/-- **Flagship Theorem (`bht91_np_completeness_sep_implies_P_ne_NP`):**
Separating any of `≤_T^p`-, `≤_{tt}^p`-, `≤_{2-d}^p`-, or `≤_{1-tt}^p`-completeness from
`≤_m^p`-completeness on a nontrivial language in `InNP` immediately implies `P ≠ NP`. -/
theorem bht91_np_completeness_sep_implies_P_ne_NP :
    ((∃ A : Lang, NontrivialLang A ∧ IsCompleteFor InNP PolyTuringRed A ∧
        ¬ IsCompleteFor InNP PolyManyOneRed A) →
      ∃ L : Lang, InNP L ∧ ¬ InP L) ∧
    ((∃ A : Lang, NontrivialLang A ∧ IsCompleteFor InNP PolyTTRed A ∧
        ¬ IsCompleteFor InNP PolyManyOneRed A) →
      ∃ L : Lang, InNP L ∧ ¬ InP L) ∧
    ((∃ A : Lang, NontrivialLang A ∧ IsCompleteFor InNP (PolyKDisjRed 2) A ∧
        ¬ IsCompleteFor InNP PolyManyOneRed A) →
      ∃ L : Lang, InNP L ∧ ¬ InP L) ∧
    ((∃ A : Lang, NontrivialLang A ∧ IsCompleteFor InNP PolyOneTTRed A ∧
        ¬ IsCompleteFor InNP PolyManyOneRed A) →
      ∃ L : Lang, InNP L ∧ ¬ InP L) :=
  ⟨fun ⟨_, hnt, hT, hnotm⟩ => nontrivial_np_not_manyOne_complete_implies_P_ne_NP hT.1 hnt hnotm,
   fun ⟨_, hnt, htt, hnotm⟩ => nontrivial_np_not_manyOne_complete_implies_P_ne_NP htt.1 hnt hnotm,
   fun ⟨_, hnt, h2d, hnotm⟩ => nontrivial_np_not_manyOne_complete_implies_P_ne_NP h2d.1 hnt hnotm,
   fun ⟨_, hnt, h1tt, hnotm⟩ => nontrivial_np_not_manyOne_complete_implies_P_ne_NP h1tt.1 hnt hnotm⟩

/-- Every `≤_{1-tt}^p`-hard language for `InNEXP` (in particular every `≤_{1-tt}^p`-complete or
`≤_m^p`-complete language for `InNEXP`) is automatically nontrivial. -/
theorem oneTT_hard_inNEXP_nontrivial {A : Lang} (hA : IsHardFor InNEXP PolyOneTTRed A) :
    NontrivialLang A :=
  oneTT_hard_inNE_nontrivial (fun L hL => hA L (inNE_subset_inNEXP hL))

/-- Every `≤_m^p`-hard language for `InNEXP` is automatically nontrivial (since `emptyLang` and
`allWordsLang` both belong to `InNEXP`, forcing both a rejected and an accepted word). -/
theorem manyOne_hard_inNEXP_nontrivial {A : Lang} (hA : IsHardFor InNEXP PolyManyOneRed A) :
    NontrivialLang A :=
  oneTT_hard_inNEXP_nontrivial
    (fun L hL => polyKDisj1_to_oneTT (polyManyOneRed_to_kDisj1 (hA L hL)))

/-! ## Section 3: Sharpness and Structural Edge Cases -/

/-- `emptyLang ∈ InP`. -/
theorem emptyLang_inP : InP emptyLang :=
  ⟨PolyFn.const [false], fun _ => rfl⟩

/-- `allWordsLang ∈ InP`. -/
theorem allWordsLang_inP : InP allWordsLang :=
  ⟨PolyFn.const [true], fun _ => rfl⟩

/-- Every `L ∈ InP` is `≤_{1-tt}^p`-reducible to EVERY language `A` (even `emptyLang` or
`allWordsLang`) by choosing `op(x) ∈ {constTrue, constFalse}` and ignoring the oracle bit. -/
theorem inP_oneTT_red_any {L : Lang} (hL : InP L) (A : Lang) : PolyOneTTRed L A := by
  obtain ⟨f, hf⟩ := hL
  let opFn : PolyFn := PolyFn.ite f (PolyFn.const OneTTOp.constTrue.encode)
    (PolyFn.const OneTTOp.constFalse.encode)
  refine ⟨PolyFn.const [], opFn, fun x => ?_⟩
  simp only [opFn, PolyFn.ite, PolyFn.const]
  rw [hf x]
  cases L x <;> simp [OneTTOp.decode_encode, OneTTOp.apply]

/-- Every `L ∈ InP` is `≤_T^p`-reducible to EVERY language `A` using zero oracle queries
(running its oracle-free `InP` decider directly). -/
theorem inP_turing_red_any {L : Lang} (hL : InP L) (A : Lang) : PolyTuringRed L A := by
  obtain ⟨f, hf⟩ := hL
  refine ⟨f.prog, f.bound, f.closed, fun x => ?_⟩
  rcases f.sound x with ⟨r, hr, hv⟩
  exact ⟨f.fn x, ⟨r, (evalWP_oracleFree _ A emptyOracle f.prog [x] f.oracleFree).trans hr, hv⟩,
    hf x⟩

/-- `emptyLang` is `≤_{1-tt}^p`-complete and `≤_T^p`-complete for `InP`. -/
theorem emptyLang_oneTT_and_turing_complete_inP :
    IsCompleteFor InP PolyOneTTRed emptyLang ∧ IsCompleteFor InP PolyTuringRed emptyLang :=
  ⟨⟨emptyLang_inP, fun _ hL => inP_oneTT_red_any hL emptyLang⟩,
   ⟨emptyLang_inP, fun _ hL => inP_turing_red_any hL emptyLang⟩⟩

/-- `allWordsLang` is `≤_{1-tt}^p`-complete and `≤_T^p`-complete for `InP`. -/
theorem allWordsLang_oneTT_and_turing_complete_inP :
    IsCompleteFor InP PolyOneTTRed allWordsLang ∧ IsCompleteFor InP PolyTuringRed allWordsLang :=
  ⟨⟨allWordsLang_inP, fun _ hL => inP_oneTT_red_any hL allWordsLang⟩,
   ⟨allWordsLang_inP, fun _ hL => inP_turing_red_any hL allWordsLang⟩⟩

/-- `emptyLang` is NOT `≤_m^p`-complete (and not even `≤_{k-d}^p`-complete for any `k`) for `InP`,
because `allWordsLang ∈ InP` cannot reduce to `emptyLang` via positive disjunctions. -/
theorem emptyLang_not_manyOne_or_kDisj_complete_inP :
    ¬ IsCompleteFor InP PolyManyOneRed emptyLang ∧
    ∀ k : Nat, ¬ IsCompleteFor InP (PolyKDisjRed k) emptyLang := by
  refine ⟨fun hm => ?_, fun k hk => ?_⟩
  · obtain ⟨f, hf⟩ := hm.2 allWordsLang allWordsLang_inP
    have h := hf []
    simp [allWordsLang, emptyLang] at h
  · obtain ⟨q, _, hq⟩ := hk.2 allWordsLang allWordsLang_inP
    have h := hq []
    simp only [allWordsLang] at h
    have hfalse : (decodeWordList (q.fn [])).any emptyLang = false := by
      rw [List.any_eq_false]; intro w _; simp [emptyLang]
    rw [hfalse] at h; exact Bool.noConfusion h

/-- `allWordsLang` is NOT `≤_m^p`-complete for `InP`, because `emptyLang ∈ InP` cannot many-one
reduce to `allWordsLang`. -/
theorem allWordsLang_not_manyOne_complete_inP :
    ¬ IsCompleteFor InP PolyManyOneRed allWordsLang := by
  intro hm
  obtain ⟨f, hf⟩ := hm.2 emptyLang emptyLang_inP
  have h := hf []
  simp [emptyLang, allWordsLang] at h

/-- **Sharpness Theorem 1 (`bht91_nontriviality_sharpness`):**
Proves that the `NontrivialLang A` hypothesis in `bht91_np_completeness_sep_implies_P_ne_NP` and
`p_eq_np_implies_nontrivial_np_manyOne_complete` is strictly necessary: both trivial sets
`emptyLang` and `allWordsLang` belong to `InP` (hence to `InNP`) and are `≤_{1-tt}^p`-complete
and `≤_T^p`-complete for `InP`, yet neither is `≤_m^p`-complete for `InP`. -/
theorem bht91_nontriviality_sharpness :
    (IsCompleteFor InP PolyOneTTRed emptyLang ∧
      IsCompleteFor InP PolyTuringRed emptyLang ∧
      ¬ IsCompleteFor InP PolyManyOneRed emptyLang ∧
      ¬ NontrivialLang emptyLang) ∧
    (IsCompleteFor InP PolyOneTTRed allWordsLang ∧
      IsCompleteFor InP PolyTuringRed allWordsLang ∧
      ¬ IsCompleteFor InP PolyManyOneRed allWordsLang ∧
      ¬ NontrivialLang allWordsLang) :=
  ⟨⟨emptyLang_oneTT_and_turing_complete_inP.1, emptyLang_oneTT_and_turing_complete_inP.2,
    emptyLang_not_manyOne_or_kDisj_complete_inP.1, not_nontrivial_emptyLang⟩,
   ⟨allWordsLang_oneTT_and_turing_complete_inP.1, allWordsLang_oneTT_and_turing_complete_inP.2,
    allWordsLang_not_manyOne_complete_inP, not_nontrivial_allWordsLang⟩⟩

/-- The full list of all `k + 1` tagged copies of `z`: `[tagCopy k 0 z, …, tagCopy k k z]`. -/
def allTagCopies (k : Nat) (z : Word) : List Word :=
  (List.range (k + 1)).map (fun j => tagCopy k j z)

/-- `allTagCopies k z` has exact length `k + 1`. -/
@[simp] theorem allTagCopies_length (k : Nat) (z : Word) :
    (allTagCopies k z).length = k + 1 := by
  simp [allTagCopies]

/-- Every tagged copy `tagCopy k j z` (`j ≤ k`) belongs to `allTagCopies k z`. -/
theorem tagCopy_mem_allTagCopies {k j : Nat} (hj : j ≤ k) (z : Word) :
    tagCopy k j z ∈ allTagCopies k z := by
  simp only [allTagCopies, List.mem_map, List.mem_range]
  exact ⟨j, Nat.lt_succ_of_le hj, rfl⟩

/-- **Sharpness Theorem 2 (`bht91_pigeonhole_tightness`):**
Contrasts the `≤ k` survival guarantee (`exists_tagCopy_not_mem`) with exact `(k + 1)`-element
exhaustion: for every `k` and every word `z`, any kill set `F` of length `≤ k` leaves at least
one copy `tagCopy k j z ∉ F`, whereas `allTagCopies k z` has length `k + 1` and covers every
tagged copy `tagCopy k j z` (`j ≤ k`), wiping out all `k + 1` disjunctive witnesses at once. -/
theorem bht91_pigeonhole_tightness (k : Nat) (z : Word) :
    (∀ F : List Word, F.length ≤ k → ∃ j ≤ k, tagCopy k j z ∉ F) ∧
    (∃ F : List Word, F.length = k + 1 ∧ ¬ ∃ j ≤ k, tagCopy k j z ∉ F) := by
  refine ⟨fun F hF => exists_tagCopy_not_mem k z F hF,
    ⟨allTagCopies k z, allTagCopies_length k z, ?_⟩⟩
  rintro ⟨j, hj, hnot⟩
  exact hnot (tagCopy_mem_allTagCopies hj z)

/-- Finite 4-operation model of the BHT91 self-referential `1-tt` diagonal step:
given the oracle bit `aBit = A(q)` and target bit `lBit = L(x)`, returns the acceptance bit of
the auxiliary `NEXP` language `D` on `⟨i, x⟩` when reducer `i` outputs operation `op`.
Crucially, the `negBit` branch returns `aBit` positively (checkable in `NEXP` whenever `A ∈ NEXP`),
never requiring complementation of `A`. -/
def selfRefDiagonalStep (aBit lBit : Bool) : OneTTOp → Bool
  | .constFalse => true
  | .constTrue => false
  | .idBit => lBit
  | .negBit => aBit

/-- **Sharpness Theorem 3 (`selfRefDiagonalStep_forces_idBit`):**
If a `1-tt` reducer agrees with `selfRefDiagonalStep aBit lBit op` via `op.apply aBit`, then
`constFalse`, `constTrue`, and `negBit` are all impossible, forcing `op = .idBit` and `lBit = aBit`.
This captures the exact algebraic core of why `1-tt`-completeness collapses to `m`-completeness
for `InNEXP` without assuming `NEXP = co-NEXP`. -/
theorem selfRefDiagonalStep_forces_idBit (aBit lBit : Bool) (op : OneTTOp) :
    selfRefDiagonalStep aBit lBit op = op.apply aBit ↔ op = .idBit ∧ lBit = aBit := by
  cases op <;> cases aBit <;> cases lBit <;> decide

/-- Explicit case-by-case impossibility of the three non-identity `OneTTOp` values under
`selfRefDiagonalStep`. -/
theorem selfRefDiagonalStep_refutes_non_id (aBit lBit : Bool) :
    selfRefDiagonalStep aBit lBit .constFalse ≠ OneTTOp.constFalse.apply aBit ∧
    selfRefDiagonalStep aBit lBit .constTrue ≠ OneTTOp.constTrue.apply aBit ∧
    selfRefDiagonalStep aBit lBit .negBit ≠ OneTTOp.negBit.apply aBit := by
  cases aBit <;> cases lBit <;> decide

/-! ## Section 4: Executable `decide` Witnesses -/

/-- Concrete `decide` witness of `2`-copy survival (`k = 1`): against any 1-element kill list
`[tagCopy 1 0 [true]]`, copy `j = 1` survives. -/
theorem decide_witness_pigeonhole_k1 :
    let F : List Word := [tagCopy 1 0 [true]]
    F.length ≤ 1 ∧ tagCopy 1 1 [true] ∉ F ∧ untagCopy 1 (tagCopy 1 1 [true]) = some (1, [true]) := by
  decide

/-- Concrete `decide` witness of `3`-copy survival (`k = 2`): against the 2-element kill list
`[tagCopy 2 0 [false, true], tagCopy 2 2 [false, true]]`, copy `j = 1` survives. -/
theorem decide_witness_pigeonhole_k2 :
    let z : Word := [false, true]
    let F : List Word := [tagCopy 2 0 z, tagCopy 2 2 z]
    F.length ≤ 2 ∧ tagCopy 2 1 z ∉ F ∧ untagCopy 2 (tagCopy 2 1 z) = some (1, z) := by
  decide

/-- Concrete `decide` witness of `4`-copy survival (`k = 3`): against the 3-element kill list
covering indices `0, 1, 3`, copy `j = 2` survives. -/
theorem decide_witness_pigeonhole_k3 :
    let z : Word := [true, false, true]
    let F : List Word := [tagCopy 3 0 z, tagCopy 3 1 z, tagCopy 3 3 z]
    F.length ≤ 3 ∧ tagCopy 3 2 z ∉ F ∧ untagCopy 3 (tagCopy 3 2 z) = some (2, z) := by
  decide

/-- Concrete `decide` witness of tight exhaustion at `k = 1`: `allTagCopies 1 [true]` has length 2
and kills both tagged copies `j = 0` and `j = 1`. -/
theorem decide_witness_pigeonhole_tight_k1 :
    let z : Word := [true]
    (allTagCopies 1 z).length = 2 ∧
    tagCopy 1 0 z ∈ allTagCopies 1 z ∧
    tagCopy 1 1 z ∈ allTagCopies 1 z := by
  decide

/-- Concrete `decide` witness of tight exhaustion at `k = 2`: `allTagCopies 2 [false]` has length 3
and kills all three tagged copies `j = 0, 1, 2`. -/
theorem decide_witness_pigeonhole_tight_k2 :
    let z : Word := [false]
    (allTagCopies 2 z).length = 3 ∧
    tagCopy 2 0 z ∈ allTagCopies 2 z ∧
    tagCopy 2 1 z ∈ allTagCopies 2 z ∧
    tagCopy 2 2 z ∈ allTagCopies 2 z := by
  decide

/-- Exhaustive executable `decide` witness checking all 16 combinations of
`(aBit, lBit, op) ∈ Bool × Bool × OneTTOp`: `selfRefDiagonalStep` agrees with `op.apply aBit`
if and only if `op = .idBit` and `lBit = aBit`. -/
theorem decide_witness_oneTT_four_op_table :
    ([false, true].all fun aBit =>
      [false, true].all fun lBit =>
        [OneTTOp.constFalse, OneTTOp.constTrue, OneTTOp.idBit, OneTTOp.negBit].all fun op =>
          (selfRefDiagonalStep aBit lBit op == op.apply aBit) ==
            (op == OneTTOp.idBit && lBit == aBit)) = true := by
  decide

/-- Executable `decide` witness confirming the `OneTTOp` encoding round-trip on all 4 operations. -/
theorem decide_witness_oneTT_encode_decode :
    [OneTTOp.constFalse, OneTTOp.constTrue, OneTTOp.idBit, OneTTOp.negBit].all
      (fun op => OneTTOp.decode op.encode == op) = true := by
  decide

end PNP.BHT91
