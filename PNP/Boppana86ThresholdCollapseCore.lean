/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import PNP.Boppana86MonotoneDepthCircuitCore

/-!
# Boppana's Monotone Depth-Reduction, Switching Lemma, and Threshold Collapse Core

This module proves the core combinatorial lower-bound machinery for
Ravi B. Boppana, *"Threshold functions and bounded depth monotone circuits"*,
*Journal of Computer and System Sciences* 32(2):222–229 (1986),
`doi:10.1016/0022-0000(86)90027-9` (preliminary *STOC '84*, pp. 475–479,
`doi:10.1145/800057.808716`).

## Architecture of the Proof

1. **Exact Depth-2 Optimality (`Section 1`):**
   - `monDNF_thK_size_ge_choose`: every monotone DNF computing `Th_k^n` has at least
     `n.choose k` terms (exact!).
   - `monCNF_thK_size_ge_choose`: every monotone CNF computing `Th_k^n` (`1 ≤ k ≤ n`) has at
     least `n.choose (k - 1)` clauses (exact, giving `C(2k - 1, k)` for `MAJ_{2k - 1}`).
   - `two_pow_le_mul_choose_middle`: `2 ^ n ≤ (n + 1) * n.choose (n / 2)`.
2. **Hitting-Set Counting Lemma and Depth-3 Bottom-Width Lower Bound (`Section 2`):**
   - `card_kSubsets_hitsCNF_le`: any monotone `t`-CNF whose every hitting set has size `≥ k`
     accepts at most `t ^ k` inputs of Hamming weight `k`.
   - `depth3_widthT_maj_lb`: any disjunction of `S` monotone `t`-CNFs computing
     `MAJ_{2K + 1} = Th_{K + 1}^{2K + 1}` satisfies `2 ^ (K / (2 * t)) ≤ S`.
3. **Exact-Count Balanced Restriction Space (`Section 3`):**
   - `ResSpace N M a b`: restrictions on `Fin N` with exactly `M` free variables (`*`),
     `a` zeros, and `b` ones; exact cardinality `N.choose a * (N - a).choose b`.
   - `card_resSpace_step_mul`: exact factorial-ratio bound
     `|ResSpace N (M - s) (a + s) b| * (a + 1) ^ s ≤ |ResSpace N M a b| * M ^ s`.
   - `card_resSpace_avoid_oneVars_le` and `card_resSpace_avoid_zeroVars_le`: exact
     hypergeometric bottom-gate trimming bounds with factor `(4 / 5) ^ t`.
4. **Monotone Decision Trees and Exact-Count Balanced Switching Lemma (`Section 4`):**
   - `monotone_of_decTree_to_monDNF` and `monotone_of_decTree_to_monCNF`: every monotone
     function computed by a decision tree of depth `≤ s` has both a monotone `s`-DNF and a
     monotone `s`-CNF.
   - `monotone_cnf_switching_lemma` and `monotone_dnf_switching_lemma`: injective Razborov
     encoding on `ResSpace N M a b`, proving
     `(a + 1) ^ s * |Bad| ≤ (4 * t * M) ^ s * |ResSpace N M a b|`.
5. **Iterative Depth Collapse and Flagship Lower Bounds (`Sections 5–6`):**
   - `boppana86_monotone_depth_collapse`: trims depth-1 gates of any well-formed `MonDAG` of
     depth `≤ d`, runs `d - 3` exact-count balanced switching rounds preserving `MAJ_{2K + 1}`,
     and finishes via `depth3_widthT_maj_lb`.
   - `boppana86_maj_monDAG_nat_lb`, `boppana86_thK_monDAG_nat_lb`,
     `boppana86_thK_monDAG_exp_lb`, and `boppana86_maj_monDAG_exp_lb`: explicit unconditional
     `exp(Ω(k^{1/(d-1)}))` and `exp(Ω(n^{1/(d-1)}))` lower bounds for all `d ≥ 2`.
-/

namespace PNP.Boppana86

open Finset
open scoped Classical

/-! ## Section 1: Exact Depth-2 Monotone DNF and CNF Lower Bounds -/

/-- **Exact Depth-2 Monotone DNF Lower Bound for `Th_k^n`:**
Every monotone DNF computing `Th_k^n` has at least `n.choose k` terms. -/
theorem monDNF_thK_size_ge_choose {n k : ℕ} (F : MonDNF n)
    (hcomp : ∀ x : Fin n → Bool, evalDNF F x = thK n k x) :
    n.choose k ≤ F.length := by
  have hsub : (Finset.univ : Finset (Fin n)).powersetCard k ⊆ F.toFinset := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    have htrue : evalDNF F (indicator A) = true := by
      rw [hcomp, thK, hammingWeight_indicator]
      exact decide_eq_true hA.2.symm.le
    rw [evalDNF_eq_true_iff] at htrue
    rcases htrue with ⟨T, hTF, hT⟩
    have hTA : T ⊆ A := by
      intro i hi
      unfold andTerm at hT
      simp only [decide_eq_true_eq] at hT
      have := hT i hi
      unfold indicator at this
      exact of_decide_eq_true this
    have hTk : k ≤ T.card := by
      have hTtrue : evalDNF F (indicator T) = true := by
        rw [evalDNF_eq_true_iff]
        refine ⟨T, hTF, ?_⟩
        unfold andTerm indicator
        exact decide_eq_true (fun i hi => decide_eq_true hi)
      rw [hcomp, thK, hammingWeight_indicator] at hTtrue
      exact of_decide_eq_true hTtrue
    have heq : T = A := Finset.eq_of_subset_of_card_le hTA (by omega)
    rw [List.mem_toFinset]
    exact heq ▸ hTF
  calc n.choose k
      = ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ F.toFinset.card := Finset.card_le_card hsub
    _ ≤ F.length := List.toFinset_card_le F

/-- **Exact Depth-2 Monotone CNF Lower Bound for `Th_k^n`:**
For `1 ≤ k ≤ n`, every monotone CNF computing `Th_k^n` has at least `n.choose (k - 1)` clauses
(equivalently `n.choose (n - k + 1)`). -/
theorem monCNF_thK_size_ge_choose {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (F : MonCNF n)
    (hcomp : ∀ x : Fin n → Bool, evalCNF F x = thK n k x) :
    n.choose (k - 1) ≤ F.length := by
  have hsub : (Finset.univ : Finset (Fin n)).powersetCard (n - k + 1) ⊆ F.toFinset := by
    intro M hM
    rw [Finset.mem_powersetCard] at hM
    have hfalse : evalCNF F (coIndicator M) = false := by
      rw [hcomp, thK, hammingWeight_coIndicator]
      exact decide_eq_false (by omega)
    have hnotall : ¬ ∀ C ∈ F, orClause C (coIndicator M) = true := by
      intro hall
      have := (evalCNF_eq_true_iff F (coIndicator M)).mpr hall
      rw [hfalse] at this
      exact Bool.false_ne_true this
    push Not at hnotall
    rcases hnotall with ⟨C, hCF, hCfalse⟩
    have hCM : C ⊆ M := by
      intro i hi
      by_contra hiM
      have htrue : orClause C (coIndicator M) = true := by
        unfold orClause coIndicator
        exact decide_eq_true ⟨i, hi, decide_eq_true hiM⟩
      exact hCfalse htrue
    have hCcard : n - k + 1 ≤ C.card := by
      have hCfalse' : evalCNF F (coIndicator C) = false := by
        cases hval : evalCNF F (coIndicator C)
        · rfl
        · have hCtrue := (evalCNF_eq_true_iff F (coIndicator C)).mp hval C hCF
          unfold orClause coIndicator at hCtrue
          obtain ⟨i, hiC, hiNotC⟩ := of_decide_eq_true hCtrue
          exact absurd hiC (of_decide_eq_true hiNotC)
      rw [hcomp, thK, hammingWeight_coIndicator] at hCfalse'
      have hlt : n - C.card < k := not_le.mp (of_decide_eq_false hCfalse')
      omega
    have heq : C = M := Finset.eq_of_subset_of_card_le hCM (by omega)
    rw [List.mem_toFinset]
    exact heq ▸ hCF
  have hsymm : n.choose (k - 1) = n.choose (n - k + 1) := by
    have h1 : n - (k - 1) = n - k + 1 := by omega
    rw [← h1]
    exact (Nat.choose_symm (by omega)).symm
  calc n.choose (k - 1)
      = n.choose (n - k + 1) := hsymm
    _ = ((Finset.univ : Finset (Fin n)).powersetCard (n - k + 1)).card := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ F.toFinset.card := Finset.card_le_card hsub
    _ ≤ F.length := List.toFinset_card_le F

/-- Central binomial lower bound: `2 ^ n ≤ (n + 1) * n.choose (n / 2)`. -/
theorem two_pow_le_mul_choose_middle (n : ℕ) :
    2 ^ n ≤ (n + 1) * n.choose (n / 2) := by
  calc 2 ^ n
      = ∑ i ∈ Finset.range (n + 1), n.choose i := (Nat.sum_range_choose n).symm
    _ ≤ ∑ _i ∈ Finset.range (n + 1), n.choose (n / 2) :=
        Finset.sum_le_sum fun i _ => Nat.choose_le_middle i n
    _ = (n + 1) * n.choose (n / 2) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ## Section 2: Hitting-Set Counting Lemma and Depth-3 Width-`t` Lower Bound -/

/-- A subset `X` hits a CNF `F` iff `X` intersects every clause `C ∈ F`. -/
def hitsCNF {α : Type*} [DecidableEq α] (F : List (Finset α)) (X : Finset α) : Prop :=
  ∀ C ∈ F, (X ∩ C).Nonempty

private instance hitsCNF_decidable {α : Type*} [DecidableEq α] (F : List (Finset α))
    (X : Finset α) : Decidable (hitsCNF F X) := by
  unfold hitsCNF
  infer_instance

/-- **Boppana's Width-`t` CNF Hitting-Set Counting Lemma:**
If every clause of `F` has width `≤ t` and every hitting set of `F` has cardinality `≥ k`,
then at most `t ^ k` subsets of `U` of cardinality `k` hit `F`. -/
theorem card_kSubsets_hitsCNF_le {α : Type*} [DecidableEq α]
    (U : Finset α) (F : List (Finset α)) (t k : ℕ)
    (hw : ∀ C ∈ F, C.card ≤ t)
    (hmin : ∀ X : Finset α, hitsCNF F X → k ≤ X.card) :
    ((U.powersetCard k).filter fun X => hitsCNF F X).card ≤ t ^ k := by
  induction k generalizing U F with
  | zero =>
      calc ((U.powersetCard 0).filter fun X => hitsCNF F X).card
          ≤ (U.powersetCard 0).card := Finset.card_filter_le _ _
        _ = 1 := by simp
        _ = t ^ 0 := by simp
  | succ k ih =>
      cases F with
      | nil =>
          have h0 : k + 1 ≤ (∅ : Finset α).card := hmin ∅ (fun _ h => nomatch h)
          simp at h0
      | cons C₀ F' =>
          have hC₀ : C₀.card ≤ t := hw C₀ (List.mem_cons_self ..)
          have hcover : ((U.powersetCard (k + 1)).filter fun X => hitsCNF (C₀ :: F') X) ⊆
              C₀.biUnion (fun v => ((U.powersetCard (k + 1)).filter
                fun X => hitsCNF (C₀ :: F') X ∧ v ∈ X)) := by
            intro X hX
            rw [Finset.mem_filter] at hX
            obtain ⟨v, hv⟩ := hX.2 C₀ (List.mem_cons_self ..)
            rw [Finset.mem_inter] at hv
            rw [Finset.mem_biUnion]
            exact ⟨v, hv.2, Finset.mem_filter.mpr ⟨hX.1, hX.2, hv.1⟩⟩
          have hper : ∀ v ∈ C₀,
              ((U.powersetCard (k + 1)).filter
                fun X => hitsCNF (C₀ :: F') X ∧ v ∈ X).card ≤ t ^ k := by
            intro v _
            let Fv : List (Finset α) := (C₀ :: F').filter fun C => decide (v ∉ C)
            have hwv : ∀ C ∈ Fv, C.card ≤ t := by
              intro C hC
              exact hw C (List.mem_of_mem_filter hC)
            have hminv : ∀ Y : Finset α, hitsCNF Fv Y → k ≤ Y.card := by
              intro Y hY
              have hhit : hitsCNF (C₀ :: F') (insert v Y) := by
                intro C hC
                by_cases hvC : v ∈ C
                · exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v Y, hvC⟩⟩
                · have hCFv : C ∈ Fv := List.mem_filter.mpr ⟨hC, decide_eq_true hvC⟩
                  obtain ⟨u, hu⟩ := hY C hCFv
                  rw [Finset.mem_inter] at hu
                  exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hu.1, hu.2⟩⟩
              have hcard := hmin (insert v Y) hhit
              have hle := Finset.card_insert_le v Y
              omega
            have hbij : ((U.powersetCard (k + 1)).filter
                fun X => hitsCNF (C₀ :: F') X ∧ v ∈ X).card ≤
                (((U.erase v).powersetCard k).filter fun Y => hitsCNF Fv Y).card := by
              apply Finset.card_le_card_of_injOn (fun X => X.erase v)
              · intro X hX
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hX ⊢
                rcases hX with ⟨⟨hXU, hXc⟩, hXhit, hvX⟩
                refine ⟨⟨?_, ?_⟩, ?_⟩
                · intro u hu
                  rw [Finset.mem_erase] at hu ⊢
                  exact ⟨hu.1, hXU hu.2⟩
                · rw [Finset.card_erase_of_mem hvX, hXc]; omega
                · intro C hCFv
                  have hCorig := List.mem_of_mem_filter hCFv
                  have hvNotC : v ∉ C := of_decide_eq_true (List.mem_filter.mp hCFv).2
                  obtain ⟨u, hu⟩ := hXhit C hCorig
                  rw [Finset.mem_inter] at hu
                  have huv : u ≠ v := fun heq => hvNotC (heq ▸ hu.2)
                  exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨huv, hu.1⟩, hu.2⟩⟩
              · intro X₁ hX₁ X₂ hX₂ heq
                simp only [Finset.mem_coe, Finset.mem_filter] at hX₁ hX₂
                have hv₁ : v ∈ X₁ := hX₁.2.2
                have hv₂ : v ∈ X₂ := hX₂.2.2
                have heq' : X₁.erase v = X₂.erase v := heq
                rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, heq']
            exact le_trans hbij (ih (U.erase v) Fv hwv hminv)
          calc ((U.powersetCard (k + 1)).filter fun X => hitsCNF (C₀ :: F') X).card
              ≤ (C₀.biUnion fun v => ((U.powersetCard (k + 1)).filter
                  fun X => hitsCNF (C₀ :: F') X ∧ v ∈ X)).card := Finset.card_le_card hcover
            _ ≤ ∑ v ∈ C₀, ((U.powersetCard (k + 1)).filter
                  fun X => hitsCNF (C₀ :: F') X ∧ v ∈ X).card := Finset.card_biUnion_le
            _ ≤ ∑ _v ∈ C₀, t ^ k := Finset.sum_le_sum hper
            _ = C₀.card * t ^ k := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ t * t ^ k := Nat.mul_le_mul_right _ hC₀
            _ = t ^ (k + 1) := by rw [pow_succ']

private theorem factorial_le_pow (k : ℕ) : k.factorial ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.factorial_succ, pow_succ']
      apply Nat.mul_le_mul_left
      exact le_trans ih (Nat.pow_le_pow_left (Nat.le_succ k) k)

private theorem descFactorial_ge_pow (K k' : ℕ) :
    K ^ k' ≤ (K + k').descFactorial k' := by
  induction k' with
  | zero => simp
  | succ k' ih =>
      have hstep : (K + (k' + 1)).descFactorial (k' + 1) =
          (K + k' + 1) * (K + k').descFactorial k' := by
        rw [show K + (k' + 1) = (K + k') + 1 by omega, Nat.succ_descFactorial_succ]
      rw [hstep, pow_succ']
      exact Nat.mul_le_mul (by omega) ih

/-- Pure `Nat` binomial lower bound for depth-3 counting: if `2 * t * k' ≤ K` and `k' ≥ 1`,
then `2 ^ k' * t ^ k' ≤ (K + k').choose k'`. -/
theorem two_mul_t_pow_le_choose {K t k' : ℕ} (hk' : 1 ≤ k') (hle : 2 * t * k' ≤ K) :
    2 ^ k' * t ^ k' ≤ (K + k').choose k' := by
  have hpos : 0 < k' ^ k' := pow_pos (by omega) k'
  have hmul : (2 ^ k' * t ^ k') * k' ^ k' ≤ (K + k').choose k' * k' ^ k' := by
    calc (2 ^ k' * t ^ k') * k' ^ k'
        = (2 * t * k') ^ k' := by rw [mul_pow, mul_pow]
      _ ≤ K ^ k' := Nat.pow_le_pow_left hle k'
      _ ≤ (K + k').descFactorial k' := descFactorial_ge_pow K k'
      _ = (K + k').choose k' * k'.factorial := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      _ ≤ (K + k').choose k' * k' ^ k' := Nat.mul_le_mul_left _ (factorial_le_pow k')
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- **Depth-3 Bottom-Width-`t` Lower Bound for `MAJ_{2K + 1}`:**
If a disjunction of `Fs.length` monotone `t`-CNFs (`t ≥ 1`, `2 * t ≤ K`) is sound and complete
for `MAJ_{2K + 1} = Th_{K + 1}^{2K + 1}`, then `2 ^ (K / (2 * t)) ≤ Fs.length`. -/
theorem depth3_widthT_maj_lb {K t : ℕ} (ht : 1 ≤ t) (hKt : 2 * t ≤ K)
    (Fs : List (MonCNF (2 * K + 1)))
    (hw : ∀ F ∈ Fs, ∀ C ∈ F, C.card ≤ t)
    (hsound : ∀ F ∈ Fs, ∀ x : Fin (2 * K + 1) → Bool,
      evalCNF F x = true → thK (2 * K + 1) (K + 1) x = true)
    (hcomp : ∀ x : Fin (2 * K + 1) → Bool,
      thK (2 * K + 1) (K + 1) x = true → ∃ F ∈ Fs, evalCNF F x = true) :
    2 ^ (K / (2 * t)) ≤ Fs.length := by
  let k' : ℕ := K / (2 * t)
  have hk'1 : 1 ≤ k' := Nat.div_pos hKt (by omega)
  have hk'mul : 2 * t * k' ≤ K := Nat.mul_div_le K (2 * t)
  have hk'leK : k' ≤ K := by nlinarith
  let m' : ℕ := K + k'
  have hm'le : m' ≤ 2 * K + 1 := by omega
  let extend : (Fin m' → Bool) → (Fin (2 * K + 1) → Bool) :=
    fun y i => if h : i.1 < m' then y ⟨i.1, h⟩ else true
  let oneFixed : Finset (Fin (2 * K + 1)) :=
    Finset.univ.filter fun i => m' ≤ i.1
  have honeCard : oneFixed.card = K + 1 - k' := by
    have hbij : oneFixed.card = (Finset.range (2 * K + 1 - m')).card := by
      apply Finset.card_bij (fun i _ => i.1 - m')
      · intro i hi
        have h1 : m' ≤ i.1 := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : m' ≤ i₁.1 := (Finset.mem_filter.mp hi₁).2
        have h2 : m' ≤ i₂.1 := (Finset.mem_filter.mp hi₂).2
        exact Fin.ext (by omega)
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨⟨m' + j, by omega⟩, ?_, by simp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    rw [hbij, Finset.card_range]
    omega
  have hextWeight : ∀ y : Fin m' → Bool,
      hammingWeight (extend y) = hammingWeight y + (K + 1 - k') := by
    intro y
    unfold hammingWeight
    let lowOnes : Finset (Fin (2 * K + 1)) :=
      Finset.univ.filter fun i => i.1 < m' ∧ extend y i = true
    have hdisj : Disjoint lowOnes oneFixed := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have ha := (Finset.mem_filter.mp h1).2.1
      have hb := (Finset.mem_filter.mp h2).2
      omega
    have hunion : (Finset.univ.filter fun i => extend y i = true) = lowOnes ∪ oneFixed := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, lowOnes, oneFixed]
      by_cases hi : i.1 < m'
      · have hnot : ¬ m' ≤ i.1 := by omega
        simp [hi, hnot]
      · have hge : m' ≤ i.1 := by omega
        simp [hi, hge, extend]
    have hlow : lowOnes.card = (Finset.univ.filter fun j : Fin m' => y j = true).card := by
      apply Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2.1⟩)
      · intro i hi
        have h1 := (Finset.mem_filter.mp hi).2.1
        have h2 := (Finset.mem_filter.mp hi).2.2
        simp only [extend, h1, ↓reduceDIte] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · intro i₁ _ i₂ _ heq
        exact Fin.ext (congrArg (Fin.val : Fin m' → ℕ) heq)
      · intro j hj
        refine ⟨⟨j.1, lt_of_lt_of_le j.2 hm'le⟩, ?_, by ext; rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2, ?_⟩
        simp only [extend, j.2, ↓reduceDIte]
        exact (Finset.mem_filter.mp hj).2
    rw [hunion, Finset.card_union_of_disjoint hdisj, hlow, honeCard]
  have hextThK : ∀ y : Fin m' → Bool,
      thK (2 * K + 1) (K + 1) (extend y) = thK m' k' y := by
    intro y
    unfold thK
    rw [hextWeight y]
    exact decide_eq_decide.mpr (by omega)
  let restrictClause : Finset (Fin (2 * K + 1)) → Finset (Fin m') :=
    fun C => Finset.univ.filter fun j : Fin m' => (⟨j.1, lt_of_lt_of_le j.2 hm'le⟩ : Fin (2 * K + 1)) ∈ C
  let restrictCNF : MonCNF (2 * K + 1) → MonCNF m' :=
    fun F => (F.filter fun C => decide (Disjoint C oneFixed)).map restrictClause
  have hrcCard : ∀ C : Finset (Fin (2 * K + 1)), (restrictClause C).card ≤ C.card := by
    intro C
    apply Finset.card_le_card_of_injOn (fun j : Fin m' => (⟨j.1, lt_of_lt_of_le j.2 hm'le⟩ : Fin (2 * K + 1)))
    · intro j hj
      exact (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ heq
      exact Fin.ext (congrArg (Fin.val : Fin (2 * K + 1) → ℕ) heq)
  have hrcEval : ∀ (F : MonCNF (2 * K + 1)) (y : Fin m' → Bool),
      evalCNF (restrictCNF F) y = evalCNF F (extend y) := by
    intro F y
    apply Bool.eq_iff_iff.mpr
    rw [evalCNF_eq_true_iff, evalCNF_eq_true_iff]
    constructor
    · intro h C hCF
      by_cases hdisj : Disjoint C oneFixed
      · have hCmem : restrictClause C ∈ restrictCNF F :=
          List.mem_map_of_mem (List.mem_filter.mpr ⟨hCF, decide_eq_true hdisj⟩)
        have hor := h (restrictClause C) hCmem
        unfold orClause at hor ⊢
        obtain ⟨j, hj, hyj⟩ := of_decide_eq_true hor
        refine decide_eq_true ⟨⟨j.1, lt_of_lt_of_le j.2 hm'le⟩, (Finset.mem_filter.mp hj).2, ?_⟩
        simp [extend, j.2, hyj]
      · rw [Finset.not_disjoint_iff] at hdisj
        rcases hdisj with ⟨i, hiC, hiO⟩
        have hge : m' ≤ i.1 := (Finset.mem_filter.mp hiO).2
        unfold orClause
        refine decide_eq_true ⟨i, hiC, ?_⟩
        have hnot : ¬ i.1 < m' := by omega
        simp [extend, hnot]
    · intro h C' hC'
      rcases List.mem_map.mp hC' with ⟨C, hCfilt, rfl⟩
      have hCF : C ∈ F := (List.mem_filter.mp hCfilt).1
      have hdisj : Disjoint C oneFixed := of_decide_eq_true (List.mem_filter.mp hCfilt).2
      have hor := h C hCF
      unfold orClause at hor ⊢
      obtain ⟨i, hiC, hxi⟩ := of_decide_eq_true hor
      have hilt : i.1 < m' := by
        by_contra hge
        have hiO : i ∈ oneFixed := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        exact Finset.disjoint_left.mp hdisj hiC hiO
      refine decide_eq_true ⟨⟨i.1, hilt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiC⟩, ?_⟩
      simp only [extend, hilt, ↓reduceDIte] at hxi
      exact hxi
  have hperF : ∀ F ∈ Fs,
      (((Finset.univ : Finset (Fin m')).powersetCard k').filter
        fun X => evalCNF (restrictCNF F) (indicator X) = true).card ≤ t ^ k' := by
    intro F hFFs
    have hw' : ∀ C' ∈ restrictCNF F, C'.card ≤ t := by
      intro C' hC'
      rcases List.mem_map.mp hC' with ⟨C, hCfilt, rfl⟩
      exact le_trans (hrcCard C) (hw F hFFs C (List.mem_filter.mp hCfilt).1)
    have hhit_iff : ∀ X : Finset (Fin m'),
        evalCNF (restrictCNF F) (indicator X) = true ↔ hitsCNF (restrictCNF F) X := by
      intro X
      rw [evalCNF_eq_true_iff]
      unfold hitsCNF
      constructor
      · intro h C hC
        obtain ⟨i, hiC, hiX⟩ := of_decide_eq_true (h C hC)
        exact ⟨i, Finset.mem_inter.mpr ⟨of_decide_eq_true hiX, hiC⟩⟩
      · intro h C hC
        obtain ⟨i, hi⟩ := h C hC
        rw [Finset.mem_inter] at hi
        exact decide_eq_true ⟨i, hi.2, decide_eq_true hi.1⟩
    have hmin' : ∀ X : Finset (Fin m'), hitsCNF (restrictCNF F) X → k' ≤ X.card := by
      intro X hX
      have hev : evalCNF F (extend (indicator X)) = true := by
        rw [← hrcEval, (hhit_iff X).mpr hX]
      have hth := hsound F hFFs (extend (indicator X)) hev
      rw [hextThK, thK, hammingWeight_indicator] at hth
      exact of_decide_eq_true hth
    have hfiltEq : (((Finset.univ : Finset (Fin m')).powersetCard k').filter
        fun X => evalCNF (restrictCNF F) (indicator X) = true) =
        (((Finset.univ : Finset (Fin m')).powersetCard k').filter
          fun X => hitsCNF (restrictCNF F) X) := by
      ext X
      simp [hhit_iff]
    rw [hfiltEq]
    exact card_kSubsets_hitsCNF_le Finset.univ (restrictCNF F) t k' hw' hmin'
  have hcover : (Finset.univ : Finset (Fin m')).powersetCard k' ⊆
      Fs.toFinset.biUnion (fun F =>
        ((Finset.univ : Finset (Fin m')).powersetCard k').filter
          fun X => evalCNF (restrictCNF F) (indicator X) = true) := by
    intro X hX
    have hXcard : X.card = k' := (Finset.mem_powersetCard.mp hX).2
    have hth : thK (2 * K + 1) (K + 1) (extend (indicator X)) = true := by
      rw [hextThK, thK, hammingWeight_indicator]
      exact decide_eq_true hXcard.symm.le
    obtain ⟨F, hFFs, hFtrue⟩ := hcomp (extend (indicator X)) hth
    rw [Finset.mem_biUnion]
    refine ⟨F, List.mem_toFinset.mpr hFFs, Finset.mem_filter.mpr ⟨hX, ?_⟩⟩
    rw [hrcEval]
    exact hFtrue
  have hchoose_le : m'.choose k' ≤ Fs.length * t ^ k' := by
    calc m'.choose k'
        = ((Finset.univ : Finset (Fin m')).powersetCard k').card := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ ≤ (Fs.toFinset.biUnion fun F =>
            ((Finset.univ : Finset (Fin m')).powersetCard k').filter
              fun X => evalCNF (restrictCNF F) (indicator X) = true).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ F ∈ Fs.toFinset, (((Finset.univ : Finset (Fin m')).powersetCard k').filter
            fun X => evalCNF (restrictCNF F) (indicator X) = true).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _F ∈ Fs.toFinset, t ^ k' :=
          Finset.sum_le_sum fun F hF => hperF F (List.mem_toFinset.mp hF)
      _ = Fs.toFinset.card * t ^ k' := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Fs.length * t ^ k' := Nat.mul_le_mul_right _ (List.toFinset_card_le Fs)
  have hpow := two_mul_t_pow_le_choose hk'1 hk'mul
  have hcomb : 2 ^ k' * t ^ k' ≤ Fs.length * t ^ k' := le_trans hpow hchoose_le
  exact Nat.le_of_mul_le_mul_right hcomb (pow_pos (by omega) k')

/-- Check whether a monotone clause `C` is already satisfied (`some true`) under restriction `ρ`. -/
def clauseSat {N : ℕ} (ρ : MonRestrict N) (C : List (Fin N)) : Bool :=
  C.any fun v => decide (ρ v = some true)

/-- First clause of `F` not yet satisfied by restriction `ρ`. -/
def firstUnsatClause {N : ℕ} (F : List (List (Fin N))) (ρ : MonRestrict N) :
    Option (List (Fin N)) :=
  F.find? fun C => !clauseSat ρ C

/-- Two restrictions agree on all variables fixed to `1` (`some true`). -/
def SameOnes {N : ℕ} (ρ τ : MonRestrict N) : Prop :=
  ∀ i : Fin N, ρ i = some true ↔ τ i = some true

private theorem clauseSat_congr {N : ℕ} {ρ τ : MonRestrict N} (h : SameOnes ρ τ)
    (C : List (Fin N)) : clauseSat ρ C = clauseSat τ C := by
  unfold clauseSat
  induction C with
  | nil => rfl
  | cons v vs ih => simp [decide_eq_decide.mpr (h v), ih]

private theorem firstUnsatClause_congr {N : ℕ} {ρ τ : MonRestrict N} (h : SameOnes ρ τ)
    (F : List (List (Fin N))) : firstUnsatClause F ρ = firstUnsatClause F τ := by
  unfold firstUnsatClause
  induction F with
  | nil => rfl
  | cons C rest ih =>
      simp only [List.find?_cons, clauseSat_congr h C]
      cases !clauseSat τ C <;> simp [ih]

/-- Update a restriction `ρ` along a list of variables `vs` and corresponding Boolean values `β`. -/
def updateList {N : ℕ} : MonRestrict N → List (Fin N) → List Bool → MonRestrict N
  | ρ, [], _ => ρ
  | ρ, _, [] => ρ
  | ρ, v :: vs, b :: bs => updateList (Function.update ρ v (some b)) vs bs

private theorem sameOnes_update {N : ℕ} {ρ τ : MonRestrict N} (h : SameOnes ρ τ)
    (v : Fin N) (b : Bool) :
    SameOnes (Function.update ρ v (some b)) (Function.update τ v (some b)) := by
  intro i
  by_cases hiv : i = v
  · subst hiv; simp
  · simp [Function.update_of_ne hiv, h i]

private theorem sameOnes_updateList {N : ℕ} {ρ τ : MonRestrict N} (h : SameOnes ρ τ)
    (vs : List (Fin N)) (β : List Bool) :
    SameOnes (updateList ρ vs β) (updateList τ vs β) := by
  induction vs generalizing ρ τ β with
  | nil => exact h
  | cons v vs ih =>
      cases β with
      | nil => exact h
      | cons b bs => exact ih (sameOnes_update h v b) bs

private theorem updateList_of_not_mem {N : ℕ} (ρ : MonRestrict N) (vs : List (Fin N))
    (β : List Bool) {i : Fin N} (hi : i ∉ vs) :
    updateList ρ vs β i = ρ i := by
  induction vs generalizing ρ β with
  | nil => rfl
  | cons v vs ih =>
      cases β with
      | nil => rfl
      | cons b bs =>
          have hne : i ≠ v := fun heq => hi (by simp [heq])
          have hnot : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
          rw [updateList, ih _ bs hnot, Function.update_of_ne hne]

private theorem updateList_mem_isSome {N : ℕ} (ρ : MonRestrict N) (vs : List (Fin N))
    (β : List Bool) (hlen : β.length = vs.length) {i : Fin N} (hi : i ∈ vs) :
    (updateList ρ vs β i).isSome = true := by
  induction vs generalizing ρ β with
  | nil => simp at hi
  | cons v vs ih =>
      cases β with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          rw [updateList]
          by_cases hmem : i ∈ vs
          · exact ih _ bs hlen hmem
          · have heq : i = v := by
              rcases List.mem_cons.mp hi with rfl | h
              · rfl
              · exact absurd h hmem
            subst heq
            rw [updateList_of_not_mem _ vs bs hmem, Function.update_self]
            rfl

/-- Build a complete decision tree branching on every variable in `vs` in order, then calling
`cont` on the updated restriction. -/
def branchList {N : ℕ} :
    List (Fin N) → (MonRestrict N → DecTree N) → MonRestrict N → DecTree N
  | [], cont, ρ => cont ρ
  | v :: vs, cont, ρ =>
      .branch v
        (branchList vs cont (Function.update ρ v (some false)))
        (branchList vs cont (Function.update ρ v (some true)))

/-- Canonical decision tree for a monotone CNF `F` (ordered clauses) under restriction `ρ`. -/
def canonTree {N : ℕ} (F : List (List (Fin N))) : ℕ → MonRestrict N → DecTree N
  | 0, _ => .leaf false
  | fuel + 1, ρ =>
      match firstUnsatClause F ρ with
      | none => .leaf true
      | some C =>
          let U := (C.filter fun v => decide (ρ v = none)).dedup
          match U with
          | [] => .leaf false
          | u :: us => branchList (u :: us) (fun ρ' => canonTree F fuel ρ') ρ

private theorem stars_update_some_card {N : ℕ} (ρ : MonRestrict N) (v : Fin N) (b : Bool)
    (hv : ρ v = none) :
    (MonRestrict.stars (Function.update ρ v (some b))).card + 1 = ρ.stars.card := by
  have hvmem : v ∈ ρ.stars := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  have heq : MonRestrict.stars (Function.update ρ v (some b)) = ρ.stars.erase v := by
    ext i
    simp only [MonRestrict.stars, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hiv : i = v
    · subst hiv; simp
    · simp [hiv]
  rw [heq, Finset.card_erase_of_mem hvmem]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨v, hvmem⟩)

private theorem stars_update_some_card_le {N : ℕ} (ρ : MonRestrict N) (v : Fin N) (b : Bool) :
    (MonRestrict.stars (Function.update ρ v (some b))).card ≤ ρ.stars.card := by
  apply Finset.card_le_card
  intro i hi
  simp only [MonRestrict.stars, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_cases hiv : i = v
  · subst hiv; simp at hi
  · simpa [Function.update_of_ne hiv] using hi

private theorem branchList_eval {N : ℕ} (vs : List (Fin N)) (cont : MonRestrict N → DecTree N)
    (ρ : MonRestrict N) (x : Fin N → Bool) :
    (branchList vs cont ρ).eval x = (cont (updateList ρ vs (vs.map x))).eval x := by
  induction vs generalizing ρ with
  | nil => rfl
  | cons v vs ih =>
      simp only [branchList, DecTree.eval, List.map_cons, updateList]
      cases hxv : x v <;> simp [ih]

private theorem updateList_apply_eq {N : ℕ} (ρ : MonRestrict N) (vs : List (Fin N))
    (x : Fin N → Bool) (hstar : ∀ v ∈ vs, ρ v = none ∨ ρ v = some (x v)) :
    (updateList ρ vs (vs.map x)).apply x = ρ.apply x := by
  induction vs generalizing ρ with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.map_cons, updateList]
      have hv := hstar v (List.mem_cons_self ..)
      have hupd : MonRestrict.apply (Function.update ρ v (some (x v))) x = ρ.apply x := by
        funext i
        unfold MonRestrict.apply
        by_cases hiv : i = v
        · subst hiv
          rcases hv with h | h <;> simp [h]
        · simp [Function.update_of_ne hiv]
      rw [ih (Function.update ρ v (some (x v))) (fun u hu => by
        by_cases huv : u = v
        · subst huv; exact Or.inr (by simp)
        · rw [Function.update_of_ne huv]; exact hstar u (List.mem_cons_of_mem v hu)), hupd]

private theorem updateList_stars_lt {N : ℕ} (ρ : MonRestrict N) (u : Fin N) (us : List (Fin N))
    (β : List Bool) (hu : ρ u = none) (hlen : β.length = (u :: us).length) :
    (updateList ρ (u :: us) β).stars.card < ρ.stars.card := by
  cases β with
  | nil => simp at hlen
  | cons b bs =>
      rw [updateList]
      have h1 : (MonRestrict.stars (Function.update ρ u (some b))).card + 1 = ρ.stars.card :=
        stars_update_some_card ρ u b hu
      have hle : ∀ (τ : MonRestrict N) (vs : List (Fin N)) (cs : List Bool),
          (updateList τ vs cs).stars.card ≤ τ.stars.card := by
        intro τ vs
        induction vs generalizing τ with
        | nil => intro _; exact le_rfl
        | cons v vs ih =>
            intro cs
            cases cs with
            | nil => exact le_rfl
            | cons c cs => exact le_trans (ih _ cs) (stars_update_some_card_le τ v c)
      have h2 := hle (Function.update ρ u (some b)) us bs
      omega

/-- Semantic soundness of `canonTree`: whenever `ρ.stars.card < fuel`, `canonTree F fuel ρ`
computes the exact restricted monotone CNF `(evalCNF (F.map List.toFinset))|_ρ`. -/
theorem canonTree_eval {N : ℕ} (F : List (List (Fin N))) :
    ∀ (fuel : ℕ) (ρ : MonRestrict N), ρ.stars.card < fuel →
      ∀ x : Fin N → Bool, (canonTree F fuel ρ).eval x = evalCNF (F.map List.toFinset) (ρ.apply x) := by
  intro fuel
  induction fuel with
  | zero =>
      intro ρ hlt; omega
  | succ fuel ih =>
      intro ρ hlt x
      simp only [canonTree]
      cases hfind : firstUnsatClause F ρ with
      | none =>
          simp only [DecTree.eval]
          symm
          rw [evalCNF_eq_true_iff]
          intro C' hC'
          rcases List.mem_map.mp hC' with ⟨C, hCF, rfl⟩
          have hsat : clauseSat ρ C = true := by
            have hneg := List.find?_eq_none.mp hfind C hCF
            cases hcs : clauseSat ρ C <;> simp_all
          unfold clauseSat at hsat
          rw [List.any_eq_true] at hsat
          rcases hsat with ⟨v, hvC, hvone⟩
          have hv1 : ρ v = some true := of_decide_eq_true hvone
          unfold orClause
          refine decide_eq_true ⟨v, List.mem_toFinset.mpr hvC, ?_⟩
          simp [MonRestrict.apply, hv1]
      | some C =>
          have hCF : C ∈ F := List.mem_of_find?_eq_some hfind
          have hunsat : clauseSat ρ C = false := by
            have hpred := List.find?_some hfind
            cases hcs : clauseSat ρ C <;> simp_all
          let U := (C.filter fun v => decide (ρ v = none)).dedup
          change (match U with
            | [] => DecTree.leaf false
            | u :: us => branchList (u :: us) (fun ρ' => canonTree F fuel ρ') ρ).eval x = _
          cases hU : U with
          | nil =>
              simp only [DecTree.eval]
              symm
              cases hval : evalCNF (F.map List.toFinset) (ρ.apply x)
              · rfl
              · have hCtrue := (evalCNF_eq_true_iff _ _).mp hval C.toFinset (List.mem_map_of_mem hCF)
                unfold orClause at hCtrue
                obtain ⟨v, hvC, hvx⟩ := of_decide_eq_true hCtrue
                have hvC' : v ∈ C := List.mem_toFinset.mp hvC
                have hvNotTrue : ρ v ≠ some true := by
                  intro h1
                  unfold clauseSat at hunsat
                  have : C.any (fun u => decide (ρ u = some true)) = true :=
                    List.any_eq_true.mpr ⟨v, hvC', decide_eq_true h1⟩
                  rw [hunsat] at this
                  exact Bool.false_ne_true this
                have hvNotNone : ρ v ≠ none := by
                  intro hnone
                  have hmem : v ∈ (C.filter fun u => decide (ρ u = none)).dedup := by
                    rw [List.mem_dedup]
                    exact List.mem_filter.mpr ⟨hvC', decide_eq_true hnone⟩
                  change v ∈ U at hmem
                  rw [hU] at hmem
                  simp at hmem
                cases hρv : ρ v with
                | none => exact absurd hρv hvNotNone
                | some b =>
                    cases b
                    · simp [MonRestrict.apply, hρv] at hvx
                    · exact absurd hρv hvNotTrue
          | cons u us =>
              rw [branchList_eval]
              have hstarU : ∀ v ∈ u :: us, ρ v = none := by
                intro v hv
                have hv' : v ∈ U := by rw [hU]; exact hv
                have hmem : v ∈ C.filter (fun w => decide (ρ w = none)) :=
                  (List.mem_dedup).mp hv'
                exact of_decide_eq_true (List.mem_filter.mp hmem).2
              have hlt' : (updateList ρ (u :: us) ((u :: us).map x)).stars.card < fuel := by
                have := updateList_stars_lt ρ u us ((u :: us).map x)
                  (hstarU u (List.mem_cons_self ..)) (by simp)
                omega
              rw [ih _ hlt' x, updateList_apply_eq ρ (u :: us) x (fun v hv => Or.inl (hstarU v hv))]

private theorem branchList_depth_le {N : ℕ} (vs : List (Fin N))
    (cont : MonRestrict N → DecTree N) (ρ : MonRestrict N)
    (hstar : ∀ v ∈ vs, ρ v = none) (hnodup : vs.Nodup)
    (hcont : ∀ β : List Bool, β.length = vs.length →
      (cont (updateList ρ vs β)).depth ≤ (updateList ρ vs β).stars.card) :
    (branchList vs cont ρ).depth ≤ ρ.stars.card := by
  induction vs generalizing ρ with
  | nil =>
      exact hcont [] rfl
  | cons v vs ih =>
      simp only [branchList, DecTree.depth]
      have hv : ρ v = none := hstar v (List.mem_cons_self ..)
      have hnd := List.nodup_cons.mp hnodup
      have h0 : (branchList vs cont (Function.update ρ v (some false))).depth ≤
          (MonRestrict.stars (Function.update ρ v (some false))).card := by
        apply ih (Function.update ρ v (some false))
        · intro u hu
          have hne : u ≠ v := fun heq => hnd.1 (heq ▸ hu)
          rw [Function.update_of_ne hne]
          exact hstar u (List.mem_cons_of_mem v hu)
        · exact hnd.2
        · intro bs hbs
          exact hcont (false :: bs) (by simp [hbs])
      have h1 : (branchList vs cont (Function.update ρ v (some true))).depth ≤
          (MonRestrict.stars (Function.update ρ v (some true))).card := by
        apply ih (Function.update ρ v (some true))
        · intro u hu
          have hne : u ≠ v := fun heq => hnd.1 (heq ▸ hu)
          rw [Function.update_of_ne hne]
          exact hstar u (List.mem_cons_of_mem v hu)
        · exact hnd.2
        · intro bs hbs
          exact hcont (true :: bs) (by simp [hbs])
      have hc0 := stars_update_some_card ρ v false hv
      have hc1 := stars_update_some_card ρ v true hv
      omega

/-- The depth of `canonTree F fuel ρ` never exceeds the number of free variables `ρ.stars.card`. -/
theorem canonTree_depth_le_stars {N : ℕ} (F : List (List (Fin N))) :
    ∀ (fuel : ℕ) (ρ : MonRestrict N), (canonTree F fuel ρ).depth ≤ ρ.stars.card := by
  intro fuel
  induction fuel with
  | zero => intro ρ; simp [canonTree, DecTree.depth]
  | succ fuel ih =>
      intro ρ
      simp only [canonTree]
      cases hfind : firstUnsatClause F ρ with
      | none => simp [DecTree.depth]
      | some C =>
          let U := (C.filter fun v => decide (ρ v = none)).dedup
          change (match U with
            | [] => DecTree.leaf false
            | u :: us => branchList (u :: us) (fun ρ' => canonTree F fuel ρ') ρ).depth ≤ _
          cases hU : U with
          | nil => simp [DecTree.depth]
          | cons u us =>
              apply branchList_depth_le (u :: us) (fun ρ' => canonTree F fuel ρ') ρ
              · intro v hv
                have hv' : v ∈ U := by rw [hU]; exact hv
                exact of_decide_eq_true (List.mem_filter.mp ((List.mem_dedup).mp hv')).2
              · have hnd : U.Nodup := List.nodup_dedup _
                rwa [hU] at hnd
              · intro β _
                exact ih _

private theorem branchList_depth_ge {N : ℕ} (vs : List (Fin N))
    (cont : MonRestrict N → DecTree N) (ρ : MonRestrict N) (s : ℕ)
    (hs : s ≤ (branchList vs cont ρ).depth) :
    s ≤ vs.length ∨
      (vs.length < s ∧ ∃ β : List Bool, β.length = vs.length ∧
        s - vs.length ≤ (cont (updateList ρ vs β)).depth) := by
  induction vs generalizing ρ s with
  | nil =>
      by_cases hs0 : s = 0
      · left; omega
      · right; exact ⟨by simp; omega, [], rfl, by simpa [branchList, updateList] using hs⟩
  | cons v vs ih =>
      by_cases hs0 : s = 0
      · left; omega
      · simp only [branchList, DecTree.depth] at hs
        have hmax : s - 1 ≤ max (branchList vs cont (Function.update ρ v (some false))).depth
            (branchList vs cont (Function.update ρ v (some true))).depth := by omega
        rcases le_max_iff.mp hmax with hlo | hhi
        · rcases ih (Function.update ρ v (some false)) (s - 1) hlo with hle | ⟨hlt, bs, hblen, hcd⟩
          · left; simp only [List.length_cons]; omega
          · right
            refine ⟨by simp only [List.length_cons]; omega, false :: bs, by simp [hblen], ?_⟩
            simpa [updateList, show s - (vs.length + 1) = s - 1 - vs.length by omega] using hcd
        · rcases ih (Function.update ρ v (some true)) (s - 1) hhi with hle | ⟨hlt, bs, hblen, hcd⟩
          · left; simp only [List.length_cons]; omega
          · right
            refine ⟨by simp only [List.length_cons]; omega, true :: bs, by simp [hblen], ?_⟩
            simpa [updateList, show s - (vs.length + 1) = s - 1 - vs.length by omega] using hcd

/-- Razborov decoder for monotone `t`-CNF canonical decision-tree witness paths. -/
def decodeAux {N : ℕ} (F : List (List (Fin N))) (t : ℕ) :
    MonRestrict N → Option (List (Fin N)) → List (Fin t × Bool × Bool) → Option (List (Fin N))
  | _, _, [] => some []
  | τ, cur, (pos, isLast, b) :: rest =>
      match cur.or (firstUnsatClause F τ) with
      | none => none
      | some C =>
          match C[pos.1]? with
          | none => none
          | some v =>
              let τ' := Function.update τ v (some b)
              let nextCur := if isLast then none else some C
              (decodeAux F t τ' nextCur rest).map (v :: ·)

private theorem exists_pos_of_mem_clause {N t : ℕ} {C : List (Fin N)} (hCt : C.length ≤ t)
    {v : Fin N} (hv : v ∈ C) : ∃ pos : Fin t, C[pos.1]? = some v := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hv
  refine ⟨⟨k, lt_of_lt_of_le hk hCt⟩, ?_⟩
  simp [List.getElem?_eq_getElem hk, hget]

private theorem exists_aux_partial_block {N t : ℕ} (F : List (List (Fin N)))
    (C : List (Fin N)) (hCt : C.length ≤ t) :
    ∀ (vs : List (Fin N)), (∀ v ∈ vs, v ∈ C) →
      ∃ aux : List (Fin t × Bool × Bool), aux.length = vs.length ∧
        ∀ (τ : MonRestrict N) (cur : Option (List (Fin N))),
          cur.or (firstUnsatClause F τ) = some C →
          decodeAux F t τ cur aux = some vs := by
  intro vs
  induction vs with
  | nil =>
      intro _
      exact ⟨[], rfl, fun _ _ _ => rfl⟩
  | cons v vs ih =>
      intro hsub
      obtain ⟨pos, hpos⟩ := exists_pos_of_mem_clause hCt (hsub v (List.mem_cons_self ..))
      obtain ⟨aux, halen, hdec⟩ := ih (fun u hu => hsub u (List.mem_cons_of_mem v hu))
      refine ⟨(pos, false, false) :: aux, by simp [halen], fun τ cur hcur => ?_⟩
      simp only [decodeAux, hcur, hpos, Bool.false_eq_true, ↓reduceIte]
      rw [hdec (Function.update τ v (some false)) (some C) rfl]
      rfl

private theorem exists_aux_full_block {N t : ℕ} (F : List (List (Fin N)))
    (C : List (Fin N)) (hCt : C.length ≤ t) :
    ∀ (vs : List (Fin N)) (β : List Bool), vs ≠ [] → β.length = vs.length →
      (∀ v ∈ vs, v ∈ C) →
      ∃ aux : List (Fin t × Bool × Bool), aux.length = vs.length ∧
        ∀ (τ : MonRestrict N) (cur : Option (List (Fin N)))
          (rest : List (Fin t × Bool × Bool)),
          cur.or (firstUnsatClause F τ) = some C →
          decodeAux F t τ cur (aux ++ rest) =
            (decodeAux F t (updateList τ vs β) none rest).map (vs ++ ·) := by
  intro vs
  induction vs with
  | nil => intro _ hne; exact absurd rfl hne
  | cons v vs ih =>
      intro β _ hblen hsub
      cases β with
      | nil => simp at hblen
      | cons b bs =>
          simp only [List.length_cons, Nat.succ.injEq] at hblen
          obtain ⟨pos, hpos⟩ := exists_pos_of_mem_clause hCt (hsub v (List.mem_cons_self ..))
          cases vs with
          | nil =>
              cases bs with
              | nil =>
                  refine ⟨[(pos, true, b)], rfl, fun τ cur rest hcur => ?_⟩
                  simp only [List.singleton_append, decodeAux, hcur, hpos, ↓reduceIte,
                    updateList]
              | cons _ _ => simp at hblen
          | cons u us =>
              obtain ⟨aux, halen, hdec⟩ := ih bs (by simp) hblen
                (fun w hw => hsub w (List.mem_cons_of_mem v hw))
              refine ⟨(pos, false, b) :: aux, by simp [halen], fun τ cur rest hcur => ?_⟩
              simp only [List.cons_append, decodeAux, hcur, hpos, Bool.false_eq_true, ↓reduceIte,
                updateList]
              rw [hdec (Function.update τ v (some b)) (some C) rest rfl]
              cases decodeAux F t (updateList (Function.update τ v (some b)) (u :: us) bs) none rest <;>
                rfl

private theorem extract_canon_witness {N t : ℕ} (F : List (List (Fin N)))
    (hw : ∀ C ∈ F, C.length ≤ t) :
    ∀ (fuel : ℕ) (ρ : MonRestrict N) (s : ℕ), s ≤ (canonTree F fuel ρ).depth →
      ∃ (vs : List (Fin N)) (aux : List (Fin t × Bool × Bool)),
        vs.length = s ∧ vs.Nodup ∧ (∀ v ∈ vs, ρ v = none) ∧ aux.length = s ∧
        ∀ τ : MonRestrict N, SameOnes ρ τ → decodeAux F t τ none aux = some vs := by
  intro fuel
  induction fuel with
  | zero =>
      intro ρ s hs
      simp only [canonTree, DecTree.depth, Nat.le_zero] at hs
      subst hs
      exact ⟨[], [], rfl, List.nodup_nil, fun _ h => by simp at h, rfl, fun _ _ => rfl⟩
  | succ fuel ih =>
      intro ρ s hs
      by_cases hs0 : s = 0
      · subst hs0
        exact ⟨[], [], rfl, List.nodup_nil, fun _ h => by simp at h, rfl, fun _ _ => rfl⟩
      · simp only [canonTree] at hs
        cases hfind : firstUnsatClause F ρ with
        | none =>
            rw [hfind] at hs
            simp [DecTree.depth] at hs
            omega
        | some C =>
            rw [hfind] at hs
            have hCF : C ∈ F := List.mem_of_find?_eq_some hfind
            have hCt : C.length ≤ t := hw C hCF
            let U := (C.filter fun v => decide (ρ v = none)).dedup
            have hUsub : ∀ v ∈ U, v ∈ C := fun v hv =>
              List.mem_of_mem_filter ((List.mem_dedup).mp hv)
            have hUstar : ∀ v ∈ U, ρ v = none := fun v hv =>
              of_decide_eq_true (List.mem_filter.mp ((List.mem_dedup).mp hv)).2
            have hUnd : U.Nodup := List.nodup_dedup _
            cases hU : U with
            | nil =>
                simp only [U, hU, DecTree.depth] at hs
                omega
            | cons u us =>
                have hs' : s ≤ (branchList (u :: us) (fun ρ' => canonTree F fuel ρ') ρ).depth := by
                  simpa [U, hU] using hs
                rcases branchList_depth_ge (u :: us) (fun ρ' => canonTree F fuel ρ') ρ s hs' with
                  hle | ⟨hlt, β, hβlen, hcd⟩
                · let vs := (u :: us).take s
                  have hvs_sub : ∀ v ∈ vs, v ∈ C := fun v hv =>
                    hUsub v (by rw [hU]; exact List.mem_of_mem_take hv)
                  obtain ⟨aux, halen, hdec⟩ := exists_aux_partial_block F C hCt vs hvs_sub
                  refine ⟨vs, aux, ?_, ?_, ?_, ?_, ?_⟩
                  · simp only [vs, List.length_take]; exact Nat.min_eq_left hle
                  · exact (hU ▸ hUnd).take
                  · intro v hv
                    exact hUstar v (by rw [hU]; exact List.mem_of_mem_take hv)
                  · rw [halen]; simp only [vs, List.length_take]; exact Nat.min_eq_left hle
                  · intro τ hsame
                    apply hdec τ none
                    rw [Option.none_or, ← firstUnsatClause_congr hsame F, hfind]
                · let ρ₁ := updateList ρ (u :: us) β
                  obtain ⟨vs₂, aux₂, hvs₂len, hvs₂nd, hvs₂star, haux₂len, hdec₂⟩ :=
                    ih ρ₁ (s - (u :: us).length) hcd
                  have hsub1 : ∀ v ∈ u :: us, v ∈ C := fun v hv => hUsub v (by rw [hU]; exact hv)
                  obtain ⟨aux₁, haux₁len, hdec₁⟩ :=
                    exists_aux_full_block F C hCt (u :: us) β (by simp) hβlen hsub1
                  refine ⟨(u :: us) ++ vs₂, aux₁ ++ aux₂, ?_, ?_, ?_, ?_, ?_⟩
                  · rw [List.length_append, hvs₂len]; omega
                  · rw [List.nodup_append]
                    refine ⟨hU ▸ hUnd, hvs₂nd, fun a ha b hb heq => ?_⟩
                    subst heq
                    have hsome := updateList_mem_isSome ρ (u :: us) β hβlen ha
                    have hnone := hvs₂star a hb
                    change (ρ₁ a).isSome = true at hsome
                    rw [hnone] at hsome
                    simp at hsome
                  · intro v hv
                    rcases List.mem_append.mp hv with hv1 | hv2
                    · exact hUstar v (by rw [hU]; exact hv1)
                    · have hnot : v ∉ u :: us := by
                        intro hmem
                        have hsome := updateList_mem_isSome ρ (u :: us) β hβlen hmem
                        have hnone := hvs₂star v hv2
                        change (ρ₁ v).isSome = true at hsome
                        rw [hnone] at hsome; simp at hsome
                      have hnone := hvs₂star v hv2
                      simpa [ρ₁, updateList_of_not_mem ρ (u :: us) β hnot] using hnone
                  · rw [List.length_append, haux₁len, haux₂len]; omega
                  · intro τ hsame
                    have hcur : (none : Option (List (Fin N))).or (firstUnsatClause F τ) = some C := by
                      rw [Option.none_or, ← firstUnsatClause_congr hsame F, hfind]
                    rw [hdec₁ τ none aux₂ hcur]
                    have hsame₁ : SameOnes ρ₁ (updateList τ (u :: us) β) :=
                      sameOnes_updateList hsame (u :: us) β
                    rw [hdec₂ (updateList τ (u :: us) β) hsame₁]
                    rfl

/-- Flip a list of variables `vs` to `some false` in restriction `ρ`. -/
def setAllZero {N : ℕ} (ρ : MonRestrict N) (vs : List (Fin N)) : MonRestrict N :=
  fun i => if i ∈ vs then some false else ρ i

/-- Restore a list of variables `vs` back to `none` (`*`) in restriction `τ`. -/
def restoreStars {N : ℕ} (τ : MonRestrict N) (vs : List (Fin N)) : MonRestrict N :=
  fun i => if i ∈ vs then none else τ i

private theorem sameOnes_setAllZero {N : ℕ} (ρ : MonRestrict N) (vs : List (Fin N))
    (hstar : ∀ v ∈ vs, ρ v = none) :
    SameOnes ρ (setAllZero ρ vs) := by
  intro i
  unfold setAllZero
  by_cases hi : i ∈ vs
  · simp [hi, hstar i hi]
  · simp [hi]

private theorem restoreStars_setAllZero {N : ℕ} (ρ : MonRestrict N) (vs : List (Fin N))
    (hstar : ∀ v ∈ vs, ρ v = none) :
    restoreStars (setAllZero ρ vs) vs = ρ := by
  funext i
  unfold restoreStars setAllZero
  by_cases hi : i ∈ vs
  · simp [hi, hstar i hi]
  · simp [hi]

private theorem setAllZero_mem_resSpace {N M a b s : ℕ} {ρ : MonRestrict N}
    (hρ : ρ ∈ ResSpace N M a b) {vs : List (Fin N)}
    (hlen : vs.length = s) (hnd : vs.Nodup) (hstar : ∀ v ∈ vs, ρ v = none) :
    setAllZero ρ vs ∈ ResSpace N (M - s) (a + s) b := by
  rw [ResSpace, Finset.mem_filter] at hρ ⊢
  rcases hρ with ⟨_, hM, ha, hb⟩
  have hvsCard : vs.toFinset.card = s := by
    rw [List.toFinset_card_of_nodup hnd, hlen]
  have hsubS : vs.toFinset ⊆ ρ.stars := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstar v (List.mem_toFinset.mp hv)⟩
  have hdisjZ : Disjoint vs.toFinset ρ.zeroVars := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h0 := (Finset.mem_filter.mp hv2).2
    rw [hstar v (List.mem_toFinset.mp hv1)] at h0
    simp at h0
  have hS : (setAllZero ρ vs).stars = ρ.stars \ vs.toFinset := by
    ext i
    rw [MonRestrict.stars, MonRestrict.stars, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, setAllZero, List.mem_toFinset]
    by_cases hi : i ∈ vs <;> simp [hi]
  have hZ : (setAllZero ρ vs).zeroVars = ρ.zeroVars ∪ vs.toFinset := by
    ext i
    rw [MonRestrict.zeroVars, MonRestrict.zeroVars, Finset.mem_union, Finset.mem_filter,
      Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, setAllZero, List.mem_toFinset]
    by_cases hi : i ∈ vs <;> simp [hi]
  have hO : (setAllZero ρ vs).oneVars = ρ.oneVars := by
    ext i
    rw [MonRestrict.oneVars, MonRestrict.oneVars, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, setAllZero]
    by_cases hi : i ∈ vs
    · simp [hi, hstar i hi]
    · simp [hi]
  refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
  · rw [hS, Finset.card_sdiff, Finset.inter_eq_left.mpr hsubS, hM, hvsCard]
  · rw [hZ, Finset.card_union_of_disjoint hdisjZ.symm, ha, hvsCard]
  · rw [hO, hb]

/-- **Exact-Count Balanced Monotone `t`-CNF Switching Lemma (Boppana 1986 / Razborov Encoding):**
For any monotone CNF `F` of clause width `≤ t`, any `M + a + b = N`, and any depth threshold `s`,
`(a + 1) ^ s * |{ρ ∈ ResSpace N M a b | s ≤ (canonTree F (M + 1) ρ).depth}| ≤
  (4 * t * M) ^ s * |ResSpace N M a b|`. -/
theorem monotone_cnf_switching_lemma {N M a b t s : ℕ} (hsum : M + a + b = N)
    (F : List (List (Fin N))) (hw : ∀ C ∈ F, C.length ≤ t) :
    (a + 1) ^ s * ((ResSpace N M a b).filter fun ρ => s ≤ (canonTree F (M + 1) ρ).depth).card ≤
      (4 * t * M) ^ s * (ResSpace N M a b).card := by
  by_cases hsM : s ≤ M
  · let Bad := (ResSpace N M a b).filter fun ρ => s ≤ (canonTree F (M + 1) ρ).depth
    let Aux := Fin s → Fin t × Bool × Bool
    have henc_exists : ∀ ρ ∈ Bad,
        ∃ p : MonRestrict N × Aux,
          p.1 ∈ ResSpace N (M - s) (a + s) b ∧
          (decodeAux F t p.1 none (List.ofFn p.2)).map (restoreStars p.1) = some ρ := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨vs, aux, hvslen, hvsnd, hvsstar, hauxlen, hdec⟩ :=
        extract_canon_witness F hw (M + 1) ρ s hρ.2
      let auxFn : Aux := fun i => aux[i.1]'(by omega)
      have hofFn : List.ofFn auxFn = aux := by
        apply List.ext_getElem
        · simp [hauxlen]
        · intro i h1 h2; simp [auxFn]
      refine ⟨(setAllZero ρ vs, auxFn), setAllZero_mem_resSpace hρ.1 hvslen hvsnd hvsstar, ?_⟩
      rw [hofFn, hdec (setAllZero ρ vs) (sameOnes_setAllZero ρ vs hvsstar)]
      simp [restoreStars_setAllZero ρ vs hvsstar]
    by_cases hs0 : s = 0
    · subst hs0
      simp
    · by_cases ht0 : t = 0
      · subst ht0
        have hBadEmpty : Bad = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro ρ hρ
          rw [Finset.mem_filter] at hρ
          obtain ⟨vs, aux, _, _, _, hauxlen, _⟩ := extract_canon_witness F hw (M + 1) ρ s hρ.2
          have hne : aux ≠ [] := by intro h; simp [h] at hauxlen; omega
          cases aux with
          | nil => exact hne rfl
          | cons a₀ _ => exact Fin.elim0 a₀.1
        change (a + 1) ^ s * Bad.card ≤ _
        rw [hBadEmpty, Finset.card_empty, mul_zero]; exact Nat.zero_le _
      · have htpos : 0 < t := Nat.pos_of_ne_zero ht0
        let enc' : MonRestrict N → MonRestrict N × Aux := fun ρ =>
          if h : ρ ∈ Bad then Classical.choose (henc_exists ρ h)
          else (ρ, fun _ => (⟨0, htpos⟩, false, false))
        have hcardBad : Bad.card ≤ (ResSpace N (M - s) (a + s) b).card * (4 * t) ^ s := by
          have hle_prod : Bad.card ≤
              ((ResSpace N (M - s) (a + s) b) ×ˢ (Finset.univ : Finset Aux)).card := by
            apply Finset.card_le_card_of_injOn enc'
            · intro ρ hρ
              simp only [Finset.mem_coe] at hρ ⊢
              simp only [enc', hρ, ↓reduceDIte, Finset.mem_product, Finset.mem_univ, and_true]
              exact (Classical.choose_spec (henc_exists ρ hρ)).1
            · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
              simp only [Finset.mem_coe] at hρ₁ hρ₂
              have hspec₁ := (Classical.choose_spec (henc_exists ρ₁ hρ₁)).2
              have hspec₂ := (Classical.choose_spec (henc_exists ρ₂ hρ₂)).2
              have heq' : Classical.choose (henc_exists ρ₁ hρ₁) =
                  Classical.choose (henc_exists ρ₂ hρ₂) := by
                simpa [enc', hρ₁, hρ₂] using heq
              rw [heq'] at hspec₁
              rw [hspec₁] at hspec₂
              exact Option.some.inj hspec₂
          have hcardAux : (Finset.univ : Finset Aux).card = (4 * t) ^ s := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_prod,
              Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
            ring
          rw [Finset.card_product, hcardAux] at hle_prod
          exact hle_prod
        calc (a + 1) ^ s * Bad.card
            ≤ (a + 1) ^ s * ((ResSpace N (M - s) (a + s) b).card * (4 * t) ^ s) :=
              Nat.mul_le_mul_left _ hcardBad
          _ = ((ResSpace N (M - s) (a + s) b).card * (a + 1) ^ s) * (4 * t) ^ s := by ring
          _ ≤ ((ResSpace N M a b).card * M ^ s) * (4 * t) ^ s :=
              Nat.mul_le_mul_right _ (card_resSpace_step_mul hsum hsM)
          _ = (4 * t * M) ^ s * (ResSpace N M a b).card := by
              rw [mul_pow]; ring
  · have hBadEmpty : ((ResSpace N M a b).filter fun ρ => s ≤ (canonTree F (M + 1) ρ).depth) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ρ hρ
      rw [Finset.mem_filter, ResSpace, Finset.mem_filter] at hρ
      have hle := canonTree_depth_le_stars F (M + 1) ρ
      rw [hρ.1.2.1] at hle
      omega
    rw [hBadEmpty, Finset.card_empty, mul_zero]
    exact Nat.zero_le _

/-- Decision tree existence predicate: `f|_ρ` is computed by a decision tree of depth `< s`. -/
def HasShallowDT {N : ℕ} (f : (Fin N → Bool) → Bool) (ρ : MonRestrict N) (s : ℕ) : Prop :=
  ∃ T : DecTree N, T.depth < s ∧ ∀ x : Fin N → Bool, T.eval x = f (ρ.apply x)

/-- **Switching Lemma for Monotone `t`-CNFs (Semantic Form):**
If `F : MonCNF N` has clause width `≤ t` and `M + a + b = N`, then the fraction of
restrictions `ρ ∈ ResSpace N M a b` for which `(evalCNF F)|_ρ` has no decision tree of
depth `< s` is at most `(4 * t * M / (a + 1)) ^ s`. -/
theorem monotone_cnf_shallow_dt_switching {N M a b t s : ℕ} (hsum : M + a + b = N)
    (F : MonCNF N) (hw : ∀ C ∈ F, C.card ≤ t) :
    (a + 1) ^ s * ((ResSpace N M a b).filter fun ρ => ¬ HasShallowDT (evalCNF F) ρ s).card ≤
      (4 * t * M) ^ s * (ResSpace N M a b).card := by
  let Fl : List (List (Fin N)) := F.map Finset.toList
  have hwl : ∀ C ∈ Fl, C.length ≤ t := by
    intro C hC
    rcases List.mem_map.mp hC with ⟨S, hSF, rfl⟩
    rw [Finset.length_toList]
    exact hw S hSF
  have hFlEq : Fl.map List.toFinset = F := by
    rw [List.map_map]
    have hcomp : List.toFinset ∘ Finset.toList = @id (Finset (Fin N)) := by
      funext S; exact Finset.toList_toFinset S
    rw [hcomp, List.map_id]
  have hsub : ((ResSpace N M a b).filter fun ρ => ¬ HasShallowDT (evalCNF F) ρ s) ⊆
      ((ResSpace N M a b).filter fun ρ => s ≤ (canonTree Fl (M + 1) ρ).depth) := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ ⊢
    refine ⟨hρ.1, ?_⟩
    by_contra hlt
    push Not at hlt
    have hstars : ρ.stars.card < M + 1 := by
      have hM := (Finset.mem_filter.mp hρ.1).2.1
      omega
    have hev : ∀ x, (canonTree Fl (M + 1) ρ).eval x = evalCNF F (ρ.apply x) := by
      intro x
      have h := canonTree_eval Fl (M + 1) ρ hstars x
      rwa [hFlEq] at h
    exact hρ.2 ⟨canonTree Fl (M + 1) ρ, hlt, hev⟩
  calc (a + 1) ^ s * ((ResSpace N M a b).filter fun ρ => ¬ HasShallowDT (evalCNF F) ρ s).card
      ≤ (a + 1) ^ s * ((ResSpace N M a b).filter fun ρ => s ≤ (canonTree Fl (M + 1) ρ).depth).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ ≤ (4 * t * M) ^ s * (ResSpace N M a b).card :=
        monotone_cnf_switching_lemma hsum Fl hwl

/-- Negate the leaf outputs and flip branch directions of a decision tree (De Morgan dual). -/
def DecTree.dual {n : ℕ} : DecTree n → DecTree n
  | .leaf b => .leaf (!b)
  | .branch i lo hi => .branch i hi.dual lo.dual

private theorem DecTree.dual_depth {n : ℕ} (T : DecTree n) : T.dual.depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | branch _ lo hi ihLo ihHi =>
      simp only [DecTree.dual, DecTree.depth, ihLo, ihHi, max_comm]

private theorem DecTree.dual_eval {n : ℕ} (T : DecTree n) (x : Fin n → Bool) :
    T.dual.eval x = !T.eval (fun i => !x i) := by
  induction T with
  | leaf b => rfl
  | branch i lo hi ihLo ihHi =>
      simp only [DecTree.dual, DecTree.eval]
      by_cases hxi : x i = true <;> simp [hxi, ihLo, ihHi]

private theorem flipRestrict_apply_not {N : ℕ} (ρ : MonRestrict N) (x : Fin N → Bool) :
    (flipRestrict ρ).apply (fun i => !x i) = fun i => !(ρ.apply x i) := by
  funext i
  unfold flipRestrict MonRestrict.apply
  cases hρ : ρ i with
  | none => simp [hρ]
  | some b => cases b <;> simp [hρ]

/-- **Switching Lemma for Monotone `t`-DNFs (Exact Dual via `flipRestrict`):**
If `F : MonDNF N` has term width `≤ t` and `M + a + b = N`, then the fraction of
restrictions `ρ ∈ ResSpace N M a b` for which `(evalDNF F)|_ρ` has no decision tree of
depth `< s` is at most `(4 * t * M / (b + 1)) ^ s`. -/
theorem monotone_dnf_shallow_dt_switching {N M a b t s : ℕ} (hsum : M + a + b = N)
    (F : MonDNF N) (hw : ∀ T ∈ F, T.card ≤ t) :
    (b + 1) ^ s * ((ResSpace N M a b).filter fun ρ => ¬ HasShallowDT (evalDNF F) ρ s).card ≤
      (4 * t * M) ^ s * (ResSpace N M a b).card := by
  have hdt_iff : ∀ ρ : MonRestrict N,
      HasShallowDT (evalDNF F) ρ s ↔ HasShallowDT (evalCNF F) (flipRestrict ρ) s := by
    intro ρ
    constructor
    · rintro ⟨T, hTd, hTev⟩
      refine ⟨T.dual, by rwa [DecTree.dual_depth], fun x => ?_⟩
      rw [DecTree.dual_eval, hTev, evalDNF_eq_not_evalCNF_not, Bool.not_not]
      congr 1
      have h := flipRestrict_apply_not ρ (fun i => !x i)
      simp only [Bool.not_not] at h
      exact h.symm
    · rintro ⟨T, hTd, hTev⟩
      refine ⟨T.dual, by rwa [DecTree.dual_depth], fun x => ?_⟩
      rw [DecTree.dual_eval, hTev, flipRestrict_apply_not, evalDNF_eq_not_evalCNF_not]
  have hbij : ((ResSpace N M a b).filter fun ρ => ¬ HasShallowDT (evalDNF F) ρ s).card =
      ((ResSpace N M b a).filter fun ρ => ¬ HasShallowDT (evalCNF F) ρ s).card := by
    apply Finset.card_bij (fun ρ _ => flipRestrict ρ)
    · intro ρ hρ
      rw [Finset.mem_filter, ResSpace, Finset.mem_filter] at hρ ⊢
      obtain ⟨hs, hz, ho⟩ := flipRestrict_sets ρ
      exact ⟨⟨Finset.mem_univ _, by rw [hs]; exact hρ.1.2.1,
        by rw [hz]; exact hρ.1.2.2.2, by rw [ho]; exact hρ.1.2.2.1⟩,
        fun h => hρ.2 ((hdt_iff ρ).mpr h)⟩
    · intro ρ₁ _ ρ₂ _ heq
      have := congrArg flipRestrict heq
      simpa using this
    · intro ρ hρ
      rw [Finset.mem_filter, ResSpace, Finset.mem_filter] at hρ
      obtain ⟨hs, hz, ho⟩ := flipRestrict_sets ρ
      refine ⟨flipRestrict ρ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [hs]; exact hρ.1.2.1, by rw [hz]; exact hρ.1.2.2.2, by rw [ho]; exact hρ.1.2.2.1⟩,
        fun h => hρ.2 (by have := (hdt_iff (flipRestrict ρ)).mp h; simpa using this)⟩,
        flipRestrict_involutive ρ⟩
  rw [hbij, card_resSpace_symm]
  exact monotone_cnf_shallow_dt_switching (by omega) F hw

/-! ## Section 5: Width-`t` Monotone DAGs and Iterative Depth-Collapse -/
/-! ## Section 4: Height-2 Termination, `Mon2DAG` Switching Collapse, and Round-0 Trimming -/

/-- **Height-2 Termination Lemma:**
Any well-formed `Mon2DAG (2 * K + 1)` of depth `≤ 2` and bottom width `≤ t` (`1 ≤ t`, `2 * t ≤ K`)
computing `MAJ_{2K + 1} = Th_{K + 1}^{2K + 1}` has at least `2 ^ (K / (2 * t))` gates. -/
theorem mon2DAG_depth2_maj_lb {K t : ℕ} (ht : 1 ≤ t) (hKt : 2 * t ≤ K)
    (C : Mon2DAG (2 * K + 1)) (hwf : C.WellFormed) (hw : C.WidthLe t) (hd : C.depth ≤ 2)
    (hcomp : ∀ x : Fin (2 * K + 1) → Bool, C.eval x = thK (2 * K + 1) (K + 1) x) :
    2 ^ (K / (2 * t)) ≤ C.gates.length := by
  have hout : C.output < C.gates.length := by
    rcases hwf.2 with h0 | hlt
    · exfalso
      have h1 := hcomp (fun _ => true)
      have h0' : C.eval (fun _ => true) = false := by
        unfold Mon2DAG.eval Mon2DAG.evalAll
        have hempty : C.gates = [] := List.eq_nil_of_length_eq_zero h0
        simp [hempty]
      rw [h0'] at h1
      have hmaj : thK (2 * K + 1) (K + 1) (fun _ => true) = true := by
        unfold thK hammingWeight
        simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]
        exact decide_eq_true (by omega)
      rw [hmaj] at h1
      exact Bool.noConfusion h1
    · exact hlt
  have hmain : ∀ (C' : Mon2DAG (2 * K + 1)), C'.WellFormed → C'.WidthLe t → C'.depth ≤ 2 →
      (hout' : C'.output < C'.gates.length) → (C'.gates[C'.output]'hout').isOr = true →
      (∀ x, C'.eval x = thK (2 * K + 1) (K + 1) x) → 2 ^ (K / (2 * t)) ≤ C'.gates.length := by
    intro C' hwf' hw' hd' hout' hisOr hcomp'
    let out := C'.gates[C'.output]'hout'
    have hchild_wires : ∀ j ∈ out.wires, (hj : j < C'.gates.length) → (C'.gates[j]'hj).wires = [] := by
      intro j hjOut hjLen
      by_contra hne
      obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hne
      have hkLen : k < C'.gates.length := lt_trans (hwf'.1 j hjLen k hk) hjLen
      have hdk : 1 ≤ (Mon2DAG.depths C'.gates).getD k 0 := mon2DAG_depths_pos C' hwf' k hkLen
      have hdj : 2 ≤ (Mon2DAG.depths C'.gates).getD j 0 := by
        have hlen : (Mon2DAG.depths C'.gates).length = C'.gates.length := by
          unfold Mon2DAG.depths; rw [foldl_append_length]; simp
        have hj' : j < (Mon2DAG.depths C'.gates).length := hlen ▸ hjLen
        simp only [List.getD, List.getElem?_eq_getElem hj', Option.getD_some]
        rw [mon2DAG_depths_getElem C' hwf' j hjLen]
        unfold Mon2Gate.depthStep
        have hge := foldl_max_map_ge_mem (C'.gates[j]'hjLen).wires
          (fun m => (Mon2DAG.depths C'.gates).getD m 0) 0 hk
        omega
      have hdout : 3 ≤ (Mon2DAG.depths C'.gates).getD C'.output 0 := by
        have hlen : (Mon2DAG.depths C'.gates).length = C'.gates.length := by
          unfold Mon2DAG.depths; rw [foldl_append_length]; simp
        have ho' : C'.output < (Mon2DAG.depths C'.gates).length := hlen ▸ hout'
        simp only [List.getD, List.getElem?_eq_getElem ho', Option.getD_some]
        rw [mon2DAG_depths_getElem C' hwf' C'.output hout']
        unfold Mon2Gate.depthStep
        have hge := foldl_max_map_ge_mem (C'.gates[C'.output]'hout').wires
          (fun m => (Mon2DAG.depths C'.gates).getD m 0) 0 hjOut
        omega
      have hle := mon2DAG_depth_getD_le C' C'.output hout'
      omega
    have hout_eval : ∀ x, C'.eval x = (evalDNF out.base x ||
        out.wires.any fun j => (Mon2DAG.evalAll C'.gates x).getD j false) := by
      intro x
      unfold Mon2DAG.eval
      have hl : C'.output < (Mon2DAG.evalAll C'.gates x).length := by
        unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp; omega
      simp only [List.getD, List.getElem?_eq_getElem hl, Option.getD_some]
      rw [mon2DAG_evalAll_getElem C' hwf' x C'.output hout']
      simp [Mon2Gate.evalStep, out, hisOr]
    have hno_small_term : ∀ S : Finset (Fin (2 * K + 1)), S.card ≤ t →
        (andTerm S (indicator S) = true → C'.eval (indicator S) = true) → False := by
      intro S hSc himp
      have htr : andTerm S (indicator S) = true :=
        decide_eq_true (fun i hi => decide_eq_true hi)
      have hev := himp htr
      rw [hcomp', thK, hammingWeight_indicator] at hev
      have hge := of_decide_eq_true hev
      omega
    have hout_base_empty : ∀ T ∈ out.base, False := by
      intro T hT
      have hTc : T.card ≤ t := hw' out (List.getElem_mem hout') T hT
      exact hno_small_term T hTc (fun htr => by
        rw [hout_eval, Bool.or_eq_true]
        left
        rw [evalDNF_eq_true_iff]
        exact ⟨T, hT, htr⟩)
    let cnfIdxs : List ℕ :=
      out.wires.dedup.filter fun j =>
        if h : j < C'.gates.length then !(C'.gates[j]'h).isOr else false
    let Fs : List (MonCNF (2 * K + 1)) :=
      cnfIdxs.filterMap fun j =>
        if h : j < C'.gates.length then some (C'.gates[j]'h).base else none
    have hFs_len : Fs.length ≤ C'.gates.length := by
      have hnd : cnfIdxs.Nodup := (List.nodup_dedup _).filter _
      have hsub : cnfIdxs.toFinset ⊆ Finset.range C'.gates.length := by
        intro j hj
        have hmem := List.mem_toFinset.mp hj
        have hpred := (List.mem_filter.mp hmem).2
        by_cases hlt : j < C'.gates.length
        · exact Finset.mem_range.mpr hlt
        · simp [hlt] at hpred
      calc Fs.length
          ≤ cnfIdxs.length := List.length_filterMap_le _ _
        _ = cnfIdxs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ (Finset.range C'.gates.length).card := Finset.card_le_card hsub
        _ = C'.gates.length := Finset.card_range _
    have hlb : 2 ^ (K / (2 * t)) ≤ Fs.length := by
      apply depth3_widthT_maj_lb ht hKt Fs
      · intro F hF Ccl hCcl
        rcases List.mem_filterMap.mp hF with ⟨j, _, hjSome⟩
        by_cases hlt : j < C'.gates.length
        · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hjSome
          subst hjSome
          exact hw' (C'.gates[j]'hlt) (List.getElem_mem hlt) Ccl hCcl
        · simp [hlt] at hjSome
      · intro F hF x hFx
        rcases List.mem_filterMap.mp hF with ⟨j, hjIdx, hjSome⟩
        by_cases hlt : j < C'.gates.length
        · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hjSome
          subst hjSome
          have hjW : j ∈ out.wires := (List.mem_dedup).mp (List.mem_filter.mp hjIdx).1
          have hjNotOr : (C'.gates[j]'hlt).isOr = false := by
            have hpred := (List.mem_filter.mp hjIdx).2
            simp only [hlt, ↓reduceDIte, Bool.not_eq_true'] at hpred
            exact hpred
          have hjWires : (C'.gates[j]'hlt).wires = [] := hchild_wires j hjW hlt
          have hjVal : (Mon2DAG.evalAll C'.gates x).getD j false = true := by
            have hl : j < (Mon2DAG.evalAll C'.gates x).length := by
              unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp; omega
            simp only [List.getD, List.getElem?_eq_getElem hl, Option.getD_some]
            rw [mon2DAG_evalAll_getElem C' hwf' x j hlt]
            simp [Mon2Gate.evalStep, hjNotOr, hjWires, hFx]
          rw [← hcomp', hout_eval, Bool.or_eq_true]
          right
          exact List.any_eq_true.mpr ⟨j, hjW, hjVal⟩
        · simp [hlt] at hjSome
      · intro x hth
        have hev : C'.eval x = true := by rw [hcomp', hth]
        rw [hout_eval, Bool.or_eq_true] at hev
        rcases hev with hbase | hwire
        · rw [evalDNF_eq_true_iff] at hbase
          rcases hbase with ⟨T, hT, _⟩
          exact absurd hT (hout_base_empty T)
        · rw [List.any_eq_true] at hwire
          rcases hwire with ⟨j, hjW, hjVal⟩
          have hlt : j < C'.gates.length := lt_trans (hwf'.1 C'.output hout' j hjW) hout'
          have hjWires : (C'.gates[j]'hlt).wires = [] := hchild_wires j hjW hlt
          have hl : j < (Mon2DAG.evalAll C'.gates x).length := by
            unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp; omega
          simp only [List.getD, List.getElem?_eq_getElem hl, Option.getD_some] at hjVal
          rw [mon2DAG_evalAll_getElem C' hwf' x j hlt] at hjVal
          cases hjOr : (C'.gates[j]'hlt).isOr
          · simp only [Mon2Gate.evalStep, hjOr, Bool.false_eq_true, ↓reduceIte, hjWires,
              List.all_nil, Bool.and_true] at hjVal
            refine ⟨(C'.gates[j]'hlt).base, ?_, hjVal⟩
            rw [List.mem_filterMap]
            refine ⟨j, ?_, by simp [hlt]⟩
            exact List.mem_filter.mpr ⟨(List.mem_dedup).mpr hjW, by simp [hlt, hjOr]⟩
          · simp only [Mon2Gate.evalStep, hjOr, ↓reduceIte, hjWires,
              List.any_nil, Bool.or_false] at hjVal
            rw [evalDNF_eq_true_iff] at hjVal
            rcases hjVal with ⟨T, hT, _⟩
            exfalso
            have hTc : T.card ≤ t := hw' (C'.gates[j]'hlt) (List.getElem_mem hlt) T hT
            apply hno_small_term T hTc
            intro htr
            rw [hout_eval, Bool.or_eq_true]
            right
            refine List.any_eq_true.mpr ⟨j, hjW, ?_⟩
            have hl' : j < (Mon2DAG.evalAll C'.gates (indicator T)).length := by
              unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp; omega
            simp only [List.getD, List.getElem?_eq_getElem hl', Option.getD_some]
            rw [mon2DAG_evalAll_getElem C' hwf' (indicator T) j hlt]
            simp only [Mon2Gate.evalStep, hjOr, ↓reduceIte, Bool.or_eq_true]
            left
            exact (evalDNF_eq_true_iff _ _).mpr ⟨T, hT, htr⟩
    exact le_trans hlb hFs_len
  cases hisOr : (C.gates[C.output]'hout).isOr
  · have hwfD := mon2DAG_dual_wf C hwf
    have hwD := mon2DAG_dual_width C hw
    have hdD : C.dual.depth ≤ 2 := by
      unfold Mon2DAG.depth; rw [mon2DAG_dual_depths C hwf]; exact hd
    have houtD : C.dual.output < C.dual.gates.length := by simpa [Mon2DAG.dual] using hout
    have hisOrD : (C.dual.gates[C.dual.output]'houtD).isOr = true := by
      simp [Mon2DAG.dual, hisOr]
    have hcompD : ∀ x, C.dual.eval x = thK (2 * K + 1) (K + 1) x := by
      intro x
      rw [mon2DAG_dual_eval C hwf hout x, hcomp, thK_balanced_self_dual, Bool.not_not]
    have hres := hmain C.dual hwfD hwD hdD houtD hisOrD hcompD
    simpa [Mon2DAG.dual] using hres
  · exact hmain C hwf hw hd hout hisOr hcomp

/-- **Switching Step (`Mon2DAG` Depth Reduction by 1):**
Given a well-formed `Mon2DAG (2 * K + 1)` of depth `≤ h + 1` (`h ≥ 2`), width `≤ t` (`1 ≤ t`),
and `C.gates.length < 2 ^ t` computing `MAJ_{2K + 1}` with `32 * t ≤ K`, there exists a
well-formed `Mon2DAG (2 * (K / (32 * t)) + 1)` of depth `≤ h`, width `≤ t`, and at most
`C.gates.length` gates computing `MAJ_{2 * (K / (32 * t)) + 1}`. -/
theorem collapse_mon2DAG_step {K t h : ℕ} (hh : 1 ≤ h) (ht : 1 ≤ t) (hK : 32 * t ≤ K)
    (C : Mon2DAG (2 * K + 1)) (hwf : C.WellFormed) (hw : C.WidthLe t)
    (hsz : C.gates.length < 2 ^ t) (hd : C.depth ≤ h + 1)
    (hcomp : ∀ x : Fin (2 * K + 1) → Bool, C.eval x = thK (2 * K + 1) (K + 1) x) :
    ∃ C' : Mon2DAG (2 * (K / (32 * t)) + 1),
      C'.WellFormed ∧ C'.WidthLe t ∧ C'.gates.length ≤ C.gates.length ∧ C'.depth ≤ h ∧
      ∀ y, C'.eval y = thK (2 * (K / (32 * t)) + 1) (K / (32 * t) + 1) y := by
  let K' : ℕ := K / (32 * t)
  let N : ℕ := 2 * K + 1
  let M : ℕ := 2 * K' + 1
  let a : ℕ := K - K'
  have hK'1 : 1 ≤ K' := Nat.div_pos hK (by omega)
  have hK'mul : 32 * t * K' ≤ K := Nat.mul_div_le K (32 * t)
  have hK'le : K' ≤ K := by nlinarith
  have hsum : M + a + a = N := by omega
  have h8tM : 8 * t * M ≤ a + 1 := by
    have hM3 : M ≤ 3 * K' := by omega
    have h3 : K' ≤ t * K' := Nat.le_mul_of_pos_left K' (by omega)
    have h1 : 8 * t * M ≤ 24 * t * K' := by nlinarith
    have h2 : 24 * t * K' + K' ≤ 32 * t * K' := by nlinarith
    omega
  let gateFn (i : Fin C.gates.length) : (Fin N → Bool) → Bool :=
    if (C.gates[i.1]'i.2).isOr then evalDNF (C.gates[i.1]'i.2).base
    else evalCNF (C.gates[i.1]'i.2).base
  let bad (i : Fin C.gates.length) : Finset (MonRestrict N) :=
    Finset.univ.filter fun ρ => ¬ HasShallowDT (gateFn i) ρ t
  have hper : ∀ i ∈ (Finset.univ : Finset (Fin C.gates.length)),
      2 ^ t * ((ResSpace N M a a).filter fun ρ => ρ ∈ bad i).card ≤
      1 * (ResSpace N M a a).card := by
    intro i _
    have hfiltEq : ((ResSpace N M a a).filter fun ρ => ρ ∈ bad i) =
        ((ResSpace N M a a).filter fun ρ => ¬ HasShallowDT (gateFn i) ρ t) := by
      ext ρ; simp [bad]
    rw [hfiltEq, one_mul]
    have hsw : (a + 1) ^ t * ((ResSpace N M a a).filter fun ρ => ¬ HasShallowDT (gateFn i) ρ t).card ≤
        (4 * t * M) ^ t * (ResSpace N M a a).card := by
      unfold gateFn
      cases hisOr : (C.gates[i.1]'i.2).isOr
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact monotone_cnf_shallow_dt_switching hsum (C.gates[i.1]'i.2).base
          (hw (C.gates[i.1]'i.2) (List.getElem_mem i.2))
      · simp only [↓reduceIte]
        exact monotone_dnf_shallow_dt_switching hsum (C.gates[i.1]'i.2).base
          (hw (C.gates[i.1]'i.2) (List.getElem_mem i.2))
    have hpos : 0 < (4 * t * M) ^ t := pow_pos (by positivity) t
    have hmul : (2 ^ t * ((ResSpace N M a a).filter fun ρ => ¬ HasShallowDT (gateFn i) ρ t).card) *
        (4 * t * M) ^ t ≤ (ResSpace N M a a).card * (4 * t * M) ^ t := by
      calc (2 ^ t * ((ResSpace N M a a).filter fun ρ => ¬ HasShallowDT (gateFn i) ρ t).card) *
            (4 * t * M) ^ t
          = (2 ^ t * (4 * t * M) ^ t) *
            ((ResSpace N M a a).filter fun ρ => ¬ HasShallowDT (gateFn i) ρ t).card := by ac_rfl
        _ = (8 * t * M) ^ t *
            ((ResSpace N M a a).filter fun ρ => ¬ HasShallowDT (gateFn i) ρ t).card := by
              rw [← mul_pow, show 2 * (4 * t * M) = 8 * t * M by ring]
        _ ≤ (a + 1) ^ t *
            ((ResSpace N M a a).filter fun ρ => ¬ HasShallowDT (gateFn i) ρ t).card :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h8tM t)
        _ ≤ (4 * t * M) ^ t * (ResSpace N M a a).card := hsw
        _ = (ResSpace N M a a).card * (4 * t * M) ^ t := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul hpos
  obtain ⟨ρ, hρMem, hρGood⟩ := exists_resSpace_avoid_bad hsum Finset.univ bad (2 ^ t) 1
    (pow_pos (by omega) t) (by simpa using hsz) hper
  have hρM : ρ.stars.card = M := (Finset.mem_filter.mp hρMem).2.1
  have hρO : ρ.oneVars.card = a := (Finset.mem_filter.mp hρMem).2.2.2
  have hcardStars : Fintype.card {i : Fin N // i ∈ ρ.stars} = M := by
    rw [Fintype.card_coe, hρM]
  let e : Fin M ≃ {i : Fin N // i ∈ ρ.stars} := (Fintype.equivFinOfCardEq hcardStars).symm
  have hdt_embed : ∀ i : Fin C.gates.length,
      (∃ D : MonDNF M, (∀ S ∈ D, S.card ≤ t) ∧ ∀ y, evalDNF D y = gateFn i (ρ.embed e y)) ∧
      (∃ F : MonCNF M, (∀ S ∈ F, S.card ≤ t) ∧ ∀ y, evalCNF F y = gateFn i (ρ.embed e y)) := by
    intro i
    have hgood : HasShallowDT (gateFn i) ρ t := by
      have hnot := hρGood i (Finset.mem_univ i)
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      exact hnot
    rcases hgood with ⟨T, hTd, hTev⟩
    have hmono : MonotoneFn (fun y => gateFn i (ρ.embed e y)) := by
      intro y₁ y₂ hy h1
      have hgateMono : MonotoneFn (gateFn i) := by
        unfold gateFn
        cases (C.gates[i.1]'i.2).isOr
        · exact evalCNF_monotone _
        · exact evalDNF_monotone _
      apply hgateMono (ρ.embed e y₁) (ρ.embed e y₂) _ h1
      intro v hv
      by_cases hstar : ρ v = none
      · have he1 : ρ.embed e y₁ v = y₁ (e.symm ⟨v, by simp [MonRestrict.stars, hstar]⟩) := by
          unfold MonRestrict.embed; split
          · next b hρ => rw [hstar] at hρ; cases hρ
          · rfl
        have he2 : ρ.embed e y₂ v = y₂ (e.symm ⟨v, by simp [MonRestrict.stars, hstar]⟩) := by
          unfold MonRestrict.embed; split
          · next b hρ => rw [hstar] at hρ; cases hρ
          · rfl
        rw [he1] at hv; rw [he2]; exact hy _ hv
      · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hstar
        have he1 : ρ.embed e y₁ v = b := by
          unfold MonRestrict.embed; split
          · next b' hρ => rw [hb] at hρ; exact (Option.some.inj hρ).symm
          · next hρ => rw [hb] at hρ; cases hρ
        have he2 : ρ.embed e y₂ v = b := by
          unfold MonRestrict.embed; split
          · next b' hρ => rw [hb] at hρ; exact (Option.some.inj hρ).symm
          · next hρ => rw [hb] at hρ; cases hρ
        rw [he1] at hv; rw [he2]; exact hv
    have hev_embed : ∀ y, (pullDecTree ρ e T).eval y = gateFn i (ρ.embed e y) := by
      intro y
      rw [pullDecTree_eval ρ e T y, hTev (ρ.embed e y), restrict_apply_embed]
    obtain ⟨D, hDw, hDev⟩ := monotone_of_decTree_to_monDNF (pullDecTree ρ e T) _ hmono hev_embed
    obtain ⟨F, hFw, hFev⟩ := monotone_of_decTree_to_monCNF (pullDecTree ρ e T) _ hmono hev_embed
    have hdp : (pullDecTree ρ e T).depth ≤ t := le_trans (pullDecTree_depth_le ρ e T) (le_of_lt hTd)
    exact ⟨⟨D, fun S hS => le_trans (hDw S hS) hdp, hDev⟩,
      ⟨F, fun S hS => le_trans (hFw S hS) hdp, hFev⟩⟩
  let dnfOf (i : Fin C.gates.length) : MonDNF M := Classical.choose (hdt_embed i).1
  let cnfOf (i : Fin C.gates.length) : MonCNF M := Classical.choose (hdt_embed i).2
  let oldD (j : ℕ) : ℕ := (Mon2DAG.depths C.gates).getD j 0
  let mkGate (i : Fin C.gates.length) : Mon2Gate M :=
    let g := C.gates[i.1]'i.2
    if oldD i.1 ≤ 1 then
      { isOr := false, base := [], wires := [] }
    else
      let extraBase : List (Finset (Fin M)) :=
        (g.wires.filter fun j => decide (oldD j ≤ 1)).flatMap fun j =>
          if hj : j < C.gates.length then
            if g.isOr then dnfOf ⟨j, hj⟩ else cnfOf ⟨j, hj⟩
          else []
      { isOr := g.isOr
        base := restrictBase g.isOr ρ e g.base ++ extraBase
        wires := g.wires.filter fun j => decide (2 ≤ oldD j) }
  let C' : Mon2DAG M :=
    { gates := List.ofFn mkGate
      output := C.output }
  have hC'len : C'.gates.length = C.gates.length := by simp [C']
  have hC'wf : C'.WellFormed := by
    refine ⟨fun i hi j hj => ?_, ?_⟩
    · have hi' : i < C.gates.length := by rwa [hC'len] at hi
      simp only [C', List.getElem_ofFn, mkGate] at hj
      by_cases hle : oldD i ≤ 1
      · simp [hle] at hj
      · simp only [hle, ↓reduceIte] at hj
        exact hwf.1 i hi' j (List.mem_filter.mp hj).1
    · rw [hC'len]; exact hwf.2
  have hC'w : C'.WidthLe t := by
    intro g hg S hS
    simp only [C', List.mem_ofFn] at hg
    rcases hg with ⟨i, rfl⟩
    simp only [mkGate] at hS
    by_cases hle : oldD i.1 ≤ 1
    · simp [hle] at hS
    · simp only [hle, ↓reduceIte, List.mem_append, List.mem_flatMap] at hS
      rcases hS with h1 | ⟨j, _, hjS⟩
      · exact restrictBase_width _ ρ e _ (hw (C.gates[i.1]'i.2) (List.getElem_mem i.2)) S h1
      · by_cases hjLen : j < C.gates.length
        · simp only [hjLen, ↓reduceDIte] at hjS
          cases hisOr : (C.gates[i.1]'i.2).isOr
          · simp only [hisOr, Bool.false_eq_true, ↓reduceIte] at hjS
            exact (Classical.choose_spec (hdt_embed ⟨j, hjLen⟩).2).1 S hjS
          · simp only [hisOr, ↓reduceIte] at hjS
            exact (Classical.choose_spec (hdt_embed ⟨j, hjLen⟩).1).1 S hjS
        · simp [hjLen] at hjS
  have hdepth_drop : ∀ i (hi : i < C.gates.length),
      (Mon2DAG.depths C'.gates).getD i 0 ≤ max 1 (oldD i - 1) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
        intro hi
        have hi' : i < C'.gates.length := by rwa [hC'len]
        have hl' : i < (Mon2DAG.depths C'.gates).length := by
          unfold Mon2DAG.depths; rw [foldl_append_length]; simp; omega
        simp only [List.getD, List.getElem?_eq_getElem hl', Option.getD_some]
        rw [mon2DAG_depths_getElem C' hC'wf i hi']
        unfold Mon2Gate.depthStep
        simp only [C', List.getElem_ofFn, mkGate]
        by_cases hle : oldD i ≤ 1
        · simp [hle]
        · simp only [hle, ↓reduceIte]
          have hfold : ((C.gates[i]'hi).wires.filter fun j => decide (2 ≤ oldD j)).foldl
              (fun acc j => max acc ((Mon2DAG.depths C'.gates).getD j 0)) 0 ≤ oldD i - 2 := by
            apply foldl_max_map_le _ _ 0 (oldD i - 2) (Nat.zero_le _)
            intro j hj
            have hjW := (List.mem_filter.mp hj).1
            have hj2 : 2 ≤ oldD j := of_decide_eq_true (List.mem_filter.mp hj).2
            have hji : j < i := hwf.1 i hi j hjW
            have hih := ih j hji (lt_trans hji hi)
            have hdj_le : oldD j + 1 ≤ oldD i := by
              have hli : i < (Mon2DAG.depths C.gates).length := by
                unfold Mon2DAG.depths; rw [foldl_append_length]; simp; omega
              have hget : oldD i = (C.gates[i]'hi).depthStep (Mon2DAG.depths C.gates) := by
                simp only [oldD, List.getD, List.getElem?_eq_getElem hli, Option.getD_some]
                exact mon2DAG_depths_getElem C hwf i hi
              rw [hget]
              unfold Mon2Gate.depthStep
              have hge := foldl_max_map_ge_mem (C.gates[i]'hi).wires
                (fun k => (Mon2DAG.depths C.gates).getD k 0) 0 hjW
              change oldD j ≤ _ at hge
              omega
            omega
          change 1 + ((C.gates[i]'hi).wires.filter fun j => decide (2 ≤ oldD j)).foldl
              (fun acc j => max acc ((Mon2DAG.depths C'.gates).getD j 0)) 0 ≤ max 1 (oldD i - 1)
          omega
  have hC'd : C'.depth ≤ h := by
    unfold Mon2DAG.depth
    apply bop_foldl_max_le_of_forall _ 0 h (Nat.zero_le _)
    intro d hdmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hdmem
    have hiLen : i < C.gates.length := by
      unfold Mon2DAG.depths at hi; rw [foldl_append_length] at hi; simp [C'] at hi; exact hi
    have h1 := hdepth_drop i hiLen
    simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] at h1
    have h2 := mon2DAG_depth_getD_le C i hiLen
    change oldD i ≤ C.depth at h2
    omega
  have heval_eq : ∀ (y : Fin M → Bool) (i : ℕ) (hi : i < C.gates.length),
      2 ≤ oldD i →
      (Mon2DAG.evalAll C'.gates y).getD i false =
        (Mon2DAG.evalAll C.gates (ρ.embed e y)).getD i false := by
    intro y i
    induction i using Nat.strong_induction_on with
    | h i ih =>
        intro hi h2
        have hi' : i < C'.gates.length := by rwa [hC'len]
        have hl1 : i < (Mon2DAG.evalAll C'.gates y).length := by
          unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp [C']; omega
        have hl2 : i < (Mon2DAG.evalAll C.gates (ρ.embed e y)).length := by
          unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp; omega
        simp only [List.getD, List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2,
          Option.getD_some]
        rw [mon2DAG_evalAll_getElem C' hC'wf y i hi',
          mon2DAG_evalAll_getElem C hwf (ρ.embed e y) i hi]
        have hg' : C'.gates[i]'hi' = mkGate ⟨i, hi⟩ := by simp [C']
        rw [hg']
        unfold Mon2Gate.evalStep
        simp only [mkGate, show ¬ oldD i ≤ 1 by omega, ↓reduceIte]
        have hchild1 : ∀ j ∈ (C.gates[i]'hi).wires, oldD j ≤ 1 →
            (hj : j < C.gates.length) →
            (Mon2DAG.evalAll C.gates (ρ.embed e y)).getD j false = gateFn ⟨j, hj⟩ (ρ.embed e y) ∧
            (Mon2DAG.evalAll C.gates (ρ.embed e y)).getD j true = gateFn ⟨j, hj⟩ (ρ.embed e y) := by
          intro j _ hj1 hj
          have hlj : j < (Mon2DAG.evalAll C.gates (ρ.embed e y)).length := by
            unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp; omega
          have hjW : (C.gates[j]'hj).wires = [] := by
            by_contra hne
            obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hne
            have hkLen := lt_trans (hwf.1 j hj k hk) hj
            have hdk := mon2DAG_depths_pos C hwf k hkLen
            have hdj : 2 ≤ oldD j := by
              have hld : j < (Mon2DAG.depths C.gates).length := by
                unfold Mon2DAG.depths; rw [foldl_append_length]; simp; omega
              simp only [oldD, List.getD, List.getElem?_eq_getElem hld, Option.getD_some]
              rw [mon2DAG_depths_getElem C hwf j hj]
              unfold Mon2Gate.depthStep
              have hge := foldl_max_map_ge_mem (C.gates[j]'hj).wires
                (fun m => (Mon2DAG.depths C.gates).getD m 0) 0 hk
              omega
            omega
          simp only [List.getD, List.getElem?_eq_getElem hlj, Option.getD_some]
          rw [mon2DAG_evalAll_getElem C hwf (ρ.embed e y) j hj]
          unfold Mon2Gate.evalStep gateFn
          cases (C.gates[j]'hj).isOr <;> simp [hjW]
        cases hisOr : (C.gates[i]'hi).isOr
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, evalCNF_eq_true_iff, List.mem_append, List.all_eq_true]
          constructor
          · rintro ⟨hbase, hwires⟩
            refine ⟨?_, fun j hjW => ?_⟩
            · rw [← evalCNF_eq_true_iff, ← evalCNF_restrictBase ρ e]
              rw [evalCNF_eq_true_iff]
              exact fun S hS => hbase S (Or.inl hS)
            · have hji := hwf.1 i hi j hjW
              have hjLen := lt_trans hji hi
              by_cases hj1 : oldD j ≤ 1
              · rw [(hchild1 j hjW hj1 hjLen).2]
                rw [← (Classical.choose_spec (hdt_embed ⟨j, hjLen⟩).2).2 y, evalCNF_eq_true_iff]
                intro S hS
                apply hbase S
                right
                rw [List.mem_flatMap]
                refine ⟨j, List.mem_filter.mpr ⟨hjW, decide_eq_true hj1⟩, ?_⟩
                simp [hjLen, cnfOf, hS]
              · have hj2 : 2 ≤ oldD j := by omega
                have hget := hwires j (List.mem_filter.mpr ⟨hjW, decide_eq_true hj2⟩)
                have hlj1 : j < (Mon2DAG.evalAll C'.gates y).length := by
                  unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp [C']; omega
                have hlj2 : j < (Mon2DAG.evalAll C.gates (ρ.embed e y)).length := by
                  unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp; omega
                have hih := ih j hji hjLen hj2
                simp only [List.getD, List.getElem?_eq_getElem hlj1, List.getElem?_eq_getElem hlj2,
                  Option.getD_some] at hih hget ⊢
                rw [← hih]; exact hget
          · rintro ⟨hbase, hwires⟩
            refine ⟨fun S hS => ?_, fun j hjF => ?_⟩
            · rcases hS with hS1 | hS2
              · have h1 := (evalCNF_restrictBase ρ e (C.gates[i]'hi).base y).symm ▸
                  ((evalCNF_eq_true_iff _ _).mpr hbase)
                exact (evalCNF_eq_true_iff _ _).mp h1 S hS1
              · rw [List.mem_flatMap] at hS2
                rcases hS2 with ⟨j, hjF, hSj⟩
                have hjW := (List.mem_filter.mp hjF).1
                have hj1 : oldD j ≤ 1 := of_decide_eq_true (List.mem_filter.mp hjF).2
                have hjLen := lt_trans (hwf.1 i hi j hjW) hi
                simp only [hjLen, ↓reduceDIte] at hSj
                have htrue := hwires j hjW
                rw [(hchild1 j hjW hj1 hjLen).2] at htrue
                have hcnf : evalCNF (cnfOf ⟨j, hjLen⟩) y = true := by
                  rw [(Classical.choose_spec (hdt_embed ⟨j, hjLen⟩).2).2 y]; exact htrue
                exact (evalCNF_eq_true_iff _ _).mp hcnf S hSj
            · have hjW := (List.mem_filter.mp hjF).1
              have hj2 : 2 ≤ oldD j := of_decide_eq_true (List.mem_filter.mp hjF).2
              have hji := hwf.1 i hi j hjW
              have hjLen := lt_trans hji hi
              have hlj1 : j < (Mon2DAG.evalAll C'.gates y).length := by
                unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp [C']; omega
              have hlj2 : j < (Mon2DAG.evalAll C.gates (ρ.embed e y)).length := by
                unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp; omega
              have hih := ih j hji hjLen hj2
              have htrue := hwires j hjW
              simp only [List.getD, List.getElem?_eq_getElem hlj1, List.getElem?_eq_getElem hlj2,
                Option.getD_some] at hih htrue ⊢
              rw [hih]; exact htrue
        · simp only [↓reduceIte]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, evalDNF_eq_true_iff, List.mem_append, List.any_eq_true]
          constructor
          · rintro (⟨S, hS1 | hS2, hSy⟩ | ⟨j, hjF, hjVal⟩)
            · left
              rw [← evalDNF_eq_true_iff, ← evalDNF_restrictBase ρ e]
              exact (evalDNF_eq_true_iff _ _).mpr ⟨S, hS1, hSy⟩
            · right
              rw [List.mem_flatMap] at hS2
              rcases hS2 with ⟨j, hjF, hSj⟩
              have hjW := (List.mem_filter.mp hjF).1
              have hj1 : oldD j ≤ 1 := of_decide_eq_true (List.mem_filter.mp hjF).2
              have hjLen := lt_trans (hwf.1 i hi j hjW) hi
              simp only [hjLen, ↓reduceDIte] at hSj
              refine ⟨j, hjW, ?_⟩
              rw [(hchild1 j hjW hj1 hjLen).1, ← (Classical.choose_spec (hdt_embed ⟨j, hjLen⟩).1).2 y]
              exact (evalDNF_eq_true_iff _ _).mpr ⟨S, hSj, hSy⟩
            · right
              have hjW := (List.mem_filter.mp hjF).1
              have hj2 : 2 ≤ oldD j := of_decide_eq_true (List.mem_filter.mp hjF).2
              have hji := hwf.1 i hi j hjW
              have hjLen := lt_trans hji hi
              refine ⟨j, hjW, ?_⟩
              rw [← ih j hji hjLen hj2]
              exact hjVal
          · rintro (⟨S, hS, hSy⟩ | ⟨j, hjW, hjVal⟩)
            · left
              have h1 : evalDNF (restrictBase true ρ e (C.gates[i]'hi).base) y = true := by
                rw [evalDNF_restrictBase]
                exact (evalDNF_eq_true_iff _ _).mpr ⟨S, hS, hSy⟩
              rcases (evalDNF_eq_true_iff _ _).mp h1 with ⟨S', hS', hS'y⟩
              exact ⟨S', Or.inl hS', hS'y⟩
            · have hji := hwf.1 i hi j hjW
              have hjLen := lt_trans hji hi
              by_cases hj1 : oldD j ≤ 1
              · left
                rw [(hchild1 j hjW hj1 hjLen).1] at hjVal
                have hdnf : evalDNF (dnfOf ⟨j, hjLen⟩) y = true := by
                  rw [(Classical.choose_spec (hdt_embed ⟨j, hjLen⟩).1).2 y]; exact hjVal
                rcases (evalDNF_eq_true_iff _ _).mp hdnf with ⟨S, hS, hSy⟩
                refine ⟨S, Or.inr ?_, hSy⟩
                rw [List.mem_flatMap]
                refine ⟨j, List.mem_filter.mpr ⟨hjW, decide_eq_true hj1⟩, ?_⟩
                simp [hjLen, dnfOf, hS]
              · right
                have hj2 : 2 ≤ oldD j := by omega
                refine ⟨j, List.mem_filter.mpr ⟨hjW, decide_eq_true hj2⟩, ?_⟩
                rw [ih j hji hjLen hj2]
                exact hjVal
  have hout : C.output < C.gates.length := by
    rcases hwf.2 with h0 | hlt
    · exfalso
      have h1 := hcomp (fun _ => true)
      have hempty : C.gates = [] := List.eq_nil_of_length_eq_zero h0
      have h0' : C.eval (fun _ => true) = false := by simp [Mon2DAG.eval, Mon2DAG.evalAll, hempty]
      rw [h0'] at h1
      have hmaj : thK (2 * K + 1) (K + 1) (fun _ => true) = true := by
        unfold thK hammingWeight
        simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]
        exact decide_eq_true (by omega)
      rw [hmaj] at h1; exact Bool.noConfusion h1
    · exact hlt
  have hout2 : 2 ≤ oldD C.output := by
    by_contra hlt2
    have hle1 : oldD C.output ≤ 1 := by omega
    have houtW : (C.gates[C.output]'hout).wires = [] := by
      by_contra hne
      obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hne
      have hkLen := lt_trans (hwf.1 C.output hout k hk) hout
      have hdk := mon2DAG_depths_pos C hwf k hkLen
      have hld : C.output < (Mon2DAG.depths C.gates).length := by
        unfold Mon2DAG.depths; rw [foldl_append_length]; simp; omega
      have hdo : 2 ≤ oldD C.output := by
        simp only [oldD, List.getD, List.getElem?_eq_getElem hld, Option.getD_some]
        rw [mon2DAG_depths_getElem C hwf C.output hout]
        unfold Mon2Gate.depthStep
        have hge := foldl_max_map_ge_mem (C.gates[C.output]'hout).wires
          (fun m => (Mon2DAG.depths C.gates).getD m 0) 0 hk
        omega
      omega
    have hev_out : ∀ x, C.eval x =
        if (C.gates[C.output]'hout).isOr then evalDNF (C.gates[C.output]'hout).base x
        else evalCNF (C.gates[C.output]'hout).base x := by
      intro x
      unfold Mon2DAG.eval
      have hl : C.output < (Mon2DAG.evalAll C.gates x).length := by
        unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp; omega
      simp only [List.getD, List.getElem?_eq_getElem hl, Option.getD_some]
      rw [mon2DAG_evalAll_getElem C hwf x C.output hout]
      unfold Mon2Gate.evalStep
      cases (C.gates[C.output]'hout).isOr <;> simp [houtW]
    cases hisOr : (C.gates[C.output]'hout).isOr
    · have h0 := hcomp (fun _ => false)
      rw [hev_out, hisOr] at h0
      simp only [Bool.false_eq_true, ↓reduceIte] at h0
      have hmaj0 : thK (2 * K + 1) (K + 1) (fun _ => false) = false := by
        unfold thK hammingWeight
        simp only [Bool.false_eq_true, Finset.filter_false, Finset.card_empty]
        exact decide_eq_false (by omega)
      rw [hmaj0] at h0
      have hne : (C.gates[C.output]'hout).base ≠ [] := by
        intro hemp; rw [hemp] at h0; simp [evalCNF] at h0
      obtain ⟨S, hS⟩ := List.exists_mem_of_ne_nil _ hne
      have hSc : S.card ≤ t := hw (C.gates[C.output]'hout) (List.getElem_mem hout) S hS
      have hco := hcomp (coIndicator S)
      rw [hev_out, hisOr] at hco
      simp only [Bool.false_eq_true, ↓reduceIte] at hco
      have hcnf0 : evalCNF (C.gates[C.output]'hout).base (coIndicator S) = false := by
        cases hv : evalCNF (C.gates[C.output]'hout).base (coIndicator S)
        · rfl
        · have hcl := (evalCNF_eq_true_iff _ _).mp hv S hS
          obtain ⟨v, hvS, hvco⟩ := of_decide_eq_true hcl
          exact absurd hvS (of_decide_eq_true hvco)
      rw [hcnf0, thK, hammingWeight_coIndicator] at hco
      have hlt' : 2 * K + 1 - S.card < K + 1 := not_le.mp (of_decide_eq_false hco.symm)
      omega
    · have h1 := hcomp (fun _ => true)
      rw [hev_out, hisOr] at h1
      simp only [↓reduceIte] at h1
      have hmaj1 : thK (2 * K + 1) (K + 1) (fun _ => true) = true := by
        unfold thK hammingWeight
        simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]
        exact decide_eq_true (by omega)
      rw [hmaj1] at h1
      obtain ⟨S, hS, _⟩ := (evalDNF_eq_true_iff _ _).mp h1
      have hSc : S.card ≤ t := hw (C.gates[C.output]'hout) (List.getElem_mem hout) S hS
      have hind := hcomp (indicator S)
      rw [hev_out, hisOr] at hind
      simp only [↓reduceIte] at hind
      have hdnf1 : evalDNF (C.gates[C.output]'hout).base (indicator S) = true :=
        (evalDNF_eq_true_iff _ _).mpr ⟨S, hS, decide_eq_true (fun i hi => decide_eq_true hi)⟩
      rw [hdnf1, thK, hammingWeight_indicator] at hind
      have hge' : K + 1 ≤ S.card := of_decide_eq_true hind.symm
      omega
  refine ⟨C', hC'wf, hC'w, le_of_eq hC'len, hC'd, fun y => ?_⟩
  unfold Mon2DAG.eval
  change (Mon2DAG.evalAll C'.gates y).getD C.output false = _
  rw [heval_eq y C.output hout hout2]
  have hce : (Mon2DAG.evalAll C.gates (ρ.embed e y)).getD C.output false = C.eval (ρ.embed e y) := rfl
  rw [hce, hcomp, thK_restrict_embed, hρO]
  have hsub : K + 1 - a = K' + 1 := by omega
  rw [hsub]

/-- **Boppana (1986) Iterative Monotone Depth-Collapse Theorem:**
Every well-formed `Mon2DAG (2 * K + 1)` of depth `≤ h` (`h ≥ 2`), width `≤ t` (`1 ≤ t`), and
size `< 2 ^ t` computing `MAJ_{2K + 1}` satisfies `K < (32 * t) ^ h`. -/
theorem boppana86_monotone_depth_collapse {h : ℕ} (hh : 2 ≤ h) :
    ∀ {K t : ℕ}, 1 ≤ t →
      ∀ (C : Mon2DAG (2 * K + 1)), C.WellFormed → C.WidthLe t →
        C.gates.length < 2 ^ t → C.depth ≤ h →
        (∀ x : Fin (2 * K + 1) → Bool, C.eval x = thK (2 * K + 1) (K + 1) x) →
        K < (32 * t) ^ h := by
  induction h with
  | zero => omega
  | succ h ih =>
      intro K t ht C hwf hw hsz hd hcomp
      by_cases hh1 : h = 1
      · subst hh1
        by_cases hKt : 2 * t ≤ K
        · have hlb := mon2DAG_depth2_maj_lb ht hKt C hwf hw hd hcomp
          have hlt : 2 ^ (K / (2 * t)) < 2 ^ t := lt_of_le_of_lt hlb hsz
          have hdiv : K / (2 * t) < t := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
          have hKlt : K < 2 * t * t := by
            have := Nat.div_add_mod K (2 * t)
            have := Nat.mod_lt K (show 0 < 2 * t by omega)
            nlinarith
          have hsq : 2 * t * t ≤ (32 * t) ^ 2 := by nlinarith
          exact lt_of_lt_of_le hKlt hsq
        · have h1 : 2 * t ≤ (32 * t) ^ 2 := by nlinarith
          exact lt_of_lt_of_le (Nat.lt_of_not_le hKt) h1
      · have hh2 : 2 ≤ h := by omega
        by_cases hK32 : 32 * t ≤ K
        · obtain ⟨C', hwf', hw', hlen', hd', hcomp'⟩ :=
            collapse_mon2DAG_step (by omega) ht hK32 C hwf hw hsz hd hcomp
          have hdiv : K / (32 * t) < (32 * t) ^ h :=
            ih hh2 ht C' hwf' hw' (lt_of_le_of_lt hlen' hsz) hd' hcomp'
          have hrem := Nat.div_add_mod K (32 * t)
          have hmod := Nat.mod_lt K (show 0 < 32 * t by omega)
          have hpow : (32 * t) * (32 * t) ^ h = (32 * t) ^ (h + 1) := by rw [pow_succ']
          nlinarith
        · have hge : 32 * t ≤ (32 * t) ^ (h + 1) := by
            calc 32 * t = (32 * t) ^ 1 := (pow_one _).symm
              _ ≤ (32 * t) ^ (h + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega

/-- **Round 0 Trimming (`MonDAG` to `Mon2DAG`):**
Given a well-formed `MonDAG (2 * K + 1)` (`1 ≤ K`) of depth `≤ d` (`d ≥ 3`) with
`C.gates.length * 4 ^ t < 5 ^ t` (`1 ≤ t`) computing `MAJ_{2K + 1}`, there exists a well-formed
`Mon2DAG (2 * (K / 2) + 1)` of depth `≤ d - 1`, width `≤ t`, and at most `C.gates.length` gates
computing `MAJ_{2 * (K / 2) + 1}`. -/
theorem trim_monDAG_to_mon2DAG {K t d : ℕ} (hK : 1 ≤ K) (ht : 1 ≤ t) (hd3 : 3 ≤ d)
    (C : MonDAG (2 * K + 1)) (hwf : C.WellFormed)
    (hsz : C.gates.length * 4 ^ t < 5 ^ t) (hd : C.depth ≤ d)
    (hcomp : ∀ x : Fin (2 * K + 1) → Bool, C.eval x = thK (2 * K + 1) (K + 1) x) :
    ∃ C' : Mon2DAG (2 * (K / 2) + 1),
      C'.WellFormed ∧ C'.WidthLe t ∧ C'.gates.length ≤ C.gates.length ∧ C'.depth ≤ d - 1 ∧
      ∀ y, C'.eval y = thK (2 * (K / 2) + 1) (K / 2 + 1) y := by
  let K₁ : ℕ := K / 2
  let N : ℕ := 2 * K + 1
  let M : ℕ := 2 * K₁ + 1
  let a : ℕ := K - K₁
  have hsum : M + a + a = N := by omega
  have h54 : 5 * (N - a) ≤ 4 * N := by omega
  let bad (i : Fin C.gates.length) : Finset (MonRestrict N) :=
    let g := C.gates[i.1]'i.2
    if t < g.vars.toFinset.card then
      if g.isOr then Finset.univ.filter fun ρ => Disjoint g.vars.toFinset ρ.oneVars
      else Finset.univ.filter fun ρ => Disjoint g.vars.toFinset ρ.zeroVars
    else ∅
  have hper : ∀ i ∈ (Finset.univ : Finset (Fin C.gates.length)),
      5 ^ t * ((ResSpace N M a a).filter fun ρ => ρ ∈ bad i).card ≤
      4 ^ t * (ResSpace N M a a).card := by
    intro i _
    by_cases hgt : t < (C.gates[i.1]'i.2).vars.toFinset.card
    · cases hisOr : (C.gates[i.1]'i.2).isOr
      · have hfilt : ((ResSpace N M a a).filter fun ρ => ρ ∈ bad i) =
            ((ResSpace N M a a).filter fun ρ =>
              Disjoint (C.gates[i.1]'i.2).vars.toFinset ρ.zeroVars) := by
          ext ρ; simp [bad, hgt, hisOr]
        rw [hfilt]
        exact card_resSpace_avoid_zeroVars_le hsum h54 _ (le_of_lt hgt)
      · have hfilt : ((ResSpace N M a a).filter fun ρ => ρ ∈ bad i) =
            ((ResSpace N M a a).filter fun ρ =>
              Disjoint (C.gates[i.1]'i.2).vars.toFinset ρ.oneVars) := by
          ext ρ; simp [bad, hgt, hisOr]
        rw [hfilt]
        exact card_resSpace_avoid_oneVars_le hsum h54 _ (le_of_lt hgt)
    · have hfilt : ((ResSpace N M a a).filter fun ρ => ρ ∈ bad i) = ∅ := by
        ext ρ; simp [bad, hgt]
      rw [hfilt]; simp
  obtain ⟨ρ, hρMem, hρGood⟩ := exists_resSpace_avoid_bad hsum Finset.univ bad (5 ^ t) (4 ^ t)
    (pow_pos (by omega) t) (by simpa using hsz) hper
  have hρM : ρ.stars.card = M := (Finset.mem_filter.mp hρMem).2.1
  have hρO : ρ.oneVars.card = a := (Finset.mem_filter.mp hρMem).2.2.2
  have hcardStars : Fintype.card {i : Fin N // i ∈ ρ.stars} = M := by
    rw [Fintype.card_coe, hρM]
  let e : Fin M ≃ {i : Fin N // i ∈ ρ.stars} := (Fintype.equivFinOfCardEq hcardStars).symm
  let oldD (j : ℕ) : ℕ := (MonDAG.depths C.gates).getD j 0
  let mkSingle (v : Fin M) : Finset (Fin M) := {v}
  let gateVarsToBase (targetOr : Bool) (g : MonDAGGate N) : List (Finset (Fin M)) :=
    let V := g.vars.toFinset
    if g.isOr then
      if ¬ Disjoint V ρ.oneVars then
        if targetOr then [∅] else []
      else
        let V' := pullFinset ρ e V
        if targetOr then V'.toList.map mkSingle else [V']
    else
      if ¬ Disjoint V ρ.zeroVars then
        if targetOr then [] else [∅]
      else
        let V' := pullFinset ρ e V
        if targetOr then [V'] else V'.toList.map mkSingle
  have hgv_width : ∀ (i : Fin C.gates.length) (targetOr : Bool),
      ∀ S ∈ gateVarsToBase targetOr (C.gates[i.1]'i.2), S.card ≤ t := by
    intro i targetOr S hS
    have hnotBad := hρGood i (Finset.mem_univ i)
    cases hOr : (C.gates[i.1]'i.2).isOr
    · by_cases hDisj : Disjoint (C.gates[i.1]'i.2).vars.toFinset ρ.zeroVars
      · cases targetOr <;> simp [gateVarsToBase, hOr, hDisj] at hS
        · rcases hS with ⟨v, _, rfl⟩; simpa [mkSingle] using ht
        · subst hS
          have hcardLe : (C.gates[i.1]'i.2).vars.toFinset.card ≤ t := by
            by_contra hgt
            push Not at hgt
            apply hnotBad
            simp [bad, hgt, hOr, hDisj]
          exact le_trans (pullFinset_card_le ρ e _) hcardLe
      · cases targetOr <;> simp [gateVarsToBase, hOr, hDisj] at hS
        · subst hS; exact Nat.zero_le t
    · by_cases hDisj : Disjoint (C.gates[i.1]'i.2).vars.toFinset ρ.oneVars
      · cases targetOr <;> simp [gateVarsToBase, hOr, hDisj] at hS
        · subst hS
          have hcardLe : (C.gates[i.1]'i.2).vars.toFinset.card ≤ t := by
            by_contra hgt
            push Not at hgt
            apply hnotBad
            simp [bad, hgt, hOr, hDisj]
          exact le_trans (pullFinset_card_le ρ e _) hcardLe
        · rcases hS with ⟨v, _, rfl⟩; simpa [mkSingle] using ht
      · cases targetOr <;> simp [gateVarsToBase, hOr, hDisj] at hS
        · subst hS; exact Nat.zero_le t
  have hgv_eval_or : ∀ (g : MonDAGGate N) (y : Fin M → Bool),
      evalDNF (gateVarsToBase true g) y =
        if g.isOr then g.vars.any (fun v => ρ.embed e y v)
        else g.vars.all (fun v => ρ.embed e y v) := by
    intro g y
    cases hOr : g.isOr
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hDisj : Disjoint g.vars.toFinset ρ.zeroVars
      · simp only [gateVarsToBase, hOr, hDisj, Bool.false_eq_true, not_true_eq_false, ↓reduceIte,
          evalDNF, List.any_cons, List.any_nil, Bool.or_false]
        apply Bool.eq_iff_iff.mpr
        rw [List.all_eq_true]
        unfold andTerm
        rw [decide_eq_true_eq]
        constructor
        · intro hall v hv
          unfold MonRestrict.embed
          split
          · next b hρ =>
              cases b
              · exfalso
                exact Finset.disjoint_left.mp hDisj (List.mem_toFinset.mpr hv)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩)
              · rfl
          · next hρ =>
              apply hall (e.symm ⟨v, by simp [MonRestrict.stars, hρ]⟩)
              unfold pullFinset
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              simpa using List.mem_toFinset.mpr hv
        · intro hall j hj
          have hv : (e j).1 ∈ g.vars := List.mem_toFinset.mp (Finset.mem_filter.mp hj).2
          have h1 := hall (e j).1 hv
          have hstar : ρ (e j).1 = none := (Finset.mem_filter.mp (e j).2).2
          unfold MonRestrict.embed at h1
          split at h1
          · next b hρ => rw [hstar] at hρ; simp at hρ
          · next hρ =>
              have hsub : (⟨(e j).1, by simp [MonRestrict.stars]⟩ : {i // i ∈ ρ.stars}) = e j := by
                ext; rfl
              simpa [hsub] using h1
      · simp only [gateVarsToBase, hOr, hDisj, Bool.false_eq_true, not_false_eq_true, ↓reduceIte,
          evalDNF, List.any_nil]
        rw [Finset.not_disjoint_iff] at hDisj
        rcases hDisj with ⟨v, hvV, hvZ⟩
        have h0 : ρ v = some false := (Finset.mem_filter.mp hvZ).2
        symm
        rw [List.all_eq_false]
        refine ⟨v, List.mem_toFinset.mp hvV, ?_⟩
        unfold MonRestrict.embed
        split
        · next b hρ => rw [h0] at hρ; injection hρ with hb; subst hb; decide
        · next hρ => rw [h0] at hρ; cases hρ
    · simp only [↓reduceIte]
      by_cases hDisj : Disjoint g.vars.toFinset ρ.oneVars
      · simp only [gateVarsToBase, hOr, hDisj, not_true_eq_false, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr
        rw [evalDNF_eq_true_iff, List.any_eq_true]
        constructor
        · rintro ⟨S, hS, hSy⟩
          rcases List.mem_map.mp hS with ⟨j, hj, rfl⟩
          have hjmem : j ∈ pullFinset ρ e g.vars.toFinset := Finset.mem_toList.mp hj
          have hv : (e j).1 ∈ g.vars := List.mem_toFinset.mp (Finset.mem_filter.mp hjmem).2
          have hyj : y j = true := of_decide_eq_true hSy j (Finset.mem_singleton_self j)
          have hstar : ρ (e j).1 = none := (Finset.mem_filter.mp (e j).2).2
          refine ⟨(e j).1, hv, ?_⟩
          unfold MonRestrict.embed
          split
          · next b hρ => rw [hstar] at hρ; simp at hρ
          · next hρ =>
              have hsub : (⟨(e j).1, by simp [MonRestrict.stars]⟩ : {i // i ∈ ρ.stars}) = e j := by
                ext; rfl
              simpa [hsub] using hyj
        · rintro ⟨v, hv, hvy⟩
          unfold MonRestrict.embed at hvy
          split at hvy
          · next b hρ =>
              cases b
              · simp at hvy
              · exfalso
                exact Finset.disjoint_left.mp hDisj (List.mem_toFinset.mpr hv)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩)
          · next hρ =>
              let j := e.symm ⟨v, by simp [MonRestrict.stars, hρ]⟩
              have hjmem : j ∈ pullFinset ρ e g.vars.toFinset := by
                unfold pullFinset
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simpa [j] using List.mem_toFinset.mpr hv
              refine ⟨mkSingle j, List.mem_map_of_mem (Finset.mem_toList.mpr hjmem), ?_⟩
              unfold andTerm mkSingle
              exact decide_eq_true (fun u hu => by
                simp only [Finset.mem_singleton] at hu; subst hu; exact hvy)
      · simp only [gateVarsToBase, hOr, hDisj, not_false_eq_true, ↓reduceIte, evalDNF,
          List.any_cons, List.any_nil, Bool.or_false, andTerm, Finset.notMem_empty,
          false_implies, implies_true, decide_true]
        rw [Finset.not_disjoint_iff] at hDisj
        rcases hDisj with ⟨v, hvV, hvO⟩
        have h1 : ρ v = some true := (Finset.mem_filter.mp hvO).2
        symm
        rw [List.any_eq_true]
        refine ⟨v, List.mem_toFinset.mp hvV, ?_⟩
        unfold MonRestrict.embed
        split
        · next b hρ => rw [h1] at hρ; exact (Option.some.inj hρ).symm
        · next hρ => rw [h1] at hρ; cases hρ
  have hgv_eval_and : ∀ (g : MonDAGGate N) (y : Fin M → Bool),
      evalCNF (gateVarsToBase false g) y =
        if g.isOr then g.vars.any (fun v => ρ.embed e y v)
        else g.vars.all (fun v => ρ.embed e y v) := by
    intro g y
    cases hOr : g.isOr
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hDisj : Disjoint g.vars.toFinset ρ.zeroVars
      · simp only [gateVarsToBase, hOr, hDisj, Bool.false_eq_true, not_true_eq_false, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr
        rw [evalCNF_eq_true_iff, List.all_eq_true]
        constructor
        · intro hall v hv
          unfold MonRestrict.embed
          split
          · next b hρ =>
              cases b
              · exfalso
                exact Finset.disjoint_left.mp hDisj (List.mem_toFinset.mpr hv)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩)
              · rfl
          · next hρ =>
              let j := e.symm ⟨v, by simp [MonRestrict.stars, hρ]⟩
              have hjmem : j ∈ pullFinset ρ e g.vars.toFinset := by
                unfold pullFinset
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simpa [j] using List.mem_toFinset.mpr hv
              have hcl := hall (mkSingle j) (List.mem_map_of_mem (Finset.mem_toList.mpr hjmem))
              obtain ⟨u, hu, huy⟩ := of_decide_eq_true hcl
              simp only [mkSingle, Finset.mem_singleton] at hu; subst hu; exact huy
        · intro hall S hS
          rcases List.mem_map.mp hS with ⟨j, hj, rfl⟩
          have hjmem : j ∈ pullFinset ρ e g.vars.toFinset := Finset.mem_toList.mp hj
          have hv : (e j).1 ∈ g.vars := List.mem_toFinset.mp (Finset.mem_filter.mp hjmem).2
          have h1 := hall (e j).1 hv
          have hstar : ρ (e j).1 = none := (Finset.mem_filter.mp (e j).2).2
          unfold MonRestrict.embed at h1
          split at h1
          · next b hρ => rw [hstar] at hρ; simp at hρ
          · next hρ =>
              have hsub : (⟨(e j).1, by simp [MonRestrict.stars]⟩ : {i // i ∈ ρ.stars}) = e j := by
                ext; rfl
              unfold orClause mkSingle
              exact decide_eq_true ⟨j, Finset.mem_singleton_self j, by simpa [hsub] using h1⟩
      · simp only [gateVarsToBase, hOr, hDisj, Bool.false_eq_true, not_false_eq_true, ↓reduceIte,
          evalCNF, List.all_cons, List.all_nil, Bool.and_true, orClause, Finset.notMem_empty,
          false_and, exists_false, decide_false]
        rw [Finset.not_disjoint_iff] at hDisj
        rcases hDisj with ⟨v, hvV, hvZ⟩
        have h0 : ρ v = some false := (Finset.mem_filter.mp hvZ).2
        symm
        rw [List.all_eq_false]
        refine ⟨v, List.mem_toFinset.mp hvV, ?_⟩
        unfold MonRestrict.embed
        split
        · next b hρ => rw [h0] at hρ; injection hρ with hb; subst hb; decide
        · next hρ => rw [h0] at hρ; cases hρ
    · simp only [↓reduceIte]
      by_cases hDisj : Disjoint g.vars.toFinset ρ.oneVars
      · simp only [gateVarsToBase, hOr, hDisj, Bool.false_eq_true, not_true_eq_false, ↓reduceIte,
          evalCNF, List.all_cons, List.all_nil, Bool.and_true]
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true]
        unfold orClause
        rw [decide_eq_true_eq]
        constructor
        · rintro ⟨j, hj, hyj⟩
          have hv : (e j).1 ∈ g.vars := List.mem_toFinset.mp (Finset.mem_filter.mp hj).2
          have hstar : ρ (e j).1 = none := (Finset.mem_filter.mp (e j).2).2
          refine ⟨(e j).1, hv, ?_⟩
          unfold MonRestrict.embed
          split
          · next b hρ => rw [hstar] at hρ; simp at hρ
          · next hρ =>
              have hsub : (⟨(e j).1, by simp [MonRestrict.stars]⟩ : {i // i ∈ ρ.stars}) = e j := by
                ext; rfl
              simpa [hsub] using hyj
        · rintro ⟨v, hv, hvy⟩
          unfold MonRestrict.embed at hvy
          split at hvy
          · next b hρ =>
              cases b
              · simp at hvy
              · exfalso
                exact Finset.disjoint_left.mp hDisj (List.mem_toFinset.mpr hv)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩)
          · next hρ =>
              refine ⟨e.symm ⟨v, by simp [MonRestrict.stars, hρ]⟩, ?_, hvy⟩
              unfold pullFinset
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              simpa using List.mem_toFinset.mpr hv
      · simp only [gateVarsToBase, hOr, hDisj, Bool.false_eq_true, not_false_eq_true, ↓reduceIte,
          evalCNF, List.all_nil]
        rw [Finset.not_disjoint_iff] at hDisj
        rcases hDisj with ⟨v, hvV, hvO⟩
        have h1 : ρ v = some true := (Finset.mem_filter.mp hvO).2
        symm
        rw [List.any_eq_true]
        refine ⟨v, List.mem_toFinset.mp hvV, ?_⟩
        unfold MonRestrict.embed
        split
        · next b hρ => rw [h1] at hρ; exact (Option.some.inj hρ).symm
        · next hρ => rw [h1] at hρ; cases hρ
  let directVarsToBase (g : MonDAGGate N) : List (Finset (Fin M)) :=
    gateVarsToBase g.isOr g
  have hdv_width : ∀ (i : Fin C.gates.length),
      ∀ S ∈ directVarsToBase (C.gates[i.1]'i.2), S.card ≤ t :=
    fun i S hS => hgv_width i (C.gates[i.1]'i.2).isOr S hS
  have hdv_eval : ∀ (g : MonDAGGate N) (y : Fin M → Bool),
      (if g.isOr then evalDNF (directVarsToBase g) y else evalCNF (directVarsToBase g) y) =
      (if g.isOr then g.vars.any (fun v => ρ.embed e y v)
        else g.vars.all (fun v => ρ.embed e y v)) := by
    intro g y
    cases hOr : g.isOr
    · simp only [directVarsToBase, hOr, Bool.false_eq_true, ↓reduceIte]
      have h1 := hgv_eval_and g y
      simpa [hOr] using h1
    · simp only [directVarsToBase, hOr, ↓reduceIte]
      have h1 := hgv_eval_or g y
      simpa [hOr] using h1
  let mkGate (i : Fin C.gates.length) : Mon2Gate M :=
    let g := C.gates[i.1]'i.2
    if oldD i.1 ≤ 1 then
      { isOr := false, base := [], wires := [] }
    else
      let childBase : List (Finset (Fin M)) :=
        (g.wires.filter fun j => decide (oldD j ≤ 1)).flatMap fun j =>
          if hj : j < C.gates.length then
            gateVarsToBase g.isOr (C.gates[j]'hj)
          else []
      { isOr := g.isOr
        base := directVarsToBase g ++ childBase
        wires := g.wires.filter fun j => decide (2 ≤ oldD j) }
  let C' : Mon2DAG M := { gates := List.ofFn mkGate, output := C.output }
  have hC'len : C'.gates.length = C.gates.length := by simp [C']
  have hC'wf : C'.WellFormed := by
    refine ⟨fun i hi j hj => ?_, ?_⟩
    · have hi' : i < C.gates.length := by rwa [hC'len] at hi
      simp only [C', List.getElem_ofFn, mkGate] at hj
      split_ifs at hj with hle
      · simp at hj
      · exact hwf.1 i hi' j (List.mem_filter.mp hj).1
    · rw [hC'len]; exact hwf.2
  have hC'w : C'.WidthLe t := by
    intro g hg S hS
    simp only [C', List.mem_ofFn] at hg
    rcases hg with ⟨i, rfl⟩
    simp only [mkGate] at hS
    split_ifs at hS with hle
    · simp at hS
    · simp only [List.mem_append, List.mem_flatMap] at hS
      rcases hS with h1 | ⟨j, _, hjS⟩
      · exact hdv_width i S h1
      · by_cases hjLen : j < C.gates.length
        · simp only [hjLen, ↓reduceDIte] at hjS
          exact hgv_width ⟨j, hjLen⟩ _ S hjS
        · simp [hjLen] at hjS
  have hdepth_drop : ∀ i (hi : i < C.gates.length),
      (Mon2DAG.depths C'.gates).getD i 0 ≤ max 1 (oldD i - 1) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
        intro hi
        have hi' : i < C'.gates.length := by rwa [hC'len]
        have hl' : i < (Mon2DAG.depths C'.gates).length := by
          unfold Mon2DAG.depths; rw [foldl_append_length]; simp; omega
        simp only [List.getD, List.getElem?_eq_getElem hl', Option.getD_some]
        rw [mon2DAG_depths_getElem C' hC'wf i hi']
        unfold Mon2Gate.depthStep
        simp only [C', List.getElem_ofFn, mkGate]
        split_ifs with hle
        · simp
        · have hfold : ((C.gates[i]'hi).wires.filter fun j => decide (2 ≤ oldD j)).foldl
              (fun acc j => max acc ((Mon2DAG.depths C'.gates).getD j 0)) 0 ≤ oldD i - 2 := by
            apply foldl_max_map_le _ _ 0 (oldD i - 2) (Nat.zero_le _)
            intro j hj
            have hjW := (List.mem_filter.mp hj).1
            have hj2 : 2 ≤ oldD j := of_decide_eq_true (List.mem_filter.mp hj).2
            have hji : j < i := hwf.1 i hi j hjW
            have hih := ih j hji (lt_trans hji hi)
            have hdj_le : oldD j + 1 ≤ oldD i := by
              have hli : i < (MonDAG.depths C.gates).length := by
                unfold MonDAG.depths; rw [foldl_append_length]; simp; omega
              have hget : oldD i = (C.gates[i]'hi).depthStep (MonDAG.depths C.gates) := by
                simp only [oldD, List.getD, List.getElem?_eq_getElem hli, Option.getD_some]
                exact monDAG_depths_getElem C hwf i hi
              rw [hget]
              unfold MonDAGGate.depthStep
              have hge := foldl_max_map_ge_mem (C.gates[i]'hi).wires
                (fun k => (MonDAG.depths C.gates).getD k 0) 0 hjW
              change oldD j ≤ _ at hge
              omega
            omega
          change 1 + ((C.gates[i]'hi).wires.filter fun j => decide (2 ≤ oldD j)).foldl
              (fun acc j => max acc ((Mon2DAG.depths C'.gates).getD j 0)) 0 ≤ max 1 (oldD i - 1)
          omega
  have hC'd : C'.depth ≤ d - 1 := by
    unfold Mon2DAG.depth
    apply bop_foldl_max_le_of_forall _ 0 (d - 1) (Nat.zero_le _)
    intro d0 hdmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hdmem
    have hiLen : i < C.gates.length := by
      unfold Mon2DAG.depths at hi; rw [foldl_append_length] at hi; simp [C'] at hi; exact hi
    have h1 := hdepth_drop i hiLen
    simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] at h1
    have h2 := monDAG_depth_getD_le C i hiLen
    change oldD i ≤ C.depth at h2
    omega
  have heval_eq : ∀ (y : Fin M → Bool) (i : ℕ) (hi : i < C.gates.length),
      2 ≤ oldD i →
      (Mon2DAG.evalAll C'.gates y).getD i false =
        (MonDAG.evalAll C.gates (ρ.embed e y)).getD i false := by
    intro y i
    induction i using Nat.strong_induction_on with
    | h i ih =>
        intro hi h2
        have hi' : i < C'.gates.length := by rwa [hC'len]
        have hl1 : i < (Mon2DAG.evalAll C'.gates y).length := by
          unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp [C']; omega
        have hl2 : i < (MonDAG.evalAll C.gates (ρ.embed e y)).length := by
          unfold MonDAG.evalAll; rw [foldl_append_length]; simp; omega
        simp only [List.getD, List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2,
          Option.getD_some]
        rw [mon2DAG_evalAll_getElem C' hC'wf y i hi',
          monDAG_evalAll_getElem C hwf (ρ.embed e y) i hi]
        have hg' : C'.gates[i]'hi' = mkGate ⟨i, hi⟩ := by simp [C']
        rw [hg']
        unfold Mon2Gate.evalStep MonDAGGate.evalStep
        simp only [mkGate, show ¬ oldD i ≤ 1 by omega, ↓reduceIte]
        have hchild1 : ∀ j ∈ (C.gates[i]'hi).wires, oldD j ≤ 1 →
            (hj : j < C.gates.length) →
            (MonDAG.evalAll C.gates (ρ.embed e y)).getD j false =
              (if (C.gates[j]'hj).isOr then (C.gates[j]'hj).vars.any (fun v => ρ.embed e y v)
               else (C.gates[j]'hj).vars.all (fun v => ρ.embed e y v)) ∧
            (MonDAG.evalAll C.gates (ρ.embed e y)).getD j true =
              (if (C.gates[j]'hj).isOr then (C.gates[j]'hj).vars.any (fun v => ρ.embed e y v)
               else (C.gates[j]'hj).vars.all (fun v => ρ.embed e y v)) := by
          intro j _ hj1 hj
          have hlj : j < (MonDAG.evalAll C.gates (ρ.embed e y)).length := by
            unfold MonDAG.evalAll; rw [foldl_append_length]; simp; omega
          have hjW : (C.gates[j]'hj).wires = [] := by
            by_contra hne
            obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hne
            have hkLen := lt_trans (hwf.1 j hj k hk) hj
            have hdk := monDAG_depths_pos C hwf k hkLen
            have hld : j < (MonDAG.depths C.gates).length := by
              unfold MonDAG.depths; rw [foldl_append_length]; simp; omega
            have hdj : 2 ≤ oldD j := by
              simp only [oldD, List.getD, List.getElem?_eq_getElem hld, Option.getD_some]
              rw [monDAG_depths_getElem C hwf j hj]
              unfold MonDAGGate.depthStep
              have hge := foldl_max_map_ge_mem (C.gates[j]'hj).wires
                (fun m => (MonDAG.depths C.gates).getD m 0) 0 hk
              omega
            omega
          simp only [List.getD, List.getElem?_eq_getElem hlj, Option.getD_some]
          rw [monDAG_evalAll_getElem C hwf (ρ.embed e y) j hj]
          unfold MonDAGGate.evalStep
          cases (C.gates[j]'hj).isOr <;> simp [hjW]
        cases hisOr : (C.gates[i]'hi).isOr
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hdv := hdv_eval (C.gates[i]'hi) y
          simp only [hisOr, Bool.false_eq_true, ↓reduceIte] at hdv
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, evalCNF_eq_true_iff, List.mem_append, List.all_eq_true]
          constructor
          · rintro ⟨hbase, hwires⟩
            refine ⟨?_, fun j hjW => ?_⟩
            · rw [← List.all_eq_true, ← hdv, evalCNF_eq_true_iff]
              exact fun S hS => hbase S (Or.inl hS)
            · have hji := hwf.1 i hi j hjW
              have hjLen := lt_trans hji hi
              by_cases hj1 : oldD j ≤ 1
              · rw [(hchild1 j hjW hj1 hjLen).2, ← hgv_eval_and, evalCNF_eq_true_iff]
                intro S hS
                apply hbase S
                right
                rw [List.mem_flatMap]
                exact ⟨j, List.mem_filter.mpr ⟨hjW, decide_eq_true hj1⟩, by simp [hjLen, hS]⟩
              · have hj2 : 2 ≤ oldD j := by omega
                have hget := hwires j (List.mem_filter.mpr ⟨hjW, decide_eq_true hj2⟩)
                have hlj1 : j < (Mon2DAG.evalAll C'.gates y).length := by
                  unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp [C']; omega
                have hlj2 : j < (MonDAG.evalAll C.gates (ρ.embed e y)).length := by
                  unfold MonDAG.evalAll; rw [foldl_append_length]; simp; omega
                have hih := ih j hji hjLen hj2
                simp only [List.getD, List.getElem?_eq_getElem hlj1, List.getElem?_eq_getElem hlj2,
                  Option.getD_some] at hih hget ⊢
                rw [← hih]; exact hget
          · rintro ⟨hbase, hwires⟩
            refine ⟨fun S hS => ?_, fun j hjF => ?_⟩
            · rcases hS with hS1 | hS2
              · have h1 : evalCNF (directVarsToBase (C.gates[i]'hi)) y = true := by
                  rw [hdv, List.all_eq_true]; exact hbase
                exact (evalCNF_eq_true_iff _ _).mp h1 S hS1
              · rw [List.mem_flatMap] at hS2
                rcases hS2 with ⟨j, hjF, hSj⟩
                have hjW := (List.mem_filter.mp hjF).1
                have hj1 : oldD j ≤ 1 := of_decide_eq_true (List.mem_filter.mp hjF).2
                have hjLen := lt_trans (hwf.1 i hi j hjW) hi
                simp only [hjLen, ↓reduceDIte] at hSj
                have htrue := hwires j hjW
                rw [(hchild1 j hjW hj1 hjLen).2, ← hgv_eval_and] at htrue
                exact (evalCNF_eq_true_iff _ _).mp htrue S hSj
            · have hjW := (List.mem_filter.mp hjF).1
              have hj2 : 2 ≤ oldD j := of_decide_eq_true (List.mem_filter.mp hjF).2
              have hji := hwf.1 i hi j hjW
              have hjLen := lt_trans hji hi
              have hlj1 : j < (Mon2DAG.evalAll C'.gates y).length := by
                unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp [C']; omega
              have hlj2 : j < (MonDAG.evalAll C.gates (ρ.embed e y)).length := by
                unfold MonDAG.evalAll; rw [foldl_append_length]; simp; omega
              have hih := ih j hji hjLen hj2
              have htrue := hwires j hjW
              simp only [List.getD, List.getElem?_eq_getElem hlj1, List.getElem?_eq_getElem hlj2,
                Option.getD_some] at hih htrue ⊢
              rw [hih]; exact htrue
        · simp only [↓reduceIte]
          have hdv := hdv_eval (C.gates[i]'hi) y
          simp only [hisOr, ↓reduceIte] at hdv
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, evalDNF_eq_true_iff, List.mem_append, List.any_eq_true]
          constructor
          · rintro (⟨S, hS1 | hS2, hSy⟩ | ⟨j, hjF, hjVal⟩)
            · left
              rw [← List.any_eq_true, ← hdv]
              exact (evalDNF_eq_true_iff _ _).mpr ⟨S, hS1, hSy⟩
            · right
              rw [List.mem_flatMap] at hS2
              rcases hS2 with ⟨j, hjF, hSj⟩
              have hjW := (List.mem_filter.mp hjF).1
              have hj1 : oldD j ≤ 1 := of_decide_eq_true (List.mem_filter.mp hjF).2
              have hjLen := lt_trans (hwf.1 i hi j hjW) hi
              simp only [hjLen, ↓reduceDIte] at hSj
              refine ⟨j, hjW, ?_⟩
              rw [(hchild1 j hjW hj1 hjLen).1, ← hgv_eval_or]
              exact (evalDNF_eq_true_iff _ _).mpr ⟨S, hSj, hSy⟩
            · right
              have hjW := (List.mem_filter.mp hjF).1
              have hj2 : 2 ≤ oldD j := of_decide_eq_true (List.mem_filter.mp hjF).2
              have hji := hwf.1 i hi j hjW
              have hjLen := lt_trans hji hi
              refine ⟨j, hjW, ?_⟩
              rw [← ih j hji hjLen hj2]
              exact hjVal
          · rintro (⟨v, hv, hvy⟩ | ⟨j, hjW, hjVal⟩)
            · left
              have h1 : evalDNF (directVarsToBase (C.gates[i]'hi)) y = true := by
                rw [hdv, List.any_eq_true]; exact ⟨v, hv, hvy⟩
              rcases (evalDNF_eq_true_iff _ _).mp h1 with ⟨S, hS, hSy⟩
              exact ⟨S, Or.inl hS, hSy⟩
            · have hji := hwf.1 i hi j hjW
              have hjLen := lt_trans hji hi
              by_cases hj1 : oldD j ≤ 1
              · left
                rw [(hchild1 j hjW hj1 hjLen).1, ← hgv_eval_or] at hjVal
                rcases (evalDNF_eq_true_iff _ _).mp hjVal with ⟨S, hS, hSy⟩
                refine ⟨S, Or.inr ?_, hSy⟩
                rw [List.mem_flatMap]
                exact ⟨j, List.mem_filter.mpr ⟨hjW, decide_eq_true hj1⟩, by simp [hjLen, hS]⟩
              · right
                have hj2 : 2 ≤ oldD j := by omega
                refine ⟨j, List.mem_filter.mpr ⟨hjW, decide_eq_true hj2⟩, ?_⟩
                rw [ih j hji hjLen hj2]
                exact hjVal
  have hout : C.output < C.gates.length := by
    rcases hwf.2 with h0 | hlt
    · exfalso
      have h1 := hcomp (fun _ => true)
      have hempty : C.gates = [] := List.eq_nil_of_length_eq_zero h0
      have h0' : C.eval (fun _ => true) = false := by simp [MonDAG.eval, MonDAG.evalAll, hempty]
      rw [h0'] at h1
      have hmaj : thK (2 * K + 1) (K + 1) (fun _ => true) = true := by
        unfold thK hammingWeight
        simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]
        exact decide_eq_true (by omega)
      rw [hmaj] at h1; exact Bool.noConfusion h1
    · exact hlt
  have hout2 : 2 ≤ oldD C.output := by
    by_contra hlt2
    have hle1 : oldD C.output ≤ 1 := by omega
    have houtW : (C.gates[C.output]'hout).wires = [] := by
      by_contra hne
      obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hne
      have hkLen := lt_trans (hwf.1 C.output hout k hk) hout
      have hdk := monDAG_depths_pos C hwf k hkLen
      have hld : C.output < (MonDAG.depths C.gates).length := by
        unfold MonDAG.depths; rw [foldl_append_length]; simp; omega
      have hdo : 2 ≤ oldD C.output := by
        simp only [oldD, List.getD, List.getElem?_eq_getElem hld, Option.getD_some]
        rw [monDAG_depths_getElem C hwf C.output hout]
        unfold MonDAGGate.depthStep
        have hge := foldl_max_map_ge_mem (C.gates[C.output]'hout).wires
          (fun m => (MonDAG.depths C.gates).getD m 0) 0 hk
        omega
      omega
    have hev_out : ∀ x, C.eval x =
        if (C.gates[C.output]'hout).isOr then (C.gates[C.output]'hout).vars.any (fun v => x v)
        else (C.gates[C.output]'hout).vars.all (fun v => x v) := by
      intro x
      unfold MonDAG.eval
      have hl : C.output < (MonDAG.evalAll C.gates x).length := by
        unfold MonDAG.evalAll; rw [foldl_append_length]; simp; omega
      simp only [List.getD, List.getElem?_eq_getElem hl, Option.getD_some]
      rw [monDAG_evalAll_getElem C hwf x C.output hout]
      unfold MonDAGGate.evalStep
      cases (C.gates[C.output]'hout).isOr <;> simp [houtW]
    cases hisOr : (C.gates[C.output]'hout).isOr
    · -- A single AND of variables cannot compute `MAJ_{2K+1}` when `K ≥ 1`:
      have h0 := hcomp (fun _ => false)
      rw [hev_out, hisOr] at h0
      simp only [Bool.false_eq_true, ↓reduceIte] at h0
      have hmaj0 : thK (2 * K + 1) (K + 1) (fun _ => false) = false := by
        unfold thK hammingWeight
        simp only [Bool.false_eq_true, Finset.filter_false, Finset.card_empty]
        exact decide_eq_false (by omega)
      rw [hmaj0] at h0
      rw [List.all_eq_false] at h0
      rcases h0 with ⟨v, hv, _⟩
      have hco := hcomp (coIndicator {v})
      rw [hev_out, hisOr] at hco
      simp only [Bool.false_eq_true, ↓reduceIte] at hco
      have hand0 : (C.gates[C.output]'hout).vars.all (fun u => coIndicator {v} u) = false := by
        rw [List.all_eq_false]
        exact ⟨v, hv, by simp [coIndicator]⟩
      rw [hand0, thK, hammingWeight_coIndicator, Finset.card_singleton] at hco
      have hlt' : 2 * K + 1 - 1 < K + 1 := not_le.mp (of_decide_eq_false hco.symm)
      omega
    · -- A single OR of variables cannot compute `MAJ_{2K+1}` when `K ≥ 1`:
      have h1 := hcomp (fun _ => true)
      rw [hev_out, hisOr] at h1
      simp only [↓reduceIte] at h1
      have hmaj1 : thK (2 * K + 1) (K + 1) (fun _ => true) = true := by
        unfold thK hammingWeight
        simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]
        exact decide_eq_true (by omega)
      rw [hmaj1] at h1
      rw [List.any_eq_true] at h1
      rcases h1 with ⟨v, hv, _⟩
      have hind := hcomp (indicator {v})
      rw [hev_out, hisOr] at hind
      simp only [↓reduceIte] at hind
      have hor1 : (C.gates[C.output]'hout).vars.any (fun u => indicator {v} u) = true := by
        rw [List.any_eq_true]
        exact ⟨v, hv, by simp [indicator]⟩
      rw [hor1, thK, hammingWeight_indicator, Finset.card_singleton] at hind
      have hge' : K + 1 ≤ 1 := of_decide_eq_true hind.symm
      omega
  refine ⟨C', hC'wf, hC'w, le_of_eq hC'len, hC'd, fun y => ?_⟩
  unfold Mon2DAG.eval
  change (Mon2DAG.evalAll C'.gates y).getD C.output false = _
  rw [heval_eq y C.output hout hout2]
  have hce : (MonDAG.evalAll C.gates (ρ.embed e y)).getD C.output false = C.eval (ρ.embed e y) := rfl
  rw [hce, hcomp, thK_restrict_embed, hρO]
  have hsub : K + 1 - a = K₁ + 1 := by omega
  rw [hsub]

/-! ## Section 6: Flagship Unconditional `Th_k^n` and `MAJ_n` Lower Bounds -/

private theorem depth2_monDAG_maj_lb {K : ℕ} (hK : 1 ≤ K)
    (C : MonDAG (2 * K + 1)) (hwf : C.WellFormed) (hd : C.depth ≤ 2)
    (hcomp : ∀ x : Fin (2 * K + 1) → Bool, C.eval x = thK (2 * K + 1) (K + 1) x) :
    (2 * K + 1).choose K ≤ C.gates.length := by
  have hout : C.output < C.gates.length := by
    rcases hwf.2 with h0 | hlt
    · exfalso
      have h1 := hcomp (fun _ => true)
      have hempty : C.gates = [] := List.eq_nil_of_length_eq_zero h0
      have h0' : C.eval (fun _ => true) = false := by simp [MonDAG.eval, MonDAG.evalAll, hempty]
      rw [h0'] at h1
      have hmaj : thK (2 * K + 1) (K + 1) (fun _ => true) = true := by
        unfold thK hammingWeight
        simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]
        exact decide_eq_true (by omega)
      rw [hmaj] at h1; exact Bool.noConfusion h1
    · exact hlt
  let out := C.gates[C.output]'hout
  have hchild_wires : ∀ j ∈ out.wires, (hj : j < C.gates.length) → (C.gates[j]'hj).wires = [] := by
    intro j hjOut hjLen
    by_contra hne
    obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hne
    have hkLen : k < C.gates.length := lt_trans (hwf.1 j hjLen k hk) hjLen
    have hdk : 1 ≤ (MonDAG.depths C.gates).getD k 0 := monDAG_depths_pos C hwf k hkLen
    have hdj : 2 ≤ (MonDAG.depths C.gates).getD j 0 := by
      have hlen : (MonDAG.depths C.gates).length = C.gates.length := by
        unfold MonDAG.depths; rw [foldl_append_length]; simp
      have hj' : j < (MonDAG.depths C.gates).length := hlen ▸ hjLen
      simp only [List.getD, List.getElem?_eq_getElem hj', Option.getD_some]
      rw [monDAG_depths_getElem C hwf j hjLen]
      unfold MonDAGGate.depthStep
      have := foldl_max_map_ge_mem (C.gates[j]'hjLen).wires
        (fun m => (MonDAG.depths C.gates).getD m 0) 0 hk
      omega
    have hdout : 3 ≤ (MonDAG.depths C.gates).getD C.output 0 := by
      have hlen : (MonDAG.depths C.gates).length = C.gates.length := by
        unfold MonDAG.depths; rw [foldl_append_length]; simp
      have ho' : C.output < (MonDAG.depths C.gates).length := hlen ▸ hout
      simp only [List.getD, List.getElem?_eq_getElem ho', Option.getD_some]
      rw [monDAG_depths_getElem C hwf C.output hout]
      unfold MonDAGGate.depthStep
      have hge := foldl_max_map_ge_mem (C.gates[C.output]'hout).wires
        (fun m => (MonDAG.depths C.gates).getD m 0) 0 hjOut
      omega
    have hle := monDAG_depth_getD_le C C.output hout
    omega
  have hout_eval : ∀ x, C.eval x = out.evalStep x (MonDAG.evalAll C.gates x) := by
    intro x
    unfold MonDAG.eval
    have hl : C.output < (MonDAG.evalAll C.gates x).length := by
      unfold MonDAG.evalAll; rw [foldl_append_length]; simp; omega
    simp only [List.getD, List.getElem?_eq_getElem hl, Option.getD_some]
    exact monDAG_evalAll_getElem C hwf x C.output hout
  cases hisOr : out.isOr
  · -- Top gate is AND: convert to a MonCNF of length `≤ C.gates.length`.
    have hno_var : out.vars = [] := by
      by_contra hne
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
      have hco := hcomp (coIndicator {v})
      rw [hout_eval] at hco
      unfold MonDAGGate.evalStep at hco
      simp only [hisOr, Bool.false_eq_true, ↓reduceIte] at hco
      have hall0 : out.vars.all (fun u => coIndicator {v} u) = false := by
        rw [List.all_eq_false]; exact ⟨v, hv, by simp [coIndicator]⟩
      rw [hall0, Bool.false_and, thK, hammingWeight_coIndicator, Finset.card_singleton] at hco
      have hlt' : 2 * K + 1 - 1 < K + 1 := not_le.mp (of_decide_eq_false hco.symm)
      omega
    have hno_and_child : ∀ j ∈ out.wires, (hj : j < C.gates.length) →
        (C.gates[j]'hj).isOr = false → (C.gates[j]'hj).vars = [] := by
      intro j hjW hjLen hjNotOr
      by_contra hne
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
      have hco := hcomp (coIndicator {v})
      rw [hout_eval] at hco
      unfold MonDAGGate.evalStep at hco
      simp only [hisOr, Bool.false_eq_true, ↓reduceIte, hno_var, List.all_nil, Bool.true_and] at hco
      have hj0 : (MonDAG.evalAll C.gates (coIndicator {v})).getD j true = false := by
        have hl : j < (MonDAG.evalAll C.gates (coIndicator {v})).length := by
          unfold MonDAG.evalAll; rw [foldl_append_length]; simp; omega
        simp only [List.getD, List.getElem?_eq_getElem hl, Option.getD_some]
        rw [monDAG_evalAll_getElem C hwf _ j hjLen]
        unfold MonDAGGate.evalStep
        simp only [hjNotOr, Bool.false_eq_true, ↓reduceIte, hchild_wires j hjW hjLen,
          List.all_nil, Bool.and_true]
        rw [List.all_eq_false]
        exact ⟨v, hv, by simp [coIndicator]⟩
      have hall0 : out.wires.all (fun k => (MonDAG.evalAll C.gates (coIndicator {v})).getD k true) = false :=
        List.all_eq_false.mpr ⟨j, hjW, by simpa using hj0⟩
      rw [hall0, thK, hammingWeight_coIndicator, Finset.card_singleton] at hco
      have hlt' : 2 * K + 1 - 1 < K + 1 := not_le.mp (of_decide_eq_false hco.symm)
      omega
    let orIdxs := out.wires.dedup.filter fun j =>
      if h : j < C.gates.length then (C.gates[j]'h).isOr else false
    let F : MonCNF (2 * K + 1) := orIdxs.filterMap fun j =>
      if h : j < C.gates.length then some (C.gates[j]'h).vars.toFinset else none
    have hFlen : F.length ≤ C.gates.length := by
      have hnd : orIdxs.Nodup := (List.nodup_dedup _).filter _
      have hsub : orIdxs.toFinset ⊆ Finset.range C.gates.length := by
        intro j hj
        have hpred := (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
        by_cases hlt : j < C.gates.length
        · exact Finset.mem_range.mpr hlt
        · simp [hlt] at hpred
      calc F.length ≤ orIdxs.length := List.length_filterMap_le _ _
        _ = orIdxs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ (Finset.range C.gates.length).card := Finset.card_le_card hsub
        _ = C.gates.length := Finset.card_range _
    have hFeval : ∀ x, evalCNF F x = thK (2 * K + 1) (K + 1) x := by
      intro x
      rw [← hcomp x, hout_eval x]
      unfold MonDAGGate.evalStep
      simp only [hisOr, Bool.false_eq_true, ↓reduceIte, hno_var, List.all_nil, Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      rw [evalCNF_eq_true_iff, List.all_eq_true]
      constructor
      · intro hall j hjW
        have hlt := lt_trans (hwf.1 C.output hout j hjW) hout
        have hl : j < (MonDAG.evalAll C.gates x).length := by
          unfold MonDAG.evalAll; rw [foldl_append_length]; simp; omega
        simp only [List.getD, List.getElem?_eq_getElem hl, Option.getD_some]
        rw [monDAG_evalAll_getElem C hwf x j hlt]
        unfold MonDAGGate.evalStep
        cases hjOr : (C.gates[j]'hlt).isOr
        · simp [hno_and_child j hjW hlt hjOr, hchild_wires j hjW hlt]
        · simp only [↓reduceIte, hchild_wires j hjW hlt, List.any_nil, Bool.or_false]
          have hcl := hall (C.gates[j]'hlt).vars.toFinset (by
            rw [List.mem_filterMap]
            refine ⟨j, List.mem_filter.mpr ⟨(List.mem_dedup).mpr hjW, by simp [hlt, hjOr]⟩,
              by simp [hlt]⟩)
          obtain ⟨v, hv, hvx⟩ := of_decide_eq_true hcl
          exact List.any_eq_true.mpr ⟨v, List.mem_toFinset.mp hv, hvx⟩
      · intro hall S hS
        rcases List.mem_filterMap.mp hS with ⟨j, hjIdx, hjSome⟩
        by_cases hlt : j < C.gates.length
        · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hjSome
          subst hjSome
          have hjW := (List.mem_dedup).mp (List.mem_filter.mp hjIdx).1
          have hjOr : (C.gates[j]'hlt).isOr = true := by
            have := (List.mem_filter.mp hjIdx).2; simpa [hlt] using this
          have htrue := hall j hjW
          have hl : j < (MonDAG.evalAll C.gates x).length := by
            unfold MonDAG.evalAll; rw [foldl_append_length]; simp; omega
          simp only [List.getD, List.getElem?_eq_getElem hl, Option.getD_some] at htrue
          rw [monDAG_evalAll_getElem C hwf x j hlt] at htrue
          simp only [MonDAGGate.evalStep, hjOr, ↓reduceIte, hchild_wires j hjW hlt,
            List.any_nil, Bool.or_false, List.any_eq_true] at htrue
          rcases htrue with ⟨v, hv, hvx⟩
          exact decide_eq_true ⟨v, List.mem_toFinset.mpr hv, hvx⟩
        · simp [hlt] at hjSome
    exact le_trans (monCNF_thK_size_ge_choose (by omega) (by omega) F hFeval) hFlen
  · -- Top gate is OR: convert to a MonDNF of length `≤ C.gates.length`.
    have hno_var : out.vars = [] := by
      by_contra hne
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
      have hind := hcomp (indicator {v})
      rw [hout_eval] at hind
      unfold MonDAGGate.evalStep at hind
      simp only [hisOr, ↓reduceIte] at hind
      have hany1 : out.vars.any (fun u => indicator {v} u) = true := by
        rw [List.any_eq_true]; exact ⟨v, hv, by simp [indicator]⟩
      rw [hany1, Bool.true_or, thK, hammingWeight_indicator, Finset.card_singleton] at hind
      have hge' : K + 1 ≤ 1 := of_decide_eq_true hind.symm
      omega
    have hno_or_child : ∀ j ∈ out.wires, (hj : j < C.gates.length) →
        (C.gates[j]'hj).isOr = true → (C.gates[j]'hj).vars = [] := by
      intro j hjW hjLen hjOr
      by_contra hne
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
      have hind := hcomp (indicator {v})
      rw [hout_eval] at hind
      unfold MonDAGGate.evalStep at hind
      simp only [hisOr, ↓reduceIte, hno_var, List.any_nil, Bool.false_or] at hind
      have hj1 : (MonDAG.evalAll C.gates (indicator {v})).getD j false = true := by
        have hl : j < (MonDAG.evalAll C.gates (indicator {v})).length := by
          unfold MonDAG.evalAll; rw [foldl_append_length]; simp; omega
        simp only [List.getD, List.getElem?_eq_getElem hl, Option.getD_some]
        rw [monDAG_evalAll_getElem C hwf _ j hjLen]
        unfold MonDAGGate.evalStep
        simp only [hjOr, ↓reduceIte, hchild_wires j hjW hjLen, List.any_nil, Bool.or_false]
        rw [List.any_eq_true]
        exact ⟨v, hv, by simp [indicator]⟩
      have hany1 : out.wires.any (fun k => (MonDAG.evalAll C.gates (indicator {v})).getD k false) = true :=
        List.any_eq_true.mpr ⟨j, hjW, hj1⟩
      rw [hany1, thK, hammingWeight_indicator, Finset.card_singleton] at hind
      have hge' : K + 1 ≤ 1 := of_decide_eq_true hind.symm
      omega
    let andIdxs := out.wires.dedup.filter fun j =>
      if h : j < C.gates.length then !(C.gates[j]'h).isOr else false
    let F : MonDNF (2 * K + 1) := andIdxs.filterMap fun j =>
      if h : j < C.gates.length then some (C.gates[j]'h).vars.toFinset else none
    have hFlen : F.length ≤ C.gates.length := by
      have hnd : andIdxs.Nodup := (List.nodup_dedup _).filter _
      have hsub : andIdxs.toFinset ⊆ Finset.range C.gates.length := by
        intro j hj
        have hpred := (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
        by_cases hlt : j < C.gates.length
        · exact Finset.mem_range.mpr hlt
        · simp [hlt] at hpred
      calc F.length ≤ andIdxs.length := List.length_filterMap_le _ _
        _ = andIdxs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ (Finset.range C.gates.length).card := Finset.card_le_card hsub
        _ = C.gates.length := Finset.card_range _
    have hFeval : ∀ x, evalDNF F x = thK (2 * K + 1) (K + 1) x := by
      intro x
      rw [← hcomp x, hout_eval x]
      unfold MonDAGGate.evalStep
      simp only [hisOr, ↓reduceIte, hno_var, List.any_nil, Bool.false_or]
      apply Bool.eq_iff_iff.mpr
      rw [evalDNF_eq_true_iff, List.any_eq_true]
      constructor
      · rintro ⟨S, hS, hSx⟩
        rcases List.mem_filterMap.mp hS with ⟨j, hjIdx, hjSome⟩
        by_cases hlt : j < C.gates.length
        · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hjSome
          subst hjSome
          have hjW := (List.mem_dedup).mp (List.mem_filter.mp hjIdx).1
          have hjNotOr : (C.gates[j]'hlt).isOr = false := by
            have := (List.mem_filter.mp hjIdx).2
            simp only [hlt, ↓reduceDIte, Bool.not_eq_true'] at this; exact this
          refine ⟨j, hjW, ?_⟩
          have hl : j < (MonDAG.evalAll C.gates x).length := by
            unfold MonDAG.evalAll; rw [foldl_append_length]; simp; omega
          simp only [List.getD, List.getElem?_eq_getElem hl, Option.getD_some]
          rw [monDAG_evalAll_getElem C hwf x j hlt]
          simp only [MonDAGGate.evalStep, hjNotOr, Bool.false_eq_true, ↓reduceIte,
            hchild_wires j hjW hlt, List.all_nil, Bool.and_true, List.all_eq_true]
          intro v hv
          exact of_decide_eq_true hSx v (List.mem_toFinset.mpr hv)
        · simp [hlt] at hjSome
      · rintro ⟨j, hjW, hjVal⟩
        have hlt := lt_trans (hwf.1 C.output hout j hjW) hout
        have hl : j < (MonDAG.evalAll C.gates x).length := by
          unfold MonDAG.evalAll; rw [foldl_append_length]; simp; omega
        simp only [List.getD, List.getElem?_eq_getElem hl, Option.getD_some] at hjVal
        rw [monDAG_evalAll_getElem C hwf x j hlt] at hjVal
        cases hjOr : (C.gates[j]'hlt).isOr
        · simp only [MonDAGGate.evalStep, hjOr, Bool.false_eq_true, ↓reduceIte,
            hchild_wires j hjW hlt, List.all_nil, Bool.and_true, List.all_eq_true] at hjVal
          refine ⟨(C.gates[j]'hlt).vars.toFinset, ?_,
            decide_eq_true (fun v hv => hjVal v (List.mem_toFinset.mp hv))⟩
          rw [List.mem_filterMap]
          refine ⟨j, List.mem_filter.mpr ⟨(List.mem_dedup).mpr hjW, by simp [hlt, hjOr]⟩,
            by simp [hlt]⟩
        · simp [MonDAGGate.evalStep, hjOr, hno_or_child j hjW hlt hjOr,
            hchild_wires j hjW hlt] at hjVal
    have hchoose := monDNF_thK_size_ge_choose F hFeval
    have hsymm : (2 * K + 1).choose K = (2 * K + 1).choose (K + 1) := by
      have h := Nat.choose_symm (show K ≤ 2 * K + 1 by omega)
      have hsub : 2 * K + 1 - K = K + 1 := by omega
      rw [hsub] at h
      exact h.symm
    omega

private theorem size_mul_four_pow_lt_five_pow (S : ℕ) :
    S * 4 ^ (4 * (Nat.log 2 (S + 1) + 1)) < 5 ^ (4 * (Nat.log 2 (S + 1) + 1)) := by
  let m := Nat.log 2 (S + 1) + 1
  have hSlt : S < 2 ^ m := lt_trans (Nat.lt_succ_self S) (Nat.lt_pow_succ_log_self (by omega) _)
  have h24 : 2 * 4 ^ 4 ≤ 5 ^ 4 := by decide
  have hpow : 2 ^ m * (4 ^ 4) ^ m ≤ (5 ^ 4) ^ m := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left h24 m
  rw [← pow_mul, ← pow_mul] at hpow
  calc S * 4 ^ (4 * m)
      < 2 ^ m * 4 ^ (4 * m) := Nat.mul_lt_mul_of_pos_right hSlt (pow_pos (by omega) _)
    _ ≤ 5 ^ (4 * m) := hpow

private theorem size_lt_two_pow_t (S : ℕ) :
    S < 2 ^ (4 * (Nat.log 2 (S + 1) + 1)) := by
  let m := Nat.log 2 (S + 1) + 1
  have hSlt : S < 2 ^ m := lt_trans (Nat.lt_succ_self S) (Nat.lt_pow_succ_log_self (by omega) _)
  exact lt_of_lt_of_le hSlt (Nat.pow_le_pow_right (by omega) (by omega))

/-- **Boppana (1986) Master `Nat` Lower Bound for `MAJ_{2K + 1}` (All Depths `d ≥ 2`):**
Every well-formed `MonDAG (2 * K + 1)` of depth `≤ d` (`d ≥ 2`) computing `MAJ_{2K + 1}`
satisfies `K < (256 * (Nat.log 2 (C.gateCount + 1) + 1)) ^ (d - 1)`. -/
theorem boppana86_maj_odd_monDAG_nat_lb {d K : ℕ} (hd2 : 2 ≤ d)
    (C : MonDAG (2 * K + 1)) (hwf : C.WellFormed) (hd : C.depth ≤ d)
    (hcomp : ∀ x : Fin (2 * K + 1) → Bool, C.eval x = thK (2 * K + 1) (K + 1) x) :
    K < (256 * (Nat.log 2 (C.gateCount + 1) + 1)) ^ (d - 1) := by
  let S := C.gates.length
  let t := 4 * (Nat.log 2 (S + 1) + 1)
  have ht1 : 1 ≤ t := by omega
  change K < (256 * (Nat.log 2 (S + 1) + 1)) ^ (d - 1)
  by_cases hK0 : K = 0
  · subst hK0; exact pow_pos (by omega) _
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
    by_cases hd_eq2 : d = 2
    · subst hd_eq2
      have hch := depth2_monDAG_maj_lb hK1 C hwf hd hcomp
      have hmid := two_pow_le_mul_choose_middle (2 * K + 1)
      have hdiv : (2 * K + 1) / 2 = K := by omega
      rw [hdiv] at hmid
      have hpow : 2 ^ (2 * K + 1) ≤ (2 * K + 2) * S := le_trans hmid (Nat.mul_le_mul_left _ hch)
      have h2K : ∀ k : ℕ, 2 * k + 2 ≤ 2 ^ (k + 1) := by
        intro k
        induction k with
        | zero => norm_num
        | succ k ih =>
            have h1 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
            omega
      have hSge : 2 ^ K ≤ S := by
        have hmul : 2 ^ (K + 1) * 2 ^ K ≤ 2 ^ (K + 1) * S := by
          calc 2 ^ (K + 1) * 2 ^ K = 2 ^ (2 * K + 1) := by rw [← pow_add]; congr 1; omega
            _ ≤ (2 * K + 2) * S := hpow
            _ ≤ 2 ^ (K + 1) * S := Nat.mul_le_mul_right S (h2K K)
        exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) _)
      have hlog : K ≤ Nat.log 2 (S + 1) :=
        Nat.le_log_of_pow_le (by omega) (le_trans hSge (Nat.le_succ S))
      simp only [Nat.reduceSub, pow_one]
      omega
    · have hd3 : 3 ≤ d := by omega
      obtain ⟨C', hwf', hw', hlen', hd', hcomp'⟩ :=
        trim_monDAG_to_mon2DAG hK1 ht1 hd3 C hwf (size_mul_four_pow_lt_five_pow S) hd hcomp
      have hK1_lt : K / 2 < (32 * t) ^ (d - 1) :=
        boppana86_monotone_depth_collapse (by omega) ht1 C' hwf' hw'
          (lt_of_le_of_lt hlen' (size_lt_two_pow_t S)) hd' hcomp'
      have h2 : 2 * (32 * t) ^ (d - 1) ≤ (64 * t) ^ (d - 1) := by
        have h64 : 64 * t = 2 * (32 * t) := by omega
        rw [h64, mul_pow 2 (32 * t)]
        have h2pow : 2 ≤ 2 ^ (d - 1) := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.mul_le_mul_right ((32 * t) ^ (d - 1)) h2pow
      have h64_eq : 64 * t = 256 * (Nat.log 2 (S + 1) + 1) := by omega
      rw [← h64_eq]
      omega

/-- **Boppana (1986) Unconditional `Nat` Lower Bound for `Th_k^n` (`1 ≤ k ≤ n / 2`, `d ≥ 2`):**
Every well-formed `MonDAG n` of depth `≤ d` computing `Th_k^n` satisfies
`k - 1 < (256 * (Nat.log 2 (C.gateCount + 1) + 1)) ^ (d - 1)`. -/
theorem boppana86_thK_monDAG_nat_lb {n k d : ℕ} (hd2 : 2 ≤ d) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (C : MonDAG n) (hwf : C.WellFormed) (hd : C.depth ≤ d)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = thK n k x) :
    k - 1 < (256 * (Nat.log 2 (C.gateCount + 1) + 1)) ^ (d - 1) := by
  have hm : 2 * (k - 1) + 1 ≤ n := by omega
  let C' := C.restrictZeroPad hm
  have hwf' := monDAG_restrictZeroPad_wf hm C hwf
  have hd' := le_trans (monDAG_restrictZeroPad_depth hm C hwf) hd
  have hcomp' : ∀ y : Fin (2 * (k - 1) + 1) → Bool,
      C'.eval y = thK (2 * (k - 1) + 1) ((k - 1) + 1) y := by
    intro y
    rw [monDAG_restrictZeroPad_eval hm C hwf y, hcomp, thK_zeroPad_eq hm y,
      show (k - 1) + 1 = k by omega]
  have hres := boppana86_maj_odd_monDAG_nat_lb hd2 C' hwf' hd' hcomp'
  have hlen : C'.gateCount = C.gateCount := by simp [C', MonDAG.gateCount, MonDAG.restrictZeroPad]
  rwa [hlen] at hres

/-- **Boppana (1986) Unconditional `Nat` Lower Bound for `MAJ_n` (`n ≥ 1`, `d ≥ 2`):**
Every well-formed `MonDAG n` of depth `≤ d` computing `MAJ_n = Th_{⌈n/2⌉}^n` satisfies
`(n - 1) / 2 < (256 * (Nat.log 2 (C.gateCount + 1) + 1)) ^ (d - 1)`. -/
theorem boppana86_maj_monDAG_nat_lb {n d : ℕ} (hd2 : 2 ≤ d) (hn1 : 1 ≤ n)
    (C : MonDAG n) (hwf : C.WellFormed) (hd : C.depth ≤ d)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = maj n x) :
    (n - 1) / 2 < (256 * (Nat.log 2 (C.gateCount + 1) + 1)) ^ (d - 1) := by
  let K := (n - 1) / 2
  have hm : 2 * K + 1 ≤ n := by omega
  have hkEq : (n + 1) / 2 = K + 1 := by omega
  let C' := C.restrictZeroPad hm
  have hwf' := monDAG_restrictZeroPad_wf hm C hwf
  have hd' := le_trans (monDAG_restrictZeroPad_depth hm C hwf) hd
  have hcomp' : ∀ y : Fin (2 * K + 1) → Bool, C'.eval y = thK (2 * K + 1) (K + 1) y := by
    intro y
    rw [monDAG_restrictZeroPad_eval hm C hwf y, hcomp, maj, thK_zeroPad_eq hm y, hkEq]
  have hres := boppana86_maj_odd_monDAG_nat_lb hd2 C' hwf' hd' hcomp'
  have hlen : C'.gateCount = C.gateCount := by simp [C', MonDAG.gateCount, MonDAG.restrictZeroPad]
  rwa [hlen] at hres

private theorem exp_from_nat_log_lb {d M S : ℕ} (hd2 : 2 ≤ d)
    (hM : 2048 ^ (d - 1) ≤ M) (hS : 1 ≤ S)
    (hnat : M < (256 * (Nat.log 2 (S + 1) + 1)) ^ (d - 1)) :
    Real.exp ((1 / 2048 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (S : ℝ) := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  have hd1_nat : (d - 1 : ℕ) = ((d : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast : (M : ℝ) ≤ ((256 * (Nat.log 2 (S + 1) + 1) : ℕ) : ℝ) ^ (d - 1) := by
    exact_mod_cast le_of_lt hnat
  have hpow_r : (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤
      (256 * (Nat.log 2 (S + 1) + 1) : ℕ) := by
    have hnn1 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hnn2 : (0 : ℝ) ≤ (256 * (Nat.log 2 (S + 1) + 1) : ℕ) := Nat.cast_nonneg _
    have h1 := Real.rpow_le_rpow hnn1 hcast (by positivity : (0 : ℝ) ≤ 1 / ((d : ℝ) - 1))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn2, hd1_nat,
      mul_one_div_cancel (ne_of_gt hd1_pos), Real.rpow_one] at h1
    exact h1
  have hM_r : (2048 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
    have h2048 : (2048 : ℝ) ^ (d - 1) ≤ (M : ℝ) := by exact_mod_cast hM
    have h1 := Real.rpow_le_rpow (by positivity) h2048 (by positivity : (0 : ℝ) ≤ 1 / ((d : ℝ) - 1))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2048), hd1_nat,
      mul_one_div_cancel (ne_of_gt hd1_pos), Real.rpow_one] at h1
    exact h1
  have hlog_ge : (1 / 512 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) + 1 ≤
      (Nat.log 2 (S + 1) : ℝ) := by
    push_cast at hpow_r
    linarith
  have h2pow : (2 : ℝ) ^ (Nat.log 2 (S + 1)) ≤ (S + 1 : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : S + 1 ≠ 0)
  have hS2 : (S + 1 : ℝ) ≤ 2 * (S : ℝ) := by
    have : (1 : ℝ) ≤ S := by exact_mod_cast hS
    linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have := Real.exp_one_lt_d9
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hexp_le_pow : Real.exp ((1 / 2048 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) * 2 ≤
      (2 : ℝ) ^ (Nat.log 2 (S + 1)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2eq : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    conv_lhs => rw [h2eq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hMpos : (0 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by positivity
    nlinarith
  have h2S : Real.exp ((1 / 2048 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) * 2 ≤ 2 * (S : ℝ) :=
    le_trans hexp_le_pow (le_trans h2pow hS2)
  linarith

/-- **Boppana (1986) Explicit Exponential Lower Bound for `Th_k^n` (`MonDAG`):**
For every depth `d ≥ 2`, `1 ≤ k ≤ n / 2`, and `k ≥ 2048 ^ (d - 1) + 1`, every well-formed
`MonDAG n` of depth `≤ d` computing `Th_k^n` has gate count
`≥ Real.exp ((1 / 4096) * k ^ (1 / (d - 1)))`. -/
theorem boppana86_thK_monDAG_exp_lb {n k d : ℕ} (hd2 : 2 ≤ d) (h2k : 2 * k ≤ n)
    (hkLarge : 2048 ^ (d - 1) + 1 ≤ k)
    (C : MonDAG n) (hwf : C.WellFormed) (hd : C.depth ≤ d)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = thK n k x) :
    Real.exp ((1 / 4096 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.gateCount : ℝ) := by
  have hk1 : 1 ≤ k := by
    have := Nat.one_le_pow (d - 1) 2048 (by omega); omega
  have hS1 : 1 ≤ C.gateCount := by
    by_contra h0
    have hlen0 : C.gates.length = 0 := by unfold MonDAG.gateCount at h0; omega
    have hempty : C.gates = [] := List.eq_nil_of_length_eq_zero hlen0
    have h1 := hcomp (fun _ => true)
    have hev0 : C.eval (fun _ => true) = false := by simp [MonDAG.eval, MonDAG.evalAll, hempty]
    rw [hev0] at h1
    have hth : thK n k (fun _ => true) = true := by
      unfold thK hammingWeight
      simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]
      exact decide_eq_true (by omega)
    rw [hth] at h1; exact Bool.noConfusion h1
  have hnat := boppana86_thK_monDAG_nat_lb hd2 hk1 h2k C hwf hd hcomp
  have hexp := exp_from_nat_log_lb hd2 (show 2048 ^ (d - 1) ≤ k - 1 by omega) hS1 hnat
  refine le_trans (Real.exp_le_exp.mpr ?_) hexp
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hk_half : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
    have hk2 : 2 ≤ k := by
      have h2048 : 2048 ≤ 2048 ^ (d - 1) := by
        calc 2048 = 2048 ^ 1 := (pow_one _).symm
          _ ≤ 2048 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have h2pow : (2 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))
        ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_one_of_le₀ (by linarith) (le_of_lt hd1_pos))
      _ = 2 := Real.rpow_one 2
  have hrpow : (k : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) / 2 ≤
      ((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
    have hdiv : ((k : ℝ) / 2) ^ ((1 : ℝ) / ((d : ℝ) - 1)) =
        (k : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) / (2 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) :=
      Real.div_rpow (Nat.cast_nonneg k) (by norm_num) _
    have h1 := Real.rpow_le_rpow (by positivity) hk_half (by positivity : (0 : ℝ) ≤ 1 / ((d : ℝ) - 1))
    rw [hdiv] at h1
    have h2 : (k : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) / 2 ≤
        (k : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) / (2 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h2pow
    exact le_trans h2 h1
  linarith

/-- **Boppana (1986) Explicit Exponential Lower Bound for `MAJ_n` (`MonDAG`):**
For every depth `d ≥ 2` and `n ≥ 2 * 2048 ^ (d - 1) + 1`, every well-formed `MonDAG n` of
depth `≤ d` computing `MAJ_n` has gate count `≥ Real.exp ((1 / 8192) * n ^ (1 / (d - 1)))`. -/
theorem boppana86_maj_monDAG_exp_lb {n d : ℕ} (hd2 : 2 ≤ d)
    (hnLarge : 2 * 2048 ^ (d - 1) + 1 ≤ n)
    (C : MonDAG n) (hwf : C.WellFormed) (hd : C.depth ≤ d)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = maj n x) :
    Real.exp ((1 / 8192 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.gateCount : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hS1 : 1 ≤ C.gateCount := by
    by_contra h0
    have hlen0 : C.gates.length = 0 := by unfold MonDAG.gateCount at h0; omega
    have hempty : C.gates = [] := List.eq_nil_of_length_eq_zero hlen0
    have h1 := hcomp (fun _ => true)
    have hev0 : C.eval (fun _ => true) = false := by simp [MonDAG.eval, MonDAG.evalAll, hempty]
    rw [hev0] at h1
    have hmaj : maj n (fun _ => true) = true := by
      unfold maj thK hammingWeight
      simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]
      exact decide_eq_true (by omega)
    rw [hmaj] at h1; exact Bool.noConfusion h1
  have hnat := boppana86_maj_monDAG_nat_lb hd2 hn1 C hwf hd hcomp
  have hexp := exp_from_nat_log_lb hd2 (show 2048 ^ (d - 1) ≤ (n - 1) / 2 by omega) hS1 hnat
  refine le_trans (Real.exp_le_exp.mpr ?_) hexp
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hn_quarter : (n : ℝ) / 4 ≤ (((n - 1) / 2 : ℕ) : ℝ) := by
    have h2048 : 2048 ≤ 2048 ^ (d - 1) := by
      calc 2048 = 2048 ^ 1 := (pow_one _).symm
        _ ≤ 2048 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hnat4 : n ≤ 4 * ((n - 1) / 2) := by omega
    have hreal4 : (n : ℝ) ≤ 4 * (((n - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat4
    linarith
  have h4pow : (4 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤ 4 := by
    calc (4 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))
        ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_one_of_le₀ (by linarith) (le_of_lt hd1_pos))
      _ = 4 := Real.rpow_one 4
  have hrpow : (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) / 4 ≤
      (((n - 1) / 2 : ℕ) : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
    have hdiv : ((n : ℝ) / 4) ^ ((1 : ℝ) / ((d : ℝ) - 1)) =
        (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) / (4 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) :=
      Real.div_rpow (Nat.cast_nonneg n) (by norm_num) _
    have h1 := Real.rpow_le_rpow (by positivity) hn_quarter
      (by positivity : (0 : ℝ) ≤ 1 / ((d : ℝ) - 1))
    rw [hdiv] at h1
    have h2 : (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) / 4 ≤
        (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) / (4 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h4pow
    exact le_trans h2 h1
  linarith

end PNP.Boppana86
