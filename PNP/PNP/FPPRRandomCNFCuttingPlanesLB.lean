/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FPPRMonotoneRealCircuitInterpolationCore
import PNP.ABERes2WeakPHPLowerBound

/-!
# Random `Θ(log n)`-CNFs Require Exponential Syntactic & Semantic Cutting Planes Refutations

This module proves the main theorem of Fleming–Pankratov–Pitassi–Robere (*J. ACM* **69**(3),
Article 19, 2022, `doi:10.1145/3486680`; *FOCS* 2017, `doi:10.1109/focs.2017.19`): random
`k`-CNFs with `k = Θ(log n)` and polynomially many clauses are, with high probability,
unsatisfiable and require exponential-size Cutting Planes refutations, even when coefficients are
unbounded. The proof composes the `UnsatCert` extraction of
`PNP.FPPRMonotoneRealCircuitInterpolationCore` with the finite typical-event counting and the
sunflower-plucking monotone real-circuit lower bound of `PNP.HrubesPudlakRandomCNFCPLB`
(Hrubeš–Pudlák proved the same Cutting Planes theorem concurrently by the same reduction to
monotone real circuits).

Parameters, for `n₀` with `112 ≤ log₂ n₀` (`fppr_param_bounds`):
- `n = n₀ + n₀` variables, `L = log₂ n₀ + 2`;
- clause width `k = 48 * L`, so `48 * log₂ n₀ ≤ k ≤ 50 * log₂ n₀`;
- clause count `m = 4 * n₀ * 2 ^ k ≤ 2 ^ 99 * n₀ ^ 49`;
- exponent parameter `t = 2 ^ (log₂ n₀ / 8)` with `t ^ 8 ≤ n₀ < 256 * t ^ 8`, so
  `t = Θ(n₀ ^ (1 / 8))` and the size bound `2 ^ (t - 1)` is `2 ^ Ω(n ^ (1 / 8))`.

## Main Results

1. **Monotone Real `UnsatCert` Lower Bound (`Section 2`, `fppr_goodKCNF_unsatCert_mrc_lb`):**
   every all-binary monotone real `UnsatCert` circuit for a typical formula `F` has size
   `≥ 2 ^ t`, obtained by projecting onto the balanced sub-formula `hpGoodCNF F`.
2. **Semantic & Syntactic Lower Bounds for Typical Formulas (`Section 3`):**
   `fppr_goodKCNF_semCP_lb` and `fppr_goodKCNF_cp_lb` give `2 ^ (t - 1) ≤ π.size` for every
   semantic (arbitrary sound 2-premise inferences) and every syntactic Cutting Planes refutation.
3. **Main Theorem (`Section 4`, `fppr_random_theta_log_n_cp_exp_lb`):** at least a
   `1 - 2 ^ (-L)` fraction of all `m`-clause `k`-CNFs on `n` variables are unsatisfiable and
   every syntactic or semantic Cutting Planes refutation of each of them has size
   `≥ 2 ^ (t - 1)`; `fppr_exists_hard_unsat_kcnf` extracts a concrete hard formula.
4. **Contrast with the Pigeonhole Principle (`fppr_random_vs_php_contrast`):** `PHP` has
   polynomial-size Cutting Planes refutations yet requires exponential `Res(2)` refutations,
   whereas random `Θ(log n)`-CNFs are exponentially hard already for Cutting Planes.
-/

namespace PNP.FPPRRandomCNFCuttingPlanesLB

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakRealMonotoneCore
open PNP.MonotoneUnsatCertificateCore
open PNP.CuttingPlanesRealInterpolationCore
open PNP.SemanticVsSyntacticCuttingPlanes
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.FPPRRandomThetaLogNCNFCore
open PNP.FPPRMonotoneRealCircuitInterpolationCore

/-! ## Section 1: Filtered-List Index Maps -/

/-- Position of list entry `i` inside `l.filter p`, or `none` when the entry is filtered out. -/
def filterIdxMap {α : Type*} (p : α → Bool) :
    (l : List α) → Fin l.length → Option (Fin (l.filter p).length)
  | [], i => Fin.elim0 i
  | a :: as, i =>
      Fin.cases
        (if h : p a = true then some ⟨0, by simp [h]⟩ else none)
        (fun i' =>
          (filterIdxMap p as i').map fun j =>
            if h : p a = true then ⟨j.val + 1, by simp [h]⟩
            else ⟨j.val, by simp [h]⟩)
        i

/-- A kept entry is found at its reported position in the filtered list. -/
theorem filterIdxMap_some {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (i : Fin l.length) (j : Fin (l.filter p).length),
      filterIdxMap p l i = some j →
      let fp := l.filter p
      fp[j.val]'j.isLt = l[i.val]'i.isLt := by
  intro l
  induction l with
  | nil => intro i; exact Fin.elim0 i
  | cons a as ih =>
      intro i j hj
      induction i using Fin.induction with
      | zero =>
          dsimp only [filterIdxMap, Fin.cases_zero] at hj
          by_cases ha : p a = true
          · simp only [ha, ↓reduceDIte, Option.some.injEq] at hj
            have hv : j.val = 0 := congrArg Fin.val hj.symm
            simp [ha, hv]
          · simp only [ha] at hj; cases hj
      | succ i' _ =>
          dsimp only [filterIdxMap, Fin.cases_succ] at hj
          cases hrec : filterIdxMap p as i' with
          | none => rw [hrec] at hj; simp at hj
          | some j' =>
              rw [hrec] at hj; simp only [Option.map_some, Option.some.injEq] at hj
              by_cases ha : p a = true
              · simp only [ha, ↓reduceDIte] at hj; subst hj; simpa [ha] using ih i' j' hrec
              · simp only [ha] at hj; subst hj; simpa [ha] using ih i' j' hrec

/-- A dropped entry fails the filter predicate. -/
theorem filterIdxMap_none {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (i : Fin l.length),
      filterIdxMap p l i = none → p (l[i.val]'i.isLt) = false := by
  intro l
  induction l with
  | nil => intro i; exact Fin.elim0 i
  | cons a as ih =>
      intro i hi
      induction i using Fin.induction with
      | zero =>
          dsimp only [filterIdxMap, Fin.cases_zero] at hi
          by_cases ha : p a = true
          · simp only [ha, ↓reduceDIte] at hi; cases hi
          · exact Bool.eq_false_iff.mpr ha
      | succ i' _ =>
          dsimp only [filterIdxMap, Fin.cases_succ] at hi
          cases hrec : filterIdxMap p as i' with
          | none => simpa using ih i' hrec
          | some j' => rw [hrec] at hi; simp only [Option.map_some] at hi; cases hi

/-! ## Section 2: Monotone Real `UnsatCert` Lower Bound for Typical Formulas -/

/-- **Monotone Real `UnsatCert` Lower Bound:** for every `112 ≤ log₂ n₀` and every formula `F`
in the typical event `HrubesPudlakGoodKCNF n₀`, every all-binary monotone real `UnsatCert`
circuit for `F` has size `≥ 2 ^ t`. The circuit is projected onto the balanced sub-formula
`hpGoodCNF F` (dropped clauses are satisfied on the promise sets `hpGamma0 F`, `hpGamma1 F`),
where the sunflower-plucking bound `hp_gamma_mrc_exp_lb` applies. -/
theorem fppr_goodKCNF_unsatCert_mrc_lb {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀)
    {F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)}
    (hgood : HrubesPudlakGoodKCNF n₀ F) {C₀ : MonotoneRealCircuit F.toCNF.length}
    (hC₀bin : AllBinaryMRC C₀) (hC₀cert : IsRealUnsatCertificate F.toCNF C₀) :
    2 ^ hpParamT n₀ ≤ C₀.size := by
  let k := hpParamK n₀; let m := hpParamM n₀
  let pBal : Fin m → Bool := fun j => isBalancedKClause n₀ k (F j)
  let baseList := List.finRange m
  have hlen_full : F.toCNF.length = baseList.length := by
    rw [KCNF.toCNF_length, List.length_finRange]
  let good := hpGoodCNF F
  have hlen_good : (baseList.filter pBal).length = good.length := by
    dsimp only [good, hpGoodCNF, hpGoodIndices, baseList, pBal]; exact (List.length_map _).symm
  let idxMap (i : Fin F.toCNF.length) : Option (Fin good.length) :=
    (filterIdxMap pBal baseList (i.cast hlen_full)).map (Fin.cast hlen_good)
  have hmap_clause : ∀ (i : Fin F.toCNF.length) (j : Fin good.length),
      idxMap i = some j → F.toCNF[i.val]'i.isLt = good[j.val]'j.isLt := by
    intro i j hij
    dsimp only [idxMap] at hij
    cases hrec : filterIdxMap pBal baseList (i.cast hlen_full) with
    | none => rw [hrec] at hij; cases hij
    | some j₀ =>
        rw [hrec] at hij; simp only [Option.map_some, Option.some.injEq] at hij; subst hij
        have hmatch := filterIdxMap_some pBal baseList (i.cast hlen_full) j₀ hrec
        let flt := baseList.filter pBal
        have hLHS : F.toCNF[i.val]'i.isLt =
            (F (baseList[(i.cast hlen_full).val]'(i.cast hlen_full).isLt)).toClause :=
          @List.getElem_map _ _ (fun idx => (F idx).toClause) baseList i.val _
        have hRHS : good[(j₀.cast hlen_good).val]'(j₀.cast hlen_good).isLt =
            (F (flt[j₀.val]'j₀.isLt)).toClause :=
          @List.getElem_map _ _ (fun idx => (F idx).toClause) flt j₀.val _
        exact hLHS.trans (Eq.trans (congrArg (fun x => (F x).toClause) hmatch.symm) hRHS.symm)
  have hdropped : ∀ i : Fin F.toCNF.length, idxMap i = none →
      ∀ α₀ α₁, hpGamma0 F α₀ → hpGamma1 F α₁ →
      (F.toCNF[i.val]'i.isLt).eval (joinAssign α₀ α₁) = true := by
    intro i hnone α₀ α₁ hG0 hG1
    dsimp only [idxMap] at hnone
    cases hrec : filterIdxMap pBal baseList (i.cast hlen_full) with
    | some j₀ => rw [hrec] at hnone; cases hnone
    | none =>
        have hpf := filterIdxMap_none pBal baseList (i.cast hlen_full) hrec
        let j := baseList[(i.cast hlen_full).val]'(i.cast hlen_full).isLt
        have hLHS : F.toCNF[i.val]'i.isLt = (F j).toClause :=
          @List.getElem_map _ _ (fun idx => (F idx).toClause) baseList i.val _
        rw [hLHS, clause_eval_joinAssign]
        have hnotbal : ¬ (hpParamK0 n₀ ≤ (kClauseVars0 (F j)).card ∧
            hpParamK0 n₀ ≤ (kClauseVars1 (F j)).card) := fun hb => by
          have hdec := decide_eq_true hb
          dsimp only [pBal, isBalancedKClause] at hpf
          rw [hdec] at hpf
          cases hpf
        by_cases h0 : (kClauseVars0 (F j)).card < hpParamK0 n₀
        · rw [hG1 j (decide_eq_true h0), Bool.or_true]
        · rw [hG0 j (decide_eq_true (by omega : (kClauseVars1 (F j)).card < hpParamK0 n₀)),
            Bool.true_or]
  obtain ⟨C', hC'sz, _, hC'cert⟩ :=
    hp_unsatCert_subcnf_projection hC₀bin hC₀cert idxMap hmap_clause hdropped
  exact le_trans (hp_gamma_mrc_exp_lb hln hgood hC'cert) hC'sz

/-! ## Section 3: Explicit Parameters & Lower Bounds for Typical Formulas -/

/-- Linear-versus-exponential growth: `392 * q + 445 ≤ 2 ^ q` for every `q ≥ 14`. -/
theorem linear_le_two_pow_of_ge_14 : ∀ q : Nat, 14 ≤ q → 392 * q + 445 ≤ 2 ^ q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q _ ih =>
      rw [Nat.pow_succ]
      omega

/-- **Explicit Parameter Bounds (`fppr_param_bounds`):** for `112 ≤ log₂ n₀`,
- the clause width satisfies `48 * log₂ n₀ ≤ k ≤ 50 * log₂ n₀` (so `k = Θ(log n)`);
- the clause count satisfies `m ≤ 2 ^ (49 * L + 1)` and `m ≤ 2 ^ 99 * n₀ ^ 49` (polynomial);
- the exponent parameter satisfies `t ^ 8 ≤ n₀ < 256 * t ^ 8` (so `t = Θ(n₀ ^ (1 / 8))`);
- the slack satisfies `3 * m + 2 ≤ 2 ^ (t - 1)`. -/
theorem fppr_param_bounds {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    48 * Nat.log2 n₀ ≤ hpParamK n₀ ∧ hpParamK n₀ ≤ 50 * Nat.log2 n₀ ∧
    hpParamM n₀ ≤ 2 ^ (49 * hpParamL n₀ + 1) ∧
    hpParamM n₀ ≤ 2 ^ 99 * n₀ ^ 49 ∧
    hpParamT n₀ ^ 8 ≤ n₀ ∧ n₀ < 256 * hpParamT n₀ ^ 8 ∧
    3 * hpParamM n₀ + 2 ≤ 2 ^ (hpParamT n₀ - 1) := by
  have hn0 : n₀ ≠ 0 := by
    intro h
    rw [h] at hln
    simp at hln
  let ln := Nat.log2 n₀
  let q := ln / 8
  have hpow_le : 2 ^ ln ≤ n₀ := Nat.log2_self_le hn0
  have hlt_pow : n₀ < 2 ^ (ln + 1) := Nat.lt_log2_self
  have hdm : ln = 8 * q + ln % 8 := (Nat.div_add_mod ln 8).symm
  have hrm : ln % 8 < 8 := Nat.mod_lt ln (by omega)
  have hq : 14 ≤ q := by omega
  have hK : hpParamK n₀ = 48 * (ln + 2) := by rw [hpParamK_eq, hpParamL_eq]
  have hM : hpParamM n₀ = 4 * n₀ * 2 ^ (48 * (ln + 2)) := by rw [hpParamM_eq, hK]
  have hT : hpParamT n₀ = 2 ^ q := hpParamT_eq n₀
  have hL : hpParamL n₀ = ln + 2 := hpParamL_eq n₀
  have hm_le : hpParamM n₀ ≤ 2 ^ (49 * (ln + 2) + 1) := by
    rw [hM]
    calc 4 * n₀ * 2 ^ (48 * (ln + 2)) ≤ 2 ^ (ln + 3) * 2 ^ (48 * (ln + 2)) := by
          refine Nat.mul_le_mul_right _ ?_
          rw [show ln + 3 = (ln + 1) + 2 by omega, Nat.pow_add]
          omega
      _ = 2 ^ (49 * (ln + 2) + 1) := by rw [← Nat.pow_add]; congr 1; omega
  have hm_poly : hpParamM n₀ ≤ 2 ^ 99 * n₀ ^ 49 := by
    calc hpParamM n₀ ≤ 2 ^ (49 * (ln + 2) + 1) := hm_le
      _ = 2 ^ 99 * (2 ^ ln) ^ 49 := by
          rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ 99 * n₀ ^ 49 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow_le 49)
  have ht8 : hpParamT n₀ ^ 8 ≤ n₀ := by
    rw [hT, ← Nat.pow_mul]
    calc 2 ^ (q * 8) ≤ 2 ^ ln := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ n₀ := hpow_le
  have hlt8 : n₀ < 256 * hpParamT n₀ ^ 8 := by
    rw [hT, ← Nat.pow_mul]
    calc n₀ < 2 ^ (ln + 1) := hlt_pow
      _ ≤ 2 ^ (8 + q * 8) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 256 * 2 ^ (q * 8) := by rw [Nat.pow_add]
  have hslack : 3 * hpParamM n₀ + 2 ≤ 2 ^ (hpParamT n₀ - 1) := by
    have hlin := linear_le_two_pow_of_ge_14 q hq
    have ht_ge : 49 * (ln + 2) + 3 ≤ hpParamT n₀ - 1 := by rw [hT]; omega
    have hm4 : 4 ≤ hpParamM n₀ := by
      rw [hM]
      have h1 : 1 ≤ 2 ^ (48 * (ln + 2)) := Nat.one_le_two_pow
      have h2 : 1 ≤ n₀ := Nat.pos_of_ne_zero hn0
      calc 4 = 4 * 1 * 1 := rfl
        _ ≤ 4 * n₀ * 2 ^ (48 * (ln + 2)) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 h2) h1
    calc 3 * hpParamM n₀ + 2 ≤ 4 * hpParamM n₀ := by omega
      _ ≤ 4 * 2 ^ (49 * (ln + 2) + 1) := Nat.mul_le_mul_left _ hm_le
      _ = 2 ^ (49 * (ln + 2) + 3) := by
          rw [show 49 * (ln + 2) + 3 = (49 * (ln + 2) + 1) + 2 by omega, Nat.pow_add]
          ring
      _ ≤ 2 ^ (hpParamT n₀ - 1) := Nat.pow_le_pow_right (by omega) ht_ge
  refine ⟨by rw [hK]; omega, by rw [hK]; omega, by rw [hL]; exact hm_le, hm_poly, ht8, hlt8,
    hslack⟩

/-- Halving the circuit bound absorbs the extraction overhead: `2 ^ t ≤ S + 3 * m + 2` implies
`2 ^ (t - 1) ≤ S` in the parameter regime of `fppr_param_bounds`. -/
theorem fppr_absorb_overhead {n₀ S : Nat} (hln : 112 ≤ Nat.log2 n₀)
    (h : 2 ^ hpParamT n₀ ≤ S + 3 * hpParamM n₀ + 2) : 2 ^ (hpParamT n₀ - 1) ≤ S := by
  obtain ⟨_, _, _, _, _, _, hslack⟩ := fppr_param_bounds hln
  have ht_pos : 1 ≤ hpParamT n₀ := by rw [hpParamT_eq]; exact Nat.one_le_two_pow
  have h2t : 2 ^ hpParamT n₀ = 2 ^ (hpParamT n₀ - 1) + 2 ^ (hpParamT n₀ - 1) := by
    rw [show (2 : Nat) ^ (hpParamT n₀ - 1) + 2 ^ (hpParamT n₀ - 1) =
      2 ^ (hpParamT n₀ - 1) * 2 by ring, ← Nat.pow_succ]
    congr 1
    omega
  omega

/-- **Semantic Cutting Planes Lower Bound for Typical Formulas:** every 2-premise semantic
Cutting Planes refutation of a typical formula has size `≥ 2 ^ (t - 1)`. -/
theorem fppr_goodKCNF_semCP_lb {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀)
    {F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)} (hgood : HrubesPudlakGoodKCNF n₀ F)
    (π : SemCPProof F.toCNF) : 2 ^ (hpParamT n₀ - 1) ≤ π.size := by
  have h := fppr_semCP_size_lb_of_mrc_lb
    (fun C hbin hcert => fppr_goodKCNF_unsatCert_mrc_lb hln hgood hbin hcert) π
  rw [KCNF.toCNF_length] at h
  exact fppr_absorb_overhead hln h

/-- **Syntactic Cutting Planes Lower Bound for Typical Formulas:** every Cutting Planes
refutation (unbounded integer coefficients, Gomory–Chvátal division) of a typical formula has
size `≥ 2 ^ (t - 1)`. -/
theorem fppr_goodKCNF_cp_lb {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀)
    {F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)} (hgood : HrubesPudlakGoodKCNF n₀ F)
    (π : CPProof F.toCNF) : 2 ^ (hpParamT n₀ - 1) ≤ π.size := by
  have h := fppr_cp_size_lb_of_mrc_lb
    (fun C hbin hcert => fppr_goodKCNF_unsatCert_mrc_lb hln hgood hbin hcert) π
  rw [KCNF.toCNF_length] at h
  exact fppr_absorb_overhead hln h

/-! ## Section 4: Main Theorem & Contrast with the Pigeonhole Principle -/

/-- The exceptional set of the main theorem: formulas that are atypical or satisfiable. -/
noncomputable def fpprExceptional (n₀ : Nat) :
    Finset (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) :=
  @Finset.filter _
    (fun F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀) =>
      ¬ HrubesPudlakGoodKCNF n₀ F ∨ ∃ α : Assignment (n₀ + n₀), F.toCNF.eval α = true)
    (Classical.decPred _) Finset.univ

/-- **Fleming–Pankratov–Pitassi–Robere Main Theorem (`fppr_random_theta_log_n_cp_exp_lb`):**
for every `n₀` with `112 ≤ log₂ n₀` (`n = 2 * n₀` variables, `k = 48 * (log₂ n₀ + 2)`,
`m = 4 * n₀ * 2 ^ k`, `t = 2 ^ (log₂ n₀ / 8)`):
- at most a `2 ^ (-L)` fraction of all `m`-clause `k`-CNFs are exceptional; and
- every non-exceptional formula `F` is unsatisfiable, every syntactic and every semantic Cutting
  Planes refutation of `F` has size `≥ 2 ^ (t - 1)`, and every syntactic refutation `π` yields a
  monotone real `UnsatCert` circuit of size `≤ π.size + 3 * m + 2` with a monotone Boolean
  threshold separator. -/
theorem fppr_random_theta_log_n_cp_exp_lb {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    2 ^ hpParamL n₀ * (fpprExceptional n₀).card ≤
      Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) ∧
    ∀ F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀), F ∉ fpprExceptional n₀ →
      F.toCNF.Unsatisfiable ∧
      (∀ π : CPProof F.toCNF, 2 ^ (hpParamT n₀ - 1) ≤ π.size) ∧
      (∀ π : SemCPProof F.toCNF, 2 ^ (hpParamT n₀ - 1) ≤ π.size) ∧
      (∀ π : CPProof F.toCNF, ∃ C : MonotoneRealCircuit F.toCNF.length,
        C.size ≤ π.size + 3 * hpParamM n₀ + 2 ∧ AllBinaryMRC C ∧
        IsRealUnsatCertificate F.toCNF C ∧
        IsUnsatCertSeparator F.toCNF (fun s => decide ((1 : ℚ) ≤ C.eval s))) := by
  obtain ⟨hcount, hhard⟩ := hrubes_pudlak_random_kcnf_cp_exp_lb hln
  refine ⟨hcount, fun F hF => ?_⟩
  have hgood : HrubesPudlakGoodKCNF n₀ F := by
    by_contra hg
    apply hF
    simp only [fpprExceptional, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inl hg
  obtain ⟨hunsat, hcp⟩ := hhard F hF
  refine ⟨hunsat, hcp, fun π => fppr_goodKCNF_semCP_lb hln hgood π, fun π => ?_⟩
  obtain ⟨C, hsz, hbin, hcert, hsep⟩ := fppr_cp_to_monoRealCircuit F.toCNF π
  refine ⟨C, ?_, hbin, hcert, hsep⟩
  have hlen : F.toCNF.length = hpParamM n₀ := KCNF.toCNF_length F
  omega

/-- **Existence of Hard Unsatisfiable `Θ(log n)`-CNFs:** for every `n₀` with `112 ≤ log₂ n₀`
there is an unsatisfiable `k`-CNF on `2 * n₀` variables with `m` clauses all of whose syntactic
and semantic Cutting Planes refutations have size `≥ 2 ^ (t - 1)`. -/
theorem fppr_exists_hard_unsat_kcnf {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    ∃ F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀),
      F.toCNF.Unsatisfiable ∧
      (∀ π : CPProof F.toCNF, 2 ^ (hpParamT n₀ - 1) ≤ π.size) ∧
      (∀ π : SemCPProof F.toCNF, 2 ^ (hpParamT n₀ - 1) ≤ π.size) := by
  obtain ⟨hcount, hhard⟩ := fppr_random_theta_log_n_cp_exp_lb hln
  have hn0 : 1 ≤ n₀ := by
    rcases Nat.eq_zero_or_pos n₀ with h | h
    · rw [h] at hln; simp at hln
    · exact h
  have hpos : 0 < Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) := by
    rw [card_kCNF]
    exact Nat.pow_pos (Nat.pow_pos (by omega))
  have h2L : 2 ≤ 2 ^ hpParamL n₀ := by
    rw [hpParamL_eq]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (Nat.log2 n₀ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : (fpprExceptional n₀).card <
      (Finset.univ : Finset (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀))).card := by
    rw [Finset.card_univ]
    have h2 : 2 * (fpprExceptional n₀).card ≤
        Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) :=
      le_trans (Nat.mul_le_mul_right _ h2L) hcount
    omega
  obtain ⟨F, _, hF⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hunsat, hcp, hsem, _⟩ := hhard F hF
  exact ⟨F, hunsat, hcp, hsem⟩

/-- **Random `Θ(log n)`-CNFs vs. the Pigeonhole Principle (`fppr_random_vs_php_contrast`):**
`PHP^{n+1}_n` has Cutting Planes refutations with `≤ 3 * (n + 1) ^ 3` lines and bit size
`≤ 70 * (n + 1) ^ 6` yet requires `Res(2)` refutations of size `≥ 2 ^ (⌊n ^ (1 / 125)⌋ / 8)`,
whereas hard unsatisfiable random `Θ(log n)`-CNFs exist for both syntactic and semantic
Cutting Planes. -/
theorem fppr_random_vs_php_contrast :
    (∀ n₀ : Nat, 112 ≤ Nat.log2 n₀ →
      ∃ F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀),
        F.toCNF.Unsatisfiable ∧
        (∀ π : CPProof F.toCNF, 2 ^ (hpParamT n₀ - 1) ≤ π.size) ∧
        (∀ π : SemCPProof F.toCNF, 2 ^ (hpParamT n₀ - 1) ≤ π.size)) ∧
    (∀ n : Nat, (2 ^ 17) ^ 125 ≤ n →
      (∃ π : CPProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3 ∧
        PNP.DisjunctiveCuttingPlanes.cpProofBitSize π ≤ 70 * (n + 1) ^ 6) ∧
      ∀ π : PNP.ABERes2BottleneckCore.Res2Proof (phpCNF n),
        2 ^ (PNP.AC0FregePHPLowerBound.natRoot 125 n / 8) ≤ π.symbolSize) :=
  ⟨fun _ hln => fppr_exists_hard_unsat_kcnf hln,
    fun n hn => PNP.ABERes2WeakPHPLowerBound.cp_vs_res2_php n hn⟩

end PNP.FPPRRandomCNFCuttingPlanesLB
