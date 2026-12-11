/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.AtseriasF2GaussianCore

/-!
# Prime-Field Indicator Partition & CSP Linear-Constraint Lemmas (`Atserias15 Lemmas 5–7`)

Develops the prime-field (`𝔽_p`) indicator domain-partition (`LS_2`) and constraint-tuple lemmas
needed for Albert Atserias (*A Note on Semi-Algebraic Proofs and Gaussian Elimination over Prime
Fields*, `https://arxiv.org/abs/1502.03974`):

1. **Inductive `LS_2` Domain Partition & Pairwise Mutex from `cspToCNF` (`Section 1`):**
   - `fpMutex_ls2`: derives `X_{v, r₁} * X_{v, r₂} = 0` (`r₁ ≠ r₂`) in `LS_2`.
   - `cspToCNF_derives_Z_ls2`: derives `∑_{a : Fin p} X_{v, a} - 1 = 0` inductively in `O(p^2)`
     steps per variable at degree `≤ 2` (`LS_2`), refuting the `(1/2, 1/2, 1/2)` LP relaxation on `K₃`.

2. **Tightened `M'_τ` (`Lemmas 5'–7'`, degree `≤ w + 1`) & Full `M_z` (`Lemmas 5–7`, degree `≤ w * p + 1`):**
   - `atserias15_lemma_5_tight`, `atserias15_lemma_6_tight`, `atserias15_lemma_7_tight`.
   - `atserias15_lemma_5_mz`, `atserias15_lemma_6_mz`, `atserias15_lemma_7_mz`.
-/

namespace PNP.AtseriasPrimeFieldLemmasCore

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF CNF.eval)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix)
open PNP.AC02FregeWRPBarrier (rowSupport f2LinearSystemCNF)
open PNP.BoundaryExpanderKCNFCore (expanderMod2CNF)
open PNP.CSPProofComplexityCore
  (RelSymbol RelTemplate CSPConstraint CSPInstance CSPUnsat
   allFinTuples mem_allFinTuples allFinTuples_length finTupleCons finSumNat
   linRel linTemplate cspVar cspToRelHom cspToCNF)
open PNP.BerkholzResolutionWidthHardness (homCNF)
open PNP.MaltsevLinearCSPSeparationsCore
  (expanderMod2CSP expanderMod2CSP_unsat expanderMod3CSP expanderMod3CSP_unsat)
open PNP.AlgebraicProofCore (polyDeg polyDeg_X_le polyDeg_neg polyDeg_sum_le)
open PNP.DynamicSemiAlgProofCore
open PNP.DynamicSemiAlgGHP02Core
open PNP.AtseriasF2GaussianCore

-- Zero equation derivation from `S.extZero`.
private noncomputable def extZeroEq {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) : SemiAlgEqExt S 0 2 3 :=
  let ez := S.extZero
  { state := ez.state
    idxPos := ez.idx
    idxNeg := ez.idx
    pos_lt := ez.idx_lt
    neg_lt := ez.idx_lt
    pos_eq := ez.line_eq
    neg_eq := by rw [ez.line_eq, neg_zero]
    len_le := ez.len_le
    steps_le := by have := ez.steps_le; omega
    size_le := by have := ez.size_le; omega
    preserves := ez.preserves }

/-! ## Section 1: Inductive `LS_2` Domain Partition `Z` & Pairwise Mutex from `cspToCNF` -/

/-- Domain clause `⋁_{a : Fin p} x_{v, a}` belongs to `cspToCNF I`. -/
theorem cspToCNF_domain_mem {d n : Nat} {Γ : RelTemplate d} (I : CSPInstance Γ n) (v : Fin n) :
    ((List.finRange d).map fun a => ⟨cspVar v a, true⟩) ∈ cspToCNF I := by
  dsimp only [cspToCNF, homCNF]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))

/-- Binary mutex clause `[¬x_{v, a₁}, ¬x_{v, a₂}]` (`a₁ ≠ a₂`) belongs to `cspToCNF I`. -/
theorem cspToCNF_mutex_mem {d n : Nat} {Γ : RelTemplate d} (I : CSPInstance Γ n)
    (v : Fin n) {a₁ a₂ : Fin d} (hne : a₁ ≠ a₂) :
    [⟨cspVar v a₁, false⟩, ⟨cspVar v a₂, false⟩] ∈ cspToCNF I := by
  dsimp only [cspToCNF, homCNF]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr ⟨a₁, List.mem_finRange a₁,
    List.mem_map.mpr ⟨a₂, List.mem_filter.mpr ⟨List.mem_finRange a₂, decide_eq_true hne⟩, rfl⟩⟩⟩

/-- Forbidden-tuple clause `⋁_{i} ¬x_{con.scope i, τ i}` belongs to `cspToCNF I` whenever
`con ∈ I.constraints` and `con.rel.holds τ = false`. -/
theorem cspToCNF_forbidden_mem {d n : Nat} {Γ : RelTemplate d} (I : CSPInstance Γ n)
    {con : CSPConstraint Γ n} (hcon : con ∈ I.constraints)
    {τ : Fin con.rel.arity → Fin d} (hfail : con.rel.holds τ = false) :
    ((List.finRange con.rel.arity).map fun i => ⟨cspVar (con.scope i) (τ i), false⟩) ∈ cspToCNF I := by
  dsimp only [cspToCNF, homCNF, cspToRelHom]
  refine List.mem_append_right _ ?_
  have hmem_t : ((List.finRange con.rel.arity).map fun i => (con.scope i, τ i)) ∈
      I.constraints.flatMap CSPProofComplexityCore.constraintForbiddenTuples := by
    refine List.mem_flatMap.mpr ⟨con, hcon, ?_⟩
    dsimp only [CSPProofComplexityCore.constraintForbiddenTuples]
    exact List.mem_map.mpr ⟨τ, List.mem_filter.mpr ⟨mem_allFinTuples τ, by simp [hfail]⟩, rfl⟩
  refine List.mem_map.mpr ⟨_, hmem_t, ?_⟩
  simp [List.map_map]

/-- Variable domain sum `∑_{a : Fin p} X (cspVar v a)` over `ℚ`. -/
noncomputable def fpVarSum {n p : Nat} (v : Fin n) : MvPolynomial (Fin (n * p)) ℚ :=
  ((List.finRange p).map fun a => MvPolynomial.X (cspVar v a)).sum

-- Partial prefix sum `∑_{k < m} X (cspVar v ⟨k, _⟩)`.
private noncomputable def fpPrefixSum {n p : Nat} (v : Fin n) (m : Nat) :
    MvPolynomial (Fin (n * p)) ℚ :=
  ((List.range m).map fun k =>
    if hk : k < p then MvPolynomial.X (cspVar v ⟨k, hk⟩) else 0).sum

private theorem fpPrefixSum_termSize_le {n p : Nat} (v : Fin n) (m : Nat) :
    polyTermSize (fpPrefixSum (p := p) v m) ≤ 2 * m := by
  dsimp only [fpPrefixSum]
  refine le_trans (polyTermSize_list_sum_le _) ?_
  have hgo : ∀ ks : List Nat,
      ((ks.map fun k => if hk : k < p then (MvPolynomial.X (cspVar v ⟨k, hk⟩) :
        MvPolynomial (Fin (n * p)) ℚ) else 0).map polyTermSize).sum ≤ 2 * ks.length := by
    intro ks
    induction ks with
    | nil => simp
    | cons k rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hhd : polyTermSize (if hk : k < p then (MvPolynomial.X (cspVar v ⟨k, hk⟩) :
            MvPolynomial (Fin (n * p)) ℚ) else 0) ≤ 2 := by
          split_ifs
          · exact polyTermSize_X_le _
          · simp
        omega
  simpa [List.length_range] using hgo (List.range m)

private theorem fpPrefixSum_deg_le {n p : Nat} (v : Fin n) (m : Nat) :
    polyDeg (fpPrefixSum (p := p) v m) ≤ 1 := by
  dsimp only [fpPrefixSum]
  refine polyDeg_list_sum_le _ 1 fun q hq => ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
  split_ifs
  · exact polyDeg_X_le _
  · simp [polyDeg_zero]

private theorem fpPrefixSum_succ {n p : Nat} (v : Fin n) {m : Nat} (hm : m < p) :
    fpPrefixSum (p := p) v (m + 1) =
      fpPrefixSum (p := p) v m + MvPolynomial.X (cspVar v ⟨m, hm⟩) := by
  dsimp only [fpPrefixSum]
  rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  simp [hm]

private theorem fpPrefixSum_eq_fpVarSum {n p : Nat} (v : Fin n) :
    fpPrefixSum (p := p) v p = fpVarSum (p := p) v := by
  have hgen : ∀ m ≤ p, fpPrefixSum (p := p) v m =
      (((List.finRange p).take m).map fun a => MvPolynomial.X (cspVar v a)).sum := by
    intro m hm
    induction m with
    | zero => simp [fpPrefixSum]
    | succ k ih =>
        have hk : k < p := by omega
        let xs := List.finRange p
        have hk_xs : k < xs.length := by simp [xs, hk]
        have htake : xs.take (k + 1) = xs.take k ++ [xs[k]'hk_xs] :=
          List.take_succ_eq_append_getElem hk_xs
        rw [fpPrefixSum_succ v hk, ih (by omega)]
        change _ = ((xs.take (k + 1)).map fun a => MvPolynomial.X (cspVar v a)).sum
        rw [htake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        congr 2
        simp [xs]
  have ht := hgen p (le_refl p)
  rw [List.take_of_length_le (by simp)] at ht
  exact ht

private theorem polyTermSize_X_mul_X_le {N : Nat} (u w : Fin N) :
    polyTermSize ((MvPolynomial.X u : MvPolynomial (Fin N) ℚ) * MvPolynomial.X w) ≤ 4 := by
  have hm := polyTermSize_mul_le (MvPolynomial.X u : MvPolynomial (Fin N) ℚ) (MvPolynomial.X w)
  have hu := polyTermSize_X_le u
  have hw := polyTermSize_X_le w
  nlinarith

-- Part 1 helper for `fpMutex_ls2` (split to eliminate nested `letToHave` `whnf` timeout).
private noncomputable def fpMutexPart1 {p w n d : Nat} {I : CSPInstance (linTemplate p w) n}
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
    (hd : 2 ≤ d) (v : Fin n) {a₁ a₂ : Fin p} (_hne : a₁ ≠ a₂) :
    SemiAlgExt S (MvPolynomial.X (cspVar v a₁) * MvPolynomial.X (cspVar v a₂)) 3 12 := by
  let u₁ := cspVar v a₁
  let u₂ := cspVar v a₂
  let e1 := S.extPush .axiomOne rfl (by change polyDeg (1 : MvPolynomial (Fin (n * p)) ℚ) ≤ d; simp)
  have he1_eq : e1.state.line e1.idx = 1 := e1.line_eq
  have he1_deg : polyDeg (e1.state.line e1.idx) + 1 ≤ d := by
    rw [he1_eq]; simp [polyDeg_one]; omega
  let e2 := e1.state.extMulVar e1.idx_lt u₁ he1_deg
  have he2_eq : e2.state.line e2.idx = MvPolynomial.X u₁ := by
    rw [e2.line_eq, he1_eq, one_mul]
  have he2_deg : polyDeg (e2.state.line e2.idx) + 1 ≤ d := by
    rw [he2_eq]; exact le_trans (Nat.add_le_add_right (polyDeg_X_le u₁) 1) hd
  let e3 := e2.state.extMulVar e2.idx_lt u₂ he2_deg
  have he3_eq : e3.state.line e3.idx = MvPolynomial.X u₁ * MvPolynomial.X u₂ := by
    rw [e3.line_eq, he2_eq]
  have hx1_sz : polyTermSize (MvPolynomial.X u₁ : MvPolynomial (Fin (n * p)) ℚ) ≤ 2 :=
    polyTermSize_X_le u₁
  have hx12_sz : polyTermSize ((MvPolynomial.X u₁ : MvPolynomial (Fin (n * p)) ℚ) * MvPolynomial.X u₂) ≤ 4 :=
    polyTermSize_X_mul_X_le u₁ u₂
  have he1_sz : e1.state.totalSize ≤ S.totalSize + 2 := by
    have h1_line : polyTermSize (SemiAlgStep.eval (cnfToSemiAlgAxioms (cspToCNF I))
        (semiAlgLines (cnfToSemiAlgAxioms (cspToCNF I)) S.steps) .axiomOne) = 1 := polyTermSize_one
    have h := e1.size_le
    omega
  have he2_line : polyTermSize (e1.state.line e1.idx * MvPolynomial.X u₁) ≤ 2 := by
    rw [he1_eq, one_mul]; exact hx1_sz
  have he2_sz : e2.state.totalSize ≤ e1.state.totalSize + 3 := by
    have h := e2.size_le; omega
  have he3_line : polyTermSize (e2.state.line e2.idx * MvPolynomial.X u₂) ≤ 4 := by
    rw [he2_eq]; exact hx12_sz
  have he3_sz : e3.state.totalSize ≤ e2.state.totalSize + 5 := by
    have h := e3.size_le; omega
  exact
    { state := e3.state
      idx := e3.idx
      idx_lt := e3.idx_lt
      line_eq := he3_eq
      len_le := le_trans e1.len_le (le_trans e2.len_le e3.len_le)
      steps_le := by have h1 := e1.steps_le; have h2 := e2.steps_le; have h3 := e3.steps_le; omega
      size_le := by have h1 := e1.size_le; omega
      preserves := fun i hi =>
        (e3.preserves i (lt_of_lt_of_le hi (le_trans e1.len_le e2.len_le))).trans
          ((e2.preserves i (lt_of_lt_of_le hi e1.len_le)).trans (e1.preserves i hi)) }

-- Part 2 helper for `fpMutex_ls2`.
private noncomputable def fpMutexPart2 {p w n d : Nat} {I : CSPInstance (linTemplate p w) n}
    {S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d}
    (hd : 2 ≤ d) (v : Fin n) {a₁ a₂ : Fin p} (hne : a₁ ≠ a₂)
    (e3 : SemiAlgExt S (MvPolynomial.X (cspVar v a₁) * MvPolynomial.X (cspVar v a₂)) 3 12) :
    SemiAlgEqExt S (MvPolynomial.X (cspVar v a₁) * MvPolynomial.X (cspVar v a₂)) 8 48 := by
  let u₁ := cspVar v a₁
  let u₂ := cspVar v a₂
  have hc_mem : [⟨u₁, false⟩, ⟨u₂, false⟩] ∈ cspToCNF I := cspToCNF_mutex_mem I v hne
  let eAx := e3.state.extClauseAx (by omega) [⟨u₁, false⟩, ⟨u₂, false⟩] hc_mem
  have hax_eq : clauseToSemiAlgPoly [⟨u₁, false⟩, ⟨u₂, false⟩] =
      1 - MvPolynomial.X u₁ - MvPolynomial.X u₂ := by
    simp only [clauseToSemiAlgPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Bool.false_eq_true, ↓reduceIte]
    ring
  have heAx_deg : polyDeg (eAx.state.line eAx.idx) + 1 ≤ d := by
    rw [eAx.line_eq, hax_eq]
    have h1 := polyDeg_sub_le (1 - MvPolynomial.X u₁ : MvPolynomial (Fin (n * p)) ℚ) (MvPolynomial.X u₂)
    have h2 := polyDeg_one_sub_X_le (N := n * p) u₁
    have h3 := polyDeg_X_le (R := ℚ) (n := n * p) u₂
    omega
  let eMul := eAx.state.extMulVar eAx.idx_lt u₁ heAx_deg
  let eSq := eMul.state.extPush (.varSqSub u₁) rfl
    (le_trans (polyDeg_varSqSub_le u₁) hd)
  have heMul_lt : eMul.idx < eSq.state.steps.length := lt_of_lt_of_le eMul.idx_lt eSq.len_le
  let eNeg := eSq.state.extAdd heMul_lt eSq.idx_lt
  have heMul_line : eSq.state.line eMul.idx =
      (1 - MvPolynomial.X u₁ - MvPolynomial.X u₂) * MvPolynomial.X u₁ := by
    rw [eSq.preserves eMul.idx eMul.idx_lt, eMul.line_eq, eAx.line_eq, hax_eq]
  have hneg_eq : eNeg.state.line eNeg.idx = -(MvPolynomial.X u₁ * MvPolynomial.X u₂) := by
    rw [eNeg.line_eq, heMul_line, eSq.line_eq]
    dsimp only [SemiAlgStep.eval]
    ring
  have hpos_lt : e3.idx < eNeg.state.steps.length :=
    lt_of_lt_of_le e3.idx_lt (le_trans eAx.len_le (le_trans eMul.len_le (le_trans eSq.len_le eNeg.len_le)))
  have hpos_eq : eNeg.state.line e3.idx = MvPolynomial.X u₁ * MvPolynomial.X u₂ := by
    have ha := eAx.preserves e3.idx e3.idx_lt
    have hm := eMul.preserves e3.idx (lt_of_lt_of_le e3.idx_lt eAx.len_le)
    have hs := eSq.preserves e3.idx (lt_of_lt_of_le e3.idx_lt (le_trans eAx.len_le eMul.len_le))
    have hn := eNeg.preserves e3.idx
      (lt_of_lt_of_le e3.idx_lt (le_trans eAx.len_le (le_trans eMul.len_le eSq.len_le)))
    exact hn.trans (hs.trans (hm.trans (ha.trans e3.line_eq)))
  have hx12_sz : polyTermSize ((MvPolynomial.X u₁ : MvPolynomial (Fin (n * p)) ℚ) * MvPolynomial.X u₂) ≤ 4 :=
    polyTermSize_X_mul_X_le u₁ u₂
  have heAx_sz : eAx.state.totalSize ≤ e3.state.totalSize + 8 := by
    have h := eAx.size_le; simp at h; omega
  have heMul_sz : eMul.state.totalSize ≤ eAx.state.totalSize + 11 := by
    have hmul_sz : polyTermSize (eAx.state.line eAx.idx * MvPolynomial.X u₁) ≤ 10 := by
      rw [eAx.line_eq, hax_eq]
      have hm := polyTermSize_mul_le (1 - MvPolynomial.X u₁ - MvPolynomial.X u₂ :
        MvPolynomial (Fin (n * p)) ℚ) (MvPolynomial.X u₁)
      have hs1 := polyTermSize_sub_le (1 - MvPolynomial.X u₁ : MvPolynomial (Fin (n * p)) ℚ)
        (MvPolynomial.X u₂)
      have hs2 := polyTermSize_sub_le (1 : MvPolynomial (Fin (n * p)) ℚ) (MvPolynomial.X u₁)
      have hx1 := polyTermSize_X_le u₁
      have hx2 := polyTermSize_X_le u₂
      rw [polyTermSize_one] at hs2
      have hsub_le : polyTermSize (1 - MvPolynomial.X u₁ - MvPolynomial.X u₂ :
          MvPolynomial (Fin (n * p)) ℚ) ≤ 5 := by omega
      exact le_trans hm (le_trans (Nat.mul_le_mul hsub_le hx1) (by decide))
    have h := eMul.size_le
    omega
  have heSq_sz : eSq.state.totalSize ≤ eMul.state.totalSize + 7 := by
    have hp_sz : polyTermSize (SemiAlgStep.eval (cnfToSemiAlgAxioms (cspToCNF I))
        (semiAlgLines (cnfToSemiAlgAxioms (cspToCNF I)) eMul.state.steps) (.varSqSub u₁)) ≤ 6 := by
      change polyTermSize (MvPolynomial.X u₁ ^ 2 - MvPolynomial.X u₁ :
        MvPolynomial (Fin (n * p)) ℚ) ≤ 6
      have hsub := polyTermSize_sub_le (MvPolynomial.X u₁ ^ 2 : MvPolynomial (Fin (n * p)) ℚ)
        (MvPolynomial.X u₁)
      have hsq : polyTermSize (MvPolynomial.X u₁ ^ 2 : MvPolynomial (Fin (n * p)) ℚ) ≤ 4 := by
        rw [sq]; exact polyTermSize_X_mul_X_le u₁ u₁
      have hx1 := polyTermSize_X_le u₁
      omega
    have h := eSq.size_le
    omega
  have heNeg_sz : eNeg.state.totalSize ≤ eSq.state.totalSize + 5 := by
    have hneg_line : polyTermSize (eSq.state.line eMul.idx + eSq.state.line eSq.idx) ≤ 4 := by
      have heq_line : eSq.state.line eMul.idx + eSq.state.line eSq.idx =
          -(MvPolynomial.X u₁ * MvPolynomial.X u₂) := by
        rw [heMul_line, eSq.line_eq]; dsimp only [SemiAlgStep.eval]; ring
      rw [heq_line, polyTermSize_neg]
      exact hx12_sz
    have h := eNeg.size_le
    omega
  exact
    { state := eNeg.state
      idxPos := e3.idx
      idxNeg := eNeg.idx
      pos_lt := hpos_lt
      neg_lt := eNeg.idx_lt
      pos_eq := hpos_eq
      neg_eq := hneg_eq
      len_le := le_trans e3.len_le (le_trans eAx.len_le
        (le_trans eMul.len_le (le_trans eSq.len_le eNeg.len_le)))
      steps_le := by
        have h3 := e3.steps_le
        have h4 := eAx.steps_le; have h5 := eMul.steps_le
        have h6 := eSq.steps_le; have h7 := eNeg.steps_le
        omega
      size_le := by have h3 := e3.size_le; omega
      preserves := fun i hi => by
        have h3 := e3.preserves i hi
        have h4 := eAx.preserves i (lt_of_lt_of_le hi e3.len_le)
        have h5 := eMul.preserves i (lt_of_lt_of_le hi (le_trans e3.len_le eAx.len_le))
        have h6 := eSq.preserves i (lt_of_lt_of_le hi
          (le_trans e3.len_le (le_trans eAx.len_le eMul.len_le)))
        have h7 := eNeg.preserves i (lt_of_lt_of_le hi
          (le_trans e3.len_le (le_trans eAx.len_le (le_trans eMul.len_le eSq.len_le))))
        exact h7.trans (h6.trans (h5.trans (h4.trans h3))) }

/-- **Pairwise `LS_2` Mutex (`fpMutex_ls2`):**
For any `v : Fin n` and distinct domain values `a₁ ≠ a₂ : Fin p`, derives
`X (cspVar v a₁) * X (cspVar v a₂) = 0` from `cspToCNF I` in `8` steps, `48` size, degree `≤ 2`. -/
noncomputable def fpMutex_ls2 {p w n d : Nat} {I : CSPInstance (linTemplate p w) n}
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
    (hd : 2 ≤ d) (v : Fin n) {a₁ a₂ : Fin p} (hne : a₁ ≠ a₂) :
    SemiAlgEqExt S (MvPolynomial.X (cspVar v a₁) * MvPolynomial.X (cspVar v a₂)) 8 48 :=
  fpMutexPart2 hd v hne (fpMutexPart1 S hd v hne)

private noncomputable def buildFpMutexNegList {p w n d : Nat} {I : CSPInstance (linTemplate p w) n}
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
    (hd : 2 ≤ d) (v : Fin n) (b : Fin p) (ks : List Nat)
    (hks : ∀ k ∈ ks, k < p ∧ k ≠ b.val) :
    { out : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d × List Nat //
      S.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤ S.steps.length + 8 * ks.length ∧
      out.1.totalSize ≤ S.totalSize + 48 * ks.length ∧
      (∀ i < S.steps.length, out.1.line i = S.line i) ∧
      out.2.length = ks.length ∧
      (∀ idx ∈ out.2, idx < out.1.steps.length) ∧
      (out.2.map out.1.line = ks.map fun k =>
        if hk : k < p then -(MvPolynomial.X (cspVar v ⟨k, hk⟩) * MvPolynomial.X (cspVar v b)) else 0) } := by
  induction ks generalizing S with
  | nil =>
      refine ⟨(S, []), le_refl _, by simp, by simp, fun _ _ => rfl, rfl, (fun _ h => nomatch h), rfl⟩
  | cons k rest ih =>
      have hk := hks k List.mem_cons_self
      have hne : (⟨k, hk.1⟩ : Fin p) ≠ b := fun h => hk.2 (congrArg Fin.val h)
      let e1 := fpMutex_ls2 S hd v hne
      let r2 := ih e1.state (fun k' hk' => hks k' (List.mem_cons_of_mem k hk'))
      obtain ⟨hlen2, hst2, hsz2, hpres2, hlen2_eq, hid2_lt, hmap2⟩ := r2.property
      refine ⟨(r2.1.1, e1.idxNeg :: r2.1.2), le_trans e1.len_le hlen2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; have h1 := e1.steps_le; rw [List.length_cons, Nat.mul_succ]; omega
      · dsimp only; have h1 := e1.size_le; rw [List.length_cons, Nat.mul_succ]; omega
      · intro i hi; exact (hpres2 i (lt_of_lt_of_le hi e1.len_le)).trans (e1.preserves i hi)
      · simp [hlen2_eq]
      · intro idx hidx
        rcases List.mem_cons.mp hidx with rfl | hm
        · exact lt_of_lt_of_le e1.neg_lt hlen2
        · exact hid2_lt idx hm
      · simp only [List.map_cons, hpres2 e1.idxNeg e1.neg_lt, e1.neg_eq, hmap2, hk.1, ↓reduceDIte]

private theorem fpPrefix_mul_one_sub_eq {n p : Nat} (v : Fin n) {m : Nat} (hm1 : m + 1 ≤ p) :
    (1 - fpPrefixSum (p := p) v m) * (1 - MvPolynomial.X (cspVar v ⟨m, hm1⟩)) +
      ((List.range m).map fun k =>
        if hk : k < p then -(MvPolynomial.X (cspVar v ⟨k, hk⟩) *
          MvPolynomial.X (cspVar v ⟨m, hm1⟩)) else 0).sum =
      1 - fpPrefixSum (p := p) v (m + 1) := by
  have hm_lt : m < p := hm1
  rw [fpPrefixSum_succ v hm_lt]
  have hsum : fpPrefixSum (p := p) v m * MvPolynomial.X (cspVar v ⟨m, hm1⟩) +
      ((List.range m).map fun k =>
        if hk : k < p then -(MvPolynomial.X (cspVar v ⟨k, hk⟩) *
          MvPolynomial.X (cspVar v ⟨m, hm1⟩)) else 0).sum = 0 := by
    dsimp only [fpPrefixSum]
    clear hm_lt
    induction (List.range m) with
    | nil => simp
    | cons k ks ih =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        have heq_t : (if hk : k < p then MvPolynomial.X (cspVar v ⟨k, hk⟩) else (0 :
              MvPolynomial (Fin (n * p)) ℚ)) * MvPolynomial.X (cspVar v ⟨m, hm1⟩) +
            (if hk : k < p then -(MvPolynomial.X (cspVar v ⟨k, hk⟩) *
              MvPolynomial.X (cspVar v ⟨m, hm1⟩)) else 0) = 0 := by
          split_ifs <;> ring
        calc
          _ = ((if hk : k < p then MvPolynomial.X (cspVar v ⟨k, hk⟩) else (0 :
                MvPolynomial (Fin (n * p)) ℚ)) * MvPolynomial.X (cspVar v ⟨m, hm1⟩) +
              (if hk : k < p then -(MvPolynomial.X (cspVar v ⟨k, hk⟩) *
                MvPolynomial.X (cspVar v ⟨m, hm1⟩)) else 0)) +
              (((ks.map fun k => if hk : k < p then MvPolynomial.X (cspVar v ⟨k, hk⟩) else 0).sum *
                MvPolynomial.X (cspVar v ⟨m, hm1⟩)) +
                ((ks.map fun k => if hk : k < p then -(MvPolynomial.X (cspVar v ⟨k, hk⟩) *
                  MvPolynomial.X (cspVar v ⟨m, hm1⟩)) else 0).sum)) := by ring
          _ = 0 := by rw [heq_t, ih, add_zero]
  calc
    (1 - fpPrefixSum (p := p) v m) * (1 - MvPolynomial.X (cspVar v ⟨m, hm1⟩)) +
        ((List.range m).map fun k =>
          if hk : k < p then -(MvPolynomial.X (cspVar v ⟨k, hk⟩) *
            MvPolynomial.X (cspVar v ⟨m, hm1⟩)) else 0).sum
        = 1 - fpPrefixSum (p := p) v m - MvPolynomial.X (cspVar v ⟨m, hm1⟩) +
            (fpPrefixSum (p := p) v m * MvPolynomial.X (cspVar v ⟨m, hm1⟩) +
              ((List.range m).map fun k =>
                if hk : k < p then -(MvPolynomial.X (cspVar v ⟨k, hk⟩) *
                  MvPolynomial.X (cspVar v ⟨m, hm1⟩)) else 0).sum) := by ring
    _ = 1 - (fpPrefixSum (p := p) v m + MvPolynomial.X (cspVar v ⟨m, hm1⟩)) := by
        rw [hsum]; ring

private theorem partialZ_step_size_arith (m Sbase S0 S1 S2 S3 : Nat)
    (h1 : S1 ≤ S0 + (6 * m + 4)) (h2 : S2 ≤ S1 + 48 * m)
    (h3 : S3 ≤ S2 + (m + 3) * ((m + 1) * (6 * m + 3) + 2))
    (hprev : S0 ≤ Sbase + (80 * m ^ 4 + 4)) :
    S3 ≤ Sbase + (80 * (m + 1) ^ 4 + 4) := by
  have hm1 : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by ring
  have hm2 : (m + 3) * ((m + 1) * (6 * m + 3) + 2) = 6 * m ^ 3 + 27 * m ^ 2 + 32 * m + 15 := by ring
  rw [hm2] at h3
  rw [hm1]
  omega

-- Step 2 helper for `cspToCNF_derives_partial_Z_neg` (split to eliminate nested `letToHave`).
private noncomputable def cspToCNF_partialZ_step_fin
    {p w n d : Nat} {I : CSPInstance (linTemplate p w) n}
    {S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d}
    (v : Fin n) (m : Nat) (hm1_p : m + 1 < p)
    (ePrev : SemiAlgExt S (1 - fpPrefixSum (p := p) v (m + 1)) (12 * (m + 1) ^ 2)
      (80 * (m + 1) ^ 4 + 4))
    (eMul : SemiAlgExt ePrev.state
      (ePrev.state.line ePrev.idx * (1 - MvPolynomial.X (cspVar v ⟨m + 1, hm1_p⟩)))
      1 (polyTermSize (ePrev.state.line ePrev.idx * (1 - MvPolynomial.X (cspVar v ⟨m + 1, hm1_p⟩))) + 1))
    (hmul_sz : polyTermSize ((1 - fpPrefixSum (p := p) v (m + 1)) *
      (1 - MvPolynomial.X (cspVar v ⟨m + 1, hm1_p⟩))) ≤ 6 * (m + 1) + 3)
    (heMul_sz : eMul.state.totalSize ≤ ePrev.state.totalSize + (6 * (m + 1) + 4))
    (ks : List Nat) (hks_eq : ks = List.range (m + 1)) (hks_len : ks.length = m + 1)
    (rMut : { out : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d × List Nat //
      eMul.state.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤ eMul.state.steps.length + 8 * ks.length ∧
      out.1.totalSize ≤ eMul.state.totalSize + 48 * ks.length ∧
      (∀ i < eMul.state.steps.length, out.1.line i = eMul.state.line i) ∧
      out.2.length = ks.length ∧
      (∀ idx ∈ out.2, idx < out.1.steps.length) ∧
      (out.2.map out.1.line = ks.map fun k =>
        if hk : k < p then -(MvPolynomial.X (cspVar v ⟨k, hk⟩) *
          MvPolynomial.X (cspVar v ⟨m + 1, hm1_p⟩)) else 0) }) :
    SemiAlgExt S (1 - fpPrefixSum (p := p) v (m + 2))
      (12 * (m + 2) ^ 2) (80 * (m + 2) ^ 4 + 4) := by
  obtain ⟨hlenM, hstM, hszM, hpresM, hlenM_eq, hidM_lt, hmapM⟩ := rMut.property
  let S_M := rMut.1.1
  let mutIdxs := rMut.1.2
  have heMul_lt : eMul.idx < S_M.steps.length := lt_of_lt_of_le eMul.idx_lt hlenM
  let allIdxs := eMul.idx :: mutIdxs
  have hall_lt : ∀ idx ∈ allIdxs, idx < S_M.steps.length := fun idx hidx => by
    rcases List.mem_cons.mp hidx with rfl | hm
    · exact heMul_lt
    · exact hidM_lt idx hm
  let B := 6 * (m + 1) + 3
  have hB_bound : ∀ idx ∈ allIdxs, polyTermSize (S_M.line idx) ≤ B := fun idx hidx => by
    rcases List.mem_cons.mp hidx with rfl | hm
    · rw [hpresM eMul.idx eMul.idx_lt, eMul.line_eq, ePrev.line_eq]; exact hmul_sz
    · have hmem : S_M.line idx ∈ mutIdxs.map S_M.line := List.mem_map.mpr ⟨idx, hm, rfl⟩
      rw [hmapM] at hmem
      obtain ⟨k, _, hk_eq⟩ := List.mem_map.mp hmem
      rw [← hk_eq]
      split_ifs
      · rw [polyTermSize_neg]; exact le_trans (polyTermSize_X_mul_X_le _ _) (by omega)
      · simp
  let eAdd := S_M.extAddList allIdxs hall_lt B hB_bound
  have heAdd_eq : eAdd.state.line eAdd.idx = 1 - fpPrefixSum (p := p) v (m + 2) := by
    rw [eAdd.line_eq]
    dsimp only [allIdxs]
    rw [List.map_cons, List.sum_cons, hpresM eMul.idx eMul.idx_lt, eMul.line_eq, ePrev.line_eq,
      hmapM, hks_eq]
    simpa only [show m + 1 + 1 = m + 2 by rfl] using fpPrefix_mul_one_sub_eq v hm1_p
  have hall_len : allIdxs.length = m + 2 := by
    dsimp only [allIdxs]; rw [List.length_cons, hlenM_eq, hks_len]
  have hM_sz : S_M.totalSize ≤ eMul.state.totalSize + 48 * (m + 1) := by
    refine le_trans hszM ?_; rw [hks_len]
  have hAdd_sz : eAdd.state.totalSize ≤
      S_M.totalSize + ((m + 1) + 3) * (((m + 1) + 1) * B + 2) := by
    refine le_trans eAdd.size_le ?_; rw [hall_len]
  have hst_tot : eAdd.state.steps.length ≤ S.steps.length + 12 * (m + 2) ^ 2 := by
    have h1 := ePrev.steps_le
    have h2 := eMul.steps_le
    have h3 : S_M.steps.length ≤ eMul.state.steps.length + 8 * (m + 1) := by
      refine le_trans hstM ?_; rw [hks_len]
    have h4 : eAdd.state.steps.length ≤ S_M.steps.length + (m + 4) := by
      refine le_trans eAdd.steps_le ?_; rw [hall_len]
    have hsq : 12 * (m + 2) ^ 2 = 12 * (m + 1) ^ 2 + 24 * m + 36 := by ring
    omega
  have hsz_tot : eAdd.state.totalSize ≤ S.totalSize + (80 * (m + 2) ^ 4 + 4) :=
    partialZ_step_size_arith (m + 1) S.totalSize ePrev.state.totalSize eMul.state.totalSize
      S_M.totalSize eAdd.state.totalSize heMul_sz hM_sz hAdd_sz ePrev.size_le
  exact
    { state := eAdd.state
      idx := eAdd.idx
      idx_lt := eAdd.idx_lt
      line_eq := heAdd_eq
      len_le := le_trans ePrev.len_le (le_trans eMul.len_le (le_trans hlenM eAdd.len_le))
      steps_le := hst_tot
      size_le := hsz_tot
      preserves := fun i hi => by
        have h1 := ePrev.preserves i hi
        have h2 := eMul.preserves i (lt_of_lt_of_le hi ePrev.len_le)
        have h3 := hpresM i (lt_of_lt_of_le hi (le_trans ePrev.len_le eMul.len_le))
        have h4 := eAdd.preserves i (lt_of_lt_of_le hi
          (le_trans ePrev.len_le (le_trans eMul.len_le hlenM)))
        exact h4.trans (h3.trans (h2.trans h1)) }

-- Step 1 helper for `cspToCNF_derives_partial_Z_neg`.
private noncomputable def cspToCNF_partialZ_step_mul
    {p w n d : Nat} {I : CSPInstance (linTemplate p w) n}
    {S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d}
    (hd : 2 ≤ d) (v : Fin n) (m : Nat) (hm1_p : m + 1 < p)
    (ePrev : SemiAlgExt S (1 - fpPrefixSum (p := p) v (m + 1)) (12 * (m + 1) ^ 2)
      (80 * (m + 1) ^ 4 + 4)) :
    SemiAlgExt S (1 - fpPrefixSum (p := p) v (m + 2))
      (12 * (m + 2) ^ 2) (80 * (m + 2) ^ 4 + 4) := by
  let u := cspVar v ⟨m + 1, hm1_p⟩
  have hdeg_mul : polyDeg (ePrev.state.line ePrev.idx) + 1 ≤ d := by
    rw [ePrev.line_eq]
    have h1 := polyDeg_sub_le (1 : MvPolynomial (Fin (n * p)) ℚ) (fpPrefixSum (p := p) v (m + 1))
    have h2 := fpPrefixSum_deg_le (n := n) (p := p) v (m + 1)
    simp only [polyDeg_one] at h1
    omega
  let eMul := ePrev.state.extMulOneSub ePrev.idx_lt u hdeg_mul
  have hmul_sz : polyTermSize ((1 - fpPrefixSum (p := p) v (m + 1)) * (1 - MvPolynomial.X u)) ≤
      6 * (m + 1) + 3 := by
    have hm := polyTermSize_mul_le (1 - fpPrefixSum (p := p) v (m + 1)) (1 - MvPolynomial.X u)
    have h1 := polyTermSize_sub_le (1 : MvPolynomial (Fin (n * p)) ℚ) (fpPrefixSum (p := p) v (m + 1))
    have hp1 := fpPrefixSum_termSize_le (n := n) (p := p) v (m + 1)
    have h2 := polyTermSize_sub_le (1 : MvPolynomial (Fin (n * p)) ℚ) (MvPolynomial.X u)
    have hx := polyTermSize_X_le u
    rw [polyTermSize_one] at h1 h2
    nlinarith
  have heMul_sz : eMul.state.totalSize ≤ ePrev.state.totalSize + (6 * (m + 1) + 4) := by
    have hev_sz : polyTermSize (ePrev.state.line ePrev.idx * (1 - MvPolynomial.X u)) ≤
        6 * (m + 1) + 3 := by
      rw [ePrev.line_eq]; exact hmul_sz
    have h := eMul.size_le
    omega
  let ks := List.range (m + 1)
  have hks : ∀ k ∈ ks, k < p ∧ k ≠ (⟨m + 1, hm1_p⟩ : Fin p).val := fun k hk => by
    have hlt := List.mem_range.mp hk
    exact ⟨by omega, by dsimp; omega⟩
  exact cspToCNF_partialZ_step_fin v m hm1_p ePrev eMul hmul_sz heMul_sz ks rfl List.length_range
    (buildFpMutexNegList eMul.state hd v ⟨m + 1, hm1_p⟩ ks hks)

-- Inductive LS₂ derivation of `1 - ∑_{k < m} X (cspVar v ⟨k, _⟩) ≥ 0` in `≤ 12 * m^2` steps.
private noncomputable def cspToCNF_derives_partial_Z_neg
    {p w n d : Nat} {I : CSPInstance (linTemplate p w) n}
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
    (hd : 2 ≤ d) (v : Fin n) :
    ∀ m : Nat, 1 ≤ m → m ≤ p →
      SemiAlgExt S (1 - fpPrefixSum (p := p) v m) (12 * m ^ 2) (80 * m ^ 4 + 4)
  | 0, hm1, _ => absurd hm1 (by omega)
  | 1, _, hm_p => by
      have hp0 : 0 < p := hm_p
      let u0 := cspVar v ⟨0, hp0⟩
      let e1 := S.extPush (.varOneSub u0) rfl
        (le_trans (polyDeg_one_sub_X_le u0) (by omega : 1 ≤ d))
      have he1_eq : SemiAlgStep.eval (cnfToSemiAlgAxioms (cspToCNF I))
          (semiAlgLines (cnfToSemiAlgAxioms (cspToCNF I)) S.steps) (.varOneSub u0) =
          1 - fpPrefixSum (p := p) v 1 := by
        dsimp only [SemiAlgStep.eval, fpPrefixSum]
        simp [hp0, u0]
      have hp_sz : polyTermSize (SemiAlgStep.eval (cnfToSemiAlgAxioms (cspToCNF I))
          (semiAlgLines (cnfToSemiAlgAxioms (cspToCNF I)) S.steps) (.varOneSub u0)) ≤ 3 := by
        change polyTermSize (1 - MvPolynomial.X u0 : MvPolynomial (Fin (n * p)) ℚ) ≤ 3
        have hsub := polyTermSize_sub_le (1 : MvPolynomial (Fin (n * p)) ℚ) (MvPolynomial.X u0)
        have hx := polyTermSize_X_le u0
        rw [polyTermSize_one] at hsub
        omega
      exact e1.cast he1_eq (by have := e1.steps_le; omega) (by omega)
  | m + 2, _, hm_p =>
      cspToCNF_partialZ_step_mul hd v m hm_p
        (cspToCNF_derives_partial_Z_neg S hd v (m + 1) (by omega) (by omega))

/-- **Inductive `LS_2` Domain-Partition Derivation (`cspToCNF_derives_Z_ls2`):**
For `p ≥ 1` and `2 ≤ d`, derives `fpVarSum v - 1 = 0` (`Z_v`) from `cspToCNF I` in `≤ 12 * p^2 + 1`
steps and `≤ 80 * p^4 + 4 * p + 8` size at degree `≤ 2`. -/
noncomputable def cspToCNF_derives_Z_ls2 {p w n d : Nat} {I : CSPInstance (linTemplate p w) n}
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
    (hp : 1 ≤ p) (hd : 2 ≤ d) (v : Fin n) :
    SemiAlgEqExt S (fpVarSum (p := p) v - 1) (12 * p ^ 2 + 1) (80 * p ^ 4 + 4 * p + 8) := by
  let eNeg := cspToCNF_derives_partial_Z_neg S hd v p hp (le_refl p)
  have heNeg_eq : eNeg.state.line eNeg.idx = -(fpVarSum (p := p) v - 1) := by
    rw [eNeg.line_eq, fpPrefixSum_eq_fpVarSum v]; ring
  let domClause : Clause (n * p) := (List.finRange p).map fun a => ⟨cspVar v a, true⟩
  let ePos := eNeg.state.extClauseAx (by omega) domClause (cspToCNF_domain_mem I v)
  have hpos_eq : ePos.state.line ePos.idx = fpVarSum (p := p) v - 1 := by
    rw [ePos.line_eq]
    simp only [domClause, clauseToSemiAlgPoly, fpVarSum, List.map_map, Function.comp_def, ↓reduceIte]
  have hneg_lt : eNeg.idx < ePos.state.steps.length := lt_of_lt_of_le eNeg.idx_lt ePos.len_le
  have hneg_eq' : ePos.state.line eNeg.idx = -(fpVarSum (p := p) v - 1) :=
    (ePos.preserves eNeg.idx eNeg.idx_lt).trans heNeg_eq
  have hePos_sz : ePos.state.totalSize ≤ eNeg.state.totalSize + (3 * p + 2) := by
    have hlen : 3 * domClause.length + 2 = 3 * p + 2 := by simp [domClause]
    have h := ePos.size_le
    omega
  exact
    { state := ePos.state
      idxPos := ePos.idx
      idxNeg := eNeg.idx
      pos_lt := ePos.idx_lt
      neg_lt := hneg_lt
      pos_eq := hpos_eq
      neg_eq := hneg_eq'
      len_le := le_trans eNeg.len_le ePos.len_le
      steps_le := by have := eNeg.steps_le; have := ePos.steps_le; omega
      size_le := by have := eNeg.size_le; omega
      preserves := fun i hi => (ePos.preserves i (lt_of_lt_of_le hi eNeg.len_le)).trans (eNeg.preserves i hi) }

/-! ## Section 2: Full `M_z` (`Lemmas 5–7`), Tightened `M'_τ` (`Lemmas 5'–7'`), & `Atserias15 Thm 2` -/

/-- Tightened constraint-tuple monomial indicator list `M'_τ` (`length = r`, degree `≤ r`). -/
def tightScopeList {r n p : Nat} (scope : Fin r → Fin n) (τ : Fin r → Fin p) :
    List (Fin (n * p) × Bool) :=
  (List.finRange r).map fun i => (cspVar (scope i) (τ i), true)

/-- Tightened constraint-tuple monomial indicator polynomial `M'_τ` (degree `≤ r ≤ w`). -/
noncomputable def tightScopePoly {r n p : Nat} (scope : Fin r → Fin n) (τ : Fin r → Fin p) :
    MvPolynomial (Fin (n * p)) ℚ :=
  signedProd (tightScopeList scope τ)

/-- Tightened monomial indicator `M'_τ` for a concrete CSP constraint `con`. -/
noncomputable def tightPoly {d n : Nat} {Γ : RelTemplate d} (con : CSPConstraint Γ n)
    (τ : Fin con.rel.arity → Fin d) : MvPolynomial (Fin (n * d)) ℚ :=
  tightScopePoly con.scope τ

/-- Full paper coordinate indicator list `(x_{v, a}) * ∏_{ℓ ≠ a} (1 - x_{v, ℓ})`. -/
def mzCoordList {n p : Nat} (v : Fin n) (a : Fin p) : List (Fin (n * p) × Bool) :=
  (cspVar v a, true) :: ((List.finRange p).filter fun ℓ => decide (ℓ ≠ a)).map
    fun ℓ => (cspVar v ℓ, false)

/-- Full paper constraint-tuple indicator list `M_z` (degree `≤ r * p`). -/
def mzScopeList {r n p : Nat} (scope : Fin r → Fin n) (τ : Fin r → Fin p) :
    List (Fin (n * p) × Bool) :=
  (List.finRange r).flatMap fun i => mzCoordList (scope i) (τ i)

/-- Full paper constraint-tuple indicator polynomial `M_z` (`Atserias15 §3.2`, eqs. (4)–(6)). -/
noncomputable def mzPoly {d n : Nat} {Γ : RelTemplate d} (con : CSPConstraint Γ n)
    (τ : Fin con.rel.arity → Fin d) : MvPolynomial (Fin (n * d)) ℚ :=
  signedProd (mzScopeList con.scope τ)

/-- Linear value polynomial `∑_{ℓ : Fin p} ℓ.val • X (cspVar v ℓ)` for CSP variable `v`. -/
noncomputable def fpXVal {n p : Nat} (v : Fin n) : MvPolynomial (Fin (n * p)) ℚ :=
  ((List.finRange p).map fun ℓ => (ℓ.val : ℚ) • MvPolynomial.X (cspVar v ℓ)).sum

/-- Linear constraint sum `∑_{i : Fin con.rel.arity} fpXVal (con.scope i)`. -/
noncomputable def fpConSum {d n : Nat} {Γ : RelTemplate d} (con : CSPConstraint Γ n) :
    MvPolynomial (Fin (n * d)) ℚ :=
  ((List.finRange con.rel.arity).map fun i => fpXVal (con.scope i)).sum

private theorem tightScopePoly_cons {r n p : Nat} (scope : Fin (r + 1) → Fin n)
    (a : Fin p) (τ : Fin r → Fin p) :
    tightScopePoly scope (finTupleCons a τ) =
      MvPolynomial.X (cspVar (scope 0) a) * tightScopePoly (fun i => scope i.succ) τ := by
  dsimp only [tightScopePoly, tightScopeList, signedProd]
  have ha0 : finTupleCons a τ 0 = a := by simp [finTupleCons]
  have hsuc : ∀ i : Fin r, finTupleCons a τ i.succ = τ i := fun i => by
    dsimp only [finTupleCons]
    simp [Fin.val_succ]
  rw [List.finRange_succ, List.map_cons, List.map_cons, List.prod_cons, ha0]
  simp only [signedFactor, ↓reduceIte, List.map_map, Function.comp_def, hsuc]

/-- Total degree of `tightScopePoly scope τ` is at most `r`. -/
theorem tightScopePoly_deg_le {r n p : Nat} (scope : Fin r → Fin n) (τ : Fin r → Fin p) :
    polyDeg (tightScopePoly scope τ) ≤ r := by
  simpa [tightScopePoly, tightScopeList] using polyDeg_signedProd_le (tightScopeList scope τ)

/-- Total degree of `∑_τ tightScopePoly scope τ` is at most `r`. -/
theorem tightSum_deg_le {r n p : Nat} (scope : Fin r → Fin n) :
    polyDeg (((allFinTuples r p).map (tightScopePoly scope)).sum) ≤ r :=
  polyDeg_list_sum_le _ r fun q hq => by
    obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hq
    exact tightScopePoly_deg_le scope τ

/-- Degree-weighted term size of `∑_τ tightScopePoly scope τ` is at most `p ^ r * 3 ^ r`. -/
theorem tightSum_termSize_le {r n p : Nat} (scope : Fin r → Fin n) :
    polyTermSize (((allFinTuples r p).map (tightScopePoly scope)).sum) ≤ p ^ r * 3 ^ r := by
  refine le_trans (polyTermSize_list_sum_le _) ?_
  have hgen : ∀ ts : List (Fin r → Fin p),
      ((ts.map (tightScopePoly scope)).map polyTermSize).sum ≤ ts.length * 3 ^ r := by
    intro ts
    induction ts with
    | nil => simp
    | cons τ rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have h1 : polyTermSize (tightScopePoly scope τ) ≤ 3 ^ r := by
          simpa [tightScopePoly, tightScopeList] using polyTermSize_signedProd_le (tightScopeList scope τ)
        omega
  simpa [allFinTuples_length] using hgen (allFinTuples r p)

private theorem tightSum_succ_eq {r n p : Nat} (scope : Fin (r + 1) → Fin n) :
    let scope' := fun i : Fin r => scope i.succ
    let S_tail := ((allFinTuples r p).map (tightScopePoly scope')).sum
    (((allFinTuples (r + 1) p).map (tightScopePoly scope)).sum - 1) =
      (((List.finRange p).map fun a => MvPolynomial.X (cspVar (scope 0) a) * (S_tail - 1)).sum +
        (fpVarSum (p := p) (scope 0) - 1)) := by
  intro scope' S_tail
  have hflat : ((allFinTuples (r + 1) p).map (tightScopePoly scope)).sum =
      ((List.finRange p).map fun a =>
        MvPolynomial.X (cspVar (scope 0) a) * S_tail).sum := by
    dsimp only [allFinTuples]
    induction (List.finRange p) with
    | nil => simp
    | cons a as ih =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
        congr 1
        have hinner : ∀ ts : List (Fin r → Fin p),
            ((ts.map (finTupleCons a)).map (tightScopePoly scope)).sum =
              MvPolynomial.X (cspVar (scope 0) a) * (ts.map (tightScopePoly scope')).sum := by
          intro ts
          induction ts with
          | nil => simp
          | cons τ rest iht =>
              simp only [List.map_cons, List.sum_cons, mul_add, iht, tightScopePoly_cons]
              rfl
        exact hinner (allFinTuples r p)
  rw [hflat]
  clear hflat
  dsimp only [fpVarSum]
  suffices h : ((List.finRange p).map fun a =>
      (MvPolynomial.X (cspVar (scope 0) a) : MvPolynomial (Fin (n * p)) ℚ) * S_tail).sum =
      ((List.finRange p).map fun a => MvPolynomial.X (cspVar (scope 0) a) * (S_tail - 1)).sum +
      ((List.finRange p).map fun a => MvPolynomial.X (cspVar (scope 0) a)).sum by
    rw [h]; ring
  induction (List.finRange p) with
  | nil => simp
  | cons a as iha =>
      simp only [List.map_cons, List.sum_cons, iha]
      ring

private noncomputable def buildMulVarEqList {n p d : Nat}
    {axioms : List (MvPolynomial (Fin (n * p)) ℚ)} (S : SemiAlgState axioms d)
    (v : Fin n) (Q : MvPolynomial (Fin (n * p)) ℚ) {idxPos idxNeg : Nat}
    (hPos : idxPos < S.steps.length) (hNeg : idxNeg < S.steps.length)
    (hP : S.line idxPos = Q) (hN : S.line idxNeg = -Q)
    (hdeg : polyDeg Q + 1 ≤ d) (as : List (Fin p)) :
    { out : SemiAlgState axioms d × List Nat × List Nat //
      S.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤ S.steps.length + 2 * as.length ∧
      out.1.totalSize ≤ S.totalSize + 2 * as.length * (2 * polyTermSize Q + 1) ∧
      (∀ i < S.steps.length, out.1.line i = S.line i) ∧
      out.2.1.length = as.length ∧
      out.2.2.length = as.length ∧
      (∀ idx ∈ out.2.1, idx < out.1.steps.length) ∧
      (∀ idx ∈ out.2.2, idx < out.1.steps.length) ∧
      (out.2.1.map out.1.line = as.map fun a => MvPolynomial.X (cspVar v a) * Q) ∧
      (out.2.2.map out.1.line = as.map fun a => -(MvPolynomial.X (cspVar v a) * Q)) } := by
  induction as generalizing S with
  | nil =>
      refine ⟨(S, [], []), le_refl _, by simp, by simp, fun _ _ => rfl, rfl, rfl,
        (fun _ h => nomatch h), (fun _ h => nomatch h), rfl, rfl⟩
  | cons a rest ih =>
      let e1 := S.extMulVar hPos (cspVar v a) (by rw [hP]; exact hdeg)
      have hNeg' : idxNeg < e1.state.steps.length := lt_of_lt_of_le hNeg e1.len_le
      let e2 := e1.state.extMulVar hNeg' (cspVar v a) (by
        rw [e1.preserves idxNeg hNeg, hN, polyDeg_neg]; exact hdeg)
      have hPos2 : idxPos < e2.state.steps.length :=
        lt_of_lt_of_le hPos (le_trans e1.len_le e2.len_le)
      have hNeg2 : idxNeg < e2.state.steps.length := lt_of_lt_of_le hNeg' e2.len_le
      have hP2 : e2.state.line idxPos = Q :=
        (e2.preserves idxPos (lt_of_lt_of_le hPos e1.len_le)).trans ((e1.preserves idxPos hPos).trans hP)
      have hN2 : e2.state.line idxNeg = -Q :=
        (e2.preserves idxNeg hNeg').trans ((e1.preserves idxNeg hNeg).trans hN)
      let rRest := ih e2.state hPos2 hNeg2 hP2 hN2
      obtain ⟨hlenR, hstR, hszR, hpresR, hlRa, hlRb, hidRa, hidRb, hmRa, hmRb⟩ := rRest.property
      have he1_eq : e1.state.line e1.idx = MvPolynomial.X (cspVar v a) * Q := by
        rw [e1.line_eq, hP, mul_comm Q _]
      have he2_eq : e2.state.line e2.idx = -(MvPolynomial.X (cspVar v a) * Q) := by
        rw [e2.line_eq, e1.preserves idxNeg hNeg, hN, neg_mul, mul_comm Q _]
      have hQ_sz : polyTermSize (Q * MvPolynomial.X (cspVar v a)) ≤ 2 * polyTermSize Q := by
        have hm := polyTermSize_mul_le Q (MvPolynomial.X (cspVar v a))
        have hx := polyTermSize_X_le (cspVar v a)
        nlinarith
      have h1_line : polyTermSize (S.line idxPos * MvPolynomial.X (cspVar v a)) ≤ 2 * polyTermSize Q := by
        rw [hP]; exact hQ_sz
      have h1_sz : e1.state.totalSize ≤ S.totalSize + (2 * polyTermSize Q + 1) := by
        have h := e1.size_le; omega
      have h2_line : polyTermSize (e1.state.line idxNeg * MvPolynomial.X (cspVar v a)) ≤
          2 * polyTermSize Q := by
        rw [e1.preserves idxNeg hNeg, hN, neg_mul, polyTermSize_neg]; exact hQ_sz
      have h2_sz : e2.state.totalSize ≤ e1.state.totalSize + (2 * polyTermSize Q + 1) := by
        have h := e2.size_le; omega
      refine ⟨(rRest.1.1, e1.idx :: rRest.1.2.1, e2.idx :: rRest.1.2.2),
        le_trans (le_trans e1.len_le e2.len_le) hlenR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; have h1 := e1.steps_le; have h2 := e2.steps_le
        have htwo : 2 * (rest.length + 1) = 2 * rest.length + 2 := by ring
        rw [List.length_cons, htwo]; omega
      · dsimp only
        have hm : 2 * (rest.length + 1) * (2 * polyTermSize Q + 1) =
            2 * rest.length * (2 * polyTermSize Q + 1) + 2 * (2 * polyTermSize Q + 1) := by ring
        rw [List.length_cons]
        omega
      · intro i hi; exact (hpresR i (lt_of_lt_of_le hi (le_trans e1.len_le e2.len_le))).trans
          ((e2.preserves i (lt_of_lt_of_le hi e1.len_le)).trans (e1.preserves i hi))
      · simp [hlRa]
      · simp [hlRb]
      · intro idx hidx
        rcases List.mem_cons.mp hidx with rfl | hm
        · exact lt_of_lt_of_le (lt_of_lt_of_le e1.idx_lt e2.len_le) hlenR
        · exact hidRa idx hm
      · intro idx hidx
        rcases List.mem_cons.mp hidx with rfl | hm
        · exact lt_of_lt_of_le e2.idx_lt hlenR
        · exact hidRb idx hm
      · simp only [List.map_cons,
          hpresR e1.idx (lt_of_lt_of_le e1.idx_lt e2.len_le),
          e2.preserves e1.idx e1.idx_lt, he1_eq, hmRa]
      · simp only [List.map_cons, hpresR e2.idx e2.idx_lt, he2_eq, hmRb]

private theorem lem5_step_size_arith (r p Sbase S0 S1 S2 S3 B : Nat)
    (hp1 : 1 ≤ p)
    (h0 : S0 ≤ Sbase + (r * (p ^ (r + 1) * (200 * p ^ 4 * 3 ^ r + 100)) + 4))
    (h1 : S1 ≤ S0 + (80 * p ^ 4 + 4 * p + 8))
    (h2 : S2 ≤ S1 + 2 * p * (2 * (p ^ r * 3 ^ r + 1) + 1))
    (h3 : S3 ≤ S2 + 2 * ((p + 3) * ((p + 1) * B + 2)))
    (hB : B ≤ 4 * p ^ r * 3 ^ r + 2 * p + 4) :
    S3 ≤ Sbase + ((r + 1) * (p ^ (r + 2) * (200 * p ^ 4 * 3 ^ (r + 1) + 100)) + 4) := by
  have hpr : 1 ≤ p ^ r := Nat.pow_pos hp1
  have h3r : 1 ≤ 3 ^ r := Nat.pow_pos (by decide : 0 < 3)
  have hpr1 : p ^ r ≤ p ^ (r + 1) := Nat.pow_le_pow_right hp1 (Nat.le_succ _)
  have hpr2 : p ^ (r + 1) ≤ p ^ (r + 2) := Nat.pow_le_pow_right hp1 (Nat.le_succ _)
  have h3r1 : 3 ^ r ≤ 3 ^ (r + 1) := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ _)
  have hp_sq : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right p hp1
  have hp_cube : p ^ 2 ≤ p ^ 3 := by
    rw [show p ^ 3 = p ^ 2 * p by ring]; exact Nat.le_mul_of_pos_right _ hp1
  have hp_four : p ^ 3 ≤ p ^ 4 := by
    rw [show p ^ 4 = p ^ 3 * p by ring]; exact Nat.le_mul_of_pos_right _ hp1
  have hp_le4 : p ≤ p ^ 4 := le_trans (le_trans hp_sq hp_cube) hp_four
  have hp_1 : 1 ≤ p ^ 4 := Nat.pow_pos hp1
  have hZ : 80 * p ^ 4 + 4 * p + 8 ≤ 92 * p ^ 4 := by omega
  have hM : 2 * p * (2 * (p ^ r * 3 ^ r + 1) + 1) ≤ 4 * p ^ (r + 1) * 3 ^ r + 6 * p ^ 4 := by
    have hmul : 2 * p * (2 * (p ^ r * 3 ^ r + 1) + 1) = 4 * (p * p ^ r) * 3 ^ r + 6 * p := by ring
    have hp_next : p ^ (r + 1) = p * p ^ r := by ring
    rw [hmul, ← hp_next]
    omega
  have hAdd : 2 * ((p + 3) * ((p + 1) * B + 2)) ≤ 64 * p ^ (r + 2) * 3 ^ r + 112 * p ^ 4 := by
    have hp3 : p + 3 ≤ 4 * p := by omega
    have hp2 : p + 1 ≤ 2 * p := by omega
    have hpb : (p + 1) * B + 2 ≤ 8 * p ^ (r + 1) * 3 ^ r + 14 * p ^ 2 := by
      have hm := Nat.mul_le_mul hp2 hB
      have heq1 : 2 * p * (4 * p ^ r * 3 ^ r + 2 * p + 4) =
          8 * (p * p ^ r) * 3 ^ r + 4 * p ^ 2 + 8 * p := by ring
      have hp_next : p ^ (r + 1) = p * p ^ r := by ring
      have h1_p2 : 1 ≤ p ^ 2 := Nat.pow_pos hp1
      rw [heq1, ← hp_next] at hm
      omega
    have hm2 := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hp3 hpb)
    have heq2 : 2 * (4 * p * (8 * p ^ (r + 1) * 3 ^ r + 14 * p ^ 2)) =
        64 * (p * p ^ (r + 1)) * 3 ^ r + 112 * p ^ 3 := by ring
    have hp_next2 : p ^ (r + 2) = p * p ^ (r + 1) := by ring
    rw [heq2, ← hp_next2] at hm2
    omega
  have hcomb : 210 * p ^ 4 + 68 * p ^ (r + 2) * 3 ^ r ≤
      p ^ (r + 2) * (200 * p ^ 4 * 3 ^ (r + 1) + 100) := by
    have hp4 : 1 ≤ p ^ 4 := Nat.pow_pos hp1
    have hp4_le : p ^ 4 ≤ p ^ (r + 2) * p ^ 4 :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos hp1)
    have h3_le : 3 ≤ 3 ^ (r + 1) := by
      have h1 : 3 ^ 1 ≤ 3 ^ (r + 1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
      simpa using h1
    have h210_le : 210 * p ^ 4 ≤ 70 * (p ^ (r + 2) * p ^ 4 * 3 ^ (r + 1)) := by
      have h1 := Nat.mul_le_mul_left 70 (Nat.mul_le_mul hp4_le h3_le)
      have h2 : 70 * (p ^ 4 * 3) = 210 * p ^ 4 := by ring
      have h3 : 70 * (p ^ (r + 2) * p ^ 4 * 3 ^ (r + 1)) =
          70 * ((p ^ (r + 2) * p ^ 4) * 3 ^ (r + 1)) := by ring
      omega
    have h68_le : 68 * p ^ (r + 2) * 3 ^ r ≤ 68 * (p ^ (r + 2) * p ^ 4 * 3 ^ (r + 1)) := by
      have h1 := Nat.mul_le_mul (Nat.le_mul_of_pos_right (p ^ (r + 2)) hp4) h3r1
      have h2 := Nat.mul_le_mul_left 68 h1
      have ha : 68 * (p ^ (r + 2) * 3 ^ r) = 68 * p ^ (r + 2) * 3 ^ r := by ring
      have hb : 68 * (p ^ (r + 2) * p ^ 4 * 3 ^ (r + 1)) =
          68 * ((p ^ (r + 2) * p ^ 4) * 3 ^ (r + 1)) := by ring
      omega
    have hexp : p ^ (r + 2) * (200 * p ^ 4 * 3 ^ (r + 1) + 100) =
        200 * (p ^ (r + 2) * p ^ 4 * 3 ^ (r + 1)) + 100 * p ^ (r + 2) := by ring
    omega
  have hM_grow : 4 * p ^ (r + 1) * 3 ^ r ≤ 4 * p ^ (r + 2) * 3 ^ r := by
    have := Nat.mul_le_mul_right (3 ^ r) (Nat.mul_le_mul_left 4 hpr2)
    simpa only [Nat.mul_assoc] using this
  have hprev_grow : r * (p ^ (r + 1) * (200 * p ^ 4 * 3 ^ r + 100)) ≤
      r * (p ^ (r + 2) * (200 * p ^ 4 * 3 ^ (r + 1) + 100)) := by
    refine Nat.mul_le_mul_left r (Nat.mul_le_mul hpr2 ?_)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h3r1) _
  have hdist : (r + 1) * (p ^ (r + 2) * (200 * p ^ 4 * 3 ^ (r + 1) + 100)) =
      r * (p ^ (r + 2) * (200 * p ^ 4 * 3 ^ (r + 1) + 100)) +
        p ^ (r + 2) * (200 * p ^ 4 * 3 ^ (r + 1) + 100) := by ring
  have h68_eq : 4 * p ^ (r + 2) * 3 ^ r + 64 * p ^ (r + 2) * 3 ^ r = 68 * p ^ (r + 2) * 3 ^ r := by ring
  have h210_eq : 92 * p ^ 4 + 6 * p ^ 4 + 112 * p ^ 4 = 210 * p ^ 4 := by ring
  omega

-- Final combining step for `atserias15_lemma_5_tight_scope`.
private noncomputable def lem5TightStepFin {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    {S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d}
    (hp : 1 ≤ p) (r : Nat) (scope : Fin (r + 1) → Fin n)
    (eTail : SemiAlgEqExt S
      (((allFinTuples r p).map (tightScopePoly (fun i : Fin r => scope i.succ))).sum - 1)
      (r * (12 * p ^ 2 + 4 * p + 10) + 2)
      (r * (p ^ (r + 1) * (200 * p ^ 4 * 3 ^ r + 100)) + 4))
    (eZ : SemiAlgEqExt eTail.state (fpVarSum (p := p) (scope 0) - 1)
      (12 * p ^ 2 + 1) (80 * p ^ 4 + 4 * p + 8))
    (rMul : { out : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d × List Nat × List Nat //
      eZ.state.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤ eZ.state.steps.length + 2 * (List.finRange p).length ∧
      out.1.totalSize ≤ eZ.state.totalSize +
        2 * (List.finRange p).length * (2 * polyTermSize
          (((allFinTuples r p).map (tightScopePoly (fun i : Fin r => scope i.succ))).sum - 1) + 1) ∧
      (∀ i < eZ.state.steps.length, out.1.line i = eZ.state.line i) ∧
      out.2.1.length = (List.finRange p).length ∧
      out.2.2.length = (List.finRange p).length ∧
      (∀ idx ∈ out.2.1, idx < out.1.steps.length) ∧
      (∀ idx ∈ out.2.2, idx < out.1.steps.length) ∧
      (out.2.1.map out.1.line = (List.finRange p).map fun a =>
        MvPolynomial.X (cspVar (scope 0) a) *
          (((allFinTuples r p).map (tightScopePoly (fun i : Fin r => scope i.succ))).sum - 1)) ∧
      (out.2.2.map out.1.line = (List.finRange p).map fun a =>
        -(MvPolynomial.X (cspVar (scope 0) a) *
          (((allFinTuples r p).map (tightScopePoly (fun i : Fin r => scope i.succ))).sum - 1))) }) :
    SemiAlgEqExt S (((allFinTuples (r + 1) p).map (tightScopePoly scope)).sum - 1)
      ((r + 1) * (12 * p ^ 2 + 4 * p + 10) + 2)
      ((r + 1) * (p ^ (r + 2) * (200 * p ^ 4 * 3 ^ (r + 1) + 100)) + 4) := by
  let scope' : Fin r → Fin n := fun i => scope i.succ
  let S_tail := ((allFinTuples r p).map (tightScopePoly scope')).sum
  obtain ⟨hlenM, hstM, hszM, hpresM, hlMa, hlMb, hidMa, hidMb, hmMa, hmMb⟩ := rMul.property
  let S_M := rMul.1.1
  let posIdxs := rMul.1.2.1 ++ [eZ.idxPos]
  let negIdxs := rMul.1.2.2 ++ [eZ.idxNeg]
  have hallP : ∀ idx ∈ posIdxs, idx < S_M.steps.length := fun idx hidx => by
    rcases List.mem_append.mp hidx with h1 | h2
    · exact hidMa idx h1
    · obtain rfl := List.mem_singleton.mp h2; exact lt_of_lt_of_le eZ.pos_lt hlenM
  have hallN : ∀ idx ∈ negIdxs, idx < S_M.steps.length := fun idx hidx => by
    rcases List.mem_append.mp hidx with h1 | h2
    · exact hidMb idx h1
    · obtain rfl := List.mem_singleton.mp h2; exact lt_of_lt_of_le eZ.neg_lt hlenM
  have hTail_sz : polyTermSize (S_tail - 1) ≤ p ^ r * 3 ^ r + 1 := by
    have h1 := polyTermSize_sub_le S_tail (1 : MvPolynomial (Fin (n * p)) ℚ)
    have h2 := tightSum_termSize_le (p := p) scope'
    dsimp only [S_tail] at h1 ⊢
    rw [polyTermSize_one] at h1
    omega
  have hZ_sz : polyTermSize (fpVarSum (p := p) (scope 0) - 1) ≤ 2 * p + 1 := by
    have h1 := polyTermSize_sub_le (fpVarSum (p := p) (scope 0))
      (1 : MvPolynomial (Fin (n * p)) ℚ)
    have h2 : polyTermSize (fpVarSum (p := p) (scope 0)) ≤ 2 * p := by
      dsimp only [fpVarSum]
      refine le_trans (polyTermSize_list_sum_le _) ?_
      have hgo : ∀ as : List (Fin p),
          ((as.map fun a => (MvPolynomial.X (cspVar (scope 0) a) :
            MvPolynomial (Fin (n * p)) ℚ)).map polyTermSize).sum ≤ 2 * as.length := by
        intro as; induction as with
        | nil => simp
        | cons a rest iha =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have := polyTermSize_X_le (cspVar (scope 0) a); omega
      simpa using hgo (List.finRange p)
    rw [polyTermSize_one] at h1
    omega
  let B := 4 * p ^ r * 3 ^ r + 2 * p + 4
  have hB_pos : ∀ idx ∈ posIdxs, polyTermSize (S_M.line idx) ≤ B := fun idx hidx => by
    rcases List.mem_append.mp hidx with h1 | h2
    · have hmem : S_M.line idx ∈ rMul.1.2.1.map S_M.line := List.mem_map.mpr ⟨idx, h1, rfl⟩
      rw [hmMa] at hmem
      obtain ⟨a, _, ha_eq⟩ := List.mem_map.mp hmem
      rw [← ha_eq]
      have hm := polyTermSize_mul_le (MvPolynomial.X (cspVar (scope 0) a)) (S_tail - 1)
      have hx := polyTermSize_X_le (cspVar (scope 0) a)
      have heq : 2 * (p ^ r * 3 ^ r + 1) = 2 * p ^ r * 3 ^ r + 2 := by ring
      have hB_eq : 4 * p ^ r * 3 ^ r = 4 * (p ^ r * 3 ^ r) := by ring
      have hmul_2 : 2 * (p ^ r * 3 ^ r + 1) ≤ B := by dsimp only [B]; omega
      exact le_trans hm (le_trans (Nat.mul_le_mul hx hTail_sz) hmul_2)
    · obtain rfl := List.mem_singleton.mp h2
      rw [hpresM eZ.idxPos eZ.pos_lt, eZ.pos_eq]
      dsimp only [B]; omega
  have hB_neg : ∀ idx ∈ negIdxs, polyTermSize (S_M.line idx) ≤ B := fun idx hidx => by
    rcases List.mem_append.mp hidx with h1 | h2
    · have hmem : S_M.line idx ∈ rMul.1.2.2.map S_M.line := List.mem_map.mpr ⟨idx, h1, rfl⟩
      rw [hmMb] at hmem
      obtain ⟨a, _, ha_eq⟩ := List.mem_map.mp hmem
      rw [← ha_eq, polyTermSize_neg]
      have hm := polyTermSize_mul_le (MvPolynomial.X (cspVar (scope 0) a)) (S_tail - 1)
      have hx := polyTermSize_X_le (cspVar (scope 0) a)
      have heq : 2 * (p ^ r * 3 ^ r + 1) = 2 * p ^ r * 3 ^ r + 2 := by ring
      have hB_eq : 4 * p ^ r * 3 ^ r = 4 * (p ^ r * 3 ^ r) := by ring
      have hmul_2 : 2 * (p ^ r * 3 ^ r + 1) ≤ B := by dsimp only [B]; omega
      exact le_trans hm (le_trans (Nat.mul_le_mul hx hTail_sz) hmul_2)
    · obtain rfl := List.mem_singleton.mp h2
      rw [hpresM eZ.idxNeg eZ.neg_lt, eZ.neg_eq, polyTermSize_neg]
      dsimp only [B]; omega
  have hsumP : (posIdxs.map S_M.line).sum =
      ((allFinTuples (r + 1) p).map (tightScopePoly scope)).sum - 1 := by
    dsimp only [posIdxs]
    rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hmMa,
      hpresM eZ.idxPos eZ.pos_lt, eZ.pos_eq]
    exact (tightSum_succ_eq scope).symm
  have hsumN : (negIdxs.map S_M.line).sum =
      -(((allFinTuples (r + 1) p).map (tightScopePoly scope)).sum - 1) := by
    have hneg_l : ((List.finRange p).map fun a =>
          -(MvPolynomial.X (cspVar (scope 0) a) * (S_tail - 1))).sum =
        -((List.finRange p).map fun a => MvPolynomial.X (cspVar (scope 0) a) * (S_tail - 1)).sum := by
      induction (List.finRange p) with
      | nil => simp
      | cons a as iha => simp only [List.map_cons, List.sum_cons, iha]; ring
    dsimp only [negIdxs]
    rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hmMb,
      hpresM eZ.idxNeg eZ.neg_lt, eZ.neg_eq, hneg_l, ← neg_add, (tightSum_succ_eq scope).symm]
  let eAdd := S_M.extSumEqIdxs posIdxs negIdxs hallP hallN B hB_pos hB_neg _ hsumP hsumN
  have hlenP : posIdxs.length = p + 1 := by
    dsimp only [posIdxs]; rw [List.length_append, List.length_singleton, hlMa, List.length_finRange]
  have hlenN : negIdxs.length = p + 1 := by
    dsimp only [negIdxs]; rw [List.length_append, List.length_singleton, hlMb, List.length_finRange]
  have hst_tot : eAdd.state.steps.length ≤
      S.steps.length + ((r + 1) * (12 * p ^ 2 + 4 * p + 10) + 2) := by
    have h1 := eTail.steps_le
    have h2 := eZ.steps_le
    have h3 : S_M.steps.length ≤ eZ.state.steps.length + 2 * p := by
      refine le_trans hstM ?_; simp
    have h4 : eAdd.state.steps.length ≤ S_M.steps.length + (2 * p + 6) := by
      refine le_trans eAdd.steps_le ?_; rw [hlenP, hlenN]; omega
    have hmul : (r + 1) * (12 * p ^ 2 + 4 * p + 10) + 2 =
        (r * (12 * p ^ 2 + 4 * p + 10) + 2) + (12 * p ^ 2 + 4 * p + 10) := by ring
    omega
  have hsz_tot : eAdd.state.totalSize ≤
      S.totalSize + ((r + 1) * (p ^ (r + 2) * (200 * p ^ 4 * 3 ^ (r + 1) + 100)) + 4) := by
    have h3 : S_M.totalSize ≤ eZ.state.totalSize + 2 * p * (2 * (p ^ r * 3 ^ r + 1) + 1) := by
      refine le_trans hszM ?_
      rw [List.length_finRange]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left (2 * p)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hTail_sz) 1)) _
    have h4 : eAdd.state.totalSize ≤ S_M.totalSize + 2 * ((p + 3) * ((p + 1) * B + 2)) := by
      have hadd_b : (posIdxs.length + 2) * (posIdxs.length * B + 2) +
          (negIdxs.length + 2) * (negIdxs.length * B + 2) =
          2 * ((p + 3) * ((p + 1) * B + 2)) := by
        rw [hlenP, hlenN]; ring
      have ha := eAdd.size_le
      omega
    exact lem5_step_size_arith r p S.totalSize eTail.state.totalSize eZ.state.totalSize
      S_M.totalSize eAdd.state.totalSize B hp eTail.size_le eZ.size_le h3 h4 (le_refl B)
  exact
    { state := eAdd.state
      idxPos := eAdd.idxPos
      idxNeg := eAdd.idxNeg
      pos_lt := eAdd.pos_lt
      neg_lt := eAdd.neg_lt
      pos_eq := eAdd.pos_eq
      neg_eq := eAdd.neg_eq
      len_le := le_trans eTail.len_le (le_trans eZ.len_le (le_trans hlenM eAdd.len_le))
      steps_le := hst_tot
      size_le := hsz_tot
      preserves := fun i hi => by
        have h1 := eTail.preserves i hi
        have h2 := eZ.preserves i (lt_of_lt_of_le hi eTail.len_le)
        have h3 := hpresM i (lt_of_lt_of_le hi (le_trans eTail.len_le eZ.len_le))
        have h4 := eAdd.preserves i (lt_of_lt_of_le hi
          (le_trans eTail.len_le (le_trans eZ.len_le hlenM)))
        exact h4.trans (h3.trans (h2.trans h1)) }

-- Step 1+2 wrapper for `atserias15_lemma_5_tight_scope`.
private noncomputable def lem5TightStep1 {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    {S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d}
    (hp : 1 ≤ p) (r : Nat) (hd : max 2 (r + 1) ≤ d) (scope : Fin (r + 1) → Fin n)
    (eTail : SemiAlgEqExt S
      (((allFinTuples r p).map (tightScopePoly (fun i : Fin r => scope i.succ))).sum - 1)
      (r * (12 * p ^ 2 + 4 * p + 10) + 2)
      (r * (p ^ (r + 1) * (200 * p ^ 4 * 3 ^ r + 100)) + 4)) :
    SemiAlgEqExt S (((allFinTuples (r + 1) p).map (tightScopePoly scope)).sum - 1)
      ((r + 1) * (12 * p ^ 2 + 4 * p + 10) + 2)
      ((r + 1) * (p ^ (r + 2) * (200 * p ^ 4 * 3 ^ (r + 1) + 100)) + 4) := by
  let scope' : Fin r → Fin n := fun i => scope i.succ
  let S_tail := ((allFinTuples r p).map (tightScopePoly scope')).sum
  let eZ := cspToCNF_derives_Z_ls2 eTail.state hp (by omega : 2 ≤ d) (scope 0)
  have htail_deg : polyDeg (S_tail - 1) + 1 ≤ d := by
    have h1 := polyDeg_sub_le S_tail (1 : MvPolynomial (Fin (n * p)) ℚ)
    have h2 := tightSum_deg_le (p := p) scope'
    dsimp only [S_tail] at h1 ⊢
    rw [polyDeg_one] at h1
    omega
  exact lem5TightStepFin hp r scope eTail eZ
    (buildMulVarEqList eZ.state (scope 0) (S_tail - 1)
      (lt_of_lt_of_le eTail.pos_lt eZ.len_le) (lt_of_lt_of_le eTail.neg_lt eZ.len_le)
      ((eZ.preserves eTail.idxPos eTail.pos_lt).trans eTail.pos_eq)
      ((eZ.preserves eTail.idxNeg eTail.neg_lt).trans eTail.neg_eq)
      htail_deg (List.finRange p))

/-- Generalized **Atserias15 Lemma 5' (`atserias15_lemma_5_tight_scope`)**:
for any arity `r` and scope map `scope : Fin r → Fin n`, derives `∑_τ tightScopePoly scope τ - 1 = 0`
in `≤ r * (12 * p^2 + 4 * p + 10) + 2` steps at degree `≤ max 2 r`. -/
noncomputable def atserias15_lemma_5_tight_scope {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
    (hp : 1 ≤ p) :
    ∀ (r : Nat) (scope : Fin r → Fin n), max 2 r ≤ d →
      SemiAlgEqExt S (((allFinTuples r p).map (tightScopePoly scope)).sum - 1)
        (r * (12 * p ^ 2 + 4 * p + 10) + 2)
        (r * (p ^ (r + 1) * (200 * p ^ 4 * 3 ^ r + 100)) + 4)
  | 0, scope, _ => by
      have hz : ((allFinTuples 0 p).map (tightScopePoly scope)).sum - 1 = 0 := by
        simp [allFinTuples, tightScopePoly, tightScopeList, signedProd]
      exact (extZeroEq S).cast hz.symm (by simp) (by simp)
  | r + 1, scope, hd =>
      lem5TightStep1 hp r hd scope
        (atserias15_lemma_5_tight_scope S hp r (fun i => scope i.succ) (by omega))

/-- **Tightened Atserias15 Lemma 5' (`atserias15_lemma_5_tight`):**
for any constraint `con`, derives `∑_{τ : Fin r → Fin p} tightPoly con τ - 1 = 0` in
`O(r * p^2)` steps and `poly(r, p, p^r)` size at degree `≤ max 2 con.rel.arity`. -/
noncomputable def atserias15_lemma_5_tight {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
    (hp : 1 ≤ p) (con : CSPConstraint (linTemplate p w) n)
    (hd : max 2 con.rel.arity ≤ d) :
    SemiAlgEqExt S (((allFinTuples con.rel.arity p).map (tightPoly con)).sum - 1)
      (con.rel.arity * (12 * p ^ 2 + 4 * p + 10) + 2)
      (con.rel.arity * (p ^ (con.rel.arity + 1) * (200 * p ^ 4 * 3 ^ con.rel.arity + 100)) + 4) :=
  atserias15_lemma_5_tight_scope S hp con.rel.arity con.scope hd

/-- **Tightened Atserias15 Lemma 6' (`atserias15_lemma_6_tight`):**
for every failing tuple `τ` (`con.rel.holds τ = false`), derives `tightPoly con τ = 0` in
`≤ (r + 1)^2 + 8` steps and `poly(r, 3^r)` size at degree `≤ max 2 (con.rel.arity + 1)`. -/
noncomputable def atserias15_lemma_6_tight {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
    {con : CSPConstraint (linTemplate p w) n} (hcon : con ∈ I.constraints)
    {τ : Fin con.rel.arity → Fin p} (hfail : con.rel.holds τ = false)
    (hdeg : max 2 (con.rel.arity + 1) ≤ d) :
    SemiAlgEqExt S (tightPoly con τ)
      (con.rel.arity * (con.rel.arity + 1) + 3 * con.rel.arity + 6)
      ((con.rel.arity + 1) * (3 ^ (con.rel.arity + 1) * (3 * con.rel.arity + 3) + 1) +
        con.rel.arity * (con.rel.arity * (3 ^ (con.rel.arity + 1) * 6 + 1) + 7) +
        (con.rel.arity + 3) * ((con.rel.arity + 1) *
          (3 ^ (con.rel.arity + 1) * (3 * con.rel.arity + 3)) + 2) + 18) := by
  let ls := tightScopeList con.scope τ
  have hlen : ls.length = con.rel.arity := by simp [ls, tightScopeList]
  have hc : (ls.map fun q => Lit.mk q.1 (!q.2)) ∈ cspToCNF I := by
    have heq : (ls.map fun q => Lit.mk q.1 (!q.2)) =
        (List.finRange con.rel.arity).map fun i => ⟨cspVar (con.scope i) (τ i), false⟩ := by
      dsimp only [ls, tightScopeList]
      simp [List.map_map]
    rw [heq]
    exact cspToCNF_forbidden_mem I hcon hfail
  exact (S.extSignedProdEqZeroOfClause ls hc (by omega)).cast rfl (by rw [hlen]) (by rw [hlen])

private theorem tight_slot_split {r n p : Nat} (scope : Fin r → Fin n) (τ : Fin r → Fin p)
    (i : Fin r) :
    tightScopeList scope τ =
      ((List.finRange r).take i.val).map (fun j => (cspVar (scope j) (τ j), true)) ++
      (cspVar (scope i) (τ i), true) ::
      ((List.finRange r).drop (i.val + 1)).map (fun j => (cspVar (scope j) (τ j), true)) := by
  dsimp only [tightScopeList]
  have hsplit : List.finRange r =
      (List.finRange r).take i.val ++ i :: (List.finRange r).drop (i.val + 1) := by
    have h1 := List.take_append_drop i.val (List.finRange r)
    have h2 : (List.finRange r).drop i.val = i :: (List.finRange r).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [i.isLt])]
      congr 1
      simp [List.getElem_finRange]
    rw [← h2, h1]
  conv_lhs => rw [hsplit, List.map_append, List.map_cons]

private theorem tightCoord_sz_arith (r p S0 S1 S2 S3 S4 B : Nat)
    (hp : 1 ≤ p) (hB : B ≤ 3 * 3 ^ r)
    (h1 : S1 ≤ S0 + (2 * r * (3 ^ r * 6 + 1) + 14))
    (h2 : S2 ≤ S1 + (6 * 3 ^ r + 2))
    (h3 : S3 ≤ S2 + p * (2 * r * (3 ^ r * 4 + 1) + 4 * 3 ^ r + 54))
    (h4 : S4 ≤ S3 + 2 * ((p + 3) * ((p + 1) * B + 2))) :
    S4 ≤ S0 + p ^ 2 * (90 * r * 3 ^ r + 200) := by
  have h3r : 1 ≤ 3 ^ r := Nat.pow_pos (by decide : 0 < 3)
  have hp2 : 1 ≤ p ^ 2 := Nat.pow_pos hp
  have hp_le : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right p hp
  have hA1 : 2 * r * (3 ^ r * 6 + 1) + 14 + (6 * 3 ^ r + 2) ≤
      14 * (r * 3 ^ r) + 6 * 3 ^ r + 16 := by
    have hmul : 2 * r ≤ 2 * (r * 3 ^ r) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right r h3r)
    have hexp : 2 * r * (3 ^ r * 6 + 1) = 12 * (r * 3 ^ r) + 2 * r := by ring
    omega
  have hA2 : p * (2 * r * (3 ^ r * 4 + 1) + 4 * 3 ^ r + 54) ≤
      p ^ 2 * (10 * (r * 3 ^ r) + 4 * 3 ^ r + 54) := by
    have hrp : r ≤ r * 3 ^ r := Nat.le_mul_of_pos_right r h3r
    have hexp : 2 * r * (3 ^ r * 4 + 1) = 8 * (r * 3 ^ r) + 2 * r := by ring
    have h1_eq : 2 * r * (3 ^ r * 4 + 1) ≤ 10 * (r * 3 ^ r) := by omega
    have hmul := Nat.mul_le_mul_left p (by omega :
      2 * r * (3 ^ r * 4 + 1) + 4 * 3 ^ r + 54 ≤ 10 * (r * 3 ^ r) + 4 * 3 ^ r + 54)
    exact le_trans hmul (Nat.mul_le_mul_right _ hp_le)
  have hA3 : 2 * ((p + 3) * ((p + 1) * B + 2)) ≤ p ^ 2 * (48 * 3 ^ r + 16) := by
    have hp3 : p + 3 ≤ 4 * p := by omega
    have hp2' : p + 1 ≤ 2 * p := by omega
    have ha : (p + 1) * B + 2 ≤ 6 * p * 3 ^ r + 2 * p := by
      have hm := Nat.mul_le_mul hp2' hB
      have h6 : 2 * p * (3 * 3 ^ r) = 6 * p * 3 ^ r := by ring
      omega
    have hm := Nat.mul_le_mul hp3 ha
    have heq : 2 * (4 * p * (6 * p * 3 ^ r + 2 * p)) = p ^ 2 * (48 * 3 ^ r + 16) := by ring
    omega
  have h14 : 14 * (r * 3 ^ r) + 6 * 3 ^ r + 16 ≤
      p ^ 2 * (14 * (r * 3 ^ r) + 6 * 3 ^ r + 16) :=
    Nat.le_mul_of_pos_left _ hp2
  have hbound : 24 * (r * 3 ^ r) + 58 * 3 ^ r + 86 ≤ 90 * (r * 3 ^ r) + 200 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · simp
    · have h58 : 58 * 3 ^ r ≤ 58 * (r * 3 ^ r) :=
        Nat.mul_le_mul_left 58 (Nat.le_mul_of_pos_left _ hr1)
      omega
  have hmul_b := Nat.mul_le_mul_left (p ^ 2) hbound
  have hring : p ^ 2 * (14 * (r * 3 ^ r) + 6 * 3 ^ r + 16) +
      p ^ 2 * (10 * (r * 3 ^ r) + 4 * 3 ^ r + 54) + p ^ 2 * (48 * 3 ^ r + 16) =
      p ^ 2 * (24 * (r * 3 ^ r) + 58 * 3 ^ r + 86) := by ring
  have hring2 : p ^ 2 * (90 * (r * 3 ^ r) + 200) = p ^ 2 * (90 * r * 3 ^ r + 200) := by ring
  omega

-- Final combining step for `buildTightCoordEvalZero` (split to eliminate `letToHave`).
private noncomputable def buildTightCoordFin {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    {S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d}
    (r : Nat) (scope : Fin r → Fin n) (τ : Fin r → Fin p)
    (i : Fin r) (pref suf : List (Fin (n * p) × Bool))
    (hrem_len : (pref ++ suf).length + 1 = r)
    (eSelf : SemiAlgEqExt S
      ((MvPolynomial.X (cspVar (scope i) (τ i)) - (if true then 1 else 0)) *
        signedProd (pref ++ (cspVar (scope i) (τ i), true) :: suf))
      (2 * (pref ++ suf).length + 2) (2 * (pref ++ suf).length * (3 ^ r * 6 + 1) + 14))
    (heSelf_eq : (MvPolynomial.X (cspVar (scope i) (τ i)) - 1) * tightScopePoly scope τ =
      (MvPolynomial.X (cspVar (scope i) (τ i)) - (if true then 1 else 0)) *
        signedProd (pref ++ (cspVar (scope i) (τ i), true) :: suf))
    (eSelfScaled : SemiAlgEqExt eSelf.state
      (((τ i).val : ℚ) • ((MvPolynomial.X (cspVar (scope i) (τ i)) - (if true then 1 else 0)) *
        signedProd (pref ++ (cspVar (scope i) (τ i), true) :: suf)))
      2 (2 * (polyTermSize ((MvPolynomial.X (cspVar (scope i) (τ i)) - (if true then 1 else 0)) *
        signedProd (pref ++ (cspVar (scope i) (τ i), true) :: suf)) + 1)))
    (restVals : List (Fin p))
    (hrestVals : restVals = (List.finRange p).filter fun ℓ => decide (ℓ ≠ τ i))
    (rMut : { out : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d × List Nat × List Nat //
      eSelfScaled.state.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤ eSelfScaled.state.steps.length + restVals.length * (2 * r + 8) ∧
      out.1.totalSize ≤ eSelfScaled.state.totalSize +
        restVals.length * (2 * r * (3 ^ r * 4 + 1) + 4 * 3 ^ r + 54) ∧
      (∀ k < eSelfScaled.state.steps.length, out.1.line k = eSelfScaled.state.line k) ∧
      out.2.1.length = restVals.length ∧
      out.2.2.length = restVals.length ∧
      (∀ idx ∈ out.2.1, idx < out.1.steps.length) ∧
      (∀ idx ∈ out.2.2, idx < out.1.steps.length) ∧
      (out.2.1.map out.1.line = restVals.map fun ℓ =>
        (ℓ.val : ℚ) • (MvPolynomial.X (cspVar (scope i) ℓ) * tightScopePoly scope τ)) ∧
      (out.2.2.map out.1.line = restVals.map fun ℓ =>
        -((ℓ.val : ℚ) • (MvPolynomial.X (cspVar (scope i) ℓ) * tightScopePoly scope τ))) }) :
    SemiAlgEqExt S ((fpXVal (scope i) - MvPolynomial.C ((τ i).val : ℚ)) *
        tightScopePoly scope τ)
      (4 * r * p + 12 * p + 10)
      (p ^ 2 * (90 * r * 3 ^ r + 200)) := by
  let cSelf : ℚ := ((τ i).val : ℚ)
  obtain ⟨hlenM, hstM, hszM, hpresM, hlMa, hlMb, hidMa, hidMb, hmMa, hmMb⟩ := rMut.property
  let S_M := rMut.1.1
  let posIdxs := eSelfScaled.idxPos :: rMut.1.2.1
  let negIdxs := eSelfScaled.idxNeg :: rMut.1.2.2
  have hallP : ∀ idx ∈ posIdxs, idx < S_M.steps.length := fun idx hidx => by
    rcases List.mem_cons.mp hidx with rfl | hm
    · exact lt_of_lt_of_le eSelfScaled.pos_lt hlenM
    · exact hidMa idx hm
  have hallN : ∀ idx ∈ negIdxs, idx < S_M.steps.length := fun idx hidx => by
    rcases List.mem_cons.mp hidx with rfl | hm
    · exact lt_of_lt_of_le eSelfScaled.neg_lt hlenM
    · exact hidMb idx hm
  let B := 3 * 3 ^ r
  have hT_sz : polyTermSize (tightScopePoly scope τ) ≤ 3 ^ r := by
    simpa [tightScopePoly, tightScopeList] using polyTermSize_signedProd_le (tightScopeList scope τ)
  have hB_pos : ∀ idx ∈ posIdxs, polyTermSize (S_M.line idx) ≤ B := fun idx hidx => by
    rcases List.mem_cons.mp hidx with rfl | hm
    · rw [hpresM eSelfScaled.idxPos eSelfScaled.pos_lt, eSelfScaled.pos_eq, ← heSelf_eq]
      refine le_trans (polyTermSize_smul_le _ _) ?_
      have hm := polyTermSize_mul_le (MvPolynomial.X (cspVar (scope i) (τ i)) - 1 :
          MvPolynomial (Fin (n * p)) ℚ) (tightScopePoly scope τ)
      have hsub := polyTermSize_sub_le (MvPolynomial.X (cspVar (scope i) (τ i)) :
          MvPolynomial (Fin (n * p)) ℚ) 1
      have hx := polyTermSize_X_le (cspVar (scope i) (τ i))
      rw [polyTermSize_one] at hsub
      exact le_trans hm (Nat.mul_le_mul (by omega) hT_sz)
    · have hmem : S_M.line idx ∈ rMut.1.2.1.map S_M.line := List.mem_map.mpr ⟨idx, hm, rfl⟩
      rw [hmMa] at hmem
      obtain ⟨ℓ, _, hℓ_eq⟩ := List.mem_map.mp hmem
      rw [← hℓ_eq]
      refine le_trans (polyTermSize_smul_le _ _) ?_
      have hm := polyTermSize_mul_le (MvPolynomial.X (cspVar (scope i) ℓ)) (tightScopePoly scope τ)
      have hx := polyTermSize_X_le (cspVar (scope i) ℓ)
      exact le_trans hm (Nat.mul_le_mul (by omega) hT_sz)
  have hB_neg : ∀ idx ∈ negIdxs, polyTermSize (S_M.line idx) ≤ B := fun idx hidx => by
    rcases List.mem_cons.mp hidx with rfl | hm
    · rw [hpresM eSelfScaled.idxNeg eSelfScaled.neg_lt, eSelfScaled.neg_eq, polyTermSize_neg]
      refine le_trans (polyTermSize_smul_le _ _) ?_
      rw [← heSelf_eq]
      have hm := polyTermSize_mul_le (MvPolynomial.X (cspVar (scope i) (τ i)) - 1 :
          MvPolynomial (Fin (n * p)) ℚ) (tightScopePoly scope τ)
      have hsub := polyTermSize_sub_le (MvPolynomial.X (cspVar (scope i) (τ i)) :
          MvPolynomial (Fin (n * p)) ℚ) 1
      have hx := polyTermSize_X_le (cspVar (scope i) (τ i))
      rw [polyTermSize_one] at hsub
      exact le_trans hm (Nat.mul_le_mul (by omega) hT_sz)
    · have hmem : S_M.line idx ∈ rMut.1.2.2.map S_M.line := List.mem_map.mpr ⟨idx, hm, rfl⟩
      rw [hmMb] at hmem
      obtain ⟨ℓ, _, hℓ_eq⟩ := List.mem_map.mp hmem
      rw [← hℓ_eq, polyTermSize_neg]
      refine le_trans (polyTermSize_smul_le _ _) ?_
      have hm := polyTermSize_mul_le (MvPolynomial.X (cspVar (scope i) ℓ)) (tightScopePoly scope τ)
      have hx := polyTermSize_X_le (cspVar (scope i) ℓ)
      exact le_trans hm (Nat.mul_le_mul (by omega) hT_sz)
  have hsum_alg : cSelf • ((MvPolynomial.X (cspVar (scope i) (τ i)) - 1) * tightScopePoly scope τ) +
      (restVals.map fun ℓ =>
        (ℓ.val : ℚ) • (MvPolynomial.X (cspVar (scope i) ℓ) * tightScopePoly scope τ)).sum =
      (fpXVal (scope i) - MvPolynomial.C ((τ i).val : ℚ)) * tightScopePoly scope τ := by
    have hsplit_p : fpXVal (scope i) =
        cSelf • MvPolynomial.X (cspVar (scope i) (τ i)) +
        (restVals.map fun ℓ => (ℓ.val : ℚ) • MvPolynomial.X (cspVar (scope i) ℓ)).sum := by
      dsimp only [fpXVal, cSelf]
      rw [hrestVals]
      have hperm : ∀ xs : List (Fin p), τ i ∈ xs → xs.Nodup →
          (xs.map fun ℓ => (ℓ.val : ℚ) • MvPolynomial.X (cspVar (scope i) ℓ)).sum =
          ((τ i).val : ℚ) • MvPolynomial.X (cspVar (scope i) (τ i)) +
          ((xs.filter fun ℓ => decide (ℓ ≠ τ i)).map fun ℓ =>
            (ℓ.val : ℚ) • (MvPolynomial.X (cspVar (scope i) ℓ) : MvPolynomial (Fin (n * p)) ℚ)).sum := by
        intro xs
        induction xs with
        | nil => intro h; cases h
        | cons x rest ihx =>
            intro hx hnd
            obtain ⟨hx_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
            rw [List.filter_cons, List.map_cons, List.sum_cons]
            by_cases hxeq : x = τ i
            · subst hxeq
              have hflt : rest.filter (fun ℓ => decide (ℓ ≠ τ i)) = rest :=
                List.filter_eq_self.mpr fun z hz => decide_eq_true (fun h => hx_nin (h ▸ hz))
              simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
                hflt]
            · have hdec : decide (x ≠ τ i) = true := decide_eq_true hxeq
              have hx_rest : τ i ∈ rest := (List.mem_cons.mp hx).resolve_left (fun h => hxeq h.symm)
              simp only [hdec, ↓reduceIte, List.map_cons, List.sum_cons, ihx hx_rest hrest_nd]
              abel
      exact hperm (List.finRange p) (List.mem_finRange _) (List.nodup_finRange p)
    have hdist : (restVals.map fun ℓ =>
        (ℓ.val : ℚ) • (MvPolynomial.X (cspVar (scope i) ℓ) * tightScopePoly scope τ)).sum =
        (restVals.map fun ℓ => (ℓ.val : ℚ) • MvPolynomial.X (cspVar (scope i) ℓ)).sum *
          tightScopePoly scope τ := by
      have hdist_go : ∀ ls : List (Fin p),
          (ls.map fun ℓ =>
            (ℓ.val : ℚ) • (MvPolynomial.X (cspVar (scope i) ℓ) * tightScopePoly scope τ)).sum =
          (ls.map fun ℓ => (ℓ.val : ℚ) • MvPolynomial.X (cspVar (scope i) ℓ)).sum *
            tightScopePoly scope τ := fun ls => by
        induction ls with
        | nil => simp
        | cons ℓ rest ih =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, add_mul,
              smul_mul_assoc]
      exact hdist_go restVals
    rw [hsplit_p, hdist]
    change cSelf • ((MvPolynomial.X (cspVar (scope i) (τ i)) - 1) * tightScopePoly scope τ) + _ = _
    simp only [MvPolynomial.smul_eq_C_mul]
    ring
  have hsumP : (posIdxs.map S_M.line).sum =
      (fpXVal (scope i) - MvPolynomial.C ((τ i).val : ℚ)) * tightScopePoly scope τ := by
    dsimp only [posIdxs]
    rw [List.map_cons, List.sum_cons, hpresM eSelfScaled.idxPos eSelfScaled.pos_lt,
      eSelfScaled.pos_eq, hmMa, ← heSelf_eq]
    exact hsum_alg
  have hsumN : (negIdxs.map S_M.line).sum =
      -((fpXVal (scope i) - MvPolynomial.C ((τ i).val : ℚ)) * tightScopePoly scope τ) := by
    have hneg_m : (restVals.map fun ℓ =>
          -((ℓ.val : ℚ) • (MvPolynomial.X (cspVar (scope i) ℓ) * tightScopePoly scope τ))).sum =
        -(restVals.map fun ℓ =>
          (ℓ.val : ℚ) • (MvPolynomial.X (cspVar (scope i) ℓ) * tightScopePoly scope τ)).sum := by
      have hneg_go : ∀ ls : List (Fin p),
          (ls.map fun ℓ =>
            -((ℓ.val : ℚ) • (MvPolynomial.X (cspVar (scope i) ℓ) * tightScopePoly scope τ))).sum =
          -(ls.map fun ℓ =>
            (ℓ.val : ℚ) • (MvPolynomial.X (cspVar (scope i) ℓ) * tightScopePoly scope τ)).sum :=
          fun ls => by
        induction ls with
        | nil => simp
        | cons ℓ rest ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]; ring
      exact hneg_go restVals
    dsimp only [negIdxs]
    rw [List.map_cons, List.sum_cons, hpresM eSelfScaled.idxNeg eSelfScaled.neg_lt,
      eSelfScaled.neg_eq, hmMb, hneg_m, ← heSelf_eq, ← neg_add]
    exact congrArg Neg.neg hsum_alg
  let eAdd := S_M.extSumEqIdxs posIdxs negIdxs hallP hallN B hB_pos hB_neg _ hsumP hsumN
  have hrest_le : restVals.length ≤ p := by
    rw [hrestVals]
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hlenP : posIdxs.length ≤ p + 1 := by
    dsimp only [posIdxs]; rw [List.length_cons, hlMa]; omega
  have hlenN : negIdxs.length ≤ p + 1 := by
    dsimp only [negIdxs]; rw [List.length_cons, hlMb]; omega
  have hp_pos : 1 ≤ p := Nat.lt_of_le_of_lt (Nat.zero_le _) (τ i).isLt
  have hst_tot : eAdd.state.steps.length ≤ S.steps.length + (4 * r * p + 12 * p + 10) := by
    have h1 := eSelf.steps_le
    have h2 := eSelfScaled.steps_le
    have h3 : S_M.steps.length ≤ eSelfScaled.state.steps.length + p * (2 * r + 8) := by
      refine le_trans hstM (Nat.add_le_add_left (Nat.mul_le_mul_right _ hrest_le) _)
    have h4 := eAdd.steps_le
    have h4rp : 4 * r * p = 2 * (r * p) + 2 * (r * p) := by ring
    have hdist : p * (2 * r + 8) = 2 * (r * p) + 8 * p := by ring
    have hrp_le : r ≤ r * p := Nat.le_mul_of_pos_right r hp_pos
    have h2rp : 2 * r ≤ 2 * (r * p) := Nat.mul_le_mul_left 2 hrp_le
    omega
  have hsz_tot : eAdd.state.totalSize ≤ S.totalSize + p ^ 2 * (90 * r * 3 ^ r + 200) := by
    have h1 : eSelf.state.totalSize ≤ S.totalSize + (2 * r * (3 ^ r * 6 + 1) + 14) := by
      refine le_trans eSelf.size_le ?_
      have hm := Nat.mul_le_mul_right (3 ^ r * 6 + 1) (by omega : 2 * (pref ++ suf).length ≤ 2 * r)
      omega
    have h2 : eSelfScaled.state.totalSize ≤ eSelf.state.totalSize + (6 * 3 ^ r + 2) := by
      refine le_trans eSelfScaled.size_le ?_
      have hp : polyTermSize ((MvPolynomial.X (cspVar (scope i) (τ i)) -
          (if true then 1 else 0)) *
          signedProd (pref ++ (cspVar (scope i) (τ i), true) :: suf)) ≤ 3 * 3 ^ r := by
        rw [← heSelf_eq]
        have hm := polyTermSize_mul_le (MvPolynomial.X (cspVar (scope i) (τ i)) - 1 :
            MvPolynomial (Fin (n * p)) ℚ) (tightScopePoly scope τ)
        have hsub := polyTermSize_sub_le (MvPolynomial.X (cspVar (scope i) (τ i)) :
            MvPolynomial (Fin (n * p)) ℚ) 1
        have hx := polyTermSize_X_le (cspVar (scope i) (τ i))
        rw [polyTermSize_one] at hsub
        exact le_trans hm (Nat.mul_le_mul (by omega) hT_sz)
      omega
    have h3 : S_M.totalSize ≤ eSelfScaled.state.totalSize +
        p * (2 * r * (3 ^ r * 4 + 1) + 4 * 3 ^ r + 54) :=
      le_trans hszM (Nat.add_le_add_left (Nat.mul_le_mul_right _ hrest_le) _)
    have h4 : eAdd.state.totalSize ≤
        S_M.totalSize + 2 * ((p + 3) * ((p + 1) * B + 2)) := by
      have hm := eAdd.size_le
      have hpa : (posIdxs.length + 2) * (posIdxs.length * B + 2) ≤ (p + 3) * ((p + 1) * B + 2) :=
        Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_right B (by omega)) 2)
      have hpb : (negIdxs.length + 2) * (negIdxs.length * B + 2) ≤ (p + 3) * ((p + 1) * B + 2) :=
        Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_right B (by omega)) 2)
      omega
    exact tightCoord_sz_arith r p S.totalSize eSelf.state.totalSize eSelfScaled.state.totalSize
      S_M.totalSize eAdd.state.totalSize B hp_pos (le_refl B) h1 h2 h3 h4
  exact
    { state := eAdd.state
      idxPos := eAdd.idxPos
      idxNeg := eAdd.idxNeg
      pos_lt := eAdd.pos_lt
      neg_lt := eAdd.neg_lt
      pos_eq := eAdd.pos_eq
      neg_eq := eAdd.neg_eq
      len_le := le_trans eSelf.len_le (le_trans eSelfScaled.len_le (le_trans hlenM eAdd.len_le))
      steps_le := hst_tot
      size_le := hsz_tot
      preserves := fun k hk => by
        have ha := eSelf.preserves k hk
        have hb := eSelfScaled.preserves k (lt_of_lt_of_le hk eSelf.len_le)
        have hc := hpresM k (lt_of_lt_of_le hk (le_trans eSelf.len_le eSelfScaled.len_le))
        have hd' := eAdd.preserves k (lt_of_lt_of_le hk
          (le_trans eSelf.len_le (le_trans eSelfScaled.len_le hlenM)))
        exact hd'.trans (hc.trans (hb.trans ha)) }

private noncomputable def buildTightCoordEvalZero {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
    (r : Nat) (scope : Fin r → Fin n) (τ : Fin r → Fin p)
    (i : Fin r) (hd : max 2 (r + 1) ≤ d) :
    SemiAlgEqExt S ((fpXVal (scope i) - MvPolynomial.C ((τ i).val : ℚ)) *
        tightScopePoly scope τ)
      (4 * r * p + 12 * p + 10)
      (p ^ 2 * (90 * r * 3 ^ r + 200)) := by
  let pref := ((List.finRange r).take i.val).map fun j => (cspVar (scope j) (τ j), true)
  let suf := ((List.finRange r).drop (i.val + 1)).map fun j => (cspVar (scope j) (τ j), true)
  have hsplit := tight_slot_split scope τ i
  have hsplit_len : (pref ++ (cspVar (scope i) (τ i), true) :: suf).length = r := by
    rw [← hsplit]; simp [tightScopeList]
  have hrem_len : (pref ++ suf).length + 1 = r := by
    simp only [List.length_append, List.length_cons] at hsplit_len
    rw [List.length_append]
    omega
  let eSelf := S.extVarValMulSignedProdZero pref (cspVar (scope i) (τ i)) true suf
    (by omega)
  have heSelf_eq : (MvPolynomial.X (cspVar (scope i) (τ i)) - 1) * tightScopePoly scope τ =
      (MvPolynomial.X (cspVar (scope i) (τ i)) - (if true then 1 else 0)) *
        signedProd (pref ++ (cspVar (scope i) (τ i), true) :: suf) := by
    dsimp only [tightScopePoly]; rw [← hsplit]; simp
  let cSelf : ℚ := ((τ i).val : ℚ)
  let eSelfScaled := eSelf.state.extMulEqByRat eSelf.pos_lt eSelf.neg_lt eSelf.pos_eq eSelf.neg_eq cSelf
  let restVals := (List.finRange p).filter fun ℓ => decide (ℓ ≠ τ i)
  have hmut_gen : ∀ (Scur : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
      (ls : List (Fin p)), (∀ ℓ ∈ ls, ℓ ≠ τ i) →
      { out : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d × List Nat × List Nat //
        Scur.steps.length ≤ out.1.steps.length ∧
        out.1.steps.length ≤ Scur.steps.length + ls.length * (2 * r + 8) ∧
        out.1.totalSize ≤ Scur.totalSize +
          ls.length * (2 * r * (3 ^ r * 4 + 1) + 4 * 3 ^ r + 54) ∧
        (∀ k < Scur.steps.length, out.1.line k = Scur.line k) ∧
        out.2.1.length = ls.length ∧
        out.2.2.length = ls.length ∧
        (∀ idx ∈ out.2.1, idx < out.1.steps.length) ∧
        (∀ idx ∈ out.2.2, idx < out.1.steps.length) ∧
        (out.2.1.map out.1.line = ls.map fun ℓ =>
          (ℓ.val : ℚ) • (MvPolynomial.X (cspVar (scope i) ℓ) * tightScopePoly scope τ)) ∧
        (out.2.2.map out.1.line = ls.map fun ℓ =>
          -((ℓ.val : ℚ) • (MvPolynomial.X (cspVar (scope i) ℓ) * tightScopePoly scope τ))) } := by
    intro Scur ls
    induction ls generalizing Scur with
    | nil =>
        intro _
        refine ⟨(Scur, [], []), le_refl _, by simp, by simp, fun _ _ => rfl, rfl, rfl,
          (fun _ h => nomatch h), (fun _ h => nomatch h), rfl, rfl⟩
    | cons ℓ rest ih =>
        intro hls
        have hne : ℓ ≠ τ i := hls ℓ List.mem_cons_self
        let eM := fpMutex_ls2 Scur (by omega : 2 ≤ d) (scope i) hne
        have hdeg_m : polyDeg ((MvPolynomial.X (cspVar (scope i) ℓ) : MvPolynomial (Fin (n * p)) ℚ) *
            MvPolynomial.X (cspVar (scope i) (τ i))) + (pref ++ suf).length ≤ d := by
          have hm := polyDeg_mul_le (MvPolynomial.X (cspVar (scope i) ℓ) :
              MvPolynomial (Fin (n * p)) ℚ) (MvPolynomial.X (cspVar (scope i) (τ i)))
          have h1 := polyDeg_X_le (R := ℚ) (cspVar (scope i) ℓ)
          have h2 := polyDeg_X_le (R := ℚ) (cspVar (scope i) (τ i))
          omega
        let eP := eM.state.extMulEqBySignedList eM.pos_lt eM.neg_lt eM.pos_eq eM.neg_eq
          (pref ++ suf) hdeg_m
        have heP_eq : MvPolynomial.X (cspVar (scope i) ℓ) *
            MvPolynomial.X (cspVar (scope i) (τ i)) * signedProd (pref ++ suf) =
            MvPolynomial.X (cspVar (scope i) ℓ) * tightScopePoly scope τ := by
          dsimp only [tightScopePoly]
          rw [hsplit]
          change _ = MvPolynomial.X (cspVar (scope i) ℓ) *
            signedProd (pref ++ (cspVar (scope i) (τ i), true) :: suf)
          rw [signedProd_append, signedProd_append]
          change _ * (signedProd pref * signedProd suf) =
            _ * (signedProd pref * (signedFactor (cspVar (scope i) (τ i), true) * signedProd suf))
          dsimp only [signedFactor]
          simp only [↓reduceIte]
          ring
        let eSc := eP.state.extMulEqByRat eP.pos_lt eP.neg_lt
          (eP.pos_eq.trans heP_eq) (eP.neg_eq.trans (congrArg Neg.neg heP_eq)) (ℓ.val : ℚ)
        let rR := ih eSc.state (fun ℓ' hℓ' => hls ℓ' (List.mem_cons_of_mem ℓ hℓ'))
        obtain ⟨hlenR, hstR, hszR, hpresR, hlRa, hlRb, hidRa, hidRb, hmRa, hmRb⟩ := rR.property
        have hXX_sz : polyTermSize (MvPolynomial.X (cspVar (scope i) ℓ) *
            MvPolynomial.X (cspVar (scope i) (τ i))) ≤ 4 := polyTermSize_X_mul_X_le _ _
        have heP_sz : eP.state.totalSize ≤ eM.state.totalSize + 2 * r * (3 ^ r * 4 + 1) := by
          have h := eP.size_le
          have hpow : 3 ^ ((pref ++ suf).length + 1) ≤ 3 ^ r :=
            Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
          have hm1 := Nat.mul_le_mul hpow hXX_sz
          have hm2 := Nat.mul_le_mul (by omega : 2 * (pref ++ suf).length ≤ 2 * r)
            (Nat.add_le_add_right hm1 1)
          omega
        have heSc_sz : eSc.state.totalSize ≤ eP.state.totalSize + (4 * 3 ^ r + 2) := by
          have h := eSc.size_le
          have hline_sz : polyTermSize (MvPolynomial.X (cspVar (scope i) ℓ) *
              tightScopePoly scope τ) ≤ 2 * 3 ^ r := by
            have hm := polyTermSize_mul_le (MvPolynomial.X (cspVar (scope i) ℓ)) (tightScopePoly scope τ)
            have hx := polyTermSize_X_le (cspVar (scope i) ℓ)
            have ht : polyTermSize (tightScopePoly scope τ) ≤ 3 ^ r := by
              simpa [tightScopePoly, tightScopeList] using
                polyTermSize_signedProd_le (tightScopeList scope τ)
            nlinarith
          omega
        refine ⟨(rR.1.1, eSc.idxPos :: rR.1.2.1, eSc.idxNeg :: rR.1.2.2),
          le_trans (le_trans eM.len_le (le_trans eP.len_le eSc.len_le)) hlenR,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only
          have h1 := eM.steps_le; have h2 := eP.steps_le; have h3 := eSc.steps_le
          have hmul : (rest.length + 1) * (2 * r + 8) = rest.length * (2 * r + 8) + (2 * r + 8) := by ring
          rw [List.length_cons]
          omega
        · dsimp only
          have h1 := eM.size_le
          have hmul : (rest.length + 1) * (2 * r * (3 ^ r * 4 + 1) + 4 * 3 ^ r + 54) =
              rest.length * (2 * r * (3 ^ r * 4 + 1) + 4 * 3 ^ r + 54) +
                (2 * r * (3 ^ r * 4 + 1) + 4 * 3 ^ r + 54) := by ring
          rw [List.length_cons]
          omega
        · intro k hk
          exact (hpresR k (lt_of_lt_of_le hk (le_trans eM.len_le (le_trans eP.len_le eSc.len_le)))).trans
            ((eSc.preserves k (lt_of_lt_of_le hk (le_trans eM.len_le eP.len_le))).trans
              ((eP.preserves k (lt_of_lt_of_le hk eM.len_le)).trans (eM.preserves k hk)))
        · simp [hlRa]
        · simp [hlRb]
        · intro idx hidx
          rcases List.mem_cons.mp hidx with rfl | hm
          · exact lt_of_lt_of_le eSc.pos_lt hlenR
          · exact hidRa idx hm
        · intro idx hidx
          rcases List.mem_cons.mp hidx with rfl | hm
          · exact lt_of_lt_of_le eSc.neg_lt hlenR
          · exact hidRb idx hm
        · simp only [List.map_cons, hpresR eSc.idxPos eSc.pos_lt, eSc.pos_eq, hmRa]
        · simp only [List.map_cons, hpresR eSc.idxNeg eSc.neg_lt, eSc.neg_eq, hmRb]
  let rMut := hmut_gen eSelfScaled.state restVals (fun ℓ hℓ => of_decide_eq_true (List.mem_filter.mp hℓ).2)
  have heSelf_r : (pref ++ suf).length * 2 + 2 = 2 * (pref ++ suf).length + 2 := by ring
  have heSelf_sz_r : 2 * (pref ++ suf).length * (3 ^ ((pref ++ suf).length + 1) * 6 + 1) + 14 ≤
      2 * (pref ++ suf).length * (3 ^ r * 6 + 1) + 14 := by
    have hpow : 3 ^ ((pref ++ suf).length + 1) ≤ 3 ^ r :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
    have hmul : 2 * (pref ++ suf).length * (3 ^ ((pref ++ suf).length + 1) * 6 + 1) ≤
        2 * (pref ++ suf).length * (3 ^ r * 6 + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right 6 hpow) 1)
    omega
  exact buildTightCoordFin r scope τ i pref suf hrem_len
    (eSelf.cast rfl (by omega) heSelf_sz_r) heSelf_eq eSelfScaled restVals rfl rMut

private noncomputable def buildTightCoordList {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
    (r : Nat) (scope : Fin r → Fin n) (τ : Fin r → Fin p)
    (hd : max 2 (r + 1) ≤ d) (is : List (Fin r)) :
    { out : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d × List Nat × List Nat //
      S.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤ S.steps.length + is.length * (4 * r * p + 12 * p + 10) ∧
      out.1.totalSize ≤ S.totalSize + is.length * (p ^ 2 * (90 * r * 3 ^ r + 200)) ∧
      (∀ k < S.steps.length, out.1.line k = S.line k) ∧
      out.2.1.length = is.length ∧
      out.2.2.length = is.length ∧
      (∀ idx ∈ out.2.1, idx < out.1.steps.length) ∧
      (∀ idx ∈ out.2.2, idx < out.1.steps.length) ∧
      (out.2.1.map out.1.line = is.map fun i =>
        (fpXVal (scope i) - MvPolynomial.C ((τ i).val : ℚ)) * tightScopePoly scope τ) ∧
      (out.2.2.map out.1.line = is.map fun i =>
        -((fpXVal (scope i) - MvPolynomial.C ((τ i).val : ℚ)) * tightScopePoly scope τ)) } := by
  induction is generalizing S with
  | nil =>
      refine ⟨(S, [], []), le_refl _, by simp, by simp, fun _ _ => rfl, rfl, rfl,
        (fun _ h => nomatch h), (fun _ h => nomatch h), rfl, rfl⟩
  | cons i rest ih =>
      let e1 := buildTightCoordEvalZero S r scope τ i hd
      let r2 := ih e1.state
      obtain ⟨hlen2, hst2, hsz2, hpres2, hl2a, hl2b, hid2a, hid2b, hm2a, hm2b⟩ := r2.property
      refine ⟨(r2.1.1, e1.idxPos :: r2.1.2.1, e1.idxNeg :: r2.1.2.2),
        le_trans e1.len_le hlen2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; have h := e1.steps_le
        have hm : rest.length * (4 * r * p + 12 * p + 10) + (4 * r * p + 12 * p + 10) =
            (rest.length + 1) * (4 * r * p + 12 * p + 10) := by ring
        rw [List.length_cons]; omega
      · dsimp only; have h := e1.size_le
        have hm : rest.length * (p ^ 2 * (90 * r * 3 ^ r + 200)) + p ^ 2 * (90 * r * 3 ^ r + 200) =
            (rest.length + 1) * (p ^ 2 * (90 * r * 3 ^ r + 200)) := by ring
        rw [List.length_cons]; omega
      · intro k hk; exact (hpres2 k (lt_of_lt_of_le hk e1.len_le)).trans (e1.preserves k hk)
      · simp [hl2a]
      · simp [hl2b]
      · intro idx hidx
        rcases List.mem_cons.mp hidx with rfl | hm
        · exact lt_of_lt_of_le e1.pos_lt hlen2
        · exact hid2a idx hm
      · intro idx hidx
        rcases List.mem_cons.mp hidx with rfl | hm
        · exact lt_of_lt_of_le e1.neg_lt hlen2
        · exact hid2b idx hm
      · simp only [List.map_cons, hpres2 e1.idxPos e1.pos_lt, e1.pos_eq, hm2a]
      · simp only [List.map_cons, hpres2 e1.idxNeg e1.neg_lt, e1.neg_eq, hm2b]

private theorem tightSumCoord_alg_eq {r n p : Nat} (scope : Fin r → Fin n) (τ : Fin r → Fin p) :
    ((List.finRange r).map fun i =>
      (fpXVal (scope i) - MvPolynomial.C ((τ i).val : ℚ)) * tightScopePoly scope τ).sum =
    (((List.finRange r).map fun i => fpXVal (scope i)).sum -
      MvPolynomial.C (finSumNat τ : ℚ)) * tightScopePoly scope τ := by
  dsimp only [finSumNat]
  induction (List.finRange r) with
  | nil => simp
  | cons i rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, map_add, ih]
      ring

private theorem lem7_tight_sz_arith (r p S0 S1 S2 B : Nat)
    (hp : 1 ≤ p) (hB : B ≤ (2 * p + 1) * 3 ^ r)
    (h1 : S1 ≤ S0 + r * (p ^ 2 * (90 * r * 3 ^ r + 200)))
    (h2 : S2 ≤ S1 + 2 * ((r + 2) * (r * B + 2))) :
    S2 ≤ S0 + p ^ 2 * (110 * (r + 1) ^ 2 * 3 ^ r + 210 * r + 16) := by
  have h3r : 1 ≤ 3 ^ r := Nat.pow_pos (by decide : 0 < 3)
  have hp2 : 1 ≤ p ^ 2 := Nat.pow_pos hp
  have hp_le : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right p hp
  have h1_le : r * (p ^ 2 * (90 * r * 3 ^ r + 200)) ≤
      p ^ 2 * (90 * (r + 1) ^ 2 * 3 ^ r + 200 * r) := by
    have hr1 : r ≤ r + 1 := Nat.le_succ r
    have hrr : r * r ≤ (r + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hr1 hr1
    have hm := Nat.mul_le_mul_right (3 ^ r) hrr
    have hring : r * (p ^ 2 * (90 * r * 3 ^ r + 200)) =
        p ^ 2 * (90 * (r * r * 3 ^ r) + 200 * r) := by ring
    have hring2 : p ^ 2 * (90 * (r + 1) ^ 2 * 3 ^ r + 200 * r) =
        p ^ 2 * (90 * ((r + 1) ^ 2 * 3 ^ r) + 200 * r) := by ring
    have hle_in : 90 * (r * r * 3 ^ r) + 200 * r ≤ 90 * ((r + 1) ^ 2 * 3 ^ r) + 200 * r := by
      nlinarith
    rw [hring, hring2]
    exact Nat.mul_le_mul_left (p ^ 2) hle_in
  have h2_le : 2 * ((r + 2) * (r * B + 2)) ≤ p ^ 2 * (20 * (r + 1) ^ 2 * 3 ^ r + 16) := by
    have hB' : B ≤ 3 * p * 3 ^ r := by nlinarith
    have hrB : r * B + 2 ≤ 3 * p * (r + 1) * 3 ^ r + 2 * p := by
      have hm := Nat.mul_le_mul (by omega : r ≤ r + 1) hB'
      have hring : (r + 1) * (3 * p * 3 ^ r) = 3 * p * (r + 1) * 3 ^ r := by ring
      omega
    have h2' : r + 2 ≤ 2 * (r + 1) := by omega
    have hm1 := Nat.mul_le_mul h2' hrB
    have heq : 2 * (2 * (r + 1) * (3 * p * (r + 1) * 3 ^ r + 2 * p)) =
        p * (12 * ((r + 1) ^ 2 * 3 ^ r) + 8 * (r + 1)) := by ring
    have hr8 : 8 * (r + 1) ≤ 8 * (r + 1) ^ 2 * 3 ^ r := by
      have h1_le' : r + 1 ≤ (r + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
      have hm := Nat.mul_le_mul h1_le' h3r
      nlinarith
    have hp_m : p * (12 * ((r + 1) ^ 2 * 3 ^ r) + 8 * (r + 1)) ≤
        p * (20 * (r + 1) ^ 2 * 3 ^ r) :=
      Nat.mul_le_mul_left p (by nlinarith)
    have hpp : p * (20 * (r + 1) ^ 2 * 3 ^ r) ≤ p ^ 2 * (20 * (r + 1) ^ 2 * 3 ^ r + 16) :=
      le_trans (Nat.mul_le_mul_right _ hp_le) (Nat.mul_le_mul_left (p ^ 2) (by omega))
    omega
  have hsum : p ^ 2 * (90 * (r + 1) ^ 2 * 3 ^ r + 200 * r) +
      p ^ 2 * (20 * (r + 1) ^ 2 * 3 ^ r + 16) =
      p ^ 2 * (110 * (r + 1) ^ 2 * 3 ^ r + 200 * r + 16) := by ring
  have h210 : p ^ 2 * (110 * (r + 1) ^ 2 * 3 ^ r + 200 * r + 16) ≤
      p ^ 2 * (110 * (r + 1) ^ 2 * 3 ^ r + 210 * r + 16) :=
    Nat.mul_le_mul_left (p ^ 2) (by omega)
  omega

/-- **Tightened Atserias15 Lemma 7' (`atserias15_lemma_7_tight`):**
for any constraint `con` and tuple `τ`, derives
`(fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) * tightPoly con τ = 0` in polynomial steps
and size `poly(con.rel.arity, p, 3^r)` at degree `≤ max 2 (con.rel.arity + 1)`. -/
noncomputable def atserias15_lemma_7_tight {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
    (con : CSPConstraint (linTemplate p w) n) (τ : Fin con.rel.arity → Fin p)
    (hd : max 2 (con.rel.arity + 1) ≤ d) :
    SemiAlgEqExt S
      ((fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) * tightPoly con τ)
      (4 * con.rel.arity ^ 2 * p + 12 * con.rel.arity * p + 12 * con.rel.arity + 4)
      (p ^ 2 * (110 * (con.rel.arity + 1) ^ 2 * 3 ^ con.rel.arity + 210 * con.rel.arity + 16)) := by
  let r := con.rel.arity
  let rC := buildTightCoordList S r con.scope τ hd (List.finRange r)
  obtain ⟨hlen1, hst1, hsz1, hpres1, hl1a, hl1b, hid1a, hid1b, hm1a, hm1b⟩ := rC.property
  let S1 := rC.1.1
  let posIdxs := rC.1.2.1
  let negIdxs := rC.1.2.2
  let B := (2 * p + 1) * 3 ^ r
  have hT_sz : polyTermSize (tightScopePoly con.scope τ) ≤ 3 ^ r := by
    simpa [tightScopePoly, tightScopeList] using polyTermSize_signedProd_le (tightScopeList con.scope τ)
  have hline_sz : ∀ i : Fin r,
      polyTermSize ((fpXVal (con.scope i) - MvPolynomial.C ((τ i).val : ℚ)) *
        tightScopePoly con.scope τ) ≤ B := fun i => by
    have hm := polyTermSize_mul_le (fpXVal (con.scope i) - MvPolynomial.C ((τ i).val : ℚ))
      (tightScopePoly con.scope τ)
    have hsub := polyTermSize_sub_le (fpXVal (con.scope i) : MvPolynomial (Fin (n * p)) ℚ)
      (MvPolynomial.C ((τ i).val : ℚ))
    have hx : polyTermSize (fpXVal (con.scope i) : MvPolynomial (Fin (n * p)) ℚ) ≤ 2 * p := by
      dsimp only [fpXVal]
      refine le_trans (polyTermSize_list_sum_le _) ?_
      have hgo : ∀ ls : List (Fin p),
          ((ls.map fun ℓ => (ℓ.val : ℚ) • MvPolynomial.X (cspVar (con.scope i) ℓ)).map
            polyTermSize).sum ≤ 2 * ls.length := by
        intro ls; induction ls with
        | nil => simp
        | cons ℓ rest ihl =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1 := le_trans (polyTermSize_smul_le (ℓ.val : ℚ)
              (MvPolynomial.X (cspVar (con.scope i) ℓ))) (polyTermSize_X_le (cspVar (con.scope i) ℓ))
            omega
      simpa using hgo (List.finRange p)
    have hC := polyTermSize_C_le (N := n * p) ((τ i).val : ℚ)
    exact le_trans hm (Nat.mul_le_mul (by omega) hT_sz)
  have hB_pos : ∀ idx ∈ posIdxs, polyTermSize (S1.line idx) ≤ B := fun idx hidx => by
    have hmem : S1.line idx ∈ posIdxs.map S1.line := List.mem_map.mpr ⟨idx, hidx, rfl⟩
    rw [hm1a] at hmem
    obtain ⟨i, _, hi_eq⟩ := List.mem_map.mp hmem
    rw [← hi_eq]
    exact hline_sz i
  have hB_neg : ∀ idx ∈ negIdxs, polyTermSize (S1.line idx) ≤ B := fun idx hidx => by
    have hmem : S1.line idx ∈ negIdxs.map S1.line := List.mem_map.mpr ⟨idx, hidx, rfl⟩
    rw [hm1b] at hmem
    obtain ⟨i, _, hi_eq⟩ := List.mem_map.mp hmem
    rw [← hi_eq, polyTermSize_neg]
    exact hline_sz i
  have hsumP : (posIdxs.map S1.line).sum =
      (fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) * tightPoly con τ := by
    rw [hm1a]
    exact tightSumCoord_alg_eq con.scope τ
  have hsumN : (negIdxs.map S1.line).sum =
      -((fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) * tightPoly con τ) := by
    have hneg_l : ((List.finRange r).map fun i =>
          -((fpXVal (con.scope i) - MvPolynomial.C ((τ i).val : ℚ)) * tightScopePoly con.scope τ)).sum =
        -((List.finRange r).map fun i =>
          (fpXVal (con.scope i) - MvPolynomial.C ((τ i).val : ℚ)) * tightScopePoly con.scope τ).sum := by
      clear hsumP
      induction (List.finRange r) with
      | nil => simp
      | cons i rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hm1b, hneg_l, tightSumCoord_alg_eq con.scope τ]
    rfl
  let eAdd := S1.extSumEqIdxs posIdxs negIdxs hid1a hid1b B hB_pos hB_neg _ hsumP hsumN
  have hlenP : posIdxs.length = r := by rw [hl1a, List.length_finRange]
  have hlenN : negIdxs.length = r := by rw [hl1b, List.length_finRange]
  have hp_pos : 1 ≤ p := by
    rcases List.mem_flatMap.mp con.rel_mem with ⟨_, _, hR⟩
    obtain ⟨rhs, _, _⟩ := List.mem_map.mp hR
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) rhs.isLt
  have hst_tot : eAdd.state.steps.length ≤
      S.steps.length + (4 * r ^ 2 * p + 12 * r * p + 12 * r + 4) := by
    have h1 : S1.steps.length ≤ S.steps.length + r * (4 * r * p + 12 * p + 10) := by
      refine le_trans hst1 ?_; rw [List.length_finRange]
    have h2 : eAdd.state.steps.length ≤ S1.steps.length + (r + r + 4) := by
      refine le_trans eAdd.steps_le ?_; rw [hlenP, hlenN]
    have hring : r * (4 * r * p + 12 * p + 10) = 4 * r ^ 2 * p + 12 * r * p + 10 * r := by ring
    omega
  have hsz_tot : eAdd.state.totalSize ≤
      S.totalSize + p ^ 2 * (110 * (r + 1) ^ 2 * 3 ^ r + 210 * r + 16) := by
    have h1 : S1.totalSize ≤ S.totalSize + r * (p ^ 2 * (90 * r * 3 ^ r + 200)) := by
      refine le_trans hsz1 ?_; rw [List.length_finRange]
    have h2 : eAdd.state.totalSize ≤ S1.totalSize + 2 * ((r + 2) * (r * B + 2)) := by
      refine le_trans eAdd.size_le ?_; rw [hlenP, hlenN]; omega
    exact lem7_tight_sz_arith r p S.totalSize S1.totalSize eAdd.state.totalSize B
      hp_pos (le_refl B) h1 h2
  exact
    { state := eAdd.state
      idxPos := eAdd.idxPos
      idxNeg := eAdd.idxNeg
      pos_lt := eAdd.pos_lt
      neg_lt := eAdd.neg_lt
      pos_eq := eAdd.pos_eq
      neg_eq := eAdd.neg_eq
      len_le := le_trans hlen1 eAdd.len_le
      steps_le := hst_tot
      size_le := hsz_tot
      preserves := fun k hk => (eAdd.preserves k (lt_of_lt_of_le hk hlen1)).trans (hpres1 k hk) }

-- Step helper for `buildMzCoordMinusTight` (split to eliminate nested `letToHave`).
private noncomputable def buildMzCoordStepFin {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    {S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d}
    (v : Fin n) (a : Fin p) (ℓ : Fin p) (rest : List (Fin p))
    (eTail : SemiAlgEqExt S
      (MvPolynomial.X (cspVar v a) * signedProd (rest.map fun ℓ' => (cspVar v ℓ', false)) -
        MvPolynomial.X (cspVar v a))
      (rest.length * (2 * rest.length + 12) + 2)
      (rest.length * (2 * rest.length * (3 ^ rest.length * 4 + 1) + 4 * 3 ^ rest.length + 120) + 4))
    (eM : SemiAlgEqExt eTail.state (MvPolynomial.X (cspVar v a) * MvPolynomial.X (cspVar v ℓ)) 8 48)
    (eP : SemiAlgEqExt eM.state
      (MvPolynomial.X (cspVar v a) * MvPolynomial.X (cspVar v ℓ) *
        signedProd (rest.map fun ℓ' => (cspVar v ℓ', false)))
      (2 * (rest.map fun ℓ' => (cspVar v ℓ', false)).length)
      (2 * (rest.map fun ℓ' => (cspVar v ℓ', false)).length *
        (3 ^ ((rest.map fun ℓ' => (cspVar v ℓ', false)).length + 1) *
          polyTermSize (MvPolynomial.X (cspVar v a) * MvPolynomial.X (cspVar v ℓ)) + 1))) :
    SemiAlgEqExt S
      (MvPolynomial.X (cspVar v a) * signedProd ((ℓ :: rest).map fun ℓ' => (cspVar v ℓ', false)) -
        MvPolynomial.X (cspVar v a))
      ((ℓ :: rest).length * (2 * (ℓ :: rest).length + 12) + 2)
      ((ℓ :: rest).length * (2 * (ℓ :: rest).length *
        (3 ^ (ℓ :: rest).length * 4 + 1) + 4 * 3 ^ (ℓ :: rest).length + 120) + 4) := by
  let restB := rest.map fun ℓ' => (cspVar v ℓ', false)
  have eTailP_lt : eTail.idxPos < eP.state.steps.length :=
    lt_of_lt_of_le eTail.pos_lt (le_trans eM.len_le eP.len_le)
  have eTailN_lt : eTail.idxNeg < eP.state.steps.length :=
    lt_of_lt_of_le eTail.neg_lt (le_trans eM.len_le eP.len_le)
  let eAddP := eP.state.extAdd eTailP_lt eP.neg_lt
  let eAddN := eAddP.state.extAdd (lt_of_lt_of_le eTailN_lt eAddP.len_le)
    (lt_of_lt_of_le eP.pos_lt eAddP.len_le)
  have halg : (MvPolynomial.X (cspVar v a) * signedProd restB - MvPolynomial.X (cspVar v a)) +
      -(MvPolynomial.X (cspVar v a) * MvPolynomial.X (cspVar v ℓ) * signedProd restB) =
      MvPolynomial.X (cspVar v a) *
        signedProd ((ℓ :: rest).map fun ℓ' => (cspVar v ℓ', false)) -
      MvPolynomial.X (cspVar v a) := by
    simp only [List.map_cons, signedProd, List.prod_cons, signedFactor, Bool.false_eq_true, ↓reduceIte]
    ring
  have heP_eq : eAddP.state.line eAddP.idx =
      MvPolynomial.X (cspVar v a) *
        signedProd ((ℓ :: rest).map fun ℓ' => (cspVar v ℓ', false)) -
      MvPolynomial.X (cspVar v a) := by
    rw [eAddP.line_eq, eP.preserves eTail.idxPos (lt_of_lt_of_le eTail.pos_lt eM.len_le),
      eM.preserves eTail.idxPos eTail.pos_lt, eTail.pos_eq, eP.neg_eq]
    exact halg
  have heN_eq : eAddN.state.line eAddN.idx =
      -(MvPolynomial.X (cspVar v a) *
        signedProd ((ℓ :: rest).map fun ℓ' => (cspVar v ℓ', false)) -
        MvPolynomial.X (cspVar v a)) := by
    rw [eAddN.line_eq, eAddP.preserves eTail.idxNeg eTailN_lt,
      eP.preserves eTail.idxNeg (lt_of_lt_of_le eTail.neg_lt eM.len_le),
      eM.preserves eTail.idxNeg eTail.neg_lt, eTail.neg_eq,
      eAddP.preserves eP.idxPos eP.pos_lt, eP.pos_eq, ← halg]
    ring
  have hT_sz : polyTermSize (MvPolynomial.X (cspVar v a) *
      signedProd ((ℓ :: rest).map fun ℓ' => (cspVar v ℓ', false)) -
      MvPolynomial.X (cspVar v a)) ≤ 2 * 3 ^ (rest.length + 1) + 2 := by
    have hsub := polyTermSize_sub_le (MvPolynomial.X (cspVar v a) *
        signedProd ((ℓ :: rest).map fun ℓ' => (cspVar v ℓ', false)))
      (MvPolynomial.X (cspVar v a))
    have hm := polyTermSize_mul_le (MvPolynomial.X (cspVar v a) :
        MvPolynomial (Fin (n * p)) ℚ) (signedProd ((ℓ :: rest).map fun ℓ' => (cspVar v ℓ', false)))
    have hx := polyTermSize_X_le (cspVar v a)
    have hs := polyTermSize_signedProd_le ((ℓ :: rest).map fun ℓ' => (cspVar v ℓ', false))
    simp only [List.length_map, List.length_cons] at hs
    nlinarith
  have hst_tot : eAddN.state.steps.length ≤
      S.steps.length + ((ℓ :: rest).length * (2 * (ℓ :: rest).length + 12) + 2) := by
    have h1 := eTail.steps_le; have h2 := eM.steps_le
    have h3 : eP.state.steps.length ≤ eM.state.steps.length + 2 * rest.length := by
      refine le_trans eP.steps_le ?_; simp only [List.length_map]; exact le_refl _
    have h4 := eAddP.steps_le; have h5 := eAddN.steps_le
    have hmul : (rest.length + 1) * (2 * (rest.length + 1) + 12) + 2 =
        (rest.length * (2 * rest.length + 12) + 2) + (4 * rest.length + 14) := by ring
    simp only [List.length_cons]
    omega
  have hsz_tot : eAddN.state.totalSize ≤
      S.totalSize + ((ℓ :: rest).length * (2 * (ℓ :: rest).length *
        (3 ^ (ℓ :: rest).length * 4 + 1) + 4 * 3 ^ (ℓ :: rest).length + 120) + 4) := by
    have h3r : 1 ≤ 3 ^ (rest.length + 1) := Nat.pow_pos (by decide : 0 < 3)
    have hpow_r : 3 ^ rest.length ≤ 3 ^ (rest.length + 1) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 3) (Nat.le_succ _)
    have h1 := eTail.size_le
    have h2 := eM.size_le
    have h3 : eP.state.totalSize ≤ eM.state.totalSize +
        2 * rest.length * (3 ^ (rest.length + 1) * 4 + 1) := by
      refine le_trans eP.size_le ?_
      have hrl : restB.length = rest.length := List.length_map _
      rw [hrl]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (polyTermSize_X_mul_X_le _ _)) _)) _
    have h4 : eAddP.state.totalSize ≤ eP.state.totalSize + (2 * 3 ^ (rest.length + 1) + 3) := by
      have hln : polyTermSize (eP.state.line eTail.idxPos + eP.state.line eP.idxNeg) ≤
          2 * 3 ^ (rest.length + 1) + 2 := by
        have heq_p : eP.state.line eTail.idxPos + eP.state.line eP.idxNeg =
            MvPolynomial.X (cspVar v a) *
              signedProd ((ℓ :: rest).map fun ℓ' => (cspVar v ℓ', false)) -
              MvPolynomial.X (cspVar v a) := by
          rw [eP.preserves eTail.idxPos (lt_of_lt_of_le eTail.pos_lt eM.len_le),
            eM.preserves eTail.idxPos eTail.pos_lt, eTail.pos_eq, eP.neg_eq]
          exact halg
        rw [heq_p]; exact hT_sz
      have ha := eAddP.size_le
      omega
    have h5 : eAddN.state.totalSize ≤ eAddP.state.totalSize + (2 * 3 ^ (rest.length + 1) + 3) := by
      have hln : polyTermSize (eAddP.state.line eTail.idxNeg + eAddP.state.line eP.idxPos) ≤
          2 * 3 ^ (rest.length + 1) + 2 := by
        have heq_n : eAddP.state.line eTail.idxNeg + eAddP.state.line eP.idxPos =
            -(MvPolynomial.X (cspVar v a) *
              signedProd ((ℓ :: rest).map fun ℓ' => (cspVar v ℓ', false)) -
              MvPolynomial.X (cspVar v a)) := by
          rw [eAddP.preserves eTail.idxNeg eTailN_lt,
            eP.preserves eTail.idxNeg (lt_of_lt_of_le eTail.neg_lt eM.len_le),
            eM.preserves eTail.idxNeg eTail.neg_lt, eTail.neg_eq,
            eAddP.preserves eP.idxPos eP.pos_lt, eP.pos_eq, ← halg]
          ring
        rw [heq_n, polyTermSize_neg]; exact hT_sz
      have ha := eAddN.size_le
      omega
    have hprev_grow : rest.length * (2 * rest.length * (3 ^ rest.length * 4 + 1) +
        4 * 3 ^ rest.length + 120) ≤
        rest.length * (2 * (rest.length + 1) * (3 ^ (rest.length + 1) * 4 + 1) +
          4 * 3 ^ (rest.length + 1) + 120) := by
      refine Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add ?_ ?_) (le_refl _))
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_succ _))
          (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hpow_r) _)
      · exact Nat.mul_le_mul_left 4 hpow_r
    have hstep_le : 48 + 2 * rest.length * (3 ^ (rest.length + 1) * 4 + 1) +
        (2 * 3 ^ (rest.length + 1) + 3) + (2 * 3 ^ (rest.length + 1) + 3) ≤
        2 * (rest.length + 1) * (3 ^ (rest.length + 1) * 4 + 1) +
          4 * 3 ^ (rest.length + 1) + 120 := by
      have hm : 2 * rest.length * (3 ^ (rest.length + 1) * 4 + 1) ≤
          2 * (rest.length + 1) * (3 ^ (rest.length + 1) * 4 + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_succ _))
      omega
    have hdist : (rest.length + 1) * (2 * (rest.length + 1) * (3 ^ (rest.length + 1) * 4 + 1) +
          4 * 3 ^ (rest.length + 1) + 120) =
        rest.length * (2 * (rest.length + 1) * (3 ^ (rest.length + 1) * 4 + 1) +
          4 * 3 ^ (rest.length + 1) + 120) +
        (2 * (rest.length + 1) * (3 ^ (rest.length + 1) * 4 + 1) +
          4 * 3 ^ (rest.length + 1) + 120) := by ring
    simp only [List.length_cons]
    omega
  exact
    { state := eAddN.state
      idxPos := eAddP.idx
      idxNeg := eAddN.idx
      pos_lt := lt_of_lt_of_le eAddP.idx_lt eAddN.len_le
      neg_lt := eAddN.idx_lt
      pos_eq := (eAddN.preserves eAddP.idx eAddP.idx_lt).trans heP_eq
      neg_eq := heN_eq
      len_le := le_trans eTail.len_le (le_trans eM.len_le
        (le_trans eP.len_le (le_trans eAddP.len_le eAddN.len_le)))
      steps_le := hst_tot
      size_le := hsz_tot
      preserves := fun k hk => by
        have ha := eTail.preserves k hk
        have hb := eM.preserves k (lt_of_lt_of_le hk eTail.len_le)
        have hc := eP.preserves k (lt_of_lt_of_le hk (le_trans eTail.len_le eM.len_le))
        have hd' := eAddP.preserves k (lt_of_lt_of_le hk
          (le_trans eTail.len_le (le_trans eM.len_le eP.len_le)))
        have he' := eAddN.preserves k (lt_of_lt_of_le hk
          (le_trans eTail.len_le (le_trans eM.len_le (le_trans eP.len_le eAddP.len_le))))
        exact he'.trans (hd'.trans (hc.trans (hb.trans ha))) }

-- Mid helper for `buildMzCoordMinusTight`.
private noncomputable def buildMzCoordStepMid {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    {S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d}
    (v : Fin n) (a : Fin p) (ℓ : Fin p) (rest : List (Fin p))
    (hne : a ≠ ℓ) (hd : max 2 ((ℓ :: rest).length + 1) ≤ d)
    (eTail : SemiAlgEqExt S
      (MvPolynomial.X (cspVar v a) * signedProd (rest.map fun ℓ' => (cspVar v ℓ', false)) -
        MvPolynomial.X (cspVar v a))
      (rest.length * (2 * rest.length + 12) + 2)
      (rest.length * (2 * rest.length * (3 ^ rest.length * 4 + 1) + 4 * 3 ^ rest.length + 120) + 4)) :
    SemiAlgEqExt S
      (MvPolynomial.X (cspVar v a) * signedProd ((ℓ :: rest).map fun ℓ' => (cspVar v ℓ', false)) -
        MvPolynomial.X (cspVar v a))
      ((ℓ :: rest).length * (2 * (ℓ :: rest).length + 12) + 2)
      ((ℓ :: rest).length * (2 * (ℓ :: rest).length *
        (3 ^ (ℓ :: rest).length * 4 + 1) + 4 * 3 ^ (ℓ :: rest).length + 120) + 4) := by
  let eM := fpMutex_ls2 eTail.state (by omega : 2 ≤ d) v hne
  let restB := rest.map fun ℓ' => (cspVar v ℓ', false)
  have hdeg_m : polyDeg ((MvPolynomial.X (cspVar v a) : MvPolynomial (Fin (n * p)) ℚ) *
      MvPolynomial.X (cspVar v ℓ)) + restB.length ≤ d := by
    have hm := polyDeg_mul_le (MvPolynomial.X (cspVar v a) : MvPolynomial (Fin (n * p)) ℚ)
      (MvPolynomial.X (cspVar v ℓ))
    have h1 := polyDeg_X_le (R := ℚ) (cspVar v a)
    have h2 := polyDeg_X_le (R := ℚ) (cspVar v ℓ)
    have hrl : restB.length = rest.length := List.length_map _
    simp only [List.length_cons] at hd
    omega
  let eP := eM.state.extMulEqBySignedList eM.pos_lt eM.neg_lt eM.pos_eq eM.neg_eq restB hdeg_m
  exact buildMzCoordStepFin v a ℓ rest eTail eM eP

private noncomputable def buildMzCoordMinusTight {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
    (v : Fin n) (a : Fin p) :
    ∀ ls : List (Fin p), (∀ ℓ ∈ ls, ℓ ≠ a) → max 2 (ls.length + 1) ≤ d →
      SemiAlgEqExt S
        (MvPolynomial.X (cspVar v a) * signedProd (ls.map fun ℓ => (cspVar v ℓ, false)) -
          MvPolynomial.X (cspVar v a))
        (ls.length * (2 * ls.length + 12) + 2)
        (ls.length * (2 * ls.length * (3 ^ ls.length * 4 + 1) + 4 * 3 ^ ls.length + 120) + 4)
  | [], _, _ => by
      have hz : (MvPolynomial.X (cspVar v a) *
          signedProd (([] : List (Fin p)).map fun ℓ => (cspVar v ℓ, false)) -
          MvPolynomial.X (cspVar v a) : MvPolynomial (Fin (n * p)) ℚ) = 0 := by
        simp [signedProd]
      exact (extZeroEq S).cast hz.symm (by simp) (by simp)
  | ℓ :: rest, hls, hd =>
      buildMzCoordStepMid v a ℓ rest (hls ℓ List.mem_cons_self).symm hd
        (buildMzCoordMinusTight S v a rest (fun ℓ' h => hls ℓ' (List.mem_cons_of_mem ℓ h))
          (by simp at hd; omega))

/-- Step bound per coordinate block for `mzPoly - tightPoly` interpolation. -/
noncomputable def mzBlockSteps (k p : Nat) : Nat :=
  k * (2 * k * p + 4 * p ^ 2 + 12 * p + 12) + 4

/-- Size bound per coordinate block for `mzPoly - tightPoly` interpolation. -/
noncomputable def mzBlockSize (k p : Nat) : Nat :=
  (k + 1) ^ 2 * (p + 1) ^ 3 * 3 ^ (k * p) * 200 + 8

private def mzBlocks {n p : Nat} (xs : List (Fin n × Fin p)) : List (Fin (n * p) × Bool) :=
  xs.flatMap fun va => mzCoordList va.1 va.2

private def tightBlocks {n p : Nat} (xs : List (Fin n × Fin p)) : List (Fin (n * p) × Bool) :=
  xs.map fun va => (cspVar va.1 va.2, true)

private theorem mzBlocks_length_le {n p : Nat} (xs : List (Fin n × Fin p)) :
    (mzBlocks xs).length ≤ xs.length * p := by
  induction xs with
  | nil => simp [mzBlocks]
  | cons va rest ih =>
      have hmb : (mzBlocks (va :: rest)).length =
          (mzCoordList va.1 va.2).length + (mzBlocks rest).length := by
        dsimp only [mzBlocks]
        rw [List.flatMap_cons, List.length_append]
      have hlt_gen : ∀ (l : List (Fin p)) (a : Fin p), a ∈ l →
          (l.filter fun ℓ => decide (ℓ ≠ a)).length + 1 ≤ l.length := by
        intro l a ha
        induction l with
        | nil => cases ha
        | cons x xs ihx =>
            rw [List.filter_cons, List.length_cons]
            by_cases hx : x = a
            · subst hx
              simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact Nat.succ_le_succ (List.length_filter_le _ _)
            · have ha_xs : a ∈ xs := (List.mem_cons.mp ha).resolve_left (fun h => hx h.symm)
              simp only [hx, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
              exact Nat.succ_le_succ (ihx ha_xs)
      have hlt := hlt_gen (List.finRange p) va.2 (List.mem_finRange _)
      rw [List.length_finRange] at hlt
      have hcoord : (mzCoordList va.1 va.2).length ≤ p := by
        dsimp only [mzCoordList]
        simp only [List.length_cons, List.length_map]
        exact hlt
      rw [hmb, List.length_cons, Nat.succ_mul]
      omega

private theorem mzBlock_sz_arith (k p S0 S1 S2 S3 S4 S5 : Nat)
    (hp : 1 ≤ p)
    (h1 : S1 ≤ S0 + mzBlockSize k p)
    (h2 : S2 ≤ S1 + (p * (2 * p * (3 ^ p * 4 + 1) + 4 * 3 ^ p + 120) + 4))
    (h3 : S3 ≤ S2 + 2 * (k * p) * (3 ^ (k * p + 1) * (2 * 3 ^ p + 2) + 1))
    (h4 : S4 ≤ S3 + 2 * (2 * (2 * 3 ^ (k * p)) + 1))
    (h5 : S5 ≤ S4 + (2 * 3 ^ ((k + 1) * p) + 1) + (2 * 3 ^ ((k + 1) * p) + 1)) :
    S5 ≤ S0 + mzBlockSize (k + 1) p := by
  have h3p : 1 ≤ 3 ^ p := Nat.pow_pos (by decide : 0 < 3)
  have h3kp : 1 ≤ 3 ^ (k * p) := Nat.pow_pos (by decide : 0 < 3)
  have h3kp1 : 3 ^ (k * p) ≤ 3 ^ ((k + 1) * p) := by
    rw [Nat.succ_mul, pow_add]; exact Nat.le_mul_of_pos_right _ h3p
  have h3p1 : 3 ^ p ≤ 3 ^ ((k + 1) * p) := by
    rw [Nat.succ_mul, pow_add]; exact Nat.le_mul_of_pos_left _ h3kp
  have h3k1 : 1 ≤ 3 ^ ((k + 1) * p) := Nat.pow_pos (by decide : 0 < 3)
  have hpow_mul : 3 ^ (k * p + 1) * (2 * 3 ^ p + 2) + 1 ≤ 13 * 3 ^ ((k + 1) * p) := by
    have hsplit : 3 ^ (k * p + 1) = 3 * 3 ^ (k * p) := by rw [pow_succ']
    have hadd : 3 ^ (k * p) * 3 ^ p = 3 ^ ((k + 1) * p) := by rw [← pow_add, Nat.succ_mul]
    have hcalc : 3 ^ (k * p + 1) * (2 * 3 ^ p + 2) + 1 =
        6 * 3 ^ ((k + 1) * p) + 6 * 3 ^ (k * p) + 1 := by
      rw [hsplit]; calc 3 * 3 ^ (k * p) * (2 * 3 ^ p + 2) + 1
          = 6 * (3 ^ (k * p) * 3 ^ p) + 6 * 3 ^ (k * p) + 1 := by ring
        _ = 6 * 3 ^ ((k + 1) * p) + 6 * 3 ^ (k * p) + 1 := by rw [hadd]
    omega
  have hp3 : p ^ 2 ≤ (p + 1) ^ 3 ∧ p ≤ (p + 1) ^ 3 ∧ 8 ≤ (p + 1) ^ 3 := by
    have ha : (p + 1) ^ 3 = p ^ 3 + 3 * p ^ 2 + 3 * p + 1 := by ring
    have hb : 2 ≤ p + 1 := by omega
    have h8 : 8 ≤ (p + 1) ^ 3 := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hb 3)
    have hp2 : p ^ 2 ≤ 3 * p ^ 2 := by omega
    have hp1 : p ≤ 3 * p := by omega
    exact ⟨by omega, by omega, h8⟩
  have hA2 : p * (2 * p * (3 ^ p * 4 + 1) + 4 * 3 ^ p + 120) + 4 ≤
      40 * (p + 1) ^ 3 * 3 ^ ((k + 1) * p) := by
    have hpow_s : p * (2 * p * (3 ^ p * 4 + 1) + 4 * 3 ^ p + 120) + 4 ≤
        (8 * p ^ 2 + 2 * p ^ 2 + 4 * p + 120 * p + 4) * 3 ^ p := by
      have hmul : (8 * p ^ 2 + 2 * p ^ 2 + 4 * p + 120 * p + 4) * 3 ^ p =
          8 * p ^ 2 * 3 ^ p + 2 * p ^ 2 * 3 ^ p + 4 * p * 3 ^ p + 120 * p * 3 ^ p + 4 * 3 ^ p := by
        ring
      have h1_le : 2 * p ^ 2 ≤ 2 * p ^ 2 * 3 ^ p := Nat.le_mul_of_pos_right _ h3p
      have h2_le : 120 * p ≤ 120 * p * 3 ^ p := Nat.le_mul_of_pos_right _ h3p
      have hring : p * (2 * p * (3 ^ p * 4 + 1) + 4 * 3 ^ p + 120) + 4 =
          8 * p ^ 2 * 3 ^ p + 2 * p ^ 2 + 4 * p * 3 ^ p + 120 * p + 4 := by ring
      omega
    have hc : 8 * p ^ 2 + 2 * p ^ 2 + 4 * p + 120 * p + 4 ≤ 40 * (p + 1) ^ 3 := by
      have hpoly : 40 * (p + 1) ^ 3 = 40 * p ^ 3 + 120 * p ^ 2 + 120 * p + 40 := by ring
      have hp_2 : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right p hp
      have hp2_3 : p ^ 2 ≤ p ^ 3 := by
        rw [show p ^ 3 = p ^ 2 * p by ring]; exact Nat.le_mul_of_pos_right _ hp
      omega
    have hm := le_trans hpow_s (Nat.mul_le_mul hc h3p1)
    have heq_m : (40 * (p + 1) ^ 3) * 3 ^ ((k + 1) * p) = 40 * (p + 1) ^ 3 * 3 ^ ((k + 1) * p) := by ring
    omega
  have hA3 : 2 * (k * p) * (3 ^ (k * p + 1) * (2 * 3 ^ p + 2) + 1) ≤
      26 * k * (p + 1) ^ 3 * 3 ^ ((k + 1) * p) := by
    have hm := Nat.mul_le_mul_left (2 * (k * p)) hpow_mul
    have hring : 2 * (k * p) * (13 * 3 ^ ((k + 1) * p)) = 26 * k * p * 3 ^ ((k + 1) * p) := by
      ring
    have hm2 := Nat.mul_le_mul_right (3 ^ ((k + 1) * p)) (Nat.mul_le_mul_left (26 * k) hp3.2.1)
    rw [hring] at hm
    exact le_trans hm (by simpa only [Nat.mul_assoc] using hm2)
  have hA45 : 2 * (2 * (2 * 3 ^ (k * p)) + 1) +
      ((2 * 3 ^ ((k + 1) * p) + 1) + (2 * 3 ^ ((k + 1) * p) + 1)) ≤
      16 * (p + 1) ^ 3 * 3 ^ ((k + 1) * p) := by
    have hle1 : 2 * (2 * (2 * 3 ^ (k * p)) + 1) +
        ((2 * 3 ^ ((k + 1) * p) + 1) + (2 * 3 ^ ((k + 1) * p) + 1)) ≤ 16 * 3 ^ ((k + 1) * p) := by
      have hexp0 : 2 * (2 * (2 * 3 ^ (k * p)) + 1) = 8 * 3 ^ (k * p) + 2 := by ring
      omega
    have hm := Nat.mul_le_mul_right (3 ^ ((k + 1) * p))
      (Nat.mul_le_mul_left 16 (by omega : 1 ≤ (p + 1) ^ 3))
    rw [Nat.mul_one] at hm
    exact le_trans hle1 (by simpa only [Nat.mul_assoc] using hm)
  have hdiff : mzBlockSize k p + 40 * (p + 1) ^ 3 * 3 ^ ((k + 1) * p) +
      26 * k * (p + 1) ^ 3 * 3 ^ ((k + 1) * p) + 16 * (p + 1) ^ 3 * 3 ^ ((k + 1) * p) ≤
      mzBlockSize (k + 1) p := by
    dsimp only [mzBlockSize]
    have hm1 : (k + 1) ^ 2 * (p + 1) ^ 3 * 3 ^ (k * p) * 200 ≤
        (k + 1) ^ 2 * (p + 1) ^ 3 * 3 ^ ((k + 1) * p) * 200 :=
      Nat.mul_le_mul_right 200 (Nat.mul_le_mul_left _ h3kp1)
    have hcoeff : 200 * (k + 1) ^ 2 + (56 + 26 * k) ≤ 200 * (k + 2) ^ 2 := by
      have heq : 200 * (k + 2) ^ 2 = 200 * (k + 1) ^ 2 + 400 * k + 600 := by ring
      omega
    have hm2 := Nat.mul_le_mul_right ((p + 1) ^ 3 * 3 ^ ((k + 1) * p)) hcoeff
    have hl : (200 * (k + 1) ^ 2 + (56 + 26 * k)) * ((p + 1) ^ 3 * 3 ^ ((k + 1) * p)) =
        (k + 1) ^ 2 * (p + 1) ^ 3 * 3 ^ ((k + 1) * p) * 200 +
        40 * (p + 1) ^ 3 * 3 ^ ((k + 1) * p) +
        26 * k * (p + 1) ^ 3 * 3 ^ ((k + 1) * p) +
        16 * (p + 1) ^ 3 * 3 ^ ((k + 1) * p) := by ring
    have hr : 200 * (k + 2) ^ 2 * ((p + 1) ^ 3 * 3 ^ ((k + 1) * p)) =
        (k + 1 + 1) ^ 2 * (p + 1) ^ 3 * 3 ^ ((k + 1) * p) * 200 := by ring
    rw [hl, hr] at hm2
    omega
  omega

-- Step 2 helper for `buildMzMinusTightBlocks` (split to eliminate nested `letToHave`).
private noncomputable def mzBlockStepFin {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    {S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d}
    (hp : 1 ≤ p) (va : Fin n × Fin p) (rest : List (Fin n × Fin p))
    (_hd : max 2 ((va :: rest).length * p) ≤ d)
    (restL : List (Fin p)) (hrestL_lt : restL.length + 1 ≤ p)
    (hmz_len : (mzBlocks rest).length ≤ rest.length * p)
    (eTail : SemiAlgEqExt S (signedProd (mzBlocks rest) - signedProd (tightBlocks rest))
      (mzBlockSteps rest.length p) (mzBlockSize rest.length p))
    (eC : SemiAlgEqExt eTail.state
      (MvPolynomial.X (cspVar va.1 va.2) *
        signedProd (restL.map fun ℓ => (cspVar va.1 ℓ, false)) -
        MvPolynomial.X (cspVar va.1 va.2))
      (restL.length * (2 * restL.length + 12) + 2)
      (restL.length * (2 * restL.length * (3 ^ restL.length * 4 + 1) + 4 * 3 ^ restL.length + 120) + 4))
    (hmzC_eq : MvPolynomial.X (cspVar va.1 va.2) *
        signedProd (restL.map fun ℓ => (cspVar va.1 ℓ, false)) =
      signedProd (mzCoordList va.1 va.2))
    (eCMul : SemiAlgEqExt eC.state
      ((MvPolynomial.X (cspVar va.1 va.2) *
        signedProd (restL.map fun ℓ => (cspVar va.1 ℓ, false)) -
        MvPolynomial.X (cspVar va.1 va.2)) * signedProd (mzBlocks rest))
      (2 * (mzBlocks rest).length)
      (2 * (mzBlocks rest).length * (3 ^ ((mzBlocks rest).length + 1) *
        polyTermSize (MvPolynomial.X (cspVar va.1 va.2) *
          signedProd (restL.map fun ℓ => (cspVar va.1 ℓ, false)) -
          MvPolynomial.X (cspVar va.1 va.2)) + 1)))
    (eTMul : SemiAlgEqExt eCMul.state
      ((signedProd (mzBlocks rest) - signedProd (tightBlocks rest)) * MvPolynomial.X (cspVar va.1 va.2))
      2 (2 * (2 * polyTermSize (signedProd (mzBlocks rest) - signedProd (tightBlocks rest)) + 1))) :
    SemiAlgEqExt S (signedProd (mzBlocks (va :: rest)) - signedProd (tightBlocks (va :: rest)))
      (mzBlockSteps (va :: rest).length p) (mzBlockSize (va :: rest).length p) := by
  let v := va.1
  let a := va.2
  let mzC := MvPolynomial.X (cspVar v a) *
    signedProd (restL.map fun ℓ => (cspVar v ℓ, false))
  have heCMulP_lt : eCMul.idxPos < eTMul.state.steps.length :=
    lt_of_lt_of_le eCMul.pos_lt eTMul.len_le
  have heCMulN_lt : eCMul.idxNeg < eTMul.state.steps.length :=
    lt_of_lt_of_le eCMul.neg_lt eTMul.len_le
  let eAddP := eTMul.state.extAdd heCMulP_lt eTMul.pos_lt
  let eAddN := eAddP.state.extAdd (lt_of_lt_of_le heCMulN_lt eAddP.len_le)
    (lt_of_lt_of_le eTMul.neg_lt eAddP.len_le)
  have halg : (mzC - MvPolynomial.X (cspVar v a)) * signedProd (mzBlocks rest) +
      (signedProd (mzBlocks rest) - signedProd (tightBlocks rest)) * MvPolynomial.X (cspVar v a) =
      signedProd (mzBlocks (va :: rest)) - signedProd (tightBlocks (va :: rest)) := by
    have h1 : signedProd (mzBlocks (va :: rest)) = mzC * signedProd (mzBlocks rest) := by
      dsimp only [mzBlocks]
      rw [List.flatMap_cons, signedProd_append, ← hmzC_eq]
    have h2 : signedProd (tightBlocks (va :: rest)) =
        MvPolynomial.X (cspVar v a) * signedProd (tightBlocks rest) := by
      change signedProd ((cspVar v a, true) :: tightBlocks rest) = _
      dsimp only [signedProd]
      rw [List.map_cons, List.prod_cons]
      dsimp only [signedFactor]
      simp only [↓reduceIte]
    rw [h1, h2]
    ring
  have heAddP_eq : eAddP.state.line eAddP.idx =
      signedProd (mzBlocks (va :: rest)) - signedProd (tightBlocks (va :: rest)) := by
    rw [eAddP.line_eq, eTMul.preserves eCMul.idxPos eCMul.pos_lt, eCMul.pos_eq, eTMul.pos_eq]
    exact halg
  have heAddN_eq : eAddN.state.line eAddN.idx =
      -(signedProd (mzBlocks (va :: rest)) - signedProd (tightBlocks (va :: rest))) := by
    rw [eAddN.line_eq, eAddP.preserves eCMul.idxNeg heCMulN_lt,
      eTMul.preserves eCMul.idxNeg eCMul.neg_lt, eCMul.neg_eq,
      eAddP.preserves eTMul.idxNeg eTMul.neg_lt, eTMul.neg_eq, ← halg]
    ring
  have hst_tot : eAddN.state.steps.length ≤
      S.steps.length + mzBlockSteps (va :: rest).length p := by
    have h1 := eTail.steps_le
    have h2 : eC.state.steps.length ≤ eTail.state.steps.length + (2 * p ^ 2 + 12 * p + 2) := by
      have hc := eC.steps_le
      have hm : restL.length * (2 * restL.length + 12) ≤ p * (2 * p + 12) :=
        Nat.mul_le_mul (by omega) (by omega)
      have heq : p * (2 * p + 12) = 2 * p ^ 2 + 12 * p := by ring
      omega
    have h3 : eCMul.state.steps.length ≤ eC.state.steps.length + 2 * (rest.length * p) := by
      have hc := eCMul.steps_le
      have hm : 2 * (mzBlocks rest).length ≤ 2 * (rest.length * p) := Nat.mul_le_mul_left 2 hmz_len
      omega
    have h4 := eTMul.steps_le
    have h5 := eAddP.steps_le
    have h6 := eAddN.steps_le
    have hexp : mzBlockSteps (rest.length + 1) p =
        mzBlockSteps rest.length p + (4 * rest.length * p + 2 * p + 4 * p ^ 2 + 12 * p + 12) := by
      dsimp only [mzBlockSteps]; ring
    have h4_ge : 2 * (rest.length * p) ≤ 4 * rest.length * p := by
      have heq : 4 * rest.length * p = 2 * (2 * (rest.length * p)) := by ring
      omega
    rw [List.length_cons, hexp]
    omega
  have hsz_tot : eAddN.state.totalSize ≤ S.totalSize + mzBlockSize (va :: rest).length p := by
    have h1 := eTail.size_le
    have h2 : eC.state.totalSize ≤ eTail.state.totalSize +
        (p * (2 * p * (3 ^ p * 4 + 1) + 4 * 3 ^ p + 120) + 4) := by
      refine le_trans eC.size_le ?_
      have h3r : 3 ^ restL.length ≤ 3 ^ p := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
      have hm1 := Nat.mul_le_mul (by omega : 2 * restL.length ≤ 2 * p)
        (Nat.add_le_add_right (Nat.mul_le_mul_right 4 h3r) 1)
      have hm2 := Nat.mul_le_mul (by omega : restL.length ≤ p)
        (Nat.add_le_add_right (Nat.add_le_add hm1 (Nat.mul_le_mul_left 4 h3r)) 120)
      omega
    have hdiff_sz : polyTermSize (mzC - MvPolynomial.X (cspVar v a)) ≤ 2 * 3 ^ p + 2 := by
      have hsub := polyTermSize_sub_le mzC (MvPolynomial.X (cspVar v a))
      have hm : polyTermSize mzC ≤
          polyTermSize (MvPolynomial.X (cspVar v a) : MvPolynomial (Fin (n * p)) ℚ) *
          polyTermSize (signedProd (restL.map fun ℓ => (cspVar v ℓ, false))) :=
        polyTermSize_mul_le _ _
      have hx := polyTermSize_X_le (cspVar v a)
      have hs := polyTermSize_signedProd_le (restL.map fun ℓ => (cspVar v ℓ, false))
      have h3r : 3 ^ restL.length ≤ 3 ^ p := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
      rw [List.length_map] at hs
      have hmul := Nat.mul_le_mul hx (le_trans hs h3r)
      omega
    have h3 : eCMul.state.totalSize ≤ eC.state.totalSize +
        2 * (rest.length * p) * (3 ^ (rest.length * p + 1) * (2 * 3 ^ p + 2) + 1) := by
      refine le_trans eCMul.size_le ?_
      have hp1 : 3 ^ ((mzBlocks rest).length + 1) ≤ 3 ^ (rest.length * p + 1) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
      have hm1 := Nat.mul_le_mul hp1 hdiff_sz
      have hm2 := Nat.mul_le_mul (by omega : 2 * (mzBlocks rest).length ≤ 2 * (rest.length * p))
        (Nat.add_le_add_right hm1 1)
      exact Nat.add_le_add_left hm2 _
    have htail_poly_sz : polyTermSize (signedProd (mzBlocks rest) - signedProd (tightBlocks rest)) ≤
        2 * 3 ^ (rest.length * p) := by
      have hsub := polyTermSize_sub_le (signedProd (mzBlocks rest)) (signedProd (tightBlocks rest))
      have hs1 := polyTermSize_signedProd_le (mzBlocks rest)
      have hs2 := polyTermSize_signedProd_le (tightBlocks rest)
      have h3a : 3 ^ (mzBlocks rest).length ≤ 3 ^ (rest.length * p) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 3) hmz_len
      have h3b : 3 ^ (tightBlocks rest).length ≤ 3 ^ (rest.length * p) := by
        refine Nat.pow_le_pow_right (by decide : 1 ≤ 3) ?_
        dsimp only [tightBlocks]
        rw [List.length_map]; exact Nat.le_mul_of_pos_right _ hp
      omega
    have h4 : eTMul.state.totalSize ≤ eCMul.state.totalSize +
        2 * (2 * (2 * 3 ^ (rest.length * p)) + 1) := by
      refine le_trans eTMul.size_le ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 2
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 htail_poly_sz) 1)) _
    have hfin_sz : polyTermSize (signedProd (mzBlocks (va :: rest)) -
        signedProd (tightBlocks (va :: rest))) ≤ 2 * 3 ^ ((rest.length + 1) * p) := by
      have hsub := polyTermSize_sub_le (signedProd (mzBlocks (va :: rest)))
        (signedProd (tightBlocks (va :: rest)))
      have hs1 := polyTermSize_signedProd_le (mzBlocks (va :: rest))
      have hs2 := polyTermSize_signedProd_le (tightBlocks (va :: rest))
      have h3a : 3 ^ (mzBlocks (va :: rest)).length ≤ 3 ^ ((rest.length + 1) * p) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by simpa using mzBlocks_length_le (va :: rest))
      have h3b : 3 ^ (tightBlocks (va :: rest)).length ≤ 3 ^ ((rest.length + 1) * p) := by
        refine Nat.pow_le_pow_right (by decide : 1 ≤ 3) ?_
        dsimp only [tightBlocks]
        rw [List.length_map, List.length_cons]
        exact Nat.le_mul_of_pos_right _ hp
      omega
    have h5a : eAddP.state.totalSize ≤ eTMul.state.totalSize +
        (2 * 3 ^ ((rest.length + 1) * p) + 1) := by
      have hln : polyTermSize (eTMul.state.line eCMul.idxPos + eTMul.state.line eTMul.idxPos) ≤
          2 * 3 ^ ((rest.length + 1) * p) := by
        have heq_l : eTMul.state.line eCMul.idxPos + eTMul.state.line eTMul.idxPos =
            signedProd (mzBlocks (va :: rest)) - signedProd (tightBlocks (va :: rest)) := by
          rw [eTMul.preserves eCMul.idxPos eCMul.pos_lt, eCMul.pos_eq, eTMul.pos_eq]; exact halg
        rw [heq_l]; exact hfin_sz
      have ha := eAddP.size_le
      omega
    have h5b : eAddN.state.totalSize ≤ eAddP.state.totalSize +
        (2 * 3 ^ ((rest.length + 1) * p) + 1) := by
      have hln : polyTermSize (eAddP.state.line eCMul.idxNeg + eAddP.state.line eTMul.idxNeg) ≤
          2 * 3 ^ ((rest.length + 1) * p) := by
        have heq_l : eAddP.state.line eCMul.idxNeg + eAddP.state.line eTMul.idxNeg =
            -(signedProd (mzBlocks (va :: rest)) - signedProd (tightBlocks (va :: rest))) := by
          rw [eAddP.preserves eCMul.idxNeg heCMulN_lt,
            eTMul.preserves eCMul.idxNeg eCMul.neg_lt, eCMul.neg_eq,
            eAddP.preserves eTMul.idxNeg eTMul.neg_lt, eTMul.neg_eq, ← halg]
          ring
        rw [heq_l, polyTermSize_neg]; exact hfin_sz
      have ha := eAddN.size_le
      omega
    have h5 : eAddN.state.totalSize ≤ eTMul.state.totalSize +
        (2 * 3 ^ ((rest.length + 1) * p) + 1) + (2 * 3 ^ ((rest.length + 1) * p) + 1) := by
      omega
    rw [List.length_cons]
    exact mzBlock_sz_arith rest.length p S.totalSize eTail.state.totalSize eC.state.totalSize
      eCMul.state.totalSize eTMul.state.totalSize eAddN.state.totalSize hp h1 h2 h3 h4 h5
  exact
    { state := eAddN.state
      idxPos := eAddP.idx
      idxNeg := eAddN.idx
      pos_lt := lt_of_lt_of_le eAddP.idx_lt eAddN.len_le
      neg_lt := eAddN.idx_lt
      pos_eq := (eAddN.preserves eAddP.idx eAddP.idx_lt).trans heAddP_eq
      neg_eq := heAddN_eq
      len_le := le_trans eTail.len_le (le_trans eC.len_le
        (le_trans eCMul.len_le (le_trans eTMul.len_le (le_trans eAddP.len_le eAddN.len_le))))
      steps_le := hst_tot
      size_le := hsz_tot
      preserves := fun k hk => by
        have ha := eTail.preserves k hk
        have hb := eC.preserves k (lt_of_lt_of_le hk eTail.len_le)
        have hc := eCMul.preserves k (lt_of_lt_of_le hk (le_trans eTail.len_le eC.len_le))
        have hd' := eTMul.preserves k (lt_of_lt_of_le hk
          (le_trans eTail.len_le (le_trans eC.len_le eCMul.len_le)))
        have he' := eAddP.preserves k (lt_of_lt_of_le hk
          (le_trans eTail.len_le (le_trans eC.len_le (le_trans eCMul.len_le eTMul.len_le))))
        have hf' := eAddN.preserves k (lt_of_lt_of_le hk
          (le_trans eTail.len_le (le_trans eC.len_le
            (le_trans eCMul.len_le (le_trans eTMul.len_le eAddP.len_le)))))
        exact hf'.trans (he'.trans (hd'.trans (hc.trans (hb.trans ha)))) }

-- Step 1 helper for `buildMzMinusTightBlocks`.
private noncomputable def mzBlockStepMid {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    {S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d}
    (hp : 1 ≤ p) (va : Fin n × Fin p) (rest : List (Fin n × Fin p))
    (hd : max 2 ((va :: rest).length * p) ≤ d)
    (restL : List (Fin p)) (hrestL_ne : ∀ ℓ ∈ restL, ℓ ≠ va.2) (hrestL_lt : restL.length + 1 ≤ p)
    (hmzC_eq : MvPolynomial.X (cspVar va.1 va.2) *
        signedProd (restL.map fun ℓ => (cspVar va.1 ℓ, false)) =
      signedProd (mzCoordList va.1 va.2))
    (eTail : SemiAlgEqExt S (signedProd (mzBlocks rest) - signedProd (tightBlocks rest))
      (mzBlockSteps rest.length p) (mzBlockSize rest.length p)) :
    SemiAlgEqExt S (signedProd (mzBlocks (va :: rest)) - signedProd (tightBlocks (va :: rest)))
      (mzBlockSteps (va :: rest).length p) (mzBlockSize (va :: rest).length p) := by
  let v := va.1
  let a := va.2
  have hcord_deg : max 2 (restL.length + 1) ≤ d := by
    have h1 : 1 * p ≤ (va :: rest).length * p := by
      rw [List.length_cons]; exact Nat.mul_le_mul_right p (Nat.succ_le_succ (Nat.zero_le _))
    omega
  let eC := buildMzCoordMinusTight eTail.state v a restL hrestL_ne hcord_deg
  let mzC := MvPolynomial.X (cspVar v a) *
    signedProd (restL.map fun ℓ => (cspVar v ℓ, false))
  have hmz_len : (mzBlocks rest).length ≤ rest.length * p := mzBlocks_length_le rest
  have hcmul_deg : polyDeg (mzC - MvPolynomial.X (cspVar v a)) + (mzBlocks rest).length ≤ d := by
    have hm := polyDeg_mul_le (MvPolynomial.X (cspVar v a) : MvPolynomial (Fin (n * p)) ℚ)
      (signedProd (restL.map fun ℓ => (cspVar v ℓ, false)))
    have h1 := polyDeg_X_le (R := ℚ) (n := n * p) (cspVar v a)
    have h2 := polyDeg_signedProd_le (restL.map fun ℓ => (cspVar v ℓ, false))
    have hsub := polyDeg_sub_le mzC (MvPolynomial.X (cspVar v a))
    rw [List.length_map] at h2
    rw [List.length_cons, Nat.succ_mul] at hd
    dsimp only [mzC] at hm hsub ⊢
    omega
  let eCMul := eC.state.extMulEqBySignedList eC.pos_lt eC.neg_lt eC.pos_eq eC.neg_eq
    (mzBlocks rest) hcmul_deg
  have htmul_deg : polyDeg (signedProd (mzBlocks rest) - signedProd (tightBlocks rest)) + 1 ≤ d := by
    have h1 := polyDeg_signedProd_le (mzBlocks rest)
    have h2 := polyDeg_signedProd_le (tightBlocks rest)
    have htl : (tightBlocks rest).length = rest.length := List.length_map _
    have hrp : rest.length ≤ rest.length * p := Nat.le_mul_of_pos_right _ hp
    have hsub := polyDeg_sub_le (signedProd (mzBlocks rest)) (signedProd (tightBlocks rest))
    rw [List.length_cons, Nat.succ_mul] at hd
    omega
  let eTMul := eCMul.state.extMulEqByVar
    (lt_of_lt_of_le eTail.pos_lt (le_trans eC.len_le eCMul.len_le))
    (lt_of_lt_of_le eTail.neg_lt (le_trans eC.len_le eCMul.len_le))
    ((eCMul.preserves eTail.idxPos (lt_of_lt_of_le eTail.pos_lt eC.len_le)).trans
      ((eC.preserves eTail.idxPos eTail.pos_lt).trans eTail.pos_eq))
    ((eCMul.preserves eTail.idxNeg (lt_of_lt_of_le eTail.neg_lt eC.len_le)).trans
      ((eC.preserves eTail.idxNeg eTail.neg_lt).trans eTail.neg_eq))
    (cspVar v a) htmul_deg
  exact mzBlockStepFin hp va rest hd restL hrestL_lt hmz_len eTail eC hmzC_eq eCMul eTMul

private noncomputable def buildMzMinusTightBlocks {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
    (hp : 1 ≤ p) :
    ∀ xs : List (Fin n × Fin p), max 2 (xs.length * p) ≤ d →
      SemiAlgEqExt S (signedProd (mzBlocks xs) - signedProd (tightBlocks xs))
        (mzBlockSteps xs.length p) (mzBlockSize xs.length p)
  | [], _ => by
      have hz : (signedProd (mzBlocks ([] : List (Fin n × Fin p))) -
          signedProd (tightBlocks ([] : List (Fin n × Fin p))) :
          MvPolynomial (Fin (n * p)) ℚ) = 0 := by
        simp [mzBlocks, tightBlocks, signedProd]
      exact (extZeroEq S).cast hz.symm (by simp [mzBlockSteps]) (by
        dsimp [mzBlockSize]
        have : 1 ≤ (p + 1) ^ 3 := Nat.pow_pos (by omega)
        omega)
  | va :: rest, hd => by
      let v := va.1
      let a := va.2
      let restL := (List.finRange p).filter fun ℓ => decide (ℓ ≠ a)
      have hrestL_ne : ∀ ℓ ∈ restL, ℓ ≠ a := fun ℓ h => of_decide_eq_true (List.mem_filter.mp h).2
      have hrestL_lt : restL.length + 1 ≤ p := by
        have hlt_gen : ∀ (l : List (Fin p)) (a : Fin p), a ∈ l →
            (l.filter fun ℓ => decide (ℓ ≠ a)).length + 1 ≤ l.length := by
          intro l a ha
          induction l with
          | nil => cases ha
          | cons x xs ihx =>
              rw [List.filter_cons, List.length_cons]
              by_cases hx : x = a
              · subst hx
                simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
                exact Nat.succ_le_succ (List.length_filter_le _ _)
              · have ha_xs : a ∈ xs := (List.mem_cons.mp ha).resolve_left (fun h => hx h.symm)
                simp only [hx, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
                exact Nat.succ_le_succ (ihx ha_xs)
        have h1 := hlt_gen (List.finRange p) a (List.mem_finRange a)
        rw [List.length_finRange] at h1
        exact h1
      have htail_deg : max 2 (rest.length * p) ≤ d := by
        have hmul : rest.length * p ≤ (va :: rest).length * p :=
          Nat.mul_le_mul_right p (Nat.le_succ _)
        omega
      have hmzC_eq : MvPolynomial.X (cspVar v a) *
          signedProd (restL.map fun ℓ => (cspVar v ℓ, false)) =
          signedProd (mzCoordList v a) := by
        dsimp only [mzCoordList, restL, signedProd]
        rw [List.map_cons, List.prod_cons]
        dsimp only [signedFactor]
        simp only [↓reduceIte]
      exact mzBlockStepMid hp va rest hd restL hrestL_ne hrestL_lt hmzC_eq
        (buildMzMinusTightBlocks S hp rest htail_deg)

private theorem mzBlocks_scope_eq {r n p : Nat} (scope : Fin r → Fin n) (τ : Fin r → Fin p) :
    mzBlocks ((List.finRange r).map fun i => (scope i, τ i)) = mzScopeList scope τ := by
  dsimp only [mzBlocks, mzScopeList]
  induction (List.finRange r) with
  | nil => rfl
  | cons i rest ih => simp only [List.map_cons, List.flatMap_cons, ih]

private theorem tightBlocks_scope_eq {r n p : Nat} (scope : Fin r → Fin n) (τ : Fin r → Fin p) :
    tightBlocks ((List.finRange r).map fun i => (scope i, τ i)) = tightScopeList scope τ := by
  dsimp only [tightBlocks, tightScopeList]
  induction (List.finRange r) with
  | nil => rfl
  | cons i rest ih => simp only [List.map_cons, ih]

private noncomputable def buildMzMinusTightList {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
    (hp : 1 ≤ p) (con : CSPConstraint (linTemplate p w) n)
    (hd : max 2 (con.rel.arity * p) ≤ d) (ts : List (Fin con.rel.arity → Fin p)) :
    { out : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d × List Nat × List Nat //
      S.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤ S.steps.length + ts.length * mzBlockSteps con.rel.arity p ∧
      out.1.totalSize ≤ S.totalSize + ts.length * mzBlockSize con.rel.arity p ∧
      (∀ k < S.steps.length, out.1.line k = S.line k) ∧
      out.2.1.length = ts.length ∧
      out.2.2.length = ts.length ∧
      (∀ idx ∈ out.2.1, idx < out.1.steps.length) ∧
      (∀ idx ∈ out.2.2, idx < out.1.steps.length) ∧
      (out.2.1.map out.1.line = ts.map fun τ => mzPoly con τ - tightPoly con τ) ∧
      (out.2.2.map out.1.line = ts.map fun τ => -(mzPoly con τ - tightPoly con τ)) } := by
  induction ts generalizing S with
  | nil =>
      refine ⟨(S, [], []), le_refl _, by simp, by simp, fun _ _ => rfl, rfl, rfl,
        (fun _ h => nomatch h), (fun _ h => nomatch h), rfl, rfl⟩
  | cons τ rest ih =>
      let xs := (List.finRange con.rel.arity).map fun i => (con.scope i, τ i)
      have hxs_len : xs.length = con.rel.arity := by simp [xs]
      let e1 := buildMzMinusTightBlocks S hp xs (by simpa [hxs_len] using hd)
      have hmz : signedProd (mzBlocks xs) = mzPoly con τ :=
        congrArg signedProd (mzBlocks_scope_eq con.scope τ)
      have hti : signedProd (tightBlocks xs) = tightPoly con τ :=
        congrArg signedProd (tightBlocks_scope_eq con.scope τ)
      have h1_pos : e1.state.line e1.idxPos = mzPoly con τ - tightPoly con τ := by
        rw [e1.pos_eq, hmz, hti]
      have h1_neg : e1.state.line e1.idxNeg = -(mzPoly con τ - tightPoly con τ) := by
        rw [e1.neg_eq, hmz, hti]
      let r2 := ih e1.state
      obtain ⟨hlen2, hst2, hsz2, hpres2, hl2a, hl2b, hid2a, hid2b, hm2a, hm2b⟩ := r2.property
      refine ⟨(r2.1.1, e1.idxPos :: r2.1.2.1, e1.idxNeg :: r2.1.2.2),
        le_trans e1.len_le hlen2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only
        have hst1 : e1.state.steps.length ≤ S.steps.length + mzBlockSteps con.rel.arity p := by
          refine le_trans e1.steps_le ?_; rw [hxs_len]
        rw [List.length_cons, Nat.succ_mul]
        omega
      · dsimp only
        have hsz1 : e1.state.totalSize ≤ S.totalSize + mzBlockSize con.rel.arity p := by
          refine le_trans e1.size_le ?_; rw [hxs_len]
        rw [List.length_cons, Nat.succ_mul]
        omega
      · intro k hk; exact (hpres2 k (lt_of_lt_of_le hk e1.len_le)).trans (e1.preserves k hk)
      · simp [hl2a]
      · simp [hl2b]
      · intro idx hidx
        rcases List.mem_cons.mp hidx with rfl | hm
        · exact lt_of_lt_of_le e1.pos_lt hlen2
        · exact hid2a idx hm
      · intro idx hidx
        rcases List.mem_cons.mp hidx with rfl | hm
        · exact lt_of_lt_of_le e1.neg_lt hlen2
        · exact hid2b idx hm
      · simp only [List.map_cons, hpres2 e1.idxPos e1.pos_lt, h1_pos, hm2a]
      · simp only [List.map_cons, hpres2 e1.idxNeg e1.neg_lt, h1_neg, hm2b]

-- Final step helper for `atserias15_lemma_5_mz`.
private noncomputable def lem5MzFin {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    {S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d}
    (hp : 1 ≤ p) (con : CSPConstraint (linTemplate p w) n)
    (eT : SemiAlgEqExt S (((allFinTuples con.rel.arity p).map (tightPoly con)).sum - 1)
      (con.rel.arity * (12 * p ^ 2 + 4 * p + 10) + 2)
      (con.rel.arity * (p ^ (con.rel.arity + 1) * (200 * p ^ 4 * 3 ^ con.rel.arity + 100)) + 4))
    (ts : List (Fin con.rel.arity → Fin p)) (hts : ts = allFinTuples con.rel.arity p)
    (rD : { out : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d × List Nat × List Nat //
      eT.state.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤ eT.state.steps.length + ts.length * mzBlockSteps con.rel.arity p ∧
      out.1.totalSize ≤ eT.state.totalSize + ts.length * mzBlockSize con.rel.arity p ∧
      (∀ k < eT.state.steps.length, out.1.line k = eT.state.line k) ∧
      out.2.1.length = ts.length ∧
      out.2.2.length = ts.length ∧
      (∀ idx ∈ out.2.1, idx < out.1.steps.length) ∧
      (∀ idx ∈ out.2.2, idx < out.1.steps.length) ∧
      (out.2.1.map out.1.line = ts.map fun τ => mzPoly con τ - tightPoly con τ) ∧
      (out.2.2.map out.1.line = ts.map fun τ => -(mzPoly con τ - tightPoly con τ)) }) :
    SemiAlgEqExt S (((allFinTuples con.rel.arity p).map (mzPoly con)).sum - 1)
      (con.rel.arity * (12 * p ^ 2 + 4 * p + 10) +
        p ^ con.rel.arity * mzBlockSteps con.rel.arity p + 2 * p ^ con.rel.arity + 8)
      (con.rel.arity * (p ^ (con.rel.arity + 1) *
        (200 * p ^ 4 * 3 ^ con.rel.arity + 100)) +
        p ^ con.rel.arity * mzBlockSize con.rel.arity p +
        4 * ((p ^ con.rel.arity + 3) * ((p ^ con.rel.arity + 1) *
          (p ^ con.rel.arity * 3 ^ (con.rel.arity * p) + 3 ^ (con.rel.arity * p) + 1) + 2)) + 4) := by
  let r := con.rel.arity
  have hts_len : ts.length = p ^ r := by rw [hts]; exact allFinTuples_length r p
  obtain ⟨hlenD, hstD, hszD, hpresD, hlDa, hlDb, hidDa, hidDb, hmDa, hmDb⟩ := rD.property
  let SD := rD.1.1
  let posIdxs := rD.1.2.1 ++ [eT.idxPos]
  let negIdxs := rD.1.2.2 ++ [eT.idxNeg]
  have hallP : ∀ idx ∈ posIdxs, idx < SD.steps.length := fun idx hidx => by
    rcases List.mem_append.mp hidx with h1 | h2
    · exact hidDa idx h1
    · obtain rfl := List.mem_singleton.mp h2; exact lt_of_lt_of_le eT.pos_lt hlenD
  have hallN : ∀ idx ∈ negIdxs, idx < SD.steps.length := fun idx hidx => by
    rcases List.mem_append.mp hidx with h1 | h2
    · exact hidDb idx h1
    · obtain rfl := List.mem_singleton.mp h2; exact lt_of_lt_of_le eT.neg_lt hlenD
  let B := p ^ r * 3 ^ (r * p) + 3 ^ (r * p) + 1
  have h3rp : 3 ^ r ≤ 3 ^ (r * p) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 3) (Nat.le_mul_of_pos_right r hp)
  have hmzt_sz : ∀ τ : Fin r → Fin p, polyTermSize (mzPoly con τ - tightPoly con τ) ≤ 2 * 3 ^ (r * p) := by
    intro τ
    have hsub := polyTermSize_sub_le (mzPoly con τ) (tightPoly con τ)
    have h1 : polyTermSize (mzPoly con τ) ≤ 3 ^ (r * p) := by
      refine le_trans (polyTermSize_signedProd_le _) (Nat.pow_le_pow_right (by decide : 1 ≤ 3) ?_)
      have hm := mzBlocks_length_le ((List.finRange r).map fun i => (con.scope i, τ i))
      rw [mzBlocks_scope_eq] at hm
      simpa using hm
    have h2 : polyTermSize (tightPoly con τ) ≤ 3 ^ (r * p) := by
      refine le_trans (by simpa [tightPoly, tightScopePoly, tightScopeList] using
        polyTermSize_signedProd_le (tightScopeList con.scope τ)) h3rp
    omega
  have hB_base : 2 * 3 ^ (r * p) ≤ B := by
    have hpr : 1 ≤ p ^ r := Nat.pow_pos hp
    have hm := Nat.mul_le_mul_right (3 ^ (r * p)) hpr
    dsimp only [B]; omega
  have heT_sz : polyTermSize (((allFinTuples r p).map (tightPoly con)).sum - 1) ≤ B := by
    have hsub := polyTermSize_sub_le ((allFinTuples r p).map (tightPoly con)).sum 1
    have hsum := tightSum_termSize_le (p := p) con.scope
    have hmul := Nat.mul_le_mul_left (p ^ r) h3rp
    have h3_pos : 1 ≤ 3 ^ (r * p) := Nat.pow_pos (by decide : 0 < 3)
    rw [polyTermSize_one] at hsub
    change polyTermSize (((allFinTuples r p).map (tightPoly con)).sum) ≤ p ^ r * 3 ^ r at hsum
    dsimp only [B]; omega
  have hB_pos : ∀ idx ∈ posIdxs, polyTermSize (SD.line idx) ≤ B := fun idx hidx => by
    rcases List.mem_append.mp hidx with h1 | h2
    · have hmem : SD.line idx ∈ rD.1.2.1.map SD.line := List.mem_map.mpr ⟨idx, h1, rfl⟩
      rw [hmDa] at hmem
      obtain ⟨τ, _, hτ⟩ := List.mem_map.mp hmem
      rw [← hτ]; exact le_trans (hmzt_sz τ) hB_base
    · obtain rfl := List.mem_singleton.mp h2
      rw [hpresD eT.idxPos eT.pos_lt, eT.pos_eq]; exact heT_sz
  have hB_neg : ∀ idx ∈ negIdxs, polyTermSize (SD.line idx) ≤ B := fun idx hidx => by
    rcases List.mem_append.mp hidx with h1 | h2
    · have hmem : SD.line idx ∈ rD.1.2.2.map SD.line := List.mem_map.mpr ⟨idx, h1, rfl⟩
      rw [hmDb] at hmem
      obtain ⟨τ, _, hτ⟩ := List.mem_map.mp hmem
      rw [← hτ, polyTermSize_neg]; exact le_trans (hmzt_sz τ) hB_base
    · obtain rfl := List.mem_singleton.mp h2
      rw [hpresD eT.idxNeg eT.neg_lt, eT.neg_eq, polyTermSize_neg]; exact heT_sz
  have hdiff_sum : (ts.map fun τ => mzPoly con τ - tightPoly con τ).sum =
      ((allFinTuples r p).map (mzPoly con)).sum - ((allFinTuples r p).map (tightPoly con)).sum := by
    rw [hts]
    induction (allFinTuples r p) with
    | nil => simp
    | cons τ qs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hsumP : (posIdxs.map SD.line).sum = ((allFinTuples r p).map (mzPoly con)).sum - 1 := by
    dsimp only [posIdxs]
    rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hmDa,
      hpresD eT.idxPos eT.pos_lt, eT.pos_eq, hdiff_sum]
    ring
  have hsumN : (negIdxs.map SD.line).sum = -(((allFinTuples r p).map (mzPoly con)).sum - 1) := by
    have hneg_sum : (ts.map fun τ => -(mzPoly con τ - tightPoly con τ)).sum =
        -(ts.map fun τ => mzPoly con τ - tightPoly con τ).sum := by
      have hneg_go : ∀ ls : List (Fin r → Fin p),
          (ls.map fun τ => -(mzPoly con τ - tightPoly con τ)).sum =
          -(ls.map fun τ => mzPoly con τ - tightPoly con τ).sum := fun ls => by
        induction ls with
        | nil => simp
        | cons τ qs ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]; ring
      exact hneg_go ts
    dsimp only [negIdxs]
    rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hmDb,
      hpresD eT.idxNeg eT.neg_lt, eT.neg_eq, hneg_sum, hdiff_sum]
    ring
  let eAdd := SD.extSumEqIdxs posIdxs negIdxs hallP hallN B hB_pos hB_neg _ hsumP hsumN
  have hlenP : posIdxs.length = p ^ r + 1 := by
    dsimp only [posIdxs]; rw [List.length_append, List.length_singleton, hlDa, hts_len]
  have hlenN : negIdxs.length = p ^ r + 1 := by
    dsimp only [negIdxs]; rw [List.length_append, List.length_singleton, hlDb, hts_len]
  have hst_tot : eAdd.state.steps.length ≤ S.steps.length +
      (r * (12 * p ^ 2 + 4 * p + 10) + p ^ r * mzBlockSteps r p + 2 * p ^ r + 8) := by
    have h1 := eT.steps_le
    have h2 : SD.steps.length ≤ eT.state.steps.length + p ^ r * mzBlockSteps r p := by
      refine le_trans hstD ?_; rw [hts_len]
    have h3 : eAdd.state.steps.length ≤ SD.steps.length + (2 * p ^ r + 6) := by
      have hst_add : posIdxs.length + negIdxs.length + 4 = 2 * p ^ r + 6 := by
        rw [hlenP, hlenN]; ring
      have ha := eAdd.steps_le
      omega
    dsimp only [r] at h1 h2 h3 ⊢
    omega
  have hsz_tot : eAdd.state.totalSize ≤ S.totalSize +
      (r * (p ^ (r + 1) * (200 * p ^ 4 * 3 ^ r + 100)) + p ^ r * mzBlockSize r p +
        4 * ((p ^ r + 3) * ((p ^ r + 1) * B + 2)) + 4) := by
    have h1 := eT.size_le
    have h2 : SD.totalSize ≤ eT.state.totalSize + p ^ r * mzBlockSize r p := by
      refine le_trans hszD ?_; rw [hts_len]
    have h3 : eAdd.state.totalSize ≤ SD.totalSize +
        4 * ((p ^ r + 3) * ((p ^ r + 1) * B + 2)) := by
      have hsz_add : (posIdxs.length + 2) * (posIdxs.length * B + 2) +
          (negIdxs.length + 2) * (negIdxs.length * B + 2) ≤
          4 * ((p ^ r + 3) * ((p ^ r + 1) * B + 2)) := by
        rw [hlenP, hlenN]
        have h3eq : p ^ r + 1 + 2 = p ^ r + 3 := by ring
        rw [h3eq]
        omega
      have ha := eAdd.size_le
      omega
    dsimp only [r] at h1 h2 h3 ⊢
    omega
  exact
    { state := eAdd.state
      idxPos := eAdd.idxPos
      idxNeg := eAdd.idxNeg
      pos_lt := eAdd.pos_lt
      neg_lt := eAdd.neg_lt
      pos_eq := eAdd.pos_eq
      neg_eq := eAdd.neg_eq
      len_le := le_trans eT.len_le (le_trans hlenD eAdd.len_le)
      steps_le := hst_tot
      size_le := hsz_tot
      preserves := fun k hk => by
        have ha := eT.preserves k hk
        have hb := hpresD k (lt_of_lt_of_le hk eT.len_le)
        have hc := eAdd.preserves k (lt_of_lt_of_le hk (le_trans eT.len_le hlenD))
        exact hc.trans (hb.trans ha) }

/-- **Atserias15 Lemma 5 (`atserias15_lemma_5_mz`):**
for any constraint `con` and `p ≥ 1`, derives `∑_{τ : Fin r → Fin p} mzPoly con τ - 1 = 0` at
degree `≤ max 2 (con.rel.arity * p)` in `poly(r, p, p^r)` steps and `poly(r, p, p^r, 3^(r*p))` size. -/
noncomputable def atserias15_lemma_5_mz {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
    (hp : 1 ≤ p) (con : CSPConstraint (linTemplate p w) n)
    (hd : max 2 (con.rel.arity * p) ≤ d) :
    SemiAlgEqExt S (((allFinTuples con.rel.arity p).map (mzPoly con)).sum - 1)
      (con.rel.arity * (12 * p ^ 2 + 4 * p + 10) +
        p ^ con.rel.arity * mzBlockSteps con.rel.arity p + 2 * p ^ con.rel.arity + 8)
      (con.rel.arity * (p ^ (con.rel.arity + 1) *
        (200 * p ^ 4 * 3 ^ con.rel.arity + 100)) +
        p ^ con.rel.arity * mzBlockSize con.rel.arity p +
        4 * ((p ^ con.rel.arity + 3) * ((p ^ con.rel.arity + 1) *
          (p ^ con.rel.arity * 3 ^ (con.rel.arity * p) + 3 ^ (con.rel.arity * p) + 1) + 2)) + 4) := by
  have hr_le : max 2 con.rel.arity ≤ d := by
    have hmul : con.rel.arity ≤ con.rel.arity * p := Nat.le_mul_of_pos_right _ hp
    omega
  let eT := atserias15_lemma_5_tight S hp con hr_le
  let ts := allFinTuples con.rel.arity p
  exact lem5MzFin hp con eT ts rfl (buildMzMinusTightList eT.state hp con hd ts)

-- Final step helper for `atserias15_lemma_6_mz`.
private noncomputable def lem6MzFin {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    {S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d}
    {con : CSPConstraint (linTemplate p w) n} {τ : Fin con.rel.arity → Fin p}
    (eT : SemiAlgEqExt S (tightPoly con τ)
      (con.rel.arity * (con.rel.arity + 1) + 3 * con.rel.arity + 6)
      ((con.rel.arity + 1) * (3 ^ (con.rel.arity + 1) * (3 * con.rel.arity + 3) + 1) +
        con.rel.arity * (con.rel.arity * (3 ^ (con.rel.arity + 1) * 6 + 1) + 7) +
        (con.rel.arity + 3) * ((con.rel.arity + 1) *
          (3 ^ (con.rel.arity + 1) * (3 * con.rel.arity + 3)) + 2) + 18))
    (xs : List (Fin n × Fin p)) (hxs : xs = (List.finRange con.rel.arity).map fun i => (con.scope i, τ i))
    (eD : SemiAlgEqExt eT.state (signedProd (mzBlocks xs) - signedProd (tightBlocks xs))
      (mzBlockSteps xs.length p) (mzBlockSize xs.length p)) :
    SemiAlgEqExt S (mzPoly con τ)
      (con.rel.arity * (con.rel.arity + 1) + 3 * con.rel.arity + mzBlockSteps con.rel.arity p + 8)
      ((con.rel.arity + 1) * (3 ^ (con.rel.arity + 1) * (3 * con.rel.arity + 3) + 1) +
        con.rel.arity * (con.rel.arity * (3 ^ (con.rel.arity + 1) * 6 + 1) + 7) +
        (con.rel.arity + 3) * ((con.rel.arity + 1) *
          (3 ^ (con.rel.arity + 1) * (3 * con.rel.arity + 3)) + 2) +
        mzBlockSize con.rel.arity p + 2 * 3 ^ (con.rel.arity * p) + 20) := by
  let r := con.rel.arity
  have hxs_len : xs.length = r := by rw [hxs]; simp [r]
  have hmz : signedProd (mzBlocks xs) = mzPoly con τ := by
    rw [hxs]; exact congrArg signedProd (mzBlocks_scope_eq con.scope τ)
  have hti : signedProd (tightBlocks xs) = tightPoly con τ := by
    rw [hxs]; exact congrArg signedProd (tightBlocks_scope_eq con.scope τ)
  have hD_pos : eD.state.line eD.idxPos = mzPoly con τ - tightPoly con τ := by
    rw [eD.pos_eq, hmz, hti]
  have hD_neg : eD.state.line eD.idxNeg = -(mzPoly con τ - tightPoly con τ) := by
    rw [eD.neg_eq, hmz, hti]
  let eAddP := eD.state.extAdd (lt_of_lt_of_le eT.pos_lt eD.len_le) eD.pos_lt
  let eAddN := eAddP.state.extAdd (lt_of_lt_of_le (lt_of_lt_of_le eT.neg_lt eD.len_le) eAddP.len_le)
    (lt_of_lt_of_le eD.neg_lt eAddP.len_le)
  have heP_eq : eAddP.state.line eAddP.idx = mzPoly con τ := by
    rw [eAddP.line_eq, eD.preserves eT.idxPos eT.pos_lt, eT.pos_eq, hD_pos]; ring
  have heN_eq : eAddN.state.line eAddN.idx = -(mzPoly con τ) := by
    rw [eAddN.line_eq, eAddP.preserves eT.idxNeg (lt_of_lt_of_le eT.neg_lt eD.len_le),
      eD.preserves eT.idxNeg eT.neg_lt, eT.neg_eq, eAddP.preserves eD.idxNeg eD.neg_lt, hD_neg]
    ring
  have hmz_sz : polyTermSize (mzPoly con τ) ≤ 3 ^ (r * p) := by
    refine le_trans (polyTermSize_signedProd_le _) (Nat.pow_le_pow_right (by decide : 1 ≤ 3) ?_)
    have hm := mzBlocks_length_le ((List.finRange r).map fun i => (con.scope i, τ i))
    rw [mzBlocks_scope_eq] at hm
    simpa [r] using hm
  have hst_tot : eAddN.state.steps.length ≤
      S.steps.length + (con.rel.arity * (con.rel.arity + 1) + 3 * con.rel.arity +
        mzBlockSteps con.rel.arity p + 8) := by
    have h1 := eT.steps_le
    have h2 : eD.state.steps.length ≤ eT.state.steps.length + mzBlockSteps con.rel.arity p := by
      refine le_trans eD.steps_le ?_; rw [hxs_len]
    have h3 := eAddP.steps_le; have h4 := eAddN.steps_le
    omega
  have hsz_tot : eAddN.state.totalSize ≤ S.totalSize +
      ((con.rel.arity + 1) * (3 ^ (con.rel.arity + 1) * (3 * con.rel.arity + 3) + 1) +
        con.rel.arity * (con.rel.arity * (3 ^ (con.rel.arity + 1) * 6 + 1) + 7) +
        (con.rel.arity + 3) * ((con.rel.arity + 1) *
          (3 ^ (con.rel.arity + 1) * (3 * con.rel.arity + 3)) + 2) +
        mzBlockSize con.rel.arity p + 2 * 3 ^ (con.rel.arity * p) + 20) := by
    have h1 := eT.size_le
    have h2 : eD.state.totalSize ≤ eT.state.totalSize + mzBlockSize con.rel.arity p := by
      refine le_trans eD.size_le ?_; rw [hxs_len]
    have h3 : eAddP.state.totalSize ≤ eD.state.totalSize + (3 ^ (con.rel.arity * p) + 1) := by
      have hln : polyTermSize (eD.state.line eT.idxPos + eD.state.line eD.idxPos) ≤
          3 ^ (con.rel.arity * p) := by
        have heq_l : eD.state.line eT.idxPos + eD.state.line eD.idxPos = mzPoly con τ := by
          rw [eD.preserves eT.idxPos eT.pos_lt, eT.pos_eq, hD_pos]; ring
        rw [heq_l]; exact hmz_sz
      have ha := eAddP.size_le
      omega
    have h4 : eAddN.state.totalSize ≤ eAddP.state.totalSize + (3 ^ (con.rel.arity * p) + 1) := by
      have hln : polyTermSize (eAddP.state.line eT.idxNeg + eAddP.state.line eD.idxNeg) ≤
          3 ^ (con.rel.arity * p) := by
        have heq_l : eAddP.state.line eT.idxNeg + eAddP.state.line eD.idxNeg = -(mzPoly con τ) := by
          rw [eAddP.preserves eT.idxNeg (lt_of_lt_of_le eT.neg_lt eD.len_le),
            eD.preserves eT.idxNeg eT.neg_lt, eT.neg_eq, eAddP.preserves eD.idxNeg eD.neg_lt,
            hD_neg]
          ring
        rw [heq_l, polyTermSize_neg]; exact hmz_sz
      have ha := eAddN.size_le
      omega
    omega
  exact
    { state := eAddN.state
      idxPos := eAddP.idx
      idxNeg := eAddN.idx
      pos_lt := lt_of_lt_of_le eAddP.idx_lt eAddN.len_le
      neg_lt := eAddN.idx_lt
      pos_eq := (eAddN.preserves eAddP.idx eAddP.idx_lt).trans heP_eq
      neg_eq := heN_eq
      len_le := le_trans eT.len_le (le_trans eD.len_le (le_trans eAddP.len_le eAddN.len_le))
      steps_le := hst_tot
      size_le := hsz_tot
      preserves := fun k hk => by
        have ha := eT.preserves k hk
        have hb := eD.preserves k (lt_of_lt_of_le hk eT.len_le)
        have hc := eAddP.preserves k (lt_of_lt_of_le hk (le_trans eT.len_le eD.len_le))
        have hd' := eAddN.preserves k (lt_of_lt_of_le hk
          (le_trans eT.len_le (le_trans eD.len_le eAddP.len_le)))
        exact hd'.trans (hc.trans (hb.trans ha)) }

/-- **Atserias15 Lemma 6 (`atserias15_lemma_6_mz`):**
for `p ≥ 2` and any failing tuple `τ` (`con.rel.holds τ = false`), derives `mzPoly con τ = 0` at
degree `≤ max 2 (con.rel.arity * p)`. -/
noncomputable def atserias15_lemma_6_mz {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
    (hp : 2 ≤ p) {con : CSPConstraint (linTemplate p w) n} (hcon : con ∈ I.constraints)
    {τ : Fin con.rel.arity → Fin p} (hfail : con.rel.holds τ = false)
    (hd : max 2 (con.rel.arity * p) ≤ d) :
    SemiAlgEqExt S (mzPoly con τ)
      (con.rel.arity * (con.rel.arity + 1) + 3 * con.rel.arity + mzBlockSteps con.rel.arity p + 8)
      ((con.rel.arity + 1) * (3 ^ (con.rel.arity + 1) * (3 * con.rel.arity + 3) + 1) +
        con.rel.arity * (con.rel.arity * (3 ^ (con.rel.arity + 1) * 6 + 1) + 7) +
        (con.rel.arity + 3) * ((con.rel.arity + 1) *
          (3 ^ (con.rel.arity + 1) * (3 * con.rel.arity + 3)) + 2) +
        mzBlockSize con.rel.arity p + 2 * 3 ^ (con.rel.arity * p) + 20) := by
  have hr1_le : max 2 (con.rel.arity + 1) ≤ d := by
    rcases Nat.eq_zero_or_pos con.rel.arity with hr0 | hr_pos
    · rw [hr0]; omega
    · have h2 : con.rel.arity + 1 ≤ 2 * con.rel.arity := by omega
      have hmul := Nat.mul_le_mul_left con.rel.arity hp
      rw [Nat.mul_comm con.rel.arity 2] at hmul
      omega
  let eT := atserias15_lemma_6_tight S hcon hfail hr1_le
  let xs := (List.finRange con.rel.arity).map fun i => (con.scope i, τ i)
  have hxs_len : xs.length = con.rel.arity := by simp [xs]
  exact lem6MzFin eT xs rfl
    (buildMzMinusTightBlocks eT.state (by omega) xs (by simpa [hxs_len] using hd))

-- Final step helper for `atserias15_lemma_7_mz`.
private noncomputable def lem7MzFin {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    {S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d}
    (hp : 2 ≤ p) (con : CSPConstraint (linTemplate p w) n) (τ : Fin con.rel.arity → Fin p)
    (eT : SemiAlgEqExt S ((fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) * tightPoly con τ)
      (4 * con.rel.arity ^ 2 * p + 12 * con.rel.arity * p + 12 * con.rel.arity + 4)
      (p ^ 2 * (110 * (con.rel.arity + 1) ^ 2 * 3 ^ con.rel.arity + 210 * con.rel.arity + 16)))
    (xs : List (Fin n × Fin p)) (hxs : xs = (List.finRange con.rel.arity).map fun i => (con.scope i, τ i))
    (eD : SemiAlgEqExt eT.state (signedProd (mzBlocks xs) - signedProd (tightBlocks xs))
      (mzBlockSteps xs.length p) (mzBlockSize xs.length p))
    (eM : SemiAlgEqExt eD.state
      ((fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) * (mzPoly con τ - tightPoly con τ))
      (4 * polyTermSize (fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) + 2)
      ((4 * polyTermSize (fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) + 2) *
        (2 * polyTermSize (fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) *
          polyTermSize (mzPoly con τ - tightPoly con τ) + 2))) :
    SemiAlgEqExt S ((fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) * mzPoly con τ)
      (4 * con.rel.arity ^ 2 * p + 12 * con.rel.arity * p + 12 * con.rel.arity +
        mzBlockSteps con.rel.arity p + 8 * con.rel.arity * p + 16)
      (p ^ 2 * (110 * (con.rel.arity + 1) ^ 2 * 3 ^ con.rel.arity + 210 * con.rel.arity + 16) +
        mzBlockSize con.rel.arity p +
        110 * (con.rel.arity + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (con.rel.arity * p) + 10) := by
  let r := con.rel.arity
  let Q := fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)
  have hxs_len : xs.length = r := by rw [hxs]; simp [r]
  have hmz : signedProd (mzBlocks xs) = mzPoly con τ := by
    rw [hxs]; exact congrArg signedProd (mzBlocks_scope_eq con.scope τ)
  have hti : signedProd (tightBlocks xs) = tightPoly con τ := by
    rw [hxs]; exact congrArg signedProd (tightBlocks_scope_eq con.scope τ)
  have hD_pos : eD.state.line eD.idxPos = mzPoly con τ - tightPoly con τ := by
    rw [eD.pos_eq, hmz, hti]
  have hD_neg : eD.state.line eD.idxNeg = -(mzPoly con τ - tightPoly con τ) := by
    rw [eD.neg_eq, hmz, hti]
  let eAddP := eM.state.extAdd (lt_of_lt_of_le (lt_of_lt_of_le eT.pos_lt eD.len_le) eM.len_le) eM.pos_lt
  let eAddN := eAddP.state.extAdd
    (lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le eT.neg_lt eD.len_le) eM.len_le) eAddP.len_le)
    (lt_of_lt_of_le eM.neg_lt eAddP.len_le)
  have halg : Q * tightPoly con τ + Q * (mzPoly con τ - tightPoly con τ) = Q * mzPoly con τ := by
    ring
  have heP_eq : eAddP.state.line eAddP.idx = Q * mzPoly con τ := by
    rw [eAddP.line_eq, eM.preserves eT.idxPos (lt_of_lt_of_le eT.pos_lt eD.len_le),
      eD.preserves eT.idxPos eT.pos_lt, eT.pos_eq, eM.pos_eq]
    exact halg
  have heN_eq : eAddN.state.line eAddN.idx = -(Q * mzPoly con τ) := by
    rw [eAddN.line_eq,
      eAddP.preserves eT.idxNeg (lt_of_lt_of_le (lt_of_lt_of_le eT.neg_lt eD.len_le) eM.len_le),
      eM.preserves eT.idxNeg (lt_of_lt_of_le eT.neg_lt eD.len_le),
      eD.preserves eT.idxNeg eT.neg_lt, eT.neg_eq,
      eAddP.preserves eM.idxNeg eM.neg_lt, eM.neg_eq, ← halg]
    ring
  have hQ_sz : polyTermSize Q ≤ 2 * r * p + 1 := by
    dsimp only [Q, fpConSum]
    refine le_trans (polyTermSize_sub_le _ _) (Nat.add_le_add ?_ (polyTermSize_C_le _))
    refine le_trans (polyTermSize_list_sum_le _) ?_
    have hgo : ∀ is : List (Fin r),
        ((is.map fun i => (fpXVal (p := p) (con.scope i) :
          MvPolynomial (Fin (n * p)) ℚ)).map polyTermSize).sum ≤ is.length * (2 * p) := by
      intro is; induction is with
      | nil => simp
      | cons i rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [Nat.succ_mul]
          have hx : polyTermSize (fpXVal (p := p) (con.scope i) :
              MvPolynomial (Fin (n * p)) ℚ) ≤ 2 * p := by
            dsimp only [fpXVal]
            refine le_trans (polyTermSize_list_sum_le _) ?_
            have hgo2 : ∀ ls : List (Fin p),
                ((ls.map fun ℓ => (ℓ.val : ℚ) • (MvPolynomial.X (cspVar (con.scope i) ℓ) :
                  MvPolynomial (Fin (n * p)) ℚ)).map polyTermSize).sum ≤ 2 * ls.length := by
              intro ls; induction ls with
              | nil => simp
              | cons ℓ qs ihq =>
                  simp only [List.map_cons, List.sum_cons, List.length_cons]
                  have h1 := le_trans (polyTermSize_smul_le (ℓ.val : ℚ)
                    (MvPolynomial.X (cspVar (con.scope i) ℓ))) (polyTermSize_X_le (cspVar (con.scope i) ℓ))
                  omega
            simpa using hgo2 (List.finRange p)
          omega
    have h1 := hgo (List.finRange r)
    rw [List.length_finRange] at h1
    have h1' : ((List.finRange con.rel.arity).map fun i =>
        polyTermSize (fpXVal (p := p) (con.scope i) : MvPolynomial (Fin (n * p)) ℚ)).sum ≤
        r * (2 * p) := by
      simpa only [List.map_map, Function.comp_def] using h1
    have hmul : r * (2 * p) = 2 * r * p := by ring
    rw [List.map_map, Function.comp_def]
    omega
  have hst_tot : eAddN.state.steps.length ≤ S.steps.length +
      (4 * con.rel.arity ^ 2 * p + 12 * con.rel.arity * p + 12 * con.rel.arity +
        mzBlockSteps con.rel.arity p + 8 * con.rel.arity * p + 16) := by
    have h1 := eT.steps_le
    have h2 : eD.state.steps.length ≤ eT.state.steps.length + mzBlockSteps con.rel.arity p := by
      refine le_trans eD.steps_le ?_; rw [hxs_len]
    have h3 : eM.state.steps.length ≤ eD.state.steps.length + (8 * con.rel.arity * p + 6) := by
      have hm := eM.steps_le
      change eM.state.steps.length ≤ eD.state.steps.length + (4 * polyTermSize Q + 2) at hm
      have hmul8 : 8 * con.rel.arity * p = 4 * (2 * con.rel.arity * p) := by ring
      dsimp only [r] at hQ_sz
      omega
    have h4 := eAddP.steps_le; have h5 := eAddN.steps_le
    omega
  have hsz_tot : eAddN.state.totalSize ≤ S.totalSize +
      (p ^ 2 * (110 * (con.rel.arity + 1) ^ 2 * 3 ^ con.rel.arity + 210 * con.rel.arity + 16) +
        mzBlockSize con.rel.arity p +
        110 * (con.rel.arity + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (con.rel.arity * p) + 10) := by
    have h3rp_pos : 1 ≤ 3 ^ (r * p) := Nat.pow_pos (by decide : 0 < 3)
    have h3r : 3 ^ r ≤ 3 ^ (r * p) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 3) (Nat.le_mul_of_pos_right r (by omega))
    have hD_sz : polyTermSize (mzPoly con τ - tightPoly con τ) ≤ 2 * 3 ^ (r * p) := by
      have hsub := polyTermSize_sub_le (mzPoly con τ) (tightPoly con τ)
      have h1 : polyTermSize (mzPoly con τ) ≤ 3 ^ (r * p) := by
        refine le_trans (polyTermSize_signedProd_le _) (Nat.pow_le_pow_right (by decide : 1 ≤ 3) ?_)
        have hm := mzBlocks_length_le xs
        rw [hxs, mzBlocks_scope_eq] at hm
        simpa [r] using hm
      have h2 : polyTermSize (tightPoly con τ) ≤ 3 ^ (r * p) :=
        le_trans (by simpa [tightPoly, tightScopePoly, tightScopeList] using
          polyTermSize_signedProd_le (tightScopeList con.scope τ)) h3r
      omega
    have h1 := eT.size_le
    have h2 : eD.state.totalSize ≤ eT.state.totalSize + mzBlockSize r p := by
      refine le_trans eD.size_le ?_; rw [hxs_len]
    have hq_exp : 2 * ((r + 1) * (p + 1)) = 2 * r * p + 2 * r + 2 * p + 2 := by ring
    have hq' : polyTermSize Q ≤ 2 * ((r + 1) * (p + 1)) := by omega
    have hrp_sq : (r + 1) * (p + 1) ≤ (r + 1) ^ 2 * (p + 1) ^ 2 := by
      rw [sq, sq]
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
    have h3 : eM.state.totalSize ≤ eD.state.totalSize +
        100 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) := by
      have ha := eM.size_le
      change eM.state.totalSize ≤ eD.state.totalSize +
        (4 * polyTermSize Q + 2) * (2 * polyTermSize Q * polyTermSize (mzPoly con τ - tightPoly con τ) + 2)
        at ha
      have h1_rp : 1 ≤ (r + 1) * (p + 1) := Nat.mul_pos (by omega) (by omega)
      have hc1 : 4 * polyTermSize Q + 2 ≤ 10 * ((r + 1) * (p + 1)) := by omega
      have hc2 : 2 * polyTermSize Q * polyTermSize (mzPoly con τ - tightPoly con τ) + 2 ≤
          8 * ((r + 1) * (p + 1)) * 3 ^ (r * p) + 2 := by
        have h2q : 2 * polyTermSize Q ≤ 4 * ((r + 1) * (p + 1)) := by omega
        have hm := Nat.mul_le_mul h2q hD_sz
        have hring : 4 * ((r + 1) * (p + 1)) * (2 * 3 ^ (r * p)) =
            8 * ((r + 1) * (p + 1)) * 3 ^ (r * p) := by ring
        omega
      have hmul := Nat.mul_le_mul hc1 hc2
      have hring1 : 10 * ((r + 1) * (p + 1)) * (8 * ((r + 1) * (p + 1)) * 3 ^ (r * p) + 2) =
          80 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) + 20 * ((r + 1) * (p + 1)) := by ring
      have h20 : 20 * ((r + 1) * (p + 1)) ≤ 20 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) := by
        have h1' := Nat.mul_le_mul_left 20 hrp_sq
        have h2' := Nat.le_mul_of_pos_right (20 * ((r + 1) ^ 2 * (p + 1) ^ 2)) h3rp_pos
        have hring2 : 20 * ((r + 1) ^ 2 * (p + 1) ^ 2) * 3 ^ (r * p) =
            20 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) := by ring
        omega
      have h80_20 : 80 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) +
          20 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) =
          100 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) := by ring
      omega
    have hQmz_sz : polyTermSize (Q * mzPoly con τ) ≤
        2 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) := by
      have hm := polyTermSize_mul_le Q (mzPoly con τ)
      have h1mz : polyTermSize (mzPoly con τ) ≤ 3 ^ (r * p) := by
        refine le_trans (polyTermSize_signedProd_le _) (Nat.pow_le_pow_right (by decide : 1 ≤ 3) ?_)
        have hml := mzBlocks_length_le xs
        rw [hxs, mzBlocks_scope_eq] at hml
        simpa [r] using hml
      have h2_mul : polyTermSize Q ≤ 2 * ((r + 1) ^ 2 * (p + 1) ^ 2) :=
        le_trans hq' (Nat.mul_le_mul_left 2 hrp_sq)
      have hmul := Nat.mul_le_mul h2_mul h1mz
      have hring : 2 * ((r + 1) ^ 2 * (p + 1) ^ 2) * 3 ^ (r * p) =
          2 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) := by ring
      omega
    have h4 : eAddP.state.totalSize ≤ eM.state.totalSize +
        (2 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) + 1) := by
      have hln : polyTermSize (eM.state.line eT.idxPos + eM.state.line eM.idxPos) ≤
          2 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) := by
        have heq_l : eM.state.line eT.idxPos + eM.state.line eM.idxPos = Q * mzPoly con τ := by
          rw [eM.preserves eT.idxPos (lt_of_lt_of_le eT.pos_lt eD.len_le),
            eD.preserves eT.idxPos eT.pos_lt, eT.pos_eq, eM.pos_eq]
          exact halg
        rw [heq_l]; exact hQmz_sz
      have ha := eAddP.size_le
      omega
    have h5 : eAddN.state.totalSize ≤ eAddP.state.totalSize +
        (2 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) + 1) := by
      have hln : polyTermSize (eAddP.state.line eT.idxNeg + eAddP.state.line eM.idxNeg) ≤
          2 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) := by
        have heq_l : eAddP.state.line eT.idxNeg + eAddP.state.line eM.idxNeg = -(Q * mzPoly con τ) := by
          rw [eAddP.preserves eT.idxNeg (lt_of_lt_of_le (lt_of_lt_of_le eT.neg_lt eD.len_le) eM.len_le),
            eM.preserves eT.idxNeg (lt_of_lt_of_le eT.neg_lt eD.len_le),
            eD.preserves eT.idxNeg eT.neg_lt, eT.neg_eq,
            eAddP.preserves eM.idxNeg eM.neg_lt, eM.neg_eq, ← halg]
          ring
        rw [heq_l, polyTermSize_neg]; exact hQmz_sz
      have ha := eAddN.size_le
      omega
    have h104 : 100 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) +
        (2 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) + 1) +
        (2 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) + 1) ≤
        110 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) + 10 := by
      have heq : 100 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) +
          2 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) +
          2 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) =
          104 * ((r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p)) := by ring
      have hrhs : 110 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) =
          110 * ((r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p)) := by ring
      omega
    change eAddN.state.totalSize ≤ S.totalSize +
      (p ^ 2 * (110 * (r + 1) ^ 2 * 3 ^ r + 210 * r + 16) + mzBlockSize r p +
        110 * (r + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (r * p) + 10)
    change eT.state.totalSize ≤ S.totalSize +
      (p ^ 2 * (110 * (r + 1) ^ 2 * 3 ^ r + 210 * r + 16)) at h1
    omega
  exact
    { state := eAddN.state
      idxPos := eAddP.idx
      idxNeg := eAddN.idx
      pos_lt := lt_of_lt_of_le eAddP.idx_lt eAddN.len_le
      neg_lt := eAddN.idx_lt
      pos_eq := (eAddN.preserves eAddP.idx eAddP.idx_lt).trans heP_eq
      neg_eq := heN_eq
      len_le := le_trans eT.len_le (le_trans eD.len_le (le_trans eM.len_le
        (le_trans eAddP.len_le eAddN.len_le)))
      steps_le := hst_tot
      size_le := hsz_tot
      preserves := fun k hk => by
        have ha := eT.preserves k hk
        have hb := eD.preserves k (lt_of_lt_of_le hk eT.len_le)
        have hc := eM.preserves k (lt_of_lt_of_le hk (le_trans eT.len_le eD.len_le))
        have hd' := eAddP.preserves k (lt_of_lt_of_le hk
          (le_trans eT.len_le (le_trans eD.len_le eM.len_le)))
        have he' := eAddN.preserves k (lt_of_lt_of_le hk
          (le_trans eT.len_le (le_trans eD.len_le (le_trans eM.len_le eAddP.len_le))))
        exact he'.trans (hd'.trans (hc.trans (hb.trans ha))) }

-- Step 1+2 helper for `atserias15_lemma_7_mz`.
private noncomputable def lem7MzStep {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    {S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d}
    (hp : 2 ≤ p) (con : CSPConstraint (linTemplate p w) n) (τ : Fin con.rel.arity → Fin p)
    (hd : max 2 (con.rel.arity * p + 1) ≤ d)
    (eT : SemiAlgEqExt S ((fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) * tightPoly con τ)
      (4 * con.rel.arity ^ 2 * p + 12 * con.rel.arity * p + 12 * con.rel.arity + 4)
      (p ^ 2 * (110 * (con.rel.arity + 1) ^ 2 * 3 ^ con.rel.arity + 210 * con.rel.arity + 16))) :
    SemiAlgEqExt S ((fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) * mzPoly con τ)
      (4 * con.rel.arity ^ 2 * p + 12 * con.rel.arity * p + 12 * con.rel.arity +
        mzBlockSteps con.rel.arity p + 8 * con.rel.arity * p + 16)
      (p ^ 2 * (110 * (con.rel.arity + 1) ^ 2 * 3 ^ con.rel.arity + 210 * con.rel.arity + 16) +
        mzBlockSize con.rel.arity p +
        110 * (con.rel.arity + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (con.rel.arity * p) + 10) := by
  let xs := (List.finRange con.rel.arity).map fun i => (con.scope i, τ i)
  have hxs_len : xs.length = con.rel.arity := by simp [xs]
  have hd_mz : max 2 (xs.length * p) ≤ d := by rw [hxs_len]; omega
  let eD := buildMzMinusTightBlocks eT.state (by omega) xs hd_mz
  have hmz : signedProd (mzBlocks xs) = mzPoly con τ :=
    congrArg signedProd (mzBlocks_scope_eq con.scope τ)
  have hti : signedProd (tightBlocks xs) = tightPoly con τ :=
    congrArg signedProd (tightBlocks_scope_eq con.scope τ)
  have hD_pos : eD.state.line eD.idxPos = mzPoly con τ - tightPoly con τ := by
    rw [eD.pos_eq, hmz, hti]
  have hD_neg : eD.state.line eD.idxNeg = -(mzPoly con τ - tightPoly con τ) := by
    rw [eD.neg_eq, hmz, hti]
  let Q := fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)
  have hQ_deg : polyDeg Q ≤ 1 := by
    dsimp only [Q, fpConSum]
    refine le_trans (polyDeg_sub_le _ _) (max_le ?_ (by rw [polyDeg_C]; omega))
    refine polyDeg_list_sum_le _ 1 fun q hq => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    dsimp only [fpXVal]
    refine polyDeg_list_sum_le _ 1 fun u hu => ?_
    obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hu
    exact le_trans (polyDeg_smul_le _ _) (polyDeg_X_le _)
  have hD_deg : polyDeg (mzPoly con τ - tightPoly con τ) ≤ con.rel.arity * p := by
    refine le_trans (polyDeg_sub_le _ _) (max_le ?_ ?_)
    · have hm := mzBlocks_length_le xs
      rw [mzBlocks_scope_eq, hxs_len] at hm
      exact le_trans (polyDeg_signedProd_le _) hm
    · exact le_trans (tightScopePoly_deg_le con.scope τ) (Nat.le_mul_of_pos_right _ (by omega))
  have hmul_deg : polyDeg (mzPoly con τ - tightPoly con τ) + polyDeg Q ≤ d := by omega
  let eM := eD.state.extMulEqByPoly eD.pos_lt eD.neg_lt hD_pos hD_neg Q hmul_deg
  exact lem7MzFin hp con τ eT xs rfl eD eM

/-- **Atserias15 Lemma 7 (`atserias15_lemma_7_mz`):**
for `p ≥ 2`, derives `(fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) * mzPoly con τ = 0`
at degree `≤ max 2 (con.rel.arity * p + 1)` in `poly(r, p)` steps and `poly(r, p, 3^(r*p))` size. -/
noncomputable def atserias15_lemma_7_mz {p w n d : Nat}
    {I : CSPInstance (linTemplate p w) n}
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) d)
    (hp : 2 ≤ p) (con : CSPConstraint (linTemplate p w) n) (τ : Fin con.rel.arity → Fin p)
    (hd : max 2 (con.rel.arity * p + 1) ≤ d) :
    SemiAlgEqExt S ((fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) * mzPoly con τ)
      (4 * con.rel.arity ^ 2 * p + 12 * con.rel.arity * p + 12 * con.rel.arity +
        mzBlockSteps con.rel.arity p + 8 * con.rel.arity * p + 16)
      (p ^ 2 * (110 * (con.rel.arity + 1) ^ 2 * 3 ^ con.rel.arity + 210 * con.rel.arity + 16) +
        mzBlockSize con.rel.arity p +
        110 * (con.rel.arity + 1) ^ 2 * (p + 1) ^ 2 * 3 ^ (con.rel.arity * p) + 10) := by
  have h7_deg : max 2 (con.rel.arity + 1) ≤ d := by
    have hmul : con.rel.arity ≤ con.rel.arity * p := Nat.le_mul_of_pos_right _ (by omega)
    omega
  exact lem7MzStep hp con τ hd (atserias15_lemma_7_tight S con τ h7_deg)

end PNP.AtseriasPrimeFieldLemmasCore
