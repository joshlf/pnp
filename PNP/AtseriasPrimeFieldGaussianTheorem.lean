/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.AtseriasPrimeFieldLemmasCore

/-!
# Prime-Field Gaussian Elimination (`Atserias15 Thm 2`) & Expander Upper Bounds (`LS_{10}`)

Derives polynomial-size dynamic semi-algebraic (`LS_{w+2}`) refutations of prime-field (`𝔽_p`)
linear CSPs via DAG `GHP02 Lemma 5.1` (`LS_3`) and tightened indicators `M'_τ`, plus explicit
`LS_{10}` polynomial refutations of `expanderMod2CNF`, `expanderMod2CSP`, and `expanderMod3CSP`
from Albert Atserias (*A Note on Semi-Algebraic Proofs and Gaussian Elimination over Prime Fields*,
`https://arxiv.org/abs/1502.03974`):

1. **Re-exports (`Atserias15 Theorem 1`, `LS_2` Domain Partition, & `Lemmas 5–7`):**
   - `field_inconsistent_has_dual_sparse`, `atserias15_theorem_1_f2`, `fpMutex_ls2`,
     `cspToCNF_derives_Z_ls2`, `atserias15_lemma_5_tight..7_tight`, `atserias15_lemma_5_mz..7_mz`.

2. **Prime-Field Gaussian Elimination in `LS_{w+2}` (`Section 1` — `Atserias15 Theorem 2`):**
   - `atserias15_theorem_2_fp_csp`: for every prime `p` and unsatisfiable `CSP(linTemplate p w)`
     instance `I`, constructs `DynamicSemiAlgCNFProof (w + 2) (cspToCNF I)` in `poly(n, w, p, p^w)`
     steps and size.

3. **Explicit Expander Polynomial Upper Bounds in `LS_{10}` (`Section 2`):**
   - `expanderMod2CNF_ls10_poly`, `expanderMod2CSP_ls10_poly`, and `expanderMod3CSP_ls10_poly`.
-/

namespace PNP.AtseriasPrimeFieldGaussianTheorem

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF CNF.eval)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix)
open PNP.AC02FregeWRPBarrier (rowSupport f2LinearSystemCNF)
open PNP.ABSRWGenerator (explicitExpanderMat explicitExpanderMat_rowWeight_le_8)
open PNP.BoundaryExpanderKCNFCore
  (expanderMod2RHS expanderMod2CNF expanderMod2CNF_unsat)
open PNP.CSPProofComplexityCore
  (RelSymbol RelTemplate CSPConstraint CSPInstance CSPUnsat
   allFinTuples mem_allFinTuples allFinTuples_length finTupleCons finSumNat
   linRel linTemplate cspVar cspToRelHom cspToCNF)
open PNP.MaltsevLinearCSPSeparationsCore
  (expanderMod2CSP expanderMod2CSP_unsat expanderMod3CSP expanderMod3CSP_unsat)
open PNP.AlgebraicProofCore (polyDeg polyDeg_X_le polyDeg_neg polyDeg_sum_le)
open PNP.DynamicSemiAlgProofCore
open PNP.DynamicSemiAlgGHP02Core
open PNP.AtseriasF2GaussianCore
open PNP.AtseriasPrimeFieldLemmasCore

/-- Sparse Gaussian-elimination left-kernel dual (`support ≤ n + 1`), re-exported from
`PNP.AtseriasF2GaussianCore`. -/
theorem field_inconsistent_has_dual_sparse {F : Type} [Field F] [DecidableEq F] (m n : Nat)
    (A : Fin m → Fin n → F) (b : Fin m → F)
    (hinc : ∀ x : Fin n → F, ∃ i : Fin m, (∑ j : Fin n, A i j * x j) ≠ b i) :
    ∃ u : Fin m → F,
      (∀ j : Fin n, ∑ i : Fin m, u i * A i j = 0) ∧
      (∑ i : Fin m, u i * b i = 1) ∧
      (Finset.univ.filter fun i : Fin m => u i ≠ 0).card ≤ n + 1 :=
  AtseriasF2GaussianCore.field_inconsistent_has_dual_sparse m n A b hinc

/-- **Atserias15 Theorem 1 (`atserias15_theorem_1_f2`):** re-exported `LS_{w+2}` polynomial
refutation of unsatisfiable bounded-weight `𝔽₂` linear CNFs. -/
theorem atserias15_theorem_1_f2 {m n w : Nat} (A : F2Matrix m n) (b : Fin m → Bool)
    (hwt : ∀ i : Fin m, (rowSupport A i).length ≤ w)
    (huns : (f2LinearSystemCNF A b).Unsatisfiable) :
    ∃ π : DynamicSemiAlgCNFProof (w + 2) (f2LinearSystemCNF A b),
      π.length ≤ 10 ^ 3 * (n + 2) ^ 7 * (2 ^ w) ^ 3 ∧
      π.size ≤ 10 ^ 5 * (n + 2) ^ 11 * (2 ^ w) ^ 7 :=
  AtseriasF2GaussianCore.atserias15_theorem_1_f2 A b hwt huns

/-! ## Section 1: Prime-Field Gaussian Elimination (`Atserias15 Theorem 2`) -/

private theorem linCon_mem_spec {p w n : Nat} (con : CSPConstraint (linTemplate p w) n) :
    con.rel.arity ≤ w ∧ ∃ rhs : Fin p, con.rel = linRel p con.rel.arity rhs := by
  rcases con with ⟨rel, rel_mem, _⟩
  dsimp only [linTemplate] at rel_mem
  obtain ⟨r, hr, hR⟩ := List.mem_flatMap.mp rel_mem
  obtain ⟨rhs, _, rfl⟩ := List.mem_map.mp hR
  exact ⟨Nat.lt_succ_iff.mp (List.mem_range.mp hr), rhs, rfl⟩

private noncomputable def linConRHS {p w n : Nat} (con : CSPConstraint (linTemplate p w) n) : Fin p :=
  Classical.choose (linCon_mem_spec con).2

private theorem linCon_arity_le {p w n : Nat} (con : CSPConstraint (linTemplate p w) n) :
    con.rel.arity ≤ w :=
  (linCon_mem_spec con).1

private theorem linCon_holds_iff {p w n : Nat} (con : CSPConstraint (linTemplate p w) n)
    (τ : Fin con.rel.arity → Fin p) :
    con.rel.holds τ = decide (finSumNat τ % p = (linConRHS con).val) := by
  have hspec : con.rel = linRel p con.rel.arity (linConRHS con) :=
    Classical.choose_spec (linCon_mem_spec con).2
  have hfn : ∀ (r₁ r₂ : RelSymbol p) (h : r₁ = r₂) (f : Fin r₁.arity → Fin p),
      r₁.holds f = r₂.holds (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
    intro r₁ r₂ h f; subst h; rfl
  rw [hfn con.rel (linRel p con.rel.arity (linConRHS con)) hspec τ]
  rfl

private noncomputable def fpL {p w n : Nat} (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat) (J : List (Fin I.constraints.length)) (k : Nat) :
    MvPolynomial (Fin (n * p)) ℚ :=
  (1 / (p : ℚ)) •
    (((J.take k).map fun i => (u i : ℚ) • fpConSum I.constraints[i]).sum +
      ((J.drop k).map fun i =>
        MvPolynomial.C ((u i : ℚ) * ((linConRHS I.constraints[i]).val : ℚ))).sum)

private theorem fpXVal_deg_le {n p : Nat} (v : Fin n) :
    polyDeg (fpXVal (p := p) v) ≤ 1 := by
  dsimp only [fpXVal]
  refine polyDeg_list_sum_le _ 1 fun q hq => ?_
  obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hq
  exact le_trans (polyDeg_smul_le _ _) (polyDeg_X_le _)

private theorem fpConSum_deg_le {p w n : Nat} (con : CSPConstraint (linTemplate p w) n) :
    polyDeg (fpConSum con) ≤ 1 := by
  dsimp only [fpConSum]
  refine polyDeg_list_sum_le _ 1 fun q hq => ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
  exact fpXVal_deg_le (con.scope i)

private theorem fpL_deg_le {p w n : Nat} (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat) (J : List (Fin I.constraints.length)) (k : Nat) :
    polyDeg (fpL I u J k) ≤ 1 := by
  dsimp only [fpL]
  refine le_trans (polyDeg_smul_le _ _) (le_trans (polyDeg_add_le _ _) (max_le ?_ ?_))
  · refine polyDeg_list_sum_le _ 1 fun q hq => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    exact le_trans (polyDeg_smul_le _ _) (fpConSum_deg_le _)
  · refine polyDeg_list_sum_le _ 1 fun q hq => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    rw [polyDeg_C]; omega

private theorem fpXVal_termSize_le {n p : Nat} (v : Fin n) :
    polyTermSize (fpXVal (p := p) v) ≤ 2 * p := by
  dsimp only [fpXVal]
  refine le_trans (polyTermSize_list_sum_le _) ?_
  have hgo : ∀ ls : List (Fin p),
      ((ls.map fun ℓ => (ℓ.val : ℚ) • MvPolynomial.X (cspVar v ℓ)).map polyTermSize).sum ≤
        2 * ls.length := by
    intro ls; induction ls with
    | nil => simp
    | cons ℓ qs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := le_trans (polyTermSize_smul_le (ℓ.val : ℚ) (MvPolynomial.X (cspVar v ℓ)))
          (polyTermSize_X_le (cspVar v ℓ))
        omega
  simpa using hgo (List.finRange p)

private theorem fpConSum_termSize_le {p w n : Nat} (con : CSPConstraint (linTemplate p w) n) :
    polyTermSize (fpConSum con) ≤ 2 * w * p := by
  dsimp only [fpConSum]
  refine le_trans (polyTermSize_list_sum_le _) ?_
  have hgo : ∀ is : List (Fin con.rel.arity),
      ((is.map fun i => (fpXVal (p := p) (con.scope i) :
        MvPolynomial (Fin (n * p)) ℚ)).map polyTermSize).sum ≤ is.length * (2 * p) := by
    intro is; induction is with
    | nil => simp
    | cons i qs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [Nat.succ_mul qs.length]
        have := fpXVal_termSize_le (p := p) (con.scope i)
        omega
  have h1 := hgo (List.finRange con.rel.arity)
  rw [List.length_finRange] at h1
  have hm := Nat.mul_le_mul_right (2 * p) (linCon_arity_le con)
  have hring : w * (2 * p) = 2 * w * p := by ring
  omega

private theorem fpL_termSize_le {p w n : Nat} (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat) (J : List (Fin I.constraints.length)) (k : Nat)
    (hJ : J.length ≤ n + 1) :
    polyTermSize (fpL I u J k) ≤ 2 * (n + 1) * w * p + n + 1 := by
  dsimp only [fpL]
  refine le_trans (polyTermSize_smul_le _ _) (le_trans (polyTermSize_add_le _ _) ?_)
  have htake : (J.take k).length ≤ n + 1 :=
    le_trans (by rw [List.length_take]; exact Nat.min_le_right k J.length) hJ
  have hdrop : (J.drop k).length ≤ n + 1 :=
    le_trans (by rw [List.length_drop]; exact Nat.sub_le J.length k) hJ
  have h1 : polyTermSize ((J.take k).map fun i => (u i : ℚ) • fpConSum I.constraints[i]).sum ≤
      2 * (n + 1) * w * p := by
    refine le_trans (polyTermSize_list_sum_le _) ?_
    have hgo : ∀ js : List (Fin I.constraints.length),
        ((js.map fun i => (u i : ℚ) • fpConSum I.constraints[i]).map polyTermSize).sum ≤
          js.length * (2 * w * p) := by
      intro js; induction js with
      | nil => simp
      | cons i qs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [Nat.succ_mul qs.length]
          have hcs := le_trans (polyTermSize_smul_le (u i : ℚ) (fpConSum I.constraints[i]))
            (fpConSum_termSize_le I.constraints[i])
          omega
    have hmul := Nat.mul_le_mul_right (2 * w * p) htake
    have hring : (n + 1) * (2 * w * p) = 2 * (n + 1) * w * p := by ring
    exact le_trans (hgo _) (by omega)
  have h2 : polyTermSize ((J.drop k).map fun i =>
        (MvPolynomial.C ((u i : ℚ) * ((linConRHS I.constraints[i]).val : ℚ)) :
          MvPolynomial (Fin (n * p)) ℚ)).sum ≤ n + 1 := by
    refine le_trans (polyTermSize_list_sum_le _) ?_
    have hgo : ∀ js : List (Fin I.constraints.length),
        ((js.map fun i => (MvPolynomial.C ((u i : ℚ) * ((linConRHS I.constraints[i]).val : ℚ)) :
          MvPolynomial (Fin (n * p)) ℚ)).map polyTermSize).sum ≤ js.length := by
      intro js; induction js with
      | nil => simp
      | cons i qs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have := polyTermSize_C_le (N := n * p)
            ((u i : ℚ) * ((linConRHS I.constraints[i]).val : ℚ))
          omega
    exact le_trans (hgo _) hdrop
  omega

private theorem ghpQuad_fpL_termSize_le {p w n : Nat} (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat) (J : List (Fin I.constraints.length)) (k : Nat)
    (hJ : J.length ≤ n + 1) (hp : 1 ≤ p) (c : Int) :
    polyTermSize (ghpQuad (fpL I u J k) c) ≤ 16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 := by
  dsimp only [ghpQuad]
  have hfp := fpL_termSize_le I u J k hJ
  have hL_bnd : polyTermSize (fpL I u J k) + 1 ≤ 4 * (n + 2) * (w + 2) * p := by
    have h1 : (n + 1) * w ≤ (n + 2) * (w + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 2 * (n + 1) * w * p ≤ 2 * (n + 2) * (w + 2) * p := by
      have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right p h1)
      have hl : 2 * ((n + 1) * w * p) = 2 * (n + 1) * w * p := by ring
      have hr : 2 * ((n + 2) * (w + 2) * p) = 2 * (n + 2) * (w + 2) * p := by ring
      omega
    have h3 : n + 2 ≤ (n + 2) * (w + 2) * p := by
      have hm := Nat.mul_le_mul_left (n + 2) (Nat.mul_pos (by omega : 0 < w + 2) hp)
      have hr : (n + 2) * ((w + 2) * p) = (n + 2) * (w + 2) * p := by ring
      omega
    have h4 : 4 * (n + 2) * (w + 2) * p =
        2 * (n + 2) * (w + 2) * p + (n + 2) * (w + 2) * p + (n + 2) * (w + 2) * p := by ring
    omega
  have h1 : polyTermSize (fpL I u J k - MvPolynomial.C (c : ℚ)) ≤ 4 * (n + 2) * (w + 2) * p :=
    le_trans (polyTermSize_sub_le _ _) (Nat.add_le_add_left (polyTermSize_C_le _) _ |>.trans hL_bnd)
  have h2 : polyTermSize (fpL I u J k - MvPolynomial.C ((c : ℚ) + 1)) ≤
      4 * (n + 2) * (w + 2) * p :=
    le_trans (polyTermSize_sub_le _ _) (Nat.add_le_add_left (polyTermSize_C_le _) _ |>.trans hL_bnd)
  have hm := le_trans (polyTermSize_mul_le _ _) (Nat.mul_le_mul h1 h2)
  have hring : 4 * (n + 2) * (w + 2) * p * (4 * (n + 2) * (w + 2) * p) =
      16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 := by ring
  omega

private theorem fpL_succ_sub {p w n : Nat} (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat) (J : List (Fin I.constraints.length))
    {k : Nat} (hk : k < J.length) :
    fpL I u J (k + 1) - fpL I u J k =
      ((u J[k] : ℚ) / (p : ℚ)) •
        (fpConSum I.constraints[J[k]] - MvPolynomial.C ((linConRHS I.constraints[J[k]]).val : ℚ)) := by
  dsimp only [fpL]
  have htake : J.take (k + 1) = J.take k ++ [J[k]] := List.take_succ_eq_append_getElem hk
  have hdrop : J.drop k = J[k] :: J.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [htake, hdrop, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
    List.map_cons, List.sum_cons]
  simp only [smul_add, map_mul, ← MvPolynomial.smul_eq_C_mul]
  rw [smul_sub, smul_smul, smul_smul]
  have hdiv : (1 / (p : ℚ)) * (u J[k] : ℚ) = (u J[k] : ℚ) / (p : ℚ) := by ring
  rw [hdiv]
  abel

private noncomputable def fpBranchQτ {p w n : Nat}
    (con : CSPConstraint (linTemplate p w) n) (τ : Fin con.rel.arity → Fin p) : Nat :=
  (finSumNat τ - (linConRHS con).val) / p

private noncomputable def fpBranchCNext {p w n : Nat}
    (I : CSPInstance (linTemplate p w) n) (u : Fin I.constraints.length → Nat)
    (j : Fin I.constraints.length) (c : Nat)
    (τ : Fin I.constraints[j].rel.arity → Fin p) : Nat :=
  c + u j * fpBranchQτ I.constraints[j] τ

private noncomputable def fpBranchQ {p w n : Nat}
    (I : CSPInstance (linTemplate p w) n) (u : Fin I.constraints.length → Nat)
    (J : List (Fin I.constraints.length)) {k : Nat} (hk : k < J.length) (c : Nat)
    (τ : Fin I.constraints[J[k]].rel.arity → Fin p) : MvPolynomial (Fin (n * p)) ℚ :=
  -((u J[k] : ℚ) / (p : ℚ)) • ((fpL I u J k - MvPolynomial.C (c : ℚ)) +
    (fpL I u J (k + 1) - MvPolynomial.C (fpBranchCNext I u J[k] c τ : ℚ) - 1))

private theorem fpQuad_shift_eq {p w n : Nat} (hp : 1 ≤ p)
    (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat) (J : List (Fin I.constraints.length))
    {k : Nat} (hk : k < J.length) (c : Nat)
    (τ : Fin I.constraints[J[k]].rel.arity → Fin p)
    (hmatch : I.constraints[J[k]].rel.holds τ = true) :
    ghpQuad (fpL I u J (k + 1)) (fpBranchCNext I u J[k] c τ : Int) +
      (fpConSum I.constraints[J[k]] - MvPolynomial.C (finSumNat τ : ℚ)) *
        fpBranchQ I u J hk c τ =
      ghpQuad (fpL I u J k) (c : Int) := by
  let con := I.constraints[J[k]]
  let rhs := linConRHS con
  let qτ := fpBranchQτ con τ
  let cNext := fpBranchCNext I u J[k] c τ
  let Q := fpBranchQ I u J hk c τ
  have hmod : finSumNat τ % p = rhs.val := by
    dsimp only [rhs, con]
    rw [linCon_holds_iff] at hmatch
    exact of_decide_eq_true hmatch
  have hrhs_le : rhs.val ≤ finSumNat τ := hmod ▸ Nat.mod_le _ _
  have hdvd : p ∣ finSumNat τ - rhs.val := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_div (finSumNat τ) p, hmod]
    have heq : rhs.val + p * (finSumNat τ / p) - rhs.val = p * (finSumNat τ / p) := by omega
    rw [heq, Nat.mul_mod_right]
  have hmul_q : p * qτ = finSumNat τ - rhs.val := Nat.mul_div_cancel' hdvd
  have hc_cast : (cNext : ℚ) = (c : ℚ) + ((u J[k] : ℚ) / (p : ℚ)) *
      ((finSumNat τ : ℚ) - (rhs.val : ℚ)) := by
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    dsimp only [cNext, fpBranchCNext]
    have hnat_q : (p : ℚ) * (qτ : ℚ) = (finSumNat τ : ℚ) - (rhs.val : ℚ) := by
      have hm1 : ((p * qτ : Nat) : ℚ) = ((finSumNat τ - rhs.val : Nat) : ℚ) := by
        exact_mod_cast hmul_q
      rw [Nat.cast_mul, Nat.cast_sub hrhs_le] at hm1
      exact hm1
    have hqτ_def : fpBranchQτ I.constraints[J[k]] τ = qτ := rfl
    rw [hqτ_def]
    push_cast
    rw [← hnat_q]
    field_simp [hp0]
  have hdiff_BA : (fpL I u J (k + 1) - MvPolynomial.C (cNext : ℚ)) -
      (fpL I u J k - MvPolynomial.C (c : ℚ)) =
      ((u J[k] : ℚ) / (p : ℚ)) • (fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) := by
    have hsub := fpL_succ_sub I u J hk
    calc
      (fpL I u J (k + 1) - MvPolynomial.C (cNext : ℚ)) - (fpL I u J k - MvPolynomial.C (c : ℚ))
          = (fpL I u J (k + 1) - fpL I u J k) -
              MvPolynomial.C ((cNext : ℚ) - (c : ℚ)) := by rw [map_sub]; ring
      _ = ((u J[k] : ℚ) / (p : ℚ)) • (fpConSum con - MvPolynomial.C (rhs.val : ℚ)) -
              MvPolynomial.C (((u J[k] : ℚ) / (p : ℚ)) *
                ((finSumNat τ : ℚ) - (rhs.val : ℚ))) := by
            rw [hsub, hc_cast, add_sub_cancel_left]
      _ = ((u J[k] : ℚ) / (p : ℚ)) • (fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) := by
            rw [map_mul, ← MvPolynomial.smul_eq_C_mul, ← smul_sub]
            congr 1
            rw [map_sub]
            ring
  have hB : fpL I u J (k + 1) - MvPolynomial.C (cNext : ℚ) =
      (fpL I u J k - MvPolynomial.C (c : ℚ)) +
        ((u J[k] : ℚ) / (p : ℚ)) • (fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) := by
    rw [← hdiff_BA]; ring
  change ghpQuad (fpL I u J (k + 1)) (cNext : Int) +
      (fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) * Q =
    ghpQuad (fpL I u J k) (c : Int)
  dsimp only [ghpQuad, Q, fpBranchQ]
  change _ + _ * (-((u J[k] : ℚ) / (p : ℚ)) • ((fpL I u J k - MvPolynomial.C (c : ℚ)) +
    (fpL I u J (k + 1) - MvPolynomial.C (cNext : ℚ) - 1))) = _
  have hcc1 : (MvPolynomial.C ((cNext : Int) : ℚ) : MvPolynomial (Fin (n * p)) ℚ) =
      MvPolynomial.C (cNext : ℚ) := by
    rw [Int.cast_natCast]
  have hcc2 : (MvPolynomial.C (((cNext : Int) : ℚ) + 1) : MvPolynomial (Fin (n * p)) ℚ) =
      MvPolynomial.C (cNext : ℚ) + 1 := by
    rw [Int.cast_natCast, map_add, map_one]
  have hcc3 : (MvPolynomial.C ((c : Int) : ℚ) : MvPolynomial (Fin (n * p)) ℚ) =
      MvPolynomial.C (c : ℚ) := by
    rw [Int.cast_natCast]
  have hcc4 : (MvPolynomial.C (((c : Int) : ℚ) + 1) : MvPolynomial (Fin (n * p)) ℚ) =
      MvPolynomial.C (c : ℚ) + 1 := by
    rw [Int.cast_natCast, map_add, map_one]
  rw [hcc1, hcc2, hcc3, hcc4]
  have hB' : fpL I u J (k + 1) - (MvPolynomial.C (cNext : ℚ) + 1) =
      (fpL I u J (k + 1) - MvPolynomial.C (cNext : ℚ)) - 1 := by ring
  have hA' : fpL I u J k - (MvPolynomial.C (c : ℚ) + 1) =
      (fpL I u J k - MvPolynomial.C (c : ℚ)) - 1 := by ring
  rw [hB', hA', hB, neg_smul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
  generalize MvPolynomial.C ((u J[k] : ℚ) / (p : ℚ)) = rat
  generalize fpL I u J k - MvPolynomial.C (c : ℚ) = A₀
  generalize fpConSum con - MvPolynomial.C (finSumNat τ : ℚ) = D₀
  ring

private def fpOcc {p w n : Nat} (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat) (J : List (Fin I.constraints.length)) (v : Fin n) : Nat :=
  (J.map fun i =>
    u i * (List.finRange I.constraints[i].rel.arity).countP
      fun t => decide (I.constraints[i].scope t = v)).sum

private theorem fpConSum_eq_sum_countP {p w n : Nat}
    (con : CSPConstraint (linTemplate p w) n) :
    fpConSum con = ((List.finRange n).map fun v =>
      (((List.finRange con.rel.arity).countP fun t => decide (con.scope t = v) : Nat) : ℚ) •
        fpXVal v).sum := by
  dsimp only [fpConSum]
  have hite : ∀ (v₀ : Fin n),
      ((List.finRange n).map fun v => if v₀ = v then (fpXVal (p := p) v) else 0).sum =
        fpXVal v₀ := by
    intro v₀
    have hgen : ∀ (vs : List (Fin n)), vs.Nodup →
        (vs.map fun v => if v₀ = v then (fpXVal (p := p) v) else 0).sum =
          if v₀ ∈ vs then fpXVal v₀ else 0 := by
      intro vs hnd
      induction vs with
      | nil => simp
      | cons v vs ih =>
          obtain ⟨hvn, hvs⟩ := List.nodup_cons.mp hnd
          rw [List.map_cons, List.sum_cons, ih hvs]
          by_cases hv : v₀ = v
          · subst hv; simp [hvn]
          · have hmem : (v₀ ∈ v :: vs) ↔ (v₀ ∈ vs) := by
              simp [List.mem_cons, hv]
            simp [hv, hmem]
    simpa [List.mem_finRange] using hgen (List.finRange n) (List.nodup_finRange n)
  have hgo : ∀ ts : List (Fin con.rel.arity),
      (ts.map fun t => fpXVal (p := p) (con.scope t)).sum =
        ((List.finRange n).map fun v =>
          ((ts.countP fun t => decide (con.scope t = v) : Nat) : ℚ) • fpXVal v).sum := by
    intro ts
    induction ts with
    | nil => simp
    | cons t rest ih =>
        rw [List.map_cons, List.sum_cons, ih]
        have hstep : ((List.finRange n).map fun v =>
            (((t :: rest).countP fun t' => decide (con.scope t' = v) : Nat) : ℚ) •
              fpXVal (p := p) v).sum =
            ((List.finRange n).map fun v =>
              if con.scope t = v then (fpXVal (p := p) v) else 0).sum +
            ((List.finRange n).map fun v =>
              ((rest.countP fun t' => decide (con.scope t' = v) : Nat) : ℚ) •
                fpXVal (p := p) v).sum := by
          clear ih
          induction (List.finRange n) with
          | nil => simp
          | cons v vs ihv =>
              rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
                List.map_cons, List.sum_cons, ihv, List.countP_cons]
              by_cases hc : con.scope t = v
              · simp only [hc, decide_true, ↓reduceIte]
                push_cast
                rw [add_smul, one_smul]
                abel
              · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                abel
        rw [hstep, hite (con.scope t)]
  exact hgo (List.finRange con.rel.arity)

private theorem fpL_base_eq_ghpLin {p w n : Nat} (hp : 1 ≤ p)
    (I : CSPInstance (linTemplate p w) n) (u : Fin I.constraints.length → Nat)
    (J : List (Fin I.constraints.length))
    (hdiv : ∀ v : Fin n, p ∣ fpOcc I u J v) :
    let terms := ((List.finRange n).flatMap fun v =>
      (List.finRange p).map fun a => (cspVar v a, (((fpOcc I u J v / p) * a.val : Nat) : Int))).filter
        fun t => decide (t.2 ≠ 0)
    fpL I u J J.length = ghpLin (unaryTermsOfIntVec terms) := by
  intro terms
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have h1 : fpL I u J J.length =
      ((List.finRange n).map fun v => ((fpOcc I u J v / p : Nat) : ℚ) • fpXVal v).sum := by
    dsimp only [fpL]
    simp only [List.drop_length, List.take_length, List.map_nil, List.sum_nil, add_zero]
    have hcomm : (J.map fun i => (u i : ℚ) • fpConSum I.constraints[i]).sum =
        ((List.finRange n).map fun v => (fpOcc I u J v : ℚ) • fpXVal v).sum := by
      clear hdiv
      induction J with
      | nil => simp [fpOcc]
      | cons i js ih =>
          rw [List.map_cons, List.sum_cons, ih, fpConSum_eq_sum_countP I.constraints[i]]
          have hsmul_l : ∀ (l : List (Fin n)) (c : ℚ) (f : Fin n → ℚ),
              c • (l.map fun v => f v • fpXVal (p := p) v).sum =
                (l.map fun v => (c * f v) • fpXVal v).sum := by
            intro l c f
            induction l with
            | nil => simp
            | cons v vs ihv =>
                simp only [List.map_cons, List.sum_cons, smul_add, ihv, smul_smul]
          rw [hsmul_l (List.finRange n) (u i : ℚ)]
          have hadd_l : ∀ (l : List (Fin n)) (f g : Fin n → ℚ),
              (l.map fun v => f v • fpXVal (p := p) v).sum +
                (l.map fun v => g v • fpXVal (p := p) v).sum =
                (l.map fun v => (f v + g v) • fpXVal (p := p) v).sum := by
            intro l f g
            induction l with
            | nil => simp
            | cons v vs ihv =>
                simp only [List.map_cons, List.sum_cons]
                rw [add_smul, ← ihv]
                abel
          rw [hadd_l (List.finRange n)]
          congr 1
          refine List.map_congr_left fun v _ => ?_
          dsimp only [fpOcc]
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
    rw [hcomm]
    have hsmul_fin : ∀ (l : List (Fin n)),
        (1 / (p : ℚ)) • (l.map fun v => (fpOcc I u J v : ℚ) • fpXVal (p := p) v).sum =
          (l.map fun v => (((1 / (p : ℚ)) * (fpOcc I u J v : ℚ)) • fpXVal v)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons v vs ih => simp only [List.map_cons, List.sum_cons, smul_add, ih, smul_smul]
    rw [hsmul_fin]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    have hdiv_q : (fpOcc I u J v : ℚ) = (p : ℚ) * ((fpOcc I u J v / p : Nat) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' (hdiv v)).symm
    rw [hdiv_q]
    congr 1
    rw [one_div, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
  rw [h1, ghpLin_unaryTermsOfIntVec]
  have hflt : (terms.map fun t => (t.2 : ℚ) • (MvPolynomial.X t.1 : MvPolynomial (Fin (n * p)) ℚ)).sum =
      (((List.finRange n).flatMap fun v => (List.finRange p).map fun a =>
        (cspVar v a, (((fpOcc I u J v / p) * a.val : Nat) : Int))).map fun t =>
          (t.2 : ℚ) • (MvPolynomial.X t.1 : MvPolynomial (Fin (n * p)) ℚ)).sum := by
    dsimp only [terms]
    clear h1 hdiv
    induction ((List.finRange n).flatMap fun v => (List.finRange p).map fun a =>
        (cspVar v a, (((fpOcc I u J v / p) * a.val : Nat) : Int))) with
    | nil => simp
    | cons t ts ih =>
        rw [List.filter_cons]
        by_cases ht : t.2 = 0
        · have hd : decide (t.2 ≠ 0) = false := decide_eq_false (not_not.mpr ht)
          simp only [hd, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
          have h0 : (t.2 : ℚ) = 0 := by exact_mod_cast ht
          simp [h0]
        · have hd : decide (t.2 ≠ 0) = true := decide_eq_true ht
          simp only [hd, ↓reduceIte, List.map_cons, List.sum_cons, ih]
  rw [hflt]
  clear hflt h1 hdiv
  have hlist : ∀ (vs : List (Fin n)),
      (vs.map fun v => ((fpOcc I u J v / p : Nat) : ℚ) • fpXVal (p := p) v).sum =
      ((vs.flatMap fun v => (List.finRange p).map fun a =>
        (cspVar v a, (((fpOcc I u J v / p) * a.val : Nat) : Int))).map fun t =>
          (t.2 : ℚ) • (MvPolynomial.X t.1 : MvPolynomial (Fin (n * p)) ℚ)).sum := by
    intro vs
    induction vs with
    | nil => simp
    | cons v vs ihv =>
        rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ihv]
        congr 1
        dsimp only [fpXVal]
        have hsmul_p : ∀ ls : List (Fin p),
            ((fpOcc I u J v / p : Nat) : ℚ) •
              (ls.map fun a => (a.val : ℚ) • MvPolynomial.X (cspVar v a)).sum =
              ((ls.map fun a =>
                (cspVar v a, (((fpOcc I u J v / p) * a.val : Nat) : Int))).map fun t =>
                  (t.2 : ℚ) • (MvPolynomial.X t.1 : MvPolynomial (Fin (n * p)) ℚ)).sum := by
          intro ls
          induction ls with
          | nil => simp
          | cons a as iha =>
              simp only [List.map_cons, List.sum_cons, smul_add, iha, smul_smul]
              congr 2
              push_cast
              rfl
        exact hsmul_p (List.finRange p)
  exact hlist (List.finRange n)

private theorem fpL_base_terms_len_le {p w n : Nat}
    (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat) (hu : ∀ i, u i < p)
    (J : List (Fin I.constraints.length)) (hJ : J.length ≤ n + 1) :
    let terms := ((List.finRange n).flatMap fun v =>
      (List.finRange p).map fun a => (cspVar v a, (((fpOcc I u J v / p) * a.val : Nat) : Int))).filter
        fun t => decide (t.2 ≠ 0)
    (unaryTermsOfIntVec terms).length ≤ (n + 1) ^ 2 * (w + 1) * p ^ 2 := by
  intro terms
  rw [unaryTermsOfIntVec_length]
  have hflt : (terms.map fun t => t.2.natAbs).sum ≤
      (((List.finRange n).flatMap fun v => (List.finRange p).map fun a =>
        (cspVar v a, (((fpOcc I u J v / p) * a.val : Nat) : Int))).map fun t => t.2.natAbs).sum := by
    dsimp only [terms]
    induction ((List.finRange n).flatMap fun v => (List.finRange p).map fun a =>
        (cspVar v a, (((fpOcc I u J v / p) * a.val : Nat) : Int))) with
    | nil => simp
    | cons t ts ih =>
        rw [List.filter_cons]
        split_ifs <;> simp only [List.map_cons, List.sum_cons] <;> omega
  have hocc_le : ∀ v : Fin n, fpOcc I u J v / p ≤ (n + 1) * w := by
    intro v
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · rw [Nat.div_le_iff_le_mul_add_pred hp]
      have h1 : fpOcc I u J v ≤ J.length * (p * w) := by
        dsimp only [fpOcc]
        have hgo : ∀ js : List (Fin I.constraints.length),
            (js.map fun i => u i * (List.finRange I.constraints[i].rel.arity).countP
              fun t => decide (I.constraints[i].scope t = v)).sum ≤ js.length * (p * w) := by
          intro js; induction js with
          | nil => simp
          | cons i qs ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
              have hcnt : (List.finRange I.constraints[i].rel.arity).countP
                  (fun t => decide (I.constraints[i].scope t = v)) ≤ w := by
                have hc := List.countP_le_length (l := List.finRange I.constraints[i].rel.arity)
                  (p := fun t => decide (I.constraints[i].scope t = v))
                rw [List.length_finRange] at hc
                exact le_trans hc (linCon_arity_le _)
              have hm := Nat.mul_le_mul (Nat.le_of_lt (hu i)) hcnt
              omega
        exact hgo J
      have hm := Nat.mul_le_mul_right (p * w) hJ
      have hring : (n + 1) * (p * w) = p * ((n + 1) * w) := by ring
      omega
  have hgo_v : ∀ vs : List (Fin n),
      ((vs.flatMap fun v => (List.finRange p).map fun a =>
        (cspVar v a, (((fpOcc I u J v / p) * a.val : Nat) : Int))).map fun t => t.2.natAbs).sum ≤
        vs.length * ((n + 1) * w * p ^ 2) := by
    intro vs; induction vs with
    | nil => simp
    | cons v vs ih =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons, Nat.succ_mul]
        have hinner : ∀ as : List (Fin p),
            ((as.map fun a => (cspVar v a, (((fpOcc I u J v / p) * a.val : Nat) : Int))).map
              fun t => t.2.natAbs).sum ≤ as.length * ((n + 1) * w * p) := by
          intro as; induction as with
          | nil => simp
          | cons a rest iha =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natAbs_natCast]
              rw [Nat.succ_mul rest.length]
              have ha : a.val ≤ p := Nat.le_of_lt a.isLt
              have hm := Nat.mul_le_mul (hocc_le v) ha
              omega
        have hi := hinner (List.finRange p)
        rw [List.length_finRange] at hi
        have hring : p * ((n + 1) * w * p) = (n + 1) * w * p ^ 2 := by ring
        omega
  have hall := le_trans hflt (hgo_v (List.finRange n))
  rw [List.length_finRange] at hall
  have h1 : n ≤ n + 1 := Nat.le_succ n
  have h2 : w ≤ w + 1 := Nat.le_succ w
  have hm := Nat.mul_le_mul h1 (Nat.mul_le_mul (Nat.mul_le_mul_left (n + 1) h2) (le_refl (p ^ 2)))
  have hring : (n + 1) * ((n + 1) * (w + 1) * p ^ 2) = (n + 1) ^ 2 * (w + 1) * p ^ 2 := by ring
  omega

private theorem fpL_base_terms_empty_of_w0 {p n : Nat}
    (I : CSPInstance (linTemplate p 0) n) (u : Fin I.constraints.length → Nat)
    (J : List (Fin I.constraints.length)) :
    let terms := ((List.finRange n).flatMap fun v =>
      (List.finRange p).map fun a => (cspVar v a, (((fpOcc I u J v / p) * a.val : Nat) : Int))).filter
        fun t => decide (t.2 ≠ 0)
    unaryTermsOfIntVec terms = [] := by
  intro terms
  have hocc0 : ∀ v : Fin n, fpOcc I u J v = 0 := by
    intro v
    dsimp only [fpOcc]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    have ha0 : I.constraints[i].rel.arity = 0 := Nat.le_zero.mp (linCon_arity_le _)
    have hcnt : (List.finRange I.constraints[i].rel.arity).countP
        (fun t => decide (I.constraints[i].scope t = v)) = 0 := by
      have hc := List.countP_le_length (l := List.finRange I.constraints[i].rel.arity)
        (p := fun t => decide (I.constraints[i].scope t = v))
      have hlen : (List.finRange I.constraints[i].rel.arity).length = 0 := by
        rw [List.length_finRange, ha0]
      omega
    rw [hcnt, mul_zero]
  have hnil : terms = [] := by
    refine List.filter_eq_nil_iff.mpr fun t ht => ?_
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp ht
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hv
    rw [← ha]
    simp [hocc0 v]
  simp [hnil, unaryTermsOfIntVec]

private noncomputable def fpCMax (n w p k : Nat) : Nat :=
  (n + 1) * p + k * (p * w)

private noncomputable def fpBranchSteps (n w p : Nat) : Nat :=
  80 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 + 2 * (w + 3) ^ 2 + 20

private noncomputable def fpBranchSize (n w p : Nat) : Nat :=
  10 ^ 5 * (n + 2) ^ 4 * (w + 2) ^ 4 * p ^ 4 * 3 ^ w

private theorem fp_3_pow_le_prime_pow2 {p w : Nat} (hp : 2 ≤ p) : 3 ^ w ≤ p ^ (2 * w) := by
  have h1 : 3 ≤ p ^ 2 := by
    have hm : 4 ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul hp hp
    omega
  calc
    3 ^ w ≤ (p ^ 2) ^ w := Nat.pow_le_pow_left h1 w
    _ = p ^ (2 * w) := by rw [← pow_mul]

private theorem fp_mulq_st_arith (r n w p S0 S1 S2 Qsz : Nat)
    (hr : r ≤ w) (hp : 1 ≤ p)
    (h1 : S1 ≤ S0 + (4 * r ^ 2 * p + 12 * r * p + 12 * r + 4))
    (h2 : S2 ≤ S1 + (4 * Qsz + 2)) (hQ : Qsz ≤ 8 * (n + 2) * (w + 2) * p) :
    S2 ≤ S0 + (16 * (w + 2) ^ 2 * p + 32 * (n + 2) * (w + 2) * p + 6) := by
  have hr2 : r ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left hr 2
  have hrm : r * p ≤ w * p := Nat.mul_le_mul_right p hr
  have h12r : 12 * r ≤ 12 * w * p := by
    have h1 := Nat.mul_le_mul_left 12 (le_trans hr (Nat.le_mul_of_pos_right w hp))
    have h2 : 12 * (w * p) = 12 * w * p := by ring
    omega
  have hw2 : 4 * r ^ 2 * p + 12 * r * p + 12 * r + 4 ≤ 16 * (w + 2) ^ 2 * p := by
    have h4 : r ^ 2 * p ≤ w ^ 2 * p := Nat.mul_le_mul_right p hr2
    have h4p : 4 ≤ 4 * p := Nat.mul_le_mul_left 4 hp
    have heq1 : 4 * r ^ 2 * p = 4 * (r ^ 2 * p) := by ring
    have heq2 : 4 * w ^ 2 * p = 4 * (w ^ 2 * p) := by ring
    have heq3 : 16 * w ^ 2 * p = 16 * (w ^ 2 * p) := by ring
    have heq4 : 12 * r * p = 12 * (r * p) := by ring
    have heq5 : 12 * w * p = 12 * (w * p) := by ring
    have heq6 : 64 * w * p = 64 * (w * p) := by ring
    have hpoly : 16 * (w + 2) ^ 2 = 16 * w ^ 2 + 64 * w + 64 := by ring
    have hm : 16 * (w + 2) ^ 2 * p = 16 * w ^ 2 * p + 64 * w * p + 64 * p := by rw [hpoly]; ring
    omega
  have hq4 : 4 * Qsz ≤ 32 * (n + 2) * (w + 2) * p := by
    have hm := Nat.mul_le_mul_left 4 hQ
    have heq : 4 * (8 * (n + 2) * (w + 2) * p) = 32 * (n + 2) * (w + 2) * p := by ring
    omega
  omega

private theorem fp_mulq_sz_arith (r n w p S0 S1 S2 Qsz Lsz : Nat)
    (hr : r ≤ w) (hp : 1 ≤ p)
    (h1 : S1 ≤ S0 + p ^ 2 * (110 * (r + 1) ^ 2 * 3 ^ r + 210 * r + 16))
    (h2 : S2 ≤ S1 + (4 * Qsz + 2) * (2 * Qsz * Lsz + 2))
    (hQ : Qsz ≤ 8 * (n + 2) * (w + 2) * p)
    (hL : Lsz ≤ 2 * (w + 2) * p * 3 ^ w) :
    S2 ≤ S0 + (340 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w +
      2500 * (n + 2) ^ 2 * (w + 2) ^ 3 * p ^ 3 * 3 ^ w) := by
  have h3rw : 3 ^ r ≤ 3 ^ w := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr
  have h3w_pos : 1 ≤ 3 ^ w := Nat.pow_pos (by decide : 0 < 3)
  let A := (w + 2) ^ 2 * 3 ^ w
  have hA : p ^ 2 * (110 * (r + 1) ^ 2 * 3 ^ r + 210 * r + 16) ≤
      340 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w := by
    have hr1 : (r + 1) ^ 2 ≤ (w + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h110 : 110 * (r + 1) ^ 2 * 3 ^ r ≤ 110 * A := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 110 hr1) h3rw
      have hr : 110 * (w + 2) ^ 2 * 3 ^ w = 110 * A := by dsimp [A]; ring
      omega
    have h210 : 210 * r + 16 ≤ 230 * A := by
      have hw : w + 2 ≤ (w + 2) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
      have hww : 210 * r + 16 ≤ 230 * (w + 2) ^ 2 := by omega
      dsimp [A]
      simpa only [Nat.mul_assoc] using le_trans hww (Nat.le_mul_of_pos_right (230 * (w + 2) ^ 2) h3w_pos)
    have hsum : 110 * (r + 1) ^ 2 * 3 ^ r + 210 * r + 16 ≤ 340 * A := by omega
    have hm := Nat.mul_le_mul_left (p ^ 2) hsum
    have hring : p ^ 2 * (340 * A) = 340 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w := by dsimp [A]; ring
    omega
  let B := (n + 2) * (w + 2) * p
  let C := (n + 2) * (w + 2) ^ 2 * p ^ 2 * 3 ^ w
  let D := (n + 2) ^ 2 * (w + 2) ^ 3 * p ^ 3 * 3 ^ w
  have hnp : 1 ≤ B := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hp
  have hC_pos : 1 ≤ C :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
      (Nat.pow_pos hp)) h3w_pos
  have hQ' : Qsz ≤ 8 * B := by dsimp [B]; simpa only [Nat.mul_assoc] using hQ
  have hc1 : 4 * Qsz + 2 ≤ 34 * B := by omega
  have hc2 : 2 * Qsz * Lsz + 2 ≤ 34 * C := by
    have hm := Nat.mul_le_mul (by omega : 2 * Qsz ≤ 16 * B) hL
    have hring1 : 16 * B * (2 * (w + 2) * p * 3 ^ w) = 32 * C := by dsimp [B, C]; ring
    omega
  have hm := Nat.mul_le_mul hc1 hc2
  have hring2 : 34 * B * (34 * C) = 1156 * D := by dsimp [B, C, D]; ring
  have h1156 : 1156 * D ≤ 2500 * D := Nat.mul_le_mul_right D (by decide : 1156 ≤ 2500)
  have hD_eq : 2500 * D = 2500 * (n + 2) ^ 2 * (w + 2) ^ 3 * p ^ 3 * 3 ^ w := by dsimp [D]; ring
  omega

private noncomputable def buildFpBranchMulQ {p w n : Nat}
    (hp : 1 ≤ p) (I : CSPInstance (linTemplate p w) n)
    (con : CSPConstraint (linTemplate p w) n)
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) (w + 2))
    (τ : Fin con.rel.arity → Fin p) (Q : MvPolynomial (Fin (n * p)) ℚ)
    (hQ_deg : polyDeg Q ≤ 1) (hQ_sz : polyTermSize Q ≤ 8 * (n + 2) * (w + 2) * p) :
    SemiAlgEqExt S (Q * ((fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) * tightPoly con τ))
      (16 * (w + 2) ^ 2 * p + 32 * (n + 2) * (w + 2) * p + 6)
      (340 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w + 2500 * (n + 2) ^ 2 * (w + 2) ^ 3 * p ^ 3 * 3 ^ w) := by
  have hr_w : con.rel.arity ≤ w := linCon_arity_le con
  let e7 := atserias15_lemma_7_tight S con τ (by omega)
  have h7_deg : polyDeg ((fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) * tightPoly con τ) +
      polyDeg Q ≤ w + 2 := by
    have hm := polyDeg_mul_le (fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) (tightPoly con τ)
    have hd1 := le_trans (polyDeg_sub_le (fpConSum con) (MvPolynomial.C (finSumNat τ : ℚ)))
      (max_le (fpConSum_deg_le con) (by rw [polyDeg_C]; omega))
    have hd2 := tightScopePoly_deg_le con.scope τ
    change polyDeg (tightPoly con τ) ≤ con.rel.arity at hd2
    omega
  let eMulQ := e7.state.extMulEqByPoly e7.pos_lt e7.neg_lt e7.pos_eq e7.neg_eq Q h7_deg
  have hL_sz : polyTermSize ((fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) * tightPoly con τ) ≤
      2 * (w + 2) * p * 3 ^ w := by
    have hm := polyTermSize_mul_le (fpConSum con - MvPolynomial.C (finSumNat τ : ℚ)) (tightPoly con τ)
    have hsub := le_trans (polyTermSize_sub_le (fpConSum con) (MvPolynomial.C (finSumNat τ : ℚ)))
      (Nat.add_le_add (fpConSum_termSize_le con) (polyTermSize_C_le _))
    have h1 : 2 * w * p + 1 ≤ 2 * (w + 2) * p := by
      have hring : 2 * (w + 2) * p = 2 * w * p + 4 * p := by ring
      omega
    have ht : polyTermSize (tightPoly con τ) ≤ 3 ^ w := by
      refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr_w)
      simpa [tightPoly, tightScopePoly, tightScopeList] using
        polyTermSize_signedProd_le (tightScopeList con.scope τ)
    exact le_trans hm (Nat.mul_le_mul (le_trans hsub h1) ht)
  exact
    { state := eMulQ.state
      idxPos := eMulQ.idxPos
      idxNeg := eMulQ.idxNeg
      pos_lt := eMulQ.pos_lt
      neg_lt := eMulQ.neg_lt
      pos_eq := eMulQ.pos_eq
      neg_eq := eMulQ.neg_eq
      len_le := le_trans e7.len_le eMulQ.len_le
      steps_le := fp_mulq_st_arith con.rel.arity n w p S.steps.length e7.state.steps.length
        eMulQ.state.steps.length (polyTermSize Q) hr_w hp e7.steps_le eMulQ.steps_le hQ_sz
      size_le := fp_mulq_sz_arith con.rel.arity n w p S.totalSize e7.state.totalSize
        eMulQ.state.totalSize (polyTermSize Q) _ hr_w hp e7.size_le eMulQ.size_le hQ_sz hL_sz
      preserves := fun i hi => (eMulQ.preserves i (lt_of_lt_of_le hi e7.len_le)).trans (e7.preserves i hi) }

private theorem fp_branch1_st_arith (w n p S0 S1 S2 S3 : Nat) (hp : 1 ≤ p)
    (h1 : S1 ≤ S0 + w)
    (h2 : S2 ≤ S1 + (16 * (w + 2) ^ 2 * p + 32 * (n + 2) * (w + 2) * p + 6))
    (h3 : S3 ≤ S2 + 1) :
    S3 ≤ S0 + fpBranchSteps n w p := by
  dsimp only [fpBranchSteps]
  let X := (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2
  have hn2 : 1 ≤ n + 2 := by omega
  have hw2 : 2 ≤ w + 2 := by omega
  have hp2 : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right p hp
  have h16 : 16 * (w + 2) ^ 2 * p ≤ 16 * X := by
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right ((w + 2) ^ 2)
      (by have : 1 ≤ (n + 2) ^ 2 := Nat.pow_pos hn2; omega : 1 ≤ (n + 2) ^ 2))) hp2
    have hl : 16 * (1 * (w + 2) ^ 2) * p = 16 * (w + 2) ^ 2 * p := by ring
    have hr : 16 * ((n + 2) ^ 2 * (w + 2) ^ 2) * p ^ 2 = 16 * X := by dsimp [X]; ring
    omega
  have h32 : 32 * (n + 2) * (w + 2) * p ≤ 32 * X := by
    have hn12 : n + 2 ≤ (n + 2) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hn2
    have hw12 : w + 2 ≤ (w + 2) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega : 0 < w + 2)
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 32 hn12) hw12) hp2
    have hr : 32 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 = 32 * X := by dsimp [X]; ring
    omega
  have h80 : 80 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 = 80 * X := by dsimp [X]; ring
  have hww : w + 7 ≤ 2 * (w + 3) ^ 2 + 20 := by
    have ha : (w + 3) ^ 2 = w * w + 6 * w + 9 := by ring
    omega
  omega

private theorem fp_branch1_sz_arith (n w p S0 S1 S2 S3 : Nat)
    (hn : 2 ≤ n + 2) (hw : 2 ≤ w + 2) (hp : 1 ≤ p)
    (h1 : S1 ≤ S0 + w * (3 ^ (w + 1) * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) + 1))
    (h2 : S2 ≤ S1 + (340 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w +
      2500 * (n + 2) ^ 2 * (w + 2) ^ 3 * p ^ 3 * 3 ^ w))
    (h3 : S3 ≤ S2 + (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w + 1)) :
    S3 ≤ S0 + fpBranchSize n w p := by
  dsimp only [fpBranchSize]
  let Y := (n + 2) ^ 4 * (w + 2) ^ 4 * p ^ 4 * 3 ^ w
  have h3w_pos : 1 ≤ 3 ^ w := Nat.pow_pos (by decide : 0 < 3)
  have hbase_pos : 1 ≤ Y :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
      (Nat.pow_pos hp)) h3w_pos
  have hn24 : (n + 2) ^ 2 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hw24 : (w + 2) ^ 2 ≤ (w + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hw34 : (w + 2) ^ 3 ≤ (w + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp24 : p ^ 2 ≤ p ^ 4 := Nat.pow_le_pow_right hp (by decide)
  have hp34 : p ^ 3 ≤ p ^ 4 := Nat.pow_le_pow_right hp (by decide)
  have h_1 : w * (3 ^ (w + 1) * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) + 1) ≤ 100 * Y := by
    have hsplit : 3 ^ (w + 1) = 3 * 3 ^ w := by rw [pow_succ']
    have hw_le : w ≤ w + 2 := by omega
    have hprod : w * (3 ^ (w + 1) * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) + 1) ≤
        w * (49 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w)) := by
      have ha : 3 ^ (w + 1) * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) =
          48 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w) := by rw [hsplit]; ring
      have hb : 1 ≤ (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
          (Nat.pow_pos hp)) h3w_pos
      exact Nat.mul_le_mul_left w (by omega)
    have hprod2 : w * (49 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w)) ≤
        49 * ((n + 2) ^ 2 * (w + 2) ^ 3 * p ^ 2 * 3 ^ w) := by
      have hcube : (w + 2) * ((w + 2) ^ 2) = (w + 2) ^ 3 := by ring
      have hm := Nat.mul_le_mul_right (49 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w)) hw_le
      have hl : (w + 2) * (49 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w)) =
          49 * ((n + 2) ^ 2 * (w + 2) ^ 3 * p ^ 2 * 3 ^ w) := by
        calc (w + 2) * (49 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w))
            = 49 * ((n + 2) ^ 2 * ((w + 2) * (w + 2) ^ 2) * p ^ 2 * 3 ^ w) := by ring
          _ = 49 * ((n + 2) ^ 2 * (w + 2) ^ 3 * p ^ 2 * 3 ^ w) := by rw [hcube]
      omega
    have hm3 : 49 * ((n + 2) ^ 2 * (w + 2) ^ 3 * p ^ 2 * 3 ^ w) ≤ 100 * Y := by
      have h4 := Nat.mul_le_mul_right (3 ^ w) (Nat.mul_le_mul (Nat.mul_le_mul hn24 hw34) hp24)
      have h49 := Nat.mul_le_mul (by decide : 49 ≤ 100) h4
      have hr : 100 * ((n + 2) ^ 4 * (w + 2) ^ 4 * p ^ 4 * 3 ^ w) = 100 * Y := rfl
      omega
    exact le_trans hprod (le_trans hprod2 hm3)
  have h_2a : 340 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w ≤ 340 * Y := by
    have hm := Nat.mul_le_mul_right (3 ^ w) (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_pos (by omega : 0 < n + 2) : 1 ≤ (n + 2) ^ 4) hw24) hp24)
    rw [Nat.one_mul] at hm
    have hm' := Nat.mul_le_mul_left 340 hm
    have hl : 340 * ((w + 2) ^ 2 * p ^ 2 * 3 ^ w) = 340 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w := by ring
    have hr : 340 * ((n + 2) ^ 4 * (w + 2) ^ 4 * p ^ 4 * 3 ^ w) = 340 * Y := rfl
    omega
  have h_2b : 2500 * (n + 2) ^ 2 * (w + 2) ^ 3 * p ^ 3 * 3 ^ w ≤ 2500 * Y := by
    have hm := Nat.mul_le_mul_right (3 ^ w) (Nat.mul_le_mul (Nat.mul_le_mul hn24 hw34) hp34)
    have hm' := Nat.mul_le_mul_left 2500 hm
    have hl : 2500 * ((n + 2) ^ 2 * (w + 2) ^ 3 * p ^ 3 * 3 ^ w) =
        2500 * (n + 2) ^ 2 * (w + 2) ^ 3 * p ^ 3 * 3 ^ w := by ring
    have hr : 2500 * ((n + 2) ^ 4 * (w + 2) ^ 4 * p ^ 4 * 3 ^ w) = 2500 * Y := rfl
    omega
  have h_3 : 16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w + 1 ≤ 20 * Y := by
    have hm := Nat.mul_le_mul_right (3 ^ w) (Nat.mul_le_mul (Nat.mul_le_mul hn24 hw24) hp24)
    have hm' := Nat.mul_le_mul_left 16 hm
    have hl : 16 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w) =
        16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w := by ring
    have hr : 16 * ((n + 2) ^ 4 * (w + 2) ^ 4 * p ^ 4 * 3 ^ w) = 16 * Y := rfl
    omega
  have hY : 10 ^ 5 * (n + 2) ^ 4 * (w + 2) ^ 4 * p ^ 4 * 3 ^ w = 10 ^ 5 * Y := by dsimp [Y]; ring
  omega

private theorem fp_branch2_sz_arith (r n w p S0 S1 S2 : Nat)
    (hr : r ≤ w) (hp : 1 ≤ p)
    (h1 : S1 ≤ S0 + ((r + 1) * (3 ^ (r + 1) * (3 * r + 3) + 1) +
      r * (r * (3 ^ (r + 1) * 6 + 1) + 7) +
      (r + 3) * ((r + 1) * (3 ^ (r + 1) * (3 * r + 3)) + 2) + 18))
    (h2 : S2 ≤ S1 + (4 * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) + 2) *
      (2 * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) * 3 ^ w + 2)) :
    S2 ≤ S0 + fpBranchSize n w p := by
  dsimp only [fpBranchSize]
  let Y := (n + 2) ^ 4 * (w + 2) ^ 4 * p ^ 4 * 3 ^ w
  have h3w_pos : 1 ≤ 3 ^ w := Nat.pow_pos (by decide : 0 < 3)
  have h3rw : 3 ^ (r + 1) ≤ 3 * 3 ^ w := by
    rw [pow_succ']; exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr)
  have hbase_pos : 1 ≤ Y :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
      (Nat.pow_pos hp)) h3w_pos
  have hpart1 : (r + 1) * (3 ^ (r + 1) * (3 * r + 3) + 1) +
      r * (r * (3 ^ (r + 1) * 6 + 1) + 7) +
      (r + 3) * ((r + 1) * (3 ^ (r + 1) * (3 * r + 3)) + 2) + 18 ≤ 100 * Y := by
    have h1a : 3 ^ (r + 1) * (3 * r + 3) + 1 ≤ 10 * ((w + 2) * 3 ^ w) := by
      have hm := Nat.mul_le_mul h3rw (by omega : 3 * r + 3 ≤ 3 * (w + 2))
      have hring : 3 * 3 ^ w * (3 * (w + 2)) = 9 * ((w + 2) * 3 ^ w) := by ring
      have hpos : 1 ≤ (w + 2) * 3 ^ w := Nat.mul_pos (by omega) h3w_pos
      omega
    have h1b : (r + 1) * (3 ^ (r + 1) * (3 * r + 3) + 1) ≤ 10 * ((w + 2) ^ 2 * 3 ^ w) := by
      have hm := Nat.mul_le_mul (by omega : r + 1 ≤ w + 2) h1a
      have heq : (w + 2) * (10 * ((w + 2) * 3 ^ w)) = 10 * ((w + 2) ^ 2 * 3 ^ w) := by ring
      omega
    have h2b : r * (r * (3 ^ (r + 1) * 6 + 1) + 7) ≤ 25 * ((w + 2) ^ 2 * 3 ^ w) := by
      have h1' : 3 ^ (r + 1) * 6 + 1 ≤ 19 * 3 ^ w := by
        have hm := Nat.mul_le_mul_right 6 h3rw
        have heq : 3 * 3 ^ w * 6 = 18 * 3 ^ w := by ring
        omega
      have h1r := Nat.mul_le_mul (by omega : r ≤ w + 2) h1'
      have heq1 : (w + 2) * (19 * 3 ^ w) = 19 * ((w + 2) * 3 ^ w) := by ring
      have hpos : 1 ≤ (w + 2) * 3 ^ w := Nat.mul_pos (by omega) h3w_pos
      have h2a'' : r * (3 ^ (r + 1) * 6 + 1) + 7 ≤ 25 * ((w + 2) * 3 ^ w) := by
        have hw0 : 1 ≤ w ∨ w = 0 := by omega
        rcases hw0 with hw1 | rfl
        · have hw3 : 3 ≤ (w + 2) * 3 ^ w :=
            le_trans (by omega : 3 ≤ w + 2) (Nat.le_mul_of_pos_right _ h3w_pos)
          have h7 : 7 ≤ 6 * ((w + 2) * 3 ^ w) := by omega
          have hr_eq : r * (3 ^ (r + 1) * 6 + 1) ≤ 19 * ((w + 2) * 3 ^ w) := by omega
          omega
        · have hr0 : r = 0 := by omega
          subst hr0; simp
      have hm := Nat.mul_le_mul (by omega : r ≤ w + 2) h2a''
      have heq : (w + 2) * (25 * ((w + 2) * 3 ^ w)) = 25 * ((w + 2) ^ 2 * 3 ^ w) := by ring
      omega
    have h3a : (r + 1) * (3 ^ (r + 1) * (3 * r + 3)) + 2 ≤ 11 * ((w + 2) ^ 2 * 3 ^ w) := by
      have ha : 3 ^ (r + 1) * (3 * r + 3) ≤ 9 * ((w + 2) * 3 ^ w) := by
        have hm := Nat.mul_le_mul h3rw (by omega : 3 * r + 3 ≤ 3 * (w + 2))
        have hring : 3 * 3 ^ w * (3 * (w + 2)) = 9 * ((w + 2) * 3 ^ w) := by ring
        omega
      have hm := Nat.mul_le_mul (by omega : r + 1 ≤ w + 2) ha
      have heq : (w + 2) * (9 * ((w + 2) * 3 ^ w)) = 9 * ((w + 2) ^ 2 * 3 ^ w) := by ring
      have hpos : 1 ≤ (w + 2) ^ 2 * 3 ^ w := Nat.mul_pos (Nat.pow_pos (by omega)) h3w_pos
      omega
    have h3b : (r + 3) * ((r + 1) * (3 ^ (r + 1) * (3 * r + 3)) + 2) ≤
        22 * ((w + 2) ^ 3 * 3 ^ w) := by
      have hm := Nat.mul_le_mul (by omega : r + 3 ≤ 2 * (w + 2)) h3a
      have heq : 2 * (w + 2) * (11 * ((w + 2) ^ 2 * 3 ^ w)) = 22 * ((w + 2) ^ 3 * 3 ^ w) := by ring
      omega
    have hw24 : (w + 2) ^ 2 * 3 ^ w ≤ (w + 2) ^ 4 * 3 ^ w :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4))
    have hw34 : (w + 2) ^ 3 * 3 ^ w ≤ (w + 2) ^ 4 * 3 ^ w :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4))
    have hpos4 : 1 ≤ (w + 2) ^ 4 * 3 ^ w := Nat.mul_pos (Nat.pow_pos (by omega)) h3w_pos
    have hsum : (r + 1) * (3 ^ (r + 1) * (3 * r + 3) + 1) +
        r * (r * (3 ^ (r + 1) * 6 + 1) + 7) +
        (r + 3) * ((r + 1) * (3 ^ (r + 1) * (3 * r + 3)) + 2) + 18 ≤
        100 * ((w + 2) ^ 4 * 3 ^ w) := by omega
    have hn_p : 1 ≤ (n + 2) ^ 4 * p ^ 4 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hp)
    have hm := Nat.mul_le_mul_right ((w + 2) ^ 4 * 3 ^ w) hn_p
    have heq : 1 * ((w + 2) ^ 4 * 3 ^ w) ≤ Y := by
      dsimp [Y]; calc 1 * ((w + 2) ^ 4 * 3 ^ w) ≤ (n + 2) ^ 4 * p ^ 4 * ((w + 2) ^ 4 * 3 ^ w) := hm
        _ = _ := by ring
    rw [Nat.one_mul] at heq
    exact le_trans hsum (Nat.mul_le_mul_left 100 heq)
  have hpart2 : (4 * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) + 2) *
      (2 * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) * 3 ^ w + 2) ≤ 3000 * Y := by
    let Q1 := (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2
    have hQ1_pos : 1 ≤ Q1 :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos hp)
    have hQ2_pos : 1 ≤ Q1 * 3 ^ w := Nat.mul_pos hQ1_pos h3w_pos
    have hQ_sq : Q1 * (Q1 * 3 ^ w) ≤ Y := by
      have hn : (n + 2) ^ 2 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have hw : (w + 2) ^ 2 ≤ (w + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have hp4 : p ^ 2 ≤ p ^ 4 := Nat.pow_le_pow_right hp (by decide)
      have hm := Nat.mul_le_mul (Nat.mul_le_mul hn hw) hp4
      dsimp [Q1, Y]
      calc Q1 * (Q1 * 3 ^ w)
          = (n + 2) ^ 2 * (n + 2) ^ 2 * ((w + 2) ^ 2 * (w + 2) ^ 2) * (p ^ 2 * p ^ 2) * 3 ^ w := by
            dsimp [Q1]; ring
        _ ≤ (n + 2) ^ 4 * (w + 2) ^ 4 * p ^ 4 * 3 ^ w := by
            have hns : (n + 2) ^ 2 * (n + 2) ^ 2 = (n + 2) ^ 4 := by ring
            have hws : (w + 2) ^ 2 * (w + 2) ^ 2 = (w + 2) ^ 4 := by ring
            have hps : p ^ 2 * p ^ 2 = p ^ 4 := by ring
            rw [hns, hws, hps]
    have ha : 4 * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) + 2 ≤ 66 * Q1 := by
      have : 4 * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) = 64 * Q1 := by dsimp [Q1]; ring
      omega
    have hb : 2 * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) * 3 ^ w + 2 ≤ 34 * (Q1 * 3 ^ w) := by
      have : 2 * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) * 3 ^ w = 32 * (Q1 * 3 ^ w) := by
        dsimp [Q1]; ring
      omega
    have hm := Nat.mul_le_mul ha hb
    have hring : 66 * Q1 * (34 * (Q1 * 3 ^ w)) = 2244 * (Q1 * (Q1 * 3 ^ w)) := by ring
    have hle := Nat.mul_le_mul (by decide : 2244 ≤ 3000) hQ_sq
    omega
  have hY : 10 ^ 5 * (n + 2) ^ 4 * (w + 2) ^ 4 * p ^ 4 * 3 ^ w = 10 ^ 5 * Y := by dsimp [Y]; ring
  omega

private theorem fp_branch1_sum_eq {N : Nat} (P0 P1 R Q T : MvPolynomial (Fin N) ℚ)
    (hid : P1 + R * Q = P0) :
    P1 * T + Q * (R * T) = P0 * T := by
  rw [← hid]; ring

private theorem fp_branch1_fin_sz_arith {N : Nat} (n w p S2 S3 : Nat)
    (P0 T0 Lsum : MvPolynomial (Fin N) ℚ)
    (ha : S3 ≤ S2 + (polyTermSize Lsum + 1))
    (hb : Lsum = P0 * T0)
    (hP0 : polyTermSize P0 ≤ 16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2)
    (hT0 : polyTermSize T0 ≤ 3 ^ w) :
    S3 ≤ S2 + (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w + 1) := by
  have hm := le_trans (polyTermSize_mul_le P0 T0) (Nat.mul_le_mul hP0 hT0)
  rw [hb] at ha
  omega

private theorem fpBranchQ_deg_le {p w n : Nat}
    (I : CSPInstance (linTemplate p w) n) (u : Fin I.constraints.length → Nat)
    (J : List (Fin I.constraints.length)) {k : Nat} (hk : k < J.length) (c : Nat)
    (τ : Fin I.constraints[J[k]].rel.arity → Fin p) :
    polyDeg (fpBranchQ I u J hk c τ) ≤ 1 := by
  dsimp only [fpBranchQ]
  refine le_trans (polyDeg_smul_le _ _) (le_trans (polyDeg_add_le _ _) (max_le ?_ ?_))
  · refine le_trans (polyDeg_sub_le _ _) (max_le (fpL_deg_le I u J k) (by rw [polyDeg_C]; omega))
  · refine le_trans (polyDeg_sub_le _ _) (max_le (le_trans (polyDeg_sub_le _ _)
      (max_le (fpL_deg_le I u J (k + 1)) (by rw [polyDeg_C]; omega))) (by rw [polyDeg_one]; omega))

private theorem fpBranchQ_termSize_le {p w n : Nat} (hp : 1 ≤ p)
    (I : CSPInstance (linTemplate p w) n) (u : Fin I.constraints.length → Nat)
    (J : List (Fin I.constraints.length)) (hJ : J.length ≤ n + 1) {k : Nat} (hk : k < J.length)
    (c : Nat) (τ : Fin I.constraints[J[k]].rel.arity → Fin p) :
    polyTermSize (fpBranchQ I u J hk c τ) ≤ 8 * (n + 2) * (w + 2) * p := by
  dsimp only [fpBranchQ]
  refine le_trans (polyTermSize_smul_le _ _) (le_trans (polyTermSize_add_le _ _) ?_)
  have hL1 := fpL_termSize_le I u J k hJ
  have hL2 := fpL_termSize_le I u J (k + 1) hJ
  have h1 := le_trans (polyTermSize_sub_le (fpL I u J k) (MvPolynomial.C (c : ℚ)))
    (Nat.add_le_add hL1 (polyTermSize_C_le _))
  have h2a := le_trans (polyTermSize_sub_le (fpL I u J (k + 1))
      (MvPolynomial.C (fpBranchCNext I u J[k] c τ : ℚ)))
    (Nat.add_le_add hL2 (polyTermSize_C_le _))
  have h2 := le_trans (polyTermSize_sub_le _ (1 : MvPolynomial (Fin (n * p)) ℚ))
    (Nat.add_le_add h2a (polyTermSize_one (N := n * p)).le)
  have h1_bnd : (n + 1) * w ≤ (n + 2) * (w + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h2_bnd : 2 * (n + 1) * w * p ≤ 2 * (n + 2) * (w + 2) * p := by
    have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right p h1_bnd)
    have hl : 2 * ((n + 1) * w * p) = 2 * (n + 1) * w * p := by ring
    have hr : 2 * ((n + 2) * (w + 2) * p) = 2 * (n + 2) * (w + 2) * p := by ring
    omega
  have h3_bnd : 2 * n + 5 ≤ 4 * (n + 2) * (w + 2) * p := by
    have hm := Nat.mul_le_mul_left (4 * (n + 2)) (Nat.mul_pos (by omega : 0 < w + 2) hp)
    have hring : 4 * (n + 2) * ((w + 2) * p) = 4 * (n + 2) * (w + 2) * p := by ring
    omega
  have h8 : 8 * (n + 2) * (w + 2) * p =
      2 * (n + 2) * (w + 2) * p + 2 * (n + 2) * (w + 2) * p + 4 * (n + 2) * (w + 2) * p := by ring
  omega

private noncomputable def buildFpPatternBranchFin {p w n : Nat}
    (hp : 1 ≤ p) (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat)
    (J : List (Fin I.constraints.length)) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length) (c : Nat)
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) (w + 2))
    (τ : Fin I.constraints[J[k]].rel.arity → Fin p)
    (hmatch : I.constraints[J[k]].rel.holds τ = true)
    (eMul : SemiAlgExt S
      (ghpQuad (fpL I u J (k + 1)) (fpBranchCNext I u J[k] c τ : Int) *
        signedProd (tightScopeList I.constraints[J[k]].scope τ))
      (tightScopeList I.constraints[J[k]].scope τ).length
      ((tightScopeList I.constraints[J[k]].scope τ).length *
        (3 ^ ((tightScopeList I.constraints[J[k]].scope τ).length + 1) *
          polyTermSize (ghpQuad (fpL I u J (k + 1)) (fpBranchCNext I u J[k] c τ : Int)) + 1)))
    (eMulQ : SemiAlgEqExt eMul.state
      (fpBranchQ I u J hk c τ *
        ((fpConSum I.constraints[J[k]] - MvPolynomial.C (finSumNat τ : ℚ)) *
          tightPoly I.constraints[J[k]] τ))
      (16 * (w + 2) ^ 2 * p + 32 * (n + 2) * (w + 2) * p + 6)
      (340 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w + 2500 * (n + 2) ^ 2 * (w + 2) ^ 3 * p ^ 3 * 3 ^ w))
    (eFin : SemiAlgExt eMulQ.state
      (eMulQ.state.line eMul.idx + eMulQ.state.line eMulQ.idxPos)
      1
      (polyTermSize (eMulQ.state.line eMul.idx + eMulQ.state.line eMulQ.idxPos) + 1)) :
    SemiAlgExt S (ghpQuad (fpL I u J k) (c : Int) * tightPoly I.constraints[J[k]] τ)
      (fpBranchSteps n w p) (fpBranchSize n w p) := by
  have hr_w : I.constraints[J[k]].rel.arity ≤ w := linCon_arity_le I.constraints[J[k]]
  have hls_len : (tightScopeList I.constraints[J[k]].scope τ).length =
      I.constraints[J[k]].rel.arity := by simp [tightScopeList]
  have hsum_val : eMulQ.state.line eMul.idx + eMulQ.state.line eMulQ.idxPos =
      ghpQuad (fpL I u J k) (c : Int) * tightPoly I.constraints[J[k]] τ := by
    rw [eMulQ.preserves eMul.idx eMul.idx_lt, eMul.line_eq, eMulQ.pos_eq]
    exact fp_branch1_sum_eq _ _ _ _ _ (fpQuad_shift_eq hp I u J hk c τ hmatch)
  have hQk1_sz := ghpQuad_fpL_termSize_le I u J (k + 1) hJ hp (fpBranchCNext I u J[k] c τ : Int)
  have hQk_sz := ghpQuad_fpL_termSize_le I u J k hJ hp (c : Int)
  have heMul_sz : eMul.state.totalSize ≤
      S.totalSize + w * (3 ^ (w + 1) * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) + 1) := by
    have h := eMul.size_le
    have h3 : 3 ^ ((tightScopeList I.constraints[J[k]].scope τ).length + 1) ≤ 3 ^ (w + 1) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
    have hm1 := Nat.mul_le_mul h3 hQk1_sz
    have hm2 := Nat.mul_le_mul
      (by omega : (tightScopeList I.constraints[J[k]].scope τ).length ≤ w)
      (Nat.add_le_add_right hm1 1)
    omega
  have h3w : polyTermSize (tightPoly I.constraints[J[k]] τ) ≤ 3 ^ w := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr_w)
    simpa [tightPoly, tightScopePoly, tightScopeList] using
      polyTermSize_signedProd_le (tightScopeList I.constraints[J[k]].scope τ)
  have hFin_step_sz : eFin.state.totalSize ≤
      eMulQ.state.totalSize + (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w + 1) :=
    fp_branch1_fin_sz_arith n w p eMulQ.state.totalSize eFin.state.totalSize
      (ghpQuad (fpL I u J k) (c : Int)) (tightPoly I.constraints[J[k]] τ)
      (eMulQ.state.line eMul.idx + eMulQ.state.line eMulQ.idxPos)
      eFin.size_le hsum_val hQk_sz h3w
  have heMul_st : eMul.state.steps.length ≤ S.steps.length + w :=
    le_trans eMul.steps_le (Nat.add_le_add_left (by omega) _)
  exact
    { state := eFin.state
      idx := eFin.idx
      idx_lt := eFin.idx_lt
      line_eq := eFin.line_eq.trans hsum_val
      len_le := le_trans eMul.len_le (le_trans eMulQ.len_le eFin.len_le)
      steps_le := fp_branch1_st_arith w n p S.steps.length eMul.state.steps.length
        eMulQ.state.steps.length eFin.state.steps.length hp heMul_st eMulQ.steps_le eFin.steps_le
      size_le := fp_branch1_sz_arith n w p S.totalSize eMul.state.totalSize eMulQ.state.totalSize
        eFin.state.totalSize (by omega) (by omega) hp heMul_sz eMulQ.size_le hFin_step_sz
      preserves := fun i hi => by
        have h1 := eMul.preserves i hi
        have h2 := eMulQ.preserves i (lt_of_lt_of_le hi eMul.len_le)
        have h3 := eFin.preserves i (lt_of_lt_of_le hi (le_trans eMul.len_le eMulQ.len_le))
        exact h3.trans (h2.trans h1) }

private noncomputable def buildFpPatternBranchStep2 {p w n : Nat}
    (hp : 1 ≤ p) (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat)
    (J : List (Fin I.constraints.length)) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length) (c : Nat)
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) (w + 2))
    (τ : Fin I.constraints[J[k]].rel.arity → Fin p)
    (hmatch : I.constraints[J[k]].rel.holds τ = true)
    (eMul : SemiAlgExt S
      (ghpQuad (fpL I u J (k + 1)) (fpBranchCNext I u J[k] c τ : Int) *
        signedProd (tightScopeList I.constraints[J[k]].scope τ))
      (tightScopeList I.constraints[J[k]].scope τ).length
      ((tightScopeList I.constraints[J[k]].scope τ).length *
        (3 ^ ((tightScopeList I.constraints[J[k]].scope τ).length + 1) *
          polyTermSize (ghpQuad (fpL I u J (k + 1)) (fpBranchCNext I u J[k] c τ : Int)) + 1)))
    (eMulQ : SemiAlgEqExt eMul.state
      (fpBranchQ I u J hk c τ *
        ((fpConSum I.constraints[J[k]] - MvPolynomial.C (finSumNat τ : ℚ)) *
          tightPoly I.constraints[J[k]] τ))
      (16 * (w + 2) ^ 2 * p + 32 * (n + 2) * (w + 2) * p + 6)
      (340 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w + 2500 * (n + 2) ^ 2 * (w + 2) ^ 3 * p ^ 3 * 3 ^ w)) :
    SemiAlgExt S (ghpQuad (fpL I u J k) (c : Int) * tightPoly I.constraints[J[k]] τ)
      (fpBranchSteps n w p) (fpBranchSize n w p) :=
  buildFpPatternBranchFin hp I u J hJ hk c S τ hmatch eMul eMulQ
    (eMulQ.state.extAdd (lt_of_lt_of_le eMul.idx_lt eMulQ.len_le) eMulQ.pos_lt)

private noncomputable def buildFpPatternBranchStep1 {p w n : Nat}
    (hp : 1 ≤ p) (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat)
    (J : List (Fin I.constraints.length)) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length) (c : Nat)
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) (w + 2))
    (τ : Fin I.constraints[J[k]].rel.arity → Fin p)
    (hmatch : I.constraints[J[k]].rel.holds τ = true)
    (eMul : SemiAlgExt S
      (ghpQuad (fpL I u J (k + 1)) (fpBranchCNext I u J[k] c τ : Int) *
        signedProd (tightScopeList I.constraints[J[k]].scope τ))
      (tightScopeList I.constraints[J[k]].scope τ).length
      ((tightScopeList I.constraints[J[k]].scope τ).length *
        (3 ^ ((tightScopeList I.constraints[J[k]].scope τ).length + 1) *
          polyTermSize (ghpQuad (fpL I u J (k + 1)) (fpBranchCNext I u J[k] c τ : Int)) + 1))) :
    SemiAlgExt S (ghpQuad (fpL I u J k) (c : Int) * tightPoly I.constraints[J[k]] τ)
      (fpBranchSteps n w p) (fpBranchSize n w p) :=
  buildFpPatternBranchStep2 hp I u J hJ hk c S τ hmatch eMul
    (buildFpBranchMulQ hp I I.constraints[J[k]] eMul.state τ
      (fpBranchQ I u J hk c τ) (fpBranchQ_deg_le I u J hk c τ)
      (fpBranchQ_termSize_le hp I u J hJ hk c τ))

private noncomputable def buildFpPatternBranchMatch {p w n : Nat}
    (hp : 1 ≤ p) (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat) (hu : ∀ i, u i < p)
    (J : List (Fin I.constraints.length)) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length) (c : Nat) (hc : c ≤ fpCMax n w p k)
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) (w + 2))
    (idxsNext : List Nat)
    (hnext : ∀ dNext ≤ fpCMax n w p (k + 1), idxsNext.getD dNext 0 < S.steps.length ∧
      S.line (idxsNext.getD dNext 0) = ghpQuad (fpL I u J (k + 1)) (dNext : Int))
    (τ : Fin I.constraints[J[k]].rel.arity → Fin p)
    (hmatch : I.constraints[J[k]].rel.holds τ = true) :
    SemiAlgExt S (ghpQuad (fpL I u J k) (c : Int) * tightPoly I.constraints[J[k]] τ)
      (fpBranchSteps n w p) (fpBranchSize n w p) := by
  have hr_w : I.constraints[J[k]].rel.arity ≤ w := linCon_arity_le I.constraints[J[k]]
  have hsum_le : finSumNat τ ≤ p * w := by
    dsimp only [finSumNat]
    have hgo : ∀ is : List (Fin I.constraints[J[k]].rel.arity),
        (is.map fun i => (τ i).val).sum ≤ is.length * p := by
      intro is; induction is with
      | nil => simp
      | cons i qs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have := (τ i).isLt; omega
    have h1 := hgo (List.finRange I.constraints[J[k]].rel.arity)
    rw [List.length_finRange] at h1
    have h2 : I.constraints[J[k]].rel.arity * p ≤ p * w := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left p hr_w
    omega
  have hqτ_le : fpBranchQτ I.constraints[J[k]] τ ≤ w := by
    dsimp only [fpBranchQτ]
    exact Nat.div_le_of_le_mul (by omega : finSumNat τ - (linConRHS I.constraints[J[k]]).val ≤ p * w)
  have hcNext_le : fpBranchCNext I u J[k] c τ ≤ fpCMax n w p (k + 1) := by
    dsimp only [fpBranchCNext, fpCMax] at hc ⊢
    have hm : u J[k] * fpBranchQτ I.constraints[J[k]] τ ≤ p * w :=
      Nat.mul_le_mul (Nat.le_of_lt (hu J[k])) hqτ_le
    have hexp : (n + 1) * p + (k + 1) * (p * w) = (n + 1) * p + k * (p * w) + p * w := by ring
    omega
  obtain ⟨hd_lt, hd_eq⟩ := hnext (fpBranchCNext I u J[k] c τ) hcNext_le
  have hls_len : (tightScopeList I.constraints[J[k]].scope τ).length =
      I.constraints[J[k]].rel.arity := by simp [tightScopeList]
  have hdeg_s : polyDeg (ghpQuad (fpL I u J (k + 1)) (fpBranchCNext I u J[k] c τ : Int)) +
      (tightScopeList I.constraints[J[k]].scope τ).length ≤ w + 2 := by
    dsimp only [ghpQuad]
    have h1 := fpL_deg_le I u J (k + 1)
    have h2 := polyDeg_sub_le (fpL I u J (k + 1))
      (MvPolynomial.C ((fpBranchCNext I u J[k] c τ : Int) : ℚ))
    have h3 := polyDeg_sub_le (fpL I u J (k + 1))
      (MvPolynomial.C (((fpBranchCNext I u J[k] c τ : Int) : ℚ) + 1))
    have h4 := polyDeg_mul_le
      (fpL I u J (k + 1) - MvPolynomial.C ((fpBranchCNext I u J[k] c τ : Int) : ℚ))
      (fpL I u J (k + 1) - MvPolynomial.C (((fpBranchCNext I u J[k] c τ : Int) : ℚ) + 1))
    simp only [polyDeg_C, Nat.max_zero] at h2 h3
    omega
  exact buildFpPatternBranchStep1 hp I u J hJ hk c S τ hmatch
    (S.extMulSignedList hd_lt hd_eq (tightScopeList I.constraints[J[k]].scope τ) hdeg_s)

-- Final combining helper for `buildFpPatternBranchMismatch` (split to eliminate kernel timeout).
private noncomputable def buildFpPatternBranchMismatchFin {p w n : Nat}
    (hp : 1 ≤ p) (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat)
    (J : List (Fin I.constraints.length)) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length) (c : Nat)
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) (w + 2))
    (τ : Fin I.constraints[J[k]].rel.arity → Fin p)
    (e6 : SemiAlgEqExt S (tightPoly I.constraints[J[k]] τ)
      (I.constraints[J[k]].rel.arity * (I.constraints[J[k]].rel.arity + 1) +
        3 * I.constraints[J[k]].rel.arity + 6)
      ((I.constraints[J[k]].rel.arity + 1) *
          (3 ^ (I.constraints[J[k]].rel.arity + 1) * (3 * I.constraints[J[k]].rel.arity + 3) + 1) +
        I.constraints[J[k]].rel.arity *
          (I.constraints[J[k]].rel.arity * (3 ^ (I.constraints[J[k]].rel.arity + 1) * 6 + 1) + 7) +
        (I.constraints[J[k]].rel.arity + 3) * ((I.constraints[J[k]].rel.arity + 1) *
          (3 ^ (I.constraints[J[k]].rel.arity + 1) *
            (3 * I.constraints[J[k]].rel.arity + 3)) + 2) + 18)) :
    SemiAlgExt S (ghpQuad (fpL I u J k) (c : Int) * tightPoly I.constraints[J[k]] τ)
      (fpBranchSteps n w p) (fpBranchSize n w p) := by
  let con := I.constraints[J[k]]
  have hr_w : con.rel.arity ≤ w := linCon_arity_le con
  let Q := ghpQuad (fpL I u J k) (c : Int)
  have hQ_deg : polyDeg Q ≤ 2 := by
    dsimp only [Q, ghpQuad]
    have h1 := fpL_deg_le I u J k
    have h2 := polyDeg_sub_le (fpL I u J k) (MvPolynomial.C ((c : Int) : ℚ))
    have h3 := polyDeg_sub_le (fpL I u J k) (MvPolynomial.C (((c : Int) : ℚ) + 1))
    have h4 := polyDeg_mul_le (fpL I u J k - MvPolynomial.C ((c : Int) : ℚ))
      (fpL I u J k - MvPolynomial.C (((c : Int) : ℚ) + 1))
    simp only [polyDeg_C, Nat.max_zero] at h2 h3
    omega
  have hT_deg : polyDeg (tightPoly con τ) + polyDeg Q ≤ w + 2 := by
    have h1 := tightScopePoly_deg_le con.scope τ
    change polyDeg (tightPoly con τ) ≤ con.rel.arity at h1
    omega
  let eMul := e6.state.extMulEqByPoly e6.pos_lt e6.neg_lt e6.pos_eq e6.neg_eq Q hT_deg
  have hQ_sz := ghpQuad_fpL_termSize_le I u J k hJ hp (c : Int)
  have h3w : polyTermSize (tightPoly con τ) ≤ 3 ^ w := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr_w)
    simpa [tightPoly, tightScopePoly, tightScopeList] using
      polyTermSize_signedProd_le (tightScopeList con.scope τ)
  have hst_tot : eMul.state.steps.length ≤ S.steps.length + fpBranchSteps n w p := by
    dsimp only [fpBranchSteps]
    have h1 := e6.steps_le
    have h2 := eMul.steps_le
    have hr1 : con.rel.arity * (con.rel.arity + 1) + 3 * con.rel.arity + 6 ≤ 2 * (w + 3) ^ 2 + 8 := by
      have ha : con.rel.arity * (con.rel.arity + 1) ≤ w * (w + 1) :=
        Nat.mul_le_mul hr_w (by omega)
      have hb : w * (w + 1) = w * w + w := by ring
      have hc : 2 * (w + 3) ^ 2 + 8 = 2 * (w * w) + 12 * w + 26 := by ring
      omega
    have hq4 : 4 * polyTermSize Q + 2 ≤ 80 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 + 2 := by
      let B := (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2
      have hq : polyTermSize Q ≤ 16 * B := by dsimp only [Q, B]; simpa only [Nat.mul_assoc] using hQ_sz
      have h80 : 80 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 = 80 * B := by dsimp [B]; ring
      omega
    dsimp only [con] at hr1
    omega
  have hsz_eMul : eMul.state.totalSize ≤ e6.state.totalSize +
      (4 * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) + 2) *
        (2 * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) * 3 ^ w + 2) := by
    have ha := eMul.size_le
    have hc1 : 4 * polyTermSize Q + 2 ≤ 4 * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) + 2 := by
      dsimp only [Q]; omega
    have hc2 : 2 * polyTermSize Q * polyTermSize (tightPoly con τ) + 2 ≤
        2 * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) * 3 ^ w + 2 := by
      have hq2 : 2 * polyTermSize Q ≤ 2 * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) := by
        dsimp only [Q]; omega
      have hm := Nat.mul_le_mul hq2 h3w
      omega
    dsimp only [con] at hc1 hc2 ha
    have hmul := Nat.mul_le_mul hc1 hc2
    omega
  exact
    { state := eMul.state
      idx := eMul.idxPos
      idx_lt := eMul.pos_lt
      line_eq := eMul.pos_eq
      len_le := le_trans e6.len_le eMul.len_le
      steps_le := hst_tot
      size_le := fp_branch2_sz_arith con.rel.arity n w p S.totalSize e6.state.totalSize
        eMul.state.totalSize hr_w hp e6.size_le hsz_eMul
      preserves := fun i hi =>
        (eMul.preserves i (lt_of_lt_of_le hi e6.len_le)).trans (e6.preserves i hi) }

private noncomputable def buildFpPatternBranchMismatch {p w n : Nat}
    (hp : 1 ≤ p) (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat)
    (J : List (Fin I.constraints.length)) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length) (c : Nat)
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) (w + 2))
    (τ : Fin I.constraints[J[k]].rel.arity → Fin p)
    (hfail : I.constraints[J[k]].rel.holds τ = false) :
    SemiAlgExt S (ghpQuad (fpL I u J k) (c : Int) * tightPoly I.constraints[J[k]] τ)
      (fpBranchSteps n w p) (fpBranchSize n w p) :=
  have hr_w : I.constraints[J[k]].rel.arity ≤ w := linCon_arity_le I.constraints[J[k]]
  buildFpPatternBranchMismatchFin hp I u J hJ hk c S τ
    (atserias15_lemma_6_tight S (con := I.constraints[J[k]]) (List.getElem_mem _) hfail (by omega))

private noncomputable def buildFpPatternBranch {p w n : Nat}
    (hp : 1 ≤ p) (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat) (hu : ∀ i, u i < p)
    (J : List (Fin I.constraints.length)) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length) (c : Nat) (hc : c ≤ fpCMax n w p k)
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) (w + 2))
    (idxsNext : List Nat)
    (hnext : ∀ dNext ≤ fpCMax n w p (k + 1), idxsNext.getD dNext 0 < S.steps.length ∧
      S.line (idxsNext.getD dNext 0) = ghpQuad (fpL I u J (k + 1)) (dNext : Int))
    (τ : Fin I.constraints[J[k]].rel.arity → Fin p) :
    SemiAlgExt S (ghpQuad (fpL I u J k) (c : Int) * tightPoly I.constraints[J[k]] τ)
      (fpBranchSteps n w p) (fpBranchSize n w p) := by
  cases hm : I.constraints[J[k]].rel.holds τ with
  | true => exact buildFpPatternBranchMatch hp I u hu J hJ hk c hc S idxsNext hnext τ hm
  | false => exact buildFpPatternBranchMismatch hp I u J hJ hk c S τ hm

private noncomputable def buildFpPatternList {p w n : Nat}
    (hp : 1 ≤ p) (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat) (hu : ∀ i, u i < p)
    (J : List (Fin I.constraints.length)) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length) (c : Nat) (hc : c ≤ fpCMax n w p k)
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) (w + 2))
    (idxsNext : List Nat)
    (hnext : ∀ dNext ≤ fpCMax n w p (k + 1), idxsNext.getD dNext 0 < S.steps.length ∧
      S.line (idxsNext.getD dNext 0) = ghpQuad (fpL I u J (k + 1)) (dNext : Int))
    (ts : List (Fin I.constraints[J[k]].rel.arity → Fin p)) :
    { out : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) (w + 2) × List Nat //
      S.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤ S.steps.length + ts.length * fpBranchSteps n w p ∧
      out.1.totalSize ≤ S.totalSize + ts.length * fpBranchSize n w p ∧
      (∀ i < S.steps.length, out.1.line i = S.line i) ∧
      out.2.length = ts.length ∧
      (∀ idx ∈ out.2, idx < out.1.steps.length) ∧
      (out.2.map out.1.line = ts.map fun τ =>
        ghpQuad (fpL I u J k) (c : Int) * tightPoly I.constraints[J[k]] τ) } := by
  induction ts generalizing S with
  | nil =>
      refine ⟨(S, []), le_refl _, by simp, by simp, fun _ _ => rfl, rfl, (fun _ h => nomatch h), rfl⟩
  | cons τ rest ih =>
      let e1 := buildFpPatternBranch hp I u hu J hJ hk c hc S idxsNext hnext τ
      have hnext1 : ∀ dNext ≤ fpCMax n w p (k + 1),
          idxsNext.getD dNext 0 < e1.state.steps.length ∧
          e1.state.line (idxsNext.getD dNext 0) = ghpQuad (fpL I u J (k + 1)) (dNext : Int) :=
        fun dNext hd =>
          let h0 := hnext dNext hd
          ⟨lt_of_lt_of_le h0.1 e1.len_le, (e1.preserves _ h0.1).trans h0.2⟩
      let r2 := ih e1.state hnext1
      obtain ⟨hlen2, hst2, hsz2, hpres2, hlen2_eq, hid2_lt, hmap2⟩ := r2.property
      refine ⟨(r2.1.1, e1.idx :: r2.1.2), le_trans e1.len_le hlen2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; have hst1 := e1.steps_le; rw [List.length_cons, Nat.succ_mul]; omega
      · dsimp only; have hsz1 := e1.size_le; rw [List.length_cons, Nat.succ_mul]; omega
      · intro i hi; exact (hpres2 i (lt_of_lt_of_le hi e1.len_le)).trans (e1.preserves i hi)
      · simp [hlen2_eq]
      · intro idx hidx
        rcases List.mem_cons.mp hidx with rfl | hm
        · exact lt_of_lt_of_le e1.idx_lt hlen2
        · exact hid2_lt idx hm
      · simp only [List.map_cons, hpres2 e1.idx e1.idx_lt, e1.line_eq, hmap2]

private noncomputable def fpOneCSteps (n w p : Nat) : Nat :=
  200 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (w + 2)

private noncomputable def fpOneCSize (n w p : Nat) : Nat :=
  2 * 10 ^ 5 * (n + 2) ^ 4 * (w + 2) ^ 4 * p ^ (4 * w + 6)

private theorem fp_onec_st_arith (r n w p S0 S1 S2 S3 S4 S5 Qsz : Nat)
    (hr : r ≤ w) (hp : 2 ≤ p)
    (h1 : S1 ≤ S0 + p ^ r * fpBranchSteps n w p)
    (h2 : S2 ≤ S1 + (p ^ r + 2))
    (h3 : S3 ≤ S2 + (r * (12 * p ^ 2 + 4 * p + 10) + 2))
    (h4 : S4 ≤ S3 + (4 * Qsz + 2))
    (h5 : S5 ≤ S4 + 1)
    (hQ : Qsz ≤ 16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) :
    S5 ≤ S0 + fpOneCSteps n w p := by
  dsimp only [fpOneCSteps]
  let X := (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2
  let Z := (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (w + 2)
  have hp1 : 1 ≤ p := by omega
  have hprw : p ^ r ≤ p ^ w := Nat.pow_le_pow_right hp1 hr
  have hpw_pos : 1 ≤ p ^ w := Nat.pow_pos hp1
  have hn2 : 1 ≤ (n + 2) ^ 2 := Nat.pow_pos (by omega)
  have hw2 : 4 ≤ (w + 2) ^ 2 := le_trans (by decide) (Nat.pow_le_pow_left (by omega : 2 ≤ w + 2) 2)
  have hp2 : 4 ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul hp hp
  have hpw2 : p ^ (w + 2) = p ^ w * p ^ 2 := by rw [pow_add]
  have hw3 : (w + 3) ^ 2 ≤ 4 * (w + 2) ^ 2 := by
    have : w + 3 ≤ 2 * (w + 2) := by omega
    have hm := Nat.pow_le_pow_left this 2
    have heq : (2 * (w + 2)) ^ 2 = 4 * (w + 2) ^ 2 := by ring
    omega
  have hbr : fpBranchSteps n w p ≤ 90 * X := by
    dsimp only [fpBranchSteps]
    have hX16 : 16 ≤ X := Nat.mul_le_mul (Nat.mul_le_mul hn2 hw2) hp2
    have hb : 8 * (w + 2) ^ 2 ≤ 8 * X := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right ((w + 2) ^ 2) hn2))
        (by omega : 1 ≤ p ^ 2)
      have hl : 8 * (1 * (w + 2) ^ 2) * 1 = 8 * (w + 2) ^ 2 := by ring
      have hr' : 8 * ((n + 2) ^ 2 * (w + 2) ^ 2) * p ^ 2 = 8 * X := by dsimp [X]; ring
      omega
    have h80 : 80 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 = 80 * X := by dsimp [X]; ring
    omega
  have h_1 : p ^ r * fpBranchSteps n w p ≤ 90 * Z := by
    have hm := Nat.mul_le_mul hprw hbr
    have hr' : p ^ w * (90 * X) = 90 * Z := by dsimp [X, Z]; rw [hpw2]; ring
    omega
  have hbase : 1 ≤ Z := Nat.mul_pos (Nat.mul_pos hn2 (by omega)) (Nat.pow_pos hp1)
  have h_rest : (p ^ r + 2) + (r * (12 * p ^ 2 + 4 * p + 10) + 2) + (4 * Qsz + 2) + 1 ≤
      110 * Z := by
    have hp_le_w2 : p ^ w ≤ p ^ (w + 2) := by rw [hpw2]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hpr_le : p ^ r + 2 ≤ 3 * Z := by
      have hm := Nat.mul_le_mul (Nat.mul_pos hn2 (by omega : 0 < (w + 2) ^ 2)) (le_trans hprw hp_le_w2)
      have hl : 1 * p ^ r = p ^ r := by ring
      have hr' : (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (w + 2) = Z := rfl
      omega
    have hlem5_le : r * (12 * p ^ 2 + 4 * p + 10) + 2 ≤ 30 * Z := by
      have ha : 12 * p ^ 2 + 4 * p + 10 ≤ 26 * p ^ 2 := by
        have : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right p hp1
        omega
      have hm := Nat.mul_le_mul hr ha
      have hw1 : w ≤ (w + 2) ^ 2 := le_trans (by omega : w ≤ w + 2)
        (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))
      have hp_le2 : p ^ 2 ≤ p ^ (w + 2) := by rw [hpw2]; exact Nat.le_mul_of_pos_left _ hpw_pos
      have hm2 := Nat.mul_le_mul (Nat.mul_le_mul hn2 hw1) (Nat.mul_le_mul_left 26 hp_le2)
      have hl : 1 * w = w := by ring
      have hr' : (n + 2) ^ 2 * (w + 2) ^ 2 * (26 * p ^ (w + 2)) = 26 * Z := by dsimp [Z]; ring
      have hm3 : w * (26 * p ^ 2) ≤ 26 * Z := by
        have hx := Nat.mul_le_mul_left 26 (Nat.mul_le_mul (Nat.mul_le_mul hn2 hw1) hp_le2)
        have hxa : 26 * (1 * w * p ^ 2) = w * (26 * p ^ 2) := by ring
        have hxb : 26 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (w + 2)) = 26 * Z := by dsimp [Z]
        omega
      omega
    have hmul_le : 4 * Qsz + 3 ≤ 70 * Z := by
      have hp_le2 : p ^ 2 ≤ p ^ (w + 2) := by rw [hpw2]; exact Nat.le_mul_of_pos_left _ hpw_pos
      have hm := Nat.mul_le_mul_left (64 * (n + 2) ^ 2 * (w + 2) ^ 2) hp_le2
      have hx : 64 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 = 4 * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) := by
        ring
      have hy : 64 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (w + 2) = 64 * Z := by dsimp [Z]; ring
      omega
    omega
  have h200 : 200 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (w + 2) = 200 * Z := by dsimp [Z]; ring
  omega

private theorem fp_onec_sz_arith (r n w p S0 S1 S2 S3 S4 S5 B Qsz : Nat)
    (hr : r ≤ w) (hp : 2 ≤ p)
    (h1 : S1 ≤ S0 + p ^ r * fpBranchSize n w p)
    (h2 : S2 ≤ S1 + (p ^ r + 2) * (p ^ r * B + 2))
    (h3 : S3 ≤ S2 + (r * (p ^ (r + 1) * (200 * p ^ 4 * 3 ^ r + 100)) + 4))
    (h4 : S4 ≤ S3 + (4 * Qsz + 2) * (2 * Qsz * (p ^ w * 3 ^ w + 1) + 2))
    (h5 : S5 ≤ S4 + (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 + 1))
    (hB : B = 16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w)
    (hQ : Qsz ≤ 16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) :
    S5 ≤ S0 + fpOneCSize n w p := by
  dsimp only [fpOneCSize]
  let Y := (n + 2) ^ 4 * (w + 2) ^ 4 * p ^ (4 * w + 6)
  have hp1 : 1 ≤ p := by omega
  have h3p : 3 ^ w ≤ p ^ (2 * w) := fp_3_pow_le_prime_pow2 hp
  have h3rw : 3 ^ r ≤ 3 ^ w := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr
  have hprw : p ^ r ≤ p ^ w := Nat.pow_le_pow_right hp1 hr
  have hpw_pos : 1 ≤ p ^ w := Nat.pow_pos hp1
  have hn2 : 1 ≤ (n + 2) ^ 2 := Nat.pow_pos (by omega)
  have hw2 : 1 ≤ (w + 2) ^ 2 := Nat.pow_pos (by omega)
  have hn24 : (n + 2) ^ 2 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hw14 : w + 2 ≤ (w + 2) ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) (w + 2)
  have hw24 : (w + 2) ^ 2 ≤ (w + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hbase_pos : 1 ≤ Y :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos hp1)
  have hpow_le : ∀ e ≤ 4 * w + 6, p ^ e ≤ p ^ (4 * w + 6) := fun e he =>
    Nat.pow_le_pow_right hp1 he
  have h_1 : p ^ r * fpBranchSize n w p ≤ 10 ^ 5 * Y := by
    dsimp only [fpBranchSize]
    have hmid : p ^ (2 * w) * p ^ w * p ^ 4 = p ^ (3 * w + 4) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc p ^ r * (10 ^ 5 * (n + 2) ^ 4 * (w + 2) ^ 4 * p ^ 4 * 3 ^ w)
        ≤ p ^ w * (10 ^ 5 * (n + 2) ^ 4 * (w + 2) ^ 4 * p ^ 4 * p ^ (2 * w)) :=
          Nat.mul_le_mul hprw (Nat.mul_le_mul_left _ h3p)
      _ = 10 ^ 5 * (n + 2) ^ 4 * (w + 2) ^ 4 * (p ^ (2 * w) * p ^ w * p ^ 4) := by ring
      _ = 10 ^ 5 * (n + 2) ^ 4 * (w + 2) ^ 4 * p ^ (3 * w + 4) := by rw [hmid]
      _ ≤ 10 ^ 5 * (n + 2) ^ 4 * (w + 2) ^ 4 * p ^ (4 * w + 6) :=
          Nat.mul_le_mul_left _ (hpow_le (3 * w + 4) (by omega))
      _ = 10 ^ 5 * Y := by dsimp [Y]; ring
  have h_2 : (p ^ r + 2) * (p ^ r * B + 2) ≤ 10 ^ 3 * Y := by
    have ha : p ^ r + 2 ≤ 3 * p ^ w := by omega
    have hBp : B ≤ 16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (2 * w + 2) := by
      rw [hB]
      have hm := Nat.mul_le_mul_left (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) h3p
      have heq : p ^ 2 * p ^ (2 * w) = p ^ (2 * w + 2) := by rw [← pow_add]; congr 1; omega
      have hr' : 16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 * p ^ (2 * w) =
          16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (2 * w + 2) := by rw [← heq]; ring
      omega
    have hb : p ^ r * B + 2 ≤ 18 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (3 * w + 2)) := by
      have hm := Nat.mul_le_mul hprw hBp
      have hexp : p ^ w * p ^ (2 * w + 2) = p ^ (3 * w + 2) := by rw [← pow_add]; congr 1; omega
      have heq : p ^ w * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (2 * w + 2)) =
          16 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (3 * w + 2)) := by
        calc p ^ w * (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (2 * w + 2))
            = 16 * ((n + 2) ^ 2 * (w + 2) ^ 2 * (p ^ w * p ^ (2 * w + 2))) := by ring
          _ = 16 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (3 * w + 2)) := by rw [hexp]
      have hpos : 1 ≤ (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (3 * w + 2) :=
        Nat.mul_pos (Nat.mul_pos hn2 hw2) (Nat.pow_pos hp1)
      omega
    have hmul := Nat.mul_le_mul ha hb
    have h4 : 3 * p ^ w * (18 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (3 * w + 2))) =
        54 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (4 * w + 2)) := by
      have heq : p ^ w * p ^ (3 * w + 2) = p ^ (4 * w + 2) := by
        rw [← pow_add]; congr 1; omega
      calc 3 * p ^ w * (18 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (3 * w + 2)))
          = 54 * ((n + 2) ^ 2 * (w + 2) ^ 2 * (p ^ w * p ^ (3 * w + 2))) := by ring
        _ = 54 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (4 * w + 2)) := by rw [heq]
    have h4b : 54 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (4 * w + 2)) ≤ 10 ^ 3 * Y := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul hn24 hw24) (hpow_le (4 * w + 2) (by omega))
      have hm' := Nat.mul_le_mul (by decide : 54 ≤ 10 ^ 3) hm
      exact le_trans hm' (by dsimp [Y]; exact le_refl _)
    omega
  have h_3 : r * (p ^ (r + 1) * (200 * p ^ 4 * 3 ^ r + 100)) + 4 ≤ 10 ^ 3 * Y := by
    have hpr1 : p ^ (r + 1) ≤ p ^ (w + 1) := Nat.pow_le_pow_right hp1 (by omega)
    have h200 : 200 * p ^ 4 * 3 ^ r + 100 ≤ 300 * p ^ (2 * w + 4) := by
      have hm := Nat.mul_le_mul_left (200 * p ^ 4) (le_trans h3rw h3p)
      have heq : p ^ 4 * p ^ (2 * w) = p ^ (2 * w + 4) := by rw [← pow_add]; congr 1; omega
      have hpos : 1 ≤ p ^ (2 * w + 4) := Nat.pow_pos hp1
      have hm_eq : 200 * p ^ 4 * p ^ (2 * w) = 200 * p ^ (2 * w + 4) := by rw [← heq]; ring
      omega
    have hm := Nat.mul_le_mul (by omega : r ≤ w + 2) (Nat.mul_le_mul hpr1 h200)
    have heq : p ^ (w + 1) * p ^ (2 * w + 4) = p ^ (3 * w + 5) := by
      rw [← pow_add]; congr 1; omega
    have hr1 : (w + 2) * (p ^ (w + 1) * (300 * p ^ (2 * w + 4))) =
        300 * ((w + 2) * p ^ (3 * w + 5)) := by rw [← heq]; ring
    have hr2 : 300 * ((w + 2) * p ^ (3 * w + 5)) ≤ 900 * Y := by
      have hm2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_pos (by omega : 0 < n + 2) : 1 ≤ (n + 2) ^ 4)
        hw14) (hpow_le (3 * w + 5) (by omega))
      rw [Nat.one_mul] at hm2
      have hm3 := Nat.mul_le_mul (by decide : 300 ≤ 900) hm2
      have hr' : 900 * ((n + 2) ^ 4 * (w + 2) ^ 4 * p ^ (4 * w + 6)) = 900 * Y := rfl
      omega
    omega
  have h_45 : (4 * Qsz + 2) * (2 * Qsz * (p ^ w * 3 ^ w + 1) + 2) +
      (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 + 1) ≤ 10 ^ 4 * Y := by
    let Q1 := (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2
    have hQ1_pos : 1 ≤ Q1 := Nat.mul_pos (Nat.mul_pos hn2 hw2) (Nat.pow_pos hp1)
    have hQ' : Qsz ≤ 16 * Q1 := by dsimp [Q1]; simpa only [Nat.mul_assoc] using hQ
    have ha : 4 * Qsz + 2 ≤ 66 * Q1 := by omega
    have hpw3w : p ^ w * 3 ^ w + 1 ≤ 2 * p ^ (3 * w) := by
      have hm := Nat.mul_le_mul_left (p ^ w) h3p
      have heq : p ^ w * p ^ (2 * w) = p ^ (3 * w) := by rw [← pow_add]; congr 1; omega
      have hpos : 1 ≤ p ^ (3 * w) := Nat.pow_pos hp1
      omega
    have hb : 2 * Qsz * (p ^ w * 3 ^ w + 1) + 2 ≤ 66 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (3 * w + 2)) := by
      have hm := Nat.mul_le_mul (by omega : 2 * Qsz ≤ 32 * Q1) hpw3w
      have heq : p ^ 2 * p ^ (3 * w) = p ^ (3 * w + 2) := by rw [← pow_add]; congr 1; omega
      have hr1 : 32 * Q1 * (2 * p ^ (3 * w)) =
          64 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (3 * w + 2)) := by
        calc 32 * Q1 * (2 * p ^ (3 * w))
            = 64 * ((n + 2) ^ 2 * (w + 2) ^ 2 * (p ^ 2 * p ^ (3 * w))) := by dsimp [Q1]; ring
          _ = 64 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (3 * w + 2)) := by rw [heq]
      have hpos : 1 ≤ (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (3 * w + 2) :=
        Nat.mul_pos (Nat.mul_pos hn2 hw2) (Nat.pow_pos hp1)
      omega
    have hmul := Nat.mul_le_mul ha hb
    have hheq : p ^ 2 * p ^ (3 * w + 2) = p ^ (3 * w + 4) := by rw [← pow_add]; congr 1; omega
    have hring : 66 * Q1 * (66 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (3 * w + 2))) =
        4356 * ((n + 2) ^ 4 * (w + 2) ^ 4 * p ^ (3 * w + 4)) := by
      calc 66 * Q1 * (66 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (3 * w + 2)))
          = 4356 * ((n + 2) ^ 4 * (w + 2) ^ 4 * (p ^ 2 * p ^ (3 * w + 2))) := by dsimp [Q1]; ring
        _ = 4356 * ((n + 2) ^ 4 * (w + 2) ^ 4 * p ^ (3 * w + 4)) := by rw [hheq]
    have h4356 : 4356 * ((n + 2) ^ 4 * (w + 2) ^ 4 * p ^ (3 * w + 4)) ≤ 5000 * Y := by
      have hm1 := Nat.mul_le_mul_left ((n + 2) ^ 4 * (w + 2) ^ 4) (hpow_le (3 * w + 4) (by omega))
      have hm2 := Nat.mul_le_mul (by decide : 4356 ≤ 5000) hm1
      exact le_trans hm2 (by dsimp [Y]; exact le_refl _)
    have hlast : 16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 + 1 ≤ 100 * Y := by
      have hm2 := Nat.mul_le_mul (Nat.mul_le_mul hn24 hw24) (hpow_le 2 (by omega))
      have hm3 := Nat.mul_le_mul (by decide : 16 ≤ 99) hm2
      have hl : 16 * ((n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2) =
          16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 := by ring
      have hr' : 99 * ((n + 2) ^ 4 * (w + 2) ^ 4 * p ^ (4 * w + 6)) = 99 * Y := rfl
      omega
    omega
  have hY : 2 * 10 ^ 5 * (n + 2) ^ 4 * (w + 2) ^ 4 * p ^ (4 * w + 6) = 2 * 10 ^ 5 * Y := by
    dsimp [Y]; ring
  omega

-- Step 1 helper for `buildFpOneC` (split to eliminate kernel timeout).
private noncomputable def buildFpOneCStepAdd {p w n : Nat}
    (hp : 2 ≤ p) (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat) (hu : ∀ i, u i < p)
    (J : List (Fin I.constraints.length)) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length) (c : Nat) (hc : c ≤ fpCMax n w p k)
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) (w + 2))
    (idxsNext : List Nat)
    (hnext : ∀ dNext ≤ fpCMax n w p (k + 1), idxsNext.getD dNext 0 < S.steps.length ∧
      S.line (idxsNext.getD dNext 0) = ghpQuad (fpL I u J (k + 1)) (dNext : Int)) :
    SemiAlgExt S
      (ghpQuad (fpL I u J k) (c : Int) *
        ((allFinTuples I.constraints[J[k]].rel.arity p).map
          (tightPoly I.constraints[J[k]])).sum)
      (p ^ I.constraints[J[k]].rel.arity * fpBranchSteps n w p +
        (p ^ I.constraints[J[k]].rel.arity + 2))
      (p ^ I.constraints[J[k]].rel.arity * fpBranchSize n w p +
        (p ^ I.constraints[J[k]].rel.arity + 2) *
          (p ^ I.constraints[J[k]].rel.arity *
            (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w) + 2)) := by
  let con := I.constraints[J[k]]
  let r := con.rel.arity
  have hr_w : r ≤ w := linCon_arity_le con
  let ts := allFinTuples r p
  have hts_len : ts.length = p ^ r := allFinTuples_length r p
  let r1 := buildFpPatternList (by omega) I u hu J hJ hk c hc S idxsNext hnext ts
  obtain ⟨hlen1, hst1, hsz1, hpres1, hlen1_eq, hid1_lt, hmap1⟩ := r1.property
  let S1 := r1.1.1
  let idxs1 := r1.1.2
  let B := 16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w
  have hQ_sz := ghpQuad_fpL_termSize_le I u J k hJ (by omega) (c : Int)
  have hB : ∀ idx ∈ idxs1, polyTermSize (S1.line idx) ≤ B := fun idx hidx => by
    have hmem : S1.line idx ∈ idxs1.map S1.line := List.mem_map.mpr ⟨idx, hidx, rfl⟩
    rw [hmap1] at hmem
    obtain ⟨τ, _, hτ⟩ := List.mem_map.mp hmem
    rw [← hτ]
    have h3w : polyTermSize (tightPoly con τ) ≤ 3 ^ w := by
      refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr_w)
      simpa [tightPoly, tightScopePoly, tightScopeList] using
        polyTermSize_signedProd_le (tightScopeList con.scope τ)
    exact le_trans (polyTermSize_mul_le _ _) (Nat.mul_le_mul hQ_sz h3w)
  let eAdd := S1.extAddList idxs1 hid1_lt B hB
  let Ssum := ((allFinTuples r p).map (tightPoly con)).sum
  have heAdd_eq : eAdd.state.line eAdd.idx = ghpQuad (fpL I u J k) (c : Int) * Ssum := by
    rw [eAdd.line_eq, hmap1]
    have hmul_gen : ∀ ps : List (Fin r → Fin p),
        (ps.map fun τ => ghpQuad (fpL I u J k) (c : Int) * tightPoly con τ).sum =
          ghpQuad (fpL I u J k) (c : Int) * (ps.map (tightPoly con)).sum := by
      intro ps; induction ps with
      | nil => simp
      | cons τ qs ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
    exact hmul_gen ts
  have h1' : S1.steps.length ≤ S.steps.length + p ^ r * fpBranchSteps n w p := by
    refine le_trans hst1 ?_; rw [hts_len]
  have h2' : eAdd.state.steps.length ≤ S1.steps.length + (p ^ r + 2) := by
    refine le_trans eAdd.steps_le ?_; rw [hlen1_eq, hts_len]
  have h1s : S1.totalSize ≤ S.totalSize + p ^ r * fpBranchSize n w p := by
    refine le_trans hsz1 ?_; rw [hts_len]
  have h2s : eAdd.state.totalSize ≤ S1.totalSize + (p ^ r + 2) * (p ^ r * B + 2) := by
    refine le_trans eAdd.size_le ?_; rw [hlen1_eq, hts_len]
  dsimp only [r, con, B] at h1' h2' h1s h2s
  exact
    { state := eAdd.state
      idx := eAdd.idx
      idx_lt := eAdd.idx_lt
      line_eq := heAdd_eq
      len_le := le_trans hlen1 eAdd.len_le
      steps_le := by omega
      size_le := by omega
      preserves := fun i hi => (eAdd.preserves i (lt_of_lt_of_le hi hlen1)).trans (hpres1 i hi) }

-- Polynomial-agnostic `extMulEqByPoly` combiner for `buildFpOneCMul`.
private noncomputable def buildFpOneCMulAux {N d r w p : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)}
    (eAddState : SemiAlgState axioms d)
    (P Q : MvPolynomial (Fin N) ℚ)
    (hP_deg : polyDeg P + polyDeg Q ≤ d)
    (hP_sz : polyTermSize P ≤ p ^ w * 3 ^ w + 1)
    (e5 : SemiAlgEqExt eAddState P
      (r * (12 * p ^ 2 + 4 * p + 10) + 2)
      (r * (p ^ (r + 1) * (200 * p ^ 4 * 3 ^ r + 100)) + 4)) :
    SemiAlgEqExt eAddState (Q * P)
      ((r * (12 * p ^ 2 + 4 * p + 10) + 2) + (4 * polyTermSize Q + 2))
      ((r * (p ^ (r + 1) * (200 * p ^ 4 * 3 ^ r + 100)) + 4) +
        (4 * polyTermSize Q + 2) * (2 * polyTermSize Q * (p ^ w * 3 ^ w + 1) + 2)) := by
  let e5Mul := e5.state.extMulEqByPoly e5.pos_lt e5.neg_lt e5.pos_eq e5.neg_eq Q hP_deg
  have h4s : e5Mul.state.totalSize ≤ e5.state.totalSize +
      (4 * polyTermSize Q + 2) * (2 * polyTermSize Q * (p ^ w * 3 ^ w + 1) + 2) := by
    have ha := e5Mul.size_le
    have hm := Nat.mul_le_mul_left (2 * polyTermSize Q) hP_sz
    have hm2 := Nat.mul_le_mul_left (4 * polyTermSize Q + 2) (Nat.add_le_add_right hm 2)
    omega
  have hst : e5Mul.state.steps.length ≤ eAddState.steps.length +
      ((r * (12 * p ^ 2 + 4 * p + 10) + 2) + (4 * polyTermSize Q + 2)) := by
    have ha := e5.steps_le
    have hb := e5Mul.steps_le
    omega
  have hsz : e5Mul.state.totalSize ≤ eAddState.totalSize +
      ((r * (p ^ (r + 1) * (200 * p ^ 4 * 3 ^ r + 100)) + 4) +
        (4 * polyTermSize Q + 2) * (2 * polyTermSize Q * (p ^ w * 3 ^ w + 1) + 2)) := by
    have ha := e5.size_le
    omega
  exact
    { state := e5Mul.state
      idxPos := e5Mul.idxPos
      idxNeg := e5Mul.idxNeg
      pos_lt := e5Mul.pos_lt
      neg_lt := e5Mul.neg_lt
      pos_eq := e5Mul.pos_eq
      neg_eq := e5Mul.neg_eq
      len_le := le_trans e5.len_le e5Mul.len_le
      steps_le := hst
      size_le := hsz
      preserves := fun i hi =>
        (e5Mul.preserves i (lt_of_lt_of_le hi e5.len_le)).trans (e5.preserves i hi) }

-- Step 2 helper for `buildFpOneC`: wraps `e5` + `extMulEqByPoly` via `buildFpOneCMulAux`.
private noncomputable def buildFpOneCMul {p w n : Nat}
    (hp : 2 ≤ p) (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat)
    (J : List (Fin I.constraints.length))
    {k : Nat} (hk : k < J.length) (c : Nat)
    (eAddState : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) (w + 2))
    (e5 : SemiAlgEqExt eAddState
      (((allFinTuples I.constraints[J[k]].rel.arity p).map
        (tightPoly I.constraints[J[k]])).sum - 1)
      (I.constraints[J[k]].rel.arity * (12 * p ^ 2 + 4 * p + 10) + 2)
      (I.constraints[J[k]].rel.arity *
        (p ^ (I.constraints[J[k]].rel.arity + 1) *
          (200 * p ^ 4 * 3 ^ I.constraints[J[k]].rel.arity + 100)) + 4)) :
    SemiAlgEqExt eAddState
      (ghpQuad (fpL I u J k) (c : Int) *
        (((allFinTuples I.constraints[J[k]].rel.arity p).map
          (tightPoly I.constraints[J[k]])).sum - 1))
      ((I.constraints[J[k]].rel.arity * (12 * p ^ 2 + 4 * p + 10) + 2) +
        (4 * polyTermSize (ghpQuad (fpL I u J k) (c : Int)) + 2))
      ((I.constraints[J[k]].rel.arity *
          (p ^ (I.constraints[J[k]].rel.arity + 1) *
            (200 * p ^ 4 * 3 ^ I.constraints[J[k]].rel.arity + 100)) + 4) +
        (4 * polyTermSize (ghpQuad (fpL I u J k) (c : Int)) + 2) *
          (2 * polyTermSize (ghpQuad (fpL I u J k) (c : Int)) * (p ^ w * 3 ^ w + 1) + 2)) := by
  let con := I.constraints[J[k]]
  let r := con.rel.arity
  have hr_w : r ≤ w := linCon_arity_le con
  let Ssum := ((allFinTuples r p).map (tightPoly con)).sum
  let Q := ghpQuad (fpL I u J k) (c : Int)
  have h5_deg : polyDeg (Ssum - 1) + polyDeg Q ≤ w + 2 := by
    have h1 := le_trans (polyDeg_sub_le Ssum 1)
      (max_le (tightSum_deg_le con.scope) (by rw [polyDeg_one]; omega))
    dsimp only [Q, ghpQuad]
    have hL := fpL_deg_le I u J k
    have h2 := polyDeg_sub_le (fpL I u J k) (MvPolynomial.C ((c : Int) : ℚ))
    have h3 := polyDeg_sub_le (fpL I u J k) (MvPolynomial.C (((c : Int) : ℚ) + 1))
    have h4 := polyDeg_mul_le (fpL I u J k - MvPolynomial.C ((c : Int) : ℚ))
      (fpL I u J k - MvPolynomial.C (((c : Int) : ℚ) + 1))
    simp only [polyDeg_C, Nat.max_zero] at h2 h3
    omega
  have hS5_sz : polyTermSize (Ssum - 1) ≤ p ^ w * 3 ^ w + 1 := by
    have hsub := polyTermSize_sub_le Ssum (1 : MvPolynomial (Fin (n * p)) ℚ)
    have hts := tightSum_termSize_le (p := p) con.scope
    have hpr : p ^ r ≤ p ^ w := Nat.pow_le_pow_right (by omega) hr_w
    have h3 : 3 ^ r ≤ 3 ^ w := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr_w
    have hm := Nat.mul_le_mul hpr h3
    rw [polyTermSize_one] at hsub
    change polyTermSize Ssum ≤ p ^ r * 3 ^ r at hts
    omega
  exact buildFpOneCMulAux eAddState (Ssum - 1) Q h5_deg hS5_sz e5

-- Final helper for `buildFpOneC`.
private noncomputable def buildFpOneCFinal {p w n : Nat}
    (hp : 2 ≤ p) (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat)
    (J : List (Fin I.constraints.length)) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length) (c : Nat)
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) (w + 2))
    (eAdd : SemiAlgExt S
      (ghpQuad (fpL I u J k) (c : Int) *
        ((allFinTuples I.constraints[J[k]].rel.arity p).map
          (tightPoly I.constraints[J[k]])).sum)
      (p ^ I.constraints[J[k]].rel.arity * fpBranchSteps n w p +
        (p ^ I.constraints[J[k]].rel.arity + 2))
      (p ^ I.constraints[J[k]].rel.arity * fpBranchSize n w p +
        (p ^ I.constraints[J[k]].rel.arity + 2) *
          (p ^ I.constraints[J[k]].rel.arity *
            (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w) + 2)))
    (e5Mul : SemiAlgEqExt eAdd.state
      (ghpQuad (fpL I u J k) (c : Int) *
        (((allFinTuples I.constraints[J[k]].rel.arity p).map
          (tightPoly I.constraints[J[k]])).sum - 1))
      ((I.constraints[J[k]].rel.arity * (12 * p ^ 2 + 4 * p + 10) + 2) +
        (4 * polyTermSize (ghpQuad (fpL I u J k) (c : Int)) + 2))
      ((I.constraints[J[k]].rel.arity *
          (p ^ (I.constraints[J[k]].rel.arity + 1) *
            (200 * p ^ 4 * 3 ^ I.constraints[J[k]].rel.arity + 100)) + 4) +
        (4 * polyTermSize (ghpQuad (fpL I u J k) (c : Int)) + 2) *
          (2 * polyTermSize (ghpQuad (fpL I u J k) (c : Int)) * (p ^ w * 3 ^ w + 1) + 2))) :
    SemiAlgExt S (ghpQuad (fpL I u J k) (c : Int))
      (fpOneCSteps n w p) (fpOneCSize n w p) := by
  let con := I.constraints[J[k]]
  let r := con.rel.arity
  have hr_w : r ≤ w := linCon_arity_le con
  let B := 16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 * 3 ^ w
  have hQ_sz := ghpQuad_fpL_termSize_le I u J k hJ (by omega) (c : Int)
  let eFinal := e5Mul.state.extAdd (lt_of_lt_of_le eAdd.idx_lt e5Mul.len_le) e5Mul.neg_lt
  have heFin_eq : eFinal.state.line eFinal.idx = ghpQuad (fpL I u J k) (c : Int) := by
    rw [eFinal.line_eq, e5Mul.preserves eAdd.idx eAdd.idx_lt, eAdd.line_eq, e5Mul.neg_eq]
    ring
  have h5s : eFinal.state.totalSize ≤ e5Mul.state.totalSize +
      (16 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ 2 + 1) := by
    refine le_trans eFinal.size_le ?_
    have hln : e5Mul.state.line eAdd.idx + e5Mul.state.line e5Mul.idxNeg =
        ghpQuad (fpL I u J k) (c : Int) := by
      rw [← eFinal.line_eq]; exact heFin_eq
    rw [hln]; omega
  have hAdd_st : eAdd.state.steps.length ≤
      (S.steps.length + p ^ r * fpBranchSteps n w p) + (p ^ r + 2) := by
    have h := eAdd.steps_le
    dsimp only [r, con]
    omega
  have hAdd_sz : eAdd.state.totalSize ≤
      (S.totalSize + p ^ r * fpBranchSize n w p) + (p ^ r + 2) * (p ^ r * B + 2) := by
    have h := eAdd.size_le
    dsimp only [r, con, B]
    omega
  let S3 := eAdd.state.steps.length + (r * (12 * p ^ 2 + 4 * p + 10) + 2)
  let Sz3 := eAdd.state.totalSize + (r * (p ^ (r + 1) * (200 * p ^ 4 * 3 ^ r + 100)) + 4)
  have hMul_st : e5Mul.state.steps.length ≤
      S3 + (4 * polyTermSize (ghpQuad (fpL I u J k) (c : Int)) + 2) := by
    have h := e5Mul.steps_le
    dsimp only [S3, r, con] at h ⊢
    omega
  have hMul_sz : e5Mul.state.totalSize ≤
      Sz3 + (4 * polyTermSize (ghpQuad (fpL I u J k) (c : Int)) + 2) *
        (2 * polyTermSize (ghpQuad (fpL I u J k) (c : Int)) * (p ^ w * 3 ^ w + 1) + 2) := by
    have h := e5Mul.size_le
    dsimp only [Sz3, r, con] at h ⊢
    omega
  exact
    { state := eFinal.state
      idx := eFinal.idx
      idx_lt := eFinal.idx_lt
      line_eq := heFin_eq
      len_le := le_trans eAdd.len_le (le_trans e5Mul.len_le eFinal.len_le)
      steps_le := fp_onec_st_arith r n w p S.steps.length (S.steps.length + p ^ r * fpBranchSteps n w p)
        eAdd.state.steps.length S3 e5Mul.state.steps.length eFinal.state.steps.length _
        hr_w hp (le_refl _) hAdd_st (le_refl _) hMul_st eFinal.steps_le hQ_sz
      size_le := fp_onec_sz_arith r n w p S.totalSize (S.totalSize + p ^ r * fpBranchSize n w p)
        eAdd.state.totalSize Sz3 e5Mul.state.totalSize eFinal.state.totalSize B _
        hr_w hp (le_refl _) hAdd_sz (le_refl _) hMul_sz h5s rfl hQ_sz
      preserves := fun i hi => by
        have ha := eAdd.preserves i hi
        have hb := e5Mul.preserves i (lt_of_lt_of_le hi eAdd.len_le)
        have hc' := eFinal.preserves i (lt_of_lt_of_le hi (le_trans eAdd.len_le e5Mul.len_le))
        exact hc'.trans (hb.trans ha) }

private noncomputable def buildFpOneC {p w n : Nat}
    (hp : 2 ≤ p) (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat) (hu : ∀ i, u i < p)
    (J : List (Fin I.constraints.length)) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length) (c : Nat) (hc : c ≤ fpCMax n w p k)
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) (w + 2))
    (idxsNext : List Nat)
    (hnext : ∀ dNext ≤ fpCMax n w p (k + 1), idxsNext.getD dNext 0 < S.steps.length ∧
      S.line (idxsNext.getD dNext 0) = ghpQuad (fpL I u J (k + 1)) (dNext : Int)) :
    SemiAlgExt S (ghpQuad (fpL I u J k) (c : Int))
      (fpOneCSteps n w p) (fpOneCSize n w p) :=
  let eAdd := buildFpOneCStepAdd hp I u hu J hJ hk c hc S idxsNext hnext
  have hr_w : I.constraints[J[k]].rel.arity ≤ w := linCon_arity_le I.constraints[J[k]]
  let e5 := atserias15_lemma_5_tight eAdd.state (by omega) I.constraints[J[k]] (by omega)
  let e5Mul := buildFpOneCMul hp I u J hk c eAdd.state e5
  buildFpOneCFinal hp I u J hJ hk c S eAdd e5Mul

private noncomputable def buildFpCList {p w n : Nat}
    (hp : 2 ≤ p) (I : CSPInstance (linTemplate p w) n)
    (u : Fin I.constraints.length → Nat) (hu : ∀ i, u i < p)
    (J : List (Fin I.constraints.length)) (hJ : J.length ≤ n + 1)
    {k : Nat} (hk : k < J.length)
    (S : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) (w + 2))
    (idxsNext : List Nat)
    (hnext : ∀ dNext ≤ fpCMax n w p (k + 1), idxsNext.getD dNext 0 < S.steps.length ∧
      S.line (idxsNext.getD dNext 0) = ghpQuad (fpL I u J (k + 1)) (dNext : Int))
    (off len : Nat) (hbound : off + len ≤ fpCMax n w p k + 1) :
    { out : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) (w + 2) × List Nat //
      S.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤ S.steps.length + len * fpOneCSteps n w p ∧
      out.1.totalSize ≤ S.totalSize + len * fpOneCSize n w p ∧
      (∀ i < S.steps.length, out.1.line i = S.line i) ∧
      out.2.length = len ∧
      (∀ j < len, out.2.getD j 0 < out.1.steps.length ∧
        out.1.line (out.2.getD j 0) = ghpQuad (fpL I u J k) ((off + j : Nat) : Int)) } := by
  induction len generalizing S off with
  | zero =>
      refine ⟨(S, []), le_refl _, by simp, by simp, fun _ _ => rfl, rfl, ?_⟩
      intro _ hj; omega
  | succ m' ih =>
      have hc_le : off ≤ fpCMax n w p k := by omega
      let e1 := buildFpOneC hp I u hu J hJ hk off hc_le S idxsNext hnext
      have hnext1 : ∀ dNext ≤ fpCMax n w p (k + 1),
          idxsNext.getD dNext 0 < e1.state.steps.length ∧
          e1.state.line (idxsNext.getD dNext 0) = ghpQuad (fpL I u J (k + 1)) (dNext : Int) :=
        fun dNext hd =>
          let h0 := hnext dNext hd
          ⟨lt_of_lt_of_le h0.1 e1.len_le, (e1.preserves _ h0.1).trans h0.2⟩
      let r2 := ih e1.state hnext1 (off + 1) (by omega)
      obtain ⟨hlen2, hst2, hsz2, hpres2, hlen2_eq, hget2⟩ := r2.property
      refine ⟨(r2.1.1, e1.idx :: r2.1.2), le_trans e1.len_le hlen2, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; have h1 := e1.steps_le; rw [Nat.succ_mul m']; omega
      · dsimp only; have h1 := e1.size_le; rw [Nat.succ_mul m']; omega
      · intro i hi; exact (hpres2 i (lt_of_lt_of_le hi e1.len_le)).trans (e1.preserves i hi)
      · simp [hlen2_eq]
      · intro j hj
        cases j with
        | zero =>
            refine ⟨lt_of_lt_of_le e1.idx_lt hlen2, ?_⟩
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
            exact (hpres2 e1.idx e1.idx_lt).trans e1.line_eq
        | succ t =>
            have ht := hget2 t (by omega)
            refine ⟨ht.1, ?_⟩
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at ht ⊢
            rw [ht.2]; congr 2; omega

private theorem sum_countP_mul_eq_zmod {n r p : Nat} (scope : Fin r → Fin n) (x : Fin n → ZMod p) :
    ∀ ts : List (Fin r),
      ∑ j : Fin n, ((ts.countP fun t => decide (scope t = j) : Nat) : ZMod p) * x j =
        (ts.map fun t => x (scope t)).sum
  | [] => by simp
  | t :: rest => by
      have ih := sum_countP_mul_eq_zmod scope x rest
      rw [List.map_cons, List.sum_cons, ← ih]
      have hite : ∑ j : Fin n, (if scope t = j then (1 : ZMod p) else 0) * x j = x (scope t) := by
        rw [Finset.sum_eq_single (scope t)]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [← hite, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.countP_cons]
      by_cases hc : scope t = j
      · simp only [hc, decide_true, ↓reduceIte, one_mul, Nat.cast_add, Nat.cast_one, add_mul]
        exact add_comm _ _
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, zero_mul, zero_add]

private theorem zmod_sum_map_eq_nat {α : Type} {p : Nat} [NeZero p] (xs : List α)
    (u : α → ZMod p) (f : α → Nat) :
    (xs.map fun x => u x * ((f x : Nat) : ZMod p)).sum =
      (((xs.map fun x => (u x).val * f x).sum : Nat) : ZMod p) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ih]

private theorem fp_base_steps_arith (tsLen len n w p st : Nat)
    (hp : 2 ≤ p) (hts : tsLen ≤ (n + 1) ^ 2 * (w + 1) * p ^ 2)
    (hlen : len ≤ (n + 1) * (w + 1) * p + 1)
    (hst : st ≤ (4 * tsLen + 2) * (len + tsLen + 1)) :
    st ≤ 10 ^ 3 * (n + 2) ^ 4 * (w + 2) ^ 2 * p ^ 4 := by
  let B := (n + 2) ^ 2 * (w + 2) * p ^ 2
  let C := (n + 2) ^ 4 * (w + 2) ^ 2 * p ^ 4
  have hp1 : 1 ≤ p := by omega
  have h1 : (n + 1) ^ 2 * (w + 1) * p ^ 2 ≤ B :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)) (le_refl _)
  have hbase_pos : 1 ≤ B :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) (Nat.pow_pos hp1)
  have hlen2 : len ≤ 2 * B := by
    have ha : n + 1 ≤ (n + 2) ^ 2 := le_trans (by omega : n + 1 ≤ n + 2)
      (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))
    have hb : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right p hp1
    have hm := Nat.mul_le_mul (Nat.mul_le_mul ha (by omega : w + 1 ≤ w + 2)) hb
    dsimp [B] at hbase_pos ⊢
    omega
  have ha : 4 * tsLen + 2 ≤ 6 * B := by omega
  have hb : len + tsLen + 1 ≤ 4 * B := by omega
  have hm := Nat.mul_le_mul ha hb
  have hring : 6 * B * (4 * B) = 24 * C := by dsimp [B, C]; ring
  have hle : 24 * C ≤ 10 ^ 3 * C := Nat.mul_le_mul_right C (by decide : 24 ≤ 10 ^ 3)
  have hC : 10 ^ 3 * (n + 2) ^ 4 * (w + 2) ^ 2 * p ^ 4 = 10 ^ 3 * C := by dsimp [C]; ring
  omega

private theorem fp_base_size_arith (tsLen len n w p sz : Nat)
    (hp : 2 ≤ p) (hts : tsLen ≤ (n + 1) ^ 2 * (w + 1) * p ^ 2)
    (hlen : len ≤ (n + 1) * (w + 1) * p + 1)
    (hsz : sz ≤ (4 * tsLen + 2) * (len + tsLen + 1) * (12 * (2 * tsLen + 2) ^ 2 + 1)) :
    sz ≤ 10 ^ 5 * (n + 2) ^ 8 * (w + 2) ^ 4 * p ^ 8 := by
  let B := (n + 2) ^ 2 * (w + 2) * p ^ 2
  let C := (n + 2) ^ 4 * (w + 2) ^ 2 * p ^ 4
  let D := (n + 2) ^ 8 * (w + 2) ^ 4 * p ^ 8
  have hp1 : 1 ≤ p := by omega
  have h1 : (n + 1) ^ 2 * (w + 1) * p ^ 2 ≤ B :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)) (le_refl _)
  have hbase_pos : 1 ≤ B :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) (Nat.pow_pos hp1)
  have h2ts : 2 * tsLen + 2 ≤ 4 * B := by omega
  have hsq : (2 * tsLen + 2) ^ 2 ≤ 16 * C := by
    have hm := Nat.pow_le_pow_left h2ts 2
    have heq : (4 * B) ^ 2 = 16 * C := by dsimp [B, C]; ring
    omega
  have h12 : 12 * (2 * tsLen + 2) ^ 2 + 1 ≤ 200 * C := by
    have hpos : 1 ≤ C :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos hp1)
    omega
  have hst24 : (4 * tsLen + 2) * (len + tsLen + 1) ≤ 24 * C := by
    have hlen2 : len ≤ 2 * B := by
      have ha : n + 1 ≤ (n + 2) ^ 2 := le_trans (by omega : n + 1 ≤ n + 2)
        (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))
      have hb : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right p hp1
      have hm2 := Nat.mul_le_mul (Nat.mul_le_mul ha (by omega : w + 1 ≤ w + 2)) hb
      dsimp [B] at hbase_pos ⊢
      omega
    have ha : 4 * tsLen + 2 ≤ 6 * B := by omega
    have hb : len + tsLen + 1 ≤ 4 * B := by omega
    have hm2 := Nat.mul_le_mul ha hb
    have hr2 : 6 * B * (4 * B) = 24 * C := by dsimp [B, C]; ring
    omega
  have hm_fin := Nat.mul_le_mul hst24 h12
  have heq2 : 24 * C * (200 * C) = 4800 * D := by dsimp [C, D]; ring
  have hle : 4800 * D ≤ 10 ^ 5 * D := Nat.mul_le_mul_right D (by decide : 4800 ≤ 10 ^ 5)
  have hD : 10 ^ 5 * (n + 2) ^ 8 * (w + 2) ^ 4 * p ^ 8 = 10 ^ 5 * D := by dsimp [D]; ring
  omega

private theorem fp_final_steps_arith (rev n w p stBase st : Nat)
    (hp : 2 ≤ p) (hrev : rev ≤ n + 1)
    (h1 : stBase ≤ 10 ^ 3 * (n + 2) ^ 4 * (w + 2) ^ 2 * p ^ 4)
    (h2 : st ≤ stBase + rev * (((n + 1) * (w + 1) * p + 1) * fpOneCSteps n w p)) :
    st + 1 ≤ 10 ^ 5 * (n + 2) ^ 5 * (w + 2) ^ 4 * p ^ (w + 5) := by
  dsimp only [fpOneCSteps] at h2
  let Q := (n + 2) ^ 5 * (w + 2) ^ 4 * p ^ (w + 5)
  have hp1 : 1 ≤ p := by omega
  have hrev2 : rev ≤ n + 2 := by omega
  have hlen : (n + 1) * (w + 1) * p + 1 ≤ 2 * (n + 2) * (w + 2) * p := by
    have h1' : (n + 1) * (w + 1) ≤ (n + 2) * (w + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h2' := Nat.mul_le_mul_right p h1'
    have hpos : 1 ≤ (n + 2) * (w + 2) * p := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hp1
    have h2P : 2 * (n + 2) * (w + 2) * p = (n + 2) * (w + 2) * p + (n + 2) * (w + 2) * p := by ring
    omega
  have hm := Nat.mul_le_mul hrev2 (Nat.mul_le_mul_right (200 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (w + 2)) hlen)
  have hmul : (n + 2) * (2 * (n + 2) * (w + 2) * p * (200 * (n + 2) ^ 2 * (w + 2) ^ 2 * p ^ (w + 2))) =
      400 * ((n + 2) ^ 4 * (w + 2) ^ 3 * p ^ (w + 3)) := by
    calc _ = 400 * ((n + 2) ^ 4 * (w + 2) ^ 3 * (p * p ^ (w + 2))) := by ring
      _ = 400 * ((n + 2) ^ 4 * (w + 2) ^ 3 * p ^ (w + 3)) := by rw [← pow_succ']
  have hn45 : (n + 2) ^ 4 ≤ (n + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hw24 : (w + 2) ^ 2 ≤ (w + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hw34 : (w + 2) ^ 3 ≤ (w + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp4 : p ^ 4 ≤ p ^ (w + 5) := Nat.pow_le_pow_right hp1 (by omega)
  have hp3 : p ^ (w + 3) ≤ p ^ (w + 5) := Nat.pow_le_pow_right hp1 (by omega)
  have hb1 : stBase ≤ 10 ^ 3 * Q := by
    have hm1 := Nat.mul_le_mul (Nat.mul_le_mul hn45 hw24) hp4
    have hm2 := Nat.mul_le_mul_left (10 ^ 3) hm1
    have hl : 10 ^ 3 * ((n + 2) ^ 4 * (w + 2) ^ 2 * p ^ 4) =
        10 ^ 3 * (n + 2) ^ 4 * (w + 2) ^ 2 * p ^ 4 := by ring
    have hr : 10 ^ 3 * Q = 10 ^ 3 * ((n + 2) ^ 5 * (w + 2) ^ 4 * p ^ (w + 5)) := rfl
    omega
  have hb2 : 400 * ((n + 2) ^ 4 * (w + 2) ^ 3 * p ^ (w + 3)) ≤ 400 * Q :=
    Nat.mul_le_mul_left 400 (Nat.mul_le_mul (Nat.mul_le_mul hn45 hw34) hp3)
  have hpos : 1 ≤ Q :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos hp1)
  have hQ : 10 ^ 5 * (n + 2) ^ 5 * (w + 2) ^ 4 * p ^ (w + 5) = 10 ^ 5 * Q := by dsimp [Q]; ring
  omega

private theorem fp_final_size_arith (rev n w p szBase sz : Nat)
    (hp : 2 ≤ p) (hrev : rev ≤ n + 1)
    (h1 : szBase ≤ 10 ^ 5 * (n + 2) ^ 8 * (w + 2) ^ 4 * p ^ 8)
    (h2 : sz ≤ szBase + rev * (((n + 1) * (w + 1) * p + 1) * fpOneCSize n w p)) :
    sz + 2 ≤ 10 ^ 8 * (n + 2) ^ 8 * (w + 2) ^ 5 * p ^ (4 * w + 8) := by
  dsimp only [fpOneCSize] at h2
  let R := (n + 2) ^ 8 * (w + 2) ^ 5 * p ^ (4 * w + 8)
  have hp1 : 1 ≤ p := by omega
  have hrev2 : rev ≤ n + 2 := by omega
  have hlen : (n + 1) * (w + 1) * p + 1 ≤ 2 * (n + 2) * (w + 2) * p := by
    have h1' : (n + 1) * (w + 1) ≤ (n + 2) * (w + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h2' := Nat.mul_le_mul_right p h1'
    have hpos : 1 ≤ (n + 2) * (w + 2) * p := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hp1
    have h2P : 2 * (n + 2) * (w + 2) * p = (n + 2) * (w + 2) * p + (n + 2) * (w + 2) * p := by ring
    omega
  have hm := Nat.mul_le_mul hrev2
    (Nat.mul_le_mul_right (2 * 10 ^ 5 * (n + 2) ^ 4 * (w + 2) ^ 4 * p ^ (4 * w + 6)) hlen)
  have hmul : (n + 2) * (2 * (n + 2) * (w + 2) * p *
      (2 * 10 ^ 5 * (n + 2) ^ 4 * (w + 2) ^ 4 * p ^ (4 * w + 6))) =
      4 * 10 ^ 5 * ((n + 2) ^ 6 * (w + 2) ^ 5 * p ^ (4 * w + 7)) := by
    calc _ = 4 * 10 ^ 5 * ((n + 2) ^ 6 * (w + 2) ^ 5 * (p * p ^ (4 * w + 6))) := by ring
      _ = 4 * 10 ^ 5 * ((n + 2) ^ 6 * (w + 2) ^ 5 * p ^ (4 * w + 7)) := by rw [← pow_succ']
  have hw45 : (w + 2) ^ 4 ≤ (w + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hn68 : (n + 2) ^ 6 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp8 : p ^ 8 ≤ p ^ (4 * w + 8) := Nat.pow_le_pow_right hp1 (by omega)
  have hp7 : p ^ (4 * w + 7) ≤ p ^ (4 * w + 8) := Nat.pow_le_pow_right hp1 (by omega)
  have hb1 : szBase ≤ 10 ^ 5 * R := by
    have hm1 := Nat.mul_le_mul (Nat.mul_le_mul_left ((n + 2) ^ 8) hw45) hp8
    have hm2 := Nat.mul_le_mul_left (10 ^ 5) hm1
    have hl : 10 ^ 5 * ((n + 2) ^ 8 * (w + 2) ^ 4 * p ^ 8) =
        10 ^ 5 * (n + 2) ^ 8 * (w + 2) ^ 4 * p ^ 8 := by ring
    have hr : 10 ^ 5 * R = 10 ^ 5 * ((n + 2) ^ 8 * (w + 2) ^ 5 * p ^ (4 * w + 8)) := rfl
    omega
  have hb2 : 4 * 10 ^ 5 * ((n + 2) ^ 6 * (w + 2) ^ 5 * p ^ (4 * w + 7)) ≤ 4 * 10 ^ 5 * R :=
    Nat.mul_le_mul_left (4 * 10 ^ 5) (Nat.mul_le_mul (Nat.mul_le_mul_right ((w + 2) ^ 5) hn68) hp7)
  have hpos : 1 ≤ R :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos hp1)
  have hR : 10 ^ 8 * (n + 2) ^ 8 * (w + 2) ^ 5 * p ^ (4 * w + 8) = 10 ^ 8 * R := by dsimp [R]; ring
  omega

/-- **Atserias15 Theorem 2 (`atserias15_theorem_2_fp_csp`):**
For every prime `p` (`hp : Nat.Prime p`), arity bound `w`, and unsatisfiable `CSP(linTemplate p w)`
instance `I : CSPInstance (linTemplate p w) n`, constructs a dynamic degree-`(w + 2)` semi-algebraic
(`LS_{w+2}`) refutation `π : DynamicSemiAlgCNFProof (w + 2) (cspToCNF I)` of step length and size
polynomial in `n, w, p, p^w`. -/
theorem atserias15_theorem_2_fp_csp {p w n : Nat} (hp : Nat.Prime p)
    (I : CSPInstance (linTemplate p w) n) (huns : CSPUnsat I) :
    ∃ π : DynamicSemiAlgCNFProof (w + 2) (cspToCNF I),
      π.length ≤ 10 ^ 5 * (n + 2) ^ 5 * (w + 2) ^ 4 * p ^ (w + 5) ∧
      π.size ≤ 10 ^ 8 * (n + 2) ^ 8 * (w + 2) ^ 5 * p ^ (4 * w + 8) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  let m := I.constraints.length
  let Amat : Fin m → Fin n → ZMod p := fun i v =>
    ((List.finRange I.constraints[i].rel.arity).countP
      fun t => decide (I.constraints[i].scope t = v) : ZMod p)
  let bvec : Fin m → ZMod p := fun i => ((linConRHS I.constraints[i]).val : ZMod p)
  have hinc : ∀ x : Fin n → ZMod p, ∃ i : Fin m, (∑ v : Fin n, Amat i v * x v) ≠ bvec i := by
    intro x
    let φ : Fin n → Fin p := fun v => ⟨(x v).val, ZMod.val_lt _⟩
    have hfa : I.eval φ = false := huns φ
    have hex : ∃ i : Fin m, I.constraints[i].satisfiedBy φ = false := by
      by_contra hall
      push Not at hall
      have htrue : I.eval φ = true := by
        rw [CSPInstance.eval_eq_true_iff]
        intro con hcon
        obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hcon
        cases hev : I.constraints[i].satisfiedBy φ with
        | true => rfl
        | false => exact absurd hev (hall ⟨i, hi_lt⟩)
      rw [htrue] at hfa
      cases hfa
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, fun heq => ?_⟩
    have hsum_z : (∑ v : Fin n, Amat i v * x v) = ((finSumNat fun t =>
        φ (I.constraints[i].scope t) : Nat) : ZMod p) := by
      dsimp only [Amat, finSumNat]
      rw [sum_countP_mul_eq_zmod I.constraints[i].scope x (List.finRange I.constraints[i].rel.arity)]
      have hl : ((List.finRange I.constraints[i].rel.arity).map fun t => x (I.constraints[i].scope t)) =
          ((List.finRange I.constraints[i].rel.arity).map fun t =>
            ((φ (I.constraints[i].scope t)).val : ZMod p)) := by
        refine List.map_congr_left fun t _ => ?_
        dsimp only [φ]; rw [ZMod.natCast_zmod_val]
      rw [hl, Nat.cast_list_sum, List.map_map]
      rfl
    rw [hsum_z] at heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (linConRHS I.constraints[i]).isLt] at hval
    have hsat : I.constraints[i].satisfiedBy φ = true := by
      dsimp only [CSPConstraint.satisfiedBy]
      rw [linCon_holds_iff, hval]
      simp
    rw [hsat] at hi
    cases hi
  obtain ⟨u, huA, hub, hu_card⟩ := field_inconsistent_has_dual_sparse m n Amat bvec hinc
  let uNat : Fin m → Nat := fun i => (u i).val
  have hu_lt : ∀ i : Fin m, uNat i < p := fun i => ZMod.val_lt (u i)
  let J : List (Fin m) := (List.finRange m).filter fun i => decide (u i ≠ 0)
  have hJ_nd : J.Nodup := (List.nodup_finRange m).filter _
  have hJ_len : J.length ≤ n + 1 := by
    have hmem : ∀ x ∈ J, x ∈ (Finset.univ.filter fun i : Fin m => u i ≠ 0) := fun x hx => by
      dsimp only [J] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true (List.mem_filter.mp hx).2⟩
    have hsub : J.toFinset ⊆ Finset.univ.filter fun i : Fin m => u i ≠ 0 :=
      fun x hx => hmem x (List.mem_toFinset.mp hx)
    rw [← List.toFinset_card_of_nodup hJ_nd]
    exact le_trans (Finset.card_le_card hsub) hu_card
  have hfilter_u : ∀ g : Fin m → ZMod p, (J.map fun i => u i * g i).sum = ∑ i : Fin m, u i * g i := by
    intro g
    have h1 : (J.map fun i => u i * g i).sum =
        ((List.finRange m).map fun i => if decide (u i ≠ 0) then u i * g i else 0).sum := by
      dsimp only [J]
      clear huA hub hu_card hJ_nd hJ_len
      induction (List.finRange m) with
      | nil => simp
      | cons i is ih =>
          rw [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases hi : u i = 0
          · have hd : decide (u i ≠ 0) = false := decide_eq_false (not_not.mpr hi)
            simp only [hd, Bool.false_eq_true, ↓reduceIte, zero_add]
            exact ih
          · have hd : decide (u i ≠ 0) = true := decide_eq_true hi
            simp only [hd, ↓reduceIte, List.map_cons, List.sum_cons, ih]
    rw [h1, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : u i = 0
    · simp [hi]
    · simp [hi]
  have hdiv : ∀ v : Fin n, p ∣ fpOcc I uNat J v := fun v => by
    have h0 := huA v
    rw [← hfilter_u (fun i => Amat i v)] at h0
    have hz := zmod_sum_map_eq_nat J u fun i =>
      (List.finRange I.constraints[i].rel.arity).countP
        fun t => decide (I.constraints[i].scope t = v)
    change (J.map fun i => u i * Amat i v).sum = 0 at h0
    rw [h0] at hz
    have hv0 := congrArg ZMod.val hz.symm
    rw [ZMod.val_natCast, ZMod.val_zero] at hv0
    exact Nat.dvd_of_mod_eq_zero hv0
  let Sb := (J.map fun i => uNat i * (linConRHS I.constraints[i]).val).sum
  have hSb_mod : Sb % p = 1 := by
    have h1 := hub
    rw [← hfilter_u bvec] at h1
    have hz := zmod_sum_map_eq_nat J u fun i => (linConRHS I.constraints[i]).val
    change (J.map fun i => u i * bvec i).sum = 1 at h1
    rw [h1] at hz
    have hv1 := congrArg ZMod.val hz.symm
    rw [ZMod.val_natCast, ZMod.val_one] at hv1
    exact hv1
  have hSb_le : Sb ≤ J.length * (p * p) := by
    dsimp only [Sb]
    have hgo : ∀ js : List (Fin m),
        (js.map fun i => uNat i * (linConRHS I.constraints[i]).val).sum ≤ js.length * (p * p) := by
      intro js; induction js with
      | nil => simp
      | cons i qs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have hm := Nat.mul_le_mul (Nat.le_of_lt (hu_lt i))
            (Nat.le_of_lt (linConRHS I.constraints[i]).isLt)
          omega
    exact hgo J
  let S0 : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) (w + 2) := SemiAlgState.empty _ _
  let terms := ((List.finRange n).flatMap fun v =>
    (List.finRange p).map fun a => (cspVar v a, (((fpOcc I uNat J v / p) * a.val : Nat) : Int))).filter
      fun t => decide (t.2 ≠ 0)
  let tsBase := unaryTermsOfIntVec terms
  have hdeg_ts : (if tsBase.isEmpty then 0 else 3) ≤ w + 2 := by
    by_cases hw0 : w = 0
    · subst hw0
      have hnil := fpL_base_terms_empty_of_w0 I uNat J
      change tsBase = [] at hnil
      simp [hnil]
    · have : 1 ≤ w := Nat.pos_of_ne_zero hw0
      split_ifs <;> omega
  let lenBase := (n + 1) * (w + 1) * p + 1
  let rBase := ghp02IntervalDeriv S0 tsBase hdeg_ts 0 lenBase
  obtain ⟨_, hstBase, hszBase, _, _, hgetBase⟩ := rBase.property
  let SBase := rBase.1.1
  let idxsBase := rBase.1.2
  have hS0_st : S0.steps.length = 0 := rfl
  have hS0_sz : S0.totalSize = 0 := rfl
  have hts_le := fpL_base_terms_len_le I uNat hu_lt J hJ_len
  have hSBase_st : SBase.steps.length ≤ 10 ^ 3 * (n + 2) ^ 4 * (w + 2) ^ 2 * p ^ 4 := by
    refine fp_base_steps_arith tsBase.length lenBase n w p SBase.steps.length hp2 hts_le (le_refl _) ?_
    refine le_trans hstBase ?_; rw [hS0_st, Nat.zero_add]
  have hSBase_sz : SBase.totalSize ≤ 10 ^ 5 * (n + 2) ^ 8 * (w + 2) ^ 4 * p ^ 8 := by
    refine fp_base_size_arith tsBase.length lenBase n w p SBase.totalSize hp2 hts_le (le_refl _) ?_
    refine le_trans hszBase ?_; rw [hS0_sz, Nat.zero_add]
  have hcMax_le : ∀ k ≤ J.length, fpCMax n w p k ≤ (n + 1) * (w + 1) * p := by
    intro k hk
    dsimp only [fpCMax]
    have hm : k * (p * w) ≤ (n + 1) * (p * w) := Nat.mul_le_mul_right (p * w) (by omega)
    have hring : (n + 1) * (w + 1) * p = (n + 1) * p + (n + 1) * (p * w) := by ring
    omega
  have hbase_inv : ∀ c ≤ fpCMax n w p J.length,
      idxsBase.getD c 0 < SBase.steps.length ∧
      SBase.line (idxsBase.getD c 0) = ghpQuad (fpL I uNat J J.length) (c : Int) := by
    intro c hc
    have hlt : c < lenBase := lt_of_le_of_lt (le_trans hc (hcMax_le J.length (le_refl _))) (Nat.lt_succ_self _)
    have h0 := hgetBase c hlt
    refine ⟨h0.1, h0.2.trans ?_⟩
    congr 1
    · exact (fpL_base_eq_ghpLin hp.one_le I uNat J hdiv).symm
    · simp
  have hback : ∀ (rev k : Nat), rev + k = J.length →
      { out : SemiAlgState (cnfToSemiAlgAxioms (cspToCNF I)) (w + 2) × List Nat //
        SBase.steps.length ≤ out.1.steps.length ∧
        out.1.steps.length ≤ SBase.steps.length + rev * (((n + 1) * (w + 1) * p + 1) * fpOneCSteps n w p) ∧
        out.1.totalSize ≤ SBase.totalSize + rev * (((n + 1) * (w + 1) * p + 1) * fpOneCSize n w p) ∧
        (∀ c ≤ fpCMax n w p k, out.2.getD c 0 < out.1.steps.length ∧
          out.1.line (out.2.getD c 0) = ghpQuad (fpL I uNat J k) (c : Int)) } := by
    intro rev
    induction rev with
    | zero =>
        intro k hk
        have hkj : k = J.length := by omega
        subst hkj
        exact ⟨(SBase, idxsBase), le_refl _, by simp, by simp, hbase_inv⟩
    | succ r ih =>
        intro k hk
        have hkj : k < J.length := by omega
        obtain ⟨⟨S1, idxs1⟩, hlen1, hst1, hsz1, hinv1⟩ := ih (k + 1) (by omega)
        have hbound : 0 + (fpCMax n w p k + 1) ≤ fpCMax n w p k + 1 := by simp
        let r2 := buildFpCList hp2 I uNat hu_lt J hJ_len hkj S1 idxs1 hinv1 0 (fpCMax n w p k + 1) hbound
        obtain ⟨hlen2, hst2, hsz2, _, _, hget2⟩ := r2.property
        have hk1_le : fpCMax n w p k + 1 ≤ (n + 1) * (w + 1) * p + 1 :=
          Nat.succ_le_succ (hcMax_le k (by omega))
        have hst2' : r2.1.1.steps.length ≤ S1.steps.length + ((n + 1) * (w + 1) * p + 1) * fpOneCSteps n w p :=
          le_trans hst2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk1_le) _)
        have hsz2' : r2.1.1.totalSize ≤ S1.totalSize + ((n + 1) * (w + 1) * p + 1) * fpOneCSize n w p :=
          le_trans hsz2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk1_le) _)
        refine ⟨r2.1, le_trans hlen1 hlen2, ?_, ?_, fun c hc => ?_⟩
        · dsimp only at hst1
          calc
            r2.1.1.steps.length ≤ S1.steps.length + ((n + 1) * (w + 1) * p + 1) * fpOneCSteps n w p := hst2'
            _ ≤ (SBase.steps.length + r * (((n + 1) * (w + 1) * p + 1) * fpOneCSteps n w p)) +
                  ((n + 1) * (w + 1) * p + 1) * fpOneCSteps n w p := Nat.add_le_add_right hst1 _
            _ = SBase.steps.length + (r + 1) * (((n + 1) * (w + 1) * p + 1) * fpOneCSteps n w p) := by ring
        · dsimp only at hsz1
          calc
            r2.1.1.totalSize ≤ S1.totalSize + ((n + 1) * (w + 1) * p + 1) * fpOneCSize n w p := hsz2'
            _ ≤ (SBase.totalSize + r * (((n + 1) * (w + 1) * p + 1) * fpOneCSize n w p)) +
                  ((n + 1) * (w + 1) * p + 1) * fpOneCSize n w p := Nat.add_le_add_right hsz1 _
            _ = SBase.totalSize + (r + 1) * (((n + 1) * (w + 1) * p + 1) * fpOneCSize n w p) := by ring
        · simpa only [Nat.zero_add] using hget2 c (by omega)
  obtain ⟨⟨SZero, idxsZero⟩, _, hstZero, hszZero, hinvZero⟩ := hback J.length 0 (Nat.add_zero _)
  let q0 := Sb / p
  have hSb_eq : Sb = p * q0 + 1 := by
    have hdm := Nat.div_add_mod Sb p
    rw [hSb_mod] at hdm
    exact hdm.symm
  have hq0_le : q0 ≤ fpCMax n w p 0 := by
    dsimp only [q0, fpCMax]
    rw [Nat.zero_mul, Nat.add_zero]
    exact Nat.div_le_of_le_mul (by
      have hm := Nat.mul_le_mul_right (p * p) hJ_len
      have hring : p * ((n + 1) * p) = (n + 1) * (p * p) := by ring
      omega)
  obtain ⟨hq_lt, hq_eq⟩ := hinvZero q0 hq0_le
  have hL0_eq : fpL I uNat J 0 = MvPolynomial.C ((q0 : ℚ) + 1 / (p : ℚ)) := by
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    dsimp only [fpL]
    simp only [List.take_zero, List.drop_zero, List.map_nil, List.sum_nil, zero_add]
    have hcast : ((J.map fun i =>
        (MvPolynomial.C ((uNat i : ℚ) * ((linConRHS I.constraints[i]).val : ℚ)) :
          MvPolynomial (Fin (n * p)) ℚ)).sum) =
        (MvPolynomial.C (Sb : ℚ) : MvPolynomial (Fin (n * p)) ℚ) := by
      dsimp only [Sb]
      clear hSb_mod hSb_eq hSb_le hq0_le
      induction J with
      | nil => simp
      | cons i js ih =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, map_add, ih]
    rw [hcast, hSb_eq, MvPolynomial.smul_eq_C_mul, ← map_mul]
    congr 1
    push_cast
    field_simp [hp0]
  have hq_val : SZero.line (idxsZero.getD q0 0) =
      MvPolynomial.C (-((p - 1 : Nat) : ℚ) / ((p : ℚ) ^ 2)) := by
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [hq_eq, hL0_eq]
    dsimp only [ghpQuad]
    push_cast
    simp only [← map_sub, ← map_mul]
    congr 1
    have hpm : ((p - 1 : Nat) : ℚ) = (p : ℚ) - 1 := by
      have : 1 ≤ p := hp.one_le
      exact Nat.cast_sub this
    rw [hpm]
    field_simp [hp0]
    ring
  let coeff : ℚ := ((p : ℚ) ^ 2) / ((p - 1 : Nat) : ℚ)
  have hcoeff_nn : 0 ≤ coeff := by
    dsimp only [coeff]
    exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hev_neg1 : coeff • SZero.line (idxsZero.getD q0 0) = -1 := by
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hpm0 : ((p - 1 : Nat) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p - 1 ≠ 0)
    rw [hq_val, MvPolynomial.smul_eq_C_mul, ← map_mul]
    have hc_eq : coeff * (-((p - 1 : Nat) : ℚ) / (p : ℚ) ^ 2) = -1 := by
      dsimp only [coeff]
      field_simp [hp0, hpm0]
    rw [hc_eq]
    simp
  let eFin := SZero.push (.linComb coeff 0 (idxsZero.getD q0 0) (idxsZero.getD q0 0))
    (by
      simp only [SemiAlgStep.isWellFormed, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      exact ⟨hcoeff_nn, le_refl _, hq_lt, hq_lt⟩)
    (by
      have hev : SemiAlgStep.eval (cnfToSemiAlgAxioms (cspToCNF I))
          (semiAlgLines (cnfToSemiAlgAxioms (cspToCNF I)) SZero.steps)
          (.linComb coeff 0 (idxsZero.getD q0 0) (idxsZero.getD q0 0)) = -1 := by
        dsimp only [SemiAlgStep.eval]
        change coeff • SZero.line (idxsZero.getD q0 0) +
          (0 : ℚ) • SZero.line (idxsZero.getD q0 0) = -1
        rw [zero_smul, add_zero]
        exact hev_neg1
      rw [hev, polyDeg_neg, polyDeg_one]
      exact Nat.zero_le _)
  have hevFin : eFin.line SZero.steps.length = -1 := by
    rw [SemiAlgState.push_line_new]
    dsimp only [SemiAlgStep.eval]
    change coeff • SZero.line (idxsZero.getD q0 0) +
      (0 : ℚ) • SZero.line (idxsZero.getD q0 0) = -1
    rw [zero_smul, add_zero]
    exact hev_neg1
  have hidx_lt : SZero.steps.length < eFin.steps.length := by
    rw [SemiAlgState.push_length]; omega
  have hlast : SZero.steps.length + 1 = eFin.steps.length := by
    rw [SemiAlgState.push_length]
  let π := eFin.toProof hidx_lt hlast hevFin
  have hπ_len : π.length = SZero.steps.length + 1 := by
    dsimp only [π, DynamicSemiAlgProof.length, SemiAlgState.toProof]
    exact SemiAlgState.push_length ..
  have hπ_sz : π.size = SZero.totalSize + 2 := by
    change eFin.totalSize = SZero.totalSize + 2
    rw [SemiAlgState.push_totalSize]
    have hev_sz : polyTermSize (SemiAlgStep.eval (cnfToSemiAlgAxioms (cspToCNF I))
        (semiAlgLines (cnfToSemiAlgAxioms (cspToCNF I)) SZero.steps)
        (.linComb coeff 0 (idxsZero.getD q0 0) (idxsZero.getD q0 0))) = 1 := by
      dsimp only [SemiAlgStep.eval]
      change polyTermSize (coeff • SZero.line (idxsZero.getD q0 0) +
        (0 : ℚ) • SZero.line (idxsZero.getD q0 0)) = 1
      rw [zero_smul, add_zero, hev_neg1, polyTermSize_neg_one]
    rw [hev_sz]
  exact ⟨π,
    hπ_len ▸ fp_final_steps_arith J.length n w p SBase.steps.length SZero.steps.length
      hp2 hJ_len hSBase_st hstZero,
    hπ_sz ▸ fp_final_size_arith J.length n w p SBase.totalSize SZero.totalSize
      hp2 hJ_len hSBase_sz hszZero⟩

/-! ## Section 2: Expander Polynomial Upper Bounds in `LS_{10}` -/

private theorem rowSupport_explicitExpander_le_8 (n : Nat) (i : Fin (2 * n)) :
    (rowSupport (explicitExpanderMat n) i).length ≤ 8 := by
  by_cases hn8 : 8 ≤ n
  · exact explicitExpanderMat_rowWeight_le_8 n hn8 i
  · dsimp only [rowSupport]
    exact le_trans (List.length_filter_le _ _) (by simp; omega)

/-- **Expander `Mod₂` CNF `LS_{10}` Polynomial Upper Bound (`expanderMod2CNF_ls10_poly`):**
Every unsatisfiable `8`-CNF `expanderMod2CNF n` has an explicit dynamic degree-`10` (`LS_{10}`)
refutation of length `≤ 10^11 * (n + 2)^7` and size `≤ 10^22 * (n + 2)^11`. -/
theorem expanderMod2CNF_ls10_poly (n : Nat) :
    ∃ π : DynamicSemiAlgCNFProof 10 (expanderMod2CNF n),
      π.length ≤ 10 ^ 11 * (n + 2) ^ 7 ∧ π.size ≤ 10 ^ 22 * (n + 2) ^ 11 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hdef : expanderMod2CNF 0 = ([[]] : CNF 0) := by simp [expanderMod2CNF]
    rw [hdef]
    let S0 : SemiAlgState (cnfToSemiAlgAxioms ([[]] : CNF 0)) 10 := SemiAlgState.empty _ _
    let e := S0.extClauseAx (by decide) [] (List.mem_singleton.mpr rfl)
    have hval : e.state.line e.idx = -1 := by
      rw [e.line_eq]; simp [clauseToSemiAlgPoly]
    have hlast : e.idx + 1 = e.state.steps.length := by
      have hi := e.idx_lt; have hs := e.steps_le; have h0 : S0.steps.length = 0 := rfl; omega
    let π := e.state.toProof e.idx_lt hlast hval
    have hπ_len : π.length ≤ 1 := by
      dsimp only [π, DynamicSemiAlgProof.length, SemiAlgState.toProof]
      have h0 : S0.steps.length = 0 := rfl; have hs := e.steps_le; omega
    have hπ_sz : π.size ≤ 2 := by
      change e.state.totalSize ≤ 2
      have h0 : S0.totalSize = 0 := rfl; have hs := e.size_le; rw [h0] at hs; simpa using hs
    have h1 : 1 ≤ 10 ^ 11 * (0 + 2) ^ 7 := by norm_num
    have h2 : 2 ≤ 10 ^ 22 * (0 + 2) ^ 11 := by norm_num
    exact ⟨π, le_trans hπ_len h1, le_trans hπ_sz h2⟩
  · have hdef : expanderMod2CNF n = f2LinearSystemCNF (explicitExpanderMat n) (expanderMod2RHS n) := by
      simp [expanderMod2CNF, hn0]
    have huns : (f2LinearSystemCNF (explicitExpanderMat n) (expanderMod2RHS n)).Unsatisfiable := by
      rw [← hdef]; exact expanderMod2CNF_unsat n
    obtain ⟨π, hlen, hsz⟩ := atserias15_theorem_1_f2 (explicitExpanderMat n) (expanderMod2RHS n)
      (rowSupport_explicitExpander_le_8 n) huns
    have hwrap : ∀ {c₁ c₂ : CNF n}, c₁ = c₂ →
        ∀ π0 : DynamicSemiAlgCNFProof 10 c₂,
          ∃ π1 : DynamicSemiAlgCNFProof 10 c₁, π1.length = π0.length ∧ π1.size = π0.size := by
      intro c₁ c₂ hc π0; subst hc; exact ⟨π0, rfl, rfl⟩
    obtain ⟨π', hπ'_len, hπ'_sz⟩ := hwrap hdef π
    have hlen' : π'.length ≤ 10 ^ 11 * (n + 2) ^ 7 := by
      have h1 : 10 ^ 3 * (n + 2) ^ 7 * (2 ^ 8) ^ 3 ≤ 10 ^ 11 * (n + 2) ^ 7 := by
        rw [show 10 ^ 3 * (n + 2) ^ 7 * (2 ^ 8) ^ 3 =
            (10 ^ 3 * (2 ^ 8) ^ 3) * (n + 2) ^ 7 by ring]
        exact Nat.mul_le_mul_right ((n + 2) ^ 7) (by norm_num)
      exact hπ'_len ▸ le_trans hlen h1
    have hsz' : π'.size ≤ 10 ^ 22 * (n + 2) ^ 11 := by
      have h1 : 10 ^ 5 * (n + 2) ^ 11 * (2 ^ 8) ^ 7 ≤ 10 ^ 22 * (n + 2) ^ 11 := by
        rw [show 10 ^ 5 * (n + 2) ^ 11 * (2 ^ 8) ^ 7 =
            (10 ^ 5 * (2 ^ 8) ^ 7) * (n + 2) ^ 11 by ring]
        exact Nat.mul_le_mul_right ((n + 2) ^ 11) (by norm_num)
      exact hπ'_sz ▸ le_trans hsz h1
    exact ⟨π', hlen', hsz'⟩

/-- **Expander `Mod₂` CSP `LS_{10}` Polynomial Upper Bound (`expanderMod2CSP_ls10_poly`):**
`cspToCNF (expanderMod2CSP n)` has an explicit `LS_{10}` refutation of length `≤ 10 ^ 15 * (n + 2) ^ 5`
and size `≤ 10 ^ 26 * (n + 2) ^ 8`. -/
theorem expanderMod2CSP_ls10_poly (n : Nat) :
    ∃ π : DynamicSemiAlgCNFProof 10 (cspToCNF (expanderMod2CSP n)),
      π.length ≤ 10 ^ 15 * (n + 2) ^ 5 ∧ π.size ≤ 10 ^ 26 * (n + 2) ^ 8 := by
  obtain ⟨π, hlen, hsz⟩ := atserias15_theorem_2_fp_csp Nat.prime_two
    (expanderMod2CSP n) (expanderMod2CSP_unsat n)
  refine ⟨π, le_trans hlen ?_, le_trans hsz ?_⟩
  · rw [show 10 ^ 5 * (n + 2) ^ 5 * (8 + 2) ^ 4 * 2 ^ (8 + 5) =
        (10 ^ 5 * (8 + 2) ^ 4 * 2 ^ (8 + 5)) * (n + 2) ^ 5 by ring]
    exact Nat.mul_le_mul_right ((n + 2) ^ 5) (by norm_num)
  · rw [show 10 ^ 8 * (n + 2) ^ 8 * (8 + 2) ^ 5 * 2 ^ (4 * 8 + 8) =
        (10 ^ 8 * (8 + 2) ^ 5 * 2 ^ (4 * 8 + 8)) * (n + 2) ^ 8 by ring]
    exact Nat.mul_le_mul_right ((n + 2) ^ 8) (by norm_num)

/-- **Expander `Mod₃` CSP `LS_{10}` Polynomial Upper Bound (`expanderMod3CSP_ls10_poly`):**
`cspToCNF (expanderMod3CSP n)` has an explicit `LS_{10}` refutation of length `≤ 10 ^ 16 * (n + 2) ^ 5`
and size `≤ 10 ^ 33 * (n + 2) ^ 8`. -/
theorem expanderMod3CSP_ls10_poly (n : Nat) :
    ∃ π : DynamicSemiAlgCNFProof 10 (cspToCNF (expanderMod3CSP n)),
      π.length ≤ 10 ^ 16 * (n + 2) ^ 5 ∧ π.size ≤ 10 ^ 33 * (n + 2) ^ 8 := by
  obtain ⟨π, hlen, hsz⟩ := atserias15_theorem_2_fp_csp Nat.prime_three
    (expanderMod3CSP n) (expanderMod3CSP_unsat n)
  refine ⟨π, le_trans hlen ?_, le_trans hsz ?_⟩
  · rw [show 10 ^ 5 * (n + 2) ^ 5 * (8 + 2) ^ 4 * 3 ^ (8 + 5) =
        (10 ^ 5 * (8 + 2) ^ 4 * 3 ^ (8 + 5)) * (n + 2) ^ 5 by ring]
    exact Nat.mul_le_mul_right ((n + 2) ^ 5) (by norm_num)
  · rw [show 10 ^ 8 * (n + 2) ^ 8 * (8 + 2) ^ 5 * 3 ^ (4 * 8 + 8) =
        (10 ^ 8 * (8 + 2) ^ 5 * 3 ^ (4 * 8 + 8)) * (n + 2) ^ 8 by ring]
    exact Nat.mul_le_mul_right ((n + 2) ^ 8) (by norm_num)

end PNP.AtseriasPrimeFieldGaussianTheorem


