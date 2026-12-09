/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ResPCExtensionSimulation
import PNP.BSWWidthSizeAndExpanderRes
import PNP.AlekhnovichRazborovExpanderPC
import PNP.BGIPDistinctPrimesLinearGapAndSizeLB

/-!
# `Res_R(PC_d)` Size–Width Tradeoffs, `[Field F]` `Lemma 4.1`, and `ZMod 6` Falsification

This module completes Section 3 (`Theorem 3.5`) and Section 4 (`Lemma 4.1` and its composite-ring
repair `[KHANIKI22-E6]` + `[P2-KHANIKI22-CATCH-1]`) of Khaniki (*On Proof Complexity of
Resolution over Polynomial Calculus*, *ACM TOCL* 2022, `doi:10.1145/3506702`, *ECCC TR20-034*):

1. **Size–Width Tradeoffs for `Res_R(PC_d)` and `Res*_R(PC_d)` (`Theorem 3.5`, `Section 1`):**
   - Wires `simResPC_tree_to_treeRes`, `simResPC_dag_to_dagRes`, `lemma3_3_tree_pullback`, and
     `lemma3_3_dag_pullback` from `PNP.ResPCExtensionSimulation` directly into
     `PNP.BSWWidthSizeAndExpanderRes.bsw_general_width_size_tradeoff` (`0` duplicated BSW code).
   - Establishes both duplicate-free (`Nodup`) and unrestricted (`cnfMaxLen`) exponential
     size–width lower bounds in terms of `w / Nat.card R - max (cnfWidth cnf) 3 - 1` for both
     tree-like `TreeResPCProof` and DAG-like `DAGResPCProof` whenever `1 ≤ d` and `R` is a finite
     nontrivial commutative ring.

2. **Repaired `[Field F]` `Lemma 4.1` (`Section 2`):**
   - Formalizes `resPC_dag_to_pcr_field` and `resPC_tree_to_pcr_field`: over **any field `F`**
     and `1 ≤ d`, every `DAGResPCProof F d (cnfToResPC F cnf)` (and `TreeResPCProof`) of width `w`
     compiles constructively into a `PCRProof F cnf` of total variable degree at most `w * d`.

3. **Explicit Composite-Ring Falsification of Unguarded `Lemma 4.1` (`[KHANIKI22-E6]`, `Section 3`):**
   - Constructs `expanderMod2CNF_zmod6_resPC_width_le_8`: over `R = ZMod 6` (`3 * 2 = 0`), every
     `n ≥ 120800` admits a valid `DAGResPCProof (ZMod 6) 8 (cnfToResPC (ZMod 6) (expanderMod2CNF n))`
     of **`width ≤ 8`** and degree `8` (`w * d ≤ 64`).
   - Pulls back any `PCRProof (ZMod 6) (expanderMod2CNF n)` along `ZMod 6 →+* ZMod 3` to
     `AlekhnovichRazborovExpanderPC.expanderMod2CNF_pcr_lower_bound`, proving
     `65 ≤ (n / 604) / 3 - 1 ≤ π.deg` for all `n ≥ 120800` (`[P2-KHANIKI22-CATCH-1]`).
   - Refutes unguarded `Lemma 4.1` over `ZMod 6` both asymptotically (`n ≥ 120800`) and concretely
     at `n = 120800` (`64 < 65`), and pairs this with `ZMod 6` zero-divisor witnesses and
     `isBoolOrConstLit` idempotence failure witnesses for `X 0 + X 1` over `ℚ`.
-/

set_option autoImplicit false

namespace PNP.ResPCSizeWidthTradeoff

open Classical in
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open PNP.PigeonholeTreeResolution (Lit Clause CNF TreeResTree TreeResProof)
open PNP.DAGResolutionWidthSize (DAGResProof treeResWidth cnfWidth parityClausesAux)
open PNP.BSWWidthSizeAndExpanderRes (bsw_general_width_size_tradeoff)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot)
open PNP.AC02FregeWRPBarrier (rowSupport f2LinearSystemCNF)
open PNP.ABSRWGenerator (rowSupport_nodup explicitExpanderMat explicitExpanderMat_rowWeight_le_8)
open PNP.BoundaryExpanderKCNFCore (parityClausesAux_nodup expanderMod2RHS
  expanderMod2Dual expanderMod2Dual_spec expanderMod2CNF expanderMod2CNF_props)
open PNP.AlgebraicProofCore (polyDeg polySize polyDeg_neg polyDeg_X_le polyDeg_sum_le
  litPoly clausePoly polyDeg_clausePoly_le PCStep pcEvalStep pcLinesAux pcLines PCProof
  pcrClausePoly twinBoolAx pcrAxioms PCRProof pcrVar algCore_monoVars algCore_mono_eq_vars_prod
  algCore_monoVars_length algCore_pcEmitMulVars algCore_pcEmitMulVars_spec
  algCore_pcEmitScaledMul algCore_pcEmitScaledMul_spec algCore_pcEmitTermList
  algCore_pcEmitTermList_spec pcLinesAux_append pcLinesAux_getD_lt pcLinesAux_length_eq
  boolAssign)
open PNP.AlgebraicProofSimulations (pcToPcrHom)
open PNP.AlekhnovichRazborovExpanderPC (expanderMod2CNF_pcr_lower_bound)
open PNP.BGIPDistinctPrimesLinearGapAndSizeLB (mapPCR_cnf)
open PNP.ResPCRingSystemCore
open PNP.ResPCExtensionSimulation

/-! ## Section 1: Size–Width Tradeoffs for `Res_R(PC_d)` and `Res*_R(PC_d)` (`Theorem 3.5`) -/

section Theorem35SizeWidthTradeoff

-- Elementary division inequality used in both Nodup and general width pullbacks.
private theorem width_div_card_sub_one_le (w k m : Nat) (_hk : 0 < k) (hw : w ≤ k * (m + 1)) :
    w / k - 1 ≤ m := by
  have hdiv : w / k ≤ m + 1 := Nat.div_le_of_le_mul hw
  omega

-- General non-Nodup division inequality collapsing cleanly when `w ≤ cnfMaxLen cnf`.
private theorem width_sub_maxLen_div_le (w L k m : Nat) (hk : 0 < k)
    (hw : w ≤ max (k * (m + 1)) L) :
    (w - L) / k - 1 ≤ m := by
  by_cases hwL : w ≤ L
  · have hsub : w - L = 0 := Nat.sub_eq_zero_of_le hwL
    rw [hsub, Nat.zero_div]
    exact Nat.zero_le m
  · have hwk : w ≤ k * (m + 1) := by omega
    exact le_trans (Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.sub_le w L)) 1)
      (width_div_card_sub_one_le w k m hk hwk)

-- Unconditional positivity of `extVarCount n extPolys`.
private theorem extVarCount_pos {R : Type} [CommRing R] (n : Nat)
    (extPolys : List (MvPolynomial (Fin n) R)) : 0 < extVarCount n extPolys := by
  dsimp only [extVarCount]
  omega

/-- **Khaniki `Theorem 3.5(1)` (`TreeResPCProof`, `Nodup`):**
over any finite nontrivial commutative ring `R` with `1 ≤ d` and duplicate-free CNF `cnf`,
if every `TreeResPCProof R d (cnfToResPC R cnf)` requires width `≥ w`, then every
`t : TreeResPCProof R d (cnfToResPC R cnf)` has size
`3 * t.size ≥ 2 ^ (w / Nat.card R - max (cnfWidth cnf) 3 - 1)` (`[KHANIKI22-E3,E4,E5]`). -/
theorem resPC_tree_bsw_tradeoff {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {n d : Nat} (hd : 1 ≤ d) {cnf : CNF n} (hc_nd : ∀ c ∈ cnf, c.Nodup) (w : Nat)
    (hw : ∀ t' : TreeResPCProof R d (cnfToResPC R cnf), w ≤ t'.width)
    (t : TreeResPCProof R d (cnfToResPC R cnf)) :
    2 ^ (w / Nat.card R - max (cnfWidth cnf) 3 - 1) ≤ 3 * t.size := by
  have hk_pos : 0 < Nat.card R := lt_of_lt_of_le (by decide : 0 < 2) (two_le_nat_card R)
  obtain ⟨_, hcw_bd, t', ht'_sz⟩ := simResPC_tree_to_treeRes t
  let extPolys := treeExtPolys t.tree
  let extCNF := extCNF_tree R extPolys t.tree ++ liftOrigCNF extPolys cnf
  have hwidth_ext : ∀ t0 : TreeResProof extCNF, w / Nat.card R - 1 ≤ treeResWidth t0.tree := by
    intro t0
    obtain ⟨tPC, htPC⟩ := lemma3_3_tree_pullback hd hc_nd t t0
    exact width_div_card_sub_one_le w (Nat.card R) (treeResWidth t0.tree) hk_pos
      (le_trans (hw tPC) htPC)
  have hbsw := (bsw_general_width_size_tradeoff extCNF).2.2.1 (w / Nat.card R - 1) hwidth_ext t'
  have hexp : w / Nat.card R - max (cnfWidth cnf) 3 - 1 ≤ w / Nat.card R - 1 - cnfWidth extCNF := by
    have hcw' : cnfWidth extCNF ≤ max (cnfWidth cnf) 3 := hcw_bd
    omega
  exact le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp) (le_trans hbsw ht'_sz)

/-- **Khaniki `Theorem 3.5(1)` (`TreeResPCProof`, general):**
extension to arbitrary CNFs via `cnfMaxLen cnf`, proving
`2 ^ ((w - cnfMaxLen cnf) / Nat.card R - max (cnfWidth cnf) 3 - 1) ≤ 3 * t.size`. -/
theorem resPC_tree_bsw_tradeoff_general {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {n d : Nat} (hd : 1 ≤ d) {cnf : CNF n} (w : Nat)
    (hw : ∀ t' : TreeResPCProof R d (cnfToResPC R cnf), w ≤ t'.width)
    (t : TreeResPCProof R d (cnfToResPC R cnf)) :
    2 ^ ((w - cnfMaxLen cnf) / Nat.card R - max (cnfWidth cnf) 3 - 1) ≤ 3 * t.size := by
  have hk_pos : 0 < Nat.card R := lt_of_lt_of_le (by decide : 0 < 2) (two_le_nat_card R)
  obtain ⟨_, hcw_bd, t', ht'_sz⟩ := simResPC_tree_to_treeRes t
  let extPolys := treeExtPolys t.tree
  let extCNF := extCNF_tree R extPolys t.tree ++ liftOrigCNF extPolys cnf
  have hwidth_ext : ∀ t0 : TreeResProof extCNF,
      (w - cnfMaxLen cnf) / Nat.card R - 1 ≤ treeResWidth t0.tree := by
    intro t0
    obtain ⟨tPC, htPC⟩ := lemma3_3_tree_pullback_general hd t t0
    exact width_sub_maxLen_div_le w (cnfMaxLen cnf) (Nat.card R) (treeResWidth t0.tree) hk_pos
      (le_trans (hw tPC) htPC)
  have hbsw :=
    (bsw_general_width_size_tradeoff extCNF).2.2.1 ((w - cnfMaxLen cnf) / Nat.card R - 1) hwidth_ext t'
  have hexp : (w - cnfMaxLen cnf) / Nat.card R - max (cnfWidth cnf) 3 - 1 ≤
      (w - cnfMaxLen cnf) / Nat.card R - 1 - cnfWidth extCNF := by
    have hcw' : cnfWidth extCNF ≤ max (cnfWidth cnf) 3 := hcw_bd
    omega
  exact le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp) (le_trans hbsw ht'_sz)

/-- **Khaniki `Theorem 3.5(2)` (`DAGResPCProof`, `Nodup`):**
over any finite nontrivial commutative ring `R` with `1 ≤ d` and duplicate-free CNF `cnf`,
if every `DAGResPCProof R d (cnfToResPC R cnf)` requires width `≥ w`, then every
`π : DAGResPCProof R d (cnfToResPC R cnf)` has size
`3 * π.size ≥ 2 ^ ((w / Nat.card R - max (cnfWidth cnf) 3 - 1) ^ 2 / (8 * (n + 3 * π.size + 1)))`
(`[KHANIKI22-E3,E4,E5]` + `[P2-KHANIKI22-CATCH-2]`). -/
theorem resPC_dag_bsw_tradeoff {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {n d : Nat} (hd : 1 ≤ d) {cnf : CNF n} (hc_nd : ∀ c ∈ cnf, c.Nodup) (w : Nat)
    (hw : ∀ π' : DAGResPCProof R d (cnfToResPC R cnf), w ≤ π'.width)
    (π : DAGResPCProof R d (cnfToResPC R cnf)) :
    2 ^ ((w / Nat.card R - max (cnfWidth cnf) 3 - 1) ^ 2 / (8 * (n + 3 * π.size + 1))) ≤
      3 * π.size := by
  have hk_pos : 0 < Nat.card R := lt_of_lt_of_le (by decide : 0 < 2) (two_le_nat_card R)
  obtain ⟨hn_bd, hcw_bd, π', hπ'_sz⟩ := simResPC_dag_to_dagRes π
  let extPolys := dagExtPolys π.steps
  let extCNF := extCNF_dag R extPolys π.steps ++ liftOrigCNF extPolys cnf
  have hwidth_ext : ∀ π0 : DAGResProof extCNF, w / Nat.card R - 1 ≤ π0.width := by
    intro π0
    obtain ⟨πPC, hπPC⟩ := lemma3_3_dag_pullback hd hc_nd π π0
    exact width_div_card_sub_one_le w (Nat.card R) π0.width hk_pos (le_trans (hw πPC) hπPC)
  have hbsw := (bsw_general_width_size_tradeoff extCNF).2.2.2 (w / Nat.card R - 1) hwidth_ext π'
  have hnum : (w / Nat.card R - max (cnfWidth cnf) 3 - 1) ^ 2 ≤
      (w / Nat.card R - 1 - cnfWidth extCNF) ^ 2 := by
    have hcw' : cnfWidth extCNF ≤ max (cnfWidth cnf) 3 := hcw_bd
    exact Nat.pow_le_pow_left (by omega) 2
  have hden_pos : 0 < 8 * extVarCount n extPolys :=
    Nat.mul_pos (by decide) (extVarCount_pos n extPolys)
  have hden_le : 8 * extVarCount n extPolys ≤ 8 * (n + 3 * π.size + 1) :=
    Nat.mul_le_mul_left 8 hn_bd
  have hexp :
      (w / Nat.card R - max (cnfWidth cnf) 3 - 1) ^ 2 / (8 * (n + 3 * π.size + 1)) ≤
      (w / Nat.card R - 1 - cnfWidth extCNF) ^ 2 / (8 * extVarCount n extPolys) :=
    le_trans (Nat.div_le_div_left hden_le hden_pos) (Nat.div_le_div_right hnum)
  exact le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp) (le_trans hbsw hπ'_sz)

/-- **Khaniki `Theorem 3.5(2)` (`DAGResPCProof`, general):**
unrestricted `cnfMaxLen cnf` variant of `resPC_dag_bsw_tradeoff`. -/
theorem resPC_dag_bsw_tradeoff_general {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {n d : Nat} (hd : 1 ≤ d) {cnf : CNF n} (w : Nat)
    (hw : ∀ π' : DAGResPCProof R d (cnfToResPC R cnf), w ≤ π'.width)
    (π : DAGResPCProof R d (cnfToResPC R cnf)) :
    2 ^ (((w - cnfMaxLen cnf) / Nat.card R - max (cnfWidth cnf) 3 - 1) ^ 2 /
        (8 * (n + 3 * π.size + 1))) ≤ 3 * π.size := by
  have hk_pos : 0 < Nat.card R := lt_of_lt_of_le (by decide : 0 < 2) (two_le_nat_card R)
  obtain ⟨hn_bd, hcw_bd, π', hπ'_sz⟩ := simResPC_dag_to_dagRes π
  let extPolys := dagExtPolys π.steps
  let extCNF := extCNF_dag R extPolys π.steps ++ liftOrigCNF extPolys cnf
  have hwidth_ext : ∀ π0 : DAGResProof extCNF,
      (w - cnfMaxLen cnf) / Nat.card R - 1 ≤ π0.width := by
    intro π0
    obtain ⟨πPC, hπPC⟩ := lemma3_3_dag_pullback_general hd π π0
    exact width_sub_maxLen_div_le w (cnfMaxLen cnf) (Nat.card R) π0.width hk_pos
      (le_trans (hw πPC) hπPC)
  have hbsw :=
    (bsw_general_width_size_tradeoff extCNF).2.2.2 ((w - cnfMaxLen cnf) / Nat.card R - 1)
      hwidth_ext π'
  have hnum : ((w - cnfMaxLen cnf) / Nat.card R - max (cnfWidth cnf) 3 - 1) ^ 2 ≤
      ((w - cnfMaxLen cnf) / Nat.card R - 1 - cnfWidth extCNF) ^ 2 := by
    have hcw' : cnfWidth extCNF ≤ max (cnfWidth cnf) 3 := hcw_bd
    exact Nat.pow_le_pow_left (by omega) 2
  have hden_pos : 0 < 8 * extVarCount n extPolys :=
    Nat.mul_pos (by decide) (extVarCount_pos n extPolys)
  have hden_le : 8 * extVarCount n extPolys ≤ 8 * (n + 3 * π.size + 1) :=
    Nat.mul_le_mul_left 8 hn_bd
  have hexp :
      ((w - cnfMaxLen cnf) / Nat.card R - max (cnfWidth cnf) 3 - 1) ^ 2 /
        (8 * (n + 3 * π.size + 1)) ≤
      ((w - cnfMaxLen cnf) / Nat.card R - 1 - cnfWidth extCNF) ^ 2 / (8 * extVarCount n extPolys) :=
    le_trans (Nat.div_le_div_left hden_le hden_pos) (Nat.div_le_div_right hnum)
  exact le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp) (le_trans hbsw hπ'_sz)

end Theorem35SizeWidthTradeoff

/-! ## Section 2: Repaired `[Field F]` `Lemma 4.1` (`Res_F(PC_d)` → `PCR_F` at Degree `≤ w * d`) -/

section RepairedFieldLemma41

-- Basic degree lemmas for `MvPolynomial (Fin m) R`.
private theorem polyDeg_C_eq_zero {R : Type} [CommRing R] {m : Nat} (c : R) :
    polyDeg (MvPolynomial.C c : MvPolynomial (Fin m) R) = 0 := by
  simp [polyDeg]

private theorem polyDeg_add_le {R : Type} [CommRing R] {m : Nat}
    (p q : MvPolynomial (Fin m) R) : polyDeg (p + q) ≤ max (polyDeg p) (polyDeg q) := by
  dsimp only [polyDeg]
  exact MvPolynomial.totalDegree_add p q

private theorem polyDeg_sub_le {R : Type} [CommRing R] {m : Nat}
    (p q : MvPolynomial (Fin m) R) : polyDeg (p - q) ≤ max (polyDeg p) (polyDeg q) := by
  rw [sub_eq_add_neg]
  exact le_trans (polyDeg_add_le p (-q)) (by rw [polyDeg_neg])

private theorem polyDeg_mul_le {R : Type} [CommRing R] {m : Nat}
    (p q : MvPolynomial (Fin m) R) : polyDeg (p * q) ≤ polyDeg p + polyDeg q := by
  dsimp only [polyDeg]
  exact MvPolynomial.totalDegree_mul p q

private theorem polyDeg_smul_le {R : Type} [CommRing R] {m : Nat}
    (a : R) (p : MvPolynomial (Fin m) R) : polyDeg (a • p) ≤ polyDeg p := by
  rw [MvPolynomial.smul_eq_C_mul]
  refine le_trans (polyDeg_mul_le _ _) ?_
  rw [polyDeg_C_eq_zero, Nat.zero_add]

private theorem polyDeg_monomial_le {R : Type} [CommRing R] {m : Nat}
    (μ : Fin m →₀ Nat) (c : R) :
    polyDeg (MvPolynomial.monomial μ c) ≤ μ.sum fun _ k => k := by
  dsimp only [polyDeg, MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro ν hν
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]

private theorem polyDeg_prod_le {R : Type} [CommRing R] {m : Nat}
    (ps : List (MvPolynomial (Fin m) R)) :
    polyDeg ps.prod ≤ (ps.map polyDeg).sum := by
  induction ps with
  | nil => simp [polyDeg]
  | cons p ps ih =>
      rw [List.prod_cons, List.map_cons, List.sum_cons]
      exact le_trans (polyDeg_mul_le p ps.prod) (Nat.add_le_add_left ih _)

private theorem polyDeg_pcToPcrHom_le {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : polyDeg (pcToPcrHom R n p) ≤ polyDeg p := by
  have hsum : pcToPcrHom R n p =
      ∑ μ ∈ p.support, pcToPcrHom R n (MvPolynomial.monomial μ (p.coeff μ)) := by
    conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  rw [hsum]
  refine le_trans (polyDeg_sum_le _ _) (Finset.sup_le fun μ hμ => ?_)
  dsimp only [pcToPcrHom]
  rw [MvPolynomial.rename_monomial]
  refine le_trans (polyDeg_monomial_le _ _) ?_
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Finset.le_sup (f := fun ν : Fin n →₀ Nat => ν.sum fun _ k => k) hμ

private theorem polyDeg_twinBoolAx_le {R : Type} [CommRing R] {n : Nat} (v : Fin n) :
    polyDeg (twinBoolAx R v) ≤ 1 := by
  dsimp only [twinBoolAx]
  refine le_trans (polyDeg_sub_le _ 1) (max_le ?_ (by simp [polyDeg]))
  exact le_trans (polyDeg_add_le _ _) (max_le (polyDeg_X_le _) (polyDeg_X_le _))

private theorem foldl_max_all_le_local (xs : List Nat) {M a : Nat} (ha : a ≤ M)
    (h : ∀ x ∈ xs, x ≤ M) : xs.foldl max a ≤ M := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
      exact ih (max_le ha (h x List.mem_cons_self)) (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem list_finset_toList_sum_mul {α R : Type} [CommRing R]
    (s : Finset α) (g : α → R) (f : R) :
    (s.toList.map fun a => g a * f).sum = (∑ a ∈ s, g a) * f := by
  dsimp only [Finset.toList]
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
  change (∑ a ∈ s, g a * f) = (∑ a ∈ s, g a) * f
  rw [Finset.sum_mul]

private theorem perm_snoc_cons {α : Type} : ∀ (xs : List α) (x : α),
    List.Perm (xs ++ [x]) (x :: xs)
  | [], _ => List.Perm.refl _
  | a :: xs, x => (List.Perm.cons a (perm_snoc_cons xs x)).trans (List.Perm.swap x a xs)

private theorem listDiff_nil_right {α : Type} [DecidableEq α] : ∀ xs : List α, listDiff xs [] = []
  | [] => rfl
  | x :: xs => by simpa [listDiff] using listDiff_nil_right xs

private theorem dedupMerge_nil_right {α : Type} [DecidableEq α] (xs : List α) :
    dedupMerge xs [] = xs := by
  simp [dedupMerge, listDiff_nil_right]

private theorem mem_dagResPCLinesAux_acc_local {R : Type} [CommRing R] {n : Nat} :
    ∀ (ss : List (DAGResPCStep R n)) (acc : List (ResPCClause R n)) (C : ResPCClause R n),
      C ∈ acc → C ∈ dagResPCLinesAux acc ss
  | [], _, _, h => h
  | _ :: ss, _acc, C, h =>
      mem_dagResPCLinesAux_acc_local ss _ C (List.mem_append_left _ h)

private theorem dagResPCStepsValid_two {R : Type} [CommRing R] {n : Nat}
    (axioms : List (ResPCClause R n)) (d : Nat) (acc : List (ResPCClause R n))
    (s₁ s₂ : DAGResPCStep R n)
    (h₁ : s₁.isValid axioms d acc = true)
    (h₂ : s₂.isValid axioms d (acc ++ [dagResPCStepClause acc s₁]) = true) :
    dagResPCStepsValid axioms d acc [s₁, s₂] = true := by
  simp [dagResPCStepsValid, h₁, h₂]

private theorem dagResPCStepsValid_three {R : Type} [CommRing R] {n : Nat}
    (axioms : List (ResPCClause R n)) (d : Nat) (acc : List (ResPCClause R n))
    (s₁ s₂ s₃ : DAGResPCStep R n)
    (h₁ : s₁.isValid axioms d acc = true)
    (h₂ : s₂.isValid axioms d (acc ++ [dagResPCStepClause acc s₁]) = true)
    (h₃ : s₃.isValid axioms d
      ((acc ++ [dagResPCStepClause acc s₁]) ++
        [dagResPCStepClause (acc ++ [dagResPCStepClause acc s₁]) s₂]) = true) :
    dagResPCStepsValid axioms d acc [s₁, s₂, s₃] = true := by
  dsimp only [dagResPCStepsValid, dagResPCLinesAux]
  rw [h₁, Bool.true_and, h₂, Bool.true_and, h₃]
  rfl

private theorem getD_append_left_lt {α : Type} (xs ys : List α) {k : Nat} (hk : k < xs.length)
    (d : α) : (xs ++ ys).getD k d = xs.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]

private theorem getD_append_self {α : Type} (xs : List α) (x d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

-- List permutation / submultiset helpers for `lincomb` & `contractBool`.
private theorem prod_map_perm_eq {α β : Type} [CommMonoid β] (f : α → β)
    {xs ys : List α} (hp : List.Perm xs ys) : (xs.map f).prod = (ys.map f).prod :=
  (hp.map f).prod_eq

private theorem perm_dedupMerge_of_perm {α : Type} [DecidableEq α] {A B L : List α}
    (hA : List.Perm A L) (hB : List.Perm B L) : List.Perm (dedupMerge A B) L := by
  rw [List.perm_iff_count]
  intro x
  rw [count_dedupMerge, hA.count_eq, hB.count_eq, max_self]

private theorem submultiset_diff_of_count_le {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), (∀ a, xs.count a ≤ ys.count a) →
      ∃ rem : List α, List.Perm ys (xs ++ rem) ∧ (∀ z ∈ rem, z ∈ ys) ∧
        xs.length + rem.length = ys.length
  | [], ys, _ => ⟨ys, List.Perm.refl _, fun _ h => h, Nat.zero_add _⟩
  | x :: xs, ys, hcnt => by
      have hx_mem : x ∈ ys := by
        rw [← List.count_pos_iff]
        have hx := hcnt x
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hx
        omega
      have hp_y : List.Perm ys (x :: ys.erase x) := List.perm_cons_erase hx_mem
      obtain ⟨rem, hp_rec, hsub_rec, hlen_rec⟩ :=
        submultiset_diff_of_count_le xs (ys.erase x) fun a => by
          have ha := hcnt a
          rw [List.count_erase]
          by_cases hax : a = x
          · subst hax
            simp only [beq_self_eq_true, ↓reduceIte]
            simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at ha
            omega
          · have hne : (x == a) = false := beq_false_of_ne (Ne.symm hax)
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            simp only [List.count_cons, hne, Bool.false_eq_true, ↓reduceIte] at ha
            omega
      refine ⟨rem, hp_y.trans (List.Perm.cons x hp_rec), fun z hz => List.mem_of_mem_erase (hsub_rec z hz), ?_⟩
      have hlen_e : (ys.erase x).length + 1 = ys.length := by
        rw [List.length_erase_of_mem hx_mem]
        have := List.length_pos_of_mem hx_mem
        omega
      rw [List.length_cons, ← hlen_e, ← hlen_rec]
      omega

private theorem extract_pair_of_two_le_count {α : Type} [DecidableEq α]
    (C : List α) (l : α) (hcnt : 2 ≤ C.count l) :
    let rest := (C.erase l).erase l
    List.Perm C (l :: l :: rest) ∧ List.Perm (C.erase l) (l :: rest) ∧
      rest.length + 2 = C.length ∧ ∀ p ∈ rest, p ∈ C := by
  intro rest
  have hl1 : l ∈ C := List.count_pos_iff.mp (by omega)
  have hp1 : List.Perm C (l :: C.erase l) := List.perm_cons_erase hl1
  have hl2 : l ∈ C.erase l := by
    rw [← List.count_pos_iff, List.count_erase, beq_self_eq_true]
    simp only [↓reduceIte]
    omega
  have hp2 : List.Perm (C.erase l) (l :: rest) := List.perm_cons_erase hl2
  refine ⟨hp1.trans (List.Perm.cons l hp2), hp2, ?_, fun p hp =>
    List.mem_of_mem_erase (List.mem_of_mem_erase hp)⟩
  have h1 : (C.erase l).length + 1 = C.length := by
    rw [List.length_erase_of_mem hl1]; have := List.length_pos_of_mem hl1; omega
  have h2 : rest.length + 1 = (C.erase l).length := by
    dsimp only [rest]
    rw [List.length_erase_of_mem hl2]; have := List.length_pos_of_mem hl2; omega
  omega

-- Degree tracking lemmas for `algCore_pcEmitMulVars`, `algCore_pcEmitScaledMul`, `algCore_pcEmitTermList`.
private theorem algCore_pcEmitMulVars_deg_le {R : Type} [CommRing R] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) R)) :
    ∀ (vs : List (Fin m)) (acc : List (MvPolynomial (Fin m) R)) (idx : Nat),
      idx < acc.length →
      ∀ q ∈ pcLinesAux axioms acc (algCore_pcEmitMulVars idx acc.length vs),
        q ∈ acc ∨ polyDeg q ≤ polyDeg (acc.getD idx 0) + vs.length
  | [], _, _, _, q, hq => Or.inl hq
  | v :: vs, acc, idx, _, q, hq => by
      let p1 := MvPolynomial.X v * acc.getD idx 0
      let acc' := acc ++ [p1]
      have hp1_deg : polyDeg p1 ≤ polyDeg (acc.getD idx 0) + 1 := by
        dsimp only [p1]
        have hX := polyDeg_X_le (R := R) v
        have hm := polyDeg_mul_le (MvPolynomial.X v) (acc.getD idx 0)
        omega
      have hacc'_len : acc'.length = acc.length + 1 := by simp [acc']
      have hget' : acc'.getD acc.length 0 = p1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
      dsimp only [algCore_pcEmitMulVars, pcLinesAux, pcEvalStep] at hq
      have hrec := algCore_pcEmitMulVars_deg_le axioms vs acc' acc.length (by simp [acc']) q
        (by simpa only [acc', p1, hacc'_len] using hq)
      rcases hrec with hq' | hq_deg
      · rcases List.mem_append.mp hq' with h0 | h1
        · exact Or.inl h0
        · rw [List.mem_singleton.mp h1, List.length_cons]
          exact Or.inr (le_trans hp1_deg (by omega))
      · rw [hget'] at hq_deg
        rw [List.length_cons]
        exact Or.inr (by omega)

private theorem algCore_pcEmitScaledMul_deg_le {R : Type} [CommRing R] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) R)) (acc : List (MvPolynomial (Fin m) R))
    (c : R) (baseIdx : Nat) (vs : List (Fin m)) :
    ∀ q ∈ pcLinesAux axioms acc (algCore_pcEmitScaledMul c baseIdx acc.length vs),
      q ∈ acc ∨ polyDeg q ≤ polyDeg (acc.getD baseIdx 0) + vs.length := by
  intro q hq
  let p0 := c • acc.getD baseIdx 0
  let acc1 := acc ++ [p0]
  have hp0_deg : polyDeg p0 ≤ polyDeg (acc.getD baseIdx 0) := polyDeg_smul_le c _
  have hget1 : acc1.getD acc.length 0 = p0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  dsimp only [algCore_pcEmitScaledMul, pcLinesAux, pcEvalStep] at hq
  have h0_eq : c • acc.getD baseIdx 0 + (0 : R) • acc.getD 0 0 = p0 := by simp [p0]
  rw [h0_eq] at hq
  have hmul := algCore_pcEmitMulVars_deg_le axioms vs acc1 acc.length (by simp [acc1]) q
    (by simpa only [acc1, List.length_append, List.length_singleton] using hq)
  rcases hmul with hq1 | hq_deg
  · rcases List.mem_append.mp hq1 with h0 | h1
    · exact Or.inl h0
    · rw [List.mem_singleton.mp h1]
      exact Or.inr (le_trans hp0_deg (Nat.le_add_right _ _))
  · rw [hget1] at hq_deg
    exact Or.inr (by omega)

private theorem algCore_pcEmitTermList_deg_le {R : Type} [CommRing R] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) R)) (p f : MvPolynomial (Fin m) R) (axIdx D : Nat)
    (hp_deg : polyDeg p ≤ D) :
    ∀ (μs : List (Fin m →₀ Nat)), (∀ μ ∈ μs, μ ∈ p.support) →
      ∀ (acc : List (MvPolynomial (Fin m) R)) (sumIdx : Nat) (baseSum : MvPolynomial (Fin m) R),
        axIdx < acc.length → sumIdx < acc.length →
        acc.getD axIdx 0 = f → acc.getD sumIdx 0 = baseSum →
        polyDeg baseSum ≤ polyDeg f + D →
        ∀ q ∈ pcLinesAux axioms acc (algCore_pcEmitTermList p axIdx μs sumIdx acc.length).1,
          q ∈ acc ∨ polyDeg q ≤ polyDeg f + D
  | [], _, _, _, _, _, _, _, _, _, q, hq => Or.inl hq
  | μ :: μs, hsub, acc, sumIdx, baseSum, hax, hsum, hax_eq, hsum_eq, hbase_deg, q, hq => by
      let vs := algCore_monoVars μ
      have hμ_mem : μ ∈ p.support := hsub μ List.mem_cons_self
      have hvs_len : vs.length ≤ D := by
        dsimp only [vs]
        rw [algCore_monoVars_length]
        exact le_trans (Finset.le_sup (f := fun ν : Fin m →₀ Nat => ν.sum fun _ k => k) hμ_mem)
          hp_deg
      have hmul_sp := algCore_pcEmitScaledMul_spec axioms acc (p.coeff μ) axIdx vs
      let acc1 := pcLinesAux axioms acc (algCore_pcEmitScaledMul (p.coeff μ) axIdx acc.length vs)
      have hacc1_len : acc1.length = acc.length + 1 + vs.length := hmul_sp.1
      let mulIdx := acc.length + vs.length
      have hmul_val : acc1.getD mulIdx 0 = MvPolynomial.monomial μ (p.coeff μ) * f := by
        rw [hmul_sp.2.2, hax_eq, ← algCore_mono_eq_vars_prod μ, ← smul_mul_assoc,
          MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hsum_pres : acc1.getD sumIdx 0 = baseSum := by
        rw [pcLinesAux_getD_lt axioms acc _ sumIdx hsum, hsum_eq]
      have hax_pres : acc1.getD axIdx 0 = f := by
        rw [pcLinesAux_getD_lt axioms acc _ axIdx hax, hax_eq]
      let nextSum := baseSum + MvPolynomial.monomial μ (p.coeff μ) * f
      let acc2 := acc1 ++ [nextSum]
      have hnextSum_eq : acc1.getD sumIdx 0 + acc1.getD mulIdx 0 = nextSum := by
        rw [hsum_pres, hmul_val]
      let newSumIdx := mulIdx + 1
      have hacc2_len : acc2.length = newSumIdx + 1 := by
        dsimp only [acc2, newSumIdx, mulIdx]; rw [List.length_append, List.length_singleton, hacc1_len]; omega
      have hnextSum_deg : polyDeg nextSum ≤ polyDeg f + D := by
        dsimp only [nextSum]
        refine le_trans (polyDeg_add_le _ _) (max_le hbase_deg ?_)
        refine le_trans (polyDeg_mul_le _ _) ?_
        have hm_deg : polyDeg (MvPolynomial.monomial μ (p.coeff μ)) ≤ D := by
          refine le_trans (polyDeg_monomial_le _ _) ?_
          rw [← algCore_monoVars_length]
          exact hvs_len
        omega
      have hax2 : axIdx < acc2.length := by simp [acc2]; omega
      have hsum2 : newSumIdx < acc2.length := by omega
      have hax2_eq : acc2.getD axIdx 0 = f := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD, hax_pres]
      have hsum2_eq : acc2.getD newSumIdx 0 = nextSum := by
        have heq : acc1.length = newSumIdx := by dsimp only [newSumIdx, mulIdx]; rw [hacc1_len]; omega
        rw [← heq, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      dsimp only [algCore_pcEmitTermList] at hq
      rw [pcLinesAux_append] at hq
      have h12 : pcLinesAux axioms acc
          (algCore_pcEmitScaledMul (p.coeff μ) axIdx acc.length vs ++ [.lincomb 1 sumIdx 1 mulIdx]) =
          acc2 := by
        rw [pcLinesAux_append]
        change pcLinesAux axioms acc1 [.lincomb 1 sumIdx 1 mulIdx] = acc2
        simp only [pcLinesAux, pcEvalStep, one_smul, hnextSum_eq, acc2]
      rw [h12, show newSumIdx + 1 = acc2.length from hacc2_len.symm] at hq
      have ih := algCore_pcEmitTermList_deg_le axioms p f axIdx D hp_deg μs
        (fun ν hν => hsub ν (List.mem_cons_of_mem _ hν)) acc2 newSumIdx nextSum
        hax2 hsum2 hax2_eq hsum2_eq hnextSum_deg q hq
      rcases ih with hq2 | hdeg
      · rcases List.mem_append.mp hq2 with hq1 | hns
        · rcases algCore_pcEmitScaledMul_deg_le axioms acc (p.coeff μ) axIdx vs q hq1 with h0 | hmd
          · exact Or.inl h0
          · rw [hax_eq] at hmd; exact Or.inr (by omega)
        · rw [List.mem_singleton.mp hns]; exact Or.inr hnextSum_deg
      · exact Or.inr hdeg

-- Reusable polynomial multiplier helper preserving `polyDeg ≤ polyDeg f + polyDeg p`.
private noncomputable def pcEmitPolyMul {R : Type} [CommRing R] {m : Nat}
    (accLen axIdx : Nat) (p : MvPolynomial (Fin m) R) : List (PCStep R m) × Nat :=
  let res := algCore_pcEmitTermList p axIdx p.support.toList accLen (accLen + 1)
  (.lincomb 0 0 0 0 :: res.1, res.2)

private theorem pcEmitPolyMul_spec {R : Type} [CommRing R] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) R)) (acc : List (MvPolynomial (Fin m) R))
    (axIdx : Nat) (f p : MvPolynomial (Fin m) R) (hax : axIdx < acc.length)
    (hax_eq : acc.getD axIdx 0 = f) :
    let res := pcEmitPolyMul acc.length axIdx p
    let out := pcLinesAux axioms acc res.1
    acc.length < out.length ∧
    res.2 < out.length ∧
    (∀ k < acc.length, out.getD k 0 = acc.getD k 0) ∧
    out.getD res.2 0 = p * f ∧
    ∀ q ∈ out, q ∈ acc ∨ polyDeg q ≤ polyDeg f + polyDeg p := by
  let acc1 := acc ++ [(0 : MvPolynomial (Fin m) R)]
  have hacc1_len : acc1.length = acc.length + 1 := by simp [acc1]
  have hax1 : axIdx < acc1.length := by omega
  have hsum1 : acc.length < acc1.length := by omega
  have hax1_eq : acc1.getD axIdx 0 = f := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hax,
      ← List.getD_eq_getElem?_getD, hax_eq]
  have hsum1_eq : acc1.getD acc.length 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  have htl := algCore_pcEmitTermList_spec axioms p f axIdx (polyDeg p) (le_refl _)
    p.support.toList (fun μ hμ => Finset.mem_toList.mp hμ) acc1 acc.length 0
    hax1 hsum1 hax1_eq hsum1_eq
  have htl_deg := algCore_pcEmitTermList_deg_le axioms p f axIdx (polyDeg p) (le_refl _)
    p.support.toList (fun μ hμ => Finset.mem_toList.mp hμ) acc1 acc.length 0
    hax1 hsum1 hax1_eq hsum1_eq (by simp [polyDeg])
  dsimp only [pcEmitPolyMul, pcLinesAux, pcEvalStep]
  have h0_eq : (0 : R) • acc.getD 0 0 + (0 : R) • acc.getD 0 0 = 0 := by simp
  rw [h0_eq]
  have hacc1_eq : acc ++ [(0 : MvPolynomial (Fin m) R)] = acc1 := rfl
  have hlen1_eq : acc.length + 1 = acc1.length := hacc1_len.symm
  rw [hacc1_eq, hlen1_eq]
  have hres_eq : (pcLinesAux axioms acc1
      (algCore_pcEmitTermList p axIdx p.support.toList acc.length acc1.length).1).length =
      acc1.length + (algCore_pcEmitTermList p axIdx p.support.toList acc.length acc1.length).1.length :=
    pcLinesAux_length_eq axioms acc1 _
  refine ⟨by rw [hres_eq, hacc1_len]; omega, htl.2.2.1, fun k hk => ?_, ?_, fun q hq => ?_⟩
  · rw [pcLinesAux_getD_lt axioms acc1 _ k (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]
  · rw [htl.2.2.2, zero_add, list_finset_toList_sum_mul]
    congr 1
    exact (MvPolynomial.as_sum p).symm
  · rcases htl_deg q hq with hq1 | hq_deg
    · rcases List.mem_append.mp hq1 with h0 | h00
      · exact Or.inl h0
      · rw [List.mem_singleton.mp h00]; simp [polyDeg]
    · exact Or.inr hq_deg

-- Degree bound for `(C.map (pcToPcrHom R n)).prod`.
private theorem polyDeg_resPCClause_prod_le {R : Type} [CommRing R] {n d : Nat} :
    ∀ (C : ResPCClause R n), (∀ p ∈ C, polyDeg p ≤ d) →
      polyDeg ((C.map (pcToPcrHom R n)).prod) ≤ C.length * d
  | [], _ => by simp [polyDeg]
  | p :: ps, hdeg => by
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.succ_mul]
      have hp := le_trans (polyDeg_pcToPcrHom_le p) (hdeg p List.mem_cons_self)
      have hps := polyDeg_resPCClause_prod_le ps fun q hq => hdeg q (List.mem_cons_of_mem p hq)
      refine le_trans (polyDeg_mul_le _ _) ?_
      omega

private theorem polyDeg_pcResLit_le {R : Type} [CommRing R] {n : Nat} (l : Lit n) :
    polyDeg (pcToPcrHom R n (resPCLitPoly R l)) ≤ 1 :=
  le_trans (polyDeg_pcToPcrHom_le _) (polyDeg_resPCLitPoly_le R l)

private theorem polyDeg_pcResLitList_prod_le {R : Type} [CommRing R] {n : Nat} :
    ∀ ls : Clause n, polyDeg ((ls.map (pcToPcrHom R n ∘ resPCLitPoly R)).prod) ≤ ls.length
  | [] => by simp [polyDeg]
  | l :: ls => by
      simp only [List.map_cons, Function.comp_apply, List.prod_cons, List.length_cons]
      have h1 := @polyDeg_pcResLit_le R _ n l
      have h2 := polyDeg_pcResLitList_prod_le (R := R) ls
      exact le_trans (polyDeg_mul_le _ _) (by omega)

private theorem polyDeg_pcrClausePoly_le {R : Type} [CommRing R] {n : Nat} :
    ∀ ls : Clause n, polyDeg (pcrClausePoly R ls) ≤ ls.length
  | [] => by simp [pcrClausePoly, polyDeg]
  | l :: ls => by
      simp only [pcrClausePoly, List.map_cons, List.prod_cons, List.length_cons]
      have h1 : polyDeg (MvPolynomial.X (pcrVar l.var (!l.sign)) : MvPolynomial (Fin (2 * n)) R) ≤ 1 :=
        polyDeg_X_le _
      have h2 : polyDeg ((ls.map fun u : Lit n =>
          (MvPolynomial.X (pcrVar u.var (!u.sign)) : MvPolynomial (Fin (2 * n)) R)).prod) ≤
          ls.length :=
        polyDeg_pcrClausePoly_le (R := R) ls
      exact le_trans (polyDeg_mul_le _ _) (by omega)

private theorem pcToPcrHom_resPCLit_false {R : Type} [CommRing R] {n : Nat} (v : Fin n) :
    pcToPcrHom R n (resPCLitPoly R ⟨v, false⟩) = MvPolynomial.X (pcrVar v true) := by
  simp [pcToPcrHom, resPCLitPoly]

private theorem pcToPcrHom_resPCLit_true {R : Type} [CommRing R] {n : Nat} (v : Fin n) :
    pcToPcrHom R n (resPCLitPoly R ⟨v, true⟩) = twinBoolAx R v - MvPolynomial.X (pcrVar v false) := by
  simp [pcToPcrHom, resPCLitPoly, twinBoolAx]
  ring

-- Convert `.axiomStep j` (`pcrClausePoly F c`) into `(c.map (pcToPcrHom F n ∘ resPCLitPoly F)).prod`
-- keeping every derived polynomial at degree `≤ max D c.length`.
private theorem pcEmitResLitFromPcr_exists {R : Type} [CommRing R] {n D : Nat}
    (cnf : CNF n) :
    ∀ (todo done : Clause n) (acc : List (MvPolynomial (Fin (2 * n)) R)) (curIdx : Nat),
      curIdx < acc.length →
      acc.getD curIdx 0 =
        (done.map (pcToPcrHom R n ∘ resPCLitPoly R)).prod * pcrClausePoly R todo →
      done.length + todo.length ≤ D →
      (∀ q ∈ acc, polyDeg q ≤ D) →
      ∃ (emit : List (PCStep R (2 * n))) (outIdx : Nat),
        let out := pcLinesAux (pcrAxioms R cnf) acc emit
        outIdx < out.length ∧
        (∀ k < acc.length, out.getD k 0 = acc.getD k 0) ∧
        out.getD outIdx 0 =
          ((done ++ todo).map (pcToPcrHom R n ∘ resPCLitPoly R)).prod ∧
        (∀ q ∈ out, polyDeg q ≤ D)
  | [], done, acc, curIdx, hcur, hcur_eq, _, hacc_deg => by
      simp only [pcrClausePoly, List.map_nil, List.prod_nil, mul_one, List.append_nil] at hcur_eq ⊢
      exact ⟨[], curIdx, hcur, fun _ _ => rfl, hcur_eq, hacc_deg⟩
  | l :: rest, done, acc, curIdx, hcur, hcur_eq, hlen, hacc_deg => by
      by_cases hsign : l.sign = false
      · have hlit_eq : pcToPcrHom R n (resPCLitPoly R l) =
            MvPolynomial.X (pcrVar l.var (!l.sign)) := by
          rcases l with ⟨v, b⟩
          dsimp only at hsign
          subst hsign
          simpa using pcToPcrHom_resPCLit_false (R := R) v
        have hcur_next : acc.getD curIdx 0 =
            ((done ++ [l]).map (pcToPcrHom R n ∘ resPCLitPoly R)).prod * pcrClausePoly R rest := by
          rw [hcur_eq, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
            Function.comp_apply, hlit_eq]
          simp only [pcrClausePoly, List.map_cons, List.prod_cons]
          ring
        have hlen' : (done ++ [l]).length + rest.length ≤ D := by
          have hdl : (done ++ [l]).length = done.length + 1 := by simp
          rw [List.length_cons] at hlen; omega
        obtain ⟨emit, outIdx, hout_lt, hout_pres, hout_eq, hout_deg⟩ :=
          pcEmitResLitFromPcr_exists cnf rest (done ++ [l]) acc curIdx hcur hcur_next hlen' hacc_deg
        rw [show done ++ [l] ++ rest = done ++ l :: rest by simp] at hout_eq
        exact ⟨emit, outIdx, hout_lt, hout_pres, hout_eq, hout_deg⟩
      · have hsign_t : l.sign = true := Bool.eq_true_of_not_eq_false hsign
        let stTw : PCStep R (2 * n) := .axiomStep (cnf.length + l.var.val)
        let acc1 := acc ++ [twinBoolAx R l.var]
        have hacc1_eq : pcLinesAux (pcrAxioms R cnf) acc [stTw] = acc1 := by
          simp only [pcLinesAux, pcEvalStep, stTw, pcrAxioms]
          have hlm : (cnf.map (pcrClausePoly R)).length = cnf.length := by simp
          rw [List.getD_eq_getElem?_getD, ← hlm,
            List.getElem?_append_right (by omega), hlm,
            Nat.add_sub_cancel_left, List.getElem?_map,
            List.getElem?_eq_getElem (by simp : l.var.val < (List.finRange n).length)]
          simp
          rfl
        have htw_lt : acc.length < acc1.length := by simp [acc1]
        have htw_get : acc1.getD acc.length 0 = twinBoolAx R l.var := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
        have hcur1_lt : curIdx < acc1.length := by simp [acc1]; omega
        have hcur1_eq : acc1.getD curIdx 0 = acc.getD curIdx 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hcur,
            ← List.getD_eq_getElem?_getD]
        have hacc1_deg : ∀ q ∈ acc1, polyDeg q ≤ D := by
          intro q hq
          rcases List.mem_append.mp hq with h0 | h1
          · exact hacc_deg q h0
          · rw [List.mem_singleton.mp h1]
            have h1D : 1 ≤ D := by simp only [List.length_cons] at hlen; omega
            exact le_trans (polyDeg_twinBoolAx_le l.var) h1D
        let mult := (done.map (pcToPcrHom R n ∘ resPCLitPoly R)).prod * pcrClausePoly R rest
        let mulRes := pcEmitPolyMul (R := R) acc1.length acc.length mult
        have hmul := pcEmitPolyMul_spec (pcrAxioms R cnf) acc1 acc.length
          (twinBoolAx R l.var) mult htw_lt htw_get
        let acc2 := pcLinesAux (pcrAxioms R cnf) acc1 mulRes.1
        have hmul_val : acc2.getD mulRes.2 0 = mult * twinBoolAx R l.var := hmul.2.2.2.1
        have hcur2_eq : acc2.getD curIdx 0 = acc.getD curIdx 0 := by
          rw [hmul.2.2.1 curIdx hcur1_lt, hcur1_eq]
        have hmult_deg : polyDeg mult ≤ done.length + rest.length := by
          dsimp only [mult]
          exact le_trans (polyDeg_mul_le _ _)
            (Nat.add_le_add (polyDeg_pcResLitList_prod_le done) (polyDeg_pcrClausePoly_le rest))
        have hacc2_deg : ∀ q ∈ acc2, polyDeg q ≤ D := by
          intro q hq
          rcases hmul.2.2.2.2 q hq with h1 | hdeg_q
          · exact hacc1_deg q h1
          · have htwd := polyDeg_twinBoolAx_le (R := R) l.var
            simp only [List.length_cons] at hlen
            exact le_trans hdeg_q (by omega)
        let stSub : PCStep R (2 * n) := .lincomb 1 mulRes.2 (-1) curIdx
        let nextP := ((done ++ [l]).map (pcToPcrHom R n ∘ resPCLitPoly R)).prod *
          pcrClausePoly R rest
        have hsub_val : (1 : R) • acc2.getD mulRes.2 0 + (-1 : R) • acc2.getD curIdx 0 = nextP := by
          rw [hmul_val, hcur2_eq, hcur_eq]
          have hlit_t : pcToPcrHom R n (resPCLitPoly R l) =
              twinBoolAx R l.var - MvPolynomial.X (pcrVar l.var false) := by
            rcases l with ⟨v, b⟩
            dsimp only at hsign_t
            subst hsign_t
            exact pcToPcrHom_resPCLit_true v
          have hpcr_c : pcrClausePoly R (l :: rest) =
              MvPolynomial.X (pcrVar l.var false) * pcrClausePoly R rest := by
            simp [pcrClausePoly, hsign_t]
          dsimp only [nextP, mult]
          rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
            Function.comp_apply, hlit_t, hpcr_c]
          simp only [one_smul, neg_smul]
          ring
        let acc3 := acc2 ++ [nextP]
        have hacc3_eq : pcLinesAux (pcrAxioms R cnf) acc2 [stSub] = acc3 := by
          simp only [pcLinesAux, pcEvalStep, stSub, hsub_val, acc3]
        have hnext_deg : polyDeg nextP ≤ D := by
          dsimp only [nextP]
          have h1 := polyDeg_pcResLitList_prod_le (R := R) (done ++ [l])
          have h2 := polyDeg_pcrClausePoly_le (R := R) rest
          have hdl : (done ++ [l]).length = done.length + 1 := by simp
          rw [List.length_cons] at hlen
          exact le_trans (polyDeg_mul_le _ _) (by omega)
        have hacc3_deg : ∀ q ∈ acc3, polyDeg q ≤ D := fun q hq => by
          rcases List.mem_append.mp hq with h2 | h3
          · exact hacc2_deg q h2
          · rw [List.mem_singleton.mp h3]; exact hnext_deg
        have hlen' : (done ++ [l]).length + rest.length ≤ D := by
          have hdl : (done ++ [l]).length = done.length + 1 := by simp
          rw [List.length_cons] at hlen; omega
        obtain ⟨emitRec, outIdx, hout_lt, hout_pres, hout_eq, hout_deg⟩ :=
          pcEmitResLitFromPcr_exists cnf rest (done ++ [l]) acc3 acc2.length (by simp [acc3])
            (by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some])
            hlen' hacc3_deg
        refine ⟨[stTw] ++ mulRes.1 ++ [stSub] ++ emitRec, outIdx, ?_, fun k hk => ?_, ?_, ?_⟩
        · rw [pcLinesAux_append, pcLinesAux_append, pcLinesAux_append, hacc1_eq]
          change outIdx < (pcLinesAux (pcrAxioms R cnf) (pcLinesAux (pcrAxioms R cnf) acc2 [stSub]) emitRec).length
          rw [hacc3_eq]; exact hout_lt
        · rw [pcLinesAux_append, pcLinesAux_append, pcLinesAux_append, hacc1_eq]
          change (pcLinesAux (pcrAxioms R cnf) (pcLinesAux (pcrAxioms R cnf) acc2 [stSub]) emitRec).getD k 0 =
            acc.getD k 0
          have hk_lt_1 : k < acc1.length := by simp only [acc1, List.length_append, List.length_singleton]; omega
          have hk_lt_2 : k < acc2.length := lt_trans hk_lt_1 hmul.1
          have hk_lt_3 : k < acc3.length := lt_trans hk_lt_2 (by simp [acc3])
          rw [hacc3_eq, hout_pres k hk_lt_3, getD_append_left_lt _ _ hk_lt_2,
            hmul.2.2.1 k hk_lt_1, getD_append_left_lt _ _ hk]
        · rw [pcLinesAux_append, pcLinesAux_append, pcLinesAux_append, hacc1_eq]
          change (pcLinesAux (pcrAxioms R cnf) (pcLinesAux (pcrAxioms R cnf) acc2 [stSub]) emitRec).getD outIdx 0 = _
          rw [hacc3_eq, hout_eq]
          simp
        · rw [pcLinesAux_append, pcLinesAux_append, pcLinesAux_append, hacc1_eq]
          change ∀ q ∈ pcLinesAux (pcrAxioms R cnf) (pcLinesAux (pcrAxioms R cnf) acc2 [stSub]) emitRec,
            polyDeg q ≤ D
          rw [hacc3_eq]; exact hout_deg

-- Sequential polynomial multiplication by a list of degree-`≤ d` equations for `.weaken`.
private theorem pcEmitMulList_exists {R : Type} [CommRing R] {n d w : Nat}
    (axioms : List (MvPolynomial (Fin (2 * n)) R)) :
    ∀ (todo C₀ : ResPCClause R n) (acc : List (MvPolynomial (Fin (2 * n)) R)) (curIdx : Nat),
      curIdx < acc.length →
      acc.getD curIdx 0 = (C₀.map (pcToPcrHom R n)).prod →
      C₀.length + todo.length ≤ w →
      (∀ p ∈ C₀, polyDeg p ≤ d) →
      (∀ p ∈ todo, polyDeg p ≤ d) →
      (∀ q ∈ acc, polyDeg q ≤ w * d) →
      ∃ (emit : List (PCStep R (2 * n))) (outIdx : Nat),
        let out := pcLinesAux axioms acc emit
        outIdx < out.length ∧
        (∀ k < acc.length, out.getD k 0 = acc.getD k 0) ∧
        out.getD outIdx 0 = ((C₀ ++ todo).map (pcToPcrHom R n)).prod ∧
        (∀ q ∈ out, polyDeg q ≤ w * d)
  | [], C₀, acc, curIdx, hcur, hcur_eq, _, _, _, hacc_deg => by
      simp only [List.append_nil]
      exact ⟨[], curIdx, hcur, fun _ _ => rfl, hcur_eq, hacc_deg⟩
  | f :: fs, C₀, acc, curIdx, hcur, hcur_eq, hlen, hC₀_deg, htodo_deg, hacc_deg => by
      let res := pcEmitPolyMul (R := R) acc.length curIdx (pcToPcrHom R n f)
      have hm := pcEmitPolyMul_spec axioms acc curIdx ((C₀.map (pcToPcrHom R n)).prod)
        (pcToPcrHom R n f) hcur hcur_eq
      let acc1 := pcLinesAux axioms acc res.1
      have hf_deg : polyDeg (pcToPcrHom R n f) ≤ d :=
        le_trans (polyDeg_pcToPcrHom_le f) (htodo_deg f List.mem_cons_self)
      have hC₀_deg' : polyDeg ((C₀.map (pcToPcrHom R n)).prod) ≤ C₀.length * d :=
        polyDeg_resPCClause_prod_le C₀ hC₀_deg
      have hacc1_deg : ∀ q ∈ acc1, polyDeg q ≤ w * d := by
        intro q hq
        rcases hm.2.2.2.2 q hq with h0 | hq_deg
        · exact hacc_deg q h0
        · have hC_le : (C₀.length + 1) * d ≤ w * d := by
            refine Nat.mul_le_mul_right d ?_
            simp only [List.length_cons] at hlen
            omega
          rw [Nat.succ_mul] at hC_le
          omega
      have hcur1_eq : acc1.getD res.2 0 = ((C₀ ++ [f]).map (pcToPcrHom R n)).prod := by
        rw [hm.2.2.2.1]
        simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, mul_comm]
      have hlen' : (C₀ ++ [f]).length + fs.length ≤ w := by
        have hcl : (C₀ ++ [f]).length = C₀.length + 1 := by simp
        rw [List.length_cons] at hlen; omega
      have hC1_deg : ∀ p ∈ C₀ ++ [f], polyDeg p ≤ d := fun p hp =>
        (List.mem_append.mp hp).elim (hC₀_deg p)
          (fun hf1 => (List.mem_singleton.mp hf1) ▸ htodo_deg f List.mem_cons_self)
      obtain ⟨emitRec, outIdx, hout_lt, hout_pres, hout_eq, hout_deg⟩ :=
        pcEmitMulList_exists axioms fs (C₀ ++ [f]) acc1 res.2 hm.2.1 hcur1_eq hlen' hC1_deg
          (fun p hp => htodo_deg p (List.mem_cons_of_mem f hp)) hacc1_deg
      refine ⟨res.1 ++ emitRec, outIdx, ?_, fun k hk => ?_, ?_, ?_⟩
      · rw [pcLinesAux_append]; exact hout_lt
      · rw [pcLinesAux_append, hout_pres k (lt_trans hk hm.1), hm.2.2.1 k hk]
      · rw [pcLinesAux_append, hout_eq]; simp
      · rw [pcLinesAux_append]; exact hout_deg

-- Core inductive compiler `DAGResPCProof F d (cnfToResPC F cnf) → PCRProof F cnf` at deg `≤ w * d`.
private theorem resPC_dag_to_pcr_aux {F : Type} [Field F] {n d w : Nat}
    (hd : 1 ≤ d) (cnf : CNF n) :
    ∀ (steps : List (DAGResPCStep F n)) (accPC : List (ResPCClause F n))
      (acc : List (MvPolynomial (Fin (2 * n)) F)) (idxMap : List Nat),
      dagResPCStepsValid (cnfToResPC F cnf) d accPC steps = true →
      (∀ C ∈ accPC, C.length ≤ w) →
      (∀ C ∈ dagResPCLinesAux accPC steps, C.length ≤ w) →
      (∀ C ∈ accPC, ∀ p ∈ C, polyDeg p ≤ d) →
      idxMap.length = accPC.length →
      (∀ k : Nat, k < accPC.length →
        idxMap.getD k 0 < acc.length ∧
        acc.getD (idxMap.getD k 0) 0 = ((accPC.getD k []).map (pcToPcrHom F n)).prod) →
      (∀ q ∈ acc, polyDeg q ≤ w * d) →
      ∃ (emit : List (PCStep F (2 * n))) (idxMap' : List Nat),
        let out := pcLinesAux (pcrAxioms F cnf) acc emit
        let outPC := dagResPCLinesAux accPC steps
        idxMap'.length = outPC.length ∧
        (∀ k : Nat, k < outPC.length →
          idxMap'.getD k 0 < out.length ∧
          out.getD (idxMap'.getD k 0) 0 = ((outPC.getD k []).map (pcToPcrHom F n)).prod) ∧
        (∀ q ∈ out, polyDeg q ≤ w * d)
  | [], accPC, acc, idxMap, _, _, _, _, hlen, hmap, hacc_deg =>
      ⟨[], idxMap, hlen, hmap, hacc_deg⟩
  | s :: ss, accPC, acc, idxMap, hv, haccPC_w, hall_w, haccPC_deg, hlen, hmap, hacc_deg => by
      simp only [dagResPCStepsValid, Bool.and_eq_true] at hv
      have hs_val := hv.1
      let C_new := dagResPCStepClause accPC s
      have hC_new_mem : C_new ∈ dagResPCLinesAux accPC (s :: ss) := by
        dsimp only [dagResPCLinesAux]
        exact mem_dagResPCLinesAux_acc_local ss (accPC ++ [C_new]) C_new
          (List.mem_append_right _ List.mem_cons_self)
      have hC_new_w : C_new.length ≤ w := hall_w C_new hC_new_mem
      have haccPC1_deg : ∀ C ∈ accPC ++ [C_new], ∀ p ∈ C, polyDeg p ≤ d := by
        have hstep_deg := dagResPCLines_deg_le (axioms := cnfToResPC F cnf) (d := d) [s] accPC
          haccPC_deg (by simp [dagResPCStepsValid, hs_val])
        simpa [dagResPCLinesAux, C_new] using hstep_deg
      have hC_new_deg : ∀ p ∈ C_new, polyDeg p ≤ d :=
        haccPC1_deg C_new (List.mem_append_right _ List.mem_cons_self)
      have hstep_sim : ∃ (emit1 : List (PCStep F (2 * n))) (newIdx : Nat),
          let out1 := pcLinesAux (pcrAxioms F cnf) acc emit1
          newIdx < out1.length ∧
          (∀ k < acc.length, out1.getD k 0 = acc.getD k 0) ∧
          out1.getD newIdx 0 = (C_new.map (pcToPcrHom F n)).prod ∧
          (∀ q ∈ out1, polyDeg q ≤ w * d) := by
        cases s with
        | axiomClause C_res =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, List.all_eq_true,
              decide_eq_true_eq] at hs_val
            obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hs_val.1
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc_mem
            have hcw : cnf[j].length ≤ w := by
              simpa [C_new, dagResPCStepClause, cnfClauseToResPC] using hC_new_w
            dsimp only [C_new, dagResPCStepClause, cnfClauseToResPC]
            have hcw_D : cnf[j].length ≤ w * d :=
              le_trans hcw (Nat.le_mul_of_pos_right w (by omega))
            let stAx : PCStep F (2 * n) := .axiomStep j
            let acc1 := acc ++ [pcrClausePoly F cnf[j]]
            have hacc1_eq : pcLinesAux (pcrAxioms F cnf) acc [stAx] = acc1 := by
              simp only [pcLinesAux, pcEvalStep, stAx, pcrAxioms]
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hj]),
                List.getElem?_map, List.getElem?_eq_getElem hj]
              rfl
            have hacc1_deg : ∀ q ∈ acc1, polyDeg q ≤ w * d := fun q hq => by
              rcases List.mem_append.mp hq with h0 | h1
              · exact hacc_deg q h0
              · rw [List.mem_singleton.mp h1]
                exact le_trans (polyDeg_pcrClausePoly_le cnf[j]) hcw_D
            obtain ⟨emitConv, outIdx, hout_lt, hout_pres, hout_eq, hout_deg⟩ :=
              pcEmitResLitFromPcr_exists (R := F) (D := w * d) cnf cnf[j] [] acc1 acc.length
                (by simp [acc1])
                (by rw [getD_append_self]; simp)
                (by simpa using hcw_D) hacc1_deg
            refine ⟨stAx :: emitConv, outIdx, ?_, fun k hk => ?_, ?_, ?_⟩
            · rw [show stAx :: emitConv = [stAx] ++ emitConv from rfl, pcLinesAux_append, hacc1_eq]
              exact hout_lt
            · rw [show stAx :: emitConv = [stAx] ++ emitConv from rfl, pcLinesAux_append, hacc1_eq,
                hout_pres k (by simp [acc1]; omega), getD_append_left_lt _ _ hk]
            · rw [show stAx :: emitConv = [stAx] ++ emitConv from rfl, pcLinesAux_append, hacc1_eq,
                hout_eq]
              simp [List.map_map]
            · rw [show stAx :: emitConv = [stAx] ++ emitConv from rfl, pcLinesAux_append, hacc1_eq]
              exact hout_deg
        | boolAx i =>
            have h2_le_w : 2 ≤ w := by simpa [C_new, dagResPCStepClause] using hC_new_w
            dsimp only [C_new, dagResPCStepClause]
            have h2_le_wd : 2 ≤ w * d := by nlinarith
            let bPoly : MvPolynomial (Fin (2 * n)) F :=
              MvPolynomial.X (pcrVar i true) ^ 2 - MvPolynomial.X (pcrVar i true)
            have hb_eq : bPoly = ([MvPolynomial.X i, MvPolynomial.X i - 1].map (pcToPcrHom F n)).prod := by
              simp [bPoly, pcToPcrHom]; ring
            have hb_deg : polyDeg bPoly ≤ w * d := by
              rw [hb_eq]
              exact le_trans (polyDeg_resPCClause_prod_le _ (fun p hp => by
                rcases List.mem_cons.mp hp with rfl | h2
                · exact le_trans (polyDeg_X_le i) hd
                · rw [List.mem_singleton.mp h2]; exact le_trans (polyDeg_resPCLitPoly_le F ⟨i, true⟩) hd))
                (by simpa using Nat.mul_le_mul_right d h2_le_w)
            refine ⟨[.boolStep (pcrVar i true)], acc.length, by simp [pcLinesAux], fun k hk => ?_, ?_, ?_⟩
            · simp only [pcLinesAux, pcEvalStep]; exact getD_append_left_lt _ _ hk 0
            · simp only [pcLinesAux, pcEvalStep]; rw [getD_append_self, ← hb_eq]
            · intro q hq
              simp only [pcLinesAux, pcEvalStep] at hq
              rcases List.mem_append.mp hq with h0 | h1
              · exact hacc_deg q h0
              · rw [List.mem_singleton.mp h1]; exact hb_deg
        | zeroAx =>
            dsimp only [C_new, dagResPCStepClause]
            refine ⟨[.lincomb 0 0 0 0], acc.length, by simp [pcLinesAux], fun k hk => ?_, ?_, ?_⟩
            · simp only [pcLinesAux, pcEvalStep]; exact getD_append_left_lt _ _ hk 0
            · simp only [pcLinesAux, pcEvalStep, zero_smul, add_zero]; rw [getD_append_self]; simp
            · intro q hq
              simp only [pcLinesAux, pcEvalStep] at hq
              rcases List.mem_append.mp hq with h0 | h1
              · exact hacc_deg q h0
              · rw [List.mem_singleton.mp h1]; simp [polyDeg]
        | weaken idx extra =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, List.all_eq_true,
              decide_eq_true_eq] at hs_val
            have hidx_lt := hs_val.1
            obtain ⟨hi_lt, hi_eq⟩ := hmap idx hidx_lt
            have hget_accPC : accPC.getD idx [] = accPC[idx]'hidx_lt := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
            have hcw : (accPC[idx]'hidx_lt).length + extra.length ≤ w := by
              dsimp only [C_new, dagResPCStepClause] at hC_new_w
              rwa [hget_accPC, List.length_append] at hC_new_w
            have hi_eq' : acc.getD (idxMap.getD idx 0) 0 =
                ((accPC[idx]'hidx_lt).map (pcToPcrHom F n)).prod := by
              rwa [hget_accPC] at hi_eq
            dsimp only [C_new, dagResPCStepClause]
            rw [hget_accPC]
            exact pcEmitMulList_exists (pcrAxioms F cnf) extra (accPC[idx]'hidx_lt) acc
              (idxMap.getD idx 0) hi_lt hi_eq' hcw
              (haccPC_deg _ (List.getElem_mem hidx_lt)) hs_val.2 hacc_deg
        | mulVar v idx f =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs_val
            obtain ⟨⟨hidx_lt, hf_in⟩, hf_deg⟩ := hs_val
            have hget_accPC : accPC.getD idx [] = accPC[idx]'hidx_lt := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
            have hcw : ((accPC[idx]'hidx_lt).erase f ++ [MvPolynomial.X v * f]).length ≤ w := by
              dsimp only [C_new, dagResPCStepClause] at hC_new_w
              rwa [hget_accPC] at hC_new_w
            dsimp only [C_new, dagResPCStepClause]
            rw [hget_accPC] at hf_in ⊢
            obtain ⟨hi_lt, hi_eq⟩ := hmap idx hidx_lt
            have hi_eq' : acc.getD (idxMap.getD idx 0) 0 =
                ((accPC[idx]'hidx_lt).map (pcToPcrHom F n)).prod := by
              rwa [hget_accPC] at hi_eq
            let lineIdx := idxMap.getD idx 0
            let newPoly := MvPolynomial.X (pcrVar v true) * acc.getD lineIdx 0
            have hp_eq : newPoly = (((accPC[idx]'hidx_lt).erase f ++ [MvPolynomial.X v * f]).map
                (pcToPcrHom F n)).prod := by
              dsimp only [newPoly]
              rw [hi_eq']
              have hp_perm : List.Perm (accPC[idx]'hidx_lt) (f :: (accPC[idx]'hidx_lt).erase f) :=
                List.perm_cons_erase hf_in
              rw [prod_map_perm_eq (pcToPcrHom F n) hp_perm]
              simp only [List.map_cons, List.prod_cons, List.map_append, List.prod_append,
                List.map_nil, List.prod_nil, mul_one, map_mul,
                show pcToPcrHom F n (MvPolynomial.X v) = MvPolynomial.X (pcrVar v true) by
                  simp [pcToPcrHom]]
              ring
            have hnew_deg : polyDeg newPoly ≤ w * d := by
              rw [hp_eq]
              have hC_deg_p := hC_new_deg
              dsimp only [C_new, dagResPCStepClause] at hC_deg_p
              rw [hget_accPC] at hC_deg_p
              exact le_trans (polyDeg_resPCClause_prod_le _ hC_deg_p)
                (Nat.mul_le_mul_right d hcw)
            refine ⟨[.mulVar lineIdx (pcrVar v true)], acc.length, by simp [pcLinesAux],
              fun k hk => ?_, ?_, ?_⟩
            · simp only [pcLinesAux, pcEvalStep]; exact getD_append_left_lt _ _ hk 0
            · simp only [pcLinesAux, pcEvalStep]; rw [getD_append_self, ← hp_eq]
            · intro q hq
              simp only [pcLinesAux, pcEvalStep] at hq
              rcases List.mem_append.mp hq with h0 | h1
              · exact hacc_deg q h0
              · rw [List.mem_singleton.mp h1]; exact hnew_deg
        | simplify idx c =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs_val
            obtain ⟨⟨hidx_lt, hc0⟩, hc_in⟩ := hs_val
            have hget_accPC : accPC.getD idx [] = accPC[idx]'hidx_lt := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
            let rem := (accPC[idx]'hidx_lt).erase (MvPolynomial.C c)
            have hrem_w : rem.length ≤ w := by
              dsimp only [C_new, dagResPCStepClause] at hC_new_w
              rwa [hget_accPC] at hC_new_w
            dsimp only [C_new, dagResPCStepClause]
            rw [hget_accPC] at hc_in ⊢
            obtain ⟨hi_lt, hi_eq⟩ := hmap idx hidx_lt
            have hi_eq' : acc.getD (idxMap.getD idx 0) 0 =
                ((accPC[idx]'hidx_lt).map (pcToPcrHom F n)).prod := by
              rwa [hget_accPC] at hi_eq
            let lineIdx := idxMap.getD idx 0
            let newPoly := c⁻¹ • acc.getD lineIdx 0 + (0 : F) • acc.getD 0 0
            have hp_eq : newPoly = (rem.map (pcToPcrHom F n)).prod := by
              dsimp only [newPoly]
              rw [zero_smul, add_zero, hi_eq']
              have hp_perm : List.Perm (accPC[idx]'hidx_lt) (MvPolynomial.C c :: rem) :=
                List.perm_cons_erase hc_in
              rw [prod_map_perm_eq (pcToPcrHom F n) hp_perm, List.map_cons, List.prod_cons,
                show pcToPcrHom F n (MvPolynomial.C c) = MvPolynomial.C c by simp [pcToPcrHom],
                ← MvPolynomial.smul_eq_C_mul, inv_smul_smul₀ hc0]
            have hnew_deg : polyDeg newPoly ≤ w * d := by
              rw [hp_eq]
              exact le_trans (polyDeg_resPCClause_prod_le rem (fun p hp =>
                haccPC_deg _ (List.getElem_mem hidx_lt) p (List.mem_of_mem_erase hp)))
                (Nat.mul_le_mul_right d hrem_w)
            refine ⟨[.lincomb c⁻¹ lineIdx 0 0], acc.length, by simp [pcLinesAux], fun k hk => ?_, ?_, ?_⟩
            · simp only [pcLinesAux, pcEvalStep]; exact getD_append_left_lt _ _ hk 0
            · simp only [pcLinesAux, pcEvalStep]; rw [getD_append_self, ← hp_eq]
            · intro q hq
              simp only [pcLinesAux, pcEvalStep] at hq
              rcases List.mem_append.mp hq with h0 | h1
              · exact hacc_deg q h0
              · rw [List.mem_singleton.mp h1]; exact hnew_deg
        | contractBool idx l =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs_val
            obtain ⟨⟨hidx_lt, hl_bool⟩, hcnt⟩ := hs_val
            have hget_accPC : accPC.getD idx [] = accPC[idx]'hidx_lt := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
            have hc_er_w : ((accPC[idx]'hidx_lt).erase l).length ≤ w := by
              dsimp only [C_new, dagResPCStepClause] at hC_new_w
              rwa [hget_accPC] at hC_new_w
            dsimp only [C_new, dagResPCStepClause]
            rw [hget_accPC] at hcnt ⊢
            obtain ⟨hi_lt, hi_eq⟩ := hmap idx hidx_lt
            have hi_eq' : acc.getD (idxMap.getD idx 0) 0 =
                ((accPC[idx]'hidx_lt).map (pcToPcrHom F n)).prod := by
              rwa [hget_accPC] at hi_eq
            let lineIdx := idxMap.getD idx 0
            obtain ⟨hp_C, hp_Ce, hrest_len, hrest_sub⟩ :=
              extract_pair_of_two_le_count (accPC[idx]'hidx_lt) l hcnt
            let rest := ((accPC[idx]'hidx_lt).erase l).erase l
            have hC_w : (accPC[idx]'hidx_lt).length ≤ w := haccPC_w _ (List.getElem_mem hidx_lt)
            have h2_le_w : 2 ≤ w := by omega
            have hrest_deg : polyDeg ((rest.map (pcToPcrHom F n)).prod) ≤ rest.length * d :=
              polyDeg_resPCClause_prod_le rest fun p hp =>
                haccPC_deg _ (List.getElem_mem hidx_lt) p (hrest_sub p hp)
            rcases hl_bool with rfl | ⟨c, rfl⟩ | ⟨v, hl_x⟩
            · have hzero : (((accPC[idx]'hidx_lt).erase 0).map (pcToPcrHom F n)).prod = 0 := by
                rw [prod_map_perm_eq (pcToPcrHom F n) hp_Ce]; simp
              refine ⟨[.lincomb 0 0 0 0], acc.length, by simp [pcLinesAux], fun k hk => ?_, ?_, ?_⟩
              · simp only [pcLinesAux, pcEvalStep]; exact getD_append_left_lt _ _ hk 0
              · simp only [pcLinesAux, pcEvalStep, zero_smul, add_zero]; rw [getD_append_self, hzero]
              · intro q hq
                simp only [pcLinesAux, pcEvalStep] at hq
                rcases List.mem_append.mp hq with h0 | h1
                · exact hacc_deg q h0
                · rw [List.mem_singleton.mp h1]; simp [polyDeg]
            · by_cases hc0 : c = 0
              · subst hc0
                have hzero : (((accPC[idx]'hidx_lt).erase (MvPolynomial.C 0)).map
                    (pcToPcrHom F n)).prod = 0 := by
                  rw [prod_map_perm_eq (pcToPcrHom F n) hp_Ce]; simp
                refine ⟨[.lincomb 0 0 0 0], acc.length, by simp [pcLinesAux], fun k hk => ?_, ?_, ?_⟩
                · simp only [pcLinesAux, pcEvalStep]; exact getD_append_left_lt _ _ hk 0
                · simp only [pcLinesAux, pcEvalStep, zero_smul, add_zero]; rw [getD_append_self, hzero]
                · intro q hq
                  simp only [pcLinesAux, pcEvalStep] at hq
                  rcases List.mem_append.mp hq with h0 | h1
                  · exact hacc_deg q h0
                  · rw [List.mem_singleton.mp h1]; simp [polyDeg]
              · let newPoly := c⁻¹ • acc.getD lineIdx 0 + (0 : F) • acc.getD 0 0
                have hp_eq : newPoly = (((accPC[idx]'hidx_lt).erase (MvPolynomial.C c)).map
                    (pcToPcrHom F n)).prod := by
                  dsimp only [newPoly]
                  rw [zero_smul, add_zero, hi_eq']
                  have hperm_one : List.Perm (accPC[idx]'hidx_lt)
                      (MvPolynomial.C c :: (accPC[idx]'hidx_lt).erase (MvPolynomial.C c)) :=
                    List.perm_cons_erase (List.count_pos_iff.mp (by omega))
                  rw [prod_map_perm_eq (pcToPcrHom F n) hperm_one, List.map_cons, List.prod_cons,
                    show pcToPcrHom F n (MvPolynomial.C c) = MvPolynomial.C c by simp [pcToPcrHom],
                    ← MvPolynomial.smul_eq_C_mul, inv_smul_smul₀ hc0]
                have hnew_deg : polyDeg newPoly ≤ w * d := by
                  rw [hp_eq]
                  exact le_trans (polyDeg_resPCClause_prod_le _ (fun p hp =>
                    haccPC_deg _ (List.getElem_mem hidx_lt) p (List.mem_of_mem_erase hp)))
                    (Nat.mul_le_mul_right d hc_er_w)
                refine ⟨[.lincomb c⁻¹ lineIdx 0 0], acc.length, by simp [pcLinesAux],
                  fun k hk => ?_, ?_, ?_⟩
                · simp only [pcLinesAux, pcEvalStep]; exact getD_append_left_lt _ _ hk 0
                · simp only [pcLinesAux, pcEvalStep]; rw [getD_append_self, ← hp_eq]
                · intro q hq
                  simp only [pcLinesAux, pcEvalStep] at hq
                  rcases List.mem_append.mp hq with h0 | h1
                  · exact hacc_deg q h0
                  · rw [List.mem_singleton.mp h1]; exact hnew_deg
            · let bPoly : MvPolynomial (Fin (2 * n)) F :=
                MvPolynomial.X (pcrVar v true) ^ 2 - MvPolynomial.X (pcrVar v true)
              let stB : PCStep F (2 * n) := .boolStep (pcrVar v true)
              let acc1 := acc ++ [bPoly]
              have hacc1_eq : pcLinesAux (pcrAxioms F cnf) acc [stB] = acc1 := rfl
              have hb_deg : polyDeg bPoly ≤ 2 := by
                have h1 : polyDeg (MvPolynomial.X (pcrVar v true) ^ 2 :
                    MvPolynomial (Fin (2 * n)) F) ≤ 2 := by
                  rw [pow_two]; exact le_trans (polyDeg_mul_le _ _) (by
                    have := polyDeg_X_le (R := F) (pcrVar v true); omega)
                exact le_trans (polyDeg_sub_le _ _)
                  (max_le h1 (le_trans (polyDeg_X_le _) (by decide)))
              have h2d : 2 ≤ 2 * d := by omega
              have hC_deg_mul : rest.length * d + 2 ≤ w * d := by
                calc rest.length * d + 2 ≤ rest.length * d + 2 * d := Nat.add_le_add_left h2d _
                  _ = (rest.length + 2) * d := by ring
                  _ = (accPC[idx]'hidx_lt).length * d := by rw [hrest_len]
                  _ ≤ w * d := Nat.mul_le_mul_right d hC_w
              have hacc1_deg : ∀ q ∈ acc1, polyDeg q ≤ w * d := fun q hq => by
                rcases List.mem_append.mp hq with h0 | h1
                · exact hacc_deg q h0
                · rw [List.mem_singleton.mp h1]; omega
              let restProd := (rest.map (pcToPcrHom F n)).prod
              let mulRes := pcEmitPolyMul (R := F) acc1.length acc.length restProd
              have hm := pcEmitPolyMul_spec (pcrAxioms F cnf) acc1 acc.length bPoly restProd
                (by simp [acc1]) (getD_append_self acc bPoly 0)
              let acc2 := pcLinesAux (pcrAxioms F cnf) acc1 mulRes.1
              have hacc2_deg : ∀ q ∈ acc2, polyDeg q ≤ w * d := fun q hq => by
                rcases hm.2.2.2.2 q hq with h1 | hdeg_q
                · exact hacc1_deg q h1
                · dsimp only [restProd] at hdeg_q; omega
              let coeff1 : F := if l = MvPolynomial.X v then 1 else -1
              let coeff2 : F := if l = MvPolynomial.X v then -1 else 1
              let stSub : PCStep F (2 * n) := .lincomb coeff1 lineIdx coeff2 mulRes.2
              have hline_pres : acc2.getD lineIdx 0 = acc.getD lineIdx 0 := by
                rw [hm.2.2.1 lineIdx (by simp [acc1]; omega), getD_append_left_lt _ _ hi_lt]
              have hl_id : coeff1 • (pcToPcrHom F n l * pcToPcrHom F n l) +
                  coeff2 • bPoly = pcToPcrHom F n l := by
                rcases hl_x with rfl | rfl
                · simp [coeff1, coeff2, bPoly, pcToPcrHom, pow_two]
                · have hne_x : (MvPolynomial.X v - 1 : MvPolynomial (Fin n) F) ≠ MvPolynomial.X v := by
                    intro h; have := congrArg (MvPolynomial.eval 0) h; simp at this
                  simp [coeff1, coeff2, hne_x, bPoly, pcToPcrHom, one_smul, neg_smul]; ring
              have hsub_val : coeff1 • acc2.getD lineIdx 0 + coeff2 • acc2.getD mulRes.2 0 =
                  (((accPC[idx]'hidx_lt).erase l).map (pcToPcrHom F n)).prod := by
                rw [hline_pres, hm.2.2.2.1, hi_eq']
                rw [prod_map_perm_eq (pcToPcrHom F n) hp_C,
                  prod_map_perm_eq (pcToPcrHom F n) hp_Ce]
                simp only [List.map_cons, List.prod_cons, restProd]
                calc coeff1 • (pcToPcrHom F n l * (pcToPcrHom F n l * restProd)) +
                      coeff2 • (restProd * bPoly)
                    = (coeff1 • (pcToPcrHom F n l * pcToPcrHom F n l) + coeff2 • bPoly) *
                        restProd := by
                      simp only [MvPolynomial.smul_eq_C_mul]; ring
                  _ = pcToPcrHom F n l * restProd := by rw [hl_id]
              let resPoly := (((accPC[idx]'hidx_lt).erase l).map (pcToPcrHom F n)).prod
              have hres_deg : polyDeg resPoly ≤ w * d := by
                exact le_trans (polyDeg_resPCClause_prod_le _ (fun p hp =>
                  haccPC_deg _ (List.getElem_mem hidx_lt) p (List.mem_of_mem_erase hp)))
                  (Nat.mul_le_mul_right d hc_er_w)
              refine ⟨stB :: mulRes.1 ++ [stSub], acc2.length, ?_, fun k hk => ?_, ?_, ?_⟩
              · rw [show stB :: mulRes.1 ++ [stSub] = ([stB] ++ mulRes.1) ++ [stSub] from rfl,
                  pcLinesAux_append, pcLinesAux_append, hacc1_eq]
                change acc2.length < (pcLinesAux (pcrAxioms F cnf) acc2 [stSub]).length
                simp [pcLinesAux]
              · rw [show stB :: mulRes.1 ++ [stSub] = ([stB] ++ mulRes.1) ++ [stSub] from rfl,
                  pcLinesAux_append, pcLinesAux_append, hacc1_eq]
                change (pcLinesAux (pcrAxioms F cnf) acc2 [stSub]).getD k 0 = acc.getD k 0
                have hk1 : k < acc1.length := by
                  simp only [acc1, List.length_append, List.length_singleton]; omega
                have hk2 : k < acc2.length := lt_trans hk1 hm.1
                rw [pcLinesAux_getD_lt _ acc2 [stSub] k hk2]
                change acc2.getD k 0 = acc.getD k 0
                rw [hm.2.2.1 k hk1, getD_append_left_lt _ _ hk]
              · rw [show stB :: mulRes.1 ++ [stSub] = ([stB] ++ mulRes.1) ++ [stSub] from rfl,
                  pcLinesAux_append, pcLinesAux_append, hacc1_eq]
                change (pcLinesAux (pcrAxioms F cnf) acc2 [stSub]).getD acc2.length 0 = resPoly
                simp only [pcLinesAux, pcEvalStep, stSub, hsub_val]
                exact getD_append_self acc2 resPoly 0
              · intro q hq
                rw [show stB :: mulRes.1 ++ [stSub] = ([stB] ++ mulRes.1) ++ [stSub] from rfl,
                  pcLinesAux_append, pcLinesAux_append, hacc1_eq] at hq
                change q ∈ pcLinesAux (pcrAxioms F cnf) acc2 [stSub] at hq
                simp only [pcLinesAux, pcEvalStep, stSub, hsub_val] at hq
                rcases List.mem_append.mp hq with h2 | h3
                · exact hacc2_deg q h2
                · rw [List.mem_singleton.mp h3]; exact hres_deg
        | lincomb a b i₁ i₂ f g =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs_val
            obtain ⟨⟨⟨⟨hi1, hi2⟩, hf_in⟩, hg_in⟩, hfg_deg⟩ := hs_val
            have hget1 : accPC.getD i₁ [] = accPC[i₁]'hi1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]
            have hget2 : accPC.getD i₂ [] = accPC[i₂]'hi2 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
            have hMw : (dedupMerge ((accPC[i₁]'hi1).erase f) ((accPC[i₂]'hi2).erase g)).length + 1 ≤ w := by
              dsimp only [C_new, dagResPCStepClause] at hC_new_w
              rwa [hget1, hget2, List.length_append, List.length_singleton] at hC_new_w
            dsimp only [C_new, dagResPCStepClause]
            rw [hget1] at hf_in ⊢
            rw [hget2] at hg_in ⊢
            let C₁ := accPC[i₁]'hi1
            let C₂ := accPC[i₂]'hi2
            let R₁ := C₁.erase f
            let R₂ := C₂.erase g
            let M := dedupMerge R₁ R₂
            obtain ⟨rem₁, hp_M1, hrem1_sub, hrem1_len⟩ :=
              submultiset_diff_of_count_le R₁ M fun x => by
                rw [count_dedupMerge]; exact le_max_left _ _
            obtain ⟨rem₂, hp_M2, hrem2_sub, hrem2_len⟩ :=
              submultiset_diff_of_count_le R₂ M fun x => by
                rw [count_dedupMerge]; exact le_max_right _ _
            have hM_deg : ∀ p ∈ M, polyDeg p ≤ d := fun p hp => by
              rcases mem_dedupMerge_iff.mp hp with h1 | h2
              · exact haccPC_deg C₁ (List.getElem_mem hi1) p (List.mem_of_mem_erase h1)
              · exact haccPC_deg C₂ (List.getElem_mem hi2) p (List.mem_of_mem_erase h2)
            have hC1_len : R₁.length + 1 = C₁.length := by
              dsimp only [R₁, C₁]; rw [List.length_erase_of_mem hf_in]
              have := List.length_pos_of_mem hf_in; omega
            have hC2_len : R₂.length + 1 = C₂.length := by
              dsimp only [R₂, C₂]; rw [List.length_erase_of_mem hg_in]
              have := List.length_pos_of_mem hg_in; omega
            have hMw' : M.length + 1 ≤ w := hMw
            obtain ⟨idx1_lt, idx1_eq⟩ := hmap i₁ hi1
            obtain ⟨idx2_lt, idx2_eq⟩ := hmap i₂ hi2
            have idx1_eq' : acc.getD (idxMap.getD i₁ 0) 0 = (C₁.map (pcToPcrHom F n)).prod := by
              rwa [hget1] at idx1_eq
            have idx2_eq' : acc.getD (idxMap.getD i₂ 0) 0 = (C₂.map (pcToPcrHom F n)).prod := by
              rwa [hget2] at idx2_eq
            let line1 := idxMap.getD i₁ 0
            let line2 := idxMap.getD i₂ 0
            let mult1 := a • (rem₁.map (pcToPcrHom F n)).prod
            let mulRes1 := pcEmitPolyMul (R := F) acc.length line1 mult1
            have hm1 := pcEmitPolyMul_spec (pcrAxioms F cnf) acc line1
              ((C₁.map (pcToPcrHom F n)).prod) mult1 idx1_lt idx1_eq'
            let acc1 := pcLinesAux (pcrAxioms F cnf) acc mulRes1.1
            have hacc1_deg : ∀ q ∈ acc1, polyDeg q ≤ w * d := fun q hq => by
              rcases hm1.2.2.2.2 q hq with h0 | hdeg_q
              · exact hacc_deg q h0
              · have h1 := polyDeg_resPCClause_prod_le C₁ (haccPC_deg C₁ (List.getElem_mem hi1))
                have h2 := le_trans (polyDeg_smul_le a _)
                  (polyDeg_resPCClause_prod_le rem₁ fun p hp => hM_deg p (hrem1_sub p hp))
                have hlen_sum : (C₁.length + rem₁.length) * d ≤ w * d :=
                  Nat.mul_le_mul_right d (by omega)
                rw [Nat.add_mul] at hlen_sum
                dsimp only [mult1] at hdeg_q
                omega
            have idx2_lt1 : line2 < acc1.length := lt_trans idx2_lt hm1.1
            have idx2_eq1 : acc1.getD line2 0 = (C₂.map (pcToPcrHom F n)).prod := by
              rw [hm1.2.2.1 line2 idx2_lt, idx2_eq']
            let mult2 := b • (rem₂.map (pcToPcrHom F n)).prod
            let mulRes2 := pcEmitPolyMul (R := F) acc1.length line2 mult2
            have hm2 := pcEmitPolyMul_spec (pcrAxioms F cnf) acc1 line2
              ((C₂.map (pcToPcrHom F n)).prod) mult2 idx2_lt1 idx2_eq1
            let acc2 := pcLinesAux (pcrAxioms F cnf) acc1 mulRes2.1
            have hacc2_deg : ∀ q ∈ acc2, polyDeg q ≤ w * d := fun q hq => by
              rcases hm2.2.2.2.2 q hq with h1 | hdeg_q
              · exact hacc1_deg q h1
              · have h1 := polyDeg_resPCClause_prod_le C₂ (haccPC_deg C₂ (List.getElem_mem hi2))
                have h2 := le_trans (polyDeg_smul_le b _)
                  (polyDeg_resPCClause_prod_le rem₂ fun p hp => hM_deg p (hrem2_sub p hp))
                have hlen_sum : (C₂.length + rem₂.length) * d ≤ w * d :=
                  Nat.mul_le_mul_right d (by omega)
                rw [Nat.add_mul] at hlen_sum
                dsimp only [mult2] at hdeg_q
                omega
            have h1_pres2 : acc2.getD mulRes1.2 0 =
                (a • pcToPcrHom F n f) * (M.map (pcToPcrHom F n)).prod := by
              rw [hm2.2.2.1 _ hm1.2.1, hm1.2.2.2.1]
              have hp_c1 : List.Perm C₁ (f :: R₁) := List.perm_cons_erase hf_in
              rw [prod_map_perm_eq (pcToPcrHom F n) hp_c1, prod_map_perm_eq (pcToPcrHom F n) hp_M1]
              simp only [mult1, List.map_cons, List.prod_cons, List.map_append, List.prod_append,
                MvPolynomial.smul_eq_C_mul]
              ring
            have h2_val : acc2.getD mulRes2.2 0 =
                (b • pcToPcrHom F n g) * (M.map (pcToPcrHom F n)).prod := by
              rw [hm2.2.2.2.1]
              have hp_c2 : List.Perm C₂ (g :: R₂) := List.perm_cons_erase hg_in
              rw [prod_map_perm_eq (pcToPcrHom F n) hp_c2, prod_map_perm_eq (pcToPcrHom F n) hp_M2]
              simp only [mult2, List.map_cons, List.prod_cons, List.map_append, List.prod_append,
                MvPolynomial.smul_eq_C_mul]
              ring
            let stSum : PCStep F (2 * n) := .lincomb 1 mulRes1.2 1 mulRes2.2
            let finP := ((M ++ [a • f + b • g]).map (pcToPcrHom F n)).prod
            have hsum_eq : (1 : F) • acc2.getD mulRes1.2 0 + (1 : F) • acc2.getD mulRes2.2 0 =
                finP := by
              rw [h1_pres2, h2_val]
              dsimp only [finP]
              rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
                map_add, map_smul, map_smul]
              simp only [one_smul]
              ring
            have hfin_deg : polyDeg finP ≤ w * d := by
              dsimp only [finP]
              refine le_trans (polyDeg_resPCClause_prod_le _ ?_)
                (Nat.mul_le_mul_right d (by simp only [List.length_append, List.length_singleton]; exact hMw'))
              intro p hp
              rcases List.mem_append.mp hp with hM | hs
              · exact hM_deg p hM
              · rw [List.mem_singleton.mp hs]; exact hfg_deg
            refine ⟨mulRes1.1 ++ mulRes2.1 ++ [stSum], acc2.length, ?_, fun k hk => ?_, ?_, ?_⟩
            · rw [pcLinesAux_append, pcLinesAux_append]
              change acc2.length < (pcLinesAux (pcrAxioms F cnf) acc2 [stSum]).length
              simp [pcLinesAux]
            · rw [pcLinesAux_append, pcLinesAux_append]
              change (pcLinesAux (pcrAxioms F cnf) acc2 [stSum]).getD k 0 = acc.getD k 0
              rw [pcLinesAux_getD_lt _ acc2 [stSum] k (lt_trans hk (lt_trans hm1.1 hm2.1)),
                hm2.2.2.1 k (lt_trans hk hm1.1), hm1.2.2.1 k hk]
            · rw [pcLinesAux_append, pcLinesAux_append]
              change (pcLinesAux (pcrAxioms F cnf) acc2 [stSum]).getD acc2.length 0 = finP
              simp only [pcLinesAux, pcEvalStep, stSum, hsum_eq]
              exact getD_append_self acc2 finP 0
            · intro q hq
              rw [pcLinesAux_append, pcLinesAux_append] at hq
              change q ∈ pcLinesAux (pcrAxioms F cnf) acc2 [stSum] at hq
              simp only [pcLinesAux, pcEvalStep, stSum, hsum_eq] at hq
              rcases List.mem_append.mp hq with h2 | h3
              · exact hacc2_deg q h2
              · rw [List.mem_singleton.mp h3]; exact hfin_deg
      obtain ⟨emit1, newIdx, he1_lt, he1_pres, he1_eq, he1_deg⟩ := hstep_sim
      let accPC1 := accPC ++ [C_new]
      let acc1 := pcLinesAux (pcrAxioms F cnf) acc emit1
      let idxMap1 := idxMap ++ [newIdx]
      have hlen1 : idxMap1.length = accPC1.length := by
        simp only [idxMap1, accPC1, List.length_append, List.length_singleton, hlen]
      have hmap1 : ∀ k : Nat, k < accPC1.length →
          idxMap1.getD k 0 < acc1.length ∧
          acc1.getD (idxMap1.getD k 0) 0 = ((accPC1.getD k []).map (pcToPcrHom F n)).prod := by
        intro k hk
        by_cases hlt : k < accPC.length
        · have hik : idxMap1.getD k 0 = idxMap.getD k 0 :=
            getD_append_left_lt idxMap [newIdx] (hlen ▸ hlt) 0
          obtain ⟨hk0, heq0⟩ := hmap k hlt
          refine ⟨by rw [hik]; exact lt_of_lt_of_le hk0 (by
            dsimp only [acc1]; rw [pcLinesAux_length_eq]; exact Nat.le_add_right _ _), ?_⟩
          rw [hik, he1_pres _ hk0, heq0, getD_append_left_lt accPC [C_new] hlt []]
        · have hkeq : k = accPC.length := by
            simp only [accPC1, List.length_append, List.length_singleton] at hk; omega
          subst hkeq
          have hik : idxMap1.getD accPC.length 0 = newIdx := by
            dsimp only [idxMap1]; rw [← hlen, getD_append_self]
          rw [hik, getD_append_self accPC C_new []]
          exact ⟨he1_lt, he1_eq⟩
      obtain ⟨emitTail, idxMap', hlen', hmap', hdeg'⟩ :=
        resPC_dag_to_pcr_aux hd cnf ss accPC1 acc1 idxMap1 hv.2
          (fun C hC => hall_w C (mem_dagResPCLinesAux_acc_local ss accPC1 C hC))
          hall_w haccPC1_deg hlen1 hmap1 he1_deg
      refine ⟨emit1 ++ emitTail, idxMap', ?_, ?_, ?_⟩
      · simpa only [dagResPCLinesAux] using hlen'
      · simpa only [dagResPCLinesAux, pcLinesAux_append] using hmap'
      · simpa only [pcLinesAux_append] using hdeg'

/-- **Repaired `[Field F]` `Lemma 4.1` (`DAGResPCProof` → `PCRProof`):**
over **any field `F`** and `1 ≤ d`, any `DAGResPCProof F d (cnfToResPC F cnf)` of width `π.width`
compiles constructively into a `PCRProof F cnf` of total degree `π'.deg ≤ π.width * d`
(`[KHANIKI22-E6]`). -/
theorem resPC_dag_to_pcr_field {F : Type} [Field F] {n d : Nat} (hd : 1 ≤ d) {cnf : CNF n}
    (π : DAGResPCProof F d (cnfToResPC F cnf)) :
    ∃ π' : PCRProof F cnf, π'.deg ≤ π.width * d := by
  obtain ⟨emit, idxMap', _, hmap', hdeg'⟩ :=
    resPC_dag_to_pcr_aux (F := F) (w := π.width) hd cnf π.steps [] [] [] π.valid
      (fun _ h => False.elim (by cases h))
      (fun C hC => length_le_resPCClausesWidth hC)
      (fun _ h => False.elim (by cases h))
      rfl (fun _ h => False.elim (Nat.not_lt_zero _ h))
      (fun _ h => False.elim (by cases h))
  let pcL := dagResPCLines π.steps
  have hpos : 0 < pcL.length := by
    dsimp only [pcL, dagResPCLines]
    rw [dagResPCLinesAux_length, List.length_nil, zero_add]
    exact π.one_le_size
  have hlast_lt : pcL.length - 1 < pcL.length := Nat.sub_lt hpos Nat.zero_lt_one
  have hlast_nil : pcL.getD (pcL.length - 1) [] = [] := by
    have hg := π.last_nil
    rw [List.getLast?_eq_getElem?] at hg
    change pcL[pcL.length - 1]? = some [] at hg
    rw [List.getD_eq_getElem?_getD, hg]; rfl
  obtain ⟨_, hi_eq⟩ := hmap' (pcL.length - 1) hlast_lt
  let lastIdx := idxMap'.getD (pcL.length - 1) 0
  have hget_one : (pcLinesAux (pcrAxioms F cnf) [] emit).getD lastIdx 0 = 1 := by
    dsimp only [pcL, dagResPCLines, lastIdx] at hlast_nil hi_eq ⊢
    rw [hlast_nil] at hi_eq
    simpa using hi_eq
  let outSteps := emit ++ [.lincomb 1 lastIdx 0 0]
  have hlines_out : pcLines (pcrAxioms F cnf) outSteps =
      pcLinesAux (pcrAxioms F cnf) [] emit ++ [1] := by
    dsimp only [pcLines, outSteps]
    rw [pcLinesAux_append]
    simp only [pcLinesAux, pcEvalStep, one_smul, zero_smul, add_zero, hget_one]
  refine ⟨⟨outSteps, by rw [hlines_out, List.getLast?_concat]⟩, ?_⟩
  dsimp only [PCProof.deg]
  rw [hlines_out]
  refine foldl_max_all_le_local _ (Nat.zero_le _) fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  rcases List.mem_append.mp hq with h0 | h1
  · exact hdeg' q h0
  · rw [List.mem_singleton.mp h1]; simp [polyDeg]

/-- **Repaired `[Field F]` `Lemma 4.1` (`TreeResPCProof` → `PCRProof`):**
any `TreeResPCProof F d (cnfToResPC F cnf)` (`1 ≤ d`) compiles into a `PCRProof F cnf` of
total degree `π'.deg ≤ t.width * d` (`[KHANIKI22-E6]`). -/
theorem resPC_tree_to_pcr_field {F : Type} [Field F] {n d : Nat} (hd : 1 ≤ d) {cnf : CNF n}
    (t : TreeResPCProof F d (cnfToResPC F cnf)) :
    ∃ π' : PCRProof F cnf, π'.deg ≤ t.width * d := by
  obtain ⟨_, hw_le⟩ := treeResPCToDAGResPC_size_width t
  obtain ⟨π', hdeg⟩ := resPC_dag_to_pcr_field hd (treeResPCToDAGResPC t)
  exact ⟨π', le_trans hdeg (Nat.mul_le_mul_right d hw_le)⟩

end RepairedFieldLemma41

/-! ## Section 3: Falsification of Unguarded `Lemma 4.1` over `ZMod 6` (`[KHANIKI22-E6]`) -/

section ZMod6Counterexample

-- Grow `curP` inside `[fixLit] ++ M ++ [curP]` by multiplying with literals in `todo`.
private theorem resPC_extendLitPerm_exists {R : Type} [CommRing R] {n d w : Nat}
    (axioms : List (ResPCClause R n)) (fixLit : MvPolynomial (Fin n) R) (M : ResPCClause R n) :
    ∀ (todo : Clause n) (initP : MvPolynomial (Fin n) R)
      (acc : List (ResPCClause R n)) (curIdx : Nat),
      curIdx < acc.length →
      List.Perm (acc.getD curIdx []) (fixLit :: M ++ [initP]) →
      polyDeg fixLit ≤ 1 → (∀ q ∈ M, polyDeg q ≤ 1) →
      polyDeg initP + todo.length ≤ d →
      M.length + 2 ≤ w →
      (∀ C ∈ acc, C.length ≤ w) →
      (∀ C ∈ acc, ∀ p ∈ C, polyDeg p ≤ d) →
      ∃ (emit : List (DAGResPCStep R n)) (outIdx : Nat),
        let out := dagResPCLinesAux acc emit
        dagResPCStepsValid axioms d acc emit = true ∧
        outIdx < out.length ∧
        (∀ k < acc.length, out.getD k [] = acc.getD k []) ∧
        List.Perm (out.getD outIdx []) (fixLit :: M ++ [initP * (todo.map (litPoly R)).prod]) ∧
        (∀ C ∈ out, C.length ≤ w) ∧
        (∀ C ∈ out, ∀ p ∈ C, polyDeg p ≤ d)
  | [], initP, acc, curIdx, hcur, hperm, _, _, _, _, hacc_w, hacc_deg => by
      simp only [List.map_nil, List.prod_nil, mul_one]
      exact ⟨[], curIdx, rfl, hcur, fun _ _ => rfl, hperm, hacc_w, hacc_deg⟩
  | u :: us, initP, acc, curIdx, hcur, hperm, hfix_deg, hM_deg, hdeg, hMw, hacc_w, hacc_deg => by
      by_cases hus : u.sign = false
      · have hlit : litPoly R u = MvPolynomial.X u.var := by simp [litPoly, hus]
        let stM : DAGResPCStep R n := .mulVar u.var curIdx initP
        have hin_init : initP ∈ acc.getD curIdx [] :=
          hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
        have hmul_deg : polyDeg (MvPolynomial.X u.var * initP) ≤ d := by
          refine le_trans (polyDeg_mul_le _ _) ?_
          have := polyDeg_X_le (R := R) u.var
          simp only [List.length_cons] at hdeg
          omega
        have hs_val : stM.isValid axioms d acc = true := by
          simp only [stM, DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hcur, hin_init⟩, hmul_deg⟩
        let nextP := MvPolynomial.X u.var * initP
        have hnext_deg_bd : polyDeg nextP ≤ 1 + polyDeg initP := by
          refine le_trans (polyDeg_mul_le _ _) ?_
          have := polyDeg_X_le (R := R) u.var
          omega
        let C1 := (acc.getD curIdx []).erase initP ++ [nextP]
        have hC1_perm : List.Perm C1 (fixLit :: M ++ [nextP]) := by
          dsimp only [C1]
          have h1 : List.Perm ((acc.getD curIdx []).erase initP) (fixLit :: M) := by
            have he := List.Perm.erase initP hperm
            have hcons : List.Perm (fixLit :: M ++ [initP]) (initP :: fixLit :: M) :=
              perm_snoc_cons (fixLit :: M) initP
            exact (he.trans (List.Perm.erase initP hcons)).trans (by simp)
          exact h1.append_right [nextP]
        have hC1_len : C1.length ≤ w := by rw [hC1_perm.length_eq]; simp; omega
        let acc1 := acc ++ [C1]
        have hnext_eq : initP * ((u :: us).map (litPoly R)).prod =
            nextP * (us.map (litPoly R)).prod := by
          rw [List.map_cons, List.prod_cons, hlit]; dsimp only [nextP]; ring
        have hdeg' : polyDeg nextP + us.length ≤ d := by
          simp only [List.length_cons] at hdeg; omega
        obtain ⟨emitRec, outIdx, hval_rec, hout_lt, hout_pres, hout_perm, hout_w, hout_deg⟩ :=
          resPC_extendLitPerm_exists axioms fixLit M us nextP acc1 acc.length (by simp [acc1])
            (by rw [getD_append_self]; exact hC1_perm)
            hfix_deg hM_deg hdeg' hMw
            (fun C hC => (List.mem_append.mp hC).elim (hacc_w C)
              (fun h1 => (List.mem_singleton.mp h1) ▸ hC1_len))
            (fun C hC p hp => by
              rcases List.mem_append.mp hC with h0 | h1
              · exact hacc_deg C h0 p hp
              · rw [List.mem_singleton.mp h1] at hp
                rcases List.mem_append.mp hp with hp0 | hp1
                · have hin_acc : acc.getD curIdx [] ∈ acc := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcur, Option.getD_some]
                    exact List.getElem_mem hcur
                  exact hacc_deg _ hin_acc p (List.mem_of_mem_erase hp0)
                · rw [List.mem_singleton.mp hp1]; exact hmul_deg)
        refine ⟨stM :: emitRec, outIdx, ?_, hout_lt, fun k hk => ?_, ?_, hout_w, hout_deg⟩
        · dsimp only [dagResPCStepsValid]; rw [hs_val, Bool.true_and]; exact hval_rec
        · change (dagResPCLinesAux acc1 emitRec).getD k [] = acc.getD k []
          rw [hout_pres k (by simp [acc1]; omega), getD_append_left_lt _ _ hk]
        · rw [hnext_eq]; exact hout_perm
      · have hut : u.sign = true := Bool.eq_true_of_not_eq_false hus
        have hlit : litPoly R u = 1 - MvPolynomial.X u.var := by simp [litPoly, hut]
        have hin_init : initP ∈ acc.getD curIdx [] :=
          hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
        let stM : DAGResPCStep R n := .mulVar u.var curIdx initP
        let xuP := MvPolynomial.X u.var * initP
        let C1 := (acc.getD curIdx []).erase initP ++ [xuP]
        have hxuP_deg : polyDeg xuP ≤ d := by
          refine le_trans (polyDeg_mul_le _ _) ?_
          have := polyDeg_X_le (R := R) u.var
          simp only [List.length_cons] at hdeg; omega
        have hm_val : stM.isValid axioms d acc = true := by
          simp only [stM, DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hcur, hin_init⟩, hxuP_deg⟩
        have hC1_perm : List.Perm C1 (fixLit :: M ++ [xuP]) := by
          have hcons : List.Perm (fixLit :: M ++ [initP]) (initP :: fixLit :: M) :=
            perm_snoc_cons (fixLit :: M) initP
          have h1 : List.Perm ((acc.getD curIdx []).erase initP) (fixLit :: M) :=
            ((List.Perm.erase initP hperm).trans (List.Perm.erase initP hcons)).trans (by simp)
          exact h1.append_right [xuP]
        have hC1_len : C1.length ≤ w := by rw [hC1_perm.length_eq]; simp; omega
        let acc1 := acc ++ [C1]
        let nextP := (1 - MvPolynomial.X u.var) * initP
        let stL : DAGResPCStep R n := .lincomb (-1) 1 acc.length curIdx xuP initP
        let C2 := dedupMerge (C1.erase xuP) ((acc.getD curIdx []).erase initP) ++ [nextP]
        have hC1_er_perm : List.Perm (C1.erase xuP) (fixLit :: M) := by
          have hcons : List.Perm (fixLit :: M ++ [xuP]) (xuP :: fixLit :: M) :=
            perm_snoc_cons (fixLit :: M) xuP
          exact ((List.Perm.erase xuP hC1_perm).trans (List.Perm.erase xuP hcons)).trans (by simp)
        have hC0_er_perm : List.Perm ((acc.getD curIdx []).erase initP) (fixLit :: M) := by
          have hcons : List.Perm (fixLit :: M ++ [initP]) (initP :: fixLit :: M) :=
            perm_snoc_cons (fixLit :: M) initP
          exact ((List.Perm.erase initP hperm).trans (List.Perm.erase initP hcons)).trans (by simp)
        have hC2_perm : List.Perm C2 (fixLit :: M ++ [nextP]) := by
          have hdm := perm_dedupMerge_of_perm hC1_er_perm hC0_er_perm
          rw [List.cons_append]; exact hdm.append_right [nextP]
        have hC2_len : C2.length ≤ w := by rw [hC2_perm.length_eq]; simp; omega
        have hnext_deg_bd : polyDeg nextP ≤ 1 + polyDeg initP := by
          dsimp only [nextP]
          refine le_trans (polyDeg_mul_le _ _) ?_
          have h1 := polyDeg_resPCLitPoly_le R ⟨u.var, true⟩
          have heq : (1 - MvPolynomial.X u.var : MvPolynomial (Fin n) R) = -(MvPolynomial.X u.var - 1) := by ring
          rw [heq, polyDeg_neg]
          simp only [resPCLitPoly, ↓reduceIte] at h1
          omega
        have hnext_deg : polyDeg nextP ≤ d := by simp only [List.length_cons] at hdeg; omega
        have hlin_val : (-1 : R) • xuP + (1 : R) • initP = nextP := by
          dsimp only [xuP, nextP]; simp only [neg_smul, one_smul]; ring
        have hl_val : stL.isValid axioms d acc1 = true := by
          simp only [stL, DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨by simp [acc1], by simp [acc1]; omega⟩, ?_⟩, ?_⟩, ?_⟩
          · rw [getD_append_self]; exact List.mem_append_right _ List.mem_cons_self
          · rw [getD_append_left_lt _ _ hcur]; exact hin_init
          · rw [hlin_val]; exact hnext_deg
        let acc2 := acc1 ++ [C2]
        have hacc2_eq : dagResPCLinesAux acc [stM, stL] = acc2 := by
          have hstL : dagResPCStepClause (acc ++ [C1]) stL = C2 := by
            dsimp only [dagResPCStepClause, stL]
            rw [getD_append_self, getD_append_left_lt _ _ hcur, hlin_val]
          dsimp only [dagResPCLinesAux]
          change acc1 ++ [dagResPCStepClause (acc ++ [C1]) stL] = acc1 ++ [C2]
          rw [hstL]
        have hin_acc : acc.getD curIdx [] ∈ acc := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcur, Option.getD_some]
          exact List.getElem_mem hcur
        have hacc2_w : ∀ C ∈ acc2, C.length ≤ w := fun C hC => by
          rcases List.mem_append.mp hC with h1 | h2
          · exact (List.mem_append.mp h1).elim (hacc_w C) (fun h => (List.mem_singleton.mp h) ▸ hC1_len)
          · rw [List.mem_singleton.mp h2]; exact hC2_len
        have hacc2_deg : ∀ C ∈ acc2, ∀ p ∈ C, polyDeg p ≤ d := fun C hC p hp => by
          rcases List.mem_append.mp hC with h1 | h2
          · rcases List.mem_append.mp h1 with h0 | h1'
            · exact hacc_deg C h0 p hp
            · rw [List.mem_singleton.mp h1'] at hp
              rcases List.mem_append.mp hp with hp0 | hp1
              · exact hacc_deg _ hin_acc p (List.mem_of_mem_erase hp0)
              · rw [List.mem_singleton.mp hp1]; exact hxuP_deg
          · rw [List.mem_singleton.mp h2] at hp
            rcases List.mem_append.mp hp with hp0 | hp1
            · rcases List.mem_cons.mp (hC2_perm.subset (List.mem_append_left _ hp0)) with rfl | hm
              · exact le_trans hfix_deg (by simp only [List.length_cons] at hdeg; omega)
              · rcases List.mem_append.mp hm with hm' | hm'
                · exact le_trans (hM_deg p hm') (by simp only [List.length_cons] at hdeg; omega)
                · rw [List.mem_singleton.mp hm']; exact hnext_deg
            · rw [List.mem_singleton.mp hp1]; exact hnext_deg
        have hnext_eq : initP * ((u :: us).map (litPoly R)).prod =
            nextP * (us.map (litPoly R)).prod := by
          rw [List.map_cons, List.prod_cons, hlit]; dsimp only [nextP]; ring
        have hdeg' : polyDeg nextP + us.length ≤ d := by
          simp only [List.length_cons] at hdeg; omega
        obtain ⟨emitRec, outIdx, hval_rec, hout_lt, hout_pres, hout_perm, hout_w, hout_deg⟩ :=
          resPC_extendLitPerm_exists axioms fixLit M us nextP acc2 acc1.length (by simp [acc2])
            (by rw [getD_append_self]; exact hC2_perm)
            hfix_deg hM_deg hdeg' hMw hacc2_w hacc2_deg
        refine ⟨[stM, stL] ++ emitRec, outIdx, ?_, ?_, fun k hk => ?_, ?_, ?_, ?_⟩
        · rw [dagResPCStepsValid_append]
          refine (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩
          · exact dagResPCStepsValid_two axioms d acc stM stL hm_val hl_val
          · rw [hacc2_eq]; exact hval_rec
        · rw [dagResPCLinesAux_append, hacc2_eq]; exact hout_lt
        · rw [dagResPCLinesAux_append, hacc2_eq, hout_pres k (by simp [acc2, acc1]; omega),
            getD_append_left_lt acc1 [C2] (by simp [acc1]; omega), getD_append_left_lt acc [C1] hk]
        · rw [hnext_eq, dagResPCLinesAux_append, hacc2_eq]; exact hout_perm
        · rw [dagResPCLinesAux_append, hacc2_eq]; exact hout_w
        · rw [dagResPCLinesAux_append, hacc2_eq]; exact hout_deg

private theorem polyDeg_litPoly_le_one {R : Type} [CommRing R] {n : Nat} (l : Lit n) :
    polyDeg (litPoly R l) ≤ 1 := by
  dsimp only [litPoly]
  split_ifs
  · have h := polyDeg_resPCLitPoly_le R ⟨l.var, true⟩
    have heq : (1 - MvPolynomial.X l.var : MvPolynomial (Fin n) R) = -(MvPolynomial.X l.var - 1) := by ring
    rw [heq, polyDeg_neg]; simpa [resPCLitPoly] using h
  · exact polyDeg_X_le l.var

private theorem polyDeg_litList_prod_le {R : Type} [CommRing R] {n : Nat} :
    ∀ ls : Clause n, polyDeg ((ls.map (litPoly R)).prod) ≤ ls.length
  | [] => by simp [polyDeg]
  | l :: ls => by
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have h1 := @polyDeg_litPoly_le_one R _ n l
      have h2 := polyDeg_litList_prod_le (R := R) ls
      exact le_trans (polyDeg_mul_le _ _) (by omega)

-- Fold remaining literals `todo` into `[clausePoly R (done ++ todo)]` inside width `w`.
private theorem resPC_clauseFold_exists {R : Type} [CommRing R] [Nontrivial R] {n d w : Nat}
    (hd : 1 ≤ d) (cnf : CNF n) :
    ∀ (todo done : Clause n) (acc : List (ResPCClause R n)) (curIdx : Nat),
      curIdx < acc.length →
      1 ≤ done.length → done.length + todo.length ≤ d →
      todo.length + 1 ≤ w → 2 ≤ w →
      List.Perm (acc.getD curIdx []) (todo.map (resPCLitPoly R) ++ [(done.map (litPoly R)).prod]) →
      (∀ C ∈ acc, C.length ≤ w) →
      (∀ C ∈ acc, ∀ p ∈ C, polyDeg p ≤ d) →
      ∃ (emit : List (DAGResPCStep R n)) (outIdx : Nat),
        let out := dagResPCLinesAux acc emit
        dagResPCStepsValid (cnfToResPC R cnf) d acc emit = true ∧
        outIdx < out.length ∧
        (∀ k < acc.length, out.getD k [] = acc.getD k []) ∧
        out.getD outIdx [] = [clausePoly R (done ++ todo)] ∧
        (∀ C ∈ out, C.length ≤ w) ∧
        (∀ C ∈ out, ∀ p ∈ C, polyDeg p ≤ d)
  | [], done, acc, curIdx, hcur, _, _, _, _, hperm, hacc_w, hacc_deg => by
      simp only [List.map_nil, List.nil_append, List.append_nil] at hperm ⊢
      exact ⟨[], curIdx, rfl, hcur, fun _ _ => rfl, List.perm_singleton.mp hperm, hacc_w, hacc_deg⟩
  | l :: rest, done, acc, curIdx, hcur, hdone1, hlen_d, hlen_w, hw2, hperm, hacc_w, hacc_deg => by
      let P := (done.map (litPoly R)).prod
      let M := rest.map (resPCLitPoly R)
      let resLit := resPCLitPoly R l
      let nextP := P * litPoly R l
      have hP_deg : polyDeg P ≤ done.length := polyDeg_litList_prod_le done
      have hM_deg : ∀ q ∈ M, polyDeg q ≤ 1 := fun q hq => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hq
        exact polyDeg_resPCLitPoly_le R u
      have hnext_deg : polyDeg nextP ≤ d := by
        dsimp only [nextP]
        have h1 := @polyDeg_litPoly_le_one R _ n l
        simp only [List.length_cons] at hlen_d
        exact le_trans (polyDeg_mul_le _ _) (by omega)
      have hMw : M.length + 2 ≤ w := by
        dsimp only [M]; rw [List.length_map]; simp only [List.length_cons] at hlen_w; exact hlen_w
      have hC0_perm : List.Perm (acc.getD curIdx []) (resLit :: M ++ [P]) := hperm
      have hin_P0 : P ∈ acc.getD curIdx [] :=
        hC0_perm.symm.subset (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
      have hin_acc : acc.getD curIdx [] ∈ acc := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcur, Option.getD_some]
        exact List.getElem_mem hcur
      have hA : ∃ (emitA : List (DAGResPCStep R n)) (idxA : Nat),
          let accA := dagResPCLinesAux acc emitA
          dagResPCStepsValid (cnfToResPC R cnf) d acc emitA = true ∧
          idxA < accA.length ∧
          (∀ k < acc.length, accA.getD k [] = acc.getD k []) ∧
          List.Perm (accA.getD idxA []) (resLit :: M ++ [nextP]) ∧
          (∀ C ∈ accA, C.length ≤ w) ∧
          (∀ C ∈ accA, ∀ p ∈ C, polyDeg p ≤ d) := by
        by_cases hls : l.sign = false
        · have hres_lit : resLit = MvPolynomial.X l.var := by simp [resLit, resPCLitPoly, hls]
          have hnext_eq : MvPolynomial.X l.var * P = nextP := by
            dsimp only [nextP, litPoly]; simp only [hls, Bool.false_eq_true, ↓reduceIte]; ring
          let stM : DAGResPCStep R n := .mulVar l.var curIdx P
          let C1 := (acc.getD curIdx []).erase P ++ [nextP]
          have hs_val : stM.isValid (cnfToResPC R cnf) d acc = true := by
            simp only [stM, DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨hcur, hin_P0⟩, by rw [hnext_eq]; exact hnext_deg⟩
          have hC1_perm : List.Perm C1 (resLit :: M ++ [nextP]) := by
            have hcons := perm_snoc_cons (resLit :: M) P
            have h1 : List.Perm ((acc.getD curIdx []).erase P) (resLit :: M) :=
              ((List.Perm.erase P hC0_perm).trans (List.Perm.erase P hcons)).trans (by simp)
            exact h1.append_right [nextP]
          have hC1_len : C1.length ≤ w := by rw [hC1_perm.length_eq]; simp; omega
          refine ⟨[stM], acc.length, by simp [dagResPCStepsValid, hs_val],
            by simp [dagResPCLinesAux], fun k hk => ?_, ?_, fun C hC => ?_, ?_⟩
          · simp only [dagResPCLinesAux, dagResPCStepClause, stM, hnext_eq]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk,
              ← List.getD_eq_getElem?_getD]
          · simp only [dagResPCLinesAux, dagResPCStepClause, stM, hnext_eq]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            exact hC1_perm
          · simp only [dagResPCLinesAux, dagResPCStepClause, stM, hnext_eq] at hC
            exact (List.mem_append.mp hC).elim (hacc_w C) (fun h => (List.mem_singleton.mp h) ▸ hC1_len)
          · exact dagResPCLines_deg_le (axioms := cnfToResPC R cnf) (d := d) [stM] acc
              hacc_deg (by simp [dagResPCStepsValid, hs_val])
        · have hlt : l.sign = true := Bool.eq_true_of_not_eq_false hls
          have hlit_t : litPoly R l = 1 - MvPolynomial.X l.var := by simp [litPoly, hlt]
          let stM : DAGResPCStep R n := .mulVar l.var curIdx P
          let xuP := MvPolynomial.X l.var * P
          have hxuP_deg : polyDeg xuP ≤ d := by
            refine le_trans (polyDeg_mul_le _ _) ?_
            have := polyDeg_X_le (R := R) l.var
            simp only [List.length_cons] at hlen_d; omega
          let C1 := (acc.getD curIdx []).erase P ++ [xuP]
          have hm_val : stM.isValid (cnfToResPC R cnf) d acc = true := by
            simp only [stM, DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨hcur, hin_P0⟩, hxuP_deg⟩
          have hC1_perm : List.Perm C1 (resLit :: M ++ [xuP]) := by
            have hcons := perm_snoc_cons (resLit :: M) P
            have h1 : List.Perm ((acc.getD curIdx []).erase P) (resLit :: M) :=
              ((List.Perm.erase P hC0_perm).trans (List.Perm.erase P hcons)).trans (by simp)
            exact h1.append_right [xuP]
          have hC1_len : C1.length ≤ w := by rw [hC1_perm.length_eq]; simp; omega
          let acc1 := acc ++ [C1]
          let stL : DAGResPCStep R n := .lincomb (-1) 1 acc.length curIdx xuP P
          have hlin_val : (-1 : R) • xuP + (1 : R) • P = nextP := by
            dsimp only [xuP, nextP]; rw [hlit_t]; simp only [neg_smul, one_smul]; ring
          let C2 := dedupMerge (C1.erase xuP) ((acc.getD curIdx []).erase P) ++ [nextP]
          have hC2_perm : List.Perm C2 (resLit :: M ++ [nextP]) := by
            have h1 : List.Perm (C1.erase xuP) (resLit :: M) :=
              ((List.Perm.erase xuP hC1_perm).trans
                (List.Perm.erase xuP (perm_snoc_cons (resLit :: M) xuP))).trans (by simp)
            have h0 : List.Perm ((acc.getD curIdx []).erase P) (resLit :: M) :=
              ((List.Perm.erase P hC0_perm).trans
                (List.Perm.erase P (perm_snoc_cons (resLit :: M) P))).trans (by simp)
            exact (perm_dedupMerge_of_perm h1 h0).append_right [nextP]
          have hC2_len : C2.length ≤ w := by rw [hC2_perm.length_eq]; simp; omega
          have hl_val : stL.isValid (cnfToResPC R cnf) d acc1 = true := by
            simp only [stL, DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨⟨⟨by simp [acc1], by simp [acc1]; omega⟩, ?_⟩, ?_⟩, by rw [hlin_val]; exact hnext_deg⟩
            · rw [getD_append_self]; exact List.mem_append_right _ List.mem_cons_self
            · rw [getD_append_left_lt _ _ hcur]; exact hin_P0
          have haccA_eq : dagResPCLinesAux acc [stM, stL] = acc1 ++ [C2] := by
            have hstL : dagResPCStepClause (acc ++ [C1]) stL = C2 := by
              dsimp only [dagResPCStepClause, stL]
              rw [getD_append_self, getD_append_left_lt _ _ hcur, hlin_val]
            dsimp only [dagResPCLinesAux]
            change acc1 ++ [dagResPCStepClause (acc ++ [C1]) stL] = acc1 ++ [C2]
            rw [hstL]
          have hA_steps_val : dagResPCStepsValid (cnfToResPC R cnf) d acc [stM, stL] = true :=
            dagResPCStepsValid_two (cnfToResPC R cnf) d acc stM stL hm_val hl_val
          refine ⟨[stM, stL], acc1.length, hA_steps_val, by rw [haccA_eq]; simp, fun k hk => ?_, ?_,
            fun C hC => ?_, ?_⟩
          · rw [haccA_eq, getD_append_left_lt acc1 [C2] (by simp [acc1]; omega),
              getD_append_left_lt acc [C1] hk]
          · rw [haccA_eq, getD_append_self]
            exact hC2_perm
          · rw [haccA_eq] at hC
            rcases List.mem_append.mp hC with h1 | h2
            · exact (List.mem_append.mp h1).elim (hacc_w C) (fun h => (List.mem_singleton.mp h) ▸ hC1_len)
            · rw [List.mem_singleton.mp h2]; exact hC2_len
          · exact dagResPCLines_deg_le (axioms := cnfToResPC R cnf) (d := d) [stM, stL] acc
              hacc_deg hA_steps_val
      obtain ⟨emitA, idxA, hA_val, hA_lt, hA_pres, hA_perm, hA_w, hA_deg⟩ := hA
      let accA := dagResPCLinesAux acc emitA
      let flipLit : MvPolynomial (Fin n) R := if l.sign then MvPolynomial.X l.var else MvPolynomial.X l.var - 1
      have hflip_deg : polyDeg flipLit ≤ 1 := by
        dsimp only [flipLit]; split_ifs
        · exact polyDeg_X_le _
        · simpa [resPCLitPoly] using polyDeg_resPCLitPoly_le R ⟨l.var, true⟩
      have hB_init : ∃ (emitB0 : List (DAGResPCStep R n)) (idxB0 : Nat),
          let accB0 := dagResPCLinesAux accA emitB0
          dagResPCStepsValid (cnfToResPC R cnf) d accA emitB0 = true ∧
          idxB0 < accB0.length ∧
          (∀ k < accA.length, accB0.getD k [] = accA.getD k []) ∧
          List.Perm (accB0.getD idxB0 []) (flipLit :: M ++ [litPoly R l]) ∧
          (∀ C ∈ accB0, C.length ≤ w) ∧
          (∀ C ∈ accB0, ∀ p ∈ C, polyDeg p ≤ d) := by
        let stAx : DAGResPCStep R n := .boolAx l.var
        let C_ax : ResPCClause R n := [MvPolynomial.X l.var, MvPolynomial.X l.var - 1]
        let stWk : DAGResPCStep R n := .weaken accA.length M
        let C_wk : ResPCClause R n := C_ax ++ M
        have hax_val : stAx.isValid (cnfToResPC R cnf) d accA = true := decide_eq_true hd
        have hwk_val : stWk.isValid (cnfToResPC R cnf) d (accA ++ [C_ax]) = true := by
          simp only [stWk, DAGResPCStep.isValid, Bool.and_eq_true, List.all_eq_true,
            decide_eq_true_eq]
          exact ⟨by simp, fun q hq => le_trans (hM_deg q hq) hd⟩
        have hC_wk_len : C_wk.length ≤ w := by simp [C_wk, C_ax]; omega
        by_cases hls : l.sign = false
        · have hflip_eq : flipLit = MvPolynomial.X l.var - 1 := by simp [flipLit, hls]
          have hlit_eq : litPoly R l = MvPolynomial.X l.var := by simp [litPoly, hls]
          have hperm_wk : List.Perm C_wk (flipLit :: M ++ [litPoly R l]) := by
            rw [hflip_eq, hlit_eq]
            have hsw : List.Perm C_wk ([MvPolynomial.X l.var - 1, MvPolynomial.X l.var] ++ M) :=
              (List.Perm.swap _ _ _).append_right M
            have hsp : List.Perm ([MvPolynomial.X l.var - 1, MvPolynomial.X l.var] ++ M)
                ((MvPolynomial.X l.var - 1) :: (M ++ [MvPolynomial.X l.var])) :=
              List.Perm.cons _ (perm_snoc_cons M (MvPolynomial.X l.var)).symm
            exact hsw.trans hsp
          have haccWk : dagResPCLinesAux accA [stAx, stWk] = accA ++ [C_ax] ++ [C_wk] := by
            have hstWk : dagResPCStepClause (accA ++ [C_ax]) stWk = C_wk := by
              change (accA ++ [C_ax]).getD accA.length [] ++ M = C_wk
              rw [getD_append_self]
            dsimp only [dagResPCLinesAux]
            change (accA ++ [C_ax]) ++ [dagResPCStepClause (accA ++ [C_ax]) stWk] =
              accA ++ [C_ax] ++ [C_wk]
            rw [hstWk]
          have hB0_steps_val : dagResPCStepsValid (cnfToResPC R cnf) d accA [stAx, stWk] = true :=
            dagResPCStepsValid_two (cnfToResPC R cnf) d accA stAx stWk hax_val hwk_val
          refine ⟨[stAx, stWk], accA.length + 1, hB0_steps_val, by rw [haccWk]; simp, fun k hk => ?_,
            ?_, fun C hC => ?_, ?_⟩
          · rw [haccWk, getD_append_left_lt _ [C_wk] (by simp; omega), getD_append_left_lt _ [C_ax] hk]
          · rw [haccWk, show accA.length + 1 = (accA ++ [C_ax]).length by simp, getD_append_self]
            exact hperm_wk
          · rw [haccWk] at hC
            rcases List.mem_append.mp hC with h1 | h2
            · exact (List.mem_append.mp h1).elim (hA_w C)
                (fun h => (List.mem_singleton.mp h) ▸ by simp [C_ax]; exact hw2)
            · rw [List.mem_singleton.mp h2]; exact hC_wk_len
          · exact dagResPCLines_deg_le (axioms := cnfToResPC R cnf) (d := d) [stAx, stWk] accA
              hA_deg hB0_steps_val
        · have hut : l.sign = true := Bool.eq_true_of_not_eq_false hls
          have hflip_eq : flipLit = MvPolynomial.X l.var := by simp [flipLit, hut]
          have hlit_eq : litPoly R l = 1 - MvPolynomial.X l.var := by simp [litPoly, hut]
          let stZ : DAGResPCStep R n := .zeroAx
          let stL : DAGResPCStep R n := .lincomb (-1) 0 (accA.length + 1) (accA.length + 2)
            (MvPolynomial.X l.var - 1) 0
          have hz_val : stZ.isValid (cnfToResPC R cnf) d (accA ++ [C_ax] ++ [C_wk]) = true := rfl
          have hlin_val : (-1 : R) • (MvPolynomial.X l.var - 1) + (0 : R) • (0 : MvPolynomial (Fin n) R) =
              litPoly R l := by rw [hlit_eq]; simp only [neg_smul, one_smul, zero_smul, add_zero]; ring
          let accB0' := accA ++ [C_ax] ++ [C_wk] ++ [[0]]
          have hget_wk : accB0'.getD (accA.length + 1) [] = C_wk := by
            dsimp only [accB0']
            rw [getD_append_left_lt (accA ++ [C_ax] ++ [C_wk]) [[0]] (by simp),
              show accA.length + 1 = (accA ++ [C_ax]).length by simp, getD_append_self]
          have hget_z : accB0'.getD (accA.length + 2) [] = [0] := by
            dsimp only [accB0']
            rw [show accA.length + 2 = (accA ++ [C_ax] ++ [C_wk]).length by simp, getD_append_self]
          have hl_val : stL.isValid (cnfToResPC R cnf) d accB0' = true := by
            simp only [stL, DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨⟨⟨by simp [accB0'], by simp [accB0']⟩, ?_⟩, ?_⟩, ?_⟩
            · rw [hget_wk]; simp [C_wk, C_ax]
            · rw [hget_z]; simp
            · rw [hlin_val]; exact le_trans (@polyDeg_litPoly_le_one R _ n l) hd
          let C_neg := dedupMerge (C_wk.erase (MvPolynomial.X l.var - 1)) ([0].erase 0) ++ [litPoly R l]
          have hC_neg_perm : List.Perm C_neg (flipLit :: M ++ [litPoly R l]) := by
            dsimp only [C_neg, C_wk, C_ax]
            have hne : (MvPolynomial.X l.var : MvPolynomial (Fin n) R) ≠ MvPolynomial.X l.var - 1 := by
              intro h; have := congrArg (MvPolynomial.eval 0) h; simp at this
            have hbeq : ((MvPolynomial.X l.var : MvPolynomial (Fin n) R) == MvPolynomial.X l.var - 1) =
                false := beq_false_of_ne hne
            have her : ([MvPolynomial.X l.var, MvPolynomial.X l.var - 1] ++ M).erase
                (MvPolynomial.X l.var - 1) = MvPolynomial.X l.var :: M := by
              simp only [List.cons_append, List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte,
                beq_self_eq_true, List.nil_append]
            simp only [List.erase_cons_head, dedupMerge_nil_right]
            rw [her, hflip_eq]
          have hC_neg_len : C_neg.length ≤ w := by rw [hC_neg_perm.length_eq]; simp; omega
          have hstep1 : dagResPCStepClause accA stAx = C_ax := rfl
          have hstep2 : dagResPCStepClause (accA ++ [C_ax]) stWk = C_wk := by
            change (accA ++ [C_ax]).getD accA.length [] ++ M = C_wk
            rw [getD_append_self]
          have hstep3 : dagResPCStepClause (accA ++ [C_ax] ++ [C_wk]) stZ = [0] := rfl
          have haccB0_eq : dagResPCLinesAux accA [stAx, stWk, stZ, stL] = accB0' ++ [C_neg] := by
            dsimp only [dagResPCLinesAux]
            rw [hstep1, hstep2, hstep3]
            change accB0' ++ [dedupMerge ((accB0'.getD (accA.length + 1) []).erase (MvPolynomial.X l.var - 1))
              ((accB0'.getD (accA.length + 2) []).erase 0) ++ [(-1 : R) • (MvPolynomial.X l.var - 1) + (0 : R) • 0]] =
              accB0' ++ [C_neg]
            rw [hget_wk, hget_z, hlin_val]
          have hB0_valid_steps : dagResPCStepsValid (cnfToResPC R cnf) d accA [stAx, stWk, stZ, stL] = true := by
            rw [dagResPCStepsValid, hax_val, Bool.true_and, hstep1]
            exact dagResPCStepsValid_three (cnfToResPC R cnf) d (accA ++ [C_ax]) stWk stZ stL
              hwk_val (by rw [hstep2]; exact hz_val) (by rw [hstep2, hstep3]; exact hl_val)
          refine ⟨[stAx, stWk, stZ, stL], accA.length + 3, hB0_valid_steps,
            by rw [haccB0_eq]; simp [accB0'], fun k hk => ?_, ?_, fun C hC => ?_, ?_⟩
          · rw [haccB0_eq, getD_append_left_lt _ [C_neg] (by simp [accB0']; omega),
              getD_append_left_lt _ [[0]] (by simp; omega), getD_append_left_lt _ [C_wk] (by simp; omega),
              getD_append_left_lt accA [C_ax] hk]
          · rw [haccB0_eq, show accA.length + 3 = accB0'.length by simp [accB0'], getD_append_self]
            exact hC_neg_perm
          · rw [haccB0_eq] at hC
            rcases List.mem_append.mp hC with h3 | h4
            · rcases List.mem_append.mp h3 with h2 | hz
              · rcases List.mem_append.mp h2 with h1 | hwk
                · exact (List.mem_append.mp h1).elim (hA_w C)
                    (fun h => (List.mem_singleton.mp h) ▸ by simp [C_ax]; exact hw2)
                · rw [List.mem_singleton.mp hwk]; exact hC_wk_len
              · rw [List.mem_singleton.mp hz]; simp; omega
            · rw [List.mem_singleton.mp h4]; exact hC_neg_len
          · exact dagResPCLines_deg_le (axioms := cnfToResPC R cnf) (d := d)
              [stAx, stWk, stZ, stL] accA hA_deg hB0_valid_steps
      obtain ⟨emitB0, idxB0, hB0_val, hB0_lt, hB0_pres, hB0_perm, hB0_w, hB0_deg⟩ := hB_init
      let accB0 := dagResPCLinesAux accA emitB0
      have hdeg_ext : polyDeg (litPoly R l) + done.length ≤ d := by
        have := @polyDeg_litPoly_le_one R _ n l
        simp only [List.length_cons] at hlen_d; omega
      obtain ⟨emitB1, idxB1, hB1_val, hB1_lt, hB1_pres, hB1_perm, hB1_w, hB1_deg⟩ :=
        resPC_extendLitPerm_exists (cnfToResPC R cnf) flipLit M done (litPoly R l) accB0 idxB0
          hB0_lt hB0_perm hflip_deg hM_deg hdeg_ext hMw hB0_w hB0_deg
      let accB1 := dagResPCLinesAux accB0 emitB1
      have hidxA_ltB1 : idxA < accB1.length := by
        dsimp only [accB1, accB0, accA]
        rw [dagResPCLinesAux_length, dagResPCLinesAux_length]
        omega
      have hidxA_permB1 : List.Perm (accB1.getD idxA []) (resLit :: M ++ [nextP]) := by
        rw [hB1_pres idxA (by dsimp only [accB0, accA]; rw [dagResPCLinesAux_length]; omega),
          hB0_pres idxA hA_lt]
        exact hA_perm
      have hidxB1_perm : List.Perm (accB1.getD idxB1 []) (flipLit :: M ++ [nextP]) := by
        have heq : litPoly R l * (done.map (litPoly R)).prod = nextP := by
          dsimp only [nextP, P]; ring
        rwa [heq] at hB1_perm
      let aC : R := if l.sign then -1 else 1
      let bC : R := if l.sign then 1 else -1
      have h_one : aC • resLit + bC • flipLit = 1 := by
        dsimp only [aC, bC, resLit, flipLit, resPCLitPoly]
        cases l.sign <;> simp
      let stC : DAGResPCStep R n := .lincomb aC bC idxA idxB1 resLit flipLit
      let C_comb := dedupMerge ((accB1.getD idxA []).erase resLit)
        ((accB1.getD idxB1 []).erase flipLit) ++ [1]
      have hC_comb_perm : List.Perm C_comb ((M ++ [nextP]) ++ [1]) := by
        have h1 : List.Perm ((accB1.getD idxA []).erase resLit) (M ++ [nextP]) :=
          (List.Perm.erase resLit hidxA_permB1).trans (by simp)
        have h2 : List.Perm ((accB1.getD idxB1 []).erase flipLit) (M ++ [nextP]) :=
          (List.Perm.erase flipLit hidxB1_perm).trans (by simp)
        exact (perm_dedupMerge_of_perm h1 h2).append_right [1]
      have hC_comb_len : C_comb.length ≤ w := by
        rw [hC_comb_perm.length_eq]; simp; exact hMw
      let accC := accB1 ++ [C_comb]
      let stS : DAGResPCStep R n := .simplify accB1.length 1
      let C_fin := C_comb.erase 1
      have hC_fin_perm : List.Perm C_fin (M ++ [nextP]) := by
        have hcons := perm_snoc_cons (M ++ [nextP]) 1
        exact ((List.Perm.erase 1 hC_comb_perm).trans (List.Perm.erase 1 hcons)).trans (by simp)
      have hC_fin_len : C_fin.length ≤ w := by
        rw [hC_fin_perm.length_eq]; simp; omega
      have hC_val : stC.isValid (cnfToResPC R cnf) d accB1 = true := by
        simp only [stC, DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨hidxA_ltB1, hB1_lt⟩,
          hidxA_permB1.symm.subset List.mem_cons_self⟩,
          hidxB1_perm.symm.subset List.mem_cons_self⟩, by rw [h_one]; simp [polyDeg]⟩
      have hS_val : stS.isValid (cnfToResPC R cnf) d accC = true := by
        simp only [stS, DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨by simp [accC], one_ne_zero⟩, ?_⟩
        rw [getD_append_self, show (MvPolynomial.C (1 : R) : MvPolynomial (Fin n) R) = 1 from map_one _]
        exact List.mem_append_right _ List.mem_cons_self
      let accS := accC ++ [C_fin]
      have haccCS_eq : dagResPCLinesAux accB1 [stC, stS] = accS := by
        simp only [dagResPCLinesAux, dagResPCStepClause, stC, stS]
        have h1 : C_comb = dedupMerge ((accB1.getD idxA []).erase resLit)
            ((accB1.getD idxB1 []).erase flipLit) ++ [aC • resLit + bC • flipLit] := by
          rw [h_one]
        rw [← h1, getD_append_self]; rfl
      have haccS_w : ∀ C ∈ accS, C.length ≤ w := fun C hC =>
        (List.mem_append.mp hC).elim (fun h => (List.mem_append.mp h).elim (hB1_w C)
          (fun h1 => (List.mem_singleton.mp h1) ▸ hC_comb_len))
          (fun h => (List.mem_singleton.mp h) ▸ hC_fin_len)
      have hCS_val : dagResPCStepsValid (cnfToResPC R cnf) d accB1 [stC, stS] = true :=
        dagResPCStepsValid_two (cnfToResPC R cnf) d accB1 stC stS hC_val
          (by
            rw [show dagResPCStepClause accB1 stC = C_comb by dsimp only [dagResPCStepClause, stC, C_comb]; rw [h_one]]
            exact hS_val)
      have haccS_deg : ∀ C ∈ accS, ∀ p ∈ C, polyDeg p ≤ d := by
        have hdS := dagResPCLines_deg_le (axioms := cnfToResPC R cnf) (d := d) [stC, stS] accB1
          hB1_deg hCS_val
        simpa [haccCS_eq] using hdS
      have hlen_d' : (done ++ [l]).length + rest.length ≤ d := by
        have hdl : (done ++ [l]).length = done.length + 1 := by simp
        rw [List.length_cons] at hlen_d; omega
      have hlen_w' : rest.length + 1 ≤ w := by
        simp only [List.length_cons] at hlen_w; omega
      have hfin_perm' : List.Perm (accS.getD accC.length [])
          (rest.map (resPCLitPoly R) ++ [((done ++ [l]).map (litPoly R)).prod]) := by
        have heq_p : ((done ++ [l]).map (litPoly R)).prod = nextP := by
          dsimp only [nextP, P]; simp [List.map_append, List.prod_append]
        rw [heq_p, getD_append_self]
        exact hC_fin_perm
      obtain ⟨emitRec, outIdx, hrec_val, hout_lt, hout_pres, hout_eq, hout_w, hout_deg⟩ :=
        resPC_clauseFold_exists hd cnf rest (done ++ [l]) accS accC.length (by simp [accS])
          (by simp) hlen_d' hlen_w' hw2 hfin_perm' haccS_w haccS_deg
      have hAllLines : dagResPCLinesAux acc (emitA ++ emitB0 ++ emitB1 ++ [stC, stS] ++ emitRec) =
          dagResPCLinesAux accS emitRec := by
        rw [dagResPCLinesAux_append, dagResPCLinesAux_append, dagResPCLinesAux_append,
          dagResPCLinesAux_append]
        exact congrArg (fun x => dagResPCLinesAux x emitRec) haccCS_eq
      have hAB0_val : dagResPCStepsValid (cnfToResPC R cnf) d acc (emitA ++ emitB0) = true := by
        rw [dagResPCStepsValid_append]
        exact (Bool.and_eq_true _ _).mpr ⟨hA_val, hB0_val⟩
      have hAB1_val : dagResPCStepsValid (cnfToResPC R cnf) d acc (emitA ++ emitB0 ++ emitB1) = true := by
        rw [dagResPCStepsValid_append]
        exact (Bool.and_eq_true _ _).mpr ⟨hAB0_val, by rw [dagResPCLinesAux_append]; exact hB1_val⟩
      have hACS_val : dagResPCStepsValid (cnfToResPC R cnf) d acc
          (emitA ++ emitB0 ++ emitB1 ++ [stC, stS]) = true := by
        rw [dagResPCStepsValid_append]
        exact (Bool.and_eq_true _ _).mpr ⟨hAB1_val, by
          rw [dagResPCLinesAux_append, dagResPCLinesAux_append]; exact hCS_val⟩
      refine ⟨emitA ++ emitB0 ++ emitB1 ++ [stC, stS] ++ emitRec, outIdx, ?_, ?_, fun k hk => ?_,
        ?_, ?_, ?_⟩
      · rw [dagResPCStepsValid_append]
        refine (Bool.and_eq_true _ _).mpr ⟨hACS_val, ?_⟩
        rw [dagResPCLinesAux_append, dagResPCLinesAux_append, dagResPCLinesAux_append, haccCS_eq]
        exact hrec_val
      · rw [hAllLines]; exact hout_lt
      · rw [hAllLines, hout_pres k (by
          simp [accS, accC]; dsimp only [accB1, accB0, accA]
          rw [dagResPCLinesAux_length, dagResPCLinesAux_length, dagResPCLinesAux_length]; omega)]
        rw [getD_append_left_lt accC [C_fin] (by
          simp [accC]; dsimp only [accB1, accB0, accA]
          rw [dagResPCLinesAux_length, dagResPCLinesAux_length, dagResPCLinesAux_length]; omega),
          getD_append_left_lt accB1 [C_comb] (by
          dsimp only [accB1, accB0, accA]
          rw [dagResPCLinesAux_length, dagResPCLinesAux_length, dagResPCLinesAux_length]; omega),
          hB1_pres k (by dsimp only [accB0, accA]; rw [dagResPCLinesAux_length, dagResPCLinesAux_length]; omega),
          hB0_pres k (by dsimp only [accA]; rw [dagResPCLinesAux_length]; omega)]
        exact hA_pres k hk
      · rw [hAllLines, hout_eq]; simp
      · rw [hAllLines]; exact hout_w
      · rw [hAllLines]; exact hout_deg

-- Convert any nonempty CNF clause `c ∈ cnf` (`c.length ≤ d`) into `[clausePoly R c]` within width `max 2 c.length`.
private theorem resPC_clauseToSinglePoly {R : Type} [CommRing R] [Nontrivial R] {n d w : Nat}
    (hd : 1 ≤ d) (cnf : CNF n) (c : Clause n) (hc_mem : c ∈ cnf)
    (hc1 : 1 ≤ c.length) (hcd : c.length ≤ d) (hcw : c.length ≤ w) (hw2 : 2 ≤ w) :
    ∀ (acc : List (ResPCClause R n)),
      (∀ C ∈ acc, C.length ≤ w) →
      (∀ C ∈ acc, ∀ p ∈ C, polyDeg p ≤ d) →
      ∃ (emit : List (DAGResPCStep R n)) (outIdx : Nat),
        let out := dagResPCLinesAux acc emit
        dagResPCStepsValid (cnfToResPC R cnf) d acc emit = true ∧
        outIdx < out.length ∧
        (∀ k < acc.length, out.getD k [] = acc.getD k []) ∧
        out.getD outIdx [] = [clausePoly R c] ∧
        (∀ C ∈ out, C.length ≤ w) ∧
        (∀ C ∈ out, ∀ p ∈ C, polyDeg p ≤ d) := by
  intro acc hacc_w hacc_deg
  cases c with
  | nil => simp at hc1
  | cons l₀ ls =>
      let C₀ := cnfClauseToResPC R (l₀ :: ls)
      let stAx : DAGResPCStep R n := .axiomClause C₀
      have hax_val : stAx.isValid (cnfToResPC R cnf) d acc = true := by
        simp only [stAx, DAGResPCStep.isValid, Bool.and_eq_true, List.all_eq_true,
          decide_eq_true_eq]
        exact ⟨List.mem_map.mpr ⟨l₀ :: ls, hc_mem, rfl⟩,
          fun p hp => le_trans (polyDeg_mem_cnfClauseToResPC_le R (l₀ :: ls) hp) hd⟩
      have hC₀_len : C₀.length ≤ w := by simp only [C₀, cnfClauseToResPC, List.length_map]; exact hcw
      have h0_prep : ∃ (emit0 : List (DAGResPCStep R n)) (idx0 : Nat),
          let acc0 := dagResPCLinesAux acc emit0
          dagResPCStepsValid (cnfToResPC R cnf) d acc emit0 = true ∧
          idx0 < acc0.length ∧
          (∀ k < acc.length, acc0.getD k [] = acc.getD k []) ∧
          List.Perm (acc0.getD idx0 []) (ls.map (resPCLitPoly R) ++ [([l₀].map (litPoly R)).prod]) ∧
          (∀ C ∈ acc0, C.length ≤ w) ∧
          (∀ C ∈ acc0, ∀ p ∈ C, polyDeg p ≤ d) := by
        by_cases hsign : l₀.sign = false
        · have hlt : litPoly R l₀ = resPCLitPoly R l₀ := by simp [litPoly, resPCLitPoly, hsign]
          refine ⟨[stAx], acc.length, by simp [dagResPCStepsValid, hax_val],
            by simp [dagResPCLinesAux], fun k hk => ?_, ?_, fun C hC => ?_, ?_⟩
          · simp only [dagResPCLinesAux, dagResPCStepClause, stAx]
            exact getD_append_left_lt acc [C₀] hk []
          · have h_prod : ([l₀].map (litPoly R)).prod = resPCLitPoly R l₀ := by simp [hlt]
            rw [h_prod]
            simp only [dagResPCLinesAux, dagResPCStepClause, stAx, C₀, cnfClauseToResPC, List.map_cons]
            rw [getD_append_self]
            exact (perm_snoc_cons (ls.map (resPCLitPoly R)) (resPCLitPoly R l₀)).symm
          · simp only [dagResPCLinesAux, dagResPCStepClause, stAx] at hC
            exact (List.mem_append.mp hC).elim (hacc_w C) (fun h => (List.mem_singleton.mp h) ▸ hC₀_len)
          · exact dagResPCLines_deg_le (axioms := cnfToResPC R cnf) (d := d) [stAx] acc hacc_deg
              (by simp [dagResPCStepsValid, hax_val])
        · have hut : l₀.sign = true := Bool.eq_true_of_not_eq_false hsign
          let stZ : DAGResPCStep R n := .zeroAx
          let stL : DAGResPCStep R n := .lincomb (-1) 0 acc.length (acc.length + 1)
            (resPCLitPoly R l₀) 0
          have hz_val : stZ.isValid (cnfToResPC R cnf) d (acc ++ [C₀]) = true := rfl
          have hlin_val : (-1 : R) • resPCLitPoly R l₀ + (0 : R) • (0 : MvPolynomial (Fin n) R) =
              litPoly R l₀ := by
            simp only [resPCLitPoly, litPoly, hut, ↓reduceIte, neg_smul, one_smul, zero_smul, add_zero]
            ring
          have hget_c0 : (acc ++ [C₀] ++ [[0]]).getD acc.length [] = C₀ := by
            rw [getD_append_left_lt (acc ++ [C₀]) [[0]] (by simp), getD_append_self]
          have hget_z0 : (acc ++ [C₀] ++ [[0]]).getD (acc.length + 1) [] = [0] := by
            rw [show acc.length + 1 = (acc ++ [C₀]).length by simp, getD_append_self]
          have hl_val : stL.isValid (cnfToResPC R cnf) d (acc ++ [C₀] ++ [[0]]) = true := by
            simp only [stL, DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨⟨⟨by simp, by simp⟩, ?_⟩, ?_⟩, ?_⟩
            · rw [hget_c0]; simp [C₀, cnfClauseToResPC]
            · rw [hget_z0]; simp
            · rw [hlin_val]; exact le_trans (@polyDeg_litPoly_le_one R _ n l₀) hd
          let C_neg := dedupMerge (C₀.erase (resPCLitPoly R l₀)) ([0].erase 0) ++ [litPoly R l₀]
          have hC_neg_eq : C_neg = ls.map (resPCLitPoly R) ++ [([l₀].map (litPoly R)).prod] := by
            simp [C_neg, C₀, cnfClauseToResPC, dedupMerge_nil_right]
          have hacc0_eq : dagResPCLinesAux acc [stAx, stZ, stL] =
              acc ++ [C₀] ++ [[0]] ++ [C_neg] := by
            change dagResPCLinesAux (acc ++ [C₀] ++ [[0]]) [stL] = acc ++ [C₀] ++ [[0]] ++ [C_neg]
            change acc ++ [C₀] ++ [[0]] ++ [dedupMerge (((acc ++ [C₀] ++ [[0]]).getD acc.length []).erase
              (resPCLitPoly R l₀)) (((acc ++ [C₀] ++ [[0]]).getD (acc.length + 1) []).erase 0) ++
              [(-1 : R) • resPCLitPoly R l₀ + (0 : R) • 0]] = acc ++ [C₀] ++ [[0]] ++ [C_neg]
            rw [hget_c0, hget_z0, hlin_val]
          have h0_valid : dagResPCStepsValid (cnfToResPC R cnf) d acc [stAx, stZ, stL] = true :=
            dagResPCStepsValid_three (cnfToResPC R cnf) d acc stAx stZ stL hax_val hz_val hl_val
          refine ⟨[stAx, stZ, stL], acc.length + 2, h0_valid, by rw [hacc0_eq]; simp, fun k hk => ?_,
            ?_, fun C hC => ?_, ?_⟩
          · rw [hacc0_eq, getD_append_left_lt _ [C_neg] (by simp; omega),
              getD_append_left_lt _ [[0]] (by simp; omega), getD_append_left_lt acc [C₀] hk]
          · rw [hacc0_eq, show acc.length + 2 = (acc ++ [C₀] ++ [[0]]).length by simp,
              getD_append_self, hC_neg_eq]
          · rw [hacc0_eq] at hC
            rcases List.mem_append.mp hC with h2 | hneg
            · rcases List.mem_append.mp h2 with h1 | hz
              · exact (List.mem_append.mp h1).elim (hacc_w C) (fun h => (List.mem_singleton.mp h) ▸ hC₀_len)
              · rw [List.mem_singleton.mp hz]; simp; omega
            · rw [List.mem_singleton.mp hneg, hC_neg_eq]; simpa [List.length_cons] using hcw
          · exact dagResPCLines_deg_le (axioms := cnfToResPC R cnf) (d := d) [stAx, stZ, stL] acc
              hacc_deg h0_valid
      obtain ⟨emit0, idx0, h0_val, h0_lt, h0_pres, h0_perm, h0_w, h0_deg⟩ := h0_prep
      have hcd' : ([l₀] : Clause n).length + ls.length ≤ d := by
        have hlen1 : ([l₀] : Clause n).length = 1 := rfl
        rw [List.length_cons] at hcd; omega
      obtain ⟨emitF, outIdx, hF_val, hout_lt, hout_pres, hout_eq, hout_w, hout_deg⟩ :=
        resPC_clauseFold_exists hd cnf ls [l₀] (dagResPCLinesAux acc emit0) idx0 h0_lt (by simp)
          hcd' (by simpa [List.length_cons] using hcw) hw2 h0_perm h0_w h0_deg
      refine ⟨emit0 ++ emitF, outIdx, ?_, ?_, fun k hk => ?_, ?_, ?_, ?_⟩
      · rw [dagResPCStepsValid_append]; exact (Bool.and_eq_true _ _).mpr ⟨h0_val, hF_val⟩
      · rw [dagResPCLinesAux_append]; exact hout_lt
      · rw [dagResPCLinesAux_append, hout_pres k (lt_of_lt_of_le hk (by
          rw [dagResPCLinesAux_length]; exact Nat.le_add_right _ _)), h0_pres k hk]
      · rw [dagResPCLinesAux_append]; simpa using hout_eq
      · rw [dagResPCLinesAux_append]; exact hout_w
      · rw [dagResPCLinesAux_append]; exact hout_deg

-- `ZMod 6` scaled parity clause sum (`3 • ∑ clausePoly c = 3 • (∑ X_v + target)`).
private theorem zmod6_sum_parityClausesAux {n : Nat} :
    ∀ (vs : List (Fin n)) (target : Bool),
      (3 : ZMod 6) • ((parityClausesAux vs target).map (clausePoly (ZMod 6))).sum =
        (3 : ZMod 6) •
          ((vs.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 6))).sum +
            (if target then 1 else 0))
  | [], target => by
      cases target <;> simp [parityClausesAux, clausePoly]
  | v :: vs, target => by
      dsimp only [parityClausesAux]
      rw [List.map_append, List.sum_append, List.map_map, List.map_map, smul_add]
      have hmap_mul : ∀ (s : Bool) (cs : CNF n),
          (cs.map (clausePoly (ZMod 6) ∘ fun c => ⟨v, s⟩ :: c)).sum =
            litPoly (ZMod 6) ⟨v, s⟩ * (cs.map (clausePoly (ZMod 6))).sum := by
        intro s cs
        induction cs with
        | nil => simp
        | cons c cs ih =>
            rw [List.map_cons, List.sum_cons, Function.comp_apply,
              show clausePoly (ZMod 6) (⟨v, s⟩ :: c) = litPoly (ZMod 6) ⟨v, s⟩ * clausePoly (ZMod 6) c
                from by simp [clausePoly],
              List.map_cons, List.sum_cons, ih, mul_add]
      rw [hmap_mul false, hmap_mul true, ← mul_smul_comm, ← mul_smul_comm,
        zmod6_sum_parityClausesAux vs (!target), zmod6_sum_parityClausesAux vs target]
      dsimp only [litPoly]
      simp only [Bool.false_eq_true, ↓reduceIte, MvPolynomial.smul_eq_C_mul]
      have h6z : (MvPolynomial.C (3 : ZMod 6) : MvPolynomial (Fin n) (ZMod 6)) * 2 = 0 := by
        rw [show (2 : MvPolynomial (Fin n) (ZMod 6)) = MvPolynomial.C (2 : ZMod 6) by
              rw [show (2 : ZMod 6) = 1 + 1 from rfl, map_add, map_one]; norm_num,
          ← map_mul, show (3 : ZMod 6) * 2 = 0 by decide, map_zero]
      cases target
      · change MvPolynomial.X v *
              (MvPolynomial.C (3 : ZMod 6) * ((vs.map MvPolynomial.X).sum + 1)) +
            (1 - MvPolynomial.X v) *
              (MvPolynomial.C (3 : ZMod 6) * ((vs.map MvPolynomial.X).sum + 0)) =
          MvPolynomial.C (3 : ZMod 6) * (MvPolynomial.X v + (vs.map MvPolynomial.X).sum + 0)
        ring
      · change MvPolynomial.X v *
              (MvPolynomial.C (3 : ZMod 6) * ((vs.map MvPolynomial.X).sum + 0)) +
            (1 - MvPolynomial.X v) *
              (MvPolynomial.C (3 : ZMod 6) * ((vs.map MvPolynomial.X).sum + 1)) =
          MvPolynomial.C (3 : ZMod 6) * (MvPolynomial.X v + (vs.map MvPolynomial.X).sum + 1)
        rw [← sub_eq_zero]
        calc MvPolynomial.X v *
                (MvPolynomial.C (3 : ZMod 6) * ((vs.map MvPolynomial.X).sum + 0)) +
              (1 - MvPolynomial.X v) *
                (MvPolynomial.C (3 : ZMod 6) * ((vs.map MvPolynomial.X).sum + 1)) -
              MvPolynomial.C (3 : ZMod 6) * (MvPolynomial.X v + (vs.map MvPolynomial.X).sum + 1)
            = -(MvPolynomial.C (3 : ZMod 6) * 2 * MvPolynomial.X v) := by ring
          _ = 0 := by rw [h6z, zero_mul, neg_zero]

-- Telescoping linear cancellation over `ZMod 6` yielding `MvPolynomial.C (3 : ZMod 6)`.
private theorem zmod6_telescoping_rows {m n : Nat} (M : F2Matrix m n) (b u : Fin m → Bool)
    (hker : ∀ j : Fin n, f2Dot u (fun i => M i j) = false)
    (hrhs : f2Dot u b = true) :
    ((List.finRange m).map fun i =>
        (if u i then (3 : ZMod 6) else 0) •
          ((rowSupport M i).map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 6))).sum +
        (if u i then (3 : ZMod 6) else 0) •
          (if b i then (1 : MvPolynomial (Fin n) (ZMod 6)) else 0)).sum =
      MvPolynomial.C (3 : ZMod 6) := by
  have hbool_xor3 : ∀ p : Fin m → Bool,
      ((List.finRange m).map fun i => if p i then (3 : ZMod 6) else 0).sum =
        if (List.finRange m).foldl (fun acc i => xor acc (p i)) false then (3 : ZMod 6) else 0 := by
    intro p
    have hfold_init : ∀ (l : List (Fin m)) (init : Bool),
        l.foldl (fun acc i => xor acc (p i)) init =
          xor init (l.foldl (fun acc i => xor acc (p i)) false) := by
      intro l; induction l with
      | nil => simp
      | cons a as ih =>
          intro init; simp only [List.foldl_cons, Bool.false_xor]
          rw [ih (xor init (p a)), ih (p a), Bool.xor_assoc]
    suffices hgen : ∀ l : List (Fin m),
        (l.map fun i => if p i then (3 : ZMod 6) else 0).sum =
          if l.foldl (fun acc i => xor acc (p i)) false then (3 : ZMod 6) else 0 from
      hgen (List.finRange m)
    intro l; induction l with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.foldl_cons, Bool.false_xor]
        rw [hfold_init as (p a), ih]
        cases p a <;> cases as.foldl (fun acc i => xor acc (p i)) false <;> decide
  have hrow_eq_finset : ∀ i : Fin m,
      ((rowSupport M i).map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 6))).sum =
        ∑ j : Fin n, if M i j then MvPolynomial.X j else 0 := by
    intro i
    rw [Fin.sum_univ_def]
    dsimp only [rowSupport]
    clear hker hrhs
    induction (List.finRange n) with
    | nil => simp
    | cons j js ih =>
        rw [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hM : M i j = true
        · simp [hM, ih]
        · have hMf : M i j = false := Bool.eq_false_iff.mpr hM
          simp [hMf, ih]
  have hsplit : ((List.finRange m).map fun i =>
        (if u i then (3 : ZMod 6) else 0) •
          ((rowSupport M i).map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 6))).sum +
        (if u i then (3 : ZMod 6) else 0) •
          (if b i then (1 : MvPolynomial (Fin n) (ZMod 6)) else 0)).sum =
      ((List.finRange m).map fun i =>
        (if u i then (3 : ZMod 6) else 0) •
          ((rowSupport M i).map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 6))).sum).sum +
      ((List.finRange m).map fun i =>
        (if u i then (3 : ZMod 6) else 0) •
          (if b i then (1 : MvPolynomial (Fin n) (ZMod 6)) else 0)).sum := by
    induction (List.finRange m) with
    | nil => simp
    | cons i is ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hcol_zero : ((List.finRange m).map fun i =>
        (if u i then (3 : ZMod 6) else 0) •
          ((rowSupport M i).map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 6))).sum).sum =
      0 := by
    rw [← Fin.sum_univ_def]
    simp_rw [hrow_eq_finset, MvPolynomial.smul_eq_C_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hfactor : (∑ i : Fin m,
        MvPolynomial.C (if u i then (3 : ZMod 6) else 0) *
          (if M i j then MvPolynomial.X j else 0)) =
        MvPolynomial.C (∑ i : Fin m, if (u i && M i j) then (3 : ZMod 6) else 0) *
          MvPolynomial.X j := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases u i <;> cases M i j <;> simp
    rw [hfactor]
    have hsum_z : (∑ i : Fin m, if (u i && M i j) then (3 : ZMod 6) else 0) = 0 := by
      rw [Fin.sum_univ_def, hbool_xor3 (fun i => u i && M i j)]
      have hk := hker j
      dsimp only [f2Dot] at hk
      rw [hk]; rfl
    rw [hsum_z, map_zero, zero_mul]
  have hrhs_three : ((List.finRange m).map fun i =>
        (if u i then (3 : ZMod 6) else 0) •
          (if b i then (1 : MvPolynomial (Fin n) (ZMod 6)) else 0)).sum =
      MvPolynomial.C (3 : ZMod 6) := by
    have hmap_C : ((List.finRange m).map fun i =>
          (if u i then (3 : ZMod 6) else 0) •
            (if b i then (1 : MvPolynomial (Fin n) (ZMod 6)) else 0)) =
        (((List.finRange m).map fun i => if (u i && b i) then (3 : ZMod 6) else 0).map
          (MvPolynomial.C : ZMod 6 → MvPolynomial (Fin n) (ZMod 6))) := by
      rw [List.map_map]
      refine List.map_congr_left fun i _ => ?_
      by_cases hui : u i <;> by_cases hbi : b i <;> simp [hui, hbi, MvPolynomial.smul_eq_C_mul]
    have hlist_C : ∀ xs : List (ZMod 6),
        (xs.map (MvPolynomial.C : ZMod 6 → MvPolynomial (Fin n) (ZMod 6))).sum =
          MvPolynomial.C xs.sum := by
      intro xs; induction xs with
      | nil => simp
      | cons x xs ih => rw [List.map_cons, List.sum_cons, List.sum_cons, map_add, ih]
    rw [hmap_C, hlist_C, hbool_xor3 (fun i => u i && b i)]
    dsimp only [f2Dot] at hrhs
    rw [hrhs]; rfl
  rw [hsplit, hcol_zero, hrhs_three, zero_add]

-- Emit unit-clause linear sum accumulating `3 • clausePoly (ZMod 6) c` for a row.
private theorem zmod6_emit_row_exists {n : Nat} (_hn : 8 ≤ n) :
    let axioms := cnfToResPC (ZMod 6) (expanderMod2CNF n)
    ∀ (cs : CNF n),
      (∀ c ∈ cs, c ∈ expanderMod2CNF n) →
      (∀ c ∈ cs, 1 ≤ c.length ∧ c.length ≤ 8) →
      ∀ (acc : List (ResPCClause (ZMod 6) n)) (sumIdx : Nat) (curSum : MvPolynomial (Fin n) (ZMod 6)),
        sumIdx < acc.length →
        acc.getD sumIdx [] = [curSum] →
        polyDeg curSum ≤ 8 →
        (∀ C ∈ acc, C.length ≤ 8) →
        (∀ C ∈ acc, ∀ p ∈ C, polyDeg p ≤ 8) →
        ∃ (emit : List (DAGResPCStep (ZMod 6) n)) (outIdx : Nat),
          let out := dagResPCLinesAux acc emit
          dagResPCStepsValid axioms 8 acc emit = true ∧
          outIdx < out.length ∧
          out.getD outIdx [] =
            [curSum + ((cs.map fun c => (3 : ZMod 6) • clausePoly (ZMod 6) c)).sum] ∧
          (∀ C ∈ out, C.length ≤ 8) ∧
          (∀ C ∈ out, ∀ p ∈ C, polyDeg p ≤ 8) := by
  intro axioms cs hsub hbd acc sumIdx curSum hsum hsum_eq hdeg_s hacc_w hacc_deg
  induction cs generalizing acc sumIdx curSum with
  | nil =>
      refine ⟨[], sumIdx, rfl, hsum, ?_, hacc_w, hacc_deg⟩
      rw [List.map_nil, List.sum_nil, add_zero]
      exact hsum_eq
  | cons c cs ih =>
      have : Nontrivial (ZMod 6) := ⟨⟨0, 1, by decide⟩⟩
      have hc_mem : c ∈ expanderMod2CNF n := hsub c List.mem_cons_self
      have hcs_sub : ∀ d ∈ cs, d ∈ expanderMod2CNF n := fun d hd => hsub d (List.mem_cons_of_mem _ hd)
      obtain ⟨hc1, hc8⟩ := hbd c List.mem_cons_self
      obtain ⟨emit1, idx1, h1_val, h1_lt, h1_pres, h1_eq, h1_w, h1_deg⟩ :=
        resPC_clauseToSinglePoly (R := ZMod 6) (d := 8) (w := 8) (by decide) (expanderMod2CNF n) c
          hc_mem hc1 hc8 hc8 (by decide) acc hacc_w hacc_deg
      let acc1 := dagResPCLinesAux acc emit1
      have hsum1_lt : sumIdx < acc1.length := lt_of_lt_of_le hsum (by
        dsimp only [acc1]; rw [dagResPCLinesAux_length]; exact Nat.le_add_right _ _)
      have hsum1_eq : acc1.getD sumIdx [] = [curSum] := by rw [h1_pres sumIdx hsum, hsum_eq]
      let nextSum := curSum + (3 : ZMod 6) • clausePoly (ZMod 6) c
      let stAdd : DAGResPCStep (ZMod 6) n := .lincomb 1 3 sumIdx idx1 curSum (clausePoly (ZMod 6) c)
      have hcl_deg : polyDeg (clausePoly (ZMod 6) c) ≤ 8 := le_trans (polyDeg_clausePoly_le _ _) hc8
      have hnext_deg : polyDeg nextSum ≤ 8 :=
        le_trans (polyDeg_add_le _ _) (max_le hdeg_s (le_trans (polyDeg_smul_le 3 _) hcl_deg))
      have hadd_val : stAdd.isValid axioms 8 acc1 = true := by
        simp only [stAdd, DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨hsum1_lt, h1_lt⟩, by rw [hsum1_eq]; simp⟩, by rw [h1_eq]; simp⟩, ?_⟩
        simpa [one_smul, nextSum] using hnext_deg
      let acc2 := acc1 ++ [[nextSum]]
      have hadd_clause : dagResPCStepClause acc1 stAdd = [nextSum] := by
        dsimp only [dagResPCStepClause, stAdd, nextSum]
        rw [hsum1_eq, h1_eq]
        simp [dedupMerge, listDiff]
      have hacc2_eq : dagResPCLinesAux acc1 [stAdd] = acc2 := by
        dsimp only [dagResPCLinesAux, acc2]
        rw [hadd_clause]
      have hacc2_w : ∀ C ∈ acc2, C.length ≤ 8 := fun C hC =>
        (List.mem_append.mp hC).elim (h1_w C) (fun h => (List.mem_singleton.mp h) ▸ by simp)
      have hacc2_deg : ∀ C ∈ acc2, ∀ p ∈ C, polyDeg p ≤ 8 := fun C hC p hp =>
        (List.mem_append.mp hC).elim (fun h => h1_deg C h p hp) (fun h => by
          rw [List.mem_singleton.mp h, List.mem_singleton] at hp; subst hp; exact hnext_deg)
      obtain ⟨emitR, outIdx, hR_val, hout_lt, hout_eq, hout_w, hout_deg⟩ :=
        ih hcs_sub (fun d hd => hbd d (List.mem_cons_of_mem _ hd)) acc2 acc1.length nextSum
          (by simp [acc2]) (by simp [acc2]) hnext_deg hacc2_w hacc2_deg
      have h12_val : dagResPCStepsValid axioms 8 acc (emit1 ++ [stAdd]) = true := by
        rw [dagResPCStepsValid_append]
        refine (Bool.and_eq_true _ _).mpr ⟨h1_val, ?_⟩
        dsimp only [dagResPCStepsValid]
        rw [hadd_val]; rfl
      refine ⟨emit1 ++ [stAdd] ++ emitR, outIdx, ?_, ?_, ?_, ?_, ?_⟩
      · rw [dagResPCStepsValid_append]
        refine (Bool.and_eq_true _ _).mpr ⟨h12_val, ?_⟩
        rw [dagResPCLinesAux_append, hacc2_eq]; exact hR_val
      · rw [dagResPCLinesAux_append, dagResPCLinesAux_append, hacc2_eq]; exact hout_lt
      · rw [dagResPCLinesAux_append, dagResPCLinesAux_append, hacc2_eq, hout_eq]
        simp only [nextSum, List.map_cons, List.sum_cons, add_assoc]
      · rw [dagResPCLinesAux_append, dagResPCLinesAux_append, hacc2_eq]; exact hout_w
      · rw [dagResPCLinesAux_append, dagResPCLinesAux_append, hacc2_eq]; exact hout_deg

/-- **Explicit Width-`≤ 8`, Degree-`8` `Res_{ℤ/6ℤ}(PC_8)` Refutation of `expanderMod2CNF n`
(`expanderMod2CNF_zmod6_resPC_width_le_8`):**
for every `n ≥ 8`, `expanderMod2CNF n` admits a valid `DAGResPCProof (ZMod 6) 8` refutation
of **width `≤ 8`**, multiplying the parity clauses by the zero-divisor `3 : ZMod 6` (`3 * 2 = 0`)
and simplifying the final `[C 3]` (`3 ≠ 0` in `ZMod 6`). -/
theorem expanderMod2CNF_zmod6_resPC_width_le_8 {n : Nat} (hn : 8 ≤ n) :
    ∃ π₀ : DAGResPCProof (ZMod 6) 8 (cnfToResPC (ZMod 6) (expanderMod2CNF n)),
      π₀.width ≤ 8 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : 1 ≤ n := by omega
  by_cases hnil : [] ∈ expanderMod2CNF n
  · refine ⟨⟨[.axiomClause []], ?_, by simp, ?_⟩, ?_⟩
    · simp only [dagResPCStepsValid, DAGResPCStep.isValid, List.all_nil,
        decide_eq_true_eq, Bool.and_true]
      exact List.mem_map.mpr ⟨[], hnil, rfl⟩
    · simp [dagResPCLines, dagResPCLinesAux, dagResPCStepClause]
    · exact resPCClausesWidth_le_of_all fun C hC => by
        simp [dagResPCLines, dagResPCLinesAux, dagResPCStepClause] at hC
        subst hC; simp
  · have hall_bd : ∀ c ∈ expanderMod2CNF n, 1 ≤ c.length ∧ c.length ≤ 8 := fun c hc => by
      have hc8 := (expanderMod2CNF_props n).2.1 hn c hc
      have hcne : c ≠ [] := fun h => hnil (h ▸ hc)
      exact ⟨List.length_pos_of_ne_nil hcne, hc8⟩
    let M := explicitExpanderMat n
    let b := expanderMod2RHS n
    let u := expanderMod2Dual n
    obtain ⟨hker, hrhs⟩ := expanderMod2Dual_spec hn1
    have hdef : expanderMod2CNF n = f2LinearSystemCNF M b := by simp [expanderMod2CNF, hn0, M, b]
    let axioms := cnfToResPC (ZMod 6) (expanderMod2CNF n)
    have hrows_loop : ∀ (is : List (Fin (2 * n))) (acc : List (ResPCClause (ZMod 6) n))
        (sumIdx : Nat) (curSum : MvPolynomial (Fin n) (ZMod 6)),
        sumIdx < acc.length →
        acc.getD sumIdx [] = [curSum] →
        polyDeg curSum ≤ 8 →
        (∀ C ∈ acc, C.length ≤ 8) →
        (∀ C ∈ acc, ∀ p ∈ C, polyDeg p ≤ 8) →
        ∃ (emit : List (DAGResPCStep (ZMod 6) n)) (outIdx : Nat),
          let out := dagResPCLinesAux acc emit
          dagResPCStepsValid axioms 8 acc emit = true ∧
          outIdx < out.length ∧
          out.getD outIdx [] =
            [curSum + (is.map fun i =>
              (if u i then (3 : ZMod 6) else 0) •
                ((parityClausesAux (rowSupport M i) (b i)).map (clausePoly (ZMod 6))).sum).sum] ∧
          (∀ C ∈ out, C.length ≤ 8) ∧
          (∀ C ∈ out, ∀ p ∈ C, polyDeg p ≤ 8) := by
      intro is
      induction is with
      | nil =>
          intro acc sumIdx curSum hsum hsum_eq _ hacc_w hacc_deg
          refine ⟨[], sumIdx, rfl, hsum, ?_, hacc_w, hacc_deg⟩
          rw [List.map_nil, List.sum_nil, add_zero]
          exact hsum_eq
      | cons i is ih =>
          intro acc sumIdx curSum hsum hsum_eq hdeg_s hacc_w hacc_deg
          by_cases hui : u i = true
          · have hsub_i : ∀ c ∈ parityClausesAux (rowSupport M i) (b i), c ∈ expanderMod2CNF n := by
              intro c hc; rw [hdef]; exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩
            obtain ⟨emit1, idx1, h1_val, h1_lt, h1_eq, h1_w, h1_deg⟩ :=
              zmod6_emit_row_exists hn (parityClausesAux (rowSupport M i) (b i)) hsub_i
                (fun c hc => hall_bd c (hsub_i c hc)) acc sumIdx curSum hsum hsum_eq hdeg_s
                hacc_w hacc_deg
            let nextS := curSum +
              ((parityClausesAux (rowSupport M i) (b i)).map
                fun c => (3 : ZMod 6) • clausePoly (ZMod 6) c).sum
            have hnext_deg : polyDeg nextS ≤ 8 := by
              have hmem : [nextS] ∈ dagResPCLinesAux acc emit1 := by
                rw [← h1_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1_lt,
                  Option.getD_some]
                exact List.getElem_mem h1_lt
              exact h1_deg [nextS] hmem nextS List.mem_cons_self
            obtain ⟨emitR, outIdx, hR_val, hout_lt, hout_eq, hout_w, hout_deg⟩ :=
              ih (dagResPCLinesAux acc emit1) idx1 nextS h1_lt h1_eq hnext_deg h1_w h1_deg
            refine ⟨emit1 ++ emitR, outIdx, ?_, ?_, ?_, ?_, ?_⟩
            · rw [dagResPCStepsValid_append]; exact (Bool.and_eq_true _ _).mpr ⟨h1_val, hR_val⟩
            · rw [dagResPCLinesAux_append]; exact hout_lt
            · rw [dagResPCLinesAux_append, hout_eq]
              have hsum_sm : ∀ cs : CNF n,
                  (cs.map fun c => (3 : ZMod 6) • clausePoly (ZMod 6) c).sum =
                    (3 : ZMod 6) • (cs.map (clausePoly (ZMod 6))).sum := by
                intro cs; induction cs with
                | nil => simp
                | cons c cs ihc => simp [List.map_cons, List.sum_cons, smul_add, ihc]
              dsimp only [nextS]
              rw [List.map_cons, List.sum_cons, hui]
              simp only [↓reduceIte, hsum_sm, add_assoc]
            · rw [dagResPCLinesAux_append]; exact hout_w
            · rw [dagResPCLinesAux_append]; exact hout_deg
          · have huf : u i = false := Bool.eq_false_iff.mpr hui
            obtain ⟨emitR, outIdx, hR_val, hout_lt, hout_eq, hout_w, hout_deg⟩ :=
              ih acc sumIdx curSum hsum hsum_eq hdeg_s hacc_w hacc_deg
            refine ⟨emitR, outIdx, hR_val, hout_lt, ?_, hout_w, hout_deg⟩
            rw [hout_eq]; simp [huf]
    let acc0 : List (ResPCClause (ZMod 6) n) := [[0]]
    have hz_val : (DAGResPCStep.zeroAx : DAGResPCStep (ZMod 6) n).isValid axioms 8 [] = true := rfl
    obtain ⟨emitLoop, outIdx, hloop_val, hout_lt, hout_eq, hout_w, _⟩ :=
      hrows_loop (List.finRange (2 * n)) acc0 0 0 (by simp [acc0]) rfl (by simp [polyDeg])
        (fun C hC => by rw [List.mem_singleton.mp hC]; simp)
        (fun C hC p hp => by rw [List.mem_singleton.mp hC, List.mem_singleton] at hp; subst hp; simp [polyDeg])
    have htele : ((List.finRange (2 * n)).map fun i =>
        (if u i then (3 : ZMod 6) else 0) •
          ((parityClausesAux (rowSupport M i) (b i)).map (clausePoly (ZMod 6))).sum).sum =
        MvPolynomial.C (3 : ZMod 6) := by
      have hmap : ((List.finRange (2 * n)).map fun i =>
            (if u i then (3 : ZMod 6) else 0) •
              ((parityClausesAux (rowSupport M i) (b i)).map (clausePoly (ZMod 6))).sum) =
          ((List.finRange (2 * n)).map fun i =>
            (if u i then (3 : ZMod 6) else 0) •
              ((rowSupport M i).map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 6))).sum +
            (if u i then (3 : ZMod 6) else 0) •
              (if b i then (1 : MvPolynomial (Fin n) (ZMod 6)) else 0)) := by
        refine List.map_congr_left fun i _ => ?_
        cases u i
        · simp
        · simp only [↓reduceIte, zmod6_sum_parityClausesAux, smul_add]
      rw [hmap]
      exact zmod6_telescoping_rows M b u hker hrhs
    let accLoop := dagResPCLinesAux acc0 emitLoop
    have hout_three : accLoop.getD outIdx [] = [MvPolynomial.C (3 : ZMod 6)] := by
      simpa only [accLoop, zero_add, htele] using hout_eq
    let stSimp : DAGResPCStep (ZMod 6) n := .simplify outIdx 3
    have hsimp_val : stSimp.isValid axioms 8 accLoop = true := by
      simp only [stSimp, DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hout_lt, by decide⟩, by rw [hout_three]; exact List.mem_cons_self⟩
    let finSteps : List (DAGResPCStep (ZMod 6) n) := .zeroAx :: emitLoop ++ [stSimp]
    have hfin_lines : dagResPCLines finSteps = accLoop ++ [[]] := by
      dsimp only [dagResPCLines, finSteps]
      rw [List.cons_append, dagResPCLinesAux]
      have h0 : dagResPCStepClause [] (.zeroAx : DAGResPCStep (ZMod 6) n) = [0] := rfl
      rw [h0, dagResPCLinesAux_append]
      change dagResPCLinesAux accLoop [stSimp] = accLoop ++ [[]]
      have hsc : dagResPCStepClause accLoop stSimp = [] := by
        dsimp only [dagResPCStepClause, stSimp]
        rw [hout_three]
        simp
      rw [dagResPCLinesAux, hsc]; rfl
    refine ⟨⟨finSteps, ?_, by simp [finSteps], by rw [hfin_lines, List.getLast?_concat]⟩,
      resPCClausesWidth_le_of_all fun C hC => ?_⟩
    · have h0 : dagResPCStepClause [] (.zeroAx : DAGResPCStep (ZMod 6) n) = [0] := rfl
      rw [show finSteps = [.zeroAx] ++ (emitLoop ++ [stSimp]) from rfl,
        dagResPCStepsValid_append]
      refine (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩
      · exact (Bool.and_eq_true _ _).mpr ⟨hz_val, rfl⟩
      · change dagResPCStepsValid axioms 8 [dagResPCStepClause [] .zeroAx] (emitLoop ++ [stSimp]) = true
        rw [h0, dagResPCStepsValid_append]
        exact (Bool.and_eq_true _ _).mpr ⟨hloop_val, (Bool.and_eq_true _ _).mpr ⟨hsimp_val, rfl⟩⟩
    · rw [hfin_lines, List.mem_append] at hC
      rcases hC with h0 | h1
      · exact hout_w C h0
      · rw [List.mem_singleton.mp h1]; exact Nat.zero_le _

/-- **Asymptotic Falsification of Unguarded `Lemma 4.1` over `ZMod 6`
(`[KHANIKI22-E6]` + `[P2-KHANIKI22-CATCH-1]`):**
for **EVERY `n ≥ 120800`**:
1. `expanderMod2CNF n` admits a valid `DAGResPCProof (ZMod 6) 8` refutation `π₀` of
   **width `π₀.width ≤ 8`** (`π₀.width * 8 ≤ 64`);
2. yet **EVERY `π : PCRProof (ZMod 6) (expanderMod2CNF n)`** requires degree
   `π.deg ≥ (n / 604) / 3 - 1 ≥ 65 > 64 ≥ π₀.width * 8` (via pullback along
   `ZMod 6 →+* ZMod 3` into `AlekhnovichRazborovExpanderPC.expanderMod2CNF_pcr_lower_bound`). -/
theorem lemma4_1_fails_over_zmod6_asymptotic {n : Nat} (hn : 120800 ≤ n) :
    ∃ π₀ : DAGResPCProof (ZMod 6) 8 (cnfToResPC (ZMod 6) (expanderMod2CNF n)),
      π₀.width ≤ 8 ∧
      ∀ π : PCRProof (ZMod 6) (expanderMod2CNF n),
        (n / 604) / 3 - 1 ≤ π.deg ∧ 65 ≤ π.deg ∧ π₀.width * 8 < π.deg := by
  obtain ⟨π₀, hw8⟩ := expanderMod2CNF_zmod6_resPC_width_le_8 (n := n) (by omega)
  refine ⟨π₀, hw8, fun π => ?_⟩
  let φ : ZMod 6 →+* ZMod 3 := ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)
  obtain ⟨π', hdeg_le, _⟩ := mapPCR_cnf φ π
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have hlb := (expanderMod2CNF_pcr_lower_bound h2 (n := n) (by omega)).2.1 π'
  have h_all := le_trans hlb hdeg_le
  have h65 : 65 ≤ (n / 604) / 3 - 1 := by omega
  have h64 : π₀.width * 8 ≤ 64 := by omega
  exact ⟨h_all, le_trans h65 h_all, by omega⟩

/-- **Concrete `n = 120800` Witness Refuting Unguarded `Lemma 4.1` over `ZMod 6`
(`[P2-KHANIKI22-CATCH-1]`):** instantiates `lemma4_1_fails_over_zmod6_asymptotic` at `n = 120800`,
giving `π₀.width * 8 ≤ 64 < 65 ≤ π.deg`. -/
theorem lemma4_1_fails_over_zmod6_at_120800 :
    ∃ π₀ : DAGResPCProof (ZMod 6) 8 (cnfToResPC (ZMod 6) (expanderMod2CNF 120800)),
      π₀.width ≤ 8 ∧ ∀ π : PCRProof (ZMod 6) (expanderMod2CNF 120800), π₀.width * 8 < π.deg := by
  obtain ⟨π₀, hw8, hlb⟩ := lemma4_1_fails_over_zmod6_asymptotic (n := 120800) (le_refl _)
  exact ⟨π₀, hw8, fun π => (hlb π).2.2⟩

/-- Direct arithmetic reason `Lemma 4.1`'s simplification rule fails over `ZMod 6`:
`3 : ZMod 6` is nonzero (`simplify` fires) yet not invertible (`¬ IsUnit (3 : ZMod 6)`). -/
theorem zmod6_three_nonzero_not_unit : (3 : ZMod 6) ≠ 0 ∧ ¬ IsUnit (3 : ZMod 6) := by
  refine ⟨by decide, fun h => ?_⟩
  obtain ⟨u, hu⟩ := h
  have hm := congrArg (fun x : ZMod 6 => x * 2) hu
  have h0 : ((u : ZMod 6) * 2) * (u⁻¹ : ZMod 6) = 0 := by
    have : (3 : ZMod 6) * 2 = 0 := by decide
    rw [hm, this, zero_mul]
  have h2 : (2 : ZMod 6) = 0 := by
    calc (2 : ZMod 6) = 2 * ((u : ZMod 6) * (u⁻¹ : ZMod 6)) := by simp
      _ = ((u : ZMod 6) * 2) * (u⁻¹ : ZMod 6) := by ring
      _ = 0 := h0
  revert h2; decide

/-- Non-Boolean polynomials such as `X 0 + X 1 : MvPolynomial (Fin 2) ℚ` fail `isBoolOrConstLit`
and fail Boolean idempotence `p ^ 2 - p = 0` at `α = (true, true)`, witnessing why `contractBool`
(`Lemma 4.1`) must restrict to `isBoolOrConstLit`. -/
theorem nonbool_contractBool_guard_witness :
    let p : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 + MvPolynomial.X 1
    ¬ isBoolOrConstLit ℚ p ∧
    MvPolynomial.eval (boolAssign ℚ fun _ => true) (p ^ 2 - p) ≠ 0 := by
  intro p
  refine ⟨?_, ?_⟩
  · rintro (h0 | ⟨c, hc⟩ | ⟨i, hxi | hxi⟩)
    · have := congrArg (MvPolynomial.eval (fun _ => (1 : ℚ))) h0; simp [p] at this
    · have h0 := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) hc
      have h1 := congrArg (MvPolynomial.eval (fun _ => (1 : ℚ))) hc
      simp [p] at h0 h1
      linarith
    · have := congrArg (MvPolynomial.eval (fun j => if j = i then (0 : ℚ) else 1)) hxi
      fin_cases i <;> simp [p] at this
    · have := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) hxi
      simp [p] at this
  · simp [p, boolAssign]
    norm_num

end ZMod6Counterexample

end PNP.ResPCSizeWidthTradeoff

