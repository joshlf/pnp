/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.ZMod.Basic
import PNP.CL24MonotoneClosureHierarchyTheorem

/-!
# Cycle-Avoiding Determinant `VNP`-Hardness (`Det^{≠ k}_n`, `k ≥ 2`) Over Every Commutative Ring

This module proves unconditional `VNP`-hardness for the `k`-cycle-avoiding determinant family
`Det^{≠ k}_n` (`k ≥ 2`) of Prasad Chaugule and Nutan Limaye (*On the Closures of Monotone
Algebraic Classes and Variants of the Determinant*, *ECCC* TR24-021
`https://eccc.weizmann.ac.il/report/2024/021/`, *Algorithmica* 86:2024,
`doi:10.1007/s00453-024-01221-8`; *COCOON '22*, `doi:10.1007/978-3-031-20624-5_37`), over
**every commutative ring `[CommRing R]`** including characteristic `2` (`ZMod 2`):

1. **Section 1 — Malod–Portier Uniform-Simple `ABP` Reduction (`inVNP_exists_uniformSimpleABP`):**
   Combines `PNP.CL24MonotoneBorderValuationCore.parseTreeABP` with
   `PNP.CL24MonotoneClosureHierarchyTheorem.abpToUniformSimple` to compile every `InVNP R P`
   family into a uniform-length simple atomic-label `UniformSimpleABP` of length `≥ k`.
2. **Section 2 — Rosette `R(occ(j) + k + 1, occ(j))` and Partial-Iff Gadget `H_k`:**
   Constructs the explicit vertex family `CL24Vert`, atomic `PProjAtom R N` adjacency matrix
   `cl24GraphAtom`, global sign `cl24GlobalSign`, and proves the 6-mode interface classification
   on `H_k` (`k ≥ 2`).
3. **Section 3 — Crossing Involution `Ψ`, Non-Crossing Bijection, & `cl24_detAvoid_vnp_hard`:**
   Proves cut flow conservation across `(B̂, R)`, cancels every crossing permutation via the
   fixed-point-free sign-reversing involution `Ψ` over every `[CommRing R]`, establishes the
   exact non-crossing cover bijection, and proves `IsVNPHard R (detAvoidFamily R k)` for `k ≥ 2`.
-/
namespace PNP.CL24CycleAvoidDetCompleteTheorem
open scoped BigOperators
open PNP.IdealProofSystem
open PNP.AlgebraicNaturalProofsCore
open PNP.VSBRDepthReduction
open PNP.WeaklySkewAndABPEquivCore
open PNP.MultDisjointCircuitEquivCore
open PNP.CL24MonotoneBorderValuationCore
open PNP.CL24MonotoneClosureHierarchyTheorem
/-! ## Section 1: Uniform-Simple `ABP` Reduction for Every `InVNP` Family -/
/-- **Inline Malod–Portier Parse-Tree Compilation to Uniform Simple `ABP`
(`inVNP_exists_uniformSimpleABP`):**
Every `P ∈ InVNP R` admits a polynomially bounded witness length `W(n)` and a polynomial-size
uniform-length simple atomic-label branching program `B_n : UniformSimpleABP R (P.numVars n + W n)`
of length `≥ minLen` such that `P_n(x) = ∑_{y ∈ {0, 1}^{W(n)}} B_n(x, y)` over every commutative
`R`-algebra `(S, ι)`. -/
theorem inVNP_exists_uniformSimpleABP {R : Type} [CommRing R] {P : PolyFamily R}
    (hVNP : InVNP R P) (minLen : Nat) :
    ∃ (W : Nat → Nat) (B : (n : Nat) → UniformSimpleABP R (P.numVars n + W n)) (cV kV : Nat),
      IsPolyBounded W ∧
      (∀ n, minLen ≤ (B n).len) ∧
      (∀ n, (B n).numVerts ≤ cV * (n + 2) ^ kV) ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (n : Nat) (x : Fin (P.numVars n) → S),
        (∑ y : Fin (W n) → Bool, (B n).evalRing ι (concatBoolWitness x y)) = P.evalHom ι n x := by
  obtain ⟨hv, w, C, cs, ks, cd, kd, hw_poly, hsz, hdeg, heval⟩ := hVNP
  let Q : PolyFamily R :=
    { numVars := fun n => P.numVars n + w n
      evalHom := fun ι n xy => (C n).evalHom ι xy
      map_evalHom := fun ι φ n xy => (C n).map_evalHom ι φ xy }
  have hQ_vp : InVP R Q := by
    obtain ⟨cv, kv, hvb⟩ := hv; obtain ⟨cw, kw, hwb⟩ := hw_poly
    refine ⟨⟨cv + cw, max kv kw, fun n => by
        dsimp only [Q]
        have h1 := hvb n; have h2 := hwb n
        have hk1 : (n + 2) ^ kv ≤ (n + 2) ^ max kv kw := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        have hk2 : (n + 2) ^ kw ≤ (n + 2) ^ max kv kw := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
        have hm1 := Nat.mul_le_mul_left cv hk1; have hm2 := Nat.mul_le_mul_left cw hk2
        rw [Nat.add_mul]; omega⟩,
      C, cs, ks, cd, kd, hsz, hdeg, fun n _ _ ι xy => rfl⟩
  obtain ⟨_, D, cD, kD, hmd, hDsz, hDev⟩ := inVP_subset_inVPmd hQ_vp
  have hout : ∀ n, (D n).output < (D n).gates.length := fun n =>
    ((isMultDisjoint_iff (D n)).mp (hmd n)).1.2
  let W : Nat → Nat := fun n => w n + 2 * (D n).gates.length
  let B : (n : Nat) → UniformSimpleABP R (P.numVars n + W n) := fun n =>
    abpToUniformSimple (parseTreeABP (D n) (hout n)) minLen
  obtain ⟨cw, kw, hwb⟩ := hw_poly
  have hW_poly : IsPolyBounded W := by
    refine ⟨cw + 2 * cD, max kw kD, fun n => ?_⟩
    dsimp only [W]
    have h1 := hwb n; have h2 : (D n).gates.length ≤ cD * (n + 2) ^ kD := hDsz n
    have hk1 : (n + 2) ^ kw ≤ (n + 2) ^ max kw kD := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hk2 : (n + 2) ^ kD ≤ (n + 2) ^ max kw kD := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hm1 := Nat.mul_le_mul_left cw hk1; have hm2 := Nat.mul_le_mul_left cD hk2
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  refine ⟨W, B, (26 * (cD + 1) ^ 2 + minLen + 6) * (26 * (cD + 1) ^ 2 + 3), 4 * kD, hW_poly,
    fun n => (abpToUniformSimple_spec (parseTreeABP (D n) (hout n)) minLen
      (parseTreeABP_spec (D n) (hout n)).1).1,
    fun n => ?_, fun {S} _ ι n x => ?_⟩
  · have hpt := parseTreeABP_spec (D n) (hout n)
    have hus := abpToUniformSimple_spec (parseTreeABP (D n) (hout n)) minLen hpt.1
    set s := (D n).gates.length
    have hs_le : s ≤ cD * (n + 2) ^ kD := hDsz n
    have hpow_pos : 1 ≤ (n + 2) ^ kD := Nat.one_le_pow _ _ (by omega)
    have hpow2 : (n + 2) ^ kD * (n + 2) ^ kD = (n + 2) ^ (2 * kD) := by
      rw [← Nat.pow_add, Nat.two_mul]
    have hpow4 : (n + 2) ^ (2 * kD) * (n + 2) ^ (2 * kD) = (n + 2) ^ (4 * kD) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hs2 : s * s ≤ (cD + 1) ^ 2 * (n + 2) ^ (2 * kD) := by
      have hle : s ≤ (cD + 1) * (n + 2) ^ kD := by nlinarith
      calc s * s ≤ ((cD + 1) * (n + 2) ^ kD) * ((cD + 1) * (n + 2) ^ kD) := Nat.mul_le_mul hle hle
        _ = (cD + 1) ^ 2 * ((n + 2) ^ kD * (n + 2) ^ kD) := by ring
        _ = (cD + 1) ^ 2 * (n + 2) ^ (2 * kD) := by rw [hpow2]
    have hs1 : s ≤ (cD + 1) ^ 2 * (n + 2) ^ (2 * kD) := by
      have : 1 ≤ (n + 2) ^ (2 * kD) := Nat.one_le_pow _ _ (by omega)
      have : s ≤ s * s ∨ s = 0 := by cases s with | zero => right; rfl | succ s' => left; nlinarith
      rcases this with h | h <;> omega
    have h1_le : 1 ≤ (n + 2) ^ (2 * kD) := Nat.one_le_pow _ _ (by omega)
    have hA : 2 * (parseTreeABP (D n) (hout n)).numVerts + minLen + 2 ≤
        (26 * (cD + 1) ^ 2 + minLen + 6) * (n + 2) ^ (2 * kD) := by
      have hnv : (parseTreeABP (D n) (hout n)).numVerts ≤ 4 * s * s + 9 * s + 2 := hpt.2.1
      have h1 : 2 * (4 * s * s + 9 * s + 2) + minLen + 2 = 8 * (s * s) + 18 * s + (minLen + 6) := by ring
      have h2 := Nat.le_mul_of_pos_right (minLen + 6) (by omega : 0 < (n + 2) ^ (2 * kD))
      have h3 : (26 * (cD + 1) ^ 2 + minLen + 6) * (n + 2) ^ (2 * kD) =
          8 * ((cD + 1) ^ 2 * (n + 2) ^ (2 * kD)) + 18 * ((cD + 1) ^ 2 * (n + 2) ^ (2 * kD)) +
          (minLen + 6) * (n + 2) ^ (2 * kD) := by ring
      rw [h3]; omega
    have hB : (parseTreeABP (D n) (hout n)).edges.length + 1 ≤
        (26 * (cD + 1) ^ 2 + 2) * (n + 2) ^ (2 * kD) := by
      have hed : (parseTreeABP (D n) (hout n)).edges.length ≤ 11 * (s * s) + 14 * s + 1 := by
        have h0 := hpt.2.2.1; rw [show 11 * s * s = 11 * (s * s) by ring] at h0; exact h0
      have h2 : 2 ≤ 2 * (n + 2) ^ (2 * kD) := by omega
      have h3 : (26 * (cD + 1) ^ 2 + 2) * (n + 2) ^ (2 * kD) =
          11 * ((cD + 1) ^ 2 * (n + 2) ^ (2 * kD)) + 14 * ((cD + 1) ^ 2 * (n + 2) ^ (2 * kD)) +
          1 * ((cD + 1) ^ 2 * (n + 2) ^ (2 * kD)) + 2 * (n + 2) ^ (2 * kD) := by ring
      rw [h3]; omega
    have hmul := Nat.mul_le_mul hA hB
    have hfin : (26 * (cD + 1) ^ 2 + minLen + 6) * (n + 2) ^ (2 * kD) *
          ((26 * (cD + 1) ^ 2 + 2) * (n + 2) ^ (2 * kD)) + 1 ≤
        (26 * (cD + 1) ^ 2 + minLen + 6) * (26 * (cD + 1) ^ 2 + 3) * (n + 2) ^ (4 * kD) := by
      have hEq : (26 * (cD + 1) ^ 2 + minLen + 6) * (n + 2) ^ (2 * kD) *
            ((26 * (cD + 1) ^ 2 + 2) * (n + 2) ^ (2 * kD)) =
          (26 * (cD + 1) ^ 2 + minLen + 6) * (26 * (cD + 1) ^ 2 + 2) * (n + 2) ^ (4 * kD) := by
        rw [← hpow4]; ring
      rw [hEq]
      have h4pos : 1 ≤ (n + 2) ^ (4 * kD) := Nat.one_le_pow _ _ (by omega)
      have hstep : (26 * (cD + 1) ^ 2 + minLen + 6) * (26 * (cD + 1) ^ 2 + 3) * (n + 2) ^ (4 * kD) =
          (26 * (cD + 1) ^ 2 + minLen + 6) * (26 * (cD + 1) ^ 2 + 2) * (n + 2) ^ (4 * kD) +
          (26 * (cD + 1) ^ 2 + minLen + 6) * (n + 2) ^ (4 * kD) := by ring
      have hge1 : 1 ≤ (26 * (cD + 1) ^ 2 + minLen + 6) * (n + 2) ^ (4 * kD) := by nlinarith
      omega
    exact (Nat.le_trans (Nat.add_le_add_right hmul 1) hfin).trans' hus.2.1
  · have hpt := parseTreeABP_spec (D n) (hout n)
    have hus := abpToUniformSimple_spec (parseTreeABP (D n) (hout n)) minLen hpt.1
    set s := (D n).gates.length
    simp_rw [show ∀ y, (B n).evalRing ι (concatBoolWitness x y) =
      (parseTreeABP (D n) (hout n)).evalRing ι (concatBoolWitness x y) from fun y => hus.2.2 ι _]
    let unpack (y : Fin (W n) → Bool) : (Fin (w n) → Bool) × ((Fin s → Bool) × (Fin s → Bool)) :=
      (fun j => y ⟨j.val, by dsimp [W]; omega⟩,
       (fun k => y ⟨w n + k.val, by dsimp [W]; omega⟩,
        fun k => y ⟨w n + s + k.val, by dsimp [W]; omega⟩))
    let hEqv : ((Fin (w n) → Bool) × ((Fin s → Bool) × (Fin s → Bool))) ≃ (Fin (W n) → Bool) :=
      { toFun := fun t => packPTWitness t.1 t.2.1 t.2.2, invFun := unpack,
        left_inv := fun ⟨e, act, ch⟩ => by
          apply Prod.ext
          · funext j; simp [packPTWitness, unpack, j.isLt]
          · apply Prod.ext
            · funext k; dsimp only [packPTWitness, unpack]
              have h1 : ¬ w n + k.val < w n := by omega
              have h2 : w n + k.val < w n + (D n).gates.length := by have := k.isLt; omega
              simp only [h1, ↓reduceDIte, h2]; congr 1; exact Fin.ext (by dsimp; omega)
            · funext k; dsimp only [packPTWitness, unpack]
              have h1 : ¬ w n + s + k.val < w n := by omega
              have h2 : ¬ w n + s + k.val < w n + (D n).gates.length := by omega
              simp only [h1, ↓reduceDIte, h2]; congr 1; exact Fin.ext (by dsimp; omega)
        right_inv := fun y => by
          funext idx; dsimp only [packPTWitness, unpack]
          split_ifs with h1 h2
          · congr 1
          · congr 1; exact Fin.ext (by dsimp; omega)
          · congr 1; exact Fin.ext (by dsimp; omega) }
    rw [← Fintype.sum_equiv hEqv
      (fun t => (parseTreeABP (D n) (hout n)).evalRing ι (concatBoolWitness x (packPTWitness t.1 t.2.1 t.2.2)))
      (fun y => (parseTreeABP (D n) (hout n)).evalRing ι (concatBoolWitness x y)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ e : Fin (w n) → Bool,
        (∑ p : (Fin s → Bool) × (Fin s → Bool),
          (parseTreeABP (D n) (hout n)).evalRing ι (concatBoolWitness x (packPTWitness e p.1 p.2))) =
        (C n).evalHom ι (concatBoolWitness x e) := fun e => by
      have htr := mdDAG_evalWires_eq_sum_parseTrees (D n) (hmd n) ι (concatBoolWitness x e)
        ⟨(D n).output, hout n⟩
      have hdev := hDev ι n (concatBoolWitness x e)
      change (D n).evalRing ι (concatBoolWitness x e) = (C n).evalHom ι (concatBoolWitness x e) at hdev
      rw [← hdev]; dsimp only [ArithDAG.evalRing]; rw [htr]
      exact Finset.sum_congr rfl fun p _ => hpt.2.2.2 ι x e p.1 p.2
    simp_rw [hinner]; rw [← allAssignments_sum_eq_finset_sum]; exact (heval ι n x).symm
/-! ## Section 3: Rosette `R(ℓ, I)`, Partial-Iff Gadget `H_k`, & Graph Matrix `cl24GraphAtom` -/
private def hasCycleOfLenP {α : Type*} (k : Nat) (σ : Equiv.Perm α) : Prop :=
  k ≠ 0 ∧ ∃ a : α, (σ ^ k) a = a ∧ ∀ r : Nat, 0 < r → r < k → (σ ^ r) a ≠ a
private theorem permCongr_pow_apply {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (r : Nat) (a : α) :
    ((e.permCongr σ) ^ r) (e a) = e ((σ ^ r) a) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]; simp
private theorem hasCycleOfLen_permCongr {α : Type*} {n : Nat} (e : α ≃ Fin n) (k : Nat)
    (σ : Equiv.Perm α) : hasCycleOfLen k (e.permCongr σ) = true ↔ hasCycleOfLenP k σ := by
  rw [hasCycleOfLen_eq_true_iff]; unfold hasCycleOfLenP
  constructor
  · rintro ⟨hk, i, hik, hlt⟩
    refine ⟨hk, e.symm i, ?_, fun r hr0 hrk h => hlt r hr0 hrk ?_⟩
    · apply e.injective; rw [← permCongr_pow_apply, e.apply_symm_apply]; exact hik
    · rw [← e.apply_symm_apply i, permCongr_pow_apply]; exact congrArg e h
  · rintro ⟨hk, a, hak, hlt⟩
    refine ⟨hk, e a, by rw [permCongr_pow_apply, hak], fun r hr0 hrk h => hlt r hr0 hrk ?_⟩
    exact e.injective (by rw [← permCongr_pow_apply]; exact h)
private theorem sign_permCongr {α : Type*} [Fintype α] [DecidableEq α] {n : Nat} (e : α ≃ Fin n)
    (σ : Equiv.Perm α) : Equiv.Perm.sign (e.permCongr σ) = Equiv.Perm.sign σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
      have h1 : e.permCongr (Equiv.swap x y * f) = Equiv.swap (e x) (e y) * e.permCongr f := by
        ext z; dsimp [Equiv.permCongr_apply]
        by_cases h1 : f (e.symm z) = x <;> by_cases h2 : f (e.symm z) = y <;>
          simp [Equiv.swap_apply_def, h1, h2, e.injective.eq_iff]
      rw [h1, map_mul, map_mul, ih, Equiv.Perm.sign_swap hxy,
        Equiv.Perm.sign_swap (fun h => hxy (e.injective h))]
private theorem detAvoidEval_permCongr {α : Type*} [Fintype α] [DecidableEq α] {S : Type} [CommRing S]
    {n : Nat} (e : α ≃ Fin n) (k : Nat) (M : α → α → S) :
    letI := Classical.decPred (hasCycleOfLenP (α := α) k)
    detAvoidEval k n (Matrix.of fun i j => M (e.symm i) (e.symm j)) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α => ¬ hasCycleOfLenP k σ),
        ((σ.sign : Int) : S) * ∏ a : α, M a (σ a) := by
  classical
  unfold detAvoidEval; simp only [Matrix.of_apply]
  rw [← Fintype.sum_equiv e.permCongr
    (fun σ => if hasCycleOfLen k (e.permCongr σ) then (0 : S)
      else (((e.permCongr σ).sign : Int) : S) * ∏ i : Fin n, M (e.symm i) (e.symm ((e.permCongr σ) i)))
    (fun τ => if hasCycleOfLen k τ then (0 : S)
      else ((τ.sign : Int) : S) * ∏ i : Fin n, M (e.symm i) (e.symm (τ i))) (fun _ => rfl)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hiff := hasCycleOfLen_permCongr e k σ
  by_cases hc : hasCycleOfLenP k σ
  · have hbt : hasCycleOfLen k (e.permCongr σ) = true := hiff.mpr hc
    simp [hbt, hc]
  · have hbf : hasCycleOfLen k (e.permCongr σ) = false := by
      cases hb : hasCycleOfLen k (e.permCongr σ) with
      | false => rfl | true => exact False.elim (hc (hiff.mp hb))
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, hc, not_false_eq_true, sign_permCongr]
    congr 1
    exact (Fintype.prod_equiv e (fun a => M a (σ a))
      (fun i => M (e.symm i) (e.symm ((e.permCongr σ) i))) fun a => by
        simp [Equiv.permCongr_apply]).symm
private def yEdgeVar {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W))
    (u v : Fin B.numVerts) : Option (Fin W) :=
  match B.edgeLabel u v with
  | some (.var idx) => if h : N ≤ idx.val then some ⟨idx.val - N, by omega⟩ else none
  | _ => none
private def yEdgesOf {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) :
    List (Fin B.numVerts × Fin B.numVerts × Fin W) :=
  (List.finRange B.numVerts).flatMap fun u =>
    (List.finRange B.numVerts).filterMap fun v => (yEdgeVar B u v).map fun j => (u, v, j)
private theorem mem_yEdgesOf {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W))
    (u v : Fin B.numVerts) (j : Fin W) :
    (u, v, j) ∈ yEdgesOf B ↔ yEdgeVar B u v = some j := by
  simp only [yEdgesOf, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨u', v', j', hj', heq⟩; cases heq; exact hj'
  · intro h; exact ⟨u, v, j, h, rfl⟩
private theorem yEdgesOf_uv_nodup {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) :
    ((yEdgesOf B).map fun t => (t.1, t.2.1)).Nodup := by
  have hmap : ((yEdgesOf B).map fun t => (t.1, t.2.1)) =
      (List.finRange B.numVerts).flatMap fun u =>
        ((List.finRange B.numVerts).filter fun v => (yEdgeVar B u v).isSome).map fun v => (u, v) := by
    simp only [yEdgesOf, List.map_flatMap]; congr 1; funext u
    induction List.finRange B.numVerts with
    | nil => rfl
    | cons v vs ih =>
        dsimp only [List.filterMap_cons, List.filter_cons]
        cases hy : yEdgeVar B u v with
        | none => simp [hy, ih]
        | some j => simp [hy, ih]
  rw [hmap, List.nodup_flatMap]
  refine ⟨fun u _ => ((List.nodup_finRange _).filter _).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
  exact (List.nodup_finRange _).imp fun hne x hx1 hx2 => by
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, heq⟩ := hx2; exact hne (Prod.mk.inj heq).1.symm
private theorem yEdgesOf_length_le {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) :
    (yEdgesOf B).length ≤ B.numVerts * B.numVerts := by
  have hnd : ((yEdgesOf B).map fun t => (t.1, t.2.1)).Nodup := yEdgesOf_uv_nodup B
  have h1 : (yEdgesOf B).length = ((yEdgesOf B).map fun t => (t.1, t.2.1)).length := by simp
  have h2 : ((yEdgesOf B).map fun t => (t.1, t.2.1)).length ≤
      Fintype.card (Fin B.numVerts × Fin B.numVerts) := by
    rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ _
  rw [Fintype.card_prod, Fintype.card_fin] at h2; omega
private abbrev gU {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W))
    (g : Fin (yEdgesOf B).length) : Fin B.numVerts := ((yEdgesOf B).get g).1
private abbrev gV {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W))
    (g : Fin (yEdgesOf B).length) : Fin B.numVerts := ((yEdgesOf B).get g).2.1
private abbrev gJ {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W))
    (g : Fin (yEdgesOf B).length) : Fin W := ((yEdgesOf B).get g).2.2
private theorem gUV_inj {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W))
    {g₁ g₂ : Fin (yEdgesOf B).length} (hu : gU B g₁ = gU B g₂) (hv : gV B g₁ = gV B g₂) : g₁ = g₂ := by
  let l := (yEdgesOf B).map fun t => (t.1, t.2.1)
  have hnd := List.nodup_iff_injective_getElem.mp (yEdgesOf_uv_nodup B)
  have h1 : l[g₁.val]'(by simp [l, g₁.isLt]) = l[g₂.val]'(by simp [l, g₂.isLt]) := by
    simp only [l, List.getElem_map]
    exact Prod.ext (by simpa [gU, List.get_eq_getElem] using hu) (by simpa [gV, List.get_eq_getElem] using hv)
  have heq := @hnd ⟨g₁.val, by simp [g₁.isLt]⟩ ⟨g₂.val, by simp [g₂.isLt]⟩ h1
  exact Fin.ext (congrArg (Fin.val : Fin l.length → Nat) heq)
private theorem g_yEdgeVar {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W))
    (g : Fin (yEdgesOf B).length) : yEdgeVar B (gU B g) (gV B g) = some (gJ B g) :=
  (mem_yEdgesOf B _ _ _).mp (List.get_mem (yEdgesOf B) g)
private theorem g_edgeLabel {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W))
    (g : Fin (yEdgesOf B).length) :
    B.edgeLabel (gU B g) (gV B g) = some (.var ⟨N + (gJ B g).val, by have := (gJ B g).isLt; omega⟩) := by
  have h := g_yEdgeVar B g; unfold yEdgeVar at h
  cases hl : B.edgeLabel (gU B g) (gV B g) with
  | none => rw [hl] at h; cases h
  | some a =>
      cases a with
      | const _ => rw [hl] at h; cases h
      | var idx =>
          rw [hl] at h; dsimp only at h
          split_ifs at h with hge
          · have hgj : (gJ B g).val = idx.val - N := congrArg Fin.val (Option.some.inj h).symm
            congr 2; apply Fin.ext; dsimp; omega
private theorem g_layer {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W))
    (g : Fin (yEdgesOf B).length) : B.layer (gV B g) = B.layer (gU B g) + 1 :=
  B.hLayer _ _ _ (g_edgeLabel B g)
private theorem g_lt {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W))
    (g : Fin (yEdgesOf B).length) : (gU B g).val < (gV B g).val :=
  B.hTopo _ _ _ (g_edgeLabel B g)
private theorem exists_gad_of_yEdgeVar {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W))
    {u v : Fin B.numVerts} {j : Fin W} (h : yEdgeVar B u v = some j) :
    ∃ g : Fin (yEdgesOf B).length, gU B g = u ∧ gV B g = v ∧ gJ B g = j := by
  obtain ⟨g, heq⟩ := List.mem_iff_get.mp ((mem_yEdgesOf B u v j).mpr h)
  exact ⟨g, congrArg Prod.fst heq, congrArg (fun t => t.2.1) heq, congrArg (fun t => t.2.2) heq⟩
private def occList {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) (j : Fin W) :
    List (Fin (yEdgesOf B).length) :=
  (List.finRange (yEdgesOf B).length).filter fun g => gJ B g == j
private def occCount {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) (j : Fin W) : Nat :=
  (occList B j).length
private theorem mem_occList {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W))
    (j : Fin W) (g : Fin (yEdgesOf B).length) : g ∈ occList B j ↔ gJ B g = j := by
  simp [occList]
private theorem occList_nodup {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) (j : Fin W) :
    (occList B j).Nodup := (List.nodup_finRange _).filter _
private def slotOfGad {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W))
    (g : Fin (yEdgesOf B).length) : Fin (occCount B (gJ B g)) :=
  ⟨(occList B (gJ B g)).idxOf g, List.idxOf_lt_length_iff.mpr ((mem_occList B _ _).mpr rfl)⟩
private def gadOfSlot {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W))
    (j : Fin W) (r : Fin (occCount B j)) : Fin (yEdgesOf B).length :=
  (occList B j).get r
private theorem gadOfSlot_slotOfGad {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W))
    (g : Fin (yEdgesOf B).length) : gadOfSlot B (gJ B g) (slotOfGad B g) = g := by
  let l := occList B (gJ B g)
  have h1 : gadOfSlot B (gJ B g) (slotOfGad B g) =
      l[l.idxOf g]'(List.idxOf_lt_length_iff.mpr ((mem_occList B _ _).mpr rfl)) := rfl
  rw [h1]; exact List.getElem_idxOf _
private theorem gJ_gadOfSlot {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W))
    (j : Fin W) (r : Fin (occCount B j)) : gJ B (gadOfSlot B j r) = j :=
  (mem_occList B j _).mp (List.get_mem (occList B j) r)
private theorem slotOfGad_gadOfSlot {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W))
    (j : Fin W) (r : Fin (occCount B j)) :
    (slotOfGad B (gadOfSlot B j r)).val = r.val := by
  have hj := gJ_gadOfSlot B j r
  let l := occList B j
  have h1 : (occList B (gJ B (gadOfSlot B j r))).idxOf (gadOfSlot B j r) = l.idxOf (l[r.val]'r.isLt) := by
    rw [hj]; rfl
  have hnd := List.nodup_iff_injective_getElem.mp (occList_nodup B j)
  have hlt : l.idxOf (l[r.val]'r.isLt) < l.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem r.isLt)
  have heq := @hnd ⟨l.idxOf (l[r.val]'r.isLt), hlt⟩ ⟨r.val, r.isLt⟩ (List.getElem_idxOf hlt)
  dsimp only [slotOfGad]; rw [h1]; exact congrArg Fin.val heq
private def gadSlotEquiv {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) :
    Fin (yEdgesOf B).length ≃ (j : Fin W) × Fin (occCount B j) where
  toFun g := ⟨gJ B g, slotOfGad B g⟩
  invFun jr := gadOfSlot B jr.1 jr.2
  left_inv g := gadOfSlot_slotOfGad B g
  right_inv jr := by
    obtain ⟨j, r⟩ := jr
    dsimp only
    have hj := gJ_gadOfSlot B j r
    have hcard : occCount B (gJ B (gadOfSlot B j r)) = occCount B j := congrArg (occCount B) hj
    exact Sigma.ext hj ((Fin.heq_ext_iff hcard).mpr (slotOfGad_gadOfSlot B j r))
private theorem sum_occCount_eq {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) :
    ∑ j : Fin W, occCount B j = (yEdgesOf B).length := by
  have h := Fintype.card_congr (gadSlotEquiv B)
  simpa [Fintype.card_sigma, Fintype.card_fin] using h.symm
/-- Structured vertex type of the `CL24` graph `G_{B, k}` constructed from a `UniformSimpleABP`
`B` and forbidden cycle length `k ≥ 2`: ABP vertices (`abp`), feedback vertex (`alpha`),
rosette backbone (`rosMain`, length `occ(j) + k + 1`), rosette detours (`rosDet`), and
partial-iff gadgets `H_k` (`gad`, `2k - 1` vertices per `y`-edge). -/
inductive CL24Vert (V W E k : Nat) (m : Fin W → Nat) : Type where
  | abp (u : Fin V)
  | alpha
  | rosMain (j : Fin W) (i : Fin (m j + k + 1))
  | rosDet (j : Fin W) (r : Fin (m j))
  | gad (g : Fin E) (a : Fin (2 * k - 1))
  deriving DecidableEq
private def cl24VertEquiv (V W E k : Nat) (m : Fin W → Nat) :
    CL24Vert V W E k m ≃
      Fin V ⊕ Unit ⊕ ((j : Fin W) × Fin (m j + k + 1)) ⊕ ((j : Fin W) × Fin (m j)) ⊕
        (Fin E × Fin (2 * k - 1)) where
  toFun
    | .abp u => Sum.inl u
    | .alpha => Sum.inr (Sum.inl ())
    | .rosMain j i => Sum.inr (Sum.inr (Sum.inl ⟨j, i⟩))
    | .rosDet j r => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, r⟩)))
    | .gad g a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (g, a))))
  invFun
    | Sum.inl u => .abp u
    | Sum.inr (Sum.inl ()) => .alpha
    | Sum.inr (Sum.inr (Sum.inl ⟨j, i⟩)) => .rosMain j i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, r⟩))) => .rosDet j r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (g, a)))) => .gad g a
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with u | ⟨⟩ | ⟨j, i⟩ | ⟨j, r⟩ | ⟨g, a⟩ <;> rfl
private instance instFintypeCL24Vert (V W E k : Nat) (m : Fin W → Nat) :
    Fintype (CL24Vert V W E k m) :=
  Fintype.ofEquiv _ (cl24VertEquiv V W E k m).symm
private theorem card_cl24Vert {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) (k : Nat) :
    Fintype.card (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)) =
      B.numVerts + 1 + (∑ j : Fin W, (occCount B j + k + 1)) +
        (yEdgesOf B).length + (yEdgesOf B).length * (2 * k - 1) := by
  have h := Fintype.card_congr (cl24VertEquiv B.numVerts W (yEdgesOf B).length k (occCount B))
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Fintype.card_sigma,
    Fintype.card_prod, sum_occCount_eq] at h
  rw [h]; omega
/-- Global normalization sign placed on the feedback edge `(.alpha, .abp B.srcVert)` so every
non-crossing cycle cover contributes its exact `B.pathWeight` with coefficient `+1`. -/
def cl24GlobalSign (R : Type) [CommRing R] {N W : Nat} (B : UniformSimpleABP R (N + W)) (k : Nat) : R :=
  (-1 : R) ^ ((B.len + 1) + (yEdgesOf B).length +
    ∑ j : Fin W, (occCount B j + k + 1 + occCount B j - 1))
/-- Atomic `PProjAtom R N` adjacency matrix of the `CL24` graph `G_{B, k}`: contains only constants
and `x`-variables (`Fin N`), implements the repaired rosette `R(occ(j) + k + 1, occ(j))` and the
corrected partial-iff gadget `H_k` with `w(u', a_2) = 1`. -/
def cl24GraphAtom {R : Type} [CommRing R] {N W : Nat} (B : UniformSimpleABP R (N + W)) (k : Nat) :
    CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B) →
    CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B) → PProjAtom R N
  | .abp u, .abp v =>
      if u = v then .const 1
      else match yEdgeVar B u v with
        | some _ => .const 0
        | none => match B.edgeLabel u v with
          | some (.const c) => .const c
          | some (.var idx) => if h : idx.val < N then .var ⟨idx.val, h⟩ else .const 0
          | none => .const 0
  | .abp u, .alpha => if u = B.snkVert then .const 1 else .const 0
  | .alpha, .abp v => if v = B.srcVert then .const (cl24GlobalSign R B k) else .const 0
  | .abp u, .gad g a => if u = gU B g ∧ a.val = 0 then .const 1 else .const 0
  | .gad g a, .abp v => if v = gV B g ∧ a.val = 0 then .const 1 else .const 0
  | .rosMain j i, .rosMain j' i' =>
      if j = j' then
        if i.val = i'.val then (if i.val = 0 then .const 1 else .const (-1))
        else if i'.val = (i.val + 1) % (occCount B j + k + 1) then .const 1
        else .const 0
      else .const 0
  | .rosMain j i, .rosDet j' r => if j = j' ∧ i.val = r.val then .const 1 else .const 0
  | .rosDet j r, .rosDet j' r' => if j = j' ∧ r.val = r'.val then .const (-1) else .const 0
  | .rosDet j r, .gad g a =>
      if gJ B g = j ∧ (slotOfGad B g).val = r.val ∧ a.val = 1 then .const 1 else .const 0
  | .gad g a, .rosMain j i =>
      if gJ B g = j ∧ a.val = 1 ∧ i.val = (slotOfGad B g).val + 1 then .const 1 else .const 0
  | .gad g a, .gad g' b =>
      if g = g' then
        if a.val = 0 ∧ b.val = 1 then .const (-1)
        else if a.val = 0 ∧ b.val = k then .const 1
        else if a.val = k ∧ b.val = 1 then .const 1
        else if 1 ≤ a.val ∧ b.val = a.val + 1 then .const 1
        else if a.val = 2 * k - 2 ∧ b.val = 0 then .const 1
        else if 2 ≤ a.val ∧ a.val = b.val then (if a.val = k then .const (-1) else .const 1)
        else .const 0
      else .const 0
  | _, _ => .const 0
private def cl24HasEdge {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) (k : Nat) :
    CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B) →
    CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B) → Prop
  | .abp u, .abp v => u = v ∨ ((B.edgeLabel u v).isSome = true ∧ yEdgeVar B u v = none)
  | .abp u, .alpha => u = B.snkVert
  | .alpha, .abp v => v = B.srcVert
  | .abp u, .gad g a => u = gU B g ∧ a.val = 0
  | .gad g a, .abp v => v = gV B g ∧ a.val = 0
  | .rosMain j i, .rosMain j' i' =>
      j = j' ∧ (i.val = i'.val ∨ i'.val = (i.val + 1) % (occCount B j + k + 1))
  | .rosMain j i, .rosDet j' r => j = j' ∧ i.val = r.val
  | .rosDet j r, .rosDet j' r' => j = j' ∧ r.val = r'.val
  | .rosDet j r, .gad g a => gJ B g = j ∧ (slotOfGad B g).val = r.val ∧ a.val = 1
  | .gad g a, .rosMain j i => gJ B g = j ∧ a.val = 1 ∧ i.val = (slotOfGad B g).val + 1
  | .gad g a, .gad g' b =>
      g = g' ∧ ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 0 ∧ b.val = k) ∨ (a.val = k ∧ b.val = 1) ∨
        (1 ≤ a.val ∧ b.val = a.val + 1) ∨ (a.val = 2 * k - 2 ∧ b.val = 0) ∨ (2 ≤ a.val ∧ a.val = b.val))
  | _, _ => False
private theorem cl24GraphAtom_zero_of_not_edge {R S : Type} [CommRing R] [CommRing S] {N W : Nat}
    (B : UniformSimpleABP R (N + W)) (k : Nat) (ι : R →+* S) (x : Fin N → S)
    (u v : CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)) (h : ¬ cl24HasEdge B k u v) :
    (cl24GraphAtom B k u v).eval ι x = 0 := by
  rcases u with u | _ | ⟨j, i⟩ | ⟨j, r⟩ | ⟨g, a⟩ <;> rcases v with v | _ | ⟨j', i'⟩ | ⟨j', r'⟩ | ⟨g', b⟩ <;>
    dsimp only [cl24GraphAtom, cl24HasEdge] at h ⊢
  all_goals try exact map_zero ι
  · by_cases huv : u = v
    · exact False.elim (h (Or.inl huv))
    · rw [ite_eq_right huv]
      cases hy : yEdgeVar B u v with
      | some _ => exact map_zero ι
      | none =>
          cases hl : B.edgeLabel u v with
          | none => exact map_zero ι
          | some a => exact False.elim (h (Or.inr ⟨by simp [hl], hy⟩))
  · rw [ite_eq_right h]; exact map_zero ι
  · rw [ite_eq_right h]; exact map_zero ι
  · rw [ite_eq_right h]; exact map_zero ι
  · by_cases h1 : j = j'
    · have h2 : i.val ≠ i'.val := fun h2 => h ⟨h1, Or.inl h2⟩
      have h3 : i'.val ≠ (i.val + 1) % (occCount B j + k + 1) := fun h3 => h ⟨h1, Or.inr h3⟩
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]; exact map_zero ι
    · rw [ite_eq_right h1]; exact map_zero ι
  · rw [ite_eq_right h]; exact map_zero ι
  · rw [ite_eq_right h]; exact map_zero ι
  · rw [ite_eq_right h]; exact map_zero ι
  · rw [ite_eq_right h]; exact map_zero ι
  · rw [ite_eq_right h]; exact map_zero ι
  · by_cases h0 : g = g'
    · have h1 : ¬ (a.val = 0 ∧ b.val = 1) := fun c => h ⟨h0, Or.inl c⟩
      have h2 : ¬ (a.val = 0 ∧ b.val = k) := fun c => h ⟨h0, Or.inr (Or.inl c)⟩
      have h3 : ¬ (a.val = k ∧ b.val = 1) := fun c => h ⟨h0, Or.inr (Or.inr (Or.inl c))⟩
      have h4 : ¬ (1 ≤ a.val ∧ b.val = a.val + 1) := fun c => h ⟨h0, Or.inr (Or.inr (Or.inr (Or.inl c)))⟩
      have h5 : ¬ (a.val = 2 * k - 2 ∧ b.val = 0) := fun c => h ⟨h0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c))))⟩
      have h6 : ¬ (2 ≤ a.val ∧ a.val = b.val) := fun c => h ⟨h0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr c))))⟩
      rw [ite_eq_left h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
        ite_eq_right h5, ite_eq_right h6]; exact map_zero ι
    · rw [ite_eq_right h0]; exact map_zero ι
private def cl24InSupp {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) (k : Nat)
    (σ : Equiv.Perm (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B))) : Prop :=
  ¬ hasCycleOfLenP k σ ∧ ∀ v, cl24HasEdge B k v (σ v)
private theorem perm_cut_flow_eq {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun v : α => P v ∧ ¬ P (σ v)).card =
      (Finset.univ.filter fun v : α => ¬ P v ∧ P (σ v)).card := by
  have h1 : (Finset.univ.filter P).card = (Finset.univ.filter fun v => P (σ v)).card := by
    refine Finset.card_bij (fun v _ => σ.symm v) (fun v hv => ?_) (fun _ _ _ _ h => σ.symm.injective h)
      (fun v hv => ⟨σ v, by simpa using hv, by simp⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hv ⊢; exact hv
  have hs1 : (Finset.univ.filter P).card =
      (Finset.univ.filter fun v => P v ∧ P (σ v)).card +
      (Finset.univ.filter fun v => P v ∧ ¬ P (σ v)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
    · rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; exact h2.2 h1.2
  have hs2 : (Finset.univ.filter fun v => P (σ v)).card =
      (Finset.univ.filter fun v => P v ∧ P (σ v)).card +
      (Finset.univ.filter fun v => ¬ P v ∧ P (σ v)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
    · rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; exact h2.1 h1.1
  omega
private theorem hasCycleOfLenP_of_cycleFn {α : Type*} {k : Nat} (hk : 1 ≤ k) (σ : Equiv.Perm α)
    (f : Fin k → α) (hf_inj : Function.Injective f)
    (hf_step : ∀ i : Fin k, σ (f i) = f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) :
    hasCycleOfLenP k σ := by
  have hpow : ∀ r : Nat, (σ ^ r) (f ⟨0, by omega⟩) = f ⟨r % k, Nat.mod_lt _ (by omega)⟩ := by
    intro r; induction r with
    | zero => simp
    | succ r ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, hf_step]; congr 1; apply Fin.ext; dsimp
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  refine ⟨by omega, f ⟨0, by omega⟩, ?_, fun r hr0 hrk h => ?_⟩
  · rw [hpow]; congr 1; apply Fin.ext; simp
  · rw [hpow] at h; have heq := congrArg Fin.val (hf_inj h); dsimp at heq
    rw [Nat.mod_eq_of_lt hrk] at heq; omega
private def isGadIn0 {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) (k : Nat) (hk : 2 ≤ k)
    (σ : Equiv.Perm (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)))
    (g : Fin (yEdgesOf B).length) : Prop :=
  σ (.abp (gU B g)) = .gad g ⟨0, by omega⟩
private def isGadOut0 {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) (k : Nat) (hk : 2 ≤ k)
    (σ : Equiv.Perm (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)))
    (g : Fin (yEdgesOf B).length) : Prop :=
  σ (.gad g ⟨0, by omega⟩) = .abp (gV B g)
private def isGadIn1 {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) (k : Nat) (hk : 2 ≤ k)
    (σ : Equiv.Perm (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)))
    (g : Fin (yEdgesOf B).length) : Prop :=
  σ (.rosDet (gJ B g) (slotOfGad B g)) = .gad g ⟨1, by omega⟩
private def isGadOut1 {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) (k : Nat) (hk : 2 ≤ k)
    (σ : Equiv.Perm (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)))
    (g : Fin (yEdgesOf B).length) : Prop :=
  σ (.gad g ⟨1, by omega⟩) = .rosMain (gJ B g) ⟨(slotOfGad B g).val + 1, by have := (slotOfGad B g).isLt; omega⟩
private def IsMode1 {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) (k : Nat) (hk : 2 ≤ k)
    (σ : Equiv.Perm (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)))
    (g : Fin (yEdgesOf B).length) : Prop :=
  ∀ a : Fin (2 * k - 1), σ (.gad g a) = .gad g ⟨(a.val + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩
private def IsMode4 {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) (k : Nat) (hk : 2 ≤ k)
    (σ : Equiv.Perm (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)))
    (g : Fin (yEdgesOf B).length) : Prop :=
  isGadIn0 B k hk σ g ∧ isGadOut0 B k hk σ g ∧ isGadIn1 B k hk σ g ∧ isGadOut1 B k hk σ g ∧
    ∀ a : Fin (2 * k - 1), 2 ≤ a.val → σ (.gad g a) = .gad g a
private def IsMode5a {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) (k : Nat) (hk : 2 ≤ k)
    (σ : Equiv.Perm (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)))
    (g : Fin (yEdgesOf B).length) : Prop :=
  isGadIn0 B k hk σ g ∧ isGadOut1 B k hk σ g ∧
    σ (.gad g ⟨0, by omega⟩) = .gad g ⟨1, by omega⟩ ∧
    ∀ a : Fin (2 * k - 1), 2 ≤ a.val → σ (.gad g a) = .gad g a
private def IsMode5b {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) (k : Nat) (hk : 2 ≤ k)
    (σ : Equiv.Perm (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)))
    (g : Fin (yEdgesOf B).length) : Prop :=
  isGadIn0 B k hk σ g ∧ isGadOut1 B k hk σ g ∧
    σ (.gad g ⟨0, by omega⟩) = .gad g ⟨k, by omega⟩ ∧
    σ (.gad g ⟨k, by omega⟩) = .gad g ⟨1, by omega⟩ ∧
    ∀ a : Fin (2 * k - 1), 2 ≤ a.val → a.val ≠ k → σ (.gad g a) = .gad g a
private def IsMode5 {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) (k : Nat) (hk : 2 ≤ k)
    (σ : Equiv.Perm (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)))
    (g : Fin (yEdgesOf B).length) : Prop :=
  IsMode5a B k hk σ g ∨ IsMode5b B k hk σ g
private def IsMode6 {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) (k : Nat) (hk : 2 ≤ k)
    (σ : Equiv.Perm (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)))
    (g : Fin (yEdgesOf B).length) : Prop :=
  isGadOut0 B k hk σ g ∧ isGadIn1 B k hk σ g ∧
    (∀ a : Fin (2 * k - 1), 1 ≤ a.val → (hlt : a.val < 2 * k - 2) → σ (.gad g a) = .gad g ⟨a.val + 1, by omega⟩) ∧
    σ (.gad g ⟨2 * k - 2, by omega⟩) = .gad g ⟨0, by omega⟩
private theorem cl24_gadget_modes {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W))
    {k : Nat} (hk : 2 ≤ k)
    {σ : Equiv.Perm (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B))}
    (hσ : cl24InSupp B k σ) (g : Fin (yEdgesOf B).length) :
    IsMode1 B k hk σ g ∨ IsMode4 B k hk σ g ∨ IsMode5a B k hk σ g ∨
      IsMode5b B k hk σ g ∨ IsMode6 B k hk σ g := by
  classical
  let a0 : Fin (2 * k - 1) := ⟨0, by omega⟩
  let a1 : Fin (2 * k - 1) := ⟨1, by omega⟩
  let ak : Fin (2 * k - 1) := ⟨k, by omega⟩
  let alast : Fin (2 * k - 1) := ⟨2 * k - 2, by omega⟩
  have hEdge := hσ.2
  have hge2_out : ∀ a : Fin (2 * k - 1), 2 ≤ a.val → ∃ b, σ (.gad g a) = .gad g b := fun a ha => by
    have he := hEdge (.gad g a)
    cases hv : σ (.gad g a) with
    | gad g' b => rw [hv] at he; dsimp only [cl24HasEdge] at he; exact ⟨b, by rw [he.1]⟩
    | abp u => rw [hv] at he; dsimp only [cl24HasEdge] at he; omega
    | rosMain j i => rw [hv] at he; dsimp only [cl24HasEdge] at he; omega
    | alpha | rosDet _ _ => rw [hv] at he; cases he
  have hge2_in : ∀ a : Fin (2 * k - 1), 2 ≤ a.val → ∃ b, σ.symm (.gad g a) = .gad g b := fun a ha => by
    have he := hEdge (σ.symm (.gad g a)); rw [Equiv.apply_symm_apply] at he
    cases hv : σ.symm (.gad g a) with
    | gad g' b => rw [hv] at he; dsimp only [cl24HasEdge] at he; exact ⟨b, by rw [he.1]⟩
    | abp u => rw [hv] at he; dsimp only [cl24HasEdge] at he; omega
    | rosDet j r => rw [hv] at he; dsimp only [cl24HasEdge] at he; omega
    | alpha | rosMain _ _ => rw [hv] at he; cases he
  have ha0_out : isGadOut0 B k hk σ g ∨ σ (.gad g a0) = .gad g a1 ∨ σ (.gad g a0) = .gad g ak := by
    have he := hEdge (.gad g a0)
    cases hv : σ (.gad g a0) with
    | abp v =>
        rw [hv] at he; dsimp only [cl24HasEdge] at he
        exact Or.inl (by dsimp only [isGadOut0]; rw [hv, he.1])
    | gad g' b =>
        rw [hv] at he; dsimp only [cl24HasEdge, a0] at he
        rcases he with ⟨rfl, h1 | h2 | h3 | h4 | h5 | h6⟩
        · exact Or.inr (Or.inl (by congr 1; exact Fin.ext h1.2))
        · exact Or.inr (Or.inr (by congr 1; exact Fin.ext h2.2))
        · omega
        · omega
        · omega
        · omega
    | rosMain _ _ => rw [hv] at he; dsimp only [cl24HasEdge, a0] at he; omega
    | alpha | rosDet _ _ => rw [hv] at he; cases he
  have ha0_in : isGadIn0 B k hk σ g ∨ σ (.gad g alast) = .gad g a0 := by
    have he := hEdge (σ.symm (.gad g a0)); rw [Equiv.apply_symm_apply] at he
    cases hv : σ.symm (.gad g a0) with
    | abp u =>
        rw [hv] at he; dsimp only [cl24HasEdge, a0] at he
        exact Or.inl (by dsimp only [isGadIn0]; rw [← he.1, ← hv, Equiv.apply_symm_apply])
    | gad g' b =>
        rw [hv] at he; dsimp only [cl24HasEdge, a0] at he
        rcases he with ⟨rfl, h1 | h2 | h3 | h4 | h5 | h6⟩
        · omega
        · omega
        · omega
        · omega
        · exact Or.inr (by have hb : b = alast := Fin.ext h5.1; rw [← hb, ← hv, Equiv.apply_symm_apply])
        · omega
    | rosDet _ _ => rw [hv] at he; dsimp only [cl24HasEdge, a0] at he; omega
    | alpha | rosMain _ _ => rw [hv] at he; cases he
  have ha1_out : isGadOut1 B k hk σ g ∨ σ (.gad g a1) = .gad g ⟨2, by omega⟩ := by
    have he := hEdge (.gad g a1)
    cases hv : σ (.gad g a1) with
    | rosMain j i =>
        rw [hv] at he; dsimp only [cl24HasEdge, a1] at he
        rcases he with ⟨rfl, _, hi⟩
        exact Or.inl (by dsimp only [isGadOut1]; rw [hv]; congr 1; exact Fin.ext hi)
    | gad g' b =>
        rw [hv] at he; dsimp only [cl24HasEdge, a1] at he
        rcases he with ⟨rfl, h1 | h2 | h3 | h4 | h5 | h6⟩
        · omega
        · omega
        · omega
        · exact Or.inr (by congr 1; exact Fin.ext (by dsimp; omega))
        · omega
        · omega
    | abp _ => rw [hv] at he; dsimp only [cl24HasEdge, a1] at he; omega
    | alpha | rosDet _ _ => rw [hv] at he; cases he
  have ha1_in : isGadIn1 B k hk σ g ∨ σ (.gad g a0) = .gad g a1 ∨ σ (.gad g ak) = .gad g a1 := by
    have he := hEdge (σ.symm (.gad g a1)); rw [Equiv.apply_symm_apply] at he
    cases hv : σ.symm (.gad g a1) with
    | rosDet j r =>
        rw [hv] at he; dsimp only [cl24HasEdge, a1] at he
        rcases he with ⟨rfl, hr, _⟩
        have hr' : r = slotOfGad B g := Fin.ext hr.symm
        exact Or.inl (by dsimp only [isGadIn1]; rw [← hr', ← hv, Equiv.apply_symm_apply])
    | gad g' b =>
        rw [hv] at he; dsimp only [cl24HasEdge, a1] at he
        rcases he with ⟨rfl, h1 | h2 | h3 | h4 | h5 | h6⟩
        · exact Or.inr (Or.inl (by have hb : b = a0 := Fin.ext h1.1; rw [← hb, ← hv, Equiv.apply_symm_apply]))
        · omega
        · exact Or.inr (Or.inr (by have hb : b = ak := Fin.ext h3.1; rw [← hb, ← hv, Equiv.apply_symm_apply]))
        · omega
        · omega
        · omega
    | abp _ => rw [hv] at he; dsimp only [cl24HasEdge, a1] at he; omega
    | alpha | rosMain _ _ => rw [hv] at he; cases he
  have hfix : ∀ (skipK : Bool),
      (σ (.gad g a1) ≠ .gad g ⟨2, by omega⟩) →
      (skipK = false → σ (.gad g a0) ≠ .gad g ak) →
      (skipK = true → σ (.gad g ak) = .gad g a1) →
      ∀ a : Fin (2 * k - 1), 2 ≤ a.val → (skipK = true → a.val ≠ k) → σ (.gad g a) = .gad g a := by
    intro skipK h1no h0no hk1
    have hrec : ∀ t (ht : t < 2 * k - 1), 2 ≤ t → (skipK = true → t ≠ k) →
        σ (.gad g ⟨t, ht⟩) = .gad g ⟨t, ht⟩ := by
      intro t; induction t with
      | zero => intro _ h2; omega
      | succ t ih =>
          intro ht h2 hnk
          obtain ⟨b, hb⟩ := hge2_in ⟨t + 1, ht⟩ h2
          have he := hEdge (σ.symm (.gad g ⟨t + 1, ht⟩))
          rw [Equiv.apply_symm_apply, hb] at he; dsimp only [cl24HasEdge] at he
          have hb_eq : b = ⟨t + 1, ht⟩ := by
            rcases he.2 with h1 | h2' | h3 | h4 | h5 | h6
            · omega
            · cases skipK with
              | false =>
                  have : σ (.gad g a0) = .gad g ak := by
                    have hb0 : b = a0 := Fin.ext h2'.1
                    rw [← hb0, ← hb, Equiv.apply_symm_apply]; congr 1; exact Fin.ext h2'.2
                  exact False.elim (h0no rfl this)
              | true => exact False.elim (hnk rfl h2'.2)
            · omega
            · have hbval : b.val = t := by omega
              have hbt : b = ⟨t, by omega⟩ := Fin.ext hbval
              by_cases ht1 : t = 1
              · subst ht1
                have hbt1 : b = a1 := Fin.ext hbval
                exact False.elim (h1no (by rw [← hbt1, ← hb, Equiv.apply_symm_apply]))
              · by_cases htk : skipK = true ∧ t = k
                · have : σ (.gad g ak) = .gad g ⟨t + 1, ht⟩ := by
                    have hbk : b = ak := Fin.ext (by dsimp [ak]; omega)
                    rw [← hbk, ← hb, Equiv.apply_symm_apply]
                  rw [hk1 htk.1] at this; injection this with _ h'; have := congrArg Fin.val h'
                  dsimp [a1] at this; omega
                · have hi := ih (by omega) (by omega) (fun hs h => htk ⟨hs, h⟩)
                  have : σ (.gad g ⟨t, by omega⟩) = .gad g ⟨t + 1, ht⟩ := by
                    rw [← hbt, ← hb, Equiv.apply_symm_apply]
                  rw [hi] at this; injection this with _ h'; have := congrArg Fin.val h'; dsimp at this; omega
            · omega
            · exact Fin.ext h6.2
          conv_lhs => rw [← hb_eq, ← hb]
          exact Equiv.apply_symm_apply _ _
    intro a ha hnk; exact hrec a.val a.isLt ha hnk
  have hchain : ∀ (bound : Nat), bound ≤ 2 * k - 1 →
      σ (.gad g a1) = .gad g ⟨2, by omega⟩ →
      (k < bound → σ (.gad g ak) ≠ .gad g a1) →
      (bound = 2 * k - 1 → σ (.gad g alast) = .gad g a0) →
      ∀ t (ht : t < bound), 1 ≤ t → (hlt : t < 2 * k - 2) →
        σ (.gad g ⟨t, by omega⟩) = .gad g ⟨t + 1, by omega⟩ := by
    intro bound hbd h12 hkne1 hlast t
    induction t with
    | zero => intro _ h1; omega
    | succ t ih =>
        intro ht _ hlt
        cases t with
        | zero => exact h12
        | succ t =>
            have hprev := ih (by omega) (by omega) (by omega)
            have ht2lt : t + 2 < 2 * k - 1 := by omega
            obtain ⟨b, hb⟩ := hge2_out ⟨t + 2, ht2lt⟩ (by dsimp; omega)
            have he := hEdge (.gad g ⟨t + 2, by omega⟩); rw [hb] at he
            dsimp only [cl24HasEdge] at he
            have hns : b.val ≠ t + 2 := fun h => by
              have h1 : σ (.gad g ⟨t + 2, by omega⟩) = .gad g ⟨t + 2, by omega⟩ := by
                rw [hb]; congr 1; exact Fin.ext h
              have := σ.injective (hprev.trans h1.symm); injection this with _ h2
              have := congrArg Fin.val h2; dsimp at this; omega
            rcases he.2 with h1 | h2 | h3 | h4 | h5 | h6
            · omega
            · omega
            · exact False.elim (hkne1 (by omega) (by
                have hk' : ak = ⟨t + 2, ht2lt⟩ := Fin.ext h3.1.symm
                rw [hk', hb]; congr 1; exact Fin.ext h3.2))
            · rw [hb]; congr 1; exact Fin.ext h4.2
            · omega
            · exact False.elim (hns h6.2.symm)
  have hkill_1k : σ (.gad g a1) = .gad g ⟨2, by omega⟩ → σ (.gad g ak) = .gad g a1 → False := by
    intro h12 hk1
    have hch := hchain k (by omega) h12 (fun h => by omega) (fun h => by omega)
    apply hσ.1
    refine hasCycleOfLenP_of_cycleFn (by omega) σ (fun i : Fin k => .gad g ⟨i.val + 1, by omega⟩)
      (fun i j h => by injection h with _ h'; exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega))
      (fun i => ?_)
    by_cases hi : i.val + 1 < k
    · have hst := hch (i.val + 1) hi (by omega) (by omega)
      rw [hst]; congr 1; apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt hi]
    · have hik : i.val + 1 = k := by omega
      have h1 : (⟨i.val + 1, by omega⟩ : Fin (2 * k - 1)) = ak := Fin.ext hik
      rw [h1, hk1]; congr 1; apply Fin.ext; dsimp [a1]; rw [hik, Nat.mod_self]
  have hkill_0k : σ (.gad g a0) = .gad g ak → σ (.gad g ak) ≠ .gad g a1 →
      isGadIn1 B k hk σ g ∨ σ (.gad g a0) = .gad g a1 → σ (.gad g alast) = .gad g a0 → False := by
    intro h0k hkne1 _ hlast
    have hup : ∀ t (ht : t < 2 * k - 2), (hge : k ≤ t) →
        σ (.gad g ⟨t, by omega⟩) = .gad g ⟨t + 1, by omega⟩ := by
      intro t; induction t with
      | zero => intro _ hge; omega
      | succ t ih =>
          intro ht hge
          have hpre : ∃ u, u ≠ .gad g ⟨t + 1, by omega⟩ ∧ σ u = .gad g ⟨t + 1, by omega⟩ := by
            by_cases htk : t + 1 = k
            · refine ⟨.gad g a0, fun h => by
                injection h with _ h'; have := congrArg Fin.val h'; dsimp [a0] at this; omega, ?_⟩
              rw [h0k]; congr 1; exact Fin.ext htk.symm
            · refine ⟨.gad g ⟨t, by omega⟩, fun h => by
                injection h with _ h'; have := congrArg Fin.val h'; dsimp at this; omega, ?_⟩
              exact ih (by omega) (by omega)
          obtain ⟨u, hune, hsu⟩ := hpre
          have ht1lt : t + 1 < 2 * k - 1 := by omega
          obtain ⟨b, hb⟩ := hge2_out ⟨t + 1, ht1lt⟩ (by dsimp; omega)
          have he := hEdge (.gad g ⟨t + 1, by omega⟩); rw [hb] at he; dsimp only [cl24HasEdge] at he
          have hns : b.val ≠ t + 1 := fun h =>
            hune (σ.injective (hsu.trans (by rw [hb]; congr 1; exact Fin.ext h.symm)))
          rcases he.2 with h1 | h2 | h3 | h4 | h5 | h6
          · omega
          · omega
          · exact False.elim (hkne1 (by
              have hk' : ak = ⟨t + 1, ht1lt⟩ := Fin.ext h3.1.symm
              rw [hk', hb]; congr 1; exact Fin.ext h3.2))
          · rw [hb]; congr 1; exact Fin.ext h4.2
          · omega
          · exact False.elim (hns h6.2.symm)
    apply hσ.1
    refine hasCycleOfLenP_of_cycleFn (by omega) σ
      (fun i : Fin k => if i.val = 0 then .gad g a0 else .gad g ⟨k + i.val - 1, by omega⟩)
      (fun i j h => by
        dsimp only at h; split_ifs at h with hi hj hj
        · exact Fin.ext (by omega)
        · injection h with _ h'; have := congrArg Fin.val h'; dsimp [a0] at this; omega
        · injection h with _ h'; have := congrArg Fin.val h'; dsimp [a0] at this; omega
        · injection h with _ h'; have := congrArg Fin.val h'; dsimp at this; exact Fin.ext (by omega))
      (fun i => ?_)
    dsimp only
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte, zero_add, Nat.mod_eq_of_lt (by omega : 1 < k), one_ne_zero]
      exact h0k
    · simp only [hi0, ↓reduceIte]
      by_cases hi1 : i.val + 1 < k
      · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hi1
        have hne0 : (i.val + 1) % k ≠ 0 := by omega
        rw [ite_eq_right hne0, hup (k + i.val - 1) (by omega) (by omega)]
        congr 1; apply Fin.ext; dsimp; omega
      · have hmod : (i.val + 1) % k = 0 := by rw [show i.val + 1 = k by omega, Nat.mod_self]
        rw [ite_eq_left hmod]
        have hl' : (⟨k + i.val - 1, by omega⟩ : Fin (2 * k - 1)) = alast := Fin.ext (by dsimp [alast]; omega)
        rw [hl', hlast]
  have hflow : (if isGadOut0 B k hk σ g then 1 else 0) + (if isGadOut1 B k hk σ g then 1 else 0) =
      (if isGadIn0 B k hk σ g then 1 else 0) + (if isGadIn1 B k hk σ g then 1 else 0) := by
    let Pg : CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B) → Prop :=
      fun v => match v with | .gad g' _ => g' = g | _ => False
    have hf := perm_cut_flow_eq σ Pg
    have hlhs : (Finset.univ.filter fun v => Pg v ∧ ¬ Pg (σ v)).card =
        (if isGadOut0 B k hk σ g then 1 else 0) + (if isGadOut1 B k hk σ g then 1 else 0) := by
      have hsub : Finset.univ.filter (fun v => Pg v ∧ ¬ Pg (σ v)) =
          (if isGadOut0 B k hk σ g then {.gad g a0} else ∅) ∪
          (if isGadOut1 B k hk σ g then {.gad g a1} else ∅) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨hv, hnv⟩
          cases v with
          | gad g' a =>
              dsimp only [Pg] at hv; cases hv
              by_cases ha : a.val = 0
              · have hae : a = a0 := Fin.ext ha; subst hae
                rcases ha0_out with ho | h1 | hk'
                · left; simp [ho]
                · exact False.elim (hnv (by rw [h1]))
                · exact False.elim (hnv (by rw [hk']))
              · by_cases ha1' : a.val = 1
                · have hae : a = a1 := Fin.ext ha1'; subst hae
                  rcases ha1_out with ho | h2
                  · right; simp [ho]
                  · exact False.elim (hnv (by rw [h2]))
                · obtain ⟨b, hb⟩ := hge2_out a (by omega); exact False.elim (hnv (by rw [hb]))
          | abp _ | alpha | rosMain _ _ | rosDet _ _ => cases hv
        · intro hv; rcases hv with h0 | h1
          · split_ifs at h0 with ho
            · rw [Finset.mem_singleton.mp h0]; exact ⟨rfl, by rw [ho]; simp [Pg]⟩
            · cases h0
          · split_ifs at h1 with ho
            · rw [Finset.mem_singleton.mp h1]; exact ⟨rfl, by rw [ho]; simp [Pg]⟩
            · cases h1
      rw [hsub, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · rw [Finset.disjoint_left]; intro v h0 h1
        split_ifs at h0 with ho0 <;> split_ifs at h1 with ho1
        · rw [Finset.mem_singleton.mp h0] at h1; have := Finset.mem_singleton.mp h1
          injection this with _ ha; have := congrArg Fin.val ha; simp [a0, a1] at this
        · cases h1
        · cases h0
        · cases h0
    have hrhs : (Finset.univ.filter fun v => ¬ Pg v ∧ Pg (σ v)).card =
        (if isGadIn0 B k hk σ g then 1 else 0) + (if isGadIn1 B k hk σ g then 1 else 0) := by
      have hsub : Finset.univ.filter (fun v => ¬ Pg v ∧ Pg (σ v)) =
          (if isGadIn0 B k hk σ g then {.abp (gU B g)} else ∅) ∪
          (if isGadIn1 B k hk σ g then {.rosDet (gJ B g) (slotOfGad B g)} else ∅) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨hnv, hv⟩
          cases hsv : σ v with
          | gad g' a =>
              rw [hsv] at hv; dsimp only [Pg] at hv; cases hv
              have he := hEdge v; rw [hsv] at he
              cases v with
              | abp u =>
                  dsimp only [cl24HasEdge] at he
                  have h0 : isGadIn0 B k hk σ g := by
                    dsimp only [isGadIn0]; rw [← he.1, hsv]; congr 1; exact Fin.ext he.2
                  left; rw [ite_eq_left h0, Finset.mem_singleton, he.1]
              | rosDet j r =>
                  dsimp only [cl24HasEdge] at he
                  rcases he with ⟨rfl, hr, ha1'⟩
                  have hr' : r = slotOfGad B g := Fin.ext hr.symm
                  have h1 : isGadIn1 B k hk σ g := by
                    dsimp only [isGadIn1]; rw [← hr', hsv]; congr 1; exact Fin.ext ha1'
                  right; rw [ite_eq_left h1, Finset.mem_singleton, hr']
              | gad g'' b => dsimp only [cl24HasEdge] at he; exact False.elim (hnv he.1)
              | alpha | rosMain _ _ => cases he
          | abp _ | alpha | rosMain _ _ | rosDet _ _ => rw [hsv] at hv; cases hv
        · intro hv; rcases hv with h0 | h1
          · split_ifs at h0 with hi0
            · rw [Finset.mem_singleton.mp h0]; exact ⟨by simp [Pg], by rw [hi0]⟩
            · cases h0
          · split_ifs at h1 with hi1
            · rw [Finset.mem_singleton.mp h1]; exact ⟨by simp [Pg], by rw [hi1]⟩
            · cases h1
      rw [hsub, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · rw [Finset.disjoint_left]; intro v h0 h1
        split_ifs at h0 <;> split_ifs at h1
        · rw [Finset.mem_singleton.mp h0] at h1; cases Finset.mem_singleton.mp h1
        · cases h1
        · cases h0
        · cases h0
    rw [← hlhs, ← hrhs]; exact hf
  by_cases hi0 : isGadIn0 B k hk σ g <;> by_cases ho0 : isGadOut0 B k hk σ g <;>
    by_cases hi1 : isGadIn1 B k hk σ g <;> by_cases ho1 : isGadOut1 B k hk σ g
  all_goals simp only [hi0, ho0, hi1, ho1, ↓reduceIte] at hflow
  all_goals try omega
  · right; left
    refine ⟨hi0, ho0, hi1, ho1, fun a ha => hfix false (fun h => by rw [ho1] at h; cases h)
      (fun _ h => by rw [ho0] at h; cases h) (fun h => by cases h) a ha (by simp)⟩
  · have h12 : σ (.gad g a1) = .gad g ⟨2, by omega⟩ := ha1_out.resolve_left ho1
    have hk1 : σ (.gad g ak) = .gad g a1 := (ha1_in.resolve_left hi1).resolve_left (fun h => by rw [ho0] at h; cases h)
    exact False.elim (hkill_1k h12 hk1)
  · have h0_ne_out : σ (.gad g a0) = .gad g a1 ∨ σ (.gad g a0) = .gad g ak := ha0_out.resolve_left ho0
    rcases h0_ne_out with h01 | h0k
    · right; right; left
      refine ⟨hi0, ho1, h01, fun a ha => hfix false (fun h => by rw [ho1] at h; cases h)
        (fun _ h => by rw [h01] at h; injection h with _ ha; have := congrArg Fin.val ha; dsimp [a1, ak] at this; omega)
        (fun h => by cases h) a ha (by simp)⟩
    · have hk1 : σ (.gad g ak) = .gad g a1 := (ha1_in.resolve_left hi1).resolve_left
        (fun h => by rw [h0k] at h; injection h with _ ha; have := congrArg Fin.val ha; dsimp [a1, ak] at this; omega)
      right; right; right; left
      refine ⟨hi0, ho1, h0k, hk1, fun a ha hnk => hfix true (fun h => by rw [ho1] at h; cases h)
        (fun h => by cases h) (fun _ => hk1) a ha (fun _ => hnk)⟩
  · -- (F, T, T, F): Mode 6
    have hlast : σ (.gad g alast) = .gad g a0 := ha0_in.resolve_left hi0
    have h12 : σ (.gad g a1) = .gad g ⟨2, by omega⟩ := ha1_out.resolve_left ho1
    have hkne1 : σ (.gad g ak) ≠ .gad g a1 := fun h => by
      have := σ.injective (hi1.trans h.symm); cases this
    right; right; right; right
    refine ⟨ho0, hi1, fun a ha1 hlt => hchain (2 * k - 1) le_rfl h12 (fun _ => hkne1) (fun _ => hlast)
      a.val a.isLt ha1 hlt, hlast⟩
  · -- (F, F, T, T): Mode 3 — killed by `0 → k → ... → 2k-2 → 0`
    have hlast : σ (.gad g alast) = .gad g a0 := ha0_in.resolve_left hi0
    have h0k : σ (.gad g a0) = .gad g ak := (ha0_out.resolve_left ho0).resolve_left fun h => by
      have := σ.injective (hi1.trans h.symm); cases this
    have hkne1 : σ (.gad g ak) ≠ .gad g a1 := fun h => by
      have := σ.injective (hi1.trans h.symm); cases this
    exact False.elim (hkill_0k h0k hkne1 (Or.inl hi1) hlast)
  · -- (F, F, F, F): Mode 1
    have hlast : σ (.gad g alast) = .gad g a0 := ha0_in.resolve_left hi0
    have h12 : σ (.gad g a1) = .gad g ⟨2, by omega⟩ := ha1_out.resolve_left ho1
    have hkne1 : σ (.gad g ak) ≠ .gad g a1 := fun h => hkill_1k h12 h
    have h01 : σ (.gad g a0) = .gad g a1 := (ha1_in.resolve_left hi1).resolve_right hkne1
    have hch := hchain (2 * k - 1) le_rfl h12 (fun _ => hkne1) (fun _ => hlast)
    left; intro a
    by_cases ha0 : a.val = 0
    · have hae : a = a0 := Fin.ext ha0; subst hae; rw [h01]; congr 1; apply Fin.ext
      dsimp [a0, a1]; rw [Nat.mod_eq_of_lt (by omega)]
    · by_cases hal : a.val < 2 * k - 2
      · rw [hch a.val a.isLt (by omega) hal]; congr 1; apply Fin.ext; dsimp
        rw [Nat.mod_eq_of_lt (by omega)]
      · have hal2 : a.val = 2 * k - 2 := by have := a.isLt; omega
        have hae : a = alast := Fin.ext hal2; subst hae; rw [hlast]; congr 1; apply Fin.ext
        dsimp [alast, a0]; rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega, Nat.mod_self]
/-! ## Section 4: Crossing Involution `Ψ`, Non-Crossing Bijection, & `Det^{≠ k}` `VNP`-Completeness -/
private theorem cl24_cut_mode5_eq_mode6 {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W))
    {k : Nat} (hk : 2 ≤ k)
    {σ : Equiv.Perm (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B))}
    (hσ : cl24InSupp B k σ) :
    letI := Classical.decPred (IsMode5 B k hk σ)
    letI := Classical.decPred (IsMode6 B k hk σ)
    (Finset.univ.filter (IsMode5 B k hk σ)).card = (Finset.univ.filter (IsMode6 B k hk σ)).card := by
  classical
  let PB : CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B) → Prop :=
    fun v => match v with | .abp _ | .alpha => True | _ => False
  have hf := perm_cut_flow_eq σ PB
  have hL : (Finset.univ.filter fun v => PB v ∧ ¬ PB (σ v)).card =
      (Finset.univ.filter (isGadIn0 B k hk σ)).card := by
    symm
    refine Finset.card_bij (fun g _ => CL24Vert.abp (gU B g)) ?_ ?_ ?_
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact ⟨trivial, by rw [hg]; simp [PB]⟩
    · intro g₁ h₁ g₂ h₂ heq
      have h1 := (Finset.mem_filter.mp h₁).2; have h2 := (Finset.mem_filter.mp h₂).2
      have h0 : σ (.abp (gU B g₁)) = σ (.abp (gU B g₂)) := congrArg σ heq
      rw [h1, h2] at h0; injection h0
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have he := hσ.2 v
      cases v with
      | abp u =>
          cases hsv : σ (.abp u) with
          | gad g a =>
              rw [hsv] at he; dsimp only [cl24HasEdge] at he
              have hi0 : isGadIn0 B k hk σ g := by
                dsimp only [isGadIn0]; rw [← he.1, hsv]; congr 1; exact Fin.ext he.2
              exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hi0⟩, congrArg CL24Vert.abp he.1.symm⟩
          | abp _ | alpha => exact False.elim (hv.2 (by rw [hsv]; trivial))
          | rosMain _ _ | rosDet _ _ => rw [hsv] at he; cases he
      | alpha => cases hsv : σ .alpha with
          | abp _ => exact False.elim (hv.2 (by rw [hsv]; trivial))
          | _ => rw [hsv] at he; cases he
      | rosMain _ _ | rosDet _ _ | gad _ _ => cases hv.1
  have hR : (Finset.univ.filter fun v => ¬ PB v ∧ PB (σ v)).card =
      (Finset.univ.filter (isGadOut0 B k hk σ)).card := by
    symm
    refine Finset.card_bij (fun g _ => CL24Vert.gad g ⟨0, by omega⟩) ?_ ?_ ?_
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact ⟨by simp [PB], by rw [hg]; trivial⟩
    · intro g₁ _ g₂ _ heq; injection heq
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have he := hσ.2 v
      cases v with
      | gad g a =>
          cases hsv : σ (.gad g a) with
          | abp u =>
              rw [hsv] at he; dsimp only [cl24HasEdge] at he
              have ha0 : a = ⟨0, by omega⟩ := Fin.ext he.2
              have ho0 : isGadOut0 B k hk σ g := by dsimp only [isGadOut0]; rw [← ha0, hsv, he.1]
              exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, ho0⟩, congrArg (CL24Vert.gad g) ha0.symm⟩
          | alpha => rw [hsv] at he; cases he
          | rosMain _ _ | rosDet _ _ | gad _ _ => rw [hsv] at hv; exact False.elim hv.2
      | abp _ | alpha => exact False.elim (hv.1 trivial)
      | rosMain _ _ => cases hsv : σ (.rosMain _ _) with
          | abp _ | alpha => rw [hsv] at he; cases he
          | rosMain _ _ | rosDet _ _ | gad _ _ => rw [hsv] at hv; exact False.elim hv.2
      | rosDet _ _ => cases hsv : σ (.rosDet _ _) with
          | abp _ | alpha => rw [hsv] at he; cases he
          | rosMain _ _ | rosDet _ _ | gad _ _ => rw [hsv] at hv; exact False.elim hv.2
  have hIn : Finset.univ.filter (isGadIn0 B k hk σ) =
      Finset.univ.filter (IsMode4 B k hk σ) ∪ Finset.univ.filter (IsMode5 B k hk σ) := by
    ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hi0
      rcases cl24_gadget_modes B hk hσ g with m1 | m4 | m5a | m5b | m6
      · have h : σ (.gad g ⟨2 * k - 2, by omega⟩) = .gad g ⟨0, by omega⟩ := by
          rw [m1 ⟨2 * k - 2, by omega⟩]; congr 1; apply Fin.ext; dsimp
          rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega, Nat.mod_self]
        exact False.elim (by have := σ.injective (hi0.trans h.symm); cases this)
      · exact Or.inl m4
      · exact Or.inr (Or.inl m5a)
      · exact Or.inr (Or.inr m5b)
      · exact False.elim (by have := σ.injective (hi0.trans m6.2.2.2.symm); cases this)
    · rintro (m4 | (m5a | m5b))
      · exact m4.1
      · exact m5a.1
      · exact m5b.1
  have hOut : Finset.univ.filter (isGadOut0 B k hk σ) =
      Finset.univ.filter (IsMode4 B k hk σ) ∪ Finset.univ.filter (IsMode6 B k hk σ) := by
    ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro ho0
      rcases cl24_gadget_modes B hk hσ g with m1 | m4 | m5a | m5b | m6
      · have h := m1 ⟨0, by omega⟩; rw [ho0] at h; cases h
      · exact Or.inl m4
      · have h := m5a.2.2.1; rw [ho0] at h; cases h
      · have h := m5b.2.2.1; rw [ho0] at h; cases h
      · exact Or.inr m6
    · rintro (m4 | m6)
      · exact m4.2.1
      · exact m6.1
  have hd1 : Disjoint (Finset.univ.filter (IsMode4 B k hk σ)) (Finset.univ.filter (IsMode5 B k hk σ)) := by
    rw [Finset.disjoint_left]; intro g h4 h5
    have m4 := (Finset.mem_filter.mp h4).2; have m5 := (Finset.mem_filter.mp h5).2
    rcases m5 with m5a | m5b
    · have h := m5a.2.2.1; rw [m4.2.1] at h; cases h
    · have h := m5b.2.2.1; rw [m4.2.1] at h; cases h
  have hd2 : Disjoint (Finset.univ.filter (IsMode4 B k hk σ)) (Finset.univ.filter (IsMode6 B k hk σ)) := by
    rw [Finset.disjoint_left]; intro g h4 h6
    have m4 := (Finset.mem_filter.mp h4).2; have m6 := (Finset.mem_filter.mp h6).2
    have := σ.injective (m4.1.trans m6.2.2.2.symm); cases this
  rw [hL, hR, hIn, hOut, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2] at hf
  omega
open Classical in
private theorem cl24_case2_crossing_sum_zero {R S : Type} [CommRing R] [CommRing S] {N W : Nat}
    (B : UniformSimpleABP R (N + W)) {k : Nat} (hk : 2 ≤ k) (ι : R →+* S) (x : Fin N → S) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)) =>
        cl24InSupp B k σ ∧ ∃ g, IsMode5 B k hk σ g),
      ((σ.sign : Int) : S) * ∏ v, (cl24GraphAtom B k v (σ v)).eval ι x = 0 := by
  let V := CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)
  let a0 : Fin (2 * k - 1) := ⟨0, by omega⟩
  let a1 : Fin (2 * k - 1) := ⟨1, by omega⟩
  let ak : Fin (2 * k - 1) := ⟨k, by omega⟩
  let S2 : Finset (Equiv.Perm V) := Finset.univ.filter fun σ => cl24InSupp B k σ ∧ ∃ g, IsMode5 B k hk σ g
  have hgStar_def : ∀ σ, (∃ g, IsMode5 B k hk σ g) → (Finset.univ.filter (IsMode5 B k hk σ)).Nonempty :=
    fun σ ⟨g, hg⟩ => ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩⟩
  let gStar (σ : Equiv.Perm V) (h : ∃ g, IsMode5 B k hk σ g) : Fin (yEdgesOf B).length :=
    (Finset.univ.filter (IsMode5 B k hk σ)).min' (hgStar_def σ h)
  let Ψ (σ : Equiv.Perm V) (h : σ ∈ S2) : Equiv.Perm V :=
    let g := gStar σ (Finset.mem_filter.mp h).2.2
    Equiv.swap (.gad g a1) (.gad g ak) * σ
  have hΨ_step : ∀ σ (h : σ ∈ S2),
      let g := gStar σ (Finset.mem_filter.mp h).2.2
      let σ' := Ψ σ h
      (∀ v, v ≠ .gad g a0 → v ≠ .gad g ak → σ' v = σ v) ∧
      ((IsMode5a B k hk σ g → IsMode5b B k hk σ' g) ∧ (IsMode5b B k hk σ g → IsMode5a B k hk σ' g)) ∧
      (∀ v, cl24HasEdge B k v (σ' v)) ∧
      (∀ g', IsMode5 B k hk σ' g' ↔ IsMode5 B k hk σ g') ∧
      ¬ hasCycleOfLenP k σ' := by
    intro σ hσ2
    have hmem := (Finset.mem_filter.mp hσ2).2
    have hσ := hmem.1
    set g := gStar σ hmem.2
    set σ' := Ψ σ hσ2
    have hg5 : IsMode5 B k hk σ g := (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
    have hne1k : (.gad g a1 : V) ≠ .gad g ak := fun h => by
      injection h with _ ha; have := congrArg Fin.val ha; dsimp [a1, ak] at this; omega
    have hagree : ∀ v, v ≠ .gad g a0 → v ≠ .gad g ak → σ' v = σ v := fun v hv0 hvk => by
      dsimp only [σ', Ψ]; rw [Equiv.Perm.mul_apply]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h1; rcases hg5 with m5a | m5b
        · exact hv0 (σ.injective (h1.trans m5a.2.2.1.symm))
        · exact hvk (σ.injective (h1.trans m5b.2.2.2.1.symm))
      · intro hk'; rcases hg5 with m5a | m5b
        · exact hvk (σ.injective (hk'.trans (m5a.2.2.2 ak (by dsimp [ak]; omega)).symm))
        · exact hv0 (σ.injective (hk'.trans m5b.2.2.1.symm))
    have hswap5 : (IsMode5a B k hk σ g → IsMode5b B k hk σ' g) ∧
        (IsMode5b B k hk σ g → IsMode5a B k hk σ' g) := by
      constructor
      · intro m5a
        have h0' : σ' (.gad g a0) = .gad g ak := by
          dsimp only [σ', Ψ]; rw [Equiv.Perm.mul_apply, m5a.2.2.1, Equiv.swap_apply_left]
        have hk' : σ' (.gad g ak) = .gad g a1 := by
          dsimp only [σ', Ψ]; rw [Equiv.Perm.mul_apply, m5a.2.2.2 ak (by dsimp [ak]; omega), Equiv.swap_apply_right]
        refine ⟨by dsimp only [isGadIn0]; rw [hagree _ (by simp) (by simp)]; exact m5a.1,
          by
            dsimp only [isGadOut1]
            rw [hagree _ (by intro h; injection h with _ ha; have := congrArg Fin.val ha; simp [a0] at this)
              (by intro h; injection h with _ ha; have := congrArg Fin.val ha; simp [ak] at this; omega)]
            exact m5a.2.1,
          h0', hk', fun a ha hnk => by
            rw [hagree _ (by intro h; injection h with _ ha'; have := congrArg Fin.val ha'; simp [a0] at this; omega)
              (by intro h; injection h with _ ha'; exact hnk (congrArg Fin.val ha'))]
            exact m5a.2.2.2 a ha⟩
      · intro m5b
        have h0' : σ' (.gad g a0) = .gad g a1 := by
          dsimp only [σ', Ψ]; rw [Equiv.Perm.mul_apply, m5b.2.2.1, Equiv.swap_apply_right]
        have hk' : σ' (.gad g ak) = .gad g ak := by
          dsimp only [σ', Ψ]; rw [Equiv.Perm.mul_apply, m5b.2.2.2.1, Equiv.swap_apply_left]
        refine ⟨by dsimp only [isGadIn0]; rw [hagree _ (by simp) (by simp)]; exact m5b.1,
          by
            dsimp only [isGadOut1]
            rw [hagree _ (by intro h; injection h with _ ha; have := congrArg Fin.val ha; simp [a0] at this)
              (by intro h; injection h with _ ha; have := congrArg Fin.val ha; simp [ak] at this; omega)]
            exact m5b.2.1,
          h0', fun a ha => by
            by_cases hak : a.val = k
            · have hae : a = ak := Fin.ext hak; subst hae; exact hk'
            · rw [hagree _ (by intro h; injection h with _ ha'; have := congrArg Fin.val ha'; simp [a0] at this; omega)
                (by intro h; injection h with _ ha'; exact hak (congrArg Fin.val ha'))]
              exact m5b.2.2.2.2 a ha hak⟩
    have hedge' : ∀ v, cl24HasEdge B k v (σ' v) := fun v => by
      by_cases hv0 : v = .gad g a0
      · subst hv0; rcases hg5 with m5a | m5b
        · rw [(hswap5.1 m5a).2.2.1]; exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · rw [(hswap5.2 m5b).2.2.1]; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hvk : v = .gad g ak
        · subst hvk; rcases hg5 with m5a | m5b
          · rw [(hswap5.1 m5a).2.2.2.1]; exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
          · rw [(hswap5.2 m5b).2.2.2 ak (by dsimp [ak]; omega)]
            exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp [ak]; omega, rfl⟩))))⟩
        · rw [hagree v hv0 hvk]; exact hσ.2 v
    have hmode5_iff : ∀ g', IsMode5 B k hk σ' g' ↔ IsMode5 B k hk σ g' := fun g' => by
      by_cases hgg : g' = g
      · subst hgg; constructor
        · intro _; exact hg5
        · intro _; rcases hg5 with m5a | m5b
          · exact Or.inr (hswap5.1 m5a)
          · exact Or.inl (hswap5.2 m5b)
      · have hag : ∀ u, (u = .abp (gU B g') ∨ ∃ a, u = .gad g' a) → σ' u = σ u := fun u hu =>
          hagree u (by rcases hu with rfl | ⟨_, rfl⟩ <;> [simp; exact fun h => hgg (by injection h)])
            (by rcases hu with rfl | ⟨_, rfl⟩ <;> [simp; exact fun h => hgg (by injection h)])
        have hin0 : isGadIn0 B k hk σ' g' ↔ isGadIn0 B k hk σ g' := by
          dsimp only [isGadIn0]; rw [hag _ (Or.inl rfl)]
        have hout1 : isGadOut1 B k hk σ' g' ↔ isGadOut1 B k hk σ g' := by
          dsimp only [isGadOut1]; rw [hag _ (Or.inr ⟨_, rfl⟩)]
        have hga : ∀ a, σ' (.gad g' a) = σ (.gad g' a) := fun a => hag _ (Or.inr ⟨a, rfl⟩)
        simp only [IsMode5, IsMode5a, IsMode5b, hin0, hout1, hga]
    have hncyc' : ¬ hasCycleOfLenP k σ' := by
      rintro ⟨_, v, hvk, hlt⟩
      by_cases horb : ∃ r : Nat, r < k ∧ (σ' ^ r) v = .gad g a0
      · -- The `σ'`-orbit of `gad g a0` has size `≤ k`, yet contains `gad g a0` + Mode 6 gadget!
        obtain ⟨r0, _, hr0⟩ := horb
        have h0k : (σ' ^ k) (.gad g a0) = .gad g a0 := by
          rw [← hr0, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add, Equiv.Perm.mul_apply, hvk]
        let SRos : V → Prop := fun u => match u with
          | .rosMain _ _ | .rosDet _ _ => True
          | .gad g' a => a.val = 1 ∧ IsMode4 B k hk σ g'
          | _ => False
        have hstep1 : ∃ s : Nat, 1 ≤ s ∧ SRos ((σ' ^ s) (.gad g a0)) := by
          rcases hg5 with m5a | m5b
          · refine ⟨3, by omega, ?_⟩
            have h1 := (hswap5.1 m5a).2.2.1; have h2 := (hswap5.1 m5a).2.2.2.1; have h3 := (hswap5.1 m5a).2.1
            have : (σ' ^ 3) (.gad g a0) = σ' (σ' (σ' (.gad g a0))) := by
              simp [pow_succ', Equiv.Perm.mul_apply]
            rw [this, h1, h2, h3]; trivial
          · refine ⟨2, by omega, ?_⟩
            have h1 := (hswap5.2 m5b).2.2.1; have h2 := (hswap5.2 m5b).2.1
            have : (σ' ^ 2) (.gad g a0) = σ' (σ' (.gad g a0)) := by simp [pow_succ', Equiv.Perm.mul_apply]
            rw [this, h1, h2]; trivial
        obtain ⟨s0, hs0_pos, hs0_in⟩ := hstep1
        have hexit : ∃ s : Nat, SRos ((σ' ^ s) (.gad g a0)) ∧ ¬ SRos ((σ' ^ (s + 1)) (.gad g a0)) := by
          by_contra hno; push Not at hno
          have hall : ∀ d, SRos ((σ' ^ (s0 + d)) (.gad g a0)) := fun d => by
            induction d with
            | zero => simpa using hs0_in
            | succ d ih => rw [← Nat.add_assoc]; exact hno (s0 + d) ih
          have hmul : (σ' ^ (s0 * k)) (.gad g a0) = .gad g a0 := by
            clear * - h0k; induction s0 with
            | zero => simp
            | succ t ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, h0k, ih]
          have hge : s0 ≤ s0 * k := Nat.le_mul_of_pos_right s0 (by omega)
          have hbad := hall (s0 * k - s0)
          rw [Nat.add_sub_of_le hge, hmul] at hbad; have := hbad.1; dsimp [a0] at this; omega
        obtain ⟨s, hs_in, hs_out⟩ := hexit
        set w := (σ' ^ s) (.gad g a0)
        have hw' : (σ' ^ (s + 1)) (.gad g a0) = σ' w := by rw [pow_succ', Equiv.Perm.mul_apply]
        rw [hw'] at hs_out
        have hwg : ∃ g', g' ≠ g ∧ IsMode6 B k hk σ g' ∧ σ' w = .gad g' a1 := by
          have he := hedge' w
          cases hw0 : w with
          | rosMain j i =>
              rw [hw0] at he; cases hsw : σ' (.rosMain j i) with
              | rosMain _ _ | rosDet _ _ => rw [hw0, hsw] at hs_out; exact False.elim (hs_out trivial)
              | _ => rw [hsw] at he; cases he
          | gad g' a =>
              rw [hw0] at hs_in; rcases hs_in with ⟨ha1, hm4⟩
              have hne : g' ≠ g := fun h => by
                subst h; rcases hg5 with m5a | m5b
                · have h1 := m5a.2.2.1; rw [hm4.2.1] at h1; cases h1
                · have h1 := m5b.2.2.1; rw [hm4.2.1] at h1; cases h1
              have hsw : σ' (.gad g' a) = σ (.gad g' a) :=
                hagree _ (fun h => hne (by injection h)) (fun h => hne (by injection h))
              rw [hw0, hsw, show a = a1 from Fin.ext ha1, hm4.2.2.2.1] at hs_out
              exact False.elim (hs_out trivial)
          | rosDet j r =>
              rw [hw0] at he; cases hsw : σ' (.rosDet j r) with
              | rosDet _ _ => rw [hw0, hsw] at hs_out; exact False.elim (hs_out trivial)
              | gad g' a =>
                  rw [hsw] at he; dsimp only [cl24HasEdge] at he
                  rcases he with ⟨rfl, hr, ha1'⟩
                  have hne_g : g' ≠ g := fun h => by
                    subst h
                    have hs_eq : σ (.rosDet (gJ B g) r) = .gad g a := by
                      rw [← hagree (.rosDet (gJ B g) r) (by simp) (by simp)]; exact hsw
                    have hi1 : σ (.rosDet (gJ B g) r) = .gad g a1 := by rw [hs_eq]; congr 1; exact Fin.ext ha1'
                    rcases hg5 with m5a | m5b
                    · have := σ.injective (hi1.trans m5a.2.2.1.symm); cases this
                    · have := σ.injective (hi1.trans m5b.2.2.2.1.symm); cases this
                  have hae : a = a1 := Fin.ext ha1'
                  rw [hae] at hsw
                  have hi1' : isGadIn1 B k hk σ g' := by
                    have h1 : σ (.rosDet (gJ B g') r) = .gad g' a1 := by
                      rw [← hagree (.rosDet (gJ B g') r) (by simp) (by simp)]; exact hsw
                    have hr' : r = slotOfGad B g' := Fin.ext hr.symm
                    dsimp only [isGadIn1]; rw [← hr']; exact h1
                  rcases cl24_gadget_modes B hk hσ g' with m1 | m4 | m5a | m5b | m6
                  · have h0 : σ (.gad g' a0) = .gad g' a1 := by
                      rw [m1 a0]; congr 1; apply Fin.ext; dsimp [a0, a1]; rw [Nat.mod_eq_of_lt (by omega)]
                    have := σ.injective (hi1'.trans h0.symm); cases this
                  · rw [hw0, hsw] at hs_out; exact False.elim (hs_out ⟨rfl, m4⟩)
                  · have := σ.injective (hi1'.trans m5a.2.2.1.symm); cases this
                  · have := σ.injective (hi1'.trans m5b.2.2.2.1.symm); cases this
                  · exact ⟨g', hne_g, m6, by rw [hae]⟩
              | _ => rw [hsw] at he; cases he
          | abp _ | alpha => rw [hw0] at hs_in; cases hs_in
        obtain ⟨g', hne_g, hm6, hsw'⟩ := hwg
        have hg'_step : ∀ a : Fin (2 * k - 1), σ' (.gad g' a) = σ (.gad g' a) := fun a =>
          hagree _ (fun h => hne_g (by injection h)) (fun h => hne_g (by injection h))
        have hmem_orb : ∀ u : V, (∃ t : Nat, (σ' ^ t) (.gad g a0) = u) →
            ∃ r : Fin k, (σ' ^ r.val) (.gad g a0) = u := fun u ⟨t, ht⟩ => by
          refine ⟨⟨t % k, Nat.mod_lt _ (by omega)⟩, ?_⟩
          have hdiv : ∀ q, (σ' ^ (k * q + t % k)) (.gad g a0) = (σ' ^ (t % k)) (.gad g a0) := fun q => by
            induction q with
            | zero => simp
            | succ q ih =>
                rw [Nat.mul_succ, Nat.add_right_comm, pow_add, Equiv.Perm.mul_apply, h0k, ih]
          rw [← hdiv (t / k), Nat.div_add_mod, ht]
        have hreach_g' : ∀ a : Fin (2 * k - 1), ∃ t : Nat, (σ' ^ t) (.gad g a0) = .gad g' a := by
          have hup : ∀ d (hd : d < 2 * k - 2), (σ' ^ (s + 1 + d)) (.gad g a0) = .gad g' ⟨d + 1, by omega⟩ := by
            intro d; induction d with
            | zero => intro _; rw [Nat.add_zero, pow_succ', Equiv.Perm.mul_apply]; exact hsw'
            | succ d ih =>
                intro hd
                rw [← Nat.add_assoc, pow_succ', Equiv.Perm.mul_apply, ih (by omega), hg'_step]
                exact hm6.2.2.1 ⟨d + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          intro a
          by_cases ha0 : a.val = 0
          · refine ⟨s + 1 + (2 * k - 3) + 1, ?_⟩
            rw [pow_succ', Equiv.Perm.mul_apply, hup (2 * k - 3) (by omega), hg'_step]
            have hlast' : (⟨2 * k - 3 + 1, by omega⟩ : Fin (2 * k - 1)) = ⟨2 * k - 2, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hlast', hm6.2.2.2]; congr 1; exact Fin.ext ha0.symm
          · have halt : a.val - 1 < 2 * k - 2 := by have := a.isLt; omega
            exact ⟨s + 1 + (a.val - 1), by rw [hup (a.val - 1) halt]; congr 1; apply Fin.ext; dsimp; omega⟩
        let f : Option (Fin (2 * k - 1)) → Fin k := fun opt =>
          match opt with
          | none => (hmem_orb (.gad g a0) ⟨0, rfl⟩).choose
          | some a => (hmem_orb (.gad g' a) (hreach_g' a)).choose
        have hfinj : Function.Injective f := fun o1 o2 h => by
          have hval : ∀ o, (σ' ^ (f o).val) (.gad g a0) = match o with | none => .gad g a0 | some a => .gad g' a := by
            intro o; cases o with
            | none => exact (hmem_orb (.gad g a0) ⟨0, rfl⟩).choose_spec
            | some a => exact (hmem_orb (.gad g' a) (hreach_g' a)).choose_spec
          have heq := (hval o1).symm.trans ((congrArg (fun r : Fin k => (σ' ^ r.val) (.gad g a0)) h).trans (hval o2))
          cases o1 <;> cases o2
          · rfl
          · exfalso; injection heq with hg'; exact hne_g hg'.symm
          · exfalso; injection heq with hg'; exact hne_g hg'
          · injection heq with _ ha; exact congrArg some ha
        have hcard := Fintype.card_le_of_injective f hfinj
        simp only [Fintype.card_option, Fintype.card_fin] at hcard; omega
      · -- `v` is NOT in the `σ'`-orbit of `gad g a0`.
        push Not at horb
        by_cases hvk_eq : ∃ r : Nat, r < k ∧ (σ' ^ r) v = .gad g ak
        · obtain ⟨r, hrk, hrv⟩ := hvk_eq
          rcases hg5 with m5a | m5b
          · -- In `σ'`, `gad g ak = σ' (gad g a0)`, so `(σ' ^ ((r + k - 1) % k)) v = gad g a0`!
            have h0' : σ' (.gad g a0) = .gad g ak := (hswap5.1 m5a).2.2.1
            have hpre : (σ' ^ (if r = 0 then k - 1 else r - 1)) v = .gad g a0 := by
              apply σ'.injective; rw [h0', ← Equiv.Perm.mul_apply, ← pow_succ']
              split_ifs with hr0
              · rw [show k - 1 + 1 = k by omega, hvk]; subst hr0; simpa using hrv
              · rw [show r - 1 + 1 = r by omega]; exact hrv
            exact horb (if r = 0 then k - 1 else r - 1) (by split_ifs <;> omega) hpre
          · -- In `σ'`, `gad g ak` is a fixed point, contradicting `1 < k → (σ' ^ 1) v ≠ v`!
            have hfixk : σ' (.gad g ak) = .gad g ak := (hswap5.2 m5b).2.2.2 ak (by dsimp [ak]; omega)
            have h1 : (σ' ^ 1) v = v := by
              apply (σ' ^ r).injective
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add, Equiv.Perm.mul_apply, hrv, pow_one, hfixk]
            exact hlt 1 (by omega) (by omega) h1
        · push Not at hvk_eq
          have hpow_eq : ∀ r ≤ k, (σ' ^ r) v = (σ ^ r) v := fun r => by
            induction r with
            | zero => intro _; rfl
            | succ r ih =>
                intro hrle
                rw [pow_succ', pow_succ']
                change σ' ((σ' ^ r) v) = σ ((σ ^ r) v)
                rw [hagree _ (horb r (by omega)) (hvk_eq r (by omega)), ih (by omega)]
          exact hσ.1 ⟨by omega, v, by rw [← hpow_eq k le_rfl]; exact hvk,
            fun r hr0 hrk => by rw [← hpow_eq r (by omega)]; exact hlt r hr0 hrk⟩
    exact ⟨hagree, hswap5, hedge', hmode5_iff, hncyc'⟩
  refine Finset.sum_involution (fun σ h => Ψ σ h) ?_ ?_ ?_ ?_
  · intro σ hσ2
    have hs := hΨ_step σ hσ2
    have hmem := (Finset.mem_filter.mp hσ2).2
    set g := gStar σ hmem.2
    have hg5 : IsMode5 B k hk σ g := (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
    have hne1k : (.gad g a1 : V) ≠ .gad g ak := fun h => by
      injection h with _ ha; have := congrArg Fin.val ha; dsimp [a1, ak] at this; omega
    have hsign : ((Ψ σ hσ2).sign : Int) = -(σ.sign : Int) := by
      dsimp only [Ψ]; rw [map_mul, Equiv.Perm.sign_swap hne1k]; simp
    have hprod : ∏ v : V, (cl24GraphAtom B k v (Ψ σ hσ2 v)).eval ι x =
        ∏ v : V, (cl24GraphAtom B k v (σ v)).eval ι x := by
      have hne0k : (.gad g a0 : V) ≠ .gad g ak := fun h => by
        injection h with _ ha; have := congrArg Fin.val ha; dsimp [a0, ak] at this; omega
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (CL24Vert.gad g a0)),
        ← Finset.mul_prod_erase (Finset.univ.erase (CL24Vert.gad g a0)) _
          (Finset.mem_erase.mpr ⟨hne0k.symm, Finset.mem_univ (CL24Vert.gad g ak)⟩)]
      symm
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (CL24Vert.gad g a0)),
        ← Finset.mul_prod_erase (Finset.univ.erase (CL24Vert.gad g a0)) _
          (Finset.mem_erase.mpr ⟨hne0k.symm, Finset.mem_univ (CL24Vert.gad g ak)⟩)]
      have hrest : ∏ v ∈ (Finset.univ.erase (.gad g a0)).erase (.gad g ak),
            (cl24GraphAtom B k v (σ v)).eval ι x =
          ∏ v ∈ (Finset.univ.erase (.gad g a0)).erase (.gad g ak),
            (cl24GraphAtom B k v (Ψ σ hσ2 v)).eval ι x :=
        Finset.prod_congr rfl fun v hv => by
          have hv1 := Finset.mem_erase.mp hv; have hv2 := Finset.mem_erase.mp hv1.2
          rw [hs.1 v hv2.1 hv1.1]
      rw [← mul_assoc, ← mul_assoc, hrest]; congr 1
      have hw01 : (cl24GraphAtom B k (.gad g a0) (.gad g a1)).eval ι x = -1 := by
        simp [cl24GraphAtom, PProjAtom.eval, a0, a1]
      have hwkk : (cl24GraphAtom B k (.gad g ak) (.gad g ak)).eval ι x = -1 := by
        have hne0 : k ≠ 0 := by omega
        have hne1 : k ≠ 1 := by omega
        have hge2 : 2 ≤ k := hk
        simp [cl24GraphAtom, PProjAtom.eval, ak, hne0, hne1, hge2]
      have hw0k : (cl24GraphAtom B k (.gad g a0) (.gad g ak)).eval ι x = 1 := by
        have hne1 : k ≠ 1 := by omega
        simp [cl24GraphAtom, PProjAtom.eval, a0, ak, hne1]
      have hwk1 : (cl24GraphAtom B k (.gad g ak) (.gad g a1)).eval ι x = 1 := by
        have hne0 : k ≠ 0 := by omega
        simp [cl24GraphAtom, PProjAtom.eval, a1, ak, hne0]
      rcases hg5 with m5a | m5b
      · rw [m5a.2.2.1, m5a.2.2.2 ak (by dsimp [ak]; omega), (hs.2.1.1 m5a).2.2.1, (hs.2.1.1 m5a).2.2.2.1,
          hw01, hwkk, hw0k, hwk1]; ring
      · rw [m5b.2.2.1, m5b.2.2.2.1, (hs.2.1.2 m5b).2.2.1, (hs.2.1.2 m5b).2.2.2 ak (by dsimp [ak]; omega),
          hw01, hwkk, hw0k, hwk1]; ring
    rw [hsign, hprod]; push_cast; ring
  · intro σ hσ2 hne0 hsame
    have hs := hΨ_step σ hσ2
    have hmem := (Finset.mem_filter.mp hσ2).2
    have hg5 : IsMode5 B k hk σ (gStar σ hmem.2) := (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
    have h0 := congrArg (fun τ : Equiv.Perm V => τ (.gad (gStar σ hmem.2) a0)) hsame
    rcases hg5 with m5a | m5b
    · rw [(hs.2.1.1 m5a).2.2.1, m5a.2.2.1] at h0
      injection h0 with _ ha; have := congrArg Fin.val ha; dsimp [a1, ak] at this; omega
    · rw [(hs.2.1.2 m5b).2.2.1, m5b.2.2.1] at h0
      injection h0 with _ ha; have := congrArg Fin.val ha; dsimp [a1, ak] at this; omega
  · intro σ hσ2
    have hs := hΨ_step σ hσ2
    have hmem := (Finset.mem_filter.mp hσ2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hs.2.2.2.2, hs.2.2.1⟩, ?_⟩
    obtain ⟨g0, hg0⟩ := hmem.2; exact ⟨g0, (hs.2.2.2.1 g0).mpr hg0⟩
  · intro σ hσ2
    have hs := hΨ_step σ hσ2
    have hmem := (Finset.mem_filter.mp hσ2).2
    have hmem' : Ψ σ hσ2 ∈ S2 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hs.2.2.2.2, hs.2.2.1⟩, ?_⟩
      obtain ⟨g0, hg0⟩ := hmem.2; exact ⟨g0, (hs.2.2.2.1 g0).mpr hg0⟩
    have hgEq : gStar (Ψ σ hσ2) (Finset.mem_filter.mp hmem').2.2 = gStar σ hmem.2 := by
      dsimp only [gStar]
      have hset : Finset.univ.filter (IsMode5 B k hk (Ψ σ hσ2)) = Finset.univ.filter (IsMode5 B k hk σ) := by
        ext g'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hs.2.2.2.1 g'
      simp_rw [hset]
    dsimp only [Ψ]; rw [hgEq, ← mul_assoc, Equiv.swap_mul_self, one_mul]
-- Disjoint-cycle permutation builder for Case 1 (gives `sign`, pointwise eval, and `¬ hasCycleOfLenP k`).
private def listCyclePerm {α : Type*} [DecidableEq α] : List α → Equiv.Perm α
  | [] => 1
  | [_] => 1
  | a :: b :: rest => listCyclePerm (a :: rest) * Equiv.swap a b
private theorem listCyclePerm_sign {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (L : List α), L.Nodup → L ≠ [] → Equiv.Perm.sign (listCyclePerm L) = (-1 : ℤˣ) ^ (L.length - 1)
  | [], _, h => False.elim (h rfl)
  | [_], _, _ => by simp [listCyclePerm]
  | a :: b :: rest, hnd, _ => by
      have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
      have hnd' : (a :: rest).Nodup := List.nodup_cons.mpr
        ⟨fun h => (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem b h),
         (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2⟩
      simp only [listCyclePerm, map_mul, listCyclePerm_sign (a :: rest) hnd' (List.cons_ne_nil _ _),
        Equiv.Perm.sign_swap hab, List.length_cons]
      rw [show rest.length + 1 + 1 - 1 = (rest.length + 1 - 1) + 1 by omega, pow_succ]
private theorem listCyclePerm_apply_not_mem {α : Type*} [DecidableEq α] :
    ∀ (L : List α) {x : α}, x ∉ L → listCyclePerm L x = x
  | [], _, _ => by simp [listCyclePerm]
  | [_], _, _ => by simp [listCyclePerm]
  | a :: b :: rest, x, hx => by
      have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self)
      have hxb : x ≠ b := fun h => hx (h ▸ List.mem_cons_of_mem a List.mem_cons_self)
      have hxr : x ∉ a :: rest := fun h => by
        simp only [List.mem_cons] at h hx; rcases h with rfl | hr <;> [exact hxa rfl; exact hx (Or.inr (Or.inr hr))]
      simp only [listCyclePerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb,
        listCyclePerm_apply_not_mem (a :: rest) hxr]
private theorem listCyclePerm_apply_getElem {α : Type*} [DecidableEq α] :
    ∀ (L : List α), L.Nodup → ∀ (i : Nat) (hi : i < L.length),
      listCyclePerm L (L[i]'hi) = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))
  | [], _, _, hi => by cases hi
  | [a], _, i, hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp [listCyclePerm]
  | a :: b :: rest, hnd, i, hi => by
      have hnd1 := List.nodup_cons.mp hnd
      have hnd2 := List.nodup_cons.mp hnd1.2
      have hab : a ≠ b := fun h => hnd1.1 (h ▸ List.mem_cons_self)
      have hnd' : (a :: rest).Nodup := List.nodup_cons.mpr ⟨fun h => hnd1.1 (List.mem_cons_of_mem b h), hnd2.2⟩
      have hb_not : b ∉ a :: rest := fun h => by
        simp only [List.mem_cons] at h; rcases h with rfl | hr <;> [exact hab rfl; exact hnd2.1 hr]
      have ih := listCyclePerm_apply_getElem (a :: rest) hnd'
      simp only [listCyclePerm, Equiv.Perm.mul_apply]
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero, Equiv.swap_apply_left, listCyclePerm_apply_not_mem (a :: rest) hb_not]
          have h1 : (0 + 1) % (a :: b :: rest).length = 1 := Nat.mod_eq_of_lt (by simp)
          simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]
      | succ i =>
          cases i with
          | zero =>
              simp only [List.getElem_cons_succ, List.getElem_cons_zero, Equiv.swap_apply_right]
              have h0 := ih 0 (by simp)
              simp only [List.getElem_cons_zero, List.length_cons] at h0
              rw [h0]
              cases rest with
              | nil => simp
              | cons c rs =>
                  have h1 : (0 + 1) % (rs.length + 1 + 1) = 1 := Nat.mod_eq_of_lt (by omega)
                  have h2 : (1 + 1) % (rs.length + 1 + 1 + 1) = 2 := Nat.mod_eq_of_lt (by omega)
                  simp only [List.length_cons, h1, h2, List.getElem_cons_succ, List.getElem_cons_zero]
          | succ j =>
              simp only [List.getElem_cons_succ]
              have hne_a : rest[j]'(by simp at hi; omega) ≠ a := fun h =>
                hnd1.1 (List.mem_cons_of_mem b (h ▸ List.getElem_mem _))
              have hne_b : rest[j]'(by simp at hi; omega) ≠ b := fun h =>
                hnd2.1 (h ▸ List.getElem_mem _)
              rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
              have hj := ih (j + 1) (by simp at hi ⊢; omega)
              simp only [List.getElem_cons_succ, List.length_cons] at hj
              rw [hj]
              by_cases hlast : j + 1 < rest.length
              · have h1 : (j + 1 + 1) % (rest.length + 1) = j + 2 := Nat.mod_eq_of_lt (by omega)
                have h2 : (j + 1 + 1 + 1) % (a :: b :: rest).length = j + 3 := Nat.mod_eq_of_lt (by simp; omega)
                simp only [h1, h2, List.getElem_cons_succ]
              · have hjr : j + 1 = rest.length := by simp at hi; omega
                have h1 : (j + 1 + 1) % (rest.length + 1) = 0 := by rw [hjr, Nat.mod_self]
                have h2 : (j + 1 + 1 + 1) % (a :: b :: rest).length = 0 := by
                  simp only [List.length_cons]; rw [hjr, Nat.mod_self]
                simp only [h1, h2, List.getElem_cons_zero]
private def disjCyclesPerm {α : Type*} [DecidableEq α] (Cs : List (List α)) : Equiv.Perm α :=
  Cs.foldr (fun C acc => listCyclePerm C * acc) 1
private theorem disjCyclesPerm_spec {α : Type*} [Fintype α] [DecidableEq α] (Cs : List (List α))
    (hnd : ∀ C ∈ Cs, C.Nodup ∧ C ≠ [])
    (hdisj : Cs.Pairwise fun C₁ C₂ => ∀ x, x ∈ C₁ → x ∉ C₂) :
    Equiv.Perm.sign (disjCyclesPerm Cs) = (Cs.map fun C => (-1 : ℤˣ) ^ (C.length - 1)).prod ∧
    (∀ x, (∀ C ∈ Cs, x ∉ C) → disjCyclesPerm Cs x = x) ∧
    (∀ C ∈ Cs, ∀ (i : Nat) (hi : i < C.length),
      disjCyclesPerm Cs (C[i]'hi) = C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) ∧
    ∀ k : Nat, 2 ≤ k → (∀ C ∈ Cs, C.length ≠ k) → ¬ hasCycleOfLenP k (disjCyclesPerm Cs) := by
  have h123 : Equiv.Perm.sign (disjCyclesPerm Cs) = (Cs.map fun C => (-1 : ℤˣ) ^ (C.length - 1)).prod ∧
      (∀ x, (∀ C ∈ Cs, x ∉ C) → disjCyclesPerm Cs x = x) ∧
      (∀ C ∈ Cs, ∀ (i : Nat) (hi : i < C.length),
        disjCyclesPerm Cs (C[i]'hi) = C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
    induction Cs with
    | nil => exact ⟨by simp [disjCyclesPerm], fun _ _ => rfl, fun _ h => by cases h⟩
    | cons C Cs ih =>
        have hp := List.pairwise_cons.mp hdisj
        have ih' := ih (fun C' h' => hnd C' (List.mem_cons_of_mem C h')) hp.2
        have hC := hnd C List.mem_cons_self
        have hstep : disjCyclesPerm (C :: Cs) = listCyclePerm C * disjCyclesPerm Cs := rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [hstep, map_mul, listCyclePerm_sign C hC.1 hC.2, ih'.1, List.map_cons, List.prod_cons]
        · intro x hx; rw [hstep, Equiv.Perm.mul_apply,
            ih'.2.1 x (fun C' h' => hx C' (List.mem_cons_of_mem C h')),
            listCyclePerm_apply_not_mem C (hx C List.mem_cons_self)]
        · intro C' hC' i hi; simp only [List.mem_cons] at hC'
          rw [hstep, Equiv.Perm.mul_apply]
          rcases hC' with rfl | hmem
          · rw [ih'.2.1 _ (fun C'' h'' => hp.1 C'' h'' _ (List.getElem_mem hi)),
              listCyclePerm_apply_getElem C' hC.1 i hi]
          · rw [ih'.2.2 C' hmem i hi,
              listCyclePerm_apply_not_mem C (fun hx => hp.1 C' hmem _ hx (List.getElem_mem _))]
  refine ⟨h123.1, h123.2.1, h123.2.2, fun k hk hlen ⟨_, x, hxk, hlt⟩ => ?_⟩
  by_cases hx : ∃ C ∈ Cs, x ∈ C
  · obtain ⟨C, hC, hxC⟩ := hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxC
    have hpow : ∀ r, (disjCyclesPerm Cs ^ r) (C[i]'hi) = C[(i + r) % C.length]'(Nat.mod_lt _ (by omega)) := by
      intro r; induction r with
      | zero => simp [Nat.mod_eq_of_lt hi]
      | succ r ihr =>
          rw [pow_succ', Equiv.Perm.mul_apply, ihr, h123.2.2 C hC _ _]; congr 1
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hCne : C.length ≠ k := hlen C hC
    by_cases hltC : C.length < k
    · have h0 : 0 < C.length := Nat.pos_of_ne_zero (fun h => (hnd C hC).2 (List.eq_nil_of_length_eq_zero h))
      have hbad := hlt C.length h0 hltC
      rw [hpow] at hbad
      exact hbad (by congr 1; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi])
    · have hgtC : k < C.length := by omega
      rw [hpow] at hxk
      have hinjC := List.nodup_iff_injective_getElem.mp (hnd C hC).1
      have hval : (i + k) % C.length = i :=
        congrArg Fin.val (@hinjC ⟨(i + k) % C.length, Nat.mod_lt _ (by omega)⟩ ⟨i, hi⟩ hxk)
      by_cases hik : i + k < C.length
      · rw [Nat.mod_eq_of_lt hik] at hval; omega
      · rw [show (i + k) % C.length = i + k - C.length by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hval; omega
  · push Not at hx
    exact hlt 1 (by omega) (by omega) (by rw [pow_one]; exact h123.2.1 x hx)
private theorem listCyclePerm_apply_pair {α : Type*} [DecidableEq α] {L l₁ l₂ : List α} {x y : α}
    (hnd : L.Nodup) (hL : L = l₁ ++ x :: y :: l₂) : listCyclePerm L x = y := by
  have hi : l₁.length < L.length := by rw [hL]; simp
  have hget := listCyclePerm_apply_getElem L hnd l₁.length hi
  have hx : L[l₁.length]'hi = x := by simp [hL]
  have hi1 : l₁.length + 1 < L.length := by rw [hL]; simp
  have hmod : (l₁.length + 1) % L.length = l₁.length + 1 := Nat.mod_eq_of_lt hi1
  have hy : L[(l₁.length + 1) % L.length]'(Nat.mod_lt _ (by omega)) = y := by
    have h1 : L[(l₁.length + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[l₁.length + 1]'hi1 := by congr 1
    rw [h1]; simp [hL]
  rw [hx, hy] at hget; exact hget
private theorem listCyclePerm_apply_last_head {α : Type*} [DecidableEq α] {L mid : List α} {x y : α}
    (hnd : L.Nodup) (hL : L = x :: mid ++ [y]) : listCyclePerm L y = x := by
  have hlen : L.length = mid.length + 2 := by rw [hL]; simp
  have hi : mid.length + 1 < L.length := by omega
  have hget := listCyclePerm_apply_getElem L hnd (mid.length + 1) hi
  have hy : L[mid.length + 1]'hi = y := by
    subst hL; simp only [List.cons_append, List.getElem_cons_succ, List.getElem_append_right (le_refl _),
      Nat.sub_self, List.getElem_cons_zero]
  have hmod : (mid.length + 1 + 1) % L.length = 0 := by rw [hlen, Nat.mod_self]
  have hx : L[(mid.length + 1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = x := by
    have h1 : L[(mid.length + 1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
        L[0]'(by omega) := by congr 1
    rw [h1]; subst hL; rfl
  rw [hy, hx] at hget; exact hget
private theorem disjCyclesPerm_apply_of_mem {α : Type*} [Fintype α] [DecidableEq α]
    {Cs : List (List α)} {C : List α} {x : α}
    (hnd : ∀ C' ∈ Cs, C'.Nodup ∧ C' ≠ [])
    (hdisj : Cs.Pairwise fun C₁ C₂ => ∀ v, v ∈ C₁ → v ∉ C₂)
    (hC : C ∈ Cs) (hx : x ∈ C) : disjCyclesPerm Cs x = listCyclePerm C x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [(disjCyclesPerm_spec Cs hnd hdisj).2.2.1 C hC i hi, listCyclePerm_apply_getElem C (hnd C hC).1 i hi]
private def ValidPY {R : Type} {N W : Nat} (B : UniformSimpleABP R (N + W)) :
    Finset ((Fin (B.len + 1) → Fin B.numVerts) × (Fin W → Bool)) :=
  Finset.univ.filter fun py =>
    py.1 0 = B.srcVert ∧ py.1 ⟨B.len, Nat.lt_succ_self B.len⟩ = B.snkVert ∧
    (∀ t : Fin B.len, (B.edgeLabel (py.1 t.castSucc) (py.1 t.succ)).isSome = true) ∧
    (∀ t : Fin B.len, ∀ j : Fin W, yEdgeVar B (py.1 t.castSucc) (py.1 t.succ) = some j → py.2 j = true)
private theorem sum_evalRing_eq_sum_validPY {R S : Type} [CommRing R] [CommRing S] {N W : Nat}
    (B : UniformSimpleABP R (N + W)) (ι : R →+* S) (x : Fin N → S) :
    (∑ y : Fin W → Bool, B.evalRing ι (concatBoolWitness x y)) =
      ∑ py ∈ ValidPY B, B.pathWeight ι (concatBoolWitness x py.2) py.1 := by
  simp_rw [B.evalRing_eq_sum_paths]
  rw [Finset.sum_comm, ← Finset.sum_product']
  refine (Finset.sum_subset (fun py hpy => by
    have h := (Finset.mem_filter.mp hpy).2
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1⟩, Finset.mem_univ _⟩)
    fun py hmem hnot => ?_).symm
  have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
  simp only [ValidPY, Finset.mem_filter, Finset.mem_univ, true_and, h1.1, h1.2, true_and, not_and,
    not_forall] at hnot
  by_cases hst : ∀ t : Fin B.len, (B.edgeLabel (py.1 t.castSucc) (py.1 t.succ)).isSome = true
  · obtain ⟨t, j, hj, hfy⟩ := hnot hst
    have hfy' : py.2 j = false := by cases h : py.2 j <;> [rfl; exact False.elim (hfy h)]
    obtain ⟨g, hu, hv, hgj⟩ := exists_gad_of_yEdgeVar B hj
    have hw0 : B.edgeWeight ι (concatBoolWitness x py.2) (py.1 t.castSucc) (py.1 t.succ) = 0 := by
      unfold UniformSimpleABP.edgeWeight; rw [← hu, ← hv, g_edgeLabel B g]
      simp only [PProjAtom.eval, concatBoolWitness, Nat.not_lt.mpr (Nat.le_add_right N _), ↓reduceDIte]
      have hidx : (⟨N + (gJ B g).val - N, by have := (gJ B g).isLt; omega⟩ : Fin W) = j :=
        Fin.ext (by dsimp; rw [Nat.add_sub_cancel_left]; exact congrArg Fin.val hgj)
      rw [hidx, hfy']; rfl
    exact Finset.prod_eq_zero (Finset.mem_univ t) hw0
  · push Not at hst; obtain ⟨t, ht⟩ := hst
    have hnone : B.edgeLabel (py.1 t.castSucc) (py.1 t.succ) = none := by
      cases h : B.edgeLabel _ _ <;> [rfl; simp [h] at ht]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [UniformSimpleABP.edgeWeight, hnone])
private theorem finRange_split {n : Nat} (i : Fin n) :
    List.finRange n = (List.finRange n).take i.val ++ i :: (List.finRange n).drop (i.val + 1) := by
  let l := List.finRange n
  have hi : i.val < l.length := by simp [l, i.isLt]
  have hget : l[i.val]'hi = i := by simp [l]
  change l = l.take i.val ++ i :: l.drop (i.val + 1)
  conv_lhs => rw [← List.take_append_drop i.val l]
  congr 1; rw [List.drop_eq_getElem_cons hi, hget]
private abbrev cl24OnP {R : Type} [CommRing R] {N W : Nat} (B : UniformSimpleABP R (N + W))
    (p : Fin (B.len + 1) → Fin B.numVerts) (g : Fin (yEdgesOf B).length) : Bool :=
  decide (∃ t : Fin B.len, p t.castSucc = gU B g ∧ p t.succ = gV B g)
private abbrev cl24AbpSeg {R : Type} [CommRing R] {N W : Nat} (B : UniformSimpleABP R (N + W))
    (k : Nat) (hk : 2 ≤ k) (p : Fin (B.len + 1) → Fin B.numVerts) (t : Fin B.len) :
    List (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)) :=
  match (List.finRange (yEdgesOf B).length).find?
      (fun g => gU B g == p t.castSucc && gV B g == p t.succ) with
  | some g => [.abp (p t.castSucc), .gad g ⟨0, by omega⟩]
  | none => [.abp (p t.castSucc)]
private abbrev cl24AbpCyc {R : Type} [CommRing R] {N W : Nat} (B : UniformSimpleABP R (N + W))
    (k : Nat) (hk : 2 ≤ k) (p : Fin (B.len + 1) → Fin B.numVerts) :
    List (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)) :=
  .alpha :: ((List.finRange B.len).flatMap (cl24AbpSeg B k hk p)) ++
    [.abp (p ⟨B.len, Nat.lt_succ_self B.len⟩)]
private abbrev cl24RosSeg {R : Type} [CommRing R] {N W : Nat} (B : UniformSimpleABP R (N + W))
    (k : Nat) (hk : 2 ≤ k) (p : Fin (B.len + 1) → Fin B.numVerts)
    (j : Fin W) (i : Fin (occCount B j + k + 1)) :
    List (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)) :=
  if h : i.val < occCount B j then
    let r : Fin (occCount B j) := ⟨i.val, h⟩
    if cl24OnP B p (gadOfSlot B j r) then
      [.rosMain j i, .rosDet j r, .gad (gadOfSlot B j r) ⟨1, by omega⟩]
    else [.rosMain j i]
  else [.rosMain j i]
private abbrev cl24RosCyc {R : Type} [CommRing R] {N W : Nat} (B : UniformSimpleABP R (N + W))
    (k : Nat) (hk : 2 ≤ k) (p : Fin (B.len + 1) → Fin B.numVerts) (j : Fin W) :
    List (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)) :=
  (List.finRange (occCount B j + k + 1)).flatMap (cl24RosSeg B k hk p j)
private abbrev cl24GadCyc {R : Type} [CommRing R] {N W : Nat} (B : UniformSimpleABP R (N + W))
    (k : Nat) (g : Fin (yEdgesOf B).length) :
    List (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)) :=
  (List.finRange (2 * k - 1)).map fun a => .gad g a
private abbrev cl24AllCycs {R : Type} [CommRing R] {N W : Nat} (B : UniformSimpleABP R (N + W))
    (k : Nat) (hk : 2 ≤ k) (py : (Fin (B.len + 1) → Fin B.numVerts) × (Fin W → Bool)) :
    List (List (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B))) :=
  cl24AbpCyc B k hk py.1 ::
    (((List.finRange W).filter fun j => py.2 j).map (cl24RosCyc B k hk py.1)) ++
    (((List.finRange (yEdgesOf B).length).filter fun g => !cl24OnP B py.1 g).map (cl24GadCyc B k))
private abbrev cl24ToPerm {R : Type} [CommRing R] {N W : Nat} (B : UniformSimpleABP R (N + W))
    (k : Nat) (hk : 2 ≤ k) (py : (Fin (B.len + 1) → Fin B.numVerts) × (Fin W → Bool)) :
    Equiv.Perm (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)) :=
  disjCyclesPerm (cl24AllCycs B k hk py)
open Classical in
private theorem cl24_toPerm_props {R : Type} [CommRing R] {N W : Nat}
    (B : UniformSimpleABP R (N + W)) {k : Nat} (hk : 2 ≤ k) (hBlen : k ≤ B.len) :
    ∀ py ∈ ValidPY B,
      let p := py.1; let y := py.2
      let a0 : Fin (2 * k - 1) := ⟨0, by omega⟩
      let a1 : Fin (2 * k - 1) := ⟨1, by omega⟩
      (∀ C ∈ cl24AllCycs B k hk py, C.Nodup ∧ C ≠ [] ∧ C.length ≠ k) ∧
      (cl24AllCycs B k hk py).Pairwise (fun C₁ C₂ => ∀ v, v ∈ C₁ → v ∉ C₂) ∧
      (cl24ToPerm B k hk py) .alpha = .abp B.srcVert ∧
      (∀ t : Fin B.len,
        match (List.finRange (yEdgesOf B).length).find?
            (fun g => gU B g == p t.castSucc && gV B g == p t.succ) with
        | some g => (cl24ToPerm B k hk py) (.abp (p t.castSucc)) = .gad g a0 ∧
            (cl24ToPerm B k hk py) (.gad g a0) = .abp (p t.succ)
        | none => (cl24ToPerm B k hk py) (.abp (p t.castSucc)) = .abp (p t.succ)) ∧
      (cl24ToPerm B k hk py) (.abp B.snkVert) = .alpha ∧
      (∀ u : Fin B.numVerts, (∀ t : Fin (B.len + 1), p t ≠ u) →
        (cl24ToPerm B k hk py) (.abp u) = .abp u) ∧
      (∀ j : Fin W, y j = false →
        (∀ i, (cl24ToPerm B k hk py) (.rosMain j i) = .rosMain j i) ∧
        ∀ r, (cl24ToPerm B k hk py) (.rosDet j r) = .rosDet j r) ∧
      (∀ j : Fin W, y j = true →
        ∀ i : Fin (occCount B j + k + 1),
          if h : i.val < occCount B j then
            if cl24OnP B p (gadOfSlot B j ⟨i.val, h⟩) then
              (cl24ToPerm B k hk py) (.rosMain j i) = .rosDet j ⟨i.val, h⟩ ∧
              (cl24ToPerm B k hk py) (.rosDet j ⟨i.val, h⟩) = .gad (gadOfSlot B j ⟨i.val, h⟩) a1 ∧
              (cl24ToPerm B k hk py) (.gad (gadOfSlot B j ⟨i.val, h⟩) a1) =
                .rosMain j ⟨i.val + 1, by omega⟩
            else
              (cl24ToPerm B k hk py) (.rosMain j i) =
                .rosMain j ⟨(i.val + 1) % (occCount B j + k + 1), Nat.mod_lt _ (by omega)⟩ ∧
              (cl24ToPerm B k hk py) (.rosDet j ⟨i.val, h⟩) = .rosDet j ⟨i.val, h⟩
          else
            (cl24ToPerm B k hk py) (.rosMain j i) =
              .rosMain j ⟨(i.val + 1) % (occCount B j + k + 1), Nat.mod_lt _ (by omega)⟩) ∧
      (∀ g : Fin (yEdgesOf B).length,
        if cl24OnP B p g then
          ∀ a : Fin (2 * k - 1), 2 ≤ a.val → (cl24ToPerm B k hk py) (.gad g a) = .gad g a
        else ∀ a : Fin (2 * k - 1),
          (cl24ToPerm B k hk py) (.gad g a) =
            .gad g ⟨(a.val + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩) ∧
      (cl24AbpCyc B k hk p).length = B.len + 2 +
        (Finset.univ.filter fun g => cl24OnP B p g = true).card ∧
      (∀ j : Fin W, (cl24RosCyc B k hk p j).length = occCount B j + k + 1 +
        2 * (Finset.univ.filter fun r : Fin (occCount B j) =>
          cl24OnP B p (gadOfSlot B j r) = true).card) := by
  let V := CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)
  let a0 : Fin (2 * k - 1) := ⟨0, by omega⟩
  let a1 : Fin (2 * k - 1) := ⟨1, by omega⟩
  let onP (p : Fin (B.len + 1) → Fin B.numVerts) (g : Fin (yEdgesOf B).length) : Bool :=
    decide (∃ t : Fin B.len, p t.castSucc = gU B g ∧ p t.succ = gV B g)
  let abpSeg (p : Fin (B.len + 1) → Fin B.numVerts) (t : Fin B.len) : List V :=
    match (List.finRange (yEdgesOf B).length).find?
        (fun g => gU B g == p t.castSucc && gV B g == p t.succ) with
    | some g => [.abp (p t.castSucc), .gad g a0]
    | none => [.abp (p t.castSucc)]
  let abpCyc (p : Fin (B.len + 1) → Fin B.numVerts) : List V :=
    .alpha :: ((List.finRange B.len).flatMap (abpSeg p)) ++
      [.abp (p ⟨B.len, Nat.lt_succ_self B.len⟩)]
  let rosSeg (p : Fin (B.len + 1) → Fin B.numVerts) (j : Fin W)
      (i : Fin (occCount B j + k + 1)) : List V :=
    if h : i.val < occCount B j then
      let r : Fin (occCount B j) := ⟨i.val, h⟩
      if onP p (gadOfSlot B j r) then [.rosMain j i, .rosDet j r, .gad (gadOfSlot B j r) a1]
      else [.rosMain j i]
    else [.rosMain j i]
  let rosCyc (p : Fin (B.len + 1) → Fin B.numVerts) (j : Fin W) : List V :=
    (List.finRange (occCount B j + k + 1)).flatMap (rosSeg p j)
  let gadCyc (g : Fin (yEdgesOf B).length) : List V :=
    (List.finRange (2 * k - 1)).map fun a => .gad g a
  let allCycs (py : (Fin (B.len + 1) → Fin B.numVerts) × (Fin W → Bool)) : List (List V) :=
    abpCyc py.1 ::
      (((List.finRange W).filter fun j => py.2 j).map (rosCyc py.1)) ++
      (((List.finRange (yEdgesOf B).length).filter fun g => !onP py.1 g).map gadCyc)
  let toPerm (py : (Fin (B.len + 1) → Fin B.numVerts) × (Fin W → Bool)) : Equiv.Perm V :=
    disjCyclesPerm (allCycs py)
  intro py hpy
  obtain ⟨hp0, hpL, hsteps, hytrue⟩ := (Finset.mem_filter.mp hpy).2
  set p := py.1; set y := py.2
  obtain ⟨hlay, hinj⟩ := B.validPath_layer_and_inj p hp0 hsteps
  have hfind : ∀ t : Fin B.len, ∀ g,
      ((List.finRange (yEdgesOf B).length).find? (fun g => gU B g == p t.castSucc && gV B g == p t.succ) = some g) ↔
      (gU B g = p t.castSucc ∧ gV B g = p t.succ) := fun t g => by
    constructor
    · intro h; have h1 := List.find?_some h; simp at h1; exact h1
    · rintro ⟨hu, hv⟩
      cases hf : (List.finRange (yEdgesOf B).length).find?
          (fun g => gU B g == p t.castSucc && gV B g == p t.succ) with
      | none => have hno := List.find?_eq_none.mp hf g (List.mem_finRange g); simp [hu, hv] at hno
      | some g' =>
          have h1 := List.find?_some hf; simp at h1
          exact congrArg some (gUV_inj B (h1.1.trans hu.symm) (h1.2.trans hv.symm))
  have honP_y : ∀ g, onP p g = true → y (gJ B g) = true := fun g hg => by
    simp only [onP, decide_eq_true_eq] at hg; obtain ⟨t, hu, hv⟩ := hg
    exact hytrue t (gJ B g) (by rw [hu, hv]; exact g_yEdgeVar B g)
  have hmem_abp : ∀ v, v ∈ abpCyc p ↔
      v = .alpha ∨ (∃ t : Fin (B.len + 1), v = .abp (p t)) ∨ (∃ g, onP p g = true ∧ v = .gad g a0) := fun v => by
    simp only [abpCyc, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
      List.mem_finRange, true_and, List.mem_nil_iff, or_false]
    constructor
    · rintro (rfl | (⟨t, ht⟩ | rfl))
      · exact Or.inl rfl
      · dsimp only [abpSeg] at ht
        cases hf : (List.finRange (yEdgesOf B).length).find?
            (fun g => gU B g == p t.castSucc && gV B g == p t.succ) with
        | none => rw [hf] at ht; simp at ht; exact Or.inr (Or.inl ⟨t.castSucc, ht⟩)
        | some g =>
            rw [hf] at ht; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
            rcases ht with rfl | rfl
            · exact Or.inr (Or.inl ⟨t.castSucc, rfl⟩)
            · have hguv := (hfind t g).mp hf
              exact Or.inr (Or.inr ⟨g, by simp [onP]; exact ⟨t, hguv.1.symm, hguv.2.symm⟩, rfl⟩)
      · exact Or.inr (Or.inl ⟨⟨B.len, Nat.lt_succ_self B.len⟩, rfl⟩)
    · rintro (rfl | ⟨t, rfl⟩ | ⟨g, hg, rfl⟩)
      · exact Or.inl rfl
      · by_cases ht : t.val < B.len
        · right; left; refine ⟨⟨t.val, ht⟩, ?_⟩
          dsimp only [abpSeg]; cases (List.finRange (yEdgesOf B).length).find? _ <;> simp
        · right; right; congr 2; exact Fin.ext (by dsimp; have := t.isLt; omega)
      · simp only [onP, decide_eq_true_eq] at hg; obtain ⟨t, hu, hv⟩ := hg
        right; left; refine ⟨t, ?_⟩; dsimp only [abpSeg]; rw [(hfind t g).mpr ⟨hu.symm, hv.symm⟩]; simp
  have hmem_ros : ∀ j v, v ∈ rosCyc p j ↔
      (∃ i, v = .rosMain j i) ∨
      (∃ r : Fin (occCount B j), onP p (gadOfSlot B j r) = true ∧ (v = .rosDet j r ∨ v = .gad (gadOfSlot B j r) a1)) :=
        fun j v => by
    simp only [rosCyc, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, hi⟩; dsimp only [rosSeg] at hi
      split_ifs at hi with hlt hon
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨⟨i.val, hlt⟩, hon, Or.inl rfl⟩
        · exact Or.inr ⟨⟨i.val, hlt⟩, hon, Or.inr rfl⟩
      · simp at hi; exact Or.inl ⟨i, hi⟩
      · simp at hi; exact Or.inl ⟨i, hi⟩
    · rintro (⟨i, rfl⟩ | ⟨r, hon, rfl | rfl⟩)
      · refine ⟨i, ?_⟩; dsimp only [rosSeg]; split_ifs <;> simp
      · refine ⟨⟨r.val, by have := r.isLt; omega⟩, ?_⟩; dsimp only [rosSeg]; simp [r.isLt, hon]
      · refine ⟨⟨r.val, by have := r.isLt; omega⟩, ?_⟩; dsimp only [rosSeg]; simp [r.isLt, hon]
  have hmem_gad : ∀ g v, v ∈ gadCyc g ↔ ∃ a : Fin (2 * k - 1), v = .gad g a := fun g v => by
    simp only [gadCyc, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
  have habp_len : (abpCyc p).length = B.len + 2 + (Finset.univ.filter fun g => onP p g = true).card := by
    have h1 : (abpCyc p).length = 1 + ((List.finRange B.len).map fun t => (abpSeg p t).length).sum + 1 := by
      simp [abpCyc, List.length_flatMap]; omega
    have h2 : ((List.finRange B.len).map fun t => (abpSeg p t).length).sum =
        B.len + (Finset.univ.filter fun g => onP p g = true).card := by
      have hsum : ((List.finRange B.len).map fun t => (abpSeg p t).length).sum =
          ∑ t : Fin B.len, (1 + if ∃ g, gU B g = p t.castSucc ∧ gV B g = p t.succ then 1 else 0) := by
        rw [← Fin.sum_univ_def]; refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [abpSeg]
        cases hf : (List.finRange (yEdgesOf B).length).find?
            (fun g => gU B g == p t.castSucc && gV B g == p t.succ) with
        | none =>
            rw [ite_eq_right]; · simp
            · rintro ⟨g, hu, hv⟩; rw [(hfind t g).mpr ⟨hu, hv⟩] at hf; cases hf
        | some g => rw [ite_eq_left ⟨g, (hfind t g).mp hf⟩]; simp
      rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      congr 1; rw [Finset.sum_boole, Nat.cast_id]
      refine Finset.card_bij (fun t ht => ((Finset.mem_filter.mp ht).2).choose) ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and, onP, decide_eq_true_eq]
        exact ⟨t, ((Finset.mem_filter.mp ht).2).choose_spec.1.symm, ((Finset.mem_filter.mp ht).2).choose_spec.2.symm⟩
      · intro t₁ h₁ t₂ h₂ heq
        have hs1 := ((Finset.mem_filter.mp h₁).2).choose_spec; have hs2 := ((Finset.mem_filter.mp h₂).2).choose_spec
        rw [heq] at hs1; exact Fin.ext (by have := congrArg Fin.val (hinj (hs1.1.symm.trans hs2.1)); exact this)
      · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and, onP, decide_eq_true_eq] at hg
        obtain ⟨t, hu, hv⟩ := hg
        have hex : ∃ g', gU B g' = p t.castSucc ∧ gV B g' = p t.succ := ⟨g, hu.symm, hv.symm⟩
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩, gUV_inj B (hex.choose_spec.1.trans hu)
          (hex.choose_spec.2.trans hv)⟩
    omega
  have hros_len : ∀ j : Fin W, (rosCyc p j).length = occCount B j + k + 1 +
      2 * (Finset.univ.filter fun r : Fin (occCount B j) => onP p (gadOfSlot B j r) = true).card := fun j => by
    have h1 : (rosCyc p j).length =
        ∑ i : Fin (occCount B j + k + 1),
          (1 + if h : i.val < occCount B j then (if onP p (gadOfSlot B j ⟨i.val, h⟩) then 2 else 0) else 0) := by
      simp only [rosCyc, rosSeg, List.length_flatMap, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    congr 1
    have h2 : ∑ i : Fin (occCount B j + k + 1),
          (if h : i.val < occCount B j then (if onP p (gadOfSlot B j ⟨i.val, h⟩) then 2 else 0) else 0) =
        ∑ r : Fin (occCount B j), (if onP p (gadOfSlot B j r) then 2 else 0) := by
      let emb : Fin (occCount B j) → Fin (occCount B j + k + 1) := fun r => ⟨r.val, by have := r.isLt; omega⟩
      have hemb_inj : Function.Injective emb := fun r₁ r₂ h =>
        Fin.ext (congrArg (Fin.val : Fin (occCount B j + k + 1) → Nat) h)
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [emb]; rw [dite_eq_left r.isLt]
      · intro i _ hi
        have hnot : ¬ i.val < occCount B j := fun hlt =>
          hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [dite_eq_right hnot]
    rw [h2, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have habp_nd : (abpCyc p).Nodup := by
    have hseg_tag : ∀ t v, v ∈ abpSeg p t →
        v = .abp (p t.castSucc) ∨ ∃ g, v = .gad g a0 ∧ gU B g = p t.castSucc := fun t v hv => by
      dsimp only [abpSeg] at hv
      cases hf : (List.finRange (yEdgesOf B).length).find?
          (fun g => gU B g == p t.castSucc && gV B g == p t.succ) with
      | none => rw [hf] at hv; simp at hv; exact Or.inl hv
      | some g =>
          rw [hf] at hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨g, rfl, ((hfind t g).mp hf).1⟩
    have hflat : ((List.finRange B.len).flatMap (abpSeg p)).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun t _ => ?_, (List.nodup_finRange B.len).imp fun hne v hv1 hv2 => ?_⟩
      · dsimp only [abpSeg]; cases (List.finRange (yEdgesOf B).length).find? _ <;> simp
      · rcases hseg_tag _ v hv1 with rfl | ⟨g1, rfl, hu1⟩ <;> rcases hseg_tag _ _ hv2 with h2 | ⟨g2, h2, hu2⟩
        · have hp' := hinj (by injection h2)
          exact hne (Fin.ext (congrArg (Fin.val : Fin (B.len + 1) → Nat) hp'))
        · cases h2
        · cases h2
        · injection h2 with hg _; subst hg
          have hp' := hinj (hu1.symm.trans hu2)
          exact hne (Fin.ext (congrArg (Fin.val : Fin (B.len + 1) → Nat) hp'))
    simp only [abpCyc, List.cons_append, List.nodup_cons, List.nodup_append,
      List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.mem_nil_iff, or_false]
    refine ⟨?_, hflat, ⟨not_false, List.nodup_nil⟩, fun v hv w hw hvw => ?_⟩
    · rintro (⟨t, ht⟩ | h)
      · rcases hseg_tag t .alpha ht with h1 | ⟨_, h1, _⟩ <;> cases h1
      · cases h
    · subst hvw; subst hw; obtain ⟨t, ht⟩ := hv
      rcases hseg_tag t _ ht with h1 | ⟨_, h1, _⟩
      · have hp' := hinj (by injection h1); have := congrArg Fin.val hp'; dsimp at this; omega
      · cases h1
  have hros_nd : ∀ j, (rosCyc p j).Nodup := fun j => by
    have hrseg_tag : ∀ i v, v ∈ rosSeg p j i →
        v = .rosMain j i ∨ ∃ h : i.val < occCount B j,
          v = .rosDet j ⟨i.val, h⟩ ∨ v = .gad (gadOfSlot B j ⟨i.val, h⟩) a1 := fun i v hv => by
      dsimp only [rosSeg] at hv; split_ifs at hv with hlt hon
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨hlt, Or.inl rfl⟩
        · exact Or.inr ⟨hlt, Or.inr rfl⟩
      · simp at hv; exact Or.inl hv
      · simp at hv; exact Or.inl hv
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => ?_, (List.nodup_finRange _).imp fun hne v hv1 hv2 => ?_⟩
    · dsimp only [rosSeg]; split_ifs <;> simp
    · rcases hrseg_tag _ v hv1 with rfl | ⟨h1, rfl | rfl⟩ <;>
        rcases hrseg_tag _ _ hv2 with h2 | ⟨h2lt, h2 | h2⟩
      · injection h2 with _ hi; exact hne hi
      · cases h2
      · cases h2
      · cases h2
      · injection h2 with _ hr
        exact hne (Fin.ext (congrArg (Fin.val : Fin (occCount B j) → Nat) hr))
      · cases h2
      · cases h2
      · cases h2
      · injection h2 with hg _; have hs := congrArg (fun g => (slotOfGad B g).val) hg
        simp only [slotOfGad_gadOfSlot] at hs; exact hne (Fin.ext hs)
  have hgad_nd : ∀ g, (gadCyc g).Nodup := fun g =>
    (List.nodup_finRange _).map fun _ _ h => by injection h
  have hall_nd : ∀ C ∈ allCycs py, C.Nodup ∧ C ≠ [] ∧ C.length ≠ k := by
    intro C hC; simp only [allCycs, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_filter, List.mem_finRange, true_and] at hC
    rcases hC with rfl | ⟨j, _, rfl⟩ | ⟨g, _, rfl⟩
    · exact ⟨habp_nd, by simp [abpCyc], by rw [habp_len]; omega⟩
    · exact ⟨hros_nd j, fun h => by have := congrArg List.length h; rw [hros_len j] at this; simp at this,
        by rw [hros_len j]; omega⟩
    · exact ⟨hgad_nd g, fun h => by have := congrArg List.length h; simp [gadCyc] at this; omega,
        by simp [gadCyc]; omega⟩
  have hall_disj : (allCycs py).Pairwise fun C₁ C₂ => ∀ v, v ∈ C₁ → v ∉ C₂ := by
    have hros_pw : (((List.finRange W).filter fun j => y j).map (rosCyc p)).Pairwise
        fun C₁ C₂ => ∀ v, v ∈ C₁ → v ∉ C₂ := by
      rw [List.pairwise_map]
      exact ((List.nodup_finRange W).filter _).imp fun hne v hv1 hv2 => by
        rw [hmem_ros] at hv1 hv2
        rcases hv1 with ⟨_, rfl⟩ | ⟨r1, _, rfl | rfl⟩ <;> rcases hv2 with ⟨_, h⟩ | ⟨r2, _, h | h⟩
        all_goals first | (injection h with hj _; exact hne hj) |
          (injection h with hg _; have := congrArg (gJ B) hg; simp only [gJ_gadOfSlot] at this; exact hne this) |
          cases h
    have hgad_pw : (((List.finRange (yEdgesOf B).length).filter fun g => !onP p g).map gadCyc).Pairwise
        fun C₁ C₂ => ∀ v, v ∈ C₁ → v ∉ C₂ := by
      rw [List.pairwise_map]
      exact ((List.nodup_finRange _).filter _).imp fun hne v hv1 hv2 => by
        rw [hmem_gad] at hv1 hv2; obtain ⟨_, rfl⟩ := hv1; obtain ⟨_, h⟩ := hv2
        injection h with hg _; exact hne hg
    simp only [allCycs, List.cons_append, List.pairwise_cons, List.pairwise_append]
    refine ⟨fun C hC v hv1 hv2 => ?_, hros_pw, hgad_pw, fun C₁ hC₁ C₂ hC₂ v hv1 hv2 => ?_⟩
    · simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hC
      rw [hmem_abp] at hv1
      rcases hC with ⟨j, _, rfl⟩ | ⟨g, hg, rfl⟩
      · rw [hmem_ros] at hv2
        rcases hv1 with rfl | ⟨_, rfl⟩ | ⟨g, _, rfl⟩ <;> rcases hv2 with ⟨_, h⟩ | ⟨_, _, h | h⟩
        all_goals try cases h
        injection h with _ ha; have := congrArg Fin.val ha; simp [a0, a1] at this
      · rw [hmem_gad] at hv2; obtain ⟨a, ha⟩ := hv2
        rcases hv1 with rfl | ⟨_, rfl⟩ | ⟨g', hg', rfl⟩
        · cases ha
        · cases ha
        · injection ha with hgg _; subst hgg; rw [hg'] at hg; cases hg
    · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hC₁ hC₂
      obtain ⟨j, _, rfl⟩ := hC₁; obtain ⟨g, hg, rfl⟩ := hC₂
      rw [hmem_ros] at hv1; rw [hmem_gad] at hv2; obtain ⟨a, ha⟩ := hv2
      rcases hv1 with ⟨_, rfl⟩ | ⟨r, hon, rfl | rfl⟩
      · cases ha
      · cases ha
      · injection ha with hgg _; subst hgg; rw [hon] at hg; cases hg
  have hall_nd2 : ∀ C ∈ allCycs py, C.Nodup ∧ C ≠ [] := fun C hC => ⟨(hall_nd C hC).1, (hall_nd C hC).2.1⟩
  have hsp := disjCyclesPerm_spec (allCycs py) hall_nd2 hall_disj
  have habp_mem : abpCyc p ∈ allCycs py := List.mem_cons_self
  have hα : (toPerm py) .alpha = .abp B.srcVert := by
    rw [disjCyclesPerm_apply_of_mem hall_nd2 hall_disj habp_mem (by simp [abpCyc])]
    have h0 : (0 : Nat) < B.len := by omega
    have hfr : List.finRange B.len = ⟨0, h0⟩ :: (List.finRange B.len).drop 1 := by
      simpa using finRange_split (⟨0, h0⟩ : Fin B.len)
    have hseg0 : ∃ rest, abpSeg p ⟨0, h0⟩ = .abp B.srcVert :: rest := by
      dsimp only [abpSeg]
      have hp0' : p (⟨0, h0⟩ : Fin B.len).castSucc = B.srcVert := hp0
      cases (List.finRange _).find? _ <;> [exact ⟨[], by rw [hp0']⟩; exact ⟨[_], by rw [hp0']⟩]
    obtain ⟨rest, hrest⟩ := hseg0
    exact listCyclePerm_apply_pair habp_nd (l₁ := [])
      (l₂ := rest ++ ((List.finRange B.len).drop 1).flatMap (abpSeg p) ++ [.abp (p ⟨B.len, Nat.lt_succ_self B.len⟩)])
      (by dsimp only [abpCyc]; rw [hfr, List.flatMap_cons, hrest]; simp [List.append_assoc])
  have hsnk : (toPerm py) (.abp B.snkVert) = .alpha := by
    have hmem : .abp B.snkVert ∈ abpCyc p :=
      (hmem_abp _).mpr (Or.inr (Or.inl ⟨⟨B.len, Nat.lt_succ_self B.len⟩, by rw [hpL]⟩))
    rw [disjCyclesPerm_apply_of_mem hall_nd2 hall_disj habp_mem hmem]
    exact listCyclePerm_apply_last_head habp_nd (mid := (List.finRange B.len).flatMap (abpSeg p)) (by
      simp [abpCyc, hpL])
  have hpath_step : ∀ t : Fin B.len,
      match (List.finRange (yEdgesOf B).length).find? (fun g => gU B g == p t.castSucc && gV B g == p t.succ) with
      | some g => (toPerm py) (.abp (p t.castSucc)) = .gad g a0 ∧ (toPerm py) (.gad g a0) = .abp (p t.succ)
      | none => (toPerm py) (.abp (p t.castSucc)) = .abp (p t.succ) := fun t => by
    have hfr := finRange_split t
    have hnext : ∃ mid',
      ((List.finRange B.len).drop (t.val + 1)).flatMap (abpSeg p) ++ [.abp (p ⟨B.len, Nat.lt_succ_self B.len⟩)] =
        .abp (p t.succ) :: mid' := by
      by_cases hlt : t.val + 1 < B.len
      · have hd : (List.finRange B.len).drop (t.val + 1) =
        ⟨t.val + 1, hlt⟩ :: (List.finRange B.len).drop (t.val + 2) := by
          rw [List.drop_eq_getElem_cons (by simp [hlt])]; simp
        rw [hd, List.flatMap_cons]; dsimp only [abpSeg]
        have hpeq : p (⟨t.val + 1, hlt⟩ : Fin B.len).castSucc = p t.succ := rfl
        cases hf : (List.finRange (yEdgesOf B).length).find?
            (fun g => gU B g == p (⟨t.val + 1, hlt⟩ : Fin B.len).castSucc &&
              gV B g == p (⟨t.val + 1, hlt⟩ : Fin B.len).succ) with
        | none => exact ⟨((List.finRange B.len).drop (t.val + 2)).flatMap (abpSeg p) ++
            [.abp (p ⟨B.len, Nat.lt_succ_self B.len⟩)],
              by simp only [List.cons_append, List.nil_append, hpeq]; rfl⟩
        | some g => exact ⟨.gad g a0 :: (((List.finRange B.len).drop (t.val + 2)).flatMap (abpSeg p) ++
            [.abp (p ⟨B.len, Nat.lt_succ_self B.len⟩)]),
              by simp only [List.cons_append, List.nil_append, hpeq]; rfl⟩
      · have hd : (List.finRange B.len).drop (t.val + 1) = [] := List.drop_eq_nil_of_le (by simp; omega)
        have hteq : (⟨B.len, Nat.lt_succ_self B.len⟩ : Fin (B.len + 1)) = t.succ :=
          Fin.ext (by dsimp; have := t.isLt; omega)
        rw [hd, List.flatMap_nil, List.nil_append, hteq]; exact ⟨[], rfl⟩
    obtain ⟨mid', hmid'⟩ := hnext
    have habp_eq : abpCyc p = (.alpha :: ((List.finRange B.len).take t.val).flatMap (abpSeg p)) ++
        abpSeg p t ++ .abp (p t.succ) :: mid' := by
      simp only [abpCyc, List.cons_append, List.append_assoc]; congr 1
      conv_lhs => rw [hfr]
      simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc, hmid']
    have hseg_t : abpSeg p t =
        match (List.finRange (yEdgesOf B).length).find? (fun g => gU B g == p t.castSucc && gV B g == p t.succ) with
        | some g => [.abp (p t.castSucc), .gad g a0]
        | none => [.abp (p t.castSucc)] := rfl
    rw [hseg_t] at habp_eq
    cases hf : (List.finRange (yEdgesOf B).length).find?
        (fun g => gU B g == p t.castSucc && gV B g == p t.succ) with
    | none =>
        rw [hf] at habp_eq; dsimp only at habp_eq ⊢
        have hm1 : .abp (p t.castSucc) ∈ abpCyc p := (hmem_abp _).mpr (Or.inr (Or.inl ⟨t.castSucc, rfl⟩))
        rw [disjCyclesPerm_apply_of_mem hall_nd2 hall_disj habp_mem hm1]
        exact listCyclePerm_apply_pair habp_nd
          (l₁ := .alpha :: ((List.finRange B.len).take t.val).flatMap (abpSeg p)) (l₂ := mid')
          (by rw [habp_eq]; simp only [List.append_assoc, List.cons_append, List.nil_append])
    | some g =>
        rw [hf] at habp_eq; dsimp only at habp_eq ⊢
        have hguv := (hfind t g).mp hf
        have hm1 : .abp (p t.castSucc) ∈ abpCyc p := (hmem_abp _).mpr (Or.inr (Or.inl ⟨t.castSucc, rfl⟩))
        have hm2 : .gad g a0 ∈ abpCyc p := (hmem_abp _).mpr
          (Or.inr (Or.inr ⟨g, by simp [onP]; exact ⟨t, hguv.1.symm, hguv.2.symm⟩, rfl⟩))
        rw [disjCyclesPerm_apply_of_mem hall_nd2 hall_disj habp_mem hm1,
          disjCyclesPerm_apply_of_mem hall_nd2 hall_disj habp_mem hm2]
        exact ⟨listCyclePerm_apply_pair habp_nd
            (l₁ := .alpha :: ((List.finRange B.len).take t.val).flatMap (abpSeg p))
            (l₂ := .abp (p t.succ) :: mid')
            (by rw [habp_eq]; simp only [List.append_assoc, List.cons_append, List.nil_append]),
          listCyclePerm_apply_pair habp_nd
            (l₁ := (.alpha :: ((List.finRange B.len).take t.val).flatMap (abpSeg p)) ++ [.abp (p t.castSucc)])
            (l₂ := mid')
            (by rw [habp_eq]; simp only [List.append_assoc, List.cons_append, List.nil_append])⟩
  have hoff_abp : ∀ u : Fin B.numVerts, (∀ t : Fin (B.len + 1), p t ≠ u) → (toPerm py) (.abp u) = .abp u :=
    fun u hu => by
    apply hsp.2.1; intro C hC hmem
    simp only [allCycs, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_filter, List.mem_finRange, true_and] at hC
    rcases hC with rfl | ⟨j, _, rfl⟩ | ⟨g, _, rfl⟩
    · rw [hmem_abp] at hmem; rcases hmem with h | ⟨t, h⟩ | ⟨_, _, h⟩
      · cases h
      · exact hu t (by injection h with h'; exact h'.symm)
      · cases h
    · rw [hmem_ros] at hmem; rcases hmem with ⟨_, h⟩ | ⟨_, _, h | h⟩ <;> cases h
    · rw [hmem_gad] at hmem; obtain ⟨_, h⟩ := hmem; cases h
  have hros_false : ∀ j : Fin W, y j = false →
      (∀ i, (toPerm py) (.rosMain j i) = .rosMain j i) ∧ ∀ r, (toPerm py) (.rosDet j r) = .rosDet j r := fun j hj => by
    have hnot : ∀ v, (v ∈ Set.range (CL24Vert.rosMain j) ∨ v ∈ Set.range (CL24Vert.rosDet j)) →
        ∀ C ∈ allCycs py, v ∉ C := fun v hv C hC hmem => by
      simp only [allCycs, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_filter, List.mem_finRange, true_and] at hC
      rcases hv with ⟨i, rfl⟩ | ⟨r, rfl⟩ <;> rcases hC with rfl | ⟨j', hj', rfl⟩ | ⟨g, _, rfl⟩
      · rw [hmem_abp] at hmem; rcases hmem with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
      · rw [hmem_ros] at hmem; rcases hmem with ⟨_, h⟩ | ⟨_, _, h | h⟩
        · injection h with hjj _; cases hjj; dsimp only [y] at hj; rw [hj] at hj'; cases hj'
        · cases h
        · cases h
      · rw [hmem_gad] at hmem; obtain ⟨_, h⟩ := hmem; cases h
      · rw [hmem_abp] at hmem; rcases hmem with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
      · rw [hmem_ros] at hmem; rcases hmem with ⟨_, h⟩ | ⟨_, _, h | h⟩
        · cases h
        · injection h with hjj _; cases hjj; dsimp only [y] at hj; rw [hj] at hj'; cases hj'
        · cases h
      · rw [hmem_gad] at hmem; obtain ⟨_, h⟩ := hmem; cases h
    exact ⟨fun i => hsp.2.1 _ (hnot _ (Or.inl ⟨i, rfl⟩)), fun r => hsp.2.1 _ (hnot _ (Or.inr ⟨r, rfl⟩))⟩
  have hros_true : ∀ j : Fin W, y j = true →
      ∀ i : Fin (occCount B j + k + 1),
        if h : i.val < occCount B j then
          if onP p (gadOfSlot B j ⟨i.val, h⟩) then
            (toPerm py) (.rosMain j i) = .rosDet j ⟨i.val, h⟩ ∧
            (toPerm py) (.rosDet j ⟨i.val, h⟩) = .gad (gadOfSlot B j ⟨i.val, h⟩) a1 ∧
            (toPerm py) (.gad (gadOfSlot B j ⟨i.val, h⟩) a1) = .rosMain j ⟨i.val + 1, by omega⟩
          else
            (toPerm py) (.rosMain j i) = .rosMain j ⟨(i.val + 1) % (occCount B j + k + 1), Nat.mod_lt _ (by omega)⟩ ∧
            (toPerm py) (.rosDet j ⟨i.val, h⟩) = .rosDet j ⟨i.val, h⟩
        else
          (toPerm py) (.rosMain j i) = .rosMain j ⟨(i.val + 1) % (occCount B j + k + 1), Nat.mod_lt _ (by omega)⟩ :=
            fun j hj i => by
    have hrmem : rosCyc p j ∈ allCycs py := by
      simp only [allCycs, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_filter, List.mem_finRange, true_and]; right; left; exact ⟨j, hj, rfl⟩
    have hdet_off : ∀ r : Fin (occCount B j), onP p (gadOfSlot B j r) = false →
        (toPerm py) (.rosDet j r) = .rosDet j r := fun r hof => by
      apply hsp.2.1; intro C hC hmem
      simp only [allCycs, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_filter, List.mem_finRange, true_and] at hC
      rcases hC with rfl | ⟨j', _, rfl⟩ | ⟨g, _, rfl⟩
      · rw [hmem_abp] at hmem; rcases hmem with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
      · rw [hmem_ros] at hmem; rcases hmem with ⟨_, h⟩ | ⟨r', hon', h | h⟩
        · cases h
        · injection h with hjj hrr; subst hjj
          have hr' : r = r' := eq_of_heq hrr; subst hr'; rw [hof] at hon'; cases hon'
        · cases h
      · rw [hmem_gad] at hmem; obtain ⟨_, h⟩ := hmem; cases h
    by_cases hlast : i.val + 1 = occCount B j + k + 1
    · have hnotlt : ¬ i.val < occCount B j := by omega
      rw [dite_eq_right hnotlt]
      have hmod0 : (i.val + 1) % (occCount B j + k + 1) = 0 := by rw [hlast, Nat.mod_self]
      have hm0 : .rosMain j i ∈ rosCyc p j := (hmem_ros j _).mpr (Or.inl ⟨i, rfl⟩)
      rw [disjCyclesPerm_apply_of_mem hall_nd2 hall_disj hrmem hm0]
      have hhead : ∃ mid, rosCyc p j = .rosMain j ⟨0, by omega⟩ :: mid ++ [.rosMain j i] := by
        have hfr1 := finRange_split i
        have hdrop : (List.finRange (occCount B j + k + 1)).drop (i.val + 1) = [] :=
          List.drop_eq_nil_of_le (by simp; omega)
        have htake0 : ∃ ts, (List.finRange (occCount B j + k + 1)).take i.val = ⟨0, by omega⟩ :: ts := by
          have h0lt : 0 < ((List.finRange (occCount B j + k + 1)).take i.val).length := by
            rw [List.length_take, List.length_finRange]; omega
          cases htk : (List.finRange (occCount B j + k + 1)).take i.val with
          | nil => rw [htk] at h0lt; cases h0lt
          | cons a ts =>
              have ha : a = ⟨0, by omega⟩ := by
                have h := congrArg (fun l => l[0]?) htk; simp [show 0 < i.val by omega] at h; exact h.symm
              exact ⟨ts, by rw [ha]⟩
        obtain ⟨ts, hts⟩ := htake0
        have hseg0 : ∃ r0, rosSeg p j ⟨0, by omega⟩ = .rosMain j ⟨0, by omega⟩ :: r0 := by
          dsimp only [rosSeg]; split_ifs <;> [exact ⟨_, rfl⟩; exact ⟨[], rfl⟩; exact ⟨[], rfl⟩]
        obtain ⟨r0, hr0⟩ := hseg0
        refine ⟨r0 ++ ts.flatMap (rosSeg p j), ?_⟩
        have hrc : rosCyc p j =
          ((List.finRange (occCount B j + k + 1)).take i.val).flatMap (rosSeg p j) ++ rosSeg p j i := by
          dsimp only [rosCyc]; conv_lhs => rw [hfr1]
          simp [hdrop, List.flatMap_append]
        rw [hrc, hts, List.flatMap_cons, hr0, show rosSeg p j i = [.rosMain j i] by simp [rosSeg, hnotlt]]
        simp [List.append_assoc]
      obtain ⟨mid, hmid⟩ := hhead
      rw [listCyclePerm_apply_last_head (hros_nd j) hmid]; congr 1; exact Fin.ext hmod0.symm
    · have hlt_next : i.val + 1 < occCount B j + k + 1 := by omega
      have hmod : (i.val + 1) % (occCount B j + k + 1) = i.val + 1 := Nat.mod_eq_of_lt hlt_next
      have hfr := finRange_split i
      have hdrop : (List.finRange (occCount B j + k + 1)).drop (i.val + 1) =
          ⟨i.val + 1, hlt_next⟩ :: (List.finRange (occCount B j + k + 1)).drop (i.val + 2) := by
        rw [List.drop_eq_getElem_cons (by simp [hlt_next])]; simp
      have hnext_seg : ∃ r1, rosSeg p j ⟨i.val + 1, hlt_next⟩ = .rosMain j ⟨i.val + 1, hlt_next⟩ :: r1 := by
        dsimp only [rosSeg]; split_ifs <;> [exact ⟨_, rfl⟩; exact ⟨[], rfl⟩; exact ⟨[], rfl⟩]
      obtain ⟨r1, hr1⟩ := hnext_seg
      have hrc_eq : rosCyc p j = ((List.finRange (occCount B j + k + 1)).take i.val).flatMap (rosSeg p j) ++
          rosSeg p j i ++ .rosMain j ⟨i.val + 1, hlt_next⟩ :: (r1 ++ ((List.finRange _).drop (i.val + 2)).flatMap
            (rosSeg p j)) := by
        dsimp only [rosCyc]; conv_lhs => rw [hfr]
        rw [hdrop, List.flatMap_append, List.flatMap_cons, List.flatMap_cons, hr1]; simp [List.append_assoc]
      have hm0 : .rosMain j i ∈ rosCyc p j := (hmem_ros j _).mpr (Or.inl ⟨i, rfl⟩)
      by_cases hlt : i.val < occCount B j
      · rw [dite_eq_left hlt]
        by_cases hon : onP p (gadOfSlot B j ⟨i.val, hlt⟩) = true
        · rw [ite_eq_left hon]
          have hsegi : rosSeg p j i = [.rosMain j i, .rosDet j ⟨i.val, hlt⟩, .gad (gadOfSlot B j ⟨i.val, hlt⟩) a1] := by
            simp [rosSeg, hlt, hon]
          rw [hsegi] at hrc_eq
          have hm1 : .rosDet j ⟨i.val, hlt⟩ ∈ rosCyc p j := (hmem_ros j _).mpr (Or.inr ⟨⟨i.val, hlt⟩, hon, Or.inl rfl⟩)
          have hm2 : .gad (gadOfSlot B j ⟨i.val, hlt⟩) a1 ∈ rosCyc p j :=
            (hmem_ros j _).mpr (Or.inr ⟨⟨i.val, hlt⟩, hon, Or.inr rfl⟩)
          rw [disjCyclesPerm_apply_of_mem hall_nd2 hall_disj hrmem hm0,
            disjCyclesPerm_apply_of_mem hall_nd2 hall_disj hrmem hm1,
            disjCyclesPerm_apply_of_mem hall_nd2 hall_disj hrmem hm2]
          exact ⟨listCyclePerm_apply_pair (hros_nd j) (by simpa [List.append_assoc] using hrc_eq),
            listCyclePerm_apply_pair (hros_nd j)
              (l₁ := ((List.finRange _).take i.val).flatMap (rosSeg p j) ++ [.rosMain j i])
              (l₂ := _) (by simpa [List.append_assoc] using hrc_eq),
            listCyclePerm_apply_pair (hros_nd j)
              (l₁ := ((List.finRange _).take i.val).flatMap (rosSeg p j) ++ [.rosMain j i, .rosDet j ⟨i.val, hlt⟩])
              (l₂ := _) (by simpa [List.append_assoc] using hrc_eq)⟩
        · have hof : onP p (gadOfSlot B j ⟨i.val, hlt⟩) = false := by
            cases h : onP p (gadOfSlot B j ⟨i.val, hlt⟩) <;> [rfl; exact False.elim (hon h)]
          rw [ite_eq_right hon]
          have hsegi : rosSeg p j i = [.rosMain j i] := by simp [rosSeg, hlt, hof]
          rw [hsegi] at hrc_eq
          rw [disjCyclesPerm_apply_of_mem hall_nd2 hall_disj hrmem hm0]
          have hstep1 : listCyclePerm (rosCyc p j) (.rosMain j i) =
              .rosMain j ⟨(i.val + 1) % (occCount B j + k + 1), Nat.mod_lt _ (by omega)⟩ := by
            rw [listCyclePerm_apply_pair (hros_nd j) (by simpa [List.append_assoc] using hrc_eq)]
            congr 1; exact Fin.ext hmod.symm
          exact ⟨hstep1, hdet_off ⟨i.val, hlt⟩ hof⟩
      · rw [dite_eq_right hlt]
        have hsegi : rosSeg p j i = [.rosMain j i] := by simp [rosSeg, hlt]
        rw [hsegi] at hrc_eq
        rw [disjCyclesPerm_apply_of_mem hall_nd2 hall_disj hrmem hm0,
          listCyclePerm_apply_pair (hros_nd j) (by simpa [List.append_assoc] using hrc_eq)]
        congr 1; exact Fin.ext hmod.symm
  have hgad_act : ∀ g : Fin (yEdgesOf B).length,
      if onP p g then ∀ a : Fin (2 * k - 1), 2 ≤ a.val → (toPerm py) (.gad g a) = .gad g a
      else ∀ a : Fin (2 * k - 1), (toPerm py) (.gad g a) =
        .gad g ⟨(a.val + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩ := fun g => by
    by_cases hon : onP p g = true
    · rw [ite_eq_left hon]; intro a ha
      apply hsp.2.1; intro C hC hmem
      simp only [allCycs, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_filter, List.mem_finRange, true_and] at hC
      rcases hC with rfl | ⟨j, _, rfl⟩ | ⟨g', hg', rfl⟩
      · rw [hmem_abp] at hmem; rcases hmem with h | ⟨_, h⟩ | ⟨_, _, h⟩
        · cases h
        · cases h
        · injection h with _ ha'; have := congrArg Fin.val ha'; dsimp [a0] at this; omega
      · rw [hmem_ros] at hmem; rcases hmem with ⟨_, h⟩ | ⟨_, _, h | h⟩
        · cases h
        · cases h
        · injection h with _ ha'; have := congrArg Fin.val ha'; dsimp [a1] at this; omega
      · rw [hmem_gad] at hmem; obtain ⟨_, h⟩ := hmem; injection h with hgg _; subst hgg; rw [hon] at hg'; cases hg'
    · rw [ite_eq_right hon]; intro a
      have hgmem : gadCyc g ∈ allCycs py := by
        simp only [allCycs, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
          List.mem_filter, List.mem_finRange, true_and]; right; right
        exact ⟨g, by cases h : onP p g <;> [rfl; exact False.elim (hon h)], rfl⟩
      have hstep := hsp.2.2.1 (gadCyc g) hgmem a.val (by simp [gadCyc, a.isLt])
      simp only [gadCyc, List.getElem_map, List.getElem_finRange, List.length_map,
        List.length_finRange] at hstep
      exact hstep
  exact ⟨hall_nd, hall_disj, hα, hpath_step, hsnk, hoff_abp, hros_false, hros_true, hgad_act, habp_len, hros_len⟩
open Classical in
private theorem cl24_toPerm_surj {R : Type} [CommRing R] {N W : Nat}
    (B : UniformSimpleABP R (N + W)) {k : Nat} (hk : 2 ≤ k) (hBlen : k ≤ B.len)
    (σ : Equiv.Perm (CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)))
    (hσ : cl24InSupp B k σ) (hno5 : ∀ g, ¬ IsMode5 B k hk σ g) :
    ∃ py ∈ ValidPY B, cl24ToPerm B k hk py = σ := by
  let V := CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)
  let a0 : Fin (2 * k - 1) := ⟨0, by omega⟩
  let a1 : Fin (2 * k - 1) := ⟨1, by omega⟩
  let onP (p : Fin (B.len + 1) → Fin B.numVerts) (g : Fin (yEdgesOf B).length) : Bool :=
    decide (∃ t : Fin B.len, p t.castSucc = gU B g ∧ p t.succ = gV B g)
  let toPerm := cl24ToPerm B k hk
  have hpy_props := cl24_toPerm_props B hk hBlen
  have hno6 : ∀ g, ¬ IsMode6 B k hk σ g := by
    have hcard := cl24_cut_mode5_eq_mode6 B hk hσ
    have h5z : (Finset.univ.filter (IsMode5 B k hk σ)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro g _; exact hno5 g
    rw [h5z] at hcard; intro g hg
    have hpos : 0 < (Finset.univ.filter (IsMode6 B k hk σ)).card :=
      Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩⟩
    omega
  have hm14 : ∀ g, IsMode1 B k hk σ g ∨ IsMode4 B k hk σ g := fun g => by
    rcases cl24_gadget_modes B hk hσ g with m1 | m4 | m5a | m5b | m6
    · exact Or.inl m1
    · exact Or.inr m4
    · exact False.elim (hno5 g (Or.inl m5a))
    · exact False.elim (hno5 g (Or.inr m5b))
    · exact False.elim (hno6 g m6)
  have hσα : σ .alpha = .abp B.srcVert := by
    have he := hσ.2 .alpha; cases h : σ .alpha with
    | abp v => rw [h] at he; dsimp only [cl24HasEdge] at he; rw [he]
    | _ => rw [h] at he; cases he
  have habp_step : ∀ u : Fin B.numVerts, σ (.abp u) ≠ .abp u → σ (.abp u) ≠ .alpha →
      ∃ v : Fin B.numVerts, u.val < v.val ∧ B.layer v = B.layer u + 1 ∧
        (B.edgeLabel u v).isSome = true ∧
        ((σ (.abp u) = .abp v ∧ yEdgeVar B u v = none) ∨
          ∃ g, IsMode4 B k hk σ g ∧ gU B g = u ∧ gV B g = v ∧
            σ (.abp u) = .gad g a0 ∧ σ (.gad g a0) = .abp v) := fun u hns hna => by
    have he := hσ.2 (.abp u)
    cases hv : σ (.abp u) with
    | abp v =>
        rw [hv] at he hns; dsimp only [cl24HasEdge] at he
        have hne : u ≠ v := fun h => hns (congrArg CL24Vert.abp h.symm)
        have h2 := he.resolve_left hne
        cases hl : B.edgeLabel u v with
        | none => rw [hl] at h2; cases h2.1
        | some a => exact ⟨v, B.hTopo u v a hl, B.hLayer u v a hl, h2.1, Or.inl ⟨rfl, h2.2⟩⟩
    | alpha => exact False.elim (hna hv)
    | gad g a =>
        rw [hv] at he; dsimp only [cl24HasEdge] at he
        have hae : a = a0 := Fin.ext he.2; rw [hae] at hv
        have hi0 : isGadIn0 B k hk σ g := by dsimp only [isGadIn0]; rw [← he.1]; exact hv
        have hm4 : IsMode4 B k hk σ g := (hm14 g).resolve_left fun m1 => by
          have hlast : σ (.gad g ⟨2 * k - 2, by omega⟩) = .gad g a0 := by
            rw [m1 ⟨2 * k - 2, by omega⟩]; congr 1; apply Fin.ext; dsimp [a0]
            rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega, Nat.mod_self]
          have := σ.injective (hi0.trans hlast.symm); cases this
        exact ⟨gV B g, by rw [he.1]; exact g_lt B g, by rw [he.1]; exact g_layer B g,
          by rw [he.1, g_edgeLabel B g]; rfl, Or.inr ⟨g, hm4, he.1.symm, rfl, by rw [hae], hm4.2.1⟩⟩
    | rosMain _ _ | rosDet _ _ => rw [hv] at he; cases he
  have habp_hits_alpha : ∀ u : Fin B.numVerts, σ (.abp u) ≠ .abp u →
      ∃ r : Nat, (σ ^ r) (.abp u) = .alpha := fun u hns => by
    let Orb : Finset (Fin B.numVerts) := Finset.univ.filter fun u' => ∃ r : Nat, (σ ^ r) (.abp u) = .abp u'
    have hne : Orb.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, 0, rfl⟩⟩
    obtain ⟨uMax, huMax_mem, huMax_ge⟩ := Orb.exists_max_image (fun w => w.val) hne
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp huMax_mem).2
    have hnsMax : σ (.abp uMax) ≠ .abp uMax := fun hfix => by
      have h1 : σ (.abp u) = .abp u := by
        apply (σ ^ r).injective
        rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, hr, hfix]
      exact hns h1
    by_cases hα' : σ (.abp uMax) = .alpha
    · exact ⟨r + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hr, hα']⟩
    · exfalso
      obtain ⟨v, hlt, _, _, hv⟩ := habp_step uMax hnsMax hα'
      have hv_mem : v ∈ Orb := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
        rcases hv with ⟨h1, _⟩ | ⟨g, _, _, _, h1, h2⟩
        · exact ⟨r + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hr, h1]⟩
        · exact ⟨r + 2, by rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hr, h1, h2]⟩
      have hle := huMax_ge v hv_mem; omega
  let nextAbp (u : Fin B.numVerts) : Fin B.numVerts :=
    match σ (.abp u) with
    | .abp v => v
    | .gad g _ => gV B g
    | _ => u
  let pRec : Nat → Fin B.numVerts := fun n => Nat.rec B.srcVert (fun _ acc => nextAbp acc) n
  have hpRec_inv : ∀ t ≤ B.len, B.layer (pRec t) = t ∧ σ (.abp (pRec t)) ≠ .abp (pRec t) ∧
      (t < B.len → σ (.abp (pRec t)) ≠ .alpha ∧ (B.edgeLabel (pRec t) (pRec (t + 1))).isSome = true ∧
        ((σ (.abp (pRec t)) = .abp (pRec (t + 1)) ∧ yEdgeVar B (pRec t) (pRec (t + 1)) = none) ∨
          ∃ g, IsMode4 B k hk σ g ∧ gU B g = pRec t ∧ gV B g = pRec (t + 1) ∧
            σ (.abp (pRec t)) = .gad g a0 ∧ σ (.gad g a0) = .abp (pRec (t + 1)))) := by
    intro t; induction t with
    | zero =>
        intro _
        have hns0 : σ (.abp B.srcVert) ≠ .abp B.srcVert := fun h => by
          have := σ.injective (hσα.trans h.symm); cases this
        refine ⟨B.hSrc, hns0, fun hlt => ?_⟩
        have hna : σ (.abp B.srcVert) ≠ .alpha := fun h => by
          have he := hσ.2 (.abp B.srcVert); rw [h] at he; dsimp only [cl24HasEdge] at he
          have h0 : B.layer B.srcVert = 0 := B.hSrc
          have h1 : B.layer B.snkVert = B.len := B.hSnk
          rw [he, h1] at h0; omega
        obtain ⟨v, _, _, hlb, hv⟩ := habp_step B.srcVert hns0 hna
        have hvn : nextAbp B.srcVert = v := by
          rcases hv with ⟨h1, _⟩ | ⟨g, _, _, rfl, h1, _⟩ <;> simp [nextAbp, h1]
        have hp1 : pRec (0 + 1) = v := hvn
        rw [hp1]; exact ⟨hna, hlb, hv⟩
    | succ t ih =>
        intro htle
        obtain ⟨hlay_t, _, hstep_t⟩ := ih (by omega)
        obtain ⟨hna_t, hlb_t, hv_t⟩ := hstep_t (by omega)
        have hlay_s : B.layer (pRec (t + 1)) = t + 1 := by
          rcases hv_t with ⟨_, _⟩ | ⟨g, _, hu, hv, _, _⟩
          · cases hl : B.edgeLabel (pRec t) (pRec (t + 1)) with
            | none => rw [hl] at hlb_t; cases hlb_t
            | some a => rw [B.hLayer _ _ a hl, hlay_t]
          · rw [← hv, g_layer B g, hu, hlay_t]
        have hns_s : σ (.abp (pRec (t + 1))) ≠ .abp (pRec (t + 1)) := fun h => by
          rcases hv_t with ⟨h1, _⟩ | ⟨g, _, _, _, _, h2⟩
          · have := σ.injective (h1.trans h.symm); injection this with heq
            have := congrArg B.layer heq; omega
          · have := σ.injective (h2.trans h.symm); cases this
        refine ⟨hlay_s, hns_s, fun hlt => ?_⟩
        have hna_s : σ (.abp (pRec (t + 1))) ≠ .alpha := fun h => by
          have he := hσ.2 (.abp (pRec (t + 1))); rw [h] at he; dsimp only [cl24HasEdge] at he
          have h1 : B.layer B.snkVert = B.len := B.hSnk
          rw [he, h1] at hlay_s; omega
        obtain ⟨v, _, _, hlb, hv⟩ := habp_step (pRec (t + 1)) hns_s hna_s
        have hvn : nextAbp (pRec (t + 1)) = v := by
          rcases hv with ⟨h1, _⟩ | ⟨g, _, _, rfl, h1, _⟩ <;> simp [nextAbp, h1]
        have hp2 : pRec (t + 2) = v := hvn
        rw [hp2]; exact ⟨hna_s, hlb, hv⟩
  have hsnk_eq : pRec B.len = B.snkVert ∧ σ (.abp B.snkVert) = .alpha := by
    have hnsL := (hpRec_inv B.len le_rfl).2.1
    have hlayL := (hpRec_inv B.len le_rfl).1
    have hα_L : σ (.abp (pRec B.len)) = .alpha := by
      by_contra hna
      obtain ⟨v0, _, hlay0, _, hv0⟩ := habp_step (pRec B.len) hnsL hna
      have hns0 : σ (.abp v0) ≠ .abp v0 := fun h => by
        rcases hv0 with ⟨h1, _⟩ | ⟨g, _, _, _, _, h2⟩
        · have := σ.injective (h1.trans h.symm); injection this with heq
          have := congrArg B.layer heq; omega
        · have := σ.injective (h2.trans h.symm); cases this
      have hex := habp_hits_alpha v0 hns0
      let rMin := Nat.find hex
      have hrMin : (σ ^ rMin) (.abp v0) = .alpha := Nat.find_spec hex
      have hlt_ne : ∀ m < rMin, (σ ^ m) (.abp v0) ≠ .alpha := fun m hm => Nat.find_min hex hm
      have hge_lay : ∀ m, m ≤ rMin → ∀ u, (σ ^ m) (.abp v0) = .abp u → B.len + 1 ≤ B.layer u := by
        intro m; induction m using Nat.strong_induction_on with
        | h m ih =>
            intro hm u hu
            cases m with
            | zero => injection hu with h; rw [← h, hlay0, hlayL]
            | succ m =>
                cases hprev : (σ ^ m) (.abp v0) with
                | abp u' =>
                    have hge := ih m (Nat.lt_succ_self m) (by omega) u' hprev
                    have hstep' : σ (.abp u') = .abp u := by rw [← hprev, ← Equiv.Perm.mul_apply, ← pow_succ', hu]
                    have he := hσ.2 (.abp u'); rw [hstep'] at he; dsimp only [cl24HasEdge] at he
                    rcases he with rfl | ⟨hlb, _⟩
                    · exact hge
                    · cases hl : B.edgeLabel u' u with
                      | none => rw [hl] at hlb; cases hlb
                      | some a => have := B.hLayer u' u a hl; omega
                | gad g a =>
                    have hstep' : σ (.gad g a) = .abp u := by rw [← hprev, ← Equiv.Perm.mul_apply, ← pow_succ', hu]
                    have he := hσ.2 (.gad g a); rw [hstep'] at he; dsimp only [cl24HasEdge] at he
                    have hae : a = a0 := Fin.ext he.2; rw [hae] at hstep' hprev
                    have hm4 : IsMode4 B k hk σ g := (hm14 g).resolve_left fun m1 => by
                      have h0 := m1 a0; rw [hstep'] at h0; cases h0
                    cases m with
                    | zero => cases hprev
                    | succ m' =>
                        have hpre' : (σ ^ m') (.abp v0) = .abp (gU B g) := by
                          apply σ.injective; rw [← Equiv.Perm.mul_apply, ← pow_succ', hprev, hm4.1]
                        have hge := ih m' (by omega) (by omega) (gU B g) hpre'
                        rw [he.1, g_layer B g]; omega
                | alpha => exact False.elim (hlt_ne m (by omega) hprev)
                | rosMain j' i' =>
                    have hstep' : σ (.rosMain j' i') = .abp u := by
                      rw [← hprev, ← Equiv.Perm.mul_apply, ← pow_succ', hu]
                    have he := hσ.2 (.rosMain j' i'); rw [hstep'] at he; cases he
                | rosDet j' r' =>
                    have hstep' : σ (.rosDet j' r') = .abp u := by
                      rw [← hprev, ← Equiv.Perm.mul_apply, ← pow_succ', hu]
                    have he := hσ.2 (.rosDet j' r'); rw [hstep'] at he; cases he
      cases hr0 : rMin with
      | zero => rw [hr0] at hrMin; cases hrMin
      | succ m =>
          have hstep' : σ ((σ ^ m) (.abp v0)) = .alpha := by
            rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hr0, hrMin]
          have he := hσ.2 ((σ ^ m) (.abp v0)); rw [hstep'] at he
          cases hpm : (σ ^ m) (.abp v0) with
          | abp u =>
              rw [hpm] at he; dsimp only [cl24HasEdge] at he
              have hge := hge_lay m (by omega) u hpm
              have h1 : B.layer B.snkVert = B.len := B.hSnk
              rw [he, h1] at hge; omega
          | _ => rw [hpm] at he; cases he
    have he := hσ.2 (.abp (pRec B.len)); rw [hα_L] at he; dsimp only [cl24HasEdge] at he
    exact ⟨he, he ▸ hα_L⟩
  let p : Fin (B.len + 1) → Fin B.numVerts := fun t => pRec t.val
  let y : Fin W → Bool := fun j => decide (σ (.rosMain j ⟨0, by omega⟩) ≠ .rosMain j ⟨0, by omega⟩)
  have hcycle_abp : ∀ r, (σ ^ r) .alpha = .alpha ∨ (∃ t : Fin (B.len + 1), (σ ^ r) .alpha = .abp (p t)) ∨
      ∃ t : Fin B.len, ∃ g, IsMode4 B k hk σ g ∧ gU B g = p t.castSucc ∧ gV B g = p t.succ ∧
        (σ ^ r) .alpha = .gad g a0 := by
    intro r; induction r with
    | zero => left; rfl
    | succ r ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h | ⟨t, h⟩ | ⟨t, g, hm4, _, hv, h⟩
        · rw [h, hσα]; right; left; exact ⟨0, rfl⟩
        · rw [h]
          by_cases ht : t.val < B.len
          · obtain ⟨_, _, hv⟩ := (hpRec_inv t.val (by omega)).2.2 ht
            rcases hv with ⟨h1, _⟩ | ⟨g, hm4, hu, hv', h1, _⟩
            · right; left; exact ⟨⟨t.val + 1, by omega⟩, h1⟩
            · right; right; exact ⟨⟨t.val, ht⟩, g, hm4, hu, hv', h1⟩
          · have htL : t.val = B.len := by omega
            dsimp only [p]; rw [htL, hsnk_eq.1, hsnk_eq.2]; left; rfl
        · rw [h, hm4.2.1, hv]; right; left; exact ⟨t.succ, rfl⟩
  have hoff_σ : ∀ u : Fin B.numVerts, (∀ t : Fin (B.len + 1), p t ≠ u) → σ (.abp u) = .abp u := fun u hu => by
    by_contra hns
    obtain ⟨r, hr⟩ := habp_hits_alpha u hns
    have hfin : ∃ d > 0, (σ ^ d) (.abp u) = .abp u := by
      have hinj' : ¬ Function.Injective (fun n : Nat => (σ ^ n) (.abp u)) := fun h => by
        have hle := Fintype.card_le_of_injective (fun i : Fin (Fintype.card V + 1) => (σ ^ i.val) (.abp u))
          (fun i j hij => Fin.ext (h hij))
        simp at hle; exact lt_irrefl _ hle
      simp only [Function.Injective, not_forall] at hinj'
      obtain ⟨n1, n2, heq, hne⟩ := hinj'
      wlog hlt : n1 < n2 generalizing n1 n2
      · exact this n2 n1 heq.symm (fun h => hne h.symm) (by omega)
      refine ⟨n2 - n1, by omega, ?_⟩
      apply (σ ^ n1).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (by omega)]; exact heq.symm
    obtain ⟨d, hd, hdu⟩ := hfin
    have hmul : ∃ m, r ≤ m * d := ⟨r, Nat.le_mul_of_pos_right r hd⟩
    obtain ⟨m, hm⟩ := hmul
    have hpow_m : (σ ^ (m * d)) (.abp u) = .abp u := by
      clear * - hdu; induction m with
      | zero => simp
      | succ m ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hdu, ih]
    have hreach : (σ ^ (m * d - r)) .alpha = .abp u := by
      rw [← hr, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hm, hpow_m]
    rcases hcycle_abp (m * d - r) with h | ⟨t, h⟩ | ⟨_, _, _, _, _, h⟩
    · rw [hreach] at h; cases h
    · rw [hreach] at h; exact hu t (by injection h with h'; exact h'.symm)
    · rw [hreach] at h; cases h
  have hm4_iff : ∀ g : Fin (yEdgesOf B).length, IsMode4 B k hk σ g ↔ onP p g = true := fun g => by
    constructor
    · intro hm4
      have hns : σ (.abp (gU B g)) ≠ .abp (gU B g) := by rw [hm4.1]; simp
      have hex_t : ∃ t : Fin (B.len + 1), p t = gU B g := by
        by_contra hno; push Not at hno; exact hns (hoff_σ (gU B g) hno)
      obtain ⟨t, ht⟩ := hex_t
      have hlt : t.val < B.len := by
        by_contra hge
        have htL : t.val = B.len := by have := t.isLt; omega
        have h1 : gU B g = B.snkVert := by rw [← ht]; dsimp only [p]; rw [htL, hsnk_eq.1]
        have h2 : σ (.abp (gU B g)) = .gad g a0 := hm4.1
        rw [h1, hsnk_eq.2] at h2; cases h2
      obtain ⟨_, _, hv⟩ := (hpRec_inv t.val (by omega)).2.2 hlt
      rcases hv with ⟨h1, _⟩ | ⟨g', _, hu', hv', h1, _⟩
      · have h2 : σ (.abp (gU B g)) = .gad g a0 := hm4.1
        rw [← ht] at h2; dsimp only [p] at h2; rw [h1] at h2; cases h2
      · have h2 : σ (.abp (gU B g)) = .gad g a0 := hm4.1
        rw [← ht] at h2; dsimp only [p] at h2; rw [h1] at h2
        injection h2 with hgg _; subst hgg
        simp only [onP, decide_eq_true_eq]; exact ⟨⟨t.val, hlt⟩, hu'.symm, hv'.symm⟩
    · intro hon
      simp only [onP, decide_eq_true_eq] at hon; obtain ⟨t, hu, hv⟩ := hon
      obtain ⟨_, _, hstep⟩ := (hpRec_inv t.val (by omega)).2.2 t.isLt
      rcases hstep with ⟨_, hny⟩ | ⟨g', hm4, hu', hv', _, _⟩
      · have h1 := g_yEdgeVar B g; rw [← hu, ← hv] at h1
        change yEdgeVar B (pRec t.val) (pRec (t.val + 1)) = some (gJ B g) at h1
        rw [hny] at h1; cases h1
      · have hge : g' = g := gUV_inj B (hu'.trans hu) (hv'.trans hv); exact hge ▸ hm4
  have hgad_in1 : ∀ j r, isGadIn1 B k hk σ (gadOfSlot B j r) ↔
      σ (.rosDet j r) = .gad (gadOfSlot B j r) a1 := fun j r => by
    dsimp only [isGadIn1]
    have hEq : ∀ {j₁ j₂ : Fin W} (hj : j₁ = j₂) (r₁ : Fin (occCount B j₁))
        (r₂ : Fin (occCount B j₂)), r₁.val = r₂.val →
        (CL24Vert.rosDet j₁ r₁ : V) = .rosDet j₂ r₂ := by
      rintro j₁ _ rfl r₁ r₂ hv; congr 1; exact Fin.ext hv
    rw [hEq (gJ_gadOfSlot B j r) _ _ (slotOfGad_gadOfSlot B j r)]
  have hgad_out1 : ∀ j r, isGadOut1 B k hk σ (gadOfSlot B j r) ↔
      σ (.gad (gadOfSlot B j r) a1) = .rosMain j ⟨r.val + 1, by have := r.isLt; omega⟩ := fun j r => by
    dsimp only [isGadOut1]
    have hEq : ∀ {j₁ j₂ : Fin W} (hj : j₁ = j₂) (r₁ : Fin (occCount B j₁ + k + 1))
        (r₂ : Fin (occCount B j₂ + k + 1)), r₁.val = r₂.val →
        (CL24Vert.rosMain j₁ r₁ : V) = .rosMain j₂ r₂ := by
      rintro j₁ _ rfl r₁ r₂ hv; congr 1; exact Fin.ext hv
    rw [hEq (gJ_gadOfSlot B j r)
      ⟨(slotOfGad B (gadOfSlot B j r)).val + 1, by have := (slotOfGad B (gadOfSlot B j r)).isLt; omega⟩
      ⟨r.val + 1, by have := r.isLt; omega⟩ (by dsimp; rw [slotOfGad_gadOfSlot B j r])]
  have hros_σ : ∀ j : Fin W,
      (y j = false →
        (∀ i, σ (.rosMain j i) = .rosMain j i) ∧
        (∀ r : Fin (occCount B j), σ (.rosDet j r) = .rosDet j r ∧ onP p (gadOfSlot B j r) = false)) ∧
      (y j = true →
        ∀ i : Fin (occCount B j + k + 1),
          if h : i.val < occCount B j then
            if onP p (gadOfSlot B j ⟨i.val, h⟩) then
              σ (.rosMain j i) = .rosDet j ⟨i.val, h⟩ ∧
              σ (.rosDet j ⟨i.val, h⟩) = .gad (gadOfSlot B j ⟨i.val, h⟩) a1 ∧
              σ (.gad (gadOfSlot B j ⟨i.val, h⟩) a1) = .rosMain j ⟨i.val + 1, by omega⟩
            else
              σ (.rosMain j i) = .rosMain j ⟨(i.val + 1) % (occCount B j + k + 1), Nat.mod_lt _ (by omega)⟩ ∧
              σ (.rosDet j ⟨i.val, h⟩) = .rosDet j ⟨i.val, h⟩
          else
            σ (.rosMain j i) = .rosMain j ⟨(i.val + 1) % (occCount B j + k + 1), Nat.mod_lt _ (by omega)⟩) :=
              fun j => by
    have hdet_of_off : ∀ r : Fin (occCount B j), onP p (gadOfSlot B j r) = false →
        σ (.rosDet j r) = .rosDet j r := fun r hof => by
      have he := hσ.2 (.rosDet j r)
      cases hv : σ (.rosDet j r) with
      | rosDet j' r' =>
          rw [hv] at he; dsimp only [cl24HasEdge] at he; rcases he with ⟨rfl, hr⟩
          exact congrArg (CL24Vert.rosDet j) (Fin.ext hr.symm)
      | gad g a =>
          rw [hv] at he; dsimp only [cl24HasEdge] at he
          have hge : g = gadOfSlot B j r := by
            rw [← gadOfSlot_slotOfGad B g]; rcases he with ⟨rfl, hr, _⟩
            exact congrArg (gadOfSlot B (gJ B g)) (Fin.ext hr)
          subst hge
          have hae : a = a1 := Fin.ext he.2.2; rw [hae] at hv
          have hi1 : isGadIn1 B k hk σ (gadOfSlot B j r) := (hgad_in1 j r).mpr hv
          have hm4 : IsMode4 B k hk σ (gadOfSlot B j r) := (hm14 _).resolve_left fun m1 => by
            have h0 : σ (.gad (gadOfSlot B j r) a0) = .gad (gadOfSlot B j r) a1 := by
              rw [m1 a0]; congr 1; apply Fin.ext; dsimp [a0, a1]; rw [Nat.mod_eq_of_lt (by omega)]
            have := σ.injective (hi1.trans h0.symm); cases this
          have := (hm4_iff _).mp hm4; rw [hof] at this; cases this
      | _ => rw [hv] at he; cases he
    have hdet_of_on : ∀ r : Fin (occCount B j), onP p (gadOfSlot B j r) = true →
        σ (.rosMain j ⟨r.val, by have := r.isLt; omega⟩) = .rosDet j r ∧
        σ (.rosDet j r) = .gad (gadOfSlot B j r) a1 ∧
        σ (.gad (gadOfSlot B j r) a1) = .rosMain j ⟨r.val + 1, by have := r.isLt; omega⟩ := fun r hon => by
      have hm4 := (hm4_iff _).mpr hon
      have h1 : σ (.rosDet j r) = .gad (gadOfSlot B j r) a1 := (hgad_in1 j r).mp hm4.2.2.1
      have h2 : σ (.gad (gadOfSlot B j r) a1) = .rosMain j ⟨r.val + 1, by have := r.isLt; omega⟩ :=
        (hgad_out1 j r).mp hm4.2.2.2.1
      have h0 : σ (.rosMain j ⟨r.val, by have := r.isLt; omega⟩) = .rosDet j r := by
        have he := hσ.2 (σ.symm (.rosDet j r)); rw [Equiv.apply_symm_apply] at he
        cases hu : σ.symm (.rosDet j r) with
        | rosMain j' i' =>
            rw [hu] at he; dsimp only [cl24HasEdge] at he; rcases he with ⟨rfl, hi'⟩
            have hi_eq : i' = ⟨r.val, by have := r.isLt; omega⟩ := Fin.ext hi'
            rw [← hi_eq, ← hu, Equiv.apply_symm_apply]
        | rosDet j' r' =>
            rw [hu] at he; dsimp only [cl24HasEdge] at he; rcases he with ⟨rfl, hr'⟩
            have hr_eq : r' = r := Fin.ext hr'
            have hfix : σ (.rosDet j' r) = .rosDet j' r := by
              conv_lhs => rw [← hr_eq, ← hu]
              exact Equiv.apply_symm_apply _ _
            rw [h1] at hfix; cases hfix
        | _ => rw [hu] at he; cases he
      exact ⟨h0, h1, h2⟩
    constructor
    · intro hjf
      have h0fix : σ (.rosMain j ⟨0, by omega⟩) = .rosMain j ⟨0, by omega⟩ := by
        dsimp only [y] at hjf; simp only [decide_eq_false_iff_not, not_not] at hjf; exact hjf
      have hrec : ∀ t (ht : t < occCount B j + k + 1),
          σ (.rosMain j ⟨t, ht⟩) = .rosMain j ⟨t, ht⟩ ∧
          (∀ hlt : t < occCount B j, onP p (gadOfSlot B j ⟨t, hlt⟩) = false) := by
        intro t; induction t with
        | zero =>
            intro _
            refine ⟨h0fix, fun hlt => ?_⟩
            cases hon : onP p (gadOfSlot B j ⟨0, hlt⟩) with
            | false => rfl
            | true => have h := (hdet_of_on ⟨0, hlt⟩ hon).1; rw [h0fix] at h; cases h
        | succ t ih =>
            intro ht
            obtain ⟨hprev, hprev_off⟩ := ih (by omega)
            have hfix_s : σ (.rosMain j ⟨t + 1, ht⟩) = .rosMain j ⟨t + 1, ht⟩ := by
              have he := hσ.2 (σ.symm (.rosMain j ⟨t + 1, ht⟩)); rw [Equiv.apply_symm_apply] at he
              cases hu : σ.symm (.rosMain j ⟨t + 1, ht⟩) with
              | rosMain j' i' =>
                  rw [hu] at he; dsimp only [cl24HasEdge] at he; rcases he with ⟨rfl, hi' | hmod⟩
                  · have hi_eq : i' = ⟨t + 1, ht⟩ := Fin.ext hi'
                    conv_lhs => rw [← hi_eq, ← hu]
                    exact Equiv.apply_symm_apply _ _
                  · have hi'_eq : i'.val = t := by
                      by_cases hlt' : i'.val + 1 < occCount B j' + k + 1
                      · rw [Nat.mod_eq_of_lt hlt'] at hmod; omega
                      · rw [show i'.val + 1 = occCount B j' + k + 1 by have := i'.isLt; omega, Nat.mod_self] at hmod
                        omega
                    have hi_e : i' = ⟨t, by omega⟩ := Fin.ext hi'_eq
                    have h1 : σ (.rosMain j' ⟨t, by omega⟩) = .rosMain j' ⟨t + 1, ht⟩ := by
                      rw [← hi_e, ← hu, Equiv.apply_symm_apply]
                    rw [hprev] at h1; injection h1 with _ h2; have := congrArg Fin.val h2; dsimp at this; omega
              | gad g a =>
                  rw [hu] at he; dsimp only [cl24HasEdge] at he; rcases he with ⟨rfl, ha1, hslot⟩
                  have hlt : t < occCount B (gJ B g) := by have := (slotOfGad B g).isLt; omega
                  have hslot_eq : slotOfGad B g = ⟨t, hlt⟩ := Fin.ext (by dsimp; omega)
                  have hg_eq : g = gadOfSlot B (gJ B g) ⟨t, hlt⟩ := by
                    rw [← hslot_eq, gadOfSlot_slotOfGad B g]
                  have hae : a = a1 := Fin.ext ha1; rw [hae] at hu
                  have ho1 : isGadOut1 B k hk σ g := by
                    dsimp only [isGadOut1]
                    have hEq : (⟨(slotOfGad B g).val + 1, by have := (slotOfGad B g).isLt; omega⟩ :
                        Fin (occCount B (gJ B g) + k + 1)) = ⟨t + 1, ht⟩ := Fin.ext (by dsimp; omega)
                    rw [hEq, ← hu, Equiv.apply_symm_apply]
                  have hm4 : IsMode4 B k hk σ g := (hm14 g).resolve_left fun m1 => by
                    have h1 := m1 a1; rw [ho1] at h1; cases h1
                  have hon := (hm4_iff g).mp hm4; rw [hg_eq, hprev_off hlt] at hon; cases hon
              | _ => rw [hu] at he; cases he
            refine ⟨hfix_s, fun hlt => ?_⟩
            cases hon : onP p (gadOfSlot B j ⟨t + 1, hlt⟩) with
            | false => rfl
            | true => have h := (hdet_of_on ⟨t + 1, hlt⟩ hon).1; rw [hfix_s] at h; cases h
      exact ⟨fun i => (hrec i.val i.isLt).1, fun r =>
        ⟨hdet_of_off r ((hrec r.val (by have := r.isLt; omega)).2 r.isLt),
         (hrec r.val (by have := r.isLt; omega)).2 r.isLt⟩⟩
    · intro hjt
      have h0ns : σ (.rosMain j ⟨0, by omega⟩) ≠ .rosMain j ⟨0, by omega⟩ := by
        dsimp only [y] at hjt; simp only [decide_eq_true_eq] at hjt; exact hjt
      have hstep_ns : ∀ i : Fin (occCount B j + k + 1), σ (.rosMain j i) ≠ .rosMain j i →
          if h : i.val < occCount B j then
            if onP p (gadOfSlot B j ⟨i.val, h⟩) then
              σ (.rosMain j i) = .rosDet j ⟨i.val, h⟩ ∧
              σ (.rosDet j ⟨i.val, h⟩) = .gad (gadOfSlot B j ⟨i.val, h⟩) a1 ∧
              σ (.gad (gadOfSlot B j ⟨i.val, h⟩) a1) = .rosMain j ⟨i.val + 1, by omega⟩
            else
              σ (.rosMain j i) = .rosMain j ⟨(i.val + 1) % (occCount B j + k + 1), Nat.mod_lt _ (by omega)⟩ ∧
              σ (.rosDet j ⟨i.val, h⟩) = .rosDet j ⟨i.val, h⟩
          else
            σ (.rosMain j i) = .rosMain j ⟨(i.val + 1) % (occCount B j + k + 1), Nat.mod_lt _ (by omega)⟩ := by
        intro i hns
        have hfwd : (∀ h : i.val < occCount B j, onP p (gadOfSlot B j ⟨i.val, h⟩) = false) →
            σ (.rosMain j i) = .rosMain j ⟨(i.val + 1) % (occCount B j + k + 1), Nat.mod_lt _ (by omega)⟩ :=
              fun hoff => by
          have he := hσ.2 (.rosMain j i)
          cases hv : σ (.rosMain j i) with
          | rosMain j' i' =>
              rw [hv] at he hns; dsimp only [cl24HasEdge] at he; rcases he with ⟨rfl, hi' | hmod⟩
              · exact False.elim (hns (congrArg (CL24Vert.rosMain j) (Fin.ext hi'.symm)))
              · exact congrArg (CL24Vert.rosMain j) (Fin.ext hmod)
          | rosDet j' r' =>
              rw [hv] at he; dsimp only [cl24HasEdge] at he; rcases he with ⟨rfl, hr'⟩
              have hlt : i.val < occCount B j := by have := r'.isLt; omega
              have hr_eq : r' = ⟨i.val, hlt⟩ := Fin.ext hr'.symm
              have hfix := hdet_of_off r' (hr_eq ▸ hoff hlt)
              have := σ.injective (hv.trans hfix.symm); cases this
          | _ => rw [hv] at he; cases he
        by_cases hlt : i.val < occCount B j
        · rw [dite_eq_left hlt]
          by_cases hon : onP p (gadOfSlot B j ⟨i.val, hlt⟩) = true
          · rw [ite_eq_left hon]; exact hdet_of_on ⟨i.val, hlt⟩ hon
          · have hof : onP p (gadOfSlot B j ⟨i.val, hlt⟩) = false := by
              cases h : onP p (gadOfSlot B j ⟨i.val, hlt⟩) <;> [rfl; exact False.elim (hon h)]
            rw [ite_eq_right hon]; exact ⟨hfwd (fun _ => hof), hdet_of_off ⟨i.val, hlt⟩ hof⟩
        · rw [dite_eq_right hlt]; exact hfwd (fun h => False.elim (hlt h))
      have hall_ns : ∀ t (ht : t < occCount B j + k + 1), σ (.rosMain j ⟨t, ht⟩) ≠ .rosMain j ⟨t, ht⟩ := by
        intro t; induction t with
        | zero => intro _; exact h0ns
        | succ t ih =>
            intro ht
            have hprev := hstep_ns ⟨t, by omega⟩ (ih (by omega))
            intro hfix
            by_cases hlt : t < occCount B j
            · rw [dite_eq_left hlt] at hprev
              by_cases hon : onP p (gadOfSlot B j ⟨t, hlt⟩) = true
              · rw [ite_eq_left hon] at hprev; have := σ.injective (hprev.2.2.trans hfix.symm); cases this
              · rw [ite_eq_right hon] at hprev
                have h1 : σ (.rosMain j ⟨t, by omega⟩) = .rosMain j ⟨t + 1, ht⟩ := by
                  rw [hprev.1]; congr 1; exact Fin.ext (by dsimp; exact Nat.mod_eq_of_lt ht)
                have := σ.injective (h1.trans hfix.symm); injection this with _ hi
                have := congrArg Fin.val hi; dsimp at this; omega
            · rw [dite_eq_right hlt] at hprev
              have h1 : σ (.rosMain j ⟨t, by omega⟩) = .rosMain j ⟨t + 1, ht⟩ := by
                rw [hprev]; congr 1; exact Fin.ext (by dsimp; exact Nat.mod_eq_of_lt ht)
              have := σ.injective (h1.trans hfix.symm); injection this with _ hi
              have := congrArg Fin.val hi; dsimp at this; omega
      intro i; exact hstep_ns i (hall_ns i.val i.isLt)
  have hpy_mem : (p, y) ∈ ValidPY B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hsnk_eq.1,
      fun t => (hpRec_inv t.val (by omega)).2.2 t.isLt |>.2.1, fun t j hj => ?_⟩
    obtain ⟨g, hu, hv, hgj⟩ := exists_gad_of_yEdgeVar B hj
    have hon : onP p g = true := by simp only [onP, decide_eq_true_eq]; exact ⟨t, hu.symm, hv.symm⟩
    cases hyj : y j with
    | true => exact hyj
    | false =>
        have hbad := ((hros_σ j).1 hyj).2 (hgj ▸ slotOfGad B g)
        have hgd : gadOfSlot B j (hgj ▸ slotOfGad B g) = g := by cases hgj; exact gadOfSlot_slotOfGad B g
        rw [hgd, hon] at hbad; cases hbad.2
  refine ⟨(p, y), hpy_mem, ?_⟩
  obtain ⟨_, _, hα', hpath', hsnk', hoff', hrf', hrt', hga', _, _⟩ := hpy_props (p, y) hpy_mem
  ext v; cases v with
  | alpha => exact hα'.trans hσα.symm
  | abp u =>
      rcases Classical.em (∃ t : Fin (B.len + 1), p t = u) with ⟨t, rfl⟩ | hu
      · by_cases ht : t.val < B.len
        · have h1 := hpath' ⟨t.val, ht⟩
          have hteq : (⟨t.val, ht⟩ : Fin B.len).castSucc = t := Fin.ext rfl
          rw [hteq] at h1
          obtain ⟨_, _, hv⟩ := (hpRec_inv t.val (by omega)).2.2 ht
          cases hf : (List.finRange (yEdgesOf B).length).find?
              (fun g => gU B g == p t && gV B g == p (⟨t.val, ht⟩ : Fin B.len).succ) with
          | none =>
              rw [hf] at h1
              rcases hv with ⟨hσu, _⟩ | ⟨g, _, hu', hv', _, _⟩
              · exact h1.trans hσu.symm
              · have hno := List.find?_eq_none.mp hf g (List.mem_finRange g)
                dsimp only [p] at hno; simp [hu', hv'] at hno
          | some g =>
              rw [hf] at h1; have hfs := List.find?_some hf; simp at hfs
              rcases hv with ⟨_, hny⟩ | ⟨g', _, hu', hv', hσu, _⟩
              · have hye := g_yEdgeVar B g; rw [hfs.1, hfs.2] at hye; dsimp only [p] at hye; rw [hny] at hye; cases hye
              · have hge : g = g' := gUV_inj B (hfs.1.trans hu'.symm) (hfs.2.trans hv'.symm)
                exact h1.1.trans (hge ▸ hσu.symm)
        · have htL : t = ⟨B.len, Nat.lt_succ_self B.len⟩ := Fin.ext (by dsimp; have := t.isLt; omega)
          rw [htL, show p ⟨B.len, Nat.lt_succ_self B.len⟩ = B.snkVert from hsnk_eq.1, hsnk', hsnk_eq.2]
      · exact (hoff' u (fun t ht => hu ⟨t, ht⟩)).trans (hoff_σ u (fun t ht => hu ⟨t, ht⟩)).symm
  | rosMain j i =>
      cases hj : y j with
      | false => exact ((hrf' j hj).1 i).trans (((hros_σ j).1 hj).1 i).symm
      | true =>
          have h1 := hrt' j hj i; have h2 := (hros_σ j).2 hj i
          split_ifs at h1 h2 with hlt hon
          · exact h1.1.trans h2.1.symm
          · exact h1.1.trans h2.1.symm
          · exact h1.trans h2.symm
  | rosDet j r =>
      cases hj : y j with
      | false => exact ((hrf' j hj).2 r).trans (((hros_σ j).1 hj).2 r).1.symm
      | true =>
          have h1 := hrt' j hj ⟨r.val, by have := r.isLt; omega⟩
          have h2 := (hros_σ j).2 hj ⟨r.val, by have := r.isLt; omega⟩
          rw [dite_eq_left r.isLt] at h1 h2
          split_ifs at h1 h2 with hon
          · exact h1.2.1.trans h2.2.1.symm
          · exact h1.2.trans h2.2.symm
  | gad g a =>
      by_cases hon : onP p g = true
      · have hm4 := (hm4_iff g).mpr hon
        by_cases ha0 : a.val = 0
        · have hae : a = a0 := Fin.ext ha0; subst hae
          simp only [onP, decide_eq_true_eq] at hon; obtain ⟨t, hu, hv⟩ := hon
          have h1 := hpath' t
          have hf : (List.finRange (yEdgesOf B).length).find?
              (fun g' => gU B g' == p t.castSucc && gV B g' == p t.succ) = some g := by
            cases hf' : (List.finRange _).find? _ with
            | none => have hno := List.find?_eq_none.mp hf' g (List.mem_finRange g); simp [hu, hv] at hno
            | some g' => have hfs := List.find?_some hf'; simp at hfs
                         exact congrArg some (gUV_inj B (hfs.1.trans hu) (hfs.2.trans hv))
          rw [hf] at h1; exact h1.2.trans (by dsimp only; rw [hv]; exact hm4.2.1.symm)
        · by_cases ha1 : a.val = 1
          · have hae : a = a1 := Fin.ext ha1; subst hae
            have hj : y (gJ B g) = true := by
              have hyt := (Finset.mem_filter.mp hpy_mem).2.2.2.2
              simp only [onP, decide_eq_true_eq] at hon; obtain ⟨t, hu, hv⟩ := hon
              exact hyt t (gJ B g) (by dsimp only; rw [hu, hv]; exact g_yEdgeVar B g)
            have h1 := hrt' (gJ B g) hj ⟨(slotOfGad B g).val, by have := (slotOfGad B g).isLt; omega⟩
            rw [dite_eq_left (slotOfGad B g).isLt,
              show gadOfSlot B (gJ B g) ⟨(slotOfGad B g).val, (slotOfGad B g).isLt⟩ = g from gadOfSlot_slotOfGad B g,
              ite_eq_left hon] at h1
            exact h1.2.2.trans hm4.2.2.2.1.symm
          · have h1 := hga' g; rw [ite_eq_left hon] at h1
            exact (h1 a (by omega)).trans (hm4.2.2.2.2 a (by omega)).symm
      · have hm1 : IsMode1 B k hk σ g := (hm14 g).resolve_right fun hm4 => hon ((hm4_iff g).mp hm4)
        have h1 := hga' g; rw [ite_eq_right hon] at h1; exact (h1 a).trans (hm1 a).symm
open Classical in
private theorem cl24_graph_detAvoid_eq_sum_abp {R S : Type} [CommRing R] [CommRing S] {N W : Nat}
    (B : UniformSimpleABP R (N + W)) {k : Nat} (hk : 2 ≤ k) (hBlen : k ≤ B.len)
    (ι : R →+* S) (x : Fin N → S) :
    let V := CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)
    let e := Fintype.equivFin V
    detAvoidEval k (Fintype.card V)
      (Matrix.of fun i j => (cl24GraphAtom B k (e.symm i) (e.symm j)).eval ι x) =
      ∑ y : Fin W → Bool, B.evalRing ι (concatBoolWitness x y) := by
  dsimp only
  let V := CL24Vert B.numVerts W (yEdgesOf B).length k (occCount B)
  let M : V → V → S := fun u v => (cl24GraphAtom B k u v).eval ι x
  let a0 : Fin (2 * k - 1) := ⟨0, by omega⟩
  let a1 : Fin (2 * k - 1) := ⟨1, by omega⟩
  let ak : Fin (2 * k - 1) := ⟨k, by omega⟩
  rw [detAvoidEval_permCongr (Fintype.equivFin V) k M, sum_evalRing_eq_sum_validPY]
  have hsupp : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V => ¬ hasCycleOfLenP k σ),
        ((σ.sign : Int) : S) * ∏ v : V, M v (σ v) =
      ∑ σ ∈ Finset.univ.filter (cl24InSupp B k), ((σ.sign : Int) : S) * ∏ v : V, M v (σ v) := by
    refine (Finset.sum_subset (fun σ h => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩) fun σ h1 h2 => ?_).symm
    have hnc := (Finset.mem_filter.mp h1).2
    simp only [cl24InSupp, Finset.mem_filter, Finset.mem_univ, true_and, hnc, not_false_eq_true, true_and,
      not_forall] at h2
    obtain ⟨v, hv⟩ := h2
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (cl24GraphAtom_zero_of_not_edge B k ι x v (σ v) hv), mul_zero]
  rw [hsupp]
  let S1 : Finset (Equiv.Perm V) := Finset.univ.filter fun σ => cl24InSupp B k σ ∧ ∀ g, ¬ IsMode5 B k hk σ g
  let S2 : Finset (Equiv.Perm V) := Finset.univ.filter fun σ => cl24InSupp B k σ ∧ ∃ g, IsMode5 B k hk σ g
  have hsplit : Finset.univ.filter (cl24InSupp B k) = S1 ∪ S2 := by
    ext σ; simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases h5 : ∃ g, IsMode5 B k hk σ g
    · exact ⟨fun h => Or.inr ⟨h, h5⟩, fun h => h.elim And.left And.left⟩
    · push Not at h5; exact ⟨fun h => Or.inl ⟨h, h5⟩, fun h => h.elim And.left And.left⟩
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro σ h1 h2
    obtain ⟨g, hg⟩ := (Finset.mem_filter.mp h2).2.2; exact (Finset.mem_filter.mp h1).2.2 g hg
  rw [hsplit, Finset.sum_union hdisj12, cl24_case2_crossing_sum_zero B hk ι x, add_zero]
  let onP (p : Fin (B.len + 1) → Fin B.numVerts) (g : Fin (yEdgesOf B).length) : Bool :=
    decide (∃ t : Fin B.len, p t.castSucc = gU B g ∧ p t.succ = gV B g)
  let abpCyc := cl24AbpCyc B k hk; let rosCyc := cl24RosCyc B k hk
  let gadCyc (g : Fin (yEdgesOf B).length) : List V :=
    (List.finRange (2 * k - 1)).map fun a => .gad g a
  let allCycs (py : (Fin (B.len + 1) → Fin B.numVerts) × (Fin W → Bool)) : List (List V) :=
    abpCyc py.1 ::
      (((List.finRange W).filter fun j => py.2 j).map (rosCyc py.1)) ++
      (((List.finRange (yEdgesOf B).length).filter fun g => !onP py.1 g).map gadCyc)
  let toPerm (py : (Fin (B.len + 1) → Fin B.numVerts) × (Fin W → Bool)) : Equiv.Perm V :=
    disjCyclesPerm (allCycs py)
  have hpy_props := cl24_toPerm_props B hk hBlen
  symm
  refine Finset.sum_bij (fun py _ => toPerm py) ?_ ?_ ?_ ?_
  · -- (1) `toPerm py ∈ S1`
    intro py hpy
    obtain ⟨hall_nd, hall_disj, hα, hpath, hsnk, hoff, hrf, hrt, hga, _, _⟩ := hpy_props py hpy
    obtain ⟨hp0, hpL, hsteps, hytrue⟩ := (Finset.mem_filter.mp hpy).2
    set p := py.1; set y := py.2
    have hsp := disjCyclesPerm_spec (allCycs py) (fun C hC => ⟨(hall_nd C hC).1, (hall_nd C hC).2.1⟩) hall_disj
    have hnc : ¬ hasCycleOfLenP k (toPerm py) := hsp.2.2.2 k hk fun C hC => (hall_nd C hC).2.2
    have honP_y : ∀ g, onP p g = true → y (gJ B g) = true := fun g hg => by
      simp only [onP, decide_eq_true_eq] at hg; obtain ⟨t, hu, hv⟩ := hg
      exact hytrue t (gJ B g) (by rw [hu, hv]; exact g_yEdgeVar B g)
    have hedge : ∀ v : V, cl24HasEdge B k v (toPerm py v) := fun v => by
      cases v with
      | alpha => rw [hα]; rfl
      | abp u =>
          by_cases hu : ∃ t : Fin (B.len + 1), p t = u
          · obtain ⟨t, rfl⟩ := hu
            by_cases ht : t.val < B.len
            · have hpt := hpath ⟨t.val, ht⟩
              have hteq : (⟨t.val, ht⟩ : Fin B.len).castSucc = t := Fin.ext rfl
              rw [hteq] at hpt
              cases hf : (List.finRange (yEdgesOf B).length).find?
                  (fun g => gU B g == p t && gV B g == p (⟨t.val, ht⟩ : Fin B.len).succ) with
              | none =>
                  rw [hf] at hpt; rw [hpt]; right
                  refine ⟨by simpa [hteq] using hsteps ⟨t.val, ht⟩, ?_⟩
                  cases hy : yEdgeVar B (p t) (p (⟨t.val, ht⟩ : Fin B.len).succ) with
                  | none => rfl
                  | some j =>
                      obtain ⟨g, hu', hv', _⟩ := exists_gad_of_yEdgeVar B hy
                      have hno := List.find?_eq_none.mp hf g (List.mem_finRange g)
                      simp [hu', hv'] at hno
              | some g =>
                  rw [hf] at hpt; rw [hpt.1]
                  have h1 := List.find?_some hf; simp at h1; exact ⟨h1.1.symm, rfl⟩
            · have htL : t = ⟨B.len, Nat.lt_succ_self B.len⟩ := Fin.ext (by dsimp; have := t.isLt; omega)
              rw [htL, hpL, hsnk]; rfl
          · push Not at hu; rw [hoff u hu]; exact Or.inl rfl
      | rosMain j i =>
          cases hj : y j with
          | false => rw [(hrf j hj).1 i]; exact ⟨rfl, Or.inl rfl⟩
          | true =>
              have hr := hrt j hj i
              by_cases hlt : i.val < occCount B j
              · rw [dite_eq_left hlt] at hr
                by_cases hon : onP p (gadOfSlot B j ⟨i.val, hlt⟩) = true
                · rw [ite_eq_left hon] at hr; rw [hr.1]; exact ⟨rfl, rfl⟩
                · rw [ite_eq_right hon] at hr; rw [hr.1]; exact ⟨rfl, Or.inr rfl⟩
              · rw [dite_eq_right hlt] at hr; rw [hr]; exact ⟨rfl, Or.inr rfl⟩
      | rosDet j r =>
          cases hj : y j with
          | false => rw [(hrf j hj).2 r]; exact ⟨rfl, rfl⟩
          | true =>
              have hr := hrt j hj ⟨r.val, by have := r.isLt; omega⟩
              rw [dite_eq_left r.isLt] at hr
              by_cases hon : onP p (gadOfSlot B j r) = true
              · rw [ite_eq_left hon] at hr; rw [hr.2.1]
                exact ⟨gJ_gadOfSlot B j r, slotOfGad_gadOfSlot B j r, rfl⟩
              · rw [ite_eq_right hon] at hr; rw [hr.2]; exact ⟨rfl, rfl⟩
      | gad g a =>
          by_cases hon : onP p g = true
          · by_cases ha0 : a.val = 0
            · have hae : a = a0 := Fin.ext ha0; subst hae
              simp only [onP, decide_eq_true_eq] at hon; obtain ⟨t, hu, hv⟩ := hon
              have hpt := hpath t
              have hf : (List.finRange (yEdgesOf B).length).find?
                  (fun g' => gU B g' == p t.castSucc && gV B g' == p t.succ) = some g := by
                cases hf' : (List.finRange (yEdgesOf B).length).find?
                    (fun g' => gU B g' == p t.castSucc && gV B g' == p t.succ) with
                | none => have hno := List.find?_eq_none.mp hf' g (List.mem_finRange g); simp [hu, hv] at hno
                | some g' => have h1 := List.find?_some hf'; simp at h1
                             exact congrArg some (gUV_inj B (h1.1.trans hu) (h1.2.trans hv))
              rw [hf] at hpt; rw [hpt.2, hv]; exact ⟨rfl, rfl⟩
            · by_cases ha1 : a.val = 1
              · have hae : a = a1 := Fin.ext ha1; subst hae
                have hj := honP_y g hon
                have hr := hrt (gJ B g) hj ⟨(slotOfGad B g).val, by have := (slotOfGad B g).isLt; omega⟩
                rw [dite_eq_left (slotOfGad B g).isLt] at hr
                have hgad : gadOfSlot B (gJ B g) (slotOfGad B g) = g := gadOfSlot_slotOfGad B g
                rw [show (⟨(slotOfGad B g).val, (slotOfGad B g).isLt⟩ : Fin (occCount B (gJ B g))) = slotOfGad B g
                  from Fin.ext rfl,
                  hgad, ite_eq_left hon] at hr
                rw [hr.2.2]; exact ⟨rfl, rfl, rfl⟩
              · have h2 := hga g; rw [ite_eq_left hon] at h2; rw [h2 a (by omega)]
                exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))))⟩
          · have h2 := hga g; rw [ite_eq_right hon] at h2; rw [h2 a]
            refine ⟨rfl, ?_⟩
            by_cases ha0 : a.val = 0
            · left; exact ⟨ha0, by dsimp only; rw [ha0, Nat.mod_eq_of_lt (by omega)]⟩
            · by_cases hal : a.val = 2 * k - 2
              · right; right; right; right; left
                exact ⟨hal, by dsimp only; rw [hal, show 2 * k - 2 + 1 = 2 * k - 1 by omega, Nat.mod_self]⟩
              · right; right; right; left
                exact ⟨by omega, by dsimp only; rw [Nat.mod_eq_of_lt (by have := a.isLt; omega)]⟩
    have hno5 : ∀ g, ¬ IsMode5 B k hk (toPerm py) g := fun g hm5 => by
      by_cases hon : onP p g = true
      · simp only [onP, decide_eq_true_eq] at hon; obtain ⟨t, hu, hv⟩ := hon
        have hpt := hpath t
        have hf : (List.finRange (yEdgesOf B).length).find?
            (fun g' => gU B g' == p t.castSucc && gV B g' == p t.succ) = some g := by
          cases hf' : (List.finRange _).find? _ with
          | none => have hno := List.find?_eq_none.mp hf' g (List.mem_finRange g); simp [hu, hv] at hno
          | some g' => have h1 := List.find?_some hf'; simp at h1
                       exact congrArg some (gUV_inj B (h1.1.trans hu) (h1.2.trans hv))
        rw [hf] at hpt
        rcases hm5 with m5a | m5b
        · have h0 := m5a.2.2.1; rw [hpt.2] at h0; cases h0
        · have h0 := m5b.2.2.1; rw [hpt.2] at h0; cases h0
      · have h2 := hga g; rw [ite_eq_right hon] at h2
        have h1 := h2 a1; rcases hm5 with m5a | m5b
        · rw [m5a.2.1] at h1; cases h1
        · rw [m5b.2.1] at h1; cases h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hnc, hedge⟩, hno5⟩
  · -- (2) Injectivity of `toPerm` on `ValidPY B`
    intro py₁ hpy₁ py₂ hpy₂ heq
    obtain ⟨_, _, _, hpath1, _, _, hrf1, hrt1, _, _, _⟩ := hpy_props py₁ hpy₁
    obtain ⟨_, _, _, hpath2, _, _, hrf2, hrt2, _, _, _⟩ := hpy_props py₂ hpy₂
    obtain ⟨hp0_1, _, _, _⟩ := (Finset.mem_filter.mp hpy₁).2
    obtain ⟨hp0_2, _, _, _⟩ := (Finset.mem_filter.mp hpy₂).2
    have hp_eq : py₁.1 = py₂.1 := by
      have hrec : ∀ t (ht : t < B.len + 1), py₁.1 ⟨t, ht⟩ = py₂.1 ⟨t, ht⟩ := by
        intro t; induction t with
        | zero => intro _; exact hp0_1.trans hp0_2.symm
        | succ t ih =>
            intro ht
            have hprev := ih (by omega)
            have h1 := hpath1 ⟨t, by omega⟩; have h2 := hpath2 ⟨t, by omega⟩
            have hpe : (⟨t, by omega⟩ : Fin B.len).castSucc = ⟨t, by omega⟩ := rfl
            have hps : (⟨t, by omega⟩ : Fin B.len).succ = ⟨t + 1, ht⟩ := rfl
            rw [hpe, hps] at h1 h2
            generalize hf1 : (List.finRange (yEdgesOf B).length).find?
              (fun g => gU B g == py₁.1 ⟨t, by omega⟩ && gV B g == py₁.1 ⟨t + 1, ht⟩) = o1 at h1
            generalize hf2 : (List.finRange (yEdgesOf B).length).find?
              (fun g => gU B g == py₂.1 ⟨t, by omega⟩ && gV B g == py₂.1 ⟨t + 1, ht⟩) = o2 at h2
            rcases o1 with _ | g₁ <;> rcases o2 with _ | g₂
            · have := congrArg (fun τ : Equiv.Perm V => τ (.abp (py₁.1 ⟨t, by omega⟩))) heq
              rw [h1, hprev, h2] at this; injection this
            · have := congrArg (fun τ : Equiv.Perm V => τ (.abp (py₁.1 ⟨t, by omega⟩))) heq
              rw [h1, hprev, h2.1] at this; cases this
            · have := congrArg (fun τ : Equiv.Perm V => τ (.abp (py₁.1 ⟨t, by omega⟩))) heq
              rw [h1.1, hprev, h2] at this; cases this
            · have h0 := congrArg (fun τ : Equiv.Perm V => τ (.abp (py₁.1 ⟨t, by omega⟩))) heq
              rw [h1.1, hprev, h2.1] at h0; injection h0 with hg _
              have h0' := congrArg (fun τ : Equiv.Perm V => τ (.gad g₁ a0)) heq
              rw [h1.2, hg, h2.2] at h0'; injection h0'
      funext t; exact hrec t.val t.isLt
    have hy_eq : py₁.2 = py₂.2 := by
      funext j
      cases hj1 : py₁.2 j <;> cases hj2 : py₂.2 j
      · rfl
      · exfalso
        have h1 := (hrf1 j hj1).1 ⟨0, by omega⟩
        have h2 := hrt2 j hj2 ⟨0, by omega⟩
        have h0 := congrArg (fun τ : Equiv.Perm V => τ (.rosMain j ⟨0, by omega⟩)) heq
        rw [h1] at h0
        split_ifs at h2 with hlt hon
        · rw [h2.1] at h0; cases h0
        · rw [h2.1] at h0; injection h0 with _ hi; have := congrArg Fin.val hi
          dsimp at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        · rw [h2] at h0; injection h0 with _ hi; have := congrArg Fin.val hi
          dsimp at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      · exfalso
        have h1 := hrt1 j hj1 ⟨0, by omega⟩
        have h2 := (hrf2 j hj2).1 ⟨0, by omega⟩
        have h0 := congrArg (fun τ : Equiv.Perm V => τ (.rosMain j ⟨0, by omega⟩)) heq
        rw [h2] at h0
        split_ifs at h1 with hlt hon
        · rw [h1.1] at h0; cases h0
        · rw [h1.1] at h0; injection h0 with _ hi; have := congrArg Fin.val hi
          dsimp at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        · rw [h1] at h0; injection h0 with _ hi; have := congrArg Fin.val hi
          dsimp at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      · rfl
    exact Prod.ext hp_eq hy_eq
  · -- (3) Surjectivity onto `S1`
    intro σ hσ1; obtain ⟨hσ, hno5⟩ := (Finset.mem_filter.mp hσ1).2
    obtain ⟨py, hpy, heq⟩ := cl24_toPerm_surj B hk hBlen σ hσ hno5; exact ⟨py, hpy, heq⟩
  · -- (4) Exact sign × weight identity: `B.pathWeight = sign(toPerm py) * ∏ v, M v (toPerm py v)`!
    intro py hpy
    obtain ⟨hall_nd, hall_disj, hα, hpath, hsnk, hoff, hrf, hrt, hga, habp_len, hros_len⟩ := hpy_props py hpy
    obtain ⟨hp0, hpL, hsteps, hytrue⟩ := (Finset.mem_filter.mp hpy).2
    set p := py.1; set y := py.2
    obtain ⟨_, hinj⟩ := B.validPath_layer_and_inj p hp0 hsteps
    have hsp := disjCyclesPerm_spec (allCycs py) (fun C hC => ⟨(hall_nd C hC).1, (hall_nd C hC).2.1⟩) hall_disj
    set cy := (Finset.univ.filter fun g => onP p g = true).card
    have hneg1_even : ∀ n : Nat, (-1 : S) ^ (2 * n) = 1 := fun n => by rw [pow_mul]; simp
    have hneg1_sub : ∀ a b : Nat, b ≤ a → (-1 : S) ^ (a - b) = (-1 : S) ^ a * (-1 : S) ^ b := fun a b hle => by
      have h := hneg1_even b
      calc (-1 : S) ^ (a - b) = (-1 : S) ^ (a - b) * (-1 : S) ^ (2 * b) := by rw [h, mul_one]
        _ = (-1 : S) ^ ((a - b) + 2 * b) := by rw [← pow_add]
        _ = (-1 : S) ^ (a + b) := by congr 1; omega
        _ = (-1 : S) ^ a * (-1 : S) ^ b := pow_add _ _ _
    have hsign : (((toPerm py).sign : Int) : S) =
        (-1 : S) ^ (B.len + 1) * (-1 : S) ^ cy *
          ∏ j : Fin W, if y j then (-1 : S) ^ (occCount B j + k) else 1 := by
      have hcast : ∀ l : List (List V),
          ((((l.map fun C => (-1 : ℤˣ) ^ (C.length - 1)).prod : ℤˣ) : Int) : S) =
          (l.map fun C => (-1 : S) ^ (C.length - 1)).prod := fun l => by
        induction l with
        | nil => simp
        | cons C Cs ih => simp [ih]
      rw [hsp.1, hcast]
      simp only [allCycs, List.cons_append, List.map_cons, List.map_append, List.map_map,
        List.prod_cons, List.prod_append, Function.comp_def]
      have habp_s : (-1 : S) ^ ((abpCyc p).length - 1) = (-1 : S) ^ (B.len + 1) * (-1 : S) ^ cy := by
        rw [habp_len, show B.len + 2 + cy - 1 = (B.len + 1) + cy by omega, pow_add]
      have hgad_s : (((List.finRange (yEdgesOf B).length).filter fun g => !onP p g).map
            fun g => (-1 : S) ^ ((gadCyc g).length - 1)).prod = 1 := by
        apply List.prod_eq_one; intro x hx; simp only [List.mem_map] at hx; obtain ⟨g, _, rfl⟩ := hx
        have hlen : (gadCyc g).length - 1 = 2 * (k - 1) := by simp [gadCyc]; omega
        rw [hlen, hneg1_even]
      have hros_s : (((List.finRange W).filter fun j => y j).map fun j => (-1 : S) ^ ((rosCyc p j).length - 1)).prod =
          ∏ j : Fin W, if y j then (-1 : S) ^ (occCount B j + k) else 1 := by
        conv_rhs => rw [Fin.prod_univ_def]
        have hmap : ∀ (l : List (Fin W)),
            ((l.filter fun j => y j).map fun j => (-1 : S) ^ ((rosCyc p j).length - 1)).prod =
            (l.map fun j => if y j then (-1 : S) ^ (occCount B j + k) else 1).prod := fun l => by
          induction l with
          | nil => rfl
          | cons j js ih =>
              simp only [List.filter_cons, List.map_cons, List.prod_cons]
              cases hj : y j with
              | false => simp [ih]
              | true =>
                  simp only [↓reduceIte, List.map_cons, List.prod_cons, ih]
                  congr 1; rw [hros_len j,
                    show occCount B j + k + 1 + 2 * (Finset.univ.filter fun r => onP p (gadOfSlot B j r) =
                      true).card - 1 =
                      (occCount B j + k) + 2 * (Finset.univ.filter fun r => onP p (gadOfSlot B j r) =
                        true).card by omega,
                    pow_add, hneg1_even, mul_one]
        exact hmap (List.finRange W)
      dsimp only [p, y] at habp_s hgad_s hros_s
      rw [habp_s, hgad_s, hros_s, mul_one]
    have hprod_split : ∏ v : V, M v (toPerm py v) =
        (∏ u : Fin B.numVerts, M (.abp u) (toPerm py (.abp u))) *
        M .alpha (toPerm py .alpha) *
        (∏ j : Fin W, ∏ i : Fin (occCount B j + k + 1), M (.rosMain j i) (toPerm py (.rosMain j i))) *
        (∏ j : Fin W, ∏ r : Fin (occCount B j), M (.rosDet j r) (toPerm py (.rosDet j r))) *
        (∏ g : Fin (yEdgesOf B).length, ∏ a : Fin (2 * k - 1), M (.gad g a) (toPerm py (.gad g a))) := by
      rw [← Fintype.prod_equiv (cl24VertEquiv B.numVerts W (yEdgesOf B).length k (occCount B)).symm
        (fun x => M ((cl24VertEquiv _ _ _ _ _).symm x) (toPerm py ((cl24VertEquiv _ _ _ _ _).symm x)))
        (fun v => M v (toPerm py v)) (fun _ => rfl)]
      simp only [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sigma, Fintype.prod_prod_type,
        cl24VertEquiv, Equiv.coe_fn_symm_mk]
      ring
    have hF_alpha : M .alpha (toPerm py .alpha) = ι (cl24GlobalSign R B k) := by
      dsimp only [M]; rw [hα]; simp [cl24GraphAtom, PProjAtom.eval]
    have hF_abp : (∏ u : Fin B.numVerts, M (.abp u) (toPerm py (.abp u))) =
        B.pathWeight ι (concatBoolWitness x y) p := by
      let imgP : Finset (Fin B.numVerts) := Finset.univ.image fun t : Fin B.len => p t.castSucc
      have hsub : ∏ u : Fin B.numVerts, M (.abp u) (toPerm py (.abp u)) =
          ∏ u ∈ imgP, M (.abp u) (toPerm py (.abp u)) := by
        symm
        refine Finset.prod_subset (Finset.subset_univ _) fun u _ hu => ?_
        by_cases hex : ∃ t : Fin (B.len + 1), p t = u
        · obtain ⟨t, rfl⟩ := hex
          have htL : t = ⟨B.len, Nat.lt_succ_self B.len⟩ := by
            by_contra hne
            have hlt' : t.val < B.len := by
              have := t.isLt; have hne' : t.val ≠ B.len := fun h => hne (Fin.ext h); omega
            exact hu (Finset.mem_image.mpr ⟨⟨t.val, hlt'⟩, Finset.mem_univ _, rfl⟩)
          rw [htL, hpL]; dsimp only [M]; rw [hsnk]; simp [cl24GraphAtom, PProjAtom.eval]
        · push Not at hex; dsimp only [M]; rw [hoff u hex]; simp [cl24GraphAtom, PProjAtom.eval]
      rw [hsub]; dsimp only [imgP]
      rw [Finset.prod_image (g := fun t : Fin B.len => p t.castSucc)
        (fun t₁ _ t₂ _ h => Fin.ext (congrArg (Fin.val : Fin (B.len + 1) → Nat) (hinj h)))]
      dsimp only [UniformSimpleABP.pathWeight]
      refine Finset.prod_congr rfl fun t _ => ?_
      have hpt := hpath t
      cases hf : (List.finRange (yEdgesOf B).length).find?
          (fun g => gU B g == p t.castSucc && gV B g == p t.succ) with
      | some g =>
          rw [hf] at hpt; have hfs := List.find?_some hf; simp at hfs
          have hon : onP p g = true := by simp [onP]; exact ⟨t, hfs.1.symm, hfs.2.symm⟩
          have hyj : y (gJ B g) = true := hytrue t (gJ B g) (by rw [← hfs.1, ← hfs.2]; exact g_yEdgeVar B g)
          dsimp only [M, UniformSimpleABP.edgeWeight]
          rw [hpt.1, ← hfs.1, ← hfs.2, g_edgeLabel B g]
          simp [cl24GraphAtom, PProjAtom.eval, concatBoolWitness, hyj]
      | none =>
          rw [hf] at hpt
          have hne : p t.castSucc ≠ p t.succ := fun h => by
            have := congrArg Fin.val (hinj h); dsimp at this; omega
          have hny : yEdgeVar B (p t.castSucc) (p t.succ) = none := by
            cases hy' : yEdgeVar B (p t.castSucc) (p t.succ) with
            | none => rfl
            | some j =>
                obtain ⟨g, hu, hv, _⟩ := exists_gad_of_yEdgeVar B hy'
                have hno := List.find?_eq_none.mp hf g (List.mem_finRange g); simp [hu, hv] at hno
          dsimp only [M, UniformSimpleABP.edgeWeight]
          rw [hpt]; simp only [cl24GraphAtom, hne, ↓reduceIte, hny]
          cases hl : B.edgeLabel (p t.castSucc) (p t.succ) with
          | none => simp [PProjAtom.eval]
          | some a =>
              cases a with
              | const c => simp [PProjAtom.eval]
              | var idx =>
                  have hltN : idx.val < N := by
                    by_contra hge
                    have : yEdgeVar B (p t.castSucc) (p t.succ) = some ⟨idx.val - N, by omega⟩ := by
                      unfold yEdgeVar; rw [hl]; simp [show N ≤ idx.val by omega]
                    rw [hny] at this; cases this
                  simp [PProjAtom.eval, hltN, concatBoolWitness]
    have hF_rosMain : ∀ j : Fin W,
        (∏ i : Fin (occCount B j + k + 1), M (.rosMain j i) (toPerm py (.rosMain j i))) =
        if y j then 1 else (-1 : S) ^ (occCount B j + k) := fun j => by
      cases hj : y j with
      | true =>
          simp only [↓reduceIte]; apply Finset.prod_eq_one; intro i _
          have hr := hrt j hj i; dsimp only [M]
          by_cases hlt : i.val < occCount B j
          · rw [dite_eq_left hlt] at hr
            by_cases hon : onP p (gadOfSlot B j ⟨i.val, hlt⟩) = true
            · rw [ite_eq_left hon] at hr; rw [hr.1]; simp [cl24GraphAtom, PProjAtom.eval]
            · rw [ite_eq_right hon] at hr; rw [hr.1]
              have hne : i.val ≠ (i.val + 1) % (occCount B j + k + 1) := by
                by_cases h1 : i.val + 1 < occCount B j + k + 1
                · rw [Nat.mod_eq_of_lt h1]; omega
                · rw [show i.val + 1 = occCount B j + k + 1 by omega, Nat.mod_self]; omega
              simp [cl24GraphAtom, PProjAtom.eval, hne]
          · rw [dite_eq_right hlt] at hr; rw [hr]
            have hne : i.val ≠ (i.val + 1) % (occCount B j + k + 1) := by
              by_cases h1 : i.val + 1 < occCount B j + k + 1
              · rw [Nat.mod_eq_of_lt h1]; omega
              · rw [show i.val + 1 = occCount B j + k + 1 by omega, Nat.mod_self]; omega
            simp [cl24GraphAtom, PProjAtom.eval, hne]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 : ∀ i : Fin (occCount B j + k + 1), M (.rosMain j i) (toPerm py (.rosMain j i)) =
              if i.val = 0 then 1 else -1 := fun i => by
            dsimp only [M]; rw [(hrf j hj).1 i]; simp only [cl24GraphAtom, ↓reduceIte]
            split_ifs <;> simp [PProjAtom.eval]
          simp_rw [h1]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (occCount B j + k + 1)))]
          simp only [↓reduceIte, one_mul]
          have hrest : ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (occCount B j + k + 1)),
                (if i.val = 0 then (1 : S) else -1) =
              ∏ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (occCount B j + k + 1)), (-1 : S) :=
            Finset.prod_congr rfl fun i hi => by
              have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
              simp [hne]
          rw [hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]
          rfl
    have hF_rosDet : ∀ j : Fin W,
        (∏ r : Fin (occCount B j), M (.rosDet j r) (toPerm py (.rosDet j r))) =
        (-1 : S) ^ (occCount B j) *
          (-1 : S) ^ (Finset.univ.filter fun r : Fin (occCount B j) => onP p (gadOfSlot B j r) = true).card :=
            fun j => by
      have h1 : ∀ r : Fin (occCount B j), M (.rosDet j r) (toPerm py (.rosDet j r)) =
          if onP p (gadOfSlot B j r) then 1 else -1 := fun r => by
        dsimp only [M]
        cases hon : onP p (gadOfSlot B j r) with
        | true =>
            have hj : y j = true := by
              simp only [onP, decide_eq_true_eq] at hon; obtain ⟨t, hu, hv⟩ := hon
              have h := hytrue t (gJ B (gadOfSlot B j r)) (by rw [hu, hv]; exact g_yEdgeVar B _)
              rwa [gJ_gadOfSlot] at h
            have hr := hrt j hj ⟨r.val, by have := r.isLt; omega⟩
            rw [dite_eq_left r.isLt, show (⟨r.val, r.isLt⟩ : Fin (occCount B j)) = r from Fin.ext rfl,
              ite_eq_left hon] at hr
            rw [hr.2.1]; simp [cl24GraphAtom, PProjAtom.eval, gJ_gadOfSlot, slotOfGad_gadOfSlot]
        | false =>
            cases hj : y j with
            | false => rw [(hrf j hj).2 r]; simp [cl24GraphAtom, PProjAtom.eval]
            | true =>
                have hr := hrt j hj ⟨r.val, by have := r.isLt; omega⟩
                have hnot : ¬ cl24OnP B p (gadOfSlot B j r) = true := by
                  change ¬ onP p (gadOfSlot B j r) = true; rw [hon]; decide
                rw [dite_eq_left r.isLt, show (⟨r.val, r.isLt⟩ : Fin (occCount B j)) = r from Fin.ext rfl,
                  ite_eq_right hnot] at hr
                rw [hr.2]; simp [cl24GraphAtom, PProjAtom.eval]
      simp_rw [h1]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin (occCount B j) => onP p (gadOfSlot B j r) =
        true)]
      have hpos : ∏ r ∈ Finset.univ.filter (fun r => onP p (gadOfSlot B j r) = true),
            (if onP p (gadOfSlot B j r) = true then (1 : S) else -1) = 1 :=
        Finset.prod_eq_one fun r hr => by rw [ite_eq_left (Finset.mem_filter.mp hr).2]
      have hneg : ∏ r ∈ Finset.univ.filter (fun r => ¬ onP p (gadOfSlot B j r) = true),
            (if onP p (gadOfSlot B j r) = true then (1 : S) else -1) =
          (-1 : S) ^ (Finset.univ.filter fun r : Fin (occCount B j) => ¬ onP p (gadOfSlot B j r) = true).card := by
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun r hr => by rw [ite_eq_right (Finset.mem_filter.mp hr).2]
      rw [hpos, one_mul, hneg]
      have hcard : (Finset.univ.filter fun r : Fin (occCount B j) => ¬ onP p (gadOfSlot B j r) = true).card =
          occCount B j - (Finset.univ.filter fun r : Fin (occCount B j) => onP p (gadOfSlot B j r) = true).card := by
        have hsum : (Finset.univ.filter fun r : Fin (occCount B j) => onP p (gadOfSlot B j r) = true).card +
            (Finset.univ.filter fun r : Fin (occCount B j) => ¬ onP p (gadOfSlot B j r) = true).card = occCount B j :=
              by
          rw [← Finset.card_union_of_disjoint]
          · have hu : (Finset.univ.filter fun r : Fin (occCount B j) => onP p (gadOfSlot B j r) = true) ∪
                (Finset.univ.filter fun r : Fin (occCount B j) => ¬ onP p (gadOfSlot B j r) = true) = Finset.univ := by
              ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact Classical.em _
            rw [hu, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro r h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        omega
      have hle : (Finset.univ.filter fun r : Fin (occCount B j) => onP p (gadOfSlot B j r) =
        true).card ≤ occCount B j := by
        have := Finset.card_filter_le (Finset.univ : Finset (Fin (occCount B j))) (fun r => onP p (gadOfSlot B j r) =
          true)
        simpa using this
      rw [hcard, hneg1_sub _ _ hle]
    have hF_gad : ∀ g : Fin (yEdgesOf B).length,
        (∏ a : Fin (2 * k - 1), M (.gad g a) (toPerm py (.gad g a))) = -1 := fun g => by
      clear hF_rosMain hF_rosDet hF_abp hF_alpha hprod_split hsign hsp
      by_cases hon : onP p g = true
      · have h1 : ∀ a : Fin (2 * k - 1), M (.gad g a) (toPerm py (.gad g a)) =
            if a.val = k then -1 else 1 := fun a => by
          dsimp only [M]
          by_cases ha0 : a.val = 0
          · have hae : a = a0 := Fin.ext ha0; subst hae
            simp only [onP, decide_eq_true_eq] at hon; obtain ⟨t, hu, hv⟩ := hon
            have hpt := hpath t
            have hf : (List.finRange _).find? (fun g' => gU B g' == p t.castSucc && gV B g' == p t.succ) = some g := by
              cases hf' : (List.finRange _).find? _ with
              | none => have hno := List.find?_eq_none.mp hf' g (List.mem_finRange g); simp [hu, hv] at hno
              | some g' => have hfs := List.find?_some hf'; simp at hfs
                           exact congrArg some (gUV_inj B (hfs.1.trans hu) (hfs.2.trans hv))
            rw [hf] at hpt; rw [hpt.2, hv]
            dsimp only [cl24GraphAtom, a0]; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega : (0 : Nat) ≠ k)]
            exact map_one ι
          · by_cases ha1 : a.val = 1
            · have hae : a = a1 := Fin.ext ha1; subst hae
              have hj : y (gJ B g) = true := by
                simp only [onP, decide_eq_true_eq] at hon; obtain ⟨t, hu, hv⟩ := hon
                exact hytrue t (gJ B g) (by rw [hu, hv]; exact g_yEdgeVar B g)
              have hr := hrt (gJ B g) hj ⟨(slotOfGad B g).val, by have := (slotOfGad B g).isLt; omega⟩
              rw [dite_eq_left (slotOfGad B g).isLt,
                show gadOfSlot B (gJ B g) ⟨(slotOfGad B g).val, (slotOfGad B g).isLt⟩ = g from gadOfSlot_slotOfGad B g,
                ite_eq_left hon] at hr
              rw [hr.2.2]; dsimp only [cl24GraphAtom, a1]
              rw [ite_eq_left ⟨rfl, rfl, rfl⟩, ite_eq_right (by omega : (1 : Nat) ≠ k)]
              exact map_one ι
            · have h2 := hga g; rw [ite_eq_left hon] at h2; rw [h2 a (by omega)]
              have hne0 : a.val ≠ 0 := ha0
              have hne1 : a.val ≠ 1 := ha1
              have hge2 : 2 ≤ a.val := by omega
              have hns : a.val ≠ a.val + 1 := by omega
              dsimp only [cl24GraphAtom]
              rw [ite_eq_left rfl, ite_eq_right (fun h : a.val = 0 ∧ a.val = 1 => hne0 h.1),
                ite_eq_right (fun h : a.val = 0 ∧ a.val = k => hne0 h.1),
                ite_eq_right (fun h : a.val = k ∧ a.val = 1 => hne1 h.2),
                ite_eq_right (fun h : 1 ≤ a.val ∧ a.val = a.val + 1 => hns h.2),
                ite_eq_right (fun h : a.val = 2 * k - 2 ∧ a.val = 0 => hne0 h.2),
                ite_eq_left ⟨hge2, rfl⟩]
              by_cases hak : a.val = k
              · rw [ite_eq_left hak, ite_eq_left hak]; simp [PProjAtom.eval]
              · rw [ite_eq_right hak, ite_eq_right hak]; simp [PProjAtom.eval]
        simp_rw [h1]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ak)]
        have hrest : ∏ a ∈ Finset.univ.erase ak, (if a.val = k then (-1 : S) else 1) = 1 :=
          Finset.prod_eq_one fun a ha => by
            rw [ite_eq_right (fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h))]
        rw [hrest, mul_one]; simp [ak]
      · have h1 : ∀ a : Fin (2 * k - 1), M (.gad g a) (toPerm py (.gad g a)) =
            if a.val = 0 then -1 else 1 := fun a => by
          have h2 := hga g; rw [ite_eq_right hon] at h2; dsimp only [M]; rw [h2 a]
          by_cases ha0 : a.val = 0
          · have h1m : (a.val + 1) % (2 * k - 1) = 1 := by rw [ha0, Nat.mod_eq_of_lt (by omega)]
            dsimp only [cl24GraphAtom]; rw [ite_eq_left rfl, ite_eq_left ⟨ha0, h1m⟩, ite_eq_left ha0]
            exact map_neg ι 1 |>.trans (by rw [map_one])
          · by_cases hal : a.val = 2 * k - 2
            · have hmod : (a.val + 1) % (2 * k - 1) = 0 := by
                rw [hal, show 2 * k - 2 + 1 = 2 * k - 1 by omega, Nat.mod_self]
              dsimp only [cl24GraphAtom]
              rw [ite_eq_left rfl, ite_eq_right (fun h => ha0 h.1), ite_eq_right (fun h => ha0 h.1),
                ite_eq_right (fun h => (by omega : (0 : Nat) ≠ 1) (hmod ▸ h.2)),
                ite_eq_right (fun h => (by omega : (0 : Nat) ≠ a.val + 1) (hmod ▸ h.2)),
                ite_eq_left ⟨hal, hmod⟩, ite_eq_right ha0]
              exact map_one ι
            · have hmod : (a.val + 1) % (2 * k - 1) = a.val + 1 := Nat.mod_eq_of_lt (by have := a.isLt; omega)
              have hge1 : 1 ≤ a.val := by omega
              dsimp only [cl24GraphAtom]
              rw [ite_eq_left rfl, ite_eq_right (fun h => ha0 h.1), ite_eq_right (fun h => ha0 h.1),
                ite_eq_right (fun h => (by omega : a.val + 1 ≠ 1) (hmod ▸ h.2)),
                ite_eq_left ⟨hge1, hmod⟩, ite_eq_right ha0]
              exact map_one ι
        simp_rw [h1]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0)]
        have hrest : ∏ a ∈ Finset.univ.erase a0, (if a.val = 0 then (-1 : S) else 1) = 1 :=
          Finset.prod_eq_one fun a ha => by
            rw [ite_eq_right (fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h))]
        rw [hrest, mul_one]; simp [a0]
    have hsum_cj : ∑ j : Fin W,
      (Finset.univ.filter fun r : Fin (occCount B j) => onP p (gadOfSlot B j r) = true).card = cy := by
      dsimp only [cy]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun jr _ => gadOfSlot B jr.1 jr.2) ?_ ?_ ?_
      · intro jr hjr; simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hjr ⊢; exact hjr
      · intro jr1 _ jr2 _ heq; exact (gadSlotEquiv B).symm.injective heq
      · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        refine ⟨⟨gJ B g, slotOfGad B g⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [gadOfSlot_slotOfGad]; exact hg⟩⟩, gadOfSlot_slotOfGad B g⟩
    rw [hsign, hprod_split, hF_alpha, hF_abp]
    simp_rw [hF_rosMain, hF_rosDet, hF_gad]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hros_comb : (∏ j : Fin W, if y j then (-1 : S) ^ (occCount B j + k) else 1) *
          (∏ j : Fin W, if y j then 1 else (-1 : S) ^ (occCount B j + k)) =
        ∏ j : Fin W, (-1 : S) ^ (occCount B j + k) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ => ?_
      cases y j <;> simp
    have hdet_comb : (∏ j : Fin W, (-1 : S) ^ occCount B j *
          (-1 : S) ^ (Finset.univ.filter fun r : Fin (occCount B j) => onP p (gadOfSlot B j r) = true).card) =
        (∏ j : Fin W, (-1 : S) ^ occCount B j) * (-1 : S) ^ cy := by
      rw [Finset.prod_mul_distrib]; congr 1; rw [Finset.prod_pow_eq_pow_sum, hsum_cj]
    have hglobal : ι (cl24GlobalSign R B k) =
        (-1 : S) ^ (B.len + 1) * (-1 : S) ^ (yEdgesOf B).length *
          (∏ j : Fin W, (-1 : S) ^ (occCount B j + k)) * (∏ j : Fin W, (-1 : S) ^ occCount B j) := by
      unfold cl24GlobalSign
      rw [map_pow, map_neg, map_one, pow_add, pow_add, ← Finset.prod_pow_eq_pow_sum,
        mul_assoc ((-1 : S) ^ (B.len + 1) * (-1 : S) ^ (yEdgesOf B).length), ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun j _ => ?_
      rw [← pow_add]; congr 1; omega
    have hsq : ∀ n : Nat, (-1 : S) ^ n * (-1 : S) ^ n = 1 := fun n => by rw [← pow_add, ← Nat.two_mul, hneg1_even]
    have hsq_p : (∏ j : Fin W, (-1 : S) ^ (occCount B j + k)) * (∏ j : Fin W, (-1 : S) ^ (occCount B j + k)) = 1 := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun j _ => hsq _
    have hsq_d : (∏ j : Fin W, (-1 : S) ^ occCount B j) * (∏ j : Fin W, (-1 : S) ^ occCount B j) = 1 := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun j _ => hsq _
    rw [hdet_comb, hglobal]
    have hrearr :
        (-1 : S) ^ (B.len + 1) * (-1 : S) ^ cy * (∏ j : Fin W, if y j then (-1 : S) ^ (occCount B j + k) else 1) *
          (B.pathWeight ι (concatBoolWitness x y) p *
            ((-1 : S) ^ (B.len + 1) * (-1 : S) ^ (yEdgesOf B).length *
              (∏ j : Fin W, (-1 : S) ^ (occCount B j + k)) * (∏ j : Fin W, (-1 : S) ^ occCount B j)) *
            (∏ j : Fin W, if y j then 1 else (-1 : S) ^ (occCount B j + k)) *
            ((∏ j : Fin W, (-1 : S) ^ occCount B j) * (-1 : S) ^ cy) * (-1 : S) ^ (yEdgesOf B).length) =
        B.pathWeight ι (concatBoolWitness x y) p *
          ((-1 : S) ^ (B.len + 1) * (-1 : S) ^ (B.len + 1)) *
          ((-1 : S) ^ cy * (-1 : S) ^ cy) *
          ((-1 : S) ^ (yEdgesOf B).length * (-1 : S) ^ (yEdgesOf B).length) *
          (((∏ j : Fin W, if y j then (-1 : S) ^ (occCount B j + k) else 1) *
            (∏ j : Fin W, if y j then 1 else (-1 : S) ^ (occCount B j + k))) *
            (∏ j : Fin W, (-1 : S) ^ (occCount B j + k))) *
          ((∏ j : Fin W, (-1 : S) ^ occCount B j) * (∏ j : Fin W, (-1 : S) ^ occCount B j)) := by ring
    rw [hrearr, hros_comb, hsq, hsq, hsq, hsq_p, hsq_d]; ring
/-- **`VNP`-Hardness of `Det^{≠ k}_n` (`k ≥ 2`) Over Every Commutative Ring (`cl24_detAvoid_vnp_hard`):**
Every `P ∈ InVNP R` is a polynomial-size Valiant `p`-projection of `detAvoidFamily R k` (`Det^{≠ k}`)
for every `k ≥ 2` and every commutative ring `[CommRing R]` (including characteristic `2`). -/
theorem cl24_detAvoid_vnp_hard (R : Type) [CommRing R] (k : Nat) (hk : 2 ≤ k) :
    IsVNPHard R (detAvoidFamily R k) := by
  intro P hP
  obtain ⟨W, B, cV, kV, hW_poly, hBlen, hV_poly, heval⟩ := inVNP_exists_uniformSimpleABP hP k
  obtain ⟨cW, kW, hWb⟩ := hW_poly
  let m : Nat → Nat := fun n =>
    Fintype.card (CL24Vert (B n).numVerts (W n) (yEdgesOf (B n)).length k (occCount (B n)))
  have hm_pos : ∀ n, 1 ≤ m n := fun n => by
    dsimp only [m]; rw [card_cl24Vert]; have := (B n).hV; omega
  let σ : (n : Nat) → Fin (m n * m n) → PProjAtom R (P.numVars n) := fun n idx =>
    let e := Fintype.equivFin (CL24Vert (B n).numVerts (W n) (yEdgesOf (B n)).length k (occCount (B n)))
    let i : Fin (m n) := ⟨idx.val / m n, Nat.div_lt_of_lt_mul idx.isLt⟩
    let j : Fin (m n) := ⟨idx.val % m n, Nat.mod_lt _ (hm_pos n)⟩
    cl24GraphAtom (B n) k (e.symm i) (e.symm j)
  refine ⟨m, σ, ?_, ?_⟩
  · refine ⟨cV + 1 + cW * (k + 1) + (2 * k + 1) * cV * cV, max (2 * kV) kW, fun n => ?_⟩
    dsimp only [m]; rw [card_cl24Vert]
    have hsum : ∑ j : Fin (W n), (occCount (B n) j + k + 1) = (yEdgesOf (B n)).length + W n * (k + 1) := by
      simp_rw [Nat.add_assoc]; rw [Finset.sum_add_distrib, sum_occCount_eq, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hsum]
    have hE : (yEdgesOf (B n)).length ≤ (B n).numVerts * (B n).numVerts := yEdgesOf_length_le (B n)
    have hV := hV_poly n; have hW := hWb n
    set K := max (2 * kV) kW
    have h1K : 1 ≤ (n + 2) ^ K := Nat.one_le_pow _ _ (by omega)
    have hVk : (n + 2) ^ kV ≤ (n + 2) ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    have hV2k : (n + 2) ^ (2 * kV) ≤ (n + 2) ^ K := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hWk : (n + 2) ^ kW ≤ (n + 2) ^ K := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hV1 : (B n).numVerts ≤ cV * (n + 2) ^ K := hV.trans (Nat.mul_le_mul_left cV hVk)
    have hW1 : W n ≤ cW * (n + 2) ^ K := hW.trans (Nat.mul_le_mul_left cW hWk)
    have hE1 : (yEdgesOf (B n)).length ≤ cV * cV * (n + 2) ^ K := by
      have hpow2 : (n + 2) ^ kV * (n + 2) ^ kV = (n + 2) ^ (2 * kV) := by rw [← Nat.pow_add, Nat.two_mul]
      calc (yEdgesOf (B n)).length ≤ (B n).numVerts * (B n).numVerts := hE
        _ ≤ (cV * (n + 2) ^ kV) * (cV * (n + 2) ^ kV) := Nat.mul_le_mul hV hV
        _ = cV * cV * (n + 2) ^ (2 * kV) := by rw [← hpow2]; ring
        _ ≤ cV * cV * (n + 2) ^ K := Nat.mul_le_mul_left _ hV2k
    have hE2k : (yEdgesOf (B n)).length + (yEdgesOf (B n)).length + (yEdgesOf (B n)).length * (2 * k - 1) =
        (2 * k + 1) * (yEdgesOf (B n)).length := by
      have h2k : 1 + 1 + (2 * k - 1) = 2 * k + 1 := by omega
      calc (yEdgesOf (B n)).length + (yEdgesOf (B n)).length + (yEdgesOf (B n)).length * (2 * k - 1)
          = (yEdgesOf (B n)).length * (1 + 1 + (2 * k - 1)) := by ring
        _ = (2 * k + 1) * (yEdgesOf (B n)).length := by rw [h2k, Nat.mul_comm]
    have hmulW : W n * (k + 1) ≤ cW * (k + 1) * (n + 2) ^ K := by
      calc W n * (k + 1) ≤ (cW * (n + 2) ^ K) * (k + 1) := Nat.mul_le_mul_right _ hW1
        _ = cW * (k + 1) * (n + 2) ^ K := by ring
    have hmulE : (2 * k + 1) * (yEdgesOf (B n)).length ≤ (2 * k + 1) * cV * cV * (n + 2) ^ K := by
      calc (2 * k + 1) * (yEdgesOf (B n)).length ≤ (2 * k + 1) * (cV * cV * (n + 2) ^ K) := Nat.mul_le_mul_left _ hE1
        _ = (2 * k + 1) * cV * cV * (n + 2) ^ K := by ring
    have hdist : (cV + 1 + cW * (k + 1) + (2 * k + 1) * cV * cV) * (n + 2) ^ K =
        cV * (n + 2) ^ K + (n + 2) ^ K + cW * (k + 1) * (n + 2) ^ K + (2 * k + 1) * cV * cV * (n + 2) ^ K := by ring
    rw [hdist]; omega
  · intro S _ ι n x
    dsimp only [detAvoidFamily]
    have hmat : (Matrix.of fun i j : Fin (m n) => (σ n (flatMatIdx i j)).eval ι x) =
        Matrix.of fun i j : Fin (m n) =>
          (cl24GraphAtom (B n) k ((Fintype.equivFin _).symm i) ((Fintype.equivFin _).symm j)).eval ι x := by
      ext i j; dsimp only [Matrix.of_apply, σ]
      have hdiv : (flatMatIdx i j).val / m n = i.val := by
        dsimp only [flatMatIdx]
        rw [Nat.mul_comm, Nat.mul_add_div (hm_pos n), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (flatMatIdx i j).val % m n = j.val := by
        dsimp only [flatMatIdx]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      congr 2 <;> [exact congrArg _ (Fin.ext hdiv); exact congrArg _ (Fin.ext hmod)]
    rw [hmat, cl24_graph_detAvoid_eq_sum_abp (B n) hk (hBlen n) ι x, heval ι n x]
end PNP.CL24CycleAvoidDetCompleteTheorem
