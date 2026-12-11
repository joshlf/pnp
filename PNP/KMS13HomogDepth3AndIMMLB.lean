/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KMS13MaxRankMatrixCore
import PNP.IteratedMatrixMultCore

/-!
# Homogeneous Depth-3 Lower Bounds via MaxRank (`KMS13` Section 4 & Appendix A)

This module formalizes Section 4 and Appendix A of Mrinal Kumar, Gaurav Maheshwari, and
Jayalal Sarma M.N. (*Arithmetic Circuit Lower Bounds via MaxRank*, `arXiv:1302.3308v1`;
*COCOON '13*, `doi:10.1007/978-3-642-39206-1_56`; *ACM Trans. Comput. Theory* 8(3):11,
`doi:10.1145/2898437`), with zero black boxes over every commutative field `[Field F]`:

1. **Homogeneous Depth-3 `ΣΠΣ` MaxRank Upper Bound (`Lemma 4.1`):**
   - For any homogeneous depth-3 circuit `Φ : HomogSigmaPiSigma F N d` and any `Y / Z` variable
     map `A : Fin N → Fin (mY + mZ)`, proves `maxRank (MvPolynomial.rename A Φ.eval) ≤
     Φ.size * 2 ^ d` (`homogSigmaPiSigma_maxRank_le`).
   - Also proves the corresponding upper bound for syntactically homogeneous `SigmaPiSigma`
     circuits (`sigmaPiSigma_isHomogeneous_maxRank_le`) and degree-bounded `Depth3SPS` circuits
     (`depth3SPS_degBound_maxRank_le`).
2. **Alternating Bipartition of `IMM_{n, d}` (`Lemma 4.2` & `Appendix A, Lemma A.1`):**
   - Defines `immSplit n d` sending odd-indexed 1-based layer matrices (`p.val % 2 = 0`, i.e.,
     `A_1, A_3, ...`) to `Y` and even-indexed layer matrices (`p.val % 2 = 1`, i.e.,
     `A_2, A_4, ...`) to `Z`.
   - Proves over every commutative field `[Field F]`, every `n ≥ 1`, every `d ≥ 1`, and every
     substitution `S` (including `S = 0`) that every entry `(i, j)` of the `d`-fold matrix product
     has exact rank `n ^ (d - 1)` (`immEntry_substMatrix_rank_eq`, specializing to
     `immPoly_substMatrix_rank_eq` and `immPoly_maxRank_ge`), and for even `d = 2 * d'` (`d ≥ 2`),
     entries `(i, j)` and `(i, j')` with `j ≠ j'` have disjoint nonzero column sets
     (`immEntry_even_disjoint_cols`, `Lemma A.1`).
3. **Homogeneous Depth-3 Lower Bound for `IMM_{n, d}` (`Theorem 4.3`):**
   - Over every field `[Field F]`, every `n ≥ 1`, and every `1 ≤ d`, any `HomogSigmaPiSigma`
     circuit computing `immPoly F n d` satisfies `n ^ (d - 1) ≤ Φ.size * 2 ^ d`
     (`kms13_homog_depth3_imm_lb`), contrasting directly with `imm_in_vp_abp` (an ABP of
     size `d * n ^ 2`).
-/

set_option autoImplicit false

namespace PNP.KMS13HomogDepth3AndIMMLB

open scoped BigOperators
open Matrix
open PNP.KMS13MaxRankMatrixCore
open PNP.PartialDerivMatrixRankBounds
open PNP.AlgebraicNaturalProofsCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.IteratedMatrixMultCore

/-! ## Section 1: Homogeneous Depth-3 Circuit MaxRank Upper Bound (`Lemma 4.1`) -/

section HomogDepth3UpperBound

/-- Product of `d` linear forms (`totalDegree ≤ 1`) has `maxRank ≤ 2 ^ d`. -/
theorem maxRank_prod_linear_le {F : Type} [Field F] {mY mZ : Nat} :
    ∀ {d : Nat} (g : Fin d → MvPolynomial (Fin (mY + mZ)) F),
      (∀ j : Fin d, (g j).totalDegree ≤ 1) →
      maxRank (∏ j : Fin d, g j) ≤ 2 ^ d
  | 0, g, _ => by simp
  | d + 1, g, hg => by
      rw [Fin.prod_univ_succ, mul_comm]
      have ih := maxRank_prod_linear_le (fun j : Fin d => g j.succ) (fun j => hg j.succ)
      calc maxRank ((∏ j : Fin d, g j.succ) * g 0)
          ≤ 2 * maxRank (∏ j : Fin d, g j.succ) := maxRank_mul_linear_le _ (g 0) (hg 0)
        _ ≤ 2 * 2 ^ d := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (d + 1) := by ring

/-- List product of linear forms (`totalDegree ≤ 1`) has `maxRank ≤ 2 ^ gs.length`. -/
theorem maxRank_list_prod_linear_le {F : Type} [Field F] {mY mZ : Nat} :
    ∀ (gs : List (MvPolynomial (Fin (mY + mZ)) F)),
      (∀ g ∈ gs, g.totalDegree ≤ 1) →
      maxRank gs.prod ≤ 2 ^ gs.length
  | [], _ => by simp
  | g :: gs, hg => by
      simp only [List.prod_cons, List.length_cons]
      rw [mul_comm]
      have ih := maxRank_list_prod_linear_le gs (fun x hx => hg x (by simp [hx]))
      calc maxRank (gs.prod * g)
          ≤ 2 * maxRank gs.prod := maxRank_mul_linear_le _ g (hg g (by simp))
        _ ≤ 2 * 2 ^ gs.length := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (gs.length + 1) := by ring

/-- Variable renaming preserves `totalDegree ≤ 1` on any homogeneous linear form. -/
theorem totalDegree_rename_homogLinearForm_le {F : Type} [CommSemiring F] {N M : Nat}
    (A : Fin N → Fin M) (L : HomogLinearForm F N) :
    (MvPolynomial.rename A L.toMvPoly).totalDegree ≤ 1 := by
  rw [HomogLinearForm.toMvPoly, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.X]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

/-- Variable renaming preserves `totalDegree ≤ 1` on any affine `LinearForm`. -/
theorem totalDegree_rename_linearForm_le {F : Type} [CommSemiring F] {N M : Nat}
    (A : Fin N → Fin M) (L : LinearForm F N) :
    (MvPolynomial.rename A L.toMvPoly).totalDegree ≤ 1 := by
  rw [LinearForm.toMvPoly, map_add, MvPolynomial.rename_C, map_sum]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.X]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

/-- Every homogeneous depth-3 product gate `G` satisfies `maxRank (rename A G.toMvPoly) ≤ 2 ^ d`. -/
theorem homogProdGate_rename_maxRank_le {F : Type} [Field F] {N d mY mZ : Nat}
    (A : Fin N → Fin (mY + mZ)) (G : HomogProdGate F N d) :
    maxRank (MvPolynomial.rename A G.toMvPoly) ≤ 2 ^ d := by
  rw [HomogProdGate.toMvPoly, map_mul, MvPolynomial.rename_C, map_prod]
  refine (maxRank_C_mul_le G.coeff _).trans ?_
  exact maxRank_prod_linear_le (fun j => MvPolynomial.rename A (G.factors j).toMvPoly)
    (fun j => totalDegree_rename_homogLinearForm_le A (G.factors j))

private theorem maxRank_rename_homogGates_le {F : Type} [Field F] {N d mY mZ : Nat}
    (A : Fin N → Fin (mY + mZ)) :
    ∀ gs : List (HomogProdGate F N d),
      ((gs.map fun G => MvPolynomial.rename A G.toMvPoly).map maxRank).sum ≤ gs.length * 2 ^ d
  | [] => by simp
  | G :: gs => by
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ih := maxRank_rename_homogGates_le A gs
      have hG := homogProdGate_rename_maxRank_le A G
      calc maxRank (MvPolynomial.rename A G.toMvPoly) +
            ((gs.map fun G => MvPolynomial.rename A G.toMvPoly).map maxRank).sum
          ≤ 2 ^ d + gs.length * 2 ^ d := Nat.add_le_add hG ih
        _ = (gs.length + 1) * 2 ^ d := by ring

/-- **Lemma 4.1 (`KMS13`):** Every homogeneous depth-3 `ΣΠΣ` circuit `Φ` of size `s` and degree `d`
satisfies `maxRank (rename A Φ.eval) ≤ Φ.size * 2 ^ d` under every variable partition `A`. -/
theorem homogSigmaPiSigma_maxRank_le {F : Type} [Field F] {N d mY mZ : Nat}
    (A : Fin N → Fin (mY + mZ)) (Φ : HomogSigmaPiSigma F N d) :
    maxRank (MvPolynomial.rename A Φ.eval) ≤ Φ.size * 2 ^ d := by
  rw [HomogSigmaPiSigma.eval, map_list_sum]
  refine (maxRank_list_sum_le _).trans ?_
  simpa only [List.map_map, Function.comp_def, HomogSigmaPiSigma.size] using
    maxRank_rename_homogGates_le A Φ.gates

/-- **Lemma 4.1 (`SigmaPiSigma` form):** If `C : SigmaPiSigma F N` is syntactically homogeneous of
degree `d`, then `maxRank (rename A C.toMvPoly) ≤ C.size * 2 ^ d`. -/
theorem sigmaPiSigma_isHomogeneous_maxRank_le {F : Type} [Field F] {N d mY mZ : Nat}
    (A : Fin N → Fin (mY + mZ)) (C : SigmaPiSigma F N) (hC : sigmaPiSigmaIsHomogeneous C d) :
    maxRank (MvPolynomial.rename A C.toMvPoly) ≤ C.size * 2 ^ d := by
  obtain ⟨Φ, hsize, heval⟩ := exists_homogSigmaPiSigma_of_isHomogeneous C hC
  rw [← heval, ← hsize]
  exact homogSigmaPiSigma_maxRank_le A Φ

private theorem maxRank_rename_depth3Gates_le {F : Type} [Field F] {N d mY mZ : Nat}
    (A : Fin N → Fin (mY + mZ)) :
    ∀ gs : List (Depth3ProdGate F N),
      (∀ G ∈ gs, G.factors.length ≤ d) →
      ((gs.map fun G => MvPolynomial.rename A G.toMvPoly).map maxRank).sum ≤ gs.length * 2 ^ d
  | [], _ => by simp
  | G :: gs, hgs => by
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hG_deg : G.factors.length ≤ d := hgs G (by simp)
      have hG : maxRank (MvPolynomial.rename A G.toMvPoly) ≤ 2 ^ d := by
        rw [Depth3ProdGate.toMvPoly, map_mul, MvPolynomial.rename_C, map_list_prod, List.map_map]
        refine (maxRank_C_mul_le G.coeff _).trans ?_
        have hlin := maxRank_list_prod_linear_le
          (G.factors.map fun L => MvPolynomial.rename A L.toMvPoly) (by
            intro g hg
            simp only [List.mem_map] at hg
            obtain ⟨L, _, rfl⟩ := hg
            exact totalDegree_rename_linearForm_le A L)
        simp only [List.length_map] at hlin
        exact hlin.trans (Nat.pow_le_pow_right (by omega) hG_deg)
      have ih := maxRank_rename_depth3Gates_le A gs (fun G' hG' => hgs G' (by simp [hG']))
      calc maxRank (MvPolynomial.rename A G.toMvPoly) +
            ((gs.map fun G => MvPolynomial.rename A G.toMvPoly).map maxRank).sum
          ≤ 2 ^ d + gs.length * 2 ^ d := Nat.add_le_add hG ih
        _ = (gs.length + 1) * 2 ^ d := by ring

/-- **Lemma 4.1 (`Depth3SPS` degree-bounded extension):** Even for unrestricted `Depth3SPS F N`
circuits whose product gates have fan-in `≤ d`, `maxRank (rename A C.toMvPoly) ≤ C.size * 2 ^ d`. -/
theorem depth3SPS_degBound_maxRank_le {F : Type} [Field F] {N d mY mZ : Nat}
    (A : Fin N → Fin (mY + mZ)) (C : Depth3SPS F N) (hC : C.HasProdDegreeBound d) :
    maxRank (MvPolynomial.rename A C.toMvPoly) ≤ C.size * 2 ^ d := by
  rw [Depth3SPS.toMvPoly, map_list_sum]
  refine (maxRank_list_sum_le _).trans ?_
  simpa only [List.map_map, Function.comp_def, Depth3SPS.size] using
    maxRank_rename_depth3Gates_le A C.gates hC

end HomogDepth3UpperBound

/-! ## Section 2: Alternating `IMM_{n, d}` Bipartition and Exact Rank (`Lemma 4.2` & `App. A`) -/

section IMMAlternatingSplit

/-- Extract the matrix-layer index `p : Fin d` of variable `v : Fin (d * (n * n))`. -/
def immVarLayer {n d : Nat} (v : Fin (d * (n * n))) : Fin d :=
  (finProdFinEquiv.symm v).1

/-- `immVarLayer (immVar p i j) = p`. -/
@[simp] theorem immVarLayer_immVar {n d : Nat} (p : Fin d) (i j : Fin n) :
    immVarLayer (immVar p i j) = p := by
  simp [immVarLayer, immVar]

/-- Alternating variable partition `B : X → Y ∪ Z` (`Section 4` & `Appendix A`):
even 0-based layers (`p.val % 2 = 0`, i.e. `A_1, A_3, ...`) go to `Y`, and odd 0-based layers
(`p.val % 2 = 1`, i.e. `A_2, A_4, ...`) go to `Z`. -/
def immSplit (n d : Nat) (v : Fin (d * (n * n))) :
    Fin ((d * (n * n)) + (d * (n * n))) :=
  if (immVarLayer v).val % 2 = 0 then yVar v else zVar v

/-- `immSplit n d` is injective. -/
theorem immSplit_injective (n d : Nat) : Function.Injective (immSplit n d) := by
  intro u v huv
  unfold immSplit at huv
  by_cases hu : (immVarLayer u).val % 2 = 0 <;> by_cases hv : (immVarLayer v).val % 2 = 0
  · simp only [hu, hv, ↓reduceIte] at huv
    exact yVar_injective _ _ huv
  · simp only [hu, hv, ↓reduceIte] at huv
    exact absurd huv (yVar_ne_zVar u v)
  · simp only [hu, hv, ↓reduceIte] at huv
    exact absurd huv.symm (yVar_ne_zVar v u)
  · simp only [hu, hv, ↓reduceIte] at huv
    exact zVar_injective _ _ huv

/-- Row index set (`Y`-variables) associated to an `IMM` index path `π`. -/
def immYSet {n d : Nat} (π : Fin (d + 1) → Fin n) : Finset (Fin (d * (n * n))) :=
  (Finset.univ.filter fun p : Fin d => p.val % 2 = 0).image (pathVar π)

/-- Column index set (`Z`-variables) associated to an `IMM` index path `π`. -/
def immZSet {n d : Nat} (π : Fin (d + 1) → Fin n) : Finset (Fin (d * (n * n))) :=
  (Finset.univ.filter fun p : Fin d => p.val % 2 = 1).image (pathVar π)

/-- `pathVar π p` lies in `immYSet π` iff `p.val % 2 = 0`. -/
theorem mem_immYSet_iff {n d : Nat} (π : Fin (d + 1) → Fin n) (p : Fin d) :
    pathVar π p ∈ immYSet π ↔ p.val % 2 = 0 := by
  simp only [immYSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p', hp', hpath⟩
    have hinj := immVar_inj.mp hpath
    rw [← hinj.1]
    exact hp'
  · intro hp
    exact ⟨p, hp, rfl⟩

/-- `pathVar π p` lies in `immZSet π` iff `p.val % 2 = 1`. -/
theorem mem_immZSet_iff {n d : Nat} (π : Fin (d + 1) → Fin n) (p : Fin d) :
    pathVar π p ∈ immZSet π ↔ p.val % 2 = 1 := by
  simp only [immZSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p', hp', hpath⟩
    have hinj := immVar_inj.mp hpath
    rw [← hinj.1]
    exact hp'
  · intro hp
    exact ⟨p, hp, rfl⟩

/-- Every element of `immYSet π` has even layer index. -/
theorem layer_mod_two_of_mem_immYSet {n d : Nat} {π : Fin (d + 1) → Fin n}
    {v : Fin (d * (n * n))} (hv : v ∈ immYSet π) : (immVarLayer v).val % 2 = 0 := by
  obtain ⟨p, hp⟩ := Finset.mem_image.mp hv
  have hp0 : p.val % 2 = 0 := (Finset.mem_filter.mp hp.1).2
  rw [← hp.2, pathVar, immVarLayer_immVar]
  exact hp0

/-- Every element of `immZSet π` has odd layer index. -/
theorem layer_mod_two_of_mem_immZSet {n d : Nat} {π : Fin (d + 1) → Fin n}
    {v : Fin (d * (n * n))} (hv : v ∈ immZSet π) : (immVarLayer v).val % 2 = 1 := by
  obtain ⟨p, hp⟩ := Finset.mem_image.mp hv
  have hp1 : p.val % 2 = 1 := (Finset.mem_filter.mp hp.1).2
  rw [← hp.2, pathVar, immVarLayer_immVar]
  exact hp1

/-- Under `immSplit n d`, every path monomial `pathExp π` maps to `pqExp (immYSet π) (immZSet π)`. -/
theorem mapDomain_immSplit_pathExp {n d : Nat} (π : Fin (d + 1) → Fin n) :
    (pathExp π).mapDomain (immSplit n d) = pqExp (immYSet π) (immZSet π) := by
  ext w
  rcases eq_yVar_or_zVar w with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [pqExp_yVar]
    by_cases hu0 : (immVarLayer u).val % 2 = 0
    · have himm : immSplit n d u = yVar u := by simp [immSplit, hu0]
      rw [← himm, Finsupp.mapDomain_apply_of_injective (immSplit_injective n d)]
      obtain ⟨p, i, j, rfl⟩ := exists_immVar u
      rw [immVarLayer_immVar] at hu0
      rw [pathExp_apply]
      have hm : (immVar p i j ∈ immYSet π) ↔ (π p.castSucc = i ∧ π p.succ = j) := by
        constructor
        · intro hmem
          obtain ⟨p', hp', hpath⟩ := Finset.mem_image.mp hmem
          obtain ⟨rfl, hi, hj⟩ := immVar_inj.mp hpath
          exact ⟨hi, hj⟩
        · rintro ⟨rfl, rfl⟩
          exact (mem_immYSet_iff π p).mpr hu0
      by_cases h1 : π p.castSucc = i ∧ π p.succ = j
      · simp [h1, hm.mpr h1]
      · have hnot : immVar p i j ∉ immYSet π := fun hh => h1 (hm.mp hh)
        simp [h1, hnot]
    · have hnotY : u ∉ immYSet π := fun h => hu0 (layer_mod_two_of_mem_immYSet h)
      rw [ite_eq_right hnotY]
      by_contra hnz
      have hmem := Finsupp.mem_support_iff.mpr hnz
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
      unfold immSplit at hx
      by_cases hx0 : (immVarLayer x).val % 2 = 0
      · simp only [hx0, ↓reduceIte] at hx
        obtain rfl := yVar_injective _ _ hx
        exact hu0 hx0
      · simp only [hx0, ↓reduceIte] at hx
        exact yVar_ne_zVar u x hx.symm
  · rw [pqExp_zVar]
    by_cases hu1 : (immVarLayer u).val % 2 = 1
    · have hu0 : (immVarLayer u).val % 2 ≠ 0 := by omega
      have himm : immSplit n d u = zVar u := by simp [immSplit, hu0]
      rw [← himm, Finsupp.mapDomain_apply_of_injective (immSplit_injective n d)]
      obtain ⟨p, i, j, rfl⟩ := exists_immVar u
      rw [immVarLayer_immVar] at hu1
      rw [pathExp_apply]
      have hm : (immVar p i j ∈ immZSet π) ↔ (π p.castSucc = i ∧ π p.succ = j) := by
        constructor
        · intro hmem
          obtain ⟨p', hp', hpath⟩ := Finset.mem_image.mp hmem
          obtain ⟨rfl, hi, hj⟩ := immVar_inj.mp hpath
          exact ⟨hi, hj⟩
        · rintro ⟨rfl, rfl⟩
          exact (mem_immZSet_iff π p).mpr hu1
      by_cases h1 : π p.castSucc = i ∧ π p.succ = j
      · simp [h1, hm.mpr h1]
      · have hnot : immVar p i j ∉ immZSet π := fun hh => h1 (hm.mp hh)
        simp [h1, hnot]
    · have hnotZ : u ∉ immZSet π := fun h => hu1 (layer_mod_two_of_mem_immZSet h)
      rw [ite_eq_right hnotZ]
      by_contra hnz
      have hmem := Finsupp.mem_support_iff.mpr hnz
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
      unfold immSplit at hx
      by_cases hx0 : (immVarLayer x).val % 2 = 0
      · simp only [hx0, ↓reduceIte] at hx
        exact yVar_ne_zVar x u hx
      · simp only [hx0, ↓reduceIte] at hx
        obtain rfl := zVar_injective _ _ hx
        exact hu1 (by omega)

/-- Endpoint-fixed `IMM` paths from vertex `i₀` to vertex `j₀`. -/
def IMMPathFromTo (n d : Nat) (i₀ j₀ : Fin n) : Type :=
  { π : Fin (d + 1) → Fin n // π 0 = i₀ ∧ π (Fin.last d) = j₀ }

instance (n d : Nat) (i₀ j₀ : Fin n) : Fintype (IMMPathFromTo n d i₀ j₀) := by
  unfold IMMPathFromTo
  infer_instance

instance (n d : Nat) (i₀ j₀ : Fin n) : DecidableEq (IMMPathFromTo n d i₀ j₀) := by
  unfold IMMPathFromTo
  infer_instance

/-- **Row-Set Injectivity (`Y`-part):** On paths with fixed endpoints `(i₀, j₀)`,
`π ↦ immYSet π` is injective (over both even and odd `d`). -/
theorem immYSet_injective_of_endpoints {n d : Nat} {i₀ j₀ : Fin n}
    {π π' : Fin (d + 1) → Fin n}
    (hπ : π 0 = i₀ ∧ π (Fin.last d) = j₀)
    (hπ' : π' 0 = i₀ ∧ π' (Fin.last d) = j₀)
    (hY : immYSet π = immYSet π') : π = π' := by
  funext k
  by_cases hk0 : k.val = 0
  · have hkz : k = 0 := Fin.ext hk0
    subst hkz; exact hπ.1.trans hπ'.1.symm
  · by_cases hkd : k.val = d
    · have hkl : k = Fin.last d := Fin.ext hkd
      subst hkl; exact hπ.2.trans hπ'.2.symm
    · have hklt : k.val < d := by omega
      by_cases hkpar : k.val % 2 = 0
      · let p : Fin d := ⟨k.val, hklt⟩
        have hmem : pathVar π p ∈ immYSet π' := hY ▸ (mem_immYSet_iff π p).mpr hkpar
        obtain ⟨p', _, hpath⟩ := Finset.mem_image.mp hmem
        obtain ⟨rfl, hleft, _⟩ := immVar_inj.mp hpath
        have hp : p.castSucc = k := Fin.ext rfl
        rw [← hp, hleft]
      · have hprev : k.val - 1 < d := by omega
        let p : Fin d := ⟨k.val - 1, hprev⟩
        have hp_par : p.val % 2 = 0 := by dsimp only [p]; omega
        have hmem : pathVar π p ∈ immYSet π' := hY ▸ (mem_immYSet_iff π p).mpr hp_par
        obtain ⟨p', _, hpath⟩ := Finset.mem_image.mp hmem
        obtain ⟨rfl, _, hright⟩ := immVar_inj.mp hpath
        have hp : p.succ = k := Fin.ext (by dsimp only [p, Fin.val_succ]; omega)
        rw [← hp, hright]

/-- **Column-Set Injectivity (`Z`-part):** On paths with fixed endpoints `(i₀, j₀)`,
`π ↦ immZSet π` is injective (over both even and odd `d`). -/
theorem immZSet_injective_of_endpoints {n d : Nat} {i₀ j₀ : Fin n}
    {π π' : Fin (d + 1) → Fin n}
    (hπ : π 0 = i₀ ∧ π (Fin.last d) = j₀)
    (hπ' : π' 0 = i₀ ∧ π' (Fin.last d) = j₀)
    (hZ : immZSet π = immZSet π') : π = π' := by
  funext k
  by_cases hk0 : k.val = 0
  · have hkz : k = 0 := Fin.ext hk0
    subst hkz; exact hπ.1.trans hπ'.1.symm
  · by_cases hkd : k.val = d
    · have hkl : k = Fin.last d := Fin.ext hkd
      subst hkl; exact hπ.2.trans hπ'.2.symm
    · have hklt : k.val < d := by omega
      by_cases hkpar : k.val % 2 = 1
      · let p : Fin d := ⟨k.val, hklt⟩
        have hmem : pathVar π p ∈ immZSet π' := hZ ▸ (mem_immZSet_iff π p).mpr hkpar
        obtain ⟨p', _, hpath⟩ := Finset.mem_image.mp hmem
        obtain ⟨rfl, hleft, _⟩ := immVar_inj.mp hpath
        have hp : p.castSucc = k := Fin.ext rfl
        rw [← hp, hleft]
      · have hk_ge2 : 2 ≤ k.val := by omega
        let p : Fin d := ⟨k.val - 1, by omega⟩
        have hp_par : p.val % 2 = 1 := by dsimp only [p]; omega
        have hmem : pathVar π p ∈ immZSet π' := hZ ▸ (mem_immZSet_iff π p).mpr hp_par
        obtain ⟨p', _, hpath⟩ := Finset.mem_image.mp hmem
        obtain ⟨rfl, _, hright⟩ := immVar_inj.mp hpath
        have hp : p.succ = k := Fin.ext (by dsimp only [p, Fin.val_succ]; omega)
        rw [← hp, hright]

/-- Cardinality of endpoint-fixed `d`-step paths in `Fin n` is `n ^ (d - 1)` for `1 ≤ d`. -/
theorem card_immPathFromTo {n d : Nat} (hd : 1 ≤ d) (i₀ j₀ : Fin n) :
    Fintype.card (IMMPathFromTo n d i₀ j₀) = n ^ (d - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp only [Nat.succ_sub_one]
  let e : IMMPathFromTo n (k + 1) i₀ j₀ ≃ (Fin k → Fin n) :=
    { toFun := fun π m => π.1 m.castSucc.succ
      invFun := fun f =>
        ⟨fun q => if h0 : q.val = 0 then i₀ else if hk : q.val = k + 1 then j₀
            else f ⟨q.val - 1, by omega⟩,
          by simp,
          by simp [Fin.last]⟩
      left_inv := fun π => Subtype.ext (funext fun q => by
        dsimp only
        by_cases h0 : q.val = 0
        · have hqz : q = 0 := Fin.ext h0
          rw [dite_eq_left h0, hqz, π.2.1]
        · by_cases hk : q.val = k + 1
          · have hql : q = Fin.last (k + 1) := Fin.ext hk
            rw [dite_eq_right h0, dite_eq_left hk, hql, π.2.2]
          · rw [dite_eq_right h0, dite_eq_right hk]
            have hq : (⟨q.val - 1, by omega⟩ : Fin k).castSucc.succ = q :=
              Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
            rw [hq])
      right_inv := fun f => funext fun m => by
        dsimp only
        have hm : (m : Nat) < k := m.isLt
        rw [dite_eq_right (by simp),
            dite_eq_right (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)]
        exact congrArg f (Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc,
          Nat.add_sub_cancel])) }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Injectivity of `pqExp` in both variable-subset arguments. -/
private theorem pqExp_inj {mY mZ : Nat} {A P : Finset (Fin mY)} {B Q : Finset (Fin mZ)}
    (h : pqExp A B = pqExp P Q) : A = P ∧ B = Q := by
  constructor
  · ext i
    have hv := DFunLike.congr_fun h (yVar i)
    simp only [pqExp_yVar] at hv
    by_cases ha : i ∈ A <;> by_cases hp : i ∈ P <;> simp_all
  · ext j
    have hv := DFunLike.congr_fun h (zVar j)
    simp only [pqExp_zVar] at hv
    by_cases hb : j ∈ B <;> by_cases hq : j ∈ Q <;> simp_all

/-- Coefficient matrix entry of the multilinear monomial `pqExp A B`. -/
private theorem polyCoeffEntry_monomial_pqExp_one {F : Type} [CommSemiring F] {mY mZ : Nat}
    (A : Finset (Fin mY)) (B : Finset (Fin mZ)) (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) :
    polyCoeffEntry (MvPolynomial.monomial (pqExp A B) (1 : F)) P Q =
      if P = A ∧ Q = B then 1 else 0 := by
  classical
  have hml : IsMultilinear (MvPolynomial.monomial (pqExp A B) (1 : F)) := by
    intro μ hμ v
    have hmem := MvPolynomial.support_monomial_subset hμ
    rw [Finset.mem_singleton] at hmem
    subst hmem
    rcases eq_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [pqExp_yVar]; split_ifs <;> omega
    · rw [pqExp_zVar]; split_ifs <;> omega
  rw [polyCoeffEntry_of_multilinear hml, MvPolynomial.coeff_monomial]
  by_cases h : A = P ∧ B = Q
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have hne : pqExp A B ≠ pqExp P Q := fun heq => h (pqExp_inj heq)
    rw [ite_eq_right hne, ite_eq_right (fun hp => h ⟨hp.1.symm, hp.2.symm⟩), map_zero]

/-- Exact evaluation formula for `substMatrix S` on any matrix-product entry `(i₀, j₀)` under
`immSplit n d`. -/
theorem substMatrix_immEntry_apply {F : Type} [CommSemiring F] {n d : Nat}
    (S : Fin ((d * (n * n)) + (d * (n * n))) → F) (i₀ j₀ : Fin n)
    (P Q : Finset (Fin (d * (n * n)))) :
    substMatrix S (MvPolynomial.rename (immSplit n d)
        ((List.ofFn (genMat F n d)).prod i₀ j₀)) P Q =
      if ∃ π : IMMPathFromTo n d i₀ j₀, P = immYSet π.1 ∧ Q = immZSet π.1 then 1 else 0 := by
  classical
  have hprod : (List.ofFn (genMat F n d)).prod i₀ j₀ =
      ∑ π : Fin (d + 1) → Fin n,
        if π 0 = i₀ ∧ π (Fin.last d) = j₀ then MvPolynomial.monomial (pathExp π) (1 : F) else 0 := by
    rw [list_ofFn_prod_apply]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [prod_genMat_eq_monomial]
  rw [hprod, map_sum]
  simp only [substMatrix, Matrix.of_apply]
  have hlin : ∀ (s : Finset (Fin (d + 1) → Fin n))
      (g : (Fin (d + 1) → Fin n) → MvPolynomial (Fin ((d * (n * n)) + (d * (n * n)))) F),
      polyCoeffEntry (∑ π ∈ s, g π) P Q = ∑ π ∈ s, polyCoeffEntry (g π) P Q := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, polyCoeffEntry_add, ih, Finset.sum_insert ha]
  rw [hlin, map_sum]
  have hterm : ∀ π : Fin (d + 1) → Fin n,
      MvPolynomial.eval S (polyCoeffEntry (MvPolynomial.rename (immSplit n d)
        (if π 0 = i₀ ∧ π (Fin.last d) = j₀ then
          MvPolynomial.monomial (pathExp π) (1 : F) else 0)) P Q) =
      if (π 0 = i₀ ∧ π (Fin.last d) = j₀) ∧ P = immYSet π ∧ Q = immZSet π then (1 : F) else 0 := by
    intro π
    by_cases hπ : π 0 = i₀ ∧ π (Fin.last d) = j₀
    · rw [ite_eq_left hπ, MvPolynomial.rename_monomial, mapDomain_immSplit_pathExp,
        polyCoeffEntry_monomial_pqExp_one]
      by_cases hPQ : P = immYSet π ∧ Q = immZSet π
      · rw [ite_eq_left hPQ, ite_eq_left ⟨hπ, hPQ⟩, map_one]
      · rw [ite_eq_right hPQ, ite_eq_right (fun h => hPQ h.2), map_zero]
    · rw [ite_eq_right hπ, map_zero, polyCoeffEntry_zero, map_zero,
        ite_eq_right (fun h => hπ h.1)]
  simp_rw [hterm]
  by_cases hex : ∃ π : IMMPathFromTo n d i₀ j₀, P = immYSet π.1 ∧ Q = immZSet π.1
  · rw [ite_eq_left hex]
    obtain ⟨p₀, hP₀, hQ₀⟩ := hex
    rw [Finset.sum_eq_single p₀.1]
    · exact ite_eq_left ⟨p₀.2, hP₀, hQ₀⟩
    · intro π _ hne
      rw [ite_eq_right]
      rintro ⟨hπ, hP, _⟩
      exact hne (immYSet_injective_of_endpoints hπ p₀.2 (hP.symm.trans hP₀))
    · intro h; exact absurd (Finset.mem_univ p₀.1) h
  · rw [ite_eq_right hex]
    refine Finset.sum_eq_zero fun π _ => ?_
    rw [ite_eq_right]
    rintro ⟨hπ, hP, hQ⟩
    exact hex ⟨⟨π, hπ⟩, hP, hQ⟩

/-- **Appendix A (`Lemma A.1`, Part 1) & Generalized `Lemma 4.2`:**
For every commutative field `[Field F]`, `n ≥ 1`, `d ≥ 1`, substitution `S`, and entry `(i₀, j₀)`,
the substituted coefficient matrix of `(∏_{p < d} A_p)_{i₀, j₀}` under `immSplit n d` has
exact rank `n ^ (d - 1)`. -/
theorem immEntry_substMatrix_rank_eq {F : Type} [Field F] {n d : Nat}
    (hd : 1 ≤ d) (S : Fin ((d * (n * n)) + (d * (n * n))) → F) (i₀ j₀ : Fin n) :
    (substMatrix S (MvPolynomial.rename (immSplit n d)
      ((List.ofFn (genMat F n d)).prod i₀ j₀))).rank = n ^ (d - 1) := by
  classical
  let M := substMatrix S (MvPolynomial.rename (immSplit n d)
    ((List.ofFn (genMat F n d)).prod i₀ j₀))
  let R : Finset (Finset (Fin (d * (n * n)))) :=
    Finset.univ.image (fun π : IMMPathFromTo n d i₀ j₀ => immYSet π.1)
  let C : Finset (Finset (Fin (d * (n * n)))) :=
    Finset.univ.image (fun π : IMMPathFromTo n d i₀ j₀ => immZSet π.1)
  have hle : M.rank ≤ n ^ (d - 1) := by
    refine (matrix_rank_le_support_min M R C ?_).trans ?_
    · intro P Q hne
      rw [show M = substMatrix S (MvPolynomial.rename (immSplit n d)
          ((List.ofFn (genMat F n d)).prod i₀ j₀)) from rfl,
        substMatrix_immEntry_apply S i₀ j₀ P Q] at hne
      by_cases hex : ∃ π : IMMPathFromTo n d i₀ j₀, P = immYSet π.1 ∧ Q = immZSet π.1
      · obtain ⟨π, rfl, rfl⟩ := hex
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ π),
               Finset.mem_image_of_mem _ (Finset.mem_univ π)⟩
      · rw [ite_eq_right hex] at hne
        exact absurd rfl hne
    · refine (min_le_left _ _).trans ?_
      exact Finset.card_image_le.trans (by rw [Finset.card_univ, card_immPathFromTo hd i₀ j₀])
  have hge : n ^ (d - 1) ≤ M.rank := by
    let U : Matrix (IMMPathFromTo n d i₀ j₀) (Finset (Fin (d * (n * n)))) F :=
      Matrix.of fun π P => if P = immYSet π.1 then 1 else 0
    let V : Matrix (Finset (Fin (d * (n * n)))) (IMMPathFromTo n d i₀ j₀) F :=
      Matrix.of fun Q π => if Q = immZSet π.1 then 1 else 0
    have hmul : U * M * V = 1 := by
      ext p₁ p₂
      simp only [Matrix.mul_apply, U, M, V, Matrix.of_apply, Matrix.one_apply]
      have hmid : ∀ Q : Finset (Fin (d * (n * n))),
          (∑ P : Finset (Fin (d * (n * n))),
            (if P = immYSet p₁.1 then (1 : F) else 0) *
              substMatrix S (MvPolynomial.rename (immSplit n d)
                ((List.ofFn (genMat F n d)).prod i₀ j₀)) P Q) =
          if Q = immZSet p₁.1 then 1 else 0 := by
        intro Q
        rw [Finset.sum_eq_single (immYSet p₁.1)]
        · simp only [↓reduceIte, one_mul, substMatrix_immEntry_apply S i₀ j₀]
          by_cases hQ : Q = immZSet p₁.1
          · rw [ite_eq_left hQ, ite_eq_left ⟨p₁, rfl, hQ⟩]
          · rw [ite_eq_right hQ, ite_eq_right]
            rintro ⟨π, hP, rfl⟩
            exact hQ (congrArg immZSet
              (immYSet_injective_of_endpoints π.2 p₁.2 hP.symm))
        · intro P _ hP
          rw [ite_eq_right hP, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hmid]
      rw [Finset.sum_eq_single (immZSet p₁.1)]
      · by_cases heq : p₁ = p₂
        · subst heq; simp
        · have hZne : immZSet p₁.1 ≠ immZSet p₂.1 := fun h =>
            heq (Subtype.ext (immZSet_injective_of_endpoints p₁.2 p₂.2 h))
          simp [heq, hZne]
      · intro Q _ hQ
        rw [ite_eq_right hQ, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hr1 : (1 : Matrix (IMMPathFromTo n d i₀ j₀) (IMMPathFromTo n d i₀ j₀) F).rank =
        n ^ (d - 1) := by
      rw [Matrix.rank_one, card_immPathFromTo hd i₀ j₀]
    calc n ^ (d - 1)
        = (U * M * V).rank := by rw [hmul, hr1]
      _ ≤ (U * M).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := matrix_rank_mul_le_right _ _
  exact le_antisymm hle hge

/-- **Appendix A (`Lemma A.1`, Part 2, Disjoint Nonzero Columns for Even `d`):**
When `d = 2 * d'` (`1 ≤ d'`), for any `i₀ : Fin n` and `j₀ ≠ j₁`, no column `Q` has a nonzero
entry in both `substMatrix S (rename (immSplit n (2 * d')) ((List.ofFn (genMat F n (2 * d'))).prod i₀ j₀))`
and `substMatrix S (rename (immSplit n (2 * d')) ((List.ofFn (genMat F n (2 * d'))).prod i₀ j₁))`. -/
theorem immEntry_even_disjoint_cols {F : Type} [CommSemiring F] [Nontrivial F]
    {n d' : Nat} (hd' : 1 ≤ d') (S₁ S₂ : Fin (((2 * d') * (n * n)) + ((2 * d') * (n * n))) → F)
    {i₀ j₀ j₁ : Fin n} (hj : j₀ ≠ j₁) (P₀ P₁ Q : Finset (Fin ((2 * d') * (n * n)))) :
    substMatrix S₁ (MvPolynomial.rename (immSplit n (2 * d'))
        ((List.ofFn (genMat F n (2 * d'))).prod i₀ j₀)) P₀ Q ≠ 0 →
      substMatrix S₂ (MvPolynomial.rename (immSplit n (2 * d'))
        ((List.ofFn (genMat F n (2 * d'))).prod i₀ j₁)) P₁ Q = 0 := by
  rw [substMatrix_immEntry_apply S₁ i₀ j₀ P₀ Q,
      substMatrix_immEntry_apply S₂ i₀ j₁ P₁ Q]
  intro h0
  by_cases hex0 : ∃ p₀ : IMMPathFromTo n (2 * d') i₀ j₀, P₀ = immYSet p₀.1 ∧ Q = immZSet p₀.1
  · obtain ⟨p₀, _, rfl⟩ := hex0
    rw [ite_eq_right]
    rintro ⟨p₁, _, hQ⟩
    let lastP : Fin (2 * d') := ⟨2 * d' - 1, by omega⟩
    have hpar : lastP.val % 2 = 1 := by
      dsimp only [lastP]
      omega
    have hmem : pathVar p₀.1 lastP ∈ immZSet p₁.1 :=
      hQ ▸ (mem_immZSet_iff p₀.1 lastP).mpr hpar
    obtain ⟨p', _, hpath⟩ := Finset.mem_image.mp hmem
    obtain ⟨hp_eq, _, hend⟩ := immVar_inj.mp hpath
    have hsucc0 : p'.succ = Fin.last (2 * d') := Fin.ext (by
      have hv := congrArg Fin.val hp_eq
      dsimp only [lastP] at hv
      simp only [Fin.val_succ, Fin.val_last, hv]
      omega)
    have hsucc1 : lastP.succ = Fin.last (2 * d') := Fin.ext (by
      dsimp only [lastP, Fin.val_succ, Fin.val_last]
      omega)
    rw [hsucc0, hsucc1, p₀.2.2, p₁.2.2] at hend
    exact hj hend.symm
  · rw [ite_eq_right hex0] at h0
    exact False.elim (h0 rfl)

/-- **Lemma 4.2 (`KMS13`):** Over every commutative field `[Field F]`, every `n ≥ 1`, `d ≥ 1`,
and every substitution `S` (in particular `S = 0`),
`rank (substMatrix S (rename (immSplit n d) (immPoly F n d))) = n ^ (d - 1)`. -/
theorem immPoly_substMatrix_rank_eq {F : Type} [Field F] {n d : Nat} [NeZero n] (hd : 1 ≤ d)
    (S : Fin ((d * (n * n)) + (d * (n * n))) → F) :
    (substMatrix S (MvPolynomial.rename (immSplit n d) (immPoly F n d))).rank = n ^ (d - 1) := by
  simpa only [immPoly] using immEntry_substMatrix_rank_eq (F := F) hd S 0 0

/-- Hence `maxRank (rename (immSplit n d) (immPoly F n d)) ≥ n ^ (d - 1)` for all `[Field F]`,
`[NeZero n]`, and `1 ≤ d` (in fact equal to `n ^ (d - 1)`). -/
theorem immPoly_maxRank_eq {F : Type} [Field F] {n d : Nat} [NeZero n] (hd : 1 ≤ d) :
    maxRank (MvPolynomial.rename (immSplit n d) (immPoly F n d)) = n ^ (d - 1) := by
  refine le_antisymm ?_ (le_maxRank_of_subst 0 _ (immPoly_substMatrix_rank_eq hd 0).ge)
  rw [maxRank_le_iff]
  intro S
  rw [immPoly_substMatrix_rank_eq hd S]

end IMMAlternatingSplit

/-! ## Section 3: Homogeneous Depth-3 Lower Bound for `IMM_{n, d}` (`Theorem 4.3`) -/

section Theorem43

/-- **Theorem 4.3 (`KMS13`):** Over **every** commutative field `[Field F]`, every `n ≥ 1`, and
every degree `1 ≤ d`, any homogeneous depth-3 `ΣΠΣ` circuit `Φ : HomogSigmaPiSigma F (d * (n * n)) d`
computing `immPoly F n d` satisfies `n ^ (d - 1) ≤ Φ.size * 2 ^ d` (i.e., `Φ.size ≥ n^(d-1)/2^d`).
By contrast, `imm_in_vp_abp` gives an ABP of size `d * n ^ 2` computing `immPoly F n d`. -/
theorem kms13_homog_depth3_imm_lb (F : Type) [Field F] {n d : Nat} [NeZero n] (hd : 1 ≤ d)
    (Φ : HomogSigmaPiSigma F (d * (n * n)) d) (hΦ : Φ.eval = immPoly F n d) :
    n ^ (d - 1) ≤ Φ.size * 2 ^ d := by
  calc n ^ (d - 1)
      = maxRank (MvPolynomial.rename (immSplit n d) (immPoly F n d)) :=
          (immPoly_maxRank_eq (F := F) hd).symm
    _ = maxRank (MvPolynomial.rename (immSplit n d) Φ.eval) := by rw [hΦ]
    _ ≤ Φ.size * 2 ^ d := homogSigmaPiSigma_maxRank_le (immSplit n d) Φ

/-- **Theorem 4.3 (`SigmaPiSigma` form):** If `C : SigmaPiSigma F (d * (n * n))` is syntactically
homogeneous of degree `d` and computes `immPoly F n d`, then `n ^ (d - 1) ≤ C.size * 2 ^ d`. -/
theorem kms13_sigmaPiSigma_isHomogeneous_imm_lb (F : Type) [Field F] {n d : Nat} [NeZero n]
    (hd : 1 ≤ d) (C : SigmaPiSigma F (d * (n * n)))
    (hhom : sigmaPiSigmaIsHomogeneous C d) (hC : C.toMvPoly = immPoly F n d) :
    n ^ (d - 1) ≤ C.size * 2 ^ d := by
  calc n ^ (d - 1)
      = maxRank (MvPolynomial.rename (immSplit n d) (immPoly F n d)) :=
          (immPoly_maxRank_eq (F := F) hd).symm
    _ = maxRank (MvPolynomial.rename (immSplit n d) C.toMvPoly) := by rw [hC]
    _ ≤ C.size * 2 ^ d := sigmaPiSigma_isHomogeneous_maxRank_le (immSplit n d) C hhom

/-- Combined `VP` (`immABP`) vs. homogeneous depth-3 exponential lower-bound package (`Theorem 4.3`):
over **every** field `F`, `immPoly F n d` is computed by a layered ABP of size `d * n ^ 2` while
every homogeneous depth-3 circuit for it has size at least `n ^ (d - 1) / 2 ^ d`. -/
theorem imm_vp_abp_vs_homog_depth3_lb (F : Type) [Field F] {n d : Nat} [NeZero n] (hd : 1 ≤ d) :
    (∃ A : LayeredABP F (d * (n * n)) n d,
        A.eval 0 0 = immPoly F n d ∧ A.size = d * (n * n) ∧ (immPoly F n d).totalDegree = d) ∧
    (∀ Φ : HomogSigmaPiSigma F (d * (n * n)) d, Φ.eval = immPoly F n d →
        n ^ (d - 1) ≤ Φ.size * 2 ^ d) :=
  ⟨imm_in_vp_abp F n d, fun Φ hΦ => kms13_homog_depth3_imm_lb F hd Φ hΦ⟩

end Theorem43

end PNP.KMS13HomogDepth3AndIMMLB
