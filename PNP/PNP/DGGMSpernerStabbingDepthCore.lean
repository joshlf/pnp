/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.StabbingPlanesLowerBounds
import PNP.FGIPRTWBoundedSPExpLowerBounds
import PNP.RothvossMatchingPolytopeEFLBCore
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DGGM Sperner Antichain & Nullstellensatz Covering Lower Bounds for Stabbing Planes

This module formalizes the two geometric lower-bound frameworks for Stabbing Planes (`SP`)
introduced by Stefan S. Dantchev, Nicola Galesi, Abdul Ghani, and Barnaby Martin (`DGGM`,
*Logical Methods in Computer Science* 20(1):1, 2024, `doi:10.46298/lmcs-20(1:1)2024`,
`arXiv:2102.07622`), together with unconditional exponential `SP` depth-vs-size separations,
polynomial separation against `Tree-CP`, and Chvátal–Gomory (`CG`) rank `1` vs. `n` contrasts:

1. **LYM Inequality, Sperner's Theorem, & The DGGM Antichain Method (`Section 1`):**
   - Proves the exact Lubell–Yamamoto–Meshalkin (`LYM`) inequality
     (`lym_inequality`: `∑_{A ∈ 𝒜} A.card ! * (n - A.card)! ≤ n!`) and Sperner's theorem
     (`sperner_antichain_bound`: `𝒜.card ≤ Nat.choose n (n / 2)`) from first principles via
     disjoint maximal-chain counting over `Equiv.Perm (Fin n)`.
   - Proves the sign-flipped Boolean hyperplane antichain bound
     (`hyperplane_boolean_antichain_bound`): any affine hyperplane `a · x = c` with all nonzero
     coefficients (`∀ i, a i ≠ 0`) covers at most `Nat.choose n (n / 2)` vertices of `{0, 1}^n`.
   - Applies this to half-integral fractional points (`dggm_sperner_slab_antichain_lb`): since
     every integer slab `(b - 1, b)` meets a half-integral cube `{p(x)}` along the single exact
     hyperplane `2 * (a · p(x)) = 2 * b - 1`, any `SlabCover` (or unrestricted `SP` refutation)
     using full-support queries satisfies `ℱ.card ≤ cover.length * Nat.choose m (m / 2)`.

2. **Boolean Combinatorial Nullstellensatz, Alon–Füredi Hypercube Covering, & The DGGM Covering
   Method (`Section 2`):**
   - Formalizes multilinear rational polynomials `MLPoly n` with exact evaluation, degree bounds,
     and multilinear product modulo `x_i^2 = x_i`.
   - Proves unconditionally (`boolean_combinatorial_nullstellensatz`): every nonzero multilinear
     polynomial `P` of degree `≤ d` is nonzero on at least `2 ^ (n - d)` vertices of `{0, 1}^n`.
   - Deduces the **Alon–Füredi Hypercube Covering Theorem** (`alon_furedi_hypercube_covering`,
     `alon_furedi_punctured_cube_lb`): any family of `k` affine hyperplanes missing a vertex `v_0`
     leaves at least `2 ^ (n - k)` vertices of `{0, 1}^n` uncovered; hence covering
     `{0, 1}^n \ {v_0}` requires `n ≤ k` hyperplanes (and any vanishing polynomial nonzero at
     `v_0` has Nullstellensatz degree `≥ n`).
   - Proves the **DGGM Covering Method for Unrestricted `SP` & DAG-Like Slab Covers**
     (`dggm_covering_unrestricted_sp_lb`): whenever `FracSol (cnfToPolySystem cnf)` contains an
     affine punctured half-integral `m`-cube `{p(x) | x ∈ {0, 1}^m \ {0}}` with integral origin
     `p(0) ∈ ℤ^n`, EVERY arbitrary-coefficient `SlabCover` has size `≥ m`, and every unrestricted
     `StabbingPlanesProof cnf` satisfies `m ≤ spInternalNodes π` and `2 * m + 1 ≤ spSize π`.

3. **Explicit Polynomial-Size CNF Witnessing `O(log m)` `SP` Depth vs. `Ω(m)` Slab-Cover Size
   (`Section 3`):**
   - Defines `atMostOneAndAtLeastTwoCNF N` (`N` variables, `N * (N - 1) / 2 + N = O(N^2)` clauses),
     proves unsatisfiability (`atMostOneAndAtLeastTwoCNF_unsat`), and embeds the punctured
     half-integral `m`-cube into `FracSol (cnfToPolySystem (atMostOneAndAtLeastTwoCNF (3 * m)))`.
   - Applies `dggm_covering_unrestricted_sp_lb` to prove `m ≤ spInternalNodes π` (and
     `2 * m + 1 ≤ spSize π`) for every unrestricted `SP` refutation (`atMostOneAndAtLeastTwo_sp_lb`).
   - Constructs an explicit `O(log m)`-depth `StabbingPlanesProof` via recursive halving
     (`atMostOneAndAtLeastTwo_sp_log_depth`: `spDepth π ≤ 2 * Nat.log 2 (3 * m) + 3`), proving an
     unconditional exponential separation between `SP` depth (`O(log m)`) and `SP` slab-cover size
     (`Ω(m)`) on a single explicit polynomial-size CNF.

4. **Polynomial Separation vs. `Tree-CP` & `CG`-Rank `1` vs. `n` Contrast (`Section 4`):**
   - Synthesizes `TreeCP ⊊_p SP` (`FGIPRTWBoundedSPExpLowerBounds.sp_p_simulates_treeCP`,
     `treeCP_cannot_p_simulate_sp`), `CG`-rank `= 1` on `PM(K_6)`
     (`RothvossMatchingPolytopeEFLBCore.fracMatchingSystem_cgRank_eq_one_K6`) vs. exact linear
     `CG`-rank `= n - 1` on `allCubeCNF n` and `unsatParityCNF n` (`ChvatalGomoryRankBounds`),
     and `Ω(n ^ 2)` `CG`-rank vs. `O(n)` `SP` depth on `completeGraph n` Tseitin
     (`dggm_sp_depth_treecp_and_cg_rank_synthesis`).

## Scope & Literature Attribution

- Stefan S. Dantchev, Nicola Galesi, Abdul Ghani, and Barnaby Martin, *Depth lower bounds in
  Stabbing Planes for combinatorial principles*, *Logical Methods in Computer Science* 20(1):1,
  2024 (`doi:10.46298/lmcs-20(1:1)2024`, `arXiv:2102.07622`).
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`ExtendedFormulation/*` and `EdgeCSP/Blossom/*`).
- All theorems in this module are proved unconditionally from first principles without custom
  axioms or undischarged hypotheses.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DGGMSpernerStabbingDepthCore

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.DAGResolutionWidthSize (tseitinCNF)
open PNP.BussFregePHP (PSimulates)
open PNP.BoundedDepthFregeAndInterpolation (CPLineq CPProof clauseToCPLineq)
open PNP.ChvatalGomoryRankCore (PolySystem cnfToPolySystem cpLhsQ cpHoldsQ InUnitCube FracSol
  CGPolytope CGClosure CGRankAtLeast ratSum ratSum_nil ratSum_cons ratSum_add
  ratSum_congr ratSum_mul_left ratSum_const ratSum_zero ratSum_single_of_nodup)
open PNP.ChvatalGomoryRankBounds (allCubeCNF unsatParityCNF allCubeCNF_cgRank_exact
  unsatParityCNF_cgRank_exact completeGraph completeOddCharge)
open PNP.TreeCPCommunicationCore (treeCPSystem)
open PNP.StabbingPlanes
open PNP.FGIPRTWBoundedSPExpLowerBounds (sp_p_simulates_treeCP treeCP_cannot_p_simulate_sp)
open PNP.RothvossMatchingPolytopeEFLBCore (blossomCutIneq k6Tri012 fracMatchingSystem
  twoTrianglesHalf fracMatchingSystem_cgRank_eq_one_K6 blossomCutIneq_in_cgClosure_one)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append
  intSum_congr intSum_add intSum_const)

/-! ## Section 1: LYM Inequality, Sperner's Theorem, & The DGGM Antichain Method -/

/-- A subset family `𝒜 : Finset (Finset (Fin n))` is an **antichain** (Sperner family) if no
distinct members satisfy `A ⊆ B`. -/
def IsAntichain {n : Nat} (𝒜 : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → ¬ (A ⊆ B)

/-- The set of permutations `σ : Equiv.Perm (Fin n)` whose first `A.card` outputs equal `A`. -/
noncomputable def permPrefix {n : Nat} (A : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ i : Fin n, i.val < A.card → σ i ∈ A

-- Helper: distinct members of an antichain have disjoint `permPrefix` sets.
private theorem permPrefix_disjoint_of_antichain {n : Nat} {A B : Finset (Fin n)}
    (hAB : ¬ (A ⊆ B)) (hBA : ¬ (B ⊆ A)) :
    Disjoint (permPrefix A) (permPrefix B) := by
  rw [Finset.disjoint_left]
  intro σ hA hB
  have hAp := (Finset.mem_filter.mp hA).2
  have hBp := (Finset.mem_filter.mp hB).2
  have hbijA : ∀ x ∈ A, (σ.symm x).val < A.card := by
    let img := (Finset.univ.filter fun i : Fin n => i.val < A.card).image σ
    have himg_sub : img ⊆ A := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact hAp i (Finset.mem_filter.mp hi).2
    have hcard_lt : (Finset.univ.filter fun i : Fin n => i.val < A.card).card = A.card := by
      have hle : A.card ≤ n := by
        have := Finset.card_le_univ A; rwa [Fintype.card_fin] at this
      have hbij : (Finset.univ.filter fun i : Fin n => i.val < A.card) =
          (Finset.univ : Finset (Fin A.card)).image (fun j : Fin A.card => (⟨j.val, by omega⟩ : Fin n)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
      have hinjA : Function.Injective (fun j : Fin A.card => (⟨j.val, by omega⟩ : Fin n)) :=
        fun a b h => Fin.ext (congrArg (Fin.val (n := n)) h)
      rw [hbij, Finset.card_image_of_injective _ hinjA]
      simp
    have himg_card : img.card = A.card := by
      dsimp only [img]
      rw [Finset.card_image_of_injective _ σ.injective, hcard_lt]
    have himg_eq : img = A := Finset.eq_of_subset_of_card_le himg_sub (by omega)
    intro x hx
    rw [← himg_eq] at hx
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
    have hinv : σ.symm x = i := by rw [← hix, Equiv.symm_apply_apply]
    rw [hinv]
    exact (Finset.mem_filter.mp hi).2
  have hbijB : ∀ x ∈ B, (σ.symm x).val < B.card := by
    let img := (Finset.univ.filter fun i : Fin n => i.val < B.card).image σ
    have himg_sub : img ⊆ B := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact hBp i (Finset.mem_filter.mp hi).2
    have hcard_lt : (Finset.univ.filter fun i : Fin n => i.val < B.card).card = B.card := by
      have hle : B.card ≤ n := by
        have := Finset.card_le_univ B; rwa [Fintype.card_fin] at this
      have hbij : (Finset.univ.filter fun i : Fin n => i.val < B.card) =
          (Finset.univ : Finset (Fin B.card)).image (fun j : Fin B.card => (⟨j.val, by omega⟩ : Fin n)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
      have hinjB : Function.Injective (fun j : Fin B.card => (⟨j.val, by omega⟩ : Fin n)) :=
        fun a b h => Fin.ext (congrArg (Fin.val (n := n)) h)
      rw [hbij, Finset.card_image_of_injective _ hinjB]
      simp
    have himg_card : img.card = B.card := by
      dsimp only [img]
      rw [Finset.card_image_of_injective _ σ.injective, hcard_lt]
    have himg_eq : img = B := Finset.eq_of_subset_of_card_le himg_sub (by omega)
    intro x hx
    rw [← himg_eq] at hx
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
    have hinv : σ.symm x = i := by rw [← hix, Equiv.symm_apply_apply]
    rw [hinv]
    exact (Finset.mem_filter.mp hi).2
  by_cases hle : A.card ≤ B.card
  · apply hAB
    intro x hx
    have hlt : (σ.symm x).val < B.card := lt_of_lt_of_le (hbijA x hx) hle
    have := hBp (σ.symm x) hlt
    rwa [Equiv.apply_symm_apply] at this
  · apply hBA
    intro x hx
    have hlt : (σ.symm x).val < A.card := by have := hbijB x hx; omega
    have := hAp (σ.symm x) hlt
    rwa [Equiv.apply_symm_apply] at this

-- Helper: lower bound `A.card ! * (n - A.card)! ≤ (permPrefix A).card` via explicit injection.
private theorem factorial_mul_le_card_permPrefix {n : Nat} (A : Finset (Fin n)) :
    Nat.factorial A.card * Nat.factorial (n - A.card) ≤ (permPrefix A).card := by
  classical
  have hle_n : A.card ≤ n := by
    have := Finset.card_le_univ A; rwa [Fintype.card_fin] at this
  have hcompl_card : (Finset.univ \ A).card = n - A.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    rw [Finset.card_univ, Fintype.card_fin] at h
    omega
  let eA : Fin A.card ≃ { x : Fin n // x ∈ A } := (A.orderIsoOfFin rfl).toEquiv
  let eC : Fin (n - A.card) ≃ { x : Fin n // x ∈ Finset.univ \ A } :=
    ((Finset.univ \ A).orderIsoOfFin hcompl_card).toEquiv
  -- Build an explicit equivalence `Fin n ≃ Fin A.card ⊕ Fin (n - A.card)`.
  let splitFin : Fin n ≃ Fin A.card ⊕ Fin (n - A.card) :=
    { toFun := fun i =>
        if h : i.val < A.card then Sum.inl ⟨i.val, h⟩
        else Sum.inr ⟨i.val - A.card, by omega⟩
      invFun := fun s =>
        match s with
        | Sum.inl j => ⟨j.val, by omega⟩
        | Sum.inr k => ⟨A.card + k.val, by omega⟩
      left_inv := fun i => by
        by_cases h : i.val < A.card
        · simp [h]
        · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp; omega
      right_inv := fun s => by
        cases s with
        | inl j => simp [j.isLt]
        | inr k =>
            have hnot : ¬ (A.card + k.val < A.card) := by omega
            simp only [hnot, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega }
  -- Build an explicit equivalence `Fin A.card ⊕ Fin (n - A.card) ≃ Fin n` via `(eA, eC)`.
  let joinDom : Fin A.card ⊕ Fin (n - A.card) ≃ Fin n :=
    { toFun := fun s =>
        match s with
        | Sum.inl j => (eA j).val
        | Sum.inr k => (eC k).val
      invFun := fun x =>
        if hx : x ∈ A then Sum.inl (eA.symm ⟨x, hx⟩)
        else Sum.inr (eC.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩)
      left_inv := fun s => by
        cases s with
        | inl j =>
            have hm : (eA j).val ∈ A := (eA j).property
            simp [hm]
        | inr k =>
            have hnm : (eC k).val ∉ A := (Finset.mem_sdiff.mp (eC k).property).2
            simp [hnm]
      right_inv := fun x => by
        by_cases hx : x ∈ A
        · simp [hx]
        · simp [hx] }
  let mkPerm : Equiv.Perm (Fin A.card) × Equiv.Perm (Fin (n - A.card)) →
      { σ : Equiv.Perm (Fin n) // σ ∈ permPrefix A } := fun p =>
    ⟨(splitFin.trans (Equiv.sumCongr p.1 p.2)).trans joinDom,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
        simp only [Equiv.trans_apply, splitFin, Equiv.coe_fn_mk, Equiv.sumCongr_apply, joinDom,
          hi, ↓reduceDIte, Sum.map_inl]
        exact (eA (p.1 ⟨i.val, hi⟩)).property⟩⟩
  have hinj : Function.Injective mkPerm := by
    intro p1 p2 heq
    rcases p1 with ⟨τ1, τ2⟩
    rcases p2 with ⟨τ1', τ2'⟩
    have hσ : ((splitFin.trans (Equiv.sumCongr τ1 τ2)).trans joinDom) =
        ((splitFin.trans (Equiv.sumCongr τ1' τ2')).trans joinDom) :=
      congrArg Subtype.val heq
    have hmid : Equiv.sumCongr τ1 τ2 = Equiv.sumCongr τ1' τ2' := by
      ext s
      have h1 := congrArg (fun (e : Equiv.Perm (Fin n)) => e (splitFin.symm s)) hσ
      dsimp only [Equiv.trans_apply] at h1
      rw [Equiv.apply_symm_apply] at h1
      exact joinDom.injective h1
    ext j
    · have h1 := congrArg (fun e => e (Sum.inl j)) hmid
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at h1
      exact congrArg Fin.val h1
    · have h1 := congrArg (fun e => e (Sum.inr j)) hmid
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at h1
      exact congrArg Fin.val h1
  have hcard := Fintype.card_le_of_injective mkPerm hinj
  simpa [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] using hcard

/-- **Lubell–Yamamoto–Meshalkin (`LYM`) Inequality (`lym_inequality`):**
for any antichain `𝒜 : Finset (Finset (Fin n))`,
`∑_{A ∈ 𝒜} A.card ! * (n - A.card)! ≤ n!`. -/
theorem lym_inequality {n : Nat} {𝒜 : Finset (Finset (Fin n))} (hanti : IsAntichain 𝒜) :
    𝒜.sum (fun A => Nat.factorial A.card * Nat.factorial (n - A.card)) ≤ Nat.factorial n := by
  classical
  have hpw : Set.PairwiseDisjoint (𝒜 : Set (Finset (Fin n))) permPrefix := by
    intro A hA B hB hne
    exact permPrefix_disjoint_of_antichain (hanti A hA B hB hne) (hanti B hB A hA hne.symm)
  calc 𝒜.sum (fun A => Nat.factorial A.card * Nat.factorial (n - A.card))
      ≤ 𝒜.sum (fun A => (permPrefix A).card) :=
        Finset.sum_le_sum fun A _ => factorial_mul_le_card_permPrefix A
    _ = (𝒜.biUnion permPrefix).card := (Finset.card_biUnion hpw).symm
    _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = Nat.factorial n := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- **Sperner's Theorem (`sperner_antichain_bound`):**
every antichain `𝒜 : Finset (Finset (Fin n))` has cardinality at most the central binomial
coefficient `Nat.choose n (n / 2)`. -/
theorem sperner_antichain_bound {n : Nat} {𝒜 : Finset (Finset (Fin n))} (hanti : IsAntichain 𝒜) :
    𝒜.card ≤ Nat.choose n (n / 2) := by
  have hlym := lym_inequality hanti
  have hmid_pos : 0 < Nat.factorial (n / 2) * Nat.factorial (n - n / 2) :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hterm : ∀ A ∈ 𝒜,
      Nat.factorial (n / 2) * Nat.factorial (n - n / 2) ≤
        Nat.factorial A.card * Nat.factorial (n - A.card) := by
    intro A _
    have hle_n : A.card ≤ n := by
      have := Finset.card_le_univ A; rwa [Fintype.card_fin] at this
    have hch : Nat.choose n A.card ≤ Nat.choose n (n / 2) := Nat.choose_le_middle A.card n
    have hid1 := Nat.choose_mul_factorial_mul_factorial hle_n
    have hid2 := Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self n 2)
    by_contra hlt
    have hgt : Nat.factorial A.card * Nat.factorial (n - A.card) <
        Nat.factorial (n / 2) * Nat.factorial (n - n / 2) := by omega
    have hch_pos : 0 < Nat.choose n A.card := Nat.choose_pos hle_n
    have hmul1 : Nat.choose n A.card * (Nat.factorial A.card * Nat.factorial (n - A.card)) <
        Nat.choose n A.card * (Nat.factorial (n / 2) * Nat.factorial (n - n / 2)) :=
      Nat.mul_lt_mul_of_pos_left hgt hch_pos
    have hmul2 : Nat.choose n A.card * (Nat.factorial (n / 2) * Nat.factorial (n - n / 2)) ≤
        Nat.choose n (n / 2) * (Nat.factorial (n / 2) * Nat.factorial (n - n / 2)) :=
      Nat.mul_le_mul_right _ hch
    have hmid_eq : Nat.choose n (n / 2) * (Nat.factorial (n / 2) * Nat.factorial (n - n / 2)) =
        Nat.factorial n := by rw [← Nat.mul_assoc, hid2]
    rw [← Nat.mul_assoc, hid1] at hmul1
    rw [hmid_eq] at hmul2
    omega
  have hsum : 𝒜.card * (Nat.factorial (n / 2) * Nat.factorial (n - n / 2)) ≤ Nat.factorial n := by
    calc 𝒜.card * (Nat.factorial (n / 2) * Nat.factorial (n - n / 2))
        = 𝒜.sum (fun _ => Nat.factorial (n / 2) * Nat.factorial (n - n / 2)) := by simp
      _ ≤ 𝒜.sum (fun A => Nat.factorial A.card * Nat.factorial (n - A.card)) :=
          Finset.sum_le_sum hterm
      _ ≤ Nat.factorial n := hlym
  have hid := Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self n 2)
  have hmul : 𝒜.card * (Nat.factorial (n / 2) * Nat.factorial (n - n / 2)) ≤
      Nat.choose n (n / 2) * (Nat.factorial (n / 2) * Nat.factorial (n - n / 2)) := by
    have hmid_eq : Nat.choose n (n / 2) * (Nat.factorial (n / 2) * Nat.factorial (n - n / 2)) =
        Nat.factorial n := by rw [← Nat.mul_assoc, hid]
    rw [hmid_eq]
    exact hsum
  exact Nat.le_of_mul_le_mul_right hmul hmid_pos

/-- **Hyperplane Boolean Antichain Bound (`hyperplane_boolean_antichain_bound`):**
for any rational linear form `a : Fin n → ℚ` with all nonzero coefficients (`∀ i, a i ≠ 0`) and
any target `c : ℚ`, at most `Nat.choose n (n / 2)` Boolean assignments `x : Assignment n` lie on
the hyperplane `∑_i a i * (if x i then 1 else 0) = c`. -/
theorem hyperplane_boolean_antichain_bound {n : Nat} (a : Fin n → ℚ) (c : ℚ)
    (hnz : ∀ i : Fin n, a i ≠ 0) :
    (Finset.univ.filter fun x : Assignment n =>
      Finset.univ.sum (fun i : Fin n => a i * (if x i then (1 : ℚ) else 0)) = c).card ≤
      Nat.choose n (n / 2) := by
  classical
  -- Map `x` to the sign-flipped subset `{i | (0 < a i ∧ x i = true) ∨ (a i < 0 ∧ x i = false)}`.
  let flipSet : Assignment n → Finset (Fin n) := fun x =>
    Finset.univ.filter fun i : Fin n => if 0 < a i then x i = true else x i = false
  have hinj : Function.Injective flipSet := by
    intro x y hxy
    funext i
    have hmem : i ∈ flipSet x ↔ i ∈ flipSet y := by rw [hxy]
    dsimp only [flipSet] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    by_cases hpos : 0 < a i
    · simp only [hpos, ↓reduceIte] at hmem
      cases hx : x i <;> cases hy : y i <;> simp_all
    · simp only [hpos, ↓reduceIte] at hmem
      cases hx : x i <;> cases hy : y i <;> simp_all
  let S := Finset.univ.filter fun x : Assignment n =>
    Finset.univ.sum (fun i : Fin n => a i * (if x i then (1 : ℚ) else 0)) = c
  let 𝒜 := S.image flipSet
  have hanti : IsAntichain 𝒜 := by
    intro A hA B hB hne hsub
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hB
    have hxc := (Finset.mem_filter.mp hxS).2
    have hyc := (Finset.mem_filter.mp hyS).2
    have hterm_le : ∀ i : Fin n,
        a i * (if x i then (1 : ℚ) else 0) ≤ a i * (if y i then (1 : ℚ) else 0) := by
      intro i
      by_cases hpos : 0 < a i
      · cases hx : x i
        · cases hy : y i <;> simp [hpos.le]
        · have hiA : i ∈ flipSet x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hpos, hx]⟩
          have hiB : i ∈ flipSet y := hsub hiA
          have hy : y i = true := by
            have h := (Finset.mem_filter.mp hiB).2; simpa [hpos] using h
          simp [hy]
      · have hneg : a i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hnz i)
        cases hx : x i
        · have hiA : i ∈ flipSet x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hpos, hx]⟩
          have hiB : i ∈ flipSet y := hsub hiA
          have hy : y i = false := by
            have h := (Finset.mem_filter.mp hiB).2; simpa [hpos] using h
          simp [hy]
        · cases hy : y i <;> simp; linarith
    have hex_strict : ∃ i : Fin n,
        a i * (if x i then (1 : ℚ) else 0) < a i * (if y i then (1 : ℚ) else 0) := by
      have hssub : flipSet x ⊂ flipSet y := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
      obtain ⟨i, hiB, hiNotA⟩ := Finset.exists_of_ssubset hssub
      refine ⟨i, ?_⟩
      by_cases hpos : 0 < a i
      · have hy : y i = true := by
          have h := (Finset.mem_filter.mp hiB).2; simpa [hpos] using h
        have hx : x i = false := by
          cases hx' : x i
          · rfl
          · exact False.elim (hiNotA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hpos, hx']⟩))
        simp [hx, hy, hpos]
      · have hneg : a i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hnz i)
        have hy : y i = false := by
          have h := (Finset.mem_filter.mp hiB).2; simpa [hpos] using h
        have hx : x i = true := by
          cases hx' : x i
          · exact False.elim (hiNotA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hpos, hx']⟩))
          · rfl
        simp [hx, hy, hneg]
    obtain ⟨i₀, hi₀⟩ := hex_strict
    have hlt := Finset.sum_lt_sum (fun i _ => hterm_le i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
    linarith
  have hcard_eq : S.card = 𝒜.card := (Finset.card_image_of_injective S hinj).symm
  rw [hcard_eq]
  exact sperner_antichain_bound hanti

/-- Collect the list of all internal slab queries `CPLineq n` appearing in a `StabbingPlanesTree`. -/
def spInternalQueries {n : Nat} : StabbingPlanesTree n → List (CPLineq n)
  | .leaf _ => []
  | .branch q l r => q :: (spInternalQueries l ++ spInternalQueries r)

/-- Number of internal branching nodes (stabbing slabs) in a `StabbingPlanesProof`. -/
def spInternalNodes {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) : Nat :=
  (spInternalQueries π.tree).length

/-- Every internal query in `QueryInTree q t` belongs to `spInternalQueries t`. -/
theorem queryInTree_iff_mem_spInternalQueries {n : Nat} (q : CPLineq n)
    (t : StabbingPlanesTree n) :
    QueryInTree q t ↔ q ∈ spInternalQueries t := by
  induction t with
  | leaf _ => simp [QueryInTree, spInternalQueries]
  | branch q₀ l r ihl ihr =>
      simp only [QueryInTree, spInternalQueries, List.mem_cons, List.mem_append, ihl, ihr, eq_comm]

/-- Exact node-count identity `spSize π = 2 * spInternalNodes π + 1` for every `StabbingPlanesProof`. -/
theorem spSize_eq_two_internal_add_one {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) :
    spSize π = 2 * spInternalNodes π + 1 := by
  have haux : ∀ t : StabbingPlanesTree n, t.nodeCount = 2 * (spInternalQueries t).length + 1 := by
    intro t
    induction t with
    | leaf _ => rfl
    | branch _ l r ihl ihr =>
        simp only [StabbingPlanesTree.nodeCount, spInternalQueries, List.length_cons,
          List.length_append]
        omega
  exact haux π.tree

/-- A **general (possibly DAG-like) Stabbing Planes slab cover** of a polyhedral system `P` is any
finite list `cover : List (CPLineq n)` such that every fractional solution `x ∈ FracSol P` falls
inside the open integer-free slab `(q.rhs - 1, q.rhs)` of at least one `q ∈ cover`. -/
def IsSlabCover {n : Nat} (P : PolySystem n) (cover : List (CPLineq n)) : Prop :=
  ∀ x : Fin n → ℚ, FracSol P x →
    ∃ q ∈ cover, (q.rhs : ℚ) - 1 < cpLhsQ q x ∧ cpLhsQ q x < (q.rhs : ℚ)

/-- Every `StabbingPlanesProof cnf` yields a `SlabCover` of `cnfToPolySystem cnf` of size
`spInternalNodes π` via `sp_fractional_slab_cover`. -/
theorem spProof_yields_slabCover {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) :
    IsSlabCover (cnfToPolySystem cnf) (spInternalQueries π.tree) := by
  intro x hx
  obtain ⟨q, hq, hlo, hhi⟩ := sp_fractional_slab_cover π hx
  exact ⟨q, (queryInTree_iff_mem_spInternalQueries q π.tree).mp hq, hlo, hhi⟩

/-- **DGGM Half-Integral Sperner Antichain Lower Bound (`dggm_sperner_slab_antichain_lb`):**
given an affine half-integral `m`-cube embedding `p : Assignment m → Fin n → ℚ` of the form
`p(x)_v = base_v + ∑_{i : Fin m} (dir i v / 2) * x_i` (`base_v, dir i v ∈ ℤ`), any `SlabCover`
covering `ℱ ⊆ Assignment m` (`∀ x ∈ ℱ, FracSol P (p x)`) whose queries all have nonzero effective
coefficients on every cube direction satisfies `ℱ.card ≤ cover.length * Nat.choose m (m / 2)`. -/
theorem dggm_sperner_slab_antichain_lb {n m : Nat} {P : PolySystem n}
    (base : Fin n → Int) (dir : Fin m → Fin n → Int)
    (p : Assignment m → Fin n → ℚ)
    (hp_eq : ∀ (x : Assignment m) (v : Fin n),
      p x v = (base v : ℚ) +
        Finset.univ.sum (fun i : Fin m => ((dir i v : ℚ) / 2) * (if x i then (1 : ℚ) else 0)))
    (ℱ : Finset (Assignment m)) (hℱ : ∀ x ∈ ℱ, FracSol P (p x))
    (cover : List (CPLineq n)) (hcov : IsSlabCover P cover)
    (hfull : ∀ q ∈ cover, ∀ i : Fin m,
      ratSum (List.finRange n) (fun v => (q.coeffs v : ℚ) * (dir i v : ℚ)) ≠ 0) :
    ℱ.card ≤ cover.length * Nat.choose m (m / 2) := by
  classical
  -- For each query `q`, `cpLhsQ q (p x) ∈ (q.rhs - 1, q.rhs)` forces `∑_i eff(q, i) * x_i = c_q`.
  let eff : CPLineq n → Fin m → ℚ := fun q i =>
    ratSum (List.finRange n) (fun v => (q.coeffs v : ℚ) * (dir i v : ℚ))
  let target : CPLineq n → ℚ := fun q =>
    2 * (q.rhs : ℚ) - 1 - 2 * ratSum (List.finRange n) (fun v => (q.coeffs v : ℚ) * (base v : ℚ))
  have hslab_eq : ∀ (q : CPLineq n) (x : Assignment m),
      (q.rhs : ℚ) - 1 < cpLhsQ q (p x) → cpLhsQ q (p x) < (q.rhs : ℚ) →
      Finset.univ.sum (fun i : Fin m => eff q i * (if x i then (1 : ℚ) else 0)) = target q := by
    intro q x hlo hhi
    -- Express `2 * cpLhsQ q (p x)` as an exact integer!
    let baseI : Int := intSum (List.finRange n) (fun v => q.coeffs v * base v)
    let dirI : Fin m → Int := fun i => intSum (List.finRange n) (fun v => q.coeffs v * dir i v)
    have hbase_cast : (baseI : ℚ) =
        ratSum (List.finRange n) (fun v => (q.coeffs v : ℚ) * (base v : ℚ)) := by
      dsimp only [baseI]; rw [PNP.ChvatalGomoryRankCore.intSum_cast_rat]
      refine ratSum_congr fun v _ => by rw [Int.cast_mul]
    have hdir_cast : ∀ i : Fin m, (dirI i : ℚ) = eff q i := by
      intro i; dsimp only [dirI, eff]; rw [PNP.ChvatalGomoryRankCore.intSum_cast_rat]
      refine ratSum_congr fun v _ => by rw [Int.cast_mul]
    have h2lhs : 2 * cpLhsQ q (p x) =
        2 * (baseI : ℚ) + Finset.univ.sum (fun i : Fin m => eff q i * (if x i then (1 : ℚ) else 0)) := by
      dsimp only [cpLhsQ]
      rw [← ratSum_mul_left]
      have hterm : ∀ v ∈ List.finRange n,
          (2 : ℚ) * ((q.coeffs v : ℚ) * p x v) =
            (2 : ℚ) * ((q.coeffs v : ℚ) * (base v : ℚ)) +
            Finset.univ.sum (fun i : Fin m =>
              ((q.coeffs v : ℚ) * (dir i v : ℚ)) * (if x i then (1 : ℚ) else 0)) := by
        intro v _
        rw [hp_eq x v, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [ratSum_congr hterm, ratSum_add, ratSum_mul_left, ← hbase_cast]
      congr 1
      have hswap : ∀ (L : List (Fin n)),
          ratSum L (fun v => Finset.univ.sum (fun i : Fin m =>
            ((q.coeffs v : ℚ) * (dir i v : ℚ)) * (if x i then (1 : ℚ) else 0))) =
          Finset.univ.sum (fun i : Fin m =>
            ratSum L (fun v => (q.coeffs v : ℚ) * (dir i v : ℚ)) *
              (if x i then (1 : ℚ) else 0)) := by
        intro L
        induction L with
        | nil => simp
        | cons v vs ih =>
            simp only [ratSum_cons, ih, add_mul, Finset.sum_add_distrib]
      exact hswap (List.finRange n)
    let totI : Int := 2 * baseI + Finset.univ.sum (fun i : Fin m => if x i then dirI i else 0)
    have htot_cast : (totI : ℚ) = 2 * cpLhsQ q (p x) := by
      rw [h2lhs]
      dsimp only [totI]
      rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by
        rw [← hdir_cast i]
        cases x i <;> simp
    have hlt1 : ((2 * q.rhs - 2 : Int) : ℚ) < (totI : ℚ) := by
      rw [htot_cast]; push_cast; linarith
    have hlt2 : (totI : ℚ) < ((2 * q.rhs : Int) : ℚ) := by
      rw [htot_cast]; push_cast; linarith
    have hi1 : 2 * q.rhs - 2 < totI := Int.cast_lt.mp hlt1
    have hi2 : totI < 2 * q.rhs := Int.cast_lt.mp hlt2
    have htot_eq : totI = 2 * q.rhs - 1 := by omega
    have hq_eq : (2 : ℚ) * cpLhsQ q (p x) = 2 * (q.rhs : ℚ) - 1 := by
      rw [← htot_cast, htot_eq]; push_cast; ring
    dsimp only [target]
    rw [← hbase_cast]
    linarith
  -- Count `ℱ` by union bound over `cover`.
  have hsub_union : ℱ ⊆ cover.toFinset.biUnion (fun q =>
      Finset.univ.filter fun x : Assignment m =>
        Finset.univ.sum (fun i : Fin m => eff q i * (if x i then (1 : ℚ) else 0)) = target q) := by
    intro x hx
    obtain ⟨q, hq, hlo, hhi⟩ := hcov (p x) (hℱ x hx)
    refine Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hslab_eq q x hlo hhi⟩
  calc ℱ.card
      ≤ (cover.toFinset.biUnion (fun q =>
          Finset.univ.filter fun x : Assignment m =>
            Finset.univ.sum (fun i : Fin m => eff q i * (if x i then (1 : ℚ) else 0)) =
              target q)).card := Finset.card_le_card hsub_union
    _ ≤ cover.toFinset.sum (fun q =>
          (Finset.univ.filter fun x : Assignment m =>
            Finset.univ.sum (fun i : Fin m => eff q i * (if x i then (1 : ℚ) else 0)) =
              target q).card) := Finset.card_biUnion_le
    _ ≤ cover.toFinset.sum (fun _ => Nat.choose m (m / 2)) :=
        Finset.sum_le_sum fun q hq =>
          hyperplane_boolean_antichain_bound (eff q) (target q) (hfull q (List.mem_toFinset.mp hq))
    _ = cover.toFinset.card * Nat.choose m (m / 2) := by simp
    _ ≤ cover.length * Nat.choose m (m / 2) :=
        Nat.mul_le_mul_right _ (List.toFinset_card_le cover)

/-! ## Section 2: Boolean Combinatorial Nullstellensatz & Alon–Füredi Hypercube Covering -/

/-- A multilinear polynomial over `ℚ` on `Fin n`, represented by its coefficient map
`Finset (Fin n) → ℚ` on squarefree monomials `∏_{i ∈ S} x_i`. -/
abbrev MLPoly (n : Nat) := Finset (Fin n) → ℚ

/-- Evaluate a multilinear polynomial `P : MLPoly n` on Boolean assignment `x : Assignment n`. -/
def MLPoly.eval {n : Nat} (P : MLPoly n) (x : Assignment n) : ℚ :=
  Finset.univ.sum fun S : Finset (Fin n) =>
    P S * (if ∀ i ∈ S, x i = true then (1 : ℚ) else 0)

/-- Degree bound `deg(P) ≤ d`: every monomial `S` with nonzero coefficient has `S.card ≤ d`. -/
def MLPoly.DegLe {n : Nat} (P : MLPoly n) (d : Nat) : Prop :=
  ∀ S : Finset (Fin n), P S ≠ 0 → S.card ≤ d

/-- Multilinear constant polynomial `1`. -/
def MLPoly.one (n : Nat) : MLPoly n :=
  fun S => if S = ∅ then 1 else 0

/-- `MLPoly.one n` evaluates to `1` on every Boolean assignment. -/
theorem MLPoly.eval_one {n : Nat} (x : Assignment n) : (MLPoly.one n).eval x = 1 := by
  unfold MLPoly.eval MLPoly.one
  rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
  · simp
  · intro S _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- `MLPoly.one n` has degree `≤ 0`. -/
theorem MLPoly.degLe_one (n : Nat) : (MLPoly.one n).DegLe 0 := by
  intro S hne
  unfold MLPoly.one at hne
  by_cases h : S = ∅
  · subst h; exact Nat.le_refl 0
  · simp [h] at hne

/-- Multilinear affine linear form `∑_i a_i x_i - c` of degree `≤ 1`. -/
noncomputable def MLPoly.linear {n : Nat} (a : Fin n → ℚ) (c : ℚ) : MLPoly n :=
  fun S =>
    if S = ∅ then -c
    else if h : S.card = 1 then a (Finset.card_eq_one.mp h).choose
    else 0

/-- `MLPoly.linear a c` evaluates to `∑_i a_i x_i - c` on every Boolean assignment `x`. -/
theorem MLPoly.eval_linear {n : Nat} (a : Fin n → ℚ) (c : ℚ) (x : Assignment n) :
    (MLPoly.linear a c).eval x =
      Finset.univ.sum (fun i : Fin n => a i * (if x i then (1 : ℚ) else 0)) - c := by
  classical
  unfold MLPoly.eval
  -- Split `Finset.univ` into `{∅}`, singletons `{{i} | i : Fin n}`, and sets of card `≥ 2`.
  have hsingle_val : ∀ i : Fin n, MLPoly.linear a c {i} = a i := by
    intro i
    unfold MLPoly.linear
    have hne : ({i} : Finset (Fin n)) ≠ ∅ := Finset.singleton_ne_empty i
    have h1 : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
    simp only [hne, ↓reduceIte, h1, ↓reduceDIte]
    have hspec := (Finset.card_eq_one.mp h1).choose_spec
    have hi_eq : (Finset.card_eq_one.mp h1).choose = i := by
      have hm : i ∈ ({(Finset.card_eq_one.mp h1).choose} : Finset (Fin n)) := by
        rw [← hspec]; exact Finset.mem_singleton_self i
      exact (Finset.mem_singleton.mp hm).symm
    rw [hi_eq]
  let singletons : Finset (Finset (Fin n)) := Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n)))
  have hzero_outside : ∀ S : Finset (Fin n), S ∉ insert (∅ : Finset (Fin n)) singletons →
      MLPoly.linear a c S * (if ∀ i ∈ S, x i = true then (1 : ℚ) else 0) = 0 := by
    intro S hS
    have hne0 : S ≠ ∅ := fun h => hS (Finset.mem_insert.mpr (Or.inl h))
    have hne1 : S.card ≠ 1 := by
      intro h1
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      exact hS (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
    unfold MLPoly.linear
    simp [hne0, hne1]
  rw [← Finset.sum_subset (Finset.subset_univ (insert ∅ singletons)) (fun S _ hS => hzero_outside S hS)]
  have h0_nin : (∅ : Finset (Fin n)) ∉ singletons := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact Finset.singleton_ne_empty i hi
  rw [Finset.sum_insert h0_nin]
  have h0_term : MLPoly.linear a c ∅ * (if ∀ i ∈ (∅ : Finset (Fin n)), x i = true then (1 : ℚ) else 0) = -c := by
    unfold MLPoly.linear; simp
  have hsing_sum : singletons.sum (fun S =>
      MLPoly.linear a c S * (if ∀ i ∈ S, x i = true then (1 : ℚ) else 0)) =
      Finset.univ.sum (fun i : Fin n => a i * (if x i then (1 : ℚ) else 0)) := by
    dsimp only [singletons]
    rw [Finset.sum_image (fun i _ j _ h => Finset.singleton_injective h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsingle_val i]
    simp
  rw [h0_term, hsing_sum]
  ring

/-- `MLPoly.linear a c` has degree `≤ 1`. -/
theorem MLPoly.degLe_linear {n : Nat} (a : Fin n → ℚ) (c : ℚ) : (MLPoly.linear a c).DegLe 1 := by
  intro S hne
  unfold MLPoly.linear at hne
  by_cases h0 : S = ∅
  · subst h0; simp
  · by_cases h1 : S.card = 1
    · omega
    · simp [h0, h1] at hne

/-- Multilinear product `P * Q` reduced modulo the Boolean relations `x_i^2 = x_i`:
`(P * Q)(T) = ∑_{A, B : A ∪ B = T} P(A) * Q(B)`. -/
def MLPoly.mul {n : Nat} (P Q : MLPoly n) : MLPoly n :=
  fun T =>
    Finset.univ.sum fun A : Finset (Fin n) =>
      Finset.univ.sum fun B : Finset (Fin n) =>
        if A ∪ B = T then P A * Q B else 0

/-- `MLPoly.mul` agrees with pointwise multiplication on every Boolean assignment `x`. -/
theorem MLPoly.eval_mul {n : Nat} (P Q : MLPoly n) (x : Assignment n) :
    (P.mul Q).eval x = P.eval x * Q.eval x := by
  unfold MLPoly.eval MLPoly.mul
  rw [Finset.sum_mul]
  have hrhs : Finset.univ.sum (fun A : Finset (Fin n) =>
      P A * (if ∀ i ∈ A, x i = true then (1 : ℚ) else 0) *
      Finset.univ.sum (fun B : Finset (Fin n) =>
        Q B * (if ∀ i ∈ B, x i = true then (1 : ℚ) else 0))) =
      Finset.univ.sum (fun A : Finset (Fin n) =>
        Finset.univ.sum (fun B : Finset (Fin n) =>
          (P A * Q B) * (if ∀ i ∈ A ∪ B, x i = true then (1 : ℚ) else 0))) := by
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    have hiff : (∀ i ∈ A ∪ B, x i = true) ↔ (∀ i ∈ A, x i = true) ∧ (∀ i ∈ B, x i = true) := by
      simp only [Finset.mem_union]
      exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
        fun ⟨hA, hB⟩ i hi => hi.elim (hA i) (hB i)⟩
    split_ifs with hA hB hAB hAB2 hB2 hAB3 hAB4
    · ring
    · exact False.elim (hAB (hiff.mpr ⟨hA, hB⟩))
    · exact False.elim (hB (hiff.mp hAB2).2)
    · ring
    · exact False.elim (hA (hiff.mp hAB3).1)
    · ring
    · exact False.elim (hA (hiff.mp hAB4).1)
    · ring
  rw [hrhs]
  have hlhs :
      Finset.univ.sum (fun T : Finset (Fin n) =>
        (Finset.univ.sum fun A => Finset.univ.sum fun B => if A ∪ B = T then P A * Q B else 0) *
          (if ∀ i ∈ T, x i = true then (1 : ℚ) else 0)) =
      Finset.univ.sum (fun A : Finset (Fin n) =>
        Finset.univ.sum (fun B : Finset (Fin n) =>
          Finset.univ.sum (fun T : Finset (Fin n) =>
            if A ∪ B = T then (P A * Q B) * (if ∀ i ∈ T, x i = true then (1 : ℚ) else 0) else 0))) := by
    calc Finset.univ.sum (fun T : Finset (Fin n) =>
            (Finset.univ.sum fun A => Finset.univ.sum fun B => if A ∪ B = T then P A * Q B else 0) *
              (if ∀ i ∈ T, x i = true then (1 : ℚ) else 0))
        = Finset.univ.sum (fun T : Finset (Fin n) =>
            Finset.univ.sum fun A => Finset.univ.sum fun B =>
              if A ∪ B = T then (P A * Q B) * (if ∀ i ∈ T, x i = true then (1 : ℚ) else 0) else 0) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
      _ = Finset.univ.sum (fun A => Finset.univ.sum fun T => Finset.univ.sum fun B =>
            if A ∪ B = T then (P A * Q B) * (if ∀ i ∈ T, x i = true then (1 : ℚ) else 0) else 0) :=
          Finset.sum_comm
      _ = Finset.univ.sum (fun A => Finset.univ.sum fun B => Finset.univ.sum fun T =>
            if A ∪ B = T then (P A * Q B) * (if ∀ i ∈ T, x i = true then (1 : ℚ) else 0) else 0) := by
          refine Finset.sum_congr rfl fun A _ => Finset.sum_comm
  rw [hlhs]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  simp

/-- Multilinear multiplication adds degree bounds: `deg(P * Q) ≤ d₁ + d₂`. -/
theorem MLPoly.degLe_mul {n d₁ d₂ : Nat} {P Q : MLPoly n}
    (hP : P.DegLe d₁) (hQ : Q.DegLe d₂) : (P.mul Q).DegLe (d₁ + d₂) := by
  intro T hT
  by_contra hgt
  apply hT
  unfold MLPoly.mul
  refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
  split_ifs with hAB
  · by_cases hPA : P A = 0
    · rw [hPA, zero_mul]
    · by_cases hQB : Q B = 0
      · rw [hQB, mul_zero]
      · exfalso
        have h1 := hP A hPA
        have h2 := hQ B hQB
        have h3 : T.card ≤ A.card + B.card := by
          rw [← hAB]; exact Finset.card_union_le A B
        omega
  · rfl

/-- Product of a list of multilinear polynomials in `MLPoly n`. -/
def MLPoly.listProd {n : Nat} : List (MLPoly n) → MLPoly n
  | [] => MLPoly.one n
  | P :: rest => P.mul (MLPoly.listProd rest)

/-- Evaluation of `MLPoly.listProd` equals the product of evaluations. -/
theorem MLPoly.eval_listProd {n : Nat} (Ps : List (MLPoly n)) (x : Assignment n) :
    (MLPoly.listProd Ps).eval x = (Ps.map fun P => P.eval x).prod := by
  induction Ps with
  | nil => simp [MLPoly.listProd, MLPoly.eval_one]
  | cons P rest ih =>
      simp only [MLPoly.listProd, MLPoly.eval_mul, List.map_cons, List.prod_cons, ih]

/-- Product of `k` degree-`≤ 1` multilinear polynomials has degree `≤ k`. -/
theorem MLPoly.degLe_listProd_linear {n : Nat} (Ps : List (MLPoly n))
    (hdeg : ∀ P ∈ Ps, P.DegLe 1) : (MLPoly.listProd Ps).DegLe Ps.length := by
  induction Ps with
  | nil => exact MLPoly.degLe_one n
  | cons P rest ih =>
      dsimp only [MLPoly.listProd, List.length_cons]
      have h1 := hdeg P List.mem_cons_self
      have h2 := ih fun Q hQ => hdeg Q (List.mem_cons_of_mem P hQ)
      have hmul := MLPoly.degLe_mul h1 h2
      rwa [Nat.add_comm] at hmul

/-- **Boolean Combinatorial Nullstellensatz (`boolean_combinatorial_nullstellensatz`):**
every nonzero multilinear polynomial `P : MLPoly n` of degree `≤ d` is nonzero at least `2 ^ (n - d)`
times on the Boolean hypercube `{0, 1}^n` (Alon–Füredi / Schwartz–Zippel on `{0, 1}^n`). -/
theorem boolean_combinatorial_nullstellensatz {n d : Nat} (P : MLPoly n)
    (hdeg : P.DegLe d) (hnz : ∃ S : Finset (Fin n), P S ≠ 0) :
    2 ^ (n - d) ≤ (Finset.univ.filter fun x : Assignment n => P.eval x ≠ 0).card := by
  induction n generalizing d with
  | zero =>
      obtain ⟨S, hS⟩ := hnz
      have hS0 : S = ∅ := Finset.eq_empty_of_isEmpty S
      subst hS0
      have hne : P.eval (fun i => Fin.elim0 i) ≠ 0 := by
        unfold MLPoly.eval
        rw [Finset.sum_eq_single (∅ : Finset (Fin 0))]
        · simpa using hS
        · intro T _ hT; exact False.elim (hT (Finset.eq_empty_of_isEmpty T))
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hmem : (fun i : Fin 0 => Fin.elim0 i) ∈
          Finset.univ.filter (fun x : Assignment 0 => P.eval x ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hpos : 1 ≤ (Finset.univ.filter fun x : Assignment 0 => P.eval x ≠ 0).card :=
        Finset.card_pos.mpr ⟨_, hmem⟩
      simpa using hpos
  | succ n ih =>
      -- Decompose `P = x_0 * Q + R` with `Q, R : MLPoly n`.
      let Q : MLPoly n := fun T => P (insert 0 (T.map (Fin.succEmb n)))
      let R : MLPoly n := fun T => P (T.map (Fin.succEmb n))
      have heval_split : ∀ (x : Assignment (n + 1)),
          P.eval x =
            (if x 0 then Q.eval (fun i => x i.succ) else 0) + R.eval (fun i => x i.succ) := by
        intro x
        unfold MLPoly.eval
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ S)]
        congr 1
        · have hbij : (Finset.univ.filter fun S : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ S) =
              Finset.univ.image (fun T : Finset (Fin n) => insert (0 : Fin (n + 1)) (T.map (Fin.succEmb n))) := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro h0
              let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.succ ∈ S
              refine ⟨T, ?_⟩
              ext u
              refine Fin.cases ?_ (fun i => ?_) u
              · simp [h0]
              · simp [T]
            · rintro ⟨T, rfl⟩
              exact Finset.mem_insert_self 0 _
          rw [hbij, Finset.sum_image (fun T₁ _ T₂ _ h => by
            ext i
            have hi : i.succ ∈ insert (0 : Fin (n + 1)) (T₁.map (Fin.succEmb n)) ↔
                i.succ ∈ insert (0 : Fin (n + 1)) (T₂.map (Fin.succEmb n)) := by rw [h]
            simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map,
              Fin.succEmb, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right] at hi
            exact hi)]
          cases hx0 : x 0
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine Finset.sum_eq_zero fun T _ => ?_
            simp [hx0]
          · simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun T _ => ?_
            have hiff : (∀ u ∈ insert (0 : Fin (n + 1)) (T.map (Fin.succEmb n)), x u = true) ↔
                (∀ i ∈ T, x i.succ = true) := by
              simp only [Finset.mem_insert, Finset.mem_map, Fin.succEmb,
                Function.Embedding.coeFn_mk]
              constructor
              · intro h i hi; exact h i.succ (Or.inr ⟨i, hi, rfl⟩)
              · rintro h u (rfl | ⟨i, hi, rfl⟩)
                · exact hx0
                · exact h i hi
            by_cases hT : ∀ i ∈ T, x i.succ = true
            · simp [Q, hT, hiff.mpr hT]
            · have hnot : ¬ (∀ u ∈ insert (0 : Fin (n + 1)) (T.map (Fin.succEmb n)), x u = true) :=
                fun h => hT (hiff.mp h)
              simp [Q, hT, hnot]
        · have hbij : (Finset.univ.filter fun S : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ S) =
              Finset.univ.image (fun T : Finset (Fin n) => T.map (Fin.succEmb n)) := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro h0
              let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.succ ∈ S
              refine ⟨T, ?_⟩
              ext u
              refine Fin.cases ?_ (fun i => ?_) u
              · simp [h0]
              · simp [T]
            · rintro ⟨T, rfl⟩
              simp
          rw [hbij, Finset.sum_image (fun T₁ _ T₂ _ h => by
            ext i
            have hi : i.succ ∈ T₁.map (Fin.succEmb n) ↔ i.succ ∈ T₂.map (Fin.succEmb n) := by rw [h]
            simp only [Finset.mem_map, Fin.succEmb, Function.Embedding.coeFn_mk,
              Fin.succ_inj, exists_eq_right] at hi
            exact hi)]
          refine Finset.sum_congr rfl fun T _ => ?_
          have hiff : (∀ u ∈ T.map (Fin.succEmb n), x u = true) ↔ (∀ i ∈ T, x i.succ = true) := by
            simp only [Finset.mem_map, Fin.succEmb, Function.Embedding.coeFn_mk]
            exact ⟨fun h i hi => h i.succ ⟨i, hi, rfl⟩, fun h u ⟨i, hi, hu⟩ => hu ▸ h i hi⟩
          by_cases hT : ∀ i ∈ T, x i.succ = true
          · simp [R, hT, hiff.mpr hT]
          · have hnot : ¬ (∀ u ∈ T.map (Fin.succEmb n), x u = true) := fun h => hT (hiff.mp h)
            simp [R, hT, hnot]
      let consAssign : Bool → Assignment n → Assignment (n + 1) :=
        fun b x' u => Fin.cases b x' u
      by_cases hQnz : ∃ T : Finset (Fin n), Q T ≠ 0
      · obtain ⟨T₀, hT₀⟩ := hQnz
        have h0_nin : ∀ T : Finset (Fin n), (0 : Fin (n + 1)) ∉ T.map (Fin.succEmb n) := by
          intro T; simp
        have hd1 : 1 ≤ d := by
          have hle := hdeg (insert 0 (T₀.map (Fin.succEmb n))) hT₀
          rw [Finset.card_insert_of_notMem (h0_nin T₀), Finset.card_map] at hle
          omega
        have hQdeg : Q.DegLe (d - 1) := by
          intro T hT
          have hle := hdeg (insert 0 (T.map (Fin.succEmb n))) hT
          rw [Finset.card_insert_of_notMem (h0_nin T), Finset.card_map] at hle
          omega
        have hih := ih Q hQdeg ⟨T₀, hT₀⟩
        -- For every `x'` with `Q.eval x' ≠ 0`, at least one of `(false :: x')`, `(true :: x')` works.
        let SQ := Finset.univ.filter fun x' : Assignment n => Q.eval x' ≠ 0
        let pick : Assignment n → Assignment (n + 1) := fun x' =>
          if P.eval (consAssign false x') ≠ 0 then consAssign false x' else consAssign true x'
        have hinj : Function.Injective pick := by
          intro x₁ x₂ h
          funext i
          have hi := congrArg (fun f => f i.succ) h
          dsimp only [pick] at hi
          split_ifs at hi <;> simpa [consAssign] using hi
        have hmap : ∀ x' ∈ SQ,
            pick x' ∈ Finset.univ.filter (fun x : Assignment (n + 1) => P.eval x ≠ 0) := by
          intro x' hx'
          have hqne : Q.eval x' ≠ 0 := (Finset.mem_filter.mp hx').2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only [pick]
          by_cases hf : P.eval (consAssign false x') ≠ 0
          · simp [hf]
          · simp only [hf, ↓reduceIte]
            have h0 : P.eval (consAssign false x') = 0 := not_not.mp hf
            have he0 := heval_split (consAssign false x')
            have he1 := heval_split (consAssign true x')
            have htailF : (fun i : Fin n => consAssign false x' i.succ) = x' := rfl
            have htailT : (fun i : Fin n => consAssign true x' i.succ) = x' := rfl
            simp only [consAssign, Fin.cases_zero, Bool.false_eq_true, ↓reduceIte, zero_add] at he0
            simp only [consAssign, Fin.cases_zero, ↓reduceIte] at he1
            rw [htailF] at he0
            rw [htailT] at he1
            rw [he1, ← he0, h0, add_zero]
            exact hqne
        have hle_card := Finset.card_le_card_of_injOn pick hmap (fun a _ b _ h => hinj h)
        have hexp : n + 1 - d = n - (d - 1) := by omega
        rw [hexp]
        exact Nat.le_trans hih hle_card
      · push Not at hQnz
        have hRnz : ∃ T : Finset (Fin n), R T ≠ 0 := by
          obtain ⟨S, hS⟩ := hnz
          let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.succ ∈ S
          by_cases h0 : (0 : Fin (n + 1)) ∈ S
          · exfalso
            have hSeq : S = insert 0 (T.map (Fin.succEmb n)) := by
              ext u; refine Fin.cases ?_ (fun i => ?_) u <;> simp [T, h0]
            have hq0 := hQnz T
            dsimp only [Q] at hq0
            rw [← hSeq] at hq0
            exact hS hq0
          · refine ⟨T, ?_⟩
            have hSeq : S = T.map (Fin.succEmb n) := by
              ext u; refine Fin.cases ?_ (fun i => ?_) u <;> simp [T, h0]
            dsimp only [R]; rwa [← hSeq]
        have hRdeg : R.DegLe d := by
          intro T hT
          have hle := hdeg (T.map (Fin.succEmb n)) hT
          rwa [Finset.card_map] at hle
        have hih := ih R hRdeg hRnz
        let SR := Finset.univ.filter fun x' : Assignment n => R.eval x' ≠ 0
        have hQzero : ∀ x' : Assignment n, Q.eval x' = 0 := fun x' => by
          unfold MLPoly.eval
          exact Finset.sum_eq_zero fun T _ => by rw [hQnz T, zero_mul]
        let S0 := SR.image (consAssign false)
        let S1 := SR.image (consAssign true)
        have hdisj : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]
          intro x h0 h1
          obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp h0
          obtain ⟨x₁, _, hx1⟩ := Finset.mem_image.mp h1
          have hzero := congrArg (fun f => f 0) hx1
          simp [consAssign] at hzero
        have hsub : S0 ∪ S1 ⊆ Finset.univ.filter (fun x : Assignment (n + 1) => P.eval x ≠ 0) := by
          intro x hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
          rcases Finset.mem_union.mp hx with h0 | h1
          · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp h0
            rw [heval_split, hQzero]; simp only [ite_self, zero_add]
            exact (Finset.mem_filter.mp hx').2
          · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp h1
            rw [heval_split, hQzero]; simp only [ite_self, zero_add]
            exact (Finset.mem_filter.mp hx').2
        have hinjF : Function.Injective (consAssign false) := fun a b h => by
          funext i; exact congrArg (fun f => f i.succ) h
        have hinjT : Function.Injective (consAssign true) := fun a b h => by
          funext i; exact congrArg (fun f => f i.succ) h
        have hcard2 : 2 * SR.card ≤ (Finset.univ.filter fun x : Assignment (n + 1) => P.eval x ≠ 0).card := by
          have hu := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ hinjF,
            Finset.card_image_of_injective _ hinjT] at hu
          omega
        by_cases hdn : d ≤ n
        · have hexp : 2 ^ (n + 1 - d) = 2 * 2 ^ (n - d) := by
            rw [show n + 1 - d = (n - d) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          rw [hexp]
          exact Nat.le_trans (Nat.mul_le_mul_left 2 hih) hcard2
        · have hexp0 : n + 1 - d = 0 := by omega
          rw [hexp0, Nat.pow_zero]
          have hpos : 1 ≤ 2 ^ (n - d) := Nat.one_le_two_pow
          have hsr : 1 ≤ SR.card := Nat.le_trans hpos hih
          omega

/-- **Alon–Füredi Hypercube Covering Theorem (`alon_furedi_hypercube_covering`):**
any list of `k` affine hyperplanes `(a_j, c_j)` over `ℚ` that misses a vertex `v_0 : Assignment n`
leaves at least `2 ^ (n - k)` vertices of `{0, 1}^n` uncovered. -/
theorem alon_furedi_hypercube_covering {n : Nat}
    (H : List ((Fin n → ℚ) × ℚ)) (v₀ : Assignment n)
    (hmiss : ∀ p ∈ H, Finset.univ.sum (fun i : Fin n => p.1 i * (if v₀ i then (1 : ℚ) else 0)) ≠ p.2) :
    2 ^ (n - H.length) ≤
      (Finset.univ.filter fun x : Assignment n =>
        ∀ p ∈ H, Finset.univ.sum (fun i : Fin n => p.1 i * (if x i then (1 : ℚ) else 0)) ≠ p.2).card := by
  let Ps : List (MLPoly n) := H.map fun p => MLPoly.linear p.1 p.2
  let P : MLPoly n := MLPoly.listProd Ps
  have hdeg : P.DegLe H.length := by
    have h1 := MLPoly.degLe_listProd_linear Ps fun Q hQ => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hQ
      exact MLPoly.degLe_linear p.1 p.2
    simpa [Ps] using h1
  have heval_ne : ∀ x : Assignment n,
      P.eval x ≠ 0 ↔ ∀ p ∈ H,
        Finset.univ.sum (fun i : Fin n => p.1 i * (if x i then (1 : ℚ) else 0)) ≠ p.2 := by
    intro x
    dsimp only [P, Ps]
    rw [MLPoly.eval_listProd, List.map_map]
    have hprod_ne : ∀ L : List ((Fin n → ℚ) × ℚ),
        (L.map fun p => (MLPoly.linear p.1 p.2).eval x).prod ≠ 0 ↔
        ∀ p ∈ L, Finset.univ.sum (fun i : Fin n => p.1 i * (if x i then (1 : ℚ) else 0)) ≠ p.2 := by
      intro L
      induction L with
      | nil => simp
      | cons p rest ih =>
          rw [List.map_cons, List.prod_cons, ne_eq, mul_eq_zero, not_or, ← ne_eq, ← ne_eq,
            ih, MLPoly.eval_linear, ne_eq, sub_eq_zero]
          simp only [List.mem_cons, forall_eq_or_imp, ne_eq]
    exact hprod_ne H
  have hPnz : ∃ S : Finset (Fin n), P S ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have he0 : P.eval v₀ = 0 := by
      unfold MLPoly.eval
      exact Finset.sum_eq_zero fun S _ => by rw [hzero S, zero_mul]
    exact (heval_ne v₀).mpr hmiss he0
  have hcn := boolean_combinatorial_nullstellensatz P hdeg hPnz
  have hfeq : (Finset.univ.filter fun x : Assignment n => P.eval x ≠ 0) =
      (Finset.univ.filter fun x : Assignment n =>
        ∀ p ∈ H, Finset.univ.sum (fun i : Fin n => p.1 i * (if x i then (1 : ℚ) else 0)) ≠ p.2) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_ne x]
  rwa [hfeq] at hcn

/-- **Alon–Füredi Punctured-Cube Corollary (`alon_furedi_punctured_cube_lb`):**
if `H` covers `{0, 1}^n \ {v_0}` while missing `v_0`, then `n ≤ H.length`; and any multilinear
polynomial `P` vanishing on `{0, 1}^n \ {v_0}` with `P(v_0) ≠ 0` has degree `≥ n`. -/
theorem alon_furedi_punctured_cube_lb {n : Nat}
    (H : List ((Fin n → ℚ) × ℚ)) (v₀ : Assignment n)
    (hmiss : ∀ p ∈ H, Finset.univ.sum (fun i : Fin n => p.1 i * (if v₀ i then (1 : ℚ) else 0)) ≠ p.2)
    (hcov : ∀ x : Assignment n, x ≠ v₀ →
      ∃ p ∈ H, Finset.univ.sum (fun i : Fin n => p.1 i * (if x i then (1 : ℚ) else 0)) = p.2) :
    n ≤ H.length := by
  have hlb := alon_furedi_hypercube_covering H v₀ hmiss
  have hsub : (Finset.univ.filter fun x : Assignment n =>
      ∀ p ∈ H, Finset.univ.sum (fun i : Fin n => p.1 i * (if x i then (1 : ℚ) else 0)) ≠ p.2) ⊆
      {v₀} := by
    intro x hx
    rw [Finset.mem_singleton]
    by_contra hne
    obtain ⟨p, hp, heq⟩ := hcov x hne
    exact (Finset.mem_filter.mp hx).2 p hp heq
  have hle1 : 2 ^ (n - H.length) ≤ 1 := by
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc
    exact Nat.le_trans hlb hc
  by_contra hlt
  have hge2 : 2 ≤ 2 ^ (n - H.length) := by
    have : 2 ^ 1 ≤ 2 ^ (n - H.length) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  omega

/-- **DGGM Covering Method for Unrestricted `SP` & DAG-Like Slab Covers
(`dggm_covering_unrestricted_sp_lb`):**
if `FracSol P` contains an affine punctured half-integral `m`-cube `{p(x) | x ∈ {0, 1}^m \ {0}}`
with `p(x)_v = base_v + ∑_i (dir i v / 2) * x_i` (`base_v, dir i v ∈ ℤ`, so `p(0) ∈ ℤ^n` is
integral and never stabbed by any open integer slab), then:
1. Every arbitrary-coefficient `SlabCover` `cover` of `P` satisfies `m ≤ cover.length`;
2. If `P = cnfToPolySystem cnf`, every unrestricted-coefficient `StabbingPlanesProof cnf` `π`
   satisfies `m ≤ spInternalNodes π` and `2 * m + 1 ≤ spSize π`. -/
theorem dggm_covering_unrestricted_sp_lb {n m : Nat} {P : PolySystem n}
    (base : Fin n → Int) (dir : Fin m → Fin n → Int)
    (p : Assignment m → Fin n → ℚ)
    (hp_eq : ∀ (x : Assignment m) (v : Fin n),
      p x v = (base v : ℚ) +
        Finset.univ.sum (fun i : Fin m => ((dir i v : ℚ) / 2) * (if x i then (1 : ℚ) else 0)))
    (hfrac : ∀ x : Assignment m, x ≠ (fun _ => false) → FracSol P (p x))
    (cover : List (CPLineq n)) (hcov : IsSlabCover P cover) :
    m ≤ cover.length := by
  let eff : CPLineq n → Fin m → ℚ := fun q i =>
    ratSum (List.finRange n) (fun v => (q.coeffs v : ℚ) * (dir i v : ℚ))
  let target : CPLineq n → ℚ := fun q =>
    2 * (q.rhs : ℚ) - 1 - 2 * ratSum (List.finRange n) (fun v => (q.coeffs v : ℚ) * (base v : ℚ))
  let H : List ((Fin m → ℚ) × ℚ) := cover.map fun q => (eff q, target q)
  have hmiss : ∀ hp ∈ H,
      Finset.univ.sum (fun i : Fin m => hp.1 i * (if (fun _ : Fin m => false) i then (1 : ℚ) else 0)) ≠
        hp.2 := by
    intro hp hmem heq
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hmem
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero] at heq
    let baseI : Int := intSum (List.finRange n) (fun v => q.coeffs v * base v)
    have hbase_cast : (baseI : ℚ) =
        ratSum (List.finRange n) (fun v => (q.coeffs v : ℚ) * (base v : ℚ)) := by
      dsimp only [baseI]; rw [PNP.ChvatalGomoryRankCore.intSum_cast_rat]
      refine ratSum_congr fun v _ => by rw [Int.cast_mul]
    dsimp only [target] at heq
    rw [← hbase_cast] at heq
    have hint_eq : ((2 * q.rhs - 1 - 2 * baseI : Int) : ℚ) = 0 := by
      push_cast; linarith
    have h0 : 2 * q.rhs - 1 - 2 * baseI = 0 := Int.cast_eq_zero.mp hint_eq
    omega
  have hcover_H : ∀ x : Assignment m, x ≠ (fun _ => false) →
      ∃ hp ∈ H, Finset.univ.sum (fun i : Fin m => hp.1 i * (if x i then (1 : ℚ) else 0)) = hp.2 := by
    intro x hne
    obtain ⟨q, hq, hlo, hhi⟩ := hcov (p x) (hfrac x hne)
    refine ⟨(eff q, target q), List.mem_map_of_mem hq, ?_⟩
    let baseI : Int := intSum (List.finRange n) (fun v => q.coeffs v * base v)
    let dirI : Fin m → Int := fun i => intSum (List.finRange n) (fun v => q.coeffs v * dir i v)
    have hbase_cast : (baseI : ℚ) =
        ratSum (List.finRange n) (fun v => (q.coeffs v : ℚ) * (base v : ℚ)) := by
      dsimp only [baseI]; rw [PNP.ChvatalGomoryRankCore.intSum_cast_rat]
      refine ratSum_congr fun v _ => by rw [Int.cast_mul]
    have hdir_cast : ∀ i : Fin m, (dirI i : ℚ) = eff q i := by
      intro i; dsimp only [dirI, eff]; rw [PNP.ChvatalGomoryRankCore.intSum_cast_rat]
      refine ratSum_congr fun v _ => by rw [Int.cast_mul]
    have h2lhs : 2 * cpLhsQ q (p x) =
        2 * (baseI : ℚ) + Finset.univ.sum (fun i : Fin m => eff q i * (if x i then (1 : ℚ) else 0)) := by
      dsimp only [cpLhsQ]
      rw [← ratSum_mul_left]
      have hterm : ∀ v ∈ List.finRange n,
          (2 : ℚ) * ((q.coeffs v : ℚ) * p x v) =
            (2 : ℚ) * ((q.coeffs v : ℚ) * (base v : ℚ)) +
            Finset.univ.sum (fun i : Fin m =>
              ((q.coeffs v : ℚ) * (dir i v : ℚ)) * (if x i then (1 : ℚ) else 0)) := by
        intro v _
        rw [hp_eq x v, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [ratSum_congr hterm, ratSum_add, ratSum_mul_left, ← hbase_cast]
      congr 1
      have hswap : ∀ (L : List (Fin n)),
          ratSum L (fun v => Finset.univ.sum (fun i : Fin m =>
            ((q.coeffs v : ℚ) * (dir i v : ℚ)) * (if x i then (1 : ℚ) else 0))) =
          Finset.univ.sum (fun i : Fin m =>
            ratSum L (fun v => (q.coeffs v : ℚ) * (dir i v : ℚ)) *
              (if x i then (1 : ℚ) else 0)) := by
        intro L
        induction L with
        | nil => simp
        | cons v vs ih => simp only [ratSum_cons, ih, add_mul, Finset.sum_add_distrib]
      exact hswap (List.finRange n)
    let totI : Int := 2 * baseI + Finset.univ.sum (fun i : Fin m => if x i then dirI i else 0)
    have htot_cast : (totI : ℚ) = 2 * cpLhsQ q (p x) := by
      rw [h2lhs]
      dsimp only [totI]
      rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by rw [← hdir_cast i]; cases x i <;> simp
    have hi1 : 2 * q.rhs - 2 < totI := Int.cast_lt.mp (by rw [htot_cast]; push_cast; linarith)
    have hi2 : totI < 2 * q.rhs := Int.cast_lt.mp (by rw [htot_cast]; push_cast; linarith)
    have htot_eq : totI = 2 * q.rhs - 1 := by omega
    have hq_eq : (2 : ℚ) * cpLhsQ q (p x) = 2 * (q.rhs : ℚ) - 1 := by
      rw [← htot_cast, htot_eq]; push_cast; ring
    dsimp only [target]
    rw [← hbase_cast]
    linarith
  have hlen := alon_furedi_punctured_cube_lb H (fun _ => false) hmiss hcover_H
  simpa [H] using hlen

/-! ## Section 3: Explicit Polynomial-Size CNF Witnessing `O(log m)` `SP` Depth vs. `Ω(m)` Size -/

/-- Pairwise at-most-one clauses `¬v_i ∨ ¬v_j` (`i < j < N`). -/
def atMostOneClauses (N : Nat) : CNF N :=
  (List.finRange N).flatMap fun i =>
    ((List.finRange N).filter fun j => decide (i.val < j.val)).map fun j =>
      [⟨i, false⟩, ⟨j, false⟩]

/-- At-least-two clauses `⋁_{j ≠ k} v_j` (`k < N`). -/
def atLeastTwoClauses (N : Nat) : CNF N :=
  (List.finRange N).map fun k =>
    ((List.finRange N).filter fun j => j != k).map fun j => ⟨j, true⟩

/-- Explicit polynomial-size (`O(N^2)`-clause) contradiction asserting simultaneously that at most
`1` variable and at least `2` variables among `Fin N` are `true`. -/
def atMostOneAndAtLeastTwoCNF (N : Nat) : CNF N :=
  atMostOneClauses N ++ atLeastTwoClauses N

/-- `atMostOneAndAtLeastTwoCNF N` is unsatisfiable for every `1 ≤ N`. -/
theorem atMostOneAndAtLeastTwoCNF_unsat {N : Nat} (hN : 1 ≤ N) :
    (atMostOneAndAtLeastTwoCNF N).Unsatisfiable := by
  intro a
  cases hev : (atMostOneAndAtLeastTwoCNF N).eval a with
  | false => rfl
  | true =>
      exfalso
      have hall := (CNF.eval_eq_true_iff _ _).mp hev
      by_cases hex : ∃ k : Fin N, a k = true
      · obtain ⟨k, hk⟩ := hex
        have hc_mem : (((List.finRange N).filter fun j => j != k).map fun j => (⟨j, true⟩ : Lit N)) ∈
            atMostOneAndAtLeastTwoCNF N :=
          List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange k))
        have hc_ev := hall _ hc_mem
        obtain ⟨l, hl, hlt⟩ := List.any_eq_true.mp hc_ev
        obtain ⟨j, hjf, rfl⟩ := List.mem_map.mp hl
        have hjne : j ≠ k := by
          have hb := (List.mem_filter.mp hjf).2
          simpa using hb
        have hj : a j = true := by simpa [Lit.eval] using hlt
        by_cases hjk : j.val < k.val
        · have hpmem : ([⟨j, false⟩, ⟨k, false⟩] : Clause N) ∈ atMostOneAndAtLeastTwoCNF N := by
            refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩)
            exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hjk⟩, rfl⟩
          have hp_ev := hall _ hpmem
          simp [Clause.eval, Lit.eval, hj, hk] at hp_ev
        · have hkj : k.val < j.val := by
            have : j.val ≠ k.val := fun h => hjne (Fin.ext h)
            omega
          have hpmem : ([⟨k, false⟩, ⟨j, false⟩] : Clause N) ∈ atMostOneAndAtLeastTwoCNF N := by
            refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩)
            exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hkj⟩, rfl⟩
          have hp_ev := hall _ hpmem
          simp [Clause.eval, Lit.eval, hj, hk] at hp_ev
      · push Not at hex
        have hfalse : ∀ j : Fin N, a j = false := fun j => Bool.eq_false_iff.mpr (hex j)
        let k0 : Fin N := ⟨0, by omega⟩
        have hc_mem : (((List.finRange N).filter fun j => j != k0).map
            fun j => (⟨j, true⟩ : Lit N)) ∈ atMostOneAndAtLeastTwoCNF N :=
          List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange k0))
        have hc_ev := hall _ hc_mem
        obtain ⟨l, hl, hlt⟩ := List.any_eq_true.mp hc_ev
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
        simp [Lit.eval, hfalse j] at hlt

/-- Tripled half-integral `m`-cube embedding `x ↦ (x_0/2, x_0/2, x_0/2, ..., x_{m-1}/2, ...)` into
`[0, 1]^{3 * m}` with integral origin `p(0) = 0`. -/
def tripleHalfCubePoint (m : Nat) (x : Assignment m) : Fin (3 * m) → ℚ :=
  fun v => if x ⟨v.val / 3, by omega⟩ then (1 / 2 : ℚ) else 0

-- Exact `cpLhsQ (clauseToCPLineq c) x` evaluation for a duplicate-free clause.
private theorem cpLhsQ_clause_at_most_one {N : Nat} (i j : Fin N) (hij : i ≠ j)
    (x : Fin N → ℚ) :
    cpLhsQ (clauseToCPLineq [⟨i, false⟩, ⟨j, false⟩]) x = -(x i) - x j := by
  dsimp only [cpLhsQ, clauseToCPLineq]
  have hcoeff : ∀ v : Fin N,
      ((intSum ([⟨i, false⟩, ⟨j, false⟩] : Clause N)
        (fun l => if l.var == v then (if l.sign then (1 : Int) else -1) else 0) : Int) : ℚ) * x v =
      (if v = i then -(x i) else 0) + (if v = j then -(x j) else 0) := by
    intro v
    rw [intSum_cons, intSum_cons, intSum_nil]
    by_cases h1 : v = i
    · subst h1
      have hne : (j == v) = false := decide_eq_false (fun h => hij h.symm)
      simp [hne, hij]
    · by_cases h2 : v = j
      · subst h2
        have hne : (i == v) = false := decide_eq_false (fun h => hij h)
        simp [hne, hij.symm]
      · have hne1 : (i == v) = false := decide_eq_false (fun h => h1 h.symm)
        have hne2 : (j == v) = false := decide_eq_false (fun h => h2 h.symm)
        simp [hne1, hne2, h1, h2]
  rw [ratSum_congr (fun v _ => hcoeff v), ratSum_add]
  have s1 := ratSum_single_of_nodup (List.nodup_finRange N) (List.mem_finRange i)
    (f := fun v => if v = i then -(x i) else 0) (fun w _ hne => by simp [hne])
  have s2 := ratSum_single_of_nodup (List.nodup_finRange N) (List.mem_finRange j)
    (f := fun v => if v = j then -(x j) else 0) (fun w _ hne => by simp [hne])
  rw [s1, s2]
  simp
  ring

private theorem cpLhsQ_clause_at_least_two {N : Nat} (k : Fin N) (x : Fin N → ℚ) :
    cpLhsQ (clauseToCPLineq (((List.finRange N).filter fun j => j != k).map fun j => ⟨j, true⟩)) x =
      ratSum (List.finRange N) (fun v => if v = k then 0 else x v) := by
  dsimp only [cpLhsQ, clauseToCPLineq]
  refine ratSum_congr fun v _ => ?_
  have hsum_filt : ∀ (L : List (Fin N)), L.Nodup →
      intSum (L.map fun j => (⟨j, true⟩ : Lit N))
        (fun l => if l.var == v then (if l.sign then (1 : Int) else -1) else 0) =
      if v ∈ L then (1 : Int) else 0 := by
    intro L
    induction L with
    | nil => intro _; simp [intSum_nil]
    | cons u us ih =>
        intro hnd
        obtain ⟨hu_nin, hus_nd⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, intSum_cons, ih hus_nd]
        by_cases huv : u = v
        · subst huv; simp [hu_nin]
        · have hbf : (u == v) = false := decide_eq_false huv
          have hne : v ≠ u := fun h => huv h.symm
          simp [hbf, hne]
  rw [hsum_filt _ ((List.nodup_finRange N).filter _)]
  have hmem_iff : v ∈ (List.finRange N).filter (fun j => j != k) ↔ v ≠ k := by
    simp [List.mem_filter, List.mem_finRange]
  by_cases hvk : v = k
  · have hnin : v ∉ (List.finRange N).filter (fun j => j != k) := fun hm => hmem_iff.mp hm hvk
    simp [hvk, hnin]
  · have hmem : v ∈ (List.finRange N).filter (fun j => j != k) := hmem_iff.mpr hvk
    simp [hvk, hmem]

/-- Every nonzero point of `tripleHalfCubePoint m` lies in
`FracSol (cnfToPolySystem (atMostOneAndAtLeastTwoCNF (3 * m)))`. -/
theorem tripleHalfCubePoint_in_fracSol {m : Nat} {x : Assignment m} (hne : x ≠ fun _ => false) :
    FracSol (cnfToPolySystem (atMostOneAndAtLeastTwoCNF (3 * m))) (tripleHalfCubePoint m x) := by
  have hunit : InUnitCube (tripleHalfCubePoint m x) := by
    intro v
    dsimp only [tripleHalfCubePoint]
    cases x ⟨v.val / 3, by omega⟩ <;> constructor <;> norm_num
  refine ⟨hunit, fun l hl => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
  unfold atMostOneAndAtLeastTwoCNF at hc
  rcases List.mem_append.mp hc with h1 | h2
  · obtain ⟨i, _, h1'⟩ := List.mem_flatMap.mp h1
    obtain ⟨j, hjf, rfl⟩ := List.mem_map.mp h1'
    have hlt : i.val < j.val := of_decide_eq_true (List.mem_filter.mp hjf).2
    have hij : i ≠ j := fun h => by rw [h] at hlt; omega
    dsimp only [cpHoldsQ]
    rw [cpLhsQ_clause_at_most_one i j hij (tripleHalfCubePoint m x)]
    have hrhs : (clauseToCPLineq [⟨i, false⟩, ⟨j, false⟩]).rhs = -1 := by
      dsimp only [clauseToCPLineq]; simp [intSum_cons, intSum_nil]
    rw [hrhs]
    have hi_le : tripleHalfCubePoint m x i ≤ (1 / 2 : ℚ) := by
      dsimp only [tripleHalfCubePoint]; cases x _ <;> norm_num
    have hj_le : tripleHalfCubePoint m x j ≤ (1 / 2 : ℚ) := by
      dsimp only [tripleHalfCubePoint]; cases x _ <;> norm_num
    push_cast
    linarith
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h2
    dsimp only [cpHoldsQ]
    rw [cpLhsQ_clause_at_least_two k (tripleHalfCubePoint m x)]
    have hrhs : (clauseToCPLineq (((List.finRange (3 * m)).filter fun j => j != k).map
        fun j => (⟨j, true⟩ : Lit (3 * m)))).rhs = 1 := by
      dsimp only [clauseToCPLineq]
      have hz : ∀ L : List (Fin (3 * m)),
          intSum (L.map fun j => (⟨j, true⟩ : Lit (3 * m))) (fun l => if l.sign then 0 else 1) = 0 := by
        intro L; induction L with | nil => rfl | cons _ _ ih => simp [intSum_cons, ih]
      rw [hz]; rfl
    rw [hrhs]
    -- Since `x ≠ fun _ => false`, some `i₀ : Fin m` has `x i₀ = true`, giving 3 vertices `3*i₀+{0,1,2}`,
    -- at least 2 of which differ from `k`, summing to `2 * (1/2) = 1`!
    have hex : ∃ i₀ : Fin m, x i₀ = true := by
      by_contra hnone
      push Not at hnone
      apply hne
      funext i
      exact Bool.eq_false_iff.mpr (hnone i)
    obtain ⟨i₀, hi₀⟩ := hex
    let v0 : Fin (3 * m) := ⟨3 * i₀.val, by omega⟩
    let v1 : Fin (3 * m) := ⟨3 * i₀.val + 1, by omega⟩
    let v2 : Fin (3 * m) := ⟨3 * i₀.val + 2, by omega⟩
    have hv_half : ∀ v : Fin (3 * m), v.val / 3 = i₀.val → tripleHalfCubePoint m x v = 1 / 2 := by
      intro v hv
      dsimp only [tripleHalfCubePoint]
      have heq : (⟨v.val / 3, by omega⟩ : Fin m) = i₀ := Fin.ext hv
      rw [heq, hi₀]; rfl
    have h0 : tripleHalfCubePoint m x v0 = 1 / 2 := hv_half v0 (by dsimp [v0]; omega)
    have h1' : tripleHalfCubePoint m x v1 = 1 / 2 := hv_half v1 (by dsimp [v1]; omega)
    have h2' : tripleHalfCubePoint m x v2 = 1 / 2 := hv_half v2 (by dsimp [v2]; omega)
    have hpair_ge : ∀ (a b : Fin (3 * m)), a ≠ b → a ≠ k → b ≠ k →
        tripleHalfCubePoint m x a = 1 / 2 → tripleHalfCubePoint m x b = 1 / 2 →
        (1 : ℚ) ≤ ratSum (List.finRange (3 * m)) (fun v => if v = k then 0 else tripleHalfCubePoint m x v) := by
      intro a b hab hak hbk ha hb
      have hge_ind : ∀ v ∈ List.finRange (3 * m),
          ((if v = a then (1 / 2 : ℚ) else 0) + (if v = b then (1 / 2 : ℚ) else 0)) ≤
            (if v = k then 0 else tripleHalfCubePoint m x v) := by
        intro v _
        by_cases hva : v = a
        · subst hva
          have hvb : v ≠ b := hab
          simp [hvb, hak, ha]
        · by_cases hvb : v = b
          · subst hvb
            simp [hva, hbk, hb]
          · simp only [hva, hvb, ↓reduceIte, add_zero]
            by_cases hvk : v = k
            · simp [hvk]
            · simp only [hvk, ↓reduceIte]; exact (hunit v).1
      have hsum_le := PNP.ChvatalGomoryRankCore.ratSum_le_of_forall hge_ind
      rw [ratSum_add] at hsum_le
      have sa := ratSum_single_of_nodup (List.nodup_finRange (3 * m)) (List.mem_finRange a)
        (f := fun v => if v = a then (1 / 2 : ℚ) else 0) (fun w _ hne => by simp [hne])
      have sb := ratSum_single_of_nodup (List.nodup_finRange (3 * m)) (List.mem_finRange b)
        (f := fun v => if v = b then (1 / 2 : ℚ) else 0) (fun w _ hne => by simp [hne])
      rw [sa, sb] at hsum_le
      simp only [↓reduceIte] at hsum_le
      linarith
    have hne01 : v0 ≠ v1 := fun h => by have := congrArg Fin.val h; dsimp [v0, v1] at this; omega
    have hne02 : v0 ≠ v2 := fun h => by have := congrArg Fin.val h; dsimp [v0, v2] at this; omega
    have hne12 : v1 ≠ v2 := fun h => by have := congrArg Fin.val h; dsimp [v1, v2] at this; omega
    have hgoal : (1 : ℚ) ≤ ratSum (List.finRange (3 * m))
        (fun v => if v = k then 0 else tripleHalfCubePoint m x v) := by
      by_cases hk0 : v0 = k
      · exact hpair_ge v1 v2 hne12 (fun h => hne01 (hk0.trans h.symm))
          (fun h => hne02 (hk0.trans h.symm)) h1' h2'
      · by_cases hk1 : v1 = k
        · exact hpair_ge v0 v2 hne02 hk0 (fun h => hne12 (hk1.trans h.symm)) h0 h2'
        · exact hpair_ge v0 v1 hne01 hk0 hk1 h0 h1'
    simpa using hgoal

/-- **Unconditional DGGM / Alon–Füredi Slab-Cover & `SP` Size Lower Bound on
`atMostOneAndAtLeastTwoCNF (3 * m)` (`atMostOneAndAtLeastTwo_sp_lb`):**
for every `m`, every arbitrary-coefficient `SlabCover` (including DAG-like slab covers!) of
`atMostOneAndAtLeastTwoCNF (3 * m)` has size at least `m`, and every unrestricted-coefficient
`StabbingPlanesProof` `π` satisfies `m ≤ spInternalNodes π` and `2 * m + 1 ≤ spSize π`. -/
theorem atMostOneAndAtLeastTwo_sp_lb (m : Nat) :
    (∀ cover : List (CPLineq (3 * m)),
      IsSlabCover (cnfToPolySystem (atMostOneAndAtLeastTwoCNF (3 * m))) cover →
      m ≤ cover.length) ∧
    (∀ π : StabbingPlanesProof (atMostOneAndAtLeastTwoCNF (3 * m)),
      m ≤ spInternalNodes π ∧ 2 * m + 1 ≤ spSize π) := by
  have hcov_lb : ∀ cover : List (CPLineq (3 * m)),
      IsSlabCover (cnfToPolySystem (atMostOneAndAtLeastTwoCNF (3 * m))) cover →
      m ≤ cover.length := by
    intro cover hcov
    let base : Fin (3 * m) → Int := fun _ => 0
    let dir : Fin m → Fin (3 * m) → Int := fun i v => if v.val / 3 = i.val then 1 else 0
    refine dggm_covering_unrestricted_sp_lb base dir (tripleHalfCubePoint m) ?_
      (fun x hne => tripleHalfCubePoint_in_fracSol hne) cover hcov
    intro x v
    dsimp only [base, dir, tripleHalfCubePoint]
    rw [Int.cast_zero, zero_add]
    let i₀ : Fin m := ⟨v.val / 3, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · simp only [i₀, ↓reduceIte, Int.cast_one]
      cases x ⟨v.val / 3, by omega⟩ <;> norm_num
    · intro i _ hne
      have hne_val : v.val / 3 ≠ i.val := fun h => hne (Fin.ext h.symm)
      simp [hne_val]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  refine ⟨hcov_lb, fun π => ?_⟩
  have hin : m ≤ spInternalNodes π := hcov_lb (spInternalQueries π.tree) (spProof_yields_slabCover π)
  have hsz := spSize_eq_two_internal_add_one π
  exact ⟨hin, by omega⟩

-- Helper: linear inequality `∑_{v ∈ S} x_v ≥ rhs` for a duplicate-free list `S : List (Fin N)`.
private def listSumIneq {N : Nat} (S : List (Fin N)) (rhs : Int) : CPLineq N :=
  ⟨fun v => if v ∈ S then 1 else 0, rhs⟩

-- Helper: `FarkasDeriv` summing a list of `FarkasDeriv`s cleanly.
private def farkasDerivListSum {N : Nat} {cnf : CNF N} {ctx : List (CPLineq N)} {α : Type}
    (L : List α) (f : α → CPLineq N) (h : ∀ a ∈ L, FarkasDeriv cnf ctx (f a)) :
    FarkasDeriv cnf ctx (L.foldr (fun a acc => (f a).add acc) (.zero N)) :=
  match L with
  | [] => FarkasDeriv.zero cnf ctx
  | a :: rest =>
      (h a List.mem_cons_self).add
        (farkasDerivListSum rest f fun b hb => h b (List.mem_cons_of_mem a hb))

-- Exact ceiling base-2 logarithm `⌈log₂ n⌉` (with `ceilLog2 0 = ceilLog2 1 = 0`).
private def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log 2 (n - 1) + 1

private theorem ceilLog2_half_add_one_le {n : Nat} (hn : 2 ≤ n) :
    ceilLog2 (n / 2) + 1 ≤ ceilLog2 n := by
  dsimp only [ceilLog2]
  have hn1 : ¬ n ≤ 1 := by omega
  simp only [hn1, ↓reduceIte]
  by_cases hhalf : n / 2 ≤ 1
  · simp only [hhalf, ↓reduceIte]; omega
  · simp only [hhalf, ↓reduceIte]
    have hmul : 2 * (n / 2 - 1) ≤ n - 1 := by omega
    have hlog := Nat.log_mono_right (b := 2) hmul
    rw [Nat.mul_comm, Nat.log_mul_base (by decide : 1 < 2) (by omega)] at hlog
    omega

private theorem ceilLog2_sub_half_add_one_le {n : Nat} (hn : 2 ≤ n) :
    ceilLog2 (n - n / 2) + 1 ≤ ceilLog2 n := by
  dsimp only [ceilLog2]
  have hn1 : ¬ n ≤ 1 := by omega
  simp only [hn1, ↓reduceIte]
  by_cases hm : n - n / 2 ≤ 1
  · simp only [hm, ↓reduceIte]; omega
  · simp only [hm, ↓reduceIte]
    have hmul : 2 * (n - n / 2 - 1) ≤ n - 1 := by omega
    have hlog := Nat.log_mono_right (b := 2) hmul
    rw [Nat.mul_comm, Nat.log_mul_base (by decide : 1 < 2) (by omega)] at hlog
    omega

private theorem ceilLog2_le_log_add_one (n : Nat) : ceilLog2 n ≤ Nat.log 2 n + 1 := by
  dsimp only [ceilLog2]
  by_cases h1 : n ≤ 1
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    have := Nat.log_mono_right (b := 2) (show n - 1 ≤ n by omega)
    omega

-- Helper: binary halving from `∑_{v ∈ S} x_v ≥ 1` (`S.Nodup`, `1 ≤ S.length`) to isolate a single
-- `i ∈ S` with `x_i ≥ 1` in exact depth `≤ ceilLog2 S.length + D` (with monotonic context `ctx ++ ext`).
private theorem sp_halve_ge_one {N : Nat} {cnf : CNF N}
    (k : Nat) (S : List (Fin N)) (hS_len : S.length ≤ k) (hS_nd : S.Nodup) (hS_ne : 1 ≤ S.length)
    (ctx : List (CPLineq N)) (dGe1 : FarkasDeriv cnf ctx (listSumIneq S 1))
    (D : Nat)
    (hLeaf : ∀ (i : Fin N) (ext : List (CPLineq N)),
      i ∈ S → FarkasDeriv cnf (ctx ++ ext) (listSumIneq [i] 1) →
      ∃ t : StabbingPlanesTree N, t.isValid cnf (ctx ++ ext) = true ∧ t.depth ≤ D) :
    ∃ t : StabbingPlanesTree N,
      t.isValid cnf ctx = true ∧ t.depth ≤ ceilLog2 S.length + D := by
  induction k using Nat.strong_induction_on generalizing S ctx with
  | h k ih =>
      by_cases h1 : S.length = 1
      · match S with
        | [i] =>
            have hctx : ctx ++ [] = ctx := List.append_nil ctx
            obtain ⟨t, hv, hdp⟩ := hLeaf i [] List.mem_cons_self (hctx.symm ▸ dGe1)
            exact ⟨t, hctx ▸ hv, by omega⟩
        | [] => simp at h1
        | _ :: _ :: _ => simp at h1
      · have hge2 : 2 ≤ S.length := by omega
        let half := S.length / 2
        let S1 := S.take half
        let S2 := S.drop half
        have hS_eq : S = S1 ++ S2 := (List.take_append_drop half S).symm
        have h1_len : S1.length = half := by dsimp only [S1]; rw [List.length_take]; omega
        have h2_len : S2.length = S.length - half := by dsimp only [S2]; rw [List.length_drop]
        have hnd_app : (S1 ++ S2).Nodup := hS_eq ▸ hS_nd
        have hnd1 : S1.Nodup := (List.nodup_append.mp hnd_app).1
        have hnd2 : S2.Nodup := (List.nodup_append.mp hnd_app).2.1
        have hdisj : ∀ v, v ∈ S1 → v ∉ S2 := fun v hv1 hv2 =>
          (List.nodup_append.mp hnd_app).2.2 v hv1 v hv2 rfl
        let q : CPLineq N := listSumIneq S1 1
        obtain ⟨tL, hvL, hdL⟩ := ih S1.length (by omega) S1 (Nat.le_refl _) hnd1 (by omega)
          (ctx ++ [q]) (FarkasDeriv.pathLast cnf ctx q)
          (fun i ext hi d => by
            have hassoc : (ctx ++ [q]) ++ ext = ctx ++ (q :: ext) := by simp [List.append_assoc]
            obtain ⟨t, hv, hd⟩ := hLeaf i (q :: ext) (hS_eq ▸ List.mem_append_left S2 hi) (hassoc ▸ d)
            exact ⟨t, hassoc.symm ▸ hv, hd⟩)
        have dS2 : FarkasDeriv cnf (ctx ++ [negSlab q]) (listSumIneq S2 1) := by
          let dSum := (dGe1.weaken [negSlab q]).add (FarkasDeriv.pathLast cnf ctx (negSlab q))
          refine dSum.cast (cplineq_ext (fun v => ?_)
            (by dsimp [listSumIneq, negSlab, q, CPLineq.add]))
          dsimp only [CPLineq.add, listSumIneq, negSlab, q]
          rw [hS_eq]
          by_cases hv1 : v ∈ S1
          · have hv2 : v ∉ S2 := hdisj v hv1
            simp [hv1, hv2]
          · by_cases hv2 : v ∈ S2 <;> simp [hv1, hv2]
        obtain ⟨tR, hvR, hdR⟩ := ih S2.length (by omega) S2 (Nat.le_refl _) hnd2 (by omega)
          (ctx ++ [negSlab q]) dS2
          (fun i ext hi d => by
            have hassoc : (ctx ++ [negSlab q]) ++ ext = ctx ++ (negSlab q :: ext) := by
              simp [List.append_assoc]
            obtain ⟨t, hv, hd⟩ := hLeaf i (negSlab q :: ext)
              (hS_eq ▸ List.mem_append_right S1 hi) (hassoc ▸ d)
            exact ⟨t, hassoc.symm ▸ hv, hd⟩)
        have hc1 : ceilLog2 S1.length + 1 ≤ ceilLog2 S.length := by
          rw [h1_len]; exact ceilLog2_half_add_one_le hge2
        have hc2 : ceilLog2 S2.length + 1 ≤ ceilLog2 S.length := by
          rw [h2_len]; exact ceilLog2_sub_half_add_one_le hge2
        refine ⟨.branch q tL tR, by simp [StabbingPlanesTree.isValid, hvL, hvR], ?_⟩
        simp only [StabbingPlanesTree.depth]
        omega

-- Helper: canonical contradiction inequality `0 * x ≥ 1`.
private def contraIneq (N : Nat) : CPLineq N := ⟨fun _ => 0, 1⟩

private theorem contraIneq_isContradiction {N : Nat} : (contraIneq N).isContradiction = true := by
  simp [contraIneq, CPLineq.isContradiction]

-- Helper: the pairwise at-most-one clause for any distinct `i ≠ j` yields `-x_i - x_j ≥ -1`.
private def farkas_atMostOne_pair {N : Nat} (ctx : List (CPLineq N)) {i j : Fin N} (hne : i ≠ j) :
    FarkasDeriv (atMostOneAndAtLeastTwoCNF N) ctx
      ⟨fun v => (if v = i then (-1 : Int) else 0) + (if v = j then (-1 : Int) else 0), -1⟩ := by
  have hmem : ∀ {a b : Fin N}, a.val < b.val →
      ([⟨a, false⟩, ⟨b, false⟩] : Clause N) ∈ atMostOneAndAtLeastTwoCNF N := by
    intro a b hab
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, List.mem_finRange a, ?_⟩)
    exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_finRange b, decide_eq_true hab⟩, rfl⟩
  have hineq : ∀ {a b : Fin N}, a ≠ b →
      clauseToCPLineq ([⟨a, false⟩, ⟨b, false⟩] : Clause N) =
        ⟨fun v => (if v = a then (-1 : Int) else 0) + (if v = b then (-1 : Int) else 0), -1⟩ := by
    intro a b hab
    refine cplineq_ext (fun v => ?_) (by simp [clauseToCPLineq, intSum_cons])
    dsimp only [clauseToCPLineq]
    simp only [intSum_cons, intSum_nil, add_zero, beq_iff_eq]
    by_cases hva : v = a
    · subst hva; simp [hab, hab.symm]
    · by_cases hvb : v = b
      · subst hvb; simp [hab, hab.symm]
      · simp [hva, hvb, Ne.symm hva, Ne.symm hvb]
  by_cases hlt : i.val < j.val
  · exact (FarkasDeriv.clause ctx (hmem hlt)).cast (hineq hne)
  · have hgt : j.val < i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    refine (FarkasDeriv.clause ctx (hmem hgt)).cast ?_
    rw [hineq hne.symm]
    exact cplineq_ext (fun v => by ring) rfl

-- Helper: from `listSumIneq [i, j] 2` (`i ≠ j`), derive `contraIneq N` in 0 branches.
private def farkas_contra_of_pair_ge_two {N : Nat} (ctx : List (CPLineq N)) {i j : Fin N}
    (hne : i ≠ j) (d : FarkasDeriv (atMostOneAndAtLeastTwoCNF N) ctx (listSumIneq [i, j] 2)) :
    FarkasDeriv (atMostOneAndAtLeastTwoCNF N) ctx (contraIneq N) := by
  refine (d.add (farkas_atMostOne_pair ctx hne)).cast (cplineq_ext (fun v => ?_) (by
    dsimp [CPLineq.add, listSumIneq, contraIneq]))
  dsimp only [CPLineq.add, listSumIneq, contraIneq]
  by_cases hvi : v = i
  · subst hvi; simp [hne]
  · by_cases hvj : v = j
    · subst hvj; simp [hne.symm]
    · simp [hvi, hvj]

-- Helper: from `listSumIneq [i] 1` and `listSumIneq [j] 1` (`i ≠ j`), derive `contraIneq N`.
private def farkas_contra_of_two_singles {N : Nat} (ctx : List (CPLineq N)) {i j : Fin N}
    (hne : i ≠ j)
    (di : FarkasDeriv (atMostOneAndAtLeastTwoCNF N) ctx (listSumIneq [i] 1))
    (dj : FarkasDeriv (atMostOneAndAtLeastTwoCNF N) ctx (listSumIneq [j] 1)) :
    FarkasDeriv (atMostOneAndAtLeastTwoCNF N) ctx (contraIneq N) := by
  have dPair : FarkasDeriv (atMostOneAndAtLeastTwoCNF N) ctx (listSumIneq [i, j] 2) := by
    refine (di.add dj).cast (cplineq_ext (fun v => ?_)
      (by dsimp [CPLineq.add, listSumIneq]))
    dsimp only [CPLineq.add, listSumIneq]
    by_cases hvi : v = i
    · subst hvi; simp [hne]
    · by_cases hvj : v = j
      · subst hvj; simp [hne.symm]
      · simp [hvi, hvj]
  exact farkas_contra_of_pair_ge_two ctx hne dPair

-- Helper: from `listSumIneq [i] 2`, derive `contraIneq N` via `boxUpper i` (`-x_i ≥ -1`).
private def farkas_contra_of_single_ge_two {N : Nat} (ctx : List (CPLineq N)) (i : Fin N)
    (d : FarkasDeriv (atMostOneAndAtLeastTwoCNF N) ctx (listSumIneq [i] 2)) :
    FarkasDeriv (atMostOneAndAtLeastTwoCNF N) ctx (contraIneq N) := by
  refine (d.add (FarkasDeriv.boxUpper (atMostOneAndAtLeastTwoCNF N) ctx i)).cast
    (cplineq_ext (fun v => ?_) (by dsimp [CPLineq.add, listSumIneq, contraIneq, spBoxUpper]))
  dsimp only [CPLineq.add, listSumIneq, contraIneq, spBoxUpper]
  by_cases hvi : v = i <;> simp [hvi]

-- Helper: recursive halving from `∑_{v ∈ S} x_v ≥ 2` (`S.Nodup`, `2 ≤ S.length`) to a valid
-- `StabbingPlanesTree` refuting `atMostOneAndAtLeastTwoCNF N` in depth `≤ 2 * ceilLog2 S.length`.
private theorem sp_halve_ge_two {N : Nat}
    (k : Nat) (S : List (Fin N)) (hS_len : S.length ≤ k) (hS_nd : S.Nodup) (hS_ge2 : 2 ≤ S.length)
    (ctx : List (CPLineq N))
    (dGe2 : FarkasDeriv (atMostOneAndAtLeastTwoCNF N) ctx (listSumIneq S 2)) :
    ∃ t : StabbingPlanesTree N,
      t.isValid (atMostOneAndAtLeastTwoCNF N) ctx = true ∧ t.depth ≤ 2 * ceilLog2 S.length := by
  induction k using Nat.strong_induction_on generalizing S ctx with
  | h k ih =>
      by_cases h2 : S.length = 2
      · match S with
        | [i, j] =>
            have hne : i ≠ j := by
              have hnd := List.nodup_cons.mp hS_nd
              exact fun h => hnd.1 (by simp [h])
            let dContra := farkas_contra_of_pair_ge_two ctx hne dGe2
            exact ⟨dContra.toLeaf, dContra.toLeaf_valid contraIneq_isContradiction,
              by simp [FarkasDeriv.toLeaf, StabbingPlanesTree.depth]⟩
        | [] => simp at h2
        | [_] => simp at h2
        | _ :: _ :: _ :: _ => simp at h2
      · have hge3 : 3 ≤ S.length := by omega
        let half := S.length / 2
        let S1 := S.take half
        let S2 := S.drop half
        have hS_eq : S = S1 ++ S2 := (List.take_append_drop half S).symm
        have h1_len : S1.length = half := by dsimp only [S1]; rw [List.length_take]; omega
        have h2_len : S2.length = S.length - half := by dsimp only [S2]; rw [List.length_drop]
        have hnd_app : (S1 ++ S2).Nodup := hS_eq ▸ hS_nd
        have hnd1 : S1.Nodup := (List.nodup_append.mp hnd_app).1
        have hnd2 : S2.Nodup := (List.nodup_append.mp hnd_app).2.1
        have hdisj : ∀ v, v ∈ S1 → v ∉ S2 := fun v hv1 hv2 =>
          (List.nodup_append.mp hnd_app).2.2 v hv1 v hv2 rfl
        have hc1 : ceilLog2 S1.length + 1 ≤ ceilLog2 S.length := by
          rw [h1_len]; exact ceilLog2_half_add_one_le (by omega)
        have hc2 : ceilLog2 S2.length + 1 ≤ ceilLog2 S.length := by
          rw [h2_len]; exact ceilLog2_sub_half_add_one_le (by omega)
        let q1 : CPLineq N := listSumIneq S1 1
        let q2 : CPLineq N := listSumIneq S2 1
        -- Right branch (`ctx ++ [negSlab q1]`): `∑_{S2} x ≥ 2`, recurse on `S2`.
        have dS2_ge2 : FarkasDeriv (atMostOneAndAtLeastTwoCNF N)
            (ctx ++ [negSlab q1]) (listSumIneq S2 2) := by
          let dSum := (dGe2.weaken [negSlab q1]).add (FarkasDeriv.pathLast _ ctx (negSlab q1))
          refine dSum.cast (cplineq_ext (fun v => ?_)
            (by dsimp [listSumIneq, negSlab, q1, CPLineq.add]))
          dsimp only [CPLineq.add, listSumIneq, negSlab, q1]
          rw [hS_eq]
          by_cases hv1 : v ∈ S1
          · have hv2 : v ∉ S2 := hdisj v hv1; simp [hv1, hv2]
          · by_cases hv2 : v ∈ S2 <;> simp [hv1, hv2]
        obtain ⟨tR, hvR, hdR⟩ := ih S2.length (by omega) S2 (Nat.le_refl _) hnd2 (by omega)
          (ctx ++ [negSlab q1]) dS2_ge2
        -- Left-Left branch (`(ctx ++ [q1]) ++ [q2]`): halve `S1`, then halve `S2`, closing on `i ≠ j`.
        have dS1_LL : FarkasDeriv (atMostOneAndAtLeastTwoCNF N) ((ctx ++ [q1]) ++ [q2])
            (listSumIneq S1 1) :=
          (FarkasDeriv.pathLast (atMostOneAndAtLeastTwoCNF N) ctx q1).weaken [q2]
        have dS2_LL : FarkasDeriv (atMostOneAndAtLeastTwoCNF N) ((ctx ++ [q1]) ++ [q2])
            (listSumIneq S2 1) :=
          FarkasDeriv.pathLast (atMostOneAndAtLeastTwoCNF N) (ctx ++ [q1]) q2
        obtain ⟨tLL, hvLL, hdLL⟩ := sp_halve_ge_one S1.length S1 (Nat.le_refl _) hnd1 (by omega)
          ((ctx ++ [q1]) ++ [q2]) dS1_LL (ceilLog2 S2.length)
          (fun i ext1 hi di => by
            obtain ⟨tInner, hvIn, hdIn⟩ := sp_halve_ge_one S2.length S2 (Nat.le_refl _) hnd2
              (by omega) (((ctx ++ [q1]) ++ [q2]) ++ ext1) (dS2_LL.weaken ext1) 0
              (fun j ext2 hj dj => by
                have hij : i ≠ j := fun heq => hdisj i hi (heq ▸ hj)
                let dContra := farkas_contra_of_two_singles
                  ((((ctx ++ [q1]) ++ [q2]) ++ ext1) ++ ext2) hij (di.weaken ext2) dj
                exact ⟨dContra.toLeaf, dContra.toLeaf_valid contraIneq_isContradiction,
                  by simp [FarkasDeriv.toLeaf, StabbingPlanesTree.depth]⟩)
            exact ⟨tInner, hvIn, by omega⟩)
        -- Left-Right branch (`(ctx ++ [q1]) ++ [negSlab q2]`): `∑_{S1} x ≥ 2`.
        have dS1_ge2 : FarkasDeriv (atMostOneAndAtLeastTwoCNF N)
            ((ctx ++ [q1]) ++ [negSlab q2]) (listSumIneq S1 2) := by
          let dSum := ((dGe2.weaken [q1]).weaken [negSlab q2]).add
            (FarkasDeriv.pathLast _ (ctx ++ [q1]) (negSlab q2))
          refine dSum.cast (cplineq_ext (fun v => ?_)
            (by dsimp [listSumIneq, negSlab, q2, CPLineq.add]))
          dsimp only [CPLineq.add, listSumIneq, negSlab, q2]
          rw [hS_eq]
          by_cases hv1 : v ∈ S1
          · have hv2 : v ∉ S2 := hdisj v hv1; simp [hv1, hv2]
          · by_cases hv2 : v ∈ S2 <;> simp [hv1, hv2]
        have hLR : ∃ tLR : StabbingPlanesTree N,
            tLR.isValid (atMostOneAndAtLeastTwoCNF N) ((ctx ++ [q1]) ++ [negSlab q2]) = true ∧
            tLR.depth ≤ 2 * ceilLog2 S1.length := by
          by_cases h1 : S1.length = 1
          · match S1 with
            | [i] =>
                let dContra := farkas_contra_of_single_ge_two
                  ((ctx ++ [q1]) ++ [negSlab q2]) i dS1_ge2
                exact ⟨dContra.toLeaf, dContra.toLeaf_valid contraIneq_isContradiction,
                  by simp [FarkasDeriv.toLeaf, StabbingPlanesTree.depth]⟩
            | [] => simp at h1
            | _ :: _ :: _ => simp at h1
          · exact ih S1.length (by omega) S1 (Nat.le_refl _) hnd1 (by omega)
              ((ctx ++ [q1]) ++ [negSlab q2]) dS1_ge2
        obtain ⟨tLR, hvLR, hdLR⟩ := hLR
        refine ⟨.branch q1 (.branch q2 tLL tLR) tR, ?_, ?_⟩
        · dsimp only [StabbingPlanesTree.isValid]
          rw [hvLL, hvLR, hvR]; rfl
        · simp only [StabbingPlanesTree.depth]
          omega

-- Helper: `clauseToCPLineq` of the `k`-th `atLeastTwoClauses` clause has `coeffs v = if v = k then 0 else 1`
-- and `rhs = 1`.
private theorem atLeastTwo_clause_ineq {N : Nat} (k : Fin N) :
    clauseToCPLineq (((List.finRange N).filter fun j => j != k).map fun j => (⟨j, true⟩ : Lit N)) =
      ⟨fun v => if v = k then 0 else 1, 1⟩ := by
  have hzero : ∀ L : List (Fin N),
      intSum (L.map fun j => (⟨j, true⟩ : Lit N)) (fun l => if l.sign then 0 else 1) = 0 := by
    intro L; induction L with | nil => rfl | cons _ _ ih => simp [intSum_cons, ih]
  refine cplineq_ext (fun v => ?_) (by dsimp [clauseToCPLineq]; rw [hzero]; rfl)
  dsimp only [clauseToCPLineq]
  have hsum : ∀ (L : List (Fin N)), L.Nodup →
      intSum (L.map fun j => (⟨j, true⟩ : Lit N))
        (fun l => if l.var == v then (if l.sign then 1 else -1) else 0) =
      if v ∈ L then 1 else 0 := by
    intro L hnd
    induction L with
    | nil => rfl
    | cons a rest ih =>
        obtain ⟨hna, hndr⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, intSum_cons, ih hndr]
        simp only [beq_iff_eq]
        by_cases hva : a = v
        · subst hva
          simp [hna]
        · simp [hva, Ne.symm hva]
  have hnd : ((List.finRange N).filter fun j => j != k).Nodup :=
    (List.nodup_finRange N).filter _
  rw [hsum _ hnd]
  by_cases hvk : v = k
  · subst hvk; simp
  · have hmem : v ∈ (List.finRange N).filter (fun j => j != k) :=
      List.mem_filter.mpr ⟨List.mem_finRange v, bne_iff_ne.mpr hvk⟩
    simp [hvk, hmem]

-- Helper: `foldr` of `CPLineq.add` evaluates pointwise on `coeffs` and `rhs`.
private theorem foldr_cplineq_add_eval {N : Nat} {α : Type} (L : List α) (f : α → CPLineq N) :
    (∀ v, (L.foldr (fun a acc => (f a).add acc) (.zero N)).coeffs v =
      intSum L (fun a => (f a).coeffs v)) ∧
    (L.foldr (fun a acc => (f a).add acc) (.zero N)).rhs = intSum L (fun a => (f a).rhs) := by
  induction L with
  | nil => exact ⟨fun _ => rfl, rfl⟩
  | cons a rest ih =>
      refine ⟨fun v => ?_, ?_⟩
      · change (f a).coeffs v + (rest.foldr (fun a acc => (f a).add acc) (.zero N)).coeffs v = _
        rw [intSum_cons, ih.1 v]
      · change (f a).rhs + (rest.foldr (fun a acc => (f a).add acc) (.zero N)).rhs = _
        rw [intSum_cons, ih.2]

-- Helper: `intSum` over `L : List (Fin N)` with `L.Nodup` and `v ∈ L` of `if v = k then 0 else 1`
-- equals `L.length - 1`, and `intSum L (fun _ => 1) = L.length`.
private theorem intSum_ne_indicator {N : Nat} (L : List (Fin N)) (hnd : L.Nodup) (v : Fin N) :
    intSum L (fun k => if v = k then (0 : Int) else 1) =
      (L.length : Int) - (if v ∈ L then 1 else 0) := by
  induction L with
  | nil => simp [intSum]
  | cons a rest ih =>
      obtain ⟨hna, hndr⟩ := List.nodup_cons.mp hnd
      simp only [intSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih hndr]
      by_cases hva : v = a
      · subst hva; simp [hna]
      · by_cases hvr : v ∈ rest
        · simp [hva, hvr]
        · simp [hva, hvr]; ring

private theorem intSum_const_one {α : Type} (L : List α) :
    intSum L (fun _ => (1 : Int)) = (L.length : Int) := by
  induction L with
  | nil => rfl
  | cons _ rest ih => simp [intSum_cons, ih]; omega

-- Helper: summing all `atLeastTwoClauses N` clauses + `(N - 1) * negSlab (∑ x ≥ 2)` gives `0 ≥ 1`.
private def farkas_contra_atMostOne_right {N : Nat} (hN : 1 ≤ N) :
    FarkasDeriv (atMostOneAndAtLeastTwoCNF N)
      [negSlab (listSumIneq (List.finRange N) 2)] (contraIneq N) := by
  let qRoot : CPLineq N := listSumIneq (List.finRange N) 2
  let f : Fin N → CPLineq N := fun k => ⟨fun v => if v = k then 0 else 1, 1⟩
  let dAll : FarkasDeriv (atMostOneAndAtLeastTwoCNF N) [negSlab qRoot]
      ((List.finRange N).foldr (fun k acc => (f k).add acc) (.zero N)) :=
    farkasDerivListSum (List.finRange N) f fun k _ => by
      have hmem : (((List.finRange N).filter fun j => j != k).map fun j => (⟨j, true⟩ : Lit N)) ∈
          atMostOneAndAtLeastTwoCNF N :=
        List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange k))
      exact (FarkasDeriv.clause [negSlab qRoot] hmem).cast (atLeastTwo_clause_ineq k)
  let dRoot : FarkasDeriv (atMostOneAndAtLeastTwoCNF N) [negSlab qRoot] (negSlab qRoot) :=
    FarkasDeriv.pathLast (atMostOneAndAtLeastTwoCNF N) [] (negSlab qRoot)
  let dComb := dAll.add (FarkasDeriv.scale (N - 1) dRoot)
  refine dComb.cast (cplineq_ext (fun v => ?_) ?_)
  · change ((List.finRange N).foldr (fun k acc => (f k).add acc) (.zero N)).coeffs v +
        ((N - 1 : Nat) : Int) * (negSlab qRoot).coeffs v = 0
    rw [(foldr_cplineq_add_eval (List.finRange N) f).1 v]
    dsimp only [f, negSlab, qRoot, listSumIneq]
    rw [intSum_ne_indicator (List.finRange N) (List.nodup_finRange N) v]
    simp only [List.length_finRange, List.mem_finRange, ↓reduceIte]
    omega
  · change ((List.finRange N).foldr (fun k acc => (f k).add acc) (.zero N)).rhs +
        ((N - 1 : Nat) : Int) * (negSlab qRoot).rhs = 1
    rw [(foldr_cplineq_add_eval (List.finRange N) f).2]
    dsimp only [f, negSlab, qRoot, listSumIneq]
    rw [intSum_const_one (List.finRange N), List.length_finRange]
    omega

/-- **Constructive `O(log N)`-Depth Stabbing Planes Refutation of `atMostOneAndAtLeastTwoCNF N`
(`atMostOneAndAtLeastTwo_sp_log_depth`):**
for every `2 ≤ N`, there exists a valid `StabbingPlanesProof (atMostOneAndAtLeastTwoCNF N)` whose
depth is at most `2 * Nat.log 2 N + 3`. In particular, for `N = 3 * m` (`1 ≤ m`), `SP` refutes
`atMostOneAndAtLeastTwoCNF (3 * m)` in depth `≤ 2 * Nat.log 2 (3 * m) + 3` while every slab cover
(and every unrestricted `SP` refutation) has size `≥ m` (`atMostOneAndAtLeastTwo_sp_lb`). -/
theorem atMostOneAndAtLeastTwo_sp_log_depth {N : Nat} (hN : 2 ≤ N) :
    ∃ π : StabbingPlanesProof (atMostOneAndAtLeastTwoCNF N),
      spDepth π ≤ 2 * Nat.log 2 N + 3 := by
  let S : List (Fin N) := List.finRange N
  let qRoot : CPLineq N := listSumIneq S 2
  have hS_len : S.length = N := List.length_finRange
  have hS_nd : S.Nodup := List.nodup_finRange N
  obtain ⟨tL, hvL, hdL⟩ := sp_halve_ge_two N S (by omega) hS_nd (by omega)
    [qRoot] (FarkasDeriv.pathLast (atMostOneAndAtLeastTwoCNF N) [] qRoot)
  let dR := farkas_contra_atMostOne_right (N := N) (by omega)
  let tR : StabbingPlanesTree N := dR.toLeaf
  have hvR : tR.isValid (atMostOneAndAtLeastTwoCNF N) [negSlab qRoot] = true :=
    dR.toLeaf_valid contraIneq_isContradiction
  let tRoot : StabbingPlanesTree N := .branch qRoot tL tR
  have hvRoot : tRoot.isValid (atMostOneAndAtLeastTwoCNF N) [] = true := by
    simp [tRoot, StabbingPlanesTree.isValid, hvL, hvR]
  refine ⟨⟨tRoot, hvRoot⟩, ?_⟩
  change tRoot.depth ≤ 2 * Nat.log 2 N + 3
  have hc := ceilLog2_le_log_add_one N
  simp only [tRoot, tR, FarkasDeriv.toLeaf, StabbingPlanesTree.depth]
  rw [hS_len] at hdL
  omega

/-! ## Section 4: `TreeCP ⊊_p SP` & Chvátal–Gomory Rank `1` vs. `n` Synthesis -/

/-- **Unified DGGM Depth, Slab-Cover, `TreeCP`, & Chvátal–Gomory Rank Synthesis
(`dggm_sp_depth_treecp_and_cg_rank_synthesis`):**
Combines all four geometric proof-complexity separations established across Sections 1–3 and the
bridged `SP` / `CG`-rank / matching cores:

1. **Exponential `SP` Depth-vs-Size Separation (`atMostOneAndAtLeastTwoCNF (3 * m)`):** for every
   `1 ≤ m`, every unrestricted-coefficient `SlabCover` has size `≥ m` and every unrestricted `SP`
   refutation has `≥ m` internal queries (`≥ 2 * m + 1` nodes), yet `SP` refutes the exact same
   polynomial-size CNF in logarithmic depth `≤ 2 * Nat.log 2 (3 * m) + 3`.
2. **Strict Polynomial Separation `TreeCP ⊊_p SP`:** Stabbing Planes polynomially simulates
   `Tree-CP`, whereas `Tree-CP` cannot polynomially simulate `SP`.
3. **Matching `CG`-Rank `1` vs. Unbounded `CG`-Rank & Linear `SP` Depth:** on `PM(K_6)`, the
   fractional matching system has exact Chvátal–Gomory rank `1` (`fracMatchingSystem_cgRank_eq_one_K6`,
   since every Edmonds blossom cut lies in the first `CG` closure), whereas on `completeGraph n`
   Tseitin, `CG`-rank grows as `Ω(n ^ 2)` while `SP` depth stays `O(n)` (`sp_vs_cg_rank_separation`),
   and on `allCubeCNF n` (`2 ≤ n`), `SP` depth is tightly `n - 1` with `2 ^ (n - 1)` leaves. -/
theorem dggm_sp_depth_treecp_and_cg_rank_synthesis :
    (∀ m : Nat, 1 ≤ m →
      (∀ cover : List (CPLineq (3 * m)),
        IsSlabCover (cnfToPolySystem (atMostOneAndAtLeastTwoCNF (3 * m))) cover →
        m ≤ cover.length) ∧
      (∀ π : StabbingPlanesProof (atMostOneAndAtLeastTwoCNF (3 * m)),
        m ≤ spInternalNodes π ∧ 2 * m + 1 ≤ spSize π) ∧
      (∃ π : StabbingPlanesProof (atMostOneAndAtLeastTwoCNF (3 * m)),
        spDepth π ≤ 2 * Nat.log 2 (3 * m) + 3)) ∧
    (PSimulates spSystem treeCPSystem ∧ ¬ PSimulates treeCPSystem spSystem) ∧
    ((∀ (n : Nat) (U : Finset (Fin (2 * n))), Odd U.card →
        CGClosure 1 (fracMatchingSystem n) (blossomCutIneq n U)) ∧
      CGPolytope 0 (fracMatchingSystem 3) twoTrianglesHalf ∧
      cpLhsQ (blossomCutIneq 3 k6Tri012) twoTrianglesHalf = 0 ∧
      ¬ CGPolytope 1 (fracMatchingSystem 3) twoTrianglesHalf) ∧
    (∀ C : Nat, ∃ n : Nat, 6 ≤ n ∧
      CGRankAtLeast ((n / 2 - 2) * (n / 2))
        (cnfToPolySystem (tseitinCNF (completeGraph n) (completeOddCharge n))) ∧
      ∃ π_sp : StabbingPlanesProof (tseitinCNF (completeGraph n) (completeOddCharge n)),
        C * spDepth π_sp < (n / 2 - 2) * (n / 2)) ∧
    (∀ {n : Nat}, 2 ≤ n →
      (∀ π : StabbingPlanesProof (allCubeCNF n),
        2 ^ (n - 1) ≤ spLeaves π ∧ 2 ^ n - 1 ≤ spSize π ∧ n - 1 ≤ spDepth π) ∧
      (∃ π : StabbingPlanesProof (allCubeCNF n),
        spDepth π = n - 1 ∧ spLeaves π = 2 ^ (n - 1))) := by
  refine ⟨fun m hm => ?_, ⟨sp_p_simulates_treeCP, treeCP_cannot_p_simulate_sp⟩,
    ⟨fun n U hodd => blossomCutIneq_in_cgClosure_one n U hodd, fracMatchingSystem_cgRank_eq_one_K6⟩,
    fun C => ?_, fun hn => ⟨sp_allCube_exp_size_and_depth_lb hn, sp_allCube_depth_tight hn⟩⟩
  · obtain ⟨hcov, hsp⟩ := atMostOneAndAtLeastTwo_sp_lb m
    exact ⟨hcov, hsp, atMostOneAndAtLeastTwo_sp_log_depth (by omega)⟩
  · obtain ⟨n, hn6, hcg, _, π_sp, hlt⟩ := sp_vs_cg_rank_separation.2 C
    exact ⟨n, hn6, hcg, π_sp, hlt⟩

end PNP.DGGMSpernerStabbingDepthCore

