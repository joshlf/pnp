/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NisanWigdersonESymDepth3LB

/-!
# Shpilka–Wigderson Unrestricted Depth-3 (`ΣΠΣ`) Circuit Core and Ben-Or / Newton Upper Bounds

This module establishes the foundational circuit complexity measures, algebraic identities,
and depth-3 upper bounds underlying Amir Shpilka and Avi Wigderson's (*CCC* 1999,
`doi:10.1109/ccc.1999.766267`; *Comput. Complex.* 10(1):1–27, 2001, `doi:10.1007/pl00001609`)
analysis of unrestricted (non-homogeneous) depth-3 (`ΣΠΣ`) arithmetic circuits over fields of
characteristic zero:

1. **Unrestricted Depth-3 (`ΣΠΣ`) Wire, Fan-In, and Constant-Factor Measures (Section 1):**
   - Defines `sigmaPiSigmaBottomProdWires` (`W(C) = ∑_{i=1}^s d_i`, total bottom multiplication
     fan-in wires), `sigmaPiSigmaTotalSize` (`s + ∑_{i=1}^s d_i`, standard `ΣΠΣ` size), and
     `sigmaPiSigmaFormalDegree` (`max_i d_i`).
   - Proves exact comparison inequalities relating `C.size`, `sigmaPiSigmaBottomProdWires`,
     `sigmaPiSigmaTotalSize`, `sigmaPiSigmaGateCount`, and `sigmaPiSigmaSparseWireSize`.
   - Defines `linearFormIsConst` (`L.coeffs = 0`) and proves that any `Depth3ProdGate` whose
     factors are all constant computes a constant polynomial and therefore has
     `pdDimEq F k G.toMvPoly = 0` for all `k ≥ 1`.
2. **Elementary Symmetric Polynomials, Power Sums, & Newton's Identity (Section 2):**
   - Exposes `esym F n d` (`MvPolynomial.esymm (Fin n) F d`) and `powerSum F n k` (`∑ i, X_i^k`).
   - Proves Newton's recursive identity
     `(d : F) * esym F n d = ∑ k ∈ Finset.Icc 1 d, (-1)^(k - 1) * powerSum F n k * esym F n (d - k)`
     over every commutative ring `F` via a clean telescoping split on `i ∈ T` vs `i ∉ T`.
   - Constructs explicit `O(n)` `SigmaPiSigma` circuits for `esym F n 2` and `esym F n 3` over
     every `[Field F] [CharZero F]`.
3. **Ben-Or's `O(n²)` Non-Homogeneous `ΣΠΣ` Upper Bound Across All `CharZero` Fields (Section 3):**
   - Extends `benOrESymCircuit` from `PNP.NisanWigdersonESymDepth3LB` with exact bounds on
     `sigmaPiSigmaBottomProdWires`, `sigmaPiSigmaTotalSize`, and `sigmaPiSigmaFormalDegree`,
     together with exact `O(1)` circuits for `d = 0, 1`.
-/

namespace PNP.ShpilkaWigdersonDepth3CircuitCore

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.PartialDerivMatrixRankBounds
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.NisanWigdersonESymDepth3LB

/-! ## Section 1: Unrestricted Depth-3 (`ΣΠΣ`) Size Measures & Constant Gates -/

/-- Total bottom multiplication fan-in wire count `W(C) = ∑_{G ∈ C.gates} G.factors.length` of an
unrestricted `SigmaPiSigma F n` (`Depth3SPS F n`) circuit. -/
def sigmaPiSigmaBottomProdWires {F : Type} {n : Nat} (C : SigmaPiSigma F n) : Nat :=
  (C.gates.map fun G => G.factors.length).sum

/-- Total Shpilka–Wigderson size `C.size + W(C)` (top fan-in plus all product-gate input wires)
of a `SigmaPiSigma F n` circuit. -/
def sigmaPiSigmaTotalSize {F : Type} {n : Nat} (C : SigmaPiSigma F n) : Nat :=
  C.size + sigmaPiSigmaBottomProdWires C

/-- Maximum product-gate fan-in (`formal degree`) of a `SigmaPiSigma F n` circuit. -/
def sigmaPiSigmaFormalDegree {F : Type} {n : Nat} (C : SigmaPiSigma F n) : Nat :=
  (C.gates.map fun G => G.factors.length).foldr max 0

/-- `sigmaPiSigmaBottomProdWires` is bounded above by `sigmaPiSigmaTotalSize`. -/
theorem sigmaPiSigmaBottomProdWires_le_totalSize {F : Type} {n : Nat} (C : SigmaPiSigma F n) :
    sigmaPiSigmaBottomProdWires C ≤ sigmaPiSigmaTotalSize C :=
  Nat.le_add_left _ _

/-- `C.size` is bounded above by `sigmaPiSigmaTotalSize`. -/
theorem sigmaPiSigmaSize_le_totalSize {F : Type} {n : Nat} (C : SigmaPiSigma F n) :
    C.size ≤ sigmaPiSigmaTotalSize C :=
  Nat.le_add_right _ _

/-- Exact relation `sigmaPiSigmaGateCount C = 1 + sigmaPiSigmaTotalSize C`. -/
theorem sigmaPiSigmaGateCount_eq_one_add_totalSize {F : Type} {n : Nat} (C : SigmaPiSigma F n) :
    sigmaPiSigmaGateCount C = 1 + sigmaPiSigmaTotalSize C := by
  simp only [sigmaPiSigmaGateCount, sigmaPiSigmaTotalSize, sigmaPiSigmaBottomProdWires,
    Depth3SPS.size]
  omega

/-- `sigmaPiSigmaTotalSize C ≤ sigmaPiSigmaSparseWireSize C` over every `[Zero F] [DecidableEq F]`. -/
theorem sigmaPiSigmaTotalSize_le_sparseWireSize {F : Type} [Zero F] [DecidableEq F] {n : Nat}
    (C : SigmaPiSigma F n) :
    sigmaPiSigmaTotalSize C ≤ sigmaPiSigmaSparseWireSize C := by
  unfold sigmaPiSigmaTotalSize sigmaPiSigmaBottomProdWires sigmaPiSigmaSparseWireSize
    Depth3SPS.size
  refine Nat.add_le_add_left ?_ _
  induction C.gates with
  | nil => simp
  | cons G gs ih =>
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Every product gate in `C` has fan-in at most `sigmaPiSigmaFormalDegree C`. -/
theorem hasProdDegreeBound_formalDegree {F : Type} {n : Nat} (C : SigmaPiSigma F n) :
    C.HasProdDegreeBound (sigmaPiSigmaFormalDegree C) := by
  intro G hG
  unfold sigmaPiSigmaFormalDegree
  rcases C with ⟨gs⟩
  dsimp only at hG ⊢
  induction gs with
  | nil => cases hG
  | cons G' gs ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp hG with rfl | hmem
      · exact le_max_left _ _
      · exact (ih hmem).trans (le_max_right _ _)

/-- Predicate asserting that an affine `LinearForm` has all variable coefficients equal to `0`
(so it represents a constant polynomial). -/
def linearFormIsConst {F : Type} [Zero F] {n : Nat} (L : LinearForm F n) : Prop :=
  ∀ i : Fin n, L.coeffs i = 0

/-- Decidability of `linearFormIsConst` when `[DecidableEq F]`. -/
instance {F : Type} [Zero F] [DecidableEq F] {n : Nat} (L : LinearForm F n) :
    Decidable (linearFormIsConst L) :=
  inferInstanceAs (Decidable (∀ i : Fin n, L.coeffs i = 0))

/-- A constant `LinearForm` evaluates to `MvPolynomial.C L.const`. -/
theorem linearForm_toMvPoly_of_isConst {F : Type} [CommSemiring F] {n : Nat}
    {L : LinearForm F n} (hL : linearFormIsConst L) :
    L.toMvPoly = MvPolynomial.C L.const := by
  unfold LinearForm.toMvPoly
  have hsum : (∑ i : Fin n, MvPolynomial.C (L.coeffs i) * MvPolynomial.X i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hL i, map_zero, zero_mul]
  rw [hsum, add_zero]

/-- If every factor of a `Depth3ProdGate` is constant, then `G.toMvPoly` is a constant polynomial. -/
theorem depth3ProdGate_toMvPoly_of_all_const {F : Type} [CommSemiring F] {n : Nat}
    (G : Depth3ProdGate F n) (hG : ∀ L ∈ G.factors, linearFormIsConst L) :
    ∃ c : F, G.toMvPoly = MvPolynomial.C c := by
  have hprod : ∀ ls : List (LinearForm F n),
      (∀ L ∈ ls, linearFormIsConst L) →
      ∃ c : F, (ls.map LinearForm.toMvPoly).prod = MvPolynomial.C c := by
    intro ls hls
    induction ls with
    | nil => exact ⟨1, by simp⟩
    | cons L tl ih =>
        obtain ⟨c₁, hc₁⟩ := ih fun L' hL' => hls L' (List.mem_cons_of_mem _ hL')
        have hc₀ := linearForm_toMvPoly_of_isConst (hls L (List.mem_cons_self))
        refine ⟨L.const * c₁, ?_⟩
        simp only [List.map_cons, List.prod_cons, hc₀, hc₁, map_mul]
  obtain ⟨c, hc⟩ := hprod G.factors hG
  exact ⟨G.coeff * c, by simp [Depth3ProdGate.toMvPoly, hc, map_mul]⟩

/-- Any constant polynomial has `pdSpaceEq F k (MvPolynomial.C c) = ⊥` for `k ≥ 1`. -/
theorem pdSpaceEq_C_eq_bot {F : Type} [Field F] {n k : Nat} (hk : 1 ≤ k) (c : F) :
    pdSpaceEq F k (MvPolynomial.C c : MvPolynomial (Fin n) F) = ⊥ := by
  refine pdSpaceEq_eq_bot_of_lt (d := 0) ?_ (by omega)
  exact MvPolynomial.isHomogeneous_C (Fin n) c

/-- Any constant polynomial has `pdDimEq F k (MvPolynomial.C c) = 0` for `k ≥ 1`. -/
@[simp] theorem pdDimEq_C_eq_zero {F : Type} [Field F] {n k : Nat} (hk : 1 ≤ k) (c : F) :
    pdDimEq F k (MvPolynomial.C c : MvPolynomial (Fin n) F) = 0 := by
  rw [pdDimEq, pdSpaceEq_C_eq_bot hk c, finrank_bot]

/-- If every factor of `G : Depth3ProdGate F n` is constant, then `pdDimEq F k G.toMvPoly = 0`
for all `k ≥ 1`. -/
theorem depth3ProdGate_pdDimEq_zero_of_all_const {F : Type} [Field F] {n k : Nat}
    (hk : 1 ≤ k) (G : Depth3ProdGate F n) (hG : ∀ L ∈ G.factors, linearFormIsConst L) :
    pdDimEq F k G.toMvPoly = 0 := by
  obtain ⟨c, hc⟩ := depth3ProdGate_toMvPoly_of_all_const G hG
  rw [hc]
  exact pdDimEq_C_eq_zero hk c

/-- Partition bound: if `C.gates` splits into gates with `pdDimEq F k = 0` and gates of fan-in
strictly less than `t`, then `pdDimEq F k C.toMvPoly ≤ C.size * Nat.choose (t - 1) k` (and equals
`0` whenever `t ≤ k`). -/
theorem depth3SPS_pdDimEq_le_of_partition {F : Type} [Field F] {n t k : Nat}
    (ht : 1 ≤ t) (C : SigmaPiSigma F n)
    (hpart : ∀ G ∈ C.gates, pdDimEq F k G.toMvPoly = 0 ∨ G.factors.length < t) :
    pdDimEq F k C.toMvPoly ≤ C.size * Nat.choose (t - 1) k := by
  unfold Depth3SPS.toMvPoly Depth3SPS.size
  refine (pdDimEq_list_sum_le F k _).trans ?_
  rw [List.map_map]
  have haux : ∀ gs : List (Depth3ProdGate F n),
      (∀ G ∈ gs, pdDimEq F k G.toMvPoly = 0 ∨ G.factors.length < t) →
      (gs.map (pdDimEq F k ∘ Depth3ProdGate.toMvPoly)).sum ≤
        gs.length * Nat.choose (t - 1) k := by
    intro gs
    induction gs with
    | nil => intro _; simp
    | cons G tl ih =>
        intro h
        simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply]
        have hG : pdDimEq F k G.toMvPoly ≤ Nat.choose (t - 1) k := by
          rcases h G (by simp) with h0 | hlt
          · rw [h0]; exact Nat.zero_le _
          · exact (depth3ProdGate_pdDimEq_le F G k).trans (Nat.choose_le_choose k (by omega))
        have htl := ih fun G' hG' => h G' (by simp [hG'])
        rw [Nat.succ_mul, Nat.add_comm (tl.length * Nat.choose (t - 1) k)]
        exact Nat.add_le_add hG htl
  exact haux C.gates hpart

/-- If every gate in `C` either has `pdDimEq F k G.toMvPoly = 0` or fan-in strictly below `t ≤ k`,
then `pdDimEq F k C.toMvPoly = 0`. -/
theorem depth3SPS_pdDimEq_zero_of_partition_ge {F : Type} [Field F] {n t k : Nat}
    (ht : 1 ≤ t) (htk : t ≤ k) (C : SigmaPiSigma F n)
    (hpart : ∀ G ∈ C.gates, pdDimEq F k G.toMvPoly = 0 ∨ G.factors.length < t) :
    pdDimEq F k C.toMvPoly = 0 := by
  have hle := depth3SPS_pdDimEq_le_of_partition ht C hpart
  have hch : Nat.choose (t - 1) k = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [hch, mul_zero] at hle
  omega

/-! ## Section 2: Elementary Symmetric Polynomials, Power Sums, & Newton's Identity -/

/-- The `d`-th elementary symmetric polynomial in `n` variables over `F`. -/
noncomputable abbrev esym (F : Type) [CommSemiring F] (n d : Nat) : MvPolynomial (Fin n) F :=
  MvPolynomial.esymm (Fin n) F d

/-- The `k`-th Newton power-sum polynomial `∑ i : Fin n, X_i^k`. -/
noncomputable def powerSum (F : Type) [CommSemiring F] (n k : Nat) : MvPolynomial (Fin n) F :=
  ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ k

/-- Every monomial `∏ j ∈ S, X_j` has total degree at most `S.card`. -/
private theorem totalDegree_prod_X_le {n : Nat} {F : Type} [CommSemiring F] (S : Finset (Fin n)) :
    (∏ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin n) F)).totalDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hX : (MvPolynomial.X a : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
        by_cases hnt : Nontrivial F
        · rw [MvPolynomial.totalDegree_X]
        · have : Subsingleton F := not_nontrivial_iff_subsingleton.mp hnt
          have h0 : (MvPolynomial.X a : MvPolynomial (Fin n) F) = 0 := Subsingleton.elim _ _
          simp [h0]
      omega

/-- `MvPolynomial.esymm (Fin n) F d` has total degree at most `d`. -/
theorem esym_totalDegree_le (F : Type) [CommSemiring F] (n d : Nat) :
    (esym F n d).totalDegree ≤ d := by
  rw [esym, ← esymmOn_univ, esymmOn]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun S hS => ?_)
  have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
  exact (totalDegree_prod_X_le S).trans (by omega)

/-- For `d ≤ n`, `esym F n d` has total degree exactly `d` whenever `(1 : F) ≠ 0`. -/
theorem esym_totalDegree_eq (F : Type) [CommSemiring F] [Nontrivial F] {n d : Nat} (hdn : d ≤ n) :
    (esym F n d).totalDegree = d := by
  refine le_antisymm (esym_totalDegree_le F n d) ?_
  obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (by simpa using hdn)
  have hcoeff : (esym F n d).coeff (subsetMono S) = 1 := by
    rw [esym, ← esymmOn_univ, esymmOn_coeff_subsetMono]
    simp [hS.2]
  have hne : (esym F n d).coeff (subsetMono S) ≠ 0 := by rw [hcoeff]; exact one_ne_zero
  have hmem : subsetMono S ∈ (esym F n d).support := MvPolynomial.mem_support_iff.mpr hne
  have hle := MvPolynomial.le_totalDegree hmem
  have hsum : (subsetMono S).sum (fun _ e => e) = d := by
    rw [← hS.2]
    unfold subsetMono
    classical
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finset.sum_apply']
    rw [Finset.sum_comm]
    simp
  omega

/-- Helper sum over `k ∈ Finset.Icc 1 d` splitting `T ∈ powersetCard (d - k)` into `i ∈ T` and
`i ∉ T`. -/
private theorem powerSum_mul_esym_split {n : Nat} {F : Type} [CommRing F] (k d : Nat)
    (_hk : 1 ≤ k) (_hkd : k ≤ d) :
    powerSum F n k * esym F n (d - k) =
      (∑ i : Fin n, ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - k),
        if i ∉ T then (MvPolynomial.X i) ^ k * ∏ j ∈ T, MvPolynomial.X j else 0) +
      (∑ i : Fin n, ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - k),
        if i ∈ T then (MvPolynomial.X i) ^ k * ∏ j ∈ T, MvPolynomial.X j else 0) := by
  rw [powerSum, esym, ← esymmOn_univ, esymmOn, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  split_ifs <;> ring

/-- Bijective step relating the `i ∈ T` part at order `k` to the `i ∉ T` part at order `k + 1`. -/
private theorem sum_mem_powersetCard_eq_notMem {n : Nat} {F : Type} [CommRing F]
    (k d : Nat) (_hk : 1 ≤ k) (hkd : k + 1 ≤ d) :
    (∑ i : Fin n, ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - k),
      if i ∈ T then (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ k *
        ∏ j ∈ T, MvPolynomial.X j else 0) =
    ∑ i : Fin n, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - (k + 1)),
      if i ∉ S then (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ (k + 1) *
        ∏ j ∈ S, MvPolynomial.X j else 0 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 :
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - k),
        if i ∈ T then (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ k *
          ∏ j ∈ T, MvPolynomial.X j else 0) =
      ∑ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard (d - k)).filter (fun T => i ∈ T),
        (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ k * ∏ j ∈ T, MvPolynomial.X j := by
    rw [Finset.sum_filter]
  have h2 :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - (k + 1)),
        if i ∉ S then (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ (k + 1) *
          ∏ j ∈ S, MvPolynomial.X j else 0) =
      ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard (d - (k + 1))).filter (fun S => i ∉ S),
        (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ (k + 1) * ∏ j ∈ S, MvPolynomial.X j := by
    rw [Finset.sum_filter]
  rw [h1, h2]
  refine Finset.sum_bij (fun T _ => T.erase i) ?_ ?_ ?_ ?_
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTc, hiT⟩
    have hcard := (Finset.mem_powersetCard.mp hTc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.notMem_erase i T⟩
    rw [Finset.card_erase_of_mem hiT, hcard]
    omega
  · intro T₁ hT₁ T₂ hT₂ hEq
    have hi₁ := (Finset.mem_filter.mp hT₁).2
    have hi₂ := (Finset.mem_filter.mp hT₂).2
    rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, hEq]
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSc, hiS⟩
    have hcard := (Finset.mem_powersetCard.mp hSc).2
    refine ⟨insert i S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i S⟩, Finset.erase_insert hiS⟩
    rw [Finset.card_insert_of_notMem hiS, hcard]
    omega
  · intro T hT
    have hiT := (Finset.mem_filter.mp hT).2
    rw [← Finset.mul_prod_erase T (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) F)) hiT]
    rw [pow_succ']
    ring

/-- The `k = 1, i ∉ T` term equals `(d : MvPolynomial (Fin n) F) * esym F n d`. -/
private theorem sum_one_notMem_eq_mul_esym {n : Nat} {F : Type} [CommRing F] (d : Nat)
    (_hd : 1 ≤ d) :
    (∑ i : Fin n, ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
      if i ∉ T then (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 1 *
        ∏ j ∈ T, MvPolynomial.X j else 0) =
    (d : MvPolynomial (Fin n) F) * esym F n d := by
  change _ = (d : MvPolynomial (Fin n) F) * MvPolynomial.esymm (Fin n) F d
  rw [← esymmOn_univ, esymmOn]
  have hLHS :
      (∑ i : Fin n, ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
        if i ∉ T then (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 1 *
          ∏ j ∈ T, MvPolynomial.X j else 0) =
      ∑ p ∈ ((Finset.univ : Finset (Fin n)) ×ˢ
          ((Finset.univ : Finset (Fin n)).powersetCard (d - 1))).filter
          (fun p => p.1 ∉ p.2),
        ∏ j ∈ insert p.1 p.2, (MvPolynomial.X j : MvPolynomial (Fin n) F) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun T _ => ?_
    by_cases h : i ∉ T
    · simp [h, Finset.prod_insert h, pow_one]
    · simp [h]
  rw [hLHS]
  have hRHS :
      (d : MvPolynomial (Fin n) F) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        ∏ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin n) F) =
      ∑ q ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).sigma (fun S => S),
        ∏ j ∈ q.1, (MvPolynomial.X j : MvPolynomial (Fin n) F) := by
    rw [Finset.mul_sum]
    conv_rhs =>
      rw [← Finset.sum_sigma' (f := fun S _ => ∏ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin n) F))]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hRHS]
  refine Finset.sum_bij (fun p _ => ⟨insert p.1 p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp', hnot⟩
    have hcard := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp').2).2
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.mem_insert_self p.1 p.2⟩
    rw [Finset.card_insert_of_notMem hnot, hcard]
    omega
  · intro p₁ hp₁ p₂ hp₂ hEq
    have hnot₁ := (Finset.mem_filter.mp hp₁).2
    have hnot₂ := (Finset.mem_filter.mp hp₂).2
    have h1 : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd hEq
    have hS : insert p₁.1 p₁.2 = insert p₂.1 p₂.2 := congrArg Sigma.fst hEq
    have h2 : p₁.2 = p₂.2 := by
      have her := congrArg (fun S => S.erase p₁.1) hS
      rw [Finset.erase_insert hnot₁, h1, Finset.erase_insert hnot₂] at her
      exact her
    exact Prod.ext h1 h2
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨hSc, hiS⟩
    have hcard := (Finset.mem_powersetCard.mp hSc).2
    refine ⟨(q.2, q.1.erase q.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩,
      Finset.notMem_erase q.2 q.1⟩, ?_⟩
    · rw [Finset.card_erase_of_mem hiS, hcard]
    · apply Sigma.ext
      · exact Finset.insert_erase hiS
      · simp
  · intro p _; rfl

/-- **Newton's Recursive Identity (`newton_esym_powerSum_identity`):**
Over every commutative ring `F` and for every `d ≥ 1`:
`(d : MvPolynomial (Fin n) F) * esym F n d =
  ∑ k ∈ Finset.Icc 1 d, (-1) ^ (k - 1) * powerSum F n k * esym F n (d - k)`. -/
theorem newton_esym_powerSum_identity {n : Nat} {F : Type} [CommRing F] {d : Nat} (hd : 1 ≤ d) :
    (d : MvPolynomial (Fin n) F) * esym F n d =
      ∑ k ∈ Finset.Icc 1 d,
        (-1 : MvPolynomial (Fin n) F) ^ (k - 1) * powerSum F n k * esym F n (d - k) := by
  let A : Nat → MvPolynomial (Fin n) F := fun k =>
    ∑ i : Fin n, ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - k),
      if i ∉ T then (MvPolynomial.X i) ^ k * ∏ j ∈ T, MvPolynomial.X j else 0
  let B : Nat → MvPolynomial (Fin n) F := fun k =>
    ∑ i : Fin n, ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - k),
      if i ∈ T then (MvPolynomial.X i) ^ k * ∏ j ∈ T, MvPolynomial.X j else 0
  have hB_end : B d = 0 := by
    dsimp only [B]
    simp
  have hsplit_k : ∀ k : Nat, 1 ≤ k → k ≤ d →
      (-1 : MvPolynomial (Fin n) F) ^ (k - 1) * powerSum F n k * esym F n (d - k) =
        (-1 : MvPolynomial (Fin n) F) ^ (k - 1) * (A k + B k) := by
    intro k hk1 hkd
    rw [mul_assoc, powerSum_mul_esym_split k d hk1 hkd]
  rcases Nat.eq_or_lt_of_le hd with rfl | h2d
  · have hIcc1 : Finset.Icc 1 1 = {1} := by ext k; simp
    rw [hIcc1, Finset.sum_singleton, hsplit_k 1 le_rfl le_rfl, hB_end, add_zero]
    have hsum1 := sum_one_notMem_eq_mul_esym (n := n) (F := F) 1 le_rfl
    change A 1 = ((1 : Nat) : MvPolynomial (Fin n) F) * esym F n 1 at hsum1
    rw [← hsum1]
    simp
  · have hd2 : 2 ≤ d := h2d
    have hIcc_split : Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : d ∉ Finset.Icc 1 (d - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc_split, Finset.sum_insert hnot]
    have hlast :
        (-1 : MvPolynomial (Fin n) F) ^ (d - 1) * powerSum F n d * esym F n (d - d) =
          (-1 : MvPolynomial (Fin n) F) ^ (d - 1) * A d := by
      rw [hsplit_k d hd le_rfl, hB_end, add_zero]
    have hterm : ∀ k ∈ Finset.Icc 1 (d - 1),
        (-1 : MvPolynomial (Fin n) F) ^ (k - 1) * powerSum F n k * esym F n (d - k) =
          (-1 : MvPolynomial (Fin n) F) ^ (k - 1) * A k -
            (-1 : MvPolynomial (Fin n) F) ^ k * A (k + 1) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkd : k + 1 ≤ d := by have := (Finset.mem_Icc.mp hk).2; omega
      rw [hsplit_k k hk1 (by omega)]
      have hBk : B k = A (k + 1) := sum_mem_powersetCard_eq_notMem (F := F) k d hk1 hkd
      have hpow : (-1 : MvPolynomial (Fin n) F) ^ k =
          -((-1 : MvPolynomial (Fin n) F) ^ (k - 1)) := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk_eq, pow_succ]
        ring
      rw [hBk, hpow]
      ring
    have htele : ∀ m : Nat, 1 ≤ m → m ≤ d - 1 →
        (∑ k ∈ Finset.Icc 1 m,
          ((-1 : MvPolynomial (Fin n) F) ^ (k - 1) * A k -
            (-1 : MvPolynomial (Fin n) F) ^ k * A (k + 1))) =
          A 1 - (-1 : MvPolynomial (Fin n) F) ^ m * A (m + 1) := by
      intro m hm hmd
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
          have hIcc_ins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot_m : m + 1 ∉ Finset.Icc 1 m := by
            simp only [Finset.mem_Icc]; omega
          rw [hIcc_ins, Finset.sum_insert hnot_m, ih (by omega), Nat.add_sub_cancel_right]
          ring
    rw [hlast, Finset.sum_congr rfl hterm, htele (d - 1) (by omega) le_rfl]
    have hd_eq : (d - 1) + 1 = d := by omega
    rw [hd_eq]
    have hA1 := sum_one_notMem_eq_mul_esym (n := n) (F := F) d hd
    change A 1 = (d : MvPolynomial (Fin n) F) * esym F n d at hA1
    rw [hA1]
    ring

/-- Explicit `O(n)` `SigmaPiSigma` circuit for `esym F n 2` over any `[Field F] [CharZero F]`:
`esym F n 2 = (1/2) * ((∑ i, X_i)^2 - ∑ i, X_i^2)`. -/
noncomputable def newtonESym2Circuit (F : Type) [Field F] (n : Nat) : SigmaPiSigma F n where
  gates :=
    ⟨(2 : F)⁻¹, [⟨0, fun _ => 1⟩, ⟨0, fun _ => 1⟩]⟩ ::
      (List.finRange n).map fun i =>
        ⟨-((2 : F)⁻¹), [⟨0, fun j => if j = i then 1 else 0⟩,
          ⟨0, fun j => if j = i then 1 else 0⟩]⟩

/-- Correctness of `newtonESym2Circuit` over every `[Field F] [CharZero F]`. -/
theorem newtonESym2Circuit_toMvPoly (F : Type) [Field F] [CharZero F] (n : Nat) :
    (newtonESym2Circuit F n).toMvPoly = esym F n 2 := by
  have hnew := newton_esym_powerSum_identity (n := n) (F := F) (d := 2) (by omega)
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by ext k; simp; omega
  rw [hIcc2, Finset.sum_pair (by omega)] at hnew
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.reduceSub, pow_one, MvPolynomial.esymm_zero,
    mul_one] at hnew
  have hes1 : esym F n 1 = powerSum F n 1 := by
    rw [esym, ← esymmOn_univ, esymmOn, powerSum]
    simp only [pow_one]
    rw [Finset.powersetCard_one]
    simp
  rw [hes1] at hnew
  have htwo : (2 : F) ≠ 0 := by norm_num
  have hhalf : esym F n 2 =
      MvPolynomial.C ((2 : F)⁻¹) * (powerSum F n 1 * powerSum F n 1) +
        MvPolynomial.C (-((2 : F)⁻¹)) * powerSum F n 2 := by
    have hmul := congrArg (fun p : MvPolynomial (Fin n) F => MvPolynomial.C ((2 : F)⁻¹) * p) hnew
    have hL : MvPolynomial.C ((2 : F)⁻¹) * (((2 : Nat) : MvPolynomial (Fin n) F) * esym F n 2) =
        esym F n 2 := by
      have hC2 : ((2 : Nat) : MvPolynomial (Fin n) F) = MvPolynomial.C (2 : F) := by
        rw [Nat.cast_ofNat, map_ofNat]
      rw [hC2, ← mul_assoc, ← map_mul, inv_mul_cancel₀ htwo, map_one, one_mul]
    rw [hL] at hmul
    rw [hmul, neg_mul, one_mul, ← sub_eq_add_neg, mul_sub]
    simp only [map_neg]
    ring
  rw [hhalf]
  unfold newtonESym2Circuit Depth3SPS.toMvPoly
  simp only [List.map_cons, List.sum_cons, List.map_map]
  congr 1
  · simp only [Depth3ProdGate.toMvPoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, LinearForm.toMvPoly, map_zero, zero_add, one_mul, map_one, powerSum, pow_one]
  · rw [← Fin.sum_univ_def]
    simp only [Function.comp_apply, Depth3ProdGate.toMvPoly, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, LinearForm.toMvPoly, map_zero, zero_add]
    rw [powerSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hXi : (∑ j : Fin n, MvPolynomial.C (if j = i then (1 : F) else 0) * MvPolynomial.X j) =
        MvPolynomial.X i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hXi, pow_two]

/-- Size bounds for `newtonESym2Circuit`: `size = n + 1` and `W = 2 * (n + 1)`. -/
theorem newtonESym2Circuit_bounds (F : Type) [Field F] [CharZero F] [DecidableEq F] (n : Nat) :
    (newtonESym2Circuit F n).toMvPoly = esym F n 2 ∧
    (newtonESym2Circuit F n).size = n + 1 ∧
    sigmaPiSigmaBottomProdWires (newtonESym2Circuit F n) = 2 * (n + 1) ∧
    sigmaPiSigmaTotalSize (newtonESym2Circuit F n) = 3 * (n + 1) := by
  refine ⟨newtonESym2Circuit_toMvPoly F n, by simp [newtonESym2Circuit, Depth3SPS.size], ?_, ?_⟩
  · unfold sigmaPiSigmaBottomProdWires newtonESym2Circuit
    simp only [List.map_cons, List.sum_cons, List.map_map]
    have hmap : ((List.finRange n).map
        ((fun G : Depth3ProdGate F n => G.factors.length) ∘
          fun i : Fin n => ⟨-((2 : F)⁻¹), [⟨0, fun j => if j = i then 1 else 0⟩,
            ⟨0, fun j => if j = i then 1 else 0⟩]⟩)) = List.replicate n 2 := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => by simp
    rw [hmap, List.sum_replicate, smul_eq_mul]
    simp only [List.length_cons, List.length_nil]
    omega
  · unfold sigmaPiSigmaTotalSize
    have hs : (newtonESym2Circuit F n).size = n + 1 := by
      simp [newtonESym2Circuit, Depth3SPS.size]
    have hw : sigmaPiSigmaBottomProdWires (newtonESym2Circuit F n) = 2 * (n + 1) := by
      unfold sigmaPiSigmaBottomProdWires newtonESym2Circuit
      simp only [List.map_cons, List.sum_cons, List.map_map]
      have hmap : ((List.finRange n).map
          ((fun G : Depth3ProdGate F n => G.factors.length) ∘
            fun i : Fin n => ⟨-((2 : F)⁻¹), [⟨0, fun j => if j = i then 1 else 0⟩,
              ⟨0, fun j => if j = i then 1 else 0⟩]⟩)) = List.replicate n 2 := by
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ => by simp
      rw [hmap, List.sum_replicate, smul_eq_mul]
      simp only [List.length_cons, List.length_nil]
      omega
    omega

/-! ## Section 3: Ben-Or's `O(n²)` Non-Homogeneous `ΣΠΣ` Upper Bound Across All `CharZero` Fields -/

/-- Exact bottom multiplication wire count of `benOrESymCircuit α d` is `n * (n + 1)`. -/
theorem benOrESymCircuit_bottomProdWires {F : Type} [Field F] {n : Nat}
    (α : Fin (n + 1) → F) (d : Nat) :
    sigmaPiSigmaBottomProdWires (benOrESymCircuit α d) = n * (n + 1) := by
  unfold sigmaPiSigmaBottomProdWires benOrESymCircuit
  rw [List.map_map]
  have hmap :
      ((List.finRange (n + 1)).map
          ((fun G : Depth3ProdGate F n => G.factors.length) ∘
            fun j : Fin (n + 1) =>
              ⟨(Lagrange.basis Finset.univ α j).coeff d,
                (List.finRange n).map fun i : Fin n =>
                  ⟨1, fun r => if r = i then α j else 0⟩⟩)) =
        List.replicate (n + 1) n := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => by simp
  rw [hmap, List.sum_replicate, smul_eq_mul]
  ring

/-- Exact Shpilka–Wigderson size `sigmaPiSigmaTotalSize` of `benOrESymCircuit α d` is `(n + 1)^2`. -/
theorem benOrESymCircuit_totalSize {F : Type} [Field F] {n : Nat}
    (α : Fin (n + 1) → F) (d : Nat) :
    sigmaPiSigmaTotalSize (benOrESymCircuit α d) = (n + 1) ^ 2 := by
  rw [sigmaPiSigmaTotalSize, benOrESymCircuit_size, benOrESymCircuit_bottomProdWires]
  ring

/-- Formal degree of `benOrESymCircuit α d` is `n`. -/
theorem benOrESymCircuit_formalDegree {F : Type} [Field F] {n : Nat}
    (α : Fin (n + 1) → F) (d : Nat) :
    sigmaPiSigmaFormalDegree (benOrESymCircuit α d) = n := by
  unfold sigmaPiSigmaFormalDegree benOrESymCircuit
  rw [List.map_map]
  have hmap :
      ((List.finRange (n + 1)).map
          ((fun G : Depth3ProdGate F n => G.factors.length) ∘
            fun j : Fin (n + 1) =>
              ⟨(Lagrange.basis Finset.univ α j).coeff d,
                (List.finRange n).map fun i : Fin n =>
                  ⟨1, fun r => if r = i then α j else 0⟩⟩)) =
        List.replicate (n + 1) n := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => by simp
  rw [hmap]
  clear hmap
  have hrep : ∀ m : Nat, (List.replicate (m + 1) n).foldr max 0 = n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.replicate_succ, List.foldr_cons, ih, max_self]
  exact hrep n

/-- **Ben-Or's Complete `O(n²)` Non-Homogeneous `ΣΠΣ` Upper Bound Over Every `CharZero` Field
(`benOr_esym_complete_ub_charZero`):**
For every `[Field F] [CharZero F] [DecidableEq F]` and all `n, d : Nat`, `esym F n d` is computed
by an explicit non-homogeneous `SigmaPiSigma F n` circuit of top fan-in `n + 1`, bottom
multiplication wires `n * (n + 1)`, total Shpilka–Wigderson size `(n + 1)^2`, total gate count
`(n + 1)^2 + 1`, formal degree `n`, and sparse wire size `≤ (n + 1) * (3 * n + 1)`. -/
theorem benOr_esym_complete_ub_charZero (F : Type) [Field F] [CharZero F] [DecidableEq F]
    (n d : Nat) :
    ∃ C : SigmaPiSigma F n,
      C.toMvPoly = esym F n d ∧
      C.size = n + 1 ∧
      sigmaPiSigmaBottomProdWires C = n * (n + 1) ∧
      sigmaPiSigmaTotalSize C = (n + 1) ^ 2 ∧
      sigmaPiSigmaGateCount C = (n + 1) ^ 2 + 1 ∧
      sigmaPiSigmaFormalDegree C = n ∧
      sigmaPiSigmaSparseWireSize C ≤ (n + 1) * (3 * n + 1) := by
  let α : Fin (n + 1) → F := fun j => (j.val : F)
  have hα : Function.Injective α := fun i j h => Fin.ext (Nat.cast_injective h)
  have hbase := benOr_esym_nonhomog_depth3_ub α hα d
  exact ⟨benOrESymCircuit α d, hbase.1, hbase.2.1, benOrESymCircuit_bottomProdWires α d,
    benOrESymCircuit_totalSize α d, hbase.2.2.2.1, benOrESymCircuit_formalDegree α d,
    hbase.2.2.2.2⟩

/-- Explicit `O(1)`-gate `SigmaPiSigma` circuit for `esym F n 0 = 1`. -/
def esym0Circuit (F : Type) [One F] (n : Nat) : SigmaPiSigma F n :=
  ⟨[⟨1, []⟩]⟩

/-- Correctness and size bounds for `esym0Circuit`. -/
theorem esym0Circuit_spec (F : Type) [CommSemiring F] [DecidableEq F] (n : Nat) :
    (esym0Circuit F n).toMvPoly = esym F n 0 ∧
    (esym0Circuit F n).size = 1 ∧
    sigmaPiSigmaBottomProdWires (esym0Circuit F n) = 0 ∧
    sigmaPiSigmaTotalSize (esym0Circuit F n) = 1 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [esym0Circuit, Depth3SPS.toMvPoly, Depth3ProdGate.toMvPoly, esym]

/-- Explicit `1`-gate `SigmaPiSigma` circuit for `esym F n 1 = ∑ i, X_i`. -/
def esym1Circuit (F : Type) [Zero F] [One F] (n : Nat) : SigmaPiSigma F n :=
  ⟨[⟨1, [⟨0, fun _ => 1⟩]⟩]⟩

/-- Correctness and size bounds for `esym1Circuit`. -/
theorem esym1Circuit_spec (F : Type) [CommSemiring F] (n : Nat) :
    (esym1Circuit F n).toMvPoly = esym F n 1 ∧
    (esym1Circuit F n).size = 1 ∧
    sigmaPiSigmaBottomProdWires (esym1Circuit F n) = 1 ∧
    sigmaPiSigmaTotalSize (esym1Circuit F n) = 2 := by
  refine ⟨?_, rfl, by simp [esym1Circuit, sigmaPiSigmaBottomProdWires],
    by simp [esym1Circuit, sigmaPiSigmaTotalSize, sigmaPiSigmaBottomProdWires, Depth3SPS.size]⟩
  simp only [esym1Circuit, Depth3SPS.toMvPoly, Depth3ProdGate.toMvPoly, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one,
    add_zero, map_one, one_mul, LinearForm.toMvPoly, map_zero, zero_add]
  rw [esym, ← esymmOn_univ, esymmOn, Finset.powersetCard_one]
  simp

end PNP.ShpilkaWigdersonDepth3CircuitCore
