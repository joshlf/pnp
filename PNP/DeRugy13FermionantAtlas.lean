/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DeRugy13FermionantCore
import PNP.DeRugy13FermionantGadget
import PNP.DeRugy13FermionantReduction

/-!
# De Rugy-Altherre (2013) Fermionant Algebraic Complexity Atlas

Unified synthesis of Section 3 and Appendix A of Nicolas de Rugy-Altherre, *"Determinant versus
Permanent: salvation via generalization? The algebraic complexity of the Fermionant and the
Immanant"* (*CiE 2013*, LNCS 7921 pp. 87–96, `https://arxiv.org/abs/1309.2156`,
`https://doi.org/10.1007/978-3-642-39053-1_10`), together with an inline, characteristic-free,
zero-black-box proof of `Ferm_k ∈ VNP` and a bridge to Cai–Chen–Li's quadratic determinantal
complexity lower bounds:

1. **Fermionant Foundations & Characteristic-Free `VNP` (`DeRugy13FermionantCore`):**
   - Formalizes `numCycles`, `fermionant`, `fermionantPoly`, `fermionantFlatPoly`, and cycle-cover
     strata `cycleCoverCoeff` / `hamPoly` / `permPoly`.
   - Proves exact specializations `Ferm_0 = 0`, `Ferm_1 = det` (in `VP` via Bird's division-free
     `O(n^4)` DAG `birdDetDAG`), and `Ferm_{-1} = (-1)^n perm`.
   - Proves `Ferm_k ∈ VNP` over every commutative ring `R` via the unique `(P, L, D, R)`
     cycle-leader/distance witness compiled into an explicit `ArithCirc` / `ArithDAG` verifier
     (`w = 3 n^2 + n`, `size ≤ 36 n^3 + 50 n^2 + 52 n + 30`, `deg ≤ 11 n^2 + 12 n`), with a
     negative control showing non-uniqueness when the root-leader equality is omitted.
2. **Repaired 3-Vertex Iff-Gadget & `Lemma 1` (`DeRugy13FermionantGadget`):**
   - Repairs the printed `(p₃, p₂)` matrix typo (`+1 → -1/k`) and Figure 2 arrow-direction
     ambiguity, with formal negative-control refutations of both.
   - Proves the master proxy-preserving single-gadget collapse theorem across all 6 boundary-flux
     routing classes (including both cross-over routings), verifies all 7 degenerate self-loop and
     shared-endpoint configurations, and establishes multi-gadget `Lemma 1` with exact global
     vertex-parity sign `(-1)^{|α| + 3 m}`.
3. **Proxy-Chained `P_l(G)` (`Lemma 2`), Vandermonde Extraction, `Theorem 1`, & `CaiChenLi` Bridge
   (`DeRugy13FermionantReduction`):**
   - Constructs the zero-parallel-edge proxy-chained duplication graph `P_{t + 1}(G)` of size
     `n (t + 1) + 3 n^2 t`, proves `Lemma 2` with exact sign and `(inv2 * (1 - k))^{(n^2 - n) t}`
     factor, and refutes the misstated `diag(α, …, α^n)` factor at `n = 2, k = 2`.
   - Proves Vandermonde nonsingularity and linear-projection extraction of `c_m`, `Ham_n`, and
     `Perm_n` over arbitrary fields (with a `ZMod 5` counterexample showing necessity of the
     distinct-powers guard), proves `VP`-closure under Valiant `LinearProjectionCReduction`,
     proves `Theorem 1` over arbitrary fields and unconditionally over `ℚ`, and transfers
     Cai–Chen–Li's quadratic determinantal complexity lower bounds to `Ferm_{-1}` in characteristic
     `0` and every odd prime characteristic `p`.
-/

set_option autoImplicit false

namespace PNP.DeRugy13FermionantAtlas

open scoped BigOperators Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.CaiChenLiCharNe2HessianCore
open PNP.DeRugy13FermionantCore
open PNP.DeRugy13FermionantGadget
open PNP.DeRugy13FermionantReduction

attribute [local instance] fintypeMultiGadgetVert decidableEqMultiGadgetVert

/-- **Unified Formal Package for De Rugy-Altherre (2013) Fermionant Complexity (`Section 3`,
`Appendix A`, Characteristic-Free `VNP`, and `CaiChenLi` Bridge):**
Bundles all core algebraic identities, `VP`/`VNP` membership certificates, repaired iff-gadget
lemmas (including all 7 degenerate edge configurations), `Lemma 1`, `Lemma 2`, Vandermonde
stratum/permanent extraction, `VP`-closure of projection `c`-reductions, `Theorem 1` over arbitrary
fields and unconditionally over `ℚ`, Cai–Chen–Li determinantal lower bounds for `Ferm_{-1}`, and
all five formal negative controls. -/
structure DeRugy13FermionantDichotomy : Prop where
  -- Exact algebraic specializations `Ferm_0 = 0`, `Ferm_1 = det`, and `Ferm_{-1} = (-1)^n perm`
  -- over every commutative ring `R`.
  specializations :
    ∀ (R : Type) [CommRing R] (n : ℕ),
      (1 ≤ n → fermionantFlatPoly R 0 n = 0) ∧
      fermionantFlatPoly R 1 n = detFlatPoly R n ∧
      fermionantFlatPoly R (-1) n = (-1 : MvPolynomial (Fin (n * n)) R) ^ n * permFlatPoly R n
  -- Explicit `VP` circuit upper bounds at `k = 0` and `k = 1` (wired to `birdDetDAG`).
  vp_upper_bounds :
    ∀ (R : Type) [CommRing R] (n : ℕ),
      (1 ≤ n → HasAlgCircuitSize R (n * n) (fermionantFlatPoly R 0 n) 1 0) ∧
      HasAlgCircuitSize R (n * n) (fermionantFlatPoly R 1 n)
        (4 * n ^ 4 + 5 * n ^ 3 + n ^ 2 + 2) n
  -- Characteristic-free zero-black-box `Ferm_k ∈ VNP` over every commutative ring `R` and
  -- parameter `k : R`.
  vnp_membership :
    ∀ (R : Type) [CommRing R] (k : R) (n : ℕ),
      HasVNPWitness R (n * n) (fermionantFlatPoly R k n)
        (fermVnpWitnessLen n) (fermVnpSizeBound n) (fermVnpDegBound n)
  -- Repaired `3 × 3` internal gadget raw fermionant equals `inv2 * (1 - k)` over every ring
  -- with `k * invK = 1`.
  gadget_inner :
    ∀ {R : Type} [CommRing R] (k invK inv2 : R), k * invK = 1 →
      rawFermionant k (iffGadgetInnerMat invK inv2) = inv2 * (1 - k)
  -- Single iff-gadget signed collapse holds for every distinct directed edge pair `(u, v) ≠ (u', v')`,
  -- subsuming all 7 degenerate self-loop and shared-endpoint configurations.
  gadget_single :
    ∀ {α R : Type} [Fintype α] [DecidableEq α] [CommRing R]
      (A : Matrix α α R) (u v u' v' : α), (u, v) ≠ (u', v') →
      ∀ (k invK inv2 : R), k * invK = 1 →
        fermionant k (iffGadgetMatrix A u v u' v' invK inv2) =
          (-1 : R) ^ (Fintype.card α + 3) *
            ∑ π : Equiv.Perm α,
              iffMatchFactor k inv2 (decide (π u = v)) (decide (π u' = v')) *
                (-k) ^ (numCycles π) * ∏ i : α, A i (π i)
  -- `Lemma 1` (multi-gadget simultaneous insertion on pairwise-distinct edge pairs) with exact
  -- global parity `(-1)^{|α| + 3 * L.length}`.
  lemma1_multi_gadget :
    ∀ {α R : Type} [Fintype α] [DecidableEq α] [CommRing R]
      (A : Matrix α α R) (k invK inv2 : R), k * invK = 1 →
      ∀ (L : List ((α × α) × (α × α))), PairsEdgesNodup L →
        fermionant k (applyIffGadgets A invK inv2 L) =
          (-1 : R) ^ (Fintype.card α + 3 * L.length) *
            ∑ π : Equiv.Perm α,
              (L.map fun p =>
                iffMatchFactor k inv2 (decide (π p.1.1 = p.1.2))
                  (decide (π p.2.1 = p.2.2))).prod *
                (-k) ^ (numCycles π) * ∏ i : α, A i (π i)
  -- `Lemma 2` (proxy-chained duplication `P_{t + 1}(G)`): zero parallel edges (`dupProxy`
  -- injective) and exact formal polynomial projection identity.
  lemma2_duplication :
    (∀ n t : ℕ, Function.Injective (dupProxy n t)) ∧
    ∀ (R : Type) [CommRing R] (k invK inv2 : R), k * invK = 1 →
      ∀ {n : ℕ}, 1 ≤ n → ∀ t : ℕ,
        MvPolynomial.aeval (fun idx => (flatMat (dupFinSpec n invK inv2 t) idx).toMvPoly)
          (fermionantFlatPoly R k (dupVertCount n t)) =
          MvPolynomial.C (dupScaleFactor k inv2 n t) *
            ∑ m : Fin n,
              MvPolynomial.C (((-k) ^ (t + 1)) ^ (m.val + 1)) * cycleCoverFlatPoly R n (m.val + 1)
  -- `VP`-closure under Valiant linear-combination projection `c`-reductions.
  vp_closure_c_reduction :
    ∀ {K : Type} [CommRing K] {m t Nmax Smax Dmax : ℕ}
      {f : MvPolynomial (Fin m) K} {g : (N : ℕ) → MvPolynomial (Fin (N * N)) K},
      LinearProjectionCReduction K f g t Nmax →
      (∀ N ≤ Nmax, HasAlgCircuitSize K (N * N) (g N) Smax Dmax) →
      HasAlgCircuitSize K m f (1 + t * (Smax + 3)) Dmax
  -- `Theorem 1` (General Field Version): `Ferm_k ∈ VNP`, `VP` at `k ∈ {0, 1}`, direct `1`-call
  -- reduction at `k = -1`, and `n`-call projection `c`-reductions from `c_m`, `Ham_n`, and `Perm_n`
  -- whenever `(2 : K) ≠ 0`, `k ≠ 0, 1`, and powers `r ↦ (-k)^{r + 1}` are distinct on `Fin n`.
  theorem1_field :
    ∀ (K : Type) [Field K] (k : K),
      (∀ n : ℕ, HasVNPWitness K (n * n) (fermionantFlatPoly K k n)
        (fermVnpWitnessLen n) (fermVnpSizeBound n) (fermVnpDegBound n)) ∧
      (k = 0 → ∀ {n : ℕ}, 1 ≤ n → HasAlgCircuitSize K (n * n) (fermionantFlatPoly K k n) 1 0) ∧
      (k = 1 → ∀ n : ℕ, HasAlgCircuitSize K (n * n) (fermionantFlatPoly K k n)
        (4 * n ^ 4 + 5 * n ^ 3 + n ^ 2 + 2) n) ∧
      (k = -1 → ∀ n : ℕ,
        Nonempty (LinearProjectionCReduction K (permFlatPoly K n) (fermionantFlatPoly K k) 1 n)) ∧
      ((2 : K) ≠ 0 → k ≠ 0 → k ≠ 1 →
        ∀ {n : ℕ}, 1 ≤ n → Function.Injective (fun r : Fin n => (-k) ^ (r.val + 1)) →
          (∀ m : Fin n, Nonempty (LinearProjectionCReduction K (cycleCoverFlatPoly K n (m.val + 1))
            (fermionantFlatPoly K k) n (3 * n ^ 3))) ∧
          Nonempty (LinearProjectionCReduction K (hamFlatPoly K n)
            (fermionantFlatPoly K k) n (3 * n ^ 3)) ∧
          Nonempty (LinearProjectionCReduction K (permFlatPoly K n)
            (fermionantFlatPoly K k) n (3 * n ^ 3)))
  -- `Theorem 1` (Unconditional Rational Dichotomy over `ℚ`): complete dichotomy for all `k : ℚ`
  -- between `VP` (`k ∈ {0, 1}`) and `VNP`-completeness under Valiant projection `c`-reductions
  -- (`k ∉ {0, 1}`).
  theorem1_rat :
    ∀ k : ℚ,
      (k = 0 ∨ k = 1 → ∀ {n : ℕ}, 1 ≤ n →
        HasAlgCircuitSize ℚ (n * n) (fermionantFlatPoly ℚ k n)
          (4 * n ^ 4 + 5 * n ^ 3 + n ^ 2 + 2) n) ∧
      (k ≠ 0 ∧ k ≠ 1 →
        (∀ n : ℕ, HasVNPWitness ℚ (n * n) (fermionantFlatPoly ℚ k n)
          (fermVnpWitnessLen n) (fermVnpSizeBound n) (fermVnpDegBound n)) ∧
        (∀ {n : ℕ}, 1 ≤ n → ∃ t ≤ n,
          Nonempty (LinearProjectionCReduction ℚ (permFlatPoly ℚ n)
            (fermionantFlatPoly ℚ k) t (3 * n ^ 3))) ∧
        (∀ {n Smax Dmax : ℕ}, 1 ≤ n →
          (∀ N ≤ 3 * n ^ 3, HasAlgCircuitSize ℚ (N * N) (fermionantFlatPoly ℚ k N) Smax Dmax) →
          HasAlgCircuitSize ℚ (n * n) (permFlatPoly ℚ n) (1 + n * (Smax + 3)) Dmax))
  -- Cai–Chen–Li quadratic determinantal complexity lower bounds transferred to `Ferm_{-1}` in
  -- characteristic `0` and every odd prime characteristic `p`.
  ccl_det_lower_bounds :
    (∀ {F : Type} [Field F] [CharZero F] {n m : ℕ},
      HasDetRep F (fermionantPoly F (-1) (n + 1)) m → (n - 2) * (n - 3) ≤ 2 * m) ∧
    (∀ {F : Type} [Field F] {p : ℕ} [CharP F p],
      Nat.Prime p → p ≠ 2 → ∀ {N m : ℕ},
        HasDetRep F (fermionantPoly F (-1) N) m → (N - p - 2) * (N - p - 3) ≤ 2 * m)
  -- Five formal negative controls certifying necessity of every repair and guard:
  -- printed matrix typo, Figure 2 arrow reversal, `diag(α, …, α^n)` exponent error, `ZMod 5`
  -- distinct-powers failure, and root-leader constraint necessity in `(P, L, D, R)` witnesses.
  negative_controls :
    (let k : ℚ := 2; (-k) ^ 2 * ((1 / k) * (-1 / k)) + (-k) ^ 1 * (1 * 1) = -(k + 1) ∧
      -(k + 1) ≠ 0) ∧
    (let k : ℚ := 2; (-k) ^ 1 * (1 * (1 / (2 * k))) + (1 * (-1 / 2)) = -1 ∧ (-1 : ℚ) ≠ 0) ∧
    (let k : ℚ := 2; let inv2 : ℚ := (2 : ℚ)⁻¹; let α : ℚ := (inv2 * (1 - k)) ^ (2 * 2 - 2);
      α = (1 : ℚ) / 4 ∧ dupScaleFactor k inv2 2 0 = 1 ∧ dupScaleFactor k inv2 2 0 ≠ α ^ 1 ∧
      dupScaleFactor k inv2 2 1 = 1 / 4 ∧ dupScaleFactor k inv2 2 1 ≠ α ^ 2) ∧
    ((2 : ZMod 5) ≠ 0 ∧ (2 : ZMod 5) ≠ 1 ∧ (2 : ZMod 5) ≠ -1 ∧
      (-(2 : ZMod 5)) ^ 1 = (-(2 : ZMod 5)) ^ 5 ∧ (vandermondeCoeffMat (ZMod 5) 2 5).det = 0) ∧
    (let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      let P : Fin 2 → Fin 2 → Bool := canonP π
      let L : Fin 2 → Fin 2 → Bool := fun _ a => decide (a = 0)
      let D₁ : Fin 2 → Fin 2 → Bool := fun i r => decide (r = i)
      let R₁ : Fin 2 → Bool := fun i => decide (i = 0)
      let D₂ : Fin 2 → Fin 2 → Bool := fun i r => decide (r = π i)
      let R₂ : Fin 2 → Bool := fun i => decide (i = 1)
      R₁ ≠ R₂ ∧ (∀ i, R₁ i = D₁ i 0) ∧ (∀ i, R₂ i = D₂ i 0) ∧
      (∀ i j, P i j = true → ∀ a, L i a = L j a) ∧
      (∀ i j, P i j = true → R₁ j = false →
        ∃ r : Fin 1, D₁ i ⟨r.val, by omega⟩ = true ∧ D₁ j ⟨r.val + 1, by omega⟩ = true) ∧
      (∀ i j, P i j = true → R₂ j = false →
        ∃ r : Fin 1, D₂ i ⟨r.val, by omega⟩ = true ∧ D₂ j ⟨r.val + 1, by omega⟩ = true))

/-- **Main Atlas Theorem:** `DeRugy13FermionantDichotomy` holds with zero custom axioms. -/
theorem deRugy13FermionantDichotomy_holds : DeRugy13FermionantDichotomy where
  specializations := fun R _ n =>
    ⟨fun hn => fermionantFlatPoly_zero R hn, fermionantFlatPoly_one R n,
      fermionantFlatPoly_neg_one R n⟩
  vp_upper_bounds := fun R _ n =>
    ⟨fun hn => fermionant_zero_hasAlgCircuitSize R hn, fermionant_one_hasAlgCircuitSize R n⟩
  vnp_membership := fun R _ k n => fermionantFlatPoly_in_VNP R k n
  gadget_inner := fun k invK inv2 hk => rawFermionant_iffGadgetInnerMat k invK inv2 hk
  gadget_single := fun A u v u' v' hne k invK inv2 hk =>
    fermionant_iffGadget A u v u' v' hne k invK inv2 hk
  lemma1_multi_gadget := fun A k invK inv2 hk L hnd =>
    fermionant_applyIffGadgets A k invK inv2 hk L hnd
  lemma2_duplication :=
    ⟨dupProxy_injective, fun R _ k invK inv2 hk _ hn t =>
      lemma2_fermionantFlatPoly R k invK inv2 hk hn t⟩
  vp_closure_c_reduction := fun red horacle =>
    hasAlgCircuitSize_of_linearProjectionCReduction red horacle
  theorem1_field := fun K _ k => deRugy13_theorem1_field K k
  theorem1_rat := fun k => deRugy13_theorem1_rat k
  ccl_det_lower_bounds :=
    ⟨fermionant_neg_one_detRep_lower_bound_charZero,
      fun hp hp2 => fermionant_neg_one_detRep_lower_bound_odd_prime hp hp2⟩
  negative_controls :=
    ⟨printedMatrix_typo_breaks_case01, fig2_reversed_arrows_breaks_case10,
      diag_alpha_pow_l_refutation, gf5_distinct_powers_counterexample,
      witness_nonunique_without_root_eq_selfL⟩

/-- Verification bundle for all seven degenerate self-loop and shared-endpoint iff-gadget cases. -/
theorem deRugy13_all_seven_degenerate_gadget_cases {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] (A : Matrix α α R) (k invK inv2 : R) (hk : k * invK = 1) :
    (∀ {u u' : α}, u ≠ u' → fermionant k (iffGadgetMatrix A u u u' u' invK inv2) =
      (-1 : R) ^ (Fintype.card α + 3) * ∑ π : Equiv.Perm α,
        iffMatchFactor k inv2 (decide (π u = u)) (decide (π u' = u')) *
          (-k) ^ (numCycles π) * ∏ i : α, A i (π i)) ∧
    (∀ {u v' : α}, u ≠ v' → fermionant k (iffGadgetMatrix A u u u v' invK inv2) =
      (-1 : R) ^ (Fintype.card α + 3) * ∑ π : Equiv.Perm α,
        iffMatchFactor k inv2 (decide (π u = u)) (decide (π u = v')) *
          (-k) ^ (numCycles π) * ∏ i : α, A i (π i)) ∧
    (∀ {u v : α}, u ≠ v → fermionant k (iffGadgetMatrix A u v v v invK inv2) =
      (-1 : R) ^ (Fintype.card α + 3) * ∑ π : Equiv.Perm α,
        iffMatchFactor k inv2 (decide (π u = v)) (decide (π v = v)) *
          (-k) ^ (numCycles π) * ∏ i : α, A i (π i)) ∧
    (∀ (u : α) {v v' : α}, v ≠ v' → fermionant k (iffGadgetMatrix A u v u v' invK inv2) =
      (-1 : R) ^ (Fintype.card α + 3) * ∑ π : Equiv.Perm α,
        iffMatchFactor k inv2 (decide (π u = v)) (decide (π u = v')) *
          (-k) ^ (numCycles π) * ∏ i : α, A i (π i)) ∧
    (∀ {u u' : α} (v : α), u ≠ u' → fermionant k (iffGadgetMatrix A u v u' v invK inv2) =
      (-1 : R) ^ (Fintype.card α + 3) * ∑ π : Equiv.Perm α,
        iffMatchFactor k inv2 (decide (π u = v)) (decide (π u' = v)) *
          (-k) ^ (numCycles π) * ∏ i : α, A i (π i)) ∧
    (∀ {u v : α}, u ≠ v → fermionant k (iffGadgetMatrix A u v v u invK inv2) =
      (-1 : R) ^ (Fintype.card α + 3) * ∑ π : Equiv.Perm α,
        iffMatchFactor k inv2 (decide (π u = v)) (decide (π v = u)) *
          (-k) ^ (numCycles π) * ∏ i : α, A i (π i)) ∧
    (∀ {u v : α} (w : α), u ≠ v → fermionant k (iffGadgetMatrix A u v v w invK inv2) =
      (-1 : R) ^ (Fintype.card α + 3) * ∑ π : Equiv.Perm α,
        iffMatchFactor k inv2 (decide (π u = v)) (decide (π v = w)) *
          (-k) ^ (numCycles π) * ∏ i : α, A i (π i)) :=
  ⟨fun h => fermionant_iffGadget_two_selfLoops A h k invK inv2 hk,
   fun h => fermionant_iffGadget_selfLoop_sharedTail A h k invK inv2 hk,
   fun h => fermionant_iffGadget_selfLoop_sharedHead A h k invK inv2 hk,
   fun u {_ _} h => fermionant_iffGadget_sharedTail A u h k invK inv2 hk,
   fun v h => fermionant_iffGadget_sharedHead A v h k invK inv2 hk,
   fun h => fermionant_iffGadget_antiparallel A h k invK inv2 hk,
   fun w h => fermionant_iffGadget_directedChain A w h k invK inv2 hk⟩

end PNP.DeRugy13FermionantAtlas
