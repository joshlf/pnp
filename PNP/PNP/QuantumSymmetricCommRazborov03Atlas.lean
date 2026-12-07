/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Razborov03QuantumDisjointnessLBTheorem
import PNP.PatternMatrixMethodSherstovAtlas
import PNP.SherstovDiscrepancyAndCommLB
import PNP.DeterministicQueryLiftingCore

/-!
# Atlas: Quantum Communication Complexity of Symmetric Predicates (Razborov 2003)

This atlas unifies the four-module formalization of Alexander A. Razborov, *"Quantum
communication complexity of symmetric predicates"*, *Izvestiya: Mathematics* 67(1):145–159
(2003), `doi:10.1070/im2003v067n01abeh000422` (arXiv:quant-ph/0204025), verified in Lean 4
using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Architecture (four pillars)

1. **`JohnsonSchemeSpectral`** (`PNP.Razborov03JohnsonSchemeCore`): the Johnson scheme
   `J(n, k)`, intersection matrices `A_t`, exact row sums and Frobenius norms, exact spectral
   norms via the Schur test, Bose–Mesner commutativity, and the `V₁` eigenvectors with the sharp
   Kneser ratio `(n - k) |λ₁(A₀)| = k λ₀(A₀)`.
2. **`EntangledQuantumDiscrepancy`** (`PNP.Razborov03GeneralizedDiscrepancyCore`): qubit
   protocols with arbitrary prior entanglement, the Kremer–Yao–Razborov decomposition, the
   `4^c` factorization of acceptance probabilities, and Razborov's matrix method.
3. **`QuantumDisjointnessAndSymmetricLB`** (`PNP.Razborov03QuantumDisjointnessLBTheorem`):
   `Q^*(DISJ_m) = Ω(√m)`, `Q^*(IP_m) = Θ(m)`, last-transition and threshold predicates, and the
   exact `(2m + 1)`-qubit protocol.
4. **`PublishedSherstovAndGPWBridges`** (this module): the quantum pattern-matrix theorem
   `sherstov_patternMatrix_qcomm_lb` for every block size `t` (Sherstov's quantum corollary of
   Razborov's method), stated alongside the published randomized pattern-matrix bounds
   (`PNP.SherstovDiscrepancyAndCommLB`), the published dual spectral bound
   (`PNP.SherstovPatternMatrixSpectrumCore`), the published atlas package
   (`PNP.PatternMatrixMethodSherstovAtlas`), and the published query-to-communication upper
   bound and partition bound (`PNP.DeterministicQueryLiftingCore`).

## Honest Scope Notes

- `Ω(√m)` for `DISJ` is obtained from pattern-matrix witnesses rather than Razborov's own
  Johnson-scheme witness (whose analysis needs eigenvalues on all of `V₀, …, V_k`); constants are
  explicit but large (`m ≤ 419904 (2c + 3)² + 7` at error `1/6`).
- The full `Ω(√(n l₀(D)) + l₁(D))` theorem for arbitrary symmetric `D` is not proved (it needs
  Paturi's symmetric approximate-degree theorem); see `PNP.Razborov03QuantumDisjointnessLBTheorem`
  for the covered families.
- No `O(√n log n)` upper bound for `DISJ` (Grover / Aaronson–Ambainis) is formalized; the only
  upper bound is the exact `(2m + 1)`-qubit protocol.
-/

set_option autoImplicit false

noncomputable section

namespace PNP.QuantumSymmetricCommRazborov03Atlas

open scoped BigOperators Matrix
open PNP.SherstovApproxDegreeDualCore PNP.SherstovPatternMatrixSpectrumCore
open PNP.Razborov03JohnsonSchemeCore PNP.Razborov03GeneralizedDiscrepancyCore
open PNP.Razborov03QuantumDisjointnessLBTheorem

/-! ## Section 1: Sherstov's Quantum Pattern-Matrix Theorem via Razborov's Method -/

/-- **Quantum pattern-matrix lower bound (any block size `t`).** If `f` has a dual polynomial
certifying `δ`-approximate degree `> d`, then every `ε`-error entangled protocol with `c` qubits
for the `(n t, n)` pattern matrix of `f` satisfies `δ - 2 ε < √((1/t)^(d+1)) · (1 + 2 · 4^c)`,
i.e. `c ≥ (d + 1)/4 · log₂ t - O(1)` for constant `δ - 2 ε > 0`. -/
theorem sherstov_patternMatrix_qcomm_lb {n t d c : ℕ} (ht : 0 < t) {f : (Fin n → Bool) → Bool}
    {ε δ : ℝ} {ψ : (Fin n → Bool) → ℝ} (hψ : IsApproxDual (sgnFn f) δ d ψ)
    (hQ : HasEntangledQCommLe (fun (x : PMRow n t) (vw : PMCol n t) => f (pmExtract x vw)) ε c) :
    δ - 2 * ε < Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) * (1 + 2 * 4 ^ c) := by
  obtain ⟨hl1, hcorr, hspec⟩ := patternMatrix_dual_spectral_bound n ht hψ.1 hψ.2.1
  set S := Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) with hS
  have hSpos : 0 < S := by
    have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
    rw [hS]
    refine Real.sqrt_pos.mpr (mul_pos ?_ ?_) <;> exact_mod_cast Fintype.card_pos
  set q := Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) with hq
  have hB : HasBilinearBound (pmDualMatrix n t ψ) (q / S) := by
    intro u v
    have h := hspec u v
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hSpos]
    linarith
  have hcorr' : δ < ∑ x, ∑ vw, pmDualMatrix n t ψ x vw * signOf (f (pmExtract x vw)) := by
    have h := hcorr (sgnFn f)
    simp only [sgnFn] at h
    simp only [signOf_eq_sgn]
    rw [h]
    exact hψ.2.2
  have hmain := hasEntangledQCommLe_matrix_method hQ (by positivity) hB hl1 hcorr'
  have hXY : q / S * Real.sqrt (Fintype.card (PMRow n t)) * Real.sqrt (Fintype.card (PMCol n t))
      = q := by
    rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _), ← hS]
    field_simp
  rw [hXY] at hmain
  exact hmain

/-- **`OR_n` pattern matrix: randomized (published) and quantum (this development).** For
`0 < t` and `8 · (81 d)² < n`:
1. (published, Sherstov) every `1/3`-error public-coin randomized protocol `P` satisfies
   `t^(81 d + 1) < 225 · 4^(55 · P.cost)`;
2. (quantum, Razborov's method) every `ε`-error entangled protocol with `c` qubits satisfies
   `2/3 - 2 ε < √((1/t)^(d+1)) · (1 + 2 · 4^c)`. -/
theorem or_patternMatrix_randomized_and_quantum {n d t : ℕ} (ht : 0 < t)
    (hdn : 8 * (81 * d) ^ 2 < n) :
    (∀ P : PNP.GoosPitassiCBSLiftingEngine.RandProtocol (PMRow n t) (PMCol n t) Bool,
      P.ErrLe (fun x vw v => v = orBool (pmExtract x vw)) (1 / 3) →
      (t : ℝ) ^ (81 * d + 1) < 225 * (4 : ℝ) ^ (55 * P.cost)) ∧
    (∀ (c : ℕ) (ε : ℝ),
      HasEntangledQCommLe (fun (x : PMRow n t) (vw : PMCol n t) => orBool (pmExtract x vw)) ε c →
      2 / 3 - 2 * ε < Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) * (1 + 2 * 4 ^ c)) := by
  refine ⟨fun P hP => ((PNP.SherstovDiscrepancyAndCommLB.or_patternMatrix_unconditional_lb
    ht hdn).1 P hP).1, fun c ε hQ => ?_⟩
  obtain ⟨ψ, hψ⟩ := or_exists_approxDual_two_thirds hdn
  exact sherstov_patternMatrix_qcomm_lb ht hψ hQ

/-- **`PARITY_n` pattern matrix, quantum.** For `1 ≤ n` and `0 < t`, every `ε`-error entangled
protocol with `c` qubits for the parity pattern matrix satisfies
`1 - 2 ε ≤ √((1/t)^n) · (1 + 2 · 4^c)`. -/
theorem parity_patternMatrix_qcomm_lb {n t c : ℕ} (hn : 1 ≤ n) (ht : 0 < t) {ε : ℝ}
    (hQ : HasEntangledQCommLe
      (fun (x : PMRow n t) (vw : PMCol n t) => parityBool (pmExtract x vw)) ε c) :
    1 - 2 * ε ≤ Real.sqrt ((1 / (t : ℝ)) ^ n) * (1 + 2 * 4 ^ c) := by
  obtain ⟨⟨hl1, horth, _⟩, _, hcorr1, _⟩ := parityDual_spec hn
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  refine le_of_forall_lt fun x hx => ?_
  have hψ : IsApproxDual (sgnFn (parityBool (n := n))) (x + 2 * ε) (n - 1) (parityDual n) :=
    ⟨hl1, horth, by rw [hcorr1]; linarith⟩
  have h := sherstov_patternMatrix_qcomm_lb ht hψ hQ
  rw [hsub] at h
  linarith

/-! ## Section 2: The Four-Pillar Package -/

/-- **Pillar 1 (`JohnsonSchemeSpectral`).** -/
def JohnsonSchemeSpectral : Prop :=
  (∀ n k : ℕ, Fintype.card (KSet n k) = n.choose k) ∧
  (∀ n k s t : ℕ, interMat n k s * interMat n k t = interMat n k t * interMat n k s) ∧
  (∀ n k : ℕ, interMat n k k = 1) ∧
  (∀ n k t : ℕ, ∑ S, ∑ T, (interMat n k t S T) ^ 2 = (n.choose k : ℝ) * rowSum n k t) ∧
  (∀ (n k t : ℕ) (u v : KSet n k → ℝ),
    |u ⬝ᵥ (interMat n k t *ᵥ v)| ≤ (rowSum n k t : ℝ) * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v)) ∧
  (∀ n k' : ℕ, (n - (k' + 1)) * qCount n k' 0 = (k' + 1) * rowSum n (k' + 1) 0)

/-- **Pillar 2 (`EntangledQuantumDiscrepancy`).** -/
def EntangledQuantumDiscrepancy : Prop :=
  ∀ {X Y ιA ιB : Type} [Fintype X] [Fintype Y] [Fintype ιA] [Fintype ιB] [DecidableEq ιA]
    [DecidableEq ιB] (P : EntangledProtocol X Y ιA ιB) {F : X → Y → Bool} {ε : ℝ}
    {W : Matrix X Y ℝ} {B : ℝ}, P.Computes F ε → 0 ≤ B → HasBilinearBound W B →
    ∑ x, ∑ y, W x y * signOf (F x y) - 2 * ε * ∑ x, ∑ y, |W x y| ≤
      B * Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y) * (1 + 2 * 4 ^ P.cost)

/-- **Pillar 3 (`QuantumDisjointnessAndSymmetricLB`).** -/
def QuantumDisjointnessAndSymmetricLB : Prop :=
  (∀ m c : ℕ, HasEntangledQCommLe (disjFn : (Fin m → Bool) → (Fin m → Bool) → Bool) (1 / 6) c →
    m ≤ 419904 * (2 * c + 3) ^ 2 + 7) ∧
  (∀ m c : ℕ, HasEntangledQCommLe (ipFn : (Fin m → Bool) → (Fin m → Bool) → Bool) (1 / 6) c →
    m ≤ 16 * c + 23) ∧
  (∀ m ℓ c : ℕ, 1 ≤ ℓ →
    HasEntangledQCommLe (thrFn ℓ : (Fin m → Bool) → (Fin m → Bool) → Bool) (1 / 6) c →
    m ≤ ℓ - 1 + 419904 * (2 * c + 3) ^ 2 + 7) ∧
  (∀ m : ℕ, HasEntangledQCommLe (ipFn : (Fin m → Bool) → (Fin m → Bool) → Bool) 0 (2 * m + 1))

/-- **Pillar 4 (`PublishedSherstovAndGPWBridges`).** -/
def PublishedSherstovAndGPWBridges : Prop :=
  PNP.PatternMatrixMethodSherstovAtlas.PatternMatrixMethodSherstovAtlasPackage ∧
  (∀ {n t d c : ℕ}, 0 < t → 8 * (81 * d) ^ 2 < n → ∀ ε : ℝ,
    HasEntangledQCommLe (fun (x : PMRow n t) (vw : PMCol n t) => orBool (pmExtract x vw)) ε c →
    2 / 3 - 2 * ε < Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) * (1 + 2 * 4 ^ c)) ∧
  (∀ {X Y α : Type} {F : X → Y → α} (π : PNP.DeterministicQueryLiftingCore.DetCommProtocol X Y α),
    π.ComputesFn F → ∃ P : PNP.DeterministicQueryLiftingCore.MonoRectPartition F,
      P.size ≤ 2 ^ π.ccCost)

/-- The four-pillar package for Razborov's quantum symmetric-predicate theorem. -/
structure Razborov03QuantumSymmetricAtlasPackage : Prop where
  -- Pillar 1: Johnson-scheme spectral structure.
  johnson : JohnsonSchemeSpectral
  -- Pillar 2: Razborov's generalized discrepancy method for entangled protocols.
  discrepancy : EntangledQuantumDiscrepancy
  -- Pillar 3: disjointness, inner product, and threshold lower bounds.
  lowerBounds : QuantumDisjointnessAndSymmetricLB
  -- Pillar 4: bridges to the published pattern-matrix and lifting modules.
  bridges : PublishedSherstovAndGPWBridges

/-- **Grand atlas theorem:** all four pillars hold unconditionally. -/
theorem razborov03_quantum_symmetric_grand_atlas : Razborov03QuantumSymmetricAtlasPackage where
  johnson := ⟨card_kSet, fun _ _ s t => interMat_comm s t, interMat_self,
    fun _ k t => interMat_frobenius_sq k t, fun _ k t u v => interMat_bilinear k t u v,
    kneser_V1_ratio⟩
  discrepancy := fun P _ _ _ _ hP hB0 hB => razborov_matrix_method_lb P hP hB0 hB
  lowerBounds := ⟨fun _ _ hQ => (razborov_disj_qcomm_lb hQ).2 le_rfl,
    fun _ _ hQ => ip_qcomm_explicit le_rfl hQ,
    fun _ _ _ hℓ hQ => threshold_qcomm_explicit hℓ le_rfl hQ,
    fun _ => hasEntangledQCommLe_trivial _⟩
  bridges := ⟨PNP.PatternMatrixMethodSherstovAtlas.pattern_matrix_method_sherstov_grand_atlas,
    fun ht hdn ε hQ => (or_patternMatrix_randomized_and_quantum ht hdn).2 _ ε hQ,
    fun π hF => PNP.DeterministicQueryLiftingCore.rectPartition_le_two_pow_ccCost π hF⟩

/-! ## Section 3: Concrete Instantiations -/

/-- **Concrete `DISJ` bound:** no `1/6`-error entangled protocol with `c` qubits computes
`DISJ_m` once `m > 419904 · (2c + 3)² + 7`; e.g. `10` qubits do not suffice for
`m = 223 · 10⁶`. -/
theorem disj_concrete_ten_qubits :
    ¬ HasEntangledQCommLe (disjFn : (Fin 223000000 → Bool) → (Fin 223000000 → Bool) → Bool)
      (1 / 6) 10 := fun hQ => by
  have h := (razborov_disj_qcomm_lb hQ).2 le_rfl
  norm_num at h

/-- **Concrete `IP` bound:** `IP_{200}` needs more than `10` qubits at error `1/6`, although
`401` qubits suffice exactly. -/
theorem ip_concrete_200 :
    ¬ HasEntangledQCommLe (ipFn : (Fin 200 → Bool) → (Fin 200 → Bool) → Bool) (1 / 6) 10 ∧
    HasEntangledQCommLe (ipFn : (Fin 200 → Bool) → (Fin 200 → Bool) → Bool) 0 401 :=
  ⟨fun hQ => by
    have h := ip_qcomm_explicit le_rfl hQ
    norm_num at h, hasEntangledQCommLe_trivial _⟩

/-- **Concrete Kneser ratio:** for `J(16, 4)`, `|λ₁(A₀)| / λ₀(A₀) = 4/12 = 1/3`. -/
theorem kneser_ratio_16_4 : 12 * qCount 16 3 0 = 4 * rowSum 16 4 0 :=
  kneser_V1_ratio 16 3

end PNP.QuantumSymmetricCommRazborov03Atlas

end
