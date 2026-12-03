/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Raz99QuantumVsClassicalCommSep
import PNP.DeterministicQueryLiftingCore
import PNP.GPWQueryToCommLiftingTheorem

/-!
# Interactive Quantum Communication Atlas: Raz (1999)

This capstone atlas assembles the four-module formalization around Ran Raz, *Exponential
Separation of Quantum and Classical Communication Complexity*, Proceedings of the 31st Annual ACM
Symposium on Theory of Computing (STOC 1999), pp. 358–367, `doi:10.1145/301250.301343`, along the
chain `Raz99SubspacePromiseQuantumCore` → `Raz99OrthogonalProjectionMeasureCore` →
`Raz99QuantumVsClassicalCommSep` → `QuantumInteractiveCommRaz99Atlas`. It connects the results
to the deterministic protocol model of `PNP.DeterministicQueryLiftingCore` and contrasts them with
the Göös–Pitassi–Watson lifting theorem of `PNP.GPWQueryToCommLiftingTheorem`.

## Pillars

1. **Quantum protocol (`pillar_quantum_ub`).** For every dimension `d`, Raz's two-round protocol
   (`|x⟩` to Bob, `U |x⟩` back, measure `{P₀, P₁}`) uses `2 ⌈log₂ d⌉` qubits, is exact on the
   exact promise `U x ∈ M₀` versus `U x ∈ M₁`, and errs with probability at most `δ` on the
   `δ`-gap promise.
2. **Sign-vector subfamily (`pillar_sign_subfamily`).** Balanced sets `S, T ⊆ Fin (4p)` give
   genuine instances `((s_S / √(4p), P₀), diag(s_T) ⊕ 1)` of Raz's problem in dimension `8p`,
   with `U x ∈ M₀` iff `S = T` and `U x ∈ M₁` iff `|S ∩ T| = p`.
3. **Frankl–Wilson engine (`pillar_frankl_wilson`, `pillar_orthFree_density`).** Over `ZMod p`,
   families with sizes divisible by `p` and no intersection divisible by `p` have at most
   `#{I : |I| ≤ p - 1}` members; consequently orthogonality-free balanced families satisfy
   `3 · 27^p · |D| ≤ 2 · 256^p`, an exponentially small fraction of the `C(4p, 2p)` balanced sets.
4. **Interactive classical lower bound and separation (`pillar_separation`).** Every interactive
   public-coin protocol with one-sided error `1/2` (never answering `M₀` on an `M₁`-instance)
   needs `3 · 432^p ≤ 4 (4p + 1) · 256^p · 2^c`, hence `c ≥ p / 2 = d / 16` for `p ≥ 64`, while
   the quantum protocol uses `2 ⌈log₂ 8p⌉` qubits.
5. **Deterministic model bridge (`atlas_hasCCCost_lb`).** Every total function that agrees with
   the promise and has `HasCCCost F c` in the sense of `PNP.DeterministicQueryLiftingCore`
   inherits the same exponential bound.
6. **Opposite error side (`pillar_opposite_side_cheap`).** Comparing `k` shared random coordinates
   solves the subfamily with two-sided error `2^{-k}` in `2k` bits.
7. **Two-sided corruption reduction (`pillar_two_sided_reduction`).** For any finite family of
   Raz instances and measures satisfying the rectangle corruption inequality, every two-sided
   protocol of cost `c` and error `ε` obeys `μ₀ - (1 + α) ε (μ₀ + μ₁) ≤ 2^c β`.
8. **Lifting contrast (`gpw_lifting_contrast`).** The GPW theorem converts deterministic
   protocols for `f ∘ Ind` into decision trees for `f`, a lower-bound technique for total lifted
   functions; the separation above concerns a promise problem with a logarithmic quantum protocol.

## Scope

* The classical lower bound is proved on a finite subfamily of Raz's instance space and against
  protocols with one-sided error on the `M₀` side (and hence against deterministic and zero-error
  protocols). Raz's theorem bounds two-sided bounded-error protocols by `Ω(d^{1/4} / log d)` using
  a continuous hard distribution on `S^{d-1} × O(d)`; Klartag and Regev later improved the bound
  to `Ω(d^{1/3})` for a closely related problem. Pillar 6 shows that the finite subfamily is easy
  for two-sided protocols, so Raz's continuous distribution is necessary for the two-sided theorem.
  Pillar 7 formalizes the distributional reduction of the two-sided theorem to a rectangle
  corruption estimate; Raz's analytic estimate on the sphere and orthogonal group is not
  formalized.
* The exponent achieved for the one-sided bound is linear: `c ≥ d / 16` for `d = 8p`, `p ≥ 64`
  prime.
* All separations concern promise problems, as in Raz's paper.
* The quantum model uses real amplitudes, real orthogonal unitaries, and projective measurements,
  which suffices for the upper bound.
-/

set_option autoImplicit false

namespace PNP.QuantumInteractiveCommRaz99Atlas

open Finset
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost HasDTDepth liftedFn)
open PNP.FiniteSearch (Assignment)
open PNP.GPWQueryToCommLiftingTheorem (gpw_lifting_bool_fn)
open PNP.Raz99SubspacePromiseQuantumCore
open PNP.Raz99OrthogonalProjectionMeasureCore
open PNP.Raz99QuantumVsClassicalCommSep

/-! ## Section 1: Pillars -/

/-- **Pillar 1 (quantum protocol).** Raz's two-round protocol in dimension `d = card ι` uses
`2 ⌈log₂ d⌉` qubits, is exact on the exact promise, and has error at most `δ` on the `δ`-gap
promise. -/
theorem pillar_quantum_ub {ι : Type} [Fintype ι] [DecidableEq ι] (δ : ℝ) :
    (razProtocol ι).cost = 2 * Nat.clog 2 (Fintype.card ι) ∧
      (razProtocol ι).SolvesExactly RazPromise ∧
      (razProtocol ι).SolvesWithError (RazGapPromise δ) δ := by
  obtain ⟨h1, _, h3, _, h5⟩ := raz99_quantum_interactive_ub (ι := ι) δ
  exact ⟨h1, h3, h5⟩

/-- **Pillar 1′ (Born normalization).** On every valid instance the two outcome probabilities of
Raz's protocol are nonnegative and sum to `1`. -/
theorem pillar_born_normalization {ι : Type} [Fintype ι] [DecidableEq ι] {a : RazAliceInput ι}
    {U : Matrix ι ι ℝ} (h : RazValidInstance a U) :
    0 ≤ (razProtocol ι).outProb a U false ∧ 0 ≤ (razProtocol ι).outProb a U true ∧
      (razProtocol ι).outProb a U false + (razProtocol ι).outProb a U true = 1 :=
  ⟨(razProtocol ι).outProb_nonneg _ _ _, (razProtocol ι).outProb_nonneg _ _ _,
    (razProtocol ι).outProb_add (razProtocol_wellFormed h)⟩

/-- **Pillar 2 (sign-vector subfamily).** Balanced sign-vector inputs are promised instances of
Raz's exact problem, and orthogonality of balanced sign vectors means meeting in `p` elements. -/
theorem pillar_sign_subfamily {p : ℕ} (hp : 0 < p) :
    (∀ S T b, BalancedSignPromise p S T b → RazPromise (signAlice S) (signUnitary T) b) ∧
      ∀ S T : Finset (Fin (4 * p)), S.card = 2 * p → T.card = 2 * p →
        (signVec S ⬝ᵥ signVec T = 0 ↔ (S ∩ T).card = p) :=
  ⟨fun _ _ _ h => balancedSignPromise_raz hp h, fun _ _ hS hT => signVec_orth_iff_inter hS hT⟩

/-- **Pillar 3 (Frankl–Wilson modular bound).** -/
theorem pillar_frankl_wilson {n p : ℕ} [Fact p.Prime] (F : Finset (Finset (Fin n)))
    (hcard : ∀ S ∈ F, (S.card : ZMod p) = 0)
    (hinter : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → ((S ∩ T).card : ZMod p) ≠ 0) :
    F.card ≤ (lowDegSets n (p - 1)).card :=
  frankl_wilson_mod_p F hcard hinter

/-- **Pillar 3′ (orthogonality-free families are exponentially small).** -/
theorem pillar_orthFree_density {p : ℕ} [Fact p.Prime] (D : Finset (Finset (Fin (4 * p))))
    (hD : D ⊆ balancedSets p) (hfree : OrthFree D) :
    3 * 27 ^ p * D.card ≤ 2 * 256 ^ p ∧ 16 ^ p ≤ (4 * p + 1) * (balancedSets p).card :=
  ⟨orthFree_density D hD hfree, balancedSets_card_ge p⟩

/-- **Pillar 4 (exponential separation).** -/
theorem pillar_separation (p : ℕ) [Fact p.Prime] :
    (razProtocol (Fin (4 * p) ⊕ Fin (4 * p))).cost = 2 * Nat.clog 2 (8 * p) ∧
      (∀ S T b, BalancedSignPromise p S T b →
        (razProtocol (Fin (4 * p) ⊕ Fin (4 * p))).outProb (signAlice S) (signUnitary T) b = 1) ∧
      (64 ≤ p → ∀ (P : PublicCoinProtocol (Finset (Fin (4 * p))) (Finset (Fin (4 * p))))
        (c : ℕ), P.CostLe c → P.OneSidedM0 (BalancedSignPromise p) (1 / 2) → p ≤ 2 * c) := by
  obtain ⟨h1, h2, _, h4⟩ := raz99_interactive_quantum_vs_classical_sep p
  exact ⟨h1, h2, h4⟩

/-- **Pillar 6 (opposite error side is cheap).** -/
theorem pillar_opposite_side_cheap (p k : ℕ) (hp : 0 < p) :
    (agreeCoinProtocol (4 * p) k (by omega)).CostLe (2 * k) ∧
      (agreeCoinProtocol (4 * p) k (by omega)).TwoSided (BalancedSignPromise p) ((1 / 2) ^ k) :=
  ⟨(agreeCoinProtocol_twoSided p k hp).1, (agreeCoinProtocol_twoSided p k hp).2.2.2⟩

/-- **Pillar 7 (two-sided corruption reduction for Raz instances).** -/
theorem pillar_two_sided_reduction {ι X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype X]
    [Fintype Y] (alice : X → RazAliceInput ι) (bob : Y → Matrix ι ι ℝ) (μ0 μ1 : X → Y → ℝ)
    (h0 : ∀ x y, 0 ≤ μ0 x y) (h1 : ∀ x y, 0 ≤ μ1 x y)
    (hs0 : ∀ x y, μ0 x y ≠ 0 → RazPromise (alice x) (bob y) false)
    (hs1 : ∀ x y, μ1 x y ≠ 0 → RazPromise (alice x) (bob y) true)
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hcorr : RectangleCorruption μ0 μ1 α β)
    (P : PublicCoinProtocol X Y) (c : ℕ) (hc : P.CostLe c) (ε : ℝ)
    (hsol : P.TwoSided (fun x y b => RazPromise (alice x) (bob y) b) ε) :
    ∑ x, ∑ y, μ0 x y - (1 + α) * ε * (∑ x, ∑ y, μ0 x y + ∑ x, ∑ y, μ1 x y) ≤ 2 ^ c * β :=
  raz99_two_sided_lb_of_corruption alice bob μ0 μ1 h0 h1 hs0 hs1 α β hα hβ hcorr P c hc ε hsol

/-! ## Section 2: Bridges -/

/-- **Bridge to `HasCCCost` (`atlas_hasCCCost_lb`).** If a total two-party function `F` agrees with
the balanced sign-vector promise and has deterministic communication complexity at most `c` in
the sense of `PNP.DeterministicQueryLiftingCore.HasCCCost`, then
`3 · 432^p ≤ 4 (4p + 1) · 256^p · 2^c`, and `c ≥ p / 2` once `p ≥ 64`. -/
theorem atlas_hasCCCost_lb {p : ℕ} [Fact p.Prime]
    (F : Finset (Fin (4 * p)) → Finset (Fin (4 * p)) → Bool)
    (hF : ∀ S T b, BalancedSignPromise p S T b → F S T = b) (c : ℕ) (hc : HasCCCost F c) :
    3 * 432 ^ p ≤ 4 * (4 * p + 1) * 256 ^ p * 2 ^ c ∧ (64 ≤ p → p ≤ 2 * c) := by
  obtain ⟨π, hcc, hcomp⟩ := hc
  have hdet := balanced_det_lb π (fun S T b h => (hcomp S T).trans (hF S T b h))
  have hpow : 2 ^ π.ccCost ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hcc
  have hbound : 3 * 432 ^ p ≤ 4 * (4 * p + 1) * 256 ^ p * 2 ^ c :=
    hdet.trans (Nat.mul_le_mul_left _ hpow)
  exact ⟨hbound, fun h64 => linear_of_exp_bound h64 hbound⟩

/-- **Lifting contrast (`gpw_lifting_contrast`).** The Göös–Pitassi–Watson theorem turns every
`c`-bit deterministic protocol for `f ∘ Ind_{M^5}^n` into a decision tree for `f` of depth `d`
with `d · log₂ M ≤ 2c`. Lifting lower-bounds total composed functions through query complexity,
whereas the separation of this atlas concerns a promise problem with an `O(log d)`-qubit
quantum protocol. -/
theorem gpw_lifting_contrast {n M c : ℕ} {α : Type} (hn : 1 ≤ n) (hM : 256 * n ≤ M)
    {f : Assignment n → α} (hcc : HasCCCost (liftedFn f (M ^ 5)) c) :
    ∃ d : ℕ, HasDTDepth f d ∧ d * Nat.log 2 M ≤ 2 * c := by
  obtain ⟨d, h1, h2, _⟩ := gpw_lifting_bool_fn hn hM hcc
  exact ⟨d, h1, h2⟩

/-! ## Section 3: Grand atlas -/

/-- **Grand atlas (`raz99_grand_atlas`).** For every prime `p ≥ 64`, on the balanced sign-vector
subfamily of Raz's problem in dimension `d = 8p`:

* Raz's two-round quantum protocol uses `2 ⌈log₂ 8p⌉` qubits and is exact;
* every interactive public-coin classical protocol with one-sided error `1/2` (never answering
  `M₀` on an `M₁`-instance) uses at least `p / 2 = d / 16` bits;
* every deterministic protocol, in the `HasCCCost` model, uses at least `p / 2` bits;
* comparing two shared random coordinates gives a `4`-bit protocol with two-sided error `1/4`. -/
theorem raz99_grand_atlas (p : ℕ) [hp : Fact p.Prime] (h64 : 64 ≤ p) :
    (razProtocol (Fin (4 * p) ⊕ Fin (4 * p))).cost = 2 * Nat.clog 2 (8 * p) ∧
      (∀ S T b, BalancedSignPromise p S T b →
        (razProtocol (Fin (4 * p) ⊕ Fin (4 * p))).outProb (signAlice S) (signUnitary T) b = 1) ∧
      (∀ (P : PublicCoinProtocol (Finset (Fin (4 * p))) (Finset (Fin (4 * p)))) (c : ℕ),
        P.CostLe c → P.OneSidedM0 (BalancedSignPromise p) (1 / 2) → p ≤ 2 * c) ∧
      (∀ (F : Finset (Fin (4 * p)) → Finset (Fin (4 * p)) → Bool) (c : ℕ),
        (∀ S T b, BalancedSignPromise p S T b → F S T = b) → HasCCCost F c → p ≤ 2 * c) ∧
      (agreeCoinProtocol (4 * p) 2 (by have := hp.out.pos; omega)).CostLe 4 ∧
      (agreeCoinProtocol (4 * p) 2 (by have := hp.out.pos; omega)).TwoSided
        (BalancedSignPromise p) (1 / 4) := by
  have hp0 := hp.out.pos
  obtain ⟨h1, h2, h4⟩ := pillar_separation p
  obtain ⟨h5, h6⟩ := pillar_opposite_side_cheap p 2 hp0
  refine ⟨h1, h2, h4 h64, fun F c hF hc => (atlas_hasCCCost_lb F hF c hc).2 h64, h5, ?_⟩
  have e : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
  rw [← e]
  exact h6

end PNP.QuantumInteractiveCommRaz99Atlas
