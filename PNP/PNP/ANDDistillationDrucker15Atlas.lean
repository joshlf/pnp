/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DruckerStatisticalConcealingCore
import PNP.DruckerMinimaxSymmetricDistCore
import PNP.DruckerANDDistillationCollapseTheorem
import PNP.YapThirdLevelCollapseCore
import PNP.BogdanovTrevisanAMDerandCore
import PNP.ConstructiveKarpLipton

/-!
# Atlas: Drucker (2015) Limits to `AND`/`OR` Instance Compression

Capstone atlas for the formalization of Andrew Drucker, *New Limits to Classical and Quantum
Instance Compression*, SIAM J. Comput. 44(5):1443–1479, 2015, doi:10.1137/130927115
(preliminary version FOCS 2012). It bundles the pillars proved in

* `PNP.DruckerStatisticalConcealingCore` — finite distributions, total variation, KL divergence,
  entropy, the Pinsker-type inequality `TV² ≤ KL`, the mutual-information budget
  `∑ᵢ I(Xᵢ; Y) ≤ H(Y)`, and Drucker's concealing lemma
  `𝔼_{i,u} TV(R(D^t), R(D^t[i ← u])) ≤ √(log |Y| / t)`;
* `PNP.DruckerMinimaxSymmetricDistCore` — the finite von Neumann minimax theorem (via Mathlib's
  Sion theorem) and the universal concealing distribution `P*` (Theorem 4.1);
* `PNP.DruckerANDDistillationCollapseTheorem` — the `AND`/`OR` statistical gap
  (`a ∈ L ⇒ TV ≤ 1/4`, `a ∉ L ⇒ TV ≥ 1/2`), deterministic distillation as the Dirac case,
  language-level compression families, and the collapse bridge;

into a single proposition `DruckerAtlas` with a proof `druckerAtlas_holds`, together with
live bridges to the published modules `PNP.YapThirdLevelCollapseCore` (`SAT ∈ coNP/poly ⇒
Σ₃ᵖ = Π₃ᵖ`), `PNP.BogdanovTrevisanAMDerandCore` (`AM/poly ⊆ NP/poly`), and
`PNP.ConstructiveKarpLipton` (`SAT ∈ P/poly ⇒ Π₂ ⊆ Σ₂`, the stronger-hypothesis rung of the
advice-collapse ladder).

## Scope caveats

1. **Classical only.** Drucker's quantum results (`QMA`/`QSZK`-style limits for quantum
   compression) are not modeled.
2. **Finite-distribution model.** Compressions are arbitrary row-stochastic matrices on finite
   instance and output types; time bounds on the compressor play no role in the statistical
   statements, and the parameters `t ≥ 16 m`, `δ ≤ 1/4` are explicit hypotheses.
3. **Pinsker constant.** The proved inequality is `TV² ≤ KL` (natural logarithm), weaker than
   Pinsker's `TV² ≤ KL / 2` by a constant factor, which is immaterial for the
   `O(√(m / t))` concealing bound.
4. **Protocol compilation as a hypothesis.** The step from statistical-gap advice to an explicit
   polynomial-time Arthur–Merlin verifier (sampling from a polynomial-size advice multiset
   obtained by Adleman-style sparsification of `P*`, and Goldwasser–Sipser hashing) is the
   hypothesis `hcompile` of the collapse bridges, not a proved theorem.
5. **`SAT` specialization.** The collapse bridges are stated for `SATCertificate.satWord`; the
   statistical theorems hold for every language.
-/

set_option autoImplicit false

namespace PNP.ANDDistillationDrucker15Atlas

open Finset Real PNP.DruckerStatisticalConcealingCore PNP.DruckerMinimaxSymmetricDistCore
open PNP.DruckerANDDistillationCollapseTheorem

/-- **Drucker (2015) atlas proposition.** Each field records one pillar of the formalization
over finite types in universe `0`. -/
structure DruckerAtlas : Prop where
  -- Pinsker-type inequality `TV(p, q)² ≤ KL(p ‖ q)` for distributions with `p ≪ q`.
  pinsker : ∀ (α : Type) [Fintype α] (p q : α → ℝ), IsDist p → IsDist q →
    (∀ a, 0 < p a → 0 < q a) → tv p q ^ 2 ≤ kl p q
  -- Entropy bound `H(q) ≤ log |α|`.
  entropy_bound : ∀ (α : Type) [Fintype α] (q : α → ℝ), IsDist q →
    entropy q ≤ Real.log (Fintype.card α)
  -- Mutual-information budget `∑ᵢ I(Xᵢ; R X) ≤ H(R X)` for `X ∼ D^t`.
  info_budget : ∀ (U Y : Type) [Fintype U] [Fintype Y] [DecidableEq U] (t : ℕ)
    (R : (Fin t → U) → Y → ℝ) (D : U → ℝ), IsChannel R → IsDist D →
    ∑ i, coordInfo R D i ≤ entropy (push R (prodDist D t))
  -- Drucker's concealing lemma `𝔼_{i,u} TV(R(D^t), R(D^t[i ← u])) ≤ √(log |Y| / t)`.
  concealing : ∀ (U Y : Type) [Fintype U] [Fintype Y] [DecidableEq U] (t : ℕ), 0 < t →
    ∀ (R : (Fin t → U) → Y → ℝ) (D : U → ℝ), IsChannel R → IsDist D →
    ∑ i, ∑ u, D u / t * tv (push R (prodDist D t)) (plantDist R D i u) ≤
      √(Real.log (Fintype.card Y) / t)
  -- Finite von Neumann minimax theorem for matrix games.
  minimax : ∀ (α β : Type) [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (A : α → β → ℝ), ∃ p ∈ distSet α, ∃ q ∈ distSet β,
      ∀ p' ∈ distSet α, ∀ q' ∈ distSet β, bil A p q' ≤ bil A p' q
  -- Drucker's minimax concealing distribution (Theorem 4.1).
  universal_concealing : ∀ (U Y : Type) [Fintype U] [Fintype Y] [DecidableEq U] [Nonempty U]
    (t : ℕ), 0 < t → ∀ (R : (Fin t → U) → Y → ℝ), IsChannel R →
    ∃ P : (Fin t → U) → ℝ, IsDist P ∧
      ∀ u : U, tv (push R P) (push (mixChannel R u) P) ≤ √(Real.log (Fintype.card Y) / t)
  -- `AND`-compression statistical gap (quarter form).
  and_gap : ∀ (I Y : Type) [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] (t m : ℕ),
    0 < t → Fintype.card Y ≤ 2 ^ m → 16 * m ≤ t → ∀ (L : I → Bool), (∃ a, L a = true) →
    ∀ (B : Finset Y) (R : (Fin t → I) → Y → ℝ) (δ : ℝ), δ ≤ 1 / 4 →
    IsANDCompression L B R δ →
    ∃ P : (Fin t → Yes L) → ℝ, IsDist P ∧ ∀ a : I,
      (L a = true ↔ druckerGap L R P a ≤ 1 / 4) ∧ (L a = false → 1 / 2 ≤ druckerGap L R P a)
  -- `OR`-compression statistical gap (quarter form, via `OR`/`AND` duality).
  or_gap : ∀ (I Y : Type) [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] (t m : ℕ),
    0 < t → Fintype.card Y ≤ 2 ^ m → 16 * m ≤ t → ∀ (L : I → Bool), (∃ a, L a = false) →
    ∀ (B : Finset Y) (R : (Fin t → I) → Y → ℝ) (δ : ℝ), δ ≤ 1 / 4 →
    IsORCompression L B R δ →
    ∃ P : (Fin t → Yes (fun a => !L a)) → ℝ, IsDist P ∧ ∀ a : I,
      (L a = false ↔ druckerGap (fun a => !L a) R P a ≤ 1 / 4) ∧
      (L a = true → 1 / 2 ≤ druckerGap (fun a => !L a) R P a)
  -- Deterministic `AND`-distillation: perfect separation (`TV = 1`) on `NO`-instances.
  det_and_gap : ∀ (I Y : Type) [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
    (t m : ℕ), 0 < t → Fintype.card Y ≤ 2 ^ m → 16 * m ≤ t → ∀ (L : I → Bool),
    (∃ a, L a = true) → ∀ (B : Finset Y) (f : (Fin t → I) → Y), IsDetANDDistillation L B f →
    ∃ P : (Fin t → Yes L) → ℝ, IsDist P ∧ ∀ a : I,
      (L a = true ↔ druckerGap L (diracChannel f) P a ≤ 1 / 4) ∧
      (L a = false → druckerGap L (diracChannel f) P a = 1)
  -- Language-level `AND` families possess statistical-gap advice.
  and_family_advice : ∀ (L : List Bool → Bool) (F : ANDCompressionFamily L),
    (∀ n, 0 < F.t n) → (∀ n, 16 * F.m n ≤ F.t n) → F.δ ≤ 1 / 4 → HasDruckerANDAdvice F
  -- Language-level `OR` families possess statistical-gap advice.
  or_family_advice : ∀ (L : List Bool → Bool) (F : ORCompressionFamily L),
    (∀ n, 0 < F.t n) → (∀ n, 16 * F.m n ≤ F.t n) → F.δ ≤ 1 / 4 → HasDruckerORAdvice F
  -- Collapse bridge: `AND`-compression of `SAT` plus protocol compilation into `InCoreCoAMPoly` gives `Σ₃ᵖ = Π₃ᵖ`.
  and_collapse : ∀ (F : ANDCompressionFamily SATCertificate.satWord),
    (∀ n, 0 < F.t n) → (∀ n, 16 * F.m n ≤ F.t n) → F.δ ≤ 1 / 4 →
    (HasDruckerANDAdvice F →
      BogdanovTrevisanAMDerandCore.InCoreCoAMPoly SATCertificate.satWord) →
    ∀ L : List Bool → Bool,
      ClockedAlternationCore.InBM_Sigma3 L ↔ YapThirdLevelCollapseCore.InBM_Pi3 L
  -- Collapse bridge for `OR`-compression of `SAT`.
  or_collapse : ∀ (F : ORCompressionFamily SATCertificate.satWord),
    (∀ n, 0 < F.t n) → (∀ n, 16 * F.m n ≤ F.t n) → F.δ ≤ 1 / 4 →
    (HasDruckerORAdvice F →
      BogdanovTrevisanAMDerandCore.InCoreCoAMPoly SATCertificate.satWord) →
    ∀ L : List Bool → Bool,
      ClockedAlternationCore.InBM_Sigma3 L ↔ YapThirdLevelCollapseCore.InBM_Pi3 L

/-- **The Drucker (2015) atlas holds.** -/
theorem druckerAtlas_holds : DruckerAtlas where
  pinsker := fun _ _ _ _ hp hq hpq => tv_sq_le_kl hp hq hpq
  entropy_bound := fun _ _ _ hq => entropy_le_log_card hq
  info_budget := fun _ _ _ _ _ _ _ _ hR hD => sum_info_le_entropy hR hD
  concealing := fun _ _ _ _ _ _ ht _ _ hR hD => drucker_concealing_lemma ht hR hD
  minimax := fun _ _ _ _ _ _ A => finite_minimax A
  universal_concealing := fun _ _ _ _ _ _ _ ht _ hR => drucker_universal_concealing_dist ht hR
  and_gap := fun _ _ _ _ _ _ _ _ ht hY hmt _ hyes _ _ _ hδ hC =>
    drucker_and_gap_quarter ht hY hmt hyes hδ hC
  or_gap := fun _ _ _ _ _ _ _ _ ht hY hmt _ hno _ _ _ hδ hC =>
    drucker_or_gap_quarter ht hY hmt hno hδ hC
  det_and_gap := fun _ _ _ _ _ _ _ _ ht hY hmt _ hyes _ _ hf =>
    drucker_det_and_gap ht hY hmt hyes hf
  and_family_advice := fun _ F ht hmt hδ => andCompressionFamily_hasDruckerANDAdvice F ht hmt hδ
  or_family_advice := fun _ F ht hmt hδ => orCompressionFamily_hasDruckerORAdvice F ht hmt hδ
  and_collapse := fun F ht hmt hδ hc L => drucker_and_collapse_of_coAM F ht hmt hδ hc L
  or_collapse := fun F ht hmt hδ hc L => drucker_or_collapse_of_coAM F ht hmt hδ hc L

/-! ## Live Bridges to Published Modules -/

/-- **Bridge to Yap:** `SAT ∈ coNP/poly ⇒ Σ₃ᵖ = Π₃ᵖ`, the endpoint every Drucker collapse
reaches. -/
theorem yap_bridge (hsat : BogdanovTrevisanAMDerandCore.InCoNPPoly SATCertificate.satWord)
    (L : List Bool → Bool) :
    ClockedAlternationCore.InBM_Sigma3 L ↔ YapThirdLevelCollapseCore.InBM_Pi3 L :=
  YapThirdLevelCollapseCore.satWord_in_coNPPoly_implies_inBM_Sigma3_eq_inBM_Pi3 hsat L

/-- **Bridge to Bogdanov–Trevisan/Adleman:** a non-uniform co-Arthur–Merlin verifier for `SAT`
places `SAT` in `coNP/poly` (`AM/poly ⊆ NP/poly` applied to the complement). -/
theorem bt_coAM_bridge
    (h : BogdanovTrevisanAMDerandCore.InCoreCoAMPoly SATCertificate.satWord) :
    BogdanovTrevisanAMDerandCore.InCoNPPoly SATCertificate.satWord :=
  BogdanovTrevisanAMDerandCore.inCoreAMPoly_implies_inNPPoly h

/-- **Advice-collapse ladder, top rung (Karp–Lipton):** the stronger hypothesis
`SAT ∈ P/poly` already collapses `Π₂` to `Σ₂` (in the self-reducible circuit form of
`PNP.ConstructiveKarpLipton`); Drucker's compression hypothesis yields only the weaker
`SAT ∈ coNP/poly` and hence the third-level collapse of `yap_bridge`. -/
theorem karp_lipton_bridge (hP : ConstructiveKarpLipton.InPPoly SATCertificate.satWord) :
    ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : FiniteSearch.Formula (n₁ + n₂)),
      ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
        ∃ Cs : List OracleCircuit.Circuit,
          Cs.length = (SATCertificate.encodeFormula φ).length + 1 ∧
          (∀ (m : Nat) (hm : m < Cs.length),
            (OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
          ∀ (u : List Bool) (hu : u.length = n₁),
            (ConstructiveKarpLipton.restrictMany φ u hu).eval
              (fun i => OracleCircuit.lookup
                (ConstructiveKarpLipton.circuitSelfReduce Cs
                  (ConstructiveKarpLipton.restrictMany φ u hu)) i) = true :=
  ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2 hP

/-- **End-to-end Drucker collapse from deterministic `AND`-distillation of `SAT`:** a family of
deterministic `AND`-distillations of `SAT` (each slice `f n` with `t n ≥ 16 · m n`, `t n > 0`)
yields an `AND`-compression family with error `0`; together with the protocol-compilation
hypothesis this collapses `Σ₃ᵖ = Π₃ᵖ`. -/
theorem drucker_det_and_collapse
    (t m : ℕ → ℕ) (B : ∀ n, Finset (List.Vector Bool (m n)))
    (f : ∀ n, (Fin (t n) → List.Vector Bool n) → List.Vector Bool (m n))
    (hf : ∀ n, IsDetANDDistillation (slice SATCertificate.satWord n) (B n) (f n))
    (ht : ∀ n, 0 < t n) (hmt : ∀ n, 16 * m n ≤ t n)
    (hcompile : ∀ F : ANDCompressionFamily SATCertificate.satWord, HasDruckerANDAdvice F →
      BogdanovTrevisanAMDerandCore.InCoreCoAMPoly SATCertificate.satWord)
    (L : List Bool → Bool) :
    ClockedAlternationCore.InBM_Sigma3 L ↔ YapThirdLevelCollapseCore.InBM_Pi3 L := by
  let F : ANDCompressionFamily SATCertificate.satWord :=
    { t := t, m := m, B := B, R := fun n => diracChannel (f n), δ := 0,
      compress := fun n => (hf n).isANDCompression }
  exact drucker_and_collapse_of_coAM F ht hmt (by norm_num) (hcompile F) L

end PNP.ANDDistillationDrucker15Atlas
