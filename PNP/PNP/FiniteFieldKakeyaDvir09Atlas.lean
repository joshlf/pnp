/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Dvir09FiniteFieldKakeyaCore
import PNP.Dvir09MultiplicityKakeyaCore
import PNP.Dvir09KakeyaMergerExtractorTheorem
import PNP.SpaceBoundedPRGNisanZuckermanAtlas
import PNP.AC0ParityLowerBound
import PNP.IdealProofSystemAndValiant
import PNP.SchwartzZippelAndPITCore
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Field Kakeya, Multiplicity Method, & Curve-Merger Capstone Atlas (`FiniteFieldKakeyaDvir09Atlas`)

This capstone module unifies the complete formalization of Zeev Dvir's resolution of the
finite-field Kakeya problem (*On the size of Kakeya sets in finite fields*, *J. Amer. Math. Soc.*
22(4):1093–1097, 2009, `doi:10.1090/s0894-0347-08-00607-3`), the Dvir–Kopparty–Saraf–Sudan
multiplicity tightening (*Extensions to the Method of Multiplicities, with Applications to Kakeya
Sets and Mergers*, *SIAM J. Comput.* 42(6):2305–2328, 2013, `doi:10.1137/100783704`), and the
Dvir–Wigderson polynomial curve-merger condensing bridge across four verified pillars:

1. **Pillar 1 — Dvir's Original Finite-Field Kakeya Lower Bound (`dvir09_original_kakeya_pillar`):**
   - Parameter-counting polynomial interpolation (`exists_nonzero_poly_vanishing_on`,
     `card_boundedMonomials`), hitting-set obstruction (`kakeya_no_nonzero_low_deg_vanishing`),
     binomial lower bound `Nat.choose (n + q - 1) n ≤ K.card` (`dvir09_kakeya_lower_bound`),
     factorial bound `q^n ≤ n! * K.card` (`dvir09_kakeya_factorial_bound`), and generalized
     `r`-point Besicovitch bound `Nat.choose (n + r - 1) n ≤ K.card`
     (`dvir09_r_point_kakeya_lower_bound`).

2. **Pillar 2 — Characteristic-Free Hasse Derivatives & DKSS Multiplicity Bound
   (`dkss_hasse_multiplicity_pillar`):**
   - Characteristic-free multivariate Hasse derivatives (`mvHasseDeriv`, `mvHasseDeriv_comp`,
     `mvHasseDeriv_taylor_eval`, `hasseDeriv_lineRestrict_eval`), extended Schwartz–Zippel with
     multiplicities (`mult_schwartz_zippel`), general binomial multiplicity bound
     `Nat.choose (n + ℓ * q - 1) n ≤ K.card * Nat.choose (n + 2 * ℓ - 2) n`
     (`dkss_kakeya_binomial_bound`), tight `(q / 2)^n` bound (`dkss_kakeya_half_pow_nat`,
     `dkss_kakeya_half_pow_rat`), and tight `r`-point bound `(r * q)^n ≤ K.card * (r + q)^n`
     (`dkss_r_point_kakeya_pow_nat`).

3. **Pillar 3 — Quadratic-Residue Sharpness & Dvir–Wigderson Curve Mergers
   (`kakeya_upper_bound_and_mergers_pillar`):**
   - Explicit odd-characteristic quadratic-residue Kakeya set `dkssOddKakeyaSet F n` of exact
     cardinality `(q - 1) * ((q + 1) / 2)^n + q^n` (`dkssOddKakeyaSet_isKakeya`,
     `card_dkssOddKakeyaSet`, `dkss_kakeya_tight_sandwich`).
   - Lagrange curve merger `curveMerger` (`curveMerger_eval_node`,
     `curveMerger_two_eq_affine_line`), small-set condensing bound
     (`dvir_wigderson_curve_merger_small_set_unif`), smooth min-entropy condensing
     (`dvir_kakeya_curve_min_entropy`), LHL composition (`dvir_wigderson_merger_lhl_extractor`),
     and unified `r`-point Kakeya lower bounds (`dvir09_k_point_kakeya_lb`).

4. **Pillar 4 — Live Bridges to Published Extractor, PIT, Circuit, & Proof-Complexity Modules
   (`published_extractor_and_poly_method_bridges_pillar`):**
   - **Kakeya Sets as Deterministic Hitting Sets for Low-Degree `AlgCircuit`s
     (`kakeya_is_hitting_set_for_low_deg_algCircuit`):** connects `IsKakeyaSet` directly to
     `PNP.IdealProofSystem.AlgCircuit` and `PNP.SchwartzZippelPIT`: every Kakeya set `K ⊆ F^n`
     hits every nonzero `AlgCircuit F n` of `formalDegree < Fintype.card F` (and every `r`-point
     Kakeya set hits every nonzero `AlgCircuit` of `formalDegree < r`), lifting `mult_schwartz_zippel`
     to `AlgCircuit` multiplicity bounds (`algCircuit_mult_schwartz_zippel`).
   - **Nisan–Zuckerman Extractor & Space-Bounded PRG Bridge (`kakeya_merger_to_nz_extractor_bridge`):**
     composes `dvir_wigderson_merger_lhl_extractor` directly with the `PNP.NisanZuckermanExtractorCore`
     Leftover Hash Lemma and `PNP.SpaceBoundedPRGNisanZuckermanAtlas.nz_extractor_and_gpw_bridge_pillar`.
   - **Polynomial-Method Companion Bridge (`polynomial_method_companion_bridge`):** pairs Dvir's
     finite-field polynomial-method bound with the published Razborov–Smolensky polynomial method
     over `F₃` (`PNP.AC0ParityLowerBound.smolensky_dimension_bound`,
     `PNP.AC0ParityLowerBound.parity_not_in_AC0`) and the algebraic proof-complexity / `VP` vs. `VNP`
     foundation (`PNP.IdealProofSystem.permanent_in_vnp`, `PNP.IdealProofSystem.ips_hierarchy_synthesis`).

**Scope & Model Notes.** Every Kakeya lower bound (`dvir09_kakeya_lower_bound`,
`dkss_kakeya_binomial_bound`, `dkss_kakeya_half_pow_nat`, `dkss_r_point_kakeya_pow_nat`) holds
over arbitrary finite fields `F` of any characteristic and any dimension `n ≥ 1`. The explicit
quadratic-residue upper bound (`dkssOddKakeyaSet`) requires odd characteristic (`ringChar F ≠ 2`)
and achieves exact size `(q - 1) * ((q + 1) / 2)^n + q^n = 2^{-n} q^{n+1} + O_n(q^n)`, matching
the `(q / 2)^{n+1}` DKSS lower bound up to the factor of `2` (the exact leading-constant gap of
DKSS 2009/2013 prior to Bukh–Chao 2021). The curve-merger theorem (`dvir_kakeya_curve_min_entropy`)
applies to `k`-block correlated distributions where one unknown coordinate is uniform on `F^n`
(deterministic block functions of the good block; general convex combinations of such somewhere-
random sources follow by linearity of `tvDist` via `mixDist`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.FiniteFieldKakeyaDvir09Atlas

open scoped BigOperators
open PNP.SchwartzZippelPIT
open PNP.IdealProofSystem
open PNP.NisanZuckermanExtractorCore
open PNP.SpaceBoundedPRGNisanZuckermanAtlas
open PNP.AC0ParityLowerBound
open PNP.Dvir09FiniteFieldKakeyaCore
open PNP.Dvir09MultiplicityKakeyaCore
open PNP.Dvir09KakeyaMergerExtractorTheorem

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: Published Bridges (`AlgCircuit`, `NisanZuckerman`, `AC0Parity`, `IPS`) -/

section PublishedBridges

/-- **Kakeya Sets Hit All Low-Degree Nonzero Algebraic Circuits
(`kakeya_is_hitting_set_for_low_deg_algCircuit`):**
For any finite field `F`, dimension `n ≥ 1`, Kakeya set `K ⊆ F^n`, and `AlgCircuit F n` `C` with
`¬ C.IsZeroPoly` and `C.formalDegree < Fintype.card F`, there exists a point `x ∈ K` at which
`C.eval x ≠ 0`. -/
theorem kakeya_is_hitting_set_for_low_deg_algCircuit {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : Nat} (hn : 0 < n) {K : Finset (Fin n → F)} (hK : IsKakeyaSet K)
    (C : AlgCircuit F n) (hC : ¬ C.IsZeroPoly) (hdeg : C.formalDegree < Fintype.card F) :
    ∃ x ∈ K, C.eval x ≠ 0 := by
  by_contra hall
  push Not at hall
  have hnz : C.toMvPoly ≠ 0 := fun h0 => hC (C.isZeroPoly_iff_toMvPoly_eq_zero.mpr h0)
  have hPdeg : C.toMvPoly.totalDegree < Fintype.card F :=
    lt_of_le_of_lt C.totalDegree_toMvPoly_le hdeg
  have hPvan : ∀ x ∈ K, MvPolynomial.eval x C.toMvPoly = 0 := by
    intro x hx
    rw [eval_toMvPoly_eq_eval]
    exact hall x hx
  exact kakeya_no_nonzero_low_deg_vanishing hn hK hnz hPdeg hPvan

/-- **`r`-Point Kakeya Hitting Set for `AlgCircuit`s
(`rPointKakeya_is_hitting_set_for_low_deg_algCircuit`):**
Every `r`-point Kakeya set (`1 ≤ r ≤ Fintype.card F`) hits every nonzero `AlgCircuit F n` of
`formalDegree < r`. -/
theorem rPointKakeya_is_hitting_set_for_low_deg_algCircuit {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n r : Nat} (hn : 0 < n) (hr1 : 1 ≤ r) (hrq : r ≤ Fintype.card F)
    {K : Finset (Fin n → F)} (hK : IsRPointKakeyaSet r K)
    (C : AlgCircuit F n) (hC : ¬ C.IsZeroPoly) (hdeg : C.formalDegree < r) :
    ∃ x ∈ K, C.eval x ≠ 0 := by
  by_contra hall
  push Not at hall
  have hnz : C.toMvPoly ≠ 0 := fun h0 => hC (C.isZeroPoly_iff_toMvPoly_eq_zero.mpr h0)
  have hPdeg : C.toMvPoly.totalDegree < r := lt_of_le_of_lt C.totalDegree_toMvPoly_le hdeg
  have hPvan : ∀ x ∈ K, MvPolynomial.eval x C.toMvPoly = 0 := by
    intro x hx
    rw [eval_toMvPoly_eq_eval]
    exact hall x hx
  exact rPointKakeya_no_nonzero_low_deg_vanishing hn hr1 hrq hK hnz hPdeg hPvan

/-- **Multiplicity Schwartz–Zippel for Algebraic Circuits (`algCircuit_mult_schwartz_zippel`):**
Lifts `mult_schwartz_zippel` directly to `AlgCircuit F n`, strictly generalizing
`PNP.SchwartzZippelPIT.algCircuit_schwartz_zippel` to weighted point multiplicities. -/
theorem algCircuit_mult_schwartz_zippel {F : Type} [Field F] [DecidableEq F]
    {n : Nat} (C : AlgCircuit F n) (hC : ¬ C.IsZeroPoly) (S : Finset F) :
    ∑ a ∈ gridPoints n S, polyMult C.toMvPoly a ≤ C.formalDegree * S.card ^ (n - 1) := by
  have hnz : C.toMvPoly ≠ 0 := fun h0 => hC (C.isZeroPoly_iff_toMvPoly_eq_zero.mpr h0)
  exact le_trans (mult_schwartz_zippel C.toMvPoly hnz S)
    (Nat.mul_le_mul_right _ C.totalDegree_toMvPoly_le)

/-- **Kakeya Merger + Nisan–Zuckerman Extractor Bridge (`kakeya_merger_to_nz_extractor_bridge`):**
Packages the Dvir–Wigderson curve-merger + LHL extractor directly alongside the published
Nisan–Zuckerman Toeplitz `2`-universal LHL pillar from `PNP.SpaceBoundedPRGNisanZuckermanAtlas`. -/
theorem kakeya_merger_to_nz_extractor_bridge :
    (∀ {F σ γ : Type} [Field F] [Fintype F] [DecidableEq F]
        [Fintype σ] [Nonempty σ] [DecidableEq σ] [Fintype γ] [Nonempty γ] [DecidableEq γ]
        {k n d : Nat}, 0 < n → 1 ≤ k → d < Fintype.card F →
        ∀ (α : Fin k ↪ F) (i₀ : Fin k) (f : Fin k → (Fin n → F) → (Fin n → F)),
        (∀ v : Fin n → F, f i₀ v = v) →
        ∀ (H : σ → (Fin n → F) → γ) (δ ε : ℚ),
        IsAlmostTwoUniversal H δ → 0 ≤ ε →
        (Fintype.card γ : ℚ) * ((1 : ℚ) / (Nat.choose (n + d) n : ℚ)) + δ ≤ 4 * ε ^ 2 →
        tvDist (lhlJointDist H (curveMergerDist α f (unifDist (Fin n → F)))) (unifDist (σ × γ)) ≤
          ((d * k : Nat) : ℚ) / (Fintype.card F : ℚ) + ε) ∧
    (∀ {m n : Nat} (D : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) {ε : ℚ}, 0 ≤ ε →
        (2 : ℚ) ^ m * colProb D ≤ 4 * ε ^ 2 →
        tvDist (lhlJointDist (toeplitzHash (m := m) (n := n)) D)
          (unifDist (((Fin (m + n) → Bool) × (Fin m → Bool)) × (Fin m → Bool))) ≤ ε) := by
  refine ⟨?_, ?_⟩
  · intro F σ γ _ _ _ _ _ _ _ _ _ k n d hn hk hdq α i₀ f hf H δ ε hU hε hparam
    exact dvir_wigderson_merger_lhl_extractor hn hk hdq α i₀ f hf H hU hε hparam
  · intro m n D ε hε hcol
    exact toeplitzHash_lhl D hε hcol

/-- **Polynomial-Method & Algebraic Complexity Companion Bridge (`polynomial_method_companion_bridge`):**
Unites Dvir's finite-field polynomial-method bound with the repository's published
Razborov–Smolensky `PARITY ∉ AC⁰` lower bound (`PNP.AC0ParityLowerBound`) and Valiant / Grochow–Pitassi
algebraic complexity & proof-complexity foundations (`PNP.IdealProofSystemAndValiant`). -/
theorem polynomial_method_companion_bridge :
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : Nat},
        0 < n → ∀ K : Finset (Fin n → F), IsKakeyaSet K →
        Nat.choose (n + Fintype.card F - 1) n ≤ K.card ∧
        (Fintype.card F) ^ n ≤ 2 ^ n * K.card) ∧
    (∀ (d A k : Nat) (C : Nat → AC0Circuit),
        (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
        ¬ (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, (C n).eval x = parityWord x)) ∧
    (∀ (R : Type) [CommRing R], InVNP R (permanentFamily R)) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R],
        PNP.BussFregePHP.PSimulates (ipsCNFSystem R) efSymbolSystem ∧
        PNP.BussFregePHP.PSimulates (ipsCNFSystem R) fregeSymbolSystem ∧
        PNP.BussFregePHP.PSimulates (ipsCNFSystem R) PNP.BussFregePHP.pkFregeSystem) :=
  ⟨fun hn _ hK => ⟨dvir09_kakeya_lower_bound hn hK, dkss_kakeya_half_pow_nat hn hK⟩,
   parity_not_in_AC0,
   permanent_in_vnp,
   ips_hierarchy_synthesis.1⟩

end PublishedBridges

/-! ## Section 2: Four-Pillar Capstone Synthesis -/

section FourPillars

/-- **Pillar 1 — Dvir (2009) Original Finite-Field Kakeya Lower Bound (`dvir09_original_kakeya_pillar`):**
Combines exact monomial counting, parameter-counting vanishing interpolation, hitting-set
obstruction, Dvir's `Nat.choose (n + q - 1) n` and `q^n / n!` lower bounds, and the generalized
`r`-point Besicovitch lower bound. -/
theorem dvir09_original_kakeya_pillar :
    (∀ n d : Nat, (boundedMonomials n d).card = Nat.choose (n + d) n) ∧
    (∀ {F : Type} [Field F] {n d : Nat} (K : Finset (Fin n → F)),
        K.card < Nat.choose (n + d) n →
        ∃ P : MvPolynomial (Fin n) F,
          P ≠ 0 ∧ P.totalDegree ≤ d ∧ ∀ x ∈ K, MvPolynomial.eval x P = 0) ∧
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : Nat},
        0 < n → ∀ K : Finset (Fin n → F), IsKakeyaSet K →
        Nat.choose (n + Fintype.card F - 1) n ≤ K.card ∧
        (Fintype.card F) ^ n ≤ n.factorial * K.card) ∧
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n r : Nat},
        0 < n → 1 ≤ r → r ≤ Fintype.card F → ∀ K : Finset (Fin n → F),
        IsRPointKakeyaSet r K → Nat.choose (n + r - 1) n ≤ K.card) :=
  ⟨card_boundedMonomials,
   fun K hK => exists_nonzero_poly_vanishing_on K hK,
   fun hn _ hK => ⟨dvir09_kakeya_lower_bound hn hK, dvir09_kakeya_factorial_bound hn hK⟩,
   fun hn hr1 hrq _ hK => dvir09_r_point_kakeya_lower_bound hn hr1 hrq hK⟩

/-- **Pillar 2 — Characteristic-Free Hasse Derivatives & DKSS Multiplicity Bound
(`dkss_hasse_multiplicity_pillar`):**
Combines multivariate Hasse-derivative composition, extended Schwartz–Zippel with multiplicities,
the DKSS binomial multiplicity bound, the tight `(q / 2)^n` bound (in `ℕ` and `ℚ`), and the sharp
`r`-point multiplicity bound `(r * q)^n ≤ K.card * (r + q)^n`. -/
theorem dkss_hasse_multiplicity_pillar :
    (∀ {R : Type} [CommSemiring R] {n : Nat} (α β : Fin n →₀ Nat) (P : MvPolynomial (Fin n) R),
        mvHasseDeriv β (mvHasseDeriv α P) =
          (multiChoose (α + β) α : R) • mvHasseDeriv (α + β) P) ∧
    (∀ {F : Type} [Field F] [DecidableEq F] {n : Nat} (P : MvPolynomial (Fin n) F),
        P ≠ 0 → ∀ S : Finset F,
        ∑ a ∈ gridPoints n S, polyMult P a ≤ P.totalDegree * S.card ^ (n - 1)) ∧
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n ℓ : Nat},
        0 < n → 1 ≤ ℓ → ∀ K : Finset (Fin n → F), IsKakeyaSet K →
        Nat.choose (n + ℓ * Fintype.card F - 1) n ≤ K.card * Nat.choose (n + 2 * ℓ - 2) n) ∧
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : Nat},
        0 < n → ∀ K : Finset (Fin n → F), IsKakeyaSet K →
        (Fintype.card F) ^ n ≤ 2 ^ n * K.card ∧
        ((Fintype.card F : ℚ) / 2) ^ n ≤ (K.card : ℚ)) ∧
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n r : Nat},
        0 < n → 1 ≤ r → ∀ K : Finset (Fin n → F), IsRPointKakeyaSet r K →
        (r * Fintype.card F) ^ n ≤ K.card * (r + Fintype.card F) ^ n) :=
  ⟨fun α β P => mvHasseDeriv_comp α β P,
   fun P hP S => mult_schwartz_zippel P hP S,
   fun hn hℓ _ hK => dkss_kakeya_binomial_bound hn hℓ hK,
   fun hn _ hK => ⟨dkss_kakeya_half_pow_nat hn hK, dkss_kakeya_half_pow_rat hn hK⟩,
   fun hn hr1 _ hK => dkss_r_point_kakeya_pow_nat hn hr1 hK⟩

/-- **Pillar 3 — Quadratic-Residue Sharpness & Dvir–Wigderson Curve Mergers
(`kakeya_upper_bound_and_mergers_pillar`):**
Combines the two-sided odd-characteristic DKSS tightness sandwich, the Dvir–Wigderson curve-merger
min-entropy condenser, and the unified `r`-point Kakeya lower bounds. -/
theorem kakeya_upper_bound_and_mergers_pillar :
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F],
        ringChar F ≠ 2 → ∀ n : Nat,
        (∀ K : Finset (Fin (n + 1) → F), IsKakeyaSet K →
          ((Fintype.card F : ℚ) / 2) ^ (n + 1) ≤ (K.card : ℚ)) ∧
        (∃ K₀ : Finset (Fin (n + 1) → F), IsKakeyaSet K₀ ∧
          ((Fintype.card F : ℚ) / 2) ^ (n + 1) ≤ (K₀.card : ℚ) ∧
          (K₀.card : ℚ) ≤
            2 * (((Fintype.card F : ℚ) + 1) / 2) ^ (n + 1) + (Fintype.card F : ℚ) ^ n)) ∧
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {k n d : Nat},
        0 < n → 1 ≤ k → d < Fintype.card F →
        ∀ (α : Fin k ↪ F) (i₀ : Fin k) (f : Fin k → (Fin n → F) → (Fin n → F)),
        (∀ v : Fin n → F, f i₀ v = v) →
        ∃ D' : NisanZuckermanExtractorCore.Dist (Fin n → F),
          HasMaxProb D' ((1 : ℚ) / (Nat.choose (n + d) n : ℚ)) ∧
          tvDist (curveMergerDist α f (unifDist (Fin n → F))) D' ≤
            ((d * k : Nat) : ℚ) / (Fintype.card F : ℚ)) ∧
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n r : Nat},
        0 < n → 1 ≤ r → r ≤ Fintype.card F → ∀ K : Finset (Fin n → F),
        IsRPointKakeyaSet r K →
        Nat.choose (n + r - 1) n ≤ K.card ∧
        (r * Fintype.card F) ^ n ≤ K.card * (r + Fintype.card F) ^ n ∧
        r ^ n ≤ 2 ^ n * K.card) :=
  ⟨fun hF n => dkss_kakeya_tight_sandwich hF n,
   fun hn hk hdq α i₀ f hf => dvir_kakeya_curve_min_entropy hn hk hdq α i₀ f hf,
   fun hn hr1 hrq _ hK => dvir09_k_point_kakeya_lb hn hr1 hrq hK⟩

/-- **Pillar 4 — Published Extractor, Circuit-PIT, `AC⁰`, & `IPS` Bridges
(`published_extractor_and_poly_method_bridges_pillar`):**
Combines Kakeya hitting sets for `AlgCircuit`, multiplicity Schwartz–Zippel for `AlgCircuit`,
the curve-merger + Nisan–Zuckerman extractor bridge, and the `AC⁰`/`IPS` companion bridge. -/
theorem published_extractor_and_poly_method_bridges_pillar :
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : Nat},
        0 < n → ∀ K : Finset (Fin n → F), IsKakeyaSet K →
        ∀ C : AlgCircuit F n, ¬ C.IsZeroPoly → C.formalDegree < Fintype.card F →
        ∃ x ∈ K, C.eval x ≠ 0) ∧
    (∀ {F : Type} [Field F] [DecidableEq F] {n : Nat} (C : AlgCircuit F n),
        ¬ C.IsZeroPoly → ∀ S : Finset F,
        ∑ a ∈ gridPoints n S, polyMult C.toMvPoly a ≤ C.formalDegree * S.card ^ (n - 1)) ∧
    (∀ {F σ γ : Type} [Field F] [Fintype F] [DecidableEq F]
        [Fintype σ] [Nonempty σ] [DecidableEq σ] [Fintype γ] [Nonempty γ] [DecidableEq γ]
        {k n d : Nat}, 0 < n → 1 ≤ k → d < Fintype.card F →
        ∀ (α : Fin k ↪ F) (i₀ : Fin k) (f : Fin k → (Fin n → F) → (Fin n → F)),
        (∀ v : Fin n → F, f i₀ v = v) →
        ∀ (H : σ → (Fin n → F) → γ) (δ ε : ℚ),
        IsAlmostTwoUniversal H δ → 0 ≤ ε →
        (Fintype.card γ : ℚ) * ((1 : ℚ) / (Nat.choose (n + d) n : ℚ)) + δ ≤ 4 * ε ^ 2 →
        tvDist (lhlJointDist H (curveMergerDist α f (unifDist (Fin n → F)))) (unifDist (σ × γ)) ≤
          ((d * k : Nat) : ℚ) / (Fintype.card F : ℚ) + ε) ∧
    (∀ (R : Type) [CommRing R], InVNP R (permanentFamily R)) :=
  ⟨fun hn _ hK C hC hdeg => kakeya_is_hitting_set_for_low_deg_algCircuit hn hK C hC hdeg,
   fun C hC S => algCircuit_mult_schwartz_zippel C hC S,
   kakeya_merger_to_nz_extractor_bridge.1,
   polynomial_method_companion_bridge.2.2.1⟩

/-- **Four-Pillar Finite-Field Kakeya Capstone (`finite_field_kakeya_dvir09_atlas`):**
Master conjunction uniting Dvir's `C(n + q - 1, n)` theorem, the DKSS `(q / 2)^n` multiplicity
tightening, the odd-characteristic quadratic-residue tightness construction and Dvir–Wigderson
curve-merger condenser, and live bridges to `AlgCircuit`, `NisanZuckermanExtractorCore`,
`AC0ParityLowerBound`, and `IdealProofSystemAndValiant`. -/
theorem finite_field_kakeya_dvir09_atlas :
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : Nat},
        0 < n → ∀ K : Finset (Fin n → F), IsKakeyaSet K →
        Nat.choose (n + Fintype.card F - 1) n ≤ K.card ∧
        (Fintype.card F) ^ n ≤ 2 ^ n * K.card) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
        ringChar F ≠ 2 → ∀ n : Nat,
        ∃ K₀ : Finset (Fin (n + 1) → F), IsKakeyaSet K₀ ∧
          (K₀.card : ℚ) ≤
            2 * (((Fintype.card F : ℚ) + 1) / 2) ^ (n + 1) + (Fintype.card F : ℚ) ^ n) ∧
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {k n d : Nat},
        0 < n → 1 ≤ k → d < Fintype.card F →
        ∀ (α : Fin k ↪ F) (i₀ : Fin k) (f : Fin k → (Fin n → F) → (Fin n → F)),
        (∀ v : Fin n → F, f i₀ v = v) →
        ∃ D' : NisanZuckermanExtractorCore.Dist (Fin n → F),
          HasMaxProb D' ((1 : ℚ) / (Nat.choose (n + d) n : ℚ)) ∧
          tvDist (curveMergerDist α f (unifDist (Fin n → F))) D' ≤
            ((d * k : Nat) : ℚ) / (Fintype.card F : ℚ)) ∧
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : Nat},
        0 < n → ∀ K : Finset (Fin n → F), IsKakeyaSet K →
        ∀ C : AlgCircuit F n, ¬ C.IsZeroPoly → C.formalDegree < Fintype.card F →
        ∃ x ∈ K, C.eval x ≠ 0) :=
  ⟨fun hn _ hK => ⟨dvir09_kakeya_lower_bound hn hK, dkss_kakeya_half_pow_nat hn hK⟩,
   fun F _ _ _ hF n => ⟨dkssOddKakeyaSet F n, kakeya_upper_bound_half_pow hF n⟩,
   fun hn hk hdq α i₀ f hf => dvir_kakeya_curve_min_entropy hn hk hdq α i₀ f hf,
   fun hn _ hK C hC hdeg => kakeya_is_hitting_set_for_low_deg_algCircuit hn hK C hC hdeg⟩

end FourPillars

end PNP.FiniteFieldKakeyaDvir09Atlas
