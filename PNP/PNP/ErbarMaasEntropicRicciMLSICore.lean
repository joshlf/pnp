/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OllivierLinLuYauSpectralDiameterCore
import PNP.FiniteDimBakryEmeryLichnerowiczCore
import PNP.GeneralGraphCDInftyBuserCore
import PNP.ChenEldanLocalizationMLSICore
import PNP.ALGVMatroidBasisMLSI
import PNP.LGT14HigherOrderCheegerSSECore
import PNP.GrandBarrierSynthesis

/-!
# Erbar–Maas Entropic Ricci Curvature, `MLSI`, and Four-Pillar Discrete Curvature Atlas

This module formalizes the Erbar–Maas (`EM '12`) discrete entropic Ricci curvature on finite
weighted graphs and reversible Markov chains, derives the Modified Log-Sobolev Inequality
(`MLSI`), proves both halves of the discrete Otto–Villani chain (geodesic `K`-convexity ⇒ HWI ⇒
`MLSI`, and `Ric_ent ≥ K > 0` ⇒ `MLSI(2K)` ⇒ Talagrand transport-entropy along the heat flow),
bridges directly into `PNP.ChenEldanLocalizationMLSICore`, `PNP.ALGVMatroidBasisMLSI`, and
`PNP.LGT14HigherOrderCheegerSSECore`, and synthesizes all four discrete Ricci-curvature pillars
alongside a single isolated Grand-Barrier capstone.

1. **Logarithmic Mean and Entropic Bochner Calculus (`Sections 1–2`):**
   - Defines the logarithmic mean `logMean` (`θ(a, b) = (a - b) / (log a - log b)`), its
     monotonicity, AM–GM–logarithmic-mean bound (`sqrt_mul_le_logMean`), and first partial
     derivative `logMeanD1` (`hasDerivAt_logMean_left`).
   - Defines relative entropy `relEnt` (`ℋ`), discrete Fisher information `fisher` (`ℐ`), the
     Erbar–Maas kinetic action `emAction` (`𝒜(ρ, ψ)`), the Erbar–Maas Bochner functional
     `emBochner` (`ℬ(ρ, ψ)`), and entropic Ricci curvature `EntropicRicciGE G K` (`K 𝒜 ≤ ℬ`),
     proving `EntropicRicciGE.entropyCurv` (`d/dt ℐ(P_t ρ) ≤ -2K ℐ(P_t ρ)`).
2. **Heat-Flow Entropy Dissipation and `Ric_ent ≥ K > 0 ⇒ MLSI(2K)` (`Sections 3–5`):**
   - Proves the de Bruijn identity (`hasDerivAt_relEnt_heat`), second-order entropy dissipation
     (`hasDerivAt_fisher_heat`), and `mlsi_of_entropicRicci` (`2K · Ent(f) ≤ ℐ(f)`).
   - Proves exact two-point entropic Ricci curvature `twoPoint_entropicRicci`
     (`Ric ≥ (p + q)/2 + √(p q)`) and `twoPoint_mlsi` (`(√p + √q)² · Ent ≤ ℐ`).
   - Verifies exact `1:1` compatibility with `PNP.ChenEldanLocalizationMLSICore.mlsiDirichletForm`
     (including the `1/2` normalization factor, `mlsiDirichletForm_eq_fisher`) and `entR`
     (`entR_eq_ent`), proving `satisfiesMLSI_of_entropicRicci` (full support) and
     `satisfiesMLSI_of_entropicRicci_support` (general reversible chains supported on a subset).
3. **Benamou–Brenier Transport Metric `entropicW2`, HWI, and Talagrand (`Section 6`):**
   - Defines admissible discrete continuity-equation curves (`IsEMCurve`) and the Benamou–Brenier
     logarithmic-mean transport distance `entropicW2` (`entropicW2Sq`).
   - Proves the exact entropy-slope Cauchy–Schwarz bound along any admissible curve
     (`IsEMCurve.hasDerivAt_relEnt`, `IsEMCurve.abs_deriv_relEnt_le`), derives the discrete HWI
     inequality (`SatisfiesHWI`) from displacement `K`-convexity (`hwi_of_geodesicConvex`), and
     derives `MLSI(2K)` from HWI (`hwi_implies_mlsi`).
   - Proves unconditionally via an explicit exponential time-reparameterization of the heat flow
     that `MLSI(2K)` (and hence `EntropicRicciGE G K` with `K > 0`) implies Talagrand's
     transport-entropy inequality `𝒲(ρ, P_T ρ)² ≤ (2 / K) ℋ(ρ)` uniformly in `T ≥ 0`
     (`talagrand_heat_of_mlsi`, `talagrand_heat_of_entropicRicci`).
4. **Concrete Symmetric, Asymmetric, and Kernel `decide` Two-Point Witnesses (`Section 7`):**
   - Symmetric `(1/2, 1/2)` (`twoPointKernel_half_mlsi`, sharp constant `2`), asymmetric
     `(3/10, 7/10)` (`twoPointKernel_asymmetric_3_7_mlsi`, exact `1 + 2 √(21/100)` and rational
     lower bound `1916/1000`), continuous-time `(1, 4)` (`twoPoint_1_4_entropicRicci_and_mlsi`,
     `Ric ≥ 9/2`, `MLSI(9)` and rescaled `(1/5, 4/5)` `MLSI(9/5)`), and choice-free integer
     `decide` witnesses (`twoPoint_kernel_decide_witnesses`).
5. **Live Bridges and Four-Pillar Synthesis (`Sections 8–9`):**
   - Exact KL-to-relative-entropy and Pinsker bridges (`discreteKL_eq_relEnt`, `tvDist_sq_le_relEnt`),
     matroid basis-exchange `MLSI` bridge (`matroidBasisGraph_mlsi_of_entropicRicci`,
     `erbarMaas_chenEldan_algv_bridge` tying into `mlsi_optimal_glauber_mixing_time`,
     `cgm_mlsi_optimal_mixing_time`, and `k22_perm_fails_mconvexity`), and `RegGraph`-to-`WGraph`
     quadratic-form bridge (`regGraphToWGraph_poincare_iff`,
     `cd_implies_regGraph_smallSetExpansion`, `lgt_graphQ3_cd_and_smallSetExpansion` transferring
     `Q_3` `CD(2/3, ∞)` directly into `smallSetExpansion graphQ3 (1 / k)` and contrasting with
     `smallSetExpansion_two_div_two_eq_zero`).
   - Unconditional four-pillar synthesis (`ricci_curvature_buser_mlsi_atlas`) uniting all four
     discrete Ricci curvature modules, plus a single isolated grand-barrier capstone
     (`ricci_curvature_mlsi_and_grand_barrier_capstone`) carrying
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## References & Prior Art

- Matthias Erbar and Jan Maas (2012), *Ricci Curvature of Finite Markov Chains via Convexity of
  the Entropy*, *Archive for Rational Mechanics and Analysis* 206(3):997–1038
  (`doi:10.1007/s00205-012-0554-z`).
- Yann Ollivier (2009), *Ricci curvature of Markov chains on metric spaces*, *Journal of
  Functional Analysis* 256(3):810–864 (`doi:10.1016/j.jfa.2008.11.001`).
- Yong Lin, Linyuan Lu, and Shing-Tung Yau (2011), *Ricci curvature of graphs*, *Tohoku
  Mathematical Journal* 63(4):605–627 (`doi:10.2748/tmj/1325886283`).
- Shiping Liu, Florentin Münch, and Norbert Peyerimhoff (2018), *Bakry–Émery curvature and
  diameter bounds on graphs*, *Calculus of Variations and Partial Differential Equations*
  57(2):Article 67 (`doi:10.1007/s00526-018-1334-x`).
- Florentin Münch (2017), *Remarks on curvature dimension conditions on graphs*, *Calculus of
  Variations and Partial Differential Equations* 56(1):Article 11
  (`doi:10.1007/s00526-016-1104-6`).
- Bo'az Klartag, Gady Kozma, Peter Ralli, and Prasad Tetali (2016), *Discrete Curvature and
  Abelian Groups*, *Canadian Journal of Mathematics* 68(3):655–674
  (`doi:10.4153/CJM-2015-046-8`).
- Prior Lean 4 work credited: https://github.com/TauCetiProject/TauCeti
  (`Lichnerowicz/Basic.lean`, `Lichnerowicz/Equality.lean`, `MarkovChain/Cheeger.lean`) and
  https://github.com/google-deepmind/formal-papers (`GraphCurvature/OllivierRicci.lean`,
  `GraphCurvature/WeightedRicci.lean`, `GraphCurvature/BakryEmery.lean`,
  `GraphCurvature/FormanRicci.lean`, `SimpleGraph/ClosedOllivierRicci.lean`,
  `SpectralGraph/AbelianBuser.lean`, `MarkovProcess/BakryEmeryPoincare.lean`,
  `MarkovProcess/BakryEmeryCutoff.lean`, `MarkovChain/BakryEmeryMixing.lean`,
  `LogSobolev/BakryEmery.lean`).
-/

set_option autoImplicit false

namespace PNP.ErbarMaasEntropicRicciMLSICore

open Finset
open PNP.FiniteDimBakryEmeryLichnerowiczCore

/-! ## Section 1: The logarithmic mean -/

/-- The **logarithmic mean** `θ(a, b) = (a - b) / (log a - log b)`, extended by `θ(a, a) = a`. -/
noncomputable def logMean (a b : ℝ) : ℝ :=
  if a = b then a else (a - b) / (Real.log a - Real.log b)

/-- `θ(a, a) = a`. -/
theorem logMean_self (a : ℝ) : logMean a a = a := by
  simp [logMean]

/-- The logarithmic mean is symmetric. -/
theorem logMean_comm (a b : ℝ) : logMean a b = logMean b a := by
  unfold logMean
  by_cases h : a = b
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ← neg_sub b a,
      ← neg_sub (Real.log b) (Real.log a), neg_div_neg_eq]

private theorem log_sub_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) :
    Real.log a - Real.log b ≠ 0 := fun h0 =>
  h (Real.log_injOn_pos (Set.mem_Ioi.2 ha) (Set.mem_Ioi.2 hb) (sub_eq_zero.1 h0))

/-- Defining property of the logarithmic mean: `θ(a, b) (log a - log b) = a - b`. -/
theorem logMean_mul_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logMean a b * (Real.log a - Real.log b) = a - b := by
  unfold logMean
  by_cases h : a = b
  · subst h
    simp
  · rw [ite_eq_right h]
    exact div_mul_cancel₀ _ (log_sub_ne_zero ha hb h)

/-- The logarithmic mean of positive numbers is positive. -/
theorem logMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < logMean a b := by
  unfold logMean
  by_cases h : a = b
  · rw [ite_eq_left h]
    exact ha
  · rw [ite_eq_right h]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have h1 := Real.log_lt_log ha hlt
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · have h1 := Real.log_lt_log hb hgt
      exact div_pos (by linarith) (by linarith)

/-- Scalar inequality `2 log s ≤ s - 1/s` for `s ≥ 1` (monotonicity of the difference). -/
theorem two_log_le_sub_inv {s : ℝ} (hs : 1 ≤ s) : 2 * Real.log s ≤ s - s⁻¹ := by
  have hd : ∀ r : ℝ, 0 ≤ r → HasDerivAt
      (fun r : ℝ => (1 + r) - (1 + r)⁻¹ - 2 * Real.log (1 + r))
      (1 - -1 / (1 + r) ^ 2 - 2 * (1 / (1 + r))) r := by
    intro r hr
    have h1 : HasDerivAt (fun r : ℝ => 1 + r) 1 r := (hasDerivAt_id' r).const_add 1
    have hne : (1 + r) ≠ 0 := by positivity
    exact (h1.sub (h1.inv hne)).sub ((h1.log hne).const_mul 2)
  have h := le_of_hasDerivAt_nonneg_Ioi
    (F := fun r : ℝ => (1 + r) - (1 + r)⁻¹ - 2 * Real.log (1 + r))
    (F' := fun r => 1 - -1 / (1 + r) ^ 2 - 2 * (1 / (1 + r)))
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt) (fun r hr => hd r hr.le)
    (fun r hr => by
      have hpos : 0 < 1 + r := by linarith
      have e : 1 - -1 / (1 + r) ^ 2 - 2 * (1 / (1 + r)) = (1 - 1 / (1 + r)) ^ 2 := by
        field_simp
        ring
      rw [e]
      exact sq_nonneg _) (t := s - 1) (by linarith)
  simp only [add_zero, inv_one, sub_self, Real.log_one, mul_zero, add_sub_cancel] at h
  linarith

private theorem mul_log_sub_le_aux {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (v - u) * (Real.log v - Real.log u) ≤ (v - u) ^ 2 / Real.sqrt (u * v) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  obtain ⟨a, ha0, hua⟩ : ∃ a : ℝ, 0 < a ∧ u = a ^ 2 :=
    ⟨Real.sqrt u, Real.sqrt_pos.2 hu, (Real.sq_sqrt hu.le).symm⟩
  obtain ⟨b, hb0, hvb⟩ : ∃ b : ℝ, 0 < b ∧ v = b ^ 2 :=
    ⟨Real.sqrt v, Real.sqrt_pos.2 hv, (Real.sq_sqrt hv.le).symm⟩
  subst hua hvb
  have hab : a ≤ b := by nlinarith
  have hs : 1 ≤ b / a := by
    rw [le_div_iff₀ ha0]
    linarith
  have h1 := two_log_le_sub_inv hs
  have hlog : Real.log (b ^ 2) - Real.log (a ^ 2) = 2 * Real.log (b / a) := by
    rw [Real.log_pow, Real.log_pow, Real.log_div hb0.ne' ha0.ne']
    push_cast
    ring
  have hsqrt : Real.sqrt (a ^ 2 * b ^ 2) = a * b := by
    rw [← mul_pow, Real.sqrt_sq (by positivity)]
  have hinv : b / a - (b / a)⁻¹ = (b ^ 2 - a ^ 2) / (a * b) := by
    field_simp
  rw [hlog, hsqrt]
  have h2 : 0 ≤ b ^ 2 - a ^ 2 := by nlinarith
  calc (b ^ 2 - a ^ 2) * (2 * Real.log (b / a))
      ≤ (b ^ 2 - a ^ 2) * (b / a - (b / a)⁻¹) := mul_le_mul_of_nonneg_left h1 h2
    _ = (b ^ 2 - a ^ 2) ^ 2 / (a * b) := by
        rw [hinv]
        ring

/-- **Logarithmic–geometric mean inequality** in product form:
`(v - u)(log v - log u) ≤ (v - u)² / √(u v)` for positive `u, v`. -/
theorem mul_log_sub_le_sq_div_sqrt {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (v - u) * (Real.log v - Real.log u) ≤ (v - u) ^ 2 / Real.sqrt (u * v) := by
  rcases le_total u v with h | h
  · exact mul_log_sub_le_aux hu h
  · have h1 := mul_log_sub_le_aux hv h
    have e1 : (v - u) * (Real.log v - Real.log u) = (u - v) * (Real.log u - Real.log v) := by
      ring
    have e2 : (v - u) ^ 2 / Real.sqrt (u * v) = (u - v) ^ 2 / Real.sqrt (v * u) := by
      rw [mul_comm u v]
      ring
    rw [e1, e2]
    exact h1

/-- **The logarithmic mean dominates the geometric mean:** `√(u v) ≤ θ(u, v)`. -/
theorem sqrt_mul_le_logMean {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.sqrt (u * v) ≤ logMean u v := by
  by_cases h : u = v
  · subst h
    rw [logMean_self, Real.sqrt_mul_self hu.le]
  · have hsq : 0 < Real.sqrt (u * v) := Real.sqrt_pos.2 (mul_pos hu hv)
    have h1 := mul_log_sub_le_sq_div_sqrt hu hv
    have h2 := logMean_mul_log_sub hu hv
    have hθ := logMean_pos hu hv
    have hD : 0 < (v - u) * (Real.log v - Real.log u) := by
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have := Real.log_lt_log hu hlt
        exact mul_pos (by linarith) (by linarith)
      · have := Real.log_lt_log hv hgt
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have h3 : (v - u) ^ 2 = logMean u v * ((v - u) * (Real.log v - Real.log u)) := by
      have h4 : (v - u) = logMean u v * (Real.log v - Real.log u) := by linarith
      calc (v - u) ^ 2 = (v - u) * (v - u) := sq _
        _ = (logMean u v * (Real.log v - Real.log u)) * (v - u) := by rw [← h4]
        _ = logMean u v * ((v - u) * (Real.log v - Real.log u)) := by ring
    rw [h3, le_div_iff₀ hsq] at h1
    have h5 : Real.sqrt (u * v) * ((v - u) * (Real.log v - Real.log u)) ≤
        logMean u v * ((v - u) * (Real.log v - Real.log u)) := by linarith
    exact le_of_mul_le_mul_right h5 hD

/-- Explicit first partial derivative `∂₁θ(a, b)` of the logarithmic mean, with the diagonal
value `∂₁θ(a, a) = 1/2` (its continuous extension). -/
noncomputable def logMeanD1 (a b : ℝ) : ℝ :=
  if a = b then 1 / 2
  else ((Real.log a - Real.log b) - (a - b) / a) / (Real.log a - Real.log b) ^ 2

/-- Off the diagonal, `logMeanD1 a b` is the derivative of `s ↦ θ(s, b)` at `s = a`. -/
theorem hasDerivAt_logMean_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) :
    HasDerivAt (fun s => logMean s b) (logMeanD1 a b) a := by
  have hne := log_sub_ne_zero ha hb h
  have h1 : HasDerivAt (fun s : ℝ => s - b) 1 a := (hasDerivAt_id' a).sub_const b
  have h2 : HasDerivAt (fun s : ℝ => Real.log s - Real.log b) (1 / a) a :=
    ((hasDerivAt_id' a).log ha.ne').sub_const _
  have h3 := h1.div h2 hne
  have e : (1 * (Real.log a - Real.log b) - (a - b) * (1 / a)) / (Real.log a - Real.log b) ^ 2 =
      logMeanD1 a b := by
    unfold logMeanD1
    rw [ite_eq_right h]
    congr 1
    ring
  rw [e] at h3
  refine h3.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ s in nhds a, s ≠ b := (continuous_id.tendsto a).eventually_ne h
  filter_upwards [hev] with s hs
  unfold logMean
  rw [ite_eq_right hs]
  rfl

/-- Key algebraic identity: `∂₁θ(a, b) (log b - log a)² = (log a - log b) - (a - b)/a`. -/
theorem logMeanD1_mul_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logMeanD1 a b * (Real.log b - Real.log a) ^ 2 = (Real.log a - Real.log b) - (a - b) / a := by
  unfold logMeanD1
  by_cases h : a = b
  · subst h
    simp
  · rw [ite_eq_right h]
    have hne := log_sub_ne_zero ha hb h
    have e : (Real.log b - Real.log a) ^ 2 = (Real.log a - Real.log b) ^ 2 := by ring
    rw [e]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hne)

/-! ## Section 2: Entropy, Fisher information, and the Erbar–Maas functionals -/

variable {V : Type} [Fintype V]

/-- Relative entropy functional `ℋ(ρ) = ∫ ρ log ρ dm` of a density `ρ` with respect to `m`. -/
noncomputable def relEnt (G : WGraph V) (ρ : V → ℝ) : ℝ :=
  G.integ (fun x => ρ x * Real.log (ρ x))

/-- Discrete Fisher information (entropy production)
`ℐ(ρ) = ∫ Γ(ρ, log ρ) dm = (1/2) ∑_{x, y} w(x, y) (ρ(y) - ρ(x)) (log ρ(y) - log ρ(x))`. -/
noncomputable def fisher (G : WGraph V) (ρ : V → ℝ) : ℝ :=
  G.integ (G.gam ρ (fun x => Real.log (ρ x)))

/-- Erbar–Maas **action** `𝒜(ρ, ψ) = (1/2) ∑_{x, y} w(x, y) θ(ρ(x), ρ(y)) (ψ(y) - ψ(x))²`,
the squared norm of the discrete gradient `∇ψ` in the logarithmic-mean metric at `ρ`. -/
noncomputable def emAction (G : WGraph V) (ρ ψ : V → ℝ) : ℝ :=
  (1 / 2) * ∑ x, ∑ y, G.w x y * (logMean (ρ x) (ρ y) * (ψ y - ψ x) ^ 2)

/-- Erbar–Maas **Bochner form**
`ℬ(ρ, ψ) = (1/2) ⟨Δ̂ρ · ∇ψ, ∇ψ⟩ - ⟨ρ̂ · ∇ψ, ∇Δψ⟩` with
`Δ̂ρ(x, y) = ∂₁θ(ρ(x), ρ(y)) Δρ(x) + ∂₂θ(ρ(x), ρ(y)) Δρ(y)`; this is the Hessian of the entropy
in the logarithmic-mean transport geometry. -/
noncomputable def emBochner (G : WGraph V) (ρ ψ : V → ℝ) : ℝ :=
  (1 / 4) * ∑ x, ∑ y, G.w x y *
      ((logMeanD1 (ρ x) (ρ y) * G.lap ρ x + logMeanD1 (ρ y) (ρ x) * G.lap ρ y) *
        (ψ y - ψ x) ^ 2) -
    (1 / 2) * ∑ x, ∑ y, G.w x y *
      (logMean (ρ x) (ρ y) * ((ψ y - ψ x) * (G.lap ψ y - G.lap ψ x)))

/-- **Entropic Ricci curvature lower bound `Ric ≥ K`** in the Erbar–Maas sense, via their
Bochner-type characterization: `ℬ(ρ, ψ) ≥ K 𝒜(ρ, ψ)` for every positive density `ρ` and every
potential `ψ` (equivalent to `K`-convexity of the entropy along transport geodesics). -/
def EntropicRicciGE (G : WGraph V) (K : ℝ) : Prop :=
  ∀ ρ ψ : V → ℝ, (∀ x, 0 < ρ x) → K * emAction G ρ ψ ≤ emBochner G ρ ψ

/-- Time derivative of the Fisher information along the heat flow, as an explicit functional:
`∫ Γ(Δu, log u) dm + ∫ Γ(u, Δu / u) dm`. -/
noncomputable def fisherDeriv (G : WGraph V) (u : V → ℝ) : ℝ :=
  G.integ (G.gam (G.lap u) (fun x => Real.log (u x))) +
    G.integ (G.gam u (fun x => G.lap u x / u x))

/-- **Entropy-production curvature bound** (Bakry–Émery condition along the heat flow):
`-d/dt ℐ(P_t u) ≥ 2K ℐ(u)` for every positive `u`. This is the restriction of the Erbar–Maas
Bochner inequality to the gradient-flow direction `ψ = log ρ` (see `EntropicRicciGE.entropyCurv`),
and it is all that the entropy-dissipation proof of the modified log-Sobolev inequality uses. -/
def EntropyCurvGE (G : WGraph V) (K : ℝ) : Prop :=
  ∀ u : V → ℝ, (∀ x, 0 < u x) → 2 * K * fisher G u ≤ -fisherDeriv G u

/-- Double-sum form of the integrated carré du champ. -/
theorem integ_gam_eq_sum (G : WGraph V) (f g : V → ℝ) :
    G.integ (G.gam f g) = (1 / 2) * ∑ x, ∑ y, G.w x y * ((f y - f x) * (g y - g x)) := by
  unfold WGraph.integ
  simp only [G.m_mul_gam]
  rw [← Finset.sum_div]
  ring

private theorem logMean_mul_log_sub' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logMean a b * (Real.log b - Real.log a) = b - a := by
  have h := logMean_mul_log_sub ha hb
  linarith

/-- The Fisher information is the Erbar–Maas action of the potential `log ρ`:
`ℐ(ρ) = 𝒜(ρ, log ρ)`. -/
theorem fisher_eq_emAction (G : WGraph V) {ρ : V → ℝ} (hρ : ∀ x, 0 < ρ x) :
    fisher G ρ = emAction G ρ (fun x => Real.log (ρ x)) := by
  unfold fisher emAction
  rw [integ_gam_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have h := logMean_mul_log_sub' (hρ x) (hρ y)
  have h2 : logMean (ρ x) (ρ y) * (Real.log (ρ y) - Real.log (ρ x)) ^ 2 =
      (ρ y - ρ x) * (Real.log (ρ y) - Real.log (ρ x)) := by
    rw [sq, ← mul_assoc, h]
  rw [h2]

/-- The Fisher information of a positive function is nonnegative. -/
theorem fisher_nonneg (G : WGraph V) {ρ : V → ℝ} (hρ : ∀ x, 0 < ρ x) : 0 ≤ fisher G ρ := by
  rw [fisher_eq_emAction G hρ]
  unfold emAction
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
  exact mul_nonneg (G.w_nonneg x y)
    (mul_nonneg (logMean_pos (hρ x) (hρ y)).le (sq_nonneg _))

/-- Symmetrization of a weighted double sum: the two "one-sided" sums agree. -/
private theorem sum_sum_swap (G : WGraph V) (F : V → V → ℝ) :
    ∑ x, ∑ y, G.w x y * F y x = ∑ x, ∑ y, G.w x y * F x y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [G.w_symm y x]

private theorem sum_w_sub (G : WGraph V) (f : V → ℝ) (x : V) :
    ∑ y, G.w x y * (f x - f y) = -(G.m x * G.lap f x) := by
  rw [G.m_mul_lap, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- **The Erbar–Maas Bochner form in the gradient-flow direction is the entropy-production
rate:** `ℬ(ρ, log ρ) = -(1/2) d/dt ℐ(P_t ρ)|_{t = 0}` for every positive `ρ`. -/
theorem emBochner_log (G : WGraph V) {ρ : V → ℝ} (hρ : ∀ x, 0 < ρ x) :
    emBochner G ρ (fun x => Real.log (ρ x)) = -(1 / 2) * fisherDeriv G ρ := by
  -- Second (transport) term.
  have hT2 : (1 / 2) * ∑ x, ∑ y, G.w x y * (logMean (ρ x) (ρ y) *
      ((Real.log (ρ y) - Real.log (ρ x)) *
        (G.lap (fun z => Real.log (ρ z)) y - G.lap (fun z => Real.log (ρ z)) x))) =
      G.integ (G.gam ρ (G.lap fun z => Real.log (ρ z))) := by
    rw [integ_gam_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_assoc (logMean (ρ x) (ρ y)), logMean_mul_log_sub' (hρ x) (hρ y)]
  -- First (Hessian-of-mobility) term, pointwise.
  have hpt : ∀ x y, (logMeanD1 (ρ x) (ρ y) * G.lap ρ x + logMeanD1 (ρ y) (ρ x) * G.lap ρ y) *
      (Real.log (ρ y) - Real.log (ρ x)) ^ 2 =
      G.lap ρ x * ((Real.log (ρ x) - Real.log (ρ y)) - (ρ x - ρ y) / ρ x) +
        G.lap ρ y * ((Real.log (ρ y) - Real.log (ρ x)) - (ρ y - ρ x) / ρ y) := by
    intro x y
    have h1 := logMeanD1_mul_sq (hρ x) (hρ y)
    have h2 := logMeanD1_mul_sq (hρ y) (hρ x)
    have e : (Real.log (ρ x) - Real.log (ρ y)) ^ 2 = (Real.log (ρ y) - Real.log (ρ x)) ^ 2 := by
      ring
    rw [e] at h2
    rw [add_mul, mul_right_comm, h1, mul_right_comm, h2]
    ring
  have hT1 : ∑ x, ∑ y, G.w x y *
      ((logMeanD1 (ρ x) (ρ y) * G.lap ρ x + logMeanD1 (ρ y) (ρ x) * G.lap ρ y) *
        (Real.log (ρ y) - Real.log (ρ x)) ^ 2) =
      2 * (-G.integ (fun x => G.lap ρ x * G.lap (fun z => Real.log (ρ z)) x) +
        G.integ (fun x => G.lap ρ x / ρ x * G.lap ρ x)) := by
    have hone : ∑ x, ∑ y, G.w x y *
        (G.lap ρ x * ((Real.log (ρ x) - Real.log (ρ y)) - (ρ x - ρ y) / ρ x)) =
        -G.integ (fun x => G.lap ρ x * G.lap (fun z => Real.log (ρ z)) x) +
          G.integ (fun x => G.lap ρ x / ρ x * G.lap ρ x) := by
      unfold WGraph.integ
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have e1 : ∑ y, G.w x y *
          (G.lap ρ x * ((Real.log (ρ x) - Real.log (ρ y)) - (ρ x - ρ y) / ρ x)) =
          G.lap ρ x * (∑ y, G.w x y * (Real.log (ρ x) - Real.log (ρ y))) -
            G.lap ρ x / ρ x * ∑ y, G.w x y * (ρ x - ρ y) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [e1, sum_w_sub G (fun z => Real.log (ρ z)) x, sum_w_sub G ρ x]
      ring
    have htwo : ∑ x, ∑ y, G.w x y *
        (G.lap ρ y * ((Real.log (ρ y) - Real.log (ρ x)) - (ρ y - ρ x) / ρ y)) =
        ∑ x, ∑ y, G.w x y *
          (G.lap ρ x * ((Real.log (ρ x) - Real.log (ρ y)) - (ρ x - ρ y) / ρ x)) :=
      sum_sum_swap G (fun x y =>
        G.lap ρ x * ((Real.log (ρ x) - Real.log (ρ y)) - (ρ x - ρ y) / ρ x))
    have hsplit : ∑ x, ∑ y, G.w x y *
        ((logMeanD1 (ρ x) (ρ y) * G.lap ρ x + logMeanD1 (ρ y) (ρ x) * G.lap ρ y) *
          (Real.log (ρ y) - Real.log (ρ x)) ^ 2) =
        ∑ x, ∑ y, G.w x y *
          (G.lap ρ x * ((Real.log (ρ x) - Real.log (ρ y)) - (ρ x - ρ y) / ρ x)) +
        ∑ x, ∑ y, G.w x y *
          (G.lap ρ y * ((Real.log (ρ y) - Real.log (ρ x)) - (ρ y - ρ x) / ρ y)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hpt x y]
      ring
    rw [hsplit, htwo, hone]
    ring
  -- Green's formula for the three integrated carré du champ terms.
  have hG1 : G.integ (G.gam ρ (G.lap fun z => Real.log (ρ z))) =
      -G.integ (fun x => G.lap (fun z => Real.log (ρ z)) x * G.lap ρ x) := by
    rw [G.integ_mul_lap ρ (G.lap fun z => Real.log (ρ z)), neg_neg]
  have hG2 : G.integ (G.gam (G.lap ρ) (fun x => Real.log (ρ x))) =
      -G.integ (fun x => G.lap ρ x * G.lap (fun z => Real.log (ρ z)) x) := by
    rw [G.integ_mul_lap (fun z => Real.log (ρ z)) (G.lap ρ), neg_neg]
    congr 1
    funext x
    exact G.gam_comm _ _ x
  have hG3 : G.integ (G.gam ρ (fun x => G.lap ρ x / ρ x)) =
      -G.integ (fun x => G.lap ρ x / ρ x * G.lap ρ x) := by
    rw [G.integ_mul_lap ρ (fun x => G.lap ρ x / ρ x), neg_neg]
  have hcomm : G.integ (fun x => G.lap (fun z => Real.log (ρ z)) x * G.lap ρ x) =
      G.integ (fun x => G.lap ρ x * G.lap (fun z => Real.log (ρ z)) x) := by
    congr 1
    funext x
    ring
  unfold emBochner fisherDeriv
  rw [hT1, hT2, hG1, hG2, hG3, hcomm]
  ring

/-- **The Erbar–Maas entropic Ricci bound implies the entropy-production curvature bound**
(specialize the Bochner inequality to `ψ = log ρ`). -/
theorem EntropicRicciGE.entropyCurv {G : WGraph V} {K : ℝ} (h : EntropicRicciGE G K) :
    EntropyCurvGE G K := by
  intro u hu
  have h1 := h u (fun x => Real.log (u x)) hu
  rw [emBochner_log G hu, ← fisher_eq_emAction G hu] at h1
  linarith

/-! ## Section 3: Entropy dissipation along the heat flow and the modified log-Sobolev inequality -/

/-- Differentiating the integral of a differentiable curve of functions. -/
theorem hasDerivAt_integ (G : WGraph V) {c : ℝ → V → ℝ} {c' : V → ℝ} {s : ℝ}
    (hc : HasDerivAt c c' s) : HasDerivAt (fun r => G.integ (c r)) (G.integ c') s := by
  have h1 : ∀ x ∈ (Finset.univ : Finset V),
      HasDerivAt (fun r => G.m x * c r x) (G.m x * c' x) s :=
    fun x _ => ((hasDerivAt_pi.1 hc) x).const_mul (G.m x)
  exact HasDerivAt.fun_sum h1

/-- Bilinear product rule for the carré du champ along two differentiable curves. -/
theorem hasDerivAt_gam_pair (G : WGraph V) {u v : ℝ → V → ℝ} {u' v' : V → ℝ} {s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun r => G.gam (u r) (v r))
      (fun x => G.gam u' (v s) x + G.gam (u s) v' x) s := by
  rw [hasDerivAt_pi]
  intro x
  have hux : ∀ z, HasDerivAt (fun r => u r z) (u' z) s := fun z => (hasDerivAt_pi.1 hu) z
  have hvx : ∀ z, HasDerivAt (fun r => v r z) (v' z) s := fun z => (hasDerivAt_pi.1 hv) z
  have h1 : ∀ y ∈ (Finset.univ : Finset V),
      HasDerivAt (fun r => G.w x y * ((u r y - u r x) * (v r y - v r x)))
        (G.w x y * ((u' y - u' x) * (v s y - v s x) + (u s y - u s x) * (v' y - v' x))) s := by
    intro y _
    exact (((hux y).sub (hux x)).mul ((hvx y).sub (hvx x))).const_mul (G.w x y)
  have h2 := (HasDerivAt.fun_sum h1).div_const (2 * G.m x)
  refine h2.congr_deriv ?_
  unfold WGraph.gam
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Derivative of the pointwise logarithm of a differentiable non-vanishing curve. -/
theorem hasDerivAt_log_curve {W : Type} [Fintype W] {u : ℝ → W → ℝ} {u' : W → ℝ} {s : ℝ}
    (hu : HasDerivAt u u' s) (hpos : ∀ x, u s x ≠ 0) :
    HasDerivAt (fun r => fun x => Real.log (u r x)) (fun x => u' x / u s x) s := by
  rw [hasDerivAt_pi]
  intro x
  exact ((hasDerivAt_pi.1 hu) x).log (hpos x)

/-- **Entropy dissipation (de Bruijn identity):** `d/dt ℋ(P_t ρ) = -ℐ(P_t ρ)` for `t ≥ 0`. -/
theorem hasDerivAt_relEnt_heat (G : WGraph V) {ρ : V → ℝ} (hρ : ∀ x, 0 < ρ x) {s : ℝ}
    (hs : 0 ≤ s) :
    HasDerivAt (fun r => relEnt G (G.heat r ρ)) (-fisher G (G.heat s ρ)) s := by
  have hpos : ∀ x, 0 < G.heat s ρ x := G.heat_pos hs hρ
  have hu := G.hasDerivAt_heat_apply ρ s
  have hc : HasDerivAt (fun r => fun x => G.heat r ρ x * Real.log (G.heat r ρ x))
      (fun x => G.lap (G.heat s ρ) x * Real.log (G.heat s ρ x) +
        G.heat s ρ x * (G.lap (G.heat s ρ) x / G.heat s ρ x)) s := by
    rw [hasDerivAt_pi]
    intro x
    have hx := (hasDerivAt_pi.1 hu) x
    exact hx.mul (hx.log (hpos x).ne')
  refine (hasDerivAt_integ G hc).congr_deriv ?_
  have e1 : (fun x => G.lap (G.heat s ρ) x * Real.log (G.heat s ρ x) +
      G.heat s ρ x * (G.lap (G.heat s ρ) x / G.heat s ρ x)) =
      fun x => Real.log (G.heat s ρ x) * G.lap (G.heat s ρ) x + G.lap (G.heat s ρ) x := by
    funext x
    have hne := (hpos x).ne'
    field_simp
  unfold fisher
  rw [e1, G.integ_add, G.integ_lap, add_zero,
    G.integ_mul_lap (G.heat s ρ) (fun x => Real.log (G.heat s ρ x))]

/-- **Second-order entropy dissipation:** `d/dt ℐ(P_t ρ) = fisherDeriv (P_t ρ)` for `t ≥ 0`. -/
theorem hasDerivAt_fisher_heat (G : WGraph V) {ρ : V → ℝ} (hρ : ∀ x, 0 < ρ x) {s : ℝ}
    (hs : 0 ≤ s) :
    HasDerivAt (fun r => fisher G (G.heat r ρ)) (fisherDeriv G (G.heat s ρ)) s := by
  have hpos : ∀ x, 0 < G.heat s ρ x := G.heat_pos hs hρ
  have hu := G.hasDerivAt_heat_apply ρ s
  have hv := hasDerivAt_log_curve hu (fun x => (hpos x).ne')
  have h := hasDerivAt_integ G (hasDerivAt_gam_pair G hu hv)
  refine h.congr_deriv ?_
  unfold fisherDeriv
  exact G.integ_add _ _

private theorem integ_one (G : WGraph V) (hprob : ∑ x, G.m x = 1) :
    G.integ (fun _ : V => (1 : ℝ)) = 1 := by
  unfold WGraph.integ
  simp only [mul_one]
  exact hprob

/-- **Entropy-production curvature implies the modified log-Sobolev inequality (normalized
form).** On a connected weighted graph with probability vertex measure, `EntropyCurvGE G K` with
`K > 0` gives `2K ℋ(ρ) ≤ ℐ(ρ)` for every positive probability density `ρ`. The proof is the
Bakry–Émery entropy-dissipation argument: `t ↦ ℋ(P_t ρ) - ℐ(P_t ρ) / (2K)` is nondecreasing along
the heat flow and its limit at infinity is at most `0`. -/
theorem relEnt_le_fisher_of_entropyCurv (G : WGraph V) {K : ℝ} (hK : 0 < K)
    (hcurv : EntropyCurvGE G K) (hconn : G.Connected) (hprob : ∑ x, G.m x = 1) {ρ : V → ℝ}
    (hρ : ∀ x, 0 < ρ x) (hmass : G.integ ρ = 1) : 2 * K * relEnt G ρ ≤ fisher G ρ := by
  obtain ⟨c, hc, hP⟩ := G.exists_poincare_pos hconn
  have h2K : 0 < 2 * K := by positivity
  have hd : ∀ s, 0 ≤ s → HasDerivAt
      (fun r => relEnt G (G.heat r ρ) - fisher G (G.heat r ρ) / (2 * K))
      (-fisher G (G.heat s ρ) - fisherDeriv G (G.heat s ρ) / (2 * K)) s := fun s hs =>
    (hasDerivAt_relEnt_heat G hρ hs).sub ((hasDerivAt_fisher_heat G hρ hs).div_const _)
  have hmono : ∀ T : ℝ, 0 ≤ T → relEnt G ρ - fisher G ρ / (2 * K) ≤
      relEnt G (G.heat T ρ) - fisher G (G.heat T ρ) / (2 * K) := by
    intro T hT
    have h := le_of_hasDerivAt_nonneg_Ioi
      (F := fun r => relEnt G (G.heat r ρ) - fisher G (G.heat r ρ) / (2 * K))
      (F' := fun s => -fisher G (G.heat s ρ) - fisherDeriv G (G.heat s ρ) / (2 * K))
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => hd s hs.le)
      (fun s hs => by
        have h1 := hcurv (G.heat s ρ) (G.heat_pos hs.le hρ)
        have h3 : fisherDeriv G (G.heat s ρ) / (2 * K) ≤ -fisher G (G.heat s ρ) := by
          rw [div_le_iff₀ h2K]
          linarith
        linarith) hT
    simp only [G.heat_zero_apply] at h
    exact h
  have hmean : G.integ (fun x => ρ x - 1) = 0 := by
    rw [G.integ_sub, hmass, integ_one G hprob, sub_self]
  have hent : ∀ T : ℝ, 0 ≤ T → relEnt G (G.heat T ρ) ≤
      G.integ (fun x => (ρ x - 1) ^ 2) * Real.exp (-(2 * c * T)) := by
    intro T hT
    have hpos := G.heat_pos hT hρ
    have hmassT : G.integ (G.heat T ρ) = 1 := by rw [G.integ_heat, hmass]
    have h2 : relEnt G (G.heat T ρ) ≤
        G.integ (fun x => (G.heat T ρ x - 1) ^ 2 + (G.heat T ρ x - 1)) := by
      unfold relEnt
      refine G.integ_mono fun x => ?_
      have hu := hpos x
      have hlog := Real.log_le_sub_one_of_pos hu
      nlinarith
    have h3 : G.integ (fun x => (G.heat T ρ x - 1) ^ 2 + (G.heat T ρ x - 1)) =
        G.integ (fun x => (G.heat T ρ x - 1) ^ 2) := by
      rw [G.integ_add, G.integ_sub, hmassT, integ_one G hprob, sub_self, add_zero]
    have h4 := G.integ_sq_heat_le hP hmean hT
    have e : (fun x => G.heat T (fun z => ρ z - 1) x ^ 2) =
        fun x => (G.heat T ρ x - 1) ^ 2 := by
      funext x
      rw [G.heat_sub_const]
    rw [e] at h4
    linarith
  have hfinal : relEnt G ρ - fisher G ρ / (2 * K) ≤ 0 := by
    refine le_of_forall_exp_decay (M := G.integ (fun x => (ρ x - 1) ^ 2)) (K := 2 * c)
      (by positivity) fun T hT => ?_
    have h1 := hmono T hT
    have h2 := hent T hT
    have h3 := fisher_nonneg G (G.heat_pos hT hρ)
    have h4 : 0 ≤ fisher G (G.heat T ρ) / (2 * K) := div_nonneg h3 h2K.le
    linarith
  have h5 : relEnt G ρ ≤ fisher G ρ / (2 * K) := by linarith
  calc 2 * K * relEnt G ρ ≤ 2 * K * (fisher G ρ / (2 * K)) :=
        mul_le_mul_of_nonneg_left h5 h2K.le
    _ = fisher G ρ := by field_simp

/-- Entropy `Ent_m(f) = ∫ f log f dm - (∫ f dm) log (∫ f dm)` of a positive function with respect
to the probability vertex measure `m`. -/
noncomputable def ent (G : WGraph V) (f : V → ℝ) : ℝ :=
  G.integ (fun x => f x * Real.log (f x)) - G.integ f * Real.log (G.integ f)

/-- The Fisher information is `1`-homogeneous: `ℐ(f / Z) = ℐ(f) / Z`. -/
theorem fisher_div (G : WGraph V) {f : V → ℝ} (hf : ∀ x, 0 < f x) {Z : ℝ} (hZ : 0 < Z) :
    fisher G (fun x => f x / Z) = fisher G f / Z := by
  unfold fisher
  rw [integ_gam_eq_sum, integ_gam_eq_sum, mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Real.log_div (hf y).ne' hZ.ne', Real.log_div (hf x).ne' hZ.ne']
  ring

/-- **Modified log-Sobolev inequality from entropy-production curvature.** On a connected
weighted graph with probability vertex measure, `EntropyCurvGE G K` with `K > 0` implies
`2K · Ent_m(f) ≤ ℐ(f)` for every positive `f`. -/
theorem mlsi_of_entropyCurv (G : WGraph V) {K : ℝ} (hK : 0 < K) (hcurv : EntropyCurvGE G K)
    (hconn : G.Connected) (hprob : ∑ x, G.m x = 1) {f : V → ℝ} (hf : ∀ x, 0 < f x) :
    2 * K * ent G f ≤ fisher G f := by
  have hne : (Finset.univ : Finset V).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hprob
    exact zero_ne_one hprob
  have hZ : 0 < G.integ f :=
    Finset.sum_pos (fun x _ => mul_pos (G.m_pos x) (hf x)) hne
  have hmass : G.integ (fun x => f x / G.integ f) = 1 := by
    have e : (fun x => f x / G.integ f) = fun x => (G.integ f)⁻¹ * f x := by
      funext x
      rw [div_eq_inv_mul]
    rw [e, G.integ_smul]
    exact inv_mul_cancel₀ hZ.ne'
  have key := relEnt_le_fisher_of_entropyCurv G hK hcurv hconn hprob
    (ρ := fun x => f x / G.integ f) (fun x => div_pos (hf x) hZ) hmass
  rw [fisher_div G hf hZ] at key
  have hrel : relEnt G (fun x => f x / G.integ f) = ent G f / G.integ f := by
    unfold relEnt ent
    have e : (fun x => f x / G.integ f * Real.log (f x / G.integ f)) =
        fun x => (G.integ f)⁻¹ * (f x * Real.log (f x) - Real.log (G.integ f) * f x) := by
      funext x
      rw [Real.log_div (hf x).ne' hZ.ne']
      field_simp
    rw [e, G.integ_smul, G.integ_sub, G.integ_smul]
    field_simp
  rw [hrel] at key
  have h1 : 2 * K * (ent G f / G.integ f) * G.integ f ≤ fisher G f / G.integ f * G.integ f :=
    mul_le_mul_of_nonneg_right key hZ.le
  have e1 : 2 * K * (ent G f / G.integ f) * G.integ f = 2 * K * ent G f := by field_simp
  have e2 : fisher G f / G.integ f * G.integ f = fisher G f := div_mul_cancel₀ _ hZ.ne'
  rw [e1, e2] at h1
  exact h1

/-- **Erbar–Maas theorem: `Ric ≥ K > 0` implies the modified log-Sobolev inequality `MLSI(2K)`**
(weighted-graph form): `2K · Ent_m(f) ≤ ℐ(f)` for every positive `f`. -/
theorem mlsi_of_entropicRicci (G : WGraph V) {K : ℝ} (hK : 0 < K) (hric : EntropicRicciGE G K)
    (hconn : G.Connected) (hprob : ∑ x, G.m x = 1) {f : V → ℝ} (hf : ∀ x, 0 < f x) :
    2 * K * ent G f ≤ fisher G f :=
  mlsi_of_entropyCurv G hK hric.entropyCurv hconn hprob hf

/-! ## Section 4: The two-point space -/

/-- Scalar core of the two-point curvature computation: with `g = √(p q)`,
`g θ(u, v) ≤ (1/2)(v - u)(p ∂₁θ(u, v) - q ∂₁θ(v, u)) + ((p + q)/2) θ(u, v)`. -/
theorem twoPoint_scalar {p q u v : ℝ} (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) :
    Real.sqrt (p * q) * logMean u v ≤
      1 / 2 * (v - u) * (p * logMeanD1 u v - q * logMeanD1 v u) + (p + q) / 2 * logMean u v := by
  have hg : Real.sqrt (p * q) ≤ (p + q) / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (p - q)]⟩
  have hg0 : 0 ≤ Real.sqrt (p * q) := Real.sqrt_nonneg _
  by_cases h : u = v
  · subst h
    rw [logMean_self, sub_self, mul_zero, zero_mul, zero_add]
    exact mul_le_mul_of_nonneg_right hg hu.le
  · have hθ := logMean_pos hu hv
    have hs := sqrt_mul_le_logMean hu hv
    have hs0 : 0 < Real.sqrt (u * v) := Real.sqrt_pos.2 (mul_pos hu hv)
    have hl := log_sub_ne_zero hu hv h
    -- Closed form of the right-hand side.
    have hid : 1 / 2 * (v - u) * (p * logMeanD1 u v - q * logMeanD1 v u) +
        (p + q) / 2 * logMean u v = logMean u v ^ 2 * (p / u + q / v) / 2 := by
      have e : Real.log v - Real.log u = -(Real.log u - Real.log v) := by ring
      unfold logMeanD1 logMean
      rw [ite_eq_right h, ite_eq_right (Ne.symm h), ite_eq_right h, e]
      have hu' := hu.ne'
      have hv' := hv.ne'
      field_simp
      ring
    rw [hid]
    -- AM-GM: `(p/u + q/v) √(u v) ≥ 2 √(p q)`.
    have hA : 2 * Real.sqrt (p * q) ≤ (p / u + q / v) * Real.sqrt (u * v) := by
      have h4 : Real.sqrt (4 * (p * q)) = 2 * Real.sqrt (p * q) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [← h4]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (mul_pos hu hv).le]
      have e2 : (p / u + q / v) ^ 2 * (u * v) - 4 * (p * q) = (p * v - q * u) ^ 2 / (u * v) := by
        field_simp
        ring
      have h5 : 0 ≤ (p * v - q * u) ^ 2 / (u * v) := by positivity
      linarith
    have hApos : 0 < p / u + q / v := by positivity
    -- `g θ ≤ θ (A s / 2) ≤ θ (A θ / 2)`.
    have h6 : Real.sqrt (p * q) ≤ (p / u + q / v) * logMean u v / 2 := by
      have h7 : (p / u + q / v) * Real.sqrt (u * v) ≤ (p / u + q / v) * logMean u v :=
        mul_le_mul_of_nonneg_left hs hApos.le
      linarith
    calc Real.sqrt (p * q) * logMean u v
        ≤ (p / u + q / v) * logMean u v / 2 * logMean u v :=
          mul_le_mul_of_nonneg_right h6 hθ.le
      _ = logMean u v ^ 2 * (p / u + q / v) / 2 := by ring

section TwoPoint

variable (G : WGraph Bool)

/-- Laplacian on a two-point graph at the state `false`. -/
theorem twoPoint_lap_false (f : Bool → ℝ) :
    G.lap f false = G.w false true / G.m false * (f true - f false) := by
  unfold WGraph.lap
  rw [Fintype.sum_bool]
  have hm := G.m_ne_zero false
  field_simp
  ring

/-- Laplacian on a two-point graph at the state `true`. -/
theorem twoPoint_lap_true (f : Bool → ℝ) :
    G.lap f true = G.w false true / G.m true * (f false - f true) := by
  unfold WGraph.lap
  rw [Fintype.sum_bool, G.w_symm true false]
  have hm := G.m_ne_zero true
  field_simp
  ring

/-- The Erbar–Maas action on a two-point graph. -/
theorem twoPoint_emAction (ρ ψ : Bool → ℝ) :
    emAction G ρ ψ =
      G.w false true * (logMean (ρ false) (ρ true) * (ψ true - ψ false) ^ 2) := by
  unfold emAction
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, G.w_symm true false,
    logMean_comm (ρ true) (ρ false)]
  ring

/-- The Erbar–Maas Bochner form on a two-point graph. -/
theorem twoPoint_emBochner (ρ ψ : Bool → ℝ) :
    emBochner G ρ ψ = G.w false true *
      ((1 / 2 * (ρ true - ρ false) *
          (G.w false true / G.m false * logMeanD1 (ρ false) (ρ true) -
            G.w false true / G.m true * logMeanD1 (ρ true) (ρ false)) +
        (G.w false true / G.m false + G.w false true / G.m true) *
          logMean (ρ false) (ρ true)) * (ψ true - ψ false) ^ 2) := by
  unfold emBochner
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool, G.w_symm true false,
    logMean_comm (ρ true) (ρ false), twoPoint_lap_false, twoPoint_lap_true,
    twoPoint_lap_false, twoPoint_lap_true]
  ring

/-- **Entropic Ricci curvature of the two-point space.** A two-point reversible chain with jump
rates `p = w / m(false)` and `q = w / m(true)` satisfies the Erbar–Maas bound
`Ric ≥ (p + q)/2 + √(p q)` (equal to `2p` in the symmetric case `p = q`). -/
theorem twoPoint_entropicRicci (hw : 0 < G.w false true) :
    EntropicRicciGE G ((G.w false true / G.m false + G.w false true / G.m true) / 2 +
      Real.sqrt (G.w false true / G.m false * (G.w false true / G.m true))) := by
  intro ρ ψ hρ
  have hp : 0 < G.w false true / G.m false := div_pos hw (G.m_pos false)
  have hq : 0 < G.w false true / G.m true := div_pos hw (G.m_pos true)
  have hs := twoPoint_scalar hp hq (hρ false) (hρ true)
  rw [twoPoint_emAction, twoPoint_emBochner]
  have hd : 0 ≤ (ψ true - ψ false) ^ 2 := sq_nonneg _
  have hmain : ((G.w false true / G.m false + G.w false true / G.m true) / 2 +
      Real.sqrt (G.w false true / G.m false * (G.w false true / G.m true))) *
      logMean (ρ false) (ρ true) ≤
      1 / 2 * (ρ true - ρ false) *
          (G.w false true / G.m false * logMeanD1 (ρ false) (ρ true) -
            G.w false true / G.m true * logMeanD1 (ρ true) (ρ false)) +
        (G.w false true / G.m false + G.w false true / G.m true) *
          logMean (ρ false) (ρ true) := by
    linarith
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmain hd) hw.le
  calc _ = G.w false true * (((G.w false true / G.m false + G.w false true / G.m true) / 2 +
        Real.sqrt (G.w false true / G.m false * (G.w false true / G.m true))) *
        logMean (ρ false) (ρ true) * (ψ true - ψ false) ^ 2) := by ring
    _ ≤ _ := h2

/-- A two-point graph with a genuine edge is connected. -/
theorem twoPoint_connected (hw : 0 < G.w false true) : G.Connected := by
  have hw' : 0 < G.w true false := by
    rw [G.w_symm true false]
    exact hw
  intro x y
  cases x <;> cases y
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single hw
  · exact Relation.ReflTransGen.single hw'
  · exact Relation.ReflTransGen.refl

/-- **Modified log-Sobolev inequality for the two-point space:** with rates `p, q` as above and
probability vertex measure, `(√p + √q)² · Ent(f) = (p + q + 2√(p q)) · Ent(f) ≤ ℐ(f)` for every
positive `f` (constant `4p = 2 · gap` in the symmetric case). -/
theorem twoPoint_mlsi (hw : 0 < G.w false true) (hprob : ∑ x, G.m x = 1) {f : Bool → ℝ}
    (hf : ∀ x, 0 < f x) :
    (G.w false true / G.m false + G.w false true / G.m true +
      2 * Real.sqrt (G.w false true / G.m false * (G.w false true / G.m true))) * ent G f ≤
      fisher G f := by
  have hp : 0 < G.w false true / G.m false := div_pos hw (G.m_pos false)
  have hq : 0 < G.w false true / G.m true := div_pos hw (G.m_pos true)
  have hK : 0 < (G.w false true / G.m false + G.w false true / G.m true) / 2 +
      Real.sqrt (G.w false true / G.m false * (G.w false true / G.m true)) := by
    have := Real.sqrt_nonneg (G.w false true / G.m false * (G.w false true / G.m true))
    linarith
  have h := mlsi_of_entropicRicci G hK (twoPoint_entropicRicci G hw) (twoPoint_connected G hw)
    hprob hf
  have e : 2 * ((G.w false true / G.m false + G.w false true / G.m true) / 2 +
      Real.sqrt (G.w false true / G.m false * (G.w false true / G.m true))) =
      G.w false true / G.m false + G.w false true / G.m true +
        2 * Real.sqrt (G.w false true / G.m false * (G.w false true / G.m true)) := by ring
  rw [e] at h
  exact h

end TwoPoint

/-! ## Section 5: Reversible Markov kernels: `Ric ≥ K ⟹ SatisfiesMLSI Q π (2 K)` -/

section Kernels

open PNP.JVV86SelfReducibleTreeCore PNP.SpectralIndependenceCore
open PNP.ChenEldanLocalizationMLSICore

variable {α : Type} [Fintype α]

/-- The weighted graph `w(x, y) = π(x) Q(x, y)`, `m = π` of a reversible rational Markov kernel
`Q` with fully supported stationary distribution `π`. Its Laplacian is the generator `Q - I` of
the continuous-time chain with jump kernel `Q`. -/
noncomputable def kernelGraph (Q : α → RatDist α) (π : RatDist α) (hrev : IsReversible Q π)
    (hpos : ∀ x, 0 < π.p x) : WGraph α where
  w := fun x y => (π.p x : ℝ) * ((Q x).p y : ℝ)
  m := fun x => (π.p x : ℝ)
  w_symm := fun x y => by exact_mod_cast hrev x y
  w_nonneg := fun x y =>
    mul_nonneg (by exact_mod_cast π.nonneg x) (by exact_mod_cast (Q x).nonneg y)
  m_pos := fun x => by exact_mod_cast hpos x

/-- The vertex measure of `kernelGraph` is a probability measure. -/
theorem kernelGraph_prob (Q : α → RatDist α) (π : RatDist α) (hrev : IsReversible Q π)
    (hpos : ∀ x, 0 < π.p x) : ∑ x, (kernelGraph Q π hrev hpos).m x = 1 := by
  show ∑ x, (π.p x : ℝ) = 1
  have h := π.sum_one
  exact_mod_cast h

/-- The Bobkov–Tetali modified log-Sobolev Dirichlet form of `ChenEldanLocalizationMLSICore` is
the Fisher information of `kernelGraph`. -/
theorem mlsiDirichletForm_eq_fisher (Q : α → RatDist α) (π : RatDist α)
    (hrev : IsReversible Q π) (hpos : ∀ x, 0 < π.p x) (f : α → ℝ) :
    mlsiDirichletForm Q π f = fisher (kernelGraph Q π hrev hpos) f := by
  unfold mlsiDirichletForm fisher
  rw [integ_gam_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  show (π.p x : ℝ) * ((Q x).p y : ℝ) * (f y - f x) * (Real.log (f y) - Real.log (f x)) =
    (π.p x : ℝ) * ((Q x).p y : ℝ) * ((f y - f x) * (Real.log (f y) - Real.log (f x)))
  ring

/-- The entropy functional `entR` of `ChenEldanLocalizationMLSICore` is the entropy of
`kernelGraph`. -/
theorem entR_eq_ent (Q : α → RatDist α) (π : RatDist α) (hrev : IsReversible Q π)
    (hpos : ∀ x, 0 < π.p x) (f : α → ℝ) : entR π f = ent (kernelGraph Q π hrev hpos) f := rfl

/-- **Erbar–Maas theorem for reversible Markov kernels (fully supported case).** If the
weighted graph of a reversible kernel `Q` with fully supported stationary law `π` is connected
and has entropic Ricci curvature `Ric ≥ κ > 0`, then the modified log-Sobolev inequality
`SatisfiesMLSI Q π (2 κ)` of `ChenEldanLocalizationMLSICore` holds. -/
theorem satisfiesMLSI_of_entropicRicci (Q : α → RatDist α) (π : RatDist α)
    (hrev : IsReversible Q π) (hpos : ∀ x, 0 < π.p x)
    (hconn : (kernelGraph Q π hrev hpos).Connected) {κ : ℝ} (hκ : 0 < κ)
    (hric : EntropicRicciGE (kernelGraph Q π hrev hpos) κ) : SatisfiesMLSI Q π (2 * κ) := by
  intro f hf
  rw [mlsiDirichletForm_eq_fisher Q π hrev hpos, entR_eq_ent Q π hrev hpos]
  exact mlsi_of_entropicRicci _ hκ hric hconn (kernelGraph_prob Q π hrev hpos) hf

/-- The weighted graph of a reversible kernel restricted to the support `{x | π(x) ≠ 0}` of its
stationary distribution (no full-support assumption). -/
noncomputable def supportGraph (Q : α → RatDist α) (π : RatDist α) (hrev : IsReversible Q π) :
    WGraph {x : α // π.p x ≠ 0} where
  w := fun x y => (π.p x.1 : ℝ) * ((Q x.1).p y.1 : ℝ)
  m := fun x => (π.p x.1 : ℝ)
  w_symm := fun x y => by exact_mod_cast hrev x.1 y.1
  w_nonneg := fun x y =>
    mul_nonneg (by exact_mod_cast π.nonneg x.1) (by exact_mod_cast (Q x.1).nonneg y.1)
  m_pos := fun x => by
    have h2 : (0 : ℚ) < π.p x.1 := lt_of_le_of_ne (π.nonneg x.1) (Ne.symm x.2)
    exact_mod_cast h2

private theorem sum_support (π : RatDist α) (F : α → ℝ) (h : ∀ x, π.p x = 0 → F x = 0) :
    ∑ x, F x = ∑ x : {x : α // π.p x ≠ 0}, F x.1 := by
  have h1 : ∑ x ∈ Finset.univ.filter (fun x => π.p x ≠ 0), F x = ∑ x, F x :=
    Finset.sum_filter_of_ne fun x _ hx hp => hx (h x hp)
  rw [← h1]
  exact Finset.sum_subtype _ (fun x => by simp) F

private theorem expectR_eq_integ (Q : α → RatDist α) (π : RatDist α) (hrev : IsReversible Q π)
    (g : α → ℝ) : expectR π g = (supportGraph Q π hrev).integ (fun x => g x.1) := by
  unfold expectR
  exact sum_support π (fun x => (π.p x : ℝ) * g x) (fun x hx => by rw [hx]; simp)

/-- The entropy `entR π f` only depends on `f` restricted to the support of `π`. -/
theorem entR_eq_ent_support (Q : α → RatDist α) (π : RatDist α) (hrev : IsReversible Q π)
    (f : α → ℝ) : entR π f = ent (supportGraph Q π hrev) (fun x => f x.1) := by
  unfold entR ent
  rw [expectR_eq_integ Q π hrev, expectR_eq_integ Q π hrev]

/-- The modified log-Sobolev Dirichlet form only depends on `f` restricted to the support of
`π` and equals the Fisher information of `supportGraph`. -/
theorem mlsiDirichletForm_eq_fisher_support (Q : α → RatDist α) (π : RatDist α)
    (hrev : IsReversible Q π) (f : α → ℝ) :
    mlsiDirichletForm Q π f = fisher (supportGraph Q π hrev) (fun x => f x.1) := by
  unfold mlsiDirichletForm fisher
  rw [integ_gam_eq_sum]
  congr 1
  rw [sum_support π (fun x => ∑ y, (π.p x : ℝ) * ((Q x).p y : ℝ) * (f y - f x) *
    (Real.log (f y) - Real.log (f x))) (fun x hx => by
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [hx]
      simp)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_support π (fun y => (π.p x.1 : ℝ) * ((Q x.1).p y : ℝ) * (f y - f x.1) *
    (Real.log (f y) - Real.log (f x.1))) (fun y hy => by
      have h1 : (π.p x.1 : ℝ) * ((Q x.1).p y : ℝ) = 0 := by
        have h2 := hrev x.1 y
        rw [hy, zero_mul] at h2
        exact_mod_cast h2
      rw [h1]
      simp)]
  refine Finset.sum_congr rfl fun y _ => ?_
  show (π.p x.1 : ℝ) * ((Q x.1).p y.1 : ℝ) * (f y.1 - f x.1) *
      (Real.log (f y.1) - Real.log (f x.1)) =
    (π.p x.1 : ℝ) * ((Q x.1).p y.1 : ℝ) *
      ((f y.1 - f x.1) * (Real.log (f y.1) - Real.log (f x.1)))
  ring

/-- **Erbar–Maas theorem for reversible Markov kernels (general support).** If the weighted
graph of a reversible kernel `Q` on the support of its stationary law `π` is connected and has
entropic Ricci curvature `Ric ≥ κ > 0`, then `SatisfiesMLSI Q π (2 κ)` holds. This form applies
verbatim to basis-exchange walks whose stationary law is supported on the bases of a matroid. -/
theorem satisfiesMLSI_of_entropicRicci_support (Q : α → RatDist α) (π : RatDist α)
    (hrev : IsReversible Q π) (hconn : (supportGraph Q π hrev).Connected) {κ : ℝ} (hκ : 0 < κ)
    (hric : EntropicRicciGE (supportGraph Q π hrev) κ) : SatisfiesMLSI Q π (2 * κ) := by
  intro f hf
  rw [mlsiDirichletForm_eq_fisher_support Q π hrev, entR_eq_ent_support Q π hrev]
  have hprob : ∑ x, (supportGraph Q π hrev).m x = 1 := by
    have h1 := sum_support π (fun x => (π.p x : ℝ)) (fun x hx => by rw [hx]; simp)
    have h2 : ∑ x, (π.p x : ℝ) = 1 := by
      have h := π.sum_one
      exact_mod_cast h
    rw [h2] at h1
    exact h1.symm
  exact mlsi_of_entropicRicci _ hκ hric hconn hprob (fun x => hf x.1)

/-- Distribution on `Bool` with `P(true) = t`. -/
def boolDist (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : RatDist Bool where
  p := fun b => if b then t else 1 - t
  nonneg := fun b => by
    cases b <;> simp <;> linarith
  sum_one := by
    simp

/-- Two-state Markov kernel: from `false` jump to `true` with probability `p`, from `true` jump
to `false` with probability `q`. -/
def twoPointKernel (p q : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Bool → RatDist Bool :=
  fun b => if b then boolDist (1 - q) (by linarith) (by linarith) else boolDist p hp0 hp1

/-- Stationary distribution `(q, p) / (p + q)` of the two-state kernel. -/
def twoPointStationary (p q : ℚ) (hp : 0 < p) (hq : 0 < q) : RatDist Bool :=
  boolDist (p / (p + q)) (by positivity) (by
    rw [div_le_one (by positivity)]
    linarith)

/-- The two-state kernel is reversible with respect to `(q, p) / (p + q)`. -/
theorem twoPointKernel_reversible (p q : ℚ) (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q)
    (hq1 : q ≤ 1) :
    IsReversible (twoPointKernel p q hp.le hp1 hq.le hq1) (twoPointStationary p q hp hq) := by
  have hpq : p + q ≠ 0 := by positivity
  intro x y
  cases x <;> cases y <;> simp [twoPointKernel, twoPointStationary, boolDist] <;> field_simp <;>
    ring

/-- **Modified log-Sobolev inequality for the two-state chain, in the vocabulary of
`ChenEldanLocalizationMLSICore`:** `SatisfiesMLSI Q π (p + q + 2√(p q))`, i.e. the constant
`(√p + √q)²` obtained from the Erbar–Maas curvature bound `Ric ≥ (p + q)/2 + √(p q)`. -/
theorem twoPointKernel_mlsi (p q : ℚ) (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1) :
    SatisfiesMLSI (twoPointKernel p q hp.le hp1 hq.le hq1) (twoPointStationary p q hp hq)
      ((p : ℝ) + (q : ℝ) + 2 * Real.sqrt ((p : ℝ) * (q : ℝ))) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpq : (p : ℝ) + (q : ℝ) ≠ 0 := by positivity
  have hrev := twoPointKernel_reversible p q hp hp1 hq hq1
  have hpos : ∀ x, 0 < (twoPointStationary p q hp hq).p x := by
    have hpqQ : (0 : ℚ) < p + q := by positivity
    intro x
    cases x
    · show 0 < (if false = true then p / (p + q) else 1 - p / (p + q))
      simp only [Bool.false_eq_true, ite_false]
      have e : 1 - p / (p + q) = q / (p + q) := by
        field_simp
        ring
      rw [e]
      positivity
    · show 0 < (if true = true then p / (p + q) else 1 - p / (p + q))
      simp only [ite_true]
      positivity
  have hwv : (kernelGraph _ _ hrev hpos).w false true = (q : ℝ) / ((p : ℝ) + (q : ℝ)) * (p : ℝ) := by
    show (((twoPointStationary p q hp hq).p false : ℚ) : ℝ) *
      ((((twoPointKernel p q hp.le hp1 hq.le hq1) false).p true : ℚ) : ℝ) = _
    simp only [twoPointKernel, twoPointStationary, boolDist, Bool.false_eq_true, ite_false, ite_true]
    push_cast
    field_simp
    ring
  have hmf : (kernelGraph _ _ hrev hpos).m false = (q : ℝ) / ((p : ℝ) + (q : ℝ)) := by
    show (((twoPointStationary p q hp hq).p false : ℚ) : ℝ) = _
    simp only [twoPointStationary, boolDist, Bool.false_eq_true, ite_false]
    push_cast
    field_simp
    ring
  have hmt : (kernelGraph _ _ hrev hpos).m true = (p : ℝ) / ((p : ℝ) + (q : ℝ)) := by
    show (((twoPointStationary p q hp hq).p true : ℚ) : ℝ) = _
    simp only [twoPointStationary, boolDist, ite_true]
    push_cast
    rfl
  have hw : 0 < (kernelGraph _ _ hrev hpos).w false true := by
    rw [hwv]
    positivity
  intro f hf
  rw [mlsiDirichletForm_eq_fisher _ _ hrev hpos, entR_eq_ent _ _ hrev hpos]
  have h := twoPoint_mlsi (kernelGraph _ _ hrev hpos) hw (kernelGraph_prob _ _ hrev hpos) hf
  have e1 : (kernelGraph _ _ hrev hpos).w false true / (kernelGraph _ _ hrev hpos).m false =
      (p : ℝ) := by
    rw [hwv, hmf]
    field_simp
  have e2 : (kernelGraph _ _ hrev hpos).w false true / (kernelGraph _ _ hrev hpos).m true =
      (q : ℝ) := by
    rw [hwv, hmt]
    field_simp
  rw [e1, e2] at h
  exact h

/-- **Symmetric two-state chain (`p = q = 1/2`): `SatisfiesMLSI Q π 2`,** the sharp constant
`4p = 2 · gap`. -/
theorem twoPointKernel_half_mlsi :
    SatisfiesMLSI (twoPointKernel (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) (twoPointStationary (1 / 2) (1 / 2) (by norm_num) (by norm_num)) 2 := by
  have h := twoPointKernel_mlsi (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have e : (((1 / 2 : ℚ) : ℝ)) + (((1 / 2 : ℚ) : ℝ)) +
      2 * Real.sqrt ((((1 / 2 : ℚ) : ℝ)) * (((1 / 2 : ℚ) : ℝ))) = 2 := by
    have h1 : (((1 / 2 : ℚ) : ℝ)) = 1 / 2 := by norm_num
    rw [h1, Real.sqrt_mul_self (by norm_num)]
    norm_num
  rw [e] at h
  exact h

end Kernels

/-! ## Section 6: The Benamou–Brenier transport metric `entropicW2` and the HWI inequality -/

/-- The Erbar–Maas action of a positive density is nonnegative. -/
theorem emAction_nonneg (G : WGraph V) {ρ : V → ℝ} (ψ : V → ℝ) (hρ : ∀ x, 0 < ρ x) :
    0 ≤ emAction G ρ ψ := by
  unfold emAction
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
  exact mul_nonneg (G.w_nonneg x y)
    (mul_nonneg (logMean_pos (hρ x) (hρ y)).le (sq_nonneg _))

/-- Admissible curves for the discrete Benamou–Brenier problem: a positive curve of densities
`ρ_t` and potentials `ψ_t`, `t ∈ [0, 1]`, joining `ρ₀` to `ρ₁` and solving the discrete continuity
equation `∂_t ρ_t + ∇·(ρ̂_t ∇ψ_t) = 0` with logarithmic-mean mobility `ρ̂`. -/
structure IsEMCurve (G : WGraph V) (ρ₀ ρ₁ : V → ℝ) (ρ ψ : ℝ → V → ℝ) : Prop where
  -- The curve starts at `ρ₀`.
  start : ρ 0 = ρ₀
  -- The curve ends at `ρ₁`.
  finish : ρ 1 = ρ₁
  -- Densities stay strictly positive along the curve.
  pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, 0 < ρ t x
  -- Discrete continuity equation with logarithmic-mean mobility.
  conteq : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ρ
    (fun x => -(∑ y, G.w x y * (logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x))) / G.m x) t
  -- The action is continuous in time, so its time integral is meaningful.
  action_cont : ContinuousOn (fun t => emAction G (ρ t) (ψ t)) (Set.Icc 0 1)

/-- Squared Erbar–Maas transport distance (discrete Benamou–Brenier formula):
`𝒲(ρ₀, ρ₁)² = inf ∫₀¹ 𝒜(ρ_t, ψ_t) dt` over admissible curves. -/
noncomputable def entropicW2Sq (G : WGraph V) (ρ₀ ρ₁ : V → ℝ) : ℝ :=
  sInf {a : ℝ | ∃ ρ ψ : ℝ → V → ℝ, IsEMCurve G ρ₀ ρ₁ ρ ψ ∧
    a = ∫ t in (0 : ℝ)..1, emAction G (ρ t) (ψ t)}

/-- The Erbar–Maas logarithmic-mean transport metric `𝒲(ρ₀, ρ₁)`. -/
noncomputable def entropicW2 (G : WGraph V) (ρ₀ ρ₁ : V → ℝ) : ℝ :=
  Real.sqrt (entropicW2Sq G ρ₀ ρ₁)

/-- The action integral of any admissible curve is nonnegative. -/
theorem IsEMCurve.integral_nonneg {G : WGraph V} {ρ₀ ρ₁ : V → ℝ} {ρ ψ : ℝ → V → ℝ}
    (hc : IsEMCurve G ρ₀ ρ₁ ρ ψ) : 0 ≤ ∫ t in (0 : ℝ)..1, emAction G (ρ t) (ψ t) :=
  intervalIntegral.integral_nonneg (by norm_num)
    (fun t ht => emAction_nonneg G (ψ t) (hc.pos t ht))

/-- `𝒲² ≥ 0`. -/
theorem entropicW2Sq_nonneg (G : WGraph V) (ρ₀ ρ₁ : V → ℝ) : 0 ≤ entropicW2Sq G ρ₀ ρ₁ := by
  refine Real.sInf_nonneg ?_
  rintro a ⟨ρ, ψ, hc, rfl⟩
  exact hc.integral_nonneg

/-- Every admissible curve bounds the squared transport distance from above. -/
theorem entropicW2Sq_le {G : WGraph V} {ρ₀ ρ₁ : V → ℝ} {ρ ψ : ℝ → V → ℝ}
    (hc : IsEMCurve G ρ₀ ρ₁ ρ ψ) :
    entropicW2Sq G ρ₀ ρ₁ ≤ ∫ t in (0 : ℝ)..1, emAction G (ρ t) (ψ t) := by
  refine csInf_le ⟨0, ?_⟩ ⟨ρ, ψ, hc, rfl⟩
  rintro a ⟨ρ', ψ', hc', rfl⟩
  exact hc'.integral_nonneg

/-- `𝒲(ρ, ρ) = 0` for every positive density (constant curve). -/
theorem entropicW2Sq_self (G : WGraph V) {ρ : V → ℝ} (hρ : ∀ x, 0 < ρ x) :
    entropicW2Sq G ρ ρ = 0 := by
  have hc : IsEMCurve G ρ ρ (fun _ => ρ) (fun _ _ => 0) := by
    refine ⟨rfl, rfl, fun _ _ => hρ, fun t _ => ?_, ?_⟩
    · have h0 : (fun x => -(∑ y, G.w x y * (logMean (ρ x) (ρ y) * ((0 : ℝ) - 0))) / G.m x) =
          fun _ => (0 : ℝ) := by
        funext x
        simp
      rw [h0]
      exact hasDerivAt_const t ρ
    · have h0 : (fun _ : ℝ => emAction G ρ (fun _ => (0 : ℝ))) = fun _ => (0 : ℝ) := by
        funext t
        simp [emAction]
      rw [h0]
      exact continuousOn_const
  have h1 := entropicW2Sq_le hc
  have h2 : (∫ _ in (0 : ℝ)..1, emAction G ρ (fun _ => (0 : ℝ))) = 0 := by
    have h0 : emAction G ρ (fun _ => (0 : ℝ)) = 0 := by simp [emAction]
    rw [h0]
    simp
  rw [h2] at h1
  exact le_antisymm h1 (entropicW2Sq_nonneg G ρ ρ)

/-- The action of the potential `-T log u` is `T² ℐ(u)`. -/
theorem emAction_neg_mul_log (G : WGraph V) {u : V → ℝ} (hu : ∀ x, 0 < u x) (T : ℝ) :
    emAction G u (fun x => -T * Real.log (u x)) = T ^ 2 * fisher G u := by
  rw [fisher_eq_emAction G hu]
  unfold emAction
  rw [← mul_assoc, mul_comm (T ^ 2) (1 / 2 : ℝ), mul_assoc]
  refine congrArg (fun s => (1 / 2 : ℝ) * s) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- **The heat flow has finite action, controlled by entropy dissipation:**
`𝒲(ρ, P_T ρ)² ≤ T (ℋ(ρ) - ℋ(P_T ρ))`. The time-rescaled heat flow with potential
`-T log ρ_t` solves the continuity equation (the heat flow is the gradient flow of the entropy),
and its action integral is computed by the de Bruijn identity. -/
theorem entropicW2Sq_heat_le (G : WGraph V) {ρ : V → ℝ} (hρ : ∀ x, 0 < ρ x) {T : ℝ}
    (hT : 0 ≤ T) :
    entropicW2Sq G ρ (G.heat T ρ) ≤ T * (relEnt G ρ - relEnt G (G.heat T ρ)) := by
  have hTt : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ T * t := fun t ht => mul_nonneg hT ht.1
  have hact : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      emAction G (G.heat (T * t) ρ) (fun x => -T * Real.log (G.heat (T * t) ρ x)) =
        T ^ 2 * fisher G (G.heat (T * t) ρ) := fun t ht =>
    emAction_neg_mul_log G (G.heat_pos (hTt t ht) hρ) T
  have hFd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun r => fisher G (G.heat (T * r) ρ))
      (fisherDeriv G (G.heat (T * t) ρ) * (T * 1)) t := fun t ht =>
    (hasDerivAt_fisher_heat G hρ (hTt t ht)).comp t ((hasDerivAt_id' t).const_mul T)
  have hcontF : ContinuousOn (fun t => T ^ 2 * fisher G (G.heat (T * t) ρ)) (Set.Icc 0 1) :=
    fun t ht => ((hFd t ht).continuousAt.const_mul _).continuousWithinAt
  have hc : IsEMCurve G ρ (G.heat T ρ) (fun t => G.heat (T * t) ρ)
      (fun t x => -T * Real.log (G.heat (T * t) ρ x)) := by
    refine ⟨?_, ?_, fun t ht => G.heat_pos (hTt t ht) hρ, fun t ht => ?_, ?_⟩
    · simp only [mul_zero, G.heat_zero_apply]
    · simp only [mul_one]
    · have h := (G.hasDerivAt_heat_apply ρ (T * t)).scomp t ((hasDerivAt_id' t).const_mul T)
      refine h.congr_deriv ?_
      funext x
      have hu := G.heat_pos (hTt t ht) hρ
      have key : ∑ y, G.w x y * (logMean (G.heat (T * t) ρ x) (G.heat (T * t) ρ y) *
          (-T * Real.log (G.heat (T * t) ρ y) - -T * Real.log (G.heat (T * t) ρ x))) =
          -T * ∑ y, G.w x y * (G.heat (T * t) ρ y - G.heat (T * t) ρ x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have h1 := logMean_mul_log_sub' (hu x) (hu y)
        linear_combination (-T * G.w x y) * h1
      rw [key]
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      unfold WGraph.lap
      ring
    · exact hcontF.congr hact
  have h1 := entropicW2Sq_le hc
  have h2 : ∫ t in (0 : ℝ)..1, emAction G (G.heat (T * t) ρ)
      (fun x => -T * Real.log (G.heat (T * t) ρ x)) =
      ∫ t in (0 : ℝ)..1, T ^ 2 * fisher G (G.heat (T * t) ρ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact hact t ht
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun r => -(T * relEnt G (G.heat (T * r) ρ)))
      (T ^ 2 * fisher G (G.heat (T * t) ρ)) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have h := ((hasDerivAt_relEnt_heat G hρ (hTt t ht)).comp t
      ((hasDerivAt_id' t).const_mul T)).const_mul T
    refine h.neg.congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun t => T ^ 2 * fisher G (G.heat (T * t) ρ))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hcontF
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [h2, h3] at h1
  simp only [mul_one, mul_zero, G.heat_zero_apply] at h1
  linarith

/-- **HWI inequality with constant `K`** (Otto–Villani; Erbar–Maas '12 in the discrete setting):
`ℋ(ρ) ≤ 𝒲(ρ, 1) √ℐ(ρ) - (K/2) 𝒲(ρ, 1)²` for every positive probability density. -/
def SatisfiesHWI (G : WGraph V) (K : ℝ) : Prop :=
  ∀ ρ : V → ℝ, (∀ x, 0 < ρ x) → G.integ ρ = 1 →
    relEnt G ρ ≤ entropicW2 G ρ (fun _ => 1) * Real.sqrt (fisher G ρ) -
      K / 2 * entropicW2 G ρ (fun _ => 1) ^ 2

/-- **HWI implies the modified log-Sobolev inequality** (Erbar–Maas '12, by Young's inequality):
`HWI(K)` with `K > 0` gives `2K ℋ(ρ) ≤ ℐ(ρ)`. -/
theorem hwi_implies_mlsi (G : WGraph V) {K : ℝ} (hK : 0 < K) (h : SatisfiesHWI G K)
    {ρ : V → ℝ} (hρ : ∀ x, 0 < ρ x) (hmass : G.integ ρ = 1) :
    2 * K * relEnt G ρ ≤ fisher G ρ := by
  have h1 := h ρ hρ hmass
  have hs : Real.sqrt (fisher G ρ) ^ 2 = fisher G ρ := Real.sq_sqrt (fisher_nonneg G hρ)
  have h2K : (0 : ℝ) ≤ 2 * K := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 h2K
  have h3 := sq_nonneg (K * entropicW2 G ρ (fun _ => 1) - Real.sqrt (fisher G ρ))
  nlinarith

/-- Equilibrium has zero relative entropy: `ℋ(1) = 0`. -/
theorem relEnt_one (G : WGraph V) : relEnt G (fun _ => 1) = 0 := by
  simp [relEnt, WGraph.integ, Real.log_one]

/-- **Gibbs' inequality:** for any probability vertex measure (`∑ m = 1`) and positive probability
density `ρ` (`∫ ρ dm = 1`), the relative entropy `ℋ(ρ)` is nonnegative. -/
theorem relEnt_nonneg (G : WGraph V) (hprob : ∑ x, G.m x = 1) {ρ : V → ℝ} (hρ : ∀ x, 0 < ρ x)
    (hmass : G.integ ρ = 1) : 0 ≤ relEnt G ρ := by
  have hpoint : ∀ x, ρ x - 1 ≤ ρ x * Real.log (ρ x) := by
    intro x
    have hx := hρ x
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hx.le
    have hinv : ρ x * ((ρ x)⁻¹ - 1) = 1 - ρ x := by
      have hne := hx.ne'
      field_simp
    rw [hinv] at hmul
    linarith
  have hsum : G.integ (fun x => ρ x - 1) ≤ relEnt G ρ := G.integ_mono hpoint
  have h0 : G.integ (fun x => ρ x - 1) = 0 := by
    rw [G.integ_sub, hmass, integ_one G hprob, sub_self]
  linarith

/-- **Time derivative of relative entropy along any admissible Benamou–Brenier curve:**
along `(ρ_t, ψ_t)` solving `∂_t ρ_t + ∇·(ρ̂_t ∇ψ_t) = 0`,
`d/dt ℋ(ρ_t) = (1/2) ∑_{x, y} w(x, y) θ(ρ_t(x), ρ_t(y)) (log ρ_t(y) - log ρ_t(x)) (ψ_t(y) - ψ_t(x))`. -/
theorem IsEMCurve.hasDerivAt_relEnt {G : WGraph V} {ρ₀ ρ₁ : V → ℝ} {ρ ψ : ℝ → V → ℝ}
    (hc : IsEMCurve G ρ₀ ρ₁ ρ ψ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => relEnt G (ρ s))
      ((1 / 2 : ℝ) * ∑ x, ∑ y, G.w x y * logMean (ρ t x) (ρ t y) *
        (Real.log (ρ t y) - Real.log (ρ t x)) * (ψ t y - ψ t x)) t := by
  have hpos := hc.pos t ht
  have hu := hc.conteq t ht
  have hd : HasDerivAt (fun s => fun x => ρ s x * Real.log (ρ s x))
      (fun x =>
        (-(∑ y, G.w x y * (logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x))) / G.m x) *
          Real.log (ρ t x) +
        ρ t x * ((-(∑ y, G.w x y * (logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x))) / G.m x) /
          ρ t x)) t := by
    rw [hasDerivAt_pi]
    intro x
    have hx := (hasDerivAt_pi.1 hu) x
    exact hx.mul (hx.log (hpos x).ne')
  refine (hasDerivAt_integ G hd).congr_deriv ?_
  unfold WGraph.integ
  have hsimp : ∑ x, G.m x *
      ((-(∑ y, G.w x y * (logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x))) / G.m x) *
        Real.log (ρ t x) +
       ρ t x * ((-(∑ y, G.w x y * (logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x))) / G.m x) /
        ρ t x)) =
      -(∑ x, ∑ y, G.w x y * logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x) * Real.log (ρ t x)) -
      (∑ x, ∑ y, G.w x y * logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x)) := by
    have hterm : ∀ x, G.m x *
        ((-(∑ y, G.w x y * (logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x))) / G.m x) *
          Real.log (ρ t x) +
         ρ t x * ((-(∑ y, G.w x y * (logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x))) / G.m x) /
          ρ t x)) =
        -(∑ y, G.w x y * logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x) * Real.log (ρ t x)) -
        (∑ y, G.w x y * logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x)) := by
      intro x
      have hm := (G.m_pos x).ne'
      have hx := (hpos x).ne'
      have h1 : G.m x * ((-(∑ y, G.w x y * (logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x))) / G.m x) *
            Real.log (ρ t x) +
          ρ t x * ((-(∑ y, G.w x y * (logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x))) / G.m x) /
            ρ t x)) =
          -(∑ y, G.w x y * (logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x))) * Real.log (ρ t x) -
          (∑ y, G.w x y * (logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x))) := by
        field_simp
        ring
      rw [h1, neg_mul, Finset.sum_mul]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun y _ => by ring
      · refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hsimp]
  have hanti : ∑ x, ∑ y, G.w x y * logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x) = 0 := by
    have hswap : ∑ x, ∑ y, G.w x y * logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x) =
        -(∑ x, ∑ y, G.w x y * logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [G.w_symm y x, logMean_comm (ρ t y) (ρ t x)]
      ring
    linarith
  have hsymm :
      -(∑ x, ∑ y, G.w x y * logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x) * Real.log (ρ t x)) =
      (1 / 2 : ℝ) * ∑ x, ∑ y, G.w x y * logMean (ρ t x) (ρ t y) *
        (Real.log (ρ t y) - Real.log (ρ t x)) * (ψ t y - ψ t x) := by
    have hswap :
        ∑ x, ∑ y, G.w x y * logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x) * Real.log (ρ t x) =
        -(∑ x, ∑ y, G.w x y * logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x) * Real.log (ρ t y)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [G.w_symm y x, logMean_comm (ρ t y) (ρ t x)]
      ring
    have hadd :
        ∑ x, ∑ y, G.w x y * logMean (ρ t x) (ρ t y) * (Real.log (ρ t y) - Real.log (ρ t x)) *
          (ψ t y - ψ t x) =
        (∑ x, ∑ y, G.w x y * logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x) * Real.log (ρ t y)) -
        (∑ x, ∑ y, G.w x y * logMean (ρ t x) (ρ t y) * (ψ t y - ψ t x) * Real.log (ρ t x)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    linarith
  linarith

/-- **Cauchy–Schwarz slope bound along any admissible curve:** the entropy derivative is bounded
in magnitude by `√ℐ(ρ_t) · √𝒜(ρ_t, ψ_t)`. -/
theorem IsEMCurve.abs_deriv_relEnt_le {G : WGraph V} {ρ₀ ρ₁ : V → ℝ} {ρ ψ : ℝ → V → ℝ}
    (hc : IsEMCurve G ρ₀ ρ₁ ρ ψ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |(1 / 2 : ℝ) * ∑ x, ∑ y, G.w x y * logMean (ρ t x) (ρ t y) *
        (Real.log (ρ t y) - Real.log (ρ t x)) * (ψ t y - ψ t x)| ≤
      Real.sqrt (fisher G (ρ t)) * Real.sqrt (emAction G (ρ t) (ψ t)) := by
  have hpos := hc.pos t ht
  let a : V × V → ℝ := fun p =>
    Real.sqrt (G.w p.1 p.2 * logMean (ρ t p.1) (ρ t p.2)) * (Real.log (ρ t p.2) - Real.log (ρ t p.1))
  let b : V × V → ℝ := fun p =>
    Real.sqrt (G.w p.1 p.2 * logMean (ρ t p.1) (ρ t p.2)) * (ψ t p.2 - ψ t p.1)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V)) a b
  have hwl : ∀ x y, 0 ≤ G.w x y * logMean (ρ t x) (ρ t y) := fun x y =>
    mul_nonneg (G.w_nonneg x y) (logMean_pos (hpos x) (hpos y)).le
  have hab : ∑ p : V × V, a p * b p =
      ∑ x, ∑ y, G.w x y * logMean (ρ t x) (ρ t y) *
        (Real.log (ρ t y) - Real.log (ρ t x)) * (ψ t y - ψ t x) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    dsimp only [a, b]
    have hsq : Real.sqrt (G.w x y * logMean (ρ t x) (ρ t y)) *
        Real.sqrt (G.w x y * logMean (ρ t x) (ρ t y)) = G.w x y * logMean (ρ t x) (ρ t y) :=
      Real.mul_self_sqrt (hwl x y)
    calc
      Real.sqrt (G.w x y * logMean (ρ t x) (ρ t y)) * (Real.log (ρ t y) - Real.log (ρ t x)) *
          (Real.sqrt (G.w x y * logMean (ρ t x) (ρ t y)) * (ψ t y - ψ t x))
        = (Real.sqrt (G.w x y * logMean (ρ t x) (ρ t y)) *
            Real.sqrt (G.w x y * logMean (ρ t x) (ρ t y))) *
            (Real.log (ρ t y) - Real.log (ρ t x)) * (ψ t y - ψ t x) := by ring
      _ = G.w x y * logMean (ρ t x) (ρ t y) * (Real.log (ρ t y) - Real.log (ρ t x)) *
            (ψ t y - ψ t x) := by rw [hsq]
  have ha2 : ∑ p : V × V, a p ^ 2 = 2 * fisher G (ρ t) := by
    rw [fisher_eq_emAction G hpos]
    unfold emAction
    rw [Fintype.sum_prod_type, ← mul_assoc]
    norm_num
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    dsimp only [a]
    rw [mul_pow, Real.sq_sqrt (hwl x y)]
    ring
  have hb2 : ∑ p : V × V, b p ^ 2 = 2 * emAction G (ρ t) (ψ t) := by
    unfold emAction
    rw [Fintype.sum_prod_type, ← mul_assoc]
    norm_num
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt (hwl x y)]
    ring
  rw [hab, ha2, hb2] at hcs
  have hsq : ((1 / 2 : ℝ) * ∑ x, ∑ y, G.w x y * logMean (ρ t x) (ρ t y) *
      (Real.log (ρ t y) - Real.log (ρ t x)) * (ψ t y - ψ t x)) ^ 2 ≤
      (Real.sqrt (fisher G (ρ t)) * Real.sqrt (emAction G (ρ t) (ψ t))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (fisher_nonneg G hpos),
      Real.sq_sqrt (emAction_nonneg G (ψ t) hpos)]
    linarith
  have hrhs_nn : 0 ≤ Real.sqrt (fisher G (ρ t)) * Real.sqrt (emAction G (ρ t) (ψ t)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact abs_le_of_sq_le_sq hsq hrhs_nn

/-- **Displacement `K`-convexity of relative entropy along `entropicW2` geodesics to equilibrium:**
for every positive probability density `ρ₀`, there exists an admissible Benamou–Brenier geodesic
`(ρ, ψ)` from `ρ₀` to `1` with initial kinetic energy `𝒜(ρ₀, ψ₀) = 𝒲(ρ₀, 1)²` along which
`ℋ(ρ_t) ≤ (1 - t) ℋ(ρ₀) + t ℋ(1) - (K/2) t(1 - t) 𝒲(ρ₀, 1)²` for all `t ∈ [0, 1]`. -/
def IsGeodesicConvex (G : WGraph V) (K : ℝ) : Prop :=
  ∀ ρ₀ : V → ℝ, (∀ x, 0 < ρ₀ x) → G.integ ρ₀ = 1 →
    ∃ ρ ψ : ℝ → V → ℝ, IsEMCurve G ρ₀ (fun _ => 1) ρ ψ ∧
      emAction G (ρ 0) (ψ 0) = entropicW2Sq G ρ₀ (fun _ => 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        relEnt G (ρ t) ≤ (1 - t) * relEnt G ρ₀ + t * relEnt G (fun _ => 1) -
          (K / 2) * t * (1 - t) * entropicW2Sq G ρ₀ (fun _ => 1)

/-- **Geodesic `K`-convexity implies the HWI inequality** (Erbar–Maas '12 / Otto–Villani):
differentiating `ℋ(ρ_t) ≤ (1 - t) ℋ(ρ₀) - (K/2) t(1 - t) 𝒲(ρ₀, 1)²` from the right at `t = 0`
and bounding `|d/dt ℋ(ρ_t)|_{t=0}` by `√ℐ(ρ₀) · 𝒲(ρ₀, 1)` via Cauchy–Schwarz yields
`ℋ(ρ₀) ≤ 𝒲(ρ₀, 1) √ℐ(ρ₀) - (K/2) 𝒲(ρ₀, 1)²`. -/
theorem hwi_of_geodesicConvex (G : WGraph V) {K : ℝ} (hconv : IsGeodesicConvex G K) :
    SatisfiesHWI G K := by
  intro ρ₀ hρ₀ hmass
  obtain ⟨ρ, ψ, hc, hspeed, hgeod⟩ := hconv ρ₀ hρ₀ hmass
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, by norm_num⟩
  set dH0 : ℝ := (1 / 2 : ℝ) * ∑ x, ∑ y, G.w x y * logMean (ρ 0 x) (ρ 0 y) *
    (Real.log (ρ 0 y) - Real.log (ρ 0 x)) * (ψ 0 y - ψ 0 x)
  have hd : HasDerivAt (fun s => relEnt G (ρ s)) dH0 0 := hc.hasDerivAt_relEnt h0mem
  have habs := hc.abs_deriv_relEnt_le h0mem
  have hge_dH0 : -(entropicW2 G ρ₀ (fun _ => 1) * Real.sqrt (fisher G ρ₀)) ≤ dH0 := by
    have h1 := (abs_le.1 habs).1
    rw [hspeed, hc.start] at h1
    unfold entropicW2
    dsimp only [dH0]
    rw [hc.start]
    linarith
  -- Right-derivative comparison: `dH0 ≤ -ℋ(ρ₀) - (K / 2) 𝒲(ρ₀, 1)²`.
  have hle_dH0 : dH0 ≤ -relEnt G ρ₀ - (K / 2) * entropicW2Sq G ρ₀ (fun _ => 1) := by
    by_contra hgt
    push Not at hgt
    set ε : ℝ := (dH0 - (-relEnt G ρ₀ - (K / 2) * entropicW2Sq G ρ₀ (fun _ => 1))) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have htend := hd.tendsto_slope_zero_right
    rw [Metric.tendsto_nhds] at htend
    have hev := htend ε hε
    rw [Filter.eventually_iff_exists_mem] at hev
    obtain ⟨U, hU, hUbound⟩ := hev
    obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhdsWithin_iff.1 hU
    -- Also keep `t` small enough that `|(K / 2) * W² * t| < ε / 2` and `t ≤ 1`.
    set M : ℝ := |K / 2 * entropicW2Sq G ρ₀ (fun _ => 1)| + 1
    have hMpos : 0 < M := by positivity
    set t : ℝ := min (min (δ / 2) (1 / 2)) (ε / (2 * M))
    have ht_pos : 0 < t := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
    have ht_lt_δ : t < δ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
    have ht_le1 : t ≤ 1 := le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
    have ht_mem : t ∈ U := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact ht_lt_δ, ht_pos⟩
    have hdist := hUbound t ht_mem
    rw [Real.dist_eq, abs_lt] at hdist
    have hslope_gt : dH0 - ε < t⁻¹ * (relEnt G (ρ t) - relEnt G (ρ 0)) := by
      have h1 := hdist.1
      simp only [smul_eq_mul, zero_add] at h1
      linarith
    have hsec : relEnt G (ρ t) - relEnt G (ρ 0) ≤
        t * (-relEnt G ρ₀ - (K / 2) * (1 - t) * entropicW2Sq G ρ₀ (fun _ => 1)) := by
      have hg := hgeod t ⟨ht_pos.le, ht_le1⟩
      rw [relEnt_one, mul_zero, add_zero] at hg
      rw [hc.start]
      linarith
    have hslope_le : t⁻¹ * (relEnt G (ρ t) - relEnt G (ρ 0)) ≤
        -relEnt G ρ₀ - (K / 2) * (1 - t) * entropicW2Sq G ρ₀ (fun _ => 1) := by
      have h1 := mul_le_mul_of_nonneg_left hsec (inv_pos.2 ht_pos).le
      rwa [inv_mul_cancel_left₀ ht_pos.ne'] at h1
    have htM : t * |K / 2 * entropicW2Sq G ρ₀ (fun _ => 1)| ≤ ε / 2 := by
      have ht_le_e : t ≤ ε / (2 * M) := min_le_right _ _
      have h1 : t * M ≤ ε / 2 := by
        calc
          t * M ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_right ht_le_e hMpos.le
          _ = ε / 2 := by field_simp
      have h2 : |K / 2 * entropicW2Sq G ρ₀ (fun _ => 1)| ≤ M := by
        dsimp only [M]; linarith
      nlinarith
    have hrem : (K / 2) * t * entropicW2Sq G ρ₀ (fun _ => 1) ≤ ε / 2 := by
      have h1 : (K / 2) * t * entropicW2Sq G ρ₀ (fun _ => 1) =
          t * (K / 2 * entropicW2Sq G ρ₀ (fun _ => 1)) := by ring
      rw [h1]
      exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le) htM
    have hsplit : -relEnt G ρ₀ - (K / 2) * (1 - t) * entropicW2Sq G ρ₀ (fun _ => 1) =
        (-relEnt G ρ₀ - (K / 2) * entropicW2Sq G ρ₀ (fun _ => 1)) +
        (K / 2) * t * entropicW2Sq G ρ₀ (fun _ => 1) := by ring
    have hεdef : 2 * ε = dH0 - (-relEnt G ρ₀ - (K / 2) * entropicW2Sq G ρ₀ (fun _ => 1)) := by
      dsimp only [ε]; ring
    linarith
  have hsqW : entropicW2 G ρ₀ (fun _ => 1) ^ 2 = entropicW2Sq G ρ₀ (fun _ => 1) :=
    Real.sq_sqrt (entropicW2Sq_nonneg G ρ₀ (fun _ => 1))
  rw [hsqW]
  linarith

/-- **Geodesic `K`-convexity implies `MLSI(2K)`** by chaining `hwi_of_geodesicConvex` and
`hwi_implies_mlsi`. -/
theorem mlsi_of_geodesicConvex (G : WGraph V) {K : ℝ} (hK : 0 < K)
    (hconv : IsGeodesicConvex G K) {ρ : V → ℝ} (hρ : ∀ x, 0 < ρ x) (hmass : G.integ ρ = 1) :
    2 * K * relEnt G ρ ≤ fisher G ρ :=
  hwi_implies_mlsi G hK (hwi_of_geodesicConvex G hconv) hρ hmass

/-- **Exponential relative-entropy decay along the heat semigroup under `MLSI(2K)`:**
if `2 K ℋ(u) ≤ ℐ(u)` for every positive probability density `u`, then
`ℋ(P_t ρ) ≤ e^{-2 K t} ℋ(ρ)` for all `t ≥ 0`. -/
theorem relEnt_heat_le_of_mlsi (G : WGraph V) {K : ℝ}
    (hmlsi : ∀ u : V → ℝ, (∀ x, 0 < u x) → G.integ u = 1 → 2 * K * relEnt G u ≤ fisher G u)
    {ρ : V → ℝ} (hρ : ∀ x, 0 < ρ x) (hmass : G.integ ρ = 1) {t : ℝ} (ht : 0 ≤ t) :
    relEnt G (G.heat t ρ) ≤ Real.exp (-(2 * K * t)) * relEnt G ρ := by
  have hd : ∀ s, 0 ≤ s → HasDerivAt (fun r => -(Real.exp (2 * K * r) * relEnt G (G.heat r ρ)))
      (Real.exp (2 * K * s) * (fisher G (G.heat s ρ) - 2 * K * relEnt G (G.heat s ρ))) s := by
    intro s hs
    have he : HasDerivAt (fun r => Real.exp (2 * K * r)) (Real.exp (2 * K * s) * (2 * K * 1)) s :=
      ((hasDerivAt_id' s).const_mul (2 * K)).exp
    have hr := hasDerivAt_relEnt_heat G hρ hs
    refine (he.mul hr).neg.congr_deriv ?_
    ring
  have hmono := le_of_hasDerivAt_nonneg_Ioi
    (F := fun r => -(Real.exp (2 * K * r) * relEnt G (G.heat r ρ)))
    (F' := fun s => Real.exp (2 * K * s) *
      (fisher G (G.heat s ρ) - 2 * K * relEnt G (G.heat s ρ)))
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s hs.le)
    (fun s hs => by
      have hpos := G.heat_pos hs.le hρ
      have hms : G.integ (G.heat s ρ) = 1 := by rw [G.integ_heat, hmass]
      have hm := hmlsi (G.heat s ρ) hpos hms
      exact mul_nonneg (Real.exp_pos _).le (by linarith)) ht
  simp only [mul_zero, Real.exp_zero, one_mul, G.heat_zero_apply] at hmono
  have hpos_e : 0 < Real.exp (-(2 * K * t)) := Real.exp_pos _
  have h1 := mul_le_mul_of_nonneg_left (show Real.exp (2 * K * t) * relEnt G (G.heat t ρ) ≤
      relEnt G ρ by linarith) hpos_e.le
  rw [← mul_assoc, ← Real.exp_add] at h1
  simpa using h1

/-- **Talagrand's transport-entropy inequality along the heat flow from `MLSI(2K)`**
(discrete Otto–Villani theorem, Erbar–Maas '12): reparameterizing the heat flow by
`s(t) = -(1 / K) log(1 - (1 - e^{-KT}) t)` produces an admissible Benamou–Brenier curve from `ρ`
to `P_T ρ` whose total action is at most
`((1 - e^{-KT})(2 - e^{-KT}) / K) ℋ(ρ) ≤ (2 / K) ℋ(ρ)` uniformly in `T ≥ 0`. -/
theorem talagrand_heat_of_mlsi (G : WGraph V) {K : ℝ} (hK : 0 < K) (hprob : ∑ x, G.m x = 1)
    (hmlsi : ∀ u : V → ℝ, (∀ x, 0 < u x) → G.integ u = 1 → 2 * K * relEnt G u ≤ fisher G u)
    {ρ : V → ℝ} (hρ : ∀ x, 0 < ρ x) (hmass : G.integ ρ = 1) {T : ℝ} (hT : 0 ≤ T) :
    entropicW2Sq G ρ (G.heat T ρ) ≤ (2 / K) * relEnt G ρ := by
  have hH_nn : 0 ≤ relEnt G ρ := relEnt_nonneg G hprob hρ hmass
  rcases hT.eq_or_lt with rfl | hTpos
  · rw [G.heat_zero_apply, entropicW2Sq_self G hρ]
    exact mul_nonneg (by positivity) hH_nn
  set c : ℝ := 1 - Real.exp (-(K * T))
  have hexp_lt1 : Real.exp (-(K * T)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hexp_pos : 0 < Real.exp (-(K * T)) := Real.exp_pos _
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hc_lt1 : c < 1 := by dsimp only [c]; linarith
  let u : ℝ → ℝ := fun t => 1 - c * t
  have hu_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < u t := by
    intro t ht
    dsimp only [u]
    nlinarith [ht.2]
  have hu_le1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, u t ≤ 1 := by
    intro t ht
    dsimp only [u]
    nlinarith [ht.1]
  let s : ℝ → ℝ := fun t => -(1 / K) * Real.log (u t)
  have hs_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ s t := by
    intro t ht
    dsimp only [s]
    have hlog : Real.log (u t) ≤ 0 := Real.log_nonpos (hu_pos t ht).le (hu_le1 t ht)
    have hneg : 0 ≤ -Real.log (u t) := by linarith
    have : -(1 / K) * Real.log (u t) = (1 / K) * (-Real.log (u t)) := by ring
    rw [this]
    exact mul_nonneg (by positivity) hneg
  have hs0 : s 0 = 0 := by simp [s, u]
  have hs1 : s 1 = T := by
    have hu1 : u 1 = Real.exp (-(K * T)) := by dsimp only [u, c]; ring
    dsimp only [s]
    rw [hu1, Real.log_exp]
    field_simp
  have hdu : ∀ t : ℝ, HasDerivAt u (-c) t := by
    intro t
    have h1 : HasDerivAt (fun r => (1 : ℝ) - c * r) (0 - c * 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul c)
    refine h1.congr_deriv ?_
    ring
  have hds : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt s (c / (K * u t)) t := by
    intro t ht
    have hlog := (hdu t).log (hu_pos t ht).ne'
    have hm := hlog.const_mul (-(1 / K))
    refine hm.congr_deriv ?_
    have hu_ne := (hu_pos t ht).ne'
    have hK_ne := hK.ne'
    field_simp
  let s' : ℝ → ℝ := fun t => c / (K * u t)
  have hact : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      emAction G (G.heat (s t) ρ) (fun x => -s' t * Real.log (G.heat (s t) ρ x)) =
        (s' t) ^ 2 * fisher G (G.heat (s t) ρ) := fun t ht =>
    emAction_neg_mul_log G (G.heat_pos (hs_nonneg t ht) hρ) (s' t)
  have hcontS' : ContinuousOn s' (Set.Icc 0 1) := by
    intro t ht
    have hcontU : ContinuousAt u t := (hdu t).continuousAt
    exact (continuousAt_const.div (continuousAt_const.mul hcontU)
      (mul_ne_zero hK.ne' (hu_pos t ht).ne')).continuousWithinAt
  have hcontF : ContinuousOn (fun t => fisher G (G.heat (s t) ρ)) (Set.Icc 0 1) := by
    intro t ht
    have hdF := (hasDerivAt_fisher_heat G hρ (hs_nonneg t ht)).comp t (hds t ht)
    exact hdF.continuousAt.continuousWithinAt
  have hcontAct : ContinuousOn (fun t => (s' t) ^ 2 * fisher G (G.heat (s t) ρ)) (Set.Icc 0 1) :=
    (hcontS'.pow 2).mul hcontF
  have hc : IsEMCurve G ρ (G.heat T ρ) (fun t => G.heat (s t) ρ)
      (fun t x => -s' t * Real.log (G.heat (s t) ρ x)) := by
    refine ⟨?_, ?_, fun t ht => G.heat_pos (hs_nonneg t ht) hρ, fun t ht => ?_, ?_⟩
    · simp only [hs0, G.heat_zero_apply]
    · simp only [hs1]
    · have h := (G.hasDerivAt_heat_apply ρ (s t)).scomp t (hds t ht)
      refine h.congr_deriv ?_
      funext x
      have hpos := G.heat_pos (hs_nonneg t ht) hρ
      have key : ∑ y, G.w x y * (logMean (G.heat (s t) ρ x) (G.heat (s t) ρ y) *
          (-s' t * Real.log (G.heat (s t) ρ y) - -s' t * Real.log (G.heat (s t) ρ x))) =
          -s' t * ∑ y, G.w x y * (G.heat (s t) ρ y - G.heat (s t) ρ x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have h1 := logMean_mul_log_sub' (hpos x) (hpos y)
        linear_combination (-s' t * G.w x y) * h1
      rw [key]
      simp only [Pi.smul_apply, smul_eq_mul]
      unfold WGraph.lap
      dsimp only [s']
      ring
    · exact hcontAct.congr hact
  have hWle := entropicW2Sq_le hc
  -- Antiderivative `Φ(t) = -(c / K) * (ℋ(P_{s(t)} ρ) / u(t)) + (c² / K) * ℋ(ρ) * t`.
  let Φ : ℝ → ℝ := fun t =>
    -(c / K) * (relEnt G (G.heat (s t) ρ) / u t) + (c ^ 2 / K) * relEnt G ρ * t
  let Φ' : ℝ → ℝ := fun t =>
    (s' t) ^ 2 * fisher G (G.heat (s t) ρ) +
      (c ^ 2 / K) * (relEnt G ρ - relEnt G (G.heat (s t) ρ) / (u t) ^ 2)
  have hdΦ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Φ (Φ' t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hdH := (hasDerivAt_relEnt_heat G hρ (hs_nonneg t ht)).comp t (hds t ht)
    have hdDiv := hdH.div (hdu t) (hu_pos t ht).ne'
    have hd1 := hdDiv.const_mul (-(c / K))
    have hd2 := (hasDerivAt_id' t).const_mul ((c ^ 2 / K) * relEnt G ρ)
    refine (hd1.add hd2).congr_deriv ?_
    dsimp only [Φ', s', Function.comp_apply]
    have hu_ne := (hu_pos t ht).ne'
    have hK_ne := hK.ne'
    field_simp
    ring
  have hdec : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      relEnt G (G.heat (s t) ρ) ≤ (u t) ^ 2 * relEnt G ρ := by
    intro t ht
    have h1 := relEnt_heat_le_of_mlsi G hmlsi hρ hmass (hs_nonneg t ht)
    have hexp : Real.exp (-(2 * K * s t)) = (u t) ^ 2 := by
      have harg : -(2 * K * s t) = Real.log (u t) + Real.log (u t) := by
        dsimp only [s]
        have hK_ne := hK.ne'
        field_simp
        ring
      rw [harg, Real.exp_add, Real.exp_log (hu_pos t ht), sq]
    rwa [hexp] at h1
  have hle_Φ' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (s' t) ^ 2 * fisher G (G.heat (s t) ρ) ≤ Φ' t := by
    intro t ht
    dsimp only [Φ']
    have h1 : relEnt G (G.heat (s t) ρ) / (u t) ^ 2 ≤ relEnt G ρ := by
      rw [div_le_iff₀ (sq_pos_of_pos (hu_pos t ht))]
      have := hdec t ht
      linarith
    have h2 : 0 ≤ (c ^ 2 / K) * (relEnt G ρ - relEnt G (G.heat (s t) ρ) / (u t) ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have hcontΦ' : ContinuousOn Φ' (Set.Icc 0 1) := by
    have hcontH : ContinuousOn (fun t => relEnt G (G.heat (s t) ρ)) (Set.Icc 0 1) := by
      intro t ht
      exact ((hasDerivAt_relEnt_heat G hρ (hs_nonneg t ht)).comp t (hds t ht)).continuousAt.continuousWithinAt
    have hcontU2 : ContinuousOn (fun t => (u t) ^ 2) (Set.Icc 0 1) :=
      (Continuous.continuousOn (by fun_prop)).pow 2
    have hcontDiv : ContinuousOn (fun t => relEnt G (G.heat (s t) ρ) / (u t) ^ 2) (Set.Icc 0 1) :=
      hcontH.div hcontU2 (fun t ht => pow_ne_zero 2 (hu_pos t ht).ne')
    exact hcontAct.add (continuousOn_const.mul (continuousOn_const.sub hcontDiv))
  have hintAct : IntervalIntegrable (fun t => (s' t) ^ 2 * fisher G (G.heat (s t) ρ))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hintΦ' : IntervalIntegrable Φ' MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hIntEq : ∫ t in (0 : ℝ)..1,
      emAction G (G.heat (s t) ρ) (fun x => -s' t * Real.log (G.heat (s t) ρ x)) =
      ∫ t in (0 : ℝ)..1, (s' t) ^ 2 * fisher G (G.heat (s t) ρ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact hact t ht
  have hIntMono : ∫ t in (0 : ℝ)..1, (s' t) ^ 2 * fisher G (G.heat (s t) ρ) ≤
      ∫ t in (0 : ℝ)..1, Φ' t :=
    intervalIntegral.integral_mono_on (by norm_num) hintAct hintΦ' hle_Φ'
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hdΦ hintΦ'
  have hHT_nn : 0 ≤ relEnt G (G.heat T ρ) :=
    relEnt_nonneg G hprob (G.heat_pos hT ρ_pos_helper) (by rw [G.integ_heat, hmass])
  have hdiff : Φ 1 - Φ 0 ≤ (c * (1 + c) / K) * relEnt G ρ := by
    dsimp only [Φ]
    rw [hs0, hs1, G.heat_zero_apply]
    have hu0 : u 0 = 1 := by simp [u]
    have hu1 : 0 < u 1 := hu_pos 1 ⟨by norm_num, le_refl 1⟩
    rw [hu0]
    have hdrop : 0 ≤ (c / K) * (relEnt G (G.heat T ρ) / u 1) :=
      mul_nonneg (by positivity) (div_nonneg hHT_nn hu1.le)
    have halg : (c / K) * (relEnt G ρ / 1) + (c ^ 2 / K) * relEnt G ρ * 1 =
        (c * (1 + c) / K) * relEnt G ρ := by ring
    linarith
  have hcbound : c * (1 + c) / K ≤ 2 / K := by
    have h1 : c * (1 + c) ≤ 2 := by nlinarith
    exact div_le_div_of_nonneg_right h1 hK.le
  calc
    entropicW2Sq G ρ (G.heat T ρ)
      ≤ ∫ t in (0 : ℝ)..1,
          emAction G (G.heat (s t) ρ) (fun x => -s' t * Real.log (G.heat (s t) ρ x)) := hWle
    _ = ∫ t in (0 : ℝ)..1, (s' t) ^ 2 * fisher G (G.heat (s t) ρ) := hIntEq
    _ ≤ ∫ t in (0 : ℝ)..1, Φ' t := hIntMono
    _ = Φ 1 - Φ 0 := hFTC
    _ ≤ (c * (1 + c) / K) * relEnt G ρ := hdiff
    _ ≤ (2 / K) * relEnt G ρ := mul_le_mul_of_nonneg_right hcbound hH_nn
  where
    ρ_pos_helper := hρ

/-- **Entropic Ricci curvature implies Talagrand's transport-entropy inequality along the heat
flow:** `EntropicRicciGE G K` with `K > 0` on a connected probability-measure graph gives
`𝒲(ρ, P_T ρ)² ≤ (2 / K) ℋ(ρ)` for every `T ≥ 0` and positive probability density `ρ`. -/
theorem talagrand_heat_of_entropicRicci (G : WGraph V) {K : ℝ} (hK : 0 < K)
    (hric : EntropicRicciGE G K) (hconn : G.Connected) (hprob : ∑ x, G.m x = 1)
    {ρ : V → ℝ} (hρ : ∀ x, 0 < ρ x) (hmass : G.integ ρ = 1) {T : ℝ} (hT : 0 ≤ T) :
    entropicW2Sq G ρ (G.heat T ρ) ≤ (2 / K) * relEnt G ρ :=
  talagrand_heat_of_mlsi G hK hprob
    (fun _ hu hms => relEnt_le_fisher_of_entropyCurv G hK hric.entropyCurv hconn hprob hu hms)
    hρ hmass hT

/-! ## Section 7: Concrete Symmetric, Asymmetric, and Kernel `decide` Two-Point Witnesses -/

section TwoPointWitnesses

open PNP.ChenEldanLocalizationMLSICore
open PNP.SpectralIndependenceCore

/-- **Asymmetric two-state chain `(p = 3/10, q = 7/10)`:**
`SatisfiesMLSI Q π (1 + 2 √(21/100))` and explicit rational lower bound `1916 / 1000`
(`≈ 1.9165 ≤ 1.9439`, exact MLSI constant). -/
theorem twoPointKernel_asymmetric_3_7_mlsi :
    SatisfiesMLSI
      (twoPointKernel (3 / 10) (7 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (twoPointStationary (3 / 10) (7 / 10) (by norm_num) (by norm_num))
      (1 + 2 * Real.sqrt (21 / 100)) ∧
    SatisfiesMLSI
      (twoPointKernel (3 / 10) (7 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (twoPointStationary (3 / 10) (7 / 10) (by norm_num) (by norm_num))
      (1916 / 1000) := by
  have h := twoPointKernel_mlsi (3 / 10) (7 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have heq : (((3 / 10 : ℚ) : ℝ)) + (((7 / 10 : ℚ) : ℝ)) +
      2 * Real.sqrt ((((3 / 10 : ℚ) : ℝ)) * (((7 / 10 : ℚ) : ℝ))) =
      1 + 2 * Real.sqrt (21 / 100) := by
    push_cast
    norm_num
  rw [heq] at h
  refine ⟨h, fun f hf => ?_⟩
  have h1 := h f hf
  have hsqrt : (916 / 2000 : ℝ) ≤ Real.sqrt (21 / 100) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hconst : (1916 / 1000 : ℝ) ≤ 1 + 2 * Real.sqrt (21 / 100) := by linarith
  have hent_nn : 0 ≤ entR (twoPointStationary (3 / 10) (7 / 10) (by norm_num) (by norm_num)) f := by
    have hrev := twoPointKernel_reversible (3 / 10) (7 / 10) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hpos : ∀ x, 0 < (twoPointStationary (3 / 10) (7 / 10) (by norm_num) (by norm_num)).p x := by
      intro x; cases x <;> simp [twoPointStationary, boolDist] <;> norm_num
    rw [entR_eq_ent _ _ hrev hpos]
    unfold ent
    have hprob := kernelGraph_prob _ _ hrev hpos
    set c := (kernelGraph _ _ hrev hpos).integ f
    have hc : 0 < c := by
      dsimp only [c]
      unfold WGraph.integ
      rw [Fintype.sum_bool]
      have hm1 := (kernelGraph _ _ hrev hpos).m_pos true
      have hm0 := (kernelGraph _ _ hrev hpos).m_pos false
      have hf1 := hf true
      have hf0 := hf false
      positivity
    have hmass_c : (kernelGraph _ _ hrev hpos).integ (fun x => f x / c) = 1 := by
      unfold WGraph.integ
      have h1 : ∑ x : Bool, (kernelGraph _ _ hrev hpos).m x * (f x / c) =
          (∑ x : Bool, (kernelGraph _ _ hrev hpos).m x * f x) / c := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1]
      exact div_self hc.ne'
    have hrel := relEnt_nonneg (kernelGraph _ _ hrev hpos) hprob (fun x => div_pos (hf x) hc) hmass_c
    have hscale : relEnt (kernelGraph _ _ hrev hpos) (fun x => f x / c) =
        (ent (kernelGraph _ _ hrev hpos) f) / c := by
      unfold relEnt ent WGraph.integ
      dsimp only
      have hsum : ∑ x : Bool, (kernelGraph _ _ hrev hpos).m x * (f x / c * Real.log (f x / c)) =
          (∑ x : Bool, (kernelGraph _ _ hrev hpos).m x * (f x * Real.log (f x))) / c -
          (∑ x : Bool, (kernelGraph _ _ hrev hpos).m x * f x) * Real.log c / c := by
        rw [Finset.sum_div, mul_div_assoc, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Real.log_div (hf x).ne' hc.ne']
        ring
      rw [hsum]
      have hcdef : ∑ x : Bool, (kernelGraph _ _ hrev hpos).m x * f x = c := rfl
      rw [hcdef]
      field_simp [hc.ne']
    rw [hscale] at hrel
    exact (div_nonneg_iff.1 hrel).elim (fun h' => h'.1) (fun h' => by linarith [hc])
  exact le_trans (mul_le_mul_of_nonneg_right hconst hent_nn) h1

/-- Continuous-time asymmetric two-point weighted graph with jump rates `p = 1` and `q = 4`
(`m(false) = 4/5`, `m(true) = 1/5`, `w(false, true) = 4/5`). -/
noncomputable def twoPointGraph14 : WGraph Bool where
  w := fun x y => if x = y then 0 else 4 / 5
  m := fun x => if x then 1 / 5 else 4 / 5
  w_symm := fun x y => by cases x <;> cases y <;> simp
  w_nonneg := fun x y => by cases x <;> cases y <;> norm_num
  m_pos := fun x => by cases x <;> norm_num

/-- **Asymmetric two-point `(1, 4)` continuous-time entropic Ricci & MLSI witness:**
`twoPointGraph14` satisfies `EntropicRicciGE twoPointGraph14 (9 / 2)` (`κ = (1 + 4)/2 + √4 = 9/2`),
hence `MLSI(9)` (`(√1 + √4)² = 9 ≤ 9.3187`), and the discrete rescaled Markov kernel
`(p = 1/5, q = 4/5)` satisfies `SatisfiesMLSI Q π (9 / 5)`. -/
theorem twoPoint_1_4_entropicRicci_and_mlsi :
    EntropicRicciGE twoPointGraph14 (9 / 2) ∧
    (∀ f : Bool → ℝ, (∀ x, 0 < f x) →
      9 * ent twoPointGraph14 f ≤ fisher twoPointGraph14 f) ∧
    SatisfiesMLSI
      (twoPointKernel (1 / 5) (4 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (twoPointStationary (1 / 5) (4 / 5) (by norm_num) (by norm_num))
      (9 / 5) := by
  have hw : 0 < twoPointGraph14.w false true := by simp [twoPointGraph14]
  have hprob : ∑ x : Bool, twoPointGraph14.m x = 1 := by
    rw [Fintype.sum_bool]
    simp [twoPointGraph14]
    norm_num
  have hric := twoPoint_entropicRicci twoPointGraph14 hw
  have e1 : twoPointGraph14.w false true / twoPointGraph14.m false = 1 := by
    simp [twoPointGraph14]
  have e2 : twoPointGraph14.w false true / twoPointGraph14.m true = 4 := by
    simp [twoPointGraph14]
  have e3 : ((1 : ℝ) + 4) / 2 + Real.sqrt (1 * 4) = 9 / 2 := by
    have h4 : Real.sqrt (1 * 4) = 2 := by
      rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    norm_num
  have e4 : (1 : ℝ) + 4 + 2 * Real.sqrt (1 * 4) = 9 := by
    have h4 : Real.sqrt (1 * 4) = 2 := by
      rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    norm_num
  rw [e1, e2, e3] at hric
  refine ⟨hric, fun f hf => ?_, ?_⟩
  · have hmlsi := twoPoint_mlsi twoPointGraph14 hw hprob hf
    rwa [e1, e2, e4] at hmlsi
  · have hk := twoPointKernel_mlsi (1 / 5) (4 / 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have e5 : (((1 / 5 : ℚ) : ℝ)) + (((4 / 5 : ℚ) : ℝ)) +
        2 * Real.sqrt ((((1 / 5 : ℚ) : ℝ)) * (((4 / 5 : ℚ) : ℝ))) = 9 / 5 := by
      have h1 : (((1 / 5 : ℚ) : ℝ)) = 1 / 5 := by norm_num
      have h4 : (((4 / 5 : ℚ) : ℝ)) = 4 / 5 := by norm_num
      rw [h1, h4]
      have hs : Real.sqrt ((1 / 5 : ℝ) * (4 / 5)) = 2 / 5 := by
        rw [show (1 / 5 : ℝ) * (4 / 5) = (2 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hs]
      norm_num
    rwa [e5] at hk

/-- Integer-scaled two-state transition numerator matrix for jump probabilities `p / d, q / d`. -/
def twoPointKernelNum (d p q : Nat) (x y : Bool) : Nat :=
  match x, y with
  | false, false => d - p
  | false, true => p
  | true, false => q
  | true, true => d - q

/-- Integer-scaled two-state stationary numerator weights `(q, p)` summing to `p + q`. -/
def twoPointStationaryNum (p q : Nat) (x : Bool) : Nat :=
  if x then p else q

/-- Choice-free kernel `decide` witness verifying exact stochasticity, detailed balance, and
exact integer curvature bounds for `(1/2, 1/2)`, `(3/10, 7/10)`, and `(1/5, 4/5)`. -/
theorem twoPoint_kernel_decide_witnesses :
    (∀ x y : Bool,
      twoPointStationaryNum 1 1 x * twoPointKernelNum 2 1 1 x y =
      twoPointStationaryNum 1 1 y * twoPointKernelNum 2 1 1 y x) ∧
    (∀ x y : Bool,
      twoPointStationaryNum 3 7 x * twoPointKernelNum 10 3 7 x y =
      twoPointStationaryNum 3 7 y * twoPointKernelNum 10 3 7 y x) ∧
    (∀ x y : Bool,
      twoPointStationaryNum 1 4 x * twoPointKernelNum 5 1 4 x y =
      twoPointStationaryNum 1 4 y * twoPointKernelNum 5 1 4 y x) ∧
    (∀ x : Bool, twoPointKernelNum 2 1 1 x false + twoPointKernelNum 2 1 1 x true = 2) ∧
    (∀ x : Bool, twoPointKernelNum 10 3 7 x false + twoPointKernelNum 10 3 7 x true = 10) ∧
    (∀ x : Bool, twoPointKernelNum 5 1 4 x false + twoPointKernelNum 5 1 4 x true = 5) ∧
    -- `(916 / 1000)^2 < 4 * 21 / 100` certifies `1.916 < 1 + 2 √0.21`
    (916 * 916 < 840000) := by
  decide

end TwoPointWitnesses

/-! ## Section 8: Live Bridges to `ChenEldanLocalizationMLSICore`, `ALGVMatroidBasisMLSI`, & `LGT '14` -/

section LiveBridges

open PNP.JVV86SelfReducibleTreeCore
open PNP.BrandenHuhLorentzianCore
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.ChenEldanLocalizationMLSICore
open PNP.ALGVMatroidBasisMLSI
open PNP.LGT14HigherOrderCheegerSSECore
open PNP.SpectralIndependenceCore

/-- **Exact `1:1` KL-divergence bridge (`discreteKL_eq_relEnt`):** for strictly positive finite
distributions `ν` and `μ` on a reversible chain, `ChenEldanLocalizationMLSICore.discreteKL ν μ`
equals the Erbar–Maas relative entropy `relEnt (kernelGraph K μ hrev hpos) (ν / μ)`. -/
theorem discreteKL_eq_relEnt {α : Type} [Fintype α] [DecidableEq α]
    (K : α → RatDist α) (μ ν : RatDist α) (hrev : IsReversible K μ)
    (hpos : ∀ x, 0 < μ.p x) (hνpos : ∀ x, 0 < ν.p x) :
    discreteKL ν μ =
      relEnt (kernelGraph K μ hrev hpos) (fun x => (ν.p x : ℝ) / (μ.p x : ℝ)) := by
  unfold discreteKL relEnt WGraph.integ kernelGraph
  refine Finset.sum_congr rfl fun x _ => ?_
  have hνne : ν.p x ≠ 0 := (hνpos x).ne'
  have hμR : (μ.p x : ℝ) ≠ 0 := by exact_mod_cast (hpos x).ne'
  simp only [hνne, ↓reduceIte]
  field_simp [hμR]

/-- **Hellinger–Pinsker + Erbar–Maas relative-entropy bridge:**
`d_TV(ν, μ)² ≤ relEnt (kernelGraph) (ν / μ)` directly uniting
`ChenEldanLocalizationMLSICore.tvDist_sq_le_discreteKL` with `relEnt`. -/
theorem tvDist_sq_le_relEnt {α : Type} [Fintype α] [DecidableEq α]
    (K : α → RatDist α) (μ ν : RatDist α) (hrev : IsReversible K μ)
    (hpos : ∀ x, 0 < μ.p x) (hνpos : ∀ x, 0 < ν.p x) :
    (tvDist ν μ : ℝ) ^ 2 ≤
      relEnt (kernelGraph K μ hrev hpos) (fun x => (ν.p x : ℝ) / (μ.p x : ℝ)) := by
  rw [← discreteKL_eq_relEnt K μ ν hrev hpos hνpos]
  exact tvDist_sq_le_discreteKL (fun x hμ0 => absurd hμ0 (hpos x).ne')

/-- **Weighted graph induced by the `ALGV '19` / `CGM '21` matroid down-up basis-exchange walk**
restricted to the support of `basisUniformDist M` (i.e., the set of bases `M.bases`). -/
noncomputable def matroidBasisGraph {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank) :
    WGraph {B : Finset (Fin n) // (basisUniformDist M).p B ≠ 0} :=
  supportGraph (basisDownUpKernel M hr) (basisUniformDist M) (basisDownUpKernel_reversible M hr)

/-- **Erbar–Maas curvature to `MLSI` bridge for matroid basis-exchange walks:**
positive entropic Ricci curvature `κ > 0` on the connected support graph `matroidBasisGraph M hr`
directly implies `SatisfiesMLSI (basisDownUpKernel M hr) (basisUniformDist M) (2 * κ)` in the exact
convention of `ChenEldanLocalizationMLSICore` and `ALGVMatroidBasisMLSI`. -/
theorem matroidBasisGraph_mlsi_of_entropicRicci {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank)
    {κ : ℝ} (hκ : 0 < κ) (hric : EntropicRicciGE (matroidBasisGraph M hr) κ)
    (hconn : (matroidBasisGraph M hr).Connected) :
    SatisfiesMLSI (basisDownUpKernel M hr) (basisUniformDist M) (2 * κ) :=
  satisfiesMLSI_of_entropicRicci_support (basisDownUpKernel M hr) (basisUniformDist M)
    (basisDownUpKernel_reversible M hr) hconn hκ hric

/-- **Combined `Chen–Eldan` / `ALGV` / `CGM` / `Erbar–Maas` live bridge:** packages
1. `EntropicRicciGE → SatisfiesMLSI (2 * κ)` for every reversible chain (and specifically for
   matroid basis-exchange walks `basisDownUpKernel M hr`),
2. `ChenEldanLocalizationMLSICore.mlsi_optimal_glauber_mixing_time` (`O(n log(n / ε))` mixing)
   and `emptyGraph_chiSq_exp_vs_kl_linear` (`2^n - 1` vs `n log 2`),
3. `ALGVMatroidBasisMLSI.cgm_mlsi_optimal_mixing_time` (`O(r log(r log n / ε²))` matroid mixing)
   and the `K_{2, 2}` `2`-matroid intersection `M`-convexity breakdown `k22_perm_fails_mconvexity`. -/
theorem erbarMaas_chenEldan_algv_bridge :
    (∀ {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank) {κ : ℝ},
      0 < κ → EntropicRicciGE (matroidBasisGraph M hr) κ →
      (matroidBasisGraph M hr).Connected →
      SatisfiesMLSI (basisDownUpKernel M hr) (basisUniformDist M) (2 * κ)) ∧
    (∀ {n : Nat}, 0 < n → ∀ (G : SimpleGraphSpec n) (lam : ℚ) (hlam : 0 < lam)
      {K : (Fin n → Bool) → RatDist (Fin n → Bool)} {c ε : ℝ},
      0 < c → c ≤ (n : ℝ) → 0 < ε →
      IsReversible K (hardcoreGibbs G lam (le_of_lt hlam)) →
      DiscreteEntropyContraction K (hardcoreGibbs G lam (le_of_lt hlam)) (c / (n : ℝ)) →
      ∀ t : Nat,
        ((n : ℝ) / c) * Real.log (((n : ℝ) * Real.log (1 + (lam : ℝ))) / ε ^ 2) ≤ (t : ℝ) →
        (tvDist (markovRun K t (diracDist (fun _ => false)))
          (hardcoreGibbs G lam (le_of_lt hlam)) : ℝ) ≤ ε) ∧
    (∀ {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank) {B₀ : Finset (Fin n)},
      B₀ ∈ M.bases → ∀ {ε : ℝ}, 0 < ε →
      DiscreteEntropyContraction (basisDownUpKernel M hr) (basisUniformDist M)
        (1 / (M.rank : ℝ)) →
      1 ≤ (M.rank : ℝ) * Real.log (n : ℝ) →
      ∀ t : Nat,
        (M.rank : ℝ) * Real.log (((M.rank : ℝ) * Real.log (n : ℝ)) / ε ^ 2) ≤ (t : ℝ) →
        (tvDist (markovRun (basisDownUpKernel M hr) t (diracDist B₀))
          (basisUniformDist M) : ℝ) ≤ ε) ∧
    (PNP.BrandenHuhLorentzianCore.IsMConvexSupport rowPartMatroid2.bases ∧
      PNP.BrandenHuhLorentzianCore.IsMConvexSupport colPartMatroid2.bases ∧
      ¬ PNP.BrandenHuhLorentzianCore.IsMConvexSupport
        (rowPartMatroid2.bases ∩ colPartMatroid2.bases)) :=
  ⟨fun M hr _ hκ hric hconn => matroidBasisGraph_mlsi_of_entropicRicci M hr hκ hric hconn,
   fun hn G lam hlam _ _ _ hc0 hcn hε hrev hdec t ht =>
     mlsi_optimal_glauber_mixing_time hn G lam hlam hc0 hcn hε hrev hdec t ht,
   fun M hr _ hB₀ _ hε hdec hnon1 t ht =>
     cgm_mlsi_optimal_mixing_time M hr hB₀ hε hdec hnon1 t ht,
   k22_perm_fails_mconvexity⟩

/-- Lift any `d`-regular graph `G : RegGraph n` from `LGT14HigherOrderCheegerSSECore` to a weighted
graph `WGraph (Fin n)` with unit edge weights and uniform vertex measure `m(u) = d`, whose
Laplacian is the normalized Laplacian of `G`. -/
def regGraphToWGraph {n : Nat} (G : RegGraph n) : WGraph (Fin n) where
  w := fun u v => if G.adj u v = true then 1 else 0
  m := fun _ => (G.deg : ℝ)
  w_symm := fun u v => by rw [G.symm u v]
  w_nonneg := fun u v => by split_ifs <;> norm_num
  m_pos := fun _ => by exact_mod_cast G.deg_pos

/-- Exact Dirichlet-form match: `(regGraphToWGraph G).energy f = deg · laplacianQuad G f`. -/
theorem regGraphToWGraph_energy_eq {n : Nat} (G : RegGraph n) (f : Fin n → ℝ) :
    (regGraphToWGraph G).energy f = (G.deg : ℝ) * laplacianQuad G f := by
  have hdeg_pos : (0 : ℝ) < (G.deg : ℝ) := by exact_mod_cast G.deg_pos
  have hdeg_ne := hdeg_pos.ne'
  unfold WGraph.energy
  rw [integ_gam_eq_sum]
  unfold laplacianQuad regGraphToWGraph
  have hsum : ∑ x : Fin n, ∑ y : Fin n,
      (if G.adj x y = true then (1 : ℝ) else 0) * ((f y - f x) * (f y - f x)) =
      ∑ u : Fin n, ∑ v : Fin n, if G.adj u v = true then (f u - f v) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [hsum]
  field_simp [hdeg_ne]

/-- Exact Poincaré-to-Rayleigh equivalence between `WGraph.Poincare` on `regGraphToWGraph G` and
the normalized Laplacian spectral gap used in `LGT14HigherOrderCheegerSSECore`. -/
theorem regGraphToWGraph_poincare_iff {n : Nat} (G : RegGraph n) (lam : ℝ) :
    (regGraphToWGraph G).Poincare lam ↔
      ∀ f : Fin n → ℝ, (∑ u : Fin n, f u) = 0 → lam * l2NormSq f ≤ laplacianQuad G f := by
  have hdeg_pos : (0 : ℝ) < (G.deg : ℝ) := by exact_mod_cast G.deg_pos
  have hdeg_ne := hdeg_pos.ne'
  have hint : ∀ f : Fin n → ℝ, (regGraphToWGraph G).integ f = (G.deg : ℝ) * ∑ u : Fin n, f u := by
    intro f
    unfold WGraph.integ regGraphToWGraph
    rw [Finset.mul_sum]
  have hl2 : ∀ f : Fin n → ℝ,
      (regGraphToWGraph G).integ (fun u => (f u) ^ 2) = (G.deg : ℝ) * l2NormSq f := by
    intro f
    rw [hint]
    rfl
  constructor
  · intro hP f hf
    have hf' : (regGraphToWGraph G).integ f = 0 := by rw [hint, hf, mul_zero]
    have h1 := hP f hf'
    rw [hl2, regGraphToWGraph_energy_eq] at h1
    have h2 : (G.deg : ℝ) * (lam * l2NormSq f) ≤ (G.deg : ℝ) * laplacianQuad G f := by linarith
    exact le_of_mul_le_mul_left h2 hdeg_pos
  · intro hgap f hf
    rw [hint] at hf
    have hf0 : (∑ u : Fin n, f u) = 0 := (mul_eq_zero.1 hf).resolve_left hdeg_ne
    have h1 := hgap f hf0
    rw [hl2, regGraphToWGraph_energy_eq]
    have h2 := mul_le_mul_of_nonneg_left h1 hdeg_pos.le
    linarith

/-- **Finite-dimensional `CD(K, dim)` implies `LGT '14` small-set expansion `Φ_G(1 / k)`:**
combining `WGraph.lichnerowicz_poincare` with `LGT14HigherOrderCheegerSSECore.spectral_gap_le_smallSetExpansion_inv_k`
bounds `smallSetExpansion G (1 / k)` from below by `(1 - 1 / k) · (dim · K / (dim - 1))` for all
`2 ≤ k ≤ n`. -/
theorem cd_implies_regGraph_smallSetExpansion {n k : Nat} (G : RegGraph n)
    (hk : 2 ≤ k) (hkn : k ≤ n) {K dim : ℝ} (hK : 0 ≤ K) (hdim : 1 < dim)
    (hCD : (regGraphToWGraph G).CD K dim) (hconn : (regGraphToWGraph G).Connected) :
    (1 / 2 : ℝ) * (dim * K / (dim - 1)) ≤ (dim * K / (dim - 1)) * (1 - 1 / (k : ℝ)) ∧
      (dim * K / (dim - 1)) * (1 - 1 / (k : ℝ)) ≤ smallSetExpansion G (1 / (k : ℝ)) := by
  have hP := (regGraphToWGraph G).lichnerowicz_poincare hdim hCD hconn
  have hgap := (regGraphToWGraph_poincare_iff G _).1 hP
  have hlam_nn : 0 ≤ dim * K / (dim - 1) := div_nonneg (mul_nonneg (by linarith) hK) (by linarith)
  exact spectral_gap_le_smallSetExpansion_inv_k G hk hkn _ hlam_nn hgap

/-- **`CD(K, ∞)` implies `LGT '14` small-set expansion `Φ_G(1 / k)`:**
combining `WGraph.poincare_of_CDInf` with `spectral_gap_le_smallSetExpansion_inv_k`. -/
theorem cdInf_implies_regGraph_smallSetExpansion {n k : Nat} (G : RegGraph n)
    (hk : 2 ≤ k) (hkn : k ≤ n) {K : ℝ} (hK : 0 ≤ K)
    (hCD : (regGraphToWGraph G).CDInf K) (hconn : (regGraphToWGraph G).Connected) :
    (1 / 2 : ℝ) * K ≤ K * (1 - 1 / (k : ℝ)) ∧
      K * (1 - 1 / (k : ℝ)) ≤ smallSetExpansion G (1 / (k : ℝ)) := by
  have hP := (regGraphToWGraph G).poincare_of_CDInf hCD hconn
  have hgap := (regGraphToWGraph_poincare_iff G K).1 hP
  exact spectral_gap_le_smallSetExpansion_inv_k G hk hkn K hK hgap

/-- Uniform positive rescaling of `(w, m)` preserves `lap`, `gam`, `gam2`, `CDInf`, and
connectivity. -/
private theorem wgraph_scale_preserves {W : Type} [Fintype W] (G₁ G₂ : WGraph W) {c : ℝ}
    (hc : 0 < c) (hw : ∀ x y, G₂.w x y = c * G₁.w x y) (hm : ∀ x, G₂.m x = c * G₁.m x) :
    (∀ f, G₂.lap f = G₁.lap f) ∧
    (∀ f g, G₂.gam f g = G₁.gam f g) ∧
    (∀ f, G₂.gam2 f = G₁.gam2 f) ∧
    (∀ K, G₁.CDInf K → G₂.CDInf K) ∧
    (G₁.Connected → G₂.Connected) := by
  have hcne := hc.ne'
  have hlap : ∀ f, G₂.lap f = G₁.lap f := by
    intro f; funext x
    unfold WGraph.lap
    simp_rw [hw, hm, mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hcne
  have hgam : ∀ f g, G₂.gam f g = G₁.gam f g := by
    intro f g; funext x
    unfold WGraph.gam
    simp_rw [hw, hm, mul_assoc, ← Finset.mul_sum]
    rw [show 2 * (c * G₁.m x) = c * (2 * G₁.m x) by ring]
    exact mul_div_mul_left _ _ hcne
  have hgam2 : ∀ f, G₂.gam2 f = G₁.gam2 f := by
    intro f; funext x
    unfold WGraph.gam2
    rw [hlap, hgam, hlap, hgam]
  refine ⟨hlap, hgam, hgam2, ?_, ?_⟩
  · intro K hCD f x
    rw [hgam, hgam2]
    exact hCD f x
  · intro hconn x y
    induction hconn x y with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih => exact ih.tail (by rw [hw]; exact mul_pos hc hab)

/-- **Unconditional `Q_3` Bakry–Émery to `LGT '14` Small-Set Expansion Witness:**
transfers `CD(2/3, ∞)` from `WGraph.graphQ3` to the regular graph
`LGT14HigherOrderCheegerSSECore.graphQ3`, proving `1/3 ≤ (2/3)(1 - 1/k) ≤ Φ_{Q_3}(1 / k)` for all
`2 ≤ k ≤ 8` in contrast to the mandatory `Φ_{Q_3}(2 / 2) = 0` boundary collapse, and pairing with
`strong_sse_precludes_lgt_bicriteria`. -/
theorem lgt_graphQ3_cd_and_smallSetExpansion :
    (regGraphToWGraph LGT14HigherOrderCheegerSSECore.graphQ3).CDInf (2 / 3) ∧
    (∀ k : Nat, 2 ≤ k → k ≤ 8 →
      (1 / 3 : ℝ) ≤ (2 / 3 : ℝ) * (1 - 1 / (k : ℝ)) ∧
        (2 / 3 : ℝ) * (1 - 1 / (k : ℝ)) ≤
          smallSetExpansion LGT14HigherOrderCheegerSSECore.graphQ3 (1 / (k : ℝ))) ∧
    smallSetExpansion LGT14HigherOrderCheegerSSECore.graphQ3 ((2 : ℝ) / (2 : ℝ)) = 0 ∧
    (∀ {k m : Nat} {δ τ C : ℝ},
      C * (δ ^ (-(3 : ℤ))) * Real.sqrt ((1 - τ) * Real.log (k : ℝ)) <
        smallSetExpansion LGT14HigherOrderCheegerSSECore.graphQ3 (1 / (m : ℝ)) →
      ∀ cert : LGTBicriteriaCert LGT14HigherOrderCheegerSSECore.graphQ3 k m δ (1 - τ),
        cert.C = C → False) := by
  have hadj : ∀ u v : Fin 8,
      (LGT14HigherOrderCheegerSSECore.graphQ3.adj u v = true) ↔ (WGraph.q3Adj u v = 1) := by
    decide
  have hscale := wgraph_scale_preserves
    WGraph.graphQ3
    (regGraphToWGraph LGT14HigherOrderCheegerSSECore.graphQ3) (c := 1) (by norm_num)
    (fun x y => by
      simp only [regGraphToWGraph, WGraph.graphQ3, WGraph.ofNat, hadj x y, one_mul]
      have h01 : WGraph.q3Adj x y = 0 ∨ WGraph.q3Adj x y = 1 := by
        revert x y; decide
      rcases h01 with h | h <;> simp [h])
    (fun x => by
      simp [regGraphToWGraph, WGraph.graphQ3, WGraph.ofNat,
        LGT14HigherOrderCheegerSSECore.graphQ3])
  have hCD : (regGraphToWGraph LGT14HigherOrderCheegerSSECore.graphQ3).CDInf (2 / 3) :=
    hscale.2.2.2.1 (2 / 3) WGraph.graphQ3_CDInf
  have hconn : (regGraphToWGraph LGT14HigherOrderCheegerSSECore.graphQ3).Connected :=
    hscale.2.2.2.2 WGraph.graphQ3_connected
  refine ⟨hCD, fun k hk hkn => ?_, smallSetExpansion_two_div_two_eq_zero _ (by omega),
    fun hsse cert hC => strong_sse_precludes_lgt_bicriteria hsse cert hC⟩
  have h := cdInf_implies_regGraph_smallSetExpansion LGT14HigherOrderCheegerSSECore.graphQ3
    hk hkn (by norm_num) hCD hconn
  refine ⟨by linarith [h.1], h.2⟩

end LiveBridges

/-! ## Section 9: Four-Pillar Unconditional Atlas Synthesis and Isolated Grand-Barrier Capstone -/

section FourPillarAtlasAndCapstone

open PNP.OllivierLinLuYauSpectralDiameterCore
open PNP.GeneralGraphCDInftyBuserCore
open PNP.BrandenHuhLorentzianCore
open PNP.ChenEldanLocalizationMLSICore
open PNP.ALGVMatroidBasisMLSI
open PNP.LGT14HigherOrderCheegerSSECore
open PNP.SpectralIndependenceCore

/-- **Unconditional Four-Pillar Discrete Ricci Curvature, Buser, and `MLSI` Atlas
(`ricci_curvature_buser_mlsi_atlas`):**
unites all four pillars of the discrete Ricci curvature development without any external logical
consistency assumption:
1. **Ollivier & Lin–Lu–Yau spectral–diameter geometry** (`Q_3` bipartite cancellation guard:
   non-lazy `κ_OR = 0` vs. limit-free `κ_LLY = 2/3 = μ₂`, sharp Bonnet–Myers `diam = 3`,
   and sharp Poincaré `(2/3) Var ≤ ℰ`);
2. **Finite-dimensional Bakry–Émery `CD(K, n)` Lichnerowicz & `LMP '18` resistance-metric
   diameter** (`n K / (n - 1) ≤ μ₂`, `diam_ρ ≤ π √(n / K)`, sharp `K_2` equality, `K_4`, and
   `Q_3` `CD(1/3, 6)` + sharp combinatorial diameter `2 · 1 / (2/3) = 3`);
3. **General-graph `CD(0, ∞)` Buser inequality** (`lam ≤ 16 D (|∂A| / vol(A))²` on arbitrary
   weighted non-regular non-Cayley graphs, certified on `Star_3`, weighted `P_3`, weighted `K_3`,
   `K_{2,5}`, contrasted with the `Barbell` failure of `CD(0, ∞)` and the infinite combinatorial
   `doubleStar k` (`k ≥ 9`) Buser-violation family);
4. **Erbar–Maas entropic Ricci curvature → `MLSI`, HWI, Talagrand, & live bridges**
   (`Ric_ent ≥ K > 0 ⇒ SatisfiesMLSI Q π (2*K)`, geodesic `K`-convexity ⇒ HWI ⇒ `MLSI`,
   heat-flow Talagrand `𝒲(ρ, P_T ρ)² ≤ (2/K) ℋ(ρ)`, two-point symmetric/asymmetric witnesses,
   matroid basis-exchange & Glauber `MLSI` mixing bridges, and `Q_3` `CD(2/3, ∞)` → `LGT '14`
   small-set expansion `Φ_{Q_3}(1 / k) ≥ 1 / 3` vs. `Φ_{Q_3}(2 / 2) = 0`). -/
theorem ricci_curvature_buser_mlsi_atlas :
    -- Pillar 1: Ollivier vs. Lin–Lu–Yau on `Q_3` (bipartite cancellation, sharp gap & diameter)
    ((∀ {x y : Fin 3 → Bool}, hammingDist x y = 1 → (cubeWalk 3).ollivierCurv x y = 0) ∧
      (∀ {x y : Fin 3 → Bool}, x ≠ y → ∀ κ : ℝ, (cubeWalk 3).LLYCurvGE κ x y ↔ κ ≤ 2 / 3) ∧
      IsLeast {lam : ℝ | ∃ f : (Fin 3 → Bool) → ℝ, (∃ x y, f x ≠ f y) ∧
        ∀ x, (cubeWalk 3).lap f x = -lam * f x} (2 / 3) ∧
      IsGreatest (Set.range fun p : (Fin 3 → Bool) × (Fin 3 → Bool) => (cubeWalk 3).d p.1 p.2) 3) ∧
    -- Pillar 2: Finite-dim `CD(K, n)` Lichnerowicz, `LMP '18` resistance diameter, & `K_2`/`Q_3`
    ((∀ {W : Type} [Fintype W] (G : WGraph W) {K n : ℝ}, 1 < n → G.CD K n → G.Connected →
        G.Poincare (n * K / (n - 1))) ∧
      (∀ {W : Type} [Fintype W] (G : WGraph W) {K n : ℝ}, 0 < K → 0 < n → G.CD K n → G.Connected →
        ∀ x y, G.resDist x y ≤ Real.pi * Real.sqrt (n / K)) ∧
      (∀ {n : ℝ}, 1 < n → (WGraph.complete (Fin 2)).CD (2 - 2 / n) n ∧
        n * (2 - 2 / n) / (n - 1) = 2 ∧ (WGraph.complete (Fin 2)).Poincare 2) ∧
      (WGraph.graphQ3.CDInf (2 / 3) ∧ WGraph.graphQ3.CD (1 / 3) 6 ∧
        WGraph.graphQ3.Poincare (2 / 3))) ∧
    -- Pillar 3: General-graph `CD(0, ∞)` Buser + non-Cayley witnesses + Barbell & DoubleStar
    ((∀ {W : Type} [Fintype W] [DecidableEq W] (G : WGraph W), G.CDInf 0 → ∀ {lam D : ℝ},
        0 < lam → G.Poincare lam → (∀ x y, 0 < G.w x y → G.m x ≤ D * G.w x y) →
        ∀ A : Finset W, 0 < vol G A → 2 * vol G A ≤ vol G Finset.univ →
          lam ≤ 16 * D * (cut G A / vol G A) ^ 2) ∧
      (star3.CDInf (2 / 3) ∧ wpath3.CDInf (2 / 3) ∧ wtri.CDInf (49 / 50) ∧ k25.CDInf (2 / 5)) ∧
      (¬barbell.CDInf 0 ∧ barbell.Poincare (1 / 10) ∧
        16 * (cut barbell {0, 1, 2, 3} / vol barbell {0, 1, 2, 3}) ^ 2 < 1 / 10) ∧
      (∀ k : ℕ, 9 ≤ k →
        16 * (cut (doubleStar k) (doubleStarHalf k) / vol (doubleStar k) (doubleStarHalf k)) ^ 2 <
          2 / ((k : ℝ) + 3) ∧ ¬(doubleStar k).CDInf 0)) ∧
    -- Pillar 4: Erbar–Maas `Ric_ent ≥ K > 0 ⇒ MLSI(2K)`, HWI, Talagrand, & live bridges
    ((∀ {W : Type} [Fintype W] (G : WGraph W) {K : ℝ}, IsGeodesicConvex G K → SatisfiesHWI G K) ∧
      (∀ {W : Type} [Fintype W] (G : WGraph W) {K : ℝ}, 0 < K → EntropicRicciGE G K →
        G.Connected → ∑ x, G.m x = 1 → ∀ {ρ : W → ℝ}, (∀ x, 0 < ρ x) → G.integ ρ = 1 →
        ∀ {T : ℝ}, 0 ≤ T → entropicW2Sq G ρ (G.heat T ρ) ≤ (2 / K) * relEnt G ρ) ∧
      (SatisfiesMLSI
        (twoPointKernel (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (twoPointStationary (1 / 2) (1 / 2) (by norm_num) (by norm_num)) 2 ∧
        EntropicRicciGE twoPointGraph14 (9 / 2)) ∧
      (∀ k : Nat, 2 ≤ k → k ≤ 8 →
        (1 / 3 : ℝ) ≤ smallSetExpansion LGT14HigherOrderCheegerSSECore.graphQ3 (1 / (k : ℝ))) ∧
      smallSetExpansion LGT14HigherOrderCheegerSSECore.graphQ3 ((2 : ℝ) / (2 : ℝ)) = 0) :=
  ⟨⟨fun h => q3_ollivierCurv_edge h,
    fun hxy κ => q3_LLYCurvGE_iff hxy κ,
    q3_spectral_gap_isLeast,
    q3_bonnet_myers_sharp⟩,
   ⟨fun G _ _ hn hCD hconn => G.lichnerowicz_poincare hn hCD hconn,
    fun G _ _ hK hn hCD hconn x y => G.resDist_le_of_CD hK hn hCD hconn x y,
    fun hn => ⟨(WGraph.k2_lichnerowicz_sharp hn).1, (WGraph.k2_lichnerowicz_sharp hn).2.1,
      (WGraph.k2_lichnerowicz_sharp hn).2.2.1⟩,
    ⟨WGraph.graphQ3_curvature_witnesses.1, WGraph.graphQ3_curvature_witnesses.2.1,
      WGraph.graphQ3_curvature_witnesses.2.2.1⟩⟩,
   ⟨fun G hCD _ _ hlam hP hD A hA hA2 => buser G hCD hlam hP hD A hA hA2,
    ⟨star3_CDInf, wpath3_CDInf, wtri_CDInf, k25_CDInf⟩,
    ⟨barbell_contrast.1, barbell_contrast.2.1, barbell_contrast.2.2.2.2.2.1⟩,
    fun k hk => ⟨(doubleStar_buser_violation_and_not_CDInf_zero k hk).2.2.2.2.1,
      (doubleStar_buser_violation_and_not_CDInf_zero k hk).2.2.2.2.2⟩⟩,
   ⟨fun G _ hconv => hwi_of_geodesicConvex G hconv,
    fun G _ hK hric hconn hprob _ hρ hmass _ hT =>
      talagrand_heat_of_entropicRicci G hK hric hconn hprob hρ hmass hT,
    ⟨twoPointKernel_half_mlsi, twoPoint_1_4_entropicRicci_and_mlsi.1⟩,
    fun k hk hkn => le_trans (lgt_graphQ3_cd_and_smallSetExpansion.2.1 k hk hkn).1
      (lgt_graphQ3_cd_and_smallSetExpansion.2.1 k hk hkn).2,
    lgt_graphQ3_cd_and_smallSetExpansion.2.2.1⟩⟩

/-- **Isolated Grand-Barrier Capstone (`ricci_curvature_mlsi_and_grand_barrier_capstone`):**
the sole theorem across all four discrete Ricci-curvature modules carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
Ollivier/Lin–Lu–Yau, finite-dimensional `CD(K, n)`, general-graph Buser, and Erbar–Maas `MLSI`
atlas with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (relativization,
natural proofs, algebrization, and PA-independence). -/
theorem ricci_curvature_mlsi_and_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (A) Core unconditional four-pillar curvature, Buser, and MLSI results
    ((∀ {x y : Fin 3 → Bool}, hammingDist x y = 1 → (cubeWalk 3).ollivierCurv x y = 0) ∧
      (∀ {W : Type} [Fintype W] (G : WGraph W) {K n : ℝ}, 0 < K → 0 < n → G.CD K n → G.Connected →
        ∀ x y, G.resDist x y ≤ Real.pi * Real.sqrt (n / K)) ∧
      (∀ {W : Type} [Fintype W] [DecidableEq W] (G : WGraph W), G.CDInf 0 → ∀ {lam D : ℝ},
        0 < lam → G.Poincare lam → (∀ x y, 0 < G.w x y → G.m x ≤ D * G.w x y) →
        ∀ A : Finset W, 0 < vol G A → 2 * vol G A ≤ vol G Finset.univ →
          lam ≤ 16 * D * (cut G A / vol G A) ^ 2) ∧
      (∀ {W : Type} [Fintype W] (G : WGraph W) {K : ℝ}, IsGeodesicConvex G K → SatisfiesHWI G K) ∧
      (∀ {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank) {κ : ℝ},
        0 < κ → EntropicRicciGE (matroidBasisGraph M hr) κ →
        (matroidBasisGraph M hr).Connected →
        SatisfiesMLSI (basisDownUpKernel M hr) (basisUniformDist M) (2 * κ))) ∧
    -- (B) Four-barrier and escape-route synthesis (relativization, natural proofs, algebrization, PA)
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : PNP.GrandBarrierSynthesis.Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat) (w : PNP.GrandBarrierSynthesis.Word),
          w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) :=
  ⟨⟨ricci_curvature_buser_mlsi_atlas.1.1,
    ricci_curvature_buser_mlsi_atlas.2.1.2.1,
    ricci_curvature_buser_mlsi_atlas.2.2.1.1,
    ricci_curvature_buser_mlsi_atlas.2.2.2.1,
    erbarMaas_chenEldan_algv_bridge.1⟩,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1⟩

end FourPillarAtlasAndCapstone

end PNP.ErbarMaasEntropicRicciMLSICore
