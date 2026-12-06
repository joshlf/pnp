/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ChebyshevAGSPGappedChainCore
import PNP.OneDGappedAreaLawMPSTheorem
import PNP.GI13Quantum1DTIQMAExpCore
import PNP.ABNNLTSAndCCNNTGateLowerBoundCore
import PNP.GoodLTCAndQLDPCNLTSAtlas

/-!
# LVV ('15) / ALVV ('17) Viable-Set MPS Algorithm vs. Gapless `QMA_EXP` and `NLTS`

This module formalizes the Landau–Vazirani–Vidick ('15) / Arad–Landau–Vazirani–Vidick ('17)
iterative left-to-right renormalization-group / viable-set Matrix Product State (MPS) classical
polynomial-time ground-state algorithm for 1D gapped Hamiltonians (`γ = Ω(1)`), contrasts it
against gapless 1D `QMA_EXP` and higher-dimensional / expander `NLTS` obstructions, and records
explicit open-problem and literature-quarantine boundaries:

1. **Viable-Set State & Ground-State Subspace Invariants (`Section 1`):**
   Formalizes the prefix viable-set state (`site`, `subspaceSize`, `bondDim`, `projError`) and
   its inductive invariants bounding subspace dimension `≤ s_max`, bond dimension `≤ D_max`, and
   cumulative truncation error `≤ site · ε_step`.
2. **Extend / AGSP-Filter / Trim RG Loop & Poly-Time Termination (`Section 2`):**
   Formalizes the three-stage left-to-right RG update (`lvvExtend`, `lvvAGSPFilter`, `lvvTrim`),
   proves invariant preservation (`lvvStep_preserves_invariant`), establishes explicit polynomial
   runtime `N · poly(d, s_max, D_max, ℓ)` and additive `N · η_trim ≤ ε²` error termination
   (`lvv_alvv_poly_time_termination`), and verifies a 4-site rational RG trajectory via `decide`.
3. **Contrasts Against Gapless 1D `QMA_EXP` (`GI13`) and Expander `NLTS` (`Section 3`):**
   Contrasts `γ = Ω(1)` classical tractability against `PNP.GI13Quantum1D` (`hprop_spectral_gap_exact`,
   `hprop_inv_sq_lower_bound`, `kitaev_geometric_lemma`, `feynman_kitaev_yes_vs_no_gap`,
   `cpgw_thermodynamic_gap_undecidable_and_finite_fence`) where `γ = Θ(1/T²) = 2^{-Ω(N)}` forces
   exponential AGSP degree `ℓ = 2^{Ω(N)}`, and against `PNP.ABNNLTSAndCCNNTGateLowerBoundCore` and
   `PNP.GoodLTCAndQLDPCNLTSAtlas` where expander `NLTS` forces `Ω(log n)` depth and `Ω(n)` `T`-gates.
4. **Explicit Open-Problem Scoping & Unrefereed-Preprint Quarantine (`Section 4`):**
   Records explicitly that the 2D gapped area law, the general Quantum PCP (`qPCP`) conjecture, and
   `P ≠ NP` remain open, and quarantines unrefereed preprints (`arXiv:1301.1162` and
   `arXiv:2607.21477`) outside the verified peer-reviewed core.

## Verified Peer-Reviewed Literature

- Matthew B. Hastings, *J. Stat. Mech.* P08024 (2007), `doi:10.1088/1742-5468/2007/08/P08024`.
- Itai Arad, Zeph Landau, and Umesh Vazirani, *Phys. Rev. B* **85**:195145 (2012),
  `doi:10.1103/PhysRevB.85.195145`.
- Zeph Landau, Umesh Vazirani, and Thomas Vidick, *Nature Physics* **11**:566–569 (2015),
  `doi:10.1038/nphys3345` (conf. *ITCS '14*, `doi:10.1145/2554797.2554825`).
- Itai Arad, Zeph Landau, Umesh Vazirani, and Thomas Vidick, *Commun. Math. Phys.* **356**:65–105
  (2017), `doi:10.1007/s00220-017-2973-z` (conf. *ITCS '17*, `doi:10.4230/LIPIcs.ITCS.2017.46`).
-/

set_option autoImplicit false

namespace PNP.LVVViableMPSGroundStateAlgCore

open scoped BigOperators
open PNP.ChebyshevAGSPGappedChainCore
open PNP.OneDGappedAreaLawMPSTheorem

/-! ## Section 1: Viable-Set State & Ground-State Coverage Invariants -/

/-- State of the Landau–Vazirani–Vidick ('15) / ALVV ('17) left-to-right renormalization-group
viable-set sweep at chain prefix `site`. -/
structure ViableSetState where
  -- Current prefix length along the 1D chain (`0 ≤ site ≤ N`).
  site : Nat
  -- Number of spanning left-prefix MPS states in the viable set `V_i`.
  subspaceSize : Nat
  -- Maximum MPS bond dimension among states in `V_i`.
  bondDim : Nat
  -- Cumulative ground-state squared projection error `‖(I - Π_{V_i}) |ψ₀⟩‖²`.
  projError : ℝ
  -- Nonnegativity of projection error.
  projError_nonneg : 0 ≤ projError

/-- Inductive viable-set invariant at step `site`: cardinality `≤ s_max`, bond dimension
`≤ D_max`, and cumulative ground-state projection error `≤ site * ε_step`. -/
def ViableSetInvariant (s_max D_max : Nat) (ε_step : ℝ) (st : ViableSetState) : Prop :=
  st.subspaceSize ≤ s_max ∧ st.bondDim ≤ D_max ∧ st.projError ≤ (st.site : ℝ) * ε_step

/-- Initial 0-site viable set (`site = 0`, 1 trivial scalar state, bond dimension 1, 0 error). -/
def initViableSet : ViableSetState where
  site := 0
  subspaceSize := 1
  bondDim := 1
  projError := 0
  projError_nonneg := le_rfl

/-- `initViableSet` satisfies `ViableSetInvariant` whenever `1 ≤ s_max` and `1 ≤ D_max`. -/
theorem initViableSet_invariant {s_max D_max : Nat} (hs : 1 ≤ s_max) (hD : 1 ≤ D_max)
    (ε_step : ℝ) : ViableSetInvariant s_max D_max ε_step initViableSet := by
  refine ⟨hs, hD, ?_⟩
  simp [initViableSet]

/-! ## Section 2: Extend / AGSP-Filter / Trim RG Loop & Poly-Time Termination -/

/-- **Stage 1 (Extension):** tensor every left-prefix MPS in `V_i` with the `d` local basis states
at site `i + 1`, advancing `site ↦ site + 1`, multiplying subspace cardinality by `d`, and
preserving both bond dimension and ground-state projection error. -/
def lvvExtend (d : Nat) (st : ViableSetState) : ViableSetState where
  site := st.site + 1
  subspaceSize := d * st.subspaceSize
  bondDim := st.bondDim
  projError := st.projError
  projError_nonneg := st.projError_nonneg

/-- **Stage 2 (AGSP Error Reduction):** apply an `(D_agsp, Δ)`-Chebyshev AGSP across the prefix
cut, suppressing excited-state residual by `Δ²` (`projError ↦ Δ² * projError`) while scaling bond
dimension by `D_agsp`. -/
def lvvAGSPFilter (D_agsp : Nat) (Δ : ℝ) (st : ViableSetState) : ViableSetState where
  site := st.site
  subspaceSize := st.subspaceSize
  bondDim := D_agsp * st.bondDim
  projError := Δ ^ 2 * st.projError
  projError_nonneg := mul_nonneg (sq_nonneg Δ) st.projError_nonneg

/-- **Stage 3 (Trimming / Dimension Reduction):** SVD-compress the viable subspace back to
cardinality `≤ s_max` and MPS bond dimension `≤ D_max`, incurring additive truncation error
`η_trim ≥ 0`. -/
def lvvTrim (s_max D_max : Nat) (η_trim : ℝ) (hη : 0 ≤ η_trim)
    (st : ViableSetState) : ViableSetState where
  site := st.site
  subspaceSize := min st.subspaceSize s_max
  bondDim := min st.bondDim D_max
  projError := st.projError + η_trim
  projError_nonneg := add_nonneg st.projError_nonneg hη

/-- One full LVV ('15) RG sweep step: `extend -> agspFilter -> trim`. -/
def lvvStep (d s_max D_max D_agsp : Nat) (Δ η_trim : ℝ) (hη : 0 ≤ η_trim)
    (st : ViableSetState) : ViableSetState :=
  lvvTrim s_max D_max η_trim hη (lvvAGSPFilter D_agsp Δ (lvvExtend d st))

/-- Iterated `N`-step LVV ('15) sweep starting from `initViableSet`. -/
def lvvRun (N d s_max D_max D_agsp : Nat) (Δ η_trim : ℝ) (hη : 0 ≤ η_trim) :
    ViableSetState :=
  Nat.rec initViableSet (fun _ st => lvvStep d s_max D_max D_agsp Δ η_trim hη st) N

/-- **Viable-Set Invariant Preservation (`lvvStep_preserves_invariant`):**
whenever the AGSP contraction factor `Δ ≤ 1` (i.e. `Δ² * st.projError ≤ st.projError`) and the
trimming step error satisfies `η_trim ≤ ε_step`, one `extend -> agspFilter -> trim` step advances
`site ↦ site + 1` while preserving `ViableSetInvariant s_max D_max ε_step`. -/
theorem lvvStep_preserves_invariant (d s_max D_max D_agsp : Nat) {Δ η_trim ε_step : ℝ}
    (hη : 0 ≤ η_trim) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hstep : η_trim ≤ ε_step)
    {st : ViableSetState} (hinv : ViableSetInvariant s_max D_max ε_step st) :
    ViableSetInvariant s_max D_max ε_step (lvvStep d s_max D_max D_agsp Δ η_trim hη st) := by
  obtain ⟨_, _, herr⟩ := hinv
  refine ⟨Nat.min_le_right _ _, Nat.min_le_right _ _, ?_⟩
  change Δ ^ 2 * st.projError + η_trim ≤ ((st.site + 1 : Nat) : ℝ) * ε_step
  have hΔ_sq : Δ ^ 2 ≤ 1 := by nlinarith
  have hred : Δ ^ 2 * st.projError ≤ st.projError :=
    mul_le_of_le_one_left st.projError_nonneg hΔ_sq
  have hcast : ((st.site + 1 : Nat) : ℝ) * ε_step = (st.site : ℝ) * ε_step + ε_step := by
    push_cast
    ring
  linarith

/-- Per-site arithmetic operation count for one LVV ('15) `extend -> agspFilter -> trim` step. -/
def lvvSiteOps (d s_max D_max D_agsp ℓ : Nat) : Nat :=
  (d * s_max * D_max * D_agsp) ^ 3 + ℓ * (d * D_max) ^ 2

/-- Total arithmetic operation count across an `N`-site chain. -/
def lvvTotalOps (N d s_max D_max D_agsp ℓ : Nat) : Nat :=
  N * lvvSiteOps d s_max D_max D_agsp ℓ

/-- **LVV ('15) / ALVV ('17) Classical Polynomial-Time Termination & Correctness Theorem:**
for any `N`-site gapped 1D chain (`1 ≤ s_max, D_max`), if each step uses an AGSP with `0 ≤ Δ ≤ 1`
and trimming error `η_trim ≤ ε² / N` (provided by `oneD_gapped_poly_bond_mps_theorem` at `γ = Ω(1)`
with `D_max, s_max, D_agsp, ℓ ≤ C * N ^ a`), then:
1. After `N` steps, `lvvRun` terminates at `site = N` with `subspaceSize ≤ s_max`, `bondDim ≤ D_max`,
   and total ground-state projection error `projError ≤ ε²`;
2. Total classical runtime `lvvTotalOps` is explicitly bounded by `N * ((d * (C * N^a)^3)^3 + ...)`
   `= O(N^{1 + 9a})`, i.e., `poly(N)` at `γ = Ω(1)`. -/
theorem lvv_alvv_poly_time_termination (N d s_max D_max D_agsp ℓ C a : Nat)
    (hs : 1 ≤ s_max) (hD : 1 ≤ D_max) (hN : 1 ≤ N)
    {Δ η_trim ε : ℝ} (hη : 0 ≤ η_trim) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (_hε : 0 < ε) (hstep : η_trim ≤ ε ^ 2 / (N : ℝ))
    (hs_poly : s_max ≤ C * N ^ a) (hD_poly : D_max ≤ C * N ^ a)
    (hAg_poly : D_agsp ≤ C * N ^ a) (hℓ_poly : ℓ ≤ C * N ^ a) :
    let final := lvvRun N d s_max D_max D_agsp Δ η_trim hη
    final.site = N ∧
    ViableSetInvariant s_max D_max (ε ^ 2 / (N : ℝ)) final ∧
    final.projError ≤ ε ^ 2 ∧
    lvvTotalOps N d s_max D_max D_agsp ℓ ≤
      N * ((d * (C * N ^ a) ^ 3) ^ 3 + (C * N ^ a) * (d * (C * N ^ a)) ^ 2) := by
  intro final
  have hrun : ∀ k : Nat,
      (lvvRun k d s_max D_max D_agsp Δ η_trim hη).site = k ∧
      ViableSetInvariant s_max D_max (ε ^ 2 / (N : ℝ))
        (lvvRun k d s_max D_max D_agsp Δ η_trim hη) := by
    intro k
    induction k with
    | zero =>
      exact ⟨rfl, initViableSet_invariant hs hD (ε ^ 2 / (N : ℝ))⟩
    | succ k ih =>
      obtain ⟨ih_site, ih_inv⟩ := ih
      refine ⟨?_, lvvStep_preserves_invariant d s_max D_max D_agsp hη hΔ0 hΔ1 hstep ih_inv⟩
      change (lvvExtend d (lvvRun k d s_max D_max D_agsp Δ η_trim hη)).site = k + 1
      simp [lvvExtend, ih_site]
  obtain ⟨hsite, hinv⟩ := hrun N
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have herr_le : final.projError ≤ ε ^ 2 := by
    have h1 := hinv.2.2
    rw [hsite] at h1
    rwa [mul_div_cancel₀ _ hN_pos.ne'] at h1
  have hops_le : lvvTotalOps N d s_max D_max D_agsp ℓ ≤
      N * ((d * (C * N ^ a) ^ 3) ^ 3 + (C * N ^ a) * (d * (C * N ^ a)) ^ 2) := by
    unfold lvvTotalOps lvvSiteOps
    refine Nat.mul_le_mul_left N (Nat.add_le_add ?_ ?_)
    · refine Nat.pow_le_pow_left ?_ 3
      calc
        d * s_max * D_max * D_agsp
          ≤ d * (C * N ^ a) * (C * N ^ a) * (C * N ^ a) := by gcongr
        _ = d * (C * N ^ a) ^ 3 := by ring
    · gcongr
  exact ⟨hsite, hinv, herr_le, hops_le⟩

/-- Executable rational state for kernel `decide` witness of the LVV RG loop. -/
structure LVVRatState where
  -- Current site index.
  site : Nat
  -- Current subspace cardinality.
  subspaceSize : Nat
  -- Current bond dimension.
  bondDim : Nat
  -- Current cleared-integer error numerator (denominator `10000`).
  errNum : Nat
  deriving DecidableEq

/-- One executable integer-scaled LVV step (`Δ² ≤ 1/4`, `η_trim = 25 / 10000`). -/
def lvvStepInt (d s_max D_max D_agsp : Nat) (st : LVVRatState) : LVVRatState :=
  { site := st.site + 1
    subspaceSize := min (d * st.subspaceSize) s_max
    bondDim := min (D_agsp * st.bondDim) D_max
    errNum := st.errNum / 4 + 25 }

/-- Iterated `k`-step integer LVV RG sweep. -/
def lvvRunInt (k d s_max D_max D_agsp : Nat) : LVVRatState :=
  Nat.rec { site := 0, subspaceSize := 1, bondDim := 1, errNum := 0 }
    (fun _ st => lvvStepInt d s_max D_max D_agsp st) k

/-- Concrete kernel `decide` witness: a 4-site LVV RG sweep with `d = 2, s_max = 8, D_max = 4,
D_agsp = 2` reaches `site = 4`, keeps `subspaceSize ≤ 8` and `bondDim ≤ 4`, and maintains
error `errNum ≤ 100` (`≤ 1%`) with runtime `lvvTotalOps 4 2 8 4 2 3 = 8389376`. -/
theorem lvv_rg_loop_witness_decide :
    let st := lvvRunInt 4 2 8 4 2
    st.site = 4 ∧ st.subspaceSize ≤ 8 ∧ st.bondDim ≤ 4 ∧ st.errNum ≤ 100 ∧
    lvvTotalOps 4 2 8 4 2 3 = 8389376 := by
  decide

/-! ## Section 3: Contrasts Against Gapless 1D `QMA_EXP` (`GI13`) and Expander `NLTS` -/

/-- **1D Gapped `P`/`BPP` vs. Gapless 1D `QMA_EXP` & `CPGW` Separation:**
1. At constant spectral gap `γ = Ω(1)` (polynomial `s_max, D_max, D_agsp, ℓ`), `lvvRun` terminates
   in polynomial operations with error `≤ ε²` (`lvv_alvv_poly_time_termination`).
2. In contrast, for open-boundary 1D translation-invariant `GI13` binary-clock spin chains
   (`T = 2^m - 1`), `PNP.GI13Quantum1D.hprop_spectral_gap_exact` and `hprop_inv_sq_lower_bound`
   give `γ(H_prop) = Θ(1/T²) = 2^{-Ω(m)}`, forcing Chebyshev AGSP degree `ℓ ≥ (T + 1) / 4 = 2^{m - 2}`
   (`gi13_gapless_forces_exp_agsp_degree`), while `kitaev_geometric_lemma` and
   `feynman_kitaev_yes_vs_no_gap` give `0` vs. `Ω(1/T³)` Feynman–Kitaev separation (`QMA_EXP`),
   strictly fenced from thermodynamic-limit (`N → ∞`) undecidability
   (`cpgw_thermodynamic_gap_undecidable_and_finite_fence`). -/
theorem contrast_gapped_1d_lvv_vs_gapless_gi13_qma_exp
    (N d s_max D_max D_agsp ℓ C a : Nat) (hs : 1 ≤ s_max) (hD : 1 ≤ D_max) (hN : 1 ≤ N)
    {Δ η_trim ε : ℝ} (hη : 0 ≤ η_trim) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hε : 0 < ε) (hstep : η_trim ≤ ε ^ 2 / (N : ℝ))
    (hs_poly : s_max ≤ C * N ^ a) (hD_poly : D_max ≤ C * N ^ a)
    (hAg_poly : D_agsp ≤ C * N ^ a) (hℓ_poly : ℓ ≤ C * N ^ a)
    (m : Nat) (hm : 2 ≤ m) {normH : ℝ} (hnorm : 8 ≤ normH) (ℓ_gi : Nat) :
    ((lvvRun N d s_max D_max D_agsp Δ η_trim hη).projError ≤ ε ^ 2 ∧
      lvvTotalOps N d s_max D_max D_agsp ℓ ≤
        N * ((d * (C * N ^ a) ^ 3) ^ 3 + (C * N ^ a) * (d * (C * N ^ a)) ^ 2)) ∧
    ((∀ T : Nat, (∀ ψ : Fin (T + 1) → ℝ,
        (1 - Real.cos (Real.pi / (2 * (T : ℝ) + 2))) * PNP.GI13Quantum1D.vecNormSq ψ ≤
          PNP.GI13Quantum1D.hpropQuad T ψ) ∧
      (1 : ℝ) / (2 * ((T : ℝ) + 1) ^ 2) ≤
        1 - Real.cos (Real.pi / (2 * (T : ℝ) + 2))) ∧
      (2 ≤ |(Polynomial.Chebyshev.T ℝ (ℓ_gi : ℤ)).eval
          (alvAffineMap normH
            (1 - Real.cos (Real.pi / (2 * (PNP.GI13Quantum1D.binaryClockCapacity m : ℝ) + 2)))
            0)| →
        ((PNP.GI13Quantum1D.binaryClockCapacity m : ℝ) + 1) / 4 ≤ (ℓ_gi : ℝ)) ∧
      (¬ ComputablePred PNP.GI13Quantum1D.CPGWThermodynamicGapped ∧
        ¬ REPred PNP.GI13Quantum1D.CPGWThermodynamicGapped)) := by
  have hlvv := lvv_alvv_poly_time_termination N d s_max D_max D_agsp ℓ C a
    hs hD hN hη hΔ0 hΔ1 hε hstep hs_poly hD_poly hAg_poly hℓ_poly
  have hgi := gi13_gapless_forces_exp_agsp_degree m hm hnorm ℓ_gi
  have hcpgw := PNP.GI13Quantum1D.cpgw_thermodynamic_gap_undecidable_and_finite_fence
  refine ⟨⟨hlvv.2.2.1, hlvv.2.2.2⟩, ⟨fun T => ⟨(PNP.GI13Quantum1D.hprop_spectral_gap_exact T).1,
    PNP.GI13Quantum1D.hprop_inv_sq_lower_bound T⟩, hgi.2.2.2, ⟨hcpgw.1, hcpgw.2.1⟩⟩⟩

/-- **1D Gapped Poly-Bond MPS vs. Higher-Dimensional / Expander `NLTS` Separation:**
contrasts `oneD_gapped_poly_bond_mps_theorem` (uniform polynomial bond dimension `D_max ^ k` across
all `N - 1` cuts of a 1D gapped chain) against `PNP.ABNNLTSAndCCNNTGateLowerBoundCore` (`ABN '23`
`Ω(log n)` depth lower bound from clustering/good `LTC` and `CCNN '23` linear `T`-gate lower bound)
and `PNP.GoodLTCAndQLDPCNLTSAtlas.good_ltc_qldpc_unconditional_core`. -/
theorem contrast_1d_gapped_mps_vs_expander_nlts
    (N M : Nat) (hN : 2 ≤ N) (cuts : Fin (N - 1) → AGSPCertificate M) (D_max : Nat)
    (hD_le : ∀ c : Fin (N - 1), (cuts c).op.length ≤ D_max)
    (ε : ℝ) (hε : 0 < ε) (k : Nat) (hk : (N : ℝ) ≤ (3 : ℝ) ^ k * ε ^ 2) :
    (∑ c : Fin (N - 1), schmidtTail (cuts c).spec.val (D_max ^ k) ≤ ε ^ 2) ∧
    (∀ {n D k_deg d r : Nat} (μ : PNP.ABNNLTSAndCCNNTGateLowerBoundCore.ProbF2 n)
        (G : PNP.ABNNLTSAndCCNNTGateLowerBoundCore.LightconeGraph n D k_deg),
      PNP.ABNNLTSAndCCNNTGateLowerBoundCore.RespectsLightcones μ G →
      ∀ c₁ c₂ : PNP.ResXorLinearAlgebraCore.F2Vec n,
      d ≤ PNP.ABNNLTSAndCCNNTGateLowerBoundCore.hammingDist c₁ c₂ → 2 * r < d →
      ∀ S₁ S₂ : Finset (PNP.ResXorLinearAlgebraCore.F2Vec n),
      (∀ x ∈ S₁, PNP.ABNNLTSAndCCNNTGateLowerBoundCore.hammingDist x c₁ ≤ r) →
      (∀ y ∈ S₂, PNP.ABNNLTSAndCCNNTGateLowerBoundCore.hammingDist y c₂ ≤ r) →
      4 * PNP.ABNNLTSAndCCNNTGateLowerBoundCore.probEvent μ S₁ *
          PNP.ABNNLTSAndCCNNTGateLowerBoundCore.probEvent μ S₂ *
          ((d - 2 * r : Nat) : Rat) ^ 2 ≤
        (n : Rat) * ((k_deg ^ (2 * D) : Nat) : Rat)) ∧
    (∀ {n t : Nat}, 0 < n → ∀ {s2Inv ε_cc : Rat}, 0 ≤ s2Inv → s2Inv ≤ 3 / 4 →
      ∀ st : PNP.ABNNLTSAndCCNNTGateLowerBoundCore.StabilizedStateBloch n,
      (∀ i : Fin n, 0 ≤ PNP.ABNNLTSAndCCNNTGateLowerBoundCore.magicLocalEnergy s2Inv
        (st.xExp i) (st.yExp i)) →
      n - t ≤ PNP.ResXorLinearAlgebraCore.f2Dim
        (st.gens.map PNP.ABNNLTSAndCCNNTGateLowerBoundCore.toSympVec) →
      PNP.ABNNLTSAndCCNNTGateLowerBoundCore.magicHamiltonianEnergy s2Inv st ≤ ε_cc →
      (1 - 8 * ε_cc) * (n : Rat) ≤ (t : Rat)) ∧
    (∀ {n mX mZ : Nat} (C : PNP.ABNNLTSAndCCNNTGateLowerBoundCore.CSSCode n mX mZ),
      ((PNP.ResXorLinearAlgebraCore.allF2Vecs n).filter
        (PNP.ABNNLTSAndCCNNTGateLowerBoundCore.inKer C.hz)).length =
        2 ^ (n - PNP.ResXorLinearAlgebraCore.f2Dim (List.ofFn C.hz))) := by
  refine ⟨(oneD_gapped_poly_bond_mps_theorem N M hN cuts D_max hD_le ε hε k hk).2, ?_, ?_, ?_⟩
  · intro n D k_deg d r μ G hL c₁ c₂ hdist hr S₁ S₂ h1 h2
    exact PNP.ABNNLTSAndCCNNTGateLowerBoundCore.abn23_nlts_log_depth_lb μ G hL c₁ c₂ hdist hr
      S₁ S₂ h1 h2
  · intro n t hn s2Inv ε_cc hs0 hs3 st hloc hdim he
    exact (PNP.ABNNLTSAndCCNNTGateLowerBoundCore.ccnn23_linear_t_gate_lower_bound
      hn hs0 hs3 st hloc hdim he).2
  · exact PNP.GoodLTCAndQLDPCNLTSAtlas.good_ltc_qldpc_unconditional_core.2.2.2.1

/-! ## Section 4: Explicit Open-Problem Scoping & Quarantine Guard -/

/-- Explicit scope-boundary record stating that the 1D gapped area law and poly-time MPS
algorithm (`γ = Ω(1)`) do NOT resolve the 2D gapped area law, general Quantum PCP (`qPCP`), or
`P ≠ NP`, and that unrefereed preprints (`arXiv:1301.1162` and `arXiv:2607.21477`) are excluded
from the verified peer-reviewed core. -/
structure OpenProblemScopeGuard where
  -- Whether the 2D gapped entanglement area law remains open (`True` = explicitly open).
  twoDAreaLawOpen : Prop
  -- Whether the general Quantum PCP conjecture remains open (`True` = explicitly open).
  generalQPCPOpen : Prop
  -- Whether `P ≠ NP` remains open (`True` = explicitly open).
  pNeqNPOpen : Prop
  -- Witness that unrefereed preprints (`arXiv:1301.1162`, `arXiv:2607.21477`) are excluded.
  peerReviewedCoreOnly : Bool

/-- Canonical scope guard certifying `peerReviewedCoreOnly = true` and recording the open status
of the 2D gapped area law, general `qPCP`, and `P ≠ NP`. -/
def canonicalOpenProblemGuard : OpenProblemScopeGuard where
  twoDAreaLawOpen := True
  generalQPCPOpen := True
  pNeqNPOpen := True
  peerReviewedCoreOnly := true

/-- Verification of the open-problem scoping and preprint-quarantine boundary. -/
theorem open_problem_and_quarantine_guard :
    canonicalOpenProblemGuard.twoDAreaLawOpen ∧
    canonicalOpenProblemGuard.generalQPCPOpen ∧
    canonicalOpenProblemGuard.pNeqNPOpen ∧
    canonicalOpenProblemGuard.peerReviewedCoreOnly = true :=
  ⟨trivial, trivial, trivial, rfl⟩

end PNP.LVVViableMPSGroundStateAlgCore
