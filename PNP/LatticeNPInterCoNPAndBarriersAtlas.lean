/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AR05FourierLatticeSmoothingCore
import PNP.GapSVPGapCVPInNPInterCoNPTheorem
import PNP.LatticeNonHardnessCollapseBarriersCore
import PNP.AvoidInAMIntersectCoAMTheorem
import PNP.BogdanovTrevisanBlackBoxBarrier
import PNP.BFTMAExpNotInPPolyTheorem
import PNP.BlackBoxCryptoSeparationsAtlas
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Lattice `NP ∩ coNP` / `AM ∩ coAM` Non-Hardness and Complexity Barriers Atlas

This atlas bridges the formalized lattice `NP ∩ coNP`, `NP ∩ coAM`, and non-`NP`-hardness barrier
stack (`PNP.AR05FourierLatticeSmoothingCore`, `PNP.GapSVPGapCVPInNPInterCoNPTheorem`,
`PNP.LatticeNonHardnessCollapseBarriersCore`) with the six core barrier anchors of the repository,
with zero direct `Mathlib` imports:

1. **Fourier Smoothing, Unsound Single-Point Falsifier Guard & `GMSS '99` (`Section 1`):**
   Unites Poisson Fourier smoothing (`ar05Functional_eq_dualCosExpect_of_poisson`,
   `hoeffding_empiricalSmoothing`), the cheating-prover falsifier guard
   (`single_point_check_unsound_cheating_prover`, `ar05_covariance_bounded_witness_sound`),
   `GMSS '99` (`gmss99_gapSVP2_reduces_to_gapCVP2`), `AR '05` (`gapSVP2_ar05_in_np_inter_conp`),
   `Peikert '08` (`peikert08_ellipsoidal_witness_sound_lp`), `GG '00`
   (`gg00_no_instance_balls_disjoint`), and `GMR '05` (`gapCRP_ar05_deep_hole_witness_sound`).
2. **`AVOID`, `AM ∩ coAM`, and `PH` Collapse Bridge (`PNP.AvoidInAMIntersectCoAMTheorem`, `Section 2`):**
   Connects lattice `NP`-hardness collapses (`promise_np_inter_conp_non_np_hard`,
   `promise_coam_non_np_hard`, `dkrsHr_strictly_below_gg00_and_ar05`) directly with
   `oneQuery_avoid_in_am_inter_coam`, `coNP_in_am_collapses_sigma2_pi2`, and
   `avoid_np_hard_collapses_ph`.
3. **Bogdanov–Trevisan & `MA_EXP ⊄ P/poly` Bridge (`PNP.BogdanovTrevisanBlackBoxBarrier`,
   `PNP.BFTMAExpNotInPPolyTheorem`, `Section 3`):**
   Pairs lattice `NP ∩ coNP` evasion of the Bogdanov–Trevisan non-adaptive black-box barrier
   (`np_inter_conp_evades_bogdanov_trevisan`, `satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly`)
   with the unconditional Buhrman–Fortnow–Thierauf separation (`bft_1998_maexp_not_subset_ppoly`).
4. **Black-Box Crypto, Natural Proofs & Choice-Free Barriers (`PNP.BlackBoxCryptoSeparationsAtlas`,
   `PNP.NaturalProofsBarrier`, `PNP.GrandBarrierSynthesis`, `Section 4`):**
   Packages all non-`Consistent Peano` lattice, cryptographic, Natural-Proofs, and 7-way
   equivalences without consistency hypotheses.
5. **Final `Peano` Consistency Capstone (`lattice_np_inter_conp_barriers_peano_capstone`, `Section 5`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this single
   closing theorem uniting the full lattice non-hardness atlas with `four_barrier_and_escape_route_synthesis`
   and `black_box_crypto_separations_peano_capstone`.
-/

set_option autoImplicit false

namespace PNP.LatticeNPInterCoNPAndBarriersAtlas

open PNP.AR05FourierLatticeSmoothingCore
open PNP.GapSVPGapCVPInNPInterCoNPTheorem
open PNP.LatticeNonHardnessCollapseBarriersCore
open PNP.AvoidInAMIntersectCoAMTheorem
open PNP.BogdanovTrevisanBlackBoxBarrier
open PNP.BFTMAExpNotInPPolyTheorem
open PNP.BlackBoxCryptoSeparationsAtlas
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Fourier Lattice Smoothing, `AR '05`, `Peikert '08`, `GG '00`, and `GMR '05` -/

/-- **Bridge 1 (`lattice_smoothing_and_containment_bridge`):**
Unites Module 1 (`AR05FourierLatticeSmoothingCore`) and Module 2 (`GapSVPGapCVPInNPInterCoNPTheorem`):
Poisson Fourier smoothing on `scaledIntLattice`, Banaszczyk tail bounds, the mandatory
single-point cheating-prover falsifier guard & covariance-bounded defense, `GMSS '99` disjunctive
reductions across `ℓ_2`/`ℓ_p`/`ℓ_∞`, `AR '05` `NP ∩ coNP`, `Peikert '08` ellipsoidal soundness,
`GG '00` ball disjointness, and `GMR '05` `GapCRP` deep-hole soundness. -/
theorem lattice_smoothing_and_containment_bridge :
    -- (1) Unconditional Poisson smoothing & Banaszczyk tail on scaledIntLattice:
    (∀ {n : Nat} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) (x : Fin n → ℝ),
      ar05Functional (scaledIntLattice n d hd) x = dualCosExpect (scaledIntLattice n d hd) x) ∧
    (∀ {n : Nat} (L : LatticePair n), HasScaledPoissonBound L →
      ∀ x : Fin n → ℝ, (∀ z : Fin n → ℤ, (n : ℝ) ≤ normSq (L.primal z - x)) →
      ar05Functional L x ≤ (1 / 4 : ℝ) ^ n) ∧
    -- (2) Single-point cheating-prover falsifier & covariance/Gaussian-smoothed defenses:
    (∀ {n N : Nat}, 0 < n → 0 < N → ∀ {τ : ℝ}, τ ≤ 1 →
      let L := scaledCubicLattice n 4 (by norm_num)
      let x₀ := cheatingTargetPt n
      let W_cheat : Fin N → (Fin n → ℝ) := fun _ => cheatingDualVec n
      ar05Functional L x₀ ≤ (1 / 4 : ℝ) ^ n ∧ τ ≤ empiricalSmoothing W_cheat x₀) ∧
    (∀ {n N : Nat}, 0 < N → ∀ (L : LatticePair n) (W : Fin N → (Fin n → ℝ)),
      (∀ i, ∃ m, W i = L.dual m) →
      ∀ {B d : ℝ}, 0 ≤ B →
      (∀ u, (∑ i : Fin N, (dot (W i) u) ^ 2) / (N : ℝ) ≤ B * normSq u) →
      ∀ {x : Fin n → ℝ}, (∃ z₀, normSq (L.primal z₀ - x) ≤ d ^ 2) →
      1 - 2 * Real.pi ^ 2 * B * d ^ 2 ≤ empiricalSmoothing W x) ∧
    -- (3) GMSS '99 reductions + Peikert '08 + GG '00 ball disjointness + GMR '05 soundness:
    (∀ (n : Nat) (γ : Nat → ℝ) (hγ : 1 ≤ γ n),
      PromiseInNPInterCoNP (GapCVP2 n γ hγ) → PromiseInNPInterCoNP (GapSVP2 n γ hγ)) ∧
    (∀ {n : Nat} {γ : Nat → ℝ} {hγ : 1 ≤ γ n} (inst : SVPInst n),
      (GapSVP2 n γ hγ).no inst → ∀ {r : ℝ}, 0 ≤ r → 2 * r ≤ γ n * inst.dist →
      ∀ {z₁ z₂ : Fin n → ℤ}, z₁ ≠ z₂ → ∀ y : Fin n → ℝ,
      ¬ (normSq (y - inst.lattice.primal z₁) ≤ r ^ 2 ∧
         normSq (y - inst.lattice.primal z₂) ≤ r ^ 2)) ∧
    (∀ {n N : Nat} (inst : CRPInst n),
      (GapCRP n ar05GapFactor (ar05GapFactor_ge_one n)).yes inst →
      ∀ (t : Fin n → ℝ) (m : Fin N → Fin n → ℤ),
      ¬ AR05DualWitnessPred ⟨inst.lattice, t, inst.dist, inst.dist_pos⟩ m) := by
  refine ⟨fun {_n} d hd x => scaledIntLattice_hasPoissonSmoothing d hd x,
    fun {_n} L hL x hfar => ar05Functional_far_le_quarter_pow L hL x hfar,
    fun {_n _N} hn hN {_τ} hτ => by
      have h := single_point_check_unsound_cheating_prover hn hN hτ
      exact ⟨h.2.2.1, h.2.2.2.2.2⟩,
    fun {_n _N} hN L W hDual {_B _d} hB hCov {_x} hClose =>
      ar05_covariance_bounded_witness_sound hN L W hDual hB hCov hClose,
    fun n γ hγ hCVP => gmss99_gapCVP2_np_inter_conp_implies_gapSVP2 n γ hγ hCVP,
    fun {_n _γ _hγ} inst hno {_r} hr h2r {_z₁ _z₂} hne y =>
      gg00_no_instance_balls_disjoint inst hno hr h2r hne y,
    fun {_n _N} inst hyes t m => gapCRP_ar05_deep_hole_witness_sound inst hyes t m⟩

/-! ## Section 2: `AVOID`, `AM ∩ coAM`, and Lattice Non-Hardness `PH` Collapse Bridge -/

/-- Extract total coverage over `BWord 5` from `c4Test_oneQuery_cover_decide` without
resynthesizing a `DecidablePred` over `Finset.univ.filter`. -/
private theorem c4Test_cover_all (y : PNP.AvoidDualGoldwasserSipserAMCore.BWord 5) :
    y ∈ PNP.AvoidDualGoldwasserSipserAMCore.rangeFinset
        PNP.AvoidDualGoldwasserSipserAMCore.c4Test ∨
      PNP.AvoidDualGoldwasserSipserAMCore.AvoidWitness
        PNP.AvoidDualGoldwasserSipserAMCore.c4Test y := by
  let _ : DecidableEq (PNP.AvoidDualGoldwasserSipserAMCore.BWord 5) :=
    PNP.AvoidDualGoldwasserSipserAMCore.instDecidableEqBWord 5
  have h := c4Test_oneQuery_cover_decide
  have hcard : Fintype.card (PNP.AvoidDualGoldwasserSipserAMCore.BWord 5) = 32 := by
    rw [PNP.AvoidDualGoldwasserSipserAMCore.bword_card]; rfl
  have huniv := Finset.eq_univ_of_card _ (h.trans hcard.symm)
  exact (Finset.mem_filter.mp (Finset.eq_univ_iff_forall.mp huniv y)).2

/-- **Bridge 2 (`lattice_avoid_am_coam_collapse_bridge`):**
Unites lattice non-`NP`-hardness (`promise_np_inter_conp_non_np_hard`, `promise_coam_non_np_hard`,
`dkrsHr_strictly_below_gg00_and_ar05`) directly with `PNP.AvoidInAMIntersectCoAMTheorem`
(`oneQuery_avoid_in_am_inter_coam`, `coNP_in_am_collapses_ph`, `avoid_np_hard_collapses_ph`). -/
theorem lattice_avoid_am_coam_collapse_bridge :
    -- (1) Universal `coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ` & `AVOID` non-NP-hardness:
    ((∀ {β : Type} (P : β → Prop), InNPBounded P → InCoAM P) →
      (∀ {β : Type} (Q : β → Prop), InCoNPBounded Q → InAM Q) ∧
      (∀ (k : Nat) {α : Type} (L : α → Prop),
        (InSigmaPK k L ∨ InPiPK k L) → InSigmaP2Bounded L ∧ InPiP2Bounded L)) ∧
    -- (2) Lattice `NP ∩ coNP` / `coAM` non-NP-hardness collapses PH:
    (∀ {α : Type} {Pr : PromiseProblem α},
      PromiseInNPInterCoNP Pr → IsPromiseNPHard Pr →
      (∀ (k : Nat) {β : Type} (L : β → Prop),
        (InSigmaPK k L ∨ InPiPK k L) → InNPBounded L ∧ InCoNPBounded L) ∧
      (∀ (k : Nat) {β : Type} (L : β → Prop),
        (InSigmaPK k L ∨ InPiPK k L) → InSigmaP2Bounded L ∧ InPiP2Bounded L)) ∧
    -- (3) 1-query `AVOID`-reducible problems unconditionally lie in `AM ∩ coAM`:
    (∀ {α : Type} {L : α → Prop}, OneQueryAvoidRed L → InAM L ∧ InCoAM L) ∧
    -- (4) Concrete `c4Test` `1`-query cover witness + `DKRS/HR < GG00 < AR05` phase boundary:
    ((∀ y : PNP.AvoidDualGoldwasserSipserAMCore.BWord 5,
        y ∈ PNP.AvoidDualGoldwasserSipserAMCore.rangeFinset
          PNP.AvoidDualGoldwasserSipserAMCore.c4Test ∨
        PNP.AvoidDualGoldwasserSipserAMCore.AvoidWitness
          PNP.AvoidDualGoldwasserSipserAMCore.c4Test y) ∧
     ∀ {c : ℝ}, 0 < c → ∀ {n : Nat},
      max 46656 (Nat.ceil (Real.exp (Real.exp (3 * c)))) ≤ n →
      dkrsHrHardnessFactor c n < gg00GapFactor n ∧ gg00GapFactor n < ar05GapFactor n) :=
  ⟨fun h => avoid_np_hard_collapses_ph h,
   fun {_α _Pr} h1 h2 => let h := promise_np_inter_conp_non_np_hard h1 h2; ⟨h.1, h.2.2⟩,
   fun {_α _L} R => let h := oneQuery_avoid_in_am_inter_coam R; ⟨h.2.1, h.2.2⟩,
   ⟨c4Test_cover_all,
    fun {_c} hc {_n} hn => dkrsHr_strictly_below_gg00_and_ar05 hc hn⟩⟩

/-! ## Section 3: Bogdanov–Trevisan Evasion & Unconditional `MA_EXP ⊄ P/poly` Bridge -/

/-- **Bridge 3 (`lattice_bogdanov_trevisan_and_bft_bridge`):**
Pairs lattice `NP ∩ coNP` evasion of Bogdanov–Trevisan (`np_inter_conp_evades_bogdanov_trevisan`)
and the `SAT` worst-to-average barrier (`satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly`) with
unconditional `MA_EXP ⊄ P/poly` (`bft_1998_maexp_not_subset_ppoly`,
`bft_1998_maexp_not_subset_fixed_poly_size`). -/
theorem lattice_bogdanov_trevisan_and_bft_bridge :
    -- (1) `NP ∩ coNP` unconditionally satisfies `InCoNPPoly ∧ InNPPoly` (evades BT barrier):
    (∀ L : PNP.ImpagliazzoFiveWorldsCore.Word → Bool,
      PNP.ImpagliazzoFiveWorldsCore.InNP L ∧ InCoNP L → InCoNPPoly L ∧ InNPPoly L) ∧
    -- (2) `SAT` has no smooth non-adaptive BB worst-to-avg reduction unless `SAT ∈ coNP/poly`:
    ((∃ (L' : PNP.ImpagliazzoFiveWorldsCore.Word → Bool)
        (D : PNP.ImpagliazzoFiveWorldsCore.PTimeSampler),
        PNP.ImpagliazzoFiveWorldsCore.InNP L' ∧
        SmoothNonAdaptiveBBReduction SATCertificate.satWord L' D) →
      InCoNPPoly SATCertificate.satWord ∧ InNPPoly SATCertificate.satWord) ∧
    -- (3) Unconditional `MA_EXP ⊄ P/poly` (`BFT '98`):
    (∃ L : PNP.ImpagliazzoFiveWorldsCore.Word → Bool,
      PNP.BFTNonrelativizingMAExpCore.InBM_MAExp L ∧
      ¬ PNP.BFTNonrelativizingMAExpCore.InPPoly L) ∧
    (∀ k : Nat, ∃ L : PNP.ImpagliazzoFiveWorldsCore.Word → Bool,
      PNP.BFTNonrelativizingMAExpCore.InBM_MAExp L ∧
      ¬ PNP.BFTNonrelativizingMAExpCore.InFixedPolySize L k) :=
  ⟨np_inter_conp_evades_bogdanov_trevisan,
   satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly,
   bft_1998_maexp_not_subset_ppoly,
   bft_1998_maexp_not_subset_fixed_poly_size⟩

/-! ## Section 4: Black-Box Crypto, Natural Proofs, and Unconditional Barrier Atlas Bridge -/

/-- **Bridge 4 (`lattice_crypto_natural_and_grand_unconditional_bridge`):**
Connects the non-`Consistent Peano` black-box cryptographic separations
(`bb_crypto_five_worlds_and_lhl_bridge`, `bb_crypto_and_gkrs_tfnp_bridge`,
`bb_crypto_and_natural_proofs_bridge`, `bb_crypto_and_grand_unconditional_bridge`),
Razborov–Rudich (`razborov_rudich_natural_proofs_barrier`, `firstHardTable_useful_yet_anti_large`),
and `GrandBarrierSynthesis` (`unconditional_constructive_separations_choice_free`,
`seven_way_not_inP_satWord_equivalence`) with lattice non-hardness. -/
theorem lattice_crypto_natural_and_grand_unconditional_bridge :
    -- (1) Impagliazzo's Five Worlds partition + OWF ↔ PKC + LHL (`BlackBoxCryptoSeparationsAtlas`):
    ((PNP.ImpagliazzoLevinFiveWorlds.Algorithmica ∨
      PNP.ImpagliazzoLevinFiveWorlds.Heuristica ∨
      PNP.ImpagliazzoLevinFiveWorlds.Pessiland ∨
      PNP.ImpagliazzoLevinFiveWorlds.Minicrypt ∨
      PNP.ImpagliazzoLevinFiveWorlds.Cryptomania) ∧
     (PNP.ImpagliazzoFiveWorldsCore.ExistsPKC → PNP.ImpagliazzoFiveWorldsCore.ExistsOWF)) ∧
    -- (2) Razborov–Rudich Natural Proofs & anti-largeness evasion (`NaturalProofsBarrier`):
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
     (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        UsefulAgainstBitSize (isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1))) ∧
    -- (3) Choice-free unconditional circuit lower bounds & 7-way `¬ InP satWord`:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ((¬ SATCertificate.InP SATCertificate.satWord) ↔
       (¬ SATCertificate.satExists.Evalb (M := Nat) ![]))) ∧
    -- (4) Concrete `AR '05` + `Peikert '08` `coNP` & `GMSS '99` non-hardness core:
    (∀ (n : Nat) (M : CVPInst n → Nat), BoxBoundedCVP n M →
      ∀ (N B : CVPInst n → Nat), AR05DualWitnessBounded n N B →
      PromiseInNPInterCoNP (GapSVP2 n ar05GapFactor (ar05GapFactor_ge_one n))) :=
  ⟨⟨bb_crypto_five_worlds_and_lhl_bridge.1.1, bb_crypto_five_worlds_and_lhl_bridge.1.2.1⟩,
   bb_crypto_and_natural_proofs_bridge.1,
   bb_crypto_and_grand_unconditional_bridge.1,
   fun n M hBox N B hSample => gapSVP2_ar05_in_np_inter_conp n M hBox N B hSample⟩

/-! ## Section 5: Final `Peano` Consistency Capstone -/

/-- **Final `Peano` Capstone (`lattice_np_inter_conp_barriers_peano_capstone`):**
Unites the complete lattice `NP ∩ coNP` / `AM ∩ coAM` non-hardness stack (`AR '05`, `Peikert '08`,
`GMSS '99`, `GG '00`, `GMR '05`, cheating-prover guard, `DKRS/Khot/HR` phase boundary, and
Bogdanov–Trevisan evasion) with all six complexity-theoretic barrier anchors
(`AvoidInAMIntersectCoAMTheorem`, `BogdanovTrevisanBlackBoxBarrier`,
`BFTMAExpNotInPPolyTheorem`, `BlackBoxCryptoSeparationsAtlas`, `NaturalProofsBarrier`, and
`GrandBarrierSynthesis`). `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is
isolated strictly to this closing theorem. -/
theorem lattice_np_inter_conp_barriers_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Lattice Fourier smoothing, falsifier guard, GMSS '99, and GG '00 disjointness:
    ((∀ {n N : Nat}, 0 < n → 0 < N → ∀ {τ : ℝ}, τ ≤ 1 →
        let L := scaledCubicLattice n 4 (by norm_num)
        let x₀ := cheatingTargetPt n
        let W_cheat : Fin N → (Fin n → ℝ) := fun _ => cheatingDualVec n
        ar05Functional L x₀ ≤ (1 / 4 : ℝ) ^ n ∧ τ ≤ empiricalSmoothing W_cheat x₀) ∧
     (∀ (n : Nat) (γ : Nat → ℝ) (hγ : 1 ≤ γ n),
        PromiseInNPInterCoNP (GapCVP2 n γ hγ) → PromiseInNPInterCoNP (GapSVP2 n γ hγ))) ∧
    -- (2) `NP ∩ coNP` / `AM ∩ coAM` non-`NP`-hardness collapse & `AVOID ⊆ AM ∩ coAM`:
    ((∀ {α : Type} {Pr : PromiseProblem α},
        PromiseInNPInterCoNP Pr → IsPromiseNPHard Pr →
        (∀ (k : Nat) {β : Type} (L : β → Prop),
          (InSigmaPK k L ∨ InPiPK k L) → InNPBounded L ∧ InCoNPBounded L) ∧
        (∀ (k : Nat) {β : Type} (L : β → Prop),
          (InSigmaPK k L ∨ InPiPK k L) → InSigmaP2Bounded L ∧ InPiP2Bounded L)) ∧
     (∀ {α : Type} {L : α → Prop}, OneQueryAvoidRed L → InAM L ∧ InCoAM L)) ∧
    -- (3) Bogdanov–Trevisan evasion + `MA_EXP ⊄ P/poly` (`BFT '98`):
    ((∀ L : PNP.ImpagliazzoFiveWorldsCore.Word → Bool,
        PNP.ImpagliazzoFiveWorldsCore.InNP L ∧ InCoNP L → InCoNPPoly L ∧ InNPPoly L) ∧
     (∃ L : PNP.ImpagliazzoFiveWorldsCore.Word → Bool,
        PNP.BFTNonrelativizingMAExpCore.InBM_MAExp L ∧
        ¬ PNP.BFTNonrelativizingMAExpCore.InPPoly L)) ∧
    -- (4) `BlackBoxCryptoSeparationsAtlas` & `GrandBarrierSynthesis` four-barrier Peano capstone:
    ((∀ U : PNP.RTV04.FiveWorldsUniverse,
        U.Algorithmica ∨ U.Heuristica ∨ U.Pessiland ∨ U.Minicrypt ∨ U.Cryptomania) ∧
     (¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
     (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![]))) ∧
     (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
       PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])) := by
  have h1 := lattice_smoothing_and_containment_bridge
  have h2 := lattice_avoid_am_coam_collapse_bridge
  have h3 := lattice_bogdanov_trevisan_and_bft_bridge
  have hbb := black_box_crypto_separations_peano_capstone
  have hgrand := four_barrier_and_escape_route_synthesis
  refine ⟨⟨h1.2.2.1, h1.2.2.2.2.1⟩, ⟨h2.2.1, h2.2.2.1⟩, ⟨h3.1, h3.2.2.1⟩,
    ⟨hbb.1.1, hbb.2.2.2.1, hbb.2.2.2.2.2, hgrand.2.2.2.2.2.2⟩⟩

end PNP.LatticeNPInterCoNPAndBarriersAtlas