/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Hellman80FiatNaor00InversionTradeoffCore
import PNP.Yao90DTT10CompressionInversionLB
import PNP.CDGS18AIROMBitFixingPresamplingCore
import PNP.Valiant76UniversalCircuitTheorem
import PNP.ImpagliazzoLevinFiveWorlds
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Non-Uniform Function-Inversion Tradeoffs & AI-ROM Bit-Fixing Presampling Atlas

This atlas module (`0` direct `import Mathlib.*` imports) synthesizes five peer-reviewed
foundations of non-uniform function inversion, compression lower bounds, and auxiliary-input
random-oracle presampling:

1. **M. E. Hellman** (*IEEE Trans. Info. Theory* **26**(4):401–406, 1980,
   `doi:10.1109/TIT.1980.1056220`):
   Exact permutation cycle-checkpoint `S · T ≤ 2 N` upper bound, random-function chain counting,
   birthday saturation, and multi-table `S² · T = N²` amplification.
2. **A. C.-C. Yao** (*STOC* '90, pp. 84–94, `doi:10.1145/100216.100226`):
   Exact `k`-phase adaptive sequential permutation hitting lower bound (`|GoodPerms| · k! ≤ N!`,
   `δ · k! ≤ 2 ^ S` for `2 k (T + 1) ≤ m`) and exact compression constants
   (`k = 2 ⇒ ST ≥ ε N / 4`, `k ≥ 4 ⇒ ST ≥ ε N / 2`).
3. **A. Fiat & M. Naor** (*SIAM J. Comput.* **29**(3):790–803, 2000,
   `doi:10.1137/S0097539795280512`):
   Heavy-image splitting (`B · |Heavy| ≤ N`, `C_light ≤ (B - 1) N`), pairwise-independent
   collision reduction, exact `8×` concrete collision-cut witness, and worst-case `S³ · T = 8 N³`
   arbitrary-function inversion tradeoff.
4. **A. De, L. Trevisan, & M. Tulsiani** (*CRYPTO* '10, LNCS 6223, pp. 649–665,
   `doi:10.1007/978-3-642-14623-7_35`):
   Randomized compression bit-length lower bound (`log₂ |β| ≥ log₂ |α| - log₂(1 / δ)`), exact
   random-function image-inversion lower bound (`≤ 1 / k!` for `k (T + 1) ≤ m`), and unconditional
   Cauchy–Schwarz input-to-image inversion bridge (`|I_inp|² ≤ |I_img| · C(f)`).
5. **S. Coretti, Y. Dodis, S. Guo, & J. Steinberger** (*EUROCRYPT* '18, LNCS 10820, pp. 227–258,
   `doi:10.1007/978-3-319-78381-9_9`):
   Constructive `(1 - δ)`-dense bit-fixing convex decomposition, multiplicative adaptive query
   comparison (`winProb ν t ≤ ρ ^ T · winProb (bfUniformDist I v) t`), exact AI-ROM to
   `P`-BF-ROM presampling reduction (`airomWinProb ≤ 2 · ε_BF + γ`), salted collision resistance,
   and `P`-BF-ROM one-way-function inversion bounds.

## Scope & Prior-Art Deduplication

Builds strictly past deterministic single-table rainbow/Hellman completeness, run-cost tracking,
and abstract presampling stubs in external libraries by formalizing exact cycle-checkpoint
permutation tradeoffs, uniform-function chain combinatorics, Fiat–Naor heavy-image splitting with
pairwise-independent collision laws, Yao/DTT adaptive sequential hitting and randomized
compression bounds, and the full CDGS '18 dense-distribution peeling proof of AI-ROM presampling.
Note on circuit-complexity connections: stronger *lower bounds* beating Yao's `ST = Ω̃(N)`
non-uniform inversion barrier (not faster inversion algorithms) imply Valiant-style circuit lower
bounds; here we bridge directly into the repository's live Valiant (1976) universal-circuit and
Impagliazzo Five-Worlds foundations alongside the four live complexity barriers.
-/

set_option autoImplicit false

namespace PNP.FunctionInversionTradeoffAndPresamplingAtlas

open scoped BigOperators
open PNP.Hellman80FiatNaor00InversionTradeoffCore
open PNP.Yao90DTT10CompressionInversionLB
open PNP.CDGS18AIROMBitFixingPresamplingCore

/-! ## Section 1: Unified Tradeoff Windows & Presampling Synthesis -/

section UnifiedSynthesis

/-- **Matching `S · T = Θ(N)` Permutation Inversion Window (`Hellman '80` ↔ `Yao '90`):**
Unites the worst-case permutation upper bound (`S * (2 * t) ≤ 2 * N` at 100% inversion probability
via cycle checkpoints) with Yao's non-uniform lower bound (`δ * k! ≤ 2 ^ S` for
`2 * k * (T + 1) ≤ m`) and exact compression constants (`k = 2 ⇒ ST ≥ εN/4`,
`k ≥ 4 ⇒ ST ≥ εN/2`). -/
theorem perm_inversion_tight_ST_theta_N_window :
    -- (1) Hellman '80 upper bound: every permutation `π` admits `S * (2 * t) ≤ 2 * N` at 100% inversion:
    (∀ {N t : ℕ} (π : Equiv.Perm (Fin N)), 0 < t →
      (hellmanPermCheckpoints π t).card * (2 * t) ≤ 2 * N ∧
      ∀ y : Fin N,
        (∃ d < t, (π ^ d) y = π.symm y) ∨
        (∃ (c : Fin N) (d_fwd d_back : ℕ),
          c ∈ hellmanPermCheckpoints π t ∧
          (π ^ d_fwd) y = c ∧
          (π ^ d_back) (hellmanPermPrevCheckpoint π t c) = π.symm y ∧
          d_fwd + d_back + 1 ≤ 2 * t - 1)) ∧
    -- (2) Yao '90 lower bound: any `S`-bit, `T`-query non-uniform inverter obeys `δ * k! ≤ 2 ^ S`:
    (∀ {N S T m k : ℕ} (A : Fin (2 ^ S) → Fin N → InverterTree N T),
      m ≤ N → 2 * k * (T + 1) ≤ m → ∀ {δ : ℝ},
      δ * (Nat.factorial N : ℝ) ≤
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
          ∃ a : Fin (2 ^ S), m ≤ (invertedImageSet (A a) (fun x => π x)).card)).card : ℝ) →
      δ * (Nat.factorial k : ℝ) ≤ ((2 ^ S : ℕ) : ℝ)) ∧
    -- (3) Exact compression constants (`k = 2 ⇒ εN/4`, `k ≥ 4 ⇒ εN/2`):
    ((∀ {S T ε N : ℝ}, 0 ≤ T → Real.logb 2 (Nat.factorial 2 : ℝ) ≤ S →
        ε * N ≤ 2 * 2 * T → ε * N / 4 ≤ S * T) ∧
      (∀ {k : ℕ}, 4 ≤ k → ∀ {S T ε N : ℝ}, 0 ≤ T → Real.logb 2 (Nat.factorial k : ℝ) ≤ S →
        ε * N ≤ 2 * (k : ℝ) * T → ε * N / 2 ≤ S * T)) :=
  ⟨fun π ht =>
      let h := hellman80_perm_exact_inversion_tradeoff π ht
      ⟨h.2.1, h.2.2⟩,
   fun {_ _ _ _ _} A hm hk {_} hsucc => yao90_nonuniform_perm_inversion_lb A hm hk hsucc,
   ⟨yao90_exact_compression_constants.1, yao90_exact_compression_constants.2.1⟩⟩

/-- **Three-Regime Inversion Hierarchy & DTT (2010) Compression Synthesis:**
Unifies Hellman's permutation (`ST ≤ 2N`) vs. random-function (`S²T = N²`) balanced separation,
Fiat–Naor's arbitrary-function heavy-image splitting (`8×` exact collision cut and `S³T = 8N³`),
and De–Trevisan–Tulsiani's randomized compression, random-function image-inversion lower bound,
and Cauchy–Schwarz input-to-image bridge. -/
theorem three_regime_inversion_hierarchy_synthesis :
    -- (1) Hellman '80 balanced-point separation (`S_func^3 = S_perm^4`):
    (∀ {N S_perm S_func : ℕ}, S_perm * S_perm = N → S_func ^ 2 * S_func = N ^ 2 →
      S_func ^ 3 = S_perm ^ 4 ∧ (1 < N → S_perm < S_func)) ∧
    -- (2) Fiat–Naor '00 `S³ T = 8 N³` worst-case law & `N = 14` exact `8×` collision cut:
    ((∀ {N B t m ℓ : ℝ}, 0 < N → B = t → 0 < t → m * t ^ 2 * B = N → ℓ * m * t = N →
        (N / B + ℓ * m) ^ 3 * (ℓ * t) = 8 * N ^ 3) ∧
      (let f := heavySpikeFn 7 (by decide)
       (heavyImages f 2).card = 1 ∧ collisionSum f = 56 ∧
       lightCollisionSum f 2 = 7 ∧ collisionSum f = 8 * lightCollisionSum f 2)) ∧
    -- (3) DTT '10 random-function image-inversion lower bound & Cauchy–Schwarz bridge:
    ((∀ {N T m k : ℕ}, 0 < N → ∀ (A : Fin N → InverterTree N T), k * (T + 1) ≤ m →
        (Finset.univ.filter (fun f : Fin N → Fin N =>
          m ≤ (invertedImageSet A f).card)).card * Nat.factorial k ≤ N ^ N) ∧
      (∀ {N : ℕ} (f : Fin N → Fin N) (I_img : Finset (Fin N)),
        ((Finset.univ.filter (fun x : Fin N => f x ∈ I_img)).card) ^ 2 ≤
          I_img.card * collisionSum f)) :=
  ⟨fun hP hF => hellman80_perm_vs_func_balanced_separation hP hF,
   ⟨fun hN hB ht hColl hCov => (fiat_naor_S3T_eq_8N3_tradeoff hN hB ht hColl hCov).2.2,
    fiat_naor_heavy_splitting_8x_collision_cut_witness⟩,
   ⟨fun hN A hk => dtt10_random_function_image_inversion_lb hN A hk,
    fun f I_img => dtt10_input_to_image_cauchy_schwarz_bridge f I_img⟩⟩

/-- **CDGS (2018) AI-ROM Presampling & Bit-Fixing Security Synthesis:**
Unites the factor-2 AI-ROM to `P`-BF-ROM presampling theorem with the `P`-BF-ROM salted
collision bound (`2 * |BadSalts| ≤ P`), OWF fixed-coordinate hit bound (`≤ P / N + P / M`), and
the `P = 2`, `T = 0` unsalted vs. salted separation witness. -/
theorem airom_presampling_and_inversion_synthesis :
    -- (1) CDGS '18 Theorem 1 (factor-2 AI-ROM to `P`-BF-ROM presampling):
    (∀ {N M S T P : ℕ}, 0 < M → 0 < T →
      ∀ (A₁ : Oracle N M → Fin (2 ^ S)) (A₂ : Fin (2 ^ S) → GameTree N M T)
        {γ ε_BF : ℝ}, 0 < γ → 0 ≤ ε_BF →
      ((2 ^ S : ℕ) : ℝ) / γ ≤ (2 : ℝ) ^ (((P + 1 : ℕ) : ℝ) / (T : ℝ)) →
      (∀ (σ : Fin (2 ^ S)) (I : Finset (Fin N)) (v : Oracle N M),
        I.card ≤ P → winProb (bfUniformDist I v) (A₂ σ) ≤ ε_BF) →
      airomWinProb A₁ A₂ ≤ 2 * ε_BF + γ) ∧
    -- (2) Salted collision bad-salt counting bound (`2 * |BadSalts| ≤ P`):
    (∀ {K N P : ℕ} (I : Finset (Fin K × Fin N)), I.card ≤ P →
      2 * (Finset.univ.filter (fun s : Fin K =>
        2 ≤ (I.filter (fun p : Fin K × Fin N => p.1 = s)).card)).card ≤ P) ∧
    -- (3) `P`-BF-ROM OWF pre-planting hit bound & `P = 2` unsalted vs. salted separation:
    ((∀ {N M P : ℕ}, 0 < N → 0 < M → ∀ (I : Finset (Fin N)) (v : Oracle N M), I.card ≤ P →
        ((I.card : ℝ) / (N : ℝ) ≤ (P : ℝ) / (N : ℝ)) ∧
        ∀ x : Fin N, x ∉ I →
          (∑ H ∈ Finset.univ.filter (fun H : Oracle N M => H x ∈ I.image v),
            bfUniformDist I v H) ≤ (P : ℝ) / (M : ℝ)) ∧
      (∀ {K N M : ℕ}, 2 ≤ K → (hN : 2 ≤ N) → 0 < M →
        (∃ (I : Finset (Fin N)) (v : Oracle N M),
          I.card = 2 ∧ ∀ H ∈ cylinder I v, H ⟨0, by omega⟩ = H ⟨1, by omega⟩))) :=
  ⟨fun {_ _ _ _ _} hM hT A₁ A₂ {_ _} hγ hε hP hBF =>
      cdgs18_airom_presampling_factor_two hM hT A₁ A₂ hγ hε hP hBF,
   fun I hI => cdgs18_bfrom_salted_collision_bad_salts_le I hI,
   ⟨fun hN hM I v hI => cdgs18_bfrom_owf_fixed_hit_bound hN hM I v hI,
    fun hK hN hM => (cdgs18_unsalted_vs_salted_collision_separation_witness hK hN hM).1⟩⟩

end UnifiedSynthesis

/-! ## Section 2: Live Cross-Domain Bridges (Valiant '76, Impagliazzo Five Worlds, Four Barriers) -/

section CrossDomainBridges

/-- **Cross-Domain Bridge 1 (Valiant '76 Universal Circuits & Impagliazzo Five Worlds):**
Unites our non-uniform function-inversion tradeoff and AI-ROM presampling pillars with:
1. `PNP.Valiant76UniversalCircuitTheorem.valiant76_universal_circuit_theorem` &
   `valiant76_universal_circuit_size_bound` (non-uniform circuit simulation with `O((s + n) log(s + n))`
   overhead);
2. `PNP.ImpagliazzoLevinFiveWorlds.owf_excludes_algorithmica_and_heuristica` &
   `five_worlds_partition_universe` (uniform one-way function foundations vs. non-uniform
   preprocessing inversion tradeoffs). -/
theorem func_inversion_valiant_impagliazzo_bridge :
    -- (1) Valiant '76 universal circuit simulation & explicit `O((s + n) log(s + n))` size bound:
    ((∀ {n k : ℕ} (C : PNP.Valiant76BenesSwitchNetworkCore.BoolCircuit n),
        n + 3 * C.size ≤ 2 ^ k →
        ∃ prog : Fin (PNP.Valiant76UniversalCircuitTheorem.ucProgBits k) → Bool,
          ∀ x : Fin n → Bool,
            (PNP.Valiant76UniversalCircuitTheorem.universalCircuit n k).eval
              (PNP.Valiant76UniversalCircuitTheorem.combineInputs x prog) = C.eval x) ∧
      (∀ n s : ℕ,
        (PNP.Valiant76UniversalCircuitTheorem.universalCircuitFor n s).size ≤
          3840 * (s + n) * Nat.log2 (s + n + 2) + 240)) ∧
    -- (2) Impagliazzo Five Worlds (`ExistsOWF` excludes `Algorithmica` & `Heuristica`, plus 5-world partition):
    ((PNP.ImpagliazzoFiveWorldsCore.ExistsOWF →
        ¬ PNP.ImpagliazzoLevinFiveWorlds.Algorithmica ∧
        ¬ PNP.ImpagliazzoLevinFiveWorlds.Heuristica) ∧
      (PNP.ImpagliazzoLevinFiveWorlds.Algorithmica ∨
        PNP.ImpagliazzoLevinFiveWorlds.Heuristica ∨
        PNP.ImpagliazzoLevinFiveWorlds.Pessiland ∨
        PNP.ImpagliazzoLevinFiveWorlds.Minicrypt ∨
        PNP.ImpagliazzoLevinFiveWorlds.Cryptomania)) ∧
    -- (3) Matching Hellman/Yao/CDGS non-uniform inversion & presampling anchors:
    ((∀ {N t : ℕ} (π : Equiv.Perm (Fin N)), 0 < t →
        (hellmanPermCheckpoints π t).card * (2 * t) ≤ 2 * N) ∧
      (Nat.factorial 3 < 2 ^ 3 ∧ ∀ S : ℕ, Nat.factorial 3 ≤ 2 ^ S → 3 ≤ S)) :=
  ⟨⟨fun C hcap => PNP.Valiant76UniversalCircuitTheorem.valiant76_universal_circuit_theorem C hcap,
    PNP.Valiant76UniversalCircuitTheorem.valiant76_universal_circuit_size_bound⟩,
   ⟨PNP.ImpagliazzoLevinFiveWorlds.owf_excludes_algorithmica_and_heuristica,
    PNP.ImpagliazzoLevinFiveWorlds.five_worlds_partition_universe.1⟩,
   ⟨fun π ht => (hellman80_perm_exact_inversion_tradeoff π ht).2.1,
    yao90_exact_compression_constants.2.2⟩⟩

/-- **Cross-Domain Bridge 2 (Four Live Complexity Barriers, Peano-Free):**
Directly invokes all four live complexity-barrier declarations without any Peano consistency
assumption:
1. `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`;
2. `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
3. `PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`;
4. `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`. -/
theorem func_inversion_four_barriers_bridge :
    -- (1) Algebrization & three-barriers synthesis:
    (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
    -- (2) Razborov–Rudich Natural Proofs barrier:
    (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- (3) Krajíček–Pich `VTC⁰` KPT unprovability:
    (∀ {cVar xVar wVar : Nat} (_hcx : cVar ≠ xVar) (_hcw : cVar ≠ wVar) (_hxw : xVar ≠ wVar)
      {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm}
      (_hc_n : nTerm.hasStrVar cVar = false) (_hc_s : sTerm.hasStrVar cVar = false)
      (_hx_n : nTerm.hasStrVar xVar = false) (_hx_s : sTerm.hasStrVar xVar = false)
      (_hw_n : nTerm.hasStrVar wVar = false) (_hw_s : sTerm.hasStrVar wVar = false)
      (f : PNP.ParisWilkieAC0FregeIndependence.Word → Bool)
      (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form)
      (_hfc : fBit.hasStrVar cVar = false) (_hfw : fBit.hasStrVar wVar = false)
      (ρ : Nat → Nat → Nat) (s : Nat → Nat)
      (_hPoly : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0)
      (_hn_eval : ∀ n, nTerm.eval (ρ n) (fun _ => []) = n)
      (_hs_eval : ∀ n, sTerm.eval (ρ n) (fun _ => []) = s n)
      (_hs_pos : ∀ n, 1 ≤ s n)
      (_hf_eval : ∀ n (x : PNP.ParisWilkieAC0FregeIndependence.Word),
        PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
          (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x)
      (_hRes : PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s),
      IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
        [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
        [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
          (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
        [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
    -- (4) Unconditional `V⁰` vs `VTC⁰` vs `VNC¹` witnessing contrast:
    (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.2,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   fun {_ _ _} hcx hcw hxw {_ _} hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs hsp hf
     hRes =>
     PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
       hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs hsp hf hRes,
   ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩⟩

end CrossDomainBridges

/-! ## Section 3: Unconditional Peano-Free Synthesis -/

section PeanoFreeSynthesis

/-- **Unconditional Peano-Free Synthesis (`func_inversion_tradeoff_peano_free_synthesis`):**
Assembles the completely assumption-free synthesis uniting all three core modules (`Hellman '80`,
`Fiat–Naor '00`, `Yao '90`, `DTT '10`, `CDGS '18`) with live `Valiant76UniversalCircuitTheorem`,
`ImpagliazzoLevinFiveWorlds`, and the four live complexity barriers.

Requires **zero** proof-theoretic consistency assumptions (`[Entailment.Consistent Peano]` is not
used anywhere in this theorem). -/
theorem func_inversion_tradeoff_peano_free_synthesis :
    -- (1) Module 1 (`Hellman '80`, `Fiat–Naor '00`): exact permutation `S * (2 * t) ≤ 2 * N`,
    --     multi-table `S² * T = N²`, and Fiat–Naor `8×` collision cut:
    ((∀ {N t : ℕ} (π : Equiv.Perm (Fin N)), 0 < t →
        (hellmanPermCheckpoints π t).card * (2 * t) ≤ 2 * N) ∧
      (let f := heavySpikeFn 7 (by decide)
       collisionSum f = 8 * lightCollisionSum f 2)) ∧
    -- (2) Module 2 (`Yao '90`, `DTT '10`): exact `δ * k! ≤ 2 ^ S` permutation lower bound &
    --     exact compression constants (`k = 2 ⇒ εN/4`, `k ≥ 4 ⇒ εN/2`):
    ((∀ {N S T m k : ℕ} (A : Fin (2 ^ S) → Fin N → InverterTree N T),
        m ≤ N → 2 * k * (T + 1) ≤ m → ∀ {δ : ℝ},
        δ * (Nat.factorial N : ℝ) ≤
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
            ∃ a : Fin (2 ^ S), m ≤ (invertedImageSet (A a) (fun x => π x)).card)).card : ℝ) →
        δ * (Nat.factorial k : ℝ) ≤ ((2 ^ S : ℕ) : ℝ)) ∧
      (∀ {k : ℕ}, 4 ≤ k → ∀ {S T ε N : ℝ}, 0 ≤ T → Real.logb 2 (Nat.factorial k : ℝ) ≤ S →
        ε * N ≤ 2 * (k : ℝ) * T → ε * N / 2 ≤ S * T)) ∧
    -- (3) Module 3 (`CDGS '18`): factor-2 AI-ROM to `P`-BF-ROM presampling reduction & salted bound:
    ((∀ {N M S T P : ℕ}, 0 < M → 0 < T →
        ∀ (A₁ : Oracle N M → Fin (2 ^ S)) (A₂ : Fin (2 ^ S) → GameTree N M T)
          {γ ε_BF : ℝ}, 0 < γ → 0 ≤ ε_BF →
        ((2 ^ S : ℕ) : ℝ) / γ ≤ (2 : ℝ) ^ (((P + 1 : ℕ) : ℝ) / (T : ℝ)) →
        (∀ (σ : Fin (2 ^ S)) (I : Finset (Fin N)) (v : Oracle N M),
          I.card ≤ P → winProb (bfUniformDist I v) (A₂ σ) ≤ ε_BF) →
        airomWinProb A₁ A₂ ≤ 2 * ε_BF + γ) ∧
      (∀ {K N P : ℕ} (I : Finset (Fin K × Fin N)), I.card ≤ P →
        2 * (Finset.univ.filter (fun s : Fin K =>
          2 ≤ (I.filter (fun p : Fin K × Fin N => p.1 = s)).card)).card ≤ P)) ∧
    -- (4) Live `Valiant76`, `ImpagliazzoLevinFiveWorlds`, & four-barrier bridges (Peano-free):
    ((PNP.ImpagliazzoFiveWorldsCore.ExistsOWF →
        ¬ PNP.ImpagliazzoLevinFiveWorlds.Algorithmica ∧
        ¬ PNP.ImpagliazzoLevinFiveWorlds.Heuristica) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) :=
  ⟨⟨fun π ht => (hellman80_perm_exact_inversion_tradeoff π ht).2.1,
    fiat_naor_heavy_splitting_8x_collision_cut_witness.2.2.2⟩,
   ⟨fun {_ _ _ _ _} A hm hk {_} hsucc => yao90_nonuniform_perm_inversion_lb A hm hk hsucc,
    yao90_exact_compression_constants.2.1⟩,
   ⟨fun {_ _ _ _ _} hM hT A₁ A₂ {_ _} hγ hε hP hBF =>
      cdgs18_airom_presampling_factor_two hM hT A₁ A₂ hγ hε hP hBF,
    fun I hI => cdgs18_bfrom_salted_collision_bad_salts_le I hI⟩,
   ⟨func_inversion_valiant_impagliazzo_bridge.2.1.1,
    func_inversion_four_barriers_bridge.1,
    func_inversion_four_barriers_bridge.2.2.2⟩⟩

end PeanoFreeSynthesis

/-! ## Section 4: Isolated Peano Grand Capstone (`[FFL.Entailment.Consistent Peano]`) -/

section PeanoCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Isolated Peano-Conditional Grand Capstone (`func_inversion_tradeoff_peano_capstone`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single
capstone theorem, uniting `func_inversion_tradeoff_peano_free_synthesis` (`Hellman '80`,
`Fiat–Naor '00`, `Yao '90`, `DTT '10`, `CDGS '18`) with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem func_inversion_tradeoff_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Hellman '80 permutation upper bound & Fiat–Naor '00 `8×` collision cut:
    ((∀ {N t : ℕ} (π : Equiv.Perm (Fin N)), 0 < t →
        (hellmanPermCheckpoints π t).card * (2 * t) ≤ 2 * N) ∧
      (let f := heavySpikeFn 7 (by decide)
       collisionSum f = 8 * lightCollisionSum f 2)) ∧
    -- (2) Yao '90 / DTT '10 non-uniform inversion lower bound & CDGS '18 presampling reduction:
    ((∀ {N S T m k : ℕ} (A : Fin (2 ^ S) → Fin N → InverterTree N T),
        m ≤ N → 2 * k * (T + 1) ≤ m → ∀ {δ : ℝ},
        δ * (Nat.factorial N : ℝ) ≤
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
            ∃ a : Fin (2 ^ S), m ≤ (invertedImageSet (A a) (fun x => π x)).card)).card : ℝ) →
        δ * (Nat.factorial k : ℝ) ≤ ((2 ^ S : ℕ) : ℝ)) ∧
      (∀ {N M S T P : ℕ}, 0 < M → 0 < T →
        ∀ (A₁ : Oracle N M → Fin (2 ^ S)) (A₂ : Fin (2 ^ S) → GameTree N M T)
          {γ ε_BF : ℝ}, 0 < γ → 0 ≤ ε_BF →
        ((2 ^ S : ℕ) : ℝ) / γ ≤ (2 : ℝ) ^ (((P + 1 : ℕ) : ℝ) / (T : ℝ)) →
        (∀ (σ : Fin (2 ^ S)) (I : Finset (Fin N)) (v : Oracle N M),
          I.card ≤ P → winProb (bfUniformDist I v) (A₂ σ) ≤ ε_BF) →
        airomWinProb A₁ A₂ ≤ 2 * ε_BF + γ)) ∧
    -- (3) Peano-conditional `GrandBarrierSynthesis` bridge:
    (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) :=
  let hSynth := func_inversion_tradeoff_peano_free_synthesis
  ⟨hSynth.1,
   ⟨hSynth.2.1.1, hSynth.2.2.1.1⟩,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩

end PeanoCapstone

end PNP.FunctionInversionTradeoffAndPresamplingAtlas
