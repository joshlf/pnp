/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FSW09FixedPolyLowerBoundsTheorem
import PNP.KannanTheorem
import PNP.SymmetricAlternationKannan
import PNP.ObliviousSymmetricKannan
import PNP.SanthanamMA1LowerBound
import PNP.ConstructiveKarpLipton

/-!
# Fixed-Polynomial Size Circuit Bounds Atlas — Fortnow, Santhanam, & Williams (2009)

This atlas module unifies the formalization of Lance Fortnow, Rahul Santhanam, and Ryan Williams,
*Fixed-Polynomial Size Circuit Bounds* (*24th Annual IEEE Conference on Computational Complexity
(CCC 2009)*, pp. 19–26, 2009, `doi:10.1109/ccc.2009.21`), with five published circuit-complexity
modules in `PNP`:

1. **`PNP.KannanTheorem`:** Bridges Kannan's constructive choice-free `Σ_2^p ⊄ SIZE(c (n + 1)^k)`
   lower bound (`kannan_sigma2_circuit_lower_bound`, `constructive_single_kannan_io_theorem`) to
   FSW09's strict circuit-size hierarchy (`fsw09_circuit_size_strict_hierarchy`) and `Σ_2^P ∩ Π_2^P`
   fixed-polynomial separation (`fsw09_s2p_and_sigma2_cap_pi2_fixed_poly_lb`).
2. **`PNP.SymmetricAlternationKannan`:** Bridges Cai's `S_2^p ⊄ SIZE(c (n + 1)^k)` theorem
   (`s2p_kannan_circuit_lower_bound`) and constructive `S_2^p / 1` single-language lower bound
   (`constructive_single_s2p_advice1_kannan_theorem`) to FSW09's `S_2^P` win-win separation.
3. **`PNP.ObliviousSymmetricKannan`:** Bridges Chakaravarthy–Roy's `O_2^p` vs. `NP ⊄ P/poly`
   dichotomy (`o2p_vs_np_dichotomy`) and the `O_2^p, O_2^p / 1 ⊆ P/poly` ceiling
   (`oblivious_witness_implies_ppoly_ceiling`) to FSW09's `O_2^P` dichotomy and oracle barrier
   contrast (`fsw09_fixed_poly_oracle_contrast`).
4. **`PNP.SanthanamMA1LowerBound`:** Bridges Santhanam's unconditional `MA / 1 ⊄ SIZE(n^k)`
   circuit lower bound (`santhanam_ma_advice1_circuit_lower_bound`) and PRG lift to `NP / 1`
   (`prg_lifts_santhanam_to_np_advice1_lower_bound`) to FSW09's `MA/1`, `PromiseMA`, and `P^{NP}`
   win-win theorem (`fsw09_p_np_vs_ma1_fixed_poly_lb`).
5. **`PNP.ConstructiveKarpLipton`:** Bridges constructive Shannon counting
   (`shannon_hard_slice_exists`) and choice-free self-reducible Karp–Lipton collapse
   (`inPPoly_satWord_imp_pi2_iff_sigma2`, `constructive_karp_lipton_word_packet`) to FSW09's
   `lexFirstHardTT_spec`, `O(M^{k+1})` witness-finding circuit budget
   (`sat_witness_circuit_size_bound`), `fixed_poly_karp_lipton_pi2_to_sigma2`, and uniform
   separation-to-`NP` win-win (`fsw09_np_fixed_poly_from_uniform_sep`).

## Scope, Honest Caveats, and Related Formalizations

- **Unconditional vs. parameterized results:** The finite fan-in-2 circuit counting theorems
  (`countCircuits_le`, `lexFirstHardTT_spec`, `exists_hard_fin_fn`), the strict fixed-polynomial
  circuit-size hierarchy `SIZE(n^k) ⊊ SIZE(n^{k+1})` (`fsw09_circuit_size_strict_hierarchy`,
  with `hierSepLang k ∉ i.o.-SIZE(n^k)`), the CNF downward self-reduction and `O(M^{k+1})`
  witness-finding circuit bounds (`sat_witness_circuit_size_bound`,
  `fixed_poly_karp_lipton_pi2_to_sigma2`), and the oracle collapse plus relativized Shannon
  counting barrier (`fsw09_fixed_poly_oracle_contrast`) are proved with zero external hypotheses.
  The uniform time-bounded win-win theorems (`fsw09_s2p_and_sigma2_cap_pi2_fixed_poly_lb`,
  `fsw09_np_fixed_poly_from_uniform_sep`, `fsw09_p_np_vs_ma1_fixed_poly_lb`) are parameterized
  over `FSW09ComplexityWorld` (packaging uniform TM simulation, Karp–Lipton/Cai/Chakaravarthy–Roy
  collapses, and `PSPACE` interactive-proof self-checkability without custom axioms), and
  `concreteFSW09World` witnesses logical consistency and non-vacuity over `totalUniformBase`.
- **Open status of `NP ⊄ SIZE(n^k)`:** Proving `NP ⊄ SIZE(n^k)` unconditionally — even for
  linear size `k = 1` (`NP ⊄ SIZE(n)`) — remains a major open problem in complexity theory.
  Accordingly, `fsw09_np_fixed_poly_from_uniform_sep` formalizes FSW (2009)'s conditional
  win-win equivalences and collapse trade-offs (from uniform alternating-time separations,
  `Σ_2^P ⊆ P`, or `coNP ⊆ NP / n^c`), rather than claiming an unconditional `NP` lower bound.
- **Distinctness from external Lean formalizations:** In `cslib-frontier`, `SanthanamWilliams.lean`
  formalizes the later Santhanam–Williams (2014) medium-uniformity circuit lower bound paper
  (*Beating Exhaustive Search for Quantified Boolean Formulas and Connections to Circuit
  Complexity* / *On Uniformity and Circuit Lower Bounds*, *Comput. Complex.* 23:177–205, 2014),
  which is a distinct paper and focus from Fortnow–Santhanam–Williams (CCC 2009) formalized here.
-/

set_option autoImplicit false

namespace PNP.FSW09.Atlas

open PNP.FSW09

/-! ## Section 1: Bridge to `PNP.KannanTheorem` -/

/-- **Bridge 1 (`KannanTheorem` + FSW09 Strict Hierarchy & `Σ_2^P ∩ Π_2^P`):**
Unifies Kannan's constructive choice-free `InPolySigma2` fixed-polynomial lower bound
(`kannan_sigma2_circuit_lower_bound`, `constructive_single_kannan_io_theorem`) with FSW09's
unconditional `SIZE(n^k) ⊊ SIZE(n^{k+1})` hierarchy and `Σ_2^P ∩ Π_2^P ⊄ SIZE(n^k)` win-win. -/
theorem bridge_kannan_sigma2_and_fsw09 (W : FSW09ComplexityWorld) :
    (∀ c k : Nat, ∃ L : PNP.ConstructiveKarpLipton.Word → Bool,
      PNP.KannanTheorem.InPolySigma2 L ∧
      ∀ N₀ : Nat, ∃ n ≥ N₀,
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize L n (c * (n + 1) ^ k)) ∧
    (∀ k : Nat,
      HasCircuitSizeLe (hierSepLang k) 1 (k + 1) ∧ ¬ InIOFixedPolySize (hierSepLang k) k) ∧
    (∀ k : Nat, ∃ L : Word → Bool, InSigma2P W.B L ∧ InPi2P W.B L ∧ ¬ InFixedPolySize L k) :=
  ⟨PNP.KannanTheorem.kannan_sigma2_circuit_lower_bound,
   fun k => ⟨(fsw09_circuit_size_strict_hierarchy k).2.1,
     (fsw09_circuit_size_strict_hierarchy k).2.2.2.1⟩,
   (fsw09_s2p_and_sigma2_cap_pi2_fixed_poly_lb W).2.1⟩

/-! ## Section 2: Bridge to `PNP.SymmetricAlternationKannan` -/

/-- **Bridge 2 (`SymmetricAlternationKannan` `S_2^p` & `S_2^p / 1` + FSW09 `S_2^P`):**
Connects the live bit-size `S_2^p` and constructive `S_2^p / 1` Kannan theorems
(`s2p_kannan_circuit_lower_bound`, `constructive_single_s2p_advice1_kannan_theorem`) with
FSW09's gate-size `S_2^P ⊄ SIZE(n^k)` win-win separation. -/
theorem bridge_s2p_symmetric_alternation (W : FSW09ComplexityWorld) :
    (∀ c k : Nat, ∃ L : PNP.ConstructiveKarpLipton.Word → Bool,
      PNP.SymmetricAlternationKannan.InPolyS2P L ∧
      ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize L n (c * (n + 1) ^ k)) ∧
    (∀ c k : Nat,
      PNP.SymmetricAlternationKannan.InPolyS2P_Advice1
        (PNP.KannanTheorem.singleKannanLang c k)) ∧
    (∀ k : Nat, ∃ L : Word → Bool, InS2P W.B L ∧ ¬ InFixedPolySize L k) :=
  ⟨PNP.SymmetricAlternationKannan.s2p_kannan_circuit_lower_bound,
   fun c k => (PNP.SymmetricAlternationKannan.constructive_single_s2p_advice1_kannan_theorem c k).1,
   (fsw09_s2p_and_sigma2_cap_pi2_fixed_poly_lb W).1⟩

/-! ## Section 3: Bridge to `PNP.ObliviousSymmetricKannan` -/

/-- **Bridge 3 (`ObliviousSymmetricKannan` `O_2^p` Ceiling & Dichotomy + FSW09 Barrier):**
Pairs Chakaravarthy–Roy's live `O_2^p` vs. `NP ⊄ P/poly` dichotomy (`o2p_vs_np_dichotomy`) and
`O_2^p, O_2^p / 1 ⊆ P/poly` ceiling (`oblivious_witness_implies_ppoly_ceiling`) with FSW09's
`O_2^P` dichotomy and oracle-gate relativization contrast (`fsw09_fixed_poly_oracle_contrast`). -/
theorem bridge_o2p_oblivious_and_fsw09 (W : FSW09ComplexityWorld) :
    (∀ c k : Nat,
      (∃ L : PNP.ConstructiveKarpLipton.Word → Bool,
        PNP.SATCertificate.InNP L ∧ ¬ PNP.ConstructiveKarpLipton.InPPoly L) ∨
      (PNP.ObliviousSymmetricKannan.InPolyO2P (PNP.KannanTheorem.kannanHardLang c k) ∧
        ∀ n : Nat, 2 ^ (c + k + 5) ≤ n →
          ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) ∧
    ((∀ L : PNP.ConstructiveKarpLipton.Word → Bool,
        PNP.ObliviousSymmetricKannan.InBM_O2P L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
     (∀ L : PNP.ConstructiveKarpLipton.Word → Bool,
        PNP.ObliviousSymmetricKannan.InBM_O2P_Advice1 L → PNP.ConstructiveKarpLipton.InPPoly L)) ∧
    ((∃ L : Word → Bool, InNP W.B L ∧ ¬ InPPoly L) ∨
     (∀ k : Nat, ∃ L : Word → Bool, InO2P W.B L ∧ ¬ InFixedPolySize L k)) ∧
    InOracleFixedPolySize satLang satLang 1 :=
  ⟨PNP.ObliviousSymmetricKannan.o2p_vs_np_dichotomy,
   ⟨PNP.ObliviousSymmetricKannan.oblivious_witness_implies_ppoly_ceiling.1,
    PNP.ObliviousSymmetricKannan.oblivious_witness_implies_ppoly_ceiling.2.1⟩,
   (fsw09_s2p_and_sigma2_cap_pi2_fixed_poly_lb W).2.2,
   fsw09_fixed_poly_oracle_contrast.2.1⟩

/-! ## Section 4: Bridge to `PNP.SanthanamMA1LowerBound` -/

/-- **Bridge 4 (`SanthanamMA1LowerBound` `MA / 1` + FSW09 `MA/1`, `PromiseMA`, `P^{NP}`):**
Connects the live Santhanam `MA / 1 ⊄ SIZE(n^k)` theorem (`santhanam_ma_advice1_circuit_lower_bound`)
and its PRG lift to `NP / 1` (`prg_lifts_santhanam_to_np_advice1_lower_bound`) with FSW09's
`MA/1`, `PromiseMA`, and `P^{NP}` win-win theorem (`fsw09_p_np_vs_ma1_fixed_poly_lb`). -/
theorem bridge_santhanam_ma1_and_fsw09 (W : FSW09ComplexityWorld) :
    (∀ k : Nat, ∃ L : PNP.ConstructiveKarpLipton.Word → Bool,
      PNP.ObliviousSymmetricKannan.InPolyMA_Advice1 L ∧
      ¬ PNP.SanthanamMA1LowerBound.InFixedPolySize L k) ∧
    (PNP.SanthanamMA1LowerBound.PolyTimePRGDerandomizesMA →
      ∀ k : Nat, ∃ L : PNP.ConstructiveKarpLipton.Word → Bool,
        PNP.ObliviousSymmetricKannan.InPolyNP_Advice1 L ∧
        ¬ PNP.SanthanamMA1LowerBound.InFixedPolySize L k) ∧
    (∀ k : Nat, ∃ L : Word → Bool, InMA1 W.B L ∧ ¬ InFixedPolySize L k) ∧
    (∀ k : Nat, ∃ P : PromiseProblem, InPromiseMA W.B P ∧
      ∀ L : Word → Bool, (∀ x, P.yes x → L x = true) → (∀ x, P.no x → L x = false) →
        ¬ InFixedPolySize L k) :=
  ⟨PNP.SanthanamMA1LowerBound.santhanam_ma_advice1_circuit_lower_bound,
   PNP.SanthanamMA1LowerBound.prg_lifts_santhanam_to_np_advice1_lower_bound,
   (fsw09_p_np_vs_ma1_fixed_poly_lb W).1,
   (fsw09_p_np_vs_ma1_fixed_poly_lb W).2.1⟩

/-! ## Section 5: Bridge to `PNP.ConstructiveKarpLipton` -/

/-- **Bridge 5 (`ConstructiveKarpLipton` Shannon Counting & Self-Reduction + FSW09 Collapse):**
Pairs the live constructive Shannon slice lower bound (`shannon_hard_slice_exists`) and
self-reducible `Π_2 ↔ Σ_2` Karp–Lipton collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`) with
FSW09's gate-count `lexFirstHardTT_spec`, `O(M^{k+1})` witness-finding circuit bound, and
uniform alternating-time separation win-win (`fsw09_np_fixed_poly_from_uniform_sep`). -/
theorem bridge_constructive_karp_lipton_and_fsw09 (W : FSW09ComplexityWorld) :
    (∀ {n S : Nat}, S + 1 ≤ 2 ^ n →
      ∃ L : PNP.ConstructiveKarpLipton.Word → Bool,
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize L n S) ∧
    (∀ {m s : Nat}, countCircuits m s < 2 ^ (2 ^ m) →
      ∃ f : (Fin m → Bool) → Bool, ¬ HasCircuitSize (ofFinFn m f) m s) ∧
    (∀ c k M : Nat,
      (∀ m ≤ M, HasCircuitSize satLang m (c * (m + 1) ^ k)) →
      ∃ Cs : Nat → FSWCircuit,
        (∀ m ≤ M, (Cs m).size ≤ c * (m + 1) ^ k ∧ ComputesSlice (Cs m) satLang m) ∧
        ((List.range (M + 1)).map (fun m => (Cs m).size)).sum ≤ c * (M + 1) ^ (k + 1)) ∧
    (∀ d : Nat,
      (∀ d' : Nat, ∃ L : Word → Bool, InPi2Time W.B d L ∧ ¬ InSigma2Time W.B d' L) →
      ∀ k : Nat, ∃ L : Word → Bool, InNP W.B L ∧ ¬ InFixedPolySize L k) ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : PNP.ConstructiveKarpLipton.Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) :=
  ⟨fun hS => PNP.ConstructiveKarpLipton.shannon_hard_slice_exists hS,
   fun hcnt => exists_hard_fin_fn hcnt,
   (fsw09_np_fixed_poly_from_uniform_sep W).2.2.2,
   (fsw09_np_fixed_poly_from_uniform_sep W).1,
   PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2⟩

/-! ## Section 6: Master FSW09 Fixed-Polynomial Circuit Bounds Atlas Synthesis -/

/-- **Master Synthesis (`fixed_poly_circuit_bounds_fsw09_atlas_master`):**
Consolidates the unconditional strict hierarchy `SIZE(n^k) ⊊ SIZE(n^{k+1})`, the five live
`PNP` bridges (`KannanTheorem`, `SymmetricAlternationKannan`, `ObliviousSymmetricKannan`,
`SanthanamMA1LowerBound`, `ConstructiveKarpLipton`), the oracle/counting contrast, and the
concrete zero-hypothesis instantiation `concreteFSW09World`. -/
theorem fixed_poly_circuit_bounds_fsw09_atlas_master (W : FSW09ComplexityWorld) :
    -- (1) Strict fixed-polynomial circuit hierarchy `SIZE(n^k) ⊊ SIZE(n^{k+1})`:
    (∀ k : Nat, HasCircuitSizeLe (hierSepLang k) 1 (k + 1) ∧ ¬ InIOFixedPolySize (hierSepLang k) k) ∧
    -- (2) Live `Σ_2^p`, `S_2^p`, `MA / 1` fixed-polynomial lower bounds:
    (∀ c k : Nat, ∃ L : PNP.ConstructiveKarpLipton.Word → Bool,
      PNP.KannanTheorem.InPolySigma2 L ∧
      ∀ N₀ : Nat, ∃ n ≥ N₀,
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize L n (c * (n + 1) ^ k)) ∧
    (∀ c k : Nat, ∃ L : PNP.ConstructiveKarpLipton.Word → Bool,
      PNP.SymmetricAlternationKannan.InPolyS2P L ∧
      ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize L n (c * (n + 1) ^ k)) ∧
    (∀ k : Nat, ∃ L : PNP.ConstructiveKarpLipton.Word → Bool,
      PNP.ObliviousSymmetricKannan.InPolyMA_Advice1 L ∧
      ¬ PNP.SanthanamMA1LowerBound.InFixedPolySize L k) ∧
    -- (3) FSW09 `S_2^P`, `MA/1`, and uniform-separation `⇒ NP` win-wins in `W`:
    (∀ k : Nat, ∃ L : Word → Bool, InS2P W.B L ∧ ¬ InFixedPolySize L k) ∧
    (∀ k : Nat, ∃ L : Word → Bool, InMA1 W.B L ∧ ¬ InFixedPolySize L k) ∧
    (∀ d : Nat,
      (∀ d' : Nat, ∃ L : Word → Bool, InPi2Time W.B d L ∧ ¬ InSigma2Time W.B d' L) →
      ∀ k : Nat, ∃ L : Word → Bool, InNP W.B L ∧ ¬ InFixedPolySize L k) ∧
    -- (4) Oracle collapse & relativized counting contrast + `Σ_2^P ⊆ P` incompatibility:
    (InOracleFixedPolySize satLang satLang 1 ∧
      ∀ k : Nat, ¬ ((∀ L : Word → Bool, InSigma2P W.B L → InP W.B L) ∧
        (∀ L : Word → Bool, InP W.B L → InFixedPolySize L k))) ∧
    -- (5) Zero-hypothesis non-vacuity on `concreteFSW09World`:
    (∀ k : Nat, ∃ L : Word → Bool, InS2P concreteFSW09World.B L ∧ ¬ InFixedPolySize L k) :=
  ⟨(bridge_kannan_sigma2_and_fsw09 W).2.1,
   (bridge_kannan_sigma2_and_fsw09 W).1,
   (bridge_s2p_symmetric_alternation W).1,
   (bridge_santhanam_ma1_and_fsw09 W).1,
   (fsw09_s2p_and_sigma2_cap_pi2_fixed_poly_lb W).1,
   (fsw09_p_np_vs_ma1_fixed_poly_lb W).1,
   (fsw09_np_fixed_poly_from_uniform_sep W).1,
   ⟨fsw09_fixed_poly_oracle_contrast.2.1, fun k => fsw09_fixed_poly_oracle_contrast.2.2.2.2 W k⟩,
   fsw09_concrete_world_instantiation.1⟩

end PNP.FSW09.Atlas
