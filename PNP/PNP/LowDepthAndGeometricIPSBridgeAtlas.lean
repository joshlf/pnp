/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LowDepthTensorSubsetSumIPSLB
import PNP.VNC0HittingSetGeneratorCore
import PNP.GeometricIPSSubsystemLowerBound
import PNP.IdealProofSystemCore
import PNP.FunctionalLowerBoundMethodIPS
import PNP.SubsetSumROABPIPSLowerBound
import PNP.StraighteningAndConstantDepthIPSCore
import PNP.ConstantDepthAlgebraicAndIPSAtlas
import PNP.HrubesTzameretArithProofCore
import PNP.AlgebraicNaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Low-Depth Subset-Sum `IPS`, `VNC⁰` Hitting-Set Generators, & Geometric `IPS`: Bridge Atlas

This capstone unifies three new algebraic proof-complexity and pseudorandomness modules and bridges
them against the live Ideal Proof System, constant-depth algebraic circuit, arithmetic proof, and
barrier-synthesis infrastructure, directly resolving the high-complexity determinantal simplicity
gap flagged in `PNP.ConstantDepthAlgebraicAndIPSAtlas`:

- **Govindasamy–Hakoniemi–Tzameret (`GHT '22`, *FOCS '22*, `doi:10.1109/FOCS54457.2022.00025`):**
  Explicit depth-2 (`prodDepth ≤ 1`) `O(n^4)` 4-tensor Subset-Sum axiom `tensor4SubsetSumPoly`,
  global Boolean nonvanishing over `ℚ` and large prime fields, super-polynomial `AC⁰-ml-IPS`
  refutation lower bounds (`ght22_depth2_tensor4_subset_sum_constDepth_ml_ips_lb`,
  `ght22_depth2_tensor4_subset_sum_beats_any_poly`), and sharpness witnesses contrasting full-rank
  (`4/4`) asymmetric 4-tensors against rank-`≤ 3` symmetric collapse (`det = 0`) and small-field
  `𝔽₂`/`𝔽₃` vanishing (`tensor4_asymmetric_vs_symmetric_witness`).
- **Andrews (*CCC '25*, `doi:10.4230/LIPIcs.CCC.2025.15`) & Limaye–Srinivasan–Tavenas (`LST`,
  *J. ACM* 72(4), 2025, `doi:10.1145/3734215`):**
  Unconditional `VNC⁰`-computable gate-defect hitting-set generators (`circuitToVNC0Map`) hitting
  every nonzero polynomial-size, polynomial-degree constant-depth algebraic circuit over `ℚ` and
  large `𝔽_p` (`andrews25_unconditional_vnc0_hsg_hits_constDepth`,
  `andrews25_vnc0_hsg_hits_any_poly_constDepth`), contrasted with the `𝔽₂` vanishing counterexample
  (`f2_formal_nonzero_everywhere_vanishing`).
- **Andrews (*CCC '25*, `doi:10.4230/LIPIcs.CCC.2025.15`) Geometric `IPS` Subsystem:**
  Unconditional super-polynomial lower bounds for constant-depth Geometric `IPS` refutations
  (`andrews25_constDepth_geometric_ips_superpoly_lb`,
  `andrews25_constDepth_geometric_ips_beats_any_poly`) on degree-`≤ 2` `VNC⁰` systems admitting
  explicit linear-size `VP` Geometric `IPS` refutations (`vnc0GeoSystem_vp_upper_bound`), driven
  by algebraic circuit lower bounds rather than annihilating-polynomial degree bounds.
- **Forbes–Shpilka–Tzameret–Wigderson (`FSTW`, *Theory of Computing* 17(10):1–88, 2021,
  `doi:10.4086/toc.2021.v017a010`; *CCC '16*, `doi:10.4230/LIPIcs.CCC.2016.32`):**
  Functional lower-bound method for depth-3, multilinear, and `ROABP` `IPS` refutations on
  Subset-Sum instances.

## Architecture

1. **Three Core Pillars (`lowDepth_pillar1_ght22_depth2_tensor4_ips_lb`,
   `lowDepth_pillar2_andrews25_vnc0_hsg`, `lowDepth_pillar3_andrews25_geometric_ips_lb`):**
   Consistency-free synthesis of `PNP.LowDepthTensorSubsetSumIPSLB`,
   `PNP.VNC0HittingSetGeneratorCore`, and `PNP.GeometricIPSSubsystemLowerBound`.
2. **Five Live Bridges (all free of arithmetic consistency hypotheses):**
   - **Bridge 1 (`lowDepth_bridge_ideal_proof_systems`):** Connects `IPSProof`, `ips_sound`,
     `LinearIPSProof`, `ROABPIPSProof`, and `ConstDepthIPSProof` with `GeometricIPSProof` and
     `ConstDepthGeometricIPSProof`.
   - **Bridge 2 (`lowDepth_bridge_fstw_subset_sum_hierarchy`):** Connects `GHT '22` depth-2
     4-tensor Subset-Sum `AC⁰-ml-IPS` lower bounds with `FSTW` rank bounds
     (`fstw_depth3_ips_restrict_evalMatrix_rank_le`,
     `fstw_multilinear_ips_restrict_evalMatrix_rank_le`) and `SubsetSumROABPIPSLowerBound`
     (`binarySubsetSumAxiom`, `subsetSumUnivAxiom`, `subsetSumUniv_multilinear_sps_ips_exp_lb`).
   - **Bridge 3 (`lowDepth_bridge_lst_constDepth_atlas`):** Connects Modules 1–3 directly with
     `PNP.StraighteningAndConstantDepthIPSCore` (`multiples_isolated_constDepth_lb`,
     `singleton_poly_evades_alg_natural_proof`, `constDepth_ips_multiples_lower_bound`) and
     `PNP.ConstantDepthAlgebraicAndIPSAtlas` (`lst_pillar2_constant_depth_conversion_and_imm_lb`,
     `lst_pillar3_straightening_debordering_and_constDepth_ips`, `lst_bridge_functional_ips`,
     `lst_bridge_algebraic_natural_proofs`).
   - **Bridge 4 (`lowDepth_bridge_berkowitz_pc_and_barriers`):** Connects `HrubesTzameretArithProofCore`
     (`berkowitzDetCirc_pc_bounds`) and `AlgebraicNaturalProofsBarrier`
     (`five_barriers_p_vs_np_and_vp_synthesis`) with our `VNC⁰` HSG and Geometric `IPS` theorems.
3. **Single Final Capstone (`lowDepth_and_geometric_ips_bridge_atlas`):**
   Aggregates all three pillars, all live bridges, and `PNP.GrandBarrierSynthesis`
   (`unconditional_constructive_separations_choice_free`,
   `four_barrier_and_escape_route_synthesis`). The arithmetic consistency assumption
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to this
   single final capstone theorem.

## Prior-Art Credits & Honest Open-Problem Boundary

- Non-overlapping neighbor formalizations:
  - `https://github.com/cslib-community/cslib-frontier` (`HittingSet/ConstantDepth.lean`,
    formalizing constant-depth formula hitting sets rather than `VNC⁰` generators or Geometric
    `IPS`).
  - `https://github.com/facebookresearch/atlas-lean` (`constant-depth-multilinear-ips-lower-bound.md`,
    informal roadmap with `0` `.lean` files).
- **Honest Scope:** All unconditional lower bounds in this atlas apply to constant-depth
  (`AC⁰_F` / `AC⁰-ml-IPS` / constant-depth Geometric `IPS`) proof and circuit models. General `VP`
  Geometric `IPS`, general Boolean `IPS`, `VP ≠ VNP`, and `P ≠ NP` remain explicitly open.
-/

namespace PNP.LowDepthAndGeometricIPSBridgeAtlas

open PNP.IdealProofSystem
open PNP.IteratedMatrixMultCore (immPoly)
open PNP.LSTSetMultilinearImbalancedCore (WordVar fibSturmianWord lstBeta ConstDepthAlgCircuit)
open PNP.LSTConstantDepthConversionCore (HasInvertibleUpTo
  IsMultilinearPoly optVarEval lstConvOverhead boolToField)
open PNP.StraighteningAndConstantDepthIPSCore (ConstDepthIPSProof ConstDepthLinearIPSProof
  multiples_isolated_constDepth_lb singleton_poly_evades_alg_natural_proof
  constDepth_ips_multiples_lower_bound)
open PNP.LowDepthTensorSubsetSumIPSLB
open PNP.VNC0HittingSetGeneratorCore
open PNP.GeometricIPSSubsystemLowerBound

/-! ## Section 1: Three Core Pillars -/

/-- **Pillar 1 (`lowDepth_pillar1_ght22_depth2_tensor4_ips_lb`):**
Packages the depth-2 (`prodDepth ≤ 1`) `O(n^4)` 4-tensor Subset-Sum axiom specification
(`tensor4SubsetSumCircuit_spec`), global Boolean nonvanishing over large fields
(`tensor4SubsetSumPoly_nonvan_bool`), super-polynomial dominance of `AC⁰-ml-IPS` over every fixed
polynomial over `ℚ` (`ght22_depth2_tensor4_subset_sum_beats_any_poly`), and the asymmetric vs.
symmetric 4-tensor and finite-field sharpness witness (`tensor4_asymmetric_vs_symmetric_witness`). -/
theorem lowDepth_pillar1_ght22_depth2_tensor4_ips_lb :
    -- (1) Explicit depth-2 (prodDepth ≤ 1) O(n^4) 4-tensor Subset-Sum circuit
    (∀ (R : Type) [CommRing R] (n : Nat) (β : R),
      let C := tensor4SubsetSumCircuit R n β
      C.WellFormed ∧ C.prodDepth ≤ 1 ∧ C.eval = tensor4SubsetSumPoly R n β ∧
        C.wireSize ≤ 8 * n ^ 4 + 2 * n + 4) ∧
    -- (2) Global Boolean nonvanishing over every large field
    (∀ (F : Type) [Field F] {n : Nat},
      HasInvertibleUpTo F (n ^ 4 + 1) →
      ∀ a : Fin (n + n ^ 4) → Bool,
        MvPolynomial.eval (fun v => boolToField (F := F) (a v))
          (tensor4SubsetSumPoly F n (-1)) ≠ 0) ∧
    -- (3) Super-polynomial AC⁰-ml-IPS lower bound beating every fixed polynomial over ℚ
    (∀ (Δ c k : Nat), 1 ≤ Δ →
      ∃ r d : Nat, ∃ hr : 2 ≤ r, ∃ hd : 3 ≤ d,
        let N := Fintype.card (WordVar (fibSturmianWord r d))
        let M := N + N ^ 4
        (tensor4SubsetSumCircuit ℚ N (-1)).WellFormed ∧
        (tensor4SubsetSumCircuit ℚ N (-1)).prodDepth ≤ 1 ∧
        (tensor4SubsetSumCircuit ℚ N (-1)).eval = tensor4SubsetSumPoly ℚ N (-1) ∧
        (∀ a : Fin M → Bool,
          MvPolynomial.eval (fun v => boolToField (F := ℚ) (a v))
            (tensor4SubsetSumPoly ℚ N (-1)) ≠ 0) ∧
        ∀ (e : WordVar (fibSturmianWord r d) ≃ Fin N)
          (π : ConstDepthLinearIPSProof ℚ Δ [tensor4SubsetSumPoly ℚ N (-1)]),
          IsMultilinearPoly
            (MvPolynomial.aeval (optVarEval (R := ℚ) (fun v => some (e.symm v)))
              (substVarOrConstCircuit (tensor4SpecMap ℚ hr hd e)
                (π.axMults[0]'(by rw [π.axLen]; simp))).eval) →
          c * (M + 2) ^ k < (π.axMults[0]'(by rw [π.axLen]; simp)).wireSize) ∧
    -- (4) Concrete asymmetric (rank 4 over ℚ, 𝔽₁₇; vanishes over 𝔽₂, 𝔽₃) vs. symmetric (rank ≤ 3) witness
    (((∀ x₀ x₁ x₂ x₃ : Bool, asymTensor4Eval (R := ℚ) x₀ x₁ x₂ x₃ - 1 ≠ 0) ∧
        (evalMatrix4x4 (asymTensor4Eval (R := ℚ)) 1).det = (13 : ℚ) / 198000 ∧
        (evalMatrix4x4 (asymTensor4Eval (R := ℚ)) 1).rank = 4) ∧
      ((∀ x₀ x₁ x₂ x₃ : Bool, asymTensor4Eval (R := ZMod 17) x₀ x₁ x₂ x₃ - 1 ≠ 0) ∧
        (evalMatrix4x4 (asymTensor4Eval (R := ZMod 17)) 1).det ≠ 0 ∧
        (evalMatrix4x4 (asymTensor4Eval (R := ZMod 17)) 1).rank = 4) ∧
      (asymTensor4Eval (R := ZMod 2) true false false false - 1 = 0) ∧
      (asymTensor4Eval (R := ZMod 3) false false false true - 1 = 0) ∧
      ((evalMatrix4x4 (symTensor4Eval (R := ℚ)) 1).det = 0 ∧
        (evalMatrix4x4 (symTensor4Eval (R := ℚ)) 1).rank ≤ 3) ∧
      ((evalMatrix4x4 (symTensor4Eval (R := ZMod 17)) 1).det = 0 ∧
        (evalMatrix4x4 (symTensor4Eval (R := ZMod 17)) 1).rank ≤ 3)) :=
  ⟨fun R _ n β => tensor4SubsetSumCircuit_spec R n β,
   fun _ _ _ hinv a => tensor4SubsetSumPoly_nonvan_bool hinv a,
   ght22_depth2_tensor4_subset_sum_beats_any_poly,
   ⟨asymTensor4_rat_full_rank_witness,
    asymTensor4_finite_field_sharpness_witness.1,
    asymTensor4_finite_field_sharpness_witness.2.1,
    asymTensor4_finite_field_sharpness_witness.2.2,
    symTensor4_evalMatrix_rank_le_three ℚ 1,
    symTensor4_evalMatrix_rank_le_three (ZMod 17) 1⟩⟩

/-- **Pillar 2 (`lowDepth_pillar2_andrews25_vnc0_hsg`):**
Packages the Andrews (*CCC '25*) `VNC⁰` gate-defect generator (`circuitToVNC0Map_isVNC0`),
unconditional constant-depth hitting-set generator dominance over every fixed polynomial over `ℚ`
(`andrews25_vnc0_hsg_hits_any_poly_constDepth`), the small-field `𝔽₂` vanishing counterexample
(`f2_formal_nonzero_everywhere_vanishing`), and the conditional general-class transfer template
(`andrews25_conditional_vnc0_hsg_of_root_closure`). -/
theorem lowDepth_pillar2_andrews25_vnc0_hsg :
    -- (1) Constant VNC⁰ coordinate complexity for every binary circuit H
    (∀ (R : Type) [CommRing R] {k : Nat} (H : AlgCircuit R k),
      (circuitToVNC0Map H).IsVNC0) ∧
    -- (2) Unconditional VNC⁰ HSG hitting every polynomial-size, polynomial-degree AC⁰_ℚ circuit
    (∀ (Δ c k : Nat),
      ∃ r d : Nat, 2 ≤ r ∧ 1 ≤ d ∧
        let n := 4 ^ Nat.fib (r + 2)
        let N := d * (n * n)
        ∃ H : AlgCircuit ℚ N,
          H.toMvPoly = immPoly ℚ n d ∧
          H.gates.length ≤ 8 * d * (n ^ 3 + n ^ 2) + 2 ∧
          let G := circuitToVNC0Map H
          G.IsVNC0 ∧
          ∀ C : ConstDepthAlgCircuit ℚ (N + H.gates.length + 1),
            C.WellFormed → C.prodDepth ≤ Δ → C.eval ≠ 0 →
            C.wireSize ≤ c * (N + H.gates.length + 3) ^ k →
            C.eval.totalDegree ≤ c * (N + H.gates.length + 3) ^ k →
            G.compose C.eval ≠ 0 ∧
            ∃ a : Fin (N + H.gates.length) → ℚ, MvPolynomial.eval (G.evalPoint a) C.eval ≠ 0) ∧
    -- (3) Explicit small-field guard: nonzero quadratic polynomial vanishing everywhere on 𝔽₂
    ((MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ≠ 0 ∧
      ∀ a : Fin 1 → ZMod 2,
        MvPolynomial.eval a (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0) = 0) ∧
    -- (4) Conditional VNC⁰ HSG transfer for any root-extraction-closed class
    (∀ (F : Type) [Field F] {k : Nat} (H : AlgCircuit F k)
      (InClassOut : MvPolynomial (Fin (k + H.gates.length + 1)) F → Prop)
      (InClassBase : MvPolynomial (Fin k) F → Prop),
      (∀ P : MvPolynomial (Fin (k + H.gates.length + 1)) F,
        InClassOut P → P ≠ 0 → (circuitToVNC0Map H).compose P = 0 → InClassBase H.toMvPoly) →
      ¬ InClassBase H.toMvPoly →
      (circuitToVNC0Map H).IsVNC0 ∧ IsFormalHSG (circuitToVNC0Map H) InClassOut) :=
  ⟨fun _ _ _ H => circuitToVNC0Map_isVNC0 H,
   andrews25_vnc0_hsg_hits_any_poly_constDepth,
   ⟨f2_formal_nonzero_everywhere_vanishing.1, f2_formal_nonzero_everywhere_vanishing.2.1⟩,
   fun _ _ _ H InOut InBase hRC hHard =>
     andrews25_conditional_vnc0_hsg_of_root_closure H InOut InBase hRC hHard⟩

/-- **Pillar 3 (`lowDepth_pillar3_andrews25_geometric_ips_lb`):**
Packages Geometric `IPS` and constant-depth Geometric `IPS` soundness (`geometricIPS_sound`,
`constDepthGeometricIPS_sound`), linear-size simulation into constant-depth Grochow–Pitassi `IPS`
(`constDepthGeometricIPS_to_constDepthIPS`), the unconditional separation between linear-size `VP`
Geometric `IPS` refutations and super-polynomial constant-depth Geometric `IPS` lower bounds over
`ℚ` (`andrews25_constDepth_geometric_ips_beats_any_poly`), and the conditional general-class
transfer (`andrews25_conditional_geometric_ips_lb_of_hsg`). -/
theorem lowDepth_pillar3_andrews25_geometric_ips_lb :
    -- (1) Soundness of Geometric IPS & constant-depth Geometric IPS over every nontrivial ring
    ((∀ (R S : Type) [CommRing R] [CommRing S] [Nontrivial S] {n : Nat}
        {axioms : List (MvPolynomial (Fin n) R)},
        GeometricIPSProof R axioms →
        ∀ (ι : R →+* S) (a : Fin n → S),
          (∀ j : Fin axioms.length, MvPolynomial.eval₂ ι a (axioms[j.val]'j.isLt) = 0) → False) ∧
      (∀ (R S : Type) [CommRing R] [CommRing S] [Nontrivial S] {Δ n : Nat}
        {axioms : List (MvPolynomial (Fin n) R)},
        ConstDepthGeometricIPSProof R Δ axioms →
        ∀ (ι : R →+* S) (a : Fin n → S),
          (∀ j : Fin axioms.length, MvPolynomial.eval₂ ι a (axioms[j.val]'j.isLt) = 0) → False)) ∧
    -- (2) Linear-size simulation of constant-depth Geometric IPS into ConstDepthIPSProof
    (∀ (R : Type) [CommRing R] {Δ n : Nat} {axioms : List (MvPolynomial (Fin n) R)}
      (π : ConstDepthGeometricIPSProof R Δ axioms),
      ∃ π' : ConstDepthIPSProof R (Δ + 2) axioms,
        π'.cert.wireSize ≤ 10 * π.wireSize + 20) ∧
    -- (3) Unconditional VP upper bound vs. super-polynomial constant-depth Geometric IPS LB over ℚ
    (∀ (Δ c k : Nat),
      ∃ r d : Nat, 2 ≤ r ∧ 1 ≤ d ∧
        let n := 4 ^ Nat.fib (r + 2)
        let N := d * (n * n)
        ∃ H : AlgCircuit ℚ N,
          H.toMvPoly = immPoly ℚ n d ∧
          H.gates.length ≤ 8 * d * (n ^ 3 + n ^ 2) + 2 ∧
          (∀ i : Fin (N + H.gates.length + 1),
            (GetElem.getElem (vnc0GeoSystem H) i.val
              (by rw [vnc0GeoSystem_length]; exact i.isLt)).totalDegree ≤ 2) ∧
          (∀ (S : Type) [CommRing S] [Nontrivial S] (ι : ℚ →+* S)
            (a : Fin (N + H.gates.length) → S),
            (∀ j : Fin (vnc0GeoSystem H).length,
              MvPolynomial.eval₂ ι a (GetElem.getElem (vnc0GeoSystem H) j.val j.isLt) = 0) → False) ∧
          (∃ π_vp : GeometricIPSProof ℚ (vnc0GeoSystem H), π_vp.size = 3 * H.gates.length + 8) ∧
          (∀ π : ConstDepthGeometricIPSProof ℚ Δ (vnc0GeoSystem H),
            π.cert.eval.totalDegree ≤ c * ((vnc0GeoSystem H).length + 2) ^ k →
            c * ((vnc0GeoSystem H).length + 2) ^ k < π.wireSize)) ∧
    -- (4) Conditional transfer for arbitrary shift-closed classes (VP / Boolean IPS remain open)
    (∀ (F : Type) [Field F] {k : Nat} (H : AlgCircuit F k)
      (𝒞 : Set (MvPolynomial (Fin (k + H.gates.length + 1)) F)),
      (∀ P ∈ 𝒞,
        MvPolynomial.aeval (fun i : Fin (k + H.gates.length + 1) =>
          MvPolynomial.X i - MvPolynomial.C (vnc0GeoShift (R := F) k H.gates.length i)) P ∈ 𝒞) →
      IsFormalHSG (circuitToVNC0Map H) 𝒞 →
      ∀ π : GeometricIPSProof F (vnc0GeoSystem H),
        MvPolynomial.rename (finCongr (vnc0GeoSystem_length H)) π.cert.toMvPoly ∈ 𝒞 → False) :=
  ⟨⟨fun _ _ _ _ _ _ _ π ι a h => geometricIPS_sound π ι a h,
    fun _ _ _ _ _ _ _ _ π ι a h => constDepthGeometricIPS_sound π ι a h⟩,
   fun _ _ _ _ _ π => constDepthGeometricIPS_to_constDepthIPS π,
   andrews25_constDepth_geometric_ips_beats_any_poly,
   fun _ _ _ H 𝒞 hSh hHSG π hIn =>
     andrews25_conditional_geometric_ips_lb_of_hsg H 𝒞 hSh hHSG π hIn⟩

/-! ## Section 2: Four Live Repository Bridges -/

/-- **Bridge 1 (`lowDepth_bridge_ideal_proof_systems`):**
Unifies the core `IPS` proof-system hierarchy across `PNP.IdealProofSystemCore` (`IPSProof`,
`ips_sound`, `LinearIPSProof`, `linearIPS_to_ips_size_le`), `PNP.FunctionalLowerBoundMethodIPS`
(`ROABPIPSProof`, `ips_lin_p_simulates_roabp_ips_lin`, `ips_p_simulates_roabp_ips_lin`),
`PNP.StraighteningAndConstantDepthIPSCore` (`ConstDepthIPSProof`), and
`PNP.GeometricIPSSubsystemLowerBound` (`ConstDepthGeometricIPSProof` linear-size simulation). -/
theorem lowDepth_bridge_ideal_proof_systems :
    -- (1) General IPS soundness & LinearIPS -> IPS linear-size simulation
    ((∀ (R : Type) [CommRing R] [Nontrivial R] {n : Nat} {axioms : List (AlgCircuit R n)},
        IPSProof R axioms → ∀ (a : PNP.FiniteSearch.Assignment n),
        (∀ F ∈ axioms, F.eval (boolAssignToRing R a) = 0) → False) ∧
      (∀ (R : Type) [CommRing R] {n : Nat} {axioms : List (AlgCircuit R n)}
        (π : LinearIPSProof R axioms),
        (linearIPS_to_ips π).size ≤ 4 * π.size + 4)) ∧
    -- (2) ROABP-IPS_LIN polynomial simulation by LinearIPS and general IPS
    ((∀ (R : Type) [CommRing R] [Nontrivial R],
        PNP.BussFregePHP.PSimulates
          (linearIPSCNFSystem R)
          (PNP.FunctionalLowerBoundMethodIPS.roabpIPSLinCNFSystem R)) ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R],
        PNP.BussFregePHP.PSimulates
          (ipsCNFSystem R)
          (PNP.FunctionalLowerBoundMethodIPS.roabpIPSLinCNFSystem R)) ∧
      (∀ (R : Type) [CommRing R] {n : Nat} {axioms : List (AlgCircuit R n)},
        PNP.FunctionalLowerBoundMethodIPS.ROABPIPSProof R axioms →
        Nonempty (LinearIPSProof R axioms))) ∧
    -- (3) Constant-depth Geometric IPS embeds linearly into ConstDepthIPSProof
    (∀ (R : Type) [CommRing R] {Δ n : Nat} {axioms : List (MvPolynomial (Fin n) R)}
      (π : ConstDepthGeometricIPSProof R Δ axioms),
      ∃ π' : ConstDepthIPSProof R (Δ + 2) axioms,
        π'.cert.wireSize ≤ 10 * π.wireSize + 20) :=
  ⟨⟨fun _ _ _ _ _ π a h => ips_sound π a h,
    fun _ _ _ _ π => linearIPS_to_ips_size_le π⟩,
   ⟨fun R _ _ => PNP.FunctionalLowerBoundMethodIPS.ips_lin_p_simulates_roabp_ips_lin R,
    fun R _ _ => PNP.FunctionalLowerBoundMethodIPS.ips_p_simulates_roabp_ips_lin R,
    fun _ _ _ _ π => ⟨π.toLinearIPS⟩⟩,
   fun _ _ _ _ _ π => constDepthGeometricIPS_to_constDepthIPS π⟩

/-- **Bridge 2 (`lowDepth_bridge_fstw_subset_sum_hierarchy`):**
Connects our `GHT '22` depth-2 4-tensor Subset-Sum `AC⁰-ml-IPS` lower bound
(`PNP.LowDepthTensorSubsetSumIPSLB`) directly with the `FSTW` functional lower-bound method
(`fstw_depth3_ips_restrict_evalMatrix_rank_le`, `fstw_multilinear_ips_restrict_evalMatrix_rank_le`)
and the `SubsetSumROABPIPSLowerBound` progression (`binarySubsetSumAxiom`, `subsetSumUnivAxiom`,
`subsetSumUniv_multilinear_sps_ips_exp_lb`). -/
theorem lowDepth_bridge_fstw_subset_sum_hierarchy :
    -- (1) FSTW evaluation-matrix rank bounds for depth-3 and multilinear ΣΠΣ-IPS_LIN
    ((∀ (F : Type) [Field F] {n m d : Nat} {f : AlgCircuit F n},
        (∀ a : Fin n → Bool, f.eval (PNP.ROABPAndEvalDimension.boolVec a) ≠ 0) →
        ∀ (π : PNP.FunctionalLowerBoundMethodIPS.Depth3SPSIPSProof F [f]),
        (π.axMults ⟨0, by simp⟩).HasProdDegreeBound d →
        ∀ (active : Fin m → Fin n), Function.Injective active →
        ∀ (fixBool : Fin n → Bool) (g : AlgCircuit F m),
        (∀ b : Fin m → Bool,
          g.eval (PNP.ROABPAndEvalDimension.boolVec b) =
            f.eval (PNP.ROABPAndEvalDimension.boolVec
              (PNP.FunctionalLowerBoundMethodIPS.extendBoolFromMap active fixBool b))) →
        ∀ (σ : PNP.ROABPAndEvalDimension.VarOrder m) (t : Nat),
          (PNP.ROABPAndEvalDimension.evalMatrix σ (t := t)
            (PNP.FunctionalLowerBoundMethodIPS.invBoolPoly g)).rank ≤
            (π.axMults ⟨0, by simp⟩).size * 2 ^ d ∧
          (π.axMults ⟨0, by simp⟩).size ≤ π.size) ∧
      (∀ (F : Type) [Field F] [DecidableEq F] {n m : Nat} {f : AlgCircuit F n},
        (∀ a : Fin n → Bool, f.eval (PNP.ROABPAndEvalDimension.boolVec a) ≠ 0) →
        ∀ (π : PNP.FunctionalLowerBoundMethodIPS.Depth3SPSIPSProof F [f])
          (active : Fin m → Fin n), Function.Injective active →
        ∀ (fixBool : Fin n → Bool) (g : AlgCircuit F m),
        (∀ b : Fin m → Bool,
          g.eval (PNP.ROABPAndEvalDimension.boolVec b) =
            f.eval (PNP.ROABPAndEvalDimension.boolVec
              (PNP.FunctionalLowerBoundMethodIPS.extendBoolFromMap active fixBool b))) →
        ∀ (σ : PNP.ROABPAndEvalDimension.VarOrder m) (t : Nat),
          (PNP.ROABPAndEvalDimension.evalMatrix σ (t := t)
            (PNP.FunctionalLowerBoundMethodIPS.invBoolPoly g)).rank ≤
            ((PNP.FunctionalLowerBoundMethodIPS.restrictDepth3SPS active
              (PNP.ROABPAndEvalDimension.boolVec fixBool)
              (π.axMults ⟨0, by simp⟩)).gates.map
              fun G => 2 ^ PNP.FunctionalLowerBoundMethodIPS.mixedFactorCount σ t G).sum)) ∧
    -- (2) SubsetSumROABPIPSLowerBound axioms & exponential multilinear ΣΠΣ-IPS lower bound
    ((∀ (F S : Type) [CommRing F] [CommRing S] (n : Nat) (ι : F →+* S) (x : Fin n → S),
        (PNP.SubsetSumROABPIPSLowerBound.binarySubsetSumAxiom F n).evalHom ι x =
          1 + ∑ i : Fin n, (2 : S) ^ i.val * x i) ∧
      (∀ (F S : Type) [CommRing F] [CommRing S] (n : Nat) (ι : F →+* S)
        (x : Fin (n + n * n) → S),
        (PNP.SubsetSumROABPIPSLowerBound.subsetSumUnivAxiom F n).evalHom ι x =
          1 + ((PNP.SubsetSumROABPIPSLowerBound.strictPairs n).map fun p =>
            x (PNP.SubsetSumROABPIPSLowerBound.pairZVar p) *
              x ⟨p.1.val, by omega⟩ * x ⟨p.2.val, by omega⟩).sum) ∧
      (∀ (n : Nat), 30 ≤ n →
        ∀ (π : PNP.FunctionalLowerBoundMethodIPS.Depth3SPSIPSProof ℚ
          [PNP.SubsetSumROABPIPSLowerBound.subsetSumUnivAxiom ℚ n]),
        π.IsMultilinear → 2 ^ (n / 10 - 1) ≤ π.size)) ∧
    -- (3) GHT '22 depth-2 4-tensor Subset-Sum AC⁰-ml-IPS super-polynomial lift
    (∀ (Δ c k : Nat), 1 ≤ Δ →
      ∃ r d : Nat, ∃ hr : 2 ≤ r, ∃ hd : 3 ≤ d,
        let N := Fintype.card (WordVar (fibSturmianWord r d))
        let M := N + N ^ 4
        (tensor4SubsetSumCircuit ℚ N (-1)).WellFormed ∧
        (tensor4SubsetSumCircuit ℚ N (-1)).prodDepth ≤ 1 ∧
        (tensor4SubsetSumCircuit ℚ N (-1)).eval = tensor4SubsetSumPoly ℚ N (-1) ∧
        (∀ a : Fin M → Bool,
          MvPolynomial.eval (fun v => boolToField (F := ℚ) (a v))
            (tensor4SubsetSumPoly ℚ N (-1)) ≠ 0) ∧
        ∀ (e : WordVar (fibSturmianWord r d) ≃ Fin N)
          (π : ConstDepthLinearIPSProof ℚ Δ [tensor4SubsetSumPoly ℚ N (-1)]),
          IsMultilinearPoly
            (MvPolynomial.aeval (optVarEval (R := ℚ) (fun v => some (e.symm v)))
              (substVarOrConstCircuit (tensor4SpecMap ℚ hr hd e)
                (π.axMults[0]'(by rw [π.axLen]; simp))).eval) →
          c * (M + 2) ^ k < (π.axMults[0]'(by rw [π.axLen]; simp)).wireSize) :=
  ⟨⟨fun _ _ _ _ _ _ hnv π hd act hinj fix g hg σ t =>
      PNP.FunctionalLowerBoundMethodIPS.fstw_depth3_ips_restrict_evalMatrix_rank_le
        hnv π hd act hinj fix g hg σ t,
    fun _ _ _ _ _ _ hnv π act hinj fix g hg σ t =>
      PNP.FunctionalLowerBoundMethodIPS.fstw_multilinear_ips_restrict_evalMatrix_rank_le
        hnv π act hinj fix g hg σ t⟩,
   ⟨fun _ _ _ _ n ι x => PNP.SubsetSumROABPIPSLowerBound.binarySubsetSumAxiom_evalHom n ι x,
    fun _ _ _ _ n ι x => PNP.SubsetSumROABPIPSLowerBound.subsetSumUnivAxiom_evalHom n ι x,
    fun n hn π hml => PNP.SubsetSumROABPIPSLowerBound.subsetSumUniv_multilinear_sps_ips_exp_lb n hn π hml⟩,
   ght22_depth2_tensor4_subset_sum_beats_any_poly⟩

/-- **Bridge 3 (`lowDepth_bridge_lst_constDepth_atlas`):**
Connects `PNP.StraighteningAndConstantDepthIPSCore` (`multiples_isolated_constDepth_lb`,
`singleton_poly_evades_alg_natural_proof`, `constDepth_ips_multiples_lower_bound`) and
`PNP.ConstantDepthAlgebraicAndIPSAtlas` (`lst_pillar2_constant_depth_conversion_and_imm_lb`,
`lst_pillar3_straightening_debordering_and_constDepth_ips`, `lst_bridge_functional_ips`,
`lst_bridge_algebraic_natural_proofs`) with our `GHT '22` depth-2 axiom and `Andrews '25`
`VNC⁰` HSG / Geometric `IPS` theorems — resolving the determinantal simplicity gap. -/
theorem lowDepth_bridge_lst_constDepth_atlas :
    -- (1) StraighteningAndConstantDepthIPSCore: multiples-method LB & singleton natural-proof evasion
    ((∀ (F : Type) [Field F] {r d Δ Λ D : Nat},
        HasInvertibleUpTo F (max d D) → 2 ≤ r → 1 ≤ d → 1 ≤ Δ → 4 ≤ Λ →
        4 * Λ * lstBeta Λ (2 * (Δ + 2)) ≤ Nat.fib r →
        Λ * lstBeta Λ (2 * (Δ + 2)) ≤ d →
        ∀ (q : MvPolynomial (Fin (d * (4 ^ Nat.fib (r + 2) * 4 ^ Nat.fib (r + 2)))) F),
          q.coeff 0 ≠ 0 →
          (q * immPoly F (4 ^ Nat.fib (r + 2)) d).totalDegree ≤ D →
          ∀ C : ConstDepthAlgCircuit F (d * (4 ^ Nat.fib (r + 2) * 4 ^ Nat.fib (r + 2))),
            C.WellFormed → C.prodDepth ≤ Δ →
            C.eval = q * immPoly F (4 ^ Nat.fib (r + 2)) d →
            2 ^ (Nat.fib r * (Λ - 3)) ≤
              lstConvOverhead d * ((D + 1) * (4 * C.wireSize + 6) + 2)) ∧
      (∀ (p : Nat) [Fact p.Prime], 3 ≤ p →
        ∀ (N D : Nat) (target : MvPolynomial (Fin N) (ZMod p))
          (dist : MvPolynomial (PNP.AlgebraicNaturalProofsCore.MonomialBound N D) (ZMod p)),
          dist ≠ 0 → dist.totalDegree ≤ p - 2 →
          PNP.AlgebraicNaturalProofs.CoeffSparseProp N D p 1 (fun Q => Q = target) ∧
          ¬ (∀ c : PNP.AlgebraicNaturalProofsCore.MonomialBound N D → ZMod p,
              MvPolynomial.eval c dist ≠ 0 →
              PNP.AlgebraicNaturalProofsCore.polyOfCoeffVec N D c = target))) ∧
    -- (2) ConstantDepthAlgebraicAndIPSAtlas: LST IMM super-polynomial LB, Plücker straightening,
    --     functional IPS p-simulation, & algebraic natural proofs dichotomy
    ((∀ (Δ c k : Nat), 1 ≤ Δ →
        ∃ r d : Nat, 2 ≤ r ∧ 1 ≤ d ∧
          let n := 4 ^ Nat.fib (r + 2)
          let N := d * (n * n)
          ∀ C : ConstDepthAlgCircuit ℚ N,
            C.WellFormed → C.prodDepth ≤ Δ → C.eval = immPoly ℚ n d →
            c * (N + 2) ^ k < C.wireSize) ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R] {Δ n : Nat}
          {axioms : List (MvPolynomial (Fin n) R)},
          ConstDepthIPSProof R Δ axioms →
          ∀ a : Fin n → Bool,
            (∀ f ∈ axioms, MvPolynomial.eval (fun i => boolToField (F := R) (a i)) f = 0) →
            False) ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R],
        PNP.FunctionalLowerBoundMethodIPS.PSimulatesCircuit
          (PNP.FunctionalLowerBoundMethodIPS.linearIPSCircuitSystem R)
          (PNP.FunctionalLowerBoundMethodIPS.multilinearSPSIPSLinCircuitSystem R)) ∧
      (∀ (F : Type) [CommSemiring F] (n d : Nat)
          (C : PNP.AlgebraicNaturalProofs.PolyClass F n)
          (D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d),
        Nonempty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class) ↔
          ¬ PNP.AlgebraicNaturalProofs.UniversalHittingSet F n d C D_class)) ∧
    -- (3) Simplicity-gap resolution: depth-2 4-tensor Subset-Sum & degree-≤ 2 VNC⁰ Geometric IPS
    ((∀ (R : Type) [CommRing R] (n : Nat) (β : R),
        (tensor4SubsetSumCircuit R n β).prodDepth ≤ 1 ∧
        (tensor4SubsetSumCircuit R n β).eval = tensor4SubsetSumPoly R n β) ∧
      (∀ (R : Type) [CommRing R] {k : Nat} (H : AlgCircuit R k)
        (i : Fin (k + H.gates.length + 1)),
        (GetElem.getElem (vnc0GeoSystem H) i.val
          (by rw [vnc0GeoSystem_length]; exact i.isLt)).totalDegree ≤ 2)) := by
  have hp2 := PNP.ConstantDepthAlgebraicAndIPSAtlas.lst_pillar2_constant_depth_conversion_and_imm_lb
  have hp3 := PNP.ConstantDepthAlgebraicAndIPSAtlas.lst_pillar3_straightening_debordering_and_constDepth_ips
  have hb2 := PNP.ConstantDepthAlgebraicAndIPSAtlas.lst_bridge_functional_ips
  have hb4 := PNP.ConstantDepthAlgebraicAndIPSAtlas.lst_bridge_algebraic_natural_proofs
  exact ⟨⟨fun _ _ _ _ _ _ _ hinv hr hd hΔ hΛ hK hd_ge q hq0 hdeg C hWF hpd hev =>
      multiples_isolated_constDepth_lb hinv hr hd hΔ hΛ hK hd_ge q hq0 hdeg C hWF hpd hev,
    fun _ _ hp _ _ target dist hd hdeg =>
      singleton_poly_evades_alg_natural_proof hp target hd hdeg⟩,
   ⟨hp2.2.2.1,
    constDepth_ips_multiples_lower_bound.1.1,
    hb2.2.2.2.1,
    hb4.2.2⟩,
   ⟨fun R _ n β => ⟨(tensor4SubsetSumCircuit_spec R n β).2.1,
      (tensor4SubsetSumCircuit_spec R n β).2.2.1⟩,
    fun _ _ _ H i => (vnc0GeoSystem_degree_le_two H i).1⟩⟩

/-- **Bridge 4 (`lowDepth_bridge_berkowitz_pc_and_barriers`):**
Connects `PNP.HrubesTzameretArithProofCore` (`berkowitzDetCirc_pc_bounds`: exact `PC → PF`
depth-bounded proof-size translation) and `PNP.AlgebraicNaturalProofsBarrier`
(`five_barriers_p_vs_np_and_vp_synthesis`: succinct hitting-set exclusion of algebraic natural
proofs) with our unconditional `VNC⁰` HSG and Geometric `IPS` theorems. -/
theorem lowDepth_bridge_berkowitz_pc_and_barriers :
    -- (1) Hrubeš–Tzameret Berkowitz PC -> PF simulation bounds
    (∀ (R : Type) [CommRing R] {n : Nat} {hyps : List (Nat × Nat)} {lhs rhs : Nat}
      (π : PNP.HrubesTzameretArithProofCore.PCProof R (n * n) hyps lhs rhs) {K : Nat},
      PNP.HrubesTzameretArithProofCore.AllWireDepthBounded π.b K →
      π.maxDepth ≤ K ∧
      (PNP.HrubesTzameretArithProofCore.pcProof_to_pfProof π).size ≤
        π.lines.length * (900 * 2 ^ (K + 1) + 2000) + 4 * 2 ^ (K + 1) + 6) ∧
    -- (2) AlgebraicNaturalProofsBarrier: succinct hitting sets exclude algebraic natural proofs
    (∀ (F : Type) [CommSemiring F] (n d S_vp S_D d_D : Nat),
      PNP.AlgebraicNaturalProofs.SuccinctHittingSet F n d
        (PNP.AlgebraicNaturalProofsCore.AlgCircuitClass F n S_vp d)
        (PNP.AlgebraicNaturalProofsCore.AlgCircuitClass F
          (PNP.AlgebraicNaturalProofsCore.monomialDim n d) S_D d_D) →
      IsEmpty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d
        (PNP.AlgebraicNaturalProofsCore.AlgCircuitClass F n S_vp d)
        (PNP.AlgebraicNaturalProofsCore.AlgCircuitClass F
          (PNP.AlgebraicNaturalProofsCore.monomialDim n d) S_D d_D))) ∧
    -- (3) Andrews '25 unconditional VNC⁰ HSG & VP vs. constant-depth Geometric IPS separation
    (∀ (Δ c k : Nat),
      ∃ r d : Nat, 2 ≤ r ∧ 1 ≤ d ∧
        let n := 4 ^ Nat.fib (r + 2)
        let N := d * (n * n)
        ∃ H : AlgCircuit ℚ N,
          H.toMvPoly = immPoly ℚ n d ∧
          (circuitToVNC0Map H).IsVNC0 ∧
          (∃ π_vp : GeometricIPSProof ℚ (vnc0GeoSystem H), π_vp.size = 3 * H.gates.length + 8) ∧
          (∀ π : ConstDepthGeometricIPSProof ℚ Δ (vnc0GeoSystem H),
            π.cert.eval.totalDegree ≤ c * ((vnc0GeoSystem H).length + 2) ^ k →
            c * ((vnc0GeoSystem H).length + 2) ^ k < π.wireSize)) := by
  have hfive := PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis
  refine ⟨fun _ _ _ _ _ _ π _ hK => PNP.HrubesTzameretArithProofCore.berkowitzDetCirc_pc_bounds π hK,
    hfive.2.2.2.2.1, fun Δ c k => ?_⟩
  obtain ⟨r, d, hr, hd, H, hH, _, _, _, hvp, hlb⟩ :=
    andrews25_constDepth_geometric_ips_beats_any_poly Δ c k
  exact ⟨r, d, hr, hd, H, hH, circuitToVNC0Map_isVNC0 H, hvp, hlb⟩

/-! ## Section 3: Final Unified Capstone (Isolated Arithmetic Consistency) -/

/-- **Unified Bridge Atlas (`lowDepth_and_geometric_ips_bridge_atlas`):**
Master capstone combining all three new pillars (`GHT '22` depth-2 4-tensor Subset-Sum `AC⁰-ml-IPS`
lower bound + asymmetric/symmetric/finite-field witnesses, `Andrews '25` unconditional `VNC⁰`
hitting-set generator + `𝔽₂` vanishing guard, and `Andrews '25` Geometric `IPS` linear-size `VP`
upper bound vs. super-polynomial constant-depth lower bound) with all live repository bridges
(`IdealProofSystemCore`, `FunctionalLowerBoundMethodIPS`, `SubsetSumROABPIPSLowerBound`,
`StraighteningAndConstantDepthIPSCore`, `ConstantDepthAlgebraicAndIPSAtlas`,
`HrubesTzameretArithProofCore`, `AlgebraicNaturalProofsBarrier`, and `GrandBarrierSynthesis`).

`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to this single
final capstone theorem; all three pillars and all four bridges above are completely free of
arithmetic consistency hypotheses. -/
theorem lowDepth_and_geometric_ips_bridge_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- Pillar 1: GHT '22 depth-2 4-tensor Subset-Sum AC⁰-ml-IPS LB + sharpness witnesses
    ((∀ (Δ c k : Nat), 1 ≤ Δ →
        ∃ r d : Nat, ∃ hr : 2 ≤ r, ∃ hd : 3 ≤ d,
          let N := Fintype.card (WordVar (fibSturmianWord r d))
          let M := N + N ^ 4
          (tensor4SubsetSumCircuit ℚ N (-1)).WellFormed ∧
          (tensor4SubsetSumCircuit ℚ N (-1)).prodDepth ≤ 1 ∧
          (tensor4SubsetSumCircuit ℚ N (-1)).eval = tensor4SubsetSumPoly ℚ N (-1) ∧
          (∀ a : Fin M → Bool,
            MvPolynomial.eval (fun v => boolToField (F := ℚ) (a v))
              (tensor4SubsetSumPoly ℚ N (-1)) ≠ 0) ∧
          ∀ (e : WordVar (fibSturmianWord r d) ≃ Fin N)
            (π : ConstDepthLinearIPSProof ℚ Δ [tensor4SubsetSumPoly ℚ N (-1)]),
            IsMultilinearPoly
              (MvPolynomial.aeval (optVarEval (R := ℚ) (fun v => some (e.symm v)))
                (substVarOrConstCircuit (tensor4SpecMap ℚ hr hd e)
                  (π.axMults[0]'(by rw [π.axLen]; simp))).eval) →
            c * (M + 2) ^ k < (π.axMults[0]'(by rw [π.axLen]; simp)).wireSize) ∧
      ((evalMatrix4x4 (asymTensor4Eval (R := ℚ)) 1).rank = 4 ∧
        (evalMatrix4x4 (asymTensor4Eval (R := ZMod 17)) 1).rank = 4 ∧
        asymTensor4Eval (R := ZMod 2) true false false false - 1 = 0 ∧
        asymTensor4Eval (R := ZMod 3) false false false true - 1 = 0 ∧
        (evalMatrix4x4 (symTensor4Eval (R := ℚ)) 1).rank ≤ 3)) ∧
    -- Pillar 2: Andrews '25 unconditional VNC⁰ HSG for AC⁰_ℚ + 𝔽₂ guard
    ((∀ (Δ c k : Nat),
        ∃ r d : Nat, 2 ≤ r ∧ 1 ≤ d ∧
          let n := 4 ^ Nat.fib (r + 2)
          let N := d * (n * n)
          ∃ H : AlgCircuit ℚ N,
            H.toMvPoly = immPoly ℚ n d ∧
            H.gates.length ≤ 8 * d * (n ^ 3 + n ^ 2) + 2 ∧
            let G := circuitToVNC0Map H
            G.IsVNC0 ∧
            ∀ C : ConstDepthAlgCircuit ℚ (N + H.gates.length + 1),
              C.WellFormed → C.prodDepth ≤ Δ → C.eval ≠ 0 →
              C.wireSize ≤ c * (N + H.gates.length + 3) ^ k →
              C.eval.totalDegree ≤ c * (N + H.gates.length + 3) ^ k →
              G.compose C.eval ≠ 0 ∧
              ∃ a : Fin (N + H.gates.length) → ℚ, MvPolynomial.eval (G.evalPoint a) C.eval ≠ 0) ∧
      ((MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ≠ 0 ∧
        ∀ a : Fin 1 → ZMod 2,
          MvPolynomial.eval a (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0) = 0)) ∧
    -- Pillar 3: Andrews '25 Geometric IPS linear-size VP UB vs. super-polynomial AC⁰ LB
    ((∀ (Δ c k : Nat),
        ∃ r d : Nat, 2 ≤ r ∧ 1 ≤ d ∧
          let n := 4 ^ Nat.fib (r + 2)
          let N := d * (n * n)
          ∃ H : AlgCircuit ℚ N,
            H.toMvPoly = immPoly ℚ n d ∧
            H.gates.length ≤ 8 * d * (n ^ 3 + n ^ 2) + 2 ∧
            (∀ i : Fin (N + H.gates.length + 1),
              (GetElem.getElem (vnc0GeoSystem H) i.val
                (by rw [vnc0GeoSystem_length]; exact i.isLt)).totalDegree ≤ 2) ∧
            (∀ (S : Type) [CommRing S] [Nontrivial S] (ι : ℚ →+* S)
              (a : Fin (N + H.gates.length) → S),
              (∀ j : Fin (vnc0GeoSystem H).length,
                MvPolynomial.eval₂ ι a (GetElem.getElem (vnc0GeoSystem H) j.val j.isLt) = 0) → False) ∧
            (∃ π_vp : GeometricIPSProof ℚ (vnc0GeoSystem H), π_vp.size = 3 * H.gates.length + 8) ∧
            (∀ π : ConstDepthGeometricIPSProof ℚ Δ (vnc0GeoSystem H),
              π.cert.eval.totalDegree ≤ c * ((vnc0GeoSystem H).length + 2) ^ k →
              c * ((vnc0GeoSystem H).length + 2) ^ k < π.wireSize)) ∧
      (∀ (R : Type) [CommRing R] {Δ n : Nat} {axioms : List (MvPolynomial (Fin n) R)}
        (π : ConstDepthGeometricIPSProof R Δ axioms),
        ∃ π' : ConstDepthIPSProof R (Δ + 2) axioms,
          π'.cert.wireSize ≤ 10 * π.wireSize + 20)) ∧
    -- Live Bridges 1–4: IPS hierarchy, FSTW Subset-Sum, LST Atlas, Berkowitz PC, & ANP barrier
    ((∀ (R : Type) [CommRing R] [Nontrivial R],
        PNP.BussFregePHP.PSimulates
          (ipsCNFSystem R)
          (PNP.FunctionalLowerBoundMethodIPS.roabpIPSLinCNFSystem R)) ∧
      (∀ (n : Nat), 30 ≤ n →
        ∀ (π : PNP.FunctionalLowerBoundMethodIPS.Depth3SPSIPSProof ℚ
          [PNP.SubsetSumROABPIPSLowerBound.subsetSumUnivAxiom ℚ n]),
        π.IsMultilinear → 2 ^ (n / 10 - 1) ≤ π.size) ∧
      (∀ (R : Type) [CommRing R] {n : Nat} {hyps : List (Nat × Nat)} {lhs rhs : Nat}
        (π : PNP.HrubesTzameretArithProofCore.PCProof R (n * n) hyps lhs rhs) {K : Nat},
        PNP.HrubesTzameretArithProofCore.AllWireDepthBounded π.b K →
        π.maxDepth ≤ K ∧
        (PNP.HrubesTzameretArithProofCore.pcProof_to_pfProof π).size ≤
          π.lines.length * (900 * 2 ^ (K + 1) + 2000) + 4 * 2 ^ (K + 1) + 6) ∧
      (∀ (F : Type) [CommSemiring F] (n d : Nat)
          (C : PNP.AlgebraicNaturalProofs.PolyClass F n)
          (D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d),
        Nonempty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class) ↔
          ¬ PNP.AlgebraicNaturalProofs.UniversalHittingSet F n d C D_class)) ∧
    -- GrandBarrierSynthesis (isolated Consistent Peano)
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
        False)) := by
  have hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨lowDepth_pillar1_ght22_depth2_tensor4_ips_lb.2.2.1,
      ⟨lowDepth_pillar1_ght22_depth2_tensor4_ips_lb.2.2.2.1.2.2,
       lowDepth_pillar1_ght22_depth2_tensor4_ips_lb.2.2.2.2.1.2.2,
       lowDepth_pillar1_ght22_depth2_tensor4_ips_lb.2.2.2.2.2.1,
       lowDepth_pillar1_ght22_depth2_tensor4_ips_lb.2.2.2.2.2.2.1,
       lowDepth_pillar1_ght22_depth2_tensor4_ips_lb.2.2.2.2.2.2.2.1.2⟩⟩,
    ⟨lowDepth_pillar2_andrews25_vnc0_hsg.2.1,
     lowDepth_pillar2_andrews25_vnc0_hsg.2.2.1⟩,
    ⟨lowDepth_pillar3_andrews25_geometric_ips_lb.2.2.1,
     lowDepth_pillar3_andrews25_geometric_ips_lb.2.1⟩,
    ⟨lowDepth_bridge_ideal_proof_systems.2.1.2.1,
     lowDepth_bridge_fstw_subset_sum_hierarchy.2.1.2.2,
     lowDepth_bridge_berkowitz_pc_and_barriers.1,
     lowDepth_bridge_lst_constDepth_atlas.2.1.2.2.2⟩,
    ⟨hcore.2.1, hfour.2.2.2.1⟩⟩

end PNP.LowDepthAndGeometricIPSBridgeAtlas
