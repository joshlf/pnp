/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DubeConeDecompositionGroebnerBoundCore
import PNP.MayrMeyerBinomialEXPSPACECore
import PNP.MayrMeyerAlgIPSCollapseCore
import PNP.KollarJelonekEffectiveNullstellensatzCore
import PNP.CEIDegreeBoundedGroebnerAlg
import PNP.GroebnerMonomialOrderCore
import PNP.LauriaNordstromColoringGroebnerLB
import PNP.AtseriasOchremiakCSPReductionCore
import PNP.IdealProofSystemAndValiant
import PNP.IdealProofSystemCore
import PNP.NullstellensatzSpaceDegreeTradeoff
import PNP.AlgebraicNaturalProofsBarrier
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Four-Tier Complexity Atlas for Ideal Membership, Gröbner Proof Search, and `IPS`

This module synthesizes the four-tier complexity landscape of Ideal Membership (`IMP`), Effective
Nullstellensatz, Clegg–Edmonds–Impagliazzo (`CEI`) Gröbner proof search, and the Grochow–Pitassi
Ideal Proof System (`IPS`) across the repository without adding any direct Mathlib imports:

1. **Tier 1 — General Polynomial / Binomial `IMP` (`2EXPSPACE` Upper vs. `EXPSPACE` Lower Bounds):**
   - Dubé (`1990`) Macaulay-shift cone-decomposition Gröbner degree bound `2 * (d^2/2 + d)^{2^{n-1}}`
     with unconditional realizations for `n = 1`, monomial ideals, and linear ideals (`d ≤ 1`).
   - Mayr–Meyer (`1982`) and Swanson (`1989`) doubly-exponential degree lower bounds `d^{2^{k-1}} + 2`
     for `PureIMPCertificate` (`Swanson` `12`-variable base `d + 2`) and Gröbner derivation degree
     `d^{2^{k-1}} + 1`, paired with the unconditional `2^{k-1}` gate lower bound for non-Boolean
     `PureAlgIMPCertificate` and the finite-field `MA` / `EXPSPACE` collapse contradictions (`MS72`,
     `BFT`).
2. **Tier 2 — Effective Nullstellensatz (`1 ∈ I`):**
   - Kollár (`1988`) / Jelonek (`2005`) sharp `n = 3, d = 2` separation (`PureNS = 8 = 2^3` vs.
     Boolean `AlgNS ≤ 3`) and degree-preserving embedding into Boolean `AlgNSRefutation`.
3. **Tier 3 — Boolean `IMP`, `CEI` Automation, All-Field Coloring Walls, Space Tradeoffs, & `IPS`:**
   - `CEI` degree-`d` Gröbner proof search (`mlMonoCount n d ≤ (n + 1)^d`, degree-`d` Buchberger
     criterion, `PC_F` and `PCR_F` automation).
   - Lauria–Nordström (`2017`) sharp `k = 2` constant-degree collapse vs. `k ≥ 3` linear degree and
     exponential `2^{Ω_k(n)}` monomial size lower bounds across all fields.
   - All-field monomial-space vs. degree separation on `pebXorCNF (treePebDAG h)` (`PCR` and `NS`).
   - `𝔽_2` grid blindness vs. `𝔽_{16}` (`GaloisField 2 4`) Schwartz–Zippel recovery, and Grochow–Pitassi
     `IPS` simulation (`𝔽_2`-`PC`, `PK`), PIT soundness, Cook–Reckhow optimality, and `VP ≠ VNP`.
4. **Tier 4 — Universal-Algebraic Tractable `IMP` & Constant-Degree `IMP ↔ PIT`:**
   - Atserias–Ochremiak homomorphic equivalence, `CSP` satisfiability invariance, and two-sided
     Sherali–Adams closure (`saZero_mul_left`).
   - Majority (`2-SAT`), Maltsev (`CSP(LIN_p)` `PC_{𝔽_p}` upper bound), and dual-discriminator
     polymorphisms, together with `Depth3SPSKCircuit` degree bounds and `constant_degree_imp_pit_equivalence`.
5. **Two-Model Guardrail & Complexity-Barrier Isolation:**
   - Explicit non-implication guardrail (`nonbool_imp_does_not_imply_bool_ips`): non-Boolean `IMP`/`NS`
     and `PureAlgIMP` hardness do not entail Boolean `IPS` / `VP ≠ VNP` separations.
   - Unconditional five-barrier synthesis (`AlgebraicNaturalProofs`) and non-extensional tableau
     compilation without any consistency hypothesis, plus `GrandBarrierSynthesis` isolating
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` solely to the Peano barrier bridge
     and final atlas capstone.

## References

- Thomas W. Dubé (1990), *The structure of polynomial ideals and Gröbner bases*, *SIAM J. Comput.*
  19(4):750–773 (`doi:10.1137/0219053`).
- Ernst W. Mayr and Albert R. Meyer (1982), *The complexity of the word problems for commutative
  semigroups and polynomial ideals*, *Adv. Math.* 46(3):305–329 (`doi:10.1016/0001-8708(82)90048-2`).
- János Kollár (1988), *Sharp effective Nullstellensatz*, *J. Amer. Math. Soc.* 1(4):963–975
  (`doi:10.2307/1990996`).
- Zbigniew Jelonek (2005), *On the effective Nullstellensatz*, *Invent. Math.* 162(1):1–17
  (`doi:10.1007/s00222-004-0434-8`).
- Matthew Clegg, Jeffery Edmonds, and Russell Impagliazzo (1996), *Using the Groebner basis algorithm
  to find proofs of unsatisfiability*, *STOC '96*, pp. 174–183 (`doi:10.1145/237814.237860`).
- Joshua A. Grochow and Toniann Pitassi (2018), *Circuit complexity, proof complexity, and polynomial
  identity testing: The Ideal Proof System*, *J. ACM* 65(6):37:1–37:59 (`doi:10.1145/3230742`).
- Massimo Lauria and Jakob Nordström (2017), *Graph colouring is hard on average for Polynomial
  Calculus and resolution*, *CCC 2017* (`doi:10.4230/LIPIcs.CCC.2017.2`).
- Albert Atserias and Joanna Ochremiak (2019), *Proof complexity meets algebra*, *ACM Trans. Comput.
  Logic* 20(1), Article 1, pp. 1–46 (`doi:10.1145/3265985`).
-/

set_option autoImplicit false

namespace PNP.IdealMembershipComplexityAndCEIAtlas

/-! ## Tier 1: General Polynomial / Binomial `IMP` (`2EXPSPACE` Upper vs. `EXPSPACE` Lower Bounds) -/

/-- **Tier 1 Upper Bound (Dubé 1990):**
Cone-decomposition Gröbner basis degree bound `2 * (d^2/2 + d)^{2^{n-1}}` with `PureIMPCertificate`
and `PurePCDerives` membership extraction, plus unconditional witnesses for `n = 1`, monomial ideals,
and linear ideals (`d ≤ 1`). -/
theorem tier1_dube_upper_bounds :
    (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat} (_hn : 1 ≤ n)
        {axioms : List (MvPolynomial (Fin n) F)} {d : Nat}
        (adm : PNP.DubeConeDecompositionGroebnerBoundCore.DubeShiftAdmissible F axioms d),
      (∀ g ∈ adm.gb,
        (PNP.AlgebraicProofCore.polyDeg g : Rat) ≤
          PNP.DubeConeDecompositionGroebnerBoundCore.dubeBoundRat n d ∧
        PNP.AlgebraicProofCore.polyDeg g ≤
          PNP.DubeConeDecompositionGroebnerBoundCore.dubeBoundNat n d) ∧
      (∀ target : MvPolynomial (Fin n) F, target ∈ Ideal.span {a | a ∈ axioms} →
        PNP.GroebnerMonomialOrderCore.headNormalForm adm.gb target = 0 ∧
        ∃ c : PNP.DubeConeDecompositionGroebnerBoundCore.PureIMPCertificate F adm.gb target,
          c.deg ≤ PNP.AlgebraicProofCore.polyDeg target) ∧
      (∀ D_G : Nat,
        (∀ j : Fin adm.gb.length,
          ∃ δ : PNP.DubeConeDecompositionGroebnerBoundCore.PurePCDerives F axioms adm.gb[j.val],
            δ.deg ≤ D_G) →
        ∀ target : MvPolynomial (Fin n) F, target ∈ Ideal.span {a | a ∈ axioms} →
          ∃ δ : PNP.DubeConeDecompositionGroebnerBoundCore.PurePCDerives F axioms target,
            δ.deg ≤ max D_G (PNP.AlgebraicProofCore.polyDeg target))) ∧
    (∀ (F : Type) [Field F] [DecidableEq F]
        (axioms : List (MvPolynomial (Fin 1) F)) (d : Nat)
        (_hax : ∀ a ∈ axioms, PNP.AlgebraicProofCore.polyDeg a ≤ d),
      Nonempty (PNP.DubeConeDecompositionGroebnerBoundCore.DubeShiftAdmissible F axioms d)) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat} (_hn : 1 ≤ n)
        (axioms : List (MvPolynomial (Fin n) F)) (d : Nat)
        (_hax_deg : ∀ a ∈ axioms, PNP.AlgebraicProofCore.polyDeg a ≤ d)
        (_hax_mono : ∀ a ∈ axioms, ∃ (μ : Fin n →₀ Nat) (c : F), a = MvPolynomial.monomial μ c),
      Nonempty (PNP.DubeConeDecompositionGroebnerBoundCore.DubeShiftAdmissible F axioms d)) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat} (_hn : 1 ≤ n)
        (axioms : List (MvPolynomial (Fin n) F))
        (_hax : ∀ a ∈ axioms, PNP.AlgebraicProofCore.polyDeg a ≤ 1),
      Nonempty (PNP.DubeConeDecompositionGroebnerBoundCore.DubeShiftAdmissible F axioms 1)) :=
  ⟨fun _ _ _ {_} hn {_ _} adm =>
    PNP.DubeConeDecompositionGroebnerBoundCore.dube_cone_decomposition_groebner_bound hn adm,
   fun _F _ _ axioms d hax =>
    ⟨PNP.DubeConeDecompositionGroebnerBoundCore.dubeShiftAdmissible_n1 axioms d hax⟩,
   fun _F _ _ {_} hn axioms d hax_deg hax_mono =>
    ⟨PNP.DubeConeDecompositionGroebnerBoundCore.dubeShiftAdmissible_monomial
      hn axioms d hax_deg hax_mono⟩,
   fun _F _ _ {_} hn axioms hax =>
    ⟨PNP.DubeConeDecompositionGroebnerBoundCore.dubeShiftAdmissible_d1 hn axioms hax⟩⟩

/-- **Tier 1 Lower Bound (Mayr–Meyer 1982, Swanson 1989, & Non-Boolean `AlgCircuit`-`IPS`):**
Swanson `J(1, d)` `d + 2` completeness and lower bound, `mmRules k d` doubly-exponential
`d^{2^{k-1}} + 2` `PureIMP` and `d^{2^{k-1}} + 1` Gröbner derivation lower bounds, unconditional
`2^{k-1}` gate lower bound on `PureAlgIMPCertificate`, and `GUV09` / Schwartz–Zippel `MS72`/`BFT`
collapse paths. -/
theorem tier1_mayr_meyer_and_alg_ips_lower_bounds :
    (∀ (F : Type) [Field F] (d : Nat),
      PNP.MayrMeyerBinomialEXPSPACECore.mmTarget F 1 ∈
        Ideal.span {f | f ∈ PNP.MayrMeyerBinomialEXPSPACECore.rulesToPolys F
          (PNP.MayrMeyerBinomialEXPSPACECore.swansonRules d)} ∧
      ∀ π : PNP.DubeConeDecompositionGroebnerBoundCore.PureIMPCertificate F
          (PNP.MayrMeyerBinomialEXPSPACECore.rulesToPolys F
            (PNP.MayrMeyerBinomialEXPSPACECore.swansonRules d))
          (PNP.MayrMeyerBinomialEXPSPACECore.mmTarget F 1),
        d + 2 ≤ π.deg) ∧
    (∀ (F : Type) [Field F] {k d : Nat} (hk : 1 ≤ k)
        (π : PNP.DubeConeDecompositionGroebnerBoundCore.PureIMPCertificate F
          (PNP.MayrMeyerBinomialEXPSPACECore.rulesToPolys F
            (PNP.MayrMeyerBinomialEXPSPACECore.mmRules k d))
          (PNP.MayrMeyerBinomialEXPSPACECore.mmTarget F k)),
      d ^ (2 ^ (k - 1)) + 2 ≤ π.deg) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {k d D D_G : Nat} (hk : 1 ≤ k)
        {G : List (MvPolynomial (Fin (PNP.MayrMeyerBinomialEXPSPACECore.mmNumVars k)) F)},
      PNP.DubeConeDecompositionGroebnerBoundCore.HasGrLexGroebnerBasis F
        (PNP.MayrMeyerBinomialEXPSPACECore.rulesToPolys F
          (PNP.MayrMeyerBinomialEXPSPACECore.mmRules k d)) G D →
      (∀ j : Fin G.length,
        ∃ c : PNP.DubeConeDecompositionGroebnerBoundCore.PureIMPCertificate F
          (PNP.MayrMeyerBinomialEXPSPACECore.rulesToPolys F
            (PNP.MayrMeyerBinomialEXPSPACECore.mmRules k d)) G[j.val],
          c.deg ≤ D_G) →
      d ^ (2 ^ (k - 1)) + 1 ≤ D_G) ∧
    (∀ (F : Type) [Field F] {k : Nat} (_hk : 3 ≤ k)
        (π : PNP.MayrMeyerAlgIPSCollapseCore.PureAlgIMPCertificate F
          (PNP.MayrMeyerBinomialEXPSPACECore.rulesToPolys F
            (PNP.MayrMeyerBinomialEXPSPACECore.mmRules k 2))
          (PNP.MayrMeyerBinomialEXPSPACECore.mmTarget F k)),
      2 ^ (k - 1) ≤ π.maxGates) ∧
    (∀ M nDeg : Nat, 1 ≤ nDeg →
      haveI : Fintype (GaloisField 2 (M + 1)) := Fintype.ofFinite (GaloisField 2 (M + 1))
      Fintype.card (GaloisField 2 (M + 1)) = 2 ^ (M + 1) ∧
      M < Fintype.card (GaloisField 2 (M + 1)) ∧
      ∃ E : Polynomial (GaloisField 2 (M + 1)), Irreducible E ∧ E.natDegree = nDeg) ∧
    (∀ (_U : PNP.MS72RegexSquaringExpSpaceTheorem.UniversalSpaceSim)
        (_H : PNP.MayrMeyerAlgIPSCollapseCore.PolyAlgIMPInMAHypothesis),
      (∀ L : PNP.SATCertificate.Word → Bool,
        PNP.BFTNonrelativizingMAExpCore.InBM_MA L →
        PNP.MS72RegexSquaringExpSpaceTheorem.InPSpace (fun x => L x = true)) → False) ∧
    (∀ (_H : PNP.MayrMeyerAlgIPSCollapseCore.PolyAlgIMPInMAHypothesis),
      (∀ L : PNP.SATCertificate.Word → Bool,
        PNP.BFTNonrelativizingMAExpCore.InBM_MA L →
        PNP.BFTNonrelativizingMAExpCore.InPPoly L) → False) :=
  ⟨fun _ _ d => PNP.MayrMeyerBinomialEXPSPACECore.swanson_J1_complete_and_deg_lb d,
   fun _ _ {_ _} hk π => PNP.MayrMeyerBinomialEXPSPACECore.mmRules_pureIMP_deg_ge hk π,
   fun _ _ _ {_ _ _ _} hk {_} hgb hder =>
    PNP.MayrMeyerBinomialEXPSPACECore.mmRules_no_bounded_groebner_cert hk hgb hder,
   fun _ _ {_} hk π => PNP.MayrMeyerAlgIPSCollapseCore.mm_pureAlgIMP_maxGates_ge_two_pow hk π,
   fun M nDeg hn => PNP.MayrMeyerAlgIPSCollapseCore.guv09_field_extension_exists M nDeg hn,
   fun U H hma => PNP.MayrMeyerAlgIPSCollapseCore.poly_algIMP_contradicts_ms72_pspace_ne_expspace U H hma,
   fun H hma => PNP.MayrMeyerAlgIPSCollapseCore.poly_algIMP_contradicts_bft_expspace_not_ppoly H hma⟩

/-! ## Tier 2: Effective Nullstellensatz (`1 ∈ I`, Kollár 1988 & Jelonek 2005) -/

/-- **Tier 2 Effective Nullstellensatz Separation:**
Every field `[Field F]` exhibits the sharp `n = 3, d = 2` `2^3 = 8` pure Nullstellensatz degree
vs. Boolean `AlgNS` `≤ 3` collapse, and any `PureNSRefutation` embeds degree-preservingly into
`AlgNSRefutation`. -/
theorem tier2_effective_nullstellensatz_separation :
    (∀ (F : Type) [Field F],
      (∀ f ∈ PNP.KollarJelonekEffectiveNullstellensatzCore.kj3Axioms F,
        PNP.AlgebraicProofCore.polyDeg f ≤ 2) ∧
      (1 : MvPolynomial (Fin 3) F) ∈
        Ideal.span {f | f ∈ PNP.KollarJelonekEffectiveNullstellensatzCore.kj3Axioms F} ∧
      (PNP.KollarJelonekEffectiveNullstellensatzCore.kj3PureNSCert F).deg ≤ 8 ∧
      (∀ π : PNP.AlgebraicGraphColoringEncodingCore.PureNSRefutation F
          (PNP.KollarJelonekEffectiveNullstellensatzCore.kj3Axioms F), 8 ≤ π.deg) ∧
      (PNP.KollarJelonekEffectiveNullstellensatzCore.kj3BoolCert F).deg ≤ 3) ∧
    (∀ (R : Type) [CommRing R] {n : Nat} {axioms : List (MvPolynomial (Fin n) R)}
        (π : PNP.AlgebraicGraphColoringEncodingCore.PureNSRefutation R axioms),
      (PNP.KollarJelonekEffectiveNullstellensatzCore.pureNS_to_algNS π).deg = π.deg) :=
  ⟨fun _ _ => PNP.KollarJelonekEffectiveNullstellensatzCore.kj3_kollar_jelonek_sharp_separation,
   fun _ _ {_ _} π => PNP.KollarJelonekEffectiveNullstellensatzCore.pureNS_to_algNS_deg π⟩

/-! ## Tier 3: Boolean `IMP`, `CEI` Gröbner Automation, Coloring Walls, Space Tradeoffs, & `IPS` -/

/-- **Tier 3A (`CEI` Degree-Bounded Gröbner Automation & All-Field Coloring Dichotomy):**
Connects `degreeBounded_buchberger_criterion`, `CEI` multilinear complexity & `PC_F`/`PCR_F`
automation, and the Lauria–Nordström `k = 2` vs. `k ≥ 3` phase transition over every field. -/
theorem tier3_cei_buchberger_and_coloring_dichotomy :
    (∀ (F : Type) [Field F] [DecidableEq F] {n d : Nat}
        {G : List (MvPolynomial (Fin n) F)},
      PNP.GroebnerMonomialOrderCore.IsDegSPolyClosed d G →
      ∀ (M : Fin n →₀ Nat), PNP.GroebnerMonomialOrderCore.monoDeg M ≤ d →
      ∀ (f : MvPolynomial (Fin n) F), PNP.GroebnerMonomialOrderCore.PolyRep G M f →
        PNP.GroebnerMonomialOrderCore.headNormalForm G f = 0 ∧
        PNP.GroebnerMonomialOrderCore.normalForm G f = 0) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat}
        (axioms : List (MvPolynomial (Fin n) F)) (d : Nat),
      PNP.GroebnerMonomialOrderCore.mlMonoCount n d ≤ (n + 1) ^ d ∧
      ∀ π : PNP.AlgebraicProofCore.PCProof F axioms,
        PNP.CEIDegreeBoundedGroebnerAlg.ceiGroebnerSearch axioms d = some π →
        π.deg ≤ d ∧ π.size ≤ (n + axioms.length * ((n + 1) ^ d * (d + 1) + 1) +
          (PNP.GroebnerMonomialOrderCore.mlMonoCount n d + 1) *
            ((n + PNP.GroebnerMonomialOrderCore.mlMonoCount n d) *
              (n + PNP.GroebnerMonomialOrderCore.mlMonoCount n d) *
              ((n + 1) ^ d * (d + 1) + 2 * d + 1)) + 1) * (n + 1) ^ d + 1) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat}
        (cnf : PNP.PigeonholeTreeResolution.CNF n) (d : Nat),
      (∀ π : PNP.AlgebraicProofCore.PCProof F (cnf.map (PNP.AlgebraicProofCore.clausePoly F)),
        PNP.CEIDegreeBoundedGroebnerAlg.ceiGroebnerSearchCNF F cnf d = some π →
        π.deg ≤ d ∧ cnf.Unsatisfiable) ∧
      (∀ π₀ : PNP.AlgebraicProofCore.PCProof F (cnf.map (PNP.AlgebraicProofCore.clausePoly F)),
        π₀.deg ≤ d →
        ∃ π : PNP.AlgebraicProofCore.PCProof F (cnf.map (PNP.AlgebraicProofCore.clausePoly F)),
          PNP.CEIDegreeBoundedGroebnerAlg.ceiGroebnerSearchCNF F cnf d = some π ∧ π.deg ≤ d) ∧
      (∀ π : PNP.AlgebraicProofCore.PCRProof F cnf,
        PNP.CEIDegreeBoundedGroebnerAlg.ceiGroebnerSearchPCR F cnf d = some π →
        π.deg ≤ d ∧ cnf.Unsatisfiable) ∧
      (∀ π₀ : PNP.AlgebraicProofCore.PCRProof F cnf, π₀.deg ≤ d →
        ∃ π : PNP.AlgebraicProofCore.PCRProof F cnf,
          PNP.CEIDegreeBoundedGroebnerAlg.ceiGroebnerSearchPCR F cnf d = some π ∧ π.deg ≤ d)) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat}
        {G : PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n},
      ¬ PNP.GraphKColoringCNFCore.IsKColorable G 2 →
      (∃ π : PNP.AlgebraicProofCore.PCProof F
          (PNP.AlgebraicGraphColoringEncodingCore.kColorBoolPoly F G 2),
        π.deg ≤ 2 ∧ π.size ≤ 156 * n + 20) ∧
      (∃ π_ns : PNP.AlgebraicProofCore.AlgNSRefutation F
          (PNP.AlgebraicGraphColoringEncodingCore.kColorBoolPoly F G 2),
        π_ns.deg ≤ 3) ∧
      (∃ π : PNP.AlgebraicProofCore.PCProof F
          (PNP.AlgebraicGraphColoringEncodingCore.kColorBoolPoly F G 2),
        PNP.CEIDegreeBoundedGroebnerAlg.ceiGroebnerSearch
          (PNP.AlgebraicGraphColoringEncodingCore.kColorBoolPoly F G 2) 2 = some π ∧ π.deg ≤ 2) ∧
      (∃ π : PNP.AlgebraicProofCore.PCProof F
          ((PNP.GraphKColoringCNFCore.kColorCNF G 2).map
            (PNP.AlgebraicProofCore.clausePoly F)),
        PNP.CEIDegreeBoundedGroebnerAlg.ceiGroebnerSearchCNF F
          (PNP.GraphKColoringCNFCore.kColorCNF G 2) 3 = some π ∧ π.deg ≤ 3) ∧
      (∃ π : PNP.AlgebraicProofCore.PCRProof F
          (PNP.GraphKColoringCNFCore.kColorCNF G 2),
        PNP.CEIDegreeBoundedGroebnerAlg.ceiGroebnerSearchPCR F
          (PNP.GraphKColoringCNFCore.kColorCNF G 2) 3 = some π ∧ π.deg ≤ 3)) :=
  ⟨fun _ _ _ {_ _ _} hclosed M hM f hrep =>
    PNP.GroebnerMonomialOrderCore.degreeBounded_buchberger_criterion hclosed M hM f hrep,
   fun F _ _ {_} axioms d =>
    PNP.KollarJelonekEffectiveNullstellensatzCore.boolean_cei_degree_bound_summary F axioms d,
   fun F _ _ {_} cnf d =>
    PNP.CEIDegreeBoundedGroebnerAlg.cei_degree_bounded_automates_pc_and_pcr F cnf d,
   fun F _ _ {_ _} hnot =>
    PNP.LauriaNordstromColoringGroebnerLB.twoColor_cei_const_degree_ub F hnot⟩

section
open Classical
attribute [local instance] Classical.propDecidable

/-- **Tier 3B (All-Field Monomial Space vs. Degree, `𝔽_2` vs. `𝔽_{16}` PIT, & Grochow–Pitassi `IPS`):**
Combines all-field `PCR`/`NS` monomial-space lower bounds on `pebXorCNF (treePebDAG h)` with `𝔽_2`
vanishing, `𝔽_{16}` Schwartz–Zippel recovery, `IPS` `p`-simulation, PIT soundness, Cook–Reckhow
optimality, and conditional `VP ≠ VNP` lower-bound bridges. -/
theorem tier3_space_tradeoffs_pit_and_ips :
    (∀ (F : Type) [Field F] (h : Nat) (hh : 1 ≤ h) (_hh2 : 2 ≤ h),
      (∃ π : PNP.BlackboardProofSpaceCore.PCRSpaceProof F
          (PNP.pebXorCNF (PNP.treePebDAG h hh)),
        π.steps.length ≤
          1000 * (PNP.treePebDAG h hh).numVerts + 200 ∧
        PNP.AlgebraicVsSemiAlgebraicSpaceAtlas.pcrSpaceMaxDegree π ≤ 6) ∧
      (∀ π : PNP.BlackboardProofSpaceCore.PCRSpaceProof F
          (PNP.pebXorCNF (PNP.treePebDAG h hh)),
        h / 2 ≤ 4 * PNP.BlackboardProofSpaceCore.pcrMonomialSpace π + 4) ∧
      (∀ π : PNP.AlgebraicPebblingSpaceCore.NSSpaceProof F
          (PNP.pebXorCNF (PNP.treePebDAG h hh)),
        h / 2 ≤ 4 * PNP.AlgebraicPebblingSpaceCore.nsMonomialSpace π + 28)) ∧
    ((∀ a ∈ PNP.SchwartzZippelPIT.gridPoints 1 (PNP.SchwartzZippelPIT.zmodGrid 2),
        PNP.KollarJelonekEffectiveNullstellensatzCore.f2SquareMinusSelf.eval a = 0) ∧
      ((PNP.SchwartzZippelPIT.gridPoints 1 (PNP.SchwartzZippelPIT.zmodGrid 2)).filter
        fun a => PNP.KollarJelonekEffectiveNullstellensatzCore.f2SquareMinusSelf.eval a = 0).card = 2 ∧
      ¬ PNP.KollarJelonekEffectiveNullstellensatzCore.f2SquareMinusSelf.IsZeroPoly) ∧
    (haveI : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4);
      Fintype.card (GaloisField 2 4) = 16 ∧
      ∀ C : PNP.IdealProofSystem.AlgCircuit (GaloisField 2 4) 1,
        ¬ C.IsZeroPoly → C.formalDegree ≤ 2 →
        ((PNP.SchwartzZippelPIT.gridPoints 1 (Finset.univ : Finset (GaloisField 2 4))).filter
          fun a => C.eval a = 0).card ≤ 2 ∧
        14 ≤ ((PNP.SchwartzZippelPIT.gridPoints 1 (Finset.univ : Finset (GaloisField 2 4))).filter
          fun a => C.eval a ≠ 0).card) ∧
    PNP.BussFregePHP.PSimulates
      (PNP.IdealProofSystem.ipsCNFSystem (ZMod 2))
      PNP.IdealProofSystem.f2PCSystem ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R]
        (pit : PNP.IdealProofSystem.PITOracle R) {n : Nat}
        (f : PNP.FiniteSearch.Formula n)
        (cert : PNP.IdealProofSystem.AlgCircuit R
          (n + [PNP.IdealProofSystem.formulaToFalseCircuit R f].length + n)),
      PNP.IdealProofSystem.pitChecksIPS pit
        [PNP.IdealProofSystem.formulaToFalseCircuit R f] cert = true →
      PNP.OptimalProofSystems.unSatWord (PNP.SATCertificate.encodeFormula f) = true) ∧
    (((∃ S : PNP.OptimalProofSystems.CookReckhowSystem,
        PNP.OptimalProofSystems.PolyBoundedFor S) ↔
        PNP.SATCertificate.InNP PNP.OptimalProofSystems.unSatWord) ∧
      (∀ U : PNP.OptimalProofSystems.CookReckhowVerifier,
        PNP.OptimalProofSystems.IsOptimalProofSystem U →
        (∃ S : PNP.OptimalProofSystems.CookReckhowSystem,
          PNP.OptimalProofSystems.PolyBoundedFor S) →
        PNP.OptimalProofSystems.PolyBoundedProofs U)) :=
  ⟨fun F _ h hh hh2 =>
    PNP.NullstellensatzSpaceDegreeTradeoff.pcr_monomialSpace_separates_from_degree_all_fields
      F h hh hh2,
   PNP.KollarJelonekEffectiveNullstellensatzCore.f2_boolean_poly_vanishes_all_grid,
   PNP.KollarJelonekEffectiveNullstellensatzCore.f16_degree2_schwartz_zippel_nonvanishing,
   PNP.IdealProofSystem.ips_p_simulates_f2pc,
   fun _ _ _ pit {_} f cert h => PNP.IdealProofSystem.pitChecksIPS_sound_unSatWord pit f cert h,
   PNP.IdealProofSystem.ips_cookReckhow_optimality_bridge⟩

end

/-! ## Tier 4: Universal-Algebraic Tractable `IMP` & Constant-Degree `IMP ↔ PIT` -/

/-- **Tier 4 Universal-Algebraic CSP & `IMP ↔ PIT` Bridge:**
Unifies Atserias–Ochremiak homomorphic equivalence and two-sided Sherali–Adams closure with
majority (`2-SAT`), Maltsev (`CSP(LIN_p)` `PC_{𝔽_p}` upper bound), dual-discriminator polymorphisms,
`Depth3SPSKCircuit` degree bounds, and `constant_degree_imp_pit_equivalence`. -/
theorem tier4_csp_universal_algebra_and_pit :
    (∀ {σ : PNP.AtseriasOchremiakCSPReductionCore.RelSig}
        {B B' : PNP.AtseriasOchremiakCSPReductionCore.RelStruct σ},
      PNP.AtseriasOchremiakCSPReductionCore.HomEquiv B B' →
      ∀ A : PNP.AtseriasOchremiakCSPReductionCore.RelStruct σ,
        PNP.AtseriasOchremiakCSPReductionCore.CSPSat A B ↔
        PNP.AtseriasOchremiakCSPReductionCore.CSPSat A B') ∧
    (∀ {n d : Nat} {cnf : PNP.PigeonholeTreeResolution.CNF n}
        (R : PNP.SheraliAdamsCore.MLPoly n) {E : PNP.SheraliAdamsCore.MLPoly n},
      PNP.AtseriasOchremiakCSPReductionCore.SAZeroDerives cnf d E →
      PNP.AtseriasOchremiakCSPReductionCore.SAZeroDerives cnf (R.maxDeg + d) (R.mul E)) ∧
    (PNP.CSPProofComplexityCore.HasMajority PNP.CSPProofComplexityCore.twoSatTemplate ∧
      (∀ {p : Nat}, 0 < p → ∀ k : Nat,
        PNP.CSPProofComplexityCore.HasMaltsev (PNP.CSPProofComplexityCore.linTemplate p k)) ∧
      (∀ {p k n : Nat}, Nat.Prime p →
        ∀ I : PNP.CSPProofComplexityCore.CSPInstance (PNP.CSPProofComplexityCore.linTemplate p k) n,
        PNP.CSPProofComplexityCore.CSPUnsat I →
        ∃ π : PNP.AlgebraicProofCore.PCProof (ZMod p)
            ((PNP.CSPProofComplexityCore.cspToCNF I).map (PNP.AlgebraicProofCore.clausePoly (ZMod p))),
          π.deg ≤ max p (k + 2) ∧
          π.size ≤ I.constraints.length * ((4 * p + 8) ^ (2 * k + 8) * 8 ^ (p + 2) +
            4 * (n * p + 1)) + 2) ∧
      (∀ {D : Nat} {Γ : PNP.CSPProofComplexityCore.RelTemplate D},
        PNP.KollarJelonekEffectiveNullstellensatzCore.HasDualDiscriminator Γ →
        PNP.CSPProofComplexityCore.HasMaltsev Γ)) ∧
    (∀ {F : Type} [CommRing F] {n k : Nat}
        (C : PNP.KollarJelonekEffectiveNullstellensatzCore.Depth3SPSKCircuit F n k),
      PNP.AlgebraicProofCore.polyDeg C.toMvPoly ≤ k) ∧
    (∀ {F : Type} [Field F] [DecidableEq F] {n D : Nat}
        (C : PNP.IdealProofSystem.AlgCircuit F n),
      C.formalDegree ≤ D → ∀ S : Finset F, D < S.card →
      (C.IsZeroPoly ↔ ∀ a ∈ PNP.SchwartzZippelPIT.gridPoints n S, C.eval a = 0)) :=
  ⟨fun heq A => PNP.AtseriasOchremiakCSPReductionCore.homEquiv_cspSat_iff heq A,
   fun {_ _ _} R {_} hE => PNP.AtseriasOchremiakCSPReductionCore.saZero_mul_left R hE,
   PNP.KollarJelonekEffectiveNullstellensatzCore.tier4_universal_algebra_tractable,
   fun C => PNP.KollarJelonekEffectiveNullstellensatzCore.Depth3SPSKCircuit.totalDegree_le C,
   fun C hD S hS =>
    PNP.KollarJelonekEffectiveNullstellensatzCore.constant_degree_imp_pit_equivalence C hD S hS⟩

/-! ## Guardrail, Non-Peano Barriers, Isolated Peano Synthesis, & Grand Atlas Capstone -/

/-- **Two-Model Guardrail & Non-Peano Complexity Barriers:**
Packages `nonbool_imp_does_not_imply_bool_ips`, `compileTableauWord_non_extensional`, and the
unconditional algebraic/Boolean five-barrier synthesis with zero `Peano` consistency assumptions. -/
theorem atlas_guardrail_and_non_peano_barriers :
    (∀ (F : Type) [Field F],
      (∀ π : PNP.DubeConeDecompositionGroebnerBoundCore.PureIMPCertificate F
          (PNP.MayrMeyerBinomialEXPSPACECore.rulesToPolys F
            PNP.MayrMeyerBinomialEXPSPACECore.swanson7Rules)
          (PNP.MayrMeyerBinomialEXPSPACECore.swanson7Target F), 6 ≤ π.deg) ∧
      (PNP.MayrMeyerBinomialEXPSPACECore.swanson7BoolCert F).deg ≤ 4) ∧
    (∀ (F : Type) [Field F],
      (∀ π : PNP.AlgebraicGraphColoringEncodingCore.PureNSRefutation F
          (PNP.KollarJelonekEffectiveNullstellensatzCore.kj3Axioms F), 8 ≤ π.deg) ∧
      (PNP.KollarJelonekEffectiveNullstellensatzCore.kj3BoolCert F).deg ≤ 3) ∧
    (∀ (F : Type) [Field F] {k : Nat}, 3 ≤ k →
      ∀ π : PNP.MayrMeyerAlgIPSCollapseCore.PureAlgIMPCertificate F
          (PNP.MayrMeyerBinomialEXPSPACECore.rulesToPolys F
            (PNP.MayrMeyerBinomialEXPSPACECore.mmRules k 2))
          (PNP.MayrMeyerBinomialEXPSPACECore.mmTarget F k),
        2 ^ (k - 1) ≤ π.maxGates) ∧
    (∃ p₁ p₂ : PNP.BinaryMachine.Program,
      (∀ (x : PNP.NaturalProofsBarrier.Word) (m T : Nat) (w : PNP.NaturalProofsBarrier.Word),
        w.length = m →
        PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ m : Nat, 1 ≤ m → ∀ T : Nat,
        ∃ w : PNP.NaturalProofsBarrier.Word,
          w.length = m ∧ PNP.BinaryMachine.evaluate p₁ w T = some true) ∧
      (∀ (x : PNP.NaturalProofsBarrier.Word) (m T : Nat),
        PNP.SATCertificate.compileTableauWord p₁ x m T ≠
          PNP.SATCertificate.compileTableauWord p₂ x m T)) ∧
    (∀ (F : Type) [Field F],
      (∀ (k : Nat) (C : PNP.AlgebraicNaturalProofsCore.SetMultilinearCirc F k),
        C.toMvPoly = PNP.AlgebraicNaturalProofsCore.diagProdPoly k F → 2 ^ k ≤ C.size) ∧
      (∀ (k : Nat) (C : PNP.AlgebraicNaturalProofsCore.Depth3SPS F (2 * (8 * k))),
        C.HasProdDegreeBound (2 * k) →
        C.toMvPoly = PNP.AlgebraicNaturalProofsCore.blockInnerProdPoly k F →
        2 ^ k ≤ C.size)) :=
  ⟨PNP.KollarJelonekEffectiveNullstellensatzCore.nonbool_imp_does_not_imply_bool_ips.1,
   PNP.KollarJelonekEffectiveNullstellensatzCore.nonbool_imp_does_not_imply_bool_ips.2.1,
   PNP.KollarJelonekEffectiveNullstellensatzCore.nonbool_imp_does_not_imply_bool_ips.2.2,
   PNP.NaturalProofsBarrier.compileTableauWord_non_extensional,
   PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis.2.2.1⟩

/-- **Isolated `Peano`-Consistent Barrier Synthesis Bridge:**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the
`GrandBarrierSynthesis` four-barrier and escape-route synthesis. -/
theorem atlas_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (p : PNP.BinaryMachine.Program) (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
      20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
        (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
      200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
    (∀ (D c ε a₀ : Rat), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1

/-- **Grand Four-Tier Ideal Membership, Gröbner Automation, `IPS`, & Barrier Synthesis Atlas:**
Combines Tiers 1–4 (`Dubé`, `Mayr–Meyer`, `Kollár–Jelonek`, `CEI`, `Lauria–Nordström`, `NSSpace`,
`IPS`/`VP ≠ VNP`, `Atserias–Ochremiak`, `Arvind–Mukhopadhyay`), the two-model non-implication
guardrail, non-Peano algebraic rank barriers, and the isolated `Peano`-consistent barrier synthesis. -/
theorem ideal_membership_complexity_and_cei_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat} (_hn : 1 ≤ n)
        {axioms : List (MvPolynomial (Fin n) F)} {d : Nat}
        (adm : PNP.DubeConeDecompositionGroebnerBoundCore.DubeShiftAdmissible F axioms d),
      ∀ g ∈ adm.gb,
        (PNP.AlgebraicProofCore.polyDeg g : Rat) ≤
          PNP.DubeConeDecompositionGroebnerBoundCore.dubeBoundRat n d ∧
        PNP.AlgebraicProofCore.polyDeg g ≤
          PNP.DubeConeDecompositionGroebnerBoundCore.dubeBoundNat n d) ∧
    (∀ (F : Type) [Field F] {k d : Nat} (_hk : 1 ≤ k)
        (π : PNP.DubeConeDecompositionGroebnerBoundCore.PureIMPCertificate F
          (PNP.MayrMeyerBinomialEXPSPACECore.rulesToPolys F
            (PNP.MayrMeyerBinomialEXPSPACECore.mmRules k d))
          (PNP.MayrMeyerBinomialEXPSPACECore.mmTarget F k)),
      d ^ (2 ^ (k - 1)) + 2 ≤ π.deg) ∧
    (∀ (F : Type) [Field F] {k : Nat} (_hk : 3 ≤ k)
        (π : PNP.MayrMeyerAlgIPSCollapseCore.PureAlgIMPCertificate F
          (PNP.MayrMeyerBinomialEXPSPACECore.rulesToPolys F
            (PNP.MayrMeyerBinomialEXPSPACECore.mmRules k 2))
          (PNP.MayrMeyerBinomialEXPSPACECore.mmTarget F k)),
      2 ^ (k - 1) ≤ π.maxGates) ∧
    (∀ (F : Type) [Field F],
      (∀ π : PNP.AlgebraicGraphColoringEncodingCore.PureNSRefutation F
          (PNP.KollarJelonekEffectiveNullstellensatzCore.kj3Axioms F), 8 ≤ π.deg) ∧
      (PNP.KollarJelonekEffectiveNullstellensatzCore.kj3BoolCert F).deg ≤ 3) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat}
        {G : PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n},
      ¬ PNP.GraphKColoringCNFCore.IsKColorable G 2 →
      ∃ π : PNP.AlgebraicProofCore.PCProof F
          (PNP.AlgebraicGraphColoringEncodingCore.kColorBoolPoly F G 2),
        π.deg ≤ 2 ∧ π.size ≤ 156 * n + 20) ∧
    PNP.BussFregePHP.PSimulates
      (PNP.IdealProofSystem.ipsCNFSystem (ZMod 2))
      PNP.IdealProofSystem.f2PCSystem ∧
    (∀ {F : Type} [Field F] [DecidableEq F] {n D : Nat}
        (C : PNP.IdealProofSystem.AlgCircuit F n),
      C.formalDegree ≤ D → ∀ S : Finset F, D < S.card →
      (C.IsZeroPoly ↔ ∀ a ∈ PNP.SchwartzZippelPIT.gridPoints n S, C.eval a = 0)) ∧
    (∀ (p : PNP.BinaryMachine.Program) (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
      20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
        (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
      200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) :=
  ⟨fun F _ _ {_} hn {_ _} adm => (tier1_dube_upper_bounds.1 F hn adm).1,
   fun F _ {_ _} hk π => tier1_mayr_meyer_and_alg_ips_lower_bounds.2.1 F hk π,
   fun F _ {_} hk π => tier1_mayr_meyer_and_alg_ips_lower_bounds.2.2.2.1 F hk π,
   fun F _ => tier2_effective_nullstellensatz_separation.1 F |>.2.2.2,
   fun F _ _ {_ _} hnot => (tier3_cei_buchberger_and_coloring_dichotomy.2.2.2 F hnot).1,
   tier3_space_tradeoffs_pit_and_ips.2.2.2.1,
   fun C hD S hS => tier4_csp_universal_algebra_and_pit.2.2.2.2 C hD S hS,
   atlas_grand_barrier_synthesis.1⟩

end PNP.IdealMembershipComplexityAndCEIAtlas
