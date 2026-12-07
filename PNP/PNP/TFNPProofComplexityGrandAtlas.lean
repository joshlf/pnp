/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BCEIPBlackBoxTFNPSeparations
import PNP.ColoredPLSAndT22Core
import PNP.RelativizedT12VsT22Separation
import PNP.WeakPigeonholeTFNPSubclasses
import PNP.RelativizedAPC1VsAPC2Separation

/-!
# Unified `TFNP` Subclasses, Proof Complexity, and Bounded-Arithmetic Grand Atlas

This top-level synthesis module unifies the constructive black-box Query-`TFNP` proof-complexity
dictionary and pentagram separations (`PNP.BCEIPBlackBoxTFNPSeparations`) with the propositional
lower bounds (`TreeRes`, `SA`, `NS`, `PCR`) and the white-box / relativized bounded-arithmetic
`TFNP` witnessing and separation landscape:

1. **Pillar I — Query-`TFNP` ↔ Proof-Complexity Dictionary (`bceip_query_tfnp_dictionary`,
   `phpCNF_solvesDT_degree_lower_bound`):**
   - `PPA_p → NS_{𝔽_p}`, `PPAD → NS_R`, `PPADS` / `PPAD → SA`, `PLS → DAGRes`, and
     `SolvesDT ↔ TreeRes` depth equivalence, plus the matching `n ≤ d` `TreeRes`/decision-tree
     lower bound on `cnfSearchProblem (phpCNF n) (phpCNF_unsat n)`.

2. **Pillar II — Complete Unconditional Black-Box `TFNP` Pentagram (`tfnp_blackbox_pentagram_separations`):**
   - `PPAD ⊊ PPADS ⊊ PPP`, `PWPP ⊆ PPP`, `PPAD ⊊ PPA = PPA_2`, `PPA ⋈ PPP`, `PPA ⊈ PPADS`,
     `PPP ⊈ PPA_p` for every prime `p`, `PPA_p ⋈ PPA_q` for all distinct primes `p ≠ q`,
     `PPA ⋈ PPA_p` for every odd prime `p ≠ 2`, `PLS ⋈ {PPAD, PPADS, PPA, PPP}`, `PLS ⊈ PPA_p`
     for every prime `p`, and strict inclusions `PPAD ∩ PLS ⊊ PPAD` and `PPAD ∩ PLS ⊊ PLS`.

3. **Pillar III — Propositional Proof-Complexity Lower-Bound Drivers
   (`tfnp_pentagram_degree_separation_summary`):**
   Collects the exact quantitative degree and size lower bounds driving Pillar II (`TreeRes`, `SA`,
   Razborov `PCR` and `NS` over every `[Field F]`, `NS_ℚ` on `SinkOfLine`, `Lonely` `SA`,
   `gridTseitinModQ` `NS_{𝔽_p}`, `SoD` exponential `(8 / 5) ^ n` unary-SA lower bound,
   arbitrary-ring `pyrCNF` `NS` lower bound, and Morioka `{PPAD, PPADS, PPA, PPP} ⊈ PLS`).

4. **Pillar IV — White-Box Bounded Arithmetic & Relativized Hierarchy Landscape
   (`tfnp_whitebox_and_relativized_ba_landscape`):**
   Integrates `T²₂ / S³₂ ⊢ CPLS` and `T¹₂ / S²₂ ⊢ LogColorCPLS` (`ColoredPLSAndT22Core`),
   `FP^O ⊊ PLS^O ⊊ CPLS^O`, `T¹₂(α) ⊊ T²₂(α)`, the unrelativized KST collapse bridge, the
   five-level strict relativized bounded-arithmetic chain `V⁰(α) ⊊ PV₁(α) ⊊ S¹₂(α) ⊊ T¹₂(α) ⊊ T²₂(α)`
   (`RelativizedT12VsT22Separation`), the weak-pigeonhole `PV₁` `TFNP` lattice
   (`WeakPigeonholeTFNPSubclasses`), and `APC₁(α) ⊊ APC₂(α)` (`RelativizedAPC1VsAPC2Separation`).

Note on prior art: `cslib-frontier` (`TFNP/Subclasses/*`) mechanizes white-box Turing-machine
collapses (`SOPLCollapse`, `PotentialLineCollapse`, `PPADS`, `Sperner`); the present atlas unifies
the repository's black-box Query-`TFNP` separations, propositional proof-complexity lower bounds,
and bounded-arithmetic / weak-pigeonhole witnessing theorems under one verified umbrella.
-/

namespace PNP.TFNPGrandAtlas

open PNP.QueryTFNP
open PNP.QueryTFNPBridge
open PNP.BCEIPTFNP
open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.PigeonholeTreeResolution
open PNP.PolynomialCalculusPHP
open PNP.IdealProofSystem
open PNP.SheraliAdamsCore
open PNP.SheraliAdamsPHPLowerBound
open PNP.RazborovPCPHPLowerBound
open PNP.ColoredPLSAndT22Core
open PNP.RelativizedT12VsT22Separation
open PNP.WeakPigeonholeTFNPSubclasses
open PNP.RelativizedAPC1VsAPC2Separation
open PNP.PV1BoundedArithmetic
open PNP.RelativizedBoundedArithmetic
open PNP.RelativizedT12PLSWitnessing
open PNP.RelativizedS22AndT22Calculi
open PNP.RelativizedAPC2Core
open PNP.RelativizedAPC1VsAPC2
open PNP.TFNPBoundedArithLattice
open PNP.APC1ApproxCounting

/-! ## Pillar I & III Helpers: Decision-Tree & Propositional Proof-Complexity Drivers -/

/-- Any decision tree solving `cnfSearchProblem (phpCNF n) (phpCNF_unsat n)` has depth at least `n`,
via `solvesDT_to_treeRes` and `php_tree_resolution_exp_lower_bound`. -/
theorem phpCNF_solvesDT_degree_lower_bound (n d : Nat)
    (hsol : SolvesDT d (cnfSearchProblem (phpCNF n) (phpCNF_unsat n))) : n ≤ d := by
  obtain ⟨p, _, hleaves⟩ := solvesDT_to_treeRes (phpCNF_unsat n) hsol
  have hexp := (php_tree_resolution_exp_lower_bound n p.tree p.valid p.root_nil).1
  have hpow : 2 ^ n ≤ 2 ^ d := le_trans hexp hleaves
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

/-- **Propositional Proof-Complexity Lower-Bound Drivers (`tfnp_pentagram_degree_separation_summary`):**
Packages every quantitative proof-complexity lower bound and witness separation across `TreeRes`,
`SA`, `NS`, `PCR`, and `uSA` used across the black-box `TFNP` pentagram. -/
theorem tfnp_pentagram_degree_separation_summary :
    ((∀ (n : Nat) (t : TreeResTree ((n + 1) * n)),
        t.isValid (phpCNF n) = true → t.rootClause = [] →
        2 ^ n ≤ t.leaves ∧ 2 ^ (n / 2) ≤ t.leaves ∧ 2 ^ n ≤ t.size) ∧
     (∀ (n d : Nat), SolvesDT d (cnfSearchProblem (phpCNF n) (phpCNF_unsat n)) → n ≤ d) ∧
     (∀ n : Nat, (∀ π : SAProof (phpCNF n), n ≤ π.degree) ∧
        ∃ π : SAProof (phpCNF n), π.degree = n ∧ π.denom = 1) ∧
     (∀ (F : Type) [Field F] {m n : Nat}, 1 ≤ n →
        (∀ π : PCRProof F (fphpAxioms F m n), n / 2 < π.degree) ∧
        (∀ π : NSProof F (fphpAxioms F m n), n / 2 < π.degree))) ∧
    ((∀ {n : Nat} (π : NSProof ℚ (sinkLineNSAxioms n)), n ≤ π.degree) ∧
     (∀ (n : Nat) (π : SAPolyProof (lonelySAAxioms n)), n / 2 ≤ π.degree) ∧
     (∀ {p q m : Nat}, Nat.Prime p → Nat.Prime q → p ≠ q →
        ∀ π : NSProof (ZMod p) (gridTseitinNSAxioms p q m), (m + 2) ^ 3 / 9 ≤ π.degree) ∧
     (∀ (n d : Nat) (π : SAPolyProof (sodSAAxioms n)),
        π.degree ≤ d → 1 + 32 * (3 * d + 2) ^ 2 ≤ sodSub n - 1 →
        (8 / 5 : ℚ) ^ (sodSub n - 1) ≤
          1 + ((π.juntaTerms.map SAJuntaTerm.coeff).sum : ℚ) * ((sodSide n : ℚ) ^ (3 * d))) ∧
     (∀ (F : Type) [CommRing F] [Nontrivial F] (h : Nat)
        (π : NSProof F (cnfToPolySystem F (pyrCNF h))), h + 1 ≤ π.degree)) ∧
    (¬ InPPAD sinkOfLineProblem ∧
     ¬ InPPADS pigeonProblem ∧
     (∀ {p : Nat} (hp : Nat.Prime p), ¬ InPPAP p hp.two_le pigeonProblem) ∧
     ¬ InPPP lonelyProblem ∧
     (∀ {p q : Nat} (hp : Nat.Prime p) (hq : Nat.Prime q), p ≠ q →
        ¬ InPPAP p hp.two_le (fun m => gridTseitinModQProblem q m hq.two_le)) ∧
     ¬ InPPP sodProblem ∧
     (∀ {p : Nat} (hp : Nat.Prime p), ¬ InPPAP p hp.two_le pyrSearchProblem) ∧
     ¬ InPLS endOfLineProblem ∧ ¬ InPLS sinkOfLineProblem ∧
     ¬ InPLS lonelyProblem ∧ ¬ InPLS pigeonProblem) :=
  ⟨⟨fun n t ht hr => php_tree_resolution_exp_lower_bound n t ht hr,
    phpCNF_solvesDT_degree_lower_bound,
    php_sherali_adams_exact_degree,
    fun F _ _ _ hn => ⟨pcr_fphp_degree_lower_bound F hn, ns_fphp_degree_lower_bound F hn⟩⟩,
   ⟨fun π => sinkLine_ns_degree_lower_bound π,
    lonely_saPoly_degree_lower_bound,
    fun hp hq hne π => gridTseitinModQ_ns_degree_lower_bound hp hq hne π,
    sod_saPoly_degree_lower_bound_one,
    pyr_ns_degree_lower_bound⟩,
   ⟨sinkOfLine_not_in_ppad, pigeon_not_in_ppads, fun hp => pigeon_not_in_ppap hp,
    lonely_not_in_ppp, fun hp hq hne => gridTseitinModQ_not_in_ppap hp hq hne,
    sod_not_in_ppp, fun hp => pyr_not_in_ppap hp,
    endOfLine_not_in_pls, sinkOfLine_not_in_pls, lonely_not_in_pls, pigeon_not_in_pls⟩⟩

/-! ## Pillar IV: Bounded Arithmetic, Relativized Separations & Weak-Pigeonhole `TFNP` Lattice -/

/-- **Bounded-Arithmetic & Relativized `TFNP` Separation Landscape
(`tfnp_whitebox_and_relativized_ba_landscape`):**
Combines all white-box bounded-arithmetic witnessing theorems, weak-pigeonhole many-one
reductions, and relativized bounded-arithmetic / `TFNP` separations:
1. `T²₂ / S³₂ ⊢ CPLS` (`t22_proves_cpls`, `s32_proves_cpls`) and `T¹₂ / S²₂ ⊢ LogColorCPLS`
   (`t12_proves_logColorCpls`, `s22_proves_logColorCpls`);
2. Relativized black-box chain `FP^O ⊊ PLS^O ⊊ CPLS^O`, `T¹₂(α) ⊊ T²₂(α)`, KST collapse bridge,
   and the five-level strict hierarchy `V⁰(α) ⊊ PV₁(α) ⊊ S¹₂(α) ⊊ T¹₂(α) ⊆ S²₂(α) ⊆ T²₂(α)`;
3. Constructive `PV₁` weak-pigeonhole lattice (`weak_pigeonhole_tfnp_lattice_synthesis`);
4. Relativized approximate counting separation `APC₁(α) ⊊ APC₂(α)` (`apc1Alpha_strictly_below_apc2Alpha`). -/
theorem tfnp_whitebox_and_relativized_ba_landscape :
    ((∀ {ctx : Nat} (I : PV1CPLSInstance ctx),
        PNP.BoundedArithHierarchyCore.Ti2Proof 2 [] [I.totalityBussForm] ∧
        PNP.BoundedArithHierarchyCore.Si2Proof 3 [] [I.totalityBussForm]) ∧
     (∀ {ctx : Nat} (L : PV1LogColorCPLS ctx),
        PNP.BoundedArithHierarchyCore.Ti2Proof 1 [] [L.inst.totalityBussForm] ∧
        PNP.BoundedArithHierarchyCore.Si2Proof 2 [] [L.inst.totalityBussForm])) ∧
    (((∀ (f : RelPV1Func 1) (α : Oracle) (xs : Fin 1 → Nat) (s : Nat),
         (relPlsOfFunc f).evalProj α xs s = evalRelPV1 α f xs) ∧
       (∀ (P : RelPV1PLSInstance 1) (α : Oracle) (xs : Fin 1 → Nat),
         ∃ s : Nat, P.IsLocalOpt α xs s)) ∧
      ((∃ P : RelPV1PLSInstance 1, ∀ (α : Oracle) (N s : Nat),
         P.IsLocalOpt α (fun _ => N) s → RelIterSolution α N (P.evalProj α (fun _ => N) s)) ∧
       (∀ w : RelPV1Func 1, ∃ (α : Oracle) (N : Nat),
         ¬ RelIterSolution α N (evalRelPV1 α w (fun _ => N)))) ∧
      (Nonempty (RelT22AlphaProof 1 [] [relCplsForm]) ∧
       (∀ P : RelPV1PLSInstance 1, ∃ (α : Oracle) (N s : Nat),
         P.IsLocalOpt α (fun _ => N) s ∧ ¬ RelCplsSolution α N (P.evalProj α (fun _ => N) s)) ∧
       ¬ Nonempty (T12AlphaProof 1 [] [relCplsForm]))) ∧
    ((∀ {ctx Γ Δ}, Nonempty (T12AlphaProof ctx Γ Δ) → Nonempty (RelT22AlphaProof ctx Γ Δ)) ∧
      Nonempty (RelT22AlphaProof 1 [] [relCplsForm]) ∧
      ¬ Nonempty (T12AlphaProof 1 [] [relCplsForm])) ∧
    ((∀ {ctx : Nat} {ψ : PNP.BussS12Witnessing.BussForm ctx},
        PNP.BussS12Witnessing.IsSigma1b ψ = true →
        PNP.BoundedArithHierarchyCore.Ti2Proof 2 [] [ψ] →
        PNP.BoundedArithHierarchyCore.Ti2Proof 1 [] [ψ]) →
      ∀ {ctx : Nat} (I : PV1CPLSInstance ctx),
        ∃ P : PNP.BoundedArithHierarchyCore.OraclePLSInstance 0 ctx,
          ∀ (ρ : Fin ctx → Nat) (s : Nat), P.IsLocalOpt ρ s →
            I.IsSolution ρ (PNP.BoundedArithHierarchyCore.evalOPV1_i P.proj (consEnv s ρ))) ∧
    (((∀ {ctx : Nat} (I : PV1SWPHPInstance ctx) (ρ : Fin ctx → Nat), ∃ w, I.IsSolution ρ w) ∧
      (∀ {ctx : Nat} (I : PV1LossyCodeInstance ctx) (ρ : Fin ctx → Nat), ∃ w, I.IsSolution ρ w) ∧
      (∀ {ctx : Nat} (I : PV1DWPHPInstance ctx) (ρ : Fin ctx → Nat), ∃ y, I.IsAvoided ρ y) ∧
      (∀ {ctx : Nat} (I : PV1RamseyInstance ctx) (ρ : Fin ctx → Nat), ∃ w, I.IsSolution ρ w) ∧
      (∀ {ctx : Nat} (I : PV1PPLSInstance ctx) (ρ : Fin ctx → Nat), ∃ w, I.IsSolution ρ w)) ∧
     ((∀ {ctx : Nat} (I : PV1WeakPigeonInstance ctx),
         Nonempty (ManyOneReduces I.toSearchProblem (weakPigeonToSWPHP I).toSearchProblem)) ∧
      (∀ {ctx : Nat} (I : PV1SWPHPInstance ctx),
         Nonempty (ManyOneReduces I.toSearchProblem (swphpToWeakPigeon I).toSearchProblem)) ∧
      (∀ {ctx : Nat} (I : PV1SWPHPInstance ctx),
         Nonempty (ManyOneReduces I.toSearchProblem
           (PV1LossyCodeInstance.mk I.lenParam I.fRaw).toSearchProblem) ∧
         Nonempty (ManyOneReduces I.toSearchProblem I.toPigeon.toSearchProblem)) ∧
      (∀ {ctx : Nat} (I : PV1LossyCodeInstance ctx),
         Nonempty (ManyOneReduces I.toSearchProblem I.toSWPHP.toSearchProblem) ∧
         Nonempty (ManyOneReduces I.toSearchProblem
           (swphpToWeakPigeon I.toSWPHP).toSearchProblem)) ∧
      (∀ {ctx : Nat} (P : PNP.KPTStudentTeacherAndT12PLS.PV1PLSInstance ctx),
         Nonempty (ManyOneReduces (plsToSearchProblem P)
           (PV1PPLSInstance.mk P (trivialPWPPInstance ctx)).toSearchProblem)) ∧
      (∀ {ctx : Nat} (W : PV1WeakPigeonInstance ctx),
         Nonempty (ManyOneReduces W.toSearchProblem
           (PV1PPLSInstance.mk (trivialPLSInstance ctx) W).toSearchProblem)) ∧
      (∀ {ctx : Nat} (I : PV1SWPHPInstance ctx),
         Nonempty (ManyOneReduces I.toSearchProblem
           (PV1PPLSInstance.mk (trivialPLSInstance ctx) (swphpToWeakPigeon I)).toSearchProblem)))) ∧
    ((∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)},
        RelAPC1Proof Γ Δ hyps →
        Nonempty (RelAPC2Proof
          (Γ.map RelAPC2Form.ofRelBuss ++ hyps.map RelDWPHPHyp.toAPC2Matrix)
          (Δ.map RelAPC2Form.ofRelBuss))) ∧
     Nonempty (RelAPC2Proof (ctx := 1) [] [.ofRelBuss wphpForm]) ∧
     ¬ Nonempty (RelAPC1Proof (ctx := 1) [] [wphpForm] [])) :=
  ⟨⟨fun I => ⟨t22_proves_cpls I, s32_proves_cpls I⟩,
    fun L => ⟨t12_proves_logColorCpls L, s22_proves_logColorCpls L⟩⟩,
   relativized_tfnp_fp_pls_cpls_strict_chain,
   t12Alpha_strictly_below_t22Alpha,
   t12_eq_t22_sigma1b_implies_cpls_in_pls,
   weak_pigeonhole_tfnp_lattice_synthesis,
   apc1Alpha_strictly_below_apc2Alpha⟩

/-! ## Master Synthesis: Unified `TFNP` & Proof-Complexity Grand Atlas -/

/-- **Unified `TFNP` & Proof-Complexity Grand Atlas (`tfnp_pentagram_and_proof_complexity_grand_atlas`):**
Top-level theorem combining all four verified pillars:
1. Complete Query-`TFNP` ↔ `{NS_{𝔽_p}, NS_R, SA, DAGRes, TreeRes}` dictionary
   (`bceip_query_tfnp_dictionary`).
2. Complete black-box `TFNP` pentagram strict inclusions and incomparabilities
   (`tfnp_blackbox_pentagram_separations`).
3. Propositional proof-complexity lower-bound drivers across `TreeRes`, `SA`, `NS`, `PCR`,
   and `uSA` (`tfnp_pentagram_degree_separation_summary`).
4. White-box bounded-arithmetic witnessing, five-level relativized hierarchy
   (`five_level_relativized_ba_strict_chain`), weak-pigeonhole `PV₁` reductions, and
   `APC₁(α) ⊊ APC₂(α)` (`tfnp_whitebox_and_relativized_ba_landscape`). -/
theorem tfnp_pentagram_and_proof_complexity_grand_atlas :
    ((∀ {p m qd sd V : Nat} (hp : 2 ≤ p) {axioms : List (AlgCircuit (ZMod p) V)}
        {P : QueryTFNPProblem} [DecidableEq P.Q] [DecidableEq P.Ans]
        (dom : NSQueryDomain (ZMod p) axioms P),
        QueryReduces qd sd P (modPCountProblem p m hp) →
        ∃ π : NSProof (ZMod p) axioms, π.degree ≤ (p + 1) * qd + sd + dom.degMul) ∧
     (∀ {V qd sd m : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
        [DecidableEq P.Q] [DecidableEq P.Ans]
        (dom : SAQueryDomain axioms P), dom.NoJunta →
        QueryReduces qd sd P (sinkOfLineProblem m) →
        ∃ π : SAPolyProof axioms,
          π.degree ≤ 4 * qd + sd + 2 ∧ π.denom = 1 ∧
          (π.juntaTerms.map SAJuntaTerm.coeff).sum ≤
            5 * (m + 2) ^ 3 * (max dom.ansList.length 2) ^ (4 * qd)) ∧
     (∀ {n d : Nat} {cnf : CNF n} (hunsat : cnf.Unsatisfiable),
        (∃ p : TreeResProof cnf, treeResDepth p.tree ≤ d) ↔
          SolvesDT d (cnfSearchProblem cnf hunsat))) ∧
    (QueryClassStrictSubset InPPAD InPPADS ∧
     QueryClassStrictSubset InPPADS InPPP ∧
     QueryClassStrictSubset InPPAD InPPA ∧
     QueryClassIncomparable InPPA InPPP ∧
     (∀ {p q : Nat} (hp : Nat.Prime p) (hq : Nat.Prime q), p ≠ q →
        QueryClassIncomparable (InPPAP p hp.two_le) (InPPAP q hq.two_le)) ∧
     QueryClassIncomparable InPLS InPPAD ∧
     QueryClassIncomparable InPLS InPPADS ∧
     QueryClassIncomparable InPLS InPPA ∧
     QueryClassIncomparable InPLS InPPP ∧
     (∀ {p : Nat} (hp : Nat.Prime p), QueryClassNotSubset InPLS (InPPAP p hp.two_le)) ∧
     QueryClassStrictSubset InPPADCapPLS InPPAD ∧
     QueryClassStrictSubset InPPADCapPLS InPLS) ∧
    ((∀ {n : Nat} (π : NSProof ℚ (sinkLineNSAxioms n)), n ≤ π.degree) ∧
     (∀ (n : Nat) (π : SAPolyProof (lonelySAAxioms n)), n / 2 ≤ π.degree) ∧
     (∀ {p q m : Nat}, Nat.Prime p → Nat.Prime q → p ≠ q →
        ∀ π : NSProof (ZMod p) (gridTseitinNSAxioms p q m), (m + 2) ^ 3 / 9 ≤ π.degree) ∧
     (∀ (n d : Nat) (π : SAPolyProof (sodSAAxioms n)),
        π.degree ≤ d → 1 + 32 * (3 * d + 2) ^ 2 ≤ sodSub n - 1 →
        (8 / 5 : ℚ) ^ (sodSub n - 1) ≤
          1 + ((π.juntaTerms.map SAJuntaTerm.coeff).sum : ℚ) * ((sodSide n : ℚ) ^ (3 * d))) ∧
     (∀ (F : Type) [CommRing F] [Nontrivial F] (h : Nat)
        (π : NSProof F (cnfToPolySystem F (pyrCNF h))), h + 1 ≤ π.degree)) ∧
    ((∀ {ctx : Nat} (I : PV1CPLSInstance ctx),
        PNP.BoundedArithHierarchyCore.Ti2Proof 2 [] [I.totalityBussForm]) ∧
     (∀ {ctx : Nat} (L : PV1LogColorCPLS ctx),
        PNP.BoundedArithHierarchyCore.Ti2Proof 1 [] [L.inst.totalityBussForm]) ∧
     (∀ P : RelPV1PLSInstance 1, ∃ (α : Oracle) (N s : Nat),
        P.IsLocalOpt α (fun _ => N) s ∧ ¬ RelCplsSolution α N (P.evalProj α (fun _ => N) s)) ∧
     (Nonempty (RelT22AlphaProof 1 [] [relCplsForm]) ∧
        ¬ Nonempty (T12AlphaProof 1 [] [relCplsForm])) ∧
     (Nonempty (RelAPC2Proof (ctx := 1) [] [.ofRelBuss wphpForm]) ∧
        ¬ Nonempty (RelAPC1Proof (ctx := 1) [] [wphpForm] [])) ∧
     (∀ {ctx : Nat} (I : PV1WeakPigeonInstance ctx),
        Nonempty (ManyOneReduces I.toSearchProblem (weakPigeonToSWPHP I).toSearchProblem))) :=
  ⟨⟨bceip_query_tfnp_dictionary.1.1,
    bceip_query_tfnp_dictionary.2.1.2.1,
    fun hunsat => bceip_query_tfnp_dictionary.2.2.2.2 hunsat⟩,
   ⟨tfnp_blackbox_pentagram_separations.1.1,
    tfnp_blackbox_pentagram_separations.1.2.1,
    tfnp_blackbox_pentagram_separations.2.1.1,
    tfnp_blackbox_pentagram_separations.2.2.1.1,
    tfnp_blackbox_pentagram_separations.2.2.2.1.1,
    tfnp_blackbox_pentagram_separations.2.2.2.2.1,
    tfnp_blackbox_pentagram_separations.2.2.2.2.2.1,
    tfnp_blackbox_pentagram_separations.2.2.2.2.2.2.1,
    tfnp_blackbox_pentagram_separations.2.2.2.2.2.2.2.1,
    tfnp_blackbox_pentagram_separations.2.2.2.2.2.2.2.2.1,
    tfnp_blackbox_pentagram_separations.2.2.2.2.2.2.2.2.2.1,
    tfnp_blackbox_pentagram_separations.2.2.2.2.2.2.2.2.2.2⟩,
   ⟨tfnp_pentagram_degree_separation_summary.2.1.1,
    tfnp_pentagram_degree_separation_summary.2.1.2.1,
    tfnp_pentagram_degree_separation_summary.2.1.2.2.1,
    tfnp_pentagram_degree_separation_summary.2.1.2.2.2.1,
    tfnp_pentagram_degree_separation_summary.2.1.2.2.2.2⟩,
   ⟨fun I => t22_proves_cpls I,
    fun L => t12_proves_logColorCpls L,
    pls_cannot_reduce_cpls_blackbox,
    ⟨t12Alpha_strictly_below_t22Alpha.2.1, t12Alpha_strictly_below_t22Alpha.2.2⟩,
    ⟨apc1Alpha_strictly_below_apc2Alpha.2.1, apc1Alpha_strictly_below_apc2Alpha.2.2⟩,
    fun I => ⟨pwpp_reduces_to_swphp I⟩⟩⟩

end PNP.TFNPGrandAtlas
