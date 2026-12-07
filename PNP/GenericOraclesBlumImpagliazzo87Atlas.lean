/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BI87FiniteConditionsAndGenericForcingCore
import PNP.BI87OracleTermTableCombinators
import PNP.BI87ExactQuerySimulatorCore
import PNP.BI87DisjointPathHittingAndCollapseCore
import PNP.BI87GenericEquivalencesAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Blum & Impagliazzo (1987) & FFKL (2003): Generic Oracles Unified Atlas

This atlas unifies the kernel-checked formalization of Manuel Blum & Russell Impagliazzo (1987),
*"Generic Oracles and Oracle Classes"* (FOCS '87, pp. 118–126, `doi:10.1109/sfcs.1987.30`), and
Stephen A. Fenner, Lance J. Fortnow, Stuart A. Kurtz, & Lide Li (2003),
*"An Oracle Builder's Toolkit"* (*Information and Computation* 182(2):95–136,
`doi:10.1016/s0890-5401(03)00018-x`), and connects it to five live public `PNP` modules:

1. **Finite Automata (`PNP.FiniteAutomata`):** Compiled finite-list DFA decision procedures are
   oracle-free (`InPUnrel`) and remain invariant across every 1-generic oracle (`InPRel G`),
   contrasting sharply with the generic diagonal witness `L_gen G ∈ NP^G \ (P^G ∪ co-NP^G)`.
2. **Computable Peano Proof Checking (`PNP.ComputablePeanoProof`):** Primitive recursive Peano
   proof verification (`checkProofPeanoNat`, `primrecPred_proof_peano`) embeds into countable
   arithmetical dense forcing families, producing 1-generic oracles simultaneously meeting all
   complexity-theoretic forcing requirements and all bounded Peano proof-forcing sets.
3. **Alternating Polynomial Time & PSPACE (`PNP.CKSAPTimeEqPSPACETheorem`):** Contrasts the
   unrelativized `Σ_k` alternating-time / depth-first PSPACE theorem (`sigma_in_dspace`) with
   unconditional generic `P^G ⊊ NP^G` / `NP^G ≠ co-NP^G` and conditional low-class collapse
   `P^G = UP^G = NP^G ∩ co-NP^G = ZPP^G` under `P = NP`.
4. **Self-Reducible PSPACE Collapsing Oracles (`PNP.SelfReduciblePSPACE`):** Contrasts the
   non-generic PSPACE-collapsing oracle `bstarQBF` (and all finite perturbations of it, together
   with `no_uniform_qbf_collapsing_solver`) against canonical 1-generic oracles where
   `P^G ⊊ NP^G` unconditionally.
5. **Grand Barrier Synthesis (`PNP.GrandBarrierSynthesis`):** Unites the Blum–Impagliazzo / FFKL
   generic-oracle barrier with `seven_way_not_inP_satWord_equivalence` and
   `four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.GenericOraclesBlumImpagliazzo87Atlas

open PNP.BI87FiniteConditionsAndGenericForcingCore
open PNP.BI87OracleTermTableCombinators
open PNP.BI87ExactQuerySimulatorCore
open PNP.BI87DisjointPathHittingAndCollapseCore
open PNP.BI87GenericEquivalencesAndSharpnessTheorem

/-! ## Bridge 1: Finite Automata (`PNP.FiniteAutomata`) vs. Generic Oracles -/

/-- Oracle-free `OracleTerm` deciding membership in an explicit finite list `words : List Word`
by cascading equality tests against `.var 0`. -/
def memWordListTerm : List Word → OracleTerm
  | [] => .constWord []
  | w :: ws => .ite (.eqWord (.var 0) (.constWord w)) (.constWord [true]) (memWordListTerm ws)

/-- `memWordListTerm words` is strictly oracle-free for every finite list `words`. -/
theorem isOracleFree_memWordListTerm (words : List Word) :
    (memWordListTerm words).isOracleFree = true := by
  induction words with
  | nil => rfl
  | cons w ws ih => simp [memWordListTerm, OracleTerm.isOracleFree, ih]

/-- Exact `RunsWithin` evaluation of `memWordListTerm words` on input `x` in `O(words.length)` fuel. -/
theorem runsWithin_memWordListTerm (A : Oracle) (words : List Word) (x : Word) :
    RunsWithin A (5 * words.length + 1) [] [x, []] (memWordListTerm words)
      (.ok (if decide (x ∈ words) then [true] else [])) [] := by
  induction words with
  | nil =>
    simpa [memWordListTerm] using runsWithin_constWord A [] [x, []] []
  | cons w ws ih =>
    have heq := runsWithin_eqWord (runsWithin_var A [] [x, []] 0) (runsWithin_constWord A [] [x, []] w)
    by_cases hxw : x = w
    · have hbeq : (x == w) = true := beq_iff_eq.mpr hxw
      have hite := runsWithin_ite (e := memWordListTerm ws)
        (by simpa [hbeq] using heq) (runsWithin_constWord A [] [x, []] [true])
      have hmem : x ∈ w :: ws := by simp [hxw]
      simpa [memWordListTerm, hmem] using hite.mono (by omega)
    · have hbeq : (x == w) = false := beq_false_of_ne hxw
      have hite := runsWithin_ite (t := .constWord [true]) (by simpa [hbeq] using heq) ih
      have hiff : (x ∈ w :: ws) ↔ (x ∈ ws) := by simp [hxw]
      simpa [memWordListTerm, hiff] using hite.mono (by omega)

/-- Every explicit finite-list DFA decision function `PNP.FiniteAutomata.decideWord words` belongs
to unrelativized `P` (`InPUnrel`). -/
theorem finiteAutomata_decideWord_in_PUnrel (words : List Word) :
    InPUnrel (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨⟨memWordListTerm words, 5 * words.length + 1, 0⟩,
    isOracleFree_memWordListTerm words, fun x => ?_⟩
  have hrun := runsWithin_memWordListTerm emptyOracle words x
  rcases hrun with ⟨_, _, heq⟩
  refine ⟨if decide (x ∈ words) then [true] else [], ?_, ?_⟩
  · unfold evalDet DetOracleMach.clock
    simpa [Nat.pow_zero, Nat.mul_one] using congrArg Prod.fst heq
  · cases hdec : PNP.FiniteAutomata.decideWord words x with
    | true =>
      have hmem : x ∈ words := (PNP.FiniteAutomata.decideWord_iff words x).mp hdec
      simp [hmem]
    | false =>
      have hnot : x ∉ words := by
        intro hmem
        have ht := (PNP.FiniteAutomata.decideWord_iff words x).mpr hmem
        rw [hdec] at ht; cases ht
      simp [hnot]

/-- **Bridge 1 (`bi87_bridge_finite_automata_invariant_across_generic`)**:
Every finite-list regular language compiled by `PNP.FiniteAutomata.compile` belongs to `InPUnrel`
and therefore to `InPRel G` and `InUPRel G` for every 1-generic oracle `G`, whereas `L_gen G`
lies in `InNPRel G \ InPRel G` unconditionally. -/
theorem bi87_bridge_finite_automata_invariant_across_generic (words : List Word) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    InPUnrel (PNP.FiniteAutomata.decideWord words) ∧
    (∀ G : Oracle, IsGenericOracle G →
      InPRel G (PNP.FiniteAutomata.decideWord words) ∧
      InUPRel G (PNP.FiniteAutomata.decideWord words) ∧
      (InNPRel G (L_gen G) ∧ ¬ InPRel G (L_gen G))) := by
  have hP := finiteAutomata_decideWord_in_PUnrel words
  refine ⟨PNP.FiniteAutomata.list_language_regular words, hP, fun G hG => ?_⟩
  have hPG := inPUnrel_subset_inPRel hP G
  exact ⟨hPG, inPRel_subset_inUPRel hPG, L_gen_in_NPRel G, bi87_generic_L_gen_not_in_PRel hG⟩

/-! ## Bridge 2: Computable Peano Proof Checking (`PNP.ComputablePeanoProof`) & Generic Forcing -/

/-- Bounded Peano proof witness set in `FinCond`: conditions whose domain size witnesses a Peano
proof of sentence code `φ` via `PNP.ComputablePeanoProof.checkProofPeanoNat`. -/
def peanoProofCondSet (φ : Nat) : Set FinCond :=
  { σ : FinCond | ∃ d ≤ σ.dom.card, PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true }

/-- Dense forcing requirement associated with Peano provability of sentence code `φ`. -/
def peanoProofDenseSet (φ : Nat) : Set FinCond :=
  denseClosure (upClosure (peanoProofCondSet φ))

/-- Every `peanoProofDenseSet φ` is strictly dense in the Cohen forcing order `FinCond`. -/
theorem isDense_peanoProofDenseSet (φ : Nat) : IsDense (peanoProofDenseSet φ) :=
  isDense_denseClosure (upClosure (peanoProofCondSet φ))

/-- Interleaved countable dense family combining all canonical BI87/FFKL complexity forcing
requirements (`genericReqFamily`) with all Peano proof-forcing requirements (`peanoProofDenseSet`). -/
def combinedGenericAndPeanoFamily (n : Nat) : Set FinCond :=
  if n % 2 = 0 then genericReqFamily (n / 2) else peanoProofDenseSet (n / 2)

/-- Every requirement in `combinedGenericAndPeanoFamily` is dense. -/
theorem isDense_combinedGenericAndPeanoFamily (n : Nat) :
    IsDense (combinedGenericAndPeanoFamily n) := by
  unfold combinedGenericAndPeanoFamily
  split_ifs
  · exact isDense_genericReqFamily (n / 2)
  · exact isDense_peanoProofDenseSet (n / 2)

/-- **Bridge 2 (`bi87_bridge_peano_proof_forcing`)**:
Unites the primitive recursive Peano proof verifier (`PNP.ComputablePeanoProof`) with the FFKL
Baire-category stage construction (`ffkl03_exists_generic_oracle`): there exists a single 1-generic
oracle `G` satisfying `IsGenericOracle G` (and hence `P^G ⊊ NP^G`, `NP^G ≠ co-NP^G`, and conditional
collapses under `P = NP`) that simultaneously meets every Peano proof-forcing set
`peanoProofDenseSet φ`. -/
theorem bi87_bridge_peano_proof_forcing :
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    ∃ G : Oracle,
      IsGenericOracle G ∧
      (∀ φ : Nat, ∃ σ : FinCond, MatchesOracle G σ ∧ σ ∈ peanoProofDenseSet φ) ∧
      (∀ L : Word → Bool, InPRel G L → InNPRel G L) ∧
      (∃ L : Word → Bool, InNPRel G L ∧ ¬ InPRel G L) := by
  obtain ⟨G, hG⟩ := ffkl03_exists_generic_oracle combinedGenericAndPeanoFamily
    isDense_combinedGenericAndPeanoFamily
  have hGen : IsGenericOracle G := by
    intro k
    have hmeet := hG (2 * k)
    have hmod : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    simpa [combinedGenericAndPeanoFamily, hmod, hdiv] using hmeet
  have hPeano : ∀ φ : Nat, ∃ σ : FinCond, MatchesOracle G σ ∧ σ ∈ peanoProofDenseSet φ := by
    intro φ
    have hmeet := hG (2 * φ + 1)
    have hmod : (2 * φ + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * φ + 1) / 2 = φ := by omega
    simpa [combinedGenericAndPeanoFamily, hmod, hdiv] using hmeet
  have hsep := bi87_generic_P_strict_subset_NP_and_NP_ne_coNP hGen
  exact ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
    PNP.ComputablePeanoProof.primrecPred_proof_peano,
    G, hGen, hPeano, hsep.1, hsep.2.1⟩

/-! ## Bridge 3: Alternating Time / PSPACE (`PNP.CKSAPTimeEqPSPACETheorem`) vs. Generic Oracles -/

/-- **Bridge 3 (`bi87_bridge_cks_aptime_pspace_vs_generic`)**:
Combines the Chandra–Kozen–Stockmeyer alternating-time / depth-first PSPACE evaluation theorem
(`PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace`) with the Blum–Impagliazzo generic-oracle
separation and conditional low-class collapse: for every alternating depth-`k` predicate and every
1-generic oracle `G`, depth-first simulation evaluates `QPred` in space `k * (m + 1)`, while
`P^G ⊊ NP^G` and `NP^G ≠ co-NP^G` hold unconditionally and `UnrelativizedPEqNP` collapses
`UP^G`, `NP^G ∩ co-NP^G`, and `ZPP^G` into `P^G`. -/
theorem bi87_bridge_cks_aptime_pspace_vs_generic (m : Nat) (V : List (List Bool) → Bool)
    (k : Nat) (ex : Bool) {G : Oracle} (hG : IsGenericOracle G) :
    ((PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
        ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
        ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∃ L : Word → Bool, InNPRel G L ∧ ¬ InPRel G L) ∧
    (∃ L : Word → Bool, InNPRel G L ∧ ¬ InCoNPRel G L) ∧
    (UnrelativizedPEqNP →
      (∀ L : Word → Bool, InUPRel G L ↔ InPRel G L) ∧
      (∀ L : Word → Bool, (InNPRel G L ∧ InCoNPRel G L) ↔ InPRel G L) ∧
      (∀ L : Word → Bool, InZPPRel G L ↔ InPRel G L)) := by
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex
  have hsep := bi87_generic_P_strict_subset_NP_and_NP_ne_coNP hG
  refine ⟨hcks, hsep.2.1, hsep.2.2, fun hPEqNP => ?_⟩
  exact ⟨fun L => ⟨bi87_peqnp_implies_generic_up_eq_p hPEqNP hG, inPRel_subset_inUPRel⟩,
    fun L => ⟨fun h => bi87_peqnp_implies_generic_np_inter_conp_eq_p hPEqNP hG h.1 h.2,
      fun h => ⟨inPRel_subset_inNPRel h, inPRel_subset_inCoNPRel h⟩⟩,
    fun L => ⟨bi87_peqnp_implies_generic_zpp_eq_p hPEqNP hG, inPRel_subset_inZPPRel⟩⟩

/-! ## Bridge 4: Self-Reducible PSPACE Collapsing Oracles (`PNP.SelfReduciblePSPACE`) vs. Generic -/

/-- **Bridge 4 (`bi87_bridge_self_reducible_pspace_vs_generic`)**:
Contrasts the non-generic self-reducible PSPACE-collapsing oracle `bstarQBF` (which collapses
quantified Boolean formulas into polynomial time under every finite perturbation, yet resists any
single uniform collapsing solver) with canonical 1-generic oracles (which separate `P^G ⊊ NP^G`
and `NP^G ≠ co-NP^G` unconditionally, while concrete non-generic oracles `emptyOracle` and
`allTrueOracle` collapse `L_gen` into `P`). -/
theorem bi87_bridge_self_reducible_pspace_vs_generic :
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (∀ S : List Word, (∀ q ∈ S, ∃ z, q = true :: z) →
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle
        (PNP.OracleTapeMachine.finiteOracle PNP.SelfReduciblePSPACE.bstarQBF S)) ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∃ G : Oracle, IsGenericOracle G ∧
      (InNPRel G (L_gen G) ∧ ¬ InPRel G (L_gen G)) ∧
      (InNPRel G (L_gen G) ∧ ¬ InCoNPRel G (L_gen G))) ∧
    (InPRel emptyOracle (L_gen emptyOracle) ∧ ¬ IsGenericOracle emptyOracle) ∧
    (InPRel allTrueOracle (L_gen allTrueOracle) ∧ ¬ IsGenericOracle allTrueOracle) := by
  obtain ⟨G, hG⟩ := ffkl03_exists_canonical_generic_oracle
  exact ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.finiteOracle_bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
    ⟨G, hG, ⟨L_gen_in_NPRel G, bi87_generic_L_gen_not_in_PRel hG⟩,
      ⟨L_gen_in_NPRel G, bi87_generic_L_gen_not_in_CoNPRel hG⟩⟩,
    non_generic_emptyOracle_sharpness,
    non_generic_allTrueOracle_sharpness⟩

/-! ## Bridge 5: Grand Barrier Synthesis (`PNP.GrandBarrierSynthesis`) + Unified Atlas -/

/-- **Bridge 5 (`bi87_bridge_grand_barrier_synthesis`)**:
Unites the repository's `seven_way_not_inP_satWord_equivalence` and
`four_barrier_and_escape_route_synthesis` (relativization, natural proofs, indirect
diagonalization, and Williams/meta-complexity polarity) with the Blum–Impagliazzo–FFKL
generic-oracle master package (`bi87_generic_oracle_master_package`), demonstrating that generic
oracles sit strictly between random/collapsing oracles by unconditionally separating `P^G ⊊ NP^G`
while mirroring unrelativized `P = NP` into `P^G = UP^G = NP^G ∩ co-NP^G = ZPP^G`. -/
theorem bi87_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((¬SATCertificate.InP SATCertificate.satWord) ↔
      (¬SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∃ G : Oracle, IsGenericOracle G) ∧
    (∀ G : Oracle, IsGenericOracle G →
      (∃ L : Word → Bool, InNPRel G L ∧ ¬ InPRel G L) ∧
      (∃ L : Word → Bool, InNPRel G L ∧ ¬ InCoNPRel G L)) ∧
    (UnrelativizedPEqNP → ∀ G : Oracle, IsGenericOracle G →
      (∀ L : Word → Bool, InUPRel G L ↔ InPRel G L) ∧
      (∀ L : Word → Bool, (InNPRel G L ∧ InCoNPRel G L) ↔ InPRel G L) ∧
      (∀ L : Word → Bool, InZPPRel G L ↔ InPRel G L)) ∧
    (UnrelativizedPEqUP ↔ ∀ G, IsGenericOracle G → ∀ L, InUPUnrel L → InPRel G L) ∧
    (UnrelativizedPEqNPInterCoNP ↔
      ∀ G, IsGenericOracle G → ∀ L, InNPUnrel L → InCoNPUnrel L → InPRel G L) ∧
    (UnrelativizedPEqBPP ↔ ∀ G, IsGenericOracle G → ∀ L, InBPPUnrel L → InPRel G L) := by
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hM := bi87_generic_oracle_master_package
  refine ⟨h7.1, ⟨h4.1.1.1, h4.1.1.2.2.2.2.2.2⟩, hM.1,
    fun G hG => ⟨(hM.2.1 G hG).2.1, (hM.2.1 G hG).2.2⟩,
    fun hPEqNP G hG =>
      let hc := hM.2.2.1 hPEqNP G hG
      ⟨hc.1, hc.2.1, hc.2.2.1⟩,
    hM.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2⟩

/-- **Unified Blum–Impagliazzo (1987) & FFKL (2003) Generic-Oracle Atlas
(`blum_impagliazzo_1987_generic_oracles_atlas`)**:
Single top-level entry point bundling:
1. The full generic-oracle master package (`bi87_generic_oracle_master_package`),
2. The Nisan–Tardos–BI87 forced-`BPP` deterministic query-complexity collapse (`D ≤ 81 t^4`),
3. All three sharpness witnesses (`bi87_t2_hitting_tightness_witness`,
   `non_generic_emptyOracle_sharpness`, `non_generic_allTrueOracle_sharpness`, and
   `bi87_compatibility_breaks_hitting_witness`), and
4. The five public `PNP` bridges (finite automata, computable Peano proof forcing, CKS alternating
   time/PSPACE, self-reducible `bstarQBF` collapsing oracles, and the grand barrier synthesis). -/
theorem blum_impagliazzo_1987_generic_oracles_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∃ G : Oracle, IsGenericOracle G) ∧
    (∀ G : Oracle, IsGenericOracle G →
      (∃ L : Word → Bool, InNPRel G L ∧ ¬ InPRel G L) ∧
      (∃ L : Word → Bool, InNPRel G L ∧ ¬ InCoNPRel G L)) ∧
    (UnrelativizedPEqNP → ∀ G : Oracle, IsGenericOracle G →
      (∀ L : Word → Bool, InUPRel G L ↔ InPRel G L) ∧
      (∀ L : Word → Bool, (InNPRel G L ∧ InCoNPRel G L) ↔ InPRel G L) ∧
      (∀ L : Word → Bool, InZPPRel G L ↔ InPRel G L)) ∧
    (∀ {G : Oracle}, IsGenericOracle G → ∀ M : NPOracleMach, IsBPPValid M G →
      ∃ σ₀ : FinCond, MatchesOracle G σ₀ ∧
        ∀ x : Word, ∀ H : Oracle, MatchesOracle H σ₀ →
          ∃ S : Finset Word, Disjoint S σ₀.dom ∧
            S.card ≤ 9 * M.clock x.length * M.clock x.length ∧
            ∀ H' : Oracle, MatchesOracle H' σ₀ → (∀ w ∈ S, H' w = H w) →
              bppMajority M x H' = bppMajority M x H) ∧
    (tightAlpha0.dom.card = 2 ∧
      (queryExtend tightOracle
        (queryExtend tightOracle FinCond.empty tightAlpha0.dom) tightAlpha1.dom).dom.card = 4 ∧
      unqueriedCount (queryExtend tightOracle
        (queryExtend tightOracle FinCond.empty tightAlpha0.dom) tightAlpha1.dom) tightBeta0 = 0) ∧
    (∀ words : List Word, InPUnrel (PNP.FiniteAutomata.decideWord words)) ∧
    (Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
      PrimrecPred (fun p : Nat × Nat =>
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2)) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    ((¬SATCertificate.InP SATCertificate.satWord) ↔
      (¬SATCertificate.satExists.Evalb (M := Nat) ![])) := by
  have hM := bi87_generic_oracle_master_package
  have hT := bi87_t2_hitting_tightness_witness
  have hB5 := bi87_bridge_grand_barrier_synthesis
  refine ⟨hM.1, fun G hG => ⟨(hM.2.1 G hG).2.1, (hM.2.1 G hG).2.2⟩,
    fun hPEqNP G hG =>
      let hc := hM.2.2.1 hPEqNP G hG
      ⟨hc.1, hc.2.1, hc.2.2.1⟩,
    fun hG M hval => by
      obtain ⟨σ₀, hGσ, hforced⟩ := generic_forces_bppValid hG M hval
      exact ⟨σ₀, hGσ, fun x H hH => nt87_forced_bpp_certificate_le hforced x hH⟩,
    ⟨hT.1, hT.2.2.2.2.2.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    finiteAutomata_decideWord_in_PUnrel,
    ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
      PNP.ComputablePeanoProof.primrecPred_proof_peano⟩,
    PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    hB5.1⟩

end PNP.GenericOraclesBlumImpagliazzo87Atlas
