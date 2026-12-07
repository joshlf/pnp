/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CH89SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Cai–Hemachandra (1989) Enumerative Counting Atlas and Cross-Module Bridges

This module connects the complete formalization of Jin-Yi Cai and Lane A. Hemachandra,
*"Enumerative counting is hard"*, *Information and Computation* **82**(1):34–44 (1989,
`doi:10.1016/0890-5401(89)90063-1`; 3rd Annual IEEE Structure in Complexity Theory Conference
(SCT '88), pp. 194–203, `doi:10.1109/sct.1988.5279`), to five existing public modules in `PNP`:

1. **`PNP.ConstructiveKarpLipton` (`ch89_karp_lipton_bridge`):**
   Converts our clocked `InP` membership of `SATCertificate.satWord` (obtained from any
   `O(n^{1/2 - ε})`, `O(log n)`, or constant-`k` enumerator for `#SAT`) directly into
   `ConstructiveKarpLipton.InPPoly SATCertificate.satWord` and the constructive `Π₂ ↔ Σ₂`
   self-reduction circuit-packet collapse, juxtaposed with the unconditional separation
   `¬InPPoly diagonalHardLang` and `¬InP diagonalHardLang`.
2. **`PNP.SelfReduciblePSPACE` (`ch89_self_reducible_pspace_bridge`):**
   Pairs additive downward self-reducibility of `#SAT` and Cai–Hemachandra's constant-`k`
   `#SAT` collapse with `SelfReduciblePSPACE`'s downward self-reduction local-test characterization
   of `QBF` (`passesQBFLocalTests_iff_correct`), strict restriction shrinkage
   (`encodeQBF_restrict_length_lt`), codec soundness (`decodeQBF_sound`), and the non-uniformity
   obstruction `no_uniform_qbf_collapsing_solver`.
3. **`PNP.FiniteAutomata` (`ch89_finite_automata_bridge`):**
   Proves that every finite word-list DFA language `FiniteAutomata.decideWord ws` lies in `InP`,
   so its `0/1` indicator is exact `1`-enumerable (`InFP`) and lies in `InUP ∩ InNP ∩ InPP ∩ Mod_m P`
   for all `m ≥ 2`.
4. **`PNP.CKSAPTimeEqPSPACETheorem` (`ch89_cks_aptime_pspace_bridge`):**
   Connects Cai–Hemachandra's `#P`-wide `O(n^{1 - ε})` enumerability collapse
   (`#P = FP ∧ PP = P ∧ NP = P ∧ UP = P ∧ ∀ m ≥ 2, Mod_m P = P`) and unconditional counting
   inclusions with Chandra–Kozen–Stockmeyer's `APTIME`/`PSPACE`/`NPSPACE`/`APSPACE` simulations
   and `Σ_k` DFS space bounds.
5. **`PNP.GrandBarrierSynthesis` (`ch89_grand_barrier_bridge`) & Unified Atlas
   (`ch89_enumerative_counting_atlas`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to Bridge 5 and
   the unified atlas, combining Cai–Hemachandra's flagship theorems, sharpness contrasts, five
   `decide` witnesses, and Bridges 1–4 with the constructive active-variable SAT equivalence,
   `¬InPPoly diagonalHardLang`, and `four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.EnumerativeCountingCH89Atlas

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word InP InNP
open PNP.HeytingFPBinaryBridge
open PNP.OgiwaraWatanabeLeftSetCore hiding Word
open PNP.OgiwaraWatanabePeqNPTheorem
open PNP.CH89EnumerativeCountingAndSharpPCore
open PNP.CH89SublinearEnumCollapseCore
open PNP.CH89SharpnessAndWitnessTheorem

/-! ## Section 1: Bridge 1 — Constructive Karp–Lipton Collapse (`PNP.ConstructiveKarpLipton`) -/

/-- Every language in our clocked `InP` class also belongs to `SATCertificate.InP` and hence to
`ConstructiveKarpLipton.InPPoly`. -/
theorem ch89_inP_implies_inPPoly {L : Lang} (hL : InP L) :
    PNP.ConstructiveKarpLipton.InPPoly L := by
  have hbm : PNP.SecondOrderBoundedArith.InBM_P L := (inP_iff_inBM_P L).mp hL
  have hsat : SATCertificate.InP L := (PNP.PolyTimeTransducerBridge.inBM_P_iff_satInP L).mp hbm
  exact PNP.ConstructiveKarpLipton.inP_implies_inPPoly hsat

/-- Unconditional separation: `ConstructiveKarpLipton.diagonalHardLang` does not lie in our
clocked `InP` class. -/
theorem ch89_diagonalHardLang_not_inP :
    ¬ InP PNP.ConstructiveKarpLipton.diagonalHardLang :=
  fun h => PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly (ch89_inP_implies_inPPoly h)

/-- Any `#SAT`-only sublinear `O(n^{1/2 - ε})` enumerator (`2 * a < b`) collapses `#SAT` to `FP`,
places `SATCertificate.satWord` in `InP` and `InPPoly`, and triggers the full constructive
Karp–Lipton `Π₂ ↔ Σ₂` circuit self-reduction collapse. -/
theorem ch89_sharpSAT_sublinear_enum_implies_karp_lipton {k : Nat → Nat} {a b c : Nat}
    (hab : 2 * a < b) (hk : ∀ N, k N ^ b ≤ c * (N + 1) ^ a)
    (henum : IsKEnumerable sharpSAT k) :
    InFP sharpSAT ∧
    InP SATCertificate.satWord ∧
    PNP.ConstructiveKarpLipton.InPPoly SATCertificate.satWord ∧
    (∃ c' k' : Nat, ∀ (n₁ n₂ : Nat) (φ : Formula (n₁ + n₂)),
      PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
        ∃ Cs : List PNP.OracleCircuit.Circuit,
          Cs.length = (encodeFormula φ).length + 1 ∧
          (∀ (m : Nat) (hm : m < Cs.length),
            (PNP.OracleCircuit.encode Cs[m]).length ≤ c' * (m + 1) ^ k') ∧
          ∀ (u : Word) (hu : u.length = n₁),
            (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
              (fun i => PNP.OracleCircuit.lookup
                (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                  (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) := by
  have hfp : InFP sharpSAT := ch89_sublinear_enumerable_sharpSAT_implies_fp hab hk henum
  have hsatP : InP SATCertificate.satWord := (ch89_sharpSAT_inFP_implies_np_eq_p hfp).1
  have hpp : PNP.ConstructiveKarpLipton.InPPoly SATCertificate.satWord :=
    ch89_inP_implies_inPPoly hsatP
  exact ⟨hfp, hsatP, hpp, PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2 hpp⟩

/-- **Bridge 1 (`ch89_karp_lipton_bridge`):**
Unites Cai–Hemachandra `#SAT` enumerability collapses (sublinear `2 * a < b`, `O(log n)`, and
constant `k`, including `k = 2`) with `ConstructiveKarpLipton`'s `InPPoly` inclusion, `Π₂ ↔ Σ₂`
collapse, and the unconditional non-uniform lower bound `diagonalHardLang ∉ P/poly`. -/
theorem ch89_karp_lipton_bridge :
    (∀ (k : Nat → Nat) (a b c : Nat),
      2 * a < b → (∀ N, k N ^ b ≤ c * (N + 1) ^ a) → IsKEnumerable sharpSAT k →
      PNP.ConstructiveKarpLipton.InPPoly SATCertificate.satWord ∧
      (∃ c' k' : Nat, ∀ (n₁ n₂ : Nat) (φ : Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c' * (m + 1) ^ k') ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true)) ∧
    (∀ k : Nat, IsKEnumerable sharpSAT (fun _ => k) →
      PNP.ConstructiveKarpLipton.InPPoly SATCertificate.satWord) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ¬ InP PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  refine ⟨fun k a b c hab hk henum => ?_, fun k henum => ?_,
    ⟨PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly, ch89_diagonalHardLang_not_inP⟩⟩
  · obtain ⟨_, _, hpp, hkl⟩ := ch89_sharpSAT_sublinear_enum_implies_karp_lipton hab hk henum
    exact ⟨hpp, hkl⟩
  · exact ch89_inP_implies_inPPoly
      (ch89_sharpSAT_inFP_implies_np_eq_p (ch89_const_enumerable_sharpSAT_implies_fp k henum)).1

/-! ## Section 2: Bridge 2 — Downward Self-Reducibility & QBF (`PNP.SelfReduciblePSPACE`) -/

/-- **Bridge 2 (`ch89_self_reducible_pspace_bridge`):**
Connects `#SAT`'s additive downward self-reducibility and Cai–Hemachandra's constant-`k`
self-reducible pruning collapse with `PNP.SelfReduciblePSPACE`'s `QBF` downward self-reduction
local-test theorem, strict restriction length shrinkage, codec soundness, and uniform collapsing
oracle obstruction. -/
theorem ch89_self_reducible_pspace_bridge :
    (∀ {n : Nat} (f : Formula (n + 1)),
      countSat f = countSat (f.restrict false) + countSat (f.restrict true) ∧
      sharpSAT (encodeFormula f) =
        sharpSAT (encodeFormula (f.restrict false)) +
        sharpSAT (encodeFormula (f.restrict true))) ∧
    (∀ k : Nat, IsKEnumerable sharpSAT (fun _ => k) → InFP sharpSAT) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (q : Bool) (qs : List Bool) (f : Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    (∀ (xs : Word) (qs : List Bool) (f : Formula qs.length),
      PNP.SelfReduciblePSPACE.decodeQBF xs = some ⟨qs, f⟩ →
        xs = PNP.SelfReduciblePSPACE.encodeQBF qs f) ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨fun f => ⟨countSat_restrict_add f, sharpSAT_restrict_add f⟩,
   ch89_const_enumerable_sharpSAT_implies_fp,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
   fun _ _ _ h => PNP.SelfReduciblePSPACE.decodeQBF_sound h,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Section 3: Bridge 3 — Regular Languages as `1`-Enumerable `P` Functions (`PNP.FiniteAutomata`) -/

/-- Every finite word-list language compiled by `PNP.FiniteAutomata.decideWord ws` lies in our
clocked polynomial-time class `InP`. -/
theorem finiteAutomata_decideWord_inP (ws : List Word) :
    InP (PNP.FiniteAutomata.decideWord ws) := by
  rw [inP_iff_corePolyTimeFn]
  have hc := core_containsWordListW
    (core_const (PNP.HeytingRefutationLattice.encodeWordList ws)) core_id
  refine hc.of_eq fun x => ?_
  congr 1
  rw [containsWordListW_encodeWordList]
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem, PNP.FiniteAutomata.decideWord_iff]

/-- **Bridge 3 (`ch89_finite_automata_bridge`):**
Every finite-list regular language `FiniteAutomata.decideWord ws` lies in `InP`, has an exact
`1`-enumerable (`InFP`) `0/1` indicator, belongs to `InUP ∩ InNP ∩ InPP ∩ ∀ m ≥ 2, InModP m`,
and agrees with exact list membership and `wordDFA` acceptance. -/
theorem ch89_finite_automata_bridge (ws : List Word) :
    InP (PNP.FiniteAutomata.decideWord ws) ∧
    IsKEnumerable (fun x => if PNP.FiniteAutomata.decideWord ws x then 1 else 0) (fun _ => 1) ∧
    InFP (fun x => if PNP.FiniteAutomata.decideWord ws x then 1 else 0) ∧
    InUP (PNP.FiniteAutomata.decideWord ws) ∧
    InNP (PNP.FiniteAutomata.decideWord ws) ∧
    InPP (PNP.FiniteAutomata.decideWord ws) ∧
    (∀ m ≥ 2, InModP m (PNP.FiniteAutomata.decideWord ws)) ∧
    (∀ x : Word, PNP.FiniteAutomata.decideWord ws x = true ↔ x ∈ ws) ∧
    (∀ w x : Word, x ∈ (PNP.FiniteAutomata.wordDFA w).accepts ↔ x = w) := by
  have hP := finiteAutomata_decideWord_inP ws
  exact ⟨hP,
    inP_indicator_one_enumerable hP,
    inP_indicator_inFP hP,
    inP_subset_up hP,
    inP_subset_np hP,
    inNP_subset_pp (inP_subset_np hP),
    fun _ hm => inP_subset_modP hm hP,
    PNP.FiniteAutomata.decideWord_iff ws,
    PNP.FiniteAutomata.wordDFA_accepts⟩

/-! ## Section 4: Bridge 4 — Counting Collapse Inside `APTIME = PSPACE` (`PNP.CKSAPTimeEqPSPACETheorem`) -/

/-- **Bridge 4 (`ch89_cks_aptime_pspace_bridge`):**
Pairs Cai–Hemachandra's `#P`-wide `O(n^{1 - ε})` enumerability collapse
(`#P = FP ∧ PP = P ∧ NP = P ∧ UP = P ∧ ∀ m ≥ 2, Mod_m P = P`) and unconditional counting-class
inclusions with Chandra–Kozen–Stockmeyer's alternating-time / `PSPACE` / `NPSPACE` / `APSPACE`
simulations and constant-alternation DFS space bounds. -/
theorem ch89_cks_aptime_pspace_bridge :
    (∀ (k : Nat → Nat) (a b c : Nat),
      a < b → (∀ N, k N ^ b ≤ c * (N + 1) ^ a) →
      (∀ g : Word → Nat, InSharpP g → IsKEnumerable g k) →
      (∀ f : Word → Nat, InSharpP f → InFP f) ∧
      (∀ L : Lang, InPP L → InP L) ∧
      (∀ L : Lang, InNP L → InP L) ∧
      (∀ L : Lang, InUP L → InP L) ∧
      (∀ m ≥ 2, ∀ L : Lang, InModP m L → InP L)) ∧
    ((∀ L : Lang, InP L → InUP L) ∧
      (∀ L : Lang, InUP L → InNP L) ∧
      (∀ L : Lang, InNP L → InPP L) ∧
      (∀ m ≥ 2, ∀ L : Lang, InP L → InModP m L)) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L → PNP.CKSAPTimeEqPSPACETheorem.APSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.APSPACE (fun x => !L x))) ∧
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) :=
  ⟨fun _ _ _ _ hab hk hall => ch89_const_enum_implies_pp_and_np_eq_p hab hk hall,
   ⟨fun _ => inP_subset_up, fun _ => inUP_subset_np, fun _ => inNP_subset_pp,
     fun _ hm _ => inP_subset_modP hm⟩,
   ⟨fun _ => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace,
     fun _ => PNP.CKSAPTimeEqPSPACETheorem.npspace_subset_apspace,
     fun _ => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl,
     fun _ => PNP.CKSAPTimeEqPSPACETheorem.apspace_compl⟩,
   PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩

/-! ## Section 5: Bridge 5 — Grand Barrier Synthesis & Unified Atlas (`PNP.GrandBarrierSynthesis`) -/

/-- **Bridge 5 (`ch89_grand_barrier_bridge`):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge and
the unified atlas. Unites Cai–Hemachandra's `#P`-wide `O(n^{1 - ε})` and `#SAT`-only
`O(n^{1/2 - ε})` / `O(log n)` / constant-`k` collapses with the active-variable SAT equivalence,
`¬InPPoly diagonalHardLang`, and `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem ch89_grand_barrier_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (k : Nat → Nat) (a b c : Nat),
      a < b → (∀ N, k N ^ b ≤ c * (N + 1) ^ a) →
      (∀ g : Word → Nat, InSharpP g → IsKEnumerable g k) →
      ∀ f : Word → Nat, InSharpP f → InFP f) ∧
    (∀ (k : Nat → Nat) (a b c : Nat),
      2 * a < b → (∀ N, k N ^ b ≤ c * (N + 1) ^ a) →
      IsKEnumerable sharpSAT k →
      InFP sharpSAT ∧ InP SATCertificate.satWord ∧
      ∀ L : Lang, PNP.UniversalMachineNKt.InBM_NP L → InP L) ∧
    (∀ {n : Nat} (f : Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
            PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T))) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨fun _ _ _ _ hab hk hall => ch89_sublinear_enumerable_sharpP_implies_fp hab hk hall,
    fun _ _ _ _ hab hk henum => ?_,
    hcf.1, hcf.2.1, hfb.1⟩
  have hfp := ch89_sublinear_enumerable_sharpSAT_implies_fp hab hk henum
  have hnp := ch89_sharpSAT_inFP_implies_np_eq_p hfp
  exact ⟨hfp, hnp.1, hnp.2⟩

/-- **Unified Cai–Hemachandra (1989) Enumerative Counting Atlas (`ch89_enumerative_counting_atlas`):**
Master theorem bundling all core foundations, flagship `#P`-wide and `#SAT`-only enumerability
collapses, sharpness contrasts, five `decide`-checked concrete witnesses, and all five live public
`PNP` bridges (`ConstructiveKarpLipton`, `SelfReduciblePSPACE`, `FiniteAutomata`,
`CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem ch89_enumerative_counting_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Boundary equivalence (`k = 1 ↔ FP`) and `#P` radix tuple packing:
    ((∀ f : CountFn, IsKEnumerable f (fun _ => 1) ↔ InFP f) ∧
      (∀ {B : Nat} {vs : List Nat}, 0 < B → (∀ v ∈ vs, v < B) →
        radixUnpack B vs.length (radixPack B vs) = vs) ∧
      (∀ {V : Lang}, InP V → InSharpP (packedPrefixCount V))) ∧
    -- (2) Flagship `#P`-wide `O(n^{1 - ε})`, `O(log n)`, and constant-`k` collapses:
    ((∀ (k : Nat → Nat) (a b c : Nat),
        a < b → (∀ N, k N ^ b ≤ c * (N + 1) ^ a) →
        (∀ g : Word → Nat, InSharpP g → IsKEnumerable g k) →
        (∀ f : Word → Nat, InSharpP f → InFP f) ∧
        (∀ L : Lang, InPP L → InP L) ∧
        (∀ L : Lang, InNP L → InP L) ∧
        (∀ L : Lang, InUP L → InP L) ∧
        (∀ m ≥ 2, ∀ L : Lang, InModP m L → InP L)) ∧
      (∀ (k : Nat → Nat) (c : Nat),
        (∀ N, k N ≤ c * (Nat.log 2 (N + 2) + 1)) →
        (∀ g : Word → Nat, InSharpP g → IsKEnumerable g k) →
        ∀ f : Word → Nat, InSharpP f → InFP f) ∧
      (∀ (k : Nat),
        (∀ g : Word → Nat, InSharpP g → IsKEnumerable g (fun _ => k)) →
        ∀ f : Word → Nat, InSharpP f → InFP f)) ∧
    -- (3) Flagship `#SAT`-only `O(n^{1/2 - ε})`, `O(log n)`, constant-`k`, and `k = 2` collapses:
    ((∀ (k : Nat → Nat) (a b c : Nat),
        2 * a < b → (∀ N, k N ^ b ≤ c * (N + 1) ^ a) →
        IsKEnumerable sharpSAT k → InFP sharpSAT) ∧
      (∀ (k : Nat → Nat) (c : Nat),
        (∀ N, k N ≤ c * (Nat.log 2 (N + 2) + 1)) →
        IsKEnumerable sharpSAT k → InFP sharpSAT) ∧
      (∀ k : Nat, IsKEnumerable sharpSAT (fun _ => k) → InFP sharpSAT) ∧
      (IsKEnumerable sharpSAT (fun _ => 2) → InFP sharpSAT) ∧
      (InFP sharpSAT →
        InP SATCertificate.satWord ∧
        ∀ L : Lang, PNP.UniversalMachineNKt.InBM_NP L → InP L)) ∧
    -- (4) Sharpness contrasts (`2^n + 1` triviality, unpacked `k^r` blowup, `0`-enum impossibility):
    ((∀ xs : Word,
        (List.range (2 ^ xs.length + 1)).length = 2 ^ xs.length + 1 ∧
        sharpSAT xs ∈ List.range (2 ^ xs.length + 1)) ∧
      (∀ {k r : Nat} (ls : List (List Nat)),
        2 ≤ k → 2 ≤ r → ls.length = r → (∀ l ∈ ls, l.length = k) →
        (cartesianLists ls).length = k ^ r ∧ k < (cartesianLists ls).length) ∧
      (∀ f : CountFn, ¬ IsKEnumerable f (fun _ => 0))) ∧
    -- (5) Five executable `decide`-checked concrete witnesses:
    (([countSat witBot2, countSat witOr2, countSat witTop2] = [0, 3, 4] ∧
        radixPack 5 [0, 3, 4] = 115 ∧ radixUnpack 5 3 115 = [0, 3, 4]) ∧
      (ch89PruneRound 2 1 [[2], [3]] [radixPack (2 ^ (2 + 1)) [0, 1],
          radixPack (2 ^ (2 + 1)) [countSat (witOr2.restrict false),
            countSat (witOr2.restrict true)]] = [[1, 2]] ∧
        pairSumList [1, 2] = [countSat witOr2]) ∧
      ((cartesianLists [[0, 1], [1, 2], [2, 3], [0, 4]]).length = 16 ∧
        ([radixPack 5 [0, 1, 2, 4], radixPack 5 [1, 2, 3, 0]].map (radixUnpack 5 4)).length < 16) ∧
      ([countSat witBot2, countSat witAnd2, countSat witVar0_2, countSat witOr2, countSat witTop2] =
          List.range (2 ^ 2 + 1)) ∧
      (numProjectedClasses
          [([false], [[false], [false], [false], [false]]),
           ([true], [[false], [true], [false], [false]]),
           ([false, true], [[false], [true], [false], [true]])] [1, 3] = 3)) ∧
    -- (6) Five live public `PNP` cross-module bridges:
    ((∀ k : Nat, IsKEnumerable sharpSAT (fun _ => k) →
        PNP.ConstructiveKarpLipton.InPPoly SATCertificate.satWord) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
      (∀ ws : List Word,
        InP (PNP.FiniteAutomata.decideWord ws) ∧
        IsKEnumerable (fun x => if PNP.FiniteAutomata.decideWord ws x then 1 else 0) (fun _ => 1)) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hw1 := ch89_witness_radix_base5_pack_unpack
  have hw2 := ch89_witness_k2_tree_pruning_or2
  have hw3 := ch89_witness_radix_vs_cartesian_blowup
  have hw4 := ch89_witness_exhaustive_exp_list_n2
  have hw5 := ch89_witness_distinguishing_column_compression
  have hb1 := ch89_karp_lipton_bridge
  have hb2 := ch89_self_reducible_pspace_bridge
  have hb4 := ch89_cks_aptime_pspace_bridge
  have hb5 := ch89_grand_barrier_bridge
  exact ⟨⟨ch89_one_enumerable_iff_inFP, fun hB hdig => ch89_radix_unique_decode hB hdig,
      fun hV => ch89_sharpP_radix_tuple_pack hV⟩,
    ⟨fun _ _ _ _ hab hk hall => ch89_const_enum_implies_pp_and_np_eq_p hab hk hall,
      fun _ _ hk hall => ch89_log_enumerable_sharpP_implies_fp hk hall,
      fun k hall => ch89_const_enumerable_sharpP_implies_fp k hall⟩,
    ⟨fun _ _ _ _ hab hk henum => ch89_sublinear_enumerable_sharpSAT_implies_fp hab hk henum,
      fun _ _ hk henum => ch89_log_enumerable_sharpSAT_implies_fp hk henum,
      ch89_const_enumerable_sharpSAT_implies_fp,
      ch89_two_enumerable_sharpSAT_implies_fp,
      ch89_sharpSAT_inFP_implies_np_eq_p⟩,
    ⟨ch89_exp_enumerable_trivial.2.1,
      fun ls hk hr hlen huni => ch89_unpacked_k_enum_allows_exponential_branching hk hr ls hlen huni,
      ch89_zero_enumerable_impossible⟩,
    ⟨hw1, ⟨hw2.2.2.2.1, hw2.2.2.2.2⟩,
      ⟨hw3.1, by rw [← hw3.1]; exact hw3.2.2.2.1⟩,
      hw4.1, hw5.2.2.1⟩,
    ⟨hb1.2.1, hb1.2.2.1, hb2.2.2.1,
      fun ws => ⟨(ch89_finite_automata_bridge ws).1, (ch89_finite_automata_bridge ws).2.1⟩,
      hb4.2.2.1.1, hb5.2.2.1, hb5.2.2.2.2.1.2.2.2.2.2.2⟩⟩

end PNP.EnumerativeCountingCH89Atlas
