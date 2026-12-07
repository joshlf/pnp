/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.BCS92SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Bovet–Crescenzi–Silvestri (1992) Unified Atlas and Five Public `PNP` Bridges

This module unites the complete formalization of Daniel P. Bovet, Pierluigi Crescenzi, and
Riccardo Silvestri, *"A uniform approach to define complexity classes"*, *Theoretical Computer
Science* **104**(2):263–283, 1992 (`doi:10.1016/0304-3975(92)90125-y`) across our three core
modules (`BCS92LeafLanguageAndPltRedCore`, `BCS92RelativizableInclusionAndOracleCore`,
`BCS92SharpnessAndWitnessTheorem`) with five live public `PNP` repository bridges:

1. **Bridge 1 (`PNP.ConstructiveKarpLipton`):** Contrasts BCS92's uniform relativizable
   leaf-language characterization `(∀ O, LeafP A O ⊆ LeafP B O) ↔ A ≤_m^{plt} B` and relativized
   separations (`NP^O ⊄ co-NP^O`, `co-NP^O ⊄ NP^O`) with non-uniform circuit advice collapses
   (`InPPoly SATCertificate.satWord ⇒ Π₂ ↔ Σ₂`), uniform-to-nonuniform compilation
   (`SATCertificate.InP ⊆ InPPoly`), and the unconditional choice-free non-uniform separation
   `¬InPPoly diagonalHardLang`.
2. **Bridge 2 (`PNP.SelfReduciblePSPACE`):** Connects balanced `2 ^ n`-leaf tree evaluation with
   prenex `QBF` semantics (`evalQBF`) via an explicit leaf-string correspondence for purely
   existential (`L_NP`) and purely universal (`L_coNP`) quantified formulas, paired with Bellman
   local self-reducibility (`passesQBFLocalTests_iff_correct`), `bstarQBF` collapsing oracles, and
   the unconditional uniform `QBF`-collapsing solver refutation.
3. **Bridge 3 (`PNP.FiniteAutomata`):** Constructs minimal explicit Mathlib `DFA`s proving
   regularity (`Language.IsRegular`) for `L_NP`, `L_coNP`, `L_ParityP`, and `L_US` (matching the
   regular-leaf-language hierarchy inside `PSPACE`), and instantiates BCS92's exact
   `≤_m^{plt}` characterization for every finite-list compiled DFA decider
   `PNP.FiniteAutomata.decideWord words`.
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Proves an exact 1-block alternating-tree /
   balanced leaf-string correspondence between Chandra–Kozen–Stockmeyer quantifier-block predicates
   `QPred m V 1 true []` / `QPred m V 1 false []` (`sigmaATM` / `dfsEval`) and BCS92's `L_NP_bool` /
   `L_coNP_bool` over `2 ^ m`-leaf balanced strings, paired with `APTIME = PSPACE` and
   `APSPACE = EXPTIME` simulations.
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites BCS92's exact `≤_m^{plt}` relativization
   characterization and universal oracle separation engine with the choice-free constructive
   separations (active-variable SAT equivalence and `¬InPPoly diagonalHardLang`) and the
   four-barrier synthesis (`four_barrier_and_escape_route_synthesis`). The arithmetic consistency
   assumption `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly
   to this bridge and the unified atlas theorem below.
-/

set_option autoImplicit false

namespace PNP.LeafLanguagesBovetCrescenziSilvestri92Atlas

open PNP.BCS92

/-! ## Section 1: Bridge 1 — Constructive Karp–Lipton and Non-Uniform Circuit Advice -/

/-- **Bridge 1 (`PNP.ConstructiveKarpLipton`):**
Contrasts BCS92's uniform relativizable leaf-language characterization
`(∀ O, LeafP A O ⊆ LeafP B O) ↔ A ≤_m^{plt} B` and relativized separations (`NP^O ⊄ co-NP^O`,
`co-NP^O ⊄ NP^O`) against non-uniform circuit advice (`InPPoly satWord ⇒ Π₂ ↔ Σ₂`,
`SATCertificate.InP ⊆ InPPoly`, and `¬InPPoly diagonalHardLang`). -/
theorem bcs92_bridge_constructive_karp_lipton :
    -- (1) BCS92 exact uniform relativizable inclusion characterization:
    (∀ (A B : LeafLangPair), (∀ w : Word, A.yes w ∨ A.no w) → B.NontrivialBalanced →
      ((∀ (O : Oracle) (L : Lang), LeafP A O L → LeafP B O L) ↔ PltRed A B)) ∧
    -- (2) Relativized `NP^O` vs. `co-NP^O` bidirectional separations:
    ((∃ O L, NP_O O L ∧ ¬ coNP_O O L) ∧ (∃ O L, coNP_O O L ∧ ¬ NP_O O L)) ∧
    -- (3) Constructive Karp–Lipton non-uniform advice collapse (`InPPoly satWord ⇒ Π₂ ↔ Σ₂`):
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) ∧
    -- (4) Uniform-to-nonuniform compilation `SATCertificate.InP ⊆ InPPoly`:
    (∀ L : Word → Bool, PNP.SATCertificate.InP L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
    -- (5) Unconditional choice-free Shannon non-uniform separation `¬InPPoly diagonalHardLang`:
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨fun _ _ hA hB => bcs92_main_characterization hA hB,
   ⟨exists_oracle_NP_not_subset_coNP, exists_oracle_coNP_not_subset_NP⟩,
   fun hPPoly => PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2 hPPoly,
   fun _ hP => PNP.ConstructiveKarpLipton.inP_implies_inPPoly hP,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩

/-! ## Section 2: Bridge 2 — Self-Reducible `PSPACE` (`TQBF`) and Balanced Leaf Trees -/

/-- Interpret a bitstring `w` as an `n`-variable truth assignment (`j ↦ w[j]?.getD false`). -/
def bitsToAssign (n : Nat) (w : Word) : PNP.FiniteSearch.Assignment n :=
  fun j => w[j.val]?.getD false

/-- Prepending bit `b` to `w` matches `PNP.FiniteSearch.extend b` on `bitsToAssign`. -/
theorem bitsToAssign_cons (n : Nat) (b : Bool) (w : Word) :
    bitsToAssign (n + 1) (b :: w) = PNP.FiniteSearch.extend b (bitsToAssign n w) := by
  funext j
  refine Fin.cases ?_ (fun _ => rfl) j
  rfl

/-- Balanced `2 ^ n`-leaf evaluation string of a propositional formula `f : Formula n` ordered by
little-endian binary index `natToBits n i`. -/
def formulaLeafWord {n : Nat} (f : PNP.FiniteSearch.Formula n) : Word :=
  (List.range (2 ^ n)).map (fun i => f.eval (bitsToAssign n (natToBits n i)))

/-- Length of `formulaLeafWord f` is exactly `2 ^ n`. -/
theorem formulaLeafWord_length {n : Nat} (f : PNP.FiniteSearch.Formula n) :
    (formulaLeafWord f).length = 2 ^ n := by
  simp [formulaLeafWord]

-- Helper: `L_NP_bool` over `2 ^ (n + 1)` leaves splits into even (`false`-restricted) and odd
-- (`true`-restricted) subtrees.
private theorem L_NP_formulaLeafWord_succ {n : Nat} (f : PNP.FiniteSearch.Formula (n + 1)) :
    L_NP_bool (formulaLeafWord f) =
      (L_NP_bool (formulaLeafWord (f.restrict false)) ||
       L_NP_bool (formulaLeafWord (f.restrict true))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [L_NP_bool, formulaLeafWord, List.any_map, List.any_eq_true, List.mem_range,
    Function.comp_apply, id_eq, Bool.or_eq_true]
  constructor
  · rintro ⟨i, hi, hev⟩
    rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk2 : i = 2 * k := by omega
      have hklt : k < 2 ^ n := by rw [Nat.pow_succ] at hi; omega
      rw [hk2] at hev
      have hnb : natToBits (n + 1) (2 * k) = false :: natToBits n k := by simp [natToBits]
      rw [hnb, bitsToAssign_cons, ← PNP.FiniteSearch.Formula.eval_restrict] at hev
      exact Or.inl ⟨k, hklt, hev⟩
    · have hklt : k < 2 ^ n := by rw [Nat.pow_succ] at hi; omega
      rw [hk] at hev
      have hnb : natToBits (n + 1) (2 * k + 1) = true :: natToBits n k := by
        simp [natToBits]
        have : (2 * k + 1) / 2 = k := by omega
        rw [this]
      rw [hnb, bitsToAssign_cons, ← PNP.FiniteSearch.Formula.eval_restrict] at hev
      exact Or.inr ⟨k, hklt, hev⟩
  · rintro (⟨k, hk, hev⟩ | ⟨k, hk, hev⟩)
    · refine ⟨2 * k, by rw [Nat.pow_succ]; omega, ?_⟩
      have hnb : natToBits (n + 1) (2 * k) = false :: natToBits n k := by simp [natToBits]
      rw [hnb, bitsToAssign_cons, ← PNP.FiniteSearch.Formula.eval_restrict]
      exact hev
    · refine ⟨2 * k + 1, by rw [Nat.pow_succ]; omega, ?_⟩
      have hnb : natToBits (n + 1) (2 * k + 1) = true :: natToBits n k := by
        simp [natToBits]
        have : (2 * k + 1) / 2 = k := by omega
        rw [this]
      rw [hnb, bitsToAssign_cons, ← PNP.FiniteSearch.Formula.eval_restrict]
      exact hev

-- Helper: `L_coNP_bool` over `2 ^ (n + 1)` leaves splits into even (`false`-restricted) and odd
-- (`true`-restricted) subtrees.
private theorem L_coNP_formulaLeafWord_succ {n : Nat} (f : PNP.FiniteSearch.Formula (n + 1)) :
    L_coNP_bool (formulaLeafWord f) =
      (L_coNP_bool (formulaLeafWord (f.restrict false)) &&
       L_coNP_bool (formulaLeafWord (f.restrict true))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [L_coNP_bool, formulaLeafWord, List.all_map, List.all_eq_true, List.mem_range,
    Function.comp_apply, id_eq, Bool.and_eq_true]
  constructor
  · intro hall
    constructor
    · intro k hk
      have h1 := hall (2 * k) (by rw [Nat.pow_succ]; omega)
      have hnb : natToBits (n + 1) (2 * k) = false :: natToBits n k := by simp [natToBits]
      rwa [hnb, bitsToAssign_cons, ← PNP.FiniteSearch.Formula.eval_restrict] at h1
    · intro k hk
      have h1 := hall (2 * k + 1) (by rw [Nat.pow_succ]; omega)
      have hnb : natToBits (n + 1) (2 * k + 1) = true :: natToBits n k := by
        simp [natToBits]
        have : (2 * k + 1) / 2 = k := by omega
        rw [this]
      rwa [hnb, bitsToAssign_cons, ← PNP.FiniteSearch.Formula.eval_restrict] at h1
  · rintro ⟨h0, h1⟩ i hi
    rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk2 : i = 2 * k := by omega
      have hklt : k < 2 ^ n := by rw [Nat.pow_succ] at hi; omega
      have hnb : natToBits (n + 1) (2 * k) = false :: natToBits n k := by simp [natToBits]
      rw [hk2, hnb, bitsToAssign_cons, ← PNP.FiniteSearch.Formula.eval_restrict]
      exact h0 k hklt
    · have hklt : k < 2 ^ n := by rw [Nat.pow_succ] at hi; omega
      have hnb : natToBits (n + 1) (2 * k + 1) = true :: natToBits n k := by
        simp [natToBits]
        have : (2 * k + 1) / 2 = k := by omega
        rw [this]
      rw [hk, hnb, bitsToAssign_cons, ← PNP.FiniteSearch.Formula.eval_restrict]
      exact h1 k hklt

/-- Purely existential `QBF` (`∀ q ∈ qs, q = true`) equals `L_NP_bool` evaluated on the balanced
`2 ^ qs.length`-leaf string `formulaLeafWord f`. -/
theorem evalQBF_exist_eq_L_NP_formulaLeafWord :
    ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      (∀ q ∈ qs, q = true) →
      PNP.SelfReduciblePSPACE.evalQBF qs f = L_NP_bool (formulaLeafWord f)
  | [], f, _ => by
      have heq : bitsToAssign 0 [] = Fin.elim0 := funext fun j => Fin.elim0 j
      simp [PNP.SelfReduciblePSPACE.evalQBF, formulaLeafWord, L_NP_bool, natToBits, heq]
  | q :: qs, f, hq => by
      have hqt : q = true := hq q (List.mem_cons_self ..)
      subst hqt
      have hrest : ∀ r ∈ qs, r = true := fun r hr => hq r (List.mem_cons_of_mem _ hr)
      simp only [PNP.SelfReduciblePSPACE.evalQBF]
      rw [evalQBF_exist_eq_L_NP_formulaLeafWord qs (f.restrict false) hrest,
        evalQBF_exist_eq_L_NP_formulaLeafWord qs (f.restrict true) hrest,
        ← L_NP_formulaLeafWord_succ]

/-- Purely universal `QBF` (`∀ q ∈ qs, q = false`) equals `L_coNP_bool` evaluated on the balanced
`2 ^ qs.length`-leaf string `formulaLeafWord f`. -/
theorem evalQBF_univ_eq_L_coNP_formulaLeafWord :
    ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      (∀ q ∈ qs, q = false) →
      PNP.SelfReduciblePSPACE.evalQBF qs f = L_coNP_bool (formulaLeafWord f)
  | [], f, _ => by
      have heq : bitsToAssign 0 [] = Fin.elim0 := funext fun j => Fin.elim0 j
      simp [PNP.SelfReduciblePSPACE.evalQBF, formulaLeafWord, L_coNP_bool, natToBits, heq]
  | q :: qs, f, hq => by
      have hqf : q = false := hq q (List.mem_cons_self ..)
      subst hqf
      have hrest : ∀ r ∈ qs, r = false := fun r hr => hq r (List.mem_cons_of_mem _ hr)
      simp only [PNP.SelfReduciblePSPACE.evalQBF]
      rw [evalQBF_univ_eq_L_coNP_formulaLeafWord qs (f.restrict false) hrest,
        evalQBF_univ_eq_L_coNP_formulaLeafWord qs (f.restrict true) hrest,
        ← L_coNP_formulaLeafWord_succ]

/-- **Bridge 2 (`PNP.SelfReduciblePSPACE`):**
Connects BCS92 balanced leaf-tree evaluation and oracle diagonalization with `SelfReduciblePSPACE`:
1. Pure existential and universal `evalQBF` equal `L_NP_bool` and `L_coNP_bool` on `formulaLeafWord`;
2. `TQBF` Bellman local self-reducibility (`passesQBFLocalTests_iff_correct`);
3. `bstarQBF` and every `true`-prefixed finite extension are `QBFCollapsingOracle`s;
4. Unconditional uniform-oracle refutation across all `QBFCollapsingOracle`s (even with unbounded
   fuel off `bstarQBF`), paired with BCS92's 6-way universal oracle separation engine. -/
theorem bcs92_bridge_self_reducible_pspace :
    -- (1) Exact leaf-string correspondence for `∃ⁿ` (`L_NP`) and `∀ⁿ` (`L_coNP`) `QBF`:
    ((∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        (∀ q ∈ qs, q = true) →
        PNP.SelfReduciblePSPACE.evalQBF qs f = L_NP_bool (formulaLeafWord f)) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        (∀ q ∈ qs, q = false) →
        PNP.SelfReduciblePSPACE.evalQBF qs f = L_coNP_bool (formulaLeafWord f))) ∧
    -- (2) `TQBF` Bellman 3-call local self-reducibility:
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    -- (3) `bstarQBF` and `true`-prefixed finite extensions collapse `TQBF`:
    (PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      ∀ S : List Word, (∀ q ∈ S, ∃ z, q = true :: z) →
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle
          (PNP.OracleTapeMachine.finiteOracle PNP.SelfReduciblePSPACE.bstarQBF S)) ∧
    -- (4) Unconditional uniform `QBF`-collapsing oracle solver refutation:
    (¬ ∃ e : Nat,
      (∃ c₀ k₀ : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e
          PNP.SelfReduciblePSPACE.bstarQBF x (c₀ * (x.length + 1) ^ k₀) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat
          PNP.SelfReduciblePSPACE.bstarQBF x)) ∧
      (∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∀ x : Word, ∃ t : Nat, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x t = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x))) ∧
    -- (5) BCS92 6-way universal oracle separation engine:
    ((∃ O L, NP_O O L ∧ ¬ coNP_O O L) ∧
      (∃ O L, coNP_O O L ∧ ¬ NP_O O L) ∧
      (∃ O L, ParityP_O O L ∧ ¬ NP_O O L) ∧
      (∃ O L, NP_O O L ∧ ¬ ParityP_O O L) ∧
      (∃ O L, PP_O O L ∧ ¬ NP_O O L) ∧
      (∃ O L, NP_O O L ∧ ¬ US_O O L)) :=
  ⟨⟨evalQBF_exist_eq_L_NP_formulaLeafWord, evalQBF_univ_eq_L_coNP_formulaLeafWord⟩,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.finiteOracle_bstarQBF_collapsing⟩,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver_unbounded_fuel,
   bcs92_universal_oracle_separation_engine⟩

/-! ## Section 3: Bridge 3 — Regular Leaf Languages and Compiled DFAs (`PNP.FiniteAutomata`) -/

/-- Minimal 2-state DFA recognizing the `NP` leaf language `L_NP_bool`. -/
def dfaLNP : DFA Bool Bool where
  step s b := s || b
  start := false
  accept := {true}

-- Helper: `dfaLNP.evalFrom s w = (s || L_NP_bool w)`.
private theorem dfaLNP_evalFrom (s : Bool) (w : Word) :
    dfaLNP.evalFrom s w = (s || L_NP_bool w) := by
  induction w generalizing s with
  | nil => simp [dfaLNP, L_NP_bool]
  | cons b ws ih =>
      rw [DFA.evalFrom_cons, ih]
      simp [dfaLNP, L_NP_bool, Bool.or_assoc]

/-- `L_NP` is a regular language (`Language.IsRegular`), recognized by the 2-state DFA `dfaLNP`. -/
theorem L_NP_isRegular : Language.IsRegular ({w : Word | L_NP_bool w = true} : Language Bool) := by
  refine ⟨Bool, inferInstance, dfaLNP, ?_⟩
  ext w
  change dfaLNP.evalFrom false w ∈ dfaLNP.accept ↔ L_NP_bool w = true
  rw [dfaLNP_evalFrom]
  simp [dfaLNP]

/-- Minimal 2-state DFA recognizing the `co-NP` leaf language `L_coNP_bool`. -/
def dfaLcoNP : DFA Bool Bool where
  step s b := s && b
  start := true
  accept := {true}

-- Helper: `dfaLcoNP.evalFrom s w = (s && L_coNP_bool w)`.
private theorem dfaLcoNP_evalFrom (s : Bool) (w : Word) :
    dfaLcoNP.evalFrom s w = (s && L_coNP_bool w) := by
  induction w generalizing s with
  | nil => simp [dfaLcoNP, L_coNP_bool]
  | cons b ws ih =>
      rw [DFA.evalFrom_cons, ih]
      simp [dfaLcoNP, L_coNP_bool, Bool.and_assoc]

/-- `L_coNP` is a regular language (`Language.IsRegular`), recognized by the 2-state DFA `dfaLcoNP`. -/
theorem L_coNP_isRegular :
    Language.IsRegular ({w : Word | L_coNP_bool w = true} : Language Bool) := by
  refine ⟨Bool, inferInstance, dfaLcoNP, ?_⟩
  ext w
  change dfaLcoNP.evalFrom true w ∈ dfaLcoNP.accept ↔ L_coNP_bool w = true
  rw [dfaLcoNP_evalFrom]
  simp [dfaLcoNP]

/-- Minimal 2-state DFA recognizing the `⊕P` leaf language `L_ParityP_bool`. -/
def dfaLParityP : DFA Bool Bool where
  step s b := xor s b
  start := false
  accept := {true}

-- Helper: `dfaLParityP.evalFrom s w = xor s (L_ParityP_bool w)`.
private theorem dfaLParityP_evalFrom (s : Bool) (w : Word) :
    dfaLParityP.evalFrom s w = xor s (L_ParityP_bool w) := by
  induction w generalizing s with
  | nil => simp [dfaLParityP, L_ParityP_bool]
  | cons b ws ih =>
      rw [DFA.evalFrom_cons, ih]
      change xor (xor s b) (decide (ws.count true % 2 = 1)) =
        xor s (decide ((b :: ws).count true % 2 = 1))
      cases b with
      | false =>
          have hc : (false :: ws).count true = ws.count true := by simp
          rw [hc]
          cases s <;> simp
      | true =>
          have hc : (true :: ws).count true = ws.count true + 1 := by simp
          rw [hc]
          rcases Nat.mod_two_eq_zero_or_one (ws.count true) with hm | hm
          · have hm' : (ws.count true + 1) % 2 = 1 := by omega
            cases s <;> simp [hm, hm']
          · have hm' : (ws.count true + 1) % 2 = 0 := by omega
            cases s <;> simp [hm, hm']

/-- `L_ParityP` is a regular language (`Language.IsRegular`), recognized by the 2-state DFA
`dfaLParityP`. -/
theorem L_ParityP_isRegular :
    Language.IsRegular ({w : Word | L_ParityP_bool w = true} : Language Bool) := by
  refine ⟨Bool, inferInstance, dfaLParityP, ?_⟩
  ext w
  change dfaLParityP.evalFrom false w ∈ dfaLParityP.accept ↔ L_ParityP_bool w = true
  rw [dfaLParityP_evalFrom]
  simp [dfaLParityP]

/-- Minimal 3-state DFA recognizing the `US` leaf language `L_US_bool` (counting `true` bits
capped at `2`). -/
def dfaLUS : DFA Bool (Fin 3) where
  step s b := if b then (if s.val = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩) else s
  start := ⟨0, by decide⟩
  accept := {⟨1, by decide⟩}

-- Helper: `(dfaLUS.evalFrom s w).val = min 2 (s.val + w.count true)`.
private theorem dfaLUS_evalFrom_val (s : Fin 3) (w : Word) :
    (dfaLUS.evalFrom s w).val = min 2 (s.val + w.count true) := by
  induction w generalizing s with
  | nil =>
      have hs : s.val ≤ 2 := Nat.lt_succ_iff.mp s.isLt
      simp [dfaLUS]
      omega
  | cons b ws ih =>
      rw [DFA.evalFrom_cons, ih]
      cases b with
      | false =>
          simp [dfaLUS]
      | true =>
          have hstep : (dfaLUS.step s true).val = min 2 (s.val + 1) := by
            rcases s with ⟨v, hv⟩
            have hv2 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
            rcases hv2 with rfl | rfl | rfl <;> rfl
          rw [hstep]
          simp only [List.count_cons_self]
          omega

/-- `L_US` is a regular language (`Language.IsRegular`), recognized by the 3-state DFA `dfaLUS`. -/
theorem L_US_isRegular :
    Language.IsRegular ({w : Word | L_US_bool w = true} : Language Bool) := by
  refine ⟨Fin 3, inferInstance, dfaLUS, ?_⟩
  ext w
  change dfaLUS.evalFrom ⟨0, by decide⟩ w ∈ ({⟨1, by decide⟩} : Set (Fin 3)) ↔ L_US_bool w = true
  have hv := dfaLUS_evalFrom_val ⟨0, by decide⟩ w
  simp only [Nat.zero_add] at hv
  rw [Set.mem_singleton_iff, Fin.ext_iff, hv]
  simp only [L_US_bool, decide_eq_true_eq]
  omega

/-- **Bridge 3 (`PNP.FiniteAutomata`):**
Connects BCS92 regular leaf languages (`L_NP`, `L_coNP`, `L_ParityP`, `L_US` — whose regular-DFA
acceptance hierarchy characterizes bounded-alternation / `PSPACE` leaf classes) with
`PNP.FiniteAutomata`:
1. Explicit minimal `DFA` regularity proofs for `L_NP`, `L_coNP`, `L_ParityP`, and `L_US`;
2. Every finite word list `words` is regular (`list_language_regular`) and decided by the compiled
   DFA decider `decideWord words` (`decideWord_iff`);
3. Embedding `LeafLangPair.ofTotal (PNP.FiniteAutomata.decideWord words)` into BCS92 gives the exact
   all-oracle inclusion characterization `(∀ O L, LeafP ... O L → LeafP B O L) ↔ PltRed ... B`
   for every balanced-nontrivial leaf language `B`. -/
theorem bcs92_bridge_finite_automata :
    -- (1) Explicit minimal-DFA regularity of `L_NP`, `L_coNP`, `L_ParityP`, and `L_US`:
    (Language.IsRegular ({w : Word | L_NP_bool w = true} : Language Bool) ∧
      Language.IsRegular ({w : Word | L_coNP_bool w = true} : Language Bool) ∧
      Language.IsRegular ({w : Word | L_ParityP_bool w = true} : Language Bool) ∧
      Language.IsRegular ({w : Word | L_US_bool w = true} : Language Bool)) ∧
    -- (2) Finite-list compiled DFA regularity & decider equivalence:
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      (∀ input : Word, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words)) ∧
    -- (3) Exact BCS92 `≤_m^{plt}` characterization for every compiled finite-list DFA leaf language:
    (∀ (words : List Word) (B : LeafLangPair), B.NontrivialBalanced →
      ((∀ (O : Oracle) (L : Lang),
          LeafP (LeafLangPair.ofTotal (PNP.FiniteAutomata.decideWord words)) O L →
          LeafP B O L) ↔
        PltRed (LeafLangPair.ofTotal (PNP.FiniteAutomata.decideWord words)) B)) := by
  refine ⟨⟨L_NP_isRegular, L_coNP_isRegular, L_ParityP_isRegular, L_US_isRegular⟩,
    fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
      PNP.FiniteAutomata.decideWord_iff words⟩,
    fun words _ hB => bcs92_main_characterization (fun w => ?_) hB⟩
  cases h : PNP.FiniteAutomata.decideWord words w
  · exact Or.inr h
  · exact Or.inl h

/-! ## Section 4: Bridge 4 — Alternating Computation Trees (`PNP.CKSAPTimeEqPSPACETheorem`) -/

/-- Balanced `2 ^ m`-leaf evaluation string of a single-block verifier `V : List (List Bool) → Bool`
indexed by little-endian `m`-bit strings `natToBits m i`. -/
def blockVerifierLeafWord (m : Nat) (V : List (List Bool) → Bool) : Word :=
  (List.range (2 ^ m)).map (fun i => V [natToBits m i])

/-- Length of `blockVerifierLeafWord m V` is exactly `2 ^ m`. -/
theorem blockVerifierLeafWord_length (m : Nat) (V : List (List Bool) → Bool) :
    (blockVerifierLeafWord m V).length = 2 ^ m := by
  simp [blockVerifierLeafWord]

/-- Exact 1-block `Σ₁` (`NP`) correspondence between CKS's `QPred m V 1 true []` and BCS92's
`L_NP_bool` evaluated on the balanced `2 ^ m`-leaf string `blockVerifierLeafWord m V`. -/
theorem qpred_sigma1_iff_L_NP (m : Nat) (V : List (List Bool) → Bool) :
    PNP.CKSAPTimeEqPSPACETheorem.QPred m V 1 true [] ↔
      L_NP_bool (blockVerifierLeafWord m V) = true := by
  simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, L_NP_bool,
    blockVerifierLeafWord, List.any_map, List.any_eq_true, List.mem_range,
    Function.comp_apply, id_eq]
  constructor
  · rintro ⟨y, hy, hV⟩
    refine ⟨bitsToNat y, hy ▸ bitsToNat_lt y, ?_⟩
    rwa [← hy, natToBits_bitsToNat]
  · rintro ⟨i, _, hV⟩
    exact ⟨natToBits m i, natToBits_length m i, hV⟩

/-- Exact 1-block `Π₁` (`co-NP`) correspondence between CKS's `QPred m V 1 false []` and BCS92's
`L_coNP_bool` evaluated on the balanced `2 ^ m`-leaf string `blockVerifierLeafWord m V`. -/
theorem qpred_pi1_iff_L_coNP (m : Nat) (V : List (List Bool) → Bool) :
    PNP.CKSAPTimeEqPSPACETheorem.QPred m V 1 false [] ↔
      L_coNP_bool (blockVerifierLeafWord m V) = true := by
  simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, L_coNP_bool,
    blockVerifierLeafWord, List.all_map, List.all_eq_true, List.mem_range,
    Function.comp_apply, id_eq]
  constructor
  · intro hall i _
    exact hall (natToBits m i) (natToBits_length m i)
  · intro hall y hy
    have h1 := hall (bitsToNat y) (hy ▸ bitsToNat_lt y)
    rwa [← hy, natToBits_bitsToNat] at h1

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects BCS92 balanced `poly(n)`-depth leaf trees with Chandra–Kozen–Stockmeyer alternating
computation trees (`APTIME = PSPACE`, `APSPACE = EXPTIME`, and `Σ_k` path-replay evaluation):
1. Exact 1-block correspondence tying CKS `dfsEval (sigmaATM m V)` directly to `L_NP_bool` and
   `L_coNP_bool` on `blockVerifierLeafWord m V`;
2. Full `k`-block `Σ_k ⊆ APTIME ⊆ PSPACE` stack-depth bound (`sigma_in_dspace`);
3. `APTIME ⊆ PSPACE`, `PSPACE ⊆ NPSPACE`, and `APTIME` complement closure
   (`aptime_pspace_simulations`). -/
theorem bcs92_bridge_cks_aptime_pspace :
    -- (1) Exact 1-block `sigmaATM` path-replay ↔ BCS92 `L_NP` / `L_coNP` balanced leaf evaluation:
    (∀ (m : ℕ) (V : List (List Bool) → Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨1, true, [], []⟩ (1 * (m + 1)) [] = true ↔
        L_NP_bool (blockVerifierLeafWord m V) = true) ∧
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨1, false, [], []⟩ (1 * (m + 1)) [] = true ↔
        L_coNP_bool (blockVerifierLeafWord m V) = true)) ∧
    -- (2) General `k`-block `Σ_k ⊆ APTIME ⊆ PSPACE` stack-depth ceiling:
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    -- (3) CKS `APTIME ⊆ PSPACE`, `PSPACE ⊆ NPSPACE`, and `APTIME` complement closure:
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ),
          ∀ x : List Bool,
            PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init
                (x.length ^ k + k) [] = L x ∧
            ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
                (x.length ^ k + k) [] t' q →
              q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
                ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                  d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) := by
  refine ⟨fun m V => ⟨?_, ?_⟩,
    fun m V k ex => PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations⟩
  · exact (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V 1 true).1.trans
      (qpred_sigma1_iff_L_NP m V)
  · exact (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V 1 false).1.trans
      (qpred_pi1_iff_L_coNP m V)

/-! ## Section 5: Bridge 5 — Grand Barrier Synthesis (Isolated `Peano` Consistency) -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Unites BCS92's exact `≤_m^{plt}` characterization of relativizable inclusions and universal oracle
separation engine with the choice-free constructive separations (`satActiveVars = sat` and
`¬InPPoly diagonalHardLang`, projecting strictly `.1` and `.2.1` of
`unconditional_constructive_separations_choice_free`) and the four-barrier synthesis
(`four_barrier_and_escape_route_synthesis`). The arithmetic consistency assumption
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to this bridge
and `bcs92_unified_atlas` below. -/
theorem bcs92_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) BCS92 exact `≤_m^{plt}` relativizable-inclusion characterization & 6-way separation engine:
    ((∀ (A B : LeafLangPair), (∀ w : Word, A.yes w ∨ A.no w) → B.NontrivialBalanced →
        ((∀ (O : Oracle) (L : Lang), LeafP A O L → LeafP B O L) ↔ PltRed A B)) ∧
      ((∃ O L, NP_O O L ∧ ¬ coNP_O O L) ∧
        (∃ O L, coNP_O O L ∧ ¬ NP_O O L) ∧
        (∃ O L, ParityP_O O L ∧ ¬ NP_O O L) ∧
        (∃ O L, NP_O O L ∧ ¬ ParityP_O O L) ∧
        (∃ O L, PP_O O L ∧ ¬ NP_O O L) ∧
        (∃ O L, NP_O O L ∧ ¬ US_O O L))) ∧
    -- (2) Choice-free constructive separations (`.1` and `.2.1` of `GrandBarrierSynthesis`):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (3) Four-barrier & escape-route synthesis (`Relativization`, `Natural Proofs`,
    --     `Indirect Diagonalization`, `Williams Frontier & Meta-Complexity`):
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∀ q : Word, PNP.OracleCounterexample.counterexampleOracle q =
          PNP.CircuitClosureOracle.bstar q) ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
        (∃ p₁ p₂ : PNP.BinaryMachine.Program,
          (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
            PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
              PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : Word) (m T : Nat),
            PNP.SATCertificate.compileTableauWord p₁ x m T ≠
              PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
          PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
        (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize
            (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n →
            PNP.NaturalProofsBarrier.uniformHits
              (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
      ((∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
          20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
            (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
      ((∀ {B S D_bound T_fast : Nat → Nat},
          PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
            False) ∧
        (∀ {M : Nat} (f : PNP.FiniteSearch.Formula M) (n : Nat),
          PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
            (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
        (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) := by
  have hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨⟨fun _ _ hA hB => bcs92_main_characterization hA hB,
      bcs92_universal_oracle_separation_engine⟩,
    ⟨hcore.1, hcore.2.1⟩,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

/-! ## Section 6: Unified Bovet–Crescenzi–Silvestri (1992) Grand Atlas Theorem -/

/-- **Unified Bovet–Crescenzi–Silvestri (1992) Leaf-Languages Atlas (`bcs92_unified_atlas`):**
Master theorem uniting all pillars of Bovet, Crescenzi, and Silvestri (*TCS* **104**(2):263–283,
1992, `doi:10.1016/0304-3975(92)90125-y`), together with its sharpness contrasts, positive
`≤_m^{plt}` inclusions, five kernel-checked `decide` witnesses, and five live public `PNP`
bridges:
1. Exact balanced leaf-language characterizations of `NP^O`, `co-NP^O`, `⊕P^O`, `PP^O`, `US^O`,
   `UP^O`, and `BPP^O` for EVERY oracle `O`, plus `≤_m^{plt}` preorder (reflexivity & transitivity);
2. Flagship BCS92 Theorem 3.2 `(∀ O, LeafP A O ⊆ LeafP B O) ↔ A ≤_m^{plt} B` (total and promise
   forms) and the 6-way universal oracle separation engine;
3. Sharpness contrasts (`O(|w|)` linear queries collapse all total leaf languages into `L_NP`;
   non-relativizing inclusions such as `IP = PSPACE` sit strictly outside `≤_m^{plt}`), plus eight
   explicit positive `≤_m^{plt}` reductions and their `∀ O` relativized class inclusions;
4. Five executable `decide`-checked finite witnesses;
5. All five live public `PNP` bridges (`ConstructiveKarpLipton`, `SelfReduciblePSPACE`,
   `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem bcs92_unified_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Exact leaf-language characterizations of 7 standard classes & `≤_m^{plt}` preorder:
    ((∀ (O : Oracle) (L : Lang),
        (LeafP L_NP O L ↔ NP_O O L) ∧
        (LeafP L_coNP O L ↔ coNP_O O L) ∧
        (LeafP L_ParityP O L ↔ ParityP_O O L) ∧
        (LeafP L_PP O L ↔ PP_O O L) ∧
        (LeafP L_US O L ↔ US_O O L) ∧
        (LeafP L_UP O L ↔ UP_O O L) ∧
        (LeafP L_BPP O L ↔ BPP_O O L)) ∧
      (∀ A : LeafLangPair, PltRed A A) ∧
      (∀ A B C : LeafLangPair, PltRed A B → PltRed B C → PltRed A C)) ∧
    -- (2) Main BCS92 characterization (total & promise) + 6-way universal oracle separation engine:
    ((∀ (A B : LeafLangPair), (∀ w : Word, A.yes w ∨ A.no w) → B.NontrivialBalanced →
        ((∀ (O : Oracle) (L : Lang), LeafP A O L → LeafP B O L) ↔ PltRed A B)) ∧
      (∀ (A B : LeafLangPair), A.BalancedBaseValid → B.NontrivialBalanced →
        ((∀ (O : Oracle) (L : Lang), LeafP A O L → LeafP B O L) ↔ PltRedPromise A B)) ∧
      ((∃ O L, NP_O O L ∧ ¬ coNP_O O L) ∧
        (∃ O L, coNP_O O L ∧ ¬ NP_O O L) ∧
        (∃ O L, ParityP_O O L ∧ ¬ NP_O O L) ∧
        (∃ O L, NP_O O L ∧ ¬ ParityP_O O L) ∧
        (∃ O L, PP_O O L ∧ ¬ NP_O O L) ∧
        (∃ O L, NP_O O L ∧ ¬ US_O O L))) ∧
    -- (3) Sharpness contrasts & 8 positive `≤_m^{plt}` / `∀ O` inclusions:
    (((∀ L : Word → Bool, LinearQueryRed (LeafLangPair.ofTotal L) L_NP) ∧
        (LinearQueryRed L_coNP L_NP ∧ ¬ PltRed L_coNP L_NP) ∧
        (LinearQueryRed L_ParityP L_NP ∧ ¬ PltRed L_ParityP L_NP) ∧
        (LinearQueryRed L_PP L_NP ∧ ¬ PltRed L_PP L_NP) ∧
        (LinearQueryRed L_NP L_coNP ∧ ¬ PltRed L_NP L_coNP)) ∧
      (PltRed L_NP L_PP ∧ PltRed L_coNP L_PP ∧ PltRed L_coNP L_US ∧ PltRed L_US L_PP ∧
        PltRed L_UP L_NP ∧ PltRed L_UP L_US ∧ PltRed L_UP L_ParityP ∧ PltRed L_BPP L_PP) ∧
      (∀ (O : Oracle) (L : Lang),
        (NP_O O L → PP_O O L) ∧ (coNP_O O L → PP_O O L) ∧ (coNP_O O L → US_O O L) ∧
        (US_O O L → PP_O O L) ∧ (UP_O O L → NP_O O L) ∧ (UP_O O L → US_O O L) ∧
        (UP_O O L → ParityP_O O L) ∧ (BPP_O O L → PP_O O L))) ∧
    -- (4) Five kernel-checked `decide` witnesses:
    (((L_NP_bool [false, false, false, false] = false ∧
        L_coNP_bool [true, true, true, true] = true ∧
        L_US_bool [true, false, false, false] = true) ∧
      (L_NP_bool [false, false, true, false] = true ∧
        L_coNP_bool (candNPToCoNP2Query.evalWordExec 2 [false, false, true, false]) = false) ∧
      (L_ParityP_bool [true, false, true, false] = false ∧
        L_NP_bool (candParityToNP2Query.evalWordExec 2 [true, false, true, false]) = true) ∧
      ((allWords 4).all (fun w =>
          decide ((pltRed_NP_PP_reduction.evalWordExec 2 w).length = 8 ∧
            L_NP_bool w = L_PP_bool (pltRed_NP_PP_reduction.evalWordExec 2 w))) = true) ∧
      ((allWords 4).all (fun w =>
          decide ((pltRed_coNP_US_reduction.evalWordExec 2 w).length = 8 ∧
            L_coNP_bool w = L_US_bool (pltRed_coNP_US_reduction.evalWordExec 2 w))) = true ∧
        (allWords 2).all (fun w =>
          decide ((pltRed_US_PP_red.evalWordExec 1 w).length = 16 ∧
            L_US_bool w = L_PP_bool (pltRed_US_PP_red.evalWordExec 1 w))) = true))) ∧
    -- (5) Five live public `PNP` bridges:
    ((¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        (∀ L : Word → Bool, PNP.SATCertificate.InP L → PNP.ConstructiveKarpLipton.InPPoly L)) ∧
      ((∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
          (∀ q ∈ qs, q = true) →
          PNP.SelfReduciblePSPACE.evalQBF qs f = L_NP_bool (formulaLeafWord f)) ∧
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF) ∧
      (Language.IsRegular ({w : Word | L_NP_bool w = true} : Language Bool) ∧
        Language.IsRegular ({w : Word | L_coNP_bool w = true} : Language Bool) ∧
        Language.IsRegular ({w : Word | L_ParityP_bool w = true} : Language Bool) ∧
        Language.IsRegular ({w : Word | L_US_bool w = true} : Language Bool)) ∧
      (∀ (m : ℕ) (V : List (List Bool) → Bool),
        (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨1, true, [], []⟩ (1 * (m + 1)) [] = true ↔
          L_NP_bool (blockVerifierLeafWord m V) = true) ∧
        (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨1, false, [], []⟩ (1 * (m + 1)) [] = true ↔
          L_coNP_bool (blockVerifierLeafWord m V) = true)) ∧
      (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f)) := by
  have hw1 := witness_leaf_languages_4_and_8
  have hw2 := witness_adversary_NP_to_coNP_4bit
  have hw3 := witness_adversary_ParityP_to_NP_4bit
  have hb1 := bcs92_bridge_constructive_karp_lipton
  have hb2 := bcs92_bridge_self_reducible_pspace
  have hb3 := bcs92_bridge_finite_automata
  have hb4 := bcs92_bridge_cks_aptime_pspace
  have hb5 := bcs92_bridge_grand_barrier_synthesis
  refine ⟨⟨bcs92_standard_class_characterizations, pltRed_refl, fun _ _ _ => pltRed_trans⟩,
    ⟨fun _ _ hA hB => bcs92_main_characterization hA hB,
      fun _ _ hA hB => bcs92_main_characterization_promise hA hB,
      bcs92_universal_oracle_separation_engine⟩,
    ⟨bcs92_linear_queries_break_relativization, bcs92_positive_plt_inclusions,
      bcs92_positive_relativized_inclusions⟩,
    ⟨⟨hw1.1.1, hw1.2.2.2.1.2.1, hw1.2.1.2.2.2.2⟩,
      ⟨hw2.2.2.2.2.1, hw2.2.2.2.2.2⟩,
      ⟨hw3.2.2.2.2.1, hw3.2.2.2.2.2⟩,
      witness_positive_NP_to_PP_4to8,
      witness_positive_coNP_to_US_and_US_to_PP⟩,
    ⟨⟨hb1.2.2.2.2, hb1.2.2.2.1⟩,
      ⟨hb2.1.1, hb2.2.2.1.1⟩,
      hb3.1,
      hb4.1,
      hb5.2.1.1⟩⟩

end PNP.LeafLanguagesBovetCrescenziSilvestri92Atlas
