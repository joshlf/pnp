/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.FST05SemanticPromiseModelCore
import PNP.FST05LengthIndexedDelayedDiagCore
import PNP.FST05FiveClassHierarchiesAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Semantic Hierarchies Atlas (Fortnow–Santhanam–Trevisan 2005)

This atlas module unifies the five-class semantic time hierarchies of Lance Fortnow, Rahul
Santhanam, and Luca Trevisan, *"Hierarchies for Semantic Classes"*, *37th Annual ACM Symposium on
Theory of Computing (STOC '05)*, pp. 348–355 (`doi:10.1145/1060590.1060642`), with five existing
complexity-theoretic and proof-theoretic components of the `PNP` library:

1. **Finite Automata (`PNP.FiniteAutomata`):** We construct a concrete clocked `AdvProg`
   `wordListProg` matching any finite word list `words : List Word` in constant time without advice
   (`InDTIME 1 0`), proving that every compiled finite-list regular language
   (`PNP.FiniteAutomata.decideWord words`) sits inside `DTIME(n)/0` and hence inside all five
   semantic classes at `(1, 0)`, strictly below every `(2, 1)` semantic class.
2. **Primitive-Recursive Peano Proof Checking (`PNP.ComputablePeanoProof`):** Pairs the
   primitive-recursive Peano proof relation (`checkProofPeanoNat_primrec`,
   `primrecRel_proof_peano`) with the explicit deterministic brute-force semantic promise checkers
   (`SemanticSpec.bruteStmt_spec`) across `RTIME`, `ZPTIME`, `BPTIME`, `MATIME`, and
   `NTIME ∩ co-NTIME`.
3. **Alternating Time and `PSPACE` (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs Chandra–Kozen–Stockmeyer
   alternating polynomial time and `PSPACE` upper bounds (`sigma_in_dspace`, `cvpATM_eval`) with
   the five semantic polynomial-time hierarchies and inter-class inclusions.
4. **QBF Self-Reducibility (`PNP.SelfReduciblePSPACE`):** Contrasts downward self-reducible QBF
   local testing (`passesQBFLocalTests_iff_correct`) and non-uniformity of collapsing QBF oracle
   solvers (`no_uniform_qbf_collapsing_solver`) with the advice-guarded delayed diagonalization
   hierarchies and sharpness obstructions.
5. **Grand Barrier Synthesis (`PNP.GrandBarrierSynthesis`):** Assembles the five-class semantic
   hierarchies, sharpness theorems, and bridges alongside the constructive active-variable SAT and
   non-uniform `diagonalHardLang ∉ P/poly` separations plus the consistency-conditional
   four-barrier synthesis.
-/

set_option autoImplicit false

namespace PNP.SemanticHierarchiesFST05Atlas

open PNP.FST05SemanticPromiseModelCore
open PNP.FST05LengthIndexedDelayedDiagCore
open PNP.FST05FiveClassHierarchiesAndSharpnessTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-!
## 1. Bridge 1: Finite Automata (`PNP.FiniteAutomata`)
-/

section FiniteAutomataBridge

/-- Expression testing whether input `x` matches every bit of `w` starting at offset `idx`,
evaluating to `1` on an exact bit-for-bit match and `0` otherwise. -/
def matchWordBitsExpr : Word → Nat → Expr
  | [], _ => .const 1
  | b :: rest, idx =>
      .bin .mul
        (.bin .eq (.bitX (.const idx)) (.const (if b then 1 else 0)))
        (matchWordBitsExpr rest (idx + 1))

/-- Recursive boolean predicate checking whether `x` matches `w` bit-for-bit starting at `idx`. -/
def matchWordBits (x : Word) : Word → Nat → Bool
  | [], _ => true
  | b :: rest, idx => ((x[idx]?).getD false == b) && matchWordBits x rest (idx + 1)

/-- Exact evaluation of `matchWordBitsExpr`: returns `1` if `matchWordBits x w idx = true` and `0`
otherwise. -/
theorem evalExpr_matchWordBitsExpr (w : Word) (idx : Nat) (x α wR rR : Word) (rg : Nat → Nat) :
    evalExpr x α wR rR rg (matchWordBitsExpr w idx) =
      if matchWordBits x w idx then 1 else 0 := by
  induction w generalizing idx with
  | nil => rfl
  | cons b rest ih =>
      change (if ((x[idx]?).getD false).toNat = (if b then 1 else 0) then 1 else 0) *
          evalExpr x α wR rR rg (matchWordBitsExpr rest (idx + 1)) =
        if (((x[idx]?).getD false == b) && matchWordBits x rest (idx + 1)) then 1 else 0
      rw [ih (idx + 1)]
      cases (x[idx]?).getD false <;> cases b <;> cases matchWordBits x rest (idx + 1) <;> rfl

/-- `matchWordBits x w idx = true` holds iff every index `j < w.length` matches
`(x[idx + j]?).getD false = w[j]`. -/
theorem matchWordBits_eq_true_iff (x : Word) :
    ∀ (w : Word) (idx : Nat),
      matchWordBits x w idx = true ↔
        ∀ (j : Nat) (hj : j < w.length), (x[idx + j]?).getD false = w[j]'hj
  | [], _ => by simp [matchWordBits]
  | b :: rest, idx => by
      simp only [matchWordBits, Bool.and_eq_true, beq_iff_eq, matchWordBits_eq_true_iff x rest]
      constructor
      · rintro ⟨hhead, htail⟩ j hj
        cases j with
        | zero => simpa using hhead
        | succ j' =>
            have hlt : j' < rest.length := by simpa using hj
            have h := htail j' hlt
            simpa [Nat.add_assoc, Nat.add_comm 1 j'] using h
      · intro hall
        refine ⟨?_, fun j' hj' => ?_⟩
        · exact hall 0 (by simp)
        have h := hall (j' + 1) (by simpa using hj')
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using h

/-- Expression testing exact word equality `x = w`: returns `1` if `x = w` and `0` otherwise. -/
def matchWordExpr (w : Word) : Expr :=
  .bin .mul (.bin .eq .lenX (.const w.length)) (matchWordBitsExpr w 0)

/-- Exact evaluation of `matchWordExpr w`: evaluates to `1` iff `x = w`, else `0`. -/
theorem evalExpr_matchWordExpr (w : Word) (x α wR rR : Word) (rg : Nat → Nat) :
    evalExpr x α wR rR rg (matchWordExpr w) = if x = w then 1 else 0 := by
  simp only [matchWordExpr, evalExpr, evalBinOp, evalExpr_matchWordBitsExpr]
  by_cases hlen : x.length = w.length
  · simp only [hlen, ↓reduceIte]
    by_cases heq : x = w
    · subst heq
      have hm : matchWordBits x x 0 = true :=
        (matchWordBits_eq_true_iff x x 0).mpr (fun j hj => by simp [hj])
      simp [hm]
    · have hm : matchWordBits x w 0 = false := by
        cases h : matchWordBits x w 0 with
        | false => rfl
        | true =>
            exfalso; apply heq
            have hall := (matchWordBits_eq_true_iff x w 0).mp h
            apply List.ext_getElem hlen
            intro j hjx hjw
            have hj := hall j hjw
            simpa [hjx] using hj
      simp [heq, hm]
  · have hne : x ≠ w := fun h => hlen (by rw [h])
    simp [hlen, hne]

/-- Expression summing `matchWordExpr w` across all words `w ∈ words`. -/
def matchWordListExpr : List Word → Expr
  | [] => .const 0
  | w :: ws => .bin .add (matchWordExpr w) (matchWordListExpr ws)

/-- `matchWordListExpr words` evaluates to a nonzero natural number iff `x ∈ words`. -/
theorem evalExpr_matchWordListExpr_pos_iff (words : List Word) (x α wR rR : Word) (rg : Nat → Nat) :
    0 < evalExpr x α wR rR rg (matchWordListExpr words) ↔ x ∈ words := by
  induction words with
  | nil => simp [matchWordListExpr, evalExpr]
  | cons w ws ih =>
      simp only [matchWordListExpr, evalExpr, evalBinOp, evalExpr_matchWordExpr, List.mem_cons]
      by_cases hxw : x = w
      · simp [hxw]
      · simp [hxw, ih]

/-- Concrete advice-free clocked `AdvProg` deciding membership in an arbitrary finite word list
`words : List Word` in constant time `4 + (matchWordListExpr words).cost`. -/
def wordListProg (words : List Word) : AdvProg where
  body := .assign 0 (.bin .add (.const 1) (.bin .lt (.const 0) (matchWordListExpr words)))
  outReg := 0

/-- Exact evaluation of `wordListProg words` matching `PNP.FiniteAutomata.decideWord words` at every
step budget `b ≥ 4 + (matchWordListExpr words).cost`. -/
theorem evalProg_wordListProg (words : List Word) (x α w r : Word) (b : Nat)
    (hb : 4 + (matchWordListExpr words).cost ≤ b) :
    evalProg (wordListProg words) x α w r b = some (PNP.FiniteAutomata.decideWord words x) := by
  have hcost : (Expr.bin .add (.const 1) (.bin .lt (.const 0) (matchWordListExpr words))).cost =
      4 + (matchWordListExpr words).cost := by
    simp [Expr.cost]; omega
  have hrun := runsTo_assign 0
    (.bin .add (.const 1) (.bin .lt (.const 0) (matchWordListExpr words)))
    x α w r (fun _ => 0) b (by omega)
  rw [evalProg_of_runsTo hrun]
  simp only [wordListProg, Function.update_self, evalExpr, evalBinOp]
  have hiff := (evalExpr_matchWordListExpr_pos_iff words x α w r (fun _ => 0)).trans
    (PNP.FiniteAutomata.decideWord_iff words x).symm
  cases hdec : PNP.FiniteAutomata.decideWord words x with
  | false =>
      have hnot : ¬ 0 < evalExpr x α w r (fun _ => 0) (matchWordListExpr words) := by
        intro hpos; have := hiff.mp hpos; simp [hdec] at this
      simp [hnot, decodeTri]
  | true =>
      have hpos : 0 < evalExpr x α w r (fun _ => 0) (matchWordListExpr words) := hiff.mpr hdec
      simp [hpos, decodeTri]

/-- **Bridge 1 (`PNP.FiniteAutomata`):** Every finite-list DFA language compiled by
`PNP.FiniteAutomata.compile` (`decideWord words`) is regular, belongs to `InDTIME 1 0` (advice-free
linear time), and therefore lies in all five semantic classes at `(1, 0)`, strictly below every
`(2, 1)` semantic class. -/
theorem finiteAutomata_decideWord_in_dtime_zero (words : List Word) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    InDTIME 1 0 (PNP.FiniteAutomata.decideWord words) ∧
    (∀ S : SemanticSpec, InSemanticPolyClass S 1 0 (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ S : SemanticSpec, ∃ L : Word → Bool,
      InSemanticPolyClass S 2 1 L ∧ ¬ InSemanticPolyClass S 1 0 L) := by
  have hdt : InDTIME 1 0 (PNP.FiniteAutomata.decideWord words) := by
    let C := 4 + (matchWordListExpr words).cost
    refine ⟨C, by dsimp only [C]; omega, wordListProg words, fun _ => [], fun _ => rfl,
      fun n x _ w r => ?_⟩
    exact evalProg_wordListProg words x [] (vecToWord w) (vecToWord r) (C * (n + 1) ^ 1 + C)
      (by dsimp only [C]; omega)
  exact ⟨PNP.FiniteAutomata.list_language_regular words, hdt,
    fun S => inDTIME_sub_semantic S hdt,
    fun S => fst05_tight_semantic_hierarchy_zero_vs_one S 1 2 (by omega) (by omega)⟩

end FiniteAutomataBridge

/-!
## 2. Bridge 2: Computable Peano Proof Checking (`PNP.ComputablePeanoProof`)
-/

section PeanoProofBridge
open Classical

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof verification
(`checkProofPeanoNat_primrec`, `primrecRel_proof_peano`) with deterministic clocked brute-force
semantic promise verification (`S.bruteStmt_spec`) and the tight `/0` vs. `/1` hierarchy across all
five semantic classes. -/
theorem peano_proof_primrec_and_semantic_promise_decidability :
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    (∀ (S : SemanticSpec) (code m k t : Nat) (x α w r : Word) (regs : Nat → Nat) (budget : Nat),
      regs 0 = code → regs 1 = m → regs 2 = k → regs 3 = t →
      m + k ≤ x.length → bruteBudget code m t ≤ budget →
      ∃ regs' : Nat → Nat,
        RunsTo S.bruteStmt x α w r regs budget regs' (bruteBudget code m t) ∧
        decodeTri (regs' bruteOutReg) =
          some (if S.PromiseAt (decodeProg code) m (x.take k) t
                then !(S.semanticVal (decodeProg code) (x.take m) (x.take k) t)
                else false)) ∧
    (∀ (S : SemanticSpec) (a b : Nat), 1 ≤ a → a < b →
      ∃ L : Word → Bool, InSemanticPolyClass S b 1 L ∧ ¬ InSemanticPolyClass S a 0 L) :=
  ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
   PNP.ComputablePeanoProof.primrecRel_proof_peano,
   fun S code m k t x α w r regs budget h0 h1 h2 h3 hlen hb =>
     S.bruteStmt_spec code m k t x α w r regs budget h0 h1 h2 h3 hlen hb,
   fun S a b ha hab => fst05_tight_semantic_hierarchy_zero_vs_one S a b ha hab⟩

end PeanoProofBridge

/-!
## 3. Bridge 3: Alternating Time and `PSPACE` (`PNP.CKSAPTimeEqPSPACETheorem`)
-/

section CKSAPTimeBridge

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs the alternating-time `Σ_k ⊆ APTIME ⊆ PSPACE`
simulation (`sigma_in_dspace`) and circuit-value ATM evaluator (`cvpATM_eval`) with the semantic
inter-class inclusion web (`DTIME ⊆ ZPTIME ⊆ RTIME`, `ZPTIME ⊆ NTIME ∩ co-NTIME ⊆ MATIME`,
`BPTIME ⊆ MATIME`) and the tight `/1` vs. `/1` hierarchies across all five classes. -/
theorem cks_aptime_pspace_and_five_class_hierarchies :
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ (gs : List PNP.CKSAPTimeEqPSPACETheorem.Gate),
      PNP.CKSAPTimeEqPSPACETheorem.WellFormed gs →
      ∀ (g : ℕ), g < gs.length → ∀ t, g + 1 ≤ t → ∀ b : Bool,
        (PNP.CKSAPTimeEqPSPACETheorem.cvpATM gs).eval t (g, b) =
          (PNP.CKSAPTimeEqPSPACETheorem.cval gs g == b)) ∧
    (∀ a k L, InZPTIME a k L → InRTIME a k L ∧ InNPInterCoNP a k L ∧ InMATIME a k L) ∧
    (∀ a k L, InBPTIME a k L → InMATIME a k L) ∧
    (∀ a b, 1 ≤ a → a < b →
      (∃ L, InRTIME b 1 L ∧ ¬ InRTIME a 1 L) ∧
      (∃ L, InZPTIME b 1 L ∧ ¬ InZPTIME a 1 L) ∧
      (∃ L, InBPTIME b 1 L ∧ ¬ InBPTIME a 1 L) ∧
      (∃ L, InMATIME b 1 L ∧ ¬ InMATIME a 1 L) ∧
      (∃ L, InNPInterCoNP b 1 L ∧ ¬ InNPInterCoNP a 1 L)) :=
  ⟨fun m V k ex => PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex,
   fun gs hwf => PNP.CKSAPTimeEqPSPACETheorem.cvpATM_eval gs hwf,
   fun _ _ _ h =>
     ⟨inZPTIME_sub_inRTIME h, inZPTIME_sub_inNPInterCoNP h,
      inNPInterCoNP_sub_inMATIME (inZPTIME_sub_inNPInterCoNP h)⟩,
   fun _ _ _ h => inBPTIME_sub_inMATIME h,
   fst05_rtime_zptime_bptime_matime_npconp_hierarchies.1⟩

end CKSAPTimeBridge

/-!
## 4. Bridge 4: QBF Self-Reducibility (`PNP.SelfReduciblePSPACE`)
-/

section SelfReduciblePSPACEBridge

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Contrasts downward self-reducible QBF local testing
(`passesQBFLocalTests_iff_correct`) and non-uniformity of QBF-collapsing oracle solvers
(`no_uniform_qbf_collapsing_solver`) with the advice-guarded delayed diagonalization hierarchies
and the three sharpness obstructions (`unary_lang_in_dtime_one_bit_advice`,
`invalid_promise_breaks_direct_sim`, `two_bit_advice_not_contained_in_one_bit`). -/
theorem self_reducible_qbf_and_delayed_diagonalization_bridge :
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
      ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∀ L : Word → Bool, IsUnaryLanguage L →
      InDTIME 1 1 L ∧ ∀ S : SemanticSpec, InSemanticPolyClass S 1 1 L) ∧
    (∀ n α t, 16 ≤ t →
      ¬ rtimeSpec.PromiseAt threeEighthsCoinProg n α t ∧
      ¬ zptimeSpec.PromiseAt threeEighthsCoinProg n α t ∧
      ¬ bptimeSpec.PromiseAt threeEighthsCoinProg n α t ∧
      ¬ matimeSpec.PromiseAt threeEighthsCoinProg n α t ∧
      ¬ npInterCoNPSpec.PromiseAt bothWitnessProg n α t) ∧
    (∀ (S : SemanticSpec) (M : AdvProg) (t : Nat),
      ∃ b₀ b₁ : Bool, InDTIME 1 2 (pairBitLang b₀ b₁) ∧
        ∀ α : Word, α.length = 1 → ¬ DecidesAt S M 1 α t (pairBitLang b₀ b₁)) :=
  ⟨fun run => PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct run,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   fun _ hun => unary_lang_in_dtime_one_bit_advice hun,
   fun n α t ht => invalid_promise_breaks_direct_sim n α t ht,
   fun S M t => two_bit_advice_not_contained_in_one_bit S M t⟩

end SelfReduciblePSPACEBridge

/-!
## 5. Bridge 5 and Grand Unified Atlas (`PNP.GrandBarrierSynthesis`)
-/

section GrandAtlas

/-- **Grand Unconditional Semantic Hierarchies Atlas:** combines the complete five-class
Fortnow–Santhanam–Trevisan (2005) semantic time hierarchy suite, the finite-automata regular-to-
`DTIME(n)/0` bridge, primitive-recursive Peano proof checking, alternating-time `PSPACE` upper
bounds, QBF self-reducibility, and the constructive active-variable SAT equivalence and non-uniform
Shannon `diagonalHardLang ∉ P/poly` lower bound from `PNP.GrandBarrierSynthesis`. -/
theorem semantic_hierarchies_fst05_grand_atlas :
    -- (1) Five-class tight `1 ≤ a < b` hierarchies (`/1`, `/0 vs /1`, `/k`) and direct `/k vs /1`:
    ((∀ a b, 1 ≤ a → a < b →
        (∃ L, InRTIME b 1 L ∧ ¬ InRTIME a 1 L) ∧
        (∃ L, InZPTIME b 1 L ∧ ¬ InZPTIME a 1 L) ∧
        (∃ L, InBPTIME b 1 L ∧ ¬ InBPTIME a 1 L) ∧
        (∃ L, InMATIME b 1 L ∧ ¬ InMATIME a 1 L) ∧
        (∃ L, InNPInterCoNP b 1 L ∧ ¬ InNPInterCoNP a 1 L)) ∧
      (∀ a b, 1 ≤ a → a < b →
        (∃ L, InRTIME b 1 L ∧ ¬ InRTIME a 0 L) ∧
        (∃ L, InZPTIME b 1 L ∧ ¬ InZPTIME a 0 L) ∧
        (∃ L, InBPTIME b 1 L ∧ ¬ InBPTIME a 0 L) ∧
        (∃ L, InMATIME b 1 L ∧ ¬ InMATIME a 0 L) ∧
        (∃ L, InNPInterCoNP b 1 L ∧ ¬ InNPInterCoNP a 0 L)) ∧
      (∀ k a b, 1 ≤ k → 1 ≤ a → a < b →
        (∃ L, InRTIME b k L ∧ ¬ InRTIME a k L) ∧
        (∃ L, InZPTIME b k L ∧ ¬ InZPTIME a k L) ∧
        (∃ L, InBPTIME b k L ∧ ¬ InBPTIME a k L) ∧
        (∃ L, InMATIME b k L ∧ ¬ InMATIME a k L) ∧
        (∃ L, InNPInterCoNP b k L ∧ ¬ InNPInterCoNP a k L)) ∧
      (∀ k a b, 1 ≤ a → treeTargetExp k a ≤ b →
        (∃ L, InRTIME b 1 L ∧ ¬ InRTIME a k L) ∧
        (∃ L, InZPTIME b 1 L ∧ ¬ InZPTIME a k L) ∧
        (∃ L, InBPTIME b 1 L ∧ ¬ InBPTIME a k L) ∧
        (∃ L, InMATIME b 1 L ∧ ¬ InMATIME a k L) ∧
        (∃ L, InNPInterCoNP b 1 L ∧ ¬ InNPInterCoNP a k L))) ∧
    -- (2) Bridge 1 (`PNP.FiniteAutomata`): compiled finite-list DFAs in `DTIME(n)/0`:
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      InDTIME 1 0 (PNP.FiniteAutomata.decideWord words)) ∧
    -- (3) Bridge 2 (`PNP.ComputablePeanoProof`): primitive-recursive Peano proof relation:
    PrimrecRel (Proof (V := Nat) Peano) ∧
    -- (4) Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`): `Σ_k ⊆ APTIME ⊆ PSPACE`:
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
    -- (5) Bridge 4 (`PNP.SelfReduciblePSPACE`): no uniform QBF-collapsing oracle solver:
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    -- (6) Bridge 5 (`PNP.GrandBarrierSynthesis` constructive core):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨fst05_rtime_zptime_bptime_matime_npconp_hierarchies,
   fun words =>
     ⟨(finiteAutomata_decideWord_in_dtime_zero words).1,
      (finiteAutomata_decideWord_in_dtime_zero words).2.1⟩,
   PNP.ComputablePeanoProof.primrecRel_proof_peano,
   fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

/-- **Consistency-Conditional Four-Barrier Companion (`[Entailment.Consistent Peano]`):** pairs the
five-class Fortnow–Santhanam–Trevisan (2005) semantic hierarchies with the four-barrier and
escape-route synthesis from `PNP.GrandBarrierSynthesis` (relativization vs. non-extensionality,
natural proofs vs. anti-largeness, indirect-diagonalization tradeoffs, and meta-complexity
polarity). -/
theorem semantic_hierarchies_fst05_with_four_barriers [Entailment.Consistent Peano] :
    (∀ a b, 1 ≤ a → a < b →
      (∃ L, InRTIME b 1 L ∧ ¬ InRTIME a 1 L) ∧
      (∃ L, InZPTIME b 1 L ∧ ¬ InZPTIME a 1 L) ∧
      (∃ L, InBPTIME b 1 L ∧ ¬ InBPTIME a 1 L) ∧
      (∃ L, InMATIME b 1 L ∧ ¬ InMATIME a 1 L) ∧
      (∃ L, InNPInterCoNP b 1 L ∧ ¬ InNPInterCoNP a 1 L)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
      PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
        (PNP.ConstructiveKarpLipton.firstHardTable n S)) := by
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fst05_rtime_zptime_bptime_matime_npconp_hierarchies.1,
    ⟨hfb.1.1.1, hfb.1.1.2.2.2.2.2.2⟩,
    hfb.2.1.1,
    hfb.2.2.2.2.2.1⟩

end GrandAtlas

end PNP.SemanticHierarchiesFST05Atlas
