/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.IM89SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Unified Immerman–Mahaney (1989) Atlas & Live `PNP` Bridges

Unites the complete formalization of Neil Immerman & Stephen R. Mahaney (1989),
*"Relativizing relativized computations"*, *Theoretical Computer Science* **68**(3):267–276,
Nov 1989 (`doi:10.1016/0304-3975(89)90164-3`) with five live public `PNP` modules:

1. **`PNP.ConstructiveKarpLipton` (`im89_bridge_constructive_karp_lipton`):**
   Connects the Immerman–Mahaney barrier (`NP^A ⊆ P^{A ⊕ S}`, `Σ_2^{P,A} = Π_2^{P,A}`,
   `PH^A = Σ_2^{P,A}`, yet `P^A ≠ NP^A`, refuting relativizing upgrades of Karp–Lipton to
   `P = NP`) with `inPPoly_satWord_imp_pi2_iff_sigma2` and `diagonalHardLang_not_inPPoly`.
2. **`PNP.SelfReduciblePSPACE` (`im89_bridge_self_reducible_pspace`):**
   Connects `NP^A ⊆ P^{A ⊕ S} ∧ P^A ≠ NP^A` and the forced relativized `Σ_2^{P,A} = Π_2^{P,A}`
   collapse with `QBF` local Bellman self-reducibility (`passesQBFLocalTests_iff_correct`) and
   non-uniformity of `QBF`-collapsing oracles (`bstarQBF_collapsing`,
   `no_uniform_qbf_collapsing_solver`).
3. **`PNP.FiniteAutomata` (`im89_bridge_finite_automata`):**
   Compiles every finite-state `DFA Bool Q` into a concrete clocked `OracleWordProg` making zero
   oracle queries (`regular_inPRel`), placing every regular language (including every finite list
   recognizer `decideWord ws` and every finite diagonal language `FiniteDiagonal.language run p`)
   unconditionally inside `InPRel A` for every oracle `A`, in sharp contrast with
   `im89WitnessLang ∈ NP^{im89OracleA} \ P^{im89OracleA}`.
4. **`PNP.CKSAPTimeEqPSPACETheorem` (`im89_bridge_cks_aptime_pspace`):**
   Situates two-stage oracle composition (`im89_relativize_relativized_transfer`) and non-sparse
   oracle triviality (`im89_nonsparse_oracle_trivial`) alongside Chandra–Kozen–Stockmeyer's
   `APTIME = PSPACE` simulations and `Σ_k ⊆ APTIME ⊆ PSPACE` (`sigma_in_dspace`).
5. **`PNP.GrandBarrierSynthesis` (`im89_bridge_grand_barrier_synthesis`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge
   and the unified atlas, uniting the Immerman–Mahaney sparse-advice relativization barrier and
   relativized Mahaney sharpness contrast with the constructive active-variable SAT equivalence,
   Shannon non-uniform circuit lower bound, and `four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.IM89

open PNP.OracleCircuit (Word)
open PNP.OracleComplexityClasses (pairWord unpairWord pairWord_length unpairWord_pairWord)

/-! ## Bridge 1: `PNP.ConstructiveKarpLipton` -/

/-- **Bridge 1 (`im89_bridge_constructive_karp_lipton`):**
Connects Immerman–Mahaney's relativization barrier against upgrading Karp–Lipton to `P = NP`
and the simultaneous `(NP^A ⊆ P^{A ⊕ S}, Σ_2^{P,A} = Π_2^{P,A}, PH^A = Σ_2^{P,A}, P^A ≠ NP^A)`
oracle world with `PNP.ConstructiveKarpLipton`'s constructive `InPPoly satWord ⇒ Π₂ ↔ Σ₂`
collapse and Shannon non-uniform circuit lower bound (`¬ InPPoly diagonalHardLang`). -/
theorem im89_bridge_constructive_karp_lipton :
    (¬ (∀ O : Oracle, (∀ L : Lang, InNPRel O L → InPPolyRel O L) →
        (∀ L : Lang, InNPRel O L → InPRel O L))) ∧
    (∃ (A S : Oracle),
      IsTally S ∧ IsSparse S ∧ (∀ n : Nat, censusAt S n ≤ 1) ∧
      (∀ L : Lang, InNPRel A L → InPRel (joinOracle A S) L) ∧
      (∀ L : Lang, InSigma2Rel A L ↔ InPi2Rel A L) ∧
      (∀ L : Lang, InPHRel A L → InSigma2Rel A L) ∧
      ¬ (∀ L : Lang, InNPRel A L → InPRel A L)) ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : PNP.SATCertificate.Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨im89_relativized_kl_cannot_collapse_to_p.1,
   im89_ph_sparse_witness_oracle_separation,
   PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩

/-! ## Bridge 2: `PNP.SelfReduciblePSPACE` -/

/-- **Bridge 2 (`im89_bridge_self_reducible_pspace`):**
Unites Immerman–Mahaney's sparse-advice `NP^A ⊆ P^{A ⊕ S} ∧ P^A ≠ NP^A` separation and the
forced relativized `Σ_2^{P,A} = Π_2^{P,A}` collapse with `PNP.SelfReduciblePSPACE`'s `QBF`
local Bellman self-reducibility characterization and unconditional non-uniformity of
`QBF`-collapsing oracles (`bstarQBF`). -/
theorem im89_bridge_self_reducible_pspace :
    (∃ (A S : Oracle),
      IsTally S ∧ IsSparse S ∧ (∀ n : Nat, censusAt S n ≤ 1) ∧
      (∀ L : Lang, InNPRel A L → InPRel (joinOracle A S) L) ∧
      (∀ L : Lang, InNPRel A L → InPPolyRel A L) ∧
      (∃ Q : Lang, InNPRel A Q ∧ ¬ InPRel A Q) ∧
      ¬ (∀ L : Lang, InNPRel A L → InPRel A L)) ∧
    (∀ (A S : Oracle), IsSparse S →
      (∀ L : Lang, InNPRel A L → InPRel (joinOracle A S) L) →
      (∀ L : Lang, InSigma2Rel A L ↔ InPi2Rel A L) ∧
      (∀ L : Lang, InPHRel A L → InSigma2Rel A L)) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : PNP.SATCertificate.Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : PNP.SATCertificate.Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨im89_np_in_p_sparse_yet_p_neq_np,
   fun _ _ hS hNP => im89_rel_karp_lipton_forced hS hNP,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Bridge 3: `PNP.FiniteAutomata` -/

/-- Finite table-lookup `OracleWordProg` returning `f i` on input `unary1 i` for `i < k`. -/
def dfaLookupProg (f : Nat → Word) (dflt : Word) : Nat → OracleWordProg
  | 0 => .const dflt
  | k + 1 =>
      .ifBit (.binOp .eqWord (.var 0) (.const (unary1 k)))
        (.const (f k))
        (dfaLookupProg f dflt k)

private theorem runsIn_dfaLookupProg (O : Oracle) (f : Nat → Word) (dflt : Word) :
    ∀ (k i M : Nat), i < k → k ≤ M → (∀ j < k, (f j).length ≤ M) →
      RunsIn O (dfaLookupProg f dflt k) (unary1 i) (f i) ((k + 1) * (5 * M + 10))
  | 0, _, _, hik, _, _ => absurd hik (Nat.not_lt_zero _)
  | k + 1, i, M, hik, hM, hf => by
      have hc := RunsInEnv.binOp .eqWord
        (RunsInEnv.var O 0 [unary1 i]) (RunsInEnv.const O (unary1 k) [unary1 i])
      simp only [List.getD_cons_zero, evalBinOp, unary1_length] at hc
      by_cases heq : i = k
      · subst heq
        have ht := RunsInEnv.const O (f i) [unary1 i]
        have hif := RunsInEnv.ifBit_true (f := dfaLookupProg f dflt i) hc (by simp) ht
        refine RunsIn.mono hif ?_
        have hfi : (f i).length ≤ M := hf i (Nat.lt_succ_self i)
        have hmul : 2 * (5 * M + 10) ≤ (i + 1 + 1) * (5 * M + 10) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · have hne : unary1 i ≠ unary1 k := fun h => by
          have hl := congrArg List.length h
          simp only [unary1_length] at hl
          exact heq hl
        have hrec := runsIn_dfaLookupProg O f dflt k i M (by omega) (by omega)
          (fun j hj => hf j (Nat.lt_succ_of_lt hj))
        have hif := RunsInEnv.ifBit_false (t := .const (f k)) hc (by simp [hne]) hrec
        refine RunsIn.mono hif ?_
        have hstep : (k + 1 + 1) * (5 * M + 10) = (k + 1) * (5 * M + 10) + (5 * M + 10) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega

/-- Concrete query-free `OracleWordProg` executing a finite-state automaton encoded over
states `0..m-1` (as `unary1 q`) with transition tables `stepF`, `stepT` and acceptance table
`accF`. -/
def dfaDeciderProg (m startIdx : Nat) (stepF stepT accF : Nat → Word) : OracleWordProg :=
  .call (dfaLookupProg accF [false] m)
    (.unOp .pairFst
      (.iter (.var 0) (.binOp .pair (.const (unary1 startIdx)) (.var 0))
        (.letIn (.unOp .pairFst (.var 0))
          (.letIn (.unOp .pairSnd (.var 1))
            (.binOp .pair
              (.ifBit (.unOp .headBit (.var 0))
                (.call (dfaLookupProg stepT [] m) (.var 1))
                (.call (dfaLookupProg stepF [] m) (.var 1)))
              (.unOp .tail (.var 0)))))))

/-- Every regular language over `Bool` (`Language.IsRegular`) is decided in deterministic
polynomial time relative to **every** oracle `A : Oracle` (`InPRel A`), with zero oracle
queries. -/
theorem regular_inPRel (A : Oracle) (S : Language Bool) (hReg : S.IsRegular) :
    ∃ L : Lang, (∀ x : Word, L x = true ↔ x ∈ S) ∧ InPRel A L := by
  classical
  rcases hReg with ⟨Q, hFin, D, hD⟩
  let m : Nat := Fintype.card Q
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨D.start⟩
  let e : Q ≃ Fin m := Fintype.equivFin Q
  let startIdx : Nat := (e D.start).val
  let stepF : Nat → Word := fun j =>
    if h : j < m then unary1 (e (D.step (e.symm ⟨j, h⟩) false)).val else []
  let stepT : Nat → Word := fun j =>
    if h : j < m then unary1 (e (D.step (e.symm ⟨j, h⟩) true)).val else []
  let accF : Nat → Word := fun j =>
    if h : j < m then [decide (e.symm ⟨j, h⟩ ∈ D.accept)] else [false]
  let L : Lang := fun x => decide (D.eval x ∈ D.accept)
  have hL_iff : ∀ x : Word, L x = true ↔ x ∈ S := fun x => by
    rw [← hD]
    change decide (D.eval x ∈ D.accept) = true ↔ x ∈ D.accepts
    rw [decide_eq_true_eq, DFA.mem_accepts]
  refine ⟨L, hL_iff, dfaDeciderProg m startIdx stepF stepT accF,
    ⟨(m + 2) * (10 * m + 50) + 100, 2⟩, fun x => ?_⟩
  let stateAt : Nat → Q := fun j => D.evalFrom D.start (x.take j)
  let seq : Nat → Word := fun j => pairWord (unary1 (e (stateAt j)).val) (x.drop j)
  have hstepF_len : ∀ j < m, (stepF j).length ≤ m := fun j hj => by
    simp only [stepF, hj, ↓reduceDIte, unary1_length]; exact Nat.le_of_lt (e _).isLt
  have hstepT_len : ∀ j < m, (stepT j).length ≤ m := fun j hj => by
    simp only [stepT, hj, ↓reduceDIte, unary1_length]; exact Nat.le_of_lt (e _).isLt
  have haccF_len : ∀ j < m, (accF j).length ≤ m := fun j hj => by
    simp only [accF, hj, ↓reduceDIte, List.length_singleton]; omega
  have hcnt := RunsInEnv.var A 0 [x]
  simp only [List.getD_cons_zero] at hcnt
  have hinit := RunsInEnv.binOp .pair (RunsInEnv.const A (unary1 startIdx) [x])
    (RunsInEnv.var A 0 [x])
  simp only [List.getD_cons_zero, evalBinOp] at hinit
  have hinit_eq : pairWord (unary1 startIdx) x = seq 0 := by
    simp [seq, stateAt, startIdx, DFA.evalFrom]
  rw [hinit_eq] at hinit
  have hstep : ∀ idx < x.length,
      RunsInEnv A
        (.letIn (.unOp .pairFst (.var 0))
          (.letIn (.unOp .pairSnd (.var 1))
            (.binOp .pair
              (.ifBit (.unOp .headBit (.var 0))
                (.call (dfaLookupProg stepT [] m) (.var 1))
                (.call (dfaLookupProg stepF [] m) (.var 1)))
              (.unOp .tail (.var 0)))))
        (seq idx :: unary1 idx :: [x]) (seq (idx + 1))
        ((m + 1) * (5 * m + 10) + 16 * m + 16 * x.length + 40) := by
    intro idx hidx
    set q := stateAt idx
    set qi := (e q).val
    have hqi : qi < m := (e q).isLt
    set rem := x.drop idx
    have hrem_cons : rem = x[idx] :: x.drop (idx + 1) := List.drop_eq_getElem_cons hidx
    have hrem_len : rem.length ≤ x.length := by simp [rem]
    have hseq_len : (seq idx).length = 2 * qi + rem.length + 1 := by
      simp [seq, q, qi, rem, pairWord_length, unary1_length]
    set e0 : List Word := [seq idx, unary1 idx, x]
    have h1 := RunsInEnv.unOp .pairFst (RunsInEnv.var A 0 e0)
    simp only [e0, seq, List.getD_cons_zero, evalUnOp, unpairWord_pairWord,
      Option.map_some, Option.getD_some] at h1
    set e1 : List Word := unary1 qi :: e0
    have h2 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 1 e1)
    simp only [e1, e0, seq, q, qi, List.getD_cons_succ, List.getD_cons_zero, evalUnOp,
      unpairWord_pairWord, Option.map_some, Option.getD_some] at h2
    set e2 : List Word := rem :: e1
    have hhd := RunsInEnv.unOp .headBit (RunsInEnv.var A 0 e2)
    simp only [e2, List.getD_cons_zero, evalUnOp] at hhd
    have hhd_val : rem.headD false = x[idx] := by rw [hrem_cons]; rfl
    have htl := RunsInEnv.unOp .tail (RunsInEnv.var A 0 e2)
    simp only [e2, List.getD_cons_zero, evalUnOp] at htl
    have htl_val : rem.tail = x.drop (idx + 1) := by rw [hrem_cons]; rfl
    have hnext_q : stateAt (idx + 1) = D.step q x[idx] := by
      simp only [stateAt, q, List.take_add_one, List.getElem?_eq_getElem hidx,
        Option.toList_some, DFA.evalFrom_of_append, DFA.evalFrom_singleton]
    have hvar1 := RunsInEnv.var A 1 e2
    simp only [e2, e1, List.getD_cons_succ, List.getD_cons_zero] at hvar1
    have hfin_eq : (⟨qi, hqi⟩ : Fin m) = e q := Fin.ext rfl
    have hbranch : RunsInEnv A
        (.ifBit (.unOp .headBit (.var 0))
          (.call (dfaLookupProg stepT [] m) (.var 1))
          (.call (dfaLookupProg stepF [] m) (.var 1)))
        e2 (unary1 (e (stateAt (idx + 1))).val)
        ((m + 1) * (5 * m + 10) + 2 * rem.length + qi + 6) := by
      cases hb : x[idx] with
      | true =>
        have hlk := runsIn_dfaLookupProg A stepT [] m qi m hqi (le_refl m) hstepT_len
        have hval : stepT qi = unary1 (e (stateAt (idx + 1))).val := by
          simp only [stepT, hqi, ↓reduceDIte, hfin_eq, Equiv.symm_apply_apply, hnext_q, hb]
        rw [hval] at hlk
        have hcall := RunsInEnv.call hvar1 hlk
        have hif := RunsInEnv.ifBit_true
          (f := .call (dfaLookupProg stepF [] m) (.var 1)) hhd
          (by rw [List.headD_cons, hhd_val, hb]) hcall
        refine RunsInEnv.mono hif ?_; simp only [unary1_length]; omega
      | false =>
        have hlk := runsIn_dfaLookupProg A stepF [] m qi m hqi (le_refl m) hstepF_len
        have hval : stepF qi = unary1 (e (stateAt (idx + 1))).val := by
          simp only [stepF, hqi, ↓reduceDIte, hfin_eq, Equiv.symm_apply_apply, hnext_q, hb]
        rw [hval] at hlk
        have hcall := RunsInEnv.call hvar1 hlk
        have hif := RunsInEnv.ifBit_false
          (t := .call (dfaLookupProg stepT [] m) (.var 1)) hhd
          (by rw [List.headD_cons, hhd_val, hb]) hcall
        refine RunsInEnv.mono hif ?_; simp only [unary1_length]; omega
    have hpr := RunsInEnv.binOp .pair hbranch htl
    simp only [evalBinOp, htl_val] at hpr
    have hpr_eq : pairWord (unary1 (e (stateAt (idx + 1))).val) (x.drop (idx + 1)) =
        seq (idx + 1) := rfl
    rw [hpr_eq] at hpr
    refine RunsInEnv.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hpr)) ?_
    have hq1_lt : (e (stateAt (idx + 1))).val < m := (e _).isLt
    have hdrop1 : (x.drop (idx + 1)).length ≤ x.length := by simp
    dsimp only [seq, q, qi, rem] at hseq_len hrem_len ⊢
    simp only [unary1_length] at *
    omega
  have hiter := RunsInEnv.iter seq hcnt hinit hstep
  have hfst := RunsInEnv.unOp .pairFst hiter
  have hfin_q : stateAt x.length = D.eval x := by simp [stateAt, DFA.eval]
  have hfst_val : evalUnOp .pairFst (seq x.length) = unary1 (e (D.eval x)).val := by
    simp [seq, hfin_q, evalUnOp]
  rw [hfst_val] at hfst
  have hacc := runsIn_dfaLookupProg A accF [false] m (e (D.eval x)).val m (e _).isLt
    (le_refl m) haccF_len
  have hacc_val : accF (e (D.eval x)).val = [L x] := by
    simp [accF, (e _).isLt, L]
  rw [hacc_val] at hacc
  refine RunsIn.mono (RunsInEnv.call hfst hacc) ?_
  have hseq_fin : (seq x.length).length ≤ 2 * m + 1 := by
    simp only [seq, pairWord_length, unary1_length, List.length_drop, Nat.sub_self, Nat.add_zero]
    have := (e (stateAt x.length)).isLt; omega
  have hstart_le : startIdx ≤ m := Nat.le_of_lt (e D.start).isLt
  have hsq : x.length + 1 ≤ (x.length + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_self _
  have h1sq : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
  set C0 := (m + 1) * (5 * m + 10) + 16 * m + 60
  have hC0_ge : 16 ≤ C0 := by omega
  have hmul1 : x.length * ((m + 1) * (5 * m + 10) + 16 * m + 16 * x.length + 40 + 1) ≤
      C0 * (x.length + 1) ^ 2 := by
    have hA : (m + 1) * (5 * m + 10) + 16 * m + 16 * x.length + 40 + 1 ≤ C0 * (x.length + 1) := by
      have h1 : C0 * (x.length + 1) = C0 * x.length + C0 := by ring
      have h2 : 16 * x.length ≤ C0 * x.length := Nat.mul_le_mul_right _ hC0_ge
      omega
    calc x.length * ((m + 1) * (5 * m + 10) + 16 * m + 16 * x.length + 40 + 1)
        ≤ (x.length + 1) * (C0 * (x.length + 1)) := Nat.mul_le_mul (Nat.le_succ _) hA
      _ = C0 * (x.length + 1) ^ 2 := by ring
  set C1 := (m + 1) * (5 * m + 10) + 4 * m + 20
  have hrest : x.length + 1 + (startIdx + 1 + (x.length + 1) + startIdx + x.length + 1) + 1 +
      (seq x.length).length + 1 + (m + 1) * (5 * m + 10) + 1 ≤ C1 * (x.length + 1) ^ 2 := by
    have hlin : x.length + 1 + (startIdx + 1 + (x.length + 1) + startIdx + x.length + 1) + 1 +
        (seq x.length).length + 1 + (m + 1) * (5 * m + 10) + 1 ≤
        3 * (x.length + 1) + ((m + 1) * (5 * m + 10) + 4 * m + 10) := by omega
    have h3 : 3 * (x.length + 1) ≤ 3 * (x.length + 1) ^ 2 := Nat.mul_le_mul_left 3 hsq
    have h4 : (m + 1) * (5 * m + 10) + 4 * m + 10 ≤
        ((m + 1) * (5 * m + 10) + 4 * m + 10) * (x.length + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ h1sq
    have h5 : 3 * (x.length + 1) ^ 2 +
        ((m + 1) * (5 * m + 10) + 4 * m + 10) * (x.length + 1) ^ 2 ≤ C1 * (x.length + 1) ^ 2 := by
      have : (3 + ((m + 1) * (5 * m + 10) + 4 * m + 10)) * (x.length + 1) ^ 2 ≤
          C1 * (x.length + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      linarith
    omega
  have hCsum : C0 + C1 ≤ (m + 2) * (10 * m + 50) + 100 := by
    dsimp only [C0, C1]; nlinarith
  have hB : (⟨(m + 2) * (10 * m + 50) + 100, 2⟩ : PolyBound).eval x.length =
      ((m + 2) * (10 * m + 50) + 100) * (x.length + 1) ^ 2 := rfl
  have htot_mul : C0 * (x.length + 1) ^ 2 + C1 * (x.length + 1) ^ 2 ≤
      ((m + 2) * (10 * m + 50) + 100) * (x.length + 1) ^ 2 := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hCsum
  rw [hB]; simp only [unary1_length] at *; omega

/-- Every finite word list recognizer `PNP.FiniteAutomata.decideWord ws` lies in `InPRel A`
for every oracle `A`. -/
theorem finiteAutomata_decideWord_inPRel (A : Oracle) (ws : List Word) :
    InPRel A (PNP.FiniteAutomata.decideWord ws) := by
  obtain ⟨L, hL_iff, hLP⟩ := regular_inPRel A {w : Word | w ∈ ws}
    (PNP.FiniteAutomata.list_language_regular ws)
  have heq : L = PNP.FiniteAutomata.decideWord ws := by
    funext x
    apply Bool.eq_iff_iff.mpr
    exact (hL_iff x).trans (PNP.FiniteAutomata.decideWord_iff ws x).symm
  rwa [← heq]

/-- **Bridge 3 (`im89_bridge_finite_automata`):**
Places every regular language (`regular_inPRel`), every finite list recognizer
`PNP.FiniteAutomata.decideWord ws` (which is additionally `1`-sparse tally when `ws` consists
of unary words), and every finite diagonal language (`PNP.FiniteDiagonal.language run p`)
unconditionally inside `InPRel A` for every oracle `A : Oracle`, contrasting with
`im89WitnessLang ∈ NP^{im89OracleA} \ P^{im89OracleA}`. -/
theorem im89_bridge_finite_automata :
    (∀ (A : Oracle) (S : Language Bool), S.IsRegular →
      ∃ L : Lang, (∀ x : Word, L x = true ↔ x ∈ S) ∧ InPRel A L) ∧
    (∀ (A : Oracle) (ws : List Word),
      Language.IsRegular {w : Word | w ∈ ws} ∧
      InPRel A (PNP.FiniteAutomata.decideWord ws) ∧
      ((∀ w ∈ ws, w.all (· == true) = true) →
        IsTally (PNP.FiniteAutomata.decideWord ws) ∧
        IsSparse (PNP.FiniteAutomata.decideWord ws))) ∧
    (∀ (A : Oracle) (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular {w : Word | PNP.FiniteDiagonal.language run p w = true} ∧
      InPRel A (PNP.FiniteDiagonal.language run p)) ∧
    (InNPRel im89OracleA im89WitnessLang ∧ ¬ InPRel im89OracleA im89WitnessLang) := by
  refine ⟨regular_inPRel, fun A ws => ?_, fun A run p => ?_,
    ⟨im89WitnessLang_in_np, im89WitnessLang_not_in_p⟩⟩
  · refine ⟨PNP.FiniteAutomata.list_language_regular ws,
      finiteAutomata_decideWord_inPRel A ws, fun hun => ?_⟩
    have hT : IsTally (PNP.FiniteAutomata.decideWord ws) := fun x hx =>
      hun x ((PNP.FiniteAutomata.decideWord_iff ws x).mp hx)
    exact ⟨hT, isTally_to_isSparse hT⟩
  · have hReg := PNP.FiniteAutomata.diagonal_language_regular run p
    obtain ⟨L, hL_iff, hLP⟩ := regular_inPRel A _ hReg
    have heq : L = PNP.FiniteDiagonal.language run p := by
      funext x
      apply Bool.eq_iff_iff.mpr
      exact hL_iff x
    exact ⟨hReg, heq ▸ hLP⟩

/-! ## Bridge 4: `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- **Bridge 4 (`im89_bridge_cks_aptime_pspace`):**
Connects Immerman–Mahaney's two-stage oracle composition engine
(`im89_relativize_relativized_transfer`) and non-sparse oracle triviality
(`im89_nonsparse_oracle_trivial`) with Chandra–Kozen–Stockmeyer's `APTIME = PSPACE` two-way
simulations and `Σ_k ⊆ APTIME ⊆ PSPACE` (`sigma_in_dspace`). -/
theorem im89_bridge_cks_aptime_pspace :
    (∀ A : Oracle,
      (∀ (S : Oracle) (p : TwoOracleWordProg) (x v : Word) (t : Nat),
        TwoRunsIn A S p x v t → RunsIn (joinOracle A S) (compileTwoToJoin p) x v (t * 6)) ∧
      (∀ (O' L : Oracle), InPRel A O' → InPRel O' L → InPRel A L) ∧
      (∀ L : Lang,
        (InPPolyRel A L ↔ ∃ S : Oracle, IsSparse S ∧ InPRel (joinOracle A S) L) ∧
        (InPPolyRel A L ↔ ∃ T : Oracle, IsTally T ∧ InPRel (joinOracle A T) L))) ∧
    (∀ (A : Oracle) (L : Lang), InNPRel A L → InPRel (joinOracle A (satOracleRel A)) L) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ),
          ∀ x : List Bool,
            PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] =
              L x ∧
            ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
                (x.length ^ k + k) [] t' q →
              q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
                ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                  d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) :=
  ⟨im89_relativize_relativized_transfer,
   im89_nonsparse_oracle_trivial,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
   PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` (Peano Consistency Isolated Here) -/

/-- **Bridge 5 (`im89_bridge_grand_barrier_synthesis`):**
Unites the Immerman–Mahaney two-stage `A ⊕ S` sparse-advice relativization barrier
(`NP^A ⊆ P^{A ⊕ S}`, `Σ_2^{P,A} = Π_2^{P,A}`, `PH^A = Σ_2^{P,A}`, `P^A ≠ NP^A`) and relativized
Mahaney sharpness contrast with the constructive active-variable SAT equivalence, Shannon
non-uniform circuit lower bound, and `four_barrier_and_escape_route_synthesis` from
`PNP.GrandBarrierSynthesis`. The Peano consistency assumption is strictly isolated to this
bridge and the unified atlas below. -/
theorem im89_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∃ (A S : Oracle),
      IsTally S ∧ IsSparse S ∧ (∀ n : Nat, censusAt S n ≤ 1) ∧
      (∀ L : Lang, InNPRel A L → InPRel (joinOracle A S) L) ∧
      (∀ L : Lang, InSigma2Rel A L ↔ InPi2Rel A L) ∧
      (∀ L : Lang, InPHRel A L → InSigma2Rel A L) ∧
      ¬ (∀ L : Lang, InNPRel A L → InPRel A L)) ∧
    (¬ (∀ O : Oracle, (∀ L : Lang, InNPRel O L → InPPolyRel O L) →
        (∀ L : Lang, InNPRel O L → InPRel O L))) ∧
    (∀ (A S : Oracle), IsSparse S →
      (∀ L : Lang, InNPRel A L → PolyManyOneRedRel A L S) →
      ∀ L : Lang, InNPRel A L → InPRel A L) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : PNP.SATCertificate.Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.SATCertificate.Word) (m T : Nat) (w : PNP.SATCertificate.Word), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.SATCertificate.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨im89_ph_sparse_witness_oracle_separation,
    im89_relativized_kl_cannot_collapse_to_p.1,
    fun _ _ hS hR => im89_self_contained_many_one_collapses hS hR,
    hcf.1,
    hcf.2.1,
    hfb.1,
    hfb.2.1⟩

/-! ## Unified Immerman–Mahaney (1989) Atlas Theorem -/

/-- **Unified Atlas (`relativizing_relativized_immerman_mahaney89_atlas`):**
Top-level theorem bundling the complete Immerman–Mahaney (1989) master theorem (two-stage
`A ⊕ S` sparse-advice transfer, `NP^A ⊆ P^{A ⊕ S} ∧ P^A ≠ NP^A`, relativization barrier against
upgrading Karp–Lipton to `P = NP`, tight `Σ_2^{P,A} = Π_2^{P,A}` / `PH^A = Σ_2^{P,A}` collapse,
relativized Mahaney sharpness contrast, forced Karp–Lipton collapse, non-sparse triviality, and
executable `decide` witnesses) together with all five live `PNP` bridges. -/
theorem relativizing_relativized_immerman_mahaney89_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (A : Oracle) (L : Lang),
      (∃ S : Oracle, IsSparse S ∧ InPRel (joinOracle A S) L) ↔ InPPolyRel A L) ∧
    (∃ (A S : Oracle),
      IsTally S ∧ IsSparse S ∧ (∀ n : Nat, censusAt S n ≤ 1) ∧
      (∀ L : Lang, InNPRel A L → InPRel (joinOracle A S) L) ∧
      (∀ L : Lang, InNPRel A L → InPPolyRel A L) ∧
      (∃ Q : Lang, InNPRel A Q ∧ ¬ InPRel A Q) ∧
      ¬ (∀ L : Lang, InNPRel A L → InPRel A L)) ∧
    (¬ (∀ O : Oracle, (∀ L : Lang, InNPRel O L → InPPolyRel O L) →
        (∀ L : Lang, InNPRel O L → InPRel O L))) ∧
    (∃ (A S : Oracle),
      IsTally S ∧ IsSparse S ∧ (∀ n : Nat, censusAt S n ≤ 1) ∧
      (∀ L : Lang, InNPRel A L → InPRel (joinOracle A S) L) ∧
      (∀ L : Lang, InSigma2Rel A L ↔ InPi2Rel A L) ∧
      (∀ L : Lang, InPHRel A L → InSigma2Rel A L) ∧
      ¬ (∀ L : Lang, InNPRel A L → InPRel A L)) ∧
    (∀ (A S : Oracle), IsSparse S →
      (∀ L : Lang, InNPRel A L → PolyManyOneRedRel A L S) →
      ∀ L : Lang, InNPRel A L → InPRel A L) ∧
    (∀ S : Oracle, IsSparse S →
      ¬ (∀ L : Lang, InNPRel im89OracleA L → PolyManyOneRedRel im89OracleA L S)) ∧
    (∀ (A S : Oracle), IsSparse S →
      (∀ L : Lang, InNPRel A L → InPRel (joinOracle A S) L) →
      (∀ L : Lang, InSigma2Rel A L ↔ InPi2Rel A L) ∧
      (∀ L : Lang, InPHRel A L → InSigma2Rel A L)) ∧
    (∀ (A : Oracle) (L : Lang), InNPRel A L → InPRel (joinOracle A (satOracleRel A)) L) ∧
    (∀ (A : Oracle) (S : Language Bool), S.IsRegular →
      ∃ L : Lang, (∀ x : Word, L x = true ↔ x ∈ S) ∧ InPRel A L) ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : PNP.SATCertificate.Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) := by
  have hm := im89_master_theorem
  have hb1 := im89_bridge_constructive_karp_lipton
  have hb2 := im89_bridge_self_reducible_pspace
  have hb3 := im89_bridge_finite_automata
  have hb4 := im89_bridge_cks_aptime_pspace
  have hb5 := im89_bridge_grand_barrier_synthesis
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hb3.1, hb1.2.2.1, hb2.2.2.2.1,
    hb4.2.2.2, hb1.2.2.2, hb5.2.2.2.2.2.1.1.2.2.2.2.2.2⟩

end PNP.IM89
