/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BST93ClassCollapseEquivalencesTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Relative Power of Logspace and Polynomial-Time Reductions: Atlas and Bridges (BST 1993)

This atlas module unifies the complete mechanization of Harry Buhrman, Edith Spaan, and Leen
Torenvliet, *"The Relative Power of Logspace and Polynomial Time Reductions"*,
*Computational Complexity* **3**(3):231–244 (1993), `doi:10.1007/bf01271369` (companion
*STACS '91*, *"Bounded reductions"*, LNCS 480, pp. 410–421, `doi:10.1007/bfb0020816`), and connects
it to five live complexity-theoretic foundations in `PNP`:

1. **Complete Reduction Inclusion Lattice (Section 1):**
   Packages the full class inclusion chain (`InL ⊆ InP ⊆ InNP ⊆ InEXP`) and all proved reduction
   inclusions (`≤_m^L ⊆ ≤_{1-tt}^L ⊆ ≤_{tt}^L ⊆ ≤_{tt}^p ⊆ ≤_T^p`, `≤_m^L ⊆ ≤_m^p ⊆ ≤_{tt}^p`,
   `≤_m^L ⊆ ≤_T^{LL-L}`, and `≤_T^{RST-L} ⊆ ≤_T^{LL-L} ⊆ ≤_{tt}^p`).
2. **Five Public `PNP` Bridges (Section 2):**
   - **Bridge 1 (`PNP.FiniteAutomata` — Substantive `REG ⊆ L` Compilation):** Constructs an
     explicit computable query-free deterministic logspace machine `dfaToLogMachine` (`R = 4`,
     `d = 1`, `b = 2`) simulating any finite-state automaton over `Fin k`, proving `REG ⊆ InL`
     (`regular_language_inL`, `dfa_accepts_inL`) and directly establishing `InL` membership for
     the compiled finite-word decider `PNP.FiniteAutomata.decideWord` (`compile_words_inL`) and
     the finite diagonal language `PNP.FiniteDiagonal.language` (`diagonal_language_inL`).
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof checking
     (`checkProofPeanoNat_primrec`, `primrecPred_proof_peano`) with the exact `L = P` collapse
     equivalence (`bst93_L_eq_P_iff_manyOne_coincide`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs the alternating logspace/polynomial-space
     characterizations `ALOGSPACE = P` (`alogspace_p_simulations`) and `APSPACE = EXPTIME`
     (`apspace_exptime_simulations`) with our `L = P` equivalence and `EXP` completeness separation.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs the impossibility of a uniform collapsing QBF
     oracle solver (`no_uniform_qbf_collapsing_solver`) with the Ladner–Lynch collapse
     `≤_T^{LL-L} ⊆ ≤_{tt}^p` and depth-`k` adaptive pointer-chasing tightness.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Provides both an unconditional bridge to the
     active-variable SAT equivalence and Shannon non-uniform circuit lower bound, and a separate
     synthesis bridge (`bst93_grand_barrier_synthesis_bridge`) isolating the Peano consistency
     hypothesis `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` solely to that
     four-barrier bridge theorem.
3. **Unified Flagship Atlas (Section 3):**
   Exports `bst93_logspace_vs_poly_reductions_atlas` combining all four BST 1993 flagship theorems,
   the `L = P = NP` collapse equivalences, both sharpness results, both kernel-verified `decide`
   witnesses, and the unconditional `PNP` bridges without assuming Peano consistency.
-/

set_option autoImplicit false

namespace PNP.BST93

open PNP.OracleCircuit (Word)
open PNP.BST93

/-! ## Section 1: Complete Logspace and Polynomial-Time Reduction Inclusion Lattice -/

/-- **Complete BST 1993 Class and Reduction Inclusion Lattice:**
Packages the class chain `InL ⊆ InP ⊆ InNP ⊆ InEXP` together with every reduction inclusion
established across the BST 1993 mechanization:
- `≤_m^L ⊆ ≤_{1-tt}^L ⊆ ≤_{tt}^L ⊆ ≤_{tt}^p ⊆ ≤_T^p`;
- `≤_m^L ⊆ ≤_m^p ⊆ ≤_{tt}^p`;
- `≤_m^L ⊆ ≤_T^{LL-L}`;
- `≤_T^{RST-L} ⊆ ≤_T^{LL-L} ⊆ ≤_{tt}^p`. -/
theorem bst93_reduction_inclusion_lattice :
    (∀ L : Word → Bool, InL L → InP L) ∧
    (∀ L : Word → Bool, InP L → InNP L) ∧
    (∀ L : Word → Bool, InP L → InEXP L) ∧
    (∀ A B : Word → Bool, RedManyOneL A B → RedBttL 1 A B) ∧
    (∀ k : Nat, ∀ A B : Word → Bool, RedBttL k A B → RedTTL A B) ∧
    (∀ A B : Word → Bool, RedTTL A B → RedTTP A B) ∧
    (∀ A B : Word → Bool, RedManyOneL A B → RedManyOneP A B) ∧
    (∀ A B : Word → Bool, RedManyOneP A B → RedTTP A B) ∧
    (∀ A B : Word → Bool, RedTTP A B → RedTuringP A B) ∧
    (∀ A B : Word → Bool, RedManyOneL A B → RedTuringLLL A B) ∧
    (∀ A B : Word → Bool, RedTuringRSTL A B → RedTuringLLL A B) ∧
    (∀ A B : Word → Bool, RedTuringLLL A B → RedTTP A B) :=
  ⟨fun _ h => inL_to_inP h,
   fun _ h => inP_to_inNP h,
   fun _ h => inP_to_inEXP h,
   fun _ _ h => redManyOneL_to_redBttL_one h,
   fun _ _ _ h => redBttL_to_redTTL h,
   fun _ _ h => redTTL_to_redTTP h,
   fun _ _ h => redManyOneL_to_redManyOneP h,
   fun _ _ h => redManyOneP_to_redTTP h,
   fun _ _ h => redTTP_to_redTuringP h,
   fun _ _ h => redManyOneL_to_redTuringLLL h,
   fun _ _ h => redTuringRSTL_to_redTuringLLL h,
   fun _ _ h => bst93_ll_logspace_turing_subset_poly_tt h⟩

/-! ## Section 2: Bridges to Live Public `PNP` Modules -/

/-! ### Bridge 1: Substantive `REG ⊆ L` Compilation for `PNP.FiniteAutomata` -/

/-- Structured control-state type for `dfaToLogMachine`: 5 startup/halting states plus 4 simulation
micro-phases per DFA state in `Fin k`. -/
private abbrev DFAState (k : Nat) := Fin 5 ⊕ (Fin 4 × Fin k)

/-- Explicit computable equivalence `DFAState k ≃ Fin (5 + 4 * k)`. -/
private def dfaStateEquiv (k : Nat) : DFAState k ≃ Fin (5 + 4 * k) :=
  (Equiv.sumCongr (Equiv.refl (Fin 5)) (prodFinEquiv 4 k)).trans (sumFinEquiv 5 (4 * k))

/-- Transition table of the 4-register deterministic logspace machine simulating a `Fin k`-state
binary DFA (`r0 = idx`, `r1 = len`, `r2 = bit`, `r3 = 1`). -/
private def dfaLogStep (k : Nat) (step : Fin k → Bool → Fin k) (start : Fin k)
    (acc : Fin k → Bool) : DFAState k → LogInstrS (DFAState k) 4
  | .inl i =>
    let rLen : Fin 4 := ⟨1, by omega⟩
    let rBit : Fin 4 := ⟨2, by omega⟩
    let rOne : Fin 4 := ⟨3, by omega⟩
    match i.val with
    | 0 => .loadLen rLen (.inl ⟨1, by omega⟩)
    | 1 => .loadConst rOne 1 (.inr (⟨0, by omega⟩, start))
    | 2 => .halt rOne
    | 3 => .loadConst rBit 0 (.inl ⟨4, by omega⟩)
    | _ => .halt rBit
  | .inr (ph, q) =>
    let rIdx : Fin 4 := ⟨0, by omega⟩
    let rLen : Fin 4 := ⟨1, by omega⟩
    let rBit : Fin 4 := ⟨2, by omega⟩
    let rOne : Fin 4 := ⟨3, by omega⟩
    match ph.val with
    | 0 =>
      .branchLt rIdx rLen (.inr (⟨1, by omega⟩, q))
        (if acc q then .inl ⟨2, by omega⟩ else .inl ⟨3, by omega⟩)
    | 1 => .readInput rBit rIdx (.inr (⟨2, by omega⟩, q))
    | 2 => .binOp .add rIdx rIdx rOne (.inr (⟨3, by omega⟩, q))
    | _ => .branchZero rBit (.inr (⟨0, by omega⟩, step q false)) (.inr (⟨0, by omega⟩, step q true))

/-- Compiles any `Fin k`-state deterministic finite automaton over `Bool` into a concrete
query-free deterministic logspace machine with `4` registers and capacity `regCap 1 2 n`. -/
def dfaToLogMachine (k : Nat) (step : Fin k → Bool → Fin k) (start : Fin k)
    (acc : Fin k → Bool) : LogMachine :=
  LogMachine.ofEquiv (Q := 5 + 4 * k) (by omega) (R := 4) (by omega) 1 2
    (dfaStateEquiv k) (.inl ⟨0, by omega⟩) (dfaLogStep k step start acc)

/-- Executable multi-step state transition of a `Fin k`-state binary DFA on a `Word`. -/
def dfaRun {k : Nat} (step : Fin k → Bool → Fin k) : Fin k → Word → Fin k
  | q, [] => q
  | q, b :: bs => dfaRun step (step q b) bs

/-- `dfaToLogMachine` never issues oracle queries. -/
theorem dfaToLogMachine_isQueryFree (k : Nat) (step : Fin k → Bool → Fin k) (start : Fin k)
    (acc : Fin k → Bool) : (dfaToLogMachine k step start acc).IsQueryFree := by
  intro q r next h
  unfold dfaToLogMachine LogMachine.ofEquiv at h
  dsimp only at h
  set st := (dfaStateEquiv k).symm q
  have hne : ∀ (instr : LogInstrS (DFAState k) 4),
      (∀ s, instr ≠ .queryOracle r s) →
      instr.mapState (dfaStateEquiv k) ≠ .queryOracle r next := by
    intro instr hi hm
    cases instr with
    | queryOracle r' s' =>
      simp only [LogInstrS.mapState] at hm; cases hm; exact hi s' rfl
    | _ => cases hm
  apply hne _ _ h
  intro s
  rcases st with ⟨iv, _⟩ | ⟨⟨pv, _⟩, qv⟩
  · dsimp only [dfaLogStep]
    match iv with
    | 0 | 1 | 2 | 3 | _ + 4 => intro hh; cases hh
  · dsimp only [dfaLogStep]
    match pv with
    | 0 | 1 | 2 | _ + 3 => intro hh; cases hh

private theorem dfa_stepLog_ofEquiv (k : Nat) (step : Fin k → Bool → Fin k) (start : Fin k)
    (acc : Fin k → Bool) (x : Word) (s : DFAState k)
    (regs : RegFile 4 (regCap 1 2 x.length)) (buf : Word) :
    stepLog none PNP.ConstructiveKarpLipton.emptyOracle (dfaToLogMachine k step start acc) x
      ((dfaStateEquiv k s, regs), buf) =
      match dfaLogStep k step start acc s with
      | .halt r => .inl (decide ((regs r).val ≠ 0))
      | .queryOracle rDst next =>
        .inr ((dfaStateEquiv k next, setReg (regCap_pos 1 2 x.length) regs rDst
          (if PNP.ConstructiveKarpLipton.emptyOracle buf then 1 else 0)), [])
      | .emitBit r next =>
        .inr ((dfaStateEquiv k next, regs), appendBuf none buf (some (decide ((regs r).val ≠ 0))))
      | .emitConst bit next =>
        .inr ((dfaStateEquiv k next, regs), appendBuf none buf (some bit))
      | .loadConst r v next =>
        .inr ((dfaStateEquiv k next, setReg (regCap_pos 1 2 x.length) regs r v), buf)
      | .loadLen r next =>
        .inr ((dfaStateEquiv k next, setReg (regCap_pos 1 2 x.length) regs r x.length), buf)
      | .readInput rDst rIdx next =>
        let bit := match listGet? x (regs rIdx).val with | some true => 1 | _ => 0
        .inr ((dfaStateEquiv k next, setReg (regCap_pos 1 2 x.length) regs rDst bit), buf)
      | .binOp op rDst rA rB next =>
        .inr ((dfaStateEquiv k next,
          setReg (regCap_pos 1 2 x.length) regs rDst (evalRegOp op (regs rA).val (regs rB).val)),
          buf)
      | .branchZero r onZ onNZ =>
        .inr ((dfaStateEquiv k (if (regs r).val = 0 then onZ else onNZ), regs), buf)
      | .branchLt rA rB onLt onGe =>
        .inr ((dfaStateEquiv k (if (regs rA).val < (regs rB).val then onLt else onGe), regs), buf)
    := by
  unfold dfaToLogMachine stepLog classifyStep
  rw [LogMachine.ofEquiv_step]
  cases dfaLogStep k step start acc s with
  | halt _ | queryOracle _ _ | emitBit _ _ | emitConst _ _ | loadConst _ _ _
  | loadLen _ _ | readInput _ _ _ | binOp _ _ _ _ _ => rfl
  | branchZero r onZ onNZ =>
    dsimp only [LogInstrS.mapState]
    by_cases h : (regs r).val = 0 <;> simp [h, appendBuf]
  | branchLt rA rB onLt onGe =>
    dsimp only [LogInstrS.mapState]
    by_cases h : (regs rA).val < (regs rB).val <;> simp [h, appendBuf]

private theorem dfa_regCap_gt (n : Nat) : n + 1 < regCap 1 2 n := by
  unfold regCap
  have h1 : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) (n + 1)
  have h2 : 2 ^ (Nat.log 2 (n + 1) + 1) ≤ 2 ^ (1 * Nat.log 2 (n + 1) + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact lt_of_lt_of_le h1 h2

/-- Correctness of `dfaToLogMachine`: on every input word `x`, the compiled query-free logspace
machine halts and accepts iff `acc (dfaRun step start x) = true`. -/
theorem dfaToLogMachine_decides (k : Nat) (step : Fin k → Bool → Fin k) (start : Fin k)
    (acc : Fin k → Bool) (x : Word) :
    runDecider (dfaToLogMachine k step start acc) x = some (acc (dfaRun step start x)) := by
  let M := dfaToLogMachine k step start acc
  let e := dfaStateEquiv k
  let hB : 0 < regCap 1 2 x.length := regCap_pos 1 2 x.length
  have hxn1 : x.length + 1 < regCap 1 2 x.length := dfa_regCap_gt x.length
  have hxn : x.length < regCap 1 2 x.length := by omega
  have h1B : 1 < regCap 1 2 x.length := by omega
  let rIdx : Fin 4 := ⟨0, by omega⟩
  let rLen : Fin 4 := ⟨1, by omega⟩
  let rBit : Fin 4 := ⟨2, by omega⟩
  let rOne : Fin 4 := ⟨3, by omega⟩
  have hstep := dfa_stepLog_ofEquiv k step start acc x
  -- Startup (2 steps): initialize `rLen := x.length` and `rOne := 1`, leaving `rIdx = 0`
  let rg0 : RegFile 4 (regCap 1 2 x.length) := fun _ => ⟨0, hB⟩
  let rg1 := setReg hB rg0 rLen x.length
  let rg2 := setReg hB rg1 rOne 1
  have hs0 : stepLog none PNP.ConstructiveKarpLipton.emptyOracle M x
      ((e (.inl ⟨0, by omega⟩), rg0), []) =
      .inr ((e (.inl ⟨1, by omega⟩), rg1), []) := by
    exact (hstep (.inl ⟨0, by omega⟩) rg0 []).trans rfl
  have hs1 : stepLog none PNP.ConstructiveKarpLipton.emptyOracle M x
      ((e (.inl ⟨1, by omega⟩), rg1), []) =
      .inr ((e (.inr (⟨0, by omega⟩, start)), rg2), []) := by
    exact (hstep (.inl ⟨1, by omega⟩) rg1 []).trans rfl
  have hstart : ReachesLog none PNP.ConstructiveKarpLipton.emptyOracle M x
      (initCfg M x.length, []) ((e (.inr (⟨0, by omega⟩, start)), rg2), []) :=
    .step hs0 (.step hs1 (.refl _))
  -- Loop induction on `rem = x.length - i`
  have hloop : ∀ rem (i : Nat) (q : Fin k) (regs : RegFile 4 (regCap 1 2 x.length)),
      i ≤ x.length → x.length - i = rem →
      (regs rIdx).val = i → (regs rLen).val = x.length → (regs rOne).val = 1 →
      ∃ stHalt, ReachesLog none PNP.ConstructiveKarpLipton.emptyOracle M x
          ((e (.inr (⟨0, by omega⟩, q)), regs), []) stHalt ∧
        stepLog none PNP.ConstructiveKarpLipton.emptyOracle M x stHalt =
          .inl (acc (dfaRun step q (x.drop i))) := by
    intro rem
    induction rem with
    | zero =>
      intro i q regs hi hrem hIdx hLen hOne
      have hi_eq : i = x.length := by omega
      have hdrop : x.drop i = [] := by rw [hi_eq, List.drop_length]
      rw [hdrop]; dsimp only [dfaRun]
      have hnotlt : ¬ (i < x.length) := by omega
      cases hacc : acc q with
      | true =>
        have s0 : stepLog none PNP.ConstructiveKarpLipton.emptyOracle M x
            ((e (.inr (⟨0, by omega⟩, q)), regs), []) =
            .inr ((e (.inl ⟨2, by omega⟩), regs), []) := by
          refine (hstep _ regs []).trans ?_
          simp only [dfaLogStep, hacc, ↓reduceIte]
          change Sum.inr ((e (if (regs rIdx).val < (regs rLen).val then _ else _), regs), []) = _
          simp only [hIdx, hLen, hnotlt, ↓reduceIte]; rfl
        have sh : stepLog none PNP.ConstructiveKarpLipton.emptyOracle M x
            ((e (.inl ⟨2, by omega⟩), regs), []) = .inl true := by
          refine (hstep _ regs []).trans ?_
          simp only [dfaLogStep]
          change Sum.inl (decide ((regs rOne).val ≠ 0)) = _
          simp [hOne]
        exact ⟨_, reachesLog_single s0, sh⟩
      | false =>
        let regsZ := setReg hB regs rBit 0
        have s0 : stepLog none PNP.ConstructiveKarpLipton.emptyOracle M x
            ((e (.inr (⟨0, by omega⟩, q)), regs), []) =
            .inr ((e (.inl ⟨3, by omega⟩), regs), []) := by
          refine (hstep _ regs []).trans ?_
          simp only [dfaLogStep, hacc, Bool.false_eq_true, ↓reduceIte]
          change Sum.inr ((e (if (regs rIdx).val < (regs rLen).val then _ else _), regs), []) = _
          simp only [hIdx, hLen, hnotlt, ↓reduceIte]; rfl
        have s1 : stepLog none PNP.ConstructiveKarpLipton.emptyOracle M x
            ((e (.inl ⟨3, by omega⟩), regs), []) =
            .inr ((e (.inl ⟨4, by omega⟩), regsZ), []) := by
          exact (hstep (.inl ⟨3, by omega⟩) regs []).trans rfl
        have sh : stepLog none PNP.ConstructiveKarpLipton.emptyOracle M x
            ((e (.inl ⟨4, by omega⟩), regsZ), []) = .inl false := by
          refine (hstep (.inl ⟨4, by omega⟩) regsZ []).trans ?_
          simp only [dfaLogStep]
          change Sum.inl (decide ((regsZ rBit).val ≠ 0)) = _
          simp [regsZ, setReg]
        exact ⟨_, .step s0 (reachesLog_single s1), sh⟩
    | succ rem ih =>
      intro i q regs hi hrem hIdx hLen hOne
      have hilt : i < x.length := by omega
      have hdrop : x.drop i = (x[i]'hilt) :: x.drop (i + 1) := List.drop_eq_getElem_cons hilt
      rw [hdrop]; dsimp only [dfaRun]
      let b : Bool := x[i]'hilt
      let bitVal : Nat := if b then 1 else 0
      let regs1 := setReg hB regs rBit bitVal
      let regs2 := setReg hB regs1 rIdx (i + 1)
      have hbit_match : (match listGet? x i with | some true => 1 | _ => 0) = bitVal := by
        simp only [listGet?, List.getElem?_eq_getElem hilt]
        cases hb : b <;> simp [bitVal, b, hb]
      have s0 : stepLog none PNP.ConstructiveKarpLipton.emptyOracle M x
          ((e (.inr (⟨0, by omega⟩, q)), regs), []) =
          .inr ((e (.inr (⟨1, by omega⟩, q)), regs), []) := by
        refine (hstep _ regs []).trans ?_
        simp only [dfaLogStep]
        change Sum.inr ((e (if (regs rIdx).val < (regs rLen).val then _ else _), regs), []) = _
        simp only [hIdx, hLen, hilt, ↓reduceIte]; rfl
      have s1 : stepLog none PNP.ConstructiveKarpLipton.emptyOracle M x
          ((e (.inr (⟨1, by omega⟩, q)), regs), []) =
          .inr ((e (.inr (⟨2, by omega⟩, q)), regs1), []) := by
        refine (hstep _ regs []).trans ?_
        simp only [dfaLogStep]
        change Sum.inr ((e _, setReg hB regs rBit
          (match listGet? x (regs rIdx).val with | some true => 1 | _ => 0)), []) = _
        rw [hIdx, hbit_match]; rfl
      have hrIdx1 : (regs1 rIdx).val = i := by
        have hne : rIdx ≠ rBit := by simp [rIdx, rBit]
        simpa [regs1, setReg, hne] using hIdx
      have hrOne1 : (regs1 rOne).val = 1 := by
        have hne : rOne ≠ rBit := by simp [rOne, rBit]
        simpa [regs1, setReg, hne] using hOne
      have s2 : stepLog none PNP.ConstructiveKarpLipton.emptyOracle M x
          ((e (.inr (⟨2, by omega⟩, q)), regs1), []) =
          .inr ((e (.inr (⟨3, by omega⟩, q)), regs2), []) := by
        refine (hstep _ regs1 []).trans ?_
        simp only [dfaLogStep, evalRegOp]
        change Sum.inr ((e _, setReg hB regs1 rIdx ((regs1 rIdx).val + (regs1 rOne).val)), []) = _
        rw [hrIdx1, hrOne1]; rfl
      have hbit2 : (regs2 rBit).val = bitVal := by
        have hltb : bitVal < regCap 1 2 x.length := by
          have : bitVal ≤ 1 := by dsimp only [bitVal]; split_ifs <;> omega
          omega
        have hne : rBit ≠ rIdx := by simp [rBit, rIdx]
        simp [regs2, regs1, setReg, hne, Nat.mod_eq_of_lt hltb]
      have s3 : stepLog none PNP.ConstructiveKarpLipton.emptyOracle M x
          ((e (.inr (⟨3, by omega⟩, q)), regs2), []) =
          .inr ((e (.inr (⟨0, by omega⟩, step q b)), regs2), []) := by
        refine (hstep _ regs2 []).trans ?_
        simp only [dfaLogStep]
        change Sum.inr ((e (if (regs2 rBit).val = 0 then _ else _), regs2), []) = _
        rw [hbit2]; cases hb : b <;> (simp [bitVal, hb]; rfl)
      obtain ⟨stHalt, hrRest, hh⟩ := ih (i + 1) (step q b) regs2 (by omega) (by omega)
        (by simp [regs2, setReg, Nat.mod_eq_of_lt (show i + 1 < regCap 1 2 x.length by omega)])
        (by
          have h1 : rLen ≠ rIdx := by simp [rLen, rIdx]
          have h2 : rLen ≠ rBit := by simp [rLen, rBit]
          simpa [regs2, regs1, setReg, h1, h2] using hLen)
        (by
          have h1 : rOne ≠ rIdx := by simp [rOne, rIdx]
          have h2 : rOne ≠ rBit := by simp [rOne, rBit]
          simpa [regs2, regs1, setReg, h1, h2] using hOne)
      exact ⟨stHalt, .step s0 (.step s1 (.step s2 (.step s3 hrRest))), hh⟩
  obtain ⟨stHalt, hrLoop, hh⟩ := hloop x.length 0 start rg2 (Nat.zero_le _) (by omega)
    (by simp [rg2, rg1, rg0, setReg, rIdx, rOne, rLen])
    (by simp [rg2, rg1, setReg, rLen, rOne, Nat.mod_eq_of_lt hxn])
    (by simp [rg2, setReg, Nat.mod_eq_of_lt h1B])
  have hfull := reachesLog_trans hstart hrLoop
  have hres := (runDecider_of_reaches_halt (dfaToLogMachine_isQueryFree k step start acc) x hfull hh).1
  simpa using hres

/-- Every language decided by a `Fin k`-state deterministic finite automaton lies in `InL`. -/
theorem dfa_fin_accepts_inL (k : Nat) (step : Fin k → Bool → Fin k) (start : Fin k)
    (acc : Fin k → Bool) :
    InL (fun x => acc (dfaRun step start x)) :=
  ⟨dfaToLogMachine k step start acc, dfaToLogMachine_isQueryFree k step start acc,
   dfaToLogMachine_decides k step start acc⟩

private theorem dfa_evalFrom_equiv {Q : Type} {k : Nat} (D : DFA Bool Q) (e : Q ≃ Fin k) :
    ∀ (s : Q) (w : Word),
      e (D.evalFrom s w) = dfaRun (fun q b => e (D.step (e.symm q) b)) (e s) w := by
  intro s w
  induction w generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [dfaRun]
    have h1 : e (D.step (e.symm (e s)) b) = e (D.step s b) := by simp
    rw [h1]
    exact ih (D.step s b)

/-- **Substantive `REG ⊆ L` Compilation (`dfa_accepts_inL`):**
Every Boolean language recognized by any Mathlib `DFA Bool Q` with finite state space `[Fintype Q]`
lies in `InL` (decided by a query-free deterministic `LogMachine`). -/
theorem dfa_accepts_inL {Q : Type} [Fintype Q] (D : DFA Bool Q) (L : Word → Bool)
    (hL : ∀ x : Word, L x = true ↔ x ∈ D.accepts) : InL L := by
  classical
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let step : Fin (Fintype.card Q) → Bool → Fin (Fintype.card Q) :=
    fun q b => e (D.step (e.symm q) b)
  let start : Fin (Fintype.card Q) := e D.start
  let acc : Fin (Fintype.card Q) → Bool := fun q => decide (e.symm q ∈ D.accept)
  refine ⟨dfaToLogMachine (Fintype.card Q) step start acc,
    dfaToLogMachine_isQueryFree (Fintype.card Q) step start acc, fun x => ?_⟩
  rw [dfaToLogMachine_decides]
  congr 1
  apply Bool.eq_iff_iff.mpr
  have heval : dfaRun step start x = e (D.eval x) := (dfa_evalFrom_equiv D e D.start x).symm
  rw [heval]
  simp only [acc, Equiv.symm_apply_apply, decide_eq_true_eq]
  exact (hL x).symm

/-- Every regular language `Language.IsRegular {x | L x = true}` over `Bool` lies in `InL`. -/
theorem regular_language_inL (L : Word → Bool)
    (hreg : Language.IsRegular ({x : Word | L x = true} : Language Bool)) : InL L := by
  obtain ⟨Q, hfin, D, hD⟩ := hreg
  refine @dfa_accepts_inL Q hfin D L fun x => ?_
  have hx := Set.ext_iff.mp hD x
  exact hx.symm

/-- **Bridge 1A (`PNP.FiniteAutomata.decideWord`):** Every finite-word-list language compiled by
`PNP.FiniteAutomata.compile` lies in deterministic logarithmic space `InL`. -/
theorem compile_words_inL (words : List Word) :
    InL (PNP.FiniteAutomata.decideWord words) :=
  dfa_accepts_inL (PNP.FiniteAutomata.compile words) (PNP.FiniteAutomata.decideWord words)
    (fun x => (PNP.FiniteAutomata.decideWord_iff words x).trans
      (PNP.FiniteAutomata.compile_accepts words x).symm)

/-- **Bridge 1B (`PNP.FiniteDiagonal.language`):** Every finite diagonal language recognized by
`PNP.FiniteAutomata.diagonalDFA` lies in deterministic logarithmic space `InL` (and hence `InP`). -/
theorem diagonal_language_inL (run : PNP.FiniteDiagonal.Runs) (p : Nat) :
    InL (PNP.FiniteDiagonal.language run p) :=
  regular_language_inL (PNP.FiniteDiagonal.language run p)
    (PNP.FiniteAutomata.diagonal_language_regular run p)

/-! ### Bridge 2: `PNP.ComputablePeanoProof` -/

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):**
Pairs the primitive-recursive Peano proof checker (`checkProofPeanoNat_primrec`,
`primrecPred_proof_peano`) with the exact BST 1993 `L = P` collapse equivalence
(`bst93_L_eq_P_iff_manyOne_coincide`), without assuming consistency of Peano arithmetic. -/
theorem bst93_peano_proof_bridge :
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
        (V := Nat) FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    (((∀ S : Word → Bool, InP S → InL S) ↔
      (∀ A B : Word → Bool, RedManyOneP A B ↔ RedManyOneL A B)) ∧
     ((∀ A B : Word → Bool, RedManyOneP A B ↔ RedManyOneL A B) ↔
      (∀ A : Word → Bool, NontrivialLang A → InP A →
        IsComplete InP RedManyOneP A → IsComplete InP RedManyOneL A))) :=
  ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
   PNP.ComputablePeanoProof.primrecPred_proof_peano,
   bst93_L_eq_P_iff_manyOne_coincide⟩

/-! ### Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Pairs the Chandra–Kozen–Stockmeyer alternating-machine characterization `ALOGSPACE ⊆ P`
(`alogspace_p_simulations.1`) with BST 1993's `L = P` collapse equivalence and unconditional
separation between `≤_T^p`-completeness and `≤_T^{LL-L}`-completeness for `EXP`. -/
theorem bst93_cks_alternation_bridge :
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
        (_ : DecidableEq Γ) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (c b : ℕ),
        ∀ x : List Bool,
          (L x = true ↔ M.init ∈ PNP.CKSAlternatingTimeVsSpaceCore.labels (M.toATM x)
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (c * Nat.log 2 x.length + c))
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
              (c * Nat.log 2 x.length + c)).card) ∧
          (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
            (c * Nat.log 2 x.length + c)).card ≤
            Fintype.card Q * ((x.length + 1) * ((c * Nat.log 2 x.length + c) *
              ((Fintype.card Γ + 1) ^ c * (x.length + 1) ^ (c * Fintype.card Γ)))) ∧
          PNP.CKSAlternatingTimeVsSpaceCore.fixpointTests (M.toATM x)
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (c * Nat.log 2 x.length + c)) ≤
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
              (c * Nat.log 2 x.length + c)).card *
              (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
                (c * Nat.log 2 x.length + c)).card * (b + 1)) ∧
    (((∀ S : Word → Bool, InP S → InL S) ↔
      (∀ A B : Word → Bool, RedManyOneP A B ↔ RedManyOneL A B)) ∧
     ((∀ A B : Word → Bool, RedManyOneP A B ↔ RedManyOneL A B) ↔
      (∀ A : Word → Bool, NontrivialLang A → InP A →
        IsComplete InP RedManyOneP A → IsComplete InP RedManyOneL A))) ∧
    (∃ B : Word → Bool,
      InEXP B ∧
      IsComplete InEXP RedTuringP B ∧
      ¬ IsComplete InEXP RedTTP B ∧
      ¬ IsComplete InEXP RedTuringLLL B ∧
      ¬ IsComplete InEXP RedTTL B ∧
      ¬ IsComplete InEXP RedManyOneL B) :=
  ⟨PNP.CKSAPTimeEqPSPACETheorem.alogspace_p_simulations.1,
   bst93_L_eq_P_iff_manyOne_coincide,
   bst93_exp_poly_turing_complete_not_ll_logspace_complete⟩

/-! ### Bridge 4: `PNP.SelfReduciblePSPACE` -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Pairs the impossibility of a uniform collapsing QBF oracle solver across all collapsing oracles
(`no_uniform_qbf_collapsing_solver`) with BST 1993's Ladner–Lynch non-adaptive collapse
(`≤_T^{LL-L} ⊆ ≤_{tt}^p`) and depth-`k` adaptive pointer-chasing tightness
(`nonadaptive_tree_fooling_tight`). -/
theorem bst93_qbf_adaptive_nonuniformity_bridge :
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∀ A B : Word → Bool, RedTuringLLL A B → RedTTP A B) ∧
    (∀ (k : Nat) (qs : List Word), qs.length < 2 ^ k →
      ∃ path : Word, path.length = k ∧
        qs.map (treeOracle path true) = qs.map (treeOracle path false) ∧
        adaptiveLeafChase (treeOracle path true) k ≠
          adaptiveLeafChase (treeOracle path false) k) :=
  ⟨PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   fun _ _ h => bst93_ll_logspace_turing_subset_poly_tt h,
   fun k qs hqs => nonadaptive_tree_fooling_tight k qs hqs⟩

/-! ### Bridge 5: `PNP.GrandBarrierSynthesis` -/

/-- **Bridge 5A (Unconditional Constructive Separations, Zero Peano Assumption):**
Pairs the choice-free active-variable SAT equivalence and Shannon non-uniform lower bound
(`¬InPPoly diagonalHardLang`) from `PNP.GrandBarrierSynthesis` with BST 1993's unconditional `EXP`
completeness separation and Ruzzo–Simon–Tompa vs. logspace many-one separation. -/
theorem bst93_unconditional_separations_bridge :
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (∃ B : Word → Bool,
      InEXP B ∧
      IsComplete InEXP RedTuringP B ∧
      ¬ IsComplete InEXP RedTTP B ∧
      ¬ IsComplete InEXP RedTuringLLL B ∧
      ¬ IsComplete InEXP RedTTL B ∧
      ¬ IsComplete InEXP RedManyOneL B) ∧
    (InEXP univE ∧
      IsComplete InEXP RedManyOneL univE ∧
      ¬ IsComplete InEXP RedTuringRSTL univE ∧
      (∃ L : Word → Bool, InEXP L ∧ RedManyOneL L L ∧ ¬ RedTuringRSTL L univE)) :=
  ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
   bst93_exp_poly_turing_complete_not_ll_logspace_complete,
   bst93_rst_logspace_strict_lt_manyOne_logspace⟩

/-- **Bridge 5B (`PNP.GrandBarrierSynthesis` Four-Barrier Synthesis, Peano Consistency Isolated):**
Pairs the four-barrier and escape-route synthesis (`four_barrier_and_escape_route_synthesis`,
which requires `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`) with BST 1993's
complete `L = P` and `L = P = NP` collapse equivalences. The Peano consistency hypothesis is
isolated strictly to this bridge theorem. -/
theorem bst93_grand_barrier_synthesis_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) ∧
    (((∀ S : Word → Bool, InP S → InL S) ↔
      (∀ A B : Word → Bool, RedManyOneP A B ↔ RedManyOneL A B)) ∧
     ((∀ A B : Word → Bool, RedManyOneP A B ↔ RedManyOneL A B) ↔
      (∀ A : Word → Bool, NontrivialLang A → InP A →
        IsComplete InP RedManyOneP A → IsComplete InP RedManyOneL A))) ∧
    ((∀ S : Word → Bool, InNP S → InL S) ↔
      (∀ A : Word → Bool, NontrivialLang A → InNP A → IsComplete InNP RedManyOneL A)) :=
  let hs := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hs.1.1, hs.2.1.1, hs.2.2.2.1⟩,
   bst93_L_eq_P_iff_manyOne_coincide,
   bst93_L_eq_NP_collapse_equivalences.1⟩

/-! ## Section 3: Unified Flagship BST 1993 Atlas (Zero Peano Assumption) -/

/-- **Unified Flagship Atlas (Buhrman–Spaan–Torenvliet 1993):**
Combines all four BST 1993 flagship theorems, the `L = P = NP` collapse equivalence, both
sharpness results (persistent oracle tape vs. Ladner–Lynch erase-on-query; adaptive vs.
non-adaptive pointer-chasing tightness), both kernel-verified `decide` witnesses, and the
substantive `REG ⊆ L` finite-automaton compilation (`compile_words_inL`, `diagonal_language_inL`),
completely free of Peano consistency assumptions. -/
theorem bst93_logspace_vs_poly_reductions_atlas :
    -- (1) Flagship Theorem 1: Ladner–Lynch logspace Turing collapse (`≤_T^{LL-L} ⊆ ≤_{tt}^p`)
    (∀ A B : Word → Bool, RedTuringLLL A B → RedTTP A B) ∧
    -- (2) Flagship Theorem 2: Unconditional `EXP` completeness separation (`≤_T^p` vs. `≤_{tt}^p`/`≤_T^{LL-L}`)
    (∃ B : Word → Bool,
      InEXP B ∧
      IsComplete InEXP RedTuringP B ∧
      ¬ IsComplete InEXP RedTTP B ∧
      ¬ IsComplete InEXP RedTuringLLL B ∧
      ¬ IsComplete InEXP RedTTL B ∧
      ¬ IsComplete InEXP RedManyOneL B) ∧
    -- (3) Flagship Theorem 3: Ruzzo–Simon–Tompa strictly weaker than `≤_m^L` on `EXP`
    (InEXP univE ∧
      IsComplete InEXP RedManyOneL univE ∧
      ¬ IsComplete InEXP RedTuringRSTL univE ∧
      (∃ L : Word → Bool, InEXP L ∧ RedManyOneL L L ∧ ¬ RedTuringRSTL L univE)) ∧
    -- (4) Flagship Theorem 4: Exact `L = P` collapse equivalence
    (((∀ S : Word → Bool, InP S → InL S) ↔
      (∀ A B : Word → Bool, RedManyOneP A B ↔ RedManyOneL A B)) ∧
     ((∀ A B : Word → Bool, RedManyOneP A B ↔ RedManyOneL A B) ↔
      (∀ A : Word → Bool, NontrivialLang A → InP A →
        IsComplete InP RedManyOneP A → IsComplete InP RedManyOneL A))) ∧
    -- (5) `L = P = NP` collapse equivalences
    (((∀ S : Word → Bool, InNP S → InL S) ↔
      (∀ A : Word → Bool, NontrivialLang A → InNP A → IsComplete InNP RedManyOneL A)) ∧
     ((∀ S : Word → Bool, InNP S → InL S) →
      ∀ S A : Word → Bool, InNP S → NontrivialLang A → InNP A →
        (RedTuringLLL S A ↔ RedManyOneL S A))) ∧
    -- (6) Sharpness 1: Persistent oracle tape simulates `≤_T^p` and beats `≤_T^{LL-L}` on `EXP`
    ((∀ A B : Word → Bool, RedTuringP A B → RedPersistentOracle A B) ∧
     (∃ B : Word → Bool,
       InEXP B ∧ IsComplete InEXP RedPersistentOracle B ∧ ¬ IsComplete InEXP RedTuringLLL B)) ∧
    -- (7) Sharpness 2: Depth-`k` adaptive recovery vs. `< 2 ^ k` non-adaptive fooling tightness
    ((∀ (k : Nat) (path : Word), path.length = k → ∀ leafVal : Bool,
        adaptivePathChase (treeOracle path leafVal) k = path ∧
        adaptiveLeafChase (treeOracle path leafVal) k = leafVal) ∧
     (∀ (k : Nat) (qs : List Word), qs.length < 2 ^ k →
        ∃ path : Word, path.length = k ∧
          qs.map (treeOracle path true) = qs.map (treeOracle path false) ∧
          adaptiveLeafChase (treeOracle path true) k ≠
            adaptiveLeafChase (treeOracle path false) k)) ∧
    -- (8) Executable `decide` witnesses
    ((cfgCount witnessLLMachine 0 = 4 ∧
      (llQueries witnessLLMachine []).length = 4 ∧
      llEvalTT witnessLLMachine [] ((llQueries witnessLLMachine []).map (fun _ => false)) = false ∧
      runLL (fun _ => false) witnessLLMachine [] = some false ∧
      llEvalTT witnessLLMachine [] ((llQueries witnessLLMachine []).map (fun _ => true)) = true ∧
      runLL (fun _ => true) witnessLLMachine [] = some true ∧
      llEvalTT witnessLLMachine [] ((llQueries witnessLLMachine []).map (fun w => decide (w = []))) = true ∧
      runLL (fun w => decide (w = [])) witnessLLMachine [] = some true ∧
      llEvalTT witnessLLMachine [] ((llQueries witnessLLMachine []).map (fun w => decide (w = [true]))) = false ∧
      runLL (fun w => decide (w = [true])) witnessLLMachine [] = some false) ∧
     (witnessNonAdaptive7.length = 7 ∧
      witnessNonAdaptive7.map (treeOracle witnessHiddenPath3 true) =
        witnessNonAdaptive7.map (treeOracle witnessHiddenPath3 false) ∧
      adaptivePathChase (treeOracle witnessHiddenPath3 true) 3 = witnessHiddenPath3 ∧
      adaptiveLeafChase (treeOracle witnessHiddenPath3 true) 3 = true ∧
      adaptiveLeafChase (treeOracle witnessHiddenPath3 false) 3 = false)) ∧
    -- (9) Substantive `PNP.FiniteAutomata` compilation bridge (`REG ⊆ L`)
    ((∀ words : List Word, InL (PNP.FiniteAutomata.decideWord words)) ∧
     (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
       InL (PNP.FiniteDiagonal.language run p))) :=
  ⟨fun _ _ h => bst93_ll_logspace_turing_subset_poly_tt h,
   bst93_exp_poly_turing_complete_not_ll_logspace_complete,
   bst93_rst_logspace_strict_lt_manyOne_logspace,
   bst93_L_eq_P_iff_manyOne_coincide,
   bst93_L_eq_NP_collapse_equivalences,
   ⟨fun _ _ h => unbounded_oracle_tape_simulates_poly_turing h,
    persistent_oracle_strictly_stronger_than_LL_on_EXP⟩,
   ⟨fun k path hpath lv => adaptivePathChase_exact k path hpath lv,
    fun k qs hqs => nonadaptive_tree_fooling_tight k qs hqs⟩,
   ⟨witness_ll_4cfg_compilation_decide,
    witness_depth3_adaptive_vs_7nonadaptive_decide⟩,
   ⟨compile_words_inL, diagonal_language_inL⟩⟩

end PNP.BST93
