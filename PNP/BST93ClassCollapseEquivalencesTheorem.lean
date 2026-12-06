/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BST93ExpCompletenessSeparationsCore

/-!
# Logspace vs. Polynomial-Time Class Collapse Equivalences, Sharpness, and Witnesses (BST 1993)

This module completes the core structural theory of Harry Buhrman, Edith Spaan, and Leen
Torenvliet, *"The Relative Power of Logspace and Polynomial Time Reductions"*,
*Computational Complexity* **3**(3):231–244 (1993), `doi:10.1007/bf01271369` (companion
*STACS '91*, `doi:10.1007/bfb0020816`):

1. **Completing the Logspace Reduction Lattice (Section 1):**
   Proves `≤_m^L ⊆ ≤_T^{LL-L}` (`redManyOneL_to_redTuringLLL`), trivial-target elimination
   `RedManyOneL A singletonTrue → InL A` (`redManyOneL_singletonTrue_inL`), and the exact
   simulation of every Ruzzo–Simon–Tompa machine by a Ladner–Lynch oracle machine
   (`rstToLLMachine`, `redTuringRSTL_to_redTuringLLL`).
2. **Exact `L = P` and `L = P = NP` Collapse Equivalences (Section 2):**
   Constructs a virtual-input logspace bit-graph transducer (`bitGraphTransducer`) that simulates
   logspace deciders for the length and bit graphs of any `f ∈ InFP` under `L = P`, proving
   **Flagship Theorem 4 (`bst93_L_eq_P_iff_manyOne_coincide`)**:
   `(∀ S, InP S → InL S) ↔ (∀ A B, RedManyOneP A B ↔ RedManyOneL A B) ↔`
   `(∀ A, NontrivialLang A → InP A → IsComplete InP RedManyOneP A → IsComplete InP RedManyOneL A)`.
   Also establishes the parallel `L = P = NP` collapse equivalence and `≤_T^{LL-L} ↔ ≤_m^L`
   collapse on nontrivial `InNP` targets (`bst93_L_eq_NP_collapse_equivalences`).
3. **Sharpness Results (Section 3):**
   (a) Defines `PersistentOracleMachine` (where a `poly(n)` read/write oracle-worktape persists
   across queries instead of being erased) and proves it simulates every `≤_T^p` reduction
   (`unbounded_oracle_tape_simulates_poly_turing`), showing that Ladner–Lynch erase-on-query
   semantics is sharp for `≤_T^{LL-L} ⊆ ≤_{tt}^p`.
   (b) Proves depth-`k` adaptive pointer-chasing tightness: `k` adaptive prefix queries recover
   any hidden `k`-bit leaf path (`adaptivePathChase_exact`), while any non-adaptive query set of
   size `< 2 ^ k` (in particular `< 2 ^ k - 1`) fails to distinguish opposite leaf values
   (`nonadaptive_tree_fooling_tight`).
4. **Executable `decide` Witnesses (Section 4):**
   Verifies by kernel `decide`: (a) a concrete 4-configuration `LLOracleMachine` compiled via
   `llQueries`/`llEvalTT` to a 4-query non-adaptive truth table, and (b) a depth-3 (`8`-leaf,
   `7`-query) adaptive pointer-tree fooling witness.
-/

set_option autoImplicit false

namespace PNP.BST93

open PNP.OracleCircuit (Word unary parseUnary unary_length parseUnary_append parseUnary_sound)
open PNP.OracleComplexityClasses (pairWord unpairWord pairWord_length unpairWord_pairWord
  unpairWord_sound unpairWord_eq_some_iff pairWord_injective)
open PNP.ConstructiveKarpLipton (emptyOracle wordsOfLen wordsUpTo mem_wordsOfLen_iff
  mem_wordsUpTo_iff wordsOfLen_nodup)

/-! ## Section 1: Completing the Logspace Reduction Lattice -/

/-- Explicit computable equivalence `Fin a ⊕ Fin b ≃ Fin (a + b)` for assembling multi-phase
`LogMachine` state spaces without noncomputable `Fintype` choice. -/
def sumFinEquiv (a b : Nat) : Fin a ⊕ Fin b ≃ Fin (a + b) where
  toFun
    | .inl i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩
    | .inr j => ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩
  invFun k :=
    if h : k.val < a then .inl ⟨k.val, h⟩
    else .inr ⟨k.val - a, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr j =>
      have hnot : ¬ (a + j.val < a) := by omega
      simp [hnot]
  right_inv k := by
    by_cases h : k.val < a
    · simp [h]
    · simp [h]; apply Fin.ext; simp; omega

/-- Explicit computable equivalence `Fin a × Fin b ≃ Fin (a * b)` for multi-phase state spaces. -/
def prodFinEquiv (a b : Nat) : Fin a × Fin b ≃ Fin (a * b) where
  toFun p := ⟨p.1.val * b + p.2.val, by
    have h1 : p.1.val + 1 ≤ a := p.1.isLt
    have h2 : p.2.val < b := p.2.isLt
    have hmul : (p.1.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
    nlinarith⟩
  invFun k :=
    have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp at k; exact Fin.elim0 k
      · exact hb
    (⟨k.val / b, (Nat.div_lt_iff_lt_mul hb).mpr k.isLt⟩, ⟨k.val % b, Nat.mod_lt k.val hb⟩)
  left_inv p := by
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    apply Prod.ext <;> apply Fin.ext <;> dsimp only
    · rw [Nat.mul_comm p.1.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · rw [Nat.mul_comm p.1.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by
    have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp at k; exact Fin.elim0 k
      · exact hb
    apply Fin.ext; dsimp only
    rw [Nat.mul_comm (k.val / b) b]
    exact Nat.div_add_mod k.val b

private def fin3SumEquiv (a b c : Nat) : Fin a ⊕ Fin b ⊕ Fin c ≃ Fin (a + (b + c)) :=
  (Equiv.sumCongr (Equiv.refl (Fin a)) (sumFinEquiv b c)).trans (sumFinEquiv a (b + c))

private def fin4SumEquiv (a b c d : Nat) :
    Fin a ⊕ Fin b ⊕ Fin c ⊕ Fin d ≃ Fin (a + (b + (c + d))) :=
  (Equiv.sumCongr (Equiv.refl (Fin a)) (fin3SumEquiv b c d)).trans (sumFinEquiv a (b + (c + d)))

private def liftReg {R k : Nat} (r : Fin R) : Fin (R + k) :=
  ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right R k)⟩

/-- Helper verifying that reducing a register write modulo `B` after storing modulo `B'` reproduces
exact `setReg` modulo `B` whenever `B ∣ B'`. -/
private theorem mod_after_setReg {B B' : Nat} (hBdvd : B ∣ B') (v : Nat) :
    (v % B') % B = v % B :=
  Nat.mod_mod_of_dvd v hBdvd

private theorem setReg_self {R B : Nat} (hB : 0 < B) (regs : RegFile R B) (r : Fin R) (v : Nat) :
    (setReg hB regs r v r).val = v % B := by
  simp [setReg]

private theorem setReg_ne {R B : Nat} (hB : 0 < B) (regs : RegFile R B) {r i : Fin R}
    (h : i ≠ r) (v : Nat) :
    (setReg hB regs r v i).val = (regs i).val := by
  simp [setReg, h]

/-- Control-state type for `manyOneToLLMachine M`: 9 startup states computing
`rMod := regCap M.d M.b |x|`, `M.Q` execution states, `M.Q` post-write modular-reduction states,
and 1 final halting state. -/
private abbrev ManyOneLLState (Q : Nat) := Fin 9 ⊕ Fin Q ⊕ Fin Q ⊕ Fin 1

/-- Transition table for `manyOneToLLMachine M`. -/
private def manyOneToLLStep (M : LogMachine) :
    ManyOneLLState M.Q → LogInstrS (ManyOneLLState M.Q) (M.R + 3)
  | .inl i =>
    let rMod : Fin (M.R + 3) := ⟨M.R, by omega⟩
    let rTmp : Fin (M.R + 3) := ⟨M.R + 1, by omega⟩
    match i.val with
    | 0 => .loadLen rMod (.inl ⟨1, by omega⟩)
    | 1 => .loadConst rTmp 1 (.inl ⟨2, by omega⟩)
    | 2 => .binOp .add rMod rMod rTmp (.inl ⟨3, by omega⟩)
    | 3 => .binOp .log2 rMod rMod rTmp (.inl ⟨4, by omega⟩)
    | 4 => .loadConst rTmp M.d (.inl ⟨5, by omega⟩)
    | 5 => .binOp .mul rMod rMod rTmp (.inl ⟨6, by omega⟩)
    | 6 => .loadConst rTmp M.b (.inl ⟨7, by omega⟩)
    | 7 => .binOp .add rMod rMod rTmp (.inl ⟨8, by omega⟩)
    | _ => .binOp .pow2 rMod rMod rTmp (.inr (.inl M.init))
  | .inr (.inl q) =>
    let rAns : Fin (M.R + 3) := ⟨M.R + 2, by omega⟩
    let modS : ManyOneLLState M.Q := .inr (.inr (.inl q))
    match M.step q with
    | .halt _ => .queryOracle rAns (.inr (.inr (.inr ⟨0, by omega⟩)))
    | .loadConst r v _ => .loadConst (liftReg r) v modS
    | .loadLen r _ => .loadLen (liftReg r) modS
    | .readInput rD rI _ => .readInput (liftReg rD) (liftReg rI) modS
    | .binOp op rD rA rB _ => .binOp op (liftReg rD) (liftReg rA) (liftReg rB) modS
    | .branchZero r onZ onNZ => .branchZero (liftReg r) (.inr (.inl onZ)) (.inr (.inl onNZ))
    | .branchLt rA rB onLt onGe =>
      .branchLt (liftReg rA) (liftReg rB) (.inr (.inl onLt)) (.inr (.inl onGe))
    | .emitBit r next => .emitBit (liftReg r) (.inr (.inl next))
    | .emitConst bit next => .emitConst bit (.inr (.inl next))
    | .queryOracle rD _ => .queryOracle (liftReg rD) modS
  | .inr (.inr (.inl q)) =>
    let rMod : Fin (M.R + 3) := ⟨M.R, by omega⟩
    let rAns : Fin (M.R + 3) := ⟨M.R + 2, by omega⟩
    match M.step q with
    | .loadConst r _ next => .binOp .mod (liftReg r) (liftReg r) rMod (.inr (.inl next))
    | .loadLen r next => .binOp .mod (liftReg r) (liftReg r) rMod (.inr (.inl next))
    | .readInput rD _ next => .binOp .mod (liftReg rD) (liftReg rD) rMod (.inr (.inl next))
    | .binOp _ rD _ _ next => .binOp .mod (liftReg rD) (liftReg rD) rMod (.inr (.inl next))
    | .queryOracle rD next => .binOp .mod (liftReg rD) (liftReg rD) rMod (.inr (.inl next))
    | _ => .halt rAns
  | .inr (.inr (.inr _)) =>
    .halt ⟨M.R + 2, by omega⟩

/-- Lifts any query-free logspace transducer `M` into a Ladner–Lynch oracle machine that simulates
`M` identically (preserving `M`'s exact register modulus `regCap M.d M.b |x|` even when
`M.d = M.b = 0`), issues one oracle query on `M`'s emitted output upon halt, and halts with the
oracle's Boolean answer. -/
def manyOneToLLMachine (M : LogMachine) : LLOracleMachine :=
  LogMachine.ofEquiv
    (Q := 9 + (M.Q + (M.Q + 1))) (by omega)
    (R := M.R + 3) (by omega)
    (max M.d 1) (M.b + M.d + 2)
    (fin4SumEquiv 9 M.Q M.Q 1)
    (.inl ⟨0, by omega⟩)
    (manyOneToLLStep M)

private theorem manyOne_regCap_props (d b n : Nat) :
    let d' := max d 1
    let b' := b + d + 2
    let B := regCap d b n
    let B' := regCap d' b' n
    n + 1 < B' ∧ d < B' ∧ b < B' ∧ d * Nat.log 2 (n + 1) + b < B' ∧
      B < B' ∧ B ∣ B' ∧ 2 ≤ B' := by
  dsimp only
  set L := Nat.log 2 (n + 1)
  have hd' : d ≤ max d 1 := le_max_left d 1
  have h1' : 1 ≤ max d 1 := le_max_right d 1
  have hexp_n : L + 1 ≤ max d 1 * L + (b + d + 2) := by
    have : L ≤ max d 1 * L := Nat.le_mul_of_pos_left L (by omega)
    omega
  have hn1 : n + 1 < regCap (max d 1) (b + d + 2) n := by
    unfold regCap
    exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega) (n + 1))
      (Nat.pow_le_pow_right (by omega) hexp_n)
  have hd_lt : d < regCap (max d 1) (b + d + 2) n := by
    unfold regCap
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  have hb_lt : b < regCap (max d 1) (b + d + 2) n := by
    unfold regCap
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  have hexp_B : d * L + b + 1 ≤ max d 1 * L + (b + d + 2) := by
    have : d * L ≤ max d 1 * L := Nat.mul_le_mul_right L hd'
    omega
  have hB_lt : regCap d b n < regCap (max d 1) (b + d + 2) n := by
    unfold regCap
    exact Nat.pow_lt_pow_right (by omega) (by dsimp [L] at hexp_B; omega)
  have he_lt : d * L + b < regCap (max d 1) (b + d + 2) n :=
    lt_trans Nat.lt_two_pow_self hB_lt
  have hB_dvd : regCap d b n ∣ regCap (max d 1) (b + d + 2) n :=
    regCap_dvd_of_le (by dsimp [L] at hexp_B; omega)
  have h2 : 2 ≤ regCap (max d 1) (b + d + 2) n := by
    unfold regCap
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨hn1, hd_lt, hb_lt, he_lt, hB_lt, hB_dvd, h2⟩

private theorem stepLog_ofEquiv {S : Type} {Q R : Nat} (hQ : 0 < Q) (hR : 0 < R) (d b : Nat)
    (e : S ≃ Fin Q) (initS : S) (stepS : S → LogInstrS S R)
    (qCap : Option Nat) (O : Word → Bool) (x : Word)
    (s : S) (regs : RegFile R (regCap d b x.length)) (buf : Word) :
    stepLog qCap O (LogMachine.ofEquiv hQ hR d b e initS stepS) x ((e s, regs), buf) =
      match stepS s with
      | .halt r => .inl (decide ((regs r).val ≠ 0))
      | .queryOracle rDst next =>
        .inr ((e next, setReg (regCap_pos d b x.length) regs rDst (if O buf then 1 else 0)), [])
      | .emitBit r next =>
        .inr ((e next, regs), appendBuf qCap buf (some (decide ((regs r).val ≠ 0))))
      | .emitConst bit next =>
        .inr ((e next, regs), appendBuf qCap buf (some bit))
      | .loadConst r v next => .inr ((e next, setReg (regCap_pos d b x.length) regs r v), buf)
      | .loadLen r next => .inr ((e next, setReg (regCap_pos d b x.length) regs r x.length), buf)
      | .readInput rDst rIdx next =>
        let bit := match listGet? x (regs rIdx).val with | some true => 1 | _ => 0
        .inr ((e next, setReg (regCap_pos d b x.length) regs rDst bit), buf)
      | .binOp op rDst rA rB next =>
        .inr ((e next,
          setReg (regCap_pos d b x.length) regs rDst (evalRegOp op (regs rA).val (regs rB).val)), buf)
      | .branchZero r onZ onNZ =>
        .inr ((e (if (regs r).val = 0 then onZ else onNZ), regs), buf)
      | .branchLt rA rB onLt onGe =>
        .inr ((e (if (regs rA).val < (regs rB).val then onLt else onGe), regs), buf) := by
  unfold stepLog classifyStep
  rw [LogMachine.ofEquiv_step]
  cases stepS s with
  | halt r => rfl
  | queryOracle rDst next => cases O buf <;> rfl
  | emitBit r next => rfl
  | emitConst bit next => rfl
  | loadConst r v next => rfl
  | loadLen r next => rfl
  | readInput rDst rIdx next => rfl
  | binOp op rDst rA rB next => rfl
  | branchZero r onZ onNZ =>
    dsimp only [LogInstrS.mapState]
    by_cases h : (regs r).val = 0 <;> simp [h, appendBuf]
  | branchLt rA rB onLt onGe =>
    dsimp only [LogInstrS.mapState]
    by_cases h : (regs rA).val < (regs rB).val <;> simp [h, appendBuf]

private theorem stepLog_ofEquiv_inr {S : Type} {Q R : Nat} (hQ : 0 < Q) (hR : 0 < R) (d b : Nat)
    (e : S ≃ Fin Q) (initS : S) (stepS : S → LogInstrS S R)
    (qCap : Option Nat) (O : Word → Bool) (x : Word)
    (s : S) (regs : RegFile R (regCap d b x.length)) (buf : Word)
    (q' : Fin Q) (regs' : RegFile R (regCap d b x.length)) (buf' : Word)
    (h : (match stepS s with
      | .halt r => .inl (decide ((regs r).val ≠ 0))
      | .queryOracle rDst next =>
        .inr ((e next, setReg (regCap_pos d b x.length) regs rDst (if O buf then 1 else 0)), [])
      | .emitBit r next =>
        .inr ((e next, regs), appendBuf qCap buf (some (decide ((regs r).val ≠ 0))))
      | .emitConst bit next =>
        .inr ((e next, regs), appendBuf qCap buf (some bit))
      | .loadConst r v next => .inr ((e next, setReg (regCap_pos d b x.length) regs r v), buf)
      | .loadLen r next => .inr ((e next, setReg (regCap_pos d b x.length) regs r x.length), buf)
      | .readInput rDst rIdx next =>
        let bit := match listGet? x (regs rIdx).val with | some true => 1 | _ => 0
        .inr ((e next, setReg (regCap_pos d b x.length) regs rDst bit), buf)
      | .binOp op rDst rA rB next =>
        .inr ((e next,
          setReg (regCap_pos d b x.length) regs rDst (evalRegOp op (regs rA).val (regs rB).val)), buf)
      | .branchZero r onZ onNZ =>
        .inr ((e (if (regs r).val = 0 then onZ else onNZ), regs), buf)
      | .branchLt rA rB onLt onGe =>
        .inr ((e (if (regs rA).val < (regs rB).val then onLt else onGe), regs), buf)) =
      (Sum.inr ((q', regs'), buf') : Bool ⊕ (Fin Q × RegFile R (regCap d b x.length)) × Word)) :
    stepLog qCap O (LogMachine.ofEquiv hQ hR d b e initS stepS) x ((e s, regs), buf) =
      Sum.inr ((q', regs'), buf') :=
  (stepLog_ofEquiv hQ hR d b e initS stepS qCap O x s regs buf).trans h

private theorem stepLog_ofEquiv_inl {S : Type} {Q R : Nat} (hQ : 0 < Q) (hR : 0 < R) (d b : Nat)
    (e : S ≃ Fin Q) (initS : S) (stepS : S → LogInstrS S R)
    (qCap : Option Nat) (O : Word → Bool) (x : Word)
    (s : S) (regs : RegFile R (regCap d b x.length)) (buf : Word) (ans : Bool)
    (h : (match stepS s with
      | .halt r => .inl (decide ((regs r).val ≠ 0))
      | .queryOracle rDst next =>
        .inr ((e next, setReg (regCap_pos d b x.length) regs rDst (if O buf then 1 else 0)), [])
      | .emitBit r next =>
        .inr ((e next, regs), appendBuf qCap buf (some (decide ((regs r).val ≠ 0))))
      | .emitConst bit next =>
        .inr ((e next, regs), appendBuf qCap buf (some bit))
      | .loadConst r v next => .inr ((e next, setReg (regCap_pos d b x.length) regs r v), buf)
      | .loadLen r next => .inr ((e next, setReg (regCap_pos d b x.length) regs r x.length), buf)
      | .readInput rDst rIdx next =>
        let bit := match listGet? x (regs rIdx).val with | some true => 1 | _ => 0
        .inr ((e next, setReg (regCap_pos d b x.length) regs rDst bit), buf)
      | .binOp op rDst rA rB next =>
        .inr ((e next,
          setReg (regCap_pos d b x.length) regs rDst (evalRegOp op (regs rA).val (regs rB).val)), buf)
      | .branchZero r onZ onNZ =>
        .inr ((e (if (regs r).val = 0 then onZ else onNZ), regs), buf)
      | .branchLt rA rB onLt onGe =>
        .inr ((e (if (regs rA).val < (regs rB).val then onLt else onGe), regs), buf)) =
      (Sum.inl ans : Bool ⊕ (Fin Q × RegFile R (regCap d b x.length)) × Word)) :
    stepLog qCap O (LogMachine.ofEquiv hQ hR d b e initS stepS) x ((e s, regs), buf) =
      Sum.inl ans :=
  (stepLog_ofEquiv hQ hR d b e initS stepS qCap O x s regs buf).trans h

/-- Proof-irrelevance lemma for `setReg`: updating the same register with the same value under two
positivity proofs gives identical register files. -/
private theorem setReg_pi {R B : Nat} (h₁ h₂ : 0 < B) (regs : RegFile R B) (r : Fin R) (v : Nat) :
    setReg h₁ regs r v = setReg h₂ regs r v := rfl

/-- Every logspace many-one reduction is a Ladner–Lynch logspace Turing reduction
(`≤_m^L ⊆ ≤_T^{LL-L}`). -/
theorem redManyOneL_to_redTuringLLL {A B : Word → Bool} (h : RedManyOneL A B) :
    RedTuringLLL A B := by
  obtain ⟨f, ⟨M, hqf, hM⟩, hAB⟩ := h
  refine ⟨manyOneToLLMachine M, fun x => ?_⟩
  unfold manyOneToLLMachine
  let e := fin4SumEquiv 9 M.Q M.Q 1
  let n := x.length
  let B_M := regCap M.d M.b n
  let B' := regCap (max M.d 1) (M.b + M.d + 2) n
  have hB' : 0 < regCap (max M.d 1) (M.b + M.d + 2) x.length := regCap_pos _ _ x.length
  obtain ⟨hn1, hd_lt, hb_lt, he_lt, hB_lt0, hB_dvd0, h2_le⟩ := manyOne_regCap_props M.d M.b n
  change n + 1 < B' at hn1
  change M.d < B' at hd_lt
  change M.b < B' at hb_lt
  change M.d * Nat.log 2 (n + 1) + M.b < B' at he_lt
  have hB_lt : B_M < B' := hB_lt0
  have hB_dvd : B_M ∣ B' := hB_dvd0
  have htr : ∃ ans, runStepsLL emptyOracle M x (cfgCount M n) (initCfg M n, []) =
      some (ans, f x) := by
    have hx := hM x; unfold runTransducer at hx
    cases hr : runStepsLL emptyOracle M x (cfgCount M n) (initCfg M n, []) with
    | none => rw [hr] at hx; simp at hx
    | some p =>
      rcases p with ⟨a, w⟩
      rw [hr] at hx; simp only [Option.map_some, Option.some.injEq] at hx
      exact ⟨a, by rw [hx]⟩
  obtain ⟨ans, hans⟩ := htr
  let mkR : RegFile M.R B_M → Nat → Nat → Nat → RegFile (M.R + 3) (regCap (max M.d 1) (M.b + M.d + 2) x.length) :=
    fun rf mVal tVal aVal i =>
      if hi : i.val < M.R then ⟨(rf ⟨i.val, hi⟩).val, lt_trans (rf ⟨i.val, hi⟩).isLt hB_lt⟩
      else if i.val = M.R then ⟨mVal % B', Nat.mod_lt _ hB'⟩
      else if i.val = M.R + 1 then ⟨tVal % B', Nat.mod_lt _ hB'⟩
      else ⟨aVal % B', Nat.mod_lt _ hB'⟩
  have hmk_lift : ∀ rf m t a (r : Fin M.R), (mkR rf m t a (liftReg r)).val = (rf r).val := by
    intro rf m t a r; simp [mkR, liftReg, r.isLt]
  have hmk_mod : ∀ rf m t a (h : M.R < M.R + 3), (mkR rf m t a ⟨M.R, h⟩).val = m % B' := by
    intro rf m t a h; simp [mkR]
  have hmk_tmp : ∀ rf m t a (h : M.R + 1 < M.R + 3), (mkR rf m t a ⟨M.R + 1, h⟩).val = t % B' := by
    intro rf m t a h
    have h1 : ¬ (M.R + 1 < M.R) := by omega
    simp [mkR, h1]
  have hmk_setMod : ∀ rf m t a v (h : M.R < M.R + 3) (hp : 0 < regCap (max M.d 1) (M.b + M.d + 2) x.length),
      setReg hp (mkR rf m t a) ⟨M.R, h⟩ v = mkR rf v t a := by
    intro rf m t a v h hp; funext i; apply Fin.ext
    by_cases h1 : i.val < M.R
    · have hne : i ≠ ⟨M.R, h⟩ := fun he => by have := congrArg Fin.val he; simp at this; omega
      simp [setReg, mkR, hne, h1]
    · by_cases h2 : i.val = M.R
      · have heq : i = ⟨M.R, h⟩ := Fin.ext h2
        subst heq; simp [setReg, mkR, B', n]
      · have hne : i ≠ ⟨M.R, h⟩ := fun he => h2 (congrArg Fin.val he)
        simp [setReg, mkR, hne, h1, h2]
  have hmk_setTmp : ∀ rf m t a v (h : M.R + 1 < M.R + 3) (hp : 0 < regCap (max M.d 1) (M.b + M.d + 2) x.length),
      setReg hp (mkR rf m t a) ⟨M.R + 1, h⟩ v = mkR rf m v a := by
    intro rf m t a v h hp; funext i; apply Fin.ext
    by_cases h1 : i.val < M.R
    · have hne : i ≠ ⟨M.R + 1, h⟩ := fun he => by have := congrArg Fin.val he; simp at this; omega
      simp [setReg, mkR, hne, h1]
    · by_cases h2 : i.val = M.R
      · have hne : i ≠ ⟨M.R + 1, h⟩ := fun he => by have := congrArg Fin.val he; simp at this; omega
        simp [setReg, mkR, hne, h2]
      · by_cases h3 : i.val = M.R + 1
        · have heq : i = ⟨M.R + 1, h⟩ := Fin.ext h3
          subst heq; simp [setReg, mkR, h1, B', n]
        · have hne : i ≠ ⟨M.R + 1, h⟩ := fun he => h3 (congrArg Fin.val he)
          simp [setReg, mkR, hne, h1, h2, h3]
  have hmk_setAns : ∀ rf m t a v (h : M.R + 2 < M.R + 3) (hp : 0 < regCap (max M.d 1) (M.b + M.d + 2) x.length),
      setReg hp (mkR rf m t a) ⟨M.R + 2, h⟩ v = mkR rf m t v := by
    intro rf m t a v h hp; funext i; apply Fin.ext
    by_cases h1 : i.val < M.R
    · have hne : i ≠ ⟨M.R + 2, h⟩ := fun he => by have := congrArg Fin.val he; simp at this; omega
      simp [setReg, mkR, hne, h1]
    · by_cases h2 : i.val = M.R
      · have hne : i ≠ ⟨M.R + 2, h⟩ := fun he => by have := congrArg Fin.val he; simp at this; omega
        simp [setReg, mkR, hne, h2]
      · by_cases h3 : i.val = M.R + 1
        · have hne : i ≠ ⟨M.R + 2, h⟩ := fun he => by have := congrArg Fin.val he; simp at this; omega
          simp [setReg, mkR, hne, h3]
        · have heq : i = ⟨M.R + 2, h⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
          subst heq
          have h1' : ¬ (M.R + 2 < M.R) := by omega
          simp [setReg, mkR, h1', B', n]
  let M' : LLOracleMachine := LogMachine.ofEquiv
    (Q := 9 + (M.Q + (M.Q + 1))) (by omega)
    (R := M.R + 3) (by omega)
    (max M.d 1) (M.b + M.d + 2)
    e (.inl ⟨0, by omega⟩) (manyOneToLLStep M)
  change runLL B M' x = some (A x)
  have hstep' := stepLog_ofEquiv_inr (by omega) (by omega) (max M.d 1) (M.b + M.d + 2)
    e (.inl ⟨0, by omega⟩) (manyOneToLLStep M) none B x
  -- Startup chain: reaches `(e (.inr (.inl M.init)), mkR (initCfg M n).2 B_M M.b 0, [])`
  let rf0 := (initCfg M n).2
  have hinit_eq : (initCfg M' n, ([] : Word)) = ((e (.inl ⟨0, by omega⟩), mkR rf0 0 0 0), []) := by
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext i; apply Fin.ext; simp [initCfg, mkR, rf0]
  have hstart : ReachesLog none B M' x ((e (.inl ⟨0, by omega⟩), mkR rf0 0 0 0), [])
      ((e (.inr (.inl M.init)), mkR rf0 B_M M.b 0), []) := by
    have s0 : stepLog none B M' x ((e (.inl ⟨0, by omega⟩), mkR rf0 0 0 0), []) =
        .inr ((e (.inl ⟨1, by omega⟩), mkR rf0 n 0 0), []) := by
      apply hstep'; simp [manyOneToLLStep, hmk_setMod, n]
    have s1 : stepLog none B M' x ((e (.inl ⟨1, by omega⟩), mkR rf0 n 0 0), []) =
        .inr ((e (.inl ⟨2, by omega⟩), mkR rf0 n 1 0), []) := by
      apply hstep'; simp [manyOneToLLStep, hmk_setTmp]
    have s2 : stepLog none B M' x ((e (.inl ⟨2, by omega⟩), mkR rf0 n 1 0), []) =
        .inr ((e (.inl ⟨3, by omega⟩), mkR rf0 (n + 1) 1 0), []) := by
      apply hstep'
      simp [manyOneToLLStep, hmk_mod, hmk_tmp, hmk_setMod, evalRegOp,
        Nat.mod_eq_of_lt (show n < B' by omega), Nat.mod_eq_of_lt (show 1 < B' by omega)]
    have s3 : stepLog none B M' x ((e (.inl ⟨3, by omega⟩), mkR rf0 (n + 1) 1 0), []) =
        .inr ((e (.inl ⟨4, by omega⟩), mkR rf0 (Nat.log 2 (n + 1)) 1 0), []) := by
      apply hstep'
      simp [manyOneToLLStep, hmk_mod, hmk_setMod, evalRegOp, Nat.mod_eq_of_lt hn1]
    have s4 : stepLog none B M' x ((e (.inl ⟨4, by omega⟩), mkR rf0 (Nat.log 2 (n + 1)) 1 0), []) =
        .inr ((e (.inl ⟨5, by omega⟩), mkR rf0 (Nat.log 2 (n + 1)) M.d 0), []) := by
      apply hstep'; simp [manyOneToLLStep, hmk_setTmp]
    have hlog_lt : Nat.log 2 (n + 1) < B' :=
      lt_trans (Nat.log_lt_self 2 (Nat.succ_ne_zero n)) hn1
    have hmul_lt : M.d * Nat.log 2 (n + 1) < B' := by omega
    have s5 : stepLog none B M' x ((e (.inl ⟨5, by omega⟩), mkR rf0 (Nat.log 2 (n + 1)) M.d 0), []) =
        .inr ((e (.inl ⟨6, by omega⟩), mkR rf0 (M.d * Nat.log 2 (n + 1)) M.d 0), []) := by
      apply hstep'
      simp [manyOneToLLStep, hmk_mod, hmk_tmp, hmk_setMod, evalRegOp,
        Nat.mod_eq_of_lt hlog_lt, Nat.mod_eq_of_lt hd_lt, Nat.mul_comm]
    have s6 : stepLog none B M' x
        ((e (.inl ⟨6, by omega⟩), mkR rf0 (M.d * Nat.log 2 (n + 1)) M.d 0), []) =
        .inr ((e (.inl ⟨7, by omega⟩), mkR rf0 (M.d * Nat.log 2 (n + 1)) M.b 0), []) := by
      apply hstep'; simp [manyOneToLLStep, hmk_setTmp]
    have s7 : stepLog none B M' x
        ((e (.inl ⟨7, by omega⟩), mkR rf0 (M.d * Nat.log 2 (n + 1)) M.b 0), []) =
        .inr ((e (.inl ⟨8, by omega⟩), mkR rf0 (M.d * Nat.log 2 (n + 1) + M.b) M.b 0), []) := by
      apply hstep'
      simp [manyOneToLLStep, hmk_mod, hmk_tmp, hmk_setMod, evalRegOp,
        Nat.mod_eq_of_lt hmul_lt, Nat.mod_eq_of_lt hb_lt]
    have s8 : stepLog none B M' x
        ((e (.inl ⟨8, by omega⟩), mkR rf0 (M.d * Nat.log 2 (n + 1) + M.b) M.b 0), []) =
        .inr ((e (.inr (.inl M.init)), mkR rf0 B_M M.b 0), []) := by
      apply hstep'
      simp only [manyOneToLLStep, hmk_mod, hmk_setMod, evalRegOp, Nat.mod_eq_of_lt he_lt]
      rfl
    exact .step s0 (.step s1 (.step s2 (.step s3 (.step s4 (.step s5 (.step s6 (.step s7 (.step s8 (.refl _)))))))))
  -- Helper for 2-step register-write + mod-reduction
  have hmod2 : ∀ (rf : RegFile M.R B_M) (r : Fin M.R) (v : Nat) (h : M.R < M.R + 3)
      (hp1 hp2 : 0 < regCap (max M.d 1) (M.b + M.d + 2) x.length),
      setReg hp1 (setReg hp2 (mkR rf B_M M.b 0) (liftReg r) v) (liftReg r)
        (((setReg hp2 (mkR rf B_M M.b 0) (liftReg r) v) (liftReg r)).val %
          ((setReg hp2 (mkR rf B_M M.b 0) (liftReg r) v) ⟨M.R, h⟩).val) =
      mkR (setReg (regCap_pos M.d M.b n) rf r v) B_M M.b 0 := by
    intro rf r v h hp1 hp
    have hpeq : hp1 = hp := rfl; subst hp1
    have hne_mod : liftReg (k := 3) r ≠ ⟨M.R, h⟩ := fun he => by
      have := congrArg Fin.val he; simp [liftReg] at this; omega
    have hrmod : ((setReg hp (mkR rf B_M M.b 0) (liftReg r) v) ⟨M.R, h⟩).val = B_M := by
      simp only [setReg, hne_mod.symm, ↓reduceIte, hmk_mod, Nat.mod_eq_of_lt hB_lt]
    have hrv : ((setReg hp (mkR rf B_M M.b 0) (liftReg r) v) (liftReg r)).val = v % B' := by
      simp [setReg, B', n]
    rw [hrmod, hrv, mod_after_setReg hB_dvd v]
    funext i; apply Fin.ext
    by_cases hi : i = liftReg r
    · subst hi
      simp only [setReg, ↓reduceIte, mkR, liftReg, r.isLt, ↓reduceDIte]
      exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt v (regCap_pos M.d M.b n)) hB_lt)
    · by_cases hlt : i.val < M.R
      · have hne' : (⟨i.val, hlt⟩ : Fin M.R) ≠ r :=
          fun he => hi (Fin.ext (by simpa [liftReg] using congrArg Fin.val he))
        simp [setReg, mkR, hi, hlt, hne']
      · simp [setReg, mkR, hi, hlt]
  -- Main simulation induction
  have hsim : ∀ k (cfg : LogCfg M n) (buf : Word) (a : Bool) (out : Word),
      runStepsLL emptyOracle M x k (cfg, buf) = some (a, out) →
      ∃ st : LogState M' n,
        ReachesLog none B M' x ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M M.b 0), buf) st ∧
        stepLog none B M' x st = .inl (B out) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ h; simp [runStepsLog] at h
    | succ k ih =>
      intro cfg buf a out hrun
      simp only [runStepsLog, stepLog] at hrun
      cases hc : classifyStep M x cfg with
      | halt b =>
        simp only [hc, Option.some.injEq, Prod.mk.injEq] at hrun
        rcases hrun with ⟨_, rfl⟩
        have hstep_halt : ∃ r, M.step cfg.1 = .halt r := by
          unfold classifyStep at hc; cases hs : M.step cfg.1 <;> simp [hs] at hc; exact ⟨_, rfl⟩
        obtain ⟨r, hr⟩ := hstep_halt
        let stHalt : LogState M' n :=
          ((e (.inr (.inr (.inr ⟨0, by omega⟩))), mkR cfg.2 B_M M.b (if B buf then 1 else 0)), [])
        have hqstep : stepLog none B M' x ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M M.b 0), buf) =
            .inr stHalt := by
          apply hstep'; simp [manyOneToLLStep, hr, hmk_setAns]
        have hhstep : stepLog none B M' x stHalt = .inl (B buf) := by
          apply stepLog_ofEquiv_inl; simp only [manyOneToLLStep]
          have h1 : ¬ (M.R + 2 < M.R) := by omega
          cases hB : B buf <;> simp [mkR, h1, Nat.mod_eq_of_lt (show 1 < B' by omega)]
        exact ⟨stHalt, reachesLog_single hqstep, hhstep⟩
      | query _ _ =>
        exfalso; unfold classifyStep at hc
        cases hs : M.step cfg.1 <;> simp [hs] at hc
        exact hqf cfg.1 _ _ hs
      | localStep nextCfg em? =>
        simp only [hc] at hrun
        obtain ⟨st, hr, hh⟩ := ih nextCfg (appendBuf none buf em?) a out hrun
        have hreach1 : ReachesLog none B M' x
            ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M M.b 0), buf)
            ((e (.inr (.inl nextCfg.1)), mkR nextCfg.2 B_M M.b 0), appendBuf none buf em?) := by
          unfold classifyStep at hc
          cases hs : M.step cfg.1 with
          | halt _ => simp [hs] at hc
          | queryOracle _ _ => simp [hs] at hc
          | loadConst r v next =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            have s1 : stepLog none B M' x ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M M.b 0), buf) =
                .inr ((e (.inr (.inr (.inl cfg.1))), setReg hB' (mkR cfg.2 B_M M.b 0) (liftReg r) v), buf) := by
              apply hstep'; simp only [manyOneToLLStep, hs]; rfl
            have s2 : stepLog none B M' x
                ((e (.inr (.inr (.inl cfg.1))), setReg hB' (mkR cfg.2 B_M M.b 0) (liftReg r) v), buf) =
                .inr ((e (.inr (.inl next)), mkR (setReg (regCap_pos M.d M.b n) cfg.2 r v) B_M M.b 0), buf) := by
              apply hstep'; simp only [manyOneToLLStep, hs, evalRegOp]
              exact congrArg (fun rf => Sum.inr ((e (.inr (.inl next)), rf), buf)) (hmod2 _ _ _ _ _ _)
            exact .step s1 (.step s2 (.refl _))
          | loadLen r next =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            have s1 : stepLog none B M' x ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M M.b 0), buf) =
                .inr ((e (.inr (.inr (.inl cfg.1))), setReg hB' (mkR cfg.2 B_M M.b 0) (liftReg r) n), buf) := by
              apply hstep'; simp only [manyOneToLLStep, hs]; rfl
            have s2 : stepLog none B M' x
                ((e (.inr (.inr (.inl cfg.1))), setReg hB' (mkR cfg.2 B_M M.b 0) (liftReg r) n), buf) =
                .inr ((e (.inr (.inl next)), mkR (setReg (regCap_pos M.d M.b n) cfg.2 r n) B_M M.b 0), buf) := by
              apply hstep'; simp only [manyOneToLLStep, hs, evalRegOp]
              exact congrArg (fun rf => Sum.inr ((e (.inr (.inl next)), rf), buf)) (hmod2 _ _ _ _ _ _)
            exact .step s1 (.step s2 (.refl _))
          | readInput rD rI next =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            set bit := match listGet? x (cfg.2 rI).val with | some true => 1 | _ => 0
            have s1 : stepLog none B M' x ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M M.b 0), buf) =
                .inr ((e (.inr (.inr (.inl cfg.1))), setReg hB' (mkR cfg.2 B_M M.b 0) (liftReg rD) bit), buf) := by
              apply hstep'; simp only [manyOneToLLStep, hs, hmk_lift]; rfl
            have s2 : stepLog none B M' x
                ((e (.inr (.inr (.inl cfg.1))), setReg hB' (mkR cfg.2 B_M M.b 0) (liftReg rD) bit), buf) =
                .inr ((e (.inr (.inl next)), mkR (setReg (regCap_pos M.d M.b n) cfg.2 rD bit) B_M M.b 0), buf) := by
              apply hstep'; simp only [manyOneToLLStep, hs, evalRegOp]
              exact congrArg (fun rf => Sum.inr ((e (.inr (.inl next)), rf), buf)) (hmod2 _ _ _ _ _ _)
            exact .step s1 (.step s2 (.refl _))
          | binOp op rD rA rB next =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            set v := evalRegOp op (cfg.2 rA).val (cfg.2 rB).val
            have s1 : stepLog none B M' x ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M M.b 0), buf) =
                .inr ((e (.inr (.inr (.inl cfg.1))), setReg hB' (mkR cfg.2 B_M M.b 0) (liftReg rD) v), buf) := by
              apply hstep'; simp only [manyOneToLLStep, hs, hmk_lift]; rfl
            have s2 : stepLog none B M' x
                ((e (.inr (.inr (.inl cfg.1))), setReg hB' (mkR cfg.2 B_M M.b 0) (liftReg rD) v), buf) =
                .inr ((e (.inr (.inl next)), mkR (setReg (regCap_pos M.d M.b n) cfg.2 rD v) B_M M.b 0), buf) := by
              apply hstep'; simp only [manyOneToLLStep, hs, evalRegOp]
              exact congrArg (fun rf => Sum.inr ((e (.inr (.inl next)), rf), buf)) (hmod2 _ _ _ _ _ _)
            exact .step s1 (.step s2 (.refl _))
          | branchZero r onZ onNZ =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            have s1 : stepLog none B M' x ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M M.b 0), buf) =
                .inr ((e (.inr (.inl (if (cfg.2 r).val = 0 then onZ else onNZ))), mkR cfg.2 B_M M.b 0), buf) := by
              apply hstep'; simp only [manyOneToLLStep, hs, hmk_lift]; split_ifs <;> rfl
            exact reachesLog_single s1
          | branchLt rA rB onLt onGe =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            have s1 : stepLog none B M' x ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M M.b 0), buf) =
                .inr ((e (.inr (.inl (if (cfg.2 rA).val < (cfg.2 rB).val then onLt else onGe))),
                  mkR cfg.2 B_M M.b 0), buf) := by
              apply hstep'; simp only [manyOneToLLStep, hs, hmk_lift]; split_ifs <;> rfl
            exact reachesLog_single s1
          | emitBit r next =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            have s1 : stepLog none B M' x ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M M.b 0), buf) =
                .inr ((e (.inr (.inl next)), mkR cfg.2 B_M M.b 0),
                  appendBuf none buf (some (decide ((cfg.2 r).val ≠ 0)))) := by
              apply hstep'; simp [manyOneToLLStep, hs, hmk_lift]
            have hdec : (!decide ((cfg.2 r).val = 0)) = decide ((cfg.2 r).val ≠ 0) := by
              by_cases h0 : (cfg.2 r).val = 0 <;> simp [h0]
            rw [hdec]; exact reachesLog_single s1
          | emitConst bit next =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            have s1 : stepLog none B M' x ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M M.b 0), buf) =
                .inr ((e (.inr (.inl next)), mkR cfg.2 B_M M.b 0), appendBuf none buf (some bit)) := by
              apply hstep'; simp only [manyOneToLLStep, hs]
            exact reachesLog_single s1
        exact ⟨st, reachesLog_trans hreach1 hr, hh⟩
  obtain ⟨st, hr, hh⟩ := hsim (cfgCount M n) (initCfg M n) [] ans (f x) hans
  have hfull : ReachesLog none B M' x (initCfg M' n, []) st := by
    rw [hinit_eq]; exact reachesLog_trans hstart hr
  rw [← hAB x] at hh
  exact runLL_of_reaches_halt x hfull hh

/-- Any language logspace many-one reducible to `singletonTrue` lies in `InL`. -/
theorem redManyOneL_singletonTrue_inL {A : Word → Bool} (h : RedManyOneL A singletonTrue) :
    InL A :=
  redTuringLLL_singletonTrue_inL (redManyOneL_to_redTuringLLL h)

private def fin6SumEquiv (a b c d e f : Nat) :
    Fin a ⊕ Fin b ⊕ Fin c ⊕ Fin d ⊕ Fin e ⊕ Fin f ≃ Fin (a + (b + (c + (d + (e + f))))) :=
  (Equiv.sumCongr (Equiv.refl (Fin a))
    ((Equiv.sumCongr (Equiv.refl (Fin b)) (fin4SumEquiv c d e f)).trans
      (sumFinEquiv b (c + (d + (e + f)))))).trans
    (sumFinEquiv a (b + (c + (d + (e + f)))))

/-- Control-state space for `rstToLLMachine M`: 14 startup states computing `rOne`, `rCap`, and
`rMod`, plus 5 tagged per-state phases (`exec`, `modAfter`, `emitDo`, `incCur`, `resetCur`). -/
private abbrev RSTToLLState14 (Q : Nat) :=
  Fin 14 ⊕ Fin Q ⊕ Fin Q ⊕ Fin Q ⊕ Fin Q ⊕ Fin Q

private def rstToLLStep14 (M : RSTOracleMachine) :
    RSTToLLState14 M.base.Q → LogInstrS (RSTToLLState14 M.base.Q) (M.base.R + 5)
  | .inl i =>
    let rMod : Fin (M.base.R + 5) := ⟨M.base.R, by omega⟩
    let rCap : Fin (M.base.R + 5) := ⟨M.base.R + 1, by omega⟩
    let rOne : Fin (M.base.R + 5) := ⟨M.base.R + 3, by omega⟩
    let rTmp : Fin (M.base.R + 5) := ⟨M.base.R + 4, by omega⟩
    match i.val with
    | 0 => .loadConst rOne 1 (.inl ⟨1, by omega⟩)
    | 1 => .loadLen rMod (.inl ⟨2, by omega⟩)
    | 2 => .binOp .add rMod rMod rOne (.inl ⟨3, by omega⟩)
    | 3 => .binOp .log2 rCap rMod rOne (.inl ⟨4, by omega⟩)
    | 4 => .loadConst rTmp M.qC (.inl ⟨5, by omega⟩)
    | 5 => .binOp .mul rCap rCap rTmp (.inl ⟨6, by omega⟩)
    | 6 => .loadConst rTmp M.qB (.inl ⟨7, by omega⟩)
    | 7 => .binOp .add rCap rCap rTmp (.inl ⟨8, by omega⟩)
    | 8 => .binOp .log2 rMod rMod rOne (.inl ⟨9, by omega⟩)
    | 9 => .loadConst rTmp M.base.d (.inl ⟨10, by omega⟩)
    | 10 => .binOp .mul rMod rMod rTmp (.inl ⟨11, by omega⟩)
    | 11 => .loadConst rTmp M.base.b (.inl ⟨12, by omega⟩)
    | 12 => .binOp .add rMod rMod rTmp (.inl ⟨13, by omega⟩)
    | _ => .binOp .pow2 rMod rMod rOne (.inr (.inl M.base.init))
  | .inr (.inl q) =>
    let rCap : Fin (M.base.R + 5) := ⟨M.base.R + 1, by omega⟩
    let rCur : Fin (M.base.R + 5) := ⟨M.base.R + 2, by omega⟩
    let modS : RSTToLLState14 M.base.Q := .inr (.inr (.inl q))
    let emitS : RSTToLLState14 M.base.Q := .inr (.inr (.inr (.inl q)))
    let rstS : RSTToLLState14 M.base.Q := .inr (.inr (.inr (.inr (.inr q))))
    match M.base.step q with
    | .halt r => .halt (liftReg r)
    | .loadConst r v _ => .loadConst (liftReg r) v modS
    | .loadLen r _ => .loadLen (liftReg r) modS
    | .readInput rD rI _ => .readInput (liftReg rD) (liftReg rI) modS
    | .binOp op rD rA rB _ => .binOp op (liftReg rD) (liftReg rA) (liftReg rB) modS
    | .branchZero r onZ onNZ => .branchZero (liftReg r) (.inr (.inl onZ)) (.inr (.inl onNZ))
    | .branchLt rA rB onLt onGe =>
      .branchLt (liftReg rA) (liftReg rB) (.inr (.inl onLt)) (.inr (.inl onGe))
    | .emitBit _ next => .branchLt rCur rCap emitS (.inr (.inl next))
    | .emitConst _ next => .branchLt rCur rCap emitS (.inr (.inl next))
    | .queryOracle rD _ => .queryOracle (liftReg rD) rstS
  | .inr (.inr (.inl q)) =>
    let rMod : Fin (M.base.R + 5) := ⟨M.base.R, by omega⟩
    match M.base.step q with
    | .loadConst r _ next => .binOp .mod (liftReg r) (liftReg r) rMod (.inr (.inl next))
    | .loadLen r next => .binOp .mod (liftReg r) (liftReg r) rMod (.inr (.inl next))
    | .readInput rD _ next => .binOp .mod (liftReg rD) (liftReg rD) rMod (.inr (.inl next))
    | .binOp _ rD _ _ next => .binOp .mod (liftReg rD) (liftReg rD) rMod (.inr (.inl next))
    | .queryOracle rD next => .binOp .mod (liftReg rD) (liftReg rD) rMod (.inr (.inl next))
    | _ => .halt rMod
  | .inr (.inr (.inr (.inl q))) =>
    let incS : RSTToLLState14 M.base.Q := .inr (.inr (.inr (.inr (.inl q))))
    match M.base.step q with
    | .emitBit r _ => .emitBit (liftReg r) incS
    | .emitConst bit _ => .emitConst bit incS
    | _ => .halt ⟨M.base.R, by omega⟩
  | .inr (.inr (.inr (.inr (.inl q)))) =>
    let rCur : Fin (M.base.R + 5) := ⟨M.base.R + 2, by omega⟩
    let rOne : Fin (M.base.R + 5) := ⟨M.base.R + 3, by omega⟩
    match M.base.step q with
    | .emitBit _ next => .binOp .add rCur rCur rOne (.inr (.inl next))
    | .emitConst _ next => .binOp .add rCur rCur rOne (.inr (.inl next))
    | _ => .halt rOne
  | .inr (.inr (.inr (.inr (.inr q)))) =>
    let rCur : Fin (M.base.R + 5) := ⟨M.base.R + 2, by omega⟩
    .loadConst rCur 0 (.inr (.inr (.inl q)))

/-- Compiles any Ruzzo–Simon–Tompa oracle machine `M` into an equivalent Ladner–Lynch oracle
machine by explicitly tracking the `O(log |x|)` query-length cap `rstQueryBound M.qC M.qB |x|`
in work registers and gating every write-only emission. -/
def rstToLLMachine (M : RSTOracleMachine) : LLOracleMachine :=
  LogMachine.ofEquiv
    (Q := 14 + (M.base.Q + (M.base.Q + (M.base.Q + (M.base.Q + M.base.Q))))) (by omega)
    (R := M.base.R + 5) (by omega)
    (max M.base.d 1) (M.base.b + M.base.d + M.qC + M.qB + 4)
    (fin6SumEquiv 14 M.base.Q M.base.Q M.base.Q M.base.Q M.base.Q)
    (.inl ⟨0, by omega⟩)
    (rstToLLStep14 M)

/-- Every Ruzzo–Simon–Tompa logspace Turing reduction is a Ladner–Lynch logspace Turing reduction
(`≤_T^{RST-L} ⊆ ≤_T^{LL-L}`). -/
theorem redTuringRSTL_to_redTuringLLL {A B : Word → Bool} (h : RedTuringRSTL A B) :
    RedTuringLLL A B := by
  obtain ⟨M, hM⟩ := h
  refine ⟨rstToLLMachine M, fun x => ?_⟩
  unfold rstToLLMachine
  let e := fin6SumEquiv 14 M.base.Q M.base.Q M.base.Q M.base.Q M.base.Q
  let n := x.length
  let L := Nat.log 2 (n + 1)
  let cap := rstQueryBound M.qC M.qB n
  let B_M := regCap M.base.d M.base.b n
  let d' := max M.base.d 1
  let b' := M.base.b + M.base.d + M.qC + M.qB + 4
  let B' := regCap d' b' n
  let M' : LLOracleMachine := LogMachine.ofEquiv
    (Q := 14 + (M.base.Q + (M.base.Q + (M.base.Q + (M.base.Q + M.base.Q))))) (by omega)
    (R := M.base.R + 5) (by omega)
    d' b' e (.inl ⟨0, by omega⟩) (rstToLLStep14 M)
  change runLL B M' x = some (A x)
  have hstep' := stepLog_ofEquiv_inr (by omega) (by omega) d' b'
    e (.inl ⟨0, by omega⟩) (rstToLLStep14 M) none B x
  have hB' : 0 < regCap d' b' x.length := regCap_pos d' b' x.length
  have hd_le : M.base.d ≤ d' := le_max_left _ _
  have h1_le : 1 ≤ d' := le_max_right _ _
  have hn1 : n + 1 < B' := by
    unfold B' regCap
    have hexp : L + 1 ≤ d' * L + b' := by
      have : L ≤ d' * L := Nat.le_mul_of_pos_left L (by omega); dsimp [b']; omega
    exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega) (n + 1))
      (Nat.pow_le_pow_right (by omega) hexp)
  have hlog_lt : L < B' := lt_trans (Nat.log_lt_self 2 (Nat.succ_ne_zero n)) hn1
  have hBM_exp : M.base.d * L + M.base.b + 1 ≤ d' * L + b' := by
    have : M.base.d * L ≤ d' * L := Nat.mul_le_mul_right L hd_le
    dsimp [b']; omega
  have hB_lt : B_M < B' := by
    unfold B_M B' regCap
    exact Nat.pow_lt_pow_right (by omega) (by dsimp [L] at hBM_exp; omega)
  have hB_dvd : B_M ∣ B' :=
    regCap_dvd_of_le (by dsimp [L] at hBM_exp; omega)
  have hcap_lt : cap + 1 < B' := by
    have hqC : M.qC < 2 ^ M.qC := Nat.lt_two_pow_self
    have hL2 : L < 2 ^ L := Nat.lt_two_pow_self
    have hqB : M.qB < 2 ^ M.qB := Nat.lt_two_pow_self
    have hmul : M.qC * L < 2 ^ (L + M.qC) := by
      have h1 : M.qC * L ≤ 2 ^ M.qC * 2 ^ L - 1 := by
        have hpos : 0 < 2 ^ M.qC * 2 ^ L := Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow
        have hlt : M.qC * L < 2 ^ M.qC * 2 ^ L := by
          calc M.qC * L ≤ M.qC * (2 ^ L - 1) := Nat.mul_le_mul_left _ (by omega)
            _ < 2 ^ M.qC * 2 ^ L := by
              have h2 : M.qC * (2 ^ L - 1) ≤ (2 ^ M.qC - 1) * 2 ^ L := by
                have := Nat.mul_le_mul (show M.qC ≤ 2 ^ M.qC - 1 by omega) (show 2 ^ L - 1 ≤ 2 ^ L by omega)
                exact this
              have h3 : (2 ^ M.qC - 1) * 2 ^ L < 2 ^ M.qC * 2 ^ L :=
                Nat.mul_lt_mul_of_pos_right (by have : 1 ≤ 2 ^ M.qC := Nat.one_le_two_pow; omega)
                  (Nat.pow_pos (by decide : 0 < 2))
              omega
        omega
      rw [← pow_add, Nat.add_comm] at h1
      have : 1 ≤ 2 ^ (L + M.qC) := Nat.one_le_two_pow; omega
    have hsum : M.qC * L + M.qB + 1 < 2 ^ (L + M.qC + M.qB + 3) := by
      have h1 : 2 ^ (L + M.qC) ≤ 2 ^ (L + M.qC + M.qB + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ M.qB ≤ 2 ^ (L + M.qC + M.qB + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 2 ^ (L + M.qC + M.qB + 1) + 2 ^ (L + M.qC + M.qB + 1) =
          2 ^ (L + M.qC + M.qB + 2) := by rw [pow_succ]; ring
      have h4 : 2 ^ (L + M.qC + M.qB + 2) + 2 ^ (L + M.qC + M.qB + 2) =
          2 ^ (L + M.qC + M.qB + 3) := by rw [pow_succ]; ring
      have h5 : 1 ≤ 2 ^ (L + M.qC + M.qB + 2) := Nat.one_le_two_pow
      omega
    have hexp : L + M.qC + M.qB + 3 ≤ d' * L + b' := by
      have : L ≤ d' * L := Nat.le_mul_of_pos_left L (by omega); dsimp [b']; omega
    unfold cap rstQueryBound B' regCap
    exact lt_of_lt_of_le hsum (Nat.pow_le_pow_right (by omega) hexp)
  have hqC_lt : M.qC < B' :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by dsimp [b']; omega))
  have hqB_lt : M.qB < B' :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by dsimp [b']; omega))
  have hd_lt : M.base.d < B' :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by dsimp [b']; omega))
  have hb_lt : M.base.b < B' :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by dsimp [b']; omega))
  have he_lt : M.base.d * L + M.base.b < B' := lt_trans Nat.lt_two_pow_self hB_lt
  have h1_lt : 1 < B' := lt_of_le_of_lt (by omega) hn1
  have htr : ∃ out, runStepsRST B M x (cfgCount M.base n * cfgCount M.base n)
      (initCfg M.base n, []) = some (A x, out) := by
    have hx := hM x; unfold runRST at hx
    cases hr : runStepsRST B M x (cfgCount M.base n * cfgCount M.base n) (initCfg M.base n, []) with
    | none => rw [hr] at hx; simp at hx
    | some p =>
      rcases p with ⟨a, w⟩
      rw [hr] at hx; simp only [Option.map_some, Option.some.injEq] at hx
      exact ⟨w, by rw [hx]⟩
  obtain ⟨out, hout⟩ := htr
  let mkR : RegFile M.base.R B_M → Nat → Nat → Nat → Nat → Nat → RegFile (M.base.R + 5) (regCap d' b' x.length) :=
    fun rf vM vC vK v1 vT i =>
      if hi : i.val < M.base.R then ⟨(rf ⟨i.val, hi⟩).val, lt_trans (rf ⟨i.val, hi⟩).isLt hB_lt⟩
      else if i.val = M.base.R then ⟨vM % B', Nat.mod_lt _ hB'⟩
      else if i.val = M.base.R + 1 then ⟨vC % B', Nat.mod_lt _ hB'⟩
      else if i.val = M.base.R + 2 then ⟨vK % B', Nat.mod_lt _ hB'⟩
      else if i.val = M.base.R + 3 then ⟨v1 % B', Nat.mod_lt _ hB'⟩
      else ⟨vT % B', Nat.mod_lt _ hB'⟩
  have hmk_lift : ∀ rf vM vC vK v1 vT (r : Fin M.base.R),
      (mkR rf vM vC vK v1 vT (liftReg r)).val = (rf r).val := by
    intro rf vM vC vK v1 vT r; simp [mkR, liftReg, r.isLt]
  have hmk_mod : ∀ rf vM vC vK v1 vT (h : M.base.R < M.base.R + 5),
      (mkR rf vM vC vK v1 vT ⟨M.base.R, h⟩).val = vM % B' := by
    intro rf vM vC vK v1 vT h; simp [mkR]
  have hmk_cap : ∀ rf vM vC vK v1 vT (h : M.base.R + 1 < M.base.R + 5),
      (mkR rf vM vC vK v1 vT ⟨M.base.R + 1, h⟩).val = vC % B' := by
    intro rf vM vC vK v1 vT h
    have h1 : ¬ (M.base.R + 1 < M.base.R) := by omega
    simp [mkR, h1]
  have hmk_cur : ∀ rf vM vC vK v1 vT (h : M.base.R + 2 < M.base.R + 5),
      (mkR rf vM vC vK v1 vT ⟨M.base.R + 2, h⟩).val = vK % B' := by
    intro rf vM vC vK v1 vT h
    have h1 : ¬ (M.base.R + 2 < M.base.R) := by omega
    simp [mkR, h1]
  have hmk_one : ∀ rf vM vC vK v1 vT (h : M.base.R + 3 < M.base.R + 5),
      (mkR rf vM vC vK v1 vT ⟨M.base.R + 3, h⟩).val = v1 % B' := by
    intro rf vM vC vK v1 vT h
    have h1 : ¬ (M.base.R + 3 < M.base.R) := by omega
    simp [mkR, h1]
  have hmk_tmp : ∀ rf vM vC vK v1 vT (h : M.base.R + 4 < M.base.R + 5),
      (mkR rf vM vC vK v1 vT ⟨M.base.R + 4, h⟩).val = vT % B' := by
    intro rf vM vC vK v1 vT h
    have h1 : ¬ (M.base.R + 4 < M.base.R) := by omega
    simp [mkR, h1]
  have hset_extra :
      (∀ rf vM vC vK v1 vT v (h : M.base.R < M.base.R + 5) (hp : 0 < regCap d' b' x.length),
        setReg hp (mkR rf vM vC vK v1 vT) ⟨M.base.R, h⟩ v = mkR rf v vC vK v1 vT) ∧
      (∀ rf vM vC vK v1 vT v (h : M.base.R + 1 < M.base.R + 5) (hp : 0 < regCap d' b' x.length),
        setReg hp (mkR rf vM vC vK v1 vT) ⟨M.base.R + 1, h⟩ v = mkR rf vM v vK v1 vT) ∧
      (∀ rf vM vC vK v1 vT v (h : M.base.R + 2 < M.base.R + 5) (hp : 0 < regCap d' b' x.length),
        setReg hp (mkR rf vM vC vK v1 vT) ⟨M.base.R + 2, h⟩ v = mkR rf vM vC v v1 vT) ∧
      (∀ rf vM vC vK v1 vT v (h : M.base.R + 3 < M.base.R + 5) (hp : 0 < regCap d' b' x.length),
        setReg hp (mkR rf vM vC vK v1 vT) ⟨M.base.R + 3, h⟩ v = mkR rf vM vC vK v vT) ∧
      (∀ rf vM vC vK v1 vT v (h : M.base.R + 4 < M.base.R + 5) (hp : 0 < regCap d' b' x.length),
        setReg hp (mkR rf vM vC vK v1 vT) ⟨M.base.R + 4, h⟩ v = mkR rf vM vC vK v1 v) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro rf vM vC vK v1 vT v h hp; funext i; apply Fin.ext
      by_cases h0 : i = ⟨M.base.R, h⟩
      · subst h0; simp [setReg, mkR, B', n]
      · have hne : i.val ≠ M.base.R := fun he => h0 (Fin.ext he)
        simp [setReg, mkR, h0, hne]
    · intro rf vM vC vK v1 vT v h hp; funext i; apply Fin.ext
      by_cases h0 : i = ⟨M.base.R + 1, h⟩
      · subst h0
        have h1 : ¬ (M.base.R + 1 < M.base.R) := by omega
        simp [setReg, mkR, h1, B', n]
      · have hne : i.val ≠ M.base.R + 1 := fun he => h0 (Fin.ext he)
        simp [setReg, mkR, h0, hne]
    · intro rf vM vC vK v1 vT v h hp; funext i; apply Fin.ext
      by_cases h0 : i = ⟨M.base.R + 2, h⟩
      · subst h0
        have h1 : ¬ (M.base.R + 2 < M.base.R) := by omega
        simp [setReg, mkR, h1, B', n]
      · have hne : i.val ≠ M.base.R + 2 := fun he => h0 (Fin.ext he)
        simp [setReg, mkR, h0, hne]
    · intro rf vM vC vK v1 vT v h hp; funext i; apply Fin.ext
      by_cases h0 : i = ⟨M.base.R + 3, h⟩
      · subst h0
        have h1 : ¬ (M.base.R + 3 < M.base.R) := by omega
        simp [setReg, mkR, h1, B', n]
      · have hne : i.val ≠ M.base.R + 3 := fun he => h0 (Fin.ext he)
        simp [setReg, mkR, h0, hne]
    · intro rf vM vC vK v1 vT v h hp; funext i; apply Fin.ext
      by_cases h0 : i = ⟨M.base.R + 4, h⟩
      · subst h0
        have h1 : ¬ (M.base.R + 4 < M.base.R) := by omega
        simp [setReg, mkR, h1, B', n]
      · have hlt : i.val < M.base.R + 5 := i.isLt
        by_cases h1 : i.val < M.base.R
        · simp [setReg, mkR, h0, h1]
        · by_cases h2 : i.val = M.base.R
          · simp [setReg, mkR, h0, h2]
          · by_cases h3 : i.val = M.base.R + 1
            · simp [setReg, mkR, h0, h3]
            · by_cases h4 : i.val = M.base.R + 2
              · simp [setReg, mkR, h0, h4]
              · have h5 : i.val = M.base.R + 3 := by
                  have hne : i.val ≠ M.base.R + 4 := fun he => h0 (Fin.ext he)
                  omega
                simp [setReg, mkR, h0, h5]
  obtain ⟨hsetM, hsetC, hsetK, hset1, hsetT⟩ := hset_extra
  let rf0 := (initCfg M.base n).2
  have hinit_eq : (initCfg M' n, ([] : Word)) = ((e (.inl ⟨0, by omega⟩), mkR rf0 0 0 0 0 0), []) := by
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext i; apply Fin.ext; simp [initCfg, mkR, rf0]
  have hstart : ReachesLog none B M' x ((e (.inl ⟨0, by omega⟩), mkR rf0 0 0 0 0 0), [])
      ((e (.inr (.inl M.base.init)), mkR rf0 B_M cap 0 1 M.base.b), []) := by
    have s0 : stepLog none B M' x ((e (.inl ⟨0, by omega⟩), mkR rf0 0 0 0 0 0), []) =
        .inr ((e (.inl ⟨1, by omega⟩), mkR rf0 0 0 0 1 0), []) := by
      apply hstep'; simp [rstToLLStep14, hset1]
    have s1 : stepLog none B M' x ((e (.inl ⟨1, by omega⟩), mkR rf0 0 0 0 1 0), []) =
        .inr ((e (.inl ⟨2, by omega⟩), mkR rf0 n 0 0 1 0), []) := by
      apply hstep'; simp [rstToLLStep14, hsetM, n]
    have s2 : stepLog none B M' x ((e (.inl ⟨2, by omega⟩), mkR rf0 n 0 0 1 0), []) =
        .inr ((e (.inl ⟨3, by omega⟩), mkR rf0 (n + 1) 0 0 1 0), []) := by
      apply hstep'
      simp [rstToLLStep14, hmk_mod, hmk_one, hsetM, evalRegOp,
        Nat.mod_eq_of_lt (show n < B' by omega), Nat.mod_eq_of_lt h1_lt]
    have s3 : stepLog none B M' x ((e (.inl ⟨3, by omega⟩), mkR rf0 (n + 1) 0 0 1 0), []) =
        .inr ((e (.inl ⟨4, by omega⟩), mkR rf0 (n + 1) L 0 1 0), []) := by
      apply hstep'
      simp [rstToLLStep14, hmk_mod, hsetC, evalRegOp, Nat.mod_eq_of_lt hn1, L]
    have s4 : stepLog none B M' x ((e (.inl ⟨4, by omega⟩), mkR rf0 (n + 1) L 0 1 0), []) =
        .inr ((e (.inl ⟨5, by omega⟩), mkR rf0 (n + 1) L 0 1 M.qC), []) := by
      apply hstep'; simp [rstToLLStep14, hsetT]
    have hmulq : M.qC * L < B' := by
      have h1 : M.qC * L ≤ cap := by unfold cap rstQueryBound; exact Nat.le_add_right _ _
      omega
    have s5 : stepLog none B M' x ((e (.inl ⟨5, by omega⟩), mkR rf0 (n + 1) L 0 1 M.qC), []) =
        .inr ((e (.inl ⟨6, by omega⟩), mkR rf0 (n + 1) (M.qC * L) 0 1 M.qC), []) := by
      apply hstep'
      simp [rstToLLStep14, hmk_cap, hmk_tmp, hsetC, evalRegOp,
        Nat.mod_eq_of_lt hlog_lt, Nat.mod_eq_of_lt hqC_lt, Nat.mul_comm]
    have s6 : stepLog none B M' x
        ((e (.inl ⟨6, by omega⟩), mkR rf0 (n + 1) (M.qC * L) 0 1 M.qC), []) =
        .inr ((e (.inl ⟨7, by omega⟩), mkR rf0 (n + 1) (M.qC * L) 0 1 M.qB), []) := by
      apply hstep'; simp [rstToLLStep14, hsetT]
    have s7 : stepLog none B M' x
        ((e (.inl ⟨7, by omega⟩), mkR rf0 (n + 1) (M.qC * L) 0 1 M.qB), []) =
        .inr ((e (.inl ⟨8, by omega⟩), mkR rf0 (n + 1) cap 0 1 M.qB), []) := by
      apply hstep'
      simp only [rstToLLStep14, hmk_cap, hmk_tmp, hsetC, evalRegOp,
        Nat.mod_eq_of_lt hmulq, Nat.mod_eq_of_lt hqB_lt]
      rfl
    have s8 : stepLog none B M' x ((e (.inl ⟨8, by omega⟩), mkR rf0 (n + 1) cap 0 1 M.qB), []) =
        .inr ((e (.inl ⟨9, by omega⟩), mkR rf0 L cap 0 1 M.qB), []) := by
      apply hstep'
      simp [rstToLLStep14, hmk_mod, hsetM, evalRegOp, Nat.mod_eq_of_lt hn1, L]
    have s9 : stepLog none B M' x ((e (.inl ⟨9, by omega⟩), mkR rf0 L cap 0 1 M.qB), []) =
        .inr ((e (.inl ⟨10, by omega⟩), mkR rf0 L cap 0 1 M.base.d), []) := by
      apply hstep'; simp [rstToLLStep14, hsetT]
    have hmuld : M.base.d * L < B' := lt_of_le_of_lt (Nat.le_add_right _ _) he_lt
    have s10 : stepLog none B M' x ((e (.inl ⟨10, by omega⟩), mkR rf0 L cap 0 1 M.base.d), []) =
        .inr ((e (.inl ⟨11, by omega⟩), mkR rf0 (M.base.d * L) cap 0 1 M.base.d), []) := by
      apply hstep'
      simp [rstToLLStep14, hmk_mod, hmk_tmp, hsetM, evalRegOp,
        Nat.mod_eq_of_lt hlog_lt, Nat.mod_eq_of_lt hd_lt, Nat.mul_comm]
    have s11 : stepLog none B M' x
        ((e (.inl ⟨11, by omega⟩), mkR rf0 (M.base.d * L) cap 0 1 M.base.d), []) =
        .inr ((e (.inl ⟨12, by omega⟩), mkR rf0 (M.base.d * L) cap 0 1 M.base.b), []) := by
      apply hstep'; simp [rstToLLStep14, hsetT]
    have s12 : stepLog none B M' x
        ((e (.inl ⟨12, by omega⟩), mkR rf0 (M.base.d * L) cap 0 1 M.base.b), []) =
        .inr ((e (.inl ⟨13, by omega⟩), mkR rf0 (M.base.d * L + M.base.b) cap 0 1 M.base.b), []) := by
      apply hstep'
      simp [rstToLLStep14, hmk_mod, hmk_tmp, hsetM, evalRegOp,
        Nat.mod_eq_of_lt hmuld, Nat.mod_eq_of_lt hb_lt]
    have s13 : stepLog none B M' x
        ((e (.inl ⟨13, by omega⟩), mkR rf0 (M.base.d * L + M.base.b) cap 0 1 M.base.b), []) =
        .inr ((e (.inr (.inl M.base.init)), mkR rf0 B_M cap 0 1 M.base.b), []) := by
      apply hstep'
      simp only [rstToLLStep14, hmk_mod, hsetM, evalRegOp, Nat.mod_eq_of_lt he_lt]
      rfl
    exact .step s0 (.step s1 (.step s2 (.step s3 (.step s4 (.step s5 (.step s6
      (.step s7 (.step s8 (.step s9 (.step s10 (.step s11 (.step s12 (.step s13 (.refl _))))))))))))))
  have hmod2 : ∀ (rf : RegFile M.base.R B_M) (vK : Nat) (r : Fin M.base.R) (v : Nat)
      (h : M.base.R < M.base.R + 5) (hp1 hp2 : 0 < regCap d' b' x.length),
      setReg hp1 (setReg hp2 (mkR rf B_M cap vK 1 M.base.b) (liftReg r) v) (liftReg r)
        (((setReg hp2 (mkR rf B_M cap vK 1 M.base.b) (liftReg r) v) (liftReg r)).val %
          ((setReg hp2 (mkR rf B_M cap vK 1 M.base.b) (liftReg r) v) ⟨M.base.R, h⟩).val) =
      mkR (setReg (regCap_pos M.base.d M.base.b n) rf r v) B_M cap vK 1 M.base.b := by
    intro rf vK r v h hp1 hp
    have hpeq : hp1 = hp := rfl; subst hp1
    have hne_mod : liftReg (k := 5) r ≠ ⟨M.base.R, h⟩ := fun he => by
      have := congrArg Fin.val he; simp [liftReg] at this; omega
    have hrmod : ((setReg hp (mkR rf B_M cap vK 1 M.base.b) (liftReg r) v) ⟨M.base.R, h⟩).val = B_M := by
      simp only [setReg, hne_mod.symm, ↓reduceIte, hmk_mod, Nat.mod_eq_of_lt hB_lt]
    have hrv : ((setReg hp (mkR rf B_M cap vK 1 M.base.b) (liftReg r) v) (liftReg r)).val = v % B' := by
      simp [setReg, B', n]
    rw [hrmod, hrv, mod_after_setReg hB_dvd v]
    funext i; apply Fin.ext
    by_cases hi : i = liftReg r
    · subst hi
      simp only [setReg, ↓reduceIte, mkR, liftReg, r.isLt, ↓reduceDIte]
      exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt v (regCap_pos M.base.d M.base.b n)) hB_lt)
    · by_cases hlt : i.val < M.base.R
      · have hne' : (⟨i.val, hlt⟩ : Fin M.base.R) ≠ r :=
          fun he => hi (Fin.ext (by simpa [liftReg] using congrArg Fin.val he))
        simp [setReg, mkR, hi, hlt, hne']
      · simp [setReg, mkR, hi, hlt]
  have hsim : ∀ k (cfg : LogCfg M.base n) (buf : Word) (a : Bool) (w : Word),
      buf.length ≤ cap →
      runStepsRST B M x k (cfg, buf) = some (a, w) →
      ∃ st : LogState M' n,
        ReachesLog none B M' x
          ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) st ∧
        stepLog none B M' x st = .inl a := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ h; simp [runStepsLog] at h
    | succ k ih =>
      intro cfg buf a w hbuf hrun
      simp only [runStepsLog, stepLog] at hrun
      cases hc : classifyStep M.base x cfg with
      | halt b =>
        simp only [hc, Option.some.injEq, Prod.mk.injEq] at hrun
        rcases hrun with ⟨rfl, rfl⟩
        have hstep_halt : ∃ r, M.base.step cfg.1 = .halt r ∧ decide ((cfg.2 r).val ≠ 0) = b := by
          unfold classifyStep at hc
          cases hs : M.base.step cfg.1 <;> rw [hs] at hc <;> try cases hc
          exact ⟨_, rfl, rfl⟩
        obtain ⟨r, hr, hrb⟩ := hstep_halt
        refine ⟨_, .refl _, ?_⟩
        apply stepLog_ofEquiv_inl; simp [rstToLLStep14, hr, hmk_lift, hrb]
      | query cY cN =>
        simp only [hc] at hrun
        obtain ⟨st, hr, hh⟩ := ih (if B buf then cY else cN) [] a w (by simp) hrun
        have hstep_q : ∃ rD next, M.base.step cfg.1 = .queryOracle rD next ∧
            cY = (next, setReg (regCap_pos M.base.d M.base.b n) cfg.2 rD 1) ∧
            cN = (next, setReg (regCap_pos M.base.d M.base.b n) cfg.2 rD 0) := by
          unfold classifyStep at hc
          cases hs : M.base.step cfg.1 <;> simp [hs] at hc
          exact ⟨_, _, rfl, hc.1.symm, hc.2.symm⟩
        obtain ⟨rD, next, hq, hcY, hcN⟩ := hstep_q
        set v := if B buf then 1 else 0
        have hnext_eq : (if B buf then cY else cN) =
            (next, setReg (regCap_pos M.base.d M.base.b n) cfg.2 rD v) := by
          cases hB : B buf <;> simp [hB, v, hcY, hcN]
        have s1 : stepLog none B M' x
            ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) =
            .inr ((e (.inr (.inr (.inr (.inr (.inr cfg.1))))),
              setReg hB' (mkR cfg.2 B_M cap buf.length 1 M.base.b) (liftReg rD) v), []) := by
          apply hstep'; simp only [rstToLLStep14, hq]; rfl
        have hcomm : ∀ (h : M.base.R + 2 < M.base.R + 5) (hp1 hp2 : 0 < regCap d' b' x.length),
            setReg hp1 (setReg hp2 (mkR cfg.2 B_M cap buf.length 1 M.base.b) (liftReg rD) v) ⟨M.base.R + 2, h⟩ 0 =
            setReg hp2 (mkR cfg.2 B_M cap 0 1 M.base.b) (liftReg rD) v := by
          intro h hp hp2
          have hpeq : hp2 = hp := rfl; subst hpeq
          funext i; apply Fin.ext
          have hne : liftReg (k := 5) rD ≠ ⟨M.base.R + 2, h⟩ := fun he => by
            have := congrArg Fin.val he; simp [liftReg] at this; omega
          by_cases h1 : i = ⟨M.base.R + 2, h⟩
          · subst h1
            have ha : ¬ (M.base.R + 2 < M.base.R) := by omega
            simp [setReg, mkR, hne.symm, ha]
          · by_cases h2 : i = liftReg rD
            · subst h2; simp [setReg, h1]
            · have hne2 : i.val ≠ M.base.R + 2 := fun he => h1 (Fin.ext he)
              simp [setReg, mkR, h1, h2, hne2]
        have s2 : stepLog none B M' x
            ((e (.inr (.inr (.inr (.inr (.inr cfg.1))))),
              setReg hB' (mkR cfg.2 B_M cap buf.length 1 M.base.b) (liftReg rD) v), []) =
            .inr ((e (.inr (.inr (.inl cfg.1))),
              setReg hB' (mkR cfg.2 B_M cap 0 1 M.base.b) (liftReg rD) v), []) := by
          apply hstep'; simp only [rstToLLStep14]
          exact congrArg (fun rf => Sum.inr ((e (.inr (.inr (.inl cfg.1))), rf), [])) (hcomm _ _ _)
        have s3 : stepLog none B M' x
            ((e (.inr (.inr (.inl cfg.1))),
              setReg hB' (mkR cfg.2 B_M cap 0 1 M.base.b) (liftReg rD) v), []) =
            .inr ((e (.inr (.inl next)),
              mkR (setReg (regCap_pos M.base.d M.base.b n) cfg.2 rD v) B_M cap 0 1 M.base.b), []) := by
          apply hstep'; simp only [rstToLLStep14, hq, evalRegOp]
          exact congrArg (fun rf => Sum.inr ((e (.inr (.inl next)), rf), [])) (hmod2 _ _ _ _ _ _ _)
        rw [hnext_eq] at hr
        exact ⟨st, .step s1 (.step s2 (.step s3 hr)), hh⟩
      | localStep nextCfg em? =>
        simp only [hc] at hrun
        have hbuf' : (appendBuf (some cap) buf em?).length ≤ cap := by
          cases em? with
          | none => simpa [appendBuf] using hbuf
          | some bit =>
            simp only [appendBuf]; split_ifs with hlt
            · simp only [List.length_append, List.length_singleton]; omega
            · exact hbuf
        obtain ⟨st, hr, hh⟩ := ih nextCfg (appendBuf (some cap) buf em?) a w hbuf' hrun
        have hreach1 : ReachesLog none B M' x
            ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M cap buf.length 1 M.base.b), buf)
            ((e (.inr (.inl nextCfg.1)), mkR nextCfg.2 B_M cap (appendBuf (some cap) buf em?).length 1 M.base.b),
              appendBuf (some cap) buf em?) := by
          unfold classifyStep at hc
          cases hs : M.base.step cfg.1 with
          | halt _ => simp [hs] at hc
          | queryOracle _ _ => simp [hs] at hc
          | loadConst r v next =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            have s1 : stepLog none B M' x
                ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) =
                .inr ((e (.inr (.inr (.inl cfg.1))),
                  setReg hB' (mkR cfg.2 B_M cap buf.length 1 M.base.b) (liftReg r) v), buf) := by
              apply hstep'; simp only [rstToLLStep14, hs]; rfl
            have s2 : stepLog none B M' x
                ((e (.inr (.inr (.inl cfg.1))),
                  setReg hB' (mkR cfg.2 B_M cap buf.length 1 M.base.b) (liftReg r) v), buf) =
                .inr ((e (.inr (.inl next)),
                  mkR (setReg (regCap_pos M.base.d M.base.b n) cfg.2 r v) B_M cap buf.length 1 M.base.b), buf) := by
              apply hstep'; simp only [rstToLLStep14, hs, evalRegOp]
              exact congrArg (fun rf => Sum.inr ((e (.inr (.inl next)), rf), buf)) (hmod2 _ _ _ _ _ _ _)
            exact .step s1 (.step s2 (.refl _))
          | loadLen r next =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            have s1 : stepLog none B M' x
                ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) =
                .inr ((e (.inr (.inr (.inl cfg.1))),
                  setReg hB' (mkR cfg.2 B_M cap buf.length 1 M.base.b) (liftReg r) n), buf) := by
              apply hstep'; simp only [rstToLLStep14, hs]; rfl
            have s2 : stepLog none B M' x
                ((e (.inr (.inr (.inl cfg.1))),
                  setReg hB' (mkR cfg.2 B_M cap buf.length 1 M.base.b) (liftReg r) n), buf) =
                .inr ((e (.inr (.inl next)),
                  mkR (setReg (regCap_pos M.base.d M.base.b n) cfg.2 r n) B_M cap buf.length 1 M.base.b), buf) := by
              apply hstep'; simp only [rstToLLStep14, hs, evalRegOp]
              exact congrArg (fun rf => Sum.inr ((e (.inr (.inl next)), rf), buf)) (hmod2 _ _ _ _ _ _ _)
            exact .step s1 (.step s2 (.refl _))
          | readInput rD rI next =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            set bit := match listGet? x (cfg.2 rI).val with | some true => 1 | _ => 0
            have s1 : stepLog none B M' x
                ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) =
                .inr ((e (.inr (.inr (.inl cfg.1))),
                  setReg hB' (mkR cfg.2 B_M cap buf.length 1 M.base.b) (liftReg rD) bit), buf) := by
              apply hstep'; simp only [rstToLLStep14, hs, hmk_lift]; rfl
            have s2 : stepLog none B M' x
                ((e (.inr (.inr (.inl cfg.1))),
                  setReg hB' (mkR cfg.2 B_M cap buf.length 1 M.base.b) (liftReg rD) bit), buf) =
                .inr ((e (.inr (.inl next)),
                  mkR (setReg (regCap_pos M.base.d M.base.b n) cfg.2 rD bit) B_M cap buf.length 1 M.base.b), buf) := by
              apply hstep'; simp only [rstToLLStep14, hs, evalRegOp]
              exact congrArg (fun rf => Sum.inr ((e (.inr (.inl next)), rf), buf)) (hmod2 _ _ _ _ _ _ _)
            exact .step s1 (.step s2 (.refl _))
          | binOp op rD rA rB next =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            set v := evalRegOp op (cfg.2 rA).val (cfg.2 rB).val
            have s1 : stepLog none B M' x
                ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) =
                .inr ((e (.inr (.inr (.inl cfg.1))),
                  setReg hB' (mkR cfg.2 B_M cap buf.length 1 M.base.b) (liftReg rD) v), buf) := by
              apply hstep'; simp only [rstToLLStep14, hs, hmk_lift]; rfl
            have s2 : stepLog none B M' x
                ((e (.inr (.inr (.inl cfg.1))),
                  setReg hB' (mkR cfg.2 B_M cap buf.length 1 M.base.b) (liftReg rD) v), buf) =
                .inr ((e (.inr (.inl next)),
                  mkR (setReg (regCap_pos M.base.d M.base.b n) cfg.2 rD v) B_M cap buf.length 1 M.base.b), buf) := by
              apply hstep'; simp only [rstToLLStep14, hs, evalRegOp]
              exact congrArg (fun rf => Sum.inr ((e (.inr (.inl next)), rf), buf)) (hmod2 _ _ _ _ _ _ _)
            exact .step s1 (.step s2 (.refl _))
          | branchZero r onZ onNZ =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            have s1 : stepLog none B M' x
                ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) =
                .inr ((e (.inr (.inl (if (cfg.2 r).val = 0 then onZ else onNZ))),
                  mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) := by
              apply hstep'; simp only [rstToLLStep14, hs, hmk_lift]; split_ifs <;> rfl
            exact reachesLog_single s1
          | branchLt rA rB onLt onGe =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            have s1 : stepLog none B M' x
                ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) =
                .inr ((e (.inr (.inl (if (cfg.2 rA).val < (cfg.2 rB).val then onLt else onGe))),
                  mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) := by
              apply hstep'; simp only [rstToLLStep14, hs, hmk_lift]; split_ifs <;> rfl
            exact reachesLog_single s1
          | emitBit r next =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            have hdec : (!decide ((cfg.2 r).val = 0)) = decide ((cfg.2 r).val ≠ 0) := by
              by_cases h0 : (cfg.2 r).val = 0 <;> simp [h0]
            rw [hdec]
            simp only [appendBuf]
            by_cases hlt : buf.length < cap
            · simp only [hlt, ↓reduceIte, List.length_append, List.length_singleton]
              have s1 : stepLog none B M' x
                  ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) =
                  .inr ((e (.inr (.inr (.inr (.inl cfg.1)))),
                    mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) := by
                apply hstep'
                simp only [rstToLLStep14, hs, hmk_cur, hmk_cap,
                  Nat.mod_eq_of_lt (show buf.length < B' by omega),
                  Nat.mod_eq_of_lt (show cap < B' by omega), hlt, ↓reduceIte]
              have s2 : stepLog none B M' x
                  ((e (.inr (.inr (.inr (.inl cfg.1)))),
                    mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) =
                  .inr ((e (.inr (.inr (.inr (.inr (.inl cfg.1))))),
                    mkR cfg.2 B_M cap buf.length 1 M.base.b),
                    buf ++ [decide ((cfg.2 r).val ≠ 0)]) := by
                apply hstep'; simp [rstToLLStep14, hs, hmk_lift, appendBuf]
              have s3 : stepLog none B M' x
                  ((e (.inr (.inr (.inr (.inr (.inl cfg.1))))),
                    mkR cfg.2 B_M cap buf.length 1 M.base.b),
                    buf ++ [decide ((cfg.2 r).val ≠ 0)]) =
                  .inr ((e (.inr (.inl next)),
                    mkR cfg.2 B_M cap (buf.length + 1) 1 M.base.b),
                    buf ++ [decide ((cfg.2 r).val ≠ 0)]) := by
                apply hstep'
                simp only [rstToLLStep14, hs, hmk_cur, hmk_one, evalRegOp, hsetK,
                  Nat.mod_eq_of_lt (show buf.length < B' by omega), Nat.mod_eq_of_lt h1_lt]
              exact .step s1 (.step s2 (.step s3 (.refl _)))
            · simp only [hlt, ↓reduceIte]
              have s1 : stepLog none B M' x
                  ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) =
                  .inr ((e (.inr (.inl next)),
                    mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) := by
                apply hstep'
                simp only [rstToLLStep14, hs, hmk_cur, hmk_cap,
                  Nat.mod_eq_of_lt (show buf.length < B' by omega),
                  Nat.mod_eq_of_lt (show cap < B' by omega), hlt, ↓reduceIte]
              exact reachesLog_single s1
          | emitConst bit next =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            simp only [appendBuf]
            by_cases hlt : buf.length < cap
            · simp only [hlt, ↓reduceIte, List.length_append, List.length_singleton]
              have s1 : stepLog none B M' x
                  ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) =
                  .inr ((e (.inr (.inr (.inr (.inl cfg.1)))),
                    mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) := by
                apply hstep'
                simp only [rstToLLStep14, hs, hmk_cur, hmk_cap,
                  Nat.mod_eq_of_lt (show buf.length < B' by omega),
                  Nat.mod_eq_of_lt (show cap < B' by omega), hlt, ↓reduceIte]
              have s2 : stepLog none B M' x
                  ((e (.inr (.inr (.inr (.inl cfg.1)))),
                    mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) =
                  .inr ((e (.inr (.inr (.inr (.inr (.inl cfg.1))))),
                    mkR cfg.2 B_M cap buf.length 1 M.base.b), buf ++ [bit]) := by
                apply hstep'; simp [rstToLLStep14, hs, appendBuf]
              have s3 : stepLog none B M' x
                  ((e (.inr (.inr (.inr (.inr (.inl cfg.1))))),
                    mkR cfg.2 B_M cap buf.length 1 M.base.b), buf ++ [bit]) =
                  .inr ((e (.inr (.inl next)),
                    mkR cfg.2 B_M cap (buf.length + 1) 1 M.base.b), buf ++ [bit]) := by
                apply hstep'
                simp only [rstToLLStep14, hs, hmk_cur, hmk_one, evalRegOp, hsetK,
                  Nat.mod_eq_of_lt (show buf.length < B' by omega), Nat.mod_eq_of_lt h1_lt]
              exact .step s1 (.step s2 (.step s3 (.refl _)))
            · simp only [hlt, ↓reduceIte]
              have s1 : stepLog none B M' x
                  ((e (.inr (.inl cfg.1)), mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) =
                  .inr ((e (.inr (.inl next)),
                    mkR cfg.2 B_M cap buf.length 1 M.base.b), buf) := by
                apply hstep'
                simp only [rstToLLStep14, hs, hmk_cur, hmk_cap,
                  Nat.mod_eq_of_lt (show buf.length < B' by omega),
                  Nat.mod_eq_of_lt (show cap < B' by omega), hlt, ↓reduceIte]
              exact reachesLog_single s1
        exact ⟨st, reachesLog_trans hreach1 hr, hh⟩
  obtain ⟨st, hr, hh⟩ := hsim _ (initCfg M.base n) [] (A x) out (by simp) hout
  have hfull : ReachesLog none B M' x (initCfg M' n, []) st := by
    rw [hinit_eq]; exact reachesLog_trans hstart hr
  exact runLL_of_reaches_halt x hfull hh

/-! ## Section 2: Exact `L = P` and `L = P = NP` Collapse Equivalences -/

/-- A language `A : Word → Bool` is nontrivial iff it has both a positive and a negative instance. -/
def NontrivialLang (A : Word → Bool) : Prop :=
  (∃ w₁ : Word, A w₁ = true) ∧ (∃ w₀ : Word, A w₀ = false)

/-- `singletonTrue` is nontrivial, witnessed by `[true]` and `[]`. -/
theorem nontrivial_singletonTrue : NontrivialLang singletonTrue :=
  ⟨⟨[true], rfl⟩, ⟨[], rfl⟩⟩

/-- Every nontrivial language in `InP` is `≤_m^p`-complete for `InP`. -/
theorem nontrivial_inP_redManyOneP_complete {A : Word → Bool}
    (hnt : NontrivialLang A) (hA : InP A) : IsComplete InP RedManyOneP A := by
  refine ⟨hA, fun S hS => ?_⟩
  obtain ⟨⟨w₁, hw₁⟩, ⟨w₀, hw₀⟩⟩ := hnt
  obtain ⟨Ps, cs, ds, hPs⟩ := hS
  refine ⟨fun x => if S x then w₁ else w₀, ?_, fun x => by cases h : S x <;> simp [h, hw₁, hw₀]⟩
  refine ⟨.cond Ps (.const w₁) (.const w₀), cs + w₁.length + w₀.length + 6, ds, fun x => ?_⟩
  have hB : polyBound cs ds x.length + (max w₁.length w₀.length + 1) + 1 ≤
      polyBound (cs + w₁.length + w₀.length + 6) ds x.length := by
    unfold polyBound
    have h1 : 1 ≤ (x.length + 1) ^ ds := Nat.one_le_pow ds (x.length + 1) (Nat.succ_pos _)
    have hm : max w₁.length w₀.length ≤ w₁.length + w₀.length := Nat.max_le.mpr ⟨by omega, by omega⟩
    nlinarith
  apply ComputesWithin.cond (hPs x) (B₁ := max w₁.length w₀.length + 1) _ hB
  cases h : S x
  · simp only [h, wordToBool_boolToWord, Bool.false_eq_true, ↓reduceIte]
    exact (ComputesWithin.const' emptyOracle w₀ x).mono (by omega)
  · simp only [h, wordToBool_boolToWord, ↓reduceIte]
    exact (ComputesWithin.const' emptyOracle w₁ x).mono (by omega)

/-- Output-length graph of `f : Word → Word`: accepts `pairWord x iW` iff
`bitsToNat iW < (f x).length`. -/
def lenGraph (f : Word → Word) (w : Word) : Bool :=
  match unpairWord w with
  | some (x, iW) => decide (bitsToNat iW < (f x).length)
  | none => false

/-- Output-bit graph of `f : Word → Word`: accepts `pairWord x iW` iff bit `bitsToNat iW` of
`f x` is `true`. -/
def bitGraph (f : Word → Word) (w : Word) : Bool :=
  match unpairWord w with
  | some (x, iW) => (listGet? (f x) (bitsToNat iW)).getD false
  | none => false

/-- If `f ∈ InFP`, then its output-length graph `lenGraph f` lies in `InP`. -/
theorem lenGraph_inP {f : Word → Word} (hf : InFP f) : InP (lenGraph f) := by
  obtain ⟨Pf, cf, df, hPf⟩ := hf
  let P : BSTProg := .cond (.unOp .isPair)
    (.binOp .natLt (.unOp .unpairSnd) (.comp (.unOp .lenBits) (.comp Pf (.unOp .unpairFst))))
    (.const [])
  refine ⟨P, 3 * cf + 16, max df 1, fun w => ?_⟩
  have hB : 2 + (3 * w.length + 2 * polyBound cf df w.length + 14) + 1 ≤
      polyBound (3 * cf + 16) (max df 1) w.length := by
    have hm := polyBound_mono_params (n := w.length) (le_refl cf) (le_max_left df 1)
    have hlin : w.length + 1 ≤ (w.length + 1) ^ max df 1 := Nat.le_self_pow (by omega) _
    have hone : 1 ≤ (w.length + 1) ^ max df 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    unfold polyBound at hm ⊢; nlinarith
  apply ComputesWithin.cond (ComputesWithin.isPair' emptyOracle w)
    (B₁ := 3 * w.length + 2 * polyBound cf df w.length + 14) _ hB
  cases h : unpairWord w with
  | none =>
    simp only [Option.isSome_none, lenGraph, h, boolToWord]
    exact (ComputesWithin.const' emptyOracle [] w).mono (by simp)
  | some p =>
    rcases p with ⟨x, iW⟩
    have hw := unpairWord_sound h
    have hx_le : x.length ≤ w.length := by rw [hw, pairWord_length]; omega
    have hi_le : iW.length ≤ w.length := by rw [hw, pairWord_length]; omega
    simp only [Option.isSome_some, wordToBool_boolToWord, ↓reduceIte, lenGraph, h]
    have hFst : ComputesWithin emptyOracle (.unOp .unpairFst) w x (w.length + 1) := by
      have h1 := (ComputesWithin.unpairFst' emptyOracle x iW).mono (B₂ := w.length + 1) (by omega)
      rwa [← hw] at h1
    have hSnd : ComputesWithin emptyOracle (.unOp .unpairSnd) w iW (w.length + 1) := by
      have h1 := (ComputesWithin.unpairSnd' emptyOracle x iW).mono (B₂ := w.length + 1) (by omega)
      rwa [← hw] at h1
    have hFx : ComputesWithin emptyOracle Pf x (f x) (polyBound cf df w.length) :=
      ComputesWithin.mono (hPf x) (polyBound_mono hx_le)
    have hfl : (f x).length ≤ w.length + polyBound cf df w.length := by
      obtain ⟨u, hu⟩ := hFx; have ⟨hu1, hl⟩ := evalProg_bounds _ hu; omega
    have hComp1 := ComputesWithin.comp hFst hFx (B := w.length + polyBound cf df w.length + 3) (by omega)
    have hLen := ComputesWithin.comp hComp1
      ((ComputesWithin.lenBits' emptyOracle (f x)).mono (B₂ := w.length + polyBound cf df w.length + 1) (by omega))
      (B := 2 * w.length + 2 * polyBound cf df w.length + 6) (by omega)
    have hLt := ComputesWithin.binOp (op := .natLt) hSnd hLen
      (B := 3 * w.length + 2 * polyBound cf df w.length + 14) (by
        simp only [evalBinPrim, bitsToNat_natBits]
        have := boolToWord_length_le (decide (bitsToNat iW < (f x).length)); omega)
    simpa [evalBinPrim, bitsToNat_natBits] using hLt

/-- If `f ∈ InFP`, then its output-bit graph `bitGraph f` lies in `InP`. -/
theorem bitGraph_inP {f : Word → Word} (hf : InFP f) : InP (bitGraph f) := by
  obtain ⟨Pf, cf, df, hPf⟩ := hf
  let P : BSTProg := .cond (.unOp .isPair)
    (.binOp .getBit (.comp Pf (.unOp .unpairFst)) (.unOp .unpairSnd))
    (.const [])
  refine ⟨P, 2 * cf + 14, max df 1, fun w => ?_⟩
  have hB : 2 + (2 * w.length + polyBound cf df w.length + 10) + 1 ≤
      polyBound (2 * cf + 14) (max df 1) w.length := by
    have hm := polyBound_mono_params (n := w.length) (le_refl cf) (le_max_left df 1)
    have hlin : w.length + 1 ≤ (w.length + 1) ^ max df 1 := Nat.le_self_pow (by omega) _
    have hone : 1 ≤ (w.length + 1) ^ max df 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    unfold polyBound at hm ⊢; nlinarith
  apply ComputesWithin.cond (ComputesWithin.isPair' emptyOracle w)
    (B₁ := 2 * w.length + polyBound cf df w.length + 10) _ hB
  cases h : unpairWord w with
  | none =>
    simp only [Option.isSome_none, bitGraph, h, boolToWord]
    exact (ComputesWithin.const' emptyOracle [] w).mono (by simp)
  | some p =>
    rcases p with ⟨x, iW⟩
    have hw := unpairWord_sound h
    have hx_le : x.length ≤ w.length := by rw [hw, pairWord_length]; omega
    have hi_le : iW.length ≤ w.length := by rw [hw, pairWord_length]; omega
    simp only [Option.isSome_some, wordToBool_boolToWord, ↓reduceIte, bitGraph, h]
    have hFst : ComputesWithin emptyOracle (.unOp .unpairFst) w x (w.length + 1) := by
      have h1 := (ComputesWithin.unpairFst' emptyOracle x iW).mono (B₂ := w.length + 1) (by omega)
      rwa [← hw] at h1
    have hSnd : ComputesWithin emptyOracle (.unOp .unpairSnd) w iW (w.length + 1) := by
      have h1 := (ComputesWithin.unpairSnd' emptyOracle x iW).mono (B₂ := w.length + 1) (by omega)
      rwa [← hw] at h1
    have hFx : ComputesWithin emptyOracle Pf x (f x) (polyBound cf df w.length) :=
      ComputesWithin.mono (hPf x) (polyBound_mono hx_le)
    have hComp1 := ComputesWithin.comp hFst hFx (B := w.length + polyBound cf df w.length + 3) (by omega)
    exact ComputesWithin.binOp (op := .getBit) hComp1 hSnd (by
      simp only [evalBinPrim]
      have := boolToWord_length_le ((listGet? (f x) (bitsToNat iW)).getD false); omega)

/-- Exact bit lookup on `pairWord x (natBits i)` used by the virtual-input logspace subroutine. -/
private theorem listGet_pairWord_natBits (x : Word) (i p : Nat) :
    (match listGet? (pairWord x (natBits i)) p with | some true => 1 | _ => 0) =
      if p < x.length then 1
      else if p = x.length then 0
      else if p < 2 * x.length + 1 then
        (match listGet? x (p - x.length - 1) with | some true => 1 | _ => 0)
      else if p < 2 * x.length + 1 + (natBits i).length then
        if i.testBit (p - (2 * x.length + 1)) then 1 else 0
      else 0 := by
  unfold pairWord OracleCircuit.unary
  simp only [listGet?, List.append_assoc]
  by_cases h1 : p < x.length
  · simp only [h1, ↓reduceIte]
    have hl : (List.replicate x.length true).length = x.length := List.length_replicate
    rw [List.getElem?_append_left (by omega)]
    simp [h1]
  · simp only [h1, ↓reduceIte]
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
    by_cases h2 : p = x.length
    · subst h2; simp
    · simp only [h2, ↓reduceIte]
      have hge1 : 1 ≤ p - x.length := by omega
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_singleton]
      have hsub : p - x.length - 1 = p - (x.length + 1) := by omega
      by_cases h3 : p < 2 * x.length + 1
      · simp only [h3, ↓reduceIte]
        rw [List.getElem?_append_left (by omega)]
      · simp only [h3, ↓reduceIte]
        rw [List.getElem?_append_right (by omega)]
        have hidx : p - x.length - 1 - x.length = p - (2 * x.length + 1) := by omega
        rw [hidx]
        by_cases h4 : p < 2 * x.length + 1 + (natBits i).length
        · simp only [h4, ↓reduceIte]
          have hk : p - (2 * x.length + 1) < natBitsLen i := by
            rw [natBits_length] at h4; omega
          simp only [natBits, List.getElem?_map, List.getElem?_range hk, Option.map_some]
          cases i.testBit (p - (2 * x.length + 1)) <;> rfl
        · simp only [h4, ↓reduceIte]
          rw [List.getElem?_eq_none (by omega)]

/-- Subroutine state space for running a query-free decider `M` on virtual input
`pairWord x (natBits i)` inside `bitGraphTransducer`:
`0`: clear registers (`Fin M.R`), `1`: compute `rMod` (`Fin 7`), `2`: `exec` (`Fin M.Q`),
`3`: `modAfter` (`Fin M.Q`), `4`: virtual `readInput` subphases (`Fin 11 × Fin M.Q`). -/
private abbrev SubPhase11 (M : LogMachine) :=
  Fin M.R ⊕ Fin 7 ⊕ Fin M.Q ⊕ Fin M.Q ⊕ (Fin 11 × Fin M.Q)

private def subPhase11Equiv (M : LogMachine) :
    SubPhase11 M ≃ Fin (M.R + (7 + (M.Q + (M.Q + 11 * M.Q)))) :=
  (Equiv.sumCongr (Equiv.refl (Fin M.R))
    ((Equiv.sumCongr (Equiv.refl (Fin 7))
      ((Equiv.sumCongr (Equiv.refl (Fin M.Q))
        ((Equiv.sumCongr (Equiv.refl (Fin M.Q)) (prodFinEquiv 11 M.Q)).trans
          (sumFinEquiv M.Q (11 * M.Q)))).trans
        (sumFinEquiv M.Q (M.Q + 11 * M.Q)))).trans
      (sumFinEquiv 7 (M.Q + (M.Q + 11 * M.Q))))).trans
    (sumFinEquiv M.R (7 + (M.Q + (M.Q + 11 * M.Q))))

private abbrev BGState (M_len M_bit : LogMachine) :=
  Fin 12 ⊕ SubPhase11 M_len ⊕ SubPhase11 M_bit

private def bgStateEquiv (M_len M_bit : LogMachine) :
    BGState M_len M_bit ≃
      Fin (12 + ((M_len.R + (7 + (M_len.Q + (M_len.Q + 11 * M_len.Q)))) +
        (M_bit.R + (7 + (M_bit.Q + (M_bit.Q + 11 * M_bit.Q)))))) :=
  (Equiv.sumCongr (Equiv.refl (Fin 12))
    ((Equiv.sumCongr (subPhase11Equiv M_len) (subPhase11Equiv M_bit)).trans
      (sumFinEquiv _ _))).trans
    (sumFinEquiv 12 _)

private def virtualSubStep11 {S : Type} (R_sub : Nat) (M : LogMachine) (hR : M.R ≤ R_sub)
    (embed : SubPhase11 M → S) (onTrue onFalse : S) :
    SubPhase11 M → LogInstrS S (R_sub + 8) :=
  let liftM : Fin M.R → Fin (R_sub + 8) := fun r => ⟨r.val, by omega⟩
  let rIdx : Fin (R_sub + 8) := ⟨R_sub, by omega⟩
  let rN : Fin (R_sub + 8) := ⟨R_sub + 1, by omega⟩
  let rTwoN1 : Fin (R_sub + 8) := ⟨R_sub + 2, by omega⟩
  let rVLen : Fin (R_sub + 8) := ⟨R_sub + 3, by omega⟩
  let rMod : Fin (R_sub + 8) := ⟨R_sub + 4, by omega⟩
  let rZero : Fin (R_sub + 8) := ⟨R_sub + 5, by omega⟩
  let rOne : Fin (R_sub + 8) := ⟨R_sub + 6, by omega⟩
  let rTmp : Fin (R_sub + 8) := ⟨R_sub + 7, by omega⟩
  fun sp =>
  match sp with
  | .inl k =>
    if hk : k.val + 1 < M.R then
      .loadConst (liftM k) 0 (embed (.inl ⟨k.val + 1, hk⟩))
    else
      .loadConst (liftM k) 0 (embed (.inr (.inl ⟨0, by omega⟩)))
  | .inr (.inl i) =>
    match i.val with
    | 0 => .binOp .add rMod rVLen rOne (embed (.inr (.inl ⟨1, by omega⟩)))
    | 1 => .binOp .log2 rMod rMod rOne (embed (.inr (.inl ⟨2, by omega⟩)))
    | 2 => .loadConst rTmp M.d (embed (.inr (.inl ⟨3, by omega⟩)))
    | 3 => .binOp .mul rMod rMod rTmp (embed (.inr (.inl ⟨4, by omega⟩)))
    | 4 => .loadConst rTmp M.b (embed (.inr (.inl ⟨5, by omega⟩)))
    | 5 => .binOp .add rMod rMod rTmp (embed (.inr (.inl ⟨6, by omega⟩)))
    | _ => .binOp .pow2 rMod rMod rOne (embed (.inr (.inr (.inl M.init))))
  | .inr (.inr (.inl q)) =>
    let modS := embed (.inr (.inr (.inr (.inl q))))
    let rd0 := embed (.inr (.inr (.inr (.inr (⟨0, by omega⟩, q)))))
    match M.step q with
    | .halt r => .branchZero (liftM r) onFalse onTrue
    | .loadConst r v _ => .loadConst (liftM r) v modS
    | .loadLen r next => .binOp .mod (liftM r) rVLen rMod (embed (.inr (.inr (.inl next))))
    | .readInput _ _ _ => .branchZero rZero rd0 rd0
    | .binOp op rD rA rB _ => .binOp op (liftM rD) (liftM rA) (liftM rB) modS
    | .branchZero r onZ onNZ =>
      .branchZero (liftM r) (embed (.inr (.inr (.inl onZ)))) (embed (.inr (.inr (.inl onNZ))))
    | .branchLt rA rB onLt onGe =>
      .branchLt (liftM rA) (liftM rB)
        (embed (.inr (.inr (.inl onLt)))) (embed (.inr (.inr (.inl onGe))))
    | .emitBit _ next =>
      .branchZero rZero (embed (.inr (.inr (.inl next)))) (embed (.inr (.inr (.inl next))))
    | .emitConst _ next =>
      .branchZero rZero (embed (.inr (.inr (.inl next)))) (embed (.inr (.inr (.inl next))))
    | .queryOracle _ next =>
      .branchZero rZero (embed (.inr (.inr (.inl next)))) (embed (.inr (.inr (.inl next))))
  | .inr (.inr (.inr (.inl q))) =>
    match M.step q with
    | .loadConst r _ next =>
      .binOp .mod (liftM r) (liftM r) rMod (embed (.inr (.inr (.inl next))))
    | .readInput rD _ next =>
      .binOp .mod (liftM rD) (liftM rD) rMod (embed (.inr (.inr (.inl next))))
    | .binOp _ rD _ _ next =>
      .binOp .mod (liftM rD) (liftM rD) rMod (embed (.inr (.inr (.inl next))))
    | _ => .halt rZero
  | .inr (.inr (.inr (.inr (ph, q)))) =>
    let modS := embed (.inr (.inr (.inr (.inl q))))
    let rd := fun k (hk : k < 11) => embed (.inr (.inr (.inr (.inr (⟨k, hk⟩, q)))))
    match M.step q with
    | .readInput rD rI _ =>
      match ph.val with
      | 0 => .branchLt (liftM rI) rN (rd 9 (by omega)) (rd 1 (by omega))
      | 1 => .branchLt rN (liftM rI) (rd 2 (by omega)) (rd 10 (by omega))
      | 2 => .branchLt (liftM rI) rTwoN1 (rd 3 (by omega)) (rd 6 (by omega))
      | 3 => .binOp .sub rTmp (liftM rI) rN (rd 4 (by omega))
      | 4 => .binOp .sub rTmp rTmp rOne (rd 5 (by omega))
      | 5 => .readInput (liftM rD) rTmp modS
      | 6 => .branchLt (liftM rI) rVLen (rd 7 (by omega)) (rd 10 (by omega))
      | 7 => .binOp .sub rTmp (liftM rI) rTwoN1 (rd 8 (by omega))
      | 8 => .binOp .testBit (liftM rD) rIdx rTmp modS
      | 9 => .loadConst (liftM rD) 1 modS
      | _ => .loadConst (liftM rD) 0 modS
    | _ => .halt rZero

private def bitGraphStep (M_len M_bit : LogMachine) :
    BGState M_len M_bit → LogInstrS (BGState M_len M_bit) (max M_len.R M_bit.R + 8) :=
  let R_sub := max M_len.R M_bit.R
  let rIdx : Fin (R_sub + 8) := ⟨R_sub, by omega⟩
  let rN : Fin (R_sub + 8) := ⟨R_sub + 1, by omega⟩
  let rTwoN1 : Fin (R_sub + 8) := ⟨R_sub + 2, by omega⟩
  let rVLen : Fin (R_sub + 8) := ⟨R_sub + 3, by omega⟩
  let rOne : Fin (R_sub + 8) := ⟨R_sub + 6, by omega⟩
  let rTmp : Fin (R_sub + 8) := ⟨R_sub + 7, by omega⟩
  fun st =>
  match st with
  | .inl i =>
    match i.val with
    | 0 => .loadConst rOne 1 (.inl ⟨1, by omega⟩)
    | 1 => .loadLen rN (.inl ⟨2, by omega⟩)
    | 2 => .binOp .add rTwoN1 rN rN (.inl ⟨3, by omega⟩)
    | 3 => .binOp .add rTwoN1 rTwoN1 rOne (.inl ⟨4, by omega⟩)
    | 4 => .loadConst rIdx 0 (.inl ⟨5, by omega⟩)
    | 5 => .binOp .bitLen rTmp rIdx rOne (.inl ⟨6, by omega⟩)
    | 6 => .binOp .add rVLen rTwoN1 rTmp (.inl ⟨7, by omega⟩)
    | 7 => .branchZero rIdx (.inr (.inl (.inl ⟨0, M_len.hR⟩))) (.inr (.inl (.inl ⟨0, M_len.hR⟩)))
    | 8 => .emitConst false (.inl ⟨10, by omega⟩)
    | 9 => .emitConst true (.inl ⟨10, by omega⟩)
    | 10 => .binOp .add rIdx rIdx rOne (.inl ⟨5, by omega⟩)
    | _ => .halt rOne
  | .inr (.inl sp) =>
    virtualSubStep11 R_sub M_len (le_max_left _ _) (fun s => .inr (.inl s))
      (.inr (.inr (.inl ⟨0, M_bit.hR⟩))) (.inl ⟨11, by omega⟩) sp
  | .inr (.inr sp) =>
    virtualSubStep11 R_sub M_bit (le_max_right _ _) (fun s => .inr (.inr s))
      (.inl ⟨9, by omega⟩) (.inl ⟨8, by omega⟩) sp

/-- Virtual-input logspace transducer reconstructing `f x` bit-by-bit from query-free logspace
deciders `M_len` (for `lenGraph f`) and `M_bit` (for `bitGraph f`), given an output-length
polynomial bound `(C, D)` with `(f x).length ≤ polyBound C D |x|`. -/
def bitGraphTransducer (M_len M_bit : LogMachine) (C D : Nat) : LogMachine :=
  let dSub := max M_len.d M_bit.d
  let bSub := max M_len.b M_bit.b
  let D1 := max D 1
  let K0 := Nat.log 2 (2 * C + 4) + 3
  LogMachine.ofEquiv
    (by omega)
    (R := max M_len.R M_bit.R + 8) (by omega)
    ((dSub + 1) * D1) ((dSub + 1) * (D1 + K0) + bSub + dSub + 4)
    (bgStateEquiv M_len M_bit)
    (.inl ⟨0, by omega⟩)
    (bitGraphStep M_len M_bit)

private theorem virtualSubStep11_isQueryFree {S : Type} (R_sub : Nat) (M : LogMachine)
    (hR : M.R ≤ R_sub) (embed : SubPhase11 M → S) (onTrue onFalse : S)
    (sp : SubPhase11 M) (r : Fin (R_sub + 8)) (next : S) :
    virtualSubStep11 R_sub M hR embed onTrue onFalse sp ≠ .queryOracle r next := by
  rcases sp with k | i | q | q | ⟨ph, q⟩
  · dsimp only [virtualSubStep11]; split_ifs <;> intro h <;> cases h
  · dsimp only [virtualSubStep11]
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => intro h; cases h
  · dsimp only [virtualSubStep11]; cases M.step q <;> intro h <;> cases h
  · dsimp only [virtualSubStep11]; cases M.step q <;> intro h <;> cases h
  · dsimp only [virtualSubStep11]
    cases M.step q with
    | readInput _ _ _ =>
      rcases ph with ⟨pv, hpv⟩
      match pv with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 10 => intro h; cases h
    | _ => intro h; cases h

private theorem bitGraphTransducer_isQueryFree (M_len M_bit : LogMachine) (C D : Nat) :
    (bitGraphTransducer M_len M_bit C D).IsQueryFree := by
  intro q r next h
  unfold bitGraphTransducer LogMachine.ofEquiv at h
  dsimp only at h
  set st := (bgStateEquiv M_len M_bit).symm q
  have hne : ∀ (instr : LogInstrS (BGState M_len M_bit) (max M_len.R M_bit.R + 8)),
      (∀ s, instr ≠ .queryOracle r s) →
      instr.mapState (bgStateEquiv M_len M_bit) ≠ .queryOracle r next := by
    intro instr hi hm
    cases instr with
    | queryOracle r' s' =>
      simp only [LogInstrS.mapState] at hm
      cases hm
      exact hi s' rfl
    | _ => cases hm
  apply hne _ _ h
  intro s
  rcases st with i | sp | sp
  · dsimp only [bitGraphStep]
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => intro hh; cases hh
  · exact virtualSubStep11_isQueryFree (max M_len.R M_bit.R) M_len (le_max_left _ _)
      (fun s => .inr (.inl s)) (.inr (.inr (.inl ⟨0, M_bit.hR⟩))) (.inl ⟨11, by omega⟩) sp r s
  · exact virtualSubStep11_isQueryFree (max M_len.R M_bit.R) M_bit (le_max_right _ _)
      (fun s => .inr (.inr s)) (.inl ⟨9, by omega⟩) (.inl ⟨8, by omega⟩) sp r s

/-- Generic simulation theorem for `virtualSubStep11`: running a query-free logspace decider `M`
on virtual input `pairWord x (natBits i)` inside an ambient `LogMachine.ofEquiv` reaches
`onTrue` or `onFalse` according to `runDecider M (pairWord x (natBits i))`, leaving the write-only
buffer and all outer registers (`R_sub .. R_sub + 6`, except `rMod`/`rTmp`) untouched. -/
private theorem virtualSubStep11_reaches {S : Type} {Q : Nat} (hQ : 0 < Q) (R_sub d' b' : Nat)
    (e : S ≃ Fin Q) (initS : S) (stepS : S → LogInstrS S (R_sub + 8))
    (M : LogMachine) (hqf : M.IsQueryFree) (hR : M.R ≤ R_sub)
    (embed : SubPhase11 M → S) (onTrue onFalse : S)
    (hstep_sub : ∀ sp, stepS (embed sp) = virtualSubStep11 R_sub M hR embed onTrue onFalse sp)
    (x : Word) (i : Nat) (ans : Bool)
    (hM : runDecider M (pairWord x (natBits i)) = some ans)
    (hB_v : let v := pairWord x (natBits i); let B' := regCap d' b' x.length;
      i < B' ∧ v.length + 1 < B' ∧ M.d < B' ∧ M.b < B' ∧
        M.d * Nat.log 2 (v.length + 1) + M.b < B' ∧
        regCap M.d M.b v.length < B' ∧ regCap M.d M.b v.length ∣ B')
    (regs0 : RegFile (R_sub + 8) (regCap d' b' x.length)) (buf : Word)
    (hIdx : (regs0 ⟨R_sub, by omega⟩).val = i)
    (hN : (regs0 ⟨R_sub + 1, by omega⟩).val = x.length)
    (hTwoN1 : (regs0 ⟨R_sub + 2, by omega⟩).val = 2 * x.length + 1)
    (hVLen : (regs0 ⟨R_sub + 3, by omega⟩).val = (pairWord x (natBits i)).length)
    (hZero : (regs0 ⟨R_sub + 5, by omega⟩).val = 0)
    (hOne : (regs0 ⟨R_sub + 6, by omega⟩).val = 1) :
    let M_amb := LogMachine.ofEquiv hQ (by omega) d' b' e initS stepS
    ∃ regs1 : RegFile (R_sub + 8) (regCap d' b' x.length),
      ReachesLog none emptyOracle M_amb x ((e (embed (.inl ⟨0, M.hR⟩)), regs0), buf)
        ((e (if ans then onTrue else onFalse), regs1), buf) ∧
      (regs1 ⟨R_sub, by omega⟩).val = i ∧
      (regs1 ⟨R_sub + 1, by omega⟩).val = x.length ∧
      (regs1 ⟨R_sub + 2, by omega⟩).val = 2 * x.length + 1 ∧
      (regs1 ⟨R_sub + 3, by omega⟩).val = (pairWord x (natBits i)).length ∧
      (regs1 ⟨R_sub + 5, by omega⟩).val = 0 ∧
      (regs1 ⟨R_sub + 6, by omega⟩).val = 1 := by
  dsimp only at hB_v ⊢
  let v := pairWord x (natBits i)
  let B' := regCap d' b' x.length
  let B_M := regCap M.d M.b v.length
  let M_amb := LogMachine.ofEquiv hQ (by omega) d' b' e initS stepS
  have hstep_amb := stepLog_ofEquiv_inr hQ (by omega) d' b' e initS stepS none emptyOracle x
  have hB' : 0 < regCap d' b' x.length := regCap_pos d' b' x.length
  have hB_M : 0 < B_M := regCap_pos M.d M.b v.length
  obtain ⟨hi_lt, hv1_lt, hd_lt, hb_lt, he_lt, hBM_lt, hBM_dvd⟩ := hB_v
  have hv_lt : v.length < regCap d' b' x.length := by dsimp only [v] at *; omega
  have h1_lt : 1 < regCap d' b' x.length := by dsimp only [v] at *; omega
  have hlog_lt : Nat.log 2 (v.length + 1) < regCap d' b' x.length :=
    lt_trans (Nat.log_lt_self 2 (Nat.succ_ne_zero v.length)) hv1_lt
  let rIdx : Fin (R_sub + 8) := ⟨R_sub, by omega⟩
  let rN : Fin (R_sub + 8) := ⟨R_sub + 1, by omega⟩
  let rTwoN1 : Fin (R_sub + 8) := ⟨R_sub + 2, by omega⟩
  let rVLen : Fin (R_sub + 8) := ⟨R_sub + 3, by omega⟩
  let rMod : Fin (R_sub + 8) := ⟨R_sub + 4, by omega⟩
  let rZero : Fin (R_sub + 8) := ⟨R_sub + 5, by omega⟩
  let rOne : Fin (R_sub + 8) := ⟨R_sub + 6, by omega⟩
  let rTmp : Fin (R_sub + 8) := ⟨R_sub + 7, by omega⟩
  let liftM : Fin M.R → Fin (R_sub + 8) := fun r => ⟨r.val, by omega⟩
  let InvOuter (regs : RegFile (R_sub + 8) (regCap d' b' x.length)) : Prop :=
    (regs rIdx).val = i ∧ (regs rN).val = x.length ∧ (regs rTwoN1).val = 2 * x.length + 1 ∧
    (regs rVLen).val = v.length ∧ (regs rZero).val = 0 ∧ (regs rOne).val = 1
  have hInv_setSub : ∀ {regs} (hI : InvOuter regs) (r : Fin M.R) (val : Nat),
      InvOuter (setReg hB' regs (liftM r) val) := by
    intro regs hI r val
    have hne : ∀ (k : Nat) (hk : R_sub + k < R_sub + 8),
        (⟨R_sub + k, hk⟩ : Fin (R_sub + 8)) ≠ liftM r := fun k hk h => by
      have := congrArg Fin.val h; simp [liftM] at this; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hne0 : rIdx ≠ liftM r := fun h => by have := congrArg Fin.val h; simp [rIdx, liftM] at this; omega
      simp only [setReg, hne0, ↓reduceIte]; exact hI.1
    · simp only [setReg, rN, hne 1 (by omega), ↓reduceIte]; exact hI.2.1
    · simp only [setReg, rTwoN1, hne 2 (by omega), ↓reduceIte]; exact hI.2.2.1
    · simp only [setReg, rVLen, hne 3 (by omega), ↓reduceIte]; exact hI.2.2.2.1
    · simp only [setReg, rZero, hne 5 (by omega), ↓reduceIte]; exact hI.2.2.2.2.1
    · simp only [setReg, rOne, hne 6 (by omega), ↓reduceIte]; exact hI.2.2.2.2.2
  have hInv_setMod : ∀ {regs} (hI : InvOuter regs) (val : Nat), InvOuter (setReg hB' regs rMod val) := by
    intro regs hI val
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [setReg, rIdx, rN, rTwoN1, rVLen, rMod, rZero, rOne,
      hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2]
  have hInv_setTmp : ∀ {regs} (hI : InvOuter regs) (val : Nat), InvOuter (setReg hB' regs rTmp val) := by
    intro regs hI val
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [setReg, rIdx, rN, rTwoN1, rVLen, rTmp, rZero, rOne,
      hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2]
  -- Phase 1: clear registers `0 .. M.R - 1`
  have hclear : ∀ d (k : Nat) (hk : k < M.R), M.R - k = d →
      ∀ regs, InvOuter regs → (∀ j : Fin M.R, j.val < k → (regs (liftM j)).val = 0) →
      ∃ regsC : RegFile (R_sub + 8) (regCap d' b' x.length),
        ReachesLog none emptyOracle M_amb x ((e (embed (.inl ⟨k, hk⟩)), regs), buf)
          ((e (embed (.inr (.inl ⟨0, by omega⟩))), regsC), buf) ∧
        InvOuter regsC ∧ (∀ j : Fin M.R, (regsC (liftM j)).val = 0) := by
    intro d
    induction d with
    | zero => intro k hk hd; omega
    | succ d ih =>
      intro k hk hd regs hI hzero
      let regs' := setReg hB' regs (liftM ⟨k, hk⟩) 0
      have hI' : InvOuter regs' := hInv_setSub hI ⟨k, hk⟩ 0
      have hzero' : ∀ j : Fin M.R, j.val < k + 1 → (regs' (liftM j)).val = 0 := by
        intro j hj
        by_cases hjk : j.val = k
        · have heq : liftM j = liftM ⟨k, hk⟩ := Fin.ext hjk
          simp [regs', setReg, heq]
        · have hne : liftM j ≠ liftM ⟨k, hk⟩ := fun h => hjk (congrArg (Fin.val (n := R_sub + 8)) h)
          simpa [regs', setReg, hne] using hzero j (by omega)
      by_cases hk1 : k + 1 < M.R
      · have hs : stepLog none emptyOracle M_amb x ((e (embed (.inl ⟨k, hk⟩)), regs), buf) =
            .inr ((e (embed (.inl ⟨k + 1, hk1⟩)), regs'), buf) := by
          apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hk1, ↓reduceDIte]; rfl
        obtain ⟨regsC, hr, hIC, hzC⟩ := ih (k + 1) hk1 (by omega) regs' hI' hzero'
        exact ⟨regsC, .step hs hr, hIC, hzC⟩
      · have hs : stepLog none emptyOracle M_amb x ((e (embed (.inl ⟨k, hk⟩)), regs), buf) =
            .inr ((e (embed (.inr (.inl ⟨0, by omega⟩))), regs'), buf) := by
          apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hk1, ↓reduceDIte]; rfl
        exact ⟨regs', reachesLog_single hs, hI', fun j => hzero' j (by omega)⟩
  obtain ⟨regsC, hrc, hIC, hzC⟩ := hclear M.R 0 M.hR (by omega) regs0
    ⟨hIdx, hN, hTwoN1, hVLen, hZero, hOne⟩ (fun j hj => by omega)
  -- Phase 2: compute `rMod := B_M` while preserving `InvOuter` and all `0 .. M.R - 1`
  have hModSetup : ∃ regsM : RegFile (R_sub + 8) (regCap d' b' x.length),
      ReachesLog none emptyOracle M_amb x ((e (embed (.inr (.inl ⟨0, by omega⟩))), regsC), buf)
        ((e (embed (.inr (.inr (.inl M.init)))), regsM), buf) ∧
      InvOuter regsM ∧ (regsM rMod).val = B_M ∧ (∀ j : Fin M.R, (regsM (liftM j)).val = 0) := by
    have hsub_mod : ∀ regs (val : Nat) (j : Fin M.R),
        (setReg hB' regs rMod val (liftM j)).val = (regs (liftM j)).val := by
      intro regs val j
      have hne : liftM j ≠ rMod := fun h => by have := congrArg Fin.val h; simp [liftM, rMod] at this; omega
      simp [setReg, hne]
    have hsub_tmp : ∀ regs (val : Nat) (j : Fin M.R),
        (setReg hB' regs rTmp val (liftM j)).val = (regs (liftM j)).val := by
      intro regs val j
      have hne : liftM j ≠ rTmp := fun h => by have := congrArg Fin.val h; simp [liftM, rTmp] at this; omega
      simp [setReg, hne]
    let rg1 := setReg hB' regsC rMod (v.length + 1)
    let rg2 := setReg hB' rg1 rMod (Nat.log 2 (v.length + 1))
    let rg3 := setReg hB' rg2 rTmp M.d
    let rg4 := setReg hB' rg3 rMod (M.d * Nat.log 2 (v.length + 1))
    let rg5 := setReg hB' rg4 rTmp M.b
    let rg6 := setReg hB' rg5 rMod (M.d * Nat.log 2 (v.length + 1) + M.b)
    let rg7 := setReg hB' rg6 rMod B_M
    have hmul_lt : M.d * Nat.log 2 (v.length + 1) < regCap d' b' x.length := by
      dsimp only [v] at *; omega
    have hI1 : InvOuter rg1 := hInv_setMod hIC _
    have hI2 : InvOuter rg2 := hInv_setMod hI1 _
    have hI3 : InvOuter rg3 := hInv_setTmp hI2 _
    have hI4 : InvOuter rg4 := hInv_setMod hI3 _
    have hI5 : InvOuter rg5 := hInv_setTmp hI4 _
    have hI6 : InvOuter rg6 := hInv_setMod hI5 _
    have hI7 : InvOuter rg7 := hInv_setMod hI6 _
    have hneMT : rMod ≠ rTmp := fun h => by have := congrArg Fin.val h; simp [rMod, rTmp] at this
    have hrg1_mod : (rg1 rMod).val = v.length + 1 := by
      rw [setReg_self, Nat.mod_eq_of_lt hv1_lt]
    have hrg2_mod : (rg2 rMod).val = Nat.log 2 (v.length + 1) := by
      rw [setReg_self, Nat.mod_eq_of_lt hlog_lt]
    have hrg3_mod : (rg3 rMod).val = Nat.log 2 (v.length + 1) := by
      rw [setReg_ne hB' rg2 hneMT, hrg2_mod]
    have hrg3_tmp : (rg3 rTmp).val = M.d := by
      rw [setReg_self, Nat.mod_eq_of_lt hd_lt]
    have hrg4_mod : (rg4 rMod).val = M.d * Nat.log 2 (v.length + 1) := by
      rw [setReg_self, Nat.mod_eq_of_lt hmul_lt]
    have hrg5_mod : (rg5 rMod).val = M.d * Nat.log 2 (v.length + 1) := by
      rw [setReg_ne hB' rg4 hneMT, hrg4_mod]
    have hrg5_tmp : (rg5 rTmp).val = M.b := by
      rw [setReg_self, Nat.mod_eq_of_lt hb_lt]
    have hrg6_mod : (rg6 rMod).val = M.d * Nat.log 2 (v.length + 1) + M.b := by
      rw [setReg_self, Nat.mod_eq_of_lt he_lt]
    have s0 : stepLog none emptyOracle M_amb x ((e (embed (.inr (.inl ⟨0, by omega⟩))), regsC), buf) =
        .inr ((e (embed (.inr (.inl ⟨1, by omega⟩))), rg1), buf) := by
      apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, evalRegOp]
      rw [show (regsC ⟨R_sub + 3, by omega⟩).val = v.length from hIC.2.2.2.1,
        show (regsC ⟨R_sub + 6, by omega⟩).val = 1 from hIC.2.2.2.2.2]
    have s1 : stepLog none emptyOracle M_amb x ((e (embed (.inr (.inl ⟨1, by omega⟩))), rg1), buf) =
        .inr ((e (embed (.inr (.inl ⟨2, by omega⟩))), rg2), buf) := by
      apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, evalRegOp]
      rw [show (rg1 ⟨R_sub + 4, by omega⟩).val = v.length + 1 from hrg1_mod]
    have s2 : stepLog none emptyOracle M_amb x ((e (embed (.inr (.inl ⟨2, by omega⟩))), rg2), buf) =
        .inr ((e (embed (.inr (.inl ⟨3, by omega⟩))), rg3), buf) := by
      apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11]; rfl
    have s3 : stepLog none emptyOracle M_amb x ((e (embed (.inr (.inl ⟨3, by omega⟩))), rg3), buf) =
        .inr ((e (embed (.inr (.inl ⟨4, by omega⟩))), rg4), buf) := by
      apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, evalRegOp]
      rw [show (rg3 ⟨R_sub + 4, by omega⟩).val = Nat.log 2 (v.length + 1) from hrg3_mod,
        show (rg3 ⟨R_sub + 7, by omega⟩).val = M.d from hrg3_tmp, Nat.mul_comm]
    have s4 : stepLog none emptyOracle M_amb x ((e (embed (.inr (.inl ⟨4, by omega⟩))), rg4), buf) =
        .inr ((e (embed (.inr (.inl ⟨5, by omega⟩))), rg5), buf) := by
      apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11]; rfl
    have s5 : stepLog none emptyOracle M_amb x ((e (embed (.inr (.inl ⟨5, by omega⟩))), rg5), buf) =
        .inr ((e (embed (.inr (.inl ⟨6, by omega⟩))), rg6), buf) := by
      apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, evalRegOp]
      rw [show (rg5 ⟨R_sub + 4, by omega⟩).val = M.d * Nat.log 2 (v.length + 1) from hrg5_mod,
        show (rg5 ⟨R_sub + 7, by omega⟩).val = M.b from hrg5_tmp]
    have s6 : stepLog none emptyOracle M_amb x ((e (embed (.inr (.inl ⟨6, by omega⟩))), rg6), buf) =
        .inr ((e (embed (.inr (.inr (.inl M.init)))), rg7), buf) := by
      apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, evalRegOp]
      rw [show (rg6 ⟨R_sub + 4, by omega⟩).val = M.d * Nat.log 2 (v.length + 1) + M.b from hrg6_mod]; rfl
    refine ⟨rg7, .step s0 (.step s1 (.step s2 (.step s3 (.step s4 (.step s5 (.step s6 (.refl _))))))),
      hI7, by rw [setReg_self, Nat.mod_eq_of_lt hBM_lt], fun j => ?_⟩
    rw [hsub_mod, hsub_mod, hsub_tmp, hsub_mod, hsub_tmp, hsub_mod, hsub_mod, hzC]
  obtain ⟨regsM, hrm, hIM, hModM, hzM⟩ := hModSetup
  -- Phase 3: simulate `runStepsLL emptyOracle M v` step by step
  have htr : ∃ outW, runStepsLL emptyOracle M v (cfgCount M v.length) (initCfg M v.length, []) =
      some (ans, outW) := by
    unfold runDecider at hM
    cases hr : runStepsLL emptyOracle M v (cfgCount M v.length) (initCfg M v.length, []) with
    | none => rw [hr] at hM; simp at hM
    | some p =>
      rcases p with ⟨a, w⟩
      rw [hr] at hM; simp only [Option.map_some, Option.some.injEq] at hM
      exact ⟨w, by rw [hM]⟩
  obtain ⟨outW, houtW⟩ := htr
  let Matches (cfg : LogCfg M v.length) (regs : RegFile (R_sub + 8) (regCap d' b' x.length)) : Prop :=
    InvOuter regs ∧ (regs rMod).val = B_M ∧ ∀ j : Fin M.R, (regs ⟨j.val, by omega⟩).val = (cfg.2 j).val
  have hne_sub_mod : ∀ r : Fin M.R, liftM r ≠ rMod := fun r h => by
    have := congrArg Fin.val h; simp [liftM, rMod] at this; omega
  have hne_sub_tmp : ∀ r : Fin M.R, liftM r ≠ rTmp := fun r h => by
    have := congrArg Fin.val h; simp [liftM, rTmp] at this; omega
  have hne_mod_tmp : rMod ≠ rTmp := fun h => by
    have := congrArg Fin.val h; simp [rMod, rTmp] at this
  have hMatch_writeMod : ∀ {cfg regs} (hm : Matches cfg regs) (r : Fin M.R) (val : Nat),
      let regs1 := setReg hB' regs (liftM r) val
      let regs2 := setReg hB' regs1 (liftM r) ((regs1 (liftM r)).val % (regs1 rMod).val)
      Matches (cfg.1, setReg hB_M cfg.2 r val) regs2 := by
    intro cfg regs hm r val
    dsimp only
    have hrmod1 : (setReg hB' regs (liftM r) val rMod).val = B_M := by
      simp only [setReg, (hne_sub_mod r).symm, ↓reduceIte, hm.2.1]
    have hrv1 : (setReg hB' regs (liftM r) val (liftM r)).val = val % B' := by rw [setReg_self]
    rw [hrmod1, hrv1, mod_after_setReg hBM_dvd val]
    refine ⟨hInv_setSub (hInv_setSub hm.1 r val) r (val % B_M), ?_, fun j => ?_⟩
    · simp only [setReg, (hne_sub_mod r).symm, ↓reduceIte, hm.2.1]
    · by_cases hj : j = r
      · subst hj
        rw [show (⟨j.val, by omega⟩ : Fin (R_sub + 8)) = liftM j from rfl, setReg_self, setReg_self]
        exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt val hB_M) hBM_lt)
      · have hne : (⟨j.val, by omega⟩ : Fin (R_sub + 8)) ≠ liftM r :=
          fun h => hj (Fin.ext (congrArg (Fin.val (n := R_sub + 8)) h))
        rw [setReg_ne hB' _ hne, setReg_ne hB' _ hne, setReg_ne hB_M _ hj]
        exact hm.2.2 j
  have hsim : ∀ k (cfg : LogCfg M v.length) (bufM : Word) (a : Bool) (wM : Word),
      runStepsLL emptyOracle M v k (cfg, bufM) = some (a, wM) →
      ∀ regs : RegFile (R_sub + 8) (regCap d' b' x.length), Matches cfg regs →
      ∃ regs1 : RegFile (R_sub + 8) (regCap d' b' x.length),
        ReachesLog none emptyOracle M_amb x ((e (embed (.inr (.inr (.inl cfg.1)))), regs), buf)
          ((e (if a then onTrue else onFalse), regs1), buf) ∧
        InvOuter regs1 := by
    intro k
    induction k with
    | zero => intro _ _ _ _ h; simp [runStepsLog] at h
    | succ k ih =>
      intro cfg bufM a wM hrun regs hm
      simp only [runStepsLog, stepLog] at hrun
      cases hc : classifyStep M v cfg with
      | halt b =>
        simp only [hc, Option.some.injEq, Prod.mk.injEq] at hrun
        rcases hrun with ⟨rfl, rfl⟩
        have hst : ∃ r, M.step cfg.1 = .halt r ∧ decide ((cfg.2 r).val ≠ 0) = b := by
          unfold classifyStep at hc
          cases hs : M.step cfg.1 <;> rw [hs] at hc <;> try cases hc
          exact ⟨_, rfl, rfl⟩
        obtain ⟨r, hr, hrb⟩ := hst
        have hs1 : stepLog none emptyOracle M_amb x ((e (embed (.inr (.inr (.inl cfg.1)))), regs), buf) =
            .inr ((e (if b then onTrue else onFalse), regs), buf) := by
          apply hstep_amb
          rw [hstep_sub]
          simp only [virtualSubStep11, hr, hm.2.2 r]
          by_cases hz : (cfg.2 r).val = 0
          · have hb : b = false := by rw [← hrb]; simp [hz]
            simp [hz, hb]
          · have hb : b = true := by rw [← hrb]; simp [hz]
            simp [hz, hb]
        exact ⟨regs, reachesLog_single hs1, hm.1⟩
      | query _ _ =>
        exfalso; unfold classifyStep at hc
        cases hs : M.step cfg.1 <;> simp [hs] at hc
        exact hqf cfg.1 _ _ hs
      | localStep nextCfg em? =>
        simp only [hc] at hrun
        have hstep1 : ∃ regs' : RegFile (R_sub + 8) (regCap d' b' x.length),
            ReachesLog none emptyOracle M_amb x
              ((e (embed (.inr (.inr (.inl cfg.1)))), regs), buf)
              ((e (embed (.inr (.inr (.inl nextCfg.1)))), regs'), buf) ∧
            Matches nextCfg regs' := by
          unfold classifyStep at hc
          cases hs : M.step cfg.1 with
          | halt _ => simp [hs] at hc
          | queryOracle _ _ => simp [hs] at hc
          | loadConst r val next =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            let regs1 := setReg hB' regs (liftM r) val
            let regs2 := setReg hB' regs1 (liftM r) ((regs1 (liftM r)).val % (regs1 rMod).val)
            have s1 : stepLog none emptyOracle M_amb x ((e (embed (.inr (.inr (.inl cfg.1)))), regs), buf) =
                .inr ((e (embed (.inr (.inr (.inr (.inl cfg.1))))), regs1), buf) := by
              apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs]; rfl
            have s2 : stepLog none emptyOracle M_amb x ((e (embed (.inr (.inr (.inr (.inl cfg.1))))), regs1), buf) =
                .inr ((e (embed (.inr (.inr (.inl next)))), regs2), buf) := by
              apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs, evalRegOp]; rfl
            exact ⟨regs2, .step s1 (.step s2 (.refl _)), hMatch_writeMod hm r val⟩
          | loadLen r next =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            let regs1 := setReg hB' regs (liftM r) (v.length % B_M)
            have s1 : stepLog none emptyOracle M_amb x ((e (embed (.inr (.inr (.inl cfg.1)))), regs), buf) =
                .inr ((e (embed (.inr (.inr (.inl next)))), regs1), buf) := by
              apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs, evalRegOp]
              rw [show (regs ⟨R_sub + 3, by omega⟩).val = v.length from hm.1.2.2.2.1,
                show (regs ⟨R_sub + 4, by omega⟩).val = B_M from hm.2.1]
            refine ⟨regs1, reachesLog_single s1, hInv_setSub hm.1 r _, ?_, fun j => ?_⟩
            · rw [setReg_ne hB' regs (hne_sub_mod r).symm, hm.2.1]
            · by_cases hj : j = r
              · subst hj
                rw [show (⟨j.val, by omega⟩ : Fin (R_sub + 8)) = liftM j from rfl, setReg_self, setReg_self]
                exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt v.length hB_M) hBM_lt)
              · have hne : (⟨j.val, by omega⟩ : Fin (R_sub + 8)) ≠ liftM r :=
                  fun h => hj (Fin.ext (congrArg (Fin.val (n := R_sub + 8)) h))
                rw [setReg_ne hB' regs hne, setReg_ne hB_M cfg.2 hj]
                exact hm.2.2 j
          | binOp op rD rA rB next =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            set val := evalRegOp op (cfg.2 rA).val (cfg.2 rB).val
            let regs1 := setReg hB' regs (liftM rD) val
            let regs2 := setReg hB' regs1 (liftM rD) ((regs1 (liftM rD)).val % (regs1 rMod).val)
            have s1 : stepLog none emptyOracle M_amb x ((e (embed (.inr (.inr (.inl cfg.1)))), regs), buf) =
                .inr ((e (embed (.inr (.inr (.inr (.inl cfg.1))))), regs1), buf) := by
              apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs, hm.2.2 rA, hm.2.2 rB]; rfl
            have s2 : stepLog none emptyOracle M_amb x ((e (embed (.inr (.inr (.inr (.inl cfg.1))))), regs1), buf) =
                .inr ((e (embed (.inr (.inr (.inl next)))), regs2), buf) := by
              apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs, evalRegOp]; rfl
            exact ⟨regs2, .step s1 (.step s2 (.refl _)), hMatch_writeMod hm rD val⟩
          | branchZero r onZ onNZ =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            have s1 : stepLog none emptyOracle M_amb x ((e (embed (.inr (.inr (.inl cfg.1)))), regs), buf) =
                .inr ((e (embed (.inr (.inr (.inl (if (cfg.2 r).val = 0 then onZ else onNZ))))), regs), buf) := by
              apply hstep_amb; rw [hstep_sub]; dsimp only [virtualSubStep11]; rw [hs]
              dsimp only; rw [hm.2.2 r]; split_ifs <;> rfl
            exact ⟨regs, reachesLog_single s1, hm⟩
          | branchLt rA rB onLt onGe =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            have s1 : stepLog none emptyOracle M_amb x ((e (embed (.inr (.inr (.inl cfg.1)))), regs), buf) =
                .inr ((e (embed (.inr (.inr (.inl (if (cfg.2 rA).val < (cfg.2 rB).val then onLt else onGe))))),
                  regs), buf) := by
              apply hstep_amb; rw [hstep_sub]; dsimp only [virtualSubStep11]; rw [hs]
              dsimp only; rw [hm.2.2 rA, hm.2.2 rB]; split_ifs <;> rfl
            exact ⟨regs, reachesLog_single s1, hm⟩
          | emitBit _ next =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            have s1 : stepLog none emptyOracle M_amb x ((e (embed (.inr (.inr (.inl cfg.1)))), regs), buf) =
                .inr ((e (embed (.inr (.inr (.inl next)))), regs), buf) := by
              apply hstep_amb; rw [hstep_sub]; dsimp only [virtualSubStep11]; rw [hs]
              dsimp only; rw [show (regs ⟨R_sub + 5, by omega⟩).val = 0 from hm.1.2.2.2.2.1]; rfl
            exact ⟨regs, reachesLog_single s1, hm⟩
          | emitConst _ next =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            have s1 : stepLog none emptyOracle M_amb x ((e (embed (.inr (.inr (.inl cfg.1)))), regs), buf) =
                .inr ((e (embed (.inr (.inr (.inl next)))), regs), buf) := by
              apply hstep_amb; rw [hstep_sub]; dsimp only [virtualSubStep11]; rw [hs]
              dsimp only; rw [show (regs ⟨R_sub + 5, by omega⟩).val = 0 from hm.1.2.2.2.2.1]; rfl
            exact ⟨regs, reachesLog_single s1, hm⟩
          | readInput rD rI next =>
            simp [hs] at hc; rcases hc with ⟨rfl, rfl⟩
            set p := (cfg.2 rI).val
            set bit := match listGet? v p with | some true => 1 | _ => 0
            have hbit_eq : bit =
                if p < x.length then 1
                else if p = x.length then 0
                else if p < 2 * x.length + 1 then
                  (match listGet? x (p - x.length - 1) with | some true => 1 | _ => 0)
                else if p < v.length then
                  if i.testBit (p - (2 * x.length + 1)) then 1 else 0
                else 0 := by
              have hvl : v.length = 2 * x.length + 1 + (natBits i).length := by
                rw [pairWord_length]; omega
              simpa [bit, hvl] using listGet_pairWord_natBits x i p
            let rd := fun k (hk : k < 11) => e (embed (.inr (.inr (.inr (.inr (⟨k, hk⟩, cfg.1))))))
            let modS := e (embed (.inr (.inr (.inr (.inl cfg.1)))))
            have hrI : (regs ⟨rI.val, by omega⟩).val = p := hm.2.2 rI
            have hrN : (regs ⟨R_sub + 1, by omega⟩).val = x.length := hm.1.2.1
            have hr2N : (regs ⟨R_sub + 2, by omega⟩).val = 2 * x.length + 1 := hm.1.2.2.1
            have hrVL : (regs ⟨R_sub + 3, by omega⟩).val = v.length := hm.1.2.2.2.1
            have hrZ : (regs ⟨R_sub + 5, by omega⟩).val = 0 := hm.1.2.2.2.2.1
            have s0 : stepLog none emptyOracle M_amb x ((e (embed (.inr (.inr (.inl cfg.1)))), regs), buf) =
                .inr ((rd 0 (by omega), regs), buf) := by
              apply hstep_amb; rw [hstep_sub]; dsimp only [virtualSubStep11]; rw [hs]
              dsimp only; rw [hrZ]; rfl
            have hdone : ∀ regsT, Matches cfg regsT →
                ReachesLog none emptyOracle M_amb x ((modS, setReg hB' regsT (liftM rD) bit), buf)
                  ((e (embed (.inr (.inr (.inl next)))),
                    setReg hB' (setReg hB' regsT (liftM rD) bit) (liftM rD)
                      (((setReg hB' regsT (liftM rD) bit) (liftM rD)).val %
                        ((setReg hB' regsT (liftM rD) bit) rMod).val)), buf) := by
              intro regsT _
              have sm : stepLog none emptyOracle M_amb x ((modS, setReg hB' regsT (liftM rD) bit), buf) =
                  .inr ((e (embed (.inr (.inr (.inl next)))),
                    setReg hB' (setReg hB' regsT (liftM rD) bit) (liftM rD)
                      (((setReg hB' regsT (liftM rD) bit) (liftM rD)).val %
                        ((setReg hB' regsT (liftM rD) bit) rMod).val)), buf) := by
                apply hstep_amb; rw [hstep_sub]; dsimp only [virtualSubStep11]; rw [hs]; rfl
              exact reachesLog_single sm
            by_cases h1 : p < x.length
            · have hb1 : bit = 1 := by rw [hbit_eq]; simp [h1]
              have sa : stepLog none emptyOracle M_amb x ((rd 0 (by omega), regs), buf) =
                  .inr ((rd 9 (by omega), regs), buf) := by
                apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs]
                simp only [hrI, hrN, h1, ↓reduceIte]; rfl
              have sb : stepLog none emptyOracle M_amb x ((rd 9 (by omega), regs), buf) =
                  .inr ((modS, setReg hB' regs (liftM rD) bit), buf) := by
                apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs]
                rw [hb1]; rfl
              exact ⟨_, .step s0 (.step sa (.step sb (hdone regs hm))), hMatch_writeMod hm rD bit⟩
            · have sa : stepLog none emptyOracle M_amb x ((rd 0 (by omega), regs), buf) =
                  .inr ((rd 1 (by omega), regs), buf) := by
                apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs]
                simp only [hrI, hrN, h1, ↓reduceIte]; rfl
              by_cases h2 : p = x.length
              · have hb0 : bit = 0 := by rw [hbit_eq]; simp [h2]
                have hnot : ¬ (x.length < p) := by omega
                have sb : stepLog none emptyOracle M_amb x ((rd 1 (by omega), regs), buf) =
                    .inr ((rd 10 (by omega), regs), buf) := by
                  apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs]
                  simp only [hrI, hrN, hnot, ↓reduceIte]; rfl
                have sc : stepLog none emptyOracle M_amb x ((rd 10 (by omega), regs), buf) =
                    .inr ((modS, setReg hB' regs (liftM rD) bit), buf) := by
                  apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs]
                  rw [hb0]; rfl
                exact ⟨_, .step s0 (.step sa (.step sb (.step sc (hdone regs hm)))),
                  hMatch_writeMod hm rD bit⟩
              · have hgt : x.length < p := by omega
                have sb : stepLog none emptyOracle M_amb x ((rd 1 (by omega), regs), buf) =
                    .inr ((rd 2 (by omega), regs), buf) := by
                  apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs]
                  simp only [hrI, hrN, hgt, ↓reduceIte]; rfl
                by_cases h3 : p < 2 * x.length + 1
                · have hbx : bit = match listGet? x (p - x.length - 1) with | some true => 1 | _ => 0 := by
                    rw [hbit_eq]; simp [h1, h2, h3]
                  have sc : stepLog none emptyOracle M_amb x ((rd 2 (by omega), regs), buf) =
                      .inr ((rd 3 (by omega), regs), buf) := by
                    apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs]
                    simp only [hrI, hr2N, h3, ↓reduceIte]; rfl
                  let regsA := setReg hB' regs rTmp (p - x.length)
                  let regsB := setReg hB' regsA rTmp (p - x.length - 1)
                  have hmB : Matches cfg regsB :=
                    ⟨hInv_setTmp (hInv_setTmp hm.1 _) _,
                      by rw [setReg_ne hB' _ hne_mod_tmp, setReg_ne hB' _ hne_mod_tmp, hm.2.1],
                      fun j => by
                        have hne : (⟨j.val, by omega⟩ : Fin (R_sub + 8)) ≠ rTmp := hne_sub_tmp j
                        rw [setReg_ne hB' _ hne, setReg_ne hB' _ hne]; exact hm.2.2 j⟩
                  have hsub_lt : p - x.length < regCap d' b' x.length := by
                    have : 2 * x.length + 1 ≤ v.length := by rw [pairWord_length]; omega
                    omega
                  have hsub2_lt : p - x.length - 1 < regCap d' b' x.length := by omega
                  have sd : stepLog none emptyOracle M_amb x ((rd 3 (by omega), regs), buf) =
                      .inr ((rd 4 (by omega), regsA), buf) := by
                    apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs]
                    dsimp only [evalRegOp]; rw [hrI, hrN]
                  have se : stepLog none emptyOracle M_amb x ((rd 4 (by omega), regsA), buf) =
                      .inr ((rd 5 (by omega), regsB), buf) := by
                    apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs]
                    dsimp only [evalRegOp]
                    have honeA : (regsA ⟨R_sub + 6, by omega⟩).val = 1 := (hInv_setTmp hm.1 _).2.2.2.2.2
                    have htmpA : (regsA ⟨R_sub + 7, by omega⟩).val = p - x.length := by
                      rw [show (⟨R_sub + 7, by omega⟩ : Fin (R_sub + 8)) = rTmp from rfl,
                        setReg_self, Nat.mod_eq_of_lt hsub_lt]
                    rw [htmpA, honeA]
                  have sf : stepLog none emptyOracle M_amb x ((rd 5 (by omega), regsB), buf) =
                      .inr ((modS, setReg hB' regsB (liftM rD) bit), buf) := by
                    apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs]
                    have htmpB : (regsB ⟨R_sub + 7, by omega⟩).val = p - x.length - 1 := by
                      rw [show (⟨R_sub + 7, by omega⟩ : Fin (R_sub + 8)) = rTmp from rfl,
                        setReg_self, Nat.mod_eq_of_lt hsub2_lt]
                    rw [htmpB, hbx]; rfl
                  exact ⟨_, .step s0 (.step sa (.step sb (.step sc (.step sd (.step se (.step sf
                    (hdone regsB hmB))))))), hMatch_writeMod hmB rD bit⟩
                · have sc : stepLog none emptyOracle M_amb x ((rd 2 (by omega), regs), buf) =
                      .inr ((rd 6 (by omega), regs), buf) := by
                    apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs]
                    simp only [hrI, hr2N, h3, ↓reduceIte]; rfl
                  by_cases h4 : p < v.length
                  · have hbi : bit = if i.testBit (p - (2 * x.length + 1)) then 1 else 0 := by
                      rw [hbit_eq]; simp [h1, h2, h3, h4]
                    have sd : stepLog none emptyOracle M_amb x ((rd 6 (by omega), regs), buf) =
                        .inr ((rd 7 (by omega), regs), buf) := by
                      apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs]
                      simp only [hrI, hrVL, h4, ↓reduceIte]; rfl
                    let regsA := setReg hB' regs rTmp (p - (2 * x.length + 1))
                    have hmA : Matches cfg regsA :=
                      ⟨hInv_setTmp hm.1 _,
                        by rw [setReg_ne hB' _ hne_mod_tmp, hm.2.1],
                        fun j => by
                          have hne : (⟨j.val, by omega⟩ : Fin (R_sub + 8)) ≠ rTmp := hne_sub_tmp j
                          rw [setReg_ne hB' _ hne]; exact hm.2.2 j⟩
                    have hsub_lt : p - (2 * x.length + 1) < regCap d' b' x.length := by
                      omega
                    have se : stepLog none emptyOracle M_amb x ((rd 7 (by omega), regs), buf) =
                        .inr ((rd 8 (by omega), regsA), buf) := by
                      apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs]
                      dsimp only [evalRegOp]; rw [hrI, hr2N]
                    have sf : stepLog none emptyOracle M_amb x ((rd 8 (by omega), regsA), buf) =
                        .inr ((modS, setReg hB' regsA (liftM rD) bit), buf) := by
                      apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs]
                      dsimp only [evalRegOp]
                      have htmpA : (regsA ⟨R_sub + 7, by omega⟩).val = p - (2 * x.length + 1) := by
                        rw [show (⟨R_sub + 7, by omega⟩ : Fin (R_sub + 8)) = rTmp from rfl,
                        setReg_self, Nat.mod_eq_of_lt hsub_lt]
                      have hidxA : (regsA ⟨R_sub, by omega⟩).val = i := hmA.1.1
                      rw [hidxA, htmpA, hbi]; rfl
                    exact ⟨_, .step s0 (.step sa (.step sb (.step sc (.step sd (.step se (.step sf
                      (hdone regsA hmA))))))), hMatch_writeMod hmA rD bit⟩
                  · have hb0 : bit = 0 := by rw [hbit_eq]; simp [h1, h2, h3, h4]
                    have sd : stepLog none emptyOracle M_amb x ((rd 6 (by omega), regs), buf) =
                        .inr ((rd 10 (by omega), regs), buf) := by
                      apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs]
                      simp only [hrI, hrVL, h4, ↓reduceIte]; rfl
                    have se : stepLog none emptyOracle M_amb x ((rd 10 (by omega), regs), buf) =
                        .inr ((modS, setReg hB' regs (liftM rD) bit), buf) := by
                      apply hstep_amb; rw [hstep_sub]; simp only [virtualSubStep11, hs]
                      rw [hb0]; rfl
                    exact ⟨_, .step s0 (.step sa (.step sb (.step sc (.step sd (.step se
                      (hdone regs hm)))))), hMatch_writeMod hm rD bit⟩
        obtain ⟨regs', hr1, hm'⟩ := hstep1
        obtain ⟨regs1, hr2, hI1⟩ := ih nextCfg (appendBuf none bufM em?) a wM hrun regs' hm'
        exact ⟨regs1, reachesLog_trans hr1 hr2, hI1⟩
  obtain ⟨regs1, hr3, hI1⟩ := hsim (cfgCount M v.length) (initCfg M v.length) [] ans outW houtW
    regsM ⟨hIM, hModM, fun j => by simpa [initCfg] using hzM j⟩
  exact ⟨regs1, reachesLog_trans hrc (reachesLog_trans hrm hr3),
    hI1.1, hI1.2.1, hI1.2.2.1, hI1.2.2.2.1, hI1.2.2.2.2.1, hI1.2.2.2.2.2⟩

/-- **Logspace Bit-Graph Reconstruction Under `L = P`:** if `∀ S, InP S → InL S`, then every
polynomial-time computable function `f ∈ InFP` is computable in deterministic logarithmic space
(`InFL f`). -/
theorem inFP_to_inFL_of_L_eq_P (hLP : ∀ S : Word → Bool, InP S → InL S)
    {f : Word → Word} (hf : InFP f) : InFL f := by
  obtain ⟨M_len, hqf_len, hM_len⟩ := hLP (lenGraph f) (lenGraph_inP hf)
  obtain ⟨M_bit, hqf_bit, hM_bit⟩ := hLP (bitGraph f) (bitGraph_inP hf)
  obtain ⟨Pf, cf, df, hPf⟩ := hf
  set C := cf + 2
  set D := max df 1
  have hflen : ∀ x : Word, (f x).length ≤ polyBound C D x.length := by
    intro x
    obtain ⟨u, hu⟩ := hPf x
    have ⟨hu_le, hl⟩ := evalProg_bounds _ hu
    have hm := polyBound_mono_params (n := x.length) (le_refl cf) (le_max_left df 1)
    have hlin : x.length + 1 ≤ (x.length + 1) ^ D := Nat.le_self_pow (by dsimp [D]; omega) _
    unfold polyBound at hu_le hm ⊢; dsimp [C, D] at *; nlinarith
  have hqf_out : (bitGraphTransducer M_len M_bit C D).IsQueryFree :=
    bitGraphTransducer_isQueryFree M_len M_bit C D
  refine ⟨bitGraphTransducer M_len M_bit C D, hqf_out, fun x => ?_⟩
  let e := bgStateEquiv M_len M_bit
  let R_sub := max M_len.R M_bit.R
  let dSub := max M_len.d M_bit.d
  let bSub := max M_len.b M_bit.b
  let D1 := max D 1
  let K0 := Nat.log 2 (2 * C + 4) + 3
  let d' := (dSub + 1) * D1
  let b' := (dSub + 1) * (D1 + K0) + bSub + dSub + 4
  let n := x.length
  let B' := regCap d' b' n
  let M_out : LogMachine := LogMachine.ofEquiv
    (by omega) (R := R_sub + 8) (by omega) d' b' e (.inl ⟨0, by omega⟩) (bitGraphStep M_len M_bit)
  have hstep_out := stepLog_ofEquiv_inr (by omega) (by omega) d' b' e (.inl ⟨0, by omega⟩)
    (bitGraphStep M_len M_bit) none emptyOracle x
  change runTransducer M_out x = some (f x)
  have hqf_M_out : M_out.IsQueryFree := hqf_out
  have hB' : 0 < regCap d' b' x.length := regCap_pos d' b' x.length
  let rIdx : Fin (R_sub + 8) := ⟨R_sub, by omega⟩
  let rN : Fin (R_sub + 8) := ⟨R_sub + 1, by omega⟩
  let rTwoN1 : Fin (R_sub + 8) := ⟨R_sub + 2, by omega⟩
  let rVLen : Fin (R_sub + 8) := ⟨R_sub + 3, by omega⟩
  let rZero : Fin (R_sub + 8) := ⟨R_sub + 5, by omega⟩
  let rOne : Fin (R_sub + 8) := ⟨R_sub + 6, by omega⟩
  let rTmp : Fin (R_sub + 8) := ⟨R_sub + 7, by omega⟩
  -- Arithmetic capacity bounds for every `i ≤ (f x).length`
  have hbounds : ∀ i ≤ (f x).length,
      let v := pairWord x (natBits i)
      i < B' ∧ 2 * n + 1 < B' ∧ v.length + 1 < B' ∧
      (∀ M : LogMachine, M.d ≤ dSub → M.b ≤ bSub →
        M.d < B' ∧ M.b < B' ∧ M.d * Nat.log 2 (v.length + 1) + M.b < B' ∧
        regCap M.d M.b v.length < B' ∧ regCap M.d M.b v.length ∣ B') := by
    intro i hi
    dsimp only
    set v := pairWord x (natBits i)
    set L := Nat.log 2 (n + 1)
    have hn1_lt : n + 1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) (n + 1)
    have hc_lt : 2 * C + 4 < 2 ^ (Nat.log 2 (2 * C + 4) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) (2 * C + 4)
    have hpow : (n + 1) ^ D1 ≤ 2 ^ (D1 * (L + 1)) := by
      calc (n + 1) ^ D1 ≤ (2 ^ (L + 1)) ^ D1 := Nat.pow_le_pow_left (Nat.le_of_lt hn1_lt) D1
        _ = 2 ^ ((L + 1) * D1) := (pow_mul 2 _ _).symm
        _ = 2 ^ (D1 * (L + 1)) := by congr 1; ring
    have h1_D1 : 1 ≤ (n + 1) ^ D1 := Nat.one_le_pow D1 (n + 1) (Nat.succ_pos n)
    have hlin_D1 : n + 1 ≤ (n + 1) ^ D1 := Nat.le_self_pow (by dsimp [D1]; omega) _
    have hi_pb : i ≤ polyBound C D1 n :=
      le_trans (le_trans hi (hflen x)) (polyBound_mono_params (le_refl C) (le_max_left D 1))
    have hv_le : v.length + 1 ≤ (2 * C + 4) * (n + 1) ^ D1 := by
      have hnb : (natBits i).length ≤ i := natBits_length_le i
      have hvl : v.length = 2 * n + 1 + (natBits i).length := by rw [pairWord_length]; omega
      unfold polyBound at hi_pb; nlinarith
    have hv_pow : v.length + 1 < 2 ^ (D1 * L + D1 + K0) := by
      calc v.length + 1 ≤ (2 * C + 4) * (n + 1) ^ D1 := hv_le
        _ < 2 ^ (Nat.log 2 (2 * C + 4) + 1) * (n + 1) ^ D1 := Nat.mul_lt_mul_of_pos_right hc_lt (by omega)
        _ ≤ 2 ^ (Nat.log 2 (2 * C + 4) + 1) * 2 ^ (D1 * (L + 1)) := Nat.mul_le_mul_left _ hpow
        _ = 2 ^ (Nat.log 2 (2 * C + 4) + 1 + D1 * (L + 1)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (D1 * L + D1 + K0) := Nat.pow_le_pow_right (by omega) (by dsimp [K0]; nlinarith)
    have hlogv : Nat.log 2 (v.length + 1) ≤ D1 * L + D1 + K0 := by
      have hlt : Nat.log 2 (v.length + 1) < D1 * L + D1 + K0 :=
        (Nat.log_lt_iff_lt_pow (by omega) (Nat.succ_ne_zero _)).mpr hv_pow
      omega
    have hexp_base : D1 * L + D1 + K0 ≤ d' * L + b' := by
      have hmul : D1 * L ≤ (dSub + 1) * D1 * L := by
        have : D1 ≤ (dSub + 1) * D1 := Nat.le_mul_of_pos_left D1 (by omega)
        exact Nat.mul_le_mul_right L this
      have hadd : D1 + K0 ≤ (dSub + 1) * (D1 + K0) := Nat.le_mul_of_pos_left _ (by omega)
      dsimp [d', b']; omega
    have hv_lt_B' : v.length + 1 < B' :=
      lt_of_lt_of_le hv_pow (Nat.pow_le_pow_right (by omega) hexp_base)
    have hi_lt_B' : i < B' := by
      have hi_le : i ≤ (2 * C + 4) * (n + 1) ^ D1 := by unfold polyBound at hi_pb; nlinarith
      have hi_pow : i < 2 ^ (D1 * L + D1 + K0) := by
        calc i ≤ (2 * C + 4) * (n + 1) ^ D1 := hi_le
          _ < 2 ^ (Nat.log 2 (2 * C + 4) + 1) * (n + 1) ^ D1 := Nat.mul_lt_mul_of_pos_right hc_lt (by omega)
          _ ≤ 2 ^ (Nat.log 2 (2 * C + 4) + 1) * 2 ^ (D1 * (L + 1)) := Nat.mul_le_mul_left _ hpow
          _ = 2 ^ (Nat.log 2 (2 * C + 4) + 1 + D1 * (L + 1)) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (D1 * L + D1 + K0) := Nat.pow_le_pow_right (by omega) (by dsimp [K0]; nlinarith)
      exact lt_of_lt_of_le hi_pow (Nat.pow_le_pow_right (by omega) hexp_base)
    have h2n1_lt_B' : 2 * n + 1 < B' := by
      have : 2 * n + 1 ≤ v.length := by rw [pairWord_length]; omega
      omega
    refine ⟨hi_lt_B', h2n1_lt_B', hv_lt_B', fun M hMd hMb => ?_⟩
    have hexp_M : M.d * Nat.log 2 (v.length + 1) + M.b + 1 ≤ d' * L + b' := by
      have h1 : M.d * Nat.log 2 (v.length + 1) ≤ dSub * (D1 * L + D1 + K0) :=
        Nat.mul_le_mul hMd hlogv
      have h2 : dSub * (D1 * L + D1 + K0) = dSub * D1 * L + dSub * (D1 + K0) := by ring
      have h3 : dSub * D1 * L ≤ (dSub + 1) * D1 * L := by
        have : dSub * D1 ≤ (dSub + 1) * D1 := Nat.mul_le_mul_right D1 (by omega)
        exact Nat.mul_le_mul_right L this
      have h4 : dSub * (D1 + K0) ≤ (dSub + 1) * (D1 + K0) :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp [d', b']; omega
    have hBM_lt : regCap M.d M.b v.length < B' := by
      unfold B' regCap; exact Nat.pow_lt_pow_right (by omega) (by dsimp [L] at hexp_M; omega)
    refine ⟨lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by dsimp [b']; omega)),
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by dsimp [b']; omega)),
      lt_trans Nat.lt_two_pow_self hBM_lt, hBM_lt, regCap_dvd_of_le (by dsimp [L] at hexp_M; omega)⟩
  have ⟨_, h2n1_lt, _, _⟩ := hbounds 0 (Nat.zero_le _)
  have h2n1_lt' : 2 * n + 1 < regCap d' b' x.length := h2n1_lt
  have h1_lt : 1 < regCap d' b' x.length := by omega
  have hn_lt : n < regCap d' b' x.length := by omega
  have hreg_ne : ∀ (a b : Nat) (ha : R_sub + a < R_sub + 8) (hb : R_sub + b < R_sub + 8),
      a ≠ b → (⟨R_sub + a, ha⟩ : Fin (R_sub + 8)) ≠ ⟨R_sub + b, hb⟩ :=
    fun _ _ _ _ hab h => hab (by have := congrArg Fin.val h; dsimp at this; omega)
  have hne_N_Idx : rN ≠ rIdx := hreg_ne 1 0 (by omega) (by omega) (by omega)
  have hne_N_Two : rN ≠ rTwoN1 := hreg_ne 1 2 (by omega) (by omega) (by omega)
  have hne_Two_Idx : rTwoN1 ≠ rIdx := hreg_ne 2 0 (by omega) (by omega) (by omega)
  have hne_Z_Idx : rZero ≠ rIdx := hreg_ne 5 0 (by omega) (by omega) (by omega)
  have hne_Z_N : rZero ≠ rN := hreg_ne 5 1 (by omega) (by omega) (by omega)
  have hne_Z_Two : rZero ≠ rTwoN1 := hreg_ne 5 2 (by omega) (by omega) (by omega)
  have hne_Z_One : rZero ≠ rOne := hreg_ne 5 6 (by omega) (by omega) (by omega)
  have hne_One_Idx : rOne ≠ rIdx := hreg_ne 6 0 (by omega) (by omega) (by omega)
  have hne_One_N : rOne ≠ rN := hreg_ne 6 1 (by omega) (by omega) (by omega)
  have hne_One_Two : rOne ≠ rTwoN1 := hreg_ne 6 2 (by omega) (by omega) (by omega)
  have hne_Idx_VLen : rIdx ≠ rVLen := fun h => by
    have := congrArg Fin.val h; dsimp [rIdx, rVLen] at this; omega
  have hne_Idx_Tmp : rIdx ≠ rTmp := fun h => by
    have := congrArg Fin.val h; dsimp [rIdx, rTmp] at this; omega
  -- Startup phase: reaches state `.inl 5` with `rIdx = 0`, `rN = n`, `rTwoN1 = 2n + 1`, `rZero = 0`, `rOne = 1`
  have hstart : ∃ regs5 : RegFile (R_sub + 8) (regCap d' b' x.length),
      ReachesLog none emptyOracle M_out x
        (initCfg M_out n, []) ((e (.inl ⟨5, by omega⟩), regs5), []) ∧
      (regs5 rIdx).val = 0 ∧ (regs5 rN).val = n ∧ (regs5 rTwoN1).val = 2 * n + 1 ∧
      (regs5 rZero).val = 0 ∧ (regs5 rOne).val = 1 := by
    let rg0 : RegFile (R_sub + 8) (regCap d' b' x.length) := fun _ => ⟨0, hB'⟩
    let rg1 := setReg hB' rg0 rOne 1
    let rg2 := setReg hB' rg1 rN n
    let rg3 := setReg hB' rg2 rTwoN1 (n + n)
    let rg4 := setReg hB' rg3 rTwoN1 (2 * n + 1)
    let rg5 := setReg hB' rg4 rIdx 0
    have hrg2_N : (rg2 rN).val = n := by rw [setReg_self, Nat.mod_eq_of_lt hn_lt]
    have h2n_lt : n + n < regCap d' b' x.length := by omega
    have hrg3_Two : (rg3 rTwoN1).val = n + n := by rw [setReg_self, Nat.mod_eq_of_lt h2n_lt]
    have hrg3_One : (rg3 rOne).val = 1 := by
      rw [setReg_ne hB' _ hne_One_Two, setReg_ne hB' _ hne_One_N, setReg_self, Nat.mod_eq_of_lt h1_lt]
    have s0 : stepLog none emptyOracle M_out x ((e (.inl ⟨0, by omega⟩), rg0), []) =
        .inr ((e (.inl ⟨1, by omega⟩), rg1), []) := by
      apply hstep_out; simp only [bitGraphStep]; rfl
    have s1 : stepLog none emptyOracle M_out x ((e (.inl ⟨1, by omega⟩), rg1), []) =
        .inr ((e (.inl ⟨2, by omega⟩), rg2), []) := by
      apply hstep_out; simp only [bitGraphStep]; rfl
    have s2 : stepLog none emptyOracle M_out x ((e (.inl ⟨2, by omega⟩), rg2), []) =
        .inr ((e (.inl ⟨3, by omega⟩), rg3), []) := by
      apply hstep_out; simp only [bitGraphStep, evalRegOp]
      rw [show (rg2 ⟨max M_len.R M_bit.R + 1, by omega⟩).val = n from hrg2_N]
    have s3 : stepLog none emptyOracle M_out x ((e (.inl ⟨3, by omega⟩), rg3), []) =
        .inr ((e (.inl ⟨4, by omega⟩), rg4), []) := by
      apply hstep_out; simp only [bitGraphStep, evalRegOp]
      rw [show (rg3 ⟨max M_len.R M_bit.R + 2, by omega⟩).val = n + n from hrg3_Two,
        show (rg3 ⟨max M_len.R M_bit.R + 6, by omega⟩).val = 1 from hrg3_One, ← two_mul]
    have s4 : stepLog none emptyOracle M_out x ((e (.inl ⟨4, by omega⟩), rg4), []) =
        .inr ((e (.inl ⟨5, by omega⟩), rg5), []) := by
      apply hstep_out; simp only [bitGraphStep]; rfl
    refine ⟨rg5, .step s0 (.step s1 (.step s2 (.step s3 (.step s4 (.refl _))))),
      by rw [setReg_self, Nat.zero_mod],
      by rw [setReg_ne hB' _ hne_N_Idx, setReg_ne hB' _ hne_N_Two, setReg_ne hB' _ hne_N_Two, hrg2_N],
      by rw [setReg_ne hB' _ hne_Two_Idx, setReg_self, Nat.mod_eq_of_lt h2n1_lt'],
      by
        rw [setReg_ne hB' _ hne_Z_Idx, setReg_ne hB' _ hne_Z_Two, setReg_ne hB' _ hne_Z_Two,
          setReg_ne hB' _ hne_Z_N, setReg_ne hB' _ hne_Z_One],
      by rw [setReg_ne hB' _ hne_One_Idx, setReg_ne hB' _ hne_One_Two, hrg3_One]⟩
  -- Outer loop induction on `rem = (f x).length - i`
  have hloop : ∀ rem (i : Nat), i ≤ (f x).length → (f x).length - i = rem →
      ∀ regs : RegFile (R_sub + 8) (regCap d' b' x.length),
        (regs rIdx).val = i → (regs rN).val = n → (regs rTwoN1).val = 2 * n + 1 →
        (regs rZero).val = 0 → (regs rOne).val = 1 →
      ∃ stHalt, ReachesLog none emptyOracle M_out x
          ((e (.inl ⟨5, by omega⟩), regs), (f x).take i) stHalt ∧
        stepLog none emptyOracle M_out x stHalt = .inl true ∧
        stHalt.2 = f x := by
    intro rem
    induction rem with
    | zero =>
      intro i hi hrem regs hIdx hN hTwoN1 hZero hOne
      have hi_eq : i = (f x).length := by omega
      obtain ⟨hi_lt, _, hv1_lt, hM_ok⟩ := hbounds i hi
      set v := pairWord x (natBits i)
      have hv_lt : v.length < regCap d' b' x.length := by dsimp only [B', n] at hv1_lt; omega
      have hlen_bit : natBitsLen i < regCap d' b' x.length := by
        have : natBitsLen i ≤ v.length := by rw [pairWord_length, natBits_length]; omega
        omega
      let rg6 := setReg hB' regs rTmp (natBitsLen i)
      let rg7 := setReg hB' rg6 rVLen v.length
      have hvl_eq : 2 * n + 1 + natBitsLen i = v.length := by
        rw [pairWord_length, natBits_length]; omega
      have s5 : stepLog none emptyOracle M_out x
          ((e (.inl ⟨5, by omega⟩), regs), (f x).take i) =
          .inr ((e (.inl ⟨6, by omega⟩), rg6), (f x).take i) := by
        apply hstep_out; simp only [bitGraphStep, evalRegOp]
        rw [show (regs ⟨max M_len.R M_bit.R, by omega⟩).val = i from hIdx]
      have h2n6 : (rg6 rTwoN1).val = 2 * n + 1 := by
        rw [setReg_ne hB' _ (hreg_ne 2 7 (by omega) (by omega) (by omega)), hTwoN1]
      have htmp6 : (rg6 rTmp).val = natBitsLen i := by
        rw [setReg_self, Nat.mod_eq_of_lt hlen_bit]
      have s6 : stepLog none emptyOracle M_out x
          ((e (.inl ⟨6, by omega⟩), rg6), (f x).take i) =
          .inr ((e (.inl ⟨7, by omega⟩), rg7), (f x).take i) := by
        apply hstep_out; simp only [bitGraphStep, evalRegOp]
        rw [show (rg6 ⟨max M_len.R M_bit.R + 2, by omega⟩).val = 2 * n + 1 from h2n6,
          show (rg6 ⟨max M_len.R M_bit.R + 7, by omega⟩).val = natBitsLen i from htmp6, hvl_eq]
      have s7 : stepLog none emptyOracle M_out x
          ((e (.inl ⟨7, by omega⟩), rg7), (f x).take i) =
          .inr ((e (.inr (.inl (.inl ⟨0, M_len.hR⟩))), rg7), (f x).take i) := by
        apply hstep_out; simp only [bitGraphStep]; split_ifs <;> rfl
      have hlen_res : runDecider M_len v = some false := by
        rw [hM_len v]; simp [lenGraph, v, hi_eq]
      obtain ⟨regsL, hrL, _, _, _, _, _, hOneL⟩ :=
        virtualSubStep11_reaches (hQ := by omega) R_sub d' b' e (.inl ⟨0, by omega⟩)
          (bitGraphStep M_len M_bit) M_len hqf_len (le_max_left _ _)
          (fun s => .inr (.inl s)) (.inr (.inr (.inl ⟨0, M_bit.hR⟩))) (.inl ⟨11, by omega⟩)
          (fun _ => rfl) x i false hlen_res
          ⟨hi_lt, hv1_lt, hM_ok M_len (le_max_left _ _) (le_max_left _ _)⟩
          rg7 ((f x).take i)
          (by rw [show (⟨R_sub, by omega⟩ : Fin (R_sub + 8)) = rIdx from rfl,
            setReg_ne hB' _ hne_Idx_VLen, setReg_ne hB' _ hne_Idx_Tmp, hIdx])
          (by rw [setReg_ne hB' _ (hreg_ne 1 3 (by omega) (by omega) (by omega)),
            setReg_ne hB' _ (hreg_ne 1 7 (by omega) (by omega) (by omega)), hN])
          (by rw [setReg_ne hB' _ (hreg_ne 2 3 (by omega) (by omega) (by omega)),
            setReg_ne hB' _ (hreg_ne 2 7 (by omega) (by omega) (by omega)), hTwoN1])
          (by rw [show (⟨R_sub + 3, by omega⟩ : Fin (R_sub + 8)) = rVLen from rfl,
            setReg_self, Nat.mod_eq_of_lt hv_lt])
          (by rw [setReg_ne hB' _ (hreg_ne 5 3 (by omega) (by omega) (by omega)),
            setReg_ne hB' _ (hreg_ne 5 7 (by omega) (by omega) (by omega)), hZero])
          (by rw [setReg_ne hB' _ (hreg_ne 6 3 (by omega) (by omega) (by omega)),
            setReg_ne hB' _ (hreg_ne 6 7 (by omega) (by omega) (by omega)), hOne])
      simp only [Bool.false_eq_true, ↓reduceIte] at hrL
      have hh : stepLog none emptyOracle M_out x
          ((e (.inl ⟨11, by omega⟩), regsL), (f x).take i) =
          .inl true := by
        apply stepLog_ofEquiv_inl; simp only [bitGraphStep]
        rw [show (regsL ⟨max M_len.R M_bit.R + 6, by omega⟩).val = 1 from hOneL]; rfl
      exact ⟨_, .step s5 (.step s6 (.step s7 hrL)), hh, by rw [hi_eq, List.take_length]⟩
    | succ rem ih =>
      intro i hi hrem regs hIdx hN hTwoN1 hZero hOne
      have hi_lt_fx : i < (f x).length := by omega
      obtain ⟨hi_lt, _, hv1_lt, hM_ok⟩ := hbounds i hi
      set v := pairWord x (natBits i)
      have hv_lt : v.length < regCap d' b' x.length := by dsimp only [B', n] at hv1_lt; omega
      have hlen_bit : natBitsLen i < regCap d' b' x.length := by
        have : natBitsLen i ≤ v.length := by rw [pairWord_length, natBits_length]; omega
        omega
      let rg6 := setReg hB' regs rTmp (natBitsLen i)
      let rg7 := setReg hB' rg6 rVLen v.length
      have hvl_eq : 2 * n + 1 + natBitsLen i = v.length := by
        rw [pairWord_length, natBits_length]; omega
      have s5 : stepLog none emptyOracle M_out x
          ((e (.inl ⟨5, by omega⟩), regs), (f x).take i) =
          .inr ((e (.inl ⟨6, by omega⟩), rg6), (f x).take i) := by
        apply hstep_out; simp only [bitGraphStep, evalRegOp]
        rw [show (regs ⟨max M_len.R M_bit.R, by omega⟩).val = i from hIdx]
      have h2n6 : (rg6 rTwoN1).val = 2 * n + 1 := by
        rw [setReg_ne hB' _ (hreg_ne 2 7 (by omega) (by omega) (by omega)), hTwoN1]
      have htmp6 : (rg6 rTmp).val = natBitsLen i := by
        rw [setReg_self, Nat.mod_eq_of_lt hlen_bit]
      have s6 : stepLog none emptyOracle M_out x
          ((e (.inl ⟨6, by omega⟩), rg6), (f x).take i) =
          .inr ((e (.inl ⟨7, by omega⟩), rg7), (f x).take i) := by
        apply hstep_out; simp only [bitGraphStep, evalRegOp]
        rw [show (rg6 ⟨max M_len.R M_bit.R + 2, by omega⟩).val = 2 * n + 1 from h2n6,
          show (rg6 ⟨max M_len.R M_bit.R + 7, by omega⟩).val = natBitsLen i from htmp6, hvl_eq]
      have s7 : stepLog none emptyOracle M_out x
          ((e (.inl ⟨7, by omega⟩), rg7), (f x).take i) =
          .inr ((e (.inr (.inl (.inl ⟨0, M_len.hR⟩))), rg7), (f x).take i) := by
        apply hstep_out; simp only [bitGraphStep]; split_ifs <;> rfl
      have hlen_res : runDecider M_len v = some true := by
        rw [hM_len v]; simp [lenGraph, v, hi_lt_fx]
      obtain ⟨regsL, hrL, hIdxL, hNL, hTwoN1L, hVLenL, hZeroL, hOneL⟩ :=
        virtualSubStep11_reaches (hQ := by omega) R_sub d' b' e (.inl ⟨0, by omega⟩)
          (bitGraphStep M_len M_bit) M_len hqf_len (le_max_left _ _)
          (fun s => .inr (.inl s)) (.inr (.inr (.inl ⟨0, M_bit.hR⟩))) (.inl ⟨11, by omega⟩)
          (fun _ => rfl) x i true hlen_res
          ⟨hi_lt, hv1_lt, hM_ok M_len (le_max_left _ _) (le_max_left _ _)⟩
          rg7 ((f x).take i)
          (by rw [show (⟨R_sub, by omega⟩ : Fin (R_sub + 8)) = rIdx from rfl,
            setReg_ne hB' _ hne_Idx_VLen, setReg_ne hB' _ hne_Idx_Tmp, hIdx])
          (by rw [setReg_ne hB' _ (hreg_ne 1 3 (by omega) (by omega) (by omega)),
            setReg_ne hB' _ (hreg_ne 1 7 (by omega) (by omega) (by omega)), hN])
          (by rw [setReg_ne hB' _ (hreg_ne 2 3 (by omega) (by omega) (by omega)),
            setReg_ne hB' _ (hreg_ne 2 7 (by omega) (by omega) (by omega)), hTwoN1])
          (by rw [show (⟨R_sub + 3, by omega⟩ : Fin (R_sub + 8)) = rVLen from rfl,
            setReg_self, Nat.mod_eq_of_lt hv_lt])
          (by rw [setReg_ne hB' _ (hreg_ne 5 3 (by omega) (by omega) (by omega)),
            setReg_ne hB' _ (hreg_ne 5 7 (by omega) (by omega) (by omega)), hZero])
          (by rw [setReg_ne hB' _ (hreg_ne 6 3 (by omega) (by omega) (by omega)),
            setReg_ne hB' _ (hreg_ne 6 7 (by omega) (by omega) (by omega)), hOne])
      simp only [↓reduceIte] at hrL
      let fx := f x
      let bit : Bool := fx[i]'hi_lt_fx
      have hbit_res : runDecider M_bit v = some bit := by
        rw [hM_bit v]; simp [bitGraph, v, listGet?, List.getElem?_eq_getElem hi_lt_fx, bit, fx]
      obtain ⟨regsB, hrB, hIdxB, hNB, hTwoN1B, _, hZeroB, hOneB⟩ :=
        virtualSubStep11_reaches (hQ := by omega) R_sub d' b' e (.inl ⟨0, by omega⟩)
          (bitGraphStep M_len M_bit) M_bit hqf_bit (le_max_right _ _)
          (fun s => .inr (.inr s)) (.inl ⟨9, by omega⟩) (.inl ⟨8, by omega⟩)
          (fun _ => rfl) x i bit hbit_res
          ⟨hi_lt, hv1_lt, hM_ok M_bit (le_max_right _ _) (le_max_right _ _)⟩
          regsL ((f x).take i) hIdxL hNL hTwoN1L hVLenL hZeroL hOneL
      have htake_succ : (f x).take (i + 1) = (f x).take i ++ [bit] :=
        List.take_succ_eq_append_getElem hi_lt_fx
      have sEmit : stepLog none emptyOracle M_out x
          ((e (if bit then .inl ⟨9, by omega⟩ else .inl ⟨8, by omega⟩), regsB), (f x).take i) =
          .inr ((e (.inl ⟨10, by omega⟩), regsB), (f x).take (i + 1)) := by
        rw [htake_succ]; cases hbit : bit
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply hstep_out; simp only [bitGraphStep, appendBuf]
        · simp only [↓reduceIte]
          apply hstep_out; simp only [bitGraphStep, appendBuf]
      let regsNext := setReg hB' regsB rIdx (i + 1)
      have hi1_lt : i + 1 < regCap d' b' x.length := (hbounds (i + 1) (by omega)).1
      have sInc : stepLog none emptyOracle M_out x
          ((e (.inl ⟨10, by omega⟩), regsB), (f x).take (i + 1)) =
          .inr ((e (.inl ⟨5, by omega⟩), regsNext), (f x).take (i + 1)) := by
        apply hstep_out; simp only [bitGraphStep, evalRegOp]
        rw [show (regsB ⟨max M_len.R M_bit.R, by omega⟩).val = i from hIdxB,
          show (regsB ⟨max M_len.R M_bit.R + 6, by omega⟩).val = 1 from hOneB]
      obtain ⟨stHalt, hrRest, hh, hout_eq⟩ := ih (i + 1) (by omega) (by omega) regsNext
        (by rw [setReg_self, Nat.mod_eq_of_lt hi1_lt])
        (by rw [setReg_ne hB' _ hne_N_Idx, hNB])
        (by rw [setReg_ne hB' _ hne_Two_Idx, hTwoN1B])
        (by rw [setReg_ne hB' _ hne_Z_Idx, hZeroB])
        (by rw [setReg_ne hB' _ hne_One_Idx, hOneB])
      exact ⟨stHalt, .step s5 (.step s6 (.step s7
        (reachesLog_trans hrL (reachesLog_trans hrB (.step sEmit (.step sInc hrRest)))))),
        hh, hout_eq⟩
  obtain ⟨regs5, hrStart, hIdx5, hN5, hTwoN15, hZero5, hOne5⟩ := hstart
  obtain ⟨stHalt, hrLoop, hh, hout_eq⟩ := hloop (f x).length 0 (Nat.zero_le _) (by omega)
    regs5 hIdx5 hN5 hTwoN15 hZero5 hOne5
  have hfull := reachesLog_trans hrStart (by simpa using hrLoop)
  have htr := (runDecider_of_reaches_halt hqf_M_out x hfull hh).2
  rwa [hout_eq] at htr

/-- **Flagship Theorem 4 (BST 1993 — Exact `L = P` Collapse Equivalence):**
The following three statements are equivalent:
1. `L = P` (`∀ S, InP S → InL S`);
2. Logspace and polynomial-time many-one reductions coincide everywhere
   (`∀ A B, RedManyOneP A B ↔ RedManyOneL A B`);
3. Every nontrivial `≤_m^p`-complete language for `InP` is `≤_m^L`-complete for `InP`. -/
theorem bst93_L_eq_P_iff_manyOne_coincide :
    ((∀ S : Word → Bool, InP S → InL S) ↔
      (∀ A B : Word → Bool, RedManyOneP A B ↔ RedManyOneL A B)) ∧
    ((∀ A B : Word → Bool, RedManyOneP A B ↔ RedManyOneL A B) ↔
      (∀ A : Word → Bool, NontrivialLang A → InP A →
        IsComplete InP RedManyOneP A → IsComplete InP RedManyOneL A)) := by
  have h12 : (∀ S : Word → Bool, InP S → InL S) →
      (∀ A B : Word → Bool, RedManyOneP A B ↔ RedManyOneL A B) := by
    intro hLP A B
    exact ⟨fun ⟨f, hf, hAB⟩ => ⟨f, inFP_to_inFL_of_L_eq_P hLP hf, hAB⟩, redManyOneL_to_redManyOneP⟩
  have h23 : (∀ A B : Word → Bool, RedManyOneP A B ↔ RedManyOneL A B) →
      (∀ A : Word → Bool, NontrivialLang A → InP A →
        IsComplete InP RedManyOneP A → IsComplete InP RedManyOneL A) := by
    intro hEq A _ _ hcomp
    exact ⟨hcomp.1, fun L hL => (hEq L A).mp (hcomp.2 L hL)⟩
  have h31 : (∀ A : Word → Bool, NontrivialLang A → InP A →
        IsComplete InP RedManyOneP A → IsComplete InP RedManyOneL A) →
      (∀ S : Word → Bool, InP S → InL S) := by
    intro h3 S hS
    have hP_sing : InP singletonTrue := inL_to_inP inL_singletonTrue
    have hcompP : IsComplete InP RedManyOneP singletonTrue :=
      nontrivial_inP_redManyOneP_complete nontrivial_singletonTrue hP_sing
    have hcompL : IsComplete InP RedManyOneL singletonTrue :=
      h3 singletonTrue nontrivial_singletonTrue hP_sing hcompP
    exact redManyOneL_singletonTrue_inL (hcompL.2 S hS)
  exact ⟨⟨h12, fun h2 => h31 (h23 h2)⟩, ⟨h23, fun h3 => h12 (h31 h3)⟩⟩

/-- **Parallel `L = P = NP` Collapse Criterion (BST 1993):**
`L = NP` (`∀ S, InNP S → InL S`) holds iff every nontrivial language in `InNP` is
`≤_m^L`-complete for `InNP`; moreover, under `L = NP`, Ladner–Lynch logspace Turing reductions
and logspace many-one reductions coincide between any `S ∈ InNP` and any nontrivial `A ∈ InNP`. -/
theorem bst93_L_eq_NP_collapse_equivalences :
    ((∀ S : Word → Bool, InNP S → InL S) ↔
      (∀ A : Word → Bool, NontrivialLang A → InNP A → IsComplete InNP RedManyOneL A)) ∧
    ((∀ S : Word → Bool, InNP S → InL S) →
      ∀ S A : Word → Bool, InNP S → NontrivialLang A → InNP A →
        (RedTuringLLL S A ↔ RedManyOneL S A)) := by
  have hL_eq_NP : (∀ S : Word → Bool, InNP S → InL S) ↔
      (∀ A : Word → Bool, NontrivialLang A → InNP A → IsComplete InNP RedManyOneL A) := by
    constructor
    · intro hLNP A hnt hA
      have hLP : ∀ S, InP S → InL S := fun S hS => hLNP S (inP_to_inNP hS)
      have hP_A : InP A := inL_to_inP (hLNP A hA)
      have hcompP : IsComplete InP RedManyOneP A := nontrivial_inP_redManyOneP_complete hnt hP_A
      refine ⟨hA, fun L hL => ?_⟩
      have hP_L : InP L := inL_to_inP (hLNP L hL)
      exact (bst93_L_eq_P_iff_manyOne_coincide.1.mp hLP L A).mp (hcompP.2 L hP_L)
    · intro hall S hS
      have hNP_sing : InNP singletonTrue := inP_to_inNP (inL_to_inP inL_singletonTrue)
      have hcompL : IsComplete InNP RedManyOneL singletonTrue :=
        hall singletonTrue nontrivial_singletonTrue hNP_sing
      exact redManyOneL_singletonTrue_inL (hcompL.2 S hS)
  refine ⟨hL_eq_NP, fun hLNP S A hS hnt hA => ?_⟩
  exact ⟨fun _ => (hL_eq_NP.mp hLNP A hnt hA).2 S hS, redManyOneL_to_redTuringLLL⟩

/-! ## Section 3: Sharpness Results

We establish two complementary sharpness results explaining the exact structural mechanism behind
the BST 1993 collapse and separations:

1. **Persistent Read/Write Oracle Tape Sharpness (`PersistentOracleMachine`):**
   If a machine retains a `poly(n)` read/write oracle-worktape across queries instead of erasing
   the write-only oracle tape upon every query (as in Ladner–Lynch), it simulates every
   polynomial-time Turing reduction (`RedTuringP`)—and hence is strictly stronger than
   `RedTuringLLL` on `InEXP`.
2. **Adaptive vs. Non-Adaptive Pointer-Tree Tightness (`treeOracle`):**
   On depth-`k` binary pointer trees with `2^k` hidden leaves, `k` adaptive prefix queries
   recover the unique hidden path (and `k + 1` adaptive queries decide the leaf value), whereas
   every non-adaptive query set of size `< 2^k` (in particular `< 2^k - 1`) fails to distinguish
   two tree oracles with opposite leaf values. -/

/-- A persistent-tape oracle machine retaining a `poly(n)` read/write state buffer across queries
(unlike Ladner–Lynch write-only erase-on-query semantics): modeled by a clocked execution stack
over `BSTProg` where oracle queries leave the persistent worktape intact. -/
structure PersistentOracleMachine : Type where
  -- Persistent-tape program.
  prog : BSTProg
  -- Multiplicative polynomial step coefficient.
  c : Nat
  -- Polynomial step degree.
  d : Nat

/-- Clocked persistent-tape oracle evaluation: executes `M.prog` with persistent read/write
intermediate values and oracle access `O` for `polyBound M.c M.d |x|` steps. -/
def runPersistentOracle (O : Word → Bool) (M : PersistentOracleMachine) (x : Word) : Option Bool :=
  (evalProg O M.prog (polyBound M.c M.d x.length) x).map (fun p => wordToBool p.1)

/-- Reducibility via a polynomial-step persistent-oracle-tape machine. -/
def RedPersistentOracle (A B : Word → Bool) : Prop :=
  ∃ M : PersistentOracleMachine, ∀ x : Word, runPersistentOracle B M x = some (A x)

/-- **Sharpness 1A (Unbounded Persistent Oracle Tape Simulates `≤_T^p`):**
Dropping Ladner–Lynch's write-only erase-on-query discipline in favor of a persistent `poly(n)`
read/write oracle-worktape allows simulation of every polynomial-time Turing reduction. -/
theorem unbounded_oracle_tape_simulates_poly_turing {A B : Word → Bool}
    (h : RedTuringP A B) : RedPersistentOracle A B := by
  obtain ⟨P, c, d, hP⟩ := h
  refine ⟨⟨P, c, d⟩, fun x => ?_⟩
  obtain ⟨u, hu⟩ := hP x
  simp [runPersistentOracle, hu]

/-- **Sharpness 1B (Strict Separation of Persistent Oracle Tape vs. Ladner–Lynch on `InEXP`):**
The language `B_tree ∈ InEXP` is `RedPersistentOracle`-complete for `InEXP` yet fails to be
`RedTuringLLL`-complete for `InEXP`, showing that Ladner–Lynch's erase-on-query discipline is
strictly necessary for `≤_T^{LL-L} ⊆ ≤_{tt}^p`. -/
theorem persistent_oracle_strictly_stronger_than_LL_on_EXP :
    ∃ B : Word → Bool,
      InEXP B ∧ IsComplete InEXP RedPersistentOracle B ∧ ¬ IsComplete InEXP RedTuringLLL B := by
  obtain ⟨B, hBexp, hBT, _, hBnotLL, _, _⟩ := bst93_exp_poly_turing_complete_not_ll_logspace_complete
  exact ⟨B, hBexp, ⟨hBexp, fun L hL => unbounded_oracle_tape_simulates_poly_turing (hBT.2 L hL)⟩,
    hBnotLL⟩

/-- Depth-`k` pointer-tree oracle: responds `true` to prefix queries `pairWord [false] u` iff
`u <+: path`, and responds `leafVal` to leaf query `pairWord [true] w` iff `w = path`. -/
def treeOracle (path : Word) (leafVal : Bool) (q : Word) : Bool :=
  match unpairWord q with
  | some ([false], u) => decide (u <+: path)
  | some ([true], w) => if w = path then leafVal else false
  | _ => false

/-- `k`-step adaptive prefix-chasing loop recovering the hidden `k`-bit path bit-by-bit using
exactly `k` adaptive prefix queries to `O`. -/
def adaptivePathChaseAux (O : Word → Bool) : Nat → Word → Word
  | 0, acc => acc
  | k + 1, acc =>
    let nextBit := O (pairWord [false] (acc ++ [true]))
    adaptivePathChaseAux O k (acc ++ [nextBit])

/-- Recovers the hidden `k`-bit path via `k` adaptive prefix queries to `O`. -/
def adaptivePathChase (O : Word → Bool) (k : Nat) : Word :=
  adaptivePathChaseAux O k []

/-- Decides the hidden leaf bit via `k` adaptive prefix queries followed by 1 leaf query (`k + 1`
adaptive queries total). -/
def adaptiveLeafChase (O : Word → Bool) (k : Nat) : Bool :=
  O (pairWord [true] (adaptivePathChase O k))

private theorem adaptivePathChaseAux_exact (path : Word) (leafVal : Bool) :
    ∀ k (pref : Word), pref.length + k = path.length → pref = path.take pref.length →
      adaptivePathChaseAux (treeOracle path leafVal) k pref = path := by
  intro k
  induction k with
  | zero =>
    intro pref hlen htake
    have : pref.length = path.length := by omega
    simp only [adaptivePathChaseAux]
    rw [htake, this, List.take_length]
  | succ k ih =>
    intro pref hlen htake
    simp only [adaptivePathChaseAux]
    have hi : pref.length < path.length := by omega
    have hq : treeOracle path leafVal (pairWord [false] (pref ++ [true])) = path[pref.length]'hi := by
      simp only [treeOracle, unpairWord_pairWord]
      have hsucc : path.take (pref.length + 1) = pref ++ [path[pref.length]'hi] := by
        rw [List.take_succ_eq_append_getElem hi, ← htake]
      cases hb : path[pref.length]'hi with
      | true =>
        have hpref : pref ++ [true] <+: path := by
          rw [← hb, ← hsucc]; exact List.take_prefix (pref.length + 1) path
        simp [hpref]
      | false =>
        have hnot : ¬ (pref ++ [true] <+: path) := by
          rintro ⟨t, ht⟩
          have hget := congrArg (fun l => listGet? l pref.length) ht
          have hl : listGet? (pref ++ [true] ++ t) pref.length = some true := by
            rw [listGet?, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]
            rfl
          have hr : listGet? path pref.length = some false := by
            rw [listGet?, List.getElem?_eq_getElem hi, hb]
          rw [hl, hr] at hget; cases hget
        simp [hnot]
    rw [hq]
    have hsucc : pref ++ [path[pref.length]'hi] = path.take (pref.length + 1) := by
      rw [List.take_succ_eq_append_getElem hi, ← htake]
    apply ih (pref ++ [path[pref.length]'hi]) (by simp; omega)
    simpa [List.length_append] using hsucc

/-- **Sharpness 2A (`k`-Step Adaptive Recovery):** For every depth `k`, every `k`-bit path `path`,
and every leaf bit `leafVal`, `k` adaptive prefix queries recover `path` exactly and `k + 1`
adaptive queries recover `leafVal` exactly. -/
theorem adaptivePathChase_exact (k : Nat) (path : Word) (hpath : path.length = k) (leafVal : Bool) :
    adaptivePathChase (treeOracle path leafVal) k = path ∧
    adaptiveLeafChase (treeOracle path leafVal) k = leafVal := by
  have hp : adaptivePathChase (treeOracle path leafVal) k = path :=
    adaptivePathChaseAux_exact path leafVal k [] (by simp [hpath]) (by simp)
  exact ⟨hp, by simp [adaptiveLeafChase, hp, treeOracle]⟩

/-- **Sharpness 2B (Non-Adaptive Fooling Tightness on Depth-`k` Pointer Trees):**
For every depth `k` and every non-adaptive query list `qs` of size `< 2 ^ k` (in particular
`< 2 ^ k - 1`), there exists a `k`-bit hidden path `path` whose opposite-leaf tree oracles
`treeOracle path true` and `treeOracle path false` return identical answer vectors on `qs`—so no
non-adaptive evaluator reading `qs` can distinguish them, whereas `k + 1` adaptive queries always
succeed. -/
theorem nonadaptive_tree_fooling_tight (k : Nat) (qs : List Word) (hqs : qs.length < 2 ^ k) :
    ∃ path : Word, path.length = k ∧
      qs.map (treeOracle path true) = qs.map (treeOracle path false) ∧
      adaptiveLeafChase (treeOracle path true) k ≠ adaptiveLeafChase (treeOracle path false) k := by
  let leafPaths : List Word := qs.filterMap fun q =>
    match unpairWord q with
    | some ([true], w) => some w
    | _ => none
  have hlen_lp : leafPaths.length ≤ qs.length := List.length_filterMap_le _ qs
  have hcard : (wordsOfLen k).length = 2 ^ k := PNP.ConstructiveKarpLipton.wordsOfLen_length k
  obtain ⟨path, hmem, hnotmem⟩ :=
    exists_not_mem_of_nodup_lt (wordsOfLen_nodup k) (by omega : leafPaths.length < (wordsOfLen k).length)
  have hpath_len : path.length = k := (mem_wordsOfLen_iff k path).mp hmem
  have hmiss : pairWord [true] path ∉ qs := by
    intro hq
    apply hnotmem
    exact List.mem_filterMap.mpr ⟨pairWord [true] path, hq, by simp⟩
  have hmap : qs.map (treeOracle path true) = qs.map (treeOracle path false) := by
    apply List.map_congr_left
    intro q hq
    unfold treeOracle
    cases h1 : unpairWord q with
    | none => rfl
    | some r =>
      rcases r with ⟨tag, rest⟩
      cases tag with
      | nil => rfl
      | cons b bs =>
        cases b with
        | false => cases bs <;> rfl
        | true =>
          cases bs with
          | cons _ _ => rfl
          | nil =>
            have hne : rest ≠ path := by
              intro hEq; subst hEq
              have hq_eq : q = pairWord [true] rest := unpairWord_sound h1
              rw [hq_eq] at hq; exact hmiss hq
            simp [hne]
  have ⟨_, hT⟩ := adaptivePathChase_exact k path hpath_len true
  have ⟨_, hF⟩ := adaptivePathChase_exact k path hpath_len false
  exact ⟨path, hpath_len, hmap, by rw [hT, hF]; decide⟩

/-! ## Section 4: Executable `decide` Witnesses -/

/-- Concrete 4-configuration Ladner–Lynch logspace oracle machine (`Q = 2, R = 1, d = 0, b = 1`,
`cfgCount = 4` on every input): queries `O []` from configuration `(0, 0)` and halts in state `1`
with the oracle's answer bit. -/
def witnessLLMachine : LLOracleMachine where
  Q := 2
  hQ := by decide
  R := 1
  hR := by decide
  d := 0
  b := 1
  init := ⟨0, by decide⟩
  step := fun q =>
    if q.val = 0 then .queryOracle ⟨0, by decide⟩ ⟨1, by decide⟩
    else .halt ⟨0, by decide⟩

/-- **Executable `decide` Witness 1 (4-Configuration Ladner–Lynch Truth-Table Compilation):**
Directly verified in the Lean kernel by `decide`: `witnessLLMachine` has exactly `4`
configurations, `llQueries` compiles it to a `4`-query non-adaptive list, and `llEvalTT` agrees
exactly with `runLL` across four distinct concrete oracles. -/
theorem witness_ll_4cfg_compilation_decide :
    cfgCount witnessLLMachine 0 = 4 ∧
    (llQueries witnessLLMachine []).length = 4 ∧
    llEvalTT witnessLLMachine [] ((llQueries witnessLLMachine []).map (fun _ => false)) = false ∧
    runLL (fun _ => false) witnessLLMachine [] = some false ∧
    llEvalTT witnessLLMachine [] ((llQueries witnessLLMachine []).map (fun _ => true)) = true ∧
    runLL (fun _ => true) witnessLLMachine [] = some true ∧
    llEvalTT witnessLLMachine [] ((llQueries witnessLLMachine []).map (fun w => decide (w = []))) = true ∧
    runLL (fun w => decide (w = [])) witnessLLMachine [] = some true ∧
    llEvalTT witnessLLMachine [] ((llQueries witnessLLMachine []).map (fun w => decide (w = [true]))) = false ∧
    runLL (fun w => decide (w = [true])) witnessLLMachine [] = some false := by
  decide

/-- Concrete hidden 3-bit path `[true, true, true]` for the depth-3 pointer-tree fooling witness. -/
def witnessHiddenPath3 : Word :=
  [true, true, true]

/-- Concrete 7-query (`= 2^3 - 1`) non-adaptive query list covering 7 of the 8 depth-3 leaves
while missing `witnessHiddenPath3`. -/
def witnessNonAdaptive7 : List Word :=
  [ pairWord [true] [false, false, false],
    pairWord [true] [false, false, true],
    pairWord [true] [false, true, false],
    pairWord [true] [false, true, true],
    pairWord [true] [true, false, false],
    pairWord [true] [true, false, true],
    pairWord [true] [true, true, false] ]

/-- **Executable `decide` Witness 2 (Depth-3, 7-Query Non-Adaptive Fooling vs. 3-Step Adaptive
Chase):** Directly verified in the Lean kernel by `decide`: `witnessNonAdaptive7` has length
`7 = 2^3 - 1` and yields identical answer vectors on `treeOracle witnessHiddenPath3 true` and
`treeOracle witnessHiddenPath3 false`, while 3 adaptive prefix queries recover `witnessHiddenPath3`
and distinguish the opposite leaf values. -/
theorem witness_depth3_adaptive_vs_7nonadaptive_decide :
    witnessNonAdaptive7.length = 7 ∧
    witnessNonAdaptive7.map (treeOracle witnessHiddenPath3 true) =
      witnessNonAdaptive7.map (treeOracle witnessHiddenPath3 false) ∧
    adaptivePathChase (treeOracle witnessHiddenPath3 true) 3 = witnessHiddenPath3 ∧
    adaptiveLeafChase (treeOracle witnessHiddenPath3 true) 3 = true ∧
    adaptiveLeafChase (treeOracle witnessHiddenPath3 false) 3 = false := by
  decide

end PNP.BST93
