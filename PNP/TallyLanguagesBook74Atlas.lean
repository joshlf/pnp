/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.Book74TallyNPvsEAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Book (1974) Tally Languages & Translational Hierarchy: Five-Bridge Atlas

This capstone module connects Ronald V. Book's 1974 tally-language and translational-padding
hierarchy (`PNP.Book74TallyAndPaddingCore`, `PNP.Book74TranslationalHierarchyCore`, and
`PNP.Book74TallyNPvsEAndSharpnessTheorem`) to five public `PNP` modules via concrete,
non-vacuous structural bridges:

1. **`PNP.FiniteAutomata` (`Section 1`):**
   - Finite tally word lists compiled by `PNP.FiniteAutomata.compile` are both tally and regular.
   - Infinite periodic tally languages `{ 1^(a + p * k) | k : ℕ }` (`0 < p`) are recognized by an
     explicit finite automaton (`periodicTallyDFA`) and decided in `0` work space and `|u| + 2`
     time by a concrete `0`-work-tape `StepMachine` (`periodicTallyTM`), placing them in
     `IsTally ∩ IsRegular ∩ InLOGSPACE ∩ InP`.

2. **`PNP.ComputablePeanoProof` (`Section 2`):**
   - Primitive-recursive proofs for `quadPad`, `fun n => 2 ^ n - 1`, and the unary tally-indexed
     Peano proof recognizer `peanoProofTallyLang`, paired with
     `PNP.ComputablePeanoProof.checkProofPeanoNat_primrec` and `primrecPred_proof_peano`.

3. **`PNP.CKSAPTimeEqPSPACETheorem` (`Section 3`):**
   - Exact arithmetic bridge proving `bitsToNat w = PNP.CKSAPTimeEqPSPACETheorem.bitsVal w` and
     `binToNat (bitsOf W i) = i + 2 ^ W - 1`, paired with CKS's `APTIME = PSPACE`,
     `ALOGSPACE ⊆ P`, `APSPACE ⊆ EXPTIME`, and Book's `LINSPACE = NLINSPACE ↔ no tally in NL \ L`
     and `L = NL → PSPACE = NPSPACE`.

4. **`PNP.SelfReduciblePSPACE` (`Section 4`):**
   - Connects Book's upward padding collapse and exponential `toTally` blowup to QBF witness
     asymmetry (`sat_one_branch_witness` vs. `universal_one_sided_spoofing_barrier`) and
     `OracleQBFClosure.no_uniform_qbf_collapsing_solver`.

5. **`PNP.GrandBarrierSynthesis` (`Section 5`):**
   - Grand synthesis uniting Book's tally/padding hierarchy and sharpness theorems with the
     constructive choice-free active-variable SAT and Shannon lower-bound results and
     `four_barrier_and_escape_route_synthesis`.
-/

namespace PNP.Book74.Atlas

open PNP.Book74

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` (Finite & Periodic Tally DFAs) -/

/-- Finite tally language compiled from a list of unary lengths via `PNP.FiniteAutomata.decideWord`. -/
def finiteTallyLang (lens : List ℕ) : Language :=
  fun u => PNP.FiniteAutomata.decideWord (lens.map unary) u

/-- Every finite tally language compiled from unary lengths is a tally language. -/
theorem finiteTallyLang_isTally (lens : List ℕ) : IsTally (finiteTallyLang lens) := by
  intro u hu b hb
  have hmem : u ∈ lens.map unary := (PNP.FiniteAutomata.decideWord_iff (lens.map unary) u).mp hu
  rcases List.mem_map.mp hmem with ⟨n, _, rfl⟩
  exact List.eq_of_mem_replicate hb

/-- Every finite tally language is regular (recognized by `PNP.FiniteAutomata.compile`). -/
theorem finiteTallyLang_isRegular (lens : List ℕ) :
    _root_.Language.IsRegular ({u | finiteTallyLang lens u = true} : _root_.Language Bool) := by
  have heq : ({u | finiteTallyLang lens u = true} : _root_.Language Bool) =
      {input | input ∈ lens.map unary} := by
    ext u
    exact PNP.FiniteAutomata.decideWord_iff (lens.map unary) u
  rw [heq]
  exact PNP.FiniteAutomata.list_language_regular (lens.map unary)

/-- Infinite periodic tally language `{ 1^(a + p * k) | k : ℕ }` for offset `a` and period `p`. -/
def periodicTallyLang (a p : ℕ) : Language :=
  fun u => isUnaryWord u && decide (a ≤ u.length ∧ (u.length - a) % p = 0)

/-- Every periodic tally language is a tally language. -/
theorem periodicTallyLang_isTally (a p : ℕ) : IsTally (periodicTallyLang a p) := by
  intro u hu b hb
  simp only [periodicTallyLang, Bool.and_eq_true] at hu
  exact (isUnaryWord_eq_true_iff u).mp hu.1 b hb

/-- Transition step on the `a + p` counting states of a periodic tally automaton (`0 < p`). -/
def periodicNextState (a p : ℕ) (hp : 0 < p) (s : Fin (a + p)) : Fin (a + p) :=
  if h : s.val + 1 < a + p then ⟨s.val + 1, h⟩ else ⟨a, by omega⟩

/-- Concrete `DFA` over `Bool` recognizing `periodicTallyLang a p` (`0 < p`). -/
def periodicTallyDFA (a p : ℕ) (hp : 0 < p) : DFA Bool (Option (Fin (a + p))) where
  step s b :=
    match s, b with
    | some st, true => some (periodicNextState a p hp st)
    | _, _ => none
  start := some ⟨0, by omega⟩
  accept := {some ⟨a, by omega⟩}

/-- Helper: feeding a `false` bit into `periodicTallyDFA` traps in the dead sink `none`. -/
theorem periodicTallyDFA_evalFrom_none (a p : ℕ) (hp : 0 < p) (u : Word) :
    (periodicTallyDFA a p hp).evalFrom none u = none := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
    rw [DFA.evalFrom_cons]
    exact ih

/-- Helper: exact state reached by `periodicTallyDFA` on any unary word `unary n`. -/
theorem periodicTallyDFA_evalFrom_unary (a p : ℕ) (hp : 0 < p) (n : ℕ) :
    (periodicTallyDFA a p hp).evalFrom (some ⟨0, by omega⟩) (unary n) =
      some ⟨if n < a then n else a + (n - a) % p, by
        split_ifs
        · omega
        · have := Nat.mod_lt (n - a) hp; omega⟩ := by
  induction n with
  | zero =>
    by_cases ha : 0 < a
    · simp [unary, ha]
    · have ha0 : a = 0 := by omega
      subst ha0
      simp [unary]
  | succ n ih =>
    rw [unary, List.replicate_succ', DFA.evalFrom_append_singleton]
    change (periodicTallyDFA a p hp).step
      ((periodicTallyDFA a p hp).evalFrom (some ⟨0, by omega⟩) (unary n)) true = _
    rw [ih]
    simp only [periodicTallyDFA, periodicNextState, Option.some.injEq, Fin.ext_iff]
    by_cases h1 : n < a
    · simp only [h1, ↓reduceIte]
      have hlt : n + 1 < a + p := by omega
      simp only [hlt, ↓reduceDIte]
      by_cases h2 : n + 1 < a
      · simp [h2]
      · have hna : n + 1 = a := by omega
        simp [hna]
    · have hge : ¬ (n + 1 < a) := by omega
      simp only [h1, hge, ↓reduceIte]
      have hmod_lt : (n - a) % p < p := Nat.mod_lt (n - a) hp
      have hsub : n + 1 - a = (n - a) + 1 := by omega
      by_cases hwrap : a + (n - a) % p + 1 < a + p
      · simp only [hwrap, ↓reduceDIte, hsub]
        have hltp : (n - a) % p + 1 < p := by omega
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < p by omega)]
        rw [Nat.mod_eq_of_lt hltp]
        omega
      · simp only [hwrap, ↓reduceDIte, hsub]
        have heqp : (n - a) % p + 1 = p := by omega
        have hzero : (n - a + 1) % p = 0 := by
          rw [Nat.add_mod, show 1 % p = 1 % p from rfl]
          have : ((n - a) % p + 1) % p = 0 := by rw [heqp, Nat.mod_self]
          simpa [Nat.add_mod] using this
        omega

/-- `periodicTallyDFA a p hp` accepts `u` iff `periodicTallyLang a p u = true`. -/
theorem periodicTallyDFA_accepts (a p : ℕ) (hp : 0 < p) (u : Word) :
    u ∈ (periodicTallyDFA a p hp).accepts ↔ periodicTallyLang a p u = true := by
  by_cases hu : isUnaryWord u = true
  · have hueq : u = unary u.length := eq_unary_length_of_isUnaryWord hu
    conv_lhs => rw [hueq]
    change (periodicTallyDFA a p hp).evalFrom (some ⟨0, by omega⟩) (unary u.length) ∈
      ({some ⟨a, by omega⟩} : Set (Option (Fin (a + p)))) ↔ _
    rw [periodicTallyDFA_evalFrom_unary a p hp u.length]
    simp only [Set.mem_singleton_iff, Option.some.injEq, Fin.ext_iff, periodicTallyLang,
      hu, Bool.true_and, decide_eq_true_eq]
    by_cases hlt : u.length < a
    · simp only [hlt, ↓reduceIte]
      constructor <;> intro h <;> omega
    · simp only [hlt, ↓reduceIte]
      constructor <;> intro h <;> omega
  · have hnot : ¬ ∀ b ∈ u, b = true := fun hall => hu ((isUnaryWord_eq_true_iff u).mpr hall)
    have hfalse_mem : false ∈ u := by
      by_contra hnf
      apply hnot
      intro b hb
      cases b with
      | true => rfl
      | false => exact absurd hb hnf
    obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hfalse_mem
    have hdead : (periodicTallyDFA a p hp).evalFrom (some ⟨0, by omega⟩) (pre ++ false :: suf) =
        none := by
      rw [DFA.evalFrom_of_append, DFA.evalFrom_cons]
      have hstep_none : (periodicTallyDFA a p hp).step
          ((periodicTallyDFA a p hp).evalFrom (some ⟨0, by omega⟩) pre) false = none := by
        cases (periodicTallyDFA a p hp).evalFrom (some ⟨0, by omega⟩) pre <;> rfl
      rw [hstep_none]
      exact periodicTallyDFA_evalFrom_none a p hp suf
    have huf : isUnaryWord (pre ++ false :: suf) = false := Bool.eq_false_iff.mpr hu
    simp only [DFA.mem_accepts, DFA.eval, periodicTallyDFA, huf, periodicTallyLang, Bool.false_and]
    change (periodicTallyDFA a p hp).evalFrom (some ⟨0, by omega⟩) (pre ++ false :: suf) ∈
      ({some ⟨a, by omega⟩} : Set (Option (Fin (a + p)))) ↔ false = true
    rw [hdead]
    simp

/-- Every periodic tally language (`0 < p`) is regular. -/
theorem periodicTallyLang_isRegular (a p : ℕ) (hp : 0 < p) :
    _root_.Language.IsRegular ({u | periodicTallyLang a p u = true} : _root_.Language Bool) := by
  refine ⟨Option (Fin (a + p)), inferInstance, periodicTallyDFA a p hp, ?_⟩
  ext u
  exact periodicTallyDFA_accepts a p hp u

/-- Control states for the `0`-work-tape deterministic `StepMachine` simulating `periodicTallyDFA`. -/
inductive PeriodicTMState (a p : ℕ) : Type
  -- Initial state positioned on the left input endmarker `⊢`.
  | init
  -- Scanning the input tape while tracking the current DFA state.
  | scan (s : Option (Fin (a + p)))
  -- Halting accept state.
  | accept
  -- Halting reject state.
  | reject
  deriving DecidableEq

instance (a p : ℕ) : Fintype (PeriodicTMState a p) :=
  Fintype.ofEquiv (Unit ⊕ Option (Fin (a + p)) ⊕ Bool)
    { toFun := fun
        | .inl () => .init
        | .inr (.inl s) => .scan s
        | .inr (.inr true) => .accept
        | .inr (.inr false) => .reject
      invFun := fun
        | .init => .inl ()
        | .scan s => .inr (.inl s)
        | .accept => .inr (.inr true)
        | .reject => .inr (.inr false)
      left_inv := by rintro (_ | s | (_ | _)) <;> rfl
      right_inv := by rintro (_ | s | _ | _) <;> rfl }

/-- Concrete `0`-work-tape deterministic `StepMachine` directly simulating `periodicTallyDFA a p hp`. -/
def periodicTallyTM (a p : ℕ) (hp : 0 < p) : StepMachine (PeriodicTMState a p) BitSym 0 where
  start := .init
  accept := .accept
  reject := .reject
  blank := .blank
  accept_ne_reject := by intro h; cases h
  delta q inSym _ :=
    let noTape : Fin 0 → BitSym × Dir := fun i => Fin.elim0 i
    match q with
    | .init => [(.scan (some ⟨0, by omega⟩), .right, noTape)]
    | .scan s =>
      match inSym with
      | .leftEnd => [(.reject, .stay, noTape)]
      | .sym b => [(.scan ((periodicTallyDFA a p hp).step s b), .right, noTape)]
      | .rightEnd =>
        if s = some ⟨a, by omega⟩ then [(.accept, .stay, noTape)] else [(.reject, .stay, noTape)]
    | .accept => []
    | .reject => []

/-- `periodicTallyTM a p hp` is deterministic. -/
theorem periodicTallyTM_isDet (a p : ℕ) (hp : 0 < p) : (periodicTallyTM a p hp).IsDet := by
  intro q inSym ws
  cases q with
  | init => simp [periodicTallyTM]
  | scan s => cases inSym with
    | leftEnd => simp [periodicTallyTM]
    | sym b => simp [periodicTallyTM]
    | rightEnd => simp only [periodicTallyTM]; split_ifs <;> simp
  | accept => simp [periodicTallyTM]
  | reject => simp [periodicTallyTM]

/-- Exact run specification of `periodicTallyTM`: decides `periodicTallyLang a p` in `|u| + 2`
steps and `0` work space. -/
theorem periodicTallyTM_run (a p : ℕ) (hp : 0 < p) (u : Word) :
    let M := periodicTallyTM a p hp
    ∃ cEnd,
      DetRunSpec M u M.init cEnd (u.length + 2) 0 ∧
      (cEnd.state = .accept ↔ periodicTallyLang a p u = true) ∧
      (cEnd.state = .accept ∨ cEnd.state = .reject) := by
  intro M
  let emp : Fin 0 → WorkTape BitSym := fun i => Fin.elim0 i
  have hsp : ∀ q h, (Cfg.mk (Q := PeriodicTMState a p) (Γ := BitSym) (k := 0) q h emp).spaceUsed ≤ 0 := by
    intro q h; simp [Cfg.spaceUsed]
  have hscan : ∀ (rem k : ℕ) (s : Option (Fin (a + p))), k + rem = u.length →
      DetRunSpec M u ⟨.scan s, k + 1, emp⟩
        ⟨.scan ((periodicTallyDFA a p hp).evalFrom s (u.drop k)), u.length + 1, emp⟩ rem 0 := by
    intro rem; induction rem with
    | zero =>
      intro k s hkr
      have hk : k = u.length := by omega
      subst hk
      simpa using (DetRunSpec.refl M u ⟨.scan s, u.length + 1, emp⟩).weakenSpace (hsp _ _)
    | succ rem ih =>
      intro k s hkr
      have hklt : k < u.length := by omega
      have hdrop : u.drop k = u[k]'hklt :: u.drop (k + 1) := List.drop_eq_getElem_cons hklt
      have hrest := ih (k + 1) ((periodicTallyDFA a p hp).step s u[k]) (by omega)
      have hstep : M.nextCfgs u ⟨.scan s, k + 1, emp⟩ =
          [⟨.scan ((periodicTallyDFA a p hp).step s u[k]), k + 2, emp⟩] := by
        have hin : inputSymAt u (k + 1) = .sym u[k] := by simp [inputSymAt, hklt]
        simp only [StepMachine.nextCfgs, M, periodicTallyTM, hin, StepMachine.applyTr,
          reduceCtorEq, or_self, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        congr 1
        · simp [moveInput]; omega
        · funext i; exact Fin.elim0 i
      rw [hdrop, DFA.evalFrom_cons]
      exact (DetRunSpec.step hstep hrest).weakenSpace (max_le (hsp _ _) (le_refl _))
  set sFin := (periodicTallyDFA a p hp).evalFrom (some ⟨0, by omega⟩) u
  have hscan0 : DetRunSpec M u ⟨.scan (some ⟨0, by omega⟩), 1, emp⟩
      ⟨.scan sFin, u.length + 1, emp⟩ u.length 0 := by
    simpa [sFin] using hscan u.length 0 (some ⟨0, by omega⟩) (by omega)
  have hfin_st : ∃ qEnd,
      M.nextCfgs u ⟨.scan sFin, u.length + 1, emp⟩ = [⟨qEnd, u.length + 1, emp⟩] ∧
      (qEnd = .accept ↔ sFin = some ⟨a, by omega⟩) ∧
      (qEnd = .accept ∨ qEnd = .reject) := by
    have hin : inputSymAt u (u.length + 1) = .rightEnd := by simp [inputSymAt]
    by_cases hacc : sFin = some ⟨a, by omega⟩
    · refine ⟨.accept, ?_, by simp [hacc], Or.inl rfl⟩
      simp only [StepMachine.nextCfgs, M, periodicTallyTM, hin, hacc, StepMachine.applyTr,
        reduceCtorEq, or_self, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      congr 1
      funext i; exact Fin.elim0 i
    · refine ⟨.reject, ?_, by simp [hacc], Or.inr rfl⟩
      simp only [StepMachine.nextCfgs, M, periodicTallyTM, hin, hacc, StepMachine.applyTr,
        reduceCtorEq, or_self, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      congr 1
      funext i; exact Fin.elim0 i
  obtain ⟨qEnd, hfin_step, hq_iff, hq_halt⟩ := hfin_st
  have hfin : DetRunSpec M u ⟨.scan sFin, u.length + 1, emp⟩ ⟨qEnd, u.length + 1, emp⟩ 1 0 :=
    (DetRunSpec.step hfin_step ((DetRunSpec.refl M u _).weakenSpace (hsp _ _))).weakenSpace
      (max_le (hsp _ _) (le_refl _))
  have hinit_step : M.nextCfgs u M.init = [⟨.scan (some ⟨0, by omega⟩), 1, emp⟩] := by
    simp only [StepMachine.nextCfgs, StepMachine.init, M, periodicTallyTM, StepMachine.applyTr,
      reduceCtorEq, or_self, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    congr 1
    · simp [moveInput]
    · funext i; exact Fin.elim0 i
  have hfull : DetRunSpec M u M.init ⟨qEnd, u.length + 1, emp⟩ (u.length + 2) 0 := by
    have h1 := (hscan0.trans (periodicTallyTM_isDet a p hp) hfin).weakenSpace
      (max_le (le_refl _) (le_refl _))
    have h2 := (DetRunSpec.step hinit_step h1).weakenSpace
      (max_le (by simp [StepMachine.init_spaceUsed]) (le_refl _))
    simpa [Nat.add_assoc] using h2
  refine ⟨⟨qEnd, u.length + 1, emp⟩, hfull, ?_, hq_halt⟩
  rw [hq_iff, ← periodicTallyDFA_accepts a p hp u]
  rfl

/-- Every periodic tally language (`0 < p`) belongs to `InLOGSPACE` (with `0` work cells). -/
theorem periodicTallyLang_inLogSpace (a p : ℕ) (hp : 0 < p) :
    InLOGSPACE (periodicTallyLang a p) := by
  refine ⟨1, le_refl _, PeriodicTMState a p, BitSym, inferInstance, inferInstance, inferInstance,
    inferInstance, 0, periodicTallyTM a p hp, periodicTallyTM_isDet a p hp, fun u => ?_⟩
  obtain ⟨cEnd, hrun, hacc, hhalt⟩ := periodicTallyTM_run a p hp u
  have hh : (periodicTallyTM a p hp).isHalting cEnd.state := hhalt
  obtain ⟨hH, hS⟩ := hrun.toHaltsAndSpace (periodicTallyTM_isDet a p hp) hh
  refine ⟨⟨u.length + 2, hH⟩, StepMachine.spaceBound_mono (Nat.zero_le _) hS, ?_⟩
  rw [← hacc]
  constructor
  · rintro ⟨n, d, hr, hd⟩
    obtain ⟨_, heq⟩ := StepMachine.det_reach_unique (periodicTallyTM_isDet a p hp) u
      hr hrun.reach (Or.inl hd) hh
    exact heq ▸ hd
  · intro h
    exact ⟨u.length + 2, cEnd, hrun.reach, h⟩

/-- Every periodic tally language (`0 < p`) belongs to `InP` (decided in `|u| + 2` steps). -/
theorem periodicTallyLang_inP (a p : ℕ) (hp : 0 < p) :
    InP (periodicTallyLang a p) := by
  refine ⟨1, 2, by omega, PeriodicTMState a p, BitSym, inferInstance, inferInstance, inferInstance,
    inferInstance, 0, periodicTallyTM a p hp, periodicTallyTM_isDet a p hp, fun u => ?_⟩
  obtain ⟨cEnd, hrun, hacc, hhalt⟩ := periodicTallyTM_run a p hp u
  have hh : (periodicTallyTM a p hp).isHalting cEnd.state := hhalt
  obtain ⟨hH, _⟩ := hrun.toHaltsAndSpace (periodicTallyTM_isDet a p hp) hh
  have htime : u.length + 2 ≤ 2 * ((u.length + 1) ^ 1 + 1) := by
    simp only [pow_one]; omega
  have hH' := (periodicTallyTM a p hp).haltsIn_mono u htime hH
  refine ⟨hH', ?_⟩
  rw [StepMachine.acceptsIn_iff_accepts_of_haltsIn hH', ← hacc]
  constructor
  · rintro ⟨n, d, hr, hd⟩
    obtain ⟨_, heq⟩ := StepMachine.det_reach_unique (periodicTallyTM_isDet a p hp) u
      hr hrun.reach (Or.inl hd) hh
    exact heq ▸ hd
  · intro h
    exact ⟨u.length + 2, cEnd, hrun.reach, h⟩

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
Finite and periodic tally languages simultaneously witness `IsTally`, `Language.IsRegular`,
`InLOGSPACE`, and `InP`. -/
theorem book74_finite_automata_tally_bridge (lens : List ℕ) (a p : ℕ) (hp : 0 < p) :
    IsTally (finiteTallyLang lens) ∧
    _root_.Language.IsRegular ({u | finiteTallyLang lens u = true} : _root_.Language Bool) ∧
    IsTally (periodicTallyLang a p) ∧
    _root_.Language.IsRegular ({u | periodicTallyLang a p u = true} : _root_.Language Bool) ∧
    InLOGSPACE (periodicTallyLang a p) ∧
    InP (periodicTallyLang a p) :=
  ⟨finiteTallyLang_isTally lens, finiteTallyLang_isRegular lens,
    periodicTallyLang_isTally a p, periodicTallyLang_isRegular a p hp,
    periodicTallyLang_inLogSpace a p hp, periodicTallyLang_inP a p hp⟩

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` (Primitive-Recursive Padding & Tally Proofs) -/

/-- `quadPad n = (n + 1) * (n + 1) + n + 1` is primitive recursive. -/
theorem quadPad_primrec : Primrec quadPad := by
  unfold quadPad
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.succ Primrec.succ) Primrec.id)
    (Primrec.const 1)

/-- The exponential tally-length lower bound `n ↦ 2 ^ n - 1` is primitive recursive. -/
theorem two_pow_sub_one_primrec : Primrec (fun n : ℕ => 2 ^ n - 1) := by
  have hstep : Primrec (fun p : ℕ × ℕ × ℕ => 2 * p.2.2) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
  have hpow : Primrec (fun n : ℕ => 2 ^ n) :=
    (Primrec.nat_rec' Primrec.id (Primrec.const 1) hstep.to₂).of_eq fun n => by
      dsimp only [id_eq]
      have hfn : ∀ k : ℕ, Nat.rec (1 : ℕ) (fun _ acc => 2 * acc) k = 2 ^ k := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          change 2 * Nat.rec (1 : ℕ) (fun _ acc => 2 * acc) k = 2 ^ (k + 1)
          rw [ih, pow_succ, Nat.mul_comm]
      exact hfn n
  exact Primrec.nat_sub.comp hpow (Primrec.const 1)

/-- Unary tally language encoding valid `Peano` arithmetic proofs via `Nat.pair d φ`. -/
def peanoProofTallyLang : Language :=
  fun u => isUnaryWord u &&
    PNP.ComputablePeanoProof.checkProofPeanoNat (Nat.unpair u.length).1 (Nat.unpair u.length).2

/-- `peanoProofTallyLang` is a tally language. -/
theorem peanoProofTallyLang_isTally : IsTally peanoProofTallyLang := by
  intro u hu b hb
  simp only [peanoProofTallyLang, Bool.and_eq_true] at hu
  exact (isUnaryWord_eq_true_iff u).mp hu.1 b hb

/-- Exact membership equivalence between `peanoProofTallyLang` on `unary (Nat.pair d φ)` and
`Bootstrapping.Proof Peano d φ`. -/
theorem peanoProofTallyLang_iff_proof (d φ : ℕ) :
    peanoProofTallyLang (unary (Nat.pair d φ)) = true ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ := by
  simp only [peanoProofTallyLang, isUnaryWord_unary, Bool.true_and, unary_length, Nat.unpair_pair]
  exact PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ

/-- The tally length-index predicate underlying `peanoProofTallyLang` is primitive recursive. -/
theorem checkProofPeanoTally_primrec :
    Primrec (fun n : ℕ =>
      PNP.ComputablePeanoProof.checkProofPeanoNat (Nat.unpair n).1 (Nat.unpair n).2) :=
  PNP.ComputablePeanoProof.checkProofPeanoNat_primrec.comp
    (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):**
Unites primitive-recursive padding/length maps (`quadPad`, `2^n - 1`), the primitive-recursive
Peano proof tally language `peanoProofTallyLang`, `primrecPred_proof_peano`, and Book's
exponential-tally and quadratic-padding infrastructure. -/
theorem book74_computable_peano_proof_bridge :
    Primrec quadPad ∧
    Primrec (fun n : ℕ => 2 ^ n - 1) ∧
    IsTally peanoProofTallyLang ∧
    Primrec (fun n : ℕ =>
      PNP.ComputablePeanoProof.checkProofPeanoNat (Nat.unpair n).1 (Nat.unpair n).2) ∧
    (∀ d φ : ℕ, peanoProofTallyLang (unary (Nat.pair d φ)) = true ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    PrimrecPred (fun p : ℕ × ℕ =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    TimeConstructiblePad quadPad :=
  ⟨quadPad_primrec, two_pow_sub_one_primrec, peanoProofTallyLang_isTally,
    checkProofPeanoTally_primrec, peanoProofTallyLang_iff_proof,
    PNP.ComputablePeanoProof.primrecPred_proof_peano, quadPad_timeConstructible⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` (Bit Encodings & Space/Alternation) -/

/-- Exact bitwise identity between Book's LSB-first `bitsToNat` and CKS's `bitsVal`. -/
theorem bitsToNat_eq_cks_bitsVal (w : Word) :
    bitsToNat w = PNP.CKSAPTimeEqPSPACETheorem.bitsVal w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [bitsToNat, PNP.CKSAPTimeEqPSPACETheorem.bitsVal, ih]

/-- Exact dyadic shift identity relating `binToNat` to CKS's `bitsVal`. -/
theorem binToNat_succ_eq_cks_bitsVal_add_pow (w : Word) :
    binToNat w + 1 = PNP.CKSAPTimeEqPSPACETheorem.bitsVal w + 2 ^ w.length := by
  rw [binToNat_succ, binToPos_eq_bitsToNat_add_pow, bitsToNat_eq_cks_bitsVal]

/-- Exact value of `binToNat` on any fixed-width CKS configuration code `bitsOf W i` (`i < 2^W`). -/
theorem binToNat_cks_bitsOf {W i : ℕ} (h : i < 2 ^ W) :
    binToNat (PNP.CKSAPTimeEqPSPACETheorem.bitsOf W i) = i + 2 ^ W - 1 := by
  have h1 := binToNat_succ_eq_cks_bitsVal_add_pow (PNP.CKSAPTimeEqPSPACETheorem.bitsOf W i)
  rw [PNP.CKSAPTimeEqPSPACETheorem.bitsVal_bitsOf_of_lt h,
    PNP.CKSAPTimeEqPSPACETheorem.bitsOf_length] at h1
  omega

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Combines the exact `bitsToNat = bitsVal` / `binToNat (bitsOf W i)` encoding bridge with CKS's
`APTIME = PSPACE` simulation package and Book's space-tally equivalence and upward collapse
(`LINSPACE = NLINSPACE ↔ no tally in NL \ L` and `L = NL → PSPACE = NPSPACE`). -/
theorem book74_cks_space_alternation_bridge :
    (∀ w : Word, bitsToNat w = PNP.CKSAPTimeEqPSPACETheorem.bitsVal w) ∧
    (∀ W i : ℕ, i < 2 ^ W →
      binToNat (PNP.CKSAPTimeEqPSPACETheorem.bitsOf W i) = i + 2 ^ W - 1) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    ((∀ L : Language, InLINSPACE L ↔ InNLINSPACE L) ↔
      (∀ T : Language, IsTally T → InNL T → InLOGSPACE T)) ∧
    ((∀ L : Language, InLOGSPACE L ↔ InNL L) →
      (∀ L : Language, InLINSPACE L ↔ InNLINSPACE L) ∧
      (∀ L : Language, InPSPACE L ↔ InNPSPACE L)) :=
  ⟨bitsToNat_eq_cks_bitsVal, fun _ _ h => binToNat_cks_bitsOf h,
    ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
     PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩,
    book74_linSpace_eq_nLinSpace_iff_no_tally_in_NL_diff_L,
    book74_L_eq_NL_implies_LinSpace_and_PSPACE⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` (Padding Collapse & QBF Barriers) -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Unites Book's upward time/space padding collapse and exponential-vs.-logarithmic `toTally`
asymmetry with `PNP.SelfReduciblePSPACE`'s `∃`-vs.-`∀` QBF witness asymmetry
(`sat_one_branch_witness`, `universal_one_sided_spoofing_barrier`) and the uniform oracle-QBF
non-collapse theorem (`no_uniform_qbf_collapsing_solver`). -/
theorem book74_selfReducible_pspace_bridge :
    ((∀ L : Language, InP L ↔ InNP L) →
      (∀ L : Language, InE L ↔ InNE L) ∧ (∀ L : Language, InEXP L ↔ InNEXP L)) ∧
    ((∀ L : Language, InLOGSPACE L ↔ InNL L) →
      (∀ L : Language, InLINSPACE L ↔ InNLINSPACE L) ∧
      (∀ L : Language, InPSPACE L ↔ InNPSPACE L)) ∧
    (∀ c d : ℕ, ∃ w : Word, c * (w.length + 1) ^ d < (unary (binToNat w)).length) ∧
    (∀ (qs : List Bool), (∀ q ∈ qs, q = true) →
      ∀ (f : PNP.FiniteSearch.Formula qs.length) (a : PNP.FiniteSearch.Assignment qs.length),
        f.eval a = true → PNP.SelfReduciblePSPACE.evalQBF qs f = true) ∧
    (∀ (qs : List Bool), (∀ q ∈ qs, q = false) →
      ∀ (Q : List (PNP.FiniteSearch.Assignment qs.length)), Q.length < 2 ^ qs.length →
        ∃ s : PNP.FiniteSearch.Assignment qs.length,
          PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.avoidSecret s) = false ∧
          PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.tautFormula qs.length) = true) ∧
    (¬ ∃ e : ℕ, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : ℕ, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  refine ⟨book74_P_eq_NP_implies_E_eq_NE_and_EXP_eq_NEXP,
    book74_L_eq_NL_implies_LinSpace_and_PSPACE,
    toTally_not_poly_length_bounded,
    fun qs hq f a ha => PNP.SelfReduciblePSPACE.sat_one_branch_witness qs hq f a ha,
    fun qs hq Q hQ => ?_,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩
  obtain ⟨s, h1, h2, _, _, _⟩ := PNP.SelfReduciblePSPACE.universal_one_sided_spoofing_barrier qs hq Q hQ
  exact ⟨s, h1, h2⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` (Grand Atlas Synthesis) -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Grand unified atlas theorem pairing Book's complete 1974 tally-language and translational-padding
hierarchy (time and space equivalences, upward collapse, sparse-census structure, and exponential
blowup sharpness) with the clean choice-free constructive core of
`unconditional_constructive_separations_choice_free` (active-variable SAT equivalence and
constructive Shannon `¬ InPPoly diagonalHardLang`) and `four_barrier_and_escape_route_synthesis`. -/
theorem book74_grand_barrier_synthesis_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Book (1974) main tally equivalences (time & space) and sparse implication:
    (((∀ L : Language, InE L ↔ InNE L) ↔
        (∀ T : Language, IsTally T → InNP T → InP T)) ∧
      ((∀ L : Language, InEXP L ↔ InNEXP L) ↔
        (∀ T : Language, IsTally T → InNQP T → InQP T)) ∧
      ((∀ L : Language, InLINSPACE L ↔ InNLINSPACE L) ↔
        (∀ T : Language, IsTally T → InNL T → InLOGSPACE T)) ∧
      ((∀ S : Language, IsSparse S → InNP S → InP S) →
        (∀ L : Language, InE L ↔ InNE L) ∧ (∀ L : Language, InEXP L ↔ InNEXP L))) ∧
    -- (2) Sharpness counterexamples (exponential blowup & non-sparse `fullBinaryLang ∈ P`):
    ((∀ c d : ℕ, ∃ w : Word, c * (w.length + 1) ^ d < (unary (binToNat w)).length) ∧
      (InP fullBinaryLang ∧ ¬ IsSparse fullBinaryLang ∧ IsTally (toTally fullBinaryLang))) ∧
    -- (3) Choice-free constructive separations (`satActiveVars = sat` & Shannon `¬ InPPoly`):
    ((∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (4) Four-barrier and escape-route synthesis (relativization, natural proofs, quartic
    --     indirect-diagonalization ceiling, Williams frontier & meta-complexity polarity):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : ℕ → ℕ},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False))) := by
  have hunc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨book74_E_eq_NE_iff_no_tally_in_NP_diff_P,
      book74_EXP_eq_NEXP_iff_no_tally_in_NQP_diff_QP,
      book74_linSpace_eq_nLinSpace_iff_no_tally_in_NL_diff_L,
      book74_no_sparse_in_NP_diff_P_implies_EXP_eq_NEXP⟩,
    ⟨toTally_not_poly_length_bounded,
      ⟨fullBinaryLang_inP, not_isSparse_fullBinaryLang, isTally_toTally fullBinaryLang⟩⟩,
    ⟨hunc.1, hunc.2.1⟩,
    ⟨hfour.1.1.1, hfour.1.1.2.1, hfour.2.1.1, hfour.2.2.2.1⟩⟩

end PNP.Book74.Atlas
