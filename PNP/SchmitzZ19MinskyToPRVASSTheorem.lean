/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SchmitzZ19PRVASSModelCore
import PNP.SchmitzZ19WeakMonotoneRelationsCore
import PNP.Minsky61CounterMachineCore
import PNP.Minsky61TwoCounterUniversalCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Undecidability of Coverability in One-Dimensional Pushdown VASS with Resets

This module formalizes the complete reduction from two-counter Minsky machine halting to
coverability in one-dimensional pushdown vector addition systems with resets (1-PRVASS),
proving Theorem 1 of Sylvain Schmitz and Georg Zetzsche, *"Coverability Is Undecidable in
One-Dimensional Pushdown Vector Addition Systems with Resets"* (*13th RP 2019*, LNCS 11674,
pp. 193–201, `doi:10.1007/978-3-030-30806-3_15`, full version `arXiv:1906.07069v1`, Section 3.2).

## Main Components

1. **Clamped Minsky-to-NFA Compiler with 2-State Counter Drainer (`MinskyNFAStep`,
   `MinskyNFARun`, `minskyHaltsFrom_iff_nfa`):**
   Normalizes arbitrary halting `Minsky2CM` programs (which halt at `.halt` or out-of-bounds
   `pc ≥ M.prog.length` with arbitrary non-zero counters `(c0, c1)`) by clamping jump targets
   via `min next M.prog.length` to a unified halt state and appending a two-state counter
   drainer (`drain0 --d_2--> drain0`, `drain0 --t_2--> drain1`, `drain1 --d_3--> drain1`,
   `drain1 --t_3--> target_zero`) before turnaround `t → b`.
2. **Full 1-PRVASS Compilation and Well-Formedness (`compileMinskyToPRVASS`,
   `compileMinskyToPRVASS_wellFormed`):**
   Glues all forward program and drainer gadgets and all six backward gadgets
   `M̄_2, M̄_3, D̄_2, D̄_3, T̄_2, T̄_3` into a well-formed 1-PRVASS instance over the nine-symbol
   stack alphabet `Γ = {⊥, #, a} ∪ Δ`.
3. **Phase Isolation and Bidirectional Coverability Equivalence (`forward_phase_sound`,
   `backward_phase_sound`, `forward_phase_complete`, `backward_phase_complete`,
   `compileMinskyToPRVASS_coverable_iff`):**
   Isolates the forward and backward phases plus each 3-state gadget block and invokes
   Proposition 2 to prove `M ∈ TwoCounterHalting ↔ compileMinskyToPRVASS M ∈ OneDimPRVASSCoverable`.
4. **Primitive-Recursive Reduction and Theorem 1 (`primrec_compileMinskyToPRVASS`,
   `schmitzZ19_oneDimPRVASSCoverable_undecidable`, `drainer_witness_nonzero_halt`):**
   Proves `compileMinskyToPRVASS` is primitive recursive and deduces
   `¬ ComputablePred OneDimPRVASSCoverable` and `¬ REPred OneDimPRVASSCoverableᶜ` directly
   from `PNP.Minsky61.twoCounterHalting_undecidable`.
-/

set_option autoImplicit false

namespace PNP.SchmitzZ19MinskyToPRVASSTheorem

open PNP.SchmitzZ19PRVASSModelCore
open PNP.SchmitzZ19WeakMonotoneRelationsCore
open PNP.Minsky61

/-! ## Section 1: Clamped Minsky-to-NFA Compiler with 2-State Counter Drainer -/

/-- Counter factor corresponding to a `2`-counter register index `r : Fin 2`. -/
def regFactor (r : Fin 2) : CounterFactor :=
  if r.val = 1 then .three else .two

/-- Single transition of the intermediate NFA `A(M)` over `Δ ∪ {ε}`, clamping all Minsky
jump targets to `min next M.prog.length` and appending a two-state counter drainer at states
`L = M.prog.length`, `L + 1`, and `L + 2`. -/
def MinskyNFAStep (M : Minsky2CM) (q : ℕ) (lbl : Option DeltaOp) (q' : ℕ) : Prop :=
  let L := M.prog.length
  (q < L ∧ match M.prog[q]? with
    | some .halt => lbl = none ∧ q' = L
    | some (.inc r next) => lbl = some (.mul (regFactor r)) ∧ q' = min next L
    | some (.decJump r nz ns) =>
        (lbl = some (.test (regFactor r)) ∧ q' = min nz L) ∨
        (lbl = some (.div (regFactor r)) ∧ q' = min ns L)
    | none => False) ∨
  (q = L ∧ lbl = some (.div .two) ∧ q' = L) ∨
  (q = L ∧ lbl = some (.test .two) ∧ q' = L + 1) ∨
  (q = L + 1 ∧ lbl = some (.div .three) ∧ q' = L + 1) ∨
  (q = L + 1 ∧ lbl = some (.test .three) ∧ q' = L + 2)

/-- Multi-step labeled run `q --u-->* q'` in the intermediate NFA `A(M)`. -/
inductive MinskyNFARun (M : Minsky2CM) : ℕ → List DeltaOp → ℕ → Prop
  | nil (q : ℕ) : MinskyNFARun M q [] q
  | eps {q q' q'' : ℕ} {u : List DeltaOp} :
      MinskyNFAStep M q none q' → MinskyNFARun M q' u q'' → MinskyNFARun M q u q''
  | op {q q' q'' : ℕ} {x : DeltaOp} {u : List DeltaOp} :
      MinskyNFAStep M q (some x) q' → MinskyNFARun M q' u q'' → MinskyNFARun M q (x :: u) q''

/-- Transitivity of `MinskyNFARun`, concatenating operation words. -/
theorem minskyNFARun_trans {M : Minsky2CM} {q₁ q₂ q₃ : ℕ} {u v : List DeltaOp}
    (h₁ : MinskyNFARun M q₁ u q₂) (h₂ : MinskyNFARun M q₂ v q₃) :
    MinskyNFARun M q₁ (u ++ v) q₃ := by
  induction h₁ with
  | nil _ => simpa using h₂
  | eps hst _ ih => exact MinskyNFARun.eps hst (ih h₂)
  | op hst _ ih => exact MinskyNFARun.op hst (ih h₂)

/-- The two-state drainer accepts `drainWord c0 c1` from `L = M.prog.length` to `L + 2`. -/
theorem minskyNFARun_drainWord (M : Minsky2CM) (c0 c1 : ℕ) :
    MinskyNFARun M M.prog.length (drainWord c0 c1) (M.prog.length + 2) := by
  have hd2 : ∀ k, MinskyNFARun M M.prog.length (List.replicate k (.div .two)) M.prog.length := by
    intro k; induction k with
    | zero => exact MinskyNFARun.nil _
    | succ _ ih => exact MinskyNFARun.op (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ih
  have hd3 : ∀ k, MinskyNFARun M (M.prog.length + 1) (List.replicate k (.div .three))
      (M.prog.length + 1) := by
    intro k; induction k with
    | zero => exact MinskyNFARun.nil _
    | succ _ ih => exact MinskyNFARun.op (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) ih
  have ht2 : MinskyNFARun M M.prog.length [.test .two] (M.prog.length + 1) :=
    MinskyNFARun.op (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (MinskyNFARun.nil _)
  have ht3 : MinskyNFARun M (M.prog.length + 1) [.test .three] (M.prog.length + 2) :=
    MinskyNFARun.op (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) (MinskyNFARun.nil _)
  unfold drainWord
  exact minskyNFARun_trans (minskyNFARun_trans (minskyNFARun_trans (hd2 c0) ht2) (hd3 c1)) ht3

/-- Single-step completeness: every `minskyStep` lifts to a single `MinskyNFAStep` preserving
the Gödel encoding `2^c0 * 3^c1` with clamped target state `min c'.pc L`. -/
theorem minskyStep_to_nfa {M : Minsky2CM} {pc c0 c1 : ℕ} {c' : Minsky2Config}
    (hstep : minskyStep M (mkCfg2 pc c0 c1) = some c') :
    ∃ x, MinskyNFAStep M (min pc M.prog.length) (some x) (min c'.pc M.prog.length) ∧
      relOfOp x (godel2 c0 c1) (godel2 (c'.regs 0) (c'.regs 1)) := by
  unfold minskyStep at hstep
  dsimp only [mkCfg2] at hstep
  cases hget : M.prog[pc]? with
  | none => rw [hget] at hstep; cases hstep
  | some ins =>
    have hlt : pc < M.prog.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
    rw [Nat.min_eq_left (le_of_lt hlt)]
    rw [hget] at hstep
    cases ins with
    | halt => cases hstep
    | inc r next =>
      simp only [Option.some.injEq] at hstep; subst hstep
      refine ⟨.mul (regFactor r), Or.inl ⟨hlt, by simp [hget]⟩, ?_⟩
      fin_cases r
      · change relOfOp (.mul .two) (godel2 c0 c1) _
        have h0 : Function.update (mkCfg2 pc c0 c1).regs 0 (c0 + 1) 0 = c0 + 1 := by simp
        have h1 : Function.update (mkCfg2 pc c0 c1).regs 0 (c0 + 1) 1 = c1 := by simp
        change relOfOp (.mul .two) (godel2 c0 c1)
          (godel2 (Function.update (mkCfg2 pc c0 c1).regs 0 ((mkCfg2 pc c0 c1).regs 0 + 1) 0)
            (Function.update (mkCfg2 pc c0 c1).regs 0 ((mkCfg2 pc c0 c1).regs 0 + 1) 1))
        rw [mkCfg2_regs_zero, h0, h1]; exact (relOfOp_mul_two_godel2 c0 c1 _).mpr rfl
      · change relOfOp (.mul .three) (godel2 c0 c1)
          (godel2 (Function.update (mkCfg2 pc c0 c1).regs 1 ((mkCfg2 pc c0 c1).regs 1 + 1) 0)
            (Function.update (mkCfg2 pc c0 c1).regs 1 ((mkCfg2 pc c0 c1).regs 1 + 1) 1))
        have h0 : Function.update (mkCfg2 pc c0 c1).regs 1 (c1 + 1) 0 = c0 := by simp
        have h1 : Function.update (mkCfg2 pc c0 c1).regs 1 (c1 + 1) 1 = c1 + 1 := by simp
        rw [mkCfg2_regs_one, h0, h1]; exact (relOfOp_mul_three_godel2 c0 c1 _).mpr rfl
    | decJump r nz ns =>
      fin_cases r
      · simp only [Fin.zero_eta, ↓reduceIte] at hstep
        by_cases hc0 : c0 = 0
        · subst hc0; simp only [↓reduceIte, Option.some.injEq] at hstep; subst hstep
          refine ⟨.test .two, Or.inl ⟨hlt, by simp [hget, regFactor]⟩,
            (relOfOp_test_two_godel2 0 c1 _).mpr ⟨rfl, rfl⟩⟩
        · simp only [hc0, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
          refine ⟨.div .two, Or.inl ⟨hlt, by simp [hget, regFactor]⟩, ?_⟩
          change relOfOp (.div .two) (godel2 c0 c1)
            (godel2 (Function.update (mkCfg2 pc c0 c1).regs 0 (c0 - 1) 0)
              (Function.update (mkCfg2 pc c0 c1).regs 0 (c0 - 1) 1))
          have h0 : Function.update (mkCfg2 pc c0 c1).regs 0 (c0 - 1) 0 = c0 - 1 := by simp
          have h1 : Function.update (mkCfg2 pc c0 c1).regs 0 (c0 - 1) 1 = c1 := by simp
          rw [h0, h1]; exact (relOfOp_div_two_godel2 c0 c1 _).mpr ⟨by omega, rfl⟩
      · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte] at hstep
        by_cases hc1 : c1 = 0
        · subst hc1; simp only [↓reduceIte, Option.some.injEq] at hstep; subst hstep
          refine ⟨.test .three, Or.inl ⟨hlt, by simp [hget, regFactor]⟩,
            (relOfOp_test_three_godel2 c0 0 _).mpr ⟨rfl, rfl⟩⟩
        · simp only [hc1, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
          refine ⟨.div .three, Or.inl ⟨hlt, by simp [hget, regFactor]⟩, ?_⟩
          change relOfOp (.div .three) (godel2 c0 c1)
            (godel2 (Function.update (mkCfg2 pc c0 c1).regs 1 (c1 - 1) 0)
              (Function.update (mkCfg2 pc c0 c1).regs 1 (c1 - 1) 1))
          have h0 : Function.update (mkCfg2 pc c0 c1).regs 1 (c1 - 1) 0 = c0 := by simp
          have h1 : Function.update (mkCfg2 pc c0 c1).regs 1 (c1 - 1) 1 = c1 - 1 := by simp
          rw [h0, h1]; exact (relOfOp_div_three_godel2 c0 c1 _).mpr ⟨by omega, rfl⟩

/-- Multi-step completeness from `minskyStepN` to `MinskyNFARun`. -/
theorem minskyStepN_to_nfa {M : Minsky2CM} {t pc c0 c1 : ℕ} {c_end : Minsky2Config}
    (hrun : minskyStepN M t (mkCfg2 pc c0 c1) = some c_end) :
    ∃ u, MinskyNFARun M (min pc M.prog.length) u (min c_end.pc M.prog.length) ∧
      relCompList (u.map relOfOp) (godel2 c0 c1) (godel2 (c_end.regs 0) (c_end.regs 1)) := by
  induction t generalizing pc c0 c1 with
  | zero =>
    simp only [minskyStepN, detStepN_zero, Option.some.injEq] at hrun; subst hrun
    exact ⟨[], MinskyNFARun.nil _, rfl⟩
  | succ t ih =>
    simp only [minskyStepN, detStepN_succ] at hrun
    cases hst : minskyStep M (mkCfg2 pc c0 c1) with
    | none => rw [hst] at hrun; cases hrun
    | some c1' =>
      rw [hst, Option.bind_some] at hrun
      obtain ⟨x, hnfa1, hrel1⟩ := minskyStep_to_nfa hst
      rw [minsky2Config_eq_mkCfg2 c1'] at hrun
      obtain ⟨u, hnfa_rest, hrel_rest⟩ := ih hrun
      exact ⟨x :: u, MinskyNFARun.op hnfa1 hnfa_rest, ⟨_, hrel1, hrel_rest⟩⟩

/-- Soundness induction for `MinskyNFARun`: any exact NFA run starting from `q ≤ L` with
Gödel value `2^c0 * 3^c1` reaching `L + 2` either starts at `L` or witnesses
`MinskyHaltsFrom M (mkCfg2 q c0 c1)`. -/
theorem nfa_run_sound {M : Minsky2CM} {q : ℕ} {u : List DeltaOp} {c0 c1 n : ℕ}
    (hq : q ≤ M.prog.length)
    (hrun : MinskyNFARun M q u (M.prog.length + 2))
    (hrel : relCompList (u.map relOfOp) (godel2 c0 c1) n) :
    q = M.prog.length ∨ MinskyHaltsFrom M (mkCfg2 q c0 c1) := by
  generalize htgt : M.prog.length + 2 = tgt at hrun
  induction hrun generalizing c0 c1 with
  | nil _ => omega
  | @eps q0 q1 _ _ hst _ _ =>
    rcases hst with ⟨_, hcase⟩ | ⟨_, hne, _⟩ | ⟨_, hne, _⟩ | ⟨_, hne, _⟩ | ⟨_, hne, _⟩
    · cases hget : M.prog[q0]? with
      | none => rw [hget] at hcase; exact False.elim hcase
      | some ins =>
        rw [hget] at hcase
        cases ins with
        | halt => right; exact ⟨0, mkCfg2 q0 c0 c1, rfl, by simp [minskyStep, mkCfg2, hget]⟩
        | inc _ _ => cases hcase.1
        | decJump _ _ _ => rcases hcase with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
    all_goals cases hne
  | @op q0 q1 _ x _ hst _ ih =>
    by_cases hqL : q0 = M.prog.length
    · exact Or.inl hqL
    · obtain ⟨k, hRx, hrest_rel⟩ := hrel
      rcases hst with ⟨_, hcase⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
      · cases hget : M.prog[q0]? with
        | none => rw [hget] at hcase; exact False.elim hcase
        | some ins =>
          rw [hget] at hcase
          have finish : ∀ next c0' c1',
              minskyStep M (mkCfg2 q0 c0 c1) = some (mkCfg2 next c0' c1') →
              q1 = min next M.prog.length → k = godel2 c0' c1' →
              MinskyHaltsFrom M (mkCfg2 q0 c0 c1) := by
            intro next c0' c1' hms hq1 hk; subst hk
            by_cases hnextL : next < M.prog.length
            · have hq1_eq : q1 = next := by rw [hq1]; exact Nat.min_eq_left (le_of_lt hnextL)
              rcases ih (by omega) hrest_rel htgt with hq1L | ⟨t, ce, htn, hnone⟩
              · omega
              · rw [hq1_eq] at htn
                exact ⟨t + 1, ce, by simp [detStepN_succ, hms, htn], hnone⟩
            · refine ⟨1, mkCfg2 next c0' c1', by simp [detStepN_one, hms], ?_⟩
              unfold minskyStep; dsimp only [mkCfg2]
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hnextL)]
          cases ins with
          | halt => cases hcase.1
          | inc r next =>
            obtain ⟨hx, hq1⟩ := hcase; cases hx; fin_cases r
            · change relOfOp (.mul .two) (godel2 c0 c1) k at hRx
              right
              refine finish next (c0 + 1) c1 ?_ hq1 ((relOfOp_mul_two_godel2 c0 c1 k).mp hRx)
              simp only [minskyStep, mkCfg2, hget, Option.some.injEq]
              apply MinskyConfig.ext
              · rfl
              · intro i; fin_cases i <;> simp
            · change relOfOp (.mul .three) (godel2 c0 c1) k at hRx
              right
              refine finish next c0 (c1 + 1) ?_ hq1 ((relOfOp_mul_three_godel2 c0 c1 k).mp hRx)
              simp only [minskyStep, mkCfg2, hget, Option.some.injEq]
              apply MinskyConfig.ext
              · rfl
              · intro i; fin_cases i <;> simp
          | decJump r nz ns =>
            fin_cases r
            · rcases hcase with ⟨hx, hq1⟩ | ⟨hx, hq1⟩
              · cases hx
                change relOfOp (.test .two) (godel2 c0 c1) k at hRx
                obtain ⟨hc0, hk⟩ := (relOfOp_test_two_godel2 c0 c1 k).mp hRx; subst hc0
                right; exact finish nz 0 c1 (by simp [minskyStep, mkCfg2, hget]) hq1 hk
              · cases hx
                change relOfOp (.div .two) (godel2 c0 c1) k at hRx
                obtain ⟨hpos, hk⟩ := (relOfOp_div_two_godel2 c0 c1 k).mp hRx
                have hne0 : c0 ≠ 0 := by omega
                right; refine finish ns (c0 - 1) c1 ?_ hq1 hk
                simp only [minskyStep, mkCfg2, hget, ↓reduceIte, hne0, Option.some.injEq]
                apply MinskyConfig.ext
                · rfl
                · intro i; fin_cases i <;> simp
            · rcases hcase with ⟨hx, hq1⟩ | ⟨hx, hq1⟩
              · cases hx
                change relOfOp (.test .three) (godel2 c0 c1) k at hRx
                obtain ⟨hc1, hk⟩ := (relOfOp_test_three_godel2 c0 c1 k).mp hRx; subst hc1
                right; exact finish nz c0 0 (by simp [minskyStep, mkCfg2, hget]) hq1 hk
              · cases hx
                change relOfOp (.div .three) (godel2 c0 c1) k at hRx
                obtain ⟨hpos, hk⟩ := (relOfOp_div_three_godel2 c0 c1 k).mp hRx
                have hne0 : c1 ≠ 0 := by omega
                right; refine finish ns c0 (c1 - 1) ?_ hq1 hk
                simp only [minskyStep, mkCfg2, hget, one_ne_zero, ↓reduceIte, hne0,
                  Option.some.injEq]
                apply MinskyConfig.ext
                · rfl
                · intro i; fin_cases i <;> simp
      all_goals omega

/-- Exact bidirectional equivalence between `Minsky2CM` halting from `(0, 0, 0)` and the
clamped-plus-drainer NFA `A(M)` accepting a word `u` with `(1, 1) ∈ R_u`. -/
theorem minskyHaltsFrom_iff_nfa (M : Minsky2CM) :
    M ∈ TwoCounterHalting ↔
      ∃ u, MinskyNFARun M 0 u (M.prog.length + 2) ∧ relCompList (u.map relOfOp) 1 1 := by
  constructor
  · rintro ⟨t, c_end, hrun, hnone⟩
    obtain ⟨u₁, hnfa1, hrel1⟩ := minskyStepN_to_nfa hrun
    rw [Nat.zero_min] at hnfa1
    rw [godel2_zero_zero] at hrel1
    have htoL : MinskyNFARun M (min c_end.pc M.prog.length) [] M.prog.length := by
      by_cases hlt : c_end.pc < M.prog.length
      · rw [Nat.min_eq_left (le_of_lt hlt)]
        unfold minskyStep at hnone
        cases hget : M.prog[c_end.pc]? with
        | none => have := List.getElem?_eq_none_iff.mp hget; omega
        | some ins =>
          rw [hget] at hnone
          cases ins with
          | halt => exact MinskyNFARun.eps (Or.inl ⟨hlt, by simp [hget]⟩) (MinskyNFARun.nil _)
          | inc _ _ => cases hnone
          | decJump r _ _ => by_cases hr : c_end.regs r = 0 <;> simp [hr] at hnone
      · rw [Nat.min_eq_right (Nat.le_of_not_lt hlt)]; exact MinskyNFARun.nil _
    refine ⟨u₁ ++ drainWord (c_end.regs 0) (c_end.regs 1), ?_, ?_⟩
    · have h1 := minskyNFARun_trans hnfa1 htoL; rw [List.append_nil] at h1
      exact minskyNFARun_trans h1 (minskyNFARun_drainWord M _ _)
    · rw [List.map_append, relCompList_append]
      exact ⟨godel2 (c_end.regs 0) (c_end.regs 1), hrel1, relCompList_drainWord_godel2 _ _⟩
  · rintro ⟨u, hrun, hrel⟩
    rw [← godel2_zero_zero] at hrel
    rcases nfa_run_sound (Nat.zero_le _) hrun hrel with hL0 | hhalt
    · refine ⟨0, mkCfg2 0 0 0, rfl, ?_⟩
      unfold minskyStep; dsimp only [mkCfg2]; rw [List.getElem?_eq_none (by omega)]
    · exact hhalt

/-! ## Section 2: Full 1-PRVASS Construction and Well-Formedness -/

/-- Glued forward gadget actions between control states `src` and `dst`. -/
def glueFwdGadget (src dst q1 : ℕ) (x : DeltaOp) : List PRVASSAction :=
  glueGadget symA src dst q1 (fwdPopCount x) (fwdIncCount x) (fwdMidSeqs x)

/-- Glued backward gadget actions looping on turnaround state `b`. -/
def glueBwdGadget (b q1 : ℕ) (x : DeltaOp) : List PRVASSAction :=
  glueGadget symA b b q1 (bwdPopCount x) (bwdIncCount x) (bwdMidSeqs x)

/-- Fixed control-backbone actions (`s' → s`, `t → b`, and `b → t'`) for program length `L`. -/
def fixedMainActions (L : ℕ) : List PRVASSAction :=
  [(0, [.push symBot, .push symHash, .push symA], 1),
   (3 + L, [.pop symA, .pop symHash, .push symHash, .push symA], 4 + L),
   (4 + L, [.pop symA, .pop symHash, .pop symBot], 5 + L)]

/-- All six backward gadgets `M̄_2, M̄_3, D̄_2, D̄_3, T̄_2, T̄_3` glued at `b = 4 + L` using
internal state block `[6 + L, 24 + L)`. -/
def fixedBackActions (L : ℕ) : List PRVASSAction :=
  glueBwdGadget (4 + L) (6 + L) (.mul .two) ++
  glueBwdGadget (4 + L) (9 + L) (.mul .three) ++
  glueBwdGadget (4 + L) (12 + L) (.div .two) ++
  glueBwdGadget (4 + L) (15 + L) (.div .three) ++
  glueBwdGadget (4 + L) (18 + L) (.test .two) ++
  glueBwdGadget (4 + L) (21 + L) (.test .three)

/-- All four counter-draining forward gadgets (`d_2`, `t_2`, `d_3`, `t_3`) glued on states
`1 + L, 2 + L, 3 + L` using internal state block `[24 + L, 36 + L)`. -/
def fixedDrainActions (L : ℕ) : List PRVASSAction :=
  glueFwdGadget (1 + L) (1 + L) (24 + L) (.div .two) ++
  glueFwdGadget (1 + L) (2 + L) (27 + L) (.test .two) ++
  glueFwdGadget (2 + L) (2 + L) (30 + L) (.div .three) ++
  glueFwdGadget (2 + L) (3 + L) (33 + L) (.test .three)

/-- Actions compiled from a single Minsky instruction `ins` at address `pc < L`, using
internal state block `[36 + L + 6 * pc, 36 + L + 6 * pc + 6)`. -/
def compileInstrAt (L pc : ℕ) (ins : MinskyInstr 2) : List PRVASSAction :=
  match ins with
  | .halt => [(1 + pc, [], 1 + L)]
  | .inc r next =>
    glueFwdGadget (1 + pc) (1 + min next L) (36 + L + 6 * pc) (.mul (regFactor r))
  | .decJump r nz ns =>
    glueFwdGadget (1 + pc) (1 + min nz L) (36 + L + 6 * pc) (.test (regFactor r)) ++
    glueFwdGadget (1 + pc) (1 + min ns L) (36 + L + 6 * pc + 3) (.div (regFactor r))

/-- Recursively compiles instructions at addresses `0, ..., n - 1` of `M`. -/
def compileProgRange (M : Minsky2CM) : ℕ → List PRVASSAction
  | 0 => []
  | pc + 1 =>
    compileProgRange M pc ++
      match M.prog[pc]? with
      | none => []
      | some ins => compileInstrAt M.prog.length pc ins

/-- Complete action list of the compiled 1-PRVASS for `M : Minsky2CM`. -/
def compileActions (M : Minsky2CM) : List PRVASSAction :=
  let L := M.prog.length
  fixedMainActions L ++ fixedBackActions L ++ fixedDrainActions L ++ compileProgRange M L

/-- Concrete 1-PRVASS coverability instance compiled from `M : Minsky2CM` with
`36 + 7 * M.prog.length` states, `9` stack symbols, source `0`, and target `5 + M.prog.length`. -/
def compileMinskyToPRVASS (M : Minsky2CM) : OneDimPRVASSInstance :=
  ⟨⟨36 + 7 * M.prog.length, 9, compileActions M⟩, 0, 5 + M.prog.length⟩

/-- Specification list of the six backward gadgets `(q1, x)` for program length `L`. -/
private def backSpecs (L : ℕ) : List (ℕ × DeltaOp) :=
  [(6 + L, .mul .two), (9 + L, .mul .three), (12 + L, .div .two),
   (15 + L, .div .three), (18 + L, .test .two), (21 + L, .test .three)]

/-- Specification list of the four drainer gadgets `(src, dst, q1, x)` for program length `L`. -/
private def drainSpecs (L : ℕ) : List (ℕ × ℕ × ℕ × DeltaOp) :=
  [(L, L, 24 + L, .div .two), (L, L + 1, 27 + L, .test .two),
   (L + 1, L + 1, 30 + L, .div .three), (L + 1, L + 2, 33 + L, .test .three)]

/-- Membership in `fixedBackActions L` iff membership in some entry of `backSpecs L`. -/
private theorem mem_fixedBackActions_iff (L : ℕ) (a : PRVASSAction) :
    a ∈ fixedBackActions L ↔ ∃ q1 x, (q1, x) ∈ backSpecs L ∧ a ∈ glueBwdGadget (4 + L) q1 x := by
  constructor
  · intro h
    simp only [fixedBackActions, List.mem_append] at h
    rcases h with ((((h | h) | h) | h) | h) | h
    · exact ⟨6 + L, .mul .two, by simp [backSpecs], h⟩
    · exact ⟨9 + L, .mul .three, by simp [backSpecs], h⟩
    · exact ⟨12 + L, .div .two, by simp [backSpecs], h⟩
    · exact ⟨15 + L, .div .three, by simp [backSpecs], h⟩
    · exact ⟨18 + L, .test .two, by simp [backSpecs], h⟩
    · exact ⟨21 + L, .test .three, by simp [backSpecs], h⟩
  · rintro ⟨q1, x, hsp, ha⟩
    simp only [backSpecs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsp
    simp only [fixedBackActions, List.mem_append]
    rcases hsp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ha))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ha))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ha)))
    · exact Or.inl (Or.inl (Or.inr ha))
    · exact Or.inl (Or.inr ha)
    · exact Or.inr ha

/-- Membership in `fixedDrainActions L` iff membership in some entry of `drainSpecs L`. -/
private theorem mem_fixedDrainActions_iff (L : ℕ) (a : PRVASSAction) :
    a ∈ fixedDrainActions L ↔
      ∃ s d q1 x, (s, d, q1, x) ∈ drainSpecs L ∧ a ∈ glueFwdGadget (1 + s) (1 + d) q1 x := by
  have h1 : 1 + (L + 1) = 2 + L := by omega
  have h2 : 1 + (L + 2) = 3 + L := by omega
  constructor
  · intro h
    simp only [fixedDrainActions, List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · exact ⟨L, L, 24 + L, .div .two, by simp [drainSpecs], h⟩
    · exact ⟨L, L + 1, 27 + L, .test .two, by simp [drainSpecs], by simpa [h1] using h⟩
    · exact ⟨L + 1, L + 1, 30 + L, .div .three, by simp [drainSpecs], by simpa [h1] using h⟩
    · exact ⟨L + 1, L + 2, 33 + L, .test .three, by simp [drainSpecs], by simpa [h1, h2] using h⟩
  · rintro ⟨s, d, q1, x, hsp, ha⟩
    simp only [drainSpecs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsp
    simp only [fixedDrainActions, List.mem_append]
    rcases hsp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inl (Or.inl (Or.inl ha))
    · exact Or.inl (Or.inl (Or.inr (by simpa [h1] using ha)))
    · exact Or.inl (Or.inr (by simpa [h1] using ha))
    · exact Or.inr (by simpa [h1, h2] using ha)

/-- Membership characterization for `compileProgRange M n`. -/
theorem mem_compileProgRange_iff (M : Minsky2CM) (n : ℕ) (a : PRVASSAction) :
    a ∈ compileProgRange M n ↔
      ∃ pc < n, ∃ ins, M.prog[pc]? = some ins ∧ a ∈ compileInstrAt M.prog.length pc ins := by
  induction n with
  | zero => simp [compileProgRange]
  | succ n ih =>
    simp only [compileProgRange, List.mem_append, ih]
    constructor
    · rintro (⟨pc, hpc, ins, hget, ha⟩ | ha)
      · exact ⟨pc, Nat.lt_succ_of_lt hpc, ins, hget, ha⟩
      · cases hget : M.prog[n]? with
        | none => rw [hget] at ha; cases ha
        | some ins => rw [hget] at ha; exact ⟨n, Nat.lt_succ_self n, ins, hget, ha⟩
    · rintro ⟨pc, hpc, ins, hget, ha⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hpc) with hlt | rfl
      · exact Or.inl ⟨pc, hlt, ins, hget, ha⟩
      · exact Or.inr (by simpa [hget] using ha)

/-- Every compiled 1-PRVASS instance `compileMinskyToPRVASS M` is well-formed (all states
`< 36 + 7 * M.prog.length` and all stack symbols `< 9`). -/
theorem compileMinskyToPRVASS_wellFormed (M : Minsky2CM) :
    (compileMinskyToPRVASS M).WellFormed := by
  refine ⟨?_, by simp [compileMinskyToPRVASS], by simp [compileMinskyToPRVASS]; omega⟩
  intro a ha
  change a.1 < 36 + 7 * M.prog.length ∧ a.2.2 < 36 + 7 * M.prog.length ∧
    ∀ i ∈ a.2.1, instrSymLt9 i
  simp only [compileMinskyToPRVASS, compileActions, List.mem_append] at ha
  rcases ha with ((ha | ha) | ha) | ha
  · simp only [fixedMainActions, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> dsimp only
    · exact ⟨by omega, by omega, fun i hi => by
        rcases (by simpa using hi : i = .push symBot ∨ i = .push symHash ∨ i = .push symA)
          with rfl | rfl | rfl <;> decide⟩
    · exact ⟨by omega, by omega, fun i hi => by
        rcases (by simpa using hi : i = .pop symA ∨ i = .pop symHash ∨ i = .push symHash ∨
          i = .push symA) with rfl | rfl | rfl | rfl <;> decide⟩
    · exact ⟨by omega, by omega, fun i hi => by
        rcases (by simpa using hi : i = .pop symA ∨ i = .pop symHash ∨ i = .pop symBot)
          with rfl | rfl | rfl <;> decide⟩
  · rw [mem_fixedBackActions_iff] at ha
    obtain ⟨q1, x, hsp, ha⟩ := ha
    have hq : q1 + 2 < 36 + 7 * M.prog.length := by
      simp only [backSpecs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsp
      rcases hsp with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    exact glueGadget_wf (by decide) (by omega) (by omega) hq (midSeq_sym_lt_nine x false) ha
  · rw [mem_fixedDrainActions_iff] at ha
    obtain ⟨s, d, q1, x, hsp, ha⟩ := ha
    have hb : 1 + s < 36 + 7 * M.prog.length ∧ 1 + d < 36 + 7 * M.prog.length ∧
        q1 + 2 < 36 + 7 * M.prog.length := by
      simp only [drainSpecs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsp
      rcases hsp with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ |
        ⟨rfl, rfl, rfl, _⟩ <;> omega
    exact glueGadget_wf (by decide) hb.1 hb.2.1 hb.2.2 (midSeq_sym_lt_nine x true) ha
  · rw [mem_compileProgRange_iff] at ha
    obtain ⟨pc, hpc, ins, _, ha⟩ := ha
    cases ins with
    | halt =>
      rw [compileInstrAt, List.mem_singleton] at ha; subst ha; dsimp only
      exact ⟨by omega, by omega, fun _ h => by cases h⟩
    | inc r next =>
      exact glueGadget_wf (by decide) (by omega) (by omega) (by omega)
        (midSeq_sym_lt_nine (.mul (regFactor r)) true) ha
    | decJump r nz ns =>
      simp only [compileInstrAt, List.mem_append] at ha
      rcases ha with ha | ha
      · exact glueGadget_wf (by decide) (by omega) (by omega) (by omega)
          (midSeq_sym_lt_nine (.test (regFactor r)) true) ha
      · exact glueGadget_wf (by decide) (by omega) (by omega) (by omega)
          (midSeq_sym_lt_nine (.div (regFactor r)) true) ha

/-! ## Section 3: Phase Isolation and Bidirectional Coverability Equivalence -/

/-- Forward-phase state region: control states `1 .. 3 + L` and forward gadget interiors
`≥ 24 + L`. -/
def InForward (L q : ℕ) : Prop := (1 ≤ q ∧ q ≤ 3 + L) ∨ 24 + L ≤ q

/-- Backward-phase state region: turnaround state `4 + L` and backward gadget interiors
`6 + L .. 23 + L`. -/
def InBackward (L q : ℕ) : Prop := q = 4 + L ∨ (6 + L ≤ q ∧ q < 24 + L)

/-- Every action in `fixedBackActions L` has source and target inside `InBackward L`. -/
private theorem fixedBackActions_bounds {L : ℕ} {a : PRVASSAction} (ha : a ∈ fixedBackActions L) :
    InBackward L a.1 ∧ InBackward L a.2.2 := by
  rw [mem_fixedBackActions_iff] at ha
  obtain ⟨q1, x, hsp, ha⟩ := ha
  have hq : 6 + L ≤ q1 ∧ q1 + 2 < 24 + L := by
    simp only [backSpecs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsp
    rcases hsp with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  rcases glueGadget_endpoints ha with ⟨h1, _, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, _, h2⟩ <;>
    unfold InBackward <;> omega

/-- Every action in `fixedDrainActions L` or `compileProgRange M L` has source and target inside
`InForward L`. -/
private theorem fwdActions_bounds {M : Minsky2CM} {a : PRVASSAction}
    (ha : a ∈ fixedDrainActions M.prog.length ∨ a ∈ compileProgRange M M.prog.length) :
    InForward M.prog.length a.1 ∧ InForward M.prog.length a.2.2 := by
  let L := M.prog.length
  rcases ha with ha | ha
  · rw [mem_fixedDrainActions_iff] at ha
    obtain ⟨s, d, q1, x, hsp, ha⟩ := ha
    have hb : s ≤ L + 2 ∧ d ≤ L + 2 ∧ 24 + L ≤ q1 := by
      simp only [drainSpecs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsp
      rcases hsp with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ |
        ⟨rfl, rfl, rfl, _⟩ <;> omega
    rcases glueGadget_endpoints ha with ⟨h1, _, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, _, h2⟩ <;>
      unfold InForward <;> omega
  · rw [mem_compileProgRange_iff] at ha
    obtain ⟨pc, hpc, ins, _, ha⟩ := ha
    cases ins with
    | halt =>
      rw [compileInstrAt, List.mem_singleton] at ha; subst ha; dsimp only; unfold InForward; omega
    | inc r next =>
      rcases glueGadget_endpoints ha with ⟨h1, _, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, _, h2⟩ <;>
        unfold InForward <;> omega
    | decJump r nz ns =>
      simp only [compileInstrAt, List.mem_append] at ha
      rcases ha with ha | ha <;>
        (rcases glueGadget_endpoints ha with ⟨h1, _, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, _, h2⟩ <;>
          unfold InForward <;> omega)

/-- Every action in `compileActions M` leaving `0` is `(0, ⊥#a, 1)`. -/
private theorem compileActions_from_init (M : Minsky2CM) {u : List (PRVASSInstr ℕ)} {q' : ℕ}
    (ha : (0, u, q') ∈ compileActions M) :
    u = [.push symBot, .push symHash, .push symA] ∧ q' = 1 := by
  simp only [compileActions, List.mem_append] at ha
  rcases ha with ((ha | ha) | ha) | ha
  · simp only [fixedMainActions, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha
    rcases ha with ⟨_, rfl, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact ⟨rfl, rfl⟩
    · omega
    · omega
  · have h := (fixedBackActions_bounds ha).1; unfold InBackward at h; omega
  · have h := (fwdActions_bounds (Or.inl ha)).1; unfold InForward at h; omega
  · have h := (fwdActions_bounds (Or.inr ha)).1; unfold InForward at h; omega

/-- Unique exit from `InForward L`: `(3 + L, ā#̄#a, 4 + L)`. -/
private theorem compileActions_exit_forward (M : Minsky2CM) {q q' : ℕ} {u : List (PRVASSInstr ℕ)}
    (ha : (q, u, q') ∈ compileActions M)
    (hin : InForward M.prog.length q) (hout : ¬ InForward M.prog.length q') :
    q = 3 + M.prog.length ∧
      u = [.pop symA, .pop symHash, .push symHash, .push symA] ∧ q' = 4 + M.prog.length := by
  simp only [compileActions, List.mem_append] at ha
  rcases ha with ((ha | ha) | ha) | ha
  · simp only [fixedMainActions, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha
    rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exfalso; unfold InForward at hin; omega
    · exact ⟨rfl, rfl, rfl⟩
    · exfalso; unfold InForward at hin; omega
  · exfalso; have h := (fixedBackActions_bounds ha).1; unfold InForward InBackward at *; omega
  · exact absurd (fwdActions_bounds (Or.inl ha)).2 hout
  · exact absurd (fwdActions_bounds (Or.inr ha)).2 hout

/-- Unique exit from `InBackward L`: `(4 + L, ā#̄⊥̄, 5 + L)`. -/
private theorem compileActions_exit_backward (M : Minsky2CM) {q q' : ℕ} {u : List (PRVASSInstr ℕ)}
    (ha : (q, u, q') ∈ compileActions M)
    (hin : InBackward M.prog.length q) (hout : ¬ InBackward M.prog.length q') :
    q = 4 + M.prog.length ∧
      u = [.pop symA, .pop symHash, .pop symBot] ∧ q' = 5 + M.prog.length := by
  simp only [compileActions, List.mem_append] at ha
  rcases ha with ((ha | ha) | ha) | ha
  · simp only [fixedMainActions, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha
    rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exfalso; unfold InBackward at hin; omega
    · exfalso; unfold InBackward at hin; omega
    · exact ⟨rfl, rfl, rfl⟩
  · exact absurd (fixedBackActions_bounds ha).2 hout
  · exfalso; have h := (fwdActions_bounds (Or.inl ha)).1; unfold InForward InBackward at *; omega
  · exfalso; have h := (fwdActions_bounds (Or.inr ha)).1; unfold InForward InBackward at *; omega

/-- Any action in `compileActions M` whose source lies in `[q1, q1 + 2]` for a drainer gadget
`(s, d, q1, x) ∈ drainSpecs L` belongs to `glueFwdGadget (1 + s) (1 + d) q1 x`. -/
private theorem drain_block_isolated (M : Minsky2CM) {s d q1 : ℕ} {x : DeltaOp}
    (hsp : (s, d, q1, x) ∈ drainSpecs M.prog.length)
    {a : PRVASSAction} (ha : a ∈ compileActions M) (hr : q1 ≤ a.1 ∧ a.1 ≤ q1 + 2) :
    a ∈ glueFwdGadget (1 + s) (1 + d) q1 x := by
  have hq : 24 + M.prog.length ≤ q1 ∧ q1 + 2 < 36 + M.prog.length := by
    simp only [drainSpecs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsp
    rcases hsp with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ |
      ⟨rfl, rfl, rfl, _⟩ <;> omega
  simp only [compileActions, List.mem_append] at ha
  rcases ha with ((ha | ha) | ha) | ha
  · exfalso
    simp only [fixedMainActions, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp at hr <;> omega
  · exfalso; have h := (fixedBackActions_bounds ha).1; unfold InBackward at h; omega
  · rw [mem_fixedDrainActions_iff] at ha
    obtain ⟨s', d', q1', x', hsp', ha'⟩ := ha
    have heq : s' = s ∧ d' = d ∧ q1' = q1 ∧ x' = x := by
      have hs' : s' ≤ M.prog.length + 2 := by
        simp only [drainSpecs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsp'
        rcases hsp' with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;> omega
      have hmid : q1' ≤ a.1 ∧ a.1 ≤ q1' + 2 := by
        rcases glueGadget_endpoints ha' with ⟨h1, _, _⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, _, _⟩ <;> omega
      simp only [drainSpecs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsp hsp'
      rcases hsp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ <;>
        rcases hsp' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ <;> (try exact ⟨rfl, rfl, rfl, rfl⟩) <;> omega
    rcases heq with ⟨rfl, rfl, rfl, rfl⟩; exact ha'
  · exfalso
    rw [mem_compileProgRange_iff] at ha
    obtain ⟨pc, hpc, ins, _, ha⟩ := ha
    cases ins with
    | halt => rw [compileInstrAt, List.mem_singleton] at ha; subst ha; simp at hr; omega
    | inc _ _ =>
      rcases glueGadget_endpoints ha with ⟨h1, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _⟩ <;> omega
    | decJump _ _ _ =>
      simp only [compileInstrAt, List.mem_append] at ha
      rcases ha with ha | ha <;>
        (rcases glueGadget_endpoints ha with ⟨h1, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _⟩ <;> omega)

/-- Any action in `compileActions M` whose source lies in `[36 + L + 6 * pc + 3 * slot, +2]`
comes from `compileInstrAt L pc ins` for the unique instruction at `pc`. -/
private theorem prog_block_isolated (M : Minsky2CM) {pc slot : ℕ} {ins : MinskyInstr 2}
    (hpc : pc < M.prog.length) (hslot : slot < 2) (hget : M.prog[pc]? = some ins)
    {a : PRVASSAction} (ha : a ∈ compileActions M)
    (hr : 36 + M.prog.length + 6 * pc + 3 * slot ≤ a.1 ∧
      a.1 ≤ 36 + M.prog.length + 6 * pc + 3 * slot + 2) :
    a ∈ compileInstrAt M.prog.length pc ins := by
  simp only [compileActions, List.mem_append] at ha
  rcases ha with ((ha | ha) | ha) | ha
  · exfalso
    simp only [fixedMainActions, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp at hr <;> omega
  · exfalso; have h := (fixedBackActions_bounds ha).1; unfold InBackward at h; omega
  · exfalso
    rw [mem_fixedDrainActions_iff] at ha
    obtain ⟨s, _, q1, _, hsp, ha⟩ := ha
    have hb : s ≤ M.prog.length + 2 ∧ q1 + 2 < 36 + M.prog.length := by
      simp only [drainSpecs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsp
      rcases hsp with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ <;>
        omega
    rcases glueGadget_endpoints ha with ⟨h1, _, _⟩ | ⟨_, h2, _, _⟩ | ⟨h1, _, _⟩ <;> omega
  · rw [mem_compileProgRange_iff] at ha
    obtain ⟨pc', hpc', ins', hget', ha'⟩ := ha
    have hpeq : pc' = pc := by
      cases ins' with
      | halt => rw [compileInstrAt, List.mem_singleton] at ha'; subst ha'; simp at hr; omega
      | inc _ _ =>
        rcases glueGadget_endpoints ha' with ⟨h1, _, _⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, _, _⟩ <;> omega
      | decJump _ _ _ =>
        simp only [compileInstrAt, List.mem_append] at ha'
        rcases ha' with ha' | ha' <;>
          (rcases glueGadget_endpoints ha' with ⟨h1, _, _⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, _, _⟩ <;>
            omega)
    subst hpeq; rw [hget] at hget'; cases hget'; exact ha'

/-- Any action in `compileActions M` whose source lies in `[q1, q1 + 2]` for a backward gadget
`(q1, x) ∈ backSpecs L` belongs to `glueBwdGadget (4 + L) q1 x`. -/
private theorem back_block_isolated (M : Minsky2CM) {q1 : ℕ} {x : DeltaOp}
    (hsp : (q1, x) ∈ backSpecs M.prog.length)
    {a : PRVASSAction} (ha : a ∈ compileActions M) (hr : q1 ≤ a.1 ∧ a.1 ≤ q1 + 2) :
    a ∈ glueBwdGadget (4 + M.prog.length) q1 x := by
  have hq : 6 + M.prog.length ≤ q1 ∧ q1 + 2 < 24 + M.prog.length := by
    simp only [backSpecs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsp
    rcases hsp with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  simp only [compileActions, List.mem_append] at ha
  rcases ha with ((ha | ha) | ha) | ha
  · exfalso
    simp only [fixedMainActions, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp at hr <;> omega
  · rw [mem_fixedBackActions_iff] at ha
    obtain ⟨q1', x', hsp', ha'⟩ := ha
    have hmid : q1' ≤ a.1 ∧ a.1 ≤ q1' + 2 := by
      rcases glueGadget_endpoints ha' with ⟨h1, _, _⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, _, _⟩ <;> omega
    have heq : q1' = q1 ∧ x' = x := by
      simp only [backSpecs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsp hsp'
      rcases hsp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hsp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (try exact ⟨rfl, rfl⟩) <;> omega
    rcases heq with ⟨rfl, rfl⟩; exact ha'
  · exfalso; have h := (fwdActions_bounds (Or.inl ha)).1; unfold InForward at h; omega
  · exfalso; have h := (fwdActions_bounds (Or.inr ha)).1; unfold InForward at h; omega

/-- Classification of any action leaving a forward control state `1 + i` (`i ≤ L + 2`) inside
`InForward L`. -/
private theorem compileActions_from_ctrl (M : Minsky2CM) {i q' : ℕ} {u : List (PRVASSInstr ℕ)}
    (hi : i ≤ M.prog.length + 2)
    (ha : (1 + i, u, q') ∈ compileActions M) (hin : InForward M.prog.length q') :
    (u = [] ∧ q' = 1 + M.prog.length ∧ MinskyNFAStep M i none M.prog.length) ∨
    (∃ x dst q1,
      u = [] ∧ q' = q1 ∧ dst ≤ M.prog.length + 2 ∧ 24 + M.prog.length ≤ q1 ∧
      MinskyNFAStep M i (some x) dst ∧
      (∀ a ∈ compileActions M, q1 ≤ a.1 ∧ a.1 ≤ q1 + 2 → a ∈ glueFwdGadget (1 + i) (1 + dst) q1 x)) := by
  let L := M.prog.length
  simp only [compileActions, List.mem_append] at ha
  rcases ha with ((ha | ha) | ha) | ha
  · exfalso
    simp only [fixedMainActions, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha
    rcases ha with ⟨h, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _, _⟩
    · omega
    · unfold InForward at hin; omega
    · omega
  · exfalso; have h := (fixedBackActions_bounds ha).1; unfold InBackward at h; omega
  · rw [mem_fixedDrainActions_iff] at ha
    obtain ⟨s, d, q1, x, hsp, ha'⟩ := ha
    have hb : s ≤ L + 2 ∧ d ≤ L + 2 ∧ 24 + L ≤ q1 ∧ MinskyNFAStep M s (some x) d := by
      simp only [drainSpecs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsp
      rcases hsp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨by omega, by omega, by omega, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      · exact ⟨by omega, by omega, by omega, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
      · exact ⟨by omega, by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
      · exact ⟨by omega, by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))⟩
    rcases glueGadget_endpoints ha' with ⟨h1, hu, hq'⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _⟩
    · have his : i = s := by simp at h1; omega
      subst his
      exact Or.inr ⟨x, d, q1, hu, hq', hb.2.1, hb.2.2.1, hb.2.2.2,
        fun a hm hr => drain_block_isolated M hsp hm hr⟩
    · simp at h1; omega
    · simp at h1; omega
  · rw [mem_compileProgRange_iff] at ha
    obtain ⟨pc, hpc, ins, hget, ha'⟩ := ha
    cases ins with
    | halt =>
      simp only [compileInstrAt, List.mem_singleton, Prod.mk.injEq] at ha'
      obtain ⟨his, rfl, rfl⟩ := ha'
      have hpc_eq : i = pc := by omega
      subst hpc_eq
      exact Or.inl ⟨rfl, rfl, Or.inl ⟨hpc, by simp [hget]⟩⟩
    | inc r next =>
      rcases glueGadget_endpoints ha' with ⟨h1, hu, hq'⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _⟩
      · have hpc_eq : i = pc := by simp at h1; omega
        subst hpc_eq
        refine Or.inr ⟨.mul (regFactor r), min next M.prog.length, 36 + M.prog.length + 6 * i,
          hu, hq', by omega, by omega, Or.inl ⟨hpc, by simp [hget]⟩, fun a hm hr => ?_⟩
        exact prog_block_isolated M hpc (slot := 0) (by decide) hget hm (by simpa using hr)
      · simp at h1; omega
      · simp at h1; omega
    | decJump r nz ns =>
      simp only [compileInstrAt, List.mem_append] at ha'
      rcases ha' with ha' | ha'
      · rcases glueGadget_endpoints ha' with ⟨h1, hu, hq'⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _⟩
        · have hpc_eq : i = pc := by simp at h1; omega
          subst hpc_eq
          refine Or.inr ⟨.test (regFactor r), min nz M.prog.length, 36 + M.prog.length + 6 * i,
            hu, hq', by omega, by omega, Or.inl ⟨hpc, by simp [hget]⟩, fun a hm hr => ?_⟩
          have hloc := prog_block_isolated M hpc (slot := 0) (by decide) hget hm (by simpa using hr)
          simp only [compileInstrAt, List.mem_append] at hloc
          rcases hloc with hloc | hloc
          · exact hloc
          · exfalso; rcases glueGadget_endpoints hloc with ⟨h, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _⟩ <;>
              omega
        · simp at h1; omega
        · simp at h1; omega
      · rcases glueGadget_endpoints ha' with ⟨h1, hu, hq'⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _⟩
        · have hpc_eq : i = pc := by simp at h1; omega
          subst hpc_eq
          refine Or.inr ⟨.div (regFactor r), min ns M.prog.length, 36 + M.prog.length + 6 * i + 3,
            hu, hq', by omega, by omega, Or.inl ⟨hpc, by simp [hget]⟩, fun a hm hr => ?_⟩
          have hloc := prog_block_isolated M hpc (slot := 1) (by decide) hget hm hr
          simp only [compileInstrAt, List.mem_append] at hloc
          rcases hloc with hloc | hloc
          · exfalso; rcases glueGadget_endpoints hloc with ⟨h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨h, _, _⟩ <;>
              omega
          · exact hloc
        · simp at h1; omega
        · simp at h1; omega

/-- Classification of any action leaving turnaround state `4 + L` inside `InBackward L`. -/
private theorem compileActions_from_back (M : Minsky2CM) {q' : ℕ} {u : List (PRVASSInstr ℕ)}
    (ha : (4 + M.prog.length, u, q') ∈ compileActions M) (hin : InBackward M.prog.length q') :
    ∃ x q1, u = [] ∧ q' = q1 ∧ 6 + M.prog.length ≤ q1 ∧ q1 + 2 < 24 + M.prog.length ∧
      (∀ a ∈ compileActions M, q1 ≤ a.1 ∧ a.1 ≤ q1 + 2 → a ∈ glueBwdGadget (4 + M.prog.length) q1 x) := by
  simp only [compileActions, List.mem_append] at ha
  rcases ha with ((ha | ha) | ha) | ha
  · exfalso
    simp only [fixedMainActions, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha
    rcases ha with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, rfl⟩
    · omega
    · omega
    · unfold InBackward at hin; omega
  · rw [mem_fixedBackActions_iff] at ha
    obtain ⟨q1, x, hsp, ha'⟩ := ha
    have hq : 6 + M.prog.length ≤ q1 ∧ q1 + 2 < 24 + M.prog.length := by
      simp only [backSpecs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsp
      rcases hsp with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    rcases glueGadget_endpoints ha' with ⟨_, hu, hq'⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _⟩
    · exact ⟨x, q1, hu, hq', hq.1, hq.2, fun a hm hr => back_block_isolated M hsp hm hr⟩
    · simp at h1; omega
    · simp at h1; omega
  · exfalso; have h := (fwdActions_bounds (Or.inl ha)).1; unfold InForward at h; omega
  · exfalso; have h := (fwdActions_bounds (Or.inr ha)).1; unfold InForward at h; omega

/-- Forward-phase soundness: every run inside `InForward L` from `(1 + i, mkStack u m, 0)` to
`(3 + L, w_t, k_t)` realizes an NFA run `v` from `i` to `L + 2` with `(m, m_t) ∈ R_v^→`,
leaving stack `mkStack (u ++ v) m_t` and counter `0`. -/
theorem forward_phase_sound (M : Minsky2CM) :
    ∀ k i u m w_t k_t,
      i ≤ M.prog.length + 2 →
      PRVASSReachIn (compileMinskyToPRVASS M).sys (InForward M.prog.length) k
        ⟨1 + i, mkStack u m, 0⟩ ⟨3 + M.prog.length, w_t, k_t⟩ →
      ∃ v m_t,
        w_t = mkStack (u ++ v) m_t ∧ k_t = 0 ∧
        MinskyNFARun M i v (M.prog.length + 2) ∧
        relCompList (v.map (fun x => weakFwd (relOfOp x))) m m_t := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i u m w_t k_t hi hrun
    generalize hc₁ : (⟨1 + i, mkStack u m, 0⟩ : PRVASSConfig ℕ ℕ) = c₁ at hrun
    generalize hc₂ : (⟨3 + M.prog.length, w_t, k_t⟩ : PRVASSConfig ℕ ℕ) = c₂ at hrun
    cases hrun with
    | zero _ =>
      have heq := hc₁.trans hc₂.symm
      have hst : 1 + i = 3 + M.prog.length := congrArg PRVASSConfig.state heq
      have hstk : mkStack u m = w_t := congrArg PRVASSConfig.stack heq
      have hcnt : 0 = k_t := congrArg PRVASSConfig.counter heq
      have hi_eq : i = M.prog.length + 2 := by omega
      subst hi_eq; exact ⟨[], m, by simpa using hstk.symm, hcnt.symm, MinskyNFARun.nil _, rfl⟩
    | @step k' _ cb _ _ hst hrest =>
      subst hc₁; subst hc₂
      obtain ⟨u_act, hmem, hexec⟩ := hst
      dsimp only at hmem hexec
      have hin₂ := (prvassReachIn_endpoints hrest).1
      rcases compileActions_from_ctrl M hi hmem hin₂ with
        ⟨rfl, hcb_st, hnfa_eps⟩ | ⟨x, dst, q1, rfl, hcb_st, hdst, hq1_ge, hnfa_op, hblock⟩
      · simp only [execSeq_nil, Option.some.injEq, Prod.mk.injEq] at hexec
        have hcb_eq : cb = ⟨1 + M.prog.length, mkStack u m, 0⟩ := by
          cases cb; dsimp only at hcb_st hexec; rcases hexec with ⟨rfl, rfl⟩; subst hcb_st; rfl
        rw [hcb_eq] at hrest
        obtain ⟨v, m_t, hwt, hkt, hvnfa, hvrel⟩ :=
          ih k' (Nat.lt_succ_self k') M.prog.length u m w_t k_t (by omega) hrest
        exact ⟨v, m_t, hwt, hkt, MinskyNFARun.eps hnfa_eps hvnfa, hvrel⟩
      · simp only [execSeq_nil, Option.some.injEq, Prod.mk.injEq] at hexec
        have hcb_eq : cb = ⟨q1, mkStack u m, 0⟩ := by
          cases cb; dsimp only at hcb_st hexec; rcases hexec with ⟨rfl, rfl⟩; subst hcb_st; rfl
        rw [hcb_eq] at hrest
        have hnot_in : ¬ (3 + M.prog.length = q1 ∨ 3 + M.prog.length = q1 + 1 ∨
            3 + M.prog.length = q1 + 2) := by omega
        obtain ⟨k₁, k₂, c_in, c_out, hsum, hpref, hexit, hin_g, hout_g, hsuf⟩ :=
          prvassReachIn_first_exit (P := fun s => s = q1 ∨ s = q1 + 1 ∨ s = q1 + 2)
            hrest (Or.inl rfl) hnot_in
        obtain ⟨u_ex, hmem_ex, hexec_ex⟩ := hexit
        have hrange_ex : q1 ≤ c_in.state ∧ c_in.state ≤ q1 + 2 := by
          rcases hin_g with h | h | h <;> omega
        have hex_exact : c_in.state = q1 + 2 ∧ u_ex = [] ∧ c_out.state = 1 + dst := by
          rcases glueGadget_endpoints (hblock _ hmem_ex hrange_ex) with
            ⟨h1, _, _⟩ | ⟨_, _, h3, h4⟩ | ⟨h1, h2, h3⟩
          · dsimp only at h1; omega
          · dsimp only at h3 h4; exfalso; exact hout_g (by omega)
          · exact ⟨h1, h2, h3⟩
        obtain ⟨hcin_st, rfl, hcout_st⟩ := hex_exact
        simp only [execSeq_nil, Option.some.injEq, Prod.mk.injEq] at hexec_ex
        have hcin_eq : (⟨q1 + 2, c_in.stack, c_in.counter⟩ : PRVASSConfig ℕ ℕ) = c_in := by
          cases c_in; dsimp only at hcin_st; subst hcin_st; rfl
        rw [← hcin_eq] at hpref
        obtain ⟨m₁, hw1, hk1, hrel1⟩ :=
          fwdGadget_reachIn_sound (glued_gadget_isolated (by omega) (by omega) hblock) hpref
        have hcout_eq : c_out = ⟨1 + dst, mkStack (u ++ [x]) m₁, 0⟩ := by
          cases c_out; dsimp only at hcout_st hexec_ex
          rw [← hexec_ex.1, ← hexec_ex.2, hw1, hk1, hcout_st]
        rw [hcout_eq] at hsuf
        obtain ⟨v, m_t, hwt, hkt, hvnfa, hvrel⟩ :=
          ih k₂ (by omega) dst (u ++ [x]) m₁ w_t k_t hdst hsuf
        refine ⟨x :: v, m_t, by simpa [List.append_assoc] using hwt, hkt,
          MinskyNFARun.op hnfa_op hvnfa, ⟨m₁, hrel1, hvrel⟩⟩

/-- Backward-phase soundness: every run inside `InBackward L` from `(4 + L, mkStack u m, 0)`
back to `(4 + L, w_end, k_end)` pops a suffix `w_pop` of `u` with `(n, m) ∈ R_{w_pop}^←`,
leaving stack `mkStack v n` (`u = v ++ w_pop`) and counter `0`. -/
theorem backward_phase_sound (M : Minsky2CM) :
    ∀ k u m w_end k_end,
      PRVASSReachIn (compileMinskyToPRVASS M).sys (InBackward M.prog.length) k
        ⟨4 + M.prog.length, mkStack u m, 0⟩ ⟨4 + M.prog.length, w_end, k_end⟩ →
      ∃ v n w_pop,
        u = v ++ w_pop ∧ w_end = mkStack v n ∧ k_end = 0 ∧
        relCompList (w_pop.map (fun x => weakBwd (relOfOp x))) n m := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u m w_end k_end hrun
    generalize hc₁ : (⟨4 + M.prog.length, mkStack u m, 0⟩ : PRVASSConfig ℕ ℕ) = c₁ at hrun
    generalize hc₂ : (⟨4 + M.prog.length, w_end, k_end⟩ : PRVASSConfig ℕ ℕ) = c₂ at hrun
    cases hrun with
    | zero _ =>
      rw [← hc₁] at hc₂; cases hc₂
      exact ⟨u, m, [], by simp, rfl, rfl, rfl⟩
    | @step k' _ cb _ _ hst hrest =>
      subst hc₁; subst hc₂
      obtain ⟨u_act, hmem, hexec⟩ := hst
      dsimp only at hmem hexec
      obtain ⟨x, q1, rfl, hcb_st, hq1_lo, _, hblock⟩ :=
        compileActions_from_back M hmem (prvassReachIn_endpoints hrest).1
      simp only [execSeq_nil, Option.some.injEq, Prod.mk.injEq] at hexec
      have hcb_eq : cb = ⟨q1, mkStack u m, 0⟩ := by
        cases cb; dsimp only at hcb_st hexec; rcases hexec with ⟨rfl, rfl⟩; subst hcb_st; rfl
      rw [hcb_eq] at hrest
      have hnot_in : ¬ (4 + M.prog.length = q1 ∨ 4 + M.prog.length = q1 + 1 ∨
          4 + M.prog.length = q1 + 2) := by omega
      obtain ⟨k₁, k₂, c_in, c_out, hsum, hpref, hexit, hin_g, hout_g, hsuf⟩ :=
        prvassReachIn_first_exit (P := fun s => s = q1 ∨ s = q1 + 1 ∨ s = q1 + 2)
          hrest (Or.inl rfl) hnot_in
      obtain ⟨u_ex, hmem_ex, hexec_ex⟩ := hexit
      have hrange_ex : q1 ≤ c_in.state ∧ c_in.state ≤ q1 + 2 := by
        rcases hin_g with h | h | h <;> omega
      have hex_exact : c_in.state = q1 + 2 ∧ u_ex = [] ∧ c_out.state = 4 + M.prog.length := by
        rcases glueGadget_endpoints (hblock _ hmem_ex hrange_ex) with
          ⟨h1, _, _⟩ | ⟨_, _, h3, h4⟩ | ⟨h1, h2, h3⟩
        · dsimp only at h1; omega
        · dsimp only at h3 h4; exfalso; exact hout_g (by omega)
        · exact ⟨h1, h2, h3⟩
      obtain ⟨hcin_st, rfl, hcout_st⟩ := hex_exact
      simp only [execSeq_nil, Option.some.injEq, Prod.mk.injEq] at hexec_ex
      have hcin_eq : (⟨q1 + 2, c_in.stack, c_in.counter⟩ : PRVASSConfig ℕ ℕ) = c_in := by
        cases c_in; dsimp only at hcin_st; subst hcin_st; rfl
      rw [← hcin_eq] at hpref
      obtain ⟨u₁, m₁, hu_eq, hw1, hk1, hrel1⟩ :=
        bwdGadget_reachIn_sound (glued_gadget_isolated (by omega) (by omega) hblock) hpref
      have hcout_eq : c_out = ⟨4 + M.prog.length, mkStack u₁ m₁, 0⟩ := by
        cases c_out; dsimp only at hcout_st hexec_ex
        rw [← hexec_ex.1, ← hexec_ex.2, hw1, hk1, hcout_st]
      rw [hcout_eq] at hsuf
      obtain ⟨v, n, w_pop, hu₁_eq, hwend, hkend, hpop_rel⟩ :=
        ih k₂ (by omega) u₁ m₁ w_end k_end hsuf
      refine ⟨v, n, w_pop ++ [x], by rw [hu_eq, hu₁_eq, List.append_assoc], hwend, hkend, ?_⟩
      rw [List.map_append, List.map_singleton, relCompList_concat]
      exact ⟨m₁, hpop_rel, hrel1⟩

/-- Every `MinskyNFAStep M q (some x) q'` has its glued forward gadget in `compileActions M`. -/
private theorem nfaStep_fwd_gadget_mem (M : Minsky2CM) {q q' : ℕ} {x : DeltaOp}
    (h : MinskyNFAStep M q (some x) q') :
    ∃ q1, ∀ a ∈ glueFwdGadget (1 + q) (1 + q') q1 x, a ∈ compileActions M := by
  rcases h with ⟨hlt, hcase⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩
  · cases hget : M.prog[q]? with
    | none => rw [hget] at hcase; exact False.elim hcase
    | some ins =>
      rw [hget] at hcase
      have hprog : ∀ a ∈ compileInstrAt M.prog.length q ins, a ∈ compileActions M := fun a ha => by
        simp only [compileActions, List.mem_append]
        exact Or.inr ((mem_compileProgRange_iff M M.prog.length a).mpr ⟨q, hlt, ins, hget, ha⟩)
      cases ins with
      | halt => cases hcase.1
      | inc r next => obtain ⟨hx, rfl⟩ := hcase; cases hx; exact ⟨36 + M.prog.length + 6 * q, hprog⟩
      | decJump r nz ns =>
        rcases hcase with ⟨hx, rfl⟩ | ⟨hx, rfl⟩
        · cases hx
          exact ⟨36 + M.prog.length + 6 * q, fun a ha => hprog a (by simp [compileInstrAt, ha])⟩
        · cases hx
          exact ⟨36 + M.prog.length + 6 * q + 3, fun a ha => hprog a (by simp [compileInstrAt, ha])⟩
  · cases hx; exact ⟨24 + M.prog.length, fun a ha => by
      simp only [compileActions, List.mem_append]
      exact Or.inl (Or.inr ((mem_fixedDrainActions_iff M.prog.length a).mpr
        ⟨M.prog.length, M.prog.length, 24 + M.prog.length, .div .two, by simp [drainSpecs], ha⟩))⟩
  · cases hx; exact ⟨27 + M.prog.length, fun a ha => by
      simp only [compileActions, List.mem_append]
      exact Or.inl (Or.inr ((mem_fixedDrainActions_iff M.prog.length a).mpr
        ⟨M.prog.length, M.prog.length + 1, 27 + M.prog.length, .test .two,
          by simp [drainSpecs], ha⟩))⟩
  · cases hx; exact ⟨30 + M.prog.length, fun a ha => by
      simp only [compileActions, List.mem_append]
      exact Or.inl (Or.inr ((mem_fixedDrainActions_iff M.prog.length a).mpr
        ⟨M.prog.length + 1, M.prog.length + 1, 30 + M.prog.length, .div .three,
          by simp [drainSpecs], ha⟩))⟩
  · cases hx; exact ⟨33 + M.prog.length, fun a ha => by
      simp only [compileActions, List.mem_append]
      exact Or.inl (Or.inr ((mem_fixedDrainActions_iff M.prog.length a).mpr
        ⟨M.prog.length + 1, M.prog.length + 2, 33 + M.prog.length, .test .three,
          by simp [drainSpecs], ha⟩))⟩

/-- Every backward gadget `x ∈ Δ` is present in `compileActions M` attached to `4 + L`. -/
private theorem bwd_gadget_mem (M : Minsky2CM) (x : DeltaOp) :
    ∃ q1, ∀ a ∈ glueBwdGadget (4 + M.prog.length) q1 x, a ∈ compileActions M := by
  let L := M.prog.length
  have hmem : ∀ q1, (q1, x) ∈ backSpecs L →
      ∀ a ∈ glueBwdGadget (4 + L) q1 x, a ∈ compileActions M := fun q1 hsp a ha => by
    simp only [compileActions, List.mem_append]
    exact Or.inl (Or.inl (Or.inr ((mem_fixedBackActions_iff L a).mpr ⟨q1, x, hsp, ha⟩)))
  rcases x with f | f | f <;> cases f
  · exact ⟨6 + L, hmem _ (by simp [backSpecs])⟩
  · exact ⟨9 + L, hmem _ (by simp [backSpecs])⟩
  · exact ⟨12 + L, hmem _ (by simp [backSpecs])⟩
  · exact ⟨15 + L, hmem _ (by simp [backSpecs])⟩
  · exact ⟨18 + L, hmem _ (by simp [backSpecs])⟩
  · exact ⟨21 + L, hmem _ (by simp [backSpecs])⟩

/-- Forward-phase completeness: any NFA run `u` with weak-forward witness `(m, m') ∈ R_u^→`
executes in `compileMinskyToPRVASS M`. -/
theorem forward_phase_complete (M : Minsky2CM) {q q' : ℕ} {u w : List DeltaOp} {m m' : ℕ}
    (hrun : MinskyNFARun M q u q')
    (hrel : relCompList (u.map (fun x => weakFwd (relOfOp x))) m m') :
    PRVASSReach (compileMinskyToPRVASS M).sys
      ⟨1 + q, mkStack w m, 0⟩ ⟨1 + q', mkStack (w ++ u) m', 0⟩ := by
  induction hrun generalizing w m with
  | nil q0 =>
    simp only [List.map_nil, relCompList_nil] at hrel; subst hrel
    simpa using prvassReach_refl (V := (compileMinskyToPRVASS M).sys) ⟨1 + q0, mkStack w m, 0⟩
  | @eps q0 q1 _ _ hst _ ih =>
    have heps : (1 + q0, [], 1 + q1) ∈ (compileMinskyToPRVASS M).sys.actions := by
      rcases hst with ⟨hlt, hcase⟩ | ⟨_, hne, _⟩ | ⟨_, hne, _⟩ | ⟨_, hne, _⟩ | ⟨_, hne, _⟩
      · cases hget : M.prog[q0]? with
        | none => rw [hget] at hcase; exact False.elim hcase
        | some ins =>
          rw [hget] at hcase
          cases ins with
          | halt =>
            obtain ⟨_, rfl⟩ := hcase
            simp only [compileMinskyToPRVASS, compileActions, List.mem_append]
            exact Or.inr ((mem_compileProgRange_iff M M.prog.length _).mpr
              ⟨q0, hlt, .halt, hget, by simp [compileInstrAt]⟩)
          | inc _ _ => cases hcase.1
          | decJump _ _ _ => rcases hcase with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
      all_goals cases hne
    have hstep : PRVASSStep (compileMinskyToPRVASS M).sys
        ⟨1 + q0, mkStack w m, 0⟩ ⟨1 + q1, mkStack w m, 0⟩ := ⟨[], heps, rfl⟩
    exact prvassReach_head hstep (ih hrel)
  | @op q0 q1 _ x _ hst _ ih =>
    obtain ⟨m₁, hrel1, hrel_rest⟩ := hrel
    obtain ⟨q_g, hsub⟩ := nfaStep_fwd_gadget_mem M hst
    have h_enter : PRVASSStep (compileMinskyToPRVASS M).sys
        ⟨1 + q0, mkStack w m, 0⟩ ⟨q_g, mkStack w m, 0⟩ :=
      ⟨[], hsub _ (by simp [glueFwdGadget, glueGadget]), rfl⟩
    have h_mid : PRVASSReach (compileMinskyToPRVASS M).sys
        ⟨q_g, mkStack w m, 0⟩ ⟨q_g + 2, mkStack (w ++ [x]) m₁, 0⟩ :=
      fwdGadget_reach_complete (q1 := q_g) (q2 := q_g + 1) (q3 := q_g + 2)
        (fun a ha => hsub a (by
          simp only [glueFwdGadget, glueGadget, List.mem_append]
          exact Or.inl (Or.inr ha))) hrel1
    have h_exit : PRVASSStep (compileMinskyToPRVASS M).sys
        ⟨q_g + 2, mkStack (w ++ [x]) m₁, 0⟩ ⟨1 + q1, mkStack (w ++ [x]) m₁, 0⟩ :=
      ⟨[], hsub _ (by simp [glueFwdGadget, glueGadget]), rfl⟩
    have h_tail := ih (w := w ++ [x]) hrel_rest
    rw [List.append_assoc, List.singleton_append] at h_tail
    exact prvassReach_head h_enter (prvassReach_trans h_mid (prvassReach_head h_exit h_tail))

/-- Backward-phase completeness: any weak-backward witness `(n, m) ∈ R_u^←` clears `u` from
the stack at turnaround state `4 + L`. -/
theorem backward_phase_complete (M : Minsky2CM) (u : List DeltaOp) :
    ∀ m n, relCompList (u.map (fun x => weakBwd (relOfOp x))) n m →
      PRVASSReach (compileMinskyToPRVASS M).sys
        ⟨4 + M.prog.length, mkStack u m, 0⟩ ⟨4 + M.prog.length, mkStack [] n, 0⟩ := by
  induction u using List.reverseRecOn with
  | nil =>
    intro m n hrel
    simp only [List.map_nil, relCompList_nil] at hrel; subst hrel; exact prvassReach_refl _
  | append_singleton v x ih =>
    intro m n hrel
    rw [List.map_append, List.map_singleton, relCompList_concat] at hrel
    obtain ⟨m₁, hrel_v, hrel_x⟩ := hrel
    obtain ⟨q_g, hsub⟩ := bwd_gadget_mem M x
    have h_enter : PRVASSStep (compileMinskyToPRVASS M).sys
        ⟨4 + M.prog.length, mkStack (v ++ [x]) m, 0⟩ ⟨q_g, mkStack (v ++ [x]) m, 0⟩ :=
      ⟨[], hsub _ (by simp [glueBwdGadget, glueGadget]), rfl⟩
    have h_mid : PRVASSReach (compileMinskyToPRVASS M).sys
        ⟨q_g, mkStack (v ++ [x]) m, 0⟩ ⟨q_g + 2, mkStack v m₁, 0⟩ :=
      bwdGadget_reach_complete (q1 := q_g) (q2 := q_g + 1) (q3 := q_g + 2)
        (fun a ha => hsub a (by
          simp only [glueBwdGadget, glueGadget, List.mem_append]
          exact Or.inl (Or.inr ha))) hrel_x
    have h_exit : PRVASSStep (compileMinskyToPRVASS M).sys
        ⟨q_g + 2, mkStack v m₁, 0⟩ ⟨4 + M.prog.length, mkStack v m₁, 0⟩ :=
      ⟨[], hsub _ (by simp [glueBwdGadget, glueGadget]), rfl⟩
    exact prvassReach_head h_enter (prvassReach_trans h_mid (prvassReach_head h_exit (ih m₁ n hrel_v)))

/-- **Main Reduction Correctness:** `M : Minsky2CM` halts from `(0, 0, 0)` if and only if the
compiled 1-PRVASS instance `compileMinskyToPRVASS M` is coverable. -/
theorem compileMinskyToPRVASS_coverable_iff (M : Minsky2CM) :
    M ∈ TwoCounterHalting ↔ compileMinskyToPRVASS M ∈ OneDimPRVASSCoverable := by
  rw [minskyHaltsFrom_iff_nfa]
  let L := M.prog.length
  let V := (compileMinskyToPRVASS M).sys
  constructor
  · rintro ⟨u, hrun, hrel⟩
    obtain ⟨hfwd, hbwd⟩ := (proposition2_deltaWord u 1 1).mp hrel
    have h_init : PRVASSStep V ⟨0, [], 0⟩ ⟨1, mkStack [] 1, 0⟩ :=
      ⟨[.push symBot, .push symHash, .push symA],
        by simp [V, compileMinskyToPRVASS, compileActions, fixedMainActions], execSeq_init_stack⟩
    have h_fwd : PRVASSReach V ⟨1, mkStack [] 1, 0⟩ ⟨3 + L, mkStack u 1, 0⟩ := by
      have h3 : 1 + (L + 2) = 3 + L := by omega
      simpa [V, L, h3] using forward_phase_complete M (w := []) hrun hfwd
    have h_turn : PRVASSStep V ⟨3 + L, mkStack u 1, 0⟩ ⟨4 + L, mkStack u 1, 0⟩ :=
      ⟨[.pop symA, .pop symHash, .push symHash, .push symA],
        by simp [V, L, compileMinskyToPRVASS, compileActions, fixedMainActions],
        (execSeq_turnaround_iff u 1 0 _ _).mpr ⟨rfl, rfl, rfl⟩⟩
    have h_bwd : PRVASSReach V ⟨4 + L, mkStack u 1, 0⟩ ⟨4 + L, mkStack [] 1, 0⟩ :=
      backward_phase_complete M u 1 1 hbwd
    have h_fin : PRVASSStep V ⟨4 + L, mkStack [] 1, 0⟩ ⟨5 + L, [], 0⟩ :=
      ⟨[.pop symA, .pop symHash, .pop symBot],
        by simp [V, L, compileMinskyToPRVASS, compileActions, fixedMainActions],
        (execSeq_final_check_iff [] 1 0 _ _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
    exact ⟨[], 0, prvassReach_head h_init
      (prvassReach_trans h_fwd (prvassReach_head h_turn
        (prvassReach_trans h_bwd (prvassReach_single h_fin))))⟩
  · rintro ⟨w_fin, n_fin, hreach⟩
    obtain ⟨k, hreachN⟩ := prvassReach_iff_exists_reachN.mp hreach
    change PRVASSReachN V k ⟨0, [], 0⟩ ⟨5 + L, w_fin, n_fin⟩ at hreachN
    generalize hc₀ : (⟨0, [], 0⟩ : PRVASSConfig ℕ ℕ) = c₀ at hreachN
    generalize hc_fin : (⟨5 + L, w_fin, n_fin⟩ : PRVASSConfig ℕ ℕ) = c_fin at hreachN
    cases hreachN with
    | zero =>
      have hst : 0 = 5 + L := congrArg PRVASSConfig.state (hc₀.trans hc_fin.symm)
      omega
    | @step _ _ c₁ _ hst0 hrest0 =>
      subst hc₀; subst hc_fin
      obtain ⟨u0, hmem0, hexec0⟩ := hst0
      dsimp only at hmem0 hexec0
      obtain ⟨rfl, hc1_st⟩ := compileActions_from_init M hmem0
      rw [execSeq_init_stack, Option.some.injEq, Prod.mk.injEq] at hexec0
      have hc1_eq : c₁ = ⟨1, mkStack [] 1, 0⟩ := by
        cases c₁; dsimp only at hc1_st hexec0; rw [← hexec0.1, ← hexec0.2, hc1_st]
      rw [hc1_eq] at hrest0
      have hnot_fwd : ¬ InForward L (5 + L) := by unfold InForward; omega
      obtain ⟨kf, _, c_tf, c_b, _, hpref_f, hexit_f, hinf, houtf, hrest_b⟩ :=
        prvassReachN_first_exit hrest0 (Or.inl ⟨le_rfl, by dsimp only; omega⟩) hnot_fwd
      obtain ⟨uf, hmemf, hexecf⟩ := hexit_f
      obtain ⟨hctf_st, rfl, hcb_st⟩ := compileActions_exit_forward M hmemf hinf houtf
      have hctf_eq : (⟨3 + L, c_tf.stack, c_tf.counter⟩ : PRVASSConfig ℕ ℕ) = c_tf := by
        cases c_tf; dsimp only at hctf_st; subst hctf_st; rfl
      rw [← hctf_eq] at hpref_f
      obtain ⟨u, m_t, hwt, hkt, hvnfa, hvfwd⟩ :=
        forward_phase_sound M kf 0 [] 1 c_tf.stack c_tf.counter (by omega) hpref_f
      rw [hwt, hkt, List.nil_append, execSeq_turnaround_iff] at hexecf
      obtain ⟨rfl, hcb_stk, hcb_cnt⟩ := hexecf
      have hcb_eq : c_b = ⟨4 + L, mkStack u 1, 0⟩ := by
        cases c_b; dsimp only at hcb_st hcb_stk hcb_cnt; rw [hcb_st, hcb_stk, hcb_cnt]
      rw [hcb_eq] at hrest_b
      have hnot_bwd : ¬ InBackward L (5 + L) := by unfold InBackward; omega
      obtain ⟨kb, _, c_end, _, _, hpref_b, hexit_b, hinb, houtb, _⟩ :=
        prvassReachN_first_exit hrest_b (Or.inl rfl) hnot_bwd
      obtain ⟨ub, hmemb, hexecb⟩ := hexit_b
      obtain ⟨hcend_st, rfl, _⟩ := compileActions_exit_backward M hmemb hinb houtb
      have hcend_eq : (⟨4 + L, c_end.stack, c_end.counter⟩ : PRVASSConfig ℕ ℕ) = c_end := by
        cases c_end; dsimp only at hcend_st; subst hcend_st; rfl
      rw [← hcend_eq] at hpref_b
      obtain ⟨v, n_end, w_pop, hu_eq, hwend, hkend, hpop_rel⟩ :=
        backward_phase_sound M kb u 1 c_end.stack c_end.counter hpref_b
      rw [hwend, hkend, execSeq_final_check_iff] at hexecb
      obtain ⟨rfl, rfl, _, _⟩ := hexecb
      simp only [List.nil_append] at hu_eq; subst u
      exact ⟨w_pop, hvnfa, (proposition2_deltaWord w_pop 1 1).mpr ⟨hvfwd, hpop_rel⟩⟩

/-! ## Section 4: Primitive-Recursive Compilation, Theorem 1, and Drainer Witness -/

/-- For any fixed `x : DeltaOp`, `glueFwdGadget` is primitive recursive in `((src, dst), q1)`. -/
private theorem primrec_glueFwdGadget (x : DeltaOp) :
    Primrec (fun p : (ℕ × ℕ) × ℕ => glueFwdGadget p.1.1 p.1.2 p.2 x) := by
  have hsrc : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hdst : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hq1 : Primrec (fun p : (ℕ × ℕ) × ℕ => p.2) := Primrec.snd
  have hq2 : Primrec (fun p : (ℕ × ℕ) × ℕ => p.2 + 1) := Primrec.succ.comp hq1
  have hq3 : Primrec (fun p : (ℕ × ℕ) × ℕ => p.2 + 2) := Primrec.succ.comp hq2
  have hent : Primrec (fun p : (ℕ × ℕ) × ℕ => ([(p.1.1, [], p.2)] : List PRVASSAction)) :=
    primrec_action_cons hsrc hq1 (Primrec.const [])
  have hlp : Primrec (fun p : (ℕ × ℕ) × ℕ =>
      ([(p.2, List.replicate (fwdPopCount x) (.pop symA) ++
        List.replicate (fwdIncCount x) .inc, p.2)] : List PRVASSAction)) :=
    primrec_action_cons hq1 hq1 (Primrec.const [])
  have hq2t : Primrec (fun p : (ℕ × ℕ) × ℕ =>
      ([(p.2 + 1, [.dec, .push symA], p.2 + 1), (p.2 + 1, [.reset], p.2 + 2)] :
        List PRVASSAction)) :=
    primrec_action_cons hq2 hq2 (primrec_action_cons hq2 hq3 (Primrec.const []))
  have hex : Primrec (fun p : (ℕ × ℕ) × ℕ => ([(p.2 + 2, [], p.1.2)] : List PRVASSAction)) :=
    primrec_action_cons hq3 hdst (Primrec.const [])
  have hmid : Primrec (fun p : (ℕ × ℕ) × ℕ =>
      (fwdMidSeqs x).map (fun u => ((p.2, u, p.2 + 1) : PRVASSAction))) := by
    rcases x with f | f | f
    · exact primrec_action_cons hq1 hq2 (Primrec.const [])
    · exact primrec_action_cons hq1 hq2 (Primrec.const [])
    · cases f with
      | two => exact primrec_action_cons hq1 hq2 (Primrec.const [])
      | three => exact primrec_action_cons hq1 hq2 (primrec_action_cons hq1 hq2 (Primrec.const []))
  exact Primrec.list_append.comp
    (Primrec.list_append.comp hent (Primrec.list_append.comp
      (Primrec.list_append.comp hlp hmid) hq2t)) hex

/-- For any fixed `x : DeltaOp`, `glueBwdGadget` is primitive recursive in `(b, q1)`. -/
private theorem primrec_glueBwdGadget (x : DeltaOp) :
    Primrec (fun p : ℕ × ℕ => glueBwdGadget p.1 p.2 x) := by
  have hb : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hq1 : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have hq2 : Primrec (fun p : ℕ × ℕ => p.2 + 1) := Primrec.succ.comp hq1
  have hq3 : Primrec (fun p : ℕ × ℕ => p.2 + 2) := Primrec.succ.comp hq2
  have hent : Primrec (fun p : ℕ × ℕ => ([(p.1, [], p.2)] : List PRVASSAction)) :=
    primrec_action_cons hb hq1 (Primrec.const [])
  have hlp : Primrec (fun p : ℕ × ℕ =>
      ([(p.2, List.replicate (bwdPopCount x) (.pop symA) ++
        List.replicate (bwdIncCount x) .inc, p.2)] : List PRVASSAction)) :=
    primrec_action_cons hq1 hq1 (Primrec.const [])
  have hq2t : Primrec (fun p : ℕ × ℕ =>
      ([(p.2 + 1, [.dec, .push symA], p.2 + 1), (p.2 + 1, [.reset], p.2 + 2)] :
        List PRVASSAction)) :=
    primrec_action_cons hq2 hq2 (primrec_action_cons hq2 hq3 (Primrec.const []))
  have hex : Primrec (fun p : ℕ × ℕ => ([(p.2 + 2, [], p.1)] : List PRVASSAction)) :=
    primrec_action_cons hq3 hb (Primrec.const [])
  have hmid : Primrec (fun p : ℕ × ℕ =>
      (bwdMidSeqs x).map (fun u => ((p.2, u, p.2 + 1) : PRVASSAction))) := by
    rcases x with f | f | f
    · exact primrec_action_cons hq1 hq2 (Primrec.const [])
    · exact primrec_action_cons hq1 hq2 (Primrec.const [])
    · cases f with
      | two => exact primrec_action_cons hq1 hq2 (Primrec.const [])
      | three => exact primrec_action_cons hq1 hq2 (primrec_action_cons hq1 hq2 (Primrec.const []))
  exact Primrec.list_append.comp
    (Primrec.list_append.comp hent (Primrec.list_append.comp
      (Primrec.list_append.comp hlp hmid) hq2t)) hex

/-- `fixedMainActions`, `fixedBackActions`, and `fixedDrainActions` are primitive recursive. -/
private theorem primrec_fixedActions :
    Primrec fixedMainActions ∧ Primrec fixedBackActions ∧ Primrec fixedDrainActions := by
  have h1 := Primrec.nat_add.comp (Primrec.const 1) Primrec.id
  have h2 := Primrec.nat_add.comp (Primrec.const 2) Primrec.id
  have h3 := Primrec.nat_add.comp (Primrec.const 3) Primrec.id
  have h4 := Primrec.nat_add.comp (Primrec.const 4) Primrec.id
  have h5 := Primrec.nat_add.comp (Primrec.const 5) Primrec.id
  refine ⟨?_, ?_, ?_⟩
  · exact primrec_action_cons (Primrec.const 0) (Primrec.const 1)
      (primrec_action_cons h3 h4 (primrec_action_cons h4 h5 (Primrec.const [])))
  · have mk := fun (k : ℕ) (x : DeltaOp) =>
      (primrec_glueBwdGadget x).comp (h4.pair (Primrec.nat_add.comp (Primrec.const k) Primrec.id))
    exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.list_append.comp
        (mk 6 (.mul .two)) (mk 9 (.mul .three))) (mk 12 (.div .two)))
      (mk 15 (.div .three))) (mk 18 (.test .two))) (mk 21 (.test .three))
  · have mk := fun (hs hd : ℕ → ℕ) (hhs : Primrec hs) (hhd : Primrec hd) (k : ℕ) (x : DeltaOp) =>
      (primrec_glueFwdGadget x).comp
        ((hhs.pair hhd).pair (Primrec.nat_add.comp (Primrec.const k) Primrec.id))
    exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (mk _ _ h1 h1 24 (.div .two)) (mk _ _ h1 h2 27 (.test .two)))
      (mk _ _ h2 h2 30 (.div .three))) (mk _ _ h2 h3 33 (.test .three))

/-- Helper compiling an encoded `.inc` instruction `(b, next)` at `(L, pc)`. -/
private def compileIncRaw (L pc : ℕ) (x : Bool × ℕ) : List PRVASSAction :=
  cond x.1
    (glueFwdGadget (1 + pc) (1 + min x.2 L) (36 + L + 6 * pc) (.mul .three))
    (glueFwdGadget (1 + pc) (1 + min x.2 L) (36 + L + 6 * pc) (.mul .two))

/-- Helper compiling an encoded `.decJump` instruction `(b, nz, ns)` at `(L, pc)`. -/
private def compileDecRaw (L pc : ℕ) (x : Bool × ℕ × ℕ) : List PRVASSAction :=
  cond x.1
    (glueFwdGadget (1 + pc) (1 + min x.2.1 L) (36 + L + 6 * pc) (.test .three) ++
     glueFwdGadget (1 + pc) (1 + min x.2.2 L) (36 + L + 6 * pc + 3) (.div .three))
    (glueFwdGadget (1 + pc) (1 + min x.2.1 L) (36 + L + 6 * pc) (.test .two) ++
     glueFwdGadget (1 + pc) (1 + min x.2.2 L) (36 + L + 6 * pc + 3) (.div .two))

/-- `compileIncRaw` is primitive recursive. -/
private theorem primrec_compileIncRaw :
    Primrec (fun p : (ℕ × ℕ) × (Bool × ℕ) => compileIncRaw p.1.1 p.1.2 p.2) := by
  have hL : Primrec (fun p : (ℕ × ℕ) × (Bool × ℕ) => p.1.1) := Primrec.fst.comp Primrec.fst
  have hpc : Primrec (fun p : (ℕ × ℕ) × (Bool × ℕ) => p.1.2) := Primrec.snd.comp Primrec.fst
  have hsrc := Primrec.nat_add.comp (Primrec.const 1) hpc
  have hdst := Primrec.nat_add.comp (Primrec.const 1)
    (primrec_nat_min.comp (Primrec.snd.comp Primrec.snd) hL)
  have hq1 := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 36) hL)
    (Primrec.nat_mul.comp (Primrec.const 6) hpc)
  exact Primrec.cond (Primrec.fst.comp Primrec.snd)
    ((primrec_glueFwdGadget (.mul .three)).comp ((hsrc.pair hdst).pair hq1))
    ((primrec_glueFwdGadget (.mul .two)).comp ((hsrc.pair hdst).pair hq1))

/-- `compileDecRaw` is primitive recursive. -/
private theorem primrec_compileDecRaw :
    Primrec (fun p : (ℕ × ℕ) × (Bool × ℕ × ℕ) => compileDecRaw p.1.1 p.1.2 p.2) := by
  have hL : Primrec (fun p : (ℕ × ℕ) × (Bool × ℕ × ℕ) => p.1.1) := Primrec.fst.comp Primrec.fst
  have hpc : Primrec (fun p : (ℕ × ℕ) × (Bool × ℕ × ℕ) => p.1.2) := Primrec.snd.comp Primrec.fst
  have hsrc := Primrec.nat_add.comp (Primrec.const 1) hpc
  have hdz := Primrec.nat_add.comp (Primrec.const 1)
    (primrec_nat_min.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) hL)
  have hds := Primrec.nat_add.comp (Primrec.const 1)
    (primrec_nat_min.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hL)
  have hq1 := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 36) hL)
    (Primrec.nat_mul.comp (Primrec.const 6) hpc)
  have hq1' := Primrec.nat_add.comp hq1 (Primrec.const 3)
  exact Primrec.cond (Primrec.fst.comp Primrec.snd)
    (Primrec.list_append.comp
      ((primrec_glueFwdGadget (.test .three)).comp ((hsrc.pair hdz).pair hq1))
      ((primrec_glueFwdGadget (.div .three)).comp ((hsrc.pair hds).pair hq1')))
    (Primrec.list_append.comp
      ((primrec_glueFwdGadget (.test .two)).comp ((hsrc.pair hdz).pair hq1))
      ((primrec_glueFwdGadget (.div .two)).comp ((hsrc.pair hds).pair hq1')))

/-- `compileInstrAt` is primitive recursive in `((L, pc), ins)`. -/
private theorem primrec_compileInstrAt :
    Primrec (fun p : (ℕ × ℕ) × MinskyInstr 2 => compileInstrAt p.1.1 p.1.2 p.2) := by
  have heq : Primrec (fun ins : MinskyInstr 2 => minskyInstr2Equiv ins) :=
    Primrec.of_equiv (α := Option ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ))) (e := minskyInstr2Equiv)
  have hsum : Primrec (fun q : (ℕ × ℕ) × ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ)) =>
      @Sum.casesOn (Bool × ℕ) (Bool × ℕ × ℕ) (fun _ => List PRVASSAction) q.2
        (fun x => compileIncRaw q.1.1 q.1.2 x) (fun x => compileDecRaw q.1.1 q.1.2 x)) :=
    Primrec.sumCasesOn Primrec.snd
      (primrec_compileIncRaw.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
      (primrec_compileDecRaw.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
  have hhalt : Primrec (fun p : (ℕ × ℕ) × Option ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ)) =>
      ([(1 + p.1.2, [], 1 + p.1.1)] : List PRVASSAction)) :=
    primrec_action_cons
      (Primrec.nat_add.comp (Primrec.const 1) (Primrec.snd.comp Primrec.fst))
      (Primrec.nat_add.comp (Primrec.const 1) (Primrec.fst.comp Primrec.fst)) (Primrec.const [])
  have hopt : Primrec (fun p : (ℕ × ℕ) × Option ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ)) =>
      @Option.casesOn ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ)) (fun _ => List PRVASSAction) p.2
        ([(1 + p.1.2, [], 1 + p.1.1)] : List PRVASSAction)
        (fun s => @Sum.casesOn (Bool × ℕ) (Bool × ℕ × ℕ) (fun _ => List PRVASSAction) s
          (fun x => compileIncRaw p.1.1 p.1.2 x) (fun x => compileDecRaw p.1.1 p.1.2 x))) :=
    Primrec.option_casesOn Primrec.snd hhalt
      (hsum.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
  refine (hopt.comp (Primrec.fst.pair (heq.comp Primrec.snd))).of_eq fun p => ?_
  rcases p with ⟨⟨L, pc⟩, ins⟩
  cases ins with
  | halt => rfl
  | inc r next => fin_cases r <;> simp [compileInstrAt, compileIncRaw, minskyInstr2Equiv, regFactor]
  | decJump r nz ns =>
    fin_cases r <;> simp [compileInstrAt, compileDecRaw, minskyInstr2Equiv, regFactor]

/-- `compileProgRange` is primitive recursive in `(M, n)`. -/
private theorem primrec_compileProgRange :
    Primrec (fun p : Minsky2CM × ℕ => compileProgRange p.1 p.2) := by
  have hprog : Primrec (fun M : Minsky2CM => M.prog) :=
    Primrec.of_equiv (α := List (MinskyInstr 2)) (e := minsky2CMEquiv)
  have hstep : Primrec₂ (fun (M : Minsky2CM) (ih : ℕ × List PRVASSAction) =>
      ih.2 ++ Option.casesOn (M.prog[ih.1]?) [] (fun ins => compileInstrAt M.prog.length ih.1 ins)) := by
    have hget : Primrec (fun p : Minsky2CM × (ℕ × List PRVASSAction) => p.1.prog[p.2.1]?) :=
      Primrec.list_getElem?.comp (hprog.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
    have hL : Primrec (fun p : Minsky2CM × (ℕ × List PRVASSAction) => p.1.prog.length) :=
      Primrec.list_length.comp (hprog.comp Primrec.fst)
    have hpc : Primrec (fun p : Minsky2CM × (ℕ × List PRVASSAction) => p.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hbody : Primrec (fun q : (Minsky2CM × (ℕ × List PRVASSAction)) × MinskyInstr 2 =>
        compileInstrAt q.1.1.prog.length q.1.2.1 q.2) :=
      primrec_compileInstrAt.comp (((hL.comp Primrec.fst).pair (hpc.comp Primrec.fst)).pair Primrec.snd)
    exact Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.option_casesOn hget (Primrec.const []) hbody)
  refine Primrec.of_eq (Primrec.nat_rec (Primrec.const ([] : List PRVASSAction)) hstep) fun p => ?_
  rcases p with ⟨M, n⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [compileProgRange] at ih ⊢
    rw [ih]
    cases M.prog[n]? <;> rfl

/-- The full compiler `compileMinskyToPRVASS : Minsky2CM → OneDimPRVASSInstance` is primitive
recursive. -/
theorem primrec_compileMinskyToPRVASS : Primrec compileMinskyToPRVASS := by
  have hprog : Primrec (fun M : Minsky2CM => M.prog) :=
    Primrec.of_equiv (α := List (MinskyInstr 2)) (e := minsky2CMEquiv)
  have hL : Primrec (fun M : Minsky2CM => M.prog.length) := Primrec.list_length.comp hprog
  have hnumS : Primrec (fun M : Minsky2CM => 36 + 7 * M.prog.length) :=
    Primrec.nat_add.comp (Primrec.const 36) (Primrec.nat_mul.comp (Primrec.const 7) hL)
  obtain ⟨hmain, hback, hdrain⟩ := primrec_fixedActions
  have hacts : Primrec compileActions :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (hmain.comp hL) (hback.comp hL)) (hdrain.comp hL))
      (primrec_compileProgRange.comp (Primrec.id.pair hL))
  exact primrec_oneDimPRVASSInstance_mk
    (primrec_oneDimPRVASS_mk hnumS (Primrec.const 9) hacts)
    (Primrec.const 0) (Primrec.nat_add.comp (Primrec.const 5) hL)

/-- **Theorem 1 (Schmitz and Zetzsche, 13th RP 2019 / arXiv:1906.07069v1):**
The coverability problem for one-dimensional pushdown vector addition systems with resets
(`OneDimPRVASSCoverable`) is undecidable (`¬ ComputablePred OneDimPRVASSCoverable`), and its
complement is not recursively enumerable (`¬ REPred OneDimPRVASSCoverableᶜ`). -/
theorem schmitzZ19_oneDimPRVASSCoverable_undecidable :
    ¬ ComputablePred OneDimPRVASSCoverable ∧ ¬ REPred OneDimPRVASSCoverableᶜ := by
  have hred : Computable compileMinskyToPRVASS := primrec_compileMinskyToPRVASS.to_comp
  have hnotcomp : ¬ ComputablePred OneDimPRVASSCoverable := by
    intro hcomp
    obtain ⟨d, hd⟩ := hcomp
    have h2cm : ComputablePred TwoCounterHalting := by
      let dec : DecidablePred TwoCounterHalting := Classical.decPred _
      refine ⟨dec, (hd.comp hred).of_eq fun M => ?_⟩
      simp only [decide_eq_decide]
      exact (compileMinskyToPRVASS_coverable_iff M).symm
    exact twoCounterHalting_undecidable.2.2 h2cm
  have hnotcore : ¬ REPred OneDimPRVASSCoverableᶜ := by
    intro hcore
    have hcore' : Partrec (fun inst : OneDimPRVASSInstance =>
        Part.assert (OneDimPRVASSCoverableᶜ inst) fun _ => Part.some ()) := hcore
    have hcomp : REPred (fun M : Minsky2CM => OneDimPRVASSCoverableᶜ (compileMinskyToPRVASS M)) :=
      hcore'.comp hred
    have h2core : REPred TwoCounterHaltingᶜ :=
      hcomp.of_eq fun M => not_congr (compileMinskyToPRVASS_coverable_iff M).symm
    exact twoCounterHalting_undecidable.2.1 h2core
  exact ⟨hnotcomp, hnotcore⟩

/-- Concrete witness for the two-state counter drainer: the two-instruction machine
`[.inc 0 1, .halt]` halts with non-zero counter `(1, 0)` (so `relMul 2 1 1` fails), yet
`compileMinskyToPRVASS` drains counter `0` and covers the target state cleanly. -/
theorem drainer_witness_nonzero_halt :
    let M : Minsky2CM := ⟨[.inc 0 1, .halt]⟩
    M ∈ TwoCounterHalting ∧
      compileMinskyToPRVASS M ∈ OneDimPRVASSCoverable ∧
      ¬ relMul 2 1 1 := by
  dsimp only
  have hhalt : (⟨[.inc 0 1, .halt]⟩ : Minsky2CM) ∈ TwoCounterHalting := by
    refine ⟨1, mkCfg2 1 1 0, ?_, rfl⟩
    change minskyStep ⟨[.inc 0 1, .halt]⟩ (mkCfg2 0 0 0) = some (mkCfg2 1 1 0)
    unfold minskyStep; dsimp only [mkCfg2]
    change some ⟨1, Function.update (mkCfg2 0 0 0).regs 0 1⟩ = some (mkCfg2 1 1 0)
    exact congrArg some (MinskyConfig.ext rfl fun r => by fin_cases r <;> simp)
  exact ⟨hhalt, (compileMinskyToPRVASS_coverable_iff _).mp hhalt, by simp [relMul]⟩

end PNP.SchmitzZ19MinskyToPRVASSTheorem
