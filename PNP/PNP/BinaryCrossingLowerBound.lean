import PNP.SATCertificate

/-!
# Physical 1-Tape Crossing-Sequence Lower Bounds on `PNP.BinaryMachine`

Establishes unconditional time lower bounds for the 1-tape Turing machine model
`PNP.BinaryMachine` using prefix locality and Hennie–Rabin–Scott crossing sequences:
1. Prefix-locality of `BinaryMachine` (`evaluate_eq_of_take_eq`) and unconditional
   refutation of `k = 0` constant-time `satWord` (`not_constant_time_satWord`).
2. Physical 2-mode crossing-sequence decomposition and Hennie–Rabin–Scott
   cut-and-paste splicing (`crossing_cut_and_paste`) on `PNP.BinaryMachine`,
   including symmetric fuel-preserving splicing (`crossing_cut_and_paste_min_fuel`).
3. Constructive (`Classical.choice`-free) list-averaging and duplicate-free
   pigeonhole principles, yielding an unconditional $\Omega(n^2)$ runtime lower
   bound for 1-tape block equality (`blockEqWord_quadratic_lower_bound`,
   `not_linear_time_blockEqWord`).
4. Equal-bit-length echo formula gadget (`echoFormula`) aligning variable
   assignments across a fixed-offset spacer in Polish prefix `encodeFormula`,
   yielding an unconditional $\Omega(N^{3/2})$ runtime lower bound (`satWord_three_halves_lower_bound`,
   `not_nlogn_time_satWord`) and unconditional refutation of `k = 1` linear-time `satWord`
   (`not_linear_time_satWord`).
-/

namespace PNP.BinaryCrossingLowerBound

open PNP.BinaryMachine PNP.FiniteSearch
open PNP.SATCertificate (unary unary_length parseUnary parseUnary_append
  encodeBody encodeFormula decodeBody decodeFormula satWord satWord_encodeFormula
  satWord_encodeFormula_iff InP)

/-- Binary input word type `List Bool`. -/
abbrev Word := List Bool

private theorem evaluate_mono_local {p : Program} {x : Word} {t₁ t₂ : Nat} {b : Bool}
    (hle : t₁ ≤ t₂) (h : evaluate p x t₁ = some b) : evaluate p x t₂ = some b := by
  rw [evaluate_spec] at h ⊢
  obtain ⟨t, ht, final, hExec, hOut⟩ := h
  exact ⟨t, Nat.le_trans ht hle, final, hExec, hOut⟩

/-! ## Section 1: Prefix Locality and Refutation of Constant-Time `satWord` (`k = 0`) -/

/-- Two configurations agree on state, left tape, head symbol, and the first `k`
cells strictly to the right of the head. -/
def ConfigAgreeRight (k : Nat) (c₁ c₂ : Config) : Prop :=
  c₁.1 = c₂.1 ∧ c₁.2.1 = c₂.2.1 ∧ c₁.2.2.1 = c₂.2.2.1 ∧
    c₁.2.2.2.take k = c₂.2.2.2.take k

private theorem list_headD_eq_of_take_succ_eq {α : Type} {l₁ l₂ : List α} {k : Nat} (d : α)
    (h : l₁.take (k + 1) = l₂.take (k + 1)) :
    l₁.head?.getD d = l₂.head?.getD d ∧ l₁.tail.take k = l₂.tail.take k := by
  cases l₁ with
  | nil =>
      cases l₂ with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ => cases h
  | cons a₁ r₁ =>
      cases l₂ with
      | nil => cases h
      | cons a₂ r₂ =>
          simp only [List.take_succ_cons, List.cons.injEq] at h
          exact ⟨h.1 ▸ rfl, h.2⟩

/-- One tape action preserves agreement on the left tape, head cell, and first `k` cells strictly to the right. -/
theorem action_agreeRight {op k : Nat} {t₁ t₂ : TapeData}
    (hl : t₁.1 = t₂.1) (hc : t₁.2.1 = t₂.2.1)
    (hr : t₁.2.2.take (k + 1) = t₂.2.2.take (k + 1)) :
    (action op t₁ = none ∧ action op t₂ = none) ∨
      ∃ t₁' t₂', action op t₁ = some t₁' ∧ action op t₂ = some t₂' ∧
        t₁'.1 = t₂'.1 ∧ t₁'.2.1 = t₂'.2.1 ∧ t₁'.2.2.take k = t₂'.2.2.take k := by
  have hrk : t₁.2.2.take k = t₂.2.2.take k := by
    have h := congrArg (List.take k) hr
    simp only [List.take_take, Nat.min_eq_left (Nat.le_succ k)] at h; exact h
  match op with
  | 1 =>
      refine Or.inr ⟨left t₁, left t₂, rfl, rfl, congrArg List.tail hl, by simp only [left, hl], ?_⟩
      cases k with
      | zero => rfl
      | succ k' =>
          have hr' : t₁.2.2.take k' = t₂.2.2.take k' := by
            have h := congrArg (List.take k') hrk
            simp only [List.take_take, Nat.min_eq_left (Nat.le_succ k')] at h; exact h
          simp only [left, List.take_succ_cons, hc, hr']
  | 2 =>
      obtain ⟨hhd, htl⟩ := list_headD_eq_of_take_succ_eq none hr
      exact Or.inr ⟨right t₁, right t₂, rfl, rfl, by simp only [right, hc, hl], hhd, htl⟩
  | 3 => exact Or.inr ⟨write none t₁, write none t₂, rfl, rfl, hl, rfl, hrk⟩
  | 4 => exact Or.inr ⟨write (some false) t₁, write (some false) t₂, rfl, rfl, hl, rfl, hrk⟩
  | 5 => exact Or.inr ⟨write (some true) t₁, write (some true) t₂, rfl, rfl, hl, rfl, hrk⟩
  | 0 | _ + 6 => exact Or.inl ⟨rfl, rfl⟩

/-- One machine step preserves right-agreement while decrementing the lookahead horizon from `k + 1` to `k`. -/
theorem step_agreeRight (p : Program) {k : Nat} {c₁ c₂ : Config}
    (h : ConfigAgreeRight (k + 1) c₁ c₂) :
    (step p c₁ = none ∧ step p c₂ = none) ∨
      ∃ c₁' c₂', step p c₁ = some c₁' ∧ step p c₂ = some c₂' ∧ ConfigAgreeRight k c₁' c₂' := by
  rcases h with ⟨hq, hl, hc, hr⟩
  unfold step
  rw [hq, hc]
  cases lookup p c₂.1 c₂.2.2.1 with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some ins =>
      dsimp only [Option.bind_some]
      if hlt : ins.1 < p.length then
        simp only [hlt, ↓reduceIte]
        rcases action_agreeRight (op := ins.2) hl hc hr with ⟨hn₁, hn₂⟩ | ⟨t₁', t₂', ht₁, ht₂, h'⟩
        · exact Or.inl ⟨by simp only [hn₁, Option.map_none], by simp only [hn₂, Option.map_none]⟩
        · exact Or.inr ⟨(ins.1, t₁'), (ins.1, t₂'),
            by simp only [ht₁, Option.map_some], by simp only [ht₂, Option.map_some],
            rfl, h'.1, h'.2.1, h'.2.2⟩
      else
        exact Or.inl ⟨by simp only [hlt, ↓reduceIte], by simp only [hlt, ↓reduceIte]⟩

/-- Running `p` for `fuel` steps from `fuel`-right-agreeing configurations preserves agreement at the head. -/
theorem boundedRun_agreeRight_zero (p : Program) :
    ∀ (fuel : Nat) {c₁ c₂ : Config},
      ConfigAgreeRight fuel c₁ c₂ →
      ConfigAgreeRight 0 (boundedRun p fuel c₁).1 (boundedRun p fuel c₂).1
  | 0, _, _, h => h
  | n + 1, c₁, c₂, h => by
      have hunf : ∀ c, (boundedRun p (n + 1) c).1 =
          match step p c with | none => c | some d => (boundedRun p n d).1 := fun c => by
        rw [boundedRun_eq]
        cases hs : step p c <;> simp only [PNP.ClockedSearch.run, hs, boundedRun_eq]
      rw [hunf c₁, hunf c₂]
      rcases step_agreeRight p h with ⟨hn₁, hn₂⟩ | ⟨_, _, hs₁, hs₂, hc'⟩
      · simp only [hn₁, hn₂]; exact ⟨h.1, h.2.1, h.2.2.1, rfl⟩
      · simp only [hs₁, hs₂]; exact boundedRun_agreeRight_zero p n hc'

/-- Initial configurations for inputs agreeing on their first `T + 1` bits satisfy `ConfigAgreeRight T`. -/
theorem initial_agreeRight {x₁ x₂ : Word} {T : Nat}
    (h : x₁.take (T + 1) = x₂.take (T + 1)) :
    ConfigAgreeRight T (initial x₁) (initial x₂) := by
  have hm : (x₁.map some).take (T + 1) = (x₂.map some).take (T + 1) := by
    rw [← List.map_take, ← List.map_take, h]
  obtain ⟨hhd, htl⟩ := list_headD_eq_of_take_succ_eq (none : Symbol) hm
  exact ⟨rfl, rfl, hhd, htl⟩

/-- Prefix-locality of `BinaryMachine.evaluate`: in `T` transitions starting at cell `0`,
the head never inspects beyond the first `T + 1` input bits. -/
theorem evaluate_eq_of_take_eq (p : Program) {x₁ x₂ : Word} {T : Nat}
    (h : x₁.take (T + 1) = x₂.take (T + 1)) :
    evaluate p x₁ T = evaluate p x₂ T := by
  have hfin := boundedRun_agreeRight_zero p T (initial_agreeRight h)
  unfold evaluate haltOutput
  rw [hfin.1, hfin.2.2.1]

/-- Chain of `k` negations applied to `g : Formula 0`. -/
def iterNeg : Nat → Formula 0 → Formula 0
  | 0, g => g
  | k + 1, g => .neg (iterNeg k g)

/-- Evaluating `iterNeg k g` flips the truth value of `g` according to the parity of `k`. -/
@[simp] theorem eval_iterNeg (k : Nat) (g : Formula 0) (env : Assignment 0) :
    (iterNeg k g).eval env = ((k % 2 == 1) != g.eval env) := by
  induction k with
  | zero => dsimp only [iterNeg]; cases g.eval env <;> rfl
  | succ k ih =>
      simp only [iterNeg, Formula.eval, ih]
      have hmod : (k + 1) % 2 = 1 - k % 2 := by omega
      rw [hmod]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> rw [hk] <;> cases g.eval env <;> rfl

/-- Encoding `iterNeg k g` prepends `k` copies of the negation opcode `[false, true]` to `encodeBody g`. -/
theorem encodeBody_iterNeg (k : Nat) (g : Formula 0) :
    encodeBody (iterNeg k g) = (List.replicate k [false, true]).flatten ++ encodeBody g := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [iterNeg, encodeBody, List.replicate_succ, List.flatten_cons, ih, List.append_assoc]

/-- Unconditional refutation of `k = 0` (constant-time) decidability of `satWord`
on `PNP.BinaryMachine`. -/
theorem not_constant_time_satWord :
    ¬∃ (p : Program) (c : Nat),
      ∀ x : Word, evaluate p x (c * (x.length + 1) ^ 0) = some (satWord x) := by
  rintro ⟨p, c, hp⟩
  let pref := false :: (List.replicate (2 * c) [false, true]).flatten
  let f₀ : Formula 0 := iterNeg (2 * c) .falsum
  let f₁ : Formula 0 := iterNeg (2 * c) (.neg .falsum)
  let x₀ := encodeFormula f₀
  let x₁ := encodeFormula f₁
  have hpref_len : c + 1 ≤ pref.length := by
    have hfl : (List.replicate (2 * c) [false, true]).flatten.length = 2 * (2 * c) := by
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate, List.length_cons,
        List.length_nil, Nat.nsmul_eq_mul, Nat.mul_comm]
    simp only [pref, List.length_cons, hfl]; omega
  have hx₀ : x₀ = pref ++ encodeBody (.falsum : Formula 0) := by
    simp only [x₀, f₀, pref, encodeFormula, unary, List.replicate_zero, List.nil_append,
      encodeBody_iterNeg, List.cons_append]
  have hx₁ : x₁ = pref ++ encodeBody (.neg .falsum : Formula 0) := by
    simp only [x₁, f₁, pref, encodeFormula, unary, List.replicate_zero, List.nil_append,
      encodeBody_iterNeg, List.cons_append]
  have htake : x₀.take (c + 1) = x₁.take (c + 1) := by
    rw [hx₀, hx₁, List.take_append_of_le_length hpref_len, List.take_append_of_le_length hpref_len]
  have heval_eq : evaluate p x₀ c = evaluate p x₁ c := evaluate_eq_of_take_eq p htake
  have hp₀ := hp x₀; rw [Nat.pow_zero, Nat.mul_one] at hp₀
  have hp₁ := hp x₁; rw [Nat.pow_zero, Nat.mul_one] at hp₁
  have hmod : (2 * c) % 2 = 0 := Nat.mul_mod_right 2 c
  have hsat₀ : satWord x₀ = false := by
    simp only [x₀, f₀, satWord_encodeFormula, sat, eval_iterNeg, hmod, Formula.eval]; rfl
  have hsat₁ : satWord x₁ = true := by
    simp only [x₁, f₁, satWord_encodeFormula, sat, eval_iterNeg, hmod, Formula.eval]; rfl
  rw [hp₀, hp₁, hsat₀, hsat₁] at heval_eq
  cases heval_eq

/-! ## Section 2: Physical 2-Mode Crossing-Sequence Decomposition & Cut-and-Paste -/

/-- Local configuration strictly left of cell boundary `B`. -/
abbrev LeftLocal := Nat × List Symbol × Symbol × List Symbol

/-- Local configuration at or to the right of cell boundary `B`. -/
abbrev RightLocal := Nat × List Symbol × Symbol × List Symbol

/-- Embed a left-of-cut local state with right-of-cut tape suffix `rightSuffix`. -/
def embedLeft (lv : LeftLocal) (rightSuffix : List Symbol) : Config :=
  (lv.1, (lv.2.1, lv.2.2.1, lv.2.2.2 ++ rightSuffix))

/-- Embed a right-of-cut local state with reversed left-of-cut tape prefix `leftPrefix`. -/
def embedRight (leftPrefix : List Symbol) (rv : RightLocal) : Config :=
  (rv.1, (rv.2.1 ++ leftPrefix, rv.2.2.1, rv.2.2.2))

/-- Outcome of one transition from a left-of-cut local state `lv` (100% independent of `rightSuffix`). -/
inductive LeftStepOut where
  | halt
  | stay (lv' : LeftLocal)
  | cross (q' : Nat) (leftPrefix' : List Symbol)

/-- Execute one local transition on the left side of the cut, classifying halt, stay, or rightward crossing. -/
def stepLeftLocal (p : Program) (lv : LeftLocal) : LeftStepOut :=
  match lookup p lv.1 lv.2.2.1 with
  | none => .halt
  | some ins =>
      if ins.1 < p.length then
        if ins.2 = 1 then
          .stay (ins.1, lv.2.1.tail, lv.2.1.head?.getD none, lv.2.2.1 :: lv.2.2.2)
        else if ins.2 = 2 then
          match lv.2.2.2 with
          | [] => .cross ins.1 (lv.2.2.1 :: lv.2.1)
          | m :: ms => .stay (ins.1, lv.2.2.1 :: lv.2.1, m, ms)
        else if ins.2 = 3 then
          .stay (ins.1, lv.2.1, none, lv.2.2.2)
        else if ins.2 = 4 then
          .stay (ins.1, lv.2.1, some false, lv.2.2.2)
        else if ins.2 = 5 then
          .stay (ins.1, lv.2.1, some true, lv.2.2.2)
        else .halt
      else .halt

/-- Outcome of one transition from a right-of-cut local state `rv` (100% independent of `leftPrefix`). -/
inductive RightStepOut where
  | halt
  | stay (rv' : RightLocal)
  | cross (q' : Nat) (rightSuffix' : List Symbol)

/-- Execute one local transition on the right side of the cut, classifying halt, stay, or leftward crossing. -/
def stepRightLocal (p : Program) (rv : RightLocal) : RightStepOut :=
  match lookup p rv.1 rv.2.2.1 with
  | none => .halt
  | some ins =>
      if ins.1 < p.length then
        if ins.2 = 1 then
          match rv.2.1 with
          | [] => .cross ins.1 (rv.2.2.1 :: rv.2.2.2)
          | s :: ss => .stay (ins.1, ss, s, rv.2.2.1 :: rv.2.2.2)
        else if ins.2 = 2 then
          .stay (ins.1, rv.2.2.1 :: rv.2.1, rv.2.2.2.head?.getD none, rv.2.2.2.tail)
        else if ins.2 = 3 then
          .stay (ins.1, rv.2.1, none, rv.2.2.2)
        else if ins.2 = 4 then
          .stay (ins.1, rv.2.1, some false, rv.2.2.2)
        else if ins.2 = 5 then
          .stay (ins.1, rv.2.1, some true, rv.2.2.2)
        else .halt
      else .halt

/-- Soundness of `stepLeftLocal` against full `BinaryMachine.step` for any right-of-cut suffix `rs`. -/
theorem stepLeftLocal_spec (p : Program) (lv : LeftLocal) (rs : List Symbol) :
    match stepLeftLocal p lv with
    | .halt => step p (embedLeft lv rs) = none
    | .stay lv' => step p (embedLeft lv rs) = some (embedLeft lv' rs)
    | .cross q' lp' =>
        lp' ≠ [] ∧ q' < p.length ∧
          step p (embedLeft lv rs) = some (embedRight lp' (q', [], rs.head?.getD none, rs.tail)) := by
  rcases lv with ⟨q, l, cur, midL⟩
  unfold stepLeftLocal step embedLeft
  dsimp only
  cases lookup p q cur with
  | none => rfl
  | some ins =>
      rcases ins with ⟨q', op⟩
      dsimp only [Option.bind_some]
      if hlt : q' < p.length then
        simp only [hlt, ↓reduceIte]
        match op with
        | 1 | 3 | 4 | 5 | 0 | _ + 6 => rfl
        | 2 =>
            cases midL with
            | nil => exact ⟨List.cons_ne_nil _ _, hlt, rfl⟩
            | cons _ _ => rfl
      else
        simp only [hlt, ↓reduceIte]

/-- Soundness of `stepRightLocal` against full `BinaryMachine.step` for any non-empty left-of-cut prefix `lp`. -/
theorem stepRightLocal_spec (p : Program) {lp : List Symbol} (hlp : lp ≠ []) (rv : RightLocal) :
    match stepRightLocal p rv with
    | .halt => step p (embedRight lp rv) = none
    | .stay rv' => step p (embedRight lp rv) = some (embedRight lp rv')
    | .cross q' rs' =>
        q' < p.length ∧
          step p (embedRight lp rv) = some (embedLeft (q', lp.tail, lp.head?.getD none, []) rs') := by
  rcases rv with ⟨q, rRel, cur, r⟩
  unfold stepRightLocal step embedRight
  dsimp only
  cases lookup p q cur with
  | none => rfl
  | some ins =>
      rcases ins with ⟨q', op⟩
      dsimp only [Option.bind_some]
      if hlt : q' < p.length then
        simp only [hlt, ↓reduceIte]
        match op with
        | 2 | 3 | 4 | 5 | 0 | _ + 6 => rfl
        | 1 =>
            cases rRel with
            | nil =>
                cases lp with
                | nil => exact False.elim (hlp rfl)
                | cons _ _ => exact ⟨hlt, rfl⟩
            | cons _ _ => rfl
      else
        simp only [hlt, ↓reduceIte]

/-- Result of running left-of-cut transitions until halting, crossing rightward,
or exhausting step budget `fuel`. Halting at remaining fuel `0` succeeds with `0` steps. -/
inductive LeftPhaseResult where
  | crossed (q' : Nat) (leftPrefix' : List Symbol) (steps : Nat)
  | halted (lvFinal : LeftLocal) (steps : Nat)
  | outOfFuel

/-- Run `p` locally on the left side of the cut for up to `fuel` steps until halting or crossing rightward. -/
def runLeftPhase (p : Program) (fuel : Nat) (lv : LeftLocal) : LeftPhaseResult :=
  match stepLeftLocal p lv with
  | .halt => .halted lv 0
  | .cross q' lp' =>
      match fuel with
      | 0 => .outOfFuel
      | _ + 1 => .crossed q' lp' 1
  | .stay lv' =>
      match fuel with
      | 0 => .outOfFuel
      | fuel' + 1 =>
          match runLeftPhase p fuel' lv' with
          | .crossed q' lp' t => .crossed q' lp' (t + 1)
          | .halted lvF t => .halted lvF (t + 1)
          | .outOfFuel => .outOfFuel

/-- Result of running right-of-cut transitions until halting, crossing leftward, or exhausting step budget `fuel`. -/
inductive RightPhaseResult where
  | crossed (q' : Nat) (rightSuffix' : List Symbol) (steps : Nat)
  | halted (rvFinal : RightLocal) (steps : Nat)
  | outOfFuel

/-- Run `p` locally on the right side of the cut for up to `fuel` steps until halting or crossing leftward. -/
def runRightPhase (p : Program) (fuel : Nat) (rv : RightLocal) : RightPhaseResult :=
  match stepRightLocal p rv with
  | .halt => .halted rv 0
  | .cross q' rs' =>
      match fuel with
      | 0 => .outOfFuel
      | _ + 1 => .crossed q' rs' 1
  | .stay rv' =>
      match fuel with
      | 0 => .outOfFuel
      | fuel' + 1 =>
          match runRightPhase p fuel' rv' with
          | .crossed q' rs' t => .crossed q' rs' (t + 1)
          | .halted rvF t => .halted rvF (t + 1)
          | .outOfFuel => .outOfFuel

private theorem not_haltsIn_zero_of_step_some {C : Type} {f : PNP.ClockedSearch.Step C}
    {c d : C} (hs : f c = some d) :
    ∀ t ≤ 0, ¬ PNP.ClockedSearch.HaltsIn f c t := by
  rintro t ht ⟨_, he, hnone⟩
  obtain rfl : t = 0 := Nat.le_zero.mp ht
  cases he
  rw [hs] at hnone; cases hnone

/-- Every `crossed` or `halted` result of `runLeftPhase` corresponds to an exact `Executes` run of `step p` independent of `rs`. -/
theorem runLeftPhase_sound (p : Program) :
    ∀ (fuel : Nat) (lv : LeftLocal) (rs : List Symbol),
      match runLeftPhase p fuel lv with
      | .crossed q' lp' t =>
          1 ≤ t ∧ t ≤ fuel ∧ lp' ≠ [] ∧ q' < p.length ∧
            PNP.ClockedSearch.Executes (step p) (embedLeft lv rs) t
              (embedRight lp' (q', [], rs.head?.getD none, rs.tail))
      | .halted lvF t =>
          t ≤ fuel ∧
            PNP.ClockedSearch.Executes (step p) (embedLeft lv rs) t (embedLeft lvF rs) ∧
            step p (embedLeft lvF rs) = none
      | .outOfFuel =>
          ∀ t ≤ fuel, ¬ PNP.ClockedSearch.HaltsIn (step p) (embedLeft lv rs) t
  | 0, lv, rs => by
      have hspec := stepLeftLocal_spec p lv rs
      cases hs : stepLeftLocal p lv <;> simp only [runLeftPhase, hs] at hspec ⊢
      · exact ⟨Nat.le_refl 0, .refl _, hspec⟩
      · exact not_haltsIn_zero_of_step_some hspec
      · exact not_haltsIn_zero_of_step_some hspec.2.2
  | n + 1, lv, rs => by
      have hspec := stepLeftLocal_spec p lv rs
      cases hs : stepLeftLocal p lv with
      | halt =>
          simp only [runLeftPhase, hs] at hspec ⊢
          exact ⟨Nat.zero_le _, .refl _, hspec⟩
      | cross q' lp' =>
          simp only [runLeftPhase, hs] at hspec ⊢
          exact ⟨Nat.le_refl 1, Nat.succ_pos n, hspec.1, hspec.2.1, .next hspec.2.2 (.refl _)⟩
      | stay lv' =>
          rw [hs] at hspec
          have hsub := runLeftPhase_sound p n lv' rs
          cases hr : runLeftPhase p n lv' <;> simp only [runLeftPhase, hs, hr] at hsub ⊢
          · exact ⟨Nat.succ_pos _, Nat.succ_le_succ hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, .next hspec hsub.2.2.2.2⟩
          · exact ⟨Nat.succ_le_succ hsub.1, .next hspec hsub.2.1, hsub.2.2⟩
          · rintro t ht ⟨cf, he, hcf⟩
            cases he with
            | refl => rw [hspec] at hcf; cases hcf
            | next hs1 he1 =>
                rw [hspec] at hs1
                exact hsub _ (Nat.le_of_succ_le_succ ht) ⟨cf, Option.some.inj hs1 ▸ he1, hcf⟩

/-- Every `crossed` or `halted` result of `runRightPhase` corresponds to an exact `Executes` run of `step p` independent of non-empty `lp`. -/
theorem runRightPhase_sound (p : Program) :
    ∀ (fuel : Nat) {lp : List Symbol}, lp ≠ [] → ∀ (rv : RightLocal),
      match runRightPhase p fuel rv with
      | .crossed q' rs' t =>
          1 ≤ t ∧ t ≤ fuel ∧ q' < p.length ∧
            PNP.ClockedSearch.Executes (step p) (embedRight lp rv) t
              (embedLeft (q', lp.tail, lp.head?.getD none, []) rs')
      | .halted rvF t =>
          t ≤ fuel ∧
            PNP.ClockedSearch.Executes (step p) (embedRight lp rv) t (embedRight lp rvF) ∧
            step p (embedRight lp rvF) = none
      | .outOfFuel =>
          ∀ t ≤ fuel, ¬ PNP.ClockedSearch.HaltsIn (step p) (embedRight lp rv) t
  | 0, _, hlp, rv => by
      have hspec := stepRightLocal_spec p hlp rv
      cases hs : stepRightLocal p rv <;> simp only [runRightPhase, hs] at hspec ⊢
      · exact ⟨Nat.le_refl 0, .refl _, hspec⟩
      · exact not_haltsIn_zero_of_step_some hspec
      · exact not_haltsIn_zero_of_step_some hspec.2
  | n + 1, _, hlp, rv => by
      have hspec := stepRightLocal_spec p hlp rv
      cases hs : stepRightLocal p rv with
      | halt =>
          simp only [runRightPhase, hs] at hspec ⊢
          exact ⟨Nat.zero_le _, .refl _, hspec⟩
      | cross q' rs' =>
          simp only [runRightPhase, hs] at hspec ⊢
          exact ⟨Nat.le_refl 1, Nat.succ_pos n, hspec.1, .next hspec.2 (.refl _)⟩
      | stay rv' =>
          rw [hs] at hspec
          have hsub := runRightPhase_sound p n hlp rv'
          cases hr : runRightPhase p n rv' <;> simp only [runRightPhase, hs, hr] at hsub ⊢
          · exact ⟨Nat.succ_pos _, Nat.succ_le_succ hsub.2.1, hsub.2.2.1, .next hspec hsub.2.2.2⟩
          · exact ⟨Nat.succ_le_succ hsub.1, .next hspec hsub.2.1, hsub.2.2⟩
          · rintro t ht ⟨cf, he, hcf⟩
            cases he with
            | refl => rw [hspec] at hcf; cases hcf
            | next hs1 he1 =>
                rw [hspec] at hs1
                exact hsub _ (Nat.le_of_succ_le_succ ht) ⟨cf, Option.some.inj hs1 ▸ he1, hcf⟩

/-- Transitivity of `ClockedSearch.Executes`: composing `t₁`-step and `t₂`-step derivations yields a `(t₁ + t₂)`-step derivation. -/
theorem executes_trans {C : Type} {f : PNP.ClockedSearch.Step C} {a b c : C} {t₁ t₂ : Nat}
    (h₁ : PNP.ClockedSearch.Executes f a t₁ b) (h₂ : PNP.ClockedSearch.Executes f b t₂ c) :
    PNP.ClockedSearch.Executes f a (t₁ + t₂) c := by
  induction h₁ with
  | refl _ => rwa [Nat.zero_add]
  | next hs _ ih => rw [Nat.succ_add]; exact .next hs (ih h₂)

/-- Splitting an `Executes` derivation at an intermediate point `k ≤ t` when `t = k + r`. -/
theorem executes_drop_prefix {C : Type} {stepFn : PNP.ClockedSearch.Step C}
    {a b c : C} {k r : Nat}
    (hk : PNP.ClockedSearch.Executes stepFn a k b)
    (hkr : PNP.ClockedSearch.Executes stepFn a (k + r) c) :
    PNP.ClockedSearch.Executes stepFn b r c := by
  induction hk generalizing r with
  | refl _ => rwa [Nat.zero_add] at hkr
  | next hs _ ih =>
      rw [Nat.succ_add] at hkr
      cases hkr with
      | next hs' hrest =>
          rw [hs] at hs'
          exact ih (Option.some.inj hs' ▸ hrest)

/-- Halting output of a left-of-cut configuration is independent of the tape suffix to the right of the cut. -/
theorem haltOutput_embedLeft (p : Program) (lv : LeftLocal) (rs₁ rs₂ : List Symbol) :
    haltOutput p (embedLeft lv rs₁) = haltOutput p (embedLeft lv rs₂) := rfl

/-- Halting output of a right-of-cut configuration is independent of the tape prefix to the left of the cut. -/
theorem haltOutput_embedRight (p : Program) (lp₁ lp₂ : List Symbol) (rv : RightLocal) :
    haltOutput p (embedRight lp₁ rv) = haltOutput p (embedRight lp₂ rv) := rfl

/-- Initial left-of-cut local state for a non-empty prefix `u` (`u.length ≥ 1`). -/
def initialLeftLocal (u : Word) : LeftLocal :=
  (0, [], (u.map some).head?.getD none, (u.map some).tail)

/-- For non-empty `u`, `initial (u ++ v)` decomposes into `initialLeftLocal u` embedded with `v.map some`. -/
theorem initial_append_eq_embedLeft {u v : Word} (hu : u ≠ []) :
    initial (u ++ v) = embedLeft (initialLeftLocal u) (v.map some) := by
  cases u with
  | nil => exact False.elim (hu rfl)
  | cons _ _ => simp only [initial, initialLeftLocal, embedLeft, List.map_cons, List.map_append,
      List.head?_cons, Option.getD_some, List.tail_cons, List.cons_append]

private theorem initialLeftLocal_pos {u : Word} (hu : u ≠ []) :
    (0 : Int) + 1 + ((initialLeftLocal u).2.2.2.length : Int) = (u.length : Int) := by
  cases u with
  | nil => exact False.elim (hu rfl)
  | cons _ _ =>
      simp only [initialLeftLocal, List.map_cons, List.tail_cons, List.length_map, List.length_cons]
      omega

/-- Full crossing record of a bounded halting run starting left of cut `B`. -/
structure CrossingSummary where
  states : List Nat
  haltedLeft : Bool
  leftSteps : Nat
  rightSteps : Nat
  output : Option Bool

/-- Multi-round alternating execution decomposed across a tape boundary. -/
def runSplitFromLeft (p : Program) :
    Nat → Nat → LeftLocal → List Symbol → Option (CrossingSummary × Config)
  | 0, _, _, _ => none
  | rounds + 1, fuel, lv, rs =>
      match runLeftPhase p fuel lv with
      | .outOfFuel => none
      | .halted lvF tL =>
          let cfg := embedLeft lvF rs
          some ({ states := [], haltedLeft := true, leftSteps := tL, rightSteps := 0,
                  output := haltOutput p cfg }, cfg)
      | .crossed qR lp' tL =>
          let rv0 : RightLocal := (qR, [], rs.head?.getD none, rs.tail)
          match rounds with
          | 0 => none
          | rounds' + 1 =>
              match runRightPhase p (fuel - tL) rv0 with
              | .outOfFuel => none
              | .halted rvF tR =>
                  let cfg := embedRight lp' rvF
                  some ({ states := [qR], haltedLeft := false, leftSteps := tL, rightSteps := tR,
                          output := haltOutput p cfg }, cfg)
              | .crossed qL rs' tR =>
                  let lvNext : LeftLocal := (qL, lp'.tail, lp'.head?.getD none, [])
                  match runSplitFromLeft p rounds' (fuel - tL - tR) lvNext rs' with
                  | none => none
                  | some (sum, cfg) =>
                      some ({ states := qR :: qL :: sum.states,
                              haltedLeft := sum.haltedLeft,
                              leftSteps := tL + sum.leftSteps,
                              rightSteps := tR + sum.rightSteps,
                              output := sum.output }, cfg)

private theorem steps_le_halt {C : Type} {f : PNP.ClockedSearch.Step C} {a b c : C} {t₁ t₂ : Nat}
    (h₁ : PNP.ClockedSearch.Executes f a t₁ b) (h₂ : PNP.ClockedSearch.Executes f a t₂ c)
    (hc : f c = none) : t₁ ≤ t₂ := by
  refine Decidable.byContradiction fun hgt => ?_
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.gt_of_not_le hgt))
  have hrem := executes_drop_prefix h₂ (r := r) (by simpa only [hr] using h₁)
  cases hrem with
  | refl => omega
  | next hs' _ => rw [hc] at hs'; cases hs'

/-- Completeness of `runSplitFromLeft`: any halting run within `fuel < rounds` steps produces a `CrossingSummary` and final configuration. -/
theorem runSplitFromLeft_complete (p : Program) :
    ∀ (rounds fuel : Nat) (lv : LeftLocal) (rs : List Symbol),
      fuel < rounds →
      (∃ t ≤ fuel, PNP.ClockedSearch.HaltsIn (step p) (embedLeft lv rs) t) →
      ∃ sum cfg,
        runSplitFromLeft p rounds fuel lv rs = some (sum, cfg) ∧
        sum.leftSteps + sum.rightSteps ≤ fuel ∧
        (∀ q ∈ sum.states, q < p.length) ∧
        PNP.ClockedSearch.Executes (step p) (embedLeft lv rs) (sum.leftSteps + sum.rightSteps) cfg ∧
        step p cfg = none ∧
        sum.output = haltOutput p cfg := by
  intro rounds
  induction rounds using Nat.strong_induction_on with
  | h rounds ih =>
      intro fuel lv rs hlt ⟨tHalt, htFuel, cHalt, hExecHalt, hStepHalt⟩
      cases rounds with
      | zero => omega
      | succ r =>
          unfold runSplitFromLeft
          have hL := runLeftPhase_sound p fuel lv rs
          cases hLP : runLeftPhase p fuel lv with
          | outOfFuel =>
              rw [hLP] at hL
              exact False.elim (hL tHalt htFuel ⟨cHalt, hExecHalt, hStepHalt⟩)
          | halted lvF tL =>
              rw [hLP] at hL
              exact ⟨_, _, rfl, Nat.add_zero _ ▸ hL.1, fun _ h => False.elim (List.not_mem_nil h),
                Nat.add_zero _ ▸ hL.2.1, hL.2.2, rfl⟩
          | crossed qR lp' tL =>
              rw [hLP] at hL
              rcases hL with ⟨htL1, htLFuel, hlp', hqR, hExecL⟩
              have htL_le := steps_le_halt hExecL hExecHalt hStepHalt
              obtain ⟨tRem, htRem⟩ := Nat.exists_eq_add_of_le htL_le
              have hExecAfterL := executes_drop_prefix hExecL (htRem ▸ hExecHalt)
              cases r with
              | zero => omega
              | succ r' =>
                  dsimp only
                  have hR := runRightPhase_sound p (fuel - tL) hlp' (qR, [], rs.head?.getD none, rs.tail)
                  cases hRP : runRightPhase p (fuel - tL) (qR, [], rs.head?.getD none, rs.tail) with
                  | outOfFuel =>
                      rw [hRP] at hR
                      exact False.elim (hR tRem (by omega) ⟨cHalt, hExecAfterL, hStepHalt⟩)
                  | halted rvF tR =>
                      rw [hRP] at hR
                      rcases hR with ⟨htR, hExecR, hStepR⟩
                      refine ⟨_, _, rfl, by dsimp only; omega, fun q hq => ?_,
                        executes_trans hExecL hExecR, hStepR, rfl⟩
                      exact (List.mem_singleton.mp hq) ▸ hqR
                  | crossed qL rs' tR =>
                      rw [hRP] at hR
                      rcases hR with ⟨htR1, htRFuel, hqL, hExecR⟩
                      have htR_le := steps_le_halt hExecR hExecAfterL hStepHalt
                      obtain ⟨tRem2, htRem2⟩ := Nat.exists_eq_add_of_le htR_le
                      have hExecAfterR := executes_drop_prefix hExecR (htRem2 ▸ hExecAfterL)
                      obtain ⟨sum, cfg, hRec, hSteps, hStates, hExecSub, hStepSub, hOutSub⟩ :=
                        ih r' (by omega) (fuel - tL - tR)
                          (qL, lp'.tail, lp'.head?.getD none, []) rs'
                          (by omega) ⟨tRem2, by omega, cHalt, hExecAfterR, hStepHalt⟩
                      simp only [hRec]
                      refine ⟨_, _, rfl, by dsimp only; omega, fun q hq => ?_, ?_, hStepSub, hOutSub⟩
                      · rcases List.mem_cons.mp hq with rfl | hq2
                        · exact hqR
                        · rcases List.mem_cons.mp hq2 with rfl | hmem
                          · exact hqL
                          · exact hStates q hmem
                      · dsimp only
                        have h123 := executes_trans (executes_trans hExecL hExecR) hExecSub
                        rwa [Nat.add_add_add_comm] at h123

private inductive SplitFromLeftInv (p : Program) (rounds fuel : Nat) (lv : LeftLocal)
    (rs : List Symbol) : CrossingSummary → Config → Prop
  | haltedLeft (lvF : LeftLocal) (tL : Nat) :
      runLeftPhase p fuel lv = .halted lvF tL →
      SplitFromLeftInv p rounds fuel lv rs
        ⟨[], true, tL, 0, haltOutput p (embedLeft lvF rs)⟩ (embedLeft lvF rs)
  | haltedRight (r' qR : Nat) (lp' : List Symbol) (tL : Nat) (rvF : RightLocal) (tR : Nat) :
      rounds = r' + 2 →
      runLeftPhase p fuel lv = .crossed qR lp' tL →
      runRightPhase p (fuel - tL) (qR, [], rs.head?.getD none, rs.tail) = .halted rvF tR →
      SplitFromLeftInv p rounds fuel lv rs
        ⟨[qR], false, tL, tR, haltOutput p (embedRight lp' rvF)⟩ (embedRight lp' rvF)
  | crossedBoth (r' qR : Nat) (lp' : List Symbol) (tL qL : Nat) (rs' : List Symbol) (tR : Nat)
      (sum' : CrossingSummary) (cfg' : Config) :
      rounds = r' + 2 →
      runLeftPhase p fuel lv = .crossed qR lp' tL →
      runRightPhase p (fuel - tL) (qR, [], rs.head?.getD none, rs.tail) = .crossed qL rs' tR →
      runSplitFromLeft p r' (fuel - tL - tR) (qL, lp'.tail, lp'.head?.getD none, []) rs' =
        some (sum', cfg') →
      SplitFromLeftInv p rounds fuel lv rs
        ⟨qR :: qL :: sum'.states, sum'.haltedLeft, tL + sum'.leftSteps, tR + sum'.rightSteps,
          sum'.output⟩ cfg'

private theorem runSplitFromLeft_inv {p : Program} {rounds fuel : Nat} {lv : LeftLocal}
    {rs : List Symbol} {sum : CrossingSummary} {cfg : Config}
    (h : runSplitFromLeft p rounds fuel lv rs = some (sum, cfg)) :
    SplitFromLeftInv p rounds fuel lv rs sum cfg := by
  cases rounds with
  | zero => cases h
  | succ r =>
      unfold runSplitFromLeft at h
      cases hLP : runLeftPhase p fuel lv with
      | outOfFuel => rw [hLP] at h; cases h
      | halted lvF tL =>
          rw [hLP] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact .haltedLeft lvF tL hLP
      | crossed qR lp' tL =>
          rw [hLP] at h
          cases r with
          | zero => cases h
          | succ r' =>
              dsimp only at h
              cases hRP : runRightPhase p (fuel - tL) (qR, [], rs.head?.getD none, rs.tail) with
              | outOfFuel => rw [hRP] at h; cases h
              | halted rvF tR =>
                  rw [hRP] at h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
                  exact .haltedRight r' qR lp' tL rvF tR rfl hLP hRP
              | crossed qL rs' tR =>
                  rw [hRP] at h
                  dsimp only at h
                  cases hRec : runSplitFromLeft p r' (fuel - tL - tR)
                      (qL, lp'.tail, lp'.head?.getD none, []) rs' with
                  | none => rw [hRec] at h; cases h
                  | some sc =>
                      rcases sc with ⟨sum', cfg'⟩
                      rw [hRec] at h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
                      exact .crossedBoth r' qR lp' tL qL rs' tR sum' cfg' rfl hLP hRP hRec

/-- Hennie–Rabin–Scott Crossing-Sequence Cut-and-Paste Theorem on `PNP.BinaryMachine`. -/
theorem crossing_cut_and_paste (p : Program) :
    ∀ (rounds₁ rounds₂ fuel₁ fuel₂ : Nat)
      (lv₁ lv₂ : LeftLocal) (rs₁ rs₂ : List Symbol)
      (sum₁ sum₂ : CrossingSummary) (cfg₁ cfg₂ : Config),
      runSplitFromLeft p rounds₁ fuel₁ lv₁ rs₁ = some (sum₁, cfg₁) →
      runSplitFromLeft p rounds₂ fuel₂ lv₂ rs₂ = some (sum₂, cfg₂) →
      sum₁.states = sum₂.states →
      sum₁.haltedLeft = sum₂.haltedLeft →
      ∃ cfg',
        PNP.ClockedSearch.Executes (step p) (embedLeft lv₁ rs₂) (sum₁.leftSteps + sum₂.rightSteps) cfg' ∧
        step p cfg' = none ∧
        haltOutput p cfg' = (if sum₁.haltedLeft then sum₁.output else sum₂.output) := by
  intro rounds₁
  induction rounds₁ using Nat.strong_induction_on with
  | h rounds₁ ih =>
      intro rounds₂ fuel₁ fuel₂ lv₁ lv₂ rs₁ rs₂ sum₁ sum₂ cfg₁ cfg₂ h1 h2 hst hside
      rcases runSplitFromLeft_inv h1 with
        ⟨lvF₁, tL₁, hLP₁⟩ |
        ⟨r₁', qR₁, lp₁', tL₁, rvF₁, tR₁, _, hLP₁, _⟩ |
        ⟨r₁', qR₁, lp₁', tL₁, qL₁, rs₁', tR₁, sum₁', cfg₁', hr₁, hLP₁, _, hRec₁⟩ <;>
      rcases runSplitFromLeft_inv h2 with
        ⟨lvF₂, tL₂, _⟩ |
        ⟨r₂', qR₂, lp₂', tL₂, rvF₂, tR₂, _, _, hRP₂⟩ |
        ⟨r₂', qR₂, lp₂', tL₂, qL₂, rs₂', tR₂, sum₂', cfg₂', _, _, hRP₂, hRec₂⟩
      · have hL₁ := runLeftPhase_sound p fuel₁ lv₁ rs₂
        rw [hLP₁] at hL₁
        exact ⟨embedLeft lvF₁ rs₂, Nat.add_zero _ ▸ hL₁.2.1, hL₁.2.2, rfl⟩
      · cases hst
      · cases hst
      · cases hst
      · dsimp only at hst
        obtain rfl : qR₁ = qR₂ := List.cons.inj hst |>.1
        have hL₁ := runLeftPhase_sound p fuel₁ lv₁ rs₂
        rw [hLP₁] at hL₁
        have hR₂ := runRightPhase_sound p (fuel₂ - tL₂) hL₁.2.2.1
          (qR₁, [], rs₂.head?.getD none, rs₂.tail)
        rw [hRP₂] at hR₂
        exact ⟨embedRight lp₁' rvF₂, executes_trans hL₁.2.2.2.2 hR₂.2.1, hR₂.2.2, rfl⟩
      · cases (List.cons.inj hst).2
      · cases hst
      · cases (List.cons.inj hst).2
      · dsimp only at hst hside ⊢
        obtain ⟨rfl, hst1⟩ := List.cons.inj hst
        obtain ⟨rfl, hst'⟩ := List.cons.inj hst1
        have hL₁ := runLeftPhase_sound p fuel₁ lv₁ rs₂
        rw [hLP₁] at hL₁
        have hR₂ := runRightPhase_sound p (fuel₂ - tL₂) hL₁.2.2.1
          (qR₁, [], rs₂.head?.getD none, rs₂.tail)
        rw [hRP₂] at hR₂
        obtain ⟨cfg', hExec', hStep', hOut'⟩ := ih r₁' (by omega) r₂'
          (fuel₁ - tL₁ - tR₁) (fuel₂ - tL₂ - tR₂)
          (qL₁, lp₁'.tail, lp₁'.head?.getD none, [])
          (qL₁, lp₂'.tail, lp₂'.head?.getD none, [])
          rs₁' rs₂' sum₁' sum₂' _ _ hRec₁ hRec₂ hst' hside
        have h123 := executes_trans (executes_trans hL₁.2.2.2.2 hR₂.2.2.2) hExec'
        rw [Nat.add_add_add_comm] at h123
        exact ⟨cfg', h123, hStep', hOut'⟩

/-- Trace of `(rightBoundary, nextState)` crossing events emitted along `fuel` transitions
starting at head position `pos : Int`. Each step emits at most one boundary. -/
def traceBoundaries (p : Program) : Nat → Int → Config → List (Int × Nat)
  | 0, _, _ => []
  | fuel + 1, pos, c =>
      match lookup p c.1 c.2.2.1 with
      | none => []
      | some ins =>
          if ins.1 < p.length then
            match action ins.2 c.2 with
            | none => []
            | some t' =>
                if ins.2 = 1 then
                  (pos, ins.1) :: traceBoundaries p fuel (pos - 1) (ins.1, t')
                else if ins.2 = 2 then
                  (pos + 1, ins.1) :: traceBoundaries p fuel (pos + 1) (ins.1, t')
                else
                  traceBoundaries p fuel pos (ins.1, t')
          else []

/-- A `fuel`-step boundary trace records at most `fuel` crossing events. -/
theorem traceBoundaries_length_le (p : Program) :
    ∀ (fuel : Nat) (pos : Int) (c : Config),
      (traceBoundaries p fuel pos c).length ≤ fuel
  | 0, _, _ => Nat.zero_le 0
  | n + 1, pos, c => by
      unfold traceBoundaries
      cases lookup p c.1 c.2.2.1 with
      | none => exact Nat.zero_le _
      | some ins =>
          dsimp only
          split
          · cases action ins.2 c.2 with
            | none => exact Nat.zero_le _
            | some t' =>
                dsimp only
                split
                · exact Nat.succ_le_succ (traceBoundaries_length_le p n (pos - 1) (ins.1, t'))
                · split
                  · exact Nat.succ_le_succ (traceBoundaries_length_le p n (pos + 1) (ins.1, t'))
                  · exact Nat.le_trans (traceBoundaries_length_le p n pos (ins.1, t')) (Nat.le_succ _)
          · exact Nat.zero_le _

private theorem two_ne_one : (2 : Nat) ≠ 1 := by decide

private theorem traceBoundaries_stepLeftLocal (p : Program) (n B : Nat) (pos : Int)
    (lv : LeftLocal) (rs : List Symbol)
    (hpos : pos + 1 + (lv.2.2.2.length : Int) = (B : Int)) :
    match stepLeftLocal p lv with
    | .halt =>
        (traceBoundaries p (n + 1) pos (embedLeft lv rs)).filter (fun e => decide (e.1 = (B : Int))) = []
    | .cross q' lp' =>
        (traceBoundaries p (n + 1) pos (embedLeft lv rs)).filter (fun e => decide (e.1 = (B : Int))) =
          ((B : Int), q') ::
            ((traceBoundaries p n (B : Int)
              (embedRight lp' (q', [], rs.head?.getD none, rs.tail))).filter
              (fun e => decide (e.1 = (B : Int))))
    | .stay lv' =>
        ∃ pos', pos' + 1 + (lv'.2.2.2.length : Int) = (B : Int) ∧
          (traceBoundaries p (n + 1) pos (embedLeft lv rs)).filter (fun e => decide (e.1 = (B : Int))) =
            (traceBoundaries p n pos' (embedLeft lv' rs)).filter (fun e => decide (e.1 = (B : Int))) := by
  rcases lv with ⟨q, l, cur, midL⟩
  dsimp only at hpos
  simp only [stepLeftLocal, traceBoundaries, embedLeft]
  cases lookup p q cur with
  | none => rfl
  | some ins =>
      rcases ins with ⟨q', op⟩
      dsimp only
      if hlt : q' < p.length then
        simp only [hlt, ↓reduceIte]
        match op with
        | 0 | _ + 6 => rfl
        | 3 | 4 | 5 => exact ⟨pos, hpos, rfl⟩
        | 1 =>
            have hne : decide (pos = (B : Int)) = false := decide_eq_false (by omega)
            exact ⟨pos - 1, by dsimp only; simp only [List.length_cons]; omega,
              by simp only [action, left, List.cons_append, List.filter_cons, hne,
                Bool.false_eq_true, ↓reduceIte]⟩
        | 2 =>
            cases midL with
            | nil =>
                have hposB : pos + 1 = (B : Int) := by simp only [List.length_nil] at hpos; omega
                simp only [action, right, List.nil_append, embedRight,
                  two_ne_one, ↓reduceIte, hposB, List.filter_cons, decide_true]
            | cons m ms =>
                have hne : decide (pos + 1 = (B : Int)) = false :=
                  decide_eq_false (by simp only [List.length_cons] at hpos; omega)
                exact ⟨pos + 1, by dsimp only; simp only [List.length_cons] at hpos; omega,
                  by simp only [action, right, List.cons_append, List.head?_cons,
                    Option.getD_some, List.tail_cons, two_ne_one, ↓reduceIte,
                    List.filter_cons, hne, Bool.false_eq_true]⟩
      else
        simp only [hlt, ↓reduceIte, List.filter_nil]

private theorem traceBoundaries_stepRightLocal (p : Program) (n B : Nat) (pos : Int)
    {lp : List Symbol} (hlp : lp ≠ []) (rv : RightLocal)
    (hpos : (B : Int) + (rv.2.1.length : Int) = pos) :
    match stepRightLocal p rv with
    | .halt =>
        (traceBoundaries p (n + 1) pos (embedRight lp rv)).filter (fun e => decide (e.1 = (B : Int))) = []
    | .cross q' rs' =>
        (traceBoundaries p (n + 1) pos (embedRight lp rv)).filter (fun e => decide (e.1 = (B : Int))) =
          ((B : Int), q') ::
            ((traceBoundaries p n ((B : Int) - 1)
              (embedLeft (q', lp.tail, lp.head?.getD none, []) rs')).filter
              (fun e => decide (e.1 = (B : Int))))
    | .stay rv' =>
        ∃ pos', (B : Int) + (rv'.2.1.length : Int) = pos' ∧
          (traceBoundaries p (n + 1) pos (embedRight lp rv)).filter (fun e => decide (e.1 = (B : Int))) =
            (traceBoundaries p n pos' (embedRight lp rv')).filter (fun e => decide (e.1 = (B : Int))) := by
  rcases rv with ⟨q, rRel, cur, r⟩
  dsimp only at hpos
  simp only [stepRightLocal, traceBoundaries, embedRight]
  cases lookup p q cur with
  | none => rfl
  | some ins =>
      rcases ins with ⟨q', op⟩
      dsimp only
      if hlt : q' < p.length then
        simp only [hlt, ↓reduceIte]
        match op with
        | 0 | _ + 6 => rfl
        | 3 | 4 | 5 => exact ⟨pos, hpos, rfl⟩
        | 1 =>
            cases rRel with
            | nil =>
                have hposB : pos = (B : Int) := by simp only [List.length_nil] at hpos; omega
                cases lp with
                | nil => exact False.elim (hlp rfl)
                | cons b lpTail =>
                    dsimp only [action, left, List.nil_append, embedLeft, List.head?_cons,
                      Option.getD_some, List.tail_cons]
                    simp only [hposB, List.filter_cons, decide_true, ↓reduceIte]
            | cons s ss =>
                have hne : decide (pos = (B : Int)) = false :=
                  decide_eq_false (by simp only [List.length_cons] at hpos; omega)
                exact ⟨pos - 1, by dsimp only; simp only [List.length_cons] at hpos; omega,
                  by dsimp only [action, left, List.cons_append, List.head?_cons,
                    Option.getD_some, List.tail_cons]; simp only [List.filter_cons, hne,
                    Bool.false_eq_true, ↓reduceIte]⟩
        | 2 =>
            have hne : decide (pos + 1 = (B : Int)) = false := decide_eq_false (by omega)
            exact ⟨pos + 1, by dsimp only; simp only [List.length_cons]; omega,
              by simp only [action, right, List.cons_append, two_ne_one,
                ↓reduceIte, List.filter_cons, hne, Bool.false_eq_true]⟩
      else
        simp only [hlt, ↓reduceIte, List.filter_nil]

private theorem traceBoundaries_embedLeft_eq_filter_phase (p : Program) :
    ∀ (fuel : Nat) (B : Nat) (pos : Int) (lv : LeftLocal) (rs : List Symbol),
      pos + 1 + (lv.2.2.2.length : Int) = (B : Int) →
      match runLeftPhase p fuel lv with
      | .outOfFuel => True
      | .halted _ _ =>
          (traceBoundaries p fuel pos (embedLeft lv rs)).filter (fun e => decide (e.1 = (B : Int))) = []
      | .crossed qR lp' tL =>
          (traceBoundaries p fuel pos (embedLeft lv rs)).filter (fun e => decide (e.1 = (B : Int))) =
            ((B : Int), qR) ::
              ((traceBoundaries p (fuel - tL) (B : Int)
                (embedRight lp' (qR, [], rs.head?.getD none, rs.tail))).filter
                (fun e => decide (e.1 = (B : Int))))
  | 0, _, _, lv, _, _ => by
      cases hs : stepLeftLocal p lv <;> simp only [runLeftPhase, traceBoundaries, hs, List.filter_nil]
  | n + 1, B, pos, lv, rs, hpos => by
      have hStep := traceBoundaries_stepLeftLocal p n B pos lv rs hpos
      cases hs : stepLeftLocal p lv with
      | halt | cross _ _ =>
          simp only [hs] at hStep
          simp only [runLeftPhase, hs, Nat.add_sub_cancel_right]
          exact hStep
      | stay lv' =>
          simp only [hs] at hStep
          rcases hStep with ⟨pos', hpos', hEq⟩
          have ih' := traceBoundaries_embedLeft_eq_filter_phase p n B pos' lv' rs hpos'
          cases hr : runLeftPhase p n lv' <;>
            simp only [runLeftPhase, hs, hr, Nat.succ_sub_succ_eq_sub] at ih' ⊢
          · rw [hEq, ih']
          · rw [hEq, ih']

private theorem traceBoundaries_embedRight_eq_filter_phase (p : Program) :
    ∀ (fuel B : Nat) (pos : Int) {lp : List Symbol}, lp ≠ [] →
      ∀ (rv : RightLocal),
      (B : Int) + (rv.2.1.length : Int) = pos →
      match runRightPhase p fuel rv with
      | .outOfFuel => True
      | .halted _ _ =>
          (traceBoundaries p fuel pos (embedRight lp rv)).filter (fun e => decide (e.1 = (B : Int))) = []
      | .crossed qL rs' tR =>
          (traceBoundaries p fuel pos (embedRight lp rv)).filter (fun e => decide (e.1 = (B : Int))) =
            ((B : Int), qL) ::
              ((traceBoundaries p (fuel - tR) ((B : Int) - 1)
                (embedLeft (qL, lp.tail, lp.head?.getD none, []) rs')).filter
                (fun e => decide (e.1 = (B : Int))))
  | 0, _, _, _, _, rv, _ => by
      cases hs : stepRightLocal p rv <;> simp only [runRightPhase, traceBoundaries, hs, List.filter_nil]
  | n + 1, B, pos, _, hlp, rv, hpos => by
      have hStep := traceBoundaries_stepRightLocal p n B pos hlp rv hpos
      cases hs : stepRightLocal p rv with
      | halt | cross _ _ =>
          simp only [hs] at hStep
          simp only [runRightPhase, hs, Nat.add_sub_cancel_right]
          exact hStep
      | stay rv' =>
          simp only [hs] at hStep
          rcases hStep with ⟨pos', hpos', hEq⟩
          have ih' := traceBoundaries_embedRight_eq_filter_phase p n B pos' hlp rv' hpos'
          cases hr : runRightPhase p n rv' <;>
            simp only [runRightPhase, hs, hr, Nat.succ_sub_succ_eq_sub] at ih' ⊢
          · rw [hEq, ih']
          · rw [hEq, ih']

/-- The crossing states recorded by `runSplitFromLeft` match the states emitted at boundary `B` in `traceBoundaries`. -/
theorem runSplitFromLeft_states_eq_traceBoundaries (p : Program) :
    ∀ (rounds fuel B : Nat) (pos : Int) (lv : LeftLocal) (rs : List Symbol)
      (sum : CrossingSummary) (cfg : Config),
      pos + 1 + (lv.2.2.2.length : Int) = (B : Int) →
      runSplitFromLeft p rounds fuel lv rs = some (sum, cfg) →
      sum.states =
        ((traceBoundaries p fuel pos (embedLeft lv rs)).filter
          (fun e => decide (e.1 = (B : Int)))).map Prod.snd := by
  intro rounds
  induction rounds using Nat.strong_induction_on with
  | h rounds ih =>
      intro fuel B pos lv rs sum cfg hpos h
      rcases runSplitFromLeft_inv h with
        ⟨lvF, tL, hLP⟩ |
        ⟨r', qR, lp', tL, rvF, tR, _, hLP, hRP⟩ |
        ⟨r', qR, lp', tL, qL, rs', tR, sum', cfg', hr, hLP, hRP, hRec⟩
      · have hLf := traceBoundaries_embedLeft_eq_filter_phase p fuel B pos lv rs hpos
        rw [hLP] at hLf; simp only [hLf, List.map_nil]
      · have hLf := traceBoundaries_embedLeft_eq_filter_phase p fuel B pos lv rs hpos
        have hLs := runLeftPhase_sound p fuel lv rs
        rw [hLP] at hLf hLs
        have hRf := traceBoundaries_embedRight_eq_filter_phase p (fuel - tL) B (B : Int)
          hLs.2.2.1 (qR, [], rs.head?.getD none, rs.tail) (by simp only [List.length_nil, Int.ofNat_zero, Int.add_zero])
        rw [hRP] at hRf
        simp only [hLf, hRf, List.map_cons, List.map_nil]
      · have hLf := traceBoundaries_embedLeft_eq_filter_phase p fuel B pos lv rs hpos
        have hLs := runLeftPhase_sound p fuel lv rs
        rw [hLP] at hLf hLs
        have hRf := traceBoundaries_embedRight_eq_filter_phase p (fuel - tL) B (B : Int)
          hLs.2.2.1 (qR, [], rs.head?.getD none, rs.tail) (by simp only [List.length_nil, Int.ofNat_zero, Int.add_zero])
        rw [hRP] at hRf
        have ih' := ih r' (by omega) (fuel - tL - tR) B ((B : Int) - 1)
          (qL, lp'.tail, lp'.head?.getD none, []) rs' sum' _
          (by simp only [List.length_nil, Int.ofNat_zero, Int.add_zero, Int.sub_add_cancel]) hRec
        simp only [hLf, hRf, List.map_cons, ih']

/-- Any halting `evaluate p (u ++ v) fuel = some b` with `u ≠ []` admits a matching `runSplitFromLeft` crossing summary at cut `u.length`. -/
theorem initial_split_summary (p : Program) (u v : Word) (hu : u ≠ []) (fuel : Nat) {b : Bool}
    (heval : evaluate p (u ++ v) fuel = some b) :
    ∃ sum cfg,
      runSplitFromLeft p (fuel + 1) fuel (initialLeftLocal u) (v.map some) = some (sum, cfg) ∧
      sum.leftSteps + sum.rightSteps ≤ fuel ∧
      (∀ q ∈ sum.states, q < p.length) ∧
      sum.output = some b ∧
      sum.states =
        ((traceBoundaries p fuel 0 (initial (u ++ v))).filter
          (fun e => decide (e.1 = (u.length : Int)))).map Prod.snd := by
  obtain ⟨t, ht, final, hExec, hOut⟩ := (evaluate_spec p (u ++ v) fuel b).mp heval
  have hStepNone := haltOutput_halts p final hOut
  rw [initial_append_eq_embedLeft hu] at hExec
  obtain ⟨sum, cfg, hRun, hSteps, hStates, hExecCfg, hStepCfg, hOutCfg⟩ :=
    runSplitFromLeft_complete p (fuel + 1) fuel (initialLeftLocal u) (v.map some)
      (Nat.lt_succ_self fuel) ⟨t, ht, final, hExec, hStepNone⟩
  have hCfgEq : cfg = final :=
    congrArg Prod.fst
      ((PNP.ClockedSearch.run_of_executes_to_halt (step p) hExecCfg hStepCfg fuel hSteps).symm.trans
        (PNP.ClockedSearch.run_of_executes_to_halt (step p) hExec hStepNone fuel ht))
  have hTrace := runSplitFromLeft_states_eq_traceBoundaries p (fuel + 1) fuel u.length 0
    (initialLeftLocal u) (v.map some) sum cfg (initialLeftLocal_pos hu) hRun
  rw [← initial_append_eq_embedLeft hu] at hTrace
  exact ⟨sum, cfg, hRun, hSteps, hStates, by rw [hOutCfg, hCfgEq, hOut], hTrace⟩

/-- Symmetric fuel-preserving cut-and-paste for equal-answer halting runs sharing
boundary crossing state sequence and halting side. -/
theorem crossing_cut_and_paste_min_fuel (p : Program)
    {u₁ u₂ v₁ v₂ : Word} (hu₁ : u₁ ≠ []) (hu₂ : u₂ ≠ []) (fuel : Nat) {b : Bool}
    (h1 : evaluate p (u₁ ++ v₁) fuel = some b)
    (h2 : evaluate p (u₂ ++ v₂) fuel = some b)
    (hStates :
      ((traceBoundaries p fuel 0 (initial (u₁ ++ v₁))).filter
        (fun e => decide (e.1 = (u₁.length : Int)))).map Prod.snd =
      ((traceBoundaries p fuel 0 (initial (u₂ ++ v₂))).filter
        (fun e => decide (e.1 = (u₂.length : Int)))).map Prod.snd)
    (hSide :
      ∃ sum₁ cfg₁ sum₂ cfg₂,
        runSplitFromLeft p (fuel + 1) fuel (initialLeftLocal u₁) (v₁.map some) = some (sum₁, cfg₁) ∧
        runSplitFromLeft p (fuel + 1) fuel (initialLeftLocal u₂) (v₂.map some) = some (sum₂, cfg₂) ∧
        sum₁.haltedLeft = sum₂.haltedLeft) :
    evaluate p (u₁ ++ v₂) fuel = some b ∨ evaluate p (u₂ ++ v₁) fuel = some b := by
  obtain ⟨sum₁, cfg₁, hRun₁, hSteps₁, _, hOut₁, hTr₁⟩ := initial_split_summary p u₁ v₁ hu₁ fuel h1
  obtain ⟨sum₂, cfg₂, hRun₂, hSteps₂, _, hOut₂, hTr₂⟩ := initial_split_summary p u₂ v₂ hu₂ fuel h2
  obtain ⟨s₁, _, s₂, _, hs₁, hs₂, hEqSide⟩ := hSide
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (hRun₁.symm.trans hs₁))
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (hRun₂.symm.trans hs₂))
  have hStatesEq : sum₁.states = sum₂.states := by rw [hTr₁, hTr₂, hStates]
  if hLe : sum₁.leftSteps + sum₂.rightSteps ≤ fuel then
    obtain ⟨cfg₁₂, hExec₁₂, _, hOut₁₂⟩ := crossing_cut_and_paste p (fuel + 1) (fuel + 1) fuel fuel
      (initialLeftLocal u₁) (initialLeftLocal u₂) (v₁.map some) (v₂.map some)
      sum₁ sum₂ cfg₁ cfg₂ hRun₁ hRun₂ hStatesEq hEqSide
    refine Or.inl ((evaluate_spec _ _ _ _).mpr ⟨_, hLe, cfg₁₂,
      by rw [initial_append_eq_embedLeft hu₁]; exact hExec₁₂, ?_⟩)
    rw [hOut₁₂]; split <;> [exact hOut₁; exact hOut₂]
  else
    obtain ⟨cfg₂₁, hExec₂₁, _, hOut₂₁⟩ := crossing_cut_and_paste p (fuel + 1) (fuel + 1) fuel fuel
      (initialLeftLocal u₂) (initialLeftLocal u₁) (v₂.map some) (v₁.map some)
      sum₂ sum₁ cfg₂ cfg₁ hRun₂ hRun₁ hStatesEq.symm hEqSide.symm
    refine Or.inr ((evaluate_spec _ _ _ _).mpr ⟨sum₂.leftSteps + sum₁.rightSteps, by omega, cfg₂₁,
      by rw [initial_append_eq_embedLeft hu₂]; exact hExec₂₁, ?_⟩)
    rw [hOut₂₁]; split <;> [exact hOut₂; exact hOut₁]

/-! ## Section 3: Constructive List Averaging, Pigeonhole & `blockEqWord` $\Omega(n^2)$ Lower Bound -/

/-- Sum of filtered sublist lengths over a duplicate-free list of keys is bounded by list length. -/
theorem sum_filter_length_le_of_nodup {α β : Type} [DecidableEq β] (key : α → β) :
    ∀ (bs : List β) (_ : bs.Nodup) (es : List α),
      (bs.map (fun b => (es.filter (fun e => decide (key e = b))).length)).sum ≤ es.length
  | _, _, [] => by
      simp only [List.filter_nil, List.length_nil, List.map_const', List.sum_replicate,
        Nat.nsmul_eq_mul, Nat.mul_zero, Nat.le_refl]
  | bs, hbs, a :: tl => by
      have hsub := sum_filter_length_le_of_nodup key bs hbs tl
      have hstep :
          (bs.map (fun b => ((a :: tl).filter (fun e => decide (key e = b))).length)).sum ≤
            (bs.map (fun b => (tl.filter (fun e => decide (key e = b))).length)).sum + 1 := by
        induction bs with
        | nil => exact Nat.zero_le 1
        | cons b bs' ihb =>
            obtain ⟨hbNotMem, hbs'⟩ := List.nodup_cons.mp hbs
            have hsub' : (bs'.map (fun b' => (tl.filter (fun e => decide (key e = b'))).length)).sum ≤ tl.length := by
              simp only [List.map_cons, List.sum_cons] at hsub; omega
            have ihb' := ihb hbs' hsub'
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
            if hEq : key a = b then
              have hsame : (bs'.map (fun b' => ((a :: tl).filter (fun e => decide (key e = b'))).length)).sum =
                  (bs'.map (fun b' => (tl.filter (fun e => decide (key e = b'))).length)).sum :=
                congrArg List.sum (List.map_congr_left fun b' hb' => by
                  have hne : key a ≠ b' := fun heq' => hbNotMem (hEq ▸ heq' ▸ hb')
                  simp only [List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte])
              rw [hsame]
              simp only [List.filter_cons, decide_eq_true hEq, ↓reduceIte, List.length_cons]
              omega
            else
              have hhd : ((a :: tl).filter (fun e => decide (key e = b))).length =
                  (tl.filter (fun e => decide (key e = b))).length := by
                simp only [List.filter_cons, decide_eq_false hEq, Bool.false_eq_true, ↓reduceIte]
              rw [hhd]
              omega
      simp only [List.length_cons]; omega

/-- Constructive list-averaging principle (`Classical.choice`-free): if `xs ≠ []` and
`∑_{x ∈ xs} f x ≤ S`, then `∃ x ∈ xs, f x ≤ S / xs.length`. -/
theorem exists_mem_le_div_of_sum_le {α : Type} (xs : List α) (f : α → Nat) (S : Nat)
    (hne : xs ≠ []) (hsum : (xs.map f).sum ≤ S) :
    ∃ x ∈ xs, f x ≤ S / xs.length := by
  refine Decidable.byContradiction fun hnone => ?_
  let K := S / xs.length + 1
  have hlowerGen : ∀ ys : List α, (∀ y ∈ ys, K ≤ f y) → ys.length * K ≤ (ys.map f).sum := by
    intro ys hys
    induction ys with
    | nil => simp only [List.length_nil, Nat.zero_mul, Nat.zero_le]
    | cons y tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have hy := hys y List.mem_cons_self
        have htl := ih fun z hz => hys z (List.mem_cons_of_mem y hz)
        omega
  have hlower := hlowerGen xs fun x hx => by
    have hnot : ¬ f x ≤ S / xs.length := fun hle => hnone ⟨x, hx, hle⟩
    dsimp only [K]; omega
  have hpos : 0 < xs.length := List.length_pos_iff.mpr hne
  have hdiv := Nat.div_add_mod S xs.length
  have hmod := Nat.mod_lt S hpos
  dsimp only [K] at hlower
  rw [Nat.mul_add, Nat.mul_one] at hlower
  omega

/-- All binary words of length `m`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | m + 1 => (wordsOfLen m).map (false :: ·) ++ (wordsOfLen m).map (true :: ·)

/-- Number of binary words of length `m` in `wordsOfLen m` is `2 ^ m`. -/
theorem wordsOfLen_length (m : Nat) : (wordsOfLen m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [wordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ, Nat.mul_two]

/-- Membership in `wordsOfLen m` characterizes binary words of length `m`. -/
theorem mem_wordsOfLen_iff (m : Nat) (w : Word) : w ∈ wordsOfLen m ↔ w.length = m := by
  induction m generalizing w with
  | zero =>
      cases w with
      | nil => exact ⟨fun _ => rfl, fun _ => List.mem_singleton.mpr rfl⟩
      | cons _ _ =>
          simp only [wordsOfLen, List.mem_singleton, reduceCtorEq, List.length_cons,
            Nat.add_one_ne_zero]
  | succ m ih =>
      cases w with
      | nil =>
          simp only [wordsOfLen, List.mem_append, List.mem_map, reduceCtorEq, and_false,
            exists_false, or_self, List.length_nil, Nat.zero_ne_add_one]
      | cons b tl =>
          simp only [wordsOfLen, List.mem_append, List.mem_map, List.cons.injEq,
            List.length_cons, Nat.add_right_cancel_iff]
          cases b
          · simp only [Bool.true_eq_false, false_and, and_false, exists_false, or_false,
              true_and, exists_eq_right, ih]
          · simp only [Bool.false_eq_true, false_and, and_false, exists_false, false_or,
              true_and, exists_eq_right, ih]

/-- The enumeration `wordsOfLen m` has no duplicate words. -/
theorem wordsOfLen_nodup (m : Nat) : (wordsOfLen m).Nodup := by
  induction m with
  | zero => decide
  | succ m ih =>
      simp only [wordsOfLen, List.nodup_append]
      refine ⟨ih.map fun _ _ h => (List.cons.inj h).2, ih.map fun _ _ h => (List.cons.inj h).2, ?_⟩
      intro w₁ hw1 w₂ hw2 heq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw1
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw2
      cases heq

/-- Enumeration of all `List Nat` of length `≤ K` with entries `< Q`. -/
def boundedLists (Q : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | K + 1 => [] :: ((List.range Q).flatMap fun q => (boundedLists Q K).map (q :: ·))

/-- Upper bound `(Q + 1) ^ K` on the number of lists of length `≤ K` with entries `< Q`. -/
theorem boundedLists_length_le (Q K : Nat) : (boundedLists Q K).length ≤ (Q + 1) ^ K := by
  induction K with
  | zero => simp only [boundedLists, List.length_singleton, Nat.pow_zero, Nat.le_refl]
  | succ K ih =>
      unfold boundedLists
      simp only [List.length_cons, List.length_flatMap, List.length_map]
      have hsum : ((List.range Q).map fun _ => (boundedLists Q K).length).sum =
          Q * (boundedLists Q K).length := by
        simp only [List.map_const', List.length_range, List.sum_replicate, Nat.nsmul_eq_mul]
      rw [hsum]
      have h1 : 1 ≤ (Q + 1) ^ K := Nat.one_le_pow K (Q + 1) (Nat.succ_pos Q)
      have h2 := Nat.mul_le_mul_left Q ih
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm ((Q + 1) ^ K) Q]
      omega

/-- Completeness of `boundedLists Q K`: every list of length `≤ K` with entries `< Q` appears in it. -/
theorem mem_boundedLists {Q K : Nat} :
    ∀ {cs : List Nat}, cs.length ≤ K → (∀ q ∈ cs, q < Q) → cs ∈ boundedLists Q K := by
  induction K with
  | zero =>
      intro cs hlen _
      obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      exact List.mem_singleton.mpr rfl
  | succ K ih =>
      intro cs hlen hq
      cases cs with
      | nil => exact List.mem_cons_self
      | cons q tl =>
          simp only [boundedLists, List.mem_cons, List.mem_flatMap, List.mem_range,
            List.mem_map, reduceCtorEq, false_or]
          exact ⟨q, hq q List.mem_cons_self, tl,
            ih (Nat.le_of_succ_le_succ hlen) (fun q' hq' => hq q' (List.mem_cons_of_mem q hq')), rfl⟩

/-- Enumeration of all crossing keys `(k, haltedLeft, cs)` with `k < W`, `cs.length ≤ K`,
and entries `< Q`. -/
def allCrossingKeys (W Q K : Nat) : List (Nat × Bool × List Nat) :=
  (List.range W).flatMap fun k =>
    ([false, true] : List Bool).flatMap fun b =>
      (boundedLists Q K).map fun cs => (k, b, cs)

/-- Upper bound `2 * W * (Q + 1) ^ K` on the number of crossing keys in `allCrossingKeys W Q K`. -/
theorem allCrossingKeys_length_le (W Q K : Nat) :
    (allCrossingKeys W Q K).length ≤ 2 * W * (Q + 1) ^ K := by
  unfold allCrossingKeys
  simp only [List.length_flatMap, List.map_cons, List.map_nil, List.length_map,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  have hsum : ((List.range W).map fun _ =>
      (boundedLists Q K).length + (boundedLists Q K).length).sum =
      W * (2 * (boundedLists Q K).length) := by
    simp only [List.map_const', List.length_range, List.sum_replicate, Nat.nsmul_eq_mul, ← Nat.two_mul]
  rw [hsum, ← Nat.mul_assoc, Nat.mul_comm W 2]
  exact Nat.mul_le_mul_left _ (boundedLists_length_le Q K)

/-- Completeness of `allCrossingKeys W Q K` for every valid crossing triple `(k, b, cs)`. -/
theorem mem_allCrossingKeys {W Q K k : Nat} {b : Bool} {cs : List Nat}
    (hk : k < W) (hlen : cs.length ≤ K) (hq : ∀ q ∈ cs, q < Q) :
    (k, b, cs) ∈ allCrossingKeys W Q K := by
  unfold allCrossingKeys
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map]
  exact ⟨k, hk, b, by cases b <;> simp only [true_or, or_true], cs, mem_boundedLists hlen hq, rfl⟩

/-- Constructive (`Classical.choice`-free) finite pigeonhole principle on duplicate-free lists. -/
theorem exists_ne_map_eq_of_nodup_lt {α β : Type} [DecidableEq β]
    (keys : List β) :
    ∀ (xs : List α) (f : α → β),
      xs.Nodup → (∀ x ∈ xs, f x ∈ keys) → keys.length < xs.length →
      ∃ x₁ ∈ xs, ∃ x₂ ∈ xs, x₁ ≠ x₂ ∧ f x₁ = f x₂ := by
  induction keys with
  | nil =>
      intro xs f _ hmem hlt
      cases xs with
      | nil => exact absurd hlt (Nat.lt_irrefl 0)
      | cons x _ => exact False.elim (List.not_mem_nil (hmem x List.mem_cons_self))
  | cons y ys ih =>
      intro xs f hnodup hmem hlt
      let xsEq := xs.filter (fun x => decide (f x = y))
      let xsNe := xs.filter (fun x => !decide (f x = y))
      if h2 : 2 ≤ xsEq.length then
        cases hEq : xsEq with
        | nil => rw [hEq] at h2; cases h2
        | cons x₁ tl₁ =>
            cases tl₁ with
            | nil => rw [hEq] at h2; cases Nat.lt_of_succ_lt_succ h2
            | cons x₂ _ =>
                have hnodupEq : xsEq.Nodup := hnodup.filter _
                rw [hEq] at hnodupEq
                have hne : x₁ ≠ x₂ := fun heq =>
                  (List.nodup_cons.mp hnodupEq).1 (heq ▸ List.mem_cons_self)
                have hx₁ := List.mem_filter.mp (by rw [hEq]; exact List.mem_cons_self : x₁ ∈ xsEq)
                have hx₂ := List.mem_filter.mp
                  (by rw [hEq]; exact List.mem_cons_of_mem x₁ List.mem_cons_self : x₂ ∈ xsEq)
                exact ⟨x₁, hx₁.1, x₂, hx₂.1, hne,
                  (of_decide_eq_true hx₁.2).trans (of_decide_eq_true hx₂.2).symm⟩
      else
        have hpart : xsEq.length + xsNe.length = xs.length := by
          suffices ∀ l : List α,
              (l.filter (fun x => decide (f x = y))).length +
                (l.filter (fun x => !decide (f x = y))).length = l.length from this xs
          intro l; induction l with
          | nil => rfl
          | cons a tl ihxs =>
              cases hdec : decide (f a = y) <;>
                simp only [List.filter_cons, hdec, Bool.not_false, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        have hmemNe : ∀ x ∈ xsNe, f x ∈ ys := fun x hx => by
          obtain ⟨hxXs, hneq⟩ := List.mem_filter.mp hx
          have hne : f x ≠ y := fun heq => by simp only [heq, decide_true, Bool.not_true, Bool.false_eq_true] at hneq
          exact (List.mem_cons.mp (hmem x hxXs)).resolve_left hne
        obtain ⟨x₁, hx₁, x₂, hx₂, hne, hfeq⟩ :=
          ih xsNe f (hnodup.filter _) hmemNe (by simp only [List.length_cons] at hlt; omega)
        exact ⟨x₁, (List.mem_filter.mp hx₁).1, x₂, (List.mem_filter.mp hx₂).1, hne, hfeq⟩

/-- Master Crossing-Sequence Diagonal Refutation Lemma. -/
theorem crossing_diagonal_refutation
    (p : Program) (m L₀ W F : Nat)
    (hL₀ : 1 ≤ L₀) (hW : 1 ≤ W)
    (leftPart rightPart : Word → Word) (spacer : Word)
    (hlenL : ∀ a ∈ wordsOfLen m, (leftPart a).length = L₀)
    (hlenS : spacer.length = W)
    (hcard : 2 * W * (p.length + 1) ^ (F / W) < 2 ^ m) :
    ¬∀ a ∈ wordsOfLen m, ∀ b ∈ wordsOfLen m,
      evaluate p (leftPart a ++ spacer ++ rightPart b) F = some (decide (a = b)) := by
  intro hp
  let cutPred (a : Word) (k : Nat) : Bool :=
    decide (((traceBoundaries p F 0 (initial (leftPart a ++ spacer ++ rightPart a))).filter
      (fun e => decide (e.1 = ((L₀ + k : Nat) : Int)))).length ≤ F / W)
  let findCut (a : Word) : Nat := ((List.range W).find? (cutPred a)).getD 0
  let keyFn (a : Word) : Nat × Bool × List Nat :=
    let k := findCut a
    match runSplitFromLeft p (F + 1) F
        (initialLeftLocal (leftPart a ++ spacer.take k))
        ((spacer.drop k ++ rightPart a).map some) with
    | some (sum, _) => (k, sum.haltedLeft, sum.states)
    | none => (0, false, [])
  have hcut_spec : ∀ a ∈ wordsOfLen m,
      findCut a < W ∧
      ((traceBoundaries p F 0 (initial (leftPart a ++ spacer ++ rightPart a))).filter
        (fun e => decide (e.1 = ((L₀ + findCut a : Nat) : Int)))).length ≤ F / W := by
    intro a _
    let x := leftPart a ++ spacer ++ rightPart a
    let boundaries : List Int := (List.range W).map fun k => ((L₀ + k : Nat) : Int)
    have hNodupB : boundaries.Nodup :=
      List.nodup_range.map fun _ _ hij => by have := Int.ofNat.inj hij; omega
    have hsumLe := Nat.le_trans
      (sum_filter_length_le_of_nodup Prod.fst boundaries hNodupB
        (traceBoundaries p F 0 (initial x)))
      (traceBoundaries_length_le p F 0 (initial x))
    have hsumK : ((List.range W).map fun k =>
        ((traceBoundaries p F 0 (initial x)).filter
          (fun e => decide (e.1 = ((L₀ + k : Nat) : Int)))).length).sum ≤ F := by
      simpa only [boundaries, List.map_map, Function.comp_def] using hsumLe
    have hneR : List.range W ≠ [] := List.ne_nil_of_length_pos (List.length_range.symm ▸ hW)
    obtain ⟨k₀, hk₀Mem, hk₀Le⟩ := exists_mem_le_div_of_sum_le (List.range W) _ F hneR hsumK
    rw [List.length_range] at hk₀Le
    cases hFind : (List.range W).find? (cutPred a) with
    | none =>
        have hfalse : cutPred a k₀ = false :=
          Bool.eq_false_iff.mpr (List.find?_eq_none.mp hFind k₀ hk₀Mem)
        exact absurd hk₀Le (of_decide_eq_false hfalse)
    | some k =>
        have hkFind : findCut a = k := by simp only [findCut, hFind, Option.getD_some]
        have hkPred : cutPred a k = true := List.find?_some hFind
        rw [hkFind]
        exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hFind), of_decide_eq_true hkPred⟩
  have hreassoc : ∀ (k : Nat) (a b : Word),
      (leftPart a ++ spacer.take k) ++ (spacer.drop k ++ rightPart b) =
        leftPart a ++ spacer ++ rightPart b := fun k a b => by
    rw [List.append_assoc, ← List.append_assoc (spacer.take k), List.take_append_drop,
      ← List.append_assoc]
  have hsplit : ∀ a ∈ wordsOfLen m,
      ∃ sum cfg,
        (leftPart a ++ spacer.take (findCut a)).length = L₀ + findCut a ∧
        leftPart a ++ spacer.take (findCut a) ≠ [] ∧
        runSplitFromLeft p (F + 1) F
          (initialLeftLocal (leftPart a ++ spacer.take (findCut a)))
          ((spacer.drop (findCut a) ++ rightPart a).map some) = some (sum, cfg) ∧
        keyFn a = (findCut a, sum.haltedLeft, sum.states) ∧
        keyFn a ∈ allCrossingKeys W p.length (F / W) := by
    intro a ha
    obtain ⟨hkW, hkLe⟩ := hcut_spec a ha
    let k := findCut a
    let u := leftPart a ++ spacer.take k
    let v := spacer.drop k ++ rightPart a
    have hmin : min k W = k := Nat.min_eq_left (Nat.le_of_lt hkW)
    have huLen : u.length = L₀ + k := by
      simp only [u, List.length_append, hlenL a ha, List.length_take, hlenS, hmin]
    have huNe : u ≠ [] := List.ne_nil_of_length_pos (by omega)
    have huv : u ++ v = leftPart a ++ spacer ++ rightPart a := hreassoc k a a
    have heval : evaluate p (u ++ v) F = some true := by
      have hpa := hp a ha a ha; rw [decide_eq_true rfl] at hpa; rwa [huv]
    obtain ⟨sum, cfg, hRun, _, hStatesLt, _, hTrace⟩ :=
      initial_split_summary p u v huNe F heval
    have hStatesLen : sum.states.length ≤ F / W := by
      rwa [hTrace, List.length_map, huLen, huv]
    have hkey : keyFn a = (k, sum.haltedLeft, sum.states) := by
      dsimp only [keyFn]; change (match runSplitFromLeft p (F + 1) F (initialLeftLocal u) (v.map some) with
        | some (sum, _) => (k, sum.haltedLeft, sum.states) | none => (0, false, [])) = _
      rw [hRun]
    exact ⟨sum, cfg, huLen, huNe, hRun, hkey, hkey ▸ mem_allCrossingKeys hkW hStatesLen hStatesLt⟩
  have hlen_lt : (allCrossingKeys W p.length (F / W)).length < (wordsOfLen m).length := by
    rw [wordsOfLen_length]
    exact Nat.lt_of_le_of_lt (allCrossingKeys_length_le W p.length (F / W)) hcard
  obtain ⟨a₁, ha₁, a₂, ha₂, hne, hkeyEq⟩ :=
    exists_ne_map_eq_of_nodup_lt (allCrossingKeys W p.length (F / W)) (wordsOfLen m) keyFn
      (wordsOfLen_nodup m) (fun a ha => (hsplit a ha).choose_spec.choose_spec.2.2.2.2) hlen_lt
  obtain ⟨sum₁, cfg₁, _, huNe₁, hRun₁, hk₁, _⟩ := hsplit a₁ ha₁
  obtain ⟨sum₂, cfg₂, _, huNe₂, hRun₂, hk₂, _⟩ := hsplit a₂ ha₂
  have hpair := hk₁.symm.trans (hkeyEq.trans hk₂)
  have hkEq : findCut a₁ = findCut a₂ := congrArg Prod.fst hpair
  have hSideEq : sum₁.haltedLeft = sum₂.haltedLeft := congrArg (fun x => x.2.1) hpair
  have hStatesEq : sum₁.states = sum₂.states := congrArg (fun x => x.2.2) hpair
  let k := findCut a₁
  let u₁ := leftPart a₁ ++ spacer.take k
  let v₁ := spacer.drop k ++ rightPart a₁
  let u₂ := leftPart a₂ ++ spacer.take k
  let v₂ := spacer.drop k ++ rightPart a₂
  have huNe₂' : u₂ ≠ [] := by dsimp only [u₂, k]; rwa [hkEq]
  have hRun₂' : runSplitFromLeft p (F + 1) F (initialLeftLocal u₂) (v₂.map some) = some (sum₂, cfg₂) := by
    dsimp only [u₂, v₂, k]; rwa [hkEq]
  have hev₁ : evaluate p (u₁ ++ v₁) F = some true := by
    have hpa := hp a₁ ha₁ a₁ ha₁; rw [decide_eq_true rfl] at hpa; rwa [hreassoc k a₁ a₁]
  have hev₂ : evaluate p (u₂ ++ v₂) F = some true := by
    have hpa := hp a₂ ha₂ a₂ ha₂; rw [decide_eq_true rfl] at hpa; rwa [hreassoc k a₂ a₂]
  have hStatesTrace :
      ((traceBoundaries p F 0 (initial (u₁ ++ v₁))).filter
        (fun e => decide (e.1 = (u₁.length : Int)))).map Prod.snd =
      ((traceBoundaries p F 0 (initial (u₂ ++ v₂))).filter
        (fun e => decide (e.1 = (u₂.length : Int)))).map Prod.snd := by
    have hT₁ := runSplitFromLeft_states_eq_traceBoundaries p (F + 1) F u₁.length 0
      (initialLeftLocal u₁) (v₁.map some) sum₁ cfg₁ (initialLeftLocal_pos huNe₁) hRun₁
    have hT₂ := runSplitFromLeft_states_eq_traceBoundaries p (F + 1) F u₂.length 0
      (initialLeftLocal u₂) (v₂.map some) sum₂ cfg₂ (initialLeftLocal_pos huNe₂') hRun₂'
    rw [← initial_append_eq_embedLeft huNe₁] at hT₁
    rw [← initial_append_eq_embedLeft huNe₂'] at hT₂
    rw [← hT₁, ← hT₂, hStatesEq]
  rcases crossing_cut_and_paste_min_fuel p huNe₁ huNe₂' F hev₁ hev₂ hStatesTrace
      ⟨sum₁, cfg₁, sum₂, cfg₂, hRun₁, hRun₂', hSideEq⟩ with hBad | hBad
  · rw [hreassoc k a₁ a₂] at hBad
    have hExp := hp a₁ ha₁ a₂ ha₂
    rw [decide_eq_false hne] at hExp
    cases hBad.symm.trans hExp
  · rw [hreassoc k a₂ a₁] at hBad
    have hExp := hp a₂ ha₂ a₁ ha₁
    rw [decide_eq_false hne.symm] at hExp
    cases hBad.symm.trans hExp

/-- Elementary `Nat.log2` upper bound: `n < 2 ^ (Nat.log2 n + 1)` for all `n`. -/
theorem lt_pow2_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [Nat.log2_def]
      split
      · have ih' := ih (n / 2) (by omega)
        rw [Nat.pow_succ] at ih'
        rw [Nat.pow_succ, Nat.pow_succ]; omega
      · simp only [Nat.zero_add, Nat.pow_one]; omega

/-- Elementary `Nat.log2` bound: `x < 2 ^ k → 0 < k → Nat.log2 x < k`. -/
theorem log2_lt_of_lt_pow2 : ∀ {x k : Nat}, 0 < k → x < 2 ^ k → Nat.log2 x < k := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
      intro k hk hlt
      rw [Nat.log2_def]
      split
      · cases k with
        | zero => omega
        | succ k' =>
            have hk' : 0 < k' := by
              cases k' with
              | zero => simp only [Nat.zero_add, Nat.pow_one] at hlt; omega
              | succ _ => exact Nat.succ_pos _
            rw [Nat.pow_succ] at hlt
            have := ih (x / 2) (by omega) hk' (by omega)
            omega
      · exact hk

/-- Polynomial-vs-exponential bound: `20 * m ^ 2 < 2 ^ (m / 2)` for all `m ≥ 30`. -/
theorem twenty_sq_lt_pow2_half : ∀ m : Nat, 30 ≤ m → 20 * m ^ 2 < 2 ^ (m / 2) := by
  suffices hstep : ∀ q : Nat, ∀ r : Fin 2,
      20 * (2 * (q + 15) + r.val) ^ 2 < 2 ^ (q + 15) by
    intro m hm
    let q := m / 2 - 15
    have hdiv : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
    have hq : m / 2 = q + 15 := by clear * - hm; omega
    have hr : m % 2 < 2 := Nat.mod_lt m Nat.two_pos
    have hm_eq : 2 * (q + 15) + (⟨m % 2, hr⟩ : Fin 2).val = m := by dsimp only; rw [← hq]; exact hdiv
    rw [hq, ← hm_eq]
    exact hstep q ⟨m % 2, hr⟩
  intro q
  induction q with
  | zero =>
      intro r
      match r with
      | ⟨0, _⟩ => dsimp only; decide
      | ⟨1, _⟩ => dsimp only; decide
  | succ q ih =>
      intro r
      have ih_r := ih r
      let x := 2 * (q + 15) + r.val
      have hx30 : 30 ≤ x := by omega
      have hx_succ : 2 * (q + 1 + 15) + r.val = x + 2 := by dsimp only [x]; omega
      have hsq : (x + 2) ^ 2 ≤ 2 * x ^ 2 := by
        have h5x : 5 * x ≤ x * x := Nat.mul_le_mul_right x (Nat.le_trans (by decide : 5 ≤ 30) hx30)
        have hexp : (x + 2) * (x + 2) = x * x + 4 * x + 4 := by
          simp only [Nat.add_mul, Nat.mul_add]; omega
        rw [Nat.pow_two, Nat.pow_two, hexp]; omega
      rw [hx_succ]
      calc
        20 * (x + 2) ^ 2 ≤ 20 * (2 * x ^ 2) := Nat.mul_le_mul_left 20 hsq
        _ = 2 * (20 * x ^ 2) := by rw [← Nat.mul_assoc, Nat.mul_comm 20 2, Nat.mul_assoc]
        _ < 2 * 2 ^ (q + 15) := Nat.mul_lt_mul_of_pos_left ih_r Nat.two_pos
        _ = 2 ^ (q + 1 + 15) := by
          rw [show q + 1 + 15 = (q + 15) + 1 by clear * -; omega, Nat.pow_succ 2 (q + 15), Nat.mul_comm]

/-- Master numeric cardinality lemma for crossing arguments. -/
theorem crossing_card_lt_pow2 {m W Q K : Nat} (hm : 30 ≤ m) (hW : W ≤ 10 * m ^ 2)
    (hK : K ≤ m / (2 * (Nat.log2 (Q + 1) + 1))) :
    2 * W * (Q + 1) ^ K < 2 ^ m := by
  let B := Nat.log2 (Q + 1) + 1
  have hPowQ : (Q + 1) ^ K ≤ 2 ^ (B * K) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt (lt_pow2_log2_succ (Q + 1))) K
  have hBK : B * K ≤ m / 2 := by
    have hK' : K ≤ (m / 2) / B := by rwa [Nat.div_div_eq_div_mul]
    have hle := Nat.mul_le_mul_right B hK'
    rw [Nat.mul_comm] at hle
    exact Nat.le_trans hle (Nat.div_mul_le_self (m / 2) B)
  have hPow2 : 2 ^ (B * K) ≤ 2 ^ (m / 2) := Nat.pow_le_pow_right Nat.zero_lt_two hBK
  have h2W : 2 * W < 2 ^ (m / 2) :=
    Nat.lt_of_le_of_lt (by have h := Nat.mul_le_mul_left 2 hW; rwa [← Nat.mul_assoc] at h)
      (twenty_sq_lt_pow2_half m hm)
  calc
    2 * W * (Q + 1) ^ K ≤ 2 * W * 2 ^ (m / 2) :=
      Nat.mul_le_mul_left _ (Nat.le_trans hPowQ hPow2)
    _ < 2 ^ (m / 2) * 2 ^ (m / 2) := Nat.mul_lt_mul_of_pos_right h2W (Nat.pow_pos Nat.zero_lt_two)
    _ = 2 ^ (m / 2 + m / 2) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ m := Nat.pow_le_pow_right Nat.zero_lt_two (by clear * -; omega)

/-- Explicit 1-tape block-equality language. -/
def blockEqWord (xs : Word) : Bool :=
  match parseUnary xs with
  | none => false
  | some (m, rest) =>
      decide (2 * m ≤ rest.length) && decide (rest.take m = rest.drop (rest.length - m))

/-- On structured block-equality inputs `unary m ++ a ++ 0^L ++ b`, `blockEqWord` returns `decide (a = b)`. -/
theorem blockEqWord_echo {m L : Nat} {a b : Word} (ha : a.length = m) (hb : b.length = m) :
    blockEqWord (unary m ++ a ++ List.replicate L false ++ b) = decide (a = b) := by
  have hparse : parseUnary (unary m ++ a ++ List.replicate L false ++ b) =
      some (m, a ++ List.replicate L false ++ b) := by
    rw [List.append_assoc, List.append_assoc, parseUnary_append, ← List.append_assoc]
  unfold blockEqWord
  rw [hparse]
  have hlen : (a ++ List.replicate L false ++ b).length = m + L + m := by
    simp only [List.length_append, List.length_replicate, ha, hb]
  have h2m : decide (2 * m ≤ (a ++ List.replicate L false ++ b).length) = true :=
    decide_eq_true (by omega)
  have htake : (a ++ List.replicate L false ++ b).take m = a := by
    rw [List.append_assoc]; exact List.take_left' ha
  have hdrop : (a ++ List.replicate L false ++ b).drop
      ((a ++ List.replicate L false ++ b).length - m) = b := by
    have hsub : (a ++ List.replicate L false ++ b).length - m =
        (a ++ List.replicate L false).length := by
      simp only [List.length_append, List.length_replicate, ha, hb]; omega
    rw [hsub]; exact List.drop_left
  simp only [h2m, Bool.true_and, htake, hdrop]

/-- Unconditional $\Omega_p(n^2)$ runtime lower bound on `PNP.BinaryMachine` for `blockEqWord`. -/
theorem blockEqWord_quadratic_lower_bound (p : Program) (m : Nat) (hm : 30 ≤ m) :
    ∃ a b : Word, a.length = m ∧ b.length = m ∧
      let x := unary m ++ a ++ List.replicate m false ++ b
      x.length = 4 * m + 1 ∧
      evaluate p x (m * (m / (2 * (Nat.log2 (p.length + 1) + 1)))) ≠ some (blockEqWord x) := by
  let B := Nat.log2 (p.length + 1) + 1
  let F := m * (m / (2 * B))
  have hcard : 2 * m * (p.length + 1) ^ (F / m) < 2 ^ m := by
    apply crossing_card_lt_pow2 hm
    · have h1 := Nat.le_mul_self m; rw [Nat.pow_two]; omega
    · dsimp only [F, B]; rw [Nat.mul_div_cancel_left _ (by omega)]
  have hnot := crossing_diagonal_refutation p m (m + 1 + m) m F (by omega) (by omega)
    (fun a => unary m ++ a) (fun b => b) (List.replicate m false)
    (fun a ha => by simp only [List.length_append, unary_length, (mem_wordsOfLen_iff m a).mp ha])
    (List.length_replicate) hcard
  by_contra hAll
  apply hnot; intro a ha b hb
  have haLen := (mem_wordsOfLen_iff m a).mp ha
  have hbLen := (mem_wordsOfLen_iff m b).mp hb
  by_contra hNe
  refine hAll ⟨a, b, haLen, hbLen, ?_, ?_⟩
  · simp only [List.length_append, unary_length, List.length_replicate, haLen, hbLen]; omega
  · dsimp only [F, B] at hNe ⊢
    rwa [blockEqWord_echo haLen hbLen]

/-- Unconditional refutation of linear-time (`k = 1`) decidability of `blockEqWord` on
`PNP.BinaryMachine`. -/
theorem not_linear_time_blockEqWord :
    ¬∃ (p : Program) (c : Nat),
      ∀ x : Word, evaluate p x (c * (x.length + 1) ^ 1) = some (blockEqWord x) := by
  rintro ⟨p, c, hp⟩
  let B := Nat.log2 (p.length + 1) + 1
  let m := 10 * c * B + 30
  obtain ⟨a, b, _, _, hxLen, hxNe⟩ := blockEqWord_quadratic_lower_bound p m (by omega)
  generalize unary m ++ a ++ List.replicate m false ++ b = x at hxLen hxNe
  have hc5 : 5 * c ≤ m / (2 * B) := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    have hMulEq : 5 * c * (2 * B) = 10 * c * B := by
      rw [Nat.mul_assoc 5 c, Nat.mul_left_comm c 2 B, ← Nat.mul_assoc 5 2, ← Nat.mul_assoc]
    dsimp only [m]; rw [hMulEq]; exact Nat.le_add_right _ 30
  have hFuelLe : c * (x.length + 1) ^ 1 ≤ m * (m / (2 * B)) := by
    calc
      c * (x.length + 1) ^ 1 = c * (4 * m + 2) := by rw [hxLen, Nat.pow_one]
      _ ≤ c * (5 * m) := Nat.mul_le_mul_left c (by omega)
      _ = 5 * c * m := by rw [← Nat.mul_assoc, Nat.mul_comm c 5]
      _ ≤ (m / (2 * B)) * m := Nat.mul_le_mul_right m hc5
      _ = m * (m / (2 * B)) := Nat.mul_comm _ _
  exact hxNe (evaluate_mono_local hFuelLe (hp x))

/-! ## Section 4: Equal-Bit-Length Echo Formula Gadget & `k = 1` Refutation of `satWord` -/

/-- Equal-bit-length literal gadget. -/
def litFormula {m : Nat} (i : Fin m) (bit : Bool) : Formula m :=
  if bit then .conj (.neg .falsum) (.var i) else .neg (.neg (.neg (.var i)))

/-- `litFormula i bit` evaluates to `true` iff `env i == bit`. -/
@[simp] theorem eval_litFormula {m : Nat} (i : Fin m) (bit : Bool) (env : Assignment m) :
    (litFormula i bit).eval env = (env i == bit) := by
  cases bit <;> simp only [litFormula, ↓reduceIte, Bool.false_eq_true, Formula.eval] <;> cases env i <;> rfl

/-- Encoded bit-length of `litFormula i bit` is `10 + i.val`, independent of `bit`. -/
theorem encodeBody_litFormula_length {m : Nat} (i : Fin m) (bit : Bool) :
    (encodeBody (litFormula i bit)).length = 10 + i.val := by
  cases bit <;>
    simp only [litFormula, ↓reduceIte, Bool.false_eq_true, encodeBody, List.length_append,
      List.length_cons, List.length_nil, unary_length] <;> omega

/-- Conjunction asserting `env i = a[i]` for every `i ∈ List.finRange m`. -/
def assignBlock (m : Nat) (a : Word) : Formula m :=
  (List.finRange m).foldr (fun i acc => .conj (litFormula i (a[i.val]?.getD false)) acc) (.neg .falsum)

/-- `assignBlock m a` evaluates to `true` iff `env` agrees with every bit of `a` across `Fin m`. -/
theorem eval_assignBlock_iff (m : Nat) (a : Word) (env : Assignment m) :
    (assignBlock m a).eval env = true ↔ ∀ i : Fin m, env i = a[i.val]?.getD false := by
  unfold assignBlock
  suffices h : ∀ (is : List (Fin m)),
      (is.foldr (fun i acc => Formula.conj (litFormula i (a[i.val]?.getD false)) acc)
        (Formula.neg Formula.falsum)).eval env = true ↔
        ∀ i ∈ is, env i = a[i.val]?.getD false by
    exact ⟨fun henv i => (h (List.finRange m)).mp henv i (List.mem_finRange i),
      fun hi => (h (List.finRange m)).mpr fun i _ => hi i⟩
  intro is
  induction is with
  | nil => exact ⟨fun _ _ h => False.elim (List.not_mem_nil h), fun _ => rfl⟩
  | cons i tl ih =>
      simp only [List.foldr_cons, Formula.eval, Bool.and_eq_true, eval_litFormula, beq_iff_eq, ih,
        List.mem_cons, forall_eq_or_imp]

/-- Canonical bit-length of `encodeBody (assignBlock m a)` (independent of `a`). -/
def assignBlockLen (m : Nat) : Nat :=
  (encodeBody ((List.finRange m).foldr (fun i acc => .conj (litFormula i false) acc) (.neg .falsum))).length

/-- Encoded bit-length of `assignBlock m a` equals `assignBlockLen m`, independent of `a`. -/
theorem encodeBody_assignBlock_length (m : Nat) (a : Word) :
    (encodeBody (assignBlock m a)).length = assignBlockLen m := by
  unfold assignBlockLen assignBlock
  suffices h : ∀ (is : List (Fin m)),
      (encodeBody (is.foldr (fun i acc => .conj (litFormula i (a[i.val]?.getD false)) acc) (.neg .falsum))).length =
      (encodeBody (is.foldr (fun i acc => .conj (litFormula i false) acc) (.neg .falsum))).length from
    h (List.finRange m)
  intro is
  induction is with
  | nil => rfl
  | cons _ _ ih =>
      simp only [List.foldr_cons, encodeBody, List.length_append, List.length_cons, List.length_nil,
        encodeBody_litFormula_length, ih]

/-- Quadratic upper bound `assignBlockLen m ≤ m * (m + 12) + 4`. -/
theorem assignBlockLen_le (m : Nat) : assignBlockLen m ≤ m * (m + 12) + 4 := by
  unfold assignBlockLen
  suffices h : ∀ (is : List (Fin m)),
      (encodeBody (is.foldr (fun i acc => .conj (litFormula i false) acc) (.neg .falsum))).length ≤
        is.length * (m + 12) + 4 by
    have h1 := h (List.finRange m); rwa [List.length_finRange] at h1
  intro is
  induction is with
  | nil => exact Nat.le_add_left 4 _
  | cons i tl ih =>
      simp only [List.foldr_cons, encodeBody, List.length_append, List.length_cons, List.length_nil,
        encodeBody_litFormula_length, List.length_cons, Nat.succ_mul]
      have := i.isLt
      omega

/-- Variable-free spacer tautology of `L` conjuncts (`6 * L + 4` bits, independent of `a, b`). -/
def spacerFormula {m : Nat} : Nat → Formula m
  | 0 => .neg .falsum
  | L + 1 => .conj (.neg .falsum) (spacerFormula L)

/-- `spacerFormula L` is a tautology under every variable assignment. -/
@[simp] theorem eval_spacerFormula {m : Nat} (L : Nat) (env : Assignment m) :
    (spacerFormula L).eval env = true := by
  induction L with
  | zero => rfl
  | succ _ ih => simp only [spacerFormula, Formula.eval, ih, Bool.not_false, Bool.true_and]

/-- Encoded bit-length of `spacerFormula L` is `6 * L + 4`. -/
theorem encodeBody_spacerFormula_length {m : Nat} (L : Nat) :
    (encodeBody (spacerFormula (m := m) L)).length = 6 * L + 4 := by
  induction L with
  | zero => rfl
  | succ _ ih =>
      simp only [spacerFormula, encodeBody, List.length_append, List.length_cons, List.length_nil, ih]
      omega

/-- Equal-bit-length Echo Formula Gadget. -/
def echoFormula (m L : Nat) (a b : Word) : Formula m :=
  .conj (.conj (assignBlock m a) (spacerFormula L)) (assignBlock m b)

/-- Left segment of the encoded echo formula: unary variable count, conjunction header, and `assignBlock m a`. -/
def echoLeftWord (m : Nat) (a : Word) : Word :=
  unary m ++ [true, false, true, false] ++ encodeBody (assignBlock m a)

/-- Middle spacer segment of the encoded echo formula (`spacerFormula L` encoded as bits). -/
def echoSpacerWord (L : Nat) : Word :=
  encodeBody (spacerFormula (m := 0) L)

/-- Right segment of the encoded echo formula: `assignBlock m b` encoded as bits. -/
def echoRightWord (m : Nat) (b : Word) : Word :=
  encodeBody (assignBlock m b)

private theorem encodeBody_spacerFormula_eq {m : Nat} (L : Nat) :
    encodeBody (spacerFormula (m := m) L) = encodeBody (spacerFormula (m := 0) L) := by
  induction L with
  | zero => rfl
  | succ _ ih => simp only [spacerFormula, encodeBody, ih]

/-- Exact concatenation decomposition of `encodeFormula (echoFormula m L a b)` into left, spacer, and right words. -/
theorem encodeFormula_echoFormula (m L : Nat) (a b : Word) :
    encodeFormula (echoFormula m L a b) = echoLeftWord m a ++ echoSpacerWord L ++ echoRightWord m b := by
  simp only [encodeFormula, echoFormula, encodeBody, echoLeftWord, echoSpacerWord, echoRightWord,
    encodeBody_spacerFormula_eq, List.append_assoc]
  rfl

/-- Exact bit-length of `echoLeftWord m a`, independent of `a`. -/
theorem echoLeftWord_length (m : Nat) (a : Word) :
    (echoLeftWord m a).length = m + 5 + assignBlockLen m := by
  simp only [echoLeftWord, List.length_append, unary_length, List.length_cons, List.length_nil,
    encodeBody_assignBlock_length]

/-- Exact bit-length of `echoSpacerWord L`. -/
theorem echoSpacerWord_length (L : Nat) : (echoSpacerWord L).length = 6 * L + 4 :=
  encodeBody_spacerFormula_length (m := 0) L

/-- Exact bit-length of `echoRightWord m b`, independent of `b`. -/
theorem echoRightWord_length (m : Nat) (b : Word) : (echoRightWord m b).length = assignBlockLen m :=
  encodeBody_assignBlock_length m b

/-- Explicit quadratic-plus-linear upper bound on the encoded bit-length of `echoFormula m L a b`. -/
theorem echoFormula_length_le (m L : Nat) (a b : Word) :
    (encodeFormula (echoFormula m L a b)).length ≤ 2 * m ^ 2 + 25 * m + 17 + 6 * L := by
  rw [encodeFormula_echoFormula, List.length_append, List.length_append,
    echoLeftWord_length, echoSpacerWord_length, echoRightWord_length]
  have hA := assignBlockLen_le m
  have hMul : m * (m + 12) = m ^ 2 + 12 * m := by
    rw [Nat.mul_add, Nat.pow_two, Nat.mul_comm m 12]
  omega

/-- On length-`m` blocks `a, b`, `satWord` accepts `encodeFormula (echoFormula m L a b)` iff `a = b`. -/
theorem satWord_echoFormula_eq {m L : Nat} {a b : Word} (ha : a.length = m) (hb : b.length = m) :
    satWord (encodeFormula (echoFormula m L a b)) = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  rw [satWord_encodeFormula_iff]
  constructor
  · rintro ⟨env, henv⟩
    simp only [echoFormula, Formula.eval, Bool.and_eq_true, eval_spacerFormula, and_true] at henv
    have ha' := (eval_assignBlock_iff m a env).mp henv.1
    have hb' := (eval_assignBlock_iff m b env).mp henv.2
    refine decide_eq_true (List.ext_getElem (ha.trans hb.symm) fun i hi₁ hi₂ => ?_)
    let fi : Fin m := ⟨i, ha ▸ hi₁⟩
    have h := (ha' fi).symm.trans (hb' fi)
    simpa only [fi, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂, Option.getD_some] using h
  · intro hdec
    obtain rfl : a = b := of_decide_eq_true hdec
    refine ⟨fun i => a[i.val]?.getD false, ?_⟩
    simp only [echoFormula, Formula.eval, Bool.and_eq_true, eval_spacerFormula, and_true, and_self]
    exact (eval_assignBlock_iff m a _).mpr fun _ => rfl

/-- Unconditional $\Omega_p(N^{3/2})$ runtime lower bound on `PNP.BinaryMachine` for `satWord`. -/
theorem satWord_three_halves_lower_bound (p : Program) (m : Nat) (hm : 30 ≤ m) :
    ∃ a b : Word, a.length = m ∧ b.length = m ∧
      let x := encodeFormula (echoFormula m (m ^ 2) a b)
      x.length ≤ 10 * m ^ 2 ∧
      evaluate p x ((6 * m ^ 2 + 4) * (m / (2 * (Nat.log2 (p.length + 1) + 1)))) ≠ some (satWord x) := by
  let B := Nat.log2 (p.length + 1) + 1
  let W := 6 * m ^ 2 + 4
  let F := W * (m / (2 * B))
  have hmW : 1 ≤ W := by dsimp only [W]; omega
  have hmSq : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
  have hcard : 2 * W * (p.length + 1) ^ (F / W) < 2 ^ m := by
    apply crossing_card_lt_pow2 hm (by dsimp only [W]; omega)
    dsimp only [F]; rw [Nat.mul_div_cancel_left _ hmW]
  have hnot := crossing_diagonal_refutation p m (m + 5 + assignBlockLen m) W F
    (by omega) hmW (echoLeftWord m) (echoRightWord m) (echoSpacerWord (m ^ 2))
    (fun a _ => echoLeftWord_length m a) (echoSpacerWord_length (m ^ 2)) hcard
  by_contra hAll
  apply hnot; intro a ha b hb
  have haLen := (mem_wordsOfLen_iff m a).mp ha
  have hbLen := (mem_wordsOfLen_iff m b).mp hb
  by_contra hNe
  refine hAll ⟨a, b, haLen, hbLen, ?_, ?_⟩
  · have hlen := echoFormula_length_le m (m ^ 2) a b
    have h26 : 26 * m ≤ m ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right m (by omega)
    omega
  · dsimp only [F, W, B] at hNe ⊢
    rwa [satWord_echoFormula_eq haLen hbLen, encodeFormula_echoFormula]

private theorem sq_add_four_le_pow2 : ∀ d : Nat, (d + 4) ^ 2 ≤ 2 ^ (d + 4)
  | 0 => by decide
  | d + 1 => by
      have ih := sq_add_four_le_pow2 d
      have h3 : 3 * (d + 4) ≤ (d + 4) * (d + 4) := Nat.mul_le_mul_right (d + 4) (by omega)
      have hstep : (d + 1 + 4) * (d + 1 + 4) = (d + 4) * (d + 4) + 2 * (d + 4) + 1 := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      rw [Nat.pow_two] at ih ⊢
      rw [hstep, Nat.pow_succ 2 (d + 4)]
      omega

private theorem ten_sq_add_two_lt_32 {a M : Nat} (ha : a ≤ 10 * M) (hM : 1 ≤ M) : a + 2 < 32 * M := by omega
private theorem ten_sq_add_one_le_12 {a M : Nat} (ha : a ≤ 10 * M) (hM : 1 ≤ M) : a + 1 ≤ 12 * M := by omega
private theorem mul_twelve (a b : Nat) : a * (12 * b) = 6 * b * (2 * a) := by
  rw [show (12 : Nat) = 2 * 6 from rfl, Nat.mul_assoc 2 6 b, ← Nat.mul_assoc a 2 (6 * b), Nat.mul_comm a 2, Nat.mul_comm (2 * a) (6 * b)]
private theorem nlogn_lhs (c B k : Nat) : 2 * c * (3 * k) * (2 * B) = 12 * (c * B) * k := by
  rw [Nat.mul_right_comm (2 * c) (3 * k) (2 * B), ← Nat.mul_assoc _ 3 k, Nat.mul_assoc 2 c, Nat.mul_left_comm c 2 B, ← Nat.mul_assoc 2 2, Nat.mul_right_comm (2 * 2) _ 3]

/-- Unconditional refutation of $O(n \log n)$-time decidability of `satWord` on `BinaryMachine`. -/
theorem not_nlogn_time_satWord :
    ¬∃ (p : Program) (c : Nat),
      ∀ x : Word, evaluate p x (c * (x.length + 1) * Nat.log2 (x.length + 2)) = some (satWord x) := by
  rintro ⟨p, c, hp⟩
  let B := Nat.log2 (p.length + 1) + 1
  let k := 16 * (c * B) + 10
  let m := 2 ^ k
  have hm30 : 30 ≤ m := Nat.le_trans (by decide) (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_left 10 _))
  obtain ⟨a, b, _, _, hxLen, hxNe⟩ := satWord_three_halves_lower_bound p m hm30
  generalize encodeFormula (echoFormula m (m ^ 2) a b) = x at hxLen hxNe
  have hmSq : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pow_pos Nat.zero_lt_two)
  have hlog : Nat.log2 (x.length + 2) < 2 * k + 5 := by
    refine log2_lt_of_lt_pow2 (Nat.succ_pos _) ?_
    have h32 : 32 * m ^ 2 = 2 ^ (2 * k + 5) := by
      dsimp only [m]
      rw [← Nat.pow_mul, Nat.mul_comm k 2, show (32 : Nat) = 2 ^ 5 from rfl,
        ← Nat.pow_add, Nat.add_comm 5 (2 * k)]
    exact h32 ▸ ten_sq_add_two_lt_32 hxLen hmSq
  have hkLe : 2 * c * (2 * k + 5) * (2 * B) ≤ m := by
    have hsq : k * k ≤ m := Nat.pow_two k ▸ sq_add_four_le_pow2 (16 * (c * B) + 6)
    have h2k5 : 2 * k + 5 ≤ 3 * k :=
      Nat.succ_mul 2 k ▸ Nat.add_le_add_left (Nat.le_trans (by decide) (Nat.le_add_left 10 _)) (2 * k)
    have hMul1 := Nat.mul_le_mul_right (2 * B) (Nat.mul_le_mul_left (2 * c) h2k5)
    have hCoeff : 12 * (c * B) ≤ k := Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) (Nat.le_add_right _ 10)
    exact Nat.le_trans (nlogn_lhs c B k ▸ hMul1) (Nat.le_trans (Nat.mul_le_mul_right k hCoeff) hsq)
  have hdiv : 2 * c * (2 * k + 5) ≤ m / (2 * B) :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos Nat.zero_lt_two (Nat.succ_pos _))).mpr hkLe
  have hFuelLe : c * (x.length + 1) * Nat.log2 (x.length + 2) ≤
      (6 * m ^ 2 + 4) * (m / (2 * B)) := by
    have hx1 := ten_sq_add_one_le_12 hxLen hmSq
    have hl1 : Nat.log2 (x.length + 2) ≤ 2 * k + 5 := Nat.le_of_lt hlog
    calc
      c * (x.length + 1) * Nat.log2 (x.length + 2)
          ≤ c * (12 * m ^ 2) * (2 * k + 5) := Nat.mul_le_mul (Nat.mul_le_mul_left c hx1) hl1
      _ = (6 * m ^ 2) * (2 * c * (2 * k + 5)) := by rw [mul_twelve, Nat.mul_assoc]
      _ ≤ (6 * m ^ 2 + 4) * (m / (2 * B)) := Nat.mul_le_mul (Nat.le_add_right _ 4) hdiv
  exact hxNe (evaluate_mono_local hFuelLe (hp x))

/-- Unconditional refutation of linear-time (`k = 1`) decidability of `satWord` on
`PNP.BinaryMachine`. -/
theorem not_linear_time_satWord :
    ¬∃ (p : Program) (c : Nat),
      ∀ x : Word, evaluate p x (c * (x.length + 1) ^ 1) = some (satWord x) := by
  rintro ⟨p, c, hp⟩
  let B := Nat.log2 (p.length + 1) + 1
  let m := 4 * c * B + 30
  obtain ⟨a, b, _, _, hxLen, hxNe⟩ := satWord_three_halves_lower_bound p m (Nat.le_add_left 30 _)
  generalize encodeFormula (echoFormula m (m ^ 2) a b) = x at hxLen hxNe
  have hmSq : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.le_trans (by decide : 1 ≤ 30) (Nat.le_add_left 30 _))
  have hc2 : 2 * c ≤ m / (2 * B) := by
    refine (Nat.le_div_iff_mul_le (Nat.mul_pos Nat.zero_lt_two (Nat.succ_pos _))).mpr ?_
    have heq : 2 * c * (2 * B) = 4 * c * B := by
      rw [Nat.mul_assoc 2 c, Nat.mul_left_comm c 2 B, ← Nat.mul_assoc 2 2, ← Nat.mul_assoc]
    dsimp only [m]; rw [heq]; exact Nat.le_add_right _ 30
  have hFuelLe : c * (x.length + 1) ^ 1 ≤ (6 * m ^ 2 + 4) * (m / (2 * B)) := by
    have hx1 := ten_sq_add_one_le_12 hxLen hmSq
    calc
      c * (x.length + 1) ^ 1 = c * (x.length + 1) := by rw [Nat.pow_one]
      _ ≤ c * (12 * m ^ 2) := Nat.mul_le_mul_left c hx1
      _ = (6 * m ^ 2) * (2 * c) := mul_twelve c (m ^ 2)
      _ ≤ (6 * m ^ 2 + 4) * (m / (2 * B)) := Nat.mul_le_mul (Nat.le_add_right _ 4) hc2
  exact hxNe (evaluate_mono_local hFuelLe (hp x))

end PNP.BinaryCrossingLowerBound
