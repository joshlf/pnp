/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ConsFreeHigherOrderSoundness

/-!
# Second-Order `CONS`-Free Programs Decide All of `EXPTIME`

This module proves the completeness direction of Neil D. Jones (*J. Funct. Programming*
11(1):55–94, January 2001, `doi:10.1017/S0956796800003889`), Theorem 6: every deterministic
exponential-time language (`InBM_EXPTIME L`, decided by a binary-tape Turing machine within
`c * 2 ^ (c * (|x| + 2) ^ k)` steps) is decided by a second-order `CONS`-free program
(`InConsFreeSO L`). Combined with `consFreeSO_implies_inBM_EXPTIME`, this establishes the exact
characterization **`InConsFreeSO L ↔ InBM_EXPTIME L`** (`CF₂ = EXPTIME`).

## Architecture

1. **Clock Envelope, Abstract Machine Execution, and Base-`n` Counters (`Section 1`):**
   Embeds `c * 2 ^ (c * (n + 2) ^ k)` inside `Tmax = 2 ^ (n ^ D) - 1` for `2 ≤ n` (`D := c + 2 * k + 4`),
   proves fuel monotonicity for `BinaryMachine.evaluate`, recalls the abstract `AbsCfg` transition
   relation matching `BinaryMachine.boundedRun`, and develops base-`n` suffix index vectors
   `ValidCtr w D ds` with predecessor operation `decCtrDig` over `[0, n ^ D - 1]`.
2. **Higher-Order Bit-Vector Combinators & Existential-Fuel Lemmas (`Section 2`):**
   Represents `n ^ D`-bit natural numbers `t < 2 ^ (n ^ D)` as order-1 `CF2` predicates
   `expNat D := ⟨List.replicate D .word, .bool⟩` (`t` applied to `ValidCtr` digit vectors).
   Provides clean `∃ fuel` closure combinators for conditionals, function calls, closure
   application, Boolean equality/XOR, binary state selection, and symbol selection.
3. **Second-Order Arithmetic & Initial-Tape Primitives (`Section 3`):**
   Constructs `sim2Sig Q D` and verifies the non-simulation helpers `sameLen2`, `lastNE2`,
   `prevSuf2`, `allLowerEq`, `expEq`, `expIsZero`, closure increment/decrement `incLam`/`decLam`,
   and initial-tape scanner `readInitSym` via `ExpNatRep`.
4. **Full `EXPTIME` Simulation (`Section 4`, appended next):**
   Constructs `posSign2`, `tapeCell2`, `posBit2`, `stateBit2`, and `sim2Prog`, proving exact
   step-by-step correspondence with `absRun` and deriving `inBM_EXPTIME_implies_consFreeSO` and
   `consFreeSO_iff_inBM_EXPTIME`.
-/

namespace PNP.ConsFreePrograms

open PNP.OracleCircuit
open PNP.BinaryMachine
open PNP.ClockedAlternationCore

/-! ## Section 1: Clock Envelope, Abstract Machine Execution, and Base-`n` Counters -/

private theorem binaryMachine_evaluate_mono_fuel {p : BinaryMachine.Program} {x : Word}
    {t₁ t₂ : Nat} {b : Bool} (hle : t₁ ≤ t₂)
    (h : BinaryMachine.evaluate p x t₁ = some b) :
    BinaryMachine.evaluate p x t₂ = some b := by
  rw [← bmEvaluate_eq_evaluate] at h ⊢
  exact bmEvaluate_mono_fuel hle h

private theorem pow_deg_bound {n ct kt : Nat} (hn : 2 ≤ n) :
    ct * (n + 2) ^ kt + 2 < n ^ (ct + 2 * kt + 3) := by
  have h2 : n + 2 ≤ n ^ 2 := by nlinarith
  have hkt : (n + 2) ^ kt ≤ n ^ (2 * kt) :=
    calc (n + 2) ^ kt ≤ (n ^ 2) ^ kt := Nat.pow_le_pow_left h2 kt
      _ = n ^ (2 * kt) := by rw [← Nat.pow_mul]
  have hct : ct + 1 ≤ n ^ ct := by
    induction ct with
    | zero => simp
    | succ k ih =>
        rw [Nat.pow_succ]
        have : 1 ≤ n ^ k := Nat.one_le_pow _ _ (by omega)
        nlinarith
  have hmul : ct * (n + 2) ^ kt ≤ n ^ (ct + 2 * kt) :=
    calc ct * (n + 2) ^ kt ≤ n ^ ct * n ^ (2 * kt) := Nat.mul_le_mul (by omega) hkt
      _ = n ^ (ct + 2 * kt) := (Nat.pow_add _ _ _).symm
  have hp : 1 ≤ n ^ (ct + 2 * kt) := Nat.one_le_pow _ _ (by omega)
  have h8 : n ^ (ct + 2 * kt + 3) = n ^ (ct + 2 * kt) * n ^ 3 := Nat.pow_add _ _ _
  have hn3 : 8 ≤ n ^ 3 :=
    calc 8 = 2 ^ 3 := by decide
      _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
  nlinarith

private theorem exp_clock_bound {n c k : Nat} (hn : 2 ≤ n) :
    c * 2 ^ (c * (n + 2) ^ k) ≤ 2 ^ (n ^ (c + 2 * k + 4)) - 1 := by
  have hc_lt : c < 2 ^ c := Nat.lt_two_pow_self
  have hmul : c * 2 ^ (c * (n + 2) ^ k) ≤ 2 ^ (c + c * (n + 2) ^ k) := by
    calc c * 2 ^ (c * (n + 2) ^ k)
        ≤ 2 ^ c * 2 ^ (c * (n + 2) ^ k) := Nat.mul_le_mul_right _ (Nat.le_of_lt hc_lt)
      _ = 2 ^ (c + c * (n + 2) ^ k) := (Nat.pow_add _ _ _).symm
  have hpow1 : c + 1 ≤ n ^ (c + 1) := by
    have : c + 1 < 2 ^ (c + 1) := Nat.lt_two_pow_self
    have h2n : 2 ^ (c + 1) ≤ n ^ (c + 1) := Nat.pow_le_pow_left hn (c + 1)
    omega
  have hdeg3 : c * (n + 2) ^ k + 2 < n ^ (c + 2 * k + 3) := pow_deg_bound hn
  have h1le : n ^ (c + 1) ≤ n ^ (c + 2 * k + 3) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsum : c + c * (n + 2) ^ k < 2 * n ^ (c + 2 * k + 3) := by omega
  have h2mul : 2 * n ^ (c + 2 * k + 3) ≤ n ^ (c + 2 * k + 4) :=
    calc 2 * n ^ (c + 2 * k + 3)
        ≤ n * n ^ (c + 2 * k + 3) := Nat.mul_le_mul_right _ hn
      _ = n ^ (c + 2 * k + 3) * n := Nat.mul_comm _ _
      _ = n ^ (c + 2 * k + 4) := (Nat.pow_succ _ _).symm
  have hexp_lt : c + c * (n + 2) ^ k < n ^ (c + 2 * k + 4) := lt_of_lt_of_le hsum h2mul
  have h2lt : 2 ^ (c + c * (n + 2) ^ k) < 2 ^ (n ^ (c + 2 * k + 4)) :=
    Nat.pow_lt_pow_right (by omega) hexp_lt
  omega

private structure AbsCfg2 where
  state : Nat
  pos : Int
  tape : Int → BinaryMachine.Symbol

private def absInit2 (w : Word) : AbsCfg2 where
  state := 0
  pos := 0
  tape := fun i => if 0 ≤ i ∧ i < (w.length : Int) then some (w.getD i.toNat false) else none

private def absAction?2 (p : BinaryMachine.Program) (q : Nat) (a : BinaryMachine.Symbol) :
    Option (Nat × Nat) :=
  (BinaryMachine.lookup p q a).bind fun ins =>
    if ins.1 < p.length ∧ 1 ≤ ins.2 ∧ ins.2 ≤ 5 then some ins else none

private def absStep2 (p : BinaryMachine.Program) (a : AbsCfg2) : AbsCfg2 :=
  match BinaryMachine.lookup p a.state (a.tape a.pos) with
  | none => a
  | some ins =>
      if ins.1 < p.length then
        if ins.2 = 1 then ⟨ins.1, a.pos - 1, a.tape⟩
        else if ins.2 = 2 then ⟨ins.1, a.pos + 1, a.tape⟩
        else if ins.2 = 3 then ⟨ins.1, a.pos, fun i => if i = a.pos then none else a.tape i⟩
        else if ins.2 = 4 then ⟨ins.1, a.pos, fun i => if i = a.pos then some false else a.tape i⟩
        else if ins.2 = 5 then ⟨ins.1, a.pos, fun i => if i = a.pos then some true else a.tape i⟩
        else a
      else a

private def absRun2 (p : BinaryMachine.Program) (t : Nat) (w : Word) : AbsCfg2 :=
  Nat.rec (absInit2 w) (fun _ a => absStep2 p a) t

private theorem absRun2_pos_bound (p : BinaryMachine.Program) (w : Word) :
    ∀ t, Int.natAbs (absRun2 p t w).pos ≤ t
  | 0 => by simp [absRun2, absInit2]
  | t + 1 => by
      have ih := absRun2_pos_bound p w t
      change Int.natAbs (absStep2 p (absRun2 p t w)).pos ≤ t + 1
      dsimp only [absStep2]
      cases BinaryMachine.lookup p (absRun2 p t w).state ((absRun2 p t w).tape (absRun2 p t w).pos) with
      | none => exact Nat.le_succ_of_le ih
      | some ins =>
          have hsub : ∀ x : Int, Int.natAbs (x - 1) ≤ Int.natAbs x + 1 := by
            intro x; cases x <;> simp; all_goals omega
          have hadd : ∀ x : Int, Int.natAbs (x + 1) ≤ Int.natAbs x + 1 := by
            intro x; cases x <;> simp; all_goals omega
          dsimp only
          split_ifs
          · exact le_trans (hsub _) (Nat.succ_le_succ ih)
          · exact le_trans (hadd _) (Nat.succ_le_succ ih)
          all_goals exact Nat.le_succ_of_le ih

private theorem absRun2_state_lt (p : BinaryMachine.Program) (hp : 0 < p.length) (w : Word) :
    ∀ t, (absRun2 p t w).state < p.length
  | 0 => hp
  | t + 1 => by
      have ih := absRun2_state_lt p hp w t
      change (absStep2 p (absRun2 p t w)).state < p.length
      dsimp only [absStep2]
      cases BinaryMachine.lookup p (absRun2 p t w).state ((absRun2 p t w).tape (absRun2 p t w).pos) with
      | none => exact ih
      | some ins =>
          dsimp only
          split_ifs with hlt <;> [exact hlt; exact hlt; exact hlt; exact hlt; exact hlt; exact ih; exact ih]

private def AbsMatch2 (c : BinaryMachine.Config) (a : AbsCfg2) : Prop :=
  c.1 = a.state ∧
  c.2.2.1 = a.tape a.pos ∧
  (∀ k : Nat, c.2.1.getD k none = a.tape (a.pos - (k + 1 : Int))) ∧
  (∀ k : Nat, c.2.2.2.getD k none = a.tape (a.pos + (k + 1 : Int)))

private theorem absMatch2_init (w : Word) : AbsMatch2 (BinaryMachine.initial w) (absInit2 w) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · cases w with
    | nil => simp [BinaryMachine.initial, absInit2]
    | cons b tl => simp [BinaryMachine.initial, absInit2]
  · intro k; simp [BinaryMachine.initial, absInit2]; omega
  · intro k
    simp only [BinaryMachine.initial, absInit2, List.getD, List.getElem?_tail, List.getElem?_map]
    cases h : w[k + 1]? with
    | none =>
        have hk : w.length ≤ k + 1 := List.getElem?_eq_none_iff.mp h
        split_ifs <;> [omega; rfl]
    | some b =>
        have hk : k + 1 < w.length := (List.getElem?_eq_some_iff.mp h).1
        split_ifs <;> [simp [h]; omega]

private theorem absMatch2_left {t : BinaryMachine.TapeData} {pos : Int}
    {tp : Int → BinaryMachine.Symbol} (hh : t.2.1 = tp pos)
    (hl : ∀ k : Nat, t.1.getD k none = tp (pos - (k + 1 : Int)))
    (hr : ∀ k : Nat, t.2.2.getD k none = tp (pos + (k + 1 : Int))) :
    (BinaryMachine.left t).2.1 = tp (pos - 1) ∧
    (∀ k : Nat, (BinaryMachine.left t).1.getD k none = tp (pos - 1 - (k + 1 : Int))) ∧
    (∀ k : Nat, (BinaryMachine.left t).2.2.getD k none = tp (pos - 1 + (k + 1 : Int))) := by
  obtain ⟨l, a, r⟩ := t
  dsimp only at hh hl hr
  cases l with
  | nil =>
      refine ⟨by simpa [BinaryMachine.left] using hl 0, fun k => ?_, fun k => ?_⟩
      · have h := hl (k + 1)
        simp only [BinaryMachine.left, List.getD, List.getElem?_nil] at h ⊢
        exact h.trans (congrArg tp (by push_cast; omega))
      · cases k with
        | zero => simp [BinaryMachine.left, hh]
        | succ k' =>
            have h := hr k'
            simp only [BinaryMachine.left, List.getD, List.getElem?_cons_succ] at h ⊢
            exact h.trans (congrArg tp (by push_cast; omega))
  | cons b l' =>
      refine ⟨by simpa [BinaryMachine.left] using hl 0, fun k => ?_, fun k => ?_⟩
      · have h := hl (k + 1)
        simp only [BinaryMachine.left, List.getD, List.getElem?_cons_succ] at h ⊢
        exact h.trans (congrArg tp (by push_cast; omega))
      · cases k with
        | zero => simp [BinaryMachine.left, hh]
        | succ k' =>
            have h := hr k'
            simp only [BinaryMachine.left, List.getD, List.getElem?_cons_succ] at h ⊢
            exact h.trans (congrArg tp (by push_cast; omega))

private theorem absMatch2_right {t : BinaryMachine.TapeData} {pos : Int}
    {tp : Int → BinaryMachine.Symbol} (hh : t.2.1 = tp pos)
    (hl : ∀ k : Nat, t.1.getD k none = tp (pos - (k + 1 : Int)))
    (hr : ∀ k : Nat, t.2.2.getD k none = tp (pos + (k + 1 : Int))) :
    (BinaryMachine.right t).2.1 = tp (pos + 1) ∧
    (∀ k : Nat, (BinaryMachine.right t).1.getD k none = tp (pos + 1 - (k + 1 : Int))) ∧
    (∀ k : Nat, (BinaryMachine.right t).2.2.getD k none = tp (pos + 1 + (k + 1 : Int))) := by
  obtain ⟨l, a, r⟩ := t
  dsimp only at hh hl hr
  cases r with
  | nil =>
      refine ⟨by simpa [BinaryMachine.right] using hr 0, fun k => ?_, fun k => ?_⟩
      · cases k with
        | zero => simp [BinaryMachine.right, hh]
        | succ k' =>
            have h := hl k'
            simp only [BinaryMachine.right, List.getD, List.getElem?_cons_succ] at h ⊢
            exact h.trans (congrArg tp (by push_cast; omega))
      · have h := hr (k + 1)
        simp only [BinaryMachine.right, List.getD, List.getElem?_nil] at h ⊢
        exact h.trans (congrArg tp (by push_cast; omega))
  | cons b r' =>
      refine ⟨by simpa [BinaryMachine.right] using hr 0, fun k => ?_, fun k => ?_⟩
      · cases k with
        | zero => simp [BinaryMachine.right, hh]
        | succ k' =>
            have h := hl k'
            simp only [BinaryMachine.right, List.getD, List.getElem?_cons_succ] at h ⊢
            exact h.trans (congrArg tp (by push_cast; omega))
      · have h := hr (k + 1)
        simp only [BinaryMachine.right, List.getD, List.getElem?_cons_succ] at h ⊢
        exact h.trans (congrArg tp (by push_cast; omega))

private theorem absMatch2_step (p : BinaryMachine.Program) {c : BinaryMachine.Config}
    {a : AbsCfg2} (hm : AbsMatch2 c a) :
    AbsMatch2 (BinaryMachine.tick p (c, 0)).1 (absStep2 p a) := by
  rcases c with ⟨st, l, hd, r⟩
  rcases hm with ⟨hs, hh, hl, hr⟩
  dsimp only at hs hh hl hr
  dsimp only [BinaryMachine.tick, absStep2, BinaryMachine.step]
  rw [hs, hh]
  cases hlu : BinaryMachine.lookup p a.state (a.tape a.pos) with
  | none => exact ⟨rfl, rfl, hl, hr⟩
  | some ins =>
      dsimp only [Option.bind_some]
      split_ifs with hlt h1 h2 h3 h4 h5
      · simp only [BinaryMachine.action, h1, ↓reduceIte]
        have ⟨hh', hl', hr'⟩ := absMatch2_left (t := (l, a.tape a.pos, r)) rfl hl hr
        exact ⟨rfl, hh', hl', hr'⟩
      · simp only [BinaryMachine.action, h2, ↓reduceIte]
        have ⟨hh', hl', hr'⟩ := absMatch2_right (t := (l, a.tape a.pos, r)) rfl hl hr
        exact ⟨rfl, hh', hl', hr'⟩
      · simp only [BinaryMachine.action, h3, ↓reduceIte]
        refine ⟨rfl, by simp [BinaryMachine.write], fun k => ?_, fun k => ?_⟩
        · have hne : a.pos - (k + 1 : Int) ≠ a.pos := by omega
          rw [BinaryMachine.write]; dsimp only
          simp [hne]; exact hl k
        · have hne : a.pos + (k + 1 : Int) ≠ a.pos := by omega
          rw [BinaryMachine.write]; dsimp only
          simp [hne]; exact hr k
      · simp only [BinaryMachine.action, h4, ↓reduceIte]
        refine ⟨rfl, by simp [BinaryMachine.write], fun k => ?_, fun k => ?_⟩
        · have hne : a.pos - (k + 1 : Int) ≠ a.pos := by omega
          rw [BinaryMachine.write]; dsimp only
          simp [hne]; exact hl k
        · have hne : a.pos + (k + 1 : Int) ≠ a.pos := by omega
          rw [BinaryMachine.write]; dsimp only
          simp [hne]; exact hr k
      · simp only [BinaryMachine.action, h5, ↓reduceIte]
        refine ⟨rfl, by simp [BinaryMachine.write], fun k => ?_, fun k => ?_⟩
        · have hne : a.pos - (k + 1 : Int) ≠ a.pos := by omega
          rw [BinaryMachine.write]; dsimp only
          simp [hne]; exact hl k
        · have hne : a.pos + (k + 1 : Int) ≠ a.pos := by omega
          rw [BinaryMachine.write]; dsimp only
          simp [hne]; exact hr k
      · simp only [BinaryMachine.action, h1, h2, h3, h4, h5, ↓reduceIte, Option.map_none]
        exact ⟨rfl, rfl, hl, hr⟩
      · exact ⟨rfl, rfl, hl, hr⟩

private theorem absRun2_match (p : BinaryMachine.Program) (w : Word) :
    ∀ t, AbsMatch2 (BinaryMachine.boundedRun p t (BinaryMachine.initial w)).1 (absRun2 p t w)
  | 0 => absMatch2_init w
  | t + 1 => by
      have ih := absRun2_match p w t
      rw [BinaryMachine.boundedRun_succ]
      have htick : (BinaryMachine.tick p (BinaryMachine.boundedRun p t (BinaryMachine.initial w))).1 =
          (BinaryMachine.tick p ((BinaryMachine.boundedRun p t (BinaryMachine.initial w)).1, 0)).1 := by
        dsimp only [BinaryMachine.tick]
        cases BinaryMachine.step p (BinaryMachine.boundedRun p t (BinaryMachine.initial w)).1 <;> rfl
      rw [htick]
      exact absMatch2_step p ih

private def absHaltOutput2 (p : BinaryMachine.Program) (a : AbsCfg2) : Option Bool :=
  (BinaryMachine.lookup p a.state (a.tape a.pos)).bind fun ins =>
    if ins.2 = 0 then a.tape a.pos else none

private theorem absHaltOutput2_eq (p : BinaryMachine.Program) (w : Word) (t : Nat) :
    BinaryMachine.evaluate p w t = absHaltOutput2 p (absRun2 p t w) := by
  rcases absRun2_match p w t with ⟨hs, hh, _, _⟩
  dsimp only [BinaryMachine.evaluate, BinaryMachine.haltOutput, absHaltOutput2]
  rw [hs, hh]

private def evalDig2 (w u : Word) : Nat := w.length - u.length

private def ValidDig2 (w u : Word) : Prop := ∃ d < w.length, u = w.drop d

private theorem validDig2_eq_of_length_eq {w u v : Word} (hu : ValidDig2 w u) (hv : ValidDig2 w v)
    (hlen : u.length = v.length) : u = v := by
  rcases hu with ⟨du, hdu, rfl⟩
  rcases hv with ⟨dv, hdv, rfl⟩
  simp only [List.length_drop] at hlen
  have : du = dv := by omega
  subst this
  rfl

private theorem evalDig2_eq_zero_iff {w u : Word} (hu : ValidDig2 w u) :
    u.length = w.length ↔ evalDig2 w u = 0 := by
  rcases hu with ⟨d, hd, rfl⟩
  simp only [evalDig2, List.length_drop]
  omega

private def evalCtr2 (w : Word) : (D : Nat) → (Fin D → Word) → Nat
  | 0, _ => 0
  | D + 1, ds => evalDig2 w (ds 0) + w.length * evalCtr2 w D (fun k => ds k.succ)

private def ValidCtr2 (w : Word) (D : Nat) (ds : Fin D → Word) : Prop :=
  ∀ k : Fin D, ValidDig2 w (ds k)

private theorem evalCtr2_lt_pow (w : Word) :
    ∀ (D : Nat) (ds : Fin D → Word), ValidCtr2 w D ds → evalCtr2 w D ds < w.length ^ D
  | 0, _, _ => by simp [evalCtr2]
  | D + 1, ds, hds => by
      have ih := evalCtr2_lt_pow w D (fun k => ds k.succ) (fun k => hds k.succ)
      rcases hds 0 with ⟨d, hd, h0⟩
      have hd_eq : evalDig2 w (ds 0) = d := by
        dsimp only [evalDig2]; rw [h0, List.length_drop]; omega
      dsimp only [evalCtr2]
      rw [hd_eq, Nat.pow_succ, Nat.mul_comm (w.length ^ D)]
      nlinarith

private theorem validCtr2_max {w : Word} (hn : 2 ≤ w.length) (D : Nat) :
    ValidCtr2 w D (fun _ => w.drop (w.length - 1)) := fun _ => ⟨w.length - 1, by omega, rfl⟩

private theorem evalCtr2_max (w : Word) (hn : 2 ≤ w.length) :
    ∀ D : Nat, evalCtr2 w D (fun _ => w.drop (w.length - 1)) = w.length ^ D - 1
  | 0 => by simp [evalCtr2]
  | D + 1 => by
      have ih := evalCtr2_max w hn D
      dsimp only [evalCtr2]
      rw [ih]
      have hd : evalDig2 w (w.drop (w.length - 1)) = w.length - 1 := by
        dsimp only [evalDig2]; rw [List.length_drop]; omega
      rw [hd, Nat.pow_succ, Nat.mul_comm (w.length ^ D)]
      have hp : 1 ≤ w.length ^ D := Nat.one_le_pow _ _ (by omega)
      have hsub : w.length * (w.length ^ D - 1) = w.length * w.length ^ D - w.length := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hmul_le : w.length ≤ w.length * w.length ^ D := Nat.le_mul_of_pos_right _ hp
      omega

private theorem validCtr2_eq_zero_iff {w : Word} {D : Nat} {ds : Fin D → Word}
    (hds : ValidCtr2 w D ds) :
    (∀ k : Fin D, (ds k).length = w.length) ↔ evalCtr2 w D ds = 0 := by
  induction D with
  | zero => simp [evalCtr2]
  | succ D ih =>
      have ih' := ih (fun k => hds k.succ)
      constructor
      · intro h
        have h0 := (evalDig2_eq_zero_iff (hds 0)).mp (h 0)
        have h1 := ih'.mp (fun k => h k.succ)
        simp [evalCtr2, h0, h1]
      · intro h k
        dsimp only [evalCtr2] at h
        have h0 : evalDig2 w (ds 0) = 0 := by omega
        have h1 : evalCtr2 w D (fun k => ds k.succ) = 0 := by
          by_contra hc
          have hwpos : 1 ≤ w.length := by
            rcases hds 0 with ⟨d, hd, _⟩; omega
          have : 0 < w.length * evalCtr2 w D (fun k => ds k.succ) :=
            Nat.mul_pos hwpos (Nat.pos_of_ne_zero hc)
          omega
        refine Fin.cases ?_ ?_ k
        · exact (evalDig2_eq_zero_iff (hds 0)).mpr h0
        · exact ih'.mpr h1

private def decCtrDig2 (w : Word) (D : Nat) (ds : Fin D → Word) (k : Fin D) : Word :=
  if ∀ j : Nat, (hj : j < k.1) → (ds ⟨j, lt_trans hj k.2⟩).length = w.length then
    if (ds k).length = w.length then w.drop (w.length - 1)
    else w.drop (evalDig2 w (ds k) - 1)
  else ds k

private theorem validCtr2_decCtrDig2 {w : Word} (hn : 2 ≤ w.length) {D : Nat} {ds : Fin D → Word}
    (hds : ValidCtr2 w D ds) : ValidCtr2 w D (decCtrDig2 w D ds) := by
  intro k
  dsimp only [decCtrDig2]
  split_ifs
  · exact ⟨w.length - 1, by omega, rfl⟩
  · rcases hds k with ⟨d, hd, hdk⟩
    refine ⟨d - 1, by omega, ?_⟩
    dsimp only [evalDig2]
    rw [hdk, List.length_drop]
    have : w.length - (w.length - d) - 1 = d - 1 := by omega
    rw [this]
  · exact hds k

private theorem evalCtr2_decCtrDig2 (w : Word) (hn : 2 ≤ w.length) :
    ∀ {D : Nat} {ds : Fin D → Word}, ValidCtr2 w D ds → 0 < evalCtr2 w D ds →
      evalCtr2 w D (decCtrDig2 w D ds) = evalCtr2 w D ds - 1
  | 0, _, _, hpos => by simp [evalCtr2] at hpos
  | D + 1, ds, hds, hpos => by
      have ih := @evalCtr2_decCtrDig2 w hn D (fun k => ds k.succ) (fun k => hds k.succ)
      rcases hds 0 with ⟨d0, hd0, h0eq⟩
      have hd0_val : evalDig2 w (ds 0) = d0 := by
        dsimp only [evalDig2]; rw [h0eq, List.length_drop]; omega
      dsimp only [evalCtr2] at hpos ⊢
      rw [hd0_val] at hpos
      by_cases hz : d0 = 0
      · subst hz
        have hlen0 : (ds 0).length = w.length := by rw [h0eq]; simp
        have hdec0 : evalDig2 w (decCtrDig2 w (D + 1) ds 0) = w.length - 1 := by
          have hdec_eq : decCtrDig2 w (D + 1) ds 0 = w.drop (w.length - 1) := by
            simp [decCtrDig2, hlen0]
          dsimp only [evalDig2]
          rw [hdec_eq, List.length_drop]; omega
        have hsucc : (fun k : Fin D => decCtrDig2 w (D + 1) ds k.succ) =
            decCtrDig2 w D (fun k => ds k.succ) := by
          funext k
          dsimp only [decCtrDig2]
          have heq : (∀ j (hj : j < k.succ.1),
              (ds ⟨j, lt_trans hj k.succ.2⟩).length = w.length) ↔
              (∀ j (hj : j < k.1),
                (ds (Fin.succ ⟨j, lt_trans hj k.2⟩)).length = w.length) := by
            constructor
            · intro h j hj; exact h (j + 1) (by simp; omega)
            · intro h j hj
              cases j with
              | zero => exact hlen0
              | succ j' => exact h j' (by simp at hj; omega)
          simp only [heq]
        have hrest : 0 < evalCtr2 w D (fun k => ds k.succ) := by
          by_contra hc
          have : evalCtr2 w D (fun k => ds k.succ) = 0 := by omega
          rw [this] at hpos; simp at hpos
        rw [hdec0, hsucc, ih hrest]
        have hm := Nat.mul_sub_left_distrib w.length (evalCtr2 w D (fun k => ds k.succ)) 1
        rw [Nat.mul_one] at hm
        have hwle : w.length ≤ w.length * evalCtr2 w D (fun k => ds k.succ) :=
          Nat.le_mul_of_pos_right _ hrest
        omega
      · have hne0 : (ds 0).length ≠ w.length := by
          rw [h0eq, List.length_drop]; omega
        have hdec0 : evalDig2 w (decCtrDig2 w (D + 1) ds 0) = d0 - 1 := by
          have hlen_ds : (ds 0).length = w.length - d0 := by rw [h0eq, List.length_drop]
          have hdec_eq : decCtrDig2 w (D + 1) ds 0 = w.drop (evalDig2 w (ds 0) - 1) := by
            simp [decCtrDig2, hne0]
          dsimp only [evalDig2] at hdec_eq ⊢
          rw [hdec_eq, hlen_ds, List.length_drop]; omega
        have hsucc : (fun k : Fin D => decCtrDig2 w (D + 1) ds k.succ) = fun k => ds k.succ := by
          funext k
          dsimp only [decCtrDig2]
          by_cases hc : ∀ j (hj : j < k.succ.1),
              (ds ⟨j, lt_trans hj k.succ.2⟩).length = w.length
          · exact absurd (hc 0 (Nat.zero_lt_succ _)) hne0
          · simp only [hc, ↓reduceIte]
        rw [hdec0, hsucc, hd0_val]
        omega

/-! ## Section 2: Higher-Order Bit-Vector Combinators & Existential-Fuel Lemmas -/

private abbrev repWord (D : Nat) : List CFBaseTy := List.replicate D .word

private abbrev expNat (D : Nat) : CF1Ty := ⟨repWord D, .bool⟩

private def envOfFn2 : (k : Nat) → (Fin k → Word) → CFEnv (repWord k)
  | 0, _ => .nil
  | k + 1, f => .cons (f 0) (envOfFn2 k (fun i => f i.succ))

private def mkRepArgs2 {sig : CF2Sig} {Γ : List CFBaseTy} {Δ : List CF1Ty} :
    (k : Nat) → (Fin k → CF2Expr sig Γ Δ .word) → CF2BaseArgs sig Γ Δ (repWord k)
  | 0, _ => .nil
  | k + 1, ds => .cons (ds 0) (mkRepArgs2 k (fun i => ds i.succ))

private theorem envOfFn2_get_word :
    ∀ (k : Nat) (f : Fin k → Word) (i : Fin k) (hi : i.1 < (repWord k).length),
      HEq ((envOfFn2 k f).get ⟨i.1, hi⟩) (f i)
  | k + 1, f, i, hi => by
      refine Fin.cases (fun _ => HEq.rfl)
        (fun i' _ => envOfFn2_get_word k (fun j => f j.succ) i' (by simp [repWord])) i hi

private theorem evalCF2BaseArgs_mkRepArgs2 {sig : CF2Sig}
    (bodies : (f : Fin sig.length) →
      CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ) (fuel : Nat) :
    ∀ (k : Nat) (ds : Fin k → CF2Expr sig Γ Δ .word) (vs : Fin k → Word),
      (∀ i : Fin k, evalCF2Expr bodies fuel (ds i) ρ φ = some (vs i)) →
      evalCF2BaseArgs bodies (fuel + k + 1) (mkRepArgs2 k ds) ρ φ = some (envOfFn2 k vs)
  | 0, _, _, _ => by
      change evalCF2BaseArgs bodies ((fuel + 0) + 1) .nil ρ φ = some .nil
      rfl
  | k + 1, ds, vs, h => by
      have h0 := evalCF2Expr_mono bodies (ds 0) ρ φ
        (Nat.le_trans (Nat.le_add_right fuel k) (Nat.le_succ _)) (h 0)
      have htl := evalCF2BaseArgs_mkRepArgs2 bodies ρ φ fuel k
        (fun i => ds i.succ) (fun i => vs i.succ) (fun i => h i.succ)
      have hadd : fuel + (k + 1) + 1 = (fuel + k + 1) + 1 := by omega
      rw [hadd]
      dsimp only [mkRepArgs2, envOfFn2, evalCF2BaseArgs]
      rw [h0, htl]
      rfl

private theorem cfEnvAppend_get_left :
    ∀ {Ξ Γ : List CFBaseTy} (vs : CFEnv Ξ) (ρ : CFEnv Γ) (i : Nat)
      (hi1 : i < Ξ.length) (hi2 : i < (Ξ ++ Γ).length),
      HEq ((cfEnvAppend vs ρ).get ⟨i, hi2⟩) (vs.get ⟨i, hi1⟩)
  | _, _, .cons _ _, _, 0, _, _ => HEq.rfl
  | _, _, .cons _ vs, ρ, i + 1, hi1, hi2 =>
      cfEnvAppend_get_left vs ρ i (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)

private theorem cfEnvAppend_get_right :
    ∀ {Ξ Γ : List CFBaseTy} (vs : CFEnv Ξ) (ρ : CFEnv Γ) (i : Nat)
      (hi1 : i < Γ.length) (hi2 : Ξ.length + i < (Ξ ++ Γ).length),
      HEq ((cfEnvAppend vs ρ).get ⟨Ξ.length + i, hi2⟩) (ρ.get ⟨i, hi1⟩)
  | _, Γ, .nil, ρ, i, hi1, hi2 => by
      change HEq (ρ.get ⟨0 + i, hi2⟩) (ρ.get ⟨i, hi1⟩)
      rw [show (⟨0 + i, hi2⟩ : Fin Γ.length) = ⟨i, hi1⟩ from Fin.ext (Nat.zero_add i)]
  | τ :: Ξ', Γ, .cons _ vs, ρ, i, hi1, hi2 => by
      have hi2' : Ξ'.length + i < (Ξ' ++ Γ).length := by
        simpa [List.length_cons, Nat.succ_add] using hi2
      have hidx : (⟨(τ :: Ξ').length + i, hi2⟩ : Fin ((τ :: Ξ') ++ Γ).length) =
          ⟨(Ξ'.length + i) + 1, Nat.succ_lt_succ hi2'⟩ :=
        Fin.ext (by simp [List.length_cons]; omega)
      rw [hidx]
      exact cfEnvAppend_get_right vs ρ i hi1 hi2'

private theorem cfEnvAppend_repWord_get_right {D : Nat} {Γ : List CFBaseTy}
    (vs : CFEnv (repWord D)) (ρ : CFEnv Γ) (i : Fin Γ.length)
    (hi2 : D + i.1 < (repWord D ++ Γ).length) :
    HEq ((cfEnvAppend vs ρ).get ⟨D + i.1, hi2⟩) (ρ.get i) := by
  have hi2' : (repWord D).length + i.1 < (repWord D ++ Γ).length := by simp [repWord]
  have h1 := cfEnvAppend_get_right vs ρ i.1 i.2 hi2'
  have hlen : (repWord D).length = D := List.length_replicate
  have hidx : (⟨(repWord D).length + i.1, hi2'⟩ :
      Fin (repWord D ++ Γ).length) = ⟨D + i.1, hi2⟩ := by
    apply Fin.ext
    change (repWord D).length + i.1 = D + i.1
    rw [hlen]
  rw [← hidx]
  exact h1

private theorem ite_true_val {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a :=
  ite_eq_left_of_eq_true a b (eq_true h)

private theorem ite_false_val {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b :=
  ite_eq_right_of_eq_false a b (eq_false h)

private def cfCastExpr {sig : CF2Sig} {Γ : List CFBaseTy} {Δ : List CF1Ty} {τ₁ τ₂ : CFBaseTy}
    (h : τ₁ = τ₂) (e : CF2Expr sig Γ Δ τ₁) : CF2Expr sig Γ Δ τ₂ :=
  h ▸ e

private theorem fin_exists_fuel2 {α : Type*} (P : Nat → α → Prop)
    (hmono : ∀ f₁ f₂ x, f₁ ≤ f₂ → P f₁ x → P f₂ x) :
    ∀ (k : Nat) (g : Fin k → α), (∀ i : Fin k, ∃ f, P f (g i)) → ∃ F, ∀ i : Fin k, P F (g i)
  | 0, _, _ => ⟨0, fun i => Fin.elim0 i⟩
  | k + 1, g, h => by
      rcases h 0 with ⟨f0, hf0⟩
      rcases fin_exists_fuel2 P hmono k (fun i => g i.succ) (fun i => h i.succ) with ⟨f1, hf1⟩
      refine ⟨max f0 f1, fun i => Fin.cases (hmono f0 _ _ (le_max_left _ _) hf0)
        (fun i' => hmono f1 _ _ (le_max_right _ _) (hf1 i')) i⟩

private theorem exists_eval_boolLit {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ) (b : Bool) :
    ∃ fuel, evalCF2Expr bodies fuel (.boolLit b) ρ φ = some b :=
  ⟨1, rfl⟩

private theorem exists_eval_cfWordVar {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ)
    (i : Nat) (hi : i < Γ.length) {τ : CFBaseTy} (hτ : GetElem.getElem Γ i hi = τ)
    {v : τ.denote} (hv : HEq (ρ.get ⟨i, hi⟩) v) :
    ∃ fuel, evalCF2Expr bodies fuel (cfCastExpr hτ (.var ⟨i, hi⟩)) ρ φ = some v := by
  subst hτ
  exact ⟨1, congrArg some (eq_of_heq hv)⟩

private theorem exists_eval_var_val {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ)
    (i : Fin Γ.length) {v : (GetElem.getElem Γ i.1 i.2).denote} (h : ρ.get i = v) :
    ∃ fuel, evalCF2Expr bodies fuel (.var i) ρ φ = some v := by
  subst h; exact ⟨1, rfl⟩

private theorem exists_eval_var {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ)
    (i : Fin Γ.length) :
    ∃ fuel, evalCF2Expr bodies fuel (.var i) ρ φ = some (ρ.get i) :=
  ⟨1, rfl⟩

private theorem exists_eval_hd {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ)
    {e : CF2Expr sig Γ Δ .word} {w : Word}
    (he : ∃ f, evalCF2Expr bodies f e ρ φ = some w) :
    ∃ fuel, evalCF2Expr bodies fuel (.hd e) ρ φ = some (w.headD false) := by
  rcases he with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalCF2Expr, hf]⟩

private theorem exists_eval_tl {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ)
    {e : CF2Expr sig Γ Δ .word} {w : Word}
    (he : ∃ f, evalCF2Expr bodies f e ρ φ = some w) :
    ∃ fuel, evalCF2Expr bodies fuel (.tl e) ρ φ = some w.tail := by
  rcases he with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalCF2Expr, hf]⟩

private theorem exists_eval_isNil {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ)
    {e : CF2Expr sig Γ Δ .word} {w : Word}
    (he : ∃ f, evalCF2Expr bodies f e ρ φ = some w) :
    ∃ fuel, evalCF2Expr bodies fuel (.isNil e) ρ φ = some w.isEmpty := by
  rcases he with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalCF2Expr, hf]⟩

private theorem exists_eval_ite {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} {τ : CFBaseTy} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ)
    {c : CF2Expr sig Γ Δ .bool} {t f' : CF2Expr sig Γ Δ τ} {vc : Bool} {v : τ.denote}
    (hc : ∃ fuel, evalCF2Expr bodies fuel c ρ φ = some vc)
    (ht : vc = true → ∃ fuel, evalCF2Expr bodies fuel t ρ φ = some v)
    (hf : vc = false → ∃ fuel, evalCF2Expr bodies fuel f' ρ φ = some v) :
    ∃ fuel, evalCF2Expr bodies fuel (.ite c t f') ρ φ = some v := by
  rcases hc with ⟨fc, hfc⟩
  cases vc with
  | true =>
      rcases ht rfl with ⟨ft, hft⟩
      let F := max fc ft
      refine ⟨F + 1, ?_⟩
      have hfc' := evalCF2Expr_mono bodies c ρ φ (le_max_left fc ft) hfc
      have hft' := evalCF2Expr_mono bodies t ρ φ (le_max_right fc ft) hft
      dsimp only [F, evalCF2Expr]
      rw [hfc', Option.bind_some]
      exact hft'
  | false =>
      rcases hf rfl with ⟨ff, hff⟩
      let F := max fc ff
      refine ⟨F + 1, ?_⟩
      have hfc' := evalCF2Expr_mono bodies c ρ φ (le_max_left fc ff) hfc
      have hff' := evalCF2Expr_mono bodies f' ρ φ (le_max_right fc ff) hff
      dsimp only [F, evalCF2Expr]
      rw [hfc', Option.bind_some]
      exact hff'

private def cfCall2 {sig : CF2Sig} {Γ Ξ : List CFBaseTy} {Δ Φ : List CF1Ty} {τ : CFBaseTy}
    (fn : Fin sig.length) (hΞ : Ξ = sig[fn].baseParams) (hΦ : Φ = sig[fn].fnParams)
    (hτ : sig[fn].ret = τ) (bargs : CF2BaseArgs sig Γ Δ Ξ) (fargs : CF2FnArgs sig Γ Δ Φ) :
    CF2Expr sig Γ Δ τ :=
  hτ ▸ CF2Expr.call fn (hΞ ▸ bargs) (hΦ ▸ fargs)

private theorem exists_eval_cfCall2 {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ Ξ : List CFBaseTy} {Δ Φ : List CF1Ty} {τ : CFBaseTy} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ)
    (fn : Fin sig.length) (hΞ : Ξ = sig[fn].baseParams) (hΦ : Φ = sig[fn].fnParams)
    (hτ : sig[fn].ret = τ) (bargs : CF2BaseArgs sig Γ Δ Ξ) (fargs : CF2FnArgs sig Γ Δ Φ)
    {bvals : CFEnv Ξ} {v : τ.denote}
    (hb : ∃ fuel, evalCF2BaseArgs bodies fuel bargs ρ φ = some bvals)
    (hbody : ∃ fuel, evalCF2Expr bodies fuel (bodies fn) (hΞ ▸ bvals)
      (evalCF2FnArgs (hΦ ▸ fargs) ρ φ) = some (hτ.symm ▸ v)) :
    ∃ fuel, evalCF2Expr bodies fuel (cfCall2 fn hΞ hΦ hτ bargs fargs) ρ φ = some v := by
  cases hΞ; cases hΦ; cases hτ
  rcases hb with ⟨f1, hf1⟩
  rcases hbody with ⟨f2, hf2⟩
  let F := max f1 f2
  refine ⟨F + 1, ?_⟩
  have hf1' := evalCF2BaseArgs_mono bodies bargs ρ φ (le_max_left f1 f2) hf1
  have hf2' := evalCF2Expr_mono bodies (bodies fn) bvals (evalCF2FnArgs fargs ρ φ)
    (le_max_right f1 f2) hf2
  dsimp only [cfCall2, evalCF2Expr]
  rw [hf1']
  exact hf2'

private def cf2EnvHead {sig : CF2Sig} {fty : CF1Ty} {Δ : List CF1Ty} :
    CF2ClosureEnv sig (fty :: Δ) → CF2Closure sig fty
  | .cons c _ => c

private def cf2EnvTail {sig : CF2Sig} {fty : CF1Ty} {Δ : List CF1Ty} :
    CF2ClosureEnv sig (fty :: Δ) → CF2ClosureEnv sig Δ
  | .cons _ tl => tl

private theorem cf2ClosureEnv_eq_one {sig : CF2Sig} {a : CF1Ty} (φ : CF2ClosureEnv sig [a]) :
    φ = .cons (cf2EnvHead φ) .nil := by
  cases φ with | cons c tl => cases tl; rfl

private theorem cf2ClosureEnv_eq_two {sig : CF2Sig} {a b : CF1Ty} (φ : CF2ClosureEnv sig [a, b]) :
    φ = .cons (cf2EnvHead φ) (.cons (cf2EnvHead (cf2EnvTail φ)) .nil) := by
  cases φ with | cons c1 tl => cases tl with | cons c2 tl2 => cases tl2; rfl

private theorem exists_eval_cfCall2_body {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ Ξ : List CFBaseTy} {Δ Φ : List CF1Ty} {τ : CFBaseTy} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ)
    (fn : Fin sig.length) (body : CF2Expr sig Ξ Φ τ)
    (hΞ : Ξ = sig[fn].baseParams) (hΦ : Φ = sig[fn].fnParams) (hτ : sig[fn].ret = τ)
    (bargs : CF2BaseArgs sig Γ Δ Ξ) (fargs : CF2FnArgs sig Γ Δ Φ)
    (hdef : HEq (bodies fn) body)
    {bvals : CFEnv Ξ} {v : τ.denote}
    (hb : ∃ fuel, evalCF2BaseArgs bodies fuel bargs ρ φ = some bvals)
    (hbody : ∃ fuel, evalCF2Expr bodies fuel body bvals (evalCF2FnArgs fargs ρ φ) = some v) :
    ∃ fuel, evalCF2Expr bodies fuel (cfCall2 fn hΞ hΦ hτ bargs fargs) ρ φ = some v := by
  cases hΞ; cases hΦ; cases hτ
  cases eq_of_heq hdef
  exact exists_eval_cfCall2 bodies ρ φ fn rfl rfl rfl bargs fargs hb hbody

private theorem exists_eval_bargs_nil {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ) :
    ∃ fuel, evalCF2BaseArgs bodies fuel (.nil : CF2BaseArgs sig Γ Δ []) ρ φ = some .nil :=
  ⟨1, rfl⟩

private theorem exists_eval_bargs_cons {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ Ξ : List CFBaseTy} {Δ : List CF1Ty} {τ : CFBaseTy} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ)
    {e : CF2Expr sig Γ Δ τ} {tl : CF2BaseArgs sig Γ Δ Ξ} {v : τ.denote} {vs : CFEnv Ξ}
    (he : ∃ fuel, evalCF2Expr bodies fuel e ρ φ = some v)
    (htl : ∃ fuel, evalCF2BaseArgs bodies fuel tl ρ φ = some vs) :
    ∃ fuel, evalCF2BaseArgs bodies fuel (.cons e tl) ρ φ = some (.cons v vs) := by
  rcases he with ⟨f1, hf1⟩
  rcases htl with ⟨f2, hf2⟩
  let F := max f1 f2
  refine ⟨F + 1, ?_⟩
  have hf1' := evalCF2Expr_mono bodies e ρ φ (le_max_left f1 f2) hf1
  have hf2' := evalCF2BaseArgs_mono bodies tl ρ φ (le_max_right f1 f2) hf2
  dsimp only [evalCF2BaseArgs]
  rw [hf1', hf2']
  rfl

private theorem exists_eval_bargs_mkRep {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ)
    (k : Nat) (ds : Fin k → CF2Expr sig Γ Δ .word) (vs : Fin k → Word)
    (h : ∀ i : Fin k, ∃ fuel, evalCF2Expr bodies fuel (ds i) ρ φ = some (vs i)) :
    ∃ fuel, evalCF2BaseArgs bodies fuel (mkRepArgs2 k ds) ρ φ = some (envOfFn2 k vs) := by
  have hall : ∃ F, ∀ i : Fin k, evalCF2Expr bodies F (ds i) ρ φ = some (vs i) :=
    fin_exists_fuel2 (fun f i => evalCF2Expr bodies f (ds i) ρ φ = some (vs i))
      (fun f1 f2 i hle => evalCF2Expr_mono bodies (ds i) ρ φ hle) k (fun i => i) h
  rcases hall with ⟨F, hF⟩
  exact ⟨F + k + 1, evalCF2BaseArgs_mkRepArgs2 bodies ρ φ F k ds vs hF⟩

private def evalCF2Closure {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    (fuel : Nat) {fty : CF1Ty} (cl : CF2Closure sig fty) (bvals : CFEnv fty.args) :
    Option fty.ret.denote :=
  match cl with
  | .mk body ρ_cap φ_cap => evalCF2Expr bodies fuel body (cfEnvAppend bvals ρ_cap) φ_cap

private theorem exists_eval_applyFn {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ)
    (k : Fin Δ.length) (bargs : CF2BaseArgs sig Γ Δ (GetElem.getElem Δ k.1 k.2).args)
    {bvals : CFEnv (GetElem.getElem Δ k.1 k.2).args} {v : (GetElem.getElem Δ k.1 k.2).ret.denote}
    (hb : ∃ fuel, evalCF2BaseArgs bodies fuel bargs ρ φ = some bvals)
    (hcl : ∃ fuel, evalCF2Closure bodies fuel (φ.get k) bvals = some v) :
    ∃ fuel, evalCF2Expr bodies fuel (.applyFn k bargs) ρ φ = some v := by
  rcases hb with ⟨f1, hf1⟩
  rcases hcl with ⟨f2, hf2⟩
  let F := max f1 f2
  refine ⟨F + 1, ?_⟩
  have hf1' := evalCF2BaseArgs_mono bodies bargs ρ φ (le_max_left f1 f2) hf1
  dsimp only [evalCF2Expr]
  rw [hf1']
  cases hcl_eq : φ.get k with
  | mk body ρ_cap φ_cap =>
      rw [hcl_eq] at hf2
      dsimp only [evalCF2Closure] at hf2
      exact evalCF2Expr_mono bodies body (cfEnvAppend bvals ρ_cap) φ_cap (le_max_right f1 f2) hf2

private def cfAnd2 {sig : CF2Sig} {Γ : List CFBaseTy} {Δ : List CF1Ty} :
    List (CF2Expr sig Γ Δ .bool) → CF2Expr sig Γ Δ .bool
  | [] => .boolLit true
  | [e] => e
  | e :: es => .ite e (cfAnd2 es) (.boolLit false)

private theorem finRange_all_succ {n : Nat} (f : Fin (n + 1) → Bool) :
    (List.finRange (n + 1)).all f = (f 0 && (List.finRange n).all (fun i => f i.succ)) := by
  rw [List.finRange_succ, List.all_cons, List.all_map]
  rfl

private theorem exists_eval_cfAnd2 {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ) :
    ∀ (es : List (CF2Expr sig Γ Δ .bool)) (bs : Fin es.length → Bool),
      (∀ i : Fin es.length, ∃ fuel, evalCF2Expr bodies fuel (es.get i) ρ φ = some (bs i)) →
      ∃ fuel, evalCF2Expr bodies fuel (cfAnd2 es) ρ φ = some ((List.finRange es.length).all bs)
  | [], _, _ => ⟨1, rfl⟩
  | [e], bs, he => by
      dsimp only [cfAnd2]
      simpa [List.finRange_succ, List.finRange_zero] using he ⟨0, by simp⟩
  | e :: e' :: es, bs, he => by
      have ih := exists_eval_cfAnd2 bodies ρ φ (e' :: es)
        (fun i => bs ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
        (fun i => he ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
      dsimp only [cfAnd2]
      refine exists_eval_ite bodies ρ φ (he ⟨0, by simp⟩)
        (fun h0 => by
          change ∃ fuel, evalCF2Expr bodies fuel (cfAnd2 (e' :: es)) ρ φ =
            some ((List.finRange ((e' :: es).length + 1)).all bs)
          rw [finRange_all_succ bs]
          have h0' : bs 0 = true := h0
          rw [h0', Bool.true_and]
          exact ih)
        (fun h0 => by
          change ∃ fuel, evalCF2Expr bodies fuel (.boolLit false) ρ φ =
            some ((List.finRange ((e' :: es).length + 1)).all bs)
          rw [finRange_all_succ bs]
          have h0' : bs 0 = false := h0
          rw [h0', Bool.false_and]
          exact ⟨1, rfl⟩)

private def cfEqBool2 {sig : CF2Sig} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (a b : CF2Expr sig Γ Δ .bool) : CF2Expr sig Γ Δ .bool :=
  .ite a b (.ite b (.boolLit false) (.boolLit true))

private theorem exists_eval_cfEqBool2 {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ)
    {a b : CF2Expr sig Γ Δ .bool} {va vb : Bool}
    (ha : ∃ fuel, evalCF2Expr bodies fuel a ρ φ = some va)
    (hb : ∃ fuel, evalCF2Expr bodies fuel b ρ φ = some vb) :
    ∃ fuel, evalCF2Expr bodies fuel (cfEqBool2 a b) ρ φ = some (va == vb) := by
  dsimp only [cfEqBool2]
  refine exists_eval_ite bodies ρ φ ha
    (fun h => by subst h; simpa using hb)
    (fun h => by
      subst h
      exact exists_eval_ite bodies ρ φ hb
        (fun hb1 => by subst hb1; exact ⟨1, rfl⟩)
        (fun hb0 => by subst hb0; exact ⟨1, rfl⟩))

private def cfXor2 {sig : CF2Sig} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (a b : CF2Expr sig Γ Δ .bool) : CF2Expr sig Γ Δ .bool :=
  .ite a (.ite b (.boolLit false) (.boolLit true)) b

private theorem exists_eval_cfXor2 {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ)
    {a b : CF2Expr sig Γ Δ .bool} {va vb : Bool}
    (ha : ∃ fuel, evalCF2Expr bodies fuel a ρ φ = some va)
    (hb : ∃ fuel, evalCF2Expr bodies fuel b ρ φ = some vb) :
    ∃ fuel, evalCF2Expr bodies fuel (cfXor2 a b) ρ φ = some (xor va vb) := by
  dsimp only [cfXor2]
  refine exists_eval_ite bodies ρ φ ha
    (fun h => by
      subst h
      exact exists_eval_ite bodies ρ φ hb
        (fun hb1 => by subst hb1; exact ⟨1, rfl⟩)
        (fun hb0 => by subst hb0; exact ⟨1, rfl⟩))
    (fun h => by subst h; simpa using hb)

private def cfSelectNat2 {sig : CF2Sig} {Γ : List CFBaseTy} {Δ : List CF1Ty} {τ : CFBaseTy} :
    (Q : Nat) → (Fin Q → CF2Expr sig Γ Δ .bool) → (Nat → CF2Expr sig Γ Δ τ) →
    Nat → Nat → CF2Expr sig Γ Δ τ
  | 0, _, f, off, _ => f off
  | Q + 1, bits, f, off, mult =>
      .ite (bits 0)
        (cfSelectNat2 Q (fun j => bits j.succ) f (off + mult) (2 * mult))
        (cfSelectNat2 Q (fun j => bits j.succ) f off (2 * mult))

private def bitsToNat2 : {Q : Nat} → (Fin Q → Bool) → Nat
  | 0, _ => 0
  | _ + 1, b => (if b 0 then 1 else 0) + 2 * bitsToNat2 (fun j => b j.succ)

private theorem bitsToNat2_natToBits (q : Nat) :
    ∀ Q : Nat, q < 2 ^ Q → bitsToNat2 (fun j : Fin Q => Nat.testBit q j.1) = q
  | 0, hlt => by simp at hlt; simp [bitsToNat2, hlt]
  | Q + 1, hlt => by
      have ih := bitsToNat2_natToBits (q / 2) Q (by rw [Nat.pow_succ] at hlt; omega)
      have hsucc : (fun j : Fin Q => Nat.testBit q j.succ.1) =
          (fun j : Fin Q => Nat.testBit (q / 2) j.1) := by
        funext j; simp [Nat.testBit_succ]
      dsimp only [bitsToNat2]
      rw [hsucc, ih]
      simp only [Fin.val_zero, Nat.testBit_zero]
      cases h : decide (q % 2 = 1) with
      | false =>
          have hmod : q % 2 = 0 := by
            have := Bool.eq_false_iff.mp h; simp at this; omega
          simp; omega
      | true =>
          have hmod : q % 2 = 1 := by simpa using h
          simp; omega

private theorem exists_eval_cfSelectNat2 {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} {τ : CFBaseTy} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ) :
    ∀ (Q : Nat) (bits : Fin Q → CF2Expr sig Γ Δ .bool) (bs : Fin Q → Bool)
      (f : Nat → CF2Expr sig Γ Δ τ) (off mult : Nat) (v : τ.denote),
      (∀ j : Fin Q, ∃ fuel, evalCF2Expr bodies fuel (bits j) ρ φ = some (bs j)) →
      (∃ fuel, evalCF2Expr bodies fuel (f (off + mult * bitsToNat2 bs)) ρ φ = some v) →
      ∃ fuel, evalCF2Expr bodies fuel (cfSelectNat2 Q bits f off mult) ρ φ = some v
  | 0, _, _, _, _, _, _, _, hf => by simpa [cfSelectNat2, bitsToNat2] using hf
  | Q + 1, bits, bs, f, off, mult, v, hb, hf => by
      have ih := exists_eval_cfSelectNat2 bodies ρ φ Q (fun j => bits j.succ) (fun j => bs j.succ) f
      dsimp only [cfSelectNat2]
      refine exists_eval_ite bodies ρ φ (hb 0)
        (fun h0 => by
          have hidx : off + mult + 2 * mult * bitsToNat2 (fun j => bs j.succ) =
              off + mult * bitsToNat2 bs := by
            dsimp only [bitsToNat2]; rw [h0]; simp; ring
          exact ih (off + mult) (2 * mult) v (fun j => hb j.succ) (by rw [hidx]; exact hf))
        (fun h0 => by
          have hidx : off + 2 * mult * bitsToNat2 (fun j => bs j.succ) =
              off + mult * bitsToNat2 bs := by
            dsimp only [bitsToNat2]; rw [h0]; simp; ring
          exact ih off (2 * mult) v (fun j => hb j.succ) (by rw [hidx]; exact hf))

private def cfSelectSym2 {sig : CF2Sig} {Γ : List CFBaseTy} {Δ : List CF1Ty} {τ : CFBaseTy}
    (sym0 sym1 : CF2Expr sig Γ Δ .bool) (f : BinaryMachine.Symbol → CF2Expr sig Γ Δ τ) :
    CF2Expr sig Γ Δ τ :=
  .ite sym0 (.ite sym1 (f (some true)) (f (some false))) (f none)

private theorem exists_eval_cfSelectSym2 {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} {τ : CFBaseTy} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ)
    (sym0 sym1 : CF2Expr sig Γ Δ .bool) (a : BinaryMachine.Symbol)
    (f : BinaryMachine.Symbol → CF2Expr sig Γ Δ τ) (v : τ.denote)
    (h0 : ∃ fuel, evalCF2Expr bodies fuel sym0 ρ φ = some a.isSome)
    (h1 : ∃ fuel, evalCF2Expr bodies fuel sym1 ρ φ = some (a == some true))
    (hf : ∃ fuel, evalCF2Expr bodies fuel (f a) ρ φ = some v) :
    ∃ fuel, evalCF2Expr bodies fuel (cfSelectSym2 sym0 sym1 f) ρ φ = some v := by
  dsimp only [cfSelectSym2]
  refine exists_eval_ite bodies ρ φ h0
    (fun ha0 => by
      cases a with
      | none => simp at ha0
      | some b =>
          refine exists_eval_ite bodies ρ φ h1
            (fun hb1 => by cases b with | true => exact hf | false => simp at hb1)
            (fun hb0 => by cases b with | true => simp at hb0 | false => exact hf))
    (fun ha0 => by
      cases a with
      | none => exact hf
      | some _ => simp at ha0)

/-! ## Section 3: Second-Order Arithmetic & Initial-Tape Primitives -/

private def sim2ExtraSig (Q D : Nat) : CF2Sig :=
  [ ⟨[.word, .word], [], .bool⟩,
    ⟨[.word], [], .word⟩,
    ⟨[.word, .word, .word], [], .word⟩,
    ⟨[.bool, .word] ++ repWord D, [expNat D], .bool⟩,
    ⟨[.word] ++ repWord D, [expNat D, expNat D], .bool⟩,
    ⟨[.word], [expNat D], .bool⟩,
    ⟨[.bool, .word, .word], [expNat D, expNat D], .bool⟩,
    ⟨[.word], [expNat D], .bool⟩,
    ⟨[.bool, .word, .bool], [expNat D, expNat D], .bool⟩,
    ⟨[.word] ++ repWord D, [expNat D], .bool⟩
  ] ++ List.replicate Q ⟨[.word], [expNat D], .bool⟩

private abbrev sim2Sig (Q D : Nat) : CF2Sig := ⟨[.word], [], .bool⟩ :: sim2ExtraSig Q D

private theorem sim2Sig_length (Q D : Nat) : (sim2Sig Q D).length = 11 + Q := by
  simp [sim2Sig, sim2ExtraSig]; omega

private abbrev idxSameLen2 (Q D : Nat) : Fin (sim2Sig Q D).length :=
  ⟨1, by rw [sim2Sig_length]; omega⟩
private abbrev idxLastNE2 (Q D : Nat) : Fin (sim2Sig Q D).length :=
  ⟨2, by rw [sim2Sig_length]; omega⟩
private abbrev idxPrevSuf2 (Q D : Nat) : Fin (sim2Sig Q D).length :=
  ⟨3, by rw [sim2Sig_length]; omega⟩
private abbrev idxAllLowerEq (Q D : Nat) : Fin (sim2Sig Q D).length :=
  ⟨4, by rw [sim2Sig_length]; omega⟩
private abbrev idxExpEq (Q D : Nat) : Fin (sim2Sig Q D).length :=
  ⟨5, by rw [sim2Sig_length]; omega⟩
private abbrev idxExpIsZero (Q D : Nat) : Fin (sim2Sig Q D).length :=
  ⟨6, by rw [sim2Sig_length]; omega⟩
private abbrev idxReadInitSym (Q D : Nat) : Fin (sim2Sig Q D).length :=
  ⟨7, by rw [sim2Sig_length]; omega⟩
private abbrev idxPosSign2 (Q D : Nat) : Fin (sim2Sig Q D).length :=
  ⟨8, by rw [sim2Sig_length]; omega⟩
private abbrev idxTapeCell2 (Q D : Nat) : Fin (sim2Sig Q D).length :=
  ⟨9, by rw [sim2Sig_length]; omega⟩
private abbrev idxPosBit2 (Q D : Nat) : Fin (sim2Sig Q D).length :=
  ⟨10, by rw [sim2Sig_length]; omega⟩

private def idxStateBit2 (Q D : Nat) (j : Fin Q) : Fin (sim2Sig Q D).length :=
  ⟨j.1 + 11, by rw [sim2Sig_length]; omega⟩

private theorem sim2Sig_stateBit (Q D : Nat) (j : Fin Q) :
    GetElem.getElem (sim2Sig Q D) (idxStateBit2 Q D j).1 (idxStateBit2 Q D j).2 =
      ⟨[.word], [expNat D], .bool⟩ := by
  dsimp only [sim2Sig, idxStateBit2, sim2ExtraSig]
  simp

private def cfSameLen2 {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (a b : CF2Expr (sim2Sig Q D) Γ Δ .word) : CF2Expr (sim2Sig Q D) Γ Δ .bool :=
  cfCall2 (idxSameLen2 Q D) rfl rfl rfl (.cons a (.cons b .nil)) .nil

private def cfLastNE2 {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (a : CF2Expr (sim2Sig Q D) Γ Δ .word) : CF2Expr (sim2Sig Q D) Γ Δ .word :=
  cfCall2 (idxLastNE2 Q D) rfl rfl rfl (.cons a .nil) .nil

private def cfPrevSuf2 {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (w cur u : CF2Expr (sim2Sig Q D) Γ Δ .word) : CF2Expr (sim2Sig Q D) Γ Δ .word :=
  cfCall2 (idxPrevSuf2 Q D) rfl rfl rfl (.cons w (.cons cur (.cons u .nil))) .nil

private def cfAllLowerEq {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (target : CF2Expr (sim2Sig Q D) Γ Δ .bool) (w : CF2Expr (sim2Sig Q D) Γ Δ .word)
    (ds : Fin D → CF2Expr (sim2Sig Q D) Γ Δ .word)
    (tArg : CF2FnArgs (sim2Sig Q D) Γ Δ [expNat D]) : CF2Expr (sim2Sig Q D) Γ Δ .bool :=
  cfCall2 (idxAllLowerEq Q D) rfl rfl rfl (.cons target (.cons w (mkRepArgs2 D ds))) tArg

private def cfExpEq {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (w : CF2Expr (sim2Sig Q D) Γ Δ .word) (ds : Fin D → CF2Expr (sim2Sig Q D) Γ Δ .word)
    (fargs : CF2FnArgs (sim2Sig Q D) Γ Δ [expNat D, expNat D]) :
    CF2Expr (sim2Sig Q D) Γ Δ .bool :=
  cfCall2 (idxExpEq Q D) rfl rfl rfl (.cons w (mkRepArgs2 D ds)) fargs

private def cfExpIsZero {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (w : CF2Expr (sim2Sig Q D) Γ Δ .word)
    (tArg : CF2FnArgs (sim2Sig Q D) Γ Δ [expNat D]) : CF2Expr (sim2Sig Q D) Γ Δ .bool :=
  cfCall2 (idxExpIsZero Q D) rfl rfl rfl (.cons w .nil) tArg

private def cfReadInitSym {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (wantBit : CF2Expr (sim2Sig Q D) Γ Δ .bool) (w rem : CF2Expr (sim2Sig Q D) Γ Δ .word)
    (fargs : CF2FnArgs (sim2Sig Q D) Γ Δ [expNat D, expNat D]) :
    CF2Expr (sim2Sig Q D) Γ Δ .bool :=
  cfCall2 (idxReadInitSym Q D) rfl rfl rfl (.cons wantBit (.cons w (.cons rem .nil))) fargs

private def cfPosSign2 {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (w : CF2Expr (sim2Sig Q D) Γ Δ .word) (tArg : CF2FnArgs (sim2Sig Q D) Γ Δ [expNat D]) :
    CF2Expr (sim2Sig Q D) Γ Δ .bool :=
  cfCall2 (idxPosSign2 Q D) rfl rfl rfl (.cons w .nil) tArg

private def cfTapeCell2 {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (wantBit : CF2Expr (sim2Sig Q D) Γ Δ .bool) (w : CF2Expr (sim2Sig Q D) Γ Δ .word)
    (pSign : CF2Expr (sim2Sig Q D) Γ Δ .bool)
    (fargs : CF2FnArgs (sim2Sig Q D) Γ Δ [expNat D, expNat D]) :
    CF2Expr (sim2Sig Q D) Γ Δ .bool :=
  cfCall2 (idxTapeCell2 Q D) rfl rfl rfl (.cons wantBit (.cons w (.cons pSign .nil))) fargs

private def cfPosBit2 {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (w : CF2Expr (sim2Sig Q D) Γ Δ .word) (ds : Fin D → CF2Expr (sim2Sig Q D) Γ Δ .word)
    (tArg : CF2FnArgs (sim2Sig Q D) Γ Δ [expNat D]) : CF2Expr (sim2Sig Q D) Γ Δ .bool :=
  cfCall2 (idxPosBit2 Q D) rfl rfl rfl (.cons w (mkRepArgs2 D ds)) tArg

private def cfStateBit2 {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty} (j : Fin Q)
    (w : CF2Expr (sim2Sig Q D) Γ Δ .word) (tArg : CF2FnArgs (sim2Sig Q D) Γ Δ [expNat D]) :
    CF2Expr (sim2Sig Q D) Γ Δ .bool :=
  cfCall2 (idxStateBit2 Q D j) (congrArg CF2FunSig.baseParams (sim2Sig_stateBit Q D j)).symm
    (congrArg CF2FunSig.fnParams (sim2Sig_stateBit Q D j)).symm
    (congrArg CF2FunSig.ret (sim2Sig_stateBit Q D j))
    (.cons w .nil) tArg

private def cfIsZeroCtr2 {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (w : CF2Expr (sim2Sig Q D) Γ Δ .word) (ds : Fin D → CF2Expr (sim2Sig Q D) Γ Δ .word) :
    CF2Expr (sim2Sig Q D) Γ Δ .bool :=
  cfAnd2 ((List.finRange D).map fun k => cfSameLen2 w (ds k))

private def cfIsZeroPrefix2 {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (w : CF2Expr (sim2Sig Q D) Γ Δ .word) (ds : Fin D → CF2Expr (sim2Sig Q D) Γ Δ .word)
    (k : Nat) (hk : k ≤ D) : CF2Expr (sim2Sig Q D) Γ Δ .bool :=
  cfAnd2 ((List.finRange k).map fun j => cfSameLen2 w (ds ⟨j.1, lt_of_lt_of_le j.2 hk⟩))

private def cfDecDig2 {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (w : CF2Expr (sim2Sig Q D) Γ Δ .word) (ds : Fin D → CF2Expr (sim2Sig Q D) Γ Δ .word)
    (k : Fin D) : CF2Expr (sim2Sig Q D) Γ Δ .word :=
  .ite (cfIsZeroPrefix2 w ds k.1 (Nat.le_of_lt k.2))
    (.ite (cfSameLen2 w (ds k)) (cfLastNE2 w) (cfPrevSuf2 w w (ds k)))
    (ds k)

private theorem repWord_append_get_left {Γ : List CFBaseTy} (D k : Nat)
    (hk : k < (repWord D ++ Γ).length) (hD : k < D) :
    GetElem.getElem (repWord D ++ Γ) k hk = .word := by
  rw [List.getElem_append_left (by simp [hD])]
  simp

private theorem repWord_append_get_right {Γ : List CFBaseTy} (D i : Nat)
    (hi : D + i < (repWord D ++ Γ).length) (hiG : i < Γ.length)
    (hτ : GetElem.getElem Γ i hiG = .word) :
    GetElem.getElem (repWord D ++ Γ) (D + i) hi = .word := by
  rw [List.getElem_append_right (by simp)]
  simpa [repWord] using hτ

private def cfApplyCast {sig : CF2Sig} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (k : Fin Δ.length) {fty : CF1Ty} (hk : GetElem.getElem Δ k.1 k.2 = fty)
    (bargs : CF2BaseArgs sig Γ Δ fty.args) : CF2Expr sig Γ Δ fty.ret :=
  (congrArg CF1Ty.ret hk) ▸ CF2Expr.applyFn k ((congrArg CF1Ty.args hk.symm) ▸ bargs)

private def cfPassOneCast {sig : CF2Sig} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (k : Fin Δ.length) {fty : CF1Ty} (hk : GetElem.getElem Δ k.1 k.2 = fty) :
    CF2FnArgs sig Γ Δ [fty] :=
  (congrArg (fun x => [x]) hk) ▸ CF2FnArgs.passVar k .nil

private def cfShiftLam {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (target : Bool) (wIdx : Fin Γ.length) (hw : GetElem.getElem Γ wIdx.1 wIdx.2 = .word)
    (tIdx : Fin Δ.length) (ht : GetElem.getElem Δ tIdx.1 tIdx.2 = expNat D) :
    CF2Expr (sim2Sig Q D) (repWord D ++ Γ) Δ .bool :=
  let dsVars : Fin D → CF2Expr (sim2Sig Q D) (repWord D ++ Γ) Δ .word := fun k =>
    cfCastExpr (repWord_append_get_left (Γ := Γ) D k.1 (by simp [repWord]; exact Nat.lt_add_right _ k.2) k.2)
      (.var ⟨k.1, by simp [repWord]; exact Nat.lt_add_right _ k.2⟩)
  let wVar : CF2Expr (sim2Sig Q D) (repWord D ++ Γ) Δ .word :=
    cfCastExpr (repWord_append_get_right D wIdx.1 (by simp [repWord]) wIdx.2 hw)
      (.var ⟨D + wIdx.1, by simp [repWord]⟩)
  cfXor2 (cfApplyCast tIdx ht (mkRepArgs2 D dsVars))
    (cfAllLowerEq (.boolLit target) wVar dsVars (cfPassOneCast tIdx ht))

private def cfZeroLam {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty} {Φ : List CF1Ty}
    (tl : CF2FnArgs (sim2Sig Q D) Γ Δ Φ) : CF2FnArgs (sim2Sig Q D) Γ Δ (expNat D :: Φ) :=
  .lam (fty := expNat D) (.boolLit false) tl

private def cfMaxLam {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty} {Φ : List CF1Ty}
    (tl : CF2FnArgs (sim2Sig Q D) Γ Δ Φ) : CF2FnArgs (sim2Sig Q D) Γ Δ (expNat D :: Φ) :=
  .lam (fty := expNat D) (.boolLit true) tl

private def cfStepLam {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty} {Φ : List CF1Ty}
    (target : Bool) (wIdx : Fin Γ.length) (hw : GetElem.getElem Γ wIdx.1 wIdx.2 = .word)
    (tIdx : Fin Δ.length) (ht : GetElem.getElem Δ tIdx.1 tIdx.2 = expNat D)
    (tl : CF2FnArgs (sim2Sig Q D) Γ Δ Φ) : CF2FnArgs (sim2Sig Q D) Γ Δ (expNat D :: Φ) :=
  .lam (fty := expNat D) (cfShiftLam target wIdx hw tIdx ht) tl

private def cfPosPrevLam {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty} {Φ : List CF1Ty}
    (wIdx : Fin Γ.length) (hw : GetElem.getElem Γ wIdx.1 wIdx.2 = .word)
    (tIdx : Fin Δ.length) (ht : GetElem.getElem Δ tIdx.1 tIdx.2 = expNat D)
    (tl : CF2FnArgs (sim2Sig Q D) Γ Δ Φ) : CF2FnArgs (sim2Sig Q D) Γ Δ (expNat D :: Φ) :=
  let dsVars : Fin D → CF2Expr (sim2Sig Q D) (repWord D ++ Γ) Δ .word := fun k =>
    cfCastExpr (repWord_append_get_left (Γ := Γ) D k.1 (by simp [repWord]; exact Nat.lt_add_right _ k.2) k.2)
      (.var ⟨k.1, by simp [repWord]; exact Nat.lt_add_right _ k.2⟩)
  let hw2 : GetElem.getElem (repWord D ++ Γ) (D + wIdx.1) (by simp [repWord]) = .word :=
    repWord_append_get_right D wIdx.1 (by simp [repWord]) wIdx.2 hw
  let wVar : CF2Expr (sim2Sig Q D) (repWord D ++ Γ) Δ .word :=
    cfCastExpr hw2 (.var ⟨D + wIdx.1, by simp [repWord]⟩)
  .lam (fty := expNat D)
    (cfPosBit2 wVar dsVars
      (cfStepLam false ⟨D + wIdx.1, by simp [repWord]⟩ hw2 tIdx ht .nil))
    tl

private def sameLen2Body (Q D : Nat) : CF2Expr (sim2Sig Q D) [.word, .word] [] .bool :=
  .ite (.isNil (.var ⟨0, by simp⟩)) (.isNil (.var ⟨1, by simp⟩))
    (.ite (.isNil (.var ⟨1, by simp⟩)) (.boolLit false)
      (cfSameLen2 (.tl (.var ⟨0, by simp⟩)) (.tl (.var ⟨1, by simp⟩))))

private def lastNE2Body (Q D : Nat) : CF2Expr (sim2Sig Q D) [.word] [] .word :=
  .ite (.isNil (.tl (.var ⟨0, by simp⟩))) (.var ⟨0, by simp⟩)
    (cfLastNE2 (.tl (.var ⟨0, by simp⟩)))

private def prevSuf2Body (Q D : Nat) : CF2Expr (sim2Sig Q D) [.word, .word, .word] [] .word :=
  .ite (cfSameLen2 (.tl (.var ⟨1, by simp⟩)) (.var ⟨2, by simp⟩)) (.var ⟨1, by simp⟩)
    (.ite (.isNil (.var ⟨1, by simp⟩)) (.var ⟨0, by simp⟩)
      (cfPrevSuf2 (.var ⟨0, by simp⟩) (.tl (.var ⟨1, by simp⟩)) (.var ⟨2, by simp⟩)))

private theorem getElem_cons2_repWord (a b : CFBaseTy) (D k : Nat)
    (hi : k + 2 < ([a, b] ++ repWord D).length) :
    GetElem.getElem ([a, b] ++ repWord D) (k + 2) hi = .word := by
  simp [repWord]

private theorem getElem_cons1_repWord (a : CFBaseTy) (D k : Nat)
    (hi : k + 1 < ([a] ++ repWord D).length) :
    GetElem.getElem ([a] ++ repWord D) (k + 1) hi = .word := by
  simp [repWord]

private def allLowerEqBody (Q D : Nat) :
    CF2Expr (sim2Sig Q D) ([.bool, .word] ++ repWord D) [expNat D] .bool :=
  let targetVar : CF2Expr (sim2Sig Q D) ([.bool, .word] ++ repWord D) [expNat D] .bool :=
    .var ⟨0, by simp⟩
  let wVar : CF2Expr (sim2Sig Q D) ([.bool, .word] ++ repWord D) [expNat D] .word :=
    .var ⟨1, by simp⟩
  let dsVars : Fin D → CF2Expr (sim2Sig Q D) ([.bool, .word] ++ repWord D) [expNat D] .word :=
    fun k => cfCastExpr (getElem_cons2_repWord .bool .word D k.1 (by simp [repWord]))
      (.var ⟨k.1 + 2, by simp [repWord]⟩)
  let dsPrev : Fin D → CF2Expr (sim2Sig Q D) ([.bool, .word] ++ repWord D) [expNat D] .word :=
    fun k => cfDecDig2 wVar dsVars k
  .ite (cfIsZeroCtr2 wVar dsVars) (.boolLit true)
    (.ite (cfEqBool2 (.applyFn ⟨0, by simp⟩ (mkRepArgs2 D dsPrev)) targetVar)
      (cfAllLowerEq targetVar wVar dsPrev (.passVar ⟨0, by simp⟩ .nil))
      (.boolLit false))

private def expEqBody (Q D : Nat) :
    CF2Expr (sim2Sig Q D) ([.word] ++ repWord D) [expNat D, expNat D] .bool :=
  let wVar : CF2Expr (sim2Sig Q D) ([.word] ++ repWord D) [expNat D, expNat D] .word :=
    .var ⟨0, by simp⟩
  let dsVars : Fin D → CF2Expr (sim2Sig Q D) ([.word] ++ repWord D) [expNat D, expNat D] .word :=
    fun k => cfCastExpr (getElem_cons1_repWord .word D k.1 (by simp [repWord]))
      (.var ⟨k.1 + 1, by simp [repWord]⟩)
  let dsPrev : Fin D → CF2Expr (sim2Sig Q D) ([.word] ++ repWord D) [expNat D, expNat D] .word :=
    fun k => cfDecDig2 wVar dsVars k
  .ite
    (cfEqBool2 (.applyFn ⟨0, by simp⟩ (mkRepArgs2 D dsVars))
      (.applyFn ⟨1, by simp⟩ (mkRepArgs2 D dsVars)))
    (.ite (cfIsZeroCtr2 wVar dsVars) (.boolLit true)
      (cfExpEq wVar dsPrev (.passVar ⟨0, by simp⟩ (.passVar ⟨1, by simp⟩ .nil))))
    (.boolLit false)

private def expIsZeroBody (Q D : Nat) :
    CF2Expr (sim2Sig Q D) [.word] [expNat D] .bool :=
  let wVar : CF2Expr (sim2Sig Q D) [.word] [expNat D] .word := .var ⟨0, by simp⟩
  let maxDs : Fin D → CF2Expr (sim2Sig Q D) [.word] [expNat D] .word := fun _ => cfLastNE2 wVar
  .ite (.applyFn ⟨0, by simp⟩ (mkRepArgs2 D maxDs)) (.boolLit false)
    (cfAllLowerEq (.boolLit false) wVar maxDs (.passVar ⟨0, by simp⟩ .nil))

private def readInitSymBody (Q D : Nat) :
    CF2Expr (sim2Sig Q D) [.bool, .word, .word] [expNat D, expNat D] .bool :=
  let wantVar : CF2Expr (sim2Sig Q D) [.bool, .word, .word] [expNat D, expNat D] .bool :=
    .var ⟨0, by simp⟩
  let wVar : CF2Expr (sim2Sig Q D) [.bool, .word, .word] [expNat D, expNat D] .word :=
    .var ⟨1, by simp⟩
  let remVar : CF2Expr (sim2Sig Q D) [.bool, .word, .word] [expNat D, expNat D] .word :=
    .var ⟨2, by simp⟩
  let maxDs : Fin D → CF2Expr (sim2Sig Q D) [.bool, .word, .word] [expNat D, expNat D] .word :=
    fun _ => cfLastNE2 wVar
  .ite (.isNil remVar) (.boolLit false)
    (.ite (cfExpEq wVar maxDs (.passVar ⟨0, by simp⟩ (.passVar ⟨1, by simp⟩ .nil)))
      (.ite wantVar (.hd remVar) (.boolLit true))
      (cfReadInitSym wantVar wVar (.tl remVar)
        (.passVar ⟨0, by simp⟩ (cfStepLam true ⟨1, by simp⟩ rfl ⟨1, by simp⟩ rfl .nil))))

private def ExpNatRep {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    (w : Word) (D : Nat) (cl : CF2Closure sig (expNat D)) (t : Nat) : Prop :=
  t < 2 ^ (w.length ^ D) ∧
  ∀ ds : Fin D → Word, ValidCtr2 w D ds →
    ∃ fuel, evalCF2Closure bodies fuel cl (envOfFn2 D ds) = some (Nat.testBit t (evalCtr2 w D ds))

private theorem nat_testBit_inc_and_allOne (n : Nat) :
    ∀ i : Nat,
      Nat.testBit (n + 1) i = xor (Nat.testBit n i) (decide (∀ j < i, Nat.testBit n j = true)) ∧
      ((∀ j < i, Nat.testBit n j = true) ↔ (∀ j < i, Nat.testBit (n + 1) j = false))
  | 0 => by
      refine ⟨?_, by simp⟩
      simp [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have h1 : (n + 1) % 2 = 1 := by omega
        simp [hm, h1]
      · have h1 : (n + 1) % 2 = 0 := by omega
        simp [hm, h1]
  | i + 1 => by
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hdiv : (n + 1) / 2 = n / 2 := by omega
        have hbit0 : Nat.testBit n 0 = false := by simp [Nat.testBit_zero, hm]
        have hbit0' : Nat.testBit (n + 1) 0 = true := by
          have : (n + 1) % 2 = 1 := by omega
          simp [Nat.testBit_zero, this]
        have hf1 : ¬ (∀ j < i + 1, Nat.testBit n j = true) := fun h => by
          have := h 0 (Nat.zero_lt_succ _); rw [hbit0] at this; cases this
        have hf2 : ¬ (∀ j < i + 1, Nat.testBit (n + 1) j = false) := fun h => by
          have := h 0 (Nat.zero_lt_succ _); rw [hbit0'] at this; cases this
        refine ⟨?_, ?_⟩
        · rw [decide_eq_false hf1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ, hdiv]
        · exact ⟨fun h => absurd h hf1, fun h => absurd h hf2⟩
      · have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
        have ih := nat_testBit_inc_and_allOne (n / 2) i
        have hbit0 : Nat.testBit n 0 = true := by simp [Nat.testBit_zero, hm]
        have hbit0' : Nat.testBit (n + 1) 0 = false := by
          have : (n + 1) % 2 = 0 := by omega
          simp [Nat.testBit_zero, this]
        have hiff1 : (∀ j < i + 1, Nat.testBit n j = true) ↔
            (∀ j < i, Nat.testBit (n / 2) j = true) := by
          constructor
          · intro h j hj
            rw [← Nat.testBit_succ]; exact h (j + 1) (Nat.succ_lt_succ hj)
          · intro h j hj
            cases j with
            | zero => exact hbit0
            | succ j' => rw [Nat.testBit_succ]; exact h j' (Nat.lt_of_succ_lt_succ hj)
        have hiff2 : (∀ j < i + 1, Nat.testBit (n + 1) j = false) ↔
            (∀ j < i, Nat.testBit (n / 2 + 1) j = false) := by
          constructor
          · intro h j hj
            rw [← hdiv, ← Nat.testBit_succ]; exact h (j + 1) (Nat.succ_lt_succ hj)
          · intro h j hj
            cases j with
            | zero => exact hbit0'
            | succ j' => rw [Nat.testBit_succ, hdiv]; exact h j' (Nat.lt_of_succ_lt_succ hj)
        refine ⟨?_, ?_⟩
        · rw [decide_eq_decide.mpr hiff1, Nat.testBit_succ, Nat.testBit_succ, hdiv]
          exact ih.1
        · exact hiff1.trans (ih.2.trans hiff2.symm)

private theorem nat_testBit_inc_eq (n i : Nat) :
    Nat.testBit (n + 1) i = xor (Nat.testBit n i) (decide (∀ j < i, Nat.testBit n j = true)) :=
  (nat_testBit_inc_and_allOne n i).1

private theorem nat_testBit_dec_eq {n : Nat} (hn : 0 < n) (i : Nat) :
    Nat.testBit (n - 1) i = xor (Nat.testBit n i) (decide (∀ j < i, Nat.testBit n j = false)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := (nat_testBit_inc_and_allOne m i).1
  have h2 := (nat_testBit_inc_and_allOne m i).2
  simp only [Nat.add_sub_cancel]
  rw [← decide_eq_decide.mpr h2, h1]
  cases Nat.testBit m i <;> cases decide (∀ j < i, Nat.testBit m j = true) <;> rfl

private theorem nat_eq_of_testBit_lt {m a b : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ m) :
    (∀ i < m, Nat.testBit a i = Nat.testBit b i) ↔ a = b := by
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    by_cases hi : i < m
    · exact h i hi
    · have ha' := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi)))
      have hb' := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi)))
      rw [ha', hb']
  · intro h i _; subst h; rfl

private abbrev Sim2Bodies (Q D : Nat) : Type :=
  (f : Fin (sim2Sig Q D).length) →
    CF2Expr (sim2Sig Q D) (GetElem.getElem (sim2Sig Q D) f.1 f.2).baseParams
      (GetElem.getElem (sim2Sig Q D) f.1 f.2).fnParams
      (GetElem.getElem (sim2Sig Q D) f.1 f.2).ret

section Helpers

private theorem sim2_sameLen_ex {Q D : Nat} (bodies : Sim2Bodies Q D)
    (hsame : bodies (idxSameLen2 Q D) = sameLen2Body Q D) :
    ∀ (x y : Word), ∃ fuel,
      evalCF2Expr bodies fuel (sameLen2Body Q D) (.cons x (.cons y .nil)) .nil =
        some (decide (x.length = y.length))
  | [], [] => ⟨3, rfl⟩
  | [], _ :: _ => ⟨3, rfl⟩
  | _ :: _, [] => ⟨4, rfl⟩
  | bx :: x, by' :: y => by
      have ih := sim2_sameLen_ex bodies hsame x y
      let ρ : CFEnv [.word, .word] := CFEnv.cons (bx :: x) (.cons (by' :: y) .nil)
      dsimp only [sameLen2Body]
      refine exists_eval_ite bodies ρ .nil
        (exists_eval_isNil bodies ρ .nil
          (exists_eval_var_val bodies ρ .nil ⟨0, by simp⟩ (v := bx :: x) rfl))
        (fun h => by simp at h)
        (fun _ => exists_eval_ite bodies ρ .nil
          (exists_eval_isNil bodies ρ .nil
            (exists_eval_var_val bodies ρ .nil ⟨1, by simp⟩ (v := by' :: y) rfl))
          (fun h => by simp at h)
          (fun _ => exists_eval_cfCall2 bodies ρ .nil (idxSameLen2 Q D) rfl rfl rfl _ _
            (exists_eval_bargs_cons bodies ρ .nil
              (exists_eval_tl bodies ρ .nil
                (exists_eval_var_val bodies ρ .nil ⟨0, by simp⟩ (v := bx :: x) rfl))
              (exists_eval_bargs_cons bodies ρ .nil
                (exists_eval_tl bodies ρ .nil
                  (exists_eval_var_val bodies ρ .nil ⟨1, by simp⟩ (v := by' :: y) rfl))
                (exists_eval_bargs_nil bodies ρ .nil)))
            (by
              rw [hsame]
              dsimp only [evalCF2FnArgs]
              have hres : decide ((bx :: x).length = (by' :: y).length) = decide (x.length = y.length) := by
                simp
              rw [hres]
              exact ih)))

private theorem sim2_call_sameLen {Q D : Nat}
    (bodies : Sim2Bodies Q D)
    (hsame : bodies (idxSameLen2 Q D) = sameLen2Body Q D)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv (sim2Sig Q D) Δ)
    {a b : CF2Expr (sim2Sig Q D) Γ Δ .word} {va vb : Word}
    (ha : ∃ f, evalCF2Expr bodies f a ρ φ = some va)
    (hb : ∃ f, evalCF2Expr bodies f b ρ φ = some vb) :
    ∃ fuel, evalCF2Expr bodies fuel (cfSameLen2 a b) ρ φ = some (decide (va.length = vb.length)) :=
  exists_eval_cfCall2 bodies ρ φ (idxSameLen2 Q D) rfl rfl rfl _ _
    (exists_eval_bargs_cons bodies ρ φ ha
      (exists_eval_bargs_cons bodies ρ φ hb (exists_eval_bargs_nil bodies ρ φ)))
    (by rw [hsame]; exact sim2_sameLen_ex bodies hsame va vb)

private theorem sim2_lastNE_ex {Q D : Nat}
    (bodies : Sim2Bodies Q D)
    (hlast : bodies (idxLastNE2 Q D) = lastNE2Body Q D) :
    ∀ (cur : Word), 0 < cur.length → ∃ fuel,
      evalCF2Expr bodies fuel (lastNE2Body Q D) (.cons cur .nil) .nil =
        some (cur.drop (cur.length - 1))
  | [], h => by simp at h
  | [b], _ => ⟨4, rfl⟩
  | b₁ :: b₂ :: tl, _ => by
      have ih := sim2_lastNE_ex bodies hlast (b₂ :: tl) (by simp)
      let ρ : CFEnv [.word] := CFEnv.cons (b₁ :: b₂ :: tl) .nil
      dsimp only [lastNE2Body]
      refine exists_eval_ite bodies ρ .nil
        (exists_eval_isNil bodies ρ .nil
          (exists_eval_tl bodies ρ .nil
            (exists_eval_var_val bodies ρ .nil ⟨0, by simp⟩ (v := b₁ :: b₂ :: tl) rfl)))
        (fun h => by simp at h)
        (fun _ => exists_eval_cfCall2 bodies ρ .nil (idxLastNE2 Q D) rfl rfl rfl _ _
          (exists_eval_bargs_cons bodies ρ .nil
            (exists_eval_tl bodies ρ .nil
              (exists_eval_var_val bodies ρ .nil ⟨0, by simp⟩ (v := b₁ :: b₂ :: tl) rfl))
            (exists_eval_bargs_nil bodies ρ .nil))
          (by
            rw [hlast]
            dsimp only [evalCF2FnArgs]
            have hres : (b₁ :: b₂ :: tl).drop ((b₁ :: b₂ :: tl).length - 1) =
                (b₂ :: tl).drop ((b₂ :: tl).length - 1) := by
              simp [List.length_cons]
            rw [hres]
            exact ih))

private theorem sim2_call_lastNE {Q D : Nat}
    (bodies : Sim2Bodies Q D)
    (hlast : bodies (idxLastNE2 Q D) = lastNE2Body Q D)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv (sim2Sig Q D) Δ)
    {a : CF2Expr (sim2Sig Q D) Γ Δ .word} {va : Word} (hne : 0 < va.length)
    (ha : ∃ f, evalCF2Expr bodies f a ρ φ = some va) :
    ∃ fuel, evalCF2Expr bodies fuel (cfLastNE2 a) ρ φ = some (va.drop (va.length - 1)) :=
  exists_eval_cfCall2 bodies ρ φ (idxLastNE2 Q D) rfl rfl rfl _ _
    (exists_eval_bargs_cons bodies ρ φ ha (exists_eval_bargs_nil bodies ρ φ))
    (by rw [hlast]; exact sim2_lastNE_ex bodies hlast va hne)

private theorem sim2_prevSuf_ex {Q D : Nat}
    (bodies : Sim2Bodies Q D)
    (hsame : bodies (idxSameLen2 Q D) = sameLen2Body Q D)
    (hprev : bodies (idxPrevSuf2 Q D) = prevSuf2Body Q D)
    (w : Word) (d : Nat) (hd1 : 1 ≤ d) (hd : d < w.length) :
    ∀ (k j : Nat), j < d → d - j = k → ∃ fuel,
      evalCF2Expr bodies fuel (prevSuf2Body Q D)
        (.cons w (.cons (w.drop j) (.cons (w.drop d) .nil))) .nil = some (w.drop (d - 1))
  | 0, _, _, hk => by omega
  | 1, j, hj, hk => by
      have hjd : j = d - 1 := by omega
      subst hjd
      have hlen_eq : (w.drop (d - 1)).tail.length = (w.drop d).length := by
        rw [List.length_tail, List.length_drop, List.length_drop]; omega
      let ρ : CFEnv [.word, .word, .word] := CFEnv.cons w (.cons (w.drop (d - 1)) (.cons (w.drop d) .nil))
      dsimp only [prevSuf2Body]
      refine exists_eval_ite bodies ρ .nil
        (by
          have h := sim2_call_sameLen bodies hsame ρ .nil
            (exists_eval_tl bodies ρ .nil (exists_eval_var_val bodies ρ .nil ⟨1, by simp⟩ (v := w.drop (d - 1)) rfl))
            (exists_eval_var_val bodies ρ .nil ⟨2, by simp⟩ (v := w.drop d) rfl)
          rwa [decide_eq_true hlen_eq] at h)
        (fun _ => exists_eval_var_val bodies ρ .nil ⟨1, by simp⟩ (v := w.drop (d - 1)) rfl)
        (fun h => by simp at h)
  | k + 2, j, hj, hk => by
      have ih := sim2_prevSuf_ex bodies hsame hprev w d hd1 hd (k + 1) (j + 1) (by omega) (by omega)
      have htail_len : (w.drop j).tail.length ≠ (w.drop d).length := by
        rw [List.length_tail, List.length_drop, List.length_drop]; omega
      have hne_nil : (w.drop j).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff_ne_nil, List.length_drop]; omega
      let ρ : CFEnv [.word, .word, .word] := CFEnv.cons w (.cons (w.drop j) (.cons (w.drop d) .nil))
      dsimp only [prevSuf2Body]
      refine exists_eval_ite bodies ρ .nil
        (by
          have h := sim2_call_sameLen bodies hsame ρ .nil
            (exists_eval_tl bodies ρ .nil (exists_eval_var_val bodies ρ .nil ⟨1, by simp⟩ (v := w.drop j) rfl))
            (exists_eval_var_val bodies ρ .nil ⟨2, by simp⟩ (v := w.drop d) rfl)
          rwa [decide_eq_false htail_len] at h)
        (fun h => by simp at h)
        (fun _ => exists_eval_ite bodies ρ .nil
          (by
            have hnil := exists_eval_isNil bodies ρ .nil
              (exists_eval_var_val bodies ρ .nil ⟨1, by simp⟩ (v := w.drop j) rfl)
            rwa [hne_nil] at hnil)
          (fun h => by simp at h)
          (fun _ => exists_eval_cfCall2 bodies ρ .nil (idxPrevSuf2 Q D) rfl rfl rfl _ _
            (exists_eval_bargs_cons bodies ρ .nil (exists_eval_var_val bodies ρ .nil ⟨0, by simp⟩ (v := w) rfl)
              (exists_eval_bargs_cons bodies ρ .nil
                (exists_eval_tl bodies ρ .nil (exists_eval_var_val bodies ρ .nil ⟨1, by simp⟩ (v := w.drop j) rfl))
                (exists_eval_bargs_cons bodies ρ .nil
                  (exists_eval_var_val bodies ρ .nil ⟨2, by simp⟩ (v := w.drop d) rfl)
                  (exists_eval_bargs_nil bodies ρ .nil))))
            (by
              rw [hprev]
              dsimp only [evalCF2FnArgs]
              change ∃ fuel, evalCF2Expr bodies fuel (prevSuf2Body Q D)
                (.cons w (.cons (w.drop j).tail (.cons (w.drop d) .nil))) .nil = some (w.drop (d - 1))
              rw [List.tail_drop]
              exact ih)))

private theorem sim2_call_prevSuf {Q D : Nat}
    (bodies : Sim2Bodies Q D)
    (hsame : bodies (idxSameLen2 Q D) = sameLen2Body Q D)
    (hprev : bodies (idxPrevSuf2 Q D) = prevSuf2Body Q D)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv (sim2Sig Q D) Δ)
    {wExpr uExpr : CF2Expr (sim2Sig Q D) Γ Δ .word} {w u : Word}
    (hu : ValidDig2 w u) (hne : u.length ≠ w.length)
    (hw : ∃ f, evalCF2Expr bodies f wExpr ρ φ = some w)
    (huEv : ∃ f, evalCF2Expr bodies f uExpr ρ φ = some u) :
    ∃ fuel, evalCF2Expr bodies fuel (cfPrevSuf2 wExpr wExpr uExpr) ρ φ =
      some (w.drop (evalDig2 w u - 1)) := by
  rcases hu with ⟨d, hd, rfl⟩
  have hd1 : 1 ≤ d := by
    by_contra hc
    have hd0 : d = 0 := by omega
    subst hd0
    exact hne rfl
  have heq : evalDig2 w (w.drop d) = d := by
    dsimp only [evalDig2]; rw [List.length_drop]; omega
  rw [heq]
  exact exists_eval_cfCall2 bodies ρ φ (idxPrevSuf2 Q D) rfl rfl rfl _ _
    (exists_eval_bargs_cons bodies ρ φ hw
      (exists_eval_bargs_cons bodies ρ φ hw
        (exists_eval_bargs_cons bodies ρ φ huEv (exists_eval_bargs_nil bodies ρ φ))))
    (by
      rw [hprev]
      have h := sim2_prevSuf_ex bodies hsame hprev w d hd1 hd d 0 (by omega) (by omega)
      rw [List.drop_zero] at h
      exact h)

private theorem sim2_eval_isZeroPrefix2 {Q D : Nat}
    (bodies : Sim2Bodies Q D)
    (hsame : bodies (idxSameLen2 Q D) = sameLen2Body Q D)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv (sim2Sig Q D) Δ)
    {wExpr : CF2Expr (sim2Sig Q D) Γ Δ .word} {dsExpr : Fin D → CF2Expr (sim2Sig Q D) Γ Δ .word}
    {w : Word} {ds : Fin D → Word}
    (hw : ∃ f, evalCF2Expr bodies f wExpr ρ φ = some w)
    (hds : ∀ k : Fin D, ∃ f, evalCF2Expr bodies f (dsExpr k) ρ φ = some (ds k))
    (m : Nat) (hm : m ≤ D) :
    ∃ fuel, evalCF2Expr bodies fuel (cfIsZeroPrefix2 wExpr dsExpr m hm) ρ φ =
      some (decide (∀ j : Nat, (hj : j < m) → (ds ⟨j, lt_of_lt_of_le hj hm⟩).length = w.length)) := by
  dsimp only [cfIsZeroPrefix2]
  let es := (List.finRange m).map fun j => cfSameLen2 wExpr (dsExpr ⟨j.1, lt_of_lt_of_le j.2 hm⟩)
  let bs : Fin es.length → Bool := fun i =>
    decide (w.length = (ds ⟨i.1, lt_of_lt_of_le (by simpa [es] using i.2) hm⟩).length)
  have he : ∀ i : Fin es.length,
      ∃ fuel, evalCF2Expr bodies fuel (es.get i) ρ φ = some (bs i) := fun i => by
    have hi : i.1 < m := by simpa [es] using i.2
    have hget : es.get i = cfSameLen2 wExpr (dsExpr ⟨i.1, lt_of_lt_of_le hi hm⟩) := by
      simp [es]
    rw [hget]
    exact sim2_call_sameLen bodies hsame ρ φ hw (hds ⟨i.1, lt_of_lt_of_le hi hm⟩)
  have hAnd := exists_eval_cfAnd2 bodies ρ φ es bs he
  have hdec : (List.finRange es.length).all bs =
      decide (∀ j : Nat, (hj : j < m) → (ds ⟨j, lt_of_lt_of_le hj hm⟩).length = w.length) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies]
    constructor
    · intro h j hj
      have hi : j < es.length := by simp [es, hj]
      have hbj := of_decide_eq_true (h ⟨j, hi⟩)
      exact hbj.symm
    · intro h i
      have hi : i.1 < m := by simpa [es] using i.2
      exact decide_eq_true (h i.1 hi).symm
  rwa [← hdec]

private theorem sim2_eval_isZeroCtr2 {Q D : Nat}
    (bodies : Sim2Bodies Q D)
    (hsame : bodies (idxSameLen2 Q D) = sameLen2Body Q D)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv (sim2Sig Q D) Δ)
    {wExpr : CF2Expr (sim2Sig Q D) Γ Δ .word} {dsExpr : Fin D → CF2Expr (sim2Sig Q D) Γ Δ .word}
    {w : Word} {ds : Fin D → Word}
    (hw : ∃ f, evalCF2Expr bodies f wExpr ρ φ = some w)
    (hds : ∀ k : Fin D, ∃ f, evalCF2Expr bodies f (dsExpr k) ρ φ = some (ds k)) :
    ∃ fuel, evalCF2Expr bodies fuel (cfIsZeroCtr2 wExpr dsExpr) ρ φ =
      some (decide (∀ k : Fin D, (ds k).length = w.length)) := by
  have h := sim2_eval_isZeroPrefix2 bodies hsame ρ φ hw hds D le_rfl
  have heq : (∀ j (hj : j < D), (ds ⟨j, lt_of_lt_of_le hj le_rfl⟩).length = w.length) ↔
      (∀ k : Fin D, (ds k).length = w.length) :=
    ⟨fun h k => h k.1 k.2, fun h j hj => h ⟨j, hj⟩⟩
  rw [decide_eq_decide.mpr heq] at h
  exact h

private theorem sim2_eval_decDig2 {Q D : Nat}
    (bodies : Sim2Bodies Q D)
    (hsame : bodies (idxSameLen2 Q D) = sameLen2Body Q D)
    (hlast : bodies (idxLastNE2 Q D) = lastNE2Body Q D)
    (hprev : bodies (idxPrevSuf2 Q D) = prevSuf2Body Q D)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv (sim2Sig Q D) Δ)
    {wExpr : CF2Expr (sim2Sig Q D) Γ Δ .word} {dsExpr : Fin D → CF2Expr (sim2Sig Q D) Γ Δ .word}
    {w : Word} {ds : Fin D → Word} (hn : 2 ≤ w.length) (hvalid : ValidCtr2 w D ds)
    (hw : ∃ f, evalCF2Expr bodies f wExpr ρ φ = some w)
    (hds : ∀ k : Fin D, ∃ f, evalCF2Expr bodies f (dsExpr k) ρ φ = some (ds k))
    (k : Fin D) :
    ∃ fuel, evalCF2Expr bodies fuel (cfDecDig2 wExpr dsExpr k) ρ φ = some (decCtrDig2 w D ds k) := by
  dsimp only [cfDecDig2, decCtrDig2]
  refine exists_eval_ite bodies ρ φ
    (sim2_eval_isZeroPrefix2 bodies hsame ρ φ hw hds k.1 (Nat.le_of_lt k.2))
    (fun hpref => by
      have hpref' : ∀ j : Nat, (hj : j < k.1) → (ds ⟨j, lt_trans hj k.2⟩).length = w.length :=
        of_decide_eq_true hpref
      have hdec_pref : (if ∀ j : Nat, (hj : j < k.1) → (ds ⟨j, lt_trans hj k.2⟩).length = w.length
          then if (ds k).length = w.length then w.drop (w.length - 1)
               else w.drop (evalDig2 w (ds k) - 1)
          else ds k) =
          if (ds k).length = w.length then w.drop (w.length - 1)
          else w.drop (evalDig2 w (ds k) - 1) :=
        ite_true_val hpref'
      rw [hdec_pref]
      refine exists_eval_ite bodies ρ φ
        (sim2_call_sameLen bodies hsame ρ φ hw (hds k))
        (fun hlen => by
          have hlen' : (ds k).length = w.length := (of_decide_eq_true hlen).symm
          have hdec_eq : (if (ds k).length = w.length then w.drop (w.length - 1)
              else w.drop (evalDig2 w (ds k) - 1)) = w.drop (w.length - 1) := by
            simp [hlen']
          rw [hdec_eq]
          exact sim2_call_lastNE bodies hlast ρ φ (by omega) hw)
        (fun hlen => by
          have hlen' : (ds k).length ≠ w.length := fun h => by
            have := of_decide_eq_false hlen
            exact this h.symm
          have hdec_eq : (if (ds k).length = w.length then w.drop (w.length - 1)
              else w.drop (evalDig2 w (ds k) - 1)) = w.drop (evalDig2 w (ds k) - 1) := by
            simp [hlen']
          rw [hdec_eq]
          exact sim2_call_prevSuf bodies hsame hprev ρ φ (hvalid k) hlen' hw (hds k)))
    (fun hpref => by
      have hnp : ¬ (∀ j : Nat, (hj : j < k.1) → (ds ⟨j, lt_trans hj k.2⟩).length = w.length) :=
        of_decide_eq_false hpref
      have hdec_eq : (if ∀ j : Nat, (hj : j < k.1) → (ds ⟨j, lt_trans hj k.2⟩).length = w.length
          then if (ds k).length = w.length then w.drop (w.length - 1)
               else w.drop (evalDig2 w (ds k) - 1)
          else ds k) = ds k := by
        simp [hnp]
      rw [hdec_eq]
      exact hds k)

private theorem sim2_allLowerEq_ex {Q D : Nat}
    (bodies : Sim2Bodies Q D)
    (hsame : bodies (idxSameLen2 Q D) = sameLen2Body Q D)
    (hlast : bodies (idxLastNE2 Q D) = lastNE2Body Q D)
    (hprev : bodies (idxPrevSuf2 Q D) = prevSuf2Body Q D)
    (hall : bodies (idxAllLowerEq Q D) = allLowerEqBody Q D)
    (w : Word) (hn : 2 ≤ w.length) (target : Bool)
    (cl : CF2Closure (sim2Sig Q D) (expNat D)) (t : Nat)
    (hcl : ExpNatRep bodies w D cl t) :
    ∀ (m : Nat) (ds : Fin D → Word), ValidCtr2 w D ds → evalCtr2 w D ds = m →
      ∃ fuel, evalCF2Expr bodies fuel (allLowerEqBody Q D)
        (.cons target (.cons w (envOfFn2 D ds))) (.cons cl .nil) =
        some (decide (∀ j < m, Nat.testBit t j = target))
  | 0, ds, hvalid, hm => by
      have hz : ∀ k : Fin D, (ds k).length = w.length := (validCtr2_eq_zero_iff hvalid).mpr hm
      let ρ : CFEnv ([.bool, .word] ++ repWord D) := CFEnv.cons target (.cons w (envOfFn2 D ds))
      let φ : CF2ClosureEnv (sim2Sig Q D) [expNat D] := .cons cl .nil
      let wVar : CF2Expr (sim2Sig Q D) ([.bool, .word] ++ repWord D) [expNat D] .word := .var ⟨1, by simp⟩
      let dsVars : Fin D → CF2Expr (sim2Sig Q D) ([.bool, .word] ++ repWord D) [expNat D] .word :=
        fun k => cfCastExpr (getElem_cons2_repWord .bool .word D k.1 (by simp [repWord]))
          (.var ⟨k.1 + 2, by simp [repWord]⟩)
      have hw : ∃ f, evalCF2Expr bodies f wVar ρ φ = some w :=
        exists_eval_var_val bodies ρ φ ⟨1, by simp⟩ (v := w) rfl
      have hds : ∀ k : Fin D, ∃ f, evalCF2Expr bodies f (dsVars k) ρ φ = some (ds k) := by
        dsimp only [dsVars]
        intro k
        exact exists_eval_cfWordVar bodies ρ φ (k.1 + 2) (by simp [repWord])
          (getElem_cons2_repWord .bool .word D k.1 (by simp [repWord]))
          (envOfFn2_get_word D ds k (by simp [repWord]))
      have hall0 : ∀ j < 0, Nat.testBit t j = target := fun j hj => by omega
      rw [decide_eq_true hall0]
      have hcond := sim2_eval_isZeroCtr2 bodies hsame ρ φ hw hds
      rw [decide_eq_true hz] at hcond
      dsimp only [allLowerEqBody]
      refine exists_eval_ite bodies ρ φ hcond
        (fun _ => ⟨1, rfl⟩)
        (fun h => by cases h)
  | m + 1, ds, hvalid, hm => by
      let ρ : CFEnv ([.bool, .word] ++ repWord D) := CFEnv.cons target (.cons w (envOfFn2 D ds))
      let φ : CF2ClosureEnv (sim2Sig Q D) [expNat D] := .cons cl .nil
      have hnz : ¬ (∀ k : Fin D, (ds k).length = w.length) := fun h => by
        have := (validCtr2_eq_zero_iff hvalid).mp h
        omega
      let targetVar : CF2Expr (sim2Sig Q D) ([.bool, .word] ++ repWord D) [expNat D] .bool :=
        .var ⟨0, by simp⟩
      let wVar : CF2Expr (sim2Sig Q D) ([.bool, .word] ++ repWord D) [expNat D] .word :=
        .var ⟨1, by simp⟩
      let dsVars : Fin D → CF2Expr (sim2Sig Q D) ([.bool, .word] ++ repWord D) [expNat D] .word :=
        fun k => cfCastExpr (getElem_cons2_repWord .bool .word D k.1 (by simp [repWord]))
          (.var ⟨k.1 + 2, by simp [repWord]⟩)
      let dsPrev : Fin D → CF2Expr (sim2Sig Q D) ([.bool, .word] ++ repWord D) [expNat D] .word :=
        fun k => cfDecDig2 wVar dsVars k
      have hw : ∃ f, evalCF2Expr bodies f wVar ρ φ = some w :=
        exists_eval_var_val bodies ρ φ ⟨1, by simp⟩ (v := w) rfl
      have hds : ∀ k : Fin D, ∃ f, evalCF2Expr bodies f (dsVars k) ρ φ = some (ds k) := by
        dsimp only [dsVars]
        intro k
        exact exists_eval_cfWordVar bodies ρ φ (k.1 + 2) (by simp [repWord])
          (getElem_cons2_repWord .bool .word D k.1 (by simp [repWord]))
          (envOfFn2_get_word D ds k (by simp [repWord]))
      let ds' := decCtrDig2 w D ds
      have hvalid' : ValidCtr2 w D ds' := validCtr2_decCtrDig2 hn hvalid
      have hm' : evalCtr2 w D ds' = m := by
        have hpos : 0 < evalCtr2 w D ds := by omega
        rw [evalCtr2_decCtrDig2 w hn hvalid hpos, hm]; omega
      have hdecDig : ∀ k : Fin D,
          ∃ f, evalCF2Expr bodies f (dsPrev k) ρ φ = some (ds' k) :=
        fun k => sim2_eval_decDig2 bodies hsame hlast hprev ρ φ hn hvalid hw hds k
      have hbitm : ∃ f, evalCF2Expr bodies f (.applyFn ⟨0, by simp⟩ (mkRepArgs2 D dsPrev)) ρ φ =
          some (Nat.testBit t m) := by
        rcases hcl.2 ds' hvalid' with ⟨fcl, hfcl⟩
        rw [hm'] at hfcl
        exact exists_eval_applyFn bodies ρ φ ⟨0, by simp⟩ (mkRepArgs2 D dsPrev)
          (exists_eval_bargs_mkRep bodies ρ φ D dsPrev ds' hdecDig) ⟨fcl, hfcl⟩
      have ih := sim2_allLowerEq_ex bodies hsame hlast hprev hall w hn target cl t hcl m ds' hvalid' hm'
      have hcond := sim2_eval_isZeroCtr2 bodies hsame ρ φ hw hds
      rw [decide_eq_false hnz] at hcond
      dsimp only [allLowerEqBody]
      refine exists_eval_ite bodies ρ φ hcond
        (fun h => by cases h)
        (fun _ => exists_eval_ite bodies ρ φ
          (exists_eval_cfEqBool2 bodies ρ φ hbitm
            (exists_eval_var_val bodies ρ φ ⟨0, by simp⟩ (v := target) rfl))
          (fun heqm => by
            have hbm : Nat.testBit t m = target := beq_iff_eq.mp heqm
            have hiff : (∀ j < m, Nat.testBit t j = target) ↔
                (∀ j < m + 1, Nat.testBit t j = target) := by
              constructor
              · intro hj j hlt
                by_cases hjm : j = m
                · subst hjm; exact hbm
                · exact hj j (by omega)
              · intro hj j hlt; exact hj j (Nat.lt_succ_of_lt hlt)
            have hdec : decide (∀ j < m, Nat.testBit t j = target) =
                decide (∀ j < m + 1, Nat.testBit t j = target) := decide_eq_decide.mpr hiff
            rw [← hdec]
            exact exists_eval_cfCall2_body bodies ρ φ (idxAllLowerEq Q D) (allLowerEqBody Q D)
              rfl rfl rfl (.cons targetVar (.cons wVar (mkRepArgs2 D dsPrev)))
              (.passVar ⟨0, by simp⟩ .nil) (heq_of_eq hall)
              (exists_eval_bargs_cons bodies ρ φ
                (exists_eval_var_val bodies ρ φ ⟨0, by simp⟩ (v := target) rfl)
                (exists_eval_bargs_cons bodies ρ φ hw
                  (exists_eval_bargs_mkRep bodies ρ φ D dsPrev ds' hdecDig)))
              (by dsimp only [evalCF2FnArgs, CF2ClosureEnv.get]; exact ih))
          (fun hnem => by
            have hbm : Nat.testBit t m ≠ target := fun h => by
              rw [h, beq_self_eq_true] at hnem; cases hnem
            have hfa : ¬ (∀ j < m + 1, Nat.testBit t j = target) := fun h =>
              hbm (h m (Nat.lt_succ_self m))
            rw [decide_eq_false hfa]
            exact ⟨1, rfl⟩))

private theorem sim2_call_allLowerEq {Q D : Nat}
    (bodies : Sim2Bodies Q D)
    (hsame : bodies (idxSameLen2 Q D) = sameLen2Body Q D)
    (hlast : bodies (idxLastNE2 Q D) = lastNE2Body Q D)
    (hprev : bodies (idxPrevSuf2 Q D) = prevSuf2Body Q D)
    (hall : bodies (idxAllLowerEq Q D) = allLowerEqBody Q D)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv (sim2Sig Q D) Δ)
    {targetExpr : CF2Expr (sim2Sig Q D) Γ Δ .bool}
    {wExpr : CF2Expr (sim2Sig Q D) Γ Δ .word}
    {dsExpr : Fin D → CF2Expr (sim2Sig Q D) Γ Δ .word}
    (tArg : CF2FnArgs (sim2Sig Q D) Γ Δ [expNat D])
    {target : Bool} {w : Word} {ds : Fin D → Word} {t : Nat}
    (hn : 2 ≤ w.length) (hvalid : ValidCtr2 w D ds)
    (htarg : ∃ f, evalCF2Expr bodies f targetExpr ρ φ = some target)
    (hw : ∃ f, evalCF2Expr bodies f wExpr ρ φ = some w)
    (hds : ∀ k : Fin D, ∃ f, evalCF2Expr bodies f (dsExpr k) ρ φ = some (ds k))
    (hcl : ExpNatRep bodies w D (cf2EnvHead (evalCF2FnArgs tArg ρ φ)) t) :
    ∃ fuel, evalCF2Expr bodies fuel (cfAllLowerEq targetExpr wExpr dsExpr tArg) ρ φ =
      some (decide (∀ j < evalCtr2 w D ds, Nat.testBit t j = target)) := by
  have hcl_eq : evalCF2FnArgs tArg ρ φ = .cons (cf2EnvHead (evalCF2FnArgs tArg ρ φ)) .nil :=
    cf2ClosureEnv_eq_one _
  dsimp only [cfAllLowerEq]
  refine exists_eval_cfCall2_body bodies ρ φ (idxAllLowerEq Q D) (allLowerEqBody Q D)
    rfl rfl rfl (.cons targetExpr (.cons wExpr (mkRepArgs2 D dsExpr))) tArg (heq_of_eq hall)
    (exists_eval_bargs_cons bodies ρ φ htarg
      (exists_eval_bargs_cons bodies ρ φ hw (exists_eval_bargs_mkRep bodies ρ φ D dsExpr ds hds)))
    ?_
  rw [hcl_eq]
  exact sim2_allLowerEq_ex bodies hsame hlast hprev hall w hn target _ t hcl
    (evalCtr2 w D ds) ds hvalid rfl

private theorem sim2_expEq_ex {Q D : Nat}
    (bodies : Sim2Bodies Q D)
    (hsame : bodies (idxSameLen2 Q D) = sameLen2Body Q D)
    (hlast : bodies (idxLastNE2 Q D) = lastNE2Body Q D)
    (hprev : bodies (idxPrevSuf2 Q D) = prevSuf2Body Q D)
    (heqFn : bodies (idxExpEq Q D) = expEqBody Q D)
    (w : Word) (hn : 2 ≤ w.length)
    (cla clb : CF2Closure (sim2Sig Q D) (expNat D)) (a b : Nat)
    (ha : ExpNatRep bodies w D cla a) (hb : ExpNatRep bodies w D clb b) :
    ∀ (m : Nat) (ds : Fin D → Word), ValidCtr2 w D ds → evalCtr2 w D ds = m →
      ∃ fuel, evalCF2Expr bodies fuel (expEqBody Q D)
        (.cons w (envOfFn2 D ds)) (.cons cla (.cons clb .nil)) =
        some (decide (∀ j ≤ m, Nat.testBit a j = Nat.testBit b j))
  | 0, ds, hvalid, hm => by
      have hz : ∀ k : Fin D, (ds k).length = w.length := (validCtr2_eq_zero_iff hvalid).mpr hm
      let ρ : CFEnv ([.word] ++ repWord D) := CFEnv.cons w (envOfFn2 D ds)
      let φ : CF2ClosureEnv (sim2Sig Q D) [expNat D, expNat D] := .cons cla (.cons clb .nil)
      let wVar : CF2Expr (sim2Sig Q D) ([.word] ++ repWord D) [expNat D, expNat D] .word :=
        .var ⟨0, by simp⟩
      let dsVars : Fin D → CF2Expr (sim2Sig Q D) ([.word] ++ repWord D) [expNat D, expNat D] .word :=
        fun k => cfCastExpr (getElem_cons1_repWord .word D k.1 (by simp [repWord]))
          (.var ⟨k.1 + 1, by simp [repWord]⟩)
      have hw : ∃ f, evalCF2Expr bodies f wVar ρ φ = some w :=
        exists_eval_var_val bodies ρ φ ⟨0, by simp⟩ (v := w) rfl
      have hds : ∀ k : Fin D, ∃ f, evalCF2Expr bodies f (dsVars k) ρ φ = some (ds k) := by
        dsimp only [dsVars]
        intro k
        exact exists_eval_cfWordVar bodies ρ φ (k.1 + 1) (by simp [repWord])
          (getElem_cons1_repWord .word D k.1 (by simp [repWord]))
          (envOfFn2_get_word D ds k (by simp [repWord]))
      have hba : ∃ f, evalCF2Expr bodies f (.applyFn ⟨0, by simp⟩ (mkRepArgs2 D dsVars)) ρ φ =
          some (Nat.testBit a 0) := by
        rcases ha.2 ds hvalid with ⟨fa, hfa⟩
        rw [hm] at hfa
        exact exists_eval_applyFn bodies ρ φ ⟨0, by simp⟩ (mkRepArgs2 D dsVars)
          (exists_eval_bargs_mkRep bodies ρ φ D dsVars ds hds) ⟨fa, hfa⟩
      have hbb : ∃ f, evalCF2Expr bodies f (.applyFn ⟨1, by simp⟩ (mkRepArgs2 D dsVars)) ρ φ =
          some (Nat.testBit b 0) := by
        rcases hb.2 ds hvalid with ⟨fb, hfb⟩
        rw [hm] at hfb
        exact exists_eval_applyFn bodies ρ φ ⟨1, by simp⟩ (mkRepArgs2 D dsVars)
          (exists_eval_bargs_mkRep bodies ρ φ D dsVars ds hds) ⟨fb, hfb⟩
      have hcond := sim2_eval_isZeroCtr2 bodies hsame ρ φ hw hds
      rw [decide_eq_true hz] at hcond
      dsimp only [expEqBody]
      refine exists_eval_ite bodies ρ φ (exists_eval_cfEqBool2 bodies ρ φ hba hbb)
        (fun h0 => by
          have heq0 : Nat.testBit a 0 = Nat.testBit b 0 := beq_iff_eq.mp h0
          have hall0 : (∀ j ≤ 0, Nat.testBit a j = Nat.testBit b j) := fun j hj => by
            have : j = 0 := by omega
            subst this; exact heq0
          rw [decide_eq_true hall0]
          refine exists_eval_ite bodies ρ φ hcond
            (fun _ => ⟨1, rfl⟩)
            (fun h => by cases h))
        (fun h0 => by
          have hne0 : Nat.testBit a 0 ≠ Nat.testBit b 0 := fun h => by
            rw [h, beq_self_eq_true] at h0; cases h0
          have hfa : ¬ (∀ j ≤ 0, Nat.testBit a j = Nat.testBit b j) := fun h => hne0 (h 0 (le_refl 0))
          rw [decide_eq_false hfa]
          exact ⟨1, rfl⟩)
  | m + 1, ds, hvalid, hm => by
      let ρ : CFEnv ([.word] ++ repWord D) := CFEnv.cons w (envOfFn2 D ds)
      let φ : CF2ClosureEnv (sim2Sig Q D) [expNat D, expNat D] := .cons cla (.cons clb .nil)
      have hnz : ¬ (∀ k : Fin D, (ds k).length = w.length) := fun h => by
        have := (validCtr2_eq_zero_iff hvalid).mp h
        omega
      let wVar : CF2Expr (sim2Sig Q D) ([.word] ++ repWord D) [expNat D, expNat D] .word :=
        .var ⟨0, by simp⟩
      let dsVars : Fin D → CF2Expr (sim2Sig Q D) ([.word] ++ repWord D) [expNat D, expNat D] .word :=
        fun k => cfCastExpr (getElem_cons1_repWord .word D k.1 (by simp [repWord]))
          (.var ⟨k.1 + 1, by simp [repWord]⟩)
      let dsPrev : Fin D → CF2Expr (sim2Sig Q D) ([.word] ++ repWord D) [expNat D, expNat D] .word :=
        fun k => cfDecDig2 wVar dsVars k
      have hw : ∃ f, evalCF2Expr bodies f wVar ρ φ = some w :=
        exists_eval_var_val bodies ρ φ ⟨0, by simp⟩ (v := w) rfl
      have hds : ∀ k : Fin D, ∃ f, evalCF2Expr bodies f (dsVars k) ρ φ = some (ds k) := by
        dsimp only [dsVars]
        intro k
        exact exists_eval_cfWordVar bodies ρ φ (k.1 + 1) (by simp [repWord])
          (getElem_cons1_repWord .word D k.1 (by simp [repWord]))
          (envOfFn2_get_word D ds k (by simp [repWord]))
      have hba : ∃ f, evalCF2Expr bodies f (.applyFn ⟨0, by simp⟩ (mkRepArgs2 D dsVars)) ρ φ =
          some (Nat.testBit a (m + 1)) := by
        rcases ha.2 ds hvalid with ⟨fa, hfa⟩
        rw [hm] at hfa
        exact exists_eval_applyFn bodies ρ φ ⟨0, by simp⟩ (mkRepArgs2 D dsVars)
          (exists_eval_bargs_mkRep bodies ρ φ D dsVars ds hds) ⟨fa, hfa⟩
      have hbb : ∃ f, evalCF2Expr bodies f (.applyFn ⟨1, by simp⟩ (mkRepArgs2 D dsVars)) ρ φ =
          some (Nat.testBit b (m + 1)) := by
        rcases hb.2 ds hvalid with ⟨fb, hfb⟩
        rw [hm] at hfb
        exact exists_eval_applyFn bodies ρ φ ⟨1, by simp⟩ (mkRepArgs2 D dsVars)
          (exists_eval_bargs_mkRep bodies ρ φ D dsVars ds hds) ⟨fb, hfb⟩
      let ds' := decCtrDig2 w D ds
      have hvalid' : ValidCtr2 w D ds' := validCtr2_decCtrDig2 hn hvalid
      have hm' : evalCtr2 w D ds' = m := by
        have hpos : 0 < evalCtr2 w D ds := by omega
        rw [evalCtr2_decCtrDig2 w hn hvalid hpos, hm]; omega
      have hdecDig : ∀ k : Fin D,
          ∃ f, evalCF2Expr bodies f (dsPrev k) ρ φ = some (ds' k) :=
        fun k => sim2_eval_decDig2 bodies hsame hlast hprev ρ φ hn hvalid hw hds k
      have ih := sim2_expEq_ex bodies hsame hlast hprev heqFn w hn cla clb a b ha hb m ds' hvalid' hm'
      have hcond := sim2_eval_isZeroCtr2 bodies hsame ρ φ hw hds
      rw [decide_eq_false hnz] at hcond
      dsimp only [expEqBody]
      refine exists_eval_ite bodies ρ φ (exists_eval_cfEqBool2 bodies ρ φ hba hbb)
        (fun hm1 => by
          have heqm1 : Nat.testBit a (m + 1) = Nat.testBit b (m + 1) := beq_iff_eq.mp hm1
          refine exists_eval_ite bodies ρ φ hcond
            (fun h => by cases h)
            (fun _ => by
              have hiff : (∀ j ≤ m, Nat.testBit a j = Nat.testBit b j) ↔
                  (∀ j ≤ m + 1, Nat.testBit a j = Nat.testBit b j) := by
                constructor
                · intro hj j hle
                  by_cases hjm : j = m + 1
                  · subst hjm; exact heqm1
                  · exact hj j (by omega)
                · intro hj j hle; exact hj j (Nat.le_succ_of_le hle)
              have hdec : decide (∀ j ≤ m, Nat.testBit a j = Nat.testBit b j) =
                  decide (∀ j ≤ m + 1, Nat.testBit a j = Nat.testBit b j) := decide_eq_decide.mpr hiff
              rw [← hdec]
              exact exists_eval_cfCall2_body bodies ρ φ (idxExpEq Q D) (expEqBody Q D) rfl rfl rfl
                (.cons wVar (mkRepArgs2 D dsPrev)) (.passVar ⟨0, by simp⟩ (.passVar ⟨1, by simp⟩ .nil))
                (heq_of_eq heqFn)
                (exists_eval_bargs_cons bodies ρ φ hw (exists_eval_bargs_mkRep bodies ρ φ D dsPrev ds' hdecDig))
                (by dsimp only [evalCF2FnArgs, CF2ClosureEnv.get]; exact ih)))
        (fun hm1 => by
          have hnem1 : Nat.testBit a (m + 1) ≠ Nat.testBit b (m + 1) := fun h => by
            rw [h, beq_self_eq_true] at hm1; cases hm1
          have hfa : ¬ (∀ j ≤ m + 1, Nat.testBit a j = Nat.testBit b j) := fun h =>
            hnem1 (h (m + 1) (le_refl _))
          rw [decide_eq_false hfa]
          exact ⟨1, rfl⟩)

private theorem sim2_call_expEq_max {Q D : Nat}
    (bodies : Sim2Bodies Q D)
    (hsame : bodies (idxSameLen2 Q D) = sameLen2Body Q D)
    (hlast : bodies (idxLastNE2 Q D) = lastNE2Body Q D)
    (hprev : bodies (idxPrevSuf2 Q D) = prevSuf2Body Q D)
    (heqFn : bodies (idxExpEq Q D) = expEqBody Q D)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv (sim2Sig Q D) Δ)
    {wExpr : CF2Expr (sim2Sig Q D) Γ Δ .word}
    (fargs : CF2FnArgs (sim2Sig Q D) Γ Δ [expNat D, expNat D])
    {w : Word} {a b : Nat} (hn : 2 ≤ w.length)
    (hw : ∃ f, evalCF2Expr bodies f wExpr ρ φ = some w)
    (ha : ExpNatRep bodies w D (cf2EnvHead (evalCF2FnArgs fargs ρ φ)) a)
    (hb : ExpNatRep bodies w D (cf2EnvHead (cf2EnvTail (evalCF2FnArgs fargs ρ φ))) b) :
    ∃ fuel, evalCF2Expr bodies fuel
      (cfExpEq wExpr (fun _ => cfLastNE2 wExpr) fargs) ρ φ = some (decide (a = b)) := by
  have hφ_eq : evalCF2FnArgs fargs ρ φ =
      .cons (cf2EnvHead (evalCF2FnArgs fargs ρ φ))
        (.cons (cf2EnvHead (cf2EnvTail (evalCF2FnArgs fargs ρ φ))) .nil) :=
    cf2ClosureEnv_eq_two _
  let maxDs : Fin D → Word := fun _ => w.drop (w.length - 1)
  have hvalid : ValidCtr2 w D maxDs := validCtr2_max hn D
  have hmax : evalCtr2 w D maxDs = w.length ^ D - 1 := evalCtr2_max w hn D
  have hpowPos : 1 ≤ w.length ^ D := Nat.one_le_pow _ _ (by omega)
  have heq := sim2_expEq_ex bodies hsame hlast hprev heqFn w hn
    (cf2EnvHead (evalCF2FnArgs fargs ρ φ)) (cf2EnvHead (cf2EnvTail (evalCF2FnArgs fargs ρ φ))) a b
    ha hb (w.length ^ D - 1) maxDs hvalid hmax
  have hiff : (∀ j ≤ w.length ^ D - 1, Nat.testBit a j = Nat.testBit b j) ↔ a = b := by
    have hlt_iff : (∀ j ≤ w.length ^ D - 1, Nat.testBit a j = Nat.testBit b j) ↔
        (∀ j < w.length ^ D, Nat.testBit a j = Nat.testBit b j) := by
      constructor
      · intro h j hj; exact h j (by omega)
      · intro h j hj; exact h j (by omega)
    exact hlt_iff.trans (nat_eq_of_testBit_lt ha.1 hb.1)
  rw [decide_eq_decide.mpr hiff] at heq
  dsimp only [cfExpEq]
  refine exists_eval_cfCall2_body bodies ρ φ (idxExpEq Q D) (expEqBody Q D) rfl rfl rfl
    (.cons wExpr (mkRepArgs2 D (fun _ => cfLastNE2 wExpr))) fargs (heq_of_eq heqFn)
    (exists_eval_bargs_cons bodies ρ φ hw
      (exists_eval_bargs_mkRep bodies ρ φ D (fun _ => cfLastNE2 wExpr) maxDs (fun _ =>
        sim2_call_lastNE bodies hlast ρ φ (by omega) hw)))
    ?_
  rw [hφ_eq]; exact heq

private theorem sim2_call_expIsZero {Q D : Nat}
    (bodies : Sim2Bodies Q D)
    (hsame : bodies (idxSameLen2 Q D) = sameLen2Body Q D)
    (hlast : bodies (idxLastNE2 Q D) = lastNE2Body Q D)
    (hprev : bodies (idxPrevSuf2 Q D) = prevSuf2Body Q D)
    (hall : bodies (idxAllLowerEq Q D) = allLowerEqBody Q D)
    (hiz : bodies (idxExpIsZero Q D) = expIsZeroBody Q D)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv (sim2Sig Q D) Δ)
    {wExpr : CF2Expr (sim2Sig Q D) Γ Δ .word}
    (tArg : CF2FnArgs (sim2Sig Q D) Γ Δ [expNat D])
    {w : Word} {t : Nat} (hn : 2 ≤ w.length)
    (hw : ∃ f, evalCF2Expr bodies f wExpr ρ φ = some w)
    (ht : ExpNatRep bodies w D (cf2EnvHead (evalCF2FnArgs tArg ρ φ)) t) :
    ∃ fuel, evalCF2Expr bodies fuel (cfExpIsZero wExpr tArg) ρ φ = some (decide (t = 0)) := by
  have hφ_eq : evalCF2FnArgs tArg ρ φ = .cons (cf2EnvHead (evalCF2FnArgs tArg ρ φ)) .nil :=
    cf2ClosureEnv_eq_one _
  let maxDs : Fin D → Word := fun _ => w.drop (w.length - 1)
  have hvalid : ValidCtr2 w D maxDs := validCtr2_max hn D
  have hmax : evalCtr2 w D maxDs = w.length ^ D - 1 := evalCtr2_max w hn D
  have hpowPos : 1 ≤ w.length ^ D := Nat.one_le_pow _ _ (by omega)
  dsimp only [cfExpIsZero]
  refine exists_eval_cfCall2_body bodies ρ φ (idxExpIsZero Q D) (expIsZeroBody Q D) rfl rfl rfl
    (.cons wExpr .nil) tArg (heq_of_eq hiz)
    (exists_eval_bargs_cons bodies ρ φ hw (exists_eval_bargs_nil bodies ρ φ))
    ?_
  rw [hφ_eq]
  let ρ0 : CFEnv [.word] := CFEnv.cons w .nil
  let φ0 : CF2ClosureEnv (sim2Sig Q D) [expNat D] := .cons (cf2EnvHead (evalCF2FnArgs tArg ρ φ)) .nil
  let wVar0 : CF2Expr (sim2Sig Q D) [.word] [expNat D] .word := .var ⟨0, by simp⟩
  let maxDsExpr : Fin D → CF2Expr (sim2Sig Q D) [.word] [expNat D] .word := fun _ => cfLastNE2 wVar0
  have hw0 : ∃ f, evalCF2Expr bodies f wVar0 ρ0 φ0 = some w :=
    exists_eval_var_val bodies ρ0 φ0 ⟨0, by simp⟩ (v := w) rfl
  have hmax0 : ∀ k : Fin D, ∃ f, evalCF2Expr bodies f (maxDsExpr k) ρ0 φ0 =
      some (maxDs k) := fun _ => sim2_call_lastNE bodies hlast ρ0 φ0 (by omega) hw0
  have htop : ∃ f, evalCF2Expr bodies f (.applyFn ⟨0, by simp⟩ (mkRepArgs2 D maxDsExpr)) ρ0 φ0 =
      some (Nat.testBit t (w.length ^ D - 1)) := by
    rcases ht.2 maxDs hvalid with ⟨ft, hft⟩
    rw [hmax] at hft
    exact exists_eval_applyFn bodies ρ0 φ0 ⟨0, by simp⟩ (mkRepArgs2 D maxDsExpr)
      (exists_eval_bargs_mkRep bodies ρ0 φ0 D maxDsExpr maxDs hmax0) ⟨ft, hft⟩
  dsimp only [expIsZeroBody]
  refine exists_eval_ite bodies ρ0 φ0 htop
    (fun h1 => by
      have hne0 : t ≠ 0 := fun ht0 => by subst ht0; simp at h1
      rw [decide_eq_false hne0]
      exact ⟨1, rfl⟩)
    (fun h0 => by
      have hcall := sim2_call_allLowerEq bodies hsame hlast hprev hall ρ0 φ0
        (.passVar ⟨0, by simp⟩ .nil) hn hvalid (exists_eval_boolLit bodies ρ0 φ0 false) hw0 hmax0
        (by dsimp only [evalCF2FnArgs, cf2EnvHead, CF2ClosureEnv.get]; exact ht)
      rw [hmax] at hcall
      have hiff : (∀ j < w.length ^ D - 1, Nat.testBit t j = false) ↔ t = 0 := by
        constructor
        · intro hlt
          have h0pow := nat_eq_of_testBit_lt ht.1 (Nat.pow_pos (by omega : 0 < 2))
          refine (h0pow).mp fun i hi => ?_
          rw [Nat.zero_testBit]
          by_cases him : i = w.length ^ D - 1
          · subst him; exact h0
          · exact hlt i (by omega)
        · intro ht0 j _; subst ht0; simp
      have hdec : decide (∀ j < w.length ^ D - 1, Nat.testBit t j = false) =
          decide (t = 0) := decide_eq_decide.mpr hiff
      rw [hdec] at hcall
      exact hcall)

private theorem expNatRep_zero {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ) (w : Word)
    (D : Nat) :
    ExpNatRep bodies w D (.mk (.boolLit false : CF2Expr sig (repWord D ++ Γ) Δ .bool) ρ φ) 0 := by
  refine ⟨Nat.pow_pos (by omega : 0 < 2), fun ds _ => ⟨1, ?_⟩⟩
  simp [evalCF2Closure, evalCF2Expr]

private theorem expNatRep_max {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ) (w : Word)
    (D : Nat) :
    ExpNatRep bodies w D (.mk (.boolLit true : CF2Expr sig (repWord D ++ Γ) Δ .bool) ρ φ)
      (2 ^ (w.length ^ D) - 1) := by
  refine ⟨Nat.sub_lt (Nat.pow_pos (by omega : 0 < 2)) (by omega), fun ds hds => ⟨1, ?_⟩⟩
  have hlt := evalCtr2_lt_pow w D ds hds
  have hbit : Nat.testBit (2 ^ (w.length ^ D) - 1) (evalCtr2 w D ds) = true := by
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hlt
  simp [evalCF2Closure, evalCF2Expr, hbit]

private theorem exists_eval_cfApplyCast {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ)
    (k : Fin Δ.length) {fty : CF1Ty} (hk : GetElem.getElem Δ k.1 k.2 = fty)
    (bargs : CF2BaseArgs sig Γ Δ fty.args)
    {bvals : CFEnv fty.args} {v : fty.ret.denote}
    (hb : ∃ f, evalCF2BaseArgs bodies f bargs ρ φ = some bvals)
    (hcl : ∃ f, evalCF2Closure bodies f (hk ▸ φ.get k) bvals = some v) :
    ∃ fuel, evalCF2Expr bodies fuel (cfApplyCast k hk bargs) ρ φ = some v := by
  cases hk
  exact exists_eval_applyFn bodies ρ φ k bargs hb hcl

private theorem evalCF2FnArgs_cfPassOneCast_head {sig : CF2Sig} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ) (k : Fin Δ.length) {fty : CF1Ty}
    (hk : GetElem.getElem Δ k.1 k.2 = fty) :
    cf2EnvHead (evalCF2FnArgs (cfPassOneCast k hk) ρ φ) = hk ▸ φ.get k := by
  cases hk; rfl

private theorem expNatRep_stepLam_gen {Q D : Nat}
    (bodies : Sim2Bodies Q D)
    (hsame : bodies (idxSameLen2 Q D) = sameLen2Body Q D)
    (hlast : bodies (idxLastNE2 Q D) = lastNE2Body Q D)
    (hprev : bodies (idxPrevSuf2 Q D) = prevSuf2Body Q D)
    (hall : bodies (idxAllLowerEq Q D) = allLowerEqBody Q D)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv (sim2Sig Q D) Δ)
    (w : Word) (hn : 2 ≤ w.length) (wIdx : Fin Γ.length)
    (hw : GetElem.getElem Γ wIdx.1 wIdx.2 = .word)
    (hwVal : HEq (ρ.get wIdx) w)
    (tIdx : Fin Δ.length) (ht : GetElem.getElem Δ tIdx.1 tIdx.2 = expNat D)
    (target : Bool) {t out : Nat} (hout : out < 2 ^ (w.length ^ D))
    (hxor : ∀ i, Nat.testBit out i =
      xor (Nat.testBit t i) (decide (∀ j < i, Nat.testBit t j = target)))
    (htRep : ExpNatRep bodies w D (ht ▸ φ.get tIdx) t) :
    ExpNatRep bodies w D (.mk (cfShiftLam target wIdx hw tIdx ht) ρ φ) out := by
  refine ⟨hout, fun ds hds => ?_⟩
  let ρ' : CFEnv (repWord D ++ Γ) := cfEnvAppend (envOfFn2 D ds) ρ
  have hw' : ∃ f, evalCF2Expr bodies f
      (repWord_append_get_right D wIdx.1 (by simp [repWord]) wIdx.2 hw ▸
        CF2Expr.var ⟨D + wIdx.1, by simp [repWord]⟩)
      ρ' φ = some w := by
    have h1a := cfEnvAppend_repWord_get_right (envOfFn2 D ds) ρ wIdx (by simp [repWord])
    exact exists_eval_cfWordVar bodies ρ' φ (D + wIdx.1) (by simp [repWord])
      (repWord_append_get_right D wIdx.1 (by simp [repWord]) wIdx.2 hw) (h1a.trans hwVal)
  have hds' : ∀ k : Fin D, ∃ f, evalCF2Expr bodies f
      (repWord_append_get_left (Γ := Γ) D k.1 (by simp [repWord]; exact Nat.lt_add_right _ k.2) k.2 ▸
        CF2Expr.var ⟨k.1, by simp [repWord]; exact Nat.lt_add_right _ k.2⟩)
      ρ' φ = some (ds k) := fun k => by
    have h1 := cfEnvAppend_get_left (envOfFn2 D ds) ρ k.1 (by simp [repWord])
      (by simp [repWord]; exact Nat.lt_add_right _ k.2)
    have h2 := envOfFn2_get_word D ds k (by simp [repWord])
    exact exists_eval_cfWordVar bodies ρ' φ k.1 (by simp [repWord]; exact Nat.lt_add_right _ k.2)
      (repWord_append_get_left (Γ := Γ) D k.1 (by simp [repWord]; exact Nat.lt_add_right _ k.2) k.2)
      (h1.trans h2)
  let dsVars : Fin D → CF2Expr (sim2Sig Q D) (repWord D ++ Γ) Δ .word := fun k =>
    cfCastExpr (repWord_append_get_left (Γ := Γ) D k.1 (by simp [repWord]; exact Nat.lt_add_right _ k.2) k.2)
      (.var ⟨k.1, by simp [repWord]; exact Nat.lt_add_right _ k.2⟩)
  have happ : ∃ f, evalCF2Expr bodies f (cfApplyCast tIdx ht (mkRepArgs2 D dsVars)) ρ' φ =
      some (Nat.testBit t (evalCtr2 w D ds)) :=
    exists_eval_cfApplyCast bodies ρ' φ tIdx ht (mkRepArgs2 D dsVars)
      (exists_eval_bargs_mkRep bodies ρ' φ D dsVars ds hds') (htRep.2 ds hds)
  have hlow := sim2_call_allLowerEq bodies hsame hlast hprev hall ρ' φ
    (cfPassOneCast tIdx ht) hn hds (exists_eval_boolLit bodies ρ' φ target) hw' hds'
    (by rw [evalCF2FnArgs_cfPassOneCast_head ρ' φ tIdx ht]; exact htRep)
  rw [hxor (evalCtr2 w D ds)]
  exact exists_eval_cfXor2 bodies ρ' φ happ hlow

private theorem expNatRep_stepLam_dec {Q D : Nat}
    (bodies : Sim2Bodies Q D)
    (hsame : bodies (idxSameLen2 Q D) = sameLen2Body Q D)
    (hlast : bodies (idxLastNE2 Q D) = lastNE2Body Q D)
    (hprev : bodies (idxPrevSuf2 Q D) = prevSuf2Body Q D)
    (hall : bodies (idxAllLowerEq Q D) = allLowerEqBody Q D)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv (sim2Sig Q D) Δ)
    (w : Word) (hn : 2 ≤ w.length) (wIdx : Fin Γ.length)
    (hw : GetElem.getElem Γ wIdx.1 wIdx.2 = .word)
    (hwVal : HEq (ρ.get wIdx) w)
    (tIdx : Fin Δ.length) (ht : GetElem.getElem Δ tIdx.1 tIdx.2 = expNat D) {t : Nat} (htPos : 0 < t)
    (htRep : ExpNatRep bodies w D (ht ▸ φ.get tIdx) t) :
    ExpNatRep bodies w D (.mk (cfShiftLam false wIdx hw tIdx ht) ρ φ) (t - 1) :=
  expNatRep_stepLam_gen bodies hsame hlast hprev hall ρ φ w hn wIdx hw hwVal tIdx ht false
    (lt_of_le_of_lt (Nat.sub_le t 1) htRep.1) (nat_testBit_dec_eq htPos) htRep

private theorem expNatRep_stepLam_inc {Q D : Nat}
    (bodies : Sim2Bodies Q D)
    (hsame : bodies (idxSameLen2 Q D) = sameLen2Body Q D)
    (hlast : bodies (idxLastNE2 Q D) = lastNE2Body Q D)
    (hprev : bodies (idxPrevSuf2 Q D) = prevSuf2Body Q D)
    (hall : bodies (idxAllLowerEq Q D) = allLowerEqBody Q D)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv (sim2Sig Q D) Δ)
    (w : Word) (hn : 2 ≤ w.length) (wIdx : Fin Γ.length)
    (hw : GetElem.getElem Γ wIdx.1 wIdx.2 = .word)
    (hwVal : HEq (ρ.get wIdx) w)
    (tIdx : Fin Δ.length) (ht : GetElem.getElem Δ tIdx.1 tIdx.2 = expNat D)
    {t : Nat} (htLt : t + 1 < 2 ^ (w.length ^ D))
    (htRep : ExpNatRep bodies w D (ht ▸ φ.get tIdx) t) :
    ExpNatRep bodies w D (.mk (cfShiftLam true wIdx hw tIdx ht) ρ φ) (t + 1) :=
  expNatRep_stepLam_gen bodies hsame hlast hprev hall ρ φ w hn wIdx hw hwVal tIdx ht true
    htLt (nat_testBit_inc_eq t) htRep

private theorem sim2_readInitSym_ex {Q D : Nat}
    (bodies : Sim2Bodies Q D)
    (hsame : bodies (idxSameLen2 Q D) = sameLen2Body Q D)
    (hlast : bodies (idxLastNE2 Q D) = lastNE2Body Q D)
    (hprev : bodies (idxPrevSuf2 Q D) = prevSuf2Body Q D)
    (hall : bodies (idxAllLowerEq Q D) = allLowerEqBody Q D)
    (heqFn : bodies (idxExpEq Q D) = expEqBody Q D)
    (hri : bodies (idxReadInitSym Q D) = readInitSymBody Q D)
    (hD : 2 ≤ D) (wantBit : Bool) (w : Word) (hn : 2 ≤ w.length)
    (clP : CF2Closure (sim2Sig Q D) (expNat D)) (pNat : Nat)
    (hpRep : ExpNatRep bodies w D clP pNat) :
    ∀ (rem : Word) (k : Nat), w.length = k + rem.length → rem = w.drop k →
      ∀ (clC : CF2Closure (sim2Sig Q D) (expNat D)), ExpNatRep bodies w D clC k →
      ∃ fuel, evalCF2Expr bodies fuel (readInitSymBody Q D)
        (.cons wantBit (.cons w (.cons rem .nil))) (.cons clP (.cons clC .nil)) =
        some (if pNat < w.length ∧ k ≤ pNat then (if wantBit then w.getD pNat false else true)
              else false)
  | [], k, hk, _, clC, _ => by
      have hk_eq : k = w.length := by simp at hk; omega
      have hres : (if pNat < w.length ∧ k ≤ pNat then (if wantBit then w.getD pNat false else true)
          else false) = false := by
        by_cases hc : pNat < w.length ∧ k ≤ pNat
        · exfalso; omega
        · simp [hc]
      rw [hres]
      let ρ : CFEnv [.bool, .word, .word] := CFEnv.cons wantBit (.cons w (.cons ([] : Word) .nil))
      let φ : CF2ClosureEnv (sim2Sig Q D) [expNat D, expNat D] := .cons clP (.cons clC .nil)
      dsimp only [readInitSymBody]
      refine exists_eval_ite bodies ρ φ
        (exists_eval_isNil bodies ρ φ
          (exists_eval_var_val bodies ρ φ ⟨2, by simp⟩ (v := ([] : Word)) rfl))
        (fun _ => ⟨1, rfl⟩)
        (fun h => by dsimp [List.isEmpty] at h; cases h)
  | b :: rem', k, hk, hrem, clC, hcRep => by
      let ρ : CFEnv [.bool, .word, .word] := CFEnv.cons wantBit (.cons w (.cons (b :: rem') .nil))
      let φ : CF2ClosureEnv (sim2Sig Q D) [expNat D, expNat D] := .cons clP (.cons clC .nil)
      let wantVar : CF2Expr (sim2Sig Q D) [.bool, .word, .word] [expNat D, expNat D] .bool :=
        .var ⟨0, by simp⟩
      let wVar : CF2Expr (sim2Sig Q D) [.bool, .word, .word] [expNat D, expNat D] .word :=
        .var ⟨1, by simp⟩
      let remVar : CF2Expr (sim2Sig Q D) [.bool, .word, .word] [expNat D, expNat D] .word :=
        .var ⟨2, by simp⟩
      have hkl : k < w.length := by simp at hk; omega
      have hdrop : rem' = w.drop (k + 1) := by
        have htl := congrArg List.tail hrem
        simpa [List.tail_drop] using htl
      have hb_eq : b = w.getD k false := by
        have h0 := congrArg (fun l => List.getD l 0 false) hrem
        simpa [List.getD, List.getElem?_drop, add_zero] using h0
      dsimp only [readInitSymBody]
      refine exists_eval_ite bodies ρ φ
        (exists_eval_isNil bodies ρ φ
          (exists_eval_var_val bodies ρ φ ⟨2, by simp⟩ (v := b :: rem') rfl))
        (fun h => by simp at h)
        (fun _ => exists_eval_ite bodies ρ φ
          (sim2_call_expEq_max bodies hsame hlast hprev heqFn ρ φ
            (.passVar ⟨0, by simp⟩ (.passVar ⟨1, by simp⟩ .nil)) hn
            (exists_eval_var_val bodies ρ φ ⟨1, by simp⟩ (v := w) rfl)
            (by dsimp only [evalCF2FnArgs, cf2EnvHead, CF2ClosureEnv.get]; exact hpRep)
            (by dsimp only [evalCF2FnArgs, cf2EnvHead, cf2EnvTail, CF2ClosureEnv.get]; exact hcRep))
          (fun heqp => by
            have hp_eq : pNat = k := of_decide_eq_true heqp
            rw [hp_eq]
            have hres : (if k < w.length ∧ k ≤ k then (if wantBit then w.getD k false else true)
                else false) = (if wantBit then b else true) := by
              simp only [hkl, le_refl, and_self, ↓reduceIte, hb_eq]
            rw [hres]
            exact exists_eval_ite bodies ρ φ
              (exists_eval_var_val bodies ρ φ ⟨0, by simp⟩ (v := wantBit) rfl)
              (fun hw1 => by
                subst hw1
                simpa [hb_eq] using exists_eval_hd bodies ρ φ
                  (exists_eval_var_val bodies ρ φ ⟨2, by simp⟩ (v := b :: rem') rfl))
              (fun hw0 => by subst hw0; exact ⟨1, rfl⟩))
          (fun hnep => by
            have hp_ne : pNat ≠ k := of_decide_eq_false hnep
            have hpow_lt : w.length < w.length ^ D := by
              calc w.length < w.length * w.length := by nlinarith
                _ = w.length ^ 2 := (Nat.pow_two w.length).symm
                _ ≤ w.length ^ D := Nat.pow_le_pow_right (by omega) hD
            have hk1_lt : k + 1 < 2 ^ (w.length ^ D) := by
              have hle1 : k + 1 ≤ w.length := by simp at hk; omega
              exact lt_of_le_of_lt hle1 (lt_trans hpow_lt Nat.lt_two_pow_self)
            have hincRep := expNatRep_stepLam_inc bodies hsame hlast hprev hall ρ φ w hn
              ⟨1, by simp⟩ rfl HEq.rfl ⟨1, by simp⟩ rfl hk1_lt hcRep
            have ih := sim2_readInitSym_ex bodies hsame hlast hprev hall heqFn hri hD wantBit w hn
              clP pNat hpRep rem' (k + 1) (by simp at hk ⊢; omega) hdrop
              (.mk (cfShiftLam true ⟨1, by simp⟩ rfl ⟨1, by simp⟩ rfl) ρ φ) hincRep
            have hres : (if pNat < w.length ∧ k + 1 ≤ pNat then
                (if wantBit then w.getD pNat false else true) else false) =
                (if pNat < w.length ∧ k ≤ pNat then
                (if wantBit then w.getD pNat false else true) else false) := by
              by_cases h1 : pNat < w.length
              · by_cases h2 : k + 1 ≤ pNat
                · have h3 : k ≤ pNat := by omega
                  simp [h1, h2, h3]
                · have h3 : ¬ (k ≤ pNat) := by omega
                  simp [h1, h2, h3]
              · simp [h1]
            rw [← hres]
            exact exists_eval_cfCall2_body bodies ρ φ (idxReadInitSym Q D) (readInitSymBody Q D)
              rfl rfl rfl (.cons wantVar (.cons wVar (.cons (.tl remVar) .nil)))
              (.passVar ⟨0, by simp⟩ (cfStepLam true ⟨1, by simp⟩ rfl ⟨1, by simp⟩ rfl .nil))
              (heq_of_eq hri)
              (exists_eval_bargs_cons bodies ρ φ
                (exists_eval_var_val bodies ρ φ ⟨0, by simp⟩ (v := wantBit) rfl)
                (exists_eval_bargs_cons bodies ρ φ
                  (exists_eval_var_val bodies ρ φ ⟨1, by simp⟩ (v := w) rfl)
                  (exists_eval_bargs_cons bodies ρ φ
                    (exists_eval_tl bodies ρ φ
                      (exists_eval_var_val bodies ρ φ ⟨2, by simp⟩ (v := b :: rem') rfl))
                    (exists_eval_bargs_nil bodies ρ φ))))
              (by
                dsimp only [evalCF2FnArgs, CF2ClosureEnv.get]
                exact ih)))

end Helpers

/-! ## Section 4: Full `EXPTIME` Simulation (`sim2Prog`, `EXPTIME ⊆ CF₂`, and `CF₂ = EXPTIME`) -/

section Simulation

-- Combine two Boolean `CF2Expr` terms conjunctively without duplicating subexpressions.
private def cfAndTwo {sig : CF2Sig} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (a b : CF2Expr sig Γ Δ .bool) : CF2Expr sig Γ Δ .bool :=
  .ite a b (.boolLit false)

-- Evaluate conjunctive `cfAndTwo` under existential fuel.
private theorem exists_eval_cfAndTwo {sig : CF2Sig}
    (bodies : (f : Fin sig.length) → CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ)
    {a b : CF2Expr sig Γ Δ .bool} {va vb : Bool}
    (ha : ∃ f, evalCF2Expr bodies f a ρ φ = some va)
    (hb : va = true → ∃ f, evalCF2Expr bodies f b ρ φ = some vb) :
    ∃ fuel, evalCF2Expr bodies fuel (cfAndTwo a b) ρ φ = some (va && vb) := by
  dsimp only [cfAndTwo]
  refine exists_eval_ite bodies ρ φ ha
    (fun hva => by simpa [hva] using hb hva)
    (fun hva => by simpa [hva] using exists_eval_boolLit bodies ρ φ false)

-- Encode the constant natural number `1` as an `expNat D` closure (`evalCtr2 = 0`).
private def cfOneLam {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty} {Φ : List CF1Ty}
    (wIdx : Fin Γ.length) (hw : GetElem.getElem Γ wIdx.1 wIdx.2 = .word)
    (tl : CF2FnArgs (sim2Sig Q D) Γ Δ Φ) : CF2FnArgs (sim2Sig Q D) Γ Δ (expNat D :: Φ) :=
  let dsVars : Fin D → CF2Expr (sim2Sig Q D) (repWord D ++ Γ) Δ .word := fun k =>
    cfCastExpr (repWord_append_get_left (Γ := Γ) D k.1 (by simp [repWord]; exact Nat.lt_add_right _ k.2) k.2)
      (.var ⟨k.1, by simp [repWord]; exact Nat.lt_add_right _ k.2⟩)
  let wVar : CF2Expr (sim2Sig Q D) (repWord D ++ Γ) Δ .word :=
    cfCastExpr (repWord_append_get_right D wIdx.1 (by simp [repWord]) wIdx.2 hw)
      (.var ⟨D + wIdx.1, by simp [repWord]⟩)
  .lam (fty := expNat D) (cfIsZeroCtr2 wVar dsVars) tl

-- Verify `cfOneLam` represents `1` via `ExpNatRep` whenever `2 ≤ w.length`.
private theorem expNatRep_one {Q D : Nat}
    (bodies : Sim2Bodies Q D)
    (hsame : bodies (idxSameLen2 Q D) = sameLen2Body Q D)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv (sim2Sig Q D) Δ)
    (w : Word) (hn : 2 ≤ w.length) (wIdx : Fin Γ.length)
    (hw : GetElem.getElem Γ wIdx.1 wIdx.2 = .word) (hwVal : HEq (ρ.get wIdx) w) :
    ExpNatRep bodies w D
      (.mk (cfIsZeroCtr2
          (cfCastExpr (repWord_append_get_right D wIdx.1 (by simp [repWord]) wIdx.2 hw)
            (.var ⟨D + wIdx.1, by simp [repWord]⟩))
          (fun k =>
            cfCastExpr (repWord_append_get_left (Γ := Γ) D k.1
              (by simp [repWord]; exact Nat.lt_add_right _ k.2) k.2)
              (.var ⟨k.1, by simp [repWord]; exact Nat.lt_add_right _ k.2⟩)))
        ρ φ) 1 := by
  have hpow : 1 ≤ w.length ^ D := Nat.one_le_pow _ _ (by omega)
  have h1lt : 1 < 2 ^ (w.length ^ D) := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ (w.length ^ D) := Nat.pow_le_pow_right (by omega) hpow
  refine ⟨h1lt, fun ds hds => ?_⟩
  let ρ' : CFEnv (repWord D ++ Γ) := cfEnvAppend (envOfFn2 D ds) ρ
  have hw' : ∃ f, evalCF2Expr bodies f
      (cfCastExpr (repWord_append_get_right D wIdx.1 (by simp [repWord]) wIdx.2 hw)
        (.var ⟨D + wIdx.1, by simp [repWord]⟩))
      ρ' φ = some w := by
    have h1a := cfEnvAppend_repWord_get_right (envOfFn2 D ds) ρ wIdx (by simp [repWord])
    exact exists_eval_cfWordVar bodies ρ' φ (D + wIdx.1) (by simp [repWord])
      (repWord_append_get_right D wIdx.1 (by simp [repWord]) wIdx.2 hw) (h1a.trans hwVal)
  have hds' : ∀ k : Fin D, ∃ f, evalCF2Expr bodies f
      (cfCastExpr (repWord_append_get_left (Γ := Γ) D k.1
        (by simp [repWord]; exact Nat.lt_add_right _ k.2) k.2)
        (.var ⟨k.1, by simp [repWord]; exact Nat.lt_add_right _ k.2⟩))
      ρ' φ = some (ds k) := fun k => by
    have h1 := cfEnvAppend_get_left (envOfFn2 D ds) ρ k.1 (by simp [repWord])
      (by simp [repWord]; exact Nat.lt_add_right _ k.2)
    have h2 := envOfFn2_get_word D ds k (by simp [repWord])
    exact exists_eval_cfWordVar bodies ρ' φ k.1 (by simp [repWord]; exact Nat.lt_add_right _ k.2)
      (repWord_append_get_left (Γ := Γ) D k.1 (by simp [repWord]; exact Nat.lt_add_right _ k.2) k.2)
      (h1.trans h2)
  have hres := sim2_eval_isZeroCtr2 bodies hsame ρ' φ hw' hds'
  have hiff : (∀ k : Fin D, (ds k).length = w.length) ↔ evalCtr2 w D ds = 0 :=
    validCtr2_eq_zero_iff hds
  have hbit1 : decide (evalCtr2 w D ds = 0) = Nat.testBit 1 (evalCtr2 w D ds) := by
    cases hz : evalCtr2 w D ds with
    | zero => simp [Nat.testBit_zero]
    | succ m => simp [Nat.testBit_succ, Nat.zero_testBit]
  have hdec : decide (∀ k : Fin D, (ds k).length = w.length) =
      decide (evalCtr2 w D ds = 0) := decide_eq_decide.mpr hiff
  rw [hdec, hbit1] at hres
  exact hres

-- Case-dispatch on the finite machine state (`Fin (2 ^ Q)`) and 3-valued tape symbol at `t'`.
private def cfDispatch2 {Q D : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty} {τ : CFBaseTy}
    (p : BinaryMachine.Program) (w : CF2Expr (sim2Sig Q D) Γ Δ .word)
    (tArg : CF2FnArgs (sim2Sig Q D) Γ Δ [expNat D])
    (pSign : CF2Expr (sim2Sig Q D) Γ Δ .bool)
    (tAndPArg : CF2FnArgs (sim2Sig Q D) Γ Δ [expNat D, expNat D])
    (onStep : Option (Nat × Nat) → CF2Expr (sim2Sig Q D) Γ Δ τ) :
    CF2Expr (sim2Sig Q D) Γ Δ τ :=
  cfSelectNat2 Q (fun j => cfStateBit2 j w tArg)
    (fun q => cfSelectSym2
      (cfTapeCell2 (.boolLit false) w pSign tAndPArg)
      (cfTapeCell2 (.boolLit true) w pSign tAndPArg)
      (fun a => onStep (BinaryMachine.lookup p q a)))
    0 1

-- Verify `cfDispatch2` under exact state-bit and head-symbol hypotheses.
private theorem exists_eval_cfDispatch2 {Q D : Nat}
    (bodies : Sim2Bodies Q D)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} {τ : CFBaseTy} (ρ : CFEnv Γ) (φ : CF2ClosureEnv (sim2Sig Q D) Δ)
    (p : BinaryMachine.Program) (wExpr : CF2Expr (sim2Sig Q D) Γ Δ .word)
    (tArg : CF2FnArgs (sim2Sig Q D) Γ Δ [expNat D])
    (pSignExpr : CF2Expr (sim2Sig Q D) Γ Δ .bool)
    (tAndPArg : CF2FnArgs (sim2Sig Q D) Γ Δ [expNat D, expNat D])
    (onStep : Option (Nat × Nat) → CF2Expr (sim2Sig Q D) Γ Δ τ)
    {st : Nat} {sym : BinaryMachine.Symbol} {v : τ.denote}
    (hstLt : st < 2 ^ Q)
    (hstate : ∀ j : Fin Q, ∃ f, evalCF2Expr bodies f (cfStateBit2 j wExpr tArg) ρ φ =
      some (Nat.testBit st j.1))
    (hsym0 : ∃ f, evalCF2Expr bodies f (cfTapeCell2 (.boolLit false) wExpr pSignExpr tAndPArg) ρ φ =
      some sym.isSome)
    (hsym1 : ∃ f, evalCF2Expr bodies f (cfTapeCell2 (.boolLit true) wExpr pSignExpr tAndPArg) ρ φ =
      some (sym == some true))
    (hon : ∃ f, evalCF2Expr bodies f (onStep (BinaryMachine.lookup p st sym)) ρ φ = some v) :
    ∃ fuel, evalCF2Expr bodies fuel (cfDispatch2 p wExpr tArg pSignExpr tAndPArg onStep) ρ φ = some v := by
  dsimp only [cfDispatch2]
  refine exists_eval_cfSelectNat2 bodies ρ φ Q (fun j => cfStateBit2 j wExpr tArg)
    (fun j => Nat.testBit st j.1) _ 0 1 v hstate ?_
  rw [Nat.zero_add, Nat.one_mul, bitsToNat2_natToBits st Q hstLt]
  exact exists_eval_cfSelectSym2 bodies ρ φ _ _ sym _ v hsym0 hsym1 hon

-- Order-2 helper body `posSign2`: computes whether `0 ≤ (absRun2 p t w).pos`.
private def posSign2Body (p : BinaryMachine.Program) (Q D : Nat) :
    CF2Expr (sim2Sig Q D) [.word] [expNat D] .bool :=
  let wVar : CF2Expr (sim2Sig Q D) [.word] [expNat D] .word := .var ⟨0, by simp⟩
  let tArg : CF2FnArgs (sim2Sig Q D) [.word] [expNat D] [expNat D] := .passVar ⟨0, by simp⟩ .nil
  let tPrev : CF2FnArgs (sim2Sig Q D) [.word] [expNat D] [expNat D] :=
    cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil
  let pPrev : CF2FnArgs (sim2Sig Q D) [.word] [expNat D] [expNat D] :=
    cfPosPrevLam ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil
  let tAndPPrev : CF2FnArgs (sim2Sig Q D) [.word] [expNat D] [expNat D, expNat D] :=
    cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl pPrev
  let prevSign := cfPosSign2 wVar tPrev
  let prevPosZero := cfExpIsZero wVar pPrev
  let prevPosEqOne := cfExpEq wVar (fun _ => cfLastNE2 wVar)
    (cfPosPrevLam ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl (cfOneLam ⟨0, by simp⟩ rfl .nil))
  .ite (cfExpIsZero wVar tArg) (.boolLit true)
    (cfDispatch2 p wVar tPrev prevSign tAndPPrev fun opt =>
      match opt with
      | none => prevSign
      | some ins =>
          if ins.1 < p.length then
            if ins.2 = 1 then .ite prevPosZero (.boolLit false) prevSign
            else if ins.2 = 2 then .ite prevSign (.boolLit true) prevPosEqOne
            else prevSign
          else prevSign)

-- Decode `(pSign, pNat)` to signed tape offset `Int`.
private def signedInt2 (pSign : Bool) (pNat : Nat) : Int :=
  if pSign then (pNat : Int) else -(pNat : Int)

-- Reconstruct any `x : Int` from `(0 ≤ x)` and `x.natAbs`.
private theorem signedInt2_self (x : Int) : signedInt2 (decide (0 ≤ x)) x.natAbs = x := by
  dsimp only [signedInt2]
  cases x with
  | ofNat n => simp
  | negSucc n =>
      have habs : (Int.negSucc n).natAbs = n + 1 := rfl
      rw [habs]
      simp [Int.negSucc_eq]
      omega

-- Order-2 helper body `tapeCell2`: computes whether `wantBit` or presence holds at `(t, signedInt2 pSign pNat)`.
private def tapeCell2Body (p : BinaryMachine.Program) (Q D : Nat) :
    CF2Expr (sim2Sig Q D) [.bool, .word, .bool] [expNat D, expNat D] .bool :=
  let wantVar : CF2Expr (sim2Sig Q D) [.bool, .word, .bool] [expNat D, expNat D] .bool :=
    .var ⟨0, by simp⟩
  let wVar : CF2Expr (sim2Sig Q D) [.bool, .word, .bool] [expNat D, expNat D] .word :=
    .var ⟨1, by simp⟩
  let pSignVar : CF2Expr (sim2Sig Q D) [.bool, .word, .bool] [expNat D, expNat D] .bool :=
    .var ⟨2, by simp⟩
  let tArg : CF2FnArgs (sim2Sig Q D) [.bool, .word, .bool] [expNat D, expNat D] [expNat D] :=
    .passVar ⟨0, by simp⟩ .nil
  let pArg : CF2FnArgs (sim2Sig Q D) [.bool, .word, .bool] [expNat D, expNat D] [expNat D] :=
    .passVar ⟨1, by simp⟩ .nil
  let tPrev : CF2FnArgs (sim2Sig Q D) [.bool, .word, .bool] [expNat D, expNat D] [expNat D] :=
    cfStepLam false ⟨1, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil
  let pPrev : CF2FnArgs (sim2Sig Q D) [.bool, .word, .bool] [expNat D, expNat D] [expNat D] :=
    cfPosPrevLam ⟨1, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil
  let tAndPPrev : CF2FnArgs (sim2Sig Q D) [.bool, .word, .bool] [expNat D, expNat D] [expNat D, expNat D] :=
    cfStepLam false ⟨1, by simp⟩ rfl ⟨0, by simp⟩ rfl pPrev
  let tAndCurP : CF2FnArgs (sim2Sig Q D) [.bool, .word, .bool] [expNat D, expNat D] [expNat D, expNat D] :=
    cfStepLam false ⟨1, by simp⟩ rfl ⟨0, by simp⟩ rfl (.passVar ⟨1, by simp⟩ .nil)
  let prevSign := cfPosSign2 wVar tPrev
  let pAtHead := cfAndTwo
    (cfExpEq wVar (fun _ => cfLastNE2 wVar)
      (.passVar ⟨1, by simp⟩ pPrev))
    (.ite (cfExpIsZero wVar pArg) (.boolLit true) (cfEqBool2 pSignVar prevSign))
  let recPrev := cfTapeCell2 wantVar wVar pSignVar tAndCurP
  .ite (cfExpIsZero wVar tArg)
    (.ite (.ite pSignVar (.boolLit true) (cfExpIsZero wVar pArg))
      (cfReadInitSym wantVar wVar wVar (.passVar ⟨1, by simp⟩ (cfZeroLam .nil)))
      (.boolLit false))
    (.ite pAtHead
      (cfDispatch2 p wVar tPrev prevSign tAndPPrev fun opt =>
        match opt with
        | none => recPrev
        | some ins =>
            if ins.1 < p.length then
              if ins.2 = 3 then .boolLit false
              else if ins.2 = 4 then .ite wantVar (.boolLit false) (.boolLit true)
              else if ins.2 = 5 then .boolLit true
              else recPrev
            else recPrev)
      recPrev)

-- Order-2 helper body `posBit2`: computes bit `evalCtr2 w D ds` of `Int.natAbs (absRun2 p t w).pos`.
private def posBit2Body (p : BinaryMachine.Program) (Q D : Nat) :
    CF2Expr (sim2Sig Q D) ([.word] ++ repWord D) [expNat D] .bool :=
  let wVar : CF2Expr (sim2Sig Q D) ([.word] ++ repWord D) [expNat D] .word := .var ⟨0, by simp⟩
  let dsVars : Fin D → CF2Expr (sim2Sig Q D) ([.word] ++ repWord D) [expNat D] .word :=
    fun k => cfCastExpr (getElem_cons1_repWord .word D k.1 (by simp [repWord]))
      (.var ⟨k.1 + 1, by simp [repWord]⟩)
  let tArg : CF2FnArgs (sim2Sig Q D) ([.word] ++ repWord D) [expNat D] [expNat D] :=
    .passVar ⟨0, by simp⟩ .nil
  let tPrev : CF2FnArgs (sim2Sig Q D) ([.word] ++ repWord D) [expNat D] [expNat D] :=
    cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil
  let pPrev : CF2FnArgs (sim2Sig Q D) ([.word] ++ repWord D) [expNat D] [expNat D] :=
    cfPosPrevLam ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil
  let tAndPPrev : CF2FnArgs (sim2Sig Q D) ([.word] ++ repWord D) [expNat D] [expNat D, expNat D] :=
    cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl pPrev
  let prevSign := cfPosSign2 wVar tPrev
  let prevPosZero := cfExpIsZero wVar pPrev
  let curBit := cfPosBit2 wVar dsVars tPrev
  let decBit := cfXor2 curBit (cfAllLowerEq (.boolLit false) wVar dsVars pPrev)
  let incBit := cfXor2 curBit (cfAllLowerEq (.boolLit true) wVar dsVars pPrev)
  let oneBit := cfIsZeroCtr2 wVar dsVars
  .ite (cfExpIsZero wVar tArg) (.boolLit false)
    (cfDispatch2 p wVar tPrev prevSign tAndPPrev fun opt =>
      match opt with
      | none => curBit
      | some ins =>
          if ins.1 < p.length then
            if ins.2 = 1 then .ite prevPosZero oneBit (.ite prevSign decBit incBit)
            else if ins.2 = 2 then .ite prevSign incBit decBit
            else curBit
          else curBit)

-- Order-2 helper body `stateBit2`: computes bit `j` of `(absRun2 p t w).state`.
private def stateBit2Body (p : BinaryMachine.Program) (Q D : Nat) (j : Fin Q) :
    CF2Expr (sim2Sig Q D) [.word] [expNat D] .bool :=
  let wVar : CF2Expr (sim2Sig Q D) [.word] [expNat D] .word := .var ⟨0, by simp⟩
  let tArg : CF2FnArgs (sim2Sig Q D) [.word] [expNat D] [expNat D] := .passVar ⟨0, by simp⟩ .nil
  let tPrev : CF2FnArgs (sim2Sig Q D) [.word] [expNat D] [expNat D] :=
    cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil
  let pPrev : CF2FnArgs (sim2Sig Q D) [.word] [expNat D] [expNat D] :=
    cfPosPrevLam ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil
  let tAndPPrev : CF2FnArgs (sim2Sig Q D) [.word] [expNat D] [expNat D, expNat D] :=
    cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl pPrev
  let prevSign := cfPosSign2 wVar tPrev
  let recPrev := cfStateBit2 j wVar tPrev
  .ite (cfExpIsZero wVar tArg) (.boolLit false)
    (cfDispatch2 p wVar tPrev prevSign tAndPPrev fun opt =>
      match opt with
      | none => recPrev
      | some ins =>
          if ins.1 < p.length then
            if 1 ≤ ins.2 ∧ ins.2 ≤ 5 then .boolLit (Nat.testBit ins.1 j.1)
            else recPrev
          else recPrev)

-- Entry-point body for `w.length ≥ 2`: evaluates `tapeCell2` at `(Tmax, pos(Tmax))` with `wantBit = true`.
private def entryMainBody2 (Q D : Nat) : CF2Expr (sim2Sig Q D) [.word] [] .bool :=
  let wVar : CF2Expr (sim2Sig Q D) [.word] [] .word := .var ⟨0, by simp⟩
  let dsVars : Fin D → CF2Expr (sim2Sig Q D) (repWord D ++ [.word]) [] .word := fun k =>
    cfCastExpr (repWord_append_get_left (Γ := [.word]) D k.1 (by simp [repWord]) k.2)
      (.var ⟨k.1, by simp [repWord]⟩)
  let wVarSub : CF2Expr (sim2Sig Q D) (repWord D ++ [.word]) [] .word :=
    cfCastExpr (repWord_append_get_right D 0 (by simp [repWord]) (by simp) rfl)
      (.var ⟨D, by simp [repWord]⟩)
  let posCurLam : CF2FnArgs (sim2Sig Q D) [.word] [] [expNat D] :=
    .lam (fty := expNat D) (cfPosBit2 wVarSub dsVars (cfMaxLam .nil)) .nil
  let maxAndPos : CF2FnArgs (sim2Sig Q D) [.word] [] [expNat D, expNat D] :=
    cfMaxLam posCurLam
  cfTapeCell2 (.boolLit true) wVar (cfPosSign2 wVar (cfMaxLam .nil)) maxAndPos

-- Guard `entryMainBody2` by hardcoding the 3 inputs of length `< 2` (`[]`, `[false]`, `[true]`).
private def smallOrMainExpr2 {Q D : Nat} (L : Word → Bool)
    (mainBody : CF2Expr (sim2Sig Q D) [.word] [] .bool) :
    CF2Expr (sim2Sig Q D) [.word] [] .bool :=
  let wVar : CF2Expr (sim2Sig Q D) [.word] [] .word := .var ⟨0, by simp⟩
  .ite (.isNil wVar) (.boolLit (L []))
    (.ite (.isNil (.tl wVar))
      (.ite (.hd wVar) (.boolLit (L [true])) (.boolLit (L [false])))
      mainBody)

-- Transport a `CF2Expr` along definitional/propositional equalities on its signature fields.
private def castFunBody2 {sig : CF2Sig} {Ξ₁ Ξ₂ : List CFBaseTy} {Φ₁ Φ₂ : List CF1Ty} {τ₁ τ₂ : CFBaseTy}
    (hΞ : Ξ₁ = Ξ₂) (hΦ : Φ₁ = Φ₂) (hτ : τ₁ = τ₂)
    (e : CF2Expr sig Ξ₁ Φ₁ τ₁) : CF2Expr sig Ξ₂ Φ₂ τ₂ := by
  subst hΞ; subst hΦ; subst hτ; exact e

-- Verify `castFunBody2` preserves `HEq`.
private theorem castFunBody2_heq {sig : CF2Sig} {Ξ₁ Ξ₂ : List CFBaseTy} {Φ₁ Φ₂ : List CF1Ty} {τ₁ τ₂ : CFBaseTy}
    (hΞ : Ξ₁ = Ξ₂) (hΦ : Φ₁ = Φ₂) (hτ : τ₁ = τ₂) (e : CF2Expr sig Ξ₁ Φ₁ τ₁) :
    HEq (castFunBody2 hΞ hΦ hτ e) e := by
  subst hΞ; subst hΦ; subst hτ; rfl

-- Helper-function bodies (`1 .. 10 + Q`) of `sim2Prog`.
private def sim2HelperBody (p : BinaryMachine.Program) (Q D : Nat) :
    (f : Fin (sim2ExtraSig Q D).length) →
    CF2Expr (sim2Sig Q D) (GetElem.getElem (sim2ExtraSig Q D) f.1 f.2).baseParams
      (GetElem.getElem (sim2ExtraSig Q D) f.1 f.2).fnParams
      (GetElem.getElem (sim2ExtraSig Q D) f.1 f.2).ret
  | ⟨0, _⟩ => sameLen2Body Q D
  | ⟨1, _⟩ => lastNE2Body Q D
  | ⟨2, _⟩ => prevSuf2Body Q D
  | ⟨3, _⟩ => allLowerEqBody Q D
  | ⟨4, _⟩ => expEqBody Q D
  | ⟨5, _⟩ => expIsZeroBody Q D
  | ⟨6, _⟩ => readInitSymBody Q D
  | ⟨7, _⟩ => posSign2Body p Q D
  | ⟨8, _⟩ => tapeCell2Body p Q D
  | ⟨9, _⟩ => posBit2Body p Q D
  | ⟨k + 10, hk⟩ =>
      have hkLt : k < Q := by
        simp [sim2ExtraSig, List.length_replicate] at hk
        omega
      have hget : GetElem.getElem (sim2ExtraSig Q D) (k + 10) hk = ⟨[.word], [expNat D], .bool⟩ := by
        dsimp only [sim2ExtraSig]; simp
      castFunBody2 (congrArg CF2FunSig.baseParams hget).symm
        (congrArg CF2FunSig.fnParams hget).symm (congrArg CF2FunSig.ret hget).symm
        (stateBit2Body p Q D ⟨k, hkLt⟩)

-- Construct the universal second-order `CF2Prog` simulating `p` up to `Tmax = 2 ^ (|w| ^ D) - 1`.
private def sim2Prog (p : BinaryMachine.Program) (Q D : Nat) (L : Word → Bool) : CF2Prog where
  extraSig := sim2ExtraSig Q D
  entryBody := smallOrMainExpr2 L (entryMainBody2 Q D)
  helperBodies := sim2HelperBody p Q D

-- Helper lemmas equating `(sim2Prog p Q D L).body` helpers with their canonical AST bodies.
private theorem sim2Prog_body_sameLen2 (p : BinaryMachine.Program) (Q D : Nat) (L : Word → Bool) :
    (sim2Prog p Q D L).body (idxSameLen2 Q D) = sameLen2Body Q D := rfl
-- Equate `(sim2Prog p Q D L).body (idxLastNE2 Q D)` with `lastNE2Body Q D`.
private theorem sim2Prog_body_lastNE2 (p : BinaryMachine.Program) (Q D : Nat) (L : Word → Bool) :
    (sim2Prog p Q D L).body (idxLastNE2 Q D) = lastNE2Body Q D := rfl
-- Equate `(sim2Prog p Q D L).body (idxPrevSuf2 Q D)` with `prevSuf2Body Q D`.
private theorem sim2Prog_body_prevSuf2 (p : BinaryMachine.Program) (Q D : Nat) (L : Word → Bool) :
    (sim2Prog p Q D L).body (idxPrevSuf2 Q D) = prevSuf2Body Q D := rfl
-- Equate `(sim2Prog p Q D L).body (idxAllLowerEq Q D)` with `allLowerEqBody Q D`.
private theorem sim2Prog_body_allLowerEq (p : BinaryMachine.Program) (Q D : Nat) (L : Word → Bool) :
    (sim2Prog p Q D L).body (idxAllLowerEq Q D) = allLowerEqBody Q D := rfl
-- Equate `(sim2Prog p Q D L).body (idxExpEq Q D)` with `expEqBody Q D`.
private theorem sim2Prog_body_expEq (p : BinaryMachine.Program) (Q D : Nat) (L : Word → Bool) :
    (sim2Prog p Q D L).body (idxExpEq Q D) = expEqBody Q D := rfl
-- Equate `(sim2Prog p Q D L).body (idxExpIsZero Q D)` with `expIsZeroBody Q D`.
private theorem sim2Prog_body_expIsZero (p : BinaryMachine.Program) (Q D : Nat) (L : Word → Bool) :
    (sim2Prog p Q D L).body (idxExpIsZero Q D) = expIsZeroBody Q D := rfl
-- Equate `(sim2Prog p Q D L).body (idxReadInitSym Q D)` with `readInitSymBody Q D`.
private theorem sim2Prog_body_readInitSym (p : BinaryMachine.Program) (Q D : Nat) (L : Word → Bool) :
    (sim2Prog p Q D L).body (idxReadInitSym Q D) = readInitSymBody Q D := rfl
-- Equate `(sim2Prog p Q D L).body (idxPosSign2 Q D)` with `posSign2Body p Q D`.
private theorem sim2Prog_body_posSign2 (p : BinaryMachine.Program) (Q D : Nat) (L : Word → Bool) :
    (sim2Prog p Q D L).body (idxPosSign2 Q D) = posSign2Body p Q D := rfl
-- Equate `(sim2Prog p Q D L).body (idxTapeCell2 Q D)` with `tapeCell2Body p Q D`.
private theorem sim2Prog_body_tapeCell2 (p : BinaryMachine.Program) (Q D : Nat) (L : Word → Bool) :
    (sim2Prog p Q D L).body (idxTapeCell2 Q D) = tapeCell2Body p Q D := rfl
-- Equate `(sim2Prog p Q D L).body (idxPosBit2 Q D)` with `posBit2Body p Q D`.
private theorem sim2Prog_body_posBit2 (p : BinaryMachine.Program) (Q D : Nat) (L : Word → Bool) :
    (sim2Prog p Q D L).body (idxPosBit2 Q D) = posBit2Body p Q D := rfl

-- Helper lemma equating `(sim2Prog p Q D L).body (idxStateBit2 Q D j)` with `stateBit2Body p Q D j`.
private theorem sim2Prog_body_stateBit2 (p : BinaryMachine.Program) (Q D : Nat) (L : Word → Bool)
    (j : Fin Q) :
    HEq ((sim2Prog p Q D L).body (idxStateBit2 Q D j)) (stateBit2Body p Q D j) := by
  dsimp only [sim2Prog, CF2Prog.body, idxStateBit2, sim2HelperBody]
  exact castFunBody2_heq _ _ _ (stateBit2Body p Q D j)

-- Simplify `(absStep2 p a).pos` when `lookup` returns `none`.
private theorem absStep2_pos_none {p : BinaryMachine.Program} {a : AbsCfg2}
    (h : BinaryMachine.lookup p a.state (a.tape a.pos) = none) :
    (absStep2 p a).pos = a.pos := by
  dsimp only [absStep2]; rw [h]

-- Simplify `(absStep2 p a).pos` when `lookup` returns `some ins`.
private theorem absStep2_pos_some {p : BinaryMachine.Program} {a : AbsCfg2} {ins : Nat × Nat}
    (h : BinaryMachine.lookup p a.state (a.tape a.pos) = some ins) :
    (absStep2 p a).pos =
      if ins.1 < p.length then
        if ins.2 = 1 then a.pos - 1 else if ins.2 = 2 then a.pos + 1 else a.pos
      else a.pos := by
  dsimp only [absStep2]; rw [h]; dsimp only
  split_ifs <;> simp_all

-- Simplify `(absStep2 p a).tape` when `lookup` returns `none`.
private theorem absStep2_tape_none {p : BinaryMachine.Program} {a : AbsCfg2}
    (h : BinaryMachine.lookup p a.state (a.tape a.pos) = none) :
    (absStep2 p a).tape = a.tape := by
  dsimp only [absStep2]; rw [h]

-- Simplify `(absStep2 p a).tape i` when `lookup` returns `some ins`.
private theorem absStep2_tape_some {p : BinaryMachine.Program} {a : AbsCfg2} {ins : Nat × Nat}
    (h : BinaryMachine.lookup p a.state (a.tape a.pos) = some ins) (i : Int) :
    (absStep2 p a).tape i =
      if ins.1 < p.length then
        if ins.2 = 1 ∨ ins.2 = 2 then a.tape i
        else if ins.2 = 3 then (if i = a.pos then none else a.tape i)
        else if ins.2 = 4 then (if i = a.pos then some false else a.tape i)
        else if ins.2 = 5 then (if i = a.pos then some true else a.tape i)
        else a.tape i
      else a.tape i := by
  dsimp only [absStep2]; rw [h]; dsimp only
  split_ifs <;> simp_all

-- Simplify `(absStep2 p a).tape i` for any `i ≠ a.pos`.
private theorem absStep2_tape_ne (p : BinaryMachine.Program) (a : AbsCfg2) {i : Int} (hne : i ≠ a.pos) :
    (absStep2 p a).tape i = a.tape i := by
  dsimp only [absStep2]
  cases BinaryMachine.lookup p a.state (a.tape a.pos) with
  | none => rfl
  | some ins => dsimp only; split_ifs <;> simp [hne]

-- Simplify `(absStep2 p a).state` when `lookup` returns `none`.
private theorem absStep2_state_none {p : BinaryMachine.Program} {a : AbsCfg2}
    (h : BinaryMachine.lookup p a.state (a.tape a.pos) = none) :
    (absStep2 p a).state = a.state := by
  dsimp only [absStep2]; rw [h]

-- Simplify `(absStep2 p a).state` when `lookup` returns `some ins`.
private theorem absStep2_state_some {p : BinaryMachine.Program} {a : AbsCfg2} {ins : Nat × Nat}
    (h : BinaryMachine.lookup p a.state (a.tape a.pos) = some ins) :
    (absStep2 p a).state =
      if ins.1 < p.length ∧ 1 ≤ ins.2 ∧ ins.2 ≤ 5 then ins.1 else a.state := by
  dsimp only [absStep2]; rw [h]; dsimp only
  (split_ifs <;> simp_all); omega

-- Inductive simulation invariant at step `t` for `sim2Prog p Q D L`.
private structure Sim2IH (p : BinaryMachine.Program) (Q D : Nat) (L : Word → Bool)
    (w : Word) (t : Nat) : Prop where
  -- Sign predicate at `t` matches `0 ≤ pos`.
  signOk : ∀ clT, ExpNatRep (sim2Prog p Q D L).body w D clT t →
    ∃ fuel, evalCF2Expr (sim2Prog p Q D L).body fuel (posSign2Body p Q D)
      (.cons w .nil) (.cons clT .nil) = some (decide (0 ≤ (absRun2 p t w).pos))
  -- Tape predicate at `t` matches `(absRun2 p t w).tape (signedInt2 pSign pNat)`.
  tapeOk : ∀ (wantBit pSign : Bool) clT clP (pNat : Nat),
    ExpNatRep (sim2Prog p Q D L).body w D clT t →
    ExpNatRep (sim2Prog p Q D L).body w D clP pNat →
    ∃ fuel, evalCF2Expr (sim2Prog p Q D L).body fuel (tapeCell2Body p Q D)
      (.cons wantBit (.cons w (.cons pSign .nil))) (.cons clT (.cons clP .nil)) =
      some (if wantBit then ((absRun2 p t w).tape (signedInt2 pSign pNat) == some true)
            else ((absRun2 p t w).tape (signedInt2 pSign pNat)).isSome)
  -- Head-position bit oracle at `t` matches `Int.natAbs (absRun2 p t w).pos`.
  posBitOk : ∀ clT ds, ValidCtr2 w D ds → ExpNatRep (sim2Prog p Q D L).body w D clT t →
    ∃ fuel, evalCF2Expr (sim2Prog p Q D L).body fuel (posBit2Body p Q D)
      (.cons w (envOfFn2 D ds)) (.cons clT .nil) =
      some (Nat.testBit (Int.natAbs (absRun2 p t w).pos) (evalCtr2 w D ds))
  -- State-bit oracle at `t` matches `(absRun2 p t w).state`.
  stateOk : ∀ (j : Fin Q) clT, ExpNatRep (sim2Prog p Q D L).body w D clT t →
    ∃ fuel, evalCF2Expr (sim2Prog p Q D L).body fuel (stateBit2Body p Q D j)
      (.cons w .nil) (.cons clT .nil) = some (Nat.testBit (absRun2 p t w).state j.1)

-- Base case (`t = 0`) of `Sim2IH`.
private theorem sim2_base_ex (p : BinaryMachine.Program) (Q D : Nat) (L : Word → Bool) (hD : 2 ≤ D)
    (w : Word) (hn : 2 ≤ w.length) : Sim2IH p Q D L w 0 := by
  let bodies : Sim2Bodies Q D := (sim2Prog p Q D L).body
  have hsame := sim2Prog_body_sameLen2 p Q D L; have hlast := sim2Prog_body_lastNE2 p Q D L
  have hprev := sim2Prog_body_prevSuf2 p Q D L; have hall := sim2Prog_body_allLowerEq p Q D L
  have heqFn := sim2Prog_body_expEq p Q D L; have hiz := sim2Prog_body_expIsZero p Q D L
  have hri := sim2Prog_body_readInitSym p Q D L
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro clT hclT
    let ρ : CFEnv [.word] := .cons w .nil; let φ : CF2ClosureEnv (sim2Sig Q D) [expNat D] := .cons clT .nil
    have hiz0 := sim2_call_expIsZero bodies hsame hlast hprev hall hiz ρ φ
      (.passVar ⟨0, by simp⟩ .nil) hn (exists_eval_var_val bodies ρ φ ⟨0, by simp⟩ (v := w) rfl)
      (by dsimp only [evalCF2FnArgs, cf2EnvHead, CF2ClosureEnv.get]; exact hclT)
    have hiz1 : ∃ fuel, evalCF2Expr bodies fuel (cfExpIsZero (.var ⟨0, by simp⟩) (.passVar ⟨0, by simp⟩ .nil))
        ρ φ = some true := by simpa using hiz0
    dsimp only [posSign2Body, absRun2, absInit2]
    refine exists_eval_ite bodies ρ φ hiz1 (fun _ => ⟨1, rfl⟩) (fun h => by cases h)
  · intro wantBit pSign clT clP pNat hclT hclP
    let ρ : CFEnv [.bool, .word, .bool] := .cons wantBit (.cons w (.cons pSign .nil))
    let φ : CF2ClosureEnv (sim2Sig Q D) [expNat D, expNat D] := .cons clT (.cons clP .nil)
    have hiz0 := sim2_call_expIsZero bodies hsame hlast hprev hall hiz ρ φ
      (.passVar ⟨0, by simp⟩ .nil) hn (exists_eval_var_val bodies ρ φ ⟨1, by simp⟩ (v := w) rfl)
      (by dsimp only [evalCF2FnArgs, cf2EnvHead, CF2ClosureEnv.get]; exact hclT)
    have hiz1 : ∃ fuel, evalCF2Expr bodies fuel (cfExpIsZero (.var ⟨1, by simp⟩) (.passVar ⟨0, by simp⟩ .nil))
        ρ φ = some true := by simpa using hiz0
    have hpz := sim2_call_expIsZero bodies hsame hlast hprev hall hiz ρ φ
      (.passVar ⟨1, by simp⟩ .nil) hn (exists_eval_var_val bodies ρ φ ⟨1, by simp⟩ (v := w) rfl)
      (by dsimp only [evalCF2FnArgs, cf2EnvHead, CF2ClosureEnv.get]; exact hclP)
    have hread := sim2_readInitSym_ex bodies hsame hlast hprev hall heqFn hri hD wantBit w hn
      clP pNat hclP w 0 (by simp) (by simp)
      (.mk (.boolLit false) ρ φ) (expNatRep_zero bodies ρ φ w D)
    have hvalidCond : ∃ f, evalCF2Expr bodies f
        (.ite (.var ⟨2, by simp⟩) (.boolLit true) (cfExpIsZero (.var ⟨1, by simp⟩) (.passVar ⟨1, by simp⟩ .nil)))
        ρ φ = some (if pSign then true else decide (pNat = 0)) :=
      exists_eval_ite bodies ρ φ (exists_eval_var_val bodies ρ φ ⟨2, by simp⟩ (v := pSign) rfl)
        (fun h1 => by rw [h1]; exact ⟨1, rfl⟩) (fun h0 => by rw [h0]; exact hpz)
    dsimp only [tapeCell2Body]
    refine exists_eval_ite bodies ρ φ hiz1
      (fun _ => exists_eval_ite bodies ρ φ hvalidCond
        (fun hcond => by
          have hvalidPos : pSign = true ∨ pNat = 0 := by
            cases pSign with
            | true => exact Or.inl rfl
            | false => exact Or.inr (of_decide_eq_true hcond)
          have hval : (if wantBit then ((absRun2 p 0 w).tape (signedInt2 pSign pNat) == some true)
              else ((absRun2 p 0 w).tape (signedInt2 pSign pNat)).isSome) =
              (if pNat < w.length ∧ 0 ≤ pNat then (if wantBit then w.getD pNat false else true) else false) := by
            rcases hvalidPos with rfl | rfl
            · dsimp only [absRun2, absInit2, signedInt2]
              by_cases hlt : pNat < w.length
              · have hlt' : (pNat : Int) < w.length := by exact_mod_cast hlt
                cases wantBit <;> simp [hlt, hlt', Int.toNat_natCast]
              · have hlt' : ¬ ((pNat : Int) < w.length) := by exact_mod_cast hlt
                cases wantBit <;> simp [hlt, hlt']
            · dsimp only [absRun2, absInit2, signedInt2]
              have hlt : 0 < w.length := by omega
              cases pSign <;> cases wantBit <;> simp [hlt]
          rw [hval]
          exact exists_eval_cfCall2_body bodies ρ φ (idxReadInitSym Q D) (readInitSymBody Q D) rfl rfl rfl
            (.cons (.var ⟨0, by simp⟩) (.cons (.var ⟨1, by simp⟩) (.cons (.var ⟨1, by simp⟩) .nil)))
            (.passVar ⟨1, by simp⟩ (cfZeroLam .nil)) (heq_of_eq hri)
            (exists_eval_bargs_cons bodies ρ φ
              (exists_eval_var_val bodies ρ φ ⟨0, by simp⟩ (v := wantBit) rfl)
              (exists_eval_bargs_cons bodies ρ φ
                (exists_eval_var_val bodies ρ φ ⟨1, by simp⟩ (v := w) rfl)
                (exists_eval_bargs_cons bodies ρ φ
                  (exists_eval_var_val bodies ρ φ ⟨1, by simp⟩ (v := w) rfl)
                  (exists_eval_bargs_nil bodies ρ φ))))
            (by dsimp only [evalCF2FnArgs, CF2ClosureEnv.get]; exact hread))
        (fun hcond => by
          have hbad : pSign = false ∧ pNat ≠ 0 := by
            cases pSign with
            | true => simp at hcond
            | false => exact ⟨rfl, of_decide_eq_false hcond⟩
          have hval : (if wantBit then ((absRun2 p 0 w).tape (signedInt2 pSign pNat) == some true)
              else ((absRun2 p 0 w).tape (signedInt2 pSign pNat)).isSome) = false := by
            rcases hbad with ⟨rfl, hne0⟩
            dsimp only [absRun2, absInit2, signedInt2]
            cases wantBit <;> simp [hne0]
          rw [hval]; exact ⟨1, rfl⟩))
      (fun h => by cases h)
  · intro clT ds hds hclT
    let ρ : CFEnv ([.word] ++ repWord D) := .cons w (envOfFn2 D ds)
    let φ : CF2ClosureEnv (sim2Sig Q D) [expNat D] := .cons clT .nil
    have hiz0 := sim2_call_expIsZero bodies hsame hlast hprev hall hiz ρ φ
      (.passVar ⟨0, by simp⟩ .nil) hn (exists_eval_var_val bodies ρ φ ⟨0, by simp⟩ (v := w) rfl)
      (by dsimp only [evalCF2FnArgs, cf2EnvHead, CF2ClosureEnv.get]; exact hclT)
    have hiz1 : ∃ fuel, evalCF2Expr bodies fuel (cfExpIsZero (.var ⟨0, by simp⟩) (.passVar ⟨0, by simp⟩ .nil))
        ρ φ = some true := by simpa using hiz0
    rw [show (absRun2 p 0 w).pos = 0 from rfl, Int.natAbs_zero, Nat.zero_testBit]
    dsimp only [posBit2Body]
    refine exists_eval_ite bodies ρ φ hiz1 (fun _ => ⟨1, rfl⟩) (fun h => by cases h)
  · intro j clT hclT
    let ρ : CFEnv [.word] := .cons w .nil; let φ : CF2ClosureEnv (sim2Sig Q D) [expNat D] := .cons clT .nil
    have hiz0 := sim2_call_expIsZero bodies hsame hlast hprev hall hiz ρ φ
      (.passVar ⟨0, by simp⟩ .nil) hn (exists_eval_var_val bodies ρ φ ⟨0, by simp⟩ (v := w) rfl)
      (by dsimp only [evalCF2FnArgs, cf2EnvHead, CF2ClosureEnv.get]; exact hclT)
    have hiz1 : ∃ fuel, evalCF2Expr bodies fuel (cfExpIsZero (.var ⟨0, by simp⟩) (.passVar ⟨0, by simp⟩ .nil))
        ρ φ = some true := by simpa using hiz0
    rw [show (absRun2 p 0 w).state = 0 from rfl, Nat.zero_testBit]
    dsimp only [stateBit2Body]
    refine exists_eval_ite bodies ρ φ hiz1 (fun _ => ⟨1, rfl⟩) (fun h => by cases h)

-- Construct predecessor-step closure `t'` from `t' + 1`.
private theorem sim2_mkPrevT {p : BinaryMachine.Program} {Q D : Nat} {L : Word → Bool} {w : Word}
    (hn : 2 ≤ w.length) {t' : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (ρ : CFEnv Γ) (φ : CF2ClosureEnv (sim2Sig Q D) Δ)
    (wIdx : Fin Γ.length) (hw : GetElem.getElem Γ wIdx.1 wIdx.2 = .word) (hwVal : HEq (ρ.get wIdx) w)
    (tIdx : Fin Δ.length) (ht : GetElem.getElem Δ tIdx.1 tIdx.2 = expNat D)
    (htRep : ExpNatRep (sim2Prog p Q D L).body w D (ht ▸ φ.get tIdx) (t' + 1)) :
    ExpNatRep (sim2Prog p Q D L).body w D (.mk (cfShiftLam false wIdx hw tIdx ht) ρ φ) t' :=
  expNatRep_stepLam_dec (sim2Prog p Q D L).body (sim2Prog_body_sameLen2 p Q D L)
    (sim2Prog_body_lastNE2 p Q D L) (sim2Prog_body_prevSuf2 p Q D L)
    (sim2Prog_body_allLowerEq p Q D L) ρ φ w hn wIdx hw hwVal tIdx ht (Nat.succ_pos t') htRep

-- Construct closure representing `(absRun2 p t' w).pos.natAbs`.
private theorem sim2_mkPrevPos {p : BinaryMachine.Program} {Q D : Nat} {L : Word → Bool} {w : Word}
    (hn : 2 ≤ w.length) {t' : Nat} (htLt : t' + 1 < 2 ^ (w.length ^ D))
    (ih : Sim2IH p Q D L w t') {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (ρ : CFEnv Γ) (φ : CF2ClosureEnv (sim2Sig Q D) Δ)
    (wIdx : Fin Γ.length) (hw : GetElem.getElem Γ wIdx.1 wIdx.2 = .word) (hwVal : HEq (ρ.get wIdx) w)
    (tIdx : Fin Δ.length) (ht : GetElem.getElem Δ tIdx.1 tIdx.2 = expNat D)
    (htRep : ExpNatRep (sim2Prog p Q D L).body w D (ht ▸ φ.get tIdx) (t' + 1)) :
    ExpNatRep (sim2Prog p Q D L).body w D
      (.mk (cfPosBit2
        (cfCastExpr (repWord_append_get_right D wIdx.1 (by simp [repWord]) wIdx.2 hw)
          (.var ⟨D + wIdx.1, by simp [repWord]⟩))
        (fun k => cfCastExpr (repWord_append_get_left (Γ := Γ) D k.1
          (by simp [repWord]; exact Nat.lt_add_right _ k.2) k.2)
          (.var ⟨k.1, by simp [repWord]; exact Nat.lt_add_right _ k.2⟩))
        (cfStepLam false ⟨D + wIdx.1, by simp [repWord]⟩
          (repWord_append_get_right D wIdx.1 (by simp [repWord]) wIdx.2 hw) tIdx ht .nil))
      ρ φ) (absRun2 p t' w).pos.natAbs := by
  let bodies : Sim2Bodies Q D := (sim2Prog p Q D L).body
  have hposLtPow : (absRun2 p t' w).pos.natAbs < 2 ^ (w.length ^ D) :=
    lt_of_le_of_lt (absRun2_pos_bound p w t') (Nat.lt_trans (Nat.lt_succ_self t') htLt)
  refine ⟨hposLtPow, fun ds hds => ?_⟩
  let ρ' : CFEnv (repWord D ++ Γ) := cfEnvAppend (envOfFn2 D ds) ρ
  have hw' : ∃ f, evalCF2Expr bodies f
      (cfCastExpr (repWord_append_get_right D wIdx.1 (by simp [repWord]) wIdx.2 hw)
        (.var ⟨D + wIdx.1, by simp [repWord]⟩)) ρ' φ = some w :=
    exists_eval_cfWordVar bodies ρ' φ (D + wIdx.1) (by simp [repWord])
      (repWord_append_get_right D wIdx.1 (by simp [repWord]) wIdx.2 hw)
      ((cfEnvAppend_repWord_get_right (envOfFn2 D ds) ρ wIdx (by simp [repWord])).trans hwVal)
  have hds' : ∀ k : Fin D, ∃ f, evalCF2Expr bodies f
      (cfCastExpr (repWord_append_get_left (Γ := Γ) D k.1
        (by simp [repWord]; exact Nat.lt_add_right _ k.2) k.2)
        (.var ⟨k.1, by simp [repWord]; exact Nat.lt_add_right _ k.2⟩)) ρ' φ = some (ds k) := fun k =>
    exists_eval_cfWordVar bodies ρ' φ k.1 (by simp [repWord]; exact Nat.lt_add_right _ k.2)
      (repWord_append_get_left (Γ := Γ) D k.1 (by simp [repWord]; exact Nat.lt_add_right _ k.2) k.2)
      ((cfEnvAppend_get_left (envOfFn2 D ds) ρ k.1 (by simp [repWord])
        (by simp [repWord]; exact Nat.lt_add_right _ k.2)).trans
        (envOfFn2_get_word D ds k (by simp [repWord])))
  have htPrev' : ExpNatRep bodies w D
      (.mk (cfShiftLam false ⟨D + wIdx.1, by simp [repWord]⟩
        (repWord_append_get_right D wIdx.1 (by simp [repWord]) wIdx.2 hw) tIdx ht) ρ' φ) t' :=
    sim2_mkPrevT hn ρ' φ ⟨D + wIdx.1, by simp [repWord]⟩
      (repWord_append_get_right D wIdx.1 (by simp [repWord]) wIdx.2 hw)
      ((cfEnvAppend_repWord_get_right (envOfFn2 D ds) ρ wIdx (by simp [repWord])).trans hwVal)
      tIdx ht htRep
  exact exists_eval_cfCall2_body bodies ρ' φ (idxPosBit2 Q D) (posBit2Body p Q D) rfl rfl rfl
    _ _ (heq_of_eq (sim2Prog_body_posBit2 p Q D L))
    (exists_eval_bargs_cons bodies ρ' φ hw' (exists_eval_bargs_mkRep bodies ρ' φ D _ ds hds'))
    (by dsimp only [evalCF2FnArgs]; exact ih.posBitOk _ ds hds htPrev')

-- Lift `ih.stateOk` to `cfStateBit2` calls.
private theorem sim2_mkStateH {p : BinaryMachine.Program} {Q D : Nat} {L : Word → Bool} {w : Word} {t' : Nat}
    (ih : Sim2IH p Q D L w t') {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (ρ : CFEnv Γ) (φ : CF2ClosureEnv (sim2Sig Q D) Δ)
    (wExpr : CF2Expr (sim2Sig Q D) Γ Δ .word)
    (hwExpr : ∃ f, evalCF2Expr (sim2Prog p Q D L).body f wExpr ρ φ = some w)
    (tArg : CF2FnArgs (sim2Sig Q D) Γ Δ [expNat D])
    (htArg : ExpNatRep (sim2Prog p Q D L).body w D (cf2EnvHead (evalCF2FnArgs tArg ρ φ)) t') :
    ∀ j : Fin Q, ∃ f, evalCF2Expr (sim2Prog p Q D L).body f (cfStateBit2 j wExpr tArg) ρ φ =
      some (Nat.testBit (absRun2 p t' w).state j.1) := fun j => by
  let bodies : Sim2Bodies Q D := (sim2Prog p Q D L).body
  dsimp only [cfStateBit2]
  refine exists_eval_cfCall2_body bodies ρ φ (idxStateBit2 Q D j) (stateBit2Body p Q D j)
    (congrArg CF2FunSig.baseParams (sim2Sig_stateBit Q D j)).symm
    (congrArg CF2FunSig.fnParams (sim2Sig_stateBit Q D j)).symm
    (congrArg CF2FunSig.ret (sim2Sig_stateBit Q D j))
    (.cons wExpr .nil) tArg (sim2Prog_body_stateBit2 p Q D L j)
    (exists_eval_bargs_cons bodies ρ φ hwExpr (exists_eval_bargs_nil bodies ρ φ)) ?_
  rw [cf2ClosureEnv_eq_one (evalCF2FnArgs tArg ρ φ)]
  exact ih.stateOk j _ htArg

-- Lift `ih.signOk` to `cfPosSign2` calls.
private theorem sim2_mkPosSignH {p : BinaryMachine.Program} {Q D : Nat} {L : Word → Bool} {w : Word} {t' : Nat}
    (ih : Sim2IH p Q D L w t') {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (ρ : CFEnv Γ) (φ : CF2ClosureEnv (sim2Sig Q D) Δ)
    (wExpr : CF2Expr (sim2Sig Q D) Γ Δ .word)
    (hwExpr : ∃ f, evalCF2Expr (sim2Prog p Q D L).body f wExpr ρ φ = some w)
    (tArg : CF2FnArgs (sim2Sig Q D) Γ Δ [expNat D])
    (htArg : ExpNatRep (sim2Prog p Q D L).body w D (cf2EnvHead (evalCF2FnArgs tArg ρ φ)) t') :
    ∃ f, evalCF2Expr (sim2Prog p Q D L).body f (cfPosSign2 wExpr tArg) ρ φ =
      some (decide (0 ≤ (absRun2 p t' w).pos)) := by
  let bodies : Sim2Bodies Q D := (sim2Prog p Q D L).body
  dsimp only [cfPosSign2]
  refine exists_eval_cfCall2_body bodies ρ φ (idxPosSign2 Q D) (posSign2Body p Q D) rfl rfl rfl
    (.cons wExpr .nil) tArg (heq_of_eq (sim2Prog_body_posSign2 p Q D L))
    (exists_eval_bargs_cons bodies ρ φ hwExpr (exists_eval_bargs_nil bodies ρ φ)) ?_
  rw [cf2ClosureEnv_eq_one (evalCF2FnArgs tArg ρ φ)]
  exact ih.signOk _ htArg

-- Lift `ih.tapeOk` to `cfTapeCell2` head-symbol queries.
private theorem sim2_mkTapeSymH {p : BinaryMachine.Program} {Q D : Nat} {L : Word → Bool} {w : Word} {t' : Nat}
    (ih : Sim2IH p Q D L w t') {Γ : List CFBaseTy} {Δ : List CF1Ty}
    (ρ : CFEnv Γ) (φ : CF2ClosureEnv (sim2Sig Q D) Δ) (wantBit : Bool)
    (wExpr : CF2Expr (sim2Sig Q D) Γ Δ .word)
    (hwExpr : ∃ f, evalCF2Expr (sim2Prog p Q D L).body f wExpr ρ φ = some w)
    (pSignExpr : CF2Expr (sim2Sig Q D) Γ Δ .bool)
    (hpSignExpr : ∃ f, evalCF2Expr (sim2Prog p Q D L).body f pSignExpr ρ φ =
      some (decide (0 ≤ (absRun2 p t' w).pos)))
    (tAndPArg : CF2FnArgs (sim2Sig Q D) Γ Δ [expNat D, expNat D])
    (htArg : ExpNatRep (sim2Prog p Q D L).body w D (cf2EnvHead (evalCF2FnArgs tAndPArg ρ φ)) t')
    (hpArg : ExpNatRep (sim2Prog p Q D L).body w D
      (cf2EnvHead (cf2EnvTail (evalCF2FnArgs tAndPArg ρ φ))) (absRun2 p t' w).pos.natAbs) :
    ∃ f, evalCF2Expr (sim2Prog p Q D L).body f
      (cfTapeCell2 (.boolLit wantBit) wExpr pSignExpr tAndPArg) ρ φ =
      some (if wantBit then ((absRun2 p t' w).tape (absRun2 p t' w).pos == some true)
            else ((absRun2 p t' w).tape (absRun2 p t' w).pos).isSome) := by
  let bodies : Sim2Bodies Q D := (sim2Prog p Q D L).body
  dsimp only [cfTapeCell2]
  refine exists_eval_cfCall2_body bodies ρ φ (idxTapeCell2 Q D) (tapeCell2Body p Q D) rfl rfl rfl
    (.cons (.boolLit wantBit) (.cons wExpr (.cons pSignExpr .nil))) tAndPArg
    (heq_of_eq (sim2Prog_body_tapeCell2 p Q D L))
    (exists_eval_bargs_cons bodies ρ φ (exists_eval_boolLit bodies ρ φ wantBit)
      (exists_eval_bargs_cons bodies ρ φ hwExpr
        (exists_eval_bargs_cons bodies ρ φ hpSignExpr (exists_eval_bargs_nil bodies ρ φ)))) ?_
  rw [cf2ClosureEnv_eq_two (evalCF2FnArgs tAndPArg ρ φ)]
  have h := ih.tapeOk wantBit (decide (0 ≤ (absRun2 p t' w).pos)) _ _ (absRun2 p t' w).pos.natAbs htArg hpArg
  rwa [signedInt2_self (absRun2 p t' w).pos] at h

-- Inductive step for `posSign2Body` from `t'` to `t' + 1`.
private theorem sim2_step_posSign2 {p : BinaryMachine.Program} (hp : 0 < p.length)
    {Q D : Nat} {L : Word → Bool} (hQ : p.length ≤ 2 ^ Q) {w : Word} (hn : 2 ≤ w.length)
    {t' : Nat} (htLt : t' + 1 < 2 ^ (w.length ^ D)) (ih : Sim2IH p Q D L w t') :
    ∀ clT, ExpNatRep (sim2Prog p Q D L).body w D clT (t' + 1) →
      ∃ fuel, evalCF2Expr (sim2Prog p Q D L).body fuel (posSign2Body p Q D)
        (.cons w .nil) (.cons clT .nil) = some (decide (0 ≤ (absRun2 p (t' + 1) w).pos)) := by
  intro clT hclT
  let bodies : Sim2Bodies Q D := (sim2Prog p Q D L).body
  have hsame := sim2Prog_body_sameLen2 p Q D L; have hlast := sim2Prog_body_lastNE2 p Q D L
  have hprev := sim2Prog_body_prevSuf2 p Q D L; have hall := sim2Prog_body_allLowerEq p Q D L
  have heqFn := sim2Prog_body_expEq p Q D L; have hiz := sim2Prog_body_expIsZero p Q D L
  let ρ : CFEnv [.word] := .cons w .nil
  let φ : CF2ClosureEnv (sim2Sig Q D) [expNat D] := .cons clT .nil
  let wVar : CF2Expr (sim2Sig Q D) [.word] [expNat D] .word := .var ⟨0, by simp⟩
  let st := (absRun2 p t' w).state; let pos := (absRun2 p t' w).pos; let sym := (absRun2 p t' w).tape pos
  have hstLt : st < 2 ^ Q := lt_of_lt_of_le (absRun2_state_lt p hp w t') hQ
  have hw : ∃ f, evalCF2Expr bodies f wVar ρ φ = some w := exists_eval_var_val bodies ρ φ ⟨0, by simp⟩ (v := w) rfl
  have hiz0 := sim2_call_expIsZero bodies hsame hlast hprev hall hiz ρ φ
    (.passVar ⟨0, by simp⟩ .nil) hn hw (by dsimp only [evalCF2FnArgs, cf2EnvHead, CF2ClosureEnv.get]; exact hclT)
  rw [decide_eq_false (Nat.succ_ne_zero t')] at hiz0
  have htPrev := sim2_mkPrevT hn ρ φ ⟨0, by simp⟩ rfl HEq.rfl ⟨0, by simp⟩ rfl hclT
  have hpPrev := sim2_mkPrevPos hn htLt ih ρ φ ⟨0, by simp⟩ rfl HEq.rfl ⟨0, by simp⟩ rfl hclT
  have hpsExpr := sim2_mkPosSignH ih ρ φ wVar hw (cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil)
    (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact htPrev)
  have hst := sim2_mkStateH ih ρ φ wVar hw (cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil)
    (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact htPrev)
  have hsym0 := sim2_mkTapeSymH ih ρ φ false wVar hw _ hpsExpr
    (cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl (cfPosPrevLam ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil))
    (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact htPrev)
    (by dsimp only [evalCF2FnArgs, cf2EnvHead, cf2EnvTail]; exact hpPrev)
  have hsym1 := sim2_mkTapeSymH ih ρ φ true wVar hw _ hpsExpr
    (cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl (cfPosPrevLam ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil))
    (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact htPrev)
    (by dsimp only [evalCF2FnArgs, cf2EnvHead, cf2EnvTail]; exact hpPrev)
  dsimp only [posSign2Body]
  refine exists_eval_ite bodies ρ φ hiz0 (fun h => by cases h) (fun _ => ?_)
  refine exists_eval_cfDispatch2 bodies ρ φ p wVar _ _ _ _ hstLt hst hsym0 hsym1 ?_
  change ∃ fuel, evalCF2Expr (τ := .bool) bodies fuel _ ρ φ =
    some (decide (0 ≤ (absStep2 p (absRun2 p t' w)).pos))
  cases hlu : BinaryMachine.lookup p st sym with
  | none => rw [absStep2_pos_none hlu]; exact hpsExpr
  | some ins =>
      rw [absStep2_pos_some hlu]
      by_cases hlt : ins.1 < p.length
      · simp only [hlt, ↓reduceIte]
        by_cases h1 : ins.2 = 1
        · simp only [h1, ↓reduceIte]
          have hpz := sim2_call_expIsZero bodies hsame hlast hprev hall hiz ρ φ
            (cfPosPrevLam ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil) hn hw
            (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact hpPrev)
          refine exists_eval_ite bodies ρ φ hpz
            (fun hz => by
              have hpos0 : pos = 0 := Int.natAbs_eq_zero.mp (of_decide_eq_true hz)
              have hneg : decide (0 ≤ pos - 1) = false := by rw [hpos0]; decide
              rw [hneg]; exact ⟨1, rfl⟩)
            (fun hnzp => by
              have hposNe0 : pos ≠ 0 := fun h => by
                have : decide (pos.natAbs = 0) = true := decide_eq_true (Int.natAbs_eq_zero.mpr h)
                rw [this] at hnzp; cases hnzp
              have heqSign : decide (0 ≤ pos - 1) = decide (0 ≤ pos) := decide_eq_decide.mpr (by omega)
              rw [heqSign]; exact hpsExpr)
        · simp only [h1, ↓reduceIte]
          by_cases h2 : ins.2 = 2
          · simp only [h2, ↓reduceIte]
            have hone := expNatRep_one bodies hsame ρ φ w hn ⟨0, by simp⟩ rfl HEq.rfl
            have hpe1 := sim2_call_expEq_max bodies hsame hlast hprev heqFn ρ φ
              (cfPosPrevLam ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl (cfOneLam ⟨0, by simp⟩ rfl .nil)) hn hw
              (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact hpPrev)
              (by dsimp only [evalCF2FnArgs, cf2EnvHead, cf2EnvTail]; exact hone)
            refine exists_eval_ite bodies ρ φ hpsExpr
              (fun hs1 => by
                have hge : 0 ≤ pos := of_decide_eq_true hs1
                rw [decide_eq_true (by omega : 0 ≤ pos + 1)]; exact ⟨1, rfl⟩)
              (fun hs0 => by
                have hlt0 : pos < 0 := by have := of_decide_eq_false hs0; omega
                have hiff : pos.natAbs = 1 ↔ 0 ≤ pos + 1 := by omega
                rw [← decide_eq_decide.mpr hiff]; exact hpe1)
          · simp only [h2, ↓reduceIte]; exact hpsExpr
      · simp only [hlt, ↓reduceIte]; exact hpsExpr

-- Characterize signed-offset equality `signedInt2 pSign pNat = x` via `natAbs` and sign bits.
private theorem signedInt2_eq_iff (pSign : Bool) (pNat : Nat) (x : Int) :
    (decide (pNat = x.natAbs) &&
      (if decide (pNat = 0) then true else (pSign == decide (0 ≤ x)))) =
    decide (signedInt2 pSign pNat = x) := by
  have hiff : ((decide (pNat = x.natAbs) &&
      (if decide (pNat = 0) then true else (pSign == decide (0 ≤ x)))) = true) ↔
      (signedInt2 pSign pNat = x) := by
    cases x with
    | ofNat m => cases pSign <;> by_cases hz : pNat = 0 <;> simp [signedInt2, hz] <;> omega
    | negSucc m => cases pSign <;> by_cases hz : pNat = 0 <;> simp [signedInt2, hz, Int.negSucc_eq] <;> omega
  cases hL : decide (pNat = x.natAbs) && (if decide (pNat = 0) then true else (pSign == decide (0 ≤ x))) with
  | true => rw [decide_eq_true (hiff.mp hL)]
  | false => rw [decide_eq_false (fun h => by rw [hiff.mpr h] at hL; cases hL)]

-- Inductive step for `tapeCell2Body` from `t'` to `t' + 1`.
private theorem sim2_step_tapeCell2 {p : BinaryMachine.Program} (hp : 0 < p.length)
    {Q D : Nat} {L : Word → Bool} (hQ : p.length ≤ 2 ^ Q) {w : Word} (hn : 2 ≤ w.length)
    {t' : Nat} (htLt : t' + 1 < 2 ^ (w.length ^ D)) (ih : Sim2IH p Q D L w t') :
    ∀ (wantBit pSign : Bool) clT clP (pNat : Nat),
      ExpNatRep (sim2Prog p Q D L).body w D clT (t' + 1) →
      ExpNatRep (sim2Prog p Q D L).body w D clP pNat →
      ∃ fuel, evalCF2Expr (sim2Prog p Q D L).body fuel (tapeCell2Body p Q D)
        (.cons wantBit (.cons w (.cons pSign .nil))) (.cons clT (.cons clP .nil)) =
        some (if wantBit then ((absRun2 p (t' + 1) w).tape (signedInt2 pSign pNat) == some true)
              else ((absRun2 p (t' + 1) w).tape (signedInt2 pSign pNat)).isSome) := by
  intro wantBit pSign clT clP pNat hclT hclP
  let bodies : Sim2Bodies Q D := (sim2Prog p Q D L).body
  have hsame := sim2Prog_body_sameLen2 p Q D L; have hlast := sim2Prog_body_lastNE2 p Q D L
  have hprev := sim2Prog_body_prevSuf2 p Q D L; have hall := sim2Prog_body_allLowerEq p Q D L
  have heqFn := sim2Prog_body_expEq p Q D L; have hiz := sim2Prog_body_expIsZero p Q D L
  have htc := sim2Prog_body_tapeCell2 p Q D L
  let ρ : CFEnv [.bool, .word, .bool] := .cons wantBit (.cons w (.cons pSign .nil))
  let φ : CF2ClosureEnv (sim2Sig Q D) [expNat D, expNat D] := .cons clT (.cons clP .nil)
  let wantVar : CF2Expr (sim2Sig Q D) [.bool, .word, .bool] [expNat D, expNat D] .bool := .var ⟨0, by simp⟩
  let wVar : CF2Expr (sim2Sig Q D) [.bool, .word, .bool] [expNat D, expNat D] .word := .var ⟨1, by simp⟩
  let pSignVar : CF2Expr (sim2Sig Q D) [.bool, .word, .bool] [expNat D, expNat D] .bool := .var ⟨2, by simp⟩
  let st := (absRun2 p t' w).state; let pos := (absRun2 p t' w).pos; let sym := (absRun2 p t' w).tape pos
  have hstLt : st < 2 ^ Q := lt_of_lt_of_le (absRun2_state_lt p hp w t') hQ
  have hw : ∃ f, evalCF2Expr bodies f wVar ρ φ = some w := exists_eval_var_val bodies ρ φ ⟨1, by simp⟩ (v := w) rfl
  have hwant : ∃ f, evalCF2Expr bodies f wantVar ρ φ = some wantBit :=
    exists_eval_var_val bodies ρ φ ⟨0, by simp⟩ (v := wantBit) rfl
  have hpSignV : ∃ f, evalCF2Expr bodies f pSignVar ρ φ = some pSign :=
    exists_eval_var_val bodies ρ φ ⟨2, by simp⟩ (v := pSign) rfl
  have hiz0 := sim2_call_expIsZero bodies hsame hlast hprev hall hiz ρ φ
    (.passVar ⟨0, by simp⟩ .nil) hn hw
    (by dsimp only [evalCF2FnArgs, cf2EnvHead, CF2ClosureEnv.get]; exact hclT)
  rw [decide_eq_false (Nat.succ_ne_zero t')] at hiz0
  have htPrev := sim2_mkPrevT hn ρ φ ⟨1, by simp⟩ rfl HEq.rfl ⟨0, by simp⟩ rfl hclT
  have hpPrev := sim2_mkPrevPos hn htLt ih ρ φ ⟨1, by simp⟩ rfl HEq.rfl ⟨0, by simp⟩ rfl hclT
  have hpsExpr := sim2_mkPosSignH ih ρ φ wVar hw (cfStepLam false ⟨1, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil)
    (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact htPrev)
  have hpEq := sim2_call_expEq_max bodies hsame hlast hprev heqFn ρ φ
    (.passVar ⟨1, by simp⟩ (cfPosPrevLam ⟨1, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil)) hn hw
    (by dsimp only [evalCF2FnArgs, cf2EnvHead, CF2ClosureEnv.get]; exact hclP)
    (by dsimp only [evalCF2FnArgs, cf2EnvHead, cf2EnvTail]; exact hpPrev)
  have hpZero := sim2_call_expIsZero bodies hsame hlast hprev hall hiz ρ φ
    (.passVar ⟨1, by simp⟩ .nil) hn hw
    (by dsimp only [evalCF2FnArgs, cf2EnvHead, CF2ClosureEnv.get]; exact hclP)
  have hpSignEq := exists_eval_cfEqBool2 bodies ρ φ hpSignV hpsExpr
  let pAtHeadExpr : CF2Expr (sim2Sig Q D) [.bool, .word, .bool] [expNat D, expNat D] .bool :=
    cfAndTwo (cfExpEq wVar (fun _ => cfLastNE2 wVar)
        (.passVar ⟨1, by simp⟩ (cfPosPrevLam ⟨1, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil)))
      (.ite (cfExpIsZero wVar (.passVar ⟨1, by simp⟩ .nil)) (.boolLit true)
        (cfEqBool2 pSignVar (cfPosSign2 wVar (cfStepLam false ⟨1, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil))))
  have hEqSign : ∃ f, evalCF2Expr bodies f
      (.ite (cfExpIsZero wVar (.passVar ⟨1, by simp⟩ .nil)) (.boolLit true)
        (cfEqBool2 pSignVar (cfPosSign2 wVar (cfStepLam false ⟨1, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil))))
      ρ φ = some (if decide (pNat = 0) then true else (pSign == decide (0 ≤ pos))) :=
    exists_eval_ite bodies ρ φ hpZero
      (fun h1 => by rw [h1]; exact ⟨1, rfl⟩) (fun h0 => by rw [h0]; exact hpSignEq)
  have hAtHead : ∃ f, evalCF2Expr bodies f pAtHeadExpr ρ φ = some (decide (signedInt2 pSign pNat = pos)) := by
    have hev := exists_eval_cfAndTwo bodies ρ φ hpEq (fun _ => hEqSign)
    dsimp only [pAtHeadExpr]; rw [← signedInt2_eq_iff pSign pNat pos]; exact hev
  let tAndCurP : CF2FnArgs (sim2Sig Q D) [.bool, .word, .bool] [expNat D, expNat D] [expNat D, expNat D] :=
    cfStepLam false ⟨1, by simp⟩ rfl ⟨0, by simp⟩ rfl (.passVar ⟨1, by simp⟩ .nil)
  have hrec : ∃ f, evalCF2Expr bodies f (cfTapeCell2 wantVar wVar pSignVar tAndCurP) ρ φ =
      some (if wantBit then ((absRun2 p t' w).tape (signedInt2 pSign pNat) == some true)
            else ((absRun2 p t' w).tape (signedInt2 pSign pNat)).isSome) := by
    dsimp only [cfTapeCell2]
    refine exists_eval_cfCall2_body bodies ρ φ (idxTapeCell2 Q D) (tapeCell2Body p Q D) rfl rfl rfl
      (.cons wantVar (.cons wVar (.cons pSignVar .nil))) tAndCurP (heq_of_eq htc)
      (exists_eval_bargs_cons bodies ρ φ hwant
        (exists_eval_bargs_cons bodies ρ φ hw
          (exists_eval_bargs_cons bodies ρ φ hpSignV (exists_eval_bargs_nil bodies ρ φ)))) ?_
    rw [cf2ClosureEnv_eq_two (evalCF2FnArgs tAndCurP ρ φ)]
    exact ih.tapeOk wantBit pSign _ _ pNat
      (by dsimp only [tAndCurP, evalCF2FnArgs, cf2EnvHead]; exact htPrev)
      (by dsimp only [tAndCurP, evalCF2FnArgs, cf2EnvHead, cf2EnvTail, CF2ClosureEnv.get]; exact hclP)
  have hst := sim2_mkStateH ih ρ φ wVar hw (cfStepLam false ⟨1, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil)
    (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact htPrev)
  have hsym0 := sim2_mkTapeSymH ih ρ φ false wVar hw _ hpsExpr
    (cfStepLam false ⟨1, by simp⟩ rfl ⟨0, by simp⟩ rfl (cfPosPrevLam ⟨1, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil))
    (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact htPrev)
    (by dsimp only [evalCF2FnArgs, cf2EnvHead, cf2EnvTail]; exact hpPrev)
  have hsym1 := sim2_mkTapeSymH ih ρ φ true wVar hw _ hpsExpr
    (cfStepLam false ⟨1, by simp⟩ rfl ⟨0, by simp⟩ rfl (cfPosPrevLam ⟨1, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil))
    (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact htPrev)
    (by dsimp only [evalCF2FnArgs, cf2EnvHead, cf2EnvTail]; exact hpPrev)
  dsimp only [tapeCell2Body]
  refine exists_eval_ite bodies ρ φ hiz0 (fun h => by cases h) (fun _ => ?_)
  refine exists_eval_ite bodies ρ φ hAtHead
    (fun hat => by
      have hsameHead : signedInt2 pSign pNat = (absRun2 p t' w).pos := of_decide_eq_true hat
      refine exists_eval_cfDispatch2 bodies ρ φ p wVar _ _ _ _ hstLt hst hsym0 hsym1 ?_
      change ∃ fuel, evalCF2Expr (τ := .bool) bodies fuel _ ρ φ =
        some (if wantBit then ((absStep2 p (absRun2 p t' w)).tape (signedInt2 pSign pNat) == some true)
              else ((absStep2 p (absRun2 p t' w)).tape (signedInt2 pSign pNat)).isSome)
      cases hlu : BinaryMachine.lookup p st sym with
      | none => rw [absStep2_tape_none hlu]; exact hrec
      | some ins =>
          rw [absStep2_tape_some hlu (signedInt2 pSign pNat)]
          by_cases hlt : ins.1 < p.length
          · simp only [hlt, ↓reduceIte]
            by_cases h12 : ins.2 = 1 ∨ ins.2 = 2
            · have h3 : ins.2 ≠ 3 := by omega
              have h4 : ins.2 ≠ 4 := by omega
              have h5 : ins.2 ≠ 5 := by omega
              simp only [h12, h3, h4, h5, ↓reduceIte]; exact hrec
            · simp only [h12, ↓reduceIte]
              by_cases h3 : ins.2 = 3
              · simp only [h3, ↓reduceIte]; rw [hsameHead, ite_true_val rfl]; cases wantBit <;> exact ⟨1, rfl⟩
              · simp only [h3, ↓reduceIte]
                by_cases h4 : ins.2 = 4
                · simp only [h4, ↓reduceIte]; rw [hsameHead, ite_true_val rfl]
                  refine exists_eval_ite bodies ρ φ hwant
                    (fun hw1 => by subst hw1; exact ⟨1, rfl⟩)
                    (fun hw0 => by subst hw0; exact ⟨1, rfl⟩)
                · simp only [h4, ↓reduceIte]
                  by_cases h5 : ins.2 = 5
                  · simp only [h5, ↓reduceIte]; rw [hsameHead, ite_true_val rfl]; cases wantBit <;> exact ⟨1, rfl⟩
                  · simp only [h5, ↓reduceIte]; exact hrec
          · simp only [hlt, ↓reduceIte]; exact hrec)
    (fun hnot => by
      have hneHead : signedInt2 pSign pNat ≠ pos := of_decide_eq_false hnot
      change ∃ fuel, evalCF2Expr (τ := .bool) bodies fuel _ ρ φ =
        some (if wantBit then ((absStep2 p (absRun2 p t' w)).tape (signedInt2 pSign pNat) == some true)
              else ((absStep2 p (absRun2 p t' w)).tape (signedInt2 pSign pNat)).isSome)
      rw [absStep2_tape_ne p (absRun2 p t' w) hneHead]
      exact hrec)

-- Inductive step for `posBit2Body` from `t'` to `t' + 1`.
private theorem sim2_step_posBit2 {p : BinaryMachine.Program} (hp : 0 < p.length)
    {Q D : Nat} {L : Word → Bool} (hQ : p.length ≤ 2 ^ Q) {w : Word} (hn : 2 ≤ w.length)
    {t' : Nat} (htLt : t' + 1 < 2 ^ (w.length ^ D)) (ih : Sim2IH p Q D L w t') :
    ∀ clT ds, ValidCtr2 w D ds → ExpNatRep (sim2Prog p Q D L).body w D clT (t' + 1) →
      ∃ fuel, evalCF2Expr (sim2Prog p Q D L).body fuel (posBit2Body p Q D)
        (.cons w (envOfFn2 D ds)) (.cons clT .nil) =
        some (Nat.testBit (Int.natAbs (absRun2 p (t' + 1) w).pos) (evalCtr2 w D ds)) := by
  intro clT ds hds hclT
  let bodies : Sim2Bodies Q D := (sim2Prog p Q D L).body
  have hsame := sim2Prog_body_sameLen2 p Q D L
  have hlast := sim2Prog_body_lastNE2 p Q D L
  have hprev := sim2Prog_body_prevSuf2 p Q D L
  have hall := sim2Prog_body_allLowerEq p Q D L
  have hiz := sim2Prog_body_expIsZero p Q D L
  have hpb := sim2Prog_body_posBit2 p Q D L
  let ρ : CFEnv ([.word] ++ repWord D) := .cons w (envOfFn2 D ds)
  let φ : CF2ClosureEnv (sim2Sig Q D) [expNat D] := .cons clT .nil
  let wVar : CF2Expr (sim2Sig Q D) ([.word] ++ repWord D) [expNat D] .word := .var ⟨0, by simp⟩
  let dsVars : Fin D → CF2Expr (sim2Sig Q D) ([.word] ++ repWord D) [expNat D] .word :=
    fun k => cfCastExpr (getElem_cons1_repWord .word D k.1 (by simp [repWord]))
      (.var ⟨k.1 + 1, by simp [repWord]⟩)
  let st := (absRun2 p t' w).state
  let pos := (absRun2 p t' w).pos
  let sym := (absRun2 p t' w).tape pos
  have hstLt : st < 2 ^ Q := lt_of_lt_of_le (absRun2_state_lt p hp w t') hQ
  have hw : ∃ f, evalCF2Expr bodies f wVar ρ φ = some w :=
    exists_eval_var_val bodies ρ φ ⟨0, by simp⟩ (v := w) rfl
  have hdsV : ∀ k : Fin D, ∃ f, evalCF2Expr bodies f (dsVars k) ρ φ = some (ds k) := by
    dsimp only [dsVars]
    intro k
    exact exists_eval_cfWordVar bodies ρ φ (k.1 + 1) (by simp [repWord])
      (getElem_cons1_repWord .word D k.1 (by simp [repWord]))
      (envOfFn2_get_word D ds k (by simp [repWord]))
  have hiz0 := sim2_call_expIsZero bodies hsame hlast hprev hall hiz ρ φ
    (.passVar ⟨0, by simp⟩ .nil) hn hw
    (by dsimp only [evalCF2FnArgs, cf2EnvHead, CF2ClosureEnv.get]; exact hclT)
  rw [decide_eq_false (Nat.succ_ne_zero t')] at hiz0
  have htPrev := sim2_mkPrevT hn ρ φ ⟨0, by simp⟩ rfl HEq.rfl ⟨0, by simp⟩ rfl hclT
  have hpPrev := sim2_mkPrevPos hn htLt ih ρ φ ⟨0, by simp⟩ rfl HEq.rfl ⟨0, by simp⟩ rfl hclT
  have hpsExpr := sim2_mkPosSignH ih ρ φ wVar hw (cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil)
    (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact htPrev)
  have hcurBit : ∃ f, evalCF2Expr bodies f
      (cfPosBit2 wVar dsVars (cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil)) ρ φ =
      some (Nat.testBit pos.natAbs (evalCtr2 w D ds)) := by
    dsimp only [cfPosBit2]
    refine exists_eval_cfCall2_body bodies ρ φ (idxPosBit2 Q D) (posBit2Body p Q D) rfl rfl rfl
      _ _ (heq_of_eq hpb)
      (exists_eval_bargs_cons bodies ρ φ hw (exists_eval_bargs_mkRep bodies ρ φ D dsVars ds hdsV)) ?_
    rw [cf2ClosureEnv_eq_one (evalCF2FnArgs (cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil) ρ φ)]
    exact ih.posBitOk _ ds hds (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact htPrev)
  have hst := sim2_mkStateH ih ρ φ wVar hw (cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil)
    (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact htPrev)
  have hsym0 := sim2_mkTapeSymH ih ρ φ false wVar hw _ hpsExpr
    (cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl (cfPosPrevLam ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil))
    (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact htPrev)
    (by dsimp only [evalCF2FnArgs, cf2EnvHead, cf2EnvTail]; exact hpPrev)
  have hsym1 := sim2_mkTapeSymH ih ρ φ true wVar hw _ hpsExpr
    (cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl (cfPosPrevLam ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil))
    (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact htPrev)
    (by dsimp only [evalCF2FnArgs, cf2EnvHead, cf2EnvTail]; exact hpPrev)
  have mkDec : 0 < pos.natAbs → ∃ f, evalCF2Expr bodies f
      (cfXor2 (cfPosBit2 wVar dsVars (cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil))
        (cfAllLowerEq (.boolLit false) wVar dsVars (cfPosPrevLam ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil)))
      ρ φ = some (Nat.testBit (pos.natAbs - 1) (evalCtr2 w D ds)) := fun hposGt => by
    have hlow := sim2_call_allLowerEq bodies hsame hlast hprev hall ρ φ
      (cfPosPrevLam ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil) hn hds
      (exists_eval_boolLit bodies ρ φ false) hw hdsV
      (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact hpPrev)
    rw [nat_testBit_dec_eq hposGt (evalCtr2 w D ds)]
    exact exists_eval_cfXor2 bodies ρ φ hcurBit hlow
  have mkInc : ∃ f, evalCF2Expr bodies f
      (cfXor2 (cfPosBit2 wVar dsVars (cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil))
        (cfAllLowerEq (.boolLit true) wVar dsVars (cfPosPrevLam ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil)))
      ρ φ = some (Nat.testBit (pos.natAbs + 1) (evalCtr2 w D ds)) := by
    have hlow := sim2_call_allLowerEq bodies hsame hlast hprev hall ρ φ
      (cfPosPrevLam ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil) hn hds
      (exists_eval_boolLit bodies ρ φ true) hw hdsV
      (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact hpPrev)
    rw [nat_testBit_inc_eq pos.natAbs (evalCtr2 w D ds)]
    exact exists_eval_cfXor2 bodies ρ φ hcurBit hlow
  dsimp only [posBit2Body]
  refine exists_eval_ite bodies ρ φ hiz0 (fun h => by cases h) (fun _ => ?_)
  refine exists_eval_cfDispatch2 bodies ρ φ p wVar _ _ _ _ hstLt hst hsym0 hsym1 ?_
  change ∃ fuel, evalCF2Expr (τ := .bool) bodies fuel _ ρ φ =
    some (Nat.testBit (absStep2 p (absRun2 p t' w)).pos.natAbs (evalCtr2 w D ds))
  cases hlu : BinaryMachine.lookup p st sym with
  | none => rw [absStep2_pos_none hlu]; exact hcurBit
  | some ins =>
      rw [absStep2_pos_some hlu]
      by_cases hlt : ins.1 < p.length
      · simp only [hlt, ↓reduceIte]
        by_cases h1 : ins.2 = 1
        · simp only [h1, ↓reduceIte]
          have hpz := sim2_call_expIsZero bodies hsame hlast hprev hall hiz ρ φ
            (cfPosPrevLam ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil) hn hw
            (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact hpPrev)
          refine exists_eval_ite bodies ρ φ hpz
            (fun hz => by
              have hpos0 : pos = 0 := Int.natAbs_eq_zero.mp (of_decide_eq_true hz)
              have h1abs : (pos - 1).natAbs = 1 := by rw [hpos0]; decide
              have hres := sim2_eval_isZeroCtr2 bodies hsame ρ φ hw hdsV
              have hiff : (∀ k : Fin D, (ds k).length = w.length) ↔ evalCtr2 w D ds = 0 :=
                validCtr2_eq_zero_iff hds
              have hdec : decide (∀ k : Fin D, (ds k).length = w.length) =
                  decide (evalCtr2 w D ds = 0) := decide_eq_decide.mpr hiff
              have hbit1 : decide (evalCtr2 w D ds = 0) = Nat.testBit 1 (evalCtr2 w D ds) := by
                cases evalCtr2 w D ds with
                | zero => simp [Nat.testBit_zero]
                | succ m => simp [Nat.testBit_succ, Nat.zero_testBit]
              rw [h1abs, ← hbit1, ← hdec]
              exact hres)
            (fun hnzp => by
              have hposGt : 0 < pos.natAbs := by
                have hne : pos.natAbs ≠ 0 := of_decide_eq_false hnzp; omega
              refine exists_eval_ite bodies ρ φ hpsExpr
                (fun hs1 => by
                  have hge : 0 < pos := by have := of_decide_eq_true hs1; omega
                  rw [show (pos - 1).natAbs = pos.natAbs - 1 by omega]; exact mkDec hposGt)
                (fun hs0 => by
                  have hlt0 : pos < 0 := by have := of_decide_eq_false hs0; omega
                  rw [show (pos - 1).natAbs = pos.natAbs + 1 by omega]; exact mkInc))
        · simp only [h1, ↓reduceIte]
          by_cases h2 : ins.2 = 2
          · simp only [h2, ↓reduceIte]
            refine exists_eval_ite bodies ρ φ hpsExpr
              (fun hs1 => by
                have hge : 0 ≤ pos := of_decide_eq_true hs1
                rw [show (pos + 1).natAbs = pos.natAbs + 1 by omega]; exact mkInc)
              (fun hs0 => by
                have hlt0 : pos < 0 := by have := of_decide_eq_false hs0; omega
                have hposGt : 0 < pos.natAbs := by omega
                rw [show (pos + 1).natAbs = pos.natAbs - 1 by omega]; exact mkDec hposGt)
          · simp only [h2, ↓reduceIte]; exact hcurBit
      · simp only [hlt, ↓reduceIte]; exact hcurBit

-- Inductive step for `stateBit2Body` from `t'` to `t' + 1`.
private theorem sim2_step_stateBit2 {p : BinaryMachine.Program} (hp : 0 < p.length)
    {Q D : Nat} {L : Word → Bool} (hQ : p.length ≤ 2 ^ Q) {w : Word} (hn : 2 ≤ w.length)
    {t' : Nat} (htLt : t' + 1 < 2 ^ (w.length ^ D)) (ih : Sim2IH p Q D L w t') :
    ∀ (j : Fin Q) clT, ExpNatRep (sim2Prog p Q D L).body w D clT (t' + 1) →
      ∃ fuel, evalCF2Expr (sim2Prog p Q D L).body fuel (stateBit2Body p Q D j)
        (.cons w .nil) (.cons clT .nil) = some (Nat.testBit (absRun2 p (t' + 1) w).state j.1) := by
  intro j clT hclT
  let bodies : Sim2Bodies Q D := (sim2Prog p Q D L).body
  have hsame := sim2Prog_body_sameLen2 p Q D L
  have hlast := sim2Prog_body_lastNE2 p Q D L
  have hprev := sim2Prog_body_prevSuf2 p Q D L
  have hall := sim2Prog_body_allLowerEq p Q D L
  have hiz := sim2Prog_body_expIsZero p Q D L
  let ρ : CFEnv [.word] := .cons w .nil
  let φ : CF2ClosureEnv (sim2Sig Q D) [expNat D] := .cons clT .nil
  let wVar : CF2Expr (sim2Sig Q D) [.word] [expNat D] .word := .var ⟨0, by simp⟩
  let st := (absRun2 p t' w).state
  let pos := (absRun2 p t' w).pos
  let sym := (absRun2 p t' w).tape pos
  have hstLt : st < 2 ^ Q := lt_of_lt_of_le (absRun2_state_lt p hp w t') hQ
  have hw : ∃ f, evalCF2Expr bodies f wVar ρ φ = some w := exists_eval_var_val bodies ρ φ ⟨0, by simp⟩ (v := w) rfl
  have hiz0 := sim2_call_expIsZero bodies hsame hlast hprev hall hiz ρ φ (.passVar ⟨0, by simp⟩ .nil) hn hw
    (by dsimp only [evalCF2FnArgs, cf2EnvHead, CF2ClosureEnv.get]; exact hclT)
  rw [decide_eq_false (Nat.succ_ne_zero t')] at hiz0
  have htPrev := sim2_mkPrevT hn ρ φ ⟨0, by simp⟩ rfl HEq.rfl ⟨0, by simp⟩ rfl hclT
  have hpPrev := sim2_mkPrevPos hn htLt ih ρ φ ⟨0, by simp⟩ rfl HEq.rfl ⟨0, by simp⟩ rfl hclT
  have hpsExpr := sim2_mkPosSignH ih ρ φ wVar hw (cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil)
    (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact htPrev)
  have hst := sim2_mkStateH ih ρ φ wVar hw (cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil)
    (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact htPrev)
  have hsym0 := sim2_mkTapeSymH ih ρ φ false wVar hw _ hpsExpr
    (cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl (cfPosPrevLam ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil))
    (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact htPrev)
    (by dsimp only [evalCF2FnArgs, cf2EnvHead, cf2EnvTail]; exact hpPrev)
  have hsym1 := sim2_mkTapeSymH ih ρ φ true wVar hw _ hpsExpr
    (cfStepLam false ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl (cfPosPrevLam ⟨0, by simp⟩ rfl ⟨0, by simp⟩ rfl .nil))
    (by dsimp only [evalCF2FnArgs, cf2EnvHead]; exact htPrev)
    (by dsimp only [evalCF2FnArgs, cf2EnvHead, cf2EnvTail]; exact hpPrev)
  have hrec := hst j
  dsimp only [stateBit2Body]
  refine exists_eval_ite bodies ρ φ hiz0 (fun h => by cases h) (fun _ => ?_)
  refine exists_eval_cfDispatch2 bodies ρ φ p wVar _ _ _ _ hstLt hst hsym0 hsym1 ?_
  change ∃ fuel, evalCF2Expr (τ := .bool) bodies fuel _ ρ φ =
    some (Nat.testBit (absStep2 p (absRun2 p t' w)).state j.1)
  cases hlu : BinaryMachine.lookup p st sym with
  | none => rw [absStep2_state_none hlu]; exact hrec
  | some ins =>
      rw [absStep2_state_some hlu]
      by_cases hlt : ins.1 < p.length
      · by_cases hrange : 1 ≤ ins.2 ∧ ins.2 ≤ 5
        · simp only [hlt, hrange, and_self, ↓reduceIte]; exact ⟨1, rfl⟩
        · simp only [hlt, hrange, and_false, ↓reduceIte]; exact hrec
      · simp only [hlt, false_and, ↓reduceIte]; exact hrec

-- Main 4-way simulation invariant proved by induction on `t < 2 ^ (w.length ^ D)`.
private theorem sim2_sim_ex (p : BinaryMachine.Program) (hp : 0 < p.length)
    (Q D : Nat) (L : Word → Bool) (hQ : p.length ≤ 2 ^ Q) (hD : 2 ≤ D) (w : Word) (hn : 2 ≤ w.length) :
    ∀ (t : Nat), t < 2 ^ (w.length ^ D) → Sim2IH p Q D L w t
  | 0, _ => sim2_base_ex p Q D L hD w hn
  | t' + 1, htLt =>
      have ih := sim2_sim_ex p hp Q D L hQ hD w hn t' (Nat.lt_trans (Nat.lt_succ_self t') htLt)
      ⟨sim2_step_posSign2 hp hQ hn htLt ih, sim2_step_tapeCell2 hp hQ hn htLt ih,
       sim2_step_posBit2 hp hQ hn htLt ih, sim2_step_stateBit2 hp hQ hn htLt ih⟩

-- Completeness of `entryMainBody2` on inputs `2 ≤ w.length`.
private theorem sim2_entryMain_eval {p : BinaryMachine.Program} (hp : 0 < p.length)
    {c k : Nat} {L : Word → Bool}
    (hL : ∀ x : Word, BinaryMachine.evaluate p x (c * 2 ^ (c * (x.length + 2) ^ k)) = some (L x))
    (Q : Nat) (hQ : p.length ≤ 2 ^ Q) (w : Word) (hn : 2 ≤ w.length) :
    ∃ fuel, evalCF2Expr (sim2Prog p Q (c + 2 * k + 4) L).body fuel
      (entryMainBody2 Q (c + 2 * k + 4)) (.cons w .nil) .nil = some (L w) := by
  let D := c + 2 * k + 4
  let Tmax := 2 ^ (w.length ^ D) - 1
  have hD : 2 ≤ D := by omega
  have hpowPos : 1 ≤ 2 ^ (w.length ^ D) := Nat.one_le_pow _ _ (by omega)
  have hTlt : Tmax < 2 ^ (w.length ^ D) := Nat.sub_lt hpowPos (by omega)
  have hevT : BinaryMachine.evaluate p w Tmax = some (L w) :=
    binaryMachine_evaluate_mono_fuel (exp_clock_bound hn) (hL w)
  have habs : absHaltOutput2 p (absRun2 p Tmax w) = some (L w) := by rwa [← absHaltOutput2_eq]
  have hcellVal : ((absRun2 p Tmax w).tape (absRun2 p Tmax w).pos == some true) = L w := by
    dsimp only [absHaltOutput2] at habs
    cases hlu : BinaryMachine.lookup p (absRun2 p Tmax w).state ((absRun2 p Tmax w).tape (absRun2 p Tmax w).pos) with
    | none => simp [hlu] at habs
    | some ins =>
        simp only [hlu, Option.bind_some] at habs
        by_cases h0 : ins.2 = 0
        · simp only [h0, ↓reduceIte] at habs; rw [habs]; cases L w <;> rfl
        · simp only [h0, ↓reduceIte] at habs; cases habs
  let bodies : Sim2Bodies Q D := (sim2Prog p Q D L).body
  have hps := sim2Prog_body_posSign2 p Q D L; have htc := sim2Prog_body_tapeCell2 p Q D L
  have hpb := sim2Prog_body_posBit2 p Q D L
  have hsim := sim2_sim_ex p hp Q D L hQ hD w hn Tmax hTlt
  let ρ : CFEnv [.word] := .cons w .nil; let φ : CF2ClosureEnv (sim2Sig Q D) [] := .nil
  let wVar : CF2Expr (sim2Sig Q D) [.word] [] .word := .var ⟨0, by simp⟩
  have hw : ∃ f, evalCF2Expr bodies f wVar ρ φ = some w := exists_eval_var_val bodies ρ φ ⟨0, by simp⟩ (v := w) rfl
  have hmaxRep : ExpNatRep bodies w D (.mk (.boolLit true) ρ φ) Tmax := expNatRep_max bodies ρ φ w D
  have hpsExpr : ∃ f, evalCF2Expr bodies f (cfPosSign2 wVar (cfMaxLam .nil)) ρ φ =
      some (decide (0 ≤ (absRun2 p Tmax w).pos)) := by
    dsimp only [cfPosSign2]
    refine exists_eval_cfCall2_body bodies ρ φ (idxPosSign2 Q D) (posSign2Body p Q D) rfl rfl rfl
      (.cons wVar .nil) (cfMaxLam .nil) (heq_of_eq hps)
      (exists_eval_bargs_cons bodies ρ φ hw (exists_eval_bargs_nil bodies ρ φ))
      (hsim.signOk (.mk (.boolLit true) ρ φ) hmaxRep)
  have hposBound : (absRun2 p Tmax w).pos.natAbs < 2 ^ (w.length ^ D) :=
    lt_of_le_of_lt (absRun2_pos_bound p w Tmax) hTlt
  let dsVars : Fin D → CF2Expr (sim2Sig Q D) (repWord D ++ [.word]) [] .word := fun k =>
    cfCastExpr (repWord_append_get_left (Γ := [.word]) D k.1 (by simp [repWord]) k.2) (.var ⟨k.1, by simp [repWord]⟩)
  let wVarSub : CF2Expr (sim2Sig Q D) (repWord D ++ [.word]) [] .word :=
    cfCastExpr (repWord_append_get_right D 0 (by simp [repWord]) (by simp) rfl) (.var ⟨D, by simp [repWord]⟩)
  let posCurLam : CF2FnArgs (sim2Sig Q D) [.word] [] [expNat D] :=
    .lam (fty := expNat D) (cfPosBit2 wVarSub dsVars (cfMaxLam .nil)) .nil
  have hposCurRep : ExpNatRep bodies w D (.mk (cfPosBit2 wVarSub dsVars (cfMaxLam .nil)) ρ φ)
      (absRun2 p Tmax w).pos.natAbs := by
    refine ⟨hposBound, fun ds hds => ?_⟩
    let ρ' : CFEnv (repWord D ++ [.word]) := cfEnvAppend (envOfFn2 D ds) ρ
    have hw' : ∃ f, evalCF2Expr bodies f wVarSub ρ' φ = some w :=
      exists_eval_cfWordVar bodies ρ' φ D (by simp [repWord])
        (repWord_append_get_right D 0 (by simp [repWord]) (by simp) rfl)
        (cfEnvAppend_repWord_get_right (envOfFn2 D ds) ρ ⟨0, by simp⟩ (by simp [repWord]))
    have hds' : ∀ j : Fin D, ∃ f, evalCF2Expr bodies f (dsVars j) ρ' φ = some (ds j) := fun j =>
      exists_eval_cfWordVar bodies ρ' φ j.1 (by simp [repWord])
        (repWord_append_get_left (Γ := [.word]) D j.1 (by simp [repWord]) j.2)
        ((cfEnvAppend_get_left (envOfFn2 D ds) ρ j.1 (by simp [repWord]) (by simp [repWord])).trans
          (envOfFn2_get_word D ds j (by simp [repWord])))
    exact exists_eval_cfCall2_body bodies ρ' φ (idxPosBit2 Q D) (posBit2Body p Q D) rfl rfl rfl
      _ _ (heq_of_eq hpb)
      (exists_eval_bargs_cons bodies ρ' φ hw' (exists_eval_bargs_mkRep bodies ρ' φ D dsVars ds hds'))
      (hsim.posBitOk (.mk (.boolLit true) ρ' φ) ds hds (expNatRep_max bodies ρ' φ w D))
  dsimp only [entryMainBody2, cfTapeCell2]
  refine exists_eval_cfCall2_body bodies ρ φ (idxTapeCell2 Q D) (tapeCell2Body p Q D) rfl rfl rfl
    (.cons (.boolLit true) (.cons wVar (.cons (cfPosSign2 wVar (cfMaxLam .nil)) .nil)))
    (cfMaxLam posCurLam) (heq_of_eq htc)
    (exists_eval_bargs_cons bodies ρ φ (exists_eval_boolLit bodies ρ φ true)
      (exists_eval_bargs_cons bodies ρ φ hw
        (exists_eval_bargs_cons bodies ρ φ hpsExpr (exists_eval_bargs_nil bodies ρ φ)))) ?_
  dsimp only [cfMaxLam, posCurLam] at hposCurRep ⊢
  simp only [evalCF2FnArgs]
  have hgoal := hsim.tapeOk true (decide (0 ≤ (absRun2 p Tmax w).pos)) (.mk (.boolLit true) ρ φ)
    (.mk (cfPosBit2 wVarSub dsVars (.lam (.boolLit true) .nil)) ρ φ) (absRun2 p Tmax w).pos.natAbs
    hmaxRep hposCurRep
  simp only [↓reduceIte, signedInt2_self] at hgoal
  rw [hcellVal] at hgoal
  exact hgoal

end Simulation

/-- Completeness theorem (Jones 2001, Theorem 6): every `EXPTIME` language (`InBM_EXPTIME L`)
is decided by a second-order `CONS`-free program (`InConsFreeSO L`). -/
theorem inBM_EXPTIME_implies_consFreeSO {L : Word → Bool} (h : InBM_EXPTIME L) :
    InConsFreeSO L := by
  rcases h with ⟨p, c, k, hL⟩
  have hp : 0 < p.length := by
    cases hpe : p with
    | nil =>
        have h0 := hL []
        rw [hpe] at h0; simp [BinaryMachine.evaluate, BinaryMachine.haltOutput, BinaryMachine.lookup] at h0
    | cons _ _ => exact Nat.succ_pos _
  let Q := p.length; let D := c + 2 * k + 4
  have hQ : p.length ≤ 2 ^ Q := Nat.le_of_lt Nat.lt_two_pow_self
  refine ⟨sim2Prog p Q D L, fun w => ?_⟩
  let P := sim2Prog p Q D L; let bodies : Sim2Bodies Q D := P.body
  let ρ : CFEnv [.word] := .cons w .nil; let φ : CF2ClosureEnv (sim2Sig Q D) [] := .nil
  dsimp only [CF2Prog.eval]
  change ∃ fuel, evalCF2Expr bodies fuel (smallOrMainExpr2 L (entryMainBody2 Q D)) ρ φ = some (L w)
  dsimp only [smallOrMainExpr2]
  cases w with
  | nil =>
      refine exists_eval_ite bodies ρ φ
        (exists_eval_isNil bodies ρ φ (exists_eval_var_val bodies ρ φ ⟨0, by simp⟩ (v := ([] : Word)) rfl))
        (fun _ => ⟨1, rfl⟩) (fun h => by cases h)
  | cons b tl =>
      refine exists_eval_ite bodies ρ φ
        (exists_eval_isNil bodies ρ φ (exists_eval_var_val bodies ρ φ ⟨0, by simp⟩ (v := b :: tl) rfl))
        (fun h => by cases h)
        (fun _ => exists_eval_ite bodies ρ φ
          (exists_eval_isNil bodies ρ φ (exists_eval_tl bodies ρ φ
            (exists_eval_var_val bodies ρ φ ⟨0, by simp⟩ (v := b :: tl) rfl)))
          (fun htl => by
            have hnil : tl = [] := List.isEmpty_iff.mp htl; subst hnil
            refine exists_eval_ite bodies ρ φ
              (exists_eval_hd bodies ρ φ (exists_eval_var_val bodies ρ φ ⟨0, by simp⟩ (v := [b]) rfl))
              (fun hb1 => by subst hb1; exact ⟨1, rfl⟩)
              (fun hb0 => by cases b with | false => exact ⟨1, rfl⟩ | true => simp at hb0))
          (fun htl => by
            have hne : tl ≠ [] := fun h => by subst h; simp at htl
            have hn : 2 ≤ (b :: tl).length := by cases tl with | nil => exact absurd rfl hne | cons _ _ => simp
            exact sim2_entryMain_eval hp hL Q hQ (b :: tl) hn))

/-- Exact characterization of second-order `CONS`-free languages (Jones 2001, Theorem 6):
`InConsFreeSO L ↔ InBM_EXPTIME L` (`CONS-Free₂ = EXPTIME`). -/
theorem consFreeSO_iff_inBM_EXPTIME (L : Word → Bool) :
    InConsFreeSO L ↔ InBM_EXPTIME L :=
  ⟨consFreeSO_implies_inBM_EXPTIME, inBM_EXPTIME_implies_consFreeSO⟩

end PNP.ConsFreePrograms

