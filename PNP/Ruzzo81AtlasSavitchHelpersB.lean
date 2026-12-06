/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Ruzzo81UniformCircuitCore
import PNP.Ruzzo81CircuitATMSimulationCore
import PNP.Ruzzo81UniformNCCharacterizationTheorem
import PNP.Ruzzo81AtlasHelpers
import PNP.Ruzzo81AtlasSavitchHelpers

/-!
# Ruzzo (1981) Atlas Helpers (Part B): Savitch's Theorem (`NSPACE(S) ⊆ ATISP(O((S + log n)²), O(S + log n))`)

Continuation of `PNP.Ruzzo81AtlasSavitchHelpers` housing the midpoint-reachability characterization
(`Reach2Pow`, `nondet_eval_iff_reach2Pow`), the alternating Savitch machine (`savitchATM`), and the
flagship inclusions `nspace_subset_atisp_sq` and `nl_subset_atisp_log_sq`.
-/

set_option autoImplicit false

namespace PNP.Ruzzo81AtlasSavitchHelpersB

open PNP.Ruzzo81UniformCircuitCore
open PNP.Ruzzo81CircuitATMSimulationCore
open PNP.Ruzzo81UniformNCCharacterizationTheorem
open PNP.Ruzzo81AtlasHelpers
open PNP.Ruzzo81AtlasSavitchHelpers

/-! ## Section 3: Savitch's Theorem (`NSPACE(S) ⊆ ATISP(O((S + log n)²), O(S + log n))`) -/

/-- A configuration `c` is an immediate accepting leaf of `M` on input `x`. -/
def IsAcceptLeaf (M : RuzzoATM) (x : Word) (c : Cfg M.numRegs) : Prop :=
  match M.stepNext x.length c with
  | .acc => True
  | .readBit i exp oob => (if h : i < x.length then x[i] == exp else oob) = true
  | _ => False

/-- Every accepting leaf configuration has a valid in-bounds program counter. -/
theorem isAcceptLeaf_lt_prog {M : RuzzoATM} {x : Word} {c : Cfg M.numRegs}
    (h : IsAcceptLeaf M x c) : c.1 < M.prog.length := by
  unfold IsAcceptLeaf RuzzoATM.stepNext at h
  cases hg : M.prog[c.1]? with
  | none => rw [hg] at h; exact False.elim h
  | some _ => exact List.getElem?_eq_some_iff.mp hg |>.1

/-- An accepting leaf evaluates to `true` for every positive fuel bound. -/
theorem eval_of_isAcceptLeaf {M : RuzzoATM} {x : Word} {c : Cfg M.numRegs}
    (h : IsAcceptLeaf M x c) : ∀ t, 1 ≤ t → M.eval x t c = true := by
  intro t ht
  cases t with
  | zero => omega
  | succ t =>
    unfold IsAcceptLeaf at h
    unfold RuzzoATM.eval
    cases hs : M.stepNext x.length c <;> rw [hs] at h <;> simp_all

/-- One non-halting space-bounded step `u →_S^1 v` of a nondeterministic machine `M`. -/
def NondetStepIn (M : RuzzoATM) (n S : Nat) (u v : Cfg M.numRegs) : Prop :=
  u.InSpace S ∧ v.InSpace S ∧
    match M.stepNext n u with
    | .exist c₀ c₁ => v = c₀ ∨ v = c₁
    | .det c' => v = c'
    | _ => False

/-- Any configuration admitting a `NondetStepIn` transition has an in-bounds program counter. -/
theorem nondetStepIn_lt_prog {M : RuzzoATM} {n S : Nat} {u v : Cfg M.numRegs}
    (h : NondetStepIn M n S u v) : u.1 < M.prog.length := by
  rcases h with ⟨_, _, hs⟩
  unfold RuzzoATM.stepNext at hs
  cases hg : M.prog[u.1]? with
  | none => rw [hg] at hs; exact False.elim hs
  | some _ => exact List.getElem?_eq_some_iff.mp hg |>.1

/-- Savitch midpoint reachability relation: `u` reaches `v` in `≤ 2^k` space-`S` steps. -/
def Reach2Pow (M : RuzzoATM) (x : Word) (S : Nat) : Nat → Cfg M.numRegs → Cfg M.numRegs → Prop
  | 0, u, v => u.InSpace S ∧ v.InSpace S ∧ (u = v ∨ NondetStepIn M x.length S u v)
  | k + 1, u, v => ∃ w : Cfg M.numRegs, w.InSpace S ∧ Reach2Pow M x S k u w ∧ Reach2Pow M x S k w v

/-- Both endpoints of a `Reach2Pow` witness satisfy the space bound `S`. -/
theorem reach2Pow_inSpace {M : RuzzoATM} {x : Word} {S k : Nat} {u v : Cfg M.numRegs}
    (h : Reach2Pow M x S k u v) : u.InSpace S ∧ v.InSpace S := by
  induction k generalizing u v with
  | zero => exact ⟨h.1, h.2.1⟩
  | succ k ih =>
    rcases h with ⟨w, _, h1, h2⟩
    exact ⟨(ih h1).1, (ih h2).2⟩

/-- If `u` reaches `v` via `Reach2Pow` and `v.1 < M.prog.length`, then `u.1 < M.prog.length`. -/
theorem reach2Pow_right_lt {M : RuzzoATM} {x : Word} {S k : Nat} {u v : Cfg M.numRegs}
    (h : Reach2Pow M x S k u v) (hv : v.1 < M.prog.length) : u.1 < M.prog.length := by
  induction k generalizing u v with
  | zero =>
    rcases h.2.2 with rfl | hs
    · exact hv
    · exact nondetStepIn_lt_prog hs
  | succ k ih =>
    rcases h with ⟨w, _, h1, h2⟩
    exact ih h1 (ih h2 hv)

/-- Bounded-length space-`S` path from `u` to `v` of at most `d` steps. -/
def NondetPath (M : RuzzoATM) (x : Word) (S : Nat) : Nat → Cfg M.numRegs → Cfg M.numRegs → Prop
  | 0, u, v => u.InSpace S ∧ u = v
  | d + 1, u, v =>
    u.InSpace S ∧ (u = v ∨ ∃ w, NondetStepIn M x.length S u w ∧ NondetPath M x S d w v)

/-- Monotonicity of `NondetPath` under increasing step bounds. -/
theorem nondetPath_mono {M : RuzzoATM} {x : Word} {S d₁ d₂ : Nat} {u v : Cfg M.numRegs}
    (hle : d₁ ≤ d₂) (h : NondetPath M x S d₁ u v) : NondetPath M x S d₂ u v := by
  induction d₁ generalizing d₂ u with
  | zero =>
    rcases h with ⟨hu, rfl⟩
    cases d₂ with
    | zero => exact ⟨hu, rfl⟩
    | succ d₂ => exact ⟨hu, Or.inl rfl⟩
  | succ d₁ ih =>
    cases d₂ with
    | zero => omega
    | succ d₂ =>
      rcases h with ⟨hu, rfl | ⟨w, hs, hp⟩⟩
      · exact ⟨hu, Or.inl rfl⟩
      · exact ⟨hu, Or.inr ⟨w, hs, ih (by omega) hp⟩⟩

/-- Split an `(a + b)`-step `NondetPath` at an intermediate space-bounded configuration `w`. -/
theorem nondetPath_split {M : RuzzoATM} {x : Word} {S a b : Nat} {u v : Cfg M.numRegs}
    (h : NondetPath M x S (a + b) u v) :
    ∃ w : Cfg M.numRegs, w.InSpace S ∧ NondetPath M x S a u w ∧ NondetPath M x S b w v := by
  induction a generalizing u with
  | zero =>
    rw [Nat.zero_add] at h
    have hu : u.InSpace S := by cases b with | zero => exact h.1 | succ b => exact h.1
    exact ⟨u, hu, ⟨hu, rfl⟩, h⟩
  | succ a ih =>
    rw [Nat.succ_add] at h
    rcases h with ⟨hu, heq | ⟨m, hs, hp⟩⟩
    · subst heq
      refine ⟨u, hu, ⟨hu, Or.inl rfl⟩, ?_⟩
      cases b with
      | zero => exact ⟨hu, rfl⟩
      | succ b => exact ⟨hu, Or.inl rfl⟩
    · obtain ⟨w, hw, h1, h2⟩ := ih hp
      exact ⟨w, hw, ⟨hu, Or.inr ⟨m, hs, h1⟩⟩, h2⟩

/-- Convert a `2^k`-step `NondetPath` into a depth-`k` `Reach2Pow` midpoint witness. -/
theorem reach2Pow_of_nondetPath {M : RuzzoATM} {x : Word} {S k : Nat} {u v : Cfg M.numRegs}
    (h : NondetPath M x S (2 ^ k) u v) : Reach2Pow M x S k u v := by
  induction k generalizing u v with
  | zero =>
    rw [Nat.pow_zero] at h
    rcases h with ⟨hu, rfl | ⟨w, hs, hw⟩⟩
    · exact ⟨hu, hu, Or.inl rfl⟩
    · rcases hw with ⟨_, rfl⟩
      exact ⟨hu, hs.2.1, Or.inr hs⟩
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two] at h
    obtain ⟨w, hw, h1, h2⟩ := nondetPath_split h
    exact ⟨w, hw, ih h1, ih h2⟩

/-- Extract a space-bounded accepting `NondetPath` from a `true` nondeterministic evaluation. -/
theorem nondet_eval_true_to_path {M : RuzzoATM} (hnd : M.IsNondet) {x : Word} {S t : Nat}
    {u : Cfg M.numRegs} (hsb : M.SpaceBoundedRun x S t u) (hev : M.eval x t u = true) :
    ∃ v : Cfg M.numRegs, NondetPath M x S t u v ∧ v.1 < M.prog.length ∧ IsAcceptLeaf M x v := by
  induction t generalizing u with
  | zero => simp [RuzzoATM.eval] at hev
  | succ t ih =>
    rcases hsb with ⟨hu, hsb'⟩
    unfold RuzzoATM.eval at hev
    cases hs : M.stepNext x.length u <;> rw [hs] at hev hsb'
    · have hl : IsAcceptLeaf M x u := by unfold IsAcceptLeaf; rw [hs]; trivial
      exact ⟨u, ⟨hu, Or.inl rfl⟩, isAcceptLeaf_lt_prog hl, hl⟩
    · simp at hev
    · rename_i i exp oob
      have hl : IsAcceptLeaf M x u := by unfold IsAcceptLeaf; rw [hs]; exact hev
      exact ⟨u, ⟨hu, Or.inl rfl⟩, isAcceptLeaf_lt_prog hl, hl⟩
    · rename_i c₀ c₁
      simp only [Bool.or_eq_true] at hev
      rcases hev with h0 | h1
      · obtain ⟨v, hp, hv, hl⟩ := ih hsb'.1 h0
        have hc0 : c₀.InSpace S := by cases t with | zero => exact hsb'.1 | succ => exact hsb'.1.1
        exact ⟨v, ⟨hu, Or.inr ⟨c₀, ⟨hu, hc0, by rw [hs]; exact Or.inl rfl⟩, hp⟩⟩, hv, hl⟩
      · obtain ⟨v, hp, hv, hl⟩ := ih hsb'.2 h1
        have hc1 : c₁.InSpace S := by cases t with | zero => exact hsb'.2 | succ => exact hsb'.2.1
        exact ⟨v, ⟨hu, Or.inr ⟨c₁, ⟨hu, hc1, by rw [hs]; exact Or.inr rfl⟩, hp⟩⟩, hv, hl⟩
    · exfalso
      rcases u with ⟨pc, regs⟩
      unfold RuzzoATM.stepNext at hs
      cases hg : M.prog[pc]? with
      | none => rw [hg] at hs; cases hs
      | some ins => rw [hg] at hs; cases ins <;> simp at hs; exact hnd _ (List.mem_of_getElem? hg) _ _ rfl
    · rename_i c'
      obtain ⟨v, hp, hv, hl⟩ := ih hsb' hev
      have hc' : c'.InSpace S := by cases t with | zero => exact hsb' | succ => exact hsb'.1
      exact ⟨v, ⟨hu, Or.inr ⟨c', ⟨hu, hc', by rw [hs]⟩, hp⟩⟩, hv, hl⟩

/-- Reflexive-transitive closure of `NondetStepIn`. -/
inductive ReachStar (M : RuzzoATM) (x : Word) (S : Nat) : Cfg M.numRegs → Cfg M.numRegs → Prop
  | refl (u : Cfg M.numRegs) : ReachStar M x S u u
  | step {u w v : Cfg M.numRegs} : NondetStepIn M x.length S u w → ReachStar M x S w v → ReachStar M x S u v

/-- Transitivity of the reflexive-transitive closure `ReachStar`. -/
theorem reachStar_trans {M : RuzzoATM} {x : Word} {S : Nat} {u w v : Cfg M.numRegs}
    (h₁ : ReachStar M x S u w) (h₂ : ReachStar M x S w v) : ReachStar M x S u v := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Every `Reach2Pow` witness induces a `ReachStar` reachability derivation. -/
theorem reach2Pow_to_reachStar {M : RuzzoATM} {x : Word} {S k : Nat} {u v : Cfg M.numRegs}
    (h : Reach2Pow M x S k u v) : ReachStar M x S u v := by
  induction k generalizing u v with
  | zero =>
    rcases h.2.2 with rfl | hs
    · exact .refl _
    · exact .step hs (.refl _)
  | succ k ih =>
    rcases h with ⟨w, _, h1, h2⟩
    exact reachStar_trans (ih h1) (ih h2)

/-- A halting nondeterministic machine evaluating to `false` cannot reach an accepting leaf. -/
theorem not_acceptLeaf_of_eval_false {M : RuzzoATM} (hnd : M.IsNondet) {x : Word} {S : Nat}
    {u v : Cfg M.numRegs} (hr : ReachStar M x S u v) :
    ∀ t, M.HaltsIn x t u → M.eval x t u = false → ¬ IsAcceptLeaf M x v := by
  induction hr with
  | refl u =>
    intro t hh hev hl
    cases t with
    | zero => exact hh
    | succ t =>
      unfold RuzzoATM.eval at hev
      unfold IsAcceptLeaf at hl
      cases hs : M.stepNext x.length u <;> rw [hs] at hev hl <;> simp_all
  | @step u w v hstep _ ih =>
    intro t hh hev
    cases t with
    | zero => exact False.elim hh
    | succ t =>
      rcases hstep with ⟨_, _, hs_rel⟩
      unfold RuzzoATM.HaltsIn at hh
      unfold RuzzoATM.eval at hev
      cases hs : M.stepNext x.length u <;> rw [hs] at hh hev hs_rel
      · cases hs_rel
      · cases hs_rel
      · cases hs_rel
      · simp only [Bool.or_eq_false_iff] at hev
        rcases hs_rel with rfl | rfl
        · exact ih t hh.1 hev.1
        · exact ih t hh.2 hev.2
      · exfalso
        rcases u with ⟨pc, regs⟩
        unfold RuzzoATM.stepNext at hs
        cases hg : M.prog[pc]? with
        | none => rw [hg] at hs; cases hs
        | some ins => rw [hg] at hs; cases ins <;> simp at hs; exact hnd _ (List.mem_of_getElem? hg) _ _ rfl
      · subst hs_rel; exact ih t hh hev

/-- Exact Savitch characterization: `M.eval = true` iff an accepting leaf is `Reach2Pow`-reachable. -/
theorem nondet_eval_iff_reach2Pow {M : RuzzoATM} (hnd : M.IsNondet) {x : Word} {S t k : Nat}
    {u : Cfg M.numRegs} (hh : M.HaltsIn x t u) (hsb : M.SpaceBoundedRun x S t u) (hle : t ≤ 2 ^ k) :
    M.eval x t u = true ↔
      ∃ v : Cfg M.numRegs, v.InSpace S ∧ v.1 < M.prog.length ∧ Reach2Pow M x S k u v ∧ IsAcceptLeaf M x v := by
  constructor
  · intro hev
    obtain ⟨v, hp, hv, hl⟩ := nondet_eval_true_to_path hnd hsb hev
    have hr := reach2Pow_of_nondetPath (nondetPath_mono hle hp)
    exact ⟨v, (reach2Pow_inSpace hr).2, hv, hr, hl⟩
  · rintro ⟨v, _, _, hr, hl⟩
    cases hev : M.eval x t u
    · exfalso; exact not_acceptLeaf_of_eval_false hnd (reach2Pow_to_reachStar hr) t hh hev hl
    · rfl

private def instrMaxTarget {R : Nat} : Instr R → Nat
  | .checkInputBit _ _ _ | .accept | .reject => 0
  | .branchExist q₀ q₁ | .branchUniv q₀ q₁ => max q₀ q₁
  | .goto q | .setConst _ _ q | .copy _ _ q | .loadLen _ q | .shlBit _ _ q
  | .shr _ q | .inc _ q | .dec _ q => q
  | .branchZero _ q₀ q₁ | .branchOdd _ q₀ q₁ => max q₀ q₁

private def savMaxTarget (M : RuzzoATM) : Nat :=
  M.prog.foldl (fun acc ins => max acc (instrMaxTarget ins)) M.prog.length

private theorem le_savMaxTarget_aux {R : Nat} (init : Nat) (l : List (Instr R))
    (_h : init ≤ l.foldl (fun acc ins => max acc (instrMaxTarget ins)) init) : True := trivial

private theorem savMaxTarget_mem {R : Nat} (init : Nat) (l : List (Instr R)) {ins : Instr R}
    (hm : ins ∈ l) :
    instrMaxTarget ins ≤ l.foldl (fun acc i => max acc (instrMaxTarget i)) init := by
  have hge : ∀ (a : Nat) (xs : List (Instr R)),
      a ≤ xs.foldl (fun acc i => max acc (instrMaxTarget i)) a := by
    intro a xs
    induction xs generalizing a with
    | nil => exact le_refl _
    | cons x xs ih =>
      simp only [List.foldl_cons]
      exact le_trans (le_max_left _ _) (ih _)
  induction l generalizing init with
  | nil => cases hm
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact le_trans (le_max_right _ _) (hge _ xs)
    · exact ih _ hmem

private def savRegU (R R_H : Nat) (h : 10 + 3 * R ≤ R_H) (hR : 0 < R) (j : Nat) : Fin R_H :=
  if hj : j < R then ⟨10 + j, by omega⟩ else ⟨10, by omega⟩

private def savRegV (R R_H : Nat) (h : 10 + 3 * R ≤ R_H) (hR : 0 < R) (j : Nat) : Fin R_H :=
  if hj : j < R then ⟨10 + R + j, by omega⟩ else ⟨10 + R, by omega⟩

private def savRegW (R R_H : Nat) (h : 10 + 3 * R ≤ R_H) (hR : 0 < R) (j : Nat) : Fin R_H :=
  if hj : j < R then ⟨10 + 2 * R + j, by omega⟩ else ⟨10 + 2 * R, by omega⟩

private def padRuzzo {R : Nat} (k : Nat) (blk : List (Instr R)) : List (Instr R) :=
  blk ++ List.replicate (k - blk.length) .reject

private theorem padRuzzo_length {R : Nat} {k : Nat} {blk : List (Instr R)} (h : blk.length ≤ k) :
    (padRuzzo k blk).length = k := by
  simp [padRuzzo, Nat.add_sub_of_le h]

private theorem hasBlock_padRuzzo_get {H : RuzzoATM} {off k i : Nat} {blk : List (Instr H.numRegs)}
    {ins : Instr H.numRegs} (hb : HasBlock H off (padRuzzo k blk))
    (hle : blk.length ≤ k) (hi : blk[i]? = some ins) : H.prog[off + i]? = some ins := by
  have hil : i < blk.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at hi
    cases hi
  have h1 := hb i (by rw [padRuzzo_length hle]; omega)
  have h2 : (padRuzzo k blk)[i]'(by rw [padRuzzo_length hle]; omega) = blk[i] := by
    dsimp [padRuzzo]; exact List.getElem_append_left hil
  rw [List.getElem?_eq_getElem hil] at hi
  rw [h1, h2]; exact congrArg some (Option.some.inj hi)

private def savBuildTable {R : Nat} (stride : Nat) (arm : Nat → Nat → List (Instr R)) :
    Nat → Nat → Nat → List (Instr R)
  | _, 0, _ => []
  | pc, k + 1, off => arm pc off ++ savBuildTable stride arm (pc + 1) k (off + stride)

private theorem savBuildTable_length {R : Nat} (stride : Nat) (arm : Nat → Nat → List (Instr R))
    (hlen : ∀ pc off, (arm pc off).length = stride) (pc k off : Nat) :
    (savBuildTable stride arm pc k off).length = stride * k := by
  induction k generalizing pc off with
  | zero => simp [savBuildTable]
  | succ k ih => simp [savBuildTable, hlen, ih]; ring

private theorem savBuildTable_hasArm {H : RuzzoATM} (stride : Nat)
    (arm : Nat → Nat → List (Instr H.numRegs))
    (hlen : ∀ pc off, (arm pc off).length = stride) :
    ∀ (k basePc off baseOff : Nat),
      HasBlock H baseOff (savBuildTable stride arm basePc k off) →
      ∀ pc, basePc ≤ pc → pc < basePc + k →
        HasBlock H (baseOff + stride * (pc - basePc)) (arm pc (off + stride * (pc - basePc))) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ h1 h2; omega
  | succ k ih =>
    intro basePc off baseOff hb pc hge hlt
    by_cases heq : pc = basePc
    · subst heq
      simpa using hb.append_left
    · have hbR := hb.append_right
      rw [hlen] at hbR
      have hrec := ih (basePc + 1) (off + stride) (baseOff + stride) hbR pc (by omega) (by omega)
      have heq1 : baseOff + stride + stride * (pc - (basePc + 1)) =
          baseOff + stride * (pc - basePc) := by
        rw [show pc - basePc = (pc - (basePc + 1)) + 1 by omega, Nat.mul_succ]; ring
      have heq2 : off + stride + stride * (pc - (basePc + 1)) =
          off + stride * (pc - basePc) := by
        rw [show pc - basePc = (pc - (basePc + 1)) + 1 by omega, Nat.mul_succ]; ring
      rwa [heq1, heq2] at hrec

private def savLeafArm (M : RuzzoATM) (RSub : Nat) (hR : 0 < M.numRegs) (_oReject pc _off : Nat) :
    List (Instr (10 + 3 * M.numRegs + RSub)) :=
  let R := M.numRegs
  let R_H := 10 + 3 * R + RSub
  let vReg := savRegV R R_H (by omega) hR
  padRuzzo 2 <|
    match M.prog[pc]? with
    | some .accept => [.accept]
    | some (.checkInputBit idx exp oob) => [.checkInputBit (vReg idx.1) exp oob]
    | _ => [.reject]

private theorem savLeafArm_length (M : RuzzoATM) (RSub : Nat) (hR : 0 < M.numRegs)
    (oReject pc off : Nat) : (savLeafArm M RSub hR oReject pc off).length = 2 := by
  unfold savLeafArm; apply padRuzzo_length
  cases M.prog[pc]? with
  | none => simp
  | some ins => cases ins <;> simp

private def savStepArm (M : RuzzoATM) (RSub : Nat) (hR : 0 < M.numRegs)
    (oCmpWV pc off : Nat) : List (Instr (10 + 3 * M.numRegs + RSub)) :=
  let R := M.numRegs
  let R_H := 10 + 3 * R + RSub
  let rWPc : Fin R_H := ⟨4, by omega⟩
  let uReg := savRegU R R_H (by omega) hR
  let wReg := savRegW R R_H (by omega) hR
  padRuzzo 4 <|
    match M.prog[pc]? with
    | some (.branchExist q₀ q₁) =>
      [.branchExist (off + 2) (off + 3), .reject,
       .setConst rWPc q₀ oCmpWV, .setConst rWPc q₁ oCmpWV]
    | some (.goto q) => [.setConst rWPc q oCmpWV]
    | some (.branchZero r qZ qP) =>
      [.branchZero (uReg r.1) (off + 1) (off + 2),
       .setConst rWPc qZ oCmpWV, .setConst rWPc qP oCmpWV]
    | some (.branchOdd r qE qO) =>
      [.branchOdd (uReg r.1) (off + 1) (off + 2),
       .setConst rWPc qE oCmpWV, .setConst rWPc qO oCmpWV]
    | some (.setConst d val q) => [.setConst (wReg d.1) val (off + 1), .setConst rWPc q oCmpWV]
    | some (.copy d sr q) => [.copy (wReg d.1) (wReg sr.1) (off + 1), .setConst rWPc q oCmpWV]
    | some (.loadLen d q) => [.loadLen (wReg d.1) (off + 1), .setConst rWPc q oCmpWV]
    | some (.shlBit d b q) => [.shlBit (wReg d.1) b (off + 1), .setConst rWPc q oCmpWV]
    | some (.shr d q) => [.shr (wReg d.1) (off + 1), .setConst rWPc q oCmpWV]
    | some (.inc d q) => [.inc (wReg d.1) (off + 1), .setConst rWPc q oCmpWV]
    | some (.dec d q) => [.dec (wReg d.1) (off + 1), .setConst rWPc q oCmpWV]
    | _ => [.reject]

private theorem savStepArm_length (M : RuzzoATM) (RSub : Nat) (hR : 0 < M.numRegs)
    (oCmpWV pc off : Nat) : (savStepArm M RSub hR oCmpWV pc off).length = 4 := by
  unfold savStepArm; apply padRuzzo_length
  cases M.prog[pc]? with
  | none => simp
  | some ins => cases ins <;> simp

private structure SavBlocks (R_H : Nat) where
  bSub : List (Instr R_H)
  bSetup : List (Instr R_H)
  bVerifyV : List (Instr R_H)
  bReachHead : List (Instr R_H)
  bRec : List (Instr R_H)
  bLeft : List (Instr R_H)
  bRight : List (Instr R_H)
  bBase : List (Instr R_H)
  bBaseStep : List (Instr R_H)
  bCmpWV : List (Instr R_H)
  bReject : List (Instr R_H)
  bLeafTab : List (Instr R_H)
  bStepTab : List (Instr R_H)

private def mkSavBlocks {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs)
    (cS dS cT dT : Nat) (sub : BoundSubroutine T S f) :
    SavBlocks (10 + 3 * M.numRegs + sub.numRegs) :=
  let R := M.numRegs
  let P := M.prog.length
  let R_H := 10 + 3 * R + sub.numRegs
  let rS : Fin R_H := ⟨0, by omega⟩; let rDepth : Fin R_H := ⟨1, by omega⟩
  let rUPc : Fin R_H := ⟨2, by omega⟩; let rVPc : Fin R_H := ⟨3, by omega⟩
  let rWPc : Fin R_H := ⟨4, by omega⟩; let rTmp1 : Fin R_H := ⟨5, by omega⟩
  let rTmp2 : Fin R_H := ⟨6, by omega⟩; let rCnt : Fin R_H := ⟨8, by omega⟩
  let uReg := savRegU R R_H (by omega) hR
  let vReg := savRegV R R_H (by omega) hR
  let wReg := savRegW R R_H (by omega) hR
  let subReg : Fin sub.numRegs → Fin R_H := fun r => ⟨10 + 3 * R + r.1, by omega⟩
  let rSub0 : Fin R_H := subReg ⟨0, sub.numRegs_pos⟩
  let oSetup := sub.prog.length; let oS2 := oSetup + 1 + 4 * cS
  let oD2 := oS2 + 1 + 4 * cT; let oZ := oD2 + 1 + R
  let oVerifyV := oSetup + 13 + 4 * cS + 4 * cT + 8 * R
  let oReachLoop := oVerifyV + 2 * P + 2; let oRec := oReachLoop + 1
  let oLeft := oRec + 11 + 7 * R; let oRight := oLeft + R + 2
  let oBase := oRight + R + 2; let oBaseStep := oBase + 10 * R + 11
  let oCmpWV := oBaseStep + R + 2 * P + 2; let oReject := oCmpWV + 10 * R + 11
  let oLeafTab := oReject + 1; let oStepTab := oLeafTab + 2 * P
  { bSub := relocateSub sub.prog subReg 0 oSetup
    bSetup :=
      [.setConst rS dS (oSetup + 1)] ++ addMultChain rS rSub0 rTmp1 cS (oSetup + 1) ++
      [.setConst rDepth dT (oS2 + 1)] ++ addMultChain rDepth rSub0 rTmp1 cT (oS2 + 1) ++
      [.setConst rUPc 0 (oD2 + 1)] ++ zeroRegsChain uReg 0 R (oD2 + 1) ++
      [.setConst rCnt (bitWidth P) (oZ + 1)] ++ guessBitsBlock rVPc rCnt rTmp1 (oZ + 1) (oZ + 8) ++
      [.copy rCnt rS (oZ + 9)] ++ guessRegsChain vReg rCnt rTmp1 0 R (oZ + 9) ++
      [.branchUniv oVerifyV oReachLoop]
    bVerifyV := [.copy rTmp1 rVPc (oVerifyV + 1)] ++
      pcDispChain rTmp1 2 P (oVerifyV + 1) oLeafTab oReject
    bReachHead := [.branchZero rDepth oBase oRec]
    bRec := [.dec rDepth (oRec + 1), .setConst rCnt (bitWidth P) (oRec + 2)] ++
      guessBitsBlock rWPc rCnt rTmp1 (oRec + 2) (oRec + 9) ++
      [.copy rCnt rS (oRec + 10)] ++ guessRegsChain wReg rCnt rTmp1 0 R (oRec + 10) ++
      [.branchUniv oLeft oRight]
    bLeft := [.copy rVPc rWPc (oLeft + 1)] ++ copyChain wReg vReg 0 R (oLeft + 1) ++
      [.goto oReachLoop]
    bRight := [.copy rUPc rWPc (oRight + 1)] ++ copyChain wReg uReg 0 R (oRight + 1) ++
      [.goto oReachLoop]
    bBase := cmpEqBlock rUPc rVPc rTmp1 rTmp2 oBase (oBase + 10) oBaseStep ++
      cmpRegsEqChain uReg vReg rTmp1 rTmp2 0 R (oBase + 10) oBaseStep ++ [.accept]
    bBaseStep := copyChain uReg wReg 0 R oBaseStep ++
      [.copy rTmp1 rUPc (oBaseStep + R + 1)] ++
      pcDispChain rTmp1 4 P (oBaseStep + R + 1) oStepTab oReject
    bCmpWV := cmpEqBlock rWPc rVPc rTmp1 rTmp2 oCmpWV (oCmpWV + 10) oReject ++
      cmpRegsEqChain wReg vReg rTmp1 rTmp2 0 R (oCmpWV + 10) oReject ++ [.accept]
    bReject := [.reject]
    bLeafTab := savBuildTable 2 (savLeafArm M sub.numRegs hR oReject) 0 P oLeafTab
    bStepTab := savBuildTable 4 (savStepArm M sub.numRegs hR oCmpWV) 0 P oStepTab }

private theorem sav_bStepTab_eq {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs)
    (cS dS cT dT : Nat) (sub : BoundSubroutine T S f) {a b : Nat}
    (ha : sub.prog.length + 13 + 4 * cS + 4 * cT + 8 * M.numRegs + 2 * M.prog.length + 2 + 1 +
      11 + 7 * M.numRegs + M.numRegs + 2 + M.numRegs + 2 + 10 * M.numRegs + 11 +
      M.numRegs + 2 * M.prog.length + 2 = a)
    (hb : sub.prog.length + 13 + 4 * cS + 4 * cT + 8 * M.numRegs + 2 * M.prog.length + 2 + 1 +
      11 + 7 * M.numRegs + M.numRegs + 2 + M.numRegs + 2 + 10 * M.numRegs + 11 +
      M.numRegs + 2 * M.prog.length + 2 + 10 * M.numRegs + 11 + 1 + 2 * M.prog.length = b) :
    (mkSavBlocks M hR cS dS cT dT sub).bStepTab =
      savBuildTable 4 (savStepArm M sub.numRegs hR a) 0 M.prog.length b := by
  subst ha hb; rfl

private def savitchATM {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs)
    (cS dS cT dT : Nat) (sub : BoundSubroutine T S f) : RuzzoATM :=
  ⟨10 + 3 * M.numRegs + sub.numRegs,
    let B := mkSavBlocks M hR cS dS cT dT sub
    B.bSub ++ (B.bSetup ++ (B.bVerifyV ++ (B.bReachHead ++ (B.bRec ++
      (B.bLeft ++ (B.bRight ++ (B.bBase ++ (B.bBaseStep ++
        (B.bCmpWV ++ (B.bReject ++ (B.bLeafTab ++ B.bStepTab)))))))))))⟩

private theorem sav_bSub_length {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs) (cS dS cT dT : Nat)
    (sub : BoundSubroutine T S f) : (mkSavBlocks M hR cS dS cT dT sub).bSub.length = sub.prog.length := by
  simp [mkSavBlocks]

private theorem sav_bSetup_length {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs) (cS dS cT dT : Nat)
    (sub : BoundSubroutine T S f) :
    (mkSavBlocks M hR cS dS cT dT sub).bSetup.length = 13 + 4 * cS + 4 * cT + 8 * M.numRegs := by
  simp [mkSavBlocks, guessBitsBlock]; ring

private theorem sav_bVerifyV_length {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs) (cS dS cT dT : Nat)
    (sub : BoundSubroutine T S f) : (mkSavBlocks M hR cS dS cT dT sub).bVerifyV.length = 2 * M.prog.length + 2 := by
  simp [mkSavBlocks]

private theorem sav_bReachHead_length {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs) (cS dS cT dT : Nat)
    (sub : BoundSubroutine T S f) : (mkSavBlocks M hR cS dS cT dT sub).bReachHead.length = 1 := rfl

private theorem sav_bRec_length {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs) (cS dS cT dT : Nat)
    (sub : BoundSubroutine T S f) : (mkSavBlocks M hR cS dS cT dT sub).bRec.length = 11 + 7 * M.numRegs := by
  simp [mkSavBlocks, guessBitsBlock]; ring

private theorem sav_bLeft_length {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs) (cS dS cT dT : Nat)
    (sub : BoundSubroutine T S f) : (mkSavBlocks M hR cS dS cT dT sub).bLeft.length = M.numRegs + 2 := by
  simp [mkSavBlocks]

private theorem sav_bRight_length {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs) (cS dS cT dT : Nat)
    (sub : BoundSubroutine T S f) : (mkSavBlocks M hR cS dS cT dT sub).bRight.length = M.numRegs + 2 := by
  simp [mkSavBlocks]

private theorem sav_bBase_length {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs) (cS dS cT dT : Nat)
    (sub : BoundSubroutine T S f) : (mkSavBlocks M hR cS dS cT dT sub).bBase.length = 10 * M.numRegs + 11 := by
  simp [mkSavBlocks]; ring

private theorem sav_bBaseStep_length {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs) (cS dS cT dT : Nat)
    (sub : BoundSubroutine T S f) :
    (mkSavBlocks M hR cS dS cT dT sub).bBaseStep.length = M.numRegs + 2 * M.prog.length + 2 := by
  simp [mkSavBlocks]; ring

private theorem sav_bCmpWV_length {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs) (cS dS cT dT : Nat)
    (sub : BoundSubroutine T S f) : (mkSavBlocks M hR cS dS cT dT sub).bCmpWV.length = 10 * M.numRegs + 11 := by
  simp [mkSavBlocks]; ring

private theorem sav_bReject_length {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs) (cS dS cT dT : Nat)
    (sub : BoundSubroutine T S f) : (mkSavBlocks M hR cS dS cT dT sub).bReject.length = 1 := rfl

private theorem sav_bLeafTab_length {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs) (cS dS cT dT : Nat)
    (sub : BoundSubroutine T S f) : (mkSavBlocks M hR cS dS cT dT sub).bLeafTab.length = 2 * M.prog.length :=
  savBuildTable_length 2 (savLeafArm M sub.numRegs hR _) (savLeafArm_length M sub.numRegs hR _) _ _ _

private theorem sav_bStepTab_length {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs) (cS dS cT dT : Nat)
    (sub : BoundSubroutine T S f) : (mkSavBlocks M hR cS dS cT dT sub).bStepTab.length = 4 * M.prog.length :=
  savBuildTable_length 4 (savStepArm M sub.numRegs hR _) (savStepArm_length M sub.numRegs hR _) _ _ _

private theorem savRegU_inj {R R_H : Nat} (h : 10 + 3 * R ≤ R_H) (hR : 0 < R) :
    ∀ a b, a < R → b < R → savRegU R R_H h hR a = savRegU R R_H h hR b → a = b := fun a b ha hb heq => by
  simp only [savRegU, ha, hb, ↓reduceDIte, Fin.ext_iff] at heq; omega

private theorem savRegV_inj {R R_H : Nat} (h : 10 + 3 * R ≤ R_H) (hR : 0 < R) :
    ∀ a b, a < R → b < R → savRegV R R_H h hR a = savRegV R R_H h hR b → a = b := fun a b ha hb heq => by
  simp only [savRegV, ha, hb, ↓reduceDIte, Fin.ext_iff] at heq; omega

private theorem savRegW_inj {R R_H : Nat} (h : 10 + 3 * R ≤ R_H) (hR : 0 < R) :
    ∀ a b, a < R → b < R → savRegW R R_H h hR a = savRegW R R_H h hR b → a = b := fun a b ha hb heq => by
  simp only [savRegW, ha, hb, ↓reduceDIte, Fin.ext_iff] at heq; omega

private theorem savRegU_ge10 {R R_H : Nat} (h : 10 + 3 * R ≤ R_H) (hR : 0 < R) (j : Nat) :
    10 ≤ (savRegU R R_H h hR j).1 ∧ (savRegU R R_H h hR j).1 < 10 + R := by
  dsimp [savRegU]; split_ifs <;> dsimp <;> omega

private theorem savRegV_ge {R R_H : Nat} (h : 10 + 3 * R ≤ R_H) (hR : 0 < R) (j : Nat) :
    10 + R ≤ (savRegV R R_H h hR j).1 ∧ (savRegV R R_H h hR j).1 < 10 + 2 * R := by
  dsimp [savRegV]; split_ifs <;> dsimp <;> omega

private theorem savRegW_ge {R R_H : Nat} (h : 10 + 3 * R ≤ R_H) (hR : 0 < R) (j : Nat) :
    10 + 2 * R ≤ (savRegW R R_H h hR j).1 ∧ (savRegW R R_H h hR j).1 < 10 + 3 * R := by
  dsimp [savRegW]; split_ifs <;> dsimp <;> omega

private theorem savRegU_ne_V {R R_H : Nat} (h : 10 + 3 * R ≤ R_H) (hR : 0 < R) (a b : Nat) :
    savRegU R R_H h hR a ≠ savRegV R R_H h hR b :=
  have hu := savRegU_ge10 h hR a; have hv := savRegV_ge h hR b; Fin.ne_of_val_ne (by omega)

private theorem savRegU_ne_W {R R_H : Nat} (h : 10 + 3 * R ≤ R_H) (hR : 0 < R) (a b : Nat) :
    savRegU R R_H h hR a ≠ savRegW R R_H h hR b :=
  have hu := savRegU_ge10 h hR a; have hw := savRegW_ge h hR b; Fin.ne_of_val_ne (by omega)

private theorem savRegV_ne_W {R R_H : Nat} (h : 10 + 3 * R ≤ R_H) (hR : 0 < R) (a b : Nat) :
    savRegV R R_H h hR a ≠ savRegW R R_H h hR b :=
  have hv := savRegV_ge h hR a; have hw := savRegW_ge h hR b; Fin.ne_of_val_ne (by omega)

private theorem sav_univ_step {H : RuzzoATM} {x : Word} {S pc q₀ q₁ t : Nat} {regs : Fin H.numRegs → Nat}
    (hp : H.prog[pc]? = some (.branchUniv q₀ q₁)) (hsp : Cfg.InSpace S (pc, regs)) :
    (H.HaltsIn x (t + 1) (pc, regs) ↔ H.HaltsIn x t (q₀, regs) ∧ H.HaltsIn x t (q₁, regs)) ∧
    (H.SpaceBoundedRun x S (t + 1) (pc, regs) ↔
      H.SpaceBoundedRun x S t (q₀, regs) ∧ H.SpaceBoundedRun x S t (q₁, regs)) ∧
    H.eval x (t + 1) (pc, regs) = (H.eval x t (q₀, regs) && H.eval x t (q₁, regs)) := by
  have hs := H.stepNext_branchUniv (n := x.length) (regs := regs) hp
  refine ⟨by conv_lhs => unfold RuzzoATM.HaltsIn; rw [hs],
    by (conv_lhs => unfold RuzzoATM.SpaceBoundedRun; rw [hs]); exact ⟨fun h => h.2, fun h => ⟨hsp, h⟩⟩,
    by conv_lhs => unfold RuzzoATM.eval; rw [hs]⟩

private theorem sav_exist_step {H : RuzzoATM} {x : Word} {S pc q₀ q₁ t : Nat} {regs : Fin H.numRegs → Nat}
    (hp : H.prog[pc]? = some (.branchExist q₀ q₁)) (hsp : Cfg.InSpace S (pc, regs)) :
    (H.HaltsIn x (t + 1) (pc, regs) ↔ H.HaltsIn x t (q₀, regs) ∧ H.HaltsIn x t (q₁, regs)) ∧
    (H.SpaceBoundedRun x S (t + 1) (pc, regs) ↔
      H.SpaceBoundedRun x S t (q₀, regs) ∧ H.SpaceBoundedRun x S t (q₁, regs)) ∧
    H.eval x (t + 1) (pc, regs) = (H.eval x t (q₀, regs) || H.eval x t (q₁, regs)) := by
  have hs := H.stepNext_branchExist (n := x.length) (regs := regs) hp
  refine ⟨by conv_lhs => unfold RuzzoATM.HaltsIn; rw [hs],
    by (conv_lhs => unfold RuzzoATM.SpaceBoundedRun; rw [hs]); exact ⟨fun h => h.2, fun h => ⟨hsp, h⟩⟩,
    by conv_lhs => unfold RuzzoATM.eval; rw [hs]⟩

private theorem sav_halts_eval_mono {H : RuzzoATM} {x : Word} {S t₀ t : Nat} {c : Cfg H.numRegs}
    (hle : t₀ ≤ t) (hh : H.HaltsIn x t₀ c) (hsb : H.SpaceBoundedRun x S t₀ c) :
    H.HaltsIn x t c ∧ H.SpaceBoundedRun x S t c ∧ H.eval x t c = H.eval x t₀ c :=
  ⟨H.haltsIn_mono hh hle, H.spaceBoundedRun_mono_fuel_of_haltsIn hh hsb hle, H.eval_eq_of_haltsIn hh hle⟩

private theorem sav_constBound_le (M : RuzzoATM) : ∀ {pc : Nat} {d : Fin M.numRegs} {v q : Nat},
    M.prog[pc]? = some (.setConst d v q) → v < 2 ^ M.constBound := fun h =>
  M.setConst_lt_constBound (List.mem_of_getElem? h)

private theorem sav_target_le {M : RuzzoATM} {pc : Nat} {ins : Instr M.numRegs}
    (hg : M.prog[pc]? = some ins) : instrMaxTarget ins ≤ savMaxTarget M :=
  savMaxTarget_mem M.prog.length M.prog (List.mem_of_getElem? hg)

private theorem sav_hasBlock_rw {T S f : Nat → Nat} {M : RuzzoATM} {hR : 0 < M.numRegs} {cS dS cT dT : Nat}
    {sub : BoundSubroutine T S f} {off off' : Nat} {a b : List (Instr (10 + 3 * M.numRegs + sub.numRegs))}
    (hb : HasBlock (savitchATM M hR cS dS cT dT sub) off a) (hoff : off = off') (heq : a = b) :
    HasBlock (savitchATM M hR cS dS cT dT sub) off' b := by subst hoff heq; exact hb

private theorem sav_get? {T S f : Nat → Nat} {M : RuzzoATM} {hR : 0 < M.numRegs} {cS dS cT dT : Nat}
    {sub : BoundSubroutine T S f} {off off' i : Nat} {blk : List (Instr (10 + 3 * M.numRegs + sub.numRegs))}
    {ins : Instr (10 + 3 * M.numRegs + sub.numRegs)} (hb : HasBlock (savitchATM M hR cS dS cT dT sub) off blk)
    (hi : i < blk.length) (hoff : off + i = off') (hins : blk[i] = ins) :
    (savitchATM M hR cS dS cT dT sub).prog[off']? = some ins := by subst hoff hins; exact hb i hi

private theorem sav_append_left {T S f : Nat → Nat} {M : RuzzoATM} {hR : 0 < M.numRegs} {cS dS cT dT : Nat}
    {sub : BoundSubroutine T S f} {off : Nat} {a b : List (Instr (10 + 3 * M.numRegs + sub.numRegs))}
    (hb : HasBlock (savitchATM M hR cS dS cT dT sub) off (a ++ b)) :
    HasBlock (savitchATM M hR cS dS cT dT sub) off a := hb.append_left

private theorem sav_append_right {T S f : Nat → Nat} {M : RuzzoATM} {hR : 0 < M.numRegs} {cS dS cT dT : Nat}
    {sub : BoundSubroutine T S f} {off off' : Nat} {a b : List (Instr (10 + 3 * M.numRegs + sub.numRegs))}
    (hb : HasBlock (savitchATM M hR cS dS cT dT sub) off (a ++ b)) (heq : off + a.length = off') :
    HasBlock (savitchATM M hR cS dS cT dT sub) off' b := by subst heq; exact hb.append_right

private theorem sav_padRuzzo_get {T S f : Nat → Nat} {M : RuzzoATM} {hR : 0 < M.numRegs} {cS dS cT dT : Nat}
    {sub : BoundSubroutine T S f} {off k i : Nat} {blk : List (Instr (10 + 3 * M.numRegs + sub.numRegs))}
    {ins : Instr (10 + 3 * M.numRegs + sub.numRegs)}
    (hb : HasBlock (savitchATM M hR cS dS cT dT sub) off (padRuzzo k blk))
    (hle : blk.length ≤ k) (hi : blk[i]? = some ins) : (savitchATM M hR cS dS cT dT sub).prog[off + i]? = some ins :=
  @hasBlock_padRuzzo_get (savitchATM M hR cS dS cT dT sub) off k i blk ins hb hle hi

private theorem sav_buildTable_hasArm {T S f : Nat → Nat} {M : RuzzoATM} {hR : 0 < M.numRegs} {cS dS cT dT : Nat}
    {sub : BoundSubroutine T S f} (stride : Nat) (arm : Nat → Nat → List (Instr (10 + 3 * M.numRegs + sub.numRegs)))
    (hlen : ∀ pc off, (arm pc off).length = stride) (k basePc off baseOff : Nat)
    (hb : HasBlock (savitchATM M hR cS dS cT dT sub) baseOff (savBuildTable stride arm basePc k off))
    (pc : Nat) (hge : basePc ≤ pc) (hlt : pc < basePc + k) :
    HasBlock (savitchATM M hR cS dS cT dT sub) (baseOff + stride * (pc - basePc))
      (arm pc (off + stride * (pc - basePc))) :=
  @savBuildTable_hasArm (savitchATM M hR cS dS cT dT sub) stride arm hlen k basePc off baseOff hb pc hge hlt

private theorem sav_verifyV_spec {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs) (hnd : M.IsNondet)
    (cS_M dS_M cT_M dT_M : Nat) (sub : BoundSubroutine T S f)
    {S₀ t_rem : Nat} {x : Word}
    (hbVerifyV : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs) (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bVerifyV)
    (hbReject : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
        (M.numRegs + 2 * M.prog.length + 2) + (10 * M.numRegs + 11)) (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bReject)
    (hbLeafTab : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
        (M.numRegs + 2 * M.prog.length + 2) + (10 * M.numRegs + 11) + 1)
      (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bLeafTab)
    (regs : Fin (10 + 3 * M.numRegs + sub.numRegs) → Nat)
    (hsp : Cfg.InSpace S₀ (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs, regs))
    (ht : 2 * M.prog.length + 3 ≤ t_rem) :
    let H := savitchATM M hR cS_M dS_M cT_M dT_M sub
    let oVerifyV := sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs
    let v : Cfg M.numRegs := ⟨regs ⟨3, by omega⟩, fun j => regs (savRegV M.numRegs _ (by omega) hR j.1)⟩
    H.HaltsIn x t_rem (oVerifyV, regs) ∧ H.SpaceBoundedRun x S₀ t_rem (oVerifyV, regs) ∧
    (H.eval x t_rem (oVerifyV, regs) = true ↔ (v.1 < M.prog.length ∧ IsAcceptLeaf M x v)) := by
  intro H oVerifyV v
  let R := M.numRegs; let P := M.prog.length; let R_H := 10 + 3 * R + sub.numRegs
  let rVPc : Fin R_H := ⟨3, by omega⟩; let rTmp1 : Fin R_H := ⟨5, by omega⟩; let vReg := savRegV R R_H (by omega) hR
  let oReachLoop := oVerifyV + 2 * P + 2
  let oReject := oReachLoop + 1 + (11 + 7 * R) + (R + 2) + (R + 2) + (10 * R + 11) + (R + 2 * P + 2) + (10 * R + 11)
  let oLeafTab := oReject + 1
  have hbVV' : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub) oVerifyV
      ([.copy rTmp1 rVPc (oVerifyV + 1)] ++ pcDispChain rTmp1 2 P (oVerifyV + 1) oLeafTab oReject) :=
    sav_hasBlock_rw hbVerifyV rfl (by dsimp only [mkSavBlocks, R, P, R_H, rTmp1, rVPc, oVerifyV,
      oLeafTab, oReject, oReachLoop]; simp only [Nat.add_assoc]; all_goals rfl)
  have p0 : H.prog[oVerifyV]? = some (.copy rTmp1 rVPc (oVerifyV + 1)) := by
    dsimp only [H]; exact sav_get? (sav_append_left hbVV') (i := 0) (by simp) rfl rfl
  have hbDisp : HasBlock H (oVerifyV + 1) (pcDispChain rTmp1 2 P (oVerifyV + 1) oLeafTab oReject) :=
    sav_append_right hbVV' (by simp)
  let r1 : Fin R_H → Nat := updateReg regs rTmp1 (regs rVPc)
  have hsp1 : Cfg.InSpace S₀ (oVerifyV + 1, r1) := inSpace_update hsp (hsp rVPc)
  have s0 : H.DetRunsTo x.length S₀ 1 (oVerifyV, regs) (oVerifyV + 1, r1) :=
    RuzzoATM.DetRunsTo.single hsp (H.stepNext_copy p0)
  obtain ⟨tD, htD, sD⟩ := pcDispChain_spec (H := H) (n := x.length) (S := S₀) P (oVerifyV + 1) oLeafTab oReject
    r1 hbDisp hsp1
  dsimp only [P] at htD
  have hr1T : r1 rTmp1 = regs rVPc := updateReg_same _ _ _
  rw [hr1T] at sD
  let r2 : Fin R_H → Nat := updateReg r1 rTmp1 (regs rVPc - P)
  have hsp2 : ∀ q, Cfg.InSpace S₀ (q, r2) := fun _ =>
    inSpace_update hsp1 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hsp rVPc))
  have hr2V : ∀ j : Fin R, r2 (vReg j.1) = regs (vReg j.1) := fun j => by
    have hvge := savRegV_ge (by omega : 10 + 3 * R ≤ R_H) hR j.1
    have h1 : vReg j.1 ≠ rTmp1 := Fin.ne_of_val_ne (by dsimp [rTmp1, vReg]; omega)
    dsimp [r2, r1]; rw [updateReg_ne _ h1, updateReg_ne _ h1]
  have hL : ∀ t' pc', 1 ≤ t' → t' ≤ 1 →
      pc' = (if regs rVPc < P then oLeafTab + 2 * regs rVPc else oReject) →
      H.HaltsIn x t' (pc', r2) → H.SpaceBoundedRun x S₀ t' (pc', r2) →
      (H.eval x t' (pc', r2) = true ↔ (v.1 < P ∧ IsAcceptLeaf M x v)) →
      H.HaltsIn x t_rem (oVerifyV, regs) ∧ H.SpaceBoundedRun x S₀ t_rem (oVerifyV, regs) ∧
      (H.eval x t_rem (oVerifyV, regs) = true ↔ (v.1 < P ∧ IsAcceptLeaf M x v)) := by
    intro t' pc' ht' ht'1 hpc_eq hh hsb hev
    subst hpc_eq
    have hm := sav_halts_eval_mono (by omega : t' ≤ t_rem - (1 + tD)) hh hsb
    have hm_ev := hm.2.2
    have hrun := (s0.trans sD).lift (x := x) (t₂ := t_rem - (1 + tD))
    rw [show 1 + tD + (t_rem - (1 + tD)) = t_rem by omega] at hrun
    exact ⟨hrun.1.mpr hm.1, hrun.2.1.mpr hm.2.1, by rw [hrun.2.2]; erw [hm_ev]; exact hev⟩
  by_cases hlt : regs rVPc < P
  · simp only [hlt, ↓reduceIte] at sD
    have hbLT' : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub) oLeafTab
        (savBuildTable 2 (savLeafArm M sub.numRegs hR oReject) 0 P oLeafTab) :=
      sav_hasBlock_rw hbLeafTab rfl (by
        dsimp only [mkSavBlocks, R, P, oLeafTab, oReject, oReachLoop, oVerifyV]
        simp only [Nat.add_assoc]; all_goals rfl)
    have hbArm : HasBlock H (oLeafTab + 2 * regs rVPc)
        (savLeafArm M sub.numRegs hR oReject (regs rVPc) (oLeafTab + 2 * regs rVPc)) := by
      dsimp only [H]
      simpa using sav_buildTable_hasArm 2 (savLeafArm M sub.numRegs hR oReject)
        (savLeafArm_length M sub.numRegs hR oReject) P 0 oLeafTab oLeafTab hbLT' (regs rVPc)
        (Nat.zero_le _) (by omega : regs rVPc < 0 + P)
    cases hg : M.prog[regs rVPc]? with
    | none => exact absurd (List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩) (by rw [hg]; simp)
    | some ins =>
      have hleaf : ∀ (b : Bool),
          H.HaltsIn x 1 (oLeafTab + 2 * regs rVPc, r2) ∧
          H.SpaceBoundedRun x S₀ 1 (oLeafTab + 2 * regs rVPc, r2) ∧
          (H.eval x 1 (oLeafTab + 2 * regs rVPc, r2) = true ↔ b = true) →
          (b = true ↔ IsAcceptLeaf M x v) → _ := fun b h1 h2 =>
        hL 1 (oLeafTab + 2 * regs rVPc) (by omega) (by omega) (by simp [hlt]) h1.1 h1.2.1
          (by rw [h1.2.2, h2]; exact ⟨fun h => ⟨hlt, h⟩, fun h => h.2⟩)
      have hrejArm : ((match M.prog[regs rVPc]? with
          | some .accept => [.accept]
          | some (.checkInputBit idx exp oob) => [.checkInputBit (vReg idx.1) exp oob]
          | _ => [.reject]) : List (Instr R_H)) = [.reject] → ¬ IsAcceptLeaf M x v → _ := fun hblk hn => by
        have pRej : H.prog[oLeafTab + 2 * regs rVPc + 0]? = some .reject := by
          have hbArm' := hbArm
          have hblk' : savLeafArm M sub.numRegs hR oReject (regs rVPc) (oLeafTab + 2 * regs rVPc) =
              padRuzzo 2 [.reject] := by
            unfold savLeafArm; dsimp only [vReg, R_H, R] at hblk ⊢; rw [hblk]
          rw [hblk'] at hbArm'; dsimp only [H] at hbArm' ⊢
          exact sav_padRuzzo_get hbArm' (by simp) rfl
        rw [Nat.add_zero] at pRej
        have hs : H.stepNext x.length (oLeafTab + 2 * regs rVPc, r2) = .rej := H.stepNext_reject pRej
        exact hleaf false ⟨by simp [RuzzoATM.HaltsIn, hs],
          by unfold RuzzoATM.SpaceBoundedRun; rw [hs]; exact ⟨hsp2 _, trivial⟩,
          by simp [RuzzoATM.eval, hs]⟩ (by simp [hn])
      cases ins with
      | accept =>
        have pAcc : H.prog[oLeafTab + 2 * regs rVPc + 0]? = some .accept := by
          have hbArm' := hbArm
          rw [show savLeafArm M sub.numRegs hR oReject (regs rVPc) (oLeafTab + 2 * regs rVPc) =
              padRuzzo 2 [.accept] from by unfold savLeafArm; simp [hg]] at hbArm'
          dsimp only [H] at hbArm' ⊢; exact sav_padRuzzo_get hbArm' (by simp) rfl
        rw [Nat.add_zero] at pAcc
        have hs : H.stepNext x.length (oLeafTab + 2 * regs rVPc, r2) = .acc := H.stepNext_accept pAcc
        have hl : IsAcceptLeaf M x v := by unfold IsAcceptLeaf RuzzoATM.stepNext; dsimp [v]; rw [hg]; trivial
        exact hleaf true ⟨by simp [RuzzoATM.HaltsIn, hs],
          by unfold RuzzoATM.SpaceBoundedRun; rw [hs]; exact ⟨hsp2 _, trivial⟩,
          by simp [RuzzoATM.eval, hs]⟩ (by simp [hl])
      | checkInputBit idx exp oob =>
        have pChk : H.prog[oLeafTab + 2 * regs rVPc + 0]? = some (.checkInputBit (vReg idx.1) exp oob) := by
          have hbArm' := hbArm
          rw [show savLeafArm M sub.numRegs hR oReject (regs rVPc) (oLeafTab + 2 * regs rVPc) =
              padRuzzo 2 [.checkInputBit (vReg idx.1) exp oob] from by
            unfold savLeafArm; simp [hg]; rfl] at hbArm'
          dsimp only [H] at hbArm' ⊢; exact sav_padRuzzo_get hbArm' (by simp) rfl
        rw [Nat.add_zero] at pChk
        have hs : H.stepNext x.length (oLeafTab + 2 * regs rVPc, r2) = .readBit (r2 (vReg idx.1)) exp oob :=
          H.stepNext_checkInputBit pChk
        have hsM : M.stepNext x.length v = .readBit (v.2 idx) exp oob := by
          unfold RuzzoATM.stepNext; dsimp [v]; rw [hg]
        rw [hr2V idx] at hs
        have hev1 : H.eval x 1 (oLeafTab + 2 * regs rVPc, r2) =
            (if h : regs (vReg idx.1) < x.length then x[regs (vReg idx.1)] == exp else oob) := by
          simp [RuzzoATM.eval, hs]
        have hl : (if h : regs (vReg idx.1) < x.length then x[regs (vReg idx.1)] == exp else oob) = true ↔
            IsAcceptLeaf M x v := by unfold IsAcceptLeaf; rw [hsM]
        exact hleaf _ ⟨by simp [RuzzoATM.HaltsIn, hs],
          by unfold RuzzoATM.SpaceBoundedRun; rw [hs]; exact ⟨hsp2 _, trivial⟩, by rw [hev1]⟩ hl
      | branchUniv q₀ q₁ => exfalso; exact hnd _ (List.mem_of_getElem? hg) q₀ q₁ rfl
      | reject | branchExist _ _ | goto _ | branchZero _ _ _ | branchOdd _ _ _ | setConst _ _ _
      | copy _ _ _ | loadLen _ _ | shlBit _ _ _ | shr _ _ | inc _ _ | dec _ _ =>
        exact hrejArm (by simp [hg]) (by unfold IsAcceptLeaf RuzzoATM.stepNext; dsimp [v]; rw [hg]; simp)
  · simp only [hlt, ↓reduceIte] at sD
    have pRej : H.prog[oReject]? = some .reject := by
      have hbRj' : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub) oReject
          ([.reject] : List (Instr (10 + 3 * M.numRegs + sub.numRegs))) :=
        sav_hasBlock_rw hbReject (by dsimp only [oReject, oReachLoop, oVerifyV]; omega)
          (by dsimp only [mkSavBlocks])
      dsimp only [H]; exact sav_get? hbRj' (i := 0) (by simp) rfl rfl
    have hs : H.stepNext x.length (oReject, r2) = .rej := H.stepNext_reject pRej
    exact hL 1 oReject (by omega) (by omega) (by simp [hlt])
      (by unfold RuzzoATM.HaltsIn; rw [hs]; trivial)
      (by unfold RuzzoATM.SpaceBoundedRun; rw [hs]; exact ⟨hsp2 oReject, trivial⟩)
      (by unfold RuzzoATM.eval; rw [hs]; simp; intro hv; exact False.elim (hlt hv))

private theorem sav_cmpWV_spec {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs)
    (cS_M dS_M cT_M dT_M : Nat) (sub : BoundSubroutine T S f)
    {S₀ t_rem : Nat} {x : Word}
    (hbCmpWV : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
        (M.numRegs + 2 * M.prog.length + 2)) (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bCmpWV)
    (hbReject : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
        (M.numRegs + 2 * M.prog.length + 2) + (10 * M.numRegs + 11))
      (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bReject)
    (regs : Fin (10 + 3 * M.numRegs + sub.numRegs) → Nat)
    (hsp : Cfg.InSpace S₀ (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs +
      (2 * M.prog.length + 2) + 1 + (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) +
      (10 * M.numRegs + 11) + (M.numRegs + 2 * M.prog.length + 2), regs))
    (hS₀ : 1 ≤ S₀) (ht : 7 * S₀ + M.numRegs * (7 * S₀ + 4) + 5 ≤ t_rem) :
    let H := savitchATM M hR cS_M dS_M cT_M dT_M sub
    let R := M.numRegs
    let R_H := 10 + 3 * R + sub.numRegs
    let rVPc : Fin R_H := ⟨3, by omega⟩; let rWPc : Fin R_H := ⟨4, by omega⟩
    let vReg := savRegV R R_H (by omega) hR; let wReg := savRegW R R_H (by omega) hR
    let oCmpWV := sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * R +
      (2 * M.prog.length + 2) + 1 + (11 + 7 * R) + (R + 2) + (R + 2) + (10 * R + 11) + (R + 2 * M.prog.length + 2)
    H.HaltsIn x t_rem (oCmpWV, regs) ∧
    H.SpaceBoundedRun x S₀ t_rem (oCmpWV, regs) ∧
    (H.eval x t_rem (oCmpWV, regs) = true ↔
      (regs rWPc = regs rVPc ∧ ∀ j < R, regs (wReg j) = regs (vReg j))) := by
  intro H R R_H rVPc rWPc vReg wReg oCmpWV
  let rTmp1 : Fin R_H := ⟨5, by omega⟩; let rTmp2 : Fin R_H := ⟨6, by omega⟩
  let oReject := oCmpWV + 10 * R + 11
  have hbCmpWV' : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub) oCmpWV
      (cmpEqBlock rWPc rVPc rTmp1 rTmp2 oCmpWV (oCmpWV + 10) oReject ++
        cmpRegsEqChain wReg vReg rTmp1 rTmp2 0 R (oCmpWV + 10) oReject ++ [Instr.accept]) :=
    sav_hasBlock_rw (off' := oCmpWV) hbCmpWV (by dsimp only [oCmpWV, R]; try omega)
      (by dsimp only [mkSavBlocks, R, R_H, rWPc, rVPc, rTmp1, rTmp2, wReg, vReg, oCmpWV, oReject]
          simp only [Nat.add_assoc]; all_goals rfl)
  have hbC1 : HasBlock H oCmpWV (cmpEqBlock rWPc rVPc rTmp1 rTmp2 oCmpWV (oCmpWV + 10) oReject) :=
    sav_append_left (sav_append_left hbCmpWV')
  have hbC2 : HasBlock H (oCmpWV + 10) (cmpRegsEqChain wReg vReg rTmp1 rTmp2 0 R (oCmpWV + 10) oReject) :=
    sav_append_right (sav_append_left hbCmpWV') (by simp [cmpEqBlock])
  have pAcc : H.prog[oCmpWV + 10 * R + 10]? = some .accept := by
    have hbA := sav_append_right hbCmpWV' (by simp [cmpEqBlock, cmpRegsEqChain_length]; dsimp only [R]; try ring)
    dsimp only [H]; exact sav_get? hbA (i := 0) (by simp) (by omega) rfl
  have pRej : H.prog[oReject]? = some .reject := by
    have hbRj' : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub) oReject
        ([.reject] : List (Instr (10 + 3 * M.numRegs + sub.numRegs))) :=
      sav_hasBlock_rw (off' := oReject) hbReject (by dsimp only [oReject, oCmpWV, R]; omega)
        (by dsimp only [mkSavBlocks])
    dsimp only [H]; exact sav_get? hbRj' (i := 0) (by simp) rfl rfl
  obtain ⟨t1, u1, u2, ht1, hu1, hu2, s1⟩ := cmpEqBlock_spec (H := H) (n := x.length) (S := S₀)
    (Fin.ne_of_val_ne (by dsimp [rTmp1, rTmp2]; omega))
    (Fin.ne_of_val_ne (by dsimp [rWPc, rTmp1]; omega)) (Fin.ne_of_val_ne (by dsimp [rVPc, rTmp1]; omega))
    (Fin.ne_of_val_ne (by dsimp [rWPc, rTmp2]; omega)) (Fin.ne_of_val_ne (by dsimp [rVPc, rTmp2]; omega))
    hbC1 regs hsp
  have ht1_le : t1 ≤ 7 * S₀ + 4 := by
    have hbwW : bitWidth (regs rWPc) ≤ S₀ := bitWidth_le_of_lt_two_pow hS₀ (hsp rWPc)
    have hbwV : bitWidth (regs rVPc) ≤ S₀ := bitWidth_le_of_lt_two_pow hS₀ (hsp rVPc)
    have hmax : max (bitWidth (regs rWPc)) (bitWidth (regs rVPc)) ≤ S₀ := max_le hbwW hbwV; omega
  let r1 : Fin R_H → Nat := updateReg (updateReg regs rTmp1 u1) rTmp2 u2
  have hsp1 : ∀ q, Cfg.InSpace S₀ (q, r1) := fun _ => inSpace_update (inSpace_update hsp hu1) hu2
  have hw_lt10 : ∀ r : Fin R_H, r.1 < 10 → ∀ j, wReg j ≠ r := fun r hr j =>
    Fin.ne_of_val_ne (by have := (savRegW_ge (by omega : 10 + 3 * R ≤ R_H) hR j).1; dsimp [wReg]; omega)
  have hv_lt10 : ∀ r : Fin R_H, r.1 < 10 → ∀ j, vReg j ≠ r := fun r hr j =>
    Fin.ne_of_val_ne (by have := (savRegV_ge (by omega : 10 + 3 * R ≤ R_H) hR j).1; dsimp [vReg]; omega)
  have hr1_wv : ∀ j, r1 (wReg j) = regs (wReg j) ∧ r1 (vReg j) = regs (vReg j) := fun j => by
    dsimp [r1]
    exact ⟨by rw [updateReg_ne _ (hw_lt10 rTmp2 (by dsimp [rTmp2]; omega) j),
                  updateReg_ne _ (hw_lt10 rTmp1 (by dsimp [rTmp1]; omega) j)],
           by rw [updateReg_ne _ (hv_lt10 rTmp2 (by dsimp [rTmp2]; omega) j),
                  updateReg_ne _ (hv_lt10 rTmp1 (by dsimp [rTmp1]; omega) j)]⟩
  by_cases hpc : regs rWPc = regs rVPc
  · simp only [hpc, ↓reduceIte] at s1
    obtain ⟨t2, v1, v2, ht2, hv1, hv2, s2⟩ := cmpRegsEqChain_spec (H := H) (aAt := wReg) (bAt := vReg)
      (Fin.ne_of_val_ne (by dsimp [rTmp1, rTmp2]; omega))
      (fun a => ⟨hw_lt10 rTmp1 (by dsimp [rTmp1]; omega) a, hw_lt10 rTmp2 (by dsimp [rTmp2]; omega) a⟩)
      (fun a => ⟨hv_lt10 rTmp1 (by dsimp [rTmp1]; omega) a, hv_lt10 rTmp2 (by dsimp [rTmp2]; omega) a⟩)
      R 0 (oCmpWV + 10) oReject x.length S₀ S₀ r1 hbC2 (hsp1 (oCmpWV + 10))
      (fun j _ => ⟨bitWidth_le_of_lt_two_pow hS₀ (hsp1 (oCmpWV + 10) (wReg (0 + j))),
        bitWidth_le_of_lt_two_pow hS₀ (hsp1 (oCmpWV + 10) (vReg (0 + j)))⟩)
    let r2 : Fin R_H → Nat := updateReg (updateReg r1 rTmp1 v1) rTmp2 v2
    have hsp2 : ∀ q, Cfg.InSpace S₀ (q, r2) := fun _ => inSpace_update (inSpace_update (hsp1 _) hv1) hv2
    have hiff_wv : (∀ j < R, r1 (wReg (0 + j)) = r1 (vReg (0 + j))) ↔
        (∀ j < R, regs (wReg j) = regs (vReg j)) :=
      forall₂_congr fun j _ => by rw [Nat.zero_add, (hr1_wv j).1, (hr1_wv j).2]
    have hpc_eq : (if ∀ j < R, r1 (wReg (0 + j)) = r1 (vReg (0 + j)) then oCmpWV + 10 + 10 * R else oReject) =
        (if ∀ j < R, regs (wReg j) = regs (vReg j) then oCmpWV + 10 * R + 10 else oReject) :=
      if_congr hiff_wv (by omega) rfl
    let s2' : H.DetRunsTo x.length S₀ t2 (oCmpWV + 10, r1)
        (if ∀ j < R, regs (wReg j) = regs (vReg j) then oCmpWV + 10 * R + 10 else oReject,
          updateReg (updateReg r1 rTmp1 v1) rTmp2 v2) :=
      (congrArg (fun q => H.DetRunsTo x.length S₀ t2 (oCmpWV + 10, r1)
        (q, updateReg (updateReg r1 rTmp1 v1) rTmp2 v2)) hpc_eq).mp s2
    by_cases hwv : ∀ j < R, regs (wReg j) = regs (vReg j)
    · have s2'' : H.DetRunsTo x.length S₀ t2 (oCmpWV + 10, r1) (oCmpWV + 10 * R + 10, r2) :=
        (congrArg (fun q => H.DetRunsTo x.length S₀ t2 (oCmpWV + 10, r1) (q, r2))
          (ite_eq_left_iff.mpr fun h => absurd hwv h)).mp s2'
      have hs : H.stepNext x.length (oCmpWV + 10 * R + 10, r2) = .acc := H.stepNext_accept pAcc
      have hm := sav_halts_eval_mono (by dsimp only [R] at *; omega : 1 ≤ t_rem - (t1 + t2))
        (by unfold RuzzoATM.HaltsIn; rw [hs]; trivial)
        (by unfold RuzzoATM.SpaceBoundedRun; rw [hs]; exact ⟨hsp2 _, trivial⟩)
      have hrun := (s1.trans s2'').lift (x := x) (t₂ := t_rem - (t1 + t2))
      rw [show t1 + t2 + (t_rem - (t1 + t2)) = t_rem by dsimp only [R] at *; omega] at hrun
      refine ⟨hrun.1.mpr hm.1, hrun.2.1.mpr hm.2.1, ?_⟩
      have hev : H.eval x t_rem (oCmpWV, regs) = H.eval x 1 (oCmpWV + 10 * R + 10, r2) := hrun.2.2.trans hm.2.2
      rw [hev]; simp only [RuzzoATM.eval, hs, true_iff]; exact ⟨hpc, hwv⟩
    · have s2'' : H.DetRunsTo x.length S₀ t2 (oCmpWV + 10, r1) (oReject, r2) :=
        (congrArg (fun q => H.DetRunsTo x.length S₀ t2 (oCmpWV + 10, r1) (q, r2))
          (ite_eq_right_iff.mpr fun h => absurd h hwv)).mp s2'
      have hs : H.stepNext x.length (oReject, r2) = .rej := H.stepNext_reject pRej
      have hm := sav_halts_eval_mono (by dsimp only [R] at *; omega : 1 ≤ t_rem - (t1 + t2))
        (by unfold RuzzoATM.HaltsIn; rw [hs]; trivial)
        (by unfold RuzzoATM.SpaceBoundedRun; rw [hs]; exact ⟨hsp2 oReject, trivial⟩)
      have hrun := (s1.trans s2'').lift (x := x) (t₂ := t_rem - (t1 + t2))
      rw [show t1 + t2 + (t_rem - (t1 + t2)) = t_rem by dsimp only [R] at *; omega] at hrun
      refine ⟨hrun.1.mpr hm.1, hrun.2.1.mpr hm.2.1, ?_⟩
      have hev : H.eval x t_rem (oCmpWV, regs) = H.eval x 1 (oReject, r2) := hrun.2.2.trans hm.2.2
      rw [hev]; simp [RuzzoATM.eval, hs, hwv]
  · simp only [hpc, ↓reduceIte] at s1
    have hs : H.stepNext x.length (oReject, r1) = .rej := H.stepNext_reject pRej
    have hm := sav_halts_eval_mono (by omega : 1 ≤ t_rem - t1)
      (by unfold RuzzoATM.HaltsIn; rw [hs]; trivial)
      (by unfold RuzzoATM.SpaceBoundedRun; rw [hs]; exact ⟨hsp1 oReject, trivial⟩)
    have hrun := s1.lift (x := x) (t₂ := t_rem - t1)
    rw [show t1 + (t_rem - t1) = t_rem by omega] at hrun
    refine ⟨hrun.1.mpr hm.1, hrun.2.1.mpr hm.2.1, ?_⟩
    have hev : H.eval x t_rem (oCmpWV, regs) = H.eval x 1 (oReject, r1) := hrun.2.2.trans hm.2.2
    rw [hev]; simp [RuzzoATM.eval, hs, hpc]

private theorem sav_baseStep_finishCmp {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs)
    (cS_M dS_M cT_M dT_M : Nat) (sub : BoundSubroutine T S f) {s₀ S₀ t_rem tD offA : Nat} {x : Word} (hS₀_pos : 1 ≤ S₀)
    (hbCmpWV : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
        (M.numRegs + 2 * M.prog.length + 2)) (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bCmpWV)
    (hbReject : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
        (M.numRegs + 2 * M.prog.length + 2) + (10 * M.numRegs + 11)) (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bReject)
    (regs : Fin (10 + 3 * M.numRegs + sub.numRegs) → Nat)
    (hcmp_rem : 7 * S₀ + M.numRegs * (7 * S₀ + 4) + 5 ≤ t_rem - (M.numRegs + 1 + tD + 2))
    (ht_le : M.numRegs + 1 + tD + 2 ≤ t_rem) :
    let H := savitchATM M hR cS_M dS_M cT_M dT_M sub; let R := M.numRegs; let R_H := 10 + 3 * R + sub.numRegs
    let u : Cfg R := ⟨regs ⟨2, by omega⟩, fun j => regs (savRegU R R_H (by omega) hR j.1)⟩
    let v : Cfg R := ⟨regs ⟨3, by omega⟩, fun j => regs (savRegV R R_H (by omega) hR j.1)⟩
    let oBaseStep := sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * R +
      (2 * M.prog.length + 2) + 1 + (11 + 7 * R) + (R + 2) + (R + 2) + (10 * R + 11)
    let oCmpWV := oBaseStep + R + 2 * M.prog.length + 2
    let rVPc : Fin R_H := ⟨3, by omega⟩; let rWPc : Fin R_H := ⟨4, by omega⟩
    let vReg := savRegV R R_H (by omega) hR; let wReg := savRegW R R_H (by omega) hR
    ∀ (r3' rA : Fin R_H → Nat) (uPc' : Nat) (uR' : Fin R → Nat),
      H.DetRunsTo x.length S₀ (R + 1 + tD) (oBaseStep, regs) (offA, r3') → Cfg.InSpace S₀ (oCmpWV, rA) →
      rA rWPc = uPc' → rA rVPc = v.1 → (∀ (j : Nat) (hj : j < R), rA (wReg j) = uR' ⟨j, hj⟩) →
      (∀ (j : Nat) (hj : j < R), rA (vReg j) = v.2 ⟨j, hj⟩) → H.DetRunsTo x.length S₀ 2 (offA, r3') (oCmpWV, rA) →
      (NondetStepIn M x.length s₀ u v ↔ (uPc' = v.1 ∧ ∀ (j : Nat) (hj : j < R), uR' ⟨j, hj⟩ = v.2 ⟨j, hj⟩)) →
      H.HaltsIn x t_rem (oBaseStep, regs) ∧ H.SpaceBoundedRun x S₀ t_rem (oBaseStep, regs) ∧
      (H.eval x t_rem (oBaseStep, regs) = true ↔ NondetStepIn M x.length s₀ u v) := by
  intro H R R_H u v oBaseStep oCmpWV rVPc rWPc vReg wReg r3' rA uPc' uR' hPre' hspA hAW hAV hAw hAv sA hiffN
  have hoCW : sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
      (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
      (M.numRegs + 2 * M.prog.length + 2) = oCmpWV := by dsimp only [oCmpWV, oBaseStep, R]; omega
  obtain ⟨hhC, hsbC, hevC⟩ := sav_cmpWV_spec (x := x) M hR cS_M dS_M cT_M dT_M sub hbCmpWV hbReject
    rA (hoCW ▸ hspA) hS₀_pos hcmp_rem
  rw [hoCW] at hhC hsbC hevC; change H.HaltsIn _ _ _ at hhC; change H.SpaceBoundedRun _ _ _ _ at hsbC
  have hevC' : H.eval x (t_rem - (R + 1 + tD + 2)) (oCmpWV, rA) = true ↔
      (rA rWPc = rA rVPc ∧ ∀ j < R, rA (wReg j) = rA (vReg j)) := hevC
  have hrun := (hPre'.trans sA).lift (x := x) (t₂ := t_rem - (R + 1 + tD + 2))
  rw [show R + 1 + tD + 2 + (t_rem - (R + 1 + tD + 2)) = t_rem by dsimp only [R] at *; omega] at hrun
  refine ⟨hrun.1.mpr hhC, hrun.2.1.mpr hsbC, ?_⟩; rw [hrun.2.2, hevC', hAW, hAV]
  exact (and_congr Iff.rfl (forall₂_congr fun j hj => by rw [hAw j hj, hAv j hj])).trans hiffN.symm

private theorem sav_baseStep_finishUpd {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs)
    (cS_M dS_M cT_M dT_M : Nat) (sub : BoundSubroutine T S f) {s₀ S₀ t_rem tD offA : Nat} {x : Word} (hS₀_pos : 1 ≤ S₀)
    (hbCmpWV : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
        (M.numRegs + 2 * M.prog.length + 2)) (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bCmpWV)
    (hbReject : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
        (M.numRegs + 2 * M.prog.length + 2) + (10 * M.numRegs + 11)) (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bReject)
    (regs : Fin (10 + 3 * M.numRegs + sub.numRegs) → Nat)
    (hu_sp : Cfg.InSpace (R := M.numRegs) s₀
      ⟨regs ⟨2, by omega⟩, fun j => regs (savRegU M.numRegs _ (by omega) hR j.1)⟩)
    (hv_sp : Cfg.InSpace (R := M.numRegs) s₀
      ⟨regs ⟨3, by omega⟩, fun j => regs (savRegV M.numRegs _ (by omega) hR j.1)⟩)
    (hcmp_rem : 7 * S₀ + M.numRegs * (7 * S₀ + 4) + 5 ≤ t_rem - (M.numRegs + 1 + tD + 2))
    (ht_le : M.numRegs + 1 + tD + 2 ≤ t_rem) :
    let H := savitchATM M hR cS_M dS_M cT_M dT_M sub; let R := M.numRegs; let R_H := 10 + 3 * R + sub.numRegs
    let u : Cfg R := ⟨regs ⟨2, by omega⟩, fun j => regs (savRegU R R_H (by omega) hR j.1)⟩
    let v : Cfg R := ⟨regs ⟨3, by omega⟩, fun j => regs (savRegV R R_H (by omega) hR j.1)⟩
    let oBaseStep := sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * R + (2 * M.prog.length + 2) + 1 +
      (11 + 7 * R) + (R + 2) + (R + 2) + (10 * R + 11)
    let oCmpWV := oBaseStep + R + 2 * M.prog.length + 2
    let rVPc : Fin R_H := ⟨3, by omega⟩; let rWPc : Fin R_H := ⟨4, by omega⟩
    let vReg := savRegV R R_H (by omega) hR; let wReg := savRegW R R_H (by omega) hR
    ∀ (r3' : Fin R_H → Nat), (∀ q, Cfg.InSpace S₀ (q, r3')) →
      (∀ (j : Nat) (hj : j < R), r3' (wReg j) = u.2 ⟨j, hj⟩) →
      (r3' rVPc = v.1 ∧ ∀ (j : Nat) (hj : j < R), r3' (vReg j) = v.2 ⟨j, hj⟩) →
      H.DetRunsTo x.length S₀ (R + 1 + tD) (oBaseStep, regs) (offA, r3') →
      ∀ (d : Fin R) (val q : Nat), val < 2 ^ S₀ → q < 2 ^ S₀ → H.prog[offA + 1]? = some (.setConst rWPc q oCmpWV) →
      H.DetRunsTo x.length S₀ 1 (offA, r3') (offA + 1, updateReg r3' (wReg d.1) val) →
      M.stepNext x.length u = .det ⟨q, updateReg u.2 d val⟩ →
      H.HaltsIn x t_rem (oBaseStep, regs) ∧ H.SpaceBoundedRun x S₀ t_rem (oBaseStep, regs) ∧
      (H.eval x t_rem (oBaseStep, regs) = true ↔ NondetStepIn M x.length s₀ u v) := by
  intro H R R_H u v oBaseStep oCmpWV rVPc rWPc vReg wReg r3' hsp3' hr3'_w hr3'_v hPre' d val q hval hq p1 s01 hSt
  have hR_le : 10 + 3 * R ≤ R_H := by dsimp only [R_H, R]; omega
  have hw_lt10 : ∀ r : Fin R_H, r.1 < 10 → ∀ j, wReg j ≠ r := fun r hr j =>
    Fin.ne_of_val_ne (by have := (savRegW_ge hR_le hR j).1; dsimp only [wReg]; omega)
  let rA0 : Fin R_H → Nat := updateReg r3' (wReg d.1) val; let rA : Fin R_H → Nat := updateReg rA0 rWPc q
  have hspA0 : Cfg.InSpace S₀ (offA + 1, rA0) := inSpace_update (hsp3' _) hval
  have hspA : Cfg.InSpace S₀ (oCmpWV, rA) := inSpace_pc (inSpace_update hspA0 hq)
  have hrA_wp : rA rWPc = q := updateReg_same rA0 rWPc q
  have hrA_vp : rA rVPc = v.1 := by
    dsimp only [rA, rA0]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rVPc, rWPc]; omega)),
      updateReg_ne _ (hw_lt10 rVPc (by dsimp only [rVPc]; omega) d.1).symm, hr3'_v.1]
  have hrA_w : ∀ (j : Nat) (hj : j < R), rA (wReg j) = updateReg u.2 d val ⟨j, hj⟩ := fun j hj => by
    dsimp only [rA, rA0]; rw [updateReg_ne _ (hw_lt10 rWPc (by dsimp only [rWPc]; omega) j)]
    by_cases hjd : j = d.1
    · rw [congrArg wReg hjd, updateReg_same r3' (wReg d.1) val,
        (Fin.ext hjd : (⟨j, hj⟩ : Fin R) = d), updateReg_same u.2 d val]
    · have hne : wReg j ≠ wReg d.1 := fun heq => hjd (savRegW_inj hR_le hR j d.1 hj d.2 heq)
      rw [updateReg_ne _ hne, hr3'_w j hj, updateReg_ne _ (Fin.ne_of_val_ne hjd)]
  have hrA_v : ∀ (j : Nat) (hj : j < R), rA (vReg j) = v.2 ⟨j, hj⟩ := fun j hj => by
    have hvge := savRegV_ge hR_le hR j
    dsimp only [rA, rA0]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rWPc, vReg]; omega)),
      updateReg_ne _ (savRegV_ne_W hR_le hR j d.1), hr3'_v.2 j hj]
  have s12 : H.DetRunsTo x.length S₀ 1 (offA + 1, rA0) (oCmpWV, rA) := RuzzoATM.DetRunsTo.single
    (n := x.length) (S := S₀) hspA0 (H.stepNext_setConst (n := x.length) (regs := (rA0 : Fin H.numRegs → Nat)) p1)
  refine sav_baseStep_finishCmp (s₀ := s₀) M hR cS_M dS_M cT_M dT_M sub hS₀_pos hbCmpWV hbReject
    regs hcmp_rem ht_le r3' rA q (updateReg u.2 d val) hPre' hspA hrA_wp hrA_vp hrA_w hrA_v (s01.trans s12) ?_
  unfold NondetStepIn; rw [hSt]; dsimp only
  exact ⟨fun ⟨_, _, h⟩ => ⟨congrArg Prod.fst h |>.symm, fun j hj => (congrFun (congrArg Prod.snd h) ⟨j, hj⟩).symm⟩,
    fun ⟨h1, h2⟩ => ⟨hu_sp, hv_sp, Prod.ext h1.symm (funext fun j => (h2 j.1 j.2).symm)⟩⟩

private theorem sav_baseStep_spec {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs) (hnd : M.IsNondet)
    (cS_M dS_M cT_M dT_M : Nat) (sub : BoundSubroutine T S f)
    {s₀ S₀ t_rem : Nat} {x : Word}
    (hS'_s0 : s₀ + 1 ≤ S₀) (hS'_cB : M.constBound ≤ S₀) (hS'_bwT : bitWidth (savMaxTarget M) ≤ S₀)
    (hS'_bwN : bitWidth x.length ≤ S₀)
    (hbBaseStep : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11))
      (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bBaseStep)
    (hbCmpWV : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
        (M.numRegs + 2 * M.prog.length + 2)) (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bCmpWV)
    (hbReject : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
        (M.numRegs + 2 * M.prog.length + 2) + (10 * M.numRegs + 11))
      (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bReject)
    (hbStepTab : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
        (M.numRegs + 2 * M.prog.length + 2) + (10 * M.numRegs + 11) + 1 + 2 * M.prog.length)
      (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bStepTab)
    (regs : Fin (10 + 3 * M.numRegs + sub.numRegs) → Nat)
    (hsp : Cfg.InSpace S₀ (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs +
      (2 * M.prog.length + 2) + 1 + (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) +
      (10 * M.numRegs + 11), regs))
    (hu_sp : Cfg.InSpace (R := M.numRegs) s₀
      ⟨regs ⟨2, by omega⟩, fun j => regs (savRegU M.numRegs _ (by omega) hR j.1)⟩)
    (hv_sp : Cfg.InSpace (R := M.numRegs) s₀
      ⟨regs ⟨3, by omega⟩, fun j => regs (savRegV M.numRegs _ (by omega) hR j.1)⟩)
    (ht : 2 * M.prog.length + 7 * S₀ + M.numRegs * (7 * S₀ + 5) + 12 ≤ t_rem) :
    let H := savitchATM M hR cS_M dS_M cT_M dT_M sub
    let R := M.numRegs; let R_H := 10 + 3 * R + sub.numRegs
    let u : Cfg R := ⟨regs ⟨2, by omega⟩, fun j => regs (savRegU R R_H (by omega) hR j.1)⟩
    let v : Cfg R := ⟨regs ⟨3, by omega⟩, fun j => regs (savRegV R R_H (by omega) hR j.1)⟩
    let oBaseStep := sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * R +
      (2 * M.prog.length + 2) + 1 + (11 + 7 * R) + (R + 2) + (R + 2) + (10 * R + 11)
    H.HaltsIn x t_rem (oBaseStep, regs) ∧
    H.SpaceBoundedRun x S₀ t_rem (oBaseStep, regs) ∧
    (H.eval x t_rem (oBaseStep, regs) = true ↔ NondetStepIn M x.length s₀ u v) := by
  intro H R R_H u v oBaseStep
  let P := M.prog.length
  let rUPc : Fin R_H := ⟨2, by omega⟩; let rVPc : Fin R_H := ⟨3, by omega⟩
  let rWPc : Fin R_H := ⟨4, by omega⟩; let rTmp1 : Fin R_H := ⟨5, by omega⟩
  let uReg := savRegU R R_H (by omega) hR; let vReg := savRegV R R_H (by omega) hR
  let wReg := savRegW R R_H (by omega) hR
  let oCmpWV := oBaseStep + R + 2 * P + 2
  let oReject := oCmpWV + 10 * R + 11
  let oStepTab := oReject + 1 + 2 * P
  have hoCW : sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs +
      (2 * M.prog.length + 2) + 1 + (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) +
      (10 * M.numRegs + 11) + (M.numRegs + 2 * M.prog.length + 2) = oCmpWV := by
    dsimp only [oCmpWV, oBaseStep, R, P]; omega
  have hbBS' : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub) oBaseStep
      (copyChain uReg wReg 0 R oBaseStep ++ [.copy rTmp1 rUPc (oBaseStep + R + 1)] ++
        pcDispChain rTmp1 4 P (oBaseStep + R + 1) oStepTab oReject) :=
    sav_hasBlock_rw (off' := oBaseStep) hbBaseStep (by dsimp only [oBaseStep, R])
      (by dsimp only [mkSavBlocks, R, P, R_H, uReg, wReg, rTmp1, rUPc, oBaseStep, oStepTab, oReject, oCmpWV]
          simp only [Nat.add_assoc]; all_goals rfl)
  have hbCopy : HasBlock H oBaseStep (copyChain uReg wReg 0 R oBaseStep) :=
    sav_append_left (sav_append_left hbBS')
  have pCpy : H.prog[oBaseStep + R]? = some (.copy rTmp1 rUPc (oBaseStep + R + 1)) := by
    have hbC := sav_append_right (off' := oBaseStep + R) (sav_append_left hbBS') (by simp [copyChain_length])
    dsimp only [H]; exact sav_get? hbC (i := 0) (by simp) rfl rfl
  have hbDisp : HasBlock H (oBaseStep + R + 1) (pcDispChain rTmp1 4 P (oBaseStep + R + 1) oStepTab oReject) :=
    sav_append_right (off' := oBaseStep + R + 1) hbBS' (by simp [copyChain_length]; dsimp only [R]; omega)
  have pRej : H.prog[oReject]? = some .reject := by
    have hbRj' : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub) oReject
        ([.reject] : List (Instr (10 + 3 * M.numRegs + sub.numRegs))) :=
      sav_hasBlock_rw (off' := oReject) hbReject (by dsimp only [oReject, oCmpWV, oBaseStep, R, P]; omega)
        (by dsimp only [mkSavBlocks])
    dsimp only [H]; exact sav_get? hbRj' (i := 0) (by simp) rfl rfl
  obtain ⟨(r1 : Fin R_H → Nat), hr1W, hr1O, hsp1, s1⟩ := copyChain_spec (H := H) (srcAt := uReg) (dstAt := wReg)
    (fun a b => savRegU_ne_W (by omega : 10 + 3 * R ≤ R_H) hR a b) R 0 oBaseStep x.length S₀ regs
    (fun a b _ ha _ hb heq => savRegW_inj (by omega) hR a b (by omega) (by omega) heq) hbCopy hsp
  have hS₀_pos : 1 ≤ S₀ := by omega
  have hw_lt10 : ∀ r : Fin R_H, r.1 < 10 → ∀ j, wReg j ≠ r := fun r hr j =>
    Fin.ne_of_val_ne (by have := (savRegW_ge (by omega : 10 + 3 * R ≤ R_H) hR j).1; dsimp [wReg]; omega)
  have hr1_u : r1 rUPc = u.1 ∧ ∀ (j : Nat) (hj : j < R), r1 (uReg j) = regs (uReg j) :=
    ⟨hr1O rUPc (fun j _ => by rw [Nat.zero_add]; exact hw_lt10 rUPc (by dsimp [rUPc]; omega) j),
     fun j _ => hr1O (uReg j) (fun j' _ => by
       rw [Nat.zero_add]; exact (savRegU_ne_W (by omega : 10 + 3 * R ≤ R_H) hR j j').symm)⟩
  have hr1_v : r1 rVPc = v.1 ∧ ∀ (j : Nat) (hj : j < R), r1 (vReg j) = regs (vReg j) :=
    ⟨hr1O rVPc (fun j _ => by rw [Nat.zero_add]; exact hw_lt10 rVPc (by dsimp [rVPc]; omega) j),
     fun j _ => hr1O (vReg j) (fun j' _ => by
       rw [Nat.zero_add]; exact (savRegV_ne_W (by omega : 10 + 3 * R ≤ R_H) hR j j').symm)⟩
  let r2 : Fin R_H → Nat := updateReg r1 rTmp1 u.1
  have hsp2 : Cfg.InSpace S₀ (oBaseStep + R + 1, r2) := inSpace_update hsp1 (hr1_u.1 ▸ hsp1 rUPc)
  have s2 : H.DetRunsTo x.length S₀ 1 (oBaseStep + R, r1) (oBaseStep + R + 1, r2) :=
    RuzzoATM.DetRunsTo.single hsp1 (by dsimp only [r2]; rw [← hr1_u.1]; exact H.stepNext_copy pCpy)
  obtain ⟨tD, htD, sD⟩ := pcDispChain_spec (H := H) (n := x.length) (S := S₀) P (oBaseStep + R + 1)
    oStepTab oReject r2 hbDisp hsp2
  have hmul_R7 : R * (7 * S₀ + 4) + R = R * (7 * S₀ + 5) := by ring
  have hr2T : r2 rTmp1 = u.1 := updateReg_same _ _ _
  rw [hr2T] at sD
  let r3 : Fin R_H → Nat := updateReg r2 rTmp1 (u.1 - P)
  have hsp3 : ∀ q, Cfg.InSpace S₀ (q, r3) := fun _ =>
    inSpace_update hsp2 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hsp2 rTmp1 |> fun h => hr2T ▸ h))
  have hr3_w : ∀ (j : Nat) (hj : j < R), r3 (wReg j) = u.2 ⟨j, hj⟩ := fun j hj => by
    dsimp [r3, r2]; rw [updateReg_ne _ (hw_lt10 rTmp1 (by dsimp [rTmp1]; omega) j),
      updateReg_ne _ (hw_lt10 rTmp1 (by dsimp [rTmp1]; omega) j)]; simpa [Nat.zero_add] using hr1W j hj
  have hr3_u : ∀ j : Fin R, r3 (uReg j.1) = u.2 j := fun j => by
    have huge := savRegU_ge10 (by omega : 10 + 3 * R ≤ R_H) hR j.1
    have hnu : uReg j.1 ≠ rTmp1 := Fin.ne_of_val_ne (by dsimp only [rTmp1, uReg]; omega)
    dsimp [r3, r2]; rw [updateReg_ne _ hnu, updateReg_ne _ hnu]; exact hr1_u.2 j.1 j.2
  have hr3_v : r3 rVPc = v.1 ∧ ∀ (j : Nat) (hj : j < R), r3 (vReg j) = v.2 ⟨j, hj⟩ :=
    ⟨by have hn : rVPc ≠ rTmp1 := Fin.ne_of_val_ne (by dsimp only [rTmp1, rVPc]; omega)
        dsimp [r3, r2]; rw [updateReg_ne _ hn, updateReg_ne _ hn]; exact hr1_v.1,
     fun j hj => by
      have hvge := savRegV_ge (by omega : 10 + 3 * R ≤ R_H) hR j
      have hnv : vReg j ≠ rTmp1 := Fin.ne_of_val_ne (by dsimp only [rTmp1, vReg]; omega)
      dsimp [r3, r2]; rw [updateReg_ne _ hnv, updateReg_ne _ hnv]; exact hr1_v.2 j hj⟩
  have hPre := (s1.trans s2).trans sD
  have hL_fin : ∀ t' pc', 1 ≤ t' → t' ≤ 7 * S₀ + R * (7 * S₀ + 4) + 7 →
      pc' = (if u.1 < P then oStepTab + 4 * u.1 else oReject) →
      H.HaltsIn x t' (pc', r3) → H.SpaceBoundedRun x S₀ t' (pc', r3) →
      (H.eval x t' (pc', r3) = true ↔ NondetStepIn M x.length s₀ u v) →
      H.HaltsIn x t_rem (oBaseStep, regs) ∧ H.SpaceBoundedRun x S₀ t_rem (oBaseStep, regs) ∧
      (H.eval x t_rem (oBaseStep, regs) = true ↔ NondetStepIn M x.length s₀ u v) := by
    intro t' pc' ht' htle hpc' hh hsb hev
    subst hpc'
    have hm := sav_halts_eval_mono (by dsimp only [R, P] at *; omega : t' ≤ t_rem - (R + 1 + tD)) hh hsb
    have hrun := hPre.lift (x := x) (t₂ := t_rem - (R + 1 + tD))
    rw [show R + 1 + tD + (t_rem - (R + 1 + tD)) = t_rem by dsimp only [R, P] at *; omega] at hrun
    refine ⟨hrun.1.mpr hm.1, hrun.2.1.mpr hm.2.1, ?_⟩
    have hev_fin : H.eval x t_rem (oBaseStep, regs) = H.eval x t' (_, r3) := hrun.2.2.trans hm.2.2
    rw [hev_fin, hev]
  by_cases hlt : u.1 < P
  · simp only [hlt, ↓reduceIte] at hPre
    have hbST' : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub) oStepTab
        (savBuildTable 4 (savStepArm M sub.numRegs hR oCmpWV) 0 P oStepTab) :=
      sav_hasBlock_rw (off' := oStepTab) hbStepTab (by dsimp only [oStepTab, oReject, oCmpWV, oBaseStep, R, P]; ring)
        (sav_bStepTab_eq M hR cS_M dS_M cT_M dT_M sub
          (by dsimp only [oCmpWV, oBaseStep, R, P]; ring)
          (by dsimp only [oStepTab, oReject, oCmpWV, oBaseStep, R, P]; ring))
    have hbArm : HasBlock H (oStepTab + 4 * u.1) (savStepArm M sub.numRegs hR oCmpWV u.1 (oStepTab + 4 * u.1)) := by
      dsimp only [H]
      have h := sav_buildTable_hasArm 4 (savStepArm M sub.numRegs hR oCmpWV)
        (savStepArm_length M sub.numRegs hR oCmpWV) P 0 oStepTab oStepTab hbST' u.1
        (Nat.zero_le _) (by omega : u.1 < 0 + P)
      rwa [Nat.sub_zero] at h
    let offA := oStepTab + 4 * u.1
    have armGet : ∀ {i : Nat} {blk : List (Instr (10 + 3 * M.numRegs + sub.numRegs))} {ins},
        savStepArm M sub.numRegs hR oCmpWV u.1 offA = padRuzzo 4 blk →
        blk.length ≤ 4 → blk[i]? = some ins → H.prog[offA + i]? = some ins := fun {i} {blk} {ins} hblk hle hi =>
      @hasBlock_padRuzzo_get (savitchATM M hR cS_M dS_M cT_M dT_M sub) offA 4 i blk ins
        (hblk ▸ hbArm) hle hi
    have hcmp_rem : 7 * S₀ + R * (7 * S₀ + 4) + 5 ≤ t_rem - (R + 1 + tD + 2) := by
      dsimp only [R, P] at *; omega
    have ht_le : R + 1 + tD + 2 ≤ t_rem := by dsimp only [R, P] at *; omega
    have hCfg_eq : ∀ {a b : Cfg R},
        a = b ↔ (a.1 = b.1 ∧ ∀ (j : Nat) (hj : j < R), a.2 ⟨j, hj⟩ = b.2 ⟨j, hj⟩) := by
      intro a b; constructor
      · intro h; exact ⟨congrArg Prod.fst h, fun j hj => congrFun (congrArg Prod.snd h) ⟨j, hj⟩⟩
      · rintro ⟨h1, h2⟩; exact Prod.ext h1 (funext fun j => h2 j.1 j.2)
    have hFinishCmp := sav_baseStep_finishCmp (s₀ := s₀) (x := x) M hR cS_M dS_M cT_M dT_M sub hS₀_pos hbCmpWV
      hbReject regs hcmp_rem ht_le (tD := tD) (offA := offA)
    have hR_le : 10 + 3 * R ≤ R_H := by dsimp only [R_H, R]; omega
    have hFinishUpd := sav_baseStep_finishUpd (x := x) M hR cS_M dS_M cT_M dT_M sub hS₀_pos hbCmpWV hbReject
      regs hu_sp hv_sp hcmp_rem ht_le (tD := tD) (offA := offA)
    have hTgt_lt : ∀ q, q ≤ savMaxTarget M → q < 2 ^ S₀ := fun q hq =>
      Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hq (lt_two_pow_bitWidth _))
        (Nat.pow_le_pow_right (by omega : 0 < 2) hS'_bwT)
    have hRejArm : (savStepArm M sub.numRegs hR oCmpWV u.1 offA = padRuzzo 4 [.reject]) →
        ¬ NondetStepIn M x.length s₀ u v →
        H.HaltsIn x t_rem (oBaseStep, regs) ∧ H.SpaceBoundedRun x S₀ t_rem (oBaseStep, regs) ∧
        (H.eval x t_rem (oBaseStep, regs) = true ↔ NondetStepIn M x.length s₀ u v) := fun hblk hn => by
      have p0 : H.prog[offA + 0]? = some .reject :=
        armGet hblk (by simp only [List.length_cons, List.length_nil]; omega) rfl
      rw [Nat.add_zero] at p0
      have hs : H.stepNext x.length (offA, r3) = .rej := H.stepNext_reject p0
      exact hL_fin 1 offA (by dsimp only [R, P] at *; omega) (by dsimp only [R, P] at *; omega)
        (ite_eq_left_iff.mpr fun h => absurd hlt h).symm
        (by unfold RuzzoATM.HaltsIn; rw [hs]; trivial)
        (by unfold RuzzoATM.SpaceBoundedRun; rw [hs]; exact ⟨hsp3 offA, trivial⟩)
        (by simp [RuzzoATM.eval, hs, hn])
    have hStepN_gen : ∀ ins, M.prog[u.1]? = some ins → M.stepNext x.length u = match ins with
        | .accept => .acc | .reject => .rej | .checkInputBit idx exp oob => .readBit (u.2 idx) exp oob
        | .branchExist q₀ q₁ => .exist ⟨q₀, u.2⟩ ⟨q₁, u.2⟩ | .branchUniv q₀ q₁ => .univ ⟨q₀, u.2⟩ ⟨q₁, u.2⟩
        | .goto q => .det ⟨q, u.2⟩
        | .branchZero r qZ qP => .det ⟨if u.2 r == 0 then qZ else qP, u.2⟩
        | .branchOdd r qE qO => .det ⟨if u.2 r % 2 == 1 then qO else qE, u.2⟩
        | .setConst d val q => .det ⟨q, updateReg u.2 d val⟩
        | .copy d sr q => .det ⟨q, updateReg u.2 d (u.2 sr)⟩
        | .loadLen d q => .det ⟨q, updateReg u.2 d x.length⟩
        | .shlBit d b q => .det ⟨q, updateReg u.2 d (2 * u.2 d + b.toNat)⟩
        | .shr d q => .det ⟨q, updateReg u.2 d (u.2 d / 2)⟩
        | .inc d q => .det ⟨q, updateReg u.2 d (u.2 d + 1)⟩
        | .dec d q => .det ⟨q, updateReg u.2 d (u.2 d - 1)⟩ := fun ins hm => by
      unfold RuzzoATM.stepNext; rw [hm]; cases ins <;> rfl
    cases hg : M.prog[u.1]? with
    | none => exact absurd (List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩) (by rw [hg]; simp)
    | some ins =>
      have hStepN := hStepN_gen ins hg
      cases ins with
      | branchUniv q₀ q₁ => exfalso; exact hnd _ (List.mem_of_getElem? hg) q₀ q₁ rfl
      | accept =>
        exact hRejArm (by unfold savStepArm; rw [hg]; try rfl)
          (by unfold NondetStepIn; rw [hStepN]; rintro ⟨_, _, h⟩; exact h)
      | reject =>
        exact hRejArm (by unfold savStepArm; rw [hg]; try rfl)
          (by unfold NondetStepIn; rw [hStepN]; rintro ⟨_, _, h⟩; exact h)
      | checkInputBit idx exp oob =>
        exact hRejArm (by unfold savStepArm; rw [hg]; try rfl)
          (by unfold NondetStepIn; rw [hStepN]; rintro ⟨_, _, h⟩; exact h)
      | branchExist q₀ q₁ =>
        have hmt : instrMaxTarget (.branchExist q₀ q₁) ≤ savMaxTarget M := sav_target_le hg
        have hq₀ : q₀ < 2 ^ S₀ := hTgt_lt q₀ (le_trans (le_max_left _ _) hmt)
        have hq₁ : q₁ < 2 ^ S₀ := hTgt_lt q₁ (le_trans (le_max_right _ _) hmt)
        have p0 : H.prog[offA + 0]? = some (.branchExist (offA + 2) (offA + 3)) :=
          armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl
        have p2 : H.prog[offA + 2]? = some (.setConst rWPc q₀ oCmpWV) :=
          armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl
        have p3 : H.prog[offA + 3]? = some (.setConst rWPc q₁ oCmpWV) :=
          armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl
        rw [Nat.add_zero] at p0
        let rA0 := updateReg r3 rWPc q₀; let rA1 := updateReg r3 rWPc q₁
        have hs0 : H.DetRunsTo x.length S₀ 1 (offA + 2, r3) (oCmpWV, rA0) :=
          RuzzoATM.DetRunsTo.single (hsp3 _) (H.stepNext_setConst p2)
        have hs1 : H.DetRunsTo x.length S₀ 1 (offA + 3, r3) (oCmpWV, rA1) :=
          RuzzoATM.DetRunsTo.single (hsp3 _) (H.stepNext_setConst p3)
        have hspA0 : Cfg.InSpace S₀ (oCmpWV, rA0) := inSpace_update (hsp3 _) hq₀
        have hspA1 : Cfg.InSpace S₀ (oCmpWV, rA1) := inSpace_update (hsp3 _) hq₁
        have hrem1 : 7 * S₀ + R * (7 * S₀ + 4) + 5 ≤ t_rem - (R + 1 + tD + 2) := by
          dsimp only [R, P] at *; omega
        obtain ⟨hh0, hsb0, hev0⟩ := sav_cmpWV_spec (x := x) M hR cS_M dS_M cT_M dT_M sub hbCmpWV hbReject
          rA0 hspA0 hS₀_pos hrem1
        obtain ⟨hh1, hsb1, hev1⟩ := sav_cmpWV_spec (x := x) M hR cS_M dS_M cT_M dT_M sub hbCmpWV hbReject
          rA1 hspA1 hS₀_pos hrem1
        rw [hoCW] at hh0 hsb0 hev0 hh1 hsb1 hev1
        change H.HaltsIn _ _ _ at hh0 hh1; change H.SpaceBoundedRun _ _ _ _ at hsb0 hsb1
        have hev0' : H.eval x (t_rem - (R + 1 + tD + 2)) (oCmpWV, rA0) = true ↔
            (rA0 rWPc = rA0 rVPc ∧ ∀ j < R, rA0 (wReg j) = rA0 (vReg j)) := hev0
        have hev1' : H.eval x (t_rem - (R + 1 + tD + 2)) (oCmpWV, rA1) = true ↔
            (rA1 rWPc = rA1 rVPc ∧ ∀ j < R, rA1 (wReg j) = rA1 (vReg j)) := hev1
        have hl0 := hs0.lift (x := x) (t₂ := t_rem - (R + 1 + tD + 2))
        have hl1 := hs1.lift (x := x) (t₂ := t_rem - (R + 1 + tD + 2))
        have hex := sav_exist_step p0 (hsp3 offA) (t := 1 + (t_rem - (R + 1 + tD + 2))) (x := x)
        have hbr : H.HaltsIn x (2 + (t_rem - (R + 1 + tD + 2))) (offA, r3) ∧
            H.SpaceBoundedRun x S₀ (2 + (t_rem - (R + 1 + tD + 2))) (offA, r3) ∧
            (H.eval x (2 + (t_rem - (R + 1 + tD + 2))) (offA, r3) = true ↔
              ((q₀ = v.1 ∧ ∀ (j : Nat) (hj : j < R), u.2 ⟨j, hj⟩ = v.2 ⟨j, hj⟩) ∨
               (q₁ = v.1 ∧ ∀ (j : Nat) (hj : j < R), u.2 ⟨j, hj⟩ = v.2 ⟨j, hj⟩))) := by
          rw [show (2 : Nat) + (t_rem - (R + 1 + tD + 2)) = (1 + (t_rem - (R + 1 + tD + 2))) + 1 by omega]
          rw [hex.1, hex.2.1, hex.2.2, hl0.1, hl1.1, hl0.2.1, hl1.2.1, hl0.2.2, hl1.2.2]
          refine ⟨⟨hh0, hh1⟩, ⟨hsb0, hsb1⟩, ?_⟩
          rw [Bool.or_eq_true, hev0', hev1']
          have hA_eq : ∀ q (rA : Fin R_H → Nat), rA = updateReg r3 rWPc q →
              ((rA rWPc = rA rVPc ∧ ∀ j < R, rA (wReg j) = rA (vReg j)) ↔
              (q = v.1 ∧ ∀ (j : Nat) (hj : j < R), u.2 ⟨j, hj⟩ = v.2 ⟨j, hj⟩)) := fun q rA h => by
            subst h; rw [updateReg_same, updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rVPc, rWPc]; omega)), hr3_v.1]
            exact and_congr Iff.rfl (forall₂_congr fun j hj => by
              have hvge := savRegV_ge hR_le hR j
              rw [updateReg_ne _ (hw_lt10 rWPc (by dsimp only [rWPc]; omega) j),
                  updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rWPc, vReg]; omega)),
                  hr3_w j hj, hr3_v.2 j hj])
          rw [hA_eq q₀ rA0 rfl, hA_eq q₁ rA1 rfl]
        have hrun := hPre.lift (x := x) (t₂ := 2 + (t_rem - (R + 1 + tD + 2)))
        rw [show R + 1 + tD + (2 + (t_rem - (R + 1 + tD + 2))) = t_rem by
          rw [← Nat.add_assoc]; exact Nat.add_sub_of_le ht_le] at hrun
        refine ⟨hrun.1.mpr hbr.1, hrun.2.1.mpr hbr.2.1, ?_⟩
        rw [hrun.2.2]
        change H.eval x (2 + (t_rem - (R + 1 + tD + 2))) (offA, r3) = true ↔ _
        rw [hbr.2.2]
        unfold NondetStepIn; rw [hStepN]; dsimp only; rw [hCfg_eq, hCfg_eq]
        exact ⟨fun h => ⟨hu_sp, hv_sp, h.elim (fun x => Or.inl ⟨x.1.symm, fun j hj => (x.2 j hj).symm⟩)
          (fun x => Or.inr ⟨x.1.symm, fun j hj => (x.2 j hj).symm⟩)⟩,
          fun ⟨_, _, h⟩ => h.elim (fun x => Or.inl ⟨x.1.symm, fun j hj => (x.2 j hj).symm⟩)
            (fun x => Or.inr ⟨x.1.symm, fun j hj => (x.2 j hj).symm⟩)⟩
      | goto q =>
        have hq : q < 2 ^ S₀ := hTgt_lt q (sav_target_le hg)
        have p0 : H.prog[offA + 0]? = some (.setConst rWPc q oCmpWV) :=
          armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl
        rw [Nat.add_zero] at p0
        let rA := updateReg r3 rWPc q
        have sA : H.DetRunsTo x.length S₀ 1 (offA, r3) (oCmpWV, rA) :=
          RuzzoATM.DetRunsTo.single (hsp3 _) (H.stepNext_setConst p0)
        have hspA : Cfg.InSpace S₀ (oCmpWV, rA) := inSpace_update (hsp3 _) hq
        obtain ⟨hhC, hsbC, hevC⟩ := sav_cmpWV_spec (x := x) M hR cS_M dS_M cT_M dT_M sub hbCmpWV hbReject
          rA hspA hS₀_pos (by clear * - hcmp_rem; omega : 7 * S₀ + R * (7 * S₀ + 4) + 5 ≤ t_rem - (R + 1 + tD + 1))
        rw [hoCW] at hhC hsbC hevC
        change H.HaltsIn _ _ _ at hhC; change H.SpaceBoundedRun _ _ _ _ at hsbC
        have hevC' : H.eval x (t_rem - (R + 1 + tD + 1)) (oCmpWV, rA) = true ↔
            (rA rWPc = rA rVPc ∧ ∀ j < R, rA (wReg j) = rA (vReg j)) := hevC
        have hrun := (hPre.trans sA).lift (x := x) (t₂ := t_rem - (R + 1 + tD + 1))
        rw [show R + 1 + tD + 1 + (t_rem - (R + 1 + tD + 1)) = t_rem by
          exact Nat.add_sub_of_le (Nat.le_trans (Nat.le_succ _) ht_le)] at hrun
        refine ⟨hrun.1.mpr hhC, hrun.2.1.mpr hsbC, ?_⟩
        rw [hrun.2.2, hevC']
        dsimp only [rA]
        rw [updateReg_same, updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rVPc, rWPc]; omega)), hr3_v.1]
        unfold NondetStepIn; rw [hStepN]; dsimp only; rw [hCfg_eq]
        constructor
        · rintro ⟨hqv, hwr⟩
          refine ⟨hu_sp, hv_sp, hqv.symm, fun j hj => ?_⟩
          have hw := hwr j hj
          have hvge := savRegV_ge hR_le hR j
          rw [updateReg_ne _ (hw_lt10 rWPc (by dsimp only [rWPc]; omega) j),
              updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rWPc, vReg]; omega)),
              hr3_w j hj, hr3_v.2 j hj] at hw
          exact hw.symm
        · rintro ⟨_, _, hvq, hvu⟩
          refine ⟨hvq.symm, fun j hj => ?_⟩
          have hvge := savRegV_ge hR_le hR j
          rw [updateReg_ne _ (hw_lt10 rWPc (by dsimp only [rWPc]; omega) j),
              updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rWPc, vReg]; omega)),
              hr3_w j hj, hr3_v.2 j hj]
          exact (hvu j hj).symm
      | branchZero r qZ qP | branchOdd r qZ qP =>
        have hBranch : ∀ (cond : Bool), qZ < 2 ^ S₀ → qP < 2 ^ S₀ →
            H.prog[offA + 1]? = some (.setConst rWPc qZ oCmpWV) →
            H.prog[offA + 2]? = some (.setConst rWPc qP oCmpWV) →
            H.DetRunsTo x.length S₀ 1 (offA, r3) (if cond then offA + 1 else offA + 2, r3) →
            (M.stepNext x.length u = .det ⟨if cond then qZ else qP, u.2⟩) →
            H.HaltsIn x t_rem (oBaseStep, regs) ∧ H.SpaceBoundedRun x S₀ t_rem (oBaseStep, regs) ∧
            (H.eval x t_rem (oBaseStep, regs) = true ↔ NondetStepIn M x.length s₀ u v) :=
          fun cond hZ hP p1 p2 s01 hSt => by
          let qNext := if cond then qZ else qP
          let rA := updateReg r3 rWPc qNext
          have hqN : qNext < 2 ^ S₀ := by dsimp [qNext]; split_ifs <;> assumption
          have s12 : H.DetRunsTo x.length S₀ 1 (if cond then offA + 1 else offA + 2, r3) (oCmpWV, rA) := by
            cases hc : cond
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact RuzzoATM.DetRunsTo.single (hsp3 _)
                (by dsimp only [rA, qNext]; simp only [hc]; exact H.stepNext_setConst (n := x.length) (regs := r3) p2)
            · simp only [↓reduceIte]
              exact RuzzoATM.DetRunsTo.single (hsp3 _)
                (by dsimp only [rA, qNext]; simp only [hc]; exact H.stepNext_setConst (n := x.length) (regs := r3) p1)
          refine hFinishCmp r3 rA qNext u.2 hPre (inSpace_update (hsp3 _) hqN) (updateReg_same _ _ _)
            (by dsimp only [rA]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rVPc, rWPc]; omega)), hr3_v.1])
            (fun j hj => by
              dsimp only [rA]; rw [updateReg_ne _ (hw_lt10 rWPc (by dsimp only [rWPc]; omega) j), hr3_w j hj])
            (fun j hj => by
              have hvge := (savRegV_ge hR_le hR j).1
              have hne : rWPc ≠ vReg j := Fin.ne_of_val_ne (by dsimp [rWPc, vReg] at hvge ⊢; omega)
              dsimp only [rA]; rw [updateReg_ne _ hne.symm, hr3_v.2 j hj])
            (s01.trans s12) ?_
          unfold NondetStepIn; rw [hSt]; dsimp only; rw [hCfg_eq]
          exact ⟨fun ⟨_, _, h1, h2⟩ => ⟨h1.symm, fun j hj => (h2 j hj).symm⟩,
                 fun ⟨h1, h2⟩ => ⟨hu_sp, hv_sp, h1.symm, fun j hj => (h2 j hj).symm⟩⟩
        first
        | (have hmt : instrMaxTarget (.branchZero r qZ qP) ≤ savMaxTarget M := sav_target_le hg
           have hqZ : qZ < 2 ^ S₀ := hTgt_lt qZ (le_trans (le_max_left _ _) hmt)
           have hqP : qP < 2 ^ S₀ := hTgt_lt qP (le_trans (le_max_right _ _) hmt)
           have p0 : H.prog[offA + 0]? = some (.branchZero (uReg r.1) (offA + 1) (offA + 2)) :=
             armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl
           rw [Nat.add_zero] at p0
           exact hBranch (u.2 r == 0) hqZ hqP
             (armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl)
             (armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl)
             (RuzzoATM.DetRunsTo.single (hsp3 _)
               (by rw [H.stepNext_branchZero (regs := (r3 : Fin H.numRegs → Nat)) p0, hr3_u r]))
             hStepN)
        | (have hmt : instrMaxTarget (.branchOdd r qZ qP) ≤ savMaxTarget M := sav_target_le hg
           have hqE : qZ < 2 ^ S₀ := hTgt_lt qZ (le_trans (le_max_left _ _) hmt)
           have hqO : qP < 2 ^ S₀ := hTgt_lt qP (le_trans (le_max_right _ _) hmt)
           have p0 : H.prog[offA + 0]? = some (.branchOdd (uReg r.1) (offA + 1) (offA + 2)) :=
             armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl
           rw [Nat.add_zero] at p0
           exact hBranch (!(u.2 r % 2 == 1)) hqE hqO
             (armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl)
             (armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl)
             (RuzzoATM.DetRunsTo.single (hsp3 _) (by
               rw [H.stepNext_branchOdd (regs := (r3 : Fin H.numRegs → Nat)) p0, hr3_u r]
               cases (u.2 r % 2 == 1) <;> rfl))
             (by rw [hStepN]; dsimp only; cases (u.2 r % 2 == 1) <;> rfl))
      | setConst d val q =>
        have hval := Nat.lt_of_lt_of_le (sav_constBound_le M hg) (Nat.pow_le_pow_right (by omega : 0 < 2) hS'_cB)
        have p0 : H.prog[offA + 0]? = some (.setConst (wReg d.1) val (offA + 1)) :=
          armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl
        rw [Nat.add_zero] at p0
        exact hFinishUpd r3 hsp3 hr3_w hr3_v hPre d val q hval (hTgt_lt q (sav_target_le hg))
          (armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl)
          (RuzzoATM.DetRunsTo.single (hsp3 _) (H.stepNext_setConst p0)) hStepN
      | copy d sr q =>
        have p0 : H.prog[offA + 0]? = some (.copy (wReg d.1) (wReg sr.1) (offA + 1)) :=
          armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl
        rw [Nat.add_zero] at p0
        exact hFinishUpd r3 hsp3 hr3_w hr3_v hPre d (u.2 sr) q (hr3_w sr.1 sr.2 ▸ hsp3 0 (wReg sr.1))
          (hTgt_lt q (sav_target_le hg)) (armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl)
          (RuzzoATM.DetRunsTo.single (hsp3 _)
            (by rw [← hr3_w sr.1 sr.2]; exact H.stepNext_copy (regs := (r3 : Fin H.numRegs → Nat)) p0)) hStepN
      | loadLen d q =>
        have hlen : x.length < 2 ^ S₀ :=
          Nat.lt_of_lt_of_le (lt_two_pow_bitWidth x.length) (Nat.pow_le_pow_right (by omega : 0 < 2) hS'_bwN)
        have p0 : H.prog[offA + 0]? = some (.loadLen (wReg d.1) (offA + 1)) :=
          armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl
        rw [Nat.add_zero] at p0
        exact hFinishUpd r3 hsp3 hr3_w hr3_v hPre d x.length q hlen (hTgt_lt q (sav_target_le hg))
          (armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl)
          (RuzzoATM.DetRunsTo.single (hsp3 _) (H.stepNext_loadLen p0)) hStepN
      | shlBit d b q =>
        have hval : 2 * u.2 d + b.toNat < 2 ^ S₀ := by
          have hs1 : u.2 d < 2 ^ s₀ := hu_sp d; have hb2 : b.toNat < 2 := by cases b <;> decide
          have h2s := Nat.pow_le_pow_right (by omega : 0 < 2) hS'_s0; rw [Nat.pow_succ] at h2s; omega
        have p0 : H.prog[offA + 0]? = some (.shlBit (wReg d.1) b (offA + 1)) :=
          armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl
        rw [Nat.add_zero] at p0
        exact hFinishUpd r3 hsp3 hr3_w hr3_v hPre d (2 * u.2 d + b.toNat) q hval (hTgt_lt q (sav_target_le hg))
          (armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl) (RuzzoATM.DetRunsTo.single (hsp3 _)
            (by rw [← hr3_w d.1 d.2]; exact H.stepNext_shlBit (regs := (r3 : Fin H.numRegs → Nat)) p0)) hStepN
      | shr d q =>
        have hval : u.2 d / 2 < 2 ^ S₀ := Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
          (Nat.lt_of_lt_of_le (hu_sp d) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))
        have p0 : H.prog[offA + 0]? = some (.shr (wReg d.1) (offA + 1)) :=
          armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl
        rw [Nat.add_zero] at p0
        exact hFinishUpd r3 hsp3 hr3_w hr3_v hPre d (u.2 d / 2) q hval (hTgt_lt q (sav_target_le hg))
          (armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl) (RuzzoATM.DetRunsTo.single (hsp3 _)
            (by rw [← hr3_w d.1 d.2]; exact H.stepNext_shr (regs := (r3 : Fin H.numRegs → Nat)) p0)) hStepN
      | inc d q =>
        have hval : u.2 d + 1 < 2 ^ S₀ := by
          have hs1 : u.2 d < 2 ^ s₀ := hu_sp d
          have h2s := Nat.pow_le_pow_right (by omega : 0 < 2) hS'_s0; rw [Nat.pow_succ] at h2s; omega
        have p0 : H.prog[offA + 0]? = some (.inc (wReg d.1) (offA + 1)) :=
          armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl
        rw [Nat.add_zero] at p0
        exact hFinishUpd r3 hsp3 hr3_w hr3_v hPre d (u.2 d + 1) q hval (hTgt_lt q (sav_target_le hg))
          (armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl) (RuzzoATM.DetRunsTo.single (hsp3 _)
            (by rw [← hr3_w d.1 d.2]; exact H.stepNext_inc (regs := (r3 : Fin H.numRegs → Nat)) p0)) hStepN
      | dec d q =>
        have hval : u.2 d - 1 < 2 ^ S₀ := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (Nat.lt_of_lt_of_le (hu_sp d) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))
        have p0 : H.prog[offA + 0]? = some (.dec (wReg d.1) (offA + 1)) :=
          armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl
        rw [Nat.add_zero] at p0
        exact hFinishUpd r3 hsp3 hr3_w hr3_v hPre d (u.2 d - 1) q hval (hTgt_lt q (sav_target_le hg))
          (armGet (by unfold savStepArm; rw [hg]; try rfl) (by simp) rfl) (RuzzoATM.DetRunsTo.single (hsp3 _)
            (by rw [← hr3_w d.1 d.2]; exact H.stepNext_dec (regs := (r3 : Fin H.numRegs → Nat)) p0)) hStepN
  · simp only [hlt, ↓reduceIte] at hPre
    have hs : H.stepNext x.length (oReject, r3) = .rej := H.stepNext_reject pRej
    exact hL_fin 1 oReject (by omega) (by dsimp only [R, P] at *; omega)
      (ite_eq_right_iff.mpr fun h => absurd h hlt).symm
      (by simp [RuzzoATM.HaltsIn, hs])
      (by unfold RuzzoATM.SpaceBoundedRun; rw [hs]; exact ⟨hsp3 _, trivial⟩)
      (by simp [RuzzoATM.eval, hs]; exact fun hn => hlt (nondetStepIn_lt_prog hn))

private theorem sav_base_spec {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs) (hnd : M.IsNondet)
    (cS_M dS_M cT_M dT_M : Nat) (sub : BoundSubroutine T S f)
    {s₀ S₀ t_rem : Nat} {x : Word}
    (hS'_s0 : s₀ + 1 ≤ S₀) (hS'_cB : M.constBound ≤ S₀) (hS'_bwT : bitWidth (savMaxTarget M) ≤ S₀)
    (hS'_bwN : bitWidth x.length ≤ S₀)
    (hbBase : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2)) (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bBase)
    (hbBaseStep : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11))
      (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bBaseStep)
    (hbCmpWV : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
        (M.numRegs + 2 * M.prog.length + 2)) (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bCmpWV)
    (hbReject : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
        (M.numRegs + 2 * M.prog.length + 2) + (10 * M.numRegs + 11))
      (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bReject)
    (hbStepTab : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
        (M.numRegs + 2 * M.prog.length + 2) + (10 * M.numRegs + 11) + 1 + 2 * M.prog.length)
      (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bStepTab)
    (regs : Fin (10 + 3 * M.numRegs + sub.numRegs) → Nat)
    (hsp : Cfg.InSpace S₀ (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs +
      (2 * M.prog.length + 2) + 1 + (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2), regs))
    (hu_sp : Cfg.InSpace (R := M.numRegs) s₀
      ⟨regs ⟨2, by omega⟩, fun j => regs (savRegU M.numRegs _ (by omega) hR j.1)⟩)
    (hv_sp : Cfg.InSpace (R := M.numRegs) s₀
      ⟨regs ⟨3, by omega⟩, fun j => regs (savRegV M.numRegs _ (by omega) hR j.1)⟩)
    (ht : 2 * M.prog.length + 14 * S₀ + M.numRegs * (14 * S₀ + 9) + 17 ≤ t_rem) :
    let H := savitchATM M hR cS_M dS_M cT_M dT_M sub
    let R := M.numRegs; let R_H := 10 + 3 * R + sub.numRegs
    let u : Cfg R := ⟨regs ⟨2, by omega⟩, fun j => regs (savRegU R R_H (by omega) hR j.1)⟩
    let v : Cfg R := ⟨regs ⟨3, by omega⟩, fun j => regs (savRegV R R_H (by omega) hR j.1)⟩
    let oBase := sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * R +
      (2 * M.prog.length + 2) + 1 + (11 + 7 * R) + (R + 2) + (R + 2)
    H.HaltsIn x t_rem (oBase, regs) ∧
    H.SpaceBoundedRun x S₀ t_rem (oBase, regs) ∧
    (H.eval x t_rem (oBase, regs) = true ↔ Reach2Pow M x s₀ 0 u v) := by
  intro H R R_H u v oBase
  let P := M.prog.length
  let rUPc : Fin R_H := ⟨2, by omega⟩; let rVPc : Fin R_H := ⟨3, by omega⟩
  let rTmp1 : Fin R_H := ⟨5, by omega⟩; let rTmp2 : Fin R_H := ⟨6, by omega⟩
  let uReg := savRegU R R_H (by omega) hR; let vReg := savRegV R R_H (by omega) hR
  let oBaseStep := oBase + 10 * R + 11
  have hbBase' : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub) oBase
      (cmpEqBlock rUPc rVPc rTmp1 rTmp2 oBase (oBase + 10) oBaseStep ++
        cmpRegsEqChain uReg vReg rTmp1 rTmp2 0 R (oBase + 10) oBaseStep ++ [Instr.accept]) :=
    sav_hasBlock_rw (off' := oBase) hbBase (by dsimp only [oBase, R])
      (by dsimp only [mkSavBlocks, R, P, R_H, rUPc, rVPc, rTmp1, rTmp2, uReg, vReg, oBase, oBaseStep]
          simp only [Nat.add_assoc]; all_goals rfl)
  have hbB1 : HasBlock H oBase (cmpEqBlock rUPc rVPc rTmp1 rTmp2 oBase (oBase + 10) oBaseStep) :=
    sav_append_left (sav_append_left hbBase')
  have hbB2 : HasBlock H (oBase + 10) (cmpRegsEqChain uReg vReg rTmp1 rTmp2 0 R (oBase + 10) oBaseStep) :=
    sav_append_right (sav_append_left hbBase') (by simp [cmpEqBlock])
  have pAcc : H.prog[oBase + 10 * R + 10]? = some .accept := by
    have hbA := sav_append_right (off' := oBase + 10 * R + 10) hbBase'
      (by simp [cmpEqBlock, cmpRegsEqChain_length]; dsimp only [R]; omega)
    dsimp only [H]; exact sav_get? hbA (i := 0) (by simp) rfl rfl
  have hS₀_pos : 1 ≤ S₀ := by omega
  obtain ⟨t1, u1, u2, ht1, hu1, hu2, s1⟩ := cmpEqBlock_spec (H := H) (n := x.length) (S := S₀)
    (Fin.ne_of_val_ne (by dsimp [rTmp1, rTmp2]; omega))
    (Fin.ne_of_val_ne (by dsimp [rUPc, rTmp1]; omega)) (Fin.ne_of_val_ne (by dsimp [rVPc, rTmp1]; omega))
    (Fin.ne_of_val_ne (by dsimp [rUPc, rTmp2]; omega)) (Fin.ne_of_val_ne (by dsimp [rVPc, rTmp2]; omega))
    hbB1 regs hsp
  have ht1_le : t1 ≤ 7 * S₀ + 4 := by
    have hmax : max (bitWidth (regs rUPc)) (bitWidth (regs rVPc)) ≤ S₀ :=
      max_le (bitWidth_le_of_lt_two_pow hS₀_pos (hsp rUPc)) (bitWidth_le_of_lt_two_pow hS₀_pos (hsp rVPc))
    dsimp only [rUPc, rVPc] at ht1 hmax ⊢; omega
  let r1 : Fin R_H → Nat := updateReg (updateReg regs rTmp1 u1) rTmp2 u2
  have hsp1 : ∀ q, Cfg.InSpace S₀ (q, r1) := fun _ => inSpace_update (inSpace_update hsp hu1) hu2
  have hr1_uv : ∀ j, r1 (uReg j) = regs (uReg j) ∧ r1 (vReg j) = regs (vReg j) := fun j => by
    have hu := (savRegU_ge10 (by omega : 10 + 3 * R ≤ R_H) hR j).1
    have hv := (savRegV_ge (by omega : 10 + 3 * R ≤ R_H) hR j).1
    dsimp [r1]
    exact ⟨by rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rTmp2, uReg]; omega)),
                 updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rTmp1, uReg]; omega))],
           by rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rTmp2, vReg]; omega)),
                 updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rTmp1, vReg]; omega))]⟩
  have hr1_pc : r1 rUPc = u.1 ∧ r1 rVPc = v.1 :=
    ⟨by dsimp [r1]; rw [updateReg_ne _ (by simp [rUPc, rTmp2]), updateReg_ne _ (by simp [rUPc, rTmp1])],
     by dsimp [r1]; rw [updateReg_ne _ (by simp [rVPc, rTmp2]), updateReg_ne _ (by simp [rVPc, rTmp1])]⟩
  have hr1_sp_u : Cfg.InSpace s₀ ⟨r1 rUPc, fun j : Fin R => r1 (uReg j.1)⟩ := by
    rw [hr1_pc.1, show (fun j : Fin R => r1 (uReg j.1)) = fun j : Fin R => regs (uReg j.1) from
      funext fun j => (hr1_uv j.1).1]
    exact hu_sp
  have hr1_sp_v : Cfg.InSpace s₀ ⟨r1 rVPc, fun j : Fin R => r1 (vReg j.1)⟩ := by
    rw [hr1_pc.2, show (fun j : Fin R => r1 (vReg j.1)) = fun j : Fin R => regs (vReg j.1) from
      funext fun j => (hr1_uv j.1).2]
    exact hv_sp
  have hCfg_eq : (u = v) ↔ (u.1 = v.1 ∧ ∀ (j : Nat) (hj : j < R), u.2 ⟨j, hj⟩ = v.2 ⟨j, hj⟩) :=
    ⟨fun h => by rw [h]; exact ⟨rfl, fun _ _ => rfl⟩, fun ⟨h1, h2⟩ => Prod.ext h1 (funext fun j => h2 j.1 j.2)⟩
  by_cases hpc : u.1 = v.1
  · have hpc' : regs rUPc = regs rVPc := hpc; simp only [hpc', ↓reduceIte] at s1
    obtain ⟨t2, v1, v2, ht2, hv1, hv2, s2⟩ := cmpRegsEqChain_spec (H := H) (aAt := uReg) (bAt := vReg)
      (Fin.ne_of_val_ne (by dsimp [rTmp1, rTmp2]; omega))
      (fun a => have hu := (savRegU_ge10 (by omega : 10 + 3 * R ≤ R_H) hR a).1
                ⟨Fin.ne_of_val_ne (by dsimp [rTmp1, uReg]; omega),
                 Fin.ne_of_val_ne (by dsimp [rTmp2, uReg]; omega)⟩)
      (fun a => have hv := (savRegV_ge (by omega : 10 + 3 * R ≤ R_H) hR a).1
                ⟨Fin.ne_of_val_ne (by dsimp [rTmp1, vReg]; omega),
                 Fin.ne_of_val_ne (by dsimp [rTmp2, vReg]; omega)⟩)
      R 0 (oBase + 10) oBaseStep x.length S₀ S₀ r1 hbB2 (hsp1 _)
      (fun j _ => ⟨bitWidth_le_of_lt_two_pow hS₀_pos (hsp1 (oBase + 10) (uReg (0 + j))),
                   bitWidth_le_of_lt_two_pow hS₀_pos (hsp1 (oBase + 10) (vReg (0 + j)))⟩)
    let r2 : Fin R_H → Nat := updateReg (updateReg r1 rTmp1 v1) rTmp2 v2
    have hsp2 : ∀ q, Cfg.InSpace S₀ (q, r2) := fun _ => inSpace_update (inSpace_update (hsp1 _) hv1) hv2
    have hiff_uv : (∀ j < R, r1 (uReg (0 + j)) = r1 (vReg (0 + j))) ↔
        (∀ (j : Nat) (hj : j < R), u.2 ⟨j, hj⟩ = v.2 ⟨j, hj⟩) :=
      forall₂_congr fun j _ => by rw [Nat.zero_add, (hr1_uv j).1, (hr1_uv j).2]
    have hpc_eq : (if ∀ j < R, r1 (uReg (0 + j)) = r1 (vReg (0 + j)) then oBase + 10 + 10 * R else oBaseStep) =
        (if ∀ (j : Nat) (hj : j < R), u.2 ⟨j, hj⟩ = v.2 ⟨j, hj⟩ then oBase + 10 * R + 10 else oBaseStep) :=
      if_congr hiff_uv (by omega) rfl
    let s2' : H.DetRunsTo x.length S₀ t2 (oBase + 10, r1)
        (if ∀ (j : Nat) (hj : j < R), u.2 ⟨j, hj⟩ = v.2 ⟨j, hj⟩ then oBase + 10 * R + 10 else oBaseStep, r2) :=
      (congrArg (fun q => H.DetRunsTo x.length S₀ t2 (oBase + 10, r1) (q, r2)) hpc_eq).mp s2
    have hm_base : 2 * P + 7 * S₀ + R * (7 * S₀ + 5) + 12 ≤ t_rem - (t1 + t2) := by
      have hm : M.numRegs * (7 * S₀ + 4) + M.numRegs * (7 * S₀ + 5) = M.numRegs * (14 * S₀ + 9) := by ring
      dsimp only [R, P] at *; omega
    have ht_sum : t1 + t2 + (t_rem - (t1 + t2)) = t_rem := by dsimp only [R, P] at *; omega
    by_cases huv : ∀ (j : Nat) (hj : j < R), u.2 ⟨j, hj⟩ = v.2 ⟨j, hj⟩
    · have s2'' : H.DetRunsTo x.length S₀ t2 (oBase + 10, r1) (oBase + 10 * R + 10, r2) :=
        (congrArg (fun q => H.DetRunsTo x.length S₀ t2 (oBase + 10, r1) (q, r2))
          (ite_eq_left_iff.mpr fun h => absurd huv h)).mp s2'
      have hs : H.stepNext x.length (oBase + 10 * R + 10, r2) = .acc := H.stepNext_accept pAcc
      have hm := sav_halts_eval_mono (by dsimp only [R, P] at *; omega : 1 ≤ t_rem - (t1 + t2))
        (by unfold RuzzoATM.HaltsIn; rw [hs]; trivial)
        (by unfold RuzzoATM.SpaceBoundedRun; rw [hs]; exact ⟨hsp2 _, trivial⟩)
      have hrun := (s1.trans s2'').lift (x := x) (t₂ := t_rem - (t1 + t2))
      rw [ht_sum] at hrun
      refine ⟨hrun.1.mpr hm.1, hrun.2.1.mpr hm.2.1, ?_⟩
      have hev : H.eval x t_rem (oBase, regs) = H.eval x 1 (oBase + 10 * R + 10, r2) := hrun.2.2.trans hm.2.2
      rw [hev]; simp only [RuzzoATM.eval, hs, true_iff]
      exact ⟨hu_sp, hv_sp, Or.inl (hCfg_eq.mpr ⟨hpc, huv⟩)⟩
    · have s2'' : H.DetRunsTo x.length S₀ t2 (oBase + 10, r1) (oBaseStep, r2) :=
        (congrArg (fun q => H.DetRunsTo x.length S₀ t2 (oBase + 10, r1) (q, r2))
          (ite_eq_right_iff.mpr fun h => absurd h huv)).mp s2'
      have hr2_pc : r2 rUPc = u.1 ∧ r2 rVPc = v.1 :=
        ⟨by dsimp [r2]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rUPc, rTmp2]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rUPc, rTmp1]; omega)), hr1_pc.1],
         by dsimp [r2]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rVPc, rTmp2]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rVPc, rTmp1]; omega)), hr1_pc.2]⟩
      have hr2_uv : ∀ j, r2 (uReg j) = regs (uReg j) ∧ r2 (vReg j) = regs (vReg j) := fun j => by
        have hu := (savRegU_ge10 (by omega : 10 + 3 * R ≤ R_H) hR j).1
        have hv := (savRegV_ge (by omega : 10 + 3 * R ≤ R_H) hR j).1
        dsimp [r2]; exact ⟨by rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rTmp2, uReg]; omega)),
                                updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rTmp1, uReg]; omega)), (hr1_uv j).1],
                          by rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rTmp2, vReg]; omega)),
                                updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rTmp1, vReg]; omega)), (hr1_uv j).2]⟩
      have hu2_eq : (⟨r2 rUPc, fun j => r2 (uReg j.1)⟩ : Cfg R) = u :=
        Prod.ext hr2_pc.1 (funext fun j => (hr2_uv j.1).1)
      have hv2_eq : (⟨r2 rVPc, fun j => r2 (vReg j.1)⟩ : Cfg R) = v :=
        Prod.ext hr2_pc.2 (funext fun j => (hr2_uv j.1).2)
      obtain ⟨hhB, hsbB, hevB⟩ := sav_baseStep_spec M hR hnd cS_M dS_M cT_M dT_M sub hS'_s0 hS'_cB hS'_bwT hS'_bwN
        hbBaseStep hbCmpWV hbReject hbStepTab r2 (hsp2 oBaseStep) (hu2_eq.symm ▸ hu_sp) (hv2_eq.symm ▸ hv_sp)
        hm_base
      rw [hu2_eq, hv2_eq] at hevB
      have hrun := (s1.trans s2'').lift (x := x) (t₂ := t_rem - (t1 + t2))
      rw [ht_sum] at hrun
      dsimp only [H] at hrun hhB hsbB hevB ⊢
      refine ⟨hrun.1.mpr hhB, hrun.2.1.mpr hsbB, ?_⟩
      rw [hrun.2.2]; erw [hevB]
      exact ⟨fun h => ⟨hu_sp, hv_sp, Or.inr h⟩,
        fun ⟨_, _, h⟩ => h.elim (fun heq => absurd (hCfg_eq.mp heq).2 huv) id⟩
  · have hpc' : regs rUPc ≠ regs rVPc := hpc; simp only [hpc', ↓reduceIte] at s1
    have hu1_eq : (⟨r1 rUPc, fun j => r1 (uReg j.1)⟩ : Cfg R) = u :=
      Prod.ext hr1_pc.1 (funext fun j => (hr1_uv j.1).1)
    have hv1_eq : (⟨r1 rVPc, fun j => r1 (vReg j.1)⟩ : Cfg R) = v :=
      Prod.ext hr1_pc.2 (funext fun j => (hr1_uv j.1).2)
    obtain ⟨hhB, hsbB, hevB⟩ := sav_baseStep_spec M hR hnd cS_M dS_M cT_M dT_M sub hS'_s0 hS'_cB hS'_bwT hS'_bwN
      hbBaseStep hbCmpWV hbReject hbStepTab r1 (hsp1 oBaseStep) (hu1_eq.symm ▸ hu_sp) (hv1_eq.symm ▸ hv_sp)
      (by have hm : M.numRegs * (7 * S₀ + 5) ≤ M.numRegs * (14 * S₀ + 9) := Nat.mul_le_mul_left _ (by omega)
          dsimp only [R, P] at *; omega : 2 * P + 7 * S₀ + R * (7 * S₀ + 5) + 12 ≤ t_rem - t1)
    rw [hu1_eq, hv1_eq] at hevB
    have hevB' : H.eval x (t_rem - t1) (oBaseStep, r1) = true ↔ NondetStepIn M x.length s₀ u v := hevB
    have hrun := s1.lift (x := x) (t₂ := t_rem - t1)
    rw [show t1 + (t_rem - t1) = t_rem by omega] at hrun
    dsimp only [H] at hrun hhB hsbB hevB' ⊢
    refine ⟨hrun.1.mpr hhB, hrun.2.1.mpr hsbB, ?_⟩
    rw [hrun.2.2]; erw [hevB']
    exact ⟨fun h => ⟨hu_sp, hv_sp, Or.inr h⟩,
      fun ⟨_, _, h⟩ => h.elim (fun heq => absurd (hCfg_eq.mp heq).1 hpc) id⟩

private theorem sav_reachLoop_spec {T S f : Nat → Nat} (M : RuzzoATM) (hR : 0 < M.numRegs) (hnd : M.IsNondet)
    (cS_M dS_M cT_M dT_M : Nat) (sub : BoundSubroutine T S f)
    {s₀ S₀ : Nat} {x : Word}
    (hS'_s0 : s₀ + 1 ≤ S₀) (hS'_bwP : bitWidth M.prog.length ≤ S₀)
    (hS'_cB : M.constBound ≤ S₀) (hS'_bwT : bitWidth (savMaxTarget M) ≤ S₀) (hS'_bwN : bitWidth x.length ≤ S₀)
    (hbReachHead : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2))
      (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bReachHead)
    (hbRec : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1)
      (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bRec)
    (hbLeft : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs +
        (2 * M.prog.length + 2) + 1 + (11 + 7 * M.numRegs))
      (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bLeft)
    (hbRight : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs +
        (2 * M.prog.length + 2) + 1 + (11 + 7 * M.numRegs) + (M.numRegs + 2))
      (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bRight)
    (hbBase : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2)) (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bBase)
    (hbBaseStep : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11))
      (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bBaseStep)
    (hbCmpWV : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
        (M.numRegs + 2 * M.prog.length + 2)) (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bCmpWV)
    (hbReject : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
        (M.numRegs + 2 * M.prog.length + 2) + (10 * M.numRegs + 11))
      (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bReject)
    (hbStepTab : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
      (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
        (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
        (M.numRegs + 2 * M.prog.length + 2) + (10 * M.numRegs + 11) + 1 + 2 * M.prog.length)
      (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bStepTab) :
    ∀ (k t_rem : Nat) (regs : Fin (10 + 3 * M.numRegs + sub.numRegs) → Nat),
      let H := savitchATM M hR cS_M dS_M cT_M dT_M sub
      let R := M.numRegs; let R_H := 10 + 3 * R + sub.numRegs
      let u : Cfg R := ⟨regs ⟨2, by omega⟩, fun j => regs (savRegU R R_H (by omega) hR j.1)⟩
      let v : Cfg R := ⟨regs ⟨3, by omega⟩, fun j => regs (savRegV R R_H (by omega) hR j.1)⟩
      let oReachLoop := sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * R + (2 * M.prog.length + 2)
      let T_step := 4 * bitWidth M.prog.length + (R + 2) * (16 * S₀ + 20) + 20
      regs ⟨0, by omega⟩ = s₀ → regs ⟨1, by omega⟩ = k →
      regs ⟨2, by omega⟩ < 2 ^ bitWidth M.prog.length → regs ⟨3, by omega⟩ < 2 ^ bitWidth M.prog.length →
      u.InSpace s₀ → v.InSpace s₀ →
      (k + 1) * T_step + (2 * M.prog.length + 16 * bitWidth M.prog.length + 30) ≤ t_rem →
      Cfg.InSpace S₀ (oReachLoop, regs) →
      H.HaltsIn x t_rem (oReachLoop, regs) ∧
      H.SpaceBoundedRun x S₀ t_rem (oReachLoop, regs) ∧
      (v.1 < M.prog.length → (H.eval x t_rem (oReachLoop, regs) = true ↔ Reach2Pow M x s₀ k u v)) := by
  intro k
  let H := savitchATM M hR cS_M dS_M cT_M dT_M sub
  let R := M.numRegs; let P := M.prog.length
  let R_H := 10 + 3 * R + sub.numRegs
  let rS : Fin R_H := ⟨0, by omega⟩; let rDepth : Fin R_H := ⟨1, by omega⟩
  let rUPc : Fin R_H := ⟨2, by omega⟩; let rVPc : Fin R_H := ⟨3, by omega⟩
  let rWPc : Fin R_H := ⟨4, by omega⟩; let rTmp1 : Fin R_H := ⟨5, by omega⟩
  let rCnt : Fin R_H := ⟨8, by omega⟩
  let uReg := savRegU R R_H (by omega) hR; let vReg := savRegV R R_H (by omega) hR
  let wReg := savRegW R R_H (by omega) hR
  let oReachLoop := sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * R + (2 * P + 2)
  let oRec := oReachLoop + 1
  let oLeft := oRec + (11 + 7 * R)
  let oRight := oLeft + (R + 2)
  let oBase := oRight + (R + 2)
  let T_step := 4 * bitWidth P + (R + 2) * (16 * S₀ + 20) + 20
  have hR_le : 10 + 3 * R ≤ R_H := by dsimp only [R_H, R]; omega
  have pHead : H.prog[oReachLoop]? = some (.branchZero rDepth oBase oRec) := by
    have hbRH' : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub) oReachLoop [.branchZero rDepth oBase oRec] :=
      sav_hasBlock_rw (off' := oReachLoop) hbReachHead rfl
        (by dsimp only [mkSavBlocks, R, P, R_H, rDepth, oBase, oRec, oReachLoop]
            congr 2; omega)
    dsimp only [H]; exact sav_get? hbRH' (i := 0) Nat.zero_lt_one rfl rfl
  induction k with
  | zero =>
    intro t_rem regs _ _ _ _ _ _ _ hrS hrD huPc hvPc hu_sp hv_sp ht hsp
    have s0 : H.DetRunsTo x.length S₀ 1 (oReachLoop, regs) (oBase, regs) :=
      RuzzoATM.DetRunsTo.single hsp
        (by simpa [hrD, rDepth] using H.stepNext_branchZero (n := x.length) (regs := regs) pHead)
    have hT_le : 2 * P + 14 * S₀ + R * (14 * S₀ + 9) + 17 ≤ t_rem - 1 := by
      change (0 + 1) * (4 * bitWidth M.prog.length + (M.numRegs + 2) * (16 * S₀ + 20) + 20) +
        (2 * M.prog.length + 16 * bitWidth M.prog.length + 30) ≤ t_rem at ht
      have h1 : 14 * M.numRegs * S₀ ≤ 16 * M.numRegs * S₀ :=
        Nat.mul_le_mul_right S₀ (Nat.mul_le_mul_right M.numRegs (by omega : 14 ≤ 16))
      have hmul1 : (M.numRegs + 2) * (16 * S₀ + 20) = 16 * M.numRegs * S₀ + 20 * M.numRegs + 32 * S₀ + 40 := by ring
      have hmul2 : M.numRegs * (14 * S₀ + 9) = 14 * M.numRegs * S₀ + 9 * M.numRegs := by ring
      dsimp only [R, P] at *; omega
    obtain ⟨hhB, hsbB, hevB⟩ := sav_base_spec M hR hnd cS_M dS_M cT_M dT_M sub hS'_s0 hS'_cB hS'_bwT hS'_bwN
      hbBase hbBaseStep hbCmpWV hbReject hbStepTab regs (inSpace_pc hsp) hu_sp hv_sp hT_le
    have hrun := s0.lift (x := x) (t₂ := t_rem - 1)
    rw [show 1 + (t_rem - 1) = t_rem by omega] at hrun
    dsimp only [H] at hrun hhB hsbB hevB ⊢
    exact ⟨hrun.1.mpr hhB, hrun.2.1.mpr hsbB, fun _ => by rw [hrun.2.2]; exact hevB⟩
  | succ k ih =>
    intro t_rem regs _ _ _ _ _ _ _ hrS hrD huPc hvPc hu_sp hv_sp ht hsp
    change (k + 1 + 1) * T_step + (2 * P + 16 * bitWidth P + 30) ≤ t_rem at ht
    have hbRec' : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub) oRec
        ([.dec rDepth (oRec + 1), .setConst rCnt (bitWidth P) (oRec + 2)] ++
          guessBitsBlock rWPc rCnt rTmp1 (oRec + 2) (oRec + 9) ++ [.copy rCnt rS (oRec + 10)] ++
          guessRegsChain wReg rCnt rTmp1 0 R (oRec + 10) ++ [.branchUniv oLeft oRight]) :=
      sav_hasBlock_rw (off' := oRec) hbRec rfl
        (by dsimp only [mkSavBlocks, R, P, R_H, rDepth, rCnt, rWPc, rTmp1, rS, wReg, oRec, oLeft, oRight, oReachLoop]
            simp only [Nat.add_assoc]; all_goals rfl)
    have pR0 : H.prog[oRec + 0]? = some (.dec rDepth (oRec + 1)) := by
      dsimp only [H]; exact sav_get? (sav_append_left (sav_append_left (sav_append_left (sav_append_left hbRec'))))
        (i := 0) (by simp) rfl rfl
    have pR1 : H.prog[oRec + 1]? = some (.setConst rCnt (bitWidth P) (oRec + 2)) := by
      dsimp only [H]; exact sav_get? (sav_append_left (sav_append_left (sav_append_left (sav_append_left hbRec'))))
        (i := 1) (by simp) rfl rfl
    have hbGuessPc : HasBlock H (oRec + 2) (guessBitsBlock rWPc rCnt rTmp1 (oRec + 2) (oRec + 9)) :=
      sav_append_right (sav_append_left (sav_append_left (sav_append_left hbRec'))) (by simp)
    have pR9 : H.prog[oRec + 9]? = some (.copy rCnt rS (oRec + 10)) := by
      have h := sav_append_right (off' := oRec + 9) (sav_append_left (sav_append_left hbRec'))
        (by simp [guessBitsBlock])
      dsimp only [H]; exact sav_get? h (i := 0) (by simp) rfl rfl
    have hbGuessRegs : HasBlock H (oRec + 10) (guessRegsChain wReg rCnt rTmp1 0 R (oRec + 10)) :=
      sav_append_right (off' := oRec + 10) (sav_append_left hbRec') (by simp [guessBitsBlock])
    have pU : H.prog[oRec + 10 + 7 * R]? = some (.branchUniv oLeft oRight) := by
      have h := sav_append_right (off' := oRec + 10 + 7 * R) hbRec'
        (by simp [guessBitsBlock, guessRegsChain_length]; dsimp only [R]; omega)
      dsimp only [H]; exact sav_get? h (i := 0) (by simp) rfl rfl
    have hbLeft' : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub) oLeft
        ([.copy rVPc rWPc (oLeft + 1)] ++ copyChain wReg vReg 0 R (oLeft + 1) ++ [.goto oReachLoop]) :=
      sav_hasBlock_rw (off' := oLeft) hbLeft (by dsimp only [oLeft, oRec, oReachLoop, R])
        (by dsimp only [mkSavBlocks, R, P, R_H, rVPc, rWPc, wReg, vReg, oLeft, oRec, oReachLoop]
            simp only [Nat.add_assoc]; all_goals rfl)
    have pL0 : H.prog[oLeft + 0]? = some (.copy rVPc rWPc (oLeft + 1)) := by
      dsimp only [H]; exact sav_get? (sav_append_left (sav_append_left hbLeft')) (i := 0) (by simp) rfl rfl
    have hbL : HasBlock H (oLeft + 1) (copyChain wReg vReg 0 R (oLeft + 1)) :=
      sav_append_right (sav_append_left hbLeft') (by simp)
    have pLEnd : H.prog[oLeft + 1 + R]? = some (.goto oReachLoop) := by
      have h := sav_append_right (off' := oLeft + 1 + R) hbLeft'
        (by simp [copyChain_length]; dsimp only [R]; omega)
      dsimp only [H]; exact sav_get? h (i := 0) (by simp) rfl rfl
    have hbRight' : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub) oRight
        ([.copy rUPc rWPc (oRight + 1)] ++ copyChain wReg uReg 0 R (oRight + 1) ++ [.goto oReachLoop]) :=
      sav_hasBlock_rw (off' := oRight) hbRight (by dsimp only [oRight, oLeft, oRec, oReachLoop, R]) (by
        dsimp only [mkSavBlocks, R, P, R_H, rUPc, rWPc, wReg, uReg, oRight, oLeft, oRec, oReachLoop]
        simp only [Nat.add_assoc]; all_goals rfl)
    have pR0' : H.prog[oRight + 0]? = some (.copy rUPc rWPc (oRight + 1)) := by
      dsimp only [H]; exact sav_get? (sav_append_left (sav_append_left hbRight')) (i := 0) (by simp) rfl rfl
    have hbR : HasBlock H (oRight + 1) (copyChain wReg uReg 0 R (oRight + 1)) :=
      sav_append_right (sav_append_left hbRight') (by simp)
    have pREnd : H.prog[oRight + 1 + R]? = some (.goto oReachLoop) := by
      have h := sav_append_right (off' := oRight + 1 + R) hbRight'
        (by simp [copyChain_length]; dsimp only [R]; omega)
      dsimp only [H]; exact sav_get? h (i := 0) (by simp) rfl rfl
    have sH : H.DetRunsTo x.length S₀ 1 (oReachLoop, regs) (oRec, regs) :=
      RuzzoATM.DetRunsTo.single hsp
        (by simpa [hrD, rDepth] using H.stepNext_branchZero (n := x.length) (regs := regs) pHead)
    let r1 := updateReg regs rDepth k
    have hrD' : regs rDepth = k + 1 := hrD
    have hsp1 : Cfg.InSpace S₀ (oRec + 1, r1) :=
      inSpace_update hsp (Nat.lt_trans (Nat.lt_succ_self k) (by rw [Nat.succ_eq_add_one, ← hrD']; exact hsp rDepth))
    have s0 : H.DetRunsTo x.length S₀ 1 (oRec, regs) (oRec + 1, r1) :=
      RuzzoATM.DetRunsTo.single (inSpace_pc hsp)
        (by dsimp only [r1]; rw [← show regs rDepth - 1 = k by rw [hrD']; omega]; exact H.stepNext_dec pR0)
    let r2 := updateReg r1 rCnt (bitWidth P)
    have hbwP_lt : bitWidth P < 2 ^ S₀ :=
      Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n := bitWidth P)) (Nat.pow_le_pow_right (by omega : 0 < 2) hS'_bwP)
    have hsp2 : Cfg.InSpace S₀ (oRec + 2, r2) := inSpace_update hsp1 hbwP_lt
    have s1 : H.DetRunsTo x.length S₀ 1 (oRec + 1, r1) (oRec + 2, r2) :=
      RuzzoATM.DetRunsTo.single hsp1 (H.stepNext_setConst pR1)
    have hpre := (sH.trans s0).trans s1
    have ht_over : 4 * bitWidth P + R * (4 * s₀ + 4) + 10 ≤ T_step := by
      dsimp only [T_step]
      have h4s : 4 * s₀ + 4 ≤ 16 * S₀ + 20 := by omega
      have hmul1 : R * (4 * s₀ + 4) ≤ R * (16 * S₀ + 20) := Nat.mul_le_mul_left R h4s
      have hmul2 : R * (16 * S₀ + 20) ≤ (R + 2) * (16 * S₀ + 20) := Nat.mul_le_mul_right _ (by omega)
      omega
    have ht_split : 3 + (4 * bitWidth P + 3) + 1 + R * (4 * s₀ + 3) + 1 +
        ((k + 1) * T_step + (2 * P + 16 * bitWidth P + 30) + R + 2) ≤ t_rem := by
      have hm : (k + 1 + 1) * T_step = T_step + (k + 1) * T_step := by dsimp only [T_step]; ring
      have hR_mul : R * (4 * s₀ + 3) + R = R * (4 * s₀ + 4) := by ring
      rw [hm] at ht; dsimp only [T_step, R, P] at *; omega
    let remAfter := t_rem - (3 + (4 * bitWidth P + 3) + 1 + R * (4 * s₀ + 3) + 1)
    have hr2_cnt : r2 rCnt = bitWidth P := updateReg_same _ _ _
    have hg1 := guessBitsBlock_spec (H := H) (S := S₀)
      (Fin.ne_of_val_ne (by dsimp only [rWPc, rTmp1]; omega))
      (Fin.ne_of_val_ne (by dsimp only [rCnt, rTmp1]; omega))
      (Fin.ne_of_val_ne (by dsimp only [rCnt, rWPc]; omega))
      hbGuessPc x r2 hsp2 (by rw [hr2_cnt]; exact hS'_bwP) (1 + R * (4 * s₀ + 3) + 1 + remAfter)
    rw [hr2_cnt] at hg1
    have hpreL := hpre.lift (x := x) (t₂ := (4 * bitWidth P + 3) + (1 + R * (4 * s₀ + 3) + 1 + remAfter))
    have h_teq : 3 + ((4 * bitWidth P + 3) + (1 + R * (4 * s₀ + 3) + 1 + remAfter)) = t_rem := by
      dsimp only [remAfter]; omega
    rw [h_teq] at hpreL
    have hw_lt10 : ∀ r : Fin R_H, r.1 < 10 → ∀ j, wReg j ≠ r := fun r hr j =>
      Fin.ne_of_val_ne (by have := (savRegW_ge hR_le hR j).1; dsimp only [wReg]; omega)
    have hu_lt10 : ∀ r : Fin R_H, r.1 < 10 → ∀ j, uReg j ≠ r := fun r hr j =>
      Fin.ne_of_val_ne (by have := (savRegU_ge10 hR_le hR j).1; dsimp only [uReg]; omega)
    have h2bwP : 2 ^ bitWidth P ≤ 2 ^ S₀ := Nat.pow_le_pow_right (by omega : 0 < 2) hS'_bwP
    have hArm : ∀ wPc < 2 ^ bitWidth P,
        let r3 : Fin R_H → Nat := updateReg (updateReg r2 rWPc wPc) rTmp1 0
        H.HaltsIn x (1 + R * (4 * s₀ + 3) + 1 + remAfter) (oRec + 9, r3) ∧
        H.SpaceBoundedRun x S₀ (1 + R * (4 * s₀ + 3) + 1 + remAfter) (oRec + 9, r3) ∧
        (regs rVPc < P → (H.eval x (1 + R * (4 * s₀ + 3) + 1 + remAfter) (oRec + 9, r3) = true ↔
          ∃ vals : Fin R → Nat, (∀ j, vals j < 2 ^ s₀) ∧
            Reach2Pow M x s₀ k ⟨regs rUPc, fun j => regs (uReg j.1)⟩ ⟨wPc, fun j => vals j⟩ ∧
            Reach2Pow M x s₀ k ⟨wPc, fun j => vals j⟩ ⟨regs rVPc, fun j => regs (vReg j.1)⟩)) := by
      intro wPc hwPc
      let r3 : Fin R_H → Nat := updateReg (updateReg r2 rWPc wPc) rTmp1 0
      have hwPc_lt : wPc < 2 ^ S₀ := lt_of_lt_of_le hwPc h2bwP
      have hsp3 : Cfg.InSpace S₀ (oRec + 9, r3) := inSpace_update (inSpace_update hsp2 hwPc_lt) (Nat.two_pow_pos S₀)
      have hr3S : r3 rS = s₀ := by
        dsimp only [r3, r2, r1]
        rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rS, rTmp1]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rS, rWPc]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rS, rCnt]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rS, rDepth]; omega)), hrS]
      let r4 : Fin R_H → Nat := updateReg r3 rCnt s₀
      have hsp4 : Cfg.InSpace S₀ (oRec + 10, r4) :=
        inSpace_update hsp3 (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n := s₀))
          (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : s₀ ≤ S₀)))
      have s9 : H.DetRunsTo x.length S₀ 1 (oRec + 9, r3) (oRec + 10, r4) :=
        RuzzoATM.DetRunsTo.single hsp3
          (by dsimp only [r4]; rw [← hr3S]; exact H.stepNext_copy (regs := (r3 : Fin H.numRegs → Nat)) pR9)
      have hr4_cnt : r4 rCnt = s₀ := updateReg_same _ _ _
      have hg2 := guessRegsChain_spec (H := H) (regAt := wReg)
        (Fin.ne_of_val_ne (by dsimp only [rCnt, rTmp1]; omega))
        (fun a => ⟨hw_lt10 rCnt (by dsimp only [rCnt]; omega) a, hw_lt10 rTmp1 (by dsimp only [rTmp1]; omega) a⟩)
        R 0 (oRec + 10) S₀ x r4 (1 + remAfter)
        (fun a b _ ha _ hb heq => savRegW_inj hR_le hR a b
          (by simp only [Nat.zero_add] at ha; exact ha) (by simp only [Nat.zero_add] at hb; exact hb) heq)
        hbGuessRegs hsp4 (by rw [hr4_cnt]; omega)
      rw [hr4_cnt] at hg2
      have hne0 : R ≠ 0 := Nat.ne_of_gt hR
      simp only [hne0, ↓reduceIte] at hg2
      have hLeafBranch : ∀ vals : Fin R → Nat, (∀ j, vals j < 2 ^ s₀) →
          let r5 : Fin R_H → Nat := updateReg (writeVec wReg 0 R r4 vals) rTmp1 0
          H.HaltsIn x (1 + remAfter) (oRec + 10 + 7 * R, r5) ∧
          H.SpaceBoundedRun x S₀ (1 + remAfter) (oRec + 10 + 7 * R, r5) ∧
          (regs rVPc < P → (H.eval x (1 + remAfter) (oRec + 10 + 7 * R, r5) = true ↔
            Reach2Pow M x s₀ k ⟨regs rUPc, fun j => regs (uReg j.1)⟩ ⟨wPc, fun j => vals j⟩ ∧
            Reach2Pow M x s₀ k ⟨wPc, fun j => vals j⟩ ⟨regs rVPc, fun j => regs (vReg j.1)⟩)) := by
        intro vals hvals
        let r5 : Fin R_H → Nat := updateReg (writeVec wReg 0 R r4 vals) rTmp1 0
        have hsp_vals : ∀ j : Fin R, vals j < 2 ^ S₀ := fun j =>
          Nat.lt_of_lt_of_le (hvals j) (Nat.pow_le_pow_right (by omega) (by omega))
        have hsp_wv : ∀ q, Cfg.InSpace S₀ (q, r5) := fun _ r => by
          by_cases hrt : r = rTmp1
          · subst hrt; simp only [r5, updateReg_same]; exact Nat.two_pow_pos S₀
          · dsimp only [r5]; rw [updateReg_ne _ hrt]
            by_cases hrw : ∃ j < R, wReg j = r
            · rcases hrw with ⟨j, hj, rfl⟩
              have hslot := writeVec_slot (regAt := wReg) R 0 r4 vals ⟨j, hj⟩
                (fun a b _ ha _ hb heq => savRegW_inj hR_le hR a b
                  (by simp only [Nat.zero_add] at ha; exact ha) (by simp only [Nat.zero_add] at hb; exact hb) heq)
              rw [Nat.zero_add] at hslot; rw [hslot]; exact hsp_vals ⟨j, hj⟩
            · have hno : ∀ j < R, wReg (0 + j) ≠ r := fun j hj heq => hrw ⟨j, hj, by simpa using heq⟩
              rw [writeVec_other R 0 r4 vals r hno]; exact hsp4 r
        have hpres_r5_lt10 : ∀ r : Fin R_H, r.1 < 10 → r ≠ rTmp1 → r ≠ rCnt → r ≠ rWPc → r ≠ rDepth →
            r5 r = regs r := fun r hr h1 h2 h3 h4 => by
          dsimp only [r5]; rw [updateReg_ne _ h1, writeVec_other R 0 r4 vals r (fun j _ => by
            rw [Nat.zero_add]; exact hw_lt10 r hr j)]
          dsimp only [r4, r3, r2, r1]
          rw [updateReg_ne _ h2, updateReg_ne _ h1, updateReg_ne _ h3, updateReg_ne _ h2, updateReg_ne _ h4]
        have hpres_r5_u : ∀ j < R, r5 (uReg j) = regs (uReg j) := fun j _ => by
          have huge := (savRegU_ge10 hR_le hR j).1
          dsimp only [r5]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rTmp1, uReg]; omega)),
            writeVec_other R 0 r4 vals _ (fun j' _ => by rw [Nat.zero_add]; exact (savRegU_ne_W hR_le hR j j').symm)]
          dsimp only [r4, r3, r2, r1]
          rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rCnt, uReg]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rTmp1, uReg]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rWPc, uReg]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rCnt, uReg]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rDepth, uReg]; omega))]
        have hpres_r5_v : ∀ j < R, r5 (vReg j) = regs (vReg j) := fun j _ => by
          have hvge := (savRegV_ge hR_le hR j).1
          dsimp only [r5]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rTmp1, vReg]; omega)),
            writeVec_other R 0 r4 vals _ (fun j' _ => by rw [Nat.zero_add]; exact (savRegV_ne_W hR_le hR j j').symm)]
          dsimp only [r4, r3, r2, r1]
          rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rCnt, vReg]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rTmp1, vReg]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rWPc, vReg]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rCnt, vReg]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rDepth, vReg]; omega))]
        have hr5_w : ∀ j : Fin R, r5 (wReg j.1) = vals j := fun j => by
          dsimp only [r5]; rw [updateReg_ne _ (hw_lt10 rTmp1 (by dsimp only [rTmp1]; omega) j.1)]
          simpa using writeVec_slot (regAt := wReg) R 0 r4 vals j
            (fun a b _ ha _ hb heq => savRegW_inj hR_le hR a b
              (by simp only [Nat.zero_add] at ha; exact ha) (by simp only [Nat.zero_add] at hb; exact hb) heq)
        have hr5_wpc : r5 rWPc = wPc := by
          dsimp only [r5]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rWPc, rTmp1]; omega)),
            writeVec_other R 0 r4 vals _ (fun j _ => by
              rw [Nat.zero_add]; exact hw_lt10 rWPc (by dsimp [rWPc]; omega) j)]
          dsimp only [r4, r3]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rWPc, rCnt]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp only [rWPc, rTmp1]; omega)), updateReg_same]
        have hr5_S : r5 rS = s₀ := by
          rw [hpres_r5_lt10 rS (by dsimp [rS]; omega) (by simp [rS, rTmp1]) (by simp [rS, rCnt])
            (by simp [rS, rWPc]) (by simp [rS, rDepth]), hrS]
        have hr5_D : r5 rDepth = k := by
          dsimp only [r5]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rDepth, rTmp1]; omega)),
            writeVec_other R 0 r4 vals _ (fun j _ => by
              rw [Nat.zero_add]; exact hw_lt10 rDepth (by dsimp [rDepth]; omega) j)]
          dsimp only [r4, r3, r2, r1]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rDepth, rCnt]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rDepth, rTmp1]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rDepth, rWPc]; omega)),
            updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rDepth, rCnt]; omega)), updateReg_same]
        have hr5_U : r5 rUPc = regs rUPc := hpres_r5_lt10 rUPc (by dsimp [rUPc]; omega)
          (by simp [rUPc, rTmp1]) (by simp [rUPc, rCnt]) (by simp [rUPc, rWPc]) (by simp [rUPc, rDepth])
        have hr5_V : r5 rVPc = regs rVPc := hpres_r5_lt10 rVPc (by dsimp [rVPc]; omega)
          (by simp [rVPc, rTmp1]) (by simp [rVPc, rCnt]) (by simp [rVPc, rWPc]) (by simp [rVPc, rDepth])
        let rL0 : Fin R_H → Nat := updateReg r5 rVPc wPc
        have sL0 : H.DetRunsTo x.length S₀ 1 (oLeft, r5) (oLeft + 1, rL0) := RuzzoATM.DetRunsTo.single (hsp_wv oLeft)
          (by dsimp only [rL0]; rw [← hr5_wpc]; exact H.stepNext_copy (regs := (r5 : Fin H.numRegs → Nat)) pL0)
        have hspL0 : Cfg.InSpace S₀ (oLeft + 1, rL0) :=
          inSpace_update (hsp_wv (oLeft + 1)) (hr5_wpc ▸ hsp_wv oLeft rWPc)
        obtain ⟨(rL1 : Fin R_H → Nat), hrL1_v, hrL1_O, hspL1, sL1⟩ := copyChain_spec (H := H)
          (srcAt := wReg) (dstAt := vReg) (fun a b => (savRegV_ne_W hR_le hR b a).symm)
          R 0 (oLeft + 1) x.length S₀ rL0 (fun a b _ ha _ hb heq => savRegV_inj hR_le hR a b
            (by simp only [Nat.zero_add] at ha; exact ha) (by simp only [Nat.zero_add] at hb; exact hb) heq)
          hbL hspL0
        let sL2 := RuzzoATM.DetRunsTo.single hspL1 (H.stepNext_goto (n := x.length) (regs := rL1) pLEnd)
        have hrem_ih : (k + 1) * T_step + (2 * P + 16 * bitWidth P + 30) ≤ remAfter - (1 + R + 1) := by
          have hm : (k + 1 + 1) * T_step = T_step + (k + 1) * T_step := by dsimp only [T_step]; ring
          have hR_mul : R * (4 * s₀ + 3) + R = R * (4 * s₀ + 4) := by ring
          dsimp only [remAfter]; rw [hm] at ht; dsimp only [T_step, R, P] at *; omega
        have hv_lt10 : ∀ r : Fin R_H, r.1 < 10 → ∀ j, vReg j ≠ r := fun r hr j =>
          Fin.ne_of_val_ne (by have := (savRegV_ge hR_le hR j).1; dsimp only [vReg]; omega)
        have hL_lt10 : ∀ (r : Fin R_H) (hr : r.1 < 10), rL1 r = rL0 r := fun r hr =>
          hrL1_O r (fun j _ => by rw [Nat.zero_add]; exact hv_lt10 r hr j)
        have hL_S : rL1 rS = s₀ := by
          rw [hL_lt10 rS (by dsimp [rS]; omega)]; dsimp [rL0]; rw [updateReg_ne _ (by simp [rS, rVPc]), hr5_S]
        have hL_D : rL1 rDepth = k := by
          rw [hL_lt10 rDepth (by dsimp [rDepth]; omega)]; dsimp [rL0]
          rw [updateReg_ne _ (by simp [rDepth, rVPc]), hr5_D]
        have hL_U : rL1 rUPc = regs rUPc := by
          rw [hL_lt10 rUPc (by dsimp [rUPc]; omega)]; dsimp [rL0]; rw [updateReg_ne _ (by simp [rUPc, rVPc]), hr5_U]
        have hL_V : rL1 rVPc = wPc := by rw [hL_lt10 rVPc (by dsimp [rVPc]; omega)]; dsimp [rL0]; rw [updateReg_same]
        have hL_uReg : ∀ j < R, rL1 (uReg j) = regs (uReg j) := fun j hj => by
          have huge := (savRegU_ge10 hR_le hR j).1
          rw [hrL1_O (uReg j) (fun j' _ => by rw [Nat.zero_add]; exact (savRegU_ne_V hR_le hR j j').symm)]
          dsimp only [rL0]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rVPc, uReg]; omega)), hpres_r5_u j hj]
        have hL_vReg : ∀ j : Fin R, rL1 (vReg j.1) = vals j := fun j => by
          rw [show j.1 = 0 + j.1 by omega, hrL1_v j.1 j.2]; dsimp only [rL0]
          rw [updateReg_ne _ (hw_lt10 rVPc (by dsimp [rVPc]; omega) (0 + j.1)), Nat.zero_add, hr5_w j]
        have hL_u_eq : (⟨rL1 rUPc, fun j => rL1 (uReg j.1)⟩ : Cfg R) = ⟨regs rUPc, fun j => regs (uReg j.1)⟩ :=
          Prod.ext hL_U (funext fun j => hL_uReg j.1 j.2)
        have hL_v_eq : (⟨rL1 rVPc, fun j => rL1 (vReg j.1)⟩ : Cfg R) = ⟨wPc, fun j => vals j⟩ :=
          Prod.ext hL_V (funext fun j => hL_vReg j)
        have hL_sp_u : Cfg.InSpace s₀ ⟨rL1 rUPc, fun j : Fin R => rL1 (uReg j.1)⟩ := by rw [hL_u_eq]; exact hu_sp
        have hL_sp_v : Cfg.InSpace s₀ ⟨rL1 rVPc, fun j : Fin R => rL1 (vReg j.1)⟩ := by rw [hL_v_eq]; exact hvals
        obtain ⟨hhL, hsbL, hevL⟩ := ih (remAfter - (1 + R + 1)) rL1 hL_S hL_D (hL_U ▸ huPc) (hL_V ▸ hwPc)
          hL_sp_u hL_sp_v hrem_ih (inSpace_pc hspL1)
        let rR0 : Fin R_H → Nat := updateReg r5 rUPc wPc
        have sR0 : H.DetRunsTo x.length S₀ 1 (oRight, r5) (oRight + 1, rR0) := RuzzoATM.DetRunsTo.single (hsp_wv oRight)
          (by dsimp only [rR0]; rw [← hr5_wpc]; exact H.stepNext_copy (regs := (r5 : Fin H.numRegs → Nat)) pR0')
        have hspR0 : Cfg.InSpace S₀ (oRight + 1, rR0) :=
          inSpace_update (hsp_wv (oRight + 1)) (hr5_wpc ▸ hsp_wv oRight rWPc)
        obtain ⟨(rR1 : Fin R_H → Nat), hrR1_u, hrR1_O, hspR1, sR1⟩ := copyChain_spec (H := H)
          (srcAt := wReg) (dstAt := uReg) (fun a b => (savRegU_ne_W hR_le hR b a).symm)
          R 0 (oRight + 1) x.length S₀ rR0 (fun a b _ ha _ hb heq => savRegU_inj hR_le hR a b
            (by simp only [Nat.zero_add] at ha; exact ha) (by simp only [Nat.zero_add] at hb; exact hb) heq)
          hbR hspR0
        let sR2 := RuzzoATM.DetRunsTo.single hspR1 (H.stepNext_goto (n := x.length) (regs := rR1) pREnd)
        have hR_lt10 : ∀ (r : Fin R_H) (hr : r.1 < 10), rR1 r = rR0 r := fun r hr =>
          hrR1_O r (fun j _ => by rw [Nat.zero_add]; exact hu_lt10 r hr j)
        have hR_S : rR1 rS = s₀ := by
          rw [hR_lt10 rS (by dsimp [rS]; omega)]; dsimp [rR0]; rw [updateReg_ne _ (by simp [rS, rUPc]), hr5_S]
        have hR_D : rR1 rDepth = k := by
          rw [hR_lt10 rDepth (by dsimp [rDepth]; omega)]; dsimp [rR0]
          rw [updateReg_ne _ (by simp [rDepth, rUPc]), hr5_D]
        have hR_U : rR1 rUPc = wPc := by rw [hR_lt10 rUPc (by dsimp [rUPc]; omega)]; dsimp [rR0]; rw [updateReg_same]
        have hR_V : rR1 rVPc = regs rVPc := by
          rw [hR_lt10 rVPc (by dsimp [rVPc]; omega)]; dsimp [rR0]; rw [updateReg_ne _ (by simp [rVPc, rUPc]), hr5_V]
        have hR_uReg : ∀ j : Fin R, rR1 (uReg j.1) = vals j := fun j => by
          rw [show j.1 = 0 + j.1 by omega, hrR1_u j.1 j.2]; dsimp only [rR0]
          rw [updateReg_ne _ (hw_lt10 rUPc (by dsimp [rUPc]; omega) (0 + j.1)), Nat.zero_add, hr5_w j]
        have hR_vReg : ∀ j < R, rR1 (vReg j) = regs (vReg j) := fun j hj => by
          have hvge := (savRegV_ge hR_le hR j).1
          rw [hrR1_O (vReg j) (fun j' _ => by rw [Nat.zero_add]; exact savRegU_ne_V hR_le hR j' j)]
          dsimp only [rR0]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rUPc, vReg]; omega)), hpres_r5_v j hj]
        have hR_u_eq : (⟨rR1 rUPc, fun j => rR1 (uReg j.1)⟩ : Cfg R) = ⟨wPc, fun j => vals j⟩ :=
          Prod.ext hR_U (funext fun j => hR_uReg j)
        have hR_v_eq : (⟨rR1 rVPc, fun j => rR1 (vReg j.1)⟩ : Cfg R) = ⟨regs rVPc, fun j => regs (vReg j.1)⟩ :=
          Prod.ext hR_V (funext fun j => hR_vReg j.1 j.2)
        have hR_sp_u : Cfg.InSpace s₀ ⟨rR1 rUPc, fun j : Fin R => rR1 (uReg j.1)⟩ := by rw [hR_u_eq]; exact hvals
        have hR_sp_v : Cfg.InSpace s₀ ⟨rR1 rVPc, fun j : Fin R => rR1 (vReg j.1)⟩ := by rw [hR_v_eq]; exact hv_sp
        obtain ⟨hhR, hsbR, hevR⟩ := ih (remAfter - (1 + R + 1)) rR1 hR_S hR_D (hR_U ▸ hwPc) (hR_V ▸ hvPc)
          hR_sp_u hR_sp_v hrem_ih (inSpace_pc hspR1)
        have hlL := ((sL0.trans sL1).trans sL2).lift (x := x) (t₂ := remAfter - (1 + R + 1))
        have hlR := ((sR0.trans sR1).trans sR2).lift (x := x) (t₂ := remAfter - (1 + R + 1))
        rw [show 1 + R + 1 + (remAfter - (1 + R + 1)) = remAfter by
          have hm : (k + 1 + 1) * T_step = T_step + (k + 1) * T_step := by dsimp only [T_step]; ring
          have hR_mul : R * (4 * s₀ + 3) + R = R * (4 * s₀ + 4) := by ring
          dsimp only [remAfter]; rw [hm] at ht; dsimp only [T_step, R, P] at *; omega] at hlL hlR
        have hu_step := sav_univ_step pU (hsp_wv (oRec + 10 + 7 * R)) (t := remAfter) (x := x)
        dsimp only [H] at hu_step hlL hlR ⊢
        rw [show 1 + remAfter = remAfter + 1 by omega]
        erw [hu_step.1, hu_step.2.1, hu_step.2.2, hlL.1, hlR.1, hlL.2.1, hlR.2.1, hlL.2.2, hlR.2.2]
        refine ⟨⟨hhL, hhR⟩, ⟨hsbL, hsbR⟩, fun hvp => ?_⟩
        rw [Bool.and_eq_true]
        constructor
        · rintro ⟨hL, hR_b⟩
          have hevR' := hevR (hR_V.symm ▸ hvp)
          rw [hR_u_eq, hR_v_eq] at hevR'
          have hr2 : Reach2Pow M x s₀ k ⟨wPc, fun j => vals j⟩ ⟨regs rVPc, fun j => regs (vReg j.1)⟩ :=
            hevR'.mp hR_b
          have hw_lt : wPc < P := reach2Pow_right_lt hr2 hvp
          have hevL' := hevL (hL_V.symm ▸ hw_lt)
          rw [hL_u_eq, hL_v_eq] at hevL'
          exact ⟨hevL'.mp hL, hr2⟩
        · rintro ⟨hr1, hr2⟩
          have hw_lt : wPc < P := reach2Pow_right_lt hr2 hvp
          have hevL' := hevL (hL_V.symm ▸ hw_lt)
          rw [hL_u_eq, hL_v_eq] at hevL'
          have hevR' := hevR (hR_V.symm ▸ hvp)
          rw [hR_u_eq, hR_v_eq] at hevR'
          exact ⟨hevL'.mpr hr1, hevR'.mpr hr2⟩
      have hs9 := s9.lift (x := x) (t₂ := R * (4 * s₀ + 3) + (1 + remAfter))
      rw [show 1 + (R * (4 * s₀ + 3) + (1 + remAfter)) = 1 + R * (4 * s₀ + 3) + 1 + remAfter by omega] at hs9
      have hA1 := hs9.1.trans hg2.1
      have hA2 := hs9.2.1.trans hg2.2.1
      have hA3 := (congrArg (· = true) hs9.2.2).to_iff.trans hg2.2.2
      exact ⟨hA1.mpr fun vals hv => (hLeafBranch vals hv).1,
        hA2.mpr fun vals hv => (hLeafBranch vals hv).2.1,
        fun hvp => by
          rw [hA3]; constructor
          · rintro ⟨vals, hv, hev_b⟩; exact ⟨vals, hv, ((hLeafBranch vals hv).2.2 hvp).mp hev_b⟩
          · rintro ⟨vals, hv, h12⟩; exact ⟨vals, hv, ((hLeafBranch vals hv).2.2 hvp).mpr h12⟩⟩
    have hP1 := hpreL.1.trans hg1.1
    have hP2 := hpreL.2.1.trans hg1.2.1
    have hP3 := (congrArg (· = true) hpreL.2.2).to_iff.trans hg1.2.2
    refine ⟨hP1.mpr fun wPc hw => (hArm wPc hw).1, hP2.mpr fun wPc hw => (hArm wPc hw).2.1, fun hvp => ?_⟩
    rw [hP3]; constructor
    · rintro ⟨wPc, hwPc, hev_a⟩
      obtain ⟨vals, hvals, h1, h2⟩ := ((hArm wPc hwPc).2.2 hvp).mp hev_a
      exact ⟨⟨wPc, fun j => vals j⟩, hvals, h1, h2⟩
    · rintro ⟨w, hw_sp, h1, h2⟩
      have hw_lt : w.1 < 2 ^ bitWidth P := lt_trans (reach2Pow_right_lt h2 hvp) (lt_two_pow_bitWidth P)
      exact ⟨w.1, hw_lt, ((hArm w.1 hw_lt).2.2 hvp).mpr ⟨w.2, hw_sp, h1, h2⟩⟩

/-- Main correctness & resource bound theorem for `savitchATM`. -/
private theorem savitchATM_decidesIn {S f T_sub S_sub : Nat → Nat} {L : Word → Bool}
    {M : RuzzoATM} (hR : 0 < M.numRegs) (hnd : M.IsNondet)
    {cT_M dT_M cS_M dS_M : Nat}
    (hdec : M.DecidesIn (fun n => 2 ^ (cT_M * S n + dT_M)) (fun n => cS_M * S n + dS_M) L)
    (sub : BoundSubroutine T_sub S_sub f)
    (hf_lo : ∀ n, S n ≤ f n) :
    let H := savitchATM M hR cS_M dS_M cT_M dT_M sub
    let C_M := bitWidth M.prog.length + bitWidth (savMaxTarget M) + M.constBound +
      bitWidth cT_M + bitWidth dT_M + bitWidth cS_M + bitWidth dS_M + 12
    let S' (n : Nat) := max (sub.cS * S_sub n + sub.dS) ((cS_M + 1) * f n + dS_M + bitWidth n + C_M)
    let T_sav (n : Nat) :=
      sub.cT * T_sub n + sub.dT +
      (cS_M + cT_M) * (3 * f n + 2) +
      (cT_M * f n + dT_M + 2) *
        (4 * bitWidth M.prog.length + (M.numRegs + 2) * (16 * S' n + 20) + 20) +
      2 * M.prog.length + 16 * bitWidth M.prog.length + 30
    H.DecidesIn T_sav S' L := by
  intro H C_M S' T_sav x
  let R := M.numRegs; let P := M.prog.length; let R_H := 10 + 3 * R + sub.numRegs
  have hR_le : 10 + 3 * R ≤ R_H := by omega
  let rS : Fin R_H := ⟨0, by omega⟩; let rDepth : Fin R_H := ⟨1, by omega⟩
  let rUPc : Fin R_H := ⟨2, by omega⟩; let rVPc : Fin R_H := ⟨3, by omega⟩
  let rTmp1 : Fin R_H := ⟨5, by omega⟩; let rCnt : Fin R_H := ⟨8, by omega⟩
  let uReg := savRegU R R_H hR_le hR; let vReg := savRegV R R_H hR_le hR
  let subReg : Fin sub.numRegs → Fin R_H := fun r => ⟨10 + 3 * R + r.1, by omega⟩
  let rSub0 : Fin R_H := subReg ⟨0, sub.numRegs_pos⟩
  let oSetup := sub.prog.length
  let oS2 := oSetup + 1 + 4 * cS_M; let oD2 := oS2 + 1 + 4 * cT_M; let oZ := oD2 + 1 + R
  let oVerifyV := oSetup + 13 + 4 * cS_M + 4 * cT_M + 8 * R
  let oReachLoop := oVerifyV + 2 * P + 2; let oRec := oReachLoop + 1
  let oLeft := oRec + 11 + 7 * R; let oRight := oLeft + R + 2; let oBase := oRight + R + 2
  let oBaseStep := oBase + 10 * R + 11; let oCmpWV := oBaseStep + R + 2 * P + 2
  let oReject := oCmpWV + 10 * R + 11; let oLeafTab := oReject + 1; let oStepTab := oLeafTab + 2 * P
  let B := mkSavBlocks M hR cS_M dS_M cT_M dT_M sub
  have hbH : HasBlock H 0
      (B.bSub ++ (B.bSetup ++ (B.bVerifyV ++ (B.bReachHead ++ (B.bRec ++
        (B.bLeft ++ (B.bRight ++ (B.bBase ++ (B.bBaseStep ++
          (B.bCmpWV ++ (B.bReject ++ (B.bLeafTab ++ B.bStepTab)))))))))))) :=
    hasBlock_self (savitchATM M hR cS_M dS_M cT_M dT_M sub)
  have hbSub : HasBlock H 0 B.bSub := sav_append_left hbH
  have hbT1 := sav_append_right hbH (off' := oSetup) (by rw [sav_bSub_length]; dsimp only [oSetup]; ring)
  have hbSetup : HasBlock H oSetup B.bSetup := sav_append_left hbT1
  have hbT2 := sav_append_right hbT1 (off' := oVerifyV) (by rw [sav_bSetup_length]; dsimp only [oSetup, oVerifyV]; ring)
  have hbVerifyV : HasBlock H oVerifyV B.bVerifyV := sav_append_left hbT2
  have hbT3 := sav_append_right hbT2 (off' := oReachLoop)
    (by rw [sav_bVerifyV_length]; dsimp [oReachLoop, oVerifyV, P]; omega)
  have hbReachHead : HasBlock H oReachLoop B.bReachHead := sav_append_left hbT3
  have hbT4 := sav_append_right hbT3 (off' := oRec) (by rw [sav_bReachHead_length])
  have hbRec : HasBlock H oRec B.bRec := sav_append_left hbT4
  have hbT5 := sav_append_right hbT4 (off' := oLeft) (by rw [sav_bRec_length]; dsimp [oLeft, oRec, R]; omega)
  have hbLeft : HasBlock H oLeft B.bLeft := sav_append_left hbT5
  have hbT6 := sav_append_right hbT5 (off' := oRight) (by rw [sav_bLeft_length]; dsimp [oRight, oLeft, R]; omega)
  have hbRight : HasBlock H oRight B.bRight := sav_append_left hbT6
  have hbT7 := sav_append_right hbT6 (off' := oBase) (by rw [sav_bRight_length]; dsimp [oBase, oRight, R]; omega)
  have hbBase : HasBlock H oBase B.bBase := sav_append_left hbT7
  have hbT8 := sav_append_right hbT7 (off' := oBaseStep) (by rw [sav_bBase_length]; dsimp [oBaseStep, oBase, R]; omega)
  have hbBaseStep : HasBlock H oBaseStep B.bBaseStep := sav_append_left hbT8
  have hbT9 := sav_append_right hbT8 (off' := oCmpWV)
    (by rw [sav_bBaseStep_length]; dsimp [oCmpWV, oBaseStep, R, P]; omega)
  have hbCmpWV : HasBlock H oCmpWV B.bCmpWV := sav_append_left hbT9
  have hbT10 := sav_append_right hbT9 (off' := oReject) (by rw [sav_bCmpWV_length]; dsimp [oReject, oCmpWV, R]; omega)
  have hbReject : HasBlock H oReject B.bReject := sav_append_left hbT10
  have hbT11 := sav_append_right hbT10 (off' := oLeafTab) (by rw [sav_bReject_length])
  have hbLeafTab : HasBlock H oLeafTab B.bLeafTab := sav_append_left hbT11
  have hbStepTab : HasBlock H oStepTab B.bStepTab :=
    sav_append_right hbT11 (off' := oStepTab) (by rw [sav_bLeafTab_length])
  let n := x.length; let s₀ := cS_M * f n + dS_M; let k₀ := cT_M * f n + dT_M; let S₀ := S' n
  have hmul_S : (cS_M + 1) * f n = cS_M * f n + f n := by ring
  have hS_right : cS_M * f n + f n + dS_M + bitWidth n + C_M ≤ S₀ := by
    have h := le_max_right (sub.cS * S_sub n + sub.dS) ((cS_M + 1) * f n + dS_M + bitWidth n + C_M)
    dsimp only [S₀, S'] at *; rw [← hmul_S]; exact h
  have hS'_sub : sub.cS * S_sub n + sub.dS ≤ S₀ := le_max_left _ _
  have hS'_s0 : s₀ + 1 ≤ S₀ := by dsimp [s₀, C_M] at *; omega
  have hS'_pos : 1 ≤ S₀ := le_trans (by omega) hS'_s0
  have hS'_bwP : bitWidth P ≤ S₀ := by dsimp [C_M, P] at *; omega
  have hS'_bwT : bitWidth (savMaxTarget M) ≤ S₀ := by dsimp [C_M] at *; omega
  have hS'_cB : M.constBound ≤ S₀ := by dsimp [C_M] at *; omega
  have hS'_bwN : bitWidth n ≤ S₀ := by dsimp [C_M] at *; omega
  have hk0_lt : k₀ < 2 ^ S₀ := by
    have hc1 : cT_M * f n < 2 ^ (bitWidth cT_M + f n + 2) := Nat.lt_of_lt_of_le (by
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt (lt_two_pow_bitWidth cT_M)
        (Nat.lt_two_pow_self (n := f n))) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))
    have hc2 : dT_M < 2 ^ (bitWidth dT_M) := lt_two_pow_bitWidth dT_M
    have hpow1 : cT_M * f n < 2 ^ (S₀ - 1) :=
      Nat.lt_of_lt_of_le hc1 (Nat.pow_le_pow_right (by omega : 0 < 2) (by dsimp [C_M] at *; omega))
    have hpow2 : dT_M < 2 ^ (S₀ - 1) :=
      Nat.lt_of_lt_of_le hc2 (Nat.pow_le_pow_right (by omega : 0 < 2) (by dsimp [C_M] at *; omega))
    rw [show S₀ = (S₀ - 1) + 1 by omega, Nat.pow_succ, Nat.mul_two]; dsimp [k₀]; omega
  have hs0_lt := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n := s₀))
    (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : s₀ ≤ S₀))
  have hdS_lt : dS_M < 2 ^ S₀ := Nat.lt_of_le_of_lt (by omega : dS_M ≤ s₀) hs0_lt
  have hdT_lt : dT_M < 2 ^ S₀ := Nat.lt_of_le_of_lt (by omega : dT_M ≤ k₀) hk0_lt
  have h2bwP : 2 ^ bitWidth P ≤ 2 ^ S₀ := Nat.pow_le_pow_right (by omega : 0 < 2) hS'_bwP
  have hbwP_lt := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n := bitWidth P))
    (Nat.pow_le_pow_right (by omega : 0 < 2) hS'_bwP)
  have hsub_inj : Function.Injective subReg := fun a b h => by
    simp only [subReg, Fin.ext_iff] at h; exact Fin.ext (by omega)
  have hinit_sp : Cfg.InSpace S₀ (0, (initWordCfg R_H).2) := fun _ => Nat.two_pow_pos S₀
  obtain ⟨tSub, (rSub : Fin R_H → Nat), htSub, hrSub0, hrSubO, hspSub, sSub⟩ := sub.embed
    (H := H) (off := 0) (qExit := oSetup) (n := n) (S' := S₀) hsub_inj hbSub (initWordCfg R_H).2 hS'_sub hinit_sp
  have hbSetup' : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub) oSetup
      ([.setConst rS dS_M (oSetup + 1)] ++ addMultChain rS rSub0 rTmp1 cS_M (oSetup + 1) ++
        [.setConst rDepth dT_M (oS2 + 1)] ++ addMultChain rDepth rSub0 rTmp1 cT_M (oS2 + 1) ++
        [.setConst rUPc 0 (oD2 + 1)] ++ zeroRegsChain uReg 0 R (oD2 + 1) ++
        [.setConst rCnt (bitWidth P) (oZ + 1)] ++ guessBitsBlock rVPc rCnt rTmp1 (oZ + 1) (oZ + 8) ++
        [.copy rCnt rS (oZ + 9)] ++ guessRegsChain vReg rCnt rTmp1 0 R (oZ + 9) ++
        [.branchUniv oVerifyV oReachLoop]) :=
    sav_hasBlock_rw (off' := oSetup) hbSetup rfl (by
      dsimp only [B, mkSavBlocks, R, P, R_H, rS, rDepth, rUPc, rVPc, rTmp1, rCnt, uReg, vReg, rSub0, subReg,
        oSetup, oS2, oD2, oZ, oVerifyV, oReachLoop]
      simp only [Nat.add_assoc]; all_goals rfl)
  have hbS8 := sav_append_left hbSetup'; have hbS7 := sav_append_left hbS8; have hbS6 := sav_append_left hbS7
  have hbS5 := sav_append_left hbS6; have hbS4 := sav_append_left hbS5; have hbS3 := sav_append_left hbS4
  have hbS2 := sav_append_left hbS3; have hbS1 := sav_append_left hbS2; have hbS0 := sav_append_left hbS1
  have pS0 : H.prog[oSetup]? = some (.setConst rS dS_M (oSetup + 1)) := by
    dsimp only [H]; exact sav_get? (sav_append_left hbS0) (i := 0) (by simp) rfl rfl
  have hbMC1 : HasBlock H (oSetup + 1) (addMultChain rS rSub0 rTmp1 cS_M (oSetup + 1)) :=
    sav_append_right (off' := oSetup + 1) hbS0 (by simp)
  have pD0 : H.prog[oS2]? = some (.setConst rDepth dT_M (oS2 + 1)) := by
    have h := sav_append_right (off' := oS2) hbS1 (by simp [addMultChain_length]; dsimp [oS2, oSetup]; try omega)
    dsimp only [H]; exact sav_get? h (i := 0) (by simp) rfl rfl
  have hbMC2 : HasBlock H (oS2 + 1) (addMultChain rDepth rSub0 rTmp1 cT_M (oS2 + 1)) :=
    sav_append_right (off' := oS2 + 1) hbS2 (by simp [addMultChain_length]; dsimp [oS2, oSetup]; try omega)
  have pU0 : H.prog[oD2]? = some (.setConst rUPc 0 (oD2 + 1)) := by
    have h := sav_append_right (off' := oD2) hbS3 (by simp [addMultChain_length]; dsimp [oD2, oS2, oSetup]; try omega)
    dsimp only [H]; exact sav_get? h (i := 0) (by simp) rfl rfl
  have hbZ : HasBlock H (oD2 + 1) (zeroRegsChain uReg 0 R (oD2 + 1)) :=
    sav_append_right (off' := oD2 + 1) hbS4 (by simp [addMultChain_length]; dsimp [oD2, oS2, oSetup]; try omega)
  have pV0 : H.prog[oZ]? = some (.setConst rCnt (bitWidth P) (oZ + 1)) := by
    have h := sav_append_right (off' := oZ) hbS5
      (by simp [addMultChain_length, zeroRegsChain_length]; dsimp [oZ, oD2, oS2, oSetup]; try omega)
    dsimp only [H]; exact sav_get? h (i := 0) (by simp) rfl rfl
  have hbGV1 : HasBlock H (oZ + 1) (guessBitsBlock rVPc rCnt rTmp1 (oZ + 1) (oZ + 8)) :=
    sav_append_right (off' := oZ + 1) hbS6
      (by simp [addMultChain_length, zeroRegsChain_length]; dsimp [oZ, oD2, oS2, oSetup]; try omega)
  have pV8 : H.prog[oZ + 8]? = some (.copy rCnt rS (oZ + 9)) := by
    have h := sav_append_right (off' := oZ + 8) hbS7
      (by simp [addMultChain_length, zeroRegsChain_length, guessBitsBlock]; dsimp [oZ, oD2, oS2, oSetup]; try omega)
    dsimp only [H]; exact sav_get? h (i := 0) (by simp) rfl rfl
  have hbGV2 : HasBlock H (oZ + 9) (guessRegsChain vReg rCnt rTmp1 0 R (oZ + 9)) :=
    sav_append_right (off' := oZ + 9) hbS8
      (by simp [addMultChain_length, zeroRegsChain_length, guessBitsBlock]; dsimp [oZ, oD2, oS2, oSetup]; try omega)
  have pVU : H.prog[oZ + 9 + 7 * R]? = some (.branchUniv oVerifyV oReachLoop) := by
    have h := sav_append_right (off' := oZ + 9 + 7 * R) hbSetup'
      (by simp [addMultChain_length, zeroRegsChain_length, guessBitsBlock, guessRegsChain_length]
          dsimp [oZ, oD2, oS2, oSetup]; try omega)
    dsimp only [H]; exact sav_get? h (i := 0) (by simp) rfl rfl
  let rS1 : Fin R_H → Nat := updateReg rSub rS dS_M
  have sS0 : H.DetRunsTo n S₀ 1 (oSetup, rSub) (oSetup + 1, rS1) :=
    RuzzoATM.DetRunsTo.single hspSub (H.stepNext_setConst pS0)
  have hrS1_0 : rS1 rSub0 = f n := by
    dsimp [rS1]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rS, rSub0, subReg]; omega)), hrSub0]
  have hrS1_s : rS1 rS = dS_M := updateReg_same _ _ _
  obtain ⟨u1, hu1, sMC1⟩ := addMultChain_spec (H := H) (Fin.ne_of_val_ne (by dsimp [rS, rTmp1]; omega))
    (Fin.ne_of_val_ne (by dsimp [rS, rSub0, subReg]; omega))
    (Fin.ne_of_val_ne (by dsimp [rSub0, subReg, rTmp1]; omega)) cS_M (oSetup + 1) n S₀ rS1 hbMC1
    (inSpace_update hspSub hdS_lt) (by rw [hrS1_s, hrS1_0, Nat.add_comm]; exact hs0_lt)
  rw [hrS1_0, hrS1_s, show dS_M + cS_M * f n = s₀ by ring] at sMC1
  let rS2 : Fin R_H → Nat := updateReg (updateReg rS1 rTmp1 u1) rS s₀
  have hspS2 : Cfg.InSpace S₀ (oS2, rS2) := by
    rw [show oS2 = oSetup + 1 + 4 * cS_M by rfl]
    exact inSpace_update (inSpace_update (inSpace_update hspSub hdS_lt) hu1) hs0_lt
  let rD1 : Fin R_H → Nat := updateReg rS2 rDepth dT_M
  have sD0 : H.DetRunsTo n S₀ 1 (oS2, rS2) (oS2 + 1, rD1) := RuzzoATM.DetRunsTo.single hspS2 (H.stepNext_setConst pD0)
  have hrD1_0 : rD1 rSub0 = f n := by
    dsimp [rD1, rS2]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rDepth, rSub0, subReg]; omega)),
      updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rS, rSub0, subReg]; omega)),
      updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rTmp1, rSub0, subReg]; omega)), hrS1_0]
  have hrD1_d : rD1 rDepth = dT_M := updateReg_same _ _ _
  obtain ⟨u2, hu2, sMC2⟩ := addMultChain_spec (H := H) (Fin.ne_of_val_ne (by dsimp [rDepth, rTmp1]; omega))
    (Fin.ne_of_val_ne (by dsimp [rDepth, rSub0, subReg]; omega))
    (Fin.ne_of_val_ne (by dsimp [rSub0, subReg, rTmp1]; omega)) cT_M (oS2 + 1) n S₀ rD1 hbMC2
    (inSpace_update hspS2 hdT_lt) (by rw [hrD1_d, hrD1_0, Nat.add_comm]; exact hk0_lt)
  rw [hrD1_0, hrD1_d, show dT_M + cT_M * f n = k₀ by ring] at sMC2
  let rD2 : Fin R_H → Nat := updateReg (updateReg rD1 rTmp1 u2) rDepth k₀
  have hspD2 : Cfg.InSpace S₀ (oD2, rD2) := by
    rw [show oD2 = oS2 + 1 + 4 * cT_M by rfl]
    exact inSpace_update (inSpace_update (inSpace_update hspS2 hdT_lt) hu2) hk0_lt
  let rU1 : Fin R_H → Nat := updateReg rD2 rUPc 0
  have sU0 : H.DetRunsTo n S₀ 1 (oD2, rD2) (oD2 + 1, rU1) := RuzzoATM.DetRunsTo.single hspD2 (H.stepNext_setConst pU0)
  have hspU1 : Cfg.InSpace S₀ (oD2 + 1, rU1) := inSpace_update hspD2 (Nat.two_pow_pos S₀)
  obtain ⟨(rZ : Fin R_H → Nat), hrZ_u, hrZ_O, hspZ, sZ⟩ := zeroRegsChain_spec
    (H := H) (regAt := uReg) R 0 (oD2 + 1) n S₀ rU1 hbZ hspU1
    (fun a b ha hb heq => savRegU_inj hR_le hR a b (by omega) (by omega) heq)
  rw [show oD2 + 1 + R = oZ by rfl] at hspZ sZ
  let rV1 : Fin R_H → Nat := updateReg rZ rCnt (bitWidth P)
  have sV0 : H.DetRunsTo n S₀ 1 (oZ, rZ) (oZ + 1, rV1) := RuzzoATM.DetRunsTo.single hspZ (H.stepNext_setConst pV0)
  have hspV1 : Cfg.InSpace S₀ (oZ + 1, rV1) := inSpace_update hspZ hbwP_lt
  have hSetupDet : H.DetRunsTo n S₀ (tSub + (cS_M + cT_M) * (3 * f n + 2) + R + 4)
      (0, (initWordCfg R_H).2) (oZ + 1, rV1) := by
    have hpre := (((((((sSub.trans sS0).trans sMC1).trans sD0).trans sMC2).trans sU0).trans sZ).trans sV0)
    rwa [show tSub + 1 + cS_M * (3 * f n + 2) + 1 + cT_M * (3 * f n + 2) + 1 + R + 1 =
      tSub + (cS_M + cT_M) * (3 * f n + 2) + R + 4 by ring] at hpre
  have hu_lt10 : ∀ r : Fin R_H, r.1 < 10 → ∀ j, uReg j ≠ r := fun r hr j =>
    Fin.ne_of_val_ne (by have := (savRegU_ge10 hR_le hR j).1; dsimp [uReg]; omega)
  have hv_lt10 : ∀ r : Fin R_H, r.1 < 10 → ∀ j, vReg j ≠ r := fun r hr j =>
    Fin.ne_of_val_ne (by have := (savRegV_ge hR_le hR j).1; dsimp [vReg]; omega)
  have hrV1_lt : ∀ (r : Fin R_H) (hr : r.1 < 10), rZ r = rU1 r := fun r hr =>
    hrZ_O r (fun j _ => by rw [Nat.zero_add]; exact (hu_lt10 r hr j).symm)
  have hrV1_S : rV1 rS = s₀ := by
    dsimp [rV1]; rw [updateReg_ne _ (by simp [rS, rCnt]), hrV1_lt rS (by dsimp [rS]; omega)]
    dsimp [rU1, rD2, rD1, rS2]; rw [updateReg_ne _ (by simp [rS, rUPc]),
      updateReg_ne _ (by simp [rS, rDepth]), updateReg_ne _ (by simp [rS, rTmp1]),
      updateReg_ne _ (by simp [rS, rDepth]), updateReg_same]
  have hrV1_D : rV1 rDepth = k₀ := by
    dsimp [rV1]; rw [updateReg_ne _ (by simp [rDepth, rCnt]), hrV1_lt rDepth (by dsimp [rDepth]; omega)]
    dsimp [rU1, rD2]; rw [updateReg_ne _ (by simp [rDepth, rUPc]), updateReg_same]
  have hrV1_U : rV1 rUPc = 0 := by
    dsimp [rV1]; rw [updateReg_ne _ (by simp [rUPc, rCnt]), hrV1_lt rUPc (by dsimp [rUPc]; omega)]
    dsimp [rU1]; rw [updateReg_same]
  have hrV1_uReg : ∀ j < R, rV1 (uReg j) = 0 := fun j hj => by
    have huge := (savRegU_ge10 hR_le hR j).1
    dsimp [rV1]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rCnt, uReg]; omega))]
    simpa [Nat.zero_add] using hrZ_u j hj
  have hrV1_cnt : rV1 rCnt = bitWidth P := updateReg_same _ _ _
  let T_step := 4 * bitWidth P + (R + 2) * (16 * S₀ + 20) + 20
  have ht_over : 4 * bitWidth P + R * (4 * s₀ + 4) + 10 ≤ T_step := by
    dsimp [T_step]; have h1 := Nat.mul_le_mul_left R (by omega : 4 * s₀ + 4 ≤ 16 * S₀ + 20)
    have h2 := Nat.mul_le_mul_right (16 * S₀ + 20) (by omega : R ≤ R + 2); omega
  let remSetup :=
    T_sav n - (tSub + (cS_M + cT_M) * (3 * f n + 2) + R + 4 + (4 * bitWidth P + 3) + 1 + R * (4 * s₀ + 3) + 1)
  have hT_split : tSub + (cS_M + cT_M) * (3 * f n + 2) + R + 4 + (4 * bitWidth P + 3) + 1 +
      R * (4 * s₀ + 3) + 1 + ((k₀ + 1) * T_step + (2 * P + 16 * bitWidth P + 30)) ≤ T_sav n := by
    have hm : (cT_M * f n + dT_M + 2) * T_step = T_step + (k₀ + 1) * T_step := by dsimp [k₀]; ring
    have hR_mul : R * (4 * s₀ + 3) + R = R * (4 * s₀ + 4) := by ring
    dsimp only [T_sav, T_step, S₀, S', R, P, k₀] at ht_over hm hR_mul ⊢; omega
  have hpreL := hSetupDet.lift (x := x) (t₂ := (4 * bitWidth P + 3) + (1 + R * (4 * s₀ + 3) + 1 + remSetup))
  rw [show tSub + (cS_M + cT_M) * (3 * f n + 2) + R + 4 +
      ((4 * bitWidth P + 3) + (1 + R * (4 * s₀ + 3) + 1 + remSetup)) = T_sav n by
    have hm : (cT_M * f n + dT_M + 2) * T_step = T_step + (k₀ + 1) * T_step := by dsimp [k₀]; ring
    have hR_mul : R * (4 * s₀ + 3) + R = R * (4 * s₀ + 4) := by ring
    dsimp only [remSetup, T_sav, T_step, S₀, S', R, P, k₀] at ht_over hm hR_mul ⊢; omega] at hpreL
  have hg1 := guessBitsBlock_spec (H := H) (S := S₀) (Fin.ne_of_val_ne (by dsimp [rVPc, rTmp1]; omega))
    (Fin.ne_of_val_ne (by dsimp [rCnt, rTmp1]; omega)) (Fin.ne_of_val_ne (by dsimp [rCnt, rVPc]; omega))
    hbGV1 x rV1 hspV1 (by rw [hrV1_cnt]; exact hS'_bwP) (1 + R * (4 * s₀ + 3) + 1 + remSetup)
  rw [hrV1_cnt] at hg1
  have hMain : ∀ vPc < 2 ^ bitWidth P,
      let rV2 := updateReg (updateReg rV1 rVPc vPc) rTmp1 0
      H.HaltsIn x (1 + R * (4 * s₀ + 3) + 1 + remSetup) (oZ + 8, rV2) ∧
      H.SpaceBoundedRun x S₀ (1 + R * (4 * s₀ + 3) + 1 + remSetup) (oZ + 8, rV2) ∧
      (H.eval x (1 + R * (4 * s₀ + 3) + 1 + remSetup) (oZ + 8, rV2) = true ↔
        ∃ vals : Fin R → Nat, (∀ j, vals j < 2 ^ s₀) ∧ vPc < P ∧
          Reach2Pow M x s₀ k₀ (initWordCfg R) ⟨vPc, fun j => vals j⟩ ∧ IsAcceptLeaf M x ⟨vPc, fun j => vals j⟩) := by
    intro vPc hvPc
    let rV2 := updateReg (updateReg rV1 rVPc vPc) rTmp1 0
    have hspV2 : Cfg.InSpace S₀ (oZ + 8, rV2) :=
      inSpace_update (inSpace_update hspV1 (lt_of_lt_of_le hvPc h2bwP)) (Nat.two_pow_pos S₀)
    have hrV2_S : rV2 rS = s₀ := by
      dsimp [rV2]; rw [updateReg_ne _ (by simp [rS, rTmp1]), updateReg_ne _ (by simp [rS, rVPc]), hrV1_S]
    let rV3 := updateReg rV2 rCnt s₀
    have sV8 : H.DetRunsTo n S₀ 1 (oZ + 8, rV2) (oZ + 9, rV3) :=
      RuzzoATM.DetRunsTo.single hspV2 (by dsimp only [rV3]; rw [← hrV2_S]; exact H.stepNext_copy pV8)
    have hspV3 : Cfg.InSpace S₀ (oZ + 9, rV3) := inSpace_update hspV2 hs0_lt
    have hrV3_cnt : rV3 rCnt = s₀ := updateReg_same _ _ _
    have hg2 := guessRegsChain_spec (H := H) (regAt := vReg) (Fin.ne_of_val_ne (by dsimp [rCnt, rTmp1]; omega))
      (fun a => ⟨hv_lt10 rCnt (by dsimp [rCnt]; omega) a, hv_lt10 rTmp1 (by dsimp [rTmp1]; omega) a⟩)
      R 0 (oZ + 9) S₀ x rV3 (1 + remSetup)
      (fun a b _ ha _ hb heq => savRegV_inj hR_le hR a b (by omega) (by omega) heq)
      hbGV2 hspV3 (by rw [hrV3_cnt]; omega)
    rw [hrV3_cnt] at hg2
    have hne0 : R ≠ 0 := Nat.ne_of_gt hR
    simp only [hne0, ↓reduceIte] at hg2
    have hsV8 := sV8.lift (x := x) (t₂ := R * (4 * s₀ + 3) + (1 + remSetup))
    rw [show 1 + (R * (4 * s₀ + 3) + (1 + remSetup)) = 1 + R * (4 * s₀ + 3) + 1 + remSetup by omega] at hsV8
    have hV2_1 := hsV8.1.trans hg2.1; have hV2_2 := hsV8.2.1.trans hg2.2.1
    have hV2_3 : H.eval x (1 + R * (4 * s₀ + 3) + 1 + remSetup) (oZ + 8, rV2) = true ↔
        ∃ vals : Fin R → Nat, (∀ j, vals j < 2 ^ s₀) ∧
          H.eval x (1 + remSetup) (oZ + 9 + 7 * R, updateReg (writeVec vReg 0 R rV3 vals) rTmp1 0) = true := by
      rw [hsV8.2.2, hg2.2.2]
    have hBr : ∀ vals : Fin R → Nat, (∀ j, vals j < 2 ^ s₀) →
        H.HaltsIn x (1 + remSetup) (oZ + 9 + 7 * R, updateReg (writeVec vReg 0 R rV3 vals) rTmp1 0) ∧
        H.SpaceBoundedRun x S₀ (1 + remSetup) (oZ + 9 + 7 * R, updateReg (writeVec vReg 0 R rV3 vals) rTmp1 0) ∧
        (H.eval x (1 + remSetup) (oZ + 9 + 7 * R, updateReg (writeVec vReg 0 R rV3 vals) rTmp1 0) = true ↔
          vPc < P ∧ Reach2Pow M x s₀ k₀ (initWordCfg R) ⟨vPc, fun j => vals j⟩ ∧
          IsAcceptLeaf M x ⟨vPc, fun j => vals j⟩) := by
      intro vals hvals
      let rV4 : Fin R_H → Nat := updateReg (writeVec vReg 0 R rV3 vals) rTmp1 0
      change H.HaltsIn x (1 + remSetup) (oZ + 9 + 7 * R, rV4) ∧
        H.SpaceBoundedRun x S₀ (1 + remSetup) (oZ + 9 + 7 * R, rV4) ∧
        (H.eval x (1 + remSetup) (oZ + 9 + 7 * R, rV4) = true ↔ _)
      have hspV4 : ∀ q, Cfg.InSpace S₀ (q, rV4) := fun _ r => by
        by_cases hrt : r = rTmp1
        · subst hrt; simp only [rV4, updateReg_same]; exact Nat.two_pow_pos S₀
        · dsimp [rV4]; rw [updateReg_ne _ hrt]
          by_cases hrv : ∃ j < R, vReg j = r
          · rcases hrv with ⟨j, hj, rfl⟩
            have hsl := writeVec_slot R 0 rV3 vals ⟨j, hj⟩
              (fun a b _ ha _ hb heq => savRegV_inj hR_le hR a b (by omega) (by omega) heq)
            rw [Nat.zero_add] at hsl; rw [hsl]
            exact Nat.lt_of_lt_of_le (hvals ⟨j, hj⟩) (Nat.pow_le_pow_right (by omega) (by omega))
          · rw [writeVec_other R 0 rV3 vals r (fun j hj heq => by rw [Nat.zero_add] at heq; exact hrv ⟨j, hj, heq⟩)]
            exact hspV3 r
      have hrV4_lt10 : ∀ r : Fin R_H, r.1 < 10 → r ≠ rTmp1 → r ≠ rCnt → r ≠ rVPc → rV4 r = rV1 r :=
        fun r hr h1 h2 h3 => by
          dsimp [rV4]; rw [updateReg_ne _ h1,
            writeVec_other R 0 rV3 vals r (fun j _ => by rw [Nat.zero_add]; exact hv_lt10 r hr j)]
          dsimp [rV3, rV2]; rw [updateReg_ne _ h2, updateReg_ne _ h1, updateReg_ne _ h3]
      have hrV4_S : rV4 rS = s₀ := by
        rw [hrV4_lt10 rS (by dsimp [rS]; omega) (by simp [rS, rTmp1]) (by simp [rS, rCnt]) (by simp [rS, rVPc]), hrV1_S]
      have hrV4_D : rV4 rDepth = k₀ := by
        rw [hrV4_lt10 rDepth (by dsimp [rDepth]; omega) (by simp [rDepth, rTmp1]) (by simp [rDepth, rCnt])
          (by simp [rDepth, rVPc]), hrV1_D]
      have hrV4_U : rV4 rUPc = 0 := by
        rw [hrV4_lt10 rUPc (by dsimp [rUPc]; omega) (by simp [rUPc, rTmp1]) (by simp [rUPc, rCnt])
          (by simp [rUPc, rVPc]), hrV1_U]
      have hrV4_V : rV4 rVPc = vPc := by
        dsimp [rV4]; rw [updateReg_ne _ (by simp [rVPc, rTmp1]), writeVec_other R 0 rV3 vals _
          (fun j _ => by rw [Nat.zero_add]; exact hv_lt10 rVPc (by dsimp [rVPc]; omega) j)]
        dsimp [rV3, rV2]
        rw [updateReg_ne _ (by simp [rVPc, rCnt]), updateReg_ne _ (by simp [rVPc, rTmp1]), updateReg_same]
      have hrV4_u : ∀ j < R, rV4 (uReg j) = 0 := fun j hj => by
        have huge := (savRegU_ge10 hR_le hR j).1
        dsimp [rV4]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rTmp1, uReg]; omega)),
          writeVec_other R 0 rV3 vals _ (fun j' _ => by
            rw [Nat.zero_add]; exact (savRegU_ne_V hR_le hR j j').symm)]
        dsimp [rV3, rV2]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rCnt, uReg]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rTmp1, uReg]; omega)),
          updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rVPc, uReg]; omega)), hrV1_uReg j hj]
      have hrV4_v : ∀ j : Fin R, rV4 (vReg j.1) = vals j := fun j => by
        dsimp [rV4]; rw [updateReg_ne _ (hv_lt10 rTmp1 (by dsimp [rTmp1]; omega) j.1)]
        have hws := writeVec_slot R 0 rV3 vals j
          (fun a b _ ha _ hb heq => savRegV_inj hR_le hR a b (by omega) (by omega) heq)
        rwa [Nat.zero_add] at hws
      have hV_eq : (⟨rV4 rVPc, fun j => rV4 (vReg j.1)⟩ : Cfg R) = ⟨vPc, fun j => vals j⟩ :=
        Prod.ext hrV4_V (funext fun j => hrV4_v j)
      have hU_eq : (⟨rV4 rUPc, fun j => rV4 (uReg j.1)⟩ : Cfg R) = initWordCfg R :=
        Prod.ext hrV4_U (funext fun j => hrV4_u j.1 j.2)
      dsimp only [H] at hbVerifyV hbReject hbLeafTab hbReachHead hbRec hbLeft hbRight
      dsimp only [H] at hbBase hbBaseStep hbCmpWV hbStepTab
      have hbVV_1 : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
          (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
            (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
            (M.numRegs + 2 * M.prog.length + 2) + (10 * M.numRegs + 11))
          (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bReject := sav_hasBlock_rw hbReject
        (by dsimp [oReject, oCmpWV, oBaseStep, oBase, oRight, oLeft, oRec, oReachLoop, oVerifyV, R, P]; omega) rfl
      have hbLT_1 : HasBlock (savitchATM M hR cS_M dS_M cT_M dT_M sub)
          (sub.prog.length + 13 + 4 * cS_M + 4 * cT_M + 8 * M.numRegs + (2 * M.prog.length + 2) + 1 +
            (11 + 7 * M.numRegs) + (M.numRegs + 2) + (M.numRegs + 2) + (10 * M.numRegs + 11) +
            (M.numRegs + 2 * M.prog.length + 2) + (10 * M.numRegs + 11) + 1)
          (mkSavBlocks M hR cS_M dS_M cT_M dT_M sub).bLeafTab := sav_hasBlock_rw hbLeafTab
        (by dsimp [oLeafTab, oReject, oCmpWV, oBaseStep, oBase, oRight, oLeft, oRec,
          oReachLoop, oVerifyV, R, P]; omega) rfl
      obtain ⟨hhL, hsbL, hevL⟩ := sav_verifyV_spec M hR hnd cS_M dS_M cT_M dT_M sub
        hbVerifyV hbVV_1 hbLT_1 rV4 (hspV4 oVerifyV) (by omega : 2 * P + 3 ≤ remSetup)
      have hu_in0 : Cfg.InSpace (R := R) s₀ ⟨rV4 rUPc, fun j => rV4 (uReg j.1)⟩ := by
        rw [hU_eq]; intro j; simp [initWordCfg]
      have hv_in0 : Cfg.InSpace (R := R) s₀ ⟨rV4 rVPc, fun j => rV4 (vReg j.1)⟩ := by rw [hV_eq]; exact hvals
      have hT_rl : (k₀ + 1) * T_step + (2 * P + 16 * bitWidth P + 30) ≤ remSetup := by
        dsimp only [remSetup, T_step, R, P, k₀] at hT_split ⊢; omega
      obtain ⟨hhR, hsbR, hevR⟩ := sav_reachLoop_spec M hR hnd cS_M dS_M cT_M dT_M sub
        hS'_s0 hS'_bwP hS'_cB hS'_bwT hS'_bwN
        (sav_hasBlock_rw hbReachHead (by dsimp [oReachLoop, oVerifyV, R, P]; omega) rfl)
        (sav_hasBlock_rw hbRec (by dsimp [oRec, oReachLoop, oVerifyV, R, P]; omega) rfl)
        (sav_hasBlock_rw hbLeft (by dsimp [oLeft, oRec, oReachLoop, oVerifyV, R, P]; omega) rfl)
        (sav_hasBlock_rw hbRight (by dsimp [oRight, oLeft, oRec, oReachLoop, oVerifyV, R, P]; omega) rfl)
        (sav_hasBlock_rw hbBase (by dsimp [oBase, oRight, oLeft, oRec, oReachLoop, oVerifyV, R, P]; omega) rfl)
        (sav_hasBlock_rw hbBaseStep
          (by dsimp [oBaseStep, oBase, oRight, oLeft, oRec, oReachLoop, oVerifyV, R, P]; omega) rfl)
        (sav_hasBlock_rw hbCmpWV
          (by dsimp [oCmpWV, oBaseStep, oBase, oRight, oLeft, oRec, oReachLoop, oVerifyV, R, P]; omega) rfl)
        hbVV_1 (sav_hasBlock_rw hbStepTab (by dsimp [oStepTab, oLeafTab, oReject, oCmpWV, oBaseStep,
          oBase, oRight, oLeft, oRec, oReachLoop, oVerifyV, R, P]; omega) rfl)
        k₀ remSetup rV4 hrV4_S hrV4_D (by rw [hrV4_U]; exact Nat.two_pow_pos _) (by rw [hrV4_V]; exact hvPc)
        hu_in0 hv_in0 hT_rl (inSpace_pc (hspV4 oReachLoop))
      have hu := sav_univ_step pVU (hspV4 (oZ + 9 + 7 * R)) (t := remSetup) (x := x)
      rw [show 1 + remSetup = remSetup + 1 by omega, hu.1, hu.2.1, hu.2.2]
      dsimp only [H] at hhL hsbL hevL hhR hsbR hevR hu ⊢
      refine ⟨⟨hhL, hhR⟩, ⟨hsbL, hsbR⟩, ?_⟩
      have hlt_eq : rV4 rVPc < P ↔ vPc < P := by rw [hrV4_V]
      rw [Bool.and_eq_true, hevL, hlt_eq, hV_eq]
      constructor
      · rintro ⟨⟨hltP, hleaf⟩, hR_b⟩
        have hR' := (hevR (hrV4_V.symm ▸ hltP)).mp hR_b
        rw [hU_eq, hV_eq] at hR'; exact ⟨hltP, hR', hleaf⟩
      · rintro ⟨hltP, hreach, hleaf⟩
        refine ⟨⟨hltP, hleaf⟩, (hevR (hrV4_V.symm ▸ hltP)).mpr ?_⟩
        rw [hU_eq, hV_eq]; exact hreach
    dsimp only [H] at hV2_1 hV2_2 hV2_3 ⊢
    refine ⟨hV2_1.mpr fun vals hv => (hBr vals hv).1, hV2_2.mpr fun vals hv => (hBr vals hv).2.1, ?_⟩
    rw [hV2_3]; constructor
    · rintro ⟨vals, hv, h⟩; exact ⟨vals, hv, (hBr vals hv).2.2.mp h⟩
    · rintro ⟨vals, hv, h⟩; exact ⟨vals, hv, (hBr vals hv).2.2.mpr h⟩
  have hS1 := hpreL.1.trans hg1.1
  have hS2 := hpreL.2.1.trans hg1.2.1
  dsimp only [H] at hS1 hS2 hpreL hg1 ⊢
  refine ⟨hS1.mpr fun vPc hv => (hMain vPc hv).1, hS2.mpr fun vPc hv => (hMain vPc hv).2.1, ?_⟩
  obtain ⟨hh₀, hsb₀, hev₀⟩ := hdec x
  have hsb_s₀ : M.SpaceBoundedRun x s₀ (2 ^ (cT_M * S n + dT_M)) (initWordCfg R) :=
    M.spaceBoundedRun_mono_space hsb₀
      (by have := hf_lo n; dsimp [s₀]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ this) _)
  have hk_pow : 2 ^ (cT_M * S n + dT_M) ≤ 2 ^ k₀ :=
    Nat.pow_le_pow_right (by omega)
      (by have := hf_lo n; dsimp [k₀]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ this) _)
  have hiffM' : M.eval x (2 ^ (cT_M * S n + dT_M)) (initWordCfg R) = true ↔
      ∃ vPc < 2 ^ bitWidth P, ∃ vals : Fin R → Nat, (∀ j, vals j < 2 ^ s₀) ∧
        vPc < P ∧ Reach2Pow M x s₀ k₀ (initWordCfg R) ⟨vPc, fun j => vals j⟩ ∧
        IsAcceptLeaf M x ⟨vPc, fun j => vals j⟩ := by
    rw [nondet_eval_iff_reach2Pow hnd hh₀ hsb_s₀ hk_pow]
    constructor
    · rintro ⟨v, hv_sp, hv_P, hreach, hleaf⟩
      exact ⟨v.1, lt_trans hv_P (lt_two_pow_bitWidth P), v.2, hv_sp, hv_P, hreach, hleaf⟩
    · rintro ⟨vPc, _, vals, hv_sp, hv_P, hreach, hleaf⟩
      exact ⟨⟨vPc, fun j => vals j⟩, hv_sp, hv_P, hreach, hleaf⟩
  change H.eval x (T_sav n) (0, (initWordCfg R_H).2) = L x
  dsimp only [H] at hpreL hg1 ⊢
  rw [hpreL.2.2, Bool.eq_iff_iff, hg1.2.2]
  change (∃ vPc < 2 ^ bitWidth P, _) ↔ L x = true
  rw [← hev₀, hiffM']
  constructor
  · rintro ⟨vPc, hv, h⟩; exact ⟨vPc, hv, (hMain vPc hv).2.2.mp h⟩
  · rintro ⟨vPc, hv, h⟩; exact ⟨vPc, hv, (hMain vPc hv).2.2.mpr h⟩

private theorem lift_zeroRegs_nondet {M : RuzzoATM} (hR0 : M.numRegs = 0) (hnd : M.IsNondet)
    {T S : Nat → Nat} {L : Word → Bool} (hdec : M.DecidesIn T S L) :
    let M' : RuzzoATM := ⟨1, M.prog.map (Instr.mapReg (fun r => Fin.elim0 (hR0 ▸ r)))⟩
    0 < M'.numRegs ∧ M'.IsNondet ∧ M'.DecidesIn T S L := by
  intro M'
  refine ⟨by dsimp [M']; omega, ?_, ?_⟩
  · intro ins hm q₀ q₁ h; simp only [M', List.mem_map] at hm
    rcases hm with ⟨i, hi, rfl⟩; cases i <;> simp [Instr.mapReg] at h
    rcases h with ⟨rfl, rfl⟩; exact hnd _ hi _ _ rfl
  · have hsp_zero : ∀ S_bnd pc, Cfg.InSpace S_bnd (pc, (initWordCfg 1).2) := fun _ _ _ => by simp [initWordCfg]
    have hsp_r0 : ∀ S_bnd pc (r0 : Fin M.numRegs → Nat), Cfg.InSpace S_bnd (pc, r0) := fun _ _ _ r =>
      Fin.elim0 (hR0 ▸ r)
    have heq : ∀ x t pc (r0 : Fin M.numRegs → Nat),
        (M'.HaltsIn x t (pc, (initWordCfg 1).2) ↔ M.HaltsIn x t (pc, r0)) ∧
        (M'.SpaceBoundedRun x (S x.length) t (pc, (initWordCfg 1).2) ↔
          M.SpaceBoundedRun x (S x.length) t (pc, r0)) ∧
        (M'.eval x t (pc, (initWordCfg 1).2) = M.eval x t (pc, r0)) := by
      intro x t; induction t with
      | zero => intro pc r0; simp [RuzzoATM.HaltsIn, RuzzoATM.SpaceBoundedRun, RuzzoATM.eval, hsp_zero, hsp_r0]
      | succ t ih =>
        intro pc r0
        have hstep : M'.prog[pc]? = (M.prog[pc]?).map (Instr.mapReg (fun r => Fin.elim0 (hR0 ▸ r))) := by
          dsimp [M']; rw [List.getElem?_map]
        cases hg : M.prog[pc]? with
        | none => simp [RuzzoATM.HaltsIn, RuzzoATM.SpaceBoundedRun, RuzzoATM.eval, RuzzoATM.stepNext, hstep, hg,
            hsp_zero, hsp_r0]
        | some ins =>
          cases ins with
          | accept | reject => simp [RuzzoATM.HaltsIn, RuzzoATM.SpaceBoundedRun, RuzzoATM.eval, RuzzoATM.stepNext,
              hstep, hg, Instr.mapReg, hsp_zero, hsp_r0]
          | branchExist q₀ q₁ =>
            have h0 := ih q₀ r0; have h1 := ih q₁ r0
            simp only [RuzzoATM.HaltsIn, RuzzoATM.SpaceBoundedRun, RuzzoATM.eval, RuzzoATM.stepNext, hstep, hg,
              Option.map_some, Instr.mapReg]
            exact ⟨by rw [h0.1, h1.1], ⟨fun ⟨_, h1s, h2s⟩ => ⟨hsp_r0 _ _ _, h0.2.1.mp h1s, h1.2.1.mp h2s⟩,
              fun ⟨_, h1s, h2s⟩ => ⟨hsp_zero _ _, h0.2.1.mpr h1s, h1.2.1.mpr h2s⟩⟩, by rw [h0.2.2, h1.2.2]⟩
          | branchUniv q₀ q₁ => exfalso; exact hnd _ (List.mem_of_getElem? hg) q₀ q₁ rfl
          | goto q =>
            have h0 := ih q r0
            simp only [RuzzoATM.HaltsIn, RuzzoATM.SpaceBoundedRun, RuzzoATM.eval, RuzzoATM.stepNext, hstep, hg,
              Option.map_some, Instr.mapReg]
            exact ⟨h0.1, ⟨fun ⟨_, hs⟩ => ⟨hsp_r0 _ _ _, h0.2.1.mp hs⟩,
              fun ⟨_, hs⟩ => ⟨hsp_zero _ _, h0.2.1.mpr hs⟩⟩, h0.2.2⟩
          | checkInputBit r | branchZero r | branchOdd r | setConst r | copy r
          | loadLen r | shlBit r | shr r | inc r | dec r => exact Fin.elim0 (hR0 ▸ r)
    intro x; obtain ⟨hh, hsb, hev⟩ := hdec x
    have h0 := heq x (T x.length) (initWordCfg M.numRegs).1 (initWordCfg M.numRegs).2
    exact ⟨h0.1.mpr hh, h0.2.1.mpr hsb, h0.2.2.trans hev⟩

/-- **Savitch's Theorem (Uniform Alternating Simulation):**
For any space bound `S` with a deterministic `NoInputReads` subroutine `sub` computing `f n ≥ S n`
in `T_sub(n) ≤ O((S n + log n)²)` time and `S_sub(n) ≤ O(S n + log n)` space with
`f(n) ≤ O(S n + log n)`,
`NSPACE(O(S)) ⊆ ATISP(O((S + log n)²), O(S + log n))`. -/
theorem nspace_subset_atisp_sq {S f T_sub S_sub : Nat → Nat} {L : Word → Bool}
    (hN : InNSPACE S L)
    (sub : BoundSubroutine T_sub S_sub f)
    (hT_sub : ∃ c d, ∀ n, T_sub n ≤ c * (S n + bitWidth n) ^ 2 + d)
    (hS_sub : ∃ c d, ∀ n, S_sub n ≤ c * (S n + bitWidth n) + d)
    (hf_lo : ∀ n, S n ≤ f n)
    (hf_hi : ∃ c d, ∀ n, f n ≤ c * (S n + bitWidth n) + d) :
    InATISP (fun n => (S n + bitWidth n) ^ 2) (fun n => S n + bitWidth n) L := by
  obtain ⟨M, cT_M, dT_M, cS_M, dS_M, hnd, hdec⟩ := hN
  have hrun_pos : ∀ {M' : RuzzoATM} (hR' : 0 < M'.numRegs) (hnd' : M'.IsNondet),
      M'.DecidesIn (fun n => 2 ^ (cT_M * S n + dT_M)) (fun n => cS_M * S n + dS_M) L →
      InATISP (fun n => (S n + bitWidth n) ^ 2) (fun n => S n + bitWidth n) L := by
    intro M' hR' hnd' hdec'
    have hsav := savitchATM_decidesIn hR' hnd' hdec' sub hf_lo
    obtain ⟨cT_s, dT_s, hTs⟩ := hT_sub
    obtain ⟨cS_s, dS_s, hSs⟩ := hS_sub
    obtain ⟨cf, df, hf_le⟩ := hf_hi
    let C_M := bitWidth M'.prog.length + bitWidth (savMaxTarget M') + M'.constBound +
      bitWidth cT_M + bitWidth dT_M + bitWidth cS_M + bitWidth dS_M + 12
    let cS_tot := max (sub.cS * cS_s) ((cS_M + 1) * cf + 1)
    let dS_tot := max (sub.cS * dS_s + sub.dS) ((cS_M + 1) * df + dS_M + C_M)
    let M_sp (n : Nat) := max (sub.cS * S_sub n + sub.dS) ((cS_M + 1) * f n + dS_M + bitWidth n + C_M)
    have hS_bnd : ∀ n, M_sp n ≤ cS_tot * (S n + bitWidth n) + dS_tot := fun n => by
      have h1 : sub.cS * S_sub n + sub.dS ≤ sub.cS * cS_s * (S n + bitWidth n) + (sub.cS * dS_s + sub.dS) := by
        have := Nat.mul_le_mul_left sub.cS (hSs n); rw [Nat.mul_add, ← Nat.mul_assoc] at this; omega
      have h2 : (cS_M + 1) * f n + dS_M + bitWidth n + C_M ≤
          ((cS_M + 1) * cf + 1) * (S n + bitWidth n) + ((cS_M + 1) * df + dS_M + C_M) := by
        nlinarith only [Nat.mul_le_mul_left (cS_M + 1) (hf_le n)]
      exact max_le (le_trans h1 (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _)) (le_max_left _ _)))
        (le_trans h2 (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_right _ _)) (le_max_right _ _)))
    have hT_bnd : ∃ c d, ∀ n,
        (sub.cT * T_sub n + sub.dT + (cS_M + cT_M) * (3 * f n + 2) +
          (cT_M * f n + dT_M + 2) * (4 * bitWidth M'.prog.length + (M'.numRegs + 2) * (16 * M_sp n + 20) + 20) +
          2 * M'.prog.length + 16 * bitWidth M'.prog.length + 30) ≤ c * (S n + bitWidth n) ^ 2 + d := by
      let c1 := sub.cT * cT_s + 3 * (cS_M + cT_M) * cf + (cT_M * cf + 1) * ((M'.numRegs + 2) * 16 * cS_tot + 1)
      let c_add := 4 * bitWidth M'.prog.length + (M'.numRegs + 2) * (16 * dS_tot + 20) + 20
      let X := cT_M * cf * c_add + (cT_M * df + dT_M + 2) * ((M'.numRegs + 2) * 16 * cS_tot)
      let d1 := sub.cT * dT_s + sub.dT + (cS_M + cT_M) * (3 * df + 2) +
        (cT_M * df + dT_M + 2) * c_add + X * X + 2 * M'.prog.length + 16 * bitWidth M'.prog.length + 30
      refine ⟨c1 + X, d1, fun n => ?_⟩
      let u := S n + bitWidth n
      have hu_sq : u ≤ u ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right u (Nat.le_trans (bitWidth_pos n) (Nat.le_add_left _ _))
      have hTs' : sub.cT * T_sub n + sub.dT ≤ sub.cT * cT_s * u ^ 2 + (sub.cT * dT_s + sub.dT) := by
        have := Nat.mul_le_mul_left sub.cT (hTs n); dsimp [u]; rw [Nat.mul_add, ← Nat.mul_assoc] at this; omega
      have hmid_fn : (cS_M + cT_M) * (3 * f n + 2) ≤
          3 * (cS_M + cT_M) * cf * u ^ 2 + (cS_M + cT_M) * (3 * df + 2) := by
        have h1 : 3 * f n + 2 ≤ 3 * cf * u + (3 * df + 2) := by
          have := Nat.mul_le_mul_left 3 (hf_le n); dsimp only [u]; rw [Nat.mul_add, ← Nat.mul_assoc] at this; omega
        nlinarith only [Nat.mul_le_mul_left (cS_M + cT_M) h1, Nat.mul_le_mul_left ((cS_M + cT_M) * cf) hu_sq]
      have hS'_le : 16 * M_sp n + 20 ≤ 16 * cS_tot * u + (16 * dS_tot + 20) := by
        have := Nat.mul_le_mul_left 16 (hS_bnd n); dsimp [u]; rw [Nat.mul_add, ← Nat.mul_assoc] at this; omega
      have hfac1 : cT_M * f n + dT_M + 2 ≤ cT_M * cf * u + (cT_M * df + dT_M + 2) := by
        have := Nat.mul_le_mul_left cT_M (hf_le n); dsimp only [u]; rw [Nat.mul_add, ← Nat.mul_assoc] at this; omega
      have hfac2 : 4 * bitWidth M'.prog.length + (M'.numRegs + 2) * (16 * M_sp n + 20) + 20 ≤
          (M'.numRegs + 2) * 16 * cS_tot * u + c_add := by
        have := Nat.mul_le_mul_left (M'.numRegs + 2) hS'_le; dsimp [c_add]; nlinarith only [this]
      have hsq_u : (cT_M * cf * u + (cT_M * df + dT_M + 2)) * ((M'.numRegs + 2) * 16 * cS_tot * u + c_add) ≤
          (cT_M * cf * ((M'.numRegs + 2) * 16 * cS_tot) + X) * u ^ 2 + (cT_M * df + dT_M + 2) * c_add := by
        dsimp [X]; nlinarith only [Nat.mul_le_mul_left (cT_M * cf * c_add) hu_sq,
          Nat.mul_le_mul_left ((cT_M * df + dT_M + 2) * ((M'.numRegs + 2) * 16 * cS_tot)) hu_sq,
          show u ^ 2 = u * u from Nat.pow_two u]
      have hmid : (cT_M * f n + dT_M + 2) * (4 * bitWidth M'.prog.length + (M'.numRegs + 2) * (16 * M_sp n + 20) + 20) ≤
          ((cT_M * cf + 1) * ((M'.numRegs + 2) * 16 * cS_tot + 1) + X) * u ^ 2 + (cT_M * df + dT_M + 2) * c_add := by
        refine le_trans (Nat.mul_le_mul hfac1 hfac2) (le_trans hsq_u (Nat.add_le_add_right ?_ _))
        nlinarith only [Nat.mul_le_mul_right (u ^ 2) (by nlinarith : cT_M * cf * ((M'.numRegs + 2) * 16 * cS_tot) ≤
          (cT_M * cf + 1) * ((M'.numRegs + 2) * 16 * cS_tot + 1))]
      have htot := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hTs' hmid_fn) hmid)
        (2 * M'.prog.length + 16 * bitWidth M'.prog.length + 30)
      have heq : (c1 + X) * u ^ 2 + d1 =
          ((sub.cT * cT_s * u ^ 2 + (sub.cT * dT_s + sub.dT) +
            (3 * (cS_M + cT_M) * cf * u ^ 2 + (cS_M + cT_M) * (3 * df + 2)) +
            (((cT_M * cf + 1) * ((M'.numRegs + 2) * 16 * cS_tot + 1) + X) * u ^ 2 +
              (cT_M * df + dT_M + 2) * c_add)) + (2 * M'.prog.length + 16 * bitWidth M'.prog.length + 30)) +
          X * X := by dsimp only [c1, d1, u]; ring
      change _ + _ ≤ (c1 + X) * u ^ 2 + d1; rw [heq]
      refine le_trans (by omega : _ ≤ _ + (2 * M'.prog.length + 16 * bitWidth M'.prog.length + 30))
        (Nat.le_add_right _ _)
    exact inATISP_mono hT_bnd ⟨cS_tot, dS_tot, hS_bnd⟩ ⟨_, 1, 0, 1, 0, by simpa using hsav⟩
  by_cases hR : 0 < M.numRegs
  · exact hrun_pos hR hnd hdec
  · obtain ⟨hR', hnd', hdec'⟩ := lift_zeroRegs_nondet (by omega) hnd hdec; exact hrun_pos hR' hnd' hdec'

/-- **Savitch's Theorem for Logspace:** `NL ⊆ ATISP(O(log² n), O(log n))` unconditionally
(using `polyLogSubroutine 1 1 0` to compute `bitWidth n` deterministically in `O(log n)` time and space). -/
theorem nl_subset_atisp_log_sq {L : Word → Bool} (hNL : InNL L) :
    InATISP (fun n => (bitWidth n) ^ 2) bitWidth L := by
  have hsq := nspace_subset_atisp_sq hNL (polyLogSubroutine 1 1 0) ⟨1, 0, fun n => by
      simp only [Nat.one_mul, Nat.add_zero, Nat.pow_one]
      exact Nat.le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) (bitWidth n))
        (Nat.pow_le_pow_left (Nat.le_add_left _ _) 2)⟩
    ⟨1, 0, fun n => by omega⟩ (fun n => by simp) ⟨1, 0, fun n => by simp⟩
  exact inATISP_mono
    ⟨4, 0, fun n => by rw [show bitWidth n + bitWidth n = 2 * bitWidth n by omega, Nat.mul_pow]; ring_nf; omega⟩
    ⟨2, 0, fun n => by omega⟩ hsq

end PNP.Ruzzo81AtlasSavitchHelpersB
