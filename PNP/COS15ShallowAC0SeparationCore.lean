/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.COS15AdditionDepthTheoremCore
import PNP.BT88AperiodicMonoidAC0Equiv
import Mathlib.Data.Nat.Log

/-!
# Shallow Pure `AC⁰` Upper Bounds & Strengthened Ajtai–Gurevich Separation (`COS15` §4.1)

This module formalizes §4.1 (`Lemma 4.1`, `Theorem 3`, and `[COS15-E1]`) of Chen, Oliveira,
and Servedio, *"Addition is Harder than Counting for Shallow Monotone Circuits"* (*STOC 2017*,
`https://doi.org/10.1145/3055399.3055425`; `https://arxiv.org/abs/1508.03061`):

1. **Carry-Save 3-to-2 Reduction Tree (`cs3to2`, `csReduce`):**
   - Formalizes `LocalFormula` tracking exact input variable lists across `csPasses k` carry-save
     passes, reducing `k` summand rows to `≤ 2` rows with exact sum preservation, width
     `≤ N + csPasses k`, and per-bit variable support `≤ 3 ^ (csPasses k)`.
2. **Repaired `Event B` (`[COS15-E1]`) & Exact Carry Characterization (`cos15_eventAB_iff`):**
   - Defines `eventA`, the literal paper `eventB_paperLiteral` (`j = 1 .. N - 1`), and repaired
     `eventB` (`j = 0 .. N - 1`), proving exact threshold equivalence
     `eventA N r y z || eventB N y z = decide (2 ^ N ≤ y + z)` for `y, z < 2 ^ (N + r)` plus the
     `N = 4, y = 15, z = 1` counterexample `cos15_e1_event_b_erratum`.
3. **Depth-3 Pure `AC⁰` & Strengthened Ajtai–Gurevich Separation (`Lemma 4.1`, `Theorem 3`):**
   - Compiles bounded-support local disjunctions of conjunctions into depth-`≤ 3` pure
     `ACC0Circuit 2` (and `.mod3`-free `AC0Circuit` via `acc0CircuitToAC0`), proving
     `cos15_lemma4_1_depth3_ac0`.
   - Defines explicit monotone `cos15HardLang` (`k(n) = max 2 (natRoot8 (Nat.log 2 n / 324))`,
     `N(n) = n / k(n)`), proves `cos15_hardLang_in_pure_ac0` (`depth ≤ 3`, cubic size) alongside
     constant-depth monotone majority lower bounds (`cos15_theorem3_ajtai_gurevich_strengthening`).
-/

set_option autoImplicit false

namespace PNP.COS15ShallowAC0SeparationCore

open scoped BigOperators
open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton hiding Word
open PNP.WilliamsACC0Bridge hiding Word
open PNP.BT88MonoidProgramCore
open PNP.BT88AperiodicMonoidAC0Equiv
open PNP.AC0ParityLowerBound hiding Word
open PNP.COS15MonotoneMajorityCore
open PNP.COS15AdditionDepthLowerBoundCore
open PNP.COS15AdditionDepthTheoremCore

/-! ## Section 1: Carry-Save 3-to-2 Reduction Tree -/

/-- Bounded-fan-in local Boolean formula tracking exact input variable indices in `.vars`. -/
inductive LocalFormula where
  | const (b : Bool)
  | var (idx : Nat)
  | not (a : LocalFormula)
  | and (a b : LocalFormula)
  | or (a b : LocalFormula)
  | xor (a b : LocalFormula)
  | maj (a b c : LocalFormula)
  deriving DecidableEq, Repr

/-- Evaluates a `LocalFormula` against a Boolean variable environment `ρ : Nat → Bool`. -/
def LocalFormula.evalEnv (ρ : Nat → Bool) : LocalFormula → Bool
  | .const b => b
  | .var idx => ρ idx
  | .not a => !(a.evalEnv ρ)
  | .and a b => a.evalEnv ρ && b.evalEnv ρ
  | .or a b => a.evalEnv ρ || b.evalEnv ρ
  | .xor a b => Bool.xor (a.evalEnv ρ) (b.evalEnv ρ)
  | .maj a b c =>
      let av := a.evalEnv ρ; let bv := b.evalEnv ρ; let cv := c.evalEnv ρ
      (av && bv) || (bv && cv) || (cv && av)

/-- Evaluates a `LocalFormula` on an input word `w`. -/
def LocalFormula.eval (w : Word) (φ : LocalFormula) : Bool :=
  φ.evalEnv (OracleCircuit.lookup w)

/-- Input variable list (with bounded length `≤ 3 ^ rounds`) referenced by `φ`. -/
def LocalFormula.vars : LocalFormula → List Nat
  | .const _ => []
  | .var idx => [idx]
  | .not a => a.vars
  | .and a b | .or a b | .xor a b => a.vars ++ b.vars
  | .maj a b c => a.vars ++ b.vars ++ c.vars

private theorem LocalFormula.evalEnv_congr (φ : LocalFormula) (ρ₁ ρ₂ : Nat → Bool)
    (h : ∀ v ∈ φ.vars, ρ₁ v = ρ₂ v) : φ.evalEnv ρ₁ = φ.evalEnv ρ₂ := by
  induction φ with
  | const b => rfl
  | var idx => exact h idx (by simp [LocalFormula.vars])
  | not a iha => simp only [evalEnv]; rw [iha fun v hv => h v hv]
  | and a b iha ihb =>
      simp only [evalEnv]
      rw [iha (fun v hv => h v (by simp [vars, hv])),
        ihb (fun v hv => h v (by simp [vars, hv]))]
  | or a b iha ihb =>
      simp only [evalEnv]
      rw [iha (fun v hv => h v (by simp [vars, hv])),
        ihb (fun v hv => h v (by simp [vars, hv]))]
  | xor a b iha ihb =>
      simp only [evalEnv]
      rw [iha (fun v hv => h v (by simp [vars, hv])),
        ihb (fun v hv => h v (by simp [vars, hv]))]
  | maj a b c iha ihb ihc =>
      simp only [evalEnv]
      rw [iha (fun v hv => h v (by simp [vars, hv])),
        ihb (fun v hv => h v (by simp [vars, hv])),
        ihc (fun v hv => h v (by simp [vars, hv]))]

/-- LSB-first binary integer sum of a `List LocalFormula` evaluated on word `w`. -/
def evalBits (w : Word) (bs : List LocalFormula) : Nat :=
  ∑ j : Fin bs.length, 2 ^ j.val * (if (bs[j]).eval w then 1 else 0)

private theorem evalBits_cons (w : Word) (b : LocalFormula) (bs : List LocalFormula) :
    evalBits w (b :: bs) = (if b.eval w then 1 else 0) + 2 * evalBits w bs := by
  unfold evalBits
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.getElem_fin, Fin.val_zero, Nat.pow_zero, Nat.one_mul, Fin.val_succ,
    List.getElem_cons_zero, List.getElem_cons_succ, Nat.pow_succ']
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem evalBits_testBit (w : Word) :
    ∀ (bs : List LocalFormula) (i : Nat),
      (evalBits w bs).testBit i = (bs.getD i (.const false)).eval w
  | [], i => by
      simp [evalBits, LocalFormula.eval, LocalFormula.evalEnv]
  | b :: bs, 0 => by
      rw [evalBits_cons]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
      cases hb : b.eval w
      · simp [Nat.testBit_zero]
      · simp [Nat.testBit_zero]
  | b :: bs, i + 1 => by
      rw [evalBits_cons]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      have htb : ((if b.eval w then 1 else 0) + 2 * evalBits w bs).testBit (i + 1) =
          (((if b.eval w then 1 else 0) + 2 * evalBits w bs) / 2).testBit i := by
        simp only [Nat.testBit, Nat.shiftRight_succ, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ i) 2]
      have hdiv : ((if b.eval w then 1 else 0) + 2 * evalBits w bs) / 2 = evalBits w bs := by
        cases b.eval w with
        | false => simp
        | true => simp; omega
      rw [htb, hdiv, ← List.getD_eq_getElem?_getD]
      exact evalBits_testBit w bs i

/-- One 3-to-2 carry-save adder compressing three `LocalFormula` bit-vectors `(A, B, C)` into
two bit-vectors `(S, Cout)` satisfying `evalBits w S + evalBits w Cout = evalBits w A + ...`. -/
def cs3to2 (A B C : List LocalFormula) : List LocalFormula × List LocalFormula :=
  let m := max A.length (max B.length C.length)
  let s := (List.range m).map fun i =>
    .xor (A.getD i (.const false)) (.xor (B.getD i (.const false)) (C.getD i (.const false)))
  let c := [.const false] ++ (List.range m).map fun i =>
    .maj (A.getD i (.const false)) (B.getD i (.const false)) (C.getD i (.const false))
  (s, c)

private theorem evalBits_getD_eq (w : Word) :
    ∀ (m : Nat) (A : List LocalFormula), A.length ≤ m →
      (∑ i : Fin m, 2 ^ i.val * (if (A.getD i.val (.const false)).eval w then 1 else 0)) =
        evalBits w A
  | 0, [], _ => rfl
  | m + 1, [], _ => by
      simp only [List.getD_nil, LocalFormula.eval, LocalFormula.evalEnv, Bool.false_eq_true,
        ↓reduceIte, Nat.mul_zero, Finset.sum_const_zero, evalBits, List.length_nil,
        Finset.univ_eq_empty, Finset.sum_empty]
  | m + 1, a :: as, hlen => by
      rw [Fin.sum_univ_succ, evalBits_cons]
      simp only [Fin.val_zero, Nat.pow_zero, Nat.one_mul, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, Option.getD_some, Fin.val_succ, List.getElem?_cons_succ,
        Nat.pow_succ']
      congr 1
      have ih := evalBits_getD_eq w m as (by simpa using hlen)
      calc (∑ i : Fin m, 2 * 2 ^ i.val *
              (if (as[i.val]?.getD (.const false)).eval w then 1 else 0))
          = 2 * ∑ i : Fin m, 2 ^ i.val *
              (if (as.getD i.val (.const false)).eval w then 1 else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
              simp only [List.getD_eq_getElem?_getD]; ring
        _ = 2 * evalBits w as := by rw [ih]

private theorem cs3to2_spec (w : Word) (A B C : List LocalFormula) :
    let (s, c) := cs3to2 A B C
    evalBits w s + evalBits w c = evalBits w A + evalBits w B + evalBits w C ∧
    s.length ≤ max A.length (max B.length C.length) ∧
    c.length ≤ max A.length (max B.length C.length) + 1 := by
  dsimp only [cs3to2]
  let m := max A.length (max B.length C.length)
  have hmA : A.length ≤ m := le_max_left _ _
  have hmB : B.length ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmC : C.length ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hlenS : ((List.range m).map fun i =>
      LocalFormula.xor (A.getD i (.const false))
        (.xor (B.getD i (.const false)) (C.getD i (.const false)))).length = m := by simp
  refine ⟨?_, hlenS.le, by simp⟩
  rw [List.singleton_append, evalBits_cons]
  have h0 : (if (LocalFormula.const false).eval w then 1 else 0) = 0 := rfl
  rw [h0, Nat.zero_add]
  let S := (List.range m).map fun i =>
    LocalFormula.xor (A.getD i (.const false))
      (.xor (B.getD i (.const false)) (C.getD i (.const false)))
  let Cout := (List.range m).map fun i =>
    LocalFormula.maj (A.getD i (.const false))
      (B.getD i (.const false)) (C.getD i (.const false))
  have hs_sum : evalBits w S =
      ∑ i : Fin m, 2 ^ i.val * (if (S[i.val]'(by rw [hlenS]; exact i.isLt)).eval w then 1 else 0) := by
    unfold evalBits
    have hre : ∀ (m' : Nat) (l : List LocalFormula) (hl : l.length = m'),
        (∑ j : Fin l.length, 2 ^ j.val * (if (l[j]).eval w then 1 else 0)) =
        ∑ i : Fin m', 2 ^ i.val * (if (l[i.val]'(hl ▸ i.isLt)).eval w then 1 else 0) := by
      intro m' l hl; subst hl; rfl
    exact hre m S hlenS
  have hc_sum : evalBits w Cout =
      ∑ i : Fin m, 2 ^ i.val * (if (Cout[i.val]'(by simp [Cout])).eval w then 1 else 0) := by
    have hre : ∀ (m' : Nat) (l : List LocalFormula) (hl : l.length = m'),
        (∑ j : Fin l.length, 2 ^ j.val * (if (l[j]).eval w then 1 else 0)) =
        ∑ i : Fin m', 2 ^ i.val * (if (l[i.val]'(hl ▸ i.isLt)).eval w then 1 else 0) := by
      intro m' l hl; subst hl; rfl
    exact hre m Cout (by simp [Cout])
  rw [hs_sum, hc_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← evalBits_getD_eq w m A hmA, ← evalBits_getD_eq w m B hmB, ← evalBits_getD_eq w m C hmC,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [S, Cout, List.getElem_map, List.getElem_range, LocalFormula.eval, LocalFormula.evalEnv]
  have hbit : ∀ a b c : Bool,
      (if Bool.xor a (Bool.xor b c) then 1 else 0) +
        2 * (if (a && b) || (b && c) || (c && a) then 1 else 0) =
      (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  let av := (A.getD i.val (.const false)).evalEnv (OracleCircuit.lookup w)
  let bv := (B.getD i.val (.const false)).evalEnv (OracleCircuit.lookup w)
  let cv := (C.getD i.val (.const false)).evalEnv (OracleCircuit.lookup w)
  have hb := hbit av bv cv
  calc 2 ^ i.val * (if Bool.xor av (Bool.xor bv cv) then 1 else 0) +
          2 * (2 ^ i.val * (if (av && bv) || (bv && cv) || (cv && av) then 1 else 0))
      = 2 ^ i.val * ((if Bool.xor av (Bool.xor bv cv) then 1 else 0) +
          2 * (if (av && bv) || (bv && cv) || (cv && av) then 1 else 0)) := by ring
    _ = 2 ^ i.val * ((if av then 1 else 0) + (if bv then 1 else 0) + (if cv then 1 else 0)) := by
        rw [hb]
    _ = 2 ^ i.val * (if av then 1 else 0) + 2 ^ i.val * (if bv then 1 else 0) +
          2 ^ i.val * (if cv then 1 else 0) := by ring

/-- One parallel 3-to-2 carry-save reduction pass on a list of bit-vectors. -/
def csPass : List (List LocalFormula) → List (List LocalFormula)
  | A :: B :: C :: rest =>
      let (s, c) := cs3to2 A B C
      s :: c :: csPass rest
  | rest => rest

private theorem csPass_sum (w : Word) (rows : List (List LocalFormula)) :
    ((csPass rows).map (evalBits w)).sum = (rows.map (evalBits w)).sum := by
  match rows with
  | [] | [_] | [_, _] => rfl
  | A :: B :: C :: rest =>
      dsimp only [csPass]
      have ih := csPass_sum w rest
      have h3 := (cs3to2_spec w A B C).1
      dsimp only [cs3to2] at h3 ⊢
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      omega

private theorem csPass_length_le (rows : List (List LocalFormula)) (h3 : 3 ≤ rows.length) :
    (csPass rows).length ≤ 4 * rows.length / 5 := by
  match rows with
  | [] | [_] | [_, _] => simp at h3
  | [_, _, _] => simp [csPass]
  | [_, _, _, _] => simp [csPass]
  | [_, _, _, _, _] => simp [csPass]
  | _ :: _ :: _ :: a :: b :: c :: rest =>
      have hrest3 : 3 ≤ (a :: b :: c :: rest).length := by simp
      have ih := csPass_length_le (a :: b :: c :: rest) hrest3
      simp only [csPass, List.length_cons] at ih ⊢
      omega

private theorem csPass_length_noninc (rows : List (List LocalFormula)) :
    (csPass rows).length ≤ rows.length := by
  match rows with
  | [] | [_] | [_, _] => simp [csPass]
  | A :: B :: C :: rest =>
      have ih := csPass_length_noninc rest
      simp only [csPass, List.length_cons] at ih ⊢
      omega

private theorem csPass_vars_and_width (rows : List (List LocalFormula)) (V W : Nat)
    (hV : ∀ r ∈ rows, ∀ φ ∈ r, φ.vars.length ≤ V)
    (hW : ∀ r ∈ rows, r.length ≤ W) :
    (∀ r ∈ csPass rows, ∀ φ ∈ r, φ.vars.length ≤ 3 * V) ∧
    (∀ r ∈ csPass rows, r.length ≤ W + 1) := by
  match rows with
  | [] => simp [csPass]
  | [A] =>
      refine ⟨fun r hr φ hφ => ?_, fun r hr => ?_⟩
      · simp only [csPass, List.mem_singleton] at hr; subst hr
        exact le_trans (hV r (by simp) φ hφ) (by omega)
      · simp only [csPass, List.mem_singleton] at hr; subst hr
        exact le_trans (hW r (by simp)) (Nat.le_succ W)
  | [A, B] =>
      refine ⟨fun r hr φ hφ => ?_, fun r hr => ?_⟩
      · simp only [csPass, List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl <;> exact le_trans (hV _ (by simp) φ hφ) (by omega)
      · simp only [csPass, List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl <;> exact le_trans (hW _ (by simp)) (Nat.le_succ W)
  | A :: B :: C :: rest =>
      have ih := csPass_vars_and_width rest V W
        (fun r hr => hV r (by simp [hr])) (fun r hr => hW r (by simp [hr]))
      have hget : ∀ (L : List LocalFormula) (_hL : L ∈ A :: B :: C :: rest) (i : Nat),
          (L.getD i (.const false)).vars.length ≤ V := by
        intro L hL i
        rw [List.getD_eq_getElem?_getD]
        by_cases hi : i < L.length
        · rw [List.getElem?_eq_getElem hi, Option.getD_some]
          exact hV L hL _ (List.getElem_mem hi)
        · rw [List.getElem?_eq_none (Nat.not_lt.mp hi), Option.getD_none]
          simp [LocalFormula.vars]
      have hA_w : A.length ≤ W := hW A (by simp)
      have hB_w : B.length ≤ W := hW B (by simp)
      have hC_w : C.length ≤ W := hW C (by simp)
      dsimp only [csPass, cs3to2]
      refine ⟨fun r hr φ hφ => ?_, fun r hr => ?_⟩
      · simp only [List.mem_cons] at hr
        rcases hr with rfl | rfl | hrest
        · simp only [List.mem_map, List.mem_range] at hφ
          rcases hφ with ⟨i, _, rfl⟩
          simp only [LocalFormula.vars, List.length_append]
          have h1 := hget A (by simp) i
          have h2 := hget B (by simp) i
          have h3 := hget C (by simp) i
          omega
        · simp only [List.singleton_append, List.mem_cons, List.mem_map, List.mem_range] at hφ
          rcases hφ with rfl | ⟨i, _, rfl⟩
          · simp [LocalFormula.vars]
          · simp only [LocalFormula.vars, List.length_append]
            have h1 := hget A (by simp) i
            have h2 := hget B (by simp) i
            have h3 := hget C (by simp) i
            omega
        · exact ih.1 r hrest φ hφ
      · simp only [List.mem_cons] at hr
        rcases hr with rfl | rfl | hrest
        · simp only [List.length_map, List.length_range]; omega
        · simp only [List.singleton_append, List.length_cons, List.length_map,
            List.length_range]
          omega
        · exact ih.2 r hrest

private theorem csPass_var_lt (rows : List (List LocalFormula)) (vc : Nat)
    (hvc : ∀ r ∈ rows, ∀ φ ∈ r, ∀ v ∈ φ.vars, v < vc) :
    ∀ r ∈ csPass rows, ∀ φ ∈ r, ∀ v ∈ φ.vars, v < vc := by
  match rows with
  | [] => simp [csPass]
  | [A] => intro r hr; simp only [csPass, List.mem_singleton] at hr; subst hr; exact hvc _ (by simp)
  | [A, B] =>
      intro r hr
      simp only [csPass, List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl <;> exact hvc _ (by simp)
  | A :: B :: C :: rest =>
      have ih := csPass_var_lt rest vc (fun r hr => hvc r (by simp [hr]))
      have hget : ∀ (L : List LocalFormula) (_hL : L ∈ A :: B :: C :: rest) (i v : Nat),
          v ∈ (L.getD i (.const false)).vars → v < vc := by
        intro L hL i v hv
        rw [List.getD_eq_getElem?_getD] at hv
        by_cases hi : i < L.length
        · rw [List.getElem?_eq_getElem hi, Option.getD_some] at hv
          exact hvc L hL _ (List.getElem_mem hi) v hv
        · rw [List.getElem?_eq_none (Nat.not_lt.mp hi), Option.getD_none] at hv
          simp [LocalFormula.vars] at hv
      dsimp only [csPass, cs3to2]
      intro r hr φ hφ v hv
      simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hrest
      · simp only [List.mem_map, List.mem_range] at hφ
        rcases hφ with ⟨i, _, rfl⟩
        simp only [LocalFormula.vars, List.mem_append] at hv
        rcases hv with h1 | h2 | h3
        · exact hget A (by simp) i v h1
        · exact hget B (by simp) i v h2
        · exact hget C (by simp) i v h3
      · simp only [List.singleton_append, List.mem_cons, List.mem_map, List.mem_range] at hφ
        rcases hφ with rfl | ⟨i, _, rfl⟩
        · simp [LocalFormula.vars] at hv
        · simp only [LocalFormula.vars, List.mem_append] at hv
          rcases hv with (h1 | h2) | h3
          · exact hget A (by simp) i v h1
          · exact hget B (by simp) i v h2
          · exact hget C (by simp) i v h3
      · exact ih r hrest φ hφ v hv

/-- Number of 3-to-2 carry-save passes `4 ⌈log₂ k⌉` (zero when `k ≤ 2`) reducing `k` rows to `≤ 2`. -/
def csPasses (k : Nat) : Nat :=
  if k ≤ 2 then 0 else 4 * Nat.clog 2 k

/-- Iterates `csPass` `t` times on `rows`. -/
def csIter : Nat → List (List LocalFormula) → List (List LocalFormula)
  | 0, rows => rows
  | t + 1, rows => csPass (csIter t rows)

/-- Carry-save 3-to-2 reduction tree for `k` summand rows (`csPasses k` rounds). -/
def csReduce (k : Nat) (rows : List (List LocalFormula)) : List (List LocalFormula) :=
  csIter (csPasses k) rows

private theorem csIter_bound (t : Nat) (rows : List (List LocalFormula))
    (h3 : 3 ≤ (csIter t rows).length) :
    5 ^ t * (csIter t rows).length ≤ 4 ^ t * rows.length := by
  induction t with
  | zero => simp [csIter]
  | succ t ih =>
      dsimp only [csIter] at h3 ⊢
      have ht3 : 3 ≤ (csIter t rows).length :=
        le_trans h3 (csPass_length_noninc (csIter t rows))
      have ih' := ih ht3
      have hstep := csPass_length_le (csIter t rows) ht3
      have h5 : 5 * (csPass (csIter t rows)).length ≤ 4 * (csIter t rows).length := by
        have hmul := Nat.mul_le_mul_left 5 hstep
        exact le_trans hmul (Nat.mul_div_le (4 * (csIter t rows).length) 5)
      calc 5 ^ (t + 1) * (csPass (csIter t rows)).length
          = 5 ^ t * (5 * (csPass (csIter t rows)).length) := by rw [Nat.pow_succ]; ring
        _ ≤ 5 ^ t * (4 * (csIter t rows).length) := Nat.mul_le_mul_left _ h5
        _ = 4 * (5 ^ t * (csIter t rows).length) := by ring
        _ ≤ 4 * (4 ^ t * rows.length) := Nat.mul_le_mul_left _ ih'
        _ = 4 ^ (t + 1) * rows.length := by rw [Nat.pow_succ]; ring

private theorem csIter_spec (t : Nat) (rows : List (List LocalFormula)) (V W vc : Nat)
    (hV : ∀ r ∈ rows, ∀ φ ∈ r, φ.vars.length ≤ V)
    (hW : ∀ r ∈ rows, r.length ≤ W)
    (hvc : ∀ r ∈ rows, ∀ φ ∈ r, ∀ v ∈ φ.vars, v < vc) :
    (∀ w, ((csIter t rows).map (evalBits w)).sum = (rows.map (evalBits w)).sum) ∧
    (∀ r ∈ csIter t rows, ∀ φ ∈ r, φ.vars.length ≤ 3 ^ t * V) ∧
    (∀ r ∈ csIter t rows, r.length ≤ W + t) ∧
    (∀ r ∈ csIter t rows, ∀ φ ∈ r, ∀ v ∈ φ.vars, v < vc) := by
  induction t with
  | zero =>
      refine ⟨fun _ => rfl, ?_, ?_, hvc⟩
      · intro r hr φ hφ; simpa using hV r hr φ hφ
      · intro r hr; simpa using hW r hr
  | succ t ih =>
      have hvw := csPass_vars_and_width (csIter t rows) (3 ^ t * V) (W + t) ih.2.1 ih.2.2.1
      refine ⟨fun w => ?_, fun r hr φ hφ => ?_, fun r hr => ?_, ?_⟩
      · dsimp only [csIter]; rw [csPass_sum, ih.1]
      · have h3 := hvw.1 r hr φ hφ
        rw [Nat.pow_succ']
        simpa [Nat.mul_assoc] using h3
      · exact le_trans (hvw.2 r hr) (by omega)
      · exact csPass_var_lt _ vc ih.2.2.2

/-- Properties of `csReduce k rows` when `rows.length ≤ k`, initial variables are singletons
`< vc`, and widths are `≤ W`: reduces to `≤ 2` rows preserving sum, width `≤ W + csPasses k`,
and per-bit variable support `≤ 3 ^ (csPasses k)`. -/
theorem csReduce_spec (k : Nat) (rows : List (List LocalFormula)) (W vc : Nat)
    (hk_len : rows.length ≤ k)
    (hV : ∀ r ∈ rows, ∀ φ ∈ r, φ.vars.length ≤ 1)
    (hW : ∀ r ∈ rows, r.length ≤ W)
    (hvc : ∀ r ∈ rows, ∀ φ ∈ r, ∀ v ∈ φ.vars, v < vc) :
    (csReduce k rows).length ≤ 2 ∧
    (∀ w, ((csReduce k rows).map (evalBits w)).sum = (rows.map (evalBits w)).sum) ∧
    (∀ r ∈ csReduce k rows, ∀ φ ∈ r, φ.vars.length ≤ 3 ^ (csPasses k)) ∧
    (∀ r ∈ csReduce k rows, r.length ≤ W + csPasses k) ∧
    (∀ r ∈ csReduce k rows, ∀ φ ∈ r, ∀ v ∈ φ.vars, v < vc) := by
  have hit := csIter_spec (csPasses k) rows 1 W vc hV hW hvc
  have hlen : (csReduce k rows).length ≤ 2 := by
    by_cases hk2 : k ≤ 2
    · simp only [csReduce, csPasses, hk2, ↓reduceIte, csIter]
      omega
    · dsimp only [csReduce, csPasses]
      simp only [hk2, ↓reduceIte]
      by_contra hlt
      have h3 : 3 ≤ (csIter (4 * Nat.clog 2 k) rows).length := by omega
      have hbnd := csIter_bound (4 * Nat.clog 2 k) rows h3
      set c := Nat.clog 2 k
      have hk_pow : k ≤ 2 ^ c := Nat.le_pow_clog (by decide) k
      have h512 : 4 ^ (4 * c) * 2 ^ c ≤ 5 ^ (4 * c) := by
        calc 4 ^ (4 * c) * 2 ^ c = (4 ^ 4) ^ c * 2 ^ c := by rw [Nat.pow_mul]
          _ = (4 ^ 4 * 2) ^ c := (Nat.mul_pow _ _ c).symm
          _ ≤ (5 ^ 4) ^ c := Nat.pow_le_pow_left (by decide) c
          _ = 5 ^ (4 * c) := (Nat.pow_mul 5 4 c).symm
      have hchain : 3 * 5 ^ (4 * c) ≤ 5 ^ (4 * c) := by
        calc 3 * 5 ^ (4 * c) ≤ 5 ^ (4 * c) * (csIter (4 * c) rows).length := by
              rw [Nat.mul_comm 3 _]; exact Nat.mul_le_mul_left _ h3
          _ ≤ 4 ^ (4 * c) * rows.length := hbnd
          _ ≤ 4 ^ (4 * c) * k := Nat.mul_le_mul_left _ hk_len
          _ ≤ 4 ^ (4 * c) * 2 ^ c := Nat.mul_le_mul_left _ hk_pow
          _ ≤ 5 ^ (4 * c) := h512
      have hpos : 0 < 5 ^ (4 * c) := Nat.pow_pos (by decide)
      omega
  refine ⟨hlen, hit.1, fun r hr φ hφ => ?_, hit.2.2.1, hit.2.2.2⟩
  simpa using hit.2.1 r hr φ hφ

/-- Initial `k` LSB-first `LocalFormula` bit-vectors matching row-major `encodeMat x` of `additionSum`. -/
def cos15InitialRows (k N : Nat) : List (List LocalFormula) :=
  (List.range k).map fun a =>
    (List.range N).map fun b => .var (a * N + (N - 1 - b))

private theorem evalBits_lt_two_pow (w : Word) (bs : List LocalFormula) :
    evalBits w bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [evalBits]
  | cons b bs ih =>
      rw [evalBits_cons, List.length_cons, Nat.pow_succ']
      cases b.eval w <;> simp <;> omega

private theorem cos15InitialRows_spec (k N : Nat) (x : Mat k N) :
    (cos15InitialRows k N).length = k ∧
    (∀ r ∈ cos15InitialRows k N, r.length = N) ∧
    (∀ r ∈ cos15InitialRows k N, ∀ φ ∈ r, φ.vars.length ≤ 1) ∧
    (∀ r ∈ cos15InitialRows k N, ∀ φ ∈ r, ∀ v ∈ φ.vars, v < k * N) ∧
    ((cos15InitialRows k N).map (evalBits (encodeMat x))).sum = additionSum x := by
  refine ⟨by simp [cos15InitialRows], ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [cos15InitialRows, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨_, _, rfl⟩
    simp
  · intro r hr φ hφ
    simp only [cos15InitialRows, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨_, _, rfl⟩
    simp only [List.mem_map, List.mem_range] at hφ
    rcases hφ with ⟨_, _, rfl⟩
    simp [LocalFormula.vars]
  · intro r hr φ hφ v hv
    simp only [cos15InitialRows, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨a, ha, rfl⟩
    simp only [List.mem_map, List.mem_range] at hφ
    rcases hφ with ⟨b, hb, rfl⟩
    simp only [LocalFormula.vars, List.mem_singleton] at hv
    subst hv
    have hlt : a * N + (N - 1 - b) < (a + 1) * N := by rw [Nat.succ_mul]; omega
    exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right N ha)
  · have hadd : additionSum x =
        ∑ a : Fin k, ∑ j : Fin N, 2 ^ (N - 1 - j.val) * (if x a j then 1 else 0) := by
      unfold additionSum; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hadd]
    have hsum : ((cos15InitialRows k N).map (evalBits (encodeMat x))).sum =
        ∑ a : Fin k, ∑ b : Fin N, 2 ^ b.val * (if x a ⟨N - 1 - b.val, by omega⟩ then 1 else 0) := by
      have hsum_range : ∀ (m : Nat) (f : Nat → Nat),
          ((List.range m).map f).sum = ∑ i : Fin m, f i.val := by
        intro m f; induction m with
        | zero => rfl
        | succ m ih =>
            rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
            simp
      dsimp only [cos15InitialRows]
      rw [List.map_map, hsum_range]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [Function.comp_def, evalBits]
      have hl : ((List.range N).map fun b => LocalFormula.var (a.val * N + (N - 1 - b))).length = N := by
        simp
      have hre : ∀ (m : Nat) (l : List LocalFormula) (hm : l.length = m),
          (∑ j : Fin l.length, 2 ^ j.val * (if (l[j]).eval (encodeMat x) then 1 else 0)) =
          ∑ b : Fin m, 2 ^ b.val * (if (l[b.val]'(hm ▸ b.isLt)).eval (encodeMat x) then 1 else 0) := by
        intro m l hm; subst hm; rfl
      rw [hre N _ hl]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [List.getElem_map, List.getElem_range, LocalFormula.eval, LocalFormula.evalEnv]
      rw [lookup_encodeMat x a ⟨N - 1 - b.val, by omega⟩]
    rw [hsum]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_bij (fun b _ => (⟨N - 1 - b.val, by omega⟩ : Fin N))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro b₁ _ b₂ _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
    · intro j _; refine ⟨⟨N - 1 - j.val, by omega⟩, Finset.mem_univ _, ?_⟩; ext; dsimp; omega
    · intro b _
      have hb := b.isLt
      rw [show N - 1 - (⟨N - 1 - b.val, by omega⟩ : Fin N).val = b.val by dsimp; omega]

/-! ## Section 2: Repaired `Event B` (`[COS15-E1]`) & Exact Carry Characterization -/

/-- **COS15 §4.1 Event A (`y ≥ 2^N ∨ z ≥ 2^N` within carry-save bit window `[N, N + r)`):** -/
def eventA (N r y z : Nat) : Bool :=
  (List.range r).any fun t => y.testBit (N + t) || z.testBit (N + t)

/-- **COS15 §4.1 Literal Paper Event B (`[COS15-E1]` bug):** sums `j ∈ {1 .. N - 1}` and omits `j = 0`,
wrongly evaluating to `false` on `y = 2^N - 1, z = 1` (`eventA ∨ eventB_paperLiteral = false`). -/
def eventB_paperLiteral (N y z : Nat) : Bool :=
  ((List.range (N - 1)).map (1 + ·)).any fun j =>
    (y.testBit j && z.testBit j) &&
      ((List.range (N - (j + 1))).map (j + 1 + ·)).all fun i => y.testBit i || z.testBit i

/-- **COS15 §4.1 Repaired Event B (`[COS15-E1]`):** sums over all `j ∈ {0 .. N - 1}` so carries
originating at the LSB (`j = 0`) propagate cleanly to position `N`. -/
def eventB (N y z : Nat) : Bool :=
  (List.range N).any fun j =>
    (y.testBit j && z.testBit j) &&
      ((List.range (N - (j + 1))).map (j + 1 + ·)).all fun i => y.testBit i || z.testBit i

/-- **`[COS15-E1]` Explicit Erratum Witness (`N = 4, y = 15, z = 1`):**
`y + z = 16 = 2^4`, `eventA = false`, `eventB_paperLiteral = false`, and repaired `eventB = true`. -/
theorem cos15_e1_event_b_erratum :
    eventA 4 2 15 1 = false ∧
    eventB_paperLiteral 4 15 1 = false ∧
    eventB 4 15 1 = true ∧
    decide (2 ^ 4 ≤ 15 + 1) = true := by
  decide

private theorem testBit_top_iff (k x : Nat) (hx : x < 2 ^ (k + 1)) :
    x.testBit k = true ↔ 2 ^ k ≤ x := by
  induction k generalizing x with
  | zero =>
      have : x = 0 ∨ x = 1 := by omega
      rcases this with rfl | rfl <;> decide
  | succ k ih =>
      have hdiv_lt : x / 2 < 2 ^ (k + 1) := by rw [Nat.pow_succ'] at hx; omega
      have htb : x.testBit (k + 1) = (x / 2).testBit k := by
        simp only [Nat.testBit, Nat.shiftRight_succ, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ k) 2]
      rw [htb, ih (x / 2) hdiv_lt, Nat.pow_succ']
      omega

private theorem any_testBit_range_iff (N r x : Nat) (hx : x < 2 ^ (N + r)) :
    ((List.range r).any fun t => x.testBit (N + t)) = true ↔ 2 ^ N ≤ x := by
  induction r with
  | zero =>
      simp only [List.range_zero, List.any_nil, Bool.false_eq_true, false_iff, not_le]
      simpa using hx
  | succ r ih =>
      rw [List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      by_cases htop : x.testBit (N + r) = true
      · have hge : 2 ^ (N + r) ≤ x := (testBit_top_iff (N + r) x hx).mp htop
        have hN : 2 ^ N ≤ x :=
          le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right N r)) hge
        simp [htop, hN]
      · have hlt : x < 2 ^ (N + r) := by
          by_contra hge
          exact htop ((testBit_top_iff (N + r) x hx).mpr (Nat.not_lt.mp hge))
        simp [Bool.eq_false_iff.mpr htop, ih hlt]

private theorem map_add_range_all (a b : Nat) (p : Nat → Bool) :
    ((List.range (b - a)).map (a + ·)).all p = true ↔ ∀ i, a ≤ i → i < b → p i = true := by
  rw [List.all_eq_true]
  simp only [List.mem_map, List.mem_range]
  refine ⟨fun h i hi1 hi2 => h i ⟨i - a, by omega, by omega⟩, fun h x hx => ?_⟩
  rcases hx with ⟨t, _, rfl⟩
  exact h (a + t) (by omega) (by omega)

private theorem eventB_iff (N y z : Nat) (hy : y < 2 ^ N) (hz : z < 2 ^ N) :
    eventB N y z = true ↔ 2 ^ N ≤ y + z := by
  induction N generalizing y z with
  | zero =>
      have hy0 : y = 0 := by omega
      have hz0 : z = 0 := by omega
      subst hy0; subst hz0
      simp [eventB]
  | succ N ih =>
      have hy_iff : y.testBit N = true ↔ 2 ^ N ≤ y := testBit_top_iff N y hy
      have hz_iff : z.testBit N = true ↔ 2 ^ N ≤ z := testBit_top_iff N z hz
      have hsplit : eventB (N + 1) y z =
          (((y.testBit N && z.testBit N)) ||
            ((y.testBit N || z.testBit N) && eventB N (y % 2 ^ N) (z % 2 ^ N))) := by
        dsimp only [eventB]
        rw [List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
        have htop_i : ((List.range (N + 1 - (N + 1))).map (N + 1 + ·)).all
            (fun i => y.testBit i || z.testBit i) = true := by simp
        rw [htop_i, Bool.and_true, Bool.or_comm]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, map_add_range_all]
        constructor
        · rintro ⟨j, hj, ⟨hyj, hzj⟩, hall⟩
          refine ⟨hall N (by omega) (by omega), j, hj, ⟨?_, ?_⟩, fun i hi1 hi2 => ?_⟩
          · rwa [Nat.testBit_mod_two_pow, decide_eq_true hj]
          · rwa [Nat.testBit_mod_two_pow, decide_eq_true hj]
          · rw [Nat.testBit_mod_two_pow, decide_eq_true hi2,
              Nat.testBit_mod_two_pow, decide_eq_true hi2]
            exact hall i hi1 (by omega)
        · rintro ⟨hNbit, j, hj, ⟨hyj, hzj⟩, hall⟩
          rw [Nat.testBit_mod_two_pow, decide_eq_true hj] at hyj
          rw [Nat.testBit_mod_two_pow, decide_eq_true hj] at hzj
          refine ⟨j, hj, ⟨hyj, hzj⟩, fun i hi1 hi2 => ?_⟩
          by_cases hiN : i = N
          · subst hiN; exact hNbit
          · have hres := hall i hi1 (by omega)
            rwa [Nat.testBit_mod_two_pow, decide_eq_true (by omega),
              Nat.testBit_mod_two_pow, decide_eq_true (by omega)] at hres
      rw [hsplit]
      cases hyb : y.testBit N <;> cases hzb : z.testBit N
      · have hyN : y < 2 ^ N := Nat.lt_of_not_ge (fun h => by simp [hy_iff.mpr h] at hyb)
        have hzN : z < 2 ^ N := Nat.lt_of_not_ge (fun h => by simp [hz_iff.mpr h] at hzb)
        simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, false_iff, not_le]
        rw [Nat.pow_succ']; omega
      · have hyN : y < 2 ^ N := Nat.lt_of_not_ge (fun h => by simp [hy_iff.mpr h] at hyb)
        have hzN : 2 ^ N ≤ z := hz_iff.mp hzb
        have hmods : y % 2 ^ N = y ∧ z % 2 ^ N = z - 2 ^ N := by
          refine ⟨Nat.mod_eq_of_lt hyN, ?_⟩
          have hz_lt : z - 2 ^ N < 2 ^ N := by rw [Nat.pow_succ'] at hz; omega
          have hz_eq : z = 2 ^ N + (z - 2 ^ N) := by omega
          conv_lhs => rw [hz_eq]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hz_lt]
        simp only [Bool.false_and, Bool.false_or, Bool.true_and,
          ih _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
            (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
        rw [hmods.1, hmods.2, Nat.pow_succ']
        omega
      · have hyN : 2 ^ N ≤ y := hy_iff.mp hyb
        have hzN : z < 2 ^ N := Nat.lt_of_not_ge (fun h => by simp [hz_iff.mpr h] at hzb)
        have hmods : y % 2 ^ N = y - 2 ^ N ∧ z % 2 ^ N = z := by
          refine ⟨?_, Nat.mod_eq_of_lt hzN⟩
          have hy_lt : y - 2 ^ N < 2 ^ N := by rw [Nat.pow_succ'] at hy; omega
          have hy_eq : y = 2 ^ N + (y - 2 ^ N) := by omega
          conv_lhs => rw [hy_eq]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hy_lt]
        simp only [Bool.and_false, Bool.true_or, Bool.true_and, Bool.false_or,
          ih _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
            (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
        rw [hmods.1, hmods.2, Nat.pow_succ']
        omega
      · have hyN : 2 ^ N ≤ y := hy_iff.mp hyb
        have hzN : 2 ^ N ≤ z := hz_iff.mp hzb
        simp only [Bool.and_self, Bool.true_or, true_iff]
        rw [Nat.pow_succ']; omega

/-- **Exact Repaired Two-Row Carry-Save Threshold Characterization:**
For any `y, z < 2 ^ (N + r)`, `eventA N r y z || eventB N y z = decide (2 ^ N ≤ y + z)`. -/
theorem cos15_eventAB_iff (N r y z : Nat) (hy : y < 2 ^ (N + r)) (hz : z < 2 ^ (N + r)) :
    (eventA N r y z || eventB N y z) = decide (2 ^ N ≤ y + z) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true, decide_eq_true_eq]
  have hAy : ((List.range r).any fun t => y.testBit (N + t)) = true ↔ 2 ^ N ≤ y :=
    any_testBit_range_iff N r y hy
  have hAz : ((List.range r).any fun t => z.testBit (N + t)) = true ↔ 2 ^ N ≤ z :=
    any_testBit_range_iff N r z hz
  have hA_iff : eventA N r y z = true ↔ 2 ^ N ≤ y ∨ 2 ^ N ≤ z := by
    dsimp only [eventA]
    rw [List.any_eq_true]
    constructor
    · rintro ⟨t, ht, h⟩
      rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
      · exact Or.inl (hAy.mp (List.any_eq_true.mpr ⟨t, ht, h1⟩))
      · exact Or.inr (hAz.mp (List.any_eq_true.mpr ⟨t, ht, h2⟩))
    · intro h
      rcases h with h1 | h2
      · obtain ⟨t, ht, h1'⟩ := List.any_eq_true.mp (hAy.mpr h1)
        exact ⟨t, ht, by simp [h1']⟩
      · obtain ⟨t, ht, h2'⟩ := List.any_eq_true.mp (hAz.mpr h2)
        exact ⟨t, ht, by simp [h2']⟩
  by_cases hA : eventA N r y z = true
  · have hge := hA_iff.mp hA
    refine ⟨fun _ => by rcases hge with h | h <;> omega, fun _ => Or.inl hA⟩
  · have hyN : y < 2 ^ N := Nat.lt_of_not_ge (fun h => hA (hA_iff.mpr (Or.inl h)))
    have hzN : z < 2 ^ N := Nat.lt_of_not_ge (fun h => hA (hA_iff.mpr (Or.inr h)))
    simp only [hA, Bool.false_eq_true, false_or]
    exact eventB_iff N y z hyN hzN

/-! ## Section 3: CNF-of-Localities Depth-3 Compiler (`Lemma 4.1`) -/

/-- Decodes bitmask `mask` along variable list `vs` into an environment `Nat → Bool`. -/
def listMaskEnv : List Nat → Nat → Nat → Bool
  | [], _, _ => false
  | u :: vs', mask, v => if v == u then mask.testBit 0 else listMaskEnv vs' (mask / 2) v

/-- Encodes environment `ρ : Nat → Bool` along variable list `vs` as a bitmask `< 2 ^ vs.length`. -/
def envToMask (vs : List Nat) (ρ : Nat → Bool) : Nat :=
  match vs with
  | [] => 0
  | u :: vs' => (if ρ u then 1 else 0) + 2 * envToMask vs' ρ

private theorem envToMask_lt (vs : List Nat) (ρ : Nat → Bool) :
    envToMask vs ρ < 2 ^ vs.length := by
  induction vs with
  | nil => simp [envToMask]
  | cons u vs' ih =>
      dsimp only [envToMask, List.length_cons]
      rw [Nat.pow_succ']
      cases ρ u <;> simp <;> omega

private theorem listMaskEnv_envToMask (vs : List Nat) (ρ : Nat → Bool) :
    ∀ v ∈ vs, listMaskEnv vs (envToMask vs ρ) v = ρ v := by
  induction vs with
  | nil => intro v hv; simp at hv
  | cons u vs' ih =>
      intro v hv
      dsimp only [listMaskEnv, envToMask]
      by_cases hvu : v = u
      · subst hvu
        simp only [beq_self_eq_true, ↓reduceIte]
        have htb : ∀ (a : Bool) (b : Nat), ((if a then 1 else 0) + 2 * b).testBit 0 = a := by
          intro a b; cases a <;> simp [Nat.testBit_zero]
        exact htb (ρ v) _
      · have hne : (v == u) = false := beq_false_of_ne hvu
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hmem : v ∈ vs' := (List.mem_cons.mp hv).resolve_left hvu
        have hdiv : ((if ρ u then 1 else 0) + 2 * envToMask vs' ρ) / 2 = envToMask vs' ρ := by
          cases ρ u with
          | false => simp
          | true => simp; omega
        rw [hdiv]
        exact ih v hmem

/-- Emits input literal indices (`< 2 * vc`) for a single CNF clause falsified by `(vs, mask)`. -/
def clauseLits (vc : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | u :: vs', mask => (if mask.testBit 0 then vc + u else u) :: clauseLits vc vs' (mask / 2)

private theorem clauseLits_lt (vc : Nat) (vs : List Nat) (mask : Nat)
    (hvs : ∀ u ∈ vs, u < vc) : ∀ s ∈ clauseLits vc vs mask, s < 2 * vc := by
  induction vs generalizing mask with
  | nil => intro s hs; simp [clauseLits] at hs
  | cons u vs' ih =>
      intro s hs
      simp only [clauseLits, List.mem_cons] at hs
      have hu := hvs u (by simp)
      rcases hs with rfl | hrest
      · split_ifs <;> omega
      · exact ih (mask / 2) (fun w hw => hvs w (by simp [hw])) s hrest

private theorem clauseLits_false_implies (vc : Nat) (x : Word) (pre : List Bool)
    (hpre_pos : ∀ u < vc, OracleCircuit.lookup pre u = OracleCircuit.lookup x u)
    (hpre_neg : ∀ u < vc, OracleCircuit.lookup pre (vc + u) = !(OracleCircuit.lookup x u)) :
    ∀ (vs : List Nat) (mask : Nat), (∀ u ∈ vs, u < vc) →
      (clauseLits vc vs mask).any (OracleCircuit.lookup pre) = false →
      ∀ v ∈ vs, listMaskEnv vs mask v = OracleCircuit.lookup x v := by
  intro vs
  induction vs with
  | nil => intro mask _ _ v hv; simp at hv
  | cons u vs' ih =>
      intro mask hvs hany v hv
      have hu := hvs u (by simp)
      have hvs' : ∀ w ∈ vs', w < vc := fun w hw => hvs w (by simp [hw])
      simp only [clauseLits, List.any_cons, Bool.or_eq_false_iff] at hany
      have htb : mask.testBit 0 = OracleCircuit.lookup x u := by
        cases hmb : mask.testBit 0
        · simp [hmb, hpre_pos u hu] at hany; exact hany.1.symm
        · simp [hmb, hpre_neg u hu] at hany
          cases hx : OracleCircuit.lookup x u <;> simp [hx] at hany
          rfl
      dsimp only [listMaskEnv]
      by_cases hvu : v = u
      · subst hvu; simp [htb]
      · simp only [beq_false_of_ne hvu, Bool.false_eq_true, ↓reduceIte]
        exact ih (mask / 2) hvs' hany.2 v ((List.mem_cons.mp hv).resolve_left hvu)

private theorem clauseLits_envToMask_false (vc : Nat) (x : Word) (pre : List Bool)
    (hpre_pos : ∀ u < vc, OracleCircuit.lookup pre u = OracleCircuit.lookup x u)
    (hpre_neg : ∀ u < vc, OracleCircuit.lookup pre (vc + u) = !(OracleCircuit.lookup x u)) :
    ∀ (vs : List Nat), (∀ u ∈ vs, u < vc) →
      (clauseLits vc vs (envToMask vs (OracleCircuit.lookup x))).any
        (OracleCircuit.lookup pre) = false := by
  intro vs
  induction vs with
  | nil => intro _; rfl
  | cons u vs' ih =>
      intro hvs
      have hu := hvs u (by simp)
      have hvs' : ∀ w ∈ vs', w < vc := fun w hw => hvs w (by simp [hw])
      dsimp only [envToMask, clauseLits]
      have htb : ((if OracleCircuit.lookup x u then 1 else 0) +
          2 * envToMask vs' (OracleCircuit.lookup x)).testBit 0 = OracleCircuit.lookup x u := by
        cases OracleCircuit.lookup x u <;> simp [Nat.testBit_zero]
      have hdiv : ((if OracleCircuit.lookup x u then 1 else 0) +
          2 * envToMask vs' (OracleCircuit.lookup x)) / 2 =
          envToMask vs' (OracleCircuit.lookup x) := by
        cases OracleCircuit.lookup x u with
        | false => simp
        | true => simp; omega
      rw [List.any_cons, htb, hdiv, ih hvs', Bool.or_false]
      cases hx : OracleCircuit.lookup x u <;> simp [hpre_pos u hu, hpre_neg u hu, hx]

/-- Emits depth-`1` CNF `.orGate` clauses over literal wires `< 2 * vc` for `LocalFormula` `φ`. -/
def compileCNFClauses (vc : Nat) (φ : LocalFormula) : List ACC0GateOp :=
  ((List.range (2 ^ φ.vars.length)).filter fun mask =>
    !(φ.evalEnv (listMaskEnv φ.vars mask))).map fun mask =>
      .orGate (clauseLits vc φ.vars mask)

private theorem compileCNFClauses_spec (vc : Nat) (φ : LocalFormula)
    (hvc : ∀ v ∈ φ.vars, v < vc) :
    (compileCNFClauses vc φ).length ≤ 2 ^ φ.vars.length ∧
    (∀ g ∈ compileCNFClauses vc φ,
      acc0GateIsPure g = true ∧
      ∃ lits, g = .orGate lits ∧ ∀ s ∈ lits, s < 2 * vc) ∧
    (∀ (x : Word) (pre : List Bool),
      (∀ u < vc, OracleCircuit.lookup pre u = OracleCircuit.lookup x u) →
      (∀ u < vc, OracleCircuit.lookup pre (vc + u) = !(OracleCircuit.lookup x u)) →
      ((compileCNFClauses vc φ).all (fun g => g.eval 2 x pre) = true ↔ φ.eval x = true)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [compileCNFClauses, List.length_map]
    exact le_trans (List.length_filter_le _ _) (by simp)
  · intro g hg
    simp only [compileCNFClauses, List.mem_map, List.mem_filter, List.mem_range] at hg
    rcases hg with ⟨mask, _, rfl⟩
    exact ⟨rfl, clauseLits vc φ.vars mask, rfl, clauseLits_lt vc φ.vars mask hvc⟩
  · intro x pre hpos hneg
    rw [List.all_eq_true]
    constructor
    · intro hall
      set m0 := envToMask φ.vars (OracleCircuit.lookup x)
      have hm0_lt : m0 < 2 ^ φ.vars.length := envToMask_lt φ.vars (OracleCircuit.lookup x)
      by_contra hf
      have hf' : φ.eval x = false := Bool.eq_false_iff.mpr hf
      have henv_f : φ.evalEnv (listMaskEnv φ.vars m0) = false := by
        rw [← hf']
        exact LocalFormula.evalEnv_congr φ _ _
          (listMaskEnv_envToMask φ.vars (OracleCircuit.lookup x))
      have hmem : ACC0GateOp.orGate (clauseLits vc φ.vars m0) ∈ compileCNFClauses vc φ := by
        simp only [compileCNFClauses, List.mem_map, List.mem_filter, List.mem_range]
        exact ⟨m0, ⟨hm0_lt, by simp [henv_f]⟩, rfl⟩
      have hev := hall _ hmem
      simp only [ACC0GateOp.eval] at hev
      have hfalse := clauseLits_envToMask_false vc x pre hpos hneg φ.vars hvc
      rw [hfalse] at hev
      cases hev
    · intro htrue g hg
      simp only [compileCNFClauses, List.mem_map, List.mem_filter, List.mem_range] at hg
      rcases hg with ⟨mask, hflt, rfl⟩
      by_contra hbad
      have hbf : (clauseLits vc φ.vars mask).any (OracleCircuit.lookup pre) = false :=
        Bool.eq_false_iff.mpr hbad
      have hagree := clauseLits_false_implies vc x pre hpos hneg φ.vars mask hvc hbf
      have heq := LocalFormula.evalEnv_congr φ _ _ hagree
      have hflt' : φ.evalEnv (listMaskEnv φ.vars mask) = false := by simpa using hflt.2
      rw [heq] at hflt'
      exact Bool.false_ne_true (hflt'.symm.trans htrue)

/-- Depth-`0` literal preamble gates (`x_0 .. x_{vc-1}` and `!x_0 .. !x_{vc-1}`). -/
def preambleGates (vc : Nat) : List ACC0GateOp :=
  ((List.range vc).map .input) ++ ((List.range vc).map .neg)

/-- Emits one depth-`2` `.andGate` per chunk length in `lens` starting at clause offset `off`. -/
def makeAndGates (off : Nat) : List Nat → List ACC0GateOp
  | [] => []
  | len :: lens => .andGate ((List.range len).map (off + ·)) :: makeAndGates (off + len) lens

/-- Compiles a disjunction of conjunctions of local formulas `D` into a pure depth-`≤ 3`
`ACC0Circuit 2` over `vc` input variables. -/
def compileDNFofLocal (vc : Nat) (D : List (List LocalFormula)) : ACC0Circuit 2 :=
  let pre := preambleGates vc
  let chunks := D.map fun fs => (fs.map (compileCNFClauses vc)).flatten
  let clauses := chunks.flatten
  let ands := makeAndGates (2 * vc) (chunks.map List.length)
  let outGate := ACC0GateOp.orGate ((List.range D.length).map fun i => 2 * vc + clauses.length + i)
  { varCount := vc
    gates := pre ++ clauses ++ ands ++ [outGate]
    output := 2 * vc + clauses.length + D.length }

private theorem acc0EvalGates_length (m : Nat) (x : Word) (gs : List ACC0GateOp)
    (prev : List Bool) :
    (acc0EvalGates m x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [acc0EvalGates]
  | cons g gs ih =>
      unfold acc0EvalGates at ih ⊢
      simp only [List.foldl_cons]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem acc0EvalGates_append (m : Nat) (x : Word) (gs₁ gs₂ : List ACC0GateOp)
    (prev : List Bool) :
    acc0EvalGates m x (gs₁ ++ gs₂) prev =
      acc0EvalGates m x gs₂ (acc0EvalGates m x gs₁ prev) := by
  simp [acc0EvalGates, List.foldl_append]

private theorem acc0EvalGates_prefix (m : Nat) (x : Word) (gs : List ACC0GateOp)
    (prev : List Bool) (i : Nat) (hi : i < prev.length) :
    OracleCircuit.lookup (acc0EvalGates m x gs prev) i = OracleCircuit.lookup prev i := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      unfold acc0EvalGates at ih ⊢
      simp only [List.foldl_cons]
      have hi' : i < (prev ++ [g.eval m x prev]).length := by simp; omega
      rw [ih _ hi', OracleCircuit.lookup, OracleCircuit.lookup, List.getElem?_append_left hi]

private theorem acc0GateOp_eval_append (m vc : Nat) (x : Word) (g : ACC0GateOp)
    (pre ext : List Bool) (hg : g.valid vc pre.length = true) :
    g.eval m x (pre ++ ext) = g.eval m x pre := by
  have hmem : ∀ srcs : List Nat, (∀ s ∈ srcs, s < pre.length) →
      ∀ s ∈ srcs, OracleCircuit.lookup (pre ++ ext) s = OracleCircuit.lookup pre s := by
    intro srcs hs s hsm
    rw [OracleCircuit.lookup, OracleCircuit.lookup, List.getElem?_append_left (hs s hsm)]
  cases g with
  | const _ | input _ => rfl
  | neg s =>
      simp only [ACC0GateOp.valid, decide_eq_true_eq] at hg
      simp only [ACC0GateOp.eval, OracleCircuit.lookup, List.getElem?_append_left hg]
  | andGate srcs =>
      simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg
      simp only [ACC0GateOp.eval]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      exact ⟨fun h s hs => (hmem srcs hg s hs).symm.trans (h s hs),
        fun h s hs => (hmem srcs hg s hs).trans (h s hs)⟩
  | orGate srcs =>
      simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg
      simp only [ACC0GateOp.eval]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, (hmem srcs hg s hs).symm.trans h⟩,
        fun ⟨s, hs, h⟩ => ⟨s, hs, (hmem srcs hg s hs).trans h⟩⟩
  | modGate srcs =>
      simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg
      simp only [ACC0GateOp.eval]
      suffices hflt : srcs.filter (OracleCircuit.lookup (pre ++ ext)) =
          srcs.filter (OracleCircuit.lookup pre) by
        change decide ((srcs.filter (OracleCircuit.lookup (pre ++ ext))).length % m ≠ 0) =
          decide ((srcs.filter (OracleCircuit.lookup pre)).length % m ≠ 0)
        rw [hflt]
      induction srcs with
      | nil => rfl
      | cons a as ihs =>
          have ha := hmem (a :: as) hg a (by simp)
          have ih' := ihs (fun b hb => hg b (by simp [hb]))
          simp only [List.filter_cons, ha]
          cases OracleCircuit.lookup pre a
          · exact ih'
          · exact congrArg (a :: ·) ih'

private theorem acc0EvalGates_static (m vc : Nat) (x : Word) (pre : List Bool) :
    ∀ (gs : List ACC0GateOp) (ext : List Bool),
      (∀ g ∈ gs, g.valid vc pre.length = true) →
      acc0EvalGates m x gs (pre ++ ext) =
        pre ++ ext ++ gs.map (fun g => g.eval m x pre)
  | [], ext, _ => by simp [acc0EvalGates]
  | g :: gs, ext, hgs => by
      unfold acc0EvalGates
      simp only [List.foldl_cons, List.map_cons]
      have hg := hgs g (by simp)
      have hev := acc0GateOp_eval_append m vc x g pre ext hg
      rw [hev, List.append_assoc]
      have ih := acc0EvalGates_static m vc x pre gs (ext ++ [g.eval m x pre])
        (fun g' hg' => hgs g' (by simp [hg']))
      unfold acc0EvalGates at ih
      simpa [List.append_assoc] using ih

private theorem acc0EvalGates_preamble (vc : Nat) (x : Word) :
    let pe := acc0EvalGates 2 x (preambleGates vc) []
    pe.length = 2 * vc ∧
    (∀ u < vc, OracleCircuit.lookup pe u = OracleCircuit.lookup x u) ∧
    (∀ u < vc, OracleCircuit.lookup pe (vc + u) = !(OracleCircuit.lookup x u)) := by
  have hin : ∀ t, acc0EvalGates 2 x ((List.range t).map .input) [] =
      (List.range t).map (OracleCircuit.lookup x) := by
    intro t; induction t with
    | zero => rfl
    | succ t ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, acc0EvalGates_append, ih]
        simp [acc0EvalGates, ACC0GateOp.eval]
  have hneg : ∀ (k : Nat), k ≤ vc → ∀ (pre : List Bool),
      pre.length = vc →
      (∀ u < vc, OracleCircuit.lookup pre u = OracleCircuit.lookup x u) →
      acc0EvalGates 2 x ((List.range k).map .neg) pre =
        pre ++ (List.range k).map (fun u => !(OracleCircuit.lookup x u)) := by
    intro k hk pre hlen hpos
    induction k with
    | zero => simp [acc0EvalGates]
    | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, acc0EvalGates_append,
          ih (Nat.le_of_succ_le hk)]
        simp only [acc0EvalGates, List.foldl_cons, List.foldl_nil, ACC0GateOp.eval,
          List.append_assoc]
        have hlu_k : OracleCircuit.lookup
            (pre ++ (List.range k).map (fun u => !(OracleCircuit.lookup x u))) k =
            OracleCircuit.lookup x k := by
          dsimp only [OracleCircuit.lookup]
          rw [List.getElem?_append_left
            (hlen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)]
          exact hpos k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
        rw [hlu_k, ← List.map_singleton (f := fun u => !(OracleCircuit.lookup x u)),
          ← List.map_append]
  dsimp only [preambleGates]
  rw [acc0EvalGates_append, hin vc]
  have hpe := hneg vc (le_refl vc) ((List.range vc).map (OracleCircuit.lookup x)) (by simp)
    (fun u hu => by simp [OracleCircuit.lookup, hu])
  rw [hpe]
  refine ⟨by simp; omega, fun u hu => ?_, fun u hu => ?_⟩
  · rw [OracleCircuit.lookup, List.getElem?_append_left (by simp; omega),
      List.getElem?_map, List.getElem?_range hu]
    rfl
  · rw [OracleCircuit.lookup, List.getElem?_append_right (by simp)]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
    rw [List.getElem?_map, List.getElem?_range hu]
    rfl

private theorem acc0Depths_append (gs₁ gs₂ : List ACC0GateOp) :
    acc0Depths (gs₁ ++ gs₂) =
      gs₂.foldl (fun ds g => ds ++ [acc0GateDepth ds g]) (acc0Depths gs₁) := by
  simp [acc0Depths, List.foldl_append]

private theorem acc0Depths_fold_max_le (ds : List Nat) (d : Nat)
    (h : ∀ x ∈ ds, x ≤ d) : ds.foldl max 0 ≤ d := by
  suffices hgen : ∀ (l : List Nat) (init : Nat),
      init ≤ d → (∀ x ∈ l, x ≤ d) → l.foldl max init ≤ d from
    hgen ds 0 (Nat.zero_le d) h
  intro l
  induction l with
  | nil => intro init hi _; exact hi
  | cons a l ih =>
      intro init hi hl
      rw [List.foldl_cons]
      exact ih _ (max_le hi (hl a (by simp))) (fun x hx => hl x (by simp [hx]))

private theorem acc0Depths_preamble (vc : Nat) :
    (acc0Depths (preambleGates vc)).length = 2 * vc ∧
    ∀ x ∈ acc0Depths (preambleGates vc), x = 0 := by
  have hfold : ∀ (gs : List ACC0GateOp) (ds : List Nat),
      (∀ g ∈ gs, match g with | .input _ | .neg _ => True | _ => False) →
      (∀ x ∈ ds, x = 0) →
      (gs.foldl (fun d g => d ++ [acc0GateDepth d g]) ds).length = ds.length + gs.length ∧
      ∀ x ∈ gs.foldl (fun d g => d ++ [acc0GateDepth d g]) ds, x = 0 := by
    intro gs
    induction gs with
    | nil => intro ds _ hds; exact ⟨rfl, hds⟩
    | cons g gs ih =>
        intro ds hgs hds
        rw [List.foldl_cons]
        have hg0 := hgs g (by simp)
        have hd0 : acc0GateDepth ds g = 0 := by
          cases g with
          | input _ => rfl
          | neg s =>
              dsimp only [acc0GateDepth]
              rw [List.getD_eq_getElem?_getD]
              cases he : ds[s]? with
              | none => rfl
              | some v => exact hds v (List.mem_of_getElem? he)
          | const _ | andGate _ | orGate _ | modGate _ => cases hg0
        have ih1 := ih (ds ++ [acc0GateDepth ds g]) (fun g' hg' => hgs g' (by simp [hg']))
          fun y hy => by
            simp only [List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | rfl; exact hds y hy; exact hd0
        refine ⟨?_, ih1.2⟩
        rw [ih1.1, List.length_append, List.length_singleton, List.length_cons]
        omega
  have hpre := hfold (preambleGates vc) [] (fun g hg => by
    simp only [preambleGates, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial) (by simp)
  simpa [acc0Depths, preambleGates, Nat.two_mul] using hpre

private theorem acc0Depths_orGates_le_one (vc : Nat) :
    ∀ (gs : List ACC0GateOp) (ds : List Nat),
      (∀ g ∈ gs, ∃ lits, g = .orGate lits ∧ ∀ s ∈ lits, s < 2 * vc) →
      2 * vc ≤ ds.length →
      (∀ i < 2 * vc, ds.getD i 0 = 0) →
      (∀ x ∈ ds, x ≤ 1) →
      (gs.foldl (fun d g => d ++ [acc0GateDepth d g]) ds).length = ds.length + gs.length ∧
      ∀ x ∈ gs.foldl (fun d g => d ++ [acc0GateDepth d g]) ds, x ≤ 1
  | [], ds, _, _, _, h1 => ⟨rfl, h1⟩
  | g :: gs, ds, hgs, hlen, h0, h1 => by
      obtain ⟨lits, rfl, hlits⟩ := hgs g (by simp)
      have hmax0 : lits.foldl (fun acc s => max acc (ds.getD s 0)) 0 = 0 := by
        suffices h : ∀ (l : List Nat) (init : Nat), init = 0 → (∀ s ∈ l, ds.getD s 0 = 0) →
            l.foldl (fun acc s => max acc (ds.getD s 0)) init = 0 from
          h lits 0 rfl (fun s hs => h0 s (hlits s hs))
        intro l; induction l with
        | nil => intro init hi _; exact hi
        | cons a l ihl =>
            intro init hi hl
            rw [List.foldl_cons, hi, hl a (by simp), max_self]
            exact ihl 0 rfl (fun s hs => hl s (by simp [hs]))
      have hdep : acc0GateDepth ds (.orGate lits) = 1 := by
        simp only [acc0GateDepth, hmax0]
      rw [List.foldl_cons]
      have ih := acc0Depths_orGates_le_one vc gs (ds ++ [acc0GateDepth ds (.orGate lits)])
        (fun g' hg' => hgs g' (by simp [hg'])) (by simp; omega)
        (fun i hi => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (lt_of_lt_of_le hi hlen),
            ← List.getD_eq_getElem?_getD]
          exact h0 i hi)
        (fun y hy => by
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl; exact h1 y hy; omega)
      refine ⟨?_, ih.2⟩
      rw [ih.1, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem acc0Depths_andGates_le_two (bound : Nat) :
    ∀ (gs : List ACC0GateOp) (ds : List Nat),
      (∀ g ∈ gs, ∃ srcs, g = .andGate srcs ∧ ∀ s ∈ srcs, s < bound) →
      bound ≤ ds.length →
      (∀ i < bound, ds.getD i 0 ≤ 1) →
      (∀ x ∈ ds, x ≤ 2) →
      (gs.foldl (fun d g => d ++ [acc0GateDepth d g]) ds).length = ds.length + gs.length ∧
      ∀ x ∈ gs.foldl (fun d g => d ++ [acc0GateDepth d g]) ds, x ≤ 2
  | [], ds, _, _, _, h2 => ⟨rfl, h2⟩
  | g :: gs, ds, hgs, hlen, h1, h2 => by
      obtain ⟨srcs, rfl, hsrcs⟩ := hgs g (by simp)
      have hmax1 : srcs.foldl (fun acc s => max acc (ds.getD s 0)) 0 ≤ 1 := by
        suffices h : ∀ (l : List Nat) (init : Nat), init ≤ 1 → (∀ s ∈ l, ds.getD s 0 ≤ 1) →
            l.foldl (fun acc s => max acc (ds.getD s 0)) init ≤ 1 from
          h srcs 0 (Nat.zero_le 1) (fun s hs => h1 s (hsrcs s hs))
        intro l; induction l with
        | nil => intro init hi _; exact hi
        | cons a l ihl =>
            intro init hi hl
            rw [List.foldl_cons]
            exact ihl _ (max_le hi (hl a (by simp))) (fun s hs => hl s (by simp [hs]))
      have hdep : acc0GateDepth ds (.andGate srcs) ≤ 2 := by
        dsimp only [acc0GateDepth]; omega
      rw [List.foldl_cons]
      have ih := acc0Depths_andGates_le_two bound gs (ds ++ [acc0GateDepth ds (.andGate srcs)])
        (fun g' hg' => hgs g' (by simp [hg'])) (by simp; omega)
        (fun i hi => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (lt_of_lt_of_le hi hlen),
            ← List.getD_eq_getElem?_getD]
          exact h1 i hi)
        (fun y hy => by
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl; exact h2 y hy; exact hdep)
      refine ⟨?_, ih.2⟩
      rw [ih.1, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem makeAndGates_length (off : Nat) (lens : List Nat) :
    (makeAndGates off lens).length = lens.length := by
  induction lens generalizing off with
  | nil => rfl
  | cons len lens ih => simp [makeAndGates, ih]

private theorem makeAndGates_srcs_lt :
    ∀ (off : Nat) (lens : List Nat) (g : ACC0GateOp),
      g ∈ makeAndGates off lens → ∃ srcs, g = .andGate srcs ∧ ∀ s ∈ srcs, s < off + lens.sum
  | _, [], _, hg => by simp [makeAndGates] at hg
  | off, len :: lens, g, hg => by
      simp only [makeAndGates, List.mem_cons] at hg
      rcases hg with rfl | hg'
      · refine ⟨(List.range len).map (off + ·), rfl, ?_⟩
        rintro s hs
        simp only [List.mem_map, List.mem_range] at hs
        rcases hs with ⟨t, ht, rfl⟩
        simp only [List.sum_cons]; omega
      · obtain ⟨srcs, rfl, hs⟩ := makeAndGates_srcs_lt (off + len) lens g hg'
        refine ⟨srcs, rfl, fun s hsm => ?_⟩
        have := hs s hsm
        simp only [List.sum_cons] at *; omega

private theorem makeAndGates_eval (x : Word) (preEval clEval : List Bool) :
    ∀ (off : Nat) (chunks : List (List ACC0GateOp)),
      (∀ k (hk : k < chunks.flatten.length),
        OracleCircuit.lookup clEval (off + k) =
          (chunks.flatten[k]'hk).eval 2 x preEval) →
      (makeAndGates off (chunks.map List.length)).map (fun g => g.eval 2 x clEval) =
        chunks.map fun ch => ch.all fun g => g.eval 2 x preEval
  | _, [], _ => rfl
  | off, ch :: rest, hlu => by
      simp only [List.map_cons, makeAndGates, List.map_cons]
      congr 1
      · apply Bool.eq_iff_iff.mpr
        change ((List.range ch.length).map (off + ·)).all (OracleCircuit.lookup clEval) = true ↔
            ch.all (fun g => g.eval 2 x preEval) = true
        simp only [List.all_eq_true, List.mem_map, List.mem_range]
        constructor
        · intro h g hg
          obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hg
          rw [← hgk]
          have hflat : k < (ch :: rest).flatten.length := by
            simp only [List.flatten_cons, List.length_append]; omega
          have hget : ch[k]'hk = (ch :: rest).flatten[k]'hflat := by
            simp only [List.flatten_cons, List.getElem_append_left hk]
          rw [hget, ← hlu k hflat]
          exact h (off + k) ⟨k, hk, rfl⟩
        · rintro hall _ ⟨k, hk, rfl⟩
          have hflat : k < (ch :: rest).flatten.length := by
            simp only [List.flatten_cons, List.length_append]; omega
          have hget : (ch :: rest).flatten[k]'hflat = ch[k]'hk := by
            simp only [List.flatten_cons, List.getElem_append_left hk]
          rw [hlu k hflat, hget]
          exact hall (ch[k]'hk) (List.getElem_mem hk)
      · refine makeAndGates_eval x preEval clEval (off + ch.length) rest fun k hk => ?_
        have hflat : ch.length + k < (ch :: rest).flatten.length := by
          simp only [List.flatten_cons, List.length_append]; omega
        have hget : (ch :: rest).flatten[ch.length + k]'hflat = rest.flatten[k]'hk := by
          simp only [List.flatten_cons, List.getElem_append_right (Nat.le_add_right ch.length k)]
          congr 1; omega
        rw [Nat.add_assoc, hlu (ch.length + k) hflat, hget]

private theorem compileDNFofLocal_spec (vc : Nat) (D : List (List LocalFormula))
    (hvc : ∀ fs ∈ D, ∀ φ ∈ fs, ∀ v ∈ φ.vars, v < vc) :
    let C := compileDNFofLocal vc D
    C.WellFormed ∧ C.varCount = vc ∧ C.depth ≤ 3 ∧ acc0CircuitIsPure C ∧
    C.gates.length ≤ 2 * vc +
      (D.map (fun fs => (fs.map fun φ => 2 ^ φ.vars.length).sum + 1)).sum + 1 ∧
    (∀ x, C.eval x = true ↔ ∃ fs ∈ D, ∀ φ ∈ fs, φ.eval x = true) := by
  intro C
  let pre := preambleGates vc
  let chunks := D.map fun fs => (fs.map (compileCNFClauses vc)).flatten
  let clauses := chunks.flatten
  let ands := makeAndGates (2 * vc) (chunks.map List.length)
  let outGate := ACC0GateOp.orGate ((List.range D.length).map fun i => 2 * vc + clauses.length + i)
  have hC_gates : C.gates = pre ++ clauses ++ ands ++ [outGate] := rfl
  have hC_out : C.output = 2 * vc + clauses.length + D.length := rfl
  have hpre_len : pre.length = 2 * vc := by simp [pre, preambleGates]; omega
  have hands_len : ands.length = D.length := by simp [ands, makeAndGates_length, chunks]
  have hlen_total : C.gates.length = 2 * vc + clauses.length + D.length + 1 := by
    rw [hC_gates]
    simp only [List.length_append, List.length_singleton, hpre_len, hands_len]
  have hcl_pure_or : ∀ g ∈ clauses,
      acc0GateIsPure g = true ∧ ∃ lits, g = .orGate lits ∧ ∀ s ∈ lits, s < 2 * vc := by
    intro g hg
    simp only [clauses, chunks, List.mem_flatten, List.mem_map] at hg
    rcases hg with ⟨ch, ⟨fs, hfs, rfl⟩, hg_ch⟩
    simp only [List.mem_flatten, List.mem_map] at hg_ch
    rcases hg_ch with ⟨cl, ⟨φ, hφ, rfl⟩, hg_cl⟩
    exact (compileCNFClauses_spec vc φ (hvc fs hfs φ hφ)).2.1 g hg_cl
  have hwf : C.WellFormed := by
    refine ⟨by rw [hC_out]; omega, fun ⟨i, hi⟩ => ?_⟩
    by_cases hi1 : i < 2 * vc
    · have hi_pre : i < pre.length := by omega
      have hi' : i < (pre ++ clauses ++ ands ++ [outGate]).length := hC_gates ▸ hi
      have hget : C.gates[i]'hi = pre[i]'hi_pre := by
        change (let gs := pre ++ clauses ++ ands ++ [outGate]; gs[i]'hi') = pre[i]'hi_pre
        dsimp only
        rw [List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_left hi_pre]
      rw [hget]
      have hpre_raw : pre = (List.range vc).map .input ++ (List.range vc).map .neg := rfl
      have hi_raw : i < ((List.range vc).map ACC0GateOp.input ++
          (List.range vc).map ACC0GateOp.neg).length := hpre_raw ▸ hi_pre
      change ACC0GateOp.valid C.varCount i
        (let xs := (List.range vc).map ACC0GateOp.input ++ (List.range vc).map ACC0GateOp.neg
         xs[i]'hi_raw) = true
      dsimp only
      by_cases h1 : i < vc
      · rw [List.getElem_append_left (by simpa using h1), List.getElem_map, List.getElem_range]
        dsimp only [C]
        simp only [ACC0GateOp.valid, decide_eq_true_eq]
        exact h1
      · have hlen_in : ((List.range vc).map ACC0GateOp.input).length = vc := by simp
        have hi_ge : ((List.range vc).map ACC0GateOp.input).length ≤ i := by omega
        rw [List.getElem_append_right hi_ge, List.getElem_map, List.getElem_range]
        dsimp only [C]
        simp only [ACC0GateOp.valid, decide_eq_true_eq]
        omega
    · by_cases hi2 : i < 2 * vc + clauses.length
      · have hic : i - 2 * vc < clauses.length := by omega
        have hi' : i < (pre ++ clauses ++ ands ++ [outGate]).length := hC_gates ▸ hi
        have hget : C.gates[i]'hi = clauses[i - 2 * vc]'hic := by
          change (let gs := pre ++ clauses ++ ands ++ [outGate]; gs[i]'hi') =
            clauses[i - 2 * vc]'hic
          dsimp only
          rw [List.getElem_append_left (by simp [List.length_append]; omega),
            List.getElem_append_left (by simp [List.length_append]; omega),
            List.getElem_append_right (by omega)]
          simp only [hpre_len]
        obtain ⟨_, lits, heq, hlits⟩ := hcl_pure_or _ (List.getElem_mem hic)
        rw [hget, heq]
        simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq]
        intro s hs; exact lt_of_lt_of_le (hlits s hs) (by omega)
      · by_cases hi3 : i < 2 * vc + clauses.length + D.length
        · have hia : i - (2 * vc + clauses.length) < ands.length := by omega
          have hi' : i < (pre ++ clauses ++ ands ++ [outGate]).length := hC_gates ▸ hi
          have hget : C.gates[i]'hi = ands[i - (2 * vc + clauses.length)]'hia := by
            change (let gs := pre ++ clauses ++ ands ++ [outGate]; gs[i]'hi') =
              ands[i - (2 * vc + clauses.length)]'hia
            dsimp only
            rw [List.getElem_append_left (by simp [List.length_append]; omega),
              List.getElem_append_right (by simp [List.length_append]; omega)]
            simp only [List.length_append, hpre_len]
          obtain ⟨srcs, heq, hsrcs⟩ := makeAndGates_srcs_lt (2 * vc) (chunks.map List.length)
            _ (List.getElem_mem hia)
          have hsum_eq : (chunks.map List.length).sum = clauses.length := by
            dsimp only [clauses]; rw [← List.length_flatten]
          rw [hget, heq]
          simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq]
          intro s hs; exact lt_of_lt_of_le (hsrcs s hs) (by omega)
        · have hi4 : i = 2 * vc + clauses.length + D.length := by omega
          subst hi4
          have hi' : 2 * vc + clauses.length + D.length <
              (pre ++ clauses ++ ands ++ [outGate]).length := hC_gates ▸ hi
          have hget : C.gates[2 * vc + clauses.length + D.length]'hi = outGate := by
            change (let gs := pre ++ clauses ++ ands ++ [outGate]
              gs[2 * vc + clauses.length + D.length]'hi') = outGate
            dsimp only
            rw [List.getElem_append_right
              (by simp only [List.length_append, hpre_len, hands_len]; omega)]
            simp [List.length_append, hpre_len, hands_len]
          rw [hget]
          simp only [outGate, ACC0GateOp.valid, List.all_eq_true, List.mem_map, List.mem_range,
            decide_eq_true_eq]
          rintro s ⟨t, ht, rfl⟩; omega
  have hpure : acc0CircuitIsPure C := by
    intro g hg
    have hg' : g ∈ pre ++ clauses ++ ands ++ [outGate] := hC_gates ▸ hg
    simp only [List.mem_append, List.mem_singleton] at hg'
    rcases hg' with ((hg' | hg') | hg') | rfl
    · simp only [pre, preambleGates, List.mem_append, List.mem_map] at hg'
      rcases hg' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    · exact (hcl_pure_or g hg').1
    · obtain ⟨srcs, rfl, _⟩ := makeAndGates_srcs_lt (2 * vc) (chunks.map List.length) g hg'; rfl
    · rfl
  have hdepth : C.depth ≤ 3 := by
    have hdep_eq : C.depth = (acc0Depths (pre ++ clauses ++ ands ++ [outGate])).foldl max 0 := by
      dsimp only [ACC0Circuit.depth]; rw [hC_gates]
    rw [hdep_eq]
    refine acc0Depths_fold_max_le _ 3 ?_
    have hpre_ds := acc0Depths_preamble vc
    have hpre_ds_len : (acc0Depths pre).length = 2 * vc := hpre_ds.1
    have hds1 := acc0Depths_orGates_le_one vc clauses (acc0Depths pre)
      (fun g hg => (hcl_pure_or g hg).2) hpre_ds_len.symm.le
      (fun i hi => by
        have hi_p : i < (acc0Depths pre).length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_p, Option.getD_some]
        exact hpre_ds.2 _ (List.getElem_mem hi_p))
      (fun x hx => by rw [hpre_ds.2 x hx]; omega)
    have hds1_len : (acc0Depths (pre ++ clauses)).length = 2 * vc + clauses.length := by
      rw [acc0Depths_append, hds1.1, hpre_ds_len]
    have hds2 := acc0Depths_andGates_le_two (2 * vc + clauses.length) ands
      (acc0Depths (pre ++ clauses))
      (fun g hg => by
        obtain ⟨srcs, rfl, hs⟩ := makeAndGates_srcs_lt (2 * vc) (chunks.map List.length) g hg
        refine ⟨srcs, rfl, fun s hsm => ?_⟩
        have hsum_eq : (chunks.map List.length).sum = clauses.length := by
          dsimp only [clauses]; rw [← List.length_flatten]
        exact hsum_eq ▸ hs s hsm)
      hds1_len.symm.le
      (fun i hi => by
        have hi_c : i < (clauses.foldl (fun ds g => ds ++ [acc0GateDepth ds g])
            (acc0Depths pre)).length := by
          rw [← acc0Depths_append]; omega
        rw [acc0Depths_append, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_c,
          Option.getD_some]
        exact hds1.2 _ (List.getElem_mem hi_c))
      (fun x hx => by
        rw [acc0Depths_append] at hx
        exact le_trans (hds1.2 x hx) (by omega))
    have hacc_steps : acc0Depths (pre ++ clauses ++ ands ++ [outGate]) =
        [outGate].foldl (fun d g => d ++ [acc0GateDepth d g])
          (ands.foldl (fun d g => d ++ [acc0GateDepth d g]) (acc0Depths (pre ++ clauses))) := by
      rw [acc0Depths_append, acc0Depths_append]
    rw [hacc_steps]
    simp only [List.foldl_cons, List.foldl_nil, List.mem_append, List.mem_singleton]
    intro x hx
    rcases hx with hx | rfl
    · exact le_trans (hds2.2 x hx) (by omega)
    · dsimp only [outGate, acc0GateDepth]
      let ds2 := ands.foldl (fun d g => d ++ [acc0GateDepth d g]) (acc0Depths (pre ++ clauses))
      change 1 + (List.map (fun i => 2 * vc + clauses.length + i) (List.range D.length)).foldl
        (fun acc s => max acc (ds2.getD s 0)) 0 ≤ 3
      suffices hfold : ∀ (l : List Nat) (init : Nat), init ≤ 2 →
          (∀ s ∈ l, ds2.getD s 0 ≤ 2) →
          l.foldl (fun acc s => max acc (ds2.getD s 0)) init ≤ 2 by
        have hm := hfold ((List.range D.length).map fun i => 2 * vc + clauses.length + i) 0
          (Nat.zero_le 2) fun s _ => by
          rw [List.getD_eq_getElem?_getD]
          cases he : ds2[s]? with
          | none => simp
          | some v => simpa using hds2.2 v (List.mem_of_getElem? he)
        omega
      intro l; induction l with
      | nil => intro init hi _; exact hi
      | cons a l ihl =>
          intro init hi hl
          rw [List.foldl_cons]
          exact ihl _ (max_le hi (hl a (by simp))) (fun s hs => hl s (by simp [hs]))
  have hsz : C.gates.length ≤ 2 * vc +
      (D.map (fun fs => (fs.map fun φ => 2 ^ φ.vars.length).sum + 1)).sum + 1 := by
    rw [hlen_total]
    have hcl_sum : clauses.length ≤
        (D.map fun fs => (fs.map fun φ => 2 ^ φ.vars.length).sum).sum := by
      dsimp only [clauses, chunks]
      rw [List.length_flatten, List.map_map]
      have hle_map : ∀ (D' : List (List LocalFormula)),
          (∀ fs ∈ D', ∀ φ ∈ fs, ∀ v ∈ φ.vars, v < vc) →
          (D'.map fun fs => ((fs.map (compileCNFClauses vc)).flatten).length).sum ≤
            (D'.map fun fs => (fs.map fun φ => 2 ^ φ.vars.length).sum).sum := by
        intro D'; induction D' with
        | nil => intro _; simp
        | cons fs rest ih =>
            intro hD'
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
            have hfs : ((fs.map (compileCNFClauses vc)).flatten).length ≤
                (fs.map fun φ => 2 ^ φ.vars.length).sum := by
              rw [List.length_flatten, List.map_map]
              have hfs0 := hD' fs (by simp)
              clear hD' ih rest
              induction fs with
              | nil => simp
              | cons φ fs ihf =>
                  simp only [List.map_cons, List.sum_cons, Function.comp_def]
                  exact Nat.add_le_add (compileCNFClauses_spec vc φ (hfs0 φ (by simp))).1
                    (ihf fun ψ hψ => hfs0 ψ (by simp [hψ]))
            exact Nat.add_le_add hfs (ih fun fs' hfs' => hD' fs' (by simp [hfs']))
      exact hle_map D hvc
    have hsplit : (D.map fun fs => (fs.map fun φ => 2 ^ φ.vars.length).sum + 1).sum =
        (D.map fun fs => (fs.map fun φ => 2 ^ φ.vars.length).sum).sum + D.length := by
      clear * -
      induction D with
      | nil => simp
      | cons fs rest ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons, ih]
          omega
    omega
  refine ⟨hwf, rfl, hdepth, hpure, hsz, fun x => ?_⟩
  set pe := acc0EvalGates 2 x pre []
  obtain ⟨hpe_len, hpe_pos, hpe_neg⟩ := acc0EvalGates_preamble vc x
  have hcl_valid : ∀ g ∈ clauses, g.valid vc pe.length = true := by
    intro g hg
    obtain ⟨_, lits, rfl, hlits⟩ := hcl_pure_or g hg
    simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq]
    intro s hs; exact hpe_len ▸ hlits s hs
  have hcl_ev : acc0EvalGates 2 x clauses pe = pe ++ clauses.map (fun g => g.eval 2 x pe) := by
    simpa using acc0EvalGates_static 2 vc x pe clauses [] hcl_valid
  set ce := acc0EvalGates 2 x clauses pe
  have hce_len : ce.length = 2 * vc + clauses.length := by
    dsimp only [ce]; rw [acc0EvalGates_length, hpe_len]
  have hands_valid : ∀ g ∈ ands, g.valid vc ce.length = true := by
    intro g hg
    obtain ⟨srcs, rfl, hsrcs⟩ := makeAndGates_srcs_lt (2 * vc) (chunks.map List.length) g hg
    simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq]
    have hsum_eq : (chunks.map List.length).sum = clauses.length := by
      dsimp only [clauses]; rw [← List.length_flatten]
    intro s hs; exact (hce_len.symm ▸ hsum_eq ▸ hsrcs s hs)
  have hand_ev : acc0EvalGates 2 x ands ce = ce ++ ands.map (fun g => g.eval 2 x ce) := by
    simpa using acc0EvalGates_static 2 vc x ce ands [] hands_valid
  set ae := acc0EvalGates 2 x ands ce
  have hae_len : ae.length = 2 * vc + clauses.length + D.length := by
    dsimp only [ae]; rw [acc0EvalGates_length, hce_len, hands_len]
  have hands_eq : ands.map (fun g => g.eval 2 x ce) =
      chunks.map fun ch => ch.all fun g => g.eval 2 x pe := by
    refine makeAndGates_eval x pe ce (2 * vc) chunks fun k hk => ?_
    have hlt_cl : k < clauses.length := hk
    change OracleCircuit.lookup ce (2 * vc + k) = _
    rw [hcl_ev, OracleCircuit.lookup, List.getElem?_append_right
        (by rw [show pe.length = 2 * vc from hpe_len]; omega),
      hpe_len, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hlt_cl]
    rfl
  have hev_eq : C.eval x =
      OracleCircuit.lookup (acc0EvalGates 2 x (pre ++ clauses ++ ands ++ [outGate]) [])
        (2 * vc + clauses.length + D.length) := by
    dsimp only [ACC0Circuit.eval]; rw [hC_gates, hC_out]
  rw [hev_eq, acc0EvalGates_append, acc0EvalGates_append, acc0EvalGates_append]
  change OracleCircuit.lookup (acc0EvalGates 2 x [outGate] ae)
    (2 * vc + clauses.length + D.length) = true ↔ _
  simp only [acc0EvalGates, List.foldl_cons, List.foldl_nil, OracleCircuit.lookup,
    List.getElem?_append_right (Nat.le_of_eq hae_len), hae_len, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]
  simp only [outGate, ACC0GateOp.eval, List.any_eq_true, List.mem_map, List.mem_range]
  have hae_lu : ∀ i (hi : i < D.length),
      OracleCircuit.lookup ae (2 * vc + clauses.length + i) =
        (chunks[i]'(by simp [chunks, hi])).all fun g => g.eval 2 x pe := by
    intro i hi
    rw [hand_ev, OracleCircuit.lookup, List.getElem?_append_right (by omega),
      hce_len, show 2 * vc + clauses.length + i - (2 * vc + clauses.length) = i by omega,
      hands_eq, List.getElem?_map, List.getElem?_eq_getElem (by simp [chunks, hi])]
    rfl
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, htrue⟩
    rw [hae_lu i hi] at htrue
    refine ⟨D[i]'hi, List.getElem_mem hi, fun φ hφ => ?_⟩
    simp only [chunks, List.getElem_map, List.all_eq_true, List.mem_flatten, List.mem_map] at htrue
    have hcl_ok := (compileCNFClauses_spec vc φ (hvc _ (List.getElem_mem hi) φ hφ)).2.2 x pe
      hpe_pos hpe_neg
    refine hcl_ok.mp (List.all_eq_true.mpr fun g hg => ?_)
    exact htrue g ⟨compileCNFClauses vc φ, ⟨φ, hφ, rfl⟩, hg⟩
  · rintro ⟨fs, hfs, hall⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfs
    refine ⟨2 * vc + clauses.length + i, ⟨i, hi, rfl⟩, ?_⟩
    rw [hae_lu i hi]
    simp only [chunks, List.getElem_map, List.all_eq_true, List.mem_flatten, List.mem_map]
    rintro g ⟨cl, ⟨φ, hφ, rfl⟩, hg⟩
    have hcl_ok := (compileCNFClauses_spec vc φ (hvc _ (List.getElem_mem hi) φ hφ)).2.2 x pe
      hpe_pos hpe_neg
    exact List.all_eq_true.mp (hcl_ok.mpr (hall φ hφ)) g hg

/-- Local CNF-of-localities disjunct family computing `U_{k, N}` via 3-to-2 carry-save + Event A/B. -/
def cos15AdditionDisjuncts (k N : Nat) : List (List LocalFormula) :=
  let r := csPasses k
  let red := csReduce k (cos15InitialRows k N)
  let yVec := red.getD 0 []
  let zVec := red.getD 1 []
  let yF : Nat → LocalFormula := fun i => yVec.getD i (.const false)
  let zF : Nat → LocalFormula := fun i => zVec.getD i (.const false)
  let A_y := (List.range r).map fun t => [yF (N + t)]
  let A_z := (List.range r).map fun t => [zF (N + t)]
  let B_j := (List.range N).map fun j =>
    [.and (yF j) (zF j)] ++ ((List.range (N - (j + 1))).map fun t =>
      .or (yF (j + 1 + t)) (zF (j + 1 + t)))
  A_y ++ A_z ++ B_j

private theorem sum_le_two_rows (w : Word) :
    ∀ (red : List (List LocalFormula)), red.length ≤ 2 →
      (red.map (evalBits w)).sum = evalBits w (red.getD 0 []) + evalBits w (red.getD 1 [])
  | [], _ => by
      have hnil : evalBits w [] = 0 := by
        dsimp only [evalBits]; exact Finset.sum_eq_zero fun j _ => Fin.elim0 j
      simp [hnil]
  | [a], _ => by
      have hnil : evalBits w [] = 0 := by
        dsimp only [evalBits]; exact Finset.sum_eq_zero fun j _ => Fin.elim0 j
      simp [hnil]
  | [a, b], _ => by simp
  | _ :: _ :: _ :: _, h => by simp at h

/-- **COS15 Lemma 4.1 (Depth-3 Pure `AC⁰` Addition Upper Bound):**
Whenever `4 ≤ N`, `k * N ≤ vc`, and `2 * 3 ^ (csPasses k) ≤ Nat.log 2 N`, there exists a
well-formed pure `ACC0Circuit 2` of depth `≤ 3` and gate count `≤ 2 * vc + (2 * N + N^2) * N + 3 * N + 1`
(along with a `.mod3`-free `AC0Circuit` via `acc0CircuitToAC0`) computing `U_{k, N}`. -/
theorem cos15_lemma4_1_depth3_ac0 (k N vc : Nat) (hN : 4 ≤ N) (hvc : k * N ≤ vc)
    (hlog : 2 * 3 ^ (csPasses k) ≤ Nat.log 2 N) :
    let C := compileDNFofLocal vc (cos15AdditionDisjuncts k N)
    let A := acc0CircuitToAC0 C
    C.WellFormed ∧ C.varCount = vc ∧ C.depth ≤ 3 ∧ acc0CircuitIsPure C ∧
    C.gates.length ≤ 2 * vc + (2 * N + N ^ 2) * N + 3 * N + 1 ∧
    A.WellFormed ∧ A.varCount = vc ∧ A.depth ≤ 3 ∧ A.gates.length = C.gates.length ∧
    (∀ g ∈ A.gates, match g with | .mod3 _ => False | _ => True) ∧
    (∀ (w : Word) (x : Mat k N),
      (∀ (i : Fin k) (j : Fin N), OracleCircuit.lookup w (i.val * N + j.val) = x i j) →
      C.eval w = additionThresh k N x ∧ A.eval w = additionThresh k N x) := by
  set D := cos15AdditionDisjuncts k N
  set r := csPasses k
  set red := csReduce k (cos15InitialRows k N)
  have hinit_V : ∀ row ∈ cos15InitialRows k N, ∀ φ ∈ row, φ.vars.length ≤ 1 := by
    intro row hr φ hφ
    simp only [cos15InitialRows, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨_, _, rfl⟩
    simp only [List.mem_map, List.mem_range] at hφ
    rcases hφ with ⟨_, _, rfl⟩
    simp [LocalFormula.vars]
  have hinit_W : ∀ row ∈ cos15InitialRows k N, row.length ≤ N := by
    intro row hr
    simp only [cos15InitialRows, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨_, _, rfl⟩; simp
  have hinit_vc : ∀ row ∈ cos15InitialRows k N, ∀ φ ∈ row, ∀ v ∈ φ.vars, v < vc := by
    intro row hr φ hφ v hv
    simp only [cos15InitialRows, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨a, ha, rfl⟩
    simp only [List.mem_map, List.mem_range] at hφ
    rcases hφ with ⟨b, hb, rfl⟩
    simp only [LocalFormula.vars, List.mem_singleton] at hv; subst hv
    have hlt : a * N + (N - 1 - b) < (a + 1) * N := by rw [Nat.succ_mul]; omega
    exact lt_of_lt_of_le hlt (le_trans (Nat.mul_le_mul_right N ha) hvc)
  have hred := csReduce_spec k (cos15InitialRows k N) N vc (by simp [cos15InitialRows])
    hinit_V hinit_W hinit_vc
  have hyz_mem : ∀ (idx : Nat), red.getD idx [] = [] ∨ red.getD idx [] ∈ red := by
    intro idx
    rw [List.getD_eq_getElem?_getD]
    by_cases hidx : idx < red.length
    · right; rw [List.getElem?_eq_getElem hidx, Option.getD_some]; exact List.getElem_mem hidx
    · left; rw [List.getElem?_eq_none (Nat.not_lt.mp hidx), Option.getD_none]
  have hget_prop : ∀ (idx i : Nat),
      ((red.getD idx []).getD i (.const false)).vars.length ≤ 3 ^ r ∧
      ∀ v ∈ ((red.getD idx []).getD i (.const false)).vars, v < vc := by
    intro idx i
    rcases hyz_mem idx with heq | hmem
    · rw [heq, List.getD_nil]; simp [LocalFormula.vars]
    · rw [List.getD_eq_getElem?_getD]
      by_cases hi : i < (red.getD idx []).length
      · rw [List.getElem?_eq_getElem hi, Option.getD_some]
        exact ⟨hred.2.2.1 _ hmem _ (List.getElem_mem hi),
          hred.2.2.2.2 _ hmem _ (List.getElem_mem hi)⟩
      · rw [List.getElem?_eq_none (Nat.not_lt.mp hi), Option.getD_none]; simp [LocalFormula.vars]
  have hD_vc : ∀ fs ∈ D, ∀ φ ∈ fs, ∀ v ∈ φ.vars, v < vc := by
    intro fs hfs φ hφ v hv
    simp only [D, cos15AdditionDisjuncts, List.mem_append, List.mem_map, List.mem_range] at hfs
    rcases hfs with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨j, _, rfl⟩
    · simp only [List.mem_singleton] at hφ; subst hφ; exact (hget_prop 0 _).2 v hv
    · simp only [List.mem_singleton] at hφ; subst hφ; exact (hget_prop 1 _).2 v hv
    · simp only [List.singleton_append, List.mem_cons, List.mem_map, List.mem_range] at hφ
      rcases hφ with rfl | ⟨t, _, rfl⟩ <;>
        (simp only [LocalFormula.vars, List.mem_append] at hv
         rcases hv with h1 | h2
         · exact (hget_prop 0 _).2 v h1
         · exact (hget_prop 1 _).2 v h2)
  have hD_vars : ∀ fs ∈ D, ∀ φ ∈ fs, φ.vars.length ≤ 2 * 3 ^ r := by
    intro fs hfs φ hφ
    simp only [D, cos15AdditionDisjuncts, List.mem_append, List.mem_map, List.mem_range] at hfs
    rcases hfs with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨j, _, rfl⟩
    · simp only [List.mem_singleton] at hφ; subst hφ
      exact le_trans (hget_prop 0 _).1 (by omega)
    · simp only [List.mem_singleton] at hφ; subst hφ
      exact le_trans (hget_prop 1 _).1 (by omega)
    · simp only [List.singleton_append, List.mem_cons, List.mem_map, List.mem_range] at hφ
      rcases hφ with rfl | ⟨t, _, rfl⟩ <;>
        (simp only [LocalFormula.vars, List.length_append]
         exact Nat.le_trans (Nat.add_le_add (hget_prop 0 _).1 (hget_prop 1 _).1) (by omega))
  have hcomp := compileDNFofLocal_spec vc D hD_vc
  have hA := acc0CircuitToAC0_spec (compileDNFofLocal vc D) hcomp.2.2.2.1
  have h2pow_le : 2 ^ (2 * 3 ^ r) ≤ N :=
    le_trans (Nat.pow_le_pow_right (by decide) hlog) (Nat.pow_log_le_self 2 (by omega))
  have hr_le_N : r ≤ N :=
    le_trans (le_trans Nat.lt_two_pow_self.le
      (by have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) r; omega))
      (le_trans hlog (Nat.log_le_self 2 N))
  have hsz_D : (D.map (fun fs => (fs.map fun φ => 2 ^ φ.vars.length).sum + 1)).sum ≤
      (2 * N + N ^ 2) * N + 3 * N := by
    have hsum_A : ∀ (f : Nat → List LocalFormula),
        (∀ t < r, (f t).length ≤ 1 ∧ ∀ φ ∈ f t, φ.vars.length ≤ 2 * 3 ^ r) →
        (((List.range r).map f).map (fun fs =>
          (fs.map fun φ => 2 ^ φ.vars.length).sum + 1)).sum ≤ r * (N + 1) := by
      intro f hf
      rw [List.map_map]
      have hgen : ∀ m, (∀ t < m, (f t).length ≤ 1 ∧ ∀ φ ∈ f t, φ.vars.length ≤ 2 * 3 ^ r) →
          ((List.range m).map fun t => ((f t).map fun φ => 2 ^ φ.vars.length).sum + 1).sum ≤
            m * (N + 1) := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ih =>
            intro hm
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton]
            have hm' := hm m (Nat.lt_succ_self m)
            have hfs : ((f m).map fun φ => 2 ^ φ.vars.length).sum ≤ N := by
              cases hfm : f m with
              | nil => simp
              | cons φ fs =>
                  rw [hfm, List.length_cons] at hm'
                  have hfs0 : fs = [] := List.eq_nil_of_length_eq_zero (by omega)
                  subst hfs0
                  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
                  exact le_trans (Nat.pow_le_pow_right (by decide)
                    (hm'.2 φ (by simp))) h2pow_le
            have ih1 := ih fun t ht => hm t (Nat.lt_succ_of_lt ht)
            rw [Nat.succ_mul]; omega
      exact hgen r hf
    have hsum_B : (((List.range N).map fun j =>
        [LocalFormula.and (red.getD 0 [] |>.getD j (.const false))
          (red.getD 1 [] |>.getD j (.const false))] ++
        ((List.range (N - (j + 1))).map fun t =>
          LocalFormula.or (red.getD 0 [] |>.getD (j + 1 + t) (.const false))
            (red.getD 1 [] |>.getD (j + 1 + t) (.const false)))).map
        (fun fs => (fs.map fun φ => 2 ^ φ.vars.length).sum + 1)).sum ≤ N * (N * N + 1) := by
      rw [List.map_map]
      have hgen : ∀ m, m ≤ N → ((List.range m).map fun j =>
          ((([LocalFormula.and (red.getD 0 [] |>.getD j (.const false))
              (red.getD 1 [] |>.getD j (.const false))] ++
            ((List.range (N - (j + 1))).map fun t =>
              LocalFormula.or (red.getD 0 [] |>.getD (j + 1 + t) (.const false))
                (red.getD 1 [] |>.getD (j + 1 + t) (.const false)))).map
            fun φ => 2 ^ φ.vars.length).sum + 1)).sum ≤ m * (N * N + 1) := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ih =>
            intro hm
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton]
            have hlen_sum : ∀ (fs : List LocalFormula),
                (∀ φ ∈ fs, φ.vars.length ≤ 2 * 3 ^ r) →
                (fs.map fun φ => 2 ^ φ.vars.length).sum ≤ fs.length * N := by
              intro fs hfs
              induction fs with
              | nil => simp
              | cons φ fs ihf =>
                  simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
                  have h1 : 2 ^ φ.vars.length ≤ N :=
                    le_trans (Nat.pow_le_pow_right (by decide) (hfs φ (by simp))) h2pow_le
                  have h2 := ihf fun ψ hψ => hfs ψ (by simp [hψ])
                  omega
            have hmem_m : ([LocalFormula.and (red.getD 0 [] |>.getD m (.const false))
                (red.getD 1 [] |>.getD m (.const false))] ++
              ((List.range (N - (m + 1))).map fun t =>
                LocalFormula.or (red.getD 0 [] |>.getD (m + 1 + t) (.const false))
                  (red.getD 1 [] |>.getD (m + 1 + t) (.const false)))) ∈ D := by
              simp only [D, cos15AdditionDisjuncts, List.mem_append, List.mem_map, List.mem_range]
              right; exact ⟨m, hm, rfl⟩
            have hle_m := hlen_sum _ (hD_vars _ hmem_m)
            have hflen : ([LocalFormula.and (red.getD 0 [] |>.getD m (.const false))
                (red.getD 1 [] |>.getD m (.const false))] ++
              ((List.range (N - (m + 1))).map fun t =>
                LocalFormula.or (red.getD 0 [] |>.getD (m + 1 + t) (.const false))
                  (red.getD 1 [] |>.getD (m + 1 + t) (.const false)))).length ≤ N := by
              simp; omega
            have hprod : (([LocalFormula.and (red.getD 0 [] |>.getD m (.const false))
                (red.getD 1 [] |>.getD m (.const false))] ++
              ((List.range (N - (m + 1))).map fun t =>
                LocalFormula.or (red.getD 0 [] |>.getD (m + 1 + t) (.const false))
                  (red.getD 1 [] |>.getD (m + 1 + t) (.const false)))).map
                fun φ => 2 ^ φ.vars.length).sum ≤ N * N :=
              le_trans hle_m (Nat.mul_le_mul_right N hflen)
            have ih1 := ih (Nat.le_of_lt hm)
            rw [Nat.succ_mul]; omega
      exact hgen N (le_refl N)
    simp only [D, cos15AdditionDisjuncts, List.map_append, List.sum_append]
    have hA1 := hsum_A (fun t => [red.getD 0 [] |>.getD (N + t) (.const false)]) fun t ht => by
      refine ⟨le_refl 1, fun φ hφ => ?_⟩
      simp only [List.mem_singleton] at hφ; subst hφ
      exact le_trans (hget_prop 0 _).1 (by omega)
    have hA2 := hsum_A (fun t => [red.getD 1 [] |>.getD (N + t) (.const false)]) fun t ht => by
      refine ⟨le_refl 1, fun φ hφ => ?_⟩
      simp only [List.mem_singleton] at hφ; subst hφ
      exact le_trans (hget_prop 1 _).1 (by omega)
    have hrn : r * (N + 1) ≤ N * N + N := by
      calc r * (N + 1) ≤ N * (N + 1) := Nat.mul_le_mul_right (N + 1) hr_le_N
        _ = N * N + N := by ring
    nlinarith [sq N]
  refine ⟨hcomp.1, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2.1, le_trans hcomp.2.2.2.2.1 (by omega),
    hA.1 hcomp.1, hA.2.1.trans hcomp.2.1, hA.2.2.1 ▸ hcomp.2.2.1, hA.2.2.2.1,
    hA.2.2.2.2.2, fun w x hwx => ?_⟩
  have hAC : (acc0CircuitToAC0 (compileDNFofLocal vc D)).eval w =
      (compileDNFofLocal vc D).eval w := hA.2.2.2.2.1 w
  suffices hC : (compileDNFofLocal vc D).eval w = additionThresh k N x from ⟨hC, hAC.trans hC⟩
  apply Bool.eq_iff_iff.mpr
  rw [hcomp.2.2.2.2.2 w]
  have hsum_w : (red.map (evalBits w)).sum = additionSum x := by
    have hrows_agree : ∀ (row : List LocalFormula) (a : Nat) (ha : a < k),
        row = (List.range N).map (fun b => .var (a * N + (N - 1 - b))) →
        evalBits w row = evalBits (encodeMat x) row := by
      intro row a ha hrow
      subst hrow
      unfold evalBits
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Fin.getElem_fin, List.getElem_map, List.getElem_range]
      have hj : N - 1 - b.val < N := by
        have hb := b.isLt; simp only [List.length_map, List.length_range] at hb; omega
      have hb_eq : (LocalFormula.var (a * N + (N - 1 - b.val))).eval w =
          (LocalFormula.var (a * N + (N - 1 - b.val))).eval (encodeMat x) := by
        dsimp only [LocalFormula.eval, LocalFormula.evalEnv]
        rw [hwx ⟨a, ha⟩ ⟨N - 1 - b.val, hj⟩, lookup_encodeMat x ⟨a, ha⟩ ⟨N - 1 - b.val, hj⟩]
      rw [hb_eq]
    have hmap_eq : (cos15InitialRows k N).map (evalBits w) =
        (cos15InitialRows k N).map (evalBits (encodeMat x)) := by
      dsimp only [cos15InitialRows]
      simp only [List.map_map, List.map_inj_left, List.mem_range]
      intro a ha
      exact hrows_agree _ a ha rfl
    rw [hred.2.1 w, hmap_eq, (cos15InitialRows_spec k N x).2.2.2.2]
  set y := evalBits w (red.getD 0 [])
  set z := evalBits w (red.getD 1 [])
  have hy_lt : y < 2 ^ (N + r) := by
    have hlen : (red.getD 0 []).length ≤ N + r := by
      rcases hyz_mem 0 with heq | hmem
      · rw [heq]; simp
      · exact hred.2.2.2.1 _ hmem
    exact lt_of_lt_of_le (evalBits_lt_two_pow w _) (Nat.pow_le_pow_right (by decide) hlen)
  have hz_lt : z < 2 ^ (N + r) := by
    have hlen : (red.getD 1 []).length ≤ N + r := by
      rcases hyz_mem 1 with heq | hmem
      · rw [heq]; simp
      · exact hred.2.2.2.1 _ hmem
    exact lt_of_lt_of_le (evalBits_lt_two_pow w _) (Nat.pow_le_pow_right (by decide) hlen)
  have hyz_sum : y + z = additionSum x := by
    rw [← sum_le_two_rows w red hred.1, hsum_w]
  have hev_iff := cos15_eventAB_iff N r y z hy_lt hz_lt
  rw [hyz_sum] at hev_iff
  change _ ↔ additionThresh k N x = true
  rw [additionThresh, ← hev_iff, Bool.or_eq_true]
  dsimp only [D, cos15AdditionDisjuncts, eventA, eventB]
  simp only [List.mem_append, List.mem_map, List.mem_range, List.any_eq_true,
    map_add_range_all, Bool.or_eq_true, Bool.and_eq_true]
  have hbit_y : ∀ i, y.testBit i = ((red.getD 0 []).getD i (.const false)).eval w :=
    evalBits_testBit w _
  have hbit_z : ∀ i, z.testBit i = ((red.getD 1 []).getD i (.const false)).eval w :=
    evalBits_testBit w _
  constructor
  · rintro ⟨fs, (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨j, hj, rfl⟩, hall⟩
    · left; exact ⟨t, ht, Or.inl (by rw [hbit_y]; exact hall _ (List.mem_singleton.mpr rfl))⟩
    · left; exact ⟨t, ht, Or.inr (by rw [hbit_z]; exact hall _ (List.mem_singleton.mpr rfl))⟩
    · right; refine ⟨j, hj, ⟨?_, ?_⟩, fun i hi1 hi2 => ?_⟩
      · have h0 := hall _ (List.mem_append_left _ (List.mem_singleton.mpr rfl))
        simp only [LocalFormula.eval, LocalFormula.evalEnv, Bool.and_eq_true] at h0
        dsimp only [LocalFormula.eval] at hbit_y
        rw [hbit_y]; exact h0.1
      · have h0 := hall _ (List.mem_append_left _ (List.mem_singleton.mpr rfl))
        simp only [LocalFormula.eval, LocalFormula.evalEnv, Bool.and_eq_true] at h0
        dsimp only [LocalFormula.eval] at hbit_z
        rw [hbit_z]; exact h0.2
      · have hi' : i - (j + 1) < N - (j + 1) := by omega
        have hmem := hall _ (List.mem_append_right _ (List.mem_map.mpr ⟨i - (j + 1),
          List.mem_range.mpr hi', by rw [show j + 1 + (i - (j + 1)) = i by omega]⟩))
        simp only [LocalFormula.eval, LocalFormula.evalEnv, Bool.or_eq_true] at hmem
        dsimp only [LocalFormula.eval] at hbit_y hbit_z
        rcases hmem with hy | hz
        · left; rw [hbit_y]; exact hy
        · right; rw [hbit_z]; exact hz
  · rintro (⟨t, ht, h⟩ | ⟨j, hj, ⟨hyj, hzj⟩, hall⟩)
    · rcases h with hy1 | hz1
      · refine ⟨[red.getD 0 [] |>.getD (N + t) (.const false)], Or.inl (Or.inl ⟨t, ht, rfl⟩), ?_⟩
        intro φ hφ; simp only [List.mem_singleton] at hφ; subst hφ; rw [← hbit_y]; exact hy1
      · refine ⟨[red.getD 1 [] |>.getD (N + t) (.const false)], Or.inl (Or.inr ⟨t, ht, rfl⟩), ?_⟩
        intro φ hφ; simp only [List.mem_singleton] at hφ; subst hφ; rw [← hbit_z]; exact hz1
    · refine ⟨[.and (red.getD 0 [] |>.getD j (.const false)) (red.getD 1 [] |>.getD j (.const false))] ++
          ((List.range (N - (j + 1))).map fun t =>
            .or (red.getD 0 [] |>.getD (j + 1 + t) (.const false))
              (red.getD 1 [] |>.getD (j + 1 + t) (.const false))),
        Or.inr ⟨j, hj, rfl⟩, fun φ hφ => ?_⟩
      simp only [List.singleton_append, List.mem_cons, List.mem_map, List.mem_range] at hφ
      rcases hφ with rfl | ⟨t, ht, rfl⟩
      · simp only [LocalFormula.eval, LocalFormula.evalEnv, Bool.and_eq_true]
        dsimp only [LocalFormula.eval] at hbit_y hbit_z
        exact ⟨by rw [← hbit_y]; exact hyj, by rw [← hbit_z]; exact hzj⟩
      · have hi := hall (j + 1 + t) (by omega) (by omega)
        simp only [LocalFormula.eval, LocalFormula.evalEnv, Bool.or_eq_true]
        dsimp only [LocalFormula.eval] at hbit_y hbit_z
        rcases hi with hyi | hzi
        · left; rw [← hbit_y]; exact hyi
        · right; rw [← hbit_z]; exact hzi

/-! ## Section 4: Strengthened Ajtai–Gurevich Separation (`Theorem 3`) -/

/-- Integer 8th-root floor `⌊m^{1/8}⌋`. -/
def natRoot8 (m : Nat) : Nat :=
  let S := (Finset.range (m + 1)).filter fun r => r ^ 8 ≤ m
  S.max' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), by norm_num⟩⟩

private theorem natRoot8_spec (m : Nat) :
    (natRoot8 m) ^ 8 ≤ m ∧ m < (natRoot8 m + 1) ^ 8 := by
  dsimp only [natRoot8]
  set S := (Finset.range (m + 1)).filter fun r => r ^ 8 ≤ m
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), by norm_num⟩⟩
  have hmem := Finset.mem_filter.mp (Finset.max'_mem S hne)
  refine ⟨hmem.2, ?_⟩
  by_contra hle
  have hle' : (S.max' hne + 1) ^ 8 ≤ m := Nat.not_lt.mp hle
  have h1 : S.max' hne + 1 ≤ m := by
    have hp : S.max' hne + 1 ≤ (S.max' hne + 1) ^ 8 :=
      Nat.le_self_pow (by decide : 8 ≠ 0) _
    exact le_trans hp hle'
  have hmem1 : S.max' hne + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1), hle'⟩
  have hmax := Finset.le_max' S _ hmem1
  omega

/-- Row-count growth parameter `k(n) = max 2 ⌊(⌊log₂ n⌋ / 324)^{1/8}⌋` for `cos15HardLang`. -/
def cos15K (n : Nat) : Nat :=
  max 2 (natRoot8 (Nat.log 2 n / 324))

/-- Explicit monotone language separating depth-3 pure `AC⁰` from all constant-depth
monotone majority circuits (`COS15` §4.1 `Theorem 3`): on length `n < 8` returns `false`, and
on length `n ≥ 8` evaluates `U_{cos15K n, n / cos15K n}` on the leading `(cos15K n) * (n / cos15K n)` bits. -/
def cos15HardLang (w : Word) : Bool :=
  if w.length < 8 then false
  else
    let k := cos15K w.length
    let N := w.length / k
    additionThresh k N (fun i j => OracleCircuit.lookup w (i.val * N + j.val))

/-- `cos15HardLang` is monotone on equal-length input words. -/
theorem cos15_hardLang_monotone (m : Nat) (w₁ w₂ : Word)
    (hw₁ : w₁ ∈ wordsOfLen m) (hw₂ : w₂ ∈ wordsOfLen m)
    (hmono : ∀ idx, OracleCircuit.lookup w₁ idx = true → OracleCircuit.lookup w₂ idx = true) :
    cos15HardLang w₁ = true → cos15HardLang w₂ = true := by
  have hl1 : w₁.length = m := (mem_wordsOfLen_iff m w₁).mp hw₁
  have hl2 : w₂.length = m := (mem_wordsOfLen_iff m w₂).mp hw₂
  dsimp only [cos15HardLang]
  rw [hl1, hl2]
  by_cases hm : m < 8
  · simp [hm]
  · simp only [hm, ↓reduceIte, additionThresh, decide_eq_true_eq]
    intro h1
    refine le_trans h1 ?_
    unfold additionSum
    refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => ?_)
    by_cases hw : OracleCircuit.lookup w₁ (i.val * (m / cos15K m) + j.val) = true
    · simp [hw, hmono _ hw]
    · simp [hw]

private theorem cos15K_le_log_add_two (n : Nat) :
    cos15K n ≤ Nat.log 2 n + 2 := by
  dsimp only [cos15K]
  have h1 := (natRoot8_spec (Nat.log 2 n / 324)).1
  have h2 : natRoot8 (Nat.log 2 n / 324) ≤ (natRoot8 (Nat.log 2 n / 324)) ^ 8 := by
    by_cases hz : natRoot8 (Nat.log 2 n / 324) = 0
    · rw [hz]; decide
    · exact Nat.le_self_pow (by decide : 8 ≠ 0) _
  have h3 : natRoot8 (Nat.log 2 n / 324) ≤ Nat.log 2 n :=
    le_trans h2 (le_trans h1 (Nat.div_le_self _ _))
  omega

private theorem three_pow_csPasses_bound {k n : Nat} (hn : 8 ≤ n) (hk3 : 3 ≤ cos15K n)
    (hk_eq : k = cos15K n) :
    2 * 3 ^ (csPasses k) ≤ Nat.log 2 (n / k) := by
  have hk_r : k = natRoot8 (Nat.log 2 n / 324) := by
    rw [hk_eq]
    dsimp only [cos15K] at hk3 ⊢; omega
  have h324 : 324 * k ^ 8 ≤ Nat.log 2 n := by
    have h1 := (natRoot8_spec (Nat.log 2 n / 324)).1
    rw [← hk_r] at h1
    have := Nat.mul_le_mul_left 324 h1
    exact le_trans this (Nat.mul_div_le (Nat.log 2 n) 324)
  have hn_pos : 0 < n := by omega
  have h2pow_n : 2 ^ (324 * k ^ 8) ≤ n :=
    le_trans (Nat.pow_le_pow_right (by decide) h324) (Nat.pow_log_le_self 2 hn_pos.ne')
  have hk_le_pow : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
  have hk_ge_1 : k ≤ 162 * k ^ 8 := by
    have hp : k ≤ k ^ 8 := Nat.le_self_pow (by decide : 8 ≠ 0) _
    omega
  have hk_le_324 : k ≤ 324 * k ^ 8 := by omega
  have hpow_div : 2 ^ (324 * k ^ 8 - k) ≤ n / k := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
    calc 2 ^ (324 * k ^ 8 - k) * k ≤ 2 ^ (324 * k ^ 8 - k) * 2 ^ k :=
          Nat.mul_le_mul_left _ hk_le_pow
      _ = 2 ^ ((324 * k ^ 8 - k) + k) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (324 * k ^ 8) := by congr 1; omega
      _ ≤ n := h2pow_n
  have hlogN : 324 * k ^ 8 - k ≤ Nat.log 2 (n / k) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by
      have hp : 1 ≤ 2 ^ (324 * k ^ 8 - k) := Nat.one_le_two_pow
      omega)).mpr hpow_div
  have hcs_lt : ¬(k ≤ 2) := by omega
  dsimp only [csPasses]
  simp only [hcs_lt, ↓reduceIte]
  have hclog_le : Nat.clog 2 k ≤ Nat.log 2 k + 1 := by
    by_cases hp : k = 2 ^ Nat.log 2 k
    · have : Nat.clog 2 k ≤ Nat.log 2 k :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by rw [← hp])
      omega
    · have hgt : 2 ^ Nat.log 2 k < k :=
        lt_of_le_of_ne (Nat.pow_log_le_self 2 (by omega)) (Ne.symm hp)
      have hlt2 : k ≤ 2 ^ (Nat.log 2 k + 1) := by
        exact le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k)
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hlt2
      omega
  have h3_bound : 3 ^ (4 * Nat.clog 2 k) ≤ 81 * k ^ 7 := by
    have hexp : 4 * Nat.clog 2 k ≤ 4 * Nat.log 2 k + 4 := by omega
    calc 3 ^ (4 * Nat.clog 2 k)
        ≤ 3 ^ (4 * Nat.log 2 k + 4) := Nat.pow_le_pow_right (by decide) hexp
      _ = 81 * (3 ^ 4) ^ (Nat.log 2 k) := by
          rw [Nat.pow_add, Nat.pow_mul, show 3 ^ 4 = 81 by decide, Nat.mul_comm]
      _ ≤ 81 * (2 ^ 7) ^ (Nat.log 2 k) :=
          Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left (by decide : 3 ^ 4 ≤ 2 ^ 7) _)
      _ = 81 * (2 ^ Nat.log 2 k) ^ 7 := by rw [← Nat.pow_mul, Nat.mul_comm 7 _, Nat.pow_mul]
      _ ≤ 81 * k ^ 7 :=
          Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 7)
  have hk7_le_k8 : k ^ 7 ≤ k ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have hfin : 2 * 3 ^ (4 * Nat.clog 2 k) ≤ 324 * k ^ 8 - k := by
    have := Nat.mul_le_mul_left 2 (le_trans h3_bound (Nat.mul_le_mul_left 81 hk7_le_k8))
    omega
  exact le_trans hfin hlogN

private theorem additionThresh_congr {k₁ k₂ N₁ N₂ : Nat} (hk : k₁ = k₂) (hN : N₁ = N₂)
    {m₁ : Mat k₁ N₁} {m₂ : Mat k₂ N₂}
    (hm : ∀ (i : Fin k₁) (j : Fin N₁), m₁ i j = m₂ ⟨i.val, hk ▸ i.isLt⟩ ⟨j.val, hN ▸ j.isLt⟩) :
    additionThresh k₁ N₁ m₁ = additionThresh k₂ N₂ m₂ := by
  subst hk; subst hN
  have heq : m₁ = m₂ := funext fun i => funext fun j => hm i j
  rw [heq]

/-- **COS15 §4.1 Depth-3 Pure `AC⁰` Membership:**
`cos15HardLang ∈ InPureAC0` via an explicit depth-`≤ 3`, cubic-size `ACC0Circuit 2` family
(and matching `.mod3`-free `AC0Circuit` family). -/
theorem cos15_hardLang_in_pure_ac0 :
    InPureAC0 cos15HardLang ∧
    ∃ (C : Nat → ACC0Circuit 2),
      (∀ n, (C n).WellFormed) ∧ (∀ n, (C n).varCount = n) ∧ (∀ n, (C n).depth ≤ 3) ∧
      (∀ n, (C n).gates.length ≤ 10 * (n + 2) ^ 3) ∧ (∀ n, acc0CircuitIsPure (C n)) ∧
      (∀ n, (acc0CircuitToAC0 (C n)).WellFormed ∧ (acc0CircuitToAC0 (C n)).depth ≤ 3 ∧
        ∀ g ∈ (acc0CircuitToAC0 (C n)).gates, match g with | .mod3 _ => False | _ => True) ∧
      (∀ n, ∀ x ∈ wordsOfLen n,
        (C n).eval x = cos15HardLang x ∧ (acc0CircuitToAC0 (C n)).eval x = cos15HardLang x) := by
  let C : Nat → ACC0Circuit 2 := fun n =>
    if n < 8 then { varCount := n, gates := [.const false], output := 0 }
    else compileDNFofLocal n (cos15AdditionDisjuncts (cos15K n) (n / cos15K n))
  have hC_spec : ∀ n,
      (C n).WellFormed ∧ (C n).varCount = n ∧ (C n).depth ≤ 3 ∧
      (C n).gates.length ≤ 10 * (n + 2) ^ 3 ∧ acc0CircuitIsPure (C n) ∧
      (acc0CircuitToAC0 (C n)).WellFormed ∧ (acc0CircuitToAC0 (C n)).depth ≤ 3 ∧
      (∀ g ∈ (acc0CircuitToAC0 (C n)).gates, match g with | .mod3 _ => False | _ => True) ∧
      (∀ x ∈ wordsOfLen n,
        (C n).eval x = cos15HardLang x ∧ (acc0CircuitToAC0 (C n)).eval x = cos15HardLang x) := by
    intro n
    by_cases hn8 : n < 8
    · have hA := acc0CircuitToAC0_spec
        ({ varCount := n, gates := [ACC0GateOp.const false], output := 0 } : ACC0Circuit 2)
        (fun g hg => by simp at hg; subst hg; rfl)
      have hwf : ({ varCount := n, gates := [ACC0GateOp.const false], output := 0 } :
          ACC0Circuit 2).WellFormed :=
        ⟨Nat.zero_lt_one, fun ⟨i, hi⟩ => by
          have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa using hi)
          subst hi0; rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [C, hn8] using hwf
      · simp [C, hn8]
      · simp [C, hn8, ACC0Circuit.depth, acc0Depths, acc0GateDepth]
      · simp only [C, hn8, ↓reduceIte, List.length_singleton]
        have : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 (n + 2) (by omega)
        omega
      · intro g hg; simp [C, hn8] at hg; subst hg; rfl
      · simpa [C, hn8] using hA.1 hwf
      · simp [C, hn8, hA.2.2.1, ACC0Circuit.depth, acc0Depths, acc0GateDepth]
      · simp only [C, hn8, ↓reduceIte]
        intro g hg
        have hm := hA.2.2.2.2.2 g hg
        cases g <;> exact hm
      · intro x hx
        have hlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
        have hev : ({ varCount := n, gates := [ACC0GateOp.const false], output := 0 } :
            ACC0Circuit 2).eval x = false := rfl
        have hlang : cos15HardLang x = false := by simp [cos15HardLang, hlen, hn8]
        simp only [C, hn8, ↓reduceIte, hA.2.2.2.2.1, hev, hlang, and_self]
    · have hn_ge8 : 8 ≤ n := Nat.not_lt.mp hn8
      set k := cos15K n
      set N := n / k
      have hk2 : 2 ≤ k := le_max_left 2 _
      have hk_mul : k * N ≤ n := Nat.mul_div_le n k
      have hN4 : 4 ≤ N := by
        by_cases hk3 : 3 ≤ k
        · have hk_r : k = natRoot8 (Nat.log 2 n / 324) := by
            dsimp only [k, cos15K] at hk3 ⊢; omega
          have h324 : 324 * k ^ 8 ≤ Nat.log 2 n := by
            have h1 := (natRoot8_spec (Nat.log 2 n / 324)).1
            rw [← hk_r] at h1
            exact le_trans (Nat.mul_le_mul_left 324 h1) (Nat.mul_div_le (Nat.log 2 n) 324)
          have hlog3 : 3 ≤ Nat.log 2 N := by
            have hle : 2 * 3 ^ csPasses k ≤ Nat.log 2 N := by
              dsimp only [N, k]; exact three_pow_csPasses_bound hn_ge8 hk3 rfl
            have hcs1 : 1 ≤ csPasses k := by
              have hnk : ¬(k ≤ 2) := by omega
              dsimp only [csPasses]; simp only [hnk, ↓reduceIte]
              have := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < k)
              omega
            have h3p : 3 ≤ 3 ^ csPasses k :=
              le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hcs1)
            omega
          have : 2 ^ 3 ≤ N :=
            le_trans (Nat.pow_le_pow_right (by decide) hlog3)
              (Nat.pow_log_le_self 2 (by
                by_contra h0
                have hN0 : N = 0 := by omega
                rw [hN0] at hlog3; simp at hlog3))
          omega
        · have hk_eq2 : k = 2 := by omega
          dsimp only [N]; rw [hk_eq2]; omega
      have hlog : 2 * 3 ^ (csPasses k) ≤ Nat.log 2 N := by
        by_cases hk3 : 3 ≤ k
        · exact three_pow_csPasses_bound hn_ge8 hk3 rfl
        · have hk_eq2 : k = 2 := by omega
          have hc0 : csPasses k = 0 := by simp [csPasses, hk_eq2]
          rw [hc0]; simp only [pow_zero, Nat.mul_one]
          exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hN4
      rcases cos15_lemma4_1_depth3_ac0 k N n hN4 hk_mul hlog with
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      have hN_le : N ≤ n := Nat.div_le_self n k
      have hN2 : N ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hN_le 2
      have hN3 : (2 * N + N ^ 2) * N ≤ (2 * n + n ^ 2) * n := Nat.mul_le_mul (by omega) hN_le
      have h10_n : 2 * n + (2 * n + n ^ 2) * n + 3 * n + 1 ≤ 10 * (n + 2) ^ 3 := by
        clear * -
        nlinarith [sq n, pow_three n]
      have hsz_fin : 2 * n + (2 * N + N ^ 2) * N + 3 * N + 1 ≤ 10 * (n + 2) ^ 3 := by omega
      simp only [C, hn8, ↓reduceIte]
      refine ⟨h1, h2, h3, le_trans h5 hsz_fin, h4, h6, h8, h10, fun x hx => ?_⟩
      have hlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
      let xm : Mat k N := fun i j => OracleCircuit.lookup x (i.val * N + j.val)
      have hev := h11 x xm fun i j => rfl
      have hlang : cos15HardLang x = additionThresh k N xm := by
        dsimp only [cos15HardLang]
        have hn8' : ¬ x.length < 8 := hlen.symm ▸ hn8
        simp only [hn8', ↓reduceIte]
        exact additionThresh_congr (congrArg cos15K hlen) (by rw [hlen])
          fun i j => congrArg (fun q => OracleCircuit.lookup x (i.val * q + j.val))
            (show x.length / cos15K x.length = N by rw [hlen])
      simpa [hlang] using hev
  refine ⟨⟨3, 10, 3, C, fun n => (hC_spec n).1, fun n => (hC_spec n).2.1,
      fun n => (hC_spec n).2.2.1, fun n => (hC_spec n).2.2.2.1, fun _ n => (hC_spec n).2.2.2.2.1,
      fun n x hx => ((hC_spec n).2.2.2.2.2.2.2.2 x hx).1⟩,
    C, fun n => (hC_spec n).1, fun n => (hC_spec n).2.1, fun n => (hC_spec n).2.2.1,
    fun n => (hC_spec n).2.2.2.1, fun n => (hC_spec n).2.2.2.2.1,
    fun n => ⟨(hC_spec n).2.2.2.2.2.1, (hC_spec n).2.2.2.2.2.2.1,
      (hC_spec n).2.2.2.2.2.2.2.1⟩,
    fun n x hx => (hC_spec n).2.2.2.2.2.2.2.2 x hx⟩

/-- **COS15 §4.1 Quantitative Monotone Majority Lower Bound for `cos15HardLang`:**
For any depth `d ≥ 2`, parameter `n ≥ 2 ^ (60 * d)`, and sufficiently large input length `m`
(`2 ^ (324 * d ^ 8) ≤ m` and `(Nat.log 2 m + 2) * (2 ^ 13 * n) ^ d ≤ m`), any well-formed
depth-`≤ d` `MonMajCircuit` deciding `cos15HardLang` on `wordsOfLen m` has size `> 2 ^ (n / 2^(60*d))`. -/
theorem cos15_hardLang_monotone_depth_lb (d n m : Nat) (hd : 2 ≤ d)
    (hn : 2 ^ (60 * d) ≤ n) (hm_k : 2 ^ (324 * d ^ 8) ≤ m)
    (hm_N : (Nat.log 2 m + 2) * (2 ^ 13 * n) ^ d ≤ m)
    (C : MonMajCircuit) (hC_wf : C.WellFormed) (hC_vc : C.varCount = m)
    (hC_dep : C.depth ≤ d)
    (hC_dec : ∀ w ∈ wordsOfLen m, C.eval w = cos15HardLang w) :
    2 ^ (n / 2 ^ (60 * d)) < C.size := by
  have hm8 : 8 ≤ m := by
    have h1 : 2 ^ (324 * 2 ^ 8) ≤ 2 ^ (324 * d ^ 8) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 324 (Nat.pow_le_pow_left hd 8))
    have h2 : 8 ≤ 2 ^ (324 * 2 ^ 8) :=
      le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by decide))
    omega
  have hm_nlt : ¬(m < 8) := by omega
  set k := cos15K m
  set N := m / k
  have hk_ge_d : d ≤ k := by
    have hlog_ge : 324 * d ^ 8 ≤ Nat.log 2 m :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hm_k
    have hdiv_ge : d ^ 8 ≤ Nat.log 2 m / 324 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 324)).mpr (by rw [Nat.mul_comm]; exact hlog_ge)
    have hlt_root : d < natRoot8 (Nat.log 2 m / 324) + 1 := by
      by_contra hge
      have hle : natRoot8 (Nat.log 2 m / 324) + 1 ≤ d := Nat.not_lt.mp hge
      have hpow := le_trans (Nat.pow_le_pow_left hle 8) hdiv_ge
      have := (natRoot8_spec (Nat.log 2 m / 324)).2
      omega
    have hle_root : d ≤ natRoot8 (Nat.log 2 m / 324) := Nat.lt_succ_iff.mp hlt_root
    exact le_trans hle_root (le_max_right 2 _)
  have hk_pos : 0 < k := by omega
  have hN_ge : (2 ^ 13 * n) ^ d ≤ N := by
    dsimp only [N]
    rw [Nat.le_div_iff_mul_le hk_pos]
    have hk_ub : k ≤ Nat.log 2 m + 2 := cos15K_le_log_add_two m
    rw [Nat.mul_comm _ k]
    exact le_trans (Nat.mul_le_mul_right ((2 ^ 13 * n) ^ d) hk_ub) hm_N
  have hkm : k * N ≤ m := Nat.mul_div_le m k
  let f : Nat → Sum Bool Nat := fun idx => if idx < k * N then .inr idx else .inl false
  let C1 := C.mapInputs (k * N) f
  have hf : ∀ idx < C.varCount, match f idx with | .inl _ => True | .inr j => j < k * N := by
    intro idx _; dsimp only [f]; split_ifs with h; exact h; trivial
  have hC1_sp := C.mapInputs_spec hC_wf (k * N) f hf
  have hC1_comp : ComputesAddition C1 k N := by
    refine ⟨hC1_sp.1, hC1_sp.2.1, fun x => ?_⟩
    rw [hC1_sp.2.2.2.2 (encodeMat x)]
    let w : Word := encodeMat x ++ List.replicate (m - k * N) false
    have hw_len : w.length = m := by
      simp only [w, List.length_append, encodeMat_length, List.length_replicate]; omega
    have hw_mem : w ∈ wordsOfLen m := (mem_wordsOfLen_iff m w).mpr hw_len
    have hpb : ∀ idx < C.varCount,
        OracleCircuit.lookup (pullbackWord C.varCount f (encodeMat x)) idx =
          OracleCircuit.lookup w idx := by
      intro idx hidx
      rw [lookup_pullbackWord hidx]
      dsimp only [f]
      split_ifs with hkn
      · dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_append_left (by simp [encodeMat_length, hkn])]
      · have hge : (encodeMat x).length ≤ idx := by simpa [encodeMat_length] using Nat.not_lt.mp hkn
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_append_right hge, List.getElem?_replicate]
        simp only [encodeMat_length] at *
        have hlt_rep : idx - k * N < m - k * N := by omega
        simp only [hlt_rep, ↓reduceIte]
        rfl
    have hagree : C.eval (pullbackWord C.varCount f (encodeMat x)) = C.eval w := by
      apply Bool.eq_iff_iff.mpr
      constructor
      · exact C.eval_monotone hC_wf fun i hi h => (hpb i hi).symm.trans h
      · exact C.eval_monotone hC_wf fun i hi h => (hpb i hi).trans h
    rw [hagree, hC_dec w hw_mem]
    dsimp only [cos15HardLang]
    rw [hw_len]
    simp only [hm_nlt, ↓reduceIte]
    congr 1
    funext i j
    have hlt : i.val * N + j.val < k * N := by
      have h1 : i.val * N + j.val < (i.val + 1) * N := by
        rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.isLt _
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right N i.isLt)
    dsimp only [OracleCircuit.lookup]
    rw [List.getElem?_append_left (by simp only [encodeMat_length]; exact hlt)]
    exact lookup_encodeMat x i j
  obtain ⟨C2, hC2_comp, hC2_sz, hC2_dep⟩ := restrictCircuitRows hk_ge_d hC1_comp
  have hlb := cos15_theorem1_depth_lb d n N hd hn hN_ge C2 hC2_comp
    (le_trans hC2_dep (le_trans (le_of_eq hC1_sp.2.2.1) hC_dep))
  exact lt_of_lt_of_le hlb (le_trans hC2_sz (le_of_eq hC1_sp.2.2.2.1))

private theorem two_sq_lt_four_pow (s : Nat) (hs : 4 ≤ s) : 2 * s ^ 2 < 4 ^ s := by
  induction s with
  | zero => omega
  | succ s ih =>
      by_cases hs4 : s < 4
      · have hs' : s = 3 := by omega
        subst hs'; decide
      · have ih' := ih (by omega)
        have hstep : 2 * (s + 1) ^ 2 ≤ 4 * (2 * s ^ 2) := by
          have : 4 ≤ s := by omega
          nlinarith
        calc 2 * (s + 1) ^ 2 ≤ 4 * (2 * s ^ 2) := hstep
          _ < 4 * 4 ^ s := Nat.mul_lt_mul_of_pos_left ih' (by decide)
          _ = 4 ^ (s + 1) := by rw [Nat.pow_succ']

private theorem nat_le_two_pow (t : Nat) : t ≤ 2 ^ t :=
  Nat.le_of_lt Nat.lt_two_pow_self

private theorem exists_superpoly_nat (C E D L : Nat) (hD : 1 ≤ D) :
    ∃ n, D ≤ n ∧ L ≤ n ∧ C * (n + 2) ^ E < 2 ^ (n / D) := by
  let s := C + 2 * E + D + L + 8
  let n := D * 4 ^ s
  have hs4 : 4 ≤ s := by omega
  have hdiv : n / D = 4 ^ s := Nat.mul_div_right _ hD
  have h4s_pos : 1 ≤ 4 ^ s := Nat.one_le_pow s 4 (by decide)
  have hn_ge : D ≤ n := le_trans (by omega : D ≤ D * 1) (Nat.mul_le_mul_left D h4s_pos)
  have hs_le_4s : s ≤ 4 ^ s := by
    calc s ≤ 2 ^ s := nat_le_two_pow s
      _ ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4 ^ s := by rw [show 4 = 2 ^ 2 by decide, ← Nat.pow_mul]
  have hn_L : L ≤ n := by
    have : L ≤ 4 ^ s := le_trans (by omega) hs_le_4s
    exact le_trans this (le_trans (by omega : 4 ^ s ≤ 1 * 4 ^ s) (Nat.mul_le_mul_right _ hD))
  have hD_le_pow : D + 1 ≤ 2 ^ s := le_trans (by omega : D + 1 ≤ s) (nat_le_two_pow s)
  have hn2_le : n + 2 ≤ 2 ^ (3 * s) := by
    have h4_ge4 : 4 ≤ 4 ^ s :=
      le_trans (by decide : 4 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    calc n + 2 ≤ D * 4 ^ s + 4 ^ s := by omega
      _ = (D + 1) * 4 ^ s := by ring
      _ ≤ 2 ^ s * 2 ^ (2 * s) := by
          rw [show (4 : Nat) ^ s = 2 ^ (2 * s) by rw [show 4 = 2 ^ 2 by decide, ← Nat.pow_mul]]
          exact Nat.mul_le_mul_right _ hD_le_pow
      _ = 2 ^ (3 * s) := by rw [← Nat.pow_add]; congr 1; omega
  have hC_lt : C < 2 ^ s := lt_of_lt_of_le (by omega : C < s) (nat_le_two_pow s)
  have hexp_lt : s + 3 * s * E < 4 ^ s := by
    have hmul : 3 * E + 1 ≤ 2 * s := by omega
    have h1 : s * (3 * E + 1) ≤ s * (2 * s) := Nat.mul_le_mul_left s hmul
    have h2 : s + 3 * s * E = s * (3 * E + 1) := by ring
    have h3 : s * (2 * s) = 2 * s ^ 2 := by ring
    exact lt_of_le_of_lt (by omega) (two_sq_lt_four_pow s hs4)
  refine ⟨n, hn_ge, hn_L, ?_⟩
  rw [hdiv]
  have hpow_pos : 1 ≤ (2 ^ (3 * s)) ^ E := by rw [← Nat.pow_mul]; exact Nat.one_le_two_pow
  calc C * (n + 2) ^ E ≤ C * (2 ^ (3 * s)) ^ E :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left hn2_le E)
    _ < 2 ^ s * (2 ^ (3 * s)) ^ E := Nat.mul_lt_mul_of_pos_right hC_lt hpow_pos
    _ = 2 ^ (s + 3 * s * E) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ < 2 ^ (4 ^ s) := Nat.pow_lt_pow_right (by decide) hexp_lt

/-- **COS15 Theorem 3 (Strengthened Ajtai–Gurevich Separation):**
Explicit monotone language `cos15HardLang` lies in depth-`≤ 3` pure `AC⁰` (`InPureAC0`, with
explicit cubic-size `.mod3`-free `AC0Circuit` witness), yet requires both stretched-exponential
`2^{n/2^{60d}}` size and superpolynomial size (`A * (m + 2) ^ deg < C.size`) on every constant-depth
`MonMajCircuit` family. -/
theorem cos15_theorem3_ajtai_gurevich_strengthening :
    (∀ m w₁ w₂, w₁ ∈ wordsOfLen m → w₂ ∈ wordsOfLen m →
      (∀ idx, OracleCircuit.lookup w₁ idx = true → OracleCircuit.lookup w₂ idx = true) →
      cos15HardLang w₁ = true → cos15HardLang w₂ = true) ∧
    InPureAC0 cos15HardLang ∧
    (∃ C : Nat → ACC0Circuit 2,
      (∀ n, (C n).WellFormed) ∧ (∀ n, (C n).varCount = n) ∧ (∀ n, (C n).depth ≤ 3) ∧
      (∀ n, (C n).gates.length ≤ 10 * (n + 2) ^ 3) ∧ (∀ n, acc0CircuitIsPure (C n)) ∧
      (∀ n, (acc0CircuitToAC0 (C n)).WellFormed ∧ (acc0CircuitToAC0 (C n)).depth ≤ 3 ∧
        ∀ g ∈ (acc0CircuitToAC0 (C n)).gates, match g with | .mod3 _ => False | _ => True) ∧
      (∀ n, ∀ x ∈ wordsOfLen n,
        (C n).eval x = cos15HardLang x ∧ (acc0CircuitToAC0 (C n)).eval x = cos15HardLang x)) ∧
    (∀ d n m : Nat, 2 ≤ d → 2 ^ (60 * d) ≤ n → 2 ^ (324 * d ^ 8) ≤ m →
      (Nat.log 2 m + 2) * (2 ^ 13 * n) ^ d ≤ m →
      ∀ C : MonMajCircuit, C.WellFormed → C.varCount = m → C.depth ≤ d →
        (∀ w ∈ wordsOfLen m, C.eval w = cos15HardLang w) →
        2 ^ (n / 2 ^ (60 * d)) < C.size) ∧
    (∀ d A deg : Nat, 2 ≤ d → ∃ m : Nat,
      ∀ C : MonMajCircuit, C.WellFormed → C.varCount = m → C.depth ≤ d →
        (∀ w ∈ wordsOfLen m, C.eval w = cos15HardLang w) →
        A * (m + 2) ^ deg < C.size) := by
  refine ⟨cos15_hardLang_monotone, cos15_hardLang_in_pure_ac0.1, cos15_hardLang_in_pure_ac0.2,
    fun d n m hd hn hmk hmN C hwf hvc hdep hdec =>
      cos15_hardLang_monotone_depth_lb d n m hd hn hmk hmN C hwf hvc hdep hdec,
    fun d A deg hd => ?_⟩
  let D := 2 ^ (60 * d)
  let E := (d + 2) * deg
  let C_c := A * (2 ^ 14) ^ E
  obtain ⟨n, hnD, hnL, hsuper⟩ := exists_superpoly_nat C_c E D (2 ^ (324 * d ^ 8)) Nat.one_le_two_pow
  let X := 2 ^ 13 * n
  let m := X ^ (d + 2)
  have hm_k : 2 ^ (324 * d ^ 8) ≤ m := by
    have hX1 : 1 ≤ X := by dsimp only [X]; have : 1 ≤ n := le_trans Nat.one_le_two_pow hnD; omega
    have hn_le_X : n ≤ X := by dsimp only [X]; omega
    exact le_trans hnL (le_trans hn_le_X (Nat.le_self_pow (by omega) X))
  have hm_N : (Nat.log 2 m + 2) * (2 ^ 13 * n) ^ d ≤ m := by
    have hX1 : 1 ≤ X := by dsimp only [X]; have : 1 ≤ n := le_trans Nat.one_le_two_pow hnD; omega
    have hm_lt : m < 2 ^ (X * (d + 2)) := by
      calc m = X ^ (d + 2) := rfl
        _ < (2 ^ X) ^ (d + 2) := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
        _ = 2 ^ (X * (d + 2)) := (Nat.pow_mul 2 X (d + 2)).symm
    have hm_pos : m ≠ 0 := Nat.ne_of_gt (Nat.pow_pos hX1)
    have hlog_lt : Nat.log 2 m < X * (d + 2) := by
      by_contra hge
      have h1 : 2 ^ (X * (d + 2)) ≤ 2 ^ Nat.log 2 m :=
        Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hge)
      have h2 := Nat.pow_log_le_self 2 hm_pos
      omega
    have hd2_le : d + 2 ≤ 2 ^ (60 * d) :=
      le_trans (by omega : d + 2 ≤ 60 * d) (nat_le_two_pow (60 * d))
    have hX3 : d + 3 ≤ X := by
      have : d + 2 ≤ n := le_trans hd2_le hnD
      dsimp only [X]; omega
    have hlogm : Nat.log 2 m + 2 ≤ X ^ 2 := by
      have hmul_step : X * (d + 2) + 1 ≤ X * (d + 3) := by
        have hstep : X * (d + 2) + X = X * (d + 3) := by ring
        omega
      have hsq : X * (d + 3) ≤ X ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_left X hX3
      omega
    calc (Nat.log 2 m + 2) * X ^ d ≤ X ^ 2 * X ^ d := Nat.mul_le_mul_right _ hlogm
      _ = X ^ (2 + d) := (Nat.pow_add X 2 d).symm
      _ = m := by dsimp only [m]; congr 1; omega
  refine ⟨m, fun C hwf hvc hdep hdec => ?_⟩
  have hlb := cos15_hardLang_monotone_depth_lb d n m hd hnD hm_k hm_N C hwf hvc hdep hdec
  have hm2_ge : 2 ≤ m := by
    have hX2 : 2 ≤ X := by
      have : 1 ≤ n := le_trans Nat.one_le_two_pow hnD
      dsimp only [X]; omega
    exact le_trans hX2 (Nat.le_self_pow (by omega) X)
  have hm2_le : m + 2 ≤ (2 ^ 14 * (n + 2)) ^ (d + 2) := by
    have h2m : m + 2 ≤ 2 * m := by omega
    have h2pow : 2 ≤ 2 ^ (d + 2) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (d + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2x : 2 * m ≤ (2 * X) ^ (d + 2) := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_right m h2pow
    have h2X_le : 2 * X ≤ 2 ^ 14 * (n + 2) := by dsimp only [X]; omega
    exact le_trans h2m (le_trans h2x (Nat.pow_le_pow_left h2X_le _))
  have hpoly_le : A * (m + 2) ^ deg ≤ C_c * (n + 2) ^ E := by
    calc A * (m + 2) ^ deg ≤ A * ((2 ^ 14 * (n + 2)) ^ (d + 2)) ^ deg :=
          Nat.mul_le_mul_left A (Nat.pow_le_pow_left hm2_le deg)
      _ = A * (2 ^ 14 * (n + 2)) ^ E := by rw [← Nat.pow_mul]
      _ = A * ((2 ^ 14) ^ E * (n + 2) ^ E) := by rw [Nat.mul_pow]
      _ = C_c * (n + 2) ^ E := by dsimp only [C_c]; ring
  exact lt_of_le_of_lt hpoly_le (lt_trans hsuper hlb)

end PNP.COS15ShallowAC0SeparationCore

