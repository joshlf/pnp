/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under the Apache License, Version 2.0 or the MIT license, at your option.
-/

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Watanabe87PolyReducibilityCore

/-!
# Watanabe (1987) Exponential-Time Completeness Separations

This module develops the concrete exponential-time (`E = DTIME(2^{O(n)})`) diagonalization engine
over `OWProg` from `PNP.Watanabe87PolyReducibilityCore` and proves unconditional separations of
polynomial-time completeness notions in `E` following Osamu Watanabe, *"A comparison of polynomial
time completeness notions"*, *Theoretical Computer Science* **54**(2–3):249–265 (1987), together
with the complementary theorems of Ladner–Lynch–Selman (1975) and Homer–Kurtz–Royer (1993):

1. **Concrete `ExpFn` Combinators, Universal `K_E`, and `E ≠ P`**:
   - Universal `≤_m^p`-complete language `universalELang ∈ InE`,
   - Direct diagonal separation `diagP ∈ InE \ InP`, and non-triviality of every `≤_T^p`-hard set.
2. **Watanabe Tower Schedule & Effective Reduction Enumerations**:
   - Doubly-exponential tower `tower 0 = 16`, `tower (e + 1) = 2 ^ tower e`, stage budget
     `stageBud e = 2 ^ (tower e / 4)`, polynomial-time `stageInfo` extractor, and infinitely-often
     surjective program-tuple decodings.
3. **Homer–Kurtz–Royer (1993) Collapse & Ladner–Lynch–Selman (1975) Separation**:
   - Exact collapse `IsComplete InE Red1TT A ↔ IsComplete InE RedM A` (`Comp_m(E) = Comp_{1-tt}(E)`),
   - Contrasted with an explicit non-trivial `A ∈ InE` satisfying `Red1TT (complLang A) A` yet
     `¬ RedM (complLang A) A`.
4. **Watanabe (1987) Unconditional Strict Completeness Separations in `E`**:
   - `∀ k ≥ 1`, `Comp_{k-tt}(E) ⊊ Comp_{(k+1)-tt}(E)` (in fact `(k + 1)-dtt`-complete yet not `k-tt`),
   - `Comp_{btt}(E) ⊊ Comp_{tt}(E)` (in fact `dtt`-complete yet not `btt`-complete),
   - `Comp_{ctt}(E) ⊥ Comp_{dtt}(E)` (both `2-dtt`-complete not `ctt`, and `2-ctt`-complete not `dtt`),
   - `Comp_{tt}(E) ⊊ Comp_T(E)` (adaptive binary-search `≤_T^p`-complete yet not `≤_{tt}^p`-complete).
-/

namespace PNP.Watanabe87ECompletenessSeparationCore

open PNP.Watanabe87PolyReducibilityCore

/-! ## Section 1: Concrete `ExpFn` Combinators, Universal `K_E`, and `E ≠ P` -/

/-- Concrete `DTIME(2^{O(n)})` oracle-free `OWProg` transducer witness for `f : Word → Word`. -/
structure ExpFnWitness (f : Word → Word) where
  -- Finite `OWProg` program implementing `f`.
  prog : OWProg
  -- Linear exponent constant `c` in step budget `2 ^ (c * (|x| + 1))`.
  coeff : Nat
  -- Syntactic oracle-freeness certificate.
  oracleFree : OracleFree prog = true
  -- Syntactic single-argument closedness certificate.
  closed1 : Closed1 prog = true
  -- Exact fueled correctness within `2 ^ (coeff * (|x| + 1))` steps.
  spec : ∀ x : Word, ∃ r,
    evalOW (2 ^ (coeff * (x.length + 1))) (fun _ => false) [x] prog = some (f x, r, [])

/-- Uniform `DTIME(2^{O(n)})` word computability over `OWProg`. -/
def ExpFn (f : Word → Word) : Prop := Nonempty (ExpFnWitness f)

/-- `InE L` coincides with `ExpFn (fun x => [L x])`. -/
theorem expFn_iff_inE {L : Lang} : ExpFn (fun x => [L x]) ↔ InE L :=
  ⟨fun ⟨w⟩ => ⟨⟨w.prog, w.coeff, w.oracleFree, w.closed1, w.spec⟩⟩,
   fun ⟨w⟩ => ⟨⟨w.prog, w.coeff, w.oracleFree, w.closed1, w.spec⟩⟩⟩

/-- Lift any `c * 2 ^ (d * (|x| + 1))` oracle-free `OWProg` into `ExpFn`. -/
theorem expFn_of_evalOW_bound {f : Word → Word} (p : OWProg) (c d : Nat)
    (hof : OracleFree p = true) (hcl : Closed1 p = true)
    (hspec : ∀ x : Word, ∃ r,
      evalOW (c * 2 ^ (d * (x.length + 1))) (fun _ => false) [x] p = some (f x, r, [])) :
    ExpFn f := by
  refine ⟨⟨p, c + d, hof, hcl, fun x => ?_⟩⟩
  have hc : c ≤ 2 ^ c := by have := Nat.lt_two_pow_self (n := c); omega
  have hge : c * 2 ^ (d * (x.length + 1)) ≤ 2 ^ ((c + d) * (x.length + 1)) := by
    calc c * 2 ^ (d * (x.length + 1))
        ≤ 2 ^ c * 2 ^ (d * (x.length + 1)) := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (c + d * (x.length + 1)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ ((c + d) * (x.length + 1)) := by apply Nat.pow_le_pow_right (by decide); nlinarith
  exact run_mono hge (hspec x)

/-- Extensionality for `ExpFn`. -/
theorem expFn_of_eq {f g : Word → Word} (hf : ExpFn f) (heq : ∀ x, f x = g x) : ExpFn g :=
  let ⟨w⟩ := hf
  ⟨⟨w.prog, w.coeff, w.oracleFree, w.closed1, fun x => by simpa [heq x] using w.spec x⟩⟩

/-- Every `PolyFn` belongs to `ExpFn`. -/
theorem expFn_of_polyFn {f : Word → Word} (hf : PolyFn f) : ExpFn f := by
  rcases hf with ⟨w⟩
  obtain ⟨C, hC⟩ := exists_exp_dominating_poly w.coeff w.deg
  exact ⟨⟨w.prog, C, w.oracleFree, w.closed1, fun x => run_mono (hC x.length) (w.spec x)⟩⟩

/-- Output length bound for every `ExpFn`. -/
theorem expFn_length_bound {f : Word → Word} (hf : ExpFn f) :
    ∃ C : Nat, ∀ x : Word, (f x).length ≤ 2 ^ (C * (x.length + 1)) := by
  rcases hf with ⟨w⟩
  refine ⟨w.coeff + 2, fun x => ?_⟩
  obtain ⟨r, hr⟩ := w.spec x
  obtain ⟨_, hlen, _⟩ := evalOW_bounds hr; simp only [envMax_singleton] at hlen
  have hx : x.length ≤ 2 ^ (x.length + 1) := by have := Nat.lt_two_pow_self (n := x.length + 1); omega
  have h1 : 2 ^ (w.coeff * (x.length + 1)) ≤ 2 ^ ((w.coeff + 1) * (x.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide); nlinarith
  have h2 : 2 ^ (x.length + 1) ≤ 2 ^ ((w.coeff + 1) * (x.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide); nlinarith
  have h3 : 2 * 2 ^ ((w.coeff + 1) * (x.length + 1)) ≤ 2 ^ ((w.coeff + 2) * (x.length + 1)) := by
    calc 2 * 2 ^ ((w.coeff + 1) * (x.length + 1))
        = 2 ^ (1 + (w.coeff + 1) * (x.length + 1)) := by rw [Nat.pow_add, Nat.pow_one]
      _ ≤ 2 ^ ((w.coeff + 2) * (x.length + 1)) := by apply Nat.pow_le_pow_right (by decide); nlinarith
  omega

/-- Identity is in `ExpFn`. -/
theorem expFn_id : ExpFn (fun x => x) := expFn_of_polyFn polyFn_id

/-- Constants are in `ExpFn`. -/
theorem expFn_const (w : Word) : ExpFn (fun _ => w) := expFn_of_polyFn (polyFn_const w)

/-- Unary primitive closure for `ExpFn`. -/
theorem expFn_unary (op : UnaryOp) {f : Word → Word} (hf : ExpFn f) :
    ExpFn (fun x => evalUnaryOp op (f x)) := by
  rcases hf with ⟨w⟩
  refine expFn_of_evalOW_bound (.unary op w.prog) 2 w.coeff w.oracleFree w.closed1 fun x => ?_
  have h1 : 1 ≤ 2 ^ (w.coeff * (x.length + 1)) := Nat.one_le_pow _ _ (by decide)
  exact run_mono (by omega) (run_unary op (w.spec x))

/-- `consBit` closure for `ExpFn`. -/
theorem expFn_consBit (b : Bool) {f : Word → Word} (hf : ExpFn f) : ExpFn (fun x => b :: f x) :=
  expFn_unary (.consBit b) hf
/-- `tailW` closure for `ExpFn`. -/
theorem expFn_tailW {f : Word → Word} (hf : ExpFn f) : ExpFn (fun x => (f x).tail) :=
  expFn_unary .tailW hf
/-- `isNil` closure for `ExpFn`. -/
theorem expFn_isNil {f : Word → Word} (hf : ExpFn f) : ExpFn (fun x => [(f x).isEmpty]) :=
  expFn_unary .isNil hf
/-- `fstWord` closure for `ExpFn`. -/
theorem expFn_fst {f : Word → Word} (hf : ExpFn f) : ExpFn (fun x => fstWord (f x)) :=
  expFn_unary .fstW hf
/-- `sndWord` closure for `ExpFn`. -/
theorem expFn_snd {f : Word → Word} (hf : ExpFn f) : ExpFn (fun x => sndWord (f x)) :=
  expFn_unary .sndW hf

/-- Binary primitive closure for `ExpFn`. -/
theorem expFn_binary (op : BinOp) {f g : Word → Word} (hf : ExpFn f) (hg : ExpFn g) :
    ExpFn (fun x => evalBinOp op (f x) (g x)) := by
  rcases hf with ⟨wf⟩; rcases hg with ⟨wg⟩
  let d := max wf.coeff wg.coeff + 1
  refine expFn_of_evalOW_bound (.binary op wf.prog wg.prog) 9 d
    (by simp [OracleFree, wf.oracleFree, wg.oracleFree])
    (by simp [Closed1, ClosedAt, wf.closed1, wg.closed1]) fun x => ?_
  obtain ⟨r₁, hr₁⟩ := wf.spec x; obtain ⟨r₂, hr₂⟩ := wg.spec x
  have hr₁_le := evalOW_fuel_le hr₁; have hr₂_le := evalOW_fuel_le hr₂
  obtain ⟨_, hlen₁, _⟩ := evalOW_bounds hr₁; obtain ⟨_, hlen₂, _⟩ := evalOW_bounds hr₂
  simp only [envMax_singleton] at hlen₁ hlen₂
  have hcost : binOpCost op (f x) (g x) ≤ 2 * (f x).length + (g x).length := by
    cases op with | eqWord => simp [binOpCost] | appendW => simp [binOpCost]; omega | pairW => simp [binOpCost]
  have hx : x.length ≤ 2 ^ (d * (x.length + 1)) := by
    have h0 := Nat.lt_two_pow_self (n := x.length + 1)
    have h1 : 2 ^ (x.length + 1) ≤ 2 ^ (d * (x.length + 1)) := by
      apply Nat.pow_le_pow_right (by decide)
      have hd1 : 1 ≤ d := by dsimp only [d]; omega
      exact Nat.le_mul_of_pos_left _ hd1
    omega
  have h1 : 2 ^ (wf.coeff * (x.length + 1)) ≤ 2 ^ (d * (x.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_right _ (by dsimp only [d]; omega)
  have h2 : 2 ^ (wg.coeff * (x.length + 1)) ≤ 2 ^ (d * (x.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_right _ (by dsimp only [d]; omega)
  have hfl : (f x).length ≤ x.length + 2 ^ (wf.coeff * (x.length + 1)) := by omega
  have hgl : (g x).length ≤ x.length + 2 ^ (wg.coeff * (x.length + 1)) := by omega
  have hpos : 1 ≤ 2 ^ (d * (x.length + 1)) := Nat.one_le_pow _ _ (by decide)
  exact run_mono (by omega) (run_binary op ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩)

/-- Equality test closure for `ExpFn`. -/
theorem expFn_eqWord {f g : Word → Word} (hf : ExpFn f) (hg : ExpFn g) :
    ExpFn (fun x => [f x == g x]) := expFn_binary .eqWord hf hg
/-- Concatenation closure for `ExpFn`. -/
theorem expFn_append {f g : Word → Word} (hf : ExpFn f) (hg : ExpFn g) :
    ExpFn (fun x => f x ++ g x) := expFn_binary .appendW hf hg
/-- Pairing closure for `ExpFn`. -/
theorem expFn_pair {f g : Word → Word} (hf : ExpFn f) (hg : ExpFn g) :
    ExpFn (fun x => pairWord (f x) (g x)) := expFn_binary .pairW hf hg

/-- Conditional branching closure for `ExpFn`. -/
theorem expFn_ite {c t f : Word → Word} (hc : ExpFn c) (ht : ExpFn t) (hf : ExpFn f) :
    ExpFn (fun x => if isTrueHead (c x) then t x else f x) := by
  rcases hc with ⟨wc⟩; rcases ht with ⟨wt⟩; rcases hf with ⟨wf⟩
  let d := max wc.coeff (max wt.coeff wf.coeff)
  refine expFn_of_evalOW_bound (.ite wc.prog wt.prog wf.prog) 3 d
    (by simp [OracleFree, wc.oracleFree, wt.oracleFree, wf.oracleFree])
    (by simp [Closed1, ClosedAt, wc.closed1, wt.closed1, wf.closed1]) fun x => ?_
  have hpos : 1 ≤ 2 ^ (d * (x.length + 1)) := Nat.one_le_pow _ _ (by decide)
  have h1 : 2 ^ (wc.coeff * (x.length + 1)) ≤ 2 ^ (d * (x.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide); exact Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
  have h2 : 2 ^ (wt.coeff * (x.length + 1)) ≤ 2 ^ (d * (x.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have h3 : 2 ^ (wf.coeff * (x.length + 1)) ≤ 2 ^ (d * (x.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  cases hb : isTrueHead (c x) with
  | true =>
      have hr : ∃ r, evalOW (2 ^ (wc.coeff * (x.length + 1)) + 2 ^ (wt.coeff * (x.length + 1)) + 1)
          (fun _ => false) [x] (.ite wc.prog wt.prog wf.prog) = some (t x, r, []) :=
        run_ite (f := wf.prog) (wc.spec x) (by simpa [hb] using wt.spec x)
      simp only [↓reduceIte]; exact run_mono (by omega) hr
  | false =>
      have hr : ∃ r, evalOW (2 ^ (wc.coeff * (x.length + 1)) + 2 ^ (wf.coeff * (x.length + 1)) + 1)
          (fun _ => false) [x] (.ite wc.prog wt.prog wf.prog) = some (f x, r, []) :=
        run_ite (t := wt.prog) (wc.spec x) (by simpa [hb] using wf.spec x)
      simp only [Bool.false_eq_true, ↓reduceIte]; exact run_mono (by omega) hr

/-- Boolean negation closure for `ExpFn` single-bit outputs. -/
theorem expFn_notBool {f : Lang} (hf : ExpFn (fun x => [f x])) : ExpFn (fun x => [!f x]) :=
  expFn_of_eq (expFn_ite hf (expFn_const [false]) (expFn_const [true])) fun x => by cases f x <;> rfl

/-- Post-composition of `PolyFn` onto `ExpFn` stays in `ExpFn`! -/
theorem expFn_poly_comp_exp {f g : Word → Word} (hf : PolyFn f) (hg : ExpFn g) :
    ExpFn (fun x => f (g x)) := by
  rcases hf with ⟨wf⟩; rcases hg with ⟨wg⟩
  obtain ⟨Cg, hCg⟩ := expFn_length_bound ⟨wg⟩
  let d := max wg.coeff (wf.deg * (Cg + 1))
  refine expFn_of_evalOW_bound (.letE wg.prog wf.prog) (wf.coeff + 2) d
    (by simp [OracleFree, wg.oracleFree, wf.oracleFree])
    (by simp [Closed1, ClosedAt, wg.closed1, closedAt_mono (by omega : 1 ≤ 2) wf.prog wf.closed1]) fun x => ?_
  obtain ⟨r₁, hr₁⟩ := wg.spec x; obtain ⟨r₂, hr₂⟩ := wf.spec (g x)
  have hr₂' : evalOW (wf.coeff * ((g x).length + 1) ^ wf.deg) (fun _ => false) [g x, x] wf.prog =
      some (f (g x), r₂, []) := by rw [evalOW_closed1 wf.closed1]; exact hr₂
  have hgl : (g x).length + 1 ≤ 2 ^ ((Cg + 1) * (x.length + 1)) := by
    have h0 := hCg x; have h1 : 1 ≤ 2 ^ (Cg * (x.length + 1)) := Nat.one_le_pow _ _ (by decide)
    calc (g x).length + 1 ≤ 2 * 2 ^ (Cg * (x.length + 1)) := by omega
      _ = 2 ^ (1 + Cg * (x.length + 1)) := by rw [Nat.pow_add, Nat.pow_one]
      _ ≤ 2 ^ ((Cg + 1) * (x.length + 1)) := by apply Nat.pow_le_pow_right (by decide); nlinarith
  have hpow : ((g x).length + 1) ^ wf.deg ≤ 2 ^ (wf.deg * (Cg + 1) * (x.length + 1)) := by
    calc ((g x).length + 1) ^ wf.deg
        ≤ (2 ^ ((Cg + 1) * (x.length + 1))) ^ wf.deg := Nat.pow_le_pow_left hgl _
      _ = 2 ^ ((Cg + 1) * (x.length + 1) * wf.deg) := (Nat.pow_mul _ _ _).symm
      _ = 2 ^ (wf.deg * (Cg + 1) * (x.length + 1)) := by congr 1; ring
  have h1 : 2 ^ (wg.coeff * (x.length + 1)) ≤ 2 ^ (d * (x.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide); exact Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
  have h2 : 2 ^ (wf.deg * (Cg + 1) * (x.length + 1)) ≤ 2 ^ (d * (x.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide); exact Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
  have hpos : 1 ≤ 2 ^ (d * (x.length + 1)) := Nat.one_le_pow _ _ (by decide)
  exact run_mono (by
    have := Nat.mul_le_mul_left wf.coeff (Nat.le_trans hpow h2)
    nlinarith) (run_letE ⟨r₁, hr₁⟩ ⟨r₂, hr₂'⟩)

/-- Composition of `ExpFn` with a linear-length `PolyFn` stays in `ExpFn`. -/
theorem expFn_comp_linear {f g : Word → Word} (hf : ExpFn f) (hg : PolyFn g) (a b : Nat)
    (hlin : ∀ x : Word, (g x).length ≤ a * x.length + b) : ExpFn (fun x => f (g x)) := by
  rcases hf with ⟨wf⟩; rcases expFn_of_polyFn hg with ⟨wg⟩
  let d := max wg.coeff (wf.coeff * (a + b + 1))
  refine expFn_of_evalOW_bound (.letE wg.prog wf.prog) 3 d
    (by simp [OracleFree, wg.oracleFree, wf.oracleFree])
    (by simp [Closed1, ClosedAt, wg.closed1, closedAt_mono (by omega : 1 ≤ 2) wf.prog wf.closed1]) fun x => ?_
  obtain ⟨r₁, hr₁⟩ := wg.spec x; obtain ⟨r₂, hr₂⟩ := wf.spec (g x)
  have hr₂' : evalOW (2 ^ (wf.coeff * ((g x).length + 1))) (fun _ => false) [g x, x] wf.prog =
      some (f (g x), r₂, []) := by rw [evalOW_closed1 wf.closed1]; exact hr₂
  have h1 : 2 ^ (wg.coeff * (x.length + 1)) ≤ 2 ^ (d * (x.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide); exact Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
  have h2 : 2 ^ (wf.coeff * ((g x).length + 1)) ≤ 2 ^ (d * (x.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide)
    have hl := hlin x
    have hmul : wf.coeff * ((g x).length + 1) ≤ wf.coeff * (a + b + 1) * (x.length + 1) := by
      calc wf.coeff * ((g x).length + 1)
          ≤ wf.coeff * ((a + b + 1) * (x.length + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = wf.coeff * (a + b + 1) * (x.length + 1) := by ring
    have hd : wf.coeff * (a + b + 1) ≤ d := Nat.le_max_right _ _
    exact Nat.le_trans hmul (Nat.mul_le_mul_right _ hd)
  have hpos : 1 ≤ 2 ^ (d * (x.length + 1)) := Nat.one_le_pow _ _ (by decide)
  exact run_mono (by omega) (run_letE ⟨r₁, hr₁⟩ ⟨r₂, hr₂'⟩)

/-- Bounded-simulation closure for `ExpFn` via `.simProg`. -/
theorem expFn_simProg {c a bud : Word → Word} (hc : ExpFn c) (ha : ExpFn a) (hb : ExpFn bud) :
    ExpFn (fun x => match evalOW (bud x).length (fun _ => false) [a x] (decodeProg (bitsToNat (c x))) with
      | none => [] | some (res, _, _) => true :: res) := by
  rcases hc with ⟨wc⟩; rcases ha with ⟨wa⟩; rcases hb with ⟨wb⟩
  obtain ⟨Cb, hCb⟩ := expFn_length_bound ⟨wb⟩
  let d := max (max wc.coeff wa.coeff) (max wb.coeff Cb)
  refine expFn_of_evalOW_bound (.simProg wc.prog wa.prog wb.prog) 5 d
    (by simp [OracleFree, wc.oracleFree, wa.oracleFree, wb.oracleFree])
    (by simp [Closed1, ClosedAt, wc.closed1, wa.closed1, wb.closed1]) fun x => ?_
  have h1 : 2 ^ (wc.coeff * (x.length + 1)) ≤ 2 ^ (d * (x.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have h2 : 2 ^ (wa.coeff * (x.length + 1)) ≤ 2 ^ (d * (x.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  have h3 : 2 ^ (wb.coeff * (x.length + 1)) ≤ 2 ^ (d * (x.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have h4 : (bud x).length ≤ 2 ^ (d * (x.length + 1)) :=
    Nat.le_trans (hCb x) (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
  have hpos : 1 ≤ 2 ^ (d * (x.length + 1)) := Nat.one_le_pow _ _ (by decide)
  exact run_mono (by omega) (run_simProg (wc.spec x) (wa.spec x) (wb.spec x))

/-- General `ExpFn` bounded-loop combinator supporting both polynomial-time and guarded-exponential
step functions (for example, evaluating an `InE` oracle on short queries `< |x|`). -/
theorem expFn_boundedLoop {xs init : Word → Word} {stepFn : Word → Word → Bool → Word}
    (hxs : ExpFn xs) (hinit : ExpFn init) (Inv : Word → Word → Prop) (c_s c_st : Nat)
    (stepProg : OWProg) (hof_st : OracleFree stepProg = true) (hcl_st : Closed1 stepProg = true)
    (hinv_len : ∀ x acc, Inv x acc → acc.length ≤ 2 ^ (c_s * (x.length + 1)))
    (hinv_init : ∀ x, Inv x (init x))
    (hinv_step : ∀ x acc b, Inv x acc → Inv x (stepFn x acc b))
    (hstep_spec : ∀ x acc b, Inv x acc → ∃ r,
      evalOW (2 ^ (c_st * (x.length + 1))) (fun _ => false) [pairWord x (pairWord acc [b])] stepProg =
        some (stepFn x acc b, r, [])) :
    ExpFn (fun x => (xs x).foldl (stepFn x) (init x)) := by
  rcases hxs with ⟨wxs⟩; rcases hinit with ⟨wini⟩
  obtain ⟨Cx, hCx⟩ := expFn_length_bound ⟨wxs⟩
  let bodyP : OWProg := .letE (.pairE (.var 2) (.pairE (.var 1) (.var 0))) stepProg
  let p : OWProg := .loopBits wxs.prog wini.prog bodyP
  have hof : OracleFree p = true := by simp [p, bodyP, OracleFree, wxs.oracleFree, wini.oracleFree, hof_st]
  have hcl : Closed1 p = true := by
    have hst4 : ClosedAt 4 stepProg = true := closedAt_mono (by omega) stepProg hcl_st
    simp [p, bodyP, Closed1, ClosedAt, wxs.closed1, wini.closed1, hst4]
  let dB := max (max c_s c_st) 1 + 4
  let dTot := max (max wxs.coeff wini.coeff) (Cx + dB + 1)
  refine expFn_of_evalOW_bound p 4 dTot hof hcl fun x => ?_
  let B := 2 ^ (dB * (x.length + 1))
  have hstep_run : ∀ (b : Bool) (acc : Word), Inv x acc →
      Inv x (stepFn x acc b) ∧
      ∃ r, evalOW B (fun _ => false) [[b], acc, x] bodyP = some (stepFn x acc b, r, []) := by
    intro b acc hinv
    refine ⟨hinv_step x acc b hinv, ?_⟩
    let arg := pairWord x (pairWord acc [b])
    have harg := run_binary .pairW (run_var (fun _ => false) [[b], acc, x] 2)
      (run_binary .pairW (run_var (fun _ => false) [[b], acc, x] 1)
        (run_var (fun _ => false) [[b], acc, x] 0))
    obtain ⟨rst, hrst⟩ := hstep_spec x acc b hinv
    have hst' : evalOW (2 ^ (c_st * (x.length + 1))) (fun _ => false)
        (arg :: [[b], acc, x]) stepProg = some (stepFn x acc b, rst, []) := by
      rw [evalOW_closed1 hcl_st]; exact hrst
    have hrun := run_letE (by simpa [evalBinOp, arg] using harg) ⟨rst, hst'⟩
    have hacc := hinv_len x acc hinv
    have hx : x.length ≤ 2 ^ (x.length + 1) := by have := Nat.lt_two_pow_self (n := x.length + 1); omega
    let m := max (max c_s c_st) 1
    have h1 : 2 ^ (c_s * (x.length + 1)) ≤ 2 ^ (m * (x.length + 1)) := by
      apply Nat.pow_le_pow_right (by decide)
      exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    have h2 : 2 ^ (c_st * (x.length + 1)) ≤ 2 ^ (m * (x.length + 1)) := by
      apply Nat.pow_le_pow_right (by decide)
      exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have h3 : 2 ^ (x.length + 1) ≤ 2 ^ (m * (x.length + 1)) := by
      apply Nat.pow_le_pow_right (by decide); have : 1 ≤ m := Nat.le_max_right _ _; nlinarith
    have h16 : 16 * 2 ^ (m * (x.length + 1)) ≤ B := by
      dsimp only [B, dB, m]
      calc 16 * 2 ^ (max (max c_s c_st) 1 * (x.length + 1))
          = 2 ^ (4 + max (max c_s c_st) 1 * (x.length + 1)) := by rw [Nat.pow_add]
        _ ≤ 2 ^ ((max (max c_s c_st) 1 + 4) * (x.length + 1)) := by
            apply Nat.pow_le_pow_right (by decide); nlinarith
    have hpos : 1 ≤ 2 ^ (m * (x.length + 1)) := Nat.one_le_pow _ _ (by decide)
    exact run_mono (by simp only [binOpCost, pairWord_length, List.length_singleton]; omega) hrun
  obtain ⟨_, hl⟩ := evalLoop_foldl_inv (stepFn x) (Inv x) B hstep_run (xs x) (init x) (hinv_init x)
  have hrun := run_loopBits (wxs.spec x) (wini.spec x) hl
  have hloop_le : (xs x).length * (B + 1) ≤ 2 ^ ((Cx + dB + 1) * (x.length + 1)) := by
    have hB1 : B + 1 ≤ 2 ^ ((dB + 1) * (x.length + 1)) := by
      have hpos : 1 ≤ B := Nat.one_le_pow _ _ (by decide)
      calc B + 1 ≤ 2 * B := by omega
        _ = 2 ^ (1 + dB * (x.length + 1)) := by dsimp only [B]; rw [Nat.pow_add, Nat.pow_one]
        _ ≤ 2 ^ ((dB + 1) * (x.length + 1)) := by apply Nat.pow_le_pow_right (by decide); nlinarith
    calc (xs x).length * (B + 1)
        ≤ 2 ^ (Cx * (x.length + 1)) * 2 ^ ((dB + 1) * (x.length + 1)) := Nat.mul_le_mul (hCx x) hB1
      _ = 2 ^ (Cx * (x.length + 1) + (dB + 1) * (x.length + 1)) := (Nat.pow_add _ _ _).symm
      _ = 2 ^ ((Cx + dB + 1) * (x.length + 1)) := by congr 1; ring
  have h1 : 2 ^ (wxs.coeff * (x.length + 1)) ≤ 2 ^ (dTot * (x.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have h2 : 2 ^ (wini.coeff * (x.length + 1)) ≤ 2 ^ (dTot * (x.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  have h3 : 2 ^ ((Cx + dB + 1) * (x.length + 1)) ≤ 2 ^ (dTot * (x.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide); exact Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
  have hpos : 1 ≤ 2 ^ (dTot * (x.length + 1)) := Nat.one_le_pow _ _ (by decide)
  exact run_mono (by omega) hrun

/-- Specialization of `expFn_boundedLoop` for any `PolyFn` loop body. -/
theorem expFn_boundedLoop_polyStep {xs init : Word → Word} {stepFn : Word → Word → Bool → Word}
    (hxs : ExpFn xs) (hinit : ExpFn init)
    (hstep : PolyFn (fun z => stepFn (fstWord z) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))))
    (Inv : Word → Word → Prop) (c_s : Nat)
    (hinv_len : ∀ x acc, Inv x acc → acc.length ≤ 2 ^ (c_s * (x.length + 1)))
    (hinv_init : ∀ x, Inv x (init x))
    (hinv_step : ∀ x acc b, Inv x acc → Inv x (stepFn x acc b)) :
    ExpFn (fun x => (xs x).foldl (stepFn x) (init x)) := by
  rcases hstep with ⟨wst⟩
  let c_st := wst.coeff + wst.deg * (max c_s 1 + 4) + 1
  refine expFn_boundedLoop hxs hinit Inv c_s c_st wst.prog wst.oracleFree wst.closed1
    hinv_len hinv_init hinv_step fun x acc b hinv => ?_
  have hb : isTrueHead [b] = b := by cases b <;> rfl
  have hrun : ∃ r, evalOW (wst.coeff * ((pairWord x (pairWord acc [b])).length + 1) ^ wst.deg)
      (fun _ => false) [pairWord x (pairWord acc [b])] wst.prog = some (stepFn x acc b, r, []) := by
    simpa [hb] using wst.spec (pairWord x (pairWord acc [b]))
  have hacc := hinv_len x acc hinv
  let m := max c_s 1
  have h1 : 2 ^ (c_s * (x.length + 1)) ≤ 2 ^ (m * (x.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide); exact Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
  have h2 : x.length ≤ 2 ^ (m * (x.length + 1)) := by
    have h0 := Nat.lt_two_pow_self (n := x.length + 1)
    have h3 : 2 ^ (x.length + 1) ≤ 2 ^ (m * (x.length + 1)) := by
      apply Nat.pow_le_pow_right (by decide); have : 1 ≤ m := Nat.le_max_right _ _; nlinarith
    omega
  have hpos : 1 ≤ 2 ^ (m * (x.length + 1)) := Nat.one_le_pow _ _ (by decide)
  have harg : (pairWord x (pairWord acc [b])).length + 1 ≤ 2 ^ ((m + 4) * (x.length + 1)) := by
    simp only [pairWord_length, List.length_singleton]
    calc 2 * x.length + (2 * acc.length + 1 + 1) + 1 + 1
        ≤ 16 * 2 ^ (m * (x.length + 1)) := by omega
      _ = 2 ^ (4 + m * (x.length + 1)) := by rw [Nat.pow_add]
      _ ≤ 2 ^ ((m + 4) * (x.length + 1)) := by apply Nat.pow_le_pow_right (by decide); nlinarith
  have hcoeff : wst.coeff ≤ 2 ^ wst.coeff := by have := Nat.lt_two_pow_self (n := wst.coeff); omega
  have hle : wst.coeff * ((pairWord x (pairWord acc [b])).length + 1) ^ wst.deg ≤
      2 ^ (c_st * (x.length + 1)) := by
    calc wst.coeff * ((pairWord x (pairWord acc [b])).length + 1) ^ wst.deg
        ≤ 2 ^ wst.coeff * (2 ^ ((m + 4) * (x.length + 1))) ^ wst.deg :=
          Nat.mul_le_mul hcoeff (Nat.pow_le_pow_left harg _)
      _ = 2 ^ (wst.coeff + (m + 4) * (x.length + 1) * wst.deg) := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2 ^ (c_st * (x.length + 1)) := by
          apply Nat.pow_le_pow_right (by decide); dsimp only [c_st, m]; nlinarith
  exact run_mono hle hrun

/-- Elementary growth bound: `r ^ 2 ≤ 2 ^ r` for every `r ≥ 4`. -/
theorem sq_le_two_pow {r : Nat} (hr : 4 ≤ r) : r * r ≤ 2 ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
      by_cases h4 : 4 ≤ r
      · have ih' := ih h4
        rw [Nat.pow_succ]; nlinarith
      · have hr4 : r = 3 := by omega
        subst hr4; decide

/-- Asymptotic dominance of `2 ^ (n / 4)` over any fixed polynomial `c * (n + 1) ^ k`. -/
theorem exists_threshold_poly_le_two_pow_quarter (c k : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → c * (n + 1) ^ k ≤ 2 ^ (n / 4) := by
  let B := c + k + 8
  refine ⟨2 ^ (B + 2), fun n hn => ?_⟩
  have hn_pos : 0 < n := by
    have : 1 ≤ 2 ^ (B + 2) := Nat.one_le_pow _ _ (by decide); omega
  let b := Nat.log 2 n
  have hb_ge : B + 2 ≤ b := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hn
  have hpow_le : 2 ^ b ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hn1 : n + 1 ≤ 2 ^ (b + 1) := by omega
  let r := b - 2
  have hr4 : 4 ≤ r := by dsimp only [r, B]; omega
  have hdiv : 2 ^ r ≤ n / 4 := by
    have h4 : 4 * 2 ^ r = 2 ^ b := by
      have : b = r + 2 := by omega
      rw [this, Nat.pow_add]; ring
    omega
  have hsq : r * r ≤ 2 ^ r := sq_le_two_pow hr4
  have hexp : c + (b + 1) * k ≤ r * r := by
    have hrB : B ≤ r := by dsimp only [r]; omega
    have hb_eq : b + 1 = r + 3 := by omega
    rw [hb_eq]; dsimp only [B] at hrB; nlinarith
  have hc : c ≤ 2 ^ c := by have := Nat.lt_two_pow_self (n := c); omega
  calc c * (n + 1) ^ k
      ≤ 2 ^ c * (2 ^ (b + 1)) ^ k := Nat.mul_le_mul hc (Nat.pow_le_pow_left hn1 k)
    _ = 2 ^ (c + (b + 1) * k) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ ≤ 2 ^ (n / 4) := Nat.pow_le_pow_right (by decide) (Nat.le_trans hexp (Nat.le_trans hsq hdiv))

/-- `PolyFn` producing `List.replicate (c * (x.length + 1)) false`. -/
theorem polyFn_replicate_mul (c : Nat) :
    PolyFn (fun x : Word => List.replicate (c * (x.length + 1)) false) := by
  let stepFn : Word → Word → Bool → Word := fun _ acc _ =>
    if (fstWord acc).isEmpty then acc
    else pairWord (fstWord acc).tail (List.replicate c false ++ sndWord acc)
  have hstep : PolyFn (fun z => stepFn (fstWord z) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))) := by
    let accE := polyFn_fst (polyFn_snd polyFn_id)
    exact polyFn_of_eq
      (polyFn_ite (polyFn_isNil (polyFn_fst accE)) accE
        (polyFn_pair (polyFn_tailW (polyFn_fst accE))
          (polyFn_append (polyFn_const (List.replicate c false)) (polyFn_snd accE))))
      fun z => by dsimp only [stepFn]; cases (fstWord (fstWord (sndWord z))).isEmpty <;> simp [isTrueHead]
  have hloop := polyFn_boundedLoop polyFn_id
    (polyFn_pair polyFn_id (polyFn_const (List.replicate c false))) hstep
    (fun x acc => (fstWord acc).length * c + (sndWord acc).length ≤ c * (x.length + 1) ∧
      (fstWord acc).length ≤ x.length ∧ acc = pairWord (fstWord acc) (sndWord acc))
    (2 + c + 2) 1
    (fun x acc h => by rw [h.2.2, pairWord_length]; simp only [Nat.pow_one]; nlinarith)
    (fun x => by simp; nlinarith)
    (fun x acc _ h => by
      rcases h with ⟨h1, h2, h3⟩; dsimp only [stepFn]
      cases hf : fstWord acc with
      | nil => simp only [List.isEmpty_nil, ↓reduceIte]; exact ⟨h1, h2, h3⟩
      | cons b bs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
            sndWord_pairWord, List.tail_cons, List.length_append, List.length_replicate]
          rw [hf, List.length_cons] at h1 h2
          exact ⟨by nlinarith, by omega, by simp⟩)
  have hfold : ∀ (k : Nat) (bs rem acc : Word), bs.length = k → rem.length = k →
      bs.foldl (stepFn []) (pairWord rem acc) = pairWord [] (List.replicate (c * k) false ++ acc) := by
    intro k; induction k with
    | zero => intro bs rem acc hb hr; cases bs <;> cases rem <;> simp at hb hr ⊢
    | succ k ih =>
        intro bs rem acc hb hr
        cases bs with | nil => simp at hb | cons b bs =>
        cases rem with | nil => simp at hr | cons r rs =>
        have hst : stepFn [] (pairWord (r :: rs) acc) b = pairWord rs (List.replicate c false ++ acc) := by
          simp [stepFn]
        rw [List.foldl_cons, hst, ih bs rs (List.replicate c false ++ acc)
          (by simp at hb; omega) (by simp at hr; omega)]
        congr 1; rw [← List.append_assoc, ← List.replicate_add]
        exact congrArg (fun m => List.replicate m false ++ acc) (by ring)
  exact polyFn_of_eq (polyFn_snd hloop) fun x => by
    have hf := hfold x.length x x (List.replicate c false) rfl rfl
    have hst : stepFn x = stepFn [] := rfl
    rw [hst, hf]; simp only [sndWord_pairWord, ← List.replicate_add]
    exact congrArg (fun m => List.replicate m false) (by ring)

/-- `ExpFn` producing `List.replicate (2 ^ (f x).length) false` for any linear-length `PolyFn f`. -/
theorem expFn_expZeros_of_poly {f : Word → Word} (hf : PolyFn f) (a b : Nat)
    (hlin : ∀ x : Word, (f x).length ≤ a * x.length + b) :
    ExpFn (fun x : Word => List.replicate (2 ^ (f x).length) false) := by
  let stepFn : Word → Word → Bool → Word := fun _ acc _ =>
    if (fstWord acc).isEmpty then acc
    else pairWord (fstWord acc).tail (sndWord acc ++ sndWord acc)
  have hstep : PolyFn (fun z => stepFn (fstWord z) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))) := by
    let accE := polyFn_fst (polyFn_snd polyFn_id)
    exact polyFn_of_eq
      (polyFn_ite (polyFn_isNil (polyFn_fst accE)) accE
        (polyFn_pair (polyFn_tailW (polyFn_fst accE))
          (polyFn_append (polyFn_snd accE) (polyFn_snd accE))))
      fun z => by dsimp only [stepFn]; cases (fstWord (fstWord (sndWord z))).isEmpty <;> simp [isTrueHead]
  have hloop := expFn_boundedLoop_polyStep (expFn_of_polyFn hf)
    (expFn_of_polyFn (polyFn_pair hf (polyFn_const [false]))) hstep
    (fun x acc => (sndWord acc).length * 2 ^ (fstWord acc).length ≤ 2 ^ (f x).length ∧
      (fstWord acc).length ≤ (f x).length ∧ acc = pairWord (fstWord acc) (sndWord acc))
    (a + b + 4)
    (fun x acc h => by
      rcases h with ⟨h1, h2, h3⟩
      have hpos : 1 ≤ 2 ^ (fstWord acc).length := Nat.one_le_pow _ _ (by decide)
      have hsnd : (sndWord acc).length ≤ 2 ^ (f x).length := by nlinarith
      have hfst : (fstWord acc).length ≤ 2 ^ (f x).length :=
        Nat.le_trans h2 (Nat.le_of_lt (Nat.lt_two_pow_self))
      have hfl : 2 ^ (f x).length ≤ 2 ^ ((a + b) * (x.length + 1)) := by
        apply Nat.pow_le_pow_right (by decide); have := hlin x; nlinarith
      have h1' : 1 ≤ 2 ^ ((a + b) * (x.length + 1)) := Nat.one_le_pow _ _ (by decide)
      rw [h3, pairWord_length]
      calc 2 * (fstWord acc).length + (sndWord acc).length + 1
          ≤ 4 * 2 ^ ((a + b) * (x.length + 1)) := by omega
        _ = 2 ^ (2 + (a + b) * (x.length + 1)) := by rw [Nat.pow_add]
        _ ≤ 2 ^ ((a + b + 4) * (x.length + 1)) := by apply Nat.pow_le_pow_right (by decide); nlinarith)
    (fun x => by simp)
    (fun x acc _ h => by
      rcases h with ⟨h1, h2, h3⟩; dsimp only [stepFn]
      cases hfw : fstWord acc with
      | nil => simp only [List.isEmpty_nil, ↓reduceIte]; exact ⟨h1, h2, h3⟩
      | cons c cs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
            sndWord_pairWord, List.tail_cons, List.length_append]
          rw [hfw, List.length_cons, Nat.pow_succ] at h1
          rw [hfw, List.length_cons] at h2
          exact ⟨by nlinarith, by omega, by simp⟩)
  have hfold : ∀ (k : Nat) (bs rem : Word) (m : Nat), bs.length = k → rem.length = k →
      bs.foldl (stepFn []) (pairWord rem (List.replicate m false)) =
        pairWord [] (List.replicate (m * 2 ^ k) false) := by
    intro k; induction k with
    | zero => intro bs rem m hb hr; cases bs <;> cases rem <;> simp at hb hr ⊢
    | succ k ih =>
        intro bs rem m hb hr
        cases bs with | nil => simp at hb | cons c cs =>
        cases rem with | nil => simp at hr | cons r rs =>
        have hst : stepFn [] (pairWord (r :: rs) (List.replicate m false)) c =
            pairWord rs (List.replicate (2 * m) false) := by
          simp only [stepFn, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, ← List.replicate_add]
          congr 2; omega
        rw [List.foldl_cons, hst, ih cs rs (2 * m) (by simp at hb; omega) (by simp at hr; omega)]
        congr 2; rw [Nat.pow_succ]; ring
  exact expFn_of_eq (expFn_snd hloop) fun x => by
    have hf' := hfold (f x).length (f x) (f x) 1 rfl rfl
    simp only [List.replicate_one, Nat.one_mul] at hf'
    have hst : stepFn x = stepFn [] := rfl
    rw [hst, hf']; simp

/-- Universal `E`-complete language `K_E`: on `z = pairWord code (pairWord arg pad)`, simulates
`decodeProg (bitsToNat code)` on `[arg]` for `2 ^ z.length` steps and accepts iff it halts with a
`true`-headed word. -/
def universalELang (z : Word) : Bool :=
  match evalOW (2 ^ z.length) (fun _ => false) [fstWord (sndWord z)]
      (decodeProg (bitsToNat (fstWord z))) with
  | none => false
  | some (v, _, _) => isTrueHead v

/-- `universalELang` belongs to concrete `InE`. -/
theorem universalELang_inE : InE universalELang := by
  rw [← expFn_iff_inE]
  have hbud : ExpFn (fun z : Word => List.replicate (2 ^ z.length) false) :=
    expFn_expZeros_of_poly polyFn_id 1 0 fun z => by omega
  have hsim := expFn_simProg (expFn_fst expFn_id) (expFn_fst (expFn_snd expFn_id)) hbud
  have hbit := expFn_ite (expFn_tailW hsim) (expFn_const [true]) (expFn_const [false])
  exact expFn_of_eq hbit fun z => by
    simp only [universalELang, List.length_replicate]
    cases h : evalOW (2 ^ z.length) (fun _ => false) [fstWord (sndWord z)]
        (decodeProg (bitsToNat (fstWord z))) with
    | none => rfl
    | some res =>
        rcases res with ⟨v, r, q⟩
        cases v with | nil => rfl | cons b bs => cases b <;> rfl

/-- `universalELang` is `≤_m^p`-complete for `InE`. -/
theorem universalELang_m_complete : IsComplete InE RedM universalELang := by
  refine ⟨universalELang_inE, fun L hL => ?_⟩
  rcases hL with ⟨w⟩
  let code := natToBits (encodeProg w.prog)
  let f : Word → Word := fun x =>
    pairWord code (pairWord x (List.replicate (w.coeff * (x.length + 1)) false))
  have hf : PolyFn f :=
    polyFn_pair (polyFn_const code) (polyFn_pair polyFn_id (polyFn_replicate_mul w.coeff))
  refine ⟨f, hf, fun x => ?_⟩
  obtain ⟨r, hr⟩ := w.spec x
  have hlen : w.coeff * (x.length + 1) ≤ (f x).length := by
    dsimp only [f]; simp only [pairWord_length, List.length_replicate]; omega
  have hmono := evalOW_fuel_mono (Nat.pow_le_pow_right (by decide) hlen) hr
  simp only [universalELang, f, fstWord_pairWord, sndWord_pairWord, code, bitsToNat_natToBits,
    decodeProg_encodeProg, hmono]
  cases L x <;> rfl

/-- Direct diagonal language `diagP ∈ InE \ InP`: simulates `decodeProg (bitsToNat (fstWord z))`
on `[z]` for `2 ^ z.length` steps and flips its output bit. -/
def diagP (z : Word) : Bool :=
  match evalOW (2 ^ z.length) (fun _ => false) [z] (decodeProg (bitsToNat (fstWord z))) with
  | none => false
  | some (v, _, _) => !isTrueHead v

/-- `diagP` belongs to concrete `InE`. -/
theorem diagP_inE : InE diagP := by
  rw [← expFn_iff_inE]
  have hbud : ExpFn (fun z : Word => List.replicate (2 ^ z.length) false) :=
    expFn_expZeros_of_poly polyFn_id 1 0 fun z => by omega
  have hsim := expFn_simProg (expFn_fst expFn_id) expFn_id hbud
  have hout := expFn_ite hsim
    (expFn_ite (expFn_tailW hsim) (expFn_const [false]) (expFn_const [true]))
    (expFn_const [false])
  exact expFn_of_eq hout fun z => by
    simp only [diagP, List.length_replicate]
    cases h : evalOW (2 ^ z.length) (fun _ => false) [z]
        (decodeProg (bitsToNat (fstWord z))) with
    | none => rfl
    | some res =>
        rcases res with ⟨v, r, q⟩
        cases v with | nil => rfl | cons b bs => cases b <;> rfl

/-- Unconditional separation `E ≠ P`: `diagP ∉ InP`. -/
theorem diagP_not_inP : ¬ InP diagP := by
  rintro ⟨w⟩
  obtain ⟨N, hN⟩ := exists_threshold_poly_le_two_pow_quarter w.coeff w.deg
  let code := natToBits (encodeProg w.prog)
  let z := pairWord code (List.replicate N false)
  have hz_ge : N ≤ z.length := by dsimp only [z]; simp; omega
  have hle : w.coeff * (z.length + 1) ^ w.deg ≤ 2 ^ z.length :=
    Nat.le_trans (hN z.length hz_ge) (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _))
  obtain ⟨r, hr⟩ := w.spec z
  have hmono := evalOW_fuel_mono hle hr
  have hdiag : diagP z = !diagP z := by
    conv_lhs => unfold diagP
    simp only [z, fstWord_pairWord, code, bitsToNat_natToBits, decodeProg_encodeProg, hmono]
    cases diagP z <;> rfl
  cases h : diagP z <;> rw [h] at hdiag <;> cases hdiag

/-- Every `≤_T^p`-hard language for `InE` is non-trivial (contains both a `true` and a `false` word). -/
theorem inE_hard_nontrivial {A : Lang} (hA : IsHard InE RedT A) :
    ∃ w₁ w₀ : Word, A w₁ = true ∧ A w₀ = false := by
  have h1 : ∃ w₁, A w₁ = true := by
    by_contra hall
    push Not at hall
    have hAp : InP A := polyFn_of_eq (polyFn_const [false]) fun x => by
      have hx := hall x; cases hAx : A x <;> simp_all
    exact diagP_not_inP (inP_closed_under_redT (hA diagP diagP_inE) hAp)
  have h0 : ∃ w₀, A w₀ = false := by
    by_contra hall
    push Not at hall
    have hAp : InP A := polyFn_of_eq (polyFn_const [true]) fun x => by
      have hx := hall x; cases hAx : A x <;> simp_all
    exact diagP_not_inP (inP_closed_under_redT (hA diagP diagP_inE) hAp)
  exact ⟨h1.choose, h0.choose, h1.choose_spec, h0.choose_spec⟩

/-! ## Section 2: Watanabe Tower Schedule & Effective Program-Tuple Enumerations -/

/-- Doubly-exponential Watanabe stage tower `tower 0 = 16`, `tower (e + 1) = 2 ^ tower e`. -/
def tower : Nat → Nat
  | 0 => 16
  | e + 1 => 2 ^ tower e

/-- Stage simulation budget `stageBud e = 2 ^ (tower e / 4)`. -/
def stageBud (e : Nat) : Nat := 2 ^ (tower e / 4)

/-- Explicit polynomial time envelope `polyBound e n = n ^ e + e` for stage `e`. -/
def polyBound (e n : Nat) : Nat := n ^ e + e

/-- Every tower level is at least `16`. -/
theorem tower_ge_16 : ∀ e : Nat, 16 ≤ tower e
  | 0 => Nat.le_refl 16
  | e + 1 => by
      have h := tower_ge_16 e
      have h1 : 2 ^ 16 ≤ 2 ^ tower e := Nat.pow_le_pow_right (by decide) h
      dsimp only [tower]; omega

/-- `tower` is strictly increasing. -/
theorem tower_strictMono : StrictMono tower :=
  strictMono_nat_of_lt_succ fun e => Nat.lt_two_pow_self (n := tower e)

/-- `e < tower e` for every stage `e`. -/
theorem lt_tower (e : Nat) : e < tower e := by
  induction e with
  | zero => decide
  | succ e ih => exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ih) (tower_strictMono (Nat.lt_succ_self e))

/-- Exponential isolation: `tower e + stageBud e + 16 < tower (e + 1)` for every stage `e`. -/
theorem tower_succ_gt (e : Nat) : tower e + stageBud e + 16 < tower (e + 1) := by
  have ht := tower_ge_16 e
  have hdiv : tower e ≤ 4 * (tower e / 4) + 3 := by omega
  have h1 : tower e + 16 ≤ 2 ^ (tower e / 4 + 2) := by
    have hlog : tower e / 4 ≥ 4 := by omega
    have hsq := sq_le_two_pow hlog
    have h4 : 4 * (tower e / 4) * (tower e / 4) ≤ 2 ^ (tower e / 4 + 2) := by
      rw [Nat.pow_add]; nlinarith
    nlinarith
  have h2 : stageBud e ≤ 2 ^ (tower e / 4 + 2) := by
    dsimp only [stageBud]; apply Nat.pow_le_pow_right (by decide); omega
  have h3 : 2 * 2 ^ (tower e / 4 + 2) < 2 ^ tower e := by
    calc 2 * 2 ^ (tower e / 4 + 2)
        = 2 ^ (tower e / 4 + 2 + 1) := (Nat.pow_succ' (n := tower e / 4 + 2)).symm
      _ < 2 ^ tower e := Nat.pow_lt_pow_right (by decide) (by omega)
  dsimp only [tower]; omega

/-- For any polynomial `c * (n + 1) ^ k`, all sufficiently large stages satisfy
`c * (tower e + 1) ^ k ≤ stageBud e`. -/
theorem exists_stage_dominating_poly (c k : Nat) :
    ∃ E₀ : Nat, ∀ e : Nat, E₀ ≤ e → c * (tower e + 1) ^ k ≤ stageBud e := by
  obtain ⟨N, hN⟩ := exists_threshold_poly_le_two_pow_quarter c k
  refine ⟨N, fun e he => hN (tower e) (Nat.le_trans he (Nat.le_of_lt (lt_tower e)))⟩

/-- Stage budget fits strictly inside `2 ^ n` whenever `tower e ≤ 2 * n + 2`. -/
theorem tower_add_stageBud_lt_two_pow (e n : Nat) (h : tower e ≤ 2 * n + 2) :
    tower e + stageBud e < 2 ^ n := by
  have ht := tower_ge_16 e
  have hdiv : tower e ≤ 4 * (tower e / 4) + 3 := by omega
  have h1 : tower e ≤ 2 ^ (tower e / 4 + 1) := by
    have h4 : 4 ≤ tower e / 4 := by omega
    have hsq := sq_le_two_pow h4
    have h2 : 2 * ((tower e / 4) * (tower e / 4)) ≤ 2 ^ (tower e / 4 + 1) := by
      rw [Nat.pow_succ]; nlinarith
    nlinarith
  have h2 : stageBud e < 2 ^ (tower e / 4 + 1) := by
    dsimp only [stageBud]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h3 : 2 * 2 ^ (tower e / 4 + 1) ≤ 2 ^ n := by
    rw [← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Unique stage index `stageOfLen n` such that `tower (stageOfLen n) ≤ n < tower (stageOfLen n + 1)`
whenever `16 ≤ n`. -/
def stageOfLenAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
      let e := stageOfLenAux fuel n
      if tower (e + 1) ≤ n then e + 1 else e

/-- Stage index of word length `n` (`0` when `n < 16`). -/
def stageOfLen (n : Nat) : Nat := stageOfLenAux n n

private theorem stageOfLenAux_spec (n : Nat) (hn : 16 ≤ n) :
    ∀ k : Nat, tower (stageOfLenAux k n) ≤ n ∧
      (stageOfLenAux k n < k → n < tower (stageOfLenAux k n + 1))
  | 0 => ⟨by simpa [stageOfLenAux, tower] using hn, by omega⟩
  | k + 1 => by
      obtain ⟨hle, hlt⟩ := stageOfLenAux_spec n hn k
      simp only [stageOfLenAux]
      split_ifs with hnext
      · refine ⟨hnext, fun h => ?_⟩
        exfalso
        have hk : stageOfLenAux k n < k := by omega
        exact Nat.not_lt_of_ge hnext (hlt hk)
      · exact ⟨hle, fun _ => Nat.lt_of_not_ge hnext⟩

/-- Exact bracketing theorem for `stageOfLen`: `tower e ≤ n < tower (e + 1)` whenever `16 ≤ n`. -/
theorem stageOfLen_spec {n : Nat} (hn : 16 ≤ n) :
    tower (stageOfLen n) ≤ n ∧ n < tower (stageOfLen n + 1) := by
  obtain ⟨hle, hlt⟩ := stageOfLenAux_spec n hn n
  exact ⟨hle, hlt (Nat.lt_of_lt_of_le (lt_tower _) hle)⟩

/-- Uniqueness of the tower stage interval containing `n`. -/
theorem stageOfLen_unique {n e : Nat} (hlo : tower e ≤ n) (hhi : n < tower (e + 1)) :
    stageOfLen n = e := by
  have hn : 16 ≤ n := Nat.le_trans (tower_ge_16 e) hlo
  obtain ⟨h1, h2⟩ := stageOfLen_spec hn
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := tower_strictMono.monotone (Nat.succ_le_of_lt hlt)
    have : tower (stageOfLen n + 1) ≤ tower e := this; omega
  · have := tower_strictMono.monotone (Nat.succ_le_of_lt hgt)
    have : tower (e + 1) ≤ tower (stageOfLen n) := this; omega

/-- `stageOfLen (tower e) = e`. -/
@[simp] theorem stageOfLen_tower (e : Nat) : stageOfLen (tower e) = e :=
  stageOfLen_unique (Nat.le_refl _) (tower_strictMono (Nat.lt_succ_self e))

/-- LSB-first binary increment on bit words. -/
def incBits : Word → Word
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: incBits bs

/-- `incBits` increments `bitsToNat` by `1`. -/
@[simp] theorem bitsToNat_incBits (w : Word) : bitsToNat (incBits w) = bitsToNat w + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> (simp [incBits, bitsToNat, ih]; omega)

/-- `incBits` increases word length by at most `1`. -/
theorem incBits_length_le (w : Word) : (incBits w).length ≤ w.length + 1 := by
  induction w with
  | nil => simp [incBits]
  | cons b bs ih => cases b <;> (simp [incBits]; try omega)

/-- `natToBits 0 = []`. -/
@[simp] theorem natToBits_zero : natToBits 0 = [] := by unfold natToBits; rfl

/-- Recursive unfolding of `natToBits` on positive inputs. -/
theorem natToBits_succ (m : Nat) :
    natToBits (m + 1) = decide ((m + 1) % 2 = 1) :: natToBits ((m + 1) / 2) := by
  conv_lhs => unfold natToBits
  simp only [List.cons.injEq, and_true]
  rw [Bool.eq_iff_iff]; simp

private theorem incBits_natToBits (n : Nat) : incBits (natToBits n) = natToBits (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBits_succ, incBits]
      | succ m =>
          rw [natToBits_succ m, natToBits_succ (m + 1)]
          by_cases heven : (m + 1) % 2 = 0
          · have hdiv : (m + 2) / 2 = (m + 1) / 2 := by omega
            have hmod : (m + 2) % 2 = 1 := by omega
            simp [heven, hmod, hdiv, incBits]
          · have hmod1 : (m + 1) % 2 = 1 := by omega
            have hmod2 : (m + 2) % 2 = 0 := by omega
            have hdiv : (m + 2) / 2 = (m + 1) / 2 + 1 := by omega
            have hlt : (m + 1) / 2 < m + 1 := by omega
            simp [hmod1, hmod2, hdiv, incBits, ih _ hlt]

/-- Iterating `incBits` `n` times from `[]` produces `natToBits n`. -/
theorem foldl_incBits_replicate (n : Nat) :
    (List.replicate n false).foldl (fun a _ => incBits a) [] = natToBits n := by
  induction n with
  | zero => rw [natToBits]; rfl
  | succ n ih =>
      rw [List.replicate_succ', List.foldl_append, ih]
      simp [incBits_natToBits]

/-- `PolyFn` for `incBits`. -/
theorem polyFn_incBits : PolyFn incBits := by
  let stepFn : Word → Word → Bool → Word := fun _ acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    let carry := isTrueHead (fstWord st); let rev := sndWord st
    if rem.isEmpty then acc
    else
      let b := isTrueHead rem
      if carry then pairWord rem.tail (pairWord [b] ((!b) :: rev))
      else pairWord rem.tail (pairWord [false] (b :: rev))
  have hstep : PolyFn (fun z => stepFn (fstWord z) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))) := by
    let accE := polyFn_fst (polyFn_snd polyFn_id)
    let remE := polyFn_fst accE
    let stE := polyFn_snd accE
    let revE := polyFn_snd stE
    let carryBranch := polyFn_ite remE
      (polyFn_pair (polyFn_tailW remE) (polyFn_pair (polyFn_const [true]) (polyFn_consBit false revE)))
      (polyFn_pair (polyFn_tailW remE) (polyFn_pair (polyFn_const [false]) (polyFn_consBit true revE)))
    let noCarryBranch := polyFn_ite remE
      (polyFn_pair (polyFn_tailW remE) (polyFn_pair (polyFn_const [false]) (polyFn_consBit true revE)))
      (polyFn_pair (polyFn_tailW remE) (polyFn_pair (polyFn_const [false]) (polyFn_consBit false revE)))
    exact polyFn_of_eq
      (polyFn_ite (polyFn_isNil remE) accE (polyFn_ite (polyFn_fst stE) carryBranch noCarryBranch))
      fun z => by
        dsimp only [stepFn]
        cases (fstWord (fstWord (sndWord z))).isEmpty with
        | true => simp [isTrueHead]
        | false =>
            cases isTrueHead (fstWord (sndWord (fstWord (sndWord z)))) <;>
              cases isTrueHead (fstWord (fstWord (sndWord z))) <;> simp [isTrueHead]
  have hloop := polyFn_boundedLoop polyFn_id
    (polyFn_pair polyFn_id (polyFn_pair (polyFn_const [true]) (polyFn_const []))) hstep
    (fun w acc => ∃ (rem rev : Word) (c : Bool),
      acc = pairWord rem (pairWord [c] rev) ∧ rem.length + rev.length ≤ w.length) 5 1
    (fun w acc h => by
      rcases h with ⟨rem, rev, c, rfl, hl⟩
      simp only [pairWord_length, List.length_singleton, Nat.pow_one]; omega)
    (fun w => ⟨w, [], true, rfl, by simp⟩)
    (fun w acc _ h => by
      rcases h with ⟨rem, rev, c, rfl, hl⟩
      cases rem with
      | nil => exact ⟨[], rev, c, by simp [stepFn], hl⟩
      | cons b bs =>
          have hb : isTrueHead (b :: bs) = b := by cases b <;> rfl
          have hc : isTrueHead [c] = c := by cases c <;> rfl
          cases c with
          | true =>
              refine ⟨bs, (!b) :: rev, b, by simp [stepFn, hb, hc], by simp at hl ⊢; omega⟩
          | false =>
              refine ⟨bs, b :: rev, false, by simp [stepFn, hb, hc], by simp at hl ⊢; omega⟩)
  have hfold : ∀ (k : Nat) (bs rem rev : Word) (c : Bool), bs.length = k → rem.length = k →
      bs.foldl (stepFn []) (pairWord rem (pairWord [c] rev)) =
        let out := if c then incBits rem else rem
        let carryOut := c && rem.all id
        pairWord [] (pairWord [carryOut] ((if carryOut then out.take k else out).reverse ++ rev)) := by
    intro k; induction k with
    | zero =>
        intro bs rem rev c hb hr
        cases bs <;> cases rem <;> simp at hb hr ⊢
        cases c <;> simp
    | succ k ih =>
        intro bs rem rev c hb hr
        cases bs with | nil => simp at hb | cons b bs =>
        cases rem with | nil => simp at hr | cons r rs =>
        have hr' : isTrueHead (r :: rs) = r := by cases r <;> rfl
        have hc' : isTrueHead [c] = c := by cases c <;> rfl
        cases c with
        | false =>
            have hst : stepFn [] (pairWord (r :: rs) (pairWord [false] rev)) b =
                pairWord rs (pairWord [false] (r :: rev)) := by simp [stepFn, hr', hc']
            rw [List.foldl_cons, hst]
            simpa [List.reverse_cons, List.append_assoc] using
              ih bs rs (r :: rev) false (by simp at hb; omega) (by simp at hr; omega)
        | true =>
            have hst : stepFn [] (pairWord (r :: rs) (pairWord [true] rev)) b =
                pairWord rs (pairWord [r] ((!r) :: rev)) := by simp [stepFn, hr', hc']
            rw [List.foldl_cons, hst, ih bs rs ((!r) :: rev) r (by simp at hb; omega) (by simp at hr; omega)]
            cases r with
            | false => simp [incBits, List.reverse_cons, List.append_assoc]
            | true =>
                cases hall : rs.all id with
                | true => simp [incBits, hall, List.reverse_cons, List.append_assoc]
                | false => simp [incBits, hall, List.reverse_cons, List.append_assoc]
  have hinc_all_true : ∀ (rem : Word), rem.all id = true →
      incBits rem = List.replicate rem.length false ++ [true] := by
    intro rem; induction rem with
    | nil => intro _; rfl
    | cons r rs ih =>
        intro h; cases r with
        | false => simp at h
        | true => simp only [List.all_cons, id_eq, Bool.true_and] at h; simp [incBits, ih h, List.replicate_succ]
  have hfinal := polyFn_ite (polyFn_fst (polyFn_snd hloop))
    (polyFn_append (polyFn_comp polyFn_reverse (polyFn_snd (polyFn_snd hloop))) (polyFn_const [true]))
    (polyFn_comp polyFn_reverse (polyFn_snd (polyFn_snd hloop)))
  exact polyFn_of_eq hfinal fun w => by
    have hf := hfold w.length w w [] true rfl rfl
    have hst : stepFn w = stepFn [] := rfl
    rw [hst, hf]; dsimp only
    cases hall : w.all id with
    | true =>
        simp only [Bool.true_and, sndWord_pairWord, fstWord_pairWord, isTrueHead, ↓reduceIte,
          List.append_nil, List.reverse_reverse, hinc_all_true w hall]
        rw [List.take_left' (by simp)]
    | false =>
        simp [isTrueHead]

/-- `PolyFn` converting a unary word `w` into `natToBits w.length`. -/
theorem polyFn_lenToBits : PolyFn (fun w : Word => natToBits w.length) := by
  let stepFn : Word → Word → Bool → Word := fun _ acc _ =>
    if (fstWord acc).isEmpty then acc else pairWord (fstWord acc).tail (incBits (sndWord acc))
  have hst : PolyFn (fun z => stepFn (fstWord z) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))) := by
    let accE := polyFn_fst (polyFn_snd polyFn_id)
    exact polyFn_of_eq
      (polyFn_ite (polyFn_isNil (polyFn_fst accE)) accE
        (polyFn_pair (polyFn_tailW (polyFn_fst accE)) (polyFn_comp polyFn_incBits (polyFn_snd accE))))
      fun z => by dsimp only [stepFn]; cases (fstWord (fstWord (sndWord z))).isEmpty <;> simp [isTrueHead]
  have hl := polyFn_boundedLoop polyFn_id (polyFn_pair polyFn_id (polyFn_const [])) hst
    (fun w acc => ∃ (rem : Word) (m : Nat),
      acc = pairWord rem (natToBits m) ∧ rem.length + m ≤ w.length) 4 1
    (fun w acc h => by
      rcases h with ⟨rem, m, rfl, hl⟩
      have := natToBits_length_le m; simp only [pairWord_length, Nat.pow_one]; omega)
    (fun w => ⟨w, 0, by simp, by simp⟩)
    (fun w acc _ h => by
      rcases h with ⟨rem, m, rfl, hl⟩
      cases rem with
      | nil => exact ⟨[], m, by simp [stepFn], hl⟩
      | cons b bs =>
          refine ⟨bs, m + 1, by simp [stepFn, incBits_natToBits], by simp at hl ⊢; omega⟩)
  exact polyFn_of_eq (polyFn_snd hl) fun w => by
    have hfold : ∀ (k : Nat) (bs rem : Word) (m : Nat), bs.length = k → rem.length = k →
        bs.foldl (stepFn []) (pairWord rem (natToBits m)) = pairWord [] (natToBits (m + k)) := by
      intro k; induction k with
      | zero => intro bs rem m hb hr; cases bs <;> cases rem <;> simp at hb hr ⊢
      | succ k ih =>
          intro bs rem m hb hr
          cases bs with | nil => simp at hb | cons b bs =>
          cases rem with | nil => simp at hr | cons r rs =>
          have hs : stepFn [] (pairWord (r :: rs) (natToBits m)) b =
              pairWord rs (natToBits (m + 1)) := by simp [stepFn, incBits_natToBits]
          rw [List.foldl_cons, hs, ih bs rs (m + 1) (by simp at hb; omega) (by simp at hr; omega)]
          congr 2; omega
    have hf := hfold w.length w w 0 rfl rfl
    simp only [natToBits_zero, Nat.zero_add] at hf
    have hst' : stepFn w = stepFn [] := rfl
    rw [hst', hf]; simp

/-- `PolyFn` comparing word lengths: `pairWord a b ↦ [a.length ≤ b.length]`. -/
theorem polyFn_lenLe : PolyFn (fun z : Word => [decide ((fstWord z).length ≤ (sndWord z).length)]) := by
  let stepFn : Word → Word → Bool → Word := fun _ acc _ =>
    if (fstWord acc).isEmpty then acc
    else if (sndWord acc).isEmpty then acc
    else pairWord (fstWord acc).tail (sndWord acc).tail
  have hstep : PolyFn (fun z => stepFn (fstWord z) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))) := by
    let accE := polyFn_fst (polyFn_snd polyFn_id)
    exact polyFn_of_eq
      (polyFn_ite (polyFn_isNil (polyFn_fst accE)) accE
        (polyFn_ite (polyFn_isNil (polyFn_snd accE)) accE
          (polyFn_pair (polyFn_tailW (polyFn_fst accE)) (polyFn_tailW (polyFn_snd accE)))))
      fun z => by
        dsimp only [stepFn]
        cases (fstWord (fstWord (sndWord z))).isEmpty with
        | true => simp [isTrueHead]
        | false => cases (sndWord (fstWord (sndWord z))).isEmpty <;> simp [isTrueHead]
  have hloop := polyFn_boundedLoop (polyFn_fst polyFn_id) polyFn_id hstep
    (fun z acc => (fstWord acc).length ≤ z.length ∧ (sndWord acc).length ≤ z.length ∧ acc.length ≤ 3 * z.length + 1)
    4 1
    (fun z acc h => by have := h.2.2; simp only [Nat.pow_one]; omega)
    (fun z => ⟨fstWord_length_le z, sndWord_length_le z, by omega⟩)
    (fun z acc _ h => by
      rcases h with ⟨h1, h2, h3⟩; dsimp only [stepFn]
      cases hf : fstWord acc with
      | nil => simp only [List.isEmpty_nil, ↓reduceIte]; exact ⟨h1, h2, h3⟩
      | cons a as =>
          cases hs : sndWord acc with
          | nil => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]; exact ⟨h1, h2, h3⟩
          | cons b bs =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
                sndWord_pairWord, List.tail_cons, pairWord_length]
              rw [hf, List.length_cons] at h1; rw [hs, List.length_cons] at h2
              exact ⟨by omega, by omega, by omega⟩)
  have hfold : ∀ (k : Nat) (bs a b : Word), bs.length = k → a.length ≤ k →
      (fstWord (bs.foldl (stepFn []) (pairWord a b))).isEmpty = decide (a.length ≤ b.length) := by
    intro k; induction k with
    | zero => intro bs a b hb ha; cases bs <;> cases a <;> simp at hb ha ⊢
    | succ k ih =>
        intro bs a b hb ha
        cases bs with | nil => simp at hb | cons c cs =>
        cases a with
        | nil =>
            have hs : stepFn [] (pairWord [] b) c = pairWord [] b := by simp [stepFn]
            rw [List.foldl_cons, hs]; simpa using ih cs [] b (by simp at hb; omega) (by simp)
        | cons x xs =>
            cases b with
            | nil =>
                have hs : stepFn [] (pairWord (x :: xs) []) c = pairWord (x :: xs) [] := by simp [stepFn]
                have hfix : ∀ l : Word, l.foldl (stepFn []) (pairWord (x :: xs) []) = pairWord (x :: xs) [] := by
                  intro l; induction l with | nil => rfl | cons d ds ihd => rw [List.foldl_cons, hs, ihd]
                rw [List.foldl_cons, hs, hfix]; simp
            | cons y ys =>
                have hs : stepFn [] (pairWord (x :: xs) (y :: ys)) c = pairWord xs ys := by simp [stepFn]
                rw [List.foldl_cons, hs]
                simpa using ih cs xs ys (by simp at hb; omega) (by simp at ha; omega)
  exact polyFn_of_eq (polyFn_isNil (polyFn_fst hloop)) fun z => by
    cases hu : unpairWord z with
    | none =>
        have h1 : fstWord z = [] := by simp [fstWord, hu]
        have h2 : sndWord z = [] := by simp [sndWord, hu]
        simp [h1, h2]
    | some p =>
        have hz := unpairWord_sound hu
        have hst : stepFn z = stepFn [] := rfl
        rw [hst, hz]; simp only [fstWord_pairWord, sndWord_pairWord]
        congr 1; exact hfold p.1.length p.1 p.1 p.2 rfl (Nat.le_refl _)

/-- `PolyFn` computing `List.replicate (w.length / 4) false`. -/
theorem polyFn_div4 : PolyFn (fun w : Word => List.replicate (w.length / 4) false) := by
  let stepFn : Word → Word → Bool → Word := fun _ acc _ =>
    let r := fstWord acc; let out := sndWord acc
    if r.tail.tail.tail.isEmpty then acc else pairWord r.tail.tail.tail.tail (false :: out)
  have hstep : PolyFn (fun z => stepFn (fstWord z) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))) := by
    let accE := polyFn_fst (polyFn_snd polyFn_id)
    let r3 := polyFn_tailW (polyFn_tailW (polyFn_tailW (polyFn_fst accE)))
    exact polyFn_of_eq
      (polyFn_ite (polyFn_isNil r3) accE
        (polyFn_pair (polyFn_tailW r3) (polyFn_consBit false (polyFn_snd accE))))
      fun z => by
        dsimp only [stepFn]; cases (fstWord (fstWord (sndWord z))).tail.tail.tail.isEmpty <;> simp [isTrueHead]
  have hloop := polyFn_boundedLoop polyFn_id (polyFn_pair polyFn_id (polyFn_const [])) hstep
    (fun w acc => (fstWord acc).length + (sndWord acc).length ≤ w.length ∧
      acc = pairWord (fstWord acc) (sndWord acc)) 3 1
    (fun w acc h => by rw [h.2, pairWord_length]; simp only [Nat.pow_one]; omega)
    (fun w => by simp)
    (fun w acc _ h => by
      rcases h with ⟨hl, heq⟩; dsimp only [stepFn]
      cases h1 : fstWord acc with
      | nil =>
          simp only [List.tail_nil, List.isEmpty_nil, ↓reduceIte]
          exact ⟨by simpa [h1] using hl, by simpa [h1] using heq⟩
      | cons a₁ r₁ => cases r₁ with
        | nil =>
            simp only [List.tail_cons, List.tail_nil, List.isEmpty_nil, ↓reduceIte]
            exact ⟨by simpa [h1] using hl, by simpa [h1] using heq⟩
        | cons a₂ r₂ => cases r₂ with
          | nil =>
              simp only [List.tail_cons, List.tail_nil, List.isEmpty_nil, ↓reduceIte]
              exact ⟨by simpa [h1] using hl, by simpa [h1] using heq⟩
          | cons a₃ r₃ => cases r₃ with
            | nil =>
                simp only [List.tail_cons, List.isEmpty_nil, ↓reduceIte]
                exact ⟨by simpa [h1] using hl, by simpa [h1] using heq⟩
            | cons a₄ r₄ =>
                simp only [List.tail_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                  fstWord_pairWord, sndWord_pairWord, List.length_cons]
                rw [h1] at hl; simp only [List.length_cons] at hl
                exact ⟨by omega, by simp⟩)
  have hfold : ∀ (k : Nat) (bs rem : Word) (m : Nat), bs.length = k → rem.length ≤ k →
      sndWord (bs.foldl (stepFn []) (pairWord rem (List.replicate m false))) =
        List.replicate (m + rem.length / 4) false := by
    intro k; induction k with
    | zero => intro bs rem m hb hr; cases bs <;> cases rem <;> simp at hb hr ⊢
    | succ k ih =>
        intro bs rem m hb hr
        cases bs with | nil => simp at hb | cons b bs =>
        cases rem with
        | nil =>
            have hs : stepFn [] (pairWord [] (List.replicate m false)) b =
                pairWord [] (List.replicate m false) := by simp [stepFn]
            rw [List.foldl_cons, hs]; simpa using ih bs [] m (by simp at hb; omega) (by simp)
        | cons a₁ r₁ => cases r₁ with
          | nil =>
              have hs : stepFn [] (pairWord [a₁] (List.replicate m false)) b =
                  pairWord [a₁] (List.replicate m false) := by simp [stepFn]
              rw [List.foldl_cons, hs]
              have hfix : ∀ l : Word, l.foldl (stepFn []) (pairWord [a₁] (List.replicate m false)) =
                  pairWord [a₁] (List.replicate m false) := by
                intro l; induction l with | nil => rfl | cons d ds ihd => rw [List.foldl_cons, hs, ihd]
              rw [hfix]; simp
          | cons a₂ r₂ => cases r₂ with
            | nil =>
                have hs : stepFn [] (pairWord [a₁, a₂] (List.replicate m false)) b =
                    pairWord [a₁, a₂] (List.replicate m false) := by simp [stepFn]
                rw [List.foldl_cons, hs]
                have hfix : ∀ l : Word, l.foldl (stepFn []) (pairWord [a₁, a₂] (List.replicate m false)) =
                    pairWord [a₁, a₂] (List.replicate m false) := by
                  intro l; induction l with | nil => rfl | cons d ds ihd => rw [List.foldl_cons, hs, ihd]
                rw [hfix]; simp
            | cons a₃ r₃ => cases r₃ with
              | nil =>
                  have hs : stepFn [] (pairWord [a₁, a₂, a₃] (List.replicate m false)) b =
                      pairWord [a₁, a₂, a₃] (List.replicate m false) := by simp [stepFn]
                  rw [List.foldl_cons, hs]
                  have hfix : ∀ l : Word, l.foldl (stepFn []) (pairWord [a₁, a₂, a₃] (List.replicate m false)) =
                      pairWord [a₁, a₂, a₃] (List.replicate m false) := by
                    intro l; induction l with | nil => rfl | cons d ds ihd => rw [List.foldl_cons, hs, ihd]
                  rw [hfix]; simp
              | cons a₄ r₄ =>
                  have hs : stepFn [] (pairWord (a₁ :: a₂ :: a₃ :: a₄ :: r₄) (List.replicate m false)) b =
                      pairWord r₄ (List.replicate (m + 1) false) := by
                    simp only [stepFn, fstWord_pairWord, sndWord_pairWord, List.tail_cons,
                      List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.replicate_succ]
                  rw [List.foldl_cons, hs, ih bs r₄ (m + 1) (by simp at hb; omega) (by simp at hr; omega)]
                  congr 1; simp only [List.length_cons]; omega
  exact polyFn_of_eq (polyFn_snd hloop) fun w => by
    have hf := hfold w.length w w 0 rfl (Nat.le_refl _)
    have hst : stepFn w = stepFn [] := rfl
    rw [hst]; simpa using hf

private def cappedPow2Step (capW acc : Word) (_ : Bool) : Word :=
  if decide (acc.length ≤ capW.length) then acc ++ acc else acc

private theorem cappedPow2Step_fold (capW : Word) :
    ∀ (cur : Word) (m : Nat), 1 ≤ m →
      (cur.foldl (cappedPow2Step capW) (List.replicate m false)).length ≤
        max (2 * capW.length) m ∧
      (m * 2 ^ cur.length ≤ capW.length →
        cur.foldl (cappedPow2Step capW) (List.replicate m false) =
          List.replicate (m * 2 ^ cur.length) false) ∧
      (capW.length < m * 2 ^ cur.length →
        capW.length < (cur.foldl (cappedPow2Step capW) (List.replicate m false)).length)
  | [], m, _ => ⟨by simp, fun _ => by simp, fun h => by simpa using h⟩
  | _ :: cs, m, hm => by
      simp only [List.foldl_cons, cappedPow2Step, List.length_replicate, List.length_cons]
      split_ifs with hle
      · simp only [decide_eq_true_eq] at hle
        have hrep : List.replicate m false ++ List.replicate m false = List.replicate (2 * m) false := by
          rw [← List.replicate_add]; congr 1; omega
        rw [hrep]
        obtain ⟨h1, h2, h3⟩ := cappedPow2Step_fold capW cs (2 * m) (by omega)
        have hmul : 2 * m * 2 ^ cs.length = m * 2 ^ (cs.length + 1) := by rw [Nat.pow_succ]; ring
        rw [hmul] at h2 h3
        exact ⟨by omega, h2, h3⟩
      · simp only [decide_eq_true_eq, Nat.not_le] at hle
        have hfix : ∀ l : Word, l.foldl (cappedPow2Step capW) (List.replicate m false) =
            List.replicate m false := by
          intro l; induction l with | nil => rfl | cons d ds ihd =>
            rw [List.foldl_cons]
            have hdec : decide (m ≤ capW.length) = false := decide_eq_false (by omega)
            simp [cappedPow2Step, hdec, ihd]
        rw [hfix]
        refine ⟨by simp, fun h => ?_, fun _ => by simp; omega⟩
        have hpow : 1 ≤ 2 ^ (cs.length + 1) := Nat.one_le_pow _ _ (by decide)
        have hmle : m ≤ m * 2 ^ (cs.length + 1) := Nat.le_mul_of_pos_right m (by omega)
        omega

/-- `PolyFn` computing `cappedPow2 capW cur` (exact `2 ^ cur.length` zeros whenever `≤ capW.length`,
and strictly longer than `capW` otherwise). -/
theorem polyFn_cappedPow2 :
    PolyFn (fun z : Word => (sndWord z).foldl (cappedPow2Step (fstWord z)) [false]) := by
  have hstep : PolyFn (fun z => cappedPow2Step (fstWord (fstWord z)) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))) := by
    let accE := polyFn_fst (polyFn_snd polyFn_id)
    let capE := polyFn_fst (polyFn_fst polyFn_id)
    exact polyFn_of_eq
      (polyFn_ite (polyFn_comp polyFn_lenLe (polyFn_pair accE capE))
        (polyFn_append accE accE) accE)
      fun z => by
        simp only [cappedPow2Step, fstWord_pairWord, sndWord_pairWord]
        cases decide ((fstWord (sndWord z)).length ≤ (fstWord (fstWord z)).length) <;> simp [isTrueHead]
  exact polyFn_boundedLoop (polyFn_snd polyFn_id) (polyFn_const [false]) hstep
    (fun z acc => acc.length ≤ 2 * (fstWord z).length + 1) 3 1
    (fun z acc h => by have := fstWord_length_le z; simp only [Nat.pow_one]; omega)
    (fun _ => by simp)
    (fun z acc _ h => by
      dsimp only [cappedPow2Step]
      split_ifs with hle
      · simp only [decide_eq_true_eq] at hle; simp only [List.length_append]; omega
      · exact h)

/-- Canonical `PolyFn` computing
`(List.replicate (stageOfLen w.length) false, List.replicate (tower (stageOfLen w.length)) false)`
for every `w` with `16 ≤ w.length`. -/
theorem polyFn_stageInfo :
    PolyFn (fun w : Word =>
      pairWord (List.replicate (stageOfLen w.length) false)
        (List.replicate (tower (stageOfLen w.length)) false)) := by
  let capPow : Word → Word → Word := fun cap cur => cur.foldl (cappedPow2Step cap) [false]
  let stepFn : Word → Word → Bool → Word := fun w acc _ =>
    let nxt := capPow w (sndWord acc)
    if decide (nxt.length ≤ w.length) then pairWord (false :: fstWord acc) nxt else acc
  have hstep : PolyFn (fun z => stepFn (fstWord z) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))) := by
    let wE := polyFn_fst polyFn_id
    let accE := polyFn_fst (polyFn_snd polyFn_id)
    let nxtE := polyFn_comp polyFn_cappedPow2 (polyFn_pair wE (polyFn_snd accE))
    exact polyFn_of_eq
      (polyFn_ite (polyFn_comp polyFn_lenLe (polyFn_pair nxtE wE))
        (polyFn_pair (polyFn_consBit false (polyFn_fst accE)) nxtE) accE)
      fun z => by
        simp only [stepFn, capPow, fstWord_pairWord, sndWord_pairWord]
        cases decide (((sndWord (fstWord (sndWord z))).foldl (cappedPow2Step (fstWord z)) [false]).length ≤
          (fstWord z).length) <;> simp [isTrueHead]
  have hloop' := polyFn_boundedLoop polyFn_id
    (polyFn_pair (polyFn_const []) (polyFn_const (List.replicate 16 false))) hstep
    (fun w acc => ∃ e : Nat,
      acc = pairWord (List.replicate e false) (List.replicate (tower e) false) ∧
      (16 ≤ w.length → tower e ≤ w.length) ∧ (w.length < 16 → e = 0)) 20 1
    (fun w acc h => by
      rcases h with ⟨e, rfl, hge, hlt⟩
      simp only [pairWord_length, List.length_replicate, Nat.pow_one]
      by_cases hw : 16 ≤ w.length
      · have h1 := hge hw; have h2 := lt_tower e; omega
      · have := hlt (by omega); subst this; simp [tower]; omega)
    (fun _ => ⟨0, rfl, fun hw => hw, fun _ => rfl⟩)
    (fun w acc _ h => by
      rcases h with ⟨e, rfl, hge, hlt⟩; simp only [stepFn, capPow, sndWord_pairWord]
      obtain ⟨_, hok, hgt⟩ := cappedPow2Step_fold w (List.replicate (tower e) false) 1 (Nat.le_refl 1)
      simp only [List.length_replicate, Nat.one_mul, List.replicate_one] at hok hgt
      by_cases hnext : tower (e + 1) ≤ w.length
      · have hpow : 2 ^ tower e ≤ w.length := hnext
        rw [hok hpow]
        have hlen : (List.replicate (2 ^ tower e) false).length ≤ w.length := by simpa [tower] using hnext
        simp only [fstWord_pairWord, hlen, decide_true, ↓reduceIte, ← List.replicate_succ]
        refine ⟨e + 1, rfl, fun _ => hnext, fun hltw => by have := tower_ge_16 (e + 1); omega⟩
      · have hpow : w.length < 2 ^ tower e := Nat.lt_of_not_ge hnext
        have hgt' := hgt hpow
        have hnf : ¬ ((List.replicate (tower e) false).foldl (cappedPow2Step w) [false]).length ≤ w.length := by omega
        simp only [hnf, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨e, rfl, hge, hlt⟩)
  have hfold : ∀ (w : Word) (k : Nat) (bs : Word), 16 ≤ w.length → bs.length = k →
      bs.foldl (stepFn w) (pairWord [] (List.replicate 16 false)) =
        pairWord (List.replicate (stageOfLenAux k w.length) false)
          (List.replicate (tower (stageOfLenAux k w.length)) false) := by
    intro w k; induction k with
    | zero => intro bs _ hb; cases bs with | nil => rfl | cons _ _ => simp at hb
    | succ k ih =>
        intro bs hw hb
        have hne : bs ≠ [] := by intro h; rw [h] at hb; simp at hb
        have hsplit : bs = bs.dropLast ++ [bs.getLast hne] := (List.dropLast_append_getLast hne).symm
        have hdl : bs.dropLast.length = k := by simp [hb]
        rw [hsplit, List.foldl_append, ih bs.dropLast hw hdl]
        set e := stageOfLenAux k w.length
        simp only [List.foldl_cons, List.foldl_nil, stageOfLenAux, stepFn, capPow, sndWord_pairWord]
        obtain ⟨_, hok, hgt⟩ := cappedPow2Step_fold w (List.replicate (tower e) false) 1 (Nat.le_refl 1)
        simp only [List.length_replicate, Nat.one_mul, List.replicate_one] at hok hgt
        by_cases hnext : tower (e + 1) ≤ w.length
        · have hpow : 2 ^ tower (stageOfLenAux k w.length) ≤ w.length := hnext
          rw [hok hpow]
          have hlen : (List.replicate (2 ^ tower e) false).length ≤ w.length := by simpa using hpow
          simp only [fstWord_pairWord, hlen, decide_true, ↓reduceIte, hpow, tower, ← List.replicate_succ]
          rfl
        · have hgt' := hgt (Nat.lt_of_not_ge hnext)
          have hnf : ¬ ((List.replicate (tower e) false).foldl (cappedPow2Step w) [false]).length ≤ w.length := by omega
          have hnext' : ¬ (tower (stageOfLenAux k w.length + 1) ≤ w.length) := hnext
          simp only [hnf, decide_false, Bool.false_eq_true, ↓reduceIte, hnext']
          rfl
  exact polyFn_finite_patch hloop' 16 fun w hw => by
    simpa [stageOfLen] using hfold w w.length w hw rfl

/-- `PolyFn` extracting `z_e = List.replicate (tower (stageOfLen w.length)) false`. -/
theorem polyFn_stageAnchor : PolyFn (fun w : Word => List.replicate (tower (stageOfLen w.length)) false) :=
  polyFn_of_eq (polyFn_snd polyFn_stageInfo) fun w => by simp

/-- `PolyFn` extracting `natToBits (stageOfLen w.length)`. -/
theorem polyFn_stageBits : PolyFn (fun w : Word => natToBits (stageOfLen w.length)) :=
  polyFn_of_eq (polyFn_comp polyFn_lenToBits (polyFn_fst polyFn_stageInfo)) fun w => by simp

/-- `ExpFn` computing the stage budget word `List.replicate (stageBud (stageOfLen w.length)) false`. -/
theorem expFn_stageBudget : ExpFn (fun w : Word => List.replicate (stageBud (stageOfLen w.length)) false) := by
  have hq : PolyFn (fun w : Word => List.replicate (tower (stageOfLen w.length) / 4) false) :=
    polyFn_of_eq (polyFn_comp polyFn_div4 polyFn_stageAnchor) fun w => by simp
  refine expFn_of_eq (expFn_expZeros_of_poly hq 1 4 fun w => ?_) fun w => by simp [stageBud]
  by_cases hw : 16 ≤ w.length
  · have := (stageOfLen_spec hw).1; simp only [List.length_replicate]; omega
  · have he0 : stageOfLen w.length = 0 := by
      unfold stageOfLen
      have : ∀ k, stageOfLenAux k w.length = 0 := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
            simp only [stageOfLenAux, ih, tower]
            have hlt : ¬ 2 ^ 16 ≤ w.length := by omega
            simp only [hlt, ↓reduceIte]
      exact this w.length
    simp [he0, tower]

/-- Round-trip law for canonical `true`-terminated bitstrings: `natToBits (bitsToNat (w ++ [true])) = w ++ [true]`. -/
theorem natToBits_bitsToNat_append_true (w : Word) :
    natToBits (bitsToNat (w ++ [true])) = w ++ [true] := by
  induction w with
  | nil => simp [bitsToNat, natToBits_succ]
  | cons b bs ih =>
      have hpos : 0 < bitsToNat (bs ++ [true]) := by
        clear ih
        induction bs with
        | nil => simp [bitsToNat]
        | cons c cs ihc => cases c with | false => simp [bitsToNat]; omega | true => simp [bitsToNat]
      rw [List.cons_append]
      cases b with
      | false =>
          have hne : 2 * bitsToNat (bs ++ [true]) = (2 * bitsToNat (bs ++ [true]) - 1) + 1 := by omega
          simp only [bitsToNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          rw [hne, natToBits_succ]
          have hmod : ((2 * bitsToNat (bs ++ [true]) - 1) + 1) % 2 = 0 := by omega
          have hdiv : ((2 * bitsToNat (bs ++ [true]) - 1) + 1) / 2 = bitsToNat (bs ++ [true]) := by omega
          simp [hmod, hdiv, ih]
      | true =>
          simp only [bitsToNat, ↓reduceIte]
          rw [Nat.add_comm 1 _, natToBits_succ]
          have hmod : (2 * bitsToNat (bs ++ [true]) + 1) % 2 = 1 := by omega
          have hdiv : (2 * bitsToNat (bs ++ [true]) + 1) / 2 = bitsToNat (bs ++ [true]) := by omega
          simp [hmod, hdiv, ih]

/-- Lower bound: `bitsToNat (w ++ [true]) ≥ 2 ^ w.length`. -/
theorem two_pow_le_bitsToNat_append_true (w : Word) : 2 ^ w.length ≤ bitsToNat (w ++ [true]) := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih => cases b <;> simp [bitsToNat, Nat.pow_succ] <;> omega

/-- Effective decoding of one program code from stage index `e`. -/
def decodeCode1 (e : Nat) : Nat := bitsToNat (fstWord (natToBits e))

/-- Effective decoding of two program codes `(cQ, cEv)` from stage index `e`. -/
def decodeCode2 (e : Nat) : Nat × Nat :=
  let w := natToBits e
  (bitsToNat (fstWord w), bitsToNat (fstWord (sndWord w)))

/-- Effective decoding of a triple `(k, cQ, cEv)` from stage index `e`. -/
def decodeCode3 (e : Nat) : Nat × Nat × Nat :=
  let w := natToBits e
  (bitsToNat (fstWord w), bitsToNat (fstWord (sndWord w)), bitsToNat (fstWord (sndWord (sndWord w))))

/-- Every single program code `c` appears at arbitrarily large stage indices `e ≥ E₀`. -/
theorem exists_stage_code1 (c E₀ : Nat) : ∃ e : Nat, E₀ ≤ e ∧ decodeCode1 e = c := by
  let w := pairWord (natToBits c) (List.replicate E₀ false)
  let e := bitsToNat (w ++ [true])
  refine ⟨e, ?_, ?_⟩
  · have h1 := two_pow_le_bitsToNat_append_true w
    have h2 : E₀ ≤ w.length := by dsimp only [w]; simp; omega
    have h3 : E₀ < 2 ^ E₀ := Nat.lt_two_pow_self
    have h4 : 2 ^ E₀ ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) h2
    omega
  · simp only [decodeCode1, e, natToBits_bitsToNat_append_true]
    have hp : pairWord (natToBits c) (List.replicate E₀ false) ++ [true] =
        pairWord (natToBits c) (List.replicate E₀ false ++ [true]) := by
      simp [pairWord, List.append_assoc]
    rw [hp, fstWord_pairWord, bitsToNat_natToBits]

/-- Every code pair `(c₁, c₂)` appears at arbitrarily large stage indices `e ≥ E₀`. -/
theorem exists_stage_code2 (c₁ c₂ E₀ : Nat) : ∃ e : Nat, E₀ ≤ e ∧ decodeCode2 e = (c₁, c₂) := by
  let w := pairWord (natToBits c₁) (pairWord (natToBits c₂) (List.replicate E₀ false))
  let e := bitsToNat (w ++ [true])
  refine ⟨e, ?_, ?_⟩
  · have h1 := two_pow_le_bitsToNat_append_true w
    have h2 : E₀ ≤ w.length := by dsimp only [w]; simp; omega
    have h3 : E₀ < 2 ^ E₀ := Nat.lt_two_pow_self
    have h4 : 2 ^ E₀ ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) h2
    omega
  · simp only [decodeCode2, e, natToBits_bitsToNat_append_true]
    have hp : w ++ [true] =
        pairWord (natToBits c₁) (pairWord (natToBits c₂) (List.replicate E₀ false ++ [true])) := by
      simp [w, pairWord, List.append_assoc]
    rw [hp, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, bitsToNat_natToBits, bitsToNat_natToBits]

/-- Every code triple `(k, c₁, c₂)` appears at arbitrarily large stage indices `e ≥ E₀`. -/
theorem exists_stage_code3 (k c₁ c₂ E₀ : Nat) : ∃ e : Nat, E₀ ≤ e ∧ decodeCode3 e = (k, c₁, c₂) := by
  let w := pairWord (natToBits k) (pairWord (natToBits c₁) (pairWord (natToBits c₂) (List.replicate E₀ false)))
  let e := bitsToNat (w ++ [true])
  refine ⟨e, ?_, ?_⟩
  · have h1 := two_pow_le_bitsToNat_append_true w
    have h2 : E₀ ≤ w.length := by dsimp only [w]; simp; omega
    have h3 : E₀ < 2 ^ E₀ := Nat.lt_two_pow_self
    have h4 : 2 ^ E₀ ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) h2
    omega
  · simp only [decodeCode3, e, natToBits_bitsToNat_append_true]
    have hp : w ++ [true] = pairWord (natToBits k) (pairWord (natToBits c₁)
        (pairWord (natToBits c₂) (List.replicate E₀ false ++ [true]))) := by
      simp [w, pairWord, List.append_assoc]
    rw [hp, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord,
      bitsToNat_natToBits, bitsToNat_natToBits, bitsToNat_natToBits]

/-- Upper bound `decodeCode1 e ≤ 2 * e + 1` (needed for `btt` copy counting). -/
theorem decodeCode1_le (e : Nat) : decodeCode1 e ≤ 2 * e + 1 := by
  have hbits : ∀ w : Word, bitsToNat w < 2 ^ w.length := by
    intro w; induction w with
    | nil => simp [bitsToNat]
    | cons b bs ih => cases b <;> simp [bitsToNat, Nat.pow_succ] <;> omega
  have h1 := hbits (fstWord (natToBits e))
  have h2 := fstWord_length_le (natToBits e)
  have h3_pos : ∀ n : Nat, 1 ≤ n → 2 ^ (natToBits n).length ≤ 2 * n := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
        intro hn
        cases n with
        | zero => omega
        | succ m =>
            rw [natToBits_succ]
            simp only [List.length_cons, Nat.pow_succ]
            by_cases hm : m = 0
            · subst hm; simp
            · have hlt : (m + 1) / 2 < m + 1 := by omega
              have hpos : 1 ≤ (m + 1) / 2 := by omega
              have hrec := ih _ hlt hpos
              omega
  have h3 : 2 ^ (natToBits e).length ≤ 2 * e + 1 := by
    cases e with
    | zero => simp
    | succ m => have := h3_pos (m + 1) (by omega); omega
  have h4 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h2
  dsimp only [decodeCode1]; omega

/-! ## Section 3: Homer–Kurtz–Royer (1993) `Comp_m(E) = Comp_{1-tt}(E)` & Ladner–Lynch–Selman (1975) -/

/-- Auxiliary `InE` witness language for the Homer–Kurtz–Royer (1993) collapse proof: given a
target `L ∈ InE` and input `w = pairWord cQ (pairWord cEv x)`, simulates the `1-tt` evaluator
`(cQ, cEv)` on `w` for `2 ^ w.length` steps and diagonalizes against constant truth tables while
routing identity and negation truth tables to `L x` / `!L x`. -/
def hkrDiagLang (L : Lang) (w : Word) : Bool :=
  let cEv := bitsToNat (fstWord (sndWord w))
  let x := sndWord (sndWord w)
  let b0 := match evalOW (2 ^ w.length) (fun _ => false) [pairWord w [false]] (decodeProg cEv) with
    | none => none | some (v, _, _) => some (isTrueHead v)
  let b1 := match evalOW (2 ^ w.length) (fun _ => false) [pairWord w [true]] (decodeProg cEv) with
    | none => none | some (v, _, _) => some (isTrueHead v)
  match b0, b1 with
  | some false, some false => true
  | some true, some true => false
  | some false, some true => L x
  | some true, some false => !L x
  | _, _ => false

/-- `hkrDiagLang L` belongs to `InE` whenever `L ∈ InE`. -/
theorem hkrDiagLang_inE {L : Lang} (hL : InE L) : InE (hkrDiagLang L) := by
  rw [← expFn_iff_inE] at hL ⊢
  have hbud : ExpFn (fun w : Word => List.replicate (2 ^ w.length) false) :=
    expFn_expZeros_of_poly polyFn_id 1 0 fun w => by omega
  have hcEv : ExpFn (fun w => fstWord (sndWord w)) := expFn_fst (expFn_snd expFn_id)
  have hsim0 := expFn_simProg hcEv (expFn_pair expFn_id (expFn_const [false])) hbud
  have hsim1 := expFn_simProg hcEv (expFn_pair expFn_id (expFn_const [true])) hbud
  have hLx : ExpFn (fun w => [L (sndWord (sndWord w))]) :=
    expFn_comp_linear hL (polyFn_snd (polyFn_snd polyFn_id)) 1 0 fun w => by
      have h1 := sndWord_length_le (sndWord w); have h2 := sndWord_length_le w; omega
  have hNLx : ExpFn (fun w => [!L (sndWord (sndWord w))]) := expFn_notBool hLx
  have hout := expFn_ite hsim0
    (expFn_ite hsim1
      (expFn_ite (expFn_tailW hsim0)
        (expFn_ite (expFn_tailW hsim1) (expFn_const [false]) hNLx)
        (expFn_ite (expFn_tailW hsim1) hLx (expFn_const [true])))
      (expFn_const [false]))
    (expFn_const [false])
  exact expFn_of_eq hout fun w => by
    simp only [hkrDiagLang, List.length_replicate]
    cases h0 : evalOW (2 ^ w.length) (fun _ => false) [pairWord w [false]]
        (decodeProg (bitsToNat (fstWord (sndWord w)))) with
    | none => rfl
    | some res0 =>
        rcases res0 with ⟨v0, r0, q0⟩
        cases h1 : evalOW (2 ^ w.length) (fun _ => false) [pairWord w [true]]
            (decodeProg (bitsToNat (fstWord (sndWord w)))) with
        | none => simp [isTrueHead]
        | some res1 =>
            rcases res1 with ⟨v1, r1, q1⟩
            cases v0 with
            | nil => cases v1 with | nil => rfl | cons b1 _ => cases b1 <;> rfl
            | cons b0 _ => cases b0 <;> cases v1 with | nil => rfl | cons b1 _ => cases b1 <;> rfl

/-- **Homer–Kurtz–Royer (1993) Collapse Theorem (`Comp_m(E) = Comp_{1-tt}(E)`)**:
In concrete `E = DTIME(2^{O(n)})`, `1-tt`-completeness coincides unconditionally with `m`-completeness.
This resolves the open question left by Watanabe (1987) on the `m` vs `1-tt` boundary. -/
theorem hkr93_oneTT_complete_iff_m_complete_inE {A : Lang} :
    IsComplete InE Red1TT A ↔ IsComplete InE RedM A := by
  refine ⟨?_, isComplete_mono (fun _ _ => redM_imp_red1TT)⟩
  rintro ⟨hA_inE, hA_hard⟩
  refine ⟨hA_inE, fun L hL => ?_⟩
  have hT_hard : IsHard InE RedT A :=
    isHard_mono (fun _ _ h =>
      redTT_imp_redT (redBTT_imp_redTT (redKTT_imp_redBTT (red1TT_imp_redKTT (Nat.le_refl 1) h)))) hA_hard
  obtain ⟨w₁, w₀, hw₁, hw₀⟩ := inE_hard_nontrivial hT_hard
  obtain ⟨qFn, evFn, hqFn, ⟨wev⟩, hspec⟩ := hA_hard (hkrDiagLang L) (hkrDiagLang_inE hL)
  let cEv := natToBits (encodeProg wev.prog)
  let wOf : Word → Word := fun x => pairWord [] (pairWord cEv x)
  have hwOf : PolyFn wOf := polyFn_pair (polyFn_const []) (polyFn_pair (polyFn_const cEv) polyFn_id)
  let C_env := wev.coeff * 4 ^ wev.deg
  obtain ⟨N, hN⟩ := exists_threshold_poly_le_two_pow_quarter C_env wev.deg
  have hagree : ∀ x : Word, N ≤ x.length → L x = A (qFn (wOf x)) := by
    intro x hx
    have hwlen : N ≤ (wOf x).length := by dsimp only [wOf]; simp; omega
    have htime : ∀ b : Bool, wev.coeff * ((pairWord (wOf x) [b]).length + 1) ^ wev.deg ≤ 2 ^ (wOf x).length := by
      intro b
      have hplen : (pairWord (wOf x) [b]).length + 1 ≤ 4 * ((wOf x).length + 1) := by
        simp only [pairWord_length, List.length_singleton]; omega
      calc wev.coeff * ((pairWord (wOf x) [b]).length + 1) ^ wev.deg
          ≤ wev.coeff * (4 * ((wOf x).length + 1)) ^ wev.deg :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hplen _)
        _ = C_env * ((wOf x).length + 1) ^ wev.deg := by dsimp only [C_env]; rw [Nat.mul_pow]; ring
        _ ≤ 2 ^ ((wOf x).length / 4) := hN (wOf x).length hwlen
        _ ≤ 2 ^ (wOf x).length := Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)
    obtain ⟨r0, hr0⟩ := wev.spec (pairWord (wOf x) [false])
    obtain ⟨r1, hr1⟩ := wev.spec (pairWord (wOf x) [true])
    have hm0 := evalOW_fuel_mono (htime false) hr0
    have hm1 := evalOW_fuel_mono (htime true) hr1
    have hred := hspec (wOf x)
    have hD : hkrDiagLang L (wOf x) =
        match evFn (wOf x) false, evFn (wOf x) true with
        | false, false => true | true, true => false
        | false, true => L x | true, false => !L x := by
      simp only [hkrDiagLang, wOf, fstWord_pairWord, sndWord_pairWord, cEv, bitsToNat_natToBits,
        decodeProg_encodeProg]
      rw [hm0, hm1]
      have h0 : isTrueHead [evFn (wOf x) false] = evFn (wOf x) false := by cases evFn _ _ <;> rfl
      have h1 : isTrueHead [evFn (wOf x) true] = evFn (wOf x) true := by cases evFn _ _ <;> rfl
      simp only [fstWord_pairWord, sndWord_pairWord, isTrueHead] at hm0 hm1
      cases ev0 : evFn (wOf x) false <;> cases ev1 : evFn (wOf x) true <;> simp [ev0, ev1, isTrueHead]
    rw [hD] at hred
    cases ev0 : evFn (wOf x) false <;> cases ev1 : evFn (wOf x) true <;>
      cases hAq : A (qFn (wOf x)) <;> simp [ev0, ev1, hAq] at hred ⊢ <;>
      try exact hred
  let f : Word → Word := fun x => if N ≤ x.length then qFn (wOf x) else if L x then w₁ else w₀
  have hf : PolyFn f := polyFn_finite_patch (polyFn_comp hqFn hwOf) N fun x hx => by
    dsimp only [f]; simp [hx]
  exact ⟨f, hf, fun x => by
    dsimp only [f]; split_ifs with hx hLx
    · exact hagree x hx
    · rw [hLx, hw₁]
    · cases h : L x with | true => exact absurd h hLx | false => rw [hw₀]⟩

/-- Stage-table DP step for Ladner–Lynch–Selman (1975): builds the table of decisions
`[A(z_0), ..., A(z_{e-1})]` so that stage `e` diagonalizes against `decodeProg (decodeCode1 e)` as a
many-one reduction from `complLang A` to `A` in `DTIME(2^{O(n)})`. -/
def llsDecisionTable : Nat → List Bool
  | 0 => []
  | e + 1 =>
      let prev := llsDecisionTable e
      let z := List.replicate (tower e) false
      let bit := match evalOW (stageBud e) (fun _ => false) [z] (decodeProg (decodeCode1 e)) with
        | none => false
        | some (y, _, _) =>
            if y == [true] then true
            else if y.length < tower e ∧ y == List.replicate (tower (stageOfLen y.length)) false then
              prev.getD (stageOfLen y.length) false
            else false
      prev ++ [bit]

/-- Length of `llsDecisionTable e` is `e`. -/
@[simp] theorem llsDecisionTable_length (e : Nat) : (llsDecisionTable e).length = e := by
  induction e with | zero => rfl | succ e ih => simp [llsDecisionTable, ih]

/-- Prefix stability: for `j < e`, `(llsDecisionTable e).getD j false = (llsDecisionTable (j + 1)).getD j false`. -/
theorem llsDecisionTable_getD_prefix {j e : Nat} (h : j < e) :
    (llsDecisionTable e).getD j false = (llsDecisionTable (j + 1)).getD j false := by
  induction e with
  | zero => omega
  | succ e ih =>
      by_cases hje : j = e
      · subst hje; rfl
      · have hjlt : j < e := by omega
        simp only [llsDecisionTable, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [hjlt] : j < (llsDecisionTable e).length)]
        exact ih hjlt

/-- Concrete language `llsLang ∈ InE` witnessing the Ladner–Lynch–Selman (1975) separation
`≤_m^p ⊊ ≤_{1-tt}^p` on `E` (non-trivial, `complLang llsLang ≤_{1-tt}^p llsLang`, yet
`¬ (complLang llsLang ≤_m^p llsLang)`). -/
def llsLang (w : Word) : Bool :=
  if w == [true] then true
  else if 16 ≤ w.length ∧ w == List.replicate (tower (stageOfLen w.length)) false then
    (llsDecisionTable (stageOfLen w.length + 1)).getD (stageOfLen w.length) false
  else false

/-- `llsLang` is non-trivial: `llsLang [true] = true` and `llsLang [] = false`. -/
theorem llsLang_nontrivial : llsLang [true] = true ∧ llsLang [] = false := by
  constructor <;> simp [llsLang]

/-- Helper: `PolyFn` indexing a bitstring `bs` at unary index `idx.length`: `bs.getD idx.length false`. -/
theorem polyFn_getBitUnary :
    PolyFn (fun z : Word => [(fstWord z).getD (sndWord z).length false]) := by
  let stepFn : Word → Word → Bool → Word := fun _ acc _ =>
    if (sndWord acc).isEmpty then acc else pairWord (fstWord acc).tail (sndWord acc).tail
  have hstep : PolyFn (fun z => stepFn (fstWord z) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))) := by
    let accE := polyFn_fst (polyFn_snd polyFn_id)
    exact polyFn_of_eq
      (polyFn_ite (polyFn_isNil (polyFn_snd accE)) accE
        (polyFn_pair (polyFn_tailW (polyFn_fst accE)) (polyFn_tailW (polyFn_snd accE))))
      fun z => by dsimp only [stepFn]; cases (sndWord (fstWord (sndWord z))).isEmpty <;> simp [isTrueHead]
  have hloop := polyFn_boundedLoop (polyFn_snd polyFn_id) polyFn_id hstep
    (fun z acc => (fstWord acc).length ≤ z.length ∧ (sndWord acc).length ≤ z.length ∧ acc.length ≤ 3 * z.length + 1)
    4 1
    (fun z acc h => by have := h.2.2; simp only [Nat.pow_one]; omega)
    (fun z => ⟨fstWord_length_le z, sndWord_length_le z, by omega⟩)
    (fun z acc _ h => by
      rcases h with ⟨h1, h2, h3⟩; dsimp only [stepFn]
      cases hs : sndWord acc with
      | nil => simp only [List.isEmpty_nil, ↓reduceIte]; exact ⟨h1, h2, h3⟩
      | cons b bs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
            sndWord_pairWord, List.tail_cons, pairWord_length]
          have ht : (fstWord acc).tail.length ≤ (fstWord acc).length := by cases fstWord acc <;> simp
          rw [hs, List.length_cons] at h2; exact ⟨by omega, by omega, by omega⟩)
  have hfold : ∀ (k : Nat) (loopW bs idx : Word), loopW.length = k → idx.length = k →
      isTrueHead (fstWord (loopW.foldl (stepFn []) (pairWord bs idx))) = bs.getD k false := by
    intro k; induction k with
    | zero =>
        intro l bs idx hl hi; cases l <;> cases idx <;> simp at hl hi ⊢
        cases bs with | nil => rfl | cons b bs => cases b <;> rfl
    | succ k ih =>
        intro l bs idx hl hi
        cases l with | nil => simp at hl | cons c cs =>
        cases idx with | nil => simp at hi | cons i is =>
        have hs : stepFn [] (pairWord bs (i :: is)) c = pairWord bs.tail is := by simp [stepFn]
        rw [List.foldl_cons, hs, ih cs bs.tail is (by simp at hl; omega) (by simp at hi; omega)]
        cases bs <;> simp
  exact polyFn_of_eq
    (polyFn_ite (polyFn_fst hloop) (polyFn_const [true]) (polyFn_const [false])) fun z => by
    cases hu : unpairWord z with
    | none =>
        have h1 : fstWord z = [] := by simp [fstWord, hu]
        have h2 : sndWord z = [] := by simp [sndWord, hu]
        simp [h1, h2, isTrueHead]
    | some p =>
        have hz := unpairWord_sound hu
        have hst : stepFn z = stepFn [] := rfl
        have hf := hfold p.2.length p.2 p.1 p.2 rfl rfl
        rw [hst, hz]; simp only [fstWord_pairWord, sndWord_pairWord]
        cases hres : isTrueHead (fstWord (p.2.foldl (stepFn []) (pairWord p.1 p.2))) <;>
          simp [hres] at hf ⊢ <;> simp [hf]

/-- Helper: `stageOfLen n ≤ n` for all `n`. -/
theorem stageOfLen_le (n : Nat) : stageOfLen n ≤ n := by
  by_cases hn : 16 ≤ n
  · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (lt_tower _) (stageOfLen_spec hn).1)
  · unfold stageOfLen
    have h0 : ∀ k, stageOfLenAux k n = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
          simp only [stageOfLenAux, ih, tower]
          have hlt : ¬ 2 ^ 16 ≤ n := by omega
          simp only [hlt, ↓reduceIte]
    rw [h0]; omega

private def llsStep (w acc : Word) (_ : Bool) : Word :=
  let remE := fstWord acc; let st := sndWord acc
  let curZ := fstWord st; let prev := sndWord st
  if remE.isEmpty then acc
  else if decide (curZ.length ≤ w.length) then
    let j := prev.length
    let bit := match evalOW (2 ^ (curZ.length / 4)) (fun _ => false) [curZ] (decodeProg (decodeCode1 j)) with
      | none => false
      | some (y, _, _) =>
          if y == [true] then true
          else if decide (y.length < curZ.length) &&
              (y == List.replicate (tower (stageOfLen y.length)) false) then
            prev.getD (stageOfLen y.length) false
          else false
    let nxtZ := curZ.foldl (cappedPow2Step w) [false]
    pairWord remE.tail (pairWord nxtZ (prev ++ [bit]))
  else acc

/-- `llsLang` belongs to concrete `InE`. -/
theorem llsLang_inE : InE llsLang := by
  rw [← expFn_iff_inE]
  have hcurZ_bud : ExpFn (fun z : Word =>
      let curZ := fstWord (sndWord (fstWord (sndWord z)))
      if decide (curZ.length ≤ (fstWord z).length) then List.replicate (2 ^ (curZ.length / 4)) false else []) := by
    let wE := polyFn_fst polyFn_id
    let curZE := polyFn_fst (polyFn_snd (polyFn_fst (polyFn_snd polyFn_id)))
    let hq : PolyFn (fun z : Word =>
        if decide ((fstWord (sndWord (fstWord (sndWord z)))).length ≤ (fstWord z).length)
        then List.replicate ((fstWord (sndWord (fstWord (sndWord z)))).length / 4) false else []) :=
      polyFn_of_eq (polyFn_ite (polyFn_comp polyFn_lenLe (polyFn_pair curZE wE))
        (polyFn_comp polyFn_div4 curZE) (polyFn_const [])) fun z => by
        simp only [fstWord_pairWord, sndWord_pairWord]
        cases decide ((fstWord (sndWord (fstWord (sndWord z)))).length ≤ (fstWord z).length) <;> simp [isTrueHead]
    have hexp := expFn_expZeros_of_poly hq 1 0 fun z => by
      have h1 := fstWord_length_le z
      split_ifs with h
      · simp only [decide_eq_true_eq] at h; simp only [List.length_replicate]; omega
      · simp
    exact expFn_of_eq (expFn_ite (expFn_of_polyFn (polyFn_comp polyFn_lenLe (polyFn_pair curZE wE)))
      hexp (expFn_const [])) fun z => by
      simp only [fstWord_pairWord, sndWord_pairWord]
      cases decide ((fstWord (sndWord (fstWord (sndWord z)))).length ≤ (fstWord z).length) <;>
        simp [isTrueHead]
  have hstep_exp : ExpFn (fun z : Word => llsStep (fstWord z) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))) := by
    let wE := expFn_fst expFn_id
    let accE := expFn_fst (expFn_snd expFn_id)
    let remE := expFn_fst accE
    let stE := expFn_snd accE
    let curZE := expFn_fst stE
    let prevE := expFn_snd stE
    let codeE := expFn_fst (expFn_poly_comp_exp polyFn_lenToBits prevE)
    let simE := expFn_simProg codeE curZE hcurZ_bud
    let yE := expFn_tailW simE
    let yAnchorE := expFn_poly_comp_exp polyFn_stageAnchor yE
    let yStageE := expFn_fst (expFn_poly_comp_exp polyFn_stageInfo yE)
    let yLtCurE := expFn_poly_comp_exp polyFn_lenLe (expFn_pair (expFn_consBit false yE) curZE)
    let lookupE := expFn_poly_comp_exp polyFn_getBitUnary (expFn_pair prevE yStageE)
    let bitE := expFn_ite (expFn_isNil simE) (expFn_const [false])
      (expFn_ite (expFn_eqWord yE (expFn_const [true])) (expFn_const [true])
        (expFn_ite yLtCurE
          (expFn_ite (expFn_eqWord yE yAnchorE) lookupE (expFn_const [false]))
          (expFn_const [false])))
    let nxtZE := expFn_poly_comp_exp polyFn_cappedPow2 (expFn_pair wE curZE)
    let okE := expFn_pair (expFn_tailW remE) (expFn_pair nxtZE (expFn_append prevE bitE))
    let condCur := expFn_poly_comp_exp polyFn_lenLe (expFn_pair curZE wE)
    exact expFn_of_eq (expFn_ite (expFn_isNil remE) accE (expFn_ite condCur okE accE)) fun z => by
      have hith : ∀ b : Bool, isTrueHead [b] = b := by intro b; cases b <;> rfl
      dsimp only [llsStep]
      simp only [fstWord_pairWord, sndWord_pairWord, hith]
      cases (fstWord (fstWord (sndWord z))).isEmpty with
      | true => simp
      | false =>
          cases hle : decide ((fstWord (sndWord (fstWord (sndWord z)))).length ≤ (fstWord z).length) with
          | false => simp
          | true =>
              simp only [↓reduceIte, List.length_replicate, decodeCode1]
              cases hsim : evalOW (2 ^ ((fstWord (sndWord (fstWord (sndWord z)))).length / 4))
                (fun _ => false) [fstWord (sndWord (fstWord (sndWord z)))]
                (decodeProg (bitsToNat (fstWord (natToBits (sndWord (sndWord (fstWord (sndWord z)))).length)))) with
              | none => simp
              | some res =>
                  rcases res with ⟨y, r, q⟩
                  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
                  by_cases heq1 : (y == [true]) = true
                  · simp [heq1]
                  · have heq1' : (y == [true]) = false := Bool.eq_false_iff.mpr heq1
                    simp only [heq1', List.length_cons, Bool.false_eq_true, ↓reduceIte]
                    by_cases hlt : y.length < (fstWord (sndWord (fstWord (sndWord z)))).length
                    · have hle1 : y.length + 1 ≤ (fstWord (sndWord (fstWord (sndWord z)))).length := hlt
                      simp only [hlt, hle1, decide_true, ↓reduceIte, Bool.true_and]
                      by_cases heq2 : (y == List.replicate (tower (stageOfLen y.length)) false) = true
                      · simp only [heq2, ↓reduceIte]
                      · have heq2' : (y == List.replicate (tower (stageOfLen y.length)) false) = false :=
                          Bool.eq_false_iff.mpr heq2
                        simp [heq2']
                    · have hle1 : ¬ (y.length + 1 ≤ (fstWord (sndWord (fstWord (sndWord z)))).length) := hlt
                      simp [hlt, hle1]
  rcases hstep_exp with ⟨wst⟩
  let ePlus1 : Word → Word := fun w => false :: List.replicate (stageOfLen w.length) false
  have hePlus1 : PolyFn ePlus1 :=
    polyFn_of_eq (polyFn_consBit false (polyFn_fst polyFn_stageInfo)) fun w => by simp [ePlus1]
  let Inv : Word → Word → Prop := fun w acc =>
    ∃ (rem curZ : Word) (j : Nat),
      acc = pairWord rem (pairWord curZ (llsDecisionTable j)) ∧
      curZ.length ≤ 2 * w.length + 16 ∧
      rem.length + j ≤ stageOfLen w.length + 1 ∧
      (16 ≤ w.length → j ≤ stageOfLen w.length → curZ = List.replicate (tower j) false) ∧
      (w.length < 16 → 16 ≤ curZ.length)
  have hacc_lin : ∀ w acc, Inv w acc → acc.length ≤ 9 * w.length + 38 := by
    intro w acc h
    rcases h with ⟨rem, curZ, j, rfl, hcz, hsum, _, _⟩
    have he := stageOfLen_le w.length
    simp only [pairWord_length, llsDecisionTable_length]; omega
  have hloop := expFn_boundedLoop (stepFn := llsStep) (expFn_of_polyFn hePlus1)
    (expFn_of_polyFn (polyFn_pair hePlus1 (polyFn_pair (polyFn_const (List.replicate 16 false)) (polyFn_const []))))
    Inv 7 (wst.coeff * 90 + 1) wst.prog wst.oracleFree wst.closed1
    (fun w acc h => by
      have hl := hacc_lin w acc h
      have h0 := Nat.lt_two_pow_self (n := w.length + 1)
      have h6 : (64 : Nat) = 2 ^ 6 := rfl
      calc acc.length ≤ 64 * 2 ^ (w.length + 1) := by omega
        _ = 2 ^ (6 + (w.length + 1)) := by rw [h6, ← Nat.pow_add]
        _ ≤ 2 ^ (7 * (w.length + 1)) := by apply Nat.pow_le_pow_right (by decide); nlinarith)
    (fun w => ⟨false :: List.replicate (stageOfLen w.length) false, List.replicate 16 false, 0,
      by simp [ePlus1, llsDecisionTable], by simp, by simp, fun _ _ => rfl, fun _ => by simp⟩)
    (fun w acc b0 h => by
      rcases h with ⟨rem, curZ, j, rfl, hcz, hsum, hcur, hlt16⟩
      cases rem with
      | nil => exact ⟨[], curZ, j, by simp [llsStep], hcz, hsum, hcur, hlt16⟩
      | cons b bs =>
          simp only [List.length_cons] at hsum
          have hj_le : j ≤ stageOfLen w.length := by omega
          by_cases hw : 16 ≤ w.length
          · have hcz_eq := hcur hw hj_le
            have ht_le : tower j ≤ w.length :=
              Nat.le_trans (tower_strictMono.monotone hj_le) (stageOfLen_spec hw).1
            have hcap := cappedPow2Step_fold w (List.replicate (tower j) false) 1 (Nat.le_refl 1)
            simp only [List.length_replicate, Nat.one_mul, List.replicate_one] at hcap
            have hbit_eq : llsStep w (pairWord (b :: bs) (pairWord curZ (llsDecisionTable j))) b0 =
                pairWord bs (pairWord (curZ.foldl (cappedPow2Step w) [false]) (llsDecisionTable (j + 1))) := by
              rw [hcz_eq]
              simp only [llsStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.length_replicate, ht_le, decide_true,
                llsDecisionTable_length, List.tail_cons, llsDecisionTable, stageBud]
              cases hsim : evalOW (2 ^ (tower j / 4)) (fun _ => false) [List.replicate (tower j) false]
                (decodeProg (decodeCode1 j)) with
              | none => rfl
              | some res =>
                  rcases res with ⟨y, r, q⟩
                  cases heq1 : (y == [true]) with
                  | true => simp [heq1]
                  | false =>
                      by_cases hlt : y.length < tower j
                      · cases heq2 : (y == List.replicate (tower (stageOfLen y.length)) false) <;>
                          simp [hlt, heq1, heq2]
                      · simp [hlt, heq1]
            rw [hbit_eq]
            refine ⟨bs, curZ.foldl (cappedPow2Step w) [false], j + 1, rfl, ?_, by omega,
              fun _ hj1 => ?_, fun h => by omega⟩
            · rw [hcz_eq]; have := hcap.1; omega
            · rw [hcz_eq]
              exact hcap.2.1 (Nat.le_trans (tower_strictMono.monotone hj1) (stageOfLen_spec hw).1)
          · have h16 := hlt16 (by omega)
            have hdec : decide (curZ.length ≤ w.length) = false := decide_eq_false (by omega)
            exact ⟨b :: bs, curZ, j, by simp [llsStep, hdec], hcz, by simp; omega, hcur, hlt16⟩)
    (fun w acc b h => by
      have hl := hacc_lin w acc h
      have harg : (pairWord w (pairWord acc [b])).length + 1 ≤ 90 * (w.length + 1) := by
        simp only [pairWord_length, List.length_singleton]; omega
      have hb : isTrueHead [b] = b := by cases b <;> rfl
      have hspec : ∃ r, evalOW (2 ^ (wst.coeff * ((pairWord w (pairWord acc [b])).length + 1)))
          (fun _ => false) [pairWord w (pairWord acc [b])] wst.prog =
          some (llsStep w acc b, r, []) := by simpa [hb] using wst.spec (pairWord w (pairWord acc [b]))
      exact run_mono (Nat.pow_le_pow_right (by decide) (by nlinarith)) hspec)
  have hfold : ∀ (w : Word) (k : Nat) (bs rem curZ : Word) (j : Nat),
      16 ≤ w.length → bs.length = k → rem.length = k → j + k ≤ stageOfLen w.length + 1 →
      (j ≤ stageOfLen w.length → curZ = List.replicate (tower j) false) →
      sndWord (sndWord (bs.foldl (llsStep w) (pairWord rem (pairWord curZ (llsDecisionTable j))))) =
        llsDecisionTable (j + k) := by
    intro w k; induction k with
    | zero => intro bs rem curZ j _ hb hr _ _; cases bs <;> cases rem <;> simp at hb hr ⊢
    | succ k ih =>
        intro bs rem curZ j hw hb hr hsum hcz
        cases bs with | nil => simp at hb | cons b bs =>
        cases rem with | nil => simp at hr | cons r rs =>
        have hj_le : j ≤ stageOfLen w.length := by omega
        have hcz_eq := hcz hj_le
        have ht_le : tower j ≤ w.length :=
          Nat.le_trans (tower_strictMono.monotone hj_le) (stageOfLen_spec hw).1
        have hcap := cappedPow2Step_fold w (List.replicate (tower j) false) 1 (Nat.le_refl 1)
        simp only [List.length_replicate, Nat.one_mul, List.replicate_one] at hcap
        have hstep : llsStep w (pairWord (r :: rs) (pairWord curZ (llsDecisionTable j))) b =
            pairWord rs (pairWord (curZ.foldl (cappedPow2Step w) [false]) (llsDecisionTable (j + 1))) := by
          rw [hcz_eq]
          simp only [llsStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.length_replicate, ht_le, decide_true,
            llsDecisionTable_length, List.tail_cons, llsDecisionTable, stageBud]
          cases hsim : evalOW (2 ^ (tower j / 4)) (fun _ => false) [List.replicate (tower j) false]
            (decodeProg (decodeCode1 j)) with
          | none => rfl
          | some res =>
              rcases res with ⟨y, r', q'⟩
              cases heq1 : (y == [true]) with
              | true => simp [heq1]
              | false =>
                  by_cases hlt : y.length < tower j
                  · cases heq2 : (y == List.replicate (tower (stageOfLen y.length)) false) <;>
                      simp [hlt, heq1, heq2]
                  · simp [hlt, heq1]
        rw [List.foldl_cons, hstep, ih bs rs _ (j + 1) hw (by simp at hb; omega) (by simp at hr; omega)
          (by omega) (fun hj1 => by
            rw [hcz_eq]; exact hcap.2.1 (Nat.le_trans (tower_strictMono.monotone hj1) (stageOfLen_spec hw).1))]
        congr 1; omega
  let tblE := expFn_snd (expFn_snd hloop)
  let stageE := expFn_of_polyFn (polyFn_fst polyFn_stageInfo)
  let anchorE := expFn_of_polyFn polyFn_stageAnchor
  let ge16E := expFn_of_polyFn
    (polyFn_comp polyFn_lenLe (polyFn_pair (polyFn_const (List.replicate 16 false)) polyFn_id))
  let getE := expFn_poly_comp_exp polyFn_getBitUnary (expFn_pair tblE stageE)
  let finalE := expFn_ite (expFn_eqWord expFn_id (expFn_const [true])) (expFn_const [true])
    (expFn_ite ge16E (expFn_ite (expFn_eqWord expFn_id anchorE) getE (expFn_const [false])) (expFn_const [false]))
  exact expFn_of_eq finalE fun w => by
    dsimp only [llsLang]
    cases heq1 : (w == [true]) with
    | true => simp [isTrueHead]
    | false =>
        simp only [isTrueHead, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
          List.length_replicate]
        by_cases hw : 16 ≤ w.length
        · simp only [hw, decide_true, ↓reduceIte, true_and]
          cases heq2 : (w == List.replicate (tower (stageOfLen w.length)) false) with
          | false => simp
          | true =>
              have htbl := hfold w (stageOfLen w.length + 1) (ePlus1 w) (ePlus1 w)
                (List.replicate 16 false) 0 hw (by simp [ePlus1]) (by simp [ePlus1]) (by omega)
                (fun _ => rfl)
              rw [Nat.zero_add] at htbl
              change sndWord (sndWord (List.foldl (llsStep w)
                (pairWord (ePlus1 w) (pairWord (List.replicate 16 false) [])) (ePlus1 w))) = _ at htbl
              simp only [↓reduceIte, htbl]
        · simp [hw]

/-- **Ladner–Lynch–Selman (1975) Reducibility Separation on `E` (`≤_m^p ⊊ ≤_{1-tt}^p`)**:
There exists a non-trivial language `A ∈ InE` whose complement `1-tt`-reduces to `A` yet does not
many-one reduce to `A`. Together with `hkr93_oneTT_complete_iff_m_complete_inE`, this exhibits the
sharp contrast between reducibility separation (`≤_m^p ⊊ ≤_{1-tt}^p`) and completeness-degree
collapse (`Comp_m(E) = Comp_{1-tt}(E)`). -/
theorem lls75_m_strict_sub_oneTT_inE :
    ∃ A : Lang, InE A ∧ (∃ w₁ w₀ : Word, A w₁ = true ∧ A w₀ = false) ∧
      Red1TT (complLang A) A ∧ ¬ RedM (complLang A) A := by
  refine ⟨llsLang, llsLang_inE, ⟨[true], [], llsLang_nontrivial⟩, ?_, ?_⟩
  · have h := complLang_red1TT (complLang llsLang)
    have hcc : complLang (complLang llsLang) = llsLang := by funext x; simp [complLang]
    rwa [hcc] at h
  · rintro ⟨f, ⟨wf⟩, hspec⟩
    obtain ⟨E₀, hE₀⟩ := exists_stage_dominating_poly wf.coeff wf.deg
    obtain ⟨e, he_ge, hcode⟩ := exists_stage_code1 (encodeProg wf.prog) E₀
    let z := List.replicate (tower e) false
    have hz_len : z.length = tower e := List.length_replicate
    have hbud : wf.coeff * (z.length + 1) ^ wf.deg ≤ stageBud e := by
      rw [hz_len]; exact hE₀ e he_ge
    obtain ⟨r, hr⟩ := wf.spec z
    have hmono := evalOW_fuel_mono hbud hr
    have hr_le := evalOW_fuel_le hmono
    obtain ⟨_, hflen, _⟩ := evalOW_bounds hmono; simp only [envMax_singleton] at hflen
    have hfy_lt_next : (f z).length < tower (e + 1) := by
      have h1 := tower_succ_gt e; rw [hz_len] at hflen; omega
    have hAz : llsLang z = (llsDecisionTable (e + 1)).getD e false := by
      have h16 := tower_ge_16 e
      have hne : z ≠ [true] := by intro h; have := congrArg List.length h; simp [z] at this; omega
      have hbeq : (z == [true]) = false := beq_false_of_ne hne
      simp [llsLang, hbeq, z, h16, stageOfLen_tower]
    have htbl_last : (llsDecisionTable (e + 1)).getD e false = llsLang (f z) := by
      have hget : (llsDecisionTable (e + 1)).getD e false =
          match evalOW (stageBud e) (fun _ => false) [z] (decodeProg (decodeCode1 e)) with
          | none => false
          | some (y, _, _) =>
              if y == [true] then true
              else if y.length < tower e ∧ y == List.replicate (tower (stageOfLen y.length)) false then
                (llsDecisionTable e).getD (stageOfLen y.length) false
              else false := by
        simp [llsDecisionTable, List.getD_eq_getElem?_getD, z]
      rw [hget, hcode, decodeProg_encodeProg, hmono]
      by_cases hf1 : f z = [true]
      · simp [hf1, llsLang]
      · have hne1 : (f z == [true]) = false := beq_false_of_ne hf1
        simp only [hne1, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : (f z).length < tower e
        · by_cases hanc : f z = List.replicate (tower (stageOfLen (f z).length)) false
          · have h16 : 16 ≤ (f z).length := by
              have := tower_ge_16 (stageOfLen (f z).length)
              have hlen : (f z).length = tower (stageOfLen (f z).length) := by
                simpa using congrArg List.length hanc
              omega
            have hj_lt : stageOfLen (f z).length < e := by
              by_contra hge
              have := tower_strictMono.monotone (Nat.le_of_not_lt hge)
              have := (stageOfLen_spec h16).1; omega
            have hpref := llsDecisionTable_getD_prefix hj_lt
            have hbeq : (f z == List.replicate (tower (stageOfLen (f z).length)) false) = true :=
              beq_iff_eq.mpr hanc
            simp only [llsLang, hne1, Bool.false_eq_true, ↓reduceIte, hlt, h16, hbeq, true_and, hpref]
          · have hne2 : (f z == List.replicate (tower (stageOfLen (f z).length)) false) = false :=
              beq_false_of_ne hanc
            simp [llsLang, hne1, hne2]
        · have hge : tower e ≤ (f z).length := Nat.le_of_not_lt hlt
          have hst : stageOfLen (f z).length = e := stageOfLen_unique hge hfy_lt_next
          have hne_z : f z ≠ z := by
            intro hfz; have hz' := hspec z; rw [hfz] at hz'
            simp only [complLang] at hz'; cases h : llsLang z <;> rw [h] at hz' <;> cases hz'
          have hne_anc : (f z == List.replicate (tower (stageOfLen (f z).length)) false) = false := by
            rw [hst]; exact beq_false_of_ne hne_z
          simp [llsLang, hne1, hlt, hne_anc]
    have hcontr := hspec z
    simp only [complLang, hAz, htbl_last] at hcontr
    cases h : llsLang (f z) <;> rw [h] at hcontr <;> cases hcontr

/-! ## Section 4: Shared Watanabe Separation Toolkit & `Comp_{k-tt}(E) ⊊ Comp_{(k+1)-tt}(E)` -/

/-- One-hot tag of width `m` with a single `true` bit at index `i` (when `i < m`). -/
def oneHotTag (m i : Nat) : Word :=
  List.replicate i false ++ [true] ++ List.replicate (m - 1 - i) false

/-- Length of `oneHotTag m i` equals `m` whenever `i < m`. -/
theorem oneHotTag_length {m i : Nat} (hi : i < m) : (oneHotTag m i).length = m := by
  simp only [oneHotTag, List.length_append, List.length_replicate, List.length_singleton]; omega

/-- Predicate testing whether a word is a valid one-hot tag (contains exactly one `true` bit). -/
def isOneHotTag (t : Word) : Bool := decide (t.count true = 1)

/-- Index of the leading `false`-prefix length (for a valid one-hot tag, the index of `true`). -/
def oneHotIdx (t : Word) : Nat := (t.takeWhile (fun b => !b)).length

/-- Every `oneHotTag m i` satisfies `isOneHotTag`. -/
theorem isOneHotTag_oneHotTag (m i : Nat) : isOneHotTag (oneHotTag m i) = true := by
  simp [isOneHotTag, oneHotTag, List.count_append, List.count_replicate]

/-- `oneHotIdx (oneHotTag m i) = i`. -/
theorem oneHotIdx_oneHotTag (m i : Nat) : oneHotIdx (oneHotTag m i) = i := by
  simp only [oneHotIdx, oneHotTag, List.append_assoc, List.cons_append, List.nil_append]
  have h : ∀ (j r : Nat), (List.replicate j false ++ true :: List.replicate r false).takeWhile (fun b => !b) =
      List.replicate j false := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ k ih =>
        intro r
        rw [List.replicate_succ, List.cons_append, List.takeWhile_cons]
        simp only [Bool.not_false, ↓reduceIte, ih r]
  rw [h i (m - 1 - i), List.length_replicate]

/-- Every valid one-hot tag `t` has `oneHotIdx t < t.length` and equals `oneHotTag t.length (oneHotIdx t)`. -/
theorem oneHotTag_of_isOneHotTag {t : Word} (ht : isOneHotTag t = true) :
    oneHotIdx t < t.length ∧ t = oneHotTag t.length (oneHotIdx t) := by
  have hc : t.count true = 1 := by simpa [isOneHotTag] using ht
  have hall_false : ∀ bs : Word, bs.count true = 0 → bs = List.replicate bs.length false := by
    intro bs; induction bs with
    | nil => intro _; rfl
    | cons c cs ihc =>
        intro h0
        cases c with
        | true => simp at h0
        | false =>
            have h0' : cs.count true = 0 := by simpa using h0
            rw [List.length_cons, List.replicate_succ, ← ihc h0']
  induction t with
  | nil => simp at hc
  | cons b bs ih =>
      cases b with
      | true =>
          have h0 : bs.count true = 0 := by simp at hc; omega
          have hrep := hall_false bs h0
          refine ⟨by simp [oneHotIdx], ?_⟩
          have hidx : oneHotIdx (true :: bs) = 0 := rfl
          rw [hidx]; simp only [oneHotTag, List.replicate_zero, List.nil_append, List.cons_append,
            List.length_cons, Nat.add_sub_cancel, Nat.sub_zero]
          exact congrArg (true :: ·) hrep
      | false =>
          have hc' : bs.count true = 1 := by simpa using hc
          obtain ⟨hlt, heq⟩ := ih (by simp [isOneHotTag, hc']) hc'
          have hidx : oneHotIdx (false :: bs) = oneHotIdx bs + 1 := by simp [oneHotIdx]
          refine ⟨by rw [hidx, List.length_cons]; omega, ?_⟩
          rw [hidx]
          simp only [oneHotTag, List.replicate_succ, List.cons_append, List.length_cons]
          have hsub : bs.length + 1 - 1 - (oneHotIdx bs + 1) = bs.length - 1 - oneHotIdx bs := by omega
          rw [hsub]
          exact congrArg (false :: ·) (by simpa [oneHotTag] using heq)

/-- `oneHotTag m` is injective in its index argument. -/
theorem oneHotTag_inj {m i j : Nat} (heq : oneHotTag m i = oneHotTag m j) : i = j := by
  have h1 := oneHotIdx_oneHotTag m i
  have h2 := oneHotIdx_oneHotTag m j
  rw [heq] at h1; omega

/-- `PolyFn` splitting a word `w` at unary length `n.length`: returns `pairWord (w.take n.length) (w.drop n.length)`. -/
theorem polyFn_splitAtLen :
    PolyFn (fun z : Word => pairWord ((fstWord z).take (sndWord z).length) ((fstWord z).drop (sndWord z).length)) := by
  let stepFn : Word → Word → Bool → Word := fun _ acc _ =>
    if (sndWord acc).isEmpty then acc
    else pairWord (isTrueHead (sndWord acc) :: fstWord acc) (sndWord acc).tail
  have hstep : PolyFn (fun z => stepFn (fstWord z) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))) := by
    let accE := polyFn_fst (polyFn_snd polyFn_id)
    let remE := polyFn_snd accE
    let pushE := polyFn_ite remE (polyFn_consBit true (polyFn_fst accE)) (polyFn_consBit false (polyFn_fst accE))
    exact polyFn_of_eq (polyFn_ite (polyFn_isNil remE) accE (polyFn_pair pushE (polyFn_tailW remE))) fun z => by
      dsimp only [stepFn]
      cases hrem : sndWord (fstWord (sndWord z)) with
      | nil => simp [isTrueHead]
      | cons b bs => cases b <;> simp [isTrueHead]
  have hloop := polyFn_boundedLoop (polyFn_snd polyFn_id) (polyFn_pair (polyFn_const []) (polyFn_fst polyFn_id)) hstep
    (fun z acc => (fstWord acc).length + (sndWord acc).length ≤ z.length ∧ acc.length ≤ 3 * z.length + 1)
    4 1
    (fun z acc h => by have := h.2; simp only [Nat.pow_one]; omega)
    (fun z => by have := fstWord_length_le z; exact ⟨by simp; omega, by simp [pairWord_length]; omega⟩)
    (fun z acc _ h => by
      rcases h with ⟨h1, h2⟩; dsimp only [stepFn]
      cases hrem : sndWord acc with
      | nil => simp only [List.isEmpty_nil, ↓reduceIte]; exact ⟨h1, h2⟩
      | cons b bs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
            sndWord_pairWord, List.length_cons, List.tail_cons, pairWord_length]
          rw [hrem, List.length_cons] at h1; exact ⟨by omega, by omega⟩)
  have hfold : ∀ (k : Nat) (loopW rev rem : Word), loopW.length = k →
      loopW.foldl (stepFn []) (pairWord rev rem) = pairWord ((rem.take k).reverse ++ rev) (rem.drop k) := by
    intro k; induction k with
    | zero => intro l rev rem hl; cases l <;> simp at hl ⊢
    | succ k ih =>
        intro l rev rem hl; cases l with | nil => simp at hl | cons c cs =>
        cases rem with
        | nil =>
            have hs : stepFn [] (pairWord rev []) c = pairWord rev [] := by simp [stepFn]
            rw [List.foldl_cons, hs, ih cs rev [] (by simp at hl; omega)]; simp
        | cons b bs =>
            have hb : isTrueHead (b :: bs) = b := by cases b <;> rfl
            have hs : stepFn [] (pairWord rev (b :: bs)) c = pairWord (b :: rev) bs := by simp [stepFn, hb]
            rw [List.foldl_cons, hs, ih cs (b :: rev) bs (by simp at hl; omega)]
            simp [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons, List.append_assoc]
  exact polyFn_of_eq (polyFn_pair (polyFn_comp polyFn_reverse (polyFn_fst hloop)) (polyFn_snd hloop)) fun z => by
    have hf := hfold (sndWord z).length (sndWord z) [] (fstWord z) rfl
    change pairWord (fstWord ((sndWord z).foldl (stepFn []) (pairWord [] (fstWord z)))).reverse
      (sndWord ((sndWord z).foldl (stepFn []) (pairWord [] (fstWord z)))) = _
    rw [hf]; simp

/-- `PolyFn` computing half-length and parity of a word:
`pairWord (List.replicate (w.length / 2) false) [decide (w.length % 2 = 1)]`. -/
theorem polyFn_div2Pair :
    PolyFn (fun w : Word => pairWord (List.replicate (w.length / 2) false) [decide (w.length % 2 = 1)]) := by
  let stepFn : Word → Word → Bool → Word := fun _ acc _ =>
    if (sndWord (sndWord acc)).isEmpty then acc
    else if isTrueHead (fstWord (sndWord acc)) then
      pairWord (false :: fstWord acc) (pairWord [false] (sndWord (sndWord acc)).tail)
    else pairWord (fstWord acc) (pairWord [true] (sndWord (sndWord acc)).tail)
  have hstep : PolyFn (fun z => stepFn (fstWord z) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))) := by
    let accE := polyFn_fst (polyFn_snd polyFn_id)
    let qE := polyFn_fst accE; let pE := polyFn_fst (polyFn_snd accE); let rE := polyFn_snd (polyFn_snd accE)
    exact polyFn_of_eq
      (polyFn_ite (polyFn_isNil rE) accE
        (polyFn_ite pE
          (polyFn_pair (polyFn_consBit false qE) (polyFn_pair (polyFn_const [false]) (polyFn_tailW rE)))
          (polyFn_pair qE (polyFn_pair (polyFn_const [true]) (polyFn_tailW rE)))))
      fun z => by
        dsimp only [stepFn]
        cases (sndWord (sndWord (fstWord (sndWord z)))).isEmpty with
        | true => simp [isTrueHead]
        | false => cases isTrueHead (fstWord (sndWord (fstWord (sndWord z)))) <;> simp [isTrueHead]
  have hloop2 := polyFn_boundedLoop polyFn_id
    (polyFn_pair (polyFn_const []) (polyFn_pair (polyFn_const [false]) polyFn_id)) hstep
    (fun w acc => (fstWord acc).length + (sndWord (sndWord acc)).length ≤ w.length ∧
      (fstWord (sndWord acc)).length = 1 ∧ acc.length ≤ 5 * w.length + 5)
    6 1
    (fun w acc h => by have := h.2.2; simp only [Nat.pow_one]; omega)
    (fun w => ⟨by simp, by simp, by simp [pairWord_length]; omega⟩)
    (fun w acc _ h => by
      rcases h with ⟨h1, h2, h3⟩; dsimp only [stepFn]
      cases hr : sndWord (sndWord acc) with
      | nil => simp only [List.isEmpty_nil, ↓reduceIte]; exact ⟨h1, h2, h3⟩
      | cons b bs =>
          rw [hr, List.length_cons] at h1
          cases isTrueHead (fstWord (sndWord acc)) <;>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
              sndWord_pairWord, List.tail_cons, List.length_cons, List.length_nil, pairWord_length] <;>
            exact ⟨by omega, trivial, by omega⟩)
  have hfold : ∀ (k : Nat) (loopW rem : Word) (q : Nat) (p : Bool),
      loopW.length = k → rem.length = k →
      loopW.foldl (stepFn []) (pairWord (List.replicate q false) (pairWord [p] rem)) =
      pairWord (List.replicate (q + (k + if p then 1 else 0) / 2) false)
        (pairWord [decide ((k + if p then 1 else 0) % 2 = 1)] []) := by
    intro k; induction k with
    | zero =>
        intro l rem q p hl hr; cases l <;> cases rem <;> simp at hl hr ⊢
        cases p <;> simp
    | succ k ih =>
        intro l rem q p hl hr
        cases l with | nil => simp at hl | cons c cs =>
        cases rem with | nil => simp at hr | cons b bs =>
        cases p with
        | false =>
            have hs : stepFn [] (pairWord (List.replicate q false) (pairWord [false] (b :: bs))) c =
                pairWord (List.replicate q false) (pairWord [true] bs) := by simp [stepFn, isTrueHead]
            rw [List.foldl_cons, hs, ih cs bs q true (by simp at hl; omega) (by simp at hr; omega)]
            have h1 : q + (k + 1) / 2 = q + (k + 1 + 0) / 2 := by omega
            have h2 : (k + 1) % 2 = (k + 1 + 0) % 2 := by omega
            simp only [↓reduceIte, Bool.false_eq_true, h1, h2]
        | true =>
            have hs : stepFn [] (pairWord (List.replicate q false) (pairWord [true] (b :: bs))) c =
                pairWord (List.replicate (q + 1) false) (pairWord [false] bs) := by
              simp [stepFn, isTrueHead, List.replicate_succ]
            rw [List.foldl_cons, hs, ih cs bs (q + 1) false (by simp at hl; omega) (by simp at hr; omega)]
            have h1 : q + 1 + (k + 0) / 2 = q + (k + 1 + 1) / 2 := by omega
            have h2 : (k + 0) % 2 = (k + 1 + 1) % 2 := by omega
            simp only [↓reduceIte, Bool.false_eq_true, h1, h2]
  exact polyFn_of_eq (polyFn_pair (polyFn_fst hloop2) (polyFn_fst (polyFn_snd hloop2))) fun w => by
    have hf := hfold w.length w w 0 false rfl rfl
    simp only [Nat.zero_add, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.replicate_zero] at hf
    change pairWord (fstWord (w.foldl (stepFn []) (pairWord [] (pairWord [false] w))))
      (fstWord (sndWord (w.foldl (stepFn []) (pairWord [] (pairWord [false] w))))) = _
    rw [hf]; simp

/-- `PolyFn` parsing a candidate one-hot tag into `pairWord [isOneHotTag t] (List.replicate (oneHotIdx t) false)`. -/
theorem polyFn_oneHotParse :
    PolyFn (fun t : Word => pairWord [isOneHotTag t] (List.replicate (oneHotIdx t) false)) := by
  let stepFn : Word → Word → Bool → Word := fun _ acc b =>
    if (sndWord (sndWord acc)).isEmpty then acc
    else if b then pairWord (false :: fstWord acc) (pairWord (fstWord (sndWord acc)) (sndWord (sndWord acc)).tail)
    else if (fstWord acc).isEmpty then
      pairWord (fstWord acc) (pairWord (false :: fstWord (sndWord acc)) (sndWord (sndWord acc)).tail)
    else pairWord (fstWord acc) (pairWord (fstWord (sndWord acc)) (sndWord (sndWord acc)).tail)
  have hstep : PolyFn (fun z => stepFn (fstWord z) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))) := by
    let accE := polyFn_fst (polyFn_snd polyFn_id)
    let cE := polyFn_fst accE; let iE := polyFn_fst (polyFn_snd accE); let rE := polyFn_snd (polyFn_snd accE)
    let bE := polyFn_snd (polyFn_snd polyFn_id)
    exact polyFn_of_eq
      (polyFn_ite (polyFn_isNil rE) accE
        (polyFn_ite bE
          (polyFn_pair (polyFn_consBit false cE) (polyFn_pair iE (polyFn_tailW rE)))
          (polyFn_ite (polyFn_isNil cE)
            (polyFn_pair cE (polyFn_pair (polyFn_consBit false iE) (polyFn_tailW rE)))
            (polyFn_pair cE (polyFn_pair iE (polyFn_tailW rE))))))
      fun z => by
        dsimp only [stepFn]
        cases (sndWord (sndWord (fstWord (sndWord z)))).isEmpty with
        | true => simp [isTrueHead]
        | false =>
            cases isTrueHead (sndWord (sndWord z)) with
            | true => simp [isTrueHead]
            | false => cases (fstWord (fstWord (sndWord z))).isEmpty <;> simp [isTrueHead]
  have hloop := polyFn_boundedLoop polyFn_id (polyFn_pair (polyFn_const []) (polyFn_pair (polyFn_const []) polyFn_id))
    hstep
    (fun t acc => (fstWord acc).length + (fstWord (sndWord acc)).length + (sndWord (sndWord acc)).length ≤ t.length ∧
      acc.length ≤ 6 * t.length + 4)
    7 1
    (fun t acc h => by have := h.2; simp only [Nat.pow_one]; omega)
    (fun t => ⟨by simp, by simp [pairWord_length]; omega⟩)
    (fun t acc b h => by
      rcases h with ⟨h1, h2⟩; dsimp only [stepFn]
      cases hr : sndWord (sndWord acc) with
      | nil => simp only [List.isEmpty_nil, ↓reduceIte]; exact ⟨h1, h2⟩
      | cons r rs =>
          rw [hr, List.length_cons] at h1
          cases b with
          | true =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
                sndWord_pairWord, List.length_cons, List.tail_cons, pairWord_length]
              exact ⟨by omega, by omega⟩
          | false =>
              cases (fstWord acc).isEmpty <;>
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
                  sndWord_pairWord, List.length_cons, List.tail_cons, pairWord_length] <;>
                exact ⟨by omega, by omega⟩)
  have hfold : ∀ (t rem : Word) (c idx : Nat), rem.length = t.length →
      t.foldl (stepFn []) (pairWord (List.replicate c false) (pairWord (List.replicate idx false) rem)) =
      pairWord (List.replicate (c + t.count true) false)
        (pairWord (List.replicate (if c = 0 then idx + oneHotIdx t else idx) false) []) := by
    intro t; induction t with
    | nil => intro rem c idx hr; cases rem <;> simp [oneHotIdx] at hr ⊢
    | cons b bs ih =>
        intro rem c idx hr; cases rem with | nil => simp at hr | cons r rs =>
        cases b with
        | true =>
            have hs : stepFn [] (pairWord (List.replicate c false) (pairWord (List.replicate idx false) (r :: rs)))
                true = pairWord (List.replicate (c + 1) false) (pairWord (List.replicate idx false) rs) := by
              simp [stepFn, List.replicate_succ]
            rw [List.foldl_cons, hs, ih rs (c + 1) idx (by simp at hr; omega)]
            have hct : (true :: bs).count true = bs.count true + 1 := by simp
            have hidx : oneHotIdx (true :: bs) = 0 := rfl
            rw [hct, hidx]
            cases c with
            | zero => simp [Nat.add_comm]
            | succ c' => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; congr 2; omega
        | false =>
            have hct : (false :: bs).count true = bs.count true := by simp
            have hidx : oneHotIdx (false :: bs) = oneHotIdx bs + 1 := by simp [oneHotIdx]
            cases c with
            | zero =>
                have hs : stepFn [] (pairWord [] (pairWord (List.replicate idx false) (r :: rs))) false =
                    pairWord [] (pairWord (List.replicate (idx + 1) false) rs) := by
                  simp [stepFn, List.replicate_succ]
                have hih := ih rs 0 (idx + 1) (by simp at hr; omega)
                simp only [List.replicate_zero, Nat.zero_add, ↓reduceIte] at hih
                rw [List.foldl_cons, List.replicate_zero, hs, hih, hct, hidx]
                simp [Nat.add_assoc, Nat.add_comm]
            | succ c' =>
                have hs : stepFn [] (pairWord (List.replicate (c' + 1) false)
                    (pairWord (List.replicate idx false) (r :: rs))) false =
                    pairWord (List.replicate (c' + 1) false) (pairWord (List.replicate idx false) rs) := by
                  simp [stepFn, List.replicate_succ]
                rw [List.foldl_cons, hs, ih rs (c' + 1) idx (by simp at hr; omega)]
                rw [hct]; simp
  exact polyFn_of_eq
    (polyFn_pair (polyFn_eqWord (polyFn_fst hloop) (polyFn_const [false])) (polyFn_fst (polyFn_snd hloop)))
    fun t => by
      have hf := hfold t t 0 0 rfl
      simp only [Nat.zero_add, ↓reduceIte, List.replicate_zero] at hf
      change pairWord [fstWord (t.foldl (stepFn []) (pairWord [] (pairWord [] t))) == [false]]
        (fstWord (sndWord (t.foldl (stepFn []) (pairWord [] (pairWord [] t))))) = _
      rw [hf]; simp only [fstWord_pairWord, sndWord_pairWord, isOneHotTag]
      congr 2
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h; have := congrArg List.length h; simpa using this
      · intro h; simp [h]

/-- Exact decidable characterization of valid `pairWord` cells via `fstWord`/`sndWord` round-trip. -/
theorem isValidPair_iff (xs : Word) :
    pairWord (fstWord xs) (sndWord xs) = xs ↔ unpairWord xs = some (fstWord xs, sndWord xs) := by
  constructor
  · intro h; conv_lhs => rw [← h]; exact unpairWord_pairWord _ _
  · intro h; exact (unpairWord_sound h).symm

/-- Fuel-irrelevance of `decodeWordListAux` once `fuel ≥ xs.length`. -/
theorem decodeWordListAux_eq_decodeWordList :
    ∀ (fuel : Nat) (xs : Word), xs.length ≤ fuel → decodeWordListAux fuel xs = decodeWordList xs
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | fuel + 1, xs, h => by
      unfold decodeWordList
      cases hlen : xs.length with
      | zero =>
          have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
          subst hx; simp [decodeWordListAux, unpairWord, parseUnary]
      | succ m =>
          simp only [decodeWordListAux]
          cases hu : unpairWord xs with
          | none => rfl
          | some p =>
              dsimp only
              have hlt := sndWord_length_lt_of_unpair hu
              have h1 := decodeWordListAux_eq_decodeWordList fuel p.2 (by omega)
              have h2 := decodeWordListAux_eq_decodeWordList m p.2 (by omega)
              rw [h1, h2]

/-- Unfolding `decodeWordList` on a valid `pairWord` cell. -/
theorem decodeWordList_of_isValidPair {xs : Word} (h : pairWord (fstWord xs) (sndWord xs) = xs) :
    decodeWordList xs = fstWord xs :: decodeWordList (sndWord xs) ∧ (sndWord xs).length < xs.length := by
  have hu := (isValidPair_iff xs).mp h
  have hlt := sndWord_length_lt_of_unpair hu
  refine ⟨?_, hlt⟩
  cases hlen : xs.length with
  | zero => omega
  | succ m =>
      unfold decodeWordList
      rw [hlen]; simp only [decodeWordListAux, hu]
      rw [decodeWordListAux_eq_decodeWordList m (sndWord xs) (by omega)]
      rfl

/-- On any word failing the `pairWord` round-trip test, `decodeWordList` returns `[]`. -/
theorem decodeWordList_of_not_isValidPair {xs : Word} (h : pairWord (fstWord xs) (sndWord xs) ≠ xs) :
    decodeWordList xs = [] := by
  have hnone : unpairWord xs = none := by
    cases hu : unpairWord xs with
    | none => rfl
    | some p =>
        have hfst : fstWord xs = p.1 := by simp [fstWord, hu]
        have hsnd : sndWord xs = p.2 := by simp [sndWord, hu]
        exact absurd (by rw [hfst, hsnd]; exact (unpairWord_sound hu).symm) h
  cases hlen : xs.length with
  | zero => unfold decodeWordList; rw [hlen]; rfl
  | succ m => unfold decodeWordList; rw [hlen]; simp [decodeWordListAux, hnone]

/-- `PolyFn` membership test `fstWord z ∈ decodeWordList (sndWord z)`. -/
theorem polyFn_wordList_mem :
    PolyFn (fun z : Word => [decide (fstWord z ∈ decodeWordList (sndWord z))]) := by
  let stepFn : Word → Word → Bool → Word := fun z acc _ =>
    let rem := fstWord acc
    if pairWord (fstWord rem) (sndWord rem) == rem then
      pairWord (sndWord rem) (if fstWord rem == fstWord z then [true] else sndWord acc)
    else acc
  have hstep : PolyFn (fun p => stepFn (fstWord p) (fstWord (sndWord p))
      (isTrueHead (sndWord (sndWord p)))) := by
    let zE := polyFn_fst polyFn_id; let accE := polyFn_fst (polyFn_snd polyFn_id)
    let remE := polyFn_fst accE; let fE := polyFn_snd accE
    let validE := polyFn_eqWord (polyFn_pair (polyFn_fst remE) (polyFn_snd remE)) remE
    exact polyFn_of_eq
      (polyFn_ite validE
        (polyFn_pair (polyFn_snd remE)
          (polyFn_ite (polyFn_eqWord (polyFn_fst remE) (polyFn_fst zE)) (polyFn_const [true]) fE))
        accE)
      fun p => by
        dsimp only [stepFn]
        cases (pairWord (fstWord (fstWord (fstWord (sndWord p))))
            (sndWord (fstWord (fstWord (sndWord p)))) == fstWord (fstWord (sndWord p))) with
        | false => simp [isTrueHead]
        | true => cases (fstWord (fstWord (fstWord (sndWord p))) == fstWord (fstWord p)) <;> simp [isTrueHead]
  have hloop := polyFn_boundedLoop (polyFn_snd polyFn_id)
    (polyFn_pair (polyFn_snd polyFn_id) (polyFn_const [false])) hstep
    (fun z acc => (fstWord acc).length ≤ (sndWord z).length ∧ (sndWord acc).length = 1 ∧
      acc.length ≤ 3 * z.length + 3)
    4 1
    (fun z acc h => by have := h.2.2; simp only [Nat.pow_one]; omega)
    (fun z => by have := sndWord_length_le z; exact ⟨by simp, by simp, by simp [pairWord_length]; omega⟩)
    (fun z acc _ h => by
      rcases h with ⟨h1, h2, h3⟩; dsimp only [stepFn]
      have hs := sndWord_length_le z
      cases hv : (pairWord (fstWord (fstWord acc)) (sndWord (fstWord acc)) == fstWord acc) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨h1, h2, h3⟩
      | true =>
          have htl := Nat.le_trans (sndWord_length_le (fstWord acc)) h1
          simp only [↓reduceIte, fstWord_pairWord, sndWord_pairWord, pairWord_length]
          split_ifs <;> exact ⟨htl, by simp [h2], by simp [h2]; omega⟩)
  have hfold : ∀ (k : Nat) (loopW z rem : Word) (b : Bool),
      loopW.length = k → rem.length ≤ k →
      sndWord (loopW.foldl (stepFn z) (pairWord rem [b])) = [b || decide (fstWord z ∈ decodeWordList rem)] := by
    intro k; induction k with
    | zero =>
        intro l z rem b hl hr
        cases l <;> cases rem <;> simp [decodeWordList, decodeWordListAux] at hl hr ⊢
    | succ k ih =>
        intro l z rem b hl hr
        cases l with | nil => simp at hl | cons c cs =>
        by_cases hv : pairWord (fstWord rem) (sndWord rem) = rem
        · obtain ⟨hdec, hlt⟩ := decodeWordList_of_isValidPair hv
          have hbv : (pairWord (fstWord rem) (sndWord rem) == rem) = true := beq_iff_eq.mpr hv
          have hs : stepFn z (pairWord rem [b]) c =
              pairWord (sndWord rem) [b || (fstWord rem == fstWord z)] := by
            simp only [stepFn, fstWord_pairWord, sndWord_pairWord, hbv, ↓reduceIte]
            cases (fstWord rem == fstWord z) <;> cases b <;> rfl
          rw [List.foldl_cons, hs, ih cs z (sndWord rem) _ (by simp at hl; omega) (by omega), hdec]
          congr 1; rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons,
            beq_iff_eq]; tauto
        · have hdec := decodeWordList_of_not_isValidPair hv
          have hconst : ∀ (m : Word), m.foldl (stepFn z) (pairWord rem [b]) = pairWord rem [b] := by
            intro m; induction m with
            | nil => rfl
            | cons d ds ihd =>
                have hs : stepFn z (pairWord rem [b]) d = pairWord rem [b] := by
                  simp [stepFn, hv]
                rw [List.foldl_cons, hs, ihd]
          rw [hconst, sndWord_pairWord, hdec]; simp
  exact polyFn_of_eq (polyFn_snd hloop) fun z => by
    have hf := hfold (sndWord z).length (sndWord z) z (sndWord z) false rfl (Nat.le_refl _)
    simpa [Bool.false_or] using hf

/-- `PolyFn` taking the first `(sndWord z).length` elements of `decodeWordList (fstWord z)`,
re-encoded via `encodeWordList`. -/
theorem polyFn_wordList_take :
    PolyFn (fun z : Word => encodeWordList ((decodeWordList (fstWord z)).take (sndWord z).length)) := by
  let stepFn : Word → Word → Bool → Word := fun _ acc _ =>
    let rem := fstWord acc
    if pairWord (fstWord rem) (sndWord rem) == rem then
      pairWord (sndWord rem) (pairWord (fstWord rem) (sndWord acc))
    else acc
  have hstep : PolyFn (fun p => stepFn (fstWord p) (fstWord (sndWord p))
      (isTrueHead (sndWord (sndWord p)))) := by
    let accE := polyFn_fst (polyFn_snd polyFn_id)
    let remE := polyFn_fst accE
    let validE := polyFn_eqWord (polyFn_pair (polyFn_fst remE) (polyFn_snd remE)) remE
    exact polyFn_of_eq
      (polyFn_ite validE (polyFn_pair (polyFn_snd remE) (polyFn_pair (polyFn_fst remE) (polyFn_snd accE))) accE)
      fun p => by
        dsimp only [stepFn]
        cases (pairWord (fstWord (fstWord (fstWord (sndWord p))))
            (sndWord (fstWord (fstWord (sndWord p)))) == fstWord (fstWord (sndWord p))) <;> simp [isTrueHead]
  have hloop := polyFn_boundedLoop (polyFn_snd polyFn_id)
    (polyFn_pair (polyFn_fst polyFn_id) (polyFn_const [])) hstep
    (fun z acc => (fstWord acc).length + (sndWord acc).length ≤ z.length ∧ acc.length ≤ 3 * z.length + 1)
    4 1
    (fun z acc h => by have := h.2; simp only [Nat.pow_one]; omega)
    (fun z => by have := fstWord_length_le z; exact ⟨by simp; omega, by simp [pairWord_length]; omega⟩)
    (fun z acc _ h => by
      rcases h with ⟨h1, h2⟩; dsimp only [stepFn]
      by_cases hv : pairWord (fstWord (fstWord acc)) (sndWord (fstWord acc)) = fstWord acc
      · have hbv : (pairWord (fstWord (fstWord acc)) (sndWord (fstWord acc)) == fstWord acc) = true :=
          beq_iff_eq.mpr hv
        have hlen_eq : 2 * (fstWord (fstWord acc)).length + (sndWord (fstWord acc)).length + 1 =
            (fstWord acc).length := by
          have := congrArg List.length hv; simpa [pairWord_length] using this
        simp only [hbv, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, pairWord_length]
        exact ⟨by omega, by omega⟩
      · have hbv : (pairWord (fstWord (fstWord acc)) (sndWord (fstWord acc)) == fstWord acc) = false :=
          beq_false_of_ne hv
        simp only [hbv, Bool.false_eq_true, ↓reduceIte]; exact ⟨h1, h2⟩)
  have hfold : ∀ (k : Nat) (loopW rem : Word) (rev : List Word), loopW.length = k →
      sndWord (loopW.foldl (stepFn []) (pairWord rem (encodeWordList rev))) =
        encodeWordList (((decodeWordList rem).take k).reverse ++ rev) := by
    intro k; induction k with
    | zero => intro l rem rev hl; cases l <;> simp at hl ⊢
    | succ k ih =>
        intro l rem rev hl; cases l with | nil => simp at hl | cons c cs =>
        by_cases hv : pairWord (fstWord rem) (sndWord rem) = rem
        · obtain ⟨hdec, _⟩ := decodeWordList_of_isValidPair hv
          have hs : stepFn [] (pairWord rem (encodeWordList rev)) c =
              pairWord (sndWord rem) (encodeWordList (fstWord rem :: rev)) := by
            simp [stepFn, hv, encodeWordList]
          rw [List.foldl_cons, hs, hdec, ih cs (sndWord rem) (fstWord rem :: rev) (by simp at hl; omega)]
          simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]
        · have hdec := decodeWordList_of_not_isValidPair hv
          have hconst : ∀ (m : Word), m.foldl (stepFn []) (pairWord rem (encodeWordList rev)) =
              pairWord rem (encodeWordList rev) := by
            intro m; induction m with
            | nil => rfl
            | cons d ds ihd =>
                have hs : stepFn [] (pairWord rem (encodeWordList rev)) d =
                    pairWord rem (encodeWordList rev) := by simp [stepFn, hv]
                rw [List.foldl_cons, hs, ihd]
          rw [hconst, sndWord_pairWord, hdec]; simp
  exact polyFn_of_eq (polyFn_comp (polyFn_snd hloop) (polyFn_pair (polyFn_snd hloop) (polyFn_snd hloop))) fun z => by
    have hf1 := hfold (sndWord z).length (sndWord z) (fstWord z) [] rfl
    simp only [encodeWordList_nil, List.append_nil] at hf1
    set xs := (decodeWordList (fstWord z)).take (sndWord z).length
    have hf2 := hfold (encodeWordList xs.reverse).length (encodeWordList xs.reverse) (encodeWordList xs.reverse) [] rfl
    simp only [encodeWordList_nil, List.append_nil, decodeWordList_encodeWordList] at hf2
    have htake : xs.reverse.take (encodeWordList xs.reverse).length = xs.reverse :=
      List.take_of_length_le (list_length_le_encodeWordList xs.reverse)
    rw [htake, List.reverse_reverse] at hf2
    simp only [fstWord_pairWord, sndWord_pairWord]
    have hst : ∀ a, stepFn a = stepFn [] := fun _ => rfl
    simp only [hst, hf1, hf2]

/-- Unified guarded-exponential query-list evaluator: given an `ExpFn` query-list generator `wlF`
and an oracle-free closed program `qProg` that evaluates `evalQ w q` on every `q ∈ decodeWordList (wlF w)`
within fuel `2 ^ (c_q * (w.length + 1))`, the mapped answer bitstring `(decodeWordList (wlF w)).map (evalQ w)`
belongs to `ExpFn`. -/
theorem expFn_mapWordList_guard {wlF : Word → Word} (hwl : ExpFn wlF)
    {evalQ : Word → Word → Bool} (qProg : OWProg) (c_q : Nat)
    (hof_q : OracleFree qProg = true) (hcl_q : Closed1 qProg = true)
    (hspec_q : ∀ w q, q ∈ decodeWordList (wlF w) → ∃ r,
      evalOW (2 ^ (c_q * (w.length + 1))) (fun _ => false) [pairWord w q] qProg = some ([evalQ w q], r, [])) :
    ExpFn (fun w => (decodeWordList (wlF w)).map (evalQ w)) := by
  obtain ⟨Cw, hCw⟩ := expFn_length_bound hwl
  let stepFn : Word → Word → Bool → Word := fun w acc _ =>
    let rem := fstWord acc
    if pairWord (fstWord rem) (sndWord rem) == rem then
      pairWord (sndWord rem) (sndWord acc ++ [evalQ w (fstWord rem)])
    else acc
  let accP : OWProg := .unary .fstW (.unary .sndW (.var 0))
  let remP : OWProg := .unary .fstW accP
  let bitsP : OWProg := .unary .sndW accP
  let wP : OWProg := .unary .fstW (.var 0)
  let validP : OWProg := .binary .eqWord (.binary .pairW (.unary .fstW remP) (.unary .sndW remP)) remP
  let qArgP : OWProg := .binary .pairW wP (.unary .fstW remP)
  let callQP : OWProg := .letE qArgP qProg
  let stepP : OWProg :=
    .ite validP (.binary .pairW (.unary .sndW remP) (.binary .appendW bitsP callQP)) accP
  let Inv : Word → Word → Prop := fun w acc =>
    ∃ (rem bits : Word), acc = pairWord rem bits ∧
      (∀ q, q ∈ decodeWordList rem → q ∈ decodeWordList (wlF w)) ∧
      rem.length + bits.length ≤ (wlF w).length
  have hstep_of : OracleFree stepP = true := by
    simp [stepP, accP, remP, bitsP, wP, validP, qArgP, callQP, OracleFree, hof_q]
  have hstep_cl : Closed1 stepP = true := by
    simp [stepP, accP, remP, bitsP, wP, validP, qArgP, callQP, Closed1, ClosedAt,
      closedAt_mono (by omega : 1 ≤ 2) qProg hcl_q]
  let c_st := max c_q (Cw + 6) + 10
  have hloop := expFn_boundedLoop (stepFn := stepFn) hwl (expFn_pair hwl (expFn_const [])) Inv (Cw + 3) c_st
    stepP hstep_of hstep_cl
    (fun w acc h => by
      rcases h with ⟨rem, bits, rfl, _, hlen⟩
      have hwl_le := hCw w
      have hpos : 1 ≤ 2 ^ (Cw * (w.length + 1)) := Nat.one_le_pow _ _ (by decide)
      simp only [pairWord_length]
      calc 2 * rem.length + bits.length + 1
          ≤ 4 * 2 ^ (Cw * (w.length + 1)) := by omega
        _ = 2 ^ (2 + Cw * (w.length + 1)) := by rw [Nat.pow_add]
        _ ≤ 2 ^ ((Cw + 3) * (w.length + 1)) := by apply Nat.pow_le_pow_right (by decide); nlinarith)
    (fun w => ⟨wlF w, [], rfl, fun _ h => h, by simp⟩)
    (fun w acc _ h => by
      rcases h with ⟨rem, bits, rfl, hsub, hlen⟩
      dsimp only [stepFn]
      by_cases hv : pairWord (fstWord rem) (sndWord rem) = rem
      · obtain ⟨hdec, hlt⟩ := decodeWordList_of_isValidPair hv
        have hbv : (pairWord (fstWord rem) (sndWord rem) == rem) = true := beq_iff_eq.mpr hv
        refine ⟨sndWord rem, bits ++ [evalQ w (fstWord rem)], by simp [hbv], ?_, ?_⟩
        · intro q hq; exact hsub q (by rw [hdec]; exact List.mem_cons_of_mem _ hq)
        · simp only [List.length_append, List.length_singleton]; omega
      · have hbv : (pairWord (fstWord rem) (sndWord rem) == rem) = false := beq_false_of_ne hv
        exact ⟨rem, bits, by simp [hbv], hsub, hlen⟩)
    (fun w acc b h => by
      rcases h with ⟨rem, bits, rfl, hsub, hlen⟩
      let z := pairWord w (pairWord (pairWord rem bits) [b])
      have hwl_le := hCw w
      have hw_le : w.length ≤ 2 ^ (w.length + 1) := by have := Nat.lt_two_pow_self (n := w.length + 1); omega
      have hz_le : z.length ≤ 16 * 2 ^ (Cw * (w.length + 1)) + 4 * w.length + 16 := by
        simp only [z, pairWord_length, List.length_singleton]; omega
      have h1 : 2 ^ (Cw * (w.length + 1)) ≤ 2 ^ ((c_st - 10) * (w.length + 1)) := by
        apply Nat.pow_le_pow_right (by decide); exact Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 ^ (c_q * (w.length + 1)) ≤ 2 ^ ((c_st - 10) * (w.length + 1)) := by
        apply Nat.pow_le_pow_right (by decide); exact Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 ^ (w.length + 1) ≤ 2 ^ ((c_st - 10) * (w.length + 1)) := by
        apply Nat.pow_le_pow_right (by decide); exact Nat.le_mul_of_pos_left _ (by omega)
      have hpow10 : 1024 * 2 ^ ((c_st - 10) * (w.length + 1)) ≤ 2 ^ (c_st * (w.length + 1)) := by
        have h1024 : (1024 : Nat) = 2 ^ 10 := rfl
        have hsub10 : 10 + (c_st - 10) * (w.length + 1) ≤ c_st * (w.length + 1) := by
          have : 10 + (c_st - 10) = c_st := by omega
          nlinarith
        rw [h1024, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hsub10
      have hpos10 : 1 ≤ 2 ^ ((c_st - 10) * (w.length + 1)) := Nat.one_le_pow _ _ (by decide)
      have h_acc : ∃ r, evalOW 3 (fun _ => false) [z] accP = some (pairWord rem bits, r, []) := by
        simpa [accP, z, evalUnaryOp] using run_unary .fstW (run_unary .sndW (run_var (fun _ => false) [z] 0))
      have h_rem : ∃ r, evalOW 4 (fun _ => false) [z] remP = some (rem, r, []) := by
        simpa [remP, evalUnaryOp] using run_unary .fstW h_acc
      have h_hd : ∃ r, evalOW 5 (fun _ => false) [z] (.unary .fstW remP) = some (fstWord rem, r, []) :=
        run_unary .fstW h_rem
      have h_tl : ∃ r, evalOW 5 (fun _ => false) [z] (.unary .sndW remP) = some (sndWord rem, r, []) :=
        run_unary .sndW h_rem
      have h_re : ∃ r, evalOW (3 * z.length + 12) (fun _ => false) [z]
          (.binary .pairW (.unary .fstW remP) (.unary .sndW remP)) =
          some (pairWord (fstWord rem) (sndWord rem), r, []) := by
        have hl1 : (fstWord rem).length ≤ z.length := Nat.le_trans (fstWord_length_le _) (by simp [z]; omega)
        have hl2 : (sndWord rem).length ≤ z.length := Nat.le_trans (sndWord_length_le _) (by simp [z]; omega)
        exact run_mono (by simp [binOpCost]; omega) (run_binary .pairW h_hd h_tl)
      have h_valid : ∃ r, evalOW (7 * z.length + 20) (fun _ => false) [z] validP =
          some ([pairWord (fstWord rem) (sndWord rem) == rem], r, []) := by
        have hl1 : (pairWord (fstWord rem) (sndWord rem)).length ≤ 3 * z.length + 1 := by
          have := fstWord_length_le rem; have := sndWord_length_le rem; simp [z, pairWord_length]; omega
        have hl2 : rem.length ≤ z.length := by simp [z, pairWord_length]; omega
        exact run_mono (by simp [binOpCost]; omega) (run_binary .eqWord h_re h_rem)
      by_cases hv : pairWord (fstWord rem) (sndWord rem) = rem
      · obtain ⟨hdec, _⟩ := decodeWordList_of_isValidPair hv
        have hbv : (pairWord (fstWord rem) (sndWord rem) == rem) = true := beq_iff_eq.mpr hv
        have hmem : fstWord rem ∈ decodeWordList (wlF w) := hsub _ (by rw [hdec]; exact List.mem_cons_self)
        obtain ⟨rq, hq_run⟩ := hspec_q w (fstWord rem) hmem
        have hq_run' : evalOW (2 ^ (c_q * (w.length + 1))) (fun _ => false) [pairWord w (fstWord rem), z] qProg =
            some ([evalQ w (fstWord rem)], rq, []) := by rw [evalOW_closed1 hcl_q]; exact hq_run
        have h_w : ∃ r, evalOW 2 (fun _ => false) [z] wP = some (w, r, []) := by
          simpa [wP, z, evalUnaryOp] using run_unary .fstW (run_var (fun _ => false) [z] 0)
        have h_bits : ∃ r, evalOW 4 (fun _ => false) [z] bitsP = some (bits, r, []) := by
          simpa [bitsP, evalUnaryOp] using run_unary .sndW h_acc
        have h_qarg : ∃ r, evalOW (3 * z.length + 10) (fun _ => false) [z] qArgP =
            some (pairWord w (fstWord rem), r, []) := by
          have hl1 : w.length ≤ z.length := by simp [z, pairWord_length]; omega
          have hl2 : (fstWord rem).length ≤ z.length := Nat.le_trans (fstWord_length_le _) (by simp [z]; omega)
          exact run_mono (by simp [binOpCost]; omega) (run_binary .pairW h_w h_hd)
        have h_call : ∃ r, evalOW (3 * z.length + 12 + 2 ^ (c_q * (w.length + 1))) (fun _ => false) [z] callQP =
            some ([evalQ w (fstWord rem)], r, []) := run_mono (by omega) (run_letE h_qarg ⟨rq, hq_run'⟩)
        have h_app : ∃ r, evalOW (4 * z.length + 20 + 2 ^ (c_q * (w.length + 1))) (fun _ => false) [z]
            (.binary .appendW bitsP callQP) = some (bits ++ [evalQ w (fstWord rem)], r, []) := by
          have hl : bits.length ≤ z.length := by simp [z, pairWord_length]; omega
          exact run_mono (by simp [binOpCost]; omega) (run_binary .appendW h_bits h_call)
        have h_pair : ∃ r, evalOW (16 * z.length + 70 + 2 ^ (c_q * (w.length + 1))) (fun _ => false) [z]
            (.binary .pairW (.unary .sndW remP) (.binary .appendW bitsP callQP)) =
            some (pairWord (sndWord rem) (bits ++ [evalQ w (fstWord rem)]), r, []) := by
          have hl1 : (sndWord rem).length ≤ z.length := Nat.le_trans (sndWord_length_le _) (by simp [z]; omega)
          have hl2 : bits.length ≤ z.length := by simp only [z, pairWord_length]; omega
          exact run_mono (by simp only [binOpCost, List.length_append, List.length_singleton]; omega)
            (run_binary .pairW h_tl h_app)
        have hite := run_ite (f := accP) h_valid (by simpa [hbv, isTrueHead] using h_pair)
        have htot : (7 * z.length + 20) + (16 * z.length + 70 + 2 ^ (c_q * (w.length + 1))) + 1 ≤
            2 ^ (c_st * (w.length + 1)) := by omega
        exact run_mono htot (by simpa [stepP, stepFn, z, hv] using hite)
      · have hbv : (pairWord (fstWord rem) (sndWord rem) == rem) = false := beq_false_of_ne hv
        have hite := run_ite (t := .binary .pairW (.unary .sndW remP) (.binary .appendW bitsP callQP))
          h_valid (by simpa [hbv, isTrueHead] using h_acc)
        have htot : (7 * z.length + 20) + 3 + 1 ≤ 2 ^ (c_st * (w.length + 1)) := by omega
        exact run_mono htot (by simpa [stepP, stepFn, z, hv] using hite))
  have hfold : ∀ (k : Nat) (loopW w rem bits : Word),
      loopW.length = k → rem.length ≤ k →
      sndWord (loopW.foldl (stepFn w) (pairWord rem bits)) = bits ++ (decodeWordList rem).map (evalQ w) := by
    intro k; induction k with
    | zero => intro l w rem bits hl hr; cases l <;> cases rem <;> simp [decodeWordList, decodeWordListAux] at hl hr ⊢
    | succ k ih =>
        intro l w rem bits hl hr; cases l with | nil => simp at hl | cons c cs =>
        by_cases hv : pairWord (fstWord rem) (sndWord rem) = rem
        · obtain ⟨hdec, hlt⟩ := decodeWordList_of_isValidPair hv
          have hs : stepFn w (pairWord rem bits) c =
              pairWord (sndWord rem) (bits ++ [evalQ w (fstWord rem)]) := by simp [stepFn, hv]
          rw [List.foldl_cons, hs, ih cs w (sndWord rem) _ (by simp at hl; omega) (by omega), hdec]
          simp [List.append_assoc]
        · have hdec := decodeWordList_of_not_isValidPair hv
          have hconst : ∀ (m : Word), m.foldl (stepFn w) (pairWord rem bits) = pairWord rem bits := by
            intro m; induction m with
            | nil => rfl
            | cons d ds ihd =>
                have hs : stepFn w (pairWord rem bits) d = pairWord rem bits := by simp [stepFn, hv]
                rw [List.foldl_cons, hs, ihd]
          rw [hconst, sndWord_pairWord, hdec]; simp
  exact expFn_of_eq (expFn_snd hloop) fun w => by
    have hf := hfold (wlF w).length (wlF w) w (wlF w) [] rfl (Nat.le_refl _)
    simpa using hf

/-- Evaluating an `InE` oracle `A` on all short queries (`q.length < (thrF w).length ≤ w.length`)
in an `ExpFn` query list stays in `ExpFn`. -/
theorem expFn_evalShortQueries {A : Lang} (hA : InE A)
    {wlF : Word → Word} (hwl : ExpFn wlF)
    {thrF : Word → Word} (hthr : PolyFn thrF) (hthr_le : ∀ w : Word, (thrF w).length ≤ w.length) :
    ExpFn (fun w => (decodeWordList (wlF w)).map (fun q => if q.length < (thrF w).length then A q else false)) := by
  rcases hA with ⟨wA⟩
  have hcond : PolyFn (fun z : Word => [decide ((sndWord z).length < (thrF (fstWord z)).length)]) :=
    polyFn_of_eq (polyFn_comp polyFn_lenLe (polyFn_pair (polyFn_consBit false (polyFn_snd polyFn_id))
      (polyFn_comp hthr (polyFn_fst polyFn_id)))) fun z => by
      simp only [fstWord_pairWord, sndWord_pairWord, List.length_cons, Nat.lt_iff_add_one_le]
  rcases hcond with ⟨wc⟩
  obtain ⟨Cw, hCw⟩ := expFn_length_bound hwl
  let qProg : OWProg := .ite wc.prog (.letE (.unary .sndW (.var 0)) wA.prog) (.const [false])
  have hof : OracleFree qProg = true := by simp [qProg, OracleFree, wc.oracleFree, wA.oracleFree]
  have hcl : Closed1 qProg = true := by
    simp [qProg, Closed1, ClosedAt, wc.closed1, closedAt_mono (by omega : 1 ≤ 2) wA.prog wA.closed1]
  let c_q := max wA.coeff (wc.coeff + wc.deg * (Cw + 5) + Cw + 10) + 6
  refine expFn_mapWordList_guard hwl qProg c_q hof hcl fun w q hmem => ?_
  have hq_le : q.length < (wlF w).length := decodeWordList_mem_length_lt hmem
  have hwl_le := hCw w
  have hw_le : w.length ≤ 2 ^ (w.length + 1) := by have := Nat.lt_two_pow_self (n := w.length + 1); omega
  have hpos : 1 ≤ 2 ^ (Cw * (w.length + 1)) := Nat.one_le_pow _ _ (by decide)
  have hzl : (pairWord w q).length + 1 ≤ 2 ^ ((Cw + 5) * (w.length + 1)) := by
    simp only [pairWord_length]
    have h1 : 2 ^ (w.length + 1) ≤ 2 ^ ((Cw + 1) * (w.length + 1)) := by
      apply Nat.pow_le_pow_right (by decide); nlinarith
    have h2 : 2 ^ (Cw * (w.length + 1)) ≤ 2 ^ ((Cw + 1) * (w.length + 1)) := by
      apply Nat.pow_le_pow_right (by decide); nlinarith
    calc 2 * w.length + q.length + 1 + 1
        ≤ 16 * 2 ^ ((Cw + 1) * (w.length + 1)) := by omega
      _ = 2 ^ (4 + (Cw + 1) * (w.length + 1)) := by rw [Nat.pow_add]
      _ ≤ 2 ^ ((Cw + 5) * (w.length + 1)) := by apply Nat.pow_le_pow_right (by decide); nlinarith
  have hc_pow : wc.coeff * ((pairWord w q).length + 1) ^ wc.deg ≤
      2 ^ ((wc.coeff + wc.deg * (Cw + 5)) * (w.length + 1)) := by
    have hcoeff : wc.coeff ≤ 2 ^ wc.coeff := by have := Nat.lt_two_pow_self (n := wc.coeff); omega
    have hcoeff2 : wc.coeff ≤ 2 ^ (wc.coeff * (w.length + 1)) :=
      Nat.le_trans hcoeff (Nat.pow_le_pow_right (by decide) (by nlinarith))
    have hpow : ((pairWord w q).length + 1) ^ wc.deg ≤ 2 ^ (wc.deg * (Cw + 5) * (w.length + 1)) := by
      calc ((pairWord w q).length + 1) ^ wc.deg
          ≤ (2 ^ ((Cw + 5) * (w.length + 1))) ^ wc.deg := Nat.pow_le_pow_left hzl _
        _ = 2 ^ ((Cw + 5) * (w.length + 1) * wc.deg) := (Nat.pow_mul _ _ _).symm
        _ = 2 ^ (wc.deg * (Cw + 5) * (w.length + 1)) := by congr 1; ring
    calc wc.coeff * ((pairWord w q).length + 1) ^ wc.deg
        ≤ 2 ^ (wc.coeff * (w.length + 1)) * 2 ^ (wc.deg * (Cw + 5) * (w.length + 1)) := Nat.mul_le_mul hcoeff2 hpow
      _ = 2 ^ (wc.coeff * (w.length + 1) + wc.deg * (Cw + 5) * (w.length + 1)) := (Nat.pow_add _ _ _).symm
      _ = 2 ^ ((wc.coeff + wc.deg * (Cw + 5)) * (w.length + 1)) := by congr 1; ring
  have h1 : 2 ^ ((wc.coeff + wc.deg * (Cw + 5)) * (w.length + 1)) ≤ 2 ^ ((c_q - 6) * (w.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide); exact Nat.mul_le_mul_right _ (by omega)
  have h2 : 2 ^ (wA.coeff * (w.length + 1)) ≤ 2 ^ ((c_q - 6) * (w.length + 1)) := by
    apply Nat.pow_le_pow_right (by decide); exact Nat.mul_le_mul_right _ (by omega)
  have hpow6 : 64 * 2 ^ ((c_q - 6) * (w.length + 1)) ≤ 2 ^ (c_q * (w.length + 1)) := by
    have h64 : (64 : Nat) = 2 ^ 6 := rfl
    have hsub6 : 6 + (c_q - 6) * (w.length + 1) ≤ c_q * (w.length + 1) := by
      have : 6 + (c_q - 6) = c_q := by omega
      nlinarith
    rw [h64, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hsub6
  have hpos6 : 1 ≤ 2 ^ ((c_q - 6) * (w.length + 1)) := Nat.one_le_pow _ _ (by decide)
  have hc_run := wc.spec (pairWord w q)
  simp only [fstWord_pairWord, sndWord_pairWord] at hc_run
  by_cases hlt : q.length < (thrF w).length
  · simp only [hlt, ↓reduceIte]
    have hq_lt_w : q.length + 1 ≤ w.length + 1 := by have := hthr_le w; omega
    obtain ⟨rA, hrA⟩ := wA.spec q
    have hrA' : evalOW (2 ^ (wA.coeff * (w.length + 1))) (fun _ => false) [q, pairWord w q] wA.prog =
        some ([A q], rA + (2 ^ (wA.coeff * (w.length + 1)) - 2 ^ (wA.coeff * (q.length + 1))), []) := by
      rw [evalOW_closed1 wA.closed1]
      exact evalOW_fuel_mono (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hq_lt_w)) hrA
    have hsnd : ∃ r, evalOW 2 (fun _ => false) [pairWord w q] (.unary .sndW (.var 0)) = some (q, r, []) := by
      simpa [evalUnaryOp] using run_unary .sndW (run_var (fun _ => false) [pairWord w q] 0)
    have hlet := run_letE hsnd ⟨_, hrA'⟩
    have hite := run_ite (f := .const [false]) hc_run (by simpa [hlt, isTrueHead] using hlet)
    exact run_mono (by omega) hite
  · simp only [hlt, ↓reduceIte]
    have hite := run_ite (t := .letE (.unary .sndW (.var 0)) wA.prog) hc_run
      (by simpa [hlt, isTrueHead] using run_const (fun _ => false) [pairWord w q] [false])
    exact run_mono (by omega) hite

/-- Simulate stage `e`'s oracle-free program `decodeProg (codeFn e)` on `0^{tower e}` for `stageBud e` steps,
returning `[]` on timeout. -/
def simStage (codeFn : Nat → Nat) (e : Nat) : Word :=
  match evalOW (stageBud e) (fun _ => false) [List.replicate (tower e) false] (decodeProg (codeFn e)) with
  | none => []
  | some (wl, _, _) => wl

/-- Length bound on `simStage`: output length is strictly below `tower (e + 1)`. -/
theorem simStage_length_lt_tower_succ (codeFn : Nat → Nat) (e : Nat) :
    (simStage codeFn e).length < tower (e + 1) := by
  dsimp only [simStage]
  cases h : evalOW (stageBud e) (fun _ => false) [List.replicate (tower e) false] (decodeProg (codeFn e)) with
  | none => have := tower_ge_16 (e + 1); simp; omega
  | some res =>
      rcases res with ⟨wl, r, q⟩
      have hr := evalOW_fuel_le h
      obtain ⟨_, hlen, _⟩ := evalOW_bounds h
      simp only [envMax_singleton, List.length_replicate] at hlen
      have hgt := tower_succ_gt e
      simp only
      omega

/-- `ExpFn` closure for `simStage` whenever `codeFn (stageOfLen w.length)` is `PolyFn`-extractable. -/
theorem expFn_simStage {codeFn : Nat → Nat} {codeW : Word → Word}
    (hcode : PolyFn codeW) (hcode_eq : ∀ w, 16 ≤ w.length → bitsToNat (codeW w) = codeFn (stageOfLen w.length)) :
    ExpFn (fun w => if 16 ≤ w.length then simStage codeFn (stageOfLen w.length) else []) := by
  have hsim := expFn_simProg (expFn_of_polyFn hcode) (expFn_of_polyFn polyFn_stageAnchor) expFn_stageBudget
  have hge16 : ExpFn (fun w : Word => [decide (16 ≤ w.length)]) :=
    expFn_of_polyFn (polyFn_of_eq (polyFn_comp polyFn_lenLe (polyFn_pair (polyFn_const (List.replicate 16 false))
      polyFn_id)) fun w => by simp)
  exact expFn_of_eq (expFn_ite hge16 (expFn_tailW hsim) (expFn_const [])) fun w => by
    by_cases hw : 16 ≤ w.length
    · simp only [hw, decide_true, isTrueHead, ↓reduceIte, List.length_replicate, simStage, hcode_eq w hw]
      cases evalOW (stageBud (stageOfLen w.length)) (fun _ => false)
          [List.replicate (tower (stageOfLen w.length)) false] (decodeProg (codeFn (stageOfLen w.length))) with
      | none => rfl
      | some res => rcases res with ⟨wl, r, q⟩; rfl
    · simp [hw, isTrueHead]

/-- Elementary pigeonhole principle on lists: if `xs` has no duplicates and every element lies in `ys`,
then `xs.length ≤ ys.length`. -/
theorem list_nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ a ∈ xs, a ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, ys, hnd, hsub => by
      have ha_not : a ∉ xs := (List.nodup_cons.mp hnd).1
      have hxs_nd : xs.Nodup := (List.nodup_cons.mp hnd).2
      have ha_in : a ∈ ys := hsub a List.mem_cons_self
      have hsub' : ∀ b ∈ xs, b ∈ ys.erase a := fun b hb =>
        (List.mem_erase_of_ne (fun hba => ha_not (by rw [← hba]; exact hb))).mpr (hsub b (List.mem_cons_of_mem _ hb))
      have ih := list_nodup_subset_length_le xs (ys.erase a) hxs_nd hsub'
      have her := List.length_erase_of_mem ha_in
      have hpos : 0 < ys.length := List.length_pos_of_mem ha_in
      simp only [List.length_cons]; omega

/-- Unified helper: find the least `i < m` such that `oneHotTag m i ++ payload ∉ qs` (default `0`). -/
def findFreeCopyIdx (m : Nat) (payload : Word) (qs : List Word) : Nat :=
  ((List.range m).find? (fun i => decide (oneHotTag m i ++ payload ∉ qs))).getD 0

/-- Pigeonhole witness: whenever `qs.length < m`, `findFreeCopyIdx m payload qs < m` and the
chosen tagged copy avoids `qs`. -/
theorem findFreeCopyIdx_spec {m : Nat} {payload : Word} {qs : List Word} (h : qs.length < m) :
    findFreeCopyIdx m payload qs < m ∧ oneHotTag m (findFreeCopyIdx m payload qs) ++ payload ∉ qs := by
  have hex : ∃ i ∈ List.range m, decide (oneHotTag m i ++ payload ∉ qs) = true := by
    by_contra hno
    push Not at hno
    have hsub : ∀ w ∈ (List.range m).map (fun i => oneHotTag m i ++ payload), w ∈ qs := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
      have hni := hno i hi
      simpa using hni
    have hnd : ((List.range m).map (fun i => oneHotTag m i ++ payload)).Nodup := by
      have hinj : Function.Injective (fun i => oneHotTag m i ++ payload) :=
        fun _ _ heq => oneHotTag_inj (List.append_cancel_right heq)
      have hmap : ∀ l : List Nat, l.Nodup → (l.map (fun i => oneHotTag m i ++ payload)).Nodup := by
        intro l; induction l with
        | nil => intro _; exact List.nodup_nil
        | cons a as ih =>
            intro h; simp only [List.map_cons]; rw [List.nodup_cons] at h ⊢
            refine ⟨fun hm => ?_, ih h.2⟩
            rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
            exact h.1 (hinj heq ▸ hb)
      exact hmap (List.range m) List.nodup_range
    have hle := list_nodup_subset_length_le _ qs hnd hsub
    simp only [List.length_map, List.length_range] at hle
    omega
  cases hf : (List.range m).find? (fun i => decide (oneHotTag m i ++ payload ∉ qs)) with
  | none =>
      rcases hex with ⟨i, hi, hp⟩
      exact absurd ((List.find?_eq_none.mp hf) i hi) (by simp [hp])
  | some i =>
      have hi_mem := List.mem_of_find?_eq_some hf
      have hi_p := List.find?_some hf
      simp only [findFreeCopyIdx, hf, Option.getD_some]
      exact ⟨List.mem_range.mp hi_mem, by simpa using hi_p⟩

/-- `ExpFn` closure for `findFreeCopyIdx` given a `PolyFn` zero-filled width `mF`, a `PolyFn`
payload `payF`, and an `ExpFn` encoded query list `wlQ`. Returns
`List.replicate (findFreeCopyIdx (mF w).length (payF w) (decodeWordList (wlQ w))) false`. -/
theorem expFn_findFreeCopyIdx {mF payF wlQ : Word → Word}
    (hm : PolyFn mF) (hpay : PolyFn payF) (hwl : ExpFn wlQ)
    (hm_zero : ∀ w, mF w = List.replicate (mF w).length false) :
    ExpFn (fun w => List.replicate (findFreeCopyIdx (mF w).length (payF w) (decodeWordList (wlQ w))) false) := by
  let stepFn : Word → Word → Bool → Word := fun w acc _ =>
    let wl := fstWord acc
    let rem := fstWord (sndWord acc)
    let st := sndWord (sndWord acc)
    let curI := fstWord st
    let found := fstWord (sndWord st)
    let best := sndWord (sndWord st)
    if rem.isEmpty then acc
    else
      let cand := curI ++ (true :: rem.tail) ++ payF w
      let nextBest := if isTrueHead found then best else if cand ∈ decodeWordList wl then best else curI
      let nextFound := if isTrueHead found then [true] else if cand ∈ decodeWordList wl then [false] else [true]
      pairWord wl (pairWord rem.tail (pairWord (false :: curI) (pairWord nextFound nextBest)))
  have hstep : PolyFn (fun z => stepFn (fstWord z) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))) := by
    let wE := polyFn_fst polyFn_id
    let accE := polyFn_fst (polyFn_snd polyFn_id)
    let wlE := polyFn_fst accE
    let remE := polyFn_fst (polyFn_snd accE)
    let stE := polyFn_snd (polyFn_snd accE)
    let curIE := polyFn_fst stE
    let fE := polyFn_fst (polyFn_snd stE)
    let bE := polyFn_snd (polyFn_snd stE)
    let candE := polyFn_append (polyFn_append curIE (polyFn_consBit true (polyFn_tailW remE)))
      (polyFn_comp hpay wE)
    let memE := polyFn_comp polyFn_wordList_mem (polyFn_pair candE wlE)
    let nxtBE := polyFn_ite fE bE (polyFn_ite memE bE curIE)
    let nxtFE := polyFn_ite fE (polyFn_const [true]) (polyFn_ite memE (polyFn_const [false]) (polyFn_const [true]))
    exact polyFn_of_eq
      (polyFn_ite (polyFn_isNil remE) accE
        (polyFn_pair wlE (polyFn_pair (polyFn_tailW remE)
          (polyFn_pair (polyFn_consBit false curIE) (polyFn_pair nxtFE nxtBE)))))
      fun z => by
        have hith : ∀ b : Bool, isTrueHead [b] = b := by intro b; cases b <;> rfl
        dsimp only [stepFn]
        simp only [fstWord_pairWord, sndWord_pairWord, hith]
        cases (fstWord (sndWord (fstWord (sndWord z)))).isEmpty with
        | true => simp
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases isTrueHead (fstWord (sndWord (sndWord (sndWord (fstWord (sndWord z)))))) with
            | true => simp
            | false =>
                by_cases hmem : (fstWord (sndWord (sndWord (fstWord (sndWord z)))) ++
                    true :: (fstWord (sndWord (fstWord (sndWord z)))).tail ++ payF (fstWord z)) ∈
                    decodeWordList (fstWord (fstWord (sndWord z)))
                · simp only [hmem, decide_true, ↓reduceIte]
                · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨Cw, hCw⟩ := expFn_length_bound hwl
  obtain ⟨cm, dm, hm_len⟩ := polyFn_length_bound hm
  let Inv : Word → Word → Prop := fun w acc =>
    ∃ (i best : Nat) (f : Bool),
      acc = pairWord (wlQ w) (pairWord (List.replicate ((mF w).length - i) false)
        (pairWord (List.replicate i false) (pairWord [f] (List.replicate best false)))) ∧
      i ≤ (mF w).length ∧ best ≤ (mF w).length
  let c_s := max Cw (cm + dm + 6) + 8
  have hloop := expFn_boundedLoop_polyStep (stepFn := stepFn) (expFn_of_polyFn hm)
    (expFn_pair hwl (expFn_pair (expFn_of_polyFn hm) (expFn_const (pairWord [] (pairWord [false] [])))))
    hstep Inv c_s
    (fun w acc h => by
      rcases h with ⟨i, best, f, rfl, hi, hb⟩
      have hwl_le := hCw w
      have hml := hm_len w
      have hpos : 1 ≤ 2 ^ ((c_s - 8) * (w.length + 1)) := Nat.one_le_pow _ _ (by decide)
      have h1 : 2 ^ (Cw * (w.length + 1)) ≤ 2 ^ ((c_s - 8) * (w.length + 1)) := by
        apply Nat.pow_le_pow_right (by decide); exact Nat.mul_le_mul_right _ (by omega)
      have h2 : (mF w).length ≤ 2 ^ ((c_s - 8) * (w.length + 1)) := by
        have hcm : cm ≤ 2 ^ (cm * (w.length + 1)) := by
          have := Nat.lt_two_pow_self (n := cm)
          exact Nat.le_trans (by omega) (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right cm (by omega)))
        have hdm : (w.length + 1) ^ dm ≤ 2 ^ (dm * (w.length + 1)) := by
          have h0 : w.length + 1 ≤ 2 ^ (w.length + 1) := by have := Nat.lt_two_pow_self (n := w.length + 1); omega
          calc (w.length + 1) ^ dm ≤ (2 ^ (w.length + 1)) ^ dm := Nat.pow_le_pow_left h0 _
            _ = 2 ^ ((w.length + 1) * dm) := (Nat.pow_mul _ _ _).symm
            _ = 2 ^ (dm * (w.length + 1)) := by congr 1; ring
        have hmul : cm * (w.length + 1) ^ dm ≤ 2 ^ ((cm + dm) * (w.length + 1)) := by
          calc cm * (w.length + 1) ^ dm
              ≤ 2 ^ (cm * (w.length + 1)) * 2 ^ (dm * (w.length + 1)) := Nat.mul_le_mul hcm hdm
            _ = 2 ^ (cm * (w.length + 1) + dm * (w.length + 1)) := (Nat.pow_add _ _ _).symm
            _ = 2 ^ ((cm + dm) * (w.length + 1)) := by congr 1; ring
        exact Nat.le_trans hml (Nat.le_trans hmul (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_right _ (by omega))))
      have hpow8 : 256 * 2 ^ ((c_s - 8) * (w.length + 1)) ≤ 2 ^ (c_s * (w.length + 1)) := by
        have h256 : (256 : Nat) = 2 ^ 8 := rfl
        have hsub8 : 8 + (c_s - 8) * (w.length + 1) ≤ c_s * (w.length + 1) := by
          have hcs8 : 8 ≤ c_s := by omega
          have hadd : 8 + (c_s - 8) = c_s := by omega
          nlinarith
        rw [h256, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hsub8
      simp only [pairWord_length, List.length_replicate, List.length_singleton]; omega)
    (fun w => ⟨0, 0, false, by rw [Nat.sub_zero, ← hm_zero w]; rfl, Nat.zero_le _, Nat.zero_le _⟩)
    (fun w acc _ h => by
      rcases h with ⟨i, best, f, rfl, hi, hb⟩
      dsimp only [stepFn]; simp only [fstWord_pairWord, sndWord_pairWord]
      by_cases hdone : (mF w).length - i = 0
      · simp only [hdone, List.replicate_zero, List.isEmpty_nil, ↓reduceIte]
        exact ⟨i, best, f, by rw [hdone]; rfl, hi, hb⟩
      · have hilt : i < (mF w).length := by omega
        have hsub : (mF w).length - i = ((mF w).length - (i + 1)) + 1 := by omega
        rw [hsub, List.replicate_succ]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        by_cases hf : f = true
        · subst hf
          refine ⟨i + 1, best, true, ?_, by omega, hb⟩
          simp only [isTrueHead, ↓reduceIte, List.replicate_succ]
        · have hf0 : f = false := Bool.eq_false_iff.mpr hf
          subst hf0
          by_cases hmem : (List.replicate i false ++ true :: List.replicate ((mF w).length - (i + 1)) false ++
              payF w) ∈ decodeWordList (wlQ w)
          · refine ⟨i + 1, best, false, ?_, by omega, hb⟩
            simp only [isTrueHead, Bool.false_eq_true, ↓reduceIte, hmem, List.replicate_succ]
          · refine ⟨i + 1, i, true, ?_, by omega, by omega⟩
            simp only [isTrueHead, Bool.false_eq_true, ↓reduceIte, hmem, List.replicate_succ])
  have hfold : ∀ (remLen : Nat) (loopW : Word) (w : Word) (i best : Nat) (f : Bool),
      loopW.length = remLen → i + remLen = (mF w).length →
      sndWord (sndWord (sndWord (sndWord (loopW.foldl (stepFn w)
        (pairWord (wlQ w) (pairWord (List.replicate remLen false)
          (pairWord (List.replicate i false) (pairWord [f] (List.replicate best false))))))))) =
      List.replicate
        (if f then best else ((List.range remLen).map (· + i)).find?
          (fun j => decide (oneHotTag (mF w).length j ++ payF w ∉ decodeWordList (wlQ w))) |>.getD best) false := by
    intro remLen; induction remLen with
    | zero =>
        intro l w i best f hl _
        cases l with | cons _ _ => simp at hl | nil =>
        cases f <;> simp
    | succ r ih =>
        intro l w i best f hl hsum
        cases l with | nil => simp at hl | cons c cs =>
        have hsub : (mF w).length - 1 - i = r := by omega
        have hcand : List.replicate i false ++ true :: List.replicate r false ++ payF w =
            oneHotTag (mF w).length i ++ payF w := by
          simp [oneHotTag, hsub, List.append_assoc]
        have hs : stepFn w (pairWord (wlQ w) (pairWord (false :: List.replicate r false)
            (pairWord (List.replicate i false) (pairWord [f] (List.replicate best false))))) c =
            pairWord (wlQ w) (pairWord (List.replicate r false)
              (pairWord (List.replicate (i + 1) false)
                (pairWord [if f then true
                    else if oneHotTag (mF w).length i ++ payF w ∈ decodeWordList (wlQ w) then false else true]
                  (List.replicate (if f then best
                    else if oneHotTag (mF w).length i ++ payF w ∈ decodeWordList (wlQ w) then best else i)
                    false)))) := by
          dsimp only [stepFn]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.tail_cons, hcand]
          cases f with
          | true => simp [isTrueHead, List.replicate_succ]
          | false =>
              by_cases hmem : oneHotTag (mF w).length i ++ payF w ∈ decodeWordList (wlQ w) <;>
                simp [isTrueHead, hmem, List.replicate_succ]
        rw [List.foldl_cons, List.replicate_succ, hs, ih cs w (i + 1) _ _ (by simp at hl; omega) (by omega)]
        congr 1
        have hrange : (List.range (r + 1)).map (· + i) = i :: (List.range r).map (· + (i + 1)) := by
          rw [List.range_succ_eq_map, List.map_cons, Nat.zero_add, List.map_map]
          congr 1; apply List.map_congr_left; intro a _; simp [Function.comp]; omega
        rw [hrange, List.find?_cons]
        cases f with
        | true => simp
        | false =>
            by_cases hmem : oneHotTag (mF w).length i ++ payF w ∈ decodeWordList (wlQ w) <;>
              simp [hmem]
  exact expFn_of_eq (expFn_snd (expFn_snd (expFn_snd (expFn_snd hloop)))) fun w => by
    have hf := hfold (mF w).length (mF w) w 0 0 false rfl (by omega)
    rw [← hm_zero w] at hf
    simpa [findFreeCopyIdx] using hf

/-- Fixed-arity padded copy encoding for the `k-tt` vs `(k+1)-tt` and `ctt` vs `dtt` separations:
all `k + 1` copies of `x` share the identical length `x.length + k + 17 ≥ 16`. -/
def copyWord (k i : Nat) (x : Word) : Word :=
  oneHotTag (k + 1) i ++ List.replicate 16 false ++ x

/-- Length of `copyWord k i x` is independent of `i < k + 1`. -/
theorem copyWord_length {k i : Nat} (hi : i < k + 1) (x : Word) :
    (copyWord k i x).length = x.length + k + 17 := by
  simp only [copyWord, List.length_append, oneHotTag_length hi, List.length_replicate]; omega

/-- First `k` queries produced by the stage-`e` query generator `(decodeCode2 e).1`. -/
def sepKTT_Q (k e : Nat) : List Word :=
  (decodeWordList (simStage (fun n => (decodeCode2 n).1) e)).take k

/-- Concrete `(k+1)-dtt`-complete language `sepKTT_A k ∈ InE` defeating every `≤_{k-tt}^p` reduction
from `sepKTT_B k`. -/
def sepKTT_A (k : Nat) (w : Word) : Bool :=
  if w.length < k + 17 then false
  else
    let tag := w.take (k + 1)
    let rest := w.drop (k + 1)
    if isOneHotTag tag && (rest.take 16 == List.replicate 16 false) then
      let i := oneHotIdx tag
      let x := rest.drop 16
      if i == findFreeCopyIdx (k + 1) (List.replicate 16 false ++ x) (sepKTT_Q k (stageOfLen w.length)) then
        universalELang x
      else false
    else false

/-- Evaluation of `sepKTT_A k` on a valid `copyWord k i x` (`i < k + 1`). -/
theorem sepKTT_A_copyWord {k i : Nat} (hi : i < k + 1) (x : Word) :
    sepKTT_A k (copyWord k i x) =
      if i = findFreeCopyIdx (k + 1) (List.replicate 16 false ++ x) (sepKTT_Q k (stageOfLen (x.length + k + 17))) then
        universalELang x
      else false := by
  have hlen := copyWord_length hi x
  have hlt : ¬ (copyWord k i x).length < k + 17 := by omega
  have htag : (copyWord k i x).take (k + 1) = oneHotTag (k + 1) i := by
    simp only [copyWord, List.append_assoc, List.take_left' (oneHotTag_length hi)]
  have hrest : (copyWord k i x).drop (k + 1) = List.replicate 16 false ++ x := by
    simp only [copyWord, List.append_assoc, List.drop_left' (oneHotTag_length hi)]
  have hpad : ((copyWord k i x).drop (k + 1)).take 16 = List.replicate 16 false := by
    rw [hrest, List.take_left' (by simp : (List.replicate 16 false).length = 16)]
  have hx : ((copyWord k i x).drop (k + 1)).drop 16 = x := by
    rw [hrest, List.drop_left' (by simp : (List.replicate 16 false).length = 16)]
  simp only [sepKTT_A, hlen, htag, isOneHotTag_oneHotTag, hpad, beq_self_eq_true, Bool.and_self,
    oneHotIdx_oneHotTag, hx]
  have hlt2 : ¬ x.length + k + 17 < k + 17 := by omega
  simp only [hlt2, ↓reduceIte]
  by_cases heq : i = findFreeCopyIdx (k + 1) (List.replicate 16 false ++ x)
      (sepKTT_Q k (stageOfLen (x.length + k + 17))) <;> simp [heq]

/-- Every query `q ∈ sepKTT_Q k e` of length `≥ tower e` is answered `false` by `sepKTT_A k`. -/
theorem sepKTT_A_false_on_Q (k e : Nat) {q : Word} (hq : q ∈ sepKTT_Q k e) (hge : tower e ≤ q.length) :
    sepKTT_A k q = false := by
  have hmem_wl : q ∈ decodeWordList (simStage (fun n => (decodeCode2 n).1) e) := List.mem_of_mem_take hq
  have hlt_wl : q.length < (simStage (fun n => (decodeCode2 n).1) e).length :=
    decodeWordList_mem_length_lt hmem_wl
  have hlt_next : q.length < tower (e + 1) := Nat.lt_trans hlt_wl (simStage_length_lt_tower_succ _ e)
  have hst : stageOfLen q.length = e := stageOfLen_unique hge hlt_next
  dsimp only [sepKTT_A]
  by_cases hlen : q.length < k + 17
  · simp [hlen]
  · simp only [hlen, ↓reduceIte]
    cases hgood : (isOneHotTag (q.take (k + 1)) &&
        ((q.drop (k + 1)).take 16 == List.replicate 16 false)) with
    | false => rfl
    | true =>
        simp only [↓reduceIte, hst]
        simp only [Bool.and_eq_true, beq_iff_eq] at hgood
        obtain ⟨htag_ok, hpad⟩ := hgood
        obtain ⟨_, htag_eq⟩ := oneHotTag_of_isOneHotTag htag_ok
        have htake_len : (q.take (k + 1)).length = k + 1 := by simp; omega
        rw [htake_len] at htag_eq
        have hq_eq : q = oneHotTag (k + 1) (oneHotIdx (q.take (k + 1))) ++
            (List.replicate 16 false ++ (q.drop (k + 1)).drop 16) := by
          conv_lhs => rw [← List.take_append_drop (k + 1) q, htag_eq]
          congr 1; conv_lhs => rw [← List.take_append_drop 16 (q.drop (k + 1)), hpad]
        have htake_le : (sepKTT_Q k e).length < k + 1 := by
          have h1 := List.length_take_le (i := k) (l := decodeWordList (simStage (fun n => (decodeCode2 n).1) e))
          simp only [sepKTT_Q]; omega
        have hspec := findFreeCopyIdx_spec (m := k + 1)
          (payload := List.replicate 16 false ++ (q.drop (k + 1)).drop 16) (qs := sepKTT_Q k e) htake_le
        have hne : oneHotIdx (q.take (k + 1)) ≠
            findFreeCopyIdx (k + 1) (List.replicate 16 false ++ (q.drop (k + 1)).drop 16) (sepKTT_Q k e) := by
          intro heq; rw [heq] at hq_eq; exact hspec.2 (hq_eq ▸ hq)
        have hbeq : (oneHotIdx (q.take (k + 1)) ==
            findFreeCopyIdx (k + 1) (List.replicate 16 false ++ (q.drop (k + 1)).drop 16) (sepKTT_Q k e)) = false :=
          beq_false_of_ne hne
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]

/-- `sepKTT_A k` belongs to concrete `InE`. -/
theorem sepKTT_A_inE (k : Nat) : InE (sepKTT_A k) := by
  rw [← expFn_iff_inE]
  have hcode1 : PolyFn (fun w : Word => fstWord (natToBits (stageOfLen w.length))) :=
    polyFn_fst polyFn_stageBits
  have hsim := expFn_simStage (codeFn := fun n => (decodeCode2 n).1) hcode1 fun w _ => rfl
  have hwlQ : ExpFn (fun w : Word => encodeWordList (if 16 ≤ w.length then sepKTT_Q k (stageOfLen w.length) else [])) :=
    expFn_of_eq (expFn_poly_comp_exp polyFn_wordList_take
      (expFn_pair hsim (expFn_const (List.replicate k false)))) fun w => by
      by_cases hw : 16 ≤ w.length <;> simp [hw, sepKTT_Q, decodeWordList, decodeWordListAux]
  have htagP : PolyFn (fun w : Word => w.take (k + 1)) :=
    polyFn_of_eq (polyFn_fst (polyFn_comp polyFn_splitAtLen (polyFn_pair polyFn_id
      (polyFn_const (List.replicate (k + 1) false))))) fun w => by simp
  have hrestP : PolyFn (fun w : Word => w.drop (k + 1)) :=
    polyFn_of_eq (polyFn_snd (polyFn_comp polyFn_splitAtLen (polyFn_pair polyFn_id
      (polyFn_const (List.replicate (k + 1) false))))) fun w => by simp
  have hpadP : PolyFn (fun w : Word => (w.drop (k + 1)).take 16) :=
    polyFn_of_eq (polyFn_fst (polyFn_comp polyFn_splitAtLen (polyFn_pair hrestP
      (polyFn_const (List.replicate 16 false))))) fun w => by simp
  have hxP : PolyFn (fun w : Word => (w.drop (k + 1)).drop 16) :=
    polyFn_of_eq (polyFn_snd (polyFn_comp polyFn_splitAtLen (polyFn_pair hrestP
      (polyFn_const (List.replicate 16 false))))) fun w => by simp
  have hpayP : PolyFn (fun w : Word => List.replicate 16 false ++ (w.drop (k + 1)).drop 16) :=
    polyFn_append (polyFn_const (List.replicate 16 false)) hxP
  have hidxE := expFn_findFreeCopyIdx (polyFn_const (List.replicate (k + 1) false)) hpayP hwlQ (fun _ => by simp)
  have hparse := polyFn_comp polyFn_oneHotParse htagP
  have hok1 := expFn_of_polyFn (polyFn_comp polyFn_lenLe
    (polyFn_pair (polyFn_const (List.replicate (k + 17) false)) polyFn_id))
  have hok2 := expFn_of_polyFn (polyFn_fst hparse)
  have hok3 := expFn_of_polyFn (polyFn_eqWord hpadP (polyFn_const (List.replicate 16 false)))
  have hmatch := expFn_eqWord (expFn_of_polyFn (polyFn_snd hparse)) hidxE
  have huE : ExpFn (fun w : Word => [universalELang ((w.drop (k + 1)).drop 16)]) :=
    expFn_comp_linear (expFn_iff_inE.mpr universalELang_inE) hxP 1 0 (fun w => by simp)
  exact expFn_of_eq
    (expFn_ite hok1 (expFn_ite hok2 (expFn_ite hok3 (expFn_ite hmatch huE (expFn_const [false]))
      (expFn_const [false])) (expFn_const [false])) (expFn_const [false])) fun w => by
    have hith : ∀ b : Bool, isTrueHead [b] = b := by intro b; cases b <;> rfl
    simp only [fstWord_pairWord, sndWord_pairWord, hith, List.length_replicate, sepKTT_A]
    by_cases hlen : k + 17 ≤ w.length
    · have hw16 : 16 ≤ w.length := by omega
      have hnl : ¬ w.length < k + 17 := by omega
      simp only [hlen, decide_true, ↓reduceIte, hnl, hw16, decodeWordList_encodeWordList]
      cases ht : isOneHotTag (w.take (k + 1)) with
      | false => simp
      | true =>
          cases hp : ((w.drop (k + 1)).take 16 == List.replicate 16 false) with
          | false => simp
          | true =>
              simp only [Bool.and_self, ↓reduceIte]
              have hrep_eq : (List.replicate (oneHotIdx (w.take (k + 1))) false ==
                  List.replicate (findFreeCopyIdx (k + 1) (List.replicate 16 false ++ (w.drop (k + 1)).drop 16)
                    (sepKTT_Q k (stageOfLen w.length))) false) =
                  (oneHotIdx (w.take (k + 1)) == findFreeCopyIdx (k + 1)
                    (List.replicate 16 false ++ (w.drop (k + 1)).drop 16) (sepKTT_Q k (stageOfLen w.length))) := by
                rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
                constructor
                · intro h; have := congrArg List.length h; simpa using this
                · intro h; rw [h]
              rw [hrep_eq]
              cases (oneHotIdx (w.take (k + 1)) == findFreeCopyIdx (k + 1)
                (List.replicate 16 false ++ (w.drop (k + 1)).drop 16) (sepKTT_Q k (stageOfLen w.length))) <;> simp
    · have hlt : w.length < k + 17 := by omega
      simp [hlen, hlt]

/-- `sepKTT_A k` is `(k+1)-dtt`-complete (and hence `(k+1)-tt`-complete) for `InE`. -/
theorem sepKTT_A_complete (k : Nat) :
    IsComplete InE (RedKDTT (k + 1)) (sepKTT_A k) ∧ IsComplete InE (RedKTT (k + 1)) (sepKTT_A k) := by
  have hred : RedKDTT (k + 1) universalELang (sepKTT_A k) := by
    let qsAux : Nat → Word → List Word := fun m x => (List.range m).reverse.map (fun i => copyWord k i x)
    have hqs_poly : ∀ m : Nat, PolyFn (fun x : Word => encodeWordList (qsAux m x)) := by
      intro m; induction m with
      | zero => exact polyFn_const []
      | succ m ih =>
          have hhead : PolyFn (fun x : Word => copyWord k m x) :=
            polyFn_append (polyFn_const (oneHotTag (k + 1) m ++ List.replicate 16 false)) polyFn_id
          exact polyFn_of_eq (polyFn_pair hhead ih) fun x => by
            simp [qsAux, List.range_succ, copyWord]
    refine ⟨qsAux (k + 1), hqs_poly (k + 1), fun x => by simp [qsAux], fun x => ?_⟩
    set iStar := findFreeCopyIdx (k + 1) (List.replicate 16 false ++ x)
      (sepKTT_Q k (stageOfLen (x.length + k + 17)))
    have hsp := findFreeCopyIdx_spec (m := k + 1) (payload := List.replicate 16 false ++ x)
      (qs := sepKTT_Q k (stageOfLen (x.length + k + 17)))
      (by simp only [sepKTT_Q]
          have := List.length_take_le (i := k) (l := decodeWordList (simStage (fun n => (decodeCode2 n).1)
            (stageOfLen (x.length + k + 17))))
          omega)
    rw [Bool.eq_iff_iff]
    simp only [qsAux, List.any_eq_true, List.mem_map, List.mem_reverse, List.mem_range, id_eq]
    constructor
    · intro hu
      refine ⟨sepKTT_A k (copyWord k iStar x), ⟨copyWord k iStar x, ⟨iStar, hsp.1, rfl⟩, rfl⟩, ?_⟩
      rw [sepKTT_A_copyWord hsp.1 x]; simp [hu]
    · rintro ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, hA⟩
      rw [sepKTT_A_copyWord hi x] at hA
      split_ifs at hA with heq
      exact hA
  have hdtt : IsComplete InE (RedKDTT (k + 1)) (sepKTT_A k) :=
    ⟨sepKTT_A_inE k, fun B hB => redM_comp_redKDTT (universalELang_m_complete.2 B hB) hred⟩
  exact ⟨hdtt, ⟨sepKTT_A_inE k, fun B hB => redKDTT_imp_redKTT (hdtt.2 B hB)⟩⟩

/-- Diagonal test language `sepKTT_B k ∈ InE` witnessing `¬ RedKTT k (sepKTT_B k) (sepKTT_A k)`. -/
def sepKTT_B (k : Nat) (w : Word) : Bool :=
  if 16 ≤ w.length ∧ w == List.replicate (tower (stageOfLen w.length)) false then
    let e := stageOfLen w.length
    let ans := (sepKTT_Q k e).map (fun q => if q.length < tower e then sepKTT_A k q else false)
    match evalOW (stageBud e) (fun _ => false) [pairWord w ans] (decodeProg (decodeCode2 e).2) with
    | none => true
    | some (v, _, _) => !(isTrueHead v)
  else false

/-- Guarded stage anchor returning `0^{tower (stageOfLen w.length)}` for `|w| ≥ 16` and `[]` otherwise,
so its length never exceeds `w.length`. -/
theorem polyFn_stageAnchorGuarded :
    PolyFn (fun w : Word => if 16 ≤ w.length then List.replicate (tower (stageOfLen w.length)) false else []) := by
  have hge16 : PolyFn (fun w : Word => [decide (16 ≤ w.length)]) :=
    polyFn_of_eq (polyFn_comp polyFn_lenLe (polyFn_pair (polyFn_const (List.replicate 16 false)) polyFn_id))
      fun w => by simp
  exact polyFn_of_eq (polyFn_ite hge16 polyFn_stageAnchor (polyFn_const [])) fun w => by
    by_cases hw : 16 ≤ w.length <;> simp [hw, isTrueHead]

/-- `sepKTT_B k` belongs to concrete `InE`. -/
theorem sepKTT_B_inE (k : Nat) : InE (sepKTT_B k) := by
  rw [← expFn_iff_inE]
  have hcode1 : PolyFn (fun w : Word => fstWord (natToBits (stageOfLen w.length))) := polyFn_fst polyFn_stageBits
  have hcode2 : PolyFn (fun w : Word => fstWord (sndWord (natToBits (stageOfLen w.length)))) :=
    polyFn_fst (polyFn_snd polyFn_stageBits)
  have hsimQ := expFn_simStage (codeFn := fun n => (decodeCode2 n).1) hcode1 fun w _ => rfl
  have hwlQ : ExpFn (fun w : Word => encodeWordList (if 16 ≤ w.length then sepKTT_Q k (stageOfLen w.length) else [])) :=
    expFn_of_eq (expFn_poly_comp_exp polyFn_wordList_take
      (expFn_pair hsimQ (expFn_const (List.replicate k false)))) fun w => by
      by_cases hw : 16 ≤ w.length <;> simp [hw, sepKTT_Q, decodeWordList, decodeWordListAux]
  have hans := expFn_evalShortQueries (sepKTT_A_inE k) hwlQ polyFn_stageAnchorGuarded fun w => by
    by_cases hw : 16 ≤ w.length
    · simpa [hw] using (stageOfLen_spec hw).1
    · simp [hw]
  have hsimEv := expFn_simProg (expFn_of_polyFn hcode2) (expFn_pair expFn_id hans) expFn_stageBudget
  have hbitE := expFn_ite (expFn_isNil hsimEv) (expFn_const [true])
    (expFn_ite (expFn_tailW hsimEv) (expFn_const [false]) (expFn_const [true]))
  have hge16 : ExpFn (fun w : Word => [decide (16 ≤ w.length)]) :=
    expFn_of_polyFn (polyFn_of_eq (polyFn_comp polyFn_lenLe (polyFn_pair (polyFn_const (List.replicate 16 false))
      polyFn_id)) fun w => by simp)
  have heqAnc := expFn_eqWord expFn_id (expFn_of_polyFn polyFn_stageAnchor)
  exact expFn_of_eq (expFn_ite hge16 (expFn_ite heqAnc hbitE (expFn_const [false])) (expFn_const [false])) fun w => by
    have hith : ∀ b : Bool, isTrueHead [b] = b := by intro b; cases b <;> rfl
    simp only [hith, sepKTT_B]
    by_cases hw : 16 ≤ w.length
    · simp only [hw, decide_true, ↓reduceIte, true_and, List.length_replicate, decodeWordList_encodeWordList]
      by_cases hanc : (w == List.replicate (tower (stageOfLen w.length)) false) = true
      · simp only [hanc, ↓reduceIte, decodeCode2]
        cases evalOW (stageBud (stageOfLen w.length)) (fun _ => false)
          [pairWord w ((sepKTT_Q k (stageOfLen w.length)).map
            (fun q => if q.length < tower (stageOfLen w.length) then sepKTT_A k q else false))]
          (decodeProg (bitsToNat (fstWord (sndWord (natToBits (stageOfLen w.length)))))) with
        | none => rfl
        | some res =>
            rcases res with ⟨v, r, q⟩
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            cases v with | nil => rfl | cons b _ => cases b <;> rfl
      · have hanc' : (w == List.replicate (tower (stageOfLen w.length)) false) = false := Bool.eq_false_iff.mpr hanc
        simp [hanc']
    · simp [hw]

/-- No `≤_{k-tt}^p` reduction reduces `sepKTT_B k` to `sepKTT_A k`. -/
theorem sepKTT_B_not_redKTT (k : Nat) : ¬ RedKTT k (sepKTT_B k) (sepKTT_A k) := by
  rintro ⟨qs, ev, ⟨wq⟩, ⟨wev⟩, hqlen, hspec⟩
  let cTot := (wev.coeff + 1) * (wq.coeff + 5) ^ wev.deg + wq.coeff + 1
  let dTot := max wq.deg (max wq.deg 1 * wev.deg)
  obtain ⟨E₀, hE₀⟩ := exists_stage_dominating_poly cTot dTot
  obtain ⟨e, he_ge, hcode⟩ := exists_stage_code2 (encodeProg wq.prog) (encodeProg wev.prog) E₀
  have hcode1 : (decodeCode2 e).1 = encodeProg wq.prog := by rw [hcode]
  have hcode2 : (decodeCode2 e).2 = encodeProg wev.prog := by rw [hcode]
  let z := List.replicate (tower e) false
  have hz_len : z.length = tower e := List.length_replicate
  have h16 := tower_ge_16 e
  have hbud_all := hE₀ e he_ge
  have hbud_q : wq.coeff * (z.length + 1) ^ wq.deg ≤ stageBud e := by
    rw [hz_len]
    have hpow : (tower e + 1) ^ wq.deg ≤ (tower e + 1) ^ dTot :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hmul : wq.coeff * (tower e + 1) ^ wq.deg ≤ cTot * (tower e + 1) ^ dTot :=
      Nat.mul_le_mul (by dsimp only [cTot]; omega) hpow
    exact Nat.le_trans hmul hbud_all
  obtain ⟨rq, hrq⟩ := wq.spec z
  have hq_mono := evalOW_fuel_mono hbud_q hrq
  have hsim_eq : simStage (fun n => (decodeCode2 n).1) e = encodeWordList (qs z) := by
    simp [simStage, hcode1, decodeProg_encodeProg, z, hq_mono]
  have hQ_eq : sepKTT_Q k e = qs z := by
    simp only [sepKTT_Q, hsim_eq, decodeWordList_encodeWordList]
    exact List.take_of_length_le (hqlen z)
  have hans_eq : (sepKTT_Q k e).map (fun q => if q.length < tower e then sepKTT_A k q else false) =
      (qs z).map (sepKTT_A k) := by
    rw [hQ_eq]
    apply List.map_congr_left
    intro q hq
    by_cases hlt : q.length < tower e
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hge : tower e ≤ q.length := Nat.le_of_not_lt hlt
      exact (sepKTT_A_false_on_Q k e (hQ_eq.symm ▸ hq) hge).symm
  have hrq_le := evalOW_fuel_le hrq
  obtain ⟨_, hwl_len, _⟩ := evalOW_bounds hrq
  simp only [envMax_singleton, hz_len] at hwl_len
  have harg_len : (pairWord z ((qs z).map (sepKTT_A k))).length + 1 ≤
      (wq.coeff + 5) * (tower e + 1) ^ max wq.deg 1 := by
    have hq_le_wl : (qs z).length ≤ (encodeWordList (qs z)).length := list_length_le_encodeWordList (qs z)
    have ht_pow : tower e + 1 ≤ (tower e + 1) ^ max wq.deg 1 := by
      have := Nat.le_max_right wq.deg 1
      calc tower e + 1 = (tower e + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (tower e + 1) ^ max wq.deg 1 := Nat.pow_le_pow_right (by omega) this
    have hq_pow : (tower e + 1) ^ wq.deg ≤ (tower e + 1) ^ max wq.deg 1 :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hmul_q : wq.coeff * (tower e + 1) ^ wq.deg ≤ wq.coeff * (tower e + 1) ^ max wq.deg 1 :=
      Nat.mul_le_mul_left _ hq_pow
    have hadd_mul : (wq.coeff + 5) * (tower e + 1) ^ max wq.deg 1 =
        wq.coeff * (tower e + 1) ^ max wq.deg 1 + 5 * (tower e + 1) ^ max wq.deg 1 := Nat.add_mul _ _ _
    simp only [pairWord_length, hz_len, List.length_map]
    omega
  have hbud_ev : wev.coeff * ((pairWord z ((qs z).map (sepKTT_A k))).length + 1) ^ wev.deg ≤ stageBud e := by
    have hpow : ((pairWord z ((qs z).map (sepKTT_A k))).length + 1) ^ wev.deg ≤
        (wq.coeff + 5) ^ wev.deg * (tower e + 1) ^ dTot := by
      calc ((pairWord z ((qs z).map (sepKTT_A k))).length + 1) ^ wev.deg
          ≤ ((wq.coeff + 5) * (tower e + 1) ^ max wq.deg 1) ^ wev.deg := Nat.pow_le_pow_left harg_len _
        _ = (wq.coeff + 5) ^ wev.deg * ((tower e + 1) ^ max wq.deg 1) ^ wev.deg := Nat.mul_pow _ _ _
        _ = (wq.coeff + 5) ^ wev.deg * (tower e + 1) ^ (max wq.deg 1 * wev.deg) := by rw [← Nat.pow_mul]
        _ ≤ (wq.coeff + 5) ^ wev.deg * (tower e + 1) ^ dTot :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
    have hc_le : wev.coeff * (wq.coeff + 5) ^ wev.deg ≤ cTot := by
      have h1 : wev.coeff * (wq.coeff + 5) ^ wev.deg ≤ (wev.coeff + 1) * (wq.coeff + 5) ^ wev.deg :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp only [cTot]; omega
    have hmul : wev.coeff * ((pairWord z ((qs z).map (sepKTT_A k))).length + 1) ^ wev.deg ≤
        cTot * (tower e + 1) ^ dTot := by
      calc wev.coeff * ((pairWord z ((qs z).map (sepKTT_A k))).length + 1) ^ wev.deg
          ≤ wev.coeff * ((wq.coeff + 5) ^ wev.deg * (tower e + 1) ^ dTot) := Nat.mul_le_mul_left _ hpow
        _ = (wev.coeff * (wq.coeff + 5) ^ wev.deg) * (tower e + 1) ^ dTot := by ring
        _ ≤ cTot * (tower e + 1) ^ dTot := Nat.mul_le_mul_right _ hc_le
    exact Nat.le_trans hmul hbud_all
  obtain ⟨rev, hrev⟩ := wev.spec (pairWord z ((qs z).map (sepKTT_A k)))
  simp only [fstWord_pairWord, sndWord_pairWord] at hrev
  have hev_mono := evalOW_fuel_mono hbud_ev hrev
  have hBz : sepKTT_B k z = !(ev z ((qs z).map (sepKTT_A k))) := by
    simp only [sepKTT_B, hz_len, h16, stageOfLen_tower, z, beq_self_eq_true, and_self, ↓reduceIte,
      hans_eq, hcode2, decodeProg_encodeProg, hev_mono]
    cases ev z ((qs z).map (sepKTT_A k)) <;> rfl
  have hcontr := hspec z
  rw [hBz] at hcontr
  cases h : ev z ((qs z).map (sepKTT_A k)) <;> rw [h] at hcontr <;> cases hcontr

/-- **Watanabe (1987) Strict `k-tt` Completeness Hierarchy in `E` (`Comp_{k-tt}(E) ⊊ Comp_{(k+1)-tt}(E)`)**:
For every `k ≥ 1`, there exists `A ∈ InE` that is `(k+1)-dtt`-complete (hence `(k+1)-tt`-complete)
for `InE` yet NOT `k-tt`-complete for `InE`. In particular, for `k = 1`, combined with
`hkr93_oneTT_complete_iff_m_complete_inE`, `Comp_m(E) = Comp_{1-tt}(E) ⊊ Comp_{2-tt}(E)`. -/
theorem watanabe87_kTT_strict_hierarchy (k : Nat) (_hk : 1 ≤ k) :
    ∃ A : Lang, IsComplete InE (RedKDTT (k + 1)) A ∧ IsComplete InE (RedKTT (k + 1)) A ∧
      ¬ IsComplete InE (RedKTT k) A := by
  obtain ⟨hdtt, hktt⟩ := sepKTT_A_complete k
  refine ⟨sepKTT_A k, hdtt, hktt, fun hcomp => ?_⟩
  exact sepKTT_B_not_redKTT k (hcomp.2 (sepKTT_B k) (sepKTT_B_inE k))

end PNP.Watanabe87ECompletenessSeparationCore
