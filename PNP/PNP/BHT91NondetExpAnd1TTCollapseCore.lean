/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BHT91NondetExpModelCore

/-!
# Buhrman, Homer, and Torenvliet (1991): Nondeterministic Exponential Time and `1-tt` Collapse

This module builds the complexity classes `InP`, `InNP`, `InNE`, and `InNEXP`, universal
languages, polynomial-time reducibility lattice, and the `1-tt`-to-many-one completeness
collapse theorem from Harry Buhrman, Steven Homer, and Leen Torenvliet, *"Completeness for
nondeterministic complexity classes"*, *Mathematical Systems Theory* **24**(3):179–200 (1991),
`doi:10.1007/bf02090397`.

## Main Components

1. **Complexity classes `InP`, `InNP`, `InNE`, `InNEXP`, universal languages, and `InP ⊊ InNE`
   (Section 1).**
   Verified `PolyFn` combinators, concrete `InP`, `InNP`, `InNE`, and `InNEXP`, the inclusion
   chain `InP ⊆ InNP ⊆ InNE ⊆ InNEXP`, computable universal languages `univNE ∈ InNE` and
   `univNEXP ∈ InNEXP`, and a computable diagonal separation `diagNE ∈ InNE \ InP`.
2. **Polynomial-time reducibility lattice and completeness (Section 2).**
   All seven reducibilities `PolyManyOneRed` (`≤_m^p`), `PolyOneTTRed` (`≤_{1-tt}^p`),
   `PolyKDisjRed k` (`≤_{k-d}^p`), `PolyDisjRed` (`≤_d^p`), `PolyKBttRed k` (`≤_{k-tt}^p`),
   `PolyTTRed` (`≤_{tt}^p`), and `PolyTuringRed` (`≤_T^p`), with reflexivity, transitivity,
   the full inclusion chain, `IsHardFor`/`IsCompleteFor`, and `≤_m^p`-completeness of `univNE`
   and `univNEXP`.
3. **Flagship Theorem 1 — `1-tt`-completeness collapses to `m`-completeness on `NEXP` and `NE`
   (Section 3).**
   Proves `bht91_nexp_1tt_complete_iff_manyOne_complete` and
   `bht91_ne_1tt_complete_iff_manyOne_complete`: every `≤_{1-tt}^p`-complete language for
   `InNEXP` (respectively `InNE`) is already `≤_m^p`-complete for `InNEXP` (respectively
   `InNE`).

## Scope Notes

- Complexity classes and reducibilities are defined over the concrete `WordProg` model from
  `PNP.BHT91NondetExpModelCore`. Equivalence with multitape Turing machines is not mechanized.
- No custom axioms are used; all proofs rest strictly on Lean's standard logical foundation.
-/

set_option autoImplicit false

namespace PNP.BHT91

/-! ## Section 1: Complexity Classes `InP`, `InNP`, `InNE`, `InNEXP`, Universal Sets, and `InP ⊊ InNE` -/

/-- Verified deterministic polynomial-time word function `f : Word → Word`, bundling an
oracle-free `ClosedAt 1` syntactic program `prog`, explicit polynomial bound `bound`, semantic
function `fn`, and total evaluation proof `sound`. -/
structure PolyFn where
  -- Underlying oracle-free, `ClosedAt 1` syntactic program.
  prog : WordProg
  -- Program makes no oracle queries.
  oracleFree : prog.OracleFree
  -- Program only references its single input `var 0`.
  closed : prog.ClosedAt 1
  -- Explicit polynomial time bound.
  bound : PolyBound
  -- Mathematical function computed by `prog`.
  fn : Word → Word
  -- For every input `x`, `prog` halts within `bound.eval x.length` steps returning `fn x`.
  sound : ∀ x : Word, EvalAt emptyOracle prog [x] (fn x) (bound.eval x.length)

/-- Output length bound of a `PolyFn`: `|(f.fn x)| ≤ f.bound.eval |x| + |x|`. -/
theorem PolyFn.length_le (f : PolyFn) (x : Word) :
    (f.fn x).length ≤ f.bound.eval x.length + x.length := by
  obtain ⟨r, he, hv⟩ := f.sound x
  have hu := evalWP_used_le he
  have hb := evalWP_val_length_le he
  have hme : maxEnvLen [x] = x.length := by simp [maxEnvLen]
  rw [hme] at hb; rw [← hv]; omega

/-- Polynomial upper bound on the output length of a `PolyFn`. -/
def PolyFn.outBound (f : PolyFn) : PolyBound := f.bound.add (PolyBound.linear 1)

/-- `f.outBound` dominates `(f.fn x).length` for every input `x`. -/
theorem PolyFn.length_le_outBound (f : PolyFn) (x : Word) :
    (f.fn x).length ≤ f.outBound.eval x.length := by
  have h1 := f.length_le x
  have h2 := PolyBound.eval_add_le f.bound (PolyBound.linear 1) x.length
  rw [PolyBound.eval_linear] at h2
  change (f.fn x).length ≤ (f.bound.add (PolyBound.linear 1)).eval x.length; omega

/-- Constant `PolyFn` returning a fixed word `w`. -/
def PolyFn.const (w : Word) : PolyFn where
  prog := .const w
  oracleFree := trivial
  closed := trivial
  bound := PolyBound.const (w.length + 1)
  fn := fun _ => w
  sound := fun x => by simpa using evalAt_const emptyOracle w [x]

/-- Identity `PolyFn` returning its input word `x`. -/
def PolyFn.id : PolyFn where
  prog := .var 0
  oracleFree := trivial
  closed := Nat.zero_lt_one
  bound := PolyBound.const 1
  fn := fun x => x
  sound := fun x => by simpa using evalAt_var emptyOracle 0 [x]

/-- Composition `g ∘ f` of two verified polynomial-time word functions. -/
def PolyFn.comp (g f : PolyFn) : PolyFn where
  prog := .letE f.prog g.prog
  oracleFree := ⟨f.oracleFree, g.oracleFree⟩
  closed := ⟨f.closed, by
    have hcl : ∀ d₁ d₂ p, d₁ ≤ d₂ → WordProg.ClosedAt d₁ p → WordProg.ClosedAt d₂ p := by
      intro d₁ d₂ p; induction p generalizing d₁ d₂ with
      | var _ => intro h h1; exact lt_of_lt_of_le h1 h
      | const _ => intro _ _; trivial
      | unary _ _ ih => intro h h1; exact ih d₁ d₂ h h1
      | binary _ _ _ ih1 ih2 => intro h h1; exact ⟨ih1 d₁ d₂ h h1.1, ih2 d₁ d₂ h h1.2⟩
      | ite _ _ _ ihc iht ihf =>
          intro h h1; exact ⟨ihc d₁ d₂ h h1.1, iht d₁ d₂ h h1.2.1, ihf d₁ d₂ h h1.2.2⟩
      | letE _ _ ihv ihb => intro h h1; exact ⟨ihv d₁ d₂ h h1.1, ihb (d₁ + 1) (d₂ + 1) (by omega) h1.2⟩
      | loopNat _ _ _ ihc ihi ihs =>
          intro h h1; exact ⟨ihc d₁ d₂ h h1.1, ihi d₁ d₂ h h1.2.1, ihs (d₁ + 2) (d₂ + 2) (by omega) h1.2.2⟩
      | oracleQuery _ ihq => intro h h1; exact ihq d₁ d₂ h h1
      | simProg _ _ _ ihc iha ihb =>
          intro h h1; exact ⟨ihc d₁ d₂ h h1.1, iha d₁ d₂ h h1.2.1, ihb d₁ d₂ h h1.2.2⟩
    exact hcl 1 2 g.prog (by decide) g.closed⟩
  bound := (f.bound.add (g.bound.comp f.outBound)).add (PolyBound.const 1)
  fn := fun x => g.fn (f.fn x)
  sound := fun x => by
    have hf := f.sound x
    have hg0 := g.sound (f.fn x)
    have hg : EvalAt emptyOracle g.prog [f.fn x, x] (g.fn (f.fn x))
        (g.bound.eval (f.fn x).length) := by
      rcases hg0 with ⟨r, hr, hv⟩
      refine ⟨r, ?_, hv⟩
      have h1 := evalWP_closedAt (g.bound.eval (f.fn x).length) emptyOracle g.prog [f.fn x] [x] g.closed
      rw [show [f.fn x, x] = [f.fn x] ++ [x] from rfl, h1]; exact hr
    have hcomp := evalAt_letE hf hg
    apply hcomp.mono
    have hle1 := PolyBound.eval_mono g.bound (f.length_le_outBound x)
    have hle2 := PolyBound.eval_comp_le g.bound f.outBound x.length
    have hadd1 := PolyBound.eval_add_le f.bound (g.bound.comp f.outBound) x.length
    have hadd2 := PolyBound.eval_add_le (f.bound.add (g.bound.comp f.outBound)) (PolyBound.const 1) x.length
    rw [PolyBound.eval_const] at hadd2; omega

/-- Apply a unary primitive to a `PolyFn` when its cost is bounded by a `PolyBound`. -/
def PolyFn.unary (op : UnaryOp) (f : PolyFn) (costB : PolyBound)
    (hcost : ∀ x, unaryOpCost op (f.fn x) ≤ costB.eval x.length) : PolyFn where
  prog := .unary op f.prog
  oracleFree := f.oracleFree
  closed := f.closed
  bound := (f.bound.add costB).add (PolyBound.const 1)
  fn := fun x => evalUnaryOp op (f.fn x)
  sound := fun x => by
    have h := evalAt_unary (op := op) (f.sound x); apply h.mono
    have hc := hcost x
    have h1 := PolyBound.eval_add_le f.bound costB x.length
    have h2 := PolyBound.eval_add_le (f.bound.add costB) (PolyBound.const 1) x.length
    rw [PolyBound.eval_const] at h2; omega

/-- Apply a binary primitive to two `PolyFn`s when its cost is bounded by a `PolyBound`. -/
def PolyFn.binary (op : BinOp) (f₁ f₂ : PolyFn) (costB : PolyBound)
    (hcost : ∀ x, binOpCost op (f₁.fn x) (f₂.fn x) ≤ costB.eval x.length) : PolyFn where
  prog := .binary op f₁.prog f₂.prog
  oracleFree := ⟨f₁.oracleFree, f₂.oracleFree⟩
  closed := ⟨f₁.closed, f₂.closed⟩
  bound := ((f₁.bound.add f₂.bound).add costB).add (PolyBound.const 1)
  fn := fun x => evalBinOp op (f₁.fn x) (f₂.fn x)
  sound := fun x => by
    have h := evalAt_binary (op := op) (f₁.sound x) (f₂.sound x); apply h.mono
    have hc := hcost x
    have h1 := PolyBound.eval_add_le f₁.bound f₂.bound x.length
    have h2 := PolyBound.eval_add_le (f₁.bound.add f₂.bound) costB x.length
    have h3 := PolyBound.eval_add_le ((f₁.bound.add f₂.bound).add costB) (PolyBound.const 1) x.length
    rw [PolyBound.eval_const] at h3; omega

/-- Pair two `PolyFn`s into `fun x => pairWord (f₁.fn x) (f₂.fn x)`. -/
def PolyFn.pair (f₁ f₂ : PolyFn) : PolyFn :=
  PolyFn.binary .pairW f₁ f₂
    (((PolyBound.const 2).mul f₁.outBound).add (f₂.outBound.add (PolyBound.const 1))) (fun x => by
      have h1 := f₁.length_le_outBound x; have h2 := f₂.length_le_outBound x
      have hm := PolyBound.eval_mul (PolyBound.const 2) f₁.outBound x.length
      have ha1 := PolyBound.eval_add_le f₂.outBound (PolyBound.const 1) x.length
      have ha2 := PolyBound.eval_add_le ((PolyBound.const 2).mul f₁.outBound)
        (f₂.outBound.add (PolyBound.const 1)) x.length
      rw [PolyBound.eval_const] at hm ha1; simp only [binOpCost]; omega)

/-- Append two `PolyFn`s into `fun x => f₁.fn x ++ f₂.fn x`. -/
def PolyFn.append (f₁ f₂ : PolyFn) : PolyFn :=
  PolyFn.binary .appendW f₁ f₂
    ((f₁.outBound.add f₂.outBound).add (PolyBound.const 1)) (fun x => by
      have h1 := f₁.length_le_outBound x; have h2 := f₂.length_le_outBound x
      have ha1 := PolyBound.eval_add_le f₁.outBound f₂.outBound x.length
      have ha2 := PolyBound.eval_add_le (f₁.outBound.add f₂.outBound) (PolyBound.const 1) x.length
      rw [PolyBound.eval_const] at ha2; simp only [binOpCost]; omega)

/-- First projection of a `PolyFn`. -/
def PolyFn.fst (f : PolyFn) : PolyFn :=
  PolyFn.unary .fstW f (PolyBound.const 1) (fun _ => by simp [unaryOpCost])

/-- Second projection of a `PolyFn`. -/
def PolyFn.snd (f : PolyFn) : PolyFn :=
  PolyFn.unary .sndW f (PolyBound.const 1) (fun _ => by simp [unaryOpCost])

/-- Equality test `[f₁.fn x == f₂.fn x]` of two `PolyFn`s. -/
def PolyFn.eqW (f₁ f₂ : PolyFn) : PolyFn :=
  PolyFn.binary .eqWord f₁ f₂ (PolyBound.const 1) (fun _ => by simp [binOpCost])

/-- Conditional `if headBool (c.fn x) then t.fn x else f.fn x` of `PolyFn`s. -/
def PolyFn.ite (c t f : PolyFn) : PolyFn where
  prog := .ite c.prog t.prog f.prog
  oracleFree := ⟨c.oracleFree, t.oracleFree, f.oracleFree⟩
  closed := ⟨c.closed, t.closed, f.closed⟩
  bound := (c.bound.add (t.bound.add f.bound)).add (PolyBound.const 1)
  fn := fun x => if headBool (c.fn x) then t.fn x else f.fn x
  sound := fun x => by
    have hc := c.sound x
    have hadd_tf := PolyBound.eval_add_le t.bound f.bound x.length
    have hadd_c := PolyBound.eval_add_le c.bound (t.bound.add f.bound) x.length
    have hadd_1 := PolyBound.eval_add_le (c.bound.add (t.bound.add f.bound)) (PolyBound.const 1) x.length
    rw [PolyBound.eval_const] at hadd_1
    by_cases hb : headBool (c.fn x) = true
    · have ht := (t.sound x).mono (by omega : t.bound.eval x.length ≤ (t.bound.add f.bound).eval x.length)
      simpa [hb] using (evalAt_ite (t := t.prog) (fE := f.prog) hc (by simpa [hb] using ht)).mono (by omega)
    · have hbf : headBool (c.fn x) = false := Bool.eq_false_iff.mpr hb
      have hf := (f.sound x).mono (by omega : f.bound.eval x.length ≤ (t.bound.add f.bound).eval x.length)
      simpa [hbf] using (evalAt_ite (t := t.prog) (fE := f.prog) hc (by simpa [hbf] using hf)).mono (by omega)

/-- Multiply two binary-encoded natural `PolyFn`s. -/
def PolyFn.mulNat (f₁ f₂ : PolyFn) : PolyFn :=
  PolyFn.binary .mulNat f₁ f₂
    ((f₁.outBound.add (PolyBound.const 1)).mul (f₂.outBound.add (PolyBound.const 1))) (fun x => by
      have h1 := f₁.length_le_outBound x; have h2 := f₂.length_le_outBound x
      have ha1 := PolyBound.eval_add_le f₁.outBound (PolyBound.const 1) x.length
      have ha2 := PolyBound.eval_add_le f₂.outBound (PolyBound.const 1) x.length
      have hm := PolyBound.eval_mul (f₁.outBound.add (PolyBound.const 1))
        (f₂.outBound.add (PolyBound.const 1)) x.length
      rw [PolyBound.eval_const] at ha1 ha2; simp only [binOpCost]; rw [hm]
      exact Nat.mul_le_mul (by omega) (by omega))

/-- `PolyFn` computing `natToBits (x.length + 1)`. -/
def PolyFn.lenPlusOne : PolyFn :=
  let lenF : PolyFn := PolyFn.unary .lenNat PolyFn.id (PolyBound.linear 1) (fun _ => by
    simp [PolyFn.id, unaryOpCost])
  PolyFn.binary .addNat lenF (PolyFn.const [true]) (PolyBound.linear 3) (fun x => by
    have hl := natToBits_length_le x.length
    simp only [lenF, PolyFn.unary, PolyFn.id, PolyFn.const, evalUnaryOp, binOpCost,
      PolyBound.eval_linear, List.length_singleton]; omega)

/-- `bitsToNat (PolyFn.lenPlusOne.fn x) = x.length + 1`. -/
@[simp] theorem bitsToNat_lenPlusOne (x : Word) :
    bitsToNat (PolyFn.lenPlusOne.fn x) = x.length + 1 := by
  simp [PolyFn.lenPlusOne, PolyFn.binary, PolyFn.unary, PolyFn.id, PolyFn.const,
    evalBinOp, evalUnaryOp, bitsToNat]

/-- Recursive `PolyFn` computing `natToBits ((x.length + 1) ^ d)`. -/
def PolyFn.lenPow : Nat → PolyFn
  | 0 => PolyFn.const [true]
  | d + 1 => PolyFn.mulNat PolyFn.lenPlusOne (PolyFn.lenPow d)

/-- `bitsToNat ((PolyFn.lenPow d).fn x) = (x.length + 1) ^ d`. -/
@[simp] theorem bitsToNat_lenPow (d : Nat) (x : Word) :
    bitsToNat ((PolyFn.lenPow d).fn x) = (x.length + 1) ^ d := by
  induction d with
  | zero => simp [PolyFn.lenPow, PolyFn.const, bitsToNat]
  | succ d ih =>
      simp only [PolyFn.lenPow, PolyFn.mulNat, PolyFn.binary, evalBinOp, bitsToNat_natToBits,
        bitsToNat_lenPlusOne, ih, pow_succ']

/-- `PolyFn` computing `natToBits (p.eval x.length)` for any fixed `PolyBound p`. -/
def PolyFn.evalPolyNat (p : PolyBound) : PolyFn :=
  PolyFn.mulNat (PolyFn.const (natToBits p.c)) (PolyFn.lenPow p.d)

/-- `bitsToNat ((PolyFn.evalPolyNat p).fn x) = p.eval x.length`. -/
@[simp] theorem bitsToNat_evalPolyNat (p : PolyBound) (x : Word) :
    bitsToNat ((PolyFn.evalPolyNat p).fn x) = p.eval x.length := by
  simp [PolyFn.evalPolyNat, PolyFn.mulNat, PolyFn.binary, PolyFn.const, evalBinOp, PolyBound.eval]

/-- `PolyFn` computing `List.replicate (p.eval x.length) true` for any fixed `PolyBound p`. -/
def PolyFn.repTruePoly (p : PolyBound) : PolyFn where
  prog := WordProg.repTrueE (PolyFn.evalPolyNat p).prog
  oracleFree := (PolyFn.evalPolyNat p).oracleFree
  closed := (PolyFn.evalPolyNat p).closed
  bound := ((PolyFn.evalPolyNat p).bound.add (p.add (PolyBound.const 1))).add (PolyBound.const 1)
  fn := fun x => List.replicate (p.eval x.length) true
  sound := fun x => by
    have h := evalAt_unary (op := .repTrue) ((PolyFn.evalPolyNat p).sound x)
    simp only [evalUnaryOp, unaryOpCost, bitsToNat_evalPolyNat] at h
    apply h.mono
    have ha1 := PolyBound.eval_add_le p (PolyBound.const 1) x.length
    have ha2 := PolyBound.eval_add_le (PolyFn.evalPolyNat p).bound (p.add (PolyBound.const 1)) x.length
    have ha3 := PolyBound.eval_add_le ((PolyFn.evalPolyNat p).bound.add (p.add (PolyBound.const 1)))
      (PolyBound.const 1) x.length
    rw [PolyBound.eval_const] at ha1 ha3; omega

/-- Patch a `PolyFn` on a finite lookup table `table : List (Word × Word)`. -/
def PolyFn.patchFinite : List (Word × Word) → PolyFn → PolyFn
  | [], base => base
  | (k, v) :: rest, base =>
      PolyFn.ite (PolyFn.eqW PolyFn.id (PolyFn.const k)) (PolyFn.const v)
        (PolyFn.patchFinite rest base)

/-- Semantics of `PolyFn.patchFinite`. -/
theorem PolyFn.patchFinite_eq (table : List (Word × Word)) (base : PolyFn) (x : Word) :
    (PolyFn.patchFinite table base).fn x =
      match table.find? (fun p => p.1 == x) with
      | some p => p.2
      | none => base.fn x := by
  induction table with
  | nil => rfl
  | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      by_cases hkx : x = k
      · subst hkx
        simp [PolyFn.patchFinite, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.id, PolyFn.const,
          evalBinOp]
      · have hne1 : (x == k) = false := beq_false_of_ne hkx
        have hne2 : (k == x) = false := beq_false_of_ne (Ne.symm hkx)
        simp only [PolyFn.patchFinite, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.id, PolyFn.const,
          evalBinOp, hne1, headBool_cons, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hne2, ih]

/-- Deterministic polynomial time (`P`): decided by a `PolyFn` (equivalently an oracle-free
`WordProg` within a polynomial step bound). -/
def InP (L : Lang) : Prop :=
  ∃ f : PolyFn, ∀ x : Word, headBool (f.fn x) = L x

/-- Nondeterministic polynomial time (`NP`): decided by an `NDProg` with polynomial witness
length and polynomial verification time. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : NDProg) (bw bt : PolyBound),
    ∀ x : Word, L x = true ↔ V.acceptsIn bw.eval bt.eval x

/-- Nondeterministic linear-exponential time (`NE = NTIME(2^{O(n)})`): decided by an `NDProg`
with witness length `≤ 2 ^ (cw * (n + 1))` and verification time `≤ 2 ^ (ct * (n + 1))`. -/
def InNE (L : Lang) : Prop :=
  ∃ (V : NDProg) (cw ct : Nat),
    ∀ x : Word, L x = true ↔
      V.acceptsIn (fun n => 2 ^ (cw * (n + 1))) (fun n => 2 ^ (ct * (n + 1))) x

/-- Nondeterministic polynomial-exponential time (`NEXP = NTIME(2^{poly(n)})`): decided by an
`NDProg` with witness length `≤ 2 ^ (bw.eval n)` and verification time `≤ 2 ^ (bt.eval n)`. -/
def InNEXP (L : Lang) : Prop :=
  ∃ (V : NDProg) (bw bt : PolyBound),
    ∀ x : Word, L x = true ↔
      V.acceptsIn (fun n => 2 ^ (bw.eval n)) (fun n => 2 ^ (bt.eval n)) x

/-- `InP ⊆ InNP`: every deterministic polynomial-time language lies in `NP`. -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L := by
  rcases hL with ⟨f, hf⟩
  let g := f.comp (PolyFn.fst PolyFn.id)
  refine ⟨⟨g.prog, g.oracleFree⟩, PolyBound.const 0, g.bound.comp (PolyBound.linear 2), fun x => ?_⟩
  have hdet : ∀ w : Word, w.length ≤ 0 →
      EvalAt emptyOracle g.prog [pairWord x w] (f.fn x)
        ((g.bound.comp (PolyBound.linear 2)).eval x.length) := fun w hw => by
    have hlen : (pairWord x w).length ≤ (PolyBound.linear 2).eval x.length := by
      simp only [pairWord_length, PolyBound.eval_linear]; omega
    have h1 := PolyBound.eval_mono g.bound hlen
    have h2 := PolyBound.eval_comp_le g.bound (PolyBound.linear 2) x.length
    have hs := g.sound (pairWord x w)
    simp only [g, PolyFn.comp, PolyFn.fst, PolyFn.unary, PolyFn.id, evalUnaryOp, fstWord_pairWord] at hs
    exact hs.mono (le_trans h1 h2)
  constructor
  · intro hx
    obtain ⟨r, hr, hv⟩ := hdet [] le_rfl
    exact ⟨[], by simp, r, hr, by rw [hv, hf x, hx]⟩
  · intro ⟨w, hw, r, hr, hhb⟩
    have hw0 : w.length ≤ 0 := by simpa using hw
    obtain ⟨r2, hr2, hv2⟩ := hdet w hw0
    have heq : r = r2 := Option.some.inj (hr.symm.trans hr2)
    rw [heq, hv2, hf x] at hhb; exact hhb

/-- `InNE ⊆ InNEXP`: every linear-exponential nondeterministic language lies in `NEXP`. -/
theorem inNE_subset_inNEXP {L : Lang} (hL : InNE L) : InNEXP L := by
  rcases hL with ⟨V, cw, ct, hV⟩
  exact ⟨V, PolyBound.linear cw, PolyBound.linear ct, fun x => by
    simpa [PolyBound.eval_linear] using hV x⟩

/-- Helper bounding `(pairWord x w).length` by `2 ^ ((cw + 3) * (x.length + 1))` whenever
`w.length ≤ 2 ^ (cw * (x.length + 1))`. -/
theorem pairWord_length_le_two_pow {x w : Word} {cw : Nat}
    (hw : w.length ≤ 2 ^ (cw * (x.length + 1))) :
    (pairWord x w).length ≤ 2 ^ ((cw + 3) * (x.length + 1)) := by
  have hx : 2 * x.length + 1 ≤ 2 ^ (x.length + 2) := by
    have h1 := le_two_pow (x.length + 1); rw [Nat.pow_succ]; omega
  have hle1 : 2 ^ (x.length + 2) ≤ 2 ^ (2 * (x.length + 1)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hsum := two_pow_add_le (2 * (x.length + 1)) (cw * (x.length + 1))
  have hmax : max (2 * (x.length + 1)) (cw * (x.length + 1)) + 1 ≤ (cw + 3) * (x.length + 1) := by
    apply Nat.succ_le_of_lt; exact max_lt (by nlinarith) (by nlinarith)
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hmax
  simp only [pairWord_length]; omega

/-- `InNP ⊆ InNE`: every `NP` language lies in `NE`. -/
theorem inNP_subset_inNE {L : Lang} (hL : InNP L) : InNE L := by
  rcases hL with ⟨V, bw, bt, hV⟩
  let wbFn := (PolyFn.evalPolyNat bw).comp (PolyFn.fst PolyFn.id)
  let tbFn := (PolyFn.evalPolyNat bt).comp (PolyFn.fst PolyFn.id)
  let codeW := natToBits (encodeWordProg V.verifier)
  let checkE : WordProg :=
    .ite (.leE (.lenE (.sndE (.var 0))) wbFn.prog)
      (simOrDefault (.const codeW) (.var 0) tbFn.prog [false])
      (.const [false])
  have hof : checkE.OracleFree :=
    ⟨⟨trivial, wbFn.oracleFree⟩, ⟨⟨trivial, trivial, tbFn.oracleFree⟩, trivial, trivial, trivial⟩,
      trivial⟩
  obtain ⟨cw, hcw⟩ := polyBound_le_lin_exp bw
  let B0 : PolyBound :=
    ((wbFn.bound.add tbFn.bound).add (PolyBound.linear 8)).add (PolyBound.const (codeW.length + 50))
  let ct := (B0.c + bt.c + B0.d + bt.d + 4) * (cw + 4) + 12
  have hdet : ∀ (x w : Word), w.length ≤ 2 ^ (cw * (x.length + 1)) →
      EvalAt emptyOracle checkE [pairWord x w]
        (if w.length ≤ bw.eval x.length then
          match evalWPFree (bt.eval x.length) V.verifier (pairWord x w) with
          | some rs => rs.val
          | none => [false]
        else [false])
        (2 ^ (ct * (x.length + 1))) := fun x w hw => by
    let u := pairWord x w
    have hlen_w : EvalAt emptyOracle (.lenE (.sndE (.var 0))) [u] (natToBits w.length)
        (w.length + 5) := by
      have hs : EvalAt emptyOracle (.sndE (.var 0)) [u] w 3 := by
        simpa [evalUnaryOp, unaryOpCost, u] using
          evalAt_unary (op := .sndW) (evalAt_var emptyOracle 0 [u])
      simpa [evalUnaryOp] using (evalAt_unary (op := .lenNat) hs).mono (by simp [unaryOpCost]; omega)
    have hwb := wbFn.sound u
    have hwb_val : bitsToNat (wbFn.fn u) = bw.eval x.length := by
      simp [wbFn, PolyFn.comp, PolyFn.fst, PolyFn.unary, PolyFn.id, evalUnaryOp, u]
    have hcond := evalAt_binary (op := .leNat) hlen_w hwb
    have hcond_val : evalBinOp .leNat (natToBits w.length) (wbFn.fn u) =
        [decide (w.length ≤ bw.eval x.length)] := by simp [evalBinOp, hwb_val]
    rw [hcond_val] at hcond
    have hwb_len := wbFn.length_le u
    have hnl := natToBits_length_le w.length
    have hwu : w.length ≤ u.length := by simp only [u, pairWord_length]; omega
    have hcond' : EvalAt emptyOracle (.leE (.lenE (.sndE (.var 0))) wbFn.prog) [u]
        [decide (w.length ≤ bw.eval x.length)]
        (2 * wbFn.bound.eval u.length + 3 * u.length + 10) :=
      hcond.mono (by dsimp only [binOpCost]; omega)
    have hbudget : 2 * wbFn.bound.eval u.length + tbFn.bound.eval u.length +
        bt.eval x.length + 3 * u.length + codeW.length + 40 ≤ 2 ^ (ct * (x.length + 1)) := by
      have h1 := PolyBound.eval_add_le wbFn.bound tbFn.bound u.length
      have h2 := PolyBound.eval_add_le (wbFn.bound.add tbFn.bound) (PolyBound.linear 8) u.length
      have h3 := PolyBound.eval_add_le ((wbFn.bound.add tbFn.bound).add (PolyBound.linear 8))
        (PolyBound.const (codeW.length + 50)) u.length
      rw [PolyBound.eval_linear] at h2; rw [PolyBound.eval_const] at h3
      have hB_sum : 2 * wbFn.bound.eval u.length + tbFn.bound.eval u.length +
          3 * u.length + codeW.length + 40 ≤ 2 * B0.eval u.length := by
        change _ ≤ 2 * (((wbFn.bound.add tbFn.bound).add (PolyBound.linear 8)).add
          (PolyBound.const (codeW.length + 50))).eval u.length; omega
      have hB0_pow : B0.eval u.length ≤ 2 ^ (B0.c + B0.d * ((cw + 3) * (x.length + 1) + 1)) :=
        polyBound_eval_le_two_pow_of_le_pow B0 (pairWord_length_le_two_pow hw)
      have hbt_pow := polyBound_eval_le_two_pow_of_le_pow bt (le_two_pow x.length)
      have h2B0 : 2 * B0.eval u.length ≤ 2 ^ (B0.c + B0.d * ((cw + 3) * (x.length + 1) + 1) + 1) := by
        rw [Nat.pow_succ]; omega
      have htot := two_pow_add_le (B0.c + B0.d * ((cw + 3) * (x.length + 1) + 1) + 1)
        (bt.c + bt.d * (x.length + 1))
      have hB0_mul : B0.d * ((cw + 3) * (x.length + 1) + 1) =
          B0.d * (cw + 3) * (x.length + 1) + B0.d := by ring
      have hexp : max (B0.c + B0.d * ((cw + 3) * (x.length + 1) + 1) + 1)
          (bt.c + bt.d * (x.length + 1)) + 1 ≤ ct * (x.length + 1) := by
        have hmul1 : B0.d * (cw + 3) + B0.c + B0.d + 2 ≤ ct := by
          dsimp only [ct]
          have h1 : B0.d * (cw + 3) ≤ (B0.c + bt.c + B0.d + bt.d + 4) * (cw + 3) :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : (B0.c + bt.c + B0.d + bt.d + 4) * (cw + 4) =
              (B0.c + bt.c + B0.d + bt.d + 4) * (cw + 3) + (B0.c + bt.c + B0.d + bt.d + 4) := by
            ring
          omega
        have hlt1 : B0.c + B0.d * ((cw + 3) * (x.length + 1) + 1) + 1 < ct * (x.length + 1) := by
          rw [hB0_mul]; have : 1 ≤ x.length + 1 := Nat.succ_pos _; nlinarith
        have hlt2 : bt.c + bt.d * (x.length + 1) < ct * (x.length + 1) := by
          have : bt.c + bt.d + 1 ≤ ct := by dsimp only [ct]; nlinarith
          have : 1 ≤ x.length + 1 := Nat.succ_pos _; nlinarith
        exact Nat.succ_le_of_lt (max_lt hlt1 hlt2)
      have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp
      have h2B0_le : 2 * B0.eval u.length + bt.eval x.length ≤ 2 ^ (ct * (x.length + 1)) := by
        have hbt1 : bt.eval x.length ≤ 2 ^ (bt.c + bt.d * (x.length + 1)) := hbt_pow
        omega
      omega
    by_cases hle : w.length ≤ bw.eval x.length
    · have htb := tbFn.sound u
      have htb_val : bitsToNat (tbFn.fn u) = bt.eval x.length := by
        simp [tbFn, PolyFn.comp, PolyFn.fst, PolyFn.unary, PolyFn.id, evalUnaryOp, u]
      have hsim := evalAt_simOrDefault [false] (evalAt_const emptyOracle codeW [u])
        (evalAt_var emptyOracle 0 [u]) htb
      have hcode_dec : decodeWordProg (bitsToNat codeW) = V.verifier := by simp [codeW]
      simp only [hcode_dec, htb_val, List.getD_cons_zero, List.length_singleton] at hsim
      have hite := evalAt_ite (t := simOrDefault (.const codeW) (.var 0) tbFn.prog [false])
        (fE := .const [false]) hcond' (by simpa [hle] using hsim)
      cases hres : evalWP (bt.eval x.length) emptyOracle V.verifier [u] with
      | none => simpa [checkE, hle, evalWPFree, u, hres] using hite.mono (by omega)
      | some rs => simpa [checkE, hle, evalWPFree, u, hres] using hite.mono (by omega)
    · have hite := evalAt_ite (t := simOrDefault (.const codeW) (.var 0) tbFn.prog [false])
        (fE := .const [false]) (cb := 2) hcond'
        (by simpa [hle] using evalAt_const emptyOracle [false] [u])
      simpa [checkE, hle] using hite.mono (by omega)
  refine ⟨⟨checkE, hof⟩, cw, ct, fun x => ?_⟩
  rw [hV x]
  constructor
  · intro ⟨w, hw, rs, hrs, hhb⟩
    have hw2 : w.length ≤ 2 ^ (cw * (x.length + 1)) := le_trans hw (hcw x.length)
    obtain ⟨r', hr', hv'⟩ := hdet x w hw2
    simp only [hw, ↓reduceIte, hrs] at hv'
    exact ⟨w, hw2, r', hr', by rw [hv', hhb]⟩
  · intro ⟨w, hw2, r', hr', hhb⟩
    obtain ⟨r2, hr2, hv2⟩ := hdet x w hw2
    have heq : r' = r2 := Option.some.inj (hr'.symm.trans hr2)
    rw [heq, hv2] at hhb
    by_cases hw : w.length ≤ bw.eval x.length
    · simp only [hw, ↓reduceIte] at hhb
      cases hrs : evalWPFree (bt.eval x.length) V.verifier (pairWord x w) with
      | none => simp [hrs] at hhb
      | some rs => simp only [hrs] at hhb; exact ⟨w, hw, rs, hrs, hhb⟩
    · simp [hw] at hhb

/-- `InP ⊆ InNE`. -/
theorem inP_subset_inNE {L : Lang} (hL : InP L) : InNE L := inNP_subset_inNE (inP_subset_inNP hL)

/-- `InP ⊆ InNEXP`. -/
theorem inP_subset_inNEXP {L : Lang} (hL : InP L) : InNEXP L := inNE_subset_inNEXP (inP_subset_inNE hL)

/-- `InNP ⊆ InNEXP`. -/
theorem inNP_subset_inNEXP {L : Lang} (hL : InNP L) : InNEXP L := inNE_subset_inNEXP (inNP_subset_inNE hL)

/-- Universal nondeterministic exponential predicate on quadruples
`u = pairWord codeW (pairWord x (pairWord padW padT))`: accepts iff `decodeWordProg (bitsToNat codeW)`
accepts `pairWord x w` within `2 ^ padT.length` steps for some witness `w` of length
`≤ 2 ^ padW.length`. -/
def UnivNEPred (u : Word) : Prop :=
  ∃ codeW x padW padT : Word,
    u = pairWord codeW (pairWord x (pairWord padW padT)) ∧
    ∃ w : Word, w.length ≤ 2 ^ padW.length ∧
      ∃ r : EvalRes,
        evalWPFree (2 ^ padT.length) (decodeWordProg (bitsToNat codeW)) (pairWord x w) = some r ∧
        headBool r.val = true

/-- Computable universal nondeterministic exponential-time language `univNE`. -/
def univNE (u : Word) : Bool :=
  match unpairWord u with
  | none => false
  | some (codeW, r1) =>
      match unpairWord r1 with
      | none => false
      | some (x, r2) =>
          match unpairWord r2 with
          | none => false
          | some (padW, padT) =>
              existsWordLe (2 ^ padW.length) (fun w =>
                match evalWPFree (2 ^ padT.length) (decodeWordProg (bitsToNat codeW))
                    (pairWord x w) with
                | some r => headBool r.val
                | none => false)

/-- Alias `univNEXP := univNE`: the same universal language is `≤_m^p`-complete for both
`InNE` and `InNEXP`. -/
abbrev univNEXP : Lang := univNE

/-- Exact characterization of `univNE u = true` via `UnivNEPred u`. -/
@[simp] theorem univNE_eq_true_iff (u : Word) : univNE u = true ↔ UnivNEPred u := by
  constructor
  · intro h
    unfold univNE at h
    cases h1 : unpairWord u with
    | none => simp [h1] at h
    | some p1 =>
        rcases p1 with ⟨c, r1⟩; have hu1 := unpairWord_sound h1; simp only [h1] at h
        cases h2 : unpairWord r1 with
        | none => simp [h2] at h
        | some p2 =>
            rcases p2 with ⟨x, r2⟩; have hu2 := unpairWord_sound h2; simp only [h2] at h
            cases h3 : unpairWord r2 with
            | none => simp [h3] at h
            | some p3 =>
                rcases p3 with ⟨pw, pt⟩; have hu3 := unpairWord_sound h3; simp only [h3] at h
                rw [existsWordLe_eq_true_iff] at h
                rcases h with ⟨w, hw, hacc⟩
                refine ⟨c, x, pw, pt, by rw [hu1, hu2, hu3], w, hw, ?_⟩
                cases he : evalWPFree (2 ^ pt.length) (decodeWordProg (bitsToNat c)) (pairWord x w) with
                | none => simp [he] at hacc
                | some r => simp only [he] at hacc; exact ⟨r, rfl, hacc⟩
  · rintro ⟨c, x, pw, pt, rfl, w, hw, r, hr, hhb⟩
    unfold univNE
    simp only [unpairWord_pairWord, existsWordLe_eq_true_iff]
    exact ⟨w, hw, by simp [hr, hhb]⟩

/-- `univNE ∈ InNE` (and hence `univNEXP ∈ InNEXP`). -/
theorem univNE_inNE : InNE univNE := by
  let uE : WordProg := .fstE (.var 0)
  let wE : WordProg := .sndE (.var 0)
  let codeE : WordProg := .fstE uE
  let xE : WordProg := .fstE (.sndE uE)
  let padWE : WordProg := .fstE (.sndE (.sndE uE))
  let padTE : WordProg := .sndE (.sndE (.sndE uE))
  let wfE : WordProg := .eqE (.pairE codeE (.pairE xE (.pairE padWE padTE))) uE
  let wlenOkE : WordProg := .leE (.lenE wE) (.pow2E padWE)
  let body : WordProg :=
    .ite wfE (.ite wlenOkE (simOrDefault codeE (.pairE xE wE) (.pow2E padTE) [false]) (.const [false]))
      (.const [false])
  have hof : body.OracleFree := by
    simp [body, wfE, wlenOkE, simOrDefault, codeE, xE, padWE, padTE, uE, wE, WordProg.OracleFree]
  refine ⟨⟨body, hof⟩, 1, 9, fun u => ?_⟩
  rw [univNE_eq_true_iff]
  have hdet : ∀ w : Word, w.length ≤ 2 ^ (1 * (u.length + 1)) →
      EvalAt emptyOracle body [pairWord u w]
        (if pairWord (fstWord u) (pairWord (fstWord (sndWord u))
              (pairWord (fstWord (sndWord (sndWord u))) (sndWord (sndWord (sndWord u))))) = u then
          if w.length ≤ 2 ^ (fstWord (sndWord (sndWord u))).length then
            match evalWPFree (2 ^ (sndWord (sndWord (sndWord u))).length)
                (decodeWordProg (bitsToNat (fstWord u)))
                (pairWord (fstWord (sndWord u)) w) with
            | some rs => rs.val
            | none => [false]
          else [false]
        else [false])
        (2 ^ (9 * (u.length + 1))) := fun w hw => by
    let inp := pairWord u w
    let cW := fstWord u; let xW := fstWord (sndWord u)
    let pW := fstWord (sndWord (sndWord u)); let pT := sndWord (sndWord (sndWord u))
    have hcW_le : cW.length ≤ u.length := fstWord_length_le u
    have hxW_le : xW.length ≤ u.length := le_trans (fstWord_length_le _) (sndWord_length_le u)
    have hpW_le : pW.length ≤ u.length :=
      le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le u))
    have hpT_le : pT.length ≤ u.length :=
      le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le u))
    have huE : EvalAt emptyOracle uE [inp] u 3 := by
      simpa [uE, evalUnaryOp, unaryOpCost, inp] using
        evalAt_unary (op := .fstW) (evalAt_var emptyOracle 0 [inp])
    have hwE : EvalAt emptyOracle wE [inp] w 3 := by
      simpa [wE, evalUnaryOp, unaryOpCost, inp] using
        evalAt_unary (op := .sndW) (evalAt_var emptyOracle 0 [inp])
    have hcodeE : EvalAt emptyOracle codeE [inp] cW 5 := by
      simpa [codeE, evalUnaryOp, unaryOpCost, cW] using evalAt_unary (op := .fstW) huE
    have hs1 : EvalAt emptyOracle (.sndE uE) [inp] (sndWord u) 5 := by
      simpa [evalUnaryOp, unaryOpCost] using evalAt_unary (op := .sndW) huE
    have hxE : EvalAt emptyOracle xE [inp] xW 7 := by
      simpa [xE, evalUnaryOp, unaryOpCost, xW] using evalAt_unary (op := .fstW) hs1
    have hs2 : EvalAt emptyOracle (.sndE (.sndE uE)) [inp] (sndWord (sndWord u)) 7 := by
      simpa [evalUnaryOp, unaryOpCost] using evalAt_unary (op := .sndW) hs1
    have hpWE : EvalAt emptyOracle padWE [inp] pW 9 := by
      simpa [padWE, evalUnaryOp, unaryOpCost, pW] using evalAt_unary (op := .fstW) hs2
    have hpTE : EvalAt emptyOracle padTE [inp] pT 9 := by
      simpa [padTE, evalUnaryOp, unaryOpCost, pT] using evalAt_unary (op := .sndW) hs2
    have hwf := evalAt_binary (op := .eqWord)
      (evalAt_binary (op := .pairW) hcodeE
        (evalAt_binary (op := .pairW) hxE (evalAt_binary (op := .pairW) hpWE hpTE))) huE
    have hwf' : EvalAt emptyOracle wfE [inp]
        [pairWord cW (pairWord xW (pairWord pW pT)) == u] (16 * u.length + 50) := by
      simp only [evalBinOp] at hwf
      exact hwf.mono (by simp only [binOpCost, pairWord_length]; omega)
    have hpow_dom : 30 * u.length + 8 * w.length + 2 ^ pT.length + 140 ≤
        2 ^ (9 * (u.length + 1)) := by
      have hu1 := le_two_pow (u.length + 1)
      have hw1 : w.length ≤ 2 ^ (u.length + 1) := by simpa using hw
      have hpt : 2 ^ pT.length ≤ 2 ^ (u.length + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h9 : 2 ^ (9 * (u.length + 1)) = 2 ^ (8 * (u.length + 1)) * 2 ^ (u.length + 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      have h256 : 256 ≤ 2 ^ (8 * (u.length + 1)) :=
        calc 256 = 2 ^ 8 := rfl
          _ ≤ 2 ^ (8 * (u.length + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ≤ 2 ^ (u.length + 1) :=
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (u.length + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [h9]; nlinarith
    by_cases hwf_eq : pairWord cW (pairWord xW (pairWord pW pT)) = u
    · have hlenW : EvalAt emptyOracle (.lenE wE) [inp] (natToBits w.length) (w.length + 5) := by
        simpa [evalUnaryOp] using (evalAt_unary (op := .lenNat) hwE).mono (by simp [unaryOpCost]; omega)
      have hpowW : EvalAt emptyOracle (.pow2E padWE) [inp] (pow2Word pW.length) (pW.length + 12) := by
        simpa [evalUnaryOp] using (evalAt_unary (op := .pow2Bits) hpWE).mono (by simp [unaryOpCost]; omega)
      have hwok := evalAt_binary (op := .leNat) hlenW hpowW
      have hnl := natToBits_length_le w.length
      have hwok' : EvalAt emptyOracle wlenOkE [inp] [decide (w.length ≤ 2 ^ pW.length)]
          (2 * w.length + 2 * u.length + 25) := by
        simp only [evalBinOp, bitsToNat_natToBits, bitsToNat_pow2Word] at hwok
        exact hwok.mono (by simp only [binOpCost, pow2Word_length]; omega)
      by_cases hwle : w.length ≤ 2 ^ pW.length
      · have hpairXW := evalAt_binary (op := .pairW) hxE hwE
        have hpairXW' : EvalAt emptyOracle (.pairE xE wE) [inp] (pairWord xW w)
            (2 * u.length + w.length + 15) := by
          simp only [evalBinOp] at hpairXW
          exact hpairXW.mono (by simp only [binOpCost]; omega)
        have hpowT : EvalAt emptyOracle (.pow2E padTE) [inp] (pow2Word pT.length) (pT.length + 12) := by
          simpa [evalUnaryOp] using (evalAt_unary (op := .pow2Bits) hpTE).mono (by simp [unaryOpCost]; omega)
        have hsim := evalAt_simOrDefault [false] hcodeE hpairXW' hpowT
        simp only [bitsToNat_pow2Word, List.length_singleton] at hsim
        have hite2 := evalAt_ite (fE := .const [false]) hwok' (by simpa [hwle] using hsim)
        have hite1 := evalAt_ite (fE := .const [false]) hwf' (by simpa [hwf_eq] using hite2)
        cases hres : evalWP (2 ^ pT.length) emptyOracle (decodeWordProg (bitsToNat cW)) [pairWord xW w] with
        | none => simpa [body, cW, xW, pW, pT, hwf_eq, hwle, evalWPFree, hres] using hite1.mono (by omega)
        | some rs => simpa [body, cW, xW, pW, pT, hwf_eq, hwle, evalWPFree, hres] using hite1.mono (by omega)
      · have hite2 := evalAt_ite (t := simOrDefault codeE (.pairE xE wE) (.pow2E padTE) [false])
          (fE := .const [false]) (cb := 2) hwok'
          (by simpa [hwle] using evalAt_const emptyOracle [false] [inp])
        have hite1 := evalAt_ite (fE := .const [false]) hwf' (by simpa [hwf_eq] using hite2)
        have hposT := Nat.two_pow_pos pT.length
        simpa [body, cW, xW, pW, pT, hwf_eq, hwle] using hite1.mono (by omega)
    · have hne : (pairWord cW (pairWord xW (pairWord pW pT)) == u) = false := beq_false_of_ne hwf_eq
      have hite1 := evalAt_ite
        (t := .ite wlenOkE (simOrDefault codeE (.pairE xE wE) (.pow2E padTE) [false]) (.const [false]))
        (fE := .const [false]) (cb := 2) hwf'
        (by simpa [hne] using evalAt_const emptyOracle [false] [inp])
      have hposT := Nat.two_pow_pos pT.length
      simpa [body, cW, xW, pW, pT, hwf_eq] using hite1.mono (by omega)
  constructor
  · intro ⟨cW, xW, pW, pT, hu, w, hw, rs, hrs, hhb⟩
    have hpW_le : pW.length ≤ u.length := by rw [hu]; simp [pairWord_length]; omega
    have hw2 : w.length ≤ 2 ^ (1 * (u.length + 1)) :=
      le_trans hw (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨r', hr', hv'⟩ := hdet w hw2
    have hcW : fstWord u = cW := by rw [hu]; simp
    have hxW : fstWord (sndWord u) = xW := by rw [hu]; simp
    have hpW : fstWord (sndWord (sndWord u)) = pW := by rw [hu]; simp
    have hpT : sndWord (sndWord (sndWord u)) = pT := by rw [hu]; simp
    simp only [hcW, hxW, hpW, hpT, ← hu, ↓reduceIte, hw, hrs] at hv'
    exact ⟨w, hw2, r', hr', by rw [hv', hhb]⟩
  · intro ⟨w, hw2, r', hr', hhb⟩
    obtain ⟨r2, hr2, hv2⟩ := hdet w hw2
    have heq : r' = r2 := Option.some.inj (hr'.symm.trans hr2)
    rw [heq, hv2] at hhb
    by_cases hwf : pairWord (fstWord u) (pairWord (fstWord (sndWord u))
        (pairWord (fstWord (sndWord (sndWord u))) (sndWord (sndWord (sndWord u))))) = u
    · simp only [hwf, ↓reduceIte] at hhb
      by_cases hwle : w.length ≤ 2 ^ (fstWord (sndWord (sndWord u))).length
      · simp only [hwle, ↓reduceIte] at hhb
        cases hrs : evalWPFree (2 ^ (sndWord (sndWord (sndWord u))).length)
            (decodeWordProg (bitsToNat (fstWord u))) (pairWord (fstWord (sndWord u)) w) with
        | none => simp [hrs] at hhb
        | some rs =>
            simp only [hrs] at hhb
            exact ⟨fstWord u, fstWord (sndWord u), fstWord (sndWord (sndWord u)),
              sndWord (sndWord (sndWord u)), hwf.symm, w, hwle, rs, hrs, hhb⟩
      · simp [hwle] at hhb
    · simp [hwf] at hhb

/-- `univNEXP ∈ InNEXP`. -/
theorem univNEXP_inNEXP : InNEXP univNEXP := inNE_subset_inNEXP univNE_inNE

/-- Computable exponential-time diagonal language `diagNE` separating `InNE` from `InP`:
on `u`, simulates `decodeWordProg (bitsToNat (fstWord u))` on `u` for `2 ^ u.length` steps
and negates its leading bit (accepting on timeout). -/
def diagNE (u : Word) : Bool :=
  match evalWPFree (2 ^ u.length) (decodeWordProg (bitsToNat (fstWord u))) u with
  | some r => !headBool r.val
  | none => true

/-- `diagNE ∈ InNE` (hence `diagNE ∈ InNEXP`). -/
theorem diagNE_inNE : InNE diagNE := by
  let uE : WordProg := .fstE (.var 0)
  let body : WordProg :=
    .ite (simOrDefault (.fstE uE) uE (.pow2E uE) [false]) (.const [false]) (.const [true])
  have hof : body.OracleFree := by simp [body, simOrDefault, uE, WordProg.OracleFree]
  refine ⟨⟨body, hof⟩, 0, 7, fun u => ?_⟩
  have hdet : ∀ w : Word,
      EvalAt emptyOracle body [pairWord u w] [diagNE u] (2 ^ (7 * (u.length + 1))) := fun w => by
    let inp := pairWord u w
    have huE : EvalAt emptyOracle uE [inp] u 3 := by
      simpa [uE, evalUnaryOp, unaryOpCost, inp] using
        evalAt_unary (op := .fstW) (evalAt_var emptyOracle 0 [inp])
    have hcE : EvalAt emptyOracle (.fstE uE) [inp] (fstWord u) 5 := by
      simpa [evalUnaryOp, unaryOpCost] using evalAt_unary (op := .fstW) huE
    have hpE : EvalAt emptyOracle (.pow2E uE) [inp] (pow2Word u.length) (u.length + 6) := by
      simpa [evalUnaryOp] using (evalAt_unary (op := .pow2Bits) huE).mono (by simp [unaryOpCost]; omega)
    have hsim := evalAt_simOrDefault [false] hcE huE hpE
    simp only [bitsToNat_pow2Word, List.length_singleton] at hsim
    have hdom : u.length + 2 ^ u.length + 40 ≤ 2 ^ (7 * (u.length + 1)) := by
      have hu1 := le_two_pow (u.length + 1)
      have hu2 : 2 ^ u.length ≤ 2 ^ (u.length + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h7 : 2 ^ (7 * (u.length + 1)) = 2 ^ (6 * (u.length + 1)) * 2 ^ (u.length + 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      have h64 : 64 ≤ 2 ^ (6 * (u.length + 1)) :=
        calc 64 = 2 ^ 6 := rfl
          _ ≤ 2 ^ (6 * (u.length + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ≤ 2 ^ (u.length + 1) :=
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (u.length + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [h7]; nlinarith
    cases hrun : evalWPFree (2 ^ u.length) (decodeWordProg (bitsToNat (fstWord u))) u with
    | none =>
        have hrun' : evalWP (2 ^ u.length) emptyOracle (decodeWordProg (bitsToNat (fstWord u)))
            [u] = none := hrun
        rw [hrun'] at hsim
        have hite := evalAt_ite (t := .const [false]) (fE := .const [true]) hsim
          (by simpa using evalAt_const emptyOracle [true] [inp])
        simpa [body, diagNE, hrun] using hite.mono (by omega)
    | some rs =>
        have hrun' : evalWP (2 ^ u.length) emptyOracle (decodeWordProg (bitsToNat (fstWord u)))
            [u] = some rs := hrun
        rw [hrun'] at hsim
        cases hb : headBool rs.val with
        | false =>
            have hite := evalAt_ite (t := .const [false]) (fE := .const [true]) hsim
              (by simpa [hb] using evalAt_const emptyOracle [true] [inp])
            simpa [body, diagNE, hrun, hb] using hite.mono (by omega)
        | true =>
            have hite := evalAt_ite (t := .const [false]) (fE := .const [true]) hsim
              (by simpa [hb] using evalAt_const emptyOracle [false] [inp])
            simpa [body, diagNE, hrun, hb] using hite.mono (by omega)
  constructor
  · intro hu
    obtain ⟨r, hr, hv⟩ := hdet []
    exact ⟨[], by simp, r, hr, by rw [hv, hu]; rfl⟩
  · intro ⟨w, _, r, hr, hhb⟩
    obtain ⟨r2, hr2, hv2⟩ := hdet w
    have heq : r = r2 := Option.some.inj (hr.symm.trans hr2)
    rw [heq, hv2] at hhb; simpa using hhb

/-- `diagNE ∉ InP`: unconditional separation `InP ⊊ InNE ⊆ InNEXP`. -/
theorem diagNE_not_inP : ¬ InP diagNE := by
  rintro ⟨f, hf⟩
  let codeW := natToBits (encodeWordProg f.prog)
  let pad := List.replicate (polyBeatPow2 f.bound) true
  let u := pairWord codeW pad
  have hu_ge : polyBeatPow2 f.bound ≤ u.length := by simp [u, pad, pairWord_length]
  have hbud : f.bound.eval u.length ≤ 2 ^ u.length := polyBound_le_two_pow hu_ge
  obtain ⟨r, hr, hv⟩ := f.sound u
  have hr2 : evalWPFree (2 ^ u.length) f.prog u = some r := evalWP_fuel_mono hbud hr
  have hdiag : diagNE u = !headBool r.val := by
    unfold diagNE; simp only [u, fstWord_pairWord, codeW, bitsToNat_natToBits,
      decodeWordProg_encodeWordProg, hr2]
  rw [hv, hf u] at hdiag
  cases hdu : diagNE u <;> simp [hdu] at hdiag

/-- Unconditional separation `¬ (∀ L, InNE L → InP L)`. -/
theorem inNE_not_subset_inP : ¬ ∀ L : Lang, InNE L → InP L :=
  fun h => diagNE_not_inP (h diagNE diagNE_inNE)

/-- Unconditional separation `¬ (∀ L, InNEXP L → InP L)`. -/
theorem inNEXP_not_subset_inP : ¬ ∀ L : Lang, InNEXP L → InP L :=
  fun h => diagNE_not_inP (h diagNE (inNE_subset_inNEXP diagNE_inNE))

/-! ## Section 2: Polynomial-Time Reducibility Lattice and Completeness -/

/-- One-query truth-table Boolean evaluator (`1-tt` operation). -/
inductive OneTTOp : Type where
  | constFalse
  | constTrue
  | idBit
  | negBit
  deriving DecidableEq, Repr

/-- Action of a `OneTTOp` on the single oracle answer bit `b`. -/
def OneTTOp.apply : OneTTOp → Bool → Bool
  | .constFalse, _ => false
  | .constTrue, _ => true
  | .idBit, b => b
  | .negBit, b => !b

/-- Canonical 2-bit word encoding of a `OneTTOp`. -/
def OneTTOp.encode : OneTTOp → Word
  | .constFalse => [false, false]
  | .constTrue => [false, true]
  | .idBit => [true, false]
  | .negBit => [true, true]

/-- Total decoder from binary words to `OneTTOp`. -/
def OneTTOp.decode : Word → OneTTOp
  | [false, false] => .constFalse
  | [false, true] => .constTrue
  | [true, false] => .idBit
  | _ => .negBit

/-- Round-trip law: `OneTTOp.decode op.encode = op`. -/
@[simp] theorem OneTTOp.decode_encode (op : OneTTOp) : OneTTOp.decode op.encode = op := by
  cases op <;> rfl

/-- Polynomial-time many-one reducibility (`A ≤_m^p B`). -/
def PolyManyOneRed (A B : Lang) : Prop :=
  ∃ f : PolyFn, ∀ x : Word, A x = B (f.fn x)

/-- Polynomial-time `1`-truth-table reducibility (`A ≤_{1-tt}^p B`). -/
def PolyOneTTRed (A B : Lang) : Prop :=
  ∃ (q op : PolyFn), ∀ x : Word, A x = (OneTTOp.decode (op.fn x)).apply (B (q.fn x))

/-- Polynomial-time `k`-query disjunctive reducibility (`A ≤_{k-d}^p B`). -/
def PolyKDisjRed (k : Nat) (A B : Lang) : Prop :=
  ∃ q : PolyFn, (∀ x : Word, (decodeWordList (q.fn x)).length ≤ k) ∧
    ∀ x : Word, A x = (decodeWordList (q.fn x)).any B

/-- Polynomial-time unbounded disjunctive reducibility (`A ≤_d^p B`). -/
def PolyDisjRed (A B : Lang) : Prop :=
  ∃ q : PolyFn, ∀ x : Word, A x = (decodeWordList (q.fn x)).any B

/-- Polynomial-time `k`-bounded truth-table reducibility (`A ≤_{k-tt}^p B`). -/
def PolyKBttRed (k : Nat) (A B : Lang) : Prop :=
  ∃ (q evalTT : PolyFn), (∀ x : Word, (decodeWordList (q.fn x)).length ≤ k) ∧
    ∀ x : Word, A x = headBool (evalTT.fn (pairWord x ((decodeWordList (q.fn x)).map B)))

/-- Polynomial-time unbounded truth-table reducibility (`A ≤_{tt}^p B`). -/
def PolyTTRed (A B : Lang) : Prop :=
  ∃ (q evalTT : PolyFn),
    ∀ x : Word, A x = headBool (evalTT.fn (pairWord x ((decodeWordList (q.fn x)).map B)))

/-- Polynomial-time Turing reducibility (`A ≤_T^p B`): decided by a closed oracle `WordProg`
within a polynomial step bound. -/
def PolyTuringRed (A B : Lang) : Prop :=
  ∃ (p : WordProg) (b : PolyBound), p.ClosedAt 1 ∧
    ∀ x : Word, ∃ v : Word, EvalAt B p [x] v (b.eval x.length) ∧ headBool v = A x

/-- Hardness of `A` for complexity class `C` under reducibility `Red`. -/
def IsHardFor (C : Lang → Prop) (Red : Lang → Lang → Prop) (A : Lang) : Prop :=
  ∀ L : Lang, C L → Red L A

/-- Completeness of `A` for complexity class `C` under reducibility `Red`. -/
def IsCompleteFor (C : Lang → Prop) (Red : Lang → Lang → Prop) (A : Lang) : Prop :=
  C A ∧ IsHardFor C Red A

/-- Reflexivity of `PolyManyOneRed`. -/
theorem polyManyOneRed_refl (A : Lang) : PolyManyOneRed A A :=
  ⟨PolyFn.id, fun _ => rfl⟩

/-- Transitivity of `PolyManyOneRed`. -/
theorem polyManyOneRed_trans {A B C : Lang} (h1 : PolyManyOneRed A B) (h2 : PolyManyOneRed B C) :
    PolyManyOneRed A C := by
  rcases h1 with ⟨f, hf⟩; rcases h2 with ⟨g, hg⟩
  exact ⟨g.comp f, fun x => by rw [hf x, hg (f.fn x)]; rfl⟩

/-- Pre-composing `PolyOneTTRed` with `PolyManyOneRed`. -/
theorem polyManyOne_comp_oneTT {A B C : Lang}
    (h1 : PolyManyOneRed A B) (h2 : PolyOneTTRed B C) : PolyOneTTRed A C := by
  rcases h1 with ⟨f, hf⟩; rcases h2 with ⟨q, op, hq⟩
  exact ⟨q.comp f, op.comp f, fun x => by rw [hf x, hq (f.fn x)]; rfl⟩

/-- Pre-composing `PolyKDisjRed k` with `PolyManyOneRed`. -/
theorem polyManyOne_comp_kDisj {k : Nat} {A B C : Lang}
    (h1 : PolyManyOneRed A B) (h2 : PolyKDisjRed k B C) : PolyKDisjRed k A C := by
  rcases h1 with ⟨f, hf⟩; rcases h2 with ⟨q, hlen, hq⟩
  exact ⟨q.comp f, fun x => hlen (f.fn x), fun x => by rw [hf x, hq (f.fn x)]; rfl⟩

/-- Pre-composing `PolyDisjRed` with `PolyManyOneRed`. -/
theorem polyManyOne_comp_disj {A B C : Lang}
    (h1 : PolyManyOneRed A B) (h2 : PolyDisjRed B C) : PolyDisjRed A C := by
  rcases h1 with ⟨f, hf⟩; rcases h2 with ⟨q, hq⟩
  exact ⟨q.comp f, fun x => by rw [hf x, hq (f.fn x)]; rfl⟩

/-- Pre-composing `PolyKBttRed k` with `PolyManyOneRed`. -/
theorem polyManyOne_comp_kBtt {k : Nat} {A B C : Lang}
    (h1 : PolyManyOneRed A B) (h2 : PolyKBttRed k B C) : PolyKBttRed k A C := by
  rcases h1 with ⟨f, hf⟩; rcases h2 with ⟨q, ev, hlen, hev⟩
  let ev' := ev.comp (PolyFn.pair (f.comp (PolyFn.fst PolyFn.id)) (PolyFn.snd PolyFn.id))
  refine ⟨q.comp f, ev', fun x => hlen (f.fn x), fun x => ?_⟩
  rw [hf x, hev (f.fn x)]
  simp [ev', PolyFn.comp, PolyFn.pair, PolyFn.binary, PolyFn.fst, PolyFn.snd, PolyFn.unary,
    PolyFn.id, evalBinOp, evalUnaryOp]

/-- Pre-composing `PolyTTRed` with `PolyManyOneRed`. -/
theorem polyManyOne_comp_tt {A B C : Lang}
    (h1 : PolyManyOneRed A B) (h2 : PolyTTRed B C) : PolyTTRed A C := by
  rcases h1 with ⟨f, hf⟩; rcases h2 with ⟨q, ev, hev⟩
  let ev' := ev.comp (PolyFn.pair (f.comp (PolyFn.fst PolyFn.id)) (PolyFn.snd PolyFn.id))
  refine ⟨q.comp f, ev', fun x => ?_⟩
  rw [hf x, hev (f.fn x)]
  simp [ev', PolyFn.comp, PolyFn.pair, PolyFn.binary, PolyFn.fst, PolyFn.snd, PolyFn.unary,
    PolyFn.id, evalBinOp, evalUnaryOp]

/-- Monotonicity of `WordProg.ClosedAt` in depth. -/
theorem WordProg.closedAt_mono {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) {p : WordProg}
    (h : p.ClosedAt d₁) : p.ClosedAt d₂ := by
  induction p generalizing d₁ d₂ with
  | var _ => exact lt_of_lt_of_le h hle
  | const _ => trivial
  | unary _ _ ih => exact ih hle h
  | binary _ _ _ ih1 ih2 => exact ⟨ih1 hle h.1, ih2 hle h.2⟩
  | ite _ _ _ ihc iht ihf => exact ⟨ihc hle h.1, iht hle h.2.1, ihf hle h.2.2⟩
  | letE _ _ ihv ihb => exact ⟨ihv hle h.1, ihb (by omega) h.2⟩
  | loopNat _ _ _ ihc ihi ihs => exact ⟨ihc hle h.1, ihi hle h.2.1, ihs (by omega) h.2.2⟩
  | oracleQuery _ ihq => exact ihq hle h
  | simProg _ _ _ ihc iha ihb => exact ⟨ihc hle h.1, iha hle h.2.1, ihb hle h.2.2⟩

/-- Pre-composing `PolyTuringRed` with `PolyManyOneRed`. -/
theorem polyManyOne_comp_turing {A B C : Lang}
    (h1 : PolyManyOneRed A B) (h2 : PolyTuringRed B C) : PolyTuringRed A C := by
  rcases h1 with ⟨f, hf⟩; rcases h2 with ⟨p, b, hcl, hp⟩
  refine ⟨.letE f.prog p, (f.bound.add (b.comp f.outBound)).add (PolyBound.const 1),
    ⟨f.closed, WordProg.closedAt_mono (by decide) hcl⟩, fun x => ?_⟩
  obtain ⟨v, ⟨rp, hrp, hvp⟩, hhb⟩ := hp (f.fn x)
  have hfC : EvalAt C f.prog [x] (f.fn x) (f.bound.eval x.length) := by
    rcases f.sound x with ⟨rf, hrf, hvf⟩
    exact ⟨rf, (evalWP_oracleFree _ C emptyOracle f.prog [x] f.oracleFree).trans hrf, hvf⟩
  have hpC : EvalAt C p [f.fn x, x] v (b.eval (f.fn x).length) := by
    refine ⟨rp, ?_, hvp⟩
    have h1 := evalWP_closedAt (b.eval (f.fn x).length) C p [f.fn x] [x] hcl
    rw [show [f.fn x, x] = [f.fn x] ++ [x] from rfl, h1]; exact hrp
  have hlet := evalAt_letE hfC hpC
  have hle1 := PolyBound.eval_mono b (f.length_le_outBound x)
  have hle2 := PolyBound.eval_comp_le b f.outBound x.length
  have ha1 := PolyBound.eval_add_le f.bound (b.comp f.outBound) x.length
  have ha2 := PolyBound.eval_add_le (f.bound.add (b.comp f.outBound)) (PolyBound.const 1) x.length
  rw [PolyBound.eval_const] at ha2
  exact ⟨v, hlet.mono (by omega), by rw [hhb, hf x]⟩

/-- Inclusion `≤_m^p → ≤_{1-d}^p`. -/
theorem polyManyOneRed_to_kDisj1 {A B : Lang} (h : PolyManyOneRed A B) : PolyKDisjRed 1 A B := by
  rcases h with ⟨f, hf⟩
  refine ⟨PolyFn.pair f (PolyFn.const []), fun x => ?_, fun x => ?_⟩
  · change (decodeWordList (pairWord (f.fn x) [])).length ≤ 1
    rw [show pairWord (f.fn x) [] = encodeWordList [f.fn x] from rfl, decodeWordList_encodeWordList]
    simp
  · change A x = (decodeWordList (pairWord (f.fn x) [])).any B
    rw [show pairWord (f.fn x) [] = encodeWordList [f.fn x] from rfl, decodeWordList_encodeWordList]
    simp [hf x]

/-- Characterization of well-formed `pairWord` via `fstWord` and `sndWord`. -/
theorem pairWord_fst_snd_iff (xs : Word) :
    pairWord (fstWord xs) (sndWord xs) = xs ↔ (unpairWord xs).isSome := by
  cases hu : unpairWord xs with
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
      intro h; rw [← h, unpairWord_pairWord] at hu; cases hu
  | some p =>
      rcases p with ⟨a, b⟩
      have hs := unpairWord_sound hu
      simp only [Option.isSome_some, iff_true, fstWord, sndWord, hu]
      exact hs.symm

/-- Inclusion `≤_{1-d}^p → ≤_{1-tt}^p`. -/
theorem polyKDisj1_to_oneTT {A B : Lang} (h : PolyKDisjRed 1 A B) : PolyOneTTRed A B := by
  rcases h with ⟨q, hlen, hq⟩
  let hasHead : PolyFn := PolyFn.eqW (PolyFn.pair (PolyFn.fst q) (PolyFn.snd q)) q
  let opFn : PolyFn := PolyFn.ite hasHead (PolyFn.const OneTTOp.idBit.encode)
    (PolyFn.const OneTTOp.constFalse.encode)
  refine ⟨PolyFn.fst q, opFn, fun x => ?_⟩
  rw [hq x]
  have hl := hlen x
  cases hu : unpairWord (q.fn x) with
  | none =>
      have hne : pairWord (fstWord (q.fn x)) (sndWord (q.fn x)) ≠ q.fn x := by
        intro heq; have := (pairWord_fst_snd_iff (q.fn x)).mp heq; simp [hu] at this
      have hdec : decodeWordList (q.fn x) = [] := by
        unfold decodeWordList
        cases hn : (q.fn x).length with
        | zero => rfl
        | succ m => simp [decodeWordListAux, hu]
      simp [opFn, hasHead, PolyFn.ite, PolyFn.eqW, PolyFn.pair, PolyFn.fst, PolyFn.snd,
        PolyFn.binary, PolyFn.unary, PolyFn.const, evalBinOp, evalUnaryOp, hne, hdec,
        OneTTOp.decode, OneTTOp.encode, OneTTOp.apply]
  | some p =>
      rcases p with ⟨w, rest⟩
      have hs := unpairWord_sound hu
      have hpos : 1 ≤ (q.fn x).length := by rw [hs, pairWord_length]; omega
      obtain ⟨m, hm⟩ : ∃ m, (q.fn x).length = m + 1 := ⟨(q.fn x).length - 1, by omega⟩
      have hdec : decodeWordList (q.fn x) = w :: decodeWordListAux m rest := by
        unfold decodeWordList; rw [hm]; simp [decodeWordListAux, hu]
      rw [hdec] at hl ⊢
      have hnil : decodeWordListAux m rest = [] := by
        cases h2 : decodeWordListAux m rest with
        | nil => rfl
        | cons _ _ => simp [h2] at hl
      rw [hnil]
      have hwf : pairWord (fstWord (q.fn x)) (sndWord (q.fn x)) = q.fn x :=
        (pairWord_fst_snd_iff (q.fn x)).mpr (by simp [hu])
      have hfst : fstWord (q.fn x) = w := by simp [fstWord, hu]
      have hwf' : pairWord w (sndWord (q.fn x)) = q.fn x := by rw [← hfst]; exact hwf
      simp [opFn, hasHead, PolyFn.ite, PolyFn.eqW, PolyFn.pair, PolyFn.fst, PolyFn.snd,
        PolyFn.binary, PolyFn.unary, PolyFn.const, evalBinOp, evalUnaryOp, hfst, hwf',
        OneTTOp.decode, OneTTOp.encode, OneTTOp.apply]

/-- Monotonicity of `PolyKDisjRed`: `k ≤ k' → (≤_{k-d}^p → ≤_{k'-d}^p)`. -/
theorem polyKDisj_mono {k k' : Nat} (hle : k ≤ k') {A B : Lang} (h : PolyKDisjRed k A B) :
    PolyKDisjRed k' A B := by
  rcases h with ⟨q, hl, hq⟩; exact ⟨q, fun x => le_trans (hl x) hle, hq⟩

/-- Monotonicity of `PolyKBttRed`: `k ≤ k' → (≤_{k-tt}^p → ≤_{k'-tt}^p)`. -/
theorem polyKBtt_mono {k k' : Nat} (hle : k ≤ k') {A B : Lang} (h : PolyKBttRed k A B) :
    PolyKBttRed k' A B := by
  rcases h with ⟨q, ev, hl, hev⟩; exact ⟨q, ev, fun x => le_trans (hl x) hle, hev⟩

/-- Inclusion `≤_{k-d}^p → ≤_d^p`. -/
theorem polyKDisj_to_disj {k : Nat} {A B : Lang} (h : PolyKDisjRed k A B) : PolyDisjRed A B := by
  rcases h with ⟨q, _, hq⟩; exact ⟨q, hq⟩

/-- Inclusion `≤_{k-tt}^p → ≤_{tt}^p`. -/
theorem polyKBtt_to_tt {k : Nat} {A B : Lang} (h : PolyKBttRed k A B) : PolyTTRed A B := by
  rcases h with ⟨q, ev, _, hev⟩; exact ⟨q, ev, hev⟩

/-- Inclusion `≤_{1-tt}^p → ≤_{1-tt}^p` (in `PolyKBttRed 1`, hence `≤_{2-tt}^p` and `≤_{tt}^p`). -/
theorem polyOneTT_to_kBtt1 {A B : Lang} (h : PolyOneTTRed A B) : PolyKBttRed 1 A B := by
  rcases h with ⟨q, op, hq⟩
  let qList : PolyFn := PolyFn.pair q (PolyFn.const [])
  let opAtX : PolyFn := op.comp (PolyFn.fst PolyFn.id)
  let bitAtX : PolyFn := PolyFn.unary .headBit (PolyFn.snd PolyFn.id) (PolyBound.const 1)
    (fun _ => by simp [unaryOpCost])
  let evalTT : PolyFn :=
    PolyFn.ite (PolyFn.eqW opAtX (PolyFn.const OneTTOp.constFalse.encode)) (PolyFn.const [false])
      (PolyFn.ite (PolyFn.eqW opAtX (PolyFn.const OneTTOp.constTrue.encode)) (PolyFn.const [true])
        (PolyFn.ite (PolyFn.eqW opAtX (PolyFn.const OneTTOp.idBit.encode)) bitAtX
          (PolyFn.ite bitAtX (PolyFn.const [false]) (PolyFn.const [true]))))
  refine ⟨qList, evalTT, fun x => ?_, fun x => ?_⟩
  · change (decodeWordList (pairWord (q.fn x) [])).length ≤ 1
    rw [show pairWord (q.fn x) [] = encodeWordList [q.fn x] from rfl, decodeWordList_encodeWordList]
    simp
  · rw [hq x]
    have hql : decodeWordList (qList.fn x) = [q.fn x] := by
      change decodeWordList (pairWord (q.fn x) []) = [q.fn x]
      rw [show pairWord (q.fn x) [] = encodeWordList [q.fn x] from rfl, decodeWordList_encodeWordList]
    rw [hql]
    have hop_eq : opAtX.fn (pairWord x [B (q.fn x)]) = op.fn x := by
      simp [opAtX, PolyFn.comp, PolyFn.fst, PolyFn.unary, PolyFn.id, evalUnaryOp]
    have hbit_eq : bitAtX.fn (pairWord x [B (q.fn x)]) = [B (q.fn x)] := by
      simp [bitAtX, PolyFn.snd, PolyFn.unary, PolyFn.id, evalUnaryOp]
    cases hval : op.fn x with
    | nil =>
        simp [evalTT, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.const, evalBinOp,
          hop_eq, hbit_eq, hval, OneTTOp.decode, OneTTOp.encode, OneTTOp.apply]
        cases B (q.fn x) <;> rfl
    | cons b₁ rest₁ =>
        cases rest₁ with
        | nil =>
            simp [evalTT, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.const, evalBinOp,
              hop_eq, hbit_eq, hval, OneTTOp.decode, OneTTOp.encode, OneTTOp.apply]
            cases B (q.fn x) <;> rfl
        | cons b₂ rest₂ =>
            cases rest₂ with
            | nil =>
                simp only [List.map_cons, List.map_nil, evalTT, PolyFn.ite, PolyFn.eqW,
                  PolyFn.binary, PolyFn.const, evalBinOp, hop_eq, hbit_eq, hval, headBool,
                  OneTTOp.decode, OneTTOp.encode, OneTTOp.apply]
                cases b₁ <;> cases b₂ <;> cases B (q.fn x) <;> rfl
            | cons b₃ rest₃ =>
                simp [evalTT, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.const, evalBinOp,
                  hop_eq, hbit_eq, hval, OneTTOp.decode, OneTTOp.encode, OneTTOp.apply]
                cases B (q.fn x) <;> rfl

/-- `PolyFn` deciding whether any bit in `sndWord u` is `true` (`(sndWord u).any id`). -/
def anyBitSndFn : PolyFn where
  prog :=
    .fstE (.loopNat (.lenE (.sndE (.var 0))) (.pairE (.const [false]) (.sndE (.var 0)))
      (.ite (.headBit (.sndE (.var 0)))
        (.pairE (.const [true]) (.tailW (.sndE (.var 0))))
        (.pairE (.fstE (.var 0)) (.tailW (.sndE (.var 0))))))
  oracleFree := by simp [WordProg.OracleFree]
  closed := by simp [WordProg.ClosedAt]
  bound := PolyBound.mk 40 2
  fn := fun u => [(sndWord u).any id]
  sound := fun u => by
    let bs := sndWord u
    have hbs_le : bs.length ≤ u.length := sndWord_length_le u
    have hsnd : EvalAt emptyOracle (.sndE (.var 0)) [u] bs 3 := by
      simpa [evalUnaryOp, unaryOpCost, bs] using
        evalAt_unary (op := .sndW) (evalAt_var emptyOracle 0 [u])
    have hlen : EvalAt emptyOracle (.lenE (.sndE (.var 0))) [u] (natToBits bs.length) (bs.length + 5) := by
      simpa [evalUnaryOp] using (evalAt_unary (op := .lenNat) hsnd).mono (by simp [unaryOpCost]; omega)
    have hinit : EvalAt emptyOracle (.pairE (.const [false]) (.sndE (.var 0))) [u]
        (pairWord [false] bs) (bs.length + 10) := by
      have h := evalAt_binary (op := .pairW) (evalAt_const emptyOracle [false] [u]) hsnd
      simp only [evalBinOp, binOpCost, List.length_singleton] at h
      exact h.mono (by omega)
    let st : Nat → Word := fun j => pairWord [(bs.take j).any id] (bs.drop j)
    have hst0 : st 0 = pairWord [false] bs := by simp [st]
    have hstep : ∀ j < bs.length,
        EvalAt emptyOracle
          (.ite (.headBit (.sndE (.var 0)))
            (.pairE (.const [true]) (.tailW (.sndE (.var 0))))
            (.pairE (.fstE (.var 0)) (.tailW (.sndE (.var 0)))))
          [st j, natToBits j, u] (st (j + 1)) (bs.length + 25) := fun j hj => by
      let env := [st j, natToBits j, u]
      have hrem_len : (bs.drop j).length ≤ bs.length := by simp
      have hdrop_cons : bs.drop j = bs[j] :: bs.drop (j + 1) := List.drop_eq_getElem_cons hj
      have htake_succ : bs.take (j + 1) = bs.take j ++ [bs[j]] := List.take_succ_eq_append_getElem hj
      have hs0 : EvalAt emptyOracle (.sndE (.var 0)) env (bs.drop j) 3 := by
        simpa [evalUnaryOp, unaryOpCost, env, st] using
          evalAt_unary (op := .sndW) (evalAt_var emptyOracle 0 env)
      have hhd : EvalAt emptyOracle (.headBit (.sndE (.var 0))) env [bs[j]] 5 := by
        have h := evalAt_unary (op := .headBit) hs0
        rw [hdrop_cons] at h; simpa [evalUnaryOp, unaryOpCost] using h
      have htl : EvalAt emptyOracle (.tailW (.sndE (.var 0))) env (bs.drop (j + 1)) 5 := by
        have h := evalAt_unary (op := .tailW) hs0
        rw [hdrop_cons] at h; simpa [evalUnaryOp, unaryOpCost] using h
      have htl_len : (bs.drop (j + 1)).length ≤ bs.length := by simp
      cases hbj : bs[j] with
      | true =>
          have ht := evalAt_binary (op := .pairW) (evalAt_const emptyOracle [true] env) htl
          simp only [evalBinOp, binOpCost, List.length_singleton] at ht
          have hite := evalAt_ite (fE := .pairE (.fstE (.var 0)) (.tailW (.sndE (.var 0))))
            hhd (by simpa [hbj] using ht)
          have hst_eq : st (j + 1) = pairWord [true] (bs.drop (j + 1)) := by
            simp [st, htake_succ, hbj]
          rw [hst_eq]; exact hite.mono (by omega)
      | false =>
          have hf0 : EvalAt emptyOracle (.fstE (.var 0)) env [(bs.take j).any id] 3 := by
            simpa [evalUnaryOp, unaryOpCost, env, st] using
              evalAt_unary (op := .fstW) (evalAt_var emptyOracle 0 env)
          have hf := evalAt_binary (op := .pairW) hf0 htl
          simp only [evalBinOp, binOpCost, List.length_singleton] at hf
          have hite := evalAt_ite (t := .pairE (.const [true]) (.tailW (.sndE (.var 0))))
            hhd (by simpa [hbj] using hf)
          have hst_eq : st (j + 1) = pairWord [(bs.take j).any id] (bs.drop (j + 1)) := by
            simp [st, htake_succ, hbj]
          rw [hst_eq]; exact hite.mono (by omega)
    have hloop := evalAt_loopNat st hlen (by rw [hst0]; exact hinit)
      (by simpa [bitsToNat_natToBits] using hstep)
    simp only [bitsToNat_natToBits, st, List.take_length, List.drop_length] at hloop
    have hfst := evalAt_unary (op := .fstW) hloop
    simp only [evalUnaryOp, unaryOpCost, fstWord_pairWord] at hfst
    apply hfst.mono
    simp only [PolyBound.eval]
    nlinarith

/-- Inclusion `≤_d^p → ≤_{tt}^p`. -/
theorem polyDisj_to_tt {A B : Lang} (h : PolyDisjRed A B) : PolyTTRed A B := by
  rcases h with ⟨q, hq⟩
  refine ⟨q, anyBitSndFn, fun x => ?_⟩
  rw [hq x]
  simp [anyBitSndFn, List.any_map]

/-- Inclusion `≤_{k-d}^p → ≤_{k-tt}^p`. -/
theorem polyKDisj_to_kBtt {k : Nat} {A B : Lang} (h : PolyKDisjRed k A B) : PolyKBttRed k A B := by
  rcases h with ⟨q, hlen, hq⟩
  refine ⟨q, anyBitSndFn, hlen, fun x => ?_⟩
  rw [hq x]; simp [anyBitSndFn, List.any_map]

private def peelOracle (B : Lang) : Nat → Word → Word × Word
  | 0, rem => (rem, [])
  | j + 1, rem =>
      let (r, ans) := peelOracle B j rem
      match unpairWord r with
      | some (w, rest) => (rest, ans ++ [B w])
      | none => (r, ans)

private theorem peelOracle_succ_front (B : Lang) : ∀ t rem,
    peelOracle B (t + 1) rem =
      match unpairWord rem with
      | some (w, rest) => ((peelOracle B t rest).1, B w :: (peelOracle B t rest).2)
      | none => (rem, []) := by
  intro t; induction t with
  | zero => intro rem; simp only [peelOracle]; cases unpairWord rem <;> rfl
  | succ t iht =>
      intro rem
      change (let p := peelOracle B (t + 1) rem; match unpairWord p.1 with
        | some (w, rest) => (rest, p.2 ++ [B w]) | none => p) = _
      rw [iht rem]
      cases hu : unpairWord rem with
      | none => simp [hu]
      | some p =>
          rcases p with ⟨w, rest⟩; dsimp only
          cases hu2 : unpairWord (peelOracle B t rest).1 <;> simp [peelOracle, hu2]

private theorem peelOracle_dec (B : Lang) : ∀ m r, (peelOracle B m r).2 = (decodeWordListAux m r).map B := by
  intro m; induction m with
  | zero => intro r; simp [peelOracle, decodeWordListAux]
  | succ m ih =>
      intro r; rw [peelOracle_succ_front]
      cases hu : unpairWord r with
      | none => simp [decodeWordListAux, hu]
      | some p => rcases p with ⟨w, rest⟩; simp [decodeWordListAux, hu, ih rest]

/-- Inclusion `≤_{tt}^p → ≤_T^p`: evaluates all truth-table queries sequentially via `oracleQuery`
inside a counted loop and feeds the answer vector to `evalTT`. -/
theorem polyTT_to_turing {A B : Lang} (h : PolyTTRed A B) : PolyTuringRed A B := by
  rcases h with ⟨q, ev, hev⟩
  let stepE : WordProg :=
    .ite (.eqE (.pairE (.fstE (.fstE (.var 0))) (.sndE (.fstE (.var 0)))) (.fstE (.var 0)))
      (.pairE (.sndE (.fstE (.var 0)))
        (.appendE (.sndE (.var 0)) (.oracleQuery (.fstE (.fstE (.var 0))))))
      (.var 0)
  let mainP : WordProg :=
    .letE (.pairE (.var 0)
        (.sndE (.letE q.prog (.loopNat (.lenE (.var 0)) (.pairE (.var 0) (.const [])) stepE))))
      ev.prog
  have hcl_step : stepE.ClosedAt 4 := by simp [stepE, WordProg.ClosedAt]
  have hcl_main : mainP.ClosedAt 1 :=
    ⟨⟨Nat.zero_lt_one, ⟨q.closed, ⟨Nat.zero_lt_two, ⟨Nat.zero_lt_two, trivial⟩, hcl_step⟩⟩⟩,
     WordProg.closedAt_mono (by decide) ev.closed⟩
  let Q := q.outBound
  let loopB : PolyBound := (PolyBound.mk 40 0).mul ((Q.add (PolyBound.const 2)).mul (Q.add (PolyBound.const 2)))
  let argLenB : PolyBound := ((PolyBound.linear 2).add Q).add (PolyBound.const 2)
  let totB : PolyBound := (((q.bound.add loopB).add (ev.bound.comp argLenB)).add
    ((PolyBound.linear 4).add (PolyBound.const 64)))
  refine ⟨mainP, totB, hcl_main, fun x => ?_⟩
  let ws := q.fn x
  have hws_le : ws.length ≤ Q.eval x.length := q.length_le_outBound x
  have hqB : EvalAt B q.prog [x] ws (q.bound.eval x.length) := by
    rcases q.sound x with ⟨rq, hrq, hvq⟩
    exact ⟨rq, (evalWP_oracleFree _ B emptyOracle q.prog [x] q.oracleFree).trans hrq, hvq⟩
  have hpeel_len : ∀ j, (peelOracle B j ws).1.length ≤ ws.length ∧ (peelOracle B j ws).2.length ≤ j := by
    intro j; induction j with
    | zero => simp [peelOracle]
    | succ j ih =>
        dsimp only [peelOracle]
        cases hu : unpairWord (peelOracle B j ws).1 with
        | none => dsimp only; exact ⟨ih.1, by omega⟩
        | some p =>
            rcases p with ⟨w, rest⟩
            dsimp only
            have hlt := sndWord_length_lt_of_unpair hu
            exact ⟨by omega, by simp; omega⟩
  let st : Nat → Word := fun j => pairWord (peelOracle B j ws).1 (peelOracle B j ws).2
  have hst0 : st 0 = pairWord ws [] := rfl
  have hlenW : EvalAt B (.lenE (.var 0)) [ws, x] (natToBits ws.length) (ws.length + 3) := by
    simpa [evalUnaryOp] using (evalAt_unary (op := .lenNat) (evalAt_var B 0 [ws, x])).mono
      (by simp [unaryOpCost]; omega)
  have hinitW : EvalAt B (.pairE (.var 0) (.const [])) [ws, x] (pairWord ws []) (2 * ws.length + 5) := by
    have h := evalAt_binary (op := .pairW) (evalAt_var B 0 [ws, x]) (evalAt_const B [] [ws, x])
    simp only [evalBinOp, binOpCost, List.getD_cons_zero, List.length_nil] at h
    exact h.mono (by omega)
  have hstepW : ∀ j < ws.length,
      EvalAt B stepE [st j, natToBits j, ws, x] (st (j + 1)) (10 * ws.length + 40) := fun j hj => by
    let env := [st j, natToBits j, ws, x]
    let r := (peelOracle B j ws).1; let ans := (peelOracle B j ws).2
    have hr_le : r.length ≤ ws.length := (hpeel_len j).1
    have hans_le : ans.length ≤ ws.length := le_trans (hpeel_len j).2 (le_of_lt hj)
    have hf0 : EvalAt B (.fstE (.var 0)) env r 3 := by
      simpa [evalUnaryOp, unaryOpCost, env, st, r] using evalAt_unary (op := .fstW) (evalAt_var B 0 env)
    have hs0 : EvalAt B (.sndE (.var 0)) env ans 3 := by
      simpa [evalUnaryOp, unaryOpCost, env, st, ans] using evalAt_unary (op := .sndW) (evalAt_var B 0 env)
    have hff : EvalAt B (.fstE (.fstE (.var 0))) env (fstWord r) 5 := by
      simpa [evalUnaryOp, unaryOpCost] using evalAt_unary (op := .fstW) hf0
    have hsf : EvalAt B (.sndE (.fstE (.var 0))) env (sndWord r) 5 := by
      simpa [evalUnaryOp, unaryOpCost] using evalAt_unary (op := .sndW) hf0
    have hcond := evalAt_binary (op := .eqWord) (evalAt_binary (op := .pairW) hff hsf) hf0
    have hfr := fstWord_length_le r; have hsr := sndWord_length_le r
    have hcond' : EvalAt B (.eqE (.pairE (.fstE (.fstE (.var 0))) (.sndE (.fstE (.var 0)))) (.fstE (.var 0)))
        env [pairWord (fstWord r) (sndWord r) == r] (3 * ws.length + 18) := by
      simp only [evalBinOp] at hcond
      exact hcond.mono (by simp only [binOpCost]; omega)
    cases hu : unpairWord r with
    | none =>
        have hne : (pairWord (fstWord r) (sndWord r) == r) = false := beq_false_of_ne (fun heq => by
          have := (pairWord_fst_snd_iff r).mp heq; simp [hu] at this)
        have hite := evalAt_ite (t := .pairE (.sndE (.fstE (.var 0)))
            (.appendE (.sndE (.var 0)) (.oracleQuery (.fstE (.fstE (.var 0))))))
          (fE := .var 0) hcond' (by simpa [hne] using evalAt_var B 0 env)
        have hst_eq : st (j + 1) = st j := by simp [st, peelOracle, r, hu]
        rw [hst_eq]; simpa [stepE, env] using hite.mono (by omega)
    | some p =>
        rcases p with ⟨w, rest⟩
        have hwf : pairWord (fstWord r) (sndWord r) = r :=
          (pairWord_fst_snd_iff r).mpr (by simp [hu])
        have hfw : fstWord r = w := by simp [fstWord, hu]
        have hsw : sndWord r = rest := by simp [sndWord, hu]
        have hrest_le : rest.length ≤ ws.length := by have := sndWord_length_lt_of_unpair hu; omega
        have hqE := evalAt_oracleQuery hff
        have happ := evalAt_binary (op := .appendW) hs0 hqE
        have hpr := evalAt_binary (op := .pairW) hsf happ
        simp only [evalBinOp, hfw, hsw] at hpr
        have hpr' : EvalAt B (.pairE (.sndE (.fstE (.var 0)))
            (.appendE (.sndE (.var 0)) (.oracleQuery (.fstE (.fstE (.var 0))))))
            env (pairWord rest (ans ++ [B w])) (6 * ws.length + 20) :=
          hpr.mono (by simp only [binOpCost, List.length_append, List.length_singleton]; omega)
        have hite := evalAt_ite (fE := .var 0) hcond' (by simpa [hwf] using hpr')
        have hst_eq : st (j + 1) = pairWord rest (ans ++ [B w]) := by simp [st, peelOracle, r, ans, hu]
        rw [hst_eq]; simpa [stepE] using hite.mono (by omega)
  have hloop := evalAt_loopNat st hlenW (by rw [hst0]; exact hinitW)
    (by simpa [bitsToNat_natToBits] using hstepW)
  simp only [bitsToNat_natToBits] at hloop
  have hletQ := evalAt_letE hqB hloop
  have hsndQ := evalAt_unary (op := .sndW) hletQ
  have hans_eq : sndWord (st ws.length) = (decodeWordList ws).map B := by
    simp [st, peelOracle_dec, decodeWordList]
  simp only [evalUnaryOp, unaryOpCost, hans_eq] at hsndQ
  have hpairArg := evalAt_binary (op := .pairW) (evalAt_var B 0 [x]) hsndQ
  have hmap_len : ((decodeWordList ws).map B).length ≤ ws.length := by
    simp [decodeWordList_length_le]
  let arg := pairWord x ((decodeWordList ws).map B)
  have harg_le : arg.length ≤ argLenB.eval x.length := by
    have ha1 := PolyBound.eval_add_le (PolyBound.linear 2) Q x.length
    have ha2 := PolyBound.eval_add_le ((PolyBound.linear 2).add Q) (PolyBound.const 2) x.length
    rw [PolyBound.eval_linear] at ha1; rw [PolyBound.eval_const] at ha2
    simp only [arg, argLenB, pairWord_length]; omega
  have hevB : EvalAt B ev.prog [arg, x] (ev.fn arg) (ev.bound.eval arg.length) := by
    rcases ev.sound arg with ⟨re, hre, hve⟩
    refine ⟨re, ?_, hve⟩
    have h1 := evalWP_closedAt (ev.bound.eval arg.length) B ev.prog [arg] [x] ev.closed
    rw [show [arg, x] = [arg] ++ [x] from rfl, h1]
    exact (evalWP_oracleFree _ B emptyOracle ev.prog [arg] ev.oracleFree).trans hre
  have hmain := evalAt_letE hpairArg hevB
  refine ⟨ev.fn arg, hmain.mono ?_, (hev x).symm⟩
  -- Polynomial domination of total step count:
  have hloop_dom : ws.length + (ws.length + 3 + (2 * ws.length + 5) +
      ws.length * (10 * ws.length + 40 + 1) + 1 + 1 + 1) ≤ loopB.eval x.length := by
    have hq2 := PolyBound.eval_add_le Q (PolyBound.const 2) x.length
    rw [PolyBound.eval_const] at hq2
    have hmul1 := PolyBound.eval_mul (Q.add (PolyBound.const 2)) (Q.add (PolyBound.const 2)) x.length
    have hmul2 := PolyBound.eval_mul (PolyBound.mk 40 0)
      ((Q.add (PolyBound.const 2)).mul (Q.add (PolyBound.const 2))) x.length
    have hc40 : (PolyBound.mk 40 0).eval x.length = 40 := by simp [PolyBound.eval]
    change _ ≤ ((PolyBound.mk 40 0).mul ((Q.add (PolyBound.const 2)).mul (Q.add (PolyBound.const 2)))).eval x.length
    rw [hmul2, hc40, hmul1]; nlinarith
  have hev_dom : ev.bound.eval arg.length ≤ (ev.bound.comp argLenB).eval x.length :=
    le_trans (PolyBound.eval_mono ev.bound harg_le) (PolyBound.eval_comp_le ev.bound argLenB x.length)
  have ha1 := PolyBound.eval_add_le q.bound loopB x.length
  have ha2 := PolyBound.eval_add_le (q.bound.add loopB) (ev.bound.comp argLenB) x.length
  have ha3 := PolyBound.eval_add_le (PolyBound.linear 4) (PolyBound.const 64) x.length
  have ha4 := PolyBound.eval_add_le ((q.bound.add loopB).add (ev.bound.comp argLenB))
    ((PolyBound.linear 4).add (PolyBound.const 64)) x.length
  rw [PolyBound.eval_linear] at ha3; rw [PolyBound.eval_const] at ha3
  simp only [binOpCost, List.getD_cons_zero]
  change _ ≤ (((q.bound.add loopB).add (ev.bound.comp argLenB)).add
    ((PolyBound.linear 4).add (PolyBound.const 64))).eval x.length
  omega

/-- `univNEXP` (`= univNE`) is `≤_m^p`-complete for `InNEXP`. -/
theorem univNEXP_manyOne_complete_inNEXP : IsCompleteFor InNEXP PolyManyOneRed univNEXP := by
  refine ⟨univNEXP_inNEXP, fun L hL => ?_⟩
  rcases hL with ⟨V, bw, bt, hV⟩
  let codeW := natToBits (encodeWordProg V.verifier)
  let f : PolyFn := PolyFn.pair (PolyFn.const codeW)
    (PolyFn.pair PolyFn.id (PolyFn.pair (PolyFn.repTruePoly bw) (PolyFn.repTruePoly bt)))
  refine ⟨f, fun x => Bool.eq_iff_iff.mpr ?_⟩
  rw [hV x, univNE_eq_true_iff]
  constructor
  · intro ⟨w, hw, r, hr, hhb⟩
    refine ⟨codeW, x, List.replicate (bw.eval x.length) true,
      List.replicate (bt.eval x.length) true, rfl, w, by simpa using hw, r, ?_, hhb⟩
    simpa [codeW] using hr
  · intro ⟨c', x', pw', pt', heq, w, hw, r, hr, hhb⟩
    change pairWord codeW (pairWord x (pairWord (List.replicate (bw.eval x.length) true)
      (List.replicate (bt.eval x.length) true))) = pairWord c' (pairWord x' (pairWord pw' pt')) at heq
    obtain ⟨rfl, h1⟩ := pairWord_inj heq
    obtain ⟨rfl, h2⟩ := pairWord_inj h1
    obtain ⟨rfl, rfl⟩ := pairWord_inj h2
    simp only [codeW, bitsToNat_natToBits, decodeWordProg_encodeWordProg, List.length_replicate] at hw hr
    exact ⟨w, hw, r, hr, hhb⟩

/-- `univNE` is `≤_m^p`-complete for `InNE`. -/
theorem univNE_manyOne_complete_inNE : IsCompleteFor InNE PolyManyOneRed univNE :=
  ⟨univNE_inNE, fun _ hL => univNEXP_manyOne_complete_inNEXP.2 _ (inNE_subset_inNEXP hL)⟩

/-- Padding hardness transfer: for any reducibility `Red` closed under pre-composition with
`≤_m^p`, `InNE`-hardness and `InNEXP`-hardness are equivalent. -/
theorem hardFor_inNE_iff_hardFor_inNEXP {Red : Lang → Lang → Prop}
    (hcomp : ∀ {L₁ L₂ L₃}, PolyManyOneRed L₁ L₂ → Red L₂ L₃ → Red L₁ L₃) (A : Lang) :
    IsHardFor InNE Red A ↔ IsHardFor InNEXP Red A :=
  ⟨fun hNE L hL => hcomp (univNEXP_manyOne_complete_inNEXP.2 L hL) (hNE univNE univNE_inNE),
   fun hNEXP L hL => hNEXP L (inNE_subset_inNEXP hL)⟩

/-! ## Section 3: Flagship Theorem 1 — `1-tt`-Completeness Collapses to `m`-Completeness -/

/-- Every `≤_{1-tt}^p`-hard language for `InNE` (or `InNEXP`) is nontrivial. -/
theorem oneTT_hard_inNE_nontrivial {A : Lang} (hA : IsHardFor InNE PolyOneTTRed A) :
    (∃ w₀ : Word, A w₀ = false) ∧ (∃ w₁ : Word, A w₁ = true) := by
  obtain ⟨q, op, hred⟩ := hA diagNE diagNE_inNE
  constructor
  · by_contra hall; push Not at hall
    have hT : ∀ w, A w = true := fun w => Bool.eq_true_of_not_eq_false (hall w)
    have hP : InP diagNE := by
      let decFn : PolyFn :=
        PolyFn.ite (PolyFn.eqW op (PolyFn.const OneTTOp.constTrue.encode)) (PolyFn.const [true])
          (PolyFn.ite (PolyFn.eqW op (PolyFn.const OneTTOp.idBit.encode)) (PolyFn.const [true])
            (PolyFn.const [false]))
      refine ⟨decFn, fun x => ?_⟩
      rw [hred x, hT (q.fn x)]
      cases hval : op.fn x with
      | nil => simp [decFn, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.const, evalBinOp,
          hval, OneTTOp.decode, OneTTOp.encode, OneTTOp.apply]
      | cons b₁ r₁ =>
          cases r₁ with
          | nil => simp [decFn, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.const, evalBinOp,
              hval, OneTTOp.decode, OneTTOp.encode, OneTTOp.apply]
          | cons b₂ r₂ =>
              cases r₂ with
              | nil => cases b₁ <;> cases b₂ <;>
                  simp [decFn, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.const, evalBinOp,
                    hval, OneTTOp.decode, OneTTOp.encode, OneTTOp.apply]
              | cons _ _ => simp [decFn, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.const,
                  evalBinOp, hval, OneTTOp.decode, OneTTOp.encode, OneTTOp.apply]
    exact diagNE_not_inP hP
  · by_contra hall; push Not at hall
    have hF : ∀ w, A w = false := fun w => Bool.eq_false_iff.mpr (hall w)
    have hP : InP diagNE := by
      let decFn : PolyFn :=
        PolyFn.ite (PolyFn.eqW op (PolyFn.const OneTTOp.constFalse.encode)) (PolyFn.const [false])
          (PolyFn.ite (PolyFn.eqW op (PolyFn.const OneTTOp.idBit.encode)) (PolyFn.const [false])
            (PolyFn.const [true]))
      refine ⟨decFn, fun x => ?_⟩
      rw [hred x, hF (q.fn x)]
      cases hval : op.fn x with
      | nil => simp [decFn, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.const, evalBinOp,
          hval, OneTTOp.decode, OneTTOp.encode, OneTTOp.apply]
      | cons b₁ r₁ =>
          cases r₁ with
          | nil => simp [decFn, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.const, evalBinOp,
              hval, OneTTOp.decode, OneTTOp.encode, OneTTOp.apply]
          | cons b₂ r₂ =>
              cases r₂ with
              | nil => cases b₁ <;> cases b₂ <;>
                  simp [decFn, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.const, evalBinOp,
                    hval, OneTTOp.decode, OneTTOp.encode, OneTTOp.apply]
              | cons _ _ => simp [decFn, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.const,
                  evalBinOp, hval, OneTTOp.decode, OneTTOp.encode, OneTTOp.apply]
    exact diagNE_not_inP hP

/-- Closure of `InNEXP` under polynomial-time many-one preimage (`A ∈ InNEXP → A ∘ q ∈ InNEXP`). -/
theorem inNEXP_preimage_polyFn {A : Lang} (hA : InNEXP A) (q : PolyFn) :
    InNEXP (fun x => A (q.fn x)) := by
  have hg : PolyManyOneRed (fun x => A (q.fn x)) univNE :=
    polyManyOneRed_trans ⟨q, fun _ => rfl⟩ (univNEXP_manyOne_complete_inNEXP.2 A hA)
  rcases hg with ⟨g, hgx⟩
  rcases univNE_inNE with ⟨Vu, cw, ct, hVu⟩
  let gX := g.comp (PolyFn.fst PolyFn.id)
  let cwPad : PolyFn := (PolyFn.repTruePoly (PolyBound.linear cw)).comp gX
  let ctPad : PolyFn := (PolyFn.repTruePoly (PolyBound.linear ct)).comp gX
  let codeU := natToBits (encodeWordProg Vu.verifier)
  let ver : WordProg :=
    .ite (.leE (.lenE (.sndE (.var 0))) (.pow2E cwPad.prog))
      (simOrDefault (.const codeU) (.pairE gX.prog (.sndE (.var 0))) (.pow2E ctPad.prog) [false])
      (.const [false])
  have hof : ver.OracleFree :=
    ⟨⟨trivial, cwPad.oracleFree⟩, ⟨⟨trivial, ⟨gX.oracleFree, trivial⟩, ctPad.oracleFree⟩,
      trivial, trivial, trivial⟩, trivial⟩
  let bw' : PolyBound := (PolyBound.linear cw).comp g.outBound
  let Bsum : PolyBound :=
    ((((gX.bound.add cwPad.bound).add ctPad.bound).add
      ((PolyBound.linear (cw + ct + 4)).comp g.outBound)).add (PolyBound.linear 4)).add
      (PolyBound.const (codeU.length + 80))
  let btE : PolyBound :=
    ((PolyBound.const (Bsum.c + 2 * Bsum.d + 6)).mul (bw'.add (PolyBound.linear 4))).add
      (((PolyBound.linear ct).comp g.outBound).add (PolyBound.const 20))
  have hdet : ∀ (x w : Word), w.length ≤ 2 ^ (bw'.eval x.length) →
      EvalAt emptyOracle ver [pairWord x w]
        (if w.length ≤ 2 ^ (cw * ((g.fn x).length + 1)) then
          match evalWPFree (2 ^ (ct * ((g.fn x).length + 1))) Vu.verifier (pairWord (g.fn x) w) with
          | some rs => rs.val
          | none => [false]
        else [false])
        (2 ^ (btE.eval x.length)) := fun x w hw => by
    let u := pairWord x w
    have hgX_val : gX.fn u = g.fn x := by
      simp [gX, PolyFn.comp, PolyFn.fst, PolyFn.unary, PolyFn.id, evalUnaryOp, u]
    have hcw_val : (cwPad.fn u).length = cw * ((g.fn x).length + 1) := by
      simp [cwPad, PolyFn.comp, PolyFn.repTruePoly, hgX_val]
    have hct_val : (ctPad.fn u).length = ct * ((g.fn x).length + 1) := by
      simp [ctPad, PolyFn.comp, PolyFn.repTruePoly, hgX_val]
    have hsndW : EvalAt emptyOracle (.sndE (.var 0)) [u] w 3 := by
      simpa [evalUnaryOp, unaryOpCost, u] using
        evalAt_unary (op := .sndW) (evalAt_var emptyOracle 0 [u])
    have hlenW : EvalAt emptyOracle (.lenE (.sndE (.var 0))) [u] (natToBits w.length) (w.length + 5) := by
      simpa [evalUnaryOp] using (evalAt_unary (op := .lenNat) hsndW).mono (by simp [unaryOpCost]; omega)
    have hpowCW : EvalAt emptyOracle (.pow2E cwPad.prog) [u] (pow2Word (cwPad.fn u).length)
        (cwPad.bound.eval u.length + (cwPad.fn u).length + 3) := by
      simpa [evalUnaryOp] using (evalAt_unary (op := .pow2Bits) (cwPad.sound u)).mono
        (by simp [unaryOpCost]; omega)
    have hcond := evalAt_binary (op := .leNat) hlenW hpowCW
    have hnl := natToBits_length_le w.length
    have hwu : w.length ≤ u.length := by simp only [u, pairWord_length]; omega
    have hcond' : EvalAt emptyOracle (.leE (.lenE (.sndE (.var 0))) (.pow2E cwPad.prog)) [u]
        [decide (w.length ≤ 2 ^ (cw * ((g.fn x).length + 1)))]
        (cwPad.bound.eval u.length + 2 * (cw * ((g.fn x).length + 1)) + 2 * u.length + 20) := by
      simp only [evalBinOp, bitsToNat_natToBits, bitsToNat_pow2Word, hcw_val] at hcond
      exact hcond.mono (by simp only [binOpCost, pow2Word_length]; omega)
    have hgx_le : (g.fn x).length ≤ g.outBound.eval x.length := g.length_le_outBound x
    have hcw_le : cw * ((g.fn x).length + 1) ≤ bw'.eval x.length := by
      rw [← PolyBound.eval_linear]
      exact le_trans (PolyBound.eval_mono (PolyBound.linear cw) hgx_le)
        (PolyBound.eval_comp_le (PolyBound.linear cw) g.outBound x.length)
    have hct_le : ct * ((g.fn x).length + 1) ≤ ((PolyBound.linear ct).comp g.outBound).eval x.length := by
      rw [← PolyBound.eval_linear]
      exact le_trans (PolyBound.eval_mono (PolyBound.linear ct) hgx_le)
        (PolyBound.eval_comp_le (PolyBound.linear ct) g.outBound x.length)
    let E := (bw'.add (PolyBound.linear 4)).eval x.length
    have hu_pow : u.length ≤ 2 ^ E := by
      have hx : 2 * x.length + 1 ≤ 2 ^ (2 * (x.length + 1)) := by
        have := le_two_pow (x.length + 1)
        have h1 : 2 ^ (x.length + 2) ≤ 2 ^ (2 * (x.length + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.pow_succ] at h1; omega
      have hsum := two_pow_add_le (2 * (x.length + 1)) (bw'.eval x.length)
      have ha := PolyBound.eval_add_le bw' (PolyBound.linear 4) x.length
      rw [PolyBound.eval_linear] at ha
      have hmax : max (2 * (x.length + 1)) (bw'.eval x.length) + 1 ≤ E :=
        Nat.succ_le_of_lt (max_lt (by omega) (by omega))
      have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hmax
      simp only [u, pairWord_length]; omega
    have hB_dom : cwPad.bound.eval u.length + ctPad.bound.eval u.length + gX.bound.eval u.length +
        2 * (cw * ((g.fn x).length + 1)) + 2 * (ct * ((g.fn x).length + 1)) +
        2 * (g.fn x).length + 4 * u.length + codeU.length + 60 +
        2 ^ (ct * ((g.fn x).length + 1)) ≤ 2 ^ (btE.eval x.length) := by
      have hlin_gx : 2 * (cw * ((g.fn x).length + 1)) + 2 * (ct * ((g.fn x).length + 1)) +
          2 * (g.fn x).length ≤ 2 * (((PolyBound.linear (cw + ct + 4)).comp g.outBound).eval u.length) := by
        have h1 : (cw + ct + 4) * ((g.fn x).length + 1) ≤
            ((PolyBound.linear (cw + ct + 4)).comp g.outBound).eval x.length := by
          rw [← PolyBound.eval_linear]
          exact le_trans (PolyBound.eval_mono (PolyBound.linear (cw + ct + 4)) hgx_le)
            (PolyBound.eval_comp_le (PolyBound.linear (cw + ct + 4)) g.outBound x.length)
        have h2 : x.length ≤ u.length := by simp only [u, pairWord_length]; omega
        have h3 := PolyBound.eval_mono ((PolyBound.linear (cw + ct + 4)).comp g.outBound) h2
        nlinarith
      have hB_le : cwPad.bound.eval u.length + ctPad.bound.eval u.length + gX.bound.eval u.length +
          2 * (cw * ((g.fn x).length + 1)) + 2 * (ct * ((g.fn x).length + 1)) +
          2 * (g.fn x).length + 4 * u.length + codeU.length + 60 ≤ 4 * Bsum.eval u.length := by
        have ha1 := PolyBound.eval_add_le gX.bound cwPad.bound u.length
        have ha2 := PolyBound.eval_add_le (gX.bound.add cwPad.bound) ctPad.bound u.length
        have ha3 := PolyBound.eval_add_le ((gX.bound.add cwPad.bound).add ctPad.bound)
          ((PolyBound.linear (cw + ct + 4)).comp g.outBound) u.length
        have ha4 := PolyBound.eval_add_le
          (((gX.bound.add cwPad.bound).add ctPad.bound).add
            ((PolyBound.linear (cw + ct + 4)).comp g.outBound))
          (PolyBound.linear 4) u.length
        have ha5 := PolyBound.eval_add_le
          ((((gX.bound.add cwPad.bound).add ctPad.bound).add
            ((PolyBound.linear (cw + ct + 4)).comp g.outBound)).add (PolyBound.linear 4))
          (PolyBound.const (codeU.length + 80)) u.length
        rw [PolyBound.eval_linear] at ha4; rw [PolyBound.eval_const] at ha5
        dsimp only [Bsum]
        omega
      have hB_pow : 4 * Bsum.eval u.length ≤ 2 ^ (Bsum.c + Bsum.d * (E + 1) + 2) := by
        have h1 := polyBound_eval_le_two_pow_of_le_pow Bsum hu_pow
        have h2 : 4 * 2 ^ (Bsum.c + Bsum.d * (E + 1)) = 2 ^ (Bsum.c + Bsum.d * (E + 1) + 2) := by
          rw [Nat.pow_succ, Nat.pow_succ]; ring
        omega
      have hct_pow : 2 ^ (ct * ((g.fn x).length + 1)) ≤ 2 ^ (((PolyBound.linear ct).comp g.outBound).eval x.length) :=
        Nat.pow_le_pow_right (by decide) hct_le
      have hsum2 := two_pow_add_le (Bsum.c + Bsum.d * (E + 1) + 2)
        (((PolyBound.linear ct).comp g.outBound).eval x.length)
      have hbt_ge : max (Bsum.c + Bsum.d * (E + 1) + 2) (((PolyBound.linear ct).comp g.outBound).eval x.length) + 1 ≤
          btE.eval x.length := by
        have ha1 := PolyBound.eval_add_le
          ((PolyBound.const (Bsum.c + 2 * Bsum.d + 6)).mul (bw'.add (PolyBound.linear 4)))
          (((PolyBound.linear ct).comp g.outBound).add (PolyBound.const 20)) x.length
        have ha2 := PolyBound.eval_add_le ((PolyBound.linear ct).comp g.outBound) (PolyBound.const 20) x.length
        have hm := PolyBound.eval_mul (PolyBound.const (Bsum.c + 2 * Bsum.d + 6))
          (bw'.add (PolyBound.linear 4)) x.length
        rw [PolyBound.eval_const] at ha2 hm
        have hE_pos : 1 ≤ E := by
          have := PolyBound.eval_add_le bw' (PolyBound.linear 4) x.length
          rw [PolyBound.eval_linear] at this; omega
        dsimp only [btE, E] at ha1 hm ⊢
        apply Nat.succ_le_of_lt; apply max_lt <;> nlinarith
      have hpow_fin := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hbt_ge
      omega
    have hposCT : 0 < 2 ^ (ct * ((g.fn x).length + 1)) := Nat.two_pow_pos _
    by_cases hlen : w.length ≤ 2 ^ (cw * ((g.fn x).length + 1))
    · have hgX_ev : EvalAt emptyOracle gX.prog [u] (g.fn x) (gX.bound.eval u.length) := by
        rw [← hgX_val]; exact gX.sound u
      have hpairG := evalAt_binary (op := .pairW) hgX_ev hsndW
      have hpowCT : EvalAt emptyOracle (.pow2E ctPad.prog) [u] (pow2Word (ctPad.fn u).length)
          (ctPad.bound.eval u.length + (ctPad.fn u).length + 3) := by
        simpa [evalUnaryOp] using (evalAt_unary (op := .pow2Bits) (ctPad.sound u)).mono
          (by simp [unaryOpCost]; omega)
      have hsim := evalAt_simOrDefault [false] (evalAt_const emptyOracle codeU [u]) hpairG hpowCT
      have hcode_dec : decodeWordProg (bitsToNat codeU) = Vu.verifier := by simp [codeU]
      simp only [evalBinOp, binOpCost, hcode_dec, bitsToNat_pow2Word, hct_val,
        List.length_singleton] at hsim
      have hite := evalAt_ite (fE := .const [false]) hcond' (by simpa [hlen] using hsim)
      cases hres : evalWP (2 ^ (ct * ((g.fn x).length + 1))) emptyOracle Vu.verifier [pairWord (g.fn x) w] with
      | none => simpa [ver, hlen, evalWPFree, u, hres] using hite.mono (le_trans (by omega) hB_dom)
      | some rs => simpa [ver, hlen, evalWPFree, u, hres] using hite.mono (le_trans (by omega) hB_dom)
    · have hcF : EvalAt emptyOracle (.const [false]) [u] [false] 2 := evalAt_const emptyOracle [false] [u]
      have hite := evalAt_ite (t := simOrDefault (.const codeU) (.pairE gX.prog (.sndE (.var 0)))
          (.pow2E ctPad.prog) [false]) hcond' (by simpa [hlen] using hcF)
      simpa [ver, hlen] using hite.mono (le_trans (by omega) hB_dom)
  refine ⟨⟨ver, hof⟩, bw', btE, fun x => ?_⟩
  rw [hgx x, hVu (g.fn x)]
  constructor
  · intro ⟨w, hw, rs, hrs, hhb⟩
    have hcw_le : cw * ((g.fn x).length + 1) ≤ bw'.eval x.length := by
      rw [← PolyBound.eval_linear]
      exact le_trans (PolyBound.eval_mono (PolyBound.linear cw) (g.length_le_outBound x))
        (PolyBound.eval_comp_le (PolyBound.linear cw) g.outBound x.length)
    have hw' : w.length ≤ 2 ^ (bw'.eval x.length) := le_trans hw (Nat.pow_le_pow_right (by decide) hcw_le)
    rcases hdet x w hw' with ⟨r, hr, hrv⟩
    refine ⟨w, hw', r, hr, ?_⟩
    simp only [hrv, hw, ↓reduceIte, hrs]; exact hhb
  · intro ⟨w, hw', r, hr, hhb⟩
    rcases hdet x w hw' with ⟨r', hr', hrv⟩
    have hreq : r = r' := Option.some.inj (hr.symm.trans hr')
    rw [hreq, hrv] at hhb
    by_cases hw : w.length ≤ 2 ^ (cw * ((g.fn x).length + 1))
    · simp only [hw, ↓reduceIte] at hhb
      cases hrs : evalWPFree (2 ^ (ct * ((g.fn x).length + 1))) Vu.verifier (pairWord (g.fn x) w) with
      | none => simp [hrs] at hhb
      | some rs => rw [hrs] at hhb; exact ⟨w, hw, rs, hrs, hhb⟩
    · simp [hw] at hhb

/-- Closure of `InNEXP` under polynomial-time conditional branching (`if c x then L₁ x else L₂ x`). -/
theorem inNEXP_ite_polyFn (c : PolyFn) {L₁ L₂ : Lang} (h₁ : InNEXP L₁) (h₂ : InNEXP L₂) :
    InNEXP (fun x => if headBool (c.fn x) then L₁ x else L₂ x) := by
  obtain ⟨g₁, hg₁⟩ := univNEXP_manyOne_complete_inNEXP.2 L₁ h₁
  obtain ⟨g₂, hg₂⟩ := univNEXP_manyOne_complete_inNEXP.2 L₂ h₂
  have heq : (fun x => if headBool (c.fn x) then L₁ x else L₂ x) =
      (fun x => univNEXP ((PolyFn.ite c g₁ g₂).fn x)) := by
    funext x; simp only [PolyFn.ite]
    split_ifs <;> [exact hg₁ x; exact hg₂ x]
  rw [heq]; exact inNEXP_preimage_polyFn univNEXP_inNEXP (PolyFn.ite c g₁ g₂)

/-- Repeated padding word: `m` copies of `(true :: y)`, having exact length `m * (y.length + 1)`. -/
def repPadWord : Nat → Word → Word
  | 0, _ => []
  | m + 1, y => repPadWord m y ++ (true :: y)

/-- Exact length of `repPadWord m y`. -/
@[simp] theorem repPadWord_length (m : Nat) (y : Word) :
    (repPadWord m y).length = m * (y.length + 1) := by
  induction m with
  | zero => simp [repPadWord]
  | succ m ih => simp [repPadWord, ih, Nat.succ_mul]

/-- Program computing `repPadWord u.length y` when `y` is at `var 0` and `unitE` produces `u`. -/
def repPadTopE (unitE : WordProg) : WordProg :=
  .loopNat (.lenE unitE) (.const []) (.appendE (.var 0) (.appendE (.const [true]) (.var 2)))

/-- Program computing `repPadWord k a` when `a` is at `var 0`. -/
def repPadConstTopE (k : Nat) : WordProg :=
  .loopNat (.const (natToBits k)) (.const [])
    (.appendE (.var 0) (.appendE (.const [true]) (.var 2)))

/-- Evaluation rule for the repeated-padding loop computing `repPadWord m y` from a counter `cE`. -/
theorem evalAt_repPad_loop {O : Lang} {cE : WordProg} {y : Word} {rest : List Word}
    {m cC : Nat} (hc : EvalAt O cE (y :: rest) (natToBits m) cC) :
    EvalAt O (.loopNat cE (.const []) (.appendE (.var 0) (.appendE (.const [true]) (.var 2))))
      (y :: rest) (repPadWord m y) (cC + m * ((m + 2) * (y.length + 1) + 12) + 4) := by
  have hinit : EvalAt O (.const []) (y :: rest) [] 1 := evalAt_const O [] (y :: rest)
  have hstep : ∀ j < m,
      EvalAt O (.appendE (.var 0) (.appendE (.const [true]) (.var 2)))
        [repPadWord j y, natToBits j, y] (repPadWord (j + 1) y) ((m + 2) * (y.length + 1) + 11) := by
    intro j hj
    have h1 := evalAt_binary (op := .appendW) (evalAt_const O [true] [repPadWord j y, natToBits j, y])
      (evalAt_var O 2 [repPadWord j y, natToBits j, y])
    have h2 := evalAt_binary (op := .appendW) (evalAt_var O 0 [repPadWord j y, natToBits j, y]) h1
    simp only [evalBinOp, binOpCost, List.getD_cons_zero, List.getD_cons_succ, List.cons_append,
      List.nil_append, List.length_cons, List.length_nil, repPadWord_length] at h2
    exact h2.mono (by nlinarith)
  have hstep' : ∀ j < m,
      EvalAt O (.appendE (.var 0) (.appendE (.const [true]) (.var 2)))
        (repPadWord j y :: natToBits j :: y :: rest) (repPadWord (j + 1) y)
        ((m + 2) * (y.length + 1) + 11) := fun j hj => by
    have hcl : (WordProg.appendE (.var 0) (.appendE (.const [true]) (.var 2))).ClosedAt 3 := by
      simp [WordProg.ClosedAt]
    rcases hstep j hj with ⟨r, hr, hrv⟩
    refine ⟨r, ?_, hrv⟩
    have h1 := evalWP_closedAt ((m + 2) * (y.length + 1) + 11) O
      (.appendE (.var 0) (.appendE (.const [true]) (.var 2)))
      [repPadWord j y, natToBits j, y] rest hcl
    rw [show repPadWord j y :: natToBits j :: y :: rest = [repPadWord j y, natToBits j, y] ++ rest from rfl, h1]
    exact hr
  have hloop := evalAt_loopNat (fun j => repPadWord j y) hc hinit
    (by simpa [bitsToNat_natToBits] using hstep')
  simp only [bitsToNat_natToBits] at hloop
  exact hloop.mono (by simp only [Nat.add_assoc, Nat.reduceAdd]; omega)

/-- `PolyFn` mapping `y ↦ repPadWord k y`. -/
def PolyFn.repPadConst (k : Nat) : PolyFn where
  prog := repPadConstTopE k
  oracleFree := by simp [repPadConstTopE, WordProg.OracleFree]
  closed := by simp [repPadConstTopE, WordProg.ClosedAt]
  bound := PolyBound.linear ((k + 10) * (k + 10) + (natToBits k).length + 20)
  fn := repPadWord k
  sound := fun y => by
    have hc := evalAt_const emptyOracle (natToBits k) [y]
    have h := evalAt_repPad_loop (rest := []) hc
    have hpos : 1 ≤ y.length + 1 := Nat.succ_pos _
    exact h.mono (by simp only [PolyBound.eval_linear]; nlinarith)

/-- Classification of `OneTTOp.decode w` by exact equality against the three non-`negBit`
canonical encodings. -/
theorem OneTTOp.decode_eq_iff (w : Word) :
    (w = OneTTOp.constFalse.encode → OneTTOp.decode w = .constFalse) ∧
    (w = OneTTOp.constTrue.encode → OneTTOp.decode w = .constTrue) ∧
    (w = OneTTOp.idBit.encode → OneTTOp.decode w = .idBit) ∧
    (w ≠ OneTTOp.constFalse.encode → w ≠ OneTTOp.constTrue.encode →
      w ≠ OneTTOp.idBit.encode → OneTTOp.decode w = .negBit) := by
  refine ⟨fun h => by rw [h]; rfl, fun h => by rw [h]; rfl, fun h => by rw [h]; rfl, ?_⟩
  cases w with
  | nil => intros; rfl
  | cons b₁ r₁ =>
      cases r₁ with
      | nil => intros; cases b₁ <;> rfl
      | cons b₂ r₂ =>
          cases r₂ with
          | nil => cases b₁ <;> cases b₂ <;> simp [OneTTOp.encode, OneTTOp.decode]
          | cons _ _ => intros; simp [OneTTOp.decode]

private def checkUnivAtProg (codeVu : Word) (cw ct : Nat) (aE : WordProg) : WordProg :=
  .letE aE
    (.ite (.leE (.lenE (.sndE (.var 3))) (.pow2E (repPadConstTopE cw)))
      (simOrDefault (.const codeVu) (.pairE (.var 0) (.sndE (.var 3)))
        (.pow2E (repPadConstTopE ct)) [false])
      (.const [false]))

private def checkUnivResult (Vu : NDProg) (cw ct : Nat) (a w : Word) : Word :=
  if w.length ≤ 2 ^ (cw * (a.length + 1)) then
    match evalWPFree (2 ^ (ct * (a.length + 1))) Vu.verifier (pairWord a w) with
    | some rs => rs.val | none => [false]
  else [false]

private theorem evalAt_checkUnivAtProg (Vu : NDProg) (cw ct : Nat) (y w opVal a : Word)
    (aE : WordProg) (haE : EvalAt emptyOracle aE [opVal, y, pairWord y w] a 9)
    (ha_le : a.length ≤ y.length) :
    EvalAt emptyOracle (checkUnivAtProg (natToBits (encodeWordProg Vu.verifier)) cw ct aE)
      [opVal, y, pairWord y w] (checkUnivResult Vu cw ct a w)
      (3 * w.length + 4 * ((cw + 8) ^ 2 + (ct + 8) ^ 2) * (y.length + 1) +
        (natToBits (encodeWordProg Vu.verifier)).length + 2 ^ (ct * (y.length + 1)) + 160) := by
  let codeVu := natToBits (encodeWordProg Vu.verifier)
  let env3 := [a, opVal, y, pairWord y w]
  have hwE : EvalAt emptyOracle (.sndE (.var 3)) env3 w 3 := by
    simpa [evalUnaryOp, unaryOpCost, env3] using
      evalAt_unary (op := .sndW) (evalAt_var emptyOracle 3 env3)
  have hlenW : EvalAt emptyOracle (.lenE (.sndE (.var 3))) env3 (natToBits w.length) (w.length + 5) := by
    simpa [evalUnaryOp] using (evalAt_unary (op := .lenNat) hwE).mono (by simp [unaryOpCost]; omega)
  have hrw := evalAt_repPad_loop (O := emptyOracle) (y := a) (rest := [opVal, y, pairWord y w])
    (evalAt_const emptyOracle (natToBits cw) env3)
  have hpw := evalAt_unary (op := .pow2Bits) hrw
  simp only [evalUnaryOp, unaryOpCost, repPadWord_length] at hpw
  have hcond := evalAt_binary (op := .leNat) hlenW hpw
  simp only [evalBinOp, binOpCost, bitsToNat_natToBits, bitsToNat_pow2Word, pow2Word_length] at hcond
  have hnl := natToBits_length_le w.length
  have hnb_cw := natToBits_length_le cw
  have hay : a.length + 1 ≤ y.length + 1 := by omega
  have hcw_le : cw * (a.length + 1) ≤ (cw + 8) ^ 2 * (y.length + 1) :=
    le_trans (Nat.mul_le_mul_left cw hay)
      (Nat.mul_le_mul_right (y.length + 1) (by nlinarith : cw ≤ (cw + 8) ^ 2))
  have hcw_sq : cw * ((cw + 2) * (a.length + 1) + 12) ≤ (cw + 8) ^ 2 * (y.length + 1) := by
    have : 1 ≤ y.length + 1 := Nat.succ_pos _
    have h2 : cw * ((cw + 2) * (a.length + 1) + 12) ≤ cw * ((cw + 14) * (y.length + 1)) :=
      Nat.mul_le_mul_left cw (by nlinarith)
    have h3 : cw * (cw + 14) ≤ (cw + 8) ^ 2 := by nlinarith
    have h4 := Nat.mul_le_mul_right (y.length + 1) h3
    nlinarith
  have hnb_cw2 : cw ≤ (cw + 8) ^ 2 * (y.length + 1) := by
    have : 1 ≤ y.length + 1 := Nat.succ_pos _; nlinarith
  have hcond' : EvalAt emptyOracle (.leE (.lenE (.sndE (.var 3))) (.pow2E (repPadConstTopE cw)))
      env3 [decide (w.length ≤ 2 ^ (cw * (a.length + 1)))]
      (2 * w.length + 4 * ((cw + 8) ^ 2 * (y.length + 1)) + 50) :=
    hcond.mono (by omega)
  have hpos_ct : 0 < 2 ^ (ct * (y.length + 1)) := Nat.two_pow_pos _
  have hbody : EvalAt emptyOracle
      (.ite (.leE (.lenE (.sndE (.var 3))) (.pow2E (repPadConstTopE cw)))
        (simOrDefault (.const codeVu) (.pairE (.var 0) (.sndE (.var 3)))
          (.pow2E (repPadConstTopE ct)) [false])
        (.const [false]))
      env3 (checkUnivResult Vu cw ct a w)
      (3 * w.length + 4 * ((cw + 8) ^ 2 + (ct + 8) ^ 2) * (y.length + 1) +
        codeVu.length + 2 ^ (ct * (y.length + 1)) + 150) := by
    have hdist : 4 * ((cw + 8) ^ 2 + (ct + 8) ^ 2) * (y.length + 1) =
        4 * ((cw + 8) ^ 2 * (y.length + 1)) + 4 * ((ct + 8) ^ 2 * (y.length + 1)) := by ring
    by_cases hwl : w.length ≤ 2 ^ (cw * (a.length + 1))
    · have ha0 : EvalAt emptyOracle (.var 0) env3 a 1 := evalAt_var emptyOracle 0 env3
      have hpair := evalAt_binary (op := .pairW) ha0 hwE
      have hrt := evalAt_repPad_loop (O := emptyOracle) (y := a) (rest := [opVal, y, pairWord y w])
        (evalAt_const emptyOracle (natToBits ct) env3)
      have hpt := evalAt_unary (op := .pow2Bits) hrt
      simp only [evalUnaryOp, unaryOpCost, repPadWord_length] at hpt
      have hsim := evalAt_simOrDefault [false] (evalAt_const emptyOracle codeVu env3) hpair hpt
      have hcode_dec : decodeWordProg (bitsToNat codeVu) = Vu.verifier := by simp [codeVu]
      simp only [evalBinOp, binOpCost, hcode_dec, bitsToNat_pow2Word,
        List.length_singleton] at hsim
      have hnb_ct := natToBits_length_le ct
      have hpow_ct : 2 ^ (ct * (a.length + 1)) ≤ 2 ^ (ct * (y.length + 1)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left ct hay)
      have hct_sq : ct * ((ct + 2) * (a.length + 1) + 12) ≤ (ct + 8) ^ 2 * (y.length + 1) := by
        have : 1 ≤ y.length + 1 := Nat.succ_pos _
        have h1 : ct * ((ct + 2) * (a.length + 1) + 12) ≤ ct * ((ct + 14) * (y.length + 1)) :=
          Nat.mul_le_mul_left ct (by nlinarith)
        have h3 : ct * (ct + 14) ≤ (ct + 8) ^ 2 := by nlinarith
        have h4 := Nat.mul_le_mul_right (y.length + 1) h3
        nlinarith
      have hct_lin : ct * (a.length + 1) ≤ (ct + 8) ^ 2 * (y.length + 1) :=
        le_trans (Nat.mul_le_mul_left ct hay)
          (Nat.mul_le_mul_right (y.length + 1) (by nlinarith : ct ≤ (ct + 8) ^ 2))
      have hnb_ct2 : ct ≤ (ct + 8) ^ 2 * (y.length + 1) := by
        have : 1 ≤ y.length + 1 := Nat.succ_pos _; nlinarith
      have ha_y2 : 2 * a.length ≤ (ct + 8) ^ 2 * (y.length + 1) := by
        have : 2 ≤ (ct + 8) ^ 2 := by nlinarith
        have := Nat.mul_le_mul_right (y.length + 1) this; omega
      have hite := evalAt_ite (fE := .const [false]) hcond' (by simpa [hwl] using hsim)
      cases hres : evalWP (2 ^ (ct * (a.length + 1))) emptyOracle Vu.verifier [pairWord a w] with
      | none =>
          simpa [checkUnivResult, hwl, evalWPFree, hres, WordProg.pairE, WordProg.pow2E,
            repPadConstTopE] using hite.mono (by omega)
      | some rs =>
          simpa [checkUnivResult, hwl, evalWPFree, hres, WordProg.pairE, WordProg.pow2E,
            repPadConstTopE] using hite.mono (by omega)
    · have hcF : EvalAt emptyOracle (.const [false]) env3 [false] 2 :=
        evalAt_const emptyOracle [false] env3
      have hite := evalAt_ite (t := simOrDefault (.const codeVu) (.pairE (.var 0) (.sndE (.var 3)))
          (.pow2E (repPadConstTopE ct)) [false]) hcond' (by simpa [hwl] using hcF)
      simpa [checkUnivResult, hwl] using hite.mono (by omega)
  exact (evalAt_letE haE hbody).mono (by dsimp only [codeVu]; omega)

private def selfRefVerD (codeOp codeVu : Word) (cw ct : Nat) : WordProg :=
  let codeWE : WordProg := .fstE (.fstE (.fstE (.var 0)))
  let pwUnitE : WordProg := .sndE (.fstE (.fstE (.var 0)))
  let ptUnitE : WordProg := .sndE (.fstE (.var 0))
  let uE : WordProg :=
    .pairE codeWE (.pairE (.var 0) (.pairE (repPadTopE pwUnitE) (repPadTopE ptUnitE)))
  .letE (.fstE (.var 0))
    (.letE (simOrDefault (.const codeOp) uE (.pow2E (.var 0)) [])
      (.ite (.eqE (.var 0) (.const OneTTOp.constFalse.encode)) (.const [true])
        (.ite (.eqE (.var 0) (.const OneTTOp.constTrue.encode)) (.const [false])
          (.ite (.eqE (.var 0) (.const OneTTOp.idBit.encode))
            (checkUnivAtProg codeVu cw ct (.fstE (.sndE (.sndE (.var 1)))))
            (checkUnivAtProg codeVu cw ct (.sndE (.sndE (.sndE (.var 1)))))))))

private def selfRefBranch (Vu : NDProg) (cw ct : Nat) (a₁ a₂ opVal w : Word) : Word :=
  match OneTTOp.decode opVal with
  | .constFalse => [true]
  | .constTrue => [false]
  | .idBit => checkUnivResult Vu cw ct a₁ w
  | .negBit => checkUnivResult Vu cw ct a₂ w

private theorem evalAt_selfRefVerD (op₀ : PolyFn) (Vu : NDProg) (cw ct cwD ctD c_oh : Nat)
    (a₁ a₂ padN₀ w : Word)
    (h_oh : ∀ n, (PolyBound.mk (1000 + 8 * (cw + 8) ^ 2 + 8 * (ct + 8) ^ 2 +
      2 * (natToBits (encodeWordProg op₀.prog)).length +
      2 * (natToBits (encodeWordProg Vu.verifier)).length) 3).eval n ≤ 2 ^ (c_oh * (n + 1)))
    (hctD : max (max (cwD + 3) (ct + 3)) (c_oh + 3) ≤ ctD)
    (hcwD_pos : 1 ≤ cwD)
    (let_codeW := natToBits (encodeWordProg (selfRefVerD
      (natToBits (encodeWordProg op₀.prog)) (natToBits (encodeWordProg Vu.verifier)) cw ct)))
    (y : Word) (hy : y = pairWord (pairWord (pairWord let_codeW (List.replicate cwD true))
      (List.replicate ctD true)) (pairWord padN₀ (pairWord a₁ a₂)))
    (hop_bud : op₀.bound.eval
      (pairWord let_codeW (pairWord y (pairWord (repPadWord cwD y) (repPadWord ctD y)))).length ≤
      2 ^ y.length)
    (hw : w.length ≤ 2 ^ (cwD * (y.length + 1))) :
    EvalAt emptyOracle
      (selfRefVerD (natToBits (encodeWordProg op₀.prog))
        (natToBits (encodeWordProg Vu.verifier)) cw ct)
      [pairWord y w]
      (selfRefBranch Vu cw ct a₁ a₂
        (op₀.fn (pairWord let_codeW (pairWord y (pairWord (repPadWord cwD y) (repPadWord ctD y))))) w)
      (2 ^ (ctD * (y.length + 1))) := by
  let codeOp := natToBits (encodeWordProg op₀.prog)
  let codeVu := natToBits (encodeWordProg Vu.verifier)
  let u := pairWord let_codeW (pairWord y (pairWord (repPadWord cwD y) (repPadWord ctD y)))
  let opVal := op₀.fn u
  let inp := pairWord y w
  let env1 := [y, inp]
  have hcodeW_le : let_codeW.length ≤ y.length := by rw [hy]; simp only [pairWord_length]; omega
  have hcwD_le : cwD ≤ y.length := by
    rw [hy]; simp only [pairWord_length, List.length_replicate]; omega
  have hctD_le : ctD ≤ y.length := by
    rw [hy]; simp only [pairWord_length, List.length_replicate]; omega
  have ha1_le : a₁.length ≤ y.length := by rw [hy]; simp only [pairWord_length]; omega
  have ha2_le : a₂.length ≤ y.length := by rw [hy]; simp only [pairWord_length]; omega
  have hyE : EvalAt emptyOracle (.fstE (.var 0)) [inp] y 3 := by
    simpa [evalUnaryOp, unaryOpCost, inp] using
      evalAt_unary (op := .fstW) (evalAt_var emptyOracle 0 [inp])
  have hcW : EvalAt emptyOracle (.fstE (.fstE (.fstE (.var 0)))) env1 let_codeW 7 := by
    have h := evalAt_unary (op := .fstW) (evalAt_unary (op := .fstW)
      (evalAt_unary (op := .fstW) (evalAt_var emptyOracle 0 env1)))
    simpa [evalUnaryOp, unaryOpCost, env1, hy] using h
  have hpwU : EvalAt emptyOracle (.sndE (.fstE (.fstE (.var 0)))) env1 (List.replicate cwD true) 7 := by
    have h := evalAt_unary (op := .sndW) (evalAt_unary (op := .fstW)
      (evalAt_unary (op := .fstW) (evalAt_var emptyOracle 0 env1)))
    simpa [evalUnaryOp, unaryOpCost, env1, hy] using h
  have hptU : EvalAt emptyOracle (.sndE (.fstE (.var 0))) env1 (List.replicate ctD true) 5 := by
    have h := evalAt_unary (op := .sndW) (evalAt_unary (op := .fstW) (evalAt_var emptyOracle 0 env1))
    simpa [evalUnaryOp, unaryOpCost, env1, hy] using h
  have hpwL : EvalAt emptyOracle (.lenE (.sndE (.fstE (.fstE (.var 0))))) env1 (natToBits cwD) (cwD + 9) := by
    simpa [evalUnaryOp, List.length_replicate] using
      (evalAt_unary (op := .lenNat) hpwU).mono (by simp [unaryOpCost, List.length_replicate]; omega)
  have hptL : EvalAt emptyOracle (.lenE (.sndE (.fstE (.var 0)))) env1 (natToBits ctD) (ctD + 7) := by
    simpa [evalUnaryOp, List.length_replicate] using
      (evalAt_unary (op := .lenNat) hptU).mono (by simp [unaryOpCost, List.length_replicate]; omega)
  have hpwE := evalAt_repPad_loop (O := emptyOracle) (y := y) (rest := [inp]) hpwL
  have hptE := evalAt_repPad_loop (O := emptyOracle) (y := y) (rest := [inp]) hptL
  have huEval : EvalAt emptyOracle
      (.pairE (.fstE (.fstE (.fstE (.var 0)))) (.pairE (.var 0)
        (.pairE (repPadTopE (.sndE (.fstE (.fstE (.var 0))))) (repPadTopE (.sndE (.fstE (.var 0)))))))
      env1 u (16 * (y.length + 3) ^ 3 + 120) := by
    have hp1 := evalAt_binary (op := .pairW) hpwE hptE
    have hy0 : EvalAt emptyOracle (.var 0) env1 y 1 := evalAt_var emptyOracle 0 env1
    have hp2 := evalAt_binary (op := .pairW) hy0 hp1
    have hp3 := evalAt_binary (op := .pairW) hcW hp2
    simp only [evalBinOp, binOpCost, pairWord_length, repPadWord_length] at hp3
    have hcub : (y.length + 3) ^ 3 =
        y.length * (y.length * y.length) + 9 * (y.length * y.length) + 27 * y.length + 27 := by ring
    have hcw_sq : cwD * ((cwD + 2) * (y.length + 1) + 12) ≤ 2 * (y.length + 3) ^ 3 := by
      have h1 : cwD * ((cwD + 2) * (y.length + 1) + 12) ≤
          y.length * ((y.length + 2) * (y.length + 1) + 12) :=
        Nat.mul_le_mul hcwD_le (by nlinarith)
      have h2 : y.length * ((y.length + 2) * (y.length + 1) + 12) =
          y.length * (y.length * y.length) + 3 * (y.length * y.length) + 14 * y.length := by ring
      omega
    have hct_sq : ctD * ((ctD + 2) * (y.length + 1) + 12) ≤ 2 * (y.length + 3) ^ 3 := by
      have h1 : ctD * ((ctD + 2) * (y.length + 1) + 12) ≤
          y.length * ((y.length + 2) * (y.length + 1) + 12) :=
        Nat.mul_le_mul hctD_le (by nlinarith)
      have h2 : y.length * ((y.length + 2) * (y.length + 1) + 12) =
          y.length * (y.length * y.length) + 3 * (y.length * y.length) + 14 * y.length := by ring
      omega
    have hcw_l : cwD * (y.length + 1) ≤ (y.length + 3) ^ 3 := by
      have h1 := Nat.mul_le_mul_right (y.length + 1) hcwD_le
      have h2 : y.length * (y.length + 1) = y.length * y.length + y.length := by ring
      omega
    have hct_l : ctD * (y.length + 1) ≤ (y.length + 3) ^ 3 := by
      have h1 := Nat.mul_le_mul_right (y.length + 1) hctD_le
      have h2 : y.length * (y.length + 1) = y.length * y.length + y.length := by ring
      omega
    exact hp3.mono (by omega)
  have hpowY : EvalAt emptyOracle (.pow2E (.var 0)) env1 (pow2Word y.length) (y.length + 4) := by
    simpa [evalUnaryOp, env1] using
      (evalAt_unary (op := .pow2Bits) (evalAt_var emptyOracle 0 env1)).mono (by simp [unaryOpCost, env1]; omega)
  have hopEv := evalAt_simOrDefault [] (evalAt_const emptyOracle codeOp env1) huEval hpowY
  have hcodeOp_dec : decodeWordProg (bitsToNat codeOp) = op₀.prog := by simp [codeOp]
  rcases op₀.sound u with ⟨ro, hro, hvo⟩
  have hro2 : evalWP (2 ^ y.length) emptyOracle op₀.prog [u] = some ro :=
    evalWP_fuel_mono hop_bud hro
  simp only [hcodeOp_dec, bitsToNat_pow2Word, hro2, hvo, List.length_nil] at hopEv
  let env2 := [opVal, y, inp]
  have heqW : ∀ tag : Word, tag.length = 2 →
      EvalAt emptyOracle (.eqE (.var 0) (.const tag)) env2 [opVal == tag] 8 := fun tag htl => by
    have h := evalAt_binary (op := .eqWord) (evalAt_var emptyOracle 0 env2) (evalAt_const emptyOracle tag env2)
    simp only [evalBinOp, binOpCost, htl] at h
    exact h.mono (by omega)
  have ha1E : EvalAt emptyOracle (.fstE (.sndE (.sndE (.var 1)))) env2 a₁ 9 := by
    have h := evalAt_unary (op := .fstW) (evalAt_unary (op := .sndW)
      (evalAt_unary (op := .sndW) (evalAt_var emptyOracle 1 env2)))
    simp only [evalUnaryOp, unaryOpCost] at h
    simpa [env2, hy, WordProg.fstE, WordProg.sndE] using h.mono (c' := 9) (by decide)
  have ha2E : EvalAt emptyOracle (.sndE (.sndE (.sndE (.var 1)))) env2 a₂ 9 := by
    have h := evalAt_unary (op := .sndW) (evalAt_unary (op := .sndW)
      (evalAt_unary (op := .sndW) (evalAt_var emptyOracle 1 env2)))
    simp only [evalUnaryOp, unaryOpCost] at h
    simpa [env2, hy, WordProg.sndE] using h.mono (c' := 9) (by decide)
  have hdecAll := OneTTOp.decode_eq_iff opVal
  have hbr : EvalAt emptyOracle
      (.ite (.eqE (.var 0) (.const OneTTOp.constFalse.encode)) (.const [true])
        (.ite (.eqE (.var 0) (.const OneTTOp.constTrue.encode)) (.const [false])
          (.ite (.eqE (.var 0) (.const OneTTOp.idBit.encode))
            (checkUnivAtProg codeVu cw ct (.fstE (.sndE (.sndE (.var 1)))))
            (checkUnivAtProg codeVu cw ct (.sndE (.sndE (.sndE (.var 1))))))))
      env2 (selfRefBranch Vu cw ct a₁ a₂ opVal w)
      (3 * w.length + 4 * ((cw + 8) ^ 2 + (ct + 8) ^ 2) * (y.length + 1) +
        codeVu.length + 2 ^ (ct * (y.length + 1)) + 200) := by
    have heqF := heqW OneTTOp.constFalse.encode rfl
    have heqT := heqW OneTTOp.constTrue.encode rfl
    have heqI := heqW OneTTOp.idBit.encode rfl
    let elseI : WordProg := checkUnivAtProg codeVu cw ct (.sndE (.sndE (.sndE (.var 1))))
    let elseT : WordProg :=
      .ite (.eqE (.var 0) (.const OneTTOp.idBit.encode))
        (checkUnivAtProg codeVu cw ct (.fstE (.sndE (.sndE (.var 1))))) elseI
    let elseF : WordProg := .ite (.eqE (.var 0) (.const OneTTOp.constTrue.encode)) (.const [false]) elseT
    have hpos_ct : 0 < 2 ^ (ct * (y.length + 1)) := Nat.two_pow_pos _
    by_cases h1 : opVal = OneTTOp.constFalse.encode
    · rw [selfRefBranch, hdecAll.1 h1]; dsimp only
      have hc := evalAt_ite (fE := elseF) heqF (by simp [h1]; exact evalAt_const emptyOracle [true] env2)
      exact hc.mono (by simp only [List.length_singleton]; omega)
    · by_cases h2 : opVal = OneTTOp.constTrue.encode
      · rw [selfRefBranch, hdecAll.2.1 h2]; dsimp only
        have hi2 := evalAt_ite (fE := elseT) heqT (by simp [h2]; exact evalAt_const emptyOracle [false] env2)
        have hi1 := evalAt_ite (t := .const [true]) heqF (by simp [h1]; exact hi2)
        exact hi1.mono (by simp only [List.length_singleton]; omega)
      · by_cases h3 : opVal = OneTTOp.idBit.encode
        · rw [selfRefBranch, hdecAll.2.2.1 h3]; dsimp only
          have hck := evalAt_checkUnivAtProg Vu cw ct y w opVal a₁ _ ha1E ha1_le
          have hi3 := evalAt_ite (fE := elseI) heqI (by simp [h3]; exact hck)
          have hi2 := evalAt_ite (t := .const [false]) heqT (by simp [h2]; exact hi3)
          have hi1 := evalAt_ite (t := .const [true]) heqF (by simp [h1]; exact hi2)
          exact hi1.mono (by dsimp only [codeVu]; omega)
        · rw [selfRefBranch, hdecAll.2.2.2 h1 h2 h3]; dsimp only
          have hck := evalAt_checkUnivAtProg Vu cw ct y w opVal a₂ _ ha2E ha2_le
          have hi3 := evalAt_ite (t := checkUnivAtProg codeVu cw ct (.fstE (.sndE (.sndE (.var 1)))))
            heqI (by simp [h3]; exact hck)
          have hi2 := evalAt_ite (t := .const [false]) heqT (by simp [h2]; exact hi3)
          have hi1 := evalAt_ite (t := .const [true]) heqF (by simp [h1]; exact hi2)
          exact hi1.mono (by dsimp only [codeVu]; omega)
  have hfull := evalAt_letE hyE (evalAt_letE hopEv hbr)
  apply hfull.mono
  have hpoly_le : 16 * (y.length + 3) ^ 3 + 4 * ((cw + 8) ^ 2 + (ct + 8) ^ 2) * (y.length + 1) +
      codeOp.length + codeVu.length + y.length + 500 ≤
      (PolyBound.mk (1000 + 8 * (cw + 8) ^ 2 + 8 * (ct + 8) ^ 2 +
        2 * codeOp.length + 2 * codeVu.length) 3).eval y.length := by
    simp only [PolyBound.eval]
    have hcube : (y.length + 3) ^ 3 ≤ 27 * (y.length + 1) ^ 3 := by
      calc (y.length + 3) ^ 3 ≤ (3 * (y.length + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 27 * (y.length + 1) ^ 3 := by ring
    have hlin : y.length + 1 ≤ (y.length + 1) ^ 3 := by have := Nat.succ_pos y.length; nlinarith
    nlinarith
  have h1 := h_oh y.length
  let M := max (max cwD ct) c_oh * (y.length + 1)
  have hM1 : c_oh * (y.length + 1) ≤ M := Nat.mul_le_mul_right _ (le_max_right _ _)
  have hM2 : cwD * (y.length + 1) ≤ M :=
    Nat.mul_le_mul_right _ (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM3 : ct * (y.length + 1) ≤ M :=
    Nat.mul_le_mul_right _ (le_trans (le_max_right _ _) (le_max_left _ _))
  have hM4 : y.length ≤ M := by
    have : 1 ≤ max (max cwD ct) c_oh := le_trans hcwD_pos (le_trans (le_max_left _ _) (le_max_left _ _))
    nlinarith
  have hM_ctD : M + 3 ≤ ctD * (y.length + 1) := by
    have hle : max (max cwD ct) c_oh + 3 ≤ ctD := by omega
    have hmul := Nat.mul_le_mul_right (y.length + 1) hle
    have hpos : 1 ≤ y.length + 1 := Nat.succ_pos _
    dsimp only [M]; nlinarith
  have hp1 : 2 ^ (c_oh * (y.length + 1)) ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM1
  have hp2 : 2 ^ (cwD * (y.length + 1)) ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM2
  have hp3 : 2 ^ (ct * (y.length + 1)) ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM3
  have hp4 : 2 ^ y.length ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM4
  have hp8 : 8 * 2 ^ M ≤ 2 ^ (ctD * (y.length + 1)) := by
    have : 8 * 2 ^ M = 2 ^ (M + 3) := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; ring
    rw [this]; exact Nat.pow_le_pow_right (by decide) hM_ctD
  dsimp only [codeOp, codeVu] at hpoly_le ⊢
  omega

/-- Core self-referential BHT91 collapse lemma: if `A` is `≤_{1-tt}^p`-hard for `InNE` and
`L_pos, L_neg ∈ InNEXP` are complementary (`L_neg x = !L_pos x`), then `L_pos ≤_m^p A`. -/
theorem bht91_nexp_coNEXP_pair_manyOne_to_1tt_hard {A L_pos L_neg : Lang}
    (hA : IsHardFor InNE PolyOneTTRed A) (hpos : InNEXP L_pos) (hneg : InNEXP L_neg)
    (hcompl : ∀ x, L_neg x = !L_pos x) : PolyManyOneRed L_pos A := by
  obtain ⟨q₀, op₀, hR₀⟩ := hA univNE univNE_inNE
  obtain ⟨Vu, cw, ct, hVu⟩ := univNE_inNE
  obtain ⟨g₁, hg₁⟩ := univNEXP_manyOne_complete_inNEXP.2 L_pos hpos
  obtain ⟨g₂, hg₂⟩ := univNEXP_manyOne_complete_inNEXP.2 L_neg hneg
  let codeOp := natToBits (encodeWordProg op₀.prog)
  let codeVu := natToBits (encodeWordProg Vu.verifier)
  let verD := selfRefVerD codeOp codeVu cw ct
  let cwD : Nat := cw + 1
  obtain ⟨c_oh, h_oh⟩ := polyBound_le_lin_exp (PolyBound.mk
    (1000 + 8 * (cw + 8) ^ 2 + 8 * (ct + 8) ^ 2 + 2 * codeOp.length + 2 * codeVu.length) 3)
  let ctD : Nat := max (max (cwD + 3) (ct + 3)) (c_oh + 3)
  let codeW := natToBits (encodeWordProg verD)
  let metaW := pairWord (pairWord codeW (List.replicate cwD true)) (List.replicate ctD true)
  let N₀ : Nat := max 4 (kBeatPow2 (2 * cwD + ctD + 8) op₀.bound.c op₀.bound.d)
  let yFn : PolyFn := PolyFn.pair (PolyFn.const metaW)
    (PolyFn.pair (PolyFn.const (List.replicate N₀ true)) (PolyFn.pair g₁ g₂))
  let uFn : PolyFn := PolyFn.pair (PolyFn.const codeW)
    (PolyFn.pair yFn (PolyFn.pair ((PolyFn.repPadConst cwD).comp yFn)
      ((PolyFn.repPadConst ctD).comp yFn)))
  refine ⟨q₀.comp uFn, fun x => ?_⟩
  let y := yFn.fn x
  let u := uFn.fn x
  have hy_eq : y = pairWord (pairWord (pairWord codeW (List.replicate cwD true))
      (List.replicate ctD true)) (pairWord (List.replicate N₀ true) (pairWord (g₁.fn x) (g₂.fn x))) := rfl
  have hu_eq : u = pairWord codeW (pairWord y (pairWord (repPadWord cwD y) (repPadWord ctD y))) := rfl
  have hy_ge : N₀ ≤ y.length := by rw [hy_eq]; simp only [pairWord_length, List.length_replicate]; omega
  have h4 : 4 ≤ y.length := le_trans (le_max_left 4 _) hy_ge
  have hcodeW_le : codeW.length ≤ y.length := by rw [hy_eq]; simp only [pairWord_length]; omega
  have hcwD_le : cwD ≤ y.length := by
    rw [hy_eq]; simp only [pairWord_length, List.length_replicate]; omega
  have hctD_le : ctD ≤ y.length := by
    rw [hy_eq]; simp only [pairWord_length, List.length_replicate]; omega
  have hu_len : u.length ≤ (2 * cwD + ctD + 8) * y.length + 1 := by
    rw [hu_eq]; simp only [pairWord_length, repPadWord_length]; nlinarith
  have hop_bud : op₀.bound.eval u.length ≤ 2 ^ y.length := by
    have h1 := PolyBound.eval_mono op₀.bound hu_len
    have h2 : op₀.bound.eval ((2 * cwD + ctD + 8) * y.length + 1) ≤
        op₀.bound.c * (((2 * cwD + ctD + 8) + 1) * y.length + 1) ^ op₀.bound.d := by
      simp only [PolyBound.eval]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
    exact le_trans (le_trans h1 h2) (poly_le_two_pow_of_ge_kBeatPow2 (le_trans (le_max_right 4 _) hy_ge))
  have hverD : ∀ w, w.length ≤ 2 ^ (cwD * (y.length + 1)) →
      EvalAt emptyOracle verD [pairWord y w] (selfRefBranch Vu cw ct (g₁.fn x) (g₂.fn x) (op₀.fn u) w)
        (2 ^ (ctD * (y.length + 1))) := fun w hw =>
    evalAt_selfRefVerD op₀ Vu cw ct cwD ctD c_oh (g₁.fn x) (g₂.fn x) (List.replicate N₀ true) w
      h_oh le_rfl (Nat.succ_pos cw) (let_codeW := codeW) y hy_eq hop_bud hw
  have huniv_u : univNE u = true ↔
      ∃ w, w.length ≤ 2 ^ (cwD * (y.length + 1)) ∧
        ∃ r, evalWPFree (2 ^ (ctD * (y.length + 1))) verD (pairWord y w) = some r ∧
          headBool r.val = true := by
    rw [univNE_eq_true_iff]
    constructor
    · intro ⟨c', y', pw', pt', heq, w, hw, r, hr, hhb⟩
      rw [hu_eq] at heq
      obtain ⟨rfl, h1⟩ := pairWord_inj heq
      obtain ⟨rfl, h2⟩ := pairWord_inj h1
      obtain ⟨rfl, rfl⟩ := pairWord_inj h2
      simp only [codeW, bitsToNat_natToBits, decodeWordProg_encodeWordProg, repPadWord_length] at hw hr
      exact ⟨w, hw, r, hr, hhb⟩
    · intro ⟨w, hw, r, hr, hhb⟩
      refine ⟨codeW, y, repPadWord cwD y, repPadWord ctD y, hu_eq, w, by simpa using hw, r,
        by simpa [codeW] using hr, hhb⟩
  have hbranch_iff : ∀ (a : Word), a.length ≤ y.length →
      (∀ w, w.length ≤ 2 ^ (cwD * (y.length + 1)) →
        selfRefBranch Vu cw ct (g₁.fn x) (g₂.fn x) (op₀.fn u) w = checkUnivResult Vu cw ct a w) →
      (univNE u = true ↔ univNE a = true) := fun a ha hbr => by
    rw [huniv_u, hVu a]
    constructor
    · intro ⟨w, hw', r, hr, hhb⟩
      rcases hverD w hw' with ⟨r', hr', hrv⟩
      rw [Option.some.inj (hr.symm.trans hr'), hrv, hbr w hw', checkUnivResult] at hhb
      by_cases hw : w.length ≤ 2 ^ (cw * (a.length + 1))
      · simp only [hw, ↓reduceIte] at hhb
        cases hrs : evalWPFree (2 ^ (ct * (a.length + 1))) Vu.verifier (pairWord a w) with
        | none => simp [hrs] at hhb
        | some rs => rw [hrs] at hhb; exact ⟨w, hw, rs, hrs, hhb⟩
      · simp [hw] at hhb
    · intro ⟨w, hw, rs, hrs, hhb⟩
      have hcw_le : cw * (a.length + 1) ≤ cwD * (y.length + 1) := by dsimp only [cwD]; nlinarith
      have hw' : w.length ≤ 2 ^ (cwD * (y.length + 1)) :=
        le_trans hw (Nat.pow_le_pow_right (by decide) hcw_le)
      rcases hverD w hw' with ⟨r, hr, hrv⟩
      refine ⟨w, hw', r, hr, ?_⟩
      rw [hrv, hbr w hw', checkUnivResult]; simp only [hw, ↓reduceIte, hrs]; exact hhb
  have hR := hR₀ u
  change univNE u = (OneTTOp.decode (op₀.fn u)).apply (A ((q₀.comp uFn).fn x)) at hR
  cases hop : OneTTOp.decode (op₀.fn u) with
  | constFalse =>
      rw [hop, OneTTOp.apply] at hR
      have hT : univNE u = true := huniv_u.mpr (by
        have h0 : ([] : Word).length ≤ 2 ^ (cwD * (y.length + 1)) := Nat.zero_le _
        rcases hverD [] h0 with ⟨r, hr, hrv⟩
        exact ⟨[], h0, r, hr, by simp [hrv, selfRefBranch, hop]⟩)
      rw [hR] at hT; cases hT
  | constTrue =>
      rw [hop, OneTTOp.apply] at hR
      obtain ⟨w, hw, r, hr, hhb⟩ := huniv_u.mp hR
      rcases hverD w hw with ⟨r', hr', hrv⟩
      rw [Option.some.inj (hr.symm.trans hr'), hrv, selfRefBranch, hop] at hhb; simp at hhb
  | idBit =>
      rw [hop, OneTTOp.apply] at hR
      have ha1 : (g₁.fn x).length ≤ y.length := by rw [hy_eq]; simp only [pairWord_length]; omega
      have hiff := hbranch_iff (g₁.fn x) ha1 (fun w _ => by simp [selfRefBranch, hop])
      rw [← hR]; exact (hg₁ x).trans (Bool.eq_iff_iff.mpr hiff).symm
  | negBit =>
      rw [hop, OneTTOp.apply] at hR
      have ha2 : (g₂.fn x).length ≤ y.length := by rw [hy_eq]; simp only [pairWord_length]; omega
      have hiff := hbranch_iff (g₂.fn x) ha2 (fun w _ => by simp [selfRefBranch, hop])
      have hbeq : univNE u = L_neg x := (Bool.eq_iff_iff.mpr hiff).trans (hg₂ x).symm
      rw [hR, hcompl x] at hbeq
      cases h1 : L_pos x <;> cases h2 : A ((q₀.comp uFn).fn x) <;> simp [h1, h2] at hbeq ⊢

/-- **Flagship Theorem 1 (Buhrman–Homer–Torenvliet 1991, `NEXP` `1-tt = m` Collapse):**
Every `≤_{1-tt}^p`-complete language for `InNEXP` is already `≤_m^p`-complete for `InNEXP`
(and conversely). -/
theorem bht91_nexp_1tt_complete_iff_manyOne_complete (A : Lang) :
    IsCompleteFor InNEXP PolyOneTTRed A ↔ IsCompleteFor InNEXP PolyManyOneRed A := by
  constructor
  · intro ⟨hA_in, hA_hard⟩
    refine ⟨hA_in, fun L hL => ?_⟩
    have hA_ne : IsHardFor InNE PolyOneTTRed A := fun M hM => hA_hard M (inNE_subset_inNEXP hM)
    obtain ⟨⟨w₀, hw₀⟩, ⟨w₁, hw₁⟩⟩ := oneTT_hard_inNE_nontrivial hA_ne
    obtain ⟨qL, opL, hRL⟩ := hA_hard L hL
    let isNeg : PolyFn :=
      PolyFn.ite (PolyFn.eqW opL (PolyFn.const OneTTOp.constFalse.encode)) (PolyFn.const [false])
        (PolyFn.ite (PolyFn.eqW opL (PolyFn.const OneTTOp.constTrue.encode)) (PolyFn.const [false])
          (PolyFn.ite (PolyFn.eqW opL (PolyFn.const OneTTOp.idBit.encode)) (PolyFn.const [false])
            (PolyFn.const [true])))
    have hisNeg : ∀ x, headBool (isNeg.fn x) = decide (OneTTOp.decode (opL.fn x) = .negBit) := by
      intro x; have hd := OneTTOp.decode_eq_iff (opL.fn x)
      by_cases h1 : opL.fn x = OneTTOp.constFalse.encode
      · rw [hd.1 h1]; simp [isNeg, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.const, evalBinOp, h1]
      · by_cases h2 : opL.fn x = OneTTOp.constTrue.encode
        · rw [hd.2.1 h2]
          simp [isNeg, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.const, evalBinOp, h2, OneTTOp.encode]
        · by_cases h3 : opL.fn x = OneTTOp.idBit.encode
          · rw [hd.2.2.1 h3]
            simp [isNeg, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.const, evalBinOp, h3, OneTTOp.encode]
          · rw [hd.2.2.2 h1 h2 h3]
            simp [isNeg, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.const, evalBinOp, h1, h2, h3]
    let L_pos : Lang := fun x => if headBool (isNeg.fn x) then L x else false
    let L_neg : Lang := fun x => if headBool (isNeg.fn x) then A (qL.fn x) else true
    have hpos : InNEXP L_pos :=
      inNEXP_ite_polyFn isNeg hL (inP_subset_inNEXP ⟨PolyFn.const [false], fun _ => rfl⟩)
    have hneg : InNEXP L_neg :=
      inNEXP_ite_polyFn isNeg (inNEXP_preimage_polyFn hA_in qL)
        (inP_subset_inNEXP ⟨PolyFn.const [true], fun _ => rfl⟩)
    have hcompl : ∀ x, L_neg x = !L_pos x := by
      intro x; dsimp only [L_pos, L_neg]; rw [hisNeg x]
      cases hop : OneTTOp.decode (opL.fn x) with
      | constFalse => simp
      | constTrue => simp
      | idBit => simp
      | negBit => have h1 := hRL x; rw [hop, OneTTOp.apply] at h1; simp [h1]
    obtain ⟨fNeg, hfNeg⟩ := bht91_nexp_coNEXP_pair_manyOne_to_1tt_hard hA_ne hpos hneg hcompl
    let f : PolyFn :=
      PolyFn.ite (PolyFn.eqW opL (PolyFn.const OneTTOp.constFalse.encode)) (PolyFn.const w₀)
        (PolyFn.ite (PolyFn.eqW opL (PolyFn.const OneTTOp.constTrue.encode)) (PolyFn.const w₁)
          (PolyFn.ite (PolyFn.eqW opL (PolyFn.const OneTTOp.idBit.encode)) qL fNeg))
    refine ⟨f, fun x => ?_⟩
    have hd := OneTTOp.decode_eq_iff (opL.fn x)
    by_cases h1 : opL.fn x = OneTTOp.constFalse.encode
    · rw [hRL x, hd.1 h1, OneTTOp.apply]
      simp [f, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.const, evalBinOp, h1, hw₀]
    · by_cases h2 : opL.fn x = OneTTOp.constTrue.encode
      · rw [hRL x, hd.2.1 h2, OneTTOp.apply]
        simp [f, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.const, evalBinOp, h2, OneTTOp.encode, hw₁]
      · by_cases h3 : opL.fn x = OneTTOp.idBit.encode
        · rw [hRL x, hd.2.2.1 h3, OneTTOp.apply]
          simp [f, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.const, evalBinOp, h3, OneTTOp.encode]
        · have hneg_x := hfNeg x
          dsimp only [L_pos] at hneg_x
          rw [hisNeg x, hd.2.2.2 h1 h2 h3] at hneg_x
          simp only [decide_true, ↓reduceIte] at hneg_x
          simp [f, PolyFn.ite, PolyFn.eqW, PolyFn.binary, PolyFn.const, evalBinOp, h1, h2, h3, hneg_x]
  · intro ⟨hA_in, hA_hard⟩
    exact ⟨hA_in, fun L hL => polyKDisj1_to_oneTT (polyManyOneRed_to_kDisj1 (hA_hard L hL))⟩

/-- **Flagship Theorem 1 (`NE` Analog — Buhrman–Homer–Torenvliet 1991):**
Every `≤_{1-tt}^p`-complete language for `InNE` is already `≤_m^p`-complete for `InNE`
(and conversely). -/
theorem bht91_ne_1tt_complete_iff_manyOne_complete (A : Lang) :
    IsCompleteFor InNE PolyOneTTRed A ↔ IsCompleteFor InNE PolyManyOneRed A := by
  constructor
  · intro ⟨hA_in, hA_hard⟩
    have h1 : IsCompleteFor InNEXP PolyOneTTRed A :=
      ⟨inNE_subset_inNEXP hA_in, (hardFor_inNE_iff_hardFor_inNEXP polyManyOne_comp_oneTT A).mp hA_hard⟩
    have h2 := (bht91_nexp_1tt_complete_iff_manyOne_complete A).mp h1
    exact ⟨hA_in, (hardFor_inNE_iff_hardFor_inNEXP polyManyOneRed_trans A).mpr h2.2⟩
  · intro ⟨hA_in, hA_hard⟩
    exact ⟨hA_in, fun L hL => polyKDisj1_to_oneTT (polyManyOneRed_to_kDisj1 (hA_hard L hL))⟩

end PNP.BHT91
