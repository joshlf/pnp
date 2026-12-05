/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.KMR89RandomOracleAndScramblerCore
import PNP.KMR89IsomorphismFailureTheoremCore

/-!
# Kurtz–Mahaney–Royer (1989/1995) Sharpness Contrasts & Executable Witnesses

This module proves three sharp boundary results delineating the exact hypotheses required for
the Kurtz–Mahaney–Royer (1989/1995) random-oracle failure of the Berman–Hartmanis Isomorphism
Conjecture (*J. ACM* **42**(2):401–420; *21st ACM STOC '89*, pp. 157–166), together with four
executable `decide`-verified finite witnesses:

1. **Invertible Scramblers Collapse Back to `P^A`-Isomorphism (`kmr89_invertible_scrambler_iso`):**
   We formalize the constructive Berman–Hartmanis Cantor–Bernstein theorem
   (`polyIsoRel_of_two_invertible_li_reductions`) via bounded-depth ancestor-chain parity in
   `OracleWExpr`, prove that `univNP A` is `P^A`-paddable (`univNP_isPolyPaddableRel`), deduce
   the full Berman–Hartmanis Padding Theorem (`berman_hartmanis_np_complete_paddable_iso`), and
   show that whenever a `1`-to-`1`, strictly length-increasing `P^A`-computable scrambler `f` is
   `P^A`-invertible, `univNP A` and `imageLang f (univNP A)` are unconditionally `P^A`-isomorphic.

2. **Empty-Oracle Degeneracy and `P^A = NP^A` Collapse (`kmr89_p_eq_np_trivializes_empty_oracle`):**
   Relative to the deterministic all-zero oracle `emptyOracle`, every `kmrScrambleAt k N₀` loses
   injectivity by collapsing all inputs of each length `n ≥ N₀` to a single constant word. More
   fundamentally, relative to any oracle `A` satisfying `P^A = NP^A`, prefix search lies in
   `OracleInNP A = OracleInP A`, so every `1`-to-`1` strictly length-increasing `PolyFnRel A`
   function is `P^A`-invertible and every scrambled image of `univNP A` collapses back to a
   `P^A`-isomorphic copy of `univNP A`.

3. **Non-Invertibility & Non-Paddability of Random-Oracle Scrambled Complete Sets
   (`kmr89_scrambled_image_lacks_p_inverter`):**
   Uniting the finite combinatorial block-swap ceiling with the Berman–Hartmanis Padding Theorem
   shows that relative to a Cantor measure-`1` set of random oracles `R` (and explicitly
   `kmrRandOracle`), every `kmrScrambleAt k N₀ R` is `1`-to-`1`, strictly length-increasing, and
   `PolyFnRel R`, yet lacks any `P^R`-inverter AND its `NP^R`-complete image `kmrScrambledNP k N₀ R`
   fails to be `P^R`-paddable.

4. **Four Pure-`decide` Executable Finite Witnesses:**
   - `kmr89_witness_four_bit_scrambler`: exact `4`-bit permutation vs. colliding map witness;
   - `kmr89_witness_finite_cantor_noninvertibility`: exact finite `2^8`-oracle inversion count;
   - `kmr89_witness_bh_padding_vs_noninverse`: exact Berman–Hartmanis padding & ancestor-chain
     bijection vs. `0`-query non-invertible finite scrambler;
   - `kmr89_witness_sat_tag_encryption`: exact `3`-CNF satisfiability and `scrambleTag` decoding.
-/

namespace PNP.KMR89SharpnessAndWitnessTheorem

open PNP.KMR89RandomOracleAndScramblerCore
open PNP.KMR89IsomorphismFailureTheoremCore

/-! ## Section 1: Constructive Berman–Hartmanis Cantor–Bernstein & Invertible Scramblers -/

/-- A function `f : Word → Word` is `P^A`-invertible if some `PolyFnRel A` function `g`
recovers `x` from `f x` on every input `x`. -/
def IsPolyInvertibleRel (A : Oracle) (f : Word → Word) : Prop :=
  ∃ g : Word → Word, PolyFnRel A g ∧ ∀ x : Word, g (f x) = x

/-- Every `P^A`-invertible function is globally injective. -/
theorem IsPolyInvertibleRel.injective {A : Oracle} {f : Word → Word}
    (h : IsPolyInvertibleRel A f) : Function.Injective f := by
  rcases h with ⟨g, _, hgf⟩
  intro x y hxy
  have := congrArg g hxy
  simpa [hgf] using this

/-- A language `L : Word → Bool` is `P^A`-paddable if there exist `PolyFnRel A` padding and
unpadding maps `(pad, unpad)` preserving membership in `L`, recovering the pad word, and
strictly increasing combined length. -/
def IsPolyPaddableRel (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ (pad : Word → Word → Word) (unpad : Word → Word),
    PolyFnRel A (fun z => match unpairWord z with | some (x, y) => pad x y | none => []) ∧
    PolyFnRel A unpad ∧
    (∀ x y : Word, L (pad x y) = L x) ∧
    (∀ x y : Word, unpad (pad x y) = y) ∧
    (∀ x y : Word, x.length + y.length < (pad x y).length)

/-- Composition of two `PolyFnRel A` functions is `PolyFnRel A`. -/
theorem polyFnRel_comp {A : Oracle} {f g : Word → Word}
    (hf : PolyFnRel A f) (hg : PolyFnRel A g) : PolyFnRel A (fun x => g (f x)) := by
  rcases hf with ⟨Mf, hMf⟩
  rcases hg with ⟨Mg, hMg⟩
  let df := max Mf.deg 1
  let dg := max Mg.deg 1
  let Cf := 2 * Mf.coeff + maxConstLen Mf.expr + 2 * Mf.coeff + 3
  let Ctot := Mg.coeff * (Cf + 1) ^ dg + Mg.coeff + Mf.coeff + Mf.coeff + 10
  refine polyFnRel_of_evalSpec A (fun x => g (f x))
    (.call (.call (.var 0) Mf.expr) Mg.expr) Ctot (df * dg) fun x => ?_
  have h1 : EvalSpec A Mf.expr [x] (f x) (Mf.clock x.length) := hMf x
  have h2 : EvalSpec A Mg.expr [f x] (g (f x)) (Mg.clock (f x).length) := hMg (f x)
  have hcall := evalSpec_call (evalSpec_call (evalSpec_var0 A x []) h1) h2
  have hflen : (f x).length + 1 ≤ (Cf + 1) * (x.length + 1) ^ df := by
    have hle := oracleWProg_eval_length_le Mf A x
    have hfx : f x = Mf.eval A x := ((hMf x).2).symm
    rw [hfx]
    have h1pow : 1 ≤ (x.length + 1) ^ df := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hmul : Cf * (x.length + 1) ^ df + 1 ≤ (Cf + 1) * (x.length + 1) ^ df := by
      have : (Cf + 1) * (x.length + 1) ^ df = Cf * (x.length + 1) ^ df + (x.length + 1) ^ df := by ring
      omega
    exact le_trans (Nat.add_le_add_right hle 1) hmul
  have hgpow : ((f x).length + 1) ^ Mg.deg ≤ (Cf + 1) ^ dg * (x.length + 1) ^ (df * dg) := by
    calc ((f x).length + 1) ^ Mg.deg
        ≤ ((f x).length + 1) ^ dg := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      _ ≤ ((Cf + 1) * (x.length + 1) ^ df) ^ dg := Nat.pow_le_pow_left hflen dg
      _ = (Cf + 1) ^ dg * ((x.length + 1) ^ df) ^ dg := Nat.mul_pow ..
      _ = (Cf + 1) ^ dg * (x.length + 1) ^ (df * dg) := by rw [← Nat.pow_mul]
  have hfpow : (x.length + 1) ^ Mf.deg ≤ (x.length + 1) ^ (df * dg) :=
    Nat.pow_le_pow_right (Nat.succ_pos _)
      (le_trans (le_max_left _ _) (Nat.le_mul_of_pos_right df (by dsimp [dg]; omega)))
  have h1p : 1 ≤ (x.length + 1) ^ (df * dg) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hcost : 1 + Mf.clock x.length + 1 + Mg.clock (f x).length + 1 ≤
      Ctot * (x.length + 1) ^ (df * dg) + Ctot + 1 := by
    simp only [OracleWProg.clock]
    have hm1 := Nat.mul_le_mul_left Mg.coeff hgpow
    have hm2 := Nat.mul_le_mul_left Mf.coeff hfpow
    have hring : Mg.coeff * ((Cf + 1) ^ dg * (x.length + 1) ^ (df * dg)) =
        (Mg.coeff * (Cf + 1) ^ dg) * (x.length + 1) ^ (df * dg) := by ring
    have hdist : Ctot * (x.length + 1) ^ (df * dg) =
        (Mg.coeff * (Cf + 1) ^ dg) * (x.length + 1) ^ (df * dg) +
        (Mg.coeff + Mf.coeff + Mf.coeff + 10) * (x.length + 1) ^ (df * dg) := by
      dsimp only [Ctot]; ring
    have hrest : Mg.coeff + Mf.coeff + Mf.coeff + 10 ≤
        (Mg.coeff + Mf.coeff + Mf.coeff + 10) * (x.length + 1) ^ (df * dg) :=
      Nat.le_mul_of_pos_right _ h1p
    have hmf_dist : Mf.coeff * (x.length + 1) ^ (df * dg) ≤
        (Mg.coeff + Mf.coeff + Mf.coeff + 10) * (x.length + 1) ^ (df * dg) :=
      Nat.mul_le_mul_right _ (by omega)
    have hCtot_ge : Mg.coeff + Mf.coeff + 10 ≤ Ctot := by dsimp only [Ctot]; omega
    omega
  exact ⟨_, hcost, hcall⟩

/-- Fuel-bounded ancestor-chain parity helper for the constructive Berman–Hartmanis
Cantor–Bernstein bijection: returns `true` iff the backward alternating `(gInv, fInv)` chain
starting at `x` on the `L₁`-side terminates on the `L₁`-side within `t` double-steps. -/
def bhInR1Fuel (f fInv g gInv : Word → Word) : Nat → Word → Bool
  | 0, _ => true
  | t + 1, x =>
      if g (gInv x) == x then
        let y := gInv x
        if f (fInv y) == y then bhInR1Fuel f fInv g gInv t (fInv y) else false
      else true

/-- Once fuel exceeds `|x|`, `bhInR1Fuel` stabilizes because each recursive step strictly
decreases word length by at least `2`. -/
theorem bhInR1Fuel_stabilizes {f fInv g gInv : Word → Word}
    (hliF : ∀ x : Word, x.length < (f x).length) (hliG : ∀ y : Word, y.length < (g y).length) :
    ∀ (t₁ t₂ : Nat) (x : Word), x.length < t₁ → x.length < t₂ →
      bhInR1Fuel f fInv g gInv t₁ x = bhInR1Fuel f fInv g gInv t₂ x := by
  intro t₁
  induction t₁ with
  | zero => intro _ x h1; omega
  | succ t₁ ih =>
      intro t₂ x h1 h2
      cases t₂ with
      | zero => omega
      | succ t₂ =>
          simp only [bhInR1Fuel]
          split_ifs with hg hf
          · have hgeq : g (gInv x) = x := beq_iff_eq.mp hg
            have hfeq : f (fInv (gInv x)) = gInv x := beq_iff_eq.mp hf
            have hlt1 : (gInv x).length < x.length := by
              have := hliG (gInv x); rw [hgeq] at this; exact this
            have hlt2 : (fInv (gInv x)).length < (gInv x).length := by
              have := hliF (fInv (gInv x)); rw [hfeq] at this; exact this
            exact ih t₂ (fInv (gInv x)) (by omega) (by omega)
          · rfl
          · rfl

/-- Exact Berman–Hartmanis `L₁`-side partition predicate `bhInR1`. -/
def bhInR1 (f fInv g gInv : Word → Word) (x : Word) : Bool :=
  bhInR1Fuel f fInv g gInv (x.length + 1) x

/-- Exact Berman–Hartmanis `L₂`-side partition predicate `bhInR2`. -/
def bhInR2 (f fInv g gInv : Word → Word) (y : Word) : Bool :=
  if f (fInv y) == y then bhInR1 f fInv g gInv (fInv y) else false

/-- Forward Berman–Hartmanis Cantor–Bernstein bijection `bhMap`. -/
def bhMap (f fInv g gInv : Word → Word) (x : Word) : Word :=
  if bhInR1 f fInv g gInv x then f x else gInv x

/-- Inverse Berman–Hartmanis Cantor–Bernstein bijection `bhMapInv`. -/
def bhMapInv (f fInv g gInv : Word → Word) (y : Word) : Word :=
  if bhInR2 f fInv g gInv y then fInv y else g y

/-- One-step unfolding equation for `bhInR1`. -/
theorem bhInR1_unfold {f fInv g gInv : Word → Word}
    (hliF : ∀ x : Word, x.length < (f x).length) (hliG : ∀ y : Word, y.length < (g y).length)
    (x : Word) :
    bhInR1 f fInv g gInv x =
      if g (gInv x) == x then bhInR2 f fInv g gInv (gInv x) else true := by
  unfold bhInR1 bhInR2
  simp only [bhInR1Fuel]
  split_ifs with hg hf
  · have hgeq : g (gInv x) = x := beq_iff_eq.mp hg
    have hfeq : f (fInv (gInv x)) = gInv x := beq_iff_eq.mp hf
    have hlt1 : (gInv x).length < x.length := by have := hliG (gInv x); rw [hgeq] at this; exact this
    have hlt2 : (fInv (gInv x)).length < (gInv x).length := by
      have := hliF (fInv (gInv x)); rw [hfeq] at this; exact this
    exact bhInR1Fuel_stabilizes hliF hliG x.length ((fInv (gInv x)).length + 1) (fInv (gInv x))
      (by omega) (Nat.lt_succ_self _)
  · rfl
  · rfl

/-- Left-inverse identity `bhMapInv (bhMap x) = x`. -/
theorem bhMapInv_bhMap {f fInv g gInv : Word → Word}
    (hliF : ∀ x : Word, x.length < (f x).length) (hliG : ∀ y : Word, y.length < (g y).length)
    (hfInv : ∀ x : Word, fInv (f x) = x) (x : Word) :
    bhMapInv f fInv g gInv (bhMap f fInv g gInv x) = x := by
  unfold bhMap bhMapInv
  cases h1 : bhInR1 f fInv g gInv x with
  | true =>
      have h2 : bhInR2 f fInv g gInv (f x) = true := by
        simp [bhInR2, hfInv, h1]
      simp [h2, hfInv]
  | false =>
      have hu := @bhInR1_unfold f fInv g gInv hliF hliG x
      rw [h1] at hu
      split_ifs at hu with hg
      · have hgeq : g (gInv x) = x := beq_iff_eq.mp hg
        simp [hu.symm, hgeq]

/-- Right-inverse identity `bhMap (bhMapInv y) = y`. -/
theorem bhMap_bhMapInv {f fInv g gInv : Word → Word}
    (hliF : ∀ x : Word, x.length < (f x).length) (hliG : ∀ y : Word, y.length < (g y).length)
    (hgInv : ∀ y : Word, gInv (g y) = y) (y : Word) :
    bhMap f fInv g gInv (bhMapInv f fInv g gInv y) = y := by
  unfold bhMap bhMapInv
  cases h2 : bhInR2 f fInv g gInv y with
  | true =>
      unfold bhInR2 at h2
      split_ifs at h2 with hf
      · have hfeq : f (fInv y) = y := beq_iff_eq.mp hf
        simp [h2, hfeq]
  | false =>
      have h1 : bhInR1 f fInv g gInv (g y) = false := by
        rw [@bhInR1_unfold f fInv g gInv hliF hliG (g y)]
        simp [hgInv, h2]
      simp [h1, hgInv]

/-- Language preservation of `bhMap`: `L₁ x = L₂ (bhMap x)`. -/
theorem bhMap_preserves_lang {L₁ L₂ : Word → Bool} {f fInv g gInv : Word → Word}
    (hliF : ∀ x : Word, x.length < (f x).length) (hliG : ∀ y : Word, y.length < (g y).length)
    (hredF : ∀ x : Word, L₁ x = L₂ (f x)) (hredG : ∀ y : Word, L₂ y = L₁ (g y)) (x : Word) :
    L₁ x = L₂ (bhMap f fInv g gInv x) := by
  unfold bhMap
  cases h1 : bhInR1 f fInv g gInv x with
  | true => simp [hredF]
  | false =>
      have hu := @bhInR1_unfold f fInv g gInv hliF hliG x
      rw [h1] at hu
      split_ifs at hu with hg
      · have hgeq : g (gInv x) = x := beq_iff_eq.mp hg
        simp [hredG (gInv x), hgeq]

/-- Clocked `OracleWExpr` implementing the bounded ancestor-chain loop computing `bhInR1`.
Accumulator 1 holds status (`[]` active, `[true]` side 1, `[false]` side 2) and accumulator 2
holds the current word, so `evalLoop` returns the final status directly. -/
def bhInR1Expr (eF eFInv eG eGInv : OracleWExpr) : OracleWExpr :=
  let step1 : OracleWExpr :=
    .ite (.var 0) (.var 0)
      (.letIn (.call (.var 1) eGInv)
        (.ite (.eqWord (.call (.var 0) eG) (.var 2))
          (.letIn (.call (.var 0) eFInv)
            (.ite (.eqWord (.call (.var 0) eF) (.var 1)) (.constWord []) (.constWord [false])))
          (.constWord [true])))
  let step2 : OracleWExpr :=
    .ite (.var 0) (.var 1)
      (.letIn (.call (.var 1) eGInv)
        (.ite (.eqWord (.call (.var 0) eG) (.var 2))
          (.letIn (.call (.var 0) eFInv)
            (.ite (.eqWord (.call (.var 0) eF) (.var 1)) (.var 0) (.var 3)))
          (.var 2)))
  .letIn (.iter (.consBit false (.var 0)) (.constWord []) (.var 0) step1 step2)
    (.eqWord (.var 0) (.constWord [true]))

/-- The loop expression `bhInR1Expr` computes `if bhInR1 ... x then [true] else []` in polynomial
time relative to `A` whenever `f, fInv, g, gInv` are `PolyFnRel A` and `f, g` are strictly
length-increasing. -/
theorem bhInR1_polyFnRel {A : Oracle} {f fInv g gInv : Word → Word}
    (hf : PolyFnRel A f) (hfInv : PolyFnRel A fInv)
    (hg : PolyFnRel A g) (hgInv : PolyFnRel A gInv)
    (hliF : ∀ x : Word, x.length < (f x).length) (hliG : ∀ y : Word, y.length < (g y).length) :
    PolyFnRel A (fun x => if bhInR1 f fInv g gInv x then [true] else []) := by
  rcases hf with ⟨Mf, hMf⟩; rcases hfInv with ⟨MfI, hMfI⟩
  rcases hg with ⟨Mg, hMg⟩; rcases hgInv with ⟨MgI, hMgI⟩
  -- `s1` updates accumulator 1 (`status`), `s2` updates accumulator 2 (`cur`).
  let s1 : Word → Word → Word := fun a1 a2 =>
    if a1.isEmpty then
      let y := gInv a2
      if g y == a2 then
        let x' := fInv y
        if f x' == y then [] else [false]
      else [true]
    else a1
  let s2 : Word → Word → Word := fun a1 a2 =>
    if a1.isEmpty then
      let y := gInv a2
      if g y == a2 then
        let x' := fInv y
        if f x' == y then x' else a2
      else a2
    else a2
  let dgI := max MgI.deg 1
  let CgI := 2 * MgI.coeff + maxConstLen MgI.expr + 2 * MgI.coeff + 4
  let dfI := max MfI.deg 1
  let CfI := 2 * MfI.coeff + maxConstLen MfI.expr + 2 * MfI.coeff + 4
  let dStep := max (max (max MgI.deg (dgI * Mg.deg)) (max (dgI * dfI) (dgI * dfI * Mf.deg))) 1
  let cG1 := Mg.coeff * CgI ^ Mg.deg + Mg.coeff + 2
  let cFI := MfI.coeff * CgI ^ MfI.deg + MfI.coeff + 2
  let cF1 := Mf.coeff * (CfI * CgI ^ dfI) ^ Mf.deg + Mf.coeff + 2
  let cStep := 2 * (MgI.coeff + MgI.coeff + 2 + cG1 + cFI + cF1 + 30)
  let stepCost (M : Nat) : Nat := cStep * (M + 1) ^ dStep + cStep
  have hstep_len_gI : ∀ a : Word, (gInv a).length + 1 ≤ CgI * (a.length + 1) ^ dgI := by
    intro a
    have h1 := oracleWProg_eval_length_le MgI A a
    have hga : gInv a = MgI.eval A a := ((hMgI a).2).symm
    rw [hga]
    have hpow : 1 ≤ (a.length + 1) ^ dgI := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have : CgI * (a.length + 1) ^ dgI =
        (2 * MgI.coeff + maxConstLen MgI.expr + 2 * MgI.coeff + 3) * (a.length + 1) ^ dgI +
        (a.length + 1) ^ dgI := by dsimp only [CgI]; ring
    dsimp only [dgI] at *; omega
  have hstep_len_fI : ∀ y : Word, (fInv y).length + 1 ≤ CfI * (y.length + 1) ^ dfI := by
    intro y
    have h1 := oracleWProg_eval_length_le MfI A y
    have hfy : fInv y = MfI.eval A y := ((hMfI y).2).symm
    rw [hfy]
    have hpow : 1 ≤ (y.length + 1) ^ dfI := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have : CfI * (y.length + 1) ^ dfI =
        (2 * MfI.coeff + maxConstLen MfI.expr + 2 * MfI.coeff + 3) * (y.length + 1) ^ dfI +
        (y.length + 1) ^ dfI := by dsimp only [CfI]; ring
    dsimp only [dfI] at *; omega
  have hclk_bound : ∀ (M : Nat) (a : Word), a.length ≤ M →
      MgI.clock a.length + Mg.clock (gInv a).length +
        MfI.clock (gInv a).length + Mf.clock (fInv (gInv a)).length + 30 ≤
      (cStep / 2) * (M + 1) ^ dStep + cStep / 2 := by
    intro M a ha
    have h1p : 1 ≤ (M + 1) ^ dStep := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have haM : a.length + 1 ≤ M + 1 := by omega
    have hgI_le : (gInv a).length + 1 ≤ CgI * (M + 1) ^ dgI :=
      le_trans (hstep_len_gI a) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left haM _))
    have hfI_le : (fInv (gInv a)).length + 1 ≤ (CfI * CgI ^ dfI) * (M + 1) ^ (dgI * dfI) := by
      calc (fInv (gInv a)).length + 1
          ≤ CfI * ((gInv a).length + 1) ^ dfI := hstep_len_fI (gInv a)
        _ ≤ CfI * (CgI * (M + 1) ^ dgI) ^ dfI := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgI_le _)
        _ = CfI * (CgI ^ dfI * ((M + 1) ^ dgI) ^ dfI) := by rw [Nat.mul_pow]
        _ = (CfI * CgI ^ dfI) * (M + 1) ^ (dgI * dfI) := by rw [← Nat.pow_mul]; ring
    have hc1 : MgI.clock a.length ≤ (MgI.coeff + MgI.coeff + 2) * (M + 1) ^ dStep := by
      simp only [OracleWProg.clock]
      have hp : (a.length + 1) ^ MgI.deg ≤ (M + 1) ^ dStep :=
        le_trans (Nat.pow_le_pow_left haM MgI.deg)
          (Nat.pow_le_pow_right (by omega : 0 < M + 1)
            (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)))
      have hm := Nat.mul_le_mul_left MgI.coeff hp
      have hr : (MgI.coeff + MgI.coeff + 2) * (M + 1) ^ dStep =
          MgI.coeff * (M + 1) ^ dStep + (MgI.coeff + 2) * (M + 1) ^ dStep := by ring
      have h2 := Nat.le_mul_of_pos_right (MgI.coeff + 2) h1p
      omega
    have hc2 : Mg.clock (gInv a).length ≤ cG1 * (M + 1) ^ dStep := by
      simp only [OracleWProg.clock]
      have hp : ((gInv a).length + 1) ^ Mg.deg ≤ CgI ^ Mg.deg * (M + 1) ^ dStep := by
        calc ((gInv a).length + 1) ^ Mg.deg
            ≤ (CgI * (M + 1) ^ dgI) ^ Mg.deg := Nat.pow_le_pow_left hgI_le _
          _ = CgI ^ Mg.deg * (M + 1) ^ (dgI * Mg.deg) := by rw [Nat.mul_pow, ← Nat.pow_mul]
          _ ≤ CgI ^ Mg.deg * (M + 1) ^ dStep := Nat.mul_le_mul_left _
                (Nat.pow_le_pow_right (Nat.succ_pos M)
                  (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)))
      have hm := Nat.mul_le_mul_left Mg.coeff hp
      have hmul : Mg.coeff * (CgI ^ Mg.deg * (M + 1) ^ dStep) =
          (Mg.coeff * CgI ^ Mg.deg) * (M + 1) ^ dStep := by ring
      have hdist : cG1 * (M + 1) ^ dStep =
          (Mg.coeff * CgI ^ Mg.deg) * (M + 1) ^ dStep + (Mg.coeff + 2) * (M + 1) ^ dStep := by
        dsimp only [cG1]; ring
      have h2 := Nat.le_mul_of_pos_right (Mg.coeff + 2) h1p
      omega
    have hc3 : MfI.clock (gInv a).length ≤ cFI * (M + 1) ^ dStep := by
      simp only [OracleWProg.clock]
      have hp : ((gInv a).length + 1) ^ MfI.deg ≤ CgI ^ MfI.deg * (M + 1) ^ dStep := by
        calc ((gInv a).length + 1) ^ MfI.deg
            ≤ (CgI * (M + 1) ^ dgI) ^ MfI.deg := Nat.pow_le_pow_left hgI_le _
          _ = CgI ^ MfI.deg * (M + 1) ^ (dgI * MfI.deg) := by rw [Nat.mul_pow, ← Nat.pow_mul]
          _ ≤ CgI ^ MfI.deg * (M + 1) ^ dStep := Nat.mul_le_mul_left _
                (Nat.pow_le_pow_right (Nat.succ_pos M)
                  (le_trans (Nat.mul_le_mul_left dgI (le_max_left _ _))
                    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))))
      have hm := Nat.mul_le_mul_left MfI.coeff hp
      have hmul : MfI.coeff * (CgI ^ MfI.deg * (M + 1) ^ dStep) =
          (MfI.coeff * CgI ^ MfI.deg) * (M + 1) ^ dStep := by ring
      have hdist : cFI * (M + 1) ^ dStep =
          (MfI.coeff * CgI ^ MfI.deg) * (M + 1) ^ dStep + (MfI.coeff + 2) * (M + 1) ^ dStep := by
        dsimp only [cFI]; ring
      have h2 := Nat.le_mul_of_pos_right (MfI.coeff + 2) h1p
      omega
    have hc4 : Mf.clock (fInv (gInv a)).length ≤ cF1 * (M + 1) ^ dStep := by
      simp only [OracleWProg.clock]
      have hp : ((fInv (gInv a)).length + 1) ^ Mf.deg ≤
          (CfI * CgI ^ dfI) ^ Mf.deg * (M + 1) ^ dStep := by
        calc ((fInv (gInv a)).length + 1) ^ Mf.deg
            ≤ ((CfI * CgI ^ dfI) * (M + 1) ^ (dgI * dfI)) ^ Mf.deg := Nat.pow_le_pow_left hfI_le _
          _ = (CfI * CgI ^ dfI) ^ Mf.deg * (M + 1) ^ (dgI * dfI * Mf.deg) := by
                rw [Nat.mul_pow, ← Nat.pow_mul]
          _ ≤ (CfI * CgI ^ dfI) ^ Mf.deg * (M + 1) ^ dStep := Nat.mul_le_mul_left _
                (Nat.pow_le_pow_right (Nat.succ_pos M)
                  (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)))
      have hm := Nat.mul_le_mul_left Mf.coeff hp
      have hmul : Mf.coeff * ((CfI * CgI ^ dfI) ^ Mf.deg * (M + 1) ^ dStep) =
          (Mf.coeff * (CfI * CgI ^ dfI) ^ Mf.deg) * (M + 1) ^ dStep := by ring
      have hdist : cF1 * (M + 1) ^ dStep =
          (Mf.coeff * (CfI * CgI ^ dfI) ^ Mf.deg) * (M + 1) ^ dStep + (Mf.coeff + 2) * (M + 1) ^ dStep := by
        dsimp only [cF1]; ring
      have h2 := Nat.le_mul_of_pos_right (Mf.coeff + 2) h1p
      omega
    have hhalf : cStep / 2 = MgI.coeff + MgI.coeff + 2 + cG1 + cFI + cF1 + 30 := by
      dsimp only [cStep]; omega
    have hdist : (cStep / 2) * (M + 1) ^ dStep =
        (MgI.coeff + MgI.coeff + 2) * (M + 1) ^ dStep + cG1 * (M + 1) ^ dStep +
        cFI * (M + 1) ^ dStep + cF1 * (M + 1) ^ dStep + 30 * (M + 1) ^ dStep := by
      rw [hhalf]; ring
    have h30 : 30 ≤ 30 * (M + 1) ^ dStep := Nat.le_mul_of_pos_right 30 h1p
    omega
  -- Prove the step body works for any `a1` with `a1.length ≤ x.length`!
  -- Rather than `evalSpec_iter` (which needs uniform bound for ALL `a1`), we induct directly on fuel!
  refine polyFnRel_of_evalSpec A
    (fun x => if bhInR1 f fInv g gInv x then [true] else [])
    (bhInR1Expr Mf.expr MfI.expr Mg.expr MgI.expr) (2 * cStep + 20) (dStep + 1) fun x => ?_
  have hiter_ok : ∀ (t : Nat) (a : Word), a.length < t →
      (iterPair s1 s2 t ([], a)).1 =
        if bhInR1Fuel f fInv g gInv t a then [true] else [false] := by
    intro t
    induction t with
    | zero => intro a hlt; omega
    | succ t ih =>
        intro a hlt
        simp only [iterPair, s1, s2, List.isEmpty_nil, ↓reduceIte, bhInR1Fuel]
        cases hg : (g (gInv a) == a) with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hfr : ∀ k w, (iterPair s1 s2 k ([true], w)).1 = [true] := by
              intro k; induction k with
              | zero => intro w; rfl
              | succ k ihk => intro w; simpa [iterPair, s1, s2] using ihk w
            exact hfr t a
        | true =>
            simp only [↓reduceIte]
            cases hf : (f (fInv (gInv a)) == gInv a) with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hfr : ∀ k w, (iterPair s1 s2 k ([false], w)).1 = [false] := by
                  intro k; induction k with
                  | zero => intro w; rfl
                  | succ k ihk => intro w; simpa [iterPair, s1, s2] using ihk w
                exact hfr t a
            | true =>
                simp only [↓reduceIte]
                have hgeq : g (gInv a) = a := beq_iff_eq.mp hg
                have hfeq : f (fInv (gInv a)) = gInv a := beq_iff_eq.mp hf
                have hlt1 : (gInv a).length < a.length := by
                  have := hliG (gInv a); rw [hgeq] at this; exact this
                have hlt2 : (fInv (gInv a)).length < (gInv a).length := by
                  have := hliF (fInv (gInv a)); rw [hfeq] at this; exact this
                exact ih (fInv (gInv a)) (by omega)
  have hiter_val : (iterPair s1 s2 (x.length + 1) ([], x)).1 =
      if bhInR1 f fInv g gInv x then [true] else [false] :=
    hiter_ok (x.length + 1) x (Nat.lt_succ_self _)
  let step1 : OracleWExpr :=
    .ite (.var 0) (.var 0)
      (.letIn (.call (.var 1) MgI.expr)
        (.ite (.eqWord (.call (.var 0) Mg.expr) (.var 2))
          (.letIn (.call (.var 0) MfI.expr)
            (.ite (.eqWord (.call (.var 0) Mf.expr) (.var 1)) (.constWord []) (.constWord [false])))
          (.constWord [true])))
  let step2 : OracleWExpr :=
    .ite (.var 0) (.var 1)
      (.letIn (.call (.var 1) MgI.expr)
        (.ite (.eqWord (.call (.var 0) Mg.expr) (.var 2))
          (.letIn (.call (.var 0) MfI.expr)
            (.ite (.eqWord (.call (.var 0) Mf.expr) (.var 1)) (.var 0) (.var 3)))
          (.var 2)))
  have hs_spec : ∀ (a1 a2 : Word), a2.length ≤ x.length →
      EvalSpec A step1 (a1 :: a2 :: [x]) (s1 a1 a2) (cStep / 2 * (x.length + 1) ^ dStep + cStep / 2) ∧
      EvalSpec A step2 (a1 :: a2 :: [x]) (s2 a1 a2) (cStep / 2 * (x.length + 1) ^ dStep + cStep / 2) := by
    intro a1 a2 ha2
    have hcb := hclk_bound x.length a2 ha2
    constructor
    · refine evalSpec_mono (evalSpec_ite (evalSpec_var0 A a1 (a2 :: [x]))
        (cb := MgI.clock a2.length + Mg.clock (gInv a2).length +
          MfI.clock (gInv a2).length + Mf.clock (fInv (gInv a2)).length + 25) ?_) (by omega)
      cases ha1 : a1.isEmpty with
      | false =>
          simp only [s1, ha1, Bool.false_eq_true, ↓reduceIte]
          exact evalSpec_mono (evalSpec_var0 A a1 (a2 :: [x])) (by omega)
      | true =>
          simp only [s1, ha1, ↓reduceIte]
          have hgI := evalSpec_call (evalSpec_var1 A a1 a2 [x]) (hMgI a2)
          have hgC := evalSpec_call (evalSpec_var0 A (gInv a2) (a1 :: a2 :: [x])) (hMg (gInv a2))
          have hge := evalSpec_eqWord hgC (evalSpec_var2 A (gInv a2) a1 a2 [x])
          refine evalSpec_mono (evalSpec_letIn hgI
            (evalSpec_ite hge (cb := MfI.clock (gInv a2).length + Mf.clock (fInv (gInv a2)).length + 14) ?_))
            (by omega)
          by_cases hgeq : (g (gInv a2) == a2) = true
          · simp only [hgeq, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true]
            have hfI := evalSpec_call (evalSpec_var0 A (gInv a2) (a1 :: a2 :: [x])) (hMfI (gInv a2))
            have hfC := evalSpec_call (evalSpec_var0 A (fInv (gInv a2)) (gInv a2 :: a1 :: a2 :: [x]))
              (hMf (fInv (gInv a2)))
            have hfe := evalSpec_eqWord hfC (evalSpec_var1 A (fInv (gInv a2)) (gInv a2) (a1 :: a2 :: [x]))
            refine evalSpec_mono (evalSpec_letIn hfI (evalSpec_ite hfe (cb := 1) ?_)) (by omega)
            by_cases hfeq : (f (fInv (gInv a2)) == gInv a2) = true
            · simp only [hfeq, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true]
              exact evalSpec_constWord A [] _
            · have hfeq' : (f (fInv (gInv a2)) == gInv a2) = false := Bool.eq_false_iff.mpr hfeq
              simp only [hfeq', Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
              exact evalSpec_constWord A [false] _
          · have hgeq' : (g (gInv a2) == a2) = false := Bool.eq_false_iff.mpr hgeq
            simp only [hgeq', Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
            exact evalSpec_mono (evalSpec_constWord A [true] _) (by omega)
    · refine evalSpec_mono (evalSpec_ite (evalSpec_var0 A a1 (a2 :: [x]))
        (cb := MgI.clock a2.length + Mg.clock (gInv a2).length +
          MfI.clock (gInv a2).length + Mf.clock (fInv (gInv a2)).length + 25) ?_) (by omega)
      cases ha1 : a1.isEmpty with
      | false =>
          simp only [s2, ha1, Bool.false_eq_true, ↓reduceIte]
          exact evalSpec_mono (evalSpec_var1 A a1 a2 [x]) (by omega)
      | true =>
          simp only [s2, ha1, ↓reduceIte]
          have hgI := evalSpec_call (evalSpec_var1 A a1 a2 [x]) (hMgI a2)
          have hgC := evalSpec_call (evalSpec_var0 A (gInv a2) (a1 :: a2 :: [x])) (hMg (gInv a2))
          have hge := evalSpec_eqWord hgC (evalSpec_var2 A (gInv a2) a1 a2 [x])
          refine evalSpec_mono (evalSpec_letIn hgI
            (evalSpec_ite hge (cb := MfI.clock (gInv a2).length + Mf.clock (fInv (gInv a2)).length + 14) ?_))
            (by omega)
          by_cases hgeq : (g (gInv a2) == a2) = true
          · simp only [hgeq, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true]
            have hfI := evalSpec_call (evalSpec_var0 A (gInv a2) (a1 :: a2 :: [x])) (hMfI (gInv a2))
            have hfC := evalSpec_call (evalSpec_var0 A (fInv (gInv a2)) (gInv a2 :: a1 :: a2 :: [x]))
              (hMf (fInv (gInv a2)))
            have hfe := evalSpec_eqWord hfC (evalSpec_var1 A (fInv (gInv a2)) (gInv a2) (a1 :: a2 :: [x]))
            refine evalSpec_mono (evalSpec_letIn hfI (evalSpec_ite hfe (cb := 1) ?_)) (by omega)
            by_cases hfeq : (f (fInv (gInv a2)) == gInv a2) = true
            · simp only [hfeq, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true]
              exact evalSpec_var0 A (fInv (gInv a2)) (gInv a2 :: a1 :: a2 :: [x])
            · have hfeq' : (f (fInv (gInv a2)) == gInv a2) = false := Bool.eq_false_iff.mpr hfeq
              simp only [hfeq', Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
              exact evalSpec_var3 A (fInv (gInv a2)) (gInv a2) a1 a2 [x]
          · have hgeq' : (g (gInv a2) == a2) = false := Bool.eq_false_iff.mpr hgeq
            simp only [hgeq', Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
            exact evalSpec_mono (evalSpec_var2 A (gInv a2) a1 a2 [x]) (by omega)
  have hs2_le : ∀ (a1 a2 : Word), (s2 a1 a2).length ≤ a2.length := by
    intro a1 a2; dsimp only [s2]
    split_ifs with he hg hf
    · have hgeq : g (gInv a2) = a2 := beq_iff_eq.mp hg
      have hfeq : f (fInv (gInv a2)) = gInv a2 := beq_iff_eq.mp hf
      have h1 : (gInv a2).length < a2.length := by have := hliG (gInv a2); rw [hgeq] at this; exact this
      have h2 : (fInv (gInv a2)).length < (gInv a2).length := by
        have := hliF (fInv (gInv a2)); rw [hfeq] at this; exact this
      omega
    · exact le_refl _
    · exact le_refl _
    · exact le_refl _
  have hloop : ∀ (k : Nat) (fuel : Nat) (a1 a2 : Word),
      a2.length ≤ x.length → k * (stepCost x.length + 1) + 1 ≤ fuel →
      let r := evalLoop A fuel k step1 step2 a1 a2 [x]
      r.ok = true ∧ r.val = (iterPair s1 s2 k (a1, a2)).1 ∧
        fuel - (k * (stepCost x.length + 1) + 1) ≤ r.remFuel := by
    intro k
    induction k with
    | zero =>
        intro fuel a1 a2 _ hfuel
        cases fuel with
        | zero => omega
        | succ fuel => simp [evalLoop, iterPair]
    | succ k ih =>
        intro fuel a1 a2 ha2 hfuel
        cases fuel with
        | zero => omega
        | succ fuel =>
            obtain ⟨hs1_sp, hs2_sp⟩ := hs_spec a1 a2 ha2
            have hmul : (k + 1) * (stepCost x.length + 1) =
                k * (stepCost x.length + 1) + (stepCost x.length + 1) := by ring
            have hhalf_le : cStep / 2 * (x.length + 1) ^ dStep + cStep / 2 +
                (cStep / 2 * (x.length + 1) ^ dStep + cStep / 2) ≤ stepCost x.length := by
              have hdiv : cStep / 2 + cStep / 2 = cStep := by dsimp only [cStep]; omega
              dsimp only [stepCost]
              have hr : cStep / 2 * (x.length + 1) ^ dStep + cStep / 2 +
                  (cStep / 2 * (x.length + 1) ^ dStep + cStep / 2) =
                  (cStep / 2 + cStep / 2) * (x.length + 1) ^ dStep + (cStep / 2 + cStep / 2) := by ring
              rw [hr, hdiv]
            have h1 := evalWExpr_of_evalSpec (fuel := fuel) hs1_sp (by omega)
            have h2 := evalWExpr_of_evalSpec (fuel := (evalWExpr A fuel step1 (a1 :: a2 :: [x])).remFuel)
              hs2_sp (by omega)
            have hnext_fuel : k * (stepCost x.length + 1) + 1 ≤
                (evalWExpr A (evalWExpr A fuel step1 (a1 :: a2 :: [x])).remFuel step2
                  (a1 :: a2 :: [x])).remFuel := by omega
            have hrec := ih _ (s1 a1 a2) (s2 a1 a2) (le_trans (hs2_le a1 a2) ha2) hnext_fuel
            simp only [evalLoop, iterPair, min_evalWExpr_remFuel₂, min_evalWExpr_remFuel,
              h1.1, h1.2.1, h2.1, h2.2.1, Bool.true_and]
            exact ⟨hrec.1, hrec.2.1, by omega⟩
  have hiter_spec : EvalSpec A
      (.iter (.consBit false (.var 0)) (.constWord []) (.var 0) step1 step2) [x]
      (if bhInR1 f fInv g gInv x then [true] else [false])
      ((x.length + 1) * (stepCost x.length + 1) + 6) := by
    unfold EvalSpec
    let f0 := (x.length + 1) * (stepCost x.length + 1) + 5
    have hsucc : (x.length + 1) * (stepCost x.length + 1) + 6 = f0 + 1 := rfl
    rw [hsucc]
    have hc := evalWExpr_of_evalSpec (fuel := f0)
      (evalSpec_consBit (b := false) (evalSpec_var0 A x [])) (by dsimp [f0]; omega)
    have hi1 := evalWExpr_of_evalSpec
      (fuel := (evalWExpr A f0 (.consBit false (.var 0)) [x]).remFuel)
      (evalSpec_constWord A [] [x]) (by dsimp [f0] at *; omega)
    have hi2 := evalWExpr_of_evalSpec
      (fuel := (evalWExpr A (evalWExpr A f0 (.consBit false (.var 0)) [x]).remFuel (.constWord []) [x]).remFuel)
      (evalSpec_var0 A x []) (by dsimp [f0] at *; omega)
    have hrun := hloop (x.length + 1)
      (evalWExpr A (evalWExpr A (evalWExpr A f0 (.consBit false (.var 0)) [x]).remFuel (.constWord []) [x]).remFuel
        (.var 0) [x]).remFuel [] x (le_refl _) (by dsimp [f0] at *; omega)
    simp only [evalWExpr, min_evalWExpr_remFuel₃, min_evalWExpr_remFuel₂, min_evalWExpr_remFuel,
      hc.1, hc.2.1, hi1.1, hi1.2.1, hi2.1, hi2.2.1, List.length_cons, Bool.true_and]
    exact ⟨hrun.1, by rw [hrun.2.1, hiter_val]⟩
  have hfinal := evalSpec_letIn hiter_spec
    (evalSpec_eqWord (evalSpec_var0 A _ [x]) (evalSpec_constWord A [true] _))
  have hfinal_val : (if (if bhInR1 f fInv g gInv x then [true] else [false]) == [true]
      then [true] else []) = (if bhInR1 f fInv g gInv x then [true] else []) := by
    cases bhInR1 f fInv g gInv x <;> rfl
  rw [hfinal_val] at hfinal
  refine ⟨_, ?_, hfinal⟩
  have hpow : (x.length + 1) * (x.length + 1) ^ dStep = (x.length + 1) ^ (dStep + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have h1p : (x.length + 1) ≤ (x.length + 1) ^ (dStep + 1) := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.succ_pos dStep)
  have hstep_exp : (x.length + 1) * (stepCost x.length + 1) =
      cStep * (x.length + 1) ^ (dStep + 1) + (cStep + 1) * (x.length + 1) := by
    dsimp only [stepCost]; rw [← hpow]; ring
  have h2c : (cStep + 1) * (x.length + 1) ≤ (cStep + 1) * (x.length + 1) ^ (dStep + 1) :=
    Nat.mul_le_mul_left _ h1p
  have htot_exp : (2 * cStep + 20) * (x.length + 1) ^ (dStep + 1) =
      cStep * (x.length + 1) ^ (dStep + 1) + (cStep + 1) * (x.length + 1) ^ (dStep + 1) +
      19 * (x.length + 1) ^ (dStep + 1) := by ring
  have h19 : 19 ≤ 19 * (x.length + 1) ^ (dStep + 1) :=
    Nat.le_mul_of_pos_right 19 (Nat.one_le_pow _ _ (Nat.succ_pos _))
  omega

/-- Conditional branching of two `PolyFnRel A` functions on a `PolyFnRel A` Boolean test
(represented as non-empty vs. empty word) is `PolyFnRel A`. -/
theorem polyFnRel_ite {A : Oracle} {cond : Word → Bool} {f t : Word → Word}
    (hc : PolyFnRel A (fun x => if cond x then [true] else []))
    (ht : PolyFnRel A t) (hf : PolyFnRel A f) :
    PolyFnRel A (fun x => if cond x then t x else f x) := by
  rcases hc with ⟨Mc, hMc⟩; rcases ht with ⟨Mt, hMt⟩; rcases hf with ⟨Mf, hMf⟩
  let D := max (max Mc.deg Mt.deg) Mf.deg
  let C := Mc.coeff + Mt.coeff + Mf.coeff + Mc.coeff + Mt.coeff + Mf.coeff + 10
  refine polyFnRel_of_evalSpec A (fun x => if cond x then t x else f x)
    (.ite Mc.expr Mt.expr Mf.expr) C D fun x => ?_
  have hspec := evalSpec_ite (hMc x) (cb := max (Mt.clock x.length) (Mf.clock x.length))
    (et := Mt.expr) (ee := Mf.expr) (v := if cond x then t x else f x) (by
      cases hcx : cond x with
      | true =>
          simp only [hcx, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true]
          exact evalSpec_mono (hMt x) (le_max_left _ _)
      | false =>
          simp only [hcx, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
          exact evalSpec_mono (hMf x) (le_max_right _ _))
  refine ⟨_, ?_, hspec⟩
  have h1 : (x.length + 1) ^ Mc.deg ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have h2 : (x.length + 1) ^ Mt.deg ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have h3 : (x.length + 1) ^ Mf.deg ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
  have hm1 := Nat.mul_le_mul_left Mc.coeff h1
  have hm2 := Nat.mul_le_mul_left Mt.coeff h2
  have hm3 := Nat.mul_le_mul_left Mf.coeff h3
  have hdist : C * (x.length + 1) ^ D =
      Mc.coeff * (x.length + 1) ^ D + Mt.coeff * (x.length + 1) ^ D + Mf.coeff * (x.length + 1) ^ D +
      (Mc.coeff + Mt.coeff + Mf.coeff + 10) * (x.length + 1) ^ D := by dsimp [C]; ring
  have hrest := Nat.le_mul_of_pos_right (Mc.coeff + Mt.coeff + Mf.coeff + 10)
    (Nat.one_le_pow D (x.length + 1) (Nat.succ_pos _))
  simp only [OracleWProg.clock]
  omega

/-- **Constructive Berman–Hartmanis Cantor–Bernstein Theorem:**
Any two languages `L₁, L₂` admitting `1`-to-`1`, strictly length-increasing, `P^A`-invertible
`PolyFnRel A` reductions in both directions are `P^A`-isomorphic (`PolyIsoRel A L₁ L₂`). -/
theorem polyIsoRel_of_two_invertible_li_reductions {A : Oracle} {L₁ L₂ : Word → Bool}
    {f g : Word → Word}
    (hf : PolyFnRel A f) (hfInv : IsPolyInvertibleRel A f)
    (hliF : ∀ x : Word, x.length < (f x).length) (hredF : ∀ x : Word, L₁ x = L₂ (f x))
    (hg : PolyFnRel A g) (hgInv : IsPolyInvertibleRel A g)
    (hliG : ∀ y : Word, y.length < (g y).length) (hredG : ∀ y : Word, L₂ y = L₁ (g y)) :
    PolyIsoRel A L₁ L₂ := by
  rcases hfInv with ⟨fInv, hfInvPoly, hfInvEq⟩
  rcases hgInv with ⟨gInv, hgInvPoly, hgInvEq⟩
  have hR1 := bhInR1_polyFnRel hf hfInvPoly hg hgInvPoly hliF hliG
  have hbhMap : PolyFnRel A (bhMap f fInv g gInv) := polyFnRel_ite hR1 hf hgInvPoly
  -- Build `bhInR2` via `PolyFnRel A` using `f`, `fInv`, and `bhInR1`:
  have hR2 : PolyFnRel A (fun y => if bhInR2 f fInv g gInv y then [true] else []) := by
    have hcomp := polyFnRel_comp hfInvPoly hR1
    have htest : PolyFnRel A (fun y => if (f (fInv y) == y) then [true] else []) := by
      have hff := polyFnRel_comp hfInvPoly hf
      rcases hff with ⟨Mff, hMff⟩
      refine polyFnRel_of_evalSpec A (fun y => if (f (fInv y) == y) then [true] else [])
        (.eqWord Mff.expr (.var 0)) (Mff.coeff + 5) Mff.deg fun y => ?_
      refine ⟨_, ?_, evalSpec_eqWord (hMff y) (evalSpec_var0 A y [])⟩
      have h1p : 1 ≤ (y.length + 1) ^ Mff.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hdist : (Mff.coeff + 5) * (y.length + 1) ^ Mff.deg =
          Mff.coeff * (y.length + 1) ^ Mff.deg + 5 * (y.length + 1) ^ Mff.deg := by ring
      simp only [OracleWProg.clock]; omega
    have hconstNil : PolyFnRel A (fun _ => ([] : Word)) :=
      polyFnRel_of_evalSpec A (fun _ => []) (.constWord []) 1 0 fun y =>
        ⟨1, by simp, evalSpec_constWord A [] [y]⟩
    have hite := polyFnRel_ite htest hcomp hconstNil
    have heq : (fun y => if bhInR2 f fInv g gInv y then [true] else []) =
        (fun y => if (f (fInv y) == y) then (if bhInR1 f fInv g gInv (fInv y) then [true] else [])
          else []) := by
      funext y; cases h : (f (fInv y) == y) <;> simp [bhInR2, h]
    rw [heq]; exact hite
  have hbhMapInv : PolyFnRel A (bhMapInv f fInv g gInv) := polyFnRel_ite hR2 hfInvPoly hg
  exact ⟨bhMap f fInv g gInv, bhMapInv f fInv g gInv, hbhMap, hbhMapInv,
    bhMapInv_bhMap hliF hliG hfInvEq, bhMap_bhMapInv hliF hliG hgInvEq,
    bhMap_preserves_lang hliF hliG hredF hredG⟩

/-- Helper turning any `PolyFnRel A` reduction `r : L₁ ≤ L₂` into a `1`-to-`1`, strictly
length-increasing, `P^A`-invertible reduction whenever `L₂` is `P^A`-paddable. -/
theorem padded_invertible_li_reduction {A : Oracle} {L₁ L₂ : Word → Bool} {r : Word → Word}
    (hr : PolyFnRel A r) (hred : ∀ x : Word, L₁ x = L₂ (r x))
    (hpad : IsPolyPaddableRel A L₂) :
    ∃ f : Word → Word, PolyFnRel A f ∧ IsPolyInvertibleRel A f ∧
      (∀ x : Word, x.length < (f x).length) ∧ (∀ x : Word, L₁ x = L₂ (f x)) := by
  rcases hpad with ⟨pad, unpad, hpadPoly, hunpadPoly, hpadMem, hunpadEq, hpadLen⟩
  have hpair : PolyFnRel A (fun x => pairWord (r x) x) := by
    rcases hr with ⟨Mr, hMr⟩
    let dr := max Mr.deg 1
    let Cr := 2 * Mr.coeff + maxConstLen Mr.expr + 2 * Mr.coeff + 3
    let C := 45 * Cr + Mr.coeff + 100
    refine polyFnRel_of_evalSpec A (fun x => pairWord (r x) x)
      (.letIn (.var 0) (.letIn (.call (.var 0) Mr.expr) pairEnvExpr)) C dr fun x => ?_
    have hcall := evalSpec_call (evalSpec_var0 A x [x]) (hMr x)
    have hp := evalSpec_pairEnvExpr A (r x) x [x]
    have hfull := evalSpec_letIn (evalSpec_var0 A x []) (evalSpec_letIn hcall hp)
    have hrlen : (r x).length ≤ Cr * (x.length + 1) ^ dr := by
      have h := oracleWProg_eval_length_le Mr A x
      have hrx : r x = Mr.eval A x := ((hMr x).2).symm
      rw [hrx]; exact h
    have hpow : (x.length + 1) ^ Mr.deg ≤ (x.length + 1) ^ dr :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have h1p : 1 ≤ (x.length + 1) ^ dr := Nat.one_le_pow _ _ (Nat.succ_pos _)
    refine ⟨_, ?_, hfull⟩
    have hm1 := Nat.mul_le_mul_left 44 hrlen
    have hm2 := Nat.mul_le_mul_left Mr.coeff hpow
    have hdist : C * (x.length + 1) ^ dr =
        45 * (Cr * (x.length + 1) ^ dr) + Mr.coeff * (x.length + 1) ^ dr + 100 * (x.length + 1) ^ dr := by
      dsimp [C]; ring
    simp only [OracleWProg.clock]
    omega
  have hfPoly : PolyFnRel A (fun x => pad (r x) x) := by
    have hcomp := polyFnRel_comp hpair hpadPoly
    have heq : (fun x => pad (r x) x) =
        (fun x => match unpairWord (pairWord (r x) x) with | some (a, b) => pad a b | none => []) := by
      funext x; simp [unpairWord_pairWord]
    rw [heq]; exact hcomp
  refine ⟨fun x => pad (r x) x, hfPoly, ⟨unpad, hunpadPoly, fun x => hunpadEq (r x) x⟩,
    fun x => by dsimp only; have := hpadLen (r x) x; omega,
    fun x => by rw [hpadMem, hred]⟩

/-- **Berman–Hartmanis Padding Theorem:**
Any two `P^A`-paddable languages `L₁, L₂` that are `P^A`-many-one interreducible are
`P^A`-isomorphic (`PolyIsoRel A L₁ L₂`). -/
theorem berman_hartmanis_paddable_iso {A : Oracle} {L₁ L₂ : Word → Bool}
    (hpad1 : IsPolyPaddableRel A L₁) (hpad2 : IsPolyPaddableRel A L₂)
    (h12 : ∃ r₁ : Word → Word, PolyFnRel A r₁ ∧ ∀ x : Word, L₁ x = L₂ (r₁ x))
    (h21 : ∃ r₂ : Word → Word, PolyFnRel A r₂ ∧ ∀ y : Word, L₂ y = L₁ (r₂ y)) :
    PolyIsoRel A L₁ L₂ := by
  rcases h12 with ⟨r₁, hr₁, hred₁⟩
  rcases h21 with ⟨r₂, hr₂, hred₂⟩
  obtain ⟨f, hf, hfInv, hliF, hredF⟩ := padded_invertible_li_reduction hr₁ hred₁ hpad2
  obtain ⟨g, hg, hgInv, hliG, hredG⟩ := padded_invertible_li_reduction hr₂ hred₂ hpad1
  exact polyIsoRel_of_two_invertible_li_reductions hf hfInv hliF hredF hg hgInv hliG hredG

/-! ### Explicit `P^A`-Paddability of `univNP A` -/

/-- Soundness of `unpair5`: if `unpair5 inst = some (c, x, b, wb, p)`, then
`inst = mkUnivInst c x b wb p`. -/
theorem unpair5_sound {inst code x bud witBud pad : Word}
    (h : unpair5 inst = some (code, x, bud, witBud, pad)) :
    inst = mkUnivInst code x bud witBud pad := by
  unfold unpair5 at h
  rcases h1 : unpairWord inst with _ | ⟨c1, r1⟩; · simp [h1] at h
  simp only [h1] at h
  rcases h2 : unpairWord r1 with _ | ⟨x1, r2⟩; · simp [h2] at h
  simp only [h2] at h
  rcases h3 : unpairWord r2 with _ | ⟨b1, r3⟩; · simp [h3] at h
  simp only [h3] at h
  rcases h4 : unpairWord r3 with _ | ⟨wb1, pd1⟩; · simp [h4] at h
  simp only [h4, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [unpairWord_sound h1, unpairWord_sound h2, unpairWord_sound h3, unpairWord_sound h4]
  rfl

/-- Invalid-instance padding encoding `(inst, y)` into a word with `unpairWord = none`. -/
def invalidUnivPad (inst y : Word) : Word :=
  let w := pairWord inst y
  unaryWord (w.length + 1) ++ w

/-- `invalidUnivPad inst y` always fails `unpairWord` (hence fails `unpair5`), preserving
non-membership in `univNP A`. -/
theorem unpairWord_invalidUnivPad (inst y : Word) : unpairWord (invalidUnivPad inst y) = none := by
  unfold invalidUnivPad unpairWord
  rw [parseUnaryWord_append]
  simp

/-- `invalidUnivPad inst y` is strictly longer than `inst.length + y.length`. -/
theorem invalidUnivPad_length_gt (inst y : Word) :
    inst.length + y.length < (invalidUnivPad inst y).length := by
  simp [invalidUnivPad, unaryWord, pairWord]; omega

/-- Explicit padding function for `univNP A`: embeds `y` inside the 5th component on valid
`unpair5` tuples and uses `invalidUnivPad` on malformed inputs. -/
def univPad (inst y : Word) : Word :=
  match unpair5 inst with
  | some (code, x, bud, witBud, oldPad) => mkUnivInst code x bud witBud (pairWord oldPad y)
  | none => invalidUnivPad inst y

/-- Explicit unpadding function recovering `y` from `univPad inst y`. -/
def univUnpad (z : Word) : Word :=
  match unpair5 z with
  | some (_, _, _, _, p5) =>
      match unpairWord p5 with
      | some (_, y) => y
      | none => []
  | none =>
      match parseUnaryWord z with
      | some (_, rest) =>
          match unpairWord rest with
          | some (_, y) => y
          | none => []
      | none => []

/-- `univPad` preserves membership in `univNP A` on all inputs. -/
theorem univNP_univPad (A : Oracle) (inst y : Word) : univNP A (univPad inst y) = univNP A inst := by
  unfold univPad univNP
  cases h5 : unpair5 inst with
  | none =>
      have hu : unpair5 (invalidUnivPad inst y) = none := by
        simp [unpair5, unpairWord_invalidUnivPad]
      simp [hu]
  | some tup =>
      rcases tup with ⟨code, x, bud, witBud, oldPad⟩
      simp [unpair5_mkUnivInst]

/-- `univUnpad` is an exact left inverse of `univPad inst`. -/
theorem univUnpad_univPad (inst y : Word) : univUnpad (univPad inst y) = y := by
  unfold univPad univUnpad
  cases h5 : unpair5 inst with
  | none =>
      have hu : unpair5 (invalidUnivPad inst y) = none := by
        simp [unpair5, unpairWord_invalidUnivPad]
      rw [hu]
      simp [invalidUnivPad, parseUnaryWord_append, unpairWord_pairWord]
  | some tup =>
      rcases tup with ⟨code, x, bud, witBud, oldPad⟩
      simp [unpair5_mkUnivInst, unpairWord_pairWord]

/-- `univPad inst y` strictly exceeds `inst.length + y.length`. -/
theorem univPad_length_gt (inst y : Word) : inst.length + y.length < (univPad inst y).length := by
  unfold univPad
  cases h5 : unpair5 inst with
  | none => exact invalidUnivPad_length_gt inst y
  | some tup =>
      rcases tup with ⟨code, x, bud, witBud, oldPad⟩
      have hinst := unpair5_sound h5
      rw [hinst]
      simp only [mkUnivInst, pairWord, unaryWord, List.length_append, List.length_replicate,
        List.length_singleton]
      omega

private def invalidUnivPadBranch (d : Nat) : OracleWExpr :=
  .letIn (.var d) (.letIn (.consBit true (unaryLenExpr (.var 0))) concatTwoExpr)

private def mkUniv5Expr : OracleWExpr :=
  .letIn (.letIn (.var 8) (.letIn (.var 1) pairEnvExpr))
    (.letIn (.letIn (.var 0) (.letIn (.var 3) pairEnvExpr))
      (.letIn (.letIn (.var 0) (.letIn (.var 6) pairEnvExpr))
        (.letIn (.letIn (.var 0) (.letIn (.var 9) pairEnvExpr))
          (.letIn (.var 0) (.letIn (.var 12) pairEnvExpr)))))

/-- Clocked `OracleWExpr` computing
`fun z => match unpairWord z with | some (inst, y) => univPad inst y | none => []`. -/
def univPadPairExpr : OracleWExpr :=
  .ite (isValidPairExpr (.var 0))
    (.letIn (unpairFstExpr (.var 0))
      (.letIn (unpairSndExpr (.var 1))
        (.ite (isValidPairExpr (.var 1))
          (.letIn (unpairFstExpr (.var 1))
            (.letIn (unpairSndExpr (.var 2))
              (.ite (isValidPairExpr (.var 0))
                (.letIn (unpairFstExpr (.var 0))
                  (.letIn (unpairSndExpr (.var 1))
                    (.ite (isValidPairExpr (.var 0))
                      (.letIn (unpairFstExpr (.var 0))
                        (.letIn (unpairSndExpr (.var 1))
                          (.ite (isValidPairExpr (.var 0))
                            (.letIn (unpairFstExpr (.var 0))
                              (.letIn (unpairSndExpr (.var 1)) mkUniv5Expr))
                            (invalidUnivPadBranch 8))))
                      (invalidUnivPadBranch 6))))
                (invalidUnivPadBranch 4))))
          (invalidUnivPadBranch 2))))
    (.constWord [])

private def univUnpadFallbackExpr : OracleWExpr :=
  .letIn (parseUnaryCountExpr (.var 0))
    (.ite (.eqWord (.headWord (.var 0)) (.constWord [true]))
      (.letIn (dropExpr (.var 0) (.var 1))
        (.ite (isValidPairExpr (.var 0)) (unpairSndExpr (.var 0)) (.constWord [])))
      (.constWord []))

/-- Clocked `OracleWExpr` computing `univUnpad z` in `[z]`. -/
def univUnpadExpr : OracleWExpr :=
  .ite (isValidPairExpr (.var 0))
    (.letIn (unpairSndExpr (.var 0))
      (.ite (isValidPairExpr (.var 0))
        (.letIn (unpairSndExpr (.var 0))
          (.ite (isValidPairExpr (.var 0))
            (.letIn (unpairSndExpr (.var 0))
              (.ite (isValidPairExpr (.var 0))
                (.letIn (unpairSndExpr (.var 0))
                  (.ite (isValidPairExpr (.var 0)) (unpairSndExpr (.var 0)) (.constWord [])))
                (.call (.var 3) univUnpadFallbackExpr)))
            (.call (.var 2) univUnpadFallbackExpr)))
        (.call (.var 1) univUnpadFallbackExpr)))
    univUnpadFallbackExpr

private theorem evalSpec_invalidUnivPad_env (A : Oracle) (inst y : Word) (d : Nat) (env : List Word)
    (hvar : env.getD d [] = pairWord inst y) :
    EvalSpec A (invalidUnivPadBranch d) env (invalidUnivPad inst y) (44 * (pairWord inst y).length + 80) := by
  unfold invalidUnivPadBranch
  let w := pairWord inst y
  have hvd : EvalSpec A (.var d) env w 1 := by rw [show w = env.getD d [] from hvar.symm]; exact evalSpec_var A d env
  have hun : EvalSpec A (.consBit true (unaryLenExpr (.var 0))) (w :: env) (unaryWord (w.length + 1))
      (12 * w.length + 11) := by
    have h1 := evalSpec_consBit (b := true) (evalSpec_unaryLenExpr (evalSpec_var0 A w env))
    have hrew : true :: unaryWord w.length = unaryWord (w.length + 1) := by simp [unaryWord, List.replicate_succ]
    rw [hrew] at h1
    exact evalSpec_mono h1 (by omega)
  have hcat := evalSpec_concatTwoExpr A (unaryWord (w.length + 1)) w env
  have hfull := evalSpec_letIn hvd (evalSpec_letIn hun hcat)
  simp only [unaryWord_length] at hfull
  exact evalSpec_mono hfull (by dsimp only [w]; omega)

private theorem evalSpec_ite_isValid_none {A : Oracle} {ec et ee : OracleWExpr} {env : List Word}
    {vc v : Word} {cc ce c : Nat} (hc : EvalSpec A ec env vc cc)
    (hemp : vc.isEmpty = false → False) (he : EvalSpec A ee env v ce) (hbd : cc + ce + 1 ≤ c) :
    EvalSpec A (.ite ec et ee) env v c := by
  have hve : vc.isEmpty = true := by
    cases h : vc.isEmpty with
    | false => exact absurd h hemp
    | true => rfl
  refine evalSpec_mono (evalSpec_ite hc (cb := ce) ?_) hbd
  rw [hve]; exact he

/-- `univPadPairExpr` computes `univPad` on paired inputs in linear time (`PolyFnRel A`). -/
theorem univPadPair_polyFnRel (A : Oracle) :
    PolyFnRel A (fun z => match unpairWord z with | some (inst, y) => univPad inst y | none => []) := by
  refine polyFnRel_of_evalSpec A
    (fun z => match unpairWord z with | some (inst, y) => univPad inst y | none => [])
    univPadPairExpr 2200 1 fun z => ?_
  have h1p : 2000 * z.length + 1800 ≤ 2200 * (z.length + 1) ^ 1 + 2200 + 1 := by
    simp only [Nat.pow_one]; omega
  refine ⟨2000 * z.length + 1800, h1p, ?_⟩
  unfold univPadPairExpr
  obtain ⟨v0, hv0_iff, hv0_spec⟩ := evalSpec_isValidPairExpr (evalSpec_var0 A z [])
  cases hu0 : unpairWord z with
  | none =>
      exact evalSpec_ite_isValid_none hv0_spec (fun h => by have := hv0_iff.mp h; simp [hu0] at this)
        (evalSpec_constWord A [] [z]) (by omega)
  | some p0 =>
      rcases p0 with ⟨inst, y⟩
      dsimp only
      have hv0_ne : v0.isEmpty = false := hv0_iff.mpr (by simp [hu0])
      have hlen0 := unpairWord_lengths_le hu0
      have hz_eq : z = pairWord inst y := unpairWord_sound hu0
      refine evalSpec_mono (evalSpec_ite hv0_spec (cb := 1950 * z.length + 1700) ?_) (by clear * - hlen0; omega)
      rw [hv0_ne]
      have hinst := evalSpec_unpairFstExpr (evalSpec_var0 A z []) hu0
      have hy := evalSpec_unpairSndExpr (evalSpec_var1 A inst z []) hu0
      refine evalSpec_mono (evalSpec_letIn hinst (evalSpec_letIn hy (c₂ := 1820 * z.length + 1600) ?_))
        (by clear * - hlen0; omega)
      obtain ⟨v1, hv1_iff, hv1_spec⟩ := evalSpec_isValidPairExpr (evalSpec_var1 A y inst [z])
      cases hu1 : unpairWord inst with
      | none =>
          have hpad : univPad inst y = invalidUnivPad inst y := by simp [univPad, unpair5, hu1]
          rw [hpad]
          exact evalSpec_ite_isValid_none hv1_spec (fun h => by have := hv1_iff.mp h; simp [hu1] at this)
            (evalSpec_invalidUnivPad_env A inst y 2 (y :: inst :: [z]) (by simp [hz_eq]))
            (by rw [← hz_eq]; clear * - hlen0; omega)
      | some p1 =>
          rcases p1 with ⟨code, r1⟩
          have hv1_ne : v1.isEmpty = false := hv1_iff.mpr (by simp [hu1])
          have hlen1 := unpairWord_lengths_le hu1
          refine evalSpec_mono (evalSpec_ite hv1_spec (cb := 1750 * z.length + 1500) ?_)
            (by clear * - hlen0 hlen1; omega)
          rw [hv1_ne]
          have hcode := evalSpec_unpairFstExpr (evalSpec_var1 A y inst [z]) hu1
          have hr1 := evalSpec_unpairSndExpr (evalSpec_var2 A code y inst [z]) hu1
          refine evalSpec_mono (evalSpec_letIn hcode (evalSpec_letIn hr1 (c₂ := 1620 * z.length + 1400) ?_))
            (by clear * - hlen0 hlen1; omega)
          obtain ⟨v2, hv2_iff, hv2_spec⟩ := evalSpec_isValidPairExpr (evalSpec_var0 A r1 (code :: y :: inst :: [z]))
          cases hu2 : unpairWord r1 with
          | none =>
              have hpad : univPad inst y = invalidUnivPad inst y := by simp [univPad, unpair5, hu1, hu2]
              rw [hpad]
              exact evalSpec_ite_isValid_none hv2_spec (fun h => by have := hv2_iff.mp h; simp [hu2] at this)
                (evalSpec_invalidUnivPad_env A inst y 4 (r1 :: code :: y :: inst :: [z]) (by simp [hz_eq]))
                (by rw [← hz_eq]; clear * - hlen0 hlen1; omega)
          | some p2 =>
              rcases p2 with ⟨x, r2⟩
              have hv2_ne : v2.isEmpty = false := hv2_iff.mpr (by simp [hu2])
              have hlen2 := unpairWord_lengths_le hu2
              refine evalSpec_mono (evalSpec_ite hv2_spec (cb := 1550 * z.length + 1300) ?_)
                (by clear * - hlen0 hlen1 hlen2; omega)
              rw [hv2_ne]
              have hx := evalSpec_unpairFstExpr (evalSpec_var0 A r1 (code :: y :: inst :: [z])) hu2
              have hr2 := evalSpec_unpairSndExpr (evalSpec_var1 A x r1 (code :: y :: inst :: [z])) hu2
              refine evalSpec_mono (evalSpec_letIn hx (evalSpec_letIn hr2 (c₂ := 1420 * z.length + 1200) ?_))
                (by clear * - hlen0 hlen1 hlen2; omega)
              let env3 := r2 :: x :: r1 :: code :: y :: inst :: [z]
              obtain ⟨v3, hv3_iff, hv3_spec⟩ :=
                evalSpec_isValidPairExpr (evalSpec_var0 A r2 (x :: r1 :: code :: y :: inst :: [z]))
              cases hu3 : unpairWord r2 with
              | none =>
                  have hpad : univPad inst y = invalidUnivPad inst y := by simp [univPad, unpair5, hu1, hu2, hu3]
                  rw [hpad]
                  exact evalSpec_ite_isValid_none hv3_spec (fun h => by have := hv3_iff.mp h; simp [hu3] at this)
                    (evalSpec_invalidUnivPad_env A inst y 6 env3 (by simp [env3, hz_eq]))
                    (by rw [← hz_eq]; clear * - hlen0 hlen1 hlen2; omega)
              | some p3 =>
                  rcases p3 with ⟨bud, r3⟩
                  have hv3_ne : v3.isEmpty = false := hv3_iff.mpr (by simp [hu3])
                  have hlen3 := unpairWord_lengths_le hu3
                  refine evalSpec_mono (evalSpec_ite hv3_spec (cb := 1350 * z.length + 1100) ?_)
                    (by clear * - hlen0 hlen1 hlen2 hlen3; omega)
                  rw [hv3_ne]
                  have hbud := evalSpec_unpairFstExpr (evalSpec_var0 A r2 (x :: r1 :: code :: y :: inst :: [z])) hu3
                  have hr3 := evalSpec_unpairSndExpr (evalSpec_var1 A bud r2 (x :: r1 :: code :: y :: inst :: [z])) hu3
                  refine evalSpec_mono
                    (evalSpec_letIn hbud (evalSpec_letIn hr3 (c₂ := 1200 * z.length + 950) ?_))
                    (by clear * - hlen0 hlen1 hlen2 hlen3; omega)
                  let env4 := r3 :: bud :: env3
                  obtain ⟨v4, hv4_iff, hv4_spec⟩ := evalSpec_isValidPairExpr (evalSpec_var0 A r3 (bud :: env3))
                  cases hu4 : unpairWord r3 with
                  | none =>
                      have hpad : univPad inst y = invalidUnivPad inst y := by
                        simp [univPad, unpair5, hu1, hu2, hu3, hu4]
                      rw [hpad]
                      exact evalSpec_ite_isValid_none hv4_spec (fun h => by have := hv4_iff.mp h; simp [hu4] at this)
                        (evalSpec_invalidUnivPad_env A inst y 8 env4 (by simp [env4, env3, hz_eq]))
                        (by rw [← hz_eq]; clear * - hlen0 hlen1 hlen2 hlen3; omega)
                  | some p4 =>
                      rcases p4 with ⟨witBud, oldPad⟩
                      have hv4_ne : v4.isEmpty = false := hv4_iff.mpr (by simp [hu4])
                      have hlen4 := unpairWord_lengths_le hu4
                      refine evalSpec_mono (evalSpec_ite hv4_spec (cb := 1100 * z.length + 850) ?_)
                        (by clear * - hlen0 hlen1 hlen2 hlen3 hlen4; omega)
                      rw [hv4_ne]
                      have hwit := evalSpec_unpairFstExpr (evalSpec_var0 A r3 (bud :: env3)) hu4
                      have hop := evalSpec_unpairSndExpr (evalSpec_var1 A witBud r3 (bud :: env3)) hu4
                      refine evalSpec_mono
                        (evalSpec_letIn hwit (evalSpec_letIn hop (c₂ := 900 * z.length + 700) ?_))
                        (by clear * - hlen0 hlen1 hlen2 hlen3 hlen4; omega)
                      have hpad : univPad inst y = mkUnivInst code x bud witBud (pairWord oldPad y) := by
                        simp [univPad, unpair5, hu1, hu2, hu3, hu4]
                      rw [hpad]
                      unfold mkUniv5Expr
                      let env5 := oldPad :: witBud :: env4
                      let p5 := pairWord oldPad y
                      let q4 := pairWord witBud p5
                      let q3 := pairWord bud q4
                      let q2 := pairWord x q3
                      have hp5 : EvalSpec A (.letIn (.var 8) (.letIn (.var 1) pairEnvExpr)) env5 p5
                          (44 * oldPad.length + 64) :=
                        evalSpec_mono (evalSpec_letIn (evalSpec_var A 8 env5)
                          (evalSpec_letIn (evalSpec_var A 1 (y :: env5)) (evalSpec_pairEnvExpr A oldPad y env5)))
                          (by omega)
                      have hq4 : EvalSpec A (.letIn (.var 0) (.letIn (.var 3) pairEnvExpr)) (p5 :: env5) q4
                          (44 * witBud.length + 64) :=
                        evalSpec_mono (evalSpec_letIn (evalSpec_var0 A p5 env5)
                          (evalSpec_letIn (evalSpec_var A 3 (p5 :: p5 :: env5))
                            (evalSpec_pairEnvExpr A witBud p5 (p5 :: env5)))) (by omega)
                      have hq3 : EvalSpec A (.letIn (.var 0) (.letIn (.var 6) pairEnvExpr)) (q4 :: p5 :: env5) q3
                          (44 * bud.length + 64) :=
                        evalSpec_mono (evalSpec_letIn (evalSpec_var0 A q4 (p5 :: env5))
                          (evalSpec_letIn (evalSpec_var A 6 (q4 :: q4 :: p5 :: env5))
                            (evalSpec_pairEnvExpr A bud q4 (q4 :: p5 :: env5)))) (by omega)
                      have hq2 : EvalSpec A (.letIn (.var 0) (.letIn (.var 9) pairEnvExpr)) (q3 :: q4 :: p5 :: env5) q2
                          (44 * x.length + 64) :=
                        evalSpec_mono (evalSpec_letIn (evalSpec_var0 A q3 (q4 :: p5 :: env5))
                          (evalSpec_letIn (evalSpec_var A 9 (q3 :: q3 :: q4 :: p5 :: env5))
                            (evalSpec_pairEnvExpr A x q3 (q3 :: q4 :: p5 :: env5)))) (by omega)
                      have hq1 : EvalSpec A (.letIn (.var 0) (.letIn (.var 12) pairEnvExpr))
                          (q2 :: q3 :: q4 :: p5 :: env5) (mkUnivInst code x bud witBud p5)
                          (44 * code.length + 64) :=
                        evalSpec_mono (evalSpec_letIn (evalSpec_var0 A q2 (q3 :: q4 :: p5 :: env5))
                          (evalSpec_letIn (evalSpec_var A 12 (q2 :: q2 :: q3 :: q4 :: p5 :: env5))
                            (evalSpec_pairEnvExpr A code q2 (q2 :: q3 :: q4 :: p5 :: env5)))) (by omega)
                      exact evalSpec_mono
                        (evalSpec_letIn hp5 (evalSpec_letIn hq4 (evalSpec_letIn hq3 (evalSpec_letIn hq2 hq1))))
                        (by clear * - hlen0 hlen1 hlen2 hlen3 hlen4; omega)

private theorem evalSpec_univUnpad_fallback (A : Oracle) (z : Word) :
    EvalSpec A univUnpadFallbackExpr [z]
      (match parseUnaryWord z with
       | some (_, rest) => match unpairWord rest with | some (_, y) => y | none => []
       | none => [])
      (160 * z.length + 140) := by
  unfold univUnpadFallbackExpr
  have hp := evalSpec_parseUnaryCountExpr (evalSpec_var0 A z [])
  cases hu : parseUnaryWord z with
  | none =>
      rw [hu] at hp; dsimp only at hp
      have hc : EvalSpec A (.eqWord (.headWord (.var 0)) (.constWord [true]))
          ((false :: List.replicate z.length true) :: [z]) [] 4 := by
        simpa [List.take] using evalSpec_eqWord
          (evalSpec_headWord (evalSpec_var0 A (false :: List.replicate z.length true) [z]))
          (evalSpec_constWord A [true] _)
      refine evalSpec_mono (evalSpec_letIn hp (evalSpec_ite hc (cb := 1) ?_)) (by omega)
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact evalSpec_constWord A [] _
  | some nr =>
      rcases nr with ⟨n, rest⟩
      rw [hu] at hp; dsimp only at hp
      have hz := parseUnaryWord_sound hu
      have hnle : n + 1 ≤ z.length := by rw [hz]; simp [unaryWord]
      let cnt := true :: List.replicate n true
      have hcnt_len : cnt.length = n + 1 := by simp [cnt]
      have hrest_eq : z.drop cnt.length = rest := by
        rw [hz, hcnt_len, unaryWord]
        have hlen_u : (List.replicate n true ++ [false]).length = n + 1 := by simp
        rw [← hlen_u, List.drop_left]
      have hrest_le : rest.length ≤ z.length := by rw [← hrest_eq, List.length_drop]; omega
      have hc : EvalSpec A (.eqWord (.headWord (.var 0)) (.constWord [true])) (cnt :: [z]) [true] 4 := by
        simpa [cnt, List.take] using evalSpec_eqWord
          (evalSpec_headWord (evalSpec_var0 A cnt [z])) (evalSpec_constWord A [true] _)
      refine evalSpec_mono (evalSpec_letIn hp (evalSpec_ite hc (cb := 120 * z.length + 110) ?_)) (by omega)
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hdrop := evalSpec_dropExpr (evalSpec_var0 A cnt [z]) (evalSpec_var1 A cnt z [])
      rw [hrest_eq] at hdrop
      obtain ⟨vp, hvp_iff, hvp_spec⟩ := evalSpec_isValidPairExpr (evalSpec_var0 A rest (cnt :: [z]))
      cases hup : unpairWord rest with
      | none =>
          refine evalSpec_mono (evalSpec_letIn hdrop (c₂ := 40 * rest.length + 40)
            (evalSpec_ite_isValid_none hvp_spec (fun h => by have := hvp_iff.mp h; simp [hup] at this)
              (evalSpec_constWord A [] _) (by omega))) ?_
          rw [hcnt_len]; omega
      | some p =>
          rcases p with ⟨a, y⟩
          have hvp_ne : vp.isEmpty = false := hvp_iff.mpr (by simp [hup])
          have hy := evalSpec_unpairSndExpr (evalSpec_var0 A rest (cnt :: [z])) hup
          refine evalSpec_mono (evalSpec_letIn hdrop (evalSpec_ite hvp_spec (cb := 54 * rest.length + 45) ?_)) ?_
          · rw [hvp_ne]; exact evalSpec_mono hy (by omega)
          · rw [hcnt_len]; omega

/-- `univUnpadExpr` computes `univUnpad` in linear time (`PolyFnRel A`). -/
theorem univUnpad_polyFnRel (A : Oracle) : PolyFnRel A univUnpad := by
  refine polyFnRel_of_evalSpec A univUnpad univUnpadExpr 1000 1 fun z => ?_
  have h1p : 900 * z.length + 800 ≤ 1000 * (z.length + 1) ^ 1 + 1000 + 1 := by
    simp only [Nat.pow_one]; omega
  refine ⟨900 * z.length + 800, h1p, ?_⟩
  unfold univUnpadExpr
  have hfb := evalSpec_univUnpad_fallback A z
  obtain ⟨v1, hv1_iff, hv1_spec⟩ := evalSpec_isValidPairExpr (evalSpec_var0 A z [])
  cases hu1 : unpairWord z with
  | none =>
      have hunp : univUnpad z =
          match parseUnaryWord z with
          | some (_, rest) => match unpairWord rest with | some (_, y) => y | none => []
          | none => [] := by simp [univUnpad, unpair5, hu1]
      rw [hunp]
      exact evalSpec_ite_isValid_none hv1_spec (fun h => by have := hv1_iff.mp h; simp [hu1] at this)
        hfb (by omega)
  | some p1 =>
      rcases p1 with ⟨c1, r1⟩
      have hv1_ne : v1.isEmpty = false := hv1_iff.mpr (by simp [hu1])
      have hlen1 := unpairWord_lengths_le hu1
      refine evalSpec_mono (evalSpec_ite hv1_spec (cb := 840 * z.length + 740) ?_) (by clear * - hlen1; omega)
      rw [hv1_ne]
      have hr1 := evalSpec_unpairSndExpr (evalSpec_var0 A z []) hu1
      refine evalSpec_mono (evalSpec_letIn hr1 (c₂ := 760 * z.length + 670) ?_) (by clear * - hlen1; omega)
      obtain ⟨v2, hv2_iff, hv2_spec⟩ := evalSpec_isValidPairExpr (evalSpec_var0 A r1 [z])
      cases hu2 : unpairWord r1 with
      | none =>
          have hunp : univUnpad z =
              match parseUnaryWord z with
              | some (_, rest) => match unpairWord rest with | some (_, y) => y | none => []
              | none => [] := by simp [univUnpad, unpair5, hu1, hu2]
          rw [hunp]
          exact evalSpec_ite_isValid_none hv2_spec (fun h => by have := hv2_iff.mp h; simp [hu2] at this)
            (evalSpec_call (evalSpec_var1 A r1 z []) hfb) (by clear * - hlen1; omega)
      | some p2 =>
          rcases p2 with ⟨x, r2⟩
          have hv2_ne : v2.isEmpty = false := hv2_iff.mpr (by simp [hu2])
          have hlen2 := unpairWord_lengths_le hu2
          refine evalSpec_mono (evalSpec_ite hv2_spec (cb := 700 * z.length + 610) ?_)
            (by clear * - hlen1 hlen2; omega)
          rw [hv2_ne]
          have hr2 := evalSpec_unpairSndExpr (evalSpec_var0 A r1 [z]) hu2
          refine evalSpec_mono (evalSpec_letIn hr2 (c₂ := 620 * z.length + 540) ?_)
            (by clear * - hlen1 hlen2; omega)
          obtain ⟨v3, hv3_iff, hv3_spec⟩ := evalSpec_isValidPairExpr (evalSpec_var0 A r2 (r1 :: [z]))
          cases hu3 : unpairWord r2 with
          | none =>
              have hunp : univUnpad z =
                  match parseUnaryWord z with
                  | some (_, rest) => match unpairWord rest with | some (_, y) => y | none => []
                  | none => [] := by simp [univUnpad, unpair5, hu1, hu2, hu3]
              rw [hunp]
              exact evalSpec_ite_isValid_none hv3_spec (fun h => by have := hv3_iff.mp h; simp [hu3] at this)
                (evalSpec_call (evalSpec_var2 A r2 r1 z []) hfb) (by clear * - hlen1 hlen2; omega)
          | some p3 =>
              rcases p3 with ⟨bud, r3⟩
              have hv3_ne : v3.isEmpty = false := hv3_iff.mpr (by simp [hu3])
              have hlen3 := unpairWord_lengths_le hu3
              refine evalSpec_mono (evalSpec_ite hv3_spec (cb := 560 * z.length + 480) ?_)
                (by clear * - hlen1 hlen2 hlen3; omega)
              rw [hv3_ne]
              have hr3 := evalSpec_unpairSndExpr (evalSpec_var0 A r2 (r1 :: [z])) hu3
              refine evalSpec_mono (evalSpec_letIn hr3 (c₂ := 480 * z.length + 410) ?_)
                (by clear * - hlen1 hlen2 hlen3; omega)
              obtain ⟨v4, hv4_iff, hv4_spec⟩ := evalSpec_isValidPairExpr (evalSpec_var0 A r3 (r2 :: r1 :: [z]))
              cases hu4 : unpairWord r3 with
              | none =>
                  have hunp : univUnpad z =
                      match parseUnaryWord z with
                      | some (_, rest) => match unpairWord rest with | some (_, y) => y | none => []
                      | none => [] := by simp [univUnpad, unpair5, hu1, hu2, hu3, hu4]
                  rw [hunp]
                  exact evalSpec_ite_isValid_none hv4_spec (fun h => by have := hv4_iff.mp h; simp [hu4] at this)
                    (evalSpec_call (evalSpec_var3 A r3 r2 r1 z []) hfb) (by clear * - hlen1 hlen2 hlen3; omega)
              | some p4 =>
                  rcases p4 with ⟨wb, p5⟩
                  have hv4_ne : v4.isEmpty = false := hv4_iff.mpr (by simp [hu4])
                  have hlen4 := unpairWord_lengths_le hu4
                  refine evalSpec_mono (evalSpec_ite hv4_spec (cb := 420 * z.length + 350) ?_)
                    (by clear * - hlen1 hlen2 hlen3 hlen4; omega)
                  rw [hv4_ne]
                  have hp5 := evalSpec_unpairSndExpr (evalSpec_var0 A r3 (r2 :: r1 :: [z])) hu4
                  refine evalSpec_mono (evalSpec_letIn hp5 (c₂ := 340 * z.length + 280) ?_)
                    (by clear * - hlen1 hlen2 hlen3 hlen4; omega)
                  obtain ⟨v5, hv5_iff, hv5_spec⟩ :=
                    evalSpec_isValidPairExpr (evalSpec_var0 A p5 (r3 :: r2 :: r1 :: [z]))
                  cases hu5 : unpairWord p5 with
                  | none =>
                      have hunp : univUnpad z = [] := by simp [univUnpad, unpair5, hu1, hu2, hu3, hu4, hu5]
                      rw [hunp]
                      exact evalSpec_ite_isValid_none hv5_spec
                        (fun h => by have := hv5_iff.mp h; simp [hu5] at this)
                        (evalSpec_constWord A [] _) (by clear * - hlen1 hlen2 hlen3 hlen4; omega)
                  | some p5pair =>
                      rcases p5pair with ⟨oldPad, y⟩
                      have hv5_ne : v5.isEmpty = false := hv5_iff.mpr (by simp [hu5])
                      have hunp : univUnpad z = y := by simp [univUnpad, unpair5, hu1, hu2, hu3, hu4, hu5]
                      rw [hunp]
                      have hy := evalSpec_unpairSndExpr (evalSpec_var0 A p5 (r3 :: r2 :: r1 :: [z])) hu5
                      refine evalSpec_mono (evalSpec_ite hv5_spec (cb := 54 * p5.length + 45) ?_)
                        (by clear * - hlen1 hlen2 hlen3 hlen4; omega)
                      rw [hv5_ne]; exact evalSpec_mono hy (by clear * - hlen1 hlen2 hlen3 hlen4; omega)

/-- `univNP A` is `P^A`-paddable for every oracle `A`. -/
theorem univNP_isPolyPaddableRel (A : Oracle) : IsPolyPaddableRel A (univNP A) :=
  ⟨univPad, univUnpad, univPadPair_polyFnRel A, univUnpad_polyFnRel A,
    univNP_univPad A, univUnpad_univPad, univPad_length_gt⟩

/-- **Berman–Hartmanis Padding Theorem for `NP^A`-Complete Sets:**
Every `P^A`-paddable `NP^A`-complete language is `P^A`-isomorphic to `univNP A`. -/
theorem berman_hartmanis_np_complete_paddable_iso {A : Oracle} {L : Word → Bool}
    (hcomp : HasRelNPCompleteness A L) (hpad : IsPolyPaddableRel A L) :
    PolyIsoRel A (univNP A) L := by
  have huniv := hasRelNPCompleteness_univNP A
  exact berman_hartmanis_paddable_iso (univNP_isPolyPaddableRel A) hpad
    (hcomp.2 (univNP A) huniv.1) (huniv.2 L hcomp.1)

/-- **Sharpness Contrast 1 (`kmr89_invertible_scrambler_iso`):**
Whenever a `1`-to-`1`, strictly length-increasing `P^A`-computable scrambler `f` is ALSO
`P^A`-invertible (`IsPolyInvertibleRel A f`), applying `f` to any `P^A`-paddable language `L`
possessing a non-member (and in particular to `univNP A`) collapses back to a `P^A`-isomorphism:
`PolyIsoRel A L (imageLang f L)` and `PolyIsoRel A (univNP A) (imageLang f (univNP A))`. -/
theorem kmr89_invertible_scrambler_iso (A : Oracle) (f : Word → Word)
    (hli : ∀ x : Word, x.length < (f x).length)
    (hf : PolyFnRel A f) (hinv : IsPolyInvertibleRel A f) :
    (∀ (L : Word → Bool) (wFalse : Word), L wFalse = false → IsPolyPaddableRel A L →
      PolyIsoRel A L (imageLang f L)) ∧
    PolyIsoRel A (univNP A) (imageLang f (univNP A)) := by
  have hgen : ∀ (L : Word → Bool) (wFalse : Word), L wFalse = false → IsPolyPaddableRel A L →
      PolyIsoRel A L (imageLang f L) := by
    intro L wFalse hFalse hpad
    rcases hinv with ⟨fInv, hfInvPoly, hfInvEq⟩
    rcases hpad with ⟨pad, unpad, hpadPoly, hunpadPoly, hpadMem, hunpadEq, hpadLen⟩
    have hinj : Function.Injective f := (IsPolyInvertibleRel.injective ⟨fInv, hfInvPoly, hfInvEq⟩)
    -- Backward `1`-to-`1` strictly length-increasing `P^A`-invertible reduction `imageLang f L ≤ L`:
    let g : Word → Word := fun y =>
      if f (fInv y) == y then pad (fInv y) (true :: y) else pad wFalse (false :: y)
    let gInv : Word → Word := fun z => (unpad z).tail
    have hgPoly : PolyFnRel A g := by
      have hff := polyFnRel_comp hfInvPoly hf
      have hcond : PolyFnRel A (fun y => if (f (fInv y) == y) then [true] else []) := by
        rcases hff with ⟨Mff, hMff⟩
        refine polyFnRel_of_evalSpec A (fun y => if (f (fInv y) == y) then [true] else [])
          (.eqWord Mff.expr (.var 0)) (Mff.coeff + 5) Mff.deg fun y => ?_
        refine ⟨_, ?_, evalSpec_eqWord (hMff y) (evalSpec_var0 A y [])⟩
        have h1p : 1 ≤ (y.length + 1) ^ Mff.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hdist : (Mff.coeff + 5) * (y.length + 1) ^ Mff.deg =
            Mff.coeff * (y.length + 1) ^ Mff.deg + 5 * (y.length + 1) ^ Mff.deg := by ring
        simp only [OracleWProg.clock]; omega
      have hPairT : PolyFnRel A (fun y => pairWord (fInv y) (true :: y)) := by
        rcases hfInvPoly with ⟨MI, hMI⟩
        let dI := max MI.deg 1
        let CI := 2 * MI.coeff + maxConstLen MI.expr + 2 * MI.coeff + 3
        refine polyFnRel_of_evalSpec A (fun y => pairWord (fInv y) (true :: y))
          (.letIn (.consBit true (.var 0)) (.letIn (.call (.var 1) MI.expr) pairEnvExpr))
          (45 * CI + MI.coeff + 100) dI fun y => ?_
        have h1 := evalSpec_consBit (b := true) (evalSpec_var0 A y [])
        have h2 := evalSpec_call (evalSpec_var1 A (true :: y) y []) (hMI y)
        have h3 := evalSpec_pairEnvExpr A (fInv y) (true :: y) [y]
        have hfull := evalSpec_letIn h1 (evalSpec_letIn h2 h3)
        have hlen : (fInv y).length ≤ CI * (y.length + 1) ^ dI := by
          have h := oracleWProg_eval_length_le MI A y
          have hfy : fInv y = MI.eval A y := ((hMI y).2).symm
          rw [hfy]; exact h
        have hp : (y.length + 1) ^ MI.deg ≤ (y.length + 1) ^ dI :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
        have h1p : 1 ≤ (y.length + 1) ^ dI := Nat.one_le_pow _ _ (Nat.succ_pos _)
        refine ⟨_, ?_, hfull⟩
        have hm1 := Nat.mul_le_mul_left 44 hlen
        have hm2 := Nat.mul_le_mul_left MI.coeff hp
        have hdist : (45 * CI + MI.coeff + 100) * (y.length + 1) ^ dI =
            45 * (CI * (y.length + 1) ^ dI) + MI.coeff * (y.length + 1) ^ dI +
            100 * (y.length + 1) ^ dI := by ring
        simp only [OracleWProg.clock]; omega
      have hPairF : PolyFnRel A (fun y => pairWord wFalse (false :: y)) := by
        refine polyFnRel_of_evalSpec A (fun y => pairWord wFalse (false :: y))
          (.letIn (.consBit false (.var 0)) (.letIn (.constWord wFalse) pairEnvExpr))
          (45 * wFalse.length + 100) 1 fun y => ?_
        have h1 := evalSpec_consBit (b := false) (evalSpec_var0 A y [])
        have h2 := evalSpec_constWord A wFalse ((false :: y) :: [y])
        have h3 := evalSpec_pairEnvExpr A wFalse (false :: y) [y]
        exact ⟨_, by simp only [Nat.pow_one]; omega, evalSpec_letIn h1 (evalSpec_letIn h2 h3)⟩
      have ht : PolyFnRel A (fun y => pad (fInv y) (true :: y)) := by
        have hcomp := polyFnRel_comp hPairT hpadPoly
        have heq : (fun y => pad (fInv y) (true :: y)) =
            (fun y => match unpairWord (pairWord (fInv y) (true :: y)) with
              | some (a, b) => pad a b | none => []) := by
          funext y; simp [unpairWord_pairWord]
        rw [heq]; exact hcomp
      have hfB : PolyFnRel A (fun y => pad wFalse (false :: y)) := by
        have hcomp := polyFnRel_comp hPairF hpadPoly
        have heq : (fun y => pad wFalse (false :: y)) =
            (fun y => match unpairWord (pairWord wFalse (false :: y)) with
              | some (a, b) => pad a b | none => []) := by
          funext y; simp [unpairWord_pairWord]
        rw [heq]; exact hcomp
      exact polyFnRel_ite hcond ht hfB
    have hgInvPoly : PolyFnRel A gInv := by
      have htail : PolyFnRel A List.tail :=
        polyFnRel_of_evalSpec A List.tail (.tailWord (.var 0)) 5 0 fun z =>
          ⟨_, by simp, evalSpec_tailWord (evalSpec_var0 A z [])⟩
      exact polyFnRel_comp hunpadPoly htail
    have hgInvEq : ∀ y : Word, gInv (g y) = y := by
      intro y; dsimp only [g, gInv]; split_ifs <;> simp [hunpadEq]
    have hliG : ∀ y : Word, y.length < (g y).length := by
      intro y; dsimp only [g]; split_ifs
      · have := hpadLen (fInv y) (true :: y); simp at this; omega
      · have := hpadLen wFalse (false :: y); simp at this; omega
    have hredF : ∀ x : Word, L x = imageLang f L (f x) := by
      intro x
      cases hLx : L x with
      | true =>
          symm; exact (imageLang_eq_true_iff hli L (f x)).mpr ⟨x, rfl, hLx⟩
      | false =>
          symm
          cases him : imageLang f L (f x) with
          | false => rfl
          | true =>
              obtain ⟨x', hfx', hLx'⟩ := (imageLang_eq_true_iff hli L (f x)).mp him
              have : x' = x := hinj hfx'
              rw [this, hLx] at hLx'; cases hLx'
    have hredG : ∀ y : Word, imageLang f L y = L (g y) := by
      intro y; dsimp only [g]
      split_ifs with heq
      · have hfeq : f (fInv y) = y := beq_iff_eq.mp heq
        rw [hpadMem, hredF (fInv y), hfeq]
      · rw [hpadMem, hFalse]
        cases him : imageLang f L y with
        | false => rfl
        | true =>
            obtain ⟨x, hfx, _⟩ := (imageLang_eq_true_iff hli L y).mp him
            exfalso; apply heq
            rw [← hfx, hfInvEq]; simp
    exact polyIsoRel_of_two_invertible_li_reductions
      hf ⟨fInv, hfInvPoly, hfInvEq⟩ hli hredF
      hgPoly ⟨gInv, hgInvPoly, hgInvEq⟩ hliG hredG
  refine ⟨hgen, hgen (univNP A) [] (by simp [univNP, unpair5, unpairWord, parseUnaryWord])
    (univNP_isPolyPaddableRel A)⟩

/-! ## Section 2: Sharpness Contrast 2 — Empty Oracle Degeneracy & `P^A = NP^A` Collapse -/

/-- The deterministic all-zero oracle `emptyOracle`. -/
def emptyOracle : Oracle := fun _ => false

/-- Relative to `emptyOracle`, `scramblerFunc k emptyOracle x` outputs the constant all-`false`
word of length `5 * |x| + 4`, erasing all input bits. -/
theorem scramblerFunc_emptyOracle (k : Nat) (x : Word) :
    scramblerFunc k emptyOracle x = List.replicate (5 * x.length + 4) false := by
  apply List.ext_getElem (by simp [scramblerFunc_length, scrambleOutLen])
  intro i hi1 hi2
  simp [scramblerFunc, evalOracleWord, emptyOracle]

/-- Relative to `emptyOracle`, `kmrScrambleAt k N₀ emptyOracle` fails injectivity for every
tag `k` and threshold `N₀`. -/
theorem kmrScrambleAt_emptyOracle_not_injective (k N₀ : Nat) :
    ¬ Function.Injective (kmrScrambleAt k N₀ emptyOracle) := by
  intro hinj
  let n := max N₀ 1
  let x₁ : Word := List.replicate n false
  let x₂ : Word := List.replicate n true
  have hne : x₁ ≠ x₂ := by
    intro h
    have h0 : x₁.head? = x₂.head? := congrArg List.head? h
    have hn : n = (n - 1) + 1 := by omega
    rw [show x₁ = List.replicate ((n - 1) + 1) false by simp [x₁, ← hn],
        show x₂ = List.replicate ((n - 1) + 1) true by simp [x₂, ← hn]] at h0
    simp [List.replicate_succ] at h0
  have heq : kmrScrambleAt k N₀ emptyOracle x₁ = kmrScrambleAt k N₀ emptyOracle x₂ := by
    have hnot : ¬ n < N₀ := by omega
    simp [kmrScrambleAt, scramblerFunc_emptyOracle, x₁, x₂, hnot]
  exact hne (hinj heq)

/-- Computable prefix-search language for inverting a strictly length-increasing function `f`:
accepts `pairWord y p` iff there exists `x` with `|x| < |y|`, `p <+: x`, and `f x = y`. -/
def prefixSearchLang (f : Word → Word) (z : Word) : Bool :=
  match unpairWord z with
  | none => false
  | some (y, p) => (allWordsOfLenLt y.length).any fun x => p.isPrefixOf x && (f x == y)

/-- Exact membership characterization of `prefixSearchLang f` on `pairWord y p`. -/
theorem prefixSearchLang_pairWord_eq_true_iff {f : Word → Word}
    (hli : ∀ x : Word, x.length < (f x).length) (y p : Word) :
    prefixSearchLang f (pairWord y p) = true ↔ ∃ x : Word, p <+: x ∧ f x = y := by
  simp only [prefixSearchLang, unpairWord_pairWord, List.any_eq_true, mem_allWordsOfLenLt,
    Bool.and_eq_true, List.isPrefixOf_iff_prefix, beq_iff_eq]
  constructor
  · rintro ⟨x, _, hpre, hfx⟩; exact ⟨x, hpre, hfx⟩
  · rintro ⟨x, hpre, hfx⟩; exact ⟨x, hfx ▸ hli x, hpre, hfx⟩

/-- `OracleWExpr` testing whether the word computed by `ep` is a prefix of the word computed by
`ex`. -/
def isPrefixOfExpr (ep ex : OracleWExpr) : OracleWExpr :=
  .ite (lenLeExpr ep ex) (.eqWord (takeExpr ep ex) ep) (.constWord [])

/-- Exact `EvalSpec` for `isPrefixOfExpr`. -/
theorem evalSpec_isPrefixOfExpr {A : Oracle} {ep ex : OracleWExpr} {env : List Word}
    {p x : Word} {cp cx : Nat}
    (hp : EvalSpec A ep env p cp) (hx : EvalSpec A ex env x cx) :
    EvalSpec A (isPrefixOfExpr ep ex) env (if p.isPrefixOf x then [true] else [])
      (4 * cp + 3 * cx + 36 * p.length + 20) := by
  have hle := evalSpec_lenLeExpr hp hx
  by_cases hlen : p.length ≤ x.length
  · have hne : ((false :: x).drop p.length).isEmpty = false :=
      (drop_cons_isEmpty_eq_false_iff p x).mpr hlen
    refine evalSpec_mono (evalSpec_ite hle (cb := 3 * cp + 2 * cx + 30 * p.length + 12) ?_) (by omega)
    rw [hne]
    have htake := evalSpec_takeExpr hp hx hlen
    have heq := evalSpec_eqWord htake hp
    have hiff : (x.take p.length == p) = p.isPrefixOf x := by
      cases h : p.isPrefixOf x with
      | true =>
          have hpre : p <+: x := List.isPrefixOf_iff_prefix.mp h
          rcases hpre with ⟨t, rfl⟩
          simp
      | false =>
          cases h2 : (x.take p.length == p) with
          | false => rfl
          | true =>
              exfalso
              have htk : x.take p.length = p := beq_iff_eq.mp h2
              have hpre : p <+: x := ⟨x.drop p.length, by
                conv_lhs => arg 1; rw [← htk]
                exact List.take_append_drop p.length x⟩
              have := List.isPrefixOf_iff_prefix.mpr hpre
              rw [this] at h; cases h
    rw [hiff] at heq
    exact evalSpec_mono heq (by omega)
  · have hemp : ((false :: x).drop p.length).isEmpty = true := by
      cases h : ((false :: x).drop p.length).isEmpty with
      | false => exact absurd ((drop_cons_isEmpty_eq_false_iff p x).mp h) hlen
      | true => rfl
    have hpreF : p.isPrefixOf x = false := by
      cases h : p.isPrefixOf x with
      | false => rfl
      | true =>
          have hpre : p <+: x := List.isPrefixOf_iff_prefix.mp h
          have := hpre.length_le; omega
    rw [hpreF]
    refine evalSpec_mono (evalSpec_ite hle (cb := 1) ?_) (by omega)
    rw [hemp]; exact evalSpec_constWord A [] env

/-- For any `PolyFnRel A` function `f`, the prefix-search language `prefixSearchLang f` lies
in `OracleInNP A`. -/
theorem prefixSearchLang_in_oracleInNP {A : Oracle} {f : Word → Word}
    (hf : PolyFnRel A f) : OracleInNP A (prefixSearchLang f) := by
  rcases hf with ⟨Mf, hMf⟩
  let vExpr : OracleWExpr :=
    .ite (isValidPairExpr (.var 0))
      (.letIn (unpairFstExpr (.var 0))
        (.letIn (unpairSndExpr (.var 1))
          (.ite (isValidPairExpr (.var 1))
            (.letIn (unpairFstExpr (.var 1))
              (.letIn (unpairSndExpr (.var 2))
                (.ite (lenLeExpr (.consBit false (.var 2)) (.var 1))
                  (.ite (isPrefixOfExpr (.var 0) (.var 2))
                    (.eqWord (.call (.var 2) Mf.expr) (.var 1))
                    (.constWord []))
                  (.constWord []))))
            (.constWord []))))
      (.constWord [])
  let Dv := max Mf.deg 1
  let Cv := Mf.coeff + Mf.coeff + 500
  let V : OracleWProg := ⟨vExpr, Cv, Dv⟩
  refine ⟨V, 1, 1, fun inst => ?_⟩
  have hacc : ∀ x : Word,
      ((V.run A (pairWord inst x)).ok = true ∧ V.decides A (pairWord inst x) = true) ↔
        ∃ y p : Word, inst = pairWord y p ∧ x.length < y.length ∧ p.isPrefixOf x = true ∧ f x = y := by
    intro x
    let z := pairWord inst x
    let P : Prop :=
      ∃ y p : Word, inst = pairWord y p ∧ x.length < y.length ∧ p.isPrefixOf x = true ∧ f x = y
    have hz_unp : unpairWord z = some (inst, x) := unpairWord_pairWord inst x
    have hz_len := unpairWord_lengths_le hz_unp
    have hclock : 400 * z.length + 350 + Mf.coeff * (z.length + 1) ^ Mf.deg + Mf.coeff + 10 ≤
        V.clock z.length := by
      have h1 : (z.length + 1) ^ Mf.deg ≤ (z.length + 1) ^ Dv :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      have h2 : z.length + 1 ≤ (z.length + 1) ^ Dv := by
        simpa using Nat.pow_le_pow_right (Nat.succ_pos z.length) (show 1 ≤ Dv by dsimp [Dv]; omega)
      have hm1 := Nat.mul_le_mul_left Mf.coeff h1
      have hdist : Cv * (z.length + 1) ^ Dv =
          Mf.coeff * (z.length + 1) ^ Dv + Mf.coeff * (z.length + 1) ^ Dv + 500 * (z.length + 1) ^ Dv := by
        dsimp [Cv]; ring
      have h500 : 500 * (z.length + 1) ≤ 500 * (z.length + 1) ^ Dv := Nat.mul_le_mul_left 500 h2
      have hMfc : Mf.coeff ≤ Mf.coeff * (z.length + 1) ^ Dv :=
        Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
      have hCv_ge : 400 ≤ Cv := by dsimp [Cv]; omega
      simp only [V, OracleWProg.clock]; omega
    have hspec : AcceptSpec A vExpr [z] P
        (400 * z.length + 350 + Mf.coeff * (z.length + 1) ^ Mf.deg + Mf.coeff + 10) := by
      let mfCost := Mf.coeff * (z.length + 1) ^ Mf.deg + Mf.coeff + 10
      obtain ⟨v0, hv0_iff, hv0_spec⟩ := evalSpec_isValidPairExpr (evalSpec_var0 A z [])
      have hv0_ne : v0.isEmpty = false := hv0_iff.mpr (by simp [hz_unp])
      refine acceptSpec_mono (acceptSpec_ite hv0_spec (cb := 350 * z.length + 310 + mfCost) ?_)
        (by dsimp [mfCost]; omega)
      rw [hv0_ne]
      have hinst := evalSpec_unpairFstExpr (evalSpec_var0 A z []) hz_unp
      have hx := evalSpec_unpairSndExpr (evalSpec_var1 A inst z []) hz_unp
      refine acceptSpec_mono
        (acceptSpec_letIn hinst (acceptSpec_letIn hx (c₂ := 240 * z.length + 220 + mfCost) ?_)) (by omega)
      obtain ⟨v1, hv1_iff, hv1_spec⟩ := evalSpec_isValidPairExpr (evalSpec_var1 A x inst [z])
      cases hu1 : unpairWord inst with
      | none =>
          have hv1_emp : v1.isEmpty = true := by
            cases h : v1.isEmpty with | false => exfalso; have := hv1_iff.mp h; simp [hu1] at this | true => rfl
          refine acceptSpec_mono (acceptSpec_ite hv1_spec (cb := 1) ?_) (by omega)
          rw [hv1_emp]
          refine acceptSpec_congr (acceptSpec_constNil A _) ?_
          simp only [false_iff, P, not_exists, not_and]
          intro y p hyp; rw [hyp, unpairWord_pairWord] at hu1; cases hu1
      | some p1 =>
          rcases p1 with ⟨y, p⟩
          have hv1_ne : v1.isEmpty = false := hv1_iff.mpr (by simp [hu1])
          have hlen1 := unpairWord_lengths_le hu1
          have hinst_eq : inst = pairWord y p := unpairWord_sound hu1
          refine acceptSpec_mono (acceptSpec_ite hv1_spec (cb := 200 * z.length + 180 + mfCost) ?_) (by omega)
          rw [hv1_ne]
          have hy := evalSpec_unpairFstExpr (evalSpec_var1 A x inst [z]) hu1
          have hp := evalSpec_unpairSndExpr (evalSpec_var2 A y x inst [z]) hu1
          refine acceptSpec_mono
            (acceptSpec_letIn hy (acceptSpec_letIn hp (c₂ := 90 * z.length + 90 + mfCost) ?_)) (by omega)
          let env2 := p :: y :: x :: inst :: [z]
          have hlt_spec := evalSpec_lenLeExpr
            (evalSpec_consBit (b := false) (evalSpec_var2 A p y x (inst :: [z])))
            (evalSpec_var1 A p y (x :: inst :: [z]))
          by_cases hlt : x.length < y.length
          · have hlt_ne : ((false :: y).drop (false :: x).length).isEmpty = false :=
              (drop_cons_isEmpty_eq_false_iff (false :: x) y).mpr (by simp; omega)
            refine acceptSpec_mono (acceptSpec_ite hlt_spec (cb := 70 * z.length + 70 + mfCost) ?_)
              (by simp only [List.length_cons]; omega)
            rw [hlt_ne]
            have hpre_spec := evalSpec_isPrefixOfExpr
              (evalSpec_var0 A p (y :: x :: inst :: [z]))
              (evalSpec_var2 A p y x (inst :: [z]))
            cases hpre : p.isPrefixOf x with
            | false =>
                simp only [hpre, Bool.false_eq_true, ↓reduceIte] at hpre_spec
                refine acceptSpec_mono (acceptSpec_ite hpre_spec (cb := 1) ?_) (by omega)
                simp only [List.isEmpty_nil, ↓reduceIte]
                refine acceptSpec_congr (acceptSpec_constNil A _) ?_
                simp only [false_iff, P, not_exists, not_and]
                intro y' p' h' _ hp'
                obtain ⟨rfl, rfl⟩ := pairWord_injective (hinst_eq.symm.trans h')
                rw [hpre] at hp'; cases hp'
            | true =>
                simp only [hpre, ↓reduceIte] at hpre_spec
                refine acceptSpec_mono (acceptSpec_ite hpre_spec (cb := mfCost) ?_) (by omega)
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                have hcall := evalSpec_call (evalSpec_var2 A p y x (inst :: [z])) (hMf x)
                have heq := evalSpec_eqWord hcall (evalSpec_var1 A p y (x :: inst :: [z]))
                have hmf_le : 1 + Mf.clock x.length + 1 + 1 + 1 ≤ mfCost := by
                  simp only [OracleWProg.clock, mfCost]
                  have := Nat.pow_le_pow_left (by omega : x.length + 1 ≤ z.length + 1) Mf.deg
                  nlinarith
                intro fuel hfuel
                have hev := evalWExpr_of_evalSpec heq (le_trans hmf_le hfuel)
                rw [hev.1, hev.2.1]
                simp only [true_and]
                constructor
                · intro hne
                  have hfx : f x = y := by
                    by_contra hne'
                    have : (if f x == y then [true] else []) = [] := by simp [hne']
                    rw [this] at hne; simp at hne
                  exact ⟨y, p, hinst_eq, hlt, hpre, hfx⟩
                · rintro ⟨y', p', h', _, _, hfx'⟩
                  obtain ⟨rfl, rfl⟩ := pairWord_injective (hinst_eq.symm.trans h')
                  simp [hfx']
          · have hlt_emp : ((false :: y).drop (false :: x).length).isEmpty = true := by
              cases h : ((false :: y).drop (false :: x).length).isEmpty with
              | false => exfalso; have := (drop_cons_isEmpty_eq_false_iff (false :: x) y).mp h; simp at this; omega
              | true => rfl
            refine acceptSpec_mono (acceptSpec_ite hlt_spec (cb := 1) ?_) (by simp only [List.length_cons]; omega)
            rw [hlt_emp]
            refine acceptSpec_congr (acceptSpec_constNil A _) ?_
            simp only [false_iff, P, not_exists, not_and]
            intro y' p' h' hlt'
            obtain ⟨rfl, rfl⟩ := pairWord_injective (hinst_eq.symm.trans h')
            exact absurd hlt' hlt
    rw [OracleWProg.decides, Bool.not_eq_true']
    exact hspec (V.clock z.length) hclock
  cases hu : unpairWord inst with
  | none =>
      simp only [prefixSearchLang, hu, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro x _ hok hdec
      obtain ⟨y, p, hyp, _⟩ := (hacc x).mp ⟨hok, hdec⟩
      rw [hyp, unpairWord_pairWord] at hu; cases hu
  | some yp =>
      rcases yp with ⟨y, p⟩
      have hlen := unpairWord_lengths_le hu
      have hinst_eq := unpairWord_sound hu
      simp only [prefixSearchLang, hu, List.any_eq_true, mem_allWordsOfLenLt,
        Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨x, hxlt, hpre, hfx⟩
        have hok := (hacc x).mpr ⟨y, p, hinst_eq, hxlt, hpre, hfx⟩
        exact ⟨x, by simp; omega, hok.1, hok.2⟩
      · rintro ⟨x, _, hok, hdec⟩
        obtain ⟨y', p', hyp, hxlt, hpre, hfx⟩ := (hacc x).mp ⟨hok, hdec⟩
        obtain ⟨rfl, rfl⟩ := pairWord_injective (hinst_eq.symm.trans hyp)
        exact ⟨x, hxlt, hpre, hfx⟩

/-- **Bit-by-Bit Prefix Reconstruction under `P^A = NP^A`:**
Whenever `OracleInNP A ⊆ OracleInP A`, every `1`-to-`1` strictly length-increasing
`PolyFnRel A` function `f` is `P^A`-invertible (`IsPolyInvertibleRel A f`). -/
theorem polyInvertible_of_p_eq_np {A : Oracle} {f : Word → Word}
    (hCollapse : ∀ L : Word → Bool, OracleInNP A L → OracleInP A L)
    (hinj : Function.Injective f) (hli : ∀ x : Word, x.length < (f x).length)
    (hf : PolyFnRel A f) : IsPolyInvertibleRel A f := by
  obtain ⟨Mp, hMp⟩ := hCollapse (prefixSearchLang f) (prefixSearchLang_in_oracleInNP hf)
  have hMp_ok : ∀ z : Word, (Mp.run A z).ok = true := fun z => (hMp z).1
  have hMp_dec : ∀ z : Word, Mp.decides A z = prefixSearchLang f z := fun z => (hMp z).2
  rcases hf with ⟨Mf, hMf⟩
  -- Compute `invStep`: extend accumulator `a1` (prefix of preimage) by `false` or `true` if
  -- `prefixSearchLang f (pairWord y (a1 ++ [b])) = true`, else keep `a1` frozen.
  -- Notice `a1 ++ [b]` is computed by `concatTwoExpr` on `a1` and `[b]`, and we maintain
  -- invariant `a1.length ≤ y.length` inside the loop of `y.length` iterations!
  let s1 : Word → Word → Word := fun y a1 =>
    if f a1 == y then a1
    else if prefixSearchLang f (pairWord y (a1 ++ [false])) then a1 ++ [false]
    else if prefixSearchLang f (pairWord y (a1 ++ [true])) then a1 ++ [true]
    else a1
  let extBit (b : Bool) : OracleWExpr :=
    .letIn (.constWord [b]) (.letIn (.var 1) concatTwoExpr)
  let testBit (b : Bool) : OracleWExpr :=
    -- In env `a1 :: a2 :: [y]`, tests `Mp` on `pairWord y (a1 ++ [b])`:
    .call (.letIn (extBit b) (.letIn (.var 3) pairEnvExpr)) Mp.expr
  let step1 : OracleWExpr :=
    .ite (.eqWord (.call (.var 0) Mf.expr) (.var 2)) (.var 0)
      (.ite (testBit false) (extBit false)
        (.ite (testBit true) (extBit true) (.var 0)))
  let invExpr : OracleWExpr :=
    .iter (.var 0) (.constWord []) (.constWord []) step1 (.constWord [])
  let invFn : Word → Word := fun y => (iterPair (fun a1 _ => s1 y a1) (fun _ _ => []) y.length ([], [])).1
  have hinv_eq : ∀ x : Word, invFn (f x) = x := by
    intro x
    have hrec : ∀ (k : Nat) (hkle : k ≤ x.length),
        (iterPair (fun a1 _ => s1 (f x) a1) (fun _ _ => []) k ([], [])).1 = x.take k := by
      intro k
      induction k with
      | zero => intro _; simp [iterPair]
      | succ k ih =>
          intro hkle
          have hadd : ∀ (a b : Nat) (p : Word × Word),
              iterPair (fun a1 _ => s1 (f x) a1) (fun _ _ => []) (a + b) p =
                iterPair (fun a1 _ => s1 (f x) a1) (fun _ _ => []) b
                  (iterPair (fun a1 _ => s1 (f x) a1) (fun _ _ => []) a p) := by
            intro a; induction a with
            | zero => intro _ _; simp [iterPair]
            | succ a iha => intro b p; rw [Nat.succ_add]; exact iha b _
          have hstep1 := hadd k 1 ([], [])
          have hprev := ih (by omega)
          have h2nd : (iterPair (fun a1 _ => s1 (f x) a1) (fun _ _ => []) k ([], [])).2 = [] := by
            cases k with | zero => rfl | succ k' =>
              have : ∀ m p, (iterPair (fun a1 _ => s1 (f x) a1) (fun _ _ => []) (m + 1) p).2 = [] := by
                intro m; induction m with
                | zero => intro p; rfl
                | succ m ihm => intro p; exact ihm _
              exact this k' _
          rw [hstep1]
          have hp_eq : iterPair (fun a1 _ => s1 (f x) a1) (fun _ _ => []) k ([], []) = (x.take k, []) :=
            Prod.ext hprev h2nd
          rw [hp_eq]
          simp only [iterPair, s1]
          have hne : (f (x.take k) == f x) = false := by
            rw [beq_eq_false_iff_ne]
            intro heq
            have hxk := hinj heq
            have hlen := congrArg List.length hxk
            simp only [List.length_take, Nat.min_eq_left (by omega : k ≤ x.length)] at hlen
            omega
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have htk_succ : x.take (k + 1) = x.take k ++ [x[k]'(by omega)] := by
            rw [List.take_succ_eq_append_getElem (by omega)]
          cases hxk : x[k]'(by omega) with
          | false =>
              have hpreF : prefixSearchLang f (pairWord (f x) (x.take k ++ [false])) = true := by
                rw [prefixSearchLang_pairWord_eq_true_iff hli]
                exact ⟨x, by rw [← hxk, ← htk_succ]; exact List.take_prefix _ _, rfl⟩
              simp [hpreF, htk_succ, hxk]
          | true =>
              have hpreF : prefixSearchLang f (pairWord (f x) (x.take k ++ [false])) = false := by
                cases h : prefixSearchLang f (pairWord (f x) (x.take k ++ [false])) with
                | false => rfl
                | true =>
                    exfalso
                    obtain ⟨x', hpre, hfx'⟩ := (prefixSearchLang_pairWord_eq_true_iff hli _ _).mp h
                    have hx' : x' = x := hinj hfx'
                    rw [hx'] at hpre
                    rcases hpre with ⟨t, ht⟩
                    have hget : ((x.take k ++ [false]) ++ t)[k]'(by simp; omega) = x[k]'(by omega) := by
                      simp [ht]
                    have hkl : (x.take k).length = k := by simp; omega
                    rw [List.getElem_append_left (by simp [hkl]), List.getElem_append_right (by omega)] at hget
                    simp [hkl, hxk] at hget
              have hpreT : prefixSearchLang f (pairWord (f x) (x.take k ++ [true])) = true := by
                rw [prefixSearchLang_pairWord_eq_true_iff hli]
                exact ⟨x, by rw [← hxk, ← htk_succ]; exact List.take_prefix _ _, rfl⟩
              simp [hpreF, hpreT, htk_succ, hxk]
    have hfix : ∀ m : Nat, (iterPair (fun a1 _ => s1 (f x) a1) (fun _ _ => []) m (x, [])).1 = x := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => simpa [iterPair, s1] using ihm
    have hadd : ∀ (a b : Nat) (p : Word × Word),
        iterPair (fun a1 _ => s1 (f x) a1) (fun _ _ => []) (a + b) p =
          iterPair (fun a1 _ => s1 (f x) a1) (fun _ _ => []) b
            (iterPair (fun a1 _ => s1 (f x) a1) (fun _ _ => []) a p) := by
      intro a; induction a with
      | zero => intro _ _; simp [iterPair]
      | succ a iha => intro b p; rw [Nat.succ_add]; exact iha b _
    have hlt := hli x
    have hsplit : (f x).length = x.length + ((f x).length - x.length) := by omega
    dsimp only [invFn]
    rw [hsplit, hadd]
    have hx1 := hrec x.length (le_refl _)
    rw [List.take_length] at hx1
    have hx2 : (iterPair (fun a1 _ => s1 (f x) a1) (fun _ _ => []) x.length ([], [])).2 = [] := by
      cases hxl : x.length with | zero => rfl | succ k' =>
        have : ∀ m p, (iterPair (fun a1 _ => s1 (f x) a1) (fun _ _ => []) (m + 1) p).2 = [] := by
          intro m; induction m with | zero => intro _; rfl | succ m ihm => intro _; exact ihm _
        exact this k' _
    have hp_end : iterPair (fun a1 _ => s1 (f x) a1) (fun _ _ => []) x.length ([], []) = (x, []) :=
      Prod.ext hx1 hx2
    rw [hp_end]
    exact hfix _
  -- Now prove `PolyFnRel A invFn` via direct induction on `evalWIter` with invariant `a1.length ≤ y.length`:
  have hinvPoly : PolyFnRel A invFn := by
    let dS := max (max Mf.deg Mp.deg) 1
    let cS := Mf.coeff + Mf.coeff + 2 * Mp.coeff * 4 ^ Mp.deg + 2 * Mp.coeff + 400
    refine polyFnRel_of_evalSpec A invFn invExpr (2 * cS + 20) (dS + 1) fun y => ?_
    let stepCost := cS * (y.length + 1) ^ dS + cS
    have hs1_le : ∀ a1 : Word, a1.length ≤ y.length →
        EvalSpec A step1 (a1 :: [] :: [y]) (s1 y a1) stepCost := by
      intro a1 ha1
      have hmf_le : Mf.clock a1.length ≤ Mf.coeff * (y.length + 1) ^ dS + Mf.coeff + 1 := by
        simp only [OracleWProg.clock]
        have hp : (a1.length + 1) ^ Mf.deg ≤ (y.length + 1) ^ dS :=
          le_trans (Nat.pow_le_pow_left (by omega : a1.length + 1 ≤ y.length + 1) Mf.deg)
            (Nat.pow_le_pow_right (by omega : 0 < y.length + 1) (le_trans (le_max_left _ _) (le_max_left _ _)))
        have hm := Nat.mul_le_mul_left Mf.coeff hp
        omega
      have hmp_le : ∀ b : Bool,
          Mp.clock (pairWord y (a1 ++ [b])).length ≤
            Mp.coeff * 4 ^ Mp.deg * (y.length + 1) ^ dS + Mp.coeff + 1 := by
        intro b
        simp only [OracleWProg.clock]
        have hlen_p : (pairWord y (a1 ++ [b])).length + 1 ≤ 4 * (y.length + 1) := by
          simp [pairWord, unaryWord]; omega
        have hp : ((pairWord y (a1 ++ [b])).length + 1) ^ Mp.deg ≤ 4 ^ Mp.deg * (y.length + 1) ^ dS := by
          calc ((pairWord y (a1 ++ [b])).length + 1) ^ Mp.deg
              ≤ (4 * (y.length + 1)) ^ Mp.deg := Nat.pow_le_pow_left hlen_p _
            _ = 4 ^ Mp.deg * (y.length + 1) ^ Mp.deg := Nat.mul_pow ..
            _ ≤ 4 ^ Mp.deg * (y.length + 1) ^ dS := Nat.mul_le_mul_left _
                  (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_left _ _)))
        have hm := Nat.mul_le_mul_left Mp.coeff hp
        have hr : Mp.coeff * (4 ^ Mp.deg * (y.length + 1) ^ dS) =
            (Mp.coeff * 4 ^ Mp.deg) * (y.length + 1) ^ dS := by ring
        omega
      have hext : ∀ b : Bool,
          EvalSpec A (extBit b) (a1 :: [] :: [y]) (a1 ++ [b]) (20 * a1.length + 19) := fun b =>
        evalSpec_mono (evalSpec_letIn (evalSpec_constWord A [b] _)
          (evalSpec_letIn (evalSpec_var1 A [b] a1 ([] :: [y]))
            (evalSpec_concatTwoExpr A a1 [b] (a1 :: [] :: [y])))) (by omega)
      have htest : ∀ b : Bool,
          EvalSpec A (testBit b) (a1 :: [] :: [y]) (Mp.eval A (pairWord y (a1 ++ [b])))
            (20 * a1.length + 44 * y.length + Mp.clock (pairWord y (a1 ++ [b])).length + 86) := by
        intro b
        have hpair := evalSpec_letIn (hext b)
          (evalSpec_letIn (evalSpec_var3 A (a1 ++ [b]) a1 [] y [])
            (evalSpec_pairEnvExpr A y (a1 ++ [b]) (a1 :: [] :: [y])))
        have hmp : EvalSpec A Mp.expr [pairWord y (a1 ++ [b])]
            (Mp.eval A (pairWord y (a1 ++ [b]))) (Mp.clock (pairWord y (a1 ++ [b])).length) :=
          ⟨hMp_ok _, rfl⟩
        exact evalSpec_mono (evalSpec_call hpair hmp) (by omega)
      have h1p : y.length + 1 ≤ (y.length + 1) ^ dS := by
        have hle : 1 ≤ dS := le_max_right _ _
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos y.length) hle
      have hdist : cS * (y.length + 1) ^ dS =
          Mf.coeff * (y.length + 1) ^ dS + Mf.coeff * (y.length + 1) ^ dS +
          2 * (Mp.coeff * 4 ^ Mp.deg * (y.length + 1) ^ dS) + 2 * (Mp.coeff * (y.length + 1) ^ dS) +
          400 * (y.length + 1) ^ dS := by dsimp [cS]; ring
      have hcost_tot : (1 + Mf.clock a1.length + 1 + 1 + 1) +
          ((20 * a1.length + 44 * y.length + Mp.clock (pairWord y (a1 ++ [false])).length + 86) +
           ((20 * a1.length + 44 * y.length + Mp.clock (pairWord y (a1 ++ [true])).length + 86) +
            (20 * a1.length + 19) + 1) + 1) + 1 ≤ stepCost := by
        have hmF := hmp_le false; have hmT := hmp_le true
        have h10 : 1 ≤ (y.length + 1) ^ dS := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have h400 : 400 * (y.length + 1) ≤ 400 * (y.length + 1) ^ dS := Nat.mul_le_mul_left 400 h1p
        have hMfc : Mf.coeff ≤ Mf.coeff * (y.length + 1) ^ dS := Nat.le_mul_of_pos_right _ h10
        have hMpc : Mp.coeff ≤ Mp.coeff * (y.length + 1) ^ dS := Nat.le_mul_of_pos_right _ h10
        dsimp only [stepCost]; omega
      have hfeq := evalSpec_eqWord (evalSpec_call (evalSpec_var0 A a1 ([] :: [y])) (hMf a1))
        (evalSpec_var2 A a1 [] y [])
      refine evalSpec_mono (evalSpec_ite hfeq
        (cb := (20 * a1.length + 44 * y.length + Mp.clock (pairWord y (a1 ++ [false])).length + 86) +
          ((20 * a1.length + 44 * y.length + Mp.clock (pairWord y (a1 ++ [true])).length + 86) +
            (20 * a1.length + 19) + 1) + 1) ?_) (by omega)
      cases hfa : (f a1 == y) with
      | true =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, s1, hfa]
          exact evalSpec_mono (evalSpec_var0 A a1 ([] :: [y])) (by omega)
      | false =>
          simp only [List.isEmpty_nil, ↓reduceIte, s1, hfa, Bool.false_eq_true]
          refine evalSpec_ite (htest false)
            (cb := (20 * a1.length + 44 * y.length + Mp.clock (pairWord y (a1 ++ [true])).length + 86) +
              (20 * a1.length + 19) + 1) ?_
          have hdF : (Mp.eval A (pairWord y (a1 ++ [false]))).isEmpty =
              !prefixSearchLang f (pairWord y (a1 ++ [false])) := by
            have := hMp_dec (pairWord y (a1 ++ [false]))
            simp only [OracleWProg.decides] at this
            rw [← this, Bool.not_not]
          rw [hdF]
          cases hpsF : prefixSearchLang f (pairWord y (a1 ++ [false])) with
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact evalSpec_mono (hext false) (by omega)
          | false =>
              simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
              refine evalSpec_ite (htest true) (cb := 20 * a1.length + 19) ?_
              have hdT : (Mp.eval A (pairWord y (a1 ++ [true]))).isEmpty =
                  !prefixSearchLang f (pairWord y (a1 ++ [true])) := by
                have := hMp_dec (pairWord y (a1 ++ [true]))
                simp only [OracleWProg.decides] at this
                rw [← this, Bool.not_not]
              rw [hdT]
              cases hpsT : prefixSearchLang f (pairWord y (a1 ++ [true])) with
              | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  exact hext true
              | false =>
                  simp only [Bool.not_false, ↓reduceIte]
                  exact evalSpec_mono (evalSpec_var0 A a1 ([] :: [y])) (by omega)
    have hs1_len : ∀ a1 : Word, (s1 y a1).length ≤ a1.length + 1 := by
      intro a1; dsimp only [s1]; split_ifs <;> simp
    have hloop : ∀ (S : Nat) (hS : ∀ a1 : Word, a1.length ≤ y.length →
        EvalSpec A step1 (a1 :: [] :: [y]) (s1 y a1) S) (k : Nat) (fuel : Nat) (a1 : Word),
        a1.length + k ≤ y.length → k * (S + 2) + 1 ≤ fuel →
        let r := evalLoop A fuel k step1 (.constWord []) a1 [] [y]
        r.ok = true ∧ r.val = (iterPair (fun a _ => s1 y a) (fun _ _ => []) k (a1, [])).1 ∧
          fuel - (k * (S + 2) + 1) ≤ r.remFuel := by
      intro S hS k
      induction k with
      | zero =>
          intro fuel a1 _ hfuel
          cases fuel with
          | zero => omega
          | succ fuel => simp [evalLoop, iterPair]
      | succ k ih =>
          intro fuel a1 hlen hfuel
          cases fuel with
          | zero => omega
          | succ fuel =>
              have hmul : (k + 1) * (S + 2) = k * (S + 2) + (S + 2) := by ring
              have h1 := evalWExpr_of_evalSpec (fuel := fuel) (hS a1 (by clear * - hlen; omega))
                (by clear * - hmul hfuel; omega)
              have h1r := h1.2.2
              have h2 := evalWExpr_of_evalSpec
                (fuel := (evalWExpr A fuel step1 (a1 :: [] :: [y])).remFuel)
                (evalSpec_constWord A [] (a1 :: [] :: [y]))
                (le_trans (by clear * - hmul hfuel; omega : 1 ≤ fuel - S) h1r)
              have h2r := h2.2.2
              have h12r := le_trans (Nat.sub_le_sub_right h1r 1) h2r
              have hnext_fuel : k * (S + 2) + 1 ≤
                  (evalWExpr A (evalWExpr A fuel step1 (a1 :: [] :: [y])).remFuel
                    (.constWord []) (a1 :: [] :: [y])).remFuel :=
                le_trans (by clear * - hmul hfuel; omega : k * (S + 2) + 1 ≤ fuel - S - 1) h12r
              have hrec := ih _ (s1 y a1) (by have := hs1_len a1; clear * - hlen this; omega) hnext_fuel
              have hrr := hrec.2.2
              simp only [evalLoop, iterPair, min_evalWExpr_remFuel₂, min_evalWExpr_remFuel,
                h1.1, h1.2.1, h2.1, h2.2.1, Bool.true_and]
              refine ⟨hrec.1, hrec.2.1, ?_⟩
              exact le_trans
                (by clear * - hmul hfuel; omega :
                  fuel + 1 - ((k + 1) * (S + 2) + 1) ≤ (fuel - S - 1) - (k * (S + 2) + 1))
                (le_trans (Nat.sub_le_sub_right h12r _) hrr)
    have hwrap : ∀ (S : Nat),
        (∀ a1 : Word, a1.length ≤ y.length → EvalSpec A step1 (a1 :: [] :: [y]) (s1 y a1) S) →
        EvalSpec A invExpr [y] (invFn y) (y.length * (S + 2) + 6) := by
      intro S hS
      unfold EvalSpec
      let f0 := y.length * (S + 2) + 5
      have hsucc : y.length * (S + 2) + 6 = f0 + 1 := rfl
      rw [hsucc]
      have hf0 : f0 = y.length * (S + 2) + 5 := rfl
      have hc := evalWExpr_of_evalSpec (fuel := f0) (evalSpec_var0 A y []) (by clear * - hf0; omega)
      have hcr := hc.2.2
      have hi1 := evalWExpr_of_evalSpec
        (fuel := (evalWExpr A f0 (.var 0) [y]).remFuel)
        (evalSpec_constWord A [] [y])
        (le_trans (by clear * - hf0; omega : 1 ≤ f0 - 1) hcr)
      have h1r := le_trans (Nat.sub_le_sub_right hcr 1) hi1.2.2
      have hi2 := evalWExpr_of_evalSpec
        (fuel := (evalWExpr A (evalWExpr A f0 (.var 0) [y]).remFuel (.constWord []) [y]).remFuel)
        (evalSpec_constWord A [] [y])
        (le_trans (by clear * - hf0; omega : 1 ≤ f0 - 1 - 1) h1r)
      have h2r := le_trans (Nat.sub_le_sub_right h1r 1) hi2.2.2
      have hrun := hloop S hS y.length
        (evalWExpr A (evalWExpr A (evalWExpr A f0 (.var 0) [y]).remFuel (.constWord []) [y]).remFuel
          (.constWord []) [y]).remFuel [] (by simp)
        (le_trans (by clear * - hf0; omega : y.length * (S + 2) + 1 ≤ f0 - 1 - 1 - 1) h2r)
      simp only [invExpr, evalWExpr, min_evalWExpr_remFuel₃, min_evalWExpr_remFuel₂,
        min_evalWExpr_remFuel, hc.1, hc.2.1, hi1.1, hi1.2.1, hi2.1, hi2.2.1, Bool.true_and]
      exact ⟨hrun.1, hrun.2.1⟩
    refine ⟨y.length * (stepCost + 2) + 6, ?_, hwrap stepCost hs1_le⟩
    have hpow : (y.length + 1) * (y.length + 1) ^ dS = (y.length + 1) ^ (dS + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h1p : y.length + 1 ≤ (y.length + 1) ^ (dS + 1) := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos y.length) (Nat.succ_pos dS)
    have hmul : y.length * (stepCost + 2) ≤ (y.length + 1) * (stepCost + 2) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hexp : (y.length + 1) * (stepCost + 2) =
        cS * (y.length + 1) ^ (dS + 1) + (cS + 2) * (y.length + 1) := by
      dsimp only [stepCost]; rw [← hpow]; ring
    have hc2 : (cS + 2) * (y.length + 1) ≤ (cS + 2) * (y.length + 1) ^ (dS + 1) :=
      Nat.mul_le_mul_left _ h1p
    have htot : (2 * cS + 20) * (y.length + 1) ^ (dS + 1) =
        cS * (y.length + 1) ^ (dS + 1) + (cS + 2) * (y.length + 1) ^ (dS + 1) +
        18 * (y.length + 1) ^ (dS + 1) := by ring
    have h18 : 18 ≤ 18 * (y.length + 1) ^ (dS + 1) :=
      Nat.le_mul_of_pos_right 18 (Nat.one_le_pow _ _ (Nat.succ_pos _))
    calc y.length * (stepCost + 2) + 6
        ≤ (y.length + 1) * (stepCost + 2) + 18 := Nat.add_le_add hmul (by decide)
      _ = cS * (y.length + 1) ^ (dS + 1) + (cS + 2) * (y.length + 1) + 18 := by rw [hexp]
      _ ≤ cS * (y.length + 1) ^ (dS + 1) + (cS + 2) * (y.length + 1) ^ (dS + 1) +
            18 * (y.length + 1) ^ (dS + 1) :=
          Nat.add_le_add (Nat.add_le_add_left hc2 _) h18
      _ = (2 * cS + 20) * (y.length + 1) ^ (dS + 1) := htot.symm
      _ ≤ (2 * cS + 20) * (y.length + 1) ^ (dS + 1) + (2 * cS + 20) + 1 :=
          Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
  exact ⟨invFn, hinvPoly, hinv_eq⟩

/-- **Sharpness Contrast 2 (`kmr89_p_eq_np_trivializes_empty_oracle`):**
1. **Empty-oracle degeneracy:** Relative to `emptyOracle`, every `kmrScrambleAt k N₀ emptyOracle`
   fails injectivity (all words of length `n ≥ N₀` collapse to `true :: false^{5n+4}`).
2. **`P^A = NP^A` collapse trivializes scrambling:** Relative to any oracle `A` satisfying
   `∀ L, OracleInNP A L → OracleInP A L`, every `1`-to-`1` strictly length-increasing
   `PolyFnRel A` function `f` is `P^A`-invertible (`IsPolyInvertibleRel A f`) and satisfies
   `PolyIsoRel A (univNP A) (imageLang f (univNP A))`. -/
theorem kmr89_p_eq_np_trivializes_empty_oracle :
    (∀ k N₀ : Nat, ¬ Function.Injective (kmrScrambleAt k N₀ emptyOracle)) ∧
    (∀ (A : Oracle), (∀ L : Word → Bool, OracleInNP A L → OracleInP A L) →
      ∀ (f : Word → Word), Function.Injective f → (∀ x : Word, x.length < (f x).length) →
        PolyFnRel A f →
        IsPolyInvertibleRel A f ∧ PolyIsoRel A (univNP A) (imageLang f (univNP A))) := by
  refine ⟨kmrScrambleAt_emptyOracle_not_injective, fun A hCol f hinj hli hf => ?_⟩
  have hinv := polyInvertible_of_p_eq_np hCol hinj hli hf
  exact ⟨hinv, (kmr89_invertible_scrambler_iso A f hli hf hinv).2⟩

/-! ## Section 3: Sharpness Contrast 3 — Finite Obstruction, Non-Invertibility & Non-Paddability -/

/-- **Sharpness Contrast 3 (`kmr89_scrambled_image_lacks_p_inverter`):**
1. **Finite combinatorial ceiling:** For any tag `k`, `N₀ ≤ n`, clocked machine `M`, and horizon
   `D` covering `scrambleTag k x i` (`|x| = n`), the fraction of `(x, f)` pairs inverted by `M`
   satisfies `card ≤ (M.clock (5 * n + 5) + 1) * 2 ^ D`.
2. **Measure-`1` simultaneous non-invertibility and non-paddability:** With Cantor measure `1`
   over random oracles `R` (and explicitly for `kmrRandOracle`), for every tag `k` there exists
   `N₀` such that `kmrScrambleAt k N₀ R` is `1`-to-`1`, strictly length-increasing, and
   `PolyFnRel R`, yet `¬ IsPolyInvertibleRel R (kmrScrambleAt k N₀ R)` AND the `NP^R`-complete
   language `kmrScrambledNP k N₀ R` is NOT `P^R`-paddable (`¬ IsPolyPaddableRel R`). -/
theorem kmr89_scrambled_image_lacks_p_inverter :
    (∀ (k N₀ n D : Nat) (M : OracleWProg), N₀ ≤ n →
      (∀ (x : Fin n → Bool) (i : Fin (scrambleOutLen n)),
        wordToNat (scrambleTag k (finVecToWord x) i.val) < D) →
      let ext : (Fin D → Bool) → Oracle := fun f m => if h : m < D then f ⟨m, h⟩ else false
      ((Finset.univ : Finset ((Fin n → Bool) × (Fin D → Bool))).filter fun p =>
        M.eval (ext p.2) (kmrScrambleAt k N₀ (ext p.2) (finVecToWord p.1)) = finVecToWord p.1).card ≤
        (M.clock (5 * n + 5) + 1) * 2 ^ D) ∧
    RandomOracleEvent { R : Oracle | ∀ k : Nat, ∃ N₀ : Nat,
      Function.Injective (kmrScrambleAt k N₀ R) ∧
      (∀ x : Word, x.length < (kmrScrambleAt k N₀ R x).length) ∧
      PolyFnRel R (kmrScrambleAt k N₀ R) ∧
      ¬ IsPolyInvertibleRel R (kmrScrambleAt k N₀ R) ∧
      HasRelNPCompleteness R (kmrScrambledNP k N₀ R) ∧
      ¬ IsPolyPaddableRel R (kmrScrambledNP k N₀ R) } ∧
    (∀ k : Nat, ∃ N₀ : Nat,
      Function.Injective (kmrScrambleAt k N₀ kmrRandOracle) ∧
      (∀ x : Word, x.length < (kmrScrambleAt k N₀ kmrRandOracle x).length) ∧
      PolyFnRel kmrRandOracle (kmrScrambleAt k N₀ kmrRandOracle) ∧
      ¬ IsPolyInvertibleRel kmrRandOracle (kmrScrambleAt k N₀ kmrRandOracle) ∧
      HasRelNPCompleteness kmrRandOracle (kmrScrambledNP k N₀ kmrRandOracle) ∧
      ¬ IsPolyPaddableRel kmrRandOracle (kmrScrambledNP k N₀ kmrRandOracle)) := by
  have hbuild : ∀ R ∈ KMR89MasterEvent, ∀ k : Nat, ∃ N₀ : Nat,
      Function.Injective (kmrScrambleAt k N₀ R) ∧
      (∀ x : Word, x.length < (kmrScrambleAt k N₀ R x).length) ∧
      PolyFnRel R (kmrScrambleAt k N₀ R) ∧
      ¬ IsPolyInvertibleRel R (kmrScrambleAt k N₀ R) ∧
      HasRelNPCompleteness R (kmrScrambledNP k N₀ R) ∧
      ¬ IsPolyPaddableRel R (kmrScrambledNP k N₀ R) := by
    intro R hR k
    obtain ⟨N₀, hinj⟩ := hR.1 k
    have hpoly := kmrScrambleAt_polyFnRel k N₀ R
    have hli := kmrScrambleAt_length_gt k N₀ R
    have hcomp := hasRelNPCompleteness_kmrScrambledNP hinj
    have hnoniso := hR.2.2.1 k N₀
    have hnotInv : ¬ IsPolyInvertibleRel R (kmrScrambleAt k N₀ R) := fun hinv =>
      hnoniso (kmr89_invertible_scrambler_iso R (kmrScrambleAt k N₀ R) hli hpoly hinv).2
    have hnotPad : ¬ IsPolyPaddableRel R (kmrScrambledNP k N₀ R) := fun hpad =>
      hnoniso (berman_hartmanis_np_complete_paddable_iso hcomp hpad)
    exact ⟨N₀, hinj, hli, hpoly, hnotInv, hcomp, hnotPad⟩
  exact ⟨fun k N₀ n D M hn hD => kmr89_finite_inversion_pair_bound k N₀ n D M hn hD,
    randomOracleEvent_mono hbuild kmr89_master_event_measure_one,
    hbuild kmrRandOracle kmrRandOracle_mem_master⟩

/-! ## Section 4: Four Pure-`decide` Executable Finite Witnesses -/

/-- Witness 1: `4`-bit affine permutation `x ↦ (5 * x + 3) mod 16` vs. colliding affine map
`x ↦ (4 * x + 3) mod 16` on `Fin 16`. -/
def perm4 (x : Fin 16) : Fin 16 := ⟨(5 * x.val + 3) % 16, Nat.mod_lt _ (by decide)⟩

/-- Colliding `4`-bit map `x ↦ (4 * x + 3) mod 16` on `Fin 16` (4-to-1). -/
def coll4 (x : Fin 16) : Fin 16 := ⟨(4 * x.val + 3) % 16, Nat.mod_lt _ (by decide)⟩

/-- **Executable Witness 1 (`kmr89_witness_four_bit_scrambler`, pure `decide`):**
`perm4` is bijective with `0` distinct-input collisions across all `256` pairs in `Fin 16 × Fin 16`,
whereas `coll4` suffers `48` distinct-input collisions and hits only `4` distinct outputs. -/
theorem kmr89_witness_four_bit_scrambler :
    ((List.finRange 16).all fun y => (List.finRange 16).any fun x => perm4 x == y) = true ∧
    ((List.finRange 16).flatMap fun x => (List.finRange 16).filter fun y => x ≠ y ∧ perm4 x = perm4 y).length = 0 ∧
    ((List.finRange 16).flatMap fun x => (List.finRange 16).filter fun y => x ≠ y ∧ coll4 x = coll4 y).length = 48 ∧
    ((List.finRange 16).map coll4).eraseDups.length = 4 := by
  decide

/-- Witness 2 finite `2`-bit scrambler reading a `6`-bit oracle table `t : Fin 64` (3 disjoint
2-bit blocks, one per `x : Fin 3`). -/
def toyScramble (t : Fin 64) (x : Fin 3) : Fin 4 :=
  let b0 := (t.val / (2 ^ (2 * x.val))) % 2
  let b1 := (t.val / (2 ^ (2 * x.val + 1))) % 2
  ⟨b0 + 2 * b1, by omega⟩

/-- A `0`-query deterministic inverter guessing `y` directly (`inv0 y = y`). -/
def toyInv0 (y : Fin 4) : Fin 4 := y

/-- A `1`-query deterministic inverter querying block `0` of `t` and returning `0` on match, else `y`. -/
def toyInv1 (t : Fin 64) (y : Fin 4) : Fin 4 :=
  if toyScramble t 0 == y then 0 else y

/-- **Executable Witness 2 (`kmr89_witness_finite_cantor_noninvertibility`, pure `decide`):**
Across all `3 * 64 = 192` input-oracle pairs `(x, t) ∈ Fin 3 × Fin 64`:
- `toyInv0` (0 queries) inverts exactly `48` pairs (`48 / 192 = 1 / 4`, matching `≤ 1 * 64`);
- `toyInv1` (1 block query) inverts exactly `88` pairs (`88 / 192 = 11 / 24`, strictly below
  the finite block-swap ceiling `(1 + 1) * 64 = 128`), and only `2` of the `64` oracles allow
  `toyInv1` to invert all `3` inputs simultaneously (`2 / 64 = 1 / 32`). -/
theorem kmr89_witness_finite_cantor_noninvertibility :
    ((List.finRange 64).flatMap fun t =>
      (List.finRange 3).filter fun x => (toyInv0 (toyScramble t x)).val == x.val).length = 48 ∧
    ((List.finRange 64).flatMap fun t =>
      (List.finRange 3).filter fun x => (toyInv1 t (toyScramble t x)).val == x.val).length = 88 ∧
    ((List.finRange 64).filter fun t =>
      (List.finRange 3).all fun x => (toyInv1 t (toyScramble t x)).val == x.val).length = 2 ∧
    88 ≤ (1 + 1) * 64 := by
  decide

/-- Witness 3 concrete `1`-to-`1` strictly length-increasing invertible padding maps on words:
`toyF x = true :: x`, `toyFInv y = y.tail`, `toyG y = false :: y`, `toyGInv x = x.tail`. -/
def toyBHMap (x : Word) : Word :=
  bhMap (fun w => true :: w) List.tail (fun w => false :: w) List.tail x

/-- Witness 3 inverse Berman–Hartmanis Cantor–Bernstein map on words. -/
def toyBHMapInv (y : Word) : Word :=
  bhMapInv (fun w => true :: w) List.tail (fun w => false :: w) List.tail y

/-- **Executable Witness 3 (`kmr89_witness_bh_padding_vs_noninverse`, pure `decide`):**
1. Exact `univPad` / `univUnpad` round-trip and strict length increase on concrete words;
2. Exact Berman–Hartmanis Cantor–Bernstein bijection (`toyBHMapInv (toyBHMap x) = x` and
   `toyBHMap (toyBHMapInv y) = y`) on all 15 words of length `≤ 3`;
3. Concrete non-invertibility witness: for the all-zero `6`-bit oracle table, no constant
   (`0`-query) guesser `toyInv0` recovers all `3` preimages. -/
theorem kmr89_witness_bh_padding_vs_noninverse :
    univUnpad (univPad [true, false] [false, true, true]) = [false, true, true] ∧
    ([true, false].length + [false, true, true].length <
      (univPad [true, false] [false, true, true]).length) ∧
    ((allWordsOfLenLt 4).all fun w =>
      (toyBHMapInv (toyBHMap w) == w) && (toyBHMap (toyBHMapInv w) == w)) = true ∧
    ((List.finRange 3).any fun x => (toyInv0 (toyScramble ⟨0, by decide⟩ x)).val != x.val) = true := by
  decide

/-- Witness 4 tiny `3`-variable CNF formula evaluator: a clause is a list of `(Fin 3 × Bool)`
literals `(varIdx, isPositive)`, and a CNF formula is a list of clauses. -/
def evalCNF3 (cnf : List (List (Fin 3 × Bool))) (asgn : Fin 3 → Bool) : Bool :=
  cnf.all fun cl => cl.any fun lit => asgn lit.1 == lit.2

/-- Exact decidable satisfiability predicate for `3`-variable CNF formulas. -/
def isSatCNF3 (cnf : List (List (Fin 3 × Bool))) : Bool :=
  (List.finRange 8).any fun m =>
    evalCNF3 cnf fun i => ((m.val / (2 ^ i.val)) % 2) == 1

/-- Concrete satisfiable `3`-CNF formula `(x₀ ∨ ¬x₁) ∧ (x₁ ∨ x₂) ∧ (¬x₀ ∨ x₂)` encoded as a word. -/
def satCNF3Example : List (List (Fin 3 × Bool)) :=
  [[(0, true), (1, false)], [(1, true), (2, true)], [(0, false), (2, true)]]

/-- Concrete unsatisfiable `3`-CNF formula `(x₀) ∧ (¬x₀ ∨ x₁) ∧ (¬x₁)`. -/
def unsatCNF3Example : List (List (Fin 3 × Bool)) :=
  [[(0, true)], [(0, false), (1, true)], [(1, false)]]

/-- **Executable Witness 4 (`kmr89_witness_sat_tag_encryption`, pure `decide`):**
Exact `3`-CNF satisfiability separation (`satCNF3Example` satisfiable, `unsatCNF3Example`
unsatisfiable) together with exact `scrambleTag` / `decodeScrambleTag` round-trip and
cross-tag disjointness across tags `k = 0, 1` and output bit indices `i = 0, 1, 2`. -/
theorem kmr89_witness_sat_tag_encryption :
    isSatCNF3 satCNF3Example = true ∧
    isSatCNF3 unsatCNF3Example = false ∧
    decodeScrambleTag (scrambleTag 0 [true, false, true] 2) = some (0, [true, false, true], 2) ∧
    decodeScrambleTag (scrambleTag 1 [true, false, true] 2) = some (1, [true, false, true], 2) ∧
    scrambleTag 0 [true, false, true] 2 ≠ scrambleTag 1 [true, false, true] 2 ∧
    decodeScrambleTag (scrambleTag 0 [false, false] 0) = some (0, [false, false], 0) := by
  decide

end PNP.KMR89SharpnessAndWitnessTheorem

