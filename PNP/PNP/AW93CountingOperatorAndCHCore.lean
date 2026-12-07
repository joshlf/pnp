/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Allender–Wagner (1993): Counting Operator Calculus and Counting Hierarchy Core

This module provides the concrete clocked machine, adaptive oracle machine, polynomial-space
evaluator, and Wagner–Torán complexity operator foundation for Eric Allender and Klaus W. Wagner,
*"Counting Hierarchies: Polynomial Time and Constant Depth Circuits"*, in
*Current Trends in Theoretical Computer Science: Essays and Surveys*, World Scientific,
pp. 469–483, 1993 (`doi:10.1142/9789812794499_0035`), synthesizing Wagner (1986) and Torán (1991).

## Main Contents

1. **Words, Polynomial Bounds, Bit/Fin Bijections, and Self-Delimiting Pair Codecs (`Section 1`):**
   - `Word := List Bool`, `Lang := Word → Bool`, `complLang`, `PolyBound` (`eval`, `const`,
     `idPlusOne`, `add`, `mul`, `comp`, `atLeastOne`) with monotonicity and algebraic upper bounds.
   - LSB-first (`bitsOfFin`, `natOfBits`) and MSB-first (`bitsOfFinMSB`, `natOfBitsMSB`) bit-vector
     bijections, `splitFinEquiv`, `card_filter_split_pad`, and the self-delimiting codec
     `pairWord` / `unpairWord`.
   - Concrete finite-state DFA transition runner `runDFATable`.
2. **Concrete Clocked `WordProg`, `OracleWordProg`, and `SpaceProg` (`Section 2`):**
   - Countable syntactic polynomial-time program AST `WordProg` (with `NatExpr` index/length
     arithmetic, bounded counting `countGe`, parity loops `parityRange`, slice projection
     `subSlice`, pair packing/copying, parallel witness construction `buildWit`, sequential
     adaptive witness iteration `iterWit`, clean environment scoping `withEnv0` / `withEnv1`,
     unary-length projection, and `dfaInput`), intrinsic step cost `steps`, structural polynomial
     bound `timeBound`, and unconditional `WordProg.steps_le_timeBound`.
   - Adaptive polynomial-query oracle programs `OracleWordProg` with pure `WordProg` query/finalize
     fields, chronological answer-vector semantics `evalOracle`, candidate-answer verification
     `validAnswerVec`, uniqueness (`validAnswerVec_unique`), and exact `P`-oracle elimination
     (`OracleWordProg.elimPOracle`, `inPWith_of_inP`, `inPPWith_of_inP`).
   - Concrete polynomial-space evaluator `SpaceProg` with structural `spaceBound : PolyBound`
     defining `InPSPACE`.
3. **Complexity Classes and Wagner–Torán Counting Operator Calculus (`Section 3`):**
   - Exact witness-counting classes `InP`, `InNP`, `InCoNP`, `InPP`, `InCeqP`, `InParityP`,
     `InBPP`, relativized `InPWith`, `InNPWith`, `InPPWith`, the Counting Hierarchy
     `InCHLevel k` (`C_0^P = P`, `C_{k+1}^P = PP^{C_k^P}`), `InCH`, the Polynomial Hierarchy
     `InPHLevel k`, `InPH`, and `InPSPACE`.
   - Wagner–Torán operators `ExistsOp`, `ForallOp`, `COp`, `CeqOp`, `ParityOp`, `BPOp`, `BPExpOp`,
     their monotonicity, exact `P`-operator equivalences, `IsPolyClosed`,
     `existsOp_subset_cOp`, `forallOp_subset_cOp`, `bpOp_subset_cOp`, `ceqOp_subset_cOp`,
     exact complement closure `PP^O = co-PP^O` and `C_k^P = co-C_k^P` (`chLevel_compl_closed`),
     `C_1^P = PP` (`chLevel_one_iff_pp`), `C_k^P ⊆ C_{k+1}^P`, `Σ_k^P ⊆ C_k^P`, `P^{PP} ⊆ C_2^P`,
     `CH ⊆ PSPACE`, and upward collapse (`CH_k = CH_{k+1} → CH = CH_k`).
-/

set_option autoImplicit false

namespace PNP.AW93CountingOperatorAndCHCore

open scoped BigOperators

/-! ## Section 1: Words, Polynomial Bounds, Bit/Fin Bijections, and Pair Codecs -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Boolean decision language over binary words. -/
abbrev Lang := Word → Bool

/-- Pointwise Boolean complement of a language. -/
def complLang (L : Lang) : Lang := fun x => !L x

/-- Double complementation is the identity on Boolean languages. -/
@[simp] theorem complLang_complLang (L : Lang) : complLang (complLang L) = L := by
  funext x
  simp [complLang]

/-- Concrete polynomial upper bound `n ↦ coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Leading nonnegative integer coefficient.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluate a `PolyBound` at natural-number size `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial `n ↦ c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial `n ↦ n + 1`. -/
def PolyBound.idPlusOne : PolyBound := ⟨1, 1⟩

/-- Pointwise upper-bound sum of two `PolyBound`s. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Exact pointwise product of two `PolyBound`s. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- Polynomial upper bound on the composition `n ↦ p.eval (q.eval n)`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, q.deg * p.deg⟩

/-- Ensure a polynomial evaluates to at least `1` on every input. -/
def PolyBound.atLeastOne (p : PolyBound) : PolyBound :=
  ⟨p.coeff + 1, p.deg⟩

/-- Constant polynomial evaluates to `c`. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.eval, PolyBound.const]

/-- Linear polynomial `idPlusOne` evaluates to `n + 1`. -/
@[simp] theorem PolyBound.eval_idPlusOne (n : Nat) : PolyBound.idPlusOne.eval n = n + 1 := by
  simp [PolyBound.eval, PolyBound.idPlusOne]

/-- `PolyBound.eval` is monotone in its input argument. -/
theorem PolyBound.eval_mono (p : PolyBound) {a b : Nat} (h : a ≤ b) :
    p.eval a ≤ p.eval b :=
  Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) p.deg)

/-- `PolyBound.add` upper-bounds the sum of its two summands. -/
theorem PolyBound.eval_add_ge (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have hp : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right h1 (le_max_left _ _)
  have hq : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right h1 (le_max_right _ _)
  simp only [PolyBound.eval, PolyBound.add, Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hq)

/-- Left summand is bounded by `PolyBound.add`. -/
theorem PolyBound.eval_le_add_left (p q : PolyBound) (n : Nat) :
    p.eval n ≤ (p.add q).eval n :=
  le_trans (Nat.le_add_right _ _) (PolyBound.eval_add_ge p q n)

/-- Right summand is bounded by `PolyBound.add`. -/
theorem PolyBound.eval_le_add_right (p q : PolyBound) (n : Nat) :
    q.eval n ≤ (p.add q).eval n :=
  le_trans (Nat.le_add_left _ _) (PolyBound.eval_add_ge p q n)

/-- `PolyBound.mul` evaluates to the exact product of the two polynomials. -/
theorem PolyBound.eval_mul_eq (p q : PolyBound) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  simp only [PolyBound.eval, PolyBound.mul, pow_add]
  ring

/-- `PolyBound.comp` upper-bounds `p.eval (q.eval n)`. -/
theorem PolyBound.eval_comp_ge (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  have hbase : q.eval n + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    simp only [PolyBound.eval]
    have hpow : 1 ≤ (n + 1) ^ q.deg := Nat.pow_pos (Nat.succ_pos n)
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hpow _
  have hpow := Nat.pow_le_pow_left hbase p.deg
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  simp only [PolyBound.eval, PolyBound.comp]
  calc p.coeff * (q.eval n + 1) ^ p.deg
      ≤ p.coeff * ((q.coeff + 1) ^ p.deg * (n + 1) ^ (q.deg * p.deg)) :=
        Nat.mul_le_mul_left p.coeff hpow
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (q.deg * p.deg) := by ring

/-- `PolyBound.atLeastOne` is always at least `1` and dominates `p`. -/
theorem PolyBound.eval_atLeastOne_ge (p : PolyBound) (n : Nat) :
    max 1 (p.eval n) ≤ p.atLeastOne.eval n := by
  simp only [PolyBound.eval, PolyBound.atLeastOne]
  have h1 : 1 ≤ (n + 1) ^ p.deg := Nat.pow_pos (Nat.succ_pos n)
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- `PolyBound.atLeastOne` is strictly positive everywhere. -/
theorem PolyBound.eval_atLeastOne_pos (p : PolyBound) (n : Nat) :
    0 < p.atLeastOne.eval n := by
  have h := PolyBound.eval_atLeastOne_ge p n
  omega

/-- LSB-first `m`-bit binary word of `idx : Fin (2 ^ m)`. -/
def bitsOfFin (m : Nat) (idx : Fin (2 ^ m)) : Word :=
  List.ofFn fun i : Fin m => idx.val.testBit i.val

/-- LSB-first natural number decoded from a binary word. -/
def natOfBits : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

/-- MSB-first `m`-bit binary word of `idx : Fin (2 ^ m)`. -/
def bitsOfFinMSB (m : Nat) (idx : Fin (2 ^ m)) : Word :=
  (bitsOfFin m idx).reverse

/-- MSB-first natural number decoded from a binary word. -/
def natOfBitsMSB (w : Word) : Nat :=
  natOfBits w.reverse

/-- `bitsOfFin m idx` has exact length `m`. -/
@[simp] theorem bitsOfFin_length (m : Nat) (idx : Fin (2 ^ m)) :
    (bitsOfFin m idx).length = m := by
  simp [bitsOfFin]

/-- `bitsOfFinMSB m idx` has exact length `m`. -/
@[simp] theorem bitsOfFinMSB_length (m : Nat) (idx : Fin (2 ^ m)) :
    (bitsOfFinMSB m idx).length = m := by
  simp [bitsOfFinMSB]

/-- The `i`-th bit of `bitsOfFin m idx` is `idx.val.testBit i` for `i < m`. -/
theorem bitsOfFin_getD (m : Nat) (idx : Fin (2 ^ m)) (i : Nat) (hi : i < m) :
    (bitsOfFin m idx).getD i false = idx.val.testBit i := by
  simp [bitsOfFin, List.getD_eq_getElem?_getD, hi]

/-- `natOfBits` of a length-`m` word is strictly less than `2 ^ m`. -/
theorem natOfBits_lt (w : Word) : natOfBits w < 2 ^ w.length := by
  induction w with
  | nil => simp [natOfBits]
  | cons b bs ih =>
      simp only [natOfBits, List.length_cons, pow_succ]
      cases b <;> simp <;> omega

/-- `natOfBitsMSB` of a length-`m` word is strictly less than `2 ^ m`. -/
theorem natOfBitsMSB_lt (w : Word) : natOfBitsMSB w < 2 ^ w.length := by
  simpa [natOfBitsMSB, List.length_reverse] using natOfBits_lt w.reverse

/-- `natOfBits` over concatenated words decomposes via base-`2` shifting. -/
theorem natOfBits_append (u v : Word) :
    natOfBits (u ++ v) = natOfBits u + 2 ^ u.length * natOfBits v := by
  induction u with
  | nil => simp [natOfBits]
  | cons b bs ih =>
      simp only [List.cons_append, natOfBits, List.length_cons, pow_succ, ih]
      ring

/-- `natOfBitsMSB` over concatenated words decomposes via base-`2` shifting. -/
theorem natOfBitsMSB_append (u v : Word) :
    natOfBitsMSB (u ++ v) = natOfBitsMSB u * 2 ^ v.length + natOfBitsMSB v := by
  unfold natOfBitsMSB
  rw [List.reverse_append, natOfBits_append, List.length_reverse]
  ring

/-- `natOfBits` recovers `k` from its first `m` `testBit`s whenever `k < 2 ^ m`. -/
theorem natOfBits_ofFn_testBit : ∀ (m k : Nat), k < 2 ^ m →
    natOfBits (List.ofFn fun i : Fin m => k.testBit i.val) = k
  | 0, k, hk => by
      simp only [pow_zero] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      rfl
  | m + 1, k, hk => by
      rw [List.ofFn_succ]
      simp only [natOfBits, Fin.val_zero, Fin.val_succ, Nat.testBit_zero]
      have hdiv : k / 2 < 2 ^ m := by
        rw [pow_succ] at hk
        omega
      have hfn : (fun i : Fin m => k.testBit (i.val + 1)) =
          (fun i : Fin m => (k / 2).testBit i.val) := by
        funext i
        rw [Nat.testBit_succ]
      rw [hfn, natOfBits_ofFn_testBit m (k / 2) hdiv]
      by_cases hmod : k % 2 = 1 <;> simp [hmod] <;> omega

/-- `natOfBits` is a left inverse to `bitsOfFin`. -/
@[simp] theorem natOfBits_bitsOfFin (m : Nat) (idx : Fin (2 ^ m)) :
    natOfBits (bitsOfFin m idx) = idx.val :=
  natOfBits_ofFn_testBit m idx.val idx.isLt

/-- `natOfBitsMSB` is a left inverse to `bitsOfFinMSB`. -/
@[simp] theorem natOfBitsMSB_bitsOfFinMSB (m : Nat) (idx : Fin (2 ^ m)) :
    natOfBitsMSB (bitsOfFinMSB m idx) = idx.val := by
  simp [natOfBitsMSB, bitsOfFinMSB]

/-- `testBit` on `natOfBits w` recovers the `i`-th bit of `w`. -/
theorem testBit_natOfBits : ∀ (w : Word) (i : Nat),
    (natOfBits w).testBit i = w.getD i false
  | [], i => by simp [natOfBits]
  | b :: bs, 0 => by
      simp only [natOfBits, Nat.testBit_zero, List.getD_cons_zero]
      cases b <;> simp
  | b :: bs, i + 1 => by
      simp only [natOfBits, Nat.testBit_succ, List.getD_cons_succ]
      have hdiv : ((if b then 1 else 0) + 2 * natOfBits bs) / 2 = natOfBits bs := by
        cases b
        · simp
        · simp; omega
      rw [hdiv]
      exact testBit_natOfBits bs i

/-- `bitsOfFin` is a left inverse to `natOfBits` on words of length `m`. -/
theorem bitsOfFin_natOfBits (w : Word) :
    bitsOfFin w.length ⟨natOfBits w, natOfBits_lt w⟩ = w := by
  apply List.ext_getElem
  · simp
  · intro i _ hi2
    simp only [bitsOfFin, List.getElem_ofFn, testBit_natOfBits]
    simp [List.getD_eq_getElem?_getD, hi2]

/-- `bitsOfFinMSB` is a left inverse to `natOfBitsMSB` on words of length `m`. -/
theorem bitsOfFinMSB_natOfBitsMSB (w : Word) :
    bitsOfFinMSB w.length ⟨natOfBitsMSB w, natOfBitsMSB_lt w⟩ = w := by
  unfold bitsOfFinMSB
  have h : bitsOfFin w.length ⟨natOfBitsMSB w, natOfBitsMSB_lt w⟩ = w.reverse := by
    apply List.ext_getElem
    · simp
    · intro i _ hi2
      simp only [bitsOfFin, List.getElem_ofFn, natOfBitsMSB, testBit_natOfBits,
        List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem hi2]
      rfl
  rw [h, List.reverse_reverse]

/-- `bitsOfFin m` is injective on `Fin (2 ^ m)`. -/
theorem bitsOfFin_inj {m : Nat} {a b : Fin (2 ^ m)}
    (h : bitsOfFin m a = bitsOfFin m b) : a = b := by
  apply Fin.ext
  have := congrArg natOfBits h
  simpa using this

/-- `bitsOfFinMSB m` is injective on `Fin (2 ^ m)`. -/
theorem bitsOfFinMSB_inj {m : Nat} {a b : Fin (2 ^ m)}
    (h : bitsOfFinMSB m a = bitsOfFinMSB m b) : a = b := by
  apply Fin.ext
  have := congrArg natOfBitsMSB h
  simpa using this

/-- `bitsOfFin m ⟨0, _⟩` is `List.replicate m false`. -/
theorem bitsOfFin_zero (m : Nat) :
    bitsOfFin m ⟨0, Nat.two_pow_pos m⟩ = List.replicate m false := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [bitsOfFin]

/-- Exact splitting equivalence `Fin (2 ^ (a + b)) ≃ Fin (2 ^ a) × Fin (2 ^ b)`. -/
def splitFinEquiv (a b : Nat) : Fin (2 ^ (a + b)) ≃ Fin (2 ^ a) × Fin (2 ^ b) where
  toFun x :=
    (⟨x.val % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos a)⟩,
     ⟨x.val / 2 ^ a, by
       have hx : x.val < 2 ^ a * 2 ^ b := by
         rw [← pow_add]
         exact x.isLt
       exact Nat.div_lt_of_lt_mul hx⟩)
  invFun p :=
    ⟨p.1.val + 2 ^ a * p.2.val, by
      rw [pow_add]
      have h1 := p.1.isLt
      have h2 := p.2.isLt
      have hmul : 2 ^ a * (p.2.val + 1) ≤ 2 ^ a * 2 ^ b :=
        Nat.mul_le_mul_left (2 ^ a) h2
      linarith⟩
  left_inv x := by
    apply Fin.ext
    simpa [Nat.add_comm] using Nat.mod_add_div x.val (2 ^ a)
  right_inv p := by
    apply Prod.ext <;> apply Fin.ext
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
    · simp [Nat.add_mul_div_left _ _ (Nat.two_pow_pos a), Nat.div_eq_of_lt p.1.isLt]

/-- `splitFinEquiv.symm` corresponds exactly to word concatenation under `bitsOfFin`. -/
theorem bitsOfFin_splitFinEquiv_symm (a b : Nat) (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) :
    bitsOfFin (a + b) ((splitFinEquiv a b).symm (u, v)) = bitsOfFin a u ++ bitsOfFin b v := by
  have hlen : (bitsOfFin a u ++ bitsOfFin b v).length = a + b := by simp
  have hnat : natOfBits (bitsOfFin a u ++ bitsOfFin b v) =
      ((splitFinEquiv a b).symm (u, v)).val := by
    rw [natOfBits_append, bitsOfFin_length, natOfBits_bitsOfFin, natOfBits_bitsOfFin]
    rfl
  have h := bitsOfFin_natOfBits (bitsOfFin a u ++ bitsOfFin b v)
  rw [← h]
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    have hL : (bitsOfFin (a + b) ((splitFinEquiv a b).symm (u, v)))[i]'hi1 =
        ((splitFinEquiv a b).symm (u, v)).val.testBit i := by
      simp [bitsOfFin]
    have hR : (bitsOfFin (bitsOfFin a u ++ bitsOfFin b v).length
        ⟨natOfBits (bitsOfFin a u ++ bitsOfFin b v), natOfBits_lt _⟩)[i]'hi2 =
        (natOfBits (bitsOfFin a u ++ bitsOfFin b v)).testBit i := by
      simp [bitsOfFin]
    rw [hL, hR, hnat]

private theorem bitsOfFin_equiv_cast_symm {x y : Nat} (hxy : x = y) (idx : Fin (2 ^ y)) :
    bitsOfFin x ((Equiv.cast (congrArg (fun k => Fin (2 ^ k)) hxy)).symm idx) =
      bitsOfFin y idx := by
  subst hxy
  rfl

/-- Reusable witness-padding helper: for any `M ≥ a + b`, counting over `Fin (2 ^ M)` where
`P` depends only on the first `a` bits and next `b` bits splits into a double sum scaled by
`2 ^ (M - (a + b))`. -/
theorem card_filter_split_pad {a b M : Nat} (hM : a + b ≤ M)
    (P : Word → Word → Bool) :
    (Finset.univ.filter fun w : Fin (2 ^ M) =>
      let ws := bitsOfFin M w
      P (ws.take a) ((ws.drop a).take b) = true).card =
    (∑ u : Fin (2 ^ a), ∑ v : Fin (2 ^ b),
      if P (bitsOfFin a u) (bitsOfFin b v) = true then 1 else 0) * 2 ^ (M - (a + b)) := by
  set pad := M - (a + b)
  have hMsplit : M = a + (b + pad) := by omega
  let e1 : Fin (2 ^ M) ≃ Fin (2 ^ a) × Fin (2 ^ (b + pad)) :=
    (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) hMsplit)).trans (splitFinEquiv a (b + pad))
  let e : Fin (2 ^ M) ≃ Fin (2 ^ a) × (Fin (2 ^ b) × Fin (2 ^ pad)) :=
    e1.trans (Equiv.prodCongr (Equiv.refl _) (splitFinEquiv b pad))
  have hbits : ∀ (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) (r : Fin (2 ^ pad)),
      bitsOfFin M (e.symm (u, (v, r))) = bitsOfFin a u ++ bitsOfFin b v ++ bitsOfFin pad r := by
    intro u v r
    change bitsOfFin M (e1.symm (u, (splitFinEquiv b pad).symm (v, r))) = _
    dsimp only [e1]
    rw [Equiv.symm_trans_apply, bitsOfFin_equiv_cast_symm hMsplit,
      bitsOfFin_splitFinEquiv_symm a (b + pad) u ((splitFinEquiv b pad).symm (v, r)),
      bitsOfFin_splitFinEquiv_symm b pad v r, List.append_assoc]
  set Q : Fin (2 ^ M) → Prop := fun w =>
    let ws := bitsOfFin M w
    P (ws.take a) ((ws.drop a).take b) = true
  have hcard_e : (Finset.univ.filter Q).card =
      (Finset.univ.filter fun t : Fin (2 ^ a) × (Fin (2 ^ b) × Fin (2 ^ pad)) =>
        Q (e.symm t)).card := by
    refine Finset.card_bij (fun w _ => e w) (fun w hw => ?_) (fun _ _ _ _ h => e.injective h)
      (fun t ht => ⟨e.symm t, ?_, e.apply_symm_apply t⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hw ⊢
      exact hw
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ht
  rw [hcard_e, Finset.card_filter, Fintype.sum_prod_type]
  have hQ : ∀ (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) (r : Fin (2 ^ pad)),
      Q (e.symm (u, (v, r))) ↔ P (bitsOfFin a u) (bitsOfFin b v) = true := by
    intro u v r
    dsimp only [Q]
    rw [hbits u v r]
    have htake : (bitsOfFin a u ++ bitsOfFin b v ++ bitsOfFin pad r).take a = bitsOfFin a u := by
      rw [List.append_assoc, List.take_left' (by simp)]
    have hdrop : ((bitsOfFin a u ++ bitsOfFin b v ++ bitsOfFin pad r).drop a).take b =
        bitsOfFin b v := by
      rw [List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp)]
    rw [htake, hdrop]
  trans (∑ u : Fin (2 ^ a), ∑ v : Fin (2 ^ b), ∑ _r : Fin (2 ^ pad),
      if P (bitsOfFin a u) (bitsOfFin b v) = true then 1 else 0)
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun r _ => ?_
    simp [hQ u v r]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← Finset.mul_sum, Nat.mul_comm]

/-- Index of the first `false` bit in a word (or `w.length` if all bits are `true`). -/
def firstFalseIdx : Word → Nat
  | [] => 0
  | false :: _ => 0
  | true :: ws => 1 + firstFalseIdx ws

/-- `firstFalseIdx` on `1^k 0 rest` returns `k`. -/
@[simp] theorem firstFalseIdx_unary (k : Nat) (rest : Word) :
    firstFalseIdx (List.replicate k true ++ false :: rest) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, firstFalseIdx, ih]
      omega

/-- Self-delimiting binary pairing `pairWord u v = 1^{|u|} ++ [false] ++ u ++ v`. -/
def pairWord (u v : Word) : Word :=
  List.replicate u.length true ++ [false] ++ u ++ v

/-- Exact length of `pairWord u v`. -/
@[simp] theorem pairWord_length (u v : Word) :
    (pairWord u v).length = 2 * u.length + 1 + v.length := by
  simp only [pairWord, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

/-- `firstFalseIdx` on `pairWord u v` equals `u.length`. -/
@[simp] theorem firstFalseIdx_pairWord (u v : Word) :
    firstFalseIdx (pairWord u v) = u.length := by
  unfold pairWord
  have h : List.replicate u.length true ++ [false] ++ u ++ v =
      List.replicate u.length true ++ false :: (u ++ v) := by
    simp [List.append_assoc]
  rw [h, firstFalseIdx_unary]

/-- Inverse of `pairWord`, recovering `(u, v)` from its unary length prefix. -/
def unpairWord (w : Word) : Word × Word :=
  let k := firstFalseIdx w
  ((w.drop (k + 1)).take k, w.drop (2 * k + 1))

/-- `unpairWord` is an exact left inverse to `pairWord`. -/
@[simp] theorem unpairWord_pairWord (u v : Word) :
    unpairWord (pairWord u v) = (u, v) := by
  unfold unpairWord
  rw [firstFalseIdx_pairWord]
  have h1 : (pairWord u v).drop (u.length + 1) = u ++ v := by
    unfold pairWord
    have ha : List.replicate u.length true ++ [false] ++ u ++ v =
        (List.replicate u.length true ++ [false]) ++ (u ++ v) := by
      simp [List.append_assoc]
    rw [ha, List.drop_left' (by simp)]
  have h2 : (pairWord u v).drop (2 * u.length + 1) = v := by
    unfold pairWord
    have ha : List.replicate u.length true ++ [false] ++ u ++ v =
        (List.replicate u.length true ++ [false] ++ u) ++ v := by
      simp [List.append_assoc]
    rw [ha, List.drop_left' (by simp; omega)]
  dsimp only
  rw [h1, h2, List.take_left]

/-- `pairWord` is injective in both arguments. -/
theorem pairWord_inj {u₁ v₁ u₂ v₂ : Word}
    (h : pairWord u₁ v₁ = pairWord u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have := congrArg unpairWord h
  simpa using this

/-- Exact bit lookup inside `pairWord u v`. -/
theorem getD_pairWord (u v : Word) (k : Nat) :
    (pairWord u v).getD k false =
      if k < u.length then true
      else if k = u.length then false
      else if k < 2 * u.length + 1 then u.getD (k - (u.length + 1)) false
      else v.getD (k - (2 * u.length + 1)) false := by
  unfold pairWord
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : k < u.length
  · simp only [h1, ↓reduceIte]
    have ha : List.replicate u.length true ++ [false] ++ u ++ v =
        List.replicate u.length true ++ ([false] ++ u ++ v) := by simp [List.append_assoc]
    rw [ha, List.getElem?_append_left (by simp [h1])]
    simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k = u.length
    · subst h2
      simp only [↓reduceIte]
      have ha : List.replicate u.length true ++ [false] ++ u ++ v =
          List.replicate u.length true ++ false :: (u ++ v) := by simp [List.append_assoc]
      rw [ha, List.getElem?_append_right (by simp)]
      simp
    · simp only [h2, ↓reduceIte]
      by_cases h3 : k < 2 * u.length + 1
      · simp only [h3, ↓reduceIte]
        have ha : List.replicate u.length true ++ [false] ++ u ++ v =
            (List.replicate u.length true ++ [false]) ++ (u ++ v) := by simp [List.append_assoc]
        rw [ha, List.getElem?_append_right (by simp; omega)]
        have hidx : k - (List.replicate u.length true ++ [false]).length < u.length := by
          simp; omega
        rw [List.getElem?_append_left hidx]
        rw [show (List.replicate u.length true ++ [false]).length = u.length + 1 by simp]
      · simp only [h3, ↓reduceIte]
        have ha : List.replicate u.length true ++ [false] ++ u ++ v =
            (List.replicate u.length true ++ [false] ++ u) ++ v := by simp [List.append_assoc]
        rw [ha, List.getElem?_append_right (by simp; omega)]
        rw [show (List.replicate u.length true ++ [false] ++ u).length = 2 * u.length + 1 by
          simp; omega]

/-- Concrete finite-state DFA transition table runner on binary words. -/
def runDFATable (stepF stepT : List Nat) (accept : List Bool) (state : Nat) : Word → Bool
  | [] => accept.getD state false
  | b :: bs =>
      let next := if b then stepT.getD state 0 else stepF.getD state 0
      runDFATable stepF stepT accept next bs

/-! ## Section 2: Concrete Clocked `WordProg`, `OracleWordProg`, and `SpaceProg` -/

/-- Concrete syntactic natural-number index and length expressions over `(x, w, env)`. -/
inductive NatExpr where
  -- Constant natural number.
  | const (c : Nat)
  -- Length `x.length` of the input word.
  | inLen
  -- Length `w.length` of the witness/auxiliary word.
  | witLen
  -- Environment variable `env.getD idx 0`.
  | var (idx : Nat)
  -- Addition `a + b`.
  | add (a b : NatExpr)
  -- Truncating subtraction `a - b`.
  | sub (a b : NatExpr)
  -- Multiplication `a * b`.
  | mul (a b : NatExpr)
  -- Integer division `a / b`.
  | div (a b : NatExpr)
  -- Remainder `a % b`.
  | mod (a b : NatExpr)
  -- Evaluate polynomial `p` at `e`.
  | poly (p : PolyBound) (e : NatExpr)
  -- Floor base-`2` logarithm `Nat.log 2 e`.
  | log2 (e : NatExpr)
  -- Power of two `2 ^ Nat.log 2 e` (always `≤ max 1 e`).
  | pow2Log (e : NatExpr)
  -- First `false` offset in `x.drop off`.
  | firstFalseIn (off : NatExpr)
  -- First `false` offset in `w.drop off`.
  | firstFalseWit (off : NatExpr)
  deriving DecidableEq, Repr

/-- Executable evaluation of a `NatExpr` on `(x, w, env)`. -/
def NatExpr.eval : NatExpr → Word → Word → List Nat → Nat
  | .const c, _, _, _ => c
  | .inLen, x, _, _ => x.length
  | .witLen, _, w, _ => w.length
  | .var i, _, _, env => env.getD i 0
  | .add a b, x, w, env => a.eval x w env + b.eval x w env
  | .sub a b, x, w, env => a.eval x w env - b.eval x w env
  | .mul a b, x, w, env => a.eval x w env * b.eval x w env
  | .div a b, x, w, env => a.eval x w env / b.eval x w env
  | .mod a b, x, w, env => a.eval x w env % b.eval x w env
  | .poly p e, x, w, env => p.eval (e.eval x w env)
  | .log2 e, x, w, env => Nat.log 2 (e.eval x w env)
  | .pow2Log e, x, w, env => 2 ^ Nat.log 2 (e.eval x w env)
  | .firstFalseIn off, x, w, env => firstFalseIdx (x.drop (off.eval x w env))
  | .firstFalseWit off, x, w, env => firstFalseIdx (w.drop (off.eval x w env))

/-- Concrete countable clocked deterministic polynomial-time word program AST.
Evaluates on `(x : Word, w : Word, env : List Nat) → Bool` with intrinsic step cost `steps`
and structural polynomial upper bound `timeBound`. -/
inductive WordProg where
  -- Constant Boolean output.
  | const (b : Bool)
  -- Read bit `i` of input word `x` (default `false`).
  | inBit (i : NatExpr)
  -- Read bit `i` of witness/auxiliary word `w` (default `false`).
  | witBit (i : NatExpr)
  -- Numeric comparison `a ≤ b`.
  | le (a b : NatExpr)
  -- Numeric equality `a = b`.
  | eq (a b : NatExpr)
  -- Boolean negation.
  | neg (p : WordProg)
  -- Boolean conjunction.
  | conj (p q : WordProg)
  -- Boolean disjunction.
  | disj (p q : WordProg)
  -- Boolean exclusive-OR.
  | xor (p q : WordProg)
  -- Conditional branch `if c then t else e`.
  | ite (c t e : WordProg)
  -- Bind a local natural-number variable at `env[0]`.
  | letNat (v : NatExpr) (body : WordProg)
  -- Reset environment to `[]` before running `body`.
  | withEnv0 (body : WordProg)
  -- Reset environment to `[v.eval x w env]` before running `body`.
  | withEnv1 (v : NatExpr) (body : WordProg)
  -- Restrict input `x` and witness `w` to contiguous slices before running `body`.
  | subSlice (xOff xLen wOff wLen : NatExpr) (body : WordProg)
  -- Swap input and witness words before running `body`.
  | swapWords (body : WordProg)
  -- Duplicate input `x` into the witness tape (`(x, x)`) before running `body`.
  | copyInToWit (body : WordProg)
  -- Pack `(x, w)` into `pairWord x w` as input (with empty witness) before running `body`.
  | packPair (body : WordProg)
  -- Replace input `x` by unary `1^{|x|}` before running `body`.
  | withUnaryLen (body : WordProg)
  -- Construct a polynomial-length bitstring `w'` (length `min (lenBound.eval (|x|+|w|)) lenExpr`)
  -- whose `k`-th bit is `bitProg.eval x w (k :: env)` and pass it as the witness tape to `body`.
  | buildWit (lenBound : PolyBound) (lenExpr : NatExpr) (bitProg body : WordProg)
  -- Sequentially append `min (stepsBound.eval (|x|+|w|)) stepsExpr` adaptive bits to an
  -- accumulator `acc` (each computed by `stepBit` on `(x, pairWord w acc, env)`) and then evaluate
  -- `body` on `(x, pairWord w acc, env)`.
  | iterWit (stepsBound : PolyBound) (stepsExpr : NatExpr) (stepBit body : WordProg)
  -- Count how many `i < bound.eval (x.length + w.length)` satisfy `body` (with `i :: env`)
  -- and test whether the count is at least `thresh.eval x w env`.
  | countGe (bound : PolyBound) (thresh : NatExpr) (body : WordProg)
  -- Parity (XOR) over `i < bound.eval (x.length + w.length)` of `body` (with `i :: env`).
  | parityRange (bound : PolyBound) (body : WordProg)
  -- Run a concrete finite-state DFA transition table on `x`.
  | dfaInput (init : Nat) (stepF stepT : List Nat) (accept : List Bool)
  deriving DecidableEq, Repr

/-- Helper executing `k` sequential accumulator-appending steps for `WordProg.iterWit`. -/
def runIterWit (stepFn : Word → Bool) : Nat → Word → Word
  | 0, acc => acc
  | k + 1, acc => runIterWit stepFn k (acc ++ [stepFn acc])

/-- Helper counting total steps across `k` iterations of `WordProg.iterWit`. -/
def stepsIterWit (stepFn : Word → Bool) (stepCost : Word → Nat) : Nat → Word → Nat
  | 0, _ => 0
  | k + 1, acc => stepCost acc + stepsIterWit stepFn stepCost k (acc ++ [stepFn acc])

private theorem runIterWit_length (stepFn : Word → Bool) :
    ∀ k acc, (runIterWit stepFn k acc).length = acc.length + k
  | 0, acc => by simp [runIterWit]
  | k + 1, acc => by
      simp only [runIterWit]
      rw [runIterWit_length stepFn k]
      simp; omega

private theorem stepsIterWit_le (stepFn : Word → Bool) (stepCost : Word → Nat) (B : Nat) :
    ∀ k acc,
      (∀ acc', acc'.length ≤ acc.length + k → stepCost acc' ≤ B) →
      stepsIterWit stepFn stepCost k acc ≤ k * B
  | 0, _, _ => by simp [stepsIterWit]
  | k + 1, acc, hB => by
      simp only [stepsIterWit]
      have h1 : stepCost acc ≤ B := hB acc (by omega)
      have h2 : stepsIterWit stepFn stepCost k (acc ++ [stepFn acc]) ≤ k * B :=
        stepsIterWit_le stepFn stepCost B k (acc ++ [stepFn acc])
          (fun acc' hlen => hB acc' (by simp at hlen; omega))
      rw [Nat.succ_mul]
      omega

/-- Executable Boolean semantics of `WordProg` on `(x, w, env)`. -/
def WordProg.eval : WordProg → Word → Word → List Nat → Bool
  | .const b, _, _, _ => b
  | .inBit i, x, w, env => x.getD (i.eval x w env) false
  | .witBit i, x, w, env => w.getD (i.eval x w env) false
  | .le a b, x, w, env => decide (a.eval x w env ≤ b.eval x w env)
  | .eq a b, x, w, env => decide (a.eval x w env = b.eval x w env)
  | .neg p, x, w, env => !p.eval x w env
  | .conj p q, x, w, env => p.eval x w env && q.eval x w env
  | .disj p q, x, w, env => p.eval x w env || q.eval x w env
  | .xor p q, x, w, env => Bool.xor (p.eval x w env) (q.eval x w env)
  | .ite c t e, x, w, env => if c.eval x w env then t.eval x w env else e.eval x w env
  | .letNat v body, x, w, env => body.eval x w (v.eval x w env :: env)
  | .withEnv0 body, x, w, _ => body.eval x w []
  | .withEnv1 v body, x, w, env => body.eval x w [v.eval x w env]
  | .subSlice xOff xLen wOff wLen body, x, w, env =>
      let x' := (x.drop (xOff.eval x w env)).take (xLen.eval x w env)
      let w' := (w.drop (wOff.eval x w env)).take (wLen.eval x w env)
      body.eval x' w' env
  | .swapWords body, x, w, env => body.eval w x env
  | .copyInToWit body, x, _, env => body.eval x x env
  | .packPair body, x, w, env => body.eval (pairWord x w) [] env
  | .withUnaryLen body, x, w, env => body.eval (List.replicate x.length true) w env
  | .buildWit lenBound lenExpr bitProg body, x, w, env =>
      let L := min (lenBound.eval (x.length + w.length)) (lenExpr.eval x w env)
      let w' := List.ofFn fun k : Fin L => bitProg.eval x w (k.val :: env)
      body.eval x w' env
  | .iterWit stepsBound stepsExpr stepBit body, x, w, env =>
      let K := min (stepsBound.eval (x.length + w.length)) (stepsExpr.eval x w env)
      let acc := runIterWit (fun a => stepBit.eval x (pairWord w a) env) K []
      body.eval x (pairWord w acc) env
  | .countGe bound thresh body, x, w, env =>
      let N := bound.eval (x.length + w.length)
      let cnt := ((List.range N).filter fun i => body.eval x w (i :: env)).length
      decide (thresh.eval x w env ≤ cnt)
  | .parityRange bound body, x, w, env =>
      let N := bound.eval (x.length + w.length)
      let cnt := ((List.range N).filter fun i => body.eval x w (i :: env)).length
      decide (cnt % 2 = 1)
  | .dfaInput init stepF stepT accept, x, _, _ => runDFATable stepF stepT accept init x

/-- Top-level evaluation of `WordProg` with empty environment. -/
def WordProg.eval0 (p : WordProg) (x w : Word) : Bool :=
  p.eval x w []

/-- Intrinsic operational step count of a `WordProg` execution on `(x, w, env)`. -/
def WordProg.steps : WordProg → Word → Word → List Nat → Nat
  | .const _, _, _, _ => 1
  | .inBit _, _, _, _ => 1
  | .witBit _, _, _, _ => 1
  | .le _ _, _, _, _ => 1
  | .eq _ _, _, _, _ => 1
  | .neg p, x, w, env => 1 + p.steps x w env
  | .conj p q, x, w, env => 1 + p.steps x w env + q.steps x w env
  | .disj p q, x, w, env => 1 + p.steps x w env + q.steps x w env
  | .xor p q, x, w, env => 1 + p.steps x w env + q.steps x w env
  | .ite c t e, x, w, env =>
      1 + c.steps x w env + (if c.eval x w env then t.steps x w env else e.steps x w env)
  | .letNat v body, x, w, env => 1 + body.steps x w (v.eval x w env :: env)
  | .withEnv0 body, x, w, _ => 1 + body.steps x w []
  | .withEnv1 v body, x, w, env => 1 + body.steps x w [v.eval x w env]
  | .subSlice xOff xLen wOff wLen body, x, w, env =>
      let x' := (x.drop (xOff.eval x w env)).take (xLen.eval x w env)
      let w' := (w.drop (wOff.eval x w env)).take (wLen.eval x w env)
      1 + body.steps x' w' env
  | .swapWords body, x, w, env => 1 + body.steps w x env
  | .copyInToWit body, x, _, env => 1 + body.steps x x env
  | .packPair body, x, w, env => 1 + (pairWord x w).length + body.steps (pairWord x w) [] env
  | .withUnaryLen body, x, w, env => 1 + x.length + body.steps (List.replicate x.length true) w env
  | .buildWit lenBound lenExpr bitProg body, x, w, env =>
      let L := min (lenBound.eval (x.length + w.length)) (lenExpr.eval x w env)
      let w' := List.ofFn fun k : Fin L => bitProg.eval x w (k.val :: env)
      1 + ((List.range L).map fun k => bitProg.steps x w (k :: env)).sum + body.steps x w' env
  | .iterWit stepsBound stepsExpr stepBit body, x, w, env =>
      let K := min (stepsBound.eval (x.length + w.length)) (stepsExpr.eval x w env)
      let acc := runIterWit (fun a => stepBit.eval x (pairWord w a) env) K []
      1 + stepsIterWit (fun a => stepBit.eval x (pairWord w a) env)
        (fun a => stepBit.steps x (pairWord w a) env) K [] + body.steps x (pairWord w acc) env
  | .countGe bound _ body, x, w, env =>
      let N := bound.eval (x.length + w.length)
      1 + ((List.range N).map fun i => body.steps x w (i :: env)).sum
  | .parityRange bound body, x, w, env =>
      let N := bound.eval (x.length + w.length)
      1 + ((List.range N).map fun i => body.steps x w (i :: env)).sum
  | .dfaInput _ _ _ _, x, _, _ => 1 + x.length

/-- Structural polynomial time bound computed directly from a `WordProg` AST. -/
def WordProg.timeBound : WordProg → PolyBound
  | .const _ => PolyBound.const 1
  | .inBit _ => PolyBound.const 1
  | .witBit _ => PolyBound.const 1
  | .le _ _ => PolyBound.const 1
  | .eq _ _ => PolyBound.const 1
  | .neg p => (PolyBound.const 1).add p.timeBound
  | .conj p q => (PolyBound.const 1).add (p.timeBound.add q.timeBound)
  | .disj p q => (PolyBound.const 1).add (p.timeBound.add q.timeBound)
  | .xor p q => (PolyBound.const 1).add (p.timeBound.add q.timeBound)
  | .ite c t e => (PolyBound.const 1).add (c.timeBound.add (t.timeBound.add e.timeBound))
  | .letNat _ body => (PolyBound.const 1).add body.timeBound
  | .withEnv0 body => (PolyBound.const 1).add body.timeBound
  | .withEnv1 _ body => (PolyBound.const 1).add body.timeBound
  | .subSlice _ _ _ _ body => (PolyBound.const 1).add body.timeBound
  | .swapWords body => (PolyBound.const 1).add body.timeBound
  | .copyInToWit body => (PolyBound.const 1).add (body.timeBound.comp ⟨2, 1⟩)
  | .packPair body =>
      (PolyBound.const 1).add ((⟨2, 1⟩ : PolyBound).add (body.timeBound.comp ⟨2, 1⟩))
  | .withUnaryLen body =>
      (PolyBound.const 1).add (PolyBound.idPlusOne.add body.timeBound)
  | .buildWit lenBound _ bitProg body =>
      (PolyBound.const 1).add ((lenBound.mul bitProg.timeBound).add
        (body.timeBound.comp (PolyBound.idPlusOne.add lenBound)))
  | .iterWit stepsBound _ stepBit body =>
      let sizeB := (PolyBound.mk 2 1).add stepsBound
      (PolyBound.const 1).add ((stepsBound.mul (stepBit.timeBound.comp sizeB)).add
        (body.timeBound.comp sizeB))
  | .countGe bound _ body => (PolyBound.const 1).add (bound.mul body.timeBound)
  | .parityRange bound body => (PolyBound.const 1).add (bound.mul body.timeBound)
  | .dfaInput _ _ _ _ => PolyBound.idPlusOne

private theorem list_sum_map_le_const {α : Type*} (l : List α) (f : α → Nat) (B : Nat)
    (hf : ∀ a ∈ l, f a ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hf a List.mem_cons_self
      have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
      rw [Nat.succ_mul]
      omega

/-- Every `WordProg` executes in at most `p.timeBound.eval (x.length + w.length)` steps. -/
theorem WordProg.steps_le_timeBound (p : WordProg) :
    ∀ (x w : Word) (env : List Nat), p.steps x w env ≤ p.timeBound.eval (x.length + w.length) := by
  induction p with
  | const _ | inBit _ | witBit _ | le _ _ | eq _ _ =>
      intro _ _ _; simp [WordProg.steps, WordProg.timeBound]
  | neg p ih =>
      intro x w env
      have h1 := ih x w env
      have h2 := PolyBound.eval_add_ge (PolyBound.const 1) p.timeBound (x.length + w.length)
      simp only [WordProg.steps, WordProg.timeBound, PolyBound.eval_const] at h2 ⊢
      omega
  | conj p q ihp ihq | disj p q ihp ihq | xor p q ihp ihq =>
      intro x w env
      have hp := ihp x w env
      have hq := ihq x w env
      have hadd := PolyBound.eval_add_ge p.timeBound q.timeBound (x.length + w.length)
      have h1 := PolyBound.eval_add_ge (PolyBound.const 1) (p.timeBound.add q.timeBound)
        (x.length + w.length)
      simp only [WordProg.steps, WordProg.timeBound, PolyBound.eval_const] at h1 ⊢
      omega
  | ite c t e ihc iht ihe =>
      intro x w env
      have hc := ihc x w env
      have ht := iht x w env
      have he := ihe x w env
      have hte := PolyBound.eval_add_ge t.timeBound e.timeBound (x.length + w.length)
      have hcte := PolyBound.eval_add_ge c.timeBound (t.timeBound.add e.timeBound)
        (x.length + w.length)
      have h1 := PolyBound.eval_add_ge (PolyBound.const 1)
        (c.timeBound.add (t.timeBound.add e.timeBound)) (x.length + w.length)
      simp only [WordProg.steps, WordProg.timeBound, PolyBound.eval_const] at h1 ⊢
      split_ifs <;> omega
  | letNat v body ih =>
      intro x w env
      have hb := ih x w (v.eval x w env :: env)
      have h1 := PolyBound.eval_add_ge (PolyBound.const 1) body.timeBound (x.length + w.length)
      simp only [WordProg.steps, WordProg.timeBound, PolyBound.eval_const] at h1 ⊢
      omega
  | withEnv0 body ih =>
      intro x w _
      have hb := ih x w []
      have h1 := PolyBound.eval_add_ge (PolyBound.const 1) body.timeBound (x.length + w.length)
      simp only [WordProg.steps, WordProg.timeBound, PolyBound.eval_const] at h1 ⊢
      omega
  | withEnv1 v body ih =>
      intro x w env
      have hb := ih x w [v.eval x w env]
      have h1 := PolyBound.eval_add_ge (PolyBound.const 1) body.timeBound (x.length + w.length)
      simp only [WordProg.steps, WordProg.timeBound, PolyBound.eval_const] at h1 ⊢
      omega
  | subSlice xOff xLen wOff wLen body ih =>
      intro x w env
      set x' := (x.drop (xOff.eval x w env)).take (xLen.eval x w env)
      set w' := (w.drop (wOff.eval x w env)).take (wLen.eval x w env)
      have hlen : x'.length + w'.length ≤ x.length + w.length := by
        have hx : x'.length ≤ x.length := by
          simp only [x', List.length_take, List.length_drop]; omega
        have hw : w'.length ≤ w.length := by
          simp only [w', List.length_take, List.length_drop]; omega
        omega
      have hb := le_trans (ih x' w' env) (body.timeBound.eval_mono hlen)
      have h1 := PolyBound.eval_add_ge (PolyBound.const 1) body.timeBound (x.length + w.length)
      simp only [PolyBound.eval_const] at h1
      change 1 + body.steps x' w' env ≤ ((PolyBound.const 1).add body.timeBound).eval _
      omega
  | swapWords body ih =>
      intro x w env
      have hb := ih w x env
      rw [Nat.add_comm w.length x.length] at hb
      have h1 := PolyBound.eval_add_ge (PolyBound.const 1) body.timeBound (x.length + w.length)
      simp only [WordProg.steps, WordProg.timeBound, PolyBound.eval_const] at h1 ⊢
      omega
  | copyInToWit body ih =>
      intro x w env
      have hlen : x.length + x.length ≤ (PolyBound.mk 2 1).eval (x.length + w.length) := by
        simp only [PolyBound.eval, pow_one]; omega
      have hb := le_trans (ih x x env)
        (le_trans (body.timeBound.eval_mono hlen)
          (body.timeBound.eval_comp_ge ⟨2, 1⟩ (x.length + w.length)))
      have h1 := PolyBound.eval_add_ge (PolyBound.const 1)
        (body.timeBound.comp ⟨2, 1⟩) (x.length + w.length)
      simp only [WordProg.steps, WordProg.timeBound, PolyBound.eval_const] at h1 ⊢
      omega
  | packPair body ih =>
      intro x w env
      have hlen : (pairWord x w).length + ([] : Word).length ≤
          (PolyBound.mk 2 1).eval (x.length + w.length) := by
        simp only [pairWord_length, List.length_nil, PolyBound.eval, pow_one]; omega
      have hb := le_trans (ih (pairWord x w) [] env)
        (le_trans (body.timeBound.eval_mono hlen)
          (body.timeBound.eval_comp_ge ⟨2, 1⟩ (x.length + w.length)))
      have h2 := PolyBound.eval_add_ge (⟨2, 1⟩ : PolyBound)
        (body.timeBound.comp ⟨2, 1⟩) (x.length + w.length)
      have h1 := PolyBound.eval_add_ge (PolyBound.const 1)
        ((⟨2, 1⟩ : PolyBound).add (body.timeBound.comp ⟨2, 1⟩)) (x.length + w.length)
      simp only [WordProg.steps, WordProg.timeBound, PolyBound.eval_const] at h1 ⊢
      simp only [List.length_nil, Nat.add_zero] at hlen
      omega
  | withUnaryLen body ih =>
      intro x w env
      have hb := ih (List.replicate x.length true) w env
      rw [List.length_replicate] at hb
      have hx : x.length ≤ PolyBound.idPlusOne.eval (x.length + w.length) := by
        simp only [PolyBound.eval_idPlusOne]; omega
      have h2 := PolyBound.eval_add_ge PolyBound.idPlusOne body.timeBound (x.length + w.length)
      have h1 := PolyBound.eval_add_ge (PolyBound.const 1)
        (PolyBound.idPlusOne.add body.timeBound) (x.length + w.length)
      simp only [WordProg.steps, WordProg.timeBound, PolyBound.eval_const] at h1 ⊢
      omega
  | buildWit lenBound lenExpr bitProg body ihBit ihBody =>
      intro x w env
      set L := min (lenBound.eval (x.length + w.length)) (lenExpr.eval x w env)
      set w' := List.ofFn fun k : Fin L => bitProg.eval x w (k.val :: env)
      have hL : L ≤ lenBound.eval (x.length + w.length) := Nat.min_le_left _ _
      have hsum := list_sum_map_le_const (List.range L)
        (fun k => bitProg.steps x w (k :: env)) (bitProg.timeBound.eval (x.length + w.length))
        (fun k _ => ihBit x w (k :: env))
      rw [List.length_range] at hsum
      have hsum2 : L * bitProg.timeBound.eval (x.length + w.length) ≤
          (lenBound.mul bitProg.timeBound).eval (x.length + w.length) := by
        rw [PolyBound.eval_mul_eq]
        exact Nat.mul_le_mul_right _ hL
      have hw' : x.length + w'.length ≤
          (PolyBound.idPlusOne.add lenBound).eval (x.length + w.length) := by
        have hlenw : w'.length = L := by simp [w']
        have hadd := PolyBound.eval_add_ge PolyBound.idPlusOne lenBound (x.length + w.length)
        simp only [PolyBound.eval_idPlusOne] at hadd
        omega
      have hb := le_trans (ihBody x w' env)
        (le_trans (body.timeBound.eval_mono hw')
          (body.timeBound.eval_comp_ge (PolyBound.idPlusOne.add lenBound) (x.length + w.length)))
      have h2 := PolyBound.eval_add_ge (lenBound.mul bitProg.timeBound)
        (body.timeBound.comp (PolyBound.idPlusOne.add lenBound)) (x.length + w.length)
      have h1 := PolyBound.eval_add_ge (PolyBound.const 1)
        ((lenBound.mul bitProg.timeBound).add
          (body.timeBound.comp (PolyBound.idPlusOne.add lenBound))) (x.length + w.length)
      simp only [PolyBound.eval_const] at h1
      change 1 + ((List.range L).map fun k => bitProg.steps x w (k :: env)).sum +
        body.steps x w' env ≤
        ((PolyBound.const 1).add ((lenBound.mul bitProg.timeBound).add
          (body.timeBound.comp (PolyBound.idPlusOne.add lenBound)))).eval (x.length + w.length)
      omega
  | iterWit stepsBound stepsExpr stepBit body ihStep ihBody =>
      intro x w env
      set n := x.length + w.length
      set K := min (stepsBound.eval n) (stepsExpr.eval x w env)
      set sizeB : PolyBound := (PolyBound.mk 2 1).add stepsBound
      have hK : K ≤ stepsBound.eval n := Nat.min_le_left _ _
      have hpairBound : ∀ a : Word, a.length ≤ K →
          x.length + (pairWord w a).length ≤ sizeB.eval n := by
        intro a ha
        have hadd := PolyBound.eval_add_ge (PolyBound.mk 2 1) stepsBound n
        have h21 : (PolyBound.mk 2 1).eval n = 2 * (n + 1) := by simp [PolyBound.eval]
        simp only [pairWord_length]
        change x.length + (2 * w.length + 1 + a.length) ≤ ((PolyBound.mk 2 1).add stepsBound).eval n
        omega
      have hiter : stepsIterWit (fun a => stepBit.eval x (pairWord w a) env)
          (fun a => stepBit.steps x (pairWord w a) env) K [] ≤
          K * (stepBit.timeBound.comp sizeB).eval n := by
        refine stepsIterWit_le _ _ _ K [] fun a ha => ?_
        simp only [List.length_nil, Nat.zero_add] at ha
        exact le_trans (ihStep x (pairWord w a) env)
          (le_trans (stepBit.timeBound.eval_mono (hpairBound a ha))
            (stepBit.timeBound.eval_comp_ge sizeB n))
      have hiter2 : K * (stepBit.timeBound.comp sizeB).eval n ≤
          (stepsBound.mul (stepBit.timeBound.comp sizeB)).eval n := by
        rw [PolyBound.eval_mul_eq]
        exact Nat.mul_le_mul_right _ hK
      set acc := runIterWit (fun a => stepBit.eval x (pairWord w a) env) K []
      have haccLen : acc.length ≤ K := by
        simp [acc, runIterWit_length]
      have hb := le_trans (ihBody x (pairWord w acc) env)
        (le_trans (body.timeBound.eval_mono (hpairBound acc haccLen))
          (body.timeBound.eval_comp_ge sizeB n))
      have h2 := PolyBound.eval_add_ge (stepsBound.mul (stepBit.timeBound.comp sizeB))
        (body.timeBound.comp sizeB) n
      have h1 := PolyBound.eval_add_ge (PolyBound.const 1)
        ((stepsBound.mul (stepBit.timeBound.comp sizeB)).add (body.timeBound.comp sizeB)) n
      simp only [PolyBound.eval_const] at h1
      change 1 + stepsIterWit (fun a => stepBit.eval x (pairWord w a) env)
          (fun a => stepBit.steps x (pairWord w a) env) K [] +
          body.steps x (pairWord w acc) env ≤
        ((PolyBound.const 1).add ((stepsBound.mul (stepBit.timeBound.comp sizeB)).add
          (body.timeBound.comp sizeB))).eval n
      omega
  | countGe bound thresh body ih =>
      intro x w env
      have hsum := list_sum_map_le_const (List.range (bound.eval (x.length + w.length)))
        (fun i => body.steps x w (i :: env)) (body.timeBound.eval (x.length + w.length))
        (fun i _ => ih x w (i :: env))
      rw [List.length_range, ← PolyBound.eval_mul_eq] at hsum
      have h1 := PolyBound.eval_add_ge (PolyBound.const 1) (bound.mul body.timeBound)
        (x.length + w.length)
      simp only [WordProg.steps, WordProg.timeBound, PolyBound.eval_const] at h1 ⊢
      omega
  | parityRange bound body ih =>
      intro x w env
      have hsum := list_sum_map_le_const (List.range (bound.eval (x.length + w.length)))
        (fun i => body.steps x w (i :: env)) (body.timeBound.eval (x.length + w.length))
        (fun i _ => ih x w (i :: env))
      rw [List.length_range, ← PolyBound.eval_mul_eq] at hsum
      have h1 := PolyBound.eval_add_ge (PolyBound.const 1) (bound.mul body.timeBound)
        (x.length + w.length)
      simp only [WordProg.steps, WordProg.timeBound, PolyBound.eval_const] at h1 ⊢
      omega
  | dfaInput _ _ _ _ =>
      intro x w _
      simp only [WordProg.steps, WordProg.timeBound, PolyBound.eval_idPlusOne]
      omega

/-! ### Reusable `WordProg` Combinators and Transducers -/

/-- Shift every free `NatExpr.var` index up by `d`. -/
def NatExpr.shift (d : Nat) : NatExpr → NatExpr
  | .const c => .const c
  | .inLen => .inLen
  | .witLen => .witLen
  | .var i => .var (i + d)
  | .add a b => .add (a.shift d) (b.shift d)
  | .sub a b => .sub (a.shift d) (b.shift d)
  | .mul a b => .mul (a.shift d) (b.shift d)
  | .div a b => .div (a.shift d) (b.shift d)
  | .mod a b => .mod (a.shift d) (b.shift d)
  | .poly p e => .poly p (e.shift d)
  | .log2 e => .log2 (e.shift d)
  | .pow2Log e => .pow2Log (e.shift d)
  | .firstFalseIn off => .firstFalseIn (off.shift d)
  | .firstFalseWit off => .firstFalseWit (off.shift d)

/-- Shifting `NatExpr` by `1` commutes with prepending a value to `env`. -/
@[simp] theorem NatExpr.eval_shift_one (e : NatExpr) (x w : Word) (v : Nat) (env : List Nat) :
    (e.shift 1).eval x w (v :: env) = e.eval x w env := by
  induction e with
  | const _ | inLen | witLen => rfl
  | var i => simp [NatExpr.shift, NatExpr.eval]
  | add _ _ iha ihb | sub _ _ iha ihb | mul _ _ iha ihb | div _ _ iha ihb | mod _ _ iha ihb =>
      simp [NatExpr.shift, NatExpr.eval, iha, ihb]
  | poly _ _ ih | log2 _ ih | pow2Log _ ih | firstFalseIn _ ih | firstFalseWit _ ih =>
      simp [NatExpr.shift, NatExpr.eval, ih]

/-- Bounded universal quantification over `i < bound.eval (|x| + |w|)` guarded by `i < limit`. -/
def WordProg.allRange (bound : PolyBound) (limit : NatExpr) (body : WordProg) : WordProg :=
  .countGe bound (.poly bound (.add .inLen .witLen))
    (.disj (.le (limit.shift 1) (.var 0)) body)

/-- Bounded existential quantification over `i < bound.eval (|x| + |w|)` guarded by `i < limit`. -/
def WordProg.anyRange (bound : PolyBound) (limit : NatExpr) (body : WordProg) : WordProg :=
  .countGe bound (.const 1)
    (.conj (.neg (.le (limit.shift 1) (.var 0))) body)

/-- Semantics of `WordProg.allRange`. -/
theorem WordProg.eval_allRange (bound : PolyBound) (limit : NatExpr) (body : WordProg)
    (x w : Word) (env : List Nat) :
    (WordProg.allRange bound limit body).eval x w env = true ↔
      ∀ i < bound.eval (x.length + w.length),
        i < limit.eval x w env → body.eval x w (i :: env) = true := by
  unfold WordProg.allRange
  simp only [WordProg.eval, NatExpr.eval, NatExpr.eval_shift_one, List.getD_cons_zero,
    decide_eq_true_eq]
  set N := bound.eval (x.length + w.length)
  set f : Nat → Bool := fun i =>
    decide (limit.eval x w env ≤ i) || body.eval x w (i :: env)
  have hle : ((List.range N).filter f).length ≤ N := by
    simpa [List.length_range] using List.length_filter_le f (List.range N)
  constructor
  · intro hge i hiN hilim
    have heq : ((List.range N).filter f).length = (List.range N).length := by
      rw [List.length_range]; omega
    have hall := (List.length_filter_eq_length_iff).mp heq
    have hfi := hall i (List.mem_range.mpr hiN)
    simp only [f, Bool.or_eq_true, decide_eq_true_eq] at hfi
    rcases hfi with hcontra | hok
    · omega
    · exact hok
  · intro hall
    have hall' : ∀ i ∈ List.range N, f i = true := by
      intro i hi
      have hiN : i < N := List.mem_range.mp hi
      simp only [f, Bool.or_eq_true, decide_eq_true_eq]
      by_cases hlim : i < limit.eval x w env
      · exact Or.inr (hall i hiN hlim)
      · exact Or.inl (by omega)
    have heq := (List.length_filter_eq_length_iff).mpr hall'
    rw [heq, List.length_range]

/-- Semantics of `WordProg.anyRange`. -/
theorem WordProg.eval_anyRange (bound : PolyBound) (limit : NatExpr) (body : WordProg)
    (x w : Word) (env : List Nat) :
    (WordProg.anyRange bound limit body).eval x w env = true ↔
      ∃ i < bound.eval (x.length + w.length),
        i < limit.eval x w env ∧ body.eval x w (i :: env) = true := by
  unfold WordProg.anyRange
  simp only [WordProg.eval, NatExpr.eval, NatExpr.eval_shift_one, List.getD_cons_zero,
    decide_eq_true_eq]
  set N := bound.eval (x.length + w.length)
  set f : Nat → Bool := fun i =>
    !decide (limit.eval x w env ≤ i) && body.eval x w (i :: env)
  constructor
  · intro hpos
    have hne : (List.range N).filter f ≠ [] := by
      intro hemp; simp [hemp] at hpos
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter] at hi
    refine ⟨i, List.mem_range.mp hi.1, ?_, ?_⟩
    · simp only [f, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hi
      omega
    · simp only [f, Bool.and_eq_true] at hi
      exact hi.2.2
  · rintro ⟨i, hiN, hilim, hbody⟩
    have hmem : i ∈ (List.range N).filter f := by
      rw [List.mem_filter]
      refine ⟨List.mem_range.mpr hiN, ?_⟩
      simp only [f, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨by omega, hbody⟩
    exact List.length_pos_of_mem hmem

/-- Unpack `x = pairWord u v` into `(u, v)` with identical `env`. -/
def WordProg.unpackPairInClean (p : WordProg) : WordProg :=
  .copyInToWit
    (.subSlice
      (.add (.firstFalseIn (.const 0)) (.const 1)) (.firstFalseIn (.const 0))
      (.add (.mul (.const 2) (.firstFalseIn (.const 0))) (.const 1)) .witLen
      p)

/-- `WordProg.unpackPairInClean p` on `pairWord u v` evaluates `p` on `(u, v)` with identical `env`. -/
@[simp] theorem WordProg.eval_unpackPairInClean (p : WordProg) (u v w : Word) (env : List Nat) :
    (WordProg.unpackPairInClean p).eval (pairWord u v) w env = p.eval u v env := by
  unfold WordProg.unpackPairInClean
  simp only [WordProg.eval, NatExpr.eval, List.drop_zero, firstFalseIdx_pairWord]
  have h1 : ((pairWord u v).drop (u.length + 1)).take u.length = u := by
    have h := congrArg Prod.fst (unpairWord_pairWord u v)
    simpa [unpairWord] using h
  have h2 : ((pairWord u v).drop (2 * u.length + 1)).take (pairWord u v).length = v := by
    have h := congrArg Prod.snd (unpairWord_pairWord u v)
    simp only [unpairWord, firstFalseIdx_pairWord] at h
    rw [h]
    exact List.take_of_length_le (by simp [pairWord_length])
  rw [h1, h2]

/-- `WordProg.packPair p` on `(u, v)` evaluates `p` on `(pairWord u v, [])`. -/
@[simp] theorem WordProg.eval_packPair (p : WordProg) (u v : Word) (env : List Nat) :
    (WordProg.packPair p).eval u v env = p.eval (pairWord u v) [] env := rfl

/-- Test whether witness `w` is all `false` on slice `[off, off + len)`. -/
def WordProg.witAllFalse (bound : PolyBound) (off len : NatExpr) : WordProg :=
  WordProg.allRange bound len (.neg (.witBit (.add (off.shift 1) (.var 0))))

/-- Semantics of `WordProg.witAllFalse`. -/
theorem WordProg.eval_witAllFalse (bound : PolyBound) (off len : NatExpr)
    (x w : Word) (env : List Nat)
    (hL : len.eval x w env ≤ bound.eval (x.length + w.length)) :
    (WordProg.witAllFalse bound off len).eval x w env = true ↔
      ∀ i < len.eval x w env, w.getD (off.eval x w env + i) false = false := by
  unfold WordProg.witAllFalse
  rw [WordProg.eval_allRange]
  constructor
  · intro h i hi
    have h1 := h i (lt_of_lt_of_le hi hL) hi
    simpa [WordProg.eval, NatExpr.eval] using h1
  · intro h i _ hi
    simpa [WordProg.eval, NatExpr.eval] using h i hi

/-- Lexicographic MSB-first `≥` comparison of two length-`L` slices of `w` (`w[offA..offA+L)` vs
`w[offB..offB+L)`) using `bound` as an upper bound on `L`. -/
def WordProg.witGeMSB (bound : PolyBound) (offA offB len : NatExpr) : WordProg :=
  WordProg.allRange bound len
    (.disj
      (.disj (.witBit (.add (offA.shift 1) (.var 0)))
             (.neg (.witBit (.add (offB.shift 1) (.var 0)))))
      (WordProg.anyRange bound (.var 0)
        (.conj (.witBit (.add ((offA.shift 1).shift 1) (.var 0)))
               (.neg (.witBit (.add ((offB.shift 1).shift 1) (.var 0)))))))

private theorem natOfBitsMSB_ge_iff_lex : ∀ (a b : Word), a.length = b.length →
    (natOfBitsMSB b ≤ natOfBitsMSB a ↔
      ∀ i < a.length, (a.getD i false = false ∧ b.getD i false = true) →
        ∃ j < i, a.getD j false = true ∧ b.getD j false = false)
  | [], [], _ => by simp [natOfBitsMSB, natOfBits]
  | ba :: as, bb :: bs, hlen => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hnatA : natOfBitsMSB (ba :: as) =
          (if ba then 1 else 0) * 2 ^ as.length + natOfBitsMSB as := by
        simpa [natOfBitsMSB, natOfBits] using natOfBitsMSB_append [ba] as
      have hnatB : natOfBitsMSB (bb :: bs) =
          (if bb then 1 else 0) * 2 ^ bs.length + natOfBitsMSB bs := by
        simpa [natOfBitsMSB, natOfBits] using natOfBitsMSB_append [bb] bs
      have hltA := natOfBitsMSB_lt as
      have hltB := natOfBitsMSB_lt bs
      cases ba <;> cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add] at hnatA hnatB
        rw [hnatA, hnatB, natOfBitsMSB_ge_iff_lex as bs hlen]
        constructor
        · intro h i hi ⟨ha, hb⟩
          cases i with
          | zero => simp at hb
          | succ i' =>
              obtain ⟨j, hj, hja, hjb⟩ :=
                h i' (by simpa using hi) ⟨by simpa using ha, by simpa using hb⟩
              exact ⟨j + 1, by omega, by simpa using hja, by simpa using hjb⟩
        · intro h i hi ⟨ha, hb⟩
          obtain ⟨j, hj, hja, hjb⟩ :=
            h (i + 1) (by simp; omega) ⟨by simpa using ha, by simpa using hb⟩
          cases j with
          | zero => simp at hja
          | succ j' => exact ⟨j', by omega, by simpa using hja, by simpa using hjb⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, one_mul] at hnatA hnatB
        rw [hnatA, hnatB]
        rw [hlen] at hltA
        constructor
        · intro hge; omega
        · intro hall
          obtain ⟨j, hj, _⟩ := hall 0 (by simp) ⟨by simp, by simp⟩
          omega
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, one_mul] at hnatA hnatB
        rw [hnatA, hnatB, hlen]
        constructor
        · intro _ i hi ⟨ha, _⟩
          cases i with
          | zero => simp at ha
          | succ i' => exact ⟨0, Nat.succ_pos _, by simp, by simp⟩
        · intro _; omega
      · simp only [↓reduceIte, one_mul] at hnatA hnatB
        rw [hnatA, hnatB, hlen, Nat.add_le_add_iff_left, natOfBitsMSB_ge_iff_lex as bs hlen]
        constructor
        · intro h i hi ⟨ha, hb⟩
          cases i with
          | zero => simp at ha
          | succ i' =>
              obtain ⟨j, hj, hja, hjb⟩ :=
                h i' (by simpa using hi) ⟨by simpa using ha, by simpa using hb⟩
              exact ⟨j + 1, by omega, by simpa using hja, by simpa using hjb⟩
        · intro h i hi ⟨ha, hb⟩
          obtain ⟨j, hj, hja, hjb⟩ :=
            h (i + 1) (by simp; omega) ⟨by simpa using ha, by simpa using hb⟩
          cases j with
          | zero => simp at hjb
          | succ j' => exact ⟨j', by omega, by simpa using hja, by simpa using hjb⟩

/-- Exact semantics of `WordProg.witGeMSB` when both slices lie within `w` and `L ≤ bound`. -/
theorem WordProg.eval_witGeMSB (bound : PolyBound) (offA offB len : NatExpr)
    (x w : Word) (env : List Nat)
    (hL : len.eval x w env ≤ bound.eval (x.length + w.length))
    (hA : offA.eval x w env + len.eval x w env ≤ w.length)
    (hB : offB.eval x w env + len.eval x w env ≤ w.length) :
    (WordProg.witGeMSB bound offA offB len).eval x w env = true ↔
      natOfBitsMSB ((w.drop (offB.eval x w env)).take (len.eval x w env)) ≤
      natOfBitsMSB ((w.drop (offA.eval x w env)).take (len.eval x w env)) := by
  set oA := offA.eval x w env
  set oB := offB.eval x w env
  set L := len.eval x w env
  set sA := (w.drop oA).take L
  set sB := (w.drop oB).take L
  have hlenA : sA.length = L := by
    simp only [sA, List.length_take, List.length_drop]; omega
  have hlenB : sB.length = L := by
    simp only [sB, List.length_take, List.length_drop]; omega
  have hgetA : ∀ k < L, sA.getD k false = w.getD (oA + k) false := by
    intro k hk
    simp only [sA, List.getD_eq_getElem?_getD, List.getElem?_take, hk, ↓reduceIte,
      List.getElem?_drop]
  have hgetB : ∀ k < L, sB.getD k false = w.getD (oB + k) false := by
    intro k hk
    simp only [sB, List.getD_eq_getElem?_getD, List.getElem?_take, hk, ↓reduceIte,
      List.getElem?_drop]
  rw [natOfBitsMSB_ge_iff_lex sA sB (by omega), hlenA]
  unfold WordProg.witGeMSB
  rw [WordProg.eval_allRange]
  constructor
  · intro h i hiL ⟨ha, hb⟩
    have hiN : i < bound.eval (x.length + w.length) := lt_of_lt_of_le hiL hL
    have hstep := h i hiN hiL
    simp only [WordProg.eval, Bool.or_eq_true, Bool.not_eq_true', NatExpr.eval,
      NatExpr.eval_shift_one, List.getD_cons_zero] at hstep
    rw [hgetA i hiL] at ha
    rw [hgetB i hiL] at hb
    rcases hstep with (h1 | h2) | h3
    · rw [ha] at h1; cases h1
    · rw [hb] at h2; cases h2
    · rw [WordProg.eval_anyRange] at h3
      obtain ⟨j, _, hji, hj⟩ := h3
      simp only [WordProg.eval, Bool.and_eq_true, Bool.not_eq_true', NatExpr.eval,
        NatExpr.eval_shift_one, List.getD_cons_zero] at hj
      refine ⟨j, hji, ?_, ?_⟩
      · rw [hgetA j (lt_trans hji hiL)]; exact hj.1
      · rw [hgetB j (lt_trans hji hiL)]; exact hj.2
  · intro h i _ hiL
    simp only [WordProg.eval, Bool.or_eq_true, Bool.not_eq_true', NatExpr.eval,
      NatExpr.eval_shift_one, List.getD_cons_zero]
    cases ha : w.getD (oA + i) false with
    | true => exact Or.inl (Or.inl rfl)
    | false =>
        cases hb : w.getD (oB + i) false with
        | false => exact Or.inl (Or.inr rfl)
        | true =>
            right
            rw [WordProg.eval_anyRange]
            have ha' : sA.getD i false = false := by rw [hgetA i hiL, ha]
            have hb' : sB.getD i false = true := by rw [hgetB i hiL, hb]
            obtain ⟨j, hji, hja, hjb⟩ := h i hiL ⟨ha', hb'⟩
            have hjL : j < L := lt_trans hji hiL
            refine ⟨j, lt_of_lt_of_le hjL hL, hji, ?_⟩
            simp only [WordProg.eval, Bool.and_eq_true, Bool.not_eq_true', NatExpr.eval,
              NatExpr.eval_shift_one, List.getD_cons_zero]
            rw [hgetA j hjL] at hja
            rw [hgetB j hjL] at hjb
            exact ⟨hja, hjb⟩

/-- Concrete clocked polynomial-time word transducer (`Word → Word`). -/
structure WordTrans where
  -- Polynomial upper bound on output bit-length.
  outBound : PolyBound
  -- Exact output length expression (clamped to `outBound.eval x.length`).
  outLenExpr : NatExpr
  -- Program computing bit `env[0]` of the output word from `(x, [])`.
  outBit : WordProg
  deriving DecidableEq, Repr

/-- Executable evaluation of a `WordTrans` on input `x`. -/
def WordTrans.eval (f : WordTrans) (x : Word) : Word :=
  let L := min (f.outBound.eval x.length) (f.outLenExpr.eval x [] [])
  List.ofFn fun k : Fin L => f.outBit.eval x [] [k.val]

/-- Every `WordTrans` output length is bounded by `f.outBound.eval x.length`. -/
theorem WordTrans.eval_length_le (f : WordTrans) (x : Word) :
    (f.eval x).length ≤ f.outBound.eval x.length := by
  simp [WordTrans.eval]

/-- Precompose a `WordProg` `p` (evaluated at `(f x, [])`) with a `WordTrans` `f`. -/
def WordProg.precompTrans (f : WordTrans) (p : WordProg) : WordProg :=
  .buildWit f.outBound f.outLenExpr f.outBit
    (.swapWords (.subSlice (.const 0) .inLen (.const 0) (.const 0) p))

/-- `WordProg.precompTrans f p` on `(x, [])` evaluates `p.eval0 (f.eval x) []`. -/
@[simp] theorem WordProg.eval0_precompTrans (f : WordTrans) (p : WordProg) (x : Word) :
    (WordProg.precompTrans f p).eval0 x [] = p.eval0 (f.eval x) [] := by
  simp [WordProg.precompTrans, WordProg.eval0, WordProg.eval, WordTrans.eval, NatExpr.eval,
    List.take_of_length_le]

/-- Concrete adaptive polynomial-query oracle program making `queryCount.eval |x|` queries of
length at most `queryLen.eval |x|`. All three program fields are pure `WordProg`s so witness
transformations compose uniformly across query generation and finalization. -/
structure OracleWordProg where
  -- Polynomial upper bound on the number of adaptive oracle queries.
  queryCount : PolyBound
  -- Polynomial upper bound on each oracle query's bit-length.
  queryLen : PolyBound
  -- Program testing whether index `env[0]` is within the current query's length.
  queryInBounds : WordProg
  -- Program computing bit `env[0]` of the next query from `(x, pairWord w ans)`.
  queryBit : WordProg
  -- Final acceptance predicate on `(x, pairWord w ans)`.
  finalize : WordProg
  deriving DecidableEq, Repr

/-- Compute the next query word issued by `M` given `(x, w)` and previous oracle answers `ans`. -/
def OracleWordProg.queryAt (M : OracleWordProg) (x w ans : Word) : Word :=
  let pw := pairWord w ans
  let qlen := ((List.range (M.queryLen.eval x.length)).takeWhile
    fun k => M.queryInBounds.eval x pw [k]).length
  List.ofFn fun k : Fin qlen => M.queryBit.eval x pw [k.val]

/-- Every query issued by `M` has length at most `M.queryLen.eval x.length`. -/
theorem OracleWordProg.queryAt_length_le (M : OracleWordProg) (x w ans : Word) :
    (M.queryAt x w ans).length ≤ M.queryLen.eval x.length := by
  simp only [OracleWordProg.queryAt, List.length_ofFn]
  have hsub : ((List.range (M.queryLen.eval x.length)).takeWhile
      fun k => M.queryInBounds.eval x (pairWord w ans) [k]).IsPrefix
      (List.range (M.queryLen.eval x.length)) := List.takeWhile_prefix _
  simpa [List.length_range] using hsub.length_le

/-- Chronologically accumulate `k` adaptive oracle answer bits from oracle `O`. -/
def OracleWordProg.evalAnswersAux (M : OracleWordProg) (O : Lang) (x w : Word) :
    Nat → Word → Word
  | 0, ans => ans
  | k + 1, ans =>
      let b := O (M.queryAt x w ans)
      M.evalAnswersAux O x w k (ans ++ [b])

/-- Full chronological oracle answer vector of length `M.queryCount.eval x.length`. -/
def OracleWordProg.evalAnswers (M : OracleWordProg) (O : Lang) (x w : Word) : Word :=
  M.evalAnswersAux O x w (M.queryCount.eval x.length) []

/-- Evaluate `OracleWordProg` `M` with oracle `O` on input `x` and witness `w`. -/
def OracleWordProg.evalOracle (M : OracleWordProg) (O : Lang) (x w : Word) : Bool :=
  M.finalize.eval x (pairWord w (M.evalAnswers O x w)) []

private theorem list_takeWhile_eq_self {α : Type*} {p : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = true) → l.takeWhile p = l
  | [], _ => rfl
  | a :: l, h => by
      have ha : p a = true := h a List.mem_cons_self
      simp [ha, list_takeWhile_eq_self fun x hx => h x (List.mem_cons_of_mem a hx)]

private theorem list_takeWhile_append_of_all {α : Type*} {p : α → Bool} :
    ∀ {l₁ l₂ : List α}, (∀ a ∈ l₁, p a = true) → (l₁ ++ l₂).takeWhile p = l₁ ++ l₂.takeWhile p
  | [], _, _ => rfl
  | a :: l₁, l₂, h => by
      have ha : p a = true := h a List.mem_cons_self
      simp [List.cons_append, ha,
        list_takeWhile_append_of_all fun x hx => h x (List.mem_cons_of_mem a hx)]

private theorem list_takeWhile_append_of_exists_false {α : Type*} {p : α → Bool} :
    ∀ {l₁ l₂ : List α}, (∃ a ∈ l₁, p a = false) → (l₁ ++ l₂).takeWhile p = l₁.takeWhile p
  | [], _, ⟨_, h, _⟩ => nomatch h
  | a :: l₁, l₂, ⟨x, hx, hxf⟩ => by
      cases hpa : p a with
      | false => simp [List.cons_append, hpa]
      | true =>
          rcases List.mem_cons.mp hx with rfl | hmem
          · rw [hpa] at hxf; cases hxf
          · simp [List.cons_append, hpa,
              list_takeWhile_append_of_exists_false ⟨x, hmem, hxf⟩]

/-- Helper: `(List.range B).takeWhile (fun k => decide (k < L))` has length `min B L`. -/
theorem takeWhile_lt_range_length (B L : Nat) :
    ((List.range B).takeWhile fun k => decide (k < L)).length = min B L := by
  induction B with
  | zero => simp
  | succ B ih =>
      rw [List.range_succ]
      by_cases h : B < L
      · have hall : ∀ k ∈ List.range B, decide (k < L) = true := by
          intro k hk
          have hk' := List.mem_range.mp hk
          simp [show k < L by omega]
        rw [list_takeWhile_append_of_all hall]
        simp only [List.length_append, List.length_range, List.takeWhile_cons, h, decide_true,
          ↓reduceIte, List.takeWhile_nil, List.length_cons, List.length_nil]
        omega
      · by_cases heq : L = B
        · subst heq
          have hall : ∀ k ∈ List.range L, decide (k < L) = true := by
            intro k hk; simp [List.mem_range.mp hk]
          rw [list_takeWhile_append_of_all hall]
          simp
        · have hlt : L < B := by omega
          rw [list_takeWhile_append_of_exists_false ⟨L, List.mem_range.mpr hlt, by simp⟩, ih]
          omega

/-- Embed a query-free deterministic `WordProg` into `OracleWordProg` (`0` oracle queries). -/
def OracleWordProg.ofWordProg (p : WordProg) : OracleWordProg where
  queryCount := PolyBound.const 0
  queryLen := PolyBound.const 0
  queryInBounds := .const false
  queryBit := .const false
  finalize :=
    .subSlice (.const 0) .inLen
      (.add (.firstFalseWit (.const 0)) (.const 1)) (.firstFalseWit (.const 0)) p

/-- Evaluating `OracleWordProg.ofWordProg p` ignores the oracle and matches `p.eval0`. -/
@[simp] theorem OracleWordProg.evalOracle_ofWordProg (p : WordProg) (O : Lang) (x w : Word) :
    (OracleWordProg.ofWordProg p).evalOracle O x w = p.eval0 x w := by
  unfold OracleWordProg.evalOracle OracleWordProg.ofWordProg OracleWordProg.evalAnswers
    OracleWordProg.evalAnswersAux WordProg.eval0
  simp only [PolyBound.eval_const, WordProg.eval, NatExpr.eval, List.drop_zero,
    List.take_length, firstFalseIdx_pairWord]
  have hsub : ((pairWord w []).drop (w.length + 1)).take w.length = w := by
    have h := congrArg Prod.fst (unpairWord_pairWord w [])
    simpa [unpairWord] using h
  rw [hsub]

/-- Single-query oracle program querying `O x` directly and returning the answer bit. -/
def OracleWordProg.singleIdQuery : OracleWordProg where
  queryCount := PolyBound.const 1
  queryLen := PolyBound.idPlusOne
  queryInBounds := .neg (.le .inLen (.var 0))
  queryBit := .inBit (.var 0)
  finalize := .witBit (.add (.mul (.const 2) (.firstFalseWit (.const 0))) (.const 1))

/-- `OracleWordProg.singleIdQuery` returns `O x` on every `(x, w)`. -/
@[simp] theorem OracleWordProg.evalOracle_singleIdQuery (O : Lang) (x w : Word) :
    OracleWordProg.singleIdQuery.evalOracle O x w = O x := by
  unfold OracleWordProg.evalOracle OracleWordProg.evalAnswers OracleWordProg.evalAnswersAux
  simp only [OracleWordProg.singleIdQuery, PolyBound.eval_const, List.nil_append]
  have hq : OracleWordProg.singleIdQuery.queryAt x w [] = x := by
    unfold OracleWordProg.queryAt
    simp only [OracleWordProg.singleIdQuery, PolyBound.eval_idPlusOne, WordProg.eval, NatExpr.eval,
      List.getD_cons_zero]
    have hfn : (fun k => !decide (x.length ≤ k)) = (fun k => decide (k < x.length)) := by
      funext k
      by_cases h : k < x.length
      · have h' : ¬(x.length ≤ k) := by omega
        simp [h, h']
      · have h' : x.length ≤ k := by omega
        simp [h, h']
    have hlen : ((List.range (x.length + 1)).takeWhile
        (fun k => !decide (x.length ≤ k))).length = x.length := by
      rw [hfn, takeWhile_lt_range_length, Nat.min_eq_right (Nat.le_succ _)]
    apply List.ext_getElem
    · simp [hlen]
    · intro k _ hk2
      simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD]
      change x[k]?.getD false = x[k]
      simp [List.getElem?_eq_getElem hk2]
  change (OracleWordProg.singleIdQuery.finalize).eval x
    (pairWord w [O (OracleWordProg.singleIdQuery.queryAt x w [])]) [] = O x
  rw [hq]
  simp only [OracleWordProg.singleIdQuery, WordProg.eval, NatExpr.eval, List.drop_zero,
    firstFalseIdx_pairWord]
  rw [getD_pairWord]
  have h1 : ¬(2 * w.length + 1 < w.length) := by omega
  have h2 : 2 * w.length + 1 ≠ w.length := by omega
  simp [h1, h2]

/-- Single-query oracle program querying `O (pairWord x w)` whenever `w.length ≤ m.eval x.length`. -/
def OracleWordProg.singlePairQueryWith (m : PolyBound) : OracleWordProg where
  queryCount := PolyBound.const 1
  queryLen := (PolyBound.mk 2 1).add m
  queryInBounds :=
    .neg (.le (.add (.mul (.const 2) .inLen) (.add (.const 1) (.firstFalseWit (.const 0)))) (.var 0))
  queryBit :=
    .letNat (.firstFalseWit (.const 0))
      (.ite (.neg (.le .inLen (.var 1)))
        (.const true)
        (.ite (.eq (.var 1) .inLen)
          (.const false)
          (.ite (.neg (.le (.add (.mul (.const 2) .inLen) (.const 1)) (.var 1)))
            (.inBit (.sub (.var 1) (.add .inLen (.const 1))))
            (.witBit (.add (.add (.var 0) (.const 1))
              (.sub (.var 1) (.add (.mul (.const 2) .inLen) (.const 1))))))))
  finalize := .witBit (.add (.mul (.const 2) (.firstFalseWit (.const 0))) (.const 1))

/-- `singlePairQueryWith m` evaluates `O (pairWord x w)` exactly whenever `w.length ≤ m.eval x.length`. -/
theorem OracleWordProg.evalOracle_singlePairQueryWith (m : PolyBound) (O : Lang) (x w : Word)
    (hw : w.length ≤ m.eval x.length) :
    (OracleWordProg.singlePairQueryWith m).evalOracle O x w = O (pairWord x w) := by
  unfold OracleWordProg.evalOracle OracleWordProg.evalAnswers OracleWordProg.evalAnswersAux
  simp only [OracleWordProg.singlePairQueryWith, PolyBound.eval_const, List.nil_append]
  have hq : (OracleWordProg.singlePairQueryWith m).queryAt x w [] = pairWord x w := by
    unfold OracleWordProg.queryAt
    simp only [OracleWordProg.singlePairQueryWith, WordProg.eval, NatExpr.eval, List.drop_zero,
      firstFalseIdx_pairWord, List.getD_cons_zero]
    have hfn : (fun k => !decide (2 * x.length + (1 + w.length) ≤ k)) =
        (fun k => decide (k < 2 * x.length + (1 + w.length))) := by
      funext k
      by_cases h : k < 2 * x.length + (1 + w.length)
      · have h' : ¬(2 * x.length + (1 + w.length) ≤ k) := by omega
        simp [h, h']
      · have h' : 2 * x.length + (1 + w.length) ≤ k := by omega
        simp [h, h']
    have hle : 2 * x.length + (1 + w.length) ≤ ((PolyBound.mk 2 1).add m).eval x.length := by
      have h1 := PolyBound.eval_add_ge (PolyBound.mk 2 1) m x.length
      have h2 : (PolyBound.mk 2 1).eval x.length = 2 * (x.length + 1) := by
        simp [PolyBound.eval]
      omega
    have hlen : ((List.range (((PolyBound.mk 2 1).add m).eval x.length)).takeWhile
        (fun k => !decide (2 * x.length + (1 + w.length) ≤ k))).length =
        2 * x.length + (1 + w.length) := by
      rw [hfn, takeWhile_lt_range_length, Nat.min_eq_right hle]
    apply List.ext_getElem
    · simp [hlen, pairWord_length]; omega
    · intro k _ hk2
      simp only [List.getElem_ofFn, List.getD_cons_zero, List.getD_cons_succ]
      change (if (!decide (x.length ≤ k)) = true then true
        else if decide (k = x.length) = true then false
        else if (!decide (2 * x.length + 1 ≤ k)) = true then x.getD (k - (x.length + 1)) false
        else (pairWord w []).getD (w.length + 1 + (k - (2 * x.length + 1))) false) = (pairWord x w)[k]
      have hget := getD_pairWord x w k
      have hk_get : (pairWord x w)[k]'hk2 = (pairWord x w).getD k false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
      rw [hk_get, hget]
      by_cases h1 : k < x.length
      · have h1' : ¬(x.length ≤ k) := by omega
        simp [h1, h1']
      · have h1' : x.length ≤ k := by omega
        simp only [h1, h1', ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
        by_cases h2 : k = x.length
        · simp [h2]
        · simp only [h2, ↓reduceIte, decide_false, Bool.false_eq_true]
          by_cases h3 : k < 2 * x.length + 1
          · have h3' : ¬(2 * x.length + 1 ≤ k) := by omega
            simp [h3, h3']
          · have h3' : 2 * x.length + 1 ≤ k := by omega
            simp only [h3, h3', ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
            have hdrop : (pairWord w []).drop (w.length + 1) = w := by
              unfold pairWord
              have ha : List.replicate w.length true ++ [false] ++ w ++ [] =
                  (List.replicate w.length true ++ [false]) ++ w := by simp [List.append_assoc]
              rw [ha, List.drop_left' (by simp)]
            simp only [List.getD_eq_getElem?_getD, ← List.getElem?_drop, hdrop]
  change (OracleWordProg.singlePairQueryWith m).finalize.eval x
    (pairWord w [O ((OracleWordProg.singlePairQueryWith m).queryAt x w [])]) [] = O (pairWord x w)
  rw [hq]
  simp only [OracleWordProg.singlePairQueryWith, WordProg.eval, NatExpr.eval, List.drop_zero,
    firstFalseIdx_pairWord]
  rw [getD_pairWord]
  have h1 : ¬(2 * w.length + 1 < w.length) := by omega
  have h2 : 2 * w.length + 1 ≠ w.length := by omega
  simp [h1, h2]

/-- Predicate asserting that candidate answer vector `a` matches oracle `O` on every query. -/
def OracleWordProg.validAnswerVec (M : OracleWordProg) (O : Lang) (x w a : Word) : Prop :=
  a.length = M.queryCount.eval x.length ∧
  ∀ (j : Nat) (hj : j < a.length), a[j] = O (M.queryAt x w (a.take j))

private theorem evalAnswersAux_length (M : OracleWordProg) (O : Lang) (x w : Word) :
    ∀ k ans, (M.evalAnswersAux O x w k ans).length = ans.length + k
  | 0, ans => by simp [OracleWordProg.evalAnswersAux]
  | k + 1, ans => by
      simp only [OracleWordProg.evalAnswersAux]
      rw [evalAnswersAux_length M O x w k]
      simp; omega

private theorem evalAnswersAux_prefix (M : OracleWordProg) (O : Lang) (x w : Word) :
    ∀ k ans, (M.evalAnswersAux O x w k ans).take ans.length = ans
  | 0, ans => by simp [OracleWordProg.evalAnswersAux]
  | k + 1, ans => by
      simp only [OracleWordProg.evalAnswersAux]
      have h1 := evalAnswersAux_prefix M O x w k (ans ++ [O (M.queryAt x w ans)])
      have h2 := congrArg (fun l => l.take ans.length) h1
      simp only [List.length_append, List.length_cons, List.length_nil, List.take_take,
        Nat.min_eq_left (Nat.le_succ _)] at h2
      rw [h2, List.take_left]

private theorem evalAnswersAux_step (M : OracleWordProg) (O : Lang) (x w : Word) :
    ∀ k ans (j : Nat) (_hj : ans.length ≤ j) (hjlt : j < ans.length + k),
      (M.evalAnswersAux O x w k ans)[j]'(by rw [evalAnswersAux_length]; exact hjlt) =
        O (M.queryAt x w ((M.evalAnswersAux O x w k ans).take j))
  | 0, ans, j, _, hjlt => by omega
  | k + 1, ans, j, hj, hjlt => by
      set b := O (M.queryAt x w ans)
      set ans' := ans ++ [b]
      have hlen' : ans'.length = ans.length + 1 := by simp [ans']
      by_cases hjeq : j = ans.length
      · subst hjeq
        have hpref := evalAnswersAux_prefix M O x w k ans'
        have htake : (M.evalAnswersAux O x w k ans').take ans.length = ans := by
          have h2 := congrArg (fun l => l.take ans.length) hpref
          simp only [hlen', List.take_take, Nat.min_eq_left (Nat.le_succ _)] at h2
          rw [h2]
          exact List.take_left
        have hget : (M.evalAnswersAux O x w k ans')[ans.length]'(by
            rw [evalAnswersAux_length, hlen']; omega) = b := by
          have hidx : ans.length < ans'.length := by omega
          have hget' : ((M.evalAnswersAux O x w k ans').take ans'.length)[ans.length]'(by
              rw [hpref]; exact hidx) = ans'[ans.length]'hidx := by
            simp [hpref]
          rw [List.getElem_take] at hget'
          rw [hget']
          simp [ans']
        simpa [OracleWordProg.evalAnswersAux, b, ans', htake] using hget
      · have hj' : ans'.length ≤ j := by omega
        have hjlt' : j < ans'.length + k := by omega
        simpa [OracleWordProg.evalAnswersAux, b, ans'] using
          evalAnswersAux_step M O x w k ans' j hj' hjlt'

/-- `M.evalAnswers O x w` is always a valid answer vector for `(M, O, x, w)`. -/
theorem OracleWordProg.evalAnswers_valid (M : OracleWordProg) (O : Lang) (x w : Word) :
    M.validAnswerVec O x w (M.evalAnswers O x w) := by
  refine ⟨?_, ?_⟩
  · simpa [OracleWordProg.evalAnswers] using
      evalAnswersAux_length M O x w (M.queryCount.eval x.length) []
  · intro j hj
    have hjlt : j < ([] : Word).length + M.queryCount.eval x.length := by
      have hl := evalAnswersAux_length M O x w (M.queryCount.eval x.length) []
      simp only [OracleWordProg.evalAnswers] at hj
      omega
    exact evalAnswersAux_step M O x w (M.queryCount.eval x.length) [] j (Nat.zero_le _) hjlt

/-- Uniqueness of valid oracle answer vectors: every valid `a` equals `M.evalAnswers O x w`. -/
theorem OracleWordProg.validAnswerVec_unique (M : OracleWordProg) (O : Lang) (x w a : Word)
    (h : M.validAnswerVec O x w a) : a = M.evalAnswers O x w := by
  have hv := M.evalAnswers_valid O x w
  have hlen : a.length = (M.evalAnswers O x w).length := by rw [h.1, hv.1]
  have htake : ∀ k ≤ a.length, a.take k = (M.evalAnswers O x w).take k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        have hk1 : k < a.length := hk
        have hk2 : k < (M.evalAnswers O x w).length := by omega
        rw [List.take_succ_eq_append_getElem hk1, List.take_succ_eq_append_getElem hk2, hprev]
        congr 1
        simp only [List.cons.injEq, and_true]
        rw [h.2 k hk1, hv.2 k hk2, hprev]
  have hall := htake a.length (le_refl _)
  rw [List.take_length, hlen, List.take_length] at hall
  exact hall

/-- Repack `(x, pairWord wFull ans)` into `(x, pairWord ((wFull.drop off).take (lenP.eval |x|)) ans)`
and run `body` with the exact same `env`. -/
def WordProg.repackSubWitPair (off : Nat) (lenP : PolyBound) (body : WordProg) : WordProg :=
  .buildWit ((PolyBound.mk 2 1).add (lenP.mul (PolyBound.const 2)))
    (.add (.mul (.const 2) (.poly lenP .inLen))
      (.add (.const 1)
        (.sub .witLen (.add (.mul (.const 2) (.firstFalseWit (.const 0))) (.const 1)))))
    (.letNat (.firstFalseWit (.const 0))
      (.letNat (.poly lenP .inLen)
        (.ite (.neg (.le (.var 0) (.var 2)))
          (.const true)
          (.ite (.eq (.var 2) (.var 0))
            (.const false)
            (.ite (.neg (.le (.add (.mul (.const 2) (.var 0)) (.const 1)) (.var 2)))
              (.witBit (.add (.add (.var 1) (.const (1 + off)))
                (.sub (.var 2) (.add (.var 0) (.const 1)))))
              (.witBit (.add (.add (.mul (.const 2) (.var 1)) (.const 1))
                (.sub (.var 2) (.add (.mul (.const 2) (.var 0)) (.const 1))))))))))
    body

/-- Exact semantics of `WordProg.repackSubWitPair` whenever `off + lenP.eval |x| ≤ wFull.length`. -/
theorem WordProg.eval_repackSubWitPair (off : Nat) (lenP : PolyBound) (body : WordProg)
    (x wFull ans : Word) (env : List Nat) (hw : off + lenP.eval x.length ≤ wFull.length) :
    (WordProg.repackSubWitPair off lenP body).eval x (pairWord wFull ans) env =
      body.eval x (pairWord ((wFull.drop off).take (lenP.eval x.length)) ans) env := by
  set L := lenP.eval x.length
  set wSub := (wFull.drop off).take L
  have hwSubLen : wSub.length = L := by
    simp only [wSub, List.length_take, List.length_drop]; omega
  set bitP : WordProg :=
    .letNat (.firstFalseWit (.const 0))
      (.letNat (.poly lenP .inLen)
        (.ite (.neg (.le (.var 0) (.var 2)))
          (.const true)
          (.ite (.eq (.var 2) (.var 0))
            (.const false)
            (.ite (.neg (.le (.add (.mul (.const 2) (.var 0)) (.const 1)) (.var 2)))
              (.witBit (.add (.add (.var 1) (.const (1 + off)))
                (.sub (.var 2) (.add (.var 0) (.const 1)))))
              (.witBit (.add (.add (.mul (.const 2) (.var 1)) (.const 1))
                (.sub (.var 2) (.add (.mul (.const 2) (.var 0)) (.const 1)))))))))
  change body.eval x (List.ofFn fun k : Fin (min
      (((PolyBound.mk 2 1).add (lenP.mul (PolyBound.const 2))).eval
        (x.length + (pairWord wFull ans).length))
      (2 * L + (1 + ((pairWord wFull ans).length -
        (2 * firstFalseIdx ((pairWord wFull ans).drop 0) + 1))))) =>
      bitP.eval x (pairWord wFull ans) (k.val :: env)) env =
    body.eval x (pairWord wSub ans) env
  apply congrArg (fun u => body.eval x u env)
  have hlenEq : min (((PolyBound.mk 2 1).add (lenP.mul (PolyBound.const 2))).eval
        (x.length + (pairWord wFull ans).length))
      (2 * L + (1 + ((pairWord wFull ans).length -
        (2 * firstFalseIdx ((pairWord wFull ans).drop 0) + 1)))) =
      2 * L + (1 + ans.length) := by
    rw [List.drop_zero, firstFalseIdx_pairWord, pairWord_length]
    have hadd := PolyBound.eval_add_ge (PolyBound.mk 2 1) (lenP.mul (PolyBound.const 2))
      (x.length + (2 * wFull.length + 1 + ans.length))
    have hmul := PolyBound.eval_mul_eq lenP (PolyBound.const 2)
      (x.length + (2 * wFull.length + 1 + ans.length))
    have hmono := lenP.eval_mono (Nat.le_add_right x.length (2 * wFull.length + 1 + ans.length))
    have h21 : (PolyBound.mk 2 1).eval (x.length + (2 * wFull.length + 1 + ans.length)) =
        2 * (x.length + (2 * wFull.length + 1 + ans.length) + 1) := by simp [PolyBound.eval]
    simp only [PolyBound.eval_const] at hadd hmul
    omega
  apply List.ext_getElem
  · rw [List.length_ofFn, hlenEq, pairWord_length, hwSubLen]
    omega
  · intro k _ hk2
    rw [List.getElem_ofFn]
    have hk_get : (pairWord wSub ans)[k]'hk2 = (pairWord wSub ans).getD k false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
    rw [hk_get, getD_pairWord wSub ans, hwSubLen]
    simp only [bitP, WordProg.eval, NatExpr.eval, List.drop_zero, firstFalseIdx_pairWord,
      List.getD_cons_zero, List.getD_cons_succ]
    change (if !decide (L ≤ k) then true
      else if decide (k = L) then false
      else if !decide (2 * L + 1 ≤ k) then
        (pairWord wFull ans).getD (wFull.length + (1 + off) + (k - (L + 1))) false
      else (pairWord wFull ans).getD (2 * wFull.length + 1 + (k - (2 * L + 1))) false) = _
    by_cases h1 : k < L
    · have h1' : ¬(L ≤ k) := by omega
      simp [h1, h1']
    · have h1' : L ≤ k := by omega
      simp only [h1, h1', ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
      by_cases h2 : k = L
      · simp [h2]
      · simp only [h2, ↓reduceIte, decide_false, Bool.false_eq_true]
        by_cases h3 : k < 2 * L + 1
        · have h3' : ¬(2 * L + 1 ≤ k) := by omega
          simp only [h3, h3', ↓reduceIte, decide_false, Bool.not_false]
          have hidx : k - (L + 1) < L := by omega
          have hsub_get : wSub.getD (k - (L + 1)) false =
              wFull.getD (off + (k - (L + 1))) false := by
            simp only [wSub, List.getD_eq_getElem?_getD, List.getElem?_take, hidx, ↓reduceIte,
              List.getElem?_drop]
          rw [hsub_get, getD_pairWord]
          have hlt1 : ¬(wFull.length + (1 + off) + (k - (L + 1)) < wFull.length) := by omega
          have hne2 : wFull.length + (1 + off) + (k - (L + 1)) ≠ wFull.length := by omega
          have hlt3 : wFull.length + (1 + off) + (k - (L + 1)) < 2 * wFull.length + 1 := by omega
          simp only [hlt1, hne2, hlt3, ↓reduceIte]
          congr 1; omega
        · have h3' : 2 * L + 1 ≤ k := by omega
          simp only [h3, h3', ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
          rw [getD_pairWord]
          have hlt1 : ¬(2 * wFull.length + 1 + (k - (2 * L + 1)) < wFull.length) := by omega
          have hne2 : 2 * wFull.length + 1 + (k - (2 * L + 1)) ≠ wFull.length := by omega
          have hlt3 : ¬(2 * wFull.length + 1 + (k - (2 * L + 1)) < 2 * wFull.length + 1) := by
            omega
          simp only [hlt1, hne2, hlt3, ↓reduceIte]
          congr 1; omega

/-- Simulate an adaptive `OracleWordProg` `M` whose oracle `O` is decided by a `WordProg` `pO`
inside a single deterministic `WordProg` using `WordProg.iterWit`. Uses a sentinel `false` bit at
index `B = M.queryLen.eval |x|` so `firstFalseIdx` recovers the exact query length `qlen ≤ B`. -/
def OracleWordProg.elimPOracle (M : OracleWordProg) (pO : WordProg) : WordProg :=
  .iterWit M.queryCount (.poly M.queryCount .inLen)
    (.buildWit ((M.queryLen.mul (PolyBound.const 2)).add (PolyBound.const 1))
      (.add (.mul (.const 2) (.poly M.queryLen .inLen)) (.const 1))
      (.ite (.neg (.le (.poly M.queryLen .inLen) (.var 0)))
        (WordProg.allRange M.queryLen (.add (.var 0) (.const 1))
          (.withEnv1 (.var 0) M.queryInBounds))
        (.ite (.eq (.var 0) (.poly M.queryLen .inLen))
          (.const false)
          (.withEnv1 (.sub (.var 0) (.add (.poly M.queryLen .inLen) (.const 1))) M.queryBit)))
      (.swapWords
        (.subSlice (.add (.poly M.queryLen .witLen) (.const 1))
          (.firstFalseIn (.const 0)) (.const 0) (.const 0)
          (.withEnv0 pO))))
    (.withEnv0 M.finalize)

private theorem firstFalseIdx_append_false_sentinel (u v : Word) :
    firstFalseIdx (u ++ false :: v) = firstFalseIdx u := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | false => rfl
      | true =>
          simp only [List.cons_append, firstFalseIdx, ih]

private theorem eval_allRange_prefix_firstFalse : ∀ (B : Nat) (f : Nat → Bool),
    firstFalseIdx (List.ofFn fun k : Fin B =>
      decide (∀ j < B, j < k.val + 1 → f j = true)) =
    ((List.range B).takeWhile f).length
  | 0, _ => rfl
  | B + 1, f => by
      rw [List.ofFn_succ, List.range_succ_eq_map]
      have hhead : decide (∀ j < B + 1, j < (0 : Fin (B + 1)).val + 1 → f j = true) = f 0 := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq]
        constructor
        · intro h; exact h 0 (Nat.succ_pos _) (by simp)
        · intro h j _ hj1
          have : j = 0 := by simp at hj1; omega
          subst this; exact h
      rw [hhead]
      cases hf0 : f 0 with
      | false =>
          simp [firstFalseIdx, List.takeWhile, hf0]
      | true =>
          simp only [firstFalseIdx, List.takeWhile, hf0, List.length_cons]
          have htail : (List.ofFn fun k : Fin B =>
              decide (∀ j < B + 1, j < k.succ.val + 1 → f j = true)) =
              (List.ofFn fun k : Fin B =>
                decide (∀ j < B, j < k.val + 1 → f (j + 1) = true)) := by
            apply List.ext_getElem
            · simp
            · intro i hi1 hi2
              simp only [List.getElem_ofFn, Fin.val_succ]
              rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
              constructor
              · intro h j hjB hji; exact h (j + 1) (by omega) (by omega)
              · intro h j hjB hji
                cases j with
                | zero => exact hf0
                | succ j' => exact h j' (by omega) (by omega)
          have hmap : (((List.range B).map Nat.succ).takeWhile f).length =
              ((List.range B).takeWhile (fun j => f (j + 1))).length := by
            rw [List.takeWhile_map, List.length_map]
            rfl
          rw [htail, hmap, eval_allRange_prefix_firstFalse B (fun j => f (j + 1))]
          omega

/-- `OracleWordProg.elimPOracle M pO` matches `M.evalOracle O` exactly whenever `pO` decides `O`. -/
theorem OracleWordProg.eval0_elimPOracle (M : OracleWordProg) (pO : WordProg) (O : Lang)
    (hpO : ∀ q : Word, pO.eval0 q [] = O q) (x w : Word) :
    (M.elimPOracle pO).eval0 x w = M.evalOracle O x w := by
  set bitP : WordProg :=
    .ite (.neg (.le (.poly M.queryLen .inLen) (.var 0)))
      (WordProg.allRange M.queryLen (.add (.var 0) (.const 1))
        (.withEnv1 (.var 0) M.queryInBounds))
      (.ite (.eq (.var 0) (.poly M.queryLen .inLen))
        (.const false)
        (.withEnv1 (.sub (.var 0) (.add (.poly M.queryLen .inLen) (.const 1))) M.queryBit))
  set stepP : WordProg :=
    .buildWit ((M.queryLen.mul (PolyBound.const 2)).add (PolyBound.const 1))
      (.add (.mul (.const 2) (.poly M.queryLen .inLen)) (.const 1))
      bitP
      (.swapWords
        (.subSlice (.add (.poly M.queryLen .witLen) (.const 1))
          (.firstFalseIn (.const 0)) (.const 0) (.const 0)
          (.withEnv0 pO)))
  have hK : min (M.queryCount.eval (x.length + w.length)) (M.queryCount.eval x.length) =
      M.queryCount.eval x.length :=
    Nat.min_eq_right (M.queryCount.eval_mono (Nat.le_add_right x.length w.length))
  change M.finalize.eval x
      (pairWord w (runIterWit (fun a => stepP.eval x (pairWord w a) [])
        (min (M.queryCount.eval (x.length + w.length)) (M.queryCount.eval x.length)) [])) [] =
    M.finalize.eval x (pairWord w (M.evalAnswersAux O x w (M.queryCount.eval x.length) [])) []
  rw [hK]
  have hstep : ∀ ans : Word, stepP.eval x (pairWord w ans) [] = O (M.queryAt x w ans) := by
    intro ans
    set pw := pairWord w ans
    set B := M.queryLen.eval x.length
    have h2B1 : 2 * B + 1 ≤
        ((M.queryLen.mul (PolyBound.const 2)).add (PolyBound.const 1)).eval
          (x.length + pw.length) := by
      have hadd := PolyBound.eval_add_ge (M.queryLen.mul (PolyBound.const 2))
        (PolyBound.const 1) (x.length + pw.length)
      have hmul := PolyBound.eval_mul_eq M.queryLen (PolyBound.const 2) (x.length + pw.length)
      have hmono := M.queryLen.eval_mono (Nat.le_add_right x.length pw.length)
      simp only [PolyBound.eval_const] at hadd hmul
      omega
    set bigW : Word := List.ofFn fun k : Fin (min
        (((M.queryLen.mul (PolyBound.const 2)).add (PolyBound.const 1)).eval
          (x.length + pw.length))
        (2 * B + 1)) =>
      bitP.eval x pw [k.val]
    have hprefW : bigW =
        (List.ofFn fun k : Fin B =>
          decide (∀ j < B, j < k.val + 1 → M.queryInBounds.eval x pw [j] = true)) ++
        false :: (List.ofFn fun k : Fin B => M.queryBit.eval x pw [k.val]) := by
      apply List.ext_getElem
      · simp only [bigW, List.length_ofFn, Nat.min_eq_right h2B1, List.length_append,
          List.length_cons]
        omega
      · intro k hk1 hk2
        rw [List.getElem_ofFn]
        simp only [bitP, WordProg.eval, NatExpr.eval, List.getD_cons_zero]
        change (if !decide (B ≤ k) then
            (WordProg.allRange M.queryLen (.add (.var 0) (.const 1))
              (.withEnv1 (.var 0) M.queryInBounds)).eval x pw [k]
          else if decide (k = B) then false
          else M.queryBit.eval x pw [k - (B + 1)]) = _
        by_cases h1 : k < B
        · have h1' : ¬(B ≤ k) := by omega
          simp only [h1', decide_false, Bool.not_false, ↓reduceIte]
          rw [List.getElem_append_left (by simp [h1])]
          simp only [List.getElem_ofFn]
          rw [Bool.eq_iff_iff, WordProg.eval_allRange]
          simp only [decide_eq_true_eq, NatExpr.eval, List.getD_cons_zero, WordProg.eval]
          have hBmono : B ≤ M.queryLen.eval (x.length + pw.length) :=
            M.queryLen.eval_mono (Nat.le_add_right x.length pw.length)
          constructor
          · intro h j hjB hjlt
            exact h j (lt_of_lt_of_le hjB hBmono) hjlt
          · intro h j _ hjlt
            exact h j (by omega) hjlt
        · have h1' : B ≤ k := by omega
          simp only [h1', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_ofFn]
          by_cases h2 : k = B
          · subst h2; simp
          · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hsub : k - B = (k - (B + 1)) + 1 := by omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_ofFn]
    have hff : firstFalseIdx bigW =
        ((List.range B).takeWhile fun k => M.queryInBounds.eval x pw [k]).length := by
      rw [hprefW, firstFalseIdx_append_false_sentinel, eval_allRange_prefix_firstFalse]
    have hslice : (bigW.drop (B + 1)).take (firstFalseIdx bigW) = M.queryAt x w ans := by
      rw [hff, hprefW]
      have hdrop : (((List.ofFn fun k : Fin B =>
          decide (∀ j < B, j < k.val + 1 → M.queryInBounds.eval x pw [j] = true)) ++
          false :: (List.ofFn fun k : Fin B => M.queryBit.eval x pw [k.val])).drop (B + 1)) =
          List.ofFn fun k : Fin B => M.queryBit.eval x pw [k.val] := by
        have ha : (List.ofFn fun k : Fin B =>
            decide (∀ j < B, j < k.val + 1 → M.queryInBounds.eval x pw [j] = true)) ++
            false :: (List.ofFn fun k : Fin B => M.queryBit.eval x pw [k.val]) =
            ((List.ofFn fun k : Fin B =>
              decide (∀ j < B, j < k.val + 1 → M.queryInBounds.eval x pw [j] = true)) ++ [false]) ++
            (List.ofFn fun k : Fin B => M.queryBit.eval x pw [k.val]) := by
          simp [List.append_assoc]
        rw [ha, List.drop_left' (by simp)]
      rw [hdrop]
      unfold OracleWordProg.queryAt
      apply List.ext_getElem
      · have hle : ((List.range B).takeWhile fun k => M.queryInBounds.eval x pw [k]).length ≤ B := by
          simpa [List.length_range] using
            (List.takeWhile_prefix (p := fun k => M.queryInBounds.eval x pw [k])
              (l := List.range B)).length_le
        simp [B, pw, Nat.min_eq_left hle]
      · intro k hk1 hk2
        simp [B, pw]
    change pO.eval ((bigW.drop (B + 1)).take (firstFalseIdx (bigW.drop 0)))
      ((x.drop 0).take 0) [] = O (M.queryAt x w ans)
    rw [List.drop_zero, List.drop_zero, List.take_zero, hslice]
    exact hpO (M.queryAt x w ans)
  have hiter : ∀ k acc,
      runIterWit (fun a => stepP.eval x (pairWord w a) []) k acc =
        M.evalAnswersAux O x w k acc := by
    intro k
    induction k with
    | zero => intro acc; rfl
    | succ k ih =>
        intro acc
        simp only [runIterWit, OracleWordProg.evalAnswersAux, hstep acc]
        exact ih _
  rw [hiter (M.queryCount.eval x.length) []]

/-- Concrete bounded-space machine AST with tape-reusing quantifiers, counting, and oracle
simulation, equipped with a structural polynomial space bound `spaceBound`. -/
inductive SpaceProg where
  -- Deterministic polynomial-time (and hence polynomial-space) base computation.
  | det (p : WordProg)
  -- Complement (reuses exact workspace).
  | neg (s : SpaceProg)
  -- Sequential conjunction (reuses workspace across branches).
  | conj (s₁ s₂ : SpaceProg)
  -- Sequential disjunction (reuses workspace across branches).
  | disj (s₁ s₂ : SpaceProg)
  -- Existential quantification over `witLen.eval |x|`-bit witnesses in place.
  | existsWit (witLen : PolyBound) (body : SpaceProg)
  -- Universal quantification over `witLen.eval |x|`-bit witnesses in place.
  | forallWit (witLen : PolyBound) (body : SpaceProg)
  -- Strict-majority witness counting (`2 * #acc > 2^{witLen(|x|)}`) in polynomial space.
  | majWit (witLen : PolyBound) (body : SpaceProg)
  -- Polynomial-space simulation of an adaptive oracle program with a `SpaceProg` oracle.
  | oracleSim (M : OracleWordProg) (oracleBody : SpaceProg)
  deriving DecidableEq, Repr

/-- Executable Boolean semantics of `SpaceProg` on `(x, w)`. -/
def SpaceProg.eval : SpaceProg → Word → Word → Bool
  | .det p, x, w => p.eval0 x w
  | .neg s, x, w => !s.eval x w
  | .conj s₁ s₂, x, w => s₁.eval x w && s₂.eval x w
  | .disj s₁ s₂, x, w => s₁.eval x w || s₂.eval x w
  | .existsWit m body, x, _ =>
      decide (∃ w : Fin (2 ^ m.eval x.length), body.eval x (bitsOfFin _ w) = true)
  | .forallWit m body, x, _ =>
      decide (∀ w : Fin (2 ^ m.eval x.length), body.eval x (bitsOfFin _ w) = true)
  | .majWit m body, x, _ =>
      let cnt := (Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
        body.eval x (bitsOfFin _ w) = true).card
      decide (2 ^ m.eval x.length < 2 * cnt)
  | .oracleSim M oBody, x, w =>
      M.evalOracle (fun q => oBody.eval q []) x w

/-- Structural polynomial working-space bound of a `SpaceProg`. -/
def SpaceProg.spaceBound : SpaceProg → PolyBound
  | .det p => PolyBound.idPlusOne.add p.timeBound
  | .neg s => s.spaceBound
  | .conj s₁ s₂ => s₁.spaceBound.add s₂.spaceBound
  | .disj s₁ s₂ => s₁.spaceBound.add s₂.spaceBound
  | .existsWit m body => m.add body.spaceBound
  | .forallWit m body => m.add body.spaceBound
  | .majWit m body => (m.add (m.add (PolyBound.const 1))).add body.spaceBound
  | .oracleSim M oBody =>
      M.queryCount.add (M.queryLen.add
        (M.finalize.timeBound.add (oBody.spaceBound.comp M.queryLen)))

/-! ## Section 3: Complexity Classes and Wagner–Torán Counting Operator Calculus -/

/-- Exact number of `m.eval x.length`-bit witnesses accepted by `p` on input `x`. -/
def accCount (p : WordProg) (m : PolyBound) (x : Word) : Nat :=
  (Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
    p.eval0 x (bitsOfFin (m.eval x.length) w) = true).card

/-- Exact number of `m.eval x.length`-bit witnesses accepted by oracle program `M` with oracle `O`. -/
def accCountOracle (M : OracleWordProg) (O : Lang) (m : PolyBound) (x : Word) : Nat :=
  (Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
    M.evalOracle O x (bitsOfFin (m.eval x.length) w) = true).card

/-- Deterministic polynomial time `P`, witnessed by a concrete clocked `WordProg`. -/
def InP (L : Lang) : Prop :=
  ∃ p : WordProg, ∀ x : Word, p.eval0 x [] = L x

/-- Nondeterministic polynomial time `NP` via concrete witness counting (`#accept > 0`). -/
def InNP (L : Lang) : Prop :=
  ∃ (p : WordProg) (m : PolyBound), ∀ x : Word, L x = true ↔ 0 < accCount p m x

/-- Complementary nondeterministic polynomial time `co-NP` (`#accept = 2^m`). -/
def InCoNP (L : Lang) : Prop :=
  ∃ (p : WordProg) (m : PolyBound), ∀ x : Word,
    L x = true ↔ accCount p m x = 2 ^ m.eval x.length

/-- Probabilistic polynomial time `PP` (strict majority `2 * #accept > 2^m`). -/
def InPP (L : Lang) : Prop :=
  ∃ (p : WordProg) (m : PolyBound), ∀ x : Word,
    L x = true ↔ 2 ^ m.eval x.length < 2 * accCount p m x

/-- Exact-counting polynomial time `C_= P` (`2 * #accept = 2^m`). -/
def InCeqP (L : Lang) : Prop :=
  ∃ (p : WordProg) (m : PolyBound), ∀ x : Word,
    L x = true ↔ 2 * accCount p m x = 2 ^ m.eval x.length

/-- Parity polynomial time `⊕P` (`#accept ≡ 1 (mod 2)`). -/
def InParityP (L : Lang) : Prop :=
  ∃ (p : WordProg) (m : PolyBound), ∀ x : Word,
    L x = true ↔ accCount p m x % 2 = 1

/-- Bounded-error probabilistic polynomial time `BPP` (error `≤ 1/4`). -/
def InBPP (L : Lang) : Prop :=
  ∃ (p : WordProg) (m : PolyBound), ∀ x : Word,
    3 * 2 ^ m.eval x.length ≤
      4 * (Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
        p.eval0 x (bitsOfFin (m.eval x.length) w) = L x).card

/-- Relativized deterministic polynomial time `P^O`. -/
def InPWith (O : Lang) (L : Lang) : Prop :=
  ∃ M : OracleWordProg, ∀ x : Word, M.evalOracle O x [] = L x

/-- Relativized nondeterministic polynomial time `NP^O`. -/
def InNPWith (O : Lang) (L : Lang) : Prop :=
  ∃ (M : OracleWordProg) (m : PolyBound), ∀ x : Word,
    L x = true ↔ 0 < accCountOracle M O m x

/-- Relativized probabilistic polynomial time `PP^O` (strict majority `2 * #accept > 2^m`). -/
def InPPWith (O : Lang) (L : Lang) : Prop :=
  ∃ (M : OracleWordProg) (m : PolyBound), ∀ x : Word,
    L x = true ↔ 2 ^ m.eval x.length < 2 * accCountOracle M O m x

/-- Level `k` of the Wagner (1986) Counting Hierarchy: `C_0^P = P` and `C_{k+1}^P = PP^{C_k^P}`. -/
def InCHLevel : Nat → Lang → Prop
  | 0, L => InP L
  | k + 1, L => ∃ A : Lang, InCHLevel k A ∧ InPPWith A L

/-- The Counting Hierarchy `CH = ⋃_{k ∈ ℕ} C_k^P`. -/
def InCH (L : Lang) : Prop :=
  ∃ k : Nat, InCHLevel k L

/-- Polynomial-space decidable languages `PSPACE`, witnessed by concrete `SpaceProg`s. -/
def InPSPACE (L : Lang) : Prop :=
  ∃ s : SpaceProg, ∀ x : Word, s.eval x [] = L x

/-! ### Wagner–Torán Complexity Operators -/

/-- Type of complexity classes (predicates on Boolean languages). -/
abbrev ComplexityClass := Lang → Prop

/-- Witness count of `A` on `pairWord x w` over `w ∈ {0, 1}^{m(|x|)}`. -/
def pairAccCount (A : Lang) (m : PolyBound) (x : Word) : Nat :=
  (Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
    A (pairWord x (bitsOfFin (m.eval x.length) w)) = true).card

/-- Existential operator `∃ · 𝒞` (Torán 1991). -/
def ExistsOp (𝒞 : ComplexityClass) (L : Lang) : Prop :=
  ∃ (A : Lang) (m : PolyBound), 𝒞 A ∧ ∀ x : Word,
    L x = true ↔ 0 < pairAccCount A m x

/-- Universal operator `∀ · 𝒞` (Torán 1991). -/
def ForallOp (𝒞 : ComplexityClass) (L : Lang) : Prop :=
  ∃ (A : Lang) (m : PolyBound), 𝒞 A ∧ ∀ x : Word,
    L x = true ↔ pairAccCount A m x = 2 ^ m.eval x.length

/-- Strict-majority counting operator `C · 𝒞` (Wagner 1986; Torán 1991). -/
def COp (𝒞 : ComplexityClass) (L : Lang) : Prop :=
  ∃ (A : Lang) (m : PolyBound), 𝒞 A ∧ ∀ x : Word,
    L x = true ↔ 2 ^ m.eval x.length < 2 * pairAccCount A m x

/-- Exact-half counting operator `C_= · 𝒞` (Wagner 1986). -/
def CeqOp (𝒞 : ComplexityClass) (L : Lang) : Prop :=
  ∃ (A : Lang) (m : PolyBound), 𝒞 A ∧ ∀ x : Word,
    L x = true ↔ 2 * pairAccCount A m x = 2 ^ m.eval x.length

/-- Parity operator `⊕ · 𝒞`. -/
def ParityOp (𝒞 : ComplexityClass) (L : Lang) : Prop :=
  ∃ (A : Lang) (m : PolyBound), 𝒞 A ∧ ∀ x : Word,
    L x = true ↔ pairAccCount A m x % 2 = 1

/-- Bounded-error probabilistic operator `BP · 𝒞` (error `≤ 1/4`). -/
def BPOp (𝒞 : ComplexityClass) (L : Lang) : Prop :=
  ∃ (A : Lang) (m : PolyBound), 𝒞 A ∧ ∀ x : Word,
    3 * 2 ^ m.eval x.length ≤
      4 * (Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
        A (pairWord x (bitsOfFin (m.eval x.length) w)) = L x).card

/-- Exponentially small error bounded-error operator `BP_{exp} · 𝒞` (error `≤ 2^{-e(|x|)}` for every
polynomial `e`). -/
def BPExpOp (𝒞 : ComplexityClass) (L : Lang) : Prop :=
  ∀ e : PolyBound, ∃ (A : Lang) (m : PolyBound), 𝒞 A ∧ ∀ x : Word,
    (Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
      A (pairWord x (bitsOfFin (m.eval x.length) w)) ≠ L x).card *
        2 ^ e.eval x.length ≤ 2 ^ m.eval x.length

/-- Level `k` of the Polynomial Hierarchy `Σ_k^P`: `Σ_0^P = P` and `Σ_{k+1}^P = ∃ · co-Σ_k^P`. -/
def InPHLevel : Nat → Lang → Prop
  | 0, L => InP L
  | k + 1, L => ExistsOp (fun A => InPHLevel k (complLang A)) L

/-- The Polynomial Hierarchy `PH = ⋃_{k ∈ ℕ} Σ_k^P`. -/
def InPH (L : Lang) : Prop :=
  ∃ k : Nat, InPHLevel k L

/-! ### Operator Monotonicity Laws -/

/-- `ExistsOp` is monotone with respect to class inclusion. -/
theorem existsOp_mono {𝒞₁ 𝒞₂ : ComplexityClass} (h : ∀ L, 𝒞₁ L → 𝒞₂ L) :
    ∀ L, ExistsOp 𝒞₁ L → ExistsOp 𝒞₂ L := by
  rintro L ⟨A, m, hA, hL⟩
  exact ⟨A, m, h A hA, hL⟩

/-- `ForallOp` is monotone with respect to class inclusion. -/
theorem forallOp_mono {𝒞₁ 𝒞₂ : ComplexityClass} (h : ∀ L, 𝒞₁ L → 𝒞₂ L) :
    ∀ L, ForallOp 𝒞₁ L → ForallOp 𝒞₂ L := by
  rintro L ⟨A, m, hA, hL⟩
  exact ⟨A, m, h A hA, hL⟩

/-- `COp` is monotone with respect to class inclusion. -/
theorem cOp_mono {𝒞₁ 𝒞₂ : ComplexityClass} (h : ∀ L, 𝒞₁ L → 𝒞₂ L) :
    ∀ L, COp 𝒞₁ L → COp 𝒞₂ L := by
  rintro L ⟨A, m, hA, hL⟩
  exact ⟨A, m, h A hA, hL⟩

/-- `CeqOp` is monotone with respect to class inclusion. -/
theorem ceqOp_mono {𝒞₁ 𝒞₂ : ComplexityClass} (h : ∀ L, 𝒞₁ L → 𝒞₂ L) :
    ∀ L, CeqOp 𝒞₁ L → CeqOp 𝒞₂ L := by
  rintro L ⟨A, m, hA, hL⟩
  exact ⟨A, m, h A hA, hL⟩

/-- `ParityOp` is monotone with respect to class inclusion. -/
theorem parityOp_mono {𝒞₁ 𝒞₂ : ComplexityClass} (h : ∀ L, 𝒞₁ L → 𝒞₂ L) :
    ∀ L, ParityOp 𝒞₁ L → ParityOp 𝒞₂ L := by
  rintro L ⟨A, m, hA, hL⟩
  exact ⟨A, m, h A hA, hL⟩

/-- `BPOp` is monotone with respect to class inclusion. -/
theorem bpOp_mono {𝒞₁ 𝒞₂ : ComplexityClass} (h : ∀ L, 𝒞₁ L → 𝒞₂ L) :
    ∀ L, BPOp 𝒞₁ L → BPOp 𝒞₂ L := by
  rintro L ⟨A, m, hA, hL⟩
  exact ⟨A, m, h A hA, hL⟩

/-- `BPExpOp` is monotone with respect to class inclusion. -/
theorem bpExpOp_mono {𝒞₁ 𝒞₂ : ComplexityClass} (h : ∀ L, 𝒞₁ L → 𝒞₂ L) :
    ∀ L, BPExpOp 𝒞₁ L → BPExpOp 𝒞₂ L := by
  intro L hL e
  obtain ⟨A, m, hA, hbound⟩ := hL e
  exact ⟨A, m, h A hA, hbound⟩

/-- `BPExpOp 𝒞` is contained in `BPOp 𝒞` (instantiate `e = 2`). -/
theorem bpExpOp_subset_bpOp {𝒞 : ComplexityClass} {L : Lang} (h : BPExpOp 𝒞 L) :
    BPOp 𝒞 L := by
  obtain ⟨A, m, hA, hbound⟩ := h (PolyBound.const 2)
  refine ⟨A, m, hA, fun x => ?_⟩
  have hb := hbound x
  simp only [PolyBound.eval_const] at hb
  set S_bad := Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
    A (pairWord x (bitsOfFin (m.eval x.length) w)) ≠ L x
  set S_good := Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
    A (pairWord x (bitsOfFin (m.eval x.length) w)) = L x
  have hdisj : Disjoint S_good S_bad := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [S_good, S_bad, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2 h1
  have hunion : S_good ∪ S_bad = Finset.univ := by
    ext w
    simp only [S_good, S_bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact eq_or_ne _ _
  have hsum : S_good.card + S_bad.card = 2 ^ m.eval x.length := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

/-- `BPOp 𝒞` is directly contained in `COp 𝒞` (since `3/4` agreement implies strict majority
`> 1/2` when `L x = true` and `< 1/2` when `L x = false`). -/
theorem bpOp_subset_cOp {𝒞 : ComplexityClass} {L : Lang} (h : BPOp 𝒞 L) :
    COp 𝒞 L := by
  obtain ⟨A, m, hA, hB⟩ := h
  refine ⟨A, m, hA, fun x => ?_⟩
  have hb := hB x
  set N := 2 ^ m.eval x.length
  have hN : 0 < N := Nat.two_pow_pos _
  cases hLx : L x with
  | true =>
      have heq : (Finset.univ.filter fun w : Fin N =>
          A (pairWord x (bitsOfFin (m.eval x.length) w)) = true).card = pairAccCount A m x := rfl
      rw [hLx, heq] at hb
      simp only [true_iff]
      omega
  | false =>
      have hdisj : Disjoint
          (Finset.univ.filter fun w : Fin N =>
            A (pairWord x (bitsOfFin (m.eval x.length) w)) = true)
          (Finset.univ.filter fun w : Fin N =>
            A (pairWord x (bitsOfFin (m.eval x.length) w)) = false) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1] at h2; cases h2
      have hunion : (Finset.univ.filter fun w : Fin N =>
          A (pairWord x (bitsOfFin (m.eval x.length) w)) = true) ∪
          (Finset.univ.filter fun w : Fin N =>
            A (pairWord x (bitsOfFin (m.eval x.length) w)) = false) = Finset.univ := by
        ext w
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases A (pairWord x (bitsOfFin (m.eval x.length) w)) <;> simp
      have hsum : pairAccCount A m x +
          (Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
            A (pairWord x (bitsOfFin (m.eval x.length) w)) = false).card =
          2 ^ m.eval x.length := by
        unfold pairAccCount
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      rw [hLx] at hb
      simp only [Bool.false_eq_true, false_iff, not_lt]
      omega

/-! ### Exact Characterizations of `NP`, `co-NP`, `PP`, `C_= P`, `⊕P`, `BPP` via Operators on `P` -/

private theorem accCount_packPair_eq_pairAccCount {A : Lang} {p : WordProg}
    (hp : ∀ z, p.eval0 z [] = A z) (m : PolyBound) (x : Word) :
    accCount (.packPair p) m x = pairAccCount A m x := by
  unfold accCount pairAccCount
  refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
  simp only [WordProg.eval0, WordProg.eval_packPair]
  rw [← WordProg.eval0, hp]

private theorem pairAccCount_unpackPair_eq_accCount (p : WordProg) (m : PolyBound) (x : Word) :
    pairAccCount (fun z => (WordProg.unpackPairInClean p).eval0 z []) m x = accCount p m x := by
  unfold pairAccCount accCount WordProg.eval0
  refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
  simp

/-- `ExistsOp InP` coincides with `InNP`. -/
theorem existsOp_inP_iff_inNP (L : Lang) : ExistsOp InP L ↔ InNP L := by
  constructor
  · rintro ⟨A, m, ⟨p, hp⟩, hL⟩
    exact ⟨.packPair p, m, fun x => by rw [accCount_packPair_eq_pairAccCount hp m x]; exact hL x⟩
  · rintro ⟨p, m, hL⟩
    exact ⟨fun z => (WordProg.unpackPairInClean p).eval0 z [], m,
      ⟨.unpackPairInClean p, fun _ => rfl⟩,
      fun x => by rw [pairAccCount_unpackPair_eq_accCount p m x]; exact hL x⟩

/-- `ForallOp InP` coincides with `InCoNP`. -/
theorem forallOp_inP_iff_inCoNP (L : Lang) : ForallOp InP L ↔ InCoNP L := by
  constructor
  · rintro ⟨A, m, ⟨p, hp⟩, hL⟩
    exact ⟨.packPair p, m, fun x => by rw [accCount_packPair_eq_pairAccCount hp m x]; exact hL x⟩
  · rintro ⟨p, m, hL⟩
    exact ⟨fun z => (WordProg.unpackPairInClean p).eval0 z [], m,
      ⟨.unpackPairInClean p, fun _ => rfl⟩,
      fun x => by rw [pairAccCount_unpackPair_eq_accCount p m x]; exact hL x⟩

/-- `COp InP` coincides with `InPP`. -/
theorem cOp_inP_iff_inPP (L : Lang) : COp InP L ↔ InPP L := by
  constructor
  · rintro ⟨A, m, ⟨p, hp⟩, hL⟩
    exact ⟨.packPair p, m, fun x => by rw [accCount_packPair_eq_pairAccCount hp m x]; exact hL x⟩
  · rintro ⟨p, m, hL⟩
    exact ⟨fun z => (WordProg.unpackPairInClean p).eval0 z [], m,
      ⟨.unpackPairInClean p, fun _ => rfl⟩,
      fun x => by rw [pairAccCount_unpackPair_eq_accCount p m x]; exact hL x⟩

/-- `CeqOp InP` coincides with `InCeqP`. -/
theorem ceqOp_inP_iff_inCeqP (L : Lang) : CeqOp InP L ↔ InCeqP L := by
  constructor
  · rintro ⟨A, m, ⟨p, hp⟩, hL⟩
    exact ⟨.packPair p, m, fun x => by rw [accCount_packPair_eq_pairAccCount hp m x]; exact hL x⟩
  · rintro ⟨p, m, hL⟩
    exact ⟨fun z => (WordProg.unpackPairInClean p).eval0 z [], m,
      ⟨.unpackPairInClean p, fun _ => rfl⟩,
      fun x => by rw [pairAccCount_unpackPair_eq_accCount p m x]; exact hL x⟩

/-- `ParityOp InP` coincides with `InParityP`. -/
theorem parityOp_inP_iff_inParityP (L : Lang) : ParityOp InP L ↔ InParityP L := by
  constructor
  · rintro ⟨A, m, ⟨p, hp⟩, hL⟩
    exact ⟨.packPair p, m, fun x => by rw [accCount_packPair_eq_pairAccCount hp m x]; exact hL x⟩
  · rintro ⟨p, m, hL⟩
    exact ⟨fun z => (WordProg.unpackPairInClean p).eval0 z [], m,
      ⟨.unpackPairInClean p, fun _ => rfl⟩,
      fun x => by rw [pairAccCount_unpackPair_eq_accCount p m x]; exact hL x⟩

/-- `BPOp InP` coincides with `InBPP`. -/
theorem bpOp_inP_iff_inBPP (L : Lang) : BPOp InP L ↔ InBPP L := by
  constructor
  · rintro ⟨A, m, ⟨p, hp⟩, hL⟩
    refine ⟨.packPair p, m, fun x => ?_⟩
    have hcnt : (Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
        (WordProg.packPair p).eval0 x (bitsOfFin (m.eval x.length) w) = L x).card =
        (Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
          A (pairWord x (bitsOfFin (m.eval x.length) w)) = L x).card := by
      refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
      simp only [WordProg.eval0, WordProg.eval_packPair]
      rw [← WordProg.eval0, hp]
    rw [hcnt]
    exact hL x
  · rintro ⟨p, m, hL⟩
    refine ⟨fun z => (WordProg.unpackPairInClean p).eval0 z [], m,
      ⟨.unpackPairInClean p, fun _ => rfl⟩, fun x => ?_⟩
    have hcnt : (Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
        (WordProg.unpackPairInClean p).eval0 (pairWord x (bitsOfFin (m.eval x.length) w)) [] =
          L x).card =
        (Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
          p.eval0 x (bitsOfFin (m.eval x.length) w) = L x).card := by
      refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
      simp [WordProg.eval0]
    rw [hcnt]
    exact hL x

/-! ### Complement Closure, Relativization, and Core Inclusions -/

/-- `InP` is closed under complement. -/
theorem inP_compl_closed {L : Lang} (h : InP L) : InP (complLang L) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.neg p, fun x => by
    simp only [WordProg.eval0, WordProg.eval, complLang]
    rw [← WordProg.eval0, hp]⟩

/-- `InP` is closed under polynomial-time many-one reductions (`WordTrans`). -/
theorem inP_precomp_trans {L : Lang} (h : InP L) (f : WordTrans) :
    InP (fun x => L (f.eval x)) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨WordProg.precompTrans f p, fun x => by simp [hp]⟩

/-- `InP` embeds into `InPWith O` for every oracle `O`. -/
theorem inP_subset_inPWith (O : Lang) {L : Lang} (h : InP L) : InPWith O L := by
  obtain ⟨p, hp⟩ := h
  exact ⟨OracleWordProg.ofWordProg p, fun x => by simp [hp]⟩

/-- Every oracle `O` belongs to `InPWith O`. -/
theorem self_inPWith (O : Lang) : InPWith O O :=
  ⟨OracleWordProg.singleIdQuery, fun x => by simp⟩

private theorem card_filter_bool_not {N : Nat} (f : Fin N → Bool) :
    (Finset.univ.filter fun u : Fin N => (!f u) = true).card =
      N - (Finset.univ.filter fun u : Fin N => f u = true).card := by
  have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (p := fun u => f u = true)
  rw [Finset.card_univ, Fintype.card_fin] at hcomp
  have hcongr : (Finset.univ.filter fun u : Fin N => (!f u) = true) =
      (Finset.univ.filter fun u : Fin N => ¬f u = true) := by
    refine Finset.filter_congr fun u _ => ?_
    cases f u <;> simp
  rw [hcongr]
  omega

private theorem card_filter_fin1 (b : Bool) :
    (Finset.univ.filter fun _ : Fin (2 ^ 0) => b = true).card = if b = true then 1 else 0 := by
  cases b <;> simp

private theorem evalAnswers_repackSubWit (M : OracleWordProg) (off : Nat) (m : PolyBound)
    (fin' : WordProg) (O : Lang) (x wFull : Word) (hw : off + m.eval x.length ≤ wFull.length) :
    let M' : OracleWordProg :=
      { queryCount := M.queryCount
        queryLen := M.queryLen
        queryInBounds := WordProg.repackSubWitPair off m M.queryInBounds
        queryBit := WordProg.repackSubWitPair off m M.queryBit
        finalize := fin' }
    M'.evalAnswers O x wFull = M.evalAnswers O x ((wFull.drop off).take (m.eval x.length)) := by
  intro M'
  have hq : ∀ ans, M'.queryAt x wFull ans =
      M.queryAt x ((wFull.drop off).take (m.eval x.length)) ans := by
    intro ans
    unfold OracleWordProg.queryAt
    have hIB : (fun j => M'.queryInBounds.eval x (pairWord wFull ans) [j]) =
        (fun j => M.queryInBounds.eval x
          (pairWord ((wFull.drop off).take (m.eval x.length)) ans) [j]) := by
      funext j
      exact WordProg.eval_repackSubWitPair off m M.queryInBounds x wFull ans [j] hw
    have hQB : ∀ j, M'.queryBit.eval x (pairWord wFull ans) [j] =
        M.queryBit.eval x (pairWord ((wFull.drop off).take (m.eval x.length)) ans) [j] :=
      fun j => WordProg.eval_repackSubWitPair off m M.queryBit x wFull ans [j] hw
    apply List.ext_getElem
    · simp only [List.length_ofFn, M', hIB]
    · intro i _ _
      simp only [List.getElem_ofFn, M', hQB]
  unfold OracleWordProg.evalAnswers
  have haux : ∀ j ans, M'.evalAnswersAux O x wFull j ans =
      M.evalAnswersAux O x ((wFull.drop off).take (m.eval x.length)) j ans := by
    intro j
    induction j with
    | zero => intro ans; rfl
    | succ j ih =>
        intro ans
        simp only [OracleWordProg.evalAnswersAux, hq ans]
        exact ih _
  exact haux (M.queryCount.eval x.length) []

private theorem strict_maj_mul_pad_iff {A B P : Nat} (hP : 0 < P) :
    A * P < 2 * (B * P) ↔ A < 2 * B := by
  have heq : 2 * (B * P) = (2 * B) * P := by ring
  rw [heq]
  exact Nat.mul_lt_mul_right hP

/-- `InPWith O` embeds into `InPPWith O` (`0` witness bits). -/
theorem inPWith_subset_inPPWith {O L : Lang} (h : InPWith O L) : InPPWith O L := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, PolyBound.const 0, fun x => ?_⟩
  have hcnt : accCountOracle M O (PolyBound.const 0) x = if L x = true then 1 else 0 := by
    unfold accCountOracle
    have hcongr : (Finset.univ.filter fun w : Fin (2 ^ 0) =>
        M.evalOracle O x (bitsOfFin 0 w) = true).card =
        (Finset.univ.filter fun _ : Fin (2 ^ 0) => L x = true).card := by
      refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
      have hw : bitsOfFin 0 w = [] := rfl
      rw [hw, hM x]
    exact hcongr.trans (card_filter_fin1 (L x))
  rw [hcnt, PolyBound.eval_const, pow_zero]
  cases L x <;> simp

/-- `P^P = P`: eliminating a `P` oracle from `InPWith A L` stays in `InP`. -/
theorem inPWith_of_inP {A L : Lang} (hA : InP A) (hL : InPWith A L) : InP L := by
  obtain ⟨pA, hpA⟩ := hA
  obtain ⟨M, hM⟩ := hL
  exact ⟨M.elimPOracle pA, fun x => by rw [M.eval0_elimPOracle pA A hpA, hM]⟩

/-- `PP^P = PP`: eliminating a `P` oracle from `InPPWith A L` stays in `InPP`. -/
theorem inPPWith_of_inP {A L : Lang} (hA : InP A) (hL : InPPWith A L) : InPP L := by
  obtain ⟨pA, hpA⟩ := hA
  obtain ⟨M, m, hM⟩ := hL
  refine ⟨M.elimPOracle pA, m, fun x => ?_⟩
  have hcnt : accCount (M.elimPOracle pA) m x = accCountOracle M A m x := by
    unfold accCount accCountOracle
    refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
    rw [M.eval0_elimPOracle pA A hpA]
  rw [hcnt]
  exact hM x

/-- `InPP` embeds into `InPPWith O` for every oracle `O`. -/
theorem inPP_subset_inPPWith (O : Lang) {L : Lang} (h : InPP L) : InPPWith O L := by
  obtain ⟨p, m, hL⟩ := h
  refine ⟨OracleWordProg.ofWordProg p, m, fun x => ?_⟩
  have hcnt : accCountOracle (OracleWordProg.ofWordProg p) O m x = accCount p m x := by
    unfold accCountOracle accCount
    refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
    simp
  rw [hcnt]
  exact hL x

/-- Exact identity `C_1^P = PP` (`InCHLevel 1 L ↔ InPP L`). -/
theorem chLevel_one_iff_pp (L : Lang) : InCHLevel 1 L ↔ InPP L := by
  constructor
  · rintro ⟨A, hA, hL⟩
    exact inPPWith_of_inP hA hL
  · intro hL
    exact ⟨fun _ => false, ⟨.const false, fun _ => rfl⟩, inPP_subset_inPPWith _ hL⟩

private theorem accCount_const_zero (p : WordProg) (L : Lang) (hp : ∀ x, p.eval0 x [] = L x)
    (x : Word) : accCount p (PolyBound.const 0) x = if L x = true then 1 else 0 := by
  unfold accCount
  have hcongr : (Finset.univ.filter fun w : Fin (2 ^ 0) =>
      p.eval0 x (bitsOfFin 0 w) = true).card =
      (Finset.univ.filter fun _ : Fin (2 ^ 0) => L x = true).card := by
    refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
    have hw : bitsOfFin 0 w = [] := rfl
    rw [hw, hp x]
  exact hcongr.trans (card_filter_fin1 (L x))

/-- `InP` embeds into `InNP`. -/
theorem inP_subset_inNP {L : Lang} (h : InP L) : InNP L := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, PolyBound.const 0, fun x => ?_⟩
  rw [accCount_const_zero p L hp x]
  cases L x <;> simp

/-- `InP` embeds into `InCoNP`. -/
theorem inP_subset_inCoNP {L : Lang} (h : InP L) : InCoNP L := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, PolyBound.const 0, fun x => ?_⟩
  rw [accCount_const_zero p L hp x, PolyBound.eval_const, pow_zero]
  cases L x <;> simp

/-- `InP` embeds into `InPP`. -/
theorem inP_subset_inPP {L : Lang} (h : InP L) : InPP L :=
  (chLevel_one_iff_pp L).mp ⟨L, h, inPWith_subset_inPPWith (self_inPWith L)⟩

/-- Relativized `PP^O` is closed under complement for EVERY oracle `O` (`PP^O = co-PP^O`) via the
`2`-selector-bit tie-breaker (`3*N - 2*c + 1 > 2*N ↔ 2*c ≤ N`). -/
theorem ppWith_compl_closed {O L : Lang} (h : InPPWith O L) : InPPWith O (complLang L) := by
  obtain ⟨M, m, hL⟩ := h
  let m' : PolyBound := (PolyBound.const 2).add m
  let fin' : WordProg :=
    .letNat (.firstFalseWit (.const 0))
      (.ite (.witBit (.add (.var 0) (.const 1)))
        (.ite (.witBit (.add (.var 0) (.const 2)))
          (WordProg.witAllFalse m (.add (.var 0) (.const 3)) (.poly m .inLen))
          (.const true))
        (.neg (.withEnv0 (WordProg.repackSubWitPair 2 m M.finalize))))
  let M' : OracleWordProg :=
    { queryCount := M.queryCount
      queryLen := M.queryLen
      queryInBounds := WordProg.repackSubWitPair 2 m M.queryInBounds
      queryBit := WordProg.repackSubWitPair 2 m M.queryBit
      finalize := fin' }
  refine ⟨M', m', fun x => ?_⟩
  set n := x.length
  set K := m.eval n
  set MM := m'.eval n
  have hMge : 2 + K ≤ MM := by
    have h1 := PolyBound.eval_add_ge (PolyBound.const 2) m n
    simp only [PolyBound.eval_const] at h1
    exact h1
  have hEval : ∀ (wFull : Word), wFull.length = MM →
      M'.evalOracle O x wFull =
        match wFull.take 2 with
        | [true, true] => decide ((wFull.drop 2).take K = List.replicate K false)
        | [true, false] => true
        | _ => !M.evalOracle O x ((wFull.drop 2).take K) := by
    intro wFull hwLen
    have hw : 2 + K ≤ wFull.length := by omega
    unfold OracleWordProg.evalOracle
    rw [evalAnswers_repackSubWit M 2 m fin' O x wFull hw]
    set ans := M.evalAnswers O x ((wFull.drop 2).take K)
    change fin'.eval x (pairWord wFull ans) [] = _
    simp only [fin', WordProg.eval, NatExpr.eval, List.drop_zero, firstFalseIdx_pairWord,
      List.getD_cons_zero]
    have hbit0 : (pairWord wFull ans).getD (wFull.length + 1) false = wFull.getD 0 false := by
      rw [getD_pairWord]
      have h1 : ¬(wFull.length + 1 < wFull.length) := by omega
      have h3 : wFull.length + 1 < 2 * wFull.length + 1 := by omega
      simp [h1, h3]
    have hbit1 : (pairWord wFull ans).getD (wFull.length + 2) false = wFull.getD 1 false := by
      rw [getD_pairWord]
      have h1 : ¬(wFull.length + 2 < wFull.length) := by omega
      have h2 : wFull.length + 2 ≠ wFull.length := by omega
      have h3 : wFull.length + 2 < 2 * wFull.length + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      congr 1; omega
    have htake2 : wFull.take 2 = [wFull.getD 0 false, wFull.getD 1 false] := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 _
        have hi2 : i < 2 := (by simpa using hi1 : i < 2 ∧ i < wFull.length).1
        rcases i with _ | _ | i
        · simp [List.getD_eq_getElem?_getD, show 0 < wFull.length by omega]
        · simp [List.getD_eq_getElem?_getD, show 1 < wFull.length by omega]
        · omega
    rw [hbit0, hbit1, htake2]
    cases hb0 : wFull.getD 0 false with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [WordProg.eval_repackSubWitPair 2 m M.finalize x wFull ans [] hw]
    | true =>
        cases hb1 : wFull.getD 1 false with
        | false => simp
        | true =>
            simp only [↓reduceIte]
            rw [Bool.eq_iff_iff, WordProg.eval_witAllFalse]
            · simp only [NatExpr.eval, List.getD_cons_zero, decide_eq_true_eq]
              constructor
              · intro hall
                apply List.ext_getElem
                · simp; omega
                · intro i _ hi2
                  simp only [List.length_replicate] at hi2
                  have h1 := hall i hi2
                  rw [getD_pairWord] at h1
                  have ha1 : ¬(wFull.length + 3 + i < wFull.length) := by omega
                  have ha2 : wFull.length + 3 + i ≠ wFull.length := by omega
                  have ha3 : wFull.length + 3 + i < 2 * wFull.length + 1 := by omega
                  simp only [ha1, ha2, ha3, ↓reduceIte] at h1
                  have hidx : wFull.length + 3 + i - (wFull.length + 1) = 2 + i := by omega
                  rw [hidx] at h1
                  simp only [List.getElem_take, List.getElem_drop, List.getElem_replicate]
                  simpa [List.getD_eq_getElem?_getD, show 2 + i < wFull.length by omega] using h1
              · intro heq i hiK
                have hiK' : i < K := hiK
                rw [getD_pairWord]
                have ha1 : ¬(wFull.length + 3 + i < wFull.length) := by omega
                have ha2 : wFull.length + 3 + i ≠ wFull.length := by omega
                have ha3 : wFull.length + 3 + i < 2 * wFull.length + 1 := by omega
                simp only [ha1, ha2, ha3, ↓reduceIte]
                have hidx : wFull.length + 3 + i - (wFull.length + 1) = 2 + i := by omega
                rw [hidx]
                have hget := congrArg (fun l => l.getD i false) heq
                simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hiK', ↓reduceIte,
                  List.getElem?_drop, List.getElem?_replicate] at hget
                simpa [List.getD_eq_getElem?_getD] using hget
            · simp only [NatExpr.eval]
              exact m.eval_mono (Nat.le_add_right _ _)
  set P : Word → Word → Bool := fun s u =>
    match s with
    | [true, true] => decide (u = List.replicate K false)
    | [true, false] => true
    | _ => !M.evalOracle O x u
  have hcard : accCountOracle M' O m' x =
      (∑ s : Fin (2 ^ 2), ∑ u : Fin (2 ^ K),
        if P (bitsOfFin 2 s) (bitsOfFin K u) = true then 1 else 0) * 2 ^ (MM - (2 + K)) := by
    unfold accCountOracle
    have hcongr : (Finset.univ.filter fun w : Fin (2 ^ MM) =>
        M'.evalOracle O x (bitsOfFin MM w) = true) =
        (Finset.univ.filter fun w : Fin (2 ^ MM) =>
          P ((bitsOfFin MM w).take 2) (((bitsOfFin MM w).drop 2).take K) = true) := by
      refine Finset.filter_congr fun w _ => ?_
      rw [hEval (bitsOfFin MM w) (bitsOfFin_length MM w)]
      rfl
    rw [hcongr]
    exact card_filter_split_pad hMge P
  have hle : accCountOracle M O m x ≤ 2 ^ K := by
    unfold accCountOracle
    calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (2 ^ K))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ K := by simp
  have hsum4 : (∑ s : Fin (2 ^ 2), ∑ u : Fin (2 ^ K),
      if P (bitsOfFin 2 s) (bitsOfFin K u) = true then 1 else 0) =
      3 * 2 ^ K - 2 * accCountOracle M O m x + 1 := by
    have hnegCount : (∑ u : Fin (2 ^ K),
        if (!M.evalOracle O x (bitsOfFin K u)) = true then 1 else 0) =
        2 ^ K - accCountOracle M O m x := by
      rw [← Finset.card_filter]
      exact card_filter_bool_not fun u => M.evalOracle O x (bitsOfFin K u)
    have hzeroCount : (∑ u : Fin (2 ^ K),
        if decide (bitsOfFin K u = List.replicate K false) = true then 1 else 0) = 1 := by
      rw [← Finset.card_filter]
      have hsing : (Finset.univ.filter fun u : Fin (2 ^ K) =>
          decide (bitsOfFin K u = List.replicate K false) = true) =
          {⟨0, Nat.two_pow_pos K⟩} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.mem_singleton]
        constructor
        · intro hu; rw [← bitsOfFin_zero K] at hu; exact bitsOfFin_inj hu
        · intro hu; subst hu; exact bitsOfFin_zero K
      rw [hsing, Finset.card_singleton]
    have hbits0 : bitsOfFin 2 ⟨0, by decide⟩ = [false, false] := by decide
    have hbits1 : bitsOfFin 2 ⟨1, by decide⟩ = [true, false] := by decide
    have hbits2 : bitsOfFin 2 ⟨2, by decide⟩ = [false, true] := by decide
    have hbits3 : bitsOfFin 2 ⟨3, by decide⟩ = [true, true] := by decide
    have huniv : (Finset.univ : Finset (Fin (2 ^ 2))) =
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
    rw [huniv]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (⟨0, by decide⟩ : Fin (2 ^ 2)) ≠ ⟨1, by decide⟩ by decide,
      show (⟨0, by decide⟩ : Fin (2 ^ 2)) ≠ ⟨2, by decide⟩ by decide,
      show (⟨0, by decide⟩ : Fin (2 ^ 2)) ≠ ⟨3, by decide⟩ by decide,
      show (⟨1, by decide⟩ : Fin (2 ^ 2)) ≠ ⟨2, by decide⟩ by decide,
      show (⟨1, by decide⟩ : Fin (2 ^ 2)) ≠ ⟨3, by decide⟩ by decide,
      show (⟨2, by decide⟩ : Fin (2 ^ 2)) ≠ ⟨3, by decide⟩ by decide,
      or_self, not_false_eq_true]
    rw [hbits0, hbits1, hbits2, hbits3]
    simp only [P, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, hnegCount, hzeroCount]
    omega
  rw [hcard, hsum4]
  have hMM : 2 ^ MM = (4 * 2 ^ K) * 2 ^ (MM - (2 + K)) := by
    have hsplit : MM = 2 + K + (MM - (2 + K)) := by omega
    conv_lhs => rw [hsplit, pow_add, pow_add]
    ring
  rw [hMM, strict_maj_mul_pad_iff (Nat.two_pow_pos _)]
  have hcompl : complLang L x = true ↔ ¬(L x = true) := by simp [complLang]
  have hLx : L x = true ↔ 2 ^ K < 2 * accCountOracle M O m x := hL x
  rw [hcompl, hLx]
  omega

/-- `PP` is closed under complement (`PP = co-PP`). -/
theorem pp_compl_closed {L : Lang} (h : InPP L) : InPP (complLang L) :=
  (chLevel_one_iff_pp _).mp ⟨fun _ => false, ⟨.const false, fun _ => rfl⟩,
    ppWith_compl_closed (inPP_subset_inPPWith _ h)⟩

/-- Every level `C_k^P` of the Counting Hierarchy is closed under complement (`C_k^P = co-C_k^P`). -/
theorem chLevel_compl_closed (k : Nat) {L : Lang} (h : InCHLevel k L) :
    InCHLevel k (complLang L) := by
  cases k with
  | zero => exact inP_compl_closed h
  | succ k =>
      obtain ⟨A, hA, hL⟩ := h
      exact ⟨A, hA, ppWith_compl_closed hL⟩

/-- `InCH` is closed under complement (`CH = co-CH`). -/
theorem ch_compl_closed {L : Lang} (h : InCH L) : InCH (complLang L) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, chLevel_compl_closed k hk⟩

/-- `COp (InCHLevel k)` is contained in `InCHLevel (k + 1)` (`C · C_k^P ⊆ C_{k+1}^P`). -/
theorem cOp_chLevel_subset (k : Nat) {L : Lang} (h : COp (InCHLevel k) L) :
    InCHLevel (k + 1) L := by
  obtain ⟨A, m, hA, hL⟩ := h
  refine ⟨A, hA, OracleWordProg.singlePairQueryWith m, m, fun x => ?_⟩
  have hcnt : accCountOracle (OracleWordProg.singlePairQueryWith m) A m x = pairAccCount A m x := by
    unfold accCountOracle pairAccCount
    refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
    rw [OracleWordProg.evalOracle_singlePairQueryWith m A x _ (by simp)]
  rw [hcnt]
  exact hL x

/-- `ExistsOp (InCHLevel k)` is contained in `InCHLevel (k + 1)` (`∃ · C_k^P ⊆ C_{k+1}^P`). -/
theorem existsOp_chLevel_subset (k : Nat) {L : Lang} (h : ExistsOp (InCHLevel k) L) :
    InCHLevel (k + 1) L := by
  obtain ⟨A, m, hA, hL⟩ := h
  let m' : PolyBound := (PolyBound.const 1).add m
  let M_base := OracleWordProg.singlePairQueryWith m
  let fin' : WordProg :=
    .ite (.witBit (.add (.firstFalseWit (.const 0)) (.const 1)))
      (.const true)
      (WordProg.repackSubWitPair 1 m M_base.finalize)
  let M' : OracleWordProg :=
    { queryCount := M_base.queryCount
      queryLen := M_base.queryLen
      queryInBounds := WordProg.repackSubWitPair 1 m M_base.queryInBounds
      queryBit := WordProg.repackSubWitPair 1 m M_base.queryBit
      finalize := fin' }
  refine ⟨A, hA, M', m', fun x => ?_⟩
  set n := x.length
  set K := m.eval n
  set MM := m'.eval n
  have hMge : 1 + K ≤ MM := by
    have h1 := PolyBound.eval_add_ge (PolyBound.const 1) m n
    simp only [PolyBound.eval_const] at h1
    exact h1
  have hEval : ∀ (wFull : Word), wFull.length = MM →
      M'.evalOracle A x wFull =
        if wFull.take 1 = [true] then true
        else A (pairWord x ((wFull.drop 1).take K)) := by
    intro wFull hwLen
    have hw : 1 + K ≤ wFull.length := by omega
    unfold OracleWordProg.evalOracle
    rw [evalAnswers_repackSubWit M_base 1 m fin' A x wFull hw]
    set ans := M_base.evalAnswers A x ((wFull.drop 1).take K)
    change fin'.eval x (pairWord wFull ans) [] = _
    simp only [fin', WordProg.eval, NatExpr.eval, List.drop_zero, firstFalseIdx_pairWord]
    have hbit0 : (pairWord wFull ans).getD (wFull.length + 1) false = wFull.getD 0 false := by
      rw [getD_pairWord]
      have h1 : ¬(wFull.length + 1 < wFull.length) := by omega
      have h3 : wFull.length + 1 < 2 * wFull.length + 1 := by omega
      simp [h1, h3]
    have htake1 : wFull.take 1 = [wFull.getD 0 false] := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 _
        have hi0 : i = 0 := by simp at hi1; omega
        subst hi0
        simp [List.getD_eq_getElem?_getD, show 0 < wFull.length by omega]
    rw [hbit0, htake1]
    cases hb0 : wFull.getD 0 false with
    | true => simp
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.cons.injEq, and_true]
        rw [WordProg.eval_repackSubWitPair 1 m M_base.finalize x wFull ans [] hw]
        exact OracleWordProg.evalOracle_singlePairQueryWith m A x _ (by simp)
  set P : Word → Word → Bool := fun s u =>
    if s = [true] then true else A (pairWord x u)
  have hcard : accCountOracle M' A m' x =
      (2 ^ K + pairAccCount A m x) * 2 ^ (MM - (1 + K)) := by
    unfold accCountOracle
    have hcongr : (Finset.univ.filter fun w : Fin (2 ^ MM) =>
        M'.evalOracle A x (bitsOfFin MM w) = true) =
        (Finset.univ.filter fun w : Fin (2 ^ MM) =>
          P ((bitsOfFin MM w).take 1) (((bitsOfFin MM w).drop 1).take K) = true) := by
      refine Finset.filter_congr fun w _ => ?_
      rw [hEval (bitsOfFin MM w) (bitsOfFin_length MM w)]
    rw [hcongr, card_filter_split_pad hMge P]
    congr 1
    have huniv : (Finset.univ : Finset (Fin (2 ^ 1))) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      decide
    rw [huniv, Finset.sum_pair (by decide)]
    have hb0 : bitsOfFin 1 ⟨0, by decide⟩ = [false] := by decide
    have hb1 : bitsOfFin 1 ⟨1, by decide⟩ = [true] := by decide
    rw [hb0, hb1]
    simp only [P, List.cons.injEq, Bool.false_eq_true, and_true, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ← Finset.card_filter]
    have hpair : (Finset.univ.filter fun u : Fin (2 ^ K) =>
        A (pairWord x (bitsOfFin K u)) = true).card = pairAccCount A m x := rfl
    omega
  rw [hL x, hcard]
  have hMM : 2 ^ MM = (2 * 2 ^ K) * 2 ^ (MM - (1 + K)) := by
    have hsplit : MM = 1 + K + (MM - (1 + K)) := by omega
    conv_lhs => rw [hsplit, pow_add, pow_add, pow_one]
  rw [hMM, strict_maj_mul_pad_iff (Nat.two_pow_pos _)]
  omega

/-- `InNP ⊆ InPP` (`ExistsOp InP ⊆ C_1^P = PP`). -/
theorem inNP_subset_inPP {L : Lang} (h : InNP L) : InPP L :=
  (chLevel_one_iff_pp L).mp (existsOp_chLevel_subset 0 ((existsOp_inP_iff_inNP L).mpr h))

/-- `InCoNP ⊆ InPP` (`co-NP ⊆ co-PP = PP`). -/
theorem inCoNP_subset_inPP {L : Lang} (h : InCoNP L) : InPP L := by
  obtain ⟨p, m, hL⟩ := h
  have hNP : InNP (complLang L) := by
    refine ⟨.neg p, m, fun x => ?_⟩
    have hneg : accCount (.neg p) m x = 2 ^ m.eval x.length - accCount p m x :=
      card_filter_bool_not fun w => p.eval0 x (bitsOfFin (m.eval x.length) w)
    have hle : accCount p m x ≤ 2 ^ m.eval x.length := by
      unfold accCount
      calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (2 ^ m.eval x.length))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ m.eval x.length := by simp
    have hcompl : complLang L x = true ↔ ¬(L x = true) := by simp [complLang]
    rw [hcompl, hL x, hneg]
    omega
  simpa using pp_compl_closed (inNP_subset_inPP hNP)

/-- `ForallOp (InCHLevel k)` is contained in `InCHLevel (k + 1)` (`∀ · C_k^P ⊆ C_{k+1}^P`). -/
theorem forallOp_chLevel_subset (k : Nat) {L : Lang} (h : ForallOp (InCHLevel k) L) :
    InCHLevel (k + 1) L := by
  obtain ⟨A, m, hA, hL⟩ := h
  have hEx : ExistsOp (InCHLevel k) (complLang L) := by
    refine ⟨complLang A, m, chLevel_compl_closed k hA, fun x => ?_⟩
    have hneg : pairAccCount (complLang A) m x = 2 ^ m.eval x.length - pairAccCount A m x :=
      card_filter_bool_not fun w => A (pairWord x (bitsOfFin (m.eval x.length) w))
    have hle : pairAccCount A m x ≤ 2 ^ m.eval x.length := by
      unfold pairAccCount
      calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (2 ^ m.eval x.length))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ m.eval x.length := by simp
    have hcompl : complLang L x = true ↔ ¬(L x = true) := by simp [complLang]
    rw [hcompl, hL x, hneg]
    omega
  simpa using chLevel_compl_closed (k + 1) (existsOp_chLevel_subset k hEx)

/-- `InCeqP ⊆ InPP` (Wagner 1986) via the exact quadratic pair-agreement identity
`2 * (c^2 + (N - c)^2) = (2*c - N)^2 + N^2 > N^2 ↔ 2*c ≠ N` plus `PP = co-PP`. -/
theorem inCeqP_subset_inPP {L : Lang} (h : InCeqP L) : InPP L := by
  obtain ⟨p, m, hL⟩ := h
  let m2 : PolyBound := m.add m
  let pEq : WordProg :=
    .neg (.xor
      (.subSlice (.const 0) .inLen (.const 0) (.poly m .inLen) p)
      (.subSlice (.const 0) .inLen (.poly m .inLen) (.poly m .inLen) p))
  have hComplPP : InPP (complLang L) := by
    refine ⟨pEq, m2, fun x => ?_⟩
    set n := x.length
    set K := m.eval n
    set MM := m2.eval n
    have hMge : K + K ≤ MM := PolyBound.eval_add_ge m m n
    set c := accCount p m x
    have hcLe : c ≤ 2 ^ K := by
      unfold c accCount
      calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (2 ^ K))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ K := by simp
    set P : Word → Word → Bool := fun u v => !(xor (p.eval0 x u) (p.eval0 x v))
    have hcard : accCount pEq m2 x = (c * c + (2 ^ K - c) * (2 ^ K - c)) * 2 ^ (MM - (K + K)) := by
      unfold accCount
      have hcongr : (Finset.univ.filter fun w : Fin (2 ^ MM) =>
          pEq.eval0 x (bitsOfFin MM w) = true) =
          (Finset.univ.filter fun w : Fin (2 ^ MM) =>
            P ((bitsOfFin MM w).take K) (((bitsOfFin MM w).drop K).take K) = true) := by
        refine Finset.filter_congr fun w _ => ?_
        simp [pEq, P, WordProg.eval0, WordProg.eval, NatExpr.eval, K, n]
      rw [hcongr, card_filter_split_pad hMge P]
      congr 1
      have hinner : ∀ u : Fin (2 ^ K),
          (∑ v : Fin (2 ^ K), if P (bitsOfFin K u) (bitsOfFin K v) = true then 1 else 0) =
            if p.eval0 x (bitsOfFin K u) = true then c else 2 ^ K - c := by
        intro u
        cases hu : p.eval0 x (bitsOfFin K u) with
        | true =>
            simp only [P, hu, ↓reduceIte]
            rw [← Finset.card_filter]
            refine congrArg Finset.card (Finset.filter_congr fun v _ => ?_)
            cases p.eval0 x (bitsOfFin K v) <;> simp
        | false =>
            simp only [P, hu, Bool.false_eq_true, ↓reduceIte]
            rw [← Finset.card_filter,
              show (Finset.univ.filter fun v : Fin (2 ^ K) =>
                  (!(xor false (p.eval0 x (bitsOfFin K v)))) = true) =
                (Finset.univ.filter fun v : Fin (2 ^ K) =>
                  (!p.eval0 x (bitsOfFin K v)) = true) from
                Finset.filter_congr fun v _ => by cases p.eval0 x (bitsOfFin K v) <;> simp]
            exact card_filter_bool_not fun v => p.eval0 x (bitsOfFin K v)
      rw [Finset.sum_congr rfl fun u _ => hinner u, Finset.sum_ite, Finset.sum_const,
        Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have hc2 : (Finset.univ.filter fun u : Fin (2 ^ K) =>
          ¬p.eval0 x (bitsOfFin K u) = true).card = 2 ^ K - c := by
        have hcomp := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 ^ K))))
          (p := fun u => p.eval0 x (bitsOfFin K u) = true)
        rw [Finset.card_univ, Fintype.card_fin] at hcomp
        have hcdef : (Finset.univ.filter fun u : Fin (2 ^ K) =>
            p.eval0 x (bitsOfFin K u) = true).card = c := rfl
        omega
      rw [hc2]; rfl
    rw [hcard]
    have hMM : 2 ^ MM = (2 ^ K * 2 ^ K) * 2 ^ (MM - (K + K)) := by
      have hsplit : MM = K + K + (MM - (K + K)) := by omega
      conv_lhs => rw [hsplit, pow_add, pow_add]
    rw [hMM, strict_maj_mul_pad_iff (Nat.two_pow_pos _)]
    have hquad : 2 ^ K * 2 ^ K < 2 * (c * c + (2 ^ K - c) * (2 ^ K - c)) ↔ 2 * c ≠ 2 ^ K := by
      have hid : ((2 * (c * c + (2 ^ K - c) * (2 ^ K - c)) : Nat) : Int) -
          ((2 ^ K * 2 ^ K : Nat) : Int) = (2 * (c : Int) - (2 ^ K : Int)) ^ 2 := by
        have hsub : ((2 ^ K - c : Nat) : Int) = (2 ^ K : Int) - (c : Int) := Int.ofNat_sub hcLe
        push_cast [hsub]
        ring
      constructor
      · intro hlt heq
        have heqZ : (2 * (c : Int) - (2 ^ K : Int)) = 0 := by
          have h2 : (2 * (c : Int)) = (2 ^ K : Int) := by exact_mod_cast heq
          linarith
        rw [heqZ] at hid
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hid
        have hleZ : ((2 * (c * c + (2 ^ K - c) * (2 ^ K - c)) : Nat) : Int) =
            ((2 ^ K * 2 ^ K : Nat) : Int) := by linarith
        have hleN : 2 * (c * c + (2 ^ K - c) * (2 ^ K - c)) = 2 ^ K * 2 ^ K := by
          exact_mod_cast hleZ
        omega
      · intro hne
        have hneZ : (2 * (c : Int) - (2 ^ K : Int)) ≠ 0 := by
          intro h
          apply hne
          have h2 : (2 * (c : Int)) = (2 ^ K : Int) := sub_eq_zero.mp h
          exact_mod_cast h2
        have hposZ : 0 < (2 * (c : Int) - (2 ^ K : Int)) ^ 2 := sq_pos_of_ne_zero hneZ
        have hltZ : ((2 ^ K * 2 ^ K : Nat) : Int) <
            ((2 * (c * c + (2 ^ K - c) * (2 ^ K - c)) : Nat) : Int) := by linarith
        exact_mod_cast hltZ
    have hcompl : complLang L x = true ↔ ¬(L x = true) := by simp [complLang]
    rw [hcompl, hL x, hquad]
  simpa using pp_compl_closed hComplPP

/-- `InBPP ⊆ InPP` (`BPOp InP ⊆ COp InP = PP`). -/
theorem inBPP_subset_inPP {L : Lang} (h : InBPP L) : InPP L :=
  (cOp_inP_iff_inPP L).mp (bpOp_subset_cOp ((bpOp_inP_iff_inBPP L).mpr h))

/-! ### Counting Hierarchy Monotonicity, `PH ⊆ CH ⊆ PSPACE`, and Upward Collapse -/

/-- Monotonicity of Counting Hierarchy levels: `C_k^P ⊆ C_{k+1}^P`. -/
theorem chLevel_succ {k : Nat} {L : Lang} (h : InCHLevel k L) : InCHLevel (k + 1) L :=
  ⟨L, h, inPWith_subset_inPPWith (self_inPWith L)⟩

/-- General monotonicity `k ≤ k' → C_k^P ⊆ C_{k'}^P`. -/
theorem chLevel_mono {k k' : Nat} (hle : k ≤ k') {L : Lang} (h : InCHLevel k L) :
    InCHLevel k' L := by
  induction hle with
  | refl => exact h
  | step _ ih => exact chLevel_succ ih

/-- `InP ⊆ InCH`. -/
theorem inP_subset_inCH {L : Lang} (h : InP L) : InCH L := ⟨0, h⟩

/-- `InPP ⊆ InCH`. -/
theorem inPP_subset_inCH {L : Lang} (h : InPP L) : InCH L :=
  ⟨1, (chLevel_one_iff_pp L).mpr h⟩

/-- `P^{PP} ⊆ C_2^P`. -/
theorem inPWith_pp_subset_chLevel2 {A L : Lang} (hA : InPP A) (hL : InPWith A L) :
    InCHLevel 2 L :=
  ⟨A, (chLevel_one_iff_pp A).mpr hA, inPWith_subset_inPPWith hL⟩

/-- Every level of the Polynomial Hierarchy sits inside the matching level of the Counting
Hierarchy: `Σ_k^P ⊆ C_k^P` (Wagner 1986; Torán 1991). -/
theorem phLevel_subset_chLevel : ∀ (k : Nat) (L : Lang), InPHLevel k L → InCHLevel k L
  | 0, _, h => h
  | k + 1, L, h =>
      existsOp_chLevel_subset k
        (existsOp_mono (fun A hA => by
          simpa using chLevel_compl_closed k (phLevel_subset_chLevel k (complLang A) hA)) L h)

/-- The entire Polynomial Hierarchy sits inside the Counting Hierarchy (`PH ⊆ CH`). -/
theorem ph_subset_ch {L : Lang} (h : InPH L) : InCH L := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, phLevel_subset_chLevel k L hk⟩

/-- Every level `C_k^P` of the Counting Hierarchy lies in `PSPACE` via nested tape-reusing
`SpaceProg.majWit` and `SpaceProg.oracleSim` evaluators. -/
theorem chLevel_subset_pspace : ∀ (k : Nat) (L : Lang), InCHLevel k L → InPSPACE L
  | 0, L, ⟨p, hp⟩ => ⟨.det p, hp⟩
  | k + 1, L, ⟨A, hA, M, m, hL⟩ => by
      obtain ⟨sA, hsA⟩ := chLevel_subset_pspace k A hA
      refine ⟨.majWit m (.oracleSim M sA), fun x => ?_⟩
      change decide (2 ^ m.eval x.length < 2 * (Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
          M.evalOracle (fun q => sA.eval q []) x (bitsOfFin (m.eval x.length) w) = true).card) = L x
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      have hfun : (fun q => sA.eval q []) = A := funext hsA
      have hcnt : (Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
          M.evalOracle (fun q => sA.eval q []) x (bitsOfFin (m.eval x.length) w) = true).card =
          accCountOracle M A m x := by
        unfold accCountOracle
        congr 1
        ext w
        simp [hfun]
      rw [hcnt]
      exact (hL x).symm

/-- The entire Counting Hierarchy lies inside `PSPACE` (`CH ⊆ PSPACE`). -/
theorem ch_subset_pspace {L : Lang} (h : InCH L) : InPSPACE L := by
  obtain ⟨k, hk⟩ := h
  exact chLevel_subset_pspace k L hk

/-- Concrete inclusion chain `P ⊆ NP ⊆ PP ⊆ CH ⊆ PSPACE` and `co-NP ∪ C_= P ∪ BPP ⊆ PP`. -/
theorem aw93_inclusion_lattice :
    (∀ L, InP L → InNP L) ∧
    (∀ L, InP L → InCoNP L) ∧
    (∀ L, InNP L → InPP L) ∧
    (∀ L, InCoNP L → InPP L) ∧
    (∀ L, InCeqP L → InPP L) ∧
    (∀ L, InBPP L → InPP L) ∧
    (∀ L, InPP L → InCH L) ∧
    (∀ L, InPH L → InCH L) ∧
    (∀ L, InCH L → InPSPACE L) :=
  ⟨fun _ => inP_subset_inNP,
   fun _ => inP_subset_inCoNP,
   fun _ => inNP_subset_inPP,
   fun _ => inCoNP_subset_inPP,
   fun _ => inCeqP_subset_inPP,
   fun _ => inBPP_subset_inPP,
   fun _ => inPP_subset_inCH,
   fun _ => ph_subset_ch,
   fun _ => ch_subset_pspace⟩

/-- Upward collapse law for the Counting Hierarchy (Wagner 1986; Torán 1991):
if `C_{k+1}^P ⊆ C_k^P`, then `C_j^P ⊆ C_k^P` for every `j ≥ k`, and hence `CH = C_k^P`. -/
theorem chLevel_collapse_upward (k : Nat)
    (hcol : ∀ L : Lang, InCHLevel (k + 1) L → InCHLevel k L) :
    (∀ j : Nat, k ≤ j → ∀ L : Lang, InCHLevel j L → InCHLevel k L) ∧
    (∀ L : Lang, InCH L ↔ InCHLevel k L) := by
  have hge : ∀ j : Nat, k ≤ j → ∀ L : Lang, InCHLevel j L → InCHLevel k L := by
    intro j hj
    induction hj with
    | refl => intro _ h; exact h
    | @step m hkm ih =>
        intro L ⟨A, hA, hL⟩
        exact hcol L ⟨A, ih A hA, hL⟩
  refine ⟨hge, fun L => ⟨?_, fun h => ⟨k, h⟩⟩⟩
  rintro ⟨j, hj⟩
  by_cases hkj : k ≤ j
  · exact hge j hkj L hj
  · exact chLevel_mono (by omega) hj

/-- General `PP^O` arbitrary-threshold helper: if `L x = true` iff `t(x) ≤ accCountOracle M O m x`
where `t(x)` is given as an MSB-first `(m.eval |x| + 1)`-bit word computed in `WordProg` from `x`,
then `L ∈ InPPWith O`. -/
theorem inPPWith_of_msb_threshold (O : Lang) (M : OracleWordProg) (m : PolyBound)
    (threshBit : WordProg) (L : Lang)
    (hL : ∀ x : Word,
      let K := m.eval x.length
      let tWord := List.ofFn fun k : Fin (K + 1) => threshBit.eval x [] [k.val]
      L x = true ↔ natOfBitsMSB tWord ≤ accCountOracle M O m x) :
    InPPWith O L := by
  have hCompl : InPPWith O (complLang L) := by
    let m' : PolyBound := (PolyBound.const 1).add m
    let checkGeT : WordProg :=
      .buildWit (m.mul (PolyBound.const 2)) (.mul (.const 2) (.poly m .inLen))
        (.ite (.neg (.le (.poly m .inLen) (.var 0)))
          (.witBit (.add (.add (.firstFalseWit (.const 0)) (.const 2)) (.var 0)))
          (.withEnv1 (.add (.sub (.var 0) (.poly m .inLen)) (.const 1))
            (.subSlice (.const 0) .inLen (.const 0) (.const 0) threshBit)))
        (WordProg.witGeMSB m (.const 0) (.poly m .inLen) (.poly m .inLen))
    let tTopBit : WordProg :=
      .withEnv1 (.const 0) (.subSlice (.const 0) .inLen (.const 0) (.const 0) threshBit)
    let tTailAnyTrue : WordProg :=
      WordProg.anyRange m (.poly m .inLen)
        (.withEnv1 (.add (.var 0) (.const 1))
          (.subSlice (.const 0) .inLen (.const 0) (.const 0) threshBit))
    let fin' : WordProg :=
      .ite (.conj tTopBit tTailAnyTrue)
        (.const true)
        (.ite (.witBit (.add (.firstFalseWit (.const 0)) (.const 1)))
          (.ite tTopBit (.const true) (.neg checkGeT))
          (.neg (WordProg.repackSubWitPair 1 m M.finalize)))
    let M' : OracleWordProg :=
      { queryCount := M.queryCount
        queryLen := M.queryLen
        queryInBounds := WordProg.repackSubWitPair 1 m M.queryInBounds
        queryBit := WordProg.repackSubWitPair 1 m M.queryBit
        finalize := fin' }
    refine ⟨M', m', fun x => ?_⟩
    set n := x.length
    set K := m.eval n
    set MM := m'.eval n
    have hMge : 1 + K ≤ MM := by
      have h1 := PolyBound.eval_add_ge (PolyBound.const 1) m n
      simp only [PolyBound.eval_const] at h1
      exact h1
    set tWord := List.ofFn fun k : Fin (K + 1) => threshBit.eval x [] [k.val]
    set tTail := List.ofFn fun j : Fin K => threshBit.eval x [] [j.val + 1]
    have htSplit : tWord = [threshBit.eval x [] [0]] ++ tTail := by
      apply List.ext_getElem
      · simp [tWord, tTail]
      · intro k _ _
        cases k with
        | zero => simp [tWord]
        | succ k' => simp [tWord, tTail]
    have htVal : natOfBitsMSB tWord =
        (if threshBit.eval x [] [0] then 2 ^ K else 0) + natOfBitsMSB tTail := by
      rw [htSplit, natOfBitsMSB_append]
      simp only [tTail, List.length_ofFn, natOfBitsMSB, List.reverse_singleton, natOfBits]
      cases threshBit.eval x [] [0] <;> simp
    have htTopEval : ∀ pw : Word, tTopBit.eval x pw [] = threshBit.eval x [] [0] := by
      intro pw; simp [tTopBit, WordProg.eval, NatExpr.eval]
    have htTailEval : ∀ pw : Word,
        tTailAnyTrue.eval x pw [] = true ↔ 0 < natOfBitsMSB tTail := by
      intro pw
      unfold tTailAnyTrue
      rw [WordProg.eval_anyRange]
      simp only [NatExpr.eval, WordProg.eval, List.getD_cons_zero, List.drop_zero,
        List.take_length, List.take_zero]
      have hKmono : K ≤ m.eval (x.length + pw.length) := m.eval_mono (Nat.le_add_right _ _)
      constructor
      · rintro ⟨j, _, hjK, htrue⟩
        by_contra h0
        have hnat0 : natOfBitsMSB tTail = 0 := by omega
        have hzero : tTail = List.replicate K false := by
          have hinv : ∀ {m : Nat} (w : Word) (hm : w.length = m) (h0 : natOfBitsMSB w = 0),
              w = List.replicate m false := by
            intro m w hm h0
            have h1 := bitsOfFinMSB_natOfBitsMSB w
            subst hm
            have hfin : (⟨natOfBitsMSB w, natOfBitsMSB_lt w⟩ : Fin (2 ^ w.length)) =
                ⟨0, Nat.two_pow_pos w.length⟩ := Fin.ext h0
            rw [hfin] at h1
            conv_lhs => rw [← h1]
            rw [bitsOfFinMSB, bitsOfFin_zero, List.reverse_replicate]
          exact hinv tTail (by simp [tTail]) hnat0
        have hget : tTail[j]'(by simp [tTail]; exact hjK) =
            (List.replicate K false)[j]'(by rw [List.length_replicate]; exact hjK) := by
          simp [hzero]
        simp [tTail, htrue] at hget
      · intro hpos
        by_contra hnone
        have hallF : ∀ j < K, threshBit.eval x [] [j + 1] = false := by
          intro j hjK
          cases hb : threshBit.eval x [] [j + 1] with
          | false => rfl
          | true => exact False.elim (hnone ⟨j, lt_of_lt_of_le hjK hKmono, hjK, hb⟩)
        have hzero : tTail = List.replicate K false := by
          apply List.ext_getElem
          · simp [tTail]
          · intro j hj1 _
            simp only [tTail, List.length_ofFn] at hj1
            simp [tTail, hallF j hj1]
        have hnat0 : natOfBitsMSB tTail = 0 := by
          rw [hzero]; unfold natOfBitsMSB
          have : (List.replicate K false).reverse = bitsOfFin K ⟨0, Nat.two_pow_pos K⟩ := by
            rw [List.reverse_replicate, bitsOfFin_zero]
          rw [this, natOfBits_bitsOfFin]
        omega
    have hCheckGe : ∀ (wFull ans : Word), 1 + K ≤ wFull.length →
        checkGeT.eval x (pairWord wFull ans) [] =
          decide (natOfBitsMSB tTail ≤ natOfBitsMSB ((wFull.drop 1).take K)) := by
      intro wFull ans hw
      unfold checkGeT
      simp only [WordProg.eval, NatExpr.eval, List.drop_zero, List.take_length, List.take_zero,
        List.getD_cons_zero]
      have h2K : 2 * K ≤ (m.mul (PolyBound.const 2)).eval
          (x.length + (pairWord wFull ans).length) := by
        rw [PolyBound.eval_mul_eq, PolyBound.eval_const]
        have hmono : K ≤ m.eval (x.length + (pairWord wFull ans).length) :=
          m.eval_mono (Nat.le_add_right x.length (pairWord wFull ans).length)
        omega
      have h2K_eq : min ((m.mul (PolyBound.const 2)).eval
          (x.length + (pairWord wFull ans).length)) (2 * K) = 2 * K :=
        Nat.min_eq_right h2K
      set L := min ((m.mul (PolyBound.const 2)).eval
          (x.length + (pairWord wFull ans).length)) (2 * K)
      set built : Word := List.ofFn fun k : Fin L =>
        if !decide (K ≤ k.val) then
          (pairWord wFull ans).getD (firstFalseIdx (pairWord wFull ans) + 2 + k.val) false
        else threshBit.eval x [] [k.val - K + 1]
      have hbuilt : built = (wFull.drop 1).take K ++ tTail := by
        apply List.ext_getElem
        · simp [built, tTail, h2K_eq]; omega
        · intro k _ _
          simp only [built, List.getElem_ofFn, firstFalseIdx_pairWord]
          by_cases hk : k < K
          · have hk' : ¬(K ≤ k) := by omega
            simp only [hk', decide_false, Bool.not_false, ↓reduceIte]
            rw [List.getElem_append_left (by simp; omega), getD_pairWord]
            have ha1 : ¬(wFull.length + 2 + k < wFull.length) := by omega
            have ha2 : wFull.length + 2 + k ≠ wFull.length := by omega
            have ha3 : wFull.length + 2 + k < 2 * wFull.length + 1 := by omega
            simp only [ha1, ha2, ha3, ↓reduceIte, List.getElem_take, List.getElem_drop]
            have hidx : wFull.length + 2 + k - (wFull.length + 1) = 1 + k := by omega
            rw [hidx]
            simp [List.getD_eq_getElem?_getD, show 1 + k < wFull.length by omega]
          · have hk' : K ≤ k := by omega
            simp only [hk', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_take, List.length_drop, show min K (wFull.length - 1) = K by omega,
              tTail, List.getElem_ofFn]
      change (WordProg.witGeMSB m (.const 0) (.poly m .inLen) (.poly m .inLen)).eval x built [] = _
      rw [Bool.eq_iff_iff, decide_eq_true_eq, WordProg.eval_witGeMSB]
      · simp only [NatExpr.eval, List.drop_zero, hbuilt]
        have hlen1 : ((wFull.drop 1).take K).length = K := by simp; omega
        have hleft : ((wFull.drop 1).take K ++ tTail).take K = (wFull.drop 1).take K := by
          rw [List.take_left' (by omega)]
        have hright : (((wFull.drop 1).take K ++ tTail).drop K).take K = tTail := by
          rw [List.drop_left' (by omega), List.take_of_length_le (by simp [tTail])]
        rw [hleft, hright]
      · simp only [NatExpr.eval]; exact m.eval_mono (Nat.le_add_right _ _)
      · simp only [NatExpr.eval, built, List.length_ofFn, h2K_eq]; change 0 + K ≤ 2 * K; omega
      · simp only [NatExpr.eval, built, List.length_ofFn, h2K_eq]; change K + K ≤ 2 * K; omega
    have hEval : ∀ (wFull : Word), wFull.length = MM →
        M'.evalOracle O x wFull =
          if threshBit.eval x [] [0] = true ∧ 0 < natOfBitsMSB tTail then true
          else if wFull.take 1 = [true] then
            if threshBit.eval x [] [0] = true then true
            else !decide (natOfBitsMSB tTail ≤ natOfBitsMSB ((wFull.drop 1).take K))
          else !M.evalOracle O x ((wFull.drop 1).take K) := by
      intro wFull hwLen
      have hw : 1 + K ≤ wFull.length := by omega
      unfold OracleWordProg.evalOracle
      rw [evalAnswers_repackSubWit M 1 m fin' O x wFull hw]
      set ans := M.evalAnswers O x ((wFull.drop 1).take K)
      change fin'.eval x (pairWord wFull ans) [] = _
      simp only [fin', WordProg.eval, NatExpr.eval, List.drop_zero, firstFalseIdx_pairWord,
        htTopEval]
      have hbit0 : (pairWord wFull ans).getD (wFull.length + 1) false = wFull.getD 0 false := by
        rw [getD_pairWord]
        have h1 : ¬(wFull.length + 1 < wFull.length) := by omega
        have h3 : wFull.length + 1 < 2 * wFull.length + 1 := by omega
        simp [h1, h3]
      have htake1 : wFull.take 1 = [wFull.getD 0 false] := by
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 _
          have hi0 : i = 0 := by simp at hi1; omega
          subst hi0
          simp [List.getD_eq_getElem?_getD, show 0 < wFull.length by omega]
      rw [hbit0, htake1, hCheckGe wFull ans hw,
        WordProg.eval_repackSubWitPair 1 m M.finalize x wFull ans [] hw]
      by_cases hgt : threshBit.eval x [] [0] = true ∧ 0 < natOfBitsMSB tTail
      · have ht1 : tTailAnyTrue.eval x (pairWord wFull ans) [] = true :=
          (htTailEval _).mpr hgt.2
        simp [hgt.1, hgt.2, ht1]
      · have hcond :
            (threshBit.eval x [] [0] && tTailAnyTrue.eval x (pairWord wFull ans) []) = false := by
          cases hb : threshBit.eval x [] [0] with
          | false => simp
          | true =>
              cases ht : tTailAnyTrue.eval x (pairWord wFull ans) [] with
              | false => simp
              | true => exact False.elim (hgt ⟨hb, (htTailEval _).mp ht⟩)
        simp only [hgt, ↓reduceIte, hcond, Bool.false_eq_true]
        cases wFull.getD 0 false <;> cases threshBit.eval x [] [0] <;> rfl
    set P : Word → Word → Bool := fun s u =>
      if threshBit.eval x [] [0] = true ∧ 0 < natOfBitsMSB tTail then true
      else if s = [true] then
        if threshBit.eval x [] [0] = true then true
        else !decide (natOfBitsMSB tTail ≤ natOfBitsMSB u)
      else !M.evalOracle O x u
    have hcard : accCountOracle M' O m' x =
        (∑ s : Fin 2, ∑ u : Fin (2 ^ K),
          if P (bitsOfFin 1 s) (bitsOfFin K u) = true then 1 else 0) * 2 ^ (MM - (1 + K)) := by
      unfold accCountOracle
      have hcongr : (Finset.univ.filter fun w : Fin (2 ^ MM) =>
          M'.evalOracle O x (bitsOfFin MM w) = true) =
          (Finset.univ.filter fun w : Fin (2 ^ MM) =>
            P ((bitsOfFin MM w).take 1) (((bitsOfFin MM w).drop 1).take K) = true) := by
        refine Finset.filter_congr fun w _ => ?_
        rw [hEval (bitsOfFin MM w) (bitsOfFin_length MM w)]
      rw [hcongr]
      exact card_filter_split_pad hMge P
    have hleC : accCountOracle M O m x ≤ 2 ^ K := by
      unfold accCountOracle
      calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (2 ^ K))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ K := by simp
    have hnegCount : (∑ u : Fin (2 ^ K),
        if (!M.evalOracle O x (bitsOfFin K u)) = true then 1 else 0) =
        2 ^ K - accCountOracle M O m x := by
      rw [← Finset.card_filter]
      exact card_filter_bool_not fun u => M.evalOracle O x (bitsOfFin K u)
    have hltCount : (∑ u : Fin (2 ^ K),
        if (!decide (natOfBitsMSB tTail ≤ natOfBitsMSB (bitsOfFin K u))) = true then 1 else 0) =
        natOfBitsMSB tTail := by
      rw [← Finset.card_filter]
      let eRev : Fin (2 ^ K) ≃ Fin (2 ^ K) :=
        { toFun := fun u => ⟨natOfBitsMSB (bitsOfFin K u), by
            have := natOfBitsMSB_lt (bitsOfFin K u); simpa using this⟩
          invFun := fun v => ⟨natOfBits (bitsOfFinMSB K v), by
            have := natOfBits_lt (bitsOfFinMSB K v); simpa using this⟩
          left_inv := fun u => by
            apply Fin.ext
            have hinv : ∀ {m : Nat} (w : Word) (hm : w.length = m),
                bitsOfFinMSB m ⟨natOfBitsMSB w, hm ▸ natOfBitsMSB_lt w⟩ = w := by
              intro m w hm; subst hm; exact bitsOfFinMSB_natOfBitsMSB w
            have h2 := hinv (bitsOfFin K u) (bitsOfFin_length K u)
            have h3 := congrArg natOfBits h2
            simpa using h3
          right_inv := fun v => by
            apply Fin.ext
            have hinv : ∀ {m : Nat} (w : Word) (hm : w.length = m),
                bitsOfFin m ⟨natOfBits w, hm ▸ natOfBits_lt w⟩ = w := by
              intro m w hm; subst hm; exact bitsOfFin_natOfBits w
            have h2 := hinv (bitsOfFinMSB K v) (bitsOfFinMSB_length K v)
            have h3 := congrArg natOfBitsMSB h2
            simpa using h3 }
      have hbij : (Finset.univ.filter fun u : Fin (2 ^ K) =>
          (!decide (natOfBitsMSB tTail ≤ natOfBitsMSB (bitsOfFin K u))) = true).card =
          (Finset.univ.filter fun v : Fin (2 ^ K) => v.val < natOfBitsMSB tTail).card := by
        refine Finset.card_bij (fun u _ => eRev u) (fun u hu => ?_)
          (fun _ _ _ _ h => eRev.injective h)
          (fun v hv => ⟨eRev.symm v, ?_, eRev.apply_symm_apply v⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
            decide_eq_false_iff_not, not_le] at hu ⊢
          exact hu
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
            decide_eq_false_iff_not, not_le] at hv ⊢
          have hval : (eRev (eRev.symm v)).val = v.val := by rw [eRev.apply_symm_apply]
          rw [← hval] at hv
          exact hv
      rw [hbij]
      have hltT : natOfBitsMSB tTail < 2 ^ K := by
        have := natOfBitsMSB_lt tTail; simpa [tTail] using this
      have hcardFin : (Finset.univ.filter fun v : Fin (2 ^ K) => v.val < natOfBitsMSB tTail).card =
          (Finset.range (natOfBitsMSB tTail)).card := by
        refine Finset.card_bij (fun v _ => v.val) (fun v hv => ?_)
          (fun _ _ _ _ h => Fin.ext h) (fun k hk => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact Finset.mem_range.mpr hv
        · have hklt : k < natOfBitsMSB tTail := Finset.mem_range.mp hk
          exact ⟨⟨k, lt_trans hklt hltT⟩, by simp [hklt], rfl⟩
      rw [hcardFin, Finset.card_range]
    have hMM : 2 ^ MM = (2 * 2 ^ K) * 2 ^ (MM - (1 + K)) := by
      have hsplit : MM = 1 + K + (MM - (1 + K)) := by omega
      conv_lhs => rw [hsplit, pow_add, pow_add, pow_one]
    have hcompl : complLang L x = true ↔ ¬(L x = true) := by simp [complLang]
    have hLx := hL x
    dsimp only at hLx
    rw [hcompl, hLx, hcard, hMM, strict_maj_mul_pad_iff (Nat.two_pow_pos _)]
    have hb0 : bitsOfFin 1 ⟨0, by decide⟩ = [false] := by decide
    have hb1 : bitsOfFin 1 ⟨1, by decide⟩ = [true] := by decide
    rw [Fin.sum_univ_two]
    change ¬(natOfBitsMSB tWord ≤ accCountOracle M O m x) ↔
      2 * 2 ^ K <
        2 * ((∑ u : Fin (2 ^ K),
            if P (bitsOfFin 1 ⟨0, by decide⟩) (bitsOfFin K u) = true then 1 else 0) +
          (∑ u : Fin (2 ^ K),
            if P (bitsOfFin 1 ⟨1, by decide⟩) (bitsOfFin K u) = true then 1 else 0))
    rw [hb0, hb1, htVal]
    cases htop : threshBit.eval x [] [0] with
    | false =>
        simp only [P, htop, Bool.false_eq_true, false_and, ↓reduceIte, zero_add,
          List.cons.injEq, and_true, hnegCount, hltCount]
        omega
    | true =>
        by_cases htailPos : 0 < natOfBitsMSB tTail
        · simp only [P, htop, htailPos, and_self, ↓reduceIte, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one]
          have hpos2K := Nat.two_pow_pos K
          omega
        · have htail0 : natOfBitsMSB tTail = 0 := by omega
          simp only [P, htop, htail0, Nat.not_lt_zero, and_false, ↓reduceIte, Nat.add_zero,
            List.cons.injEq, Bool.false_eq_true, and_true, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one, hnegCount]
          have hpos2K := Nat.two_pow_pos K
          omega
  simpa using ppWith_compl_closed hCompl

end PNP.AW93CountingOperatorAndCHCore

