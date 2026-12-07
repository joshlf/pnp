/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Clocked Oracle Program Model for Relativized Probabilistic Complexity (Rackoff 1982)

This module builds the concrete, syntactic, clocked oracle machine model for Charles Rackoff,
*"Relativized Questions Involving Probabilistic Algorithms"*, *Journal of the ACM*
**29**(1):261–268 (1982), `doi:10.1145/322290.322306` (preliminary version in *10th ACM STOC*,
1978, pp. 338–342, `doi:10.1145/800133.804363`).

## Main Contents

1. **Words, Oracles, Polynomial Bounds, and Coin-Space Bijections (Section 1):**
   - Binary words `Word := List Bool`, oracles `Oracle := Word → Bool`, languages
     `Lang := Word → Bool`, unary words `unaryWord n`, self-delimiting pairing `pairWord` /
     `fstWord` / `sndWord`, and least-significant-bit encoding `finToWord` / `wordToNat`.
   - Explicit polynomial bounds `PolyBound` (`coeff * n ^ deg + const`), closed under sum,
     product, scalar multiplication, and composition, with constructive exponential-dominance
     witnesses.
   - Exact product-space coin bijections `pairCoinsEquiv`, `splitCoinsEquiv`, lower-bit
     projection `truncCoins`, and involutive bitwise XOR `xorFin` on `Fin (2 ^ m)`.
2. **Concrete Syntactic Clocked Oracle Programs (Section 2):**
   - Finite two-stack oracle instructions (`OracleInstr`) embedded inside a structured syntactic
     AST (`WordExpr`, `OracleProg`) with explicit query-budget and query-length clocking.
   - Exact query-count bound (`evalProg_query_count_le`), query-length bound
     (`evalProg_query_length_le`), oracle-locality (`evalProg_congr_on_trace`), and exact
     computable surjections (`enumOracleMach`, `enumDetOracleMach`, `enumProbOracleMach`,
     `enumNPOracleMach`).
3. **Relativized Classes `P^A`, `ZPP^A`, `RP^A`, `coRP^A`, `BPP^A`, `NP^A`, `PSPACE^A` (Section 3):**
   - Concrete machine wrappers `OracleMach`, `DetOracleMach`, `ProbOracleMach`, `NPOracleMach`,
     and polynomial-space oracle machines `PSPACEOracleMach` with explicit `spaceUsed`.
   - Universal relativized inclusion chain for every oracle `A`:
     `InPRel A ⊆ InZPPRel A ⊆ InRPRel A ⊆ InNPRel A`, `InRPRel A ⊆ InBPPRel A`,
     `InNPRel A ⊆ InPSPACERel A`, and `InBPPRel A ⊆ InPSPACERel A`.
4. **Error Amplification and Relativized `P^A = NP^A` Collapse (Section 4):**
   - Exact one-sided `OR`-amplification (`rack82_rp_amplification` driving `1/2` to `1 - 2^{-k}`
     and `rack82_rp_poly_amplification` driving `1 / q(|x|)` to `1/2`, both with zero false
     positives).
   - Purely rational MGF Chernoff majority amplification for `BPP^A`, the finite-hypercube
     Sipser–Lautemann shift-covering lemma, and the unconditional collapse theorem
     `rack82_p_eq_np_implies_all_collapse`: `P^A = NP^A → P^A = ZPP^A = RP^A = coRP^A = BPP^A = NP^A`.
-/

set_option autoImplicit false

namespace PNP.Rack82RelativizedRPModelCore

open scoped BigOperators

/-! ## Section 1: Words, Oracles, Polynomial Bounds, and Coin-Space Bijections -/

/-- Binary words over `{false, true}`. -/
abbrev Word := List Bool

/-- An oracle is a total Boolean predicate on binary words. -/
abbrev Oracle := Word → Bool

/-- A decision language is a total Boolean predicate on binary words. -/
abbrev Lang := Word → Bool

/-- Pointwise Boolean complement of a language. -/
def compLang (L : Lang) : Lang := fun x => !L x

/-- Complementing a language twice recovers the original language. -/
@[simp] theorem compLang_compLang (L : Lang) : compLang (compLang L) = L := by
  funext x
  simp [compLang]

/-- The canonical unary word `1^n` of length `n`. -/
def unaryWord (n : Nat) : Word := List.replicate n true

/-- Length of `unaryWord n`. -/
@[simp] theorem unaryWord_length (n : Nat) : (unaryWord n).length = n :=
  List.length_replicate

/-- Decidable test checking whether every bit of `x` is `true` (i.e., `x = 1^|x|`). -/
def isUnary (x : Word) : Bool := x.all id

/-- `isUnary x = true` iff `x = unaryWord x.length`. -/
theorem isUnary_iff_eq_unaryWord (x : Word) :
    isUnary x = true ↔ x = unaryWord x.length := by
  induction x with
  | nil => simp [isUnary, unaryWord]
  | cons b bs ih =>
      cases b
      · simp [isUnary, unaryWord, List.replicate_succ]
      · simp only [isUnary, List.all_cons, id_eq, Bool.true_and, List.length_cons,
          unaryWord, List.replicate_succ, List.cons.injEq, true_and]
        exact ih

/-- Self-delimiting bit-doubling encoding: each bit `b` becomes `[b, b]`, terminated by
`[false, true]`. -/
def selfDelim : Word → Word
  | [] => [false, true]
  | b :: bs => b :: b :: selfDelim bs

/-- Exact length of `selfDelim w`. -/
@[simp] theorem selfDelim_length (w : Word) : (selfDelim w).length = 2 * w.length + 2 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [selfDelim, List.length_cons, ih]
      omega

/-- Decode the first self-delimiting word and return `(first, remainder)`. -/
def decodeSelfDelim : Word → Word × Word
  | false :: true :: rest => ([], rest)
  | b :: _ :: rest =>
      let (w, tail) := decodeSelfDelim rest
      (b :: w, tail)
  | rest => ([], rest)

/-- `decodeSelfDelim` recovers `(w, rest)` from `selfDelim w ++ rest`. -/
theorem decodeSelfDelim_append (w rest : Word) :
    decodeSelfDelim (selfDelim w ++ rest) = (w, rest) := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b <;> simp [selfDelim, decodeSelfDelim, ih]

/-- Prefix-free pairing of two binary words. -/
def pairWord (u v : Word) : Word := selfDelim u ++ v

/-- First projection of `pairWord`. -/
def fstWord (z : Word) : Word := (decodeSelfDelim z).1

/-- Second projection of `pairWord`. -/
def sndWord (z : Word) : Word := (decodeSelfDelim z).2

/-- Length of `pairWord u v`. -/
@[simp] theorem pairWord_length (u v : Word) :
    (pairWord u v).length = 2 * u.length + 2 + v.length := by
  simp [pairWord]

/-- `fstWord (pairWord u v) = u`. -/
@[simp] theorem fstWord_pairWord (u v : Word) : fstWord (pairWord u v) = u := by
  simp [fstWord, pairWord, decodeSelfDelim_append]

/-- `sndWord (pairWord u v) = v`. -/
@[simp] theorem sndWord_pairWord (u v : Word) : sndWord (pairWord u v) = v := by
  simp [sndWord, pairWord, decodeSelfDelim_append]

/-- `pairWord` is injective. -/
theorem pairWord_inj {u₁ v₁ u₂ v₂ : Word} (h : pairWord u₁ v₁ = pairWord u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have h1 := congrArg fstWord h
  have h2 := congrArg sndWord h
  simp only [fstWord_pairWord, sndWord_pairWord] at h1 h2
  exact ⟨h1, h2⟩

/-- Bitwise XOR of two words of equal length (truncating to the shorter length if they differ). -/
def wordXor : Word → Word → Word
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => xor a b :: wordXor as bs

/-- Length of `wordXor u v` is `min u.length v.length`. -/
@[simp] theorem wordXor_length (u v : Word) :
    (wordXor u v).length = min u.length v.length := by
  induction u generalizing v with
  | nil => simp [wordXor]
  | cons a as ih =>
      cases v with
      | nil => simp [wordXor]
      | cons b bs =>
          simp only [wordXor, List.length_cons, ih]
          omega

/-- Convert `Fin (2 ^ m)` into its canonical `m`-bit word (least significant bit first). -/
def finToWord : ∀ (m : Nat), Fin (2 ^ m) → Word
  | 0, _ => []
  | m + 1, r =>
      (r.val % 2 == 1) :: finToWord m ⟨r.val / 2, by
        have h : r.val < 2 ^ m * 2 := by simpa [Nat.pow_succ] using r.isLt
        omega⟩

/-- Length of `finToWord m r` is exactly `m`. -/
@[simp] theorem finToWord_length : ∀ (m : Nat) (r : Fin (2 ^ m)), (finToWord m r).length = m
  | 0, _ => rfl
  | m + 1, r => by simp [finToWord, finToWord_length m]

/-- Interpret a bitstring as a natural number (least significant bit first). -/
def wordToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * wordToNat bs

/-- `wordToNat w < 2 ^ w.length`. -/
theorem wordToNat_lt (w : Word) : wordToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [wordToNat]
  | cons b bs ih =>
      simp only [wordToNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Convert a length-`m` word `w` into `Fin (2 ^ m)`. -/
def wordToFin {m : Nat} (w : Word) (hw : w.length = m) : Fin (2 ^ m) :=
  ⟨wordToNat w, hw ▸ wordToNat_lt w⟩

/-- `wordToNat (finToWord m r) = r.val`. -/
theorem wordToNat_finToWord : ∀ (m : Nat) (r : Fin (2 ^ m)), wordToNat (finToWord m r) = r.val
  | 0, r => by
      have hr : r.val = 0 := by have := r.isLt; simp at this; omega
      rw [hr]
      rfl
  | m + 1, r => by
      simp only [finToWord, wordToNat, wordToNat_finToWord m]
      rcases Nat.mod_two_eq_zero_or_one r.val with h | h <;> simp [h] <;> omega

/-- `finToWord m` is injective. -/
theorem finToWord_injective {m : Nat} {r₁ r₂ : Fin (2 ^ m)}
    (h : finToWord m r₁ = finToWord m r₂) : r₁ = r₂ := by
  ext
  have h1 := congrArg wordToNat h
  rw [wordToNat_finToWord, wordToNat_finToWord] at h1
  exact h1

/-- `finToWord m (wordToFin w hw) = w`. -/
theorem finToWord_wordToFin : ∀ {m : Nat} (w : Word) (hw : w.length = m),
    finToWord m (wordToFin w hw) = w
  | 0, [], _ => rfl
  | 0, _ :: _, hw => by simp at hw
  | m + 1, [], hw => by simp at hw
  | m + 1, b :: bs, hw => by
      have hbs : bs.length = m := by simp at hw; omega
      simp only [finToWord, wordToFin, wordToNat]
      have hbit : (((if b then 1 else 0) + 2 * wordToNat bs) % 2 == 1) = b := by
        cases b <;> simp [Nat.add_mul_mod_self_left]
      have hdiv : ((if b then 1 else 0) + 2 * wordToNat bs) / 2 = wordToNat bs := by
        cases b
        · simp
        · simp; omega
      rw [hbit]
      congr 1
      have hlt : ((if b then 1 else 0) + 2 * wordToNat bs) / 2 < 2 ^ m := by
        rw [hdiv]
        simpa [hbs] using wordToNat_lt bs
      have hfin : (⟨((if b then 1 else 0) + 2 * wordToNat bs) / 2, hlt⟩ : Fin (2 ^ m)) =
          wordToFin bs hbs := by
        ext; exact hdiv
      exact (congrArg (finToWord m) hfin).trans (finToWord_wordToFin bs hbs)

/-- `wordToNat` on concatenated words. -/
theorem wordToNat_append (u v : Word) :
    wordToNat (u ++ v) = wordToNat u + 2 ^ u.length * wordToNat v := by
  induction u with
  | nil => simp [wordToNat]
  | cons b bs ih =>
      simp only [List.cons_append, wordToNat, List.length_cons, Nat.pow_succ, ih]
      ring

/-- Bitwise XOR on `Fin (2 ^ m)` via `finToWord` / `wordToFin`. -/
def xorFin {m : Nat} (a b : Fin (2 ^ m)) : Fin (2 ^ m) :=
  wordToFin (wordXor (finToWord m a) (finToWord m b)) (by simp)

/-- `finToWord m (xorFin a b) = wordXor (finToWord m a) (finToWord m b)`. -/
@[simp] theorem finToWord_xorFin {m : Nat} (a b : Fin (2 ^ m)) :
    finToWord m (xorFin a b) = wordXor (finToWord m a) (finToWord m b) :=
  finToWord_wordToFin _ _

/-- Bitwise `wordXor` is involutive on words of equal length. -/
theorem wordXor_self_right : ∀ (u v : Word), u.length = v.length → wordXor (wordXor u v) v = u
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      have hbs : as.length = bs.length := by simp at h; omega
      simp only [wordXor, wordXor_self_right as bs hbs]
      cases a <;> cases b <;> rfl

/-- `xorFin` is involutive in its second argument: `(a ⊕ b) ⊕ b = a`. -/
@[simp] theorem xorFin_cancel_right {m : Nat} (a b : Fin (2 ^ m)) :
    xorFin (xorFin a b) b = a := by
  apply finToWord_injective
  simp only [finToWord_xorFin]
  exact wordXor_self_right (finToWord m a) (finToWord m b) (by simp)

/-- `xorFin` is commutative. -/
theorem xorFin_comm {m : Nat} (a b : Fin (2 ^ m)) : xorFin a b = xorFin b a := by
  apply finToWord_injective
  simp only [finToWord_xorFin]
  have hcomm : ∀ (u v : Word), wordXor u v = wordXor v u := by
    intro u v
    induction u generalizing v with
    | nil => cases v <;> rfl
    | cons x xs ih =>
        cases v with
        | nil => rfl
        | cons y ys =>
            simp only [wordXor, ih ys]
            cases x <;> cases y <;> rfl
  exact hcomm _ _

/-- `xorFin · s` is a bijection on `Fin (2 ^ m)`. -/
def xorFinEquiv {m : Nat} (s : Fin (2 ^ m)) : Fin (2 ^ m) ≃ Fin (2 ^ m) where
  toFun a := xorFin a s
  invFun a := xorFin a s
  left_inv a := xorFin_cancel_right a s
  right_inv a := xorFin_cancel_right a s

/-- Explicit polynomial bound `coeff * n ^ deg + const`. -/
structure PolyBound where
  -- Leading coefficient.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  -- Additive constant term.
  const : Nat
  deriving DecidableEq, Repr

/-- Evaluate a `PolyBound` at `n`: `coeff * n ^ deg + const`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * n ^ p.deg + p.const

/-- Constant polynomial `c`. -/
def PolyBound.ofConst (c : Nat) : PolyBound := ⟨0, 0, c⟩

/-- Identity polynomial `n`. -/
def PolyBound.id : PolyBound := ⟨1, 1, 0⟩

/-- Linear polynomial `a * n + b`. -/
def PolyBound.linear (a b : Nat) : PolyBound := ⟨a, 1, b⟩

/-- Add a constant `k` to a `PolyBound`. -/
def PolyBound.addConst (p : PolyBound) (k : Nat) : PolyBound :=
  ⟨p.coeff, p.deg, p.const + k⟩

/-- Scalar multiple `k * p`. -/
def PolyBound.scale (k : Nat) (p : PolyBound) : PolyBound :=
  ⟨k * p.coeff, p.deg, k * p.const⟩

/-- Sum-dominating polynomial bound: `p.eval n + q.eval n ≤ (p.add q).eval n`. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg, p.coeff + q.coeff + p.const + q.const⟩

/-- Product-dominating polynomial bound: `p.eval n * q.eval n ≤ (p.mul q).eval n`. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨(p.coeff + p.const) * (q.coeff + q.const), p.deg + q.deg,
    (p.coeff + p.const) * (q.coeff + q.const)⟩

/-- Exact product when `p` is a constant `k`: `k * q.eval n = (q.scale k).eval n`. -/
@[simp] theorem PolyBound.eval_scale (k : Nat) (p : PolyBound) (n : Nat) :
    (p.scale k).eval n = k * p.eval n := by
  simp only [PolyBound.scale, PolyBound.eval]
  ring

/-- Evaluation of `PolyBound.ofConst`. -/
@[simp] theorem PolyBound.eval_ofConst (c n : Nat) : (PolyBound.ofConst c).eval n = c := by
  simp [PolyBound.ofConst, PolyBound.eval]

/-- Evaluation of `PolyBound.id`. -/
@[simp] theorem PolyBound.eval_id (n : Nat) : PolyBound.id.eval n = n := by
  simp [PolyBound.id, PolyBound.eval]

/-- Evaluation of `PolyBound.linear`. -/
@[simp] theorem PolyBound.eval_linear (a b n : Nat) :
    (PolyBound.linear a b).eval n = a * n + b := by
  simp [PolyBound.linear, PolyBound.eval]

/-- Evaluation of `PolyBound.addConst`. -/
@[simp] theorem PolyBound.eval_addConst (p : PolyBound) (k n : Nat) :
    (p.addConst k).eval n = p.eval n + k := by
  simp only [PolyBound.addConst, PolyBound.eval]
  omega

/-- `PolyBound.eval` is monotone in `n`. -/
theorem PolyBound.eval_mono (p : PolyBound) {n m : Nat} (h : n ≤ m) :
    p.eval n ≤ p.eval m := by
  unfold PolyBound.eval
  exact Nat.add_le_add_right (Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left h p.deg)) p.const

/-- `PolyBound.add` dominates the sum of its operands for all `n`. -/
theorem PolyBound.le_eval_add (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.add PolyBound.eval
  dsimp only
  cases n with
  | zero =>
      have h1 : 0 ^ p.deg ≤ 1 := by cases p.deg <;> simp
      have h2 : 0 ^ q.deg ≤ 1 := by cases q.deg <;> simp
      have hp : p.coeff * 0 ^ p.deg ≤ p.coeff := by simpa using Nat.mul_le_mul_left p.coeff h1
      have hq : q.coeff * 0 ^ q.deg ≤ q.coeff := by simpa using Nat.mul_le_mul_left q.coeff h2
      omega
  | succ m =>
      have hpos : 1 ≤ m + 1 := Nat.succ_pos m
      have h1 : (m + 1) ^ p.deg ≤ (m + 1) ^ max p.deg q.deg :=
        Nat.pow_le_pow_right hpos (Nat.le_max_left _ _)
      have h2 : (m + 1) ^ q.deg ≤ (m + 1) ^ max p.deg q.deg :=
        Nat.pow_le_pow_right hpos (Nat.le_max_right _ _)
      have hp : p.coeff * (m + 1) ^ p.deg ≤ p.coeff * (m + 1) ^ max p.deg q.deg :=
        Nat.mul_le_mul_left p.coeff h1
      have hq : q.coeff * (m + 1) ^ q.deg ≤ q.coeff * (m + 1) ^ max p.deg q.deg :=
        Nat.mul_le_mul_left q.coeff h2
      have hadd : (p.coeff + q.coeff) * (m + 1) ^ max p.deg q.deg =
          p.coeff * (m + 1) ^ max p.deg q.deg + q.coeff * (m + 1) ^ max p.deg q.deg :=
        Nat.add_mul _ _ _
      omega

/-- `PolyBound.mul` dominates the product of its operands for all `n`. -/
theorem PolyBound.le_eval_mul (p q : PolyBound) (n : Nat) :
    p.eval n * q.eval n ≤ (p.mul q).eval n := by
  unfold PolyBound.mul PolyBound.eval
  cases n with
  | zero =>
      have h1 : 0 ^ p.deg ≤ 1 := by cases p.deg <;> simp
      have h2 : 0 ^ q.deg ≤ 1 := by cases q.deg <;> simp
      have hp : p.coeff * 0 ^ p.deg + p.const ≤ p.coeff + p.const := by
        have := Nat.mul_le_mul_left p.coeff h1; simp at this; omega
      have hq : q.coeff * 0 ^ q.deg + q.const ≤ q.coeff + q.const := by
        have := Nat.mul_le_mul_left q.coeff h2; simp at this; omega
      exact le_trans (Nat.mul_le_mul hp hq) (Nat.le_add_left _ _)
  | succ m =>
      have h1 : 1 ≤ (m + 1) ^ p.deg := Nat.one_le_pow _ _ (Nat.succ_pos m)
      have h2 : 1 ≤ (m + 1) ^ q.deg := Nat.one_le_pow _ _ (Nat.succ_pos m)
      have hp : p.coeff * (m + 1) ^ p.deg + p.const ≤ (p.coeff + p.const) * (m + 1) ^ p.deg := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left p.const h1) _
      have hq : q.coeff * (m + 1) ^ q.deg + q.const ≤ (q.coeff + q.const) * (m + 1) ^ q.deg := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left q.const h2) _
      have hmul := Nat.mul_le_mul hp hq
      have hrw : (p.coeff + p.const) * (m + 1) ^ p.deg * ((q.coeff + q.const) * (m + 1) ^ q.deg) =
          (p.coeff + p.const) * (q.coeff + q.const) * (m + 1) ^ (p.deg + q.deg) := by
        rw [Nat.pow_add]; ring
      rw [hrw] at hmul
      exact le_trans hmul (Nat.le_add_right _ _)

/-- Composition-dominating polynomial bound: `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + q.const) ^ p.deg, p.deg * q.deg,
    p.coeff * (q.coeff + q.const) ^ p.deg + p.const⟩

/-- `PolyBound.comp` dominates `p.eval (q.eval n)` for every `n`. -/
theorem PolyBound.le_eval_comp (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.comp PolyBound.eval
  dsimp only
  cases n with
  | zero =>
      have hq0 : 0 ^ q.deg ≤ 1 := by cases q.deg <;> simp
      have hq : q.coeff * 0 ^ q.deg + q.const ≤ q.coeff + q.const := by
        have := Nat.mul_le_mul_left q.coeff hq0; simp at this; omega
      have hpow : (q.coeff * 0 ^ q.deg + q.const) ^ p.deg ≤ (q.coeff + q.const) ^ p.deg :=
        Nat.pow_le_pow_left hq p.deg
      have hmul := Nat.mul_le_mul_left p.coeff hpow
      omega
  | succ m =>
      have h1 : 1 ≤ (m + 1) ^ q.deg := Nat.one_le_pow _ _ (Nat.succ_pos m)
      have hq : q.coeff * (m + 1) ^ q.deg + q.const ≤ (q.coeff + q.const) * (m + 1) ^ q.deg := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left q.const h1) _
      have hpow : (q.coeff * (m + 1) ^ q.deg + q.const) ^ p.deg ≤
          ((q.coeff + q.const) * (m + 1) ^ q.deg) ^ p.deg :=
        Nat.pow_le_pow_left hq p.deg
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm q.deg p.deg] at hpow
      have hmul : p.coeff * (q.coeff * (m + 1) ^ q.deg + q.const) ^ p.deg ≤
          p.coeff * (q.coeff + q.const) ^ p.deg * (m + 1) ^ (p.deg * q.deg) := by
        calc _ ≤ p.coeff * ((q.coeff + q.const) ^ p.deg * (m + 1) ^ (p.deg * q.deg)) :=
              Nat.mul_le_mul_left p.coeff hpow
          _ = _ := by ring
      omega

/-- Exact power-of-two ceiling strictly above `m`: `2 ^ (Nat.log2 m + 1)`. -/
def nextPow2 (m : Nat) : Nat := 2 ^ (Nat.log2 m + 1)

/-- `m < nextPow2 m` for all `m`. -/
theorem lt_nextPow2 (m : Nat) : m < nextPow2 m := by
  unfold nextPow2
  exact Nat.lt_log2_self

/-- `nextPow2 m ≤ 2 * m + 2` for all `m`. -/
theorem nextPow2_le (m : Nat) : nextPow2 m ≤ 2 * m + 2 := by
  unfold nextPow2
  cases m with
  | zero => decide
  | succ k =>
      have h : 2 ^ Nat.log2 (k + 1) ≤ k + 1 := Nat.log2_self_le (Nat.succ_ne_zero k)
      rw [Nat.pow_succ]
      omega

/-- `nextPow2 m` is always even (`≥ 2`). -/
theorem nextPow2_even (m : Nat) : nextPow2 m % 2 = 0 := by
  unfold nextPow2
  rw [Nat.pow_succ]
  omega

/-- Pair two coin indices in `Fin (2 ^ m)` and `Fin (2 ^ n)` into `Fin (2 ^ (m + n))`. -/
def pairCoins (m n : Nat) (a : Fin (2 ^ m)) (b : Fin (2 ^ n)) : Fin (2 ^ (m + n)) :=
  ⟨a.val + 2 ^ m * b.val, by
    rw [Nat.pow_add]
    have ha := a.isLt
    have hb := b.isLt
    have hmul : 2 ^ m * (b.val + 1) ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_left _ hb
    linarith⟩

/-- Unpair a coin index in `Fin (2 ^ (m + n))` into `Fin (2 ^ m) × Fin (2 ^ n)`. -/
def unpairCoins (m n : Nat) (r : Fin (2 ^ (m + n))) : Fin (2 ^ m) × Fin (2 ^ n) :=
  (⟨r.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩,
   ⟨r.val / 2 ^ m, by
     have h : r.val < 2 ^ m * 2 ^ n := by simpa [Nat.pow_add] using r.isLt
     exact Nat.div_lt_of_lt_mul h⟩)

/-- Exact equivalence `Fin (2 ^ (m + n)) ≃ Fin (2 ^ m) × Fin (2 ^ n)`. -/
def pairCoinsEquiv (m n : Nat) : Fin (2 ^ (m + n)) ≃ Fin (2 ^ m) × Fin (2 ^ n) where
  toFun := unpairCoins m n
  invFun p := pairCoins m n p.1 p.2
  left_inv r := by
    ext
    simp [pairCoins, unpairCoins, Nat.mod_add_div]
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext
    · simp [pairCoins, unpairCoins, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
    · simp only [pairCoins, unpairCoins]
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt a.isLt, Nat.zero_add]

/-- Extract the `j`-th `m`-bit coin block from `r : Fin (2 ^ (k * m))`. -/
def splitCoins (k m : Nat) (r : Fin (2 ^ (k * m))) (j : Fin k) : Fin (2 ^ m) :=
  ⟨(r.val / 2 ^ (j.val * m)) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩

/-- Join `k` coin blocks of `m` bits each into `Fin (2 ^ (k * m))`. -/
def joinCoins : ∀ (k m : Nat), (Fin k → Fin (2 ^ m)) → Fin (2 ^ (k * m))
  | 0, _, _ => ⟨0, by simp⟩
  | k + 1, m, f =>
      let head := f 0
      let tail := joinCoins k m (fun j => f j.succ)
      (pairCoins m (k * m) head tail).cast (by
        congr 1
        rw [Nat.succ_mul, Nat.add_comm])

/-- `finToWord` is invariant under `Fin.cast` when the bit-lengths are equal. -/
theorem finToWord_cast {m n : Nat} (h : m = n) (r : Fin (2 ^ m)) :
    finToWord n (r.cast (by rw [h])) = finToWord m r := by
  subst h; rfl

/-- `finToWord (m + n) (pairCoins m n a b) = finToWord m a ++ finToWord n b`. -/
theorem finToWord_pairCoins (m n : Nat) (a : Fin (2 ^ m)) (b : Fin (2 ^ n)) :
    finToWord (m + n) (pairCoins m n a b) = finToWord m a ++ finToWord n b := by
  have heq : pairCoins m n a b = wordToFin (finToWord m a ++ finToWord n b) (by simp) := by
    ext
    simp only [wordToFin, pairCoins, wordToNat_append, finToWord_length, wordToNat_finToWord]
  rw [heq, finToWord_wordToFin]

/-- `splitCoins` inverts `joinCoins`. -/
theorem splitCoins_joinCoins : ∀ (k m : Nat) (f : Fin k → Fin (2 ^ m)) (j : Fin k),
    splitCoins k m (joinCoins k m f) j = f j
  | 0, _, _, j => Fin.elim0 j
  | k + 1, m, f, j => by
      refine Fin.cases ?_ ?_ j
      · ext
        simp only [splitCoins, joinCoins, pairCoins, Fin.val_cast, Fin.val_zero, Nat.zero_mul,
          Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
      · intro i
        have ih := splitCoins_joinCoins k m (fun t => f t.succ) i
        ext
        simp only [splitCoins, joinCoins, pairCoins, Fin.val_cast, Fin.val_succ] at ih ⊢
        have hpow : 2 ^ ((i.val + 1) * m) = 2 ^ m * 2 ^ (i.val * m) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, Nat.pow_add]
        rw [hpow, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos m),
          Nat.div_eq_of_lt (f 0).isLt, Nat.zero_add]
        exact congrArg Fin.val ih

/-- `joinCoins` inverts `splitCoins`. -/
theorem joinCoins_splitCoins : ∀ (k m : Nat) (r : Fin (2 ^ (k * m))),
    joinCoins k m (splitCoins k m r) = r
  | 0, _, r => by
      ext
      have hr : r.val < 1 := by simpa using r.isLt
      simp [joinCoins]
      omega
  | k + 1, m, r => by
      let r' : Fin (2 ^ (k * m)) :=
        ⟨r.val / 2 ^ m, by
          have hmul : (k + 1) * m = m + k * m := by rw [Nat.succ_mul, Nat.add_comm]
          have h : r.val < 2 ^ m * 2 ^ (k * m) := by
            simpa [hmul, Nat.pow_add] using r.isLt
          exact Nat.div_lt_of_lt_mul h⟩
      have htail : (fun j : Fin k => splitCoins (k + 1) m r j.succ) = splitCoins k m r' := by
        funext j
        ext
        simp only [splitCoins, r', Fin.val_succ]
        have hpow : 2 ^ ((j.val + 1) * m) = 2 ^ m * 2 ^ (j.val * m) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, Nat.pow_add]
        rw [hpow, ← Nat.div_div_eq_div_mul]
      ext
      simp only [joinCoins, pairCoins, Fin.val_cast]
      rw [htail, joinCoins_splitCoins k m r']
      simp only [splitCoins, r', Fin.val_zero, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
      exact Nat.mod_add_div r.val (2 ^ m)

/-- Exact product-space coin equivalence `Fin (2 ^ (k * m)) ≃ (Fin k → Fin (2 ^ m))`. -/
def splitCoinsEquiv (k m : Nat) : Fin (2 ^ (k * m)) ≃ (Fin k → Fin (2 ^ m)) where
  toFun := splitCoins k m
  invFun := joinCoins k m
  left_inv := joinCoins_splitCoins k m
  right_inv f := funext (splitCoins_joinCoins k m f)

/-- Extracting the `j`-th `m`-bit slice from `finToWord (k * m) r` equals
`finToWord m (splitCoins k m r j)`. -/
theorem slice_finToWord_eq_splitCoins :
    ∀ (k m : Nat) (r : Fin (2 ^ (k * m))) (j : Fin k),
      ((finToWord (k * m) r).drop (j.val * m)).take m = finToWord m (splitCoins k m r j)
  | 0, _, _, j => Fin.elim0 j
  | k + 1, m, r, j => by
      have hmul : (k + 1) * m = m + k * m := by rw [Nat.succ_mul, Nat.add_comm]
      let p := unpairCoins m (k * m) (r.cast (by rw [hmul]))
      have hpair : r.cast (by rw [hmul]) = pairCoins m (k * m) p.1 p.2 :=
        ((pairCoinsEquiv m (k * m)).left_inv (r.cast (by rw [hmul]))).symm
      have hword : finToWord ((k + 1) * m) r = finToWord m p.1 ++ finToWord (k * m) p.2 := by
        rw [← finToWord_cast hmul r, hpair, finToWord_pairCoins]
      rw [hword]
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero,
          List.take_left' (finToWord_length m p.1)]
        congr 1
        ext
        simp [splitCoins, p, unpairCoins]
      · intro i
        have hdrop : (finToWord m p.1 ++ finToWord (k * m) p.2).drop ((i.val + 1) * m) =
            (finToWord (k * m) p.2).drop (i.val * m) := by
          have h1 : (i.val + 1) * m = m + i.val * m := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          rw [h1, List.drop_append]
          simp [finToWord_length]
        simp only [Fin.val_succ, hdrop]
        rw [slice_finToWord_eq_splitCoins k m p.2 i]
        congr 1
        ext
        simp only [splitCoins, p, unpairCoins, Fin.val_cast, Fin.val_succ]
        have hpow : 2 ^ ((i.val + 1) * m) = 2 ^ m * 2 ^ (i.val * m) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, Nat.pow_add]
        rw [hpow, ← Nat.div_div_eq_div_mul]

/-- Project `r : Fin (2 ^ n)` onto its lower `m` bits when `m ≤ n`. -/
def truncCoins {m n : Nat} (_h : m ≤ n) (r : Fin (2 ^ n)) : Fin (2 ^ m) :=
  ⟨r.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩

/-- Taking the first `m` bits of `finToWord n r` (`m ≤ n`) gives `finToWord m (truncCoins h r)`. -/
theorem take_finToWord_eq_truncCoins {m n : Nat} (h : m ≤ n) (r : Fin (2 ^ n)) :
    (finToWord n r).take m = finToWord m (truncCoins h r) := by
  have hsum : n = m + (n - m) := (Nat.add_sub_of_le h).symm
  have hpow : 2 ^ n = 2 ^ (m + (n - m)) := congrArg (2 ^ ·) hsum
  let p := unpairCoins m (n - m) (r.cast hpow)
  have hpair : r.cast hpow = pairCoins m (n - m) p.1 p.2 :=
    ((pairCoinsEquiv m (n - m)).left_inv (r.cast hpow)).symm
  have hword : finToWord n r = finToWord m p.1 ++ finToWord (n - m) p.2 := by
    rw [← finToWord_cast hsum r, hpair, finToWord_pairCoins]
  rw [hword, List.take_left' (finToWord_length m p.1)]
  rfl

/-- Cardinality of filtered events under `truncCoins`. -/
theorem card_filter_truncCoins {m n : Nat} (h : m ≤ n) (P : Fin (2 ^ m) → Bool) :
    (Finset.univ.filter fun r : Fin (2 ^ n) => P (truncCoins h r) = true).card =
      (Finset.univ.filter fun y : Fin (2 ^ m) => P y = true).card * 2 ^ (n - m) := by
  have hsum : m + (n - m) = n := Nat.add_sub_of_le h
  let S : Finset (Fin (2 ^ m)) := Finset.univ.filter fun y => P y = true
  have hbij :
      (Finset.univ.filter fun r : Fin (2 ^ n) => P (truncCoins h r) = true).card =
      (S ×ˢ (Finset.univ : Finset (Fin (2 ^ (n - m))))).card := by
    refine Finset.card_bij
      (fun r _ => unpairCoins m (n - m) (r.cast (by rw [hsum]))) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [unpairCoins, truncCoins] using hr
    · intro r₁ _ r₂ _ heq
      have hp := congrArg (fun p : Fin (2 ^ m) × Fin (2 ^ (n - m)) => pairCoins m (n - m) p.1 p.2) heq
      have h1 := (pairCoinsEquiv m (n - m)).left_inv (r₁.cast (by rw [hsum]))
      have h2 := (pairCoinsEquiv m (n - m)).left_inv (r₂.cast (by rw [hsum]))
      change pairCoins m (n - m) (unpairCoins m (n - m) _).1 (unpairCoins m (n - m) _).2 = _ at h1 h2
      rw [h1, h2] at hp
      ext
      simpa using congrArg Fin.val hp
    · intro p hp
      rw [Finset.mem_product] at hp
      refine ⟨(pairCoins m (n - m) p.1 p.2).cast (by rw [hsum]), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hp1 := (Finset.mem_filter.mp hp.1).2
        have hmod : truncCoins h ((pairCoins m (n - m) p.1 p.2).cast (by rw [hsum])) = p.1 := by
          ext
          simp [truncCoins, pairCoins, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
        rw [hmod]
        exact hp1
      · have hcast : ((pairCoins m (n - m) p.1 p.2).cast (by rw [hsum])).cast (by rw [hsum]) =
            pairCoins m (n - m) p.1 p.2 := by ext; rfl
        rw [hcast]
        exact (pairCoinsEquiv m (n - m)).right_inv p
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Exact rational probability invariance under `truncCoins`. -/
theorem prob_truncCoins {m n : Nat} (h : m ≤ n) (P : Fin (2 ^ m) → Bool) :
    ((Finset.univ.filter fun r : Fin (2 ^ n) => P (truncCoins h r) = true).card : ℚ) /
      (2 ^ n : ℚ) =
    ((Finset.univ.filter fun y : Fin (2 ^ m) => P y = true).card : ℚ) / (2 ^ m : ℚ) := by
  rw [card_filter_truncCoins h P, Nat.cast_mul]
  have hsum : n = m + (n - m) := (Nat.add_sub_of_le h).symm
  have hpow : (2 ^ n : ℚ) = (2 ^ m : ℚ) * (2 ^ (n - m) : ℚ) := by
    conv_lhs => rw [hsum]
    rw [pow_add]
  rw [hpow]
  have hne : (2 ^ (n - m) : ℚ) ≠ 0 := by positivity
  push_cast
  rw [mul_div_mul_right _ _ hne]

/-- Exact cardinality of the event that all `k` independent blocks evaluate to `false`. -/
theorem card_filter_all_false_splitCoins (k m : Nat) (P : Fin (2 ^ m) → Bool) :
    (Finset.univ.filter fun r : Fin (2 ^ (k * m)) =>
      ∀ j : Fin k, P (splitCoins k m r j) = false).card =
    (Finset.univ.filter fun y : Fin (2 ^ m) => P y = false).card ^ k := by
  let S : Finset (Fin (2 ^ m)) := Finset.univ.filter fun y => P y = false
  have hbij :
      (Finset.univ.filter fun r : Fin (2 ^ (k * m)) =>
        ∀ j : Fin k, P (splitCoins k m r j) = false).card =
      (Fintype.piFinset (fun _ : Fin k => S)).card := by
    refine Finset.card_bij (fun r _ => splitCoins k m r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [Fintype.mem_piFinset]
      intro j
      simp [S, hr j]
    · intro r₁ _ r₂ _ h
      exact (splitCoinsEquiv k m).injective h
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      refine ⟨joinCoins k m f, ?_, funext (splitCoins_joinCoins k m f)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      rw [splitCoins_joinCoins]
      exact (Finset.mem_filter.mp (hf j)).2
  rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ## Section 2: Concrete Syntactic Clocked Oracle Programs and Enumerations -/

/-- Low-level two-stack clocked oracle machine instruction set (Turing-complete core embedded
inside `OracleProg`). -/
inductive OracleInstr : Type
  | halt (ans : Bool)
  | nop (next : Nat)
  | readX (onFalse onTrue onEnd : Nat)
  | resetX (next : Nat)
  | readAux (onFalse onTrue onEnd : Nat)
  | resetAux (next : Nat)
  | pushQ (b : Bool) (next : Nat)
  | popQ (next : Nat)
  | clearQ (next : Nat)
  | pushW (b : Bool) (next : Nat)
  | popW (onFalse onTrue onEmpty : Nat)
  | query (onFalse onTrue : Nat)
  deriving DecidableEq, Repr

/-- Instantaneous configuration of the low-level two-stack oracle automaton. -/
structure TapeState where
  -- Program counter.
  pc : Nat
  -- Cursor in input word `x`.
  xIdx : Nat
  -- Cursor in auxiliary word `aux`.
  auxIdx : Nat
  -- Reversed query buffer.
  qRev : Word
  -- Boolean work stack.
  wStk : Word
  -- Optional halt value.
  halted : Option Bool
  deriving DecidableEq, Repr

/-- Initial tape-machine state. -/
def initTapeState : TapeState :=
  { pc := 0, xIdx := 0, auxIdx := 0, qRev := [], wStk := [], halted := none }

/-- Single step of the two-stack oracle automaton, clamped to query length `≤ maxLen`. -/
def stepTape (prog : List OracleInstr) (O : Oracle) (maxLen : Nat) (x aux : Word)
    (st : TapeState) : TapeState × Option Word :=
  match st.halted with
  | some _ => (st, none)
  | none =>
      match prog[st.pc]? with
      | none => ({ st with halted := some false }, none)
      | some instr =>
          match instr with
          | .halt b => ({ st with halted := some b }, none)
          | .nop nxt => ({ st with pc := nxt }, none)
          | .readX f t e =>
              match x[st.xIdx]? with
              | none => ({ st with pc := e }, none)
              | some false => ({ st with pc := f, xIdx := st.xIdx + 1 }, none)
              | some true => ({ st with pc := t, xIdx := st.xIdx + 1 }, none)
          | .resetX nxt => ({ st with pc := nxt, xIdx := 0 }, none)
          | .readAux f t e =>
              match aux[st.auxIdx]? with
              | none => ({ st with pc := e }, none)
              | some false => ({ st with pc := f, auxIdx := st.auxIdx + 1 }, none)
              | some true => ({ st with pc := t, auxIdx := st.auxIdx + 1 }, none)
          | .resetAux nxt => ({ st with pc := nxt, auxIdx := 0 }, none)
          | .pushQ b nxt => ({ st with pc := nxt, qRev := b :: st.qRev }, none)
          | .popQ nxt => ({ st with pc := nxt, qRev := st.qRev.tail }, none)
          | .clearQ nxt => ({ st with pc := nxt, qRev := [] }, none)
          | .pushW b nxt => ({ st with pc := nxt, wStk := b :: st.wStk }, none)
          | .popW f t e =>
              match st.wStk with
              | [] => ({ st with pc := e }, none)
              | false :: rest => ({ st with pc := f, wStk := rest }, none)
              | true :: rest => ({ st with pc := t, wStk := rest }, none)
          | .query f t =>
              let q := st.qRev.reverse
              if q.length ≤ maxLen then
                let nxt := if O q then t else f
                ({ st with pc := nxt, qRev := [] }, some q)
              else
                ({ st with pc := f, qRev := [] }, none)

/-- Run `steps` steps of the two-stack automaton, returning final state and logged queries. -/
def runTape (prog : List OracleInstr) (O : Oracle) (maxLen : Nat) (x aux : Word) :
    Nat → TapeState → TapeState × List Word
  | 0, st => (st, [])
  | k + 1, st =>
      let (st₁, q?) := stepTape prog O maxLen x aux st
      let (st₂, qs) := runTape prog O maxLen x aux k st₁
      match q? with
      | none => (st₂, qs)
      | some q => (st₂, q :: qs)

/-- Every query emitted by `stepTape` has length `≤ maxLen`. -/
theorem stepTape_query_len_le (prog : List OracleInstr) (O : Oracle) (maxLen : Nat)
    (x aux : Word) (st : TapeState) {q : Word}
    (hq : (stepTape prog O maxLen x aux st).2 = some q) : q.length ≤ maxLen := by
  unfold stepTape at hq
  cases hh : st.halted with
  | some _ => simp [hh] at hq
  | none =>
      simp only [hh] at hq
      cases hpc : prog[st.pc]? with
      | none => simp [hpc] at hq
      | some instr =>
          simp only [hpc] at hq
          cases instr with
          | halt _ | nop _ | resetX _ | resetAux _ | pushQ _ _ | popQ _ | clearQ _ | pushW _ _ =>
              simp at hq
          | readX _ _ _ =>
              cases hx : x[st.xIdx]? with
              | none => simp [hx] at hq
              | some b => cases b <;> simp [hx] at hq
          | readAux _ _ _ =>
              cases ha : aux[st.auxIdx]? with
              | none => simp [ha] at hq
              | some b => cases b <;> simp [ha] at hq
          | popW _ _ _ =>
              cases hw : st.wStk with
              | nil => simp [hw] at hq
              | cons b _ => cases b <;> simp [hw] at hq
          | query _ _ =>
              simp only [List.length_reverse] at hq
              by_cases hlen : st.qRev.length ≤ maxLen
              · simp only [hlen, ↓reduceIte, Option.some.injEq] at hq
                rw [← hq, List.length_reverse]
                exact hlen
              · simp only [hlen, ↓reduceIte, reduceCtorEq] at hq

/-- Query count and length invariants for `runTape`. -/
theorem runTape_query_bounds (prog : List OracleInstr) (O : Oracle) (maxLen : Nat)
    (x aux : Word) :
    ∀ (steps : Nat) (st : TapeState),
      (runTape prog O maxLen x aux steps st).2.length ≤ steps ∧
      ∀ q ∈ (runTape prog O maxLen x aux steps st).2, q.length ≤ maxLen
  | 0, st => by simp [runTape]
  | k + 1, st => by
      have ih := runTape_query_bounds prog O maxLen x aux k (stepTape prog O maxLen x aux st).1
      simp only [runTape]
      cases hq : (stepTape prog O maxLen x aux st).2 with
      | none =>
          exact ⟨Nat.le_trans ih.1 (Nat.le_succ k), ih.2⟩
      | some q0 =>
          simp only [List.length_cons, List.mem_cons]
          refine ⟨Nat.succ_le_succ ih.1, fun q hmem => ?_⟩
          rcases hmem with rfl | htail
          · exact stepTape_query_len_le prog O maxLen x aux st hq
          · exact ih.2 q htail

/-- Single-step locality of `stepTape`. -/
theorem stepTape_congr (prog : List OracleInstr) (O₁ O₂ : Oracle) (maxLen : Nat)
    (x aux : Word) (st : TapeState)
    (h : ∀ q, (stepTape prog O₁ maxLen x aux st).2 = some q → O₁ q = O₂ q) :
    stepTape prog O₁ maxLen x aux st = stepTape prog O₂ maxLen x aux st := by
  unfold stepTape at h ⊢
  cases hh : st.halted with
  | some _ => rfl
  | none =>
      cases hpc : prog[st.pc]? with
      | none => rfl
      | some instr =>
          cases instr with
          | halt _ | nop _ | readX _ _ _ | resetX _ | readAux _ _ _ | resetAux _
          | pushQ _ _ | popQ _ | clearQ _ | pushW _ _ | popW _ _ _ => rfl
          | query f t =>
              simp only [hh, hpc, List.length_reverse] at h ⊢
              by_cases hlen : st.qRev.length ≤ maxLen
              · have heq : O₁ st.qRev.reverse = O₂ st.qRev.reverse := by
                  apply h
                  simp only [hlen, ↓reduceIte]
                simp only [hlen, ↓reduceIte, heq]
              · simp only [hlen, ↓reduceIte]

/-- Multi-step trace locality of `runTape`. -/
theorem runTape_congr_on_trace (prog : List OracleInstr) (O₁ O₂ : Oracle) (maxLen : Nat)
    (x aux : Word) :
    ∀ (steps : Nat) (st : TapeState),
      (∀ q ∈ (runTape prog O₁ maxLen x aux steps st).2, O₁ q = O₂ q) →
      runTape prog O₁ maxLen x aux steps st = runTape prog O₂ maxLen x aux steps st
  | 0, _, _ => rfl
  | k + 1, st, hagree => by
      simp only [runTape] at hagree ⊢
      have hstep : stepTape prog O₁ maxLen x aux st = stepTape prog O₂ maxLen x aux st := by
        apply stepTape_congr
        intro q hq
        apply hagree q
        simp [hq]
      rw [← hstep]
      cases hq : (stepTape prog O₁ maxLen x aux st).2 with
      | none =>
          simp only [hq] at hagree ⊢
          exact runTape_congr_on_trace prog O₁ O₂ maxLen x aux k _ hagree
      | some q0 =>
          simp only [hq] at hagree ⊢
          have ih := runTape_congr_on_trace prog O₁ O₂ maxLen x aux k _
            (fun q hm => hagree q (List.mem_cons_of_mem q0 hm))
          rw [ih]

/-- Syntactic polynomial-time word expression language over input `x`, auxiliary tape `aux`,
and active loop index `j`. -/
inductive WordExpr : Type
  | varX
  | varAux
  | constW (w : Word)
  | append (e₁ e₂ : WordExpr)
  | selfDelimE (e : WordExpr)
  | pairE (e₁ e₂ : WordExpr)
  | fstE (e : WordExpr)
  | sndE (e : WordExpr)
  | xorE (e₁ e₂ : WordExpr)
  | takePoly (lenSrc : WordExpr) (p : PolyBound) (e : WordExpr)
  | blockSlice (lenSrc : WordExpr) (blockLen : PolyBound) (e : WordExpr)
  | padNextPow2 (e : WordExpr) (extra : PolyBound)
  | takeNextPow2 (ref : WordExpr) (extra : PolyBound) (e : WordExpr)
  deriving DecidableEq, Repr

/-- Evaluate a `WordExpr` on input `x`, auxiliary tape `aux`, and current loop index `j`. -/
def evalWordExpr (x aux : Word) (j : Nat) : WordExpr → Word
  | .varX => x
  | .varAux => aux
  | .constW w => w
  | .append e₁ e₂ => evalWordExpr x aux j e₁ ++ evalWordExpr x aux j e₂
  | .selfDelimE e => selfDelim (evalWordExpr x aux j e)
  | .pairE e₁ e₂ => pairWord (evalWordExpr x aux j e₁) (evalWordExpr x aux j e₂)
  | .fstE e => fstWord (evalWordExpr x aux j e)
  | .sndE e => sndWord (evalWordExpr x aux j e)
  | .xorE e₁ e₂ => wordXor (evalWordExpr x aux j e₁) (evalWordExpr x aux j e₂)
  | .takePoly lenSrc p e =>
      (evalWordExpr x aux j e).take (p.eval (evalWordExpr x aux j lenSrc).length)
  | .blockSlice lenSrc blockLen e =>
      let m := blockLen.eval (evalWordExpr x aux j lenSrc).length
      ((evalWordExpr x aux j e).drop (j * m)).take m
  | .padNextPow2 e extra =>
      let w := evalWordExpr x aux j e
      let target := nextPow2 (w.length + extra.eval x.length + 1)
      w ++ List.replicate (target - w.length) false
  | .takeNextPow2 ref extra e =>
      let wRef := evalWordExpr x aux j ref
      let target := nextPow2 (wRef.length + extra.eval x.length + 1)
      (evalWordExpr x aux j e).take target

/-- Concrete syntactic clocked oracle program AST combining a Turing-complete two-stack oracle
automaton (`tape`) with compositional Boolean, branching, bounded-loop, subroutine, and
sub-clock combinators. -/
inductive OracleProg : Type
  | tape (prog : List OracleInstr)
  | constB (b : Bool)
  | isUnaryX
  | eqExpr (e₁ e₂ : WordExpr)
  | query (e : WordExpr)
  | notP (p : OracleProg)
  | andP (p₁ p₂ : OracleProg)
  | orP (p₁ p₂ : OracleProg)
  | iteP (cond tBranch fBranch : OracleProg)
  | forOr (lenSrc : WordExpr) (count : PolyBound) (body : OracleProg)
  | forAnd (lenSrc : WordExpr) (count : PolyBound) (body : OracleProg)
  | forMaj (lenSrc : WordExpr) (count : PolyBound) (body : OracleProg)
  | withInputs (xExpr auxExpr : WordExpr) (body : OracleProg)
  | subClock (cap : PolyBound) (body : OracleProg)
  | buildAux (lenSrc : WordExpr) (steps : PolyBound) (bitProg cont : OracleProg)
  deriving DecidableEq, Repr

/-- Fold helper executing `body` for `j = start, ..., start + steps - 1` while threading query
budget `remQ`, returning `(acceptCount, traceQueries, remainingBudget)`. -/
def evalLoop (evalBody : Nat → Nat → Bool × List Word × Nat) :
    Nat → Nat → Nat → Nat × List Word × Nat
  | 0, _, remQ => (0, [], remQ)
  | k + 1, start, remQ =>
      let (b, qs₁, rem₁) := evalBody start remQ
      let (cnt, qs₂, rem₂) := evalLoop evalBody k (start + 1) rem₁
      ((if b then 1 else 0) + cnt, qs₁ ++ qs₂, rem₂)

/-- Fold helper executing `evalBit` for `k` steps, appending each computed bit to `acc` while
threading query budget `remQ`, returning `(builtWord, traceQueries, remainingBudget)`. -/
def evalBuildAux (evalBit : Word → Nat → Nat → Bool × List Word × Nat) :
    Nat → Word → Nat → Nat → Word × List Word × Nat
  | 0, acc, _, remQ => (acc, [], remQ)
  | k + 1, acc, start, remQ =>
      let (b, qs₁, rem₁) := evalBit acc start remQ
      let (acc', qs₂, rem₂) := evalBuildAux evalBit k (acc ++ [b]) (start + 1) rem₁
      (acc', qs₁ ++ qs₂, rem₂)

/-- Pure iterative word builder matching `evalBuildAux` when every step computes `f acc idx`. -/
def buildWordPure (f : Word → Nat → Bool) : Nat → Word → Nat → Word
  | 0, acc, _ => acc
  | k + 1, acc, start => buildWordPure f k (acc ++ [f acc start]) (start + 1)

/-- Operational semantics of `OracleProg`: given oracle `O`, maximum allowed query length
`maxLen`, input `x`, auxiliary tape `aux`, loop index `j`, program `p`, and remaining query
budget `remQ`, returns `(result, queriesMade, remQ')`. -/
def evalProg (O : Oracle) :
    Nat → Word → Word → Nat → OracleProg → Nat → Bool × List Word × Nat
  | maxLen, x, aux, _, .tape prog, remQ =>
      let (st, qs) := runTape prog O maxLen x aux remQ initTapeState
      (st.halted.getD false, qs, remQ - qs.length)
  | _, _, _, _, .constB b, remQ => (b, [], remQ)
  | _, x, _, _, .isUnaryX, remQ => (isUnary x, [], remQ)
  | _, x, aux, j, .eqExpr e₁ e₂, remQ =>
      (decide (evalWordExpr x aux j e₁ = evalWordExpr x aux j e₂), [], remQ)
  | maxLen, x, aux, j, .query e, remQ =>
      match remQ with
      | 0 => (false, [], 0)
      | r + 1 =>
          let q := evalWordExpr x aux j e
          if q.length ≤ maxLen then
            (O q, [q], r)
          else
            (false, [], r)
  | maxLen, x, aux, j, .notP p, remQ =>
      let (b, qs, rem₁) := evalProg O maxLen x aux j p remQ
      (!b, qs, rem₁)
  | maxLen, x, aux, j, .andP p₁ p₂, remQ =>
      let (b₁, qs₁, rem₁) := evalProg O maxLen x aux j p₁ remQ
      let (b₂, qs₂, rem₂) := evalProg O maxLen x aux j p₂ rem₁
      (b₁ && b₂, qs₁ ++ qs₂, rem₂)
  | maxLen, x, aux, j, .orP p₁ p₂, remQ =>
      let (b₁, qs₁, rem₁) := evalProg O maxLen x aux j p₁ remQ
      let (b₂, qs₂, rem₂) := evalProg O maxLen x aux j p₂ rem₁
      (b₁ || b₂, qs₁ ++ qs₂, rem₂)
  | maxLen, x, aux, j, .iteP c t f, remQ =>
      let (bc, qsc, rem₁) := evalProg O maxLen x aux j c remQ
      if bc then
        let (bt, qst, rem₂) := evalProg O maxLen x aux j t rem₁
        (bt, qsc ++ qst, rem₂)
      else
        let (bf, qsf, rem₂) := evalProg O maxLen x aux j f rem₁
        (bf, qsc ++ qsf, rem₂)
  | maxLen, x, aux, j, .forOr lenSrc count body, remQ =>
      let k := count.eval (evalWordExpr x aux j lenSrc).length
      let (cnt, qs, rem₁) := evalLoop (fun idx r => evalProg O maxLen x aux idx body r) k 0 remQ
      (decide (0 < cnt), qs, rem₁)
  | maxLen, x, aux, j, .forAnd lenSrc count body, remQ =>
      let k := count.eval (evalWordExpr x aux j lenSrc).length
      let (cnt, qs, rem₁) := evalLoop (fun idx r => evalProg O maxLen x aux idx body r) k 0 remQ
      (decide (cnt = k), qs, rem₁)
  | maxLen, x, aux, j, .forMaj lenSrc count body, remQ =>
      let k := count.eval (evalWordExpr x aux j lenSrc).length
      let (cnt, qs, rem₁) := evalLoop (fun idx r => evalProg O maxLen x aux idx body r) k 0 remQ
      (decide (k ≤ 2 * cnt), qs, rem₁)
  | maxLen, x, aux, j, .withInputs xExpr auxExpr body, remQ =>
      let x' := evalWordExpr x aux j xExpr
      let aux' := evalWordExpr x aux j auxExpr
      evalProg O maxLen x' aux' 0 body remQ
  | maxLen, x, aux, j, .subClock cap body, remQ =>
      let bnd := cap.eval x.length
      let subQ := min remQ bnd
      let subL := min maxLen bnd
      let (b, qs, subRem) := evalProg O subL x aux j body subQ
      (b, qs, remQ - (subQ - subRem))
  | maxLen, x, aux, j, .buildAux lenSrc steps bitProg cont, remQ =>
      let k := steps.eval (evalWordExpr x aux j lenSrc).length
      let (built, qs₁, rem₁) :=
        evalBuildAux (fun acc idx r => evalProg O maxLen x (pairWord aux acc) idx bitProg r)
          k [] 0 remQ
      let (b, qs₂, rem₂) := evalProg O maxLen x (pairWord aux built) 0 cont rem₁
      (b, qs₁ ++ qs₂, rem₂)

/-- Query-budget and query-length invariants for `evalBuildAux`. -/
theorem evalBuildAux_bounds (evalBit : Word → Nat → Nat → Bool × List Word × Nat) (maxLen : Nat)
    (hBit : ∀ acc idx r,
      (evalBit acc idx r).2.1.length + (evalBit acc idx r).2.2 ≤ r ∧
      ∀ q ∈ (evalBit acc idx r).2.1, q.length ≤ maxLen) :
    ∀ (k : Nat) (acc : Word) (start remQ : Nat),
      (evalBuildAux evalBit k acc start remQ).2.1.length +
        (evalBuildAux evalBit k acc start remQ).2.2 ≤ remQ ∧
      ∀ q ∈ (evalBuildAux evalBit k acc start remQ).2.1, q.length ≤ maxLen
  | 0, _, _, remQ => by simp [evalBuildAux]
  | k + 1, acc, start, remQ => by
      have h1 := hBit acc start remQ
      rcases h1eq : evalBit acc start remQ with ⟨b, qs₁, rem₁⟩
      simp only [h1eq] at h1
      have ih := evalBuildAux_bounds evalBit maxLen hBit k (acc ++ [b]) (start + 1) rem₁
      rcases h2eq : evalBuildAux evalBit k (acc ++ [b]) (start + 1) rem₁ with ⟨acc', qs₂, rem₂⟩
      simp only [h2eq] at ih
      simp only [evalBuildAux, h1eq, h2eq, List.length_append, List.mem_append]
      exact ⟨by omega, fun q hq => hq.elim (h1.2 q) (ih.2 q)⟩

/-- Query-budget and query-length invariants for `evalLoop`. -/
theorem evalLoop_bounds (evalBody : Nat → Nat → Bool × List Word × Nat) (maxLen : Nat)
    (hBody : ∀ idx r,
      (evalBody idx r).2.1.length + (evalBody idx r).2.2 ≤ r ∧
      ∀ q ∈ (evalBody idx r).2.1, q.length ≤ maxLen) :
    ∀ (k start remQ : Nat),
      (evalLoop evalBody k start remQ).2.1.length + (evalLoop evalBody k start remQ).2.2 ≤ remQ ∧
      ∀ q ∈ (evalLoop evalBody k start remQ).2.1, q.length ≤ maxLen
  | 0, _, remQ => by simp [evalLoop]
  | k + 1, start, remQ => by
      have h1 := hBody start remQ
      rcases h1eq : evalBody start remQ with ⟨b, qs₁, rem₁⟩
      simp only [h1eq] at h1
      have ih := evalLoop_bounds evalBody maxLen hBody k (start + 1) rem₁
      rcases h2eq : evalLoop evalBody k (start + 1) rem₁ with ⟨cnt, qs₂, rem₂⟩
      simp only [h2eq] at ih
      simp only [evalLoop, h1eq, h2eq, List.length_append, List.mem_append]
      exact ⟨by omega, fun q hq => hq.elim (h1.2 q) (ih.2 q)⟩

/-- Universal query-count and query-length invariants for `evalProg`. -/
theorem evalProg_bounds (O : Oracle) (p : OracleProg) :
    ∀ (maxLen : Nat) (x aux : Word) (j remQ : Nat),
      (evalProg O maxLen x aux j p remQ).2.1.length +
        (evalProg O maxLen x aux j p remQ).2.2 ≤ remQ ∧
      ∀ q ∈ (evalProg O maxLen x aux j p remQ).2.1, q.length ≤ maxLen := by
  induction p with
  | tape prog =>
      intro maxLen x aux j remQ
      have hb := runTape_query_bounds prog O maxLen x aux remQ initTapeState
      rcases hteq : runTape prog O maxLen x aux remQ initTapeState with ⟨st, qs⟩
      simp only [hteq] at hb
      simp only [evalProg, hteq]
      exact ⟨by omega, hb.2⟩
  | constB _ | isUnaryX | eqExpr _ _ =>
      intro maxLen x aux j remQ
      simp [evalProg]
  | query e =>
      intro maxLen x aux j remQ
      cases remQ with
      | zero => simp [evalProg]
      | succ r =>
          simp only [evalProg]
          split_ifs with hlen
          · refine ⟨by simp; omega, fun q hq => ?_⟩
            simp only [List.mem_singleton] at hq
            subst hq; exact hlen
          · simp
  | notP p ih =>
      intro maxLen x aux j remQ
      simpa [evalProg] using ih maxLen x aux j remQ
  | andP p₁ p₂ ih₁ ih₂ =>
      intro maxLen x aux j remQ
      have h1 := ih₁ maxLen x aux j remQ
      rcases h1eq : evalProg O maxLen x aux j p₁ remQ with ⟨b₁, qs₁, rem₁⟩
      simp only [h1eq] at h1
      have h2 := ih₂ maxLen x aux j rem₁
      rcases h2eq : evalProg O maxLen x aux j p₂ rem₁ with ⟨b₂, qs₂, rem₂⟩
      simp only [h2eq] at h2
      simp only [evalProg, h1eq, h2eq, List.length_append, List.mem_append]
      exact ⟨by omega, fun q hq => hq.elim (h1.2 q) (h2.2 q)⟩
  | orP p₁ p₂ ih₁ ih₂ =>
      intro maxLen x aux j remQ
      have h1 := ih₁ maxLen x aux j remQ
      rcases h1eq : evalProg O maxLen x aux j p₁ remQ with ⟨b₁, qs₁, rem₁⟩
      simp only [h1eq] at h1
      have h2 := ih₂ maxLen x aux j rem₁
      rcases h2eq : evalProg O maxLen x aux j p₂ rem₁ with ⟨b₂, qs₂, rem₂⟩
      simp only [h2eq] at h2
      simp only [evalProg, h1eq, h2eq, List.length_append, List.mem_append]
      exact ⟨by omega, fun q hq => hq.elim (h1.2 q) (h2.2 q)⟩
  | iteP c t f ihc iht ihf =>
      intro maxLen x aux j remQ
      have hc := ihc maxLen x aux j remQ
      rcases hceq : evalProg O maxLen x aux j c remQ with ⟨bc, qsc, rem₁⟩
      simp only [hceq] at hc
      simp only [evalProg, hceq]
      cases bc with
      | true =>
          have ht := iht maxLen x aux j rem₁
          rcases hteq : evalProg O maxLen x aux j t rem₁ with ⟨bt, qst, rem₂⟩
          simp only [hteq] at ht
          simp only [↓reduceIte, List.length_append, List.mem_append]
          exact ⟨by omega, fun q hq => hq.elim (hc.2 q) (ht.2 q)⟩
      | false =>
          have hf := ihf maxLen x aux j rem₁
          rcases hfeq : evalProg O maxLen x aux j f rem₁ with ⟨bf, qsf, rem₂⟩
          simp only [hfeq] at hf
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.mem_append]
          exact ⟨by omega, fun q hq => hq.elim (hc.2 q) (hf.2 q)⟩
  | forOr lenSrc count body ih =>
      intro maxLen x aux j remQ
      simpa [evalProg] using evalLoop_bounds (fun idx r => evalProg O maxLen x aux idx body r)
        maxLen (fun idx r => ih maxLen x aux idx r)
        (count.eval (evalWordExpr x aux j lenSrc).length) 0 remQ
  | forAnd lenSrc count body ih =>
      intro maxLen x aux j remQ
      simpa [evalProg] using evalLoop_bounds (fun idx r => evalProg O maxLen x aux idx body r)
        maxLen (fun idx r => ih maxLen x aux idx r)
        (count.eval (evalWordExpr x aux j lenSrc).length) 0 remQ
  | forMaj lenSrc count body ih =>
      intro maxLen x aux j remQ
      simpa [evalProg] using evalLoop_bounds (fun idx r => evalProg O maxLen x aux idx body r)
        maxLen (fun idx r => ih maxLen x aux idx r)
        (count.eval (evalWordExpr x aux j lenSrc).length) 0 remQ
  | withInputs xE aE body ih =>
      intro maxLen x aux j remQ
      simpa [evalProg] using ih maxLen (evalWordExpr x aux j xE) (evalWordExpr x aux j aE) 0 remQ
  | subClock cap body ih =>
      intro maxLen x aux j remQ
      have hb := ih (min maxLen (cap.eval x.length)) x aux j (min remQ (cap.eval x.length))
      rcases hbeq : evalProg O (min maxLen (cap.eval x.length)) x aux j body
          (min remQ (cap.eval x.length)) with ⟨b, qs, subRem⟩
      simp only [hbeq] at hb
      simp only [evalProg, hbeq]
      refine ⟨?_, fun q hq => le_trans (hb.2 q hq) (Nat.min_le_left _ _)⟩
      have hsub : min remQ (cap.eval x.length) ≤ remQ := Nat.min_le_left _ _
      omega
  | buildAux lenSrc steps bitProg cont ihb ihc =>
      intro maxLen x aux j remQ
      have h1 := evalBuildAux_bounds
        (fun acc idx r => evalProg O maxLen x (pairWord aux acc) idx bitProg r)
        maxLen (fun acc idx r => ihb maxLen x (pairWord aux acc) idx r)
        (steps.eval (evalWordExpr x aux j lenSrc).length) [] 0 remQ
      rcases h1eq : evalBuildAux
        (fun acc idx r => evalProg O maxLen x (pairWord aux acc) idx bitProg r)
        (steps.eval (evalWordExpr x aux j lenSrc).length) [] 0 remQ with ⟨built, qs₁, rem₁⟩
      simp only [h1eq] at h1
      have h2 := ihc maxLen x (pairWord aux built) 0 rem₁
      rcases h2eq : evalProg O maxLen x (pairWord aux built) 0 cont rem₁ with ⟨b, qs₂, rem₂⟩
      simp only [h2eq] at h2
      simp only [evalProg, h1eq, h2eq, List.length_append, List.mem_append]
      exact ⟨by omega, fun q hq => hq.elim (h1.2 q) (h2.2 q)⟩

/-- Exact query-count upper bound: `evalProg` issues at most `remQ` oracle queries. -/
theorem evalProg_query_count_le (O : Oracle) (maxLen : Nat) (x aux : Word) (j : Nat)
    (p : OracleProg) (remQ : Nat) :
    (evalProg O maxLen x aux j p remQ).2.1.length ≤ remQ :=
  Nat.le_trans (Nat.le_add_right _ _) (evalProg_bounds O p maxLen x aux j remQ).1

/-- Exact query-length upper bound: every query in `evalProg` has length `≤ maxLen`. -/
theorem evalProg_query_length_le (O : Oracle) (maxLen : Nat) (x aux : Word) (j : Nat)
    (p : OracleProg) (remQ : Nat) {q : Word}
    (hq : q ∈ (evalProg O maxLen x aux j p remQ).2.1) :
    q.length ≤ maxLen :=
  (evalProg_bounds O p maxLen x aux j remQ).2 q hq

/-- Congruence lemma for `evalLoop`. -/
theorem evalLoop_congr (f g : Nat → Nat → Bool × List Word × Nat)
    (hfg : ∀ idx r, (∀ q ∈ (f idx r).2.1, True) →
      f idx r = g idx r) :
    ∀ (k start remQ : Nat), evalLoop f k start remQ = evalLoop g k start remQ
  | 0, _, _ => rfl
  | k + 1, start, remQ => by
      simp only [evalLoop]
      rw [hfg start remQ (fun _ _ => trivial)]
      rw [evalLoop_congr f g hfg k (start + 1) (g start remQ).2.2]

/-- Trace-indexed congruence lemma for `evalLoop`. -/
theorem evalLoop_congr_on_trace (O₁ O₂ : Oracle)
    (f₁ f₂ : Nat → Nat → Bool × List Word × Nat)
    (hstep : ∀ idx r, (∀ q ∈ (f₁ idx r).2.1, O₁ q = O₂ q) → f₁ idx r = f₂ idx r) :
    ∀ (k start remQ : Nat),
      (∀ q ∈ (evalLoop f₁ k start remQ).2.1, O₁ q = O₂ q) →
      evalLoop f₁ k start remQ = evalLoop f₂ k start remQ
  | 0, _, _, _ => rfl
  | k + 1, start, remQ, hagree => by
      simp only [evalLoop] at hagree ⊢
      have h1 : f₁ start remQ = f₂ start remQ :=
        hstep start remQ (fun q hq => hagree q (List.mem_append_left _ hq))
      rw [h1]
      have htail : ∀ q ∈ (evalLoop f₁ k (start + 1) (f₂ start remQ).2.2).2.1, O₁ q = O₂ q := by
        intro q hq
        apply hagree q
        rw [h1]
        exact List.mem_append_right _ hq
      rw [← h1] at htail ⊢
      have ih := evalLoop_congr_on_trace O₁ O₂ f₁ f₂ hstep k (start + 1) (f₁ start remQ).2.2 htail
      rw [h1, ← h1, ih, h1]

/-- Trace-indexed congruence lemma for `evalBuildAux`. -/
theorem evalBuildAux_congr_on_trace (O₁ O₂ : Oracle)
    (f₁ f₂ : Word → Nat → Nat → Bool × List Word × Nat)
    (hstep : ∀ acc idx r, (∀ q ∈ (f₁ acc idx r).2.1, O₁ q = O₂ q) → f₁ acc idx r = f₂ acc idx r) :
    ∀ (k : Nat) (acc : Word) (start remQ : Nat),
      (∀ q ∈ (evalBuildAux f₁ k acc start remQ).2.1, O₁ q = O₂ q) →
      evalBuildAux f₁ k acc start remQ = evalBuildAux f₂ k acc start remQ
  | 0, _, _, _, _ => rfl
  | k + 1, acc, start, remQ, hagree => by
      simp only [evalBuildAux] at hagree ⊢
      have h1 : f₁ acc start remQ = f₂ acc start remQ :=
        hstep acc start remQ (fun q hq => hagree q (List.mem_append_left _ hq))
      rw [h1]
      have htail : ∀ q ∈ (evalBuildAux f₁ k (acc ++ [(f₂ acc start remQ).1]) (start + 1)
          (f₂ acc start remQ).2.2).2.1, O₁ q = O₂ q := by
        intro q hq
        apply hagree q
        rw [h1]
        exact List.mem_append_right _ hq
      rw [← h1] at htail ⊢
      have ih := evalBuildAux_congr_on_trace O₁ O₂ f₁ f₂ hstep k (acc ++ [(f₁ acc start remQ).1])
        (start + 1) (f₁ acc start remQ).2.2 htail
      rw [h1, ← h1, ih, h1]

/-- Exact oracle-locality of `evalProg`: if `O₁` and `O₂` agree on every query in the trace under
`O₁`, then `evalProg` returns the exact same output, trace, and remaining budget under `O₂`. -/
theorem evalProg_congr_on_trace (O₁ O₂ : Oracle) (p : OracleProg) :
    ∀ (maxLen : Nat) (x aux : Word) (j remQ : Nat),
      (∀ q ∈ (evalProg O₁ maxLen x aux j p remQ).2.1, O₁ q = O₂ q) →
      evalProg O₁ maxLen x aux j p remQ = evalProg O₂ maxLen x aux j p remQ := by
  induction p with
  | tape prog =>
      intro maxLen x aux j remQ hagree
      simp only [evalProg] at hagree ⊢
      rw [runTape_congr_on_trace prog O₁ O₂ maxLen x aux remQ initTapeState hagree]
  | constB _ | isUnaryX | eqExpr _ _ =>
      intro maxLen x aux j remQ _
      rfl
  | query e =>
      intro maxLen x aux j remQ hagree
      cases remQ with
      | zero => rfl
      | succ r =>
          simp only [evalProg] at hagree ⊢
          split_ifs with hlen
          · have hq : O₁ (evalWordExpr x aux j e) = O₂ (evalWordExpr x aux j e) := by
              apply hagree
              simp [hlen]
            simp [hq]
          · rfl
  | notP p ih =>
      intro maxLen x aux j remQ hagree
      simp only [evalProg] at hagree ⊢
      rw [ih maxLen x aux j remQ hagree]
  | andP p₁ p₂ ih₁ ih₂ =>
      intro maxLen x aux j remQ hagree
      simp only [evalProg] at hagree ⊢
      have h1 := ih₁ maxLen x aux j remQ (fun q hq => hagree q (List.mem_append_left _ hq))
      have h2 := ih₂ maxLen x aux j (evalProg O₁ maxLen x aux j p₁ remQ).2.2
        (fun q hq => hagree q (List.mem_append_right _ hq))
      rw [← h1, h2, h1]
  | orP p₁ p₂ ih₁ ih₂ =>
      intro maxLen x aux j remQ hagree
      simp only [evalProg] at hagree ⊢
      have h1 := ih₁ maxLen x aux j remQ (fun q hq => hagree q (List.mem_append_left _ hq))
      have h2 := ih₂ maxLen x aux j (evalProg O₁ maxLen x aux j p₁ remQ).2.2
        (fun q hq => hagree q (List.mem_append_right _ hq))
      rw [← h1, h2, h1]
  | iteP c t f ihc iht ihf =>
      intro maxLen x aux j remQ hagree
      simp only [evalProg] at hagree ⊢
      cases hcond : (evalProg O₁ maxLen x aux j c remQ).1 with
      | true =>
          simp only [hcond, ↓reduceIte] at hagree
          have hc := ihc maxLen x aux j remQ (fun q hq => hagree q (List.mem_append_left _ hq))
          have ht := iht maxLen x aux j (evalProg O₁ maxLen x aux j c remQ).2.2
            (fun q hq => hagree q (List.mem_append_right _ hq))
          have hcond₂ : (evalProg O₂ maxLen x aux j c remQ).1 = true := hc ▸ hcond
          simp only [hcond₂, ↓reduceIte]
          rw [← hc, ht, hc]
      | false =>
          simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hagree
          have hc := ihc maxLen x aux j remQ (fun q hq => hagree q (List.mem_append_left _ hq))
          have hf := ihf maxLen x aux j (evalProg O₁ maxLen x aux j c remQ).2.2
            (fun q hq => hagree q (List.mem_append_right _ hq))
          have hcond₂ : (evalProg O₂ maxLen x aux j c remQ).1 = false := hc ▸ hcond
          simp only [hcond₂, Bool.false_eq_true, ↓reduceIte]
          rw [← hc, hf, hc]
  | forOr lenSrc count body ih =>
      intro maxLen x aux j remQ hagree
      simp only [evalProg] at hagree ⊢
      have hl := evalLoop_congr_on_trace O₁ O₂
        (fun idx r => evalProg O₁ maxLen x aux idx body r)
        (fun idx r => evalProg O₂ maxLen x aux idx body r)
        (fun idx r h => ih maxLen x aux idx r h)
        (count.eval (evalWordExpr x aux j lenSrc).length) 0 remQ hagree
      rw [hl]
  | forAnd lenSrc count body ih =>
      intro maxLen x aux j remQ hagree
      simp only [evalProg] at hagree ⊢
      have hl := evalLoop_congr_on_trace O₁ O₂
        (fun idx r => evalProg O₁ maxLen x aux idx body r)
        (fun idx r => evalProg O₂ maxLen x aux idx body r)
        (fun idx r h => ih maxLen x aux idx r h)
        (count.eval (evalWordExpr x aux j lenSrc).length) 0 remQ hagree
      rw [hl]
  | forMaj lenSrc count body ih =>
      intro maxLen x aux j remQ hagree
      simp only [evalProg] at hagree ⊢
      have hl := evalLoop_congr_on_trace O₁ O₂
        (fun idx r => evalProg O₁ maxLen x aux idx body r)
        (fun idx r => evalProg O₂ maxLen x aux idx body r)
        (fun idx r h => ih maxLen x aux idx r h)
        (count.eval (evalWordExpr x aux j lenSrc).length) 0 remQ hagree
      rw [hl]
  | withInputs xE aE body ih =>
      intro maxLen x aux j remQ hagree
      exact ih maxLen (evalWordExpr x aux j xE) (evalWordExpr x aux j aE) 0 remQ hagree
  | subClock cap body ih =>
      intro maxLen x aux j remQ hagree
      simp only [evalProg] at hagree ⊢
      have hb := ih (min maxLen (cap.eval x.length)) x aux j (min remQ (cap.eval x.length)) hagree
      rw [hb]
  | buildAux lenSrc steps bitProg cont ihb ihc =>
      intro maxLen x aux j remQ hagree
      simp only [evalProg] at hagree ⊢
      have h1 := evalBuildAux_congr_on_trace O₁ O₂
        (fun acc idx r => evalProg O₁ maxLen x (pairWord aux acc) idx bitProg r)
        (fun acc idx r => evalProg O₂ maxLen x (pairWord aux acc) idx bitProg r)
        (fun acc idx r h => ihb maxLen x (pairWord aux acc) idx r h)
        (steps.eval (evalWordExpr x aux j lenSrc).length) [] 0 remQ
        (fun q hq => hagree q (List.mem_append_left _ hq))
      have h2 := ihc maxLen x
        (pairWord aux (evalBuildAux
          (fun acc idx r => evalProg O₁ maxLen x (pairWord aux acc) idx bitProg r)
          (steps.eval (evalWordExpr x aux j lenSrc).length) [] 0 remQ).1)
        0 (evalBuildAux
          (fun acc idx r => evalProg O₁ maxLen x (pairWord aux acc) idx bitProg r)
          (steps.eval (evalWordExpr x aux j lenSrc).length) [] 0 remQ).2.2
        (fun q hq => hagree q (List.mem_append_right _ hq))
      rw [← h1, h2, h1]

/-- Evaluation of `evalLoop` when each iteration's body returns a fixed pure Boolean `f idx` while
consuming at most `cost` budget per iteration. -/
theorem evalLoop_exact_count (evalBody : Nat → Nat → Bool × List Word × Nat) (f : Nat → Bool)
    (cost : Nat)
    (hstep : ∀ idx r, cost ≤ r →
      (evalBody idx r).1 = f idx ∧ r - cost ≤ (evalBody idx r).2.2) :
    ∀ (k start remQ : Nat), k * cost ≤ remQ →
      (evalLoop evalBody k start remQ).1 =
        (Finset.univ.filter fun i : Fin k => f (start + i.val) = true).card ∧
      remQ - k * cost ≤ (evalLoop evalBody k start remQ).2.2
  | 0, _, remQ, _ => by simp [evalLoop]
  | k + 1, start, remQ, hrem => by
      have hcost : cost ≤ remQ := by
        have : 1 * cost ≤ (k + 1) * cost := Nat.mul_le_mul_right cost (Nat.succ_pos k)
        omega
      obtain ⟨hb, hrem1⟩ := hstep start remQ hcost
      rcases h1eq : evalBody start remQ with ⟨b, qs₁, rem₁⟩
      simp only [h1eq] at hb hrem1
      have hrem_tail : k * cost ≤ rem₁ := by
        rw [Nat.succ_mul] at hrem
        omega
      obtain ⟨ih_cnt, ih_rem⟩ := evalLoop_exact_count evalBody f cost hstep k (start + 1)
        rem₁ hrem_tail
      rcases h2eq : evalLoop evalBody k (start + 1) rem₁ with ⟨cnt, qs₂, rem₂⟩
      simp only [h2eq] at ih_cnt ih_rem
      simp only [evalLoop, h1eq, h2eq, hb, ih_cnt]
      refine ⟨?_, ?_⟩
      · have hcard :
            (Finset.univ.filter fun i : Fin (k + 1) => f (start + i.val) = true).card =
            (if f start = true then 1 else 0) +
            (Finset.univ.filter fun i : Fin k => f (start + 1 + i.val) = true).card := by
          rw [Finset.card_filter, Finset.card_filter,
            Fin.sum_univ_succ (f := fun i : Fin (k + 1) => if f (start + i.val) = true then 1 else 0)]
          simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          have hadd : start + (i.val + 1) = start + 1 + i.val := by omega
          simp only [hadd]
        rw [hcard]
      · have hsm : (k + 1) * cost = k * cost + cost := Nat.succ_mul k cost
        omega

/-- Evaluation of `evalBuildAux` when every bit-step returns `f acc idx` while consuming at most
`cost` budget. -/
theorem evalBuildAux_exact (evalBit : Word → Nat → Nat → Bool × List Word × Nat)
    (f : Word → Nat → Bool) (cost : Nat)
    (hstep : ∀ acc idx r, acc.length = idx → cost ≤ r →
      (evalBit acc idx r).1 = f acc idx ∧ r - cost ≤ (evalBit acc idx r).2.2) :
    ∀ (k : Nat) (acc : Word) (start remQ : Nat), acc.length = start → k * cost ≤ remQ →
      (evalBuildAux evalBit k acc start remQ).1 = buildWordPure f k acc start ∧
      remQ - k * cost ≤ (evalBuildAux evalBit k acc start remQ).2.2
  | 0, _, _, _, _, _ => by simp [evalBuildAux, buildWordPure]
  | k + 1, acc, start, remQ, hlen, hrem => by
      have hcost : cost ≤ remQ := by
        have h1 : 1 * cost ≤ (k + 1) * cost := Nat.mul_le_mul_right cost (Nat.succ_pos k)
        rw [Nat.one_mul] at h1; omega
      obtain ⟨hb, hrem1⟩ := hstep acc start remQ hlen hcost
      rcases h1eq : evalBit acc start remQ with ⟨b, qs₁, rem₁⟩
      simp only [h1eq] at hb hrem1
      subst hb
      have hrem_tail : k * cost ≤ rem₁ := by rw [Nat.succ_mul] at hrem; omega
      have hlen' : (acc ++ [f acc start]).length = start + 1 := by simp [hlen]
      obtain ⟨ih_w, ih_rem⟩ := evalBuildAux_exact evalBit f cost hstep k (acc ++ [f acc start])
        (start + 1) rem₁ hlen' hrem_tail
      rcases h2eq : evalBuildAux evalBit k (acc ++ [f acc start]) (start + 1) rem₁ with ⟨acc', qs₂, rem₂⟩
      simp only [h2eq] at ih_w ih_rem
      simp only [evalBuildAux, buildWordPure, h1eq, h2eq, ih_w]
      exact ⟨trivial, by have hsm : (k + 1) * cost = k * cost + cost := Nat.succ_mul k cost; omega⟩

/-! ### Computable Enumeration of All Syntactic Programs and Machines -/

/-- Decode a single `OracleInstr` from a natural number. -/
def decodeInstr (n : Nat) : OracleInstr :=
  let (tag, payload) := Nat.unpair n
  match tag % 12 with
  | 0 => .halt (payload % 2 == 1)
  | 1 => .nop payload
  | 2 => let (f, rest) := Nat.unpair payload; let (t, e) := Nat.unpair rest; .readX f t e
  | 3 => .resetX payload
  | 4 => let (f, rest) := Nat.unpair payload; let (t, e) := Nat.unpair rest; .readAux f t e
  | 5 => .resetAux payload
  | 6 => let (b, nxt) := Nat.unpair payload; .pushQ (b % 2 == 1) nxt
  | 7 => .popQ payload
  | 8 => .clearQ payload
  | 9 => let (b, nxt) := Nat.unpair payload; .pushW (b % 2 == 1) nxt
  | 10 => let (f, rest) := Nat.unpair payload; let (t, e) := Nat.unpair rest; .popW f t e
  | _ => let (f, t) := Nat.unpair payload; .query f t

/-- Encode an `OracleInstr` into `Nat`. -/
def encodeInstr : OracleInstr → Nat
  | .halt b => Nat.pair 0 (if b then 1 else 0)
  | .nop nxt => Nat.pair 1 nxt
  | .readX f t e => Nat.pair 2 (Nat.pair f (Nat.pair t e))
  | .resetX nxt => Nat.pair 3 nxt
  | .readAux f t e => Nat.pair 4 (Nat.pair f (Nat.pair t e))
  | .resetAux nxt => Nat.pair 5 nxt
  | .pushQ b nxt => Nat.pair 6 (Nat.pair (if b then 1 else 0) nxt)
  | .popQ nxt => Nat.pair 7 nxt
  | .clearQ nxt => Nat.pair 8 nxt
  | .pushW b nxt => Nat.pair 9 (Nat.pair (if b then 1 else 0) nxt)
  | .popW f t e => Nat.pair 10 (Nat.pair f (Nat.pair t e))
  | .query f t => Nat.pair 11 (Nat.pair f t)

/-- `decodeInstr (encodeInstr instr) = instr`. -/
theorem decodeInstr_encodeInstr (instr : OracleInstr) :
    decodeInstr (encodeInstr instr) = instr := by
  cases instr with
  | halt b => cases b <;> simp [encodeInstr, decodeInstr]
  | nop _ | readX _ _ _ | resetX _ | readAux _ _ _ | resetAux _
  | popQ _ | clearQ _ | popW _ _ _ | query _ _ => simp [encodeInstr, decodeInstr]
  | pushQ b _ => cases b <;> simp [encodeInstr, decodeInstr]
  | pushW b _ => cases b <;> simp [encodeInstr, decodeInstr]

/-- Decode a list of `len` natural numbers from `n`. -/
def decodeNatList : Nat → Nat → List Nat
  | 0, _ => []
  | len + 1, n => let (hd, tl) := Nat.unpair n; hd :: decodeNatList len tl

/-- Encode a list of natural numbers into `Nat`. -/
def encodeNatList : List Nat → Nat
  | [] => 0
  | hd :: tl => Nat.pair hd (encodeNatList tl)

/-- `decodeNatList l.length (encodeNatList l) = l`. -/
theorem decodeNatList_encodeNatList (l : List Nat) :
    decodeNatList l.length (encodeNatList l) = l := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp [encodeNatList, decodeNatList, ih]

/-- Decode a `Word` from `Nat`. -/
def decodeWord (n : Nat) : Word :=
  let (len, body) := Nat.unpair n
  (decodeNatList len body).map (fun b => b % 2 == 1)

/-- Encode a `Word` into `Nat`. -/
def encodeWord (w : Word) : Nat :=
  Nat.pair w.length (encodeNatList (w.map (fun b => if b then 1 else 0)))

/-- `decodeWord (encodeWord w) = w`. -/
theorem decodeWord_encodeWord (w : Word) : decodeWord (encodeWord w) = w := by
  unfold decodeWord encodeWord
  simp only [Nat.unpair_pair]
  have hlen : (w.map (fun b => if b then 1 else 0)).length = w.length := by simp
  rw [← hlen, decodeNatList_encodeNatList, List.map_map]
  have hid : ((fun b => b % 2 == 1) ∘ (fun b => if b then 1 else 0)) = id := by
    funext b; cases b <;> rfl
  rw [hid, List.map_id]

/-- Decode a `PolyBound` from `Nat`. -/
def decodePoly (n : Nat) : PolyBound :=
  let (c, rest) := Nat.unpair n
  let (d, k) := Nat.unpair rest
  ⟨c, d, k⟩

/-- Encode a `PolyBound` into `Nat`. -/
def encodePoly (p : PolyBound) : Nat :=
  Nat.pair p.coeff (Nat.pair p.deg p.const)

/-- `decodePoly (encodePoly p) = p`. -/
theorem decodePoly_encodePoly (p : PolyBound) : decodePoly (encodePoly p) = p := by
  cases p; simp [decodePoly, encodePoly]

/-- Fuel-bounded computable decoder for `WordExpr`. -/
def decodeWordExprFuel : Nat → Nat → WordExpr
  | 0, _ => .varX
  | fuel + 1, n =>
      let (tag, payload) := Nat.unpair n
      match tag % 13 with
      | 0 => .varX
      | 1 => .varAux
      | 2 => .constW (decodeWord payload)
      | 3 => let (a, b) := Nat.unpair payload; .append (decodeWordExprFuel fuel a) (decodeWordExprFuel fuel b)
      | 4 => .selfDelimE (decodeWordExprFuel fuel payload)
      | 5 => let (a, b) := Nat.unpair payload; .pairE (decodeWordExprFuel fuel a) (decodeWordExprFuel fuel b)
      | 6 => .fstE (decodeWordExprFuel fuel payload)
      | 7 => .sndE (decodeWordExprFuel fuel payload)
      | 8 => let (a, b) := Nat.unpair payload; .xorE (decodeWordExprFuel fuel a) (decodeWordExprFuel fuel b)
      | 9 =>
          let (a, rest) := Nat.unpair payload; let (p, b) := Nat.unpair rest
          .takePoly (decodeWordExprFuel fuel a) (decodePoly p) (decodeWordExprFuel fuel b)
      | 10 =>
          let (a, rest) := Nat.unpair payload; let (p, b) := Nat.unpair rest
          .blockSlice (decodeWordExprFuel fuel a) (decodePoly p) (decodeWordExprFuel fuel b)
      | 11 =>
          let (a, p) := Nat.unpair payload
          .padNextPow2 (decodeWordExprFuel fuel a) (decodePoly p)
      | _ =>
          let (a, rest) := Nat.unpair payload; let (p, b) := Nat.unpair rest
          .takeNextPow2 (decodeWordExprFuel fuel a) (decodePoly p) (decodeWordExprFuel fuel b)

/-- Syntactic depth of a `WordExpr` (sufficient fuel for decoding). -/
def wordExprDepth : WordExpr → Nat
  | .varX | .varAux | .constW _ => 1
  | .selfDelimE e | .fstE e | .sndE e | .padNextPow2 e _ => wordExprDepth e + 1
  | .append e₁ e₂ | .pairE e₁ e₂ | .xorE e₁ e₂
  | .takePoly e₁ _ e₂ | .blockSlice e₁ _ e₂ | .takeNextPow2 e₁ _ e₂ =>
      max (wordExprDepth e₁) (wordExprDepth e₂) + 1

/-- Encode a `WordExpr` into `Nat`. -/
def encodeWordExpr : WordExpr → Nat
  | .varX => Nat.pair 0 0
  | .varAux => Nat.pair 1 0
  | .constW w => Nat.pair 2 (encodeWord w)
  | .append e₁ e₂ => Nat.pair 3 (Nat.pair (encodeWordExpr e₁) (encodeWordExpr e₂))
  | .selfDelimE e => Nat.pair 4 (encodeWordExpr e)
  | .pairE e₁ e₂ => Nat.pair 5 (Nat.pair (encodeWordExpr e₁) (encodeWordExpr e₂))
  | .fstE e => Nat.pair 6 (encodeWordExpr e)
  | .sndE e => Nat.pair 7 (encodeWordExpr e)
  | .xorE e₁ e₂ => Nat.pair 8 (Nat.pair (encodeWordExpr e₁) (encodeWordExpr e₂))
  | .takePoly a p b => Nat.pair 9 (Nat.pair (encodeWordExpr a) (Nat.pair (encodePoly p) (encodeWordExpr b)))
  | .blockSlice a p b => Nat.pair 10 (Nat.pair (encodeWordExpr a) (Nat.pair (encodePoly p) (encodeWordExpr b)))
  | .padNextPow2 a p => Nat.pair 11 (Nat.pair (encodeWordExpr a) (encodePoly p))
  | .takeNextPow2 a p b => Nat.pair 12 (Nat.pair (encodeWordExpr a) (Nat.pair (encodePoly p) (encodeWordExpr b)))

/-- `decodeWordExprFuel` recovers `e` whenever `wordExprDepth e ≤ fuel`. -/
theorem decodeWordExprFuel_encodeWordExpr (e : WordExpr) :
    ∀ fuel, wordExprDepth e ≤ fuel → decodeWordExprFuel fuel (encodeWordExpr e) = e := by
  induction e with
  | varX | varAux =>
      intro fuel hf; cases fuel with
      | zero => simp [wordExprDepth] at hf
      | succ f => simp [decodeWordExprFuel, encodeWordExpr]
  | constW w =>
      intro fuel hf; cases fuel with
      | zero => simp [wordExprDepth] at hf
      | succ f => simp [decodeWordExprFuel, encodeWordExpr, decodeWord_encodeWord]
  | append _ _ ih₁ ih₂ | pairE _ _ ih₁ ih₂ | xorE _ _ ih₁ ih₂ =>
      intro fuel hf; cases fuel with
      | zero => simp [wordExprDepth] at hf
      | succ f =>
          simp only [wordExprDepth] at hf
          simp [decodeWordExprFuel, encodeWordExpr, ih₁ f (by omega), ih₂ f (by omega)]
  | selfDelimE _ ih | fstE _ ih | sndE _ ih =>
      intro fuel hf; cases fuel with
      | zero => simp [wordExprDepth] at hf
      | succ f =>
          simp only [wordExprDepth] at hf
          simp [decodeWordExprFuel, encodeWordExpr, ih f (by omega)]
  | takePoly _ _ _ iha ihb | blockSlice _ _ _ iha ihb | takeNextPow2 _ _ _ iha ihb =>
      intro fuel hf; cases fuel with
      | zero => simp [wordExprDepth] at hf
      | succ f =>
          simp only [wordExprDepth] at hf
          simp [decodeWordExprFuel, encodeWordExpr, iha f (by omega), ihb f (by omega),
            decodePoly_encodePoly]
  | padNextPow2 _ _ iha =>
      intro fuel hf; cases fuel with
      | zero => simp [wordExprDepth] at hf
      | succ f =>
          simp only [wordExprDepth] at hf
          simp [decodeWordExprFuel, encodeWordExpr, iha f (by omega), decodePoly_encodePoly]

/-- Decode a `WordExpr` from a single `Nat` pairing `(fuel, code)`. -/
def decodeWordExpr (n : Nat) : WordExpr :=
  let (fuel, code) := Nat.unpair n
  decodeWordExprFuel fuel code

/-- Surjectivity of `decodeWordExpr`. -/
theorem decodeWordExpr_surj (e : WordExpr) : ∃ n, decodeWordExpr n = e :=
  ⟨Nat.pair (wordExprDepth e) (encodeWordExpr e), by
    simp [decodeWordExpr, decodeWordExprFuel_encodeWordExpr e _ (le_refl _)]⟩

/-- Fuel-bounded computable decoder for `OracleProg`. -/
def decodeProgFuel : Nat → Nat → OracleProg
  | 0, _ => .constB false
  | fuel + 1, n =>
      let (tag, payload) := Nat.unpair n
      match tag % 15 with
      | 0 =>
          let (len, body) := Nat.unpair payload
          .tape ((decodeNatList len body).map decodeInstr)
      | 1 => .constB (payload % 2 == 1)
      | 2 => .isUnaryX
      | 3 => let (a, b) := Nat.unpair payload; .eqExpr (decodeWordExpr a) (decodeWordExpr b)
      | 4 => .query (decodeWordExpr payload)
      | 5 => .notP (decodeProgFuel fuel payload)
      | 6 => let (a, b) := Nat.unpair payload; .andP (decodeProgFuel fuel a) (decodeProgFuel fuel b)
      | 7 => let (a, b) := Nat.unpair payload; .orP (decodeProgFuel fuel a) (decodeProgFuel fuel b)
      | 8 =>
          let (a, rest) := Nat.unpair payload; let (b, c) := Nat.unpair rest
          .iteP (decodeProgFuel fuel a) (decodeProgFuel fuel b) (decodeProgFuel fuel c)
      | 9 =>
          let (a, rest) := Nat.unpair payload; let (p, b) := Nat.unpair rest
          .forOr (decodeWordExpr a) (decodePoly p) (decodeProgFuel fuel b)
      | 10 =>
          let (a, rest) := Nat.unpair payload; let (p, b) := Nat.unpair rest
          .forAnd (decodeWordExpr a) (decodePoly p) (decodeProgFuel fuel b)
      | 11 =>
          let (a, rest) := Nat.unpair payload; let (p, b) := Nat.unpair rest
          .forMaj (decodeWordExpr a) (decodePoly p) (decodeProgFuel fuel b)
      | 12 =>
          let (a, rest) := Nat.unpair payload; let (b, c) := Nat.unpair rest
          .withInputs (decodeWordExpr a) (decodeWordExpr b) (decodeProgFuel fuel c)
      | 13 =>
          let (p, b) := Nat.unpair payload
          .subClock (decodePoly p) (decodeProgFuel fuel b)
      | _ =>
          let (a, rest) := Nat.unpair payload; let (p, rest2) := Nat.unpair rest
          let (b, c) := Nat.unpair rest2
          .buildAux (decodeWordExpr a) (decodePoly p) (decodeProgFuel fuel b) (decodeProgFuel fuel c)

/-- Syntactic depth of an `OracleProg`. -/
def progDepth : OracleProg → Nat
  | .tape _ | .constB _ | .isUnaryX | .eqExpr _ _ | .query _ => 1
  | .notP p | .forOr _ _ p | .forAnd _ _ p | .forMaj _ _ p
  | .withInputs _ _ p | .subClock _ p => progDepth p + 1
  | .andP p₁ p₂ | .orP p₁ p₂ | .buildAux _ _ p₁ p₂ => max (progDepth p₁) (progDepth p₂) + 1
  | .iteP c t f => max (progDepth c) (max (progDepth t) (progDepth f)) + 1

/-- Encode an `OracleProg` into `Nat`. -/
def encodeProgCode : OracleProg → Nat
  | .tape instrs => Nat.pair 0 (Nat.pair instrs.length (encodeNatList (instrs.map encodeInstr)))
  | .constB b => Nat.pair 1 (if b then 1 else 0)
  | .isUnaryX => Nat.pair 2 0
  | .eqExpr a b =>
      Nat.pair 3 (Nat.pair (Nat.pair (wordExprDepth a) (encodeWordExpr a))
        (Nat.pair (wordExprDepth b) (encodeWordExpr b)))
  | .query e => Nat.pair 4 (Nat.pair (wordExprDepth e) (encodeWordExpr e))
  | .notP p => Nat.pair 5 (encodeProgCode p)
  | .andP a b => Nat.pair 6 (Nat.pair (encodeProgCode a) (encodeProgCode b))
  | .orP a b => Nat.pair 7 (Nat.pair (encodeProgCode a) (encodeProgCode b))
  | .iteP c t f => Nat.pair 8 (Nat.pair (encodeProgCode c) (Nat.pair (encodeProgCode t) (encodeProgCode f)))
  | .forOr a p b =>
      Nat.pair 9 (Nat.pair (Nat.pair (wordExprDepth a) (encodeWordExpr a))
        (Nat.pair (encodePoly p) (encodeProgCode b)))
  | .forAnd a p b =>
      Nat.pair 10 (Nat.pair (Nat.pair (wordExprDepth a) (encodeWordExpr a))
        (Nat.pair (encodePoly p) (encodeProgCode b)))
  | .forMaj a p b =>
      Nat.pair 11 (Nat.pair (Nat.pair (wordExprDepth a) (encodeWordExpr a))
        (Nat.pair (encodePoly p) (encodeProgCode b)))
  | .withInputs a b c =>
      Nat.pair 12 (Nat.pair (Nat.pair (wordExprDepth a) (encodeWordExpr a))
        (Nat.pair (Nat.pair (wordExprDepth b) (encodeWordExpr b)) (encodeProgCode c)))
  | .subClock p b => Nat.pair 13 (Nat.pair (encodePoly p) (encodeProgCode b))
  | .buildAux a p b c =>
      Nat.pair 14 (Nat.pair (Nat.pair (wordExprDepth a) (encodeWordExpr a))
        (Nat.pair (encodePoly p) (Nat.pair (encodeProgCode b) (encodeProgCode c))))

/-- `decodeProgFuel` recovers `p` whenever `progDepth p ≤ fuel`. -/
theorem decodeProgFuel_encodeProgCode (p : OracleProg) :
    ∀ fuel, progDepth p ≤ fuel → decodeProgFuel fuel (encodeProgCode p) = p := by
  induction p with
  | tape instrs =>
      intro fuel hf; cases fuel with
      | zero => simp [progDepth] at hf
      | succ f =>
          simp only [decodeProgFuel, encodeProgCode, Nat.unpair_pair, Nat.zero_mod]
          have hlen : (instrs.map encodeInstr).length = instrs.length := by simp
          rw [← hlen, decodeNatList_encodeNatList, List.map_map]
          have hid : decodeInstr ∘ encodeInstr = id := funext decodeInstr_encodeInstr
          rw [hid, List.map_id]
  | constB b =>
      intro fuel hf; cases fuel with
      | zero => simp [progDepth] at hf
      | succ f => cases b <;> simp [decodeProgFuel, encodeProgCode]
  | isUnaryX =>
      intro fuel hf; cases fuel with
      | zero => simp [progDepth] at hf
      | succ f => simp [decodeProgFuel, encodeProgCode]
  | eqExpr a b =>
      intro fuel hf; cases fuel with
      | zero => simp [progDepth] at hf
      | succ f =>
          simp [decodeProgFuel, encodeProgCode, decodeWordExpr,
            decodeWordExprFuel_encodeWordExpr a _ (le_refl _),
            decodeWordExprFuel_encodeWordExpr b _ (le_refl _)]
  | query e =>
      intro fuel hf; cases fuel with
      | zero => simp [progDepth] at hf
      | succ f =>
          simp [decodeProgFuel, encodeProgCode, decodeWordExpr,
            decodeWordExprFuel_encodeWordExpr e _ (le_refl _)]
  | notP p ih =>
      intro fuel hf; cases fuel with
      | zero => simp [progDepth] at hf
      | succ f => simp only [progDepth] at hf; simp [decodeProgFuel, encodeProgCode, ih f (by omega)]
  | andP _ _ iha ihb | orP _ _ iha ihb =>
      intro fuel hf; cases fuel with
      | zero => simp [progDepth] at hf
      | succ f =>
          simp only [progDepth] at hf
          simp [decodeProgFuel, encodeProgCode, iha f (by omega), ihb f (by omega)]
  | iteP _ _ _ ihc iht ihf =>
      intro fuel hf; cases fuel with
      | zero => simp [progDepth] at hf
      | succ fl =>
          simp only [progDepth] at hf
          simp [decodeProgFuel, encodeProgCode, ihc fl (by omega), iht fl (by omega), ihf fl (by omega)]
  | forOr a _ _ ihb | forAnd a _ _ ihb | forMaj a _ _ ihb =>
      intro fuel hf; cases fuel with
      | zero => simp [progDepth] at hf
      | succ fl =>
          simp only [progDepth] at hf
          simp [decodeProgFuel, encodeProgCode, decodeWordExpr,
            decodeWordExprFuel_encodeWordExpr a _ (le_refl _), decodePoly_encodePoly, ihb fl (by omega)]
  | withInputs a b c ihc =>
      intro fuel hf; cases fuel with
      | zero => simp [progDepth] at hf
      | succ fl =>
          simp only [progDepth] at hf
          simp [decodeProgFuel, encodeProgCode, decodeWordExpr,
            decodeWordExprFuel_encodeWordExpr a _ (le_refl _),
            decodeWordExprFuel_encodeWordExpr b _ (le_refl _), ihc fl (by omega)]
  | subClock p b ihb =>
      intro fuel hf; cases fuel with
      | zero => simp [progDepth] at hf
      | succ fl =>
          simp only [progDepth] at hf
          simp [decodeProgFuel, encodeProgCode, decodePoly_encodePoly, ihb fl (by omega)]
  | buildAux a p b c ihb ihc =>
      intro fuel hf; cases fuel with
      | zero => simp [progDepth] at hf
      | succ fl =>
          simp only [progDepth] at hf
          simp [decodeProgFuel, encodeProgCode, decodeWordExpr,
            decodeWordExprFuel_encodeWordExpr a _ (le_refl _), decodePoly_encodePoly,
            ihb fl (by omega), ihc fl (by omega)]

/-- Computable surjection from `Nat` to `OracleProg`. -/
def decodeProg (n : Nat) : OracleProg :=
  let (fuel, code) := Nat.unpair n
  decodeProgFuel fuel code

/-- Computable encoder from `OracleProg` to `Nat`. -/
def encodeProg (p : OracleProg) : Nat :=
  Nat.pair (progDepth p) (encodeProgCode p)

/-- `decodeProg (encodeProg p) = p`. -/
theorem decodeProg_encodeProg (p : OracleProg) : decodeProg (encodeProg p) = p := by
  simp [decodeProg, encodeProg, decodeProgFuel_encodeProgCode p _ (le_refl _)]

/-! ## Section 3: Concrete Clocked Oracle Machines and Relativized Classes -/

/-- Base clocked oracle machine carrying a syntactic `OracleProg`, a polynomial step/query clock
`timeBound`, and a polynomial auxiliary-tape length bound `auxBound`. -/
structure OracleMach where
  -- Syntactic oracle program.
  prog : OracleProg
  -- Polynomial step and query-length clock.
  timeBound : PolyBound
  -- Polynomial auxiliary (randomness/witness) length bound.
  auxBound : PolyBound
  deriving DecidableEq, Repr

/-- Deterministic clocked polynomial-time oracle machine (empty auxiliary tape). -/
structure DetOracleMach where
  -- Syntactic oracle program.
  prog : OracleProg
  -- Polynomial step and query-length clock.
  timeBound : PolyBound
  deriving DecidableEq, Repr

/-- Probabilistic clocked polynomial-time oracle machine with uniform `coinBound.eval |x|`-bit
random tape. -/
structure ProbOracleMach where
  -- Syntactic oracle program.
  prog : OracleProg
  -- Polynomial step and query-length clock.
  timeBound : PolyBound
  -- Polynomial random-bit length bound.
  coinBound : PolyBound
  deriving DecidableEq, Repr

/-- Nondeterministic clocked polynomial-time oracle machine with `witBound.eval |x|`-bit witness
tape. -/
structure NPOracleMach where
  -- Syntactic oracle program.
  prog : OracleProg
  -- Polynomial step and query-length clock.
  timeBound : PolyBound
  -- Polynomial witness length bound.
  witBound : PolyBound
  deriving DecidableEq, Repr

/-- Syntactic polynomial-space oracle program AST extending `OracleProg` with bounded-space
quantifier and counting loops over fixed-length bitstrings. -/
inductive PSPACEProg : Type
  | base (p : OracleProg) (timeBound : PolyBound)
  | existsWord (len : PolyBound) (body : OracleProg) (timeBound : PolyBound)
  | thresholdWord (len : PolyBound) (num den : Nat) (body : OracleProg) (timeBound : PolyBound)
  deriving DecidableEq, Repr

/-- Explicit workspace usage of a `PSPACEProg` on input length `n` (recording query/work space
plus iterated-word and binary-counter bit budgets). -/
def PSPACEProg.spaceUsed : PSPACEProg → Nat → Nat
  | .base _ t, n => t.eval n
  | .existsWord len _ t, n => len.eval n + t.eval n + 1
  | .thresholdWord len _ _ _ t, n => 2 * len.eval n + t.eval n + 2

/-- Evaluate a `PSPACEProg` on oracle `O` and input `x`. -/
def PSPACEProg.eval (O : Oracle) (x : Word) : PSPACEProg → Bool
  | .base p t =>
      (evalProg O (t.eval x.length) x [] 0 p (t.eval x.length)).1
  | .existsWord len body t =>
      decide (∃ w : Fin (2 ^ (len.eval x.length)),
        (evalProg O (t.eval x.length) x (finToWord (len.eval x.length) w) 0 body (t.eval x.length)).1 = true)
  | .thresholdWord len num den body t =>
      let cnt := (Finset.univ.filter fun w : Fin (2 ^ (len.eval x.length)) =>
        (evalProg O (t.eval x.length) x (finToWord (len.eval x.length) w) 0 body (t.eval x.length)).1 = true).card
      decide (num * 2 ^ (len.eval x.length) ≤ den * cnt)

/-- Polynomial-space clocked oracle machine with an explicit polynomial space certificate. -/
structure PSPACEOracleMach where
  -- Syntactic polynomial-space oracle program.
  prog : PSPACEProg
  -- Polynomial space bound dominating `prog.spaceUsed`.
  spaceBound : PolyBound
  -- Proof that workspace usage stays within `spaceBound` on every input length.
  space_ok : ∀ n : Nat, prog.spaceUsed n ≤ spaceBound.eval n

/-- Embed `DetOracleMach` into `OracleMach`. -/
def DetOracleMach.toOracleMach (M : DetOracleMach) : OracleMach :=
  ⟨M.prog, M.timeBound, PolyBound.ofConst 0⟩

/-- Embed `ProbOracleMach` into `OracleMach`. -/
def ProbOracleMach.toOracleMach (M : ProbOracleMach) : OracleMach :=
  ⟨M.prog, M.timeBound, M.coinBound⟩

/-- Embed `NPOracleMach` into `OracleMach`. -/
def NPOracleMach.toOracleMach (M : NPOracleMach) : OracleMach :=
  ⟨M.prog, M.timeBound, M.witBound⟩

/-- Output of deterministic machine `M` on oracle `O` and input `x`. -/
def DetOracleMach.eval (M : DetOracleMach) (O : Oracle) (x : Word) : Bool :=
  (evalProg O (M.timeBound.eval x.length) x [] 0 M.prog (M.timeBound.eval x.length)).1

/-- Query trace of deterministic machine `M` on oracle `O` and input `x`. -/
def DetOracleMach.trace (M : DetOracleMach) (O : Oracle) (x : Word) : List Word :=
  (evalProg O (M.timeBound.eval x.length) x [] 0 M.prog (M.timeBound.eval x.length)).2.1

/-- Deterministic query-count bound. -/
theorem DetOracleMach.trace_length_le (M : DetOracleMach) (O : Oracle) (x : Word) :
    (M.trace O x).length ≤ M.timeBound.eval x.length :=
  evalProg_query_count_le O _ x [] 0 M.prog _

/-- Deterministic query-length bound. -/
theorem DetOracleMach.trace_word_length_le (M : DetOracleMach) (O : Oracle) (x : Word)
    {q : Word} (hq : q ∈ M.trace O x) :
    q.length ≤ M.timeBound.eval x.length :=
  evalProg_query_length_le O _ x [] 0 M.prog _ hq

/-- Deterministic oracle locality. -/
theorem DetOracleMach.eval_congr_on_trace (M : DetOracleMach) (O₁ O₂ : Oracle) (x : Word)
    (hagree : ∀ q ∈ M.trace O₁ x, O₁ q = O₂ q) :
    M.eval O₁ x = M.eval O₂ x ∧ M.trace O₁ x = M.trace O₂ x := by
  have h := evalProg_congr_on_trace O₁ O₂ M.prog (M.timeBound.eval x.length) x [] 0
    (M.timeBound.eval x.length) hagree
  exact ⟨congrArg Prod.fst h, congrArg (fun t => t.2.1) h⟩

/-- Output of probabilistic machine `M` on oracle `O`, input `x`, and random coin string `r`. -/
def ProbOracleMach.evalAt (M : ProbOracleMach) (O : Oracle) (x : Word)
    (r : Fin (2 ^ (M.coinBound.eval x.length))) : Bool :=
  (evalProg O (M.timeBound.eval x.length) x (finToWord (M.coinBound.eval x.length) r) 0
    M.prog (M.timeBound.eval x.length)).1

/-- Query trace of probabilistic machine `M` on `(O, x, r)`. -/
def ProbOracleMach.traceAt (M : ProbOracleMach) (O : Oracle) (x : Word)
    (r : Fin (2 ^ (M.coinBound.eval x.length))) : List Word :=
  (evalProg O (M.timeBound.eval x.length) x (finToWord (M.coinBound.eval x.length) r) 0
    M.prog (M.timeBound.eval x.length)).2.1

/-- Probabilistic per-run query-count bound. -/
theorem ProbOracleMach.traceAt_length_le (M : ProbOracleMach) (O : Oracle) (x : Word)
    (r : Fin (2 ^ (M.coinBound.eval x.length))) :
    (M.traceAt O x r).length ≤ M.timeBound.eval x.length :=
  evalProg_query_count_le O _ x _ 0 M.prog _

/-- Probabilistic per-run query-length bound. -/
theorem ProbOracleMach.traceAt_word_length_le (M : ProbOracleMach) (O : Oracle) (x : Word)
    (r : Fin (2 ^ (M.coinBound.eval x.length))) {q : Word} (hq : q ∈ M.traceAt O x r) :
    q.length ≤ M.timeBound.eval x.length :=
  evalProg_query_length_le O _ x _ 0 M.prog _ hq

/-- Probabilistic per-run oracle locality. -/
theorem ProbOracleMach.evalAt_congr_on_trace (M : ProbOracleMach) (O₁ O₂ : Oracle) (x : Word)
    (r : Fin (2 ^ (M.coinBound.eval x.length)))
    (hagree : ∀ q ∈ M.traceAt O₁ x r, O₁ q = O₂ q) :
    M.evalAt O₁ x r = M.evalAt O₂ x r :=
  congrArg Prod.fst (evalProg_congr_on_trace O₁ O₂ M.prog (M.timeBound.eval x.length) x
    (finToWord (M.coinBound.eval x.length) r) 0 (M.timeBound.eval x.length) hagree)

/-- Number of accepting random coin strings of `ProbOracleMach M` on `(O, x)`. -/
def ProbOracleMach.accCount (M : ProbOracleMach) (O : Oracle) (x : Word) : Nat :=
  (Finset.univ.filter fun r : Fin (2 ^ (M.coinBound.eval x.length)) =>
    M.evalAt O x r = true).card

/-- Exact rational acceptance probability `Pr_r[M^O(x, r) = true]`. -/
def ProbOracleMach.accProb (M : ProbOracleMach) (O : Oracle) (x : Word) : ℚ :=
  (M.accCount O x : ℚ) / (2 ^ (M.coinBound.eval x.length) : ℚ)

/-- Acceptance probability is nonnegative. -/
theorem ProbOracleMach.accProb_nonneg (M : ProbOracleMach) (O : Oracle) (x : Word) :
    0 ≤ M.accProb O x := by
  unfold ProbOracleMach.accProb; positivity

/-- Acceptance probability is at most `1`. -/
theorem ProbOracleMach.accProb_le_one (M : ProbOracleMach) (O : Oracle) (x : Word) :
    M.accProb O x ≤ 1 := by
  unfold ProbOracleMach.accProb ProbOracleMach.accCount
  have hle : (Finset.univ.filter fun r : Fin (2 ^ (M.coinBound.eval x.length)) =>
      M.evalAt O x r = true).card ≤ 2 ^ (M.coinBound.eval x.length) := by
    calc _ ≤ (Finset.univ : Finset (Fin (2 ^ (M.coinBound.eval x.length)))).card :=
          Finset.card_filter_le _ _
      _ = 2 ^ (M.coinBound.eval x.length) := by simp
  have hpos : (0 : ℚ) < (2 ^ (M.coinBound.eval x.length) : ℚ) := by positivity
  rw [div_le_one hpos]
  exact_mod_cast hle

/-- Acceptance probability is invariant under oracle changes outside lengths `≤ M.timeBound.eval |x|`. -/
theorem ProbOracleMach.accProb_congr_of_agree_le (M : ProbOracleMach) (O₁ O₂ : Oracle) (x : Word)
    (hagree : ∀ q : Word, q.length ≤ M.timeBound.eval x.length → O₁ q = O₂ q) :
    M.accProb O₁ x = M.accProb O₂ x := by
  unfold ProbOracleMach.accProb ProbOracleMach.accCount
  apply congrArg (fun k : Nat => (k : ℚ) / (2 ^ (M.coinBound.eval x.length) : ℚ))
  apply congrArg Finset.card
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [M.evalAt_congr_on_trace O₁ O₂ x r (fun q hq => hagree q (M.traceAt_word_length_le O₁ x r hq))]

/-- `accProb = 0` iff every coin string rejects. -/
theorem ProbOracleMach.accProb_eq_zero_iff (M : ProbOracleMach) (O : Oracle) (x : Word) :
    M.accProb O x = 0 ↔ ∀ r : Fin (2 ^ (M.coinBound.eval x.length)), M.evalAt O x r = false := by
  unfold ProbOracleMach.accProb ProbOracleMach.accCount
  have hne : (2 ^ (M.coinBound.eval x.length) : ℚ) ≠ 0 := by positivity
  rw [div_eq_zero_iff]
  simp only [hne, or_false, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_imp_iff, Bool.not_eq_true]

/-- `accProb = 1` iff every coin string accepts. -/
theorem ProbOracleMach.accProb_eq_one_iff (M : ProbOracleMach) (O : Oracle) (x : Word) :
    M.accProb O x = 1 ↔ ∀ r : Fin (2 ^ (M.coinBound.eval x.length)), M.evalAt O x r = true := by
  unfold ProbOracleMach.accProb ProbOracleMach.accCount
  have hne : (2 ^ (M.coinBound.eval x.length) : ℚ) ≠ 0 := by positivity
  rw [div_eq_one_iff_eq hne]
  constructor
  · intro h r
    have hnat : (Finset.univ.filter fun r : Fin (2 ^ (M.coinBound.eval x.length)) =>
        M.evalAt O x r = true).card =
        (Finset.univ : Finset (Fin (2 ^ (M.coinBound.eval x.length)))).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast h
    have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hnat.symm)
    have hmem : r ∈ Finset.univ.filter fun r : Fin (2 ^ (M.coinBound.eval x.length)) =>
        M.evalAt O x r = true := by rw [heq]; exact Finset.mem_univ r
    exact (Finset.mem_filter.mp hmem).2
  · intro hall
    have hflt : (Finset.univ.filter fun r : Fin (2 ^ (M.coinBound.eval x.length)) =>
        M.evalAt O x r = true) = Finset.univ := by ext r; simp [hall r]
    rw [hflt, Finset.card_univ, Fintype.card_fin]; simp

/-- `accProb ≥ 1/2` iff `2 ^ coinBound ≤ 2 * accCount`. -/
theorem ProbOracleMach.accProb_ge_half_iff (M : ProbOracleMach) (O : Oracle) (x : Word) :
    (1 / 2 : ℚ) ≤ M.accProb O x ↔ 2 ^ (M.coinBound.eval x.length) ≤ 2 * M.accCount O x := by
  unfold ProbOracleMach.accProb
  have hpos : (0 : ℚ) < (2 ^ (M.coinBound.eval x.length) : ℚ) := by positivity
  rw [div_le_div_iff₀ (by norm_num) hpos]
  constructor
  · intro h
    have h' : (2 ^ (M.coinBound.eval x.length) : ℚ) ≤ 2 * (M.accCount O x : ℚ) := by linarith
    exact_mod_cast h'
  · intro h
    have h' : (2 ^ (M.coinBound.eval x.length) : ℚ) ≤ 2 * (M.accCount O x : ℚ) := by exact_mod_cast h
    linarith

/-- Evaluate a nondeterministic machine `M` on oracle `O`, input `x`, and witness `w`. -/
def NPOracleMach.evalAt (M : NPOracleMach) (O : Oracle) (x : Word)
    (w : Fin (2 ^ (M.witBound.eval x.length))) : Bool :=
  (evalProg O (M.timeBound.eval x.length) x (finToWord (M.witBound.eval x.length) w) 0
    M.prog (M.timeBound.eval x.length)).1

/-- Query trace of nondeterministic machine `M` on `(O, x, w)`. -/
def NPOracleMach.traceAt (M : NPOracleMach) (O : Oracle) (x : Word)
    (w : Fin (2 ^ (M.witBound.eval x.length))) : List Word :=
  (evalProg O (M.timeBound.eval x.length) x (finToWord (M.witBound.eval x.length) w) 0
    M.prog (M.timeBound.eval x.length)).2.1

/-- Nondeterministic per-witness query-count bound. -/
theorem NPOracleMach.traceAt_length_le (M : NPOracleMach) (O : Oracle) (x : Word)
    (w : Fin (2 ^ (M.witBound.eval x.length))) :
    (M.traceAt O x w).length ≤ M.timeBound.eval x.length :=
  evalProg_query_count_le O _ x _ 0 M.prog _

/-- Nondeterministic per-witness query-length bound. -/
theorem NPOracleMach.traceAt_word_length_le (M : NPOracleMach) (O : Oracle) (x : Word)
    (w : Fin (2 ^ (M.witBound.eval x.length))) {q : Word} (hq : q ∈ M.traceAt O x w) :
    q.length ≤ M.timeBound.eval x.length :=
  evalProg_query_length_le O _ x _ 0 M.prog _ hq

/-- Nondeterministic per-witness oracle locality. -/
theorem NPOracleMach.evalAt_congr_on_trace (M : NPOracleMach) (O₁ O₂ : Oracle) (x : Word)
    (w : Fin (2 ^ (M.witBound.eval x.length)))
    (hagree : ∀ q ∈ M.traceAt O₁ x w, O₁ q = O₂ q) :
    M.evalAt O₁ x w = M.evalAt O₂ x w :=
  congrArg Prod.fst (evalProg_congr_on_trace O₁ O₂ M.prog (M.timeBound.eval x.length) x
    (finToWord (M.witBound.eval x.length) w) 0 (M.timeBound.eval x.length) hagree)

/-- Nondeterministic acceptance predicate. -/
def NPOracleMach.accepts (M : NPOracleMach) (O : Oracle) (x : Word) : Prop :=
  ∃ w : Fin (2 ^ (M.witBound.eval x.length)), M.evalAt O x w = true

/-- Decidable Boolean acceptance of `NPOracleMach M` on `(O, x)`. -/
def NPOracleMach.acceptsBool (M : NPOracleMach) (O : Oracle) (x : Word) : Bool :=
  decide (∃ w : Fin (2 ^ (M.witBound.eval x.length)), M.evalAt O x w = true)

/-- `NPOracleMach.acceptsBool` reflects `NPOracleMach.accepts`. -/
theorem NPOracleMach.acceptsBool_iff (M : NPOracleMach) (O : Oracle) (x : Word) :
    M.acceptsBool O x = true ↔ M.accepts O x := by
  simp [NPOracleMach.acceptsBool, NPOracleMach.accepts]

/-- Acceptance of `NPOracleMach M` is invariant under oracle changes outside lengths
`≤ M.timeBound.eval |x|`. -/
theorem NPOracleMach.accepts_congr_of_agree_le (M : NPOracleMach) (O₁ O₂ : Oracle) (x : Word)
    (hagree : ∀ q : Word, q.length ≤ M.timeBound.eval x.length → O₁ q = O₂ q) :
    M.accepts O₁ x ↔ M.accepts O₂ x := by
  unfold NPOracleMach.accepts
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, (M.evalAt_congr_on_trace O₁ O₂ x w
      (fun q hq => hagree q (M.traceAt_word_length_le O₁ x w hq))).symm.trans hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, (M.evalAt_congr_on_trace O₂ O₁ x w
      (fun q hq => (hagree q (M.traceAt_word_length_le O₂ x w hq)).symm)).symm.trans hw⟩

/-- Computable enumeration of all `OracleMach`s. -/
def enumOracleMach (n : Nat) : OracleMach :=
  let (p, rest) := Nat.unpair n; let (t, a) := Nat.unpair rest
  ⟨decodeProg p, decodePoly t, decodePoly a⟩

/-- Surjectivity of `enumOracleMach`. -/
theorem enumOracleMach_surj (M : OracleMach) : ∃ n : Nat, enumOracleMach n = M := by
  refine ⟨Nat.pair (encodeProg M.prog) (Nat.pair (encodePoly M.timeBound) (encodePoly M.auxBound)), ?_⟩
  cases M; simp [enumOracleMach, decodeProg_encodeProg, decodePoly_encodePoly]

/-- Computable enumeration of all `DetOracleMach`s. -/
def enumDetOracleMach (n : Nat) : DetOracleMach :=
  let (p, t) := Nat.unpair n
  ⟨decodeProg p, decodePoly t⟩

/-- Surjectivity of `enumDetOracleMach`. -/
theorem enumDetOracleMach_surj (M : DetOracleMach) : ∃ n : Nat, enumDetOracleMach n = M := by
  refine ⟨Nat.pair (encodeProg M.prog) (encodePoly M.timeBound), ?_⟩
  cases M; simp [enumDetOracleMach, decodeProg_encodeProg, decodePoly_encodePoly]

/-- Computable enumeration of all `ProbOracleMach`s. -/
def enumProbOracleMach (n : Nat) : ProbOracleMach :=
  let (p, rest) := Nat.unpair n; let (t, c) := Nat.unpair rest
  ⟨decodeProg p, decodePoly t, decodePoly c⟩

/-- Surjectivity of `enumProbOracleMach`. -/
theorem enumProbOracleMach_surj (M : ProbOracleMach) : ∃ n : Nat, enumProbOracleMach n = M := by
  refine ⟨Nat.pair (encodeProg M.prog) (Nat.pair (encodePoly M.timeBound) (encodePoly M.coinBound)), ?_⟩
  cases M; simp [enumProbOracleMach, decodeProg_encodeProg, decodePoly_encodePoly]

/-- Computable enumeration of all `NPOracleMach`s. -/
def enumNPOracleMach (n : Nat) : NPOracleMach :=
  let (p, rest) := Nat.unpair n; let (t, w) := Nat.unpair rest
  ⟨decodeProg p, decodePoly t, decodePoly w⟩

/-- Surjectivity of `enumNPOracleMach`. -/
theorem enumNPOracleMach_surj (M : NPOracleMach) : ∃ n : Nat, enumNPOracleMach n = M := by
  refine ⟨Nat.pair (encodeProg M.prog) (Nat.pair (encodePoly M.timeBound) (encodePoly M.witBound)), ?_⟩
  cases M; simp [enumNPOracleMach, decodeProg_encodeProg, decodePoly_encodePoly]

/-- **Relativized `P^A` (`InPRel A L`):** `L` is decided by a clocked deterministic polynomial-time
oracle machine with oracle `A`. -/
def InPRel (A : Oracle) (L : Lang) : Prop :=
  ∃ M : DetOracleMach, ∀ x : Word, M.eval A x = L x

/-- **Relativized `RP^A` (`InRPRel A L`):** One-sided bounded-error probabilistic polynomial time:
- `L x = true → Pr_r[M^A(x, r) = true] ≥ 1/2`,
- `L x = false → ∀ r, M^A(x, r) = false`. -/
def InRPRel (A : Oracle) (L : Lang) : Prop :=
  ∃ M : ProbOracleMach, ∀ x : Word,
    (L x = true → (1 / 2 : ℚ) ≤ M.accProb A x) ∧
    (L x = false → ∀ r : Fin (2 ^ (M.coinBound.eval x.length)), M.evalAt A x r = false)

/-- **Relativized `coRP^A` (`InCoRPRel A L`):** Complement of `RP^A`. -/
def InCoRPRel (A : Oracle) (L : Lang) : Prop :=
  InRPRel A (compLang L)

/-- **Relativized `ZPP^A` (`InZPPRel A L`):** Zero-error probabilistic polynomial time
(`RP^A ∩ coRP^A`). -/
def InZPPRel (A : Oracle) (L : Lang) : Prop :=
  InRPRel A L ∧ InCoRPRel A L

/-- **Relativized `BPP^A` (`InBPPRel A L`):** Bounded two-sided error (`≥ 2/3` on `true`,
`≤ 1/3` on `false`). -/
def InBPPRel (A : Oracle) (L : Lang) : Prop :=
  ∃ M : ProbOracleMach, ∀ x : Word,
    (L x = true → (2 / 3 : ℚ) ≤ M.accProb A x) ∧
    (L x = false → M.accProb A x ≤ (1 / 3 : ℚ))

/-- **Relativized `NP^A` (`InNPRel A L`):** Nondeterministic polynomial time with oracle `A`. -/
def InNPRel (A : Oracle) (L : Lang) : Prop :=
  ∃ M : NPOracleMach, ∀ x : Word, L x = true ↔ M.accepts A x

/-- **Relativized `PSPACE^A` (`InPSPACERel A L`):** Polynomial-space oracle computation. -/
def InPSPACERel (A : Oracle) (L : Lang) : Prop :=
  ∃ M : PSPACEOracleMach, ∀ x : Word, M.prog.eval A x = L x

/-! ### Universal Relativized Class Inclusions -/

/-- Deterministically complementing a `DetOracleMach` via `.notP`. -/
def DetOracleMach.complement (M : DetOracleMach) : DetOracleMach :=
  ⟨.notP M.prog, M.timeBound⟩

/-- `DetOracleMach.complement` evaluates to the exact Boolean negation of `M`. -/
@[simp] theorem DetOracleMach.eval_complement (M : DetOracleMach) (O : Oracle) (x : Word) :
    M.complement.eval O x = !M.eval O x := rfl

/-- `P^A` is closed under complement. -/
theorem inPRel_comp {A : Oracle} {L : Lang} (h : InPRel A L) : InPRel A (compLang L) := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M.complement, fun x => by simp [compLang, hM x]⟩

/-- Embed a `DetOracleMach` into a zero-coin `ProbOracleMach`. -/
def DetOracleMach.toProb (M : DetOracleMach) : ProbOracleMach :=
  ⟨M.prog, M.timeBound, PolyBound.ofConst 0⟩

/-- On every coin string `r : Fin (2 ^ 0)`, `M.toProb.evalAt O x r = M.eval O x`. -/
theorem DetOracleMach.toProb_evalAt (M : DetOracleMach) (O : Oracle) (x : Word)
    (r : Fin (2 ^ (M.toProb.coinBound.eval x.length))) :
    M.toProb.evalAt O x r = M.eval O x := by
  have hlen : M.toProb.coinBound.eval x.length = 0 := by simp [DetOracleMach.toProb]
  unfold ProbOracleMach.evalAt DetOracleMach.eval
  change (evalProg O (M.timeBound.eval x.length) x (finToWord 0 _) 0 M.prog _).1 = _
  rfl

/-- **`P^A ⊆ RP^A` for every oracle `A`.** -/
theorem inPRel_subset_inRPRel {A : Oracle} {L : Lang} (h : InPRel A L) : InRPRel A L := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M.toProb, fun x => ⟨fun hx => ?_, fun hx r => ?_⟩⟩
  · have hone : M.toProb.accProb A x = 1 :=
      (M.toProb.accProb_eq_one_iff A x).mpr (fun r => by rw [M.toProb_evalAt, hM x, hx])
    rw [hone]
    norm_num
  · rw [M.toProb_evalAt, hM x, hx]

/-- **`P^A ⊆ ZPP^A` for every oracle `A`.** -/
theorem inPRel_subset_inZPPRel {A : Oracle} {L : Lang} (h : InPRel A L) : InZPPRel A L :=
  ⟨inPRel_subset_inRPRel h, inPRel_subset_inRPRel (inPRel_comp h)⟩

/-- **`ZPP^A ⊆ RP^A` for every oracle `A`.** -/
theorem inZPPRel_subset_inRPRel {A : Oracle} {L : Lang} (h : InZPPRel A L) : InRPRel A L := h.1

/-- **`ZPP^A ⊆ coRP^A` for every oracle `A`.** -/
theorem inZPPRel_subset_inCoRPRel {A : Oracle} {L : Lang} (h : InZPPRel A L) : InCoRPRel A L := h.2

/-- **`RP^A ⊆ NP^A` for every oracle `A`.** -/
theorem inRPRel_subset_inNPRel {A : Oracle} {L : Lang} (h : InRPRel A L) : InNPRel A L := by
  obtain ⟨M, hM⟩ := h
  refine ⟨⟨M.prog, M.timeBound, M.coinBound⟩, fun x => ?_⟩
  constructor
  · intro hx
    have hprob := (hM x).1 hx
    have hge := (M.accProb_ge_half_iff A x).mp hprob
    have hpos : 0 < 2 ^ (M.coinBound.eval x.length) := Nat.two_pow_pos _
    have hcard : 0 < M.accCount A x := by omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hcard
    exact ⟨r, (Finset.mem_filter.mp hr).2⟩
  · rintro ⟨w, hw⟩
    by_contra hne
    have hfalse : L x = false := Bool.eq_false_iff.mpr hne
    have hrej := (hM x).2 hfalse w
    change M.evalAt A x w = true at hw
    rw [hrej] at hw
    cases hw

/-- **`P^A ⊆ PSPACE^A` for every oracle `A`.** -/
theorem inPRel_subset_inPSPACERel {A : Oracle} {L : Lang} (h : InPRel A L) : InPSPACERel A L := by
  obtain ⟨M, hM⟩ := h
  exact ⟨⟨.base M.prog M.timeBound, M.timeBound, fun _ => le_refl _⟩, fun x => hM x⟩

/-- **`NP^A ⊆ PSPACE^A` for every oracle `A`.** -/
theorem inNPRel_subset_inPSPACERel {A : Oracle} {L : Lang} (h : InNPRel A L) : InPSPACERel A L := by
  obtain ⟨M, hM⟩ := h
  refine ⟨⟨.existsWord M.witBound M.prog M.timeBound,
      (M.witBound.add M.timeBound).addConst 1, fun n => ?_⟩, fun x => ?_⟩
  · simp only [PSPACEProg.spaceUsed, PolyBound.eval_addConst]
    have hadd := M.witBound.le_eval_add M.timeBound n
    omega
  · simp only [PSPACEProg.eval]
    cases hL : L x with
    | true =>
        exact decide_eq_true ((hM x).mp hL)
    | false =>
        apply decide_eq_false
        intro hex
        have ht := (hM x).mpr hex
        rw [hL] at ht
        cases ht

/-- **`BPP^A ⊆ PSPACE^A` for every oracle `A`.** -/
theorem inBPPRel_subset_inPSPACERel {A : Oracle} {L : Lang} (h : InBPPRel A L) :
    InPSPACERel A L := by
  obtain ⟨M, hM⟩ := h
  refine ⟨⟨.thresholdWord M.coinBound 1 2 M.prog M.timeBound,
      ((M.coinBound.scale 2).add M.timeBound).addConst 2, fun n => ?_⟩, fun x => ?_⟩
  · simp only [PSPACEProg.spaceUsed, PolyBound.eval_addConst]
    have hadd := (M.coinBound.scale 2).le_eval_add M.timeBound n
    simp only [PolyBound.eval_scale] at hadd
    omega
  · simp only [PSPACEProg.eval]
    have hpos : (0 : ℚ) < (2 ^ (M.coinBound.eval x.length) : ℚ) := by positivity
    cases hL : L x with
    | true =>
        have hp : (1 / 2 : ℚ) ≤ M.accProb A x := le_trans (by norm_num) ((hM x).1 hL)
        have hnat := (M.accProb_ge_half_iff A x).mp hp
        apply decide_eq_true
        rw [Nat.one_mul]
        exact hnat
    | false =>
        have hp : M.accProb A x ≤ (1 / 3 : ℚ) := (hM x).2 hL
        have hlt : M.accProb A x < (1 / 2 : ℚ) := lt_of_le_of_lt hp (by norm_num)
        apply decide_eq_false
        intro hge
        have hge' : 2 ^ (M.coinBound.eval x.length) ≤ 2 * M.accCount A x := by
          rwa [Nat.one_mul] at hge
        have hprob : (1 / 2 : ℚ) ≤ M.accProb A x := (M.accProb_ge_half_iff A x).mpr hge'
        linarith

/-! ## Section 4: One-Sided Error Amplification, `RP^A ⊆ BPP^A`, and `P^A = NP^A` Collapse -/

/-- Construct the `repBound`-fold independent `OR`-amplification of a `ProbOracleMach M`,
running `M` on `repBound.eval |x|` independent `M.coinBound.eval |x|`-bit coin blocks. -/
def orAmplifyMach (M : ProbOracleMach) (repBound : PolyBound) : ProbOracleMach where
  prog :=
    .forOr .varX repBound
      (.withInputs .varX (.blockSlice .varX M.coinBound .varAux)
        (.subClock M.timeBound M.prog))
  timeBound := (repBound.mul M.timeBound).add M.timeBound
  coinBound := repBound.mul M.coinBound

/-- Construct the `repBound`-fold independent majority amplification of a `ProbOracleMach M`,
accepting iff at least half of the `repBound.eval |x|` independent runs accept. -/
def majAmplifyMach (M : ProbOracleMach) (repBound : PolyBound) : ProbOracleMach where
  prog :=
    .forMaj .varX repBound
      (.withInputs .varX (.blockSlice .varX M.coinBound .varAux)
        (.subClock M.timeBound M.prog))
  timeBound := (repBound.mul M.timeBound).add M.timeBound
  coinBound := repBound.mul M.coinBound

/-- Shared per-iteration block-slice evaluation lemma for both `orAmplifyMach` and
`majAmplifyMach`. -/
theorem blockLoop_exact_count (M : ProbOracleMach) (repBound : PolyBound) (O : Oracle) (x : Word)
    (r : Fin (2 ^ ((repBound.mul M.coinBound).eval x.length))) :
    (evalLoop
      (fun idx rem =>
        evalProg O (((repBound.mul M.timeBound).add M.timeBound).eval x.length) x
          (finToWord ((repBound.mul M.coinBound).eval x.length) r) idx
          (.withInputs .varX (.blockSlice .varX M.coinBound .varAux)
            (.subClock M.timeBound M.prog)) rem)
      (repBound.eval x.length) 0 (((repBound.mul M.timeBound).add M.timeBound).eval x.length)).1 =
    (Finset.univ.filter fun j : Fin (repBound.eval x.length) =>
      M.evalAt O x (splitCoins (repBound.eval x.length) (M.coinBound.eval x.length)
        (truncCoins (repBound.le_eval_mul M.coinBound x.length) r) j) = true).card := by
  set k := repBound.eval x.length
  set m := M.coinBound.eval x.length
  set T := M.timeBound.eval x.length
  set rem0 := ((repBound.mul M.timeBound).add M.timeBound).eval x.length
  have hT_le_rem0 : T ≤ rem0 := by
    have h2 := (repBound.mul M.timeBound).le_eval_add M.timeBound x.length
    exact Nat.le_trans (Nat.le_add_left _ _) h2
  have hkT_le_rem0 : k * T ≤ rem0 := by
    have h1 : k * T ≤ (repBound.mul M.timeBound).eval x.length :=
      repBound.le_eval_mul M.timeBound x.length
    have h2 := (repBound.mul M.timeBound).le_eval_add M.timeBound x.length
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ _) h2)
  have hkm_le : k * m ≤ (repBound.mul M.coinBound).eval x.length :=
    repBound.le_eval_mul M.coinBound x.length
  let rPref : Fin (2 ^ (k * m)) := truncCoins hkm_le r
  have hslice : ∀ (idx : Nat) (hidx : idx < k),
      ((finToWord ((repBound.mul M.coinBound).eval x.length) r).drop (idx * m)).take m =
        finToWord m (splitCoins k m rPref ⟨idx, hidx⟩) := by
    intro idx hidx
    have hpref := take_finToWord_eq_truncCoins hkm_le r
    have htake : (((finToWord ((repBound.mul M.coinBound).eval x.length) r).take (k * m)).drop
        (idx * m)).take m =
        ((finToWord ((repBound.mul M.coinBound).eval x.length) r).drop (idx * m)).take m := by
      rw [List.drop_take, List.take_take]
      congr 1
      have hsub : idx * m + m ≤ k * m := by
        calc idx * m + m = (idx + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ k * m := Nat.mul_le_mul_right m hidx
      omega
    rw [← htake, hpref]
    exact slice_finToWord_eq_splitCoins k m rPref ⟨idx, hidx⟩
  let f : Nat → Bool := fun idx =>
    (evalProg O T x
      (((finToWord ((repBound.mul M.coinBound).eval x.length) r).drop (idx * m)).take m)
      0 M.prog T).1
  have hstep : ∀ idx rem, T ≤ rem →
      (evalProg O rem0 x (finToWord ((repBound.mul M.coinBound).eval x.length) r) idx
        (.withInputs .varX (.blockSlice .varX M.coinBound .varAux) (.subClock M.timeBound M.prog))
        rem).1 = f idx ∧
      rem - T ≤ (evalProg O rem0 x (finToWord ((repBound.mul M.coinBound).eval x.length) r) idx
        (.withInputs .varX (.blockSlice .varX M.coinBound .varAux) (.subClock M.timeBound M.prog))
        rem).2.2 := by
    intro idx rem hrem
    have hmin1 : min rem (M.timeBound.eval x.length) = M.timeBound.eval x.length :=
      Nat.min_eq_right hrem
    have hmin2 : min rem0 (M.timeBound.eval x.length) = M.timeBound.eval x.length :=
      Nat.min_eq_right hT_le_rem0
    have hb := evalProg_bounds O M.prog T x
      (((finToWord ((repBound.mul M.coinBound).eval x.length) r).drop (idx * m)).take m) 0 T
    rcases heq : evalProg O T x
        (((finToWord ((repBound.mul M.coinBound).eval x.length) r).drop (idx * m)).take m)
        0 M.prog T with ⟨b, qs, subRem⟩
    simp only [heq] at hb
    simp only [evalProg, evalWordExpr, hmin1, hmin2, f]
    change (evalProg O T x
        (((finToWord ((repBound.mul M.coinBound).eval x.length) r).drop (idx * m)).take m)
        0 M.prog T).1 =
        (evalProg O T x
          (((finToWord ((repBound.mul M.coinBound).eval x.length) r).drop (idx * m)).take m)
          0 M.prog T).1 ∧
      rem - T ≤ rem - (T - (evalProg O T x
        (((finToWord ((repBound.mul M.coinBound).eval x.length) r).drop (idx * m)).take m)
        0 M.prog T).2.2)
    simp only [heq]
    exact ⟨trivial, by omega⟩
  have hcnt := (evalLoop_exact_count
    (fun idx rem =>
      evalProg O rem0 x (finToWord ((repBound.mul M.coinBound).eval x.length) r) idx
        (.withInputs .varX (.blockSlice .varX M.coinBound .varAux)
          (.subClock M.timeBound M.prog)) rem)
    f T hstep k 0 rem0 hkT_le_rem0).1
  rw [hcnt]
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_add]
  change f j.val = true ↔ M.evalAt O x (splitCoins k m rPref j) = true
  simp only [f, ProbOracleMach.evalAt, hslice j.val j.isLt]
  rfl

/-- Exact single-run characterization of `orAmplifyMach M repBound`: accepts iff at least one
of the first `repBound.eval |x|` independent coin blocks makes `M` accept. -/
theorem orAmplifyMach_evalAt (M : ProbOracleMach) (repBound : PolyBound) (O : Oracle) (x : Word)
    (r : Fin (2 ^ ((orAmplifyMach M repBound).coinBound.eval x.length))) :
    (orAmplifyMach M repBound).evalAt O x r = true ↔
      ∃ j : Fin (repBound.eval x.length),
        M.evalAt O x (splitCoins (repBound.eval x.length) (M.coinBound.eval x.length)
          (truncCoins (repBound.le_eval_mul M.coinBound x.length) r) j) = true := by
  have heq : (orAmplifyMach M repBound).evalAt O x r =
      decide (0 < (evalLoop
        (fun idx rem =>
          evalProg O (((repBound.mul M.timeBound).add M.timeBound).eval x.length) x
            (finToWord ((repBound.mul M.coinBound).eval x.length) r) idx
            (.withInputs .varX (.blockSlice .varX M.coinBound .varAux)
              (.subClock M.timeBound M.prog)) rem)
        (repBound.eval x.length) 0 (((repBound.mul M.timeBound).add M.timeBound).eval x.length)).1) := rfl
  rw [heq, decide_eq_true_eq, blockLoop_exact_count M repBound O x r, Finset.card_pos]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

/-- Partitioning `Fin n` by a Boolean predicate `p` sums to `n`. -/
private theorem card_filter_true_add_false {n : Nat} (p : Fin n → Bool) :
    (Finset.univ.filter fun y : Fin n => p y = true).card +
      (Finset.univ.filter fun y : Fin n => p y = false).card = n := by
  have hdisj : Disjoint (Finset.univ.filter fun y : Fin n => p y = true)
      (Finset.univ.filter fun y : Fin n => p y = false) := by
    rw [Finset.disjoint_left]; intro y h1 h2
    have b1 := (Finset.mem_filter.mp h1).2; have b2 := (Finset.mem_filter.mp h2).2
    rw [b1] at b2; cases b2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.univ.filter fun y : Fin n => p y = true) ∪
      (Finset.univ.filter fun y : Fin n => p y = false) = Finset.univ := by
    ext y; cases hy : p y <;> simp [hy]
  rw [hunion, Finset.card_univ, Fintype.card_fin]

/-- Exact acceptance probability formula for `orAmplifyMach`:
`1 - Pr[orAmplifyMach accepts] = (1 - Pr[M accepts]) ^ (repBound.eval |x|)`. -/
theorem orAmplifyMach_accProb (M : ProbOracleMach) (repBound : PolyBound) (O : Oracle) (x : Word) :
    1 - (orAmplifyMach M repBound).accProb O x =
      (1 - M.accProb O x) ^ (repBound.eval x.length) := by
  set k := repBound.eval x.length
  set m := M.coinBound.eval x.length
  have hkm : k * m ≤ (orAmplifyMach M repBound).coinBound.eval x.length :=
    repBound.le_eval_mul M.coinBound x.length
  let P : Fin (2 ^ (k * m)) → Bool := fun rPref =>
    decide (∃ j : Fin k, M.evalAt O x (splitCoins k m rPref j) = true)
  have hprob_eq : (orAmplifyMach M repBound).accProb O x =
      ((Finset.univ.filter fun rPref : Fin (2 ^ (k * m)) => P rPref = true).card : ℚ) /
        (2 ^ (k * m) : ℚ) := by
    rw [← prob_truncCoins hkm P]
    have hcard : (orAmplifyMach M repBound).accCount O x =
        (Finset.univ.filter fun r : Fin (2 ^ ((orAmplifyMach M repBound).coinBound.eval x.length)) =>
          P (truncCoins hkm r) = true).card := by
      unfold ProbOracleMach.accCount
      apply congrArg Finset.card
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, decide_eq_true_eq]
      exact orAmplifyMach_evalAt M repBound O x r
    unfold ProbOracleMach.accProb
    exact congrArg (fun c : Nat => (c : ℚ) / (2 ^ ((orAmplifyMach M repBound).coinBound.eval x.length) : ℚ))
      hcard
  rw [hprob_eq]
  have hcomp_big :
      (Finset.univ.filter fun rPref : Fin (2 ^ (k * m)) => P rPref = true).card +
      (Finset.univ.filter fun rPref : Fin (2 ^ (k * m)) => P rPref = false).card = 2 ^ (k * m) :=
    card_filter_true_add_false P
  have hcomp_small :
      M.accCount O x +
      (Finset.univ.filter fun y : Fin (2 ^ m) => M.evalAt O x y = false).card = 2 ^ m :=
    card_filter_true_add_false (fun y : Fin (2 ^ m) => M.evalAt O x y)
  have hfalse_eq :
      (Finset.univ.filter fun rPref : Fin (2 ^ (k * m)) => P rPref = false).card =
      (Finset.univ.filter fun y : Fin (2 ^ m) => M.evalAt O x y = false).card ^ k := by
    rw [← card_filter_all_false_splitCoins k m (M.evalAt O x)]
    apply congrArg Finset.card
    ext rPref
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, decide_eq_false_iff_not, not_exists,
      Bool.not_eq_true]
  have h2km : (2 ^ (k * m) : ℚ) = ((2 ^ m : ℚ)) ^ k := by
    rw [← pow_mul, mul_comm]
  have h2m_ne : (2 ^ m : ℚ) ≠ 0 := by positivity
  have h2km_ne : (2 ^ (k * m) : ℚ) ≠ 0 := by positivity
  have hbig_q :
      ((Finset.univ.filter fun rPref : Fin (2 ^ (k * m)) => P rPref = true).card : ℚ) +
      ((Finset.univ.filter fun rPref : Fin (2 ^ (k * m)) => P rPref = false).card : ℚ) =
      (2 ^ (k * m) : ℚ) := by exact_mod_cast hcomp_big
  have hsmall_q :
      (M.accCount O x : ℚ) +
      ((Finset.univ.filter fun y : Fin (2 ^ m) => M.evalAt O x y = false).card : ℚ) =
      (2 ^ m : ℚ) := by exact_mod_cast hcomp_small
  have hfalse_q :
      ((Finset.univ.filter fun rPref : Fin (2 ^ (k * m)) => P rPref = false).card : ℚ) =
      ((Finset.univ.filter fun y : Fin (2 ^ m) => M.evalAt O x y = false).card : ℚ) ^ k := by
    exact_mod_cast hfalse_eq
  unfold ProbOracleMach.accProb
  have hlhs : 1 - ((Finset.univ.filter fun rPref : Fin (2 ^ (k * m)) => P rPref = true).card : ℚ) /
      (2 ^ (k * m) : ℚ) =
      ((Finset.univ.filter fun rPref : Fin (2 ^ (k * m)) => P rPref = false).card : ℚ) /
      (2 ^ (k * m) : ℚ) := by
    field_simp [h2km_ne]; linarith
  have hrhs : 1 - (M.accCount O x : ℚ) / (2 ^ m : ℚ) =
      ((Finset.univ.filter fun y : Fin (2 ^ m) => M.evalAt O x y = false).card : ℚ) /
      (2 ^ m : ℚ) := by
    field_simp [h2m_ne]; linarith
  rw [hlhs, hrhs, div_pow, hfalse_q, h2km]

/-- **`RP^A` Constant-Run Error Amplification (`rack82_rp_amplification`):**
Every `L ∈ InRPRel A` admits for every `k : Nat` a clocked `ProbOracleMach M'` amplifying
one-sided acceptance from `1/2` to `1 - (1/2)^k` while preserving exact zero false positives. -/
theorem rack82_rp_amplification {A : Oracle} {L : Lang} (hL : InRPRel A L) (k : Nat) :
    ∃ M' : ProbOracleMach, ∀ x : Word,
      (L x = true → 1 - (1 / 2 : ℚ) ^ k ≤ M'.accProb A x) ∧
      (L x = false → ∀ r : Fin (2 ^ (M'.coinBound.eval x.length)), M'.evalAt A x r = false) := by
  obtain ⟨M, hM⟩ := hL
  refine ⟨orAmplifyMach M (PolyBound.ofConst k), fun x => ⟨fun hx => ?_, fun hx r => ?_⟩⟩
  · have hp := (hM x).1 hx
    have hform := orAmplifyMach_accProb M (PolyBound.ofConst k) A x
    simp only [PolyBound.eval_ofConst] at hform
    have hsub : 1 - M.accProb A x ≤ (1 / 2 : ℚ) := by linarith
    have hnonneg : 0 ≤ 1 - M.accProb A x := by linarith [M.accProb_le_one A x]
    have hpow : (1 - M.accProb A x) ^ k ≤ (1 / 2 : ℚ) ^ k := pow_le_pow_left₀ hnonneg hsub k
    linarith
  · rw [Bool.eq_false_iff]
    intro ht
    obtain ⟨j, hj⟩ := (orAmplifyMach_evalAt M (PolyBound.ofConst k) A x r).mp ht
    rw [(hM x).2 hx _] at hj
    cases hj

/-- Elementary Bernoulli inequality: `(1 - 1 / d) ^ d ≤ 1 / 2` for every natural `d ≥ 1`. -/
theorem one_sub_inv_pow_le_half {d : Nat} (hd : 1 ≤ d) :
    (1 - (1 : ℚ) / (d : ℚ)) ^ d ≤ (1 / 2 : ℚ) := by
  by_cases hd1 : d = 1
  · subst hd1; norm_num
  · have hd2 : 2 ≤ d := by omega
    have hdm1_pos : (0 : ℚ) < (d : ℚ) - 1 := by
      have : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd2
      linarith
    have hd_pos : (0 : ℚ) < (d : ℚ) := by positivity
    let a : ℚ := 1 / ((d : ℚ) - 1)
    have ha_nonneg : 0 ≤ a := by positivity
    have hbern : ∀ n : Nat, 1 + (n : ℚ) * a ≤ (1 + a) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
          rw [pow_succ]
          push_cast
          have hka : 0 ≤ (k : ℚ) * a * a := by positivity
          nlinarith
    have hge2 : (2 : ℚ) ≤ (1 + a) ^ d := by
      have hda : (1 : ℚ) ≤ (d : ℚ) * a := by
        dsimp only [a]
        rw [mul_one_div, one_le_div hdm1_pos]
        linarith
      linarith [hbern d]
    have hmul1 : (1 - (1 : ℚ) / (d : ℚ)) * (1 + a) = 1 := by
      dsimp only [a]
      field_simp [ne_of_gt hd_pos, ne_of_gt hdm1_pos]
      ring
    have hprod : (1 - (1 : ℚ) / (d : ℚ)) ^ d * (1 + a) ^ d = 1 := by
      rw [← mul_pow, hmul1, one_pow]
    have h1pa_pos : (0 : ℚ) < (1 + a) ^ d := by positivity
    have hnonneg : 0 ≤ (1 - (1 : ℚ) / (d : ℚ)) ^ d := by
      apply pow_nonneg
      have : (1 : ℚ) / (d : ℚ) ≤ 1 := by rw [div_le_one hd_pos]; exact_mod_cast hd
      linarith
    nlinarith

/-- **`RP^A` Polynomial-Gap Amplification (`rack82_rp_poly_amplification`):**
Any one-sided probabilistic machine achieving acceptance probability `≥ 1 / q(|x|)` on `L x = true`
(with `q.eval n ≥ 1`) and `0` on `L x = false` amplifies to standard `InRPRel A L` (`≥ 1/2`) in
`q(|x|)` independent runs. -/
theorem rack82_rp_poly_amplification {A : Oracle} {L : Lang} (M : ProbOracleMach) (q : PolyBound)
    (hq : ∀ n : Nat, 1 ≤ q.eval n)
    (hM : ∀ x : Word,
      (L x = true → (1 : ℚ) / (q.eval x.length : ℚ) ≤ M.accProb A x) ∧
      (L x = false → ∀ r : Fin (2 ^ (M.coinBound.eval x.length)), M.evalAt A x r = false)) :
    InRPRel A L := by
  refine ⟨orAmplifyMach M q, fun x => ⟨fun hx => ?_, fun hx r => ?_⟩⟩
  · have hp := (hM x).1 hx
    have hform := orAmplifyMach_accProb M q A x
    have hsub : 1 - M.accProb A x ≤ 1 - (1 : ℚ) / (q.eval x.length : ℚ) := by linarith
    have hnonneg : 0 ≤ 1 - M.accProb A x := by linarith [M.accProb_le_one A x]
    have hpow := pow_le_pow_left₀ hnonneg hsub (q.eval x.length)
    have hhalf := one_sub_inv_pow_le_half (hq x.length)
    linarith
  · rw [Bool.eq_false_iff]
    intro ht
    obtain ⟨j, hj⟩ := (orAmplifyMach_evalAt M q A x r).mp ht
    rw [(hM x).2 hx _] at hj
    cases hj

/-- **`RP^A ⊆ BPP^A` for every oracle `A` (`inRPRel_subset_inBPPRel`):**
Two independent runs amplify `1/2` to `3/4 ≥ 2/3` while keeping false positives at `0 ≤ 1/3`. -/
theorem inRPRel_subset_inBPPRel {A : Oracle} {L : Lang} (h : InRPRel A L) : InBPPRel A L := by
  obtain ⟨M', hM'⟩ := rack82_rp_amplification h 2
  refine ⟨M', fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h34 := (hM' x).1 hx
    linarith
  · have h0 : M'.accProb A x = 0 := (M'.accProb_eq_zero_iff A x).mpr ((hM' x).2 hx)
    rw [h0]; norm_num

/-- **Universal Relativized Inclusion Chain (`rack82_relativized_inclusion_chain`):**
For every oracle `A` and every language `L`:
`P^A ⊆ ZPP^A ⊆ RP^A ⊆ NP^A ⊆ PSPACE^A`, `RP^A ⊆ BPP^A ⊆ PSPACE^A`, and `ZPP^A ⊆ coRP^A`. -/
theorem rack82_relativized_inclusion_chain (A : Oracle) (L : Lang) :
    (InPRel A L → InZPPRel A L) ∧
    (InZPPRel A L → InRPRel A L) ∧
    (InZPPRel A L → InCoRPRel A L) ∧
    (InRPRel A L → InNPRel A L) ∧
    (InRPRel A L → InBPPRel A L) ∧
    (InNPRel A L → InPSPACERel A L) ∧
    (InBPPRel A L → InPSPACERel A L) :=
  ⟨inPRel_subset_inZPPRel, inZPPRel_subset_inRPRel, inZPPRel_subset_inCoRPRel,
   inRPRel_subset_inNPRel, inRPRel_subset_inBPPRel, inNPRel_subset_inPSPACERel,
   inBPPRel_subset_inPSPACERel⟩

/-! ### Rational MGF Chernoff Majority Amplification and Sipser–Lautemann Collapse -/

/-- Exact single-run characterization of `majAmplifyMach M repBound`: accepts iff at least half
of the first `repBound.eval |x|` independent coin blocks accept. -/
theorem majAmplifyMach_evalAt (M : ProbOracleMach) (repBound : PolyBound) (O : Oracle) (x : Word)
    (r : Fin (2 ^ ((majAmplifyMach M repBound).coinBound.eval x.length))) :
    (majAmplifyMach M repBound).evalAt O x r = true ↔
      repBound.eval x.length ≤
        2 * (Finset.univ.filter fun j : Fin (repBound.eval x.length) =>
          M.evalAt O x (splitCoins (repBound.eval x.length) (M.coinBound.eval x.length)
            (truncCoins (repBound.le_eval_mul M.coinBound x.length) r) j) = true).card := by
  have heq : (majAmplifyMach M repBound).evalAt O x r =
      decide (repBound.eval x.length ≤ 2 * (evalLoop
        (fun idx rem =>
          evalProg O (((repBound.mul M.timeBound).add M.timeBound).eval x.length) x
            (finToWord ((repBound.mul M.coinBound).eval x.length) r) idx
            (.withInputs .varX (.blockSlice .varX M.coinBound .varAux)
              (.subClock M.timeBound M.prog)) rem)
        (repBound.eval x.length) 0 (((repBound.mul M.timeBound).add M.timeBound).eval x.length)).1) := rfl
  rw [heq, decide_eq_true_eq, blockLoop_exact_count M repBound O x r]

/-- Purely rational MGF Chernoff upper bound for `2 * s` independent Bernoulli trials:
if `S ⊆ Fin (2 ^ m)` has density `p = |S| / 2^m`, then the fraction of tuples in
`Fin (2 ^ (2 * s * m))` with at least `s` coordinates in `S` is at most
`((1 + p) ^ 2 / 2) ^ s`. -/
theorem rational_chernoff_half (m s : Nat) (S : Finset (Fin (2 ^ m))) :
    ((Finset.univ.filter fun r : Fin (2 ^ (2 * s * m)) =>
      s ≤ (Finset.univ.filter fun j : Fin (2 * s) => splitCoins (2 * s) m r j ∈ S).card).card : ℚ) /
      (2 ^ (2 * s * m) : ℚ) ≤
    (((1 + (S.card : ℚ) / (2 ^ m : ℚ)) ^ 2 / 2) ^ s) := by
  let hits : (Fin (2 * s) → Fin (2 ^ m)) → Nat := fun f =>
    (Finset.univ.filter fun j : Fin (2 * s) => f j ∈ S).card
  let Bad : Finset (Fin (2 * s) → Fin (2 ^ m)) :=
    Finset.univ.filter fun f => s ≤ hits f
  have hcard_bij :
      (Finset.univ.filter fun r : Fin (2 ^ (2 * s * m)) =>
        s ≤ (Finset.univ.filter fun j : Fin (2 * s) => splitCoins (2 * s) m r j ∈ S).card).card =
      Bad.card := by
    refine Finset.card_bij (fun r _ => splitCoins (2 * s) m r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
    · intro r₁ _ r₂ _ h
      exact (splitCoinsEquiv (2 * s) m).injective h
    · intro f hf
      refine ⟨joinCoins (2 * s) m f, ?_, funext (splitCoins_joinCoins (2 * s) m f)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad, hits] at hf ⊢
      simpa only [splitCoins_joinCoins] using hf
  rw [hcard_bij]
  have hmgf_le : (Bad.card : ℚ) * (2 : ℚ) ^ s ≤
      ∑ f : Fin (2 * s) → Fin (2 ^ m), (2 : ℚ) ^ hits f := by
    calc (Bad.card : ℚ) * (2 : ℚ) ^ s
        = ∑ _f ∈ Bad, (2 : ℚ) ^ s := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ Bad, (2 : ℚ) ^ hits f := by
          apply Finset.sum_le_sum
          intro f hf
          have hge : s ≤ hits f := (Finset.mem_filter.mp hf).2
          exact pow_le_pow_right₀ (by norm_num) hge
      _ ≤ ∑ f : Fin (2 * s) → Fin (2 ^ m), (2 : ℚ) ^ hits f := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro f; positivity
  have hmgf_eq : ∑ f : Fin (2 * s) → Fin (2 ^ m), (2 : ℚ) ^ hits f =
      ((2 ^ m : ℚ) + (S.card : ℚ)) ^ (2 * s) := by
    have hprod_term : ∀ f : Fin (2 * s) → Fin (2 ^ m),
        (2 : ℚ) ^ hits f = ∏ j : Fin (2 * s), (if f j ∈ S then (2 : ℚ) else 1) := by
      intro f
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simp_rw [hprod_term]
    rw [← Fintype.prod_sum (fun (_ : Fin (2 * s)) (y : Fin (2 ^ m)) =>
      if y ∈ S then (2 : ℚ) else 1)]
    have hinner : ∑ y : Fin (2 ^ m), (if y ∈ S then (2 : ℚ) else 1) =
        (2 ^ m : ℚ) + (S.card : ℚ) := by
      have hsplit : ∀ y : Fin (2 ^ m),
          (if y ∈ S then (2 : ℚ) else 1) = 1 + (if y ∈ S then (1 : ℚ) else 0) := by
        intro y; by_cases hy : y ∈ S <;> simp [hy]; norm_num
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_boole]
      simp
    simp [hinner]
  rw [hmgf_eq] at hmgf_le
  have h2m_pos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
  have h2s_pos : (0 : ℚ) < (2 : ℚ) ^ s := by positivity
  have h2sm_pos : (0 : ℚ) < (2 ^ (2 * s * m) : ℚ) := by positivity
  have h2sm_eq : (2 ^ (2 * s * m) : ℚ) = ((2 ^ m : ℚ)) ^ (2 * s) := by
    rw [← pow_mul, mul_comm]
  rw [div_le_iff₀ h2sm_pos]
  have hstep : (Bad.card : ℚ) * (2 : ℚ) ^ s ≤
      (((1 + (S.card : ℚ) / (2 ^ m : ℚ)) ^ 2 / 2) ^ s * (2 ^ (2 * s * m) : ℚ)) * (2 : ℚ) ^ s := by
    have hrhs : (((1 + (S.card : ℚ) / (2 ^ m : ℚ)) ^ 2 / 2) ^ s * (2 ^ (2 * s * m) : ℚ)) *
        (2 : ℚ) ^ s = ((2 ^ m : ℚ) + (S.card : ℚ)) ^ (2 * s) := by
      rw [h2sm_eq, div_pow, ← pow_mul]
      have hne : (2 ^ m : ℚ) ≠ 0 := ne_of_gt h2m_pos
      have h1 : 1 + (S.card : ℚ) / (2 ^ m : ℚ) = ((2 ^ m : ℚ) + (S.card : ℚ)) / (2 ^ m : ℚ) := by
        field_simp [hne]
      rw [h1, div_pow]
      field_simp [hne, ne_of_gt h2s_pos]
    rw [hrhs]
    exact hmgf_le
  exact le_of_mul_le_mul_right hstep h2s_pos

/-- Corollary: `(8 / 9) ^ (6 * t) ≤ (1 / 2) ^ t` for every `t : Nat`. -/
theorem eight_ninths_six_pow_le_half_pow (t : Nat) :
    ((8 / 9 : ℚ) ^ (6 * t)) ≤ (1 / 2 : ℚ) ^ t := by
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  norm_num

/-- Amplifying a `BPP^A` machine `M` with `12 * tAmp(|x|)` independent majority repetitions drives
both two-sided error probabilities strictly below `(1 / 2) ^ (tAmp.eval |x|)` — in fact `≤ (1/2)^t`. -/
theorem majAmplify_bpp_error_le (M : ProbOracleMach) (tAmp : PolyBound) (O : Oracle) (x : Word) :
    let rep := tAmp.scale 12
    let M' := majAmplifyMach M rep
    (M.accProb O x ≤ 1 / 3 → M'.accProb O x ≤ (1 / 2 : ℚ) ^ (tAmp.eval x.length)) ∧
    ((2 / 3 : ℚ) ≤ M.accProb O x → 1 - M'.accProb O x ≤ (1 / 2 : ℚ) ^ (tAmp.eval x.length)) := by
  set t := tAmp.eval x.length
  set s := 6 * t
  set m := M.coinBound.eval x.length
  set rep := tAmp.scale 12
  have hrep : rep.eval x.length = 2 * s := by
    simp only [rep, PolyBound.eval_scale, s, t]; ring
  have hkm : rep.eval x.length * m ≤ (majAmplifyMach M rep).coinBound.eval x.length :=
    rep.le_eval_mul M.coinBound x.length
  constructor
  · intro hle
    let S : Finset (Fin (2 ^ m)) := Finset.univ.filter fun y => M.evalAt O x y = true
    have hS_dens : (S.card : ℚ) / (2 ^ m : ℚ) ≤ 1 / 3 := hle
    let P : Fin (2 ^ (2 * s * m)) → Bool := fun rPref =>
      decide (s ≤ (Finset.univ.filter fun j : Fin (2 * s) => splitCoins (2 * s) m rPref j ∈ S).card)
    have hkm2 : 2 * s * m ≤ (majAmplifyMach M rep).coinBound.eval x.length := hrep ▸ hkm
    have hprob_eq : (majAmplifyMach M rep).accProb O x =
        ((Finset.univ.filter fun rPref : Fin (2 ^ (2 * s * m)) => P rPref = true).card : ℚ) /
          (2 ^ (2 * s * m) : ℚ) := by
      rw [← prob_truncCoins hkm2 P]
      unfold ProbOracleMach.accProb ProbOracleMach.accCount
      apply congrArg (fun c : Nat => (c : ℚ) / (2 ^ ((majAmplifyMach M rep).coinBound.eval x.length) : ℚ))
      apply congrArg Finset.card
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, decide_eq_true_eq]
      rw [majAmplifyMach_evalAt M rep O x r]
      have hcast_card :
          (Finset.univ.filter fun j : Fin (rep.eval x.length) =>
            M.evalAt O x (splitCoins (rep.eval x.length) (M.coinBound.eval x.length)
              (truncCoins (rep.le_eval_mul M.coinBound x.length) r) j) = true).card =
          (Finset.univ.filter fun j : Fin (2 * s) =>
            splitCoins (2 * s) m (truncCoins hkm2 r) j ∈ S).card := by
        refine Finset.card_bij (fun j _ => j.cast hrep) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hj ⊢
          have heq : splitCoins (2 * s) m (truncCoins hkm2 r) (j.cast hrep) =
              splitCoins (rep.eval x.length) (M.coinBound.eval x.length)
                (truncCoins (rep.le_eval_mul M.coinBound x.length) r) j := by
            ext
            simp only [splitCoins, truncCoins, Fin.val_cast, hrep]
            rfl
          rw [heq]; exact hj
        · intro j₁ _ j₂ _ heq; ext; simpa using congrArg Fin.val heq
        · intro j hj
          refine ⟨j.cast hrep.symm, ?_, by ext; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hj ⊢
          have heq : splitCoins (rep.eval x.length) (M.coinBound.eval x.length)
                (truncCoins (rep.le_eval_mul M.coinBound x.length) r) (j.cast hrep.symm) =
              splitCoins (2 * s) m (truncCoins hkm2 r) j := by
            ext
            simp only [splitCoins, truncCoins, Fin.val_cast, hrep]
            rfl
          rw [heq]; exact hj
      rw [hcast_card, hrep]
      constructor
      · intro h; exact Nat.le_of_mul_le_mul_left h (by decide)
      · intro h; exact Nat.mul_le_mul_left 2 h
    rw [hprob_eq]
    have hch := rational_chernoff_half m s S
    have hbase : (1 + (S.card : ℚ) / (2 ^ m : ℚ)) ^ 2 / 2 ≤ 8 / 9 := by
      have hnonneg : 0 ≤ (S.card : ℚ) / (2 ^ m : ℚ) := by positivity
      nlinarith
    have hpow : ((1 + (S.card : ℚ) / (2 ^ m : ℚ)) ^ 2 / 2) ^ s ≤ (8 / 9 : ℚ) ^ s :=
      pow_le_pow_left₀ (by positivity) hbase s
    have hP_eq : ((Finset.univ.filter fun rPref : Fin (2 ^ (2 * s * m)) => P rPref = true).card : ℚ) /
        (2 ^ (2 * s * m) : ℚ) =
        ((Finset.univ.filter fun rPref : Fin (2 ^ (2 * s * m)) =>
          s ≤ (Finset.univ.filter fun j : Fin (2 * s) => splitCoins (2 * s) m rPref j ∈ S).card).card : ℚ) /
        (2 ^ (2 * s * m) : ℚ) := by
      apply congrArg (fun c : Nat => (c : ℚ) / (2 ^ (2 * s * m) : ℚ))
      apply congrArg Finset.card
      ext rPref; simp [P]
    rw [hP_eq]
    exact le_trans hch (le_trans hpow (eight_ninths_six_pow_le_half_pow t))
  · intro hge
    let S : Finset (Fin (2 ^ m)) := Finset.univ.filter fun y => M.evalAt O x y = false
    have hcomp_small : M.accCount O x + S.card = 2 ^ m :=
      card_filter_true_add_false (fun y : Fin (2 ^ m) => M.evalAt O x y)
    have hS_dens : (S.card : ℚ) / (2 ^ m : ℚ) ≤ 1 / 3 := by
      have hq : (M.accCount O x : ℚ) + (S.card : ℚ) = (2 ^ m : ℚ) := by exact_mod_cast hcomp_small
      have h2m_ne : (2 ^ m : ℚ) ≠ 0 := by positivity
      have hsum1 : M.accProb O x + (S.card : ℚ) / (2 ^ m : ℚ) = 1 := by
        unfold ProbOracleMach.accProb; rw [← add_div, hq, div_self h2m_ne]
      linarith
    let P : Fin (2 ^ (2 * s * m)) → Bool := fun rPref =>
      decide (s ≤ (Finset.univ.filter fun j : Fin (2 * s) => splitCoins (2 * s) m rPref j ∈ S).card)
    have hkm2 : 2 * s * m ≤ (majAmplifyMach M rep).coinBound.eval x.length := hrep ▸ hkm
    have hrej_le : 1 - (majAmplifyMach M rep).accProb O x ≤
        ((Finset.univ.filter fun rPref : Fin (2 ^ (2 * s * m)) => P rPref = true).card : ℚ) /
          (2 ^ (2 * s * m) : ℚ) := by
      rw [← prob_truncCoins hkm2 P]
      have h2M_ne : (2 ^ ((majAmplifyMach M rep).coinBound.eval x.length) : ℚ) ≠ 0 := by positivity
      have hcomp_M : (majAmplifyMach M rep).accCount O x +
          (Finset.univ.filter fun r : Fin (2 ^ ((majAmplifyMach M rep).coinBound.eval x.length)) =>
            (majAmplifyMach M rep).evalAt O x r = false).card =
          2 ^ ((majAmplifyMach M rep).coinBound.eval x.length) :=
        card_filter_true_add_false (fun r => (majAmplifyMach M rep).evalAt O x r)
      have hrej_eq : 1 - (majAmplifyMach M rep).accProb O x =
          ((Finset.univ.filter fun r : Fin (2 ^ ((majAmplifyMach M rep).coinBound.eval x.length)) =>
            (majAmplifyMach M rep).evalAt O x r = false).card : ℚ) /
            (2 ^ ((majAmplifyMach M rep).coinBound.eval x.length) : ℚ) := by
        unfold ProbOracleMach.accProb
        have hq : ((majAmplifyMach M rep).accCount O x : ℚ) +
            ((Finset.univ.filter fun r : Fin (2 ^ ((majAmplifyMach M rep).coinBound.eval x.length)) =>
              (majAmplifyMach M rep).evalAt O x r = false).card : ℚ) =
            (2 ^ ((majAmplifyMach M rep).coinBound.eval x.length) : ℚ) := by exact_mod_cast hcomp_M
        field_simp [h2M_ne]; linarith
      rw [hrej_eq]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card (by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, decide_eq_true_eq] at hr ⊢
        have hnot : ¬(rep.eval x.length ≤
            2 * (Finset.univ.filter fun j : Fin (rep.eval x.length) =>
              M.evalAt O x (splitCoins (rep.eval x.length) m (truncCoins hkm r) j) = true).card) := by
          intro hge2
          have ht := (majAmplifyMach_evalAt M rep O x r).mpr hge2
          rw [hr] at ht; cases ht
        have hsum_j :
            (Finset.univ.filter fun j : Fin (2 * s) =>
              M.evalAt O x (splitCoins (2 * s) m (truncCoins hkm2 r) j) = true).card +
            (Finset.univ.filter fun j : Fin (2 * s) =>
              splitCoins (2 * s) m (truncCoins hkm2 r) j ∈ S).card = 2 * s := by
          simpa [S] using
            card_filter_true_add_false (fun j : Fin (2 * s) =>
              M.evalAt O x (splitCoins (2 * s) m (truncCoins hkm2 r) j))
        have hcast_t :
            (Finset.univ.filter fun j : Fin (rep.eval x.length) =>
              M.evalAt O x (splitCoins (rep.eval x.length) m (truncCoins hkm r) j) = true).card =
            (Finset.univ.filter fun j : Fin (2 * s) =>
              M.evalAt O x (splitCoins (2 * s) m (truncCoins hkm2 r) j) = true).card := by
          refine Finset.card_bij (fun j _ => j.cast hrep) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            have heq : splitCoins (2 * s) m (truncCoins hkm2 r) (j.cast hrep) =
                splitCoins (rep.eval x.length) m (truncCoins hkm r) j := by
              ext; simp only [splitCoins, truncCoins, Fin.val_cast, hrep]
            rw [heq]; exact hj
          · intro j₁ _ j₂ _ heq; ext; simpa using congrArg Fin.val heq
          · intro j hj
            refine ⟨j.cast hrep.symm, ?_, by ext; simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            have heq : splitCoins (rep.eval x.length) m (truncCoins hkm r) (j.cast hrep.symm) =
                splitCoins (2 * s) m (truncCoins hkm2 r) j := by
              ext; simp only [splitCoins, truncCoins, Fin.val_cast, hrep]
            rw [heq]; exact hj
        rw [hcast_t, hrep] at hnot
        have hlt_s : (Finset.univ.filter fun j : Fin (2 * s) =>
            M.evalAt O x (splitCoins (2 * s) m (truncCoins hkm2 r) j) = true).card < s := by
          by_contra hge_s
          exact hnot (Nat.mul_le_mul_left 2 (Nat.le_of_not_lt hge_s))
        exact Nat.le_of_add_le_add_left (by omega :
          (Finset.univ.filter fun j : Fin (2 * s) =>
            M.evalAt O x (splitCoins (2 * s) m (truncCoins hkm2 r) j) = true).card + s ≤
          (Finset.univ.filter fun j : Fin (2 * s) =>
            M.evalAt O x (splitCoins (2 * s) m (truncCoins hkm2 r) j) = true).card +
          (Finset.univ.filter fun j : Fin (2 * s) =>
            splitCoins (2 * s) m (truncCoins hkm2 r) j ∈ S).card))
    have hch := rational_chernoff_half m s S
    have hbase : (1 + (S.card : ℚ) / (2 ^ m : ℚ)) ^ 2 / 2 ≤ 8 / 9 := by
      have hnonneg : 0 ≤ (S.card : ℚ) / (2 ^ m : ℚ) := by positivity
      nlinarith
    have hpow : ((1 + (S.card : ℚ) / (2 ^ m : ℚ)) ^ 2 / 2) ^ s ≤ (8 / 9 : ℚ) ^ s :=
      pow_le_pow_left₀ (by positivity) hbase s
    have hP_eq : ((Finset.univ.filter fun rPref : Fin (2 ^ (2 * s * m)) => P rPref = true).card : ℚ) /
        (2 ^ (2 * s * m) : ℚ) =
        ((Finset.univ.filter fun rPref : Fin (2 ^ (2 * s * m)) =>
          s ≤ (Finset.univ.filter fun j : Fin (2 * s) => splitCoins (2 * s) m rPref j ∈ S).card).card : ℚ) /
        (2 ^ (2 * s * m) : ℚ) := by
      apply congrArg (fun c : Nat => (c : ℚ) / (2 ^ (2 * s * m) : ℚ))
      apply congrArg Finset.card
      ext rPref; simp [P]
    rw [hP_eq] at hrej_le
    exact le_trans hrej_le (le_trans hch (le_trans hpow (eight_ninths_six_pow_le_half_pow t)))

/-- **Sipser–Lautemann Finite-Hypercube Shift-Covering Lemma (`sipser_lautemann_shift_cover`):**
For any Boolean predicate `P : Fin (2 ^ m) → Bool` and shift count `k`:
1. If `2 ^ m * |{y | P y = false}| ^ k < (2 ^ m) ^ k`, then there exist `k` XOR-shifts covering
   the entire hypercube `Fin (2 ^ m)`.
2. If `k * |{y | P y = true}| < 2 ^ m`, then every `k`-tuple of XOR-shifts leaves at least one
   point `r ∈ Fin (2 ^ m)` uncovered. -/
theorem sipser_lautemann_shift_cover (m k : Nat) (P : Fin (2 ^ m) → Bool) :
    (2 ^ m * (Finset.univ.filter fun y : Fin (2 ^ m) => P y = false).card ^ k < (2 ^ m) ^ k →
      ∃ s : Fin k → Fin (2 ^ m), ∀ r : Fin (2 ^ m), ∃ j : Fin k, P (xorFin r (s j)) = true) ∧
    (k * (Finset.univ.filter fun y : Fin (2 ^ m) => P y = true).card < 2 ^ m →
      ∀ s : Fin k → Fin (2 ^ m), ∃ r : Fin (2 ^ m), ∀ j : Fin k, P (xorFin r (s j)) = false) := by
  constructor
  · intro hlt
    let Bad (r : Fin (2 ^ m)) : Finset (Fin k → Fin (2 ^ m)) :=
      Finset.univ.filter fun s => ∀ j : Fin k, P (xorFin r (s j)) = false
    have hBad_card : ∀ r : Fin (2 ^ m),
        (Bad r).card = (Finset.univ.filter fun y : Fin (2 ^ m) => P y = false).card ^ k := by
      intro r
      let R : Finset (Fin (2 ^ m)) := Finset.univ.filter fun y => P y = false
      have hbij : (Bad r).card = (Fintype.piFinset (fun _ : Fin k => R)).card := by
        refine Finset.card_bij (fun s _ j => xorFin r (s j)) ?_ ?_ ?_
        · intro s hs
          rw [Fintype.mem_piFinset]
          intro j
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2 j⟩
        · intro s₁ _ s₂ _ heq
          funext j
          have hj := congrFun heq j
          rw [xorFin_comm r (s₁ j), xorFin_comm r (s₂ j)] at hj
          have hcancel := congrArg (fun z => xorFin z r) hj
          simpa [xorFin_cancel_right] using hcancel
        · intro f hf
          rw [Fintype.mem_piFinset] at hf
          refine ⟨fun j => xorFin (f j) r, ?_, ?_⟩
          · simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]
            intro j
            rw [xorFin_comm r (xorFin (f j) r), xorFin_cancel_right]
            exact (Finset.mem_filter.mp (hf j)).2
          · funext j
            rw [xorFin_comm r (xorFin (f j) r), xorFin_cancel_right]
      rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    let AllBad : Finset (Fin k → Fin (2 ^ m)) := Finset.univ.biUnion Bad
    have hAllBad_lt : AllBad.card < (Finset.univ : Finset (Fin k → Fin (2 ^ m))).card := by
      have hcard_univ : (Finset.univ : Finset (Fin k → Fin (2 ^ m))).card = (2 ^ m) ^ k := by
        simp [Fintype.card_fin]
      rw [hcard_univ]
      calc AllBad.card
          ≤ ∑ r : Fin (2 ^ m), (Bad r).card := Finset.card_biUnion_le
        _ = ∑ _r : Fin (2 ^ m),
              (Finset.univ.filter fun y : Fin (2 ^ m) => P y = false).card ^ k := by
            apply Finset.sum_congr rfl; intro r _; exact hBad_card r
        _ = 2 ^ m * (Finset.univ.filter fun y : Fin (2 ^ m) => P y = false).card ^ k := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ < (2 ^ m) ^ k := hlt
    have hne : ((Finset.univ : Finset (Fin k → Fin (2 ^ m))) \ AllBad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : Finset.univ ⊆ AllBad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨s, hs⟩ := hne
    refine ⟨s, fun r => ?_⟩
    have hnot : s ∉ Bad r := fun hmem =>
      (Finset.mem_sdiff.mp hs).2 (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hmem⟩)
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
      Bool.not_eq_false] at hnot
    exact hnot
  · intro hlt s
    let Cov (j : Fin k) : Finset (Fin (2 ^ m)) :=
      Finset.univ.filter fun r => P (xorFin r (s j)) = true
    have hCov_card : ∀ j : Fin k,
        (Cov j).card = (Finset.univ.filter fun y : Fin (2 ^ m) => P y = true).card := by
      intro j
      refine Finset.card_bij (fun r _ => xorFin r (s j)) ?_ ?_ ?_
      · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
      · intro r₁ _ r₂ _ heq
        have hc := congrArg (fun z => xorFin z (s j)) heq
        simpa [xorFin_cancel_right] using hc
      · intro y hy
        refine ⟨xorFin y (s j), ?_, xorFin_cancel_right y (s j)⟩
        simp only [Cov, Finset.mem_filter, Finset.mem_univ, true_and, xorFin_cancel_right]
        exact (Finset.mem_filter.mp hy).2
    let AllCov : Finset (Fin (2 ^ m)) := Finset.univ.biUnion Cov
    have hAllCov_lt : AllCov.card < (Finset.univ : Finset (Fin (2 ^ m))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      calc AllCov.card
          ≤ ∑ j : Fin k, (Cov j).card := Finset.card_biUnion_le
        _ = ∑ _j : Fin k, (Finset.univ.filter fun y : Fin (2 ^ m) => P y = true).card := by
            apply Finset.sum_congr rfl; intro j _; exact hCov_card j
        _ = k * (Finset.univ.filter fun y : Fin (2 ^ m) => P y = true).card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ < 2 ^ m := hlt
    have hne : ((Finset.univ : Finset (Fin (2 ^ m))) \ AllCov).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : Finset.univ ⊆ AllCov := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨r, hr⟩ := hne
    refine ⟨r, fun j => ?_⟩
    have hnot : r ∉ Cov j := fun hmem =>
      (Finset.mem_sdiff.mp hr).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hmem⟩)
    simp only [Cov, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hnot
    exact hnot

/-- Auxiliary `NP^A` verifier `shiftUncoveredMach M' kShift` deciding whether a padded pair
`pairWord x sWord` leaves some point `r ∈ Fin (2 ^ (M'.coinBound.eval |x|))` uncovered by the
first `kShift.eval |x|` XOR-shifts encoded in `sWord`. -/
def shiftUncoveredMach (M' : ProbOracleMach) (kShift : PolyBound) : NPOracleMach where
  prog :=
    .forAnd (.fstE .varX) kShift
      (.notP (.withInputs (.fstE .varX)
        (.xorE (.takePoly (.fstE .varX) M'.coinBound .varAux)
          (.blockSlice (.fstE .varX) M'.coinBound (.sndE .varX)))
        (.subClock M'.timeBound M'.prog)))
  timeBound := (kShift.mul M'.timeBound).add M'.timeBound
  witBound := M'.coinBound

/-- Exact acceptance characterization of `shiftUncoveredMach M' kShift` on any padded shift-tuple
pair `pairWord x (finToWord (sLenBound.eval |x|) w)`. -/
theorem shiftUncoveredMach_accepts_iff (M' : ProbOracleMach) (kShift : PolyBound) (A : Oracle)
    (x : Word) (w : Fin (2 ^ ((kShift.mul M'.coinBound).eval x.length))) :
    (shiftUncoveredMach M' kShift).acceptsBool A
      (pairWord x (finToWord ((kShift.mul M'.coinBound).eval x.length) w)) = true ↔
      ∃ r : Fin (2 ^ (M'.coinBound.eval x.length)),
        ∀ j : Fin (kShift.eval x.length),
          M'.evalAt A x (xorFin r (splitCoins (kShift.eval x.length) (M'.coinBound.eval x.length)
            (truncCoins (kShift.le_eval_mul M'.coinBound x.length) w) j)) = false := by
  set k := kShift.eval x.length
  set m' := M'.coinBound.eval x.length
  set T' := M'.timeBound.eval x.length
  let sLen := (kShift.mul M'.coinBound).eval x.length
  have hkm'_le : k * m' ≤ sLen := kShift.le_eval_mul M'.coinBound x.length
  let sWord := finToWord sLen w
  let z := pairWord x sWord
  have hx_le_z : x.length ≤ z.length := by simp only [z, pairWord_length]; omega
  have hm'_le : m' ≤ M'.coinBound.eval z.length := M'.coinBound.eval_mono hx_le_z
  have hT'_le : T' ≤ M'.timeBound.eval z.length := M'.timeBound.eval_mono hx_le_z
  have hk_le : k ≤ kShift.eval z.length := kShift.eval_mono hx_le_z
  set rem0 := (shiftUncoveredMach M' kShift).timeBound.eval z.length
  have hT'_le_rem0 : T' ≤ rem0 := by
    have h1 := (kShift.mul M'.timeBound).le_eval_add M'.timeBound z.length
    exact Nat.le_trans hT'_le (Nat.le_trans (Nat.le_add_left _ _) h1)
  have hkT'_le_rem0 : k * T' ≤ rem0 := by
    have h1 := kShift.le_eval_mul M'.timeBound z.length
    have h2 := (kShift.mul M'.timeBound).le_eval_add M'.timeBound z.length
    have h3 : k * T' ≤ kShift.eval z.length * M'.timeBound.eval z.length :=
      Nat.mul_le_mul hk_le hT'_le
    exact Nat.le_trans h3 (Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ _) h2))
  have hslice_s : ∀ j : Fin k,
      (sWord.drop (j.val * m')).take m' =
        finToWord m' (splitCoins k m' (truncCoins hkm'_le w) j) := by
    intro j
    have hpref := take_finToWord_eq_truncCoins hkm'_le w
    have htake : ((sWord.take (k * m')).drop (j.val * m')).take m' =
        (sWord.drop (j.val * m')).take m' := by
      rw [List.drop_take, List.take_take]
      congr 1
      have hsub : j.val * m' + m' ≤ k * m' := by
        calc j.val * m' + m' = (j.val + 1) * m' := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ k * m' := Nat.mul_le_mul_right m' j.isLt
      omega
    rw [← htake, hpref]
    exact slice_finToWord_eq_splitCoins k m' (truncCoins hkm'_le w) j
  have heval : ∀ u : Fin (2 ^ (M'.coinBound.eval z.length)),
      (shiftUncoveredMach M' kShift).evalAt A z u = true ↔
        ∀ j : Fin k, M'.evalAt A x
          (xorFin (truncCoins hm'_le u) (splitCoins k m' (truncCoins hkm'_le w) j)) = false := by
    intro u
    let r := truncCoins hm'_le u
    have htake_u : (finToWord (M'.coinBound.eval z.length) u).take m' = finToWord m' r :=
      take_finToWord_eq_truncCoins hm'_le u
    let bodyProg : OracleProg :=
      .notP (.withInputs (.fstE .varX)
        (.xorE (.takePoly (.fstE .varX) M'.coinBound .varAux)
          (.blockSlice (.fstE .varX) M'.coinBound (.sndE .varX)))
        (.subClock M'.timeBound M'.prog))
    let f : Nat → Bool := fun idx =>
      !(evalProg A T' x
        (wordXor (finToWord m' r) ((sWord.drop (idx * m')).take m')) 0 M'.prog T').1
    have hstep : ∀ idx rem, T' ≤ rem →
        (evalProg A rem0 z (finToWord (M'.coinBound.eval z.length) u) idx bodyProg rem).1 = f idx ∧
        rem - T' ≤
        (evalProg A rem0 z (finToWord (M'.coinBound.eval z.length) u) idx bodyProg rem).2.2 := by
      intro idx rem hrem
      have hmin1 : min rem (M'.timeBound.eval x.length) = M'.timeBound.eval x.length :=
        Nat.min_eq_right hrem
      have hmin2 : min rem0 (M'.timeBound.eval x.length) = M'.timeBound.eval x.length :=
        Nat.min_eq_right hT'_le_rem0
      have hb := evalProg_bounds A M'.prog T' x
        (wordXor (finToWord m' r) ((sWord.drop (idx * m')).take m')) 0 T'
      rcases heq : evalProg A T' x
          (wordXor (finToWord m' r) ((sWord.drop (idx * m')).take m')) 0 M'.prog T' with
          ⟨b, qs, subRem⟩
      simp only [heq] at hb
      simp only [bodyProg, evalProg, evalWordExpr, z, fstWord_pairWord, sndWord_pairWord,
        hmin1, hmin2, f]
      have htake_u' : (finToWord (M'.coinBound.eval (pairWord x sWord).length) u).take
          (M'.coinBound.eval x.length) = finToWord m' r := htake_u
      rw [htake_u']
      change (!(evalProg A T' x
          (wordXor (finToWord m' r) ((sWord.drop (idx * m')).take m')) 0 M'.prog T').1) =
          (!(evalProg A T' x
            (wordXor (finToWord m' r) ((sWord.drop (idx * m')).take m')) 0 M'.prog T').1) ∧
        rem - T' ≤ rem - (T' - (evalProg A T' x
          (wordXor (finToWord m' r) ((sWord.drop (idx * m')).take m')) 0 M'.prog T').2.2)
      simp only [heq]
      exact ⟨trivial, by omega⟩
    have heval_loop : (shiftUncoveredMach M' kShift).evalAt A z u =
        decide ((evalLoop
          (fun idx rem => evalProg A rem0 z (finToWord (M'.coinBound.eval z.length) u) idx bodyProg rem)
          k 0 rem0).1 = k) := by
      have hfst : (evalWordExpr z (finToWord (M'.coinBound.eval z.length) u) 0 (.fstE .varX)).length =
          x.length := by simp [evalWordExpr, z, fstWord_pairWord]
      change decide ((evalLoop
        (fun idx rem => evalProg A rem0 z (finToWord (M'.coinBound.eval z.length) u) idx bodyProg rem)
        (kShift.eval (evalWordExpr z (finToWord (M'.coinBound.eval z.length) u) 0 (.fstE .varX)).length)
        0 rem0).1 =
        kShift.eval (evalWordExpr z (finToWord (M'.coinBound.eval z.length) u) 0 (.fstE .varX)).length) = _
      rw [hfst]
    rw [heval_loop, decide_eq_true_eq]
    rw [(evalLoop_exact_count
      (fun idx rem => evalProg A rem0 z (finToWord (M'.coinBound.eval z.length) u) idx bodyProg rem)
      f T' hstep k 0 rem0 hkT'_le_rem0).1]
    have hcard_k : (Finset.univ : Finset (Fin k)).card = k := by simp
    conv_lhs => rhs; rw [← hcard_k]
    rw [Finset.card_filter_eq_iff]
    constructor
    · intro hall j
      have hj := hall j (Finset.mem_univ j)
      simp only [Nat.zero_add, f, Bool.not_eq_true', hslice_s j] at hj
      simpa [ProbOracleMach.evalAt, finToWord_xorFin] using hj
    · intro hall j _
      simp only [Nat.zero_add, f, Bool.not_eq_true', hslice_s j]
      simpa [ProbOracleMach.evalAt, finToWord_xorFin] using hall j
  rw [(shiftUncoveredMach M' kShift).acceptsBool_iff A z]
  unfold NPOracleMach.accepts
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨truncCoins hm'_le u, (heval u).mp hu⟩
  · rintro ⟨r, hr⟩
    let u : Fin (2 ^ (M'.coinBound.eval z.length)) :=
      ⟨r.val, lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by decide) hm'_le)⟩
    have htr : truncCoins hm'_le u = r := by
      ext
      simp only [truncCoins, u]
      exact Nat.mod_eq_of_lt r.isLt
    refine ⟨u, (heval u).mpr ?_⟩
    simpa [htr] using hr

/-- Helper: if `P^A = NP^A`, then every language in `BPP^A` lies in `P^A`, via rational MGF
Chernoff amplification + Sipser–Lautemann shift covering (`BPP^A ⊆ Σ_2^{P,A} = P^A`). -/
theorem inBPPRel_subset_inPRel_of_p_eq_np {A : Oracle}
    (hPN : ∀ K : Lang, InNPRel A K → InPRel A K) {L : Lang} (hL : InBPPRel A L) :
    InPRel A L := by
  obtain ⟨M, hM⟩ := hL
  set m0 := M.coinBound
  let C : Nat := 96 * (m0.coeff + m0.const) + 4
  let kShift : PolyBound := ⟨C, m0.deg, C⟩
  let tAmp : PolyBound := ⟨C, m0.deg, C + 1⟩
  let rep : PolyBound := tAmp.scale 12
  let M' : ProbOracleMach := majAmplifyMach M rep
  have hk_lt_pow : ∀ n : Nat, kShift.eval n < 2 ^ (tAmp.eval n) := by
    intro n
    have h1 : kShift.eval n < tAmp.eval n := by
      simp only [kShift, tAmp, PolyBound.eval]; omega
    exact lt_trans h1 Nat.lt_two_pow_self
  have hM'_lt : ∀ n : Nat, M'.coinBound.eval n < kShift.eval n * tAmp.eval n := by
    intro n
    have hC_ineq : 24 * (2 * C + 1) * (m0.coeff + m0.const) < C * C := by
      dsimp only [C]; nlinarith
    have hM'_eq : M'.coinBound.eval n =
        12 * (2 * C + 1) * (m0.coeff + m0.const) * (n ^ (m0.deg + m0.deg) + 1) := by
      simp only [M', majAmplifyMach, rep, tAmp, PolyBound.mul, PolyBound.scale, PolyBound.eval]
      ring
    rw [hM'_eq]
    cases n with
    | zero =>
        have h0 : 0 ^ (m0.deg + m0.deg) + 1 ≤ 2 := by
          cases m0.deg <;> simp
        have h1 : 12 * (2 * C + 1) * (m0.coeff + m0.const) * (0 ^ (m0.deg + m0.deg) + 1) ≤
            24 * (2 * C + 1) * (m0.coeff + m0.const) := by
          have := Nat.mul_le_mul_left (12 * (2 * C + 1) * (m0.coeff + m0.const)) h0
          linarith
        have h2 : C * C ≤ kShift.eval 0 * tAmp.eval 0 := by
          simp only [kShift, tAmp, PolyBound.eval]
          exact Nat.mul_le_mul (Nat.le_add_left _ _) (by omega)
        omega
    | succ m =>
        have hpos : 1 ≤ (m + 1) ^ (m0.deg + m0.deg) := Nat.one_le_pow _ _ (Nat.succ_pos m)
        have h1 : 12 * (2 * C + 1) * (m0.coeff + m0.const) * ((m + 1) ^ (m0.deg + m0.deg) + 1) ≤
            24 * (2 * C + 1) * (m0.coeff + m0.const) * (m + 1) ^ (m0.deg + m0.deg) := by
          have hle : (m + 1) ^ (m0.deg + m0.deg) + 1 ≤ 2 * (m + 1) ^ (m0.deg + m0.deg) := by omega
          have := Nat.mul_le_mul_left (12 * (2 * C + 1) * (m0.coeff + m0.const)) hle
          linarith
        have h2 : 24 * (2 * C + 1) * (m0.coeff + m0.const) * (m + 1) ^ (m0.deg + m0.deg) <
            C * C * (m + 1) ^ (m0.deg + m0.deg) :=
          Nat.mul_lt_mul_of_pos_right hC_ineq hpos
        have h3 : C * C * (m + 1) ^ (m0.deg + m0.deg) ≤
            kShift.eval (m + 1) * tAmp.eval (m + 1) := by
          simp only [kShift, tAmp, PolyBound.eval, Nat.pow_add]
          calc C * C * ((m + 1) ^ m0.deg * (m + 1) ^ m0.deg)
              = (C * (m + 1) ^ m0.deg) * (C * (m + 1) ^ m0.deg) := by ring
            _ ≤ (C * (m + 1) ^ m0.deg + C) * (C * (m + 1) ^ m0.deg + (C + 1)) :=
                Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        omega
  let K_mach := shiftUncoveredMach M' kShift
  let K : Lang := fun z => K_mach.acceptsBool A z
  have hK_NP : InNPRel A K := ⟨K_mach, fun z => K_mach.acceptsBool_iff A z⟩
  obtain ⟨D_K, hD_K⟩ := hPN K hK_NP
  let sLenBound : PolyBound := kShift.mul M'.coinBound
  let pairLenBound : PolyBound := (PolyBound.linear 2 2).add sLenBound
  let L_mach : NPOracleMach :=
    { prog :=
        .notP (.withInputs
          (.pairE .varX (.takePoly .varX sLenBound .varAux))
          (.constW [])
          (.subClock D_K.timeBound D_K.prog))
      timeBound := D_K.timeBound.comp pairLenBound
      witBound := sLenBound }
  have hL_NP : InNPRel A L := by
    refine ⟨L_mach, fun x => ?_⟩
    set k := kShift.eval x.length
    set m' := M'.coinBound.eval x.length
    have hkm'_le : k * m' ≤ sLenBound.eval x.length := kShift.le_eval_mul M'.coinBound x.length
    have hL_eval : ∀ w : Fin (2 ^ (sLenBound.eval x.length)),
        L_mach.evalAt A x w = !(K (pairWord x (finToWord (sLenBound.eval x.length) w))) := by
      intro w
      set z := pairWord x (finToWord (sLenBound.eval x.length) w)
      have hz_len : z.length ≤ pairLenBound.eval x.length := by
        have hadd := (PolyBound.linear 2 2).le_eval_add sLenBound x.length
        simp only [z, pairWord_length, finToWord_length, PolyBound.eval_linear] at hadd ⊢
        omega
      have hTD_le : D_K.timeBound.eval z.length ≤ (D_K.timeBound.comp pairLenBound).eval x.length :=
        le_trans (D_K.timeBound.eval_mono hz_len) (D_K.timeBound.le_eval_comp pairLenBound x.length)
      unfold NPOracleMach.evalAt
      have htake_full : (finToWord (sLenBound.eval x.length) w).take (sLenBound.eval x.length) =
          finToWord (sLenBound.eval x.length) w :=
        List.take_of_length_le (by simp)
      simp only [L_mach, evalProg, evalWordExpr, htake_full]
      rw [Nat.min_eq_right hTD_le]
      exact congrArg Bool.not (hD_K z)
    have hamp := majAmplify_bpp_error_le M tAmp A x
    have hSL := sipser_lautemann_shift_cover m' k (M'.evalAt A x)
    constructor
    · intro hx
      have hrej_prob : 1 - M'.accProb A x ≤ (1 / 2 : ℚ) ^ (tAmp.eval x.length) :=
        hamp.2 ((hM x).1 hx)
      have hrej_card :
          (Finset.univ.filter fun y : Fin (2 ^ m') => M'.evalAt A x y = false).card *
            2 ^ (tAmp.eval x.length) ≤ 2 ^ m' := by
        have hcomp : M'.accCount A x +
            (Finset.univ.filter fun y : Fin (2 ^ m') => M'.evalAt A x y = false).card = 2 ^ m' :=
          card_filter_true_add_false (fun y : Fin (2 ^ m') => M'.evalAt A x y)
        have hq : (M'.accCount A x : ℚ) +
            ((Finset.univ.filter fun y : Fin (2 ^ m') => M'.evalAt A x y = false).card : ℚ) =
            (2 ^ m' : ℚ) := by exact_mod_cast hcomp
        have h2m_pos : (0 : ℚ) < (2 ^ m' : ℚ) := by positivity
        have h2t_pos : (0 : ℚ) < (2 ^ (tAmp.eval x.length) : ℚ) := by positivity
        have h1 : ((Finset.univ.filter fun y : Fin (2 ^ m') => M'.evalAt A x y = false).card : ℚ) /
            (2 ^ m' : ℚ) ≤ 1 / (2 ^ (tAmp.eval x.length) : ℚ) := by
          unfold ProbOracleMach.accProb at hrej_prob
          have hsub : 1 - (M'.accCount A x : ℚ) / (2 ^ m' : ℚ) =
              ((Finset.univ.filter fun y : Fin (2 ^ m') => M'.evalAt A x y = false).card : ℚ) /
              (2 ^ m' : ℚ) := by field_simp [ne_of_gt h2m_pos]; linarith
          rw [hsub] at hrej_prob
          simpa [one_div, inv_pow] using hrej_prob
        rw [div_le_div_iff₀ h2m_pos h2t_pos, one_mul] at h1
        exact_mod_cast h1
      have hcond : 2 ^ m' *
          (Finset.univ.filter fun y : Fin (2 ^ m') => M'.evalAt A x y = false).card ^ k <
          (2 ^ m') ^ k := by
        have hpow_le :
            (Finset.univ.filter fun y : Fin (2 ^ m') => M'.evalAt A x y = false).card ^ k *
              2 ^ (tAmp.eval x.length * k) ≤ (2 ^ m') ^ k := by
          rw [Nat.pow_mul, ← Nat.mul_pow]
          exact Nat.pow_le_pow_left hrej_card k
        have hlt_exp : 2 ^ m' < 2 ^ (tAmp.eval x.length * k) :=
          Nat.pow_lt_pow_right (by decide) (by rw [Nat.mul_comm]; exact hM'_lt x.length)
        by_cases hzero :
            (Finset.univ.filter fun y : Fin (2 ^ m') => M'.evalAt A x y = false).card ^ k = 0
        · rw [hzero, Nat.mul_zero]; exact Nat.pow_pos (Nat.two_pow_pos m')
        · calc 2 ^ m' *
              (Finset.univ.filter fun y : Fin (2 ^ m') => M'.evalAt A x y = false).card ^ k
              < 2 ^ (tAmp.eval x.length * k) *
                (Finset.univ.filter fun y : Fin (2 ^ m') => M'.evalAt A x y = false).card ^ k :=
                Nat.mul_lt_mul_of_pos_right hlt_exp (Nat.pos_of_ne_zero hzero)
            _ = (Finset.univ.filter fun y : Fin (2 ^ m') => M'.evalAt A x y = false).card ^ k *
                2 ^ (tAmp.eval x.length * k) := Nat.mul_comm _ _
            _ ≤ (2 ^ m') ^ k := hpow_le
      obtain ⟨s, hs⟩ := hSL.1 hcond
      let sPref : Fin (2 ^ (k * m')) := joinCoins k m' s
      let w : Fin (2 ^ (sLenBound.eval x.length)) :=
        ⟨sPref.val, lt_of_lt_of_le sPref.isLt (Nat.pow_le_pow_right (by decide) hkm'_le)⟩
      have htr : truncCoins hkm'_le w = sPref := by
        ext; simp [truncCoins, w, Nat.mod_eq_of_lt sPref.isLt]
      refine ⟨w, ?_⟩
      rw [hL_eval w, Bool.not_eq_true', Bool.eq_false_iff]
      intro hKt
      obtain ⟨r, hr⟩ := (shiftUncoveredMach_accepts_iff M' kShift A x w).mp hKt
      obtain ⟨j, hj⟩ := hs r
      have hrej := hr j
      rw [htr, splitCoins_joinCoins] at hrej
      rw [hrej] at hj; cases hj
    · rintro ⟨w, hw⟩
      by_contra hne
      have hfalse : L x = false := Bool.eq_false_iff.mpr hne
      have hacc_prob : M'.accProb A x ≤ (1 / 2 : ℚ) ^ (tAmp.eval x.length) :=
        hamp.1 ((hM x).2 hfalse)
      have hacc_card :
          (Finset.univ.filter fun y : Fin (2 ^ m') => M'.evalAt A x y = true).card *
            2 ^ (tAmp.eval x.length) ≤ 2 ^ m' := by
        have h2m_pos : (0 : ℚ) < (2 ^ m' : ℚ) := by positivity
        have h2t_pos : (0 : ℚ) < (2 ^ (tAmp.eval x.length) : ℚ) := by positivity
        unfold ProbOracleMach.accProb ProbOracleMach.accCount at hacc_prob
        have h1 : ((Finset.univ.filter fun y : Fin (2 ^ m') => M'.evalAt A x y = true).card : ℚ) /
            (2 ^ m' : ℚ) ≤ 1 / (2 ^ (tAmp.eval x.length) : ℚ) := by
          simpa [one_div, inv_pow] using hacc_prob
        rw [div_le_div_iff₀ h2m_pos h2t_pos, one_mul] at h1
        exact_mod_cast h1
      have hcond : k * (Finset.univ.filter fun y : Fin (2 ^ m') => M'.evalAt A x y = true).card <
          2 ^ m' := by
        by_cases hzero :
            (Finset.univ.filter fun y : Fin (2 ^ m') => M'.evalAt A x y = true).card = 0
        · rw [hzero, Nat.mul_zero]; exact Nat.two_pow_pos m'
        · have h1 := Nat.mul_lt_mul_of_pos_right (hk_lt_pow x.length) (Nat.pos_of_ne_zero hzero)
          rw [Nat.mul_comm] at hacc_card
          exact lt_of_lt_of_le h1 hacc_card
      obtain ⟨r, hr⟩ := hSL.2 hcond (splitCoins k m' (truncCoins hkm'_le w))
      have hKt : K (pairWord x (finToWord (sLenBound.eval x.length) w)) = true :=
        (shiftUncoveredMach_accepts_iff M' kShift A x w).mpr ⟨r, hr⟩
      rw [hL_eval w, hKt] at hw
      cases hw
  exact hPN L hL_NP

/-- **`P^A = NP^A` Relativized Collapse (`rack82_p_eq_np_implies_all_collapse`):**
For every oracle `A`, if `P^A = NP^A`, then `P^A = ZPP^A = RP^A = coRP^A = BPP^A = NP^A`. -/
theorem rack82_p_eq_np_implies_all_collapse {A : Oracle}
    (hPN : ∀ L : Lang, InNPRel A L → InPRel A L) :
    (∀ L : Lang, InPRel A L ↔ InZPPRel A L) ∧
    (∀ L : Lang, InPRel A L ↔ InRPRel A L) ∧
    (∀ L : Lang, InPRel A L ↔ InCoRPRel A L) ∧
    (∀ L : Lang, InPRel A L ↔ InBPPRel A L) ∧
    (∀ L : Lang, InPRel A L ↔ InNPRel A L) := by
  have hPRP : ∀ L : Lang, InPRel A L ↔ InRPRel A L := fun L =>
    ⟨inPRel_subset_inRPRel, fun h => hPN L (inRPRel_subset_inNPRel h)⟩
  have hPCoRP : ∀ L : Lang, InPRel A L ↔ InCoRPRel A L := fun L =>
    ⟨fun h => (hPRP (compLang L)).mp (inPRel_comp h),
     fun h => by
       have hc := (hPRP (compLang L)).mpr h
       simpa [compLang_compLang] using inPRel_comp hc⟩
  refine ⟨fun L => ⟨inPRel_subset_inZPPRel, fun h => (hPRP L).mpr h.1⟩,
    hPRP, hPCoRP,
    fun L => ⟨fun h => inRPRel_subset_inBPPRel (inPRel_subset_inRPRel h),
      fun h => inBPPRel_subset_inPRel_of_p_eq_np hPN h⟩,
    fun L => ⟨fun h => inRPRel_subset_inNPRel (inPRel_subset_inRPRel h), hPN L⟩⟩

end PNP.Rack82RelativizedRPModelCore
