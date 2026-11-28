import PNP.NearMaxCircuitAndLinearBounds
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Impagliazzo's Hardcore Measure & Set Lemmas and Explicit `B2Circuit` Majority Gadgets

This module provides the foundational circuit-combinator and hardcore-amplification
core for `PNP.YaoXORAndImpagliazzoHardcore`:

1. **Bit-Vector Enumerations and `B2Circuit` Combinators (Section 1):**
   - Defines choice-free duplicate-free enumerations `allVecs n` (`2 ^ n` bit
     vectors `Fin n → Bool`) and `allTuples k n` (`(2 ^ n) ^ k` tuples),
     together with exact conversions `vecToWord`, `wordToVec`, and `concatVecs`.
   - Proves zero-gate output negation (`negateOutB2`, `xorConstB2`) and
     size-preserving prefix/suffix constant-fixing (`fixPrefixB2`, `fixSuffixB2`)
     over `PNP.NearMaxCircuitAndLinearBounds.B2Circuit`.
   - Constructs a well-formed unary dynamic-programming majority circuit
     `majorityB2Circuit n cs` computing `majBits (cs.map (·.eval z))` with
     explicit polynomial gate bound `majorityCircuitSizeBound T s = T * s + T * (T + 2)`.

2. **Impagliazzo's (1995) Constructive Hardcore Measure Lemma (Section 2):**
   - Defines `δ`-dense measures `μ : (Fin n → Bool) → ℚ`, `(s, ε)`-hardcoreness
     (`IsHardcoreMeasure`), and mild circuit hardness (`IsMildlyHardB2`).
   - Proves `impagliazzo_hardcore_measure_exists` constructively via a capped
     multiplicative-weights potential running for
     `T = impagliazzoRounds ε δ = O(1 / (ε^2 * δ))` rounds over `ℚ`, avoiding
     Hahn–Banach, minimax axioms, and real analysis.

3. **Impagliazzo's (1995) Hardcore Set Corollary (Section 3):**
   - Proves dyadic AM-GM on `{0,1}^n` (`prod_allVecs_le_avg_pow`), elementary
     Bernoulli Chernoff decay (`one_sub_div_pow_le`), and pure-rational product
     sampling (`allAssignments`, `probAssign`, `expect_prodAssign`).
   - Deduces `impagliazzo_hardcore_set_from_measure` and
     `impagliazzo_hardcore_set_exists`, extracting an explicit subset
     `H : (Fin n → Bool) → Bool` of density `≥ δ / 2` that is `(s, ε)`-hardcore
     for `f` whenever `HardcoreSetSampleCondition n s δ ε` holds.

**Scope boundary.** The hardcore-measure lemma holds unconditionally for all
`n`, `s`, `δ ∈ (0, 1]`, and `ε > 0`; the hardcore-set corollary requires the
explicit circuit-counting sample-size condition `HardcoreSetSampleCondition`.
-/

namespace PNP.ImpagliazzoHardcoreCore

open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Bit-Vector Enumerations and `B2Circuit` Combinators -/

section BitVectors

/-- Prepend an element `a` to a finite sequence `v : Fin n → α`, yielding `Fin (n + 1) → α`. -/
def vecCons {n : Nat} {α : Type} (a : α) (v : Fin n → α) : Fin (n + 1) → α :=
  Fin.cases a v

/-- Index `0` of `vecCons a v` is `a`. -/
@[simp] theorem vecCons_zero {n : Nat} {α : Type} (a : α) (v : Fin n → α) :
    vecCons a v 0 = a := rfl

/-- Index `i.succ` of `vecCons a v` is `v i`. -/
@[simp] theorem vecCons_succ {n : Nat} {α : Type} (a : α) (v : Fin n → α) (i : Fin n) :
    vecCons a v i.succ = v i := rfl

/-- Any function `x : Fin (n + 1) → α` decomposes as `vecCons (x 0) (fun i => x i.succ)`. -/
theorem vecCons_eta {n : Nat} {α : Type} (x : Fin (n + 1) → α) :
    vecCons (x 0) (fun i => x i.succ) = x := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

/-- `vecCons a` is injective on `Fin n → α`. -/
theorem vecCons_injective {n : Nat} {α : Type} (a : α) :
    Function.Injective (vecCons a : (Fin n → α) → Fin (n + 1) → α) := by
  intro x y h
  funext i
  have hi := congrFun h i.succ
  simpa only [vecCons_succ] using hi

/-- Convert a bit vector `x : Fin n → Bool` into a `Word` (`List Bool`) of length `n`. -/
def vecToWord {n : Nat} (x : Fin n → Bool) : Word :=
  List.ofFn x

/-- Length of `vecToWord x` is always `n`. -/
@[simp] theorem vecToWord_length {n : Nat} (x : Fin n → Bool) :
    (vecToWord x).length = n := by
  simp only [vecToWord, List.length_ofFn]

/-- In-bounds `OracleCircuit.lookup` into `vecToWord x` recovers `x ⟨i, hi⟩`. -/
theorem lookup_vecToWord {n i : Nat} (x : Fin n → Bool) (hi : i < n) :
    OracleCircuit.lookup (vecToWord x) i = x ⟨i, hi⟩ := by
  rw [lookup_eq_getElem (by rw [vecToWord_length]; exact hi)]
  simp only [vecToWord, List.getElem_ofFn]

/-- `vecToWord` maps `vecCons b x` to `b :: vecToWord x`. -/
theorem vecToWord_cons {n : Nat} (b : Bool) (x : Fin n → Bool) :
    vecToWord (vecCons b x) = b :: vecToWord x := by
  apply List.ext_getElem
  · simp only [vecToWord_length, List.length_cons]
  · intro i h1 h2
    cases i with
    | zero =>
        simp only [vecToWord, List.getElem_ofFn, List.getElem_cons_zero]
        rfl
    | succ j =>
        simp only [vecToWord, List.getElem_ofFn, List.getElem_cons_succ]
        rfl

/-- Convert a `Word` into a bit vector `Fin n → Bool` via `OracleCircuit.lookup`. -/
def wordToVec (n : Nat) (z : Word) : Fin n → Bool :=
  fun i => OracleCircuit.lookup z i.val

/-- Round-tripping `vecToWord` then `wordToVec` is the identity on `Fin n → Bool`. -/
theorem wordToVec_vecToWord {n : Nat} (x : Fin n → Bool) :
    wordToVec n (vecToWord x) = x := by
  funext i
  exact lookup_vecToWord x i.isLt

/-- Round-tripping `wordToVec` then `vecToWord` recovers any word of length `n`. -/
theorem vecToWord_wordToVec {n : Nat} {z : Word} (hz : z.length = n) :
    vecToWord (wordToVec n z) = z := by
  apply List.ext_getElem
  · rw [vecToWord_length, hz]
  · intro i h1 h2
    simp only [vecToWord, wordToVec, List.getElem_ofFn]
    exact lookup_eq_getElem h2

/-- Evaluate a `B2Circuit` on a bit vector `x : Fin n → Bool`. -/
def evalB2Vec {n : Nat} (C : B2Circuit) (x : Fin n → Bool) : Bool :=
  C.eval (vecToWord x)

/-- The all-`false` bit vector of length `n`. -/
def zeroVec (n : Nat) : Fin n → Bool :=
  fun _ => false

/-- Bitwise XOR of two bit vectors of length `n`. -/
def vecXor {n : Nat} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (x i) (y i)

/-- Bitwise XOR is commutative. -/
theorem vecXor_comm {n : Nat} (x y : Fin n → Bool) :
    vecXor x y = vecXor y x := by
  funext i
  exact Bool.xor_comm (x i) (y i)

/-- Bitwise XOR is associative. -/
theorem vecXor_assoc {n : Nat} (x y z : Fin n → Bool) :
    vecXor (vecXor x y) z = vecXor x (vecXor y z) := by
  funext i
  exact Bool.xor_assoc (x i) (y i) (z i)

/-- Bitwise XOR with itself yields `zeroVec n`. -/
theorem vecXor_self {n : Nat} (x : Fin n → Bool) :
    vecXor x x = zeroVec n := by
  funext i
  exact Bool.xor_self (x i)

/-- Bitwise XOR with `zeroVec n` on the left is the identity. -/
theorem vecXor_zero_left {n : Nat} (x : Fin n → Bool) :
    vecXor (zeroVec n) x = x := by
  funext i
  exact Bool.false_xor (x i)

/-- Bitwise XOR with `zeroVec n` on the right is the identity. -/
theorem vecXor_zero_right {n : Nat} (x : Fin n → Bool) :
    vecXor x (zeroVec n) = x := by
  funext i
  exact Bool.xor_false (x i)

/-- Bitwise XOR with a fixed vector `v` is an involution. -/
theorem vecXor_involutive {n : Nat} (x v : Fin n → Bool) :
    vecXor (vecXor x v) v = x := by
  rw [vecXor_assoc, vecXor_self, vecXor_zero_right]

/-- `vecXor x y = zeroVec n` holds iff `x = y`. -/
theorem vecXor_eq_zero_iff {n : Nat} (x y : Fin n → Bool) :
    vecXor x y = zeroVec n ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi : xor (x i) (y i) = false := congrFun h i
    cases hx : x i <;> cases hy : y i <;> simp_all
  · intro h
    subst h
    exact vecXor_self x

/-- Standard basis vector `e_i : Fin n → Bool` with `true` only at coordinate `i`. -/
def basisVec {n : Nat} (i : Fin n) : Fin n → Bool :=
  fun j => decide (j = i)

/-- Canonical duplicate-free enumeration of all `2 ^ n` bit vectors `Fin n → Bool`. -/
def allVecs : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
      (allVecs n).map (vecCons false) ++ (allVecs n).map (vecCons true)

/-- `allVecs n` contains exactly `2 ^ n` bit vectors. -/
theorem allVecs_length (n : Nat) : (allVecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [allVecs, List.length_append, List.length_map, ih, Nat.pow_succ]
      omega

/-- Every bit vector `x : Fin n → Bool` occurs in `allVecs n`. -/
theorem mem_allVecs {n : Nat} (x : Fin n → Bool) : x ∈ allVecs n := by
  induction n with
  | zero =>
      have hx : x = (fun i => Fin.elim0 i) := by
        funext i; exact Fin.elim0 i
      rw [hx]
      exact List.Mem.head _
  | succ n ih =>
      rw [← vecCons_eta x, allVecs]
      cases x 0
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨fun i => x i.succ, ih _, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨fun i => x i.succ, ih _, rfl⟩)

/-- `allVecs n` has no duplicate entries. -/
theorem allVecs_nodup (n : Nat) : (allVecs n).Nodup := by
  induction n with
  | zero => exact List.nodup_singleton _
  | succ n ih =>
      simp only [allVecs, List.nodup_append]
      refine ⟨ih.map (vecCons_injective false), ih.map (vecCons_injective true), ?_⟩
      intro x hx y hy heq
      rcases List.mem_map.mp hx with ⟨x', _, rfl⟩
      rcases List.mem_map.mp hy with ⟨y', _, rfl⟩
      have h0 := congrFun heq 0
      simp only [vecCons_zero] at h0
      cases h0

/-- Canonical duplicate-free enumeration of all `(2 ^ n) ^ k` tuples `Fin k → Fin n → Bool`. -/
def allTuples : (k n : Nat) → List (Fin k → Fin n → Bool)
  | 0, _ => [fun i => Fin.elim0 i]
  | k + 1, n =>
      (allVecs n).flatMap fun x =>
        (allTuples k n).map fun xs => vecCons x xs

private theorem list_length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (m : Nat)
    (hm : ∀ x ∈ xs, (f x).length = m) :
    (xs.flatMap f).length = xs.length * m := by
  induction xs with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [hm x List.mem_cons_self, ih (fun y hy => hm y (List.mem_cons_of_mem x hy)), Nat.succ_mul]
      omega

/-- `allTuples k n` contains exactly `(2 ^ n) ^ k` tuples. -/
theorem allTuples_length (k n : Nat) : (allTuples k n).length = (2 ^ n) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [allTuples]
      rw [list_length_flatMap_const _ _ ((2 ^ n) ^ k) (fun _ _ => by
        rw [List.length_map, ih])]
      rw [allVecs_length, Nat.pow_succ']

/-- Every tuple `xs : Fin k → Fin n → Bool` belongs to `allTuples k n`. -/
theorem mem_allTuples {k n : Nat} (xs : Fin k → Fin n → Bool) :
    xs ∈ allTuples k n := by
  induction k with
  | zero =>
      have hxs : xs = (fun i => Fin.elim0 i) := by
        funext i; exact Fin.elim0 i
      rw [hxs]
      exact List.Mem.head _
  | succ k ih =>
      rw [← vecCons_eta xs, allTuples]
      exact List.mem_flatMap.mpr
        ⟨xs 0, mem_allVecs _, List.mem_map.mpr ⟨fun i => xs i.succ, ih _, rfl⟩⟩

/-- `allTuples k n` contains no duplicate tuples. -/
theorem allTuples_nodup (k n : Nat) : (allTuples k n).Nodup := by
  induction k with
  | zero => exact List.nodup_singleton _
  | succ k ih =>
      dsimp only [allTuples]
      rw [List.nodup_flatMap]
      refine ⟨fun x _ => ih.map (vecCons_injective x), ?_⟩
      refine (allVecs_nodup n).imp ?_
      intro x y hne t ht1 ht2
      rcases List.mem_map.mp ht1 with ⟨a, _, rfl⟩
      rcases List.mem_map.mp ht2 with ⟨b, _, heq⟩
      have h0 := congrFun heq 0
      simp only [vecCons_zero] at h0
      exact hne h0.symm

/-- Flatten a `k`-tuple of `n`-bit vectors into a `(k * n)`-bit vector. -/
def concatVecs {k n : Nat} (xs : Fin k → Fin n → Bool) : Fin (k * n) → Bool :=
  fun i =>
    have hn : 0 < n := by
      cases n with
      | zero => exact absurd i.isLt (by simp)
      | succ m => exact Nat.succ_pos m
    have hlt : i.val < n * k := Nat.mul_comm k n ▸ i.isLt
    xs ⟨i.val / n, Nat.div_lt_of_lt_mul hlt⟩
       ⟨i.val % n, Nat.mod_lt _ hn⟩

/-- Flattening `vecCons x rest` concatenates `vecToWord x` with `vecToWord (concatVecs rest)`. -/
theorem vecToWord_concatVecs_cons {k n : Nat} (x : Fin n → Bool)
    (rest : Fin k → Fin n → Bool) :
    vecToWord (concatVecs (vecCons x rest)) =
      vecToWord x ++ vecToWord (concatVecs rest) := by
  apply List.ext_getElem
  · simp only [vecToWord_length, List.length_append, Nat.succ_mul]
    omega
  · intro i h1 h2
    have hi : i < (k + 1) * n := by
      rw [vecToWord_length] at h1; exact h1
    have hn : 0 < n := by
      cases n with
      | zero => exact absurd hi (by simp)
      | succ m => exact Nat.succ_pos m
    simp only [vecToWord, List.getElem_ofFn, concatVecs]
    by_cases hlt : i < n
    · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hlt)]
      simp only [List.getElem_ofFn]
      have hdiv : i / n = 0 := Nat.div_eq_of_lt hlt
      have hmod : i % n = i := Nat.mod_eq_of_lt hlt
      have hfin0 :
          (⟨i / n, Nat.div_lt_of_lt_mul (Nat.mul_comm (k + 1) n ▸ hi)⟩ : Fin (k + 1)) = 0 :=
        Fin.ext hdiv
      have hfinm : (⟨i % n, Nat.mod_lt i hn⟩ : Fin n) = ⟨i, hlt⟩ := Fin.ext hmod
      rw [hfin0, hfinm, vecCons_zero]
    · have hge : n ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right (by simp only [List.length_ofFn]; exact hge)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      have hsub : i - n < k * n := by
        rw [Nat.succ_mul] at hi; omega
      have hdiv : i / n = (i - n) / n + 1 := by
        have h1' : i = (i - n) + n := by omega
        conv_lhs => rw [h1']
        exact Nat.add_div_right (i - n) hn
      have hmod : i % n = (i - n) % n := by
        have h1' : i = (i - n) + n := by omega
        conv_lhs => rw [h1']
        exact Nat.add_mod_right (i - n) n
      have hfinS :
          (⟨i / n, Nat.div_lt_of_lt_mul (Nat.mul_comm (k + 1) n ▸ hi)⟩ : Fin (k + 1)) =
          Fin.succ ⟨(i - n) / n, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ hsub)⟩ :=
        Fin.ext hdiv
      have hfinm :
          (⟨i % n, Nat.mod_lt i hn⟩ : Fin n) = ⟨(i - n) % n, Nat.mod_lt (i - n) hn⟩ :=
        Fin.ext hmod
      rw [hfinS, hfinm, vecCons_succ]
      rfl

/-- Count bit vectors in `allVecs n` satisfying a Boolean predicate `p`. -/
def countVecs (n : Nat) (p : (Fin n → Bool) → Bool) : Nat :=
  ((allVecs n).filter p).length

/-- Sum an integer-valued function over all `2 ^ n` bit vectors `Fin n → Bool`. -/
def sumVecsZ (n : Nat) (g : (Fin n → Bool) → Int) : Int :=
  ((allVecs n).map g).sum

/-- Sum a rational-valued function over all `2 ^ n` bit vectors `Fin n → Bool`. -/
def sumVecsQ (n : Nat) (g : (Fin n → Bool) → ℚ) : ℚ :=
  ((allVecs n).map g).sum

/-- Sum an integer-valued function over all `(2 ^ n) ^ k` tuples `Fin k → Fin n → Bool`. -/
def sumTuplesZ (k n : Nat) (g : (Fin k → Fin n → Bool) → Int) : Int :=
  ((allTuples k n).map g).sum

/-- Sum a rational-valued function over all `(2 ^ n) ^ k` tuples `Fin k → Fin n → Bool`. -/
def sumTuplesQ (k n : Nat) (g : (Fin k → Fin n → Bool) → ℚ) : ℚ :=
  ((allTuples k n).map g).sum

/-- Count tuples in `allTuples k n` satisfying a Boolean predicate `p`. -/
def countTuples (k n : Nat) (p : (Fin k → Fin n → Bool) → Bool) : Nat :=
  ((allTuples k n).filter p).length

end BitVectors

section B2CircuitCombinators

/-- Negate the output polarity of a `B2Circuit` with zero additional gates. -/
def negateOutB2 (C : B2Circuit) : B2Circuit :=
  ⟨C.varCount, C.gates, C.out.applyNeg true⟩

/-- Optionally negate the output of a `B2Circuit` according to bit `b` (`xor` with constant `b`). -/
def xorConstB2 (C : B2Circuit) (b : Bool) : B2Circuit :=
  if b then negateOutB2 C else C

/-- `negateOutB2` preserves circuit size. -/
@[simp] theorem negateOutB2_size (C : B2Circuit) :
    (negateOutB2 C).size = C.size := rfl

/-- `negateOutB2` preserves variable count. -/
@[simp] theorem negateOutB2_varCount (C : B2Circuit) :
    (negateOutB2 C).varCount = C.varCount := rfl

/-- `negateOutB2` preserves `WellFormed`. -/
theorem negateOutB2_wellFormed {C : B2Circuit} (hwf : C.WellFormed) :
    (negateOutB2 C).WellFormed := by
  refine ⟨?_, hwf.2⟩
  have h1 := hwf.1
  dsimp only [negateOutB2]
  cases ho : C.out with
  | const _ => rfl
  | wire idx neg =>
      rw [ho] at h1
      simpa only [B2Out.applyNeg, B2Out.valid] using h1

/-- Evaluating `negateOutB2 C` flips the Boolean output of `C`. -/
theorem negateOutB2_eval (C : B2Circuit) (z : Word) :
    (negateOutB2 C).eval z = !(C.eval z) := by
  dsimp only [negateOutB2, B2Circuit.eval]
  cases ho : C.out with
  | const b =>
      simp only [B2Out.applyNeg, B2Out.eval, Bool.xor_true]
  | wire idx neg =>
      simp only [B2Out.applyNeg, B2Out.eval]
      cases OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z)) idx <;>
        cases neg <;> rfl

/-- `xorConstB2` preserves circuit size. -/
@[simp] theorem xorConstB2_size (C : B2Circuit) (b : Bool) :
    (xorConstB2 C b).size = C.size := by
  cases b <;> rfl

/-- `xorConstB2` preserves variable count. -/
@[simp] theorem xorConstB2_varCount (C : B2Circuit) (b : Bool) :
    (xorConstB2 C b).varCount = C.varCount := by
  cases b <;> rfl

/-- `xorConstB2` preserves `WellFormed`. -/
theorem xorConstB2_wellFormed {C : B2Circuit} (hwf : C.WellFormed) (b : Bool) :
    (xorConstB2 C b).WellFormed := by
  cases b
  · exact hwf
  · exact negateOutB2_wellFormed hwf

/-- Evaluating `xorConstB2 C b` computes `xor (C.eval z) b`. -/
theorem xorConstB2_eval (C : B2Circuit) (b : Bool) (z : Word) :
    (xorConstB2 C b).eval z = xor (C.eval z) b := by
  cases b
  · simp only [xorConstB2, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
  · simp only [xorConstB2, ↓reduceIte, negateOutB2_eval, Bool.xor_true]

/-- Restricting variable `i` of a circuit with `1 ≤ C.varCount` decrements `varCount` by `1`. -/
theorem restrictVar_varCount {C : B2Circuit} (hvc : 1 ≤ C.varCount)
    (i : Nat) (b : Bool) :
    (C.restrictVar i b).varCount = C.varCount - 1 := by
  dsimp only [B2Circuit.restrictVar]
  split_ifs with hle
  · change 0 = C.varCount - 1; omega
  · rfl

/-- Fix a leading prefix `p : Word` of input variables of `C` to constants without increasing
circuit size. -/
def fixPrefixB2 (C : B2Circuit) : Word → B2Circuit
  | [] => C
  | b :: bs => fixPrefixB2 (C.restrictVar 0 b) bs

/-- `fixPrefixB2` never increases gate count. -/
theorem fixPrefixB2_size_le (C : B2Circuit) (p : Word) :
    (fixPrefixB2 C p).size ≤ C.size := by
  induction p generalizing C with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
      exact Nat.le_trans (ih _) (C.restrictVar_size_le 0 b)

/-- `fixPrefixB2` subtracts `p.length` from `varCount` when `p.length ≤ C.varCount`. -/
theorem fixPrefixB2_varCount {C : B2Circuit} {p : Word} (hp : p.length ≤ C.varCount) :
    (fixPrefixB2 C p).varCount = C.varCount - p.length := by
  induction p generalizing C with
  | nil => simp only [fixPrefixB2, List.length_nil, Nat.sub_zero]
  | cons b bs ih =>
      simp only [List.length_cons] at hp ⊢
      dsimp only [fixPrefixB2]
      have hvc : (C.restrictVar 0 b).varCount = C.varCount - 1 :=
        restrictVar_varCount (by omega) 0 b
      rw [ih (by omega), hvc]
      omega

/-- `fixPrefixB2` preserves `WellFormed` when `p.length ≤ C.varCount`. -/
theorem fixPrefixB2_wellFormed {C : B2Circuit} (hwf : C.WellFormed)
    {p : Word} (hp : p.length ≤ C.varCount) :
    (fixPrefixB2 C p).WellFormed := by
  induction p generalizing C with
  | nil => exact hwf
  | cons b bs ih =>
      simp only [List.length_cons] at hp
      have hwf1 : (C.restrictVar 0 b).WellFormed :=
        C.restrictVar_wellFormed hwf (by omega) b
      have hvc1 : (C.restrictVar 0 b).varCount = C.varCount - 1 :=
        restrictVar_varCount (by omega) 0 b
      exact ih hwf1 (by omega)

/-- Evaluating `fixPrefixB2 C p` on `z` equals evaluating `C` on `p ++ z`. -/
theorem fixPrefixB2_eval {C : B2Circuit} (hwf : C.WellFormed)
    {p z : Word} (hlen : p.length + z.length = C.varCount) :
    (fixPrefixB2 C p).eval z = C.eval (p ++ z) := by
  induction p generalizing C with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.length_cons] at hlen
      dsimp only [fixPrefixB2]
      have hwf1 : (C.restrictVar 0 b).WellFormed :=
        C.restrictVar_wellFormed hwf (by omega) b
      have hvc1 : (C.restrictVar 0 b).varCount = C.varCount - 1 :=
        restrictVar_varCount (by omega) 0 b
      rw [ih hwf1 (by omega)]
      have hlen2 : (bs ++ z).length = C.varCount - 1 := by
        rw [List.length_append]; omega
      rw [C.restrictVar_eval hwf (by omega) b hlen2]
      rfl

private def fixSuffixRev (C : B2Circuit) : Word → B2Circuit
  | [] => C
  | b :: bs => fixSuffixRev (C.restrictVar (C.varCount - 1) b) bs

/-- Fix a trailing suffix `q : Word` of input variables of `C` to constants without increasing
circuit size. -/
def fixSuffixB2 (C : B2Circuit) (q : Word) : B2Circuit :=
  fixSuffixRev C q.reverse

private theorem fixSuffixRev_size_le (C : B2Circuit) (q : Word) :
    (fixSuffixRev C q).size ≤ C.size := by
  induction q generalizing C with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
      exact Nat.le_trans (ih _) (C.restrictVar_size_le (C.varCount - 1) b)

/-- `fixSuffixB2` never increases gate count. -/
theorem fixSuffixB2_size_le (C : B2Circuit) (q : Word) :
    (fixSuffixB2 C q).size ≤ C.size :=
  fixSuffixRev_size_le C q.reverse

private theorem fixSuffixRev_varCount {C : B2Circuit} {q : Word} (hq : q.length ≤ C.varCount) :
    (fixSuffixRev C q).varCount = C.varCount - q.length := by
  induction q generalizing C with
  | nil => simp only [fixSuffixRev, List.length_nil, Nat.sub_zero]
  | cons b bs ih =>
      simp only [List.length_cons] at hq ⊢
      dsimp only [fixSuffixRev]
      have hvc : (C.restrictVar (C.varCount - 1) b).varCount = C.varCount - 1 :=
        restrictVar_varCount (by omega) (C.varCount - 1) b
      rw [ih (by omega), hvc]
      omega

/-- `fixSuffixB2` subtracts `q.length` from `varCount` when `q.length ≤ C.varCount`. -/
theorem fixSuffixB2_varCount {C : B2Circuit} {q : Word} (hq : q.length ≤ C.varCount) :
    (fixSuffixB2 C q).varCount = C.varCount - q.length := by
  dsimp only [fixSuffixB2]
  rw [fixSuffixRev_varCount (by rw [List.length_reverse]; exact hq), List.length_reverse]

private theorem fixSuffixRev_wellFormed {C : B2Circuit} (hwf : C.WellFormed)
    {q : Word} (hq : q.length ≤ C.varCount) :
    (fixSuffixRev C q).WellFormed := by
  induction q generalizing C with
  | nil => exact hwf
  | cons b bs ih =>
      simp only [List.length_cons] at hq
      have hwf1 : (C.restrictVar (C.varCount - 1) b).WellFormed :=
        C.restrictVar_wellFormed hwf (by omega) b
      have hvc1 : (C.restrictVar (C.varCount - 1) b).varCount = C.varCount - 1 :=
        restrictVar_varCount (by omega) (C.varCount - 1) b
      exact ih hwf1 (by omega)

/-- `fixSuffixB2` preserves `WellFormed` when `q.length ≤ C.varCount`. -/
theorem fixSuffixB2_wellFormed {C : B2Circuit} (hwf : C.WellFormed)
    {q : Word} (hq : q.length ≤ C.varCount) :
    (fixSuffixB2 C q).WellFormed :=
  fixSuffixRev_wellFormed hwf (by rw [List.length_reverse]; exact hq)

private theorem insertBit_end (z : Word) (b : Bool) :
    insertBit z z.length b = z ++ [b] := by
  simp only [insertBit, List.take_length, List.drop_length, List.append_nil]

private theorem fixSuffixRev_eval {C : B2Circuit} (hwf : C.WellFormed)
    {q z : Word} (hlen : z.length + q.length = C.varCount) :
    (fixSuffixRev C q).eval z = C.eval (z ++ q.reverse) := by
  induction q generalizing C with
  | nil => simp only [fixSuffixRev, List.reverse_nil, List.append_nil]
  | cons b bs ih =>
      simp only [List.length_cons] at hlen
      dsimp only [fixSuffixRev]
      have hwf1 : (C.restrictVar (C.varCount - 1) b).WellFormed :=
        C.restrictVar_wellFormed hwf (by omega) b
      have hvc1 : (C.restrictVar (C.varCount - 1) b).varCount = C.varCount - 1 :=
        restrictVar_varCount (by omega) (C.varCount - 1) b
      rw [ih hwf1 (by omega)]
      have hlen2 : (z ++ bs.reverse).length = C.varCount - 1 := by
        rw [List.length_append, List.length_reverse]; omega
      rw [C.restrictVar_eval hwf (by omega) b hlen2]
      have hins : insertBit (z ++ bs.reverse) (C.varCount - 1) b = z ++ (b :: bs).reverse := by
        rw [← hlen2, insertBit_end, List.reverse_cons, List.append_assoc]
      rw [hins]

/-- Evaluating `fixSuffixB2 C q` on `z` equals evaluating `C` on `z ++ q`. -/
theorem fixSuffixB2_eval {C : B2Circuit} (hwf : C.WellFormed)
    {q z : Word} (hlen : z.length + q.length = C.varCount) :
    (fixSuffixB2 C q).eval z = C.eval (z ++ q) := by
  dsimp only [fixSuffixB2]
  rw [fixSuffixRev_eval hwf (by rw [List.length_reverse]; exact hlen), List.reverse_reverse]

/-! ### Explicit `B2Circuit` Composition and Unary DP Majority Gadget -/

/-- Well-formedness predicate for a gate list `gs` over `n` input variables. -/
def GatesWF (n : Nat) (gs : List B2Gate) : Prop :=
  ∀ (i : Nat) (hi : i < gs.length), gs[i].lhs < n + i ∧ gs[i].rhs < n + i

/-- Shift wire indices at or above `n` upward by `offset`, keeping input wires `< n` fixed. -/
def shiftWire (n offset w : Nat) : Nat :=
  if w < n then w else w + offset

/-- Shift both input wire indices of a `B2Gate` above `n` by `offset`. -/
def shiftGate (n offset : Nat) (g : B2Gate) : B2Gate :=
  ⟨g.op, shiftWire n offset g.lhs, shiftWire n offset g.rhs⟩

/-- Shift the output wire index of a `B2Out` above `n` by `offset`. -/
def shiftOut (n offset : Nat) : B2Out → B2Out
  | .const b => .const b
  | .wire idx neg => .wire (shiftWire n offset idx) neg

private theorem shiftWire_lt {n offset w bound : Nat} (hw : w < n + bound) :
    shiftWire n offset w < n + offset + bound := by
  dsimp only [shiftWire]
  split_ifs <;> omega

/-- Inline a well-formed `n`-input `B2Circuit` `C` into an existing gate list `gs`, returning the
extended gate list and a `B2Out` evaluating to `C.eval z`. -/
def appendSubcircuit (n : Nat) (gs : List B2Gate) (C : B2Circuit) : List B2Gate × B2Out :=
  (gs ++ C.gates.map (shiftGate n gs.length), shiftOut n gs.length C.out)

/-- Inlining `C` appends exactly `C.size` gates. -/
theorem appendSubcircuit_length (n : Nat) (gs : List B2Gate) (C : B2Circuit) :
    (appendSubcircuit n gs C).1.length = gs.length + C.size := by
  simp only [appendSubcircuit, B2Circuit.size, List.length_append, List.length_map]

/-- Inlining a well-formed `n`-input subcircuit preserves `GatesWF` and produces a valid `B2Out`. -/
theorem appendSubcircuit_wf {n : Nat} {gs : List B2Gate} {C : B2Circuit}
    (hgs : GatesWF n gs) (hwf : C.WellFormed) (hvc : C.varCount = n) :
    GatesWF n (appendSubcircuit n gs C).1 ∧
    (appendSubcircuit n gs C).2.valid (n + (appendSubcircuit n gs C).1.length) = true := by
  constructor
  · intro i hi
    dsimp only [appendSubcircuit] at hi ⊢
    by_cases hlt : i < gs.length
    · rw [List.getElem_append_left hlt]
      exact hgs i hlt
    · have hge : gs.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge, List.getElem_map]
      have hj : i - gs.length < C.gates.length := by
        simp only [List.length_append, List.length_map] at hi; omega
      have hgate := hwf.2 ⟨i - gs.length, hj⟩
      dsimp only [shiftGate] at hgate ⊢
      rw [hvc] at hgate
      have h1 := shiftWire_lt (offset := gs.length) hgate.1
      have h2 := shiftWire_lt (offset := gs.length) hgate.2
      exact ⟨by omega, by omega⟩
  · dsimp only [appendSubcircuit]
    rw [List.length_append, List.length_map]
    have hco := hwf.1
    rw [hvc] at hco
    cases ho : C.out with
    | const _ => rfl
    | wire idx neg =>
        rw [ho] at hco
        simp only [B2Out.valid, decide_eq_true_eq] at hco
        simp only [shiftOut, B2Out.valid, decide_eq_true_eq]
        have h1 := shiftWire_lt (offset := gs.length) hco
        omega

/-- Evaluating `appendSubcircuit n gs C` yields `C.eval z` at its returned output wire. -/
theorem appendSubcircuit_eval {n : Nat} {gs : List B2Gate} {C : B2Circuit}
    (hwf : C.WellFormed) (hvc : C.varCount = n) (z : Word) :
    (appendSubcircuit n gs C).2.eval
      (evalB2Gates (appendSubcircuit n gs C).1 (padInput n z)) = C.eval z := by
  let offset := gs.length
  let base := evalB2Gates gs (padInput n z)
  have hbase_len : base.length = n + offset := by
    dsimp only [base, offset]; rw [evalB2Gates_length, padInput_length]
  have hind : ∀ (m : Nat) (hm : m ≤ C.gates.length),
      (evalB2Gates ((C.gates.take m).map (shiftGate n offset)) base).length = n + offset + m ∧
      (evalB2Gates (C.gates.take m) (padInput n z)).length = n + m ∧
      ∀ w < n + m,
        OracleCircuit.lookup
          (evalB2Gates ((C.gates.take m).map (shiftGate n offset)) base)
          (shiftWire n offset w) =
        OracleCircuit.lookup (evalB2Gates (C.gates.take m) (padInput n z)) w := by
    intro m
    induction m with
    | zero =>
        intro _
        simp only [List.take_zero, List.map_nil, evalB2Gates, hbase_len, padInput_length,
          Nat.add_zero, true_and]
        intro w hw
        have hsh : shiftWire n offset w = w := by
          dsimp only [shiftWire]; simp only [hw, ↓reduceIte]
        rw [hsh]
        exact evalB2Gates_prefix gs (padInput n z) (by rw [padInput_length]; exact hw)
    | succ m ih =>
        intro hm
        have hm0 : m < C.gates.length := by omega
        rcases ih (by omega) with ⟨hl1, hl2, hagree⟩
        rw [List.take_succ_eq_append_getElem hm0, List.map_append, List.map_singleton,
          evalB2Gates_append, evalB2Gates_append]
        set v₁ := evalB2Gates ((C.gates.take m).map (shiftGate n offset)) base
        set v₂ := evalB2Gates (C.gates.take m) (padInput n z)
        let g := C.gates[m]'hm0
        have hg_wf := hwf.2 ⟨m, hm0⟩
        rw [hvc] at hg_wf
        have hstep :
            (shiftGate n offset g).op.eval
              (OracleCircuit.lookup v₁ (shiftGate n offset g).lhs)
              (OracleCircuit.lookup v₁ (shiftGate n offset g).rhs) =
            g.op.eval (OracleCircuit.lookup v₂ g.lhs) (OracleCircuit.lookup v₂ g.rhs) := by
          dsimp only [shiftGate]
          rw [hagree g.lhs hg_wf.1, hagree g.rhs hg_wf.2]
        dsimp only [evalB2Gates]
        refine ⟨by rw [List.length_append, List.length_singleton, hl1]; omega,
          by rw [List.length_append, List.length_singleton, hl2]; omega, fun w hw => ?_⟩
        by_cases hlast : w = n + m
        · subst hlast
          have hsh : shiftWire n offset (n + m) = n + offset + m := by
            dsimp only [shiftWire]
            have hnot : ¬ (n + m < n) := by omega
            simp only [hnot, ↓reduceIte]
            omega
          rw [hsh, lookup_append_singleton_eq hl1, lookup_append_singleton_eq hl2]
          exact hstep
        · have hlt : w < n + m := by omega
          have hsh_lt : shiftWire n offset w < n + offset + m := shiftWire_lt hlt
          rw [lookup_append_left_lt (hl1 ▸ hsh_lt), lookup_append_left_lt (hl2 ▸ hlt)]
          exact hagree w hlt
  have hall := hind C.gates.length (Nat.le_refl _)
  rw [List.take_length] at hall
  rcases hall with ⟨_, _, hagree⟩
  dsimp only [appendSubcircuit, B2Circuit.eval]
  rw [evalB2Gates_append, hvc]
  have hco := hwf.1
  rw [hvc] at hco
  cases ho : C.out with
  | const b => rfl
  | wire idx neg =>
      rw [ho] at hco
      simp only [B2Out.valid, decide_eq_true_eq] at hco
      simp only [shiftOut, B2Out.eval]
      rw [hagree idx hco]

/-- Combine two `B2Out` expressions with binary operation `op`, appending at most `1` gate.
Constant inputs are folded without adding any gate. -/
def emitGateOp (n : Nat) (gs : List B2Gate) (op : B2Op) (o₁ o₂ : B2Out) :
    List B2Gate × B2Out :=
  match o₁, o₂ with
  | .const c₁, .const c₂ => (gs, .const (op.eval c₁ c₂))
  | .const c₁, .wire w₂ neg₂ =>
      let v0 := op.eval c₁ neg₂
      let v1 := op.eval c₁ (!neg₂)
      if v0 == v1 then (gs, .const v0) else (gs, .wire w₂ v0)
  | .wire w₁ neg₁, .const c₂ =>
      let v0 := op.eval neg₁ c₂
      let v1 := op.eval (!neg₁) c₂
      if v0 == v1 then (gs, .const v0) else (gs, .wire w₁ v0)
  | .wire w₁ neg₁, .wire w₂ neg₂ =>
      let op1 := if neg₁ then op.flipLeft else op
      let op2 := if neg₂ then op1.flipRight else op1
      (gs ++ [⟨op2, w₁, w₂⟩], .wire (n + gs.length) false)

/-- `emitGateOp` always returns an extension of `gs` (`gs ++ extra`). -/
theorem emitGateOp_prefix (n : Nat) (gs : List B2Gate) (op : B2Op) (o₁ o₂ : B2Out) :
    ∃ extra : List B2Gate, extra.length ≤ 1 ∧ (emitGateOp n gs op o₁ o₂).1 = gs ++ extra := by
  cases o₁ with
  | const c₁ =>
      cases o₂ with
      | const c₂ => exact ⟨[], Nat.zero_le 1, by simp [emitGateOp]⟩
      | wire w₂ neg₂ =>
          dsimp only [emitGateOp]
          split_ifs <;> exact ⟨[], Nat.zero_le 1, by simp⟩
  | wire w₁ neg₁ =>
      cases o₂ with
      | const c₂ =>
          dsimp only [emitGateOp]
          split_ifs <;> exact ⟨[], Nat.zero_le 1, by simp⟩
      | wire w₂ neg₂ =>
          exact ⟨[_], Nat.le_refl 1, rfl⟩

/-- `emitGateOp` adds at most `1` gate. -/
theorem emitGateOp_length_le (n : Nat) (gs : List B2Gate) (op : B2Op) (o₁ o₂ : B2Out) :
    (emitGateOp n gs op o₁ o₂).1.length ≤ gs.length + 1 := by
  rcases emitGateOp_prefix n gs op o₁ o₂ with ⟨extra, hlen, heq⟩
  rw [heq, List.length_append]
  omega

/-- `emitGateOp` preserves `GatesWF` and returns a valid `B2Out`. -/
theorem emitGateOp_wf {n : Nat} {gs : List B2Gate} (op : B2Op) {o₁ o₂ : B2Out}
    (hgs : GatesWF n gs) (h1 : o₁.valid (n + gs.length) = true)
    (h2 : o₂.valid (n + gs.length) = true) :
    GatesWF n (emitGateOp n gs op o₁ o₂).1 ∧
    (emitGateOp n gs op o₁ o₂).2.valid (n + (emitGateOp n gs op o₁ o₂).1.length) = true := by
  cases o₁ with
  | const c₁ =>
      cases o₂ with
      | const c₂ => exact ⟨hgs, rfl⟩
      | wire w₂ neg₂ =>
          dsimp only [emitGateOp]
          split_ifs
          · exact ⟨hgs, rfl⟩
          · exact ⟨hgs, h2⟩
  | wire w₁ neg₁ =>
      cases o₂ with
      | const c₂ =>
          dsimp only [emitGateOp]
          split_ifs
          · exact ⟨hgs, rfl⟩
          · exact ⟨hgs, h1⟩
      | wire w₂ neg₂ =>
          simp only [B2Out.valid, decide_eq_true_eq] at h1 h2
          dsimp only [emitGateOp]
          constructor
          · intro i hi
            rw [List.length_append, List.length_singleton] at hi
            by_cases hlt : i < gs.length
            · rw [List.getElem_append_left hlt]
              exact hgs i hlt
            · have hi_eq : i = gs.length := by omega
              subst hi_eq
              simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem_cons_zero]
              exact ⟨h1, h2⟩
          · rw [List.length_append, List.length_singleton]
            simp only [B2Out.valid, decide_eq_true_eq]
            omega

/-- Evaluating `emitGateOp` computes `op.eval` on the evaluated values of `o₁` and `o₂`. -/
theorem emitGateOp_eval {n : Nat} {gs : List B2Gate} {op : B2Op} {o₁ o₂ : B2Out} (z : Word) :
    let res := emitGateOp n gs op o₁ o₂
    let vals := evalB2Gates gs (padInput n z)
    res.2.eval (evalB2Gates res.1 (padInput n z)) = op.eval (o₁.eval vals) (o₂.eval vals) := by
  dsimp only
  cases o₁ with
  | const c₁ =>
      cases o₂ with
      | const c₂ => rfl
      | wire w₂ neg₂ =>
          dsimp only [emitGateOp]
          cases h0 : op.eval c₁ neg₂ <;> cases h1 : op.eval c₁ (!neg₂) <;>
            cases hx : OracleCircuit.lookup (evalB2Gates gs (padInput n z)) w₂ <;>
            simp [B2Out.eval, h0, h1, hx]
  | wire w₁ neg₁ =>
      cases o₂ with
      | const c₂ =>
          dsimp only [emitGateOp]
          cases h0 : op.eval neg₁ c₂ <;> cases h1 : op.eval (!neg₁) c₂ <;>
            cases hx : OracleCircuit.lookup (evalB2Gates gs (padInput n z)) w₁ <;>
            simp [B2Out.eval, h0, h1, hx]
      | wire w₂ neg₂ =>
          dsimp only [emitGateOp]
          rw [evalB2Gates_append]
          set vals := evalB2Gates gs (padInput n z)
          have hlen : vals.length = n + gs.length := by
            dsimp only [vals]; rw [evalB2Gates_length, padInput_length]
          dsimp only [evalB2Gates, B2Out.eval]
          rw [lookup_append_singleton_eq hlen, Bool.xor_false]
          cases neg₁ <;> cases neg₂ <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true,
              B2Op.eval_flipLeft, B2Op.eval_flipRight]

/-- Appending extra gates preserves the evaluated value of any `B2Out` valid on the prefix. -/
theorem B2Out.eval_append_gates {n : Nat} {gs extra : List B2Gate} {o : B2Out}
    (ho : o.valid (n + gs.length) = true) (z : Word) :
    o.eval (evalB2Gates (gs ++ extra) (padInput n z)) =
      o.eval (evalB2Gates gs (padInput n z)) := by
  rw [evalB2Gates_append]
  cases o with
  | const _ => rfl
  | wire idx neg =>
      simp only [B2Out.valid, decide_eq_true_eq] at ho
      dsimp only [B2Out.eval]
      rw [evalB2Gates_prefix extra (evalB2Gates gs (padInput n z))
        (by rw [evalB2Gates_length, padInput_length]; exact ho)]

/-- Extending the valid-wire bound preserves `B2Out.valid`. -/
theorem B2Out.valid_mono {o : B2Out} {b₁ b₂ : Nat} (h : o.valid b₁ = true) (hle : b₁ ≤ b₂) :
    o.valid b₂ = true := by
  cases o with
  | const _ => rfl
  | wire idx neg =>
      simp only [B2Out.valid, decide_eq_true_eq] at h ⊢
      omega

/-- Count `true` entries in a list of Booleans. -/
def countTrue (bs : List Bool) : Nat :=
  (bs.filter id).length

/-- Strict majority of a list of Booleans (`true` iff strictly more than half are `true`). -/
def majBits (bs : List Bool) : Bool :=
  decide (2 * countTrue bs > bs.length)

/-- Threshold predicate: at least `j` entries in `bs` are `true`. -/
def atLeastBits (bs : List Bool) (j : Nat) : Bool :=
  decide (j ≤ countTrue bs)

/-- `majBits bs` equals `atLeastBits bs (bs.length / 2 + 1)`. -/
theorem majBits_eq_atLeast (bs : List Bool) :
    majBits bs = atLeastBits bs (bs.length / 2 + 1) := by
  dsimp only [majBits, atLeastBits]
  have hiff : (2 * countTrue bs > bs.length) ↔ (bs.length / 2 + 1 ≤ countTrue bs) := by omega
  exact decide_eq_decide.mpr hiff

private theorem atLeastBits_cons (b : Bool) (bs : List Bool) (j : Nat) :
    atLeastBits (b :: bs) (j + 1) = (atLeastBits bs (j + 1) || (b && atLeastBits bs j)) := by
  dsimp only [atLeastBits, countTrue]
  cases b
  · simp only [List.filter_cons, id_eq, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
      Bool.or_false]
    rfl
  · simp only [List.filter_cons, id_eq, ↓reduceIte, List.length_cons, Bool.true_and]
    by_cases h1 : j + 1 ≤ (bs.filter id).length
    · have h2 : j ≤ (bs.filter id).length := by omega
      have h3 : j + 1 ≤ (bs.filter id).length + 1 := by omega
      simp only [h1, h2, h3, decide_true, Bool.or_true]
    · by_cases h2 : j ≤ (bs.filter id).length
      · have h3 : j + 1 ≤ (bs.filter id).length + 1 := by omega
        simp only [h1, h2, h3, decide_false, decide_true, Bool.false_or]
      · have h3 : ¬ (j + 1 ≤ (bs.filter id).length + 1) := by omega
        simp only [h1, h2, h3, decide_false, Bool.or_false]

/-- One DP layer updating the unary threshold outputs for thresholds `1..k` upon reading bit `b`.
Takes `prev` (length `k`, where `prev[j]` computes `atLeast processed (j + 1)`) and returns the
updated gate list and new threshold outputs (length `k`). -/
private def dpThresholdLayer (n : Nat) (gs : List B2Gate) (b : B2Out) :
    B2Out → List B2Out → List B2Gate × List B2Out
  | _, [] => (gs, [])
  | prevBelow, prevHere :: rest =>
      let (gs1, andOut) := emitGateOp n gs B2Op.andOp b prevBelow
      let (gs2, orOut) := emitGateOp n gs1 B2Op.orOp prevHere andOut
      let (gs3, tailOuts) := dpThresholdLayer n gs2 b prevHere rest
      (gs3, orOut :: tailOuts)

private theorem dpThresholdLayer_spec (n : Nat) (gs : List B2Gate) (b : B2Out)
    (prevBelow : B2Out) (prevs : List B2Out)
    (hgs : GatesWF n gs) (hb : b.valid (n + gs.length) = true)
    (hpb : prevBelow.valid (n + gs.length) = true)
    (hpv : ∀ o ∈ prevs, o.valid (n + gs.length) = true) :
    let res := dpThresholdLayer n gs b prevBelow prevs
    (∃ extra : List B2Gate, extra.length ≤ 2 * prevs.length ∧ res.1 = gs ++ extra) ∧
    GatesWF n res.1 ∧
    res.2.length = prevs.length ∧
    (∀ o ∈ res.2, o.valid (n + res.1.length) = true) ∧
    (∀ (z : Word) (j : Nat) (hj : j < prevs.length) (hj' : j < res.2.length),
      let vals0 := evalB2Gates gs (padInput n z)
      let vals1 := evalB2Gates res.1 (padInput n z)
      (res.2[j]'hj').eval vals1 =
        (prevs[j].eval vals0 ||
          (b.eval vals0 &&
            (if _hj0 : j = 0 then prevBelow else prevs[j - 1]'(by omega)).eval vals0))) := by
  induction prevs generalizing gs prevBelow with
  | nil =>
      refine ⟨⟨[], by simp, by simp [dpThresholdLayer]⟩, hgs, rfl, ?_, ?_⟩
      · intro o ho; cases ho
      · intro z j hj; cases hj
  | cons prevHere rest ih =>
      dsimp only [dpThresholdLayer]
      set r1 := emitGateOp n gs B2Op.andOp b prevBelow
      have hpre1 := emitGateOp_prefix n gs B2Op.andOp b prevBelow
      rcases hpre1 with ⟨e1, he1_len, hr1_eq⟩
      have hwf1 := emitGateOp_wf B2Op.andOp hgs hb hpb
      have hph_v0 : prevHere.valid (n + gs.length) = true := hpv prevHere List.mem_cons_self
      have hgs_le1 : gs.length ≤ r1.1.length := by rw [hr1_eq, List.length_append]; omega
      have hph_v1 : prevHere.valid (n + r1.1.length) = true :=
        B2Out.valid_mono hph_v0 (by omega)
      set r2 := emitGateOp n r1.1 B2Op.orOp prevHere r1.2
      have hpre2 := emitGateOp_prefix n r1.1 B2Op.orOp prevHere r1.2
      rcases hpre2 with ⟨e2, he2_len, hr2_eq⟩
      have hwf2 := emitGateOp_wf B2Op.orOp hwf1.1 hph_v1 hwf1.2
      have hr1_le2 : r1.1.length ≤ r2.1.length := by rw [hr2_eq, List.length_append]; omega
      have hgs_le2 : gs.length ≤ r2.1.length := Nat.le_trans hgs_le1 hr1_le2
      have hb_v2 : b.valid (n + r2.1.length) = true := B2Out.valid_mono hb (by omega)
      have hph_v2 : prevHere.valid (n + r2.1.length) = true := B2Out.valid_mono hph_v0 (by omega)
      have hrest_v2 : ∀ o ∈ rest, o.valid (n + r2.1.length) = true := fun o ho =>
        B2Out.valid_mono (hpv o (List.mem_cons_of_mem _ ho)) (by omega)
      have hrec := ih r2.1 prevHere hwf2.1 hb_v2 hph_v2 hrest_v2
      rcases hrec with ⟨⟨e3, he3_len, hr3_eq⟩, hwf3, hlen3, hv3, heval3⟩
      set r3 := dpThresholdLayer n r2.1 b prevHere rest
      have hr2_le3 : r2.1.length ≤ r3.1.length := by rw [hr3_eq, List.length_append]; omega
      refine ⟨?_, hwf3, by simp only [List.length_cons, hlen3], ?_, ?_⟩
      · refine ⟨e1 ++ (e2 ++ e3), ?_, ?_⟩
        · simp only [List.length_append, List.length_cons]; omega
        · rw [hr3_eq, hr2_eq, hr1_eq, List.append_assoc, List.append_assoc]
      · intro o ho
        rcases List.mem_cons.mp ho with rfl | ho'
        · exact B2Out.valid_mono hwf2.2 (by dsimp only [r3, r2, r1] at hr2_le3 ⊢; omega)
        · exact hv3 o ho'
      · intro z j hj hj'
        cases j with
        | zero =>
            simp only [List.getElem_cons_zero, ↓reduceDIte]
            have hstep3 : r2.2.eval (evalB2Gates r3.1 (padInput n z)) =
                r2.2.eval (evalB2Gates r2.1 (padInput n z)) := by
              rw [hr3_eq]; exact B2Out.eval_append_gates hwf2.2 z
            rw [hstep3]
            have he2_eval := emitGateOp_eval (n := n) (gs := r1.1) (op := B2Op.orOp)
              (o₁ := prevHere) (o₂ := r1.2) z
            change r2.2.eval (evalB2Gates r2.1 (padInput n z)) = _
            rw [he2_eval]
            have he1_eval := emitGateOp_eval (n := n) (gs := gs) (op := B2Op.andOp)
              (o₁ := b) (o₂ := prevBelow) z
            change B2Op.orOp.eval (prevHere.eval (evalB2Gates r1.1 (padInput n z)))
              (r1.2.eval (evalB2Gates r1.1 (padInput n z))) = _
            rw [he1_eval, hr1_eq, B2Out.eval_append_gates hph_v0 z]
            cases prevHere.eval (evalB2Gates gs (padInput n z)) <;>
              cases b.eval (evalB2Gates gs (padInput n z)) <;>
              cases prevBelow.eval (evalB2Gates gs (padInput n z)) <;> rfl
        | succ j' =>
            have hj1 : j' < rest.length := by simp only [List.length_cons] at hj; omega
            have hj2 : j' < r3.2.length := by rw [hlen3]; exact hj1
            simp only [List.getElem_cons_succ, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
              ↓reduceDIte, Nat.add_sub_cancel]
            have hrec_j := heval3 z j' hj1 hj2
            rw [hrec_j]
            have hr2_eq_gs : r2.1 = gs ++ (e1 ++ e2) := by
              rw [hr2_eq, hr1_eq, List.append_assoc]
            have hrest_j_v0 : rest[j'].valid (n + gs.length) = true :=
              hpv rest[j'] (List.mem_cons_of_mem _ (List.getElem_mem hj1))
            rw [hr2_eq_gs, B2Out.eval_append_gates hrest_j_v0 z, B2Out.eval_append_gates hb z]
            cases j' with
            | zero =>
                simp only [↓reduceDIte, List.getElem_cons_zero]
                rw [B2Out.eval_append_gates hph_v0 z]
            | succ j'' =>
                simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte,
                  Nat.add_sub_cancel, List.getElem_cons_succ]
                have hprev_v0 : rest[j''].valid (n + gs.length) = true :=
                  hpv rest[j''] (List.mem_cons_of_mem _ (List.getElem_mem (by omega)))
                rw [B2Out.eval_append_gates hprev_v0 z]

/-- Fold `dpThresholdLayer` across a list of bit wires `bits` to build threshold outputs for
thresholds `1..k`. -/
private def dpThresholdFold (n : Nat) (gs : List B2Gate) (dp : List B2Out) :
    List B2Out → List B2Gate × List B2Out
  | [] => (gs, dp)
  | b :: bs =>
      let (gs1, dp1) := dpThresholdLayer n gs b (.const true) dp
      dpThresholdFold n gs1 dp1 bs

private theorem dpThresholdFold_spec (n k : Nat) (gs : List B2Gate) (dp : List B2Out)
    (bits : List B2Out) (hgs : GatesWF n gs) (hdp_len : dp.length = k)
    (hdp_v : ∀ o ∈ dp, o.valid (n + gs.length) = true)
    (hbits_v : ∀ b ∈ bits, b.valid (n + gs.length) = true) :
    let res := dpThresholdFold n gs dp bits
    (∃ extra : List B2Gate, extra.length ≤ 2 * bits.length * k ∧ res.1 = gs ++ extra) ∧
    GatesWF n res.1 ∧
    res.2.length = k ∧
    (∀ o ∈ res.2, o.valid (n + res.1.length) = true) ∧
    (∀ (z : Word) (prevBits : List Bool),
      (∀ (j : Nat), j < k → ∀ (hj_dp : j < dp.length),
        (dp[j]'hj_dp).eval (evalB2Gates gs (padInput n z)) =
          atLeastBits prevBits (j + 1)) →
      ∀ (j : Nat), j < k → ∀ (hj' : j < res.2.length),
        (res.2[j]'hj').eval (evalB2Gates res.1 (padInput n z)) =
          atLeastBits
            ((bits.map fun b => b.eval (evalB2Gates gs (padInput n z))).reverse ++ prevBits)
            (j + 1)) := by
  induction bits generalizing gs dp with
  | nil =>
      refine ⟨⟨[], by simp, by simp [dpThresholdFold]⟩, hgs, hdp_len, hdp_v, ?_⟩
      intro z prevBits hinit j hj hj'
      dsimp only [dpThresholdFold]
      simpa only [List.map_nil, List.reverse_nil, List.nil_append] using hinit j hj hj'
  | cons b bs ih =>
      dsimp only [dpThresholdFold]
      have hb_v : b.valid (n + gs.length) = true := hbits_v b List.mem_cons_self
      have hlayer := dpThresholdLayer_spec n gs b (.const true) dp hgs hb_v rfl hdp_v
      rcases hlayer with ⟨⟨e1, he1_len, hr1_eq⟩, hwf1, hlen1, hv1, heval1⟩
      set r1 := dpThresholdLayer n gs b (.const true) dp
      have hgs_le1 : gs.length ≤ r1.1.length := by rw [hr1_eq, List.length_append]; omega
      have hbs_v1 : ∀ o ∈ bs, o.valid (n + r1.1.length) = true := fun o ho =>
        B2Out.valid_mono (hbits_v o (List.mem_cons_of_mem _ ho)) (by omega)
      have hrec := ih r1.1 r1.2 hwf1 (hlen1.trans hdp_len) hv1 hbs_v1
      rcases hrec with ⟨⟨e2, he2_len, hr2_eq⟩, hwf2, hlen2, hv2, heval2⟩
      refine ⟨?_, hwf2, hlen2, hv2, ?_⟩
      · refine ⟨e1 ++ e2, ?_, ?_⟩
        · rw [List.length_append, List.length_cons]
          rw [hdp_len] at he1_len
          have hmul : 2 * (bs.length + 1) * k = 2 * bs.length * k + 2 * k := by
            rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
          omega
        · rw [hr2_eq, hr1_eq, List.append_assoc]
      · intro z prevBits hinit j hj hj'
        have hstep_init : ∀ (i : Nat) (hi : i < k) (hi_r1 : i < r1.2.length),
            (r1.2[i]'hi_r1).eval (evalB2Gates r1.1 (padInput n z)) =
              atLeastBits (b.eval (evalB2Gates gs (padInput n z)) :: prevBits) (i + 1) := by
          intro i hi hi_r1
          have hi_dp : i < dp.length := hdp_len.symm ▸ hi
          have he := heval1 z i hi_dp hi_r1
          rw [he, hinit i hi hi_dp, atLeastBits_cons]
          cases i with
          | zero =>
              simp only [↓reduceDIte, B2Out.eval, atLeastBits, Nat.zero_le, decide_true]
          | succ i' =>
              simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte,
                Nat.add_sub_cancel]
              rw [hinit i' (by omega) (by omega)]
        have hres := heval2 z (b.eval (evalB2Gates gs (padInput n z)) :: prevBits)
          hstep_init j hj hj'
        have hmap_eq : bs.map (fun o => o.eval (evalB2Gates r1.1 (padInput n z))) =
            bs.map (fun o => o.eval (evalB2Gates gs (padInput n z))) := by
          refine List.map_congr_left fun o ho => ?_
          rw [hr1_eq]
          exact B2Out.eval_append_gates (hbits_v o (List.mem_cons_of_mem _ ho)) z
        rw [hmap_eq] at hres
        simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          using hres

private theorem countTrue_reverse (bs : List Bool) :
    countTrue bs.reverse = countTrue bs := by
  simp only [countTrue, List.filter_reverse, List.length_reverse]

/-- Inline a list of `n`-input `B2Circuit`s into an existing gate list, returning the extended gate
list and the list of corresponding output `B2Out` expressions. -/
def appendCircuitList (n : Nat) (gs : List B2Gate) :
    List B2Circuit → List B2Gate × List B2Out
  | [] => (gs, [])
  | C :: cs =>
      let (gs1, out1) := appendSubcircuit n gs C
      let (gs2, outs) := appendCircuitList n gs1 cs
      (gs2, out1 :: outs)

private theorem appendCircuitList_spec (n s : Nat) (gs : List B2Gate) (cs : List B2Circuit)
    (hgs : GatesWF n gs)
    (hcs : ∀ C ∈ cs, C.WellFormed ∧ C.varCount = n ∧ C.size ≤ s) :
    let res := appendCircuitList n gs cs
    (∃ extra : List B2Gate, extra.length ≤ cs.length * s ∧ res.1 = gs ++ extra) ∧
    GatesWF n res.1 ∧
    res.2.length = cs.length ∧
    (∀ o ∈ res.2, o.valid (n + res.1.length) = true) ∧
    (∀ z : Word,
      res.2.map (fun o => o.eval (evalB2Gates res.1 (padInput n z))) =
        cs.map (fun C => C.eval z)) := by
  induction cs generalizing gs with
  | nil =>
      refine ⟨⟨[], by simp, by simp [appendCircuitList]⟩, hgs, rfl, ?_, ?_⟩
      · intro o ho; cases ho
      · intro z; rfl
  | cons C cs ih =>
      dsimp only [appendCircuitList]
      obtain ⟨hwfC, hvcC, hszC⟩ := hcs C List.mem_cons_self
      set r1 := appendSubcircuit n gs C
      have hwf1 := appendSubcircuit_wf hgs hwfC hvcC
      have hrec := ih r1.1 hwf1.1 (fun C' hC' => hcs C' (List.mem_cons_of_mem _ hC'))
      rcases hrec with ⟨⟨e2, he2_len, hr2_eq⟩, hwf2, hlen2, hv2, heval2⟩
      set r2 := appendCircuitList n r1.1 cs
      have hr1_le2 : r1.1.length ≤ r2.1.length := by rw [hr2_eq, List.length_append]; omega
      refine ⟨?_, hwf2, by simp only [List.length_cons, hlen2], ?_, ?_⟩
      · refine ⟨C.gates.map (shiftGate n gs.length) ++ e2, ?_, ?_⟩
        · rw [List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
          dsimp only [B2Circuit.size] at hszC
          omega
        · rw [hr2_eq]
          dsimp only [r1, appendSubcircuit]
          rw [List.append_assoc]
      · intro o ho
        rcases List.mem_cons.mp ho with rfl | ho'
        · exact B2Out.valid_mono hwf1.2 (by dsimp only [r2, r1] at hr1_le2 ⊢; omega)
        · exact hv2 o ho'
      · intro z
        simp only [List.map_cons]
        congr 1
        · rw [hr2_eq, B2Out.eval_append_gates hwf1.2 z]
          exact appendSubcircuit_eval hwfC hvcC z
        · exact heval2 z

/-- Explicit polynomial gate-count upper bound `T * s + T * (T + 2)` for taking the majority of at
most `T` `B2Circuit`s of size `≤ s`. -/
def majorityCircuitSizeBound (T s : Nat) : Nat :=
  T * s + T * (T + 2)

/-- `majorityCircuitSizeBound` is monotone in the number of constituent circuits `T`. -/
theorem majorityCircuitSizeBound_mono_left {T₁ T₂ s : Nat} (h : T₁ ≤ T₂) :
    majorityCircuitSizeBound T₁ s ≤ majorityCircuitSizeBound T₂ s := by
  dsimp only [majorityCircuitSizeBound]
  have h1 : T₁ * s ≤ T₂ * s := Nat.mul_le_mul_right s h
  have h2 : T₁ * (T₁ + 2) ≤ T₂ * (T₂ + 2) := Nat.mul_le_mul h (by omega)
  omega

/-- Construct an explicit `n`-input `B2Circuit` computing the strict majority `majBits` of a list
`cs` of `n`-input `B2Circuit`s via a unary dynamic-programming threshold network. -/
def majorityB2Circuit (n : Nat) (cs : List B2Circuit) : B2Circuit :=
  let (gs1, outs) := appendCircuitList n [] cs
  let k := cs.length / 2 + 1
  let (gs2, dp) := dpThresholdFold n gs1 (List.replicate k (.const false)) outs
  ⟨n, gs2, dp.getD (k - 1) (.const false)⟩

/-- `majorityB2Circuit` has `varCount = n`. -/
@[simp] theorem majorityB2Circuit_varCount (n : Nat) (cs : List B2Circuit) :
    (majorityB2Circuit n cs).varCount = n := rfl

/-- `majorityB2Circuit n cs` is well-formed, obeys the explicit polynomial size bound
`majorityCircuitSizeBound cs.length s`, and computes `majBits (cs.map (·.eval z))` on every word. -/
theorem majorityB2Circuit_spec (n s : Nat) (cs : List B2Circuit)
    (hcs : ∀ C ∈ cs, C.WellFormed ∧ C.varCount = n ∧ C.size ≤ s) :
    (majorityB2Circuit n cs).WellFormed ∧
    (majorityB2Circuit n cs).size ≤ majorityCircuitSizeBound cs.length s ∧
    ∀ z : Word, (majorityB2Circuit n cs).eval z = majBits (cs.map fun C => C.eval z) := by
  have hwf0 : GatesWF n [] := fun i hi => by cases hi
  have hcl := appendCircuitList_spec n s [] cs hwf0 hcs
  rcases hcl with ⟨⟨e1, he1_len, hr1_eq⟩, hwf1, hlen1, hv1, heval1⟩
  set r1 := appendCircuitList n [] cs
  set k := cs.length / 2 + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hrep_len : (List.replicate k (B2Out.const false)).length = k := List.length_replicate
  have hrep_v : ∀ o ∈ List.replicate k (B2Out.const false), o.valid (n + r1.1.length) = true := by
    intro o ho
    rw [List.mem_replicate] at ho
    rw [ho.2]; rfl
  have hdp := dpThresholdFold_spec n k r1.1 (List.replicate k (.const false)) r1.2
    hwf1 hrep_len hrep_v hv1
  rcases hdp with ⟨⟨e2, he2_len, hr2_eq⟩, hwf2, hlen2, hv2, heval2⟩
  set r2 := dpThresholdFold n r1.1 (List.replicate k (.const false)) r1.2
  have hkm1 : k - 1 < r2.2.length := by rw [hlen2]; omega
  have hgetD : r2.2.getD (k - 1) (.const false) = r2.2[k - 1]'hkm1 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkm1, Option.getD_some]
  refine ⟨?_, ?_, ?_⟩
  · apply B2Circuit.wellFormed_of_forall
    · dsimp only [majorityB2Circuit]
      rw [hgetD]
      exact hv2 _ (List.getElem_mem hkm1)
    · exact hwf2
  · dsimp only [majorityB2Circuit, B2Circuit.size, majorityCircuitSizeBound]
    rw [hr2_eq, List.length_append, hr1_eq, List.nil_append]
    rw [hlen1] at he2_len
    have hk_le : 2 * k ≤ cs.length + 2 := by dsimp only [k]; omega
    have hmul : 2 * cs.length * k ≤ cs.length * (cs.length + 2) := by
      calc 2 * cs.length * k = cs.length * (2 * k) := by rw [Nat.mul_comm 2, Nat.mul_assoc]
        _ ≤ cs.length * (cs.length + 2) := Nat.mul_le_mul_left _ hk_le
    omega
  · intro z
    dsimp only [majorityB2Circuit, B2Circuit.eval]
    rw [hgetD]
    let initDP := List.replicate k (B2Out.const false)
    have hinit : ∀ (j : Nat) (hj : j < k) (hj_dp : j < initDP.length),
        (initDP[j]'hj_dp).eval (evalB2Gates r1.1 (padInput n z)) = atLeastBits [] (j + 1) := by
      intro j hj hj_dp
      dsimp only [initDP]
      simp only [List.getElem_replicate, B2Out.eval, atLeastBits, countTrue, List.filter_nil,
        List.length_nil]
      have hnot : ¬ (j + 1 ≤ 0) := by omega
      simp only [hnot, decide_false]
    have hres := heval2 z [] hinit (k - 1) (by omega) hkm1
    have hkm1_add : k - 1 + 1 = k := by omega
    rw [hkm1_add, List.append_nil] at hres
    rw [hres, heval1 z]
    rw [majBits_eq_atLeast]
    have hlen_map : (cs.map fun C => C.eval z).length = cs.length := by
      simp only [List.length_map]
    change atLeastBits (cs.map fun C => C.eval z).reverse k =
      atLeastBits (cs.map fun C => C.eval z) ((cs.map fun C => C.eval z).length / 2 + 1)
    rw [hlen_map]
    dsimp only [atLeastBits, k]
    rw [countTrue_reverse]

end B2CircuitCombinators

/-! ## Section 2: Impagliazzo's (1995) Hardcore Measure Lemma -/

section SumHelpers

/-- Distributivity of `List.sum` over pointwise addition in `ℚ`. -/
theorem list_sumQ_add {α : Type} (L : List α) (f g : α → ℚ) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/-- Distributivity of `List.sum` over pointwise subtraction in `ℚ`. -/
theorem list_sumQ_sub {α : Type} (L : List α) (f g : α → ℚ) :
    (L.map fun x => f x - g x).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/-- Factoring a left scalar out of `List.sum` in `ℚ`. -/
theorem list_sumQ_mul_left {α : Type} (L : List α) (c : ℚ) (f : α → ℚ) :
    (L.map fun x => c * f x).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/-- Factoring a right scalar out of `List.sum` in `ℚ`. -/
theorem list_sumQ_mul_right {α : Type} (L : List α) (f : α → ℚ) (c : ℚ) :
    (L.map fun x => f x * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/-- Summing a constant `c : ℚ` over a list `L` yields `(L.length : ℚ) * c`. -/
theorem list_sumQ_const {α : Type} (L : List α) (c : ℚ) :
    (L.map fun _ => c).sum = (L.length : ℚ) * c := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring

/-- Monotonicity of `List.sum` in `ℚ`. -/
theorem list_sumQ_le {α : Type} (L : List α) (f g : α → ℚ)
    (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      linarith

/-- Nonnegativity of `List.sum` in `ℚ` when every summand is nonnegative. -/
theorem list_sumQ_nonneg {α : Type} (L : List α) (f : α → ℚ)
    (h : ∀ x ∈ L, 0 ≤ f x) :
    0 ≤ (L.map f).sum := by
  have h0 := list_sumQ_le L (fun _ => 0) f h
  simpa [list_sumQ_const] using h0

/-- Congruence of `List.sum` in `ℚ` for functions agreeing on `L`. -/
theorem list_sumQ_congr {α : Type} (L : List α) (f g : α → ℚ)
    (h : ∀ x ∈ L, f x = g x) :
    (L.map f).sum = (L.map g).sum := by
  rw [List.map_congr_left h]

/-- Summing the `{0, 1}` indicator of a Boolean predicate over `L` equals `(L.filter p).length`. -/
theorem list_sumQ_indicator {α : Type} (L : List α) (p : α → Bool) :
    (L.map fun x => if p x then (1 : ℚ) else 0).sum = ((L.filter p).length : ℚ) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases p x
      · simp [ih]
      · simp [ih]; ring

/-- Weighted `{+1, -1}` correlation sum equals twice the weighted agreement sum minus total weight. -/
theorem list_sumQ_weighted_corr {α : Type} (L : List α) (w : α → ℚ) (p : α → Bool) :
    (L.map fun x => w x * (if p x then (1 : ℚ) else -1)).sum =
      2 * (L.map fun x => if p x then w x else 0).sum - (L.map w).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      cases p x <;> simp <;> ring

/-- Partition of `(L.length : ℚ)` into counts where `p` is `true` and where `p` is `false`. -/
theorem list_filter_count_add_not {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter fun x => !p x).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p x <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons] <;> omega

/-- If `w x ≥ 0` on `L` and `w x ≥ 1` whenever `p x = true`, then `(L.filter p).length ≤ ∑ w`. -/
theorem list_filter_le_sumQ {α : Type} (L : List α) (p : α → Bool) (w : α → ℚ)
    (hw0 : ∀ x ∈ L, 0 ≤ w x) (hw1 : ∀ x ∈ L, p x = true → 1 ≤ w x) :
    ((L.filter p).length : ℚ) ≤ (L.map w).sum := by
  rw [← list_sumQ_indicator L p]
  refine list_sumQ_le L _ _ fun x hx => ?_
  cases hp : p x
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hw0 x hx
  · simp only [↓reduceIte]; exact hw1 x hx hp

/-- Fubini swap of double `List.sum` in `ℚ`. -/
theorem list_sumQ_comm {α β : Type} (L₁ : List α) (L₂ : List β) (f : α → β → ℚ) :
    (L₁.map fun a => (L₂.map fun b => f a b).sum).sum =
      (L₂.map fun b => (L₁.map fun a => f a b).sum).sum := by
  induction L₁ with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      rw [list_sumQ_const, mul_zero]
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [← list_sumQ_add]

/-- `List.sum` over `L.flatMap f` equals summing the inner sums over `L`. -/
theorem list_sumQ_flatMap {α β : Type} (L : List α) (f : α → List β) (g : β → ℚ) :
    ((L.flatMap f).map g).sum = (L.map fun a => ((f a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, ih]

end SumHelpers

section ImpagliazzoHardcoreMeasure

/-- `{+1, -1}` correlation indicator in `ℚ`: `+1` on agreement, `-1` on disagreement. -/
def b2Corr (a b : Bool) : ℚ :=
  if a = b then 1 else -1

/-- `{+1, -1}` correlation indicator in `ℤ`: `+1` on agreement, `-1` on disagreement. -/
def b2CorrZ (a b : Bool) : Int :=
  if a = b then 1 else -1

/-- A measure `μ : (Fin n → Bool) → ℚ` is `δ`-dense if `0 ≤ μ x ≤ 1` pointwise and
`∑_x μ x ≥ δ * 2^n`. -/
def IsDenseMeasure {n : Nat} (μ : (Fin n → Bool) → ℚ) (δ : ℚ) : Prop :=
  (∀ x : Fin n → Bool, 0 ≤ μ x ∧ μ x ≤ 1) ∧
  δ * ((2 ^ n : Nat) : ℚ) ≤ sumVecsQ n μ

/-- Total measure mass on which circuit `C` agrees with Boolean function `f`. -/
def agreeMeasure {n : Nat} (μ : (Fin n → Bool) → ℚ) (C : B2Circuit)
    (f : (Fin n → Bool) → Bool) : ℚ :=
  sumVecsQ n (fun x => if evalB2Vec C x = f x then μ x else 0)

/-- Measure `μ` is `(s, ε)`-hardcore for `f` against `B2Circuit`s if every well-formed `n`-input
circuit of size `≤ s` agrees with `f` on at most `(1/2 + ε) * ∑_x μ x` of the measure mass. -/
def IsHardcoreMeasure {n : Nat} (f : (Fin n → Bool) → Bool)
    (μ : (Fin n → Bool) → ℚ) (s : Nat) (ε : ℚ) : Prop :=
  ∀ C : B2Circuit, C.WellFormed → C.varCount = n → C.size ≤ s →
    agreeMeasure μ C f ≤ (1 / 2 + ε) * sumVecsQ n μ

/-- Mild circuit hardness of `f` against size-`s` `B2Circuit`s with error rate `δ`: no well-formed
`n`-input circuit of size `≤ s` agrees with `f` on at least `(1 - δ) * 2^n` inputs. -/
def IsMildlyHardB2 {n : Nat} (f : (Fin n → Bool) → Bool) (s : Nat) (δ : ℚ) : Prop :=
  ∀ C : B2Circuit, C.WellFormed → C.varCount = n → C.size ≤ s →
    (countVecs n (fun x => decide (evalB2Vec C x = f x)) : ℚ) <
      (1 - δ) * ((2 ^ n : Nat) : ℚ)

/-- Explicit round budget `T = ⌊2 / (ε^2 * δ)⌋ + 1 = O(1 / (ε^2 * δ))` for Impagliazzo's
constructive boosting proof. -/
def impagliazzoRounds (ε δ : ℚ) : Nat :=
  (2 * ε.den * ε.den * δ.den) / (ε.num.natAbs * ε.num.natAbs * δ.num.natAbs) + 1

private theorem rat_pos_num_natAbs {q : ℚ} (hq : 0 < q) :
    0 < q.num.natAbs ∧ ((q.den : ℚ) * q = (q.num.natAbs : ℚ)) := by
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  have hnat : (q.num.natAbs : Int) = q.num := Int.natAbs_of_nonneg (Int.le_of_lt hnum)
  have hpos : 0 < q.num.natAbs := by omega
  refine ⟨hpos, ?_⟩
  have hcast : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    rw [← Rat.intCast_natCast, hnat]
  have hd_ne : (q.den : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast q.den_pos)
  rw [hcast]
  calc
    (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by rw [Rat.num_div_den]
    _ = (q.num : ℚ) := mul_div_cancel₀ _ hd_ne

private theorem impagliazzo_denom_mul {ε δ : ℚ} (hε : 0 < ε) (hδ : 0 < δ) :
    ((ε.den : ℚ) * (ε.den : ℚ) * (δ.den : ℚ)) * (ε * ε * δ) =
      (ε.num.natAbs : ℚ) * (ε.num.natAbs : ℚ) * (δ.num.natAbs : ℚ) := by
  obtain ⟨_, hε_mul⟩ := rat_pos_num_natAbs hε
  obtain ⟨_, hδ_mul⟩ := rat_pos_num_natAbs hδ
  calc
    ((ε.den : ℚ) * (ε.den : ℚ) * (δ.den : ℚ)) * (ε * ε * δ)
      = ((ε.den : ℚ) * ε) * ((ε.den : ℚ) * ε) * ((δ.den : ℚ) * δ) := by ring
    _ = (ε.num.natAbs : ℚ) * (ε.num.natAbs : ℚ) * (δ.num.natAbs : ℚ) := by rw [hε_mul, hδ_mul]

/-- For `0 < ε` and `0 < δ`, `impagliazzoRounds ε δ` strictly exceeds `2 / (ε^2 * δ)`. -/
theorem impagliazzoRounds_spec {ε δ : ℚ} (hε : 0 < ε) (hδ : 0 < δ) :
    1 < (impagliazzoRounds ε δ : ℚ) * (ε * ε * δ / 2) := by
  obtain ⟨ha_pos, _⟩ := rat_pos_num_natAbs hε
  obtain ⟨hc_pos, _⟩ := rat_pos_num_natAbs hδ
  have hdenom_pos : 0 < ε.num.natAbs * ε.num.natAbs * δ.num.natAbs :=
    Nat.mul_pos (Nat.mul_pos ha_pos ha_pos) hc_pos
  have hlt_q :
      ((2 * ε.den * ε.den * δ.den : Nat) : ℚ) <
        (((ε.num.natAbs * ε.num.natAbs * δ.num.natAbs) * impagliazzoRounds ε δ : Nat) : ℚ) := by
    exact_mod_cast Nat.lt_mul_div_succ (2 * ε.den * ε.den * δ.den) hdenom_pos
  have hb_q : (0 : ℚ) < (ε.den : ℚ) := by exact_mod_cast ε.den_pos
  have hd_q : (0 : ℚ) < (δ.den : ℚ) := by exact_mod_cast δ.den_pos
  have hbd_pos : (0 : ℚ) < (ε.den : ℚ) * (ε.den : ℚ) * (δ.den : ℚ) := by positivity
  have hmul := impagliazzo_denom_mul hε hδ
  push_cast at hlt_q
  nlinarith

/-- Explicit upper bound `impagliazzoRounds ε δ ≤ 2 / (ε^2 * δ) + 1` showing `T = O(1 / (ε^2 * δ))`. -/
theorem impagliazzoRounds_le {ε δ : ℚ} (hε : 0 < ε) (hδ : 0 < δ) :
    (impagliazzoRounds ε δ : ℚ) ≤ 2 / (ε * ε * δ) + 1 := by
  set qdiv : Nat := (2 * ε.den * ε.den * δ.den) / (ε.num.natAbs * ε.num.natAbs * δ.num.natAbs)
  have hle_q :
      (((ε.num.natAbs * ε.num.natAbs * δ.num.natAbs) * qdiv : Nat) : ℚ) ≤
      ((2 * ε.den * ε.den * δ.den : Nat) : ℚ) := by
    exact_mod_cast Nat.mul_div_le (2 * ε.den * ε.den * δ.den)
      (ε.num.natAbs * ε.num.natAbs * δ.num.natAbs)
  have hb_q : (0 : ℚ) < (ε.den : ℚ) := by exact_mod_cast ε.den_pos
  have hd_q : (0 : ℚ) < (δ.den : ℚ) := by exact_mod_cast δ.den_pos
  have hbd_pos : (0 : ℚ) < (ε.den : ℚ) * (ε.den : ℚ) * (δ.den : ℚ) := by positivity
  have hmul := impagliazzo_denom_mul hε hδ
  push_cast at hle_q
  have hq_bound : (qdiv : ℚ) * (ε * ε * δ) ≤ 2 := by nlinarith
  have hdiv_le : (qdiv : ℚ) ≤ 2 / (ε * ε * δ) :=
    (le_div_iff₀ (mul_pos (mul_pos hε hε) hδ)).mpr hq_bound
  dsimp only [impagliazzoRounds]
  push_cast
  linarith

/-- Capped multiplicative weight `min(1, (1 - η)^u)` as a function of integer score `u`. -/
def cappedWeight (η : ℚ) (u : Int) : ℚ :=
  if u ≤ 0 then 1 else (1 - η) ^ u.toNat

/-- Discrete antiderivative potential `Ψ(u)` of `cappedWeight η u`: equals `η * u` for `u ≤ 0`
and `1 - (1 - η)^u` for `u > 0`. -/
def cappedPot (η : ℚ) (u : Int) : ℚ :=
  if u ≤ 0 then η * (u : ℚ) else 1 - (1 - η) ^ u.toNat

private theorem pow_nonneg_le_one {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (m : Nat) :
    0 ≤ r ^ m ∧ r ^ m ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ]
      exact ⟨mul_nonneg ih.1 hr0, by nlinarith⟩

/-- For `0 ≤ η ≤ 1`, `cappedWeight η u` always lies in `[0, 1]`. -/
theorem cappedWeight_bounds {η : ℚ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (u : Int) :
    0 ≤ cappedWeight η u ∧ cappedWeight η u ≤ 1 := by
  dsimp only [cappedWeight]
  split_ifs
  · exact ⟨by norm_num, le_refl 1⟩
  · exact pow_nonneg_le_one (by linarith) (by linarith) u.toNat

/-- The potential `cappedPot η` vanishes at score `0`. -/
@[simp] theorem cappedPot_zero (η : ℚ) : cappedPot η 0 = 0 := by
  simp [cappedPot]

/-- For `0 ≤ η ≤ 1`, `cappedPot η u ≤ 1` for every integer score `u`. -/
theorem cappedPot_le_one {η : ℚ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (u : Int) :
    cappedPot η u ≤ 1 := by
  dsimp only [cappedPot]
  split_ifs with hu
  · have huq : (u : ℚ) ≤ 0 := by exact_mod_cast hu
    nlinarith
  · have hp := (pow_nonneg_le_one (r := 1 - η) (by linarith) (by linarith) u.toNat).1
    linarith

/-- One-step potential increment lower bound for capped multiplicative weights:
for `0 < η < 1` and `a ∈ {+1, -1}`,
`cappedPot η (u + a) - cappedPot η u ≥ η * cappedWeight η u * a - (η^2 / (1 - η)) * cappedWeight η u`. -/
theorem cappedPot_step {η : ℚ} (hη0 : 0 < η) (hη1 : η < 1) (u : Int)
    {a : Int} (ha : a = 1 ∨ a = -1) :
    η * cappedWeight η u * (a : ℚ) - (η * η / (1 - η)) * cappedWeight η u ≤
      cappedPot η (u + a) - cappedPot η u := by
  have h1m_pos : 0 < 1 - η := by linarith
  have h1m_ne : 1 - η ≠ 0 := ne_of_gt h1m_pos
  have herr_nonneg : 0 ≤ η * η / (1 - η) := div_nonneg (mul_nonneg (le_of_lt hη0) (le_of_lt hη0))
    (le_of_lt h1m_pos)
  rcases ha with rfl | rfl
  · by_cases hu_neg : u ≤ -1
    · have hu0 : u ≤ 0 := by omega
      have hu1 : u + 1 ≤ 0 := by omega
      dsimp only [cappedPot, cappedWeight]
      simp only [hu0, hu1, ↓reduceIte, Int.cast_add, Int.cast_one]
      linarith
    · by_cases hu_zero : u = 0
      · subst hu_zero
        dsimp only [cappedPot, cappedWeight]
        simp only [le_refl, ↓reduceIte, Int.zero_add, Int.cast_zero, mul_zero, sub_zero,
          show ¬ ((1 : Int) ≤ 0) by decide, show (1 : Int).toNat = 1 by decide, pow_one,
          Int.cast_one]
        linarith
      · have hu_pos : ¬ (u ≤ 0) := by omega
        have hu1_pos : ¬ (u + 1 ≤ 0) := by omega
        have htoNat : (u + 1).toNat = u.toNat + 1 := by omega
        dsimp only [cappedPot, cappedWeight]
        simp only [hu_pos, hu1_pos, ↓reduceIte, htoNat, pow_succ, Int.cast_one]
        have hp : 0 ≤ (1 - η) ^ u.toNat :=
          (pow_nonneg_le_one (r := 1 - η) (by linarith) (by linarith) u.toNat).1
        have heq : (1 - (1 - η) ^ u.toNat * (1 - η)) - (1 - (1 - η) ^ u.toNat) =
            η * (1 - η) ^ u.toNat := by ring
        rw [heq]
        nlinarith
  · by_cases hu0 : u ≤ 0
    · have hum1 : u + -1 ≤ 0 := by omega
      dsimp only [cappedPot, cappedWeight]
      simp only [hu0, hum1, ↓reduceIte, Int.cast_add, Int.cast_neg, Int.cast_one]
      linarith
    · by_cases hu1 : u = 1
      · subst hu1
        dsimp only [cappedPot, cappedWeight]
        simp only [show ¬ ((1 : Int) ≤ 0) by decide, show (1 : Int) + -1 = 0 by decide,
          le_refl, ↓reduceIte, Int.cast_zero, mul_zero,
          show (1 : Int).toNat = 1 by decide, pow_one, Int.cast_neg, Int.cast_one]
        have hmul : (η * η / (1 - η)) * (1 - η) = η * η := div_mul_cancel₀ _ h1m_ne
        linarith
      · have hum1_pos : ¬ (u + -1 ≤ 0) := by omega
        have htoNat : u.toNat = (u + -1).toNat + 1 := by omega
        dsimp only [cappedPot, cappedWeight]
        simp only [hu0, hum1_pos, ↓reduceIte, htoNat, pow_succ, Int.cast_neg, Int.cast_one]
        set p := (1 - η) ^ (u + -1).toNat
        have hmul : (η * η / (1 - η)) * (p * (1 - η)) = η * η * p := by
          calc (η * η / (1 - η)) * (p * (1 - η))
              = p * ((η * η / (1 - η)) * (1 - η)) := by ring
            _ = p * (η * η) := by rw [div_mul_cancel₀ _ h1m_ne]
            _ = η * η * p := by ring
        linarith

/-- Cumulative integer score `∑_{C ∈ cs} b2CorrZ (C(x), f(x))` of a list of circuits at input `x`. -/
def circuitScore {n : Nat} (f : (Fin n → Bool) → Bool) (cs : List B2Circuit)
    (x : Fin n → Bool) : Int :=
  (cs.map fun C => b2CorrZ (evalB2Vec C x) (f x)).sum

/-- Exact integer identity relating `circuitScore f cs x` to `countTrue` of circuit evaluations. -/
theorem circuitScore_eq {n : Nat} (f : (Fin n → Bool) → Bool) (cs : List B2Circuit)
    (x : Fin n → Bool) :
    circuitScore f cs x =
      if f x then
        2 * (countTrue (cs.map fun C => evalB2Vec C x) : Int) - (cs.length : Int)
      else
        (cs.length : Int) - 2 * (countTrue (cs.map fun C => evalB2Vec C x) : Int) := by
  induction cs with
  | nil =>
      cases f x <;> rfl
  | cons C cs ih =>
      simp only [circuitScore, List.map_cons, List.sum_cons, countTrue, List.filter_cons,
        id_eq, List.length_cons]
      dsimp only [circuitScore, countTrue] at ih
      cases hfx : f x
      · rw [hfx] at ih
        simp only [Bool.false_eq_true, ↓reduceIte] at ih
        cases hcx : evalB2Vec C x
        · change (1 : Int) + _ = _
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          omega
        · change (-1 : Int) + _ = _
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
          omega
      · rw [hfx] at ih
        simp only [↓reduceIte] at ih
        cases hcx : evalB2Vec C x
        · change (-1 : Int) + _ = _
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          omega
        · change (1 : Int) + _ = _
          simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
          omega

/-- Whenever `circuitScore f cs x > 0`, the strict majority `majBits` of `cs` equals `f x`. -/
theorem majBits_eq_of_score_pos {n : Nat} {f : (Fin n → Bool) → Bool} {cs : List B2Circuit}
    {x : Fin n → Bool} (hpos : 0 < circuitScore f cs x) :
    majBits (cs.map fun C => evalB2Vec C x) = f x := by
  have hsc := circuitScore_eq f cs x
  dsimp only [majBits]
  rw [List.length_map]
  cases hfx : f x
  · rw [hfx] at hsc
    simp only [Bool.false_eq_true, ↓reduceIte] at hsc
    have hlt : ¬ (2 * countTrue (cs.map fun C => evalB2Vec C x) > cs.length) := by omega
    simp only [hlt, decide_false]
  · rw [hfx] at hsc
    simp only [↓reduceIte] at hsc
    have hgt : 2 * countTrue (cs.map fun C => evalB2Vec C x) > cs.length := by omega
    simp only [hgt, decide_true]

/-- Constructive boosting invariant for Impagliazzo's Hardcore Measure Lemma. -/
private theorem impagliazzo_boosting_loop {n s T : Nat} {f : (Fin n → Bool) → Bool}
    {δ ε : ℚ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hhard : IsMildlyHardB2 f (majorityCircuitSizeBound T s) δ) :
    ∀ t : Nat, t ≤ T →
      (∃ μ : (Fin n → Bool) → ℚ, IsDenseMeasure μ δ ∧ IsHardcoreMeasure f μ s ε) ∨
      (∃ cs : List B2Circuit, cs.length = t ∧
        (∀ C ∈ cs, C.WellFormed ∧ C.varCount = n ∧ C.size ≤ s) ∧
        (t : ℚ) * (ε * ε * δ / 2) * ((2 ^ n : Nat) : ℚ) ≤
          sumVecsQ n (fun x => cappedPot (ε / 2) (circuitScore f cs x))) := by
  set η : ℚ := ε / 2
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη_quarter : η ≤ 1 / 4 := by dsimp only [η]; linarith
  have hη1 : η < 1 := by linarith
  intro t
  induction t with
  | zero =>
      intro _
      right
      refine ⟨[], rfl, (fun C hC => by cases hC), ?_⟩
      simp only [Nat.cast_zero, zero_mul, sumVecsQ, circuitScore, List.map_nil, List.sum_nil,
        cappedPot_zero, list_sumQ_const, mul_zero, le_refl]
  | succ t ih =>
      intro htT
      rcases ih (by omega) with hfound | ⟨cs, hcs_len, hcs_wf, hpot⟩
      · exact Or.inl hfound
      · let μ : (Fin n → Bool) → ℚ := fun x => cappedWeight η (circuitScore f cs x)
        have hμ_bds : ∀ x, 0 ≤ μ x ∧ μ x ≤ 1 := fun x =>
          cappedWeight_bounds (le_of_lt hη0) (le_of_lt hη1) (circuitScore f cs x)
        by_cases hdense : δ * ((2 ^ n : Nat) : ℚ) ≤ sumVecsQ n μ
        · by_cases hhc : IsHardcoreMeasure f μ s ε
          · exact Or.inl ⟨μ, ⟨hμ_bds, hdense⟩, hhc⟩
          · -- Extract a weak-learning circuit `C` beating `1/2 + ε` on `μ`
            dsimp only [IsHardcoreMeasure] at hhc
            push Not at hhc
            rcases hhc with ⟨C, hC_wf, hC_vc, hC_sz, hC_adv⟩
            -- Convert agreement advantage to `{+1, -1}` correlation advantage
            have hcorr_adv :
                2 * ε * sumVecsQ n μ <
                  sumVecsQ n (fun x => μ x * (b2CorrZ (evalB2Vec C x) (f x) : ℚ)) := by
              have hrew := list_sumQ_weighted_corr (allVecs n) μ
                (fun x => decide (evalB2Vec C x = f x))
              have h1 :
                  sumVecsQ n (fun x => μ x * (b2CorrZ (evalB2Vec C x) (f x) : ℚ)) =
                  ((allVecs n).map fun x =>
                    μ x * (if decide (evalB2Vec C x = f x) then (1 : ℚ) else -1)).sum := by
                refine list_sumQ_congr _ _ _ fun x _ => ?_
                dsimp only [b2CorrZ]
                by_cases h : evalB2Vec C x = f x <;> simp [h]
              have h2 :
                  ((allVecs n).map fun x =>
                    if decide (evalB2Vec C x = f x) then μ x else 0).sum =
                  agreeMeasure μ C f := by
                refine list_sumQ_congr _ _ _ fun x _ => ?_
                by_cases h : evalB2Vec C x = f x <;> simp [h]
              rw [h1, hrew, h2]
              dsimp only [sumVecsQ] at hC_adv ⊢
              linarith
            -- Step the potential using `C :: cs`
            right
            refine ⟨C :: cs, by simp [hcs_len], ?_, ?_⟩
            · intro C' hC'
              rcases List.mem_cons.mp hC' with rfl | hmem
              · exact ⟨hC_wf, hC_vc, hC_sz⟩
              · exact hcs_wf C' hmem
            · have hstep_sum :
                  η * sumVecsQ n (fun x => μ x * (b2CorrZ (evalB2Vec C x) (f x) : ℚ)) -
                    (η * η / (1 - η)) * sumVecsQ n μ ≤
                  sumVecsQ n (fun x => cappedPot η (circuitScore f (C :: cs) x)) -
                    sumVecsQ n (fun x => cappedPot η (circuitScore f cs x)) := by
                dsimp only [sumVecsQ]
                rw [← list_sumQ_mul_left, ← list_sumQ_mul_left, ← list_sumQ_sub, ← list_sumQ_sub]
                refine list_sumQ_le _ _ _ fun x _ => ?_
                have hsc :
                    circuitScore f (C :: cs) x =
                      circuitScore f cs x + b2CorrZ (evalB2Vec C x) (f x) := by
                  simp only [circuitScore, List.map_cons, List.sum_cons, Int.add_comm]
                rw [hsc]
                have ha : b2CorrZ (evalB2Vec C x) (f x) = 1 ∨
                    b2CorrZ (evalB2Vec C x) (f x) = -1 := by
                  dsimp only [b2CorrZ]
                  split_ifs <;> simp
                have hpt := cappedPot_step hη0 hη1 (circuitScore f cs x) ha
                dsimp only [μ]
                linarith
              have hμ_nonneg : 0 ≤ sumVecsQ n μ :=
                list_sumQ_nonneg _ _ fun x _ => (hμ_bds x).1
              have hcoeff : ε * ε / 2 ≤ 2 * ε * η - η * η / (1 - η) := by
                have h1m_ge : (1 : ℚ) / 2 ≤ 1 - η := by linarith
                have h1m_pos : 0 < 1 - η := by linarith
                have hdiv_le : η * η / (1 - η) ≤ 2 * (η * η) := by
                  rw [div_le_iff₀ h1m_pos]
                  nlinarith
                dsimp only [η] at hdiv_le ⊢
                nlinarith
              have hgain :
                  ε * ε * δ / 2 * ((2 ^ n : Nat) : ℚ) ≤
                    η * sumVecsQ n (fun x => μ x * (b2CorrZ (evalB2Vec C x) (f x) : ℚ)) -
                      (η * η / (1 - η)) * sumVecsQ n μ := by
                have h1 :
                    (2 * ε * η - η * η / (1 - η)) * sumVecsQ n μ ≤
                      η * sumVecsQ n (fun x => μ x * (b2CorrZ (evalB2Vec C x) (f x) : ℚ)) -
                        (η * η / (1 - η)) * sumVecsQ n μ := by
                  nlinarith
                have h2 :
                    (ε * ε / 2) * sumVecsQ n μ ≤ (2 * ε * η - η * η / (1 - η)) * sumVecsQ n μ :=
                  mul_le_mul_of_nonneg_right hcoeff hμ_nonneg
                have h3 :
                    ε * ε * δ / 2 * ((2 ^ n : Nat) : ℚ) ≤ (ε * ε / 2) * sumVecsQ n μ := by
                  have hε2_nn : 0 ≤ ε * ε / 2 := by nlinarith
                  have hmul := mul_le_mul_of_nonneg_left hdense hε2_nn
                  linarith
                linarith
              rw [Nat.cast_add, Nat.cast_one]
              linarith
        · -- `μ` has mass `< δ * 2^n`, so `majorityB2Circuit n cs` contradicts `hhard`!
          exfalso
          have hlt_mass : sumVecsQ n μ < δ * ((2 ^ n : Nat) : ℚ) := lt_of_not_ge hdense
          let M := majorityB2Circuit n cs
          have hM_spec := majorityB2Circuit_spec n s cs hcs_wf
          have hM_wf : M.WellFormed := hM_spec.1
          have hM_vc : M.varCount = n := majorityB2Circuit_varCount n cs
          have hM_sz : M.size ≤ majorityCircuitSizeBound T s := by
            refine Nat.le_trans hM_spec.2.1 ?_
            rw [hcs_len]
            exact majorityCircuitSizeBound_mono_left (by omega)
          have hhardM := hhard M hM_wf hM_vc hM_sz
          -- Count disagreements of `M` with `f`
          let errPred : (Fin n → Bool) → Bool := fun x => !decide (evalB2Vec M x = f x)
          have herr_le : (countVecs n errPred : ℚ) ≤ sumVecsQ n μ := by
            dsimp only [countVecs, sumVecsQ]
            refine list_filter_le_sumQ (allVecs n) errPred μ
              (fun x _ => (hμ_bds x).1) fun x _ hx => ?_
            have hne : evalB2Vec M x ≠ f x := by
              dsimp only [errPred] at hx
              intro heq
              simp [heq] at hx
            have hMeval : evalB2Vec M x = majBits (cs.map fun C => evalB2Vec C x) := by
              dsimp only [evalB2Vec, M]
              exact hM_spec.2.2 (vecToWord x)
            have hsc_le : circuitScore f cs x ≤ 0 := by
              by_contra hgt
              have hpos : 0 < circuitScore f cs x := by omega
              exact hne (hMeval.trans (majBits_eq_of_score_pos hpos))
            dsimp only [μ, cappedWeight]
            simp only [hsc_le, ↓reduceIte, le_refl]
          have hpart := list_filter_count_add_not (allVecs n)
            (fun x => decide (evalB2Vec M x = f x))
          rw [allVecs_length] at hpart
          have hpart_q :
              (countVecs n (fun x => decide (evalB2Vec M x = f x)) : ℚ) +
                (countVecs n errPred : ℚ) = ((2 ^ n : Nat) : ℚ) := by
            dsimp only [countVecs, errPred]
            exact_mod_cast hpart
          linarith

/-- **Impagliazzo's (1995) Constructive Hardcore Measure Lemma (`impagliazzo_hardcore_measure_exists`):**
If no well-formed `n`-input `B2Circuit` of size `≤ majorityCircuitSizeBound (impagliazzoRounds ε δ) s`
computes `f` on at least `(1 - δ) * 2^n` inputs, where `0 < δ ≤ 1` and `0 < ε`, then there exists a
`δ`-dense measure `μ : (Fin n → Bool) → ℚ` that is `(s, ε)`-hardcore for `f` against all
well-formed `n`-input `B2Circuit`s of size `≤ s`.

Proved constructively via capped multiplicative weights over `ℚ` in
`T = impagliazzoRounds ε δ = O(1 / (ε^2 * δ))` rounds using the explicit unary DP majority circuit
`majorityB2Circuit`, without Hahn–Banach, minimax axioms, or real analysis. -/
theorem impagliazzo_hardcore_measure_exists {n s : Nat} {f : (Fin n → Bool) → Bool}
    {δ ε : ℚ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hhard : IsMildlyHardB2 f (majorityCircuitSizeBound (impagliazzoRounds ε δ) s) δ) :
    ∃ μ : (Fin n → Bool) → ℚ, IsDenseMeasure μ δ ∧ IsHardcoreMeasure f μ s ε := by
  by_cases hε_half : ε ≤ 1 / 2
  · set T := impagliazzoRounds ε δ
    rcases impagliazzo_boosting_loop hε0 hε_half hhard T (Nat.le_refl T) with
      hfound | ⟨cs, _, _, hpot⟩
    · exact hfound
    · exfalso
      have hη0 : 0 < ε / 2 := by linarith
      have hη1 : ε / 2 ≤ 1 := by linarith
      have hpot_ub :
          sumVecsQ n (fun x => cappedPot (ε / 2) (circuitScore f cs x)) ≤ ((2 ^ n : Nat) : ℚ) := by
        dsimp only [sumVecsQ]
        have hle := list_sumQ_le (allVecs n)
          (fun x => cappedPot (ε / 2) (circuitScore f cs x)) (fun _ => 1)
          (fun x _ => cappedPot_le_one (le_of_lt hη0) hη1 _)
        rw [list_sumQ_const, allVecs_length, mul_one] at hle
        exact hle
      have hT_spec := impagliazzoRounds_spec hε0 hδ0
      have h2n_pos : (0 : ℚ) < ((2 ^ n : Nat) : ℚ) := by
        exact_mod_cast Nat.pow_pos (show 0 < 2 by decide) (n := n)
      have hstrict :
          ((2 ^ n : Nat) : ℚ) < (T : ℚ) * (ε * ε * δ / 2) * ((2 ^ n : Nat) : ℚ) := by
        nlinarith
      linarith
  · -- When `ε > 1/2`, the uniform measure `μ ≡ 1` is trivially `δ`-dense and `(s, ε)`-hardcore.
    refine ⟨fun _ => 1, ?_, ?_⟩
    · refine ⟨fun _ => ⟨by norm_num, le_refl 1⟩, ?_⟩
      dsimp only [sumVecsQ]
      rw [list_sumQ_const, allVecs_length, mul_one]
      have h2n_nn : (0 : ℚ) ≤ ((2 ^ n : Nat) : ℚ) := by exact_mod_cast Nat.zero_le (2 ^ n)
      nlinarith
    · intro C _ _ _
      dsimp only [agreeMeasure, sumVecsQ]
      have hle :
          ((allVecs n).map fun x => if evalB2Vec C x = f x then (1 : ℚ) else 0).sum ≤
            ((allVecs n).map fun _ => (1 : ℚ)).sum := by
        refine list_sumQ_le _ _ _ fun x _ => ?_
        split_ifs <;> norm_num
      rw [list_sumQ_const, allVecs_length, mul_one] at hle ⊢
      have h2n_nn : (0 : ℚ) ≤ ((2 ^ n : Nat) : ℚ) := by exact_mod_cast Nat.zero_le (2 ^ n)
      nlinarith

end ImpagliazzoHardcoreMeasure

/-! ## Section 3: Impagliazzo's Hardcore Set Corollary via Pure-Rational Chernoff Rounding -/

section ImpagliazzoHardcoreSet

/-- All Boolean inclusion assignments (`true` = included, `false` = excluded) over a list `L`. -/
def allAssignments {α : Type} : List α → List (List (α × Bool))
  | [] => [[]]
  | x :: xs =>
      let subs := allAssignments xs
      subs.map ((x, true) :: ·) ++ subs.map ((x, false) :: ·)

/-- Product weight of an inclusion assignment using `h₁ x` on included items and `h₀ x` on
excluded items. -/
def prodAssign {α : Type} (h₁ h₀ : α → ℚ) : List (α × Bool) → ℚ
  | [] => 1
  | (x, b) :: rest => (if b then h₁ x else h₀ x) * prodAssign h₁ h₀ rest

/-- Product-distribution probability of assignment `s` when each item `x` is included independently
with probability `μ x`. -/
def probAssign {α : Type} (μ : α → ℚ) (s : List (α × Bool)) : ℚ :=
  prodAssign μ (fun x => 1 - μ x) s

/-- Exact factorization of the sum of product weights over `allAssignments L`. -/
theorem sum_prodAssign {α : Type} (L : List α) (h₁ h₀ : α → ℚ) :
    ((allAssignments L).map (prodAssign h₁ h₀)).sum =
      (L.map fun x => h₁ x + h₀ x).prod := by
  induction L with
  | nil => simp [allAssignments, prodAssign]
  | cons x xs ih =>
      simp only [allAssignments, List.map_append, List.sum_append, List.map_map,
        List.map_cons, List.prod_cons]
      have h1 :
          ((allAssignments xs).map (prodAssign h₁ h₀ ∘ ((x, true) :: ·))).sum =
            h₁ x * ((allAssignments xs).map (prodAssign h₁ h₀)).sum := by
        rw [← list_sumQ_mul_left]
        refine list_sumQ_congr _ _ _ fun s _ => by simp [prodAssign]
      have h0 :
          ((allAssignments xs).map (prodAssign h₁ h₀ ∘ ((x, false) :: ·))).sum =
            h₀ x * ((allAssignments xs).map (prodAssign h₁ h₀)).sum := by
        rw [← list_sumQ_mul_left]
        refine list_sumQ_congr _ _ _ fun s _ => by simp [prodAssign]
      rw [h1, h0, ih]
      ring

private theorem prodAssign_mul {α : Type} (h₁ h₀ g₁ g₀ : α → ℚ) (s : List (α × Bool)) :
    prodAssign h₁ h₀ s * prodAssign g₁ g₀ s =
      prodAssign (fun x => h₁ x * g₁ x) (fun x => h₀ x * g₀ x) s := by
  induction s with
  | nil => simp [prodAssign]
  | cons p rest ih =>
      rcases p with ⟨x, b⟩
      cases b <;> simp only [prodAssign, Bool.false_eq_true, ↓reduceIte] <;>
        (rw [← ih]; ring)

private theorem prodAssign_nonneg {α : Type} {h₁ h₀ : α → ℚ}
    (h1 : ∀ x, 0 ≤ h₁ x) (h0 : ∀ x, 0 ≤ h₀ x) (s : List (α × Bool)) :
    0 ≤ prodAssign h₁ h₀ s := by
  induction s with
  | nil => simp [prodAssign]
  | cons p rest ih =>
      rcases p with ⟨x, b⟩
      dsimp only [prodAssign]
      cases b
      · exact mul_nonneg (h0 x) ih
      · exact mul_nonneg (h1 x) ih

/-- Product-distribution probabilities sum to `1` over `allAssignments L`. -/
theorem sum_probAssign {α : Type} (L : List α) (μ : α → ℚ) :
    ((allAssignments L).map (probAssign μ)).sum = 1 := by
  change ((allAssignments L).map (prodAssign μ (fun x => 1 - μ x))).sum = 1
  rw [sum_prodAssign]
  have h1 : (L.map fun x => μ x + (1 - μ x)) = L.map (fun _ => (1 : ℚ)) := by
    refine List.map_congr_left fun x _ => by ring
  rw [h1]
  clear h1
  induction L with
  | nil => rfl
  | cons _ xs ih => simp only [List.map_cons, List.prod_cons, one_mul, ih]

/-- Expectation of any product functional `prodAssign g₁ g₀` under `probAssign μ`. -/
theorem expect_prodAssign {α : Type} (L : List α) (μ g₁ g₀ : α → ℚ) :
    ((allAssignments L).map fun s => probAssign μ s * prodAssign g₁ g₀ s).sum =
      (L.map fun x => μ x * g₁ x + (1 - μ x) * g₀ x).prod := by
  have heq :
      ((allAssignments L).map fun s => probAssign μ s * prodAssign g₁ g₀ s).sum =
        ((allAssignments L).map
          (prodAssign (fun x => μ x * g₁ x) (fun x => (1 - μ x) * g₀ x))).sum := by
    refine list_sumQ_congr _ _ _ fun s _ => prodAssign_mul _ _ _ _ s
  rw [heq, sum_prodAssign]

/-- Evaluating a two-valued product weight on included items yields `α_val ^ good * β_val ^ bad`. -/
private theorem prodAssign_twoVal {α : Type} (p : α → Bool) (aVal bVal : ℚ)
    (s : List (α × Bool)) :
    prodAssign (fun x => if p x then aVal else bVal) (fun _ => 1) s =
      aVal ^ (s.filter fun q => q.2 && p q.1).length *
      bVal ^ (s.filter fun q => q.2 && !p q.1).length := by
  induction s with
  | nil => simp [prodAssign]
  | cons q rest ih =>
      rcases q with ⟨x, b⟩
      cases b
      · simp only [prodAssign, Bool.false_eq_true, ↓reduceIte, one_mul, List.filter_cons,
          Bool.false_and]
        exact ih
      · cases hp : p x
        · simp only [prodAssign, ↓reduceIte, hp, Bool.false_eq_true, List.filter_cons,
            Bool.true_and, Bool.not_false, List.length_cons, pow_succ]
          rw [ih]; ring
        · simp only [prodAssign, ↓reduceIte, hp, List.filter_cons, Bool.true_and, Bool.not_true,
            Bool.false_eq_true, List.length_cons, pow_succ]
          rw [ih]; ring

/-- Indicator predicate of the subset encoded by an assignment `s`. -/
def assignToSet {n : Nat} (s : List ((Fin n → Bool) × Bool)) : (Fin n → Bool) → Bool :=
  fun x => decide ((x, true) ∈ s)

private theorem mem_allAssignments_fst {α : Type} {L : List α} {s : List (α × Bool)}
    (hs : s ∈ allAssignments L) : s.map Prod.fst = L := by
  induction L generalizing s with
  | nil =>
      simp only [allAssignments, List.mem_singleton] at hs
      subst hs; rfl
  | cons x xs ih =>
      simp only [allAssignments, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;>
        simp only [List.map_cons, ih ht]

private theorem filter_assignToSet_length {α : Type} [DecidableEq α] {L : List α}
    (hnodup : L.Nodup) {s : List (α × Bool)} (hs : s ∈ allAssignments L) (p : α → Bool) :
    (L.filter fun x => decide ((x, true) ∈ s) && p x).length =
      (s.filter fun q => q.2 && p q.1).length := by
  induction L generalizing s with
  | nil =>
      simp only [allAssignments, List.mem_singleton] at hs
      subst hs; rfl
  | cons x xs ih =>
      rcases List.nodup_cons.mp hnodup with ⟨hx_not, hxs_nd⟩
      simp only [allAssignments, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · have hnot_t : ∀ b : Bool, (x, b) ∉ t := by
          intro b hmem
          have hfst : x ∈ t.map Prod.fst := List.mem_map.mpr ⟨(x, b), hmem, rfl⟩
          rw [mem_allAssignments_fst ht] at hfst
          exact hx_not hfst
        have hxs_eq :
            xs.filter (fun y => decide ((y, true) ∈ (x, true) :: t) && p y) =
            xs.filter (fun y => decide ((y, true) ∈ t) && p y) := by
          refine List.filter_congr fun y hy => ?_
          have hne : y ≠ x := fun h => hx_not (h ▸ hy)
          simp [hne]
        rw [List.filter_cons, List.filter_cons, hxs_eq]
        simp only [List.mem_cons, true_or, decide_true, Bool.true_and]
        cases p x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih hxs_nd ht
        · simp only [↓reduceIte, List.length_cons]
          rw [ih hxs_nd ht]
      · have hnot_t : (x, true) ∉ t := by
          intro hmem
          have hfst : x ∈ t.map Prod.fst := List.mem_map.mpr ⟨(x, true), hmem, rfl⟩
          rw [mem_allAssignments_fst ht] at hfst
          exact hx_not hfst
        have hxs_eq :
            xs.filter (fun y => decide ((y, true) ∈ (x, false) :: t) && p y) =
            xs.filter (fun y => decide ((y, true) ∈ t) && p y) := by
          refine List.filter_congr fun y hy => ?_
          simp
        rw [List.filter_cons, List.filter_cons, hxs_eq]
        simp only [List.mem_cons, Prod.mk.injEq, Bool.true_eq_false, and_false,
          false_or, hnot_t, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ih hxs_nd ht

private theorem list_prodQ_nonneg (L : List ℚ) (h : ∀ v ∈ L, 0 ≤ v) : 0 ≤ L.prod := by
  induction L with
  | nil => simp
  | cons v vs ih =>
      simp only [List.prod_cons]
      exact mul_nonneg (h v List.mem_cons_self) (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- **Dyadic AM-GM on `{0,1}^n` (`prod_allVecs_le_avg_pow`):**
For any nonnegative `a : (Fin n → Bool) → ℚ`, the product over `allVecs n` is at most the
`(2 ^ n)`-th power of the arithmetic mean. Proved by `n`-step induction using `4uv ≤ (u + v)^2`. -/
theorem prod_allVecs_le_avg_pow (n : Nat) (a : (Fin n → Bool) → ℚ)
    (ha : ∀ x, 0 ≤ a x) :
    ((allVecs n).map a).prod ≤ (sumVecsQ n a / ((2 ^ n : Nat) : ℚ)) ^ (2 ^ n) := by
  induction n with
  | zero =>
      simp [allVecs, sumVecsQ]
  | succ n ih =>
      set a0 : (Fin n → Bool) → ℚ := fun x => a (vecCons false x)
      set a1 : (Fin n → Bool) → ℚ := fun x => a (vecCons true x)
      have ha0 : ∀ x, 0 ≤ a0 x := fun x => ha _
      have ha1 : ∀ x, 0 ≤ a1 x := fun x => ha _
      have ih0 := ih a0 ha0
      have ih1 := ih a1 ha1
      have hprod_split :
          ((allVecs (n + 1)).map a).prod =
            ((allVecs n).map a0).prod * ((allVecs n).map a1).prod := by
        simp only [allVecs, List.map_append, List.prod_append, List.map_map]
        rfl
      have hsum_split : sumVecsQ (n + 1) a = sumVecsQ n a0 + sumVecsQ n a1 := by
        simp only [sumVecsQ, allVecs, List.map_append, List.sum_append, List.map_map]
        rfl
      have h2n_pos : (0 : ℚ) < ((2 ^ n : Nat) : ℚ) := by
        exact_mod_cast Nat.pow_pos (show 0 < 2 by decide) (n := n)
      have h2n1_eq : ((2 ^ (n + 1) : Nat) : ℚ) = 2 * ((2 ^ n : Nat) : ℚ) := by
        rw [Nat.pow_succ]; push_cast; ring
      set A0 : ℚ := sumVecsQ n a0 / ((2 ^ n : Nat) : ℚ)
      set A1 : ℚ := sumVecsQ n a1 / ((2 ^ n : Nat) : ℚ)
      have hA_avg : sumVecsQ (n + 1) a / ((2 ^ (n + 1) : Nat) : ℚ) = (A0 + A1) / 2 := by
        rw [hsum_split, h2n1_eq]
        dsimp only [A0, A1]
        have h2n_ne : ((2 ^ n : Nat) : ℚ) ≠ 0 := ne_of_gt h2n_pos
        field_simp
      have hP0_nn : 0 ≤ ((allVecs n).map a0).prod := by
        refine list_prodQ_nonneg _ ?_
        intro v hv
        rcases List.mem_map.mp hv with ⟨x, _, rfl⟩
        exact ha0 x
      have hP1_nn : 0 ≤ ((allVecs n).map a1).prod := by
        refine list_prodQ_nonneg _ ?_
        intro v hv
        rcases List.mem_map.mp hv with ⟨x, _, rfl⟩
        exact ha1 x
      have hA0_nn : 0 ≤ A0 := div_nonneg (list_sumQ_nonneg _ _ fun x _ => ha0 x) (le_of_lt h2n_pos)
      have hA1_nn : 0 ≤ A1 := div_nonneg (list_sumQ_nonneg _ _ fun x _ => ha1 x) (le_of_lt h2n_pos)
      have hAM2 : A0 * A1 ≤ ((A0 + A1) / 2) ^ 2 := by
        nlinarith [sq_nonneg (A0 - A1)]
      rw [hprod_split, hA_avg, Nat.pow_succ, pow_mul]
      calc
        ((allVecs n).map a0).prod * ((allVecs n).map a1).prod
          ≤ A0 ^ (2 ^ n) * A1 ^ (2 ^ n) :=
            mul_le_mul ih0 ih1 hP1_nn (pow_nonneg hA0_nn _)
        _ = (A0 * A1) ^ (2 ^ n) := (mul_pow A0 A1 (2 ^ n)).symm
        _ ≤ (((A0 + A1) / 2) ^ 2) ^ (2 ^ n) :=
            pow_le_pow_left₀ (mul_nonneg hA0_nn hA1_nn) hAM2 (2 ^ n)
        _ = ((A0 + A1) / 2) ^ (2 ^ n * 2) := by rw [← pow_mul, Nat.mul_comm]
        _ = (((A0 + A1) / 2) ^ (2 ^ n)) ^ 2 := by rw [pow_mul]

/-- Bernoulli's inequality over `ℚ`: for `-1 ≤ x`, `1 + m * x ≤ (1 + x) ^ m`. -/
theorem bernoulli_ge_rat {x : ℚ} (hx : -1 ≤ x) (m : Nat) :
    1 + (m : ℚ) * x ≤ (1 + x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have h1x : 0 ≤ 1 + x := by linarith
      have hmul : (1 + (m : ℚ) * x) * (1 + x) ≤ (1 + x) ^ m * (1 + x) :=
        mul_le_mul_of_nonneg_right ih h1x
      have hsq : 0 ≤ (m : ℚ) * (x * x) := mul_nonneg (Nat.cast_nonneg m) (mul_self_nonneg x)
      nlinarith

private theorem bernoulli_quad_rat {x : ℚ} (hx : 0 ≤ x) (m : Nat) :
    1 + (m : ℚ) * x + ((m : ℚ) * ((m : ℚ) - 1) / 2) * (x * x) ≤ (1 + x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have h1x : 0 ≤ 1 + x := by linarith
      have hmul := mul_le_mul_of_nonneg_right ih h1x
      have hcube : 0 ≤ ((m : ℚ) * ((m : ℚ) - 1) / 2) * (x * x) * x := by
        cases m with
        | zero => simp
        | succ m' =>
            have hm' : (0 : ℚ) ≤ (m' : ℚ) := Nat.cast_nonneg m'
            have hm1 : (0 : ℚ) ≤ ((m' + 1 : Nat) : ℚ) := Nat.cast_nonneg _
            have hsub : ((m' + 1 : Nat) : ℚ) - 1 = (m' : ℚ) := by push_cast; ring
            rw [hsub]
            have h1 : 0 ≤ ((m' + 1 : Nat) : ℚ) * (m' : ℚ) / 2 := by nlinarith
            have h2 : 0 ≤ x * x := mul_self_nonneg x
            exact mul_nonneg (mul_nonneg h1 h2) hx
      nlinarith

private theorem one_sub_inv_pow_le_four_ninths {N : Nat} (hN : 1 ≤ N) :
    (1 - 1 / (N : ℚ)) ^ N ≤ 4 / 9 := by
  have hN_cases : N = 1 ∨ N = 2 ∨ N = 3 ∨ 4 ≤ N := by omega
  rcases hN_cases with rfl | rfl | rfl | hN4
  · norm_num
  · norm_num
  · norm_num
  · have hNq : (4 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN4
    have hNpos : (0 : ℚ) < (N : ℚ) := by linarith
    have hNne : (N : ℚ) ≠ 0 := ne_of_gt hNpos
    have hinv_nn : 0 ≤ 1 / (N : ℚ) := by positivity
    have hquad := bernoulli_quad_rat hinv_nn N
    have hlb : (9 : ℚ) / 4 ≤ (1 + 1 / (N : ℚ)) ^ N := by
      have h1 : (N : ℚ) * (1 / (N : ℚ)) = 1 := mul_one_div_cancel hNne
      have h2 :
          ((N : ℚ) * ((N : ℚ) - 1) / 2) * (1 / (N : ℚ) * (1 / (N : ℚ))) =
            ((N : ℚ) - 1) / (2 * (N : ℚ)) := by
        field_simp
      rw [h1, h2] at hquad
      have hfrac : (3 : ℚ) / 8 ≤ ((N : ℚ) - 1) / (2 * (N : ℚ)) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      linarith
    have hprod_le : (1 - 1 / (N : ℚ)) ^ N * (1 + 1 / (N : ℚ)) ^ N ≤ 1 := by
      rw [← mul_pow]
      have hbase : (1 - 1 / (N : ℚ)) * (1 + 1 / (N : ℚ)) = 1 - 1 / ((N : ℚ) * (N : ℚ)) := by
        field_simp
        ring
      rw [hbase]
      have hsq_pos : (0 : ℚ) < (N : ℚ) * (N : ℚ) := mul_pos hNpos hNpos
      have h0 : 0 ≤ 1 - 1 / ((N : ℚ) * (N : ℚ)) := by
        have h1 : 1 / ((N : ℚ) * (N : ℚ)) ≤ 1 := by
          rw [div_le_one hsq_pos]; nlinarith
        linarith
      have h1 : 1 - 1 / ((N : ℚ) * (N : ℚ)) ≤ 1 := by
        have : 0 ≤ 1 / ((N : ℚ) * (N : ℚ)) := div_nonneg (by norm_num) (le_of_lt hsq_pos)
        linarith
      exact (pow_nonneg_le_one h0 h1 N).2
    have hpow_nn : 0 ≤ (1 - 1 / (N : ℚ)) ^ N := by
      refine pow_nonneg ?_ N
      have : 1 / (N : ℚ) ≤ 1 := by rw [div_le_one hNpos]; linarith
      linarith
    nlinarith

/-- Pure-rational exponential decay `(1 - k / N)^N ≤ (4 / 9)^k` for `1 ≤ N` and `k ≤ N`. -/
theorem one_sub_div_pow_le {N k : Nat} (hN : 1 ≤ N) (hk : k ≤ N) :
    (1 - (k : ℚ) / (N : ℚ)) ^ N ≤ (4 / 9) ^ k := by
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hbase_nn : 0 ≤ 1 - (k : ℚ) / (N : ℚ) := by
    have hle : (k : ℚ) ≤ (N : ℚ) := by exact_mod_cast hk
    have : (k : ℚ) / (N : ℚ) ≤ 1 := (div_le_one hNpos).mpr hle
    linarith
  have hbern : 1 - (k : ℚ) / (N : ℚ) ≤ (1 - 1 / (N : ℚ)) ^ k := by
    have hx : -1 ≤ -(1 / (N : ℚ)) := by
      have : 1 / (N : ℚ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hN)
      linarith
    have hb := bernoulli_ge_rat hx k
    have h1 : 1 + -(1 / (N : ℚ)) = 1 - 1 / (N : ℚ) := by ring
    have h2 : 1 + (k : ℚ) * -(1 / (N : ℚ)) = 1 - (k : ℚ) / (N : ℚ) := by ring
    rw [h1, h2] at hb
    exact hb
  have hpow1 : (1 - (k : ℚ) / (N : ℚ)) ^ N ≤ ((1 - 1 / (N : ℚ)) ^ k) ^ N :=
    pow_le_pow_left₀ hbase_nn hbern N
  have hcomm : ((1 - 1 / (N : ℚ)) ^ k) ^ N = ((1 - 1 / (N : ℚ)) ^ N) ^ k := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hinner_nn : 0 ≤ (1 - 1 / (N : ℚ)) ^ N := by
    refine pow_nonneg ?_ N
    have : 1 / (N : ℚ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hN)
    linarith
  calc
    (1 - (k : ℚ) / (N : ℚ)) ^ N ≤ ((1 - 1 / (N : ℚ)) ^ N) ^ k := hcomm ▸ hpow1
    _ ≤ (4 / 9) ^ k := pow_le_pow_left₀ hinner_nn (one_sub_inv_pow_le_four_ninths hN) k

private theorem chernoff_alpha_beta_ge_one {K : Nat} (hK : 9 ≤ K) :
    let γ : ℚ := 1 / (2 * (K : ℚ))
    let lam : ℚ := ((K : ℚ) - 2) / (2 * (K : ℚ) * (K : ℚ))
    1 ≤ (1 + lam) ^ (K + 2) * (1 - γ) ^ (K - 2) := by
  intro γ lam
  have hKq : (9 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK
  have hKpos : (0 : ℚ) < (K : ℚ) := by linarith
  have hKne : (K : ℚ) ≠ 0 := ne_of_gt hKpos
  have hlam_nn : 0 ≤ lam := by
    dsimp only [lam]
    exact div_nonneg (by linarith) (by positivity)
  have hprod_ge : 1 - 5 / (4 * (K : ℚ) * (K : ℚ)) ≤ (1 + lam) * (1 - γ) := by
    dsimp only [lam, γ]
    have hdiff :
        (1 + ((K : ℚ) - 2) / (2 * (K : ℚ) * (K : ℚ))) * (1 - 1 / (2 * (K : ℚ))) -
          (1 - 5 / (4 * (K : ℚ) * (K : ℚ))) =
        2 / (4 * (K : ℚ) * (K : ℚ) * (K : ℚ)) := by
      field_simp
      ring
    have hpos : 0 ≤ 2 / (4 * (K : ℚ) * (K : ℚ) * (K : ℚ)) := by positivity
    linarith
  have hbase_nn : 0 ≤ 1 - 5 / (4 * (K : ℚ) * (K : ℚ)) := by
    have : 5 / (4 * (K : ℚ) * (K : ℚ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hbern1 : 1 - 5 / (4 * (K : ℚ)) ≤ ((1 + lam) * (1 - γ)) ^ (K - 2) := by
    have h1 : (1 - 5 / (4 * (K : ℚ) * (K : ℚ))) ^ (K - 2) ≤ ((1 + lam) * (1 - γ)) ^ (K - 2) :=
      pow_le_pow_left₀ hbase_nn hprod_ge (K - 2)
    have h2 :
        1 + ((K - 2 : Nat) : ℚ) * (-(5 / (4 * (K : ℚ) * (K : ℚ)))) ≤
          (1 + (-(5 / (4 * (K : ℚ) * (K : ℚ))))) ^ (K - 2) :=
      bernoulli_ge_rat (by linarith) (K - 2)
    have hsub_cast : ((K - 2 : Nat) : ℚ) = (K : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have h3 :
        1 - 5 / (4 * (K : ℚ)) ≤ 1 + ((K - 2 : Nat) : ℚ) * (-(5 / (4 * (K : ℚ) * (K : ℚ)))) := by
      rw [hsub_cast]
      have hdiff :
          (1 + ((K : ℚ) - 2) * -(5 / (4 * (K : ℚ) * (K : ℚ)))) - (1 - 5 / (4 * (K : ℚ))) =
          10 / (4 * (K : ℚ) * (K : ℚ)) := by
        field_simp
        ring
      have : 0 ≤ 10 / (4 * (K : ℚ) * (K : ℚ)) := by positivity
      linarith
    have h4 : 1 + (-(5 / (4 * (K : ℚ) * (K : ℚ)))) = 1 - 5 / (4 * (K : ℚ) * (K : ℚ)) := by ring
    rw [h4] at h2
    linarith
  have hbern2 : 1 + 2 / (K : ℚ) - 4 / ((K : ℚ) * (K : ℚ)) ≤ (1 + lam) ^ 4 := by
    have hb := bernoulli_ge_rat (x := lam) (by linarith) 4
    have heq : 1 + (4 : ℚ) * lam = 1 + 2 / (K : ℚ) - 4 / ((K : ℚ) * (K : ℚ)) := by
      dsimp only [lam]; field_simp; ring
    simpa only [Nat.cast_ofNat, heq] using hb
  have hsplit : (1 + lam) ^ (K + 2) * (1 - γ) ^ (K - 2) =
      ((1 + lam) * (1 - γ)) ^ (K - 2) * (1 + lam) ^ 4 := by
    rw [mul_pow, mul_assoc, mul_comm ((1 - γ) ^ (K - 2)), ← mul_assoc, ← pow_add]
    have hKeq : K - 2 + 4 = K + 2 := by omega
    rw [hKeq]
  rw [hsplit]
  have hf1_nn : 0 ≤ 1 - 5 / (4 * (K : ℚ)) := by
    have : 5 / (4 * (K : ℚ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hf2_nn : 0 ≤ 1 + 2 / (K : ℚ) - 4 / ((K : ℚ) * (K : ℚ)) := by
    have : 4 / ((K : ℚ) * (K : ℚ)) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have : 0 ≤ 2 / (K : ℚ) := by positivity
    linarith
  have hmul_ge :
      (1 - 5 / (4 * (K : ℚ))) * (1 + 2 / (K : ℚ) - 4 / ((K : ℚ) * (K : ℚ))) ≤
        ((1 + lam) * (1 - γ)) ^ (K - 2) * (1 + lam) ^ 4 :=
    mul_le_mul hbern1 hbern2 hf2_nn (le_trans hf1_nn hbern1)
  have hpoly : 1 ≤ (1 - 5 / (4 * (K : ℚ))) * (1 + 2 / (K : ℚ) - 4 / ((K : ℚ) * (K : ℚ))) := by
    have hdiff :
        (1 - 5 / (4 * (K : ℚ))) * (1 + 2 / (K : ℚ) - 4 / ((K : ℚ) * (K : ℚ))) - 1 =
        (3 * (K : ℚ) * (K : ℚ) - 26 * (K : ℚ) + 20) / (4 * (K : ℚ) * (K : ℚ) * (K : ℚ)) := by
      field_simp
      ring
    have hnum_pos : 0 ≤ 3 * (K : ℚ) * (K : ℚ) - 26 * (K : ℚ) + 20 := by nlinarith
    have hfrac_nn :
        0 ≤ (3 * (K : ℚ) * (K : ℚ) - 26 * (K : ℚ) + 20) / (4 * (K : ℚ) * (K : ℚ) * (K : ℚ)) :=
      div_nonneg hnum_pos (by positivity)
    linarith
  linarith

private theorem padGates_mem_allFixedLen {n s : Nat} {C : B2Circuit}
    (hwf : C.WellFormed) (hvc : C.varCount = n) (hsz : C.size ≤ s) :
    C.padGates s ∈ allFixedLenB2Circuits n s := by
  dsimp only [allFixedLenB2Circuits, B2Circuit.padGates]
  rw [hvc]
  have hout : C.out.valid (n + s) = true := by
    have hco := hwf.1
    rw [hvc] at hco
    exact B2Out.valid_mono hco (by dsimp only [B2Circuit.size] at hsz; omega)
  refine List.mem_flatMap.mpr ⟨C.out, mem_allB2OutsBound hout, ?_⟩
  refine List.mem_map.mpr ⟨_, ?_, rfl⟩
  refine mem_allB2GateLists ?_ ?_
  · rw [List.length_append, List.length_replicate]
    dsimp only [B2Circuit.size] at hsz
    omega
  · intro g hg
    rcases List.mem_append.mp hg with hgC | hgrep
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hgC
      have hgi := hwf.2 ⟨i, hi⟩
      dsimp only at hgi
      rw [hvc] at hgi
      dsimp only [B2Circuit.size] at hsz
      exact ⟨by omega, by omega⟩
    · have hrep := List.mem_replicate.mp hgrep
      have hpos : 0 < n + s := by
        have hsub : 0 < s - C.gates.length := by
          cases h : s - C.gates.length with
          | zero => rw [h] at hrep; exact absurd hrep.1 (by decide)
          | succ m => exact Nat.succ_pos m
        omega
      rw [hrep.2]
      exact ⟨hpos, hpos⟩

private theorem mem_allB2GateLists_length {bound G : Nat} {gs : List B2Gate}
    (h : gs ∈ allB2GateLists bound G) : gs.length = G := by
  induction G generalizing gs with
  | zero =>
      simp only [allB2GateLists, List.mem_singleton] at h
      subst h; rfl
  | succ m ih =>
      dsimp only [allB2GateLists] at h
      rcases List.mem_flatMap.mp h with ⟨g, _, h2⟩
      rcases List.mem_map.mp h2 with ⟨gs', hgs', rfl⟩
      simp only [List.length_cons, ih hgs']

/-- Integer reciprocal scale `K = max(9, ⌊1 / ε⌋ + 1)` used to round a hardcore measure into a
hardcore set cleanly over `ℚ`. -/
def hardcoreSetScale (ε : ℚ) : Nat :=
  max 9 (ε.den / ε.num.natAbs + 1)

/-- For `0 < ε`, `hardcoreSetScale ε` satisfies `9 ≤ K` and `1 / K ≤ ε`. -/
theorem hardcoreSetScale_spec {ε : ℚ} (hε : 0 < ε) :
    9 ≤ hardcoreSetScale ε ∧ 1 / (hardcoreSetScale ε : ℚ) ≤ ε := by
  refine ⟨Nat.le_max_left _ _, ?_⟩
  obtain ⟨ha_pos, hε_mul⟩ := rat_pos_num_natAbs hε
  have hlt : ε.den < ε.num.natAbs * (ε.den / ε.num.natAbs + 1) :=
    Nat.lt_mul_div_succ ε.den ha_pos
  have hle : ε.den / ε.num.natAbs + 1 ≤ hardcoreSetScale ε := Nat.le_max_right _ _
  have hlt2 : ε.den < ε.num.natAbs * hardcoreSetScale ε :=
    Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left _ hle)
  have hlt_q : (ε.den : ℚ) < (ε.num.natAbs : ℚ) * (hardcoreSetScale ε : ℚ) := by
    exact_mod_cast hlt2
  have hKpos : (0 : ℚ) < (hardcoreSetScale ε : ℚ) := by
    have h9 : 9 ≤ hardcoreSetScale ε := Nat.le_max_left _ _
    have hpos : 0 < hardcoreSetScale ε := by omega
    exact_mod_cast hpos
  rw [div_le_iff₀ hKpos]
  have hd_pos : (0 : ℚ) < (ε.den : ℚ) := by exact_mod_cast ε.den_pos
  nlinarith

/-- Chernoff tail exponent `⌊δ * 2^n / (4 * K^2)⌋` for rounding a `δ`-dense measure into a
hardcore subset. -/
def hardcoreSetExponent (n : Nat) (δ ε : ℚ) : Nat :=
  let K := hardcoreSetScale ε
  (δ.num.natAbs * 2 ^ n) / (4 * K * K * δ.den)

/-- Explicit sample-size condition ensuring that a random subset sampled from a `δ`-dense
`(s, 1 / (4 * hardcoreSetScale ε))`-hardcore measure avoids all `B2Circuit`s of size `≤ s` and
retains density `≥ δ / 2`. -/
def HardcoreSetSampleCondition (n s : Nat) (δ ε : ℚ) : Prop :=
  1 + (2 + 2 * (n + s)) * (16 * (n + s) * (n + s)) ^ s < 2 ^ hardcoreSetExponent n δ ε

/-- Subset `H : (Fin n → Bool) → Bool` is `(s, ε)`-hardcore for `f` with density `≥ δ / 2`. -/
def IsHardcoreSet {n : Nat} (f : (Fin n → Bool) → Bool)
    (H : (Fin n → Bool) → Bool) (s : Nat) (δ ε : ℚ) : Prop :=
  δ / 2 * ((2 ^ n : Nat) : ℚ) ≤ (countVecs n H : ℚ) ∧
  ∀ C : B2Circuit, C.WellFormed → C.varCount = n → C.size ≤ s →
    (countVecs n (fun x => H x && decide (evalB2Vec C x = f x)) : ℚ) ≤
      (1 / 2 + ε) * (countVecs n H : ℚ)

private theorem exists_good_assignment {α : Type} (L : List α) (w : α → ℚ)
    (bad : α → Bool)
    (hbad_lt : (L.map fun x => if bad x then w x else 0).sum < (L.map w).sum) :
    ∃ x ∈ L, bad x = false := by
  by_contra hnone
  push Not at hnone
  have heq : (L.map fun x => if bad x then w x else 0).sum = (L.map w).sum := by
    refine list_sumQ_congr _ _ _ fun x hx => ?_
    have hb : bad x = true := by
      cases h : bad x
      · exact absurd h (hnone x hx)
      · rfl
    simp [hb]
  linarith

private theorem exists_of_bad_sum_lt {α : Type} (L : List α) (w : α → ℚ)
    (bads : List (α → Bool)) (hw_nn : ∀ x ∈ L, 0 ≤ w x)
    (hlt : (bads.map fun p => (L.map fun x => if p x then w x else 0).sum).sum < (L.map w).sum) :
    ∃ x ∈ L, ∀ p ∈ bads, p x = false := by
  let anyBad : α → Bool := fun x => bads.any fun p => p x
  have hle :
      (L.map fun x => if anyBad x then w x else 0).sum ≤
        (bads.map fun p => (L.map fun x => if p x then w x else 0).sum).sum := by
    rw [list_sumQ_comm]
    refine list_sumQ_le L _ _ fun x hx => ?_
    have hwx := hw_nn x hx
    cases hany : anyBad x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact list_sumQ_nonneg _ _ fun p _ => by split_ifs <;> linarith
    · simp only [↓reduceIte]
      dsimp only [anyBad] at hany
      rcases List.any_eq_true.mp hany with ⟨p0, hp0_mem, hp0_true⟩
      have hterm :
          w x ≤ (bads.map fun p => if p x then w x else 0).sum := by
        clear * - hwx hp0_mem hp0_true
        induction bads with
        | nil => cases hp0_mem
        | cons p ps ih =>
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hp0_mem with rfl | hmem
            · simp only [hp0_true, ↓reduceIte]
              have hrest : 0 ≤ (ps.map fun q => if q x then w x else 0).sum :=
                list_sumQ_nonneg _ _ fun q _ => by split_ifs <;> linarith
              linarith
            · have hrec := ih hmem
              have hp_nn : 0 ≤ (if p x then w x else 0) := by split_ifs <;> linarith
              linarith
      exact hterm
  rcases exists_good_assignment L w anyBad (lt_of_le_of_lt hle hlt) with ⟨x, hx, hgood⟩
  refine ⟨x, hx, fun p hp => ?_⟩
  cases hpx : p x
  · rfl
  · exfalso
    have hany : anyBad x = true := List.any_eq_true.mpr ⟨p, hp, hpx⟩
    rw [hany] at hgood
    cases hgood

private theorem hardcore_ratio_bound {K g tot : Nat} {ε : ℚ}
    (hK9 : 9 ≤ K) (hK_inv_le : 1 / (K : ℚ) ≤ ε)
    (h1 : (K - 2) * g ≤ (K + 2) * (tot - g)) (hg_le : g ≤ tot) :
    (g : ℚ) ≤ (1 / 2 + ε) * (tot : ℚ) := by
  have hKpos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (show 0 < K by omega)
  have hq : ((K - 2 : Nat) : ℚ) * (g : ℚ) ≤ ((K + 2 : Nat) : ℚ) * ((tot - g : Nat) : ℚ) := by
    exact_mod_cast h1
  rw [Nat.cast_sub hg_le, Nat.cast_sub (by omega)] at hq
  push_cast at hq
  have hmul : 2 * (K : ℚ) * (g : ℚ) ≤ ((K : ℚ) + 2) * (tot : ℚ) := by linarith
  have heq : (1 / 2 + 1 / (K : ℚ)) * (tot : ℚ) = (((K : ℚ) + 2) * (tot : ℚ)) / (2 * (K : ℚ)) := by
    field_simp
  have hbound_K : (g : ℚ) ≤ (1 / 2 + 1 / (K : ℚ)) * (tot : ℚ) := by
    rw [heq, le_div_iff₀ (by positivity)]
    linarith
  have htot_nn : (0 : ℚ) ≤ (tot : ℚ) := Nat.cast_nonneg tot
  exact le_trans hbound_K (mul_le_mul_of_nonneg_right (by linarith) htot_nn)

private theorem padGates_wf_gate {C : B2Circuit} (hwf : C.WellFormed) (hvc_pos : 0 < C.varCount)
    (s idx : Nat) (hidx : idx < (C.padGates s).gates.length) :
    ((C.padGates s).gates[idx]'hidx).lhs < (C.padGates s).varCount + idx ∧
    ((C.padGates s).gates[idx]'hidx).rhs < (C.padGates s).varCount + idx := by
  have h1 : (C.padGates s).gates[idx]'hidx =
      if hlt : idx < C.gates.length then C.gates[idx]'hlt
      else ⟨.constOp false, 0, 0⟩ := by
    dsimp only [B2Circuit.padGates] at hidx ⊢
    rw [List.getElem_append]
    split_ifs with hlt
    · rfl
    · rw [List.getElem_replicate]
  rw [h1]
  split_ifs with hlt
  · exact hwf.2 ⟨idx, hlt⟩
  · exact ⟨by dsimp only [B2Circuit.padGates]; omega, by dsimp only [B2Circuit.padGates]; omega⟩

/-- **Hardcore Set Extraction from a Hardcore Measure (`impagliazzo_hardcore_set_from_measure`):**
Given a `δ`-dense measure `μ` that is `(s, 1 / (4 * hardcoreSetScale ε))`-hardcore for `f` and
satisfies `HardcoreSetSampleCondition n s δ ε`, pure-rational product sampling combined with
dyadic AM-GM and Bernoulli Chernoff bounds yields an explicit hardcore subset `H : (Fin n → Bool) → Bool`
of density `≥ δ / 2` that is `(s, ε)`-hardcore for `f`. -/
theorem impagliazzo_hardcore_set_from_measure {n s : Nat} {f : (Fin n → Bool) → Bool}
    {μ : (Fin n → Bool) → ℚ} {δ ε : ℚ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hdense : IsDenseMeasure μ δ)
    (hhc : IsHardcoreMeasure f μ s (1 / (4 * (hardcoreSetScale ε : ℚ))))
    (hsample : HardcoreSetSampleCondition n s δ ε) :
    ∃ H : (Fin n → Bool) → Bool, IsHardcoreSet f H s δ ε := by
  set K : Nat := hardcoreSetScale ε
  obtain ⟨hK9, hK_inv_le⟩ := hardcoreSetScale_spec hε0
  have hKq : (9 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK9
  have hKpos : (0 : ℚ) < (K : ℚ) := by linarith
  set r0 : Nat := hardcoreSetExponent n δ ε
  set N : Nat := 2 ^ n
  have hN_pos : 1 ≤ N := Nat.pow_pos (show 0 < 2 by decide)
  have hNq_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN_pos
  set M : ℚ := sumVecsQ n μ
  have hM_ge : δ * (N : ℚ) ≤ M := hdense.2
  have hM_le : M ≤ (N : ℚ) := by
    dsimp only [M, sumVecsQ, N]
    have hle := list_sumQ_le (allVecs n) μ (fun _ => 1) (fun x _ => (hdense.1 x).2)
    rw [list_sumQ_const, allVecs_length, mul_one] at hle
    exact hle
  -- Establish `4 * K^2 * r0 ≤ δ * N ≤ M` and `r0 ≤ N`
  have hr0_bound : 4 * (K : ℚ) * (K : ℚ) * (r0 : ℚ) ≤ δ * (N : ℚ) := by
    obtain ⟨_, hδ_mul⟩ := rat_pos_num_natAbs hδ0
    have hnat : (4 * K * K * δ.den) * r0 ≤ δ.num.natAbs * N := Nat.mul_div_le _ _
    have hq : ((4 * K * K * δ.den) * r0 : ℚ) ≤ (δ.num.natAbs * N : ℚ) := by
      exact_mod_cast hnat
    have hd_pos : (0 : ℚ) < (δ.den : ℚ) := by exact_mod_cast δ.den_pos
    have heq : (δ.den : ℚ) * (δ * (N : ℚ)) = (δ.num.natAbs : ℚ) * (N : ℚ) := by
      calc (δ.den : ℚ) * (δ * (N : ℚ)) = ((δ.den : ℚ) * δ) * (N : ℚ) := by ring
        _ = (δ.num.natAbs : ℚ) * (N : ℚ) := by rw [hδ_mul]
    nlinarith
  have hr0_le_M : 4 * (K : ℚ) * (K : ℚ) * (r0 : ℚ) ≤ M := le_trans hr0_bound hM_ge
  have hK2_ge : (324 : ℚ) ≤ 4 * (K : ℚ) * (K : ℚ) := by nlinarith
  have hr0_nn : (0 : ℚ) ≤ (r0 : ℚ) := Nat.cast_nonneg r0
  have hr0_le_N : r0 ≤ N := by
    have : (r0 : ℚ) ≤ (N : ℚ) := by nlinarith
    exact_mod_cast this
  -- Tail 1: `Pr[|H| < δ / 2 * N] ≤ (1 / 2) ^ r0`
  let L := allAssignments (allVecs n)
  have hw_nn : ∀ s ∈ L, 0 ≤ probAssign μ s := fun s _ =>
    prodAssign_nonneg (fun x => (hdense.1 x).1) (fun x => by linarith [(hdense.1 x).2]) s
  let badSize : List ((Fin n → Bool) × Bool) → Bool :=
    fun s => decide (((s.filter fun q => q.2).length : ℚ) < δ / 2 * (N : ℚ))
  have htail_size :
      (L.map fun s => if badSize s then probAssign μ s else 0).sum ≤ ((1 : ℚ) / 2) ^ r0 := by
    set k0 : Nat := (δ.num.natAbs * N) / (2 * δ.den)
    have h2den_pos : 0 < 2 * δ.den := by have := δ.den_pos; omega
    have hk0_le_half_δN : (k0 : ℚ) ≤ δ / 2 * (N : ℚ) := by
      obtain ⟨_, hδ_mul⟩ := rat_pos_num_natAbs hδ0
      have hnat : (2 * δ.den) * k0 ≤ δ.num.natAbs * N := Nat.mul_div_le _ _
      have hq : ((2 * δ.den : Nat) : ℚ) * (k0 : ℚ) ≤ (δ.num.natAbs : ℚ) * (N : ℚ) := by
        exact_mod_cast hnat
      have hd_pos : (0 : ℚ) < (δ.den : ℚ) := by exact_mod_cast δ.den_pos
      have heq : (δ.den : ℚ) * (δ * (N : ℚ)) = (δ.num.natAbs : ℚ) * (N : ℚ) := by
        calc (δ.den : ℚ) * (δ * (N : ℚ)) = ((δ.den : ℚ) * δ) * (N : ℚ) := by ring
          _ = (δ.num.natAbs : ℚ) * (N : ℚ) := by rw [hδ_mul]
      push_cast at hq
      nlinarith
    have hk0_le_M2 : (k0 : ℚ) ≤ M / 2 := by linarith
    have hk0_le_N : k0 ≤ N := by
      have : (k0 : ℚ) ≤ (N : ℚ) := by linarith
      exact_mod_cast this
    have h8r0_le_k0 : 8 * r0 ≤ k0 := by
      have h1 : (4 * K * K * δ.den) * r0 ≤ δ.num.natAbs * N := Nat.mul_div_le _ _
      have h2 : (2 * δ.den) * (8 * r0) ≤ (4 * K * K * δ.den) * r0 := by
        have h16 : 16 ≤ 4 * K * K := by nlinarith
        calc (2 * δ.den) * (8 * r0) = 16 * (δ.den * r0) := by ring
          _ ≤ (4 * K * K) * (δ.den * r0) := Nat.mul_le_mul_right _ h16
          _ = (4 * K * K * δ.den) * r0 := by ring
      have h3 : (2 * δ.den) * (8 * r0) ≤ δ.num.natAbs * N := Nat.le_trans h2 h1
      exact (Nat.le_div_iff_mul_le h2den_pos).mpr (by rw [Nat.mul_comm]; exact h3)
    have hprod_eq : ∀ s : List ((Fin n → Bool) × Bool),
        prodAssign (fun _ : Fin n → Bool => (1 : ℚ) / 2) (fun _ => 1) s =
          ((1 : ℚ) / 2) ^ (s.filter fun q => q.2).length := by
      intro s
      induction s with
      | nil => simp [prodAssign]
      | cons q rest ih =>
          rcases q with ⟨x, b⟩
          cases b
          · simp only [prodAssign, Bool.false_eq_true, ↓reduceIte, one_mul, List.filter_cons, ih]
          · simp only [prodAssign, ↓reduceIte, List.filter_cons, List.length_cons, pow_succ, ih]
            ring
    have hmarkov :
        (L.map fun s => if badSize s then probAssign μ s else 0).sum * ((1 : ℚ) / 2) ^ k0 ≤
          (L.map fun s => probAssign μ s *
            prodAssign (fun _ => (1 : ℚ) / 2) (fun _ => 1) s).sum := by
      rw [← list_sumQ_mul_right]
      refine list_sumQ_le L _ _ fun s hs => ?_
      have hws := hw_nn s hs
      rw [hprod_eq s]
      cases hbs : badSize s
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]
        exact mul_nonneg hws (pow_nonneg (by norm_num) _)
      · simp only [↓reduceIte]
        have hlt_s : ((s.filter fun q => q.2).length : ℚ) < δ / 2 * (N : ℚ) := by
          dsimp only [badSize] at hbs; exact of_decide_eq_true hbs
        have hle_k0 : (s.filter fun q => q.2).length ≤ k0 := by
          obtain ⟨_, hδ_mul⟩ := rat_pos_num_natAbs hδ0
          have hd_pos : (0 : ℚ) < (δ.den : ℚ) := by exact_mod_cast δ.den_pos
          have heq : (δ.den : ℚ) * (δ * (N : ℚ)) = (δ.num.natAbs : ℚ) * (N : ℚ) := by
            rw [← mul_assoc, hδ_mul]
          have hlt_nat : (2 * δ.den) * (s.filter fun q => q.2).length < δ.num.natAbs * N := by
            exact_mod_cast (show (2 * (δ.den : ℚ)) * ((s.filter fun q => q.2).length : ℚ) <
              (δ.num.natAbs : ℚ) * (N : ℚ) by nlinarith)
          exact (Nat.le_div_iff_mul_le h2den_pos).mpr (by rw [Nat.mul_comm]; omega)
        have hpow_ge : ((1 : ℚ) / 2) ^ k0 ≤ ((1 : ℚ) / 2) ^ (s.filter fun q => q.2).length := by
          have hsub : k0 = (s.filter fun q => q.2).length + (k0 - (s.filter fun q => q.2).length) := by
            omega
          conv_lhs => rw [hsub, pow_add]
          have h1 := (pow_nonneg_le_one (r := (1 : ℚ) / 2) (by norm_num) (by norm_num)
            (k0 - (s.filter fun q => q.2).length)).2
          have h2 : 0 ≤ ((1 : ℚ) / 2) ^ (s.filter fun q => q.2).length := pow_nonneg (by norm_num) _
          nlinarith
        exact mul_le_mul_of_nonneg_left hpow_ge hws
    have hexp :
        (L.map fun s => probAssign μ s *
          prodAssign (fun _ => (1 : ℚ) / 2) (fun _ => 1) s).sum ≤ (4 / 9) ^ k0 := by
      rw [expect_prodAssign]
      have hrew :
          ((allVecs n).map fun x => μ x * ((1 : ℚ) / 2) + (1 - μ x) * 1).prod =
            ((allVecs n).map fun x => 1 - μ x / 2).prod := by
        congr 1; refine List.map_congr_left fun x _ => by ring
      rw [hrew]
      have hamgm := prod_allVecs_le_avg_pow n (fun x => 1 - μ x / 2)
        (fun x => by linarith [(hdense.1 x).2])
      have hsum_eq : sumVecsQ n (fun x => 1 - μ x / 2) = (N : ℚ) - M / 2 := by
        dsimp only [sumVecsQ, M, N]
        rw [list_sumQ_sub, list_sumQ_const, allVecs_length, mul_one]
        have hdiv :
            ((allVecs n).map fun x => μ x / 2).sum = ((allVecs n).map μ).sum / 2 := by
          have : ((allVecs n).map fun x => μ x / 2) = ((allVecs n).map fun x => μ x * (1 / 2)) :=
            List.map_congr_left fun x _ => by ring
          rw [this, list_sumQ_mul_right]; ring
        rw [hdiv]
      rw [hsum_eq] at hamgm
      have havg_le : ((N : ℚ) - M / 2) / (N : ℚ) ≤ 1 - (k0 : ℚ) / (N : ℚ) := by
        have h1 : ((N : ℚ) - M / 2) / (N : ℚ) = 1 - (M / 2) / (N : ℚ) := by
          rw [sub_div, div_self (ne_of_gt hNq_pos)]
        rw [h1]
        have h2 : (k0 : ℚ) / (N : ℚ) ≤ (M / 2) / (N : ℚ) :=
          div_le_div_of_nonneg_right hk0_le_M2 (le_of_lt hNq_pos)
        linarith
      have havg_nn : 0 ≤ ((N : ℚ) - M / 2) / (N : ℚ) :=
        div_nonneg (by linarith) (le_of_lt hNq_pos)
      calc
        ((allVecs n).map fun x => 1 - μ x / 2).prod
          ≤ (((N : ℚ) - M / 2) / (N : ℚ)) ^ N := hamgm
        _ ≤ (1 - (k0 : ℚ) / (N : ℚ)) ^ N := pow_le_pow_left₀ havg_nn havg_le N
        _ ≤ (4 / 9) ^ k0 := one_sub_div_pow_le hN_pos hk0_le_N
    have hpow2_pos : (0 : ℚ) < ((1 : ℚ) / 2) ^ k0 := pow_pos (by norm_num) k0
    have hratio : (4 / 9 : ℚ) ^ k0 ≤ ((1 : ℚ) / 2) ^ r0 * ((1 : ℚ) / 2) ^ k0 := by
      have h89 : ((8 : ℚ) / 9) ^ 8 ≤ (1 : ℚ) / 2 := by norm_num
      have hsplit : (4 / 9 : ℚ) ^ k0 = ((8 : ℚ) / 9) ^ k0 * ((1 : ℚ) / 2) ^ k0 := by
        rw [← mul_pow]
        have : ((8 : ℚ) / 9) * (1 / 2) = 4 / 9 := by norm_num
        rw [this]
      have h89_k0 : ((8 : ℚ) / 9) ^ k0 ≤ ((8 : ℚ) / 9) ^ (8 * r0) := by
        have hsub : k0 = 8 * r0 + (k0 - 8 * r0) := by omega
        conv_lhs => rw [hsub, pow_add]
        have h1 : ((8 : ℚ) / 9) ^ (k0 - 8 * r0) ≤ 1 :=
          (pow_nonneg_le_one (by norm_num) (by norm_num) _).2
        have h2 : 0 ≤ ((8 : ℚ) / 9) ^ (8 * r0) := pow_nonneg (by norm_num) _
        nlinarith
      have h89_r0 : ((8 : ℚ) / 9) ^ (8 * r0) ≤ ((1 : ℚ) / 2) ^ r0 := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) h89 r0
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right (le_trans h89_k0 h89_r0) (le_of_lt hpow2_pos)
    have hfin : (L.map fun s => if badSize s then probAssign μ s else 0).sum *
        ((1 : ℚ) / 2) ^ k0 ≤ ((1 : ℚ) / 2) ^ r0 * ((1 : ℚ) / 2) ^ k0 :=
      le_trans (le_trans hmarkov hexp) hratio
    exact le_of_mul_le_mul_right hfin hpow2_pos
  -- Tail 2: For any well-formed `n`-input circuit `C` of size `≤ s`,
  -- `Pr[agree_H(C, f) > (1/2 + 1/K) |H|] ≤ (1 / 2) ^ r0`.
  let badCirc (C : B2Circuit) : List ((Fin n → Bool) × Bool) → Bool :=
    fun s =>
      let g := (s.filter fun q => q.2 && decide (evalB2Vec C q.1 = f q.1)).length
      let b := (s.filter fun q => q.2 && !decide (evalB2Vec C q.1 = f q.1)).length
      decide ((K - 2) * g > (K + 2) * b)
  have htail_circ : ∀ C : B2Circuit, C.WellFormed → C.varCount = n → C.size ≤ s →
      (L.map fun s => if badCirc C s then probAssign μ s else 0).sum ≤ ((1 : ℚ) / 2) ^ r0 := by
    intro C hC_wf hC_vc hC_sz
    set γ : ℚ := 1 / (2 * (K : ℚ))
    set lam : ℚ := ((K : ℚ) - 2) / (2 * (K : ℚ) * (K : ℚ))
    set aVal : ℚ := 1 + lam
    set bVal : ℚ := 1 - γ
    have haVal_ge1 : 1 ≤ aVal := by
      dsimp only [aVal, lam]; have : 0 ≤ ((K : ℚ) - 2) / (2 * (K : ℚ) * (K : ℚ)) := by
        exact div_nonneg (by linarith) (by positivity)
      linarith
    have hbVal_pos : 0 < bVal := by
      dsimp only [bVal, γ]
      have : 1 / (2 * (K : ℚ)) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    let pC : (Fin n → Bool) → Bool := fun x => decide (evalB2Vec C x = f x)
    have hmarkov :
        (L.map fun s => if badCirc C s then probAssign μ s else 0).sum ≤
          (L.map fun s => probAssign μ s *
            prodAssign (fun x => if pC x then aVal else bVal) (fun _ => 1) s).sum := by
      refine list_sumQ_le L _ _ fun s hs => ?_
      have hws := hw_nn s hs
      rw [prodAssign_twoVal pC aVal bVal s]
      set g := (s.filter fun q => q.2 && pC q.1).length
      set b := (s.filter fun q => q.2 && !pC q.1).length
      have hab_nn : 0 ≤ aVal ^ g * bVal ^ b :=
        mul_nonneg (pow_nonneg (by linarith) g) (pow_nonneg (le_of_lt hbVal_pos) b)
      cases hbc : badCirc C s
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact mul_nonneg hws hab_nn
      · simp only [↓reduceIte]
        have hgt : (K - 2) * g > (K + 2) * b := by
          dsimp only [badCirc, pC] at hbc ⊢
          exact of_decide_eq_true hbc
        have hpow_ge1 : 1 ≤ (aVal ^ g * bVal ^ b) ^ (K - 2) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
          have h1 : aVal ^ ((K + 2) * b) ≤ aVal ^ (g * (K - 2)) := by
            have hle : (K + 2) * b ≤ g * (K - 2) := by rw [Nat.mul_comm g]; omega
            exact pow_le_pow_right₀ haVal_ge1 hle
          have h2 : (aVal ^ (K + 2) * bVal ^ (K - 2)) ^ b ≤ aVal ^ (g * (K - 2)) * bVal ^ (b * (K - 2)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (K - 2) b]
            exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hbVal_pos) _)
          have hbase1 : 1 ≤ aVal ^ (K + 2) * bVal ^ (K - 2) := chernoff_alpha_beta_ge_one hK9
          have h3 : 1 ≤ (aVal ^ (K + 2) * bVal ^ (K - 2)) ^ b := one_le_pow₀ hbase1
          linarith
        have hge1 : 1 ≤ aVal ^ g * bVal ^ b := by
          by_contra hlt
          have hlt1 : aVal ^ g * bVal ^ b < 1 := lt_of_not_ge hlt
          have hKm2_pos : 0 < K - 2 := by omega
          have hlt_pow : (aVal ^ g * bVal ^ b) ^ (K - 2) < 1 := by
            have h1 : (aVal ^ g * bVal ^ b) ^ (K - 2) ≤ (aVal ^ g * bVal ^ b) ^ 1 := by
              have hsub : K - 2 = 1 + (K - 3) := by omega
              rw [hsub, pow_add]
              have hle1 : (aVal ^ g * bVal ^ b) ^ (K - 3) ≤ 1 :=
                (pow_nonneg_le_one hab_nn (le_of_lt hlt1) _).2
              nlinarith
            rw [pow_one] at h1
            exact lt_of_le_of_lt h1 hlt1
          linarith
        nlinarith
    -- Upper bound expectation via Dyadic AM-GM + `hhc C`
    rw [expect_prodAssign] at hmarkov
    let factor : (Fin n → Bool) → ℚ :=
      fun x => μ x * (if pC x then aVal else bVal) + (1 - μ x) * 1
    have hfac_nn : ∀ x, 0 ≤ factor x := fun x => by
      dsimp only [factor]
      have h1 : 0 ≤ μ x * (if pC x then aVal else bVal) :=
        mul_nonneg (hdense.1 x).1 (by split_ifs <;> linarith)
      have h2 : 0 ≤ (1 - μ x) * 1 := by linarith [(hdense.1 x).2]
      linarith
    have hamgm := prod_allVecs_le_avg_pow n factor hfac_nn
    have hMplus_le : agreeMeasure μ C f ≤ (1 / 2 + 1 / (4 * (K : ℚ))) * M :=
      hhc C hC_wf hC_vc hC_sz
    have hsum_fac :
        sumVecsQ n factor =
          (N : ℚ) + (lam + γ) * agreeMeasure μ C f - γ * M := by
      have hpt : ∀ x, factor x =
          1 + (if evalB2Vec C x = f x then (lam + γ) * μ x else 0) - γ * μ x := by
        intro x
        dsimp only [factor, pC, aVal, bVal]
        by_cases h : evalB2Vec C x = f x <;> simp [h] <;> ring
      dsimp only [sumVecsQ, agreeMeasure, M, N]
      have heq1 := list_sumQ_congr (allVecs n) factor _ (fun x _ => hpt x)
      rw [heq1, list_sumQ_sub, list_sumQ_add, list_sumQ_const, allVecs_length, mul_one,
        list_sumQ_mul_left]
      have heq2 :
          ((allVecs n).map fun x => if evalB2Vec C x = f x then (lam + γ) * μ x else 0).sum =
            (lam + γ) * ((allVecs n).map fun x => if evalB2Vec C x = f x then μ x else 0).sum := by
        rw [← list_sumQ_mul_left]
        refine list_sumQ_congr _ _ _ fun x _ => by split_ifs <;> ring
      rw [heq2]
    have hlam_gam_nn : 0 ≤ lam + γ := by
      dsimp only [lam, γ]
      have : 0 ≤ ((K : ℚ) - 2) / (2 * (K : ℚ) * (K : ℚ)) := div_nonneg (by linarith) (by positivity)
      have : 0 ≤ 1 / (2 * (K : ℚ)) := by positivity
      linarith
    have hdrift : (lam + γ) * agreeMeasure μ C f - γ * M ≤ -(M / (4 * (K : ℚ) * (K : ℚ))) := by
      have h1 : (lam + γ) * agreeMeasure μ C f ≤ (lam + γ) * ((1 / 2 + 1 / (4 * (K : ℚ))) * M) :=
        mul_le_mul_of_nonneg_left hMplus_le hlam_gam_nn
      have hcoeff :
          (lam + γ) * (1 / 2 + 1 / (4 * (K : ℚ))) - γ =
            -(1 / (4 * (K : ℚ) * (K : ℚ)) + 1 / (4 * (K : ℚ) * (K : ℚ) * (K : ℚ))) := by
        dsimp only [lam, γ]; field_simp; ring
      have hM_nn : 0 ≤ M := list_sumQ_nonneg _ _ fun x _ => (hdense.1 x).1
      have h3 : 0 ≤ M / (4 * (K : ℚ) * (K : ℚ) * (K : ℚ)) := div_nonneg hM_nn (by positivity)
      have hmul :
          (lam + γ) * ((1 / 2 + 1 / (4 * (K : ℚ))) * M) - γ * M =
            -(M / (4 * (K : ℚ) * (K : ℚ))) - M / (4 * (K : ℚ) * (K : ℚ) * (K : ℚ)) := by
        calc
          (lam + γ) * ((1 / 2 + 1 / (4 * (K : ℚ))) * M) - γ * M
            = ((lam + γ) * (1 / 2 + 1 / (4 * (K : ℚ))) - γ) * M := by ring
          _ = -(1 / (4 * (K : ℚ) * (K : ℚ)) + 1 / (4 * (K : ℚ) * (K : ℚ) * (K : ℚ))) * M := by
              rw [hcoeff]
          _ = -(M / (4 * (K : ℚ) * (K : ℚ))) - M / (4 * (K : ℚ) * (K : ℚ) * (K : ℚ)) := by ring
      linarith
    have havg_le : sumVecsQ n factor / (N : ℚ) ≤ 1 - (r0 : ℚ) / (N : ℚ) := by
      rw [hsum_fac]
      have hnum : (N : ℚ) + (lam + γ) * agreeMeasure μ C f - γ * M ≤ (N : ℚ) - (r0 : ℚ) := by
        have hr : (r0 : ℚ) ≤ M / (4 * (K : ℚ) * (K : ℚ)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      have hdiv : ((N : ℚ) + (lam + γ) * agreeMeasure μ C f - γ * M) / (N : ℚ) ≤
          ((N : ℚ) - (r0 : ℚ)) / (N : ℚ) :=
        div_le_div_of_nonneg_right hnum (le_of_lt hNq_pos)
      have heq : ((N : ℚ) - (r0 : ℚ)) / (N : ℚ) = 1 - (r0 : ℚ) / (N : ℚ) := by
        rw [sub_div, div_self (ne_of_gt hNq_pos)]
      linarith
    have havg_nn : 0 ≤ sumVecsQ n factor / (N : ℚ) :=
      div_nonneg (list_sumQ_nonneg _ _ fun x _ => hfac_nn x) (le_of_lt hNq_pos)
    have h49_le_half : (4 / 9 : ℚ) ^ r0 ≤ ((1 : ℚ) / 2) ^ r0 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) r0
    calc
      (L.map fun s => if badCirc C s then probAssign μ s else 0).sum
        ≤ ((allVecs n).map factor).prod := hmarkov
      _ ≤ (sumVecsQ n factor / (N : ℚ)) ^ N := hamgm
      _ ≤ (1 - (r0 : ℚ) / (N : ℚ)) ^ N := pow_le_pow_left₀ havg_nn havg_le N
      _ ≤ (4 / 9) ^ r0 := one_sub_div_pow_le hN_pos hr0_le_N
      _ ≤ ((1 : ℚ) / 2) ^ r0 := h49_le_half
  -- Union bound over `badSize` and all well-formed circuits in `allFixedLenB2Circuits n s`
  let wfCircs : List B2Circuit :=
    (allFixedLenB2Circuits n s).filter fun C =>
      decide (C.out.valid (C.varCount + C.gates.length) = true) &&
      (List.finRange C.gates.length).all fun i =>
        decide (C.gates[i.val].lhs < C.varCount + i.val ∧ C.gates[i.val].rhs < C.varCount + i.val)
  have hwfCircs_wf : ∀ C ∈ wfCircs, C.WellFormed ∧ C.varCount = n ∧ C.size ≤ s := by
    intro C hC
    rcases List.mem_filter.mp hC with ⟨hmem, hpred⟩
    rcases Bool.and_eq_true_iff.mp hpred with ⟨hout, hgates⟩
    dsimp only [allFixedLenB2Circuits] at hmem
    rcases List.mem_flatMap.mp hmem with ⟨o, _, hmem2⟩
    rcases List.mem_map.mp hmem2 with ⟨gs, hgs_mem, rfl⟩
    have hgs_len : gs.length = s := mem_allB2GateLists_length hgs_mem
    refine ⟨⟨of_decide_eq_true hout, fun i => ?_⟩, rfl, by dsimp only [B2Circuit.size]; omega⟩
    have hi := List.all_eq_true.mp hgates i (List.mem_finRange i)
    exact of_decide_eq_true hi
  have hwfCircs_len : wfCircs.length ≤ (2 + 2 * (n + s)) * (16 * (n + s) * (n + s)) ^ s := by
    calc wfCircs.length ≤ (allFixedLenB2Circuits n s).length := List.length_filter_le _ _
      _ = (2 + 2 * (n + s)) * (16 * (n + s) * (n + s)) ^ s := allFixedLenB2Circuits_length n s
  let badPreds : List (List ((Fin n → Bool) × Bool) → Bool) :=
    badSize :: wfCircs.map badCirc
  have hbad_sum_lt :
      (badPreds.map fun p => (L.map fun s => if p s then probAssign μ s else 0).sum).sum <
        (L.map (probAssign μ)).sum := by
    rw [sum_probAssign]
    dsimp only [badPreds]
    rw [List.map_cons, List.sum_cons, List.map_map]
    have hcircs_le :
        (wfCircs.map fun C => (L.map fun s => if badCirc C s then probAssign μ s else 0).sum).sum ≤
          (wfCircs.length : ℚ) * ((1 : ℚ) / 2) ^ r0 := by
      have hle := list_sumQ_le wfCircs
        (fun C => (L.map fun s => if badCirc C s then probAssign μ s else 0).sum)
        (fun _ => ((1 : ℚ) / 2) ^ r0)
        (fun C hC => by
          obtain ⟨hwf, hvc, hsz⟩ := hwfCircs_wf C hC
          exact htail_circ C hwf hvc hsz)
      rwa [list_sumQ_const] at hle
    have htotal_le :
        (L.map fun s => if badSize s then probAssign μ s else 0).sum +
          (wfCircs.map fun C => (L.map fun s => if badCirc C s then probAssign μ s else 0).sum).sum ≤
        ((1 + wfCircs.length : Nat) : ℚ) * ((1 : ℚ) / 2) ^ r0 := by
      push_cast
      linarith
    have hcard_lt : ((1 + wfCircs.length : Nat) : ℚ) < ((2 ^ r0 : Nat) : ℚ) := by
      dsimp only [HardcoreSetSampleCondition] at hsample
      have hnat : 1 + wfCircs.length < 2 ^ r0 := Nat.lt_of_le_of_lt (by omega) hsample
      exact_mod_cast hnat
    have h2r_pos : (0 : ℚ) < ((2 ^ r0 : Nat) : ℚ) := by
      exact_mod_cast Nat.pow_pos (show 0 < 2 by decide) (n := r0)
    have hmul_eq : ((2 ^ r0 : Nat) : ℚ) * ((1 : ℚ) / 2) ^ r0 = 1 := by
      push_cast
      rw [← mul_pow]
      norm_num
    have hpow_pos : (0 : ℚ) < ((1 : ℚ) / 2) ^ r0 := pow_pos (by norm_num) r0
    have hlt_one : ((1 + wfCircs.length : Nat) : ℚ) * ((1 : ℚ) / 2) ^ r0 < 1 :=
      calc
        ((1 + wfCircs.length : Nat) : ℚ) * ((1 : ℚ) / 2) ^ r0
          < ((2 ^ r0 : Nat) : ℚ) * ((1 : ℚ) / 2) ^ r0 := mul_lt_mul_of_pos_right hcard_lt hpow_pos
        _ = 1 := hmul_eq
    have hcomp_eq :
        (List.map ((fun p => (L.map fun s => if p s then probAssign μ s else 0).sum) ∘ badCirc)
          wfCircs).sum =
        (wfCircs.map fun C => (L.map fun s => if badCirc C s then probAssign μ s else 0).sum).sum := by
      rfl
    rw [hcomp_eq]
    linarith
  rcases exists_of_bad_sum_lt L (probAssign μ) badPreds hw_nn hbad_sum_lt with ⟨s0, hs0_mem, hs0_good⟩
  refine ⟨assignToSet s0, ?_, ?_⟩
  · -- Density `≥ δ / 2`
    have hnot_bad : badSize s0 = false := hs0_good badSize List.mem_cons_self
    have hge : δ / 2 * (N : ℚ) ≤ ((s0.filter fun q => q.2).length : ℚ) := by
      dsimp only [badSize] at hnot_bad
      exact le_of_not_gt (of_decide_eq_false hnot_bad)
    have hcnt : countVecs n (assignToSet s0) = (s0.filter fun q => q.2).length := by
      change ((allVecs n).filter fun x => decide ((x, true) ∈ s0)).length = _
      have h := filter_assignToSet_length (allVecs_nodup n) hs0_mem (fun _ => true)
      simpa only [Bool.and_true] using h
    rw [hcnt]
    exact hge
  · -- `(s, ε)`-hardcore against every well-formed `n`-input `B2Circuit` `C` of size `≤ s`
    intro C hC_wf hC_vc hC_sz
    let C' := C.padGates s
    have hC'_mem : C' ∈ wfCircs := by
      refine List.mem_filter.mpr ⟨padGates_mem_allFixedLen hC_wf hC_vc hC_sz, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · refine decide_eq_true ?_
        have hco := hC_wf.1
        dsimp only [C', B2Circuit.padGates]
        rw [List.length_append, List.length_replicate]
        exact B2Out.valid_mono hco (by dsimp only [B2Circuit.size] at hC_sz; omega)
      · refine List.all_eq_true.mpr fun i _ => decide_eq_true ?_
        have hn_pos : 0 < n := by
          by_contra hn0
          have hn_eq : n = 0 := by omega
          have hr0_zero : r0 = 0 := by
            have hN1 : N = 1 := by dsimp only [N]; rw [hn_eq]; rfl
            have hle : (r0 : ℚ) < 1 := by
              have hN1q : (N : ℚ) = 1 := by exact_mod_cast hN1
              nlinarith
            have hnat : r0 < 1 := by exact_mod_cast hle
            omega
          dsimp only [HardcoreSetSampleCondition] at hsample
          change 1 + (2 + 2 * (n + s)) * (16 * (n + s) * (n + s)) ^ s < 2 ^ r0 at hsample
          rw [hr0_zero] at hsample
          omega
        exact padGates_wf_gate hC_wf (by omega) s i.val i.isLt
    have hnot_bad : badCirc C' s0 = false :=
      hs0_good (badCirc C') (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨C', hC'_mem, rfl⟩))
    have hle_nat :
        (K - 2) * (s0.filter fun q => q.2 && decide (evalB2Vec C' q.1 = f q.1)).length ≤
          (K + 2) * (s0.filter fun q => q.2 && !decide (evalB2Vec C' q.1 = f q.1)).length := by
      dsimp only [badCirc] at hnot_bad
      exact Nat.le_of_not_lt (of_decide_eq_false hnot_bad)
    have hC'_eval : ∀ x : Fin n → Bool, evalB2Vec C' x = evalB2Vec C x := fun x =>
      B2Circuit.padGates_eval hC_wf s (vecToWord x)
    have hg_eq :
        countVecs n (fun x => assignToSet s0 x && decide (evalB2Vec C x = f x)) =
          (s0.filter fun q => q.2 && decide (evalB2Vec C' q.1 = f q.1)).length := by
      dsimp only [countVecs, assignToSet]
      rw [filter_assignToSet_length (allVecs_nodup n) hs0_mem (fun x => decide (evalB2Vec C x = f x))]
      congr 1
      refine List.filter_congr fun q _ => by rw [hC'_eval]
    have hpart_H :
        (s0.filter fun q => q.2 && decide (evalB2Vec C' q.1 = f q.1)).length +
          (s0.filter fun q => q.2 && !decide (evalB2Vec C' q.1 = f q.1)).length =
          countVecs n (assignToSet s0) := by
      have h1 : countVecs n (assignToSet s0) = (s0.filter fun q => q.2).length := by
        change ((allVecs n).filter fun x => decide ((x, true) ∈ s0)).length = _
        have h := filter_assignToSet_length (allVecs_nodup n) hs0_mem (fun _ => true)
        simpa only [Bool.and_true] using h
      rw [h1]
      clear * - s0
      induction s0 with
      | nil => rfl
      | cons q rest ih =>
          simp only [List.filter_cons]
          cases q.2 <;> cases decide (evalB2Vec C' q.1 = f q.1) <;>
            simp only [Bool.false_and, Bool.true_and, Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    set g := countVecs n (fun x => assignToSet s0 x && decide (evalB2Vec C x = f x))
    set tot := countVecs n (assignToSet s0)
    have hg_le : g ≤ tot := by omega
    have h1 : (K - 2) * g ≤ (K + 2) * (tot - g) := by
      have hsub : (s0.filter fun q => q.2 && !decide (evalB2Vec C' q.1 = f q.1)).length = tot - g := by
        omega
      rw [← hg_eq, hsub] at hle_nat
      exact hle_nat
    exact hardcore_ratio_bound hK9 hK_inv_le h1 hg_le

/-- **Impagliazzo's (1995) Hardcore Set Corollary (`impagliazzo_hardcore_set_exists`):**
Combining `impagliazzo_hardcore_measure_exists` at accuracy `ε' = 1 / (4 * hardcoreSetScale ε)` with
pure-rational Chernoff measure-to-set rounding (`impagliazzo_hardcore_set_from_measure`), any
function `f` that is mildly hard against `B2Circuit`s of size
`≤ majorityCircuitSizeBound (impagliazzoRounds (1 / (4 * hardcoreSetScale ε)) δ) s` admits an
explicit hardcore subset `H : (Fin n → Bool) → Bool` of density `≥ δ / 2` that is `(s, ε)`-hardcore
for `f`, whenever `HardcoreSetSampleCondition n s δ ε` holds. -/
theorem impagliazzo_hardcore_set_exists {n s : Nat} {f : (Fin n → Bool) → Bool}
    {δ ε : ℚ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hhard : IsMildlyHardB2 f
      (majorityCircuitSizeBound
        (impagliazzoRounds (1 / (4 * (hardcoreSetScale ε : ℚ))) δ) s) δ)
    (hsample : HardcoreSetSampleCondition n s δ ε) :
    ∃ H : (Fin n → Bool) → Bool, IsHardcoreSet f H s δ ε := by
  have hKpos : (0 : ℚ) < (hardcoreSetScale ε : ℚ) := by
    have h9 : 9 ≤ hardcoreSetScale ε := (hardcoreSetScale_spec hε0).1
    exact_mod_cast (show 0 < hardcoreSetScale ε by omega)
  have hε'_pos : (0 : ℚ) < 1 / (4 * (hardcoreSetScale ε : ℚ)) := by positivity
  obtain ⟨μ, hdense, hhc⟩ := impagliazzo_hardcore_measure_exists hδ0 hδ1 hε'_pos hhard
  exact impagliazzo_hardcore_set_from_measure hδ0 hε0 hdense hhc hsample

end ImpagliazzoHardcoreSet

end PNP.ImpagliazzoHardcoreCore
