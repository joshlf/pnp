/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AmanoT05BinaryPopcountIntervalCore

/-!
# Monotone Boolean Functions Farthest from Threshold Functions: Main Theorem and Atlas (Amano-Tarui 2005)

This zero-Mathlib, zero-`Real`, zero-black-box atlas completes the formalization of:
- Kazuyuki Amano and Jun Tarui, *"Monotone Boolean Functions with s Zeros Farthest from Threshold
  Functions"*, *EuroComb 2005* / *Discrete Mathematics & Theoretical Computer Science* (DMTCS)
  Proc. AE, pp. 11-16 (2005), `doi:10.46298/dmtcs.3425`.

## Main Components

1. **Boolean Cube `{0, 1}^n`, Binary Integer Encoding `N(x)`, and Hamming Weight:**
   - `Cube n`, `BoolFn n`, first-coordinate operations (`consCube`, `headCube`, `tailCube`),
     explicit bijection between `Cube n` and `[0, 2 ^ n)` (`cubeToNat`, `natToCube`,
     `cubeToNat_natToCube`, `natToCube_cubeToNat`), and exact identification of Hamming weight
     with both coordinate counting (`hammingWeight_eq_countP`) and binary popcount
     (`hammingWeight_eq_popcount`: `hammingWeight x = popcount (cubeToNat x)`).
2. **Cube Enumeration, Counting, Hamming Distance Identity, and Coordinate-Swap Symmetry:**
   - `allCubes n` and `cubeCount` linked directly to `sumRange` (`cubeCount_eq_sumRange`).
   - Exact Hamming distance identities (paper p. 12):
     `hammingDist g h + zeroCount g = zeroCount h + 2 * count01 g h` (`Nat`) and
     `(hammingDist g h : Int) = (zeroCount h : Int) - (zeroCount g : Int) + 2 * (count01 g h : Int)`,
     establishing equivalence between maximizing `d(g, h)` and maximizing `count01 g h` for fixed
     `zeroCount g`.
   - Self-contained finite-involution counting invariance (`countP_involution`) proving coordinate-
     swap invariance of `hammingWeight`, `thresholdFn`, and `cubeCount`.
3. **Monotonicity, `T_t`, `p_s` on Inclusive `0 <= s <= 2 ^ n`, and Main Theorem:**
   - `CubeLe`, `IsMonotone`, `thresholdFn` (`T_t`), and lexicographic threshold `lexThreshold`
     (`p_s`, defined for all `s : Nat`, in particular inclusive `0 <= s <= 2 ^ n` with
     `p_{2^n} = const false` so the induction step `g_0(x) = g(0x)` remains closed even when
     `zeroCount g_0 = 2 ^ (n - 1)`, as occurs for the fair dictator `g(x) = x_0`).
   - `zeroCount_lexThreshold` (`zeroCount (lexThreshold n s) = s` for `s <= 2 ^ n`),
     `count01_lexThreshold_thresholdFn` (`count01 (lexThreshold n s) (thresholdFn n t) = fCount t 0 s`),
     and the full inductive **Main Theorem** (`amanoT05_main_theorem`): for every `n : Nat`,
     monotone `g : BoolFn n` with `zeroCount g = s`, and integer threshold `t : Int`,
     `count01 g (thresholdFn n t) <= count01 (lexThreshold n s) (thresholdFn n t)` and
     `hammingDist g (thresholdFn n t) <= hammingDist (lexThreshold n s) (thresholdFn n t)`.
4. **Fair Dictator / Majority Specialization (BBL98 / AM02, Pure-`Nat` Binomial Counting):**
   - Pure-`Nat` Pascal binomial coefficient `natChoose`, exact popcount-layer cardinality
     `popcountEqCount_eq_natChoose`, fairness of odd Majority (`zeroCount_majorityFn_odd`),
     identification `lexThreshold (n + 1) (2 ^ n) = dictatorFn (n + 1) 0`, and exact distance
     `hammingDist (dictatorFn (2 * k + 1) j) (majorityFn (2 * k + 1)) = 2 ^ (2 * k) - natChoose (2 * k) k`
     for every coordinate `j : Fin (2 * k + 1)`, yielding `corollary_fair_monotone_majority_distance`
     and the integer-scaled correlation lower bound `2 * natChoose (2 * k) k <= agree - disagree`.
5. **Negative Controls, Boundary Witnesses, and Unified Atlas (`AmanoT05Atlas`, `amanoT05_atlas`):**
   - Explicit non-monotone counterexamples (`n = 3` anti-majority and `n = 4` parity) refuting the
     Main Theorem without monotonicity, fair-dictator restriction witness hitting `s = 2 ^ n`,
     concrete `n = 1` tie vs. `n = 3` strict gap witnesses, and the unified zero-assumption atlas
     `amanoT05_atlas : AmanoT05Atlas`.
-/

set_option autoImplicit false

namespace PNP.AmanoT05MonotoneThresholdDistanceAtlas

open PNP.AmanoT05BinaryPopcountIntervalCore

/-! ## Section 1: Boolean Cube `{0, 1}^n`, Binary Integer Encoding `N(x)`, and Hamming Weight -/

/-- A point of the `n`-dimensional Boolean cube `{0, 1}^n`. -/
abbrev Cube (n : Nat) : Type := Fin n -> Bool

/-- A Boolean function `g : {0, 1}^n -> {0, 1}`. -/
abbrev BoolFn (n : Nat) : Type := Cube n -> Bool

/-- Prepend a leading bit `b` (most significant bit, index `0`) to a cube point `x : Cube n`. -/
def consCube {n : Nat} (b : Bool) (x : Cube n) : Cube (n + 1) :=
  fun i =>
    match i with
    | Fin.mk 0 _ => b
    | Fin.mk (j + 1) hj => x (Fin.mk j (Nat.lt_of_succ_lt_succ hj))

/-- First coordinate (most significant bit, index `0`) of `x : Cube (n + 1)`. -/
def headCube {n : Nat} (x : Cube (n + 1)) : Bool :=
  x (Fin.mk 0 (Nat.zero_lt_succ n))

/-- Remaining `n` coordinates of `x : Cube (n + 1)` after dropping coordinate `0`. -/
def tailCube {n : Nat} (x : Cube (n + 1)) : Cube n :=
  fun i => x (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt))

/-- `headCube (consCube b x) = b`. -/
theorem headCube_consCube {n : Nat} (b : Bool) (x : Cube n) :
    headCube (consCube b x) = b := rfl

/-- `tailCube (consCube b x) = x`. -/
theorem tailCube_consCube {n : Nat} (b : Bool) (x : Cube n) :
    tailCube (consCube b x) = x := rfl

/-- Reconstructing a point of `{0, 1}^(n + 1)` from its head bit and tail coordinates. -/
theorem consCube_head_tail {n : Nat} (x : Cube (n + 1)) :
    consCube (headCube x) (tailCube x) = x := by
  funext i
  cases i with
  | mk k hk =>
    cases k with
    | zero => rfl
    | succ j => rfl

/-- `consCube` is injective in both its leading bit and tail cube point. -/
theorem consCube_inj {n : Nat} {b1 b2 : Bool} {x1 x2 : Cube n}
    (h : consCube b1 x1 = consCube b2 x2) : b1 = b2 /\ x1 = x2 := by
  refine And.intro ?_ ?_
  . exact congrArg headCube h
  . exact congrArg tailCube h

/-- Integer `N(x)` whose `n`-bit binary representation is `x` (coordinate `0` most significant). -/
def cubeToNat : {n : Nat} -> Cube n -> Nat
  | 0, _ => 0
  | n + 1, x => (if headCube x then 2 ^ n else 0) + cubeToNat (tailCube x)

/-- Leading `false` leaves `cubeToNat` unchanged: `N(0x) = N(x)`. -/
theorem cubeToNat_cons_false {n : Nat} (x : Cube n) :
    cubeToNat (consCube false x) = cubeToNat x := by
  simp [cubeToNat, headCube_consCube, tailCube_consCube]

/-- Leading `true` shifts `cubeToNat` by `2 ^ n`: `N(1x) = 2 ^ n + N(x)`. -/
theorem cubeToNat_cons_true {n : Nat} (x : Cube n) :
    cubeToNat (consCube true x) = 2 ^ n + cubeToNat x := by
  simp [cubeToNat, headCube_consCube, tailCube_consCube]

/-- Every point `x : Cube n` encodes to an integer strictly less than `2 ^ n`. -/
theorem cubeToNat_lt : forall {n : Nat} (x : Cube n), cubeToNat x < 2 ^ n
  | 0, _ => Nat.zero_lt_one
  | n + 1, x => by
    have htail : cubeToNat (tailCube x) < 2 ^ n := cubeToNat_lt (tailCube x)
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := pow_two_succ_eq_add n
    unfold cubeToNat
    cases headCube x <;> simp <;> omega

/-- Inverse encoding `natToCube n i`: the `n`-bit binary representation of `i % 2 ^ n`. -/
def natToCube : (n : Nat) -> Nat -> Cube n
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, i => consCube (decide ((i / 2 ^ n) % 2 = 1)) (natToCube n (i % 2 ^ n))

/-- For `i < 2 ^ n`, `natToCube (n + 1) i` prepends `false` to `natToCube n i`. -/
theorem natToCube_lt_half {n i : Nat} (hi : i < 2 ^ n) :
    natToCube (n + 1) i = consCube false (natToCube n i) := by
  show consCube (decide ((i / 2 ^ n) % 2 = 1)) (natToCube n (i % 2 ^ n)) =
    consCube false (natToCube n i)
  have hdiv : i / 2 ^ n = 0 := Nat.div_eq_of_lt hi
  have hmod : i % 2 ^ n = i := Nat.mod_eq_of_lt hi
  rw [hdiv, hmod]
  rfl

/-- For `i < 2 ^ n`, `natToCube (n + 1) (2 ^ n + i)` prepends `true` to `natToCube n i`. -/
theorem natToCube_add_half {n i : Nat} (hi : i < 2 ^ n) :
    natToCube (n + 1) (2 ^ n + i) = consCube true (natToCube n i) := by
  show consCube (decide (((2 ^ n + i) / 2 ^ n) % 2 = 1)) (natToCube n ((2 ^ n + i) % 2 ^ n)) =
    consCube true (natToCube n i)
  have hpos : 0 < 2 ^ n := pow_two_pos n
  have hdiv : (2 ^ n + i) / 2 ^ n = 1 := by
    rw [Nat.add_comm, Nat.add_div_right i hpos, Nat.div_eq_of_lt hi]
  have hmod : (2 ^ n + i) % 2 ^ n = i := by
    rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  rw [hdiv, hmod]
  rfl

/-- Right inverse: `cubeToNat (natToCube n i) = i` for all `i < 2 ^ n`. -/
theorem cubeToNat_natToCube (n : Nat) :
    forall i : Nat, i < 2 ^ n -> cubeToNat (natToCube n i) = i := by
  induction n with
  | zero =>
    intro i hi
    simp only [Nat.pow_zero] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  | succ n ih =>
    intro i hi
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := pow_two_succ_eq_add n
    by_cases hlt : i < 2 ^ n
    . rw [natToCube_lt_half hlt, cubeToNat_cons_false, ih i hlt]
    . have hsub : i - 2 ^ n < 2 ^ n := by omega
      have heq : i = 2 ^ n + (i - 2 ^ n) := by omega
      conv => lhs; rw [heq]
      rw [natToCube_add_half hsub, cubeToNat_cons_true, ih (i - 2 ^ n) hsub]
      omega

/-- Left inverse: `natToCube n (cubeToNat x) = x` for every `x : Cube n`. -/
theorem natToCube_cubeToNat : forall {n : Nat} (x : Cube n), natToCube n (cubeToNat x) = x
  | 0, x => by
    funext i
    exact Fin.elim0 i
  | n + 1, x => by
    have htail : cubeToNat (tailCube x) < 2 ^ n := cubeToNat_lt (tailCube x)
    have hih : natToCube n (cubeToNat (tailCube x)) = tailCube x := natToCube_cubeToNat (tailCube x)
    have hrec : consCube (headCube x) (tailCube x) = x := consCube_head_tail x
    cases hb : headCube x
    . have hval : cubeToNat x = cubeToNat (tailCube x) := by
        conv => lhs; rw [<- hrec, hb]
        exact cubeToNat_cons_false (tailCube x)
      rw [hval, natToCube_lt_half htail, hih, <- hb, hrec]
    . have hval : cubeToNat x = 2 ^ n + cubeToNat (tailCube x) := by
        conv => lhs; rw [<- hrec, hb]
        exact cubeToNat_cons_true (tailCube x)
      rw [hval, natToCube_add_half htail, hih, <- hb, hrec]

/-- `cubeToNat` is injective on `Cube n`. -/
theorem cubeToNat_inj {n : Nat} {x y : Cube n} (h : cubeToNat x = cubeToNat y) : x = y := by
  have hx := natToCube_cubeToNat x
  have hy := natToCube_cubeToNat y
  rw [h] at hx
  rw [<- hx, hy]

/-- Computable decidable equality on `Cube n` via injectivity of `cubeToNat`. -/
def decEqCube {n : Nat} (x y : Cube n) : Decidable (x = y) :=
  if h : cubeToNat x = cubeToNat y then isTrue (cubeToNat_inj h)
  else isFalse (fun heq => h (congrArg cubeToNat heq))

/-- Hamming weight `|{i : x i = true}|` of a cube point `x : Cube n`. -/
def hammingWeight : {n : Nat} -> Cube n -> Nat
  | 0, _ => 0
  | _ + 1, x => (if headCube x then 1 else 0) + hammingWeight (tailCube x)

/-- Leading `false` leaves `hammingWeight` unchanged. -/
theorem hammingWeight_cons_false {n : Nat} (x : Cube n) :
    hammingWeight (consCube false x) = hammingWeight x := by
  simp [hammingWeight, headCube_consCube, tailCube_consCube]

/-- Leading `true` increments `hammingWeight` by `1`. -/
theorem hammingWeight_cons_true {n : Nat} (x : Cube n) :
    hammingWeight (consCube true x) = 1 + hammingWeight x := by
  simp [hammingWeight, headCube_consCube, tailCube_consCube]

/-- `hammingWeight x` equals `(List.finRange n).countP (fun i => x i)`. -/
theorem hammingWeight_eq_countP :
    forall {n : Nat} (x : Cube n), hammingWeight x = (List.finRange n).countP (fun i => x i)
  | 0, _ => rfl
  | n + 1, x => by
    rw [List.finRange_succ, List.countP_cons, List.countP_map]
    have hih := hammingWeight_eq_countP (tailCube x)
    have hcomp :
        Function.comp (fun i : Fin (n + 1) => x i) Fin.succ = (fun i : Fin n => tailCube x i) := by
      funext i
      rfl
    rw [hcomp, <- hih]
    show (if headCube x then 1 else 0) + hammingWeight (tailCube x) =
      hammingWeight (tailCube x) + if x (Fin.mk 0 (Nat.zero_lt_succ n)) then 1 else 0
    unfold headCube
    omega

/-- Exact agreement between cube Hamming weight and binary popcount:
`hammingWeight x = popcount (cubeToNat x)`. -/
theorem hammingWeight_eq_popcount :
    forall {n : Nat} (x : Cube n), hammingWeight x = popcount (cubeToNat x)
  | 0, _ => rfl
  | n + 1, x => by
    have htail : cubeToNat (tailCube x) < 2 ^ n := cubeToNat_lt (tailCube x)
    have hih := hammingWeight_eq_popcount (tailCube x)
    have hrec : consCube (headCube x) (tailCube x) = x := consCube_head_tail x
    cases hb : headCube x
    . rw [<- hrec, hb, hammingWeight_cons_false, cubeToNat_cons_false, hih]
    . rw [<- hrec, hb, hammingWeight_cons_true, cubeToNat_cons_true,
        popcount_add_pow_two n (cubeToNat (tailCube x)) htail, hih]

/-- Hamming weight of `x : Cube n` is at most `n`. -/
theorem hammingWeight_le {n : Nat} (x : Cube n) : hammingWeight x <= n := by
  rw [hammingWeight_eq_popcount]
  exact popcount_le_of_lt_pow_two (cubeToNat_lt x)

/-! ## Section 2: Cube Enumeration, Counting, Hamming Identity, and Coordinate-Swap Symmetry -/

/-- Complete enumeration of `{0, 1}^n` in ascending `cubeToNat` order `0, 1, ..., 2 ^ n - 1`. -/
def allCubes : (n : Nat) -> List (Cube n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allCubes n).map (consCube false) ++ (allCubes n).map (consCube true)

/-- Number of cube points `x : Cube n` satisfying Boolean predicate `P`. -/
def cubeCount {n : Nat} (P : Cube n -> Bool) : Nat :=
  (allCubes n).countP P

/-- First-coordinate splitting law for `cubeCount`. -/
theorem cubeCount_succ {n : Nat} (P : Cube (n + 1) -> Bool) :
    cubeCount P =
      cubeCount (fun x => P (consCube false x)) + cubeCount (fun x => P (consCube true x)) := by
  show ((allCubes n).map (consCube false) ++ (allCubes n).map (consCube true)).countP P =
    (allCubes n).countP (fun x => P (consCube false x)) +
    (allCubes n).countP (fun x => P (consCube true x))
  rw [List.countP_append, List.countP_map, List.countP_map]
  rfl

/-- Exact correspondence between `cubeCount P` and `sumRange` over `i in [0, 2 ^ n)` via
`natToCube n i`. -/
theorem cubeCount_eq_sumRange :
    forall {n : Nat} (P : Cube n -> Bool),
      cubeCount P = sumRange (fun i => if P (natToCube n i) then 1 else 0) 0 (2 ^ n)
  | 0, P => by
    unfold cubeCount allCubes sumRange
    simp only [Nat.pow_zero, List.countP_cons, List.countP_nil, Nat.zero_add]
    have h0 : (fun i : Fin 0 => Fin.elim0 i) = natToCube 0 0 := rfl
    rw [h0]
    cases P (natToCube 0 0) <;> rfl
  | n + 1, P => by
    rw [cubeCount_succ, cubeCount_eq_sumRange, cubeCount_eq_sumRange]
    rw [pow_two_succ_eq_add, sumRange_add]
    have h1 :
        sumRange (fun i => if P (consCube false (natToCube n i)) then 1 else 0) 0 (2 ^ n) =
          sumRange (fun i => if P (natToCube (n + 1) i) then 1 else 0) 0 (2 ^ n) := by
      apply sumRange_congr
      intro j hj
      simp only [Nat.zero_add]
      rw [natToCube_lt_half hj]
    have h2 :
        sumRange (fun i => if P (consCube true (natToCube n i)) then 1 else 0) 0 (2 ^ n) =
          sumRange (fun i => if P (natToCube (n + 1) i) then 1 else 0) (0 + 2 ^ n) (2 ^ n) := by
      apply sumRange_congr
      intro j hj
      simp only [Nat.zero_add]
      rw [natToCube_add_half hj]
    rw [h1, h2]

/-- Extensionality for `cubeCount`. -/
theorem cubeCount_congr {n : Nat} {P Q : Cube n -> Bool} (h : forall x, P x = Q x) :
    cubeCount P = cubeCount Q := by
  rw [cubeCount_eq_sumRange, cubeCount_eq_sumRange]
  apply sumRange_congr
  intro j _
  rw [h (natToCube n (0 + j))]

/-- Monotonicity for `cubeCount`. -/
theorem cubeCount_le {n : Nat} {P Q : Cube n -> Bool}
    (h : forall x, P x = true -> Q x = true) : cubeCount P <= cubeCount Q := by
  rw [cubeCount_eq_sumRange, cubeCount_eq_sumRange]
  apply sumRange_le
  intro j _
  cases hp : P (natToCube n (0 + j))
  . simp
  . have hq := h (natToCube n (0 + j)) hp
    rw [hq]
    exact Nat.le_refl 1

/-- Complement partition: `cubeCount P + cubeCount (fun x => !P x) = 2 ^ n`. -/
theorem cubeCount_add_neg {n : Nat} (P : Cube n -> Bool) :
    cubeCount P + cubeCount (fun x => !P x) = 2 ^ n := by
  rw [cubeCount_eq_sumRange, cubeCount_eq_sumRange, sumRange_add_pointwise]
  have h1 :
      sumRange
          (fun i => (if P (natToCube n i) then 1 else 0) + (if (!P (natToCube n i)) then 1 else 0))
          0 (2 ^ n) =
        sumRange (fun _ => 1) 0 (2 ^ n) := by
    apply sumRange_congr
    intro j _
    cases P (natToCube n (0 + j)) <;> rfl
  rw [h1, sumRange_const_one]

/-- Disjoint union additivity for `cubeCount`. -/
theorem cubeCount_disjoint_or {n : Nat} (P Q : Cube n -> Bool)
    (hd : forall x, P x = true -> Q x = false) :
    cubeCount (fun x => P x || Q x) = cubeCount P + cubeCount Q := by
  rw [cubeCount_eq_sumRange, cubeCount_eq_sumRange, cubeCount_eq_sumRange, sumRange_add_pointwise]
  apply sumRange_congr
  intro j _
  cases hp : P (natToCube n (0 + j))
  . cases Q (natToCube n (0 + j)) <;> rfl
  . have hq := hd (natToCube n (0 + j)) hp
    rw [hq]
    rfl

/-- Number of zeros of `g : BoolFn n` (paper notation `#_0(g)`). -/
def zeroCount {n : Nat} (g : BoolFn n) : Nat :=
  cubeCount (fun x => !g x)

/-- Number of ones of `g : BoolFn n` (paper notation `#_1(g)`). -/
def oneCount {n : Nat} (g : BoolFn n) : Nat :=
  cubeCount g

/-- Joint value-pair count `#_{ab}(g, h)`: number of `x : Cube n` with `g x = a` and `h x = b`. -/
def countPair {n : Nat} (a b : Bool) (g h : BoolFn n) : Nat :=
  cubeCount (fun x => (g x == a) && (h x == b))

/-- Number of points `x : Cube n` with `g x = false` and `h x = true` (paper `#_{01}(g, h)`). -/
def count01 {n : Nat} (g h : BoolFn n) : Nat :=
  countPair false true g h

/-- Number of points `x : Cube n` with `g x = true` and `h x = false` (paper `#_{10}(g, h)`). -/
def count10 {n : Nat} (g h : BoolFn n) : Nat :=
  countPair true false g h

/-- Hamming distance `d(g, h)`: number of points `x : Cube n` where `g x != h x`. -/
def hammingDist {n : Nat} (g h : BoolFn n) : Nat :=
  cubeCount (fun x => g x != h x)

/-- Number of points `x : Cube n` where `g x == h x`. -/
def agreeCount {n : Nat} (g h : BoolFn n) : Nat :=
  cubeCount (fun x => g x == h x)

/-- `zeroCount g + oneCount g = 2 ^ n`. -/
theorem zeroCount_add_oneCount {n : Nat} (g : BoolFn n) :
    zeroCount g + oneCount g = 2 ^ n := by
  have h := cubeCount_add_neg g
  unfold zeroCount oneCount
  omega

/-- Every `g : BoolFn n` satisfies `zeroCount g <= 2 ^ n`. -/
theorem zeroCount_le {n : Nat} (g : BoolFn n) : zeroCount g <= 2 ^ n := by
  have h := zeroCount_add_oneCount g
  omega

/-- `hammingDist g h + agreeCount g h = 2 ^ n`. -/
theorem hammingDist_add_agreeCount {n : Nat} (g h : BoolFn n) :
    hammingDist g h + agreeCount g h = 2 ^ n := by
  have hneg := cubeCount_add_neg (fun x => g x != h x)
  have hcongr :
      cubeCount (fun x => !(g x != h x)) = agreeCount g h := by
    apply cubeCount_congr
    intro x
    cases g x <;> cases h x <;> rfl
  unfold hammingDist
  rw [hcongr] at hneg
  exact hneg

/-- `hammingDist g h = count01 g h + count10 g h`. -/
theorem hammingDist_eq_count01_add_count10 {n : Nat} (g h : BoolFn n) :
    hammingDist g h = count01 g h + count10 g h := by
  have hor :=
    cubeCount_disjoint_or
      (fun x => (g x == false) && (h x == true))
      (fun x => (g x == true) && (h x == false))
      (fun x hx => by cases hg : g x <;> cases hh : h x <;> simp_all)
  have hcongr :
      hammingDist g h =
        cubeCount (fun x =>
          ((g x == false) && (h x == true)) || ((g x == true) && (h x == false))) := by
    apply cubeCount_congr
    intro x
    cases g x <;> cases h x <;> rfl
  rw [hcongr, hor]
  rfl

/-- `zeroCount g = countPair false false g h + count01 g h`. -/
theorem zeroCount_eq_count00_add_count01 {n : Nat} (g h : BoolFn n) :
    zeroCount g = countPair false false g h + count01 g h := by
  have hor :=
    cubeCount_disjoint_or
      (fun x => (g x == false) && (h x == false))
      (fun x => (g x == false) && (h x == true))
      (fun x hx => by cases hg : g x <;> cases hh : h x <;> simp_all)
  have hcongr :
      zeroCount g =
        cubeCount (fun x =>
          ((g x == false) && (h x == false)) || ((g x == false) && (h x == true))) := by
    apply cubeCount_congr
    intro x
    cases g x <;> cases h x <;> rfl
  rw [hcongr, hor]
  rfl

/-- `zeroCount h = countPair false false g h + count10 g h`. -/
theorem zeroCount_right_eq_count00_add_count10 {n : Nat} (g h : BoolFn n) :
    zeroCount h = countPair false false g h + count10 g h := by
  have hor :=
    cubeCount_disjoint_or
      (fun x => (g x == false) && (h x == false))
      (fun x => (g x == true) && (h x == false))
      (fun x hx => by cases hg : g x <;> cases hh : h x <;> simp_all)
  have hcongr :
      zeroCount h =
        cubeCount (fun x =>
          ((g x == false) && (h x == false)) || ((g x == true) && (h x == false))) := by
    apply cubeCount_congr
    intro x
    cases g x <;> cases h x <;> rfl
  rw [hcongr, hor]
  rfl

/-- Exact Hamming distance identity in `Nat` (addition form of paper p. 12):
`hammingDist g h + zeroCount g = zeroCount h + 2 * count01 g h`. -/
theorem hammingDist_add_zeroCount {n : Nat} (g h : BoolFn n) :
    hammingDist g h + zeroCount g = zeroCount h + 2 * count01 g h := by
  have h1 := hammingDist_eq_count01_add_count10 g h
  have h2 := zeroCount_eq_count00_add_count01 g h
  have h3 := zeroCount_right_eq_count00_add_count10 g h
  omega

/-- Exact Hamming distance identity in `Int` (verbatim paper p. 12):
`d(g, h) = zeroCount h - zeroCount g + 2 * count01 g h`. -/
theorem hammingDist_int_eq {n : Nat} (g h : BoolFn n) :
    (hammingDist g h : Int) = (zeroCount h : Int) - (zeroCount g : Int) + 2 * (count01 g h : Int) := by
  have hnat := hammingDist_add_zeroCount g h
  omega

/-- Equivalence of maximizing `hammingDist g h` and maximizing `count01 g h` when `zeroCount g`
is fixed (paper p. 12). -/
theorem hammingDist_le_iff_count01_le {n : Nat} {g1 g2 h : BoolFn n}
    (hzero : zeroCount g1 = zeroCount g2) :
    hammingDist g1 h <= hammingDist g2 h <-> count01 g1 h <= count01 g2 h := by
  have h1 := hammingDist_add_zeroCount g1 h
  have h2 := hammingDist_add_zeroCount g2 h
  omega

/-! ### Self-Contained Finite-Involution Counting Invariance & Coordinate Swaps -/

private def removeFirst {alpha : Type} (dec : forall x y : alpha, Decidable (x = y))
    (a : alpha) : List alpha -> List alpha
  | [] => []
  | b :: bs =>
    match dec a b with
    | isTrue _ => bs
    | isFalse _ => b :: removeFirst dec a bs

private theorem removeFirst_length_of_mem {alpha : Type}
    (dec : forall x y : alpha, Decidable (x = y)) (a : alpha) :
    forall L : List alpha, Membership.mem L a -> (removeFirst dec a L).length + 1 = L.length
  | [], h => nomatch h
  | b :: bs, h => by
    unfold removeFirst
    cases hdec : dec a b with
    | isTrue _ => simp
    | isFalse hne =>
      cases List.mem_cons.mp h with
      | inl heq => exact absurd heq hne
      | inr hmem =>
        simp only [List.length_cons]
        have ih := removeFirst_length_of_mem dec a bs hmem
        omega

private theorem mem_removeFirst_of_ne {alpha : Type}
    (dec : forall x y : alpha, Decidable (x = y)) {a x : alpha} (hne : Not (x = a)) :
    forall L : List alpha, Membership.mem L x -> Membership.mem (removeFirst dec a L) x
  | [], h => nomatch h
  | b :: bs, h => by
    unfold removeFirst
    cases hdec : dec a b with
    | isTrue hab =>
      subst hab
      cases List.mem_cons.mp h with
      | inl hxa => exact absurd hxa hne
      | inr hmem => exact hmem
    | isFalse _ =>
      cases List.mem_cons.mp h with
      | inl hxb =>
        subst hxb
        exact List.mem_cons_self
      | inr hmem =>
        exact List.mem_cons_of_mem b (mem_removeFirst_of_ne dec hne bs hmem)

private theorem nodup_length_le_of_subset {alpha : Type}
    (dec : forall x y : alpha, Decidable (x = y)) :
    forall L1 L2 : List alpha, L1.Nodup ->
      (forall x : alpha, Membership.mem L1 x -> Membership.mem L2 x) ->
      L1.length <= L2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, L2, hnd, hsub => by
    have hcons := List.nodup_cons.mp hnd
    have ha2 : Membership.mem L2 a := hsub a List.mem_cons_self
    have hlen := removeFirst_length_of_mem dec a L2 ha2
    have hsub' : forall x : alpha, Membership.mem as x ->
        Membership.mem (removeFirst dec a L2) x := by
      intro x hx
      have hne : Not (x = a) := fun hxa => hcons.1 (Eq.mp (congrArg (Membership.mem as) hxa) hx)
      exact mem_removeFirst_of_ne dec hne L2 (hsub x (List.mem_cons_of_mem a hx))
    have hih := nodup_length_le_of_subset dec as (removeFirst dec a L2) hcons.2 hsub'
    simp only [List.length_cons]
    omega

private theorem countP_eq_length_filter_aux {alpha : Type} (p : alpha -> Bool) :
    forall L : List alpha, L.countP p = (L.filter p).length
  | [] => rfl
  | a :: as => by
    simp only [List.countP_cons, List.filter_cons]
    cases p a <;> simp [countP_eq_length_filter_aux p as]

private theorem nodup_filter_aux {alpha : Type} (p : alpha -> Bool) :
    forall L : List alpha, L.Nodup -> (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
    have hcons := List.nodup_cons.mp hnd
    have hih := nodup_filter_aux p as hcons.2
    simp only [List.filter_cons]
    cases p a
    . exact hih
    . simp only [ite_true, List.nodup_cons]
      refine And.intro ?_ hih
      intro hmem
      exact hcons.1 (List.mem_filter.mp hmem).1

private theorem nodup_map_of_inj_aux {alpha beta : Type} {f : alpha -> beta}
    (hinj : forall a b, f a = f b -> a = b) :
    forall L : List alpha, L.Nodup -> (L.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
    have hcons := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine And.intro ?_ (nodup_map_of_inj_aux hinj as hcons.2)
    intro hmem
    cases List.mem_map.mp hmem with
    | intro x hx =>
      have hxa : x = a := hinj x a hx.2
      subst hxa
      exact hcons.1 hx.1

private theorem countP_involution {alpha : Type}
    (dec : forall x y : alpha, Decidable (x = y))
    (L : List alpha) (hnd : L.Nodup) (hfull : forall x : alpha, Membership.mem L x)
    (f : alpha -> alpha) (hinv : forall x : alpha, f (f x) = x) (p : alpha -> Bool) :
    L.countP (fun x => p (f x)) = L.countP p := by
  have hinj : forall a b : alpha, f a = f b -> a = b := by
    intro a b h
    have h1 := congrArg f h
    rw [hinv a, hinv b] at h1
    exact h1
  have hmap_nd : (L.map f).Nodup := nodup_map_of_inj_aux hinj L hnd
  have hmap_mem : forall x : alpha, Membership.mem (L.map f) x := by
    intro x
    exact List.mem_map.mpr (Exists.intro (f x) (And.intro (hfull (f x)) (hinv x)))
  have h1 : L.countP (fun x => p (f x)) = (L.map f).countP p := by
    rw [List.countP_map]
    rfl
  rw [h1, countP_eq_length_filter_aux, countP_eq_length_filter_aux]
  have hf1 : ((L.map f).filter p).Nodup := nodup_filter_aux p (L.map f) hmap_nd
  have hf2 : (L.filter p).Nodup := nodup_filter_aux p L hnd
  have hle1 : ((L.map f).filter p).length <= (L.filter p).length := by
    apply nodup_length_le_of_subset dec _ _ hf1
    intro x hx
    exact List.mem_filter.mpr (And.intro (hfull x) (List.mem_filter.mp hx).2)
  have hle2 : (L.filter p).length <= ((L.map f).filter p).length := by
    apply nodup_length_le_of_subset dec _ _ hf2
    intro x hx
    exact List.mem_filter.mpr (And.intro (hmap_mem x) (List.mem_filter.mp hx).2)
  omega

private theorem nodup_finRange_aux (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine And.intro ?_ (nodup_map_of_inj_aux (fun _ _ h => Fin.succ_inj.mp h) (List.finRange n) ih)
    intro hmem
    cases List.mem_map.mp hmem with
    | intro x hx =>
      have hval := congrArg Fin.val hx.2
      simp only [Fin.val_succ, Fin.val_zero] at hval
      omega

private theorem mem_finRange_aux : forall {n : Nat} (i : Fin n), Membership.mem (List.finRange n) i
  | 0, i => Fin.elim0 i
  | n + 1, Fin.mk 0 _ => by
    rw [List.finRange_succ]
    exact List.mem_cons_self
  | n + 1, Fin.mk (k + 1) hk => by
    rw [List.finRange_succ]
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr
      (Exists.intro (Fin.mk k (Nat.lt_of_succ_lt_succ hk))
        (And.intro (mem_finRange_aux (Fin.mk k (Nat.lt_of_succ_lt_succ hk))) rfl))

private theorem allCubes_nodup : forall n : Nat, (allCubes n).Nodup
  | 0 => by
    unfold allCubes
    rw [List.nodup_cons]
    exact And.intro (by intro h; cases h) List.nodup_nil
  | n + 1 => by
    have hih := allCubes_nodup n
    have hnd0 : ((allCubes n).map (consCube false)).Nodup :=
      nodup_map_of_inj_aux (fun _ _ h => (consCube_inj h).2) (allCubes n) hih
    have hnd1 : ((allCubes n).map (consCube true)).Nodup :=
      nodup_map_of_inj_aux (fun _ _ h => (consCube_inj h).2) (allCubes n) hih
    unfold allCubes
    rw [List.nodup_append]
    refine And.intro hnd0 (And.intro hnd1 ?_)
    intro x hx0 y hy1 hxy
    subst hxy
    cases List.mem_map.mp hx0 with
    | intro u hu =>
      cases List.mem_map.mp hy1 with
      | intro v hv =>
        have hfalse : headCube x = false := by
          rw [<- hu.2]
          rfl
        have htrue : headCube x = true := by
          rw [<- hv.2]
          rfl
        rw [hfalse] at htrue
        cases htrue

private theorem mem_allCubes : forall {n : Nat} (x : Cube n), Membership.mem (allCubes n) x
  | 0, x => by
    have h : x = fun i => Fin.elim0 i := by
      funext i
      exact Fin.elim0 i
    subst h
    unfold allCubes
    exact List.mem_cons_self
  | n + 1, x => by
    have hrec : consCube (headCube x) (tailCube x) = x := consCube_head_tail x
    have htail : Membership.mem (allCubes n) (tailCube x) := mem_allCubes (tailCube x)
    unfold allCubes
    rw [List.mem_append]
    cases hb : headCube x
    . apply Or.inl
      exact List.mem_map.mpr (Exists.intro (tailCube x) (And.intro htail (by rw [<- hb, hrec])))
    . apply Or.inr
      exact List.mem_map.mpr (Exists.intro (tailCube x) (And.intro htail (by rw [<- hb, hrec])))

/-- Transposition on `Fin n` swapping indices `i` and `j`. -/
def swapFin {n : Nat} (i j k : Fin n) : Fin n :=
  if k = i then j else if k = j then i else k

/-- `swapFin i j` is an involution on `Fin n`. -/
theorem swapFin_involutive {n : Nat} (i j k : Fin n) : swapFin i j (swapFin i j k) = k := by
  unfold swapFin
  by_cases hki : k = i
  . subst hki
    by_cases hij : k = j
    . subst hij; simp
    . simp [Ne.symm hij]
  . by_cases hkj : k = j
    . subst hkj
      simp [hki]
    . simp [hki, hkj]

/-- Coordinate-swap involution on `Cube n` exchanging coordinates `i` and `j`. -/
def swapCoord {n : Nat} (i j : Fin n) (x : Cube n) : Cube n :=
  fun k => x (swapFin i j k)

/-- `swapCoord i j` is an involution on `Cube n`. -/
theorem swapCoord_involutive {n : Nat} (i j : Fin n) (x : Cube n) :
    swapCoord i j (swapCoord i j x) = x := by
  funext k
  unfold swapCoord
  rw [swapFin_involutive]

/-- Swapping two coordinates preserves `hammingWeight`. -/
theorem hammingWeight_swapCoord {n : Nat} (i j : Fin n) (x : Cube n) :
    hammingWeight (swapCoord i j x) = hammingWeight x := by
  rw [hammingWeight_eq_countP, hammingWeight_eq_countP]
  exact countP_involution decEq (List.finRange n) (nodup_finRange_aux n) mem_finRange_aux
    (swapFin i j) (swapFin_involutive i j) x

/-- Swapping two coordinates preserves `cubeCount`. -/
theorem cubeCount_swapCoord {n : Nat} (i j : Fin n) (P : Cube n -> Bool) :
    cubeCount (fun x => P (swapCoord i j x)) = cubeCount P :=
  countP_involution decEqCube (allCubes n) (allCubes_nodup n) mem_allCubes
    (swapCoord i j) (swapCoord_involutive i j) P

/-! ## Section 3: Monotonicity, `T_t`, `p_s` on `0 <= s <= 2 ^ n`, and Main Theorem -/

/-- Pointwise coordinate order `x <= y` on `{0, 1}^n`: `x i = true -> y i = true` for all `i`. -/
def CubeLe {n : Nat} (x y : Cube n) : Prop :=
  forall i : Fin n, x i = true -> y i = true

/-- A Boolean function `g : BoolFn n` is monotone iff `CubeLe x y -> g x = true -> g y = true`. -/
def IsMonotone {n : Nat} (g : BoolFn n) : Prop :=
  forall x y : Cube n, CubeLe x y -> g x = true -> g y = true

/-- `CubeLe` is preserved under `consCube` for ordered leading bits. -/
theorem cubeLe_cons {n : Nat} {b1 b2 : Bool} {x y : Cube n}
    (hb : b1 = true -> b2 = true) (hxy : CubeLe x y) :
    CubeLe (consCube b1 x) (consCube b2 y) := by
  intro i hi
  cases i with
  | mk k hk =>
    cases k with
    | zero => exact hb hi
    | succ j => exact hxy (Fin.mk j (Nat.lt_of_succ_lt_succ hk)) hi

/-- Pointwise order `CubeLe x y` implies `cubeToNat x <= cubeToNat y`. -/
theorem cubeToNat_mono :
    forall {n : Nat} {x y : Cube n}, CubeLe x y -> cubeToNat x <= cubeToNat y
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, x, y, hle => by
    have htail : cubeToNat (tailCube x) <= cubeToNat (tailCube y) :=
      cubeToNat_mono (fun i hi => hle (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)) hi)
    have hhead : headCube x = true -> headCube y = true :=
      hle (Fin.mk 0 (Nat.zero_lt_succ n))
    have hpos : 0 < 2 ^ n := pow_two_pos n
    unfold cubeToNat
    cases hx : headCube x
    . cases hy : headCube y <;> simp <;> omega
    . have hy := hhead hx
      rw [hy]
      simp
      omega

/-- Pointwise order `CubeLe x y` implies `hammingWeight x <= hammingWeight y`. -/
theorem hammingWeight_mono :
    forall {n : Nat} {x y : Cube n}, CubeLe x y -> hammingWeight x <= hammingWeight y
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, x, y, hle => by
    have htail : hammingWeight (tailCube x) <= hammingWeight (tailCube y) :=
      hammingWeight_mono (fun i hi => hle (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)) hi)
    have hhead : headCube x = true -> headCube y = true :=
      hle (Fin.mk 0 (Nat.zero_lt_succ n))
    unfold hammingWeight
    cases hx : headCube x
    . cases hy : headCube y <;> simp <;> omega
    . have hy := hhead hx
      rw [hy]
      simp
      omega

/-- The `t`-threshold function `T_t` on `{0, 1}^n`: `T_t(x) = true` iff `t <= hammingWeight x`,
allowing any integer threshold `t : Int` (paper p. 12). -/
def thresholdFn (n : Nat) (t : Int) : BoolFn n :=
  fun x => decide (t <= (hammingWeight x : Int))

/-- Every threshold function `T_t` is monotone. -/
theorem thresholdFn_mono (n : Nat) (t : Int) : IsMonotone (thresholdFn n t) := by
  intro x y hle hx
  unfold thresholdFn at hx
  unfold thresholdFn
  have hxt : t <= (hammingWeight x : Int) := of_decide_eq_true hx
  have hwt : hammingWeight x <= hammingWeight y := hammingWeight_mono hle
  exact decide_eq_true (by omega)

/-- For `t <= 0`, `thresholdFn n t` is the constant `true` function on `{0, 1}^n` (paper p. 12). -/
theorem thresholdFn_le_zero {n : Nat} {t : Int} (ht : t <= 0) (x : Cube n) :
    thresholdFn n t x = true := by
  unfold thresholdFn
  exact decide_eq_true (by omega)

/-- `thresholdFn` is invariant under coordinate swaps. -/
theorem thresholdFn_swapCoord {n : Nat} (t : Int) (i j : Fin n) (x : Cube n) :
    thresholdFn n t (swapCoord i j x) = thresholdFn n t x := by
  unfold thresholdFn
  rw [hammingWeight_swapCoord]

/-- Lexicographic threshold function `p_s` on `{0, 1}^n`: `p_s(x) = false` iff `N(x) < s`
(defined for all `s : Nat`, in particular inclusive `0 <= s <= 2 ^ n` with `p_{2^n} = const false`). -/
def lexThreshold (n s : Nat) : BoolFn n :=
  fun x => decide (s <= cubeToNat x)

/-- Exact paper specification: `lexThreshold n s x = false <-> cubeToNat x < s`. -/
theorem lexThreshold_eq_false_iff (n s : Nat) (x : Cube n) :
    lexThreshold n s x = false <-> cubeToNat x < s := by
  unfold lexThreshold
  constructor
  . intro h
    have hnot : Not (s <= cubeToNat x) := of_decide_eq_false h
    omega
  . intro h
    exact decide_eq_false (by omega)

/-- Every lexicographic threshold function `p_s` is monotone (for all `s : Nat`). -/
theorem lexThreshold_mono (n s : Nat) : IsMonotone (lexThreshold n s) := by
  intro x y hle hx
  unfold lexThreshold at hx
  unfold lexThreshold
  have hsx : s <= cubeToNat x := of_decide_eq_true hx
  have hxy : cubeToNat x <= cubeToNat y := cubeToNat_mono hle
  exact decide_eq_true (Nat.le_trans hsx hxy)

/-- At the upper boundary `s = 2 ^ n`, `lexThreshold n (2 ^ n)` is identically `false`. -/
theorem lexThreshold_full_eq_false (n : Nat) (x : Cube n) :
    lexThreshold n (2 ^ n) x = false :=
  (lexThreshold_eq_false_iff n (2 ^ n) x).mpr (cubeToNat_lt x)

/-- For inclusive `0 <= s <= 2 ^ n`, `zeroCount (lexThreshold n s) = s`. -/
theorem zeroCount_lexThreshold {n s : Nat} (hs : s <= 2 ^ n) :
    zeroCount (lexThreshold n s) = s := by
  unfold zeroCount
  rw [cubeCount_eq_sumRange]
  have hsplit : 2 ^ n = s + (2 ^ n - s) := by omega
  rw [hsplit, sumRange_add]
  have hlo :
      sumRange (fun i => if !lexThreshold n s (natToCube n i) then 1 else 0) 0 s =
        sumRange (fun _ => 1) 0 s := by
    apply sumRange_congr
    intro j hj
    have hlt : 0 + j < 2 ^ n := by omega
    have hval := cubeToNat_natToCube n (0 + j) hlt
    have hf : lexThreshold n s (natToCube n (0 + j)) = false :=
      (lexThreshold_eq_false_iff n s _).mpr (by omega)
    rw [hf]
    rfl
  have hhi :
      sumRange (fun i => if !lexThreshold n s (natToCube n i) then 1 else 0) (0 + s) (2 ^ n - s) =
        sumRange (fun _ => 0) (0 + s) (2 ^ n - s) := by
    apply sumRange_congr
    intro j hj
    have hlt : 0 + s + j < 2 ^ n := by omega
    have hval := cubeToNat_natToCube n (0 + s + j) hlt
    have ht : lexThreshold n s (natToCube n (0 + s + j)) = true := by
      unfold lexThreshold
      exact decide_eq_true (by omega)
    rw [ht]
    rfl
  have hzero : forall l m : Nat, sumRange (fun _ => 0) l m = 0 := by
    intro l m
    induction m with
    | zero => rfl
    | succ m ih => rw [sumRange_succ, ih]
  rw [hlo, sumRange_const_one, hhi, hzero]
  omega

/-- Exact paper identity (p. 12) for inclusive `0 <= s <= 2 ^ n`:
`count01 (lexThreshold n s) (thresholdFn n t) = fCount t 0 s`. -/
theorem count01_lexThreshold_thresholdFn {n s : Nat} (hs : s <= 2 ^ n) (t : Int) :
    count01 (lexThreshold n s) (thresholdFn n t) = fCount t 0 s := by
  unfold count01 countPair
  rw [cubeCount_eq_sumRange]
  have hsplit : 2 ^ n = s + (2 ^ n - s) := by omega
  rw [hsplit, sumRange_add]
  have hlo :
      sumRange
          (fun i =>
            if ((lexThreshold n s (natToCube n i) == false) &&
                (thresholdFn n t (natToCube n i) == true))
            then 1 else 0)
          0 s =
        fCount t 0 s := by
    unfold fCount
    rw [Nat.sub_zero]
    apply sumRange_congr
    intro j hj
    have hlt : 0 + j < 2 ^ n := by omega
    have hval := cubeToNat_natToCube n (0 + j) hlt
    have hf : lexThreshold n s (natToCube n (0 + j)) = false :=
      (lexThreshold_eq_false_iff n s _).mpr (by omega)
    have hwt : hammingWeight (natToCube n (0 + j)) = popcount (0 + j) := by
      rw [hammingWeight_eq_popcount, hval]
    rw [hf]
    unfold thresholdFn popcountGeIndicator
    rw [hwt]
    by_cases hc : t <= (popcount (0 + j) : Int)
    . have hd : decide (t <= (popcount (0 + j) : Int)) = true := decide_eq_true hc
      rw [hd]
      have hite : (if t <= (popcount (0 + j) : Int) then 1 else 0) = 1 := by
        split
        . rfl
        . contradiction
      rw [hite]
      rfl
    . have hd : decide (t <= (popcount (0 + j) : Int)) = false := decide_eq_false hc
      rw [hd]
      have hite : (if t <= (popcount (0 + j) : Int) then 1 else 0) = 0 := by
        split
        . contradiction
        . rfl
      rw [hite]
      rfl
  have hhi :
      sumRange
          (fun i =>
            if ((lexThreshold n s (natToCube n i) == false) &&
                (thresholdFn n t (natToCube n i) == true))
            then 1 else 0)
          (0 + s) (2 ^ n - s) = 0 := by
    have hzero : forall l m : Nat, sumRange (fun _ => 0) l m = 0 := by
      intro l m
      induction m with
      | zero => rfl
      | succ m ih => rw [sumRange_succ, ih]
    have hcongr :
        sumRange
            (fun i =>
              if ((lexThreshold n s (natToCube n i) == false) &&
                  (thresholdFn n t (natToCube n i) == true))
              then 1 else 0)
            (0 + s) (2 ^ n - s) =
          sumRange (fun _ => 0) (0 + s) (2 ^ n - s) := by
      apply sumRange_congr
      intro j hj
      have hlt : 0 + s + j < 2 ^ n := by omega
      have hval := cubeToNat_natToCube n (0 + s + j) hlt
      have ht : lexThreshold n s (natToCube n (0 + s + j)) = true := by
        unfold lexThreshold
        exact decide_eq_true (by omega)
      rw [ht]
      rfl
    rw [hcongr, hzero]
  rw [hlo, hhi]
  omega

/-- First-coordinate restriction `g_b(x) = g(b x)` on `{0, 1}^n` (paper p. 13). -/
def restrictHead {n : Nat} (b : Bool) (g : BoolFn (n + 1)) : BoolFn n :=
  fun x => g (consCube b x)

/-- Restricting the first coordinate preserves monotonicity. -/
theorem restrictHead_mono {n : Nat} {g : BoolFn (n + 1)} (hg : IsMonotone g) (b : Bool) :
    IsMonotone (restrictHead b g) := by
  intro x y hle hx
  exact hg (consCube b x) (consCube b y) (cubeLe_cons (fun h => h) hle) hx

/-- Monotonicity gives `g_0(x) <= g_1(x)` pointwise, hence `zeroCount g_1 <= zeroCount g_0`. -/
theorem zeroCount_restrictHead_true_le_false {n : Nat} {g : BoolFn (n + 1)} (hg : IsMonotone g) :
    zeroCount (restrictHead true g) <= zeroCount (restrictHead false g) := by
  unfold zeroCount
  apply cubeCount_le
  intro x hx
  cases h0 : restrictHead false g x
  . rfl
  . have h1 : restrictHead true g x = true :=
      hg (consCube false x) (consCube true x)
        (cubeLe_cons (fun h => by cases h) (fun _ hi => hi)) h0
    rw [h1] at hx
    cases hx

/-- Zero-count decomposition `zeroCount g_0 + zeroCount g_1 = zeroCount g`. -/
theorem zeroCount_restrictHead_add {n : Nat} (g : BoolFn (n + 1)) :
    zeroCount (restrictHead false g) + zeroCount (restrictHead true g) = zeroCount g := by
  unfold zeroCount restrictHead
  symm
  exact cubeCount_succ (fun x => !g x)

/-- First-coordinate threshold split (paper p. 13):
`count01 g (thresholdFn (n + 1) t) = count01 g_0 (thresholdFn n t) + count01 g_1 (thresholdFn n (t - 1))`. -/
theorem count01_thresholdFn_succ {n : Nat} (g : BoolFn (n + 1)) (t : Int) :
    count01 g (thresholdFn (n + 1) t) =
      count01 (restrictHead false g) (thresholdFn n t) +
      count01 (restrictHead true g) (thresholdFn n (t - 1)) := by
  unfold count01 countPair
  rw [cubeCount_succ]
  have h0 :
      cubeCount (fun x =>
          (g (consCube false x) == false) && (thresholdFn (n + 1) t (consCube false x) == true)) =
        cubeCount (fun x =>
          (restrictHead false g x == false) && (thresholdFn n t x == true)) := by
    apply cubeCount_congr
    intro x
    unfold restrictHead thresholdFn
    rw [hammingWeight_cons_false]
  have h1 :
      cubeCount (fun x =>
          (g (consCube true x) == false) && (thresholdFn (n + 1) t (consCube true x) == true)) =
        cubeCount (fun x =>
          (restrictHead true g x == false) && (thresholdFn n (t - 1) x == true)) := by
    apply cubeCount_congr
    intro x
    unfold restrictHead thresholdFn
    rw [hammingWeight_cons_true]
    have hdec :
        decide (t <= ((1 + hammingWeight x : Nat) : Int)) =
          decide (t - 1 <= (hammingWeight x : Int)) := by
      by_cases hc : t - 1 <= (hammingWeight x : Int)
      . rw [decide_eq_true (by omega), decide_eq_true hc]
      . rw [decide_eq_false (by omega), decide_eq_false hc]
    rw [hdec]
  rw [h0, h1]

/-- **Amano-Tarui Main Theorem (`count01` form, pp. 12-13):** For every `n : Nat`, every monotone
`g : BoolFn n`, and every integer `t : Int`,
`count01 g (thresholdFn n t) <= count01 (lexThreshold n (zeroCount g)) (thresholdFn n t)`. -/
theorem main_theorem_count01 :
    forall {n : Nat} (g : BoolFn n), IsMonotone g -> forall t : Int,
      count01 g (thresholdFn n t) <= count01 (lexThreshold n (zeroCount g)) (thresholdFn n t)
  | 0, g, _, t => by
    have hpt : g = lexThreshold 0 (zeroCount g) := by
      funext x
      have hx : x = fun i => Fin.elim0 i := by
        funext i
        exact Fin.elim0 i
      subst hx
      unfold zeroCount cubeCount allCubes lexThreshold cubeToNat
      cases hgx : g (fun i => Fin.elim0 i) <;> simp [hgx]
    rw [<- hpt]
    exact Nat.le_refl _
  | n + 1, g, hg, t => by
    let g0 : BoolFn n := restrictHead false g
    let g1 : BoolFn n := restrictHead true g
    have hm_le : zeroCount g0 <= 2 ^ n := zeroCount_le g0
    have hl_le : zeroCount g1 <= 2 ^ n := zeroCount_le g1
    have hlm : zeroCount g1 <= zeroCount g0 := zeroCount_restrictHead_true_le_false hg
    have hsum : zeroCount g0 + zeroCount g1 = zeroCount g := zeroCount_restrictHead_add g
    have hs_le : zeroCount g <= 2 ^ (n + 1) := zeroCount_le g
    have hsplit := count01_thresholdFn_succ g t
    have ih0 := main_theorem_count01 g0 (restrictHead_mono hg false) t
    have ih1 := main_theorem_count01 g1 (restrictHead_mono hg true) (t - 1)
    have hf0 := count01_lexThreshold_thresholdFn hm_le t
    have hf1 := count01_lexThreshold_thresholdFn hl_le (t - 1)
    have hlem1 := lemma1_subadditive_shift hlm t
    have hfs := count01_lexThreshold_thresholdFn hs_le t
    rw [hsum] at hlem1
    rw [hsplit, hfs]
    change count01 g0 (thresholdFn n t) + count01 g1 (thresholdFn n (t - 1)) <=
      fCount t 0 (zeroCount g)
    omega

/-- **Amano-Tarui Main Theorem (Hamming distance form, pp. 12-13):** For every `n : Nat`, every
monotone `g : BoolFn n`, and every integer `t : Int`,
`hammingDist g (thresholdFn n t) <= hammingDist (lexThreshold n (zeroCount g)) (thresholdFn n t)`. -/
theorem main_theorem_hammingDist {n : Nat} (g : BoolFn n) (hg : IsMonotone g) (t : Int) :
    hammingDist g (thresholdFn n t) <=
      hammingDist (lexThreshold n (zeroCount g)) (thresholdFn n t) := by
  have hzero : zeroCount g = zeroCount (lexThreshold n (zeroCount g)) := by
    rw [zeroCount_lexThreshold (zeroCount_le g)]
  exact (hammingDist_le_iff_count01_le hzero).mpr (main_theorem_count01 g hg t)

/-- **Amano-Tarui Main Theorem (Combined `s`-Parameterized Form, p. 12):** For every `n, s : Nat`,
monotone `g : BoolFn n` with `zeroCount g = s` (covering inclusive `0 <= s <= 2 ^ n`), and integer
`t : Int`, both `count01` and `hammingDist` to `T_t` are maximized by `p_s`. -/
theorem amanoT05_main_theorem {n s : Nat} (g : BoolFn n) (hg : IsMonotone g)
    (hs : zeroCount g = s) (t : Int) :
    count01 g (thresholdFn n t) <= count01 (lexThreshold n s) (thresholdFn n t) /\
    hammingDist g (thresholdFn n t) <= hammingDist (lexThreshold n s) (thresholdFn n t) := by
  subst hs
  exact And.intro (main_theorem_count01 g hg t) (main_theorem_hammingDist g hg t)

/-! ## Section 4: Fair Dictator and Exact Majority-Distance Corollary (`0`-`Real`) -/

/-- Pure-`Nat` binomial coefficient `C(n, k)` via Pascal's recurrence. -/
def natChoose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

/-- Number of integers `i < 2 ^ n` with exact binary popcount `popcount i = k`. -/
def popcountEqCount (n k : Nat) : Nat :=
  sumRange (fun i => if popcount i = k then 1 else 0) 0 (2 ^ n)

/-- Exact popcount-layer cardinality: `|{i < 2 ^ n : popcount i = k}| = C(n, k)`. -/
theorem popcountEqCount_eq_natChoose (n : Nat) :
    forall k : Nat, popcountEqCount n k = natChoose n k := by
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      simp [popcountEqCount, sumRange, natChoose, popcount_zero]
  | succ n ih =>
    intro k
    unfold popcountEqCount
    rw [pow_two_succ_eq_add, sumRange_add]
    have hlo :
        sumRange (fun i => if popcount i = k then 1 else 0) 0 (2 ^ n) = popcountEqCount n k := rfl
    rw [hlo, ih k]
    cases k with
    | zero =>
      have hhi :
          sumRange (fun i => if popcount i = 0 then 1 else 0) (0 + 2 ^ n) (2 ^ n) = 0 := by
        have hzero : forall l m : Nat, sumRange (fun _ => 0) l m = 0 := by
          intro l m
          induction m with
          | zero => rfl
          | succ m ihm => rw [sumRange_succ, ihm]
        have hcongr :
            sumRange (fun i => if popcount i = 0 then 1 else 0) (0 + 2 ^ n) (2 ^ n) =
              sumRange (fun _ => 0) (0 + 2 ^ n) (2 ^ n) := by
          apply sumRange_congr
          intro j hj
          have hidx : 0 + 2 ^ n + j = 2 ^ n + j := by omega
          rw [hidx, popcount_add_pow_two n j hj]
          simp
        rw [hcongr, hzero]
      rw [hhi]
      simp [natChoose]
    | succ k =>
      have hhi :
          sumRange (fun i => if popcount i = k + 1 then 1 else 0) (0 + 2 ^ n) (2 ^ n) =
            popcountEqCount n k := by
        unfold popcountEqCount
        apply sumRange_congr
        intro j hj
        have hidx1 : 0 + 2 ^ n + j = 2 ^ n + j := by omega
        have hidx2 : 0 + j = j := by omega
        rw [hidx1, hidx2, popcount_add_pow_two n j hj]
        by_cases hc : popcount j = k
        . rw [hc]
          simp [Nat.add_comm]
        . have hne : Not (1 + popcount j = k + 1) := by omega
          simp [hc, hne]
      rw [hhi, ih k]
      show natChoose n (k + 1) + natChoose n k = natChoose n k + natChoose n (k + 1)
      omega

/-- Exact layer peel: `fCount k 0 (2 ^ n) = fCount (k + 1) 0 (2 ^ n) + popcountEqCount n k`. -/
theorem fCount_eq_succ_add_popcountEqCount (n k : Nat) :
    fCount (k : Int) 0 (2 ^ n) = fCount ((k + 1 : Nat) : Int) 0 (2 ^ n) + popcountEqCount n k := by
  unfold fCount popcountEqCount
  simp only [Nat.sub_zero]
  rw [sumRange_add_pointwise]
  apply sumRange_congr
  intro j _
  simp only [Nat.zero_add]
  unfold popcountGeIndicator
  split <;> split <;> split <;> omega

/-- Majority function `Maj_n = T_{ceil(n / 2)}` on `{0, 1}^n` (`ceil(n / 2) = (n + 1) / 2`). -/
def majorityFn (n : Nat) : BoolFn n :=
  thresholdFn n (((n + 1) / 2 : Nat) : Int)

/-- Single-variable dictator function `g(x) = x_j` on `{0, 1}^n`. -/
def dictatorFn (n : Nat) (j : Fin n) : BoolFn n :=
  fun x => x j

/-- A Boolean function on `{0, 1}^(n + 1)` is fair iff it has exactly `2 ^ n` zeros (half of inputs). -/
def IsFair {n : Nat} (g : BoolFn (n + 1)) : Prop :=
  zeroCount g = 2 ^ n

/-- Every dictator function is monotone. -/
theorem dictatorFn_mono (n : Nat) (j : Fin n) : IsMonotone (dictatorFn n j) :=
  fun _ _ hle hx => hle j hx

/-- On `{0, 1}^(n + 1)`, the half-cube lexicographic threshold `p_{2^n}` equals the leading
dictator `dictatorFn (n + 1) 0` (paper p. 11-12). -/
theorem lexThreshold_half_eq_dictator0 (n : Nat) :
    lexThreshold (n + 1) (2 ^ n) = dictatorFn (n + 1) (Fin.mk 0 (Nat.zero_lt_succ n)) := by
  funext x
  have hrec : consCube (headCube x) (tailCube x) = x := consCube_head_tail x
  have htail : cubeToNat (tailCube x) < 2 ^ n := cubeToNat_lt (tailCube x)
  unfold lexThreshold dictatorFn
  cases hb : headCube x
  . have hval : cubeToNat x = cubeToNat (tailCube x) := by
      conv => lhs; rw [<- hrec, hb]
      exact cubeToNat_cons_false (tailCube x)
    have h0 : x (Fin.mk 0 (Nat.zero_lt_succ n)) = false := hb
    rw [hval, h0]
    exact decide_eq_false (by omega)
  . have hval : cubeToNat x = 2 ^ n + cubeToNat (tailCube x) := by
      conv => lhs; rw [<- hrec, hb]
      exact cubeToNat_cons_true (tailCube x)
    have h0 : x (Fin.mk 0 (Nat.zero_lt_succ n)) = true := hb
    rw [hval, h0]
    exact decide_eq_true (by omega)

/-- Every dictator `dictatorFn (n + 1) j` has the same `zeroCount`, `count01`, and `hammingDist`
to `thresholdFn (n + 1) t` as the leading dictator `dictatorFn (n + 1) 0`. -/
theorem dictatorFn_swap_invariance (n : Nat) (j : Fin (n + 1)) (t : Int) :
    zeroCount (dictatorFn (n + 1) j) = 2 ^ n /\
    hammingDist (dictatorFn (n + 1) j) (thresholdFn (n + 1) t) =
      hammingDist (dictatorFn (n + 1) (Fin.mk 0 (Nat.zero_lt_succ n))) (thresholdFn (n + 1) t) := by
  let i0 : Fin (n + 1) := Fin.mk 0 (Nat.zero_lt_succ n)
  have hdict_swap : forall x : Cube (n + 1),
      dictatorFn (n + 1) j (swapCoord i0 j x) = dictatorFn (n + 1) i0 x := by
    intro x
    unfold dictatorFn swapCoord swapFin
    by_cases hji : j = i0
    . subst hji; simp
    . simp [hji]
  have hz0 : zeroCount (dictatorFn (n + 1) i0) = 2 ^ n := by
    rw [<- lexThreshold_half_eq_dictator0 n]
    exact zeroCount_lexThreshold (by rw [pow_two_succ_eq_add]; exact Nat.le_add_right _ _)
  refine And.intro ?_ ?_
  . rw [<- hz0]
    unfold zeroCount
    rw [<- cubeCount_swapCoord i0 j]
    apply cubeCount_congr
    intro x
    rw [hdict_swap x]
  . unfold hammingDist
    rw [<- cubeCount_swapCoord i0 j]
    apply cubeCount_congr
    intro x
    rw [hdict_swap x, thresholdFn_swapCoord t i0 j x]

/-- Every dictator on `{0, 1}^(n + 1)` is fair (`zeroCount = 2 ^ n`). -/
theorem dictatorFn_fair (n : Nat) (j : Fin (n + 1)) : IsFair (dictatorFn (n + 1) j) :=
  (dictatorFn_swap_invariance n j 0).1

/-- Odd Majority `majorityFn (2 * k + 1)` is fair (`zeroCount = 2 ^ (2 * k)`), proved directly
from bitwise complement duality `fCount_complement_sum`. -/
theorem zeroCount_majorityFn_odd (k : Nat) :
    zeroCount (majorityFn (2 * k + 1)) = 2 ^ (2 * k) := by
  have hceil : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hone : oneCount (majorityFn (2 * k + 1)) = fCount ((k + 1 : Nat) : Int) 0 (2 ^ (2 * k + 1)) := by
    have hfull :=
      count01_lexThreshold_thresholdFn (n := 2 * k + 1) (s := 2 ^ (2 * k + 1)) (Nat.le_refl _)
        (((k + 1 : Nat) : Int))
    have hcongr :
        oneCount (majorityFn (2 * k + 1)) =
          count01 (lexThreshold (2 * k + 1) (2 ^ (2 * k + 1))) (thresholdFn (2 * k + 1) ((k + 1 : Nat) : Int)) := by
      unfold oneCount count01 countPair majorityFn
      rw [hceil]
      apply cubeCount_congr
      intro x
      rw [lexThreshold_full_eq_false]
      cases thresholdFn (2 * k + 1) ((k + 1 : Nat) : Int) x <;> rfl
    rw [hcongr, hfull]
  have hcomp :=
    fCount_complement_sum ((k + 1 : Nat) : Int) (2 * k + 1) 0 (2 ^ (2 * k + 1)) (by omega)
  have hth : ((2 * k + 1 : Nat) : Int) - ((k + 1 : Nat) : Int) + 1 = ((k + 1 : Nat) : Int) := by
    omega
  have hz1 : 0 + 2 ^ (2 * k + 1) = 2 ^ (2 * k + 1) := Nat.zero_add _
  have hz2 : 2 ^ (2 * k + 1) - 0 - 2 ^ (2 * k + 1) = 0 := by omega
  have hz3 : 2 ^ (2 * k + 1) - 0 = 2 ^ (2 * k + 1) := by omega
  rw [hth, hz1, hz2, hz3] at hcomp
  have hpow : 2 ^ (2 * k + 1) = 2 ^ (2 * k) + 2 ^ (2 * k) := pow_two_succ_eq_add (2 * k)
  have hsum := zeroCount_add_oneCount (majorityFn (2 * k + 1))
  omega

/-- Exact identity for the Hamming distance between any dictator `x_j` and odd Majority `Maj_{2k+1}`:
`hammingDist (dictatorFn (2 * k + 1) j) (majorityFn (2 * k + 1)) + natChoose (2 * k) k = 2 ^ (2 * k)`. -/
theorem dictator_majority_hammingDist_add_choose (k : Nat) (j : Fin (2 * k + 1)) :
    hammingDist (dictatorFn (2 * k + 1) j) (majorityFn (2 * k + 1)) + natChoose (2 * k) k =
      2 ^ (2 * k) := by
  have hceil : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hswap := (dictatorFn_swap_invariance (2 * k) j (((2 * k + 1 + 1) / 2 : Nat) : Int)).2
  have hswap' :
      hammingDist (dictatorFn (2 * k + 1) j) (majorityFn (2 * k + 1)) =
        hammingDist (dictatorFn (2 * k + 1) (Fin.mk 0 (Nat.zero_lt_succ (2 * k))))
          (majorityFn (2 * k + 1)) := hswap
  rw [hswap']
  let d0 : BoolFn (2 * k + 1) := dictatorFn (2 * k + 1) (Fin.mk 0 (Nat.zero_lt_succ (2 * k)))
  have hzd : zeroCount d0 = 2 ^ (2 * k) := dictatorFn_fair (2 * k) (Fin.mk 0 (Nat.zero_lt_succ (2 * k)))
  have hzm : zeroCount (majorityFn (2 * k + 1)) = 2 ^ (2 * k) := zeroCount_majorityFn_odd k
  have hham := hammingDist_add_zeroCount d0 (majorityFn (2 * k + 1))
  have hc01 : count01 d0 (majorityFn (2 * k + 1)) = fCount ((k + 1 : Nat) : Int) 0 (2 ^ (2 * k)) := by
    have hlex := lexThreshold_half_eq_dictator0 (2 * k)
    change count01 (dictatorFn (2 * k + 1) (Fin.mk 0 (Nat.zero_lt_succ (2 * k))))
      (majorityFn (2 * k + 1)) = _
    rw [<- hlex]
    unfold majorityFn
    rw [hceil]
    exact count01_lexThreshold_thresholdFn (by rw [pow_two_succ_eq_add]; omega) ((k + 1 : Nat) : Int)
  have hcomp :=
    fCount_complement_sum ((k + 1 : Nat) : Int) (2 * k) 0 (2 ^ (2 * k)) (by omega)
  have hth : ((2 * k : Nat) : Int) - ((k + 1 : Nat) : Int) + 1 = (k : Int) := by omega
  have hz1 : 0 + 2 ^ (2 * k) = 2 ^ (2 * k) := Nat.zero_add _
  have hz2 : 2 ^ (2 * k) - 0 - 2 ^ (2 * k) = 0 := by omega
  have hz3 : 2 ^ (2 * k) - 0 = 2 ^ (2 * k) := by omega
  rw [hth, hz1, hz2, hz3] at hcomp
  have hpeel := fCount_eq_succ_add_popcountEqCount (2 * k) k
  have hbinom := popcountEqCount_eq_natChoose (2 * k) k
  change hammingDist d0 (majorityFn (2 * k + 1)) + natChoose (2 * k) k = 2 ^ (2 * k)
  omega

/-- Exact closed form `d(x_j, Maj_{2k+1}) = 2 ^ (2 * k) - C(2 * k, k)` for every dictator `x_j`. -/
theorem dictator_majority_hammingDist_exact (k : Nat) (j : Fin (2 * k + 1)) :
    hammingDist (dictatorFn (2 * k + 1) j) (majorityFn (2 * k + 1)) =
      2 ^ (2 * k) - natChoose (2 * k) k := by
  have h := dictator_majority_hammingDist_add_choose k j
  omega

/-- **BBL98 / AM02 Fair-Dictator Majority-Distance Corollary (Pure `Nat`, `0`-`Real`):**
Among all fair monotone Boolean functions `g : BoolFn (2 * k + 1)`, every single-variable dictator
`x_j` maximizes Hamming distance to `Maj_{2k+1}` at `2 ^ (2 * k) - C(2 * k, k)`, and minimizes
integer-scaled correlation `agreeCount - hammingDist >= 2 * C(2 * k, k)`. -/
theorem corollary_fair_monotone_majority_distance (k : Nat) (g : BoolFn (2 * k + 1))
    (hg : IsMonotone g) (hfair : IsFair g) (j : Fin (2 * k + 1)) :
    hammingDist g (majorityFn (2 * k + 1)) <=
      hammingDist (dictatorFn (2 * k + 1) j) (majorityFn (2 * k + 1)) /\
    hammingDist g (majorityFn (2 * k + 1)) + natChoose (2 * k) k <= 2 ^ (2 * k) /\
    hammingDist g (majorityFn (2 * k + 1)) <= 2 ^ (2 * k) - natChoose (2 * k) k /\
    2 * natChoose (2 * k) k + hammingDist g (majorityFn (2 * k + 1)) <=
      agreeCount g (majorityFn (2 * k + 1)) := by
  have hmain := (amanoT05_main_theorem g hg hfair (((2 * k + 1 + 1) / 2 : Nat) : Int)).2
  rw [lexThreshold_half_eq_dictator0 (2 * k)] at hmain
  have hswap := (dictatorFn_swap_invariance (2 * k) j (((2 * k + 1 + 1) / 2 : Nat) : Int)).2
  have hdict : hammingDist g (majorityFn (2 * k + 1)) <=
      hammingDist (dictatorFn (2 * k + 1) j) (majorityFn (2 * k + 1)) := by
    unfold majorityFn
    omega
  have hexact := dictator_majority_hammingDist_add_choose k j
  have htot := hammingDist_add_agreeCount g (majorityFn (2 * k + 1))
  have hpow : 2 ^ (2 * k + 1) = 2 ^ (2 * k) + 2 ^ (2 * k) := pow_two_succ_eq_add (2 * k)
  refine And.intro hdict (And.intro (by omega) (And.intro (by omega) (by omega)))

/-! ## Section 5: Non-Monotone Negative Controls and Boundary Witnesses -/

/-- Negated 3-variable majority `antiMajority3 x = !majorityFn 3 x` (fair but non-monotone). -/
def antiMajority3 : BoolFn 3 :=
  fun x => !majorityFn 3 x

/-- Non-monotone negative control on `{0, 1}^3`: `antiMajority3` has `zeroCount = 4` (fair), is
non-monotone, and strictly violates both the `count01` (`4 > 1`) and `hammingDist` (`8 > 2`)
bounds of the Main Theorem against `majorityFn 3`. -/
theorem antiMajority3_not_monotone_violates_bound :
    Not (IsMonotone antiMajority3) /\
    zeroCount antiMajority3 = 4 /\
    count01 antiMajority3 (majorityFn 3) = 4 /\
    count01 (lexThreshold 3 4) (majorityFn 3) = 1 /\
    hammingDist antiMajority3 (majorityFn 3) = 8 /\
    hammingDist (lexThreshold 3 4) (majorityFn 3) = 2 /\
    Not (count01 antiMajority3 (majorityFn 3) <= count01 (lexThreshold 3 4) (majorityFn 3)) /\
    Not (hammingDist antiMajority3 (majorityFn 3) <= hammingDist (lexThreshold 3 4) (majorityFn 3)) := by
  refine And.intro ?_ (by decide)
  intro hmono
  have hle : CubeLe (fun _ : Fin 3 => false) (fun _ : Fin 3 => true) := fun _ h => by cases h
  have h0 : antiMajority3 (fun _ : Fin 3 => false) = true := by decide
  have h1 : antiMajority3 (fun _ : Fin 3 => true) = false := by decide
  have hcontra := hmono _ _ hle h0
  rw [h1] at hcontra
  cases hcontra

/-- 4-variable odd parity `parity4 x = (hammingWeight x % 2 = 1)` (fair but non-monotone). -/
def parity4 : BoolFn 4 :=
  fun x => decide (hammingWeight x % 2 = 1)

/-- Non-monotone negative control on `{0, 1}^4`: `parity4` has `zeroCount = 8` (fair), is
non-monotone, and strictly violates both the `count01` (`7 > 4`) and `hammingDist` (`11 > 5`)
bounds of the Main Theorem against `thresholdFn 4 2`. -/
theorem parity4_not_monotone_violates_bound :
    Not (IsMonotone parity4) /\
    zeroCount parity4 = 8 /\
    count01 parity4 (thresholdFn 4 2) = 7 /\
    count01 (lexThreshold 4 8) (thresholdFn 4 2) = 4 /\
    hammingDist parity4 (thresholdFn 4 2) = 11 /\
    hammingDist (lexThreshold 4 8) (thresholdFn 4 2) = 5 /\
    Not (count01 parity4 (thresholdFn 4 2) <= count01 (lexThreshold 4 8) (thresholdFn 4 2)) /\
    Not (hammingDist parity4 (thresholdFn 4 2) <= hammingDist (lexThreshold 4 8) (thresholdFn 4 2)) := by
  refine And.intro ?_ (by decide)
  intro hmono
  let x1 : Cube 4 := fun i => decide (i.val = 0)
  let x2 : Cube 4 := fun _ => true
  have hle : CubeLe x1 x2 := fun _ _ => rfl
  have h1 : parity4 x1 = true := by decide
  have h2 : parity4 x2 = false := by decide
  have hcontra := hmono x1 x2 hle h1
  rw [h2] at hcontra
  cases hcontra

/-- Induction-domain boundary witness: even for the fair monotone leading dictator on
`{0, 1}^(n + 1)` (whose zero count `2 ^ n` is strictly below `2 ^ (n + 1)`), its `0`-restriction
`g_0` has `zeroCount g_0 = 2 ^ n`, demonstrating why `p_s` and the Main Theorem require the
inclusive domain `0 <= s <= 2 ^ n` (`p_{2^n} = const false`). -/
theorem dictator_restriction_hits_full_domain (n : Nat) :
    let d0 := dictatorFn (n + 1) (Fin.mk 0 (Nat.zero_lt_succ n))
    IsMonotone d0 /\
    zeroCount d0 = 2 ^ n /\
    zeroCount d0 < 2 ^ (n + 1) /\
    zeroCount (restrictHead false d0) = 2 ^ n /\
    forall x : Cube n, restrictHead false d0 x = lexThreshold n (2 ^ n) x := by
  dsimp only
  have hpos : 0 < 2 ^ n := pow_two_pos n
  have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := pow_two_succ_eq_add n
  have heq :
      forall x : Cube n,
        restrictHead false (dictatorFn (n + 1) (Fin.mk 0 (Nat.zero_lt_succ n))) x =
          lexThreshold n (2 ^ n) x := by
    intro x
    rw [lexThreshold_full_eq_false]
    rfl
  have hzr :
      zeroCount (restrictHead false (dictatorFn (n + 1) (Fin.mk 0 (Nat.zero_lt_succ n)))) =
        2 ^ n := by
    have hcongr :
        zeroCount (restrictHead false (dictatorFn (n + 1) (Fin.mk 0 (Nat.zero_lt_succ n)))) =
          zeroCount (lexThreshold n (2 ^ n)) := by
      unfold zeroCount
      apply cubeCount_congr
      intro x
      rw [heq x]
    rw [hcongr, zeroCount_lexThreshold (Nat.le_refl _)]
  have hzd : zeroCount (dictatorFn (n + 1) (Fin.mk 0 (Nat.zero_lt_succ n))) = 2 ^ n :=
    dictatorFn_fair n (Fin.mk 0 (Nat.zero_lt_succ n))
  exact And.intro (dictatorFn_mono (n + 1) (Fin.mk 0 (Nat.zero_lt_succ n)))
    (And.intro hzd
      (And.intro (by omega) (And.intro hzr heq)))

/-- Concrete boundary witnesses: at `n = 1, t = 1, s = 1`, `p_1` coincides with `T_1` (`d = 0`),
while at `n = 3, t = 2, s = 4`, `d(T_2, T_2) = 0 < 2 = d(p_4, T_2)`. -/
theorem sharpness_n1_tie_and_n3_strict :
    hammingDist (thresholdFn 1 1) (thresholdFn 1 1) = 0 /\
    hammingDist (lexThreshold 1 1) (thresholdFn 1 1) = 0 /\
    hammingDist (thresholdFn 3 2) (thresholdFn 3 2) = 0 /\
    hammingDist (lexThreshold 3 4) (thresholdFn 3 2) = 2 /\
    hammingDist (thresholdFn 3 2) (thresholdFn 3 2) <
      hammingDist (lexThreshold 3 4) (thresholdFn 3 2) := by
  decide

/-! ## Section 6: Unified Zero-Assumption Atlas (`AmanoT05Atlas` and `amanoT05_atlas`) -/

/-- Unified zero-assumption, zero-Mathlib, zero-`Real` atlas bundling the complete formalization of
Amano and Tarui (EuroComb 2005 / DMTCS Proc. AE, pp. 11-16, `doi:10.46298/dmtcs.3425`). -/
structure AmanoT05Atlas : Prop where
  -- Binary popcount shift, `q`-bit bitwise complement duality, corrected inclusive shift identity
  -- `f_t(2^r, 2^r + k) = f_{t-1}(0, k)` (`0 <= k <= 2^r`), and `q`-bit `fCount` duality.
  popcount_and_shift_core :
    (forall r k : Nat, k < 2 ^ r -> popcount (2 ^ r + k) = 1 + popcount k) /\
    (forall q i : Nat, i < 2 ^ q -> popcount (2 ^ q - 1 - i) + popcount i = q) /\
    (forall t : Int, forall r k : Nat, k <= 2 ^ r ->
      fCount t (2 ^ r) (2 ^ r + k) = fCount (t - 1) 0 k) /\
    (forall t : Int, forall q l k : Nat, l + k <= 2 ^ q ->
      fCount t l (l + k) + fCount ((q : Int) - t + 1) (2 ^ q - l - k) (2 ^ q - l) = k)
  -- Lemmas 2, 3, and 1 (proved by cumulative strong induction on bit-width bounds).
  lemmas_1_2_3 :
    (forall k l : Nat, forall t : Int, fCount t 0 k <= fCount t l (l + k)) /\
    (forall k l q : Nat, l + k <= 2 ^ q -> forall t : Int,
      fCount t l (l + k) <= fCount t (2 ^ q - k) (2 ^ q)) /\
    (forall l m : Nat, l <= m -> forall t : Int,
      fCount t 0 m + fCount (t - 1) 0 l <= fCount t 0 (m + l))
  -- Core sharpness negative controls: inverted printed shift, `k > 2 ^ r`, `l > m` (Lemma 1),
  -- and `l + k > 2 ^ q` (Lemma 3).
  core_negative_controls :
    (Not (fCount 1 0 1 = fCount 0 (2 ^ 1) (2 ^ 1 + 1))) /\
    (Not (fCount 2 (2 ^ 1) (2 ^ 1 + 3) = fCount 1 0 3)) /\
    (Not (fCount 2 0 1 + fCount 1 0 3 <= fCount 2 0 (1 + 3))) /\
    (Not (fCount 2 3 (3 + 1) <= fCount 2 (2 ^ 1 - 1) (2 ^ 1)))
  -- Boolean cube foundations: monotonicity of `T_t` and `p_s` on inclusive `0 <= s <= 2 ^ n`,
  -- `zeroCount (p_s) = s`, `count01 (p_s, T_t) = f_t(0, s)`, and exact Hamming identity.
  cube_and_hamming_foundations :
    (forall n : Nat, forall t : Int, IsMonotone (thresholdFn n t)) /\
    (forall n s : Nat, IsMonotone (lexThreshold n s)) /\
    (forall n s : Nat, s <= 2 ^ n -> zeroCount (lexThreshold n s) = s) /\
    (forall n s : Nat, s <= 2 ^ n -> forall t : Int,
      count01 (lexThreshold n s) (thresholdFn n t) = fCount t 0 s) /\
    (forall n : Nat, forall g h : BoolFn n,
      (hammingDist g h : Int) = (zeroCount h : Int) - (zeroCount g : Int) + 2 * (count01 g h : Int))
  -- Flagship Main Theorem (pp. 12-13) for all `n`, monotone `g` with `zeroCount g = s`
  -- (`0 <= s <= 2 ^ n`), and integer thresholds `t : Int`.
  main_theorem :
    forall n s : Nat, forall g : BoolFn n, IsMonotone g -> zeroCount g = s -> forall t : Int,
      count01 g (thresholdFn n t) <= count01 (lexThreshold n s) (thresholdFn n t) /\
      hammingDist g (thresholdFn n t) <= hammingDist (lexThreshold n s) (thresholdFn n t)
  -- Exact fair-dictator Majority-distance corollary (BBL98 / AM02, pure-`Nat` binomial counting).
  fair_dictator_majority_corollary :
    (forall k : Nat, forall j : Fin (2 * k + 1),
      hammingDist (dictatorFn (2 * k + 1) j) (majorityFn (2 * k + 1)) =
        2 ^ (2 * k) - natChoose (2 * k) k) /\
    (forall k : Nat, forall g : BoolFn (2 * k + 1), IsMonotone g -> IsFair g ->
      forall j : Fin (2 * k + 1),
        hammingDist g (majorityFn (2 * k + 1)) <=
          hammingDist (dictatorFn (2 * k + 1) j) (majorityFn (2 * k + 1)) /\
        hammingDist g (majorityFn (2 * k + 1)) <= 2 ^ (2 * k) - natChoose (2 * k) k /\
        2 * natChoose (2 * k) k + hammingDist g (majorityFn (2 * k + 1)) <=
          agreeCount g (majorityFn (2 * k + 1)))
  -- Non-monotone counterexamples (`n = 3` anti-majority, `n = 4` parity) and inclusive
  -- `s = 2 ^ n` induction-boundary witness.
  cube_negative_controls_and_boundary :
    (Not (IsMonotone antiMajority3) /\
      Not (count01 antiMajority3 (majorityFn 3) <= count01 (lexThreshold 3 4) (majorityFn 3)) /\
      Not (hammingDist antiMajority3 (majorityFn 3) <= hammingDist (lexThreshold 3 4) (majorityFn 3))) /\
    (Not (IsMonotone parity4) /\
      Not (count01 parity4 (thresholdFn 4 2) <= count01 (lexThreshold 4 8) (thresholdFn 4 2)) /\
      Not (hammingDist parity4 (thresholdFn 4 2) <= hammingDist (lexThreshold 4 8) (thresholdFn 4 2))) /\
    (forall n : Nat,
      zeroCount (restrictHead false (dictatorFn (n + 1) (Fin.mk 0 (Nat.zero_lt_succ n)))) = 2 ^ n)

/-- Zero-assumption master certificate instantiating `AmanoT05Atlas`. -/
theorem amanoT05_atlas : AmanoT05Atlas where
  popcount_and_shift_core :=
    And.intro (fun r k hk => popcount_add_pow_two r k hk)
      (And.intro (fun q i hi => popcount_bitComplement q i hi)
        (And.intro (fun t r k hk => fCount_shift_zero t r k hk)
          (fun t q l k hlk => fCount_complement_sum t q l k hlk)))
  lemmas_1_2_3 :=
    And.intro (fun k l t => lemma2_prefix_le_interval k l t)
      (And.intro (fun _ _ _ hlk t => lemma3_interval_le_suffix hlk t)
        (fun _ _ hlm t => lemma1_subadditive_shift hlm t))
  core_negative_controls :=
    And.intro printed_inverted_shift_counterexample.2.2
      (And.intro shift_upper_bound_sharp.2.2
        (And.intro lemma1_fails_when_l_gt_m.2.2
          lemma3_fails_when_sum_gt_pow_two.2.2))
  cube_and_hamming_foundations :=
    And.intro (fun n t => thresholdFn_mono n t)
      (And.intro (fun n s => lexThreshold_mono n s)
        (And.intro (fun _ _ hs => zeroCount_lexThreshold hs)
          (And.intro (fun _ _ hs t => count01_lexThreshold_thresholdFn hs t)
            (fun _ g h => hammingDist_int_eq g h))))
  main_theorem :=
    fun _ _ g hg hs t => amanoT05_main_theorem g hg hs t
  fair_dictator_majority_corollary :=
    And.intro (fun k j => dictator_majority_hammingDist_exact k j)
      (fun k g hg hfair j =>
        let h := corollary_fair_monotone_majority_distance k g hg hfair j
        And.intro h.1 (And.intro h.2.2.1 h.2.2.2))
  cube_negative_controls_and_boundary :=
    And.intro
      (And.intro antiMajority3_not_monotone_violates_bound.1
        (And.intro antiMajority3_not_monotone_violates_bound.2.2.2.2.2.2.1
          antiMajority3_not_monotone_violates_bound.2.2.2.2.2.2.2))
      (And.intro
        (And.intro parity4_not_monotone_violates_bound.1
          (And.intro parity4_not_monotone_violates_bound.2.2.2.2.2.2.1
            parity4_not_monotone_violates_bound.2.2.2.2.2.2.2))
        (fun n => (dictator_restriction_hits_full_domain n).2.2.2.1))

end PNP.AmanoT05MonotoneThresholdDistanceAtlas
