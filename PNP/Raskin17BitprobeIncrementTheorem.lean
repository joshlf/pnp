/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BMRS02BitprobeMembershipCore
import Mathlib.GroupTheory.Perm.Fin

/-!
# Bit-Probe Lower Bound for Incrementing a Space-Optimal Counter (`Raskin17`)

This module formalizes Mikhail Raskin, *"A Linear Lower Bound for Incrementing a Space-Optimal
Integer Representation in the Bit-Probe Model"*, *ICALP 2017*, LIPIcs Vol. 80, pp. 88:1-88:12
(`https://doi.org/10.4230/LIPIcs.ICALP.2017.88`; `https://arxiv.org/abs/1607.00242`):

1. **Hypercube & Standard Binary Order (`Section 1`):**
   - `bitsToNat`, `natToBits`, `bitsEquivFin`, `flipBit`, and `bitsToNat_lt_iff` identifying
     `{0, 1}^n` (`Fin n -> Bool`) with `Fin (2 ^ n)` in MSB-first lexicographic order.
2. **Decision Assignment Trees & `Obs 11` Collapse/Padding (`Section 2`):**
   - `DAT n` generalizing `PNP.BMRS02BitprobeMembershipCore.BitprobeTree n` to multi-bit leaf writes
     `List (Fin n x Bool)`.
   - `obs11_collapse_redundant` and `obs11_uniform_depth` collapsing redundant path reads (even
     when initial depth exceeds `n`) before padding leaves to uniform depth `L <= n`.
3. **Hyperplane Faces, Increment Cycle & `Lemmas 12-15` (`Section 3`):**
   - `lemma12_incPerm_sign_odd`: for `1 <= n`, the increment permutation of any `2^n`-state
     space-optimal counter is a single `2^n`-cycle and therefore odd (`sign = -1`).
   - `lemma13_leafList_fixed_card`, `lemma14_write_only_fixed`, `lemma15_translate_face`:
     every leaf of a non-redundant uniform-depth `L` DAT handles an `(n - L)`-dimensional face,
     any bijective DAT writes only fixed coordinates, and its image is a parallel-translated face.
4. **`Defs 16-17`, `Lemmas 18-20`, `Note 21`, `Lemma 22` & `Theorems 23-24` (`Section 4`):**
   - `facePartitionPerm` constructs `Before` and `After`, proving `Inc = After * Before^-1`
     (`lemma18_inc_eq_after_mul_before_inv`).
   - Same-face non-inversion (`lemma19_no_same_face_inversions`), out-of-order block emptiness
     (`note21_no_decreasing_block_inversions`), and the tight `2 * L < n` disjoint-face parity
     theorem (`lemma20_even_cross_inversions`: disjointness forces `>= 1` shared opposing fixed
     coordinate, leaving `<= n - 2` fixed and `>= 2` common free coordinates).
   - `lemma22_facePartition_even` -> `theorem23_space_optimal_increment_lb` (`(n + 1) / 2 <= depth`
     for all `n >= 1`) and `theorem24_weak_increment_wraps_to_zero` (`n >= 2`, `L + 2 <= n`).
5. **Brodal `n = 4, L = 3` Witness & Tight Boundary Counterexamples (`Section 5`):**
   - Verified `brodalDAT` (`n = 4`, depth `3`, 39 inversions, `Inc(10) = 2`, odd `Before`, even
     `After`, odd `Inc`) plus `n = 0` (`Lemma 12`), `n = 1` (`Theorem 24`), and `n = 3, L = 2`
     (`2 * L >= n` Lemma 20) refutation witnesses.
-/

set_option autoImplicit false

namespace PNP.Raskin17BitprobeIncrementTheorem

open scoped BigOperators
open PNP.BMRS02BitprobeMembershipCore (BitprobeTree)

/-! ## Section 1: Hypercube Vertices, Binary Encoding & Lexicographic Order -/

/-- Interpret a bit sequence `x : Fin n -> Bool` as a natural number with `x 0` as LSB. -/
def bitsToNat {n : Nat} (x : Fin n -> Bool) : Nat :=
  ∑ i : Fin n, if x i then 2 ^ i.1 else 0

/-- Extract the `n`-bit standard binary representation of `k` (`i = 0` is LSB). -/
def natToBits (n k : Nat) : Fin n -> Bool :=
  fun i => decide ((k / 2 ^ i.1) % 2 = 1)

/-- Flip a single coordinate `q : Fin n` of a bit sequence `x : Fin n -> Bool`. -/
def flipBit {n : Nat} (x : Fin n -> Bool) (q : Fin n) : Fin n -> Bool :=
  fun i => if i = q then !x q else x i

/-- Flipping coordinate `q` evaluates to the negated bit at `q`. -/
@[simp]
theorem flipBit_self {n : Nat} (x : Fin n -> Bool) (q : Fin n) :
    flipBit x q q = !x q := by
  simp [flipBit]

/-- Flipping coordinate `q` preserves every coordinate `i != q`. -/
theorem flipBit_of_ne {n : Nat} (x : Fin n -> Bool) {q i : Fin n} (h : i ≠ q) :
    flipBit x q i = x i := by
  simp [flipBit, h]

/-- Flipping coordinate `q` twice returns the original bit sequence. -/
@[simp]
theorem flipBit_flipBit {n : Nat} (x : Fin n -> Bool) (q : Fin n) :
    flipBit (flipBit x q) q = x := by
  ext i
  by_cases h : i = q
  · subst h; simp [flipBit]
  · simp [flipBit, h]

/-- Flipping coordinate `q` always yields a distinct bit sequence. -/
theorem flipBit_ne {n : Nat} (x : Fin n -> Bool) (q : Fin n) :
    flipBit x q ≠ x := by
  intro h
  have hq := congrFun h q
  cases hxq : x q <;> simp [flipBit, hxq] at hq

/-- Every `0`-bit sequence has natural-number value `0`. -/
@[simp]
theorem bitsToNat_zero (x : Fin 0 -> Bool) : bitsToNat x = 0 := by
  simp [bitsToNat]

/-- LSB-first recursive decomposition of `bitsToNat` on `(n + 1)` bits. -/
theorem bitsToNat_succ {n : Nat} (x : Fin (n + 1) -> Bool) :
    bitsToNat x = (if x 0 then 1 else 0) + 2 * bitsToNat (fun i => x i.succ) := by
  unfold bitsToNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, Nat.pow_succ]
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hxi : x i.succ = true <;> simp [hxi, Nat.mul_comm]

/-- Every `n`-bit sequence evaluates strictly below `2 ^ n`. -/
theorem bitsToNat_lt {n : Nat} (x : Fin n -> Bool) : bitsToNat x < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih =>
      rw [bitsToNat_succ, Nat.pow_succ]
      have htail := ih (fun i => x i.succ)
      cases x 0 <;> simp <;> omega

/-- Pack `bitsToNat x` into `Fin (2 ^ n)`. -/
def bitsToFin {n : Nat} (x : Fin n -> Bool) : Fin (2 ^ n) :=
  ⟨bitsToNat x, bitsToNat_lt x⟩

/-- Least significant bit of `natToBits (n + 1) k` equals `k % 2 = 1`. -/
theorem natToBits_succ_zero (n k : Nat) :
    natToBits (n + 1) k 0 = decide (k % 2 = 1) := by
  simp [natToBits]

/-- Higher bits of `natToBits (n + 1) k` match `natToBits n (k / 2)`. -/
theorem natToBits_succ_succ (n k : Nat) (i : Fin n) :
    natToBits (n + 1) k i.succ = natToBits n (k / 2) i := by
  simp only [natToBits, Fin.val_succ, Nat.pow_succ, Nat.mul_comm (2 ^ i.1) 2,
    ← Nat.div_div_eq_div_mul]

private theorem mod_two_mul (k m : Nat) (hm : 0 < m) :
    k % (2 * m) = k % 2 + 2 * ((k / 2) % m) := by
  have h1 : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  have h2 : k / 2 = m * (k / 2 / m) + (k / 2) % m := (Nat.div_add_mod (k / 2) m).symm
  have hlt : k % 2 + 2 * ((k / 2) % m) < 2 * m := by
    have ha : k % 2 < 2 := Nat.mod_lt k (by omega)
    have hb : (k / 2) % m < m := Nat.mod_lt (k / 2) hm
    omega
  have hdecomp : k = (k % 2 + 2 * ((k / 2) % m)) + (2 * m) * (k / 2 / m) := by
    calc k = 2 * (m * (k / 2 / m) + (k / 2) % m) + k % 2 := by
            conv_lhs => rw [h1, h2]
      _ = (k % 2 + 2 * ((k / 2) % m)) + (2 * m) * (k / 2 / m) := by ring
  conv_lhs => rw [hdecomp]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Evaluating `natToBits n k` recovers `k % 2 ^ n`. -/
theorem bitsToNat_natToBits (n k : Nat) :
    bitsToNat (natToBits n k) = k % 2 ^ n := by
  induction n generalizing k with
  | zero => simp [bitsToNat, Nat.mod_one]
  | succ n ih =>
      rw [bitsToNat_succ]
      have htail : (fun i : Fin n => natToBits (n + 1) k i.succ) = natToBits n (k / 2) := by
        ext i; exact natToBits_succ_succ n k i
      rw [htail, ih (k / 2), natToBits_succ_zero, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2]
      rw [mod_two_mul k (2 ^ n) (Nat.two_pow_pos n)]
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hmod with h | h <;> simp [h]

/-- Converting `bitsToNat x` back via `natToBits n` recovers `x`. -/
theorem natToBits_bitsToNat {n : Nat} (x : Fin n -> Bool) :
    natToBits n (bitsToNat x) = x := by
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ n ih =>
      ext i
      refine Fin.cases ?_ ?_ i
      · rw [natToBits_succ_zero, bitsToNat_succ]
        cases x 0 <;> simp
      · intro j
        rw [natToBits_succ_succ, bitsToNat_succ]
        have hdiv : ((if x 0 then 1 else 0) + 2 * bitsToNat (fun i => x i.succ)) / 2 =
            bitsToNat (fun i => x i.succ) := by
          cases x 0 <;> simp [Nat.add_div]
        rw [hdiv, ih (fun i => x i.succ)]

/-- Injectivity of `bitsToNat` on `n`-bit sequences. -/
theorem bitsToNat_inj {n : Nat} {x y : Fin n -> Bool} (h : bitsToNat x = bitsToNat y) :
    x = y := by
  have h1 := congrArg (natToBits n) h
  rwa [natToBits_bitsToNat, natToBits_bitsToNat] at h1

/-- Injectivity of `bitsToFin` on `n`-bit sequences. -/
theorem bitsToFin_inj {n : Nat} {x y : Fin n -> Bool} (h : bitsToFin x = bitsToFin y) :
    x = y :=
  bitsToNat_inj (congrArg Fin.val h)

/-- Canonical bijection between `{0, 1}^n` (`Fin n -> Bool`) and `Fin (2 ^ n)`. -/
def bitsEquivFin (n : Nat) : (Fin n -> Bool) ≃ Fin (2 ^ n) where
  toFun := bitsToFin
  invFun k := natToBits n k.1
  left_inv x := natToBits_bitsToNat x
  right_inv k := Fin.ext (by
    change bitsToNat (natToBits n k.1) = k.1
    rw [bitsToNat_natToBits, Nat.mod_eq_of_lt k.2])

/-- Flipping a `false` bit at `q` increases `bitsToNat` by `2 ^ q`. -/
theorem bitsToNat_flip_false {n : Nat} {x : Fin n -> Bool} {q : Fin n} (hq : x q = false) :
    bitsToNat (flipBit x q) = bitsToNat x + 2 ^ q.1 := by
  unfold bitsToNat
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
  have hrest : ∑ i ∈ Finset.univ.erase q, (if flipBit x q i then 2 ^ i.1 else 0) =
      ∑ i ∈ Finset.univ.erase q, (if x i then 2 ^ i.1 else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [flipBit_of_ne x (Finset.ne_of_mem_erase hi)]
  rw [hrest]
  simp [hq]
  omega

/-- Flipping a `true` bit at `q` decreases `bitsToNat` by `2 ^ q`. -/
theorem bitsToNat_flip_true {n : Nat} {x : Fin n -> Bool} {q : Fin n} (hq : x q = true) :
    bitsToNat (flipBit x q) + 2 ^ q.1 = bitsToNat x := by
  have h := bitsToNat_flip_false (x := flipBit x q) (q := q) (by simp [hq])
  rw [flipBit_flipBit] at h
  exact h.symm

/-- MSB-first lexicographic characterization of `bitsToNat x < bitsToNat y`. -/
theorem bitsToNat_lt_iff {n : Nat} (x y : Fin n -> Bool) :
    bitsToNat x < bitsToNat y ↔
      ∃ m : Fin n, x m = false ∧ y m = true ∧ ∀ j : Fin n, m < j -> x j = y j := by
  induction n with
  | zero =>
      simp only [bitsToNat_zero, lt_self_iff_false, false_iff, not_exists]
      intro m; exact Fin.elim0 m
  | succ n ih =>
      let xt : Fin n -> Bool := fun i => x i.succ
      let yt : Fin n -> Bool := fun i => y i.succ
      have hstep : bitsToNat x < bitsToNat y ↔
          bitsToNat xt < bitsToNat yt ∨
            (bitsToNat xt = bitsToNat yt ∧ x 0 = false ∧ y 0 = true) := by
        rw [bitsToNat_succ x, bitsToNat_succ y]
        change (if x 0 then 1 else 0) + 2 * bitsToNat xt <
            (if y 0 then 1 else 0) + 2 * bitsToNat yt ↔ _
        cases hx0 : x 0 <;> cases hy0 : y 0 <;> simp <;> omega
      rw [hstep]
      constructor
      · intro h
        rcases h with hlt | ⟨heq, hx0, hy0⟩
        · obtain ⟨m, hxm, hym, hhi⟩ := (ih xt yt).mp hlt
          refine ⟨m.succ, hxm, hym, ?_⟩
          intro j hj
          refine Fin.cases (fun h0 => by exfalso; exact absurd h0 (not_lt.mpr (Fin.zero_le _)))
            (fun k hk => hhi k (Fin.succ_lt_succ_iff.mp hk)) j hj
        · have htail : xt = yt := bitsToNat_inj heq
          refine ⟨0, hx0, hy0, ?_⟩
          intro j hj
          refine Fin.cases (fun h0 => by exfalso; exact lt_irrefl _ h0)
            (fun k _ => congrFun htail k) j hj
      · rintro ⟨m, hxm, hym, hhi⟩
        refine Fin.cases ?_ ?_ m hxm hym hhi
        · intro hx0 hy0 hhi0
          right
          refine ⟨?_, hx0, hy0⟩
          have htail : xt = yt := by
            ext k
            exact hhi0 k.succ (Fin.succ_pos k)
          rw [htail]
        · intro m' hxm' hym' hhi'
          left
          refine (ih xt yt).mpr ⟨m', hxm', hym', ?_⟩
          intro j hj
          exact hhi' j.succ (Fin.succ_lt_succ_iff.mpr hj)

/-! ## Section 2: Decision Assignment Trees, `Obs 11` & `BitprobeTree` Bridge -/

/-- Adaptive decision assignment tree (DAT) over `n`-bit sequences (`Raskin Def 9`):
internal nodes probe one bit position; leaves apply a list of coordinate writes. -/
inductive DAT (n : Nat) : Type where
  | leaf (writes : List (Fin n × Bool)) : DAT n
  | probe (idx : Fin n) (onFalse onTrue : DAT n) : DAT n
  deriving DecidableEq

/-- Apply a list of coordinate writes `writes` sequentially to `x : Fin n -> Bool`. -/
def applyWrites {n : Nat} (writes : List (Fin n × Bool)) (x : Fin n -> Bool) :
    Fin n -> Bool :=
  writes.foldl (fun acc w i => if i = w.1 then w.2 else acc i) x

/-- Effective partial assignment induced by a leaf write list `writes`. -/
def leafPatch {n : Nat} (writes : List (Fin n × Bool)) : Fin n -> Option Bool :=
  writes.foldl (fun p w i => if i = w.1 then some w.2 else p i) (fun _ => none)

private theorem foldl_applyWrites_eq {n : Nat} (writes : List (Fin n × Bool))
    (p : Fin n -> Option Bool) (x : Fin n -> Bool) :
    writes.foldl (fun acc w i => if i = w.1 then w.2 else acc i)
        (fun i => (p i).getD (x i)) =
      fun i => ((writes.foldl (fun q w j => if j = w.1 then some w.2 else q j) p) i).getD
        (x i) := by
  induction writes generalizing p with
  | nil => rfl
  | cons w ws ih =>
      simp only [List.foldl_cons]
      have hfn : (fun i => if i = w.1 then w.2 else (p i).getD (x i)) =
          (fun i => ((if i = w.1 then some w.2 else p i) : Option Bool).getD (x i)) := by
        ext i
        split_ifs <;> rfl
      rw [hfn]
      exact ih (fun i => if i = w.1 then some w.2 else p i)

/-- Coordinate `i` after `applyWrites writes x` equals `(leafPatch writes i).getD (x i)`. -/
theorem applyWrites_eq_leafPatch {n : Nat} (writes : List (Fin n × Bool))
    (x : Fin n -> Bool) (i : Fin n) :
    applyWrites writes x i = (leafPatch writes i).getD (x i) := by
  have h := congrFun (foldl_applyWrites_eq writes (fun _ => none) x) i
  simpa [applyWrites, leafPatch] using h

/-- Worst-case number of bit probes (depth) of a `DAT n`. -/
def DAT.depth {n : Nat} : DAT n -> Nat
  | .leaf _ => 0
  | .probe _ l r => 1 + max l.depth r.depth

/-- Evaluate a `DAT n` on input bit sequence `x : Fin n -> Bool`. -/
def DAT.eval {n : Nat} : DAT n -> (Fin n -> Bool) -> (Fin n -> Bool)
  | .leaf writes, x => applyWrites writes x
  | .probe idx l r, x => if x idx then r.eval x else l.eval x

/-- Set of bit positions appearing in internal probe nodes of a `DAT n`. -/
def DAT.support {n : Nat} : DAT n -> Finset (Fin n)
  | .leaf _ => ∅
  | .probe idx l r => insert idx (l.support ∪ r.support)

/-- Number of bits read along the execution path of input `x` in `T`. -/
def DAT.reads {n : Nat} : DAT n -> (Fin n -> Bool) -> Nat
  | .leaf _, _ => 0
  | .probe idx l r, x => 1 + if x idx then r.reads x else l.reads x

/-- Path read count never exceeds worst-case depth `T.depth`. -/
theorem DAT.reads_le_depth {n : Nat} (T : DAT n) (x : Fin n -> Bool) :
    T.reads x ≤ T.depth := by
  induction T with
  | leaf _ => simp [DAT.reads, DAT.depth]
  | probe idx l r ihl ihr =>
      simp only [DAT.reads, DAT.depth]
      cases x idx
      · have := ihl; simp; omega
      · have := ihr; simp; omega

/-- Forget leaf writes to project a `DAT n` onto `BMRS02BitprobeMembershipCore.BitprobeTree n`. -/
def DAT.toSkeleton {n : Nat} : DAT n -> BitprobeTree n
  | .leaf _ => .leaf true
  | .probe idx l r => .probe idx l.toSkeleton r.toSkeleton

/-- `DAT.toSkeleton` preserves tree depth. -/
theorem DAT.toSkeleton_depth {n : Nat} (T : DAT n) :
    T.toSkeleton.depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | probe _ _ _ ihl ihr => simp [DAT.toSkeleton, BitprobeTree.depth, DAT.depth, ihl, ihr]

/-- `DAT.toSkeleton` preserves the set of probed bit positions. -/
theorem DAT.toSkeleton_support {n : Nat} (T : DAT n) :
    T.toSkeleton.support = T.support := by
  induction T with
  | leaf _ => rfl
  | probe _ _ _ ihl ihr => simp [DAT.toSkeleton, BitprobeTree.support, DAT.support, ihl, ihr]

/-- A `DAT n` of depth `d` mentions at most `2 ^ d - 1` bit positions. -/
theorem DAT.card_support_le_pow_depth {n : Nat} (T : DAT n) :
    T.support.card ≤ 2 ^ T.depth - 1 := by
  rw [← T.toSkeleton_support, ← T.toSkeleton_depth]
  exact T.toSkeleton.card_support_le_pow_depth

/-- Project coordinate `j : Fin n` of a `DAT n` into a single-output `BitprobeTree n`. -/
def DAT.toBitprobeTree {n : Nat} (j : Fin n) : DAT n -> BitprobeTree n
  | .leaf writes =>
      match leafPatch writes j with
      | some b => .leaf b
      | none => .probe j (.leaf false) (.leaf true)
  | .probe idx l r => .probe idx (l.toBitprobeTree j) (r.toBitprobeTree j)

/-- `T.toBitprobeTree j` evaluates identically to coordinate `j` of `T.eval x`. -/
theorem DAT.toBitprobeTree_eval {n : Nat} (T : DAT n) (j : Fin n) (x : Fin n -> Bool) :
    (T.toBitprobeTree j).eval x = (T.eval x) j := by
  induction T with
  | leaf writes =>
      simp only [DAT.toBitprobeTree, DAT.eval, applyWrites_eq_leafPatch]
      cases hp : leafPatch writes j with
      | some b => rfl
      | none =>
          simp only [Option.getD_none, BitprobeTree.eval]
          cases x j <;> rfl
  | probe idx l r ihl ihr =>
      simp only [DAT.toBitprobeTree, BitprobeTree.eval, DAT.eval]
      cases x idx <;> simp [ihl, ihr]

/-- Projecting to `BitprobeTree n` adds at most one extra leaf read for unwritten bits. -/
theorem DAT.toBitprobeTree_depth_le {n : Nat} (T : DAT n) (j : Fin n) :
    (T.toBitprobeTree j).depth ≤ T.depth + 1 := by
  induction T with
  | leaf writes =>
      simp only [DAT.toBitprobeTree, DAT.depth]
      cases leafPatch writes j <;> simp [BitprobeTree.depth]
  | probe idx l r ihl ihr =>
      simp only [DAT.toBitprobeTree, BitprobeTree.depth, DAT.depth]
      omega

/-- Embed a single-bit `BitprobeTree n` as a `DAT n` writing coordinate `j`. -/
def DAT.ofBitprobeTree {n : Nat} (j : Fin n) : BitprobeTree n -> DAT n
  | .leaf b => .leaf [(j, b)]
  | .probe idx l r => .probe idx (DAT.ofBitprobeTree j l) (DAT.ofBitprobeTree j r)

/-- `DAT.ofBitprobeTree j tr` preserves depth. -/
theorem DAT.ofBitprobeTree_depth {n : Nat} (j : Fin n) (tr : BitprobeTree n) :
    (DAT.ofBitprobeTree j tr).depth = tr.depth := by
  induction tr with
  | leaf _ => rfl
  | probe _ _ _ ihl ihr => simp [DAT.ofBitprobeTree, DAT.depth, BitprobeTree.depth, ihl, ihr]

/-- `DAT.ofBitprobeTree j tr` preserves support. -/
theorem DAT.ofBitprobeTree_support {n : Nat} (j : Fin n) (tr : BitprobeTree n) :
    (DAT.ofBitprobeTree j tr).support = tr.support := by
  induction tr with
  | leaf _ => rfl
  | probe _ _ _ ihl ihr => simp [DAT.ofBitprobeTree, DAT.support, BitprobeTree.support, ihl, ihr]

/-- `DAT.ofBitprobeTree j tr` computes `tr.eval x` at coordinate `j`. -/
theorem DAT.ofBitprobeTree_eval_eq {n : Nat} (j : Fin n) (tr : BitprobeTree n)
    (x : Fin n -> Bool) :
    ((DAT.ofBitprobeTree j tr).eval x) j = tr.eval x := by
  induction tr with
  | leaf b => simp [DAT.ofBitprobeTree, DAT.eval, applyWrites, BitprobeTree.eval]
  | probe idx l r ihl ihr =>
      simp only [DAT.ofBitprobeTree, DAT.eval, BitprobeTree.eval]
      cases x idx <;> simp [ihl, ihr]

/-- `DAT.ofBitprobeTree j tr` leaves every coordinate `k != j` unchanged. -/
theorem DAT.ofBitprobeTree_eval_ne {n : Nat} (j : Fin n) (tr : BitprobeTree n)
    (x : Fin n -> Bool) {k : Fin n} (hk : k ≠ j) :
    ((DAT.ofBitprobeTree j tr).eval x) k = x k := by
  induction tr with
  | leaf b => simp [DAT.ofBitprobeTree, DAT.eval, applyWrites, hk]
  | probe idx l r ihl ihr =>
      simp only [DAT.ofBitprobeTree, DAT.eval]
      cases x idx <;> simp [ihl, ihr]

/-- A `DAT n` has no redundant repeated probes on any path given already-probed set `seen`. -/
def DAT.NoRedundantReadsUnder {n : Nat} (seen : Finset (Fin n)) : DAT n -> Prop
  | .leaf _ => True
  | .probe idx l r =>
      idx ∉ seen ∧
      l.NoRedundantReadsUnder (insert idx seen) ∧
      r.NoRedundantReadsUnder (insert idx seen)

/-- Root predicate: no coordinate is ever probed twice on any root-to-leaf path. -/
def DAT.NoRedundantReads {n : Nat} (T : DAT n) : Prop :=
  T.NoRedundantReadsUnder ∅

/-- Every leaf in `T` lies at exact depth `d`. -/
def DAT.UniformDepth {n : Nat} : Nat -> DAT n -> Prop
  | 0, .leaf _ => True
  | 0, .probe _ _ _ => False
  | _ + 1, .leaf _ => False
  | d + 1, .probe _ l r => l.UniformDepth d ∧ r.UniformDepth d

/-- Every `UniformDepth d` DAT has exact depth `d`. -/
theorem DAT.UniformDepth.depth_eq {n d : Nat} {T : DAT n} (h : T.UniformDepth d) :
    T.depth = d := by
  induction T generalizing d with
  | leaf _ =>
      cases d with
      | zero => rfl
      | succ _ => contradiction
  | probe _ _ _ ihl ihr =>
      cases d with
      | zero => contradiction
      | succ d =>
          rcases h with ⟨hl, hr⟩
          simp [DAT.depth, ihl hl, ihr hr, Nat.add_comm]

private def seenOfEnv {n : Nat} (env : Fin n -> Option Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (env i).isSome)

private def agreesWithEnv {n : Nat} (env : Fin n -> Option Bool) (x : Fin n -> Bool) : Prop :=
  ∀ i b, env i = some b -> x i = b

private theorem mem_seenOfEnv_iff {n : Nat} (env : Fin n -> Option Bool) (i : Fin n) :
    i ∈ seenOfEnv env ↔ (env i).isSome = true := by
  simp [seenOfEnv]

private theorem seenOfEnv_update {n : Nat} (env : Fin n -> Option Bool) (idx : Fin n) (b : Bool) :
    seenOfEnv (fun i => if i = idx then some b else env i) = insert idx (seenOfEnv env) := by
  ext i
  by_cases h : i = idx
  · subst h; simp [seenOfEnv]
  · simp [seenOfEnv, h]

private theorem agreesWithEnv_update {n : Nat} {env : Fin n -> Option Bool} {x : Fin n -> Bool}
    (hx : agreesWithEnv env x) {idx : Fin n} {b : Bool} (hxb : x idx = b) :
    agreesWithEnv (fun i => if i = idx then some b else env i) x := by
  intro i c hc
  by_cases h : i = idx
  · subst h; simp only [ite_true, Option.some.injEq] at hc; exact hc ▸ hxb
  · simp only [h, ↓reduceIte] at hc; exact hx i c hc

/-- Collapse redundant repeated probes along every path using the known probe environment `env`. -/
def DAT.collapseAux {n : Nat} (env : Fin n -> Option Bool) : DAT n -> DAT n
  | .leaf writes => .leaf writes
  | .probe idx l r =>
      match env idx with
      | some false => l.collapseAux env
      | some true => r.collapseAux env
      | none =>
          .probe idx
            (l.collapseAux (fun i => if i = idx then some false else env i))
            (r.collapseAux (fun i => if i = idx then some true else env i))

/-- Eliminate all redundant repeated probes on every root-to-leaf path (`Obs 11`, part 1). -/
def DAT.collapseRedundant {n : Nat} (T : DAT n) : DAT n :=
  T.collapseAux (fun _ => none)

private theorem collapseAux_eval {n : Nat} (T : DAT n) (env : Fin n -> Option Bool)
    (x : Fin n -> Bool) (hx : agreesWithEnv env x) :
    (T.collapseAux env).eval x = T.eval x := by
  induction T generalizing env with
  | leaf _ => rfl
  | probe idx l r ihl ihr =>
      simp only [DAT.collapseAux, DAT.eval]
      cases h : env idx with
      | some b =>
          have hxb : x idx = b := hx idx b h
          cases b <;> simp [hxb, ihl, ihr, hx]
      | none =>
          simp only [DAT.eval]
          cases hxb : x idx
          · exact ihl _ (agreesWithEnv_update hx hxb)
          · exact ihr _ (agreesWithEnv_update hx hxb)

private theorem collapseAux_noRedundant {n : Nat} (T : DAT n) (env : Fin n -> Option Bool) :
    (T.collapseAux env).NoRedundantReadsUnder (seenOfEnv env) := by
  induction T generalizing env with
  | leaf _ => simp [DAT.collapseAux, DAT.NoRedundantReadsUnder]
  | probe idx l r ihl ihr =>
      simp only [DAT.collapseAux]
      cases h : env idx with
      | some b => cases b <;> [exact ihl env; exact ihr env]
      | none =>
          refine ⟨?_, ?_, ?_⟩
          · rw [mem_seenOfEnv_iff, h]; decide
          · simpa [seenOfEnv_update] using ihl (fun i => if i = idx then some false else env i)
          · simpa [seenOfEnv_update] using ihr (fun i => if i = idx then some true else env i)

private theorem collapseAux_depth_le {n : Nat} (T : DAT n) (env : Fin n -> Option Bool) :
    (T.collapseAux env).depth ≤ T.depth := by
  induction T generalizing env with
  | leaf _ => simp [DAT.collapseAux]
  | probe idx l r ihl ihr =>
      simp only [DAT.collapseAux, DAT.depth]
      cases env idx with
      | some b =>
          cases b
          · dsimp only; exact le_trans (ihl env) (le_trans (le_max_left _ _) (Nat.le_add_left _ _))
          · dsimp only; exact le_trans (ihr env) (le_trans (le_max_right _ _) (Nat.le_add_left _ _))
      | none =>
          have hl := ihl (fun i => if i = idx then some false else env i)
          have hr := ihr (fun i => if i = idx then some true else env i)
          simp only [DAT.depth]
          omega

private theorem collapseAux_depth_add_card_le {n : Nat} (T : DAT n)
    (env : Fin n -> Option Bool) :
    (T.collapseAux env).depth + (seenOfEnv env).card ≤ n := by
  induction T generalizing env with
  | leaf _ =>
      simp only [DAT.collapseAux, DAT.depth, Nat.zero_add]
      simpa using (seenOfEnv env).card_le_univ
  | probe idx l r ihl ihr =>
      simp only [DAT.collapseAux]
      cases h : env idx with
      | some b =>
          cases b
          · exact ihl env
          · exact ihr env
      | none =>
          have hnot : idx ∉ seenOfEnv env := by rw [mem_seenOfEnv_iff, h]; decide
          have hl := ihl (fun i => if i = idx then some false else env i)
          have hr := ihr (fun i => if i = idx then some true else env i)
          rw [seenOfEnv_update, Finset.card_insert_of_notMem hnot] at hl hr
          simp only [DAT.depth]
          omega

/-- **Observation 11 (Part 1, Redundant-Read Collapse):** Every `DAT n` collapses to an
extensionally equivalent `DAT n` with no repeated path reads, depth `<= T.depth`, and `<= n`. -/
theorem obs11_collapse_redundant {n : Nat} (T : DAT n) :
    T.collapseRedundant.NoRedundantReads ∧
    T.collapseRedundant.depth ≤ T.depth ∧
    T.collapseRedundant.depth ≤ n ∧
    ∀ x, T.collapseRedundant.eval x = T.eval x := by
  have hseen : seenOfEnv (fun _ : Fin n => (none : Option Bool)) = ∅ := by
    ext i; simp [seenOfEnv]
  refine ⟨?_, collapseAux_depth_le T _, ?_, fun x => collapseAux_eval T _ x (fun _ _ h => by simp at h)⟩
  · simpa [DAT.collapseRedundant, DAT.NoRedundantReads, hseen] using
      collapseAux_noRedundant T (fun _ => none)
  · have h := collapseAux_depth_add_card_le T (fun _ => none)
    rw [hseen, Finset.card_empty, Nat.add_zero] at h
    exact h

/-- Pad a non-redundant `DAT n` of depth `<= d` to uniform depth `d` when `d + seen.card <= n`. -/
def DAT.padAux {n : Nat} (seen : Finset (Fin n)) (d : Nat) (T : DAT n)
    (hnr : T.NoRedundantReadsUnder seen) (hd : T.depth ≤ d) (hcap : d + seen.card ≤ n) :
    DAT n :=
  match d, T with
  | 0, .leaf writes => .leaf writes
  | 0, .probe _ _ _ => by simp [DAT.depth] at hd
  | d + 1, .leaf writes =>
      have hne : (Finset.univ \ seen).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff]
        have hsub : seen ∩ Finset.univ = seen := Finset.inter_univ _
        have hcard : seen.card ≤ n := by omega
        simp [hsub]; omega
      let idx := (Finset.univ \ seen).min' hne
      have hnot : idx ∉ seen := (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2
      have hcap' : d + (insert idx seen).card ≤ n := by
        rw [Finset.card_insert_of_notMem hnot]; omega
      let child := DAT.padAux (insert idx seen) d (.leaf writes) trivial
        (by simp [DAT.depth]) hcap'
      .probe idx child child
  | d + 1, .probe idx l r =>
      have hnot : idx ∉ seen := hnr.1
      have hcap' : d + (insert idx seen).card ≤ n := by
        rw [Finset.card_insert_of_notMem hnot]; omega
      have hl : l.depth ≤ d := by simp only [DAT.depth] at hd; omega
      have hr : r.depth ≤ d := by simp only [DAT.depth] at hd; omega
      .probe idx
        (DAT.padAux (insert idx seen) d l hnr.2.1 hl hcap')
        (DAT.padAux (insert idx seen) d r hnr.2.2 hr hcap')

private theorem padAux_eval {n : Nat} (seen : Finset (Fin n)) (d : Nat) (T : DAT n)
    (hnr : T.NoRedundantReadsUnder seen) (hd : T.depth ≤ d) (hcap : d + seen.card ≤ n)
    (x : Fin n -> Bool) :
    (DAT.padAux seen d T hnr hd hcap).eval x = T.eval x := by
  induction d generalizing seen T with
  | zero =>
      cases T with
      | leaf _ => rfl
      | probe _ _ _ => simp [DAT.depth] at hd
  | succ d ih =>
      cases T with
      | leaf writes =>
          simp only [DAT.padAux, DAT.eval]
          have hne : (Finset.univ \ seen).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff]
            have hsub : seen ∩ Finset.univ = seen := Finset.inter_univ _
            simp [hsub]; omega
          have hnot : (Finset.univ \ seen).min' hne ∉ seen :=
            (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2
          have hcap' : d + (insert ((Finset.univ \ seen).min' hne) seen).card ≤ n := by
            rw [Finset.card_insert_of_notMem hnot]; omega
          have ihc := ih (insert ((Finset.univ \ seen).min' hne) seen) (.leaf writes)
            trivial (by simp [DAT.depth]) hcap'
          cases x ((Finset.univ \ seen).min' hne) <;> simpa [DAT.eval] using ihc
      | probe idx l r =>
          simp only [DAT.padAux, DAT.eval]
          cases x idx
          · exact ih (insert idx seen) l hnr.2.1 (by simp [DAT.depth] at hd; omega) _
          · exact ih (insert idx seen) r hnr.2.2 (by simp [DAT.depth] at hd; omega) _

private theorem padAux_noRedundant {n : Nat} (seen : Finset (Fin n)) (d : Nat) (T : DAT n)
    (hnr : T.NoRedundantReadsUnder seen) (hd : T.depth ≤ d) (hcap : d + seen.card ≤ n) :
    (DAT.padAux seen d T hnr hd hcap).NoRedundantReadsUnder seen := by
  induction d generalizing seen T with
  | zero =>
      cases T with
      | leaf _ => simp [DAT.padAux, DAT.NoRedundantReadsUnder]
      | probe _ _ _ => simp [DAT.depth] at hd
  | succ d ih =>
      cases T with
      | leaf writes =>
          simp only [DAT.padAux, DAT.NoRedundantReadsUnder]
          have hne : (Finset.univ \ seen).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff]
            have hsub : seen ∩ Finset.univ = seen := Finset.inter_univ _
            simp [hsub]; omega
          have hnot : (Finset.univ \ seen).min' hne ∉ seen :=
            (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2
          have hcap' : d + (insert ((Finset.univ \ seen).min' hne) seen).card ≤ n := by
            rw [Finset.card_insert_of_notMem hnot]; omega
          have ihc := ih (insert ((Finset.univ \ seen).min' hne) seen) (.leaf writes)
            trivial (by simp [DAT.depth]) hcap'
          exact ⟨hnot, ihc, ihc⟩
      | probe idx l r =>
          simp only [DAT.padAux, DAT.NoRedundantReadsUnder]
          refine ⟨hnr.1, ?_, ?_⟩
          · exact ih (insert idx seen) l hnr.2.1 (by simp [DAT.depth] at hd; omega) _
          · exact ih (insert idx seen) r hnr.2.2 (by simp [DAT.depth] at hd; omega) _

private theorem padAux_uniform {n : Nat} (seen : Finset (Fin n)) (d : Nat) (T : DAT n)
    (hnr : T.NoRedundantReadsUnder seen) (hd : T.depth ≤ d) (hcap : d + seen.card ≤ n) :
    (DAT.padAux seen d T hnr hd hcap).UniformDepth d := by
  induction d generalizing seen T with
  | zero =>
      cases T with
      | leaf _ => simp [DAT.padAux, DAT.UniformDepth]
      | probe _ _ _ => simp [DAT.depth] at hd
  | succ d ih =>
      cases T with
      | leaf writes =>
          simp only [DAT.padAux, DAT.UniformDepth]
          have hne : (Finset.univ \ seen).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff]
            have hsub : seen ∩ Finset.univ = seen := Finset.inter_univ _
            simp [hsub]; omega
          have hnot : (Finset.univ \ seen).min' hne ∉ seen :=
            (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2
          have hcap' : d + (insert ((Finset.univ \ seen).min' hne) seen).card ≤ n := by
            rw [Finset.card_insert_of_notMem hnot]; omega
          have ihc := ih (insert ((Finset.univ \ seen).min' hne) seen) (.leaf writes)
            trivial (by simp [DAT.depth]) hcap'
          exact ⟨ihc, ihc⟩
      | probe idx l r =>
          simp only [DAT.padAux, DAT.UniformDepth]
          refine ⟨?_, ?_⟩
          · exact ih (insert idx seen) l hnr.2.1 (by simp [DAT.depth] at hd; omega) _
          · exact ih (insert idx seen) r hnr.2.2 (by simp [DAT.depth] at hd; omega) _

/-- **Observation 11 (Full Uniform-Depth Normalization):** Any `DAT n` with `T.depth <= L <= n`
(after optional redundant-read collapse) is equivalent to a non-redundant DAT of uniform depth `L`. -/
theorem obs11_uniform_depth {n L : Nat} (T : DAT n)
    (hL : T.collapseRedundant.depth ≤ L) (hLn : L ≤ n) :
    ∃ T' : DAT n,
      T'.UniformDepth L ∧
      T'.NoRedundantReads ∧
      T'.depth = L ∧
      ∀ x, T'.eval x = T.eval x := by
  obtain ⟨hnr, _, _, heval⟩ := obs11_collapse_redundant T
  have hnr' : T.collapseRedundant.NoRedundantReadsUnder ∅ := hnr
  let T' := DAT.padAux ∅ L T.collapseRedundant hnr' hL (by simpa using hLn)
  refine ⟨T', padAux_uniform ∅ L _ hnr' hL _, padAux_noRedundant ∅ L _ hnr' hL _, ?_, fun x => ?_⟩
  · exact (padAux_uniform ∅ L _ hnr' hL _).depth_eq
  · dsimp only [T']
    rw [padAux_eval, heval]

/-! ## Section 3: Hyperplane Faces, Space-Optimal Counters & Lemmas 12-15 -/

/-- A face of the `n`-dimensional hypercube `{0, 1}^n` given by fixed values `spec` (`Raskin Def 10`). -/
structure Face (n : Nat) : Type where
  spec : Fin n -> Option Bool
  deriving DecidableEq

/-- The full `n`-dimensional hypercube as a face. -/
def Face.top (n : Nat) : Face n := ⟨fun _ => none⟩

/-- Membership predicate `x in F` (`F` agrees with `x` on every fixed coordinate). -/
def Face.mem {n : Nat} (F : Face n) (x : Fin n -> Bool) : Prop :=
  ∀ i b, F.spec i = some b -> x i = b

/-- Decidable instance for `Face.mem`. -/
instance instDecidableFaceMem {n : Nat} (F : Face n) (x : Fin n -> Bool) :
    Decidable (F.mem x) :=
  decidable_of_iff (∀ i : Fin n, (F.spec i).all (fun b => x i == b) = true)
    (by
      constructor
      · intro h i b hi; have := h i; simp [hi] at this; exact this
      · intro h i; cases hs : F.spec i with
        | none => simp
        | some b => simp [h i b hs])

/-- The finite set of fixed coordinates of `F`. -/
def Face.fixedCoords {n : Nat} (F : Face n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (F.spec i).isSome)

/-- The finite set of free coordinates of `F`. -/
def Face.freeCoords {n : Nat} (F : Face n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (F.spec i).isNone)

/-- Canonical witness vertex in `F` (setting all free coordinates to `false`). -/
def Face.defaultVertex {n : Nat} (F : Face n) : Fin n -> Bool :=
  fun i => (F.spec i).getD false

/-- `F.defaultVertex` belongs to `F`. -/
theorem Face.defaultVertex_mem {n : Nat} (F : Face n) : F.mem F.defaultVertex := by
  intro i b h
  simp [Face.defaultVertex, h]

/-- The full hypercube face `Face.top n` has no fixed coordinates. -/
@[simp]
theorem Face.top_fixedCoords (n : Nat) : (Face.top n).fixedCoords = ∅ := by
  ext i; simp [Face.top, Face.fixedCoords]

/-- Every vertex belongs to `Face.top n`. -/
@[simp]
theorem Face.top_mem {n : Nat} (x : Fin n -> Bool) : (Face.top n).mem x := by
  intro i b h; simp [Face.top] at h

/-- Characterization of `i in F.fixedCoords`. -/
theorem Face.mem_fixedCoords_iff {n : Nat} (F : Face n) (i : Fin n) :
    i ∈ F.fixedCoords ↔ (F.spec i).isSome = true := by
  simp [Face.fixedCoords]

/-- Characterization of `i in F.freeCoords`. -/
theorem Face.mem_freeCoords_iff {n : Nat} (F : Face n) (i : Fin n) :
    i ∈ F.freeCoords ↔ F.spec i = none := by
  simp [Face.freeCoords]

/-- Fixed and free coordinates of a face are disjoint. -/
theorem Face.fixedCoords_disjoint_freeCoords {n : Nat} (F : Face n) :
    Disjoint F.fixedCoords F.freeCoords := by
  rw [Finset.disjoint_left]
  intro i hi hf
  rw [Face.mem_fixedCoords_iff] at hi
  rw [Face.mem_freeCoords_iff] at hf
  simp [hf] at hi

/-- Fixed and free coordinates partition `Finset.univ : Finset (Fin n)`. -/
theorem Face.fixedCoords_union_freeCoords {n : Nat} (F : Face n) :
    F.fixedCoords ∪ F.freeCoords = Finset.univ := by
  ext i
  simp only [Finset.mem_union, Finset.mem_univ, iff_true,
    Face.mem_fixedCoords_iff, Face.mem_freeCoords_iff]
  cases F.spec i <;> simp

/-- Sum of fixed and free coordinate counts equals `n`. -/
theorem Face.card_fixed_add_free {n : Nat} (F : Face n) :
    F.fixedCoords.card + F.freeCoords.card = n := by
  have h := Finset.card_union_of_disjoint F.fixedCoords_disjoint_freeCoords
  rw [F.fixedCoords_union_freeCoords, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- Flipping a free coordinate preserves membership in `F`. -/
theorem Face.mem_flipBit_of_free {n : Nat} {F : Face n} {x : Fin n -> Bool} {q : Fin n}
    (hx : F.mem x) (hq : q ∈ F.freeCoords) :
    F.mem (flipBit x q) := by
  intro i b hi
  have hne : i ≠ q := by
    intro heq
    subst heq
    rw [Face.mem_freeCoords_iff] at hq
    simp [hq] at hi
  rw [flipBit_of_ne x hne]
  exact hx i b hi

/-- Fix coordinate `idx` of `F` to `b`. -/
def Face.restrict {n : Nat} (F : Face n) (idx : Fin n) (b : Bool) : Face n :=
  ⟨fun i => if i = idx then some b else F.spec i⟩

/-- Restricting `idx` to `b` inserts `idx` into `fixedCoords`. -/
theorem Face.restrict_fixedCoords {n : Nat} (F : Face n) (idx : Fin n) (b : Bool) :
    (F.restrict idx b).fixedCoords = insert idx F.fixedCoords := by
  ext i
  simp only [Face.mem_fixedCoords_iff, Finset.mem_insert, Face.restrict]
  by_cases h : i = idx
  · subst h; simp
  · simp [h]

/-- Restricting an unfixed coordinate `idx` preserves all existing fixed coordinates of `F`. -/
theorem Face.restrict_spec_of_notMem {n : Nat} (F : Face n) (idx : Fin n) (b : Bool)
    (hnot : idx ∉ F.fixedCoords) {i : Fin n} {c : Bool} (hi : F.spec i = some c) :
    (F.restrict idx b).spec i = some c := by
  have hne : i ≠ idx := by
    intro heq
    subst heq
    apply hnot
    rw [Face.mem_fixedCoords_iff, hi]
    rfl
  simp [Face.restrict, hne, hi]

/-- Translate a face `F` by a leaf patch (preserving free coordinates). -/
def Face.translate {n : Nat} (F : Face n) (patch : Fin n -> Option Bool) : Face n :=
  ⟨fun i =>
    match F.spec i with
    | none => none
    | some b => some ((patch i).getD b)⟩

/-- Parallel translation preserves the fixed coordinate set of `F`. -/
theorem Face.translate_fixedCoords {n : Nat} (F : Face n) (patch : Fin n -> Option Bool) :
    (F.translate patch).fixedCoords = F.fixedCoords := by
  ext i
  simp only [Face.mem_fixedCoords_iff, Face.translate]
  cases F.spec i <;> simp

/-- Parallel translation preserves the free coordinate set of `F`. -/
theorem Face.translate_freeCoords {n : Nat} (F : Face n) (patch : Fin n -> Option Bool) :
    (F.translate patch).freeCoords = F.freeCoords := by
  ext i
  simp only [Face.mem_freeCoords_iff, Face.translate]
  cases F.spec i <;> simp

/-- Enumerate the `j`-th vertex of `F` (`j < 2 ^ F.freeCoords.card`) in lexicographic order. -/
noncomputable def Face.nthVertex {n : Nat} (F : Face n) (j : Fin (2 ^ F.freeCoords.card)) :
    Fin n -> Bool :=
  let e := F.freeCoords.orderIsoOfFin rfl
  let bits := natToBits F.freeCoords.card j.1
  fun i =>
    if h : i ∈ F.freeCoords then bits (e.symm ⟨i, h⟩)
    else (F.spec i).getD false

/-- Every enumerated vertex `F.nthVertex j` lies in `F`. -/
theorem Face.nthVertex_mem {n : Nat} (F : Face n) (j : Fin (2 ^ F.freeCoords.card)) :
    F.mem (F.nthVertex j) := by
  intro i b hi
  have hnot : i ∉ F.freeCoords := by
    rw [Face.mem_freeCoords_iff]
    simp [hi]
  simp [Face.nthVertex, hnot, hi]

/-- At free coordinate `(orderIsoOfFin r).1`, `F.nthVertex j` takes bit `r` of `j`. -/
theorem Face.nthVertex_free {n : Nat} (F : Face n) (j : Fin (2 ^ F.freeCoords.card))
    (r : Fin F.freeCoords.card) :
    let e := F.freeCoords.orderIsoOfFin rfl
    F.nthVertex j (e r).1 = natToBits F.freeCoords.card j.1 r := by
  intro e
  have hmem : (e r).1 ∈ F.freeCoords := (e r).2
  simp only [Face.nthVertex, hmem, ↓reduceDIte]
  have heq : (⟨(e r).1, hmem⟩ : F.freeCoords) = e r := Subtype.ext rfl
  rw [heq, e.symm_apply_apply]

/-- `F.nthVertex` is injective on `Fin (2 ^ F.freeCoords.card)`. -/
theorem Face.nthVertex_inj {n : Nat} (F : Face n) :
    Function.Injective F.nthVertex := by
  intro j₁ j₂ heq
  have hbits : natToBits F.freeCoords.card j₁.1 = natToBits F.freeCoords.card j₂.1 := by
    ext r
    rw [← F.nthVertex_free j₁ r, ← F.nthVertex_free j₂ r, heq]
  have hnat := congrArg bitsToNat hbits
  rw [bitsToNat_natToBits, bitsToNat_natToBits,
    Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hnat
  exact Fin.ext hnat

/-- `F.nthVertex` enumerates the vertices of `F` in strictly increasing lexicographic order. -/
theorem Face.nthVertex_strictMono {n : Nat} (F : Face n)
    {j₁ j₂ : Fin (2 ^ F.freeCoords.card)} (h : j₁ < j₂) :
    bitsToNat (F.nthVertex j₁) < bitsToNat (F.nthVertex j₂) := by
  let b₁ := natToBits F.freeCoords.card j₁.1
  let b₂ := natToBits F.freeCoords.card j₂.1
  have hblt : bitsToNat b₁ < bitsToNat b₂ := by
    rw [bitsToNat_natToBits, bitsToNat_natToBits,
      Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2]
    exact h
  obtain ⟨r, hr1, hr2, hhi⟩ := (bitsToNat_lt_iff b₁ b₂).mp hblt
  let e := F.freeCoords.orderIsoOfFin rfl
  refine (bitsToNat_lt_iff (F.nthVertex j₁) (F.nthVertex j₂)).mpr ⟨(e r).1, ?_, ?_, ?_⟩
  · simpa [e] using (F.nthVertex_free j₁ r).trans hr1
  · simpa [e] using (F.nthVertex_free j₂ r).trans hr2
  · intro k hk
    by_cases hkfree : k ∈ F.freeCoords
    · let s := e.symm ⟨k, hkfree⟩
      have hrs : r < s := by
        have hlt : e r < ⟨k, hkfree⟩ := hk
        simpa [s] using e.lt_symm_apply.mpr hlt
      have hk1 : F.nthVertex j₁ k = b₁ s := by simp [Face.nthVertex, hkfree, b₁, e, s]
      have hk2 : F.nthVertex j₂ k = b₂ s := by simp [Face.nthVertex, hkfree, b₂, e, s]
      rw [hk1, hk2]
      exact hhi s hrs
    · simp [Face.nthVertex, hkfree]

/-- Every member of `F` equals `F.nthVertex j` for some `j < 2 ^ F.freeCoords.card`. -/
theorem Face.exists_nthVertex_of_mem {n : Nat} (F : Face n) {x : Fin n -> Bool}
    (hx : F.mem x) :
    ∃ j : Fin (2 ^ F.freeCoords.card), F.nthVertex j = x := by
  let e := F.freeCoords.orderIsoOfFin rfl
  let j : Fin (2 ^ F.freeCoords.card) := bitsToFin (fun r => x (e r).1)
  refine ⟨j, ?_⟩
  ext i
  by_cases hfree : i ∈ F.freeCoords
  · have hnat : natToBits F.freeCoords.card j.1 = fun r => x (e r).1 := by
      dsimp [j, bitsToFin]
      exact natToBits_bitsToNat _
    simp only [Face.nthVertex, hfree, ↓reduceDIte, hnat]
    have heq : (e (e.symm ⟨i, hfree⟩)).1 = i := congrArg Subtype.val (e.apply_symm_apply _)
    rw [heq]
  · simp only [Face.nthVertex, hfree, ↓reduceDIte]
    have hnotNone : F.spec i ≠ none := by
      intro hn
      apply hfree
      rwa [Face.mem_freeCoords_iff]
    cases hs : F.spec i with
    | none => exact absurd hs hnotNone
    | some b => exact (hx i b hs).symm

/-- Space-optimal `n`-bit encoding (`Raskin Def 8`): bijection `Fin (2 ^ n) -> (Fin n -> Bool)`. -/
structure SpaceOptimalCounter (n : Nat) : Type where
  enc : Fin (2 ^ n) -> (Fin n -> Bool)
  enc_bijective : Function.Bijective enc

/-- Increment specification for `enc`: `inc (enc k) = enc (finRotate (2 ^ n) k)`. -/
def IsIncrementer {n : Nat} (enc : Fin (2 ^ n) -> (Fin n -> Bool))
    (inc : (Fin n -> Bool) -> (Fin n -> Bool)) : Prop :=
  ∀ k : Fin (2 ^ n), inc (enc k) = enc (finRotate (2 ^ n) k)

/-- Permutation on `Fin (2 ^ n)` induced by a space-optimal incrementer under binary order. -/
noncomputable def incPerm {n : Nat} (C : SpaceOptimalCounter n) : Equiv.Perm (Fin (2 ^ n)) :=
  let e : Fin (2 ^ n) ≃ Fin (2 ^ n) :=
    (Equiv.ofBijective C.enc C.enc_bijective).trans (bitsEquivFin n)
  (e.symm.trans (finRotate (2 ^ n))).trans e

/-- `incPerm C` agrees with `inc` on binary encodings whenever `IsIncrementer C.enc inc`. -/
theorem incPerm_apply_of_isIncrementer {n : Nat} (C : SpaceOptimalCounter n)
    {inc : (Fin n -> Bool) -> (Fin n -> Bool)} (hinc : IsIncrementer C.enc inc)
    (x : Fin n -> Bool) :
    incPerm C (bitsToFin x) = bitsToFin (inc x) := by
  let eEnc := Equiv.ofBijective C.enc C.enc_bijective
  let e := eEnc.trans (bitsEquivFin n)
  obtain ⟨k, rfl⟩ := C.enc_bijective.surjective x
  have h1 : e k = bitsToFin (C.enc k) := rfl
  have h2 : e.symm (bitsToFin (C.enc k)) = k := by
    rw [← h1]
    exact e.symm_apply_apply k
  change e (finRotate (2 ^ n) (e.symm (bitsToFin (C.enc k)))) = bitsToFin (inc (C.enc k))
  rw [h2, hinc k]
  rfl

/-- **Lemma 12 (`n >= 1` guard required):** For every `2^n`-state space-optimal counter with
`1 <= n`, the increment permutation is a single `2^n`-cycle and is therefore odd (`sign = -1`). -/
theorem lemma12_incPerm_sign_odd {n : Nat} (hn : 1 ≤ n) (C : SpaceOptimalCounter n) :
    Equiv.Perm.sign (incPerm C) = -1 := by
  unfold incPerm
  rw [Equiv.Perm.sign_symm_trans_trans, sign_finRotate]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
  have hodd : Odd (2 ^ n - 1) := by
    rw [hpow]
    refine ⟨2 ^ (n - 1) - 1, ?_⟩
    omega
  exact hodd.neg_one_pow

/-- Enumerate all `(face, writes)` leaves of a DAT starting at face `F`. -/
def DAT.leafList {n : Nat} (F : Face n) : DAT n -> List (Face n × List (Fin n × Bool))
  | .leaf writes => [(F, writes)]
  | .probe idx l r =>
      l.leafList (F.restrict idx false) ++ r.leafList (F.restrict idx true)

/-- A uniform depth-`d` DAT has exactly `2 ^ d` leaves in `DAT.leafList`. -/
theorem DAT.leafList_length {n d : Nat} {T : DAT n} (hu : T.UniformDepth d) (F : Face n) :
    (T.leafList F).length = 2 ^ d := by
  induction T generalizing d F with
  | leaf _ =>
      cases d with
      | zero => rfl
      | succ _ => contradiction
  | probe idx l r ihl ihr =>
      cases d with
      | zero => contradiction
      | succ d =>
          rcases hu with ⟨hl, hr⟩
          simp only [DAT.leafList, List.length_append, ihl hl, ihr hr, Nat.pow_succ]
          omega

/-- Under `NoRedundantReadsUnder`, every leaf face in `T.leafList F` extends `F.spec`. -/
theorem DAT.leafList_extends {n : Nat} (T : DAT n) (F : Face n)
    (hnr : T.NoRedundantReadsUnder F.fixedCoords)
    {G : Face n} {writes : List (Fin n × Bool)} (hmem : (G, writes) ∈ T.leafList F) :
    ∀ i b, F.spec i = some b -> G.spec i = some b := by
  induction T generalizing F with
  | leaf _ =>
      simp only [DAT.leafList, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, _⟩
      intro i b hi; exact hi
  | probe idx l r ihl ihr =>
      rcases hnr with ⟨hnot, hnrl, hnrr⟩
      have hcardL : (F.restrict idx false).fixedCoords = insert idx F.fixedCoords :=
        Face.restrict_fixedCoords F idx false
      have hcardR : (F.restrict idx true).fixedCoords = insert idx F.fixedCoords :=
        Face.restrict_fixedCoords F idx true
      simp only [DAT.leafList, List.mem_append] at hmem
      rcases hmem with hl | hr
      · intro i b hi
        rw [← hcardL] at hnrl
        exact ihl (F.restrict idx false) hnrl hl i b (F.restrict_spec_of_notMem idx false hnot hi)
      · intro i b hi
        rw [← hcardR] at hnrr
        exact ihr (F.restrict idx true) hnrr hr i b (F.restrict_spec_of_notMem idx true hnot hi)

/-- On any vertex `x` in leaf face `G`, `T.eval x` applies that leaf's `writes`. -/
theorem DAT.leafList_eval {n : Nat} (T : DAT n) (F : Face n)
    (hnr : T.NoRedundantReadsUnder F.fixedCoords)
    {G : Face n} {writes : List (Fin n × Bool)} (hmem : (G, writes) ∈ T.leafList F)
    {x : Fin n -> Bool} (hx : G.mem x) :
    T.eval x = applyWrites writes x := by
  induction T generalizing F with
  | leaf w =>
      simp only [DAT.leafList, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩
      rfl
  | probe idx l r ihl ihr =>
      rcases hnr with ⟨_, hnrl, hnrr⟩
      simp only [DAT.leafList, List.mem_append] at hmem
      simp only [DAT.eval]
      rcases hmem with hl | hr
      · have hnr' : l.NoRedundantReadsUnder (F.restrict idx false).fixedCoords := by
          rwa [Face.restrict_fixedCoords]
        have hspec : G.spec idx = some false :=
          l.leafList_extends (F.restrict idx false) hnr' hl idx false (by simp [Face.restrict])
        have hx0 : x idx = false := hx idx false hspec
        simp only [hx0, Bool.false_eq_true, ↓reduceIte]
        exact ihl (F.restrict idx false) hnr' hl
      · have hnr' : r.NoRedundantReadsUnder (F.restrict idx true).fixedCoords := by
          rwa [Face.restrict_fixedCoords]
        have hspec : G.spec idx = some true :=
          r.leafList_extends (F.restrict idx true) hnr' hr idx true (by simp [Face.restrict])
        have hx1 : x idx = true := hx idx true hspec
        simp only [hx1, ↓reduceIte]
        exact ihr (F.restrict idx true) hnr' hr

/-- Distinct leaves in `T.leafList F` handle pairwise disjoint faces. -/
theorem DAT.leafList_pairwise_disjoint {n : Nat} (T : DAT n) (F : Face n)
    (hnr : T.NoRedundantReadsUnder F.fixedCoords) :
    (T.leafList F).Pairwise (fun a b => ∀ x, ¬ (a.1.mem x ∧ b.1.mem x)) := by
  induction T generalizing F with
  | leaf _ => simp [DAT.leafList]
  | probe idx l r ihl ihr =>
      rcases hnr with ⟨_, hnrl, hnrr⟩
      have hnrL : l.NoRedundantReadsUnder (F.restrict idx false).fixedCoords := by
        rwa [Face.restrict_fixedCoords]
      have hnrR : r.NoRedundantReadsUnder (F.restrict idx true).fixedCoords := by
        rwa [Face.restrict_fixedCoords]
      simp only [DAT.leafList]
      refine List.pairwise_append.mpr ⟨ihl _ hnrL, ihr _ hnrR, ?_⟩
      intro a ha b hb x ⟨hax, hbx⟩
      have hfa : a.1.spec idx = some false :=
        l.leafList_extends _ hnrL ha idx false (by simp [Face.restrict])
      have hfb : b.1.spec idx = some true :=
        r.leafList_extends _ hnrR hb idx true (by simp [Face.restrict])
      have h0 : x idx = false := hax idx false hfa
      have h1 : x idx = true := hbx idx true hfb
      rw [h0] at h1
      contradiction

/-- Every vertex in `F` is handled by at least one leaf face in `T.leafList F`. -/
theorem DAT.leafList_mem_exists {n : Nat} (T : DAT n) (F : Face n)
    (hnr : T.NoRedundantReadsUnder F.fixedCoords) {x : Fin n -> Bool} (hx : F.mem x) :
    ∃ p ∈ T.leafList F, p.1.mem x := by
  induction T generalizing F with
  | leaf writes =>
      exact ⟨(F, writes), by simp [DAT.leafList], hx⟩
  | probe idx l r ihl ihr =>
      rcases hnr with ⟨_, hnrl, hnrr⟩
      by_cases hxi : x idx = true
      · have hnrR : r.NoRedundantReadsUnder (F.restrict idx true).fixedCoords := by
          rwa [Face.restrict_fixedCoords]
        have hxR : (F.restrict idx true).mem x := by
          intro i b hi
          by_cases h : i = idx
          · subst h; simp [Face.restrict] at hi; rw [hi]; exact hxi
          · simp [Face.restrict, h] at hi; exact hx i b hi
        obtain ⟨p, hp, hpx⟩ := ihr (F.restrict idx true) hnrR hxR
        exact ⟨p, by simp [DAT.leafList, hp], hpx⟩
      · have hxf : x idx = false := Bool.eq_false_iff.mpr hxi
        have hnrL : l.NoRedundantReadsUnder (F.restrict idx false).fixedCoords := by
          rwa [Face.restrict_fixedCoords]
        have hxL : (F.restrict idx false).mem x := by
          intro i b hi
          by_cases h : i = idx
          · subst h; simp [Face.restrict] at hi; rw [hi]; exact hxf
          · simp [Face.restrict, h] at hi; exact hx i b hi
        obtain ⟨p, hp, hpx⟩ := ihl (F.restrict idx false) hnrL hxL
        exact ⟨p, by simp [DAT.leafList, hp], hpx⟩

/-- **Lemma 13:** Under `NoRedundantReadsUnder F.fixedCoords` and `UniformDepth d`, every leaf
`(G, writes)` in `T.leafList F` has `G.fixedCoords.card = F.fixedCoords.card + d`. -/
theorem lemma13_leafList_fixed_card {n d : Nat} {T : DAT n} (F : Face n)
    (hnr : T.NoRedundantReadsUnder F.fixedCoords) (hu : T.UniformDepth d)
    {G : Face n} {writes : List (Fin n × Bool)} (hmem : (G, writes) ∈ T.leafList F) :
    G.fixedCoords.card = F.fixedCoords.card + d := by
  induction T generalizing d F with
  | leaf _ =>
      cases d with
      | zero =>
          simp only [DAT.leafList, List.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, _⟩
          simp
      | succ _ => contradiction
  | probe idx l r ihl ihr =>
      cases d with
      | zero => contradiction
      | succ d =>
          rcases hnr with ⟨hnot, hnrl, hnrr⟩
          rcases hu with ⟨hl, hr⟩
          have hcardL : (F.restrict idx false).fixedCoords.card = F.fixedCoords.card + 1 := by
            rw [Face.restrict_fixedCoords, Finset.card_insert_of_notMem hnot]
          have hcardR : (F.restrict idx true).fixedCoords.card = F.fixedCoords.card + 1 := by
            rw [Face.restrict_fixedCoords, Finset.card_insert_of_notMem hnot]
          simp only [DAT.leafList, List.mem_append] at hmem
          rcases hmem with hlmem | hrmem
          · have hnrL : l.NoRedundantReadsUnder (F.restrict idx false).fixedCoords := by
              rwa [Face.restrict_fixedCoords]
            have h := ihl (F.restrict idx false) hnrL hl hlmem
            rw [h, hcardL]; omega
          · have hnrR : r.NoRedundantReadsUnder (F.restrict idx true).fixedCoords := by
              rwa [Face.restrict_fixedCoords]
            have h := ihr (F.restrict idx true) hnrR hr hrmem
            rw [h, hcardR]; omega

/-- Non-uniform bound: each leaf face in `T.leafList F` has at most `F.fixedCoords.card + T.depth` fixed coordinates. -/
theorem DAT.leafList_fixed_card_le {n : Nat} {T : DAT n} (F : Face n)
    (hnr : T.NoRedundantReadsUnder F.fixedCoords)
    {G : Face n} {writes : List (Fin n × Bool)} (hmem : (G, writes) ∈ T.leafList F) :
    G.fixedCoords.card ≤ F.fixedCoords.card + T.depth := by
  induction T generalizing F with
  | leaf _ =>
      simp only [DAT.leafList, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, _⟩
      simp [DAT.depth]
  | probe idx l r ihl ihr =>
      rcases hnr with ⟨hnot, hnrl, hnrr⟩
      have hcardL : (F.restrict idx false).fixedCoords.card = F.fixedCoords.card + 1 := by
        rw [Face.restrict_fixedCoords, Finset.card_insert_of_notMem hnot]
      have hcardR : (F.restrict idx true).fixedCoords.card = F.fixedCoords.card + 1 := by
        rw [Face.restrict_fixedCoords, Finset.card_insert_of_notMem hnot]
      simp only [DAT.leafList, List.mem_append] at hmem
      simp only [DAT.depth]
      rcases hmem with hlmem | hrmem
      · have hnrL : l.NoRedundantReadsUnder (F.restrict idx false).fixedCoords := by
          rwa [Face.restrict_fixedCoords]
        have h := ihl (F.restrict idx false) hnrL hlmem
        rw [hcardL] at h
        omega
      · have hnrR : r.NoRedundantReadsUnder (F.restrict idx true).fixedCoords := by
          rwa [Face.restrict_fixedCoords]
        have h := ihr (F.restrict idx true) hnrR hrmem
        rw [hcardR] at h
        omega

/-- **Lemma 14:** If `T.eval` is injective and `T` has no redundant reads, then every coordinate
assigned in a leaf of `T` is fixed along the path to that leaf. -/
theorem lemma14_write_only_fixed {n : Nat} {T : DAT n} (hinj : Function.Injective T.eval)
    (F : Face n) (hnr : T.NoRedundantReadsUnder F.fixedCoords)
    {G : Face n} {writes : List (Fin n × Bool)} (hmem : (G, writes) ∈ T.leafList F)
    (i : Fin n) (hwrite : (leafPatch writes i).isSome = true) :
    i ∈ G.fixedCoords := by
  by_contra hnot
  have hfree : i ∈ G.freeCoords := by
    have hu := Finset.mem_univ i
    rw [← G.fixedCoords_union_freeCoords, Finset.mem_union] at hu
    exact hu.resolve_left hnot
  let x := G.defaultVertex
  let x' := flipBit x i
  have hx : G.mem x := G.defaultVertex_mem
  have hx' : G.mem x' := Face.mem_flipBit_of_free hx hfree
  have hev1 : T.eval x = applyWrites writes x := T.leafList_eval F hnr hmem hx
  have hev2 : T.eval x' = applyWrites writes x' := T.leafList_eval F hnr hmem hx'
  have heq_out : applyWrites writes x = applyWrites writes x' := by
    ext j
    rw [applyWrites_eq_leafPatch, applyWrites_eq_leafPatch]
    by_cases hij : j = i
    · subst hij
      cases hp : leafPatch writes j with
      | none => simp [hp] at hwrite
      | some c => rfl
    · have hxj : x j = x' j := (flipBit_of_ne x hij).symm
      rw [hxj]
  have hxe : x = x' := hinj (hev1.trans (heq_out.trans hev2.symm))
  exact flipBit_ne x i hxe.symm

/-- **Lemma 15:** If `T.eval` is injective and non-redundant, then each leaf `G`'s image under
`T.eval` is the parallel-translated face `G.translate (leafPatch writes)`, and `T.eval` sends
the `j`-th vertex of `G` to the `j`-th vertex of its translated image. -/
theorem lemma15_translate_face {n : Nat} {T : DAT n} (hinj : Function.Injective T.eval)
    (F : Face n) (hnr : T.NoRedundantReadsUnder F.fixedCoords)
    {G : Face n} {writes : List (Fin n × Bool)} (hmem : (G, writes) ∈ T.leafList F) :
    let G' := G.translate (leafPatch writes)
    G'.fixedCoords = G.fixedCoords ∧
    G'.freeCoords = G.freeCoords ∧
    (∀ x, G.mem x -> G'.mem (T.eval x)) ∧
    (∀ y, G'.mem y -> ∃ x, G.mem x ∧ T.eval x = y) ∧
    (∀ j : Fin (2 ^ G.freeCoords.card),
      T.eval (G.nthVertex j) = G'.nthVertex (Fin.cast (by rw [G.translate_freeCoords]) j)) := by
  intro G'
  have honly : ∀ i, (leafPatch writes i).isSome = true -> i ∈ G.fixedCoords :=
    fun i hi => lemma14_write_only_fixed hinj F hnr hmem i hi
  have hnone_of_free : ∀ i ∈ G.freeCoords, leafPatch writes i = none := by
    intro i hfree
    cases hp : leafPatch writes i with
    | none => rfl
    | some b =>
        have hfix := honly i (by simp [hp])
        exact absurd hfix (Finset.disjoint_right.mp G.fixedCoords_disjoint_freeCoords hfree)
  refine ⟨G.translate_fixedCoords _, G.translate_freeCoords _, ?_, ?_, ?_⟩
  · intro x hx i b hi
    rw [T.leafList_eval F hnr hmem hx, applyWrites_eq_leafPatch]
    dsimp [G', Face.translate] at hi
    cases hs : G.spec i with
    | none => simp [hs] at hi
    | some c =>
        simp [hs] at hi
        rw [hx i c hs, hi]
  · intro y hy
    let x : Fin n -> Bool := fun i =>
      match G.spec i with
      | none => y i
      | some c => c
    have hx : G.mem x := by intro i c hs; simp [x, hs]
    refine ⟨x, hx, ?_⟩
    rw [T.leafList_eval F hnr hmem hx]
    ext i
    rw [applyWrites_eq_leafPatch]
    cases hs : G.spec i with
    | none =>
        have hfree : i ∈ G.freeCoords := (G.mem_freeCoords_iff i).mpr hs
        rw [hnone_of_free i hfree]
        simp [x, hs]
    | some c =>
        have hyb := hy i ((leafPatch writes i).getD c) (by simp [G', Face.translate, hs])
        simp [x, hs, ← hyb]
  · intro j
    rw [T.leafList_eval F hnr hmem (G.nthVertex_mem j)]
    ext i
    rw [applyWrites_eq_leafPatch]
    by_cases hfree : i ∈ G.freeCoords
    · have hfree' : i ∈ G'.freeCoords := by rwa [G.translate_freeCoords]
      rw [hnone_of_free i hfree, Option.getD_none]
      simp only [Face.nthVertex, hfree, hfree', ↓reduceDIte]
      have hval_eq : ∀ (S₁ S₂ : Finset (Fin n)) (hs : S₁ = S₂)
          (h1 : i ∈ S₁) (h2 : i ∈ S₂),
          ((S₁.orderIsoOfFin rfl).symm ⟨i, h1⟩).1 =
            ((S₂.orderIsoOfFin rfl).symm ⟨i, h2⟩).1 := by
        intro S₁ S₂ hs h1 h2; subst hs; rfl
      have hcard_eq : G.freeCoords.card = G'.freeCoords.card :=
        congrArg Finset.card (G.translate_freeCoords _).symm
      have hv := hval_eq G.freeCoords G'.freeCoords (G.translate_freeCoords _).symm hfree hfree'
      simp only [natToBits, hv]
      rfl
    · have hfree' : i ∉ G'.freeCoords := by rwa [G.translate_freeCoords]
      simp only [Face.nthVertex, hfree, hfree', ↓reduceDIte]
      have hnotNone : G.spec i ≠ none := by
        intro hn; apply hfree; rwa [G.mem_freeCoords_iff]
      cases hs : G.spec i with
      | none => exact absurd hs hnotNone
      | some c => simp [G', Face.translate, hs]

/-! ## Section 4: `Defs 16-17`, `Lemmas 18-22`, `Theorem 23` & `Theorem 24` -/

/-- Block index `k / 2 ^ (n - L) < 2 ^ L` for a uniform depth-`L` face partition (`L <= n`). -/
def blkIndex {n L : Nat} (hLn : L ≤ n) (k : Fin (2 ^ n)) : Fin (2 ^ L) :=
  ⟨k.1 / 2 ^ (n - L), by
    apply Nat.div_lt_of_lt_mul
    have hpow : 2 ^ n = 2 ^ L * 2 ^ (n - L) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hLn]
    rw [Nat.mul_comm, ← hpow]
    exact k.2⟩

/-- Within-face offset `k % 2 ^ (n - L) < 2 ^ (n - L)`. -/
def offIndex {n L : Nat} (k : Fin (2 ^ n)) : Fin (2 ^ (n - L)) :=
  ⟨k.1 % 2 ^ (n - L), Nat.mod_lt k.1 (Nat.two_pow_pos (n - L))⟩

/-- Decomposition identity `(blkIndex hLn k) * 2 ^ (n - L) + offIndex k = k`. -/
theorem blk_off_decomp {n L : Nat} (hLn : L ≤ n) (k : Fin (2 ^ n)) :
    (blkIndex hLn k).1 * 2 ^ (n - L) + (offIndex (n := n) (L := L) k).1 = k.1 := by
  dsimp [blkIndex, offIndex]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod k.1 (2 ^ (n - L))

/-- Lexicographic order on `Fin (2 ^ n)` matches `(blkIndex, offIndex)` pairs. -/
theorem blk_off_lt_iff {n L : Nat} (hLn : L ≤ n) (x y : Fin (2 ^ n)) :
    x < y ↔ blkIndex hLn x < blkIndex hLn y ∨
      (blkIndex hLn x = blkIndex hLn y ∧
        offIndex (n := n) (L := L) x < offIndex (n := n) (L := L) y) := by
  have hx := blk_off_decomp hLn x
  have hy := blk_off_decomp hLn y
  have hox : (offIndex (n := n) (L := L) x).1 < 2 ^ (n - L) := (offIndex x).2
  have hoy : (offIndex (n := n) (L := L) y).1 < 2 ^ (n - L) := (offIndex y).2
  have hlt_blk : ∀ a b : Fin (2 ^ n), blkIndex hLn a < blkIndex hLn b -> a < b := by
    intro a b hab
    have ha := blk_off_decomp hLn a
    have hb := blk_off_decomp hLn b
    have hoa : (offIndex (n := n) (L := L) a).1 < 2 ^ (n - L) := (offIndex a).2
    have h1 : (blkIndex hLn a).1 + 1 ≤ (blkIndex hLn b).1 := hab
    have hmul : ((blkIndex hLn a).1 + 1) * 2 ^ (n - L) ≤ (blkIndex hLn b).1 * 2 ^ (n - L) :=
      Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at hmul
    change a.1 < b.1
    omega
  constructor
  · intro hlt
    rcases lt_trichotomy (blkIndex hLn x) (blkIndex hLn y) with hlt_b | heq_b | hgt_b
    · exact Or.inl hlt_b
    · right
      refine ⟨heq_b, ?_⟩
      have hb : (blkIndex hLn x).1 = (blkIndex hLn y).1 := congrArg Fin.val heq_b
      change (offIndex (n := n) (L := L) x).1 < (offIndex (n := n) (L := L) y).1
      have hxy : x.1 < y.1 := hlt
      rw [← hx, ← hy, hb] at hxy
      exact Nat.lt_of_add_lt_add_left hxy
    · exact absurd (hlt_blk y x hgt_b) (lt_asymm hlt)
  · rintro (hlt | ⟨heq, holt⟩)
    · exact hlt_blk x y hlt
    · have hb : (blkIndex hLn x).1 = (blkIndex hLn y).1 := congrArg Fin.val heq
      have ho : (offIndex (n := n) (L := L) x).1 < (offIndex (n := n) (L := L) y).1 := holt
      change x.1 < y.1
      rw [← hx, ← hy, hb]
      exact Nat.add_lt_add_left ho _

/-- Combine block `i` and offset `j` back into `Fin (2 ^ n)`. -/
def mkBlkOff {n L : Nat} (hLn : L ≤ n) (i : Fin (2 ^ L)) (j : Fin (2 ^ (n - L))) :
    Fin (2 ^ n) :=
  ⟨i.1 * 2 ^ (n - L) + j.1, by
    have hpow : 2 ^ n = 2 ^ L * 2 ^ (n - L) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hLn]
    have hmul : (i.1 + 1) * 2 ^ (n - L) ≤ 2 ^ L * 2 ^ (n - L) :=
      Nat.mul_le_mul_right _ i.2
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

/-- Block projection of `mkBlkOff hLn i j` recovers `i`. -/
theorem blkIndex_mkBlkOff {n L : Nat} (hLn : L ≤ n) (i : Fin (2 ^ L)) (j : Fin (2 ^ (n - L))) :
    blkIndex hLn (mkBlkOff hLn i j) = i := by
  ext
  dsimp [blkIndex, mkBlkOff]
  rw [Nat.mul_comm i.1 _, Nat.mul_add_div (Nat.two_pow_pos (n - L)),
    Nat.div_eq_of_lt j.2, Nat.add_zero]

/-- Offset projection of `mkBlkOff hLn i j` recovers `j`. -/
theorem offIndex_mkBlkOff {n L : Nat} (hLn : L ≤ n) (i : Fin (2 ^ L)) (j : Fin (2 ^ (n - L))) :
    offIndex (n := n) (L := L) (mkBlkOff hLn i j) = j := by
  ext
  dsimp [offIndex, mkBlkOff]
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]

/-- Map `i * 2^(n - L) + j` to the `j`-th lexicographic vertex of face `G i` (`Raskin Def 17`). -/
noncomputable def facePartitionFun {n L : Nat} (hLn : L ≤ n) (G : Fin (2 ^ L) -> Face n)
    (hfree : ∀ i, (G i).freeCoords.card = n - L) (k : Fin (2 ^ n)) : Fin (2 ^ n) :=
  let i := blkIndex hLn k
  let j := offIndex (n := n) (L := L) k
  bitsToFin ((G i).nthVertex (Fin.cast (congrArg (2 ^ ·) (hfree i).symm) j))

/-- `facePartitionFun` is injective whenever faces `G i` are pairwise disjoint. -/
theorem facePartitionFun_inj {n L : Nat} (hLn : L ≤ n) (G : Fin (2 ^ L) -> Face n)
    (hfree : ∀ i, (G i).freeCoords.card = n - L)
    (hdisj : ∀ i₁ i₂, i₁ ≠ i₂ -> ∀ x, ¬ ((G i₁).mem x ∧ (G i₂).mem x)) :
    Function.Injective (facePartitionFun hLn G hfree) := by
  intro k₁ k₂ heq
  dsimp only [facePartitionFun] at heq
  have hx := bitsToFin_inj heq
  have hm1 := Face.nthVertex_mem (G (blkIndex hLn k₁))
    (Fin.cast (congrArg (2 ^ ·) (hfree (blkIndex hLn k₁)).symm) (offIndex (n := n) (L := L) k₁))
  have hm2 := Face.nthVertex_mem (G (blkIndex hLn k₂))
    (Fin.cast (congrArg (2 ^ ·) (hfree (blkIndex hLn k₂)).symm) (offIndex (n := n) (L := L) k₂))
  rw [← hx] at hm2
  have hblk : blkIndex hLn k₁ = blkIndex hLn k₂ := by
    by_contra hne
    exact hdisj _ _ hne _ ⟨hm1, hm2⟩
  have hoff_val : ∀ (i₁ i₂ : Fin (2 ^ L)) (j₁ j₂ : Fin (2 ^ (n - L)))
      (heqi : i₁ = i₂)
      (hnth : (G i₁).nthVertex (Fin.cast (congrArg (2 ^ ·) (hfree i₁).symm) j₁) =
        (G i₂).nthVertex (Fin.cast (congrArg (2 ^ ·) (hfree i₂).symm) j₂)),
      j₁ = j₂ := by
    intro i₁ i₂ j₁ j₂ heqi hnth
    subst heqi
    have hcast : (Fin.cast (congrArg (2 ^ ·) (hfree i₁).symm) j₁).1 =
        (Fin.cast (congrArg (2 ^ ·) (hfree i₁).symm) j₂).1 :=
      congrArg Fin.val ((G i₁).nthVertex_inj hnth)
    exact Fin.ext hcast
  have hoff := hoff_val (blkIndex hLn k₁) (blkIndex hLn k₂)
    (offIndex (n := n) (L := L) k₁) (offIndex (n := n) (L := L) k₂) hblk hx
  apply Fin.ext
  rw [← blk_off_decomp hLn k₁, ← blk_off_decomp hLn k₂, hblk, hoff]

/-- Permutation of `{0, 1}^n` enumerating a disjoint family of `2^L` faces in lexicographic
order (`Raskin Def 17`, covering both `Before` and `After`). -/
noncomputable def facePartitionPerm {n L : Nat} (hLn : L ≤ n) (G : Fin (2 ^ L) -> Face n)
    (hfree : ∀ i, (G i).freeCoords.card = n - L)
    (hdisj : ∀ i₁ i₂, i₁ ≠ i₂ -> ∀ x, ¬ ((G i₁).mem x ∧ (G i₂).mem x)) :
    Equiv.Perm (Fin (2 ^ n)) :=
  Equiv.ofBijective (facePartitionFun hLn G hfree)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨facePartitionFun_inj hLn G hfree hdisj, rfl⟩)

/-- Evaluation formula for `facePartitionPerm`. -/
theorem facePartitionPerm_apply {n L : Nat} (hLn : L ≤ n) (G : Fin (2 ^ L) -> Face n)
    (hfree : ∀ i, (G i).freeCoords.card = n - L)
    (hdisj : ∀ i₁ i₂, i₁ ≠ i₂ -> ∀ x, ¬ ((G i₁).mem x ∧ (G i₂).mem x))
    (k : Fin (2 ^ n)) :
    facePartitionPerm hLn G hfree hdisj k =
      bitsToFin ((G (blkIndex hLn k)).nthVertex (Fin.cast (congrArg (2 ^ ·) (hfree (blkIndex hLn k)).symm)
        (offIndex (n := n) (L := L) k))) :=
  rfl

/-- **Lemma 19:** Within any single face of a `facePartitionPerm`, vertices are enumerated in
increasing lexicographic order (`x < y` in the same block implies `sigma x < sigma y`). -/
theorem lemma19_no_same_face_inversions {n L : Nat} (hLn : L ≤ n) (G : Fin (2 ^ L) -> Face n)
    (hfree : ∀ i, (G i).freeCoords.card = n - L)
    (hdisj : ∀ i₁ i₂, i₁ ≠ i₂ -> ∀ x, ¬ ((G i₁).mem x ∧ (G i₂).mem x))
    {x y : Fin (2 ^ n)} (hxy : x < y) (hblk : blkIndex hLn x = blkIndex hLn y) :
    facePartitionPerm hLn G hfree hdisj x < facePartitionPerm hLn G hfree hdisj y := by
  have hoff : offIndex (n := n) (L := L) x < offIndex (n := n) (L := L) y := by
    rcases (blk_off_lt_iff hLn x y).mp hxy with hlt | ⟨_, ho⟩
    · exact absurd hblk hlt.ne
    · exact ho
  simp only [facePartitionPerm_apply]
  change bitsToNat ((G (blkIndex hLn x)).nthVertex _) <
    bitsToNat ((G (blkIndex hLn y)).nthVertex _)
  generalize blkIndex hLn x = ix at hblk hoff ⊢
  subst hblk
  exact (G (blkIndex hLn y)).nthVertex_strictMono hoff

/-- **Note 21:** Decreasing block order (`blk y < blk x`) cannot occur in an ordered pair `x < y`. -/
theorem note21_no_decreasing_block_inversions {n L : Nat} (hLn : L ≤ n) {x y : Fin (2 ^ n)}
    (hblk : blkIndex hLn y < blkIndex hLn x) : ¬ (x < y) := by
  intro hxy
  rcases (blk_off_lt_iff hLn x y).mp hxy with hlt | ⟨heq, _⟩
  · exact absurd hlt (lt_asymm hblk)
  · rw [heq] at hblk; exact lt_irrefl _ hblk

/-- **Disjoint Faces Common Free Coordinates (`2 * L < n`):** Two disjoint faces with at most
`L` fixed coordinates share at least `1` opposing fixed coordinate, leaving at most `n - 2`
total fixed coordinates and at least `2` common free coordinates. -/
theorem disjoint_faces_common_free {n L : Nat} (A B : Face n)
    (hdisj : ∀ x, ¬ (A.mem x ∧ B.mem x))
    (hA : A.fixedCoords.card ≤ L) (hB : B.fixedCoords.card ≤ L) (h2L : 2 * L < n) :
    (A.fixedCoords ∩ B.fixedCoords).Nonempty ∧
    (A.fixedCoords ∪ B.fixedCoords).card ≤ n - 2 ∧
    2 ≤ (A.freeCoords ∩ B.freeCoords).card := by
  have hshared : (A.fixedCoords ∩ B.fixedCoords).Nonempty := by
    by_contra hnone
    rw [Finset.not_nonempty_iff_eq_empty] at hnone
    let x : Fin n -> Bool := fun i =>
      match A.spec i with
      | some a => a
      | none => (B.spec i).getD false
    have hxA : A.mem x := by intro i a ha; simp [x, ha]
    have hxB : B.mem x := by
      intro i b hb
      cases ha : A.spec i with
      | none => simp [x, ha, hb]
      | some a =>
          exfalso
          have hi : i ∈ A.fixedCoords ∩ B.fixedCoords := by
            simp [Face.mem_fixedCoords_iff, ha, hb]
          rw [hnone] at hi
          exact Finset.notMem_empty i hi
    exact hdisj x ⟨hxA, hxB⟩
  have h1 : 1 ≤ (A.fixedCoords ∩ B.fixedCoords).card := Finset.card_pos.mpr hshared
  have h1L : 1 ≤ L := by
    have : (A.fixedCoords ∩ B.fixedCoords).card ≤ A.fixedCoords.card :=
      Finset.card_le_card Finset.inter_subset_left
    omega
  have hunion_add := Finset.card_union_add_card_inter A.fixedCoords B.fixedCoords
  have hunion : (A.fixedCoords ∪ B.fixedCoords).card ≤ n - 2 := by omega
  have hcomp : A.freeCoords ∩ B.freeCoords = Finset.univ \ (A.fixedCoords ∪ B.fixedCoords) := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
      true_and, Face.mem_freeCoords_iff, Face.mem_fixedCoords_iff]
    cases A.spec i <;> cases B.spec i <;> simp
  have hfree : 2 ≤ (A.freeCoords ∩ B.freeCoords).card := by
    rw [hcomp, Finset.card_sdiff]
    have hsub : (A.fixedCoords ∪ B.fixedCoords) ∩ Finset.univ =
        A.fixedCoords ∪ B.fixedCoords := Finset.inter_univ _
    simp [hsub]
    omega
  exact ⟨hshared, hunion, hfree⟩

private theorem even_card_of_involution {α : Type*} (S : Finset α)
    (code : α -> Nat) (hcode : Function.Injective code)
    (φ : α -> α) (hmem : ∀ a ∈ S, φ a ∈ S)
    (hinv : ∀ a ∈ S, φ (φ a) = a) (hne : ∀ a ∈ S, φ a ≠ a) :
    Even S.card := by
  classical
  let S₁ := S.filter (fun a => code a < code (φ a))
  let S₂ := S.filter (fun a => code (φ a) < code a)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [S₁, S₂, Finset.mem_filter] at ha1 ha2
    omega
  have hunion : S₁ ∪ S₂ = S := by
    ext a
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro ha
      have hne_code : code a ≠ code (φ a) := fun h => hne a ha (hcode h).symm
      rcases lt_or_gt_of_ne hne_code with h | h
      · exact Or.inl ⟨ha, h⟩
      · exact Or.inr ⟨ha, h⟩
  have hcard_eq : S₁.card = S₂.card := by
    refine Finset.card_bij (fun a _ => φ a) ?_ ?_ ?_
    · intro a ha
      simp only [S₁, S₂, Finset.mem_filter] at ha ⊢
      refine ⟨hmem a ha.1, ?_⟩
      rw [hinv a ha.1]
      exact ha.2
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [S₁, Finset.mem_filter] at ha₁ ha₂
      have := congrArg φ heq
      rwa [hinv a₁ ha₁.1, hinv a₂ ha₂.1] at this
    · intro b hb
      simp only [S₂, Finset.mem_filter] at hb
      refine ⟨φ b, ?_, hinv b hb.1⟩
      simp only [S₁, Finset.mem_filter]
      refine ⟨hmem b hb.1, ?_⟩
      rw [hinv b hb.1]
      exact hb.2
  rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq]
  exact ⟨S₁.card, by ring⟩

/-- **Lemma 20:** For any two disjoint faces `A, B` with at most `L` fixed coordinates and
`2 * L < n`, the number of inverted pairs `(u, v)` (`u in A`, `v in B`, `v < u`) is even. -/
theorem lemma20_even_cross_inversions {n L : Nat} (A B : Face n)
    (hdisj : ∀ x, ¬ (A.mem x ∧ B.mem x))
    (hA : A.fixedCoords.card ≤ L) (hB : B.fixedCoords.card ≤ L) (h2L : 2 * L < n) :
    Even (Finset.univ.filter (fun uv : (Fin n -> Bool) × (Fin n -> Bool) =>
      A.mem uv.1 ∧ B.mem uv.2 ∧ bitsToNat uv.2 < bitsToNat uv.1)).card := by
  classical
  let C := A.freeCoords ∩ B.freeCoords
  have hCcard : 2 ≤ C.card := (disjoint_faces_common_free A B hdisj hA hB h2L).2.2
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  let p := C.min' hCne
  have hpC : p ∈ C := Finset.min'_mem C hCne
  have hq_exists : ∃ q ∈ C, p < q := by
    have hsub : (C.erase p).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hpC]
      omega
    obtain ⟨q, hq⟩ := hsub
    have hqC : q ∈ C := Finset.mem_of_mem_erase hq
    have hne : q ≠ p := Finset.ne_of_mem_erase hq
    have hle : p ≤ q := Finset.min'_le C q hqC
    exact ⟨q, hqC, lt_of_le_of_ne hle hne.symm⟩
  obtain ⟨q, hqC, hpq⟩ := hq_exists
  have hpA : p ∈ A.freeCoords := (Finset.mem_inter.mp hpC).1
  have hqA : q ∈ A.freeCoords := (Finset.mem_inter.mp hqC).1
  have hqB : q ∈ B.freeCoords := (Finset.mem_inter.mp hqC).2
  let S := Finset.univ.filter (fun uv : (Fin n -> Bool) × (Fin n -> Bool) =>
    A.mem uv.1 ∧ B.mem uv.2 ∧ bitsToNat uv.2 < bitsToNat uv.1)
  let H : (Fin n -> Bool) × (Fin n -> Bool) -> Prop :=
    fun uv => ∃ j : Fin n, p < j ∧ uv.1 j ≠ uv.2 j
  let φ : (Fin n -> Bool) × (Fin n -> Bool) -> (Fin n -> Bool) × (Fin n -> Bool) := fun uv =>
    if H uv then (flipBit uv.1 p, uv.2) else (flipBit uv.1 q, flipBit uv.2 q)
  have hH_case1 : ∀ uv, H uv -> H (flipBit uv.1 p, uv.2) := by
    intro uv ⟨j, hj, hne⟩
    refine ⟨j, hj, ?_⟩
    dsimp only
    rwa [flipBit_of_ne _ hj.ne']
  have hH_case2 : ∀ uv, ¬ H uv -> ¬ H (flipBit uv.1 q, flipBit uv.2 q) := by
    intro uv hnot ⟨j, hj, hne⟩
    apply hnot
    refine ⟨j, hj, ?_⟩
    dsimp only at hne
    by_cases hjq : j = q
    · subst hjq
      exfalso
      apply hne
      have heq : uv.1 j = uv.2 j := by
        by_contra hc
        exact hnot ⟨j, hpq, hc⟩
      simp [flipBit, heq]
    · rwa [flipBit_of_ne _ hjq, flipBit_of_ne _ hjq] at hne
  refine even_card_of_involution S (fun uv => bitsToNat uv.1 * 2 ^ n + bitsToNat uv.2)
    (fun uv₁ uv₂ h => by
      dsimp only at h
      have hlt1 : bitsToNat uv₁.2 < 2 ^ n := bitsToNat_lt _
      have hlt2 : bitsToNat uv₂.2 < 2 ^ n := bitsToNat_lt _
      have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
      have h2 := congrArg (· % 2 ^ n) h
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h2
      have h1 := congrArg (· / 2 ^ n) h
      simp only [Nat.mul_comm _ (2 ^ n), Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt1,
        Nat.div_eq_of_lt hlt2, Nat.add_zero] at h1
      exact Prod.ext (bitsToNat_inj h1) (bitsToNat_inj h2))
    φ ?_ ?_ ?_
  · intro ⟨u, v⟩ huv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
    rcases huv with ⟨huA, hvB, hlt⟩
    dsimp only [φ]
    split_ifs with hH
    · refine ⟨Face.mem_flipBit_of_free huA hpA, hvB, ?_⟩
      obtain ⟨m, hvm, hum, hhi⟩ := (bitsToNat_lt_iff v u).mp hlt
      have hpm : p < m := by
        by_contra hle
        rw [not_lt] at hle
        obtain ⟨j, hpj, hjne⟩ := hH
        have hjm : j ≤ m := by
          by_contra hmj
          rw [not_le] at hmj
          exact hjne (hhi j hmj).symm
        omega
      refine (bitsToNat_lt_iff v (flipBit u p)).mpr ⟨m, hvm, ?_, ?_⟩
      · rwa [flipBit_of_ne u hpm.ne']
      · intro j hj
        have hjp : j ≠ p := (lt_trans hpm hj).ne'
        rw [flipBit_of_ne u hjp]
        exact hhi j hj
    · refine ⟨Face.mem_flipBit_of_free huA hqA, Face.mem_flipBit_of_free hvB hqB, ?_⟩
      change bitsToNat (flipBit v q) < bitsToNat (flipBit u q)
      have huqvq : u q = v q := by
        by_contra hc
        exact hH ⟨q, hpq, hc⟩
      cases huq : u q
      · have hvq : v q = false := huqvq.symm.trans huq
        rw [bitsToNat_flip_false huq, bitsToNat_flip_false hvq]
        omega
      · have hvq : v q = true := huqvq.symm.trans huq
        have hu1 := bitsToNat_flip_true huq
        have hv1 := bitsToNat_flip_true hvq
        omega
  · intro uv _
    dsimp only [φ]
    by_cases hH : H uv
    · simp only [hH, hH_case1 uv hH, ↓reduceIte, flipBit_flipBit]
    · simp only [hH, hH_case2 uv hH, ↓reduceIte, flipBit_flipBit]
  · intro ⟨u, v⟩ _ hfix
    dsimp only [φ] at hfix
    split_ifs at hfix
    · exact flipBit_ne u p (congrArg Prod.fst hfix)
    · exact flipBit_ne u q (congrArg Prod.fst hfix)

/-- **Lemma 22:** For any disjoint family of faces `G : Fin (2 ^ L) -> Face n` each with
`<= L` fixed coordinates and `2 * L < n`, `facePartitionPerm` is an even permutation (`sign = 1`). -/
theorem lemma22_facePartition_even {n L : Nat} (hLn : L ≤ n) (G : Fin (2 ^ L) -> Face n)
    (hfixed : ∀ i, (G i).fixedCoords.card = L)
    (hdisj : ∀ i₁ i₂, i₁ ≠ i₂ -> ∀ x, ¬ ((G i₁).mem x ∧ (G i₂).mem x))
    (h2L : 2 * L < n) :
    let hfree : ∀ i, (G i).freeCoords.card = n - L := fun i => by
      have := (G i).card_fixed_add_free
      rw [hfixed i] at this
      omega
    Equiv.Perm.sign (facePartitionPerm hLn G hfree hdisj) = 1 := by
  classical
  intro hfree
  let σ := facePartitionPerm hLn G hfree hdisj
  let Inv : Finset (Fin (2 ^ n) × Fin (2 ^ n)) :=
    Finset.univ.filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)
  have hsign : σ.sign = (-1 : ℤˣ) ^ Inv.card := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
    have hprod_eq :
        (∏ x : Fin (2 ^ n), ∏ y ∈ Finset.Ioi x, if σ x < σ y then (1 : ℤˣ) else -1) =
          ∏ p : Fin (2 ^ n) × Fin (2 ^ n), if p ∈ Inv then (-1 : ℤˣ) else 1 := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun x _ => ?_
      have hfil : Finset.Ioi x = Finset.univ.filter (fun y => x < y) := by
        ext y; simp [Finset.mem_Ioi]
      rw [hfil, Finset.prod_filter]
      refine Finset.prod_congr rfl fun y _ => ?_
      by_cases hxy : x < y
      · simp only [hxy, ↓reduceIte, Inv, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hσ : σ x < σ y
        · have hnot : ¬ (σ y < σ x) := lt_asymm hσ
          simp [hσ, hnot]
        · have hne : σ x ≠ σ y := σ.injective.ne hxy.ne
          have hσ' : σ y < σ x := lt_of_le_of_ne (not_lt.mp hσ) hne.symm
          simp [hσ, hσ']
      · simp [hxy, Inv]
    rw [hprod_eq, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [hsign]
  suffices heven : Even Inv.card by exact heven.neg_one_pow
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => (blkIndex hLn p.1, blkIndex hLn p.2))
    (t := Finset.univ) (fun p _ => Finset.mem_univ _)]
  refine Finset.even_sum _ fun bp _ => ?_
  rcases bp with ⟨i₁, i₂⟩
  rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
  · let Fib := Inv.filter (fun p => (blkIndex hLn p.1, blkIndex hLn p.2) = (i₁, i₂))
    let Cross := Finset.univ.filter (fun uv : (Fin n -> Bool) × (Fin n -> Bool) =>
      (G i₁).mem uv.1 ∧ (G i₂).mem uv.2 ∧ bitsToNat uv.2 < bitsToNat uv.1)
    have hcard_eq : Fib.card = Cross.card := by
      refine Finset.card_bij
        (fun p _ => (natToBits n (σ p.1).1, natToBits n (σ p.2).1)) ?_ ?_ ?_
      · intro p hp
        simp only [Fib, Inv, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hp
        rcases hp with ⟨⟨_, hσlt⟩, rfl, rfl⟩
        simp only [Cross, Finset.mem_filter, Finset.mem_univ, true_and]
        have hm1 := Face.nthVertex_mem (G (blkIndex hLn p.1))
          (Fin.cast (congrArg (2 ^ ·) (hfree (blkIndex hLn p.1)).symm) (offIndex p.1))
        have hm2 := Face.nthVertex_mem (G (blkIndex hLn p.2))
          (Fin.cast (congrArg (2 ^ ·) (hfree (blkIndex hLn p.2)).symm) (offIndex p.2))
        have heq1 : natToBits n (σ p.1).1 =
            (G (blkIndex hLn p.1)).nthVertex
              (Fin.cast (congrArg (2 ^ ·) (hfree (blkIndex hLn p.1)).symm) (offIndex p.1)) := by
          dsimp [σ, facePartitionPerm_apply, bitsToFin]
          exact natToBits_bitsToNat _
        have heq2 : natToBits n (σ p.2).1 =
            (G (blkIndex hLn p.2)).nthVertex
              (Fin.cast (congrArg (2 ^ ·) (hfree (blkIndex hLn p.2)).symm) (offIndex p.2)) := by
          dsimp [σ, facePartitionPerm_apply, bitsToFin]
          exact natToBits_bitsToNat _
        rw [heq1, heq2]
        refine ⟨hm1, hm2, ?_⟩
        have hb1 : bitsToNat ((G (blkIndex hLn p.1)).nthVertex
            (Fin.cast (congrArg (2 ^ ·) (hfree (blkIndex hLn p.1)).symm) (offIndex p.1))) =
            (σ p.1).1 := rfl
        have hb2 : bitsToNat ((G (blkIndex hLn p.2)).nthVertex
            (Fin.cast (congrArg (2 ^ ·) (hfree (blkIndex hLn p.2)).symm) (offIndex p.2))) =
            (σ p.2).1 := rfl
        rw [hb1, hb2]
        exact hσlt
      · intro p₁ _ p₂ _ heq
        have h1 : σ p₁.1 = σ p₂.1 := Fin.ext (by
          have := congrArg bitsToNat (congrArg Prod.fst heq)
          rwa [bitsToNat_natToBits, bitsToNat_natToBits,
            Nat.mod_eq_of_lt (σ p₁.1).2, Nat.mod_eq_of_lt (σ p₂.1).2] at this)
        have h2 : σ p₁.2 = σ p₂.2 := Fin.ext (by
          have := congrArg bitsToNat (congrArg Prod.snd heq)
          rwa [bitsToNat_natToBits, bitsToNat_natToBits,
            Nat.mod_eq_of_lt (σ p₁.2).2, Nat.mod_eq_of_lt (σ p₂.2).2] at this)
        exact Prod.ext (σ.injective h1) (σ.injective h2)
      · intro ⟨u, v⟩ huv
        simp only [Cross, Finset.mem_filter, Finset.mem_univ, true_and] at huv
        rcases huv with ⟨hu, hv, hlt_uv⟩
        obtain ⟨j₁, hj₁⟩ := (G i₁).exists_nthVertex_of_mem hu
        obtain ⟨j₂, hj₂⟩ := (G i₂).exists_nthVertex_of_mem hv
        let j₁' : Fin (2 ^ (n - L)) := Fin.cast (congrArg (2 ^ ·) (hfree i₁)) j₁
        let j₂' : Fin (2 ^ (n - L)) := Fin.cast (congrArg (2 ^ ·) (hfree i₂)) j₂
        let x := mkBlkOff hLn i₁ j₁'
        let y := mkBlkOff hLn i₂ j₂'
        have hbx : blkIndex hLn x = i₁ := blkIndex_mkBlkOff hLn i₁ j₁'
        have hby : blkIndex hLn y = i₂ := blkIndex_mkBlkOff hLn i₂ j₂'
        have hox : offIndex (n := n) (L := L) x = j₁' := offIndex_mkBlkOff hLn i₁ j₁'
        have hoy : offIndex (n := n) (L := L) y = j₂' := offIndex_mkBlkOff hLn i₂ j₂'
        have hσx : natToBits n (σ x).1 = u := by
          have hσx_eq : (σ x).1 = bitsToNat u := by
            dsimp [σ, facePartitionPerm_apply, bitsToFin]
            congr 1
            generalize blkIndex hLn x = ix at hbx ⊢
            subst hbx
            rw [hox]
            simpa [j₁'] using hj₁
          rw [hσx_eq, natToBits_bitsToNat]
        have hσy : natToBits n (σ y).1 = v := by
          have hσy_eq : (σ y).1 = bitsToNat v := by
            dsimp [σ, facePartitionPerm_apply, bitsToFin]
            congr 1
            generalize blkIndex hLn y = iy at hby ⊢
            subst hby
            rw [hoy]
            simpa [j₂'] using hj₂
          rw [hσy_eq, natToBits_bitsToNat]
        have hσlt : σ y < σ x := by
          change (σ y).1 < (σ x).1
          have h1 := congrArg bitsToNat hσx
          have h2 := congrArg bitsToNat hσy
          rw [bitsToNat_natToBits, Nat.mod_eq_of_lt (σ x).2] at h1
          rw [bitsToNat_natToBits, Nat.mod_eq_of_lt (σ y).2] at h2
          rw [h1, h2]; exact hlt_uv
        refine ⟨(x, y), ?_, Prod.ext hσx hσy⟩
        simp only [Fib, Inv, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        refine ⟨⟨(blk_off_lt_iff hLn x y).mpr (Or.inl (by rw [hbx, hby]; exact hlt)), hσlt⟩,
          hbx, hby⟩
    rw [hcard_eq]
    exact lemma20_even_cross_inversions (G i₁) (G i₂) (hdisj i₁ i₂ hlt.ne)
      (by rw [hfixed i₁]) (by rw [hfixed i₂]) h2L
  · subst heq
    have hempty : Inv.filter (fun p => (blkIndex hLn p.1, blkIndex hLn p.2) = (i₁, i₁)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp hcond
      simp only [Inv, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Prod.mk.injEq] at hcond
      have hσ_ok := lemma19_no_same_face_inversions hLn G hfree hdisj hp.1
        (hcond.1.trans hcond.2.symm)
      exact absurd hσ_ok (lt_asymm hp.2)
    rw [hempty, Finset.card_empty]
    exact ⟨0, rfl⟩
  · have hempty : Inv.filter (fun p => (blkIndex hLn p.1, blkIndex hLn p.2) = (i₁, i₂)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp hcond
      simp only [Inv, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Prod.mk.injEq] at hcond
      exact note21_no_decreasing_block_inversions hLn (by rw [hcond.1, hcond.2]; exact hgt) hp.1
    rw [hempty, Finset.card_empty]
    exact ⟨0, rfl⟩

/-- **Lemma 18 (`Inc = After * Before^-1`):** For any non-redundant uniform-depth `L` DAT
implementing `C`'s incrementer, constructing `Before` and `After` via `facePartitionPerm` gives
`incPerm C = After * Before^-1`. -/
theorem lemma18_inc_eq_after_mul_before_inv {n L : Nat} (hLn : L ≤ n)
    (C : SpaceOptimalCounter n) (T : DAT n)
    (hnr : T.NoRedundantReads) (hu : T.UniformDepth L)
    (hinc : IsIncrementer C.enc T.eval) :
    ∃ (beforePerm afterPerm : Equiv.Perm (Fin (2 ^ n))),
      incPerm C = afterPerm * beforePerm⁻¹ ∧
      (2 * L < n -> beforePerm.sign = 1 ∧ afterPerm.sign = 1) := by
  have hinj : Function.Injective T.eval := by
    intro x y heq
    obtain ⟨kx, rfl⟩ := C.enc_bijective.surjective x
    obtain ⟨ky, rfl⟩ := C.enc_bijective.surjective y
    rw [hinc kx, hinc ky] at heq
    exact congrArg C.enc ((finRotate (2 ^ n)).injective (C.enc_bijective.injective heq))
  have hnrTop : T.NoRedundantReadsUnder (Face.top n).fixedCoords := by
    rw [Face.top_fixedCoords]
    exact hnr
  let leaves := T.leafList (Face.top n)
  have hlen : leaves.length = 2 ^ L := T.leafList_length hu (Face.top n)
  let G : Fin (2 ^ L) -> Face n := fun i => (leaves[i.1]'(by rw [hlen]; exact i.2)).1
  let W : Fin (2 ^ L) -> List (Fin n × Bool) := fun i => (leaves[i.1]'(by rw [hlen]; exact i.2)).2
  let G' : Fin (2 ^ L) -> Face n := fun i => (G i).translate (leafPatch (W i))
  have hmem_leaf : ∀ i, (G i, W i) ∈ T.leafList (Face.top n) := fun i => by
    change leaves[i.1]'(by rw [hlen]; exact i.2) ∈ leaves
    exact List.getElem_mem (by rw [hlen]; exact i.2)
  have hfixedG : ∀ i, (G i).fixedCoords.card = L := fun i => by
    have h := lemma13_leafList_fixed_card (Face.top n) hnrTop hu (hmem_leaf i)
    simpa [Face.top_fixedCoords] using h
  have hfreeG : ∀ i, (G i).freeCoords.card = n - L := fun i => by
    have := (G i).card_fixed_add_free
    rw [hfixedG i] at this
    omega
  have hfixedG' : ∀ i, (G' i).fixedCoords.card = L := fun i => by
    rw [Face.translate_fixedCoords]
    exact hfixedG i
  have hfreeG' : ∀ i, (G' i).freeCoords.card = n - L := fun i => by
    rw [Face.translate_freeCoords]
    exact hfreeG i
  have hdisjG : ∀ i₁ i₂, i₁ ≠ i₂ -> ∀ x, ¬ ((G i₁).mem x ∧ (G i₂).mem x) := by
    intro i₁ i₂ hne x ⟨h1, h2⟩
    have hpw := T.leafList_pairwise_disjoint (Face.top n) hnrTop
    have hne_val : i₁.1 ≠ i₂.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hpw) i₁.1 i₂.1
        (by rw [hlen]; exact i₁.2) (by rw [hlen]; exact i₂.2) hlt x ⟨h1, h2⟩
    · exact (List.pairwise_iff_getElem.mp hpw) i₂.1 i₁.1
        (by rw [hlen]; exact i₂.2) (by rw [hlen]; exact i₁.2) hgt x ⟨h2, h1⟩
  have hdisjG' : ∀ i₁ i₂, i₁ ≠ i₂ -> ∀ y, ¬ ((G' i₁).mem y ∧ (G' i₂).mem y) := by
    intro i₁ i₂ hne y ⟨h1, h2⟩
    have hl1 := (lemma15_translate_face hinj (Face.top n) hnrTop (hmem_leaf i₁)).2.2.2.1 y h1
    have hl2 := (lemma15_translate_face hinj (Face.top n) hnrTop (hmem_leaf i₂)).2.2.2.1 y h2
    obtain ⟨x₁, hx₁, hev1⟩ := hl1
    obtain ⟨x₂, hx₂, hev2⟩ := hl2
    have hxeq : x₁ = x₂ := hinj (hev1.trans hev2.symm)
    subst hxeq
    exact hdisjG i₁ i₂ hne x₁ ⟨hx₁, hx₂⟩
  let beforePerm := facePartitionPerm hLn G hfreeG hdisjG
  let afterPerm := facePartitionPerm hLn G' hfreeG' hdisjG'
  refine ⟨beforePerm, afterPerm, ?_, ?_⟩
  · have hmul : incPerm C * beforePerm = afterPerm := by
      ext k
      rw [Equiv.Perm.mul_apply]
      dsimp only [beforePerm, afterPerm]
      simp only [facePartitionPerm_apply]
      rw [incPerm_apply_of_isIncrementer C hinc]
      congr 1
      have h15 := (lemma15_translate_face hinj (Face.top n) hnrTop
        (hmem_leaf (blkIndex hLn k))).2.2.2.2
        (Fin.cast (congrArg (2 ^ ·) (hfreeG (blkIndex hLn k)).symm) (offIndex (n := n) (L := L) k))
      rw [h15]
      exact congrArg (fun idx => bitsToFin ((G' (blkIndex hLn k)).nthVertex idx)) (Fin.ext rfl)
    rw [← hmul, mul_assoc, mul_inv_cancel, mul_one]
  · intro h2L
    exact ⟨lemma22_facePartition_even hLn G hfixedG hdisjG h2L,
           lemma22_facePartition_even hLn G' hfixedG' hdisjG' h2L⟩

/-- **Theorem 23 (Raskin '17 Main Lower Bound):** Every DAT implementing the increment operation
for a `2^n`-state space-optimal integer representation (`1 <= n`) has worst-case depth at least
`(n + 1) / 2` (`ceil(n / 2)` bit probes, equivalently `n <= 2 * T.depth`). -/
theorem theorem23_space_optimal_increment_lb {n : Nat} (hn : 1 ≤ n)
    (C : SpaceOptimalCounter n) (T : DAT n) (hinc : IsIncrementer C.enc T.eval) :
    (n + 1) / 2 ≤ T.depth ∧ n ≤ 2 * T.depth := by
  suffices h2 : n ≤ 2 * T.depth by exact ⟨by omega, h2⟩
  by_contra hlt
  rw [not_le] at hlt
  have hc_le := (obs11_collapse_redundant T).2.1
  have hc_n := (obs11_collapse_redundant T).2.2.1
  let L := T.collapseRedundant.depth
  have h2L : 2 * L < n := by omega
  obtain ⟨T', hu, hnr, _, heval⟩ := obs11_uniform_depth T (le_refl L) hc_n
  have hinc' : IsIncrementer C.enc T'.eval := fun k => by rw [heval, hinc k]
  obtain ⟨beforePerm, afterPerm, hcomp, hsigns⟩ :=
    lemma18_inc_eq_after_mul_before_inv hc_n C T' hnr hu hinc'
  obtain ⟨hb, ha⟩ := hsigns h2L
  have hodd := lemma12_incPerm_sign_odd hn C
  have heven : Equiv.Perm.sign (incPerm C) = 1 := by
    rw [hcomp, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, ha, hb, mul_one]
  rw [hodd] at heven
  contradiction

private theorem list_sum_even {l : List Nat} (h : ∀ a ∈ l, Even a) : Even l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.sum_cons]
      exact (h x List.mem_cons_self).add (ih fun a ha => h a (List.mem_cons_of_mem x ha))

private theorem card_eq_sum_leaf_filter {n : Nat}
    (target : Finset (Fin n -> Bool))
    (xs : List (Face n × List (Fin n × Bool)))
    (hpw : xs.Pairwise (fun a b => ∀ x, ¬ (a.1.mem x ∧ b.1.mem x)))
    (hcov : ∀ x ∈ target, ∃ p ∈ xs, p.1.mem x) :
    target.card = (xs.map (fun p => (target.filter (fun x => p.1.mem x)).card)).sum := by
  induction xs generalizing target with
  | nil =>
      have hempty : target = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨_, hp, _⟩ := hcov x hx
        simp at hp
      subst hempty
      simp
  | cons a tl ih =>
      rcases List.pairwise_cons.mp hpw with ⟨hdisj_a, hpw_tl⟩
      let tIn := target.filter (fun x => a.1.mem x)
      let tOut := target.filter (fun x => ¬ a.1.mem x)
      have hsplit : target.card = tIn.card + tOut.card :=
        (Finset.card_filter_add_card_filter_not (s := target) (p := fun x => a.1.mem x)).symm
      have hcov_tl : ∀ x ∈ tOut, ∃ p ∈ tl, p.1.mem x := by
        intro x hx
        simp only [tOut, Finset.mem_filter] at hx
        obtain ⟨p, hp, hpx⟩ := hcov x hx.1
        rcases List.mem_cons.mp hp with rfl | hmem_tl
        · exact absurd hpx hx.2
        · exact ⟨p, hmem_tl, hpx⟩
      have hih := ih tOut hpw_tl hcov_tl
      have hmap_eq : tl.map (fun p => (tOut.filter (fun x => p.1.mem x)).card) =
          tl.map (fun p => (target.filter (fun x => p.1.mem x)).card) := by
        refine List.map_congr_left fun p hp => ?_
        congr 1
        ext x
        simp only [tOut, Finset.mem_filter]
        constructor
        · intro ⟨⟨hxt, _⟩, hxp⟩; exact ⟨hxt, hxp⟩
        · intro ⟨hxt, hxp⟩
          exact ⟨⟨hxt, fun hxa => hdisj_a p hp x ⟨hxa, hxp⟩⟩, hxp⟩
      rw [hsplit, List.map_cons, List.sum_cons, hih, hmap_eq]

/-- **Theorem 24 (Parity Impossibility for Weak Incrementers):** If `n >= 2` and a DAT `T` of
depth `L` with `L + 2 <= n` increments every non-maximum encoded integer `0 <= k < 2^n - 1`
correctly, then it necessarily wraps `Enc(2^n - 1)` to `Enc(0)`. -/
theorem theorem24_weak_increment_wraps_to_zero {n : Nat} (hn : 2 ≤ n)
    (C : SpaceOptimalCounter n) (T : DAT n) (hL : T.depth + 2 ≤ n)
    (hinc_lt : ∀ k : Fin (2 ^ n), (hk : k.1 + 1 < 2 ^ n) ->
      T.eval (C.enc k) = C.enc ⟨k.1 + 1, hk⟩) :
    T.eval (C.enc ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) (by omega)⟩) =
      C.enc ⟨0, Nat.two_pow_pos n⟩ := by
  classical
  let kmax : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) (by omega)⟩
  let kzero : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩
  by_contra hne
  have hcoord : ∃ pos : Fin n, T.eval (C.enc kmax) pos ≠ C.enc kzero pos := by
    by_contra hnone
    push Not at hnone
    exact hne (funext hnone)
  obtain ⟨pos, hpos⟩ := hcoord
  let b : Bool := T.eval (C.enc kmax) pos
  have hb_zero : C.enc kzero pos = !b := by
    cases h1 : T.eval (C.enc kmax) pos <;> cases h2 : C.enc kzero pos <;>
      simp [b, h1, h2] at hpos ⊢
  let target : Finset (Fin n -> Bool) := Finset.univ.filter (fun x => T.eval x pos = b)
  -- Side 1: count `target` via `C.enc` preimages (`2^(n-1) + 1`, ODD for `n >= 2`).
  have hodd_count : Odd target.card := by
    let hitIndices : Finset (Fin (2 ^ n)) := Finset.univ.filter (fun k => T.eval (C.enc k) pos = b)
    have hcard_idx : target.card = hitIndices.card := by
      refine Finset.card_bij (fun x _ => (Equiv.ofBijective C.enc C.enc_bijective).symm x)
        ?_ ?_ ?_
      · intro x hx
        simp only [target, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [hitIndices, Finset.mem_filter, Finset.mem_univ, true_and]
        change T.eval ((Equiv.ofBijective C.enc C.enc_bijective)
          ((Equiv.ofBijective C.enc C.enc_bijective).symm x)) pos = b
        rwa [(Equiv.ofBijective C.enc C.enc_bijective).apply_symm_apply]
      · intro x₁ _ x₂ _ h
        exact (Equiv.ofBijective C.enc C.enc_bijective).symm.injective h
      · intro k hk
        simp only [hitIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨C.enc k, ?_, (Equiv.ofBijective C.enc C.enc_bijective).symm_apply_apply k⟩
        simp only [target, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hk
    have hsplit : hitIndices = insert kmax (hitIndices.erase kmax) :=
      (Finset.insert_erase (by simp [hitIndices, b])).symm
    have hcard_er : (hitIndices.erase kmax).card = 2 ^ (n - 1) := by
      let outHalf : Finset (Fin n -> Bool) := Finset.univ.filter (fun y => y pos = b)
      let otherHalf : Finset (Fin n -> Bool) := Finset.univ.filter (fun y => y pos = !b)
      have hdisj_half : Disjoint outHalf otherHalf := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        simp only [outHalf, otherHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
        cases b <;> simp [hy1] at hy2
      have hunion_half : outHalf ∪ otherHalf = Finset.univ := by
        ext y
        simp only [outHalf, otherHalf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        cases y pos <;> cases b <;> simp
      have hbij_half : outHalf.card = otherHalf.card := by
        refine Finset.card_bij (fun y _ => flipBit y pos) ?_ ?_ ?_
        · intro y hy
          simp only [outHalf, otherHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          simp [hy]
        · intro y₁ _ y₂ _ heq
          have := congrArg (fun z => flipBit z pos) heq
          rwa [flipBit_flipBit, flipBit_flipBit] at this
        · intro z hz
          simp only [otherHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          refine ⟨flipBit z pos, ?_, flipBit_flipBit z pos⟩
          simp only [outHalf, Finset.mem_filter, Finset.mem_univ, true_and]
          simp [hz]
      have houtHalf_card : outHalf.card = 2 ^ (n - 1) := by
        have hsum := Finset.card_union_of_disjoint hdisj_half
        rw [hunion_half, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, ← hbij_half] at hsum
        have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
          simp [Nat.pow_succ, Nat.mul_comm]
        omega
      rw [← houtHalf_card]
      refine Finset.card_bij (fun k _ => T.eval (C.enc k)) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_erase, hitIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [outHalf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hk.2
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_erase, hitIndices, Finset.mem_filter, Finset.mem_univ, true_and]
          at hk₁ hk₂
        have hlt1 : k₁.1 + 1 < 2 ^ n := by
          have : k₁.1 ≠ 2 ^ n - 1 := fun h => hk₁.1 (Fin.ext h)
          omega
        have hlt2 : k₂.1 + 1 < 2 ^ n := by
          have : k₂.1 ≠ 2 ^ n - 1 := fun h => hk₂.1 (Fin.ext h)
          omega
        rw [hinc_lt k₁ hlt1, hinc_lt k₂ hlt2] at heq
        have heq' := congrArg Fin.val (C.enc_bijective.injective heq)
        dsimp only at heq'
        exact Fin.ext (by omega)
      · intro y hy
        simp only [outHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        obtain ⟨m, rfl⟩ := C.enc_bijective.surjective y
        have hm0 : m ≠ kzero := by
          intro hm
          rw [hm, hb_zero] at hy
          cases b <;> simp at hy
        have hm_pos : 0 < m.1 := by
          by_contra h0
          apply hm0
          exact Fin.ext (by change m.1 = 0; omega)
        let k : Fin (2 ^ n) := ⟨m.1 - 1, by omega⟩
        have hkmax : k ≠ kmax := by
          intro h
          have hv : k.1 = kmax.1 := congrArg Fin.val h
          dsimp only [k, kmax] at hv
          omega
        have hk1 : k.1 + 1 < 2 ^ n := by dsimp [k]; omega
        have hev : T.eval (C.enc k) = C.enc m := by
          rw [hinc_lt k hk1]
          congr 1
          ext; dsimp [k]; omega
        refine ⟨k, ?_, hev⟩
        simp only [Finset.mem_erase, hitIndices, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hkmax, by rw [hev]; exact hy⟩
    rw [hcard_idx, hsplit, Finset.card_insert_of_notMem (Finset.notMem_erase _ _), hcard_er]
    have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    exact ⟨2 ^ (n - 2), rfl⟩
  -- Side 2: collapse redundant reads so every leaf face has dimension `>= 2` -> EVEN sum.
  have heven_count : Even target.card := by
    let T₁ := T.collapseRedundant
    obtain ⟨hnr, hle_T, _, heval⟩ := obs11_collapse_redundant T
    have hnrTop : T₁.NoRedundantReadsUnder (Face.top n).fixedCoords := by
      rw [Face.top_fixedCoords]
      exact hnr
    have hpw := T₁.leafList_pairwise_disjoint (Face.top n) hnrTop
    have hcov : ∀ x ∈ target, ∃ p ∈ T₁.leafList (Face.top n), p.1.mem x := fun x _ =>
      T₁.leafList_mem_exists (Face.top n) hnrTop (Face.top_mem x)
    rw [card_eq_sum_leaf_filter target (T₁.leafList (Face.top n)) hpw hcov]
    refine list_sum_even fun c hc => ?_
    simp only [List.mem_map] at hc
    rcases hc with ⟨⟨G, writes⟩, hmem, rfl⟩
    have hfixed_le : G.fixedCoords.card ≤ T.depth := by
      have h1 := DAT.leafList_fixed_card_le (Face.top n) hnrTop hmem
      simp only [Face.top_fixedCoords, Finset.card_empty, Nat.zero_add] at h1
      have hT1 : T₁.depth ≤ T.depth := hle_T
      omega
    have hfree_ge : 2 ≤ G.freeCoords.card := by
      have := G.card_fixed_add_free
      omega
    have hq_ex : (G.freeCoords.erase pos).Nonempty := by
      rw [← Finset.card_pos]
      by_cases hpm : pos ∈ G.freeCoords
      · rw [Finset.card_erase_of_mem hpm]; omega
      · rw [Finset.erase_eq_of_notMem hpm]; omega
    obtain ⟨q, hq_er⟩ := hq_ex
    have hq_ne : q ≠ pos := Finset.ne_of_mem_erase hq_er
    have hq_free : q ∈ G.freeCoords := Finset.mem_of_mem_erase hq_er
    refine even_card_of_involution (target.filter (fun x => G.mem x))
      bitsToNat (fun _ _ h => bitsToNat_inj h) (fun x => flipBit x q) ?_ ?_ ?_
    · intro x hx
      simp only [target, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hx_flip : G.mem (flipBit x q) := Face.mem_flipBit_of_free hx.2 hq_free
      refine ⟨?_, hx_flip⟩
      rw [← heval (flipBit x q), T₁.leafList_eval (Face.top n) hnrTop hmem hx_flip,
        applyWrites_eq_leafPatch, flipBit_of_ne x hq_ne.symm, ← applyWrites_eq_leafPatch,
        ← T₁.leafList_eval (Face.top n) hnrTop hmem hx.2, heval x]
      exact hx.1
    · intro x _
      exact flipBit_flipBit x q
    · intro x _
      exact flipBit_ne x q
  obtain ⟨m, hm⟩ := heven_count
  obtain ⟨k, hk⟩ := hodd_count
  omega

/-! ## Section 5: Brodal `n = 4, L = 3` Witness & Tight Boundary Counterexamples -/

/-- Exact cycle `[0, 1, 4, 5, 13, 9, 12, 14, 6, 7, 15, 11, 8, 10, 2, 3]` from Brodal et al.
(`Raskin Fig. 2`). -/
def brodalCycleList : List Nat :=
  [0, 1, 4, 5, 13, 9, 12, 14, 6, 7, 15, 11, 8, 10, 2, 3]

/-- Space-optimal `4`-bit encoding (`Fin 16 -> (Fin 4 -> Bool)`) for the Brodal counter. -/
def brodalEnc (k : Fin 16) : Fin 4 -> Bool :=
  natToBits 4 (brodalCycleList[k.1]'(by simp [brodalCycleList]))

/-- Depth-`3` DAT implementing Brodal's 4-bit counter (`Raskin Fig. 1`). -/
def brodalDAT : DAT 4 :=
  .probe 0
    (.probe 1
      (.probe 3 (.leaf [(0, true)]) (.leaf [(1, true)]))
      (.probe 3 (.leaf [(0, true)]) (.leaf [(3, false)])))
    (.probe 2
      (.probe 1 (.leaf [(0, false), (2, true)]) (.leaf [(0, false), (1, false)]))
      (.probe 3 (.leaf [(3, true)]) (.leaf [(2, false)])))

/-- Concrete `Before` lookup table for `brodalDAT` (`Raskin p. 88:9`). -/
def brodalBeforeList : List Nat :=
  [0, 4, 8, 12, 2, 6, 10, 14, 1, 9, 3, 11, 5, 7, 13, 15]

/-- Concrete `After` lookup table for `brodalDAT` (`Raskin p. 88:9`). -/
def brodalAfterList : List Nat :=
  [1, 5, 10, 14, 3, 7, 2, 6, 4, 12, 0, 8, 13, 15, 9, 11]

private theorem brodalBefore_lt (k : Fin 16) :
    brodalBeforeList[k.1]'(by simp [brodalBeforeList]) < 16 := by
  have hall : ∀ j : Fin 16,
      brodalBeforeList[j.1]'(by simp [brodalBeforeList]) < 16 := by decide
  exact hall k

private theorem brodalAfter_lt (k : Fin 16) :
    brodalAfterList[k.1]'(by simp [brodalAfterList]) < 16 := by
  have hall : ∀ j : Fin 16,
      brodalAfterList[j.1]'(by simp [brodalAfterList]) < 16 := by decide
  exact hall k

/-- Number of inversions of a concrete permutation on `Fin m`. -/
def inversionCount {m : Nat} (f : Fin m -> Fin m) : Nat :=
  (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ f p.2 < f p.1)).card

/-- Exhaustive finite check that `brodalEnc` is a bijection on `Fin 16 -> (Fin 4 -> Bool)`. -/
theorem brodalEnc_bijective : Function.Bijective brodalEnc := by
  constructor
  · intro a b hab
    have hall : ∀ x y : Fin 16, brodalEnc x = brodalEnc y -> x = y := by decide
    exact hall a b hab
  · intro x
    have hall : ∀ y : Fin 4 -> Bool, ∃ k : Fin 16, brodalEnc k = y := by decide
    exact hall x

/-- Packaged `SpaceOptimalCounter 4` witness for Brodal's 4-bit counter. -/
def brodalCounter : SpaceOptimalCounter 4 :=
  ⟨brodalEnc, brodalEnc_bijective⟩

/-- Verified `n = 4, L = 3` Brodal witness: depth `3`, non-redundant, uniform depth, exact
incrementer (`Inc(10) = 2`), `39` inversions (odd), `39`-inversion odd `Before`, and
`42`-inversion even `After` matching `Inc(Before(k)) = After(k)`. -/
theorem brodal_n4_L3_witness :
    brodalDAT.depth = 3 ∧
    brodalDAT.NoRedundantReads ∧
    brodalDAT.UniformDepth 3 ∧
    IsIncrementer brodalEnc brodalDAT.eval ∧
    brodalDAT.eval (natToBits 4 10) = natToBits 4 2 ∧
    inversionCount (fun k : Fin 16 => bitsToFin (brodalDAT.eval (natToBits 4 k.1))) = 39 ∧
    inversionCount (fun k : Fin 16 =>
      ⟨brodalBeforeList[k.1]'(by simp [brodalBeforeList]), brodalBefore_lt k⟩) = 39 ∧
    inversionCount (fun k : Fin 16 =>
      ⟨brodalAfterList[k.1]'(by simp [brodalAfterList]), brodalAfter_lt k⟩) = 42 ∧
    (∀ k : Fin 16,
      bitsToFin (brodalDAT.eval (natToBits 4 (brodalBeforeList[k.1]'(by
        simp [brodalBeforeList])))) =
        ⟨brodalAfterList[k.1]'(by simp [brodalAfterList]), brodalAfter_lt k⟩) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [DAT.NoRedundantReads, DAT.NoRedundantReadsUnder, brodalDAT]
  · simp [DAT.UniformDepth, brodalDAT]
  · intro k
    have hall : ∀ j : Fin 16, brodalDAT.eval (brodalEnc j) = brodalEnc (finRotate 16 j) := by
      decide
    exact hall k
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Sharpness witness for `Lemma 12`: at `n = 0`, `2^0 = 1`-cycle has `sign = 1` (EVEN). -/
theorem lemma12_n0_even_counterexample :
    ∃ C0 : SpaceOptimalCounter 0, Equiv.Perm.sign (incPerm C0) = 1 := by
  let enc0 : Fin (2 ^ 0) -> (Fin 0 -> Bool) := fun _ i => Fin.elim0 i
  have hbij : Function.Bijective enc0 := by
    constructor
    · intro a b _; apply Fin.ext; have ha := a.2; have hb := b.2; omega
    · intro _; refine ⟨⟨0, by decide⟩, ?_⟩; ext i; exact Fin.elim0 i
  refine ⟨⟨enc0, hbij⟩, ?_⟩
  unfold incPerm
  rw [Equiv.Perm.sign_symm_trans_trans, sign_finRotate]
  simp

/-- Sharpness witness for `Lemma 20`: at `n = 3, L = 2` (`2 * L >= n`), the disjoint `2`-fixed
faces `{0, 4}` and `{2, 6}` have `1` (ODD) inverted cross-pair `(4, 2)`. -/
theorem lemma20_tight_2L_ge_n_counterexample :
    ∃ A B : Face 3,
      A.fixedCoords.card = 2 ∧
      B.fixedCoords.card = 2 ∧
      (∀ x, ¬ (A.mem x ∧ B.mem x)) ∧
      (Finset.univ.filter (fun uv : (Fin 3 -> Bool) × (Fin 3 -> Bool) =>
        A.mem uv.1 ∧ B.mem uv.2 ∧ bitsToNat uv.2 < bitsToNat uv.1)).card = 1 := by
  let A : Face 3 := ⟨fun i => if i = 2 then none else some false⟩
  let B : Face 3 := ⟨fun i => if i = 2 then none else if i = 1 then some true else some false⟩
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro x ⟨hA, hB⟩
    have h1 := hA 1 false rfl
    have h2 := hB 1 true rfl
    rw [h1] at h2
    contradiction
  · decide

/-- Sharpness witness for `Theorem 24`: at `n = 1, L = 0`, constant-`true` increments `0 -> 1`
(`k < 2^1 - 1`), yet maps `Enc(1) = true` to `true != false = Enc(0)`. -/
theorem thm24_n1_L0_counterexample :
    ∃ (C1 : SpaceOptimalCounter 1) (T1 : DAT 1),
      T1.depth = 0 ∧
      (∀ k : Fin (2 ^ 1), (hk : k.1 + 1 < 2 ^ 1) ->
        T1.eval (C1.enc k) = C1.enc ⟨k.1 + 1, hk⟩) ∧
      T1.eval (C1.enc ⟨2 ^ 1 - 1, by decide⟩) ≠ C1.enc ⟨0, by decide⟩ := by
  let enc1 : Fin (2 ^ 1) -> (Fin 1 -> Bool) := fun k => natToBits 1 k.1
  have hbij : Function.Bijective enc1 := by
    constructor
    · intro a b h; have all : ∀ x y : Fin 2, enc1 x = enc1 y -> x = y := by decide
      exact all a b h
    · intro f; have all : ∀ g : Fin 1 -> Bool, ∃ k : Fin 2, enc1 k = g := by decide
      exact all f
  let C1 : SpaceOptimalCounter 1 := ⟨enc1, hbij⟩
  let T1 : DAT 1 := .leaf [(0, true)]
  refine ⟨C1, T1, rfl, ?_, ?_⟩
  · intro k hk
    have hall : ∀ j : Fin 2, (hj : j.1 + 1 < 2) ->
        T1.eval (enc1 j) = enc1 ⟨j.1 + 1, hj⟩ := by decide
    exact hall k hk
  · dsimp only [T1, C1, enc1]
    decide

end PNP.Raskin17BitprobeIncrementTheorem
