/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem
import PNP.IK10MomentMethodChernoffCore
import PNP.ConstructiveConcentrationIK10Atlas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Augmented Bi-Index Communication Complexity Lower Bound (`Dark & Konrad '20` §2)

This module formalizes Section 2 of Jacques Dark and Christian Konrad (*Optimal Lower Bounds for
Matching and Vertex Cover in Dynamic Graph Streams*, *CCC 2020*, LIPIcs Vol. 169, pp. 30:1–30:14,
`doi:10.4230/LIPIcs.CCC.2020.30`):

1. **Problem Definitions (`BInd_{n,k}` & Suffix `Ind_N`):**
   - `BIndMatrix n` (`Fin n → Fin n → Bool`), window predicate `inWindow`, punctured `k × k` query
     predicate `inS` (`S(x, y) = [x, x + k) × [y, y + k) \ {(x, y)}`), masked query record
     `BIndQuery n k`, and `trueBIndQuery`.
   - `SuffixAugIndexQuery N` (Bob receives `l : Fin N` and the strict suffix entries above `l`),
     matching Problem 2 of Dark–Konrad, linked bijectively to the prefix `AugIndexQuery N` of
     `PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem` via `Fin.rev`.

2. **Theorem 3 & Theorem 4 (`Ω((n - k)^2)` One-Way Lower Bound for `BInd_{n,k}`):**
   - `suffixAugIndex_one_way_lb_sixteenth` and `suffixAugIndex_one_way_lb` derive the linear `Ω(N)`
     communication lower bounds for suffix `AUGMENTED-INDEX_N` directly from
     `PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem.augIndex_one_way_lb_sixteenth` and
     `augIndex_one_way_lb`.
   - Row-major packing `packMatrix` embeds `Fin ((n - k) * (n - k)) → Bool` into the top-left
     `(n - k) × (n - k)` block of `BIndMatrix n`, proving `inS_overlap_gt_linear` (every overlap
     entry of `S(x, y)` lies strictly in the suffix `V_{> l}`) and `bobReconstructSub_eq_trueBIndQuery`.
   - `dk20_theorem4_bInd_one_way_lb_sixteenth` and `dk20_theorem4_bInd_one_way_lb` establish
     unconditional `3 * (n - k)^2 ≤ 8 * msgBits + 8` (at error `≤ 1 / 16`) and
     `3 * (n - k)^2 ≤ 1160 * msgBits + 8` (at error `≤ 1 / 3`).

3. **Arbitrary `ProbDist` Protocol Discretization Bridge:**
   - `ProbOneWayProtocol` packages real-valued finite probability spaces (`ProbDist`) from
     `PNP.IK10MomentMethodChernoffCore`.
   - `probOneWayToDBIPW` rounds any `ProbDist` over `m` coins to a uniform `Fin M`
     `OneWayRandProtocol` within total variation distance `≤ m / M`, delivering
     `dk20_theorem4_bInd_prob_lb_twentieth` (error `≤ 1 / 20`) and
     `dk20_theorem4_bInd_prob_lb_three_tenths` (error `≤ 3 / 10`) without increasing `msgBits`.

4. **Product & Pair `ProbDist` Concentration Helpers:**
   - `pairProbDist`, `iidProbDist`, `iidProbDist_hasAllSubsetProdBound`,
     `iidProbDist_not_hasAllSubsetProdBound`, `unifMatrix_diag_hasAllSubsetProdBound`, and
     `iidProbDist_first_hit_prob` support parallel-execution Chernoff and first-zero union bounds.

5. **Concrete `decide` Witnesses:**
   - Verifies the `n = 9, k = 4` Figure 2 packing and suffix reconstruction witness directly in
     the Lean kernel (`witness_dk20_fig2_n9_k4`).
-/

set_option autoImplicit false

namespace PNP.DarkKonrad20AugBiIndexCommCore

open scoped BigOperators
open PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem
open PNP.IK10MomentMethodChernoffCore

/-! ## Section 1: Message Bit-Packing & `AUGMENTED-BI-INDEX` / Suffix `AUGMENTED-INDEX` Specs -/

section Specifications

/-- Pack `M` chunks of `c`-bit messages into a single `(M * c)`-bit message `Fin (2 ^ (M * c))`. -/
def packFinTwoPowEquiv (M c : Nat) : (Fin M → Fin (2 ^ c)) ≃ Fin (2 ^ (M * c)) :=
  match M with
  | 0 =>
      { toFun := fun _ => ⟨0, pow_pos (by decide) _⟩
        invFun := fun _ => Fin.elim0
        left_inv := fun v => by funext i; exact Fin.elim0 i
        right_inv := fun ⟨x, hx⟩ => by simp at hx; exact Fin.ext (by dsimp; omega) }
  | M + 1 =>
      let ih := packFinTwoPowEquiv M c
      let eProd : (Fin (M + 1) → Fin (2 ^ c)) ≃ Fin (2 ^ c) × Fin (2 ^ (M * c)) :=
        { toFun := fun v => (v 0, ih (Fin.tail v))
          invFun := fun p => Fin.cons p.1 (ih.symm p.2)
          left_inv := fun v => by
            funext i
            refine Fin.cases rfl (fun j => ?_) i
            dsimp; rw [Fin.cons_succ]; exact congrFun (ih.symm_apply_apply (Fin.tail v)) j
          right_inv := fun ⟨a, b⟩ => Prod.ext rfl (by dsimp; rw [Fin.tail_cons, ih.apply_symm_apply]) }
      let hpow : 2 ^ c * 2 ^ (M * c) = 2 ^ ((M + 1) * c) := by
        rw [Nat.succ_mul, Nat.add_comm (M * c) c, Nat.pow_add]
      eProd.trans (finProdFinEquiv.trans (Equiv.cast (congrArg Fin hpow)))

/-- Boolean `n × n` matrix held by Alice in `BInd_{n,k}`. -/
abbrev BIndMatrix (n : Nat) : Type :=
  Fin n → Fin n → Bool

/-- Predicate checking whether matrix entry `(i, j)` lies inside the `k × k` window starting at
`(x, y)`. -/
def inWindow (n k : Nat) (x y : Fin (n - k)) (i j : Fin n) : Bool :=
  decide (x.1 ≤ i.1 ∧ i.1 < x.1 + k ∧ y.1 ≤ j.1 ∧ j.1 < y.1 + k)

/-- Punctured `k × k` query region `S(x, y) = [x, x + k) × [y, y + k) \ {(x, y)}`. -/
def inS (n k : Nat) (x y : Fin (n - k)) (i j : Fin n) : Bool :=
  inWindow n k x y i j && !(decide (i.1 = x.1 ∧ j.1 = y.1))

/-- `(x, y)` itself never lies in `inS n k x y`. -/
theorem inS_self_false {n k : Nat} (_hk : k ≤ n) (x y : Fin (n - k)) :
    inS n k x y ⟨x.1, by omega⟩ ⟨y.1, by omega⟩ = false := by
  simp [inS]

/-- Characterization of `inS n k x y i j = true`. -/
theorem inS_eq_true_iff {n k : Nat} {x y : Fin (n - k)} {i j : Fin n} :
    inS n k x y i j = true ↔
      (x.1 ≤ i.1 ∧ i.1 < x.1 + k ∧ y.1 ≤ j.1 ∧ j.1 < y.1 + k) ∧ ¬(i.1 = x.1 ∧ j.1 = y.1) := by
  simp only [inS, inWindow, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]

/-- Bob's input in `BInd_{n,k}`: coordinates `(x, y) : Fin (n - k)` together with the masked
submatrix `A_{S(x,y)}`. -/
structure BIndQuery (n k : Nat) where
  -- Target row index in `[0, n - k)`.
  x : Fin (n - k)
  -- Target column index in `[0, n - k)`.
  y : Fin (n - k)
  -- Revealed entries on `S(x, y)` (masked to `false` outside `S(x, y)`).
  sub : BIndMatrix n
  deriving DecidableEq

/-- Submatrix `A_{S(x,y)}` masked to `false` outside `S(x, y)`. -/
def trueSubMatrix {n k : Nat} (A : BIndMatrix n) (x y : Fin (n - k)) : BIndMatrix n :=
  fun i j => if inS n k x y i j then A i j else false

/-- Canonical `BInd_{n,k}` query constructed from `(A, x, y)`. -/
def trueBIndQuery (n k : Nat) (A : BIndMatrix n) (x y : Fin (n - k)) : BIndQuery n k :=
  ⟨x, y, trueSubMatrix A x y⟩

/-- Number of uniform public coins on which `π` errs on `BInd_{n,k}` at `(A, x, y)`. -/
def bIndErrCount {n k : Nat}
    (π : OneWayRandProtocol (BIndMatrix n) (BIndQuery n k) Bool)
    (A : BIndMatrix n) (x y : Fin (n - k)) : Nat :=
  (Finset.univ.filter fun r : Fin π.numCoins =>
    π.bob r (π.alice r A) (trueBIndQuery n k A x y) != A ⟨x.1, by
      have hx := x.isLt; omega⟩ ⟨y.1, by have hy := y.isLt; omega⟩).card

/-- `π` solves `BInd_{n,k}` with worst-case error probability at most `errNum / errDen`. -/
def SolvesBIndWithErr {n k : Nat}
    (π : OneWayRandProtocol (BIndMatrix n) (BIndQuery n k) Bool)
    (errNum errDen : Nat) : Prop :=
  ∀ (A : BIndMatrix n) (x y : Fin (n - k)), errDen * bIndErrCount π A x y ≤ errNum * π.numCoins

/-- Bob's input in Dark–Konrad's suffix formulation of `AUGMENTED-INDEX_N`: index `l : Fin N`
paired with the suffix bits `V_{N - 1 - j}` for `0 ≤ j < N - (l + 1)` (covering all indices
strictly greater than `l`). -/
abbrev SuffixAugIndexQuery (N : Nat) : Type :=
  Σ l : Fin N, (Fin (N - (l.1 + 1)) → Bool)

/-- True suffix of `V : Fin N → Bool` strictly above index `l : Fin N`. -/
def trueSuffix {N : Nat} (V : Fin N → Bool) (l : Fin N) : SuffixAugIndexQuery N :=
  ⟨l, fun j => V ⟨N - (j.1 + 1), by omega⟩⟩

/-- Number of public coins on which `π` errs on suffix `AUGMENTED-INDEX_N` at `(V, l)`. -/
def suffixAugIndexErrCount {N : Nat}
    (π : OneWayRandProtocol (Fin N → Bool) (SuffixAugIndexQuery N) Bool)
    (V : Fin N → Bool) (l : Fin N) : Nat :=
  (Finset.univ.filter fun r : Fin π.numCoins =>
    π.bob r (π.alice r V) (trueSuffix V l) != V l).card

/-- `π` solves suffix `AUGMENTED-INDEX_N` with worst-case error probability at most
`errNum / errDen`. -/
def SolvesSuffixAugIndexWithErr {N : Nat}
    (π : OneWayRandProtocol (Fin N → Bool) (SuffixAugIndexQuery N) Bool)
    (errNum errDen : Nat) : Prop :=
  ∀ V : Fin N → Bool, ∀ l : Fin N, errDen * suffixAugIndexErrCount π V l ≤ errNum * π.numCoins

end Specifications

/-! ## Section 2: `Theorem 3` Suffix Bridge & `Theorem 4` (`Ω((n - k)^2)`) Lower Bound -/

section Theorem3And4

/-- Convert a `1`-way protocol for suffix `AUGMENTED-INDEX_N` into one for prefix `AUGMENTED-INDEX_N`
via index reversal `Fin.rev`, preserving `msgBits` and worst-case error. -/
def suffixToPrefixProtocol {N : Nat}
    (π : OneWayRandProtocol (Fin N → Bool) (SuffixAugIndexQuery N) Bool) :
    OneWayRandProtocol (Fin N → Bool) (AugIndexQuery N) Bool where
  numCoins := π.numCoins
  numCoins_pos := π.numCoins_pos
  msgBits := π.msgBits
  alice r x := π.alice r (fun t => x t.rev)
  bob r m q :=
    let l : Fin N := q.1.rev
    let suf : Fin (N - (l.1 + 1)) → Bool := fun j => q.2 ⟨j.1, by
      have hj := j.isLt
      have hl : l.1 = N - (q.1.1 + 1) := Fin.val_rev q.1
      have hq := q.1.isLt
      omega⟩
    π.bob r m ⟨l, suf⟩

/-- `suffixToPrefixProtocol` converts `truePrefix x i` into `trueSuffix (fun t => x t.rev) i.rev`. -/
theorem suffixToPrefixProtocol_query_eq {N : Nat} (x : Fin N → Bool) (i : Fin N) :
    let q := truePrefix x i
    let l : Fin N := q.1.rev
    (⟨l, fun j : Fin (N - (l.1 + 1)) => q.2 ⟨j.1, by
      have hj := j.isLt
      have hl : l.1 = N - (q.1.1 + 1) := Fin.val_rev q.1
      have hq := q.1.isLt
      omega⟩⟩ : SuffixAugIndexQuery N) = trueSuffix (fun t => x t.rev) i.rev := by
  dsimp only [truePrefix, trueSuffix]
  congr 1
  funext j
  have hi := i.isLt
  have hj := j.isLt
  have hrev_i : i.rev.1 = N - (i.1 + 1) := Fin.val_rev i
  exact congrArg x (Fin.ext (by simp [Fin.val_rev]; omega))

/-- If `π` solves suffix `AUGMENTED-INDEX_N`, then `suffixToPrefixProtocol π` solves prefix
`AUGMENTED-INDEX_N` with the identical error bound. -/
theorem suffixToPrefixProtocol_solves {N errNum errDen : Nat}
    {π : OneWayRandProtocol (Fin N → Bool) (SuffixAugIndexQuery N) Bool}
    (hsolve : SolvesSuffixAugIndexWithErr π errNum errDen) :
    SolvesAugIndexWithErr (suffixToPrefixProtocol π) errNum errDen := by
  intro x i
  have hq := suffixToPrefixProtocol_query_eq x i
  dsimp only at hq
  have hs := hsolve (fun t => x t.rev) i.rev
  have hcnt : augIndexErrCount (suffixToPrefixProtocol π) x i =
      suffixAugIndexErrCount π (fun t => x t.rev) i.rev := by
    unfold augIndexErrCount suffixAugIndexErrCount suffixToPrefixProtocol
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hq, Fin.rev_rev]
  rw [hcnt]
  exact hs

/-- **`Theorem 3` (`Dark & Konrad '20`, suffix `AUGMENTED-INDEX_N`, `err ≤ 1 / 16`):**
Every `c`-bit `1`-way randomized protocol solving suffix `AUGMENTED-INDEX_N` with worst-case error
at most `1 / 16` satisfies `3 * N ≤ 8 * c + 8`. -/
theorem suffixAugIndex_one_way_lb_sixteenth {N : Nat} (hN : 1 ≤ N)
    (π : OneWayRandProtocol (Fin N → Bool) (SuffixAugIndexQuery N) Bool)
    (hsolve : SolvesSuffixAugIndexWithErr π 1 16) :
    3 * N ≤ 8 * π.msgBits + 8 :=
  augIndex_one_way_lb_sixteenth hN (suffixToPrefixProtocol π) (suffixToPrefixProtocol_solves hsolve)

/-- **`Theorem 3` (`Dark & Konrad '20`, suffix `AUGMENTED-INDEX_N`, `err ≤ 1 / 3`):**
Every `c`-bit `1`-way randomized protocol solving suffix `AUGMENTED-INDEX_N` with worst-case error
at most `1 / 3` satisfies `3 * N ≤ 1160 * c + 8`. -/
theorem suffixAugIndex_one_way_lb {N : Nat} (hN : 1 ≤ N)
    (π : OneWayRandProtocol (Fin N → Bool) (SuffixAugIndexQuery N) Bool)
    (hsolve : SolvesSuffixAugIndexWithErr π 1 3) :
    3 * N ≤ 1160 * π.msgBits + 8 :=
  augIndex_one_way_lb hN (suffixToPrefixProtocol π) (suffixToPrefixProtocol_solves hsolve)

/-- Row-major linear index `i * (n - k) + j < (n - k) * (n - k)` inside the top-left
`(n - k) × (n - k)` submatrix. -/
theorem rowMajorIdx_lt {n k i j : Nat} (hi : i < n - k) (hj : j < n - k) :
    i * (n - k) + j < (n - k) * (n - k) := by
  have h1 : i + 1 ≤ n - k := hi
  calc
    i * (n - k) + j < i * (n - k) + (n - k) := Nat.add_lt_add_left hj _
    _ = (i + 1) * (n - k) := by ring
    _ ≤ (n - k) * (n - k) := Nat.mul_le_mul_right (n - k) h1

/-- Pack a vector `V : Fin ((n - k) * (n - k)) → Bool` in row-major order into the top-left
`(n - k) × (n - k)` corner of `BIndMatrix n`, padding all remaining entries with `false`. -/
def packMatrix (n k : Nat) (V : Fin ((n - k) * (n - k)) → Bool) : BIndMatrix n :=
  fun i j =>
    if h : i.1 < n - k ∧ j.1 < n - k then
      V ⟨i.1 * (n - k) + j.1, rowMajorIdx_lt h.1 h.2⟩
    else
      false

/-- Unpack a linear index `l : Fin ((n - k) * (n - k))` into row `x = l / (n - k)` and column
`y = l % (n - k)` inside `Fin (n - k)`. -/
def unpackRow (n k : Nat) (_hk : k < n) (l : Fin ((n - k) * (n - k))) : Fin (n - k) :=
  ⟨l.1 / (n - k), Nat.div_lt_of_lt_mul l.isLt⟩

/-- Column coordinate `y = l % (n - k)` unpacked from `l : Fin ((n - k) * (n - k))`. -/
def unpackCol (n k : Nat) (hk : k < n) (l : Fin ((n - k) * (n - k))) : Fin (n - k) :=
  ⟨l.1 % (n - k), Nat.mod_lt _ (by omega)⟩

/-- Unpacking and row-major packing recover `V l` exactly at `(unpackRow, unpackCol)`. -/
theorem packMatrix_at_unpack {n k : Nat} (hk : k < n)
    (V : Fin ((n - k) * (n - k)) → Bool) (l : Fin ((n - k) * (n - k))) :
    packMatrix n k V
      ⟨(unpackRow n k hk l).1, by have h := (unpackRow n k hk l).isLt; omega⟩
      ⟨(unpackCol n k hk l).1, by have h := (unpackCol n k hk l).isLt; omega⟩ = V l := by
  unfold packMatrix unpackRow unpackCol
  have hpos : 0 < n - k := by omega
  have hx : l.1 / (n - k) < n - k := Nat.div_lt_of_lt_mul l.isLt
  have hy : l.1 % (n - k) < n - k := Nat.mod_lt _ hpos
  simp only [hx, hy, and_self, ↓reduceDIte]
  congr 1
  ext
  exact Nat.div_add_mod' l.1 (n - k)

/-- **Strict Suffix Disjointness (`inS_overlap_gt_linear`):**
Every position `(i, j) ∈ S(x, y)` overlapping the top-left `(n - k) × (n - k)` block has linear
row-major index strictly greater than `x * (n - k) + y`. -/
theorem inS_overlap_gt_linear {n k : Nat} {x y : Fin (n - k)} {i j : Fin n}
    (hs : inS n k x y i j = true) (_hi : i.1 < n - k) (_hj : j.1 < n - k) :
    x.1 * (n - k) + y.1 < i.1 * (n - k) + j.1 := by
  rcases inS_eq_true_iff.mp hs with ⟨⟨hx, _, hy, _⟩, hne⟩
  by_cases hix : x.1 = i.1
  · have hjy : y.1 < j.1 := by omega
    rw [hix]
    omega
  · have hlt : x.1 + 1 ≤ i.1 := by omega
    have hmul : (x.1 + 1) * (n - k) ≤ i.1 * (n - k) := Nat.mul_le_mul_right (n - k) hlt
    have hy' : y.1 < n - k := y.isLt
    calc
      x.1 * (n - k) + y.1 < x.1 * (n - k) + (n - k) := Nat.add_lt_add_left hy' _
      _ = (x.1 + 1) * (n - k) := by ring
      _ ≤ i.1 * (n - k) := hmul
      _ ≤ i.1 * (n - k) + j.1 := Nat.le_add_right _ _

/-- Bob reconstructs `trueSubMatrix (packMatrix n k V) x y` purely from `q : SuffixAugIndexQuery N`
(`N = (n - k) * (n - k)`) without touching `V_{≤ l}`. -/
def bobReconstructSub (n k : Nat) (hk : k < n)
    (q : SuffixAugIndexQuery ((n - k) * (n - k))) : BIndQuery n k :=
  let N := (n - k) * (n - k)
  let x := unpackRow n k hk q.1
  let y := unpackCol n k hk q.1
  let sub : BIndMatrix n := fun i j =>
    if inS n k x y i j then
      if i.1 < n - k ∧ j.1 < n - k then
        let idx := i.1 * (n - k) + j.1
        let jSuf : Nat := N - (idx + 1)
        if hj : jSuf < N - (q.1.1 + 1) then q.2 ⟨jSuf, hj⟩ else false
      else
        false
    else
      false
  ⟨x, y, sub⟩

/-- On any `trueSuffix V l`, `bobReconstructSub` produces `trueBIndQuery n k (packMatrix n k V) x y`
bit-for-bit identically. -/
theorem bobReconstructSub_eq_trueBIndQuery {n k : Nat} (hk : k < n)
    (V : Fin ((n - k) * (n - k)) → Bool) (l : Fin ((n - k) * (n - k))) :
    bobReconstructSub n k hk (trueSuffix V l) =
      trueBIndQuery n k (packMatrix n k V) (unpackRow n k hk l) (unpackCol n k hk l) := by
  unfold bobReconstructSub trueBIndQuery trueSubMatrix trueSuffix
  dsimp only
  congr 1
  funext i j
  by_cases hs : inS n k (unpackRow n k hk l) (unpackCol n k hk l) i j = true
  · simp only [hs, ↓reduceIte]
    by_cases hij : i.1 < n - k ∧ j.1 < n - k
    · have hgt : l.1 < i.1 * (n - k) + j.1 := by
        have h := inS_overlap_gt_linear hs hij.1 hij.2
        have hl : (unpackRow n k hk l).1 * (n - k) + (unpackCol n k hk l).1 = l.1 := by
          unfold unpackRow unpackCol
          exact Nat.div_add_mod' l.1 (n - k)
        omega
      have hidx_lt : i.1 * (n - k) + j.1 < (n - k) * (n - k) := rowMajorIdx_lt hij.1 hij.2
      have hj : (n - k) * (n - k) - (i.1 * (n - k) + j.1 + 1) < (n - k) * (n - k) - (l.1 + 1) := by
        omega
      simp only [hij, ↓reduceDIte, hj, packMatrix]
      exact congrArg V (Fin.ext (by dsimp only; omega))
    · simp [hij, packMatrix]
  · simp [hs]

/-- Reduce `BInd_{n,k}` protocol `π` to a suffix `AUGMENTED-INDEX_{(n-k)^2}` protocol of identical
message length and identical error count. -/
def bIndToSuffixProtocol {n k : Nat} (hk : k < n)
    (π : OneWayRandProtocol (BIndMatrix n) (BIndQuery n k) Bool) :
    OneWayRandProtocol (Fin ((n - k) * (n - k)) → Bool)
      (SuffixAugIndexQuery ((n - k) * (n - k))) Bool where
  numCoins := π.numCoins
  numCoins_pos := π.numCoins_pos
  msgBits := π.msgBits
  alice r V := π.alice r (packMatrix n k V)
  bob r m q := π.bob r m (bobReconstructSub n k hk q)

/-- `bIndToSuffixProtocol` preserves error probability on every input `(V, l)`. -/
theorem bIndToSuffixProtocol_solves {n k errNum errDen : Nat} (hk : k < n)
    {π : OneWayRandProtocol (BIndMatrix n) (BIndQuery n k) Bool}
    (hsolve : SolvesBIndWithErr π errNum errDen) :
    SolvesSuffixAugIndexWithErr (bIndToSuffixProtocol hk π) errNum errDen := by
  intro V l
  have h1 := hsolve (packMatrix n k V) (unpackRow n k hk l) (unpackCol n k hk l)
  have hcnt : suffixAugIndexErrCount (bIndToSuffixProtocol hk π) V l =
      bIndErrCount π (packMatrix n k V) (unpackRow n k hk l) (unpackCol n k hk l) := by
    unfold suffixAugIndexErrCount bIndErrCount bIndToSuffixProtocol
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [bobReconstructSub_eq_trueBIndQuery hk V l, packMatrix_at_unpack hk V l]
  rw [hcnt]
  exact h1

/-- **`Theorem 4` (`Dark & Konrad '20`, `BInd_{n,k}` at error `≤ 1 / 16`):**
For `k < n`, every `c`-bit `1`-way randomized protocol solving `BInd_{n,k}` with worst-case error
at most `1 / 16` satisfies `3 * (n - k)^2 ≤ 8 * c + 8`. -/
theorem dk20_theorem4_bInd_one_way_lb_sixteenth {n k : Nat} (hk : k < n)
    (π : OneWayRandProtocol (BIndMatrix n) (BIndQuery n k) Bool)
    (hsolve : SolvesBIndWithErr π 1 16) :
    3 * (n - k) ^ 2 ≤ 8 * π.msgBits + 8 := by
  have hN : 1 ≤ (n - k) * (n - k) := Nat.mul_pos (by omega) (by omega)
  have h := suffixAugIndex_one_way_lb_sixteenth hN (bIndToSuffixProtocol hk π)
    (bIndToSuffixProtocol_solves hk hsolve)
  change 3 * ((n - k) * (n - k)) ≤ 8 * π.msgBits + 8 at h
  linarith [show (n - k) ^ 2 = (n - k) * (n - k) from sq (n - k)]

/-- **`Theorem 4` (`Dark & Konrad '20`, `BInd_{n,k}` at error `≤ 1 / 3`):**
For `k < n`, every `c`-bit `1`-way randomized protocol solving `BInd_{n,k}` with worst-case error
at most `1 / 3` satisfies `3 * (n - k)^2 ≤ 1160 * c + 8`. -/
theorem dk20_theorem4_bInd_one_way_lb {n k : Nat} (hk : k < n)
    (π : OneWayRandProtocol (BIndMatrix n) (BIndQuery n k) Bool)
    (hsolve : SolvesBIndWithErr π 1 3) :
    3 * (n - k) ^ 2 ≤ 1160 * π.msgBits + 8 := by
  have hN : 1 ≤ (n - k) * (n - k) := Nat.mul_pos (by omega) (by omega)
  have h := suffixAugIndex_one_way_lb hN (bIndToSuffixProtocol hk π)
    (bIndToSuffixProtocol_solves hk hsolve)
  change 3 * ((n - k) * (n - k)) ≤ 1160 * π.msgBits + 8 at h
  linarith [show (n - k) ^ 2 = (n - k) * (n - k) from sq (n - k)]

end Theorem3And4

/-! ## Section 3: Arbitrary `ProbDist` One-Way Protocol Discretization Bridge -/

section ProbDistBridge

/-- Public-coin `1`-way randomized communication protocol over an arbitrary finite real probability
space `(Coin, coinDist : ProbDist Coin)` sending `msgBits` bits from Alice (`X`) to Bob (`Y → α`). -/
structure ProbOneWayProtocol (X Y α : Type) where
  -- Finite type of public random coins.
  Coin : Type
  -- Finiteness of public coin space.
  [coinFintype : Fintype Coin]
  -- Nonemptiness of public coin space.
  [coinNonempty : Nonempty Coin]
  -- Real probability mass function over coins.
  coinDist : ProbDist Coin
  -- Number of bits sent in Alice's `1`-way message.
  msgBits : Nat
  -- Alice's encoding map `Coin → X → Fin (2 ^ msgBits)`.
  alice : Coin → X → Fin (2 ^ msgBits)
  -- Bob's decoding map `Coin → Fin (2 ^ msgBits) → Y → α`.
  bob : Coin → Fin (2 ^ msgBits) → Y → α

attribute [instance] ProbOneWayProtocol.coinFintype ProbOneWayProtocol.coinNonempty

/-- `π : ProbOneWayProtocol` solves `BInd_{n,k}` with worst-case error probability at most `ε`. -/
def SolvesBIndProbReal {n k : Nat}
    (π : ProbOneWayProtocol (BIndMatrix n) (BIndQuery n k) Bool) (ε : ℝ) : Prop :=
  ∀ (A : BIndMatrix n) (x y : Fin (n - k)),
    open Classical in
    probEvent π.coinDist (fun r =>
      π.bob r (π.alice r A) (trueBIndQuery n k A x y) !=
        A ⟨x.1, by have hx := x.isLt; omega⟩ ⟨y.1, by have hy := y.isLt; omega⟩) ≤ ε

/-- Explicit table of `M` coin draws approximating a finite real distribution `D : ProbDist Ω`
within total variation error at most `Fintype.card Ω / M`. -/
noncomputable def discretizeCoinTable {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (D : ProbDist Ω) (M : Nat) (_hM : 0 < M) : Fin M → Ω :=
  let m := Fintype.card Ω
  let e : Fin m ≃ Ω := (Fintype.equivFin Ω).symm
  let cnt : Fin m → Nat := fun i => Nat.floor ((M : ℝ) * D.p (e i))
  let hsum_le : ∑ i : Fin m, cnt i ≤ M := by
    have hr : (∑ i : Fin m, (cnt i : ℝ)) ≤ (M : ℝ) := by
      calc
        ∑ i : Fin m, (cnt i : ℝ)
            ≤ ∑ i : Fin m, (M : ℝ) * D.p (e i) := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (D.nonneg _))
        _ = (M : ℝ) * ∑ i : Fin m, D.p (e i) := by rw [Finset.mul_sum]
        _ = (M : ℝ) * ∑ ω : Ω, D.p ω := by rw [Fintype.sum_equiv e _ _ fun _ => rfl]
        _ = (M : ℝ) := by rw [D.sum_one, mul_one]
    exact_mod_cast hr
  let rem : Nat := M - ∑ i : Fin m, cnt i
  let w : Fin m → Nat := fun i => cnt i + if i.1 = 0 then rem else 0
  let hw_sum : ∑ i : Fin m, w i = M := by
    have hm_pos : 0 < m := Fintype.card_pos
    have h0 : ∑ i : Fin m, (if i.1 = 0 then rem else 0) = rem := by
      rw [Finset.sum_eq_single (⟨0, hm_pos⟩ : Fin m)]
      · simp
      · intro b _ hb
        have hb0 : b.1 ≠ 0 := fun hz => hb (Fin.ext hz)
        simp [hb0]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    calc
      ∑ i : Fin m, w i
          = (∑ i : Fin m, cnt i) + ∑ i : Fin m, (if i.1 = 0 then rem else 0) :=
            Finset.sum_add_distrib
      _ = (∑ i : Fin m, cnt i) + rem := by rw [h0]
      _ = M := Nat.add_sub_of_le hsum_le
  let tbl : List Ω := (List.finRange m).flatMap fun i => List.replicate (w i) (e i)
  let hlen : tbl.length = M := by
    dsimp [tbl]
    rw [List.length_flatMap]
    have hsum_list :
        ((List.finRange m).map (fun i => (List.replicate (w i) (e i)).length)).sum =
          ∑ i : Fin m, w i := by
      simp_rw [List.length_replicate]
      rw [← Fin.sum_univ_def]
    rw [hsum_list, hw_sum]
  fun r => tbl[r.1]'(by rw [hlen]; exact r.isLt)

/-- On every predicate `P : Ω → Prop`, the uniform empirical frequency over `discretizeCoinTable D M`
exceeds `probEvent D P` by at most `Fintype.card Ω / M`. -/
theorem discretizeCoinTable_prob_le {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (D : ProbDist Ω) (M : Nat) (hM : 0 < M) (P : Ω → Prop) [DecidablePred P] :
    ((Finset.univ.filter fun r : Fin M => P (discretizeCoinTable D M hM r)).card : ℝ) ≤
      (M : ℝ) * probEvent D P + (Fintype.card Ω : ℝ) := by
  classical
  let m := Fintype.card Ω
  let e : Fin m ≃ Ω := (Fintype.equivFin Ω).symm
  let cnt : Fin m → Nat := fun i => Nat.floor ((M : ℝ) * D.p (e i))
  let hsum_le : ∑ i : Fin m, cnt i ≤ M := by
    have hr : (∑ i : Fin m, (cnt i : ℝ)) ≤ (M : ℝ) := by
      calc
        ∑ i : Fin m, (cnt i : ℝ)
            ≤ ∑ i : Fin m, (M : ℝ) * D.p (e i) :=
              Finset.sum_le_sum fun i _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (D.nonneg _))
        _ = (M : ℝ) * ∑ i : Fin m, D.p (e i) := by rw [Finset.mul_sum]
        _ = (M : ℝ) * ∑ ω : Ω, D.p ω := by rw [Fintype.sum_equiv e _ _ fun _ => rfl]
        _ = (M : ℝ) := by rw [D.sum_one, mul_one]
    exact_mod_cast hr
  let rem : Nat := M - ∑ i : Fin m, cnt i
  let w : Fin m → Nat := fun i => cnt i + if i.1 = 0 then rem else 0
  have hrem_lt : (rem : ℝ) ≤ (m : ℝ) := by
    have hdiff : (M : ℝ) - ∑ i : Fin m, (cnt i : ℝ) < (m : ℝ) := by
      have hm_sum : (M : ℝ) = ∑ i : Fin m, (M : ℝ) * D.p (e i) := by
        rw [← Finset.mul_sum, Fintype.sum_equiv e _ _ fun _ => rfl, D.sum_one, mul_one]
      rw [hm_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin m, (M : ℝ) * D.p (e i) - (cnt i : ℝ) < 1 := fun i => by
        have hlt := Nat.lt_floor_add_one ((M : ℝ) * D.p (e i))
        dsimp [cnt]; linarith
      calc
        ∑ i : Fin m, ((M : ℝ) * D.p (e i) - (cnt i : ℝ))
            < ∑ _i : Fin m, (1 : ℝ) :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hterm i
        _ = (m : ℝ) := by simp [m]
    have hrem_r : (rem : ℝ) = (M : ℝ) - ∑ i : Fin m, (cnt i : ℝ) := by
      have hcs : ((M - ∑ i : Fin m, cnt i : Nat) : ℝ) = (M : ℝ) - ∑ i : Fin m, (cnt i : ℝ) := by
        rw [Nat.cast_sub hsum_le]
        push_cast
        rfl
      exact hcs
    linarith
  let tbl : List Ω := (List.finRange m).flatMap fun i => List.replicate (w i) (e i)
  have hlen : tbl.length = M := by
    dsimp [tbl]
    rw [List.length_flatMap]
    have hm_pos : 0 < m := Fintype.card_pos
    have h0 : ∑ i : Fin m, (if i.1 = 0 then rem else 0) = rem := by
      rw [Finset.sum_eq_single (⟨0, hm_pos⟩ : Fin m)]
      · simp
      · intro b _ hb
        have hb0 : b.1 ≠ 0 := fun hz => hb (Fin.ext hz)
        simp [hb0]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    have hw_sum : ∑ i : Fin m, w i = M := by
      calc
        ∑ i : Fin m, w i
            = (∑ i : Fin m, cnt i) + ∑ i : Fin m, (if i.1 = 0 then rem else 0) :=
              Finset.sum_add_distrib
        _ = (∑ i : Fin m, cnt i) + rem := by rw [h0]
        _ = M := Nat.add_sub_of_le hsum_le
    have hsum_list :
        ((List.finRange m).map (fun i => (List.replicate (w i) (e i)).length)).sum =
          ∑ i : Fin m, w i := by
      simp_rw [List.length_replicate]
      rw [← Fin.sum_univ_def]
    rw [hsum_list, hw_sum]
  have hflt_eq :
      (Finset.univ.filter fun r : Fin M => P (discretizeCoinTable D M hM r)).card =
        tbl.countP (fun ω => decide (P ω)) := by
    have htbl_eq : ∀ r : Fin M, discretizeCoinTable D M hM r = tbl[r.1]'(by rw [hlen]; exact r.isLt) :=
      fun _ => rfl
    simp_rw [htbl_eq]
    have hfin : (Finset.univ.filter fun r : Fin M => P (tbl[r.1]'(by rw [hlen]; exact r.isLt))).card =
        ((List.finRange M).filter (fun r : Fin M =>
          decide (P (tbl[r.1]'(by rw [hlen]; exact r.isLt))))).length := by
      have hnd : ((List.finRange M).filter fun r : Fin M =>
          decide (P (tbl[r.1]'(by rw [hlen]; exact r.isLt)))).Nodup :=
        (List.nodup_finRange M).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1
      ext r
      simp
    rw [hfin, ← List.countP_eq_length_filter]
    have hmap : tbl = (List.finRange M).map (fun r : Fin M => tbl[r.1]'(by rw [hlen]; exact r.isLt)) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 _hi2
        simp
    conv_rhs => rw [hmap, List.countP_map]
    rfl
  have hcount_sum :
      tbl.countP (fun ω => decide (P ω)) =
        ∑ i : Fin m, if P (e i) then w i else 0 := by
    dsimp [tbl]
    rw [List.countP_flatMap, Function.comp_def]
    simp_rw [List.countP_replicate]
    rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [hflt_eq, hcount_sum]
  push_cast
  calc
    ∑ i : Fin m, (if P (e i) then (w i : ℝ) else 0)
        ≤ ∑ i : Fin m,
            ((if P (e i) then (M : ℝ) * D.p (e i) else 0) +
              (if i.1 = 0 then (rem : ℝ) else 0)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hP : P (e i)
          · simp only [hP, ↓reduceIte]
            dsimp [w]
            push_cast
            have hfl := Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (D.nonneg (e i)))
            split_ifs with h0 <;> linarith
          · simp only [hP, ↓reduceIte, zero_add]
            split_ifs <;> [exact Nat.cast_nonneg rem; exact le_rfl]
    _ = (∑ i : Fin m, if P (e i) then (M : ℝ) * D.p (e i) else 0) +
          ∑ i : Fin m, if i.1 = 0 then (rem : ℝ) else 0 := Finset.sum_add_distrib
    _ ≤ (M : ℝ) * probEvent D P + (rem : ℝ) := by
          have h1 : (∑ i : Fin m, if P (e i) then (M : ℝ) * D.p (e i) else 0) =
              (M : ℝ) * probEvent D P := by
            unfold probEvent
            rw [Finset.mul_sum]
            rw [← Fintype.sum_equiv e
              (fun i => (M : ℝ) * if P (e i) then D.p (e i) else 0)
              (fun ω => (M : ℝ) * if P ω then D.p ω else 0)
              (fun _ => rfl)]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> ring
          have h2 : (∑ i : Fin m, if i.1 = 0 then (rem : ℝ) else 0) = (rem : ℝ) := by
            rw [Finset.sum_eq_single (⟨0, Fintype.card_pos⟩ : Fin m)]
            · simp
            · intro b _ hb
              have hb0 : b.1 ≠ 0 := fun hz => hb (Fin.ext hz)
              simp [hb0]
            · intro habs; exact absurd (Finset.mem_univ _) habs
          rw [h1, h2]
    _ ≤ (M : ℝ) * probEvent D P + (m : ℝ) := add_le_add_right hrem_lt _

/-- Discretize any `ProbOneWayProtocol` into a uniform `DBIPW.OneWayRandProtocol` using
`M = 1000 * Fintype.card π.Coin` coins with identical `msgBits`. -/
noncomputable def probOneWayToDBIPW {X Y α : Type}
    (π : ProbOneWayProtocol X Y α) : OneWayRandProtocol X Y α where
  numCoins := 1000 * Fintype.card π.Coin
  numCoins_pos := Nat.mul_pos (by decide) Fintype.card_pos
  msgBits := π.msgBits
  alice r x := π.alice (discretizeCoinTable π.coinDist (1000 * Fintype.card π.Coin)
    (Nat.mul_pos (by decide) Fintype.card_pos) r) x
  bob r m y := π.bob (discretizeCoinTable π.coinDist (1000 * Fintype.card π.Coin)
    (Nat.mul_pos (by decide) Fintype.card_pos) r) m y

/-- **`Theorem 4` for arbitrary `ProbDist` protocols (`err ≤ 1 / 20`):**
Any `ProbOneWayProtocol` solving `BInd_{n,k}` with error `≤ 1 / 20` discretizes to a `1 / 16`-error
`DBIPW` protocol of identical message length, forcing `3 * (n - k)^2 ≤ 8 * π.msgBits + 8`. -/
theorem dk20_theorem4_bInd_prob_lb_twentieth {n k : Nat} (hk : k < n)
    (π : ProbOneWayProtocol (BIndMatrix n) (BIndQuery n k) Bool)
    (hsolve : SolvesBIndProbReal π (1 / 20)) :
    3 * (n - k) ^ 2 ≤ 8 * π.msgBits + 8 := by
  classical
  let m := Fintype.card π.Coin
  have hm : 0 < m := Fintype.card_pos
  let M := 1000 * m
  have hM : 0 < M := Nat.mul_pos (by decide) hm
  have h16 : SolvesBIndWithErr (probOneWayToDBIPW π) 1 16 := by
    intro A x y
    let E : π.Coin → Prop := fun c =>
      (π.bob c (π.alice c A) (trueBIndQuery n k A x y) !=
        A ⟨x.1, by have hx := x.isLt; omega⟩ ⟨y.1, by have hy := y.isLt; omega⟩) = true
    have hprob : probEvent π.coinDist E ≤ 1 / 20 := by
      simpa [E] using hsolve A x y
    have hdisc := discretizeCoinTable_prob_le π.coinDist M hM E
    have hr_le : ((16 * bIndErrCount (probOneWayToDBIPW π) A x y : Nat) : ℝ) ≤
        ((1 * (probOneWayToDBIPW π).numCoins : Nat) : ℝ) := by
      have hcnt_eq : (bIndErrCount (probOneWayToDBIPW π) A x y : ℝ) =
          ((Finset.univ.filter fun r : Fin M => E (discretizeCoinTable π.coinDist M hM r)).card : ℝ) := by
        rfl
      push_cast
      rw [hcnt_eq]
      have hM_eq : ((probOneWayToDBIPW π).numCoins : ℝ) = (1000 : ℝ) * (m : ℝ) := by
        dsimp [probOneWayToDBIPW]; push_cast; ring
      rw [hM_eq]
      have hM_r : (M : ℝ) = (1000 : ℝ) * (m : ℝ) := by dsimp [M]; push_cast; ring
      rw [hM_r] at hdisc
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    exact_mod_cast hr_le
  have hlb := dk20_theorem4_bInd_one_way_lb_sixteenth hk (probOneWayToDBIPW π) h16
  dsimp [probOneWayToDBIPW] at hlb
  exact hlb

/-- **`Theorem 4` for arbitrary `ProbDist` protocols (`err ≤ 3 / 10`):**
Any `ProbOneWayProtocol` solving `BInd_{n,k}` with error `≤ 3 / 10` discretizes to a `1 / 3`-error
`DBIPW` protocol of identical message length, forcing `3 * (n - k)^2 ≤ 1160 * π.msgBits + 8`. -/
theorem dk20_theorem4_bInd_prob_lb_three_tenths {n k : Nat} (hk : k < n)
    (π : ProbOneWayProtocol (BIndMatrix n) (BIndQuery n k) Bool)
    (hsolve : SolvesBIndProbReal π (3 / 10)) :
    3 * (n - k) ^ 2 ≤ 1160 * π.msgBits + 8 := by
  classical
  let m := Fintype.card π.Coin
  have hm : 0 < m := Fintype.card_pos
  let M := 1000 * m
  have hM : 0 < M := Nat.mul_pos (by decide) hm
  have h3 : SolvesBIndWithErr (probOneWayToDBIPW π) 1 3 := by
    intro A x y
    let E : π.Coin → Prop := fun c =>
      (π.bob c (π.alice c A) (trueBIndQuery n k A x y) !=
        A ⟨x.1, by have hx := x.isLt; omega⟩ ⟨y.1, by have hy := y.isLt; omega⟩) = true
    have hprob : probEvent π.coinDist E ≤ 3 / 10 := by
      simpa [E] using hsolve A x y
    have hdisc := discretizeCoinTable_prob_le π.coinDist M hM E
    have hr_le : ((3 * bIndErrCount (probOneWayToDBIPW π) A x y : Nat) : ℝ) ≤
        ((1 * (probOneWayToDBIPW π).numCoins : Nat) : ℝ) := by
      have hcnt_eq : (bIndErrCount (probOneWayToDBIPW π) A x y : ℝ) =
          ((Finset.univ.filter fun r : Fin M => E (discretizeCoinTable π.coinDist M hM r)).card : ℝ) := by
        rfl
      push_cast
      rw [hcnt_eq]
      have hM_eq : ((probOneWayToDBIPW π).numCoins : ℝ) = (1000 : ℝ) * (m : ℝ) := by
        dsimp [probOneWayToDBIPW]; push_cast; ring
      rw [hM_eq]
      have hM_r : (M : ℝ) = (1000 : ℝ) * (m : ℝ) := by dsimp [M]; push_cast; ring
      rw [hM_r] at hdisc
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    exact_mod_cast hr_le
  have hlb := dk20_theorem4_bInd_one_way_lb hk (probOneWayToDBIPW π) h3
  dsimp [probOneWayToDBIPW] at hlb
  exact hlb

end ProbDistBridge

/-! ## Section 4: Product & Pair `ProbDist` Concentration Helpers -/

section ProductProbDistHelpers

/-- Independent product distribution `D₁ × D₂` on `Ω₁ × Ω₂`. -/
noncomputable def pairProbDist {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (D₁ : ProbDist Ω₁) (D₂ : ProbDist Ω₂) : ProbDist (Ω₁ × Ω₂) where
  p ω := D₁.p ω.1 * D₂.p ω.2
  nonneg ω := mul_nonneg (D₁.nonneg ω.1) (D₂.nonneg ω.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, D₂.sum_one, mul_one, D₁.sum_one]

/-- Marginal event probability under `pairProbDist D₁ D₂` when the event depends only on the first
coordinate. -/
theorem probEvent_pairProbDist_fst {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (D₁ : ProbDist Ω₁) (D₂ : ProbDist Ω₂) (E : Ω₁ → Prop) [DecidablePred E] :
    probEvent (pairProbDist D₁ D₂) (fun ω => E ω.1) = probEvent D₁ E := by
  unfold probEvent pairProbDist
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : E x
  · simp only [h, ↓reduceIte, ← Finset.mul_sum, D₂.sum_one, mul_one]
  · simp [h]

/-- Marginal event probability under `pairProbDist D₁ D₂` when the event depends only on the second
coordinate. -/
theorem probEvent_pairProbDist_snd {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (D₁ : ProbDist Ω₁) (D₂ : ProbDist Ω₂) (E : Ω₂ → Prop) [DecidablePred E] :
    probEvent (pairProbDist D₁ D₂) (fun ω => E ω.2) = probEvent D₂ E := by
  unfold probEvent pairProbDist
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : E y
  · simp only [h, ↓reduceIte, ← Finset.sum_mul, D₁.sum_one, one_mul]
  · simp [h]

/-- Joint event bound for a conditional event on `pairProbDist D₁ D₂`: if for every `x` with
`P₁ x`, `Pr_{D₂}[P₂ x ·] ≤ b`, then `Pr_{D₁ × D₂}[P₁ ω.1 ∧ P₂ ω.1 ω.2] ≤ b * Pr_{D₁}[P₁]`. -/
theorem probEvent_pairProbDist_cond_le {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (D₁ : ProbDist Ω₁) (D₂ : ProbDist Ω₂) (P₁ : Ω₁ → Prop) (P₂ : Ω₁ → Ω₂ → Prop)
    [DecidablePred P₁] [∀ x, DecidablePred (P₂ x)] {b : ℝ} (_hb : 0 ≤ b)
    (hcond : ∀ x, P₁ x → probEvent D₂ (P₂ x) ≤ b) :
    probEvent (pairProbDist D₁ D₂) (fun ω => P₁ ω.1 ∧ P₂ ω.1 ω.2) ≤ b * probEvent D₁ P₁ := by
  unfold probEvent pairProbDist
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h1 : P₁ x
  · have h2 : (∑ y : Ω₂, if P₁ x ∧ P₂ x y then D₁.p x * D₂.p y else 0) =
        D₁.p x * ∑ y : Ω₂, if P₂ x y then D₂.p y else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [h1]
    rw [h2]
    simp only [h1, ↓reduceIte]
    have hc := hcond x h1
    unfold probEvent at hc
    calc
      D₁.p x * ∑ y : Ω₂, (if P₂ x y then D₂.p y else 0) ≤ D₁.p x * b :=
        mul_le_mul_of_nonneg_left hc (D₁.nonneg x)
      _ = b * D₁.p x := mul_comm _ _
  · simp [h1]

/-- Lower bound counterpart of `probEvent_pairProbDist_cond_le`: if for every `x` with `P₁ x`,
`b ≤ Pr_{D₂}[P₂ x ·]`, then `b * Pr_{D₁}[P₁] ≤ Pr_{D₁ × D₂}[P₁ ω.1 ∧ P₂ ω.1 ω.2]`. -/
theorem probEvent_pairProbDist_cond_ge {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (D₁ : ProbDist Ω₁) (D₂ : ProbDist Ω₂) (P₁ : Ω₁ → Prop) (P₂ : Ω₁ → Ω₂ → Prop)
    [DecidablePred P₁] [∀ x, DecidablePred (P₂ x)] {b : ℝ}
    (hcond : ∀ x, P₁ x → b ≤ probEvent D₂ (P₂ x)) :
    b * probEvent D₁ P₁ ≤ probEvent (pairProbDist D₁ D₂) (fun ω => P₁ ω.1 ∧ P₂ ω.1 ω.2) := by
  unfold probEvent pairProbDist
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h1 : P₁ x
  · have h2 : (∑ y : Ω₂, if P₁ x ∧ P₂ x y then D₁.p x * D₂.p y else 0) =
        D₁.p x * ∑ y : Ω₂, if P₂ x y then D₂.p y else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [h1]
    rw [h2]
    simp only [h1, ↓reduceIte]
    have hc := hcond x h1
    unfold probEvent at hc
    calc
      b * D₁.p x = D₁.p x * b := mul_comm _ _
      _ ≤ D₁.p x * ∑ y : Ω₂, (if P₂ x y then D₂.p y else 0) :=
        mul_le_mul_of_nonneg_left hc (D₁.nonneg x)
  · simp [h1]

/-- `l`-fold independent product distribution `D^l` on `Fin l → Ω`. -/
noncomputable def iidProbDist (l : Nat) {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) :
    ProbDist (Fin l → Ω) where
  p f := ∏ i : Fin l, D.p (f i)
  nonneg f := Finset.prod_nonneg fun i _ => D.nonneg (f i)
  sum_one := by
    rw [← Fintype.prod_sum]
    simp [D.sum_one]

/-- Expectation of a subset product of coordinatewise Boolean predicates `i ↦ E (f i)` under
`iidProbDist l D` equals `(Pr_D[E = true]) ^ |S|`. -/
theorem expect_subsetProd_iidProbDist {l : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (E : Ω → Bool) (S : Finset (Fin l)) :
    expect (iidProbDist l D) (subsetProd (fun i (f : Fin l → Ω) => E (f i)) S) =
      (probEvent D (fun ω => E ω = true)) ^ S.card := by
  unfold expect iidProbDist subsetProd
  dsimp only
  have hrew :
      ∀ f : Fin l → Ω,
        (∏ i : Fin l, D.p (f i)) * (∏ i ∈ S, boolInd (E (f i))) =
          ∏ i : Fin l, D.p (f i) * (if i ∈ S then boolInd (E (f i)) else 1) := by
    intro f
    have hsplit : (∏ i ∈ S, boolInd (E (f i))) =
        ∏ i : Fin l, (if i ∈ S then boolInd (E (f i)) else 1) := by
      symm
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    rw [hsplit, ← Finset.prod_mul_distrib]
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun i ω => D.p ω * (if i ∈ S then boolInd (E ω) else 1))]
  have hcol : ∀ i : Fin l,
      (∑ ω : Ω, D.p ω * (if i ∈ S then boolInd (E ω) else 1)) =
        if i ∈ S then probEvent D (fun ω => E ω = true) else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      exact expect_boolInd D E
    · simp only [hi, ↓reduceIte, mul_one, D.sum_one]
  simp_rw [hcol, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- `HasAllSubsetProdBound` for coordinatewise i.i.d. indicators with marginal upper bound `δ`. -/
theorem iidProbDist_hasAllSubsetProdBound {l : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (E : Ω → Bool) {δ : ℝ}
    (hδ : probEvent D (fun ω => E ω = true) ≤ δ) :
    HasAllSubsetProdBound (iidProbDist l D) (fun i (f : Fin l → Ω) => E (f i)) δ := by
  intro S
  rw [expect_subsetProd_iidProbDist]
  exact pow_le_pow_left₀ (probEvent_nonneg D _) hδ S.card

/-- Complemented `HasAllSubsetProdBound` for coordinatewise i.i.d. indicators with marginal lower
bound `δ ≤ Pr_D[E = true]`. -/
theorem iidProbDist_not_hasAllSubsetProdBound {l : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (E : Ω → Bool) {δ : ℝ}
    (hδ : δ ≤ probEvent D (fun ω => E ω = true)) :
    HasAllSubsetProdBound (iidProbDist l D) (fun i (f : Fin l → Ω) => !E (f i)) (1 - δ) := by
  apply iidProbDist_hasAllSubsetProdBound D (fun ω => !E ω)
  have hnot : probEvent D (fun ω => (!E ω) = true) = 1 - probEvent D (fun ω => E ω = true) := by
    have heq : probEvent D (fun ω => (!E ω) = true) = probEvent D (fun ω => ¬(E ω = true)) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun ω _ => ?_
      cases E ω <;> simp
    rw [heq, probEvent_not]
  linarith

/-- First-hit decomposition over `iidProbDist l D`:
`Pr[∃ j₀, (∀ j < j₀, ¬Z (f j)) ∧ Z (f j₀) ∧ Bad (f j₀)] ≤ (1 - (1 - p)^l) * (Pr[Z ∧ Bad] / p)`
and in particular when `p = Pr[Z]`, `≤ (Pr[Z ∧ Bad] / Pr[Z])` (Wait: stated cleanly without
division when `0 < p`, or `p * Pr[first-hit ∧ Bad] ≤ Pr[Z ∧ Bad]`). -/
theorem iidProbDist_first_hit_prob {l : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (Z Bad : Ω → Prop) [DecidablePred Z] [DecidablePred Bad]
    {p b : ℝ} (hp : probEvent D Z = p) (hp_pos : 0 < p) (hb : probEvent D (fun ω => Z ω ∧ Bad ω) ≤ p * b) :
    probEvent (iidProbDist l D)
      (fun f => (∃ j : Fin l, Z (f j)) ∧ ∀ j : Fin l, Z (f j) → Bad (f j)) ≤ b := by
  classical
  have hb_nn : 0 ≤ b := by
    have hnn := probEvent_nonneg D (fun ω => Z ω ∧ Bad ω)
    nlinarith
  have hp_le1 : p ≤ 1 := by rw [← hp]; exact probEvent_le_one D Z
  have hsub :
      probEvent (iidProbDist l D)
        (fun f => (∃ j : Fin l, Z (f j)) ∧ ∀ j : Fin l, Z (f j) → Bad (f j)) ≤
      ∑ j₀ : Fin l,
        probEvent (iidProbDist l D)
          (fun f => (∀ j : Fin l, j.1 < j₀.1 → ¬Z (f j)) ∧ Z (f j₀) ∧ Bad (f j₀)) := by
    let ev : Fin l → (Fin l → Ω) → Prop := fun j₀ f =>
      (∀ j : Fin l, j.1 < j₀.1 → ¬Z (f j)) ∧ Z (f j₀) ∧ Bad (f j₀)
    have himp : ∀ f : Fin l → Ω,
        ((∃ j : Fin l, Z (f j)) ∧ ∀ j : Fin l, Z (f j) → Bad (f j)) →
        ∃ j₀ : Fin l, ev j₀ f := by
      intro f ⟨⟨j, hj⟩, hbad⟩
      have hne : (Finset.univ.filter fun i : Fin l => Z (f i)).Nonempty :=
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let j₀ := (Finset.univ.filter fun i : Fin l => Z (f i)).min' hne
      have hj₀_mem := Finset.min'_mem (Finset.univ.filter fun i : Fin l => Z (f i)) hne
      have hj₀_Z : Z (f j₀) := (Finset.mem_filter.mp hj₀_mem).2
      refine ⟨j₀, fun i hi hZi => ?_, hj₀_Z, hbad j₀ hj₀_Z⟩
      have hle := Finset.min'_le (Finset.univ.filter fun k : Fin l => Z (f k)) i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hZi⟩)
      change j₀ ≤ i at hle
      exact absurd hle (not_le_of_gt hi)
    have h1 :
        probEvent (iidProbDist l D)
          (fun f => (∃ j : Fin l, Z (f j)) ∧ ∀ j : Fin l, Z (f j) → Bad (f j)) ≤
        probEvent (iidProbDist l D) (fun f => ∃ j₀ : Fin l, ev j₀ f) :=
      probEvent_mono _ himp
    have h2 :
        probEvent (iidProbDist l D) (fun f => ∃ j₀ : Fin l, ev j₀ f) ≤
          ∑ j₀ : Fin l, probEvent (iidProbDist l D) (ev j₀) := by
      unfold probEvent
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun f _ => ?_
      by_cases hex : ∃ j₀ : Fin l, ev j₀ f
      · rcases hex with ⟨j₀, hj₀⟩
        have hex' : ∃ j : Fin l, ev j f := ⟨j₀, hj₀⟩
        refine le_trans ?_ (Finset.single_le_sum (fun j _ => by
            by_cases hj : ev j f
            · simp [hj, (iidProbDist l D).nonneg f]
            · simp [hj]) (Finset.mem_univ j₀))
        simp [hex', hj₀]
      · simp only [hex, ↓reduceIte]
        have hzero : ∀ j₀ : Fin l, (if ev j₀ f then (iidProbDist l D).p f else 0) = 0 := fun j₀ => by
          have hno : ¬ev j₀ f := fun h => hex ⟨j₀, h⟩
          simp [hno]
        simp [hzero]
    exact le_trans h1 h2
  have hterm : ∀ j₀ : Fin l,
      probEvent (iidProbDist l D)
        (fun f => (∀ j : Fin l, j.1 < j₀.1 → ¬Z (f j)) ∧ Z (f j₀) ∧ Bad (f j₀)) ≤
        (1 - p) ^ j₀.1 * (p * b) := by
    intro j₀
    unfold probEvent iidProbDist
    dsimp only
    let fac : Fin l → Ω → ℝ := fun j ω =>
      if j.1 < j₀.1 then (if ¬Z ω then D.p ω else 0)
      else if j = j₀ then (if Z ω ∧ Bad ω then D.p ω else 0)
      else D.p ω
    have heq : ∀ f : Fin l → Ω,
        (if (∀ j : Fin l, j.1 < j₀.1 → ¬Z (f j)) ∧ Z (f j₀) ∧ Bad (f j₀)
          then ∏ j : Fin l, D.p (f j) else 0) =
        ∏ j : Fin l, fac j (f j) := by
      intro f
      by_cases hcond : (∀ j : Fin l, j.1 < j₀.1 → ¬Z (f j)) ∧ Z (f j₀) ∧ Bad (f j₀)
      · have hprod : (∏ j : Fin l, D.p (f j)) = ∏ j : Fin l, fac j (f j) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          dsimp [fac]
          by_cases h1 : j.1 < j₀.1
          · simp [h1, hcond.1 j h1]
          · by_cases h2 : j = j₀
            · subst h2; simp [hcond.2]
            · simp [h1, h2]
        split_ifs
        exact hprod
      · have hzero : ∏ j : Fin l, fac j (f j) = 0 := by
          by_cases h1 : ∀ j : Fin l, j.1 < j₀.1 → ¬Z (f j)
          · have hnot2 : ¬(Z (f j₀) ∧ Bad (f j₀)) := fun h2 => hcond ⟨h1, h2⟩
            refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
            dsimp [fac]
            simp [hnot2]
          · push Not at h1
            rcases h1 with ⟨j, hjlt, hZj⟩
            refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
            dsimp [fac]
            simp [hjlt, hZj]
        split_ifs
        exact hzero.symm
    simp_rw [heq, ← Fintype.prod_sum]
    have hfac_sum : ∀ j : Fin l,
        (∑ ω : Ω, fac j ω) ≤
          if j.1 < j₀.1 then (1 - p) else if j = j₀ then p * b else 1 := by
      intro j
      dsimp [fac]
      split_ifs with h1 h2
      · have hnot : (∑ ω : Ω, if ¬Z ω then D.p ω else 0) = 1 - p := by
          rw [← hp]
          exact probEvent_not D Z
        exact le_of_eq hnot
      · exact hb
      · exact le_of_eq D.sum_one
    have hfac_nn : ∀ j : Fin l, 0 ≤ ∑ ω : Ω, fac j ω := fun j =>
      Finset.sum_nonneg fun ω _ => by
        dsimp [fac]
        split_ifs <;> first | exact D.nonneg ω | exact le_rfl
    have hprod_le : (∏ j : Fin l, ∑ ω : Ω, fac j ω) ≤
        ∏ j : Fin l, (if j.1 < j₀.1 then (1 - p) else if j = j₀ then p * b else 1) :=
      Finset.prod_le_prod₀ (fun j _ => hfac_nn j) (fun j _ => hfac_sum j)
    refine le_trans hprod_le (le_of_eq ?_)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hlead : (if j₀.1 < j₀.1 then (1 - p) else if j₀ = j₀ then p * b else 1) = p * b := by
      simp
    rw [hlead, mul_comm (p * b), Finset.erase_eq]
    congr 1
    let S : Finset (Fin l) := Finset.univ.filter (fun j : Fin l => j.1 < j₀.1)
    have hS_sub : S ⊆ Finset.univ \ {j₀} := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨Finset.mem_univ j, fun h => by subst h; exact Nat.lt_irrefl _ hj.2⟩
    have hrest :
        ∏ j ∈ Finset.univ \ {j₀}, (if j.1 < j₀.1 then (1 - p) else if j = j₀ then p * b else 1) =
          ∏ j ∈ S, (1 - p) := by
      rw [← Finset.prod_sdiff hS_sub]
      have hone : ∏ j ∈ (Finset.univ \ {j₀}) \ S,
          (if j.1 < j₀.1 then (1 - p) else if j = j₀ then p * b else 1) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_filter] at hj
        have hnj : ¬(j.1 < j₀.1) := fun hlt => hj.2 ⟨Finset.mem_univ j, hlt⟩
        simp [hnj, hj.1.2]
      rw [hone, one_mul]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjlt : j.1 < j₀.1 := (Finset.mem_filter.mp hj).2
      simp [hjlt]
    have hS_card : S.card = j₀.1 := by
      have hbij : S.card = (Finset.range j₀.1).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_range]
          exact (Finset.mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨⟨k, lt_trans hk j₀.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
      rwa [Finset.card_range] at hbij
    rw [hrest, Finset.prod_const, hS_card]
  have hsum_le :
      (∑ j₀ : Fin l, (1 - p) ^ j₀.1 * (p * b)) ≤ b := by
    have hgeom : (∑ j₀ : Fin l, (1 - p) ^ j₀.1) * p = 1 - (1 - p) ^ l := by
      have hfin : (∑ j₀ : Fin l, (1 - p) ^ j₀.1) = ∑ k ∈ Finset.range l, (1 - p) ^ k := by
        rw [← Finset.sum_range fun k => (1 - p) ^ k]
      rw [hfin]
      have hgeom' : ∀ m : Nat, (∑ k ∈ Finset.range m, (1 - p) ^ k) * p = 1 - (1 - p) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_range_succ, add_mul, ih]
            ring
      exact hgeom' l
    calc
      ∑ j₀ : Fin l, (1 - p) ^ j₀.1 * (p * b)
          = ((∑ j₀ : Fin l, (1 - p) ^ j₀.1) * p) * b := by
            rw [← Finset.sum_mul]
            ring
      _ = (1 - (1 - p) ^ l) * b := by rw [hgeom]
      _ ≤ 1 * b := by
            refine mul_le_mul_of_nonneg_right ?_ hb_nn
            have h01 : 0 ≤ (1 - p) ^ l := pow_nonneg (by linarith) l
            linarith
      _ = b := one_mul b
  exact le_trans (le_trans hsub (Finset.sum_le_sum fun j₀ _ => hterm j₀)) hsum_le

/-- Pushing forward `unifProbDist (Fin n → Fin n → Bool)` along the diagonal entries of
`A ⊕ X` recovers `unifProbDist (Fin k → Bool)` exactly. -/
theorem mapProbDist_unifMatrix_diag {n k : Nat} (hk : k ≤ n)
    (A : BIndMatrix n) (x y : Fin (n - k)) :
    mapProbDist
      (fun (X : BIndMatrix n) (q : Fin k) =>
        xor (A ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
               ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
            (X ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
               ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩))
      (unifProbDist (BIndMatrix n)) =
    unifProbDist (Fin k → Bool) := by
  classical
  ext v
  unfold mapProbDist unifProbDist
  dsimp only
  let diagProj : BIndMatrix n → (Fin k → Bool) := fun X q =>
    xor (A ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
           ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
        (X ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
           ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
  change (∑ X : BIndMatrix n, if diagProj X = v then (Fintype.card (BIndMatrix n) : ℝ)⁻¹ else 0) =
    (Fintype.card (Fin k → Bool) : ℝ)⁻¹
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let idxSet : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin k)).image fun q =>
      (⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩,
       ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
  have hidx_card : idxSet.card = k := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro q₁ q₂ h
      have hx_eq : x.1 + q₁.1 = x.1 + q₂.1 := congrArg (fun p => p.1.1) h
      ext; omega
  let compSet : Finset (Fin n × Fin n) := Finset.univ \ idxSet
  have hcomp_card : compSet.card = n * n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, hidx_card]
  let fBij : {X : BIndMatrix n // diagProj X = v} ≃ (compSet → Bool) :=
    { toFun := fun ⟨X, _⟩ p => X p.1.1 p.1.2
      invFun := fun g =>
        ⟨fun i j =>
          if hp : (i, j) ∈ idxSet then
            xor (A i j) (v ⟨i.1 - x.1, by
              rcases Finset.mem_image.mp hp with ⟨q, _, hq⟩
              have hi : i.1 = x.1 + q.1 := congrArg (fun z => z.1.1) hq.symm
              have hq_lt := q.isLt
              omega⟩)
          else
            g ⟨(i, j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp⟩⟩,
         by
           funext q
           dsimp [diagProj]
           have hmem : (⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩,
               ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩) ∈ idxSet :=
             Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
           simp only [hmem, ↓reduceDIte]
           have hqeq : (⟨x.1 + q.1 - x.1, by
               rcases Finset.mem_image.mp hmem with ⟨q', _, hq'⟩
               have hi : x.1 + q.1 = x.1 + q'.1 := congrArg (fun z => z.1.1) hq'.symm
               have hq'_lt := q'.isLt
               omega⟩ : Fin k) = q := by
             ext; simp
           rw [hqeq]
           cases A ⟨x.1 + q.1, _⟩ ⟨y.1 + q.1, _⟩ <;> cases v q <;> simp⟩
      left_inv := fun ⟨X, hX⟩ => by
        apply Subtype.ext
        funext i j
        by_cases hp : (i, j) ∈ idxSet
        · simp only [hp, ↓reduceDIte]
          rcases Finset.mem_image.mp hp with ⟨q, _, hq⟩
          have hi : i = ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩ :=
            congrArg Prod.fst hq.symm
          have hj : j = ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩ :=
            congrArg Prod.snd hq.symm
          subst hi; subst hj
          have hvq := congrFun hX q
          dsimp [diagProj] at hvq
          have hqsub : ∀ (hlt : (⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩ : Fin n).1 - x.1 < k),
              (⟨(⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩ : Fin n).1 - x.1,
                hlt⟩ : Fin k) = q := fun _ => Fin.ext (by dsimp; omega)
          rw [hqsub, ← hvq]
          cases A ⟨x.1 + q.1, _⟩ ⟨y.1 + q.1, _⟩ <;> cases X ⟨x.1 + q.1, _⟩ ⟨y.1 + q.1, _⟩ <;> simp
        · simp only [hp, ↓reduceDIte]
      right_inv := fun g => by
        funext ⟨p, hp⟩
        have hnp : p ∉ idxSet := (Finset.mem_sdiff.mp hp).2
        simp [hnp] }
  have hflt_card :
      ((Finset.univ : Finset (BIndMatrix n)).filter fun X => diagProj X = v).card =
        2 ^ (n * n - k) := by
    have h1 : ((Finset.univ : Finset (BIndMatrix n)).filter fun X => diagProj X = v).card =
        Fintype.card {X : BIndMatrix n // diagProj X = v} := by
      rw [Fintype.card_subtype]
    rw [h1, Fintype.card_congr fBij, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, hcomp_card]
    simp
  have htot_card : Fintype.card (BIndMatrix n) = 2 ^ (n * n) := by
    unfold BIndMatrix
    simp [Fintype.card_pi, Finset.prod_const, pow_mul]
  have hvk_card : Fintype.card (Fin k → Bool) = 2 ^ k := by
    simp [Fintype.card_pi]
  rw [hflt_card, htot_card, hvk_card]
  have hk_le : k ≤ n * n := by
    calc
      k ≤ n := hk
      _ ≤ n * n := Nat.le_mul_self n
  have hpow : (2 : ℝ) ^ (n * n) = (2 : ℝ) ^ k * (2 : ℝ) ^ (n * n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  push_cast
  rw [hpow]
  field_simp

/-- `HasAllSubsetProdBound` for the `k` diagonal bits `(A ⊕ X)_{x+q, y+q}` under the uniform
matrix distribution `unifProbDist (BIndMatrix n)`. -/
theorem unifMatrix_diag_hasAllSubsetProdBound {n k : Nat} (hk : k ≤ n)
    (A : BIndMatrix n) (x y : Fin (n - k)) :
    HasAllSubsetProdBound (unifProbDist (BIndMatrix n))
      (fun (q : Fin k) (X : BIndMatrix n) =>
        xor (A ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
               ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
            (X ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
               ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩))
      ((1 : ℝ) / 2) := by
  intro S
  let f : BIndMatrix n → (Fin k → Bool) := fun X q =>
    xor (A ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
           ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
        (X ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
           ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
  have hexp :
      expect (unifProbDist (BIndMatrix n)) (subsetProd (fun q X => f X q) S) =
        expect (mapProbDist f (unifProbDist (BIndMatrix n)))
          (subsetProd (fun q (v : Fin k → Bool) => v q) S) := by
    rw [expect_mapProbDist]
    rfl
  rw [hexp, mapProbDist_unifMatrix_diag hk A x y]
  exact PNP.ConstructiveConcentrationIK10Atlas.unifBool_hasAllSubsetProdBound k S

/-- Complemented `HasAllSubsetProdBound` for the `k` negated diagonal bits `!(A ⊕ X)_{x+q, y+q}`
under `unifProbDist (BIndMatrix n)`. -/
theorem unifMatrix_diag_not_hasAllSubsetProdBound {n k : Nat} (hk : k ≤ n)
    (A : BIndMatrix n) (x y : Fin (n - k)) :
    HasAllSubsetProdBound (unifProbDist (BIndMatrix n))
      (fun (q : Fin k) (X : BIndMatrix n) =>
        !(xor (A ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
                 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
              (X ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
                 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)))
      (1 - (1 : ℝ) / 2) := by
  have hneg :
      (fun (q : Fin k) (X : BIndMatrix n) =>
        !(xor (A ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
                 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
              (X ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
                 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩))) =
      (fun (q : Fin k) (X : BIndMatrix n) =>
        xor (!A ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
                ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
            (X ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
               ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)) := by
    funext q X
    cases A ⟨x.1 + q.1, _⟩ ⟨y.1 + q.1, _⟩ <;> cases X ⟨x.1 + q.1, _⟩ ⟨y.1 + q.1, _⟩ <;> rfl
  rw [hneg, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  exact unifMatrix_diag_hasAllSubsetProdBound hk (fun i j => !A i j) x y

end ProductProbDistHelpers

/-! ## Section 5: Concrete `decide` Witness for Dark–Konrad Figure 2 (`n = 9, k = 4`) -/

section ConcreteWitness

/-- Sample `25`-bit vector used in the concrete `n = 9, k = 4` Figure 2 packing witness. -/
def fig2SampleVec : Fin 25 → Bool :=
  fun i => decide (i.1 % 3 = 0)

/-- Concrete `decide` witness verifying Dark–Konrad Figure 2 (`n = 9, k = 4`, `(n - k)^2 = 25`):
for query `l = 7` (`x = 1, y = 2` in 0-indexed `Fin 5`), `packMatrix 9 4` places `fig2SampleVec 7` at
`(1, 2)`, masks `(1, 2)` out of `S(1, 2)`, and `bobReconstructSub` recovers every entry of
`trueBIndQuery 9 4` purely from the strict suffix `V_{> 7}`. -/
theorem witness_dk20_fig2_n9_k4 :
    unpackRow 9 4 (by decide) ⟨7, by decide⟩ = ⟨1, by decide⟩ ∧
    unpackCol 9 4 (by decide) ⟨7, by decide⟩ = ⟨2, by decide⟩ ∧
    packMatrix 9 4 fig2SampleVec ⟨1, by decide⟩ ⟨2, by decide⟩ = fig2SampleVec ⟨7, by decide⟩ ∧
    inS 9 4 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ = false ∧
    inS 9 4 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩ = true ∧
    (bobReconstructSub 9 4 (by decide) (trueSuffix fig2SampleVec ⟨7, by decide⟩)).x =
      (trueBIndQuery 9 4 (packMatrix 9 4 fig2SampleVec) ⟨1, by decide⟩ ⟨2, by decide⟩).x ∧
    (bobReconstructSub 9 4 (by decide) (trueSuffix fig2SampleVec ⟨7, by decide⟩)).y =
      (trueBIndQuery 9 4 (packMatrix 9 4 fig2SampleVec) ⟨1, by decide⟩ ⟨2, by decide⟩).y ∧
    (∀ i j : Fin 9,
      (bobReconstructSub 9 4 (by decide) (trueSuffix fig2SampleVec ⟨7, by decide⟩)).sub i j =
        (trueBIndQuery 9 4 (packMatrix 9 4 fig2SampleVec) ⟨1, by decide⟩ ⟨2, by decide⟩).sub i j) := by
  decide

end ConcreteWitness

end PNP.DarkKonrad20AugBiIndexCommCore
