/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CommunicationComplexityClassesCore
import PNP.RS10ForsterSignRankCore

/-!
# Best-Partition Communication Complexity & Formal Measures (`TR18-177` §2, App. A)

This module formalizes the best-partition (optimal balanced partition) communication complexity
framework from Alexander Knop, *The Diptych of Communication Complexity Classes in the
Best-partition Model and the Fixed-partition Model* (`https://eccc.weizmann.ac.il/report/2018/177/`,
`§2` and Appendix A):

1. **Variable Partitions, Balanced Partitions, & Two-Party Transport (`Section 1`):**
   - Defines variable bipartitions `VarPartition n` (`false` = Alice, `true` = Bob), balancedness
     `IsBalanced` (`| |Π₀| - |Π₁| | ≤ 1`), induced two-party functions `evalUnderPartition f Π`,
     and canonical fixed-partition conversion `uncurryTwoParty` / `stdPartition`.
2. **Additional Communication Measures & Max-Bounded Variants (`Section 2`):**
   - Formalizes `HasUSCost` (`US`, unique satisfying rectangle, Def. A.7), `HasParityPCost` (`⊕P`,
     odd rectangle count, Def. A.8), `HasDPCost` / `HasCoDPCost` (`DP` / `coDP`, rectangle cover
     differences, Def. A.11), `HasSBPCost` / `HasSBPMaxCost` (`SBP`, small bounded-error
     probability, Def. A.21), `HasMAMaxCost`, `HasAMMaxCost`, `HasSigma2MaxCost`, `HasPi2MaxCost`,
     and `HasUPPCost` (`UPP`, private-coin unbounded-error `PrivRandProtocol`, Def. A.27).
3. **Pullback Monotonicity & Tail-Revelation Combinators (`Section 3`):**
   - Proves a unified `pullback` transport API for `DetCommProtocol`, `BoolRect`, `PubRandProtocol`,
     and `PrivRandProtocol`, plus reusable `exchangeTailProtocol`, `intersectTailRect`, and
     product-randomness marginalization combinators for revealing `ℓ` tail bits at additive cost `ℓ`.
4. **`LowerBoundCommMeasure`, `FormalCommMeasure`, `Remark 2.1`, `Lemma 2.2`, & Measure Instances
   (`Section 4`):**
   - Defines `LowerBoundCommMeasure` (`subst_flip_le`, `dummy_eq`, `perm_eq`) and
     `FormalCommMeasure` (extending `LowerBoundCommMeasure` with `reveal_le`), proves `Remark 2.1`
     (`remark_2_1_subseq_restrict`) and `Lemma 2.2` (`lemma_2_2_fixed_to_best`).
   - Instantiates `FormalCommMeasure` unconditionally for all 18 fixed-threshold / Type-I /
     private-coin measures (`D`, `U¹`, `U⁰`, `N¹`, `N⁰`, `US`, `⊕P`, `DP`, `coDP`, `ZPP`, `RP`,
     `coRP`, `BPP`, `MA`, `AM`, `Σ₂`, `Π₂`, `UPP`) and `LowerBoundCommMeasure` for `SBP` (noting
     that standard relative-ratio `SBP` lacks `+ ℓ` threshold-unanchored `reveal_le`), and lifts
     the Babai–Frankl–Simon / Göös–Pitassi–Watson inclusion chain to `_op` classes (`Section 5`).
-/

set_option autoImplicit false

namespace PNP.Knop18BestPartitionCore

open scoped BigOperators
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost)
open PNP.CommunicationComplexityClassesCore
open PNP.SherstovDiscrepancyAndCommLB (PrivRandProtocol PrivComputesPP)

/-! ## Section 1: Variable Partitions, Balancedness, & Two-Party Evaluation -/

section Partitions

/-- A bipartition `Π = (Π₀, Π₁)` of `n` Boolean variable indices `Fin n`, where `side i = false`
assigns coordinate `i` to Alice (`Π₀`) and `side i = true` assigns `i` to Bob (`Π₁`). -/
structure VarPartition (n : Nat) where
  -- Side assignment of each coordinate `i : Fin n` (`false` = Alice, `true` = Bob).
  side : Fin n → Bool
  deriving DecidableEq

/-- Number of variables assigned to player `b` (`false` = Alice, `true` = Bob) under `Π`. -/
def VarPartition.sideCount {n : Nat} (part : VarPartition n) (b : Bool) : Nat :=
  (Finset.univ.filter fun i : Fin n => part.side i = b).card

/-- The counts `Π.sideCount false` and `Π.sideCount true` sum to `n`. -/
theorem VarPartition.sideCount_add {n : Nat} (part : VarPartition n) :
    part.sideCount false + part.sideCount true = n := by
  dsimp only [VarPartition.sideCount]
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin n => part.side i = false)
      (Finset.univ.filter fun i : Fin n => part.side i = true) := by
    rw [Finset.disjoint_filter]
    intro i _ h0 h1
    rw [h0] at h1
    cases h1
  have hunion :
      (Finset.univ.filter fun i : Fin n => part.side i = false) ∪
      (Finset.univ.filter fun i : Fin n => part.side i = true) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases part.side i <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Balancedness predicate `| |Π₀| - |Π₁| | ≤ 1` for a variable partition `Π`. -/
def VarPartition.IsBalanced {n : Nat} (part : VarPartition n) : Prop :=
  part.sideCount false ≤ part.sideCount true + 1 ∧ part.sideCount true ≤ part.sideCount false + 1

/-- In any balanced partition of `n` variables, each part has size at most `(n + 1) / 2`. -/
theorem VarPartition.IsBalanced.sideCount_le {n : Nat} {part : VarPartition n}
    (hbal : part.IsBalanced) (b : Bool) :
    part.sideCount b ≤ (n + 1) / 2 := by
  have hsum := part.sideCount_add
  rcases hbal with ⟨h0, h1⟩
  cases b <;> omega

/-- In any balanced partition of `n` variables, each part has size at least `n / 2`. -/
theorem VarPartition.IsBalanced.le_sideCount {n : Nat} {part : VarPartition n}
    (hbal : part.IsBalanced) (b : Bool) :
    n / 2 ≤ part.sideCount b := by
  have hsum := part.sideCount_add
  rcases hbal with ⟨h0, h1⟩
  cases b <;> omega

/-- Canonical balanced partition `stdBalancedPartition n` assigning the first `(n + 1) / 2`
variables to Alice and the remainder to Bob. -/
def stdBalancedPartition (n : Nat) : VarPartition n where
  side i := decide ((n + 1) / 2 ≤ i.val)

/-- `stdBalancedPartition n` is always balanced. -/
theorem stdBalancedPartition_isBalanced (n : Nat) : (stdBalancedPartition n).IsBalanced := by
  have h0 : (stdBalancedPartition n).sideCount false = (n + 1) / 2 := by
    dsimp only [VarPartition.sideCount, stdBalancedPartition]
    let e : {i : Fin n // decide ((n + 1) / 2 ≤ i.val) = false} ≃ Fin ((n + 1) / 2) := {
      toFun := fun ⟨i, hi⟩ => ⟨i.val, by simp at hi; omega⟩
      invFun := fun j => ⟨⟨j.val, by omega⟩, by simp only [decide_eq_false_iff_not, not_le]; omega⟩
      left_inv := fun ⟨i, _⟩ => rfl
      right_inv := fun ⟨j, _⟩ => rfl
    }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
  have hsum := (stdBalancedPartition n).sideCount_add
  exact ⟨by omega, by omega⟩

/-- Alice's input type `{i : Fin n // Π.side i = false} → Bool` under partition `Π`. -/
abbrev VarPartition.AliceInput {n : Nat} (part : VarPartition n) : Type :=
  {i : Fin n // part.side i = false} → Bool

/-- Bob's input type `{i : Fin n // Π.side i = true} → Bool` under partition `Π`. -/
abbrev VarPartition.BobInput {n : Nat} (part : VarPartition n) : Type :=
  {i : Fin n // part.side i = true} → Bool

/-- Reassemble a full `n`-bit string `Fin n → Bool` from Alice's and Bob's parts under `Π`. -/
def VarPartition.combine {n : Nat} (part : VarPartition n) (x : part.AliceInput) (y : part.BobInput) :
    Fin n → Bool :=
  fun i => if h : part.side i = false then x ⟨i, h⟩ else y ⟨i, Bool.eq_true_of_not_eq_false h⟩

/-- Project a full `n`-bit string `z : Fin n → Bool` to Alice's coordinates under `Π`. -/
def VarPartition.projAlice {n : Nat} (part : VarPartition n) (z : Fin n → Bool) : part.AliceInput :=
  fun i => z i.1

/-- Project a full `n`-bit string `z : Fin n → Bool` to Bob's coordinates under `Π`. -/
def VarPartition.projBob {n : Nat} (part : VarPartition n) (z : Fin n → Bool) : part.BobInput :=
  fun i => z i.1

/-- Reassembling Alice's and Bob's projections recovers `z` identically. -/
@[simp] theorem VarPartition.combine_proj {n : Nat} (part : VarPartition n) (z : Fin n → Bool) :
    part.combine (part.projAlice z) (part.projBob z) = z := by
  funext i
  dsimp only [VarPartition.combine, VarPartition.projAlice, VarPartition.projBob]
  split_ifs <;> rfl

/-- Projecting `Π.combine x y` to Alice's side recovers `x` identically. -/
@[simp] theorem VarPartition.projAlice_combine {n : Nat} (part : VarPartition n)
    (x : part.AliceInput) (y : part.BobInput) :
    part.projAlice (part.combine x y) = x := by
  funext ⟨i, hi⟩
  simp [VarPartition.projAlice, VarPartition.combine, hi]

/-- Projecting `Π.combine x y` to Bob's side recovers `y` identically. -/
@[simp] theorem VarPartition.projBob_combine {n : Nat} (part : VarPartition n)
    (x : part.AliceInput) (y : part.BobInput) :
    part.projBob (part.combine x y) = y := by
  funext ⟨i, hi⟩
  have hne : part.side i ≠ false := by rw [hi]; decide
  simp [VarPartition.projBob, VarPartition.combine, hne]

/-- Two-party function induced by `f : (Fin n → Bool) → Bool` under partition `Π`. -/
def evalUnderPartition {n : Nat} (f : (Fin n → Bool) → Bool) (part : VarPartition n) :
    part.AliceInput → part.BobInput → Bool :=
  fun x y => f (part.combine x y)

/-- Canonical fixed partition `stdPartition n m` assigning `[0, n)` to Alice and `[n, n + m)` to
Bob. -/
def stdPartition (n m : Nat) : VarPartition (n + m) where
  side i := decide (n ≤ i.val)

/-- `stdPartition n n` is always balanced. -/
theorem stdPartition_isBalanced (n : Nat) : (stdPartition n n).IsBalanced := by
  have h0 : (stdPartition n n).sideCount false = n := by
    dsimp only [VarPartition.sideCount, stdPartition]
    let e : {i : Fin (n + n) // decide (n ≤ i.val) = false} ≃ Fin n := {
      toFun := fun ⟨i, hi⟩ => ⟨i.val, by simp at hi; omega⟩
      invFun := fun j => ⟨⟨j.val, by omega⟩, by simp only [decide_eq_false_iff_not, not_le]; omega⟩
      left_inv := fun ⟨i, _⟩ => rfl
      right_inv := fun ⟨j, _⟩ => rfl
    }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
  have hsum := (stdPartition n n).sideCount_add
  exact ⟨by omega, by omega⟩

/-- Convert a two-party Boolean function `f : (Fin n → Bool) → (Fin m → Bool) → Bool` into a
single-argument Boolean function on `Fin (n + m) → Bool`. -/
def uncurryTwoParty {n m : Nat} (f : (Fin n → Bool) → (Fin m → Bool) → Bool) :
    (Fin (n + m) → Bool) → Bool :=
  fun z => f (fun i => z ⟨i.val, by omega⟩) (fun j => z ⟨n + j.val, by omega⟩)

/-- Canonical equivalence `(stdPartition n m).AliceInput ≃ (Fin n → Bool)`. -/
def stdPartitionAliceEquiv (n m : Nat) : (stdPartition n m).AliceInput ≃ (Fin n → Bool) where
  toFun x i := x ⟨⟨i.val, by omega⟩, by simp [stdPartition]⟩
  invFun x i := x ⟨i.1.val, by have hi := i.2; simp [stdPartition] at hi; exact hi⟩
  left_inv x := by funext ⟨i, hi⟩; rfl
  right_inv x := by funext i; rfl

/-- Canonical equivalence `(stdPartition n m).BobInput ≃ (Fin m → Bool)`. -/
def stdPartitionBobEquiv (n m : Nat) : (stdPartition n m).BobInput ≃ (Fin m → Bool) where
  toFun y j := y ⟨⟨n + j.val, by omega⟩, by simp [stdPartition]⟩
  invFun y j := y ⟨j.1.val - n, by
    have hj := j.2
    simp only [stdPartition, decide_eq_true_eq] at hj
    omega⟩
  left_inv y := by
    funext ⟨j, hj⟩
    dsimp only
    have hj' : n ≤ j.val := by simpa [stdPartition] using hj
    congr 1; apply Subtype.ext; exact Fin.ext (by dsimp; omega)
  right_inv y := by
    funext j
    dsimp only
    congr 1; exact Fin.ext (by dsimp; omega)

/-- `evalUnderPartition (uncurryTwoParty f) (stdPartition n m)` agrees with `f` through the
canonical equivalences `stdPartitionAliceEquiv` and `stdPartitionBobEquiv`. -/
theorem evalUnderPartition_uncurryTwoParty {n m : Nat}
    (f : (Fin n → Bool) → (Fin m → Bool) → Bool)
    (x : (stdPartition n m).AliceInput) (y : (stdPartition n m).BobInput) :
    evalUnderPartition (uncurryTwoParty f) (stdPartition n m) x y =
      f (stdPartitionAliceEquiv n m x) (stdPartitionBobEquiv n m y) := by
  dsimp only [evalUnderPartition, uncurryTwoParty, VarPartition.combine]
  congr 1
  · funext i
    split_ifs with hi
    · rfl
    · simp only [stdPartition, decide_eq_false_iff_not, not_le] at hi; omega
  · funext j
    split_ifs with hn
    · simp only [stdPartition, decide_eq_false_iff_not, not_le] at hn; omega
    · rfl

/-- Reverse transport: `f x y` equals `evalUnderPartition (uncurryTwoParty f) (stdPartition n m)`
evaluated on the inverse-equivalent inputs. -/
theorem twoParty_eq_evalUnderPartition_uncurry {n m : Nat}
    (f : (Fin n → Bool) → (Fin m → Bool) → Bool)
    (x : Fin n → Bool) (y : Fin m → Bool) :
    f x y = evalUnderPartition (uncurryTwoParty f) (stdPartition n m)
      ((stdPartitionAliceEquiv n m).symm x) ((stdPartitionBobEquiv n m).symm y) := by
  rw [evalUnderPartition_uncurryTwoParty]
  simp

end Partitions

/-! ## Section 2: Additional Communication Complexity Measures (`US`, `⊕P`, `DP`, `SBP`, `UPP`) -/

section Measures

/-- Unique-acceptance (`US`, Knop Def. A.7) communication cost bound `US(f) ≤ k`: there exist
`2 ^ k` rectangles `{R_w}` such that `f x y = true` iff `(x, y)` belongs to **exactly one**
`R_w`. -/
def HasUSCost {X Y : Type} (f : X → Y → Bool) (k : Nat) : Prop :=
  ∃ rects : Fin (2 ^ k) → BoolRect X Y,
    ∀ x y, f x y = true ↔
      (Finset.univ.filter fun w : Fin (2 ^ k) => (rects w).mem x y = true).card = 1

/-- Parity (`⊕P`, Knop Def. A.8) communication cost bound `⊕P(f) ≤ k`: there exist `2 ^ k`
rectangles `{R_w}` such that `f x y = true` iff an **odd** number of `R_w` contain `(x, y)`. -/
def HasParityPCost {X Y : Type} (f : X → Y → Bool) (k : Nat) : Prop :=
  ∃ rects : Fin (2 ^ k) → BoolRect X Y,
    ∀ x y, f x y = true ↔
      (Finset.univ.filter fun w : Fin (2 ^ k) => (rects w).mem x y = true).card % 2 = 1

/-- Difference-of-NP (`DP`, Knop Def. A.11) communication cost bound `DP(f) ≤ k`: there exist
two families of `2 ^ k` rectangles `R_w, T_w` such that `f x y = true` iff `(x, y)` lies in
`⋃_w R_w` and not in `⋃_w T_w`. -/
def HasDPCost {X Y : Type} (f : X → Y → Bool) (k : Nat) : Prop :=
  ∃ (R T : Fin (2 ^ k) → BoolRect X Y),
    ∀ x y, f x y = true ↔
      (∃ w : Fin (2 ^ k), (R w).mem x y = true) ∧
      ¬ (∃ w : Fin (2 ^ k), (T w).mem x y = true)

/-- Co-difference-of-NP (`coDP`) communication cost bound `coDP(f) ≤ k`: `DP(¬f) ≤ k`. -/
def HasCoDPCost {X Y : Type} (f : X → Y → Bool) (k : Nat) : Prop :=
  HasDPCost (negFn f) k

/-- Small bounded-error probability (`SBP`, Knop Def. A.21) communication cost bound `SBP(f) ≤ (k, d)`:
there exist `2 ^ k` deterministic protocols `P_w` of cost `≤ d` such that for every `1`-input `x₁, y₁`
and every `0`-input `x₀, y₀`, `count(P_w x₁ y₁ = true) > 2 * count(P_w x₀ y₀ = true)`. -/
def HasSBPCost {X Y : Type} (f : X → Y → Bool) (k d : Nat) : Prop :=
  ∃ prot : Fin (2 ^ k) → DetCommProtocol X Y Bool,
    (∀ w : Fin (2 ^ k), (prot w).ccCost ≤ d) ∧
    ∀ x₁ y₁ x₀ y₀, f x₁ y₁ = true → f x₀ y₀ = false →
      2 * countFin (fun w => (prot w).eval x₀ y₀) <
        countFin (fun w => (prot w).eval x₁ y₁)

/-- Single-parameter max-bounded `SBP` cost `max(k, d) ≤ K`. -/
def HasSBPMaxCost {X Y : Type} (f : X → Y → Bool) (K : Nat) : Prop :=
  HasSBPCost f K K

/-- Single-parameter max-bounded `MA` cost `max(m, c) ≤ K` (`HasMACost f K K`). -/
def HasMAMaxCost {X Y : Type} (f : X → Y → Bool) (K : Nat) : Prop :=
  HasMACost f K K

/-- Single-parameter max-bounded `AM` cost `max(m, c) ≤ K` (`HasAMCost f K K`). -/
def HasAMMaxCost {X Y : Type} (f : X → Y → Bool) (K : Nat) : Prop :=
  HasAMCost f K K

/-- Single-parameter max-bounded `Σ₂` cost `max(a, b, c) ≤ K` (`HasSigma2Cost f K K K`). -/
def HasSigma2MaxCost {X Y : Type} (f : X → Y → Bool) (K : Nat) : Prop :=
  HasSigma2Cost f K K K

/-- Single-parameter max-bounded `Π₂` cost `max(a, b, c) ≤ K` (`HasPi2Cost f K K K`). -/
def HasPi2MaxCost {X Y : Type} (f : X → Y → Bool) (K : Nat) : Prop :=
  HasPi2Cost f K K K

/-- Private-coin unbounded-error (`UPP`, Knop Def. A.27) communication cost bound `UPP(f) ≤ c`:
there exists a finite private-coin protocol `PrivRandProtocol` of cost `≤ c` strictly computing `f`
with probability `> 1 / 2` on every input pair. -/
def HasUPPCost {X Y : Type} (f : X → Y → Bool) (c : Nat) : Prop :=
  ∃ P : PrivRandProtocol X Y Bool, PrivComputesPP P f ∧ P.cost ≤ c

/-- Helper: map an index `w : Fin (2 ^ M)` onto `Fin (2 ^ m)` when `m ≤ M` via modular projection. -/
private def projTwoPow {m M : Nat} (_hm : m ≤ M) (w : Fin (2 ^ M)) : Fin (2 ^ m) :=
  ⟨w.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩

private theorem projTwoPow_cast {m M : Nat} (hm : m ≤ M) (w : Fin (2 ^ m)) :
    projTwoPow hm ⟨w.val, Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) hm)⟩ = w := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt w.isLt

/-- Every fiber of `projTwoPow hm : Fin (2 ^ M) → Fin (2 ^ m)` has exact cardinality `2 ^ (M - m)`. -/
private theorem countFin_projTwoPow {m M : Nat} (hm : m ≤ M) (p : Fin (2 ^ m) → Bool) :
    countFin (fun w : Fin (2 ^ M) => p (projTwoPow hm w)) =
      2 ^ (M - m) * countFin p := by
  classical
  have hmul : 2 ^ M = 2 ^ m * 2 ^ (M - m) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hm]
  let e : Fin (2 ^ M) ≃ Fin (2 ^ m) × Fin (2 ^ (M - m)) := {
    toFun w :=
      (⟨w.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩,
       ⟨w.val / 2 ^ m, by
         rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m), Nat.mul_comm (2 ^ (M - m)) (2 ^ m), ← hmul]
         exact w.isLt⟩)
    invFun q :=
      ⟨q.2.val * 2 ^ m + q.1.val, by
        have h1 := q.1.isLt
        have h2 := q.2.isLt
        have hlt : q.2.val * 2 ^ m + q.1.val < 2 ^ (M - m) * 2 ^ m := by
          have : q.2.val + 1 ≤ 2 ^ (M - m) := h2
          calc q.2.val * 2 ^ m + q.1.val
              < q.2.val * 2 ^ m + 2 ^ m := Nat.add_lt_add_left h1 _
            _ = (q.2.val + 1) * 2 ^ m := by ring
            _ ≤ 2 ^ (M - m) * 2 ^ m := Nat.mul_le_mul_right _ this
        rwa [hmul, Nat.mul_comm (2 ^ m)]⟩
    left_inv w := by
      apply Fin.ext; dsimp
      rw [Nat.mul_comm, Nat.div_add_mod]
    right_inv q := by
      ext
      · dsimp; rw [Nat.mul_comm q.2.val (2 ^ m), Nat.mul_add_mod, Nat.mod_eq_of_lt q.1.isLt]
      · dsimp
        rw [Nat.mul_comm q.2.val (2 ^ m), Nat.mul_add_div (Nat.two_pow_pos m),
          Nat.div_eq_of_lt q.1.isLt, Nat.add_zero]
  }
  dsimp only [countFin]
  rw [Finset.card_filter, Finset.card_filter]
  have hsum : (∑ w : Fin (2 ^ M), if p (projTwoPow hm w) = true then 1 else 0) =
      ∑ q : Fin (2 ^ m) × Fin (2 ^ (M - m)), if p q.1 = true then 1 else 0 := by
    refine Fintype.sum_equiv e _ _ fun _ => rfl
  rw [hsum, Fintype.sum_prod_type_right]
  dsimp only
  have hsc : (∑ _y : Fin (2 ^ (M - m)), ∑ x : Fin (2 ^ m), if p x = true then 1 else 0) =
      (Finset.univ : Finset (Fin (2 ^ (M - m)))).card •
        ∑ x : Fin (2 ^ m), if p x = true then 1 else 0 := Finset.sum_const _
  rw [hsc, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Monotonicity of `HasMACost` in both witness and communication budgets. -/
theorem hasMACost_mono {X Y : Type} {f : X → Y → Bool} {m₁ m₂ c₁ c₂ : Nat}
    (hm : m₁ ≤ m₂) (hc : c₁ ≤ c₂) (h : HasMACost f m₁ c₁) : HasMACost f m₂ c₂ := by
  obtain ⟨R, hR, prot, hcost, h1, h0⟩ := h
  refine ⟨R, hR, fun w r => prot (projTwoPow hm w) r, fun w r => (hcost _ r).trans hc, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨w, hw⟩ := h1 x y hxy
    refine ⟨⟨w.val, Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) hm)⟩, ?_⟩
    simpa [projTwoPow_cast hm w] using hw
  · intro x y hxy w
    exact h0 x y hxy (projTwoPow hm w)

/-- Monotonicity of `HasAMCost` in both witness and communication budgets. -/
theorem hasAMCost_mono {X Y : Type} {f : X → Y → Bool} {m₁ m₂ c₁ c₂ : Nat}
    (hm : m₁ ≤ m₂) (hc : c₁ ≤ c₂) (h : HasAMCost f m₁ c₁) : HasAMCost f m₂ c₂ := by
  obtain ⟨R, hR, prot, hcost, h1, h0⟩ := h
  have hex_iff : ∀ r x y,
      (∃ w : Fin (2 ^ m₂), (prot r (projTwoPow hm w)).eval x y = true) ↔
      (∃ w : Fin (2 ^ m₁), (prot r w).eval x y = true) := by
    intro r x y
    constructor
    · rintro ⟨w, hw⟩; exact ⟨projTwoPow hm w, hw⟩
    · rintro ⟨w, hw⟩
      refine ⟨⟨w.val, Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) hm)⟩, ?_⟩
      simpa [projTwoPow_cast hm w] using hw
  refine ⟨R, hR, fun r w => prot r (projTwoPow hm w), fun r w => (hcost r _).trans hc, ?_, ?_⟩
  · intro x y hxy
    have h1' := h1 x y hxy
    have hcnt : countFin (fun r => decide (∃ w : Fin (2 ^ m₂),
        (prot r (projTwoPow hm w)).eval x y = true)) =
        countFin (fun r => decide (∃ w : Fin (2 ^ m₁), (prot r w).eval x y = true)) := by
      dsimp only [countFin]
      congr 1; ext r; simp [hex_iff r x y]
    linarith
  · intro x y hxy
    have h0' := h0 x y hxy
    have hcnt : countFin (fun r => decide (∃ w : Fin (2 ^ m₂),
        (prot r (projTwoPow hm w)).eval x y = true)) =
        countFin (fun r => decide (∃ w : Fin (2 ^ m₁), (prot r w).eval x y = true)) := by
      dsimp only [countFin]
      congr 1; ext r; simp [hex_iff r x y]
    linarith

/-- Monotonicity of `HasSigma2Cost` in all three budgets. -/
theorem hasSigma2Cost_mono {X Y : Type} {f : X → Y → Bool} {a₁ a₂ b₁ b₂ c₁ c₂ : Nat}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂)
    (h : HasSigma2Cost f a₁ b₁ c₁) : HasSigma2Cost f a₂ b₂ c₂ := by
  obtain ⟨prot, hcost, hev⟩ := h
  refine ⟨fun u v => prot (projTwoPow ha u) (projTwoPow hb v),
    fun u v => (hcost _ _).trans hc, fun x y => ?_⟩
  rw [hev x y]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by decide) ha)⟩, fun v => ?_⟩
    simpa [projTwoPow_cast ha u] using hu (projTwoPow hb v)
  · rintro ⟨u, hu⟩
    refine ⟨projTwoPow ha u, fun v => ?_⟩
    simpa [projTwoPow_cast hb v] using
      hu ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hb)⟩

/-- Monotonicity of `HasPi2Cost` in all three budgets. -/
theorem hasPi2Cost_mono {X Y : Type} {f : X → Y → Bool} {a₁ a₂ b₁ b₂ c₁ c₂ : Nat}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂)
    (h : HasPi2Cost f a₁ b₁ c₁) : HasPi2Cost f a₂ b₂ c₂ := by
  obtain ⟨prot, hcost, hev⟩ := h
  refine ⟨fun u v => prot (projTwoPow ha u) (projTwoPow hb v),
    fun u v => (hcost _ _).trans hc, fun x y => ?_⟩
  rw [hev x y]
  constructor
  · intro hall u
    obtain ⟨v, hv⟩ := hall (projTwoPow ha u)
    refine ⟨⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hb)⟩, ?_⟩
    simpa [projTwoPow_cast hb v] using hv
  · intro hall u
    obtain ⟨v, hv⟩ := hall ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by decide) ha)⟩
    have hv' : (prot u (projTwoPow hb v)).eval x y = true := by
      simpa [projTwoPow_cast ha u] using hv
    exact ⟨projTwoPow hb v, hv'⟩

/-- Monotonicity of `HasSBPCost` in both random-bit and communication budgets. -/
theorem hasSBPCost_mono {X Y : Type} {f : X → Y → Bool} {k₁ k₂ d₁ d₂ : Nat}
    (hk : k₁ ≤ k₂) (hd : d₁ ≤ d₂) (h : HasSBPCost f k₁ d₁) : HasSBPCost f k₂ d₂ := by
  obtain ⟨prot, hcost, hgap⟩ := h
  refine ⟨fun w => prot (projTwoPow hk w), fun w => (hcost _).trans hd, ?_⟩
  intro x₁ y₁ x₀ y₀ h1 h0
  let p₀ := fun r => (prot r).eval x₀ y₀
  let p₁ := fun r => (prot r).eval x₁ y₁
  change 2 * countFin (fun w => p₀ (projTwoPow hk w)) <
    countFin (fun w => p₁ (projTwoPow hk w))
  rw [countFin_projTwoPow hk p₀, countFin_projTwoPow hk p₁]
  have hpos : 0 < 2 ^ (k₂ - k₁) := Nat.two_pow_pos (k₂ - k₁)
  have hraw := hgap x₁ y₁ x₀ y₀ h1 h0
  nlinarith

/-- Any standard `SBP` protocol `(k, d)` satisfies `HasSBPMaxCost f (k + d)`. -/
theorem hasSBPCost_to_maxCost {X Y : Type} {f : X → Y → Bool} {k d : Nat}
    (h : HasSBPCost f k d) : HasSBPMaxCost f (k + d) :=
  hasSBPCost_mono (Nat.le_add_right k d) (Nat.le_add_left d k) h

/-- Any `HasSBPMaxCost f K` satisfies `HasSBPCost f K K`. -/
theorem hasSBPMaxCost_to_cost {X Y : Type} {f : X → Y → Bool} {K : Nat}
    (h : HasSBPMaxCost f K) : HasSBPCost f K K := h

/-- Monotonicity of `HasUSCost` in the budget `k`. -/
theorem hasUSCost_mono {X Y : Type} {f : X → Y → Bool} {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) (h : HasUSCost f k₁) : HasUSCost f k₂ := by
  obtain ⟨rects, hspec⟩ := h
  let emptyR : BoolRect X Y := { A := fun _ => false, B := fun _ => false }
  refine ⟨fun w => if hw : w.val < 2 ^ k₁ then rects ⟨w.val, hw⟩ else emptyR, fun x y => ?_⟩
  rw [hspec x y]
  suffices hcard :
      (Finset.univ.filter fun w : Fin (2 ^ k₂) =>
        (if hwlt : w.val < 2 ^ k₁ then rects ⟨w.val, hwlt⟩ else emptyR).mem x y = true).card =
      (Finset.univ.filter fun w : Fin (2 ^ k₁) => (rects w).mem x y = true).card by
    rw [hcard]
  refine Finset.card_bij
    (fun w hw => ⟨w.val, by
      have hw' : (if hwlt : w.val < 2 ^ k₁ then rects ⟨w.val, hwlt⟩ else emptyR).mem x y = true :=
        (Finset.mem_filter.mp hw).2
      by_contra hge
      simp only [hge, ↓reduceDIte, emptyR, BoolRect.mem, Bool.false_and] at hw'
      cases hw'⟩) ?_ ?_ ?_
  · intro w hw
    have hwlt : w.val < 2 ^ k₁ := by
      by_contra hge
      have hw' := (Finset.mem_filter.mp hw).2
      simp only [hge, ↓reduceDIte, emptyR, BoolRect.mem, Bool.false_and] at hw'
      cases hw'
    have hw' := (Finset.mem_filter.mp hw).2
    simp only [hwlt, ↓reduceDIte] at hw'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩
  · intro w₁ _ w₂ _ hEq
    exact Fin.ext (by simpa using congrArg Fin.val hEq)
  · intro w hw
    have hlt : w.val < 2 ^ k₂ := Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) hk)
    refine ⟨⟨w.val, hlt⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), ?_⟩
    · simp only [w.isLt, ↓reduceDIte]
      exact (Finset.mem_filter.mp hw).2
    · apply Fin.ext; rfl

/-- Monotonicity of `HasParityPCost` in the budget `k`. -/
theorem hasParityPCost_mono {X Y : Type} {f : X → Y → Bool} {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) (h : HasParityPCost f k₁) : HasParityPCost f k₂ := by
  obtain ⟨rects, hspec⟩ := h
  let emptyR : BoolRect X Y := { A := fun _ => false, B := fun _ => false }
  refine ⟨fun w => if hw : w.val < 2 ^ k₁ then rects ⟨w.val, hw⟩ else emptyR, fun x y => ?_⟩
  rw [hspec x y]
  suffices hcard :
      (Finset.univ.filter fun w : Fin (2 ^ k₂) =>
        (if hwlt : w.val < 2 ^ k₁ then rects ⟨w.val, hwlt⟩ else emptyR).mem x y = true).card =
      (Finset.univ.filter fun w : Fin (2 ^ k₁) => (rects w).mem x y = true).card by
    rw [hcard]
  refine Finset.card_bij
    (fun w hw => ⟨w.val, by
      have hw' : (if hwlt : w.val < 2 ^ k₁ then rects ⟨w.val, hwlt⟩ else emptyR).mem x y = true :=
        (Finset.mem_filter.mp hw).2
      by_contra hge
      simp only [hge, ↓reduceDIte, emptyR, BoolRect.mem, Bool.false_and] at hw'
      cases hw'⟩) ?_ ?_ ?_
  · intro w hw
    have hwlt : w.val < 2 ^ k₁ := by
      by_contra hge
      have hw' := (Finset.mem_filter.mp hw).2
      simp only [hge, ↓reduceDIte, emptyR, BoolRect.mem, Bool.false_and] at hw'
      cases hw'
    have hw' := (Finset.mem_filter.mp hw).2
    simp only [hwlt, ↓reduceDIte] at hw'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩
  · intro w₁ _ w₂ _ hEq
    exact Fin.ext (by simpa using congrArg Fin.val hEq)
  · intro w hw
    have hlt : w.val < 2 ^ k₂ := Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) hk)
    refine ⟨⟨w.val, hlt⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), ?_⟩
    · simp only [w.isLt, ↓reduceDIte]
      exact (Finset.mem_filter.mp hw).2
    · apply Fin.ext; rfl

/-- Monotonicity of `HasDPCost` in the budget `k`. -/
theorem hasDPCost_mono {X Y : Type} {f : X → Y → Bool} {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) (h : HasDPCost f k₁) : HasDPCost f k₂ := by
  obtain ⟨R, T, hspec⟩ := h
  let emptyR : BoolRect X Y := { A := fun _ => false, B := fun _ => false }
  refine ⟨fun w => if hw : w.val < 2 ^ k₁ then R ⟨w.val, hw⟩ else emptyR,
    fun w => if hw : w.val < 2 ^ k₁ then T ⟨w.val, hw⟩ else emptyR, fun x y => ?_⟩
  rw [hspec x y]
  have hiff : ∀ F : Fin (2 ^ k₁) → BoolRect X Y,
      (∃ w : Fin (2 ^ k₂), (if hw : w.val < 2 ^ k₁ then F ⟨w.val, hw⟩ else emptyR).mem x y = true) ↔
      (∃ w : Fin (2 ^ k₁), (F w).mem x y = true) := by
    intro F
    constructor
    · rintro ⟨w, hw⟩
      by_cases hlt : w.val < 2 ^ k₁
      · simp only [hlt, ↓reduceDIte] at hw; exact ⟨⟨w.val, hlt⟩, hw⟩
      · simp only [hlt, ↓reduceDIte, emptyR, BoolRect.mem, Bool.false_and] at hw; cases hw
    · rintro ⟨w, hw⟩
      refine ⟨⟨w.val, Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) hk)⟩, ?_⟩
      simpa [w.isLt] using hw
  rw [hiff R, hiff T]

/-- Monotonicity of `HasCoDPCost` in the budget `k`. -/
theorem hasCoDPCost_mono {X Y : Type} {f : X → Y → Bool} {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) (h : HasCoDPCost f k₁) : HasCoDPCost f k₂ :=
  hasDPCost_mono hk h

/-- Monotonicity of `HasUPPCost` in the budget `c`. -/
theorem hasUPPCost_mono {X Y : Type} {f : X → Y → Bool} {c₁ c₂ : Nat}
    (hc : c₁ ≤ c₂) (h : HasUPPCost f c₁) : HasUPPCost f c₂ := by
  obtain ⟨P, hP, hcost⟩ := h
  exact ⟨P, hP, hcost.trans hc⟩

/-- Unambiguous `U¹(f) ≤ k` embeds directly into `US(f) ≤ k`. -/
theorem hasU1Cost_to_hasUSCost {X Y : Type} {f : X → Y → Bool} {k : Nat}
    (h : HasU1Cost f k) : HasUSCost f k := by
  obtain ⟨P, hsz⟩ := h
  let emptyR : BoolRect X Y := { A := fun _ => false, B := fun _ => false }
  let rects : Fin (2 ^ k) → BoolRect X Y := fun w =>
    if hw : w.val < P.rects.length then P.rects[w.val]'hw else emptyR
  refine ⟨rects, fun x y => ?_⟩
  constructor
  · intro hf
    obtain ⟨r, hr, hmem⟩ := P.covers x y hf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi2 : i < 2 ^ k := Nat.lt_of_lt_of_le hi hsz
    have hfilt : (Finset.univ.filter fun w : Fin (2 ^ k) => (rects w).mem x y = true) =
        {⟨i, hi2⟩} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hw
        by_cases hlt : w.val < P.rects.length
        · have hw' : (P.rects[w.val]'hlt).mem x y = true := by
            simpa [rects, hlt] using hw
          by_contra hne
          have hne_nat : i ≠ w.val := fun h => hne (Fin.ext h.symm)
          have hf' := P.disjoint i w.val hi hlt hne_nat x y hmem
          rw [hw'] at hf'; cases hf'
        · simp only [rects, hlt, ↓reduceDIte, emptyR, BoolRect.mem, Bool.false_and] at hw
          cases hw
      · rintro rfl
        simp [rects, hi, hmem]
    rw [hfilt, Finset.card_singleton]
  · intro h1
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    have hmw : w ∈ Finset.univ.filter fun u : Fin (2 ^ k) => (rects u).mem x y = true := by
      rw [hw]; exact Finset.mem_singleton_self w
    have hmem : (rects w).mem x y = true := (Finset.mem_filter.mp hmw).2
    by_cases hlt : w.val < P.rects.length
    · have hmem' : (P.rects[w.val]'hlt).mem x y = true := by simpa [rects, hlt] using hmem
      exact P.mono _ (List.getElem_mem hlt) x y hmem'
    · simp only [rects, hlt, ↓reduceDIte, emptyR, BoolRect.mem, Bool.false_and] at hmem
      cases hmem

/-- `U¹(f) ≤ k` embeds directly into `⊕P(f) ≤ k`. -/
theorem hasU1Cost_to_hasParityPCost {X Y : Type} {f : X → Y → Bool} {k : Nat}
    (h : HasU1Cost f k) : HasParityPCost f k := by
  obtain ⟨P, hsz⟩ := h
  let emptyR : BoolRect X Y := { A := fun _ => false, B := fun _ => false }
  let rects : Fin (2 ^ k) → BoolRect X Y := fun w =>
    if hw : w.val < P.rects.length then P.rects[w.val]'hw else emptyR
  refine ⟨rects, fun x y => ?_⟩
  have hle1 : (Finset.univ.filter fun w : Fin (2 ^ k) => (rects w).mem x y = true).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro w₁ hw₁ w₂ hw₂
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    by_cases hlt1 : w₁.val < P.rects.length <;> by_cases hlt2 : w₂.val < P.rects.length
    · have h1' : (P.rects[w₁.val]'hlt1).mem x y = true := by simpa [rects, hlt1] using h1
      have h2' : (P.rects[w₂.val]'hlt2).mem x y = true := by simpa [rects, hlt2] using h2
      by_contra hne
      have hd := P.disjoint w₁.val w₂.val hlt1 hlt2 (fun h => hne (Fin.ext h)) x y h1'
      rw [h2'] at hd; cases hd
    · simp only [rects, hlt2, ↓reduceDIte, emptyR, BoolRect.mem, Bool.false_and] at h2; cases h2
    · simp only [rects, hlt1, ↓reduceDIte, emptyR, BoolRect.mem, Bool.false_and] at h1; cases h1
    · simp only [rects, hlt1, ↓reduceDIte, emptyR, BoolRect.mem, Bool.false_and] at h1; cases h1
  have hiff : f x y = true ↔
      (Finset.univ.filter fun w : Fin (2 ^ k) => (rects w).mem x y = true).card = 1 := by
    constructor
    · intro hf
      obtain ⟨r, hr, hmem⟩ := P.covers x y hf
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      have hi2 : i < 2 ^ k := Nat.lt_of_lt_of_le hi hsz
      have hpos : 0 < (Finset.univ.filter fun w : Fin (2 ^ k) => (rects w).mem x y = true).card :=
        Finset.card_pos.mpr ⟨⟨i, hi2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [rects, hi, hmem]⟩⟩
      omega
    · intro hc
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
      have hmw : w ∈ Finset.univ.filter fun u : Fin (2 ^ k) => (rects u).mem x y = true := by
        rw [hw]; exact Finset.mem_singleton_self w
      have hmem : (rects w).mem x y = true := (Finset.mem_filter.mp hmw).2
      by_cases hlt : w.val < P.rects.length
      · have hmem' : (P.rects[w.val]'hlt).mem x y = true := by simpa [rects, hlt] using hmem
        exact P.mono _ (List.getElem_mem hlt) x y hmem'
      · simp only [rects, hlt, ↓reduceDIte, emptyR, BoolRect.mem, Bool.false_and] at hmem; cases hmem
  rw [hiff]
  omega

/-- `N¹(f) ≤ k` embeds directly into `DP(f) ≤ k` (using empty negative rectangles). -/
theorem hasN1Cost_to_hasDPCost {X Y : Type} {f : X → Y → Bool} {k : Nat}
    (h : HasN1Cost f k) : HasDPCost f k := by
  obtain ⟨C, hsz⟩ := h
  let emptyR : BoolRect X Y := { A := fun _ => false, B := fun _ => false }
  refine ⟨fun w => if hw : w.val < C.rects.length then C.rects[w.val]'hw else emptyR,
    fun _ => emptyR, fun x y => ?_⟩
  have hT : ¬ ∃ _w : Fin (2 ^ k), emptyR.mem x y = true := by
    rintro ⟨_, hw⟩; simp [emptyR, BoolRect.mem] at hw
  simp only [hT, not_false_eq_true, and_true]
  constructor
  · intro hf
    obtain ⟨r, hr, hmem⟩ := C.covers x y hf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact ⟨⟨i, Nat.lt_of_lt_of_le hi hsz⟩, by simp [hi, hmem]⟩
  · rintro ⟨w, hw⟩
    by_cases hlt : w.val < C.rects.length
    · simp only [hlt, ↓reduceDIte] at hw
      exact C.mono _ (List.getElem_mem hlt) x y hw
    · simp only [hlt, ↓reduceDIte, emptyR, BoolRect.mem, Bool.false_and] at hw
      cases hw

/-- `N⁰(f) ≤ k` embeds directly into `DP(¬f) ≤ k = coDP(f) ≤ k`. -/
theorem hasN0Cost_to_hasCoDPCost {X Y : Type} {f : X → Y → Bool} {k : Nat}
    (h : HasN0Cost f k) : HasCoDPCost f k :=
  hasN1Cost_to_hasDPCost ((hasN0Cost_iff_hasN1Cost_neg f k).mp h)

/-- `US(f) ≤ k` embeds into `DP(f) ≤ 2 * k`. -/
theorem hasUSCost_to_hasDPCost {X Y : Type} {f : X → Y → Bool} {k : Nat}
    (h : HasUSCost f k) : HasDPCost f (2 * k) := by
  obtain ⟨rects, hspec⟩ := h
  have hmul : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [Nat.two_mul, Nat.pow_add]
  let pairEquiv : Fin (2 ^ (2 * k)) ≃ Fin (2 ^ k) × Fin (2 ^ k) :=
    (Fin.castOrderIso hmul).toEquiv.trans finProdFinEquiv.symm
  let R : Fin (2 ^ (2 * k)) → BoolRect X Y := fun idx => rects (pairEquiv idx).1
  let emptyR : BoolRect X Y := { A := fun _ => false, B := fun _ => false }
  let T : Fin (2 ^ (2 * k)) → BoolRect X Y := fun idx =>
    let p := pairEquiv idx
    if p.1 = p.2 then emptyR
    else { A := fun x => (rects p.1).A x && (rects p.2).A x,
           B := fun y => (rects p.1).B y && (rects p.2).B y }
  refine ⟨R, T, fun x y => ?_⟩
  rw [hspec x y]
  let S : Finset (Fin (2 ^ k)) := Finset.univ.filter fun w => (rects w).mem x y = true
  have hR_iff : (∃ idx : Fin (2 ^ (2 * k)), (R idx).mem x y = true) ↔ S.Nonempty := by
    constructor
    · rintro ⟨idx, hidx⟩
      exact ⟨(pairEquiv idx).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩⟩
    · rintro ⟨w, hw⟩
      refine ⟨pairEquiv.symm (w, w), ?_⟩
      dsimp only [R]; rw [pairEquiv.apply_symm_apply]
      exact (Finset.mem_filter.mp hw).2
  have hT_iff : (∃ idx : Fin (2 ^ (2 * k)), (T idx).mem x y = true) ↔
      ∃ w₁ ∈ S, ∃ w₂ ∈ S, w₁ ≠ w₂ := by
    constructor
    · rintro ⟨idx, hidx⟩
      dsimp only [T] at hidx
      by_cases heq : (pairEquiv idx).1 = (pairEquiv idx).2
      · simp only [heq, ↓reduceIte, emptyR, BoolRect.mem, Bool.false_and] at hidx; cases hidx
      · simp only [heq, ↓reduceIte, BoolRect.mem] at hidx
        have h1 : (rects (pairEquiv idx).1).mem x y = true := by
          dsimp only [BoolRect.mem]
          cases hA1 : (rects (pairEquiv idx).1).A x <;>
            cases hA2 : (rects (pairEquiv idx).2).A x <;>
            cases hB1 : (rects (pairEquiv idx).1).B y <;>
            cases hB2 : (rects (pairEquiv idx).2).B y <;> simp_all
        have h2 : (rects (pairEquiv idx).2).mem x y = true := by
          dsimp only [BoolRect.mem]
          cases hA1 : (rects (pairEquiv idx).1).A x <;>
            cases hA2 : (rects (pairEquiv idx).2).A x <;>
            cases hB1 : (rects (pairEquiv idx).1).B y <;>
            cases hB2 : (rects (pairEquiv idx).2).B y <;> simp_all
        exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
          _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, heq⟩
    · rintro ⟨w₁, hw₁, w₂, hw₂, hne⟩
      refine ⟨pairEquiv.symm (w₁, w₂), ?_⟩
      dsimp only [T]; rw [pairEquiv.apply_symm_apply]
      simp only [hne, ↓reduceIte, BoolRect.mem]
      have h1 := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hw₁).2
      have h2 := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hw₂).2
      simp [h1.1, h1.2, h2.1, h2.2]
  rw [hR_iff, hT_iff]
  constructor
  · intro h1
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    have hw' : S = {w} := hw
    have hmw : w ∈ S := by rw [hw']; exact Finset.mem_singleton_self w
    refine ⟨⟨w, hmw⟩, ?_⟩
    rintro ⟨w₁, hw₁, w₂, hw₂, hne⟩
    rw [hw', Finset.mem_singleton] at hw₁ hw₂
    exact hne (hw₁.trans hw₂.symm)
  · rintro ⟨⟨w, hw⟩, hno⟩
    rw [Finset.card_eq_one]
    refine ⟨w, ?_⟩
    ext u
    simp only [Finset.mem_singleton]
    constructor
    · intro hu
      by_contra hne
      exact hno ⟨u, hu, w, hw, hne⟩
    · rintro rfl; exact hw

/-- Convert a uniform finite-range `RP`-style protocol family over `Fin R` (`0 < R`) into an `SBP`
protocol over `Fin (2 ^ Nat.clog 2 R)`. -/
theorem hasSBPCost_of_uniform_fin {X Y : Type} {f : X → Y → Bool} {c R : Nat} (_hR : 0 < R)
    (prot : Fin R → DetCommProtocol X Y Bool) (hcost : ∀ r, (prot r).ccCost ≤ c)
    (h0 : ∀ x y, f x y = false → ∀ r, (prot r).eval x y = false)
    (h1 : ∀ x y, f x y = true → 0 < countFin (fun r => (prot r).eval x y)) :
    HasSBPCost f (Nat.clog 2 R) c := by
  let K := Nat.clog 2 R
  have hRle : R ≤ 2 ^ K := Nat.le_pow_clog (by decide : 1 < 2) R
  refine ⟨fun w => if hw : w.val < R then prot ⟨w.val, hw⟩ else .leaf false, ?_, ?_⟩
  · intro w
    by_cases hw : w.val < R
    · simp [hw, hcost]
    · simp only [hw, ↓reduceDIte, DetCommProtocol.ccCost]
      exact Nat.zero_le c
  · intro x₁ y₁ x₀ y₀ hx1 hx0
    have hzero : countFin (fun w : Fin (2 ^ K) =>
        (if hw : w.val < R then prot ⟨w.val, hw⟩ else DetCommProtocol.leaf false).eval x₀ y₀) = 0 := by
      dsimp only [countFin]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _
      split_ifs with hw
      · simp [h0 x₀ y₀ hx0 ⟨w.val, hw⟩]
      · simp [DetCommProtocol.eval]
    rw [hzero, Nat.mul_zero]
    obtain ⟨r₀, hr₀⟩ : ∃ r : Fin R, (prot r).eval x₁ y₁ = true := by
      have hpos := h1 x₁ y₁ hx1
      dsimp only [countFin] at hpos
      obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
      exact ⟨r, (Finset.mem_filter.mp hr).2⟩
    have hr₀_lt : r₀.val < 2 ^ K := Nat.lt_of_lt_of_le r₀.isLt hRle
    dsimp only [countFin]
    refine Finset.card_pos.mpr ⟨⟨r₀.val, hr₀_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [r₀.isLt, hr₀]

end Measures

/-! ## Section 3: Pullback Monotonicity & Tail-Revelation Combinators -/

section PullbacksAndReveal

/-- Pull back a deterministic communication protocol along player-local input maps `ϕX : X₂ → X₁`
and `ϕY : Y₂ → Y₁`, preserving communication cost identically. -/
def detCommPullback {X₁ Y₁ X₂ Y₂ α : Type} (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) :
    DetCommProtocol X₁ Y₁ α → DetCommProtocol X₂ Y₂ α
  | .leaf a => .leaf a
  | .alice f l r => .alice (fun x => f (ϕX x)) (detCommPullback ϕX ϕY l) (detCommPullback ϕX ϕY r)
  | .bob g l r => .bob (fun y => g (ϕY y)) (detCommPullback ϕX ϕY l) (detCommPullback ϕX ϕY r)

/-- Exact evaluation semantics of `detCommPullback`. -/
theorem detCommPullback_eval {X₁ Y₁ X₂ Y₂ α : Type} (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) :
    ∀ (π : DetCommProtocol X₁ Y₁ α) (x : X₂) (y : Y₂),
      (detCommPullback ϕX ϕY π).eval x y = π.eval (ϕX x) (ϕY y)
  | .leaf _, _, _ => rfl
  | .alice f l r, x, y => by
      dsimp only [detCommPullback, DetCommProtocol.eval]
      by_cases hfx : f (ϕX x) = true
      · simp [hfx, detCommPullback_eval ϕX ϕY]
      · have hfx' : f (ϕX x) = false := Bool.eq_false_iff.mpr hfx
        simp [hfx', detCommPullback_eval ϕX ϕY]
  | .bob g l r, x, y => by
      dsimp only [detCommPullback, DetCommProtocol.eval]
      by_cases hgy : g (ϕY y) = true
      · simp [hgy, detCommPullback_eval ϕX ϕY]
      · have hgy' : g (ϕY y) = false := Bool.eq_false_iff.mpr hgy
        simp [hgy', detCommPullback_eval ϕX ϕY]

/-- `detCommPullback` preserves communication cost identically. -/
theorem detCommPullback_ccCost {X₁ Y₁ X₂ Y₂ α : Type} (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) :
    ∀ (π : DetCommProtocol X₁ Y₁ α), (detCommPullback ϕX ϕY π).ccCost = π.ccCost
  | .leaf _ => rfl
  | .alice _ l r => by
      dsimp only [detCommPullback, DetCommProtocol.ccCost]
      rw [detCommPullback_ccCost ϕX ϕY l, detCommPullback_ccCost ϕX ϕY r]
  | .bob _ l r => by
      dsimp only [detCommPullback, DetCommProtocol.ccCost]
      rw [detCommPullback_ccCost ϕX ϕY l, detCommPullback_ccCost ϕX ϕY r]

/-- Pull back a `BoolRect` along player-local input maps `ϕX : X₂ → X₁` and `ϕY : Y₂ → Y₁`. -/
def boolRectPullback {X₁ Y₁ X₂ Y₂ : Type} (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁)
    (R : BoolRect X₁ Y₁) : BoolRect X₂ Y₂ where
  A x := R.A (ϕX x)
  B y := R.B (ϕY y)

/-- Membership in `boolRectPullback` reduces to membership in `R`. -/
@[simp] theorem boolRectPullback_mem {X₁ Y₁ X₂ Y₂ : Type} (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁)
    (R : BoolRect X₁ Y₁) (x : X₂) (y : Y₂) :
    (boolRectPullback ϕX ϕY R).mem x y = R.mem (ϕX x) (ϕY y) := rfl

/-- Helper protocol broadcasting `b` bits of `key sa : Nat` from Alice in `b` communication bits
and invoking `cont (key sa)`. -/
private def aliceSendKey {X Y SeedA SeedB α : Type} (key : SeedA → Nat)
    (cont : Nat → DetCommProtocol (X × SeedA) (Y × SeedB) α) :
    Nat → Nat → DetCommProtocol (X × SeedA) (Y × SeedB) α
  | 0, acc => cont acc
  | b + 1, acc =>
      .alice (fun xsa => decide ((key xsa.2 / 2 ^ b) % 2 = 1))
        (aliceSendKey key cont b acc)
        (aliceSendKey key cont b (acc + 2 ^ b))

private theorem aliceSendKey_eval {X Y SeedA SeedB α : Type} (key : SeedA → Nat)
    (cont : Nat → DetCommProtocol (X × SeedA) (Y × SeedB) α) :
    ∀ (b acc : Nat) (x : X) (sa : SeedA) (y : Y) (sb : SeedB),
      acc + key sa % 2 ^ b = key sa →
      (aliceSendKey key cont b acc).eval (x, sa) (y, sb) =
        (cont (key sa)).eval (x, sa) (y, sb)
  | 0, acc, x, sa, y, sb, hacc => by
      simp only [Nat.pow_zero, Nat.mod_one, Nat.add_zero] at hacc
      subst hacc; rfl
  | b + 1, acc, x, sa, y, sb, hacc => by
      dsimp only [aliceSendKey, DetCommProtocol.eval]
      have hdecomp : key sa % 2 ^ (b + 1) =
          ((key sa / 2 ^ b) % 2) * 2 ^ b + key sa % 2 ^ b := by
        have h1 := Nat.div_add_mod (key sa) (2 ^ b)
        have h2 := Nat.div_add_mod (key sa / 2 ^ b) 2
        have hlt : ((key sa / 2 ^ b) % 2) * 2 ^ b + key sa % 2 ^ b < 2 ^ (b + 1) := by
          have hm1 : (key sa / 2 ^ b) % 2 ≤ 1 := by omega
          have hm2 : key sa % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
          have hm3 : ((key sa / 2 ^ b) % 2) * 2 ^ b ≤ 1 * 2 ^ b := Nat.mul_le_mul_right _ hm1
          rw [Nat.pow_succ]; omega
        have htot : key sa = (key sa / 2 ^ b / 2) * 2 ^ (b + 1) +
            (((key sa / 2 ^ b) % 2) * 2 ^ b + key sa % 2 ^ b) := by
          calc key sa
              = 2 ^ b * (key sa / 2 ^ b) + key sa % 2 ^ b := h1.symm
            _ = 2 ^ b * (2 * (key sa / 2 ^ b / 2) + (key sa / 2 ^ b) % 2) + key sa % 2 ^ b := by
                rw [h2]
            _ = (key sa / 2 ^ b / 2) * 2 ^ (b + 1) +
                  (((key sa / 2 ^ b) % 2) * 2 ^ b + key sa % 2 ^ b) := by
                rw [Nat.pow_succ]; ring
        conv_lhs => rw [htot]
        rw [Nat.mul_comm _ (2 ^ (b + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      by_cases hbit : (key sa / 2 ^ b) % 2 = 1
      · simp only [hbit, decide_true, ↓reduceIte]
        apply aliceSendKey_eval
        rw [hbit, Nat.one_mul] at hdecomp
        omega
      · have hbit0 : (key sa / 2 ^ b) % 2 = 0 := by omega
        simp only [hbit, decide_false, Bool.false_eq_true, ↓reduceIte]
        apply aliceSendKey_eval
        rw [hbit0, Nat.zero_mul, Nat.zero_add] at hdecomp
        omega

private theorem aliceSendKey_ccCost {X Y SeedA SeedB α : Type} (key : SeedA → Nat)
    (cont : Nat → DetCommProtocol (X × SeedA) (Y × SeedB) α) (M : Nat)
    (hcont : ∀ m, (cont m).ccCost ≤ M) :
    ∀ b acc, (aliceSendKey key cont b acc).ccCost ≤ b + M
  | 0, acc => by simpa [aliceSendKey] using hcont acc
  | b + 1, acc => by
      dsimp only [aliceSendKey, DetCommProtocol.ccCost]
      have hl := aliceSendKey_ccCost key cont M hcont b acc
      have hr := aliceSendKey_ccCost key cont M hcont b (acc + 2 ^ b)
      omega

/-- Convert any public-coin `PubRandProtocol` into a private-coin `PrivRandProtocol` (`UPP`) by
having Alice broadcast her random seed index in `Nat.clog 2 π.R` bits. -/
theorem pubRandBPP_to_upp {X Y : Type} {f : X → Y → Bool}
    (π : PubRandProtocol X Y Bool)
    (hacc : ∀ x y, 3 * countFin (fun r => (π.prot r).eval x y != f x y) ≤ π.R) :
    HasUPPCost f (Nat.clog 2 π.R + π.cost) := by
  classical
  let k := Nat.clog 2 π.R
  have hRpos : 0 < π.R := π.hR
  have hRle : π.R ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) π.R
  have : Nonempty (Fin π.R) := ⟨⟨0, hRpos⟩⟩
  let cont : Nat → DetCommProtocol (X × Fin π.R) (Y × PUnit) Bool := fun r =>
    if hr : r < π.R then detCommPullback Prod.fst Prod.fst (π.prot ⟨r, hr⟩) else .leaf false
  let run := aliceSendKey (fun r : Fin π.R => r.val) cont k 0
  refine ⟨{
    SeedA := Fin π.R
    SeedB := PUnit
    run := run
  }, ?_, ?_⟩
  · intro x y
    have hev : ∀ r : Fin π.R, run.eval (x, r) (y, PUnit.unit) = (π.prot r).eval x y := by
      intro r
      have hmod : 0 + r.val % 2 ^ k = r.val := by
        rw [Nat.zero_add, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le r.isLt hRle)]
      have h1 := aliceSendKey_eval (fun r : Fin π.R => r.val) cont k 0 x r y PUnit.unit hmod
      dsimp only [run]
      rw [h1]
      simp [cont, r.isLt, detCommPullback_eval]
    have hsum : (∑ sa : Fin π.R, ∑ _sb : PUnit,
          if run.eval (x, sa) (y, PUnit.unit) = f x y then (1 : ℝ) else 0) =
        ((π.R - countFin (fun r => (π.prot r).eval x y != f x y) : Nat) : ℝ) := by
      have hcard : (π.R - countFin (fun r => (π.prot r).eval x y != f x y)) =
          countFin (fun r => (π.prot r).eval x y == f x y) := by
        have htot := countFin_add_countFin_not (fun r => (π.prot r).eval x y == f x y)
        have hnot : (fun r => !(π.prot r).eval x y == f x y) =
            (fun r => (π.prot r).eval x y != f x y) := by
          funext r; cases (π.prot r).eval x y <;> cases f x y <;> rfl
        rw [hnot] at htot
        omega
      rw [hcard, countFin, Finset.card_filter]
      simp only [Fintype.sum_unique, hev, beq_iff_eq]
      push_cast; rfl
    rw [hsum]
    simp only [Fintype.card_fin, Fintype.card_punit, Nat.mul_one]
    have herr := hacc x y
    have herr_le : countFin (fun r => (π.prot r).eval x y != f x y) ≤ π.R := by omega
    have herr_r : (countFin (fun r => (π.prot r).eval x y != f x y) : ℝ) * 3 ≤ (π.R : ℝ) := by
      exact_mod_cast (by omega : countFin (fun r => (π.prot r).eval x y != f x y) * 3 ≤ π.R)
    rw [Nat.cast_sub herr_le]
    have hR_r : (0 : ℝ) < (π.R : ℝ) := Nat.cast_pos.mpr hRpos
    linarith
  · dsimp only [PrivRandProtocol.cost, run]
    refine aliceSendKey_ccCost _ cont π.cost (fun m => ?_) k 0
    dsimp only [cont]
    split_ifs with hm
    · rw [detCommPullback_ccCost]; exact π.cost_le _
    · exact Nat.zero_le _

/-- Pullback monotonicity for `HasCCCost`. -/
theorem hasCCCost_pullback {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
    (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) (hrel : ∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y))
    {c : Nat} (h : HasCCCost f₁ c) : HasCCCost f₂ c := by
  obtain ⟨π, hcost, hcomp⟩ := h
  exact ⟨detCommPullback ϕX ϕY π, (detCommPullback_ccCost ϕX ϕY π).symm ▸ hcost,
    fun x y => by rw [detCommPullback_eval, hcomp, hrel]⟩

/-- Pullback monotonicity for `HasN1Cost`. -/
theorem hasN1Cost_pullback {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
    (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) (hrel : ∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y))
    {c : Nat} (h : HasN1Cost f₁ c) : HasN1Cost f₂ c := by
  obtain ⟨C, hsz⟩ := h
  refine ⟨{
    rects := C.rects.map (boolRectPullback ϕX ϕY)
    mono := fun r hr x y hmem => by
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
      rw [hrel, C.mono r₀ hr₀ _ _ hmem]
    covers := fun x y hf => by
      rw [hrel] at hf
      obtain ⟨r₀, hr₀, hmem⟩ := C.covers _ _ hf
      exact ⟨boolRectPullback ϕX ϕY r₀, List.mem_map.mpr ⟨r₀, hr₀, rfl⟩, hmem⟩
  }, by simpa [MonoRectCover.size] using hsz⟩

/-- Pullback monotonicity for `HasN0Cost`. -/
theorem hasN0Cost_pullback {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
    (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) (hrel : ∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y))
    {c : Nat} (h : HasN0Cost f₁ c) : HasN0Cost f₂ c :=
  (hasN0Cost_iff_hasN1Cost_neg f₂ c).mpr
    (hasN1Cost_pullback ϕX ϕY (fun x y => by simp [negFn, hrel x y])
      ((hasN0Cost_iff_hasN1Cost_neg f₁ c).mp h))

/-- Pullback monotonicity for `HasU1Cost`. -/
theorem hasU1Cost_pullback {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
    (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) (hrel : ∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y))
    {c : Nat} (h : HasU1Cost f₁ c) : HasU1Cost f₂ c := by
  obtain ⟨P, hsz⟩ := h
  refine ⟨{
    rects := P.rects.map (boolRectPullback ϕX ϕY)
    mono := fun r hr x y hmem => by
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
      rw [hrel, P.mono r₀ hr₀ _ _ hmem]
    covers := fun x y hf => by
      rw [hrel] at hf
      obtain ⟨r₀, hr₀, hmem⟩ := P.covers _ _ hf
      exact ⟨boolRectPullback ϕX ϕY r₀, List.mem_map.mpr ⟨r₀, hr₀, rfl⟩, hmem⟩
    disjoint := fun i j hi hj hne x y him => by
      have hi' : i < P.rects.length := by simpa using hi
      have hj' : j < P.rects.length := by simpa using hj
      have him' : (P.rects[i]'hi').mem (ϕX x) (ϕY y) = true := by simpa using him
      simpa using P.disjoint i j hi' hj' hne (ϕX x) (ϕY y) him'
  }, by simpa [MonoRectCover.size] using hsz⟩

/-- Pullback monotonicity for `HasU0Cost`. -/
theorem hasU0Cost_pullback {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
    (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) (hrel : ∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y))
    {c : Nat} (h : HasU0Cost f₁ c) : HasU0Cost f₂ c :=
  (hasU0Cost_iff_hasU1Cost_neg f₂ c).mpr
    (hasU1Cost_pullback ϕX ϕY (fun x y => by simp [negFn, hrel x y])
      ((hasU0Cost_iff_hasU1Cost_neg f₁ c).mp h))

/-- Pullback monotonicity for `HasUSCost`. -/
theorem hasUSCost_pullback {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
    (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) (hrel : ∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y))
    {k : Nat} (h : HasUSCost f₁ k) : HasUSCost f₂ k := by
  obtain ⟨rects, hspec⟩ := h
  refine ⟨fun w => boolRectPullback ϕX ϕY (rects w), fun x y => ?_⟩
  rw [hrel x y]
  exact hspec (ϕX x) (ϕY y)

/-- Pullback monotonicity for `HasParityPCost`. -/
theorem hasParityPCost_pullback {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
    (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) (hrel : ∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y))
    {k : Nat} (h : HasParityPCost f₁ k) : HasParityPCost f₂ k := by
  obtain ⟨rects, hspec⟩ := h
  refine ⟨fun w => boolRectPullback ϕX ϕY (rects w), fun x y => ?_⟩
  rw [hrel x y]
  exact hspec (ϕX x) (ϕY y)

/-- Pullback monotonicity for `HasDPCost`. -/
theorem hasDPCost_pullback {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
    (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) (hrel : ∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y))
    {k : Nat} (h : HasDPCost f₁ k) : HasDPCost f₂ k := by
  obtain ⟨R, T, hspec⟩ := h
  refine ⟨fun w => boolRectPullback ϕX ϕY (R w), fun w => boolRectPullback ϕX ϕY (T w),
    fun x y => ?_⟩
  rw [hrel x y]
  exact hspec (ϕX x) (ϕY y)

/-- Pullback monotonicity for `HasCoDPCost`. -/
theorem hasCoDPCost_pullback {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
    (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) (hrel : ∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y))
    {k : Nat} (h : HasCoDPCost f₁ k) : HasCoDPCost f₂ k :=
  hasDPCost_pullback ϕX ϕY (fun x y => by simp [negFn, hrel x y]) h

/-- Pullback monotonicity for `HasZPPCost`. -/
theorem hasZPPCost_pullback {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
    (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) (hrel : ∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y))
    {c : Nat} (h : HasZPPCost f₁ c) : HasZPPCost f₂ c := by
  obtain ⟨π, hcost, hsound, habort⟩ := h
  refine ⟨{
    R := π.R
    hR := π.hR
    prot := fun r => detCommPullback ϕX ϕY (π.prot r)
    cost := π.cost
    cost_le := fun r => (detCommPullback_ccCost ϕX ϕY _).symm ▸ π.cost_le r
  }, hcost, fun r x y b hb => ?_, fun x y => ?_⟩
  · rw [detCommPullback_eval] at hb
    rw [hrel x y]
    exact hsound r (ϕX x) (ϕY y) b hb
  · simpa [detCommPullback_eval] using habort (ϕX x) (ϕY y)

/-- Pullback monotonicity for `HasRPCost`. -/
theorem hasRPCost_pullback {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
    (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) (hrel : ∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y))
    {c : Nat} (h : HasRPCost f₁ c) : HasRPCost f₂ c := by
  obtain ⟨π, hcost, h0, h1⟩ := h
  refine ⟨{
    R := π.R
    hR := π.hR
    prot := fun r => detCommPullback ϕX ϕY (π.prot r)
    cost := π.cost
    cost_le := fun r => (detCommPullback_ccCost ϕX ϕY _).symm ▸ π.cost_le r
  }, hcost, fun x y hf r => ?_, fun x y ht => ?_⟩
  · rw [hrel] at hf; simpa [detCommPullback_eval] using h0 _ _ hf r
  · rw [hrel] at ht; simpa [detCommPullback_eval] using h1 _ _ ht

/-- Pullback monotonicity for `HasCoRPCost`. -/
theorem hasCoRPCost_pullback {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
    (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) (hrel : ∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y))
    {c : Nat} (h : HasCoRPCost f₁ c) : HasCoRPCost f₂ c := by
  obtain ⟨π, hcost, h1, h0⟩ := h
  refine ⟨{
    R := π.R
    hR := π.hR
    prot := fun r => detCommPullback ϕX ϕY (π.prot r)
    cost := π.cost
    cost_le := fun r => (detCommPullback_ccCost ϕX ϕY _).symm ▸ π.cost_le r
  }, hcost, fun x y ht r => ?_, fun x y hf => ?_⟩
  · rw [hrel] at ht; simpa [detCommPullback_eval] using h1 _ _ ht r
  · rw [hrel] at hf; simpa [detCommPullback_eval] using h0 _ _ hf

/-- Pullback monotonicity for `HasBPPCost`. -/
theorem hasBPPCost_pullback {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
    (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) (hrel : ∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y))
    {c : Nat} (h : HasBPPCost f₁ c) : HasBPPCost f₂ c := by
  obtain ⟨π, hcost, herr⟩ := h
  refine ⟨{
    R := π.R
    hR := π.hR
    prot := fun r => detCommPullback ϕX ϕY (π.prot r)
    cost := π.cost
    cost_le := fun r => (detCommPullback_ccCost ϕX ϕY _).symm ▸ π.cost_le r
  }, hcost, fun x y => ?_⟩
  rw [hrel x y]
  simpa [detCommPullback_eval] using herr (ϕX x) (ϕY y)

/-- Pullback monotonicity for `HasSBPCost`. -/
theorem hasSBPCost_pullback {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
    (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) (hrel : ∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y))
    {k d : Nat} (h : HasSBPCost f₁ k d) : HasSBPCost f₂ k d := by
  obtain ⟨prot, hcost, hgap⟩ := h
  refine ⟨fun w => detCommPullback ϕX ϕY (prot w),
    fun w => (detCommPullback_ccCost ϕX ϕY _).symm ▸ hcost w,
    fun x₁ y₁ x₀ y₀ h1 h0 => ?_⟩
  rw [hrel] at h1 h0
  simpa [detCommPullback_eval] using hgap (ϕX x₁) (ϕY y₁) (ϕX x₀) (ϕY y₀) h1 h0

/-- Pullback monotonicity for `HasMACost`. -/
theorem hasMACost_pullback {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
    (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) (hrel : ∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y))
    {m c : Nat} (h : HasMACost f₁ m c) : HasMACost f₂ m c := by
  obtain ⟨R, hR, prot, hcost, h1, h0⟩ := h
  refine ⟨R, hR, fun w r => detCommPullback ϕX ϕY (prot w r),
    fun w r => (detCommPullback_ccCost ϕX ϕY _).symm ▸ hcost w r,
    fun x y ht => ?_, fun x y hf w => ?_⟩
  · rw [hrel] at ht; simpa [detCommPullback_eval] using h1 (ϕX x) (ϕY y) ht
  · rw [hrel] at hf; simpa [detCommPullback_eval] using h0 (ϕX x) (ϕY y) hf w

/-- Pullback monotonicity for `HasAMCost`. -/
theorem hasAMCost_pullback {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
    (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) (hrel : ∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y))
    {m c : Nat} (h : HasAMCost f₁ m c) : HasAMCost f₂ m c := by
  obtain ⟨R, hR, prot, hcost, h1, h0⟩ := h
  refine ⟨R, hR, fun r w => detCommPullback ϕX ϕY (prot r w),
    fun r w => (detCommPullback_ccCost ϕX ϕY _).symm ▸ hcost r w,
    fun x y ht => ?_, fun x y hf => ?_⟩
  · rw [hrel] at ht; simpa [detCommPullback_eval] using h1 (ϕX x) (ϕY y) ht
  · rw [hrel] at hf; simpa [detCommPullback_eval] using h0 (ϕX x) (ϕY y) hf

/-- Pullback monotonicity for `HasSigma2Cost`. -/
theorem hasSigma2Cost_pullback {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
    (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) (hrel : ∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y))
    {a b c : Nat} (h : HasSigma2Cost f₁ a b c) : HasSigma2Cost f₂ a b c := by
  obtain ⟨prot, hcost, hev⟩ := h
  refine ⟨fun u v => detCommPullback ϕX ϕY (prot u v),
    fun u v => (detCommPullback_ccCost ϕX ϕY _).symm ▸ hcost u v,
    fun x y => ?_⟩
  rw [hrel x y, hev (ϕX x) (ϕY y)]
  simp [detCommPullback_eval]

/-- Pullback monotonicity for `HasPi2Cost`. -/
theorem hasPi2Cost_pullback {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
    (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) (hrel : ∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y))
    {a b c : Nat} (h : HasPi2Cost f₁ a b c) : HasPi2Cost f₂ a b c := by
  obtain ⟨prot, hcost, hev⟩ := h
  refine ⟨fun u v => detCommPullback ϕX ϕY (prot u v),
    fun u v => (detCommPullback_ccCost ϕX ϕY _).symm ▸ hcost u v,
    fun x y => ?_⟩
  rw [hrel x y, hev (ϕX x) (ϕY y)]
  simp [detCommPullback_eval]

/-- Pullback monotonicity for `HasUPPCost`. -/
theorem hasUPPCost_pullback {X₁ Y₁ X₂ Y₂ : Type} {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool}
    (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁) (hrel : ∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y))
    {c : Nat} (h : HasUPPCost f₁ c) : HasUPPCost f₂ c := by
  obtain ⟨P, hP, hcost⟩ := h
  refine ⟨{
    SeedA := P.SeedA
    SeedB := P.SeedB
    seedAFintype := P.seedAFintype
    seedANonempty := P.seedANonempty
    seedBFintype := P.seedBFintype
    seedBNonempty := P.seedBNonempty
    run := detCommPullback (Prod.map ϕX id) (Prod.map ϕY id) P.run
  }, ?_, ?_⟩
  · intro x y
    rw [hrel x y]
    simpa [detCommPullback_eval] using hP (ϕX x) (ϕY y)
  · simpa [PrivRandProtocol.cost, detCommPullback_ccCost] using hcost

/-- Override the last `ℓ` coordinates of a bitstring `z : Fin (n + ℓ) → Bool` with `c : Fin ℓ → Bool`. -/
def overrideTail {n l : Nat} (z : Fin (n + l) → Bool) (c : Fin l → Bool) : Fin (n + l) → Bool :=
  fun i => if h : i.val < n then z i else c ⟨i.val - n, by omega⟩

/-- Extract the last `ℓ` coordinates of `z : Fin (n + ℓ) → Bool`. -/
def extractTail {n l : Nat} (z : Fin (n + l) → Bool) : Fin l → Bool :=
  fun j => z ⟨n + j.val, by omega⟩

/-- Overriding `z` with its own tail `extractTail z` leaves `z` unchanged. -/
@[simp] theorem overrideTail_extractTail {n l : Nat} (z : Fin (n + l) → Bool) :
    overrideTail z (extractTail z) = z := by
  funext i
  dsimp only [overrideTail, extractTail]
  split_ifs with h
  · rfl
  · congr 1; apply Fin.ext; dsimp; omega

/-- Helper protocol revealing the first `k` tail coordinates `j : Fin k` owned by either Alice or
Bob under partition `Π : VarPartition (n + l)`, then running `cont` on the full accumulated
tail vector `Fin l → Bool`. -/
def exchangeTailRec {n l : Nat} {X Y α : Type} (part : VarPartition (n + l))
    (mapA : X → part.AliceInput) (mapB : Y → part.BobInput) :
    (k : Nat) → (hk : k ≤ l) → (Fin l → Bool) →
    ((Fin l → Bool) → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, _, acc, cont => cont acc
  | k + 1, hk, acc, cont =>
      let idx : Fin (n + l) := ⟨n + k, by omega⟩
      let upd (b : Bool) : Fin l → Bool := fun j => if j.val = k then b else acc j
      if hs : part.side idx = false then
        .alice (fun x => (mapA x) ⟨idx, hs⟩)
          (exchangeTailRec part mapA mapB k (Nat.le_of_succ_le hk) (upd false) cont)
          (exchangeTailRec part mapA mapB k (Nat.le_of_succ_le hk) (upd true) cont)
      else
        .bob (fun y => (mapB y) ⟨idx, Bool.eq_true_of_not_eq_false hs⟩)
          (exchangeTailRec part mapA mapB k (Nat.le_of_succ_le hk) (upd false) cont)
          (exchangeTailRec part mapA mapB k (Nat.le_of_succ_le hk) (upd true) cont)

/-- Exchange all `ℓ` tail coordinates under `Π` and then execute `cont (extractTail (Π.combine ...))`. -/
def exchangeTailProtocol {n l : Nat} {X Y α : Type} (part : VarPartition (n + l))
    (mapA : X → part.AliceInput) (mapB : Y → part.BobInput)
    (cont : (Fin l → Bool) → DetCommProtocol X Y α) : DetCommProtocol X Y α :=
  exchangeTailRec part mapA mapB l le_rfl (fun _ => false) cont

private theorem exchangeTailRec_eval {n l : Nat} {X Y α : Type} (part : VarPartition (n + l))
    (mapA : X → part.AliceInput) (mapB : Y → part.BobInput) (x : X) (y : Y) :
    ∀ (k : Nat) (hk : k ≤ l) (acc : Fin l → Bool)
      (_hacc : ∀ j : Fin l, k ≤ j.val → acc j = extractTail (part.combine (mapA x) (mapB y)) j)
      (cont : (Fin l → Bool) → DetCommProtocol X Y α),
      (exchangeTailRec part mapA mapB k hk acc cont).eval x y =
        (cont (extractTail (part.combine (mapA x) (mapB y)))).eval x y
  | 0, _, acc, hacc, cont => by
      dsimp only [exchangeTailRec]
      have h0 : acc = extractTail (part.combine (mapA x) (mapB y)) :=
        funext fun j => hacc j (Nat.zero_le _)
      rw [h0]
  | k + 1, hk, acc, hacc, cont => by
      dsimp only [exchangeTailRec]
      let idx : Fin (n + l) := ⟨n + k, by omega⟩
      have hidx_val :
          (part.combine (mapA x) (mapB y)) idx =
            extractTail (part.combine (mapA x) (mapB y)) ⟨k, hk⟩ := rfl
      split_ifs with hs
      · dsimp only [DetCommProtocol.eval]
        have hx_eq : (mapA x) ⟨idx, hs⟩ = (part.combine (mapA x) (mapB y)) idx := by
          dsimp only [VarPartition.combine, idx]
          simp [hs]
        by_cases hxb : (mapA x) ⟨⟨n + k, by omega⟩, hs⟩ = true
        · simp only [hxb, ↓reduceIte]
          apply exchangeTailRec_eval part mapA mapB x y k (Nat.le_of_succ_le hk)
          intro j hj
          by_cases hjk : j.val = k
          · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
            subst hjeq; dsimp only; simp only [↓reduceIte]; rw [← hxb, hx_eq, hidx_val]
          · simp only [hjk, ↓reduceIte]; exact hacc j (by omega)
        · have hxb' : (mapA x) ⟨⟨n + k, by omega⟩, hs⟩ = false := Bool.eq_false_iff.mpr hxb
          simp only [hxb', Bool.false_eq_true, ↓reduceIte]
          apply exchangeTailRec_eval part mapA mapB x y k (Nat.le_of_succ_le hk)
          intro j hj
          by_cases hjk : j.val = k
          · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
            subst hjeq; dsimp only; simp only [↓reduceIte]; rw [← hxb', hx_eq, hidx_val]
          · simp only [hjk, ↓reduceIte]; exact hacc j (by omega)
      · dsimp only [DetCommProtocol.eval]
        have hy_eq : (mapB y) ⟨idx, Bool.eq_true_of_not_eq_false hs⟩ =
            (part.combine (mapA x) (mapB y)) idx := by
          dsimp only [VarPartition.combine, idx]
          simp [hs]
        by_cases hyb : (mapB y) ⟨⟨n + k, by omega⟩, Bool.eq_true_of_not_eq_false hs⟩ = true
        · simp only [hyb, ↓reduceIte]
          apply exchangeTailRec_eval part mapA mapB x y k (Nat.le_of_succ_le hk)
          intro j hj
          by_cases hjk : j.val = k
          · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
            subst hjeq; dsimp only; simp only [↓reduceIte]; rw [← hyb, hy_eq, hidx_val]
          · simp only [hjk, ↓reduceIte]; exact hacc j (by omega)
        · have hyb' : (mapB y) ⟨⟨n + k, by omega⟩, Bool.eq_true_of_not_eq_false hs⟩ = false :=
            Bool.eq_false_iff.mpr hyb
          simp only [hyb', Bool.false_eq_true, ↓reduceIte]
          apply exchangeTailRec_eval part mapA mapB x y k (Nat.le_of_succ_le hk)
          intro j hj
          by_cases hjk : j.val = k
          · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
            subst hjeq; dsimp only; simp only [↓reduceIte]; rw [← hyb', hy_eq, hidx_val]
          · simp only [hjk, ↓reduceIte]; exact hacc j (by omega)

/-- Exact evaluation semantics of `exchangeTailProtocol`. -/
theorem exchangeTailProtocol_eval {n l : Nat} {X Y α : Type} (part : VarPartition (n + l))
    (mapA : X → part.AliceInput) (mapB : Y → part.BobInput)
    (cont : (Fin l → Bool) → DetCommProtocol X Y α) (x : X) (y : Y) :
    (exchangeTailProtocol part mapA mapB cont).eval x y =
      (cont (extractTail (part.combine (mapA x) (mapB y)))).eval x y :=
  exchangeTailRec_eval part mapA mapB x y l le_rfl (fun _ => false)
    (fun j hj => absurd j.isLt (Nat.not_lt_of_ge hj)) cont

private theorem exchangeTailRec_ccCost {n l : Nat} {X Y α : Type} (part : VarPartition (n + l))
    (mapA : X → part.AliceInput) (mapB : Y → part.BobInput)
    (cont : (Fin l → Bool) → DetCommProtocol X Y α) (M : Nat)
    (hcont : ∀ c, (cont c).ccCost ≤ M) :
    ∀ (k : Nat) (hk : k ≤ l) (acc : Fin l → Bool),
      (exchangeTailRec part mapA mapB k hk acc cont).ccCost ≤ k + M
  | 0, _, acc => by simpa [exchangeTailRec] using hcont acc
  | k + 1, hk, acc => by
      dsimp only [exchangeTailRec]
      split_ifs <;> dsimp only [DetCommProtocol.ccCost]
      · have hl := exchangeTailRec_ccCost part mapA mapB cont M hcont k (Nat.le_of_succ_le hk)
          (fun j => if j.val = k then false else acc j)
        have hr := exchangeTailRec_ccCost part mapA mapB cont M hcont k (Nat.le_of_succ_le hk)
          (fun j => if j.val = k then true else acc j)
        omega
      · have hl := exchangeTailRec_ccCost part mapA mapB cont M hcont k (Nat.le_of_succ_le hk)
          (fun j => if j.val = k then false else acc j)
        have hr := exchangeTailRec_ccCost part mapA mapB cont M hcont k (Nat.le_of_succ_le hk)
          (fun j => if j.val = k then true else acc j)
        omega

/-- Communication cost of `exchangeTailProtocol` is at most `ℓ + max_c (cont c).ccCost`. -/
theorem exchangeTailProtocol_ccCost_le {n l : Nat} {X Y α : Type} (part : VarPartition (n + l))
    (mapA : X → part.AliceInput) (mapB : Y → part.BobInput)
    (cont : (Fin l → Bool) → DetCommProtocol X Y α) (M : Nat)
    (hcont : ∀ c, (cont c).ccCost ≤ M) :
    (exchangeTailProtocol part mapA mapB cont).ccCost ≤ l + M :=
  exchangeTailRec_ccCost part mapA mapB cont M hcont l le_rfl (fun _ => false)

/-- Intersect rectangle `R` with the tail-restriction cylinder `{ (x, y) | extractTail(combine x y) = c }`. -/
def intersectTailRect {n l : Nat} (part : VarPartition (n + l)) (c : Fin l → Bool)
    (R : BoolRect part.AliceInput part.BobInput) : BoolRect part.AliceInput part.BobInput where
  A x := R.A x && decide (∀ j : Fin l, ∀ h : part.side ⟨n + j.val, by omega⟩ = false,
    x ⟨⟨n + j.val, by omega⟩, h⟩ = c j)
  B y := R.B y && decide (∀ j : Fin l, ∀ h : part.side ⟨n + j.val, by omega⟩ = true,
    y ⟨⟨n + j.val, by omega⟩, h⟩ = c j)

/-- Membership in `intersectTailRect Π c R` holds iff `(x, y) ∈ R` and `extractTail (Π.combine x y) = c`. -/
theorem intersectTailRect_mem_iff {n l : Nat} (part : VarPartition (n + l)) (c : Fin l → Bool)
    (R : BoolRect part.AliceInput part.BobInput) (x : part.AliceInput) (y : part.BobInput) :
    (intersectTailRect part c R).mem x y = true ↔
      R.mem x y = true ∧ extractTail (part.combine x y) = c := by
  dsimp only [intersectTailRect, BoolRect.mem, extractTail]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hRA, hA⟩, ⟨hRB, hB⟩⟩
    refine ⟨⟨hRA, hRB⟩, funext fun j => ?_⟩
    dsimp only [extractTail, VarPartition.combine]
    split_ifs with hs
    · exact hA j hs
    · exact hB j (Bool.eq_true_of_not_eq_false hs)
  · rintro ⟨⟨hRA, hRB⟩, htail⟩
    refine ⟨⟨hRA, fun j hs => ?_⟩, ⟨hRB, fun j hs => ?_⟩⟩
    · have htj : (part.combine x y) ⟨n + j.val, by omega⟩ = c j := congrFun htail j
      dsimp only [VarPartition.combine] at htj
      simpa [hs] using htj
    · have htj : (part.combine x y) ⟨n + j.val, by omega⟩ = c j := congrFun htail j
      have hne : part.side ⟨n + j.val, by omega⟩ ≠ false := by rw [hs]; decide
      dsimp only [VarPartition.combine] at htj
      simpa [hne] using htj

/-- Equivalence decomposing a dependent function space `(c : ι) → α c` at coordinate `c₀`. -/
private def piSplitAtEquiv {ι : Type} [DecidableEq ι] (α : ι → Type) (c₀ : ι) :
    ((c : ι) → α c) ≃ α c₀ × ((c : {c : ι // c ≠ c₀}) → α c.1) where
  toFun f := (f c₀, fun c => f c.1)
  invFun p c := if h : c = c₀ then h ▸ p.1 else p.2 ⟨c, h⟩
  left_inv f := by
    funext c
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv p := by
    ext1
    · simp
    · funext ⟨c, hc⟩; simp [hc]

/-- Cardinality and marginal-sum scaling for `piSplitAtEquiv` on finite types. -/
private theorem pi_card_and_sum_at {ι : Type} [Fintype ι] [DecidableEq ι]
    (α : ι → Type) [∀ c, Fintype (α c)] [∀ c, Nonempty (α c)] (c₀ : ι) :
    ∃ K : Nat, 0 < K ∧
      Fintype.card ((c : ι) → α c) = K * Fintype.card (α c₀) ∧
      ∀ g : α c₀ → Nat,
        (∑ f : (c : ι) → α c, g (f c₀)) = K * ∑ a : α c₀, g a := by
  let Rest := (c : {c : ι // c ≠ c₀}) → α c.1
  refine ⟨Fintype.card Rest, Fintype.card_pos, ?_, fun g => ?_⟩
  · rw [Fintype.card_congr (piSplitAtEquiv α c₀), Fintype.card_prod, Nat.mul_comm]
  · rw [Fintype.sum_equiv (piSplitAtEquiv α c₀) (fun f => g (f c₀)) (fun p => g p.1) (fun _ => rfl)]
    rw [Fintype.sum_prod_type_right]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Double-product marginal-sum scaling for two independent dependent function spaces (`UPP`). -/
private theorem pi_double_sum_at {ι : Type} [Fintype ι] [DecidableEq ι]
    (α β : ι → Type) [∀ c, Fintype (α c)] [∀ c, Nonempty (α c)]
    [∀ c, Fintype (β c)] [∀ c, Nonempty (β c)] (c₀ : ι) :
    ∃ K : Nat, 0 < K ∧
      Fintype.card ((c : ι) → α c) * Fintype.card ((c : ι) → β c) =
        K * (Fintype.card (α c₀) * Fintype.card (β c₀)) ∧
      ∀ g : α c₀ → β c₀ → ℝ,
        (∑ sa : (c : ι) → α c, ∑ sb : (c : ι) → β c, g (sa c₀) (sb c₀)) =
          (K : ℝ) * ∑ a : α c₀, ∑ b : β c₀, g a b := by
  let RestA := (c : {c : ι // c ≠ c₀}) → α c.1
  let RestB := (c : {c : ι // c ≠ c₀}) → β c.1
  let K := Fintype.card RestA * Fintype.card RestB
  refine ⟨K, Nat.mul_pos Fintype.card_pos Fintype.card_pos, ?_, fun g => ?_⟩
  · rw [Fintype.card_congr (piSplitAtEquiv α c₀), Fintype.card_congr (piSplitAtEquiv β c₀),
      Fintype.card_prod, Fintype.card_prod]
    dsimp only [K]; ring
  · have hA : ∀ sb : (c : ι) → β c,
        (∑ sa : (c : ι) → α c, g (sa c₀) (sb c₀)) =
          (Fintype.card RestA : ℝ) * ∑ a : α c₀, g a (sb c₀) := by
      intro sb
      rw [Fintype.sum_equiv (piSplitAtEquiv α c₀)
        (fun sa => g (sa c₀) (sb c₀)) (fun p => g p.1 (sb c₀)) (fun _ => rfl)]
      rw [Fintype.sum_prod_type_right]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [hA]
    rw [← Finset.mul_sum]
    have hB : (∑ sb : (c : ι) → β c, ∑ a : α c₀, g a (sb c₀)) =
        (Fintype.card RestB : ℝ) * ∑ b : β c₀, ∑ a : α c₀, g a b := by
      rw [Fintype.sum_equiv (piSplitAtEquiv β c₀)
        (fun sb => ∑ a : α c₀, g a (sb c₀)) (fun q => ∑ a : α c₀, g a q.1) (fun _ => rfl)]
      rw [Fintype.sum_prod_type_right]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hB, Finset.sum_comm]
    dsimp only [K]; push_cast; ring

end PullbacksAndReveal

/-! ## Section 4: `LowerBoundCommMeasure`, `FormalCommMeasure`, `Remark 2.1`, & Instances -/

section FormalMeasures

/-- Monotonicity-and-invariance communication measure supporting all lower-bound lifting
theorems (`Remark 2.1`, `Theorem 3.2`, `Theorem 3.6`, and `Lemma 2.2`). -/
structure LowerBoundCommMeasure where
  -- Complexity cost assigned to `(f, Π)` on `n` Boolean inputs.
  cost : {n : Nat} → ((Fin n → Bool) → Bool) → VarPartition n → Nat
  -- Substituting constants and flipping variables cannot increase the measure.
  subst_flip_le : ∀ {n : Nat} (f : (Fin n → Bool) → Bool) (part : VarPartition n)
    (ρ : Fin n → Bool → Bool),
    cost (fun x => f (fun i => ρ i (x i))) part ≤ cost f part
  -- Adding dummy variables (preserving side assignment of active variables) preserves the measure.
  dummy_eq : ∀ {n k : Nat} (f : (Fin n → Bool) → Bool) (part : VarPartition n)
    (part' : VarPartition k) (ι : Fin n → Fin k), StrictMono ι →
    (∀ j : Fin n, part'.side (ι j) = part.side j) →
    cost (fun x => f (fun j => x (ι j))) part' = cost f part
  -- Permuting input variables (and transporting `Π` along `σ`) preserves the measure.
  perm_eq : ∀ {n : Nat} (f : (Fin n → Bool) → Bool) (part part' : VarPartition n)
    (σ : Equiv.Perm (Fin n)), (∀ j : Fin n, part'.side (σ j) = part.side j) →
    cost (fun x => f (fun j => x (σ j))) part' = cost f part

/-- Full Knop §2 formal communication complexity measure (`LowerBoundCommMeasure` plus `ℓ`-bit
revelation subadditivity `reveal_le`). -/
structure FormalCommMeasure extends LowerBoundCommMeasure where
  -- Revealing `ℓ` trailing bits decreases the measure by at most `ℓ`.
  reveal_le : ∀ {n l : Nat} (f : (Fin (n + l) → Bool) → Bool) (part : VarPartition (n + l)),
    ∃ c : Fin l → Bool, cost f part ≤ cost (fun x => f (overrideTail x c)) part + l

/-- Convenience builder for `LowerBoundCommMeasure` from any monotone, nonempty, pullback-monotone
cost predicate `P`. -/
noncomputable def LowerBoundCommMeasure.ofPred
    (P : ∀ {X Y : Type} [Fintype X] [Fintype Y], (X → Y → Bool) → Nat → Prop)
    (_hmono : ∀ {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {k₁ k₂ : Nat},
      k₁ ≤ k₂ → P f k₁ → P f k₂)
    (hnonempty : ∀ {n : Nat} (f : (Fin n → Bool) → Bool) (part : VarPartition n),
      ∃ k, P (evalUnderPartition f part) k)
    (hpullback : ∀ {X₁ Y₁ X₂ Y₂ : Type} [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
      {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool} (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁),
      (∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y)) → ∀ k, P f₁ k → P f₂ k) :
    LowerBoundCommMeasure where
  cost {n} f part := by
    classical
    exact Nat.find (hnonempty f part)
  subst_flip_le {n} f part ρ := by
    classical
    apply Nat.find_min'
    let ϕX : part.AliceInput → part.AliceInput := fun x i => ρ i.1 (x i)
    let ϕY : part.BobInput → part.BobInput := fun y i => ρ i.1 (y i)
    refine hpullback ϕX ϕY (fun x y => ?_) _ (Nat.find_spec (hnonempty f part))
    dsimp only [evalUnderPartition]
    congr 1; funext i
    dsimp only [VarPartition.combine, ϕX, ϕY]
    split_ifs <;> rfl
  dummy_eq {n k} f part part' ι hι hside := by
    classical
    apply le_antisymm
    · apply Nat.find_min'
      let ϕX : part'.AliceInput → part.AliceInput := fun x j =>
        x ⟨ι j.1, by rw [hside j.1, j.2]⟩
      let ϕY : part'.BobInput → part.BobInput := fun y j =>
        y ⟨ι j.1, by rw [hside j.1, j.2]⟩
      refine hpullback ϕX ϕY (fun x y => ?_) _ (Nat.find_spec (hnonempty f part))
      dsimp only [evalUnderPartition]
      congr 1; funext j
      dsimp only [VarPartition.combine, ϕX, ϕY]
      by_cases hs : part.side j = false
      · simp [hs, (hside j).trans hs]
      · have hs' : part'.side (ι j) ≠ false := by rw [hside j]; exact hs
        simp [hs, hs']
    · apply Nat.find_min'
      let ψX : part.AliceInput → part'.AliceInput := fun x i =>
        if h : ∃ j : Fin n, ι j = i.1 then
          x ⟨Classical.choose h, by
            rw [← hside (Classical.choose h), Classical.choose_spec h, i.2]⟩
        else false
      let ψY : part.BobInput → part'.BobInput := fun y i =>
        if h : ∃ j : Fin n, ι j = i.1 then
          y ⟨Classical.choose h, by
            rw [← hside (Classical.choose h), Classical.choose_spec h, i.2]⟩
        else false
      refine hpullback ψX ψY (fun x y => ?_) _
        (Nat.find_spec (hnonempty (fun z => f (fun j => z (ι j))) part'))
      dsimp only [evalUnderPartition]
      congr 1; funext j
      dsimp only [VarPartition.combine, ψX, ψY]
      have hex : ∃ j' : Fin n, ι j' = ι j := ⟨j, rfl⟩
      have hch : Classical.choose hex = j := hι.injective (Classical.choose_spec hex)
      by_cases hs : part.side j = false
      · have hs' : part'.side (ι j) = false := (hside j).trans hs
        simp only [hs, hs', ↓reduceDIte, hex]
        have hcongr : ∀ {k₁ k₂ : Fin n} (h₁ : part.side k₁ = false) (h₂ : part.side k₂ = false),
            k₁ = k₂ → x ⟨k₁, h₁⟩ = x ⟨k₂, h₂⟩ := by rintro _ _ _ _ rfl; rfl
        exact hcongr _ _ hch.symm
      · have hs' : part'.side (ι j) ≠ false := by rw [hside j]; exact hs
        simp only [hs, hs', ↓reduceDIte, hex]
        have hcongr : ∀ {k₁ k₂ : Fin n} (h₁ : part.side k₁ = true) (h₂ : part.side k₂ = true),
            k₁ = k₂ → y ⟨k₁, h₁⟩ = y ⟨k₂, h₂⟩ := by rintro _ _ _ _ rfl; rfl
        exact hcongr _ _ hch.symm
  perm_eq {n} f part part' σ hside := by
    classical
    apply le_antisymm
    · apply Nat.find_min'
      let ϕX : part'.AliceInput → part.AliceInput := fun x j => x ⟨σ j.1, by rw [hside j.1, j.2]⟩
      let ϕY : part'.BobInput → part.BobInput := fun y j => y ⟨σ j.1, by rw [hside j.1, j.2]⟩
      refine hpullback ϕX ϕY (fun x y => ?_) _ (Nat.find_spec (hnonempty f part))
      dsimp only [evalUnderPartition]
      congr 1; funext j
      dsimp only [VarPartition.combine, ϕX, ϕY]
      by_cases hs : part.side j = false
      · simp [hs, (hside j).trans hs]
      · have hs' : part'.side (σ j) ≠ false := by rw [hside j]; exact hs
        simp [hs, hs']
    · apply Nat.find_min'
      let ψX : part.AliceInput → part'.AliceInput := fun x i =>
        x ⟨σ.symm i.1, by
          have hs := hside (σ.symm i.1)
          simp only [Equiv.apply_symm_apply] at hs
          rw [← hs, i.2]⟩
      let ψY : part.BobInput → part'.BobInput := fun y i =>
        y ⟨σ.symm i.1, by
          have hs := hside (σ.symm i.1)
          simp only [Equiv.apply_symm_apply] at hs
          rw [← hs, i.2]⟩
      refine hpullback ψX ψY (fun x y => ?_) _
        (Nat.find_spec (hnonempty (fun z => f (fun j => z (σ j))) part'))
      dsimp only [evalUnderPartition]
      congr 1; funext j
      dsimp only [VarPartition.combine, ψX, ψY]
      by_cases hs : part.side j = false
      · have hs' : part'.side (σ j) = false := (hside j).trans hs
        simp [hs, hs', Equiv.symm_apply_apply]
      · have hs' : part'.side (σ j) ≠ false := by rw [hside j]; exact hs
        simp [hs, hs', Equiv.symm_apply_apply]

/-- Convenience builder for `FormalCommMeasure` adding `hreveal` to `LowerBoundCommMeasure.ofPred`. -/
noncomputable def FormalCommMeasure.ofPred
    (P : ∀ {X Y : Type} [Fintype X] [Fintype Y], (X → Y → Bool) → Nat → Prop)
    (hmono : ∀ {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {k₁ k₂ : Nat},
      k₁ ≤ k₂ → P f k₁ → P f k₂)
    (hnonempty : ∀ {n : Nat} (f : (Fin n → Bool) → Bool) (part : VarPartition n),
      ∃ k, P (evalUnderPartition f part) k)
    (hpullback : ∀ {X₁ Y₁ X₂ Y₂ : Type} [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
      {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool} (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁),
      (∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y)) → ∀ k, P f₁ k → P f₂ k)
    (hreveal : ∀ {n l : Nat} (f : (Fin (n + l) → Bool) → Bool) (part : VarPartition (n + l))
      (k : Nat), (∀ c : Fin l → Bool, P (evalUnderPartition (fun x => f (overrideTail x c)) part) k) →
      P (evalUnderPartition f part) (k + l)) : FormalCommMeasure where
  toLowerBoundCommMeasure := LowerBoundCommMeasure.ofPred P hmono hnonempty hpullback
  reveal_le {n l} f part := by
    classical
    let g : (Fin l → Bool) → Nat := fun c => Nat.find (hnonempty (fun x => f (overrideTail x c)) part)
    obtain ⟨cMax, _, hcMax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin l → Bool))
      g Finset.univ_nonempty
    refine ⟨cMax, ?_⟩
    apply Nat.find_min'
    refine hreveal f part (g cMax) fun c => ?_
    exact hmono (hcMax c (Finset.mem_univ c))
      (Nat.find_spec (hnonempty (fun x => f (overrideTail x c)) part))

/-- Characterization `(LowerBoundCommMeasure.ofPred ...).cost f Π ≤ k ↔ P (evalUnderPartition f Π) k`. -/
theorem LowerBoundCommMeasure.ofPred_cost_le_iff
    (P : ∀ {X Y : Type} [Fintype X] [Fintype Y], (X → Y → Bool) → Nat → Prop)
    (hmono : ∀ {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {k₁ k₂ : Nat},
      k₁ ≤ k₂ → P f k₁ → P f k₂)
    (hnonempty : ∀ {n : Nat} (f : (Fin n → Bool) → Bool) (part : VarPartition n),
      ∃ k, P (evalUnderPartition f part) k)
    (hpullback : ∀ {X₁ Y₁ X₂ Y₂ : Type} [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
      {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool} (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁),
      (∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y)) → ∀ k, P f₁ k → P f₂ k)
    {n : Nat} (f : (Fin n → Bool) → Bool) (part : VarPartition n) (k : Nat) :
    (LowerBoundCommMeasure.ofPred P hmono hnonempty hpullback).cost f part ≤ k ↔
      P (evalUnderPartition f part) k := by
  classical
  dsimp only [LowerBoundCommMeasure.ofPred]
  exact ⟨fun hle => hmono hle (Nat.find_spec (hnonempty f part)), fun hp => Nat.find_min' _ hp⟩

/-- Characterization `(FormalCommMeasure.ofPred ...).cost f Π ≤ k ↔ P (evalUnderPartition f Π) k`. -/
theorem FormalCommMeasure.ofPred_cost_le_iff
    (P : ∀ {X Y : Type} [Fintype X] [Fintype Y], (X → Y → Bool) → Nat → Prop)
    (hmono : ∀ {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {k₁ k₂ : Nat},
      k₁ ≤ k₂ → P f k₁ → P f k₂)
    (hnonempty : ∀ {n : Nat} (f : (Fin n → Bool) → Bool) (part : VarPartition n),
      ∃ k, P (evalUnderPartition f part) k)
    (hpullback : ∀ {X₁ Y₁ X₂ Y₂ : Type} [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
      {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool} (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁),
      (∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y)) → ∀ k, P f₁ k → P f₂ k)
    (hreveal : ∀ {n l : Nat} (f : (Fin (n + l) → Bool) → Bool) (part : VarPartition (n + l))
      (k : Nat), (∀ c : Fin l → Bool, P (evalUnderPartition (fun x => f (overrideTail x c)) part) k) →
      P (evalUnderPartition f part) (k + l))
    {n : Nat} (f : (Fin n → Bool) → Bool) (part : VarPartition n) (k : Nat) :
    (FormalCommMeasure.ofPred P hmono hnonempty hpullback hreveal).cost f part ≤ k ↔
      P (evalUnderPartition f part) k :=
  LowerBoundCommMeasure.ofPred_cost_le_iff P hmono hnonempty hpullback f part k

private theorem nat_find_le_iff {P : Nat → Prop} {dec : DecidablePred P} {hex : ∃ k, P k}
    (hmono : ∀ {k₁ k₂ : Nat}, k₁ ≤ k₂ → P k₁ → P k₂) (c : Nat) :
    @Nat.find P dec hex ≤ c ↔ P c :=
  ⟨fun hle => hmono hle (@Nat.find_spec P dec hex),
   fun hp => @Nat.find_min' P dec hex c hp⟩

/-- **Knop Remark 2.1 (`remark_2_1_subseq_restrict`):**
For any `LowerBoundCommMeasure` `μ`, substitution constants `c : Fin n → Bool`, and strictly
increasing coordinate map `ι : Fin k → Fin n`, restricting `f` to `c` outside the image of `ι`
gives `μ(g, Π') ≤ μ(f, Π)`, where `Π'.side j = Π.side (ι j)`. -/
theorem remark_2_1_subseq_restrict (μ : LowerBoundCommMeasure) {n k : Nat}
    (f : (Fin n → Bool) → Bool) (part : VarPartition n) (part' : VarPartition k)
    (c : Fin n → Bool) (ι : Fin k → Fin n) (hι : StrictMono ι)
    (hside : ∀ j : Fin k, part'.side j = part.side (ι j)) :
    let g : (Fin k → Bool) → Bool := fun x =>
      f (fun i => if h : ∃ j : Fin k, ι j = i then x (Classical.choose h) else c i)
    μ.cost g part' ≤ μ.cost f part := by
  classical
  intro g
  let invMap : Fin n → Option (Fin k) := fun i =>
    if h : ∃ j : Fin k, ι j = i then some (Classical.choose h) else none
  let ρ : Fin n → Bool → Bool := fun i b =>
    match invMap i with
    | some _ => b
    | none => c i
  let f' : (Fin n → Bool) → Bool := fun z => f (fun i => ρ i (z i))
  have hf'_eq : ∀ z : Fin n → Bool,
      f' z = g (fun j => z (ι j)) := by
    intro z
    dsimp only [f', g]
    congr 1; funext i
    dsimp only [ρ, invMap]
    by_cases hex : ∃ j : Fin k, ι j = i
    · simp only [hex, ↓reduceDIte]
      exact congrArg z (Classical.choose_spec hex).symm
    · simp [hex]
  have hdum := μ.dummy_eq g part' part ι hι (fun j => (hside j).symm)
  have hfun : (fun z : Fin n → Bool => g (fun j => z (ι j))) = f' :=
    funext fun z => (hf'_eq z).symm
  rw [← hdum, hfun]
  exact μ.subst_flip_le f part ρ

/-- Every two-party Boolean function `evalUnderPartition f Π` has deterministic communication cost
at most `n`. -/
private def fullEvalRec {n : Nat} (f : (Fin n → Bool) → Bool) (part : VarPartition n) :
    (k : Nat) → (hk : k ≤ n) → (Fin n → Bool) →
    DetCommProtocol part.AliceInput part.BobInput Bool
  | 0, _, acc => .leaf (f acc)
  | k + 1, hk, acc =>
      let idx : Fin n := ⟨k, hk⟩
      let upd (b : Bool) : Fin n → Bool := fun j => if j.val = k then b else acc j
      if hs : part.side idx = false then
        .alice (fun x => x ⟨idx, hs⟩)
          (fullEvalRec f part k (Nat.le_of_succ_le hk) (upd false))
          (fullEvalRec f part k (Nat.le_of_succ_le hk) (upd true))
      else
        .bob (fun y => y ⟨idx, Bool.eq_true_of_not_eq_false hs⟩)
          (fullEvalRec f part k (Nat.le_of_succ_le hk) (upd false))
          (fullEvalRec f part k (Nat.le_of_succ_le hk) (upd true))

private theorem fullEvalRec_eval {n : Nat} (f : (Fin n → Bool) → Bool) (part : VarPartition n)
    (x : part.AliceInput) (y : part.BobInput) :
    ∀ (k : Nat) (hk : k ≤ n) (acc : Fin n → Bool)
      (_hacc : ∀ j : Fin n, k ≤ j.val → acc j = part.combine x y j),
      (fullEvalRec f part k hk acc).eval x y = evalUnderPartition f part x y
  | 0, _, acc, hacc => by
      dsimp only [fullEvalRec, DetCommProtocol.eval, evalUnderPartition]
      congr 1; exact funext fun j => hacc j (Nat.zero_le _)
  | k + 1, hk, acc, hacc => by
      dsimp only [fullEvalRec]
      let idx : Fin n := ⟨k, hk⟩
      split_ifs with hs
      · dsimp only [DetCommProtocol.eval]
        have hx_eq : x ⟨idx, hs⟩ = part.combine x y idx := by
          dsimp only [VarPartition.combine, idx]
          simp [hs]
        by_cases hxb : x ⟨⟨k, hk⟩, hs⟩ = true
        · simp only [hxb, ↓reduceIte]
          apply fullEvalRec_eval f part x y k (Nat.le_of_succ_le hk)
          intro j hj
          by_cases hjk : j.val = k
          · have hjeq : j = idx := Fin.ext hjk
            subst hjeq; dsimp only [idx]; simp only [↓reduceIte]; rw [← hxb, hx_eq]
          · simp only [hjk, ↓reduceIte]; exact hacc j (by omega)
        · have hxb' : x ⟨⟨k, hk⟩, hs⟩ = false := Bool.eq_false_iff.mpr hxb
          simp only [hxb', Bool.false_eq_true, ↓reduceIte]
          apply fullEvalRec_eval f part x y k (Nat.le_of_succ_le hk)
          intro j hj
          by_cases hjk : j.val = k
          · have hjeq : j = idx := Fin.ext hjk
            subst hjeq; dsimp only [idx]; simp only [↓reduceIte]; rw [← hxb', hx_eq]
          · simp only [hjk, ↓reduceIte]; exact hacc j (by omega)
      · dsimp only [DetCommProtocol.eval]
        have hy_eq : y ⟨idx, Bool.eq_true_of_not_eq_false hs⟩ = part.combine x y idx := by
          dsimp only [VarPartition.combine, idx]
          simp [hs]
        by_cases hyb : y ⟨⟨k, hk⟩, Bool.eq_true_of_not_eq_false hs⟩ = true
        · simp only [hyb, ↓reduceIte]
          apply fullEvalRec_eval f part x y k (Nat.le_of_succ_le hk)
          intro j hj
          by_cases hjk : j.val = k
          · have hjeq : j = idx := Fin.ext hjk
            subst hjeq; dsimp only [idx]; simp only [↓reduceIte]; rw [← hyb, hy_eq]
          · simp only [hjk, ↓reduceIte]; exact hacc j (by omega)
        · have hyb' : y ⟨⟨k, hk⟩, Bool.eq_true_of_not_eq_false hs⟩ = false :=
            Bool.eq_false_iff.mpr hyb
          simp only [hyb', Bool.false_eq_true, ↓reduceIte]
          apply fullEvalRec_eval f part x y k (Nat.le_of_succ_le hk)
          intro j hj
          by_cases hjk : j.val = k
          · have hjeq : j = idx := Fin.ext hjk
            subst hjeq; dsimp only [idx]; simp only [↓reduceIte]; rw [← hyb', hy_eq]
          · simp only [hjk, ↓reduceIte]; exact hacc j (by omega)

private theorem fullEvalRec_ccCost {n : Nat} (f : (Fin n → Bool) → Bool) (part : VarPartition n) :
    ∀ (k : Nat) (hk : k ≤ n) (acc : Fin n → Bool),
      (fullEvalRec f part k hk acc).ccCost ≤ k
  | 0, _, _ => Nat.le_refl 0
  | k + 1, hk, acc => by
      dsimp only [fullEvalRec]
      split_ifs <;> dsimp only [DetCommProtocol.ccCost]
      · have h1 := fullEvalRec_ccCost f part k (Nat.le_of_succ_le hk)
          (fun j => if j.val = k then false else acc j)
        have h2 := fullEvalRec_ccCost f part k (Nat.le_of_succ_le hk)
          (fun j => if j.val = k then true else acc j)
        omega
      · have h1 := fullEvalRec_ccCost f part k (Nat.le_of_succ_le hk)
          (fun j => if j.val = k then false else acc j)
        have h2 := fullEvalRec_ccCost f part k (Nat.le_of_succ_le hk)
          (fun j => if j.val = k then true else acc j)
        omega

/-- Every `evalUnderPartition f Π` has deterministic communication cost at most `n`. -/
theorem evalUnderPartition_hasCCCost {n : Nat} (f : (Fin n → Bool) → Bool) (part : VarPartition n) :
    HasCCCost (evalUnderPartition f part) n :=
  ⟨fullEvalRec f part n le_rfl (fun _ => false), fullEvalRec_ccCost f part n le_rfl _,
    fun x y => fullEvalRec_eval f part x y n le_rfl _ fun j hj => absurd j.isLt (Nat.not_lt_of_ge hj)⟩

/-- Every `evalUnderPartition f Π` has `HasUPPCost` at most `n` (trivial deterministic `PrivRandProtocol`). -/
private theorem evalUnderPartition_hasUPPCost {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) : HasUPPCost (evalUnderPartition f part) n := by
  obtain ⟨π, hc, hcomp⟩ := evalUnderPartition_hasCCCost f part
  refine ⟨{
    SeedA := PUnit
    SeedB := PUnit
    run := detCommPullback Prod.fst Prod.fst π
  }, fun x y => ?_, ?_⟩
  · simp [detCommPullback_eval, hcomp x y]
  · simpa [PrivRandProtocol.cost, detCommPullback_ccCost] using hc

/-! ### Measure Instances (18 `FormalCommMeasure`s + `SBP` `LowerBoundCommMeasure`) -/

/-- Formal communication measure `D` (deterministic communication complexity). -/
noncomputable def detCommMeasure : FormalCommMeasure :=
  FormalCommMeasure.ofPred
    (fun f k => HasCCCost f k)
    (fun hle ⟨π, hcost, hcomp⟩ => ⟨π, hcost.trans hle, hcomp⟩)
    (fun f part => ⟨_, evalUnderPartition_hasCCCost f part⟩)
    (fun ϕX ϕY hrel _ h => hasCCCost_pullback ϕX ϕY hrel h)
    (fun f part k hc => by
      classical
      let cont : (Fin _ → Bool) → DetCommProtocol part.AliceInput part.BobInput Bool := fun c =>
        Classical.choose (hc c)
      refine ⟨exchangeTailProtocol part id id cont, ?_, fun x y => ?_⟩
      · rw [Nat.add_comm k]
        exact exchangeTailProtocol_ccCost_le part id id cont k fun c =>
          (Classical.choose_spec (hc c)).1
      · rw [exchangeTailProtocol_eval]
        have hev := (Classical.choose_spec (hc (extractTail (part.combine x y)))).2 x y
        dsimp only [evalUnderPartition] at hev ⊢
        simpa using hev)

/-- Characterization `detCommMeasure.cost f Π ≤ c ↔ HasCCCost (evalUnderPartition f Π) c`. -/
theorem detCommMeasure_cost_le_iff {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) (c : Nat) :
    detCommMeasure.cost f part ≤ c ↔ HasCCCost (evalUnderPartition f part) c := by
  dsimp only [detCommMeasure, FormalCommMeasure.ofPred, LowerBoundCommMeasure.ofPred]
  apply nat_find_le_iff
  rintro _ _ hle ⟨π, hc, hcomp⟩
  exact ⟨π, hc.trans hle, hcomp⟩

/-- Formal communication measure `N¹` (nondeterministic `1`-rectangle cover). -/
noncomputable def n1Measure : FormalCommMeasure :=
  FormalCommMeasure.ofPred
    (fun f k => HasN1Cost f k)
    (fun hle ⟨C, hsz⟩ => ⟨C, hsz.trans (Nat.pow_le_pow_right (by decide) hle)⟩)
    (fun f part => ⟨_, hasU1_to_hasN1 (hasCC_to_hasU1 (evalUnderPartition_hasCCCost f part))⟩)
    (fun ϕX ϕY hrel _ h => hasN1Cost_pullback ϕX ϕY hrel h)
    (fun {n l} f part k hc => by
      classical
      let allRects : List (BoolRect part.AliceInput part.BobInput) :=
        (Finset.univ : Finset (Fin l → Bool)).toList.flatMap fun c =>
          (Classical.choose (hc c)).rects.map (intersectTailRect part c)
      refine ⟨{
        rects := allRects
        mono := fun r hr x y hmem => by
          obtain ⟨c, _, hr'⟩ := List.mem_flatMap.mp hr
          obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr'
          obtain ⟨hm₀, htail⟩ := (intersectTailRect_mem_iff part c r₀ x y).mp hmem
          have hmc := (Classical.choose (hc c)).mono r₀ hr₀ x y hm₀
          dsimp only [evalUnderPartition] at hmc ⊢
          rw [← overrideTail_extractTail (part.combine x y), htail]
          exact hmc
        covers := fun x y hf => by
          let c := extractTail (part.combine x y)
          have hfc : evalUnderPartition (fun z => f (overrideTail z c)) part x y = true := by
            dsimp only [evalUnderPartition] at hf ⊢
            rwa [overrideTail_extractTail]
          obtain ⟨r₀, hr₀, hmem₀⟩ := (Classical.choose (hc c)).covers x y hfc
          refine ⟨intersectTailRect part c r₀, List.mem_flatMap.mpr ⟨c,
            Finset.mem_toList.mpr (Finset.mem_univ c),
            List.mem_map.mpr ⟨r₀, hr₀, rfl⟩⟩, ?_⟩
          exact (intersectTailRect_mem_iff part c r₀ x y).mpr ⟨hmem₀, rfl⟩
      }, ?_⟩
      dsimp only [MonoRectCover.size, allRects]
      have hlen : ∀ (cs : List (Fin l → Bool)),
          (cs.flatMap fun c => (Classical.choose (hc c)).rects.map (intersectTailRect part c)).length ≤
            cs.length * 2 ^ k := by
        intro cs
        induction cs with
        | nil => simp
        | cons c cs ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
            have hsz : (Classical.choose (hc c)).rects.length ≤ 2 ^ k := Classical.choose_spec (hc c)
            rw [Nat.add_mul, Nat.one_mul]
            omega
      have hcard : (Finset.univ : Finset (Fin l → Bool)).toList.length = 2 ^ l := by
        simp [Finset.length_toList]
      calc ((Finset.univ : Finset (Fin l → Bool)).toList.flatMap fun c =>
            (Classical.choose (hc c)).rects.map (intersectTailRect part c)).length
          ≤ (Finset.univ : Finset (Fin l → Bool)).toList.length * 2 ^ k := hlen _
        _ = 2 ^ l * 2 ^ k := by rw [hcard]
        _ = 2 ^ (k + l) := by rw [Nat.pow_add, Nat.mul_comm])

/-- Characterization `n1Measure.cost f Π ≤ c ↔ HasN1Cost (evalUnderPartition f Π) c`. -/
theorem n1Measure_cost_le_iff {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) (c : Nat) :
    n1Measure.cost f part ≤ c ↔ HasN1Cost (evalUnderPartition f part) c := by
  dsimp only [n1Measure, FormalCommMeasure.ofPred, LowerBoundCommMeasure.ofPred]
  apply nat_find_le_iff
  rintro _ _ hle ⟨C, hsz⟩
  exact ⟨C, hsz.trans (Nat.pow_le_pow_right (by decide) hle)⟩

/-- Formal communication measure `N⁰` (co-nondeterministic `0`-rectangle cover). -/
noncomputable def n0Measure : FormalCommMeasure :=
  FormalCommMeasure.ofPred
    (fun f k => HasN0Cost f k)
    (fun hle ⟨C, hsz⟩ => ⟨C, hsz.trans (Nat.pow_le_pow_right (by decide) hle)⟩)
    (fun f part => ⟨_, hasU0_to_hasN0 (hasCC_to_hasU0 (evalUnderPartition_hasCCCost f part))⟩)
    (fun ϕX ϕY hrel _ h => hasN0Cost_pullback ϕX ϕY hrel h)
    (fun {n l} f part k hc => by
      rw [hasN0Cost_iff_hasN1Cost_neg]
      have h1 : ∀ c : Fin l → Bool,
          HasN1Cost (evalUnderPartition (fun x => !f (overrideTail x c)) part) k := fun c =>
        (hasN0Cost_iff_hasN1Cost_neg _ k).mp (hc c)
      exact (n1Measure_cost_le_iff (fun z => !f z) part (k + l)).mp (by
        obtain ⟨c₀, hc₀⟩ := n1Measure.reveal_le (fun z => !f z) part
        have hc₀_le : n1Measure.cost (fun x => !f (overrideTail x c₀)) part ≤ k :=
          (n1Measure_cost_le_iff _ part k).mpr (h1 c₀)
        omega))

/-- Characterization `n0Measure.cost f Π ≤ c ↔ HasN0Cost (evalUnderPartition f Π) c`. -/
theorem n0Measure_cost_le_iff {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) (c : Nat) :
    n0Measure.cost f part ≤ c ↔ HasN0Cost (evalUnderPartition f part) c := by
  dsimp only [n0Measure, FormalCommMeasure.ofPred, LowerBoundCommMeasure.ofPred]
  apply nat_find_le_iff
  rintro _ _ hle ⟨C, hsz⟩
  exact ⟨C, hsz.trans (Nat.pow_le_pow_right (by decide) hle)⟩

/-- Formal communication measure `U¹` (unambiguous `1`-rectangle partition). -/
noncomputable def u1Measure : FormalCommMeasure :=
  FormalCommMeasure.ofPred
    (fun f k => HasU1Cost f k)
    (fun hle ⟨P, hsz⟩ => ⟨P, hsz.trans (Nat.pow_le_pow_right (by decide) hle)⟩)
    (fun f part => ⟨_, hasCC_to_hasU1 (evalUnderPartition_hasCCCost f part)⟩)
    (fun ϕX ϕY hrel _ h => hasU1Cost_pullback ϕX ϕY hrel h)
    (fun {n l} f part k hc => by
      classical
      let cList := (Finset.univ : Finset (Fin l → Bool)).toList
      have hcNodup : cList.Nodup := Finset.nodup_toList _
      let taggedRects : List ((Fin l → Bool) × BoolRect part.AliceInput part.BobInput) :=
        cList.flatMap fun c =>
          (Classical.choose (hc c)).rects.map fun r => (c, intersectTailRect part c r)
      have hdisj_tagged : ∀ (i j : Nat) (hi : i < taggedRects.length) (hj : j < taggedRects.length),
          i ≠ j → ∀ x y, (taggedRects[i]'hi).2.mem x y = true →
            (taggedRects[j]'hj).2.mem x y = false := by
        have hpair : ∀ (cs : List (Fin l → Bool)), cs.Nodup →
            let ts := cs.flatMap fun c =>
              (Classical.choose (hc c)).rects.map fun r => (c, intersectTailRect part c r)
            ∀ (i j : Nat) (hi : i < ts.length) (hj : j < ts.length),
              i ≠ j → ∀ x y, (ts[i]'hi).2.mem x y = true → (ts[j]'hj).2.mem x y = false := by
          intro cs hnd
          induction cs with
          | nil => intro ts i _ hi; simp [ts] at hi
          | cons c₀ cs' ih =>
              have hnd' : cs'.Nodup := (List.nodup_cons.mp hnd).2
              have hc₀_not : c₀ ∉ cs' := (List.nodup_cons.mp hnd).1
              intro ts i j hi hj hne x y him
              let block := (Classical.choose (hc c₀)).rects.map fun r => (c₀, intersectTailRect part c₀ r)
              let rest := cs'.flatMap fun c =>
                (Classical.choose (hc c)).rects.map fun r => (c, intersectTailRect part c r)
              let br := block ++ rest
              have hts : ts = br := by simp [ts, br, block, rest]
              have hib : i < br.length := by simpa [hts] using hi
              have hjb : j < br.length := by simpa [hts] using hj
              have hget_i : ts[i]'hi = br[i]'hib := by simp only [hts]
              have hget_j : ts[j]'hj = br[j]'hjb := by simp only [hts]
              rw [hget_i] at him
              rw [hget_j]
              dsimp only [br] at him ⊢
              by_cases hi_in : i < block.length <;> by_cases hj_in : j < block.length
              · rw [List.getElem_append_left hi_in] at him
                rw [List.getElem_append_left hj_in]
                have hi' : i < (Classical.choose (hc c₀)).rects.length := by simpa [block] using hi_in
                have hj' : j < (Classical.choose (hc c₀)).rects.length := by simpa [block] using hj_in
                simp only [block, List.getElem_map] at him ⊢
                have him₀ := (intersectTailRect_mem_iff part c₀ _ x y).mp him
                by_contra hjm
                have hjm' : (intersectTailRect part c₀
                    ((Classical.choose (hc c₀)).rects[j]'hj')).mem x y = true :=
                  Bool.eq_true_of_not_eq_false hjm
                have hjm₀ := (intersectTailRect_mem_iff part c₀ _ x y).mp hjm'
                have hd := (Classical.choose (hc c₀)).disjoint i j hi' hj' hne x y him₀.1
                rw [hjm₀.1] at hd; cases hd
              · rw [List.getElem_append_left hi_in] at him
                rw [List.getElem_append_right (Nat.not_lt.mp hj_in)]
                obtain ⟨r₁, _, hr₁⟩ : ∃ r₁, r₁ ∈ (Classical.choose (hc c₀)).rects ∧
                    (block[i]'hi_in).2 = intersectTailRect part c₀ r₁ := by
                  refine ⟨(Classical.choose (hc c₀)).rects[i]'(by simpa [block] using hi_in),
                    List.getElem_mem _, by simp [block]⟩
                have htail₁ := ((intersectTailRect_mem_iff part c₀ r₁ x y).mp (hr₁ ▸ him)).2
                have hmem_rest : rest[j - block.length]'(by
                    dsimp only [br] at hjb; rw [List.length_append] at hjb; omega) ∈ rest :=
                  List.getElem_mem _
                obtain ⟨c₁, hc₁_in, hr₂⟩ := List.mem_flatMap.mp hmem_rest
                obtain ⟨r₂, _, hr₂_eq⟩ := List.mem_map.mp hr₂
                rw [← hr₂_eq]
                by_contra hjm
                have hjm' := Bool.eq_true_of_not_eq_false hjm
                have htail₂ := ((intersectTailRect_mem_iff part c₁ r₂ x y).mp hjm').2
                exact hc₀_not ((htail₁.symm.trans htail₂) ▸ hc₁_in)
              · rw [List.getElem_append_right (Nat.not_lt.mp hi_in)] at him
                rw [List.getElem_append_left hj_in]
                have hmem_rest : rest[i - block.length]'(by
                    dsimp only [br] at hib; rw [List.length_append] at hib; omega) ∈ rest :=
                  List.getElem_mem _
                obtain ⟨c₁, hc₁_in, hr₁⟩ := List.mem_flatMap.mp hmem_rest
                obtain ⟨r₁, _, hr₁_eq⟩ := List.mem_map.mp hr₁
                have him' : (intersectTailRect part c₁ r₁).mem x y = true := by
                  have hmk := congrArg Prod.snd hr₁_eq
                  rwa [← hmk] at him
                have htail₁ := ((intersectTailRect_mem_iff part c₁ r₁ x y).mp him').2
                obtain ⟨r₂, _, hr₂⟩ : ∃ r₂, r₂ ∈ (Classical.choose (hc c₀)).rects ∧
                    (block[j]'hj_in).2 = intersectTailRect part c₀ r₂ := by
                  refine ⟨(Classical.choose (hc c₀)).rects[j]'(by simpa [block] using hj_in),
                    List.getElem_mem _, by simp [block]⟩
                rw [hr₂]
                by_contra hjm
                have hjm' := Bool.eq_true_of_not_eq_false hjm
                have htail₂ := ((intersectTailRect_mem_iff part c₀ r₂ x y).mp hjm').2
                exact hc₀_not ((htail₂.symm.trans htail₁) ▸ hc₁_in)
              · rw [List.getElem_append_right (Nat.not_lt.mp hi_in)] at him
                rw [List.getElem_append_right (Nat.not_lt.mp hj_in)]
                have hi' : i - block.length < rest.length := by
                  dsimp only [br] at hib; rw [List.length_append] at hib; omega
                have hj' : j - block.length < rest.length := by
                  dsimp only [br] at hjb; rw [List.length_append] at hjb; omega
                exact ih hnd' (i - block.length) (j - block.length) hi' hj' (by omega) x y him
        exact hpair cList hcNodup
      refine ⟨{
        rects := taggedRects.map Prod.snd
        mono := fun r hr x y hmem => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
          obtain ⟨c, _, hp'⟩ := List.mem_flatMap.mp hp
          obtain ⟨r₀, hr₀, hr₀_eq⟩ := List.mem_map.mp hp'
          have hmem' : (intersectTailRect part c r₀).mem x y = true := by
            have hmk := congrArg Prod.snd hr₀_eq
            rwa [← hmk] at hmem
          obtain ⟨hm₀, htail⟩ := (intersectTailRect_mem_iff part c r₀ x y).mp hmem'
          have hmc := (Classical.choose (hc c)).mono r₀ hr₀ x y hm₀
          dsimp only [evalUnderPartition] at hmc ⊢
          rw [← overrideTail_extractTail (part.combine x y), htail]
          exact hmc
        covers := fun x y hf => by
          let c := extractTail (part.combine x y)
          have hfc : evalUnderPartition (fun z => f (overrideTail z c)) part x y = true := by
            dsimp only [evalUnderPartition] at hf ⊢
            rwa [overrideTail_extractTail]
          obtain ⟨r₀, hr₀, hmem₀⟩ := (Classical.choose (hc c)).covers x y hfc
          refine ⟨intersectTailRect part c r₀, List.mem_map.mpr ⟨(c, intersectTailRect part c r₀),
            List.mem_flatMap.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c),
              List.mem_map.mpr ⟨r₀, hr₀, rfl⟩⟩, rfl⟩, ?_⟩
          exact (intersectTailRect_mem_iff part c r₀ x y).mpr ⟨hmem₀, rfl⟩
        disjoint := fun i j hi hj hne x y him => by
          have hi' : i < taggedRects.length := by simpa using hi
          have hj' : j < taggedRects.length := by simpa using hj
          simp only [List.getElem_map] at him ⊢
          exact hdisj_tagged i j hi' hj' hne x y him
      }, ?_⟩
      dsimp only [MonoRectCover.size]
      rw [List.length_map]
      dsimp only [taggedRects]
      have hlen : ∀ (cs : List (Fin l → Bool)),
          (cs.flatMap fun c => (Classical.choose (hc c)).rects.map fun r =>
            (c, intersectTailRect part c r)).length ≤ cs.length * 2 ^ k := by
        intro cs
        induction cs with
        | nil => simp
        | cons c cs ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
            have hsz : (Classical.choose (hc c)).rects.length ≤ 2 ^ k := Classical.choose_spec (hc c)
            rw [Nat.add_mul, Nat.one_mul]
            omega
      have hcard : cList.length = 2 ^ l := by simp [cList, Finset.length_toList]
      calc (cList.flatMap fun c => (Classical.choose (hc c)).rects.map fun r =>
            (c, intersectTailRect part c r)).length
          ≤ cList.length * 2 ^ k := hlen cList
        _ = 2 ^ l * 2 ^ k := by rw [hcard]
        _ = 2 ^ (k + l) := by rw [Nat.pow_add, Nat.mul_comm])

/-- Characterization `u1Measure.cost f Π ≤ c ↔ HasU1Cost (evalUnderPartition f Π) c`. -/
theorem u1Measure_cost_le_iff {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) (c : Nat) :
    u1Measure.cost f part ≤ c ↔ HasU1Cost (evalUnderPartition f part) c := by
  dsimp only [u1Measure, FormalCommMeasure.ofPred, LowerBoundCommMeasure.ofPred]
  apply nat_find_le_iff
  rintro _ _ hle ⟨P, hsz⟩
  exact ⟨P, hsz.trans (Nat.pow_le_pow_right (by decide) hle)⟩

/-- Formal communication measure `U⁰` (unambiguous `0`-rectangle partition). -/
noncomputable def u0Measure : FormalCommMeasure :=
  FormalCommMeasure.ofPred
    (fun f k => HasU0Cost f k)
    (fun hle ⟨P, hsz⟩ => ⟨P, hsz.trans (Nat.pow_le_pow_right (by decide) hle)⟩)
    (fun f part => ⟨_, hasCC_to_hasU0 (evalUnderPartition_hasCCCost f part)⟩)
    (fun ϕX ϕY hrel _ h => hasU0Cost_pullback ϕX ϕY hrel h)
    (fun {n l} f part k hc => by
      rw [hasU0Cost_iff_hasU1Cost_neg]
      have h1 : ∀ c : Fin l → Bool,
          HasU1Cost (evalUnderPartition (fun x => !f (overrideTail x c)) part) k := fun c =>
        (hasU0Cost_iff_hasU1Cost_neg _ k).mp (hc c)
      exact (u1Measure_cost_le_iff (fun z => !f z) part (k + l)).mp (by
        obtain ⟨c₀, hc₀⟩ := u1Measure.reveal_le (fun z => !f z) part
        have hc₀_le : u1Measure.cost (fun x => !f (overrideTail x c₀)) part ≤ k :=
          (u1Measure_cost_le_iff _ part k).mpr (h1 c₀)
        omega))

/-- Characterization `u0Measure.cost f Π ≤ c ↔ HasU0Cost (evalUnderPartition f Π) c`. -/
theorem u0Measure_cost_le_iff {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) (c : Nat) :
    u0Measure.cost f part ≤ c ↔ HasU0Cost (evalUnderPartition f part) c := by
  dsimp only [u0Measure, FormalCommMeasure.ofPred, LowerBoundCommMeasure.ofPred]
  apply nat_find_le_iff
  rintro _ _ hle ⟨P, hsz⟩
  exact ⟨P, hsz.trans (Nat.pow_le_pow_right (by decide) hle)⟩

-- Helper equivalence indexing `Fin (2 ^ (k + l))` by `(Fin l → Bool) × Fin (2 ^ k)`.
private noncomputable def tailWitnessEquiv (k l : Nat) :
    Fin (2 ^ (k + l)) ≃ (Fin l → Bool) × Fin (2 ^ k) :=
  let hmul : 2 ^ (k + l) = Fintype.card (Fin l → Bool) * 2 ^ k := by
    simp [Nat.pow_add, Nat.mul_comm]
  (Fin.castOrderIso hmul).toEquiv.trans
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Fintype.equivFin (Fin l → Bool)).symm (Equiv.refl _)))

/-- Formal communication measure `US` (Knop Def. A.7). -/
noncomputable def usMeasure : FormalCommMeasure :=
  FormalCommMeasure.ofPred
    (fun f k => HasUSCost f k)
    (fun hle h => hasUSCost_mono hle h)
    (fun f part => ⟨_, hasU1Cost_to_hasUSCost (hasCC_to_hasU1 (evalUnderPartition_hasCCCost f part))⟩)
    (fun ϕX ϕY hrel _ h => hasUSCost_pullback ϕX ϕY hrel h)
    (fun {n l} f part k hc => by
      classical
      let e := tailWitnessEquiv k l
      let rects : Fin (2 ^ (k + l)) → BoolRect part.AliceInput part.BobInput := fun idx =>
        let p := e idx
        intersectTailRect part p.1 (Classical.choose (hc p.1) p.2)
      refine ⟨rects, fun x y => ?_⟩
      let c := extractTail (part.combine x y)
      have hfc : evalUnderPartition f part x y =
          evalUnderPartition (fun z => f (overrideTail z c)) part x y := by
        dsimp only [evalUnderPartition]; rw [overrideTail_extractTail]
      rw [hfc, Classical.choose_spec (hc c) x y]
      have hcard : (Finset.univ.filter fun idx : Fin (2 ^ (k + l)) => (rects idx).mem x y = true).card =
          (Finset.univ.filter fun w : Fin (2 ^ k) =>
            (Classical.choose (hc c) w).mem x y = true).card := by
        refine Finset.card_bij (fun idx _ => (e idx).2) ?_ ?_ ?_
        · intro idx hidx
          have hmem := (Finset.mem_filter.mp hidx).2
          dsimp only [rects] at hmem
          obtain ⟨hm₀, htail⟩ := (intersectTailRect_mem_iff part (e idx).1 _ x y).mp hmem
          have hce : (e idx).1 = c := htail.symm
          have hsub : ∀ c', (e idx).1 = c' →
              (Classical.choose (hc c') (e idx).2).mem x y = true := fun c' hc' => by
            cases hc'; exact hm₀
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub c hce⟩
        · intro i₁ hi₁ i₂ hi₂ h2
          have hmem₁ := (Finset.mem_filter.mp hi₁).2
          have hmem₂ := (Finset.mem_filter.mp hi₂).2
          have ht₁ := ((intersectTailRect_mem_iff part (e i₁).1 _ x y).mp hmem₁).2
          have ht₂ := ((intersectTailRect_mem_iff part (e i₂).1 _ x y).mp hmem₂).2
          exact e.injective (Prod.ext (ht₁.symm.trans ht₂) h2)
        · intro w hw
          refine ⟨e.symm (c, w), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), ?_⟩
          · dsimp only [rects]; rw [e.apply_symm_apply]
            exact (intersectTailRect_mem_iff part c _ x y).mpr ⟨(Finset.mem_filter.mp hw).2, rfl⟩
          · simp
      rw [hcard])

/-- Characterization `usMeasure.cost f Π ≤ c ↔ HasUSCost (evalUnderPartition f Π) c`. -/
theorem usMeasure_cost_le_iff {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) (c : Nat) :
    usMeasure.cost f part ≤ c ↔ HasUSCost (evalUnderPartition f part) c := by
  dsimp only [usMeasure, FormalCommMeasure.ofPred, LowerBoundCommMeasure.ofPred]
  exact nat_find_le_iff (fun hle h => hasUSCost_mono hle h) c

/-- Formal communication measure `⊕P` (Knop Def. A.8). -/
noncomputable def parityPMeasure : FormalCommMeasure :=
  FormalCommMeasure.ofPred
    (fun f k => HasParityPCost f k)
    (fun hle h => hasParityPCost_mono hle h)
    (fun f part => ⟨_, hasU1Cost_to_hasParityPCost (hasCC_to_hasU1 (evalUnderPartition_hasCCCost f part))⟩)
    (fun ϕX ϕY hrel _ h => hasParityPCost_pullback ϕX ϕY hrel h)
    (fun {n l} f part k hc => by
      classical
      let e := tailWitnessEquiv k l
      let rects : Fin (2 ^ (k + l)) → BoolRect part.AliceInput part.BobInput := fun idx =>
        let p := e idx
        intersectTailRect part p.1 (Classical.choose (hc p.1) p.2)
      refine ⟨rects, fun x y => ?_⟩
      let c := extractTail (part.combine x y)
      have hfc : evalUnderPartition f part x y =
          evalUnderPartition (fun z => f (overrideTail z c)) part x y := by
        dsimp only [evalUnderPartition]; rw [overrideTail_extractTail]
      rw [hfc, Classical.choose_spec (hc c) x y]
      have hcard : (Finset.univ.filter fun idx : Fin (2 ^ (k + l)) => (rects idx).mem x y = true).card =
          (Finset.univ.filter fun w : Fin (2 ^ k) =>
            (Classical.choose (hc c) w).mem x y = true).card := by
        refine Finset.card_bij (fun idx hidx => (e idx).2) ?_ ?_ ?_
        · intro idx hidx
          have hmem := (Finset.mem_filter.mp hidx).2
          dsimp only [rects] at hmem
          obtain ⟨hm₀, htail⟩ := (intersectTailRect_mem_iff part (e idx).1 _ x y).mp hmem
          have hce : (e idx).1 = c := htail.symm
          have hsub : ∀ c', (e idx).1 = c' →
              (Classical.choose (hc c') (e idx).2).mem x y = true := fun c' hc' => by
            cases hc'; exact hm₀
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub c hce⟩
        · intro i₁ hi₁ i₂ hi₂ h2
          have hmem₁ := (Finset.mem_filter.mp hi₁).2
          have hmem₂ := (Finset.mem_filter.mp hi₂).2
          have ht₁ := ((intersectTailRect_mem_iff part (e i₁).1 _ x y).mp hmem₁).2
          have ht₂ := ((intersectTailRect_mem_iff part (e i₂).1 _ x y).mp hmem₂).2
          exact e.injective (Prod.ext (ht₁.symm.trans ht₂) h2)
        · intro w hw
          refine ⟨e.symm (c, w), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), ?_⟩
          · dsimp only [rects]; rw [e.apply_symm_apply]
            exact (intersectTailRect_mem_iff part c _ x y).mpr ⟨(Finset.mem_filter.mp hw).2, rfl⟩
          · simp
      rw [hcard])

/-- Characterization `parityPMeasure.cost f Π ≤ c ↔ HasParityPCost (evalUnderPartition f Π) c`. -/
theorem parityPMeasure_cost_le_iff {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) (c : Nat) :
    parityPMeasure.cost f part ≤ c ↔ HasParityPCost (evalUnderPartition f part) c := by
  dsimp only [parityPMeasure, FormalCommMeasure.ofPred, LowerBoundCommMeasure.ofPred]
  exact nat_find_le_iff (fun hle h => hasParityPCost_mono hle h) c

/-- Formal communication measure `DP` (Knop Def. A.11). -/
noncomputable def dpMeasure : FormalCommMeasure :=
  FormalCommMeasure.ofPred
    (fun f k => HasDPCost f k)
    (fun hle h => hasDPCost_mono hle h)
    (fun f part => ⟨_, hasN1Cost_to_hasDPCost (hasU1_to_hasN1 (hasCC_to_hasU1 (evalUnderPartition_hasCCCost f part)))⟩)
    (fun ϕX ϕY hrel _ h => hasDPCost_pullback ϕX ϕY hrel h)
    (fun {n l} f part k hc => by
      classical
      let e := tailWitnessEquiv k l
      let R : Fin (2 ^ (k + l)) → BoolRect part.AliceInput part.BobInput := fun idx =>
        let p := e idx
        intersectTailRect part p.1 ((Classical.choose (hc p.1)) p.2)
      let T : Fin (2 ^ (k + l)) → BoolRect part.AliceInput part.BobInput := fun idx =>
        let p := e idx
        intersectTailRect part p.1 ((Classical.choose (Classical.choose_spec (hc p.1))) p.2)
      refine ⟨R, T, fun x y => ?_⟩
      let c := extractTail (part.combine x y)
      have hfc : evalUnderPartition f part x y =
          evalUnderPartition (fun z => f (overrideTail z c)) part x y := by
        dsimp only [evalUnderPartition]; rw [overrideTail_extractTail]
      rw [hfc, Classical.choose_spec (Classical.choose_spec (hc c)) x y]
      have hR : (∃ idx : Fin (2 ^ (k + l)), (R idx).mem x y = true) ↔
          ∃ w : Fin (2 ^ k), (Classical.choose (hc c) w).mem x y = true := by
        constructor
        · rintro ⟨idx, hidx⟩
          dsimp only [R] at hidx
          obtain ⟨hm₀, htail⟩ := (intersectTailRect_mem_iff part (e idx).1 _ x y).mp hidx
          have hce : (e idx).1 = c := htail.symm
          have hsub : ∀ c', (e idx).1 = c' →
              (Classical.choose (hc c') (e idx).2).mem x y = true := fun c' hc' => by
            cases hc'; exact hm₀
          exact ⟨(e idx).2, hsub c hce⟩
        · rintro ⟨w, hw⟩
          refine ⟨e.symm (c, w), ?_⟩
          dsimp only [R]; rw [e.apply_symm_apply]
          exact (intersectTailRect_mem_iff part c _ x y).mpr ⟨hw, rfl⟩
      have hT : (∃ idx : Fin (2 ^ (k + l)), (T idx).mem x y = true) ↔
          ∃ w : Fin (2 ^ k), (Classical.choose (Classical.choose_spec (hc c)) w).mem x y = true := by
        constructor
        · rintro ⟨idx, hidx⟩
          dsimp only [T] at hidx
          obtain ⟨hm₀, htail⟩ := (intersectTailRect_mem_iff part (e idx).1 _ x y).mp hidx
          have hce : (e idx).1 = c := htail.symm
          have hsub : ∀ c', (e idx).1 = c' →
              (Classical.choose (Classical.choose_spec (hc c')) (e idx).2).mem x y = true :=
            fun c' hc' => by cases hc'; exact hm₀
          exact ⟨(e idx).2, hsub c hce⟩
        · rintro ⟨w, hw⟩
          refine ⟨e.symm (c, w), ?_⟩
          dsimp only [T]; rw [e.apply_symm_apply]
          exact (intersectTailRect_mem_iff part c _ x y).mpr ⟨hw, rfl⟩
      rw [hR, hT])

/-- Characterization `dpMeasure.cost f Π ≤ c ↔ HasDPCost (evalUnderPartition f Π) c`. -/
theorem dpMeasure_cost_le_iff {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) (c : Nat) :
    dpMeasure.cost f part ≤ c ↔ HasDPCost (evalUnderPartition f part) c := by
  dsimp only [dpMeasure, FormalCommMeasure.ofPred, LowerBoundCommMeasure.ofPred]
  exact nat_find_le_iff (fun hle h => hasDPCost_mono hle h) c

/-- Formal communication measure `coDP` (`DP` on negated function). -/
noncomputable def coDPMeasure : FormalCommMeasure :=
  FormalCommMeasure.ofPred
    (fun f k => HasCoDPCost f k)
    (fun hle h => hasCoDPCost_mono hle h)
    (fun f part =>
      ⟨_, hasN0Cost_to_hasCoDPCost (hasU0_to_hasN0 (hasCC_to_hasU0 (evalUnderPartition_hasCCCost f part)))⟩)
    (fun ϕX ϕY hrel _ h => hasCoDPCost_pullback ϕX ϕY hrel h)
    (fun {n l} f part k hc => by
      have hres := (dpMeasure_cost_le_iff (fun z => !f z) part (k + l)).mp (by
        obtain ⟨c₀, hc₀⟩ := dpMeasure.reveal_le (fun z => !f z) part
        have hc₀_le : dpMeasure.cost (fun x => !f (overrideTail x c₀)) part ≤ k :=
          (dpMeasure_cost_le_iff _ part k).mpr (hc c₀)
        omega)
      exact hres)

/-- Characterization `coDPMeasure.cost f Π ≤ c ↔ HasCoDPCost (evalUnderPartition f Π) c`. -/
theorem coDPMeasure_cost_le_iff {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) (c : Nat) :
    coDPMeasure.cost f part ≤ c ↔ HasCoDPCost (evalUnderPartition f part) c := by
  dsimp only [coDPMeasure, FormalCommMeasure.ofPred, LowerBoundCommMeasure.ofPred]
  exact nat_find_le_iff (fun hle h => hasCoDPCost_mono hle h) c

/-- Formal communication measure `ZPP` (zero-error public-coin randomized). -/
noncomputable def zppMeasure : FormalCommMeasure :=
  FormalCommMeasure.ofPred
    (fun f c => HasZPPCost f c)
    (fun hle ⟨π, hcost, hsound, habort⟩ => ⟨π, hcost.trans hle, hsound, habort⟩)
    (fun f part => ⟨_, hasCC_to_hasZPP (evalUnderPartition_hasCCCost f part)⟩)
    (fun ϕX ϕY hrel _ h => hasZPPCost_pullback ϕX ϕY hrel h)
    (fun {n l} f part k hc => by
      classical
      let R_c : (Fin l → Bool) → Nat := fun c => (Classical.choose (hc c)).R
      have hR_c : ∀ c, 0 < R_c c := fun c => (Classical.choose (hc c)).hR
      have : ∀ c, Nonempty (Fin (R_c c)) := fun c => ⟨⟨0, hR_c c⟩⟩
      let Sample := (c : Fin l → Bool) → Fin (R_c c)
      let e := Fintype.equivFin Sample
      let Rtot := Fintype.card Sample
      have hRtot : 0 < Rtot := Fintype.card_pos
      let prot : Fin Rtot → DetCommProtocol part.AliceInput part.BobInput (Option Bool) := fun r =>
        exchangeTailProtocol part id id fun c => (Classical.choose (hc c)).prot ((e.symm r) c)
      refine ⟨{
        R := Rtot
        hR := hRtot
        prot := prot
        cost := k + l
        cost_le := fun r => by
          dsimp only [prot]
          rw [Nat.add_comm k l]
          exact exchangeTailProtocol_ccCost_le part id id _ k fun c =>
            ((Classical.choose (hc c)).cost_le _).trans (Classical.choose_spec (hc c)).1
      }, le_rfl, fun r x y b hb => ?_, fun x y => ?_⟩
      · let c := extractTail (part.combine x y)
        dsimp only [prot] at hb
        rw [exchangeTailProtocol_eval] at hb
        have hsound := (Classical.choose_spec (hc c)).2.1 ((e.symm r) c) x y b hb
        dsimp only [evalUnderPartition] at hsound ⊢
        simpa [c, overrideTail_extractTail] using hsound
      · let c := extractTail (part.combine x y)
        obtain ⟨K, _, hKcard, hKsum⟩ := pi_card_and_sum_at (fun c => Fin (R_c c)) c
        have hcnt : countFin (fun r => ((prot r).eval x y).isNone) =
            K * countFin (fun rc : Fin (R_c c) =>
              (((Classical.choose (hc c)).prot rc).eval x y).isNone) := by
          dsimp only [countFin]
          rw [Finset.card_filter, Finset.card_filter]
          have hsum_eq : (∑ r : Fin Rtot,
              if ((prot r).eval x y).isNone = true then 1 else 0) =
              ∑ s : Sample,
                if (((Classical.choose (hc c)).prot (s c)).eval x y).isNone = true then 1 else 0 := by
            refine Fintype.sum_equiv e.symm _ _ fun r => ?_
            dsimp only [prot]; rw [exchangeTailProtocol_eval]; rfl
          rw [hsum_eq]
          exact hKsum fun rc => if (((Classical.choose (hc c)).prot rc).eval x y).isNone = true then 1 else 0
        have habort := (Classical.choose_spec (hc c)).2.2 x y
        dsimp only
        rw [hcnt, show Rtot = K * R_c c from by simpa [Rtot, Sample] using hKcard]
        dsimp only [R_c] at habort ⊢
        nlinarith)

/-- Characterization `zppMeasure.cost f Π ≤ c ↔ HasZPPCost (evalUnderPartition f Π) c`. -/
theorem zppMeasure_cost_le_iff {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) (c : Nat) :
    zppMeasure.cost f part ≤ c ↔ HasZPPCost (evalUnderPartition f part) c := by
  dsimp only [zppMeasure, FormalCommMeasure.ofPred, LowerBoundCommMeasure.ofPred]
  apply nat_find_le_iff
  rintro _ _ hle ⟨π, hc, hs, ha⟩
  exact ⟨π, hc.trans hle, hs, ha⟩

/-- Formal communication measure `RP` (one-sided public-coin randomized). -/
noncomputable def rpMeasure : FormalCommMeasure :=
  FormalCommMeasure.ofPred
    (fun f c => HasRPCost f c)
    (fun hle ⟨π, hcost, h0, h1⟩ => ⟨π, hcost.trans hle, h0, h1⟩)
    (fun f part => ⟨_, hasZPP_to_hasRP (hasCC_to_hasZPP (evalUnderPartition_hasCCCost f part))⟩)
    (fun ϕX ϕY hrel _ h => hasRPCost_pullback ϕX ϕY hrel h)
    (fun {n l} f part k hc => by
      classical
      let R_c : (Fin l → Bool) → Nat := fun c => (Classical.choose (hc c)).R
      have hR_c : ∀ c, 0 < R_c c := fun c => (Classical.choose (hc c)).hR
      have : ∀ c, Nonempty (Fin (R_c c)) := fun c => ⟨⟨0, hR_c c⟩⟩
      let Sample := (c : Fin l → Bool) → Fin (R_c c)
      let e := Fintype.equivFin Sample
      let Rtot := Fintype.card Sample
      let prot : Fin Rtot → DetCommProtocol part.AliceInput part.BobInput Bool := fun r =>
        exchangeTailProtocol part id id fun c => (Classical.choose (hc c)).prot ((e.symm r) c)
      refine ⟨{
        R := Rtot
        hR := Fintype.card_pos
        prot := prot
        cost := k + l
        cost_le := fun r => by
          dsimp only [prot]; rw [Nat.add_comm k l]
          exact exchangeTailProtocol_ccCost_le part id id _ k fun c =>
            ((Classical.choose (hc c)).cost_le _).trans (Classical.choose_spec (hc c)).1
      }, le_rfl, fun x y hf r => ?_, fun x y ht => ?_⟩
      · let c := extractTail (part.combine x y)
        dsimp only [prot]; rw [exchangeTailProtocol_eval]
        have hfc : evalUnderPartition (fun z => f (overrideTail z c)) part x y = false := by
          dsimp only [evalUnderPartition] at hf ⊢; rwa [overrideTail_extractTail]
        exact (Classical.choose_spec (hc c)).2.1 x y hfc ((e.symm r) c)
      · let c := extractTail (part.combine x y)
        obtain ⟨K, _, hKcard, hKsum⟩ := pi_card_and_sum_at (fun c => Fin (R_c c)) c
        have hcnt : countFin (fun r => (prot r).eval x y) =
            K * countFin (fun rc : Fin (R_c c) => ((Classical.choose (hc c)).prot rc).eval x y) := by
          dsimp only [countFin]
          rw [Finset.card_filter, Finset.card_filter]
          have hsum_eq : (∑ r : Fin Rtot, if (prot r).eval x y = true then 1 else 0) =
              ∑ s : Sample, if ((Classical.choose (hc c)).prot (s c)).eval x y = true then 1 else 0 := by
            refine Fintype.sum_equiv e.symm _ _ fun r => ?_
            dsimp only [prot]; rw [exchangeTailProtocol_eval]; rfl
          rw [hsum_eq]
          exact hKsum fun rc => if ((Classical.choose (hc c)).prot rc).eval x y = true then 1 else 0
        have hfc : evalUnderPartition (fun z => f (overrideTail z c)) part x y = true := by
          dsimp only [evalUnderPartition] at ht ⊢; rwa [overrideTail_extractTail]
        have hacc := (Classical.choose_spec (hc c)).2.2 x y hfc
        dsimp only
        rw [hcnt, show Rtot = K * R_c c from by simpa [Rtot, Sample] using hKcard]
        dsimp only [R_c] at hacc ⊢
        nlinarith)

/-- Characterization `rpMeasure.cost f Π ≤ c ↔ HasRPCost (evalUnderPartition f Π) c`. -/
theorem rpMeasure_cost_le_iff {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) (c : Nat) :
    rpMeasure.cost f part ≤ c ↔ HasRPCost (evalUnderPartition f part) c := by
  dsimp only [rpMeasure, FormalCommMeasure.ofPred, LowerBoundCommMeasure.ofPred]
  apply nat_find_le_iff
  rintro _ _ hle ⟨π, hc, h0, h1⟩
  exact ⟨π, hc.trans hle, h0, h1⟩

/-- Formal communication measure `coRP` (co-one-sided public-coin randomized). -/
noncomputable def corpMeasure : FormalCommMeasure :=
  FormalCommMeasure.ofPred
    (fun f c => HasCoRPCost f c)
    (fun hle ⟨π, hcost, h1, h0⟩ => ⟨π, hcost.trans hle, h1, h0⟩)
    (fun f part => ⟨_, hasZPP_to_hasCoRP (hasCC_to_hasZPP (evalUnderPartition_hasCCCost f part))⟩)
    (fun ϕX ϕY hrel _ h => hasCoRPCost_pullback ϕX ϕY hrel h)
    (fun {n l} f part k hc => by
      classical
      let R_c : (Fin l → Bool) → Nat := fun c => (Classical.choose (hc c)).R
      have hR_c : ∀ c, 0 < R_c c := fun c => (Classical.choose (hc c)).hR
      have : ∀ c, Nonempty (Fin (R_c c)) := fun c => ⟨⟨0, hR_c c⟩⟩
      let Sample := (c : Fin l → Bool) → Fin (R_c c)
      let e := Fintype.equivFin Sample
      let Rtot := Fintype.card Sample
      let prot : Fin Rtot → DetCommProtocol part.AliceInput part.BobInput Bool := fun r =>
        exchangeTailProtocol part id id fun c => (Classical.choose (hc c)).prot ((e.symm r) c)
      refine ⟨{
        R := Rtot
        hR := Fintype.card_pos
        prot := prot
        cost := k + l
        cost_le := fun r => by
          dsimp only [prot]; rw [Nat.add_comm k l]
          exact exchangeTailProtocol_ccCost_le part id id _ k fun c =>
            ((Classical.choose (hc c)).cost_le _).trans (Classical.choose_spec (hc c)).1
      }, le_rfl, fun x y ht r => ?_, fun x y hf => ?_⟩
      · let c := extractTail (part.combine x y)
        dsimp only [prot]; rw [exchangeTailProtocol_eval]
        have hfc : evalUnderPartition (fun z => f (overrideTail z c)) part x y = true := by
          dsimp only [evalUnderPartition] at ht ⊢; rwa [overrideTail_extractTail]
        exact (Classical.choose_spec (hc c)).2.1 x y hfc ((e.symm r) c)
      · let c := extractTail (part.combine x y)
        obtain ⟨K, _, hKcard, hKsum⟩ := pi_card_and_sum_at (fun c => Fin (R_c c)) c
        have hcnt : countFin (fun r => (prot r).eval x y) =
            K * countFin (fun rc : Fin (R_c c) => ((Classical.choose (hc c)).prot rc).eval x y) := by
          dsimp only [countFin]
          rw [Finset.card_filter, Finset.card_filter]
          have hsum_eq : (∑ r : Fin Rtot, if (prot r).eval x y = true then 1 else 0) =
              ∑ s : Sample, if ((Classical.choose (hc c)).prot (s c)).eval x y = true then 1 else 0 := by
            refine Fintype.sum_equiv e.symm _ _ fun r => ?_
            dsimp only [prot]; rw [exchangeTailProtocol_eval]; rfl
          rw [hsum_eq]
          exact hKsum fun rc => if ((Classical.choose (hc c)).prot rc).eval x y = true then 1 else 0
        have hfc : evalUnderPartition (fun z => f (overrideTail z c)) part x y = false := by
          dsimp only [evalUnderPartition] at hf ⊢; rwa [overrideTail_extractTail]
        have hacc := (Classical.choose_spec (hc c)).2.2 x y hfc
        dsimp only
        rw [hcnt, show Rtot = K * R_c c from by simpa [Rtot, Sample] using hKcard]
        dsimp only [R_c] at hacc ⊢
        nlinarith)

/-- Characterization `corpMeasure.cost f Π ≤ c ↔ HasCoRPCost (evalUnderPartition f Π) c`. -/
theorem corpMeasure_cost_le_iff {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) (c : Nat) :
    corpMeasure.cost f part ≤ c ↔ HasCoRPCost (evalUnderPartition f part) c := by
  dsimp only [corpMeasure, FormalCommMeasure.ofPred, LowerBoundCommMeasure.ofPred]
  apply nat_find_le_iff
  rintro _ _ hle ⟨π, hc, h1, h0⟩
  exact ⟨π, hc.trans hle, h1, h0⟩

/-- Formal communication measure `BPP` (two-sided public-coin randomized). -/
noncomputable def bppMeasure : FormalCommMeasure :=
  FormalCommMeasure.ofPred
    (fun f c => HasBPPCost f c)
    (fun hle ⟨π, hcost, herr⟩ => ⟨π, hcost.trans hle, herr⟩)
    (fun f part => ⟨_, hasRP_to_hasBPP (hasZPP_to_hasRP (hasCC_to_hasZPP
      (evalUnderPartition_hasCCCost f part)))⟩)
    (fun ϕX ϕY hrel _ h => hasBPPCost_pullback ϕX ϕY hrel h)
    (fun {n l} f part k hc => by
      classical
      let R_c : (Fin l → Bool) → Nat := fun c => (Classical.choose (hc c)).R
      have hR_c : ∀ c, 0 < R_c c := fun c => (Classical.choose (hc c)).hR
      have : ∀ c, Nonempty (Fin (R_c c)) := fun c => ⟨⟨0, hR_c c⟩⟩
      let Sample := (c : Fin l → Bool) → Fin (R_c c)
      let e := Fintype.equivFin Sample
      let Rtot := Fintype.card Sample
      let prot : Fin Rtot → DetCommProtocol part.AliceInput part.BobInput Bool := fun r =>
        exchangeTailProtocol part id id fun c => (Classical.choose (hc c)).prot ((e.symm r) c)
      refine ⟨{
        R := Rtot
        hR := Fintype.card_pos
        prot := prot
        cost := k + l
        cost_le := fun r => by
          dsimp only [prot]; rw [Nat.add_comm k l]
          exact exchangeTailProtocol_ccCost_le part id id _ k fun c =>
            ((Classical.choose (hc c)).cost_le _).trans (Classical.choose_spec (hc c)).1
      }, le_rfl, fun x y => ?_⟩
      let c := extractTail (part.combine x y)
      obtain ⟨K, _, hKcard, hKsum⟩ := pi_card_and_sum_at (fun c => Fin (R_c c)) c
      have hcnt : countFin (fun r => (prot r).eval x y != evalUnderPartition f part x y) =
          K * countFin (fun rc : Fin (R_c c) =>
            ((Classical.choose (hc c)).prot rc).eval x y !=
              evalUnderPartition (fun z => f (overrideTail z c)) part x y) := by
        have hfc : evalUnderPartition f part x y =
            evalUnderPartition (fun z => f (overrideTail z c)) part x y := by
          dsimp only [evalUnderPartition]; rw [overrideTail_extractTail]
        dsimp only [countFin]
        rw [Finset.card_filter, Finset.card_filter]
        have hsum_eq : (∑ r : Fin Rtot,
            if ((prot r).eval x y != evalUnderPartition f part x y) = true then 1 else 0) =
            ∑ s : Sample, if (((Classical.choose (hc c)).prot (s c)).eval x y !=
                evalUnderPartition (fun z => f (overrideTail z c)) part x y) = true then 1 else 0 := by
          refine Fintype.sum_equiv e.symm _ _ fun r => ?_
          dsimp only [prot]; rw [exchangeTailProtocol_eval, hfc]; rfl
        rw [hsum_eq]
        exact hKsum fun rc => if (((Classical.choose (hc c)).prot rc).eval x y !=
            evalUnderPartition (fun z => f (overrideTail z c)) part x y) = true then 1 else 0
      have herr := (Classical.choose_spec (hc c)).2 x y
      dsimp only
      rw [hcnt, show Rtot = K * R_c c from by simpa [Rtot, Sample] using hKcard]
      dsimp only [R_c] at herr ⊢
      nlinarith)

/-- Characterization `bppMeasure.cost f Π ≤ c ↔ HasBPPCost (evalUnderPartition f Π) c`. -/
theorem bppMeasure_cost_le_iff {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) (c : Nat) :
    bppMeasure.cost f part ≤ c ↔ HasBPPCost (evalUnderPartition f part) c := by
  dsimp only [bppMeasure, FormalCommMeasure.ofPred, LowerBoundCommMeasure.ofPred]
  apply nat_find_le_iff
  rintro _ _ hle ⟨π, hc, herr⟩
  exact ⟨π, hc.trans hle, herr⟩

/-- Formal communication measure `MA` (max-bounded `HasMAMaxCost f K = HasMACost f K K`). -/
noncomputable def maMeasure : FormalCommMeasure :=
  FormalCommMeasure.ofPred
    (fun f K => HasMAMaxCost f K)
    (fun hle h => hasMACost_mono hle hle h)
    (fun f part => ⟨_, hasMACost_mono (Nat.zero_le _) le_rfl (hasBPP_to_hasMA
      (hasRP_to_hasBPP (hasZPP_to_hasRP (hasCC_to_hasZPP (evalUnderPartition_hasCCCost f part)))))⟩)
    (fun ϕX ϕY hrel _ h => hasMACost_pullback ϕX ϕY hrel h)
    (fun {n l} f part k hc => by
      classical
      let R_c : (Fin l → Bool) → Nat := fun c => Classical.choose (hc c)
      have hR_c : ∀ c, 0 < R_c c := fun c => Classical.choose (Classical.choose_spec (hc c))
      have : ∀ c, Nonempty (Fin (R_c c)) := fun c => ⟨⟨0, hR_c c⟩⟩
      let Sample := (c : Fin l → Bool) → Fin (R_c c)
      let e := Fintype.equivFin Sample
      let Rtot := Fintype.card Sample
      let prot_c (c : Fin l → Bool) :=
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hc c)))
      let prot : Fin (2 ^ (k + l)) → Fin Rtot → DetCommProtocol part.AliceInput part.BobInput Bool :=
        fun w r => exchangeTailProtocol part id id fun c =>
          prot_c c (projTwoPow (Nat.le_add_right k l) w) ((e.symm r) c)
      refine ⟨Rtot, Fintype.card_pos, prot, fun w r => ?_, fun x y ht => ?_, fun x y hf w => ?_⟩
      · dsimp only [prot]
        refine (exchangeTailProtocol_ccCost_le part id id _ k fun c =>
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc c)))).1 _ _).trans_eq
          (Nat.add_comm l k)
      · let c := extractTail (part.combine x y)
        have hfc : evalUnderPartition (fun z => f (overrideTail z c)) part x y = true := by
          dsimp only [evalUnderPartition] at ht ⊢; rwa [overrideTail_extractTail]
        obtain ⟨w₀, hw₀⟩ :=
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc c)))).2.1 x y hfc
        have hw₀_lt : w₀.val < 2 ^ (k + l) :=
          Nat.lt_of_lt_of_le w₀.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k l))
        refine ⟨⟨w₀.val, hw₀_lt⟩, ?_⟩
        obtain ⟨K, _, hKcard, hKsum⟩ := pi_card_and_sum_at (fun c => Fin (R_c c)) c
        have hcnt : countFin (fun r => (prot ⟨w₀.val, hw₀_lt⟩ r).eval x y) =
            K * countFin (fun rc : Fin (R_c c) => (prot_c c w₀ rc).eval x y) := by
          dsimp only [countFin]
          rw [Finset.card_filter, Finset.card_filter]
          have hsum_eq : (∑ r : Fin Rtot, if (prot ⟨w₀.val, hw₀_lt⟩ r).eval x y = true then 1 else 0) =
              ∑ s : Sample, if (prot_c c w₀ (s c)).eval x y = true then 1 else 0 := by
            refine Fintype.sum_equiv e.symm _ _ fun r => ?_
            dsimp only [prot]; rw [exchangeTailProtocol_eval, projTwoPow_cast]; rfl
          rw [hsum_eq]
          exact hKsum fun rc => if (prot_c c w₀ rc).eval x y = true then 1 else 0
        rw [hcnt, show Rtot = K * R_c c from by simpa [Rtot, Sample] using hKcard]
        dsimp only [R_c, prot_c] at hw₀ ⊢
        nlinarith
      · let c := extractTail (part.combine x y)
        have hfc : evalUnderPartition (fun z => f (overrideTail z c)) part x y = false := by
          dsimp only [evalUnderPartition] at hf ⊢; rwa [overrideTail_extractTail]
        have herr := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc c)))).2.2
          x y hfc (projTwoPow (Nat.le_add_right k l) w)
        obtain ⟨K, _, hKcard, hKsum⟩ := pi_card_and_sum_at (fun c => Fin (R_c c)) c
        have hcnt : countFin (fun r => (prot w r).eval x y) =
            K * countFin (fun rc : Fin (R_c c) =>
              (prot_c c (projTwoPow (Nat.le_add_right k l) w) rc).eval x y) := by
          dsimp only [countFin]
          rw [Finset.card_filter, Finset.card_filter]
          have hsum_eq : (∑ r : Fin Rtot, if (prot w r).eval x y = true then 1 else 0) =
              ∑ s : Sample, if (prot_c c (projTwoPow (Nat.le_add_right k l) w) (s c)).eval x y = true
                then 1 else 0 := by
            refine Fintype.sum_equiv e.symm _ _ fun r => ?_
            dsimp only [prot]; rw [exchangeTailProtocol_eval]; rfl
          rw [hsum_eq]
          exact hKsum fun rc =>
            if (prot_c c (projTwoPow (Nat.le_add_right k l) w) rc).eval x y = true then 1 else 0
        rw [hcnt, show Rtot = K * R_c c from by simpa [Rtot, Sample] using hKcard]
        dsimp only [R_c, prot_c] at herr ⊢
        nlinarith)

/-- Characterization `maMeasure.cost f Π ≤ K ↔ HasMAMaxCost (evalUnderPartition f Π) K`. -/
theorem maMeasure_cost_le_iff {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) (K : Nat) :
    maMeasure.cost f part ≤ K ↔ HasMAMaxCost (evalUnderPartition f part) K := by
  dsimp only [maMeasure, FormalCommMeasure.ofPred, LowerBoundCommMeasure.ofPred]
  exact nat_find_le_iff (fun hle h => hasMACost_mono hle hle h) K

/-- Formal communication measure `AM` (max-bounded `HasAMMaxCost f K = HasAMCost f K K`). -/
noncomputable def amMeasure : FormalCommMeasure :=
  FormalCommMeasure.ofPred
    (fun f K => HasAMMaxCost f K)
    (fun hle h => hasAMCost_mono hle hle h)
    (fun {n} f part => ⟨12 * (0 + 2) * (2 * n),
      hasAMCost_mono (Nat.zero_le (12 * (0 + 2) * (2 * n))) le_rfl
        (hasMA_to_hasAM (hasBPP_to_hasMA (hasRP_to_hasBPP (hasZPP_to_hasRP
          (hasCC_to_hasZPP (evalUnderPartition_hasCCCost f part))))))⟩)
    (fun ϕX ϕY hrel _ h => hasAMCost_pullback ϕX ϕY hrel h)
    (fun {n l} f part k hc => by
      classical
      let R_c : (Fin l → Bool) → Nat := fun c => Classical.choose (hc c)
      have hR_c : ∀ c, 0 < R_c c := fun c => Classical.choose (Classical.choose_spec (hc c))
      have : ∀ c, Nonempty (Fin (R_c c)) := fun c => ⟨⟨0, hR_c c⟩⟩
      let Sample := (c : Fin l → Bool) → Fin (R_c c)
      let e := Fintype.equivFin Sample
      let Rtot := Fintype.card Sample
      let prot_c (c : Fin l → Bool) :=
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hc c)))
      let prot : Fin Rtot → Fin (2 ^ (k + l)) → DetCommProtocol part.AliceInput part.BobInput Bool :=
        fun r w => exchangeTailProtocol part id id fun c =>
          prot_c c ((e.symm r) c) (projTwoPow (Nat.le_add_right k l) w)
      have hex_iff : ∀ r x y,
          (∃ w : Fin (2 ^ (k + l)), (prot r w).eval x y = true) ↔
          (∃ w₀ : Fin (2 ^ k),
            (prot_c (extractTail (part.combine x y))
              ((e.symm r) (extractTail (part.combine x y))) w₀).eval x y = true) := by
        intro r x y
        let c := extractTail (part.combine x y)
        constructor
        · rintro ⟨w, hw⟩
          dsimp only [prot] at hw
          rw [exchangeTailProtocol_eval] at hw
          exact ⟨projTwoPow (Nat.le_add_right k l) w, hw⟩
        · rintro ⟨w₀, hw₀⟩
          refine ⟨⟨w₀.val, Nat.lt_of_lt_of_le w₀.isLt
            (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k l))⟩, ?_⟩
          dsimp only [prot]; rw [exchangeTailProtocol_eval, projTwoPow_cast]
          exact hw₀
      refine ⟨Rtot, Fintype.card_pos, prot, fun r w => ?_, fun x y ht => ?_, fun x y hf => ?_⟩
      · dsimp only [prot]
        refine (exchangeTailProtocol_ccCost_le part id id _ k fun c =>
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc c)))).1 _ _).trans_eq
          (Nat.add_comm l k)
      · let c := extractTail (part.combine x y)
        have hfc : evalUnderPartition (fun z => f (overrideTail z c)) part x y = true := by
          dsimp only [evalUnderPartition] at ht ⊢; rwa [overrideTail_extractTail]
        have h1 := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc c)))).2.1 x y hfc
        obtain ⟨K, _, hKcard, hKsum⟩ := pi_card_and_sum_at (fun c => Fin (R_c c)) c
        have hcnt : countFin (fun r => decide (∃ w : Fin (2 ^ (k + l)), (prot r w).eval x y = true)) =
            K * countFin (fun rc : Fin (R_c c) =>
              decide (∃ w₀ : Fin (2 ^ k), (prot_c c rc w₀).eval x y = true)) := by
          dsimp only [countFin]
          rw [Finset.card_filter, Finset.card_filter]
          have hsum_eq : (∑ r : Fin Rtot,
              if decide (∃ w : Fin (2 ^ (k + l)), (prot r w).eval x y = true) = true then 1 else 0) =
              ∑ s : Sample, if decide (∃ w₀ : Fin (2 ^ k),
                  (prot_c c (s c) w₀).eval x y = true) = true then 1 else 0 := by
            refine Fintype.sum_equiv e.symm _ _ fun r => ?_
            simp only [hex_iff r x y, c]
          rw [hsum_eq]
          exact hKsum fun rc => if decide (∃ w₀ : Fin (2 ^ k),
            (prot_c c rc w₀).eval x y = true) = true then 1 else 0
        rw [hcnt, show Rtot = K * R_c c from by simpa [Rtot, Sample] using hKcard]
        dsimp only [R_c, prot_c] at h1 ⊢
        nlinarith
      · let c := extractTail (part.combine x y)
        have hfc : evalUnderPartition (fun z => f (overrideTail z c)) part x y = false := by
          dsimp only [evalUnderPartition] at hf ⊢; rwa [overrideTail_extractTail]
        have h0 := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc c)))).2.2 x y hfc
        obtain ⟨K, _, hKcard, hKsum⟩ := pi_card_and_sum_at (fun c => Fin (R_c c)) c
        have hcnt : countFin (fun r => decide (∃ w : Fin (2 ^ (k + l)), (prot r w).eval x y = true)) =
            K * countFin (fun rc : Fin (R_c c) =>
              decide (∃ w₀ : Fin (2 ^ k), (prot_c c rc w₀).eval x y = true)) := by
          dsimp only [countFin]
          rw [Finset.card_filter, Finset.card_filter]
          have hsum_eq : (∑ r : Fin Rtot,
              if decide (∃ w : Fin (2 ^ (k + l)), (prot r w).eval x y = true) = true then 1 else 0) =
              ∑ s : Sample, if decide (∃ w₀ : Fin (2 ^ k),
                  (prot_c c (s c) w₀).eval x y = true) = true then 1 else 0 := by
            refine Fintype.sum_equiv e.symm _ _ fun r => ?_
            simp only [hex_iff r x y, c]
          rw [hsum_eq]
          exact hKsum fun rc => if decide (∃ w₀ : Fin (2 ^ k),
            (prot_c c rc w₀).eval x y = true) = true then 1 else 0
        rw [hcnt, show Rtot = K * R_c c from by simpa [Rtot, Sample] using hKcard]
        dsimp only [R_c, prot_c] at h0 ⊢
        nlinarith)

/-- Characterization `amMeasure.cost f Π ≤ K ↔ HasAMMaxCost (evalUnderPartition f Π) K`. -/
theorem amMeasure_cost_le_iff {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) (K : Nat) :
    amMeasure.cost f part ≤ K ↔ HasAMMaxCost (evalUnderPartition f part) K := by
  dsimp only [amMeasure, FormalCommMeasure.ofPred, LowerBoundCommMeasure.ofPred]
  exact nat_find_le_iff (fun hle h => hasAMCost_mono hle hle h) K

/-- Formal communication measure `Σ₂` (max-bounded `HasSigma2MaxCost f K`). -/
noncomputable def sigma2Measure : FormalCommMeasure :=
  FormalCommMeasure.ofPred
    (fun f K => HasSigma2MaxCost f K)
    (fun hle h => hasSigma2Cost_mono hle hle hle h)
    (fun f part => ⟨max _ 2, hasSigma2Cost_mono (Nat.le_max_left _ 2) (Nat.zero_le _)
      (Nat.le_max_right _ 2) (hasN1_to_hasSigma2 (hasU1_to_hasN1 (hasCC_to_hasU1
        (evalUnderPartition_hasCCCost f part))))⟩)
    (fun ϕX ϕY hrel _ h => hasSigma2Cost_pullback ϕX ϕY hrel h)
    (fun {n l} f part k hc => by
      classical
      let prot : Fin (2 ^ (k + l)) → Fin (2 ^ (k + l)) →
          DetCommProtocol part.AliceInput part.BobInput Bool := fun u v =>
        exchangeTailProtocol part id id fun c =>
          (Classical.choose (hc c)) (projTwoPow (Nat.le_add_right k l) u)
            (projTwoPow (Nat.le_add_right k l) v)
      refine ⟨prot, fun u v => ?_, fun x y => ?_⟩
      · dsimp only [prot]
        refine (exchangeTailProtocol_ccCost_le part id id _ k fun c =>
          (Classical.choose_spec (hc c)).1 _ _).trans_eq (Nat.add_comm l k)
      · let c := extractTail (part.combine x y)
        have hfc : evalUnderPartition f part x y =
            evalUnderPartition (fun z => f (overrideTail z c)) part x y := by
          dsimp only [evalUnderPartition]; rw [overrideTail_extractTail]
        rw [hfc, (Classical.choose_spec (hc c)).2 x y]
        constructor
        · rintro ⟨u₀, hu₀⟩
          refine ⟨⟨u₀.val, Nat.lt_of_lt_of_le u₀.isLt
            (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k l))⟩, fun v => ?_⟩
          dsimp only [prot]; rw [exchangeTailProtocol_eval, projTwoPow_cast]
          exact hu₀ (projTwoPow (Nat.le_add_right k l) v)
        · rintro ⟨u, hu⟩
          refine ⟨projTwoPow (Nat.le_add_right k l) u, fun v₀ => ?_⟩
          have hv := hu ⟨v₀.val, Nat.lt_of_lt_of_le v₀.isLt
            (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k l))⟩
          dsimp only [prot] at hv
          rw [exchangeTailProtocol_eval, projTwoPow_cast] at hv
          exact hv)

/-- Characterization `sigma2Measure.cost f Π ≤ K ↔ HasSigma2MaxCost (evalUnderPartition f Π) K`. -/
theorem sigma2Measure_cost_le_iff {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) (K : Nat) :
    sigma2Measure.cost f part ≤ K ↔ HasSigma2MaxCost (evalUnderPartition f part) K := by
  dsimp only [sigma2Measure, FormalCommMeasure.ofPred, LowerBoundCommMeasure.ofPred]
  exact nat_find_le_iff (fun hle h => hasSigma2Cost_mono hle hle hle h) K

/-- Formal communication measure `Π₂` (max-bounded `HasPi2MaxCost f K`). -/
noncomputable def pi2Measure : FormalCommMeasure :=
  FormalCommMeasure.ofPred
    (fun f K => HasPi2MaxCost f K)
    (fun hle h => hasPi2Cost_mono hle hle hle h)
    (fun f part => ⟨max _ 2, hasPi2Cost_mono (Nat.le_max_left _ 2) (Nat.zero_le _)
      (Nat.le_max_right _ 2) (hasN0_to_hasPi2 (hasU0_to_hasN0 (hasCC_to_hasU0
        (evalUnderPartition_hasCCCost f part))))⟩)
    (fun ϕX ϕY hrel _ h => hasPi2Cost_pullback ϕX ϕY hrel h)
    (fun {n l} f part k hc => by
      classical
      let prot : Fin (2 ^ (k + l)) → Fin (2 ^ (k + l)) →
          DetCommProtocol part.AliceInput part.BobInput Bool := fun u v =>
        exchangeTailProtocol part id id fun c =>
          (Classical.choose (hc c)) (projTwoPow (Nat.le_add_right k l) u)
            (projTwoPow (Nat.le_add_right k l) v)
      refine ⟨prot, fun u v => ?_, fun x y => ?_⟩
      · dsimp only [prot]
        refine (exchangeTailProtocol_ccCost_le part id id _ k fun c =>
          (Classical.choose_spec (hc c)).1 _ _).trans_eq (Nat.add_comm l k)
      · let c := extractTail (part.combine x y)
        have hfc : evalUnderPartition f part x y =
            evalUnderPartition (fun z => f (overrideTail z c)) part x y := by
          dsimp only [evalUnderPartition]; rw [overrideTail_extractTail]
        rw [hfc, (Classical.choose_spec (hc c)).2 x y]
        constructor
        · intro hall u
          obtain ⟨v₀, hv₀⟩ := hall (projTwoPow (Nat.le_add_right k l) u)
          refine ⟨⟨v₀.val, Nat.lt_of_lt_of_le v₀.isLt
            (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k l))⟩, ?_⟩
          dsimp only [prot]; rw [exchangeTailProtocol_eval, projTwoPow_cast]
          exact hv₀
        · intro hall u₀
          obtain ⟨v, hv⟩ := hall ⟨u₀.val, Nat.lt_of_lt_of_le u₀.isLt
            (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k l))⟩
          dsimp only [prot] at hv
          rw [exchangeTailProtocol_eval, projTwoPow_cast] at hv
          exact ⟨projTwoPow (Nat.le_add_right k l) v, hv⟩)

/-- Characterization `pi2Measure.cost f Π ≤ K ↔ HasPi2MaxCost (evalUnderPartition f Π) K`. -/
theorem pi2Measure_cost_le_iff {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) (K : Nat) :
    pi2Measure.cost f part ≤ K ↔ HasPi2MaxCost (evalUnderPartition f part) K := by
  dsimp only [pi2Measure, FormalCommMeasure.ofPred, LowerBoundCommMeasure.ofPred]
  exact nat_find_le_iff (fun hle h => hasPi2Cost_mono hle hle hle h) K

/-- Formal communication measure `UPP` (private-coin unbounded-error, Knop Def. A.27). -/
noncomputable def uppMeasure : FormalCommMeasure :=
  FormalCommMeasure.ofPred
    (fun f c => HasUPPCost f c)
    (fun hle h => hasUPPCost_mono hle h)
    (fun f part => ⟨_, evalUnderPartition_hasUPPCost f part⟩)
    (fun ϕX ϕY hrel _ h => hasUPPCost_pullback ϕX ϕY hrel h)
    (fun {n l} f part k hc => by
      classical
      let P_c : (Fin l → Bool) → PrivRandProtocol part.AliceInput part.BobInput Bool := fun c =>
        Classical.choose (hc c)
      let SeedA := (c : Fin l → Bool) → (P_c c).SeedA
      let SeedB := (c : Fin l → Bool) → (P_c c).SeedB
      let run : DetCommProtocol (part.AliceInput × SeedA) (part.BobInput × SeedB) Bool :=
        exchangeTailProtocol part Prod.fst Prod.fst fun c =>
          detCommPullback (Prod.map id (fun sa : SeedA => sa c))
            (Prod.map id (fun sb : SeedB => sb c)) (P_c c).run
      refine ⟨{
        SeedA := SeedA
        SeedB := SeedB
        run := run
      }, fun x y => ?_, ?_⟩
      · let c := extractTail (part.combine x y)
        have hfc : evalUnderPartition f part x y =
            evalUnderPartition (fun z => f (overrideTail z c)) part x y := by
          dsimp only [evalUnderPartition]; rw [overrideTail_extractTail]
        obtain ⟨K, hKpos, hKcard, hKsum⟩ :=
          pi_double_sum_at (fun c => (P_c c).SeedA) (fun c => (P_c c).SeedB) c
        have hev : ∀ (sa : SeedA) (sb : SeedB),
            run.eval (x, sa) (y, sb) = (P_c c).run.eval (x, sa c) (y, sb c) := by
          intro sa sb
          dsimp only [run]
          rw [exchangeTailProtocol_eval, detCommPullback_eval]
          rfl
        have hsum_eq :
            (∑ sa : SeedA, ∑ sb : SeedB,
              if run.eval (x, sa) (y, sb) = evalUnderPartition f part x y then (1 : ℝ) else 0) =
            (K : ℝ) * ∑ a : (P_c c).SeedA, ∑ b : (P_c c).SeedB,
              if (P_c c).run.eval (x, a) (y, b) =
                evalUnderPartition (fun z => f (overrideTail z c)) part x y then (1 : ℝ) else 0 := by
          simp_rw [hev, hfc]
          exact hKsum fun a b =>
            if (P_c c).run.eval (x, a) (y, b) =
              evalUnderPartition (fun z => f (overrideTail z c)) part x y then (1 : ℝ) else 0
        have hbase := (Classical.choose_spec (hc c)).1 x y
        rw [hKcard, hsum_eq]
        have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
        dsimp only [P_c] at hbase ⊢
        push_cast at hbase ⊢
        nlinarith
      · dsimp only [PrivRandProtocol.cost, run]
        refine (exchangeTailProtocol_ccCost_le part Prod.fst Prod.fst _ k fun c => ?_).trans_eq
          (Nat.add_comm l k)
        rw [detCommPullback_ccCost]
        exact (Classical.choose_spec (hc c)).2)

/-- Characterization `uppMeasure.cost f Π ≤ c ↔ HasUPPCost (evalUnderPartition f Π) c`. -/
theorem uppMeasure_cost_le_iff {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) (c : Nat) :
    uppMeasure.cost f part ≤ c ↔ HasUPPCost (evalUnderPartition f part) c := by
  dsimp only [uppMeasure, FormalCommMeasure.ofPred, LowerBoundCommMeasure.ofPred]
  exact nat_find_le_iff (fun hle h => hasUPPCost_mono hle h) c

/-- Monotonicity-and-invariance communication measure `SBP` (max-bounded `HasSBPMaxCost f K`).
(Standard un-anchored relative-ratio `SBP` satisfies all three monotonicity/invariance axioms of
`LowerBoundCommMeasure` cleanly, supporting `Theorem 3.2` and `Theorem 3.6`, while naive
`+ ℓ`-bit `reveal_le` fails across distinct sub-protocol acceptance thresholds without `O(K)`
threshold equalization.) -/
noncomputable def sbpMeasure : LowerBoundCommMeasure :=
  LowerBoundCommMeasure.ofPred
    (fun f K => HasSBPMaxCost f K)
    (fun hle h => hasSBPCost_mono hle hle h)
    (fun f part => ⟨_, hasSBPCost_mono (Nat.zero_le _) le_rfl (by
      obtain ⟨π, hc, hcomp⟩ := evalUnderPartition_hasCCCost f part
      exact ⟨fun _ => π, fun _ => hc, fun x₁ y₁ x₀ y₀ h1 h0 => by
        have ht1 : π.eval x₁ y₁ = true := by rw [hcomp, h1]
        have ht0 : π.eval x₀ y₀ = false := by rw [hcomp, h0]
        simp [countFin, ht1, ht0]⟩)⟩)
    (fun ϕX ϕY hrel _ h => hasSBPCost_pullback ϕX ϕY hrel h)

/-- Characterization `sbpMeasure.cost f Π ≤ K ↔ HasSBPMaxCost (evalUnderPartition f Π) K`. -/
theorem sbpMeasure_cost_le_iff {n : Nat} (f : (Fin n → Bool) → Bool)
    (part : VarPartition n) (K : Nat) :
    sbpMeasure.cost f part ≤ K ↔ HasSBPMaxCost (evalUnderPartition f part) K := by
  dsimp only [sbpMeasure, LowerBoundCommMeasure.ofPred]
  exact nat_find_le_iff (fun hle h => hasSBPCost_mono hle hle h) K

end FormalMeasures

/-! ## Section 5: Best-Partition Cost `μ_op`, `Lemma 2.2`, & Lifted `_op` Class Lattice -/

section BestPartitionClasses

/-- A family of Boolean functions `fn n : (Fin (numVars n) → Bool) → Bool` over varying input
widths `numVars n`, representing languages/families in the best-partition communication model. -/
structure BestPartFamily where
  -- Number of input Boolean variables at index `n`.
  numVars : Nat → Nat
  -- Boolean function evaluated on `numVars n` bits at index `n`.
  fn : (n : Nat) → (Fin (numVars n) → Bool) → Bool

/-- Negation of a `BestPartFamily`. -/
def BestPartFamily.neg (F : BestPartFamily) : BestPartFamily where
  numVars := F.numVars
  fn n z := !F.fn n z

/-- For any `LowerBoundCommMeasure` `μ` and function `f : (Fin n → Bool) → Bool`, there exists a
balanced partition `Π` realizing some natural cost. -/
theorem exists_balanced_cost (μ : LowerBoundCommMeasure) {n : Nat}
    (f : (Fin n → Bool) → Bool) :
    ∃ k : Nat, ∃ part : VarPartition n, part.IsBalanced ∧ μ.cost f part = k :=
  ⟨μ.cost f (stdBalancedPartition n), stdBalancedPartition n,
    stdBalancedPartition_isBalanced n, rfl⟩

/-- Best-partition communication complexity `μ_op(f)` (`TR18-177` §2): the minimum of `μ(f, Π)`
over all balanced partitions `Π : VarPartition n`. -/
noncomputable def bestCommCost (μ : LowerBoundCommMeasure) {n : Nat}
    (f : (Fin n → Bool) → Bool) : Nat := by
  classical
  exact Nat.find (exists_balanced_cost μ f)

/-- `bestCommCost μ f` is attained by some balanced partition `Π`. -/
theorem bestCommCost_attained (μ : LowerBoundCommMeasure) {n : Nat}
    (f : (Fin n → Bool) → Bool) :
    ∃ part : VarPartition n, part.IsBalanced ∧ μ.cost f part = bestCommCost μ f := by
  classical
  exact Nat.find_spec (exists_balanced_cost μ f)

/-- `bestCommCost μ f ≤ μ.cost f Π` for every balanced partition `Π`. -/
theorem bestCommCost_le_of_balanced (μ : LowerBoundCommMeasure) {n : Nat}
    (f : (Fin n → Bool) → Bool) {part : VarPartition n} (hbal : part.IsBalanced) :
    bestCommCost μ f ≤ μ.cost f part := by
  classical
  exact Nat.find_min' (exists_balanced_cost μ f) ⟨part, hbal, rfl⟩

/-- Characterization `bestCommCost μ f ≤ k ↔ ∃ Π, Π.IsBalanced ∧ μ.cost f Π ≤ k`. -/
theorem bestCommCost_le_iff (μ : LowerBoundCommMeasure) {n : Nat}
    (f : (Fin n → Bool) → Bool) (k : Nat) :
    bestCommCost μ f ≤ k ↔ ∃ part : VarPartition n, part.IsBalanced ∧ μ.cost f part ≤ k := by
  constructor
  · intro hle
    obtain ⟨part, hbal, heq⟩ := bestCommCost_attained μ f
    exact ⟨part, hbal, heq ▸ hle⟩
  · rintro ⟨part, hbal, hle⟩
    exact (bestCommCost_le_of_balanced μ f hbal).trans hle

/-- Fixed-partition complexity class `μ(Π)` for a family `F` and partition sequence `Π`:
`μ(F_n, Π_n) = polylog(numVars n)`. -/
def InFixedPartClass (μ : LowerBoundCommMeasure) (F : BestPartFamily)
    (part : ∀ n, VarPartition (F.numVars n)) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.numVars cost ∧ ∀ n, μ.cost (F.fn n) (part n) ≤ cost n

/-- Best-partition complexity class `μ_op` (`TR18-177` §2):
`F ∈ μ_op ↔ μ_op(F_n) = polylog(numVars n)` (equivalently, there exist balanced partitions `Π_n`
on which `μ(F_n, Π_n) = polylog(numVars n)`). -/
def InBestPartClass (μ : LowerBoundCommMeasure) (F : BestPartFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.numVars cost ∧ ∀ n, bestCommCost μ (F.fn n) ≤ cost n

/-- Equivalent partition-witness formulation of `InBestPartClass μ F`: `F ∈ μ_op` iff there
exists a family of balanced partitions `Π_n` witnessing `F ∈ μ(Π)`. -/
theorem inBestPartClass_iff_exists_balanced (μ : LowerBoundCommMeasure) (F : BestPartFamily) :
    InBestPartClass μ F ↔
      ∃ part : ∀ n, VarPartition (F.numVars n),
        (∀ n, (part n).IsBalanced) ∧ InFixedPartClass μ F part := by
  constructor
  · rintro ⟨cost, hpl, hle⟩
    refine ⟨fun n => Classical.choose (bestCommCost_attained μ (F.fn n)),
      fun n => (Classical.choose_spec (bestCommCost_attained μ (F.fn n))).1,
      cost, hpl, fun n => ?_⟩
    rw [(Classical.choose_spec (bestCommCost_attained μ (F.fn n))).2]
    exact hle n
  · rintro ⟨part, hbal, cost, hpl, hle⟩
    exact ⟨cost, hpl, fun n => (bestCommCost_le_of_balanced μ (F.fn n) (hbal n)).trans (hle n)⟩

/-- **Knop Lemma 2.2 (`lemma_2_2_fixed_to_best`):**
If `μ ⊆ ν` holds across all fixed-partition families `(F, Π)`, then `μ_op ⊆ ν_op` holds across
all best-partition families `F`. -/
theorem lemma_2_2_fixed_to_best (μ ν : LowerBoundCommMeasure)
    (hsub : ∀ (F : BestPartFamily) (part : ∀ n, VarPartition (F.numVars n)),
      InFixedPartClass μ F part → InFixedPartClass ν F part) :
    ∀ F : BestPartFamily, InBestPartClass μ F → InBestPartClass ν F := by
  intro F hμ
  rw [inBestPartClass_iff_exists_balanced] at hμ ⊢
  obtain ⟨part, hbal, hfix⟩ := hμ
  exact ⟨part, hbal, hsub F part hfix⟩

/-- Best-partition class `P_op`. -/
def InP_op (F : BestPartFamily) : Prop := InBestPartClass detCommMeasure.toLowerBoundCommMeasure F
/-- Best-partition class `UP_op`. -/
def InUP_op (F : BestPartFamily) : Prop := InBestPartClass u1Measure.toLowerBoundCommMeasure F
/-- Best-partition class `coUP_op`. -/
def InCoUP_op (F : BestPartFamily) : Prop := InBestPartClass u0Measure.toLowerBoundCommMeasure F
/-- Best-partition class `NP_op`. -/
def InNP_op (F : BestPartFamily) : Prop := InBestPartClass n1Measure.toLowerBoundCommMeasure F
/-- Best-partition class `coNP_op`. -/
def InCoNP_op (F : BestPartFamily) : Prop := InBestPartClass n0Measure.toLowerBoundCommMeasure F
/-- Best-partition class `US_op`. -/
def InUS_op (F : BestPartFamily) : Prop := InBestPartClass usMeasure.toLowerBoundCommMeasure F
/-- Best-partition class `⊕P_op`. -/
def InParityP_op (F : BestPartFamily) : Prop := InBestPartClass parityPMeasure.toLowerBoundCommMeasure F
/-- Best-partition class `DP_op`. -/
def InDP_op (F : BestPartFamily) : Prop := InBestPartClass dpMeasure.toLowerBoundCommMeasure F
/-- Best-partition class `coDP_op`. -/
def InCoDP_op (F : BestPartFamily) : Prop := InBestPartClass coDPMeasure.toLowerBoundCommMeasure F
/-- Best-partition class `ZPP_op`. -/
def InZPP_op (F : BestPartFamily) : Prop := InBestPartClass zppMeasure.toLowerBoundCommMeasure F
/-- Best-partition class `RP_op`. -/
def InRP_op (F : BestPartFamily) : Prop := InBestPartClass rpMeasure.toLowerBoundCommMeasure F
/-- Best-partition class `coRP_op`. -/
def InCoRP_op (F : BestPartFamily) : Prop := InBestPartClass corpMeasure.toLowerBoundCommMeasure F
/-- Best-partition class `BPP_op`. -/
def InBPP_op (F : BestPartFamily) : Prop := InBestPartClass bppMeasure.toLowerBoundCommMeasure F
/-- Best-partition class `SBP_op`. -/
def InSBP_op (F : BestPartFamily) : Prop := InBestPartClass sbpMeasure F
/-- Best-partition class `MA_op`. -/
def InMA_op (F : BestPartFamily) : Prop := InBestPartClass maMeasure.toLowerBoundCommMeasure F
/-- Best-partition class `AM_op`. -/
def InAM_op (F : BestPartFamily) : Prop := InBestPartClass amMeasure.toLowerBoundCommMeasure F
/-- Best-partition class `Σ₂P_op`. -/
def InSigma2_op (F : BestPartFamily) : Prop := InBestPartClass sigma2Measure.toLowerBoundCommMeasure F
/-- Best-partition class `Π₂P_op`. -/
def InPi2_op (F : BestPartFamily) : Prop := InBestPartClass pi2Measure.toLowerBoundCommMeasure F
/-- Best-partition class `UPP_op`. -/
def InUPP_op (F : BestPartFamily) : Prop := InBestPartClass uppMeasure.toLowerBoundCommMeasure F

/-- Helper: `2 * F.numVars n + 1` bounds `Nat.log 2 (|AliceInput| * |BobInput| + 1)` for Newman's
theorem on `evalUnderPartition (F.fn n) (Π n)`. -/
private theorem log2_card_partition_le {n : Nat} (part : VarPartition n) :
    Nat.log 2 (Fintype.card part.AliceInput * Fintype.card part.BobInput + 1) ≤ 2 * n + 1 := by
  have hA : Fintype.card part.AliceInput ≤ 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) ((Fintype.card_subtype_le _).trans (by simp))
  have hB : Fintype.card part.BobInput ≤ 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) ((Fintype.card_subtype_le _).trans (by simp))
  exact log2_card_prod_le hA hB

private theorem log2_linear_polylog (inputBits : Nat → Nat) (K : Nat) :
    PolylogCost inputBits (fun n => Nat.log 2 (K * (inputBits n + 2)) + 1) := by
  refine polylogCost_of_le (g := fun n => Nat.log 2 K + (Nat.log 2 (inputBits n + 2) + 1) + 2)
    ?_ (polylogCost_add (polylogCost_add (polylogCost_const _ _) (polylogCost_log inputBits))
      (polylogCost_const _ 2))
  intro n
  have hK : K ≤ 2 ^ (Nat.log 2 K + 1) :=
    Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K)
  have hB : inputBits n + 2 ≤ 2 ^ (Nat.log 2 (inputBits n + 2) + 1) :=
    Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  have hlt : K * (inputBits n + 2) < 2 ^ (Nat.log 2 K + Nat.log 2 (inputBits n + 2) + 3) := by
    have hmul : K * (inputBits n + 2) ≤
        2 ^ (Nat.log 2 K + 1) * 2 ^ (Nat.log 2 (inputBits n + 2) + 1) :=
      Nat.mul_le_mul hK hB
    rw [← Nat.pow_add] at hmul
    have hexp : 2 ^ ((Nat.log 2 K + 1) + (Nat.log 2 (inputBits n + 2) + 1)) <
        2 ^ (Nat.log 2 K + Nat.log 2 (inputBits n + 2) + 3) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    exact lt_of_le_of_lt hmul hexp
  by_contra hgt
  have hge : Nat.log 2 K + Nat.log 2 (inputBits n + 2) + 3 ≤ Nat.log 2 (K * (inputBits n + 2)) := by
    omega
  by_cases hK0 : K = 0
  · subst hK0; simp at hge
  · have hpos : K * (inputBits n + 2) ≠ 0 := Nat.mul_ne_zero hK0 (by omega)
    have hpow := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge).trans (Nat.pow_log_le_self 2 hpos)
    omega

/-- Helper lifting `CommFamily` inclusion proofs cleanly to `InFixedPartClass` / `InBestPartClass`. -/
private def BestPartFamily.toCommFamilyAt (F : BestPartFamily)
    (part : ∀ n, VarPartition (F.numVars n)) : CommFamily where
  X n := (part n).AliceInput
  Y n := (part n).BobInput
  finX _ := inferInstance
  finY _ := inferInstance
  inputBits := F.numVars
  cardX_le n := by
    rw [Fintype.card_fun, Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) ((Fintype.card_subtype_le _).trans (by simp))
  cardY_le n := by
    rw [Fintype.card_fun, Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) ((Fintype.card_subtype_le _).trans (by simp))
  fn n := evalUnderPartition (F.fn n) (part n)

private theorem nat_clog_le_log_add_one (b x : Nat) (hb : 1 < b) :
    Nat.clog b x ≤ Nat.log b x + 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact (Nat.clog_le_iff_le_pow hb).mpr (Nat.le_of_lt (Nat.lt_pow_succ_log_self hb x))

private theorem bpp_to_upp_newman {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {c : Nat} (hbpp : HasBPPCost f c) :
    HasUPPCost f (Nat.clog 2 (3 * (4 * (Nat.log 2 (Fintype.card X * Fintype.card Y + 1) + 2))) + 48 * c) := by
  obtain ⟨R, hR, prot0, hcost0, ht0, hf0⟩ := hasBPP_to_hasMA hbpp
  have hzero0 : ∀ w : Fin (2 ^ 0), w = 0 := fun w =>
    Fin.ext (by have := w.isLt; simp at this; omega)
  have ham0 : HasAMCost f 0 c := by
    refine ⟨R, hR, fun r _ => prot0 0 r, fun r _ => hcost0 0 r, ?_, ?_⟩
    · intro x y hxy
      obtain ⟨w, hw⟩ := ht0 x y hxy
      rw [hzero0 w] at hw
      have hcnt :
          countFin (fun r => decide (∃ _w : Fin (2 ^ 0), (prot0 0 r).eval x y = true)) =
          countFin (fun r => (prot0 0 r).eval x y) := by
        dsimp only [countFin]; congr 1; ext r
        simp only [Nat.pow_zero, exists_const, decide_eq_true_eq]
      rw [hcnt]; exact hw
    · intro x y hxy
      have hf := hf0 x y hxy 0
      have hcnt :
          countFin (fun r => decide (∃ _w : Fin (2 ^ 0), (prot0 0 r).eval x y = true)) =
          countFin (fun r => (prot0 0 r).eval x y) := by
        dsimp only [countFin]; congr 1; ext r
        simp only [Nat.pow_zero, exists_const, decide_eq_true_eq]
      rw [hcnt]; exact hf
  obtain ⟨prot', hcost', htrue', hfalse'⟩ := hasAM_newman ham0
  let M := 4 * (Nat.log 2 (Fintype.card X * Fintype.card Y + 1) + 2)
  have hMpos : 0 < 3 * M := by dsimp [M]; omega
  let π' : PubRandProtocol X Y Bool := {
    R := 3 * M
    hR := hMpos
    prot := fun r => prot' r 0
    cost := 48 * c
    cost_le := fun r => hcost' r 0
  }
  have hsub_eq : ∀ x y, (fun r : Fin (3 * M) =>
      decide (∃ w : Fin (2 ^ (48 * 0)), (prot' r w).eval x y = true)) =
      (fun r : Fin (3 * M) =>
        decide (∃ _w : Fin (2 ^ (48 * 0)), (prot' r 0).eval x y = true)) := by
    intro x y; funext r; congr 1
    exact propext ⟨fun ⟨w, hw⟩ => ⟨0, by
      have hw0 : w = 0 := Fin.ext (by have := w.isLt; simp at this; omega)
      rwa [← hw0]⟩, fun ⟨_, hw⟩ => ⟨0, hw⟩⟩
  have hcnt_ex : ∀ x y, countFin (fun r : Fin (3 * M) =>
      decide (∃ _w : Fin (2 ^ (48 * 0)), (prot' r 0).eval x y = true)) =
      countFin (fun r : Fin (3 * M) => (π'.prot r).eval x y) := by
    intro x y; dsimp only [countFin, π']; congr 1; ext r
    simp only [Nat.mul_zero, Nat.pow_zero, exists_const, decide_eq_true_eq]
  have hbf : ∀ b : Bool, (b != false) = b := fun b => by cases b <;> rfl
  have hbt : ∀ b : Bool, (b != true) = !b := fun b => by cases b <;> rfl
  exact pubRandBPP_to_upp π' (fun x y => by
    cases hxy : f x y
    · have hf := hfalse' x y hxy
      change 3 * countFin (fun r : Fin (3 * M) =>
        decide (∃ w : Fin (2 ^ (48 * 0)), (prot' r w).eval x y = true)) ≤ 3 * M at hf
      rw [hsub_eq, hcnt_ex] at hf
      dsimp only [π']
      simpa only [hbf] using hf
    · have ht := htrue' x y hxy
      change 2 * (3 * M) ≤ 3 * countFin (fun r : Fin (3 * M) =>
        decide (∃ w : Fin (2 ^ (48 * 0)), (prot' r w).eval x y = true)) at ht
      rw [hsub_eq, hcnt_ex] at ht
      have htot := countFin_add_countFin_not (fun r : Fin (3 * M) => (π'.prot r).eval x y)
      dsimp only [π'] at ht htot ⊢
      simp only [hbt]
      omega)

/-- Master best-partition inclusion chain (`Lemma 2.2` applied across the entire complexity lattice):
`P_op ⊆ UP_op ⊆ NP_op ∩ US_op`, `US_op ⊆ DP_op`, `NP_op ⊆ DP_op`, `coNP_op ⊆ coDP_op`,
`P_op ⊆ ZPP_op ⊆ RP_op ⊆ BPP_op ⊆ MA_op ⊆ AM_op ⊆ Π₂P_op`, `BPP_op ⊆ UPP_op`,
`UP_op ⊆ ⊕P_op`, `RP_op ⊆ SBP_op`, `NP_op ⊆ MA_op ⊆ Σ₂P_op ∩ Π₂P_op`, and `coNP_op ⊆ Σ₂P_op ∩ Π₂P_op`. -/
theorem best_partition_inclusion_chain (F : BestPartFamily) :
    (InP_op F → InUP_op F) ∧
    (InP_op F → InCoUP_op F) ∧
    (InUP_op F → InNP_op F) ∧
    (InUP_op F → InUS_op F) ∧
    (InUP_op F → InParityP_op F) ∧
    (InCoUP_op F → InCoNP_op F) ∧
    (InNP_op F → InDP_op F) ∧
    (InUS_op F → InDP_op F) ∧
    (InCoNP_op F → InCoDP_op F) ∧
    (InP_op F → InZPP_op F) ∧
    (InZPP_op F → InRP_op F) ∧
    (InZPP_op F → InCoRP_op F) ∧
    (InRP_op F → InBPP_op F) ∧
    (InRP_op F → InSBP_op F) ∧
    (InCoRP_op F → InBPP_op F) ∧
    (InBPP_op F → InMA_op F) ∧
    (InBPP_op F → InUPP_op F) ∧
    (InNP_op F → InMA_op F) ∧
    (InMA_op F → InAM_op F) ∧
    (InAM_op F → InPi2_op F) ∧
    (InMA_op F → InSigma2_op F) ∧
    (InNP_op F → InSigma2_op F) ∧
    (InNP_op F → InPi2_op F) ∧
    (InCoNP_op F → InSigma2_op F) ∧
    (InCoNP_op F → InPi2_op F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨c, hpl, fun n => (u1Measure_cost_le_iff _ _ _).mpr
        (hasCC_to_hasU1 ((detCommMeasure_cost_le_iff _ _ _).mp (hc n)))⟩) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨c, hpl, fun n => (u0Measure_cost_le_iff _ _ _).mpr
        (hasCC_to_hasU0 ((detCommMeasure_cost_le_iff _ _ _).mp (hc n)))⟩) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨c, hpl, fun n => (n1Measure_cost_le_iff _ _ _).mpr
        (hasU1_to_hasN1 ((u1Measure_cost_le_iff _ _ _).mp (hc n)))⟩) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨c, hpl, fun n => (usMeasure_cost_le_iff _ _ _).mpr
        (hasU1Cost_to_hasUSCost ((u1Measure_cost_le_iff _ _ _).mp (hc n)))⟩) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨c, hpl, fun n => (parityPMeasure_cost_le_iff _ _ _).mpr
        (hasU1Cost_to_hasParityPCost ((u1Measure_cost_le_iff _ _ _).mp (hc n)))⟩) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨c, hpl, fun n => (n0Measure_cost_le_iff _ _ _).mpr
        (hasU0_to_hasN0 ((u0Measure_cost_le_iff _ _ _).mp (hc n)))⟩) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨c, hpl, fun n => (dpMeasure_cost_le_iff _ _ _).mpr
        (hasN1Cost_to_hasDPCost ((n1Measure_cost_le_iff _ _ _).mp (hc n)))⟩) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨fun n => 2 * c n, polylogCost_mul (polylogCost_const _ 2) hpl, fun n =>
        (dpMeasure_cost_le_iff _ _ _).mpr
          (hasUSCost_to_hasDPCost ((usMeasure_cost_le_iff _ _ _).mp (hc n)))⟩) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨c, hpl, fun n => (coDPMeasure_cost_le_iff _ _ _).mpr
        (hasN0Cost_to_hasCoDPCost ((n0Measure_cost_le_iff _ _ _).mp (hc n)))⟩) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨c, hpl, fun n => (zppMeasure_cost_le_iff _ _ _).mpr
        (hasCC_to_hasZPP ((detCommMeasure_cost_le_iff _ _ _).mp (hc n)))⟩) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨fun n => 2 * c n, polylogCost_mul (polylogCost_const _ 2) hpl, fun n =>
        (rpMeasure_cost_le_iff _ _ _).mpr
          (hasZPP_to_hasRP ((zppMeasure_cost_le_iff _ _ _).mp (hc n)))⟩) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨fun n => 2 * c n, polylogCost_mul (polylogCost_const _ 2) hpl, fun n =>
        (corpMeasure_cost_le_iff _ _ _).mpr
          (hasZPP_to_hasCoRP ((zppMeasure_cost_le_iff _ _ _).mp (hc n)))⟩) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨c, hpl, fun n => (bppMeasure_cost_le_iff _ _ _).mpr
        (hasRP_to_hasBPP ((rpMeasure_cost_le_iff _ _ _).mp (hc n)))⟩) F
  · -- `InRP_op → InSBP_op` via 3-fold `OR`-amplification (`(1/3)^3 = 1/27 ≤ 1/10`) + Newman sampling.
    exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ => by
      let Mbound : Nat → Nat := fun n => 12 * (2 * G.numVars n + 3)
      refine ⟨fun n => max (Nat.clog 2 (Mbound n)) (3 * c n), ?_, fun n => ?_⟩
      · refine polylogCost_of_le (g := fun n =>
          (Nat.log 2 (Mbound n) + 1) + 3 * c n) ?_ ?_
        · intro n
          have hclog : Nat.clog 2 (Mbound n) ≤ Nat.log 2 (Mbound n) + 1 :=
            nat_clog_le_log_add_one 2 _ (by decide)
          omega
        · refine polylogCost_add ?_ (polylogCost_mul (polylogCost_const _ 3) hpl)
          refine polylogCost_of_le (g := fun n => Nat.log 2 (24 * (G.numVars n + 2)) + 1) ?_
            (log2_linear_polylog G.numVars 24)
          intro n
          have hmono := Nat.log_mono_right (b := 2)
            (show Mbound n ≤ 24 * (G.numVars n + 2) by dsimp [Mbound]; omega)
          omega
      · rw [sbpMeasure_cost_le_iff]
        obtain ⟨π, hcost, h0, h1⟩ := (rpMeasure_cost_le_iff _ _ _).mp (hc n)
        let R3 := π.R ^ 3
        have hR3 : 0 < R3 := Nat.pow_pos π.hR
        let e3 := finPowEquiv π.R 3
        let or3 : Fin R3 → DetCommProtocol (part n).AliceInput (part n).BobInput Bool := fun r =>
          protBind (π.prot (e3 r 0)) fun b0 =>
            if b0 then .leaf true
            else protBind (π.prot (e3 r 1)) fun b1 =>
              if b1 then .leaf true else π.prot (e3 r 2)
        have hor3_eval : ∀ r x y, (or3 r).eval x y =
            ((π.prot (e3 r 0)).eval x y || (π.prot (e3 r 1)).eval x y ||
              (π.prot (e3 r 2)).eval x y) := fun r x y => by
          dsimp only [or3]
          rw [protBind_eval]
          cases (π.prot (e3 r 0)).eval x y <;> simp [protBind_eval, DetCommProtocol.eval]
          cases (π.prot (e3 r 1)).eval x y <;> simp [DetCommProtocol.eval]
        have hor3_cost : ∀ r, (or3 r).ccCost ≤ 3 * c n := fun r => by
          dsimp only [or3]
          have h0c := (π.cost_le (e3 r 0)).trans hcost
          have h1c := (π.cost_le (e3 r 1)).trans hcost
          have h2c := (π.cost_le (e3 r 2)).trans hcost
          have hb1 := protBind_ccCost_le (c n) (π.prot (e3 r 1))
            (fun b1 => if b1 then DetCommProtocol.leaf true else π.prot (e3 r 2))
            (by intro b; cases b <;> simp [DetCommProtocol.ccCost, h2c])
          have hb0 := protBind_ccCost_le (2 * c n) (π.prot (e3 r 0))
            (fun b0 => if b0 then DetCommProtocol.leaf true
              else protBind (π.prot (e3 r 1)) fun b1 =>
                if b1 then .leaf true else π.prot (e3 r 2))
            (by intro b; cases b <;> simp [DetCommProtocol.ccCost]; omega)
          omega
        let N := Fintype.card (part n).AliceInput * Fintype.card (part n).BobInput
        let eXY : Fin N ≃ (part n).AliceInput × (part n).BobInput :=
          (Fintype.equivFinOfCardEq (by simp [N])).symm
        let bad : Fin N → Fin R3 → Bool := fun idx r =>
          let xy := eXY idx
          if evalUnderPartition (G.fn n) (part n) xy.1 xy.2 then !(or3 r).eval xy.1 xy.2 else false
        have hbad10 : ∀ idx : Fin N, 10 * countFin (bad idx) ≤ R3 := by
          intro idx
          let x := (eXY idx).1
          let y := (eXY idx).2
          cases hf : evalUnderPartition (G.fn n) (part n) x y
          · have hzero : countFin (bad idx) = 0 := by
              dsimp only [countFin]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro r _
              simp [bad, x, y, hf]
            rw [hzero]; omega
          · have hacc := h1 x y hf
            have htot := countFin_add_countFin_not (fun r => (π.prot r).eval x y)
            let B := countFin (fun r => !(π.prot r).eval x y)
            have h3B : 3 * B ≤ π.R := by dsimp only [B]; omega
            have hcnt_bad : countFin (bad idx) = B ^ 3 := by
              dsimp only [countFin, B]
              rw [← Finset.card_image_of_injective _ e3.injective]
              let S := Finset.univ.filter fun r : Fin π.R => !(π.prot r).eval x y = true
              have himg : Finset.image e3 (Finset.univ.filter fun r => bad idx r = true) =
                  Fintype.piFinset (fun _ : Fin 3 => S) := by
                ext tup
                simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Fintype.mem_piFinset, S]
                constructor
                · rintro ⟨r, hr, rfl⟩ j
                  have hr' : !(or3 r).eval x y = true := by simpa [bad, x, y, hf] using hr
                  rw [hor3_eval] at hr'
                  fin_cases j <;> cases h0e : (π.prot (e3 r 0)).eval x y <;>
                    cases h1e : (π.prot (e3 r 1)).eval x y <;>
                    cases h2e : (π.prot (e3 r 2)).eval x y <;>
                    simp_all
                · intro hall
                  refine ⟨e3.symm tup, ?_, e3.apply_symm_apply tup⟩
                  simp only [bad, x, y, hf, ↓reduceIte, hor3_eval, Bool.not_or]
                  have h0t : (π.prot (tup 0)).eval x y = false := by simpa using hall 0
                  have h1t : (π.prot (tup 1)).eval x y = false := by simpa using hall 1
                  have h2t : (π.prot (tup 2)).eval x y = false := by simpa using hall 2
                  simp only [e3.apply_symm_apply]
                  dsimp only [x, y] at h0t h1t h2t
                  simp [h0t, h1t, h2t]
              rw [himg, Fintype.card_piFinset]
              simp [S]
            rw [hcnt_bad]
            have hpow3 : 27 * B ^ 3 ≤ R3 := by
              dsimp only [R3]
              calc 27 * B ^ 3 = (3 * B) ^ 3 := by ring
                _ ≤ π.R ^ 3 := Nat.pow_le_pow_left h3B 3
            omega
        let M := 4 * (Nat.log 2 (N + 1) + 2)
        obtain ⟨tup, htup⟩ := newman_sample_exists hR3 bad hbad10
        have hMle : 3 * M ≤ Mbound n := by
          dsimp only [M, Mbound, N]
          have := log2_card_partition_le (part n)
          omega
        refine hasSBPCost_mono (Nat.clog_mono_right 2 hMle |>.trans (Nat.le_max_left _ _))
          (Nat.le_max_right _ _) ?_
        refine hasSBPCost_of_uniform_fin (by dsimp [M]; omega : 0 < 3 * M)
          (fun j => or3 (tup j)) (fun j => hor3_cost (tup j))
          (fun x y hf j => by
            rw [hor3_eval, h0 x y hf, h0 x y hf, h0 x y hf]; rfl)
          (fun x y ht => by
            have hlt := htup (eXY.symm (x, y))
            have htot := countFin_add_countFin_not (fun j => (or3 (tup j)).eval x y)
            have hbad_eq : (Finset.univ.filter fun j : Fin (3 * M) =>
                bad (eXY.symm (x, y)) (tup j) = true).card =
                countFin (fun j : Fin (3 * M) => !(or3 (tup j)).eval x y) := by
              dsimp only [countFin]
              congr 1; ext j
              simp [bad, ht]
            rw [hbad_eq] at hlt
            dsimp only [M] at hlt htot ⊢
            omega)) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨c, hpl, fun n => (bppMeasure_cost_le_iff _ _ _).mpr
        (hasCoRP_to_hasBPP ((corpMeasure_cost_le_iff _ _ _).mp (hc n)))⟩) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨c, hpl, fun n => (maMeasure_cost_le_iff _ _ _).mpr
        (hasMACost_mono (Nat.zero_le _) le_rfl
          (hasBPP_to_hasMA ((bppMeasure_cost_le_iff _ _ _).mp (hc n))))⟩) F
  · -- `InBPP_op → InUPP_op` via Newman randomness reduction on `m = 0` `AM` (`hasAM_newman`) + `pubRandBPP_to_upp`.
    exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ => by
      let Mbound : Nat → Nat := fun n => 12 * (2 * G.numVars n + 3)
      refine ⟨fun n => Nat.clog 2 (Mbound n) + 48 * c n, ?_, fun n => ?_⟩
      · refine polylogCost_add ?_ (polylogCost_mul (polylogCost_const _ 48) hpl)
        refine polylogCost_of_le (g := fun n => Nat.log 2 (24 * (G.numVars n + 2)) + 1) ?_
          (log2_linear_polylog G.numVars 24)
        intro n
        have hclog : Nat.clog 2 (Mbound n) ≤ Nat.log 2 (Mbound n) + 1 :=
          nat_clog_le_log_add_one 2 _ (by decide)
        have hmono := Nat.log_mono_right (b := 2)
          (show Mbound n ≤ 24 * (G.numVars n + 2) by dsimp [Mbound]; omega)
        omega
      · rw [uppMeasure_cost_le_iff]
        have hbpp := (bppMeasure_cost_le_iff _ _ _).mp (hc n)
        obtain ⟨P, hPcomp, hPcost⟩ := bpp_to_upp_newman hbpp
        have hMle : 3 * (4 * (Nat.log 2 (Fintype.card (part n).AliceInput *
            Fintype.card (part n).BobInput + 1) + 2)) ≤ Mbound n := by
          dsimp only [Mbound]
          have := log2_card_partition_le (part n)
          omega
        have hclog_le := Nat.clog_mono_right 2 hMle
        refine ⟨P, hPcomp, hPcost.trans ?_⟩
        dsimp only
        omega) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨fun n => max (c n) 2,
        polylogCost_of_le (g := fun n => c n + 2) (fun n => by omega)
          (polylogCost_add hpl (polylogCost_const _ 2)),
        fun n => (maMeasure_cost_le_iff _ _ _).mpr
          (hasMACost_mono (Nat.le_max_left _ _) (Nat.le_max_right _ _)
            (hasN1_to_hasMA ((n1Measure_cost_le_iff _ _ _).mp (hc n))))⟩) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨fun n => 12 * (c n + 2) * c n,
        polylogCost_mul (polylogCost_mul (polylogCost_const _ 12)
          (polylogCost_add hpl (polylogCost_const _ 2))) hpl,
        fun n => (amMeasure_cost_le_iff _ _ _).mpr
          (hasAMCost_mono (by
            dsimp only
            calc c n = 1 * c n := (Nat.one_mul _).symm
              _ ≤ 12 * (c n + 2) * c n := Nat.mul_le_mul_right _ (by omega)) le_rfl
            (hasMA_to_hasAM ((maMeasure_cost_le_iff _ _ _).mp (hc n))))⟩) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ => by
      have hcomm := amcc_subset_pi2cc (F := G.toCommFamilyAt part) ⟨c, c, hpl, hpl, fun n =>
        (amMeasure_cost_le_iff _ _ _).mp (hc n)⟩
      obtain ⟨a, b, d, ha, hb, hd, hpi⟩ := hcomm
      refine ⟨fun n => a n + b n + d n,
        polylogCost_add (polylogCost_add ha hb) hd, fun n => ?_⟩
      rw [pi2Measure_cost_le_iff]
      exact hasPi2Cost_mono (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) (hpi n)) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ => by
      have hcomm := macc_subset_sigma2cc (F := G.toCommFamilyAt part) ⟨c, c, hpl, hpl, fun n =>
        (maMeasure_cost_le_iff _ _ _).mp (hc n)⟩
      obtain ⟨a, b, d, ha, hb, hd, hs2⟩ := hcomm
      refine ⟨fun n => a n + b n + d n,
        polylogCost_add (polylogCost_add ha hb) hd, fun n => ?_⟩
      rw [sigma2Measure_cost_le_iff]
      exact hasSigma2Cost_mono (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) (hs2 n)) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨fun n => c n + 2, polylogCost_add hpl (polylogCost_const _ 2), fun n =>
        (sigma2Measure_cost_le_iff _ _ _).mpr
          (hasSigma2Cost_mono (by dsimp only; omega) (Nat.zero_le _) (by dsimp only; omega)
            (hasN1_to_hasSigma2 ((n1Measure_cost_le_iff _ _ _).mp (hc n))))⟩) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨fun n => c n + 2, polylogCost_add hpl (polylogCost_const _ 2), fun n =>
        (pi2Measure_cost_le_iff _ _ _).mpr
          (hasPi2Cost_mono (Nat.zero_le _) (by dsimp only; omega) (by dsimp only; omega)
            (hasN1_to_hasPi2 ((n1Measure_cost_le_iff _ _ _).mp (hc n))))⟩) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨fun n => c n + 2, polylogCost_add hpl (polylogCost_const _ 2), fun n =>
        (sigma2Measure_cost_le_iff _ _ _).mpr
          (hasSigma2Cost_mono (Nat.zero_le _) (by dsimp only; omega) (by dsimp only; omega)
            (hasN0_to_hasSigma2 ((n0Measure_cost_le_iff _ _ _).mp (hc n))))⟩) F
  · exact lemma_2_2_fixed_to_best _ _ (fun G part ⟨c, hpl, hc⟩ =>
      ⟨fun n => c n + 2, polylogCost_add hpl (polylogCost_const _ 2), fun n =>
        (pi2Measure_cost_le_iff _ _ _).mpr
          (hasPi2Cost_mono (by dsimp only; omega) (Nat.zero_le _) (by dsimp only; omega)
            (hasN0_to_hasPi2 ((n0Measure_cost_le_iff _ _ _).mp (hc n))))⟩) F

end BestPartitionClasses

end PNP.Knop18BestPartitionCore
