/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.KrauseWaackVariationRankCore

/-!
# Symmetric, Nearly Symmetric, and Modular Bottom-Gate Circuit Compression

This module formalizes the Krause–Waack (1991/1995) structural compression bounds for depth-2
Boolean circuits over partitioned inputs `(Fin nA → Bool) × (Fin nB → Bool)` whose bottom layer
consists of symmetric, `k`-nearly symmetric, or modular gates:

1. **Symmetric, Literal-Symmetric, Modular, and `k`-Nearly-Symmetric Bottom Gates (`Section 1`):**
   - `SymGateSpec nA nB`: arbitrary symmetric predicate `pred (countA x + countB y)` with explicit
     count bounds `countA x ≤ boundA` and `countB y ≤ boundB`.
   - `LitSymGate nA nB`: concrete symmetric gates over arbitrary literal subsets on `Fin nA` and
     `Fin nB`, with `boundA = nA` and `boundB = nB`, including `fullSymGate`, `exactSymGate`,
     `thresholdSymGate`, and `and2SymGate`.
   - `ModGate m nA nB`: modular predicates `remPred ((countA x + countB y) % m)` (`1 ≤ m`).
   - `NearlySymGateSpec k nA nB` and `PartitionNearlySymGate k nA nB`: `k`-part nearly symmetric
     gates depending on `k` integer counts `(countA r x + countB r y)_{r < k}`.

2. **Rank, Distinct-Row, and Variation Compression (`Section 2`):**
   - **Universal Field Rank (`symGate_matRank_le`, `nearlySymGate_matRank_le`, `modGate_matRank_le`):**
     Over **every field `F`** (`ℝ`, `ℚ`, `ZMod p`, etc.), a symmetric gate has `toMat01 F` matrix
     rank at most `boundA + 1 ≤ nA + 1`, a `k`-nearly-symmetric gate has rank at most
     `∏ r, (boundA r + 1) ≤ (nA + 1)^k`, and a `ModGate m` has rank at most `m` (independent of `nA`).
   - **Row-Variation Bound (`kw95_symGate_orderVar_le`):** Along a column ordering sorted by
     `countB y`, any `SymGateSpec nA nB` has `HasOrderVar _ boundB` (`≤ nB`), and any Boolean
     combiner of `s` bottom gates sharing `countB` has `HasOrderVar _ (s * boundB)` and hence
     `signRank ≤ s * boundB + 1`.

3. **Depth-2 Circuit Models & Sign-Rank / `ZMod p`-Rank Upper Bounds (`Section 3`):**
   - `Depth2THRSymCircuit nA nB` (`THR ∘ SYM` with unrestricted real weights and threshold):
     `signRank ≤ s * (B + 1) + 1` (`kw95_thr_sym_signRank_le`) and distinct-row Cover–Schläfli bound
     (`kw95_thr_sym_distinctRows_le`).
   - `Depth2THRNearlySymCircuit k nA nB`: `signRank ≤ s * (B + 1)^k + 1`.
   - `Depth2THRModCircuit m nA nB`: `signRank ≤ s * m + 1`.
   - `Depth2SymSymCircuit nA nB`: general top Boolean gate over bottom symmetric gates
     (`distinctRowCount ≤ (B + 1)^s`).
   - `Depth2Mod2And2Circuit n`: linear-size depth-2 `MOD₂ ∘ AND₂` circuits.

4. **Entrywise Matrix Rank & `MOD_p ∘ SYM` Polynomial Compression (`Section 4`):**
   - Proves over **every field `F`** that Hadamard product multiplies matrix rank
     (`(entrywiseMul A B).rank ≤ A.rank * B.rank`, `(entrywisePow A k).rank ≤ A.rank ^ k`).
   - Over prime `ZMod p` (`[Fact p.Prime]`), Fermat's Little Theorem yields the depth-2
     `MOD_p ∘ SYM` matrix-rank bounds `kw95_modP_sym_nonzero_fpRank_le` (`≤ (s * (B + 1))^(p - 1)`)
     and `kw95_modP_sym_fpRank_le` (`≤ p * (1 + (s * (B + 1) + 1)^(p - 1))`).

## References

- Matthias Krause and Stephan Waack (1991/1995), *Variation Ranks of Communication Matrices and
  Lower Bounds for Depth-Two Circuits Having Nearly Symmetric Gates with Unbounded Fan-In*,
  *FOCS* 1991, pp. 777–782 (`doi:10.1109/sfcs.1991.185448`); *Math. Systems Theory*
  28(6):553–564, 1995 (`doi:10.1007/bf01204170`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KrauseWaackSymBottomGateCore

open scoped BigOperators
open Matrix
open PNP.KrauseWaackVariationRankCore

/-! ## Section 1: Symmetric, Nearly-Symmetric, and Modular Bottom-Gate Specifications -/

/-- A bottom symmetric gate on partitioned inputs `(Fin nA → Bool) × (Fin nB → Bool)`,
specified by bounded additive counts `countA x ≤ boundA`, `countB y ≤ boundB`, and a Boolean
predicate `pred (countA x + countB y)`. -/
structure SymGateSpec (nA nB : Nat) where
  -- Upper bound on `countA x` across all left-hand inputs `x : Fin nA → Bool`.
  boundA : Nat
  -- Upper bound on `countB y` across all right-hand inputs `y : Fin nB → Bool`.
  boundB : Nat
  -- Integer count contribution of the left-hand assignment `x`.
  countA : (Fin nA → Bool) → Nat
  -- Integer count contribution of the right-hand assignment `y`.
  countB : (Fin nB → Bool) → Nat
  -- Symmetric Boolean predicate applied to `countA x + countB y`.
  pred : Nat → Bool
  -- Proof that `countA x ≤ boundA` for all `x`.
  hcountA : ∀ x, countA x ≤ boundA
  -- Proof that `countB y ≤ boundB` for all `y`.
  hcountB : ∀ y, countB y ≤ boundB

/-- Communication matrix evaluated by a `SymGateSpec`. -/
def SymGateSpec.eval {nA nB : Nat} (G : SymGateSpec nA nB) :
    CommMat (Fin nA → Bool) (Fin nB → Bool) :=
  fun x y => G.pred (G.countA x + G.countB y)

/-- Concrete symmetric gate evaluated over an arbitrary subset of literals on `Fin nA` and `Fin nB`,
where `negA i = true` (`negB j = true`) negates the `i`-th (`j`-th) literal. -/
structure LitSymGate (nA nB : Nat) where
  -- Subset of left-hand variable indices feeding into the gate.
  varsA : Finset (Fin nA)
  -- Negation flags for left-hand variables (`true` counts `x i = false`).
  negA : Fin nA → Bool
  -- Subset of right-hand variable indices feeding into the gate.
  varsB : Finset (Fin nB)
  -- Negation flags for right-hand variables (`true` counts `y j = false`).
  negB : Fin nB → Bool
  -- Symmetric predicate on the total number of satisfied literals.
  pred : Nat → Bool

/-- Left-hand literal count `|{i ∈ varsA | x i ≠ negA i}|` of a `LitSymGate`. -/
def LitSymGate.countA {nA nB : Nat} (G : LitSymGate nA nB) (x : Fin nA → Bool) : Nat :=
  (G.varsA.filter (fun i => xor (x i) (G.negA i))).card

/-- Right-hand literal count `|{j ∈ varsB | y j ≠ negB j}|` of a `LitSymGate`. -/
def LitSymGate.countB {nA nB : Nat} (G : LitSymGate nA nB) (y : Fin nB → Bool) : Nat :=
  (G.varsB.filter (fun j => xor (y j) (G.negB j))).card

/-- Communication matrix evaluated by a `LitSymGate`. -/
def LitSymGate.eval {nA nB : Nat} (G : LitSymGate nA nB) :
    CommMat (Fin nA → Bool) (Fin nB → Bool) :=
  fun x y => G.pred (G.countA x + G.countB y)

/-- Coerce any `LitSymGate nA nB` to a `SymGateSpec nA nB` with `boundA = nA`, `boundB = nB`. -/
def LitSymGate.toSymGateSpec {nA nB : Nat} (G : LitSymGate nA nB) : SymGateSpec nA nB where
  boundA := nA
  boundB := nB
  countA := G.countA
  countB := G.countB
  pred := G.pred
  hcountA _ := (Finset.card_filter_le _ _).trans
    ((Finset.card_le_univ G.varsA).trans (Fintype.card_fin nA).le)
  hcountB _ := (Finset.card_filter_le _ _).trans
    ((Finset.card_le_univ G.varsB).trans (Fintype.card_fin nB).le)

/-- Semantic agreement between `LitSymGate.eval` and `LitSymGate.toSymGateSpec.eval`. -/
theorem LitSymGate.toSymGateSpec_eval {nA nB : Nat} (G : LitSymGate nA nB) :
    G.toSymGateSpec.eval = G.eval :=
  rfl

/-- Fully symmetric gate over all `nA + nB` unnegated input bits. -/
def fullSymGate (nA nB : Nat) (pred : Nat → Bool) : LitSymGate nA nB where
  varsA := Finset.univ
  negA := fun _ => false
  varsB := Finset.univ
  negB := fun _ => false
  pred := pred

/-- Exact-weight symmetric gate (`countA x + countB y = t`) over all input bits. -/
def exactSymGate (nA nB t : Nat) : LitSymGate nA nB :=
  fullSymGate nA nB (fun k => decide (k = t))

/-- Threshold symmetric gate (`t ≤ countA x + countB y`) over all input bits. -/
def thresholdSymGate (nA nB t : Nat) : LitSymGate nA nB :=
  fullSymGate nA nB (fun k => decide (t ≤ k))

/-- Single `AND₂` gate on two literals `(x a == signA) && (y b == signB)` represented directly
as a `LitSymGate nA nB`. -/
def and2SymGate (nA nB : Nat) (a : Fin nA) (b : Fin nB) (signA signB : Bool) :
    LitSymGate nA nB where
  varsA := {a}
  negA := fun _ => !signA
  varsB := {b}
  negB := fun _ => !signB
  pred := fun k => decide (k = 2)

/-- Exact Boolean evaluation of `and2SymGate`: `(x a == signA) && (y b == signB)`. -/
theorem and2SymGate_eval (nA nB : Nat) (a : Fin nA) (b : Fin nB) (signA signB : Bool)
    (x : Fin nA → Bool) (y : Fin nB → Bool) :
    (and2SymGate nA nB a b signA signB).eval x y =
      (decide (x a = signA) && decide (y b = signB)) := by
  dsimp only [LitSymGate.eval, and2SymGate, LitSymGate.countA, LitSymGate.countB]
  have hca : (({a} : Finset (Fin nA)).filter (fun i => xor (x i) (!signA))).card =
      if x a = signA then 1 else 0 := by
    by_cases hx : x a = signA
    · have hEq : ({a} : Finset (Fin nA)).filter (fun i => xor (x i) (!signA)) = {a} := by
        rw [Finset.filter_eq_self]
        intro i hi
        rw [Finset.mem_singleton.mp hi, hx]
        cases signA <;> rfl
      rw [hEq, Finset.card_singleton]
      simp [hx]
    · have hEq : ({a} : Finset (Fin nA)).filter (fun i => xor (x i) (!signA)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i hi
        rw [Finset.mem_singleton.mp hi]
        cases hxa : x a <;> cases hs : signA <;> simp [hxa, hs] at hx ⊢
      rw [hEq, Finset.card_empty]
      simp [hx]
  have hcb : (({b} : Finset (Fin nB)).filter (fun j => xor (y j) (!signB))).card =
      if y b = signB then 1 else 0 := by
    by_cases hy : y b = signB
    · have hEq : ({b} : Finset (Fin nB)).filter (fun j => xor (y j) (!signB)) = {b} := by
        rw [Finset.filter_eq_self]
        intro j hj
        rw [Finset.mem_singleton.mp hj, hy]
        cases signB <;> rfl
      rw [hEq, Finset.card_singleton]
      simp [hy]
    · have hEq : ({b} : Finset (Fin nB)).filter (fun j => xor (y j) (!signB)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j hj
        rw [Finset.mem_singleton.mp hj]
        cases hyb : y b <;> cases hs : signB <;> simp [hyb, hs] at hy ⊢
      rw [hEq, Finset.card_empty]
      simp [hy]
  simp only [hca, hcb]
  by_cases hxa : x a = signA <;> by_cases hyb : y b = signB <;> simp [hxa, hyb]

/-- A bottom modular gate modulo `m` (`1 ≤ m`), evaluating `remPred ((countA x + countB y) % m)`.
Unlike `SymGateSpec`, `countA` and `countB` need not be bounded by `nA` or `nB` (allowing arbitrary
integer linear combinations modulo `m`). -/
structure ModGate (m nA nB : Nat) where
  -- Positivity proof `1 ≤ m` of the modulus.
  hm : 1 ≤ m
  -- Left-hand integer contribution.
  countA : (Fin nA → Bool) → Nat
  -- Right-hand integer contribution.
  countB : (Fin nB → Bool) → Nat
  -- Residue acceptance predicate on `Fin m`.
  remPred : Fin m → Bool

/-- Communication matrix evaluated by a `ModGate`. -/
def ModGate.eval {m nA nB : Nat} (G : ModGate m nA nB) :
    CommMat (Fin nA → Bool) (Fin nB → Bool) :=
  fun x y => G.remPred ⟨(G.countA x + G.countB y) % m, Nat.mod_lt _ G.hm⟩

/-- Convert a bounded symmetric gate into a `ModGate m` when `pred` only depends on residue mod `m`. -/
def ModGate.ofLitSymGate {m nA nB : Nat} (hm : 1 ≤ m) (G : LitSymGate nA nB)
    (remPred : Fin m → Bool) : ModGate m nA nB where
  hm := hm
  countA := G.countA
  countB := G.countB
  remPred := remPred

/-- A `k`-nearly symmetric bottom gate (Krause–Waack `k`-part symmetry): the gate depends only on
`k` additive part counts `countA r x + countB r y` bounded by `boundA r` and `boundB r`. -/
structure NearlySymGateSpec (k nA nB : Nat) where
  -- Upper bounds on left-hand part counts `r : Fin k`.
  boundA : Fin k → Nat
  -- Upper bounds on right-hand part counts `r : Fin k`.
  boundB : Fin k → Nat
  -- Left-hand part counts `r ↦ x ↦ Nat`.
  countA : Fin k → (Fin nA → Bool) → Nat
  -- Right-hand part counts `r ↦ y ↦ Nat`.
  countB : Fin k → (Fin nB → Bool) → Nat
  -- Predicate applied to the `k`-tuple of part sums `fun r => countA r x + countB r y`.
  pred : (Fin k → Nat) → Bool
  -- Proof that `countA r x ≤ boundA r` for all `r, x`.
  hcountA : ∀ r x, countA r x ≤ boundA r
  -- Proof that `countB r y ≤ boundB r` for all `r, y`.
  hcountB : ∀ r y, countB r y ≤ boundB r

/-- Communication matrix evaluated by a `NearlySymGateSpec`. -/
def NearlySymGateSpec.eval {k nA nB : Nat} (G : NearlySymGateSpec k nA nB) :
    CommMat (Fin nA → Bool) (Fin nB → Bool) :=
  fun x y => G.pred (fun r => G.countA r x + G.countB r y)

/-- Embed any `SymGateSpec nA nB` as a `1`-nearly symmetric gate `NearlySymGateSpec 1 nA nB`. -/
def SymGateSpec.toNearlySymGateSpec1 {nA nB : Nat} (G : SymGateSpec nA nB) :
    NearlySymGateSpec 1 nA nB where
  boundA := fun _ => G.boundA
  boundB := fun _ => G.boundB
  countA := fun _ => G.countA
  countB := fun _ => G.countB
  pred := fun v => G.pred (v 0)
  hcountA _ x := G.hcountA x
  hcountB _ y := G.hcountB y

/-- Semantic agreement between `SymGateSpec.toNearlySymGateSpec1.eval` and `SymGateSpec.eval`. -/
theorem SymGateSpec.toNearlySymGateSpec1_eval {nA nB : Nat} (G : SymGateSpec nA nB) :
    G.toNearlySymGateSpec1.eval = G.eval :=
  rfl

/-- Concrete `k`-part literal-symmetric gate defined by `k` literal subsets `(varsA r, varsB r)`
with literal negations and an arbitrary `k`-tuple predicate. -/
structure PartitionNearlySymGate (k nA nB : Nat) where
  -- Left-hand variable subsets for each symmetry class `r : Fin k`.
  varsA : Fin k → Finset (Fin nA)
  -- Left-hand literal negation flags per class.
  negA : Fin k → Fin nA → Bool
  -- Right-hand variable subsets for each symmetry class `r : Fin k`.
  varsB : Fin k → Finset (Fin nB)
  -- Right-hand literal negation flags per class.
  negB : Fin k → Fin nB → Bool
  -- Predicate on the `k`-tuple of satisfied literal counts.
  pred : (Fin k → Nat) → Bool

/-- Communication matrix evaluated by a `PartitionNearlySymGate`. -/
def PartitionNearlySymGate.eval {k nA nB : Nat} (G : PartitionNearlySymGate k nA nB) :
    CommMat (Fin nA → Bool) (Fin nB → Bool) :=
  fun x y => G.pred (fun r =>
    (G.varsA r |>.filter (fun i => xor (x i) (G.negA r i))).card +
      (G.varsB r |>.filter (fun j => xor (y j) (G.negB r j))).card)

/-- Coerce any `PartitionNearlySymGate k nA nB` to `NearlySymGateSpec k nA nB` with
uniform bounds `boundA r = nA` and `boundB r = nB`. -/
def PartitionNearlySymGate.toNearlySymGateSpec {k nA nB : Nat}
    (G : PartitionNearlySymGate k nA nB) : NearlySymGateSpec k nA nB where
  boundA := fun _ => nA
  boundB := fun _ => nB
  countA := fun r x => (G.varsA r |>.filter (fun i => xor (x i) (G.negA r i))).card
  countB := fun r y => (G.varsB r |>.filter (fun j => xor (y j) (G.negB r j))).card
  pred := G.pred
  hcountA r _ := (Finset.card_filter_le _ _).trans
    ((Finset.card_le_univ (G.varsA r)).trans (Fintype.card_fin nA).le)
  hcountB r _ := (Finset.card_filter_le _ _).trans
    ((Finset.card_le_univ (G.varsB r)).trans (Fintype.card_fin nB).le)

/-- Semantic agreement between `PartitionNearlySymGate.toNearlySymGateSpec.eval` and
`PartitionNearlySymGate.eval`. -/
theorem PartitionNearlySymGate.toNearlySymGateSpec_eval {k nA nB : Nat}
    (G : PartitionNearlySymGate k nA nB) :
    G.toNearlySymGateSpec.eval = G.eval :=
  rfl

/-! ## Section 2: Matrix Rank, Distinct-Row, and Variation Compression -/

/-- Any `SymGateSpec nA nB` has at most `G.boundA + 1` distinct rows. -/
theorem symGate_distinctRows_le {nA nB : Nat} (G : SymGateSpec nA nB) :
    distinctRowCount G.eval ≤ G.boundA + 1 := by
  classical
  have hsub : Finset.univ.image G.eval ⊆
      (Finset.range (G.boundA + 1)).image (fun c y => G.pred (c + G.countB y)) := by
    intro row hrow
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hrow
    exact Finset.mem_image.mpr
      ⟨G.countA x, Finset.mem_range.mpr (Nat.lt_succ_of_le (G.hcountA x)), rfl⟩
  calc
    distinctRowCount G.eval = (Finset.univ.image G.eval).card := rfl
    _ ≤ ((Finset.range (G.boundA + 1)).image (fun c y => G.pred (c + G.countB y))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (G.boundA + 1)).card := Finset.card_image_le
    _ = G.boundA + 1 := Finset.card_range _

/-- **Universal Field Matrix Rank Compression of `SymGateSpec` (`symGate_matRank_le`):**
Over **every field `F`** (`ℝ`, `ℚ`, `ZMod p`, etc.), `(toMat01 F G.eval).rank ≤ G.boundA + 1`. -/
theorem symGate_matRank_le (F : Type*) [Field F] {nA nB : Nat} (G : SymGateSpec nA nB) :
    (toMat01 F G.eval).rank ≤ G.boundA + 1 := by
  classical
  refine rank_le_of_hasFactorRankU ⟨
    fun (t : Fin (G.boundA + 1)) x => if G.countA x = t.1 then 1 else 0,
    fun (t : Fin (G.boundA + 1)) y => boolZeroOne F (G.pred (t.1 + G.countB y)), ?_⟩
  ext x y
  simp only [toMat01, Matrix.of_apply, SymGateSpec.eval, Matrix.sum_apply, Matrix.vecMulVec_apply]
  let tx : Fin (G.boundA + 1) := ⟨G.countA x, Nat.lt_succ_of_le (G.hcountA x)⟩
  rw [Finset.sum_eq_single tx]
  · simp [tx]
  · intro t _ hne
    have hne' : G.countA x ≠ t.1 := fun h => hne (Fin.ext h.symm)
    simp [hne']
  · intro hnot
    exact absurd (Finset.mem_univ tx) hnot

/-- Distinct-row specialization for `LitSymGate nA nB`: at most `nA + 1` distinct rows. -/
theorem litSymGate_distinctRows_le {nA nB : Nat} (G : LitSymGate nA nB) :
    distinctRowCount G.eval ≤ nA + 1 :=
  symGate_distinctRows_le G.toSymGateSpec

/-- Matrix-rank specialization for `LitSymGate nA nB` over every field `F`: at most `nA + 1`. -/
theorem litSymGate_matRank_le (F : Type*) [Field F] {nA nB : Nat} (G : LitSymGate nA nB) :
    (toMat01 F G.eval).rank ≤ nA + 1 :=
  symGate_matRank_le F G.toSymGateSpec

/-- Any `ModGate m nA nB` has at most `m` distinct rows, regardless of `nA`, `nB`, or weights. -/
theorem modGate_distinctRows_le {m nA nB : Nat} (G : ModGate m nA nB) :
    distinctRowCount G.eval ≤ m := by
  classical
  have hsub : Finset.univ.image G.eval ⊆
      Finset.univ.image (fun (r : Fin m) y => G.remPred ⟨(r.1 + G.countB y) % m, Nat.mod_lt _ G.hm⟩) := by
    intro row hrow
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hrow
    refine Finset.mem_image.mpr ⟨⟨G.countA x % m, Nat.mod_lt _ G.hm⟩, Finset.mem_univ _, ?_⟩
    funext y
    simp only [ModGate.eval, Nat.mod_add_mod]
  calc
    distinctRowCount G.eval = (Finset.univ.image G.eval).card := rfl
    _ ≤ (Finset.univ.image (fun (r : Fin m) y =>
          G.remPred ⟨(r.1 + G.countB y) % m, Nat.mod_lt _ G.hm⟩)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
    _ = m := Fintype.card_fin m

/-- **Universal Field Matrix Rank Compression of `ModGate m` (`modGate_matRank_le`):**
Over every field `F`, `(toMat01 F G.eval).rank ≤ m`, independent of `nA` and `nB`. -/
theorem modGate_matRank_le (F : Type*) [Field F] {m nA nB : Nat} (G : ModGate m nA nB) :
    (toMat01 F G.eval).rank ≤ m := by
  classical
  refine rank_le_of_hasFactorRankU ⟨
    fun (r : Fin m) x => if G.countA x % m = r.1 then 1 else 0,
    fun (r : Fin m) y => boolZeroOne F (G.remPred ⟨(r.1 + G.countB y) % m, Nat.mod_lt _ G.hm⟩),
    ?_⟩
  ext x y
  simp only [toMat01, Matrix.of_apply, ModGate.eval, Matrix.sum_apply, Matrix.vecMulVec_apply]
  let rx : Fin m := ⟨G.countA x % m, Nat.mod_lt _ G.hm⟩
  rw [Finset.sum_eq_single rx]
  · simp [rx, Nat.mod_add_mod]
  · intro r _ hne
    have hne' : G.countA x % m ≠ r.1 := fun h => hne (Fin.ext h.symm)
    simp [hne']
  · intro hnot
    exact absurd (Finset.mem_univ rx) hnot

/-- Distinct-row compression for a `k`-nearly symmetric gate: at most `∏ r, (G.boundA r + 1)`. -/
theorem nearlySymGate_distinctRows_le {k nA nB : Nat} (G : NearlySymGateSpec k nA nB) :
    distinctRowCount G.eval ≤ ∏ r : Fin k, (G.boundA r + 1) := by
  classical
  let Idx := ∀ r : Fin k, Fin (G.boundA r + 1)
  let rowFn : Idx → (Fin nB → Bool) → Bool := fun t y =>
    G.pred (fun r => (t r).1 + G.countB r y)
  have hsub : Finset.univ.image G.eval ⊆ Finset.univ.image rowFn := by
    intro row hrow
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hrow
    refine Finset.mem_image.mpr
      ⟨fun r => ⟨G.countA r x, Nat.lt_succ_of_le (G.hcountA r x)⟩, Finset.mem_univ _, rfl⟩
  calc
    distinctRowCount G.eval = (Finset.univ.image G.eval).card := rfl
    _ ≤ (Finset.univ.image rowFn).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset Idx).card := Finset.card_image_le
    _ = ∏ r : Fin k, (G.boundA r + 1) := by
        rw [Finset.card_univ, Fintype.card_pi]
        refine Finset.prod_congr rfl fun r _ => Fintype.card_fin _

/-- **Universal Field Matrix Rank Compression of `NearlySymGateSpec` (`nearlySymGate_matRank_le`):**
Over every field `F`, `(toMat01 F G.eval).rank ≤ ∏ r : Fin k, (G.boundA r + 1)`. -/
theorem nearlySymGate_matRank_le (F : Type*) [Field F] {k nA nB : Nat}
    (G : NearlySymGateSpec k nA nB) :
    (toMat01 F G.eval).rank ≤ ∏ r : Fin k, (G.boundA r + 1) := by
  classical
  let Idx := ∀ r : Fin k, Fin (G.boundA r + 1)
  have hcard : Fintype.card Idx = ∏ r : Fin k, (G.boundA r + 1) := by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun r _ => Fintype.card_fin _
  let e := Fintype.equivFin Idx
  rw [← hcard]
  refine rank_le_of_hasFactorRankU ⟨
    fun t x => if (fun r => (⟨G.countA r x, Nat.lt_succ_of_le (G.hcountA r x)⟩ :
      Fin (G.boundA r + 1))) = e.symm t then 1 else 0,
    fun t y => boolZeroOne F (G.pred (fun r => (e.symm t r).1 + G.countB r y)), ?_⟩
  ext x y
  simp only [toMat01, Matrix.of_apply, NearlySymGateSpec.eval, Matrix.sum_apply,
    Matrix.vecMulVec_apply]
  let ix : Idx := fun r => ⟨G.countA r x, Nat.lt_succ_of_le (G.hcountA r x)⟩
  rw [Finset.sum_eq_single (e ix)]
  · simp [ix]
  · intro t _ hne
    have hne' : ix ≠ e.symm t := fun h => hne (e.symm_apply_eq.mp h.symm)
    simp [ix, hne']
  · intro hnot
    exact absurd (Finset.mem_univ (e ix)) hnot

/-- Uniform-bound specialization of `nearlySymGate_distinctRows_le`: when `∀ r, G.boundA r ≤ B`,
the number of distinct rows is at most `(B + 1) ^ k`. -/
theorem nearlySymGate_distinctRows_le_pow {k nA nB B : Nat} (G : NearlySymGateSpec k nA nB)
    (hB : ∀ r, G.boundA r ≤ B) :
    distinctRowCount G.eval ≤ (B + 1) ^ k := by
  refine (nearlySymGate_distinctRows_le G).trans ?_
  calc
    ∏ r : Fin k, (G.boundA r + 1) ≤ ∏ _r : Fin k, (B + 1) :=
        Finset.prod_le_prod fun r _ => Nat.add_le_add_right (hB r) 1
    _ = (B + 1) ^ k := by simp

/-- Uniform-bound specialization of `nearlySymGate_matRank_le`: when `∀ r, G.boundA r ≤ B`,
`(toMat01 F G.eval).rank ≤ (B + 1) ^ k`. -/
theorem nearlySymGate_matRank_le_pow (F : Type*) [Field F] {k nA nB B : Nat}
    (G : NearlySymGateSpec k nA nB) (hB : ∀ r, G.boundA r ≤ B) :
    (toMat01 F G.eval).rank ≤ (B + 1) ^ k := by
  refine (nearlySymGate_matRank_le F G).trans ?_
  calc
    ∏ r : Fin k, (G.boundA r + 1) ≤ ∏ _r : Fin k, (B + 1) :=
        Finset.prod_le_prod fun r _ => Nat.add_le_add_right (hB r) 1
    _ = (B + 1) ^ k := by simp

/-- Concrete `PartitionNearlySymGate` matrix-rank bound over any field `F`: at most `(nA + 1) ^ k`. -/
theorem partitionNearlySymGate_matRank_le (F : Type*) [Field F] {k nA nB : Nat}
    (G : PartitionNearlySymGate k nA nB) :
    (toMat01 F G.eval).rank ≤ (nA + 1) ^ k :=
  nearlySymGate_matRank_le_pow F G.toNearlySymGateSpec (fun _ => le_rfl)

/-- Helper: any monotone sequence `h : Fin m → Nat` bounded by `B` has at most `B` adjacent
index transitions `h i ≠ h (i + 1)`. -/
private theorem bounded_monotone_flips_le {m B : Nat} (h : Fin m → Nat)
    (hmono : Monotone h) (hb : ∀ i, h i ≤ B) :
    (Finset.univ.filter (fun i : Fin (m - 1) =>
      h ⟨i.1, by omega⟩ ≠ h ⟨i.1 + 1, by omega⟩)).card ≤ B := by
  let S := Finset.univ.filter (fun i : Fin (m - 1) =>
    h ⟨i.1, by omega⟩ ≠ h ⟨i.1 + 1, by omega⟩)
  let nextVal : Fin (m - 1) → Nat := fun i => h ⟨i.1 + 1, by omega⟩
  have hinj : Set.InjOn nextVal (S : Set (Fin (m - 1))) := by
    intro i hi j hj heq
    change h ⟨i.1 + 1, by omega⟩ = h ⟨j.1 + 1, by omega⟩ at heq
    have hsi : h ⟨i.1, by omega⟩ < h ⟨i.1 + 1, by omega⟩ :=
      lt_of_le_of_ne (hmono (Fin.mk_le_mk.mpr (Nat.le_succ i.1))) (Finset.mem_filter.mp hi).2
    have hsj : h ⟨j.1, by omega⟩ < h ⟨j.1 + 1, by omega⟩ :=
      lt_of_le_of_ne (hmono (Fin.mk_le_mk.mpr (Nat.le_succ j.1))) (Finset.mem_filter.mp hj).2
    by_contra hij
    rcases lt_or_gt_of_ne (fun hval => hij (Fin.ext hval)) with hlt | hgt
    · have hle : h ⟨i.1 + 1, by omega⟩ ≤ h ⟨j.1, by omega⟩ :=
        hmono (Fin.mk_le_mk.mpr hlt)
      omega
    · have hle : h ⟨j.1 + 1, by omega⟩ ≤ h ⟨i.1, by omega⟩ :=
        hmono (Fin.mk_le_mk.mpr hgt)
      omega
  have hsub : S.image nextVal ⊆ Finset.Icc 1 B := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hlt : h ⟨i.1, by omega⟩ < h ⟨i.1 + 1, by omega⟩ :=
      lt_of_le_of_ne (hmono (Fin.mk_le_mk.mpr (Nat.le_succ i.1))) (Finset.mem_filter.mp hi).2
    have h1 : 1 ≤ h ⟨i.1 + 1, by omega⟩ := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    exact Finset.mem_Icc.mpr ⟨h1, hb ⟨i.1 + 1, by omega⟩⟩
  calc
    S.card = (S.image nextVal).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 B).card := Finset.card_le_card hsub
    _ = B := by simp

/-- Existence of a column ordering `e : Fin (Fintype.card Y) ≃ Y` making an arbitrary
bounded function `c : Y → Nat` monotone (`i ≤ j → c (e i) ≤ c (e j)`). -/
theorem exists_monotone_colOrdering {Y : Type*} [Fintype Y] (c : Y → Nat) :
    ∃ e : Fin (Fintype.card Y) ≃ Y, Monotone (fun i => c (e i)) := by
  let eY := Fintype.equivFin Y
  let f : Fin (Fintype.card Y) → Nat := fun i => c (eY.symm i)
  refine ⟨(Tuple.sort f).trans eY.symm, fun i j hij => ?_⟩
  have h := Tuple.monotone_sort f hij
  simpa [f] using h

/-- **Krause–Waack Variation Rank of Symmetric Gates (`kw95_symGate_orderVar_le`):**
Along any column ordering sorting `Fin nB → Bool` by nondecreasing `countB y`, any gate evaluating
`pred (countA x + countB y)` has order variation at most `G.boundB` (hence `≤ nB` for `LitSymGate`).
Consequently `HasOrderVar G.eval G.boundB` holds unconditionally. -/
theorem kw95_symGate_orderVar_le {nA nB : Nat} (G : SymGateSpec nA nB) :
    HasOrderVar G.eval G.boundB := by
  obtain ⟨e, he⟩ := exists_monotone_colOrdering G.countB
  refine ⟨e, fun x => ?_⟩
  dsimp only [rowVar]
  rw [seqVariation_eq_count_flips]
  have hsub : Finset.univ.filter (fun i : Fin (Fintype.card (Fin nB → Bool) - 1) =>
        G.eval x (e ⟨i.1, by omega⟩) ≠ G.eval x (e ⟨i.1 + 1, by omega⟩)) ⊆
      Finset.univ.filter (fun i : Fin (Fintype.card (Fin nB → Bool) - 1) =>
        G.countB (e ⟨i.1, by omega⟩) ≠ G.countB (e ⟨i.1 + 1, by omega⟩)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro hceq
    exact hi (congrArg (fun b => G.pred (G.countA x + b)) hceq)
  exact (Finset.card_le_card hsub).trans (bounded_monotone_flips_le (fun i => G.countB (e i)) he
    (fun i => G.hcountB (e i)))

/-- Shared-`countB` variation-rank composition: any Boolean combiner `T` of `s` symmetric gates
sharing the same right-hand counter `countB` (`∀ j, (G j).countB = countB` and `countB y ≤ B`)
has order variation at most `s * B` and real sign-rank at most `s * B + 1`. -/
theorem kw95_sharedY_sym_orderVar_and_signRank {nA nB s B : Nat}
    (G : Fin s → SymGateSpec nA nB) (countB : (Fin nB → Bool) → Nat)
    (hc : ∀ j, (G j).countB = countB) (hB : ∀ y, countB y ≤ B)
    (T : (Fin s → Bool) → Bool) :
    HasOrderVar (fun x y => T (fun j => (G j).eval x y)) (s * B) ∧
      HasSignRank (fun x y => T (fun j => (G j).eval x y)) (s * B + 1) := by
  obtain ⟨e, he⟩ := exists_monotone_colOrdering countB
  have hrow : ∀ j x, rowVar e ((G j).eval x) ≤ B := fun j x => by
    dsimp only [rowVar]
    rw [seqVariation_eq_count_flips]
    have hsub : Finset.univ.filter (fun i : Fin (Fintype.card (Fin nB → Bool) - 1) =>
          (G j).eval x (e ⟨i.1, by omega⟩) ≠ (G j).eval x (e ⟨i.1 + 1, by omega⟩)) ⊆
        Finset.univ.filter (fun i : Fin (Fintype.card (Fin nB → Bool) - 1) =>
          countB (e ⟨i.1, by omega⟩) ≠ countB (e ⟨i.1 + 1, by omega⟩)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro hceq
      apply hi
      simp only [SymGateSpec.eval, hc j, hceq]
    exact (Finset.card_le_card hsub).trans (bounded_monotone_flips_le (fun i => countB (e i)) he
      (fun i => hB (e i)))
  exact ⟨hasOrderVar_comp_of_joint (fun j => (G j).eval) e hrow T,
    hasSignRank_comp_of_jointOrderVar (fun j => (G j).eval) e hrow T⟩

/-! ## Section 3: Depth-2 Circuit Classes (`THR ∘ SYM`, `THR ∘ NearlySym`, `THR ∘ MOD_m`, `SYM ∘ SYM`) -/

/-- Depth-2 circuit with an arbitrary-real-weight linear threshold gate (`THR`) at the top and
`size` symmetric gates (`SymGateSpec nA nB`) at the bottom. -/
structure Depth2THRSymCircuit (nA nB : Nat) where
  -- Number of bottom symmetric gates.
  size : Nat
  -- Bottom symmetric gates.
  gates : Fin size → SymGateSpec nA nB
  -- Unrestricted real top weights.
  weights : Fin size → ℝ
  -- Unrestricted real top threshold.
  threshold : ℝ

/-- Communication matrix computed by a `Depth2THRSymCircuit`. -/
noncomputable def Depth2THRSymCircuit.eval {nA nB : Nat} (C : Depth2THRSymCircuit nA nB) :
    CommMat (Fin nA → Bool) (Fin nB → Bool) :=
  fun x y => decide (C.threshold ≤ ∑ j : Fin C.size, C.weights j * boolZeroOne ℝ ((C.gates j).eval x y))

/-- Depth-2 `THR ∘ SYM` circuit whose bottom layer consists of concrete literal-subset symmetric
gates `LitSymGate nA nB`. -/
structure Depth2THRLitSymCircuit (nA nB : Nat) where
  -- Number of bottom literal-symmetric gates.
  size : Nat
  -- Bottom literal-symmetric gates.
  gates : Fin size → LitSymGate nA nB
  -- Unrestricted real top weights.
  weights : Fin size → ℝ
  -- Unrestricted real top threshold.
  threshold : ℝ

/-- Communication matrix computed by a `Depth2THRLitSymCircuit`. -/
noncomputable def Depth2THRLitSymCircuit.eval {nA nB : Nat} (C : Depth2THRLitSymCircuit nA nB) :
    CommMat (Fin nA → Bool) (Fin nB → Bool) :=
  fun x y => decide (C.threshold ≤ ∑ j : Fin C.size, C.weights j * boolZeroOne ℝ ((C.gates j).eval x y))

/-- Embed any `Depth2THRLitSymCircuit` into `Depth2THRSymCircuit` with uniform bound `nA`. -/
def Depth2THRLitSymCircuit.toDepth2THRSymCircuit {nA nB : Nat} (C : Depth2THRLitSymCircuit nA nB) :
    Depth2THRSymCircuit nA nB where
  size := C.size
  gates := fun j => (C.gates j).toSymGateSpec
  weights := C.weights
  threshold := C.threshold

/-- Semantic equality `C.toDepth2THRSymCircuit.eval = C.eval`. -/
theorem Depth2THRLitSymCircuit.toDepth2THRSymCircuit_eval {nA nB : Nat}
    (C : Depth2THRLitSymCircuit nA nB) :
    C.toDepth2THRSymCircuit.eval = C.eval :=
  rfl

/-- **Krause–Waack `THR ∘ SYM` Sign-Rank Compression (`kw95_thr_sym_signRank_le`):**
Any arbitrary-weight `Depth2THRSymCircuit` with `s` bottom gates satisfying `(C.gates j).boundA ≤ B`
has real sign-rank at most `s * (B + 1) + 1`. -/
theorem kw95_thr_sym_signRank_le {nA nB B : Nat} (C : Depth2THRSymCircuit nA nB)
    (hB : ∀ j, (C.gates j).boundA ≤ B) :
    HasSignRank C.eval (C.size * (B + 1) + 1) ∧ signRank C.eval ≤ C.size * (B + 1) + 1 := by
  have hsig : HasSignRank C.eval (C.size * (B + 1) + 1) :=
    hasSignRank_thr_of_uniform_matRank (fun j => (C.gates j).eval)
      (fun j => (symGate_matRank_le ℝ (C.gates j)).trans (Nat.add_le_add_right (hB j) 1))
      C.weights C.threshold
  exact ⟨hsig, signRank_le hsig⟩

/-- Specialization of `kw95_thr_sym_signRank_le` to `Depth2THRLitSymCircuit`:
every arbitrary-weight `THR ∘ LitSYM` circuit of size `s` has `signRank ≤ s * (nA + 1) + 1`. -/
theorem kw95_thr_litSym_signRank_le {nA nB : Nat} (C : Depth2THRLitSymCircuit nA nB) :
    HasSignRank C.eval (C.size * (nA + 1) + 1) ∧ signRank C.eval ≤ C.size * (nA + 1) + 1 :=
  kw95_thr_sym_signRank_le C.toDepth2THRSymCircuit (fun _ => le_rfl)

/-- Distinct-row Cover–Schläfli bound for `Depth2THRSymCircuit`:
at most `2 * ∑ i ∈ Finset.range (C.size * (B + 1) + 1), C(2^nB - 1, i)` distinct rows. -/
theorem kw95_thr_sym_distinctRows_le {nA nB B : Nat} (C : Depth2THRSymCircuit nA nB)
    (hB : ∀ j, (C.gates j).boundA ≤ B) :
    distinctRowCount C.eval ≤
      2 * ∑ i ∈ Finset.range (C.size * (B + 1) + 1), Nat.choose (2 ^ nB - 1) i := by
  have hm : 1 ≤ Fintype.card (Fin nB → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.one_le_two_pow
  have hrow := signRank_distinctRows_le (Nat.le_add_left 1 _) hm (kw95_thr_sym_signRank_le C hB).1
  rwa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hrow

/-- Depth-2 circuit with an arbitrary-real-weight `THR` gate on top and `size` `k`-nearly
symmetric bottom gates. -/
structure Depth2THRNearlySymCircuit (k nA nB : Nat) where
  -- Number of bottom `k`-nearly-symmetric gates.
  size : Nat
  -- Bottom `k`-nearly-symmetric gates.
  gates : Fin size → NearlySymGateSpec k nA nB
  -- Unrestricted real top weights.
  weights : Fin size → ℝ
  -- Unrestricted real top threshold.
  threshold : ℝ

/-- Communication matrix evaluated by a `Depth2THRNearlySymCircuit`. -/
noncomputable def Depth2THRNearlySymCircuit.eval {k nA nB : Nat}
    (C : Depth2THRNearlySymCircuit k nA nB) :
    CommMat (Fin nA → Bool) (Fin nB → Bool) :=
  fun x y => decide (C.threshold ≤ ∑ j : Fin C.size, C.weights j * boolZeroOne ℝ ((C.gates j).eval x y))

/-- **Krause–Waack `THR ∘ NearlySym_k` Sign-Rank Compression (`kw95_thr_nearlySym_signRank_le`):**
Every arbitrary-weight `Depth2THRNearlySymCircuit` with `∀ j r, (C.gates j).boundA r ≤ B` has
real sign-rank at most `C.size * (B + 1)^k + 1`. -/
theorem kw95_thr_nearlySym_signRank_le {k nA nB B : Nat} (C : Depth2THRNearlySymCircuit k nA nB)
    (hB : ∀ j r, (C.gates j).boundA r ≤ B) :
    HasSignRank C.eval (C.size * (B + 1) ^ k + 1) ∧ signRank C.eval ≤ C.size * (B + 1) ^ k + 1 := by
  have hsig : HasSignRank C.eval (C.size * (B + 1) ^ k + 1) :=
    hasSignRank_thr_of_uniform_matRank (fun j => (C.gates j).eval)
      (fun j => nearlySymGate_matRank_le_pow ℝ (C.gates j) (hB j))
      C.weights C.threshold
  exact ⟨hsig, signRank_le hsig⟩

/-- Depth-2 circuit with an arbitrary-real-weight `THR` gate on top and `size` modular bottom
gates `ModGate m nA nB`. -/
structure Depth2THRModCircuit (m nA nB : Nat) where
  -- Number of bottom `ModGate m` gates.
  size : Nat
  -- Bottom modular gates modulo `m`.
  gates : Fin size → ModGate m nA nB
  -- Unrestricted real top weights.
  weights : Fin size → ℝ
  -- Unrestricted real top threshold.
  threshold : ℝ

/-- Communication matrix evaluated by a `Depth2THRModCircuit`. -/
noncomputable def Depth2THRModCircuit.eval {m nA nB : Nat} (C : Depth2THRModCircuit m nA nB) :
    CommMat (Fin nA → Bool) (Fin nB → Bool) :=
  fun x y => decide (C.threshold ≤ ∑ j : Fin C.size, C.weights j * boolZeroOne ℝ ((C.gates j).eval x y))

/-- **`THR ∘ MOD_m` Sign-Rank Compression (`kw95_thr_modM_signRank_le`):**
Every arbitrary-weight `Depth2THRModCircuit m` has sign-rank at most `C.size * m + 1`, independent
of `nA` and `nB`. -/
theorem kw95_thr_modM_signRank_le {m nA nB : Nat} (C : Depth2THRModCircuit m nA nB) :
    HasSignRank C.eval (C.size * m + 1) ∧ signRank C.eval ≤ C.size * m + 1 := by
  have hsig : HasSignRank C.eval (C.size * m + 1) :=
    hasSignRank_thr_of_uniform_matRank (fun j => (C.gates j).eval)
      (fun j => modGate_matRank_le ℝ (C.gates j)) C.weights C.threshold
  exact ⟨hsig, signRank_le hsig⟩

/-- General depth-2 circuit with an arbitrary Boolean top gate `topPred` combining `size` bottom
symmetric gates `SymGateSpec nA nB` (covering `SYM ∘ SYM` as well as `ANY ∘ SYM`). -/
structure Depth2SymSymCircuit (nA nB : Nat) where
  -- Number of bottom symmetric gates.
  size : Nat
  -- Bottom symmetric gates.
  gates : Fin size → SymGateSpec nA nB
  -- Top Boolean combining predicate over the `size` bottom gate outputs.
  topPred : (Fin size → Bool) → Bool

/-- Communication matrix evaluated by a `Depth2SymSymCircuit`. -/
def Depth2SymSymCircuit.eval {nA nB : Nat} (C : Depth2SymSymCircuit nA nB) :
    CommMat (Fin nA → Bool) (Fin nB → Bool) :=
  fun x y => C.topPred (fun j => (C.gates j).eval x y)

/-- Distinct-row lower/upper bound for `Depth2SymSymCircuit`: `distinctRowCount C.eval ≤ (B + 1)^s`. -/
theorem kw95_sym_sym_distinctRows_le {nA nB B : Nat} (C : Depth2SymSymCircuit nA nB)
    (hB : ∀ j, (C.gates j).boundA ≤ B) :
    distinctRowCount C.eval ≤ (B + 1) ^ C.size :=
  thr_gateCount_lb_of_distinctRows (fun j => (C.gates j).eval)
    (fun j => (symGate_distinctRows_le (C.gates j)).trans (Nat.add_le_add_right (hB j) 1))
    C.topPred

/-- Depth-2 `MOD₂ ∘ AND₂` circuit on `(Fin n → Bool) × (Fin n → Bool)`: evaluates the XOR of `bias`
and `size` bottom literal-pair `AND₂` gates `(x (idxA j) == signA j) && (y (idxB j) == signB j)`. -/
structure Depth2Mod2And2Circuit (n : Nat) where
  -- Number of bottom `AND₂` gates.
  size : Nat
  -- Left-hand variable index for each `AND₂` gate.
  idxA : Fin size → Fin n
  -- Right-hand variable index for each `AND₂` gate.
  idxB : Fin size → Fin n
  -- Expected left-hand bit for each `AND₂` gate.
  signA : Fin size → Bool
  -- Expected right-hand bit for each `AND₂` gate.
  signB : Fin size → Bool
  -- Optional parity bias at the top `MOD₂` gate.
  bias : Bool

/-- Communication matrix evaluated by a `Depth2Mod2And2Circuit`. -/
def Depth2Mod2And2Circuit.eval {n : Nat} (C : Depth2Mod2And2Circuit n) :
    CommMat (Fin n → Bool) (Fin n → Bool) :=
  fun x y => xor C.bias (decide ((Finset.univ.filter (fun j : Fin C.size =>
    (decide (x (C.idxA j) = C.signA j) && decide (y (C.idxB j) = C.signB j)) = true)).card % 2 = 1))

/-- Convert any `Depth2Mod2And2Circuit n` into an equivalent `Depth2SymSymCircuit n n` of the
exact same size `C.size` (with every bottom gate having `boundA ≤ 1` and `boundB ≤ 1`). -/
def Depth2Mod2And2Circuit.toDepth2SymSymCircuit {n : Nat} (C : Depth2Mod2And2Circuit n) :
    Depth2SymSymCircuit n n where
  size := C.size
  gates := fun j => (and2SymGate n n (C.idxA j) (C.idxB j) (C.signA j) (C.signB j)).toSymGateSpec
  topPred := fun v => xor C.bias (decide ((Finset.univ.filter (fun j => v j = true)).card % 2 = 1))

/-- Semantic agreement between `Depth2Mod2And2Circuit.toDepth2SymSymCircuit.eval` and
`Depth2Mod2And2Circuit.eval`. -/
theorem Depth2Mod2And2Circuit.toDepth2SymSymCircuit_eval {n : Nat} (C : Depth2Mod2And2Circuit n) :
    C.toDepth2SymSymCircuit.eval = C.eval := by
  funext x y
  simp only [Depth2SymSymCircuit.eval, Depth2Mod2And2Circuit.toDepth2SymSymCircuit,
    Depth2Mod2And2Circuit.eval, LitSymGate.toSymGateSpec_eval, and2SymGate_eval]

/-! ## Section 4: Entrywise Matrix Rank and `MOD_p ∘ SYM` Compression over `ZMod p` -/

/-- Entrywise (Hadamard) product of two matrices over any multiplicative type. -/
def entrywiseMul {X Y F : Type*} [Mul F] (A B : Matrix X Y F) : Matrix X Y F :=
  Matrix.of fun x y => A x y * B x y

/-- Entrywise (`k`-th Hadamard) power of a matrix over any commutative semiring. -/
def entrywisePow {X Y F : Type*} [CommSemiring F] (A : Matrix X Y F) : Nat → Matrix X Y F
  | 0 => Matrix.of fun _ _ => 1
  | k + 1 => entrywiseMul A (entrywisePow A k)

/-- Entrywise power evaluates elementwise to `(A x y) ^ k`. -/
theorem entrywisePow_apply {X Y F : Type*} [CommSemiring F] (A : Matrix X Y F) :
    ∀ (k : Nat) (x : X) (y : Y), entrywisePow A k x y = A x y ^ k
  | 0, _, _ => by simp [entrywisePow]
  | k + 1, x, y => by
      simp [entrywisePow, entrywiseMul, entrywisePow_apply A k x y, pow_succ']

/-- **Hadamard Matrix-Rank Multiplication Bound (`entrywiseMul_matRank_le`):**
Over **every field `F`**, `(entrywiseMul A B).rank ≤ A.rank * B.rank`. -/
theorem entrywiseMul_matRank_le {X Y F : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Field F] (A B : Matrix X Y F) :
    (entrywiseMul A B).rank ≤ A.rank * B.rank := by
  obtain ⟨u, v, hA⟩ := matrix_hasFactorRankU_rank A
  obtain ⟨a, b, hB⟩ := matrix_hasFactorRankU_rank B
  let e : Fin A.rank × Fin B.rank ≃ Fin (A.rank * B.rank) := finProdFinEquiv
  refine rank_le_of_hasFactorRankU ⟨
    fun t x => u (e.symm t).1 x * a (e.symm t).2 x,
    fun t y => v (e.symm t).1 y * b (e.symm t).2 y, ?_⟩
  ext x y
  simp only [entrywiseMul, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [Equiv.sum_comp e.symm (fun p => (u p.1 x * a p.2 x) * (v p.1 y * b p.2 y))]
  rw [Fintype.sum_prod_type]
  have hAxy : A x y = ∑ r : Fin A.rank, u r x * v r y := by
    have := congrArg (fun M => M x y) hA
    simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using this
  have hBxy : B x y = ∑ s : Fin B.rank, a s x * b s y := by
    have := congrArg (fun M => M x y) hB
    simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using this
  rw [hAxy, hBxy, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **Hadamard Power Rank Bound (`entrywisePow_matRank_le`):**
Over **every field `F`**, `(entrywisePow A k).rank ≤ A.rank ^ k`. -/
theorem entrywisePow_matRank_le {X Y F : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Field F] (A : Matrix X Y F) :
    ∀ k : Nat, (entrywisePow A k).rank ≤ A.rank ^ k
  | 0 => by simpa [entrywisePow] using constMatrix_rank_le_one (1 : F)
  | k + 1 => by
      have ih := entrywisePow_matRank_le A k
      calc
        (entrywisePow A (k + 1)).rank = (entrywiseMul A (entrywisePow A k)).rank := rfl
        _ ≤ A.rank * (entrywisePow A k).rank := entrywiseMul_matRank_le A (entrywisePow A k)
        _ ≤ A.rank * A.rank ^ k := Nat.mul_le_mul_left _ ih
        _ = A.rank ^ (k + 1) := (pow_succ' (A.rank) k).symm

/-- Depth-2 `MOD_p ∘ SYM` circuit with `ZMod p`-weighted symmetric bottom gates and an arbitrary
modular acceptance predicate `acc : ZMod p → Bool` (subsuming `≠ 0`, `= 0`, `≠ r`, and `= r`). -/
structure Depth2ModPSymCircuit (p nA nB : Nat) where
  -- Number of bottom symmetric gates.
  size : Nat
  -- Bottom symmetric gates.
  gates : Fin size → SymGateSpec nA nB
  -- Modular weights over `ZMod p` for combining the bottom gate outputs.
  weights : Fin size → ZMod p
  -- Modular acceptance predicate on the weighted sum in `ZMod p`.
  acc : ZMod p → Bool

/-- Communication matrix evaluated by a `Depth2ModPSymCircuit`. -/
def Depth2ModPSymCircuit.eval {p nA nB : Nat} (C : Depth2ModPSymCircuit p nA nB) :
    CommMat (Fin nA → Bool) (Fin nB → Bool) :=
  fun x y => C.acc (∑ j : Fin C.size, C.weights j * boolZeroOne (ZMod p) ((C.gates j).eval x y))

/-- Standard `MOD_p` gate accepting iff weighted sum `≠ target (mod p)`. -/
def Depth2ModPSymCircuit.nonzero (p nA nB : Nat) (size : Nat)
    (gates : Fin size → SymGateSpec nA nB) (weights : Fin size → ZMod p) (target : ZMod p) :
    Depth2ModPSymCircuit p nA nB where
  size := size
  gates := gates
  weights := weights
  acc := fun r => decide (r ≠ target)

/-- Standard `MOD_p` gate accepting iff weighted sum `= target (mod p)`. -/
def Depth2ModPSymCircuit.eqTarget (p nA nB : Nat) (size : Nat)
    (gates : Fin size → SymGateSpec nA nB) (weights : Fin size → ZMod p) (target : ZMod p) :
    Depth2ModPSymCircuit p nA nB where
  size := size
  gates := gates
  weights := weights
  acc := fun r => decide (r = target)

/-- Helper: in `ZMod p` with `[Fact p.Prime]`, `a ^ (p - 1)` is the indicator of `a ≠ 0`. -/
private theorem zmod_pow_sub_one_eq_boolZeroOne_ne_zero {p : Nat} [Fact p.Prime] (a : ZMod p) :
    a ^ (p - 1) = boolZeroOne (ZMod p) (decide (a ≠ 0)) := by
  have hp : 1 ≤ p - 1 := Nat.sub_pos_of_lt (Fact.out : Nat.Prime p).one_lt
  by_cases ha : a = 0
  · subst ha
    rw [zero_pow (by omega : p - 1 ≠ 0)]
    simp [boolZeroOne]
  · simp [boolZeroOne, ha, ZMod.pow_card_sub_one_eq_one ha]

/-- **Sharp `ZMod p`-Rank Bound for Standard `MOD_p ∘ SYM` (`sum ≠ 0`) Circuits
(`kw95_modP_sym_nonzero_fpRank_le`):**
For prime `p` (`[Fact p.Prime]`), if `C.acc = fun r => decide (r ≠ 0)` and `∀ j, (C.gates j).boundA ≤ B`,
then `(toMat01 (ZMod p) C.eval).rank ≤ (C.size * (B + 1)) ^ (p - 1)`. -/
theorem kw95_modP_sym_nonzero_fpRank_le {p nA nB B : Nat} [Fact p.Prime]
    (C : Depth2ModPSymCircuit p nA nB)
    (hacc : C.acc = fun r => decide (r ≠ 0))
    (hB : ∀ j, (C.gates j).boundA ≤ B) :
    (toMat01 (ZMod p) C.eval).rank ≤ (C.size * (B + 1)) ^ (p - 1) := by
  let S : Matrix (Fin nA → Bool) (Fin nB → Bool) (ZMod p) :=
    ∑ j : Fin C.size, C.weights j • toMat01 (ZMod p) (C.gates j).eval
  have hSrank : S.rank ≤ C.size * (B + 1) := by
    refine (matrix_rank_sum_le Finset.univ
      (fun j => C.weights j • toMat01 (ZMod p) (C.gates j).eval)).trans ?_
    calc
      ∑ j : Fin C.size, (C.weights j • toMat01 (ZMod p) (C.gates j).eval).rank
          ≤ ∑ j : Fin C.size, (toMat01 (ZMod p) (C.gates j).eval).rank :=
            Finset.sum_le_sum fun j _ => matrix_rank_smul_leU _ _
      _ ≤ ∑ _j : Fin C.size, (B + 1) := Finset.sum_le_sum fun j _ =>
            (symGate_matRank_le (ZMod p) (C.gates j)).trans (Nat.add_le_add_right (hB j) 1)
      _ = C.size * (B + 1) := by simp
  have hMatEq : toMat01 (ZMod p) C.eval = entrywisePow S (p - 1) := by
    ext x y
    rw [entrywisePow_apply]
    simp only [toMat01, Matrix.of_apply, Depth2ModPSymCircuit.eval, hacc]
    have hSxy : S x y = ∑ j : Fin C.size, C.weights j * boolZeroOne (ZMod p) ((C.gates j).eval x y) := by
      simp [S, Matrix.sum_apply, toMat01]
    rw [← hSxy]
    exact (zmod_pow_sub_one_eq_boolZeroOne_ne_zero (S x y)).symm
  rw [hMatEq]
  exact (entrywisePow_matRank_le S (p - 1)).trans (Nat.pow_le_pow_left hSrank (p - 1))

/-- **General `MOD_p ∘ SYM` `ZMod p`-Rank Compression (`kw95_modP_sym_fpRank_le`):**
For every prime `p` (`[Fact p.Prime]`) and arbitrary acceptance predicate `C.acc : ZMod p → Bool`,
if every bottom symmetric gate has `boundA ≤ B`, then
`(toMat01 (ZMod p) C.eval).rank ≤ p * (1 + (C.size * (B + 1) + 1) ^ (p - 1))`. -/
theorem kw95_modP_sym_fpRank_le {p nA nB B : Nat} [Fact p.Prime]
    (C : Depth2ModPSymCircuit p nA nB)
    (hB : ∀ j, (C.gates j).boundA ≤ B) :
    (toMat01 (ZMod p) C.eval).rank ≤ p * (1 + (C.size * (B + 1) + 1) ^ (p - 1)) := by
  classical
  let S : Matrix (Fin nA → Bool) (Fin nB → Bool) (ZMod p) :=
    ∑ j : Fin C.size, C.weights j • toMat01 (ZMod p) (C.gates j).eval
  let J : Matrix (Fin nA → Bool) (Fin nB → Bool) (ZMod p) := Matrix.of fun _ _ => 1
  let indMat : ZMod p → Matrix (Fin nA → Bool) (Fin nB → Bool) (ZMod p) := fun r =>
    J - entrywisePow (S - r • J) (p - 1)
  have hSrank : S.rank ≤ C.size * (B + 1) := by
    refine (matrix_rank_sum_le Finset.univ
      (fun j => C.weights j • toMat01 (ZMod p) (C.gates j).eval)).trans ?_
    calc
      ∑ j : Fin C.size, (C.weights j • toMat01 (ZMod p) (C.gates j).eval).rank
          ≤ ∑ j : Fin C.size, (toMat01 (ZMod p) (C.gates j).eval).rank :=
            Finset.sum_le_sum fun j _ => matrix_rank_smul_leU _ _
      _ ≤ ∑ _j : Fin C.size, (B + 1) := Finset.sum_le_sum fun j _ =>
            (symGate_matRank_le (ZMod p) (C.gates j)).trans (Nat.add_le_add_right (hB j) 1)
      _ = C.size * (B + 1) := by simp
  have hindRank : ∀ r : ZMod p, (indMat r).rank ≤ 1 + (C.size * (B + 1) + 1) ^ (p - 1) := by
    intro r
    have hdiffRank : (S - r • J).rank ≤ C.size * (B + 1) + 1 := by
      rw [sub_eq_add_neg]
      refine (matrix_rank_add_leU S (-(r • J))).trans ?_
      rw [matrix_rank_neg_eqU]
      exact Nat.add_le_add hSrank ((matrix_rank_smul_leU r J).trans (constMatrix_rank_le_one 1))
    rw [show indMat r = J + -(entrywisePow (S - r • J) (p - 1)) from sub_eq_add_neg _ _]
    refine (matrix_rank_add_leU _ _).trans ?_
    rw [matrix_rank_neg_eqU]
    exact Nat.add_le_add (constMatrix_rank_le_one 1)
      ((entrywisePow_matRank_le (S - r • J) (p - 1)).trans (Nat.pow_le_pow_left hdiffRank (p - 1)))
  let accSet := Finset.univ.filter (fun r : ZMod p => C.acc r = true)
  have hMatEq : toMat01 (ZMod p) C.eval = ∑ r ∈ accSet, indMat r := by
    ext x y
    simp only [toMat01, Matrix.of_apply, Depth2ModPSymCircuit.eval, Matrix.sum_apply]
    let sval : ZMod p :=
      ∑ j : Fin C.size, C.weights j * boolZeroOne (ZMod p) ((C.gates j).eval x y)
    have hSxy : S x y = sval := by
      simp [S, sval, Matrix.sum_apply, toMat01]
    have hind_eval : ∀ r : ZMod p, indMat r x y = if sval = r then (1 : ZMod p) else 0 := by
      intro r
      simp only [indMat, J, Matrix.sub_apply, Matrix.of_apply, entrywisePow_apply,
        Matrix.smul_apply, smul_eq_mul, mul_one, hSxy]
      rw [zmod_pow_sub_one_eq_boolZeroOne_ne_zero (sval - r)]
      by_cases hr : sval = r
      · subst hr; simp [boolZeroOne]
      · have hne : sval - r ≠ 0 := sub_ne_zero.mpr hr
        simp [boolZeroOne, hr, hne]
    have hsum_ind : ∑ r ∈ accSet, indMat r x y =
        ∑ r ∈ accSet, (if sval = r then (1 : ZMod p) else 0) :=
      Finset.sum_congr rfl fun r _ => hind_eval r
    rw [hsum_ind]
    change boolZeroOne (ZMod p) (C.acc sval) = ∑ r ∈ accSet, (if sval = r then (1 : ZMod p) else 0)
    by_cases hacc : C.acc sval = true
    · have hmem : sval ∈ accSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hacc⟩
      rw [Finset.sum_eq_single sval]
      · simp [hacc, boolZeroOne]
      · intro r _ hne
        have hne' : sval ≠ r := fun h => hne h.symm
        simp [hne']
      · intro hnot
        exact absurd hmem hnot
    · have hfalse : C.acc sval = false := Bool.eq_false_iff.mpr hacc
      rw [hfalse]
      simp only [boolZeroOne, Bool.false_eq_true, ↓reduceIte]
      refine (Finset.sum_eq_zero fun r hr => ?_).symm
      have hne : sval ≠ r := fun h => by
        subst h
        exact hacc (Finset.mem_filter.mp hr).2
      simp [hne]
  rw [hMatEq]
  refine (matrix_rank_sum_le accSet indMat).trans ?_
  calc
    ∑ r ∈ accSet, (indMat r).rank
        ≤ ∑ _r ∈ accSet, (1 + (C.size * (B + 1) + 1) ^ (p - 1)) :=
          Finset.sum_le_sum fun r _ => hindRank r
    _ = accSet.card * (1 + (C.size * (B + 1) + 1) ^ (p - 1)) := by simp
    _ ≤ (Finset.univ : Finset (ZMod p)).card * (1 + (C.size * (B + 1) + 1) ^ (p - 1)) :=
        Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    _ = p * (1 + (C.size * (B + 1) + 1) ^ (p - 1)) := by
        rw [Finset.card_univ, ZMod.card]

end PNP.KrauseWaackSymBottomGateCore
