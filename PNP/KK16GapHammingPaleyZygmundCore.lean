/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Bobkov97DiscreteCubeIsoperimetryCore
import PNP.DeterministicQueryLiftingCore
import PNP.RandomizedQueryAndCommCore

/-!
# KK16 Core: Discrete Paley–Zygmund, Triangle Inequality Protocol, & Cosine Fourier Uniformity

This module formalizes the core discrete probability, simultaneous message passing (`SMP`), and
Fourier modular uniformity engines of Egor Klenin and Alexander Kozachinskiy, *"One-Sided Error
Communication Complexity of Gap Hamming Distance"*, *MFCS 2018* (LIPIcs Vol. 117, Art. 7,
`https://doi.org/10.4230/LIPIcs.MFCS.2018.7`; *ECCC TR16-173*, Rev. 2,
`https://eccc.weizmann.ac.il/report/2016/173/`):

1. **Gap-Hamming Promise & SMP Communication Model (`Section 1`):**
   - Defines `hammingDist`, `GapHammingPromise n L U` (`L < U ∧ U ≤ n`), `DetSMPProtocol`,
     `RandSMPProtocol`, embeddings `toDetCommProtocol` / `toRandCommProtocol` into
     `PNP.DeterministicQueryLiftingCore.DetCommProtocol` and
     `PNP.RandomizedQueryAndCommCore.RandCommProtocol`, and parallel-OR combinators `parOrSMP` and
     `ampOrSMP`.
2. **Discrete Rademacher Paley–Zygmund Inequality (`Section 2`, `MFCS Lemmas 14–15`):**
   - Proves exact finite second and fourth moments `𝔼[S_m^2] = m` and `𝔼[S_m^4] = 3 m^2 - 2 m` for
     Rademacher walks over any finite subset `A ⊆ Fin n`, yielding
     `Pr[|S_m| ≥ √(m / 2)] ≥ 1 / 12` for all `m ≥ 0` with zero measure theory.
3. **Binomial Chebyshev & Repaired Triangle Inequality Protocol (`Section 3`, `MFCS Lemmas 15–16`):**
   - Proves the `B(m, 1/b)` Chebyshev bound `Pr[X > m / (10 b)] ≥ 1 / 3` for `m / b ≥ 2`.
   - Refutes the printed constant `C = 360 / α^2 = 51840` under `√(m / 2)` scaling (`1 / 2 < 1` at
     `(L, U) = (10, 518400)`) and establishes exact `0`-error on `d(x, y) ≤ L` and `≥ 1 / 72`
     detection on `d(x, y) ≥ U` for `U ≥ 2 * tipC * L + 4` with doubled `tipC = 103680`.
4. **Cosine Fourier Modular Uniformity (`Section 4`, `MFCS Lemma 17`, zero Stirling):**
   - Proves the exact discrete Fourier identity for `Pr[∑_{j < N} Z_j ≡ k (mod m)]`, the
     elementary Taylor–exponential bound `0 ≤ cos x ≤ exp(-x^2 / 3)` on `[0, π / 2]`, and the
     unconditional modular uniformity floor `Pr[S_N ≡ k (mod m)] ≥ 5 / (7 m) > 1 / (2 m)` for all
     `m ≥ 1` and `N ≥ m^2` (`N_0 = 1, c = 1 / 2`), plus explicit counterexamples for `N < m^2`.
-/

set_option autoImplicit false

namespace PNP.KK16GapHammingPaleyZygmundCore

open scoped BigOperators
open Finset
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.RandomizedQueryAndCommCore (FinDist RandCommProtocol)
open PNP.Bobkov97 (hammingWeight)

/-! ## Section 1: Gap-Hamming Distance, Promise Guards, & SMP Protocols -/

/-- Hamming distance between two Boolean strings of length `n`. -/
def hammingDist {n : Nat} (x y : Fin n → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

/-- Hamming distance restricted to a subset `A : Finset (Fin n)` of coordinates. -/
def hammingDistSub {n : Nat} (A : Finset (Fin n)) (x y : Fin n → Bool) : Nat :=
  (A.filter fun i : Fin n => x i ≠ y i).card

/-- `hammingDist` equals `hammingWeight` of the bitwise XOR string. -/
theorem hammingDist_eq_hammingWeight_xor {n : Nat} (x y : Fin n → Bool) :
    hammingDist x y = hammingWeight (fun i => x i != y i) := by
  unfold hammingDist hammingWeight
  congr 1
  ext i
  cases x i <;> cases y i <;> simp

/-- Symmetry of Hamming distance. -/
theorem hammingDist_symm {n : Nat} (x y : Fin n → Bool) :
    hammingDist x y = hammingDist y x := by
  unfold hammingDist
  congr 1
  ext i
  simp [ne_comm]

/-- Hamming distance from a string to itself is zero. -/
@[simp]
theorem hammingDist_self {n : Nat} (x : Fin n → Bool) : hammingDist x x = 0 := by
  simp [hammingDist]

/-- Hamming distance on length-`n` strings is at most `n`. -/
theorem hammingDist_le_n {n : Nat} (x y : Fin n → Bool) : hammingDist x y ≤ n := by
  simpa [hammingDist] using (Finset.card_filter_le (Finset.univ : Finset (Fin n))
    (fun i => x i ≠ y i))

/-- Restricted Hamming distance on `A` is at most `A.card`. -/
theorem hammingDistSub_le_card {n : Nat} (A : Finset (Fin n)) (x y : Fin n → Bool) :
    hammingDistSub A x y ≤ A.card :=
  Finset.card_filter_le A _

/-- Restricted Hamming distance satisfies the triangle inequality on any subset `A`. -/
theorem hammingDistSub_triangle {n : Nat} (A : Finset (Fin n)) (x y z : Fin n → Bool) :
    hammingDistSub A x z ≤ hammingDistSub A x y + hammingDistSub A y z := by
  unfold hammingDistSub
  have hsub : A.filter (fun i => x i ≠ z i) ⊆
      A.filter (fun i => x i ≠ y i) ∪ A.filter (fun i => y i ≠ z i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_union] at hi ⊢
    by_cases hxy : x i = y i
    · right; exact ⟨hi.1, fun hyz => hi.2 (hxy.trans hyz)⟩
    · left; exact ⟨hi.1, hxy⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Hamming distance satisfies the triangle inequality. -/
theorem hammingDist_triangle {n : Nat} (x y z : Fin n → Bool) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z :=
  hammingDistSub_triangle Finset.univ x y z

/-- Absolute-value triangle inequality on restricted Hamming distances. -/
theorem abs_hammingDistSub_sub_le {n : Nat} (A : Finset (Fin n)) (x y r : Fin n → Bool) :
    Int.natAbs ((hammingDistSub A x r : ℤ) - (hammingDistSub A y r : ℤ)) ≤
      hammingDistSub A x y := by
  have h1 := hammingDistSub_triangle A x y r
  have h2 := hammingDistSub_triangle A y x r
  have hs : hammingDistSub A y x = hammingDistSub A x y := by
    unfold hammingDistSub
    congr 1; ext i; simp [ne_comm]
  rw [hs] at h2
  omega

/-- Partitioning `Fin n` by `χ : Fin n → Fin b` decomposes `hammingDist x y` as the exact sum
over blocks `j : Fin b` of restricted Hamming distances. -/
theorem sum_block_hammingDistSub_eq {n b : Nat} (χ : Fin n → Fin b) (x y : Fin n → Bool) :
    (∑ j : Fin b, hammingDistSub (Finset.univ.filter fun i => χ i = j) x y) =
      hammingDist x y := by
  classical
  unfold hammingDistSub hammingDist
  simp_rw [Finset.card_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hxy : x i ≠ y i
  · simp [hxy]
  · simp [hxy]

/-- Flipping all bits of `x` complements the Hamming distance to `n - hammingDist x y`. -/
theorem hammingDist_flip_left {n : Nat} (x y : Fin n → Bool) :
    hammingDist (fun i => !(x i)) y = n - hammingDist x y := by
  unfold hammingDist
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => !(x i) ≠ y i)
      (Finset.univ.filter fun i : Fin n => x i ≠ y i) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    cases x i <;> cases y i <;> simp_all
  have hun : (Finset.univ.filter fun i : Fin n => !(x i) ≠ y i) ∪
      (Finset.univ.filter fun i : Fin n => x i ≠ y i) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases x i <;> cases y i <;> simp
  have hsum := congrArg Finset.card hun
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hsum
  convert Nat.eq_sub_of_add_eq hsum using 2
  exact Finset.ext fun i => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i <;> cases y i <;> simp

/-- Valid Gap-Hamming Distance promise parameters: `0 ≤ L < U ≤ n`. -/
def GapHammingPromise (n L U : Nat) : Prop :=
  L < U ∧ U ≤ n

/-- Gap-Hamming Distance relation `GHD^n_{L, U}(x, y, out)`. -/
def ghdRel (n L U : Nat) (x y : Fin n → Bool) (out : Bool) : Prop :=
  (hammingDist x y ≤ L → out = false) ∧ (U ≤ hammingDist x y → out = true)

/-- Deterministic simultaneous message passing (`SMP`) protocol on `(X, Y)` emitting `α`. -/
structure DetSMPProtocol (X Y α : Type) where
  -- Number of bits Alice sends to Charlie.
  c₁ : Nat
  -- Number of bits Bob sends to Charlie.
  c₂ : Nat
  -- Alice's message encoder.
  aliceMsg : X → Fin c₁ → Bool
  -- Bob's message encoder.
  bobMsg : Y → Fin c₂ → Bool
  -- Charlie's referee output function.
  charlie : (Fin c₁ → Bool) → (Fin c₂ → Bool) → α

/-- Evaluate a deterministic SMP protocol on `(x, y)`. -/
def DetSMPProtocol.eval {X Y α : Type} (τ : DetSMPProtocol X Y α) (x : X) (y : Y) : α :=
  τ.charlie (τ.aliceMsg x) (τ.bobMsg y)

/-- Total communication cost `c₁ + c₂` of a deterministic SMP protocol. -/
def DetSMPProtocol.cost {X Y α : Type} (τ : DetSMPProtocol X Y α) : Nat :=
  τ.c₁ + τ.c₂

-- Compile Bob's `c₂`-bit message to a deterministic two-party tree.
private def buildBobTree {X Y α : Type} :
    ∀ (c₂ : Nat), (Y → Fin c₂ → Bool) → ((Fin c₂ → Bool) → α) → DetCommProtocol X Y α
  | 0, _, finish => .leaf (finish Fin.elim0)
  | k + 1, msgB, finish =>
      .bob (fun y => msgB y 0)
        (buildBobTree k (fun y i => msgB y i.succ) (fun bs => finish (Fin.cons false bs)))
        (buildBobTree k (fun y i => msgB y i.succ) (fun bs => finish (Fin.cons true bs)))

private theorem buildBobTree_eval {X Y α : Type} :
    ∀ (c₂ : Nat) (msgB : Y → Fin c₂ → Bool) (finish : (Fin c₂ → Bool) → α) (x : X) (y : Y),
      (buildBobTree c₂ msgB finish).eval x y = finish (msgB y)
  | 0, msgB, finish, _, y => by
      dsimp only [buildBobTree, DetCommProtocol.eval]
      congr 1; funext i; exact Fin.elim0 i
  | k + 1, msgB, finish, x, y => by
      dsimp only [buildBobTree, DetCommProtocol.eval]
      by_cases h0 : msgB y 0 = true
      · simp only [h0, ↓reduceIte]
        rw [buildBobTree_eval k]
        congr 1; funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [h0]
        · simp
      · have h0f : msgB y 0 = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte]
        rw [buildBobTree_eval k]
        congr 1; funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [h0f]
        · simp

private theorem buildBobTree_ccCost {X Y α : Type} :
    ∀ (c₂ : Nat) (msgB : Y → Fin c₂ → Bool) (finish : (Fin c₂ → Bool) → α),
      (buildBobTree (X := X) c₂ msgB finish).ccCost = c₂
  | 0, _, _ => rfl
  | k + 1, msgB, finish => by
      dsimp only [buildBobTree, DetCommProtocol.ccCost]
      rw [buildBobTree_ccCost k, buildBobTree_ccCost k, max_self]

-- Compile Alice's `c₁`-bit message followed by an arbitrary Bob continuation tree.
private def buildAliceTree {X Y α : Type} :
    ∀ (c₁ : Nat), (X → Fin c₁ → Bool) → ((Fin c₁ → Bool) → DetCommProtocol X Y α) →
      DetCommProtocol X Y α
  | 0, _, next => next Fin.elim0
  | k + 1, msgA, next =>
      .alice (fun x => msgA x 0)
        (buildAliceTree k (fun x i => msgA x i.succ) (fun as => next (Fin.cons false as)))
        (buildAliceTree k (fun x i => msgA x i.succ) (fun as => next (Fin.cons true as)))

private theorem buildAliceTree_eval {X Y α : Type} :
    ∀ (c₁ : Nat) (msgA : X → Fin c₁ → Bool)
      (next : (Fin c₁ → Bool) → DetCommProtocol X Y α) (x : X) (y : Y),
      (buildAliceTree c₁ msgA next).eval x y = (next (msgA x)).eval x y
  | 0, msgA, next, x, y => by
      dsimp only [buildAliceTree]
      congr 2; funext i; exact Fin.elim0 i
  | k + 1, msgA, next, x, y => by
      dsimp only [buildAliceTree, DetCommProtocol.eval]
      by_cases h0 : msgA x 0 = true
      · simp only [h0, ↓reduceIte]
        rw [buildAliceTree_eval k]
        congr 2; funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [h0]
        · simp
      · have h0f : msgA x 0 = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte]
        rw [buildAliceTree_eval k]
        congr 2; funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [h0f]
        · simp

private theorem buildAliceTree_ccCost {X Y α : Type} :
    ∀ (c₁ : Nat) (msgA : X → Fin c₁ → Bool)
      (next : (Fin c₁ → Bool) → DetCommProtocol X Y α) (c₂ : Nat),
      (∀ as, (next as).ccCost = c₂) → (buildAliceTree c₁ msgA next).ccCost = c₁ + c₂
  | 0, _, next, c₂, h => by simp [buildAliceTree, h Fin.elim0]
  | k + 1, msgA, next, c₂, h => by
      dsimp only [buildAliceTree, DetCommProtocol.ccCost]
      rw [buildAliceTree_ccCost k _ _ c₂ (fun as => h _),
        buildAliceTree_ccCost k _ _ c₂ (fun as => h _), max_self]
      omega

/-- Embed a deterministic SMP protocol `τ` into a standard `DetCommProtocol` by having Alice
send `τ.c₁` bits and then Bob send `τ.c₂` bits. -/
def DetSMPProtocol.toDetCommProtocol {X Y α : Type} (τ : DetSMPProtocol X Y α) :
    DetCommProtocol X Y α :=
  buildAliceTree τ.c₁ τ.aliceMsg fun as => buildBobTree τ.c₂ τ.bobMsg (τ.charlie as)

/-- `DetSMPProtocol.toDetCommProtocol` preserves evaluation identically on all inputs. -/
theorem DetSMPProtocol.toDetCommProtocol_eval {X Y α : Type} (τ : DetSMPProtocol X Y α)
    (x : X) (y : Y) : τ.toDetCommProtocol.eval x y = τ.eval x y := by
  dsimp only [toDetCommProtocol, eval]
  rw [buildAliceTree_eval, buildBobTree_eval]

/-- `DetSMPProtocol.toDetCommProtocol` preserves exact communication cost `c₁ + c₂`. -/
theorem DetSMPProtocol.toDetCommProtocol_ccCost {X Y α : Type} (τ : DetSMPProtocol X Y α) :
    τ.toDetCommProtocol.ccCost = τ.cost := by
  dsimp only [toDetCommProtocol, cost]
  exact buildAliceTree_ccCost τ.c₁ τ.aliceMsg _ τ.c₂ fun as => buildBobTree_ccCost _ _ _

/-- Public-coin randomized SMP protocol: a finite distribution over `DetSMPProtocol X Y α`. -/
abbrev RandSMPProtocol (X Y α : Type) := FinDist (DetSMPProtocol X Y α)

/-- Worst-case communication cost over all deterministic SMP protocols in the support of `P`. -/
def RandSMPProtocol.cost {X Y α : Type} (P : RandSMPProtocol X Y α) : Nat :=
  P.entries.foldr (fun e acc => max e.2.cost acc) 0

/-- Every support element of `P` has cost at most `P.cost`. -/
theorem RandSMPProtocol.cost_le_cost {X Y α : Type} (P : RandSMPProtocol X Y α) :
    ∀ e ∈ P.entries, e.2.cost ≤ P.cost := by
  dsimp only [RandSMPProtocol.cost]
  induction P.entries with
  | nil => intro _ h; cases h
  | cons a rest ih =>
      intro e he
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp he with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih e hrest) (Nat.le_max_right _ _)

/-- Upper bound criterion for `RandSMPProtocol.cost`. -/
theorem RandSMPProtocol.cost_le_of_all {X Y α : Type} (P : RandSMPProtocol X Y α) (c : Nat)
    (h : ∀ e ∈ P.entries, e.2.cost ≤ c) : P.cost ≤ c := by
  dsimp only [RandSMPProtocol.cost]
  have haux : ∀ L : List (ℝ × DetSMPProtocol X Y α), (∀ e ∈ L, e.2.cost ≤ c) →
      L.foldr (fun e acc => max e.2.cost acc) 0 ≤ c := by
    intro L
    induction L with
    | nil => intro _; exact Nat.zero_le c
    | cons a rest ih =>
        intro hL
        simp only [List.foldr_cons]
        exact max_le (hL a List.mem_cons_self) (ih fun e he => hL e (List.mem_cons_of_mem a he))
  exact haux P.entries h

/-- Probability that `P : RandSMPProtocol X Y α` outputs a specific value `out : α` on `(x, y)`. -/
noncomputable def RandSMPProtocol.outProb {X Y α : Type} [DecidableEq α]
    (P : RandSMPProtocol X Y α) (x : X) (y : Y) (out : α) : ℝ :=
  P.expect fun τ => if τ.eval x y = out then 1 else 0

/-- Embed `RandSMPProtocol` into `RandCommProtocol` preserving communication cost and output law. -/
def RandSMPProtocol.toRandCommProtocol {X Y α : Type} (P : RandSMPProtocol X Y α) :
    RandCommProtocol X Y α :=
  P.map DetSMPProtocol.toDetCommProtocol

/-- `RandSMPProtocol.toRandCommProtocol` preserves worst-case communication cost identically. -/
theorem RandSMPProtocol.toRandCommProtocol_cost {X Y α : Type} (P : RandSMPProtocol X Y α) :
    P.toRandCommProtocol.cost ≤ P.cost := by
  refine RandCommProtocol.cost_le_of_all _ _ fun e he => ?_
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  rw [DetSMPProtocol.toDetCommProtocol_ccCost]
  exact P.cost_le_cost e₀ he₀

/-- `RandSMPProtocol.toRandCommProtocol` preserves error probability on any Boolean function `F`. -/
theorem RandSMPProtocol.toRandCommProtocol_fnErrProb {X Y α : Type} [DecidableEq α]
    (P : RandSMPProtocol X Y α) (F : X → Y → α) (x : X) (y : Y) :
    P.toRandCommProtocol.fnErrProb F x y =
      P.expect (fun τ => if τ.eval x y = F x y then 0 else 1) := by
  classical
  dsimp only [RandCommProtocol.fnErrProb, toRandCommProtocol]
  rw [FinDist.expect_map]
  refine P.expect_congr fun e _ => ?_
  rw [DetSMPProtocol.toDetCommProtocol_eval]
  simp

/-- One-sided `0`-error (`R^{0, ∥}_ε`) SMP complexity predicate for `GHD^n_{L, U}`: zero error on
inputs at distance `≤ L` and error at most `ε` on inputs at distance `≥ U`. -/
def HasZeroSidedSMPCost (n L U : Nat) (ε : ℝ) (c : Nat) : Prop :=
  ∃ P : RandSMPProtocol (Fin n → Bool) (Fin n → Bool) Bool,
    P.cost ≤ c ∧
    (∀ x y, hammingDist x y ≤ L → P.outProb x y false = 1) ∧
    (∀ x y, U ≤ hammingDist x y → P.outProb x y false ≤ ε)

/-- One-sided `0`-error (`R^0_ε`) interactive communication complexity predicate for `GHD^n_{L, U}`. -/
def HasZeroSidedCCCost (n L U : Nat) (ε : ℝ) (c : Nat) : Prop :=
  ∃ P : RandCommProtocol (Fin n → Bool) (Fin n → Bool) Bool,
    P.cost ≤ c ∧
    (∀ x y, hammingDist x y ≤ L → P.fnErrProb (fun _ _ => false) x y = 0) ∧
    (∀ x y, U ≤ hammingDist x y → P.fnErrProb (fun _ _ => true) x y ≤ ε)

/-- One-sided `1`-error (`R^1_ε`) interactive communication complexity predicate for `GHD^n_{L, U}`:
error at most `ε` on inputs at distance `≤ L` and zero error on inputs at distance `≥ U`. -/
def HasOneSidedOneCCCost (n L U : Nat) (ε : ℝ) (c : Nat) : Prop :=
  ∃ P : RandCommProtocol (Fin n → Bool) (Fin n → Bool) Bool,
    P.cost ≤ c ∧
    (∀ x y, hammingDist x y ≤ L → P.fnErrProb (fun _ _ => false) x y ≤ ε) ∧
    (∀ x y, U ≤ hammingDist x y → P.fnErrProb (fun _ _ => true) x y = 0)

/-- Any `HasZeroSidedSMPCost` witness induces a `HasZeroSidedCCCost` witness of the same cost. -/
theorem hasZeroSidedCCCost_of_smp {n L U : Nat} {ε : ℝ} {c : Nat}
    (h : HasZeroSidedSMPCost n L U ε c) : HasZeroSidedCCCost n L U ε c := by
  obtain ⟨P, hcost, h0, h1⟩ := h
  refine ⟨P.toRandCommProtocol, le_trans P.toRandCommProtocol_cost hcost, fun x y hxy => ?_,
    fun x y hxy => ?_⟩
  · rw [P.toRandCommProtocol_fnErrProb]
    have hexp : P.expect (fun τ => if τ.eval x y = false then (1 : ℝ) else 0) = 1 := h0 x y hxy
    have hsum1 : P.expect (fun τ => (if τ.eval x y = false then (0 : ℝ) else 1) +
        (if τ.eval x y = false then 1 else 0)) = 1 := by
      trans P.expect (fun _ => (1 : ℝ))
      · refine P.expect_congr fun e _ => ?_
        cases e.2.eval x y <;> norm_num
      · exact P.expect_const 1
    have hadd : P.expect (fun τ => (if τ.eval x y = false then (0 : ℝ) else 1) +
        (if τ.eval x y = false then 1 else 0)) =
        P.expect (fun τ => if τ.eval x y = false then (0 : ℝ) else 1) +
        P.expect (fun τ => if τ.eval x y = false then 1 else 0) := by
      dsimp only [FinDist.expect]
      induction P.entries with
      | nil => simp
      | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    linarith
  · rw [P.toRandCommProtocol_fnErrProb]
    refine le_trans (le_of_eq ?_) (h1 x y hxy)
    dsimp only [RandSMPProtocol.outProb]
    refine P.expect_congr fun e _ => ?_
    cases e.2.eval x y <;> simp

/-- Concatenate two bit vectors `Fin a → Bool` and `Fin b → Bool`. -/
def appendBits {a b : Nat} (f : Fin a → Bool) (g : Fin b → Bool) : Fin (a + b) → Bool :=
  fun i => if h : i.val < a then f ⟨i.val, h⟩ else g ⟨i.val - a, by omega⟩

/-- Extract the prefix `Fin a → Bool` from `Fin (a + b) → Bool`. -/
def takeLeftBits {a b : Nat} (h : Fin (a + b) → Bool) : Fin a → Bool :=
  fun i => h ⟨i.val, by omega⟩

/-- Extract the suffix `Fin b → Bool` from `Fin (a + b) → Bool`. -/
def takeRightBits {a b : Nat} (h : Fin (a + b) → Bool) : Fin b → Bool :=
  fun i => h ⟨a + i.val, by omega⟩

/-- Left projection recovers the first factor of `appendBits`. -/
@[simp]
theorem takeLeftBits_appendBits {a b : Nat} (f : Fin a → Bool) (g : Fin b → Bool) :
    takeLeftBits (appendBits f g) = f := by
  funext i
  simp [takeLeftBits, appendBits, i.isLt]

/-- Right projection recovers the second factor of `appendBits`. -/
@[simp]
theorem takeRightBits_appendBits {a b : Nat} (f : Fin a → Bool) (g : Fin b → Bool) :
    takeRightBits (appendBits f g) = g := by
  funext i
  simp [takeRightBits, appendBits]

/-- Parallel OR of two deterministic SMP protocols. -/
def parOrDetSMP {X Y : Type} (τ₁ τ₂ : DetSMPProtocol X Y Bool) : DetSMPProtocol X Y Bool where
  c₁ := τ₁.c₁ + τ₂.c₁
  c₂ := τ₁.c₂ + τ₂.c₂
  aliceMsg := fun x => appendBits (τ₁.aliceMsg x) (τ₂.aliceMsg x)
  bobMsg := fun y => appendBits (τ₁.bobMsg y) (τ₂.bobMsg y)
  charlie := fun a b =>
    τ₁.charlie (takeLeftBits a) (takeLeftBits b) ||
    τ₂.charlie (takeRightBits a) (takeRightBits b)

/-- `parOrDetSMP` evaluates to the logical OR of the two sub-protocols. -/
@[simp]
theorem parOrDetSMP_eval {X Y : Type} (τ₁ τ₂ : DetSMPProtocol X Y Bool) (x : X) (y : Y) :
    (parOrDetSMP τ₁ τ₂).eval x y = (τ₁.eval x y || τ₂.eval x y) := by
  simp [DetSMPProtocol.eval, parOrDetSMP]

/-- Cost of `parOrDetSMP` equals the sum of the two costs. -/
theorem parOrDetSMP_cost {X Y : Type} (τ₁ τ₂ : DetSMPProtocol X Y Bool) :
    (parOrDetSMP τ₁ τ₂).cost = τ₁.cost + τ₂.cost := by
  dsimp only [DetSMPProtocol.cost, parOrDetSMP]
  omega

/-- Parallel OR of two public-coin randomized SMP protocols. -/
def parOrSMP {X Y : Type} (P₁ P₂ : RandSMPProtocol X Y Bool) : RandSMPProtocol X Y Bool :=
  (P₁.prod P₂).map (fun p => parOrDetSMP p.1 p.2)

/-- Cost of `parOrSMP` is at most the sum of the component costs. -/
theorem parOrSMP_cost_le {X Y : Type} (P₁ P₂ : RandSMPProtocol X Y Bool) :
    (parOrSMP P₁ P₂).cost ≤ P₁.cost + P₂.cost := by
  refine RandSMPProtocol.cost_le_of_all _ _ fun e he => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨e₁, he₁, hm⟩ := List.mem_flatMap.mp hp
  obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hm
  rw [parOrDetSMP_cost]
  exact Nat.add_le_add (P₁.cost_le_cost e₁ he₁) (P₂.cost_le_cost e₂ he₂)

/-- `parOrSMP` multiplies the `false` output probabilities on every `(x, y)`. -/
theorem parOrSMP_outProb_false {X Y : Type} (P₁ P₂ : RandSMPProtocol X Y Bool) (x : X) (y : Y) :
    (parOrSMP P₁ P₂).outProb x y false = P₁.outProb x y false * P₂.outProb x y false := by
  dsimp only [RandSMPProtocol.outProb, parOrSMP]
  rw [FinDist.expect_map, FinDist.expect_prod]
  have hterm : ∀ τ₁ τ₂ : DetSMPProtocol X Y Bool,
      (if (parOrDetSMP τ₁ τ₂).eval x y = false then (1 : ℝ) else 0) =
      (if τ₁.eval x y = false then 1 else 0) * (if τ₂.eval x y = false then 1 else 0) := by
    intro τ₁ τ₂
    rw [parOrDetSMP_eval]
    cases τ₁.eval x y <;> cases τ₂.eval x y <;> norm_num
  have h1 : (P₁.expect fun a => P₂.expect fun b =>
      if (parOrDetSMP a b).eval x y = false then (1 : ℝ) else 0) =
      P₁.expect fun a => (if a.eval x y = false then (1 : ℝ) else 0) * P₂.outProb x y false := by
    refine P₁.expect_congr fun e₁ _ => ?_
    dsimp only [RandSMPProtocol.outProb]
    rw [← P₂.expect_const_mul]
    refine P₂.expect_congr fun e₂ _ => hterm e₁.2 e₂.2
  rw [h1]
  dsimp only [RandSMPProtocol.outProb]
  have h2 : (P₁.expect fun a => (if a.eval x y = false then (1 : ℝ) else 0) *
      P₂.expect fun τ => if τ.eval x y = false then 1 else 0) =
      P₁.expect fun a => (P₂.expect fun τ => if τ.eval x y = false then 1 else 0) *
        (if a.eval x y = false then 1 else 0) :=
    P₁.expect_congr fun e₁ _ => mul_comm _ _
  rw [h2, P₁.expect_const_mul, mul_comm]

/-- `k`-fold parallel OR amplification of a randomized Boolean SMP protocol. -/
def ampOrSMP {X Y : Type} (P : RandSMPProtocol X Y Bool) : Nat → RandSMPProtocol X Y Bool
  | 0 => FinDist.pure ⟨0, 0, fun _ => Fin.elim0, fun _ => Fin.elim0, fun _ _ => false⟩
  | k + 1 => parOrSMP P (ampOrSMP P k)

/-- Cost of `ampOrSMP P k` is at most `k * P.cost`. -/
theorem ampOrSMP_cost_le {X Y : Type} (P : RandSMPProtocol X Y Bool) :
    ∀ k : Nat, (ampOrSMP P k).cost ≤ k * P.cost
  | 0 => by
      refine RandSMPProtocol.cost_le_of_all _ (0 * P.cost) fun e he => ?_
      simp only [ampOrSMP, FinDist.pure, List.mem_singleton] at he
      rw [he]; simp [DetSMPProtocol.cost]
  | k + 1 => by
      refine le_trans (parOrSMP_cost_le P (ampOrSMP P k)) ?_
      have ih := ampOrSMP_cost_le P k
      rw [Nat.succ_mul]
      omega

/-- `ampOrSMP P k` raises the `false` output probability to the `k`-th power. -/
theorem ampOrSMP_outProb_false {X Y : Type} (P : RandSMPProtocol X Y Bool) (x : X) (y : Y) :
    ∀ k : Nat, (ampOrSMP P k).outProb x y false = (P.outProb x y false) ^ k
  | 0 => by
      dsimp only [ampOrSMP, RandSMPProtocol.outProb]
      rw [FinDist.expect_pure]
      simp [DetSMPProtocol.eval]
  | k + 1 => by
      dsimp only [ampOrSMP]
      rw [parOrSMP_outProb_false, ampOrSMP_outProb_false P x y k, pow_succ']

/-- `outProb` of any Boolean SMP protocol lies in `[0, 1]`. -/
theorem RandSMPProtocol.outProb_bounds {X Y α : Type} [DecidableEq α]
    (P : RandSMPProtocol X Y α) (x : X) (y : Y) (out : α) :
    0 ≤ P.outProb x y out ∧ P.outProb x y out ≤ 1 := by
  dsimp only [RandSMPProtocol.outProb]
  constructor
  · trans P.expect (fun _ => (0 : ℝ))
    · exact (P.expect_const 0).symm.le
    · exact P.expect_le_expect fun e _ => by split_ifs <;> norm_num
  · trans P.expect (fun _ => (1 : ℝ))
    · exact P.expect_le_expect fun e _ => by split_ifs <;> norm_num
    · exact (P.expect_const 1).le

/-- If `P` outputs `false` with probability `1`, then `parOrSMP` preserves probability `1` when
both inputs have probability `1`, and `ampOrSMP` preserves probability `1`. -/
theorem ampOrSMP_outProb_false_one {X Y : Type} (P : RandSMPProtocol X Y Bool) (x : X) (y : Y)
    (h1 : P.outProb x y false = 1) (k : Nat) :
    (ampOrSMP P k).outProb x y false = 1 := by
  rw [ampOrSMP_outProb_false, h1, one_pow]

/-- Uniform finite distribution `unifFinDist α` as a `FinDist α`. -/
noncomputable def unifFinDist (α : Type) [Fintype α] [Nonempty α] : FinDist α where
  entries := (Finset.univ : Finset α).toList.map fun a => ((Fintype.card α : ℝ)⁻¹, a)
  nonneg := by
    intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one := by
    rw [List.map_map]
    have hsum : ((Finset.univ : Finset α).toList.map
        ((fun e : ℝ × α => e.1) ∘ fun a : α => ((Fintype.card α : ℝ)⁻¹, a))).sum =
        ∑ _i : α, (Fintype.card α : ℝ)⁻¹ := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hsum]
    simp [Finset.sum_const, nsmul_eq_mul]

/-- Expectation under `unifFinDist α` equals the uniform finite average. -/
theorem unifFinDist_expect {α : Type} [Fintype α] [Nonempty α] (g : α → ℝ) :
    (unifFinDist α).expect g = (∑ a : α, g a) / (Fintype.card α : ℝ) := by
  dsimp only [FinDist.expect, unifFinDist]
  rw [List.map_map]
  have hsum : ((Finset.univ : Finset α).toList.map
      ((fun e : ℝ × α => e.1 * g e.2) ∘ fun a : α => ((Fintype.card α : ℝ)⁻¹, a))).sum =
      ∑ a : α, (Fintype.card α : ℝ)⁻¹ * g a := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsum, ← Finset.mul_sum, inv_mul_eq_div]

/-- Probability of an event under `unifFinDist α` equals `|filter| / |α|`. -/
theorem unifFinDist_prob {α : Type} [Fintype α] [Nonempty α] (P : α → Bool) :
    (unifFinDist α).prob P =
      ((Finset.univ.filter fun a => P a = true).card : ℝ) / (Fintype.card α : ℝ) := by
  dsimp only [FinDist.prob]
  rw [unifFinDist_expect, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  cases P a <;> simp

/-- Exponential amplification bound: if `1 - P.outProb x y false ≥ δ` (`0 ≤ δ ≤ 1`) and
`1 ≤ k * δ`, then `(ampOrSMP P k).outProb x y false ≤ 1 / 2`. -/
theorem ampOrSMP_err_le_half {X Y : Type} (P : RandSMPProtocol X Y Bool) (x : X) (y : Y)
    {δ : ℝ} (_hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1) (hdet : P.outProb x y false ≤ 1 - δ)
    {k : Nat} (hk : 1 ≤ (k : ℝ) * δ) :
    (ampOrSMP P k).outProb x y false ≤ 1 / 2 := by
  rw [ampOrSMP_outProb_false]
  have hnn : 0 ≤ P.outProb x y false := (P.outProb_bounds x y false).1
  have hexp : 1 - δ ≤ Real.exp (-δ) := by
    have h := Real.add_one_le_exp (-δ)
    linarith
  have hpow : (P.outProb x y false) ^ k ≤ (Real.exp (-δ)) ^ k :=
    pow_le_pow_left₀ hnn (le_trans hdet hexp) k
  rw [← Real.exp_nat_mul] at hpow
  have hneg : (k : ℝ) * (-δ) ≤ -1 := by linarith
  have hle_e : Real.exp ((k : ℝ) * (-δ)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr hneg
  have he_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hinv : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have h1 : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he_gt.le
    linarith
  exact le_trans (le_trans hpow hle_e) hinv

/-- Encode a natural number `v < 2 ^ c` as its `c`-bit binary expansion. -/
def natToBits (c v : Nat) : Fin c → Bool :=
  fun i => Nat.testBit v i.val

/-- Decode a `c`-bit vector back to a natural number `< 2 ^ c`. -/
def bitsToNat : ∀ (c : Nat), (Fin c → Bool) → Nat
  | 0, _ => 0
  | c + 1, f => (if f 0 then 1 else 0) + 2 * bitsToNat c (fun i => f i.succ)

/-- `bitsToNat` strictly inverts `natToBits` for all `v < 2 ^ c`. -/
theorem bitsToNat_natToBits : ∀ (c v : Nat), v < 2 ^ c → bitsToNat c (natToBits c v) = v
  | 0, v, hv => by simp at hv; simp [bitsToNat, hv]
  | c + 1, v, hv => by
      dsimp only [bitsToNat]
      have hsucc : (fun i : Fin c => natToBits (c + 1) v i.succ) = natToBits c (v / 2) := by
        funext i
        simp [natToBits, Nat.testBit_div_two]
      rw [hsucc, bitsToNat_natToBits c (v / 2) (by rw [Nat.pow_succ'] at hv; omega)]
      have h0 : natToBits (c + 1) v 0 = decide (v % 2 = 1) := by
        simp [natToBits, Nat.testBit_zero]
      rw [h0]
      have hdm := Nat.div_add_mod v 2
      by_cases hv2 : v % 2 = 1 <;> simp [hv2] <;> omega

/-! ## Section 2: Discrete Rademacher Paley–Zygmund (`MFCS Lemmas 14–15`) -/

/-- Rademacher random walk `S_A(r) = ∑_{i ∈ A} (±1)` indexed by `A : Finset (Fin n)`. -/
def rademacherWalk {n : Nat} (A : Finset (Fin n)) (r : Fin n → Bool) : ℤ :=
  ∑ i ∈ A, if r i then (1 : ℤ) else -1

-- Helper lemma: conditioning on a single coordinate outside `A` averages odd powers to zero.
private theorem sum_cube_flip_factor {n : Nat} (A : Finset (Fin n)) {a : Fin n} (ha : a ∉ A)
    (g : (Fin n → Bool) → ℝ)
    (hg : ∀ r₁ r₂ : Fin n → Bool, (∀ i ∈ A, r₁ i = r₂ i) → g r₁ = g r₂) :
    (∑ r : Fin n → Bool, g r * (if r a then (1 : ℝ) else -1)) = 0 := by
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun r i => if i = a then !(r i) else r i
      invFun := fun r i => if i = a then !(r i) else r i
      left_inv := fun r => by funext i; by_cases h : i = a <;> simp [h]
      right_inv := fun r => by funext i; by_cases h : i = a <;> simp [h] }
  have hneg : ∑ r : Fin n → Bool, g r * (if r a then (1 : ℝ) else -1) =
      ∑ r : Fin n → Bool, -(g r * (if r a then (1 : ℝ) else -1)) := by
    calc
      ∑ r : Fin n → Bool, g r * (if r a then (1 : ℝ) else -1)
          = ∑ r : Fin n → Bool, g (flip r) * (if (flip r) a then (1 : ℝ) else -1) :=
            (Equiv.sum_comp flip _).symm
      _ = ∑ r : Fin n → Bool, -(g r * (if r a then (1 : ℝ) else -1)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have hga : g (flip r) = g r := hg (flip r) r fun i hi => by
              have hne : i ≠ a := fun h => ha (h ▸ hi)
              simp [flip, hne]
            rw [hga]
            cases hrav : r a <;> simp [flip, hrav]
  rw [Finset.sum_neg_distrib] at hneg
  linarith

-- Helper: `rademacherWalk A r` depends only on `r` restricted to `A`.
private theorem rademacherWalk_eq_of_agree {n : Nat} (A : Finset (Fin n)) (r₁ r₂ : Fin n → Bool)
    (h : ∀ i ∈ A, r₁ i = r₂ i) : rademacherWalk A r₁ = rademacherWalk A r₂ := by
  unfold rademacherWalk
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i hi]

/-- Exact second and fourth moments of a Rademacher walk over `Fin n → Bool`:
`∑_r S_A(r)^2 = 2^n * |A|` and `∑_r S_A(r)^4 = 2^n * (3 |A|^2 - 2 |A|)`. -/
theorem rademacherWalk_moments {n : Nat} (A : Finset (Fin n)) :
    (∑ r : Fin n → Bool, ((rademacherWalk A r : ℤ) : ℝ) ^ 2) =
      (2 ^ n : ℝ) * (A.card : ℝ) ∧
    (∑ r : Fin n → Bool, ((rademacherWalk A r : ℤ) : ℝ) ^ 4) =
      (2 ^ n : ℝ) * (3 * (A.card : ℝ) ^ 2 - 2 * (A.card : ℝ)) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
      simp [rademacherWalk]
  | @insert a A ha ih =>
      have hsplit : ∀ r : Fin n → Bool,
          ((rademacherWalk (insert a A) r : ℤ) : ℝ) =
            ((rademacherWalk A r : ℤ) : ℝ) + (if r a then (1 : ℝ) else -1) := by
        intro r
        unfold rademacherWalk
        rw [Finset.sum_insert ha]
        push_cast
        cases r a <;> simp [add_comm]
      have hsq_step : ∀ r : Fin n → Bool,
          ((rademacherWalk (insert a A) r : ℤ) : ℝ) ^ 2 =
            ((rademacherWalk A r : ℤ) : ℝ) ^ 2 +
            2 * ((rademacherWalk A r : ℤ) : ℝ) * (if r a then (1 : ℝ) else -1) + 1 := by
        intro r
        rw [hsplit r]
        have h1 : (if r a then (1 : ℝ) else -1) ^ 2 = 1 := by cases r a <;> norm_num
        nlinarith [h1]
      have h4_step : ∀ r : Fin n → Bool,
          ((rademacherWalk (insert a A) r : ℤ) : ℝ) ^ 4 =
            ((rademacherWalk A r : ℤ) : ℝ) ^ 4 +
            6 * ((rademacherWalk A r : ℤ) : ℝ) ^ 2 + 1 +
            (4 * ((rademacherWalk A r : ℤ) : ℝ) ^ 3 + 4 * ((rademacherWalk A r : ℤ) : ℝ)) *
              (if r a then (1 : ℝ) else -1) := by
        intro r
        rw [hsplit r]
        cases _hra : r a <;> simp <;> ring
      have hodd1 : (∑ r : Fin n → Bool, ((rademacherWalk A r : ℤ) : ℝ) *
          (if r a then (1 : ℝ) else -1)) = 0 :=
        sum_cube_flip_factor A ha _ fun r₁ r₂ hr => by
          congr 1; exact_mod_cast rademacherWalk_eq_of_agree A r₁ r₂ hr
      have hodd3 : (∑ r : Fin n → Bool,
          (4 * ((rademacherWalk A r : ℤ) : ℝ) ^ 3 + 4 * ((rademacherWalk A r : ℤ) : ℝ)) *
            (if r a then (1 : ℝ) else -1)) = 0 :=
        sum_cube_flip_factor A ha _ fun r₁ r₂ hr => by
          have := rademacherWalk_eq_of_agree A r₁ r₂ hr
          rw [this]
      have h2n : (∑ _r : Fin n → Bool, (1 : ℝ)) = (2 ^ n : ℝ) := by
        simp [Finset.card_univ]
      constructor
      · simp_rw [hsq_step, Finset.sum_add_distrib]
        have h2mul : (∑ r : Fin n → Bool,
            2 * ((rademacherWalk A r : ℤ) : ℝ) * (if r a then (1 : ℝ) else -1)) = 0 := by
          have : ∀ r : Fin n → Bool,
              2 * ((rademacherWalk A r : ℤ) : ℝ) * (if r a then (1 : ℝ) else -1) =
                2 * (((rademacherWalk A r : ℤ) : ℝ) * (if r a then (1 : ℝ) else -1)) := by
            intro r; ring
          simp_rw [this, ← Finset.mul_sum, hodd1, mul_zero]
        rw [ih.1, h2mul, h2n, Finset.card_insert_of_notMem ha]
        push_cast
        ring
      · simp_rw [h4_step, Finset.sum_add_distrib]
        rw [hodd3, add_zero, ← Finset.mul_sum, ih.2, ih.1, h2n, Finset.card_insert_of_notMem ha]
        push_cast
        ring

/-- **Discrete Rademacher Paley–Zygmund (`MFCS Lemma 14` replacement, `0`-BB):**
For every `A : Finset (Fin n)`, under uniform `r ∈ {0, 1}^n`,
`Pr[|S_A(r)| ≥ √(|A| / 2)] ≥ 1 / 12` (equivalently `Pr[S_A(r)^2 ≥ |A| / 2] ≥ 1 / 12`). -/
theorem rademacherWalk_paley_zygmund {n : Nat} (A : Finset (Fin n)) :
    (1 / 12 : ℝ) ≤
      ((Finset.univ.filter fun r : Fin n → Bool =>
        (A.card : ℝ) / 2 ≤ ((rademacherWalk A r : ℤ) : ℝ) ^ 2).card : ℝ) / (2 ^ n : ℝ) := by
  classical
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  by_cases hA0 : A.card = 0
  · have hAll : (Finset.univ.filter fun r : Fin n → Bool =>
        (A.card : ℝ) / 2 ≤ ((rademacherWalk A r : ℤ) : ℝ) ^ 2) = Finset.univ := by
      ext r
      simp [hA0, sq_nonneg]
    rw [hAll, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [div_self h2n_pos.ne']
    norm_num
  · have hm_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
    obtain ⟨hm2, hm4⟩ := rademacherWalk_moments A
    let G : Finset (Fin n → Bool) :=
      Finset.univ.filter fun r : Fin n → Bool =>
        (A.card : ℝ) / 2 ≤ ((rademacherWalk A r : ℤ) : ℝ) ^ 2
    let B : Finset (Fin n → Bool) := Finset.univ \ G
    have hsplit : ∑ r : Fin n → Bool, ((rademacherWalk A r : ℤ) : ℝ) ^ 2 =
        (∑ r ∈ G, ((rademacherWalk A r : ℤ) : ℝ) ^ 2) +
        (∑ r ∈ B, ((rademacherWalk A r : ℤ) : ℝ) ^ 2) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hB_le : ∑ r ∈ B, ((rademacherWalk A r : ℤ) : ℝ) ^ 2 ≤
        (2 ^ n : ℝ) * ((A.card : ℝ) / 2) := by
      have hpt : ∀ r ∈ B, ((rademacherWalk A r : ℤ) : ℝ) ^ 2 ≤ (A.card : ℝ) / 2 := by
        intro r hr
        have hnot : r ∉ G := (Finset.mem_sdiff.mp hr).2
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact hnot.le
      calc
        ∑ r ∈ B, ((rademacherWalk A r : ℤ) : ℝ) ^ 2 ≤ ∑ _r ∈ B, (A.card : ℝ) / 2 :=
          Finset.sum_le_sum hpt
        _ = (B.card : ℝ) * ((A.card : ℝ) / 2) := by simp
        _ ≤ (2 ^ n : ℝ) * ((A.card : ℝ) / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : B.card ≤ (Finset.univ : Finset (Fin n → Bool)).card :=
              Finset.card_le_univ B
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
            exact_mod_cast hle
    have hG_ge : (2 ^ n : ℝ) * ((A.card : ℝ) / 2) ≤
        ∑ r ∈ G, ((rademacherWalk A r : ℤ) : ℝ) ^ 2 := by
      linarith [hm2]
    -- Cauchy–Schwarz on `G`: `(∑_G S^2)^2 ≤ |G| * ∑_G S^4`.
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq G
      (fun _ => (1 : ℝ)) (fun r => ((rademacherWalk A r : ℤ) : ℝ) ^ 2)
    have hones : ∑ _r ∈ G, (1 : ℝ) ^ 2 = (G.card : ℝ) := by simp
    have hG4 : ∑ r ∈ G, (((rademacherWalk A r : ℤ) : ℝ) ^ 2) ^ 2 ≤
        ∑ r : Fin n → Bool, ((rademacherWalk A r : ℤ) : ℝ) ^ 4 := by
      have hpow4 : ∀ r, (((rademacherWalk A r : ℤ) : ℝ) ^ 2) ^ 2 =
          ((rademacherWalk A r : ℤ) : ℝ) ^ 4 := fun r => by ring
      simp_rw [hpow4]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
        positivity
    have hm4_le : ∑ r : Fin n → Bool, ((rademacherWalk A r : ℤ) : ℝ) ^ 4 ≤
        (2 ^ n : ℝ) * (3 * (A.card : ℝ) ^ 2) := by
      rw [hm4]
      nlinarith
    have hsq_ge : ((2 ^ n : ℝ) * ((A.card : ℝ) / 2)) ^ 2 ≤
        (G.card : ℝ) * ((2 ^ n : ℝ) * (3 * (A.card : ℝ) ^ 2)) := by
      have h1 : ((2 ^ n : ℝ) * ((A.card : ℝ) / 2)) ^ 2 ≤
          (∑ r ∈ G, ((rademacherWalk A r : ℤ) : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hG_ge 2
      have h2 : (∑ r ∈ G, (1 : ℝ) * ((rademacherWalk A r : ℤ) : ℝ) ^ 2) =
          ∑ r ∈ G, ((rademacherWalk A r : ℤ) : ℝ) ^ 2 := by
        simp
      rw [hones, h2] at hcs
      have h3 : (G.card : ℝ) * ∑ r ∈ G, (((rademacherWalk A r : ℤ) : ℝ) ^ 2) ^ 2 ≤
          (G.card : ℝ) * ((2 ^ n : ℝ) * (3 * (A.card : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (le_trans hG4 hm4_le) (Nat.cast_nonneg _)
      exact le_trans h1 (le_trans hcs h3)
    rw [le_div_iff₀ h2n_pos]
    have hm2_pos : 0 < (2 ^ n : ℝ) * (A.card : ℝ) ^ 2 := by positivity
    nlinarith

/-- Distributional correspondence between `d(x_A, r_A) - d(y_A, r_A)` and `rademacherWalk`:
under uniform `r ∈ {0, 1}^n`, `Pr[|d(x_A, r_A) - d(y_A, r_A)| ≥ √(|A ∩ diff| / 2)] ≥ 1 / 12`. -/
theorem hammingDiffSub_paley_zygmund {n : Nat} (A : Finset (Fin n)) (x y : Fin n → Bool) :
    let D := A.filter fun i => x i ≠ y i
    (1 / 12 : ℝ) ≤
      ((Finset.univ.filter fun r : Fin n → Bool =>
        (D.card : ℝ) / 2 ≤
          ((hammingDistSub A x r : ℝ) - (hammingDistSub A y r : ℝ)) ^ 2).card : ℝ) /
        (2 ^ n : ℝ) := by
  intro D
  let σ : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun r i => if x i = r i then false else true
      invFun := fun r i => if r i then !(x i) else x i
      left_inv := fun r => by
        funext i; cases hxi : x i <;> cases hri : r i <;> simp [hxi, hri]
      right_inv := fun r => by
        funext i; cases hxi : x i <;> cases hri : r i <;> simp [hxi, hri] }
  have hdiff_eq : ∀ r : Fin n → Bool,
      ((hammingDistSub A x r : ℤ) - (hammingDistSub A y r : ℤ)) =
        rademacherWalk D (σ r) := by
    intro r
    unfold hammingDistSub rademacherWalk
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∑ i ∈ A,
        ((if x i ≠ r i then (1 : ℤ) else 0) - (if y i ≠ r i then (1 : ℤ) else 0)) =
        ∑ i ∈ D, ((if x i ≠ r i then (1 : ℤ) else 0) - (if y i ≠ r i then (1 : ℤ) else 0)) +
        ∑ i ∈ A \ D,
          ((if x i ≠ r i then (1 : ℤ) else 0) - (if y i ≠ r i then (1 : ℤ) else 0)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hzero : ∑ i ∈ A \ D,
        ((if x i ≠ r i then (1 : ℤ) else 0) - (if y i ≠ r i then (1 : ℤ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hnot : x i = y i := by
        by_contra hne
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hne⟩)
      simp [hnot]
    rw [hsplit, hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hxy : x i ≠ y i := (Finset.mem_filter.mp hi).2
    cases hx : x i <;> cases hy : y i <;> cases hr : r i <;> simp_all [σ]
  have hcard : (Finset.univ.filter fun r : Fin n → Bool =>
      (D.card : ℝ) / 2 ≤ ((hammingDistSub A x r : ℝ) - (hammingDistSub A y r : ℝ)) ^ 2).card =
      (Finset.univ.filter fun r : Fin n → Bool =>
        (D.card : ℝ) / 2 ≤ ((rademacherWalk D r : ℤ) : ℝ) ^ 2).card := by
    refine Finset.card_bij (fun r _ => σ r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have hcast : (hammingDistSub A x r : ℝ) - (hammingDistSub A y r : ℝ) =
          ((rademacherWalk D (σ r) : ℤ) : ℝ) := by
        exact_mod_cast hdiff_eq r
      rw [← hcast]
      exact hr
    · intro r₁ _ r₂ _ h
      exact σ.injective h
    · intro r' hr'
      refine ⟨σ.symm r', ?_, σ.apply_symm_apply r'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
      have hcast : (hammingDistSub A x (σ.symm r') : ℝ) -
          (hammingDistSub A y (σ.symm r') : ℝ) = ((rademacherWalk D r' : ℤ) : ℝ) := by
        have h1 := hdiff_eq (σ.symm r')
        rw [σ.apply_symm_apply] at h1
        exact_mod_cast h1
      rw [hcast]
      exact hr'
  rw [hcard]
  exact rademacherWalk_paley_zygmund D

/-! ## Section 3: Binomial Chebyshev & Repaired Triangle Inequality Protocol -/

/-- **Binomial `B(m, 1/b)` Chebyshev Lower Tail (`MFCS Lemma 16`):**
For any coordinate set `D : Finset (Fin n)` and `b ≥ 1` with `(D.card : ℝ) / b ≥ 2`, and any fixed
block `j : Fin b`, the uniform random partition `χ : Fin n → Fin b` puts strictly more than
`|D| / (10 b)` elements of `D` into block `j` with probability at least `1 / 3`. -/
theorem binomial_chebyshev_tenth {n b : Nat} (hb : 1 ≤ b) (D : Finset (Fin n)) (j : Fin b)
    (hm : 2 ≤ (D.card : ℝ) / (b : ℝ)) :
    (1 / 3 : ℝ) ≤
      ((Finset.univ.filter fun χ : Fin n → Fin b =>
        (D.card : ℝ) / (10 * (b : ℝ)) <
          ((D.filter fun i => χ i = j).card : ℝ)).card : ℝ) /
        ((b ^ n : Nat) : ℝ) := by
  classical
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hbn_pos : (0 : ℝ) < ((b ^ n : Nat) : ℝ) := by positivity
  let μ : ℝ := (D.card : ℝ) / (b : ℝ)
  let Z (i : Fin n) (χ : Fin n → Fin b) : ℝ :=
    (if χ i = j then (1 : ℝ) else 0) - 1 / (b : ℝ)
  have hZ_sum_single : ∀ (i : Fin n) (χ : Fin n → Fin b),
      (∑ c : Fin b, Z i (Function.update χ i c)) = 0 := by
    intro i χ
    have hupd : ∀ c : Fin b,
        Z i (Function.update χ i c) = (if c = j then (1 : ℝ) else 0) - 1 / (b : ℝ) := by
      intro c; simp [Z]
    simp only [hupd, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hb_pos.ne']
    ring
  have hZ_orthog : ∀ (i₁ i₂ : Fin n), i₁ ≠ i₂ →
      (∑ χ : Fin n → Fin b, Z i₁ χ * Z i₂ χ) = 0 := by
    intro i₁ i₂ hne
    let σ : (Fin n → Fin b) × Fin b ≃ (Fin n → Fin b) × Fin b :=
      { toFun := fun χc => (Function.update χc.1 i₁ χc.2, χc.1 i₁)
        invFun := fun χc => (Function.update χc.1 i₁ χc.2, χc.1 i₁)
        left_inv := fun ⟨χ, c⟩ => Prod.ext (by funext k; by_cases hk : k = i₁ <;> simp [hk]) (by simp)
        right_inv := fun ⟨χ, c⟩ => Prod.ext (by funext k; by_cases hk : k = i₁ <;> simp [hk]) (by simp) }
    have hsum_b : (b : ℝ) * ∑ χ : Fin n → Fin b, Z i₁ χ * Z i₂ χ = 0 := by
      calc
        (b : ℝ) * ∑ χ : Fin n → Fin b, Z i₁ χ * Z i₂ χ
            = ∑ χc : (Fin n → Fin b) × Fin b, Z i₁ χc.1 * Z i₂ χc.1 := by
              rw [Fintype.sum_prod_type]
              simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Finset.mul_sum]
        _ = ∑ χc : (Fin n → Fin b) × Fin b, Z i₁ (σ χc).1 * Z i₂ (σ χc).1 :=
              (Equiv.sum_comp σ _).symm
        _ = ∑ χ : Fin n → Fin b, ∑ c : Fin b,
              Z i₁ (Function.update χ i₁ c) * Z i₂ (Function.update χ i₁ c) := by
              rw [Fintype.sum_prod_type]
              rfl
        _ = ∑ χ : Fin n → Fin b, Z i₂ χ * ∑ c : Fin b, Z i₁ (Function.update χ i₁ c) := by
              refine Finset.sum_congr rfl fun χ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              have hz2 : Z i₂ (Function.update χ i₁ c) = Z i₂ χ := by
                simp [Z, Function.update_of_ne hne.symm]
              rw [hz2, mul_comm]
        _ = 0 := by
              simp_rw [hZ_sum_single, mul_zero, Finset.sum_const_zero]
    exact (mul_eq_zero.mp hsum_b).resolve_left hb_pos.ne'
  have hZ_sq : ∀ i : Fin n,
      (∑ χ : Fin n → Fin b, (Z i χ) ^ 2) =
        ((b ^ n : Nat) : ℝ) * ((1 / (b : ℝ)) * (1 - 1 / (b : ℝ))) := by
    intro i
    let σ : (Fin n → Fin b) × Fin b ≃ (Fin n → Fin b) × Fin b :=
      { toFun := fun χc => (Function.update χc.1 i χc.2, χc.1 i)
        invFun := fun χc => (Function.update χc.1 i χc.2, χc.1 i)
        left_inv := fun ⟨χ, c⟩ => Prod.ext (by funext k; by_cases hk : k = i <;> simp [hk]) (by simp)
        right_inv := fun ⟨χ, c⟩ => Prod.ext (by funext k; by_cases hk : k = i <;> simp [hk]) (by simp) }
    have hsum_b : (b : ℝ) * ∑ χ : Fin n → Fin b, (Z i χ) ^ 2 =
        (b : ℝ) * (((b ^ n : Nat) : ℝ) * ((1 / (b : ℝ)) * (1 - 1 / (b : ℝ)))) := by
      calc
        (b : ℝ) * ∑ χ : Fin n → Fin b, (Z i χ) ^ 2
            = ∑ χc : (Fin n → Fin b) × Fin b, (Z i χc.1) ^ 2 := by
              rw [Fintype.sum_prod_type]
              simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Finset.mul_sum]
        _ = ∑ χc : (Fin n → Fin b) × Fin b, (Z i (σ χc).1) ^ 2 :=
              (Equiv.sum_comp σ _).symm
        _ = ∑ χ : Fin n → Fin b, ∑ c : Fin b, (Z i (Function.update χ i c)) ^ 2 := by
              rw [Fintype.sum_prod_type]; rfl
        _ = ∑ _χ : Fin n → Fin b, (1 - 1 / (b : ℝ)) := by
              refine Finset.sum_congr rfl fun χ _ => ?_
              have hterm : ∀ c : Fin b, (Z i (Function.update χ i c)) ^ 2 =
                  (if c = j then 1 - 2 / (b : ℝ) else 0) + (1 / (b : ℝ)) ^ 2 := by
                intro c; (by_cases hc : c = j <;> simp [Z, hc]); ring
              simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hb_pos.ne']
              ring
        _ = ((b ^ n : Nat) : ℝ) * (1 - 1 / (b : ℝ)) := by
              simp [Finset.card_univ]; ring
        _ = (b : ℝ) * (((b ^ n : Nat) : ℝ) * ((1 / (b : ℝ)) * (1 - 1 / (b : ℝ)))) := by
              field_simp [hb_pos.ne']
    exact mul_left_cancel₀ hb_pos.ne' hsum_b
  have hvar : (∑ χ : Fin n → Fin b,
      (((D.filter fun i => χ i = j).card : ℝ) - μ) ^ 2) ≤
      ((b ^ n : Nat) : ℝ) * μ := by
    have hdiff_eq : ∀ χ : Fin n → Fin b,
        ((D.filter fun i => χ i = j).card : ℝ) - μ = ∑ i ∈ D, Z i χ := by
      intro χ
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [apply_ite (Nat.cast : Nat → ℝ), Nat.cast_one, Nat.cast_zero]
      simp_rw [Z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcard : (D.card : ℝ) * (1 / (b : ℝ)) = μ := by dsimp only [μ]; ring
      rw [hcard]
    simp_rw [hdiff_eq]
    have hsq_exp : ∀ χ : Fin n → Fin b,
        (∑ i ∈ D, Z i χ) ^ 2 = ∑ i₁ ∈ D, ∑ i₂ ∈ D, Z i₁ χ * Z i₂ χ := by
      intro χ; rw [sq, Finset.sum_mul_sum]
    simp_rw [hsq_exp]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Fin b)))]
    have hdiag : ∑ i₁ ∈ D, ∑ i₂ ∈ D, ∑ χ : Fin n → Fin b, Z i₁ χ * Z i₂ χ =
        ∑ i₁ ∈ D, ∑ χ : Fin n → Fin b, (Z i₁ χ) ^ 2 := by
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      have hi1 : i₁ ∈ D := ‹_›
      rw [Finset.sum_eq_single i₁]
      · simp_rw [sq]
      · intro i₂ _ hne; exact hZ_orthog i₁ i₂ hne.symm
      · intro hnot; exact absurd hi1 hnot
    rw [hdiag]
    simp_rw [hZ_sq]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hle1 : (1 - 1 / (b : ℝ)) ≤ 1 := by
      have : 0 ≤ 1 / (b : ℝ) := by positivity
      linarith
    have hprod_le : (1 / (b : ℝ)) * (1 - 1 / (b : ℝ)) ≤ 1 / (b : ℝ) := by
      calc (1 / (b : ℝ)) * (1 - 1 / (b : ℝ)) ≤ (1 / (b : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = 1 / (b : ℝ) := mul_one _
    calc (D.card : ℝ) * (((b ^ n : Nat) : ℝ) * ((1 / (b : ℝ)) * (1 - 1 / (b : ℝ))))
        ≤ (D.card : ℝ) * (((b ^ n : Nat) : ℝ) * (1 / (b : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = ((b ^ n : Nat) : ℝ) * μ := by dsimp only [μ]; ring
  let Bad : Finset (Fin n → Fin b) :=
    Finset.univ.filter fun χ : Fin n → Fin b =>
      ((D.filter fun i => χ i = j).card : ℝ) ≤ (D.card : ℝ) / (10 * (b : ℝ))
  have hbad_bound : (Bad.card : ℝ) * ((81 / 100 : ℝ) * μ ^ 2) ≤ ((b ^ n : Nat) : ℝ) * μ := by
    have hpt : ∀ χ ∈ Bad,
        (81 / 100 : ℝ) * μ ^ 2 ≤ (((D.filter fun i => χ i = j).card : ℝ) - μ) ^ 2 := by
      intro χ hχ
      have hle : ((D.filter fun i => χ i = j).card : ℝ) ≤ μ / 10 := by
        have h1 := (Finset.mem_filter.mp hχ).2
        have h2 : (D.card : ℝ) / (10 * (b : ℝ)) = μ / 10 := by dsimp only [μ]; ring
        linarith
      have hμ_nn : 0 ≤ μ := by dsimp only [μ]; positivity
      nlinarith
    calc (Bad.card : ℝ) * ((81 / 100 : ℝ) * μ ^ 2)
        = ∑ _χ ∈ Bad, (81 / 100 : ℝ) * μ ^ 2 := by simp
      _ ≤ ∑ χ ∈ Bad, (((D.filter fun i => χ i = j).card : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ χ : Fin n → Fin b, (((D.filter fun i => χ i = j).card : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ ≤ ((b ^ n : Nat) : ℝ) * μ := hvar
  have hμ_pos : 0 < μ := by dsimp only [μ] at hm ⊢; linarith
  have hbad_frac : (Bad.card : ℝ) / ((b ^ n : Nat) : ℝ) ≤ 2 / 3 := by
    rw [div_le_iff₀ hbn_pos]
    have hμ2 : 2 ≤ μ := hm
    have hmu_quad : (3 / 2 : ℝ) * μ ≤ (81 / 100 : ℝ) * μ ^ 2 := by nlinarith
    have h1 : (Bad.card : ℝ) * ((3 / 2 : ℝ) * μ) ≤ (Bad.card : ℝ) * ((81 / 100 : ℝ) * μ ^ 2) :=
      mul_le_mul_of_nonneg_left hmu_quad (Nat.cast_nonneg _)
    have h2 : (Bad.card : ℝ) * ((3 / 2 : ℝ) * μ) ≤ ((b ^ n : Nat) : ℝ) * μ :=
      le_trans h1 hbad_bound
    have h3 : ((Bad.card : ℝ) * (3 / 2 : ℝ)) * μ ≤ ((b ^ n : Nat) : ℝ) * μ := by
      linarith
    have h4 : (Bad.card : ℝ) * (3 / 2 : ℝ) ≤ ((b ^ n : Nat) : ℝ) :=
      le_of_mul_le_mul_right h3 hμ_pos
    linarith
  have hcomp : Bad.card + (Finset.univ.filter fun χ : Fin n → Fin b =>
      (D.card : ℝ) / (10 * (b : ℝ)) < ((D.filter fun i => χ i = j).card : ℝ)).card =
      (b ^ n : Nat) := by
    have hun : Bad ∪ (Finset.univ.filter fun χ : Fin n → Fin b =>
        (D.card : ℝ) / (10 * (b : ℝ)) < ((D.filter fun i => χ i = j).card : ℝ)) = Finset.univ := by
      ext χ
      simp only [Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt _ _
    have hdisj : Disjoint Bad (Finset.univ.filter fun χ : Fin n → Fin b =>
        (D.card : ℝ) / (10 * (b : ℝ)) < ((D.filter fun i => χ i = j).card : ℝ)) := by
      rw [Finset.disjoint_left]
      intro χ h1 h2
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      linarith
    have hcard := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin] at hcard
    exact hcard
  have hcomp_real : (Bad.card : ℝ) + ((Finset.univ.filter fun χ : Fin n → Fin b =>
      (D.card : ℝ) / (10 * (b : ℝ)) < ((D.filter fun i => χ i = j).card : ℝ)).card : ℝ) =
      ((b ^ n : Nat) : ℝ) := by
    exact_mod_cast hcomp
  rw [le_div_iff₀ hbn_pos]
  rw [div_le_iff₀ hbn_pos] at hbad_frac
  linarith

/-- Doubled Triangle Inequality Protocol constant `tipC = 720 / (1/12)^2 = 103,680`. -/
def tipC : Nat := 103680

/-- Printed constant `360 / (1/12)^2 = 51,840` before doubling. -/
def tipCPrinted : Nat := 51840

/-- Number of blocks `b = ⌈tipC * L^2 / U + 1⌉` in the Triangle Inequality Protocol. -/
def tipBlocks (L U : Nat) : Nat :=
  (tipC * L ^ 2 + U - 1) / U + 1

/-- Printed block count `⌈51840 * L^2 / U + 1⌉` with un-doubled `tipCPrinted`. -/
def tipBlocksPrinted (L U : Nat) : Nat :=
  (tipCPrinted * L ^ 2 + U - 1) / U + 1

/-- Explicit refutation of the printed constant `C = 360 / α^2 = 51,840` under `√(m / 2)`
Paley–Zygmund scaling (`α = 1 / 12`): at `(L, U) = (10, 518,400)`, `(α/6)^2 * b * U / 20` equals
`11/20 < 1` times `L^2` (strictly `< L^2`). -/
theorem printedC_refutation_witness :
    let L := 10
    let U := 518400
    let b := tipBlocksPrinted L U
    b = 11 ∧ ((1 / 72 : ℝ) * Real.sqrt ((b : ℝ) * (U : ℝ) / 20)) ^ 2 < (L : ℝ) ^ 2 ∧
      (1 / 2 : ℝ) * 1 < 1 := by
  refine ⟨by decide, ?_, by norm_num⟩
  have hb : tipBlocksPrinted 10 518400 = 11 := by decide
  rw [hb]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  norm_num

/-- `tipBlocks L U` is always at least `1`. -/
theorem tipBlocks_pos (L U : Nat) : 1 ≤ tipBlocks L U := by
  dsimp only [tipBlocks]
  exact Nat.succ_pos _

/-- Strict lower bound `(tipBlocks L U : ℝ) > tipC * L^2 / U` whenever `1 ≤ U`. -/
theorem tipBlocks_gt_real (L U : Nat) (hU : 1 ≤ U) :
    (tipC : ℝ) * (L : ℝ) ^ 2 / (U : ℝ) < (tipBlocks L U : ℝ) := by
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU
  have hdiv : tipC * L ^ 2 < U * ((tipC * L ^ 2 + U - 1) / U + 1) := by
    have hlt : tipC * L ^ 2 + U - 1 < U * ((tipC * L ^ 2 + U - 1) / U + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have h := Nat.lt_div_mul_add (a := tipC * L ^ 2 + U - 1) hU
      nlinarith
    omega
  have hdivR : ((tipC : ℝ) * (L : ℝ) ^ 2) < (U : ℝ) * (tipBlocks L U : ℝ) := by
    dsimp only [tipBlocks]
    exact_mod_cast hdiv
  exact (div_lt_iff₀ hU_pos).mpr (by linarith)

/-- Upper bound `tipBlocks L U ≤ tipC * L^2 / U + 2` whenever `1 ≤ U`. -/
theorem tipBlocks_le_real (L U : Nat) (hU : 1 ≤ U) :
    (tipBlocks L U : ℝ) ≤ (tipC : ℝ) * (L : ℝ) ^ 2 / (U : ℝ) + 2 := by
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU
  have hdm : ((tipC * L ^ 2 + U - 1) / U) * U ≤ tipC * L ^ 2 + U - 1 :=
    Nat.div_mul_le_self _ _
  have hnat : tipBlocks L U * U ≤ tipC * L ^ 2 + 2 * U := by
    dsimp only [tipBlocks]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hreal : (tipBlocks L U : ℝ) * (U : ℝ) ≤ (tipC : ℝ) * (L : ℝ) ^ 2 + 2 * (U : ℝ) := by
    exact_mod_cast hnat
  have hdiv : (tipBlocks L U : ℝ) ≤ ((tipC : ℝ) * (L : ℝ) ^ 2 + 2 * (U : ℝ)) / (U : ℝ) :=
    (le_div_iff₀ hU_pos).mpr hreal
  calc (tipBlocks L U : ℝ) ≤ ((tipC : ℝ) * (L : ℝ) ^ 2 + 2 * (U : ℝ)) / (U : ℝ) := hdiv
    _ = (tipC : ℝ) * (L : ℝ) ^ 2 / (U : ℝ) + 2 := by field_simp [hU_pos.ne']

/-- When `U ≥ 2 * tipC * L + 4` and `L < U`, `2 * tipBlocks L U ≤ U` holds for all `L ≥ 0`. -/
theorem two_mul_tipBlocks_le {L U : Nat} (hLU : L < U) (hU : 2 * tipC * L + 4 ≤ U) :
    2 * tipBlocks L U ≤ U := by
  dsimp only [tipBlocks]
  by_cases hL0 : L = 0
  · subst hL0
    have hdiv : (tipC * 0 ^ 2 + U - 1) / U = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv]; omega
  · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
    have hsq : L ^ 2 ≤ L * (U - 1) := by
      have : L ≤ U - 1 := by omega
      rw [sq]
      exact Nat.mul_le_mul_left L this
    have hmul : tipC * L ^ 2 + U - 1 < (tipC * L + 1) * U := by
      have h1 : tipC * L ^ 2 ≤ tipC * (L * (U - 1)) := Nat.mul_le_mul_left tipC hsq
      have h2 : tipC * (L * (U - 1)) = tipC * L * U - tipC * L := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc]
      have h3 : 1 ≤ tipC * L := by dsimp only [tipC]; nlinarith
      have h4 : (tipC * L + 1) * U = tipC * L * U + U := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hdiv : (tipC * L ^ 2 + U - 1) / U ≤ tipC * L := by
      have hlt : tipC * L ^ 2 + U - 1 < U * (tipC * L + 1) := by
        rw [Nat.mul_comm U (tipC * L + 1)]
        exact hmul
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)
    rw [Nat.mul_assoc 2 tipC L] at hU
    omega

/-- Doubled `tipC = 103,680` guarantees `(1 / 72) * √(b * d / 20) > L` whenever `U ≤ d`. -/
theorem tipC_threshold_strict {L U d : Nat} (hU : 1 ≤ U) (hd : U ≤ d) :
    (L : ℝ) < (1 / 72 : ℝ) * Real.sqrt ((tipBlocks L U : ℝ) * (d : ℝ) / 20) := by
  have hb_gt : (tipC : ℝ) * (L : ℝ) ^ 2 / (U : ℝ) < (tipBlocks L U : ℝ) :=
    tipBlocks_gt_real L U hU
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU
  have hd_ge : (U : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hprod : (tipC : ℝ) * (L : ℝ) ^ 2 < (tipBlocks L U : ℝ) * (d : ℝ) := by
    calc (tipC : ℝ) * (L : ℝ) ^ 2
        = ((tipC : ℝ) * (L : ℝ) ^ 2 / (U : ℝ)) * (U : ℝ) := by field_simp [hU_pos.ne']
      _ < (tipBlocks L U : ℝ) * (U : ℝ) := mul_lt_mul_of_pos_right hb_gt hU_pos
      _ ≤ (tipBlocks L U : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hd_ge (by positivity)
  have hsq : (L : ℝ) ^ 2 < ((1 / 72 : ℝ) * Real.sqrt ((tipBlocks L U : ℝ) * (d : ℝ) / 20)) ^ 2 := by
    have hnn : (0 : ℝ) ≤ (tipBlocks L U : ℝ) * (d : ℝ) / 20 := by positivity
    rw [mul_pow, Real.sq_sqrt hnn]
    have hCeq : (tipC : ℝ) = 103680 := by norm_num [tipC]
    rw [hCeq] at hprod
    linarith
  have hR_pos : 0 ≤ (1 / 72 : ℝ) * Real.sqrt ((tipBlocks L U : ℝ) * (d : ℝ) / 20) := by positivity
  nlinarith [Nat.cast_nonneg (α := ℝ) L]

/-- Deterministic Triangle Inequality Protocol instance for fixed coins `(χ, r)`. -/
def tipDetProto (n L U : Nat) (χ : Fin n → Fin (tipBlocks L U)) (r : Fin n → Bool) :
    DetSMPProtocol (Fin n → Bool) (Fin n → Bool) Bool where
  c₁ := tipBlocks L U * Nat.clog 2 (n + 1)
  c₂ := tipBlocks L U * Nat.clog 2 (n + 1)
  aliceMsg := fun x jIdx =>
    let k := Nat.clog 2 (n + 1)
    if h : k = 0 then false else
    let j : Fin (tipBlocks L U) := ⟨jIdx.val / k, Nat.div_lt_of_lt_mul
      (lt_of_lt_of_eq jIdx.isLt (Nat.mul_comm _ _))⟩
    let bitIdx : Fin k := ⟨jIdx.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
    natToBits k (hammingDistSub (Finset.univ.filter fun i => χ i = j) x r) bitIdx
  bobMsg := fun y jIdx =>
    let k := Nat.clog 2 (n + 1)
    if h : k = 0 then false else
    let j : Fin (tipBlocks L U) := ⟨jIdx.val / k, Nat.div_lt_of_lt_mul
      (lt_of_lt_of_eq jIdx.isLt (Nat.mul_comm _ _))⟩
    let bitIdx : Fin k := ⟨jIdx.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
    natToBits k (hammingDistSub (Finset.univ.filter fun i => χ i = j) y r) bitIdx
  charlie := fun msgA msgB =>
    let k := Nat.clog 2 (n + 1)
    let T := ∑ j : Fin (tipBlocks L U),
      let a := bitsToNat k fun bitIdx => msgA ⟨j.val * k + bitIdx.val, by
        have := j.isLt; have := bitIdx.isLt; nlinarith⟩
      let b := bitsToNat k fun bitIdx => msgB ⟨j.val * k + bitIdx.val, by
        have := j.isLt; have := bitIdx.isLt; nlinarith⟩
      Int.natAbs ((a : ℤ) - (b : ℤ))
    decide (L < T)

/-- Exact evaluation formula for `tipDetProto`. -/
theorem tipDetProto_eval (n L U : Nat) (χ : Fin n → Fin (tipBlocks L U)) (r : Fin n → Bool)
    (x y : Fin n → Bool) :
    (tipDetProto n L U χ r).eval x y =
      decide (L < ∑ j : Fin (tipBlocks L U),
        Int.natAbs ((hammingDistSub (Finset.univ.filter fun i => χ i = j) x r : ℤ) -
          (hammingDistSub (Finset.univ.filter fun i => χ i = j) y r : ℤ))) := by
  dsimp only [DetSMPProtocol.eval, tipDetProto]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  set k := Nat.clog 2 (n + 1)
  have hA : (bitsToNat k fun bitIdx =>
      if h : k = 0 then false else
      let j' : Fin (tipBlocks L U) := ⟨(j.val * k + bitIdx.val) / k, Nat.div_lt_of_lt_mul
        (lt_of_lt_of_eq (by have := j.isLt; have := bitIdx.isLt; nlinarith) (Nat.mul_comm _ _))⟩
      let bi : Fin k := ⟨(j.val * k + bitIdx.val) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
      natToBits k (hammingDistSub (Finset.univ.filter fun i => χ i = j') x r) bi) =
      hammingDistSub (Finset.univ.filter fun i => χ i = j) x r := by
    by_cases hk0 : k = 0
    · have hk0' : Nat.clog 2 (n + 1) = 0 := hk0
      have hn0 : n = 0 := by
        have hle := Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
        rw [hk0', pow_zero] at hle
        omega
      subst hn0
      have hclog1 : Nat.clog 2 1 = 0 := by decide
      simp [k, hclog1, hammingDistSub]
      rfl
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      simp only [hk0, ↓reduceDIte]
      have harg : (fun bitIdx : Fin k =>
          natToBits k (hammingDistSub (Finset.univ.filter fun i =>
            χ i = ⟨(j.val * k + bitIdx.val) / k, Nat.div_lt_of_lt_mul
              (lt_of_lt_of_eq (by have := j.isLt; have := bitIdx.isLt; nlinarith)
                (Nat.mul_comm _ _))⟩) x r)
            ⟨(j.val * k + bitIdx.val) % k, Nat.mod_lt _ hkpos⟩) =
          natToBits k (hammingDistSub (Finset.univ.filter fun i => χ i = j) x r) := by
        funext bitIdx
        have hdiv : (j.val * k + bitIdx.val) / k = j.val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hkpos,
            Nat.div_eq_of_lt bitIdx.isLt, Nat.zero_add]
        have hmod : (j.val * k + bitIdx.val) % k = bitIdx.val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt bitIdx.isLt]
        have hj' : (⟨(j.val * k + bitIdx.val) / k, Nat.div_lt_of_lt_mul
            (lt_of_lt_of_eq (by have := j.isLt; have := bitIdx.isLt; nlinarith)
              (Nat.mul_comm _ _))⟩ :
            Fin (tipBlocks L U)) = j := Fin.ext hdiv
        have hbi : (⟨(j.val * k + bitIdx.val) % k, Nat.mod_lt _ hkpos⟩ : Fin k) = bitIdx :=
          Fin.ext hmod
        rw [hj', hbi]
      rw [harg]
      refine bitsToNat_natToBits k _ ?_
      have hle : hammingDistSub (Finset.univ.filter fun i => χ i = j) x r ≤ n :=
        le_trans (hammingDistSub_le_card _ _ _) (by
          simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _)
      exact lt_of_lt_of_le (Nat.lt_succ_of_le hle) (Nat.le_pow_clog (by decide) (n + 1))
  have hB : (bitsToNat k fun bitIdx =>
      if h : k = 0 then false else
      let j' : Fin (tipBlocks L U) := ⟨(j.val * k + bitIdx.val) / k, Nat.div_lt_of_lt_mul
        (lt_of_lt_of_eq (by have := j.isLt; have := bitIdx.isLt; nlinarith) (Nat.mul_comm _ _))⟩
      let bi : Fin k := ⟨(j.val * k + bitIdx.val) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
      natToBits k (hammingDistSub (Finset.univ.filter fun i => χ i = j') y r) bi) =
      hammingDistSub (Finset.univ.filter fun i => χ i = j) y r := by
    by_cases hk0 : k = 0
    · have hk0' : Nat.clog 2 (n + 1) = 0 := hk0
      have hn0 : n = 0 := by
        have hle := Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
        rw [hk0', pow_zero] at hle
        omega
      subst hn0
      have hclog1 : Nat.clog 2 1 = 0 := by decide
      simp [k, hclog1, hammingDistSub]
      rfl
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      simp only [hk0, ↓reduceDIte]
      have harg : (fun bitIdx : Fin k =>
          natToBits k (hammingDistSub (Finset.univ.filter fun i =>
            χ i = ⟨(j.val * k + bitIdx.val) / k, Nat.div_lt_of_lt_mul
              (lt_of_lt_of_eq (by have := j.isLt; have := bitIdx.isLt; nlinarith)
                (Nat.mul_comm _ _))⟩) y r)
            ⟨(j.val * k + bitIdx.val) % k, Nat.mod_lt _ hkpos⟩) =
          natToBits k (hammingDistSub (Finset.univ.filter fun i => χ i = j) y r) := by
        funext bitIdx
        have hdiv : (j.val * k + bitIdx.val) / k = j.val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hkpos,
            Nat.div_eq_of_lt bitIdx.isLt, Nat.zero_add]
        have hmod : (j.val * k + bitIdx.val) % k = bitIdx.val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt bitIdx.isLt]
        have hj' : (⟨(j.val * k + bitIdx.val) / k, Nat.div_lt_of_lt_mul
            (lt_of_lt_of_eq (by have := j.isLt; have := bitIdx.isLt; nlinarith)
              (Nat.mul_comm _ _))⟩ :
            Fin (tipBlocks L U)) = j := Fin.ext hdiv
        have hbi : (⟨(j.val * k + bitIdx.val) % k, Nat.mod_lt _ hkpos⟩ : Fin k) = bitIdx :=
          Fin.ext hmod
        rw [hj', hbi]
      rw [harg]
      refine bitsToNat_natToBits k _ ?_
      have hle : hammingDistSub (Finset.univ.filter fun i => χ i = j) y r ≤ n :=
        le_trans (hammingDistSub_le_card _ _ _) (by
          simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _)
      exact lt_of_lt_of_le (Nat.lt_succ_of_le hle) (Nat.le_pow_clog (by decide) (n + 1))
  rw [hA, hB]

/-- Randomized Triangle Inequality Protocol `tipProtocol`. -/
noncomputable def tipProtocol (n L U : Nat) : RandSMPProtocol (Fin n → Bool) (Fin n → Bool) Bool :=
  haveI : Nonempty (Fin (tipBlocks L U)) := ⟨⟨0, tipBlocks_pos L U⟩⟩
  ((unifFinDist (Fin n → Fin (tipBlocks L U))).prod (unifFinDist (Fin n → Bool))).map
    (fun p => tipDetProto n L U p.1 p.2)

/-- Communication cost of `tipProtocol` is at most `2 * tipBlocks L U * Nat.clog 2 (n + 1)`. -/
theorem tipProtocol_cost_le (n L U : Nat) :
    (tipProtocol n L U).cost ≤ 2 * tipBlocks L U * Nat.clog 2 (n + 1) := by
  refine RandSMPProtocol.cost_le_of_all _ _ fun e he => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
  dsimp only [DetSMPProtocol.cost, tipDetProto]
  rw [← two_mul, Nat.mul_assoc]

/-- `tipProtocol` has zero error (`outProb x y false = 1`) whenever `hammingDist x y ≤ L`. -/
theorem tipProtocol_zero_err (n L U : Nat) (x y : Fin n → Bool) (hxy : hammingDist x y ≤ L) :
    (tipProtocol n L U).outProb x y false = 1 := by
  have : Nonempty (Fin (tipBlocks L U)) := ⟨⟨0, tipBlocks_pos L U⟩⟩
  dsimp only [RandSMPProtocol.outProb, tipProtocol]
  rw [FinDist.expect_map]
  trans ((unifFinDist (Fin n → Fin (tipBlocks L U))).prod (unifFinDist (Fin n → Bool))).expect
    (fun _ => (1 : ℝ))
  · refine FinDist.expect_congr _ fun e _ => ?_
    rw [tipDetProto_eval]
    have hsum : ∑ j : Fin (tipBlocks L U),
        Int.natAbs ((hammingDistSub (Finset.univ.filter fun i => e.2.1 i = j) x e.2.2 : ℤ) -
          (hammingDistSub (Finset.univ.filter fun i => e.2.1 i = j) y e.2.2 : ℤ)) ≤ L := by
      calc ∑ j : Fin (tipBlocks L U),
            Int.natAbs ((hammingDistSub (Finset.univ.filter fun i => e.2.1 i = j) x e.2.2 : ℤ) -
              (hammingDistSub (Finset.univ.filter fun i => e.2.1 i = j) y e.2.2 : ℤ))
          ≤ ∑ j : Fin (tipBlocks L U),
              hammingDistSub (Finset.univ.filter fun i => e.2.1 i = j) x y :=
            Finset.sum_le_sum fun j _ => abs_hammingDistSub_sub_le _ x y e.2.2
        _ = hammingDist x y := sum_block_hammingDistSub_eq e.2.1 x y
        _ ≤ L := hxy
    have hdec : decide (L < ∑ j : Fin (tipBlocks L U),
        Int.natAbs ((hammingDistSub (Finset.univ.filter fun i => e.2.1 i = j) x e.2.2 : ℤ) -
          (hammingDistSub (Finset.univ.filter fun i => e.2.1 i = j) y e.2.2 : ℤ))) = false :=
      decide_eq_false (not_lt.mpr hsum)
    simp [hdec]
  · exact FinDist.expect_const _ 1

/-- **Triangle Inequality Protocol Detection Bound (`MFCS Lemma 15`, repaired `tipC = 103,680`):**
When `L < U`, `U ≥ 2 * tipC * L + 4`, and `U ≤ hammingDist x y`, `tipProtocol` outputs `true` with
probability at least `1 / 72` (i.e., `outProb x y false ≤ 71 / 72`). -/
theorem tipProtocol_detect_ge (n L U : Nat) (hLU : L < U) (hU : 2 * tipC * L + 4 ≤ U)
    (x y : Fin n → Bool) (hxy : U ≤ hammingDist x y) :
    (tipProtocol n L U).outProb x y false ≤ 71 / 72 := by
  classical
  let b := tipBlocks L U
  have hb_pos : 1 ≤ b := tipBlocks_pos L U
  have h2b_le : 2 * b ≤ U := two_mul_tipBlocks_le hLU hU
  have hU1 : 1 ≤ U := by omega
  let D : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ y i
  have hD_card : D.card = hammingDist x y := rfl
  have hm_ge : 2 ≤ (D.card : ℝ) / (b : ℝ) := by
    have h2b_d : 2 * b ≤ D.card := le_trans h2b_le (by simpa [hD_card] using hxy)
    have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
    rw [le_div_iff₀ hbR]
    exact_mod_cast (by linarith : 2 * b ≤ D.card)
  let goodJ (χ : Fin n → Fin b) (r : Fin n → Bool) (j : Fin b) : Bool :=
    decide ((D.card : ℝ) / (20 * (b : ℝ)) ≤
      ((hammingDistSub (Finset.univ.filter fun i => χ i = j) x r : ℝ) -
        (hammingDistSub (Finset.univ.filter fun i => χ i = j) y r : ℝ)) ^ 2)
  have : Nonempty (Fin b) := ⟨⟨0, hb_pos⟩⟩
  let Pχ : FinDist (Fin n → Fin b) := unifFinDist (Fin n → Fin b)
  let Pr : FinDist (Fin n → Bool) := unifFinDist (Fin n → Bool)
  -- Expected fraction of good blocks is at least `1 / 36`.
  have havg_good : (1 / 36 : ℝ) ≤
      (Pχ.prod Pr).expect fun cr =>
        ((Finset.univ.filter fun j : Fin b => goodJ cr.1 cr.2 j = true).card : ℝ) / (b : ℝ) := by
    have hswap : ((Pχ.prod Pr).expect fun cr =>
        ((Finset.univ.filter fun j : Fin b => goodJ cr.1 cr.2 j = true).card : ℝ) / (b : ℝ)) =
        (∑ j : Fin b, (Pχ.prod Pr).expect fun cr =>
          if goodJ cr.1 cr.2 j = true then (1 : ℝ) else 0) / (b : ℝ) := by
      have hexp1 : ∀ cr : (Fin n → Fin b) × (Fin n → Bool),
          ((Finset.univ.filter fun j : Fin b => goodJ cr.1 cr.2 j = true).card : ℝ) / (b : ℝ) =
            ∑ j : Fin b, (if goodJ cr.1 cr.2 j = true then (1 : ℝ) else 0) / (b : ℝ) := by
        intro cr
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      simp_rw [hexp1]
      rw [FinDist.expect_finset_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmul : ∀ cr : (Fin n → Fin b) × (Fin n → Bool),
          (if goodJ cr.1 cr.2 j = true then (1 : ℝ) else 0) / (b : ℝ) =
            (b : ℝ)⁻¹ * (if goodJ cr.1 cr.2 j = true then (1 : ℝ) else 0) := by
        intro cr; ring
      simp_rw [hmul, FinDist.expect_const_mul]
      ring
    rw [hswap]
    have hj_ge : ∀ j : Fin b, (1 / 36 : ℝ) ≤
        (Pχ.prod Pr).expect fun cr => if goodJ cr.1 cr.2 j = true then (1 : ℝ) else 0 := by
      intro j
      rw [FinDist.expect_prod]
      let B_j : Finset (Fin n → Fin b) :=
        Finset.univ.filter fun χ : Fin n → Fin b =>
          (D.card : ℝ) / (10 * (b : ℝ)) < ((D.filter fun i => χ i = j).card : ℝ)
      have hB_prob : (1 / 3 : ℝ) ≤ Pχ.expect fun χ => if χ ∈ B_j then (1 : ℝ) else 0 := by
        dsimp only [Pχ]
        rw [unifFinDist_expect]
        have hcard_eq : (∑ χ : Fin n → Fin b, if χ ∈ B_j then (1 : ℝ) else 0) = (B_j.card : ℝ) := by
          simp
        rw [hcard_eq, Fintype.card_fun, Fintype.card_fin]
        simpa [Fintype.card_fin] using binomial_chebyshev_tenth hb_pos D j hm_ge
      have hinner : ∀ χ : Fin n → Fin b,
          (if χ ∈ B_j then (1 / 12 : ℝ) else 0) ≤
            Pr.expect fun r => if goodJ χ r j = true then (1 : ℝ) else 0 := by
        intro χ
        by_cases hχ : χ ∈ B_j
        · simp only [hχ, ↓reduceIte]
          dsimp only [Pr]
          rw [unifFinDist_expect]
          let A_j := Finset.univ.filter fun i : Fin n => χ i = j
          let D_j := A_j.filter fun i => x i ≠ y i
          have hD_j_eq : D_j = D.filter fun i => χ i = j := by
            ext i; simp only [D_j, A_j, D, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          have hD_j_gt : (D.card : ℝ) / (10 * (b : ℝ)) < (D_j.card : ℝ) := by
            rw [hD_j_eq]; exact (Finset.mem_filter.mp hχ).2
          have hsub_le : (Finset.univ.filter fun r : Fin n → Bool =>
              (D_j.card : ℝ) / 2 ≤
                ((hammingDistSub A_j x r : ℝ) - (hammingDistSub A_j y r : ℝ)) ^ 2) ⊆
              Finset.univ.filter fun r : Fin n → Bool => goodJ χ r j = true := by
            intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodJ, decide_eq_true_eq] at hr ⊢
            have hhalf : (D.card : ℝ) / (20 * (b : ℝ)) = ((D.card : ℝ) / (10 * (b : ℝ))) / 2 := by
              ring
            linarith
          have hcard_mono : ((Finset.univ.filter fun r : Fin n → Bool =>
              (D_j.card : ℝ) / 2 ≤
                ((hammingDistSub A_j x r : ℝ) - (hammingDistSub A_j y r : ℝ)) ^ 2).card : ℝ) ≤
              ((Finset.univ.filter fun r : Fin n → Bool => goodJ χ r j = true).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub_le)
          have h2n_eq : (Fintype.card (Fin n → Bool) : ℝ) = (2 ^ n : ℝ) := by
            simp [Fintype.card_bool]
          have hPZ := hammingDiffSub_paley_zygmund A_j x y
          rw [h2n_eq]
          have hsum_eq : (∑ r : Fin n → Bool, if goodJ χ r j = true then (1 : ℝ) else 0) =
              ((Finset.univ.filter fun r : Fin n → Bool => goodJ χ r j = true).card : ℝ) := by
            simp [Finset.sum_boole]
          rw [hsum_eq]
          exact le_trans hPZ (div_le_div_of_nonneg_right hcard_mono (by positivity))
        · simp only [hχ, ↓reduceIte]
          trans Pr.expect (fun _ => (0 : ℝ))
          · exact (Pr.expect_const 0).symm.le
          · exact Pr.expect_le_expect fun e _ => by split_ifs <;> norm_num
      have hexp_ge : Pχ.expect (fun χ => (1 / 12 : ℝ) * (if χ ∈ B_j then (1 : ℝ) else 0)) ≤
          Pχ.expect fun χ => Pr.expect fun r => if goodJ χ r j = true then (1 : ℝ) else 0 := by
        refine Pχ.expect_le_expect fun e _ => ?_
        have h := hinner e.2
        by_cases he : e.2 ∈ B_j <;> simp [he] at h ⊢ <;> exact h
      rw [Pχ.expect_const_mul] at hexp_ge
      linarith
    have hsum_ge : (b : ℝ) * (1 / 36 : ℝ) ≤
        ∑ j : Fin b, (Pχ.prod Pr).expect fun cr =>
          if goodJ cr.1 cr.2 j = true then (1 : ℝ) else 0 := by
      calc (b : ℝ) * (1 / 36 : ℝ) = ∑ _j : Fin b, (1 / 36 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => hj_ge j
    have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
    rw [le_div_iff₀ hbR, mul_comm (1 / 36 : ℝ) (b : ℝ)]
    exact hsum_ge
  -- Any `(χ, r)` with `> b / 72` good blocks makes `T > L`, so `tipDetProto` outputs `true`.
  have hgood_imp_true : ∀ χ : Fin n → Fin b, ∀ r : Fin n → Bool,
      (b : ℝ) / 72 < ((Finset.univ.filter fun j : Fin b => goodJ χ r j = true).card : ℝ) →
      (tipDetProto n L U χ r).eval x y = true := by
    intro χ r hcnt
    rw [tipDetProto_eval, decide_eq_true_eq]
    let Good := Finset.univ.filter fun j : Fin b => goodJ χ r j = true
    have hterm : ∀ j ∈ Good,
        Real.sqrt ((D.card : ℝ) / (20 * (b : ℝ))) ≤
          (Int.natAbs ((hammingDistSub (Finset.univ.filter fun i => χ i = j) x r : ℤ) -
            (hammingDistSub (Finset.univ.filter fun i => χ i = j) y r : ℤ)) : ℝ) := by
      intro j hj
      have hgj := (Finset.mem_filter.mp hj).2
      simp only [goodJ, decide_eq_true_eq] at hgj
      have habs : ((Int.natAbs ((hammingDistSub (Finset.univ.filter fun i => χ i = j) x r : ℤ) -
            (hammingDistSub (Finset.univ.filter fun i => χ i = j) y r : ℤ)) : ℝ)) ^ 2 =
          ((hammingDistSub (Finset.univ.filter fun i => χ i = j) x r : ℝ) -
            (hammingDistSub (Finset.univ.filter fun i => χ i = j) y r : ℝ)) ^ 2 := by
        rw [← Int.cast_natCast (Int.natAbs _), Int.natCast_natAbs, Int.cast_abs]
        push_cast
        rw [sq_abs]
      have hsq := Real.sqrt_le_sqrt hgj
      rw [← habs, Real.sqrt_sq (Nat.cast_nonneg _)] at hsq
      exact hsq
    have hsum_real : (L : ℝ) <
        ((∑ j : Fin b,
          Int.natAbs ((hammingDistSub (Finset.univ.filter fun i => χ i = j) x r : ℤ) -
            (hammingDistSub (Finset.univ.filter fun i => χ i = j) y r : ℤ)) : Nat) : ℝ) := by
      have h1 : (Good.card : ℝ) * Real.sqrt ((D.card : ℝ) / (20 * (b : ℝ))) ≤
          ∑ j ∈ Good,
            (Int.natAbs ((hammingDistSub (Finset.univ.filter fun i => χ i = j) x r : ℤ) -
              (hammingDistSub (Finset.univ.filter fun i => χ i = j) y r : ℤ)) : ℝ) := by
        calc (Good.card : ℝ) * Real.sqrt ((D.card : ℝ) / (20 * (b : ℝ)))
            = ∑ _j ∈ Good, Real.sqrt ((D.card : ℝ) / (20 * (b : ℝ))) := by simp
          _ ≤ _ := Finset.sum_le_sum hterm
      have h2 : ∑ j ∈ Good,
            (Int.natAbs ((hammingDistSub (Finset.univ.filter fun i => χ i = j) x r : ℤ) -
              (hammingDistSub (Finset.univ.filter fun i => χ i = j) y r : ℤ)) : ℝ) ≤
          ((∑ j : Fin b,
            Int.natAbs ((hammingDistSub (Finset.univ.filter fun i => χ i = j) x r : ℤ) -
              (hammingDistSub (Finset.univ.filter fun i => χ i = j) y r : ℤ)) : Nat) : ℝ) := by
        rw [Nat.cast_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Nat.cast_nonneg _
      have hsqrt_pos : 0 < Real.sqrt ((D.card : ℝ) / (20 * (b : ℝ))) := by
        apply Real.sqrt_pos.mpr
        have hDpos : (0 : ℝ) < (D.card : ℝ) := by
          have : 1 ≤ D.card := le_trans hU1 (by simpa [hD_card] using hxy)
          exact Nat.cast_pos.mpr this
        have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
        positivity
      have h3 : ((b : ℝ) / 72) * Real.sqrt ((D.card : ℝ) / (20 * (b : ℝ))) <
          (Good.card : ℝ) * Real.sqrt ((D.card : ℝ) / (20 * (b : ℝ))) :=
        mul_lt_mul_of_pos_right hcnt hsqrt_pos
      have h4 : (1 / 72 : ℝ) * Real.sqrt ((b : ℝ) * (D.card : ℝ) / 20) =
          ((b : ℝ) / 72) * Real.sqrt ((D.card : ℝ) / (20 * (b : ℝ))) := by
        have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
        have hmul_eq : (b : ℝ) * (D.card : ℝ) / 20 =
            (b : ℝ) ^ 2 * ((D.card : ℝ) / (20 * (b : ℝ))) := by
          field_simp [hbR.ne']
        rw [hmul_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hbR.le]
        ring
      have hthr := tipC_threshold_strict (L := L) hU1 (by simpa [hD_card] using hxy)
      rw [← hD_card] at hthr
      dsimp only [b] at h4 ⊢
      linarith
    exact_mod_cast hsum_real
  -- Markov / averaging on the fraction of good blocks gives `Pr[good fraction > 1 / 72] ≥ 1 / 72`.
  let p_false := (tipProtocol n L U).outProb x y false
  have hupper : ((Pχ.prod Pr).expect fun cr =>
      ((Finset.univ.filter fun j : Fin b => goodJ cr.1 cr.2 j = true).card : ℝ) / (b : ℝ)) ≤
      (1 - p_false) + p_false * (1 / 72) := by
    have hp_eq : p_false = (Pχ.prod Pr).expect fun cr =>
        if (tipDetProto n L U cr.1 cr.2).eval x y = false then (1 : ℝ) else 0 := by
      dsimp only [p_false, RandSMPProtocol.outProb, tipProtocol]
      rw [FinDist.expect_map]
    have hpt : ∀ e ∈ (Pχ.prod Pr).entries,
        ((Finset.univ.filter fun j : Fin b => goodJ e.2.1 e.2.2 j = true).card : ℝ) / (b : ℝ) ≤
          (1 - (if (tipDetProto n L U e.2.1 e.2.2).eval x y = false then (1 : ℝ) else 0)) +
            (if (tipDetProto n L U e.2.1 e.2.2).eval x y = false then (1 : ℝ) else 0) * (1 / 72) := by
      intro e _
      have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
      have hcard_le : ((Finset.univ.filter fun j : Fin b => goodJ e.2.1 e.2.2 j = true).card : ℝ) ≤
          (b : ℝ) := by
        exact_mod_cast (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin b)) _)
      have hfrac_le : ((Finset.univ.filter fun j : Fin b => goodJ e.2.1 e.2.2 j = true).card : ℝ) /
          (b : ℝ) ≤ 1 := (div_le_one hbR).mpr hcard_le
      by_cases hev : (tipDetProto n L U e.2.1 e.2.2).eval x y = false
      · simp only [hev, ↓reduceIte, sub_self, zero_add, one_mul]
        by_contra hgt
        push Not at hgt
        have hcnt : (b : ℝ) / 72 <
            ((Finset.univ.filter fun j : Fin b => goodJ e.2.1 e.2.2 j = true).card : ℝ) := by
          have hgt' := (lt_div_iff₀ hbR).mp hgt
          linarith
        have htrue := hgood_imp_true e.2.1 e.2.2 hcnt
        rw [htrue] at hev
        exact Bool.noConfusion hev
      · simp [hev, hfrac_le]
    have hexp_le : (Pχ.prod Pr).expect (fun cr =>
        ((Finset.univ.filter fun j : Fin b => goodJ cr.1 cr.2 j = true).card : ℝ) / (b : ℝ)) ≤
        (Pχ.prod Pr).expect (fun cr =>
          (1 - (if (tipDetProto n L U cr.1 cr.2).eval x y = false then (1 : ℝ) else 0)) +
            (if (tipDetProto n L U cr.1 cr.2).eval x y = false then (1 : ℝ) else 0) * (1 / 72)) :=
      (Pχ.prod Pr).expect_le_expect fun e _ => hpt e ‹_›
    have hrhs : ((Pχ.prod Pr).expect fun cr =>
        (1 - (if (tipDetProto n L U cr.1 cr.2).eval x y = false then (1 : ℝ) else 0)) +
          (if (tipDetProto n L U cr.1 cr.2).eval x y = false then (1 : ℝ) else 0) * (1 / 72)) =
        (1 - p_false) + p_false * (1 / 72) := by
      have hlin : ∀ (f₁ f₂ : (Fin n → Fin b) × (Fin n → Bool) → ℝ),
          (Pχ.prod Pr).expect (fun a => f₁ a + f₂ a) =
            (Pχ.prod Pr).expect f₁ + (Pχ.prod Pr).expect f₂ := by
        intro f₁ f₂
        dsimp only [FinDist.expect]
        induction (Pχ.prod Pr).entries with
        | nil => simp
        | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      have hsub : ∀ (f₁ f₂ : (Fin n → Fin b) × (Fin n → Bool) → ℝ),
          (Pχ.prod Pr).expect (fun a => f₁ a - f₂ a) =
            (Pχ.prod Pr).expect f₁ - (Pχ.prod Pr).expect f₂ := by
        intro f₁ f₂
        dsimp only [FinDist.expect]
        induction (Pχ.prod Pr).entries with
        | nil => simp
        | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hlin, hsub, (Pχ.prod Pr).expect_const]
      have hmul : ((Pχ.prod Pr).expect fun cr =>
          (if (tipDetProto n L U cr.1 cr.2).eval x y = false then (1 : ℝ) else 0) * (1 / 72)) =
          p_false * (1 / 72) := by
        have h' := (Pχ.prod Pr).expect_const_mul (1 / 72)
          (fun cr => if (tipDetProto n L U cr.1 cr.2).eval x y = false then (1 : ℝ) else 0)
        calc ((Pχ.prod Pr).expect fun cr =>
              (if (tipDetProto n L U cr.1 cr.2).eval x y = false then (1 : ℝ) else 0) * (1 / 72))
            = (Pχ.prod Pr).expect fun cr =>
                (1 / 72 : ℝ) * (if (tipDetProto n L U cr.1 cr.2).eval x y = false then 1 else 0) :=
              (Pχ.prod Pr).expect_congr fun _ _ => mul_comm _ _
          _ = (1 / 72 : ℝ) * p_false := by rw [h', ← hp_eq]
          _ = p_false * (1 / 72 : ℝ) := mul_comm _ _
      rw [← hp_eq, hmul]
    exact le_trans hexp_le (le_of_eq hrhs)
  dsimp only [p_false] at hupper
  linarith

/-! ## Section 4: Cosine Fourier Modular Uniformity (`MFCS Lemma 17`, Zero Stirling) -/

-- Roots-of-unity orthogonality on `Finset.range m`.
private theorem root_of_unity_orthog (m : Nat) (hm : 1 ≤ m) (d : ℤ) :
    (∑ r ∈ Finset.range m,
      (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ))) ^ d) =
      if (m : ℤ) ∣ d then (m : ℂ) else 0 := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (m : ℂ))
  have hterm : ∀ r ∈ Finset.range m,
      (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ))) ^ d = ξ ^ r := by
    intro r _
    rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul]
    congr 1; ring
  have hsum_eq : (∑ r ∈ Finset.range m,
      (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ))) ^ d) =
      ∑ r ∈ Finset.range m, ξ ^ r :=
    Finset.sum_congr rfl hterm
  rw [hsum_eq]
  by_cases hd : (m : ℤ) ∣ d
  · simp only [hd, ↓reduceIte]
    rcases hd with ⟨q, rfl⟩
    have hξ : ξ = 1 := by
      dsimp only [ξ]
      have harg : 2 * ↑Real.pi * Complex.I * ↑((m : ℤ) * q) / (m : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hm_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hξ]
  · simp only [hd, ↓reduceIte]
    have hξ_pow : ξ ^ m = 1 := by
      dsimp only [ξ]
      rw [← Complex.exp_nat_mul]
      have harg : (m : ℂ) * (2 * ↑Real.pi * Complex.I * (d : ℂ) / (m : ℂ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hm_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I d
    have hξ_ne : ξ ≠ 1 := by
      intro heq
      rw [Complex.exp_eq_one_iff] at heq
      obtain ⟨k, hk⟩ := heq
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((d : ℂ) / (m : ℂ) - (k : ℂ)) * (2 * ↑Real.pi * Complex.I) = 0 := by
        linear_combination hk
      have hdm : (d : ℂ) / (m : ℂ) = (k : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp hdiv).resolve_right h2pi)
      have hdz : (d : ℂ) = (m : ℂ) * (k : ℂ) := by
        calc (d : ℂ) = (d : ℂ) / (m : ℂ) * (m : ℂ) := (div_mul_cancel₀ _ hm_ne).symm
          _ = (k : ℂ) * (m : ℂ) := by rw [hdm]
          _ = (m : ℂ) * (k : ℂ) := mul_comm _ _
      have hd_int : d = (m : ℤ) * k := by exact_mod_cast hdz
      exact hd ⟨k, hd_int⟩
    have hgeom := geom_sum_mul ξ m
    rw [hξ_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hξ_ne)

/-- **Exact Discrete Cosine Fourier Identity (`MFCS Lemma 17` engine):**
For every `m ≥ 1`, `N ≥ 0`, and residue `k : Fin m`, the probability that a sum of `N` independent
symmetric Bernoulli `{0, 1}` variables hits `k (mod m)` equals
`(1 / m) * (1 + ∑_{r=1}^{m-1} cos^N(π r / m) * cos(π r (N - 2k) / m))`. -/
theorem bernoulliSum_mod_fourier_eq (m N : Nat) (hm : 1 ≤ m) (k : Fin m) :
    ((Finset.univ.filter fun z : Fin N → Bool =>
        (∑ j : Fin N, if z j then 1 else 0) % m = k.val).card : ℝ) / (2 ^ N : ℝ) =
      (1 / (m : ℝ)) * (1 + ∑ r ∈ Finset.Ico 1 m,
        (Real.cos (Real.pi * (r : ℝ) / (m : ℝ))) ^ N *
          Real.cos (Real.pi * (r : ℝ) * ((N : ℝ) - 2 * (k.val : ℝ)) / (m : ℝ))) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S (z : Fin N → Bool) : Nat := ∑ j : Fin N, if z j then 1 else 0
  let ζ (r : Nat) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ))
  have hmod_iff : ∀ z : Fin N → Bool, S z % m = k.val ↔ (m : ℤ) ∣ ((S z : ℤ) - (k.val : ℤ)) := by
    intro z
    have hlt := k.isLt
    constructor
    · intro h
      refine ⟨(S z / m : ℤ), ?_⟩
      have hdiv : (S z : ℤ) = (m : ℤ) * (S z / m : ℤ) + (S z % m : ℤ) := by
        exact_mod_cast (Nat.div_add_mod (S z) m).symm
      omega
    · rintro ⟨q, hq⟩
      have h1 : (S z : ℤ) = (m : ℤ) * q + (k.val : ℤ) := by omega
      have h2 : (S z : ℤ) % (m : ℤ) = (k.val : ℤ) := by
        rw [h1, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      exact_mod_cast h2
  have hcard_c : (((Finset.univ.filter fun z : Fin N → Bool => S z % m = k.val).card : ℝ) : ℂ) *
      (m : ℂ) =
      ∑ r ∈ Finset.range m, (ζ r) ^ (-(k.val : ℤ)) * (1 + ζ r) ^ N := by
    have h1 : (((Finset.univ.filter fun z : Fin N → Bool => S z % m = k.val).card : ℝ) : ℂ) *
        (m : ℂ) =
        ∑ z : Fin N → Bool, if (m : ℤ) ∣ ((S z : ℤ) - (k.val : ℤ)) then (m : ℂ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : S z % m = k.val
      · have hdz := (hmod_iff z).mp hz
        simp [hz, hdz]
      · have hdz : ¬((m : ℤ) ∣ ((S z : ℤ) - (k.val : ℤ))) := fun h => hz ((hmod_iff z).mpr h)
        simp [hz, hdz]
    rw [h1]
    have h2 : ∀ z : Fin N → Bool,
        (if (m : ℤ) ∣ ((S z : ℤ) - (k.val : ℤ)) then (m : ℂ) else 0) =
          ∑ r ∈ Finset.range m, (ζ r) ^ ((S z : ℤ) - (k.val : ℤ)) := fun z =>
      (root_of_unity_orthog m hm ((S z : ℤ) - (k.val : ℤ))).symm
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hterm : ∀ z : Fin N → Bool,
        (ζ r) ^ ((S z : ℤ) - (k.val : ℤ)) =
          (ζ r) ^ (-(k.val : ℤ)) * ∏ j : Fin N, (if z j then ζ r else 1) := by
      intro z
      have hne0 : ζ r ≠ 0 := Complex.exp_ne_zero _
      rw [sub_eq_add_neg, zpow_add₀ hne0, mul_comm ((ζ r) ^ (S z : ℤ))]
      congr 1
      have hprod : ∏ j : Fin N, (if z j then ζ r else 1) = (ζ r) ^ (S z) := by
        dsimp only [S]
        induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
            rw [Finset.prod_insert hj, Finset.sum_insert hj, pow_add, ih]
            cases z j <;> simp
      rw [hprod, zpow_natCast]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have hprod_sum : ∑ z : Fin N → Bool, ∏ j : Fin N, (if z j then ζ r else 1) =
        ∏ _j : Fin N, (1 + ζ r) := by
      have h := (Fintype.prod_sum (fun (_j : Fin N) (b : Bool) => if b then ζ r else (1 : ℂ))).symm
      rw [h]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [add_comm]
    rw [hprod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hre : ∀ r : Nat, ((ζ r) ^ (-(k.val : ℤ)) * (1 + ζ r) ^ N).re =
      (2 ^ N : ℝ) * (Real.cos (Real.pi * (r : ℝ) / (m : ℝ))) ^ N *
        Real.cos (Real.pi * (r : ℝ) * ((N : ℝ) - 2 * (k.val : ℝ)) / (m : ℝ)) := by
    intro r
    let θ : ℝ := Real.pi * (r : ℝ) / (m : ℝ)
    have hζ_eq : ζ r = Complex.exp (2 * (θ : ℂ) * Complex.I) := by
      dsimp only [ζ, θ]
      congr 1; push_cast; ring
    have hone_add : 1 + ζ r =
        Complex.exp ((θ : ℂ) * Complex.I) * (2 * (Real.cos θ : ℂ)) := by
      rw [hζ_eq]
      have hmul : Complex.exp ((θ : ℂ) * Complex.I) *
          (Complex.exp (-(θ : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I)) =
          1 + Complex.exp (2 * (θ : ℂ) * Complex.I) := by
        rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
        have hz1 : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
        have hz2 : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 2 * (θ : ℂ) * Complex.I := by ring
        rw [hz1, hz2, Complex.exp_zero]
      rw [← hmul]
      congr 1
      have hneg : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hneg, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    have hpow : (1 + ζ r) ^ N =
        Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I) *
          ((2 ^ N : ℝ) : ℂ) * ((Real.cos θ : ℂ) ^ N) := by
      rw [hone_add, mul_pow, mul_pow, ← Complex.exp_nat_mul, mul_assoc (N : ℂ) (θ : ℂ) Complex.I]
      push_cast; ring
    have hinv : (ζ r) ^ (-(k.val : ℤ)) =
        Complex.exp (-2 * (k.val : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [hζ_eq, ← Complex.exp_int_mul]
      congr 1; push_cast; ring
    have hfull : (ζ r) ^ (-(k.val : ℤ)) * (1 + ζ r) ^ N =
        (((2 ^ N : ℝ) * (Real.cos θ) ^ N : ℝ) : ℂ) *
          Complex.exp (((((N : ℝ) - 2 * (k.val : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [hinv, hpow]
      have hexp : Complex.exp (-2 * (k.val : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I) =
          Complex.exp (((((N : ℝ) - 2 * (k.val : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      calc Complex.exp (-2 * (k.val : ℂ) * (θ : ℂ) * Complex.I) *
            (Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I) * ((2 ^ N : ℝ) : ℂ) * (Real.cos θ : ℂ) ^ N)
          = ((2 ^ N : ℝ) : ℂ) * (Real.cos θ : ℂ) ^ N *
              (Complex.exp (-2 * (k.val : ℂ) * (θ : ℂ) * Complex.I) *
                Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I)) := by ring
        _ = _ := by rw [hexp]; push_cast; ring
    rw [hfull, Complex.exp_mul_I]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, zero_mul, mul_one, add_zero]
    have hθ_eq : ((N : ℝ) - 2 * (k.val : ℝ)) * θ =
        Real.pi * (r : ℝ) * ((N : ℝ) - 2 * (k.val : ℝ)) / (m : ℝ) := by
      dsimp only [θ]; ring
    rw [hθ_eq]
  have hreal := congrArg Complex.re hcard_c
  rw [Complex.re_sum] at hreal
  have hsum_re : (∑ r ∈ Finset.range m, ((ζ r) ^ (-(k.val : ℤ)) * (1 + ζ r) ^ N).re) =
      ∑ r ∈ Finset.range m,
        (2 ^ N : ℝ) * (Real.cos (Real.pi * (r : ℝ) / (m : ℝ))) ^ N *
          Real.cos (Real.pi * (r : ℝ) * ((N : ℝ) - 2 * (k.val : ℝ)) / (m : ℝ)) :=
    Finset.sum_congr rfl fun r _ => hre r
  rw [hsum_re] at hreal
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero] at hreal
  have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert (by simp)] at hreal
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, one_pow, mul_one] at hreal
  have h2N_pos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
  have hdiv : ((Finset.univ.filter fun z : Fin N → Bool => S z % m = k.val).card : ℝ) * (m : ℝ) =
      (2 ^ N : ℝ) * (1 + ∑ r ∈ Finset.Ico 1 m,
        (Real.cos (Real.pi * (r : ℝ) / (m : ℝ))) ^ N *
          Real.cos (Real.pi * (r : ℝ) * ((N : ℝ) - 2 * (k.val : ℝ)) / (m : ℝ))) := by
    rw [hreal, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [div_eq_iff h2N_pos.ne']
  have heq : (1 / (m : ℝ)) * (1 + ∑ r ∈ Finset.Ico 1 m,
      (Real.cos (Real.pi * (r : ℝ) / (m : ℝ))) ^ N *
        Real.cos (Real.pi * (r : ℝ) * ((N : ℝ) - 2 * (k.val : ℝ)) / (m : ℝ))) * (2 ^ N : ℝ) =
      ((Finset.univ.filter fun z : Fin N → Bool => S z % m = k.val).card : ℝ) := by
    have hdiv' : ((Finset.univ.filter fun z : Fin N → Bool => S z % m = k.val).card : ℝ) =
        ((2 ^ N : ℝ) * (1 + ∑ r ∈ Finset.Ico 1 m,
          (Real.cos (Real.pi * (r : ℝ) / (m : ℝ))) ^ N *
            Real.cos (Real.pi * (r : ℝ) * ((N : ℝ) - 2 * (k.val : ℝ)) / (m : ℝ)))) / (m : ℝ) := by
      exact (eq_div_iff hm_pos.ne').mpr hdiv
    rw [hdiv']; simp only [div_eq_mul_inv]; ring
  exact heq.symm

/-- Elementary derivative-chain Taylor bound: for `x ∈ [0, π / 2]`, `0 ≤ cos x ≤ exp(-x^2 / 3)`. -/
theorem cos_le_exp_neg_sq_div_three {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2) :
    0 ≤ Real.cos x ∧ Real.cos x ≤ Real.exp (-x ^ 2 / 3) := by
  have hcos_nn : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hxpi⟩
  -- 1. `sin t ≤ t` on `[0, ∞)`
  let g1 : ℝ → ℝ := fun t => t - Real.sin t
  have hg1_deriv : ∀ t : ℝ, HasDerivAt g1 (1 - Real.cos t) t := fun t =>
    (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
  have hg1_mono : MonotoneOn g1 (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hg1_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg1_deriv t).differentiableAt.differentiableWithinAt)
      (fun t _ => by rw [(hg1_deriv t).deriv]; linarith [Real.cos_le_one t])
  have hsin_le : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht => by
    have h := hg1_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [g1, Real.sin_zero, sub_zero] at h
    linarith
  -- 2. `1 - t^2 / 2 ≤ cos t` on `[0, ∞)`
  let g2 : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hg2_deriv : ∀ t : ℝ, HasDerivAt g2 (t - Real.sin t) t := fun t => by
    have h1 := (Real.hasDerivAt_cos t).sub
      ((hasDerivAt_const t 1).sub (((hasDerivAt_id t).pow 2).div_const 2))
    convert h1 using 1
    · funext t'; simp [g2]
    · simp; ring
  have hg2_mono : MonotoneOn g2 (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hg2_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg2_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hg2_deriv t).deriv]
        have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
        linarith [hsin_le t ht0])
  have hcos_ge : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := fun t ht => by
    have h := hg2_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [g2, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero, sub_self] at h
    linarith
  -- 3. `t - t^3 / 6 ≤ sin t` on `[0, ∞)`
  let g3 : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hg3_deriv : ∀ t : ℝ, HasDerivAt g3 (Real.cos t - (1 - t ^ 2 / 2)) t := fun t => by
    have h1 := (Real.hasDerivAt_sin t).sub
      ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 6))
    convert h1 using 1
    · funext t'; simp [g3]
    · simp; ring
  have hg3_mono : MonotoneOn g3 (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hg3_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg3_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hg3_deriv t).deriv]
        have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
        linarith [hcos_ge t ht0])
  have hsin_ge : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := fun t ht => by
    have h := hg3_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [g3, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_self] at h
    linarith
  -- 4. `cos t ≤ 1 - t^2 / 2 + t^4 / 24` on `[0, ∞)`
  let g4 : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hg4_deriv : ∀ t : ℝ, HasDerivAt g4 (Real.sin t - (t - t ^ 3 / 6)) t := fun t => by
    have h1 := (((hasDerivAt_const t 1).sub (((hasDerivAt_id t).pow 2).div_const 2)).add
      (((hasDerivAt_id t).pow 4).div_const 24)).sub (Real.hasDerivAt_cos t)
    convert h1 using 1
    · funext t'; simp [g4]
    · simp; ring
  have hg4_mono : MonotoneOn g4 (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hg4_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg4_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hg4_deriv t).deriv]
        have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
        linarith [hsin_ge t ht0])
  have hcos_le_poly : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    have h := hg4_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx0) hx0
    simp only [g4, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero, add_zero, sub_self] at h
    linarith
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hx_lt : x < 1.575 := by linarith
  have hx_sq_lt : x ^ 2 / 24 ≤ 1 / 6 := by nlinarith
  have hpoly_le : 1 - x ^ 2 / 2 + x ^ 4 / 24 ≤ 1 - x ^ 2 / 3 := by
    have h1 : x ^ 4 / 24 = x ^ 2 * (x ^ 2 / 24) := by ring
    have h2 : x ^ 2 * (x ^ 2 / 24) ≤ x ^ 2 * (1 / 6) :=
      mul_le_mul_of_nonneg_left hx_sq_lt (sq_nonneg x)
    linarith
  have hexp_le : 1 - x ^ 2 / 3 ≤ Real.exp (-x ^ 2 / 3) := by
    have h := Real.add_one_le_exp (-x ^ 2 / 3)
    linarith
  exact ⟨hcos_nn, le_trans hcos_le_poly (le_trans hpoly_le hexp_le)⟩

/-- Geometric tail bound on Fourier cosine powers: for all `m ≥ 2` and `N ≥ m ^ 2`,
`∑_{r=1}^{m-1} |cos(π r / m)|^N ≤ 2 / 7`. -/
theorem sum_abs_cos_pow_le_two_sevenths {m N : Nat} (hm : 2 ≤ m) (hN : m ^ 2 ≤ N) :
    (∑ r ∈ Finset.Ico 1 m, |Real.cos (Real.pi * (r : ℝ) / (m : ℝ))| ^ N) ≤ 2 / 7 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let K := (m - 1) / 2
  have hsym : ∀ r ∈ Finset.Ico 1 m,
      |Real.cos (Real.pi * ((m - r : Nat) : ℝ) / (m : ℝ))| ^ N =
        |Real.cos (Real.pi * (r : ℝ) / (m : ℝ))| ^ N := by
    intro r hr
    have hrm : r < m := (Finset.mem_Ico.mp hr).2
    have harg : Real.pi * ((m - r : Nat) : ℝ) / (m : ℝ) =
        Real.pi - Real.pi * (r : ℝ) / (m : ℝ) := by
      rw [Nat.cast_sub hrm.le]
      field_simp [hm_pos.ne']
    rw [harg, Real.cos_pi_sub, abs_neg]
  have hmid : m % 2 = 0 →
      |Real.cos (Real.pi * ((m / 2 : Nat) : ℝ) / (m : ℝ))| ^ N = 0 := by
    intro hev
    have harg : Real.pi * ((m / 2 : Nat) : ℝ) / (m : ℝ) = Real.pi / 2 := by
      have hm2 : 2 * (m / 2) = m := by omega
      have hm2_ne : ((m / 2 : Nat) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m / 2 ≠ 0)
      have hcast : (m : ℝ) = 2 * ((m / 2 : Nat) : ℝ) := by exact_mod_cast hm2.symm
      rw [hcast]; field_simp [hm2_ne]
    rw [harg, Real.cos_pi_div_two, abs_zero]
    have hNpos : 0 < N := by nlinarith
    exact zero_pow hNpos.ne'
  have hsum_le_double :
      (∑ r ∈ Finset.Ico 1 m, |Real.cos (Real.pi * (r : ℝ) / (m : ℝ))| ^ N) ≤
        2 * ∑ r ∈ Finset.Ico 1 (K + 1),
          |Real.cos (Real.pi * (r : ℝ) / (m : ℝ))| ^ N := by
    let S1 := Finset.Ico 1 (K + 1)
    let S2 := S1.image (fun r => m - r)
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [S1, S2, Finset.mem_image, Finset.mem_Ico] at hx1 hx2
      rcases hx2 with ⟨r, hr, rfl⟩
      omega
    have hsub : Finset.Ico 1 m ⊆ S1 ∪ S2 ∪ (if m % 2 = 0 then {m / 2} else ∅) := by
      intro r hr
      simp only [Finset.mem_Ico] at hr
      by_cases hle : r ≤ K
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_Ico.mpr ⟨hr.1, Nat.lt_succ_of_le hle⟩))
      · by_cases hev : m % 2 = 0 ∧ r = m / 2
        · refine Finset.mem_union_right _ ?_
          simp [hev.1, hev.2]
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp only [S2, S1, Finset.mem_image, Finset.mem_Ico]
          refine ⟨m - r, ⟨by omega, by omega⟩, by omega⟩
    have hS2_eq : ∑ r ∈ S2, |Real.cos (Real.pi * (r : ℝ) / (m : ℝ))| ^ N =
        ∑ r ∈ S1, |Real.cos (Real.pi * (r : ℝ) / (m : ℝ))| ^ N := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hrm : r < m := by simp only [S1, Finset.mem_Ico] at hr; omega
        exact hsym r (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1, hrm⟩)
      · intro r₁ h1 r₂ h2 heq
        simp only [S1, Finset.mem_coe, Finset.mem_Ico] at h1 h2
        dsimp only [K] at h1 h2
        dsimp only at heq
        omega
    have hdisj_mid : Disjoint (S1 ∪ S2) (if m % 2 = 0 then ({m / 2} : Finset Nat) else ∅) := by
      rw [Finset.disjoint_right]
      intro x hx
      split_ifs at hx with hev
      · simp only [Finset.mem_singleton] at hx
        subst hx
        simp only [Finset.mem_union, S1, S2, Finset.mem_image, Finset.mem_Ico]
        rintro (h1 | ⟨r, hr, hmr⟩)
        · dsimp only [K] at h1; omega
        · dsimp only [K] at hr; omega
      · simp at hx
    have hmid_sum : ∑ r ∈ (if m % 2 = 0 then ({m / 2} : Finset Nat) else ∅),
        |Real.cos (Real.pi * (r : ℝ) / (m : ℝ))| ^ N = 0 := by
      split_ifs with hev
      · simp [hmid hev]
      · simp
    calc ∑ r ∈ Finset.Ico 1 m, |Real.cos (Real.pi * (r : ℝ) / (m : ℝ))| ^ N
        ≤ ∑ r ∈ S1 ∪ S2 ∪ (if m % 2 = 0 then {m / 2} else ∅),
            |Real.cos (Real.pi * (r : ℝ) / (m : ℝ))| ^ N :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ r ∈ S1 ∪ S2, |Real.cos (Real.pi * (r : ℝ) / (m : ℝ))| ^ N) +
            ∑ r ∈ (if m % 2 = 0 then {m / 2} else ∅),
              |Real.cos (Real.pi * (r : ℝ) / (m : ℝ))| ^ N :=
          Finset.sum_union hdisj_mid
      _ = 2 * ∑ r ∈ S1, |Real.cos (Real.pi * (r : ℝ) / (m : ℝ))| ^ N := by
          rw [Finset.sum_union hdisj, hS2_eq, hmid_sum, add_zero, two_mul]
  let q : ℝ := Real.exp (-3)
  have hterm_le : ∀ r ∈ Finset.Ico 1 (K + 1),
      |Real.cos (Real.pi * (r : ℝ) / (m : ℝ))| ^ N ≤ q ^ r := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hrK : r ≤ K := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2
    have h2r_le_m : 2 * r ≤ m := by dsimp only [K] at hrK; omega
    have h0 : 0 ≤ Real.pi * (r : ℝ) / (m : ℝ) := by positivity
    have hpi : Real.pi * (r : ℝ) / (m : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num)]
      have hcast : (2 : ℝ) * (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2r_le_m
      nlinarith [Real.pi_pos]
    obtain ⟨hcos_nn, hcos_exp⟩ := cos_le_exp_neg_sq_div_three h0 hpi
    rw [abs_of_nonneg hcos_nn]
    have hpow1 : Real.cos (Real.pi * (r : ℝ) / (m : ℝ)) ^ N ≤
        (Real.exp (-(Real.pi * (r : ℝ) / (m : ℝ)) ^ 2 / 3)) ^ N :=
      pow_le_pow_left₀ hcos_nn hcos_exp N
    rw [← Real.exp_nat_mul] at hpow1
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hpi2_3 : (3 : ℝ) < Real.pi ^ 2 / 3 := by nlinarith
    have hN_real : (m : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN
    have hr_sq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by
      have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      nlinarith
    have harg_le : (N : ℝ) * (-(Real.pi * (r : ℝ) / (m : ℝ)) ^ 2 / 3) ≤ -3 * (r : ℝ) := by
      have hdiv_ge : (r : ℝ) ^ 2 ≤ (N : ℝ) * ((r : ℝ) / (m : ℝ)) ^ 2 := by
        rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hm_pos 2)]
        have h1 := mul_le_mul_of_nonneg_left hN_real (sq_nonneg (r : ℝ))
        linarith
      have h1 : (N : ℝ) * ((Real.pi * (r : ℝ) / (m : ℝ)) ^ 2 / 3) =
          (Real.pi ^ 2 / 3) * ((N : ℝ) * ((r : ℝ) / (m : ℝ)) ^ 2) := by ring
      have h2 : (3 : ℝ) * (r : ℝ) ≤ (Real.pi ^ 2 / 3) * ((N : ℝ) * ((r : ℝ) / (m : ℝ)) ^ 2) :=
        calc (3 : ℝ) * (r : ℝ) ≤ 3 * (r : ℝ) ^ 2 := by linarith
          _ ≤ (Real.pi ^ 2 / 3) * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hpi2_3.le (sq_nonneg _)
          _ ≤ (Real.pi ^ 2 / 3) * ((N : ℝ) * ((r : ℝ) / (m : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hdiv_ge (by positivity)
      linarith
    have hpow2 : Real.exp ((N : ℝ) * (-(Real.pi * (r : ℝ) / (m : ℝ)) ^ 2 / 3)) ≤
        Real.exp (-3 * (r : ℝ)) := Real.exp_le_exp.mpr harg_le
    have hq_pow : Real.exp (-3 * (r : ℝ)) = q ^ r := by
      dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
    exact le_trans hpow1 (le_trans hpow2 (le_of_eq hq_pow))
  have hgeom_sum : (∑ r ∈ Finset.Ico 1 (K + 1), q ^ r) ≤ q / (1 - q) := by
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h1q : 0 < 1 - q := sub_pos.mpr hq_lt1
    have hid : (∑ r ∈ Finset.Ico 1 (K + 1), q ^ r) * (1 - q) = q - q ^ (K + 1) := by
      clear * -
      induction K with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_Ico_succ_top (by omega), add_mul, ih]
          ring
    rw [le_div_iff₀ h1q, hid]
    linarith [pow_nonneg hq_pos.le (K + 1)]
  have hq_lt_eighth : q < 1 / 8 := by
    dsimp only [q]
    have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he3 : (8 : ℝ) < (Real.exp 1) ^ 3 := by
      have hesq : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
      nlinarith [Real.exp_pos 1]
    have hexp3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      have h3 : (3 : ℝ) = ((3 : Nat) : ℝ) * 1 := by norm_num
      rw [h3, Real.exp_nat_mul]
    rw [Real.exp_neg, hexp3]
    have hinv : ((Real.exp 1) ^ 3)⁻¹ < (8 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he3
    linarith
  have hq_frac : q / (1 - q) ≤ 1 / 7 := by
    have h1q : 0 < 1 - q := by linarith
    rw [div_le_iff₀ h1q]
    linarith
  calc ∑ r ∈ Finset.Ico 1 m, |Real.cos (Real.pi * (r : ℝ) / (m : ℝ))| ^ N
      ≤ 2 * ∑ r ∈ Finset.Ico 1 (K + 1), |Real.cos (Real.pi * (r : ℝ) / (m : ℝ))| ^ N :=
        hsum_le_double
    _ ≤ 2 * ∑ r ∈ Finset.Ico 1 (K + 1), q ^ r :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by norm_num)
    _ ≤ 2 * (q / (1 - q)) := mul_le_mul_of_nonneg_left hgeom_sum (by norm_num)
    _ ≤ 2 * (1 / 7) := by linarith
    _ = 2 / 7 := by norm_num

/-- **Discrete Cosine Fourier Modular Uniformity (`MFCS Lemma 17`, `N_0 = 1`, `c = 1/2`, `0`-BB):**
For ALL `m ≥ 1`, ALL `N ≥ m ^ 2`, and every residue `k : Fin m`, the sum of `N` independent
symmetric Bernoulli `{0, 1}` bits hits `k (mod m)` with probability at least `5 / (7 * m)`,
and hence strictly greater than `1 / (2 * m)`. -/
theorem bernoulliSum_mod_unif_ge (m N : Nat) (hm : 1 ≤ m) (hN : m ^ 2 ≤ N) (k : Fin m) :
    (5 : ℝ) / (7 * (m : ℝ)) ≤
      ((Finset.univ.filter fun z : Fin N → Bool =>
        (∑ j : Fin N, if z j then 1 else 0) % m = k.val).card : ℝ) / (2 ^ N : ℝ) ∧
    (1 : ℝ) / (2 * (m : ℝ)) <
      ((Finset.univ.filter fun z : Fin N → Bool =>
        (∑ j : Fin N, if z j then 1 else 0) % m = k.val).card : ℝ) / (2 ^ N : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h57 : (5 : ℝ) / (7 * (m : ℝ)) ≤
      ((Finset.univ.filter fun z : Fin N → Bool =>
        (∑ j : Fin N, if z j then 1 else 0) % m = k.val).card : ℝ) / (2 ^ N : ℝ) := by
    rw [bernoulliSum_mod_fourier_eq m N hm k]
    by_cases hm1 : m = 1
    · subst hm1; simp; norm_num
    · have hm2 : 2 ≤ m := by omega
      have htail := sum_abs_cos_pow_le_two_sevenths hm2 hN
      have habs : |∑ r ∈ Finset.Ico 1 m,
          (Real.cos (Real.pi * (r : ℝ) / (m : ℝ))) ^ N *
            Real.cos (Real.pi * (r : ℝ) * ((N : ℝ) - 2 * (k.val : ℝ)) / (m : ℝ))| ≤ 2 / 7 := by
        calc |∑ r ∈ Finset.Ico 1 m,
              (Real.cos (Real.pi * (r : ℝ) / (m : ℝ))) ^ N *
                Real.cos (Real.pi * (r : ℝ) * ((N : ℝ) - 2 * (k.val : ℝ)) / (m : ℝ))|
            ≤ ∑ r ∈ Finset.Ico 1 m,
                |(Real.cos (Real.pi * (r : ℝ) / (m : ℝ))) ^ N *
                  Real.cos (Real.pi * (r : ℝ) * ((N : ℝ) - 2 * (k.val : ℝ)) / (m : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ r ∈ Finset.Ico 1 m, |Real.cos (Real.pi * (r : ℝ) / (m : ℝ))| ^ N := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [abs_mul, abs_pow]
              calc |Real.cos (Real.pi * (r : ℝ) / (m : ℝ))| ^ N *
                    |Real.cos (Real.pi * (r : ℝ) * ((N : ℝ) - 2 * (k.val : ℝ)) / (m : ℝ))|
                  ≤ |Real.cos (Real.pi * (r : ℝ) / (m : ℝ))| ^ N * 1 :=
                    mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
                _ = |Real.cos (Real.pi * (r : ℝ) / (m : ℝ))| ^ N := mul_one _
          _ ≤ 2 / 7 := htail
      have hge_57 : (5 / 7 : ℝ) ≤ 1 + ∑ r ∈ Finset.Ico 1 m,
          (Real.cos (Real.pi * (r : ℝ) / (m : ℝ))) ^ N *
            Real.cos (Real.pi * (r : ℝ) * ((N : ℝ) - 2 * (k.val : ℝ)) / (m : ℝ)) := by
        linarith [(abs_le.mp habs).1]
      have hmul := mul_le_mul_of_nonneg_left hge_57 (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
      calc (5 : ℝ) / (7 * (m : ℝ)) = (1 / (m : ℝ)) * (5 / 7) := by ring
        _ ≤ _ := hmul
  have h12 : (1 : ℝ) / (2 * (m : ℝ)) < (5 : ℝ) / (7 * (m : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact ⟨h57, lt_of_lt_of_le h12 h57⟩

/-- Explicit refutation of `MFCS Lemma 17` when `N < m^2`: at `(m, N, k) = (5, 4, 4)` (`4 < 25`),
`Pr[S_4 ≡ 4 (mod 5)] = 1 / 16 < 1 / 10 = 1 / (2 * 5)`. -/
theorem mfcs_lem17_lt_m_sq_refutation_5_4_4 :
    let m := 5
    let N := 4
    let k := 4
    (Finset.univ.filter fun z : Fin N → Bool =>
      (∑ j : Fin N, if z j then 1 else 0) % m = k).card * (2 * m) < 2 ^ N := by
  decide

/-- General zero-mass refutation family for `N < m - 1` (hence `N < m^2`): the residue `m - 1` has
exact probability `0`. -/
theorem mfcs_lem17_zero_of_lt_pred {m N : Nat} (hm : 2 ≤ m) (hN : N < m - 1) :
    (Finset.univ.filter fun z : Fin N → Bool =>
      (∑ j : Fin N, if z j then 1 else 0) % m = m - 1).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _
  have hle : (∑ j : Fin N, if z j then 1 else 0) ≤ N := by
    calc (∑ j : Fin N, if z j then 1 else 0)
        ≤ ∑ _j : Fin N, 1 := Finset.sum_le_sum fun j _ => by cases z j <;> simp
      _ = N := by simp
  have hmod : (∑ j : Fin N, if z j then 1 else 0) % m =
      ∑ j : Fin N, if z j then 1 else 0 := Nat.mod_eq_of_lt (by omega)
  omega

end PNP.KK16GapHammingPaleyZygmundCore
