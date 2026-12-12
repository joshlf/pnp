/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Raz92SubmodularMeasureCore
import PNP.GR20ComparatorCircuitLowerBoundsCore
import PNP.GR20NechiporukLowerBoundsAndModelsCore

/-!
# Semigroups of Multisets, Circuit Pre-Orders, & Concrete Formal Measures (`TR21-035 Rev 1` §§2–3, App. A)

This module formalizes Sections 2, 3, and Appendix A of Robert Robere and Jeroen Zuiddam,
*"Amortized Circuit Complexity, Formal Complexity Measures, and Catalytic Algorithms"*,
ECCC Report TR21-035, Revision 1 (October 18, 2021, `https://eccc.weizmann.ac.il/report/2021/035/`),
FOCS 2021 (`https://doi.org/10.1109/focs52979.2021.00079`):

1. **Semigroups of Multisets & Good Pre-Orders (`Section 1`, §§3.1–3.2, §3.6):**
   - Models `Multi F := F → Nat`, pointwise order `ptLe`, and the finitely-generated non-negative
     semigroup preorder `GenPreorder gens` together with `GoodGenSystem F` (Definitions 3.1–3.6,
     Lemma 3.4, and General Circuit Pre-Orders Definition 3.14 / Lemma 3.15).
2. **Additive Monotones, Catalysts, & Ranks (`Section 2`, §§3.3–3.5):**
   - Defines rational (`QAdditiveMonotone`) and real (`RAdditiveMonotone`) additive monotones,
     proving Lemma 3.7 (`catalytic_iff_pointwise_cone`), Lemma 3.8 (`catalytic_boosting`),
     Definition 3.9 (`rank`, `catRank`, `amortRank` via Mathlib `Subadditive` Fekete limits),
     Lemma 3.10 (`amortRank ≤ catRank ≤ rank`), and Lemma 3.13 (`μ(s) ≤ amortRank s`).
3. **Concrete Circuit Pre-Orders & Measures (`Section 3`, §§2.1–2.3):**
   - Instantiates `formulaPreorder n` (De Morgan formulas, exact additivity `F̃ = F = minDeMorganLeafSize`),
     `bpPreorder n` (inductive and concrete branching programs, Lemma 2.3 `∑ μ ≤ B.edges` and `μ ≤ BP̃`),
     `ccPreorder n` (comparator circuits, `CC̃ ≤ BP̃`, bridge from `SubmodularMeasure` and
     `GR20ComparatorCircuitLowerBoundsCore.SeqCompCircuit`), and `monCCPreorder n` (monotone
     comparator circuits).
4. **Separations, Examples 3.11–3.12, & Repaired Appendix A (`Section 4`, `[RZ21-E5]`):**
   - Mechanizes Example 3.11 (`R(e₁) = 2`, `R_cat(e₁) = 1`, `R̃(e₁) = 1`, tight `m + 2` catalytic
     threshold `R(m • e₁) = m + 2` for `m ≥ 2`), Example 3.12 (`R = R_cat = 2`, `R̃ = 2/3`), and
     Appendix A's explicit `16`-entry witness (`[RZ21-E5]`: fixing missing `= 2` and kernel-checking
     all `290` `M_{BP}` axioms across `μ`, `μ'`, `μ''`, proving `BP̃` is non-additive).
-/

set_option autoImplicit false

namespace PNP.RZ21SemigroupPreorderDualityCore

open scoped BigOperators
open Filter Topology
open PNP.Raz92SubmodularMeasureCore (BoolFn fnZero fnOne fnVar fnLit fnNot fnOr fnAnd fnXor
  DeMorganFormula FormalComplexityMeasure SubmodularMeasure minDeMorganLeafSize
  minDeMorganLeafSize_achievable minDeMorganLeafSize_le formalMeasure_le_leafSize)

/-! ## Section 1: Semigroups of Multisets, Good Pre-Orders, & General Circuit Pre-Orders (§§3.1–3.2, 3.6) -/

/-- Elements of the multiset semigroup `ℕ^F` represented as multiplicity vectors `F → Nat`. -/
abbrev Multi (F : Type) : Type := F → Nat

/-- Pointwise order `a ≤ b` on `Multi F`: every coordinate has `a f ≤ b f`. -/
def ptLe {F : Type} (a b : Multi F) : Prop :=
  ∀ f : F, a f ≤ b f

/-- Zero multiset `{{}}`. -/
def zeroMulti {F : Type} : Multi F := fun _ => 0

/-- Disjoint union (coordinatewise sum) `a + b` on `Multi F`. -/
def addMulti {F : Type} (a b : Multi F) : Multi F := fun f => a f + b f

/-- Natural-number scalar multiplication `k • s` (`s + ... + s`, `k` times) on `Multi F`. -/
def smulMulti {F : Type} (k : Nat) (s : Multi F) : Multi F := fun f => k * s f

/-- Basis multiset `{{f}}` with multiplicity `1` at `f` and `0` elsewhere. -/
def single {F : Type} [DecidableEq F] (f : F) : Multi F :=
  fun g => if g = f then 1 else 0

/-- Distinguished unit multiple `n • {{unit}}`. -/
def ofUnit {F : Type} [DecidableEq F] (unit : F) (n : Nat) : Multi F :=
  smulMulti n (single unit)

/-- Zero multiset evaluates to `0` at every element. -/
@[simp] theorem zeroMulti_apply {F : Type} (f : F) : zeroMulti f = 0 := rfl

/-- Addition of multisets is coordinatewise sum. -/
@[simp] theorem addMulti_apply {F : Type} (a b : Multi F) (f : F) :
    addMulti a b f = a f + b f := rfl

/-- Scalar multiplication scales multiplicities coordinatewise. -/
@[simp] theorem smulMulti_apply {F : Type} (k : Nat) (s : Multi F) (f : F) :
    smulMulti k s f = k * s f := rfl

/-- Singleton multiset has multiplicity `1` at its element. -/
@[simp] theorem single_self {F : Type} [DecidableEq F] (f : F) : single f f = 1 := by
  simp [single]

/-- Singleton multiset vanishes away from its element. -/
@[simp] theorem single_of_ne {F : Type} [DecidableEq F] {f g : F} (h : g ≠ f) :
    single f g = 0 := by
  simp [single, h]

/-- Unit multiset `ofUnit unit n` evaluates to `n` on `unit` and `0` elsewhere. -/
theorem ofUnit_apply {F : Type} [DecidableEq F] (unit : F) (n : Nat) (f : F) :
    ofUnit unit n f = if f = unit then n else 0 := by
  dsimp [ofUnit, smulMulti, single]
  split_ifs <;> simp

/-- Commutativity of multiset addition. -/
theorem addMulti_comm {F : Type} (a b : Multi F) : addMulti a b = addMulti b a := by
  funext f; exact Nat.add_comm (a f) (b f)

/-- Associativity of multiset addition. -/
theorem addMulti_assoc {F : Type} (a b c : Multi F) :
    addMulti (addMulti a b) c = addMulti a (addMulti b c) := by
  funext f; exact Nat.add_assoc (a f) (b f) (c f)

/-- Right additive identity for multisets. -/
@[simp] theorem addMulti_zero {F : Type} (a : Multi F) : addMulti a zeroMulti = a := by
  funext f; exact Nat.add_zero (a f)

/-- Left additive identity for multisets. -/
@[simp] theorem zero_addMulti {F : Type} (a : Multi F) : addMulti zeroMulti a = a := by
  funext f; exact Nat.zero_add (a f)

/-- Zero scalar multiplication yields `zeroMulti`. -/
@[simp] theorem zero_smulMulti {F : Type} (s : Multi F) : smulMulti 0 s = zeroMulti := by
  funext f; exact Nat.zero_mul (s f)

/-- Unit scalar multiplication preserves `s`. -/
@[simp] theorem one_smulMulti {F : Type} (s : Multi F) : smulMulti 1 s = s := by
  funext f; exact Nat.one_mul (s f)

/-- Successor identity for `smulMulti`. -/
theorem succ_smulMulti {F : Type} (k : Nat) (s : Multi F) :
    smulMulti (k + 1) s = addMulti (smulMulti k s) s := by
  funext f; simp [Nat.add_mul]

/-- Distributivity of `smulMulti` over scalar addition. -/
theorem add_smulMulti {F : Type} (m n : Nat) (s : Multi F) :
    smulMulti (m + n) s = addMulti (smulMulti m s) (smulMulti n s) := by
  funext f; simp [Nat.add_mul]

/-- Distributivity of `smulMulti` over multiset addition. -/
theorem smulMulti_add {F : Type} (k : Nat) (a b : Multi F) :
    smulMulti k (addMulti a b) = addMulti (smulMulti k a) (smulMulti k b) := by
  funext f; simp [Nat.mul_add]

/-- Associativity of `smulMulti` over scalar multiplication. -/
theorem smulMulti_assoc {F : Type} (m n : Nat) (s : Multi F) :
    smulMulti m (smulMulti n s) = smulMulti (m * n) s := by
  funext f; simp [Nat.mul_assoc]

/-- Zero unit multiplicity equals `zeroMulti`. -/
@[simp] theorem ofUnit_zero {F : Type} [DecidableEq F] (u : F) :
    ofUnit u 0 = zeroMulti := zero_smulMulti _

/-- Additive splitting of `ofUnit`. -/
theorem ofUnit_add {F : Type} [DecidableEq F] (u : F) (m n : Nat) :
    ofUnit u (m + n) = addMulti (ofUnit u m) (ofUnit u n) := add_smulMulti m n (single u)

/-- Scalar multiplication commutes with `ofUnit`. -/
theorem smulMulti_ofUnit {F : Type} [DecidableEq F] (u : F) (m n : Nat) :
    smulMulti m (ofUnit u n) = ofUnit u (m * n) := smulMulti_assoc m n (single u)

/-- Reflexivity of `ptLe`. -/
theorem ptLe_refl {F : Type} (a : Multi F) : ptLe a a := fun _ => Nat.le_refl _

/-- Transitivity of `ptLe`. -/
theorem ptLe_trans {F : Type} {a b c : Multi F} (h1 : ptLe a b) (h2 : ptLe b c) : ptLe a c :=
  fun f => Nat.le_trans (h1 f) (h2 f)

/-- Monotonicity of `addMulti` with respect to `ptLe`. -/
theorem ptLe_add {F : Type} {a b c d : Multi F} (h1 : ptLe a b) (h2 : ptLe c d) :
    ptLe (addMulti a c) (addMulti b d) :=
  fun f => Nat.add_le_add (h1 f) (h2 f)

/-- Every multiset is pointwise bounded by adding another multiset. -/
theorem ptLe_self_add {F : Type} (a b : Multi F) : ptLe a (addMulti a b) :=
  fun f => Nat.le_add_right (a f) (b f)

/-- Right cancellation for `ptLe` under multiset addition. -/
theorem ptLe_add_cancel_right {F : Type} {a b c : Multi F}
    (h : ptLe (addMulti a c) (addMulti b c)) : ptLe a b :=
  fun f => Nat.le_of_add_le_add_right (h f)

/-- A non-negative semigroup preorder relation on `Multi F`: reflexive, transitive, and
monotone under `addMulti`. -/
structure SemigroupPreorder (F : Type) where
  -- Underlying binary preorder relation `a ≤_P b`.
  le : Multi F → Multi F → Prop
  -- Reflexivity `a ≤_P a`.
  refl : ∀ a, le a a
  -- Transitivity `a ≤_P b → b ≤_P c → a ≤_P c`.
  trans : ∀ {a b c}, le a b → le b c → le a c
  -- Parallel / semigroup composition `a ≤_P b → c ≤_P d → a + c ≤_P b + d`.
  add_mono : ∀ {a b c d}, le a b → le c d → le (addMulti a c) (addMulti b d)

/-- Non-negativity property (Definition 3.3): `a ≤_P a + b` for all `a, b`. -/
def IsNonnegPreorder {F : Type} (P : SemigroupPreorder F) : Prop :=
  ∀ a b : Multi F, P.le a (addMulti a b)

/-- **Lemma 3.4:** A semigroup preorder extends `ptLe` if and only if `0 ≤_P s` for every `s`. -/
theorem semigroupPreorder_extends_ptLe_iff {F : Type} (P : SemigroupPreorder F) :
    (∀ a b : Multi F, ptLe a b → P.le a b) ↔ (∀ s : Multi F, P.le zeroMulti s) := by
  constructor
  · intro h s
    exact h zeroMulti s (fun _ => Nat.zero_le _)
  · intro h0 a b hab
    let c : Multi F := fun f => b f - a f
    have hbc : b = addMulti a c := by
      funext f
      exact (Nat.add_sub_of_le (hab f)).symm
    rw [hbc]
    have hle := P.add_mono (P.refl a) (h0 c)
    simpa [zero_addMulti] using hle

/-- Smallest non-negative semigroup preorder generated by a finite list of inequalities
`gens : List (Multi F × Multi F)` where each `(v, w) ∈ gens` encodes `v ≤_P w`. -/
inductive GenPreorder {F : Type} (gens : List (Multi F × Multi F)) :
    Multi F → Multi F → Prop where
  -- Forgetting / pointwise non-negativity: `a ≤ b` pointwise implies `a ≤_P b`.
  | of_ptLe {a b : Multi F} : ptLe a b → GenPreorder gens a b
  -- Generator axiom: `(v, w) ∈ gens` implies `v ≤_P w`.
  | of_gen {v w : Multi F} : (v, w) ∈ gens → GenPreorder gens v w
  -- Semigroup addition: `a ≤_P b` and `c ≤_P d` imply `a + c ≤_P b + d`.
  | add {a b c d : Multi F} :
      GenPreorder gens a b → GenPreorder gens c d →
      GenPreorder gens (addMulti a c) (addMulti b d)
  -- Transitivity: `a ≤_P b` and `b ≤_P c` imply `a ≤_P c`.
  | trans {a b c : Multi F} :
      GenPreorder gens a b → GenPreorder gens b c → GenPreorder gens a c

/-- Reflexivity of `GenPreorder`. -/
theorem GenPreorder.refl {F : Type} (gens : List (Multi F × Multi F)) (a : Multi F) :
    GenPreorder gens a a :=
  GenPreorder.of_ptLe (ptLe_refl a)

/-- Non-negativity `a ≤_P a + b` in `GenPreorder`. -/
theorem GenPreorder.nonneg {F : Type} (gens : List (Multi F × Multi F)) (a b : Multi F) :
    GenPreorder gens a (addMulti a b) :=
  GenPreorder.of_ptLe (ptLe_self_add a b)

/-- Compatibility of `GenPreorder` with natural-number scalar multiplication. -/
theorem GenPreorder.smul {F : Type} (gens : List (Multi F × Multi F))
    {a b : Multi F} (h : GenPreorder gens a b) :
    ∀ k : Nat, GenPreorder gens (smulMulti k a) (smulMulti k b)
  | 0 => by simp [GenPreorder.refl]
  | k + 1 => by
      rw [succ_smulMulti, succ_smulMulti]
      exact GenPreorder.add (GenPreorder.smul gens h k) h

/-- Monotonicity of `GenPreorder` under generator list inclusion. -/
theorem GenPreorder.mono_gens {F : Type} {g₁ g₂ : List (Multi F × Multi F)}
    (hsub : ∀ p ∈ g₁, p ∈ g₂) {a b : Multi F} (h : GenPreorder g₁ a b) :
    GenPreorder g₂ a b := by
  induction h with
  | of_ptLe hpt => exact GenPreorder.of_ptLe hpt
  | of_gen hmem => exact GenPreorder.of_gen (hsub _ hmem)
  | add _ _ iha ihb => exact GenPreorder.add iha ihb
  | trans _ _ iha ihb => exact GenPreorder.trans iha ihb

/-- Package `GenPreorder gens` as a `SemigroupPreorder F`. -/
def GenPreorder.toSemigroupPreorder {F : Type} (gens : List (Multi F × Multi F)) :
    SemigroupPreorder F where
  le := GenPreorder gens
  refl := GenPreorder.refl gens
  trans := GenPreorder.trans
  add_mono := GenPreorder.add

/-- General basis-sum bounding lemma: if every `single f ≤_P c f • unit`, then every `s : Multi F`
satisfies `s ≤_P (∑ f, s f * c f) • unit`. -/
theorem genPreorder_of_basis_bound {F : Type} [Fintype F] [DecidableEq F]
    (gens : List (Multi F × Multi F)) (u : F) (c : F → Nat)
    (hc : ∀ f : F, GenPreorder gens (single f) (ofUnit u (c f))) (s : Multi F) :
    GenPreorder gens s (ofUnit u (∑ f : F, s f * c f)) := by
  classical
  have hind : ∀ A : Finset F,
      GenPreorder gens (fun g => if g ∈ A then s g else 0)
        (ofUnit u (∑ f ∈ A, s f * c f)) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
        have hz : (fun g => if g ∈ (∅ : Finset F) then s g else 0) = zeroMulti := rfl
        rw [hz, Finset.sum_empty, ofUnit_zero]
        exact GenPreorder.refl gens zeroMulti
    | @insert f A hf ih =>
        have hsplit : (fun g => if g ∈ insert f A then s g else 0) =
            addMulti (smulMulti (s f) (single f)) (fun g => if g ∈ A then s g else 0) := by
          funext g
          by_cases hgf : g = f
          · subst hgf; simp [hf]
          · simp [Finset.mem_insert, hgf]
        rw [hsplit, Finset.sum_insert hf, ofUnit_add, ← smulMulti_ofUnit]
        exact GenPreorder.add (GenPreorder.smul gens (hc f) (s f)) ih
  simpa using hind Finset.univ

/-- **Good Finitely-Generated Preorder System (`Definition 3.6`):**
Finite generator list `gens`, distinguished unit `unit : F`, and boundedness on basis elements. -/
structure GoodGenSystem (F : Type) [Fintype F] [DecidableEq F] where
  -- Distinguished unit symbol `1 ∈ F`.
  unit : F
  -- Finite generating inequalities `(v, w)` representing `v ≤_P w`.
  gens : List (Multi F × Multi F)
  -- Boundedness on every basis element `single f`.
  bounded_basis : ∀ f : F, ∃ n : Nat, GenPreorder gens (single f) (ofUnit unit n)

/-- **Boundedness (`Definition 3.1`):** Every `s : Multi F` is upper-bounded by some multiple of `unit`. -/
theorem GoodGenSystem.bounded_all {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (s : Multi F) :
    ∃ n : Nat, GenPreorder G.gens s (ofUnit G.unit n) := by
  choose c hc using G.bounded_basis
  exact ⟨∑ f : F, s f * c f, genPreorder_of_basis_bound G.gens G.unit c hc s⟩

/-- **General Circuit Pre-Order Specification (`Definition 3.14`):**
A finite gate list `(lhs, rhs, cost)` over `BoolFn n` together with completeness (every
Boolean function is bounded by some unit count). -/
structure GeneralCircuitSpec (n : Nat) where
  -- Gate axioms `(lhs, rhs, cost)` meaning `lhs ≤_P rhs + cost • 1`.
  gates : List (List (BoolFn n) × List (BoolFn n) × Nat)
  -- Completeness: every `f : BoolFn n` can be produced from finitely many units.
  complete : ∀ f : BoolFn n,
    ∃ m : Nat, GenPreorder
      (gates.map fun g =>
        (g.1.foldr (fun h acc => addMulti (single (some h)) acc) zeroMulti,
         addMulti (g.2.1.foldr (fun h acc => addMulti (single (some h)) acc) zeroMulti)
           (ofUnit (none : Option (BoolFn n)) g.2.2)))
      (single (some f)) (ofUnit (none : Option (BoolFn n)) m)

/-- **Lemma 3.15:** Every `GeneralCircuitSpec n` induces a `GoodGenSystem (Option (BoolFn n))`. -/
noncomputable def GeneralCircuitSpec.toGoodGenSystem {n : Nat} (C : GeneralCircuitSpec n) :
    GoodGenSystem (Option (BoolFn n)) where
  unit := none
  gens := C.gates.map fun g =>
    (g.1.foldr (fun h acc => addMulti (single (some h)) acc) zeroMulti,
     addMulti (g.2.1.foldr (fun h acc => addMulti (single (some h)) acc) zeroMulti)
       (ofUnit none g.2.2))
  bounded_basis := by
    rintro (_ | f)
    · exact ⟨1, by simp [ofUnit, GenPreorder.refl]⟩
    · exact C.complete f

/-! ## Section 2: Additive Monotones, Catalysts, Boosting, & Ranks (§§3.3–3.5) -/

/-- Linear evaluation of `v : F → ℚ` on a multiset `s : Multi F`. -/
def evalQ {F : Type} [Fintype F] (v : F → ℚ) (s : Multi F) : ℚ :=
  ∑ f : F, (s f : ℚ) * v f

/-- Linear evaluation of `v : F → ℝ` on a multiset `s : Multi F`. -/
def evalR {F : Type} [Fintype F] (v : F → ℝ) (s : Multi F) : ℝ :=
  ∑ f : F, (s f : ℝ) * v f

/-- Rational linear evaluation vanishes on `zeroMulti`. -/
@[simp] theorem evalQ_zero {F : Type} [Fintype F] (v : F → ℚ) : evalQ v zeroMulti = 0 := by
  simp [evalQ]

/-- Real linear evaluation vanishes on `zeroMulti`. -/
@[simp] theorem evalR_zero {F : Type} [Fintype F] (v : F → ℝ) : evalR v zeroMulti = 0 := by
  simp [evalR]

/-- Rational linear evaluation distributes over `addMulti`. -/
theorem evalQ_add {F : Type} [Fintype F] (v : F → ℚ) (a b : Multi F) :
    evalQ v (addMulti a b) = evalQ v a + evalQ v b := by
  simp [evalQ, add_mul, Finset.sum_add_distrib]

/-- Real linear evaluation distributes over `addMulti`. -/
theorem evalR_add {F : Type} [Fintype F] (v : F → ℝ) (a b : Multi F) :
    evalR v (addMulti a b) = evalR v a + evalR v b := by
  simp [evalR, add_mul, Finset.sum_add_distrib]

/-- Rational linear evaluation scales with `smulMulti`. -/
theorem evalQ_smul {F : Type} [Fintype F] (v : F → ℚ) (k : Nat) (s : Multi F) :
    evalQ v (smulMulti k s) = (k : ℚ) * evalQ v s := by
  simp [evalQ, mul_assoc, ← Finset.mul_sum]

/-- Real linear evaluation scales with `smulMulti`. -/
theorem evalR_smul {F : Type} [Fintype F] (v : F → ℝ) (k : Nat) (s : Multi F) :
    evalR v (smulMulti k s) = (k : ℝ) * evalR v s := by
  simp [evalR, mul_assoc, ← Finset.mul_sum]

/-- Rational linear evaluation on a singleton multiset equals `v f`. -/
@[simp] theorem evalQ_single {F : Type} [Fintype F] [DecidableEq F] (v : F → ℚ) (f : F) :
    evalQ v (single f) = v f := by
  simp [evalQ, single]

/-- Real linear evaluation on a singleton multiset equals `v f`. -/
@[simp] theorem evalR_single {F : Type} [Fintype F] [DecidableEq F] (v : F → ℝ) (f : F) :
    evalR v (single f) = v f := by
  simp [evalR, single]

/-- Rational linear evaluation on `ofUnit u n` equals `(n : ℚ) * v u`. -/
@[simp] theorem evalQ_ofUnit {F : Type} [Fintype F] [DecidableEq F] (v : F → ℚ)
    (u : F) (n : Nat) : evalQ v (ofUnit u n) = (n : ℚ) * v u := by
  rw [ofUnit, evalQ_smul, evalQ_single]

/-- Real linear evaluation on `ofUnit u n` equals `(n : ℝ) * v u`. -/
@[simp] theorem evalR_ofUnit {F : Type} [Fintype F] [DecidableEq F] (v : F → ℝ)
    (u : F) (n : Nat) : evalR v (ofUnit u n) = (n : ℝ) * v u := by
  rw [ofUnit, evalR_smul, evalR_single]

/-- Real cast of `evalQ v s` coincides with `evalR` of the cast valuation. -/
theorem evalR_cast_evalQ {F : Type} [Fintype F] (v : F → ℚ) (s : Multi F) :
    evalR (fun f => (v f : ℝ)) s = ((evalQ v s : ℚ) : ℝ) := by
  dsimp [evalR, evalQ]
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Rat.cast_mul, Rat.cast_natCast]

/-- Rational-valued additive `P`-monotone normalized at `G.unit` (§3.3, §4). -/
structure QAdditiveMonotone {F : Type} [Fintype F] [DecidableEq F] (G : GoodGenSystem F) where
  -- Value assigned to each basis element `f ∈ F`.
  val : F → ℚ
  -- Non-negativity `0 ≤ val f`.
  nonneg : ∀ f : F, 0 ≤ val f
  -- Monotonicity across every generating inequality `(v, w) ∈ G.gens`.
  mono_gens : ∀ p ∈ G.gens, evalQ val p.1 ≤ evalQ val p.2
  -- Normalization `val G.unit ≤ 1`.
  norm_unit : val G.unit ≤ 1

/-- Real-valued additive `P`-monotone normalized at `G.unit` (§3.3). -/
structure RAdditiveMonotone {F : Type} [Fintype F] [DecidableEq F] (G : GoodGenSystem F) where
  -- Value assigned to each basis element `f ∈ F`.
  val : F → ℝ
  -- Non-negativity `0 ≤ val f`.
  nonneg : ∀ f : F, 0 ≤ val f
  -- Monotonicity across every generating inequality `(v, w) ∈ G.gens`.
  mono_gens : ∀ p ∈ G.gens, evalR val p.1 ≤ evalR val p.2
  -- Normalization `val G.unit ≤ 1`.
  norm_unit : val G.unit ≤ 1

/-- Embed a rational additive monotone into a real additive monotone. -/
def QAdditiveMonotone.toR {F : Type} [Fintype F] [DecidableEq F] {G : GoodGenSystem F}
    (μ : QAdditiveMonotone G) : RAdditiveMonotone G where
  val f := (μ.val f : ℝ)
  nonneg f := by exact_mod_cast μ.nonneg f
  mono_gens p hp := by
    rw [evalR_cast_evalQ, evalR_cast_evalQ]
    exact_mod_cast μ.mono_gens p hp
  norm_unit := by exact_mod_cast μ.norm_unit

/-- The zero additive monotone. -/
def QAdditiveMonotone.zero {F : Type} [Fintype F] [DecidableEq F] (G : GoodGenSystem F) :
    QAdditiveMonotone G where
  val _ := 0
  nonneg _ := le_rfl
  mono_gens _ _ := by simp [evalQ]
  norm_unit := by norm_num

/-- Non-negativity of `evalQ μ.val` on any multiset. -/
theorem QAdditiveMonotone.eval_nonneg {F : Type} [Fintype F] [DecidableEq F]
    {G : GoodGenSystem F} (μ : QAdditiveMonotone G) (s : Multi F) : 0 ≤ evalQ μ.val s :=
  Finset.sum_nonneg fun f _ => mul_nonneg (Nat.cast_nonneg _) (μ.nonneg f)

/-- Non-negativity of `evalR μ.val` on any multiset. -/
theorem RAdditiveMonotone.eval_nonneg {F : Type} [Fintype F] [DecidableEq F]
    {G : GoodGenSystem F} (μ : RAdditiveMonotone G) (s : Multi F) : 0 ≤ evalR μ.val s :=
  Finset.sum_nonneg fun f _ => mul_nonneg (Nat.cast_nonneg _) (μ.nonneg f)

/-- Monotonicity of `QAdditiveMonotone` with respect to pointwise `ptLe`. -/
theorem QAdditiveMonotone.eval_le_of_ptLe {F : Type} [Fintype F] [DecidableEq F]
    {G : GoodGenSystem F} (μ : QAdditiveMonotone G) {a b : Multi F} (h : ptLe a b) :
    evalQ μ.val a ≤ evalQ μ.val b := by
  refine Finset.sum_le_sum fun f _ => ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h f) (μ.nonneg f)

/-- Monotonicity of `RAdditiveMonotone` with respect to pointwise `ptLe`. -/
theorem RAdditiveMonotone.eval_le_of_ptLe {F : Type} [Fintype F] [DecidableEq F]
    {G : GoodGenSystem F} (μ : RAdditiveMonotone G) {a b : Multi F} (h : ptLe a b) :
    evalR μ.val a ≤ evalR μ.val b := by
  refine Finset.sum_le_sum fun f _ => ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h f) (μ.nonneg f)

/-- Monotonicity of `QAdditiveMonotone` with respect to `GenPreorder G.gens`. -/
theorem QAdditiveMonotone.eval_le_of_gen {F : Type} [Fintype F] [DecidableEq F]
    {G : GoodGenSystem F} (μ : QAdditiveMonotone G) {a b : Multi F}
    (h : GenPreorder G.gens a b) : evalQ μ.val a ≤ evalQ μ.val b := by
  induction h with
  | of_ptLe hpt => exact μ.eval_le_of_ptLe hpt
  | @of_gen v w hmem => exact μ.mono_gens (v, w) hmem
  | add _ _ iha ihb => rw [evalQ_add, evalQ_add]; exact add_le_add iha ihb
  | trans _ _ iha ihb => exact le_trans iha ihb

/-- Monotonicity of `RAdditiveMonotone` with respect to `GenPreorder G.gens`. -/
theorem RAdditiveMonotone.eval_le_of_gen {F : Type} [Fintype F] [DecidableEq F]
    {G : GoodGenSystem F} (μ : RAdditiveMonotone G) {a b : Multi F}
    (h : GenPreorder G.gens a b) : evalR μ.val a ≤ evalR μ.val b := by
  induction h with
  | of_ptLe hpt => exact μ.eval_le_of_ptLe hpt
  | @of_gen v w hmem => exact μ.mono_gens (v, w) hmem
  | add _ _ iha ihb => rw [evalR_add, evalR_add]; exact add_le_add iha ihb
  | trans _ _ iha ihb => exact le_trans iha ihb

/-- Sum of generator LHS or RHS vectors weighted by `y : Fin gens.length → Nat`. -/
def genWeightedSum {F : Type} (gens : List (Multi F × Multi F))
    (y : Fin gens.length → Nat) (proj : Multi F × Multi F → Multi F) : Multi F :=
  fun f => ∑ i : Fin gens.length, y i * proj (gens[i.1]'i.isLt) f

/-- Any nonnegative integer weight vector yields a valid `GenPreorder` inequality between its
LHS and RHS weighted sums. -/
theorem genPreorder_genWeightedSum {F : Type} (gens : List (Multi F × Multi F))
    (y : Fin gens.length → Nat) :
    GenPreorder gens (genWeightedSum gens y Prod.fst) (genWeightedSum gens y Prod.snd) := by
  have hind : ∀ A : Finset (Fin gens.length),
      GenPreorder gens
        (fun f => ∑ i ∈ A, y i * (gens[i.1]'i.isLt).1 f)
        (fun f => ∑ i ∈ A, y i * (gens[i.1]'i.isLt).2 f) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp [GenPreorder.refl]
    | @insert i A hi ih =>
        have hfst : (fun f => ∑ j ∈ insert i A, y j * (gens[j.1]'j.isLt).1 f) =
            addMulti (smulMulti (y i) (gens[i.1]'i.isLt).1)
              (fun f => ∑ j ∈ A, y j * (gens[j.1]'j.isLt).1 f) := by
          funext f; rw [Finset.sum_insert hi]; rfl
        have hsnd : (fun f => ∑ j ∈ insert i A, y j * (gens[j.1]'j.isLt).2 f) =
            addMulti (smulMulti (y i) (gens[i.1]'i.isLt).2)
              (fun f => ∑ j ∈ A, y j * (gens[j.1]'j.isLt).2 f) := by
          funext f; rw [Finset.sum_insert hi]; rfl
        rw [hfst, hsnd]
        exact GenPreorder.add
          (GenPreorder.smul gens (GenPreorder.of_gen (List.getElem_mem i.isLt)) (y i)) ih
  exact hind Finset.univ

private theorem genPreorder_to_weighted {F : Type} (gens : List (Multi F × Multi F))
    {p q : Multi F} (h : GenPreorder gens p q) :
    ∃ y : Fin gens.length → Nat,
      ptLe (addMulti p (genWeightedSum gens y Prod.snd))
        (addMulti q (genWeightedSum gens y Prod.fst)) := by
  induction h with
  | of_ptLe hpt =>
      refine ⟨fun _ => 0, fun f => ?_⟩
      simp [genWeightedSum, hpt f]
  | @of_gen v w hmem =>
      obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp hmem
      let i₀ : Fin gens.length := ⟨idx, hlt⟩
      refine ⟨fun i => if i = i₀ then 1 else 0, fun f => ?_⟩
      dsimp [genWeightedSum]
      have hs1 : (∑ i : Fin gens.length, (if i = i₀ then 1 else 0) * (gens[i.1]'i.isLt).2 f) =
          w f := by
        rw [Finset.sum_eq_single i₀]
        · simp [i₀, hget]
        · intro i _ hne; simp [hne]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      have hs2 : (∑ i : Fin gens.length, (if i = i₀ then 1 else 0) * (gens[i.1]'i.isLt).1 f) =
          v f := by
        rw [Finset.sum_eq_single i₀]
        · simp [i₀, hget]
        · intro i _ hne; simp [hne]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      simp only [hs1, hs2]
      omega
  | @add a b c d _ _ iha ihc =>
      obtain ⟨y₁, hy₁⟩ := iha
      obtain ⟨y₂, hy₂⟩ := ihc
      refine ⟨fun i => y₁ i + y₂ i, fun f => ?_⟩
      have h1 := hy₁ f
      have h2 := hy₂ f
      have hw : ∀ proj : Multi F × Multi F → Multi F,
          genWeightedSum gens (fun i => y₁ i + y₂ i) proj f =
          genWeightedSum gens y₁ proj f + genWeightedSum gens y₂ proj f := by
        intro proj
        simp [genWeightedSum, Nat.add_mul, Finset.sum_add_distrib]
      simp only [addMulti_apply, hw] at h1 h2 ⊢
      omega
  | @trans a b c _ _ ihab ihbc =>
      obtain ⟨y₁, hy₁⟩ := ihab
      obtain ⟨y₂, hy₂⟩ := ihbc
      refine ⟨fun i => y₁ i + y₂ i, fun f => ?_⟩
      have h1 := hy₁ f
      have h2 := hy₂ f
      have hw : ∀ proj : Multi F × Multi F → Multi F,
          genWeightedSum gens (fun i => y₁ i + y₂ i) proj f =
          genWeightedSum gens y₁ proj f + genWeightedSum gens y₂ proj f := by
        intro proj
        simp [genWeightedSum, Nat.add_mul, Finset.sum_add_distrib]
      simp only [addMulti_apply, hw] at h1 h2 ⊢
      omega

/-- **Lemma 3.7 (Catalytic Characterization):**
For any `a, b : Multi F`, there exists a catalyst `t` with `b + t ≤_P a + t` if and only if
there exist `y : Fin gens.length → Nat` such that `b + ∑ y_i w_i ≤ a + ∑ y_i v_i` pointwise. -/
theorem catalytic_iff_pointwise_cone {F : Type} (gens : List (Multi F × Multi F))
    (a b : Multi F) :
    (∃ t : Multi F, GenPreorder gens (addMulti b t) (addMulti a t)) ↔
    (∃ y : Fin gens.length → Nat,
      ptLe (addMulti b (genWeightedSum gens y Prod.snd))
        (addMulti a (genWeightedSum gens y Prod.fst))) := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨y, hy⟩ := genPreorder_to_weighted gens ht
    refine ⟨y, fun f => ?_⟩
    have hf := hy f
    simp only [addMulti_apply] at hf ⊢
    omega
  · rintro ⟨y, hy⟩
    refine ⟨genWeightedSum gens y Prod.snd, ?_⟩
    exact GenPreorder.trans (GenPreorder.of_ptLe hy)
      (GenPreorder.add (GenPreorder.refl gens a) (genPreorder_genWeightedSum gens y))

/-- **Lemma 3.8 (Catalytic Boosting Property):**
If `b + t ≤_P a + t`, then `m • b + t ≤_P m • a + t` for every `m : Nat`. -/
theorem catalytic_boosting {F : Type} (gens : List (Multi F × Multi F))
    {a b t : Multi F} (h : GenPreorder gens (addMulti b t) (addMulti a t)) :
    ∀ m : Nat, GenPreorder gens (addMulti (smulMulti m b) t) (addMulti (smulMulti m a) t)
  | 0 => by simp [GenPreorder.refl]
  | m + 1 => by
      have ih := catalytic_boosting gens h m
      rw [succ_smulMulti, succ_smulMulti, addMulti_assoc, addMulti_assoc]
      have hstep := GenPreorder.add (GenPreorder.refl gens (smulMulti m b)) h
      have hstep2 : GenPreorder gens (addMulti (smulMulti m b) (addMulti a t))
          (addMulti (smulMulti m a) (addMulti a t)) := by
        have hl : addMulti (smulMulti m b) (addMulti a t) = addMulti a (addMulti (smulMulti m b) t) := by
          funext f; simp [addMulti_apply]; omega
        have hr : addMulti (smulMulti m a) (addMulti a t) = addMulti a (addMulti (smulMulti m a) t) := by
          funext f; simp [addMulti_apply]; omega
        rw [hl, hr]
        exact GenPreorder.add (GenPreorder.refl gens a) ih
      exact GenPreorder.trans hstep hstep2

/-- **Rank `R(s)` (Definition 3.9):** Smallest `n : Nat` such that `s ≤_P n • unit`. -/
noncomputable def rank {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (s : Multi F) : Nat :=
  sInf { n : Nat | GenPreorder G.gens s (ofUnit G.unit n) }

/-- **Catalytic Rank `R_cat(s)` (Definition 3.9):** Smallest `n : Nat` such that
`∃ t, s + t ≤_P n • unit + t`. -/
noncomputable def catRank {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (s : Multi F) : Nat :=
  sInf { n : Nat | ∃ t : Multi F, GenPreorder G.gens (addMulti s t) (addMulti (ofUnit G.unit n) t) }

/-- `s ≤_P rank G s • unit`. -/
theorem rank_spec {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (s : Multi F) :
    GenPreorder G.gens s (ofUnit G.unit (rank G s)) :=
  Nat.sInf_mem (G.bounded_all s)

/-- Equivalence `rank G s ≤ n ↔ s ≤_P n • unit`. -/
theorem rank_le_iff {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (s : Multi F) (n : Nat) :
    rank G s ≤ n ↔ GenPreorder G.gens s (ofUnit G.unit n) := by
  constructor
  · intro hle
    exact GenPreorder.trans (rank_spec G s)
      (GenPreorder.of_ptLe fun f => by
        simp only [ofUnit_apply]
        split_ifs <;> [exact hle; exact le_rfl])
  · intro h
    exact Nat.sInf_le h

/-- Subadditivity of `rank`. -/
theorem rank_add_le {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (a b : Multi F) :
    rank G (addMulti a b) ≤ rank G a + rank G b := by
  rw [rank_le_iff, ofUnit_add]
  exact GenPreorder.add (rank_spec G a) (rank_spec G b)

/-- `rank G zeroMulti = 0`. -/
theorem rank_zero {F : Type} [Fintype F] [DecidableEq F] (G : GoodGenSystem F) :
    rank G zeroMulti = 0 :=
  Nat.eq_zero_of_le_zero ((rank_le_iff G zeroMulti 0).mpr (by simp [GenPreorder.refl]))

/-- `rank G (ofUnit G.unit n) ≤ n`. -/
theorem rank_ofUnit_le {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (n : Nat) : rank G (ofUnit G.unit n) ≤ n :=
  (rank_le_iff G (ofUnit G.unit n) n).mpr (GenPreorder.refl G.gens _)

/-- Monotonicity of `rank` with respect to `GenPreorder`. -/
theorem rank_mono {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) {a b : Multi F} (h : GenPreorder G.gens a b) :
    rank G a ≤ rank G b :=
  (rank_le_iff G a (rank G b)).mpr (GenPreorder.trans h (rank_spec G b))

/-- Existence of a catalyst achieving `catRank G s`. -/
theorem catRank_spec {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (s : Multi F) :
    ∃ t : Multi F, GenPreorder G.gens (addMulti s t) (addMulti (ofUnit G.unit (catRank G s)) t) := by
  have hne : { n : Nat | ∃ t : Multi F,
      GenPreorder G.gens (addMulti s t) (addMulti (ofUnit G.unit n) t) }.Nonempty := by
    obtain ⟨n, hn⟩ := G.bounded_all s
    exact ⟨n, zeroMulti, by simpa using hn⟩
  exact Nat.sInf_mem hne

/-- Equivalence `catRank G s ≤ n ↔ ∃ t, s + t ≤_P n • unit + t`. -/
theorem catRank_le_iff {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (s : Multi F) (n : Nat) :
    catRank G s ≤ n ↔
      ∃ t : Multi F, GenPreorder G.gens (addMulti s t) (addMulti (ofUnit G.unit n) t) := by
  constructor
  · intro hle
    obtain ⟨t, ht⟩ := catRank_spec G s
    refine ⟨t, GenPreorder.trans ht (GenPreorder.of_ptLe fun f => ?_)⟩
    simp only [addMulti_apply, ofUnit_apply]
    split_ifs <;> omega
  · intro h
    exact Nat.sInf_le h

/-- Subadditivity of `catRank`. -/
theorem catRank_add_le {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (a b : Multi F) :
    catRank G (addMulti a b) ≤ catRank G a + catRank G b := by
  rw [catRank_le_iff]
  obtain ⟨ta, hta⟩ := catRank_spec G a
  obtain ⟨tb, htb⟩ := catRank_spec G b
  refine ⟨addMulti ta tb, ?_⟩
  have h1 : addMulti (addMulti a b) (addMulti ta tb) =
      addMulti (addMulti a ta) (addMulti b tb) := by
    funext f; simp; omega
  have h2 : addMulti (ofUnit G.unit (catRank G a + catRank G b)) (addMulti ta tb) =
      addMulti (addMulti (ofUnit G.unit (catRank G a)) ta)
        (addMulti (ofUnit G.unit (catRank G b)) tb) := by
    rw [ofUnit_add]
    funext f; simp; omega
  rw [h1, h2]
  exact GenPreorder.add hta htb

/-- Subadditivity witness `Subadditive (fun m => R(m • s))` for Fekete's lemma. -/
theorem rank_smul_subadditive {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (s : Multi F) :
    Subadditive (fun m : Nat => (rank G (smulMulti m s) : ℝ)) := by
  intro m n
  change (rank G (smulMulti (m + n) s) : ℝ) ≤ (rank G (smulMulti m s) : ℝ) + (rank G (smulMulti n s) : ℝ)
  rw [add_smulMulti]
  exact_mod_cast rank_add_le G (smulMulti m s) (smulMulti n s)

/-- **Amortized Rank `R̃(s)` (Definition 3.9):**
Fekete limit `lim_{m → ∞} R(m • s) / m = inf_{m ≥ 1} R(m • s) / m`. -/
noncomputable def amortRank {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (s : Multi F) : ℝ :=
  (rank_smul_subadditive G s).lim

/-- Lower bound `0` on the Fekete ratio sequence `R(m • s) / m`. -/
theorem rank_smul_bddBelow {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (s : Multi F) :
    BddBelow (Set.range fun m : Nat => (rank G (smulMulti m s) : ℝ) / m) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Fekete convergence `Tendsto (fun m => R(m • s) / m) atTop (𝓝 (amortRank G s))`. -/
theorem tendsto_amortRank {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (s : Multi F) :
    Tendsto (fun m : Nat => (rank G (smulMulti m s) : ℝ) / m) atTop (𝓝 (amortRank G s)) :=
  (rank_smul_subadditive G s).tendsto_lim (rank_smul_bddBelow G s)

/-- Non-negativity `0 ≤ amortRank G s`. -/
theorem amortRank_nonneg {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (s : Multi F) : 0 ≤ amortRank G s :=
  ge_of_tendsto (tendsto_amortRank G s)
    (Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Fekete infimum bound `R̃(s) ≤ R(m • s) / m` for every `m ≠ 0`. -/
theorem amortRank_le_div {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (s : Multi F) {m : Nat} (hm : m ≠ 0) :
    amortRank G s ≤ (rank G (smulMulti m s) : ℝ) / m :=
  (rank_smul_subadditive G s).lim_le_div (rank_smul_bddBelow G s) hm

/-- Non-strict amortized bound `R̃(s) ≤ R(s)`. -/
theorem amortRank_le_rank {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (s : Multi F) : amortRank G s ≤ (rank G s : ℝ) := by
  simpa using amortRank_le_div G s Nat.one_ne_zero

/-- **Lemma 3.10:** `R̃(s) ≤ R_cat(s) ≤ R(s)` for all `s : Multi F`. -/
theorem amortRank_le_catRank {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (s : Multi F) : amortRank G s ≤ (catRank G s : ℝ) := by
  obtain ⟨t, ht⟩ := catRank_spec G s
  have hbound : ∀ k : Nat, k ≠ 0 →
      (rank G (smulMulti k s) : ℝ) / k ≤ (catRank G s : ℝ) + (rank G t : ℝ) / k := by
    intro k hk
    have hboost := catalytic_boosting G.gens ht k
    have hr : rank G (smulMulti k s) ≤ k * catRank G s + rank G t := by
      rw [rank_le_iff, ofUnit_add, ← smulMulti_ofUnit]
      exact GenPreorder.trans (GenPreorder.nonneg G.gens (smulMulti k s) t)
        (GenPreorder.trans hboost (GenPreorder.add (GenPreorder.refl G.gens _) (rank_spec G t)))
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hr_real : (rank G (smulMulti k s) : ℝ) ≤ (k : ℝ) * (catRank G s : ℝ) + (rank G t : ℝ) := by
      exact_mod_cast hr
    rw [div_le_iff₀ hk_pos, add_mul, div_mul_cancel₀ _ hk_pos.ne']
    linarith
  have htend_rhs : Tendsto (fun k : Nat => (catRank G s : ℝ) + (rank G t : ℝ) / k)
      atTop (𝓝 ((catRank G s : ℝ) + 0)) := by
    refine tendsto_const_nhds.add ?_
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hle := le_of_tendsto_of_tendsto (tendsto_amortRank G s) htend_rhs
    (Eventually.of_forall fun k => by
      by_cases hk : k = 0
      · subst hk; simp
      · exact hbound k hk)
  simpa using hle

/-- Catalytic rank is bounded above by ordinary rank (`R_cat(s) ≤ R(s)`). -/
theorem catRank_le_rank {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (s : Multi F) : catRank G s ≤ rank G s := by
  rw [catRank_le_iff]
  exact ⟨zeroMulti, by simpa using rank_spec G s⟩

/-- **Lemma 3.13 (real monotones):** For every `RAdditiveMonotone G` and `s`, `μ(s) ≤ R̃(s)`. -/
theorem rAdditiveMonotone_le_amortRank {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (μ : RAdditiveMonotone G) (s : Multi F) :
    evalR μ.val s ≤ amortRank G s := by
  have hle_m : ∀ m : Nat, m ≠ 0 → evalR μ.val s ≤ (rank G (smulMulti m s) : ℝ) / m := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hgen := μ.eval_le_of_gen (rank_spec G (smulMulti m s))
    rw [evalR_smul, evalR_ofUnit] at hgen
    have h1 : (rank G (smulMulti m s) : ℝ) * μ.val G.unit ≤ (rank G (smulMulti m s) : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) μ.norm_unit
    rw [le_div_iff₀ hm_pos]
    linarith
  exact ge_of_tendsto (tendsto_amortRank G s)
    (eventually_atTop.mpr ⟨1, fun m hm => hle_m m (by omega)⟩)

/-- **Lemma 3.13 (rational monotones):** For every `QAdditiveMonotone G` and `s`, `μ(s) ≤ R̃(s)`. -/
theorem qAdditiveMonotone_le_amortRank {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (μ : QAdditiveMonotone G) (s : Multi F) :
    (evalQ μ.val s : ℝ) ≤ amortRank G s := by
  have h := rAdditiveMonotone_le_amortRank G μ.toR s
  simpa [QAdditiveMonotone.toR, evalR_cast_evalQ] using h

/-- Subadditivity of `amortRank`. -/
theorem amortRank_add_le {F : Type} [Fintype F] [DecidableEq F]
    (G : GoodGenSystem F) (a b : Multi F) :
    amortRank G (addMulti a b) ≤ amortRank G a + amortRank G b := by
  have hle : ∀ m : Nat, m ≠ 0 →
      (rank G (smulMulti m (addMulti a b)) : ℝ) / m ≤
        (rank G (smulMulti m a) : ℝ) / m + (rank G (smulMulti m b) : ℝ) / m := by
    intro m _
    rw [smulMulti_add, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
    exact_mod_cast rank_add_le G (smulMulti m a) (smulMulti m b)
  exact le_of_tendsto_of_tendsto (tendsto_amortRank G (addMulti a b))
    ((tendsto_amortRank G a).add (tendsto_amortRank G b))
    (eventually_atTop.mpr ⟨1, fun m hm => hle m (by omega)⟩)

/-! ## Section 3: Concrete Circuit Models as Pre-Orders (§§2.1–2.3) -/

/-- Carrier `F_n ∪ {1}` encoded as `Option (BoolFn n)`, with `none` as the cost unit `1`. -/
abbrev CircuitElem (n : Nat) : Type := Option (BoolFn n)

/-- Distinguished unit element `1 ∈ F_n ∪ {1}` (`none`). -/
def unitElem (n : Nat) : CircuitElem n := none

/-- Generating inequalities of the Boolean formula preorder `≤_F` (Definition 2.2). -/
noncomputable def formulaGens (n : Nat) : List (Multi (CircuitElem n) × Multi (CircuitElem n)) :=
  [(single (some (fnZero n)), zeroMulti), (single (some (fnOne n)), zeroMulti)] ++
  ((Finset.univ : Finset (Fin n)).toList.flatMap fun i =>
    [(single (some (fnLit i true)), single (unitElem n)),
     (single (some (fnLit i false)), single (unitElem n))]) ++
  ((Finset.univ : Finset (BoolFn n)).toList.flatMap fun f =>
    (Finset.univ : Finset (BoolFn n)).toList.flatMap fun g =>
      [(single (some (fnAnd f g)), addMulti (single (some f)) (single (some g))),
       (single (some (fnOr f g)), addMulti (single (some f)) (single (some g)))])

/-- Membership of the zero-constant axiom `{{0}} ≤ {{}}` in `formulaGens n`. -/
theorem formulaGens_mem_zero (n : Nat) :
    (single (some (fnZero n)), (zeroMulti : Multi (CircuitElem n))) ∈ formulaGens n := by
  simp [formulaGens]

/-- Membership of the one-constant axiom `{{1}} ≤ {{}}` in `formulaGens n`. -/
theorem formulaGens_mem_one (n : Nat) :
    (single (some (fnOne n)), (zeroMulti : Multi (CircuitElem n))) ∈ formulaGens n := by
  simp [formulaGens]

/-- Membership of the literal axiom `{{ℓ}} ≤ {{unit}}` in `formulaGens n`. -/
theorem formulaGens_mem_lit {n : Nat} (i : Fin n) (pos : Bool) :
    (single (some (fnLit i pos)), single (unitElem n)) ∈ formulaGens n := by
  simp only [formulaGens, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
    true_and]
  left; right
  refine ⟨i, ?_⟩
  cases pos <;> simp

/-- Membership of the conjunction axiom `{{f ∧ g}} ≤ {{f, g}}` in `formulaGens n`. -/
theorem formulaGens_mem_and {n : Nat} (f g : BoolFn n) :
    (single (some (fnAnd f g)), addMulti (single (some f)) (single (some g))) ∈ formulaGens n := by
  simp only [formulaGens, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
    true_and]
  right
  exact ⟨f, g, by simp⟩

/-- Membership of the disjunction axiom `{{f ∨ g}} ≤ {{f, g}}` in `formulaGens n`. -/
theorem formulaGens_mem_or {n : Nat} (f g : BoolFn n) :
    (single (some (fnOr f g)), addMulti (single (some f)) (single (some g))) ∈ formulaGens n := by
  simp only [formulaGens, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
    true_and]
  right
  exact ⟨f, g, by simp⟩

private theorem deMorganFormula_genPreorder {n : Nat} : ∀ φ : DeMorganFormula n,
    GenPreorder (formulaGens n) (single (some φ.eval)) (ofUnit (unitElem n) φ.leafSize)
  | .const false => by
      rw [show (DeMorganFormula.const false).eval = fnZero n from rfl,
        show (DeMorganFormula.const false).leafSize = 0 from rfl, ofUnit_zero]
      exact GenPreorder.of_gen (by simp [formulaGens])
  | .const true => by
      rw [show (DeMorganFormula.const true).eval = fnOne n from rfl,
        show (DeMorganFormula.const true).leafSize = 0 from rfl, ofUnit_zero]
      exact GenPreorder.of_gen (by simp [formulaGens])
  | .lit i pos => by
      have hmem : (single (some (fnLit i pos)), single (unitElem n)) ∈ formulaGens n := by
        simp only [formulaGens, List.mem_append, List.mem_flatMap, Finset.mem_toList,
          Finset.mem_univ, true_and]
        left; right
        refine ⟨i, ?_⟩
        cases pos <;> simp
      change GenPreorder (formulaGens n) (single (some (fnLit i pos))) (ofUnit (unitElem n) 1)
      rw [ofUnit, one_smulMulti]
      exact GenPreorder.of_gen hmem
  | .and l r => by
      have ihl := deMorganFormula_genPreorder l
      have ihr := deMorganFormula_genPreorder r
      have hmem : (single (some (fnAnd l.eval r.eval)),
          addMulti (single (some l.eval)) (single (some r.eval))) ∈ formulaGens n := by
        simp only [formulaGens, List.mem_append, List.mem_flatMap, Finset.mem_toList,
          Finset.mem_univ, true_and]
        right
        exact ⟨l.eval, r.eval, by simp⟩
      change GenPreorder (formulaGens n) (single (some (fnAnd l.eval r.eval)))
        (ofUnit (unitElem n) (l.leafSize + r.leafSize))
      rw [ofUnit_add]
      exact GenPreorder.trans (GenPreorder.of_gen hmem) (GenPreorder.add ihl ihr)
  | .or l r => by
      have ihl := deMorganFormula_genPreorder l
      have ihr := deMorganFormula_genPreorder r
      have hmem : (single (some (fnOr l.eval r.eval)),
          addMulti (single (some l.eval)) (single (some r.eval))) ∈ formulaGens n := by
        simp only [formulaGens, List.mem_append, List.mem_flatMap, Finset.mem_toList,
          Finset.mem_univ, true_and]
        right
        exact ⟨l.eval, r.eval, by simp⟩
      change GenPreorder (formulaGens n) (single (some (fnOr l.eval r.eval)))
        (ofUnit (unitElem n) (l.leafSize + r.leafSize))
      rw [ofUnit_add]
      exact GenPreorder.trans (GenPreorder.of_gen hmem) (GenPreorder.add ihl ihr)

/-- Good preorder system `formulaPreorder n` for Boolean formulas (`§2.1`). -/
noncomputable def formulaPreorder (n : Nat) : GoodGenSystem (CircuitElem n) where
  unit := unitElem n
  gens := formulaGens n
  bounded_basis := by
    rintro (_ | f)
    · exact ⟨1, by simp [unitElem, ofUnit, GenPreorder.refl]⟩
    · obtain ⟨φ, hφ⟩ := PNP.Raz92SubmodularMeasureCore.exists_deMorganFormula f
      exact ⟨φ.leafSize, hφ ▸ deMorganFormula_genPreorder φ⟩

/-- Additive formula potential `s(1) + ∑_{f} s(f) * minDeMorganLeafSize f`. -/
noncomputable def formulaPotential {n : Nat} (s : Multi (CircuitElem n)) : Nat :=
  s (unitElem n) + ∑ f : BoolFn n, s (some f) * minDeMorganLeafSize f

private theorem minDeMorganLeafSize_const_zero (n : Nat) :
    minDeMorganLeafSize (fnZero n) = 0 :=
  Nat.eq_zero_of_le_zero (minDeMorganLeafSize_le (.const false) rfl)

private theorem minDeMorganLeafSize_const_one (n : Nat) :
    minDeMorganLeafSize (fnOne n) = 0 :=
  Nat.eq_zero_of_le_zero (minDeMorganLeafSize_le (.const true) rfl)

private theorem minDeMorganLeafSize_lit {n : Nat} (i : Fin n) (pos : Bool) :
    minDeMorganLeafSize (fnLit i pos) ≤ 1 :=
  minDeMorganLeafSize_le (.lit i pos) rfl

private theorem minDeMorganLeafSize_and {n : Nat} (f g : BoolFn n) :
    minDeMorganLeafSize (fnAnd f g) ≤ minDeMorganLeafSize f + minDeMorganLeafSize g := by
  obtain ⟨φf, hφf, hszf⟩ := minDeMorganLeafSize_achievable f
  obtain ⟨φg, hφg, hszg⟩ := minDeMorganLeafSize_achievable g
  rw [← hszf, ← hszg]
  exact minDeMorganLeafSize_le (.and φf φg) (by
    funext x; simp [DeMorganFormula.eval, fnAnd, hφf, hφg])

private theorem minDeMorganLeafSize_or {n : Nat} (f g : BoolFn n) :
    minDeMorganLeafSize (fnOr f g) ≤ minDeMorganLeafSize f + minDeMorganLeafSize g := by
  obtain ⟨φf, hφf, hszf⟩ := minDeMorganLeafSize_achievable f
  obtain ⟨φg, hφg, hszg⟩ := minDeMorganLeafSize_achievable g
  rw [← hszf, ← hszg]
  exact minDeMorganLeafSize_le (.or φf φg) (by
    funext x; simp [DeMorganFormula.eval, fnOr, hφf, hφg])

/-- `formulaPotential` on a singleton Boolean function equals its minimum De Morgan leaf size. -/
theorem formulaPotential_single_some {n : Nat} (f : BoolFn n) :
    formulaPotential (single (some f)) = minDeMorganLeafSize f := by
  dsimp [formulaPotential, unitElem]
  rw [single_of_ne (by simp), Nat.zero_add, Finset.sum_eq_single f]
  · simp
  · intro g _ hne; simp [single_of_ne (show (some g : CircuitElem n) ≠ some f by simp [hne])]
  · intro h; exact absurd (Finset.mem_univ f) h

/-- `formulaPotential` on `m` units equals `m`. -/
theorem formulaPotential_ofUnit {n : Nat} (m : Nat) :
    formulaPotential (ofUnit (unitElem n) m) = m := by
  simp [formulaPotential, unitElem, ofUnit_apply]

/-- Additivity of `formulaPotential`. -/
theorem formulaPotential_add {n : Nat} (a b : Multi (CircuitElem n)) :
    formulaPotential (addMulti a b) = formulaPotential a + formulaPotential b := by
  dsimp [formulaPotential]
  simp only [Nat.add_mul, Finset.sum_add_distrib]
  omega

/-- Monotonicity of `formulaPotential` along `GenPreorder (formulaGens n)`. -/
theorem formulaPotential_mono {n : Nat} {a b : Multi (CircuitElem n)}
    (h : GenPreorder (formulaGens n) a b) :
    formulaPotential a ≤ formulaPotential b := by
  induction h with
  | of_ptLe hpt =>
      dsimp [formulaPotential]
      refine Nat.add_le_add (hpt _) (Finset.sum_le_sum fun f _ => ?_)
      exact Nat.mul_le_mul_right _ (hpt _)
  | @of_gen v w hmem =>
      simp only [formulaGens, List.mem_append, List.mem_flatMap, Finset.mem_toList,
        Finset.mem_univ, true_and] at hmem
      rcases hmem with (h0 | ⟨i, hlit⟩) | ⟨f, g, hop⟩
      · rcases List.mem_cons.mp h0 with h1 | h2
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rw [formulaPotential_single_some, minDeMorganLeafSize_const_zero]
          exact Nat.zero_le _
        · have h2' := List.mem_singleton.mp h2
          rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
          rw [formulaPotential_single_some, minDeMorganLeafSize_const_one]
          exact Nat.zero_le _
      · rcases List.mem_cons.mp hlit with h1 | h2
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rw [formulaPotential_single_some,
            show single (unitElem n) = ofUnit (unitElem n) 1 by rw [ofUnit, one_smulMulti],
            formulaPotential_ofUnit]
          exact minDeMorganLeafSize_lit i true
        · have h2' := List.mem_singleton.mp h2
          rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
          rw [formulaPotential_single_some,
            show single (unitElem n) = ofUnit (unitElem n) 1 by rw [ofUnit, one_smulMulti],
            formulaPotential_ofUnit]
          exact minDeMorganLeafSize_lit i false
      · rcases List.mem_cons.mp hop with h1 | h2
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rw [formulaPotential_add, formulaPotential_single_some, formulaPotential_single_some,
            formulaPotential_single_some]
          exact minDeMorganLeafSize_and f g
        · have h2' := List.mem_singleton.mp h2
          rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
          rw [formulaPotential_add, formulaPotential_single_some, formulaPotential_single_some,
            formulaPotential_single_some]
          exact minDeMorganLeafSize_or f g
  | add _ _ iha ihb =>
      rw [formulaPotential_add, formulaPotential_add]; exact Nat.add_le_add iha ihb
  | trans _ _ iha ihb => exact Nat.le_trans iha ihb

/-- **Boolean Formula Additivity & Non-Amortization (`§2.1`):**
For every `s : Multi (CircuitElem n)`, `rank = catRank = amortRank = formulaPotential s`; in
particular for any `f : BoolFn n`, `F(f) = F_cat(f) = F̃(f) = minDeMorganLeafSize f` and
`F(a + b) = F(a) + F(b)`. -/
theorem formula_rank_eq_potential {n : Nat} (s : Multi (CircuitElem n)) :
    rank (formulaPreorder n) s = formulaPotential s ∧
    catRank (formulaPreorder n) s = formulaPotential s ∧
    amortRank (formulaPreorder n) s = (formulaPotential s : ℝ) := by
  let costElem : CircuitElem n → Nat
    | none => 1
    | some f => minDeMorganLeafSize f
  have hcost : ∀ e : CircuitElem n,
      GenPreorder (formulaGens n) (single e) (ofUnit (unitElem n) (costElem e)) := by
    rintro (_ | f)
    · rw [show unitElem n = none from rfl, ofUnit, one_smulMulti]
      exact GenPreorder.refl _ _
    · obtain ⟨φ, hev, hsz⟩ := minDeMorganLeafSize_achievable f
      simpa [costElem, ← hsz, hev] using deMorganFormula_genPreorder φ
  have hpot_eq : ∀ u : Multi (CircuitElem n),
      (∑ e : CircuitElem n, u e * costElem e) = formulaPotential u := by
    intro u
    rw [Fintype.sum_option]
    dsimp [formulaPotential, unitElem, costElem]
    simp
  have hrank : rank (formulaPreorder n) s = formulaPotential s := by
    apply le_antisymm
    · rw [rank_le_iff]
      change GenPreorder (formulaGens n) s (ofUnit (unitElem n) (formulaPotential s))
      simpa [hpot_eq s] using
        genPreorder_of_basis_bound (formulaGens n) (unitElem n) costElem hcost s
    · have hm := formulaPotential_mono (rank_spec (formulaPreorder n) s)
      change formulaPotential s ≤ formulaPotential (ofUnit (unitElem n) (rank (formulaPreorder n) s)) at hm
      rwa [formulaPotential_ofUnit] at hm
  have hcat : catRank (formulaPreorder n) s = formulaPotential s := by
    apply le_antisymm
    · exact le_trans (catRank_le_rank _ s) hrank.le
    · obtain ⟨t, ht⟩ := catRank_spec (formulaPreorder n) s
      have hm := formulaPotential_mono ht
      change formulaPotential (addMulti s t) ≤
        formulaPotential (addMulti (ofUnit (unitElem n) (catRank (formulaPreorder n) s)) t) at hm
      rw [formulaPotential_add, formulaPotential_add, formulaPotential_ofUnit] at hm
      omega
  have hamort : amortRank (formulaPreorder n) s = (formulaPotential s : ℝ) := by
    have hsmul_rank : ∀ m : Nat, rank (formulaPreorder n) (smulMulti m s) = m * formulaPotential s := by
      intro m
      apply le_antisymm
      · rw [rank_le_iff]
        change GenPreorder (formulaGens n) (smulMulti m s)
          (ofUnit (unitElem n) (m * formulaPotential s))
        have hm := genPreorder_of_basis_bound (formulaGens n) (unitElem n) costElem hcost (smulMulti m s)
        have hsum : (∑ e : CircuitElem n, smulMulti m s e * costElem e) = m * formulaPotential s := by
          rw [hpot_eq (smulMulti m s)]
          dsimp [formulaPotential]
          simp [mul_assoc, Finset.mul_sum, Nat.mul_add]
        rwa [hsum] at hm
      · have hm := formulaPotential_mono (rank_spec (formulaPreorder n) (smulMulti m s))
        change formulaPotential (smulMulti m s) ≤
          formulaPotential (ofUnit (unitElem n) (rank (formulaPreorder n) (smulMulti m s))) at hm
        rw [formulaPotential_ofUnit] at hm
        have hlow : m * formulaPotential s ≤ formulaPotential (smulMulti m s) := by
          dsimp [formulaPotential]
          simp [mul_assoc, Finset.mul_sum, Nat.mul_add]
        exact le_trans hlow hm
    have htend_const : Tendsto (fun m : Nat => (rank (formulaPreorder n) (smulMulti m s) : ℝ) / m)
        atTop (𝓝 (formulaPotential s : ℝ)) := by
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
      dsimp only
      rw [hsmul_rank m, Nat.cast_mul]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm0]
    exact tendsto_nhds_unique (tendsto_amortRank (formulaPreorder n) s) htend_const
  exact ⟨hrank, hcat, hamort⟩

/-- Embed any `FormalComplexityMeasure n` into `RAdditiveMonotone (formulaPreorder n)`. -/
def formalMeasureToFormulaMonotone {n : Nat} (μ : FormalComplexityMeasure n) :
    RAdditiveMonotone (formulaPreorder n) where
  val
    | none => 1
    | some f => μ.val f
  nonneg
    | none => zero_le_one
    | some f => μ.nonneg f
  mono_gens := by
    rintro ⟨v, w⟩ hp
    simp only [formulaPreorder, formulaGens, List.mem_append, List.mem_flatMap, Finset.mem_toList,
      Finset.mem_univ, true_and] at hp
    rcases hp with (h0 | ⟨i, hlit⟩) | ⟨f, g, hop⟩
    · rcases List.mem_cons.mp h0 with h1 | h2
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rw [evalR_zero, evalR_single]
        exact le_of_eq μ.zero_eq
      · have h2' := List.mem_singleton.mp h2
        rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
        rw [evalR_zero, evalR_single]
        exact le_of_eq μ.one_eq
    · rcases List.mem_cons.mp hlit with h1 | h2
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        simpa [unitElem] using μ.lit_le_one i true
      · have h2' := List.mem_singleton.mp h2
        rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
        simpa [unitElem] using μ.lit_le_one i false
    · rcases List.mem_cons.mp hop with h1 | h2
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        simpa [evalR_add] using μ.and_le f g
      · have h2' := List.mem_singleton.mp h2
        rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
        simpa [evalR_add] using μ.or_le f g
  norm_unit := le_rfl

/-- Generating inequalities of the branching program preorder `≤_BP` (Definition 2.4). -/
noncomputable def bpGens (n : Nat) : List (Multi (CircuitElem n) × Multi (CircuitElem n)) :=
  (if n = 0 then
    [(single (some (fnZero n)), zeroMulti), (single (some (fnOne n)), zeroMulti)]
   else []) ++
  ((Finset.univ : Finset (Fin n)).toList.map fun i =>
    (addMulti (single (some (fnLit i true))) (single (some (fnLit i false))),
     ofUnit (unitElem n) 2)) ++
  ((Finset.univ : Finset (BoolFn n)).toList.flatMap fun f =>
    (Finset.univ : Finset (Fin n)).toList.map fun i =>
      (addMulti (single (some (fnAnd f (fnLit i true))))
        (single (some (fnAnd f (fnLit i false)))),
       addMulti (single (some f)) (ofUnit (unitElem n) 2))) ++
  ((Finset.univ : Finset (BoolFn n)).toList.flatMap fun f =>
    (Finset.univ : Finset (BoolFn n)).toList.map fun g =>
      (single (some (fnOr f g)), addMulti (single (some f)) (single (some g))))

private theorem bpGens_mem_varPair {n : Nat} (i : Fin n) :
    (addMulti (single (some (fnLit i true))) (single (some (fnLit i false))),
      ofUnit (unitElem n) 2) ∈ bpGens n := by
  simp only [bpGens, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and]
  left; left; right
  exact ⟨i, rfl⟩

private theorem bpGens_mem_branch {n : Nat} (f : BoolFn n) (i : Fin n) :
    (addMulti (single (some (fnAnd f (fnLit i true))))
      (single (some (fnAnd f (fnLit i false)))),
      addMulti (single (some f)) (ofUnit (unitElem n) 2)) ∈ bpGens n := by
  simp only [bpGens, List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and]
  left; right
  exact ⟨f, i, rfl⟩

private theorem bpGens_mem_or {n : Nat} (f g : BoolFn n) :
    (single (some (fnOr f g)), addMulti (single (some f)) (single (some g))) ∈ bpGens n := by
  simp only [bpGens, List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and]
  right
  exact ⟨f, g, rfl⟩

private def bpListOr {n : Nat} : List (BoolFn n) → BoolFn n
  | [] => fnZero n
  | g :: gs => fnOr g (bpListOr gs)

private theorem bpGens_bounded_fn {n : Nat} (f : BoolFn n) :
    ∃ m : Nat, GenPreorder (bpGens n) (single (some f)) (ofUnit (unitElem n) m) := by
  by_cases hn : n = 0
  · subst hn
    have hconst : f = fnZero 0 ∨ f = fnOne 0 := by
      cases h0 : f Fin.elim0
      · left; funext x; exact (congrArg f (Subsingleton.elim x Fin.elim0)).trans h0
      · right; funext x; exact (congrArg f (Subsingleton.elim x Fin.elim0)).trans h0
    refine ⟨0, ?_⟩
    rcases hconst with rfl | rfl
    · exact GenPreorder.of_gen (by simp [bpGens])
    · exact GenPreorder.of_gen (by simp [bpGens])
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let i₀ : Fin n := ⟨0, hn_pos⟩
    have hlit : ∀ (i : Fin n) (pos : Bool),
        GenPreorder (bpGens n) (single (some (fnLit i pos))) (ofUnit (unitElem n) 2) := by
      intro i pos
      refine GenPreorder.trans (GenPreorder.of_ptLe ?_) (GenPreorder.of_gen (bpGens_mem_varPair i))
      cases pos
      · intro x; simp [addMulti_apply]
      · exact ptLe_self_add _ _
    have hzero : GenPreorder (bpGens n) (single (some (fnZero n))) (ofUnit (unitElem n) 4) := by
      have hz_eq : fnZero n = fnAnd (fnLit i₀ false) (fnLit i₀ true) := by
        funext x; simp [fnZero, fnAnd, fnLit]
      rw [hz_eq]
      have hbr := GenPreorder.of_gen (bpGens_mem_branch (fnLit i₀ false) i₀)
      have hstep : GenPreorder (bpGens n)
          (single (some (fnAnd (fnLit i₀ false) (fnLit i₀ true))))
          (addMulti (single (some (fnLit i₀ false))) (ofUnit (unitElem n) 2)) :=
        GenPreorder.trans (GenPreorder.nonneg _ _ _) hbr
      refine GenPreorder.trans hstep ?_
      rw [show ofUnit (unitElem n) 4 = addMulti (ofUnit (unitElem n) 2) (ofUnit (unitElem n) 2) by
        rw [← ofUnit_add]]
      exact GenPreorder.add (hlit i₀ false) (GenPreorder.refl _ _)
    have hbranch_lit : ∀ (g : BoolFn n) (i : Fin n) (pos : Bool),
        GenPreorder (bpGens n) (single (some (fnAnd g (fnLit i pos))))
          (addMulti (single (some g)) (ofUnit (unitElem n) 2)) := by
      intro g i pos
      have hfor : ptLe (single (some (fnAnd g (fnLit i pos))))
          (addMulti (single (some (fnAnd g (fnLit i true))))
            (single (some (fnAnd g (fnLit i false))))) := by
        cases pos
        · intro z; simp [addMulti_apply]
        · exact ptLe_self_add _ _
      exact GenPreorder.trans (GenPreorder.of_ptLe hfor) (GenPreorder.of_gen (bpGens_mem_branch g i))
    let minterm : (Fin n → Bool) → BoolFn n := fun a x => decide (x = a)
    have hminterm : ∀ a : Fin n → Bool,
        ∃ m : Nat, GenPreorder (bpGens n) (single (some (minterm a))) (ofUnit (unitElem n) m) := by
      intro a
      let prefixTerm : (k : Nat) → k ≤ n → BoolFn n := fun k hk x =>
        decide (∀ j : Fin n, j.1 < k → x j = a j)
      have hpref : ∀ (k : Nat) (hk : k ≤ n),
          ∃ m : Nat, GenPreorder (bpGens n) (single (some (prefixTerm k hk)))
            (ofUnit (unitElem n) m) := by
        intro k
        induction k with
        | zero =>
            intro hk
            have hone : prefixTerm 0 hk = fnOne n := by
              funext x; simp [prefixTerm, fnOne]
            have hor : fnOne n = fnOr (fnLit i₀ true) (fnLit i₀ false) := by
              funext x; simp [fnOne, fnOr, fnLit]
            rw [hone, hor]
            refine ⟨4, GenPreorder.trans (GenPreorder.of_gen (bpGens_mem_or _ _)) ?_⟩
            rw [show ofUnit (unitElem n) 4 = addMulti (ofUnit (unitElem n) 2) (ofUnit (unitElem n) 2) by
              rw [← ofUnit_add]]
            exact GenPreorder.add (hlit i₀ true) (hlit i₀ false)
        | succ k ih =>
            intro hk
            obtain ⟨m, hm⟩ := ih (Nat.le_of_succ_le hk)
            let ik : Fin n := ⟨k, hk⟩
            have hand_eq : prefixTerm (k + 1) hk =
                fnAnd (prefixTerm k (Nat.le_of_succ_le hk)) (fnLit ik (a ik)) := by
              funext x
              rw [Bool.eq_iff_iff]
              simp only [prefixTerm, fnAnd, fnLit, ik, Bool.and_eq_true, decide_eq_true_eq]
              cases ha : a ⟨k, hk⟩
              · simp only [Bool.false_eq_true, ↓reduceIte]
                constructor
                · intro h
                  refine ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), ?_⟩
                  have h1 := h ⟨k, hk⟩ (Nat.lt_succ_self k)
                  rw [ha] at h1
                  simp [h1]
                · rintro ⟨hprev, hxk⟩ j hj
                  by_cases hjk : j.1 = k
                  · have hj' : j = ⟨k, hk⟩ := Fin.ext hjk
                    subst hj'
                    simp only [ha]
                    simpa using hxk
                  · exact hprev j (by omega)
              · simp only [↓reduceIte]
                constructor
                · intro h
                  refine ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), ?_⟩
                  have h1 := h ⟨k, hk⟩ (Nat.lt_succ_self k)
                  rw [ha] at h1
                  exact h1
                · rintro ⟨hprev, hxk⟩ j hj
                  by_cases hjk : j.1 = k
                  · have hj' : j = ⟨k, hk⟩ := Fin.ext hjk
                    subst hj'
                    simp only [ha]
                    exact hxk
                  · exact hprev j (by omega)
            rw [hand_eq]
            refine ⟨m + 2, ?_⟩
            rw [ofUnit_add]
            exact GenPreorder.trans (hbranch_lit _ ik (a ik))
              (GenPreorder.add hm (GenPreorder.refl _ _))
      obtain ⟨m, hm⟩ := hpref n le_rfl
      have heq : minterm a = prefixTerm n le_rfl := by
        funext x
        rw [show (minterm a x = prefixTerm n le_rfl x) ↔ (minterm a x = true ↔ prefixTerm n le_rfl x = true)
          from Bool.eq_iff_iff]
        simp only [minterm, prefixTerm, decide_eq_true_eq]
        exact ⟨fun h j _ => congrFun h j, fun h => funext fun j => h j j.isLt⟩
      rw [heq]
      exact ⟨m, hm⟩
    have hlistOr : ∀ l : List (BoolFn n),
        (∀ g ∈ l, ∃ m : Nat, GenPreorder (bpGens n) (single (some g)) (ofUnit (unitElem n) m)) →
        ∃ m : Nat, GenPreorder (bpGens n) (single (some (bpListOr l))) (ofUnit (unitElem n) m) := by
      intro l hl
      induction l with
      | nil => exact ⟨4, hzero⟩
      | cons g gs ih =>
          obtain ⟨mg, hmg⟩ := hl g List.mem_cons_self
          obtain ⟨mgs, hmgs⟩ := ih fun g' hg' => hl g' (List.mem_cons_of_mem g hg')
          refine ⟨mg + mgs, ?_⟩
          rw [ofUnit_add]
          exact GenPreorder.trans (GenPreorder.of_gen (bpGens_mem_or g (bpListOr gs)))
            (GenPreorder.add hmg hmgs)
    let minList : List (BoolFn n) :=
      ((Finset.univ : Finset (Fin n → Bool)).filter (fun a => f a = true)).toList.map minterm
    have hf_eq : f = bpListOr minList := by
      have hor_mem : ∀ (l : List (BoolFn n)) (x : Fin n → Bool),
          bpListOr l x = true ↔ ∃ g ∈ l, g x = true := by
        intro l x
        induction l with
        | nil => simp [bpListOr, fnZero]
        | cons g gs ih =>
            simp only [bpListOr, fnOr, Bool.or_eq_true, ih]
            constructor
            · rintro (hg | ⟨g', hg', hx⟩)
              · exact ⟨g, List.mem_cons_self, hg⟩
              · exact ⟨g', List.mem_cons_of_mem g hg', hx⟩
            · rintro ⟨g', hg', hx⟩
              rcases List.mem_cons.mp hg' with rfl | hgs
              · exact Or.inl hx
              · exact Or.inr ⟨g', hgs, hx⟩
      funext x
      rw [Bool.eq_iff_iff, hor_mem]
      simp only [minList, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro hx
        refine ⟨minterm x, ⟨x, hx, rfl⟩, ?_⟩
        simp [minterm]
      · rintro ⟨_, ⟨a, ha, rfl⟩, hax⟩
        have heqx : x = a := by simpa [minterm] using hax
        rwa [heqx]
    rw [hf_eq]
    refine hlistOr minList fun g hg => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
    exact hminterm a

/-- Good preorder system `bpPreorder n` for deterministic branching programs (`§2.2`). -/
noncomputable def bpPreorder (n : Nat) : GoodGenSystem (CircuitElem n) where
  unit := unitElem n
  gens := bpGens n
  bounded_basis := by
    rintro (_ | f)
    · exact ⟨1, by simp [unitElem, ofUnit, GenPreorder.refl]⟩
    · exact bpGens_bounded_fn f

/-- Branching program formal complexity measure (`§1`, `§2.2` / `M_{BP}`). -/
structure BPMeasure (n : Nat) where
  -- Real value assigned to each `n`-variable Boolean function.
  val : BoolFn n → ℝ
  -- Non-negativity `0 ≤ val f`.
  nonneg : ∀ f : BoolFn n, 0 ≤ val f
  -- Disjunction subadditivity `val (f ∨ g) ≤ val f + val g`.
  or_le : ∀ f g : BoolFn n, val (fnOr f g) ≤ val f + val g
  -- Variable branching inequality `val (f ∧ x_i) + val (f ∧ ¬x_i) ≤ val f + 2`.
  branch_le : ∀ (f : BoolFn n) (i : Fin n),
    val (fnAnd f (fnLit i true)) + val (fnAnd f (fnLit i false)) ≤ val f + 2
  -- Root literal pair bound `val (x_i) + val (¬x_i) ≤ 2`.
  var_pair_le : ∀ i : Fin n, val (fnLit i true) + val (fnLit i false) ≤ 2

/-- Rational-valued branching program complexity measure (`ℚ`-valued `M_{BP}`). -/
structure QBPMeasure (n : Nat) where
  -- Rational value assigned to each `n`-variable Boolean function.
  val : BoolFn n → ℚ
  -- Non-negativity `0 ≤ val f`.
  nonneg : ∀ f : BoolFn n, 0 ≤ val f
  -- Disjunction subadditivity `val (f ∨ g) ≤ val f + val g`.
  or_le : ∀ f g : BoolFn n, val (fnOr f g) ≤ val f + val g
  -- Variable branching inequality `val (f ∧ x_i) + val (f ∧ ¬x_i) ≤ val f + 2`.
  branch_le : ∀ (f : BoolFn n) (i : Fin n),
    val (fnAnd f (fnLit i true)) + val (fnAnd f (fnLit i false)) ≤ val f + 2
  -- Root literal pair bound `val (x_i) + val (¬x_i) ≤ 2`.
  var_pair_le : ∀ i : Fin n, val (fnLit i true) + val (fnLit i false) ≤ 2

/-- Embed any `BPMeasure n` (`n ≥ 1`) into `RAdditiveMonotone (bpPreorder n)`. -/
def BPMeasure.toRAdditiveMonotone {n : Nat} (hn : 1 ≤ n) (μ : BPMeasure n) :
    RAdditiveMonotone (bpPreorder n) where
  val
    | none => 1
    | some f => μ.val f
  nonneg
    | none => zero_le_one
    | some f => μ.nonneg f
  mono_gens := by
    rintro ⟨v, w⟩ hp
    have hne : n ≠ 0 := by omega
    simp only [bpPreorder, bpGens, hne, ↓reduceIte, List.nil_append, List.mem_append, List.mem_map,
      List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hp
    rcases hp with (⟨i, hpair⟩ | ⟨f, i, hbr⟩) | ⟨f, g, hor⟩
    · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      rw [evalR_add, evalR_single, evalR_single, evalR_ofUnit]
      dsimp [unitElem]
      rw [mul_one]
      exact μ.var_pair_le i
    · rcases Prod.mk.inj hbr with ⟨rfl, rfl⟩
      rw [evalR_add, evalR_single, evalR_add, evalR_single, evalR_single, evalR_ofUnit]
      dsimp [unitElem]
      rw [mul_one]
      exact μ.branch_le f i
    · rcases Prod.mk.inj hor with ⟨rfl, rfl⟩
      rw [evalR_single, evalR_add, evalR_single, evalR_single]
      exact μ.or_le f g
  norm_unit := le_rfl

/-- Extract a `BPMeasure n` from any `RAdditiveMonotone (bpPreorder n)`. -/
def rAdditiveMonotoneToBPMeasure {n : Nat} (μ : RAdditiveMonotone (bpPreorder n)) :
    BPMeasure n where
  val f := μ.val (some f)
  nonneg f := μ.nonneg (some f)
  or_le f g := by
    have h := μ.mono_gens _ (bpGens_mem_or f g)
    rw [evalR_single, evalR_add, evalR_single, evalR_single] at h
    exact h
  branch_le f i := by
    have h := μ.mono_gens _ (bpGens_mem_branch f i)
    have hu : μ.val (unitElem n) ≤ 1 := μ.norm_unit
    rw [evalR_add, evalR_single, evalR_single, evalR_add, evalR_single, evalR_ofUnit] at h
    norm_num at h ⊢
    linarith
  var_pair_le i := by
    have h := μ.mono_gens _ (bpGens_mem_varPair i)
    have hu : μ.val (unitElem n) ≤ 1 := μ.norm_unit
    rw [evalR_add, evalR_single, evalR_single, evalR_ofUnit] at h
    norm_num at h ⊢
    linarith

/-- Embed any `QBPMeasure n` (`n ≥ 1`) into `QAdditiveMonotone (bpPreorder n)`. -/
def QBPMeasure.toQAdditiveMonotone {n : Nat} (hn : 1 ≤ n) (μ : QBPMeasure n) :
    QAdditiveMonotone (bpPreorder n) where
  val
    | none => 1
    | some f => μ.val f
  nonneg
    | none => zero_le_one
    | some f => μ.nonneg f
  mono_gens := by
    rintro ⟨v, w⟩ hp
    have hne : n ≠ 0 := by omega
    simp only [bpPreorder, bpGens, hne, ↓reduceIte, List.nil_append, List.mem_append, List.mem_map,
      List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hp
    rcases hp with (⟨i, hpair⟩ | ⟨f, i, hbr⟩) | ⟨f, g, hor⟩
    · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      rw [evalQ_add, evalQ_single, evalQ_single, evalQ_ofUnit]
      dsimp [unitElem]
      rw [mul_one]
      exact μ.var_pair_le i
    · rcases Prod.mk.inj hbr with ⟨rfl, rfl⟩
      rw [evalQ_add, evalQ_single, evalQ_add, evalQ_single, evalQ_single, evalQ_ofUnit]
      dsimp [unitElem]
      rw [mul_one]
      exact μ.branch_le f i
    · rcases Prod.mk.inj hor with ⟨rfl, rfl⟩
      rw [evalQ_single, evalQ_add, evalQ_single, evalQ_single]
      exact μ.or_le f g
  norm_unit := le_rfl

/-- Extract a `QBPMeasure n` from any `QAdditiveMonotone (bpPreorder n)`. -/
def qAdditiveMonotoneToQBPMeasure {n : Nat} (μ : QAdditiveMonotone (bpPreorder n)) :
    QBPMeasure n where
  val f := μ.val (some f)
  nonneg f := μ.nonneg (some f)
  or_le f g := by
    have h := μ.mono_gens _ (bpGens_mem_or f g)
    rw [evalQ_single, evalQ_add, evalQ_single, evalQ_single] at h
    exact h
  branch_le f i := by
    have h := μ.mono_gens _ (bpGens_mem_branch f i)
    have hu : μ.val (unitElem n) ≤ 1 := μ.norm_unit
    rw [evalQ_add, evalQ_single, evalQ_single, evalQ_add, evalQ_single, evalQ_ofUnit] at h
    norm_num at h ⊢
    linarith
  var_pair_le i := by
    have h := μ.mono_gens _ (bpGens_mem_varPair i)
    have hu : μ.val (unitElem n) ≤ 1 := μ.norm_unit
    rw [evalQ_add, evalQ_single, evalQ_single, evalQ_ofUnit] at h
    norm_num at h ⊢
    linarith

/-- Inductive multi-start deterministic branching program (`Lemma 2.3` growth construction). -/
inductive InductiveBP (n : Nat) : Type where
  -- Empty branching program with no sinks and `0` edges.
  | empty : InductiveBP n
  -- Create a new source querying `x_i`, producing two new sinks `x_i` and `¬x_i` (`+2` edges).
  | addVar (B : InductiveBP n) (i : Fin n) : InductiveBP n
  -- Query `x_i` at an existing sink `k`, replacing `f` with `f ∧ x_i` and `f ∧ ¬x_i` (`+2` edges).
  | querySink (B : InductiveBP n) (k : Nat) (i : Fin n) : InductiveBP n
  -- Merge two distinct existing sinks `j < k` into `f_j ∨ f_k` (`+0` edges).
  | mergeSinks (B : InductiveBP n) (j k : Nat) : InductiveBP n

/-- Total number of directed query edges (`2` per variable query) in an `InductiveBP n`. -/
def InductiveBP.edges {n : Nat} : InductiveBP n → Nat
  | .empty => 0
  | .addVar B _ => B.edges + 2
  | .querySink B _ _ => B.edges + 2
  | .mergeSinks B _ _ => B.edges

/-- List of Boolean functions computed at the active output sinks of an `InductiveBP n`. -/
def InductiveBP.sinks {n : Nat} : InductiveBP n → List (BoolFn n)
  | .empty => []
  | .addVar B i => fnLit i true :: fnLit i false :: B.sinks
  | .querySink B k i =>
      match B.sinks[k]? with
      | some f =>
          fnAnd f (fnLit i true) :: fnAnd f (fnLit i false) :: (B.sinks.eraseIdx k)
      | none => B.sinks
  | .mergeSinks B j k =>
      if _hjk : j < k then
        match B.sinks[j]?, B.sinks[k]? with
        | some fj, some fk =>
            fnOr fj fk :: ((B.sinks.eraseIdx k).eraseIdx j)
        | _, _ => B.sinks
      else B.sinks

/-- Convert a list of Boolean functions into a `Multi (CircuitElem n)`. -/
def listToMulti {n : Nat} : List (BoolFn n) → Multi (CircuitElem n)
  | [] => zeroMulti
  | f :: fs => addMulti (single (some f)) (listToMulti fs)

private theorem listToMulti_eraseIdx {n : Nat} (l : List (BoolFn n)) (k : Nat) (hk : k < l.length) :
    listToMulti l = addMulti (single (some l[k])) (listToMulti (l.eraseIdx k)) := by
  induction l generalizing k with
  | nil => cases hk
  | cons x xs ih =>
      cases k with
      | zero => rfl
      | succ k =>
          have hk' : k < xs.length := by simpa using hk
          have hih := ih k hk'
          simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ, listToMulti]
          rw [hih]
          funext e; simp [addMulti_apply]; omega

private theorem listSum_eraseIdx_real {α : Type} (v : α → ℝ) (l : List α) (k : Nat) (hk : k < l.length) :
    (l.map v).sum = v l[k] + ((l.eraseIdx k).map v).sum := by
  induction l generalizing k with
  | nil => cases hk
  | cons x xs ih =>
      cases k with
      | zero => simp
      | succ k =>
          have hk' : k < xs.length := by simpa using hk
          simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ, List.map_cons, List.sum_cons]
          rw [ih k hk']
          ring

/-- **Lemma 2.3 (Preorder Soundness):** Every `InductiveBP n` satisfies
`listToMulti B.sinks ≤_BP B.edges • 1`. -/
theorem inductiveBP_genPreorder {n : Nat} (B : InductiveBP n) :
    GenPreorder (bpGens n) (listToMulti B.sinks) (ofUnit (unitElem n) B.edges) := by
  induction B with
  | empty =>
      rw [InductiveBP.sinks, listToMulti, InductiveBP.edges, ofUnit_zero]
      exact GenPreorder.refl _ _
  | addVar B i ih =>
      simp only [InductiveBP.sinks, InductiveBP.edges, listToMulti]
      rw [Nat.add_comm B.edges 2, ofUnit_add, ← addMulti_assoc]
      exact GenPreorder.add (GenPreorder.of_gen (bpGens_mem_varPair i)) ih
  | querySink B k i ih =>
      simp only [InductiveBP.sinks, InductiveBP.edges]
      cases hget : B.sinks[k]? with
      | none =>
          exact GenPreorder.trans ih (GenPreorder.of_ptLe fun e => by
            simp only [ofUnit_apply]; split_ifs <;> omega)
      | some f =>
          have hk : k < B.sinks.length := by
            by_contra hle
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hle)] at hget
            cases hget
          have hval : B.sinks[k] = f := by simpa [hget] using List.getElem?_eq_some_iff.mp hget |>.2
          have hl := listToMulti_eraseIdx B.sinks k hk
          rw [hval] at hl
          rw [hl] at ih
          simp only [listToMulti]
          rw [← addMulti_assoc, ofUnit_add]
          have hstep : GenPreorder (bpGens n)
              (addMulti (addMulti (single (some (fnAnd f (fnLit i true))))
                (single (some (fnAnd f (fnLit i false))))) (listToMulti (B.sinks.eraseIdx k)))
              (addMulti (addMulti (single (some f)) (ofUnit (unitElem n) 2))
                (listToMulti (B.sinks.eraseIdx k))) :=
            GenPreorder.add (GenPreorder.of_gen (bpGens_mem_branch f i)) (GenPreorder.refl _ _)
          have hrearr : GenPreorder (bpGens n)
              (addMulti (addMulti (single (some f)) (ofUnit (unitElem n) 2))
                (listToMulti (B.sinks.eraseIdx k)))
              (addMulti (ofUnit (unitElem n) B.edges) (ofUnit (unitElem n) 2)) := by
            have heq : addMulti (addMulti (single (some f)) (ofUnit (unitElem n) 2))
                (listToMulti (B.sinks.eraseIdx k)) =
                addMulti (addMulti (single (some f)) (listToMulti (B.sinks.eraseIdx k)))
                  (ofUnit (unitElem n) 2) := by
              funext e; simp [addMulti_apply]; omega
            rw [heq]
            exact GenPreorder.add ih (GenPreorder.refl _ _)
          exact GenPreorder.trans hstep hrearr
  | mergeSinks B j k ih =>
      by_cases hjk : j < k
      · simp only [InductiveBP.sinks, InductiveBP.edges, hjk, ↓reduceDIte]
        cases hgetj : B.sinks[j]? with
        | none => exact ih
        | some fj =>
            cases hgetk : B.sinks[k]? with
            | none => exact ih
            | some fk =>
                have hj_lt : j < B.sinks.length := by
                  by_contra hle
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hle)] at hgetj
                  cases hgetj
                have hk_lt : k < B.sinks.length := by
                  by_contra hle
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hle)] at hgetk
                  cases hgetk
                have hvalk : B.sinks[k] = fk := List.getElem?_eq_some_iff.mp hgetk |>.2
                have hlk := listToMulti_eraseIdx B.sinks k hk_lt
                rw [hvalk] at hlk
                let es := B.sinks.eraseIdx k
                have hj_erase : j < es.length := by
                  dsimp [es]; rw [List.length_eraseIdx_of_lt hk_lt]; omega
                have hvalj : es[j] = fj := by
                  dsimp [es]
                  rw [List.getElem_eraseIdx_of_lt hj_erase (by omega : j < k)]
                  exact List.getElem?_eq_some_iff.mp hgetj |>.2
                have hlj := listToMulti_eraseIdx es j hj_erase
                rw [hvalj] at hlj
                change listToMulti B.sinks = addMulti (single (some fk)) (listToMulti es) at hlk
                rw [hlk, hlj] at ih
                simp only [listToMulti]
                have hstep : GenPreorder (bpGens n)
                    (addMulti (single (some (fnOr fj fk))) (listToMulti (es.eraseIdx j)))
                    (addMulti (addMulti (single (some fj)) (single (some fk)))
                      (listToMulti (es.eraseIdx j))) :=
                  GenPreorder.add (GenPreorder.of_gen (bpGens_mem_or fj fk)) (GenPreorder.refl _ _)
                have heq : addMulti (addMulti (single (some fj)) (single (some fk)))
                    (listToMulti (es.eraseIdx j)) =
                    addMulti (single (some fk))
                      (addMulti (single (some fj)) (listToMulti (es.eraseIdx j))) := by
                  funext e; simp [addMulti_apply]; omega
                rw [heq] at hstep
                exact GenPreorder.trans hstep ih
      · simp only [InductiveBP.sinks, InductiveBP.edges, hjk, ↓reduceDIte]
        exact ih

/-- **Lemma 2.3 (Inductive Measure Bound):** For any `InductiveBP n` and `μ : BPMeasure n`,
`∑_{f ∈ B.sinks} μ.val f ≤ B.edges`. -/
theorem inductiveBP_sum_measure_le {n : Nat} (B : InductiveBP n) (μ : BPMeasure n) :
    (B.sinks.map μ.val).sum ≤ (B.edges : ℝ) := by
  induction B with
  | empty => simp [InductiveBP.sinks, InductiveBP.edges]
  | addVar B i ih =>
      simp only [InductiveBP.sinks, InductiveBP.edges, List.map_cons, List.sum_cons, Nat.cast_add,
        Nat.cast_ofNat]
      linarith [μ.var_pair_le i]
  | querySink B k i ih =>
      simp only [InductiveBP.sinks, InductiveBP.edges]
      cases hget : B.sinks[k]? with
      | none => simp only [Nat.cast_add, Nat.cast_ofNat]; linarith
      | some f =>
          have hk : k < B.sinks.length := by
            by_contra hle
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hle)] at hget
            cases hget
          have hval : B.sinks[k] = f := List.getElem?_eq_some_iff.mp hget |>.2
          have hl := listSum_eraseIdx_real μ.val B.sinks k hk
          rw [hval] at hl
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_ofNat]
          linarith [μ.branch_le f i]
  | mergeSinks B j k ih =>
      by_cases hjk : j < k
      · simp only [InductiveBP.sinks, InductiveBP.edges, hjk, ↓reduceDIte]
        cases hgetj : B.sinks[j]? with
        | none => exact ih
        | some fj =>
            cases hgetk : B.sinks[k]? with
            | none => exact ih
            | some fk =>
                have hj_lt : j < B.sinks.length := by
                  by_contra hle
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hle)] at hgetj
                  cases hgetj
                have hk_lt : k < B.sinks.length := by
                  by_contra hle
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hle)] at hgetk
                  cases hgetk
                have hvalk : B.sinks[k] = fk := List.getElem?_eq_some_iff.mp hgetk |>.2
                have hlk := listSum_eraseIdx_real μ.val B.sinks k hk_lt
                rw [hvalk] at hlk
                let es := B.sinks.eraseIdx k
                have hj_erase : j < es.length := by
                  dsimp [es]; rw [List.length_eraseIdx_of_lt hk_lt]; omega
                have hvalj : es[j] = fj := by
                  dsimp [es]
                  rw [List.getElem_eraseIdx_of_lt hj_erase (by omega : j < k)]
                  exact List.getElem?_eq_some_iff.mp hgetj |>.2
                have hlj := listSum_eraseIdx_real μ.val es j hj_erase
                rw [hvalj] at hlj
                change (List.map μ.val B.sinks).sum = μ.val fk + (List.map μ.val es).sum at hlk
                rw [hlk, hlj] at ih
                simp only [List.map_cons, List.sum_cons]
                linarith [μ.or_le fj fk]
      · simp only [InductiveBP.sinks, InductiveBP.edges, hjk, ↓reduceDIte]
        exact ih

/-- Concrete topological multi-start branching program DAG (`§2.2`): start nodes query a variable,
internal query nodes have out-degree 2, and output sinks collect path-conjunction ORs. -/
structure ConcreteBP (n : Nat) where
  -- Number of nodes `0 .. numNodes - 1` in topological order.
  numNodes : Nat
  -- Query specification at non-sink nodes `some (var, out0, out1)` with `u < out0, u < out1`.
  query : Fin numNodes → Option (Fin n × Fin numNodes × Fin numNodes)
  -- Acyclicity for branch `x_i = false`.
  out0_gt : ∀ u i o0 o1, query u = some (i, o0, o1) → u.1 < o0.1
  -- Acyclicity for branch `x_i = true`.
  out1_gt : ∀ u i o0 o1, query u = some (i, o0, o1) → u.1 < o1.1
  -- Dedicated start nodes (must be query nodes).
  starts : Fin numNodes → Bool
  -- Dedicated output sink indices.
  outputs : List (Fin numNodes)

/-- Edge count `2 * (number of query nodes)` of a `ConcreteBP n`. -/
def ConcreteBP.edges {n : Nat} (B : ConcreteBP n) : Nat :=
  2 * ((Finset.univ : Finset (Fin B.numNodes)).filter fun u => (B.query u).isSome).card

/-- Reachability function computed at node `v` from `starts` up to topological index `v`. -/
def ConcreteBP.evalNode {n : Nat} (B : ConcreteBP n) (x : Fin n → Bool) : Fin B.numNodes → Bool
  | v =>
      let fromStart := B.starts v
      let fromPreds := (List.finRange v.1).any fun u =>
        match B.query ⟨u.1, Nat.lt_trans u.2 v.2⟩ with
        | none => false
        | some (i, o0, o1) =>
            B.evalNode x ⟨u.1, Nat.lt_trans u.2 v.2⟩ &&
              ((o0 = v && !x i) || (o1 = v && x i))
      fromStart || fromPreds
termination_by v => v.1
decreasing_by
  exact u.2

/-- **Comparator Circuit Preorder `≤_CC` (`§2.3`, Definition 2.5):**
Generating inequalities `{{f ∨ g, f ∧ g}} ≤ {{f, g}}` and `{{ℓ}} ≤ {{1}}`. -/
noncomputable def ccGens (n : Nat) : List (Multi (CircuitElem n) × Multi (CircuitElem n)) :=
  (if n = 0 then
    [(single (some (fnZero n)), zeroMulti), (single (some (fnOne n)), zeroMulti)]
   else []) ++
  ((Finset.univ : Finset (Fin n)).toList.flatMap fun i =>
    [(single (some (fnLit i true)), single (unitElem n)),
     (single (some (fnLit i false)), single (unitElem n))]) ++
  ((Finset.univ : Finset (BoolFn n)).toList.flatMap fun f =>
    (Finset.univ : Finset (BoolFn n)).toList.map fun g =>
      (addMulti (single (some (fnOr f g))) (single (some (fnAnd f g))),
       addMulti (single (some f)) (single (some g))))

/-- Membership of the zero-input zero-constant axiom `{{0}} ≤ {{}}` in `ccGens 0`. -/
theorem ccGens_zero_mem_zero :
    (single (some (fnZero 0)), (zeroMulti : Multi (CircuitElem 0))) ∈ ccGens 0 := by
  simp [ccGens]

/-- Membership of the zero-input one-constant axiom `{{1}} ≤ {{}}` in `ccGens 0`. -/
theorem ccGens_zero_mem_one :
    (single (some (fnOne 0)), (zeroMulti : Multi (CircuitElem 0))) ∈ ccGens 0 := by
  simp [ccGens]

/-- Membership of the literal axiom `{{ℓ}} ≤ {{unit}}` in `ccGens n`. -/
theorem ccGens_mem_lit {n : Nat} (i : Fin n) (pos : Bool) :
    (single (some (fnLit i pos)), single (unitElem n)) ∈ ccGens n := by
  simp only [ccGens, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
    true_and]
  left; right
  refine ⟨i, ?_⟩
  cases pos <;> simp

/-- Membership of the comparator gate axiom `{{f ∨ g, f ∧ g}} ≤ {{f, g}}` in `ccGens n`. -/
theorem ccGens_mem_comp {n : Nat} (f g : BoolFn n) :
    (addMulti (single (some (fnOr f g))) (single (some (fnAnd f g))),
      addMulti (single (some f)) (single (some g))) ∈ ccGens n := by
  simp only [ccGens, List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and]
  right
  exact ⟨f, g, rfl⟩

/-- Every `≤_BP` generator holds in `≤_CC` (`§2.3` simulation: `f ∧ x_i, f ∧ ¬x_i` via 2 comparators). -/
theorem bpGens_subset_ccPreorder {n : Nat} {a b : Multi (CircuitElem n)}
    (h : GenPreorder (bpGens n) a b) : GenPreorder (ccGens n) a b := by
  induction h with
  | of_ptLe hpt => exact GenPreorder.of_ptLe hpt
  | of_gen hmem =>
      by_cases hn : n = 0
      · subst hn
        simp only [bpGens, ↓reduceIte, List.mem_append, List.mem_map, List.mem_flatMap,
          Finset.mem_toList, Finset.mem_univ, true_and] at hmem
        rcases hmem with ((h0 | ⟨i, _⟩) | ⟨_, i, _⟩) | ⟨f, g, hor⟩
        · exact GenPreorder.of_gen (by
            simp only [ccGens, ↓reduceIte, List.mem_append]
            left; left; exact h0)
        · exact Fin.elim0 i
        · exact Fin.elim0 i
        · rcases Prod.mk.inj hor with ⟨rfl, rfl⟩
          exact GenPreorder.trans (GenPreorder.nonneg _ _ _) (GenPreorder.of_gen (ccGens_mem_comp f g))
      · simp only [bpGens, hn, ↓reduceIte, List.nil_append, List.mem_append, List.mem_map,
          List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hmem
        rcases hmem with (⟨i, hpair⟩ | ⟨f, i, hbr⟩) | ⟨f, g, hor⟩
        · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          rw [show ofUnit (unitElem n) 2 = addMulti (single (unitElem n)) (single (unitElem n)) by
            rw [show (2 : Nat) = 1 + 1 from rfl, ofUnit_add, ofUnit, one_smulMulti]]
          exact GenPreorder.add (GenPreorder.of_gen (ccGens_mem_lit i true))
            (GenPreorder.of_gen (ccGens_mem_lit i false))
        · rcases Prod.mk.inj hbr with ⟨rfl, rfl⟩
          have hid1 : fnAnd (fnOr f (fnLit i true)) (fnLit i false) = fnAnd f (fnLit i false) := by
            funext x; simp only [fnAnd, fnOr, fnLit]; cases x i <;> simp
          have hid2 : fnOr (fnOr f (fnLit i true)) (fnLit i false) = fnOne n := by
            funext x; simp only [fnOr, fnLit, fnOne]; cases x i <;> simp
          have hg1 : GenPreorder (ccGens n)
              (addMulti (single (some (fnAnd f (fnLit i true)))) (single (some (fnOr f (fnLit i true)))))
              (addMulti (single (some f)) (single (some (fnLit i true)))) := by
            rw [addMulti_comm (single (some (fnAnd f (fnLit i true))))]
            exact GenPreorder.of_gen (ccGens_mem_comp f (fnLit i true))
          have hg2 : GenPreorder (ccGens n)
              (addMulti (single (some (fnAnd f (fnLit i false)))) (single (some (fnOne n))))
              (addMulti (single (some (fnOr f (fnLit i true)))) (single (some (fnLit i false)))) := by
            rw [← hid1, ← hid2, addMulti_comm (single (some (fnAnd _ _)))]
            exact GenPreorder.of_gen (ccGens_mem_comp (fnOr f (fnLit i true)) (fnLit i false))
          have hlit_pair : GenPreorder (ccGens n)
              (addMulti (single (some (fnLit i true))) (single (some (fnLit i false))))
              (ofUnit (unitElem n) 2) := by
            rw [show ofUnit (unitElem n) 2 = addMulti (single (unitElem n)) (single (unitElem n)) by
              rw [show (2 : Nat) = 1 + 1 from rfl, ofUnit_add, ofUnit, one_smulMulti]]
            exact GenPreorder.add (GenPreorder.of_gen (ccGens_mem_lit i true))
              (GenPreorder.of_gen (ccGens_mem_lit i false))
          have hc1 : GenPreorder (ccGens n)
              (addMulti (addMulti (single (some (fnAnd f (fnLit i true))))
                (single (some (fnAnd f (fnLit i false))))) (single (some (fnOne n))))
              (addMulti (single (some (fnAnd f (fnLit i true))))
                (addMulti (single (some (fnOr f (fnLit i true)))) (single (some (fnLit i false))))) := by
            have heq : addMulti (addMulti (single (some (fnAnd f (fnLit i true))))
                (single (some (fnAnd f (fnLit i false))))) (single (some (fnOne n))) =
                addMulti (single (some (fnAnd f (fnLit i true))))
                  (addMulti (single (some (fnAnd f (fnLit i false)))) (single (some (fnOne n)))) :=
              addMulti_assoc _ _ _
            rw [heq]
            exact GenPreorder.add (GenPreorder.refl _ _) hg2
          have hc2 : GenPreorder (ccGens n)
              (addMulti (single (some (fnAnd f (fnLit i true))))
                (addMulti (single (some (fnOr f (fnLit i true)))) (single (some (fnLit i false)))))
              (addMulti (addMulti (single (some f)) (single (some (fnLit i true))))
                (single (some (fnLit i false)))) := by
            have heq1 : addMulti (single (some (fnAnd f (fnLit i true))))
                (addMulti (single (some (fnOr f (fnLit i true)))) (single (some (fnLit i false)))) =
                addMulti (addMulti (single (some (fnAnd f (fnLit i true))))
                  (single (some (fnOr f (fnLit i true))))) (single (some (fnLit i false))) :=
              (addMulti_assoc _ _ _).symm
            rw [heq1]
            exact GenPreorder.add hg1 (GenPreorder.refl _ _)
          have hc3 : GenPreorder (ccGens n)
              (addMulti (addMulti (single (some f)) (single (some (fnLit i true))))
                (single (some (fnLit i false))))
              (addMulti (single (some f)) (ofUnit (unitElem n) 2)) := by
            rw [addMulti_assoc]
            exact GenPreorder.add (GenPreorder.refl _ _) hlit_pair
          exact GenPreorder.trans (GenPreorder.nonneg _ _ (single (some (fnOne n))))
            (GenPreorder.trans hc1 (GenPreorder.trans hc2 hc3))
        · rcases Prod.mk.inj hor with ⟨rfl, rfl⟩
          exact GenPreorder.trans (GenPreorder.nonneg _ _ _) (GenPreorder.of_gen (ccGens_mem_comp f g))
  | add _ _ iha ihb => exact GenPreorder.add iha ihb
  | trans _ _ iha ihb => exact GenPreorder.trans iha ihb

/-- Good preorder system `ccPreorder n` for comparator circuits (`§2.3`). -/
noncomputable def ccPreorder (n : Nat) : GoodGenSystem (CircuitElem n) where
  unit := unitElem n
  gens := ccGens n
  bounded_basis := by
    rintro (_ | f)
    · exact ⟨1, by simp [unitElem, ofUnit, GenPreorder.refl]⟩
    · obtain ⟨m, hm⟩ := bpGens_bounded_fn f
      exact ⟨m, bpGens_subset_ccPreorder hm⟩

/-- **Comparator Circuit Simulation (`§2.3`):** `CC(s) ≤ BP(s)`, `CC_cat(s) ≤ BP_cat(s)`,
and `CC̃(s) ≤ BP̃(s)` for every multiset `s`. -/
theorem cc_rank_le_bp_rank {n : Nat} (s : Multi (CircuitElem n)) :
    rank (ccPreorder n) s ≤ rank (bpPreorder n) s ∧
    catRank (ccPreorder n) s ≤ catRank (bpPreorder n) s ∧
    amortRank (ccPreorder n) s ≤ amortRank (bpPreorder n) s := by
  have hr : ∀ k : Nat, rank (ccPreorder n) (smulMulti k s) ≤ rank (bpPreorder n) (smulMulti k s) :=
    fun k => (rank_le_iff _ _ _).mpr (bpGens_subset_ccPreorder (rank_spec (bpPreorder n) _))
  refine ⟨by simpa using hr 1, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := catRank_spec (bpPreorder n) s
    exact (catRank_le_iff _ _ _).mpr ⟨t, bpGens_subset_ccPreorder ht⟩
  · exact le_of_tendsto_of_tendsto (tendsto_amortRank (ccPreorder n) s)
      (tendsto_amortRank (bpPreorder n) s)
      (Eventually.of_forall fun m => div_le_div_of_nonneg_right
        (by exact_mod_cast hr m) (Nat.cast_nonneg m))

/-- Embed any `Raz92SubmodularMeasureCore.SubmodularMeasure n` into `BPMeasure n` (`§2.3`). -/
def submodularToBPMeasure {n : Nat} (μ : SubmodularMeasure n) : BPMeasure n where
  val := μ.val
  nonneg := μ.nonneg
  or_le f g := by linarith [μ.submod f g, μ.nonneg (fnAnd f g)]
  branch_le f i := by
    have h1 := μ.submod f (fnLit i true)
    have h2 := μ.submod (fnOr f (fnLit i true)) (fnLit i false)
    have hor : fnOr (fnOr f (fnLit i true)) (fnLit i false) = fnOne n := by
      funext x; simp only [fnOr, fnLit, fnOne]; cases x i <;> simp
    have hand : fnAnd (fnOr f (fnLit i true)) (fnLit i false) = fnAnd f (fnLit i false) := by
      funext x; simp only [fnAnd, fnOr, fnLit]; cases x i <;> simp
    rw [hor, hand, μ.one_eq, zero_add] at h2
    linarith [μ.lit_le i true, μ.lit_le i false]
  var_pair_le i := by linarith [μ.lit_le i true, μ.lit_le i false]

/-- Embed any `Raz92SubmodularMeasureCore.SubmodularMeasure n` into `RAdditiveMonotone (ccPreorder n)`. -/
def submodularToCCMonotone {n : Nat} (μ : SubmodularMeasure n) :
    RAdditiveMonotone (ccPreorder n) where
  val
    | none => 1
    | some f => μ.val f
  nonneg
    | none => zero_le_one
    | some f => μ.nonneg f
  mono_gens := by
    rintro ⟨v, w⟩ hp
    by_cases hn : n = 0
    · subst hn
      simp only [ccPreorder, ccGens, ↓reduceIte, List.mem_append, List.mem_flatMap, List.mem_map,
        Finset.mem_toList, Finset.mem_univ, true_and] at hp
      rcases hp with ((h0 | ⟨i, _⟩) | ⟨f, g, hcomp⟩)
      · rcases List.mem_cons.mp h0 with h | h
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          rw [evalR_zero, evalR_single]
          exact le_of_eq μ.zero_eq
        · have h' := List.mem_singleton.mp h
          rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
          rw [evalR_zero, evalR_single]
          exact le_of_eq μ.one_eq
      · exact Fin.elim0 i
      · rcases Prod.mk.inj hcomp with ⟨rfl, rfl⟩
        simpa [evalR_add] using μ.submod f g
    · simp only [ccPreorder, ccGens, hn, ↓reduceIte, List.nil_append, List.mem_append,
        List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨i, hlit⟩ | ⟨f, g, hcomp⟩
      · rcases List.mem_cons.mp hlit with h | h
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          simpa [unitElem] using μ.lit_le i true
        · have h' := List.mem_singleton.mp h
          rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
          simpa [unitElem] using μ.lit_le i false
      · rcases Prod.mk.inj hcomp with ⟨rfl, rfl⟩
        simpa [evalR_add] using μ.submod f g
  norm_unit := le_rfl

/-- Bridge `GR20ComparatorCircuitLowerBoundsCore.SeqCompCircuit n w` wire evaluation into
`ccPreorder n` (each non-constant wire costs `1` unit; constant wires cost `0` if `n = 0` or `≤ 2`
together via `x₀ ∧ ¬x₀` / `x₀ ∨ ¬x₀` when `n ≥ 1`). -/
theorem seqCompCircuit_le_ccPreorder {n w : Nat}
    (C : PNP.GR20ComparatorCircuitLowerBoundsCore.SeqCompCircuit n w)
    (hnoConst : ∀ k : Fin w, (C.inits k).isConst = false) :
    GenPreorder (ccGens n) (single (some C.eval)) (ofUnit (unitElem n) w) := by
  let wireMulti : (Fin w → BoolFn n) → Multi (CircuitElem n) := fun vec =>
    Finset.univ.sum fun k => single (some (vec k))
  have hvec_eval : ∀ (gs : List (PNP.GR20ComparatorCircuitLowerBoundsCore.CompGate w))
      (vec : Fin w → BoolFn n),
      GenPreorder (ccGens n)
        (Finset.univ.sum fun k : Fin w =>
          single (some (fun x => PNP.GR20ComparatorCircuitLowerBoundsCore.CompGate.evalList gs
            (fun i => vec i x) k)))
        (Finset.univ.sum fun k : Fin w => single (some (vec k))) := by
    intro gs
    induction gs with
    | nil => intro vec; exact GenPreorder.refl _ _
    | cons g gs ih =>
        intro vec
        let nextVec : Fin w → BoolFn n := fun k x =>
          g.apply (fun i => vec i x) k
        have hstep_eval : (Finset.univ.sum fun k : Fin w =>
            single (some (fun x => PNP.GR20ComparatorCircuitLowerBoundsCore.CompGate.evalList (g :: gs)
              (fun i => vec i x) k))) =
            (Finset.univ.sum fun k : Fin w =>
              single (some (fun x => PNP.GR20ComparatorCircuitLowerBoundsCore.CompGate.evalList gs
                (fun i => nextVec i x) k))) := rfl
        rw [hstep_eval]
        refine GenPreorder.trans (ih nextVec) ?_
        by_cases hij : g.andWire = g.orWire
        · have hsame : nextVec = vec := by
            funext k x
            dsimp [nextVec]
            exact congrFun (g.apply_diag hij (fun i => vec i x)) k
          rw [hsame]
          exact GenPreorder.refl _ _
        · have hsum_split : ∀ (v : Fin w → BoolFn n),
              (Finset.univ.sum fun k : Fin w => single (some (v k))) =
              addMulti (addMulti (single (some (v g.andWire))) (single (some (v g.orWire))))
                (((Finset.univ : Finset (Fin w)).erase g.andWire).erase g.orWire |>.sum fun k =>
                  single (some (v k))) := by
            intro v
            funext e
            simp only [addMulti_apply, Finset.sum_apply]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g.andWire)]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ g.orWire⟩)]
            omega
          have htop : nextVec g.andWire = fnAnd (vec g.andWire) (vec g.orWire) := by
            funext x
            simp [nextVec, PNP.GR20ComparatorCircuitLowerBoundsCore.CompGate.apply, fnAnd]
          have hbot : nextVec g.orWire = fnOr (vec g.andWire) (vec g.orWire) := by
            funext x
            simp [nextVec, PNP.GR20ComparatorCircuitLowerBoundsCore.CompGate.apply, fnOr, Ne.symm hij]
          have hrest : ∀ k ∈ ((Finset.univ : Finset (Fin w)).erase g.andWire).erase g.orWire,
              single (some (nextVec k)) = single (some (vec k)) := by
            intro k hk
            have hk1 : k ≠ g.orWire := (Finset.mem_erase.mp hk).1
            have hk2 : k ≠ g.andWire := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            have hkeq : nextVec k = vec k := by
              funext x
              simp [nextVec, PNP.GR20ComparatorCircuitLowerBoundsCore.CompGate.apply, hk1, hk2]
            rw [hkeq]
          rw [hsum_split nextVec, hsum_split vec, htop, hbot, addMulti_comm (single (some (fnAnd _ _)))]
          have hsum_eq : (((Finset.univ : Finset (Fin w)).erase g.andWire).erase g.orWire |>.sum fun k =>
              single (some (nextVec k))) =
              (((Finset.univ : Finset (Fin w)).erase g.andWire).erase g.orWire |>.sum fun k =>
                single (some (vec k))) := by
            funext e; simp only [Finset.sum_apply]
            refine Finset.sum_congr rfl fun k hk => congrFun (hrest k hk) e
          rw [hsum_eq]
          exact GenPreorder.add (GenPreorder.of_gen (ccGens_mem_comp (vec g.andWire) (vec g.orWire)))
            (GenPreorder.refl _ _)
  let initFn : Fin w → BoolFn n := fun k x => (C.inits k).eval x
  have hinit_le : GenPreorder (ccGens n) (Finset.univ.sum fun k : Fin w => single (some (initFn k)))
      (ofUnit (unitElem n) w) := by
    have hind : ∀ A : Finset (Fin w),
        GenPreorder (ccGens n) (fun e => ∑ k ∈ A, single (some (initFn k)) e)
          (ofUnit (unitElem n) A.card) := by
      intro A
      induction A using Finset.induction_on with
      | empty =>
          rw [Finset.card_empty, ofUnit_zero]
          exact GenPreorder.refl _ _
      | @insert k A hk ih =>
          have hs : (fun e => ∑ j ∈ insert k A, single (some (initFn j)) e) =
              addMulti (single (some (initFn k))) (fun e => ∑ j ∈ A, single (some (initFn j)) e) := by
            funext e; rw [Finset.sum_insert hk]; rfl
          have hlit : GenPreorder (ccGens n) (single (some (initFn k))) (ofUnit (unitElem n) 1) := by
            cases hck : C.inits k with
            | const b =>
                have hnc := hnoConst k
                simp [hck, PNP.GR20ComparatorCircuitLowerBoundsCore.WireLabel.isConst] at hnc
            | pos i =>
                have heq : initFn k = fnLit i true := by
                  funext x; simp [initFn, hck, PNP.GR20ComparatorCircuitLowerBoundsCore.WireLabel.eval, fnLit]
                rw [heq]; simpa [ofUnit] using GenPreorder.of_gen (ccGens_mem_lit i true)
            | neg i =>
                have heq : initFn k = fnLit i false := by
                  funext x; simp [initFn, hck, PNP.GR20ComparatorCircuitLowerBoundsCore.WireLabel.eval, fnLit]
                rw [heq]; simpa [ofUnit] using GenPreorder.of_gen (ccGens_mem_lit i false)
          rw [hs, Finset.card_insert_of_notMem hk, Nat.add_comm, ofUnit_add]
          exact GenPreorder.add hlit ih
    have hfin := hind Finset.univ
    have hfin' : (Finset.univ.sum fun k : Fin w => single (some (initFn k))) =
        fun e => ∑ k : Fin w, single (some (initFn k)) e := by
      funext e; simp [Finset.sum_apply]
    rw [hfin']
    simpa [Finset.card_univ, Fintype.card_fin] using hfin
  have hout : ptLe (single (some C.eval))
      (Finset.univ.sum fun k : Fin w =>
        single (some (fun x => PNP.GR20ComparatorCircuitLowerBoundsCore.CompGate.evalList C.gates
          (fun i => initFn i x) k))) := by
    intro e
    simp only [Finset.sum_apply]
    have hmem : C.outWire ∈ (Finset.univ : Finset (Fin w)) := Finset.mem_univ C.outWire
    have hle := Finset.single_le_sum (f := fun k : Fin w =>
        single (some (fun x => PNP.GR20ComparatorCircuitLowerBoundsCore.CompGate.evalList C.gates
          (fun i => initFn i x) k)) e)
      (fun _ _ => Nat.zero_le _) hmem
    have heval_out : (fun x => PNP.GR20ComparatorCircuitLowerBoundsCore.CompGate.evalList C.gates
        (fun i => initFn i x) C.outWire) = C.eval := rfl
    rw [heval_out] at hle
    exact hle
  exact GenPreorder.trans (GenPreorder.of_ptLe hout)
    (GenPreorder.trans (hvec_eval C.gates initFn) hinit_le)

/-- Monotone Boolean functions `f : BoolFn n` (`§2.3`, Monotone Comparator Circuits). -/
def IsMonotoneFn {n : Nat} (f : BoolFn n) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i, x i ≤ y i) → f x ≤ f y

/-- Subtype of monotone Boolean functions on `n` bits. -/
abbrev MonBoolFn (n : Nat) : Type := { f : BoolFn n // IsMonotoneFn f }

-- Decidability of `IsMonotoneFn` so `MonBoolFn n` has a `Fintype` instance.
instance instDecidablePredIsMonotoneFn (n : Nat) : DecidablePred (IsMonotoneFn (n := n)) :=
  fun _ => Fintype.decidableForallFintype

/-- Carrier `F_n^{mon} ∪ {1}` for monotone comparator circuits (`§2.3`). -/
abbrev MonCircuitElem (n : Nat) : Type := Option (MonBoolFn n)

/-- Constant false is monotone. -/
theorem mon_zero {n : Nat} : IsMonotoneFn (fnZero n) := fun _ _ _ => le_rfl
/-- Constant true is monotone. -/
theorem mon_one {n : Nat} : IsMonotoneFn (fnOne n) := fun _ _ _ => le_rfl
/-- Coordinate projection `x_i` is monotone. -/
theorem mon_var {n : Nat} (i : Fin n) : IsMonotoneFn (fnVar i) := fun _ _ h => h i
/-- Pointwise conjunction of two monotone functions is monotone. -/
theorem mon_and {n : Nat} (f g : MonBoolFn n) : IsMonotoneFn (fnAnd f.1 g.1) := by
  intro x y hxy
  dsimp [fnAnd]
  cases hf : f.1 x <;> cases hg : g.1 x <;> simp
  have hf' : f.1 y = true := Bool.eq_true_of_true_le (hf ▸ f.2 x y hxy)
  have hg' : g.1 y = true := Bool.eq_true_of_true_le (hg ▸ g.2 x y hxy)
  simp [hf', hg']
/-- Pointwise disjunction of two monotone functions is monotone. -/
theorem mon_or {n : Nat} (f g : MonBoolFn n) : IsMonotoneFn (fnOr f.1 g.1) := by
  intro x y hxy
  dsimp [fnOr]
  cases hf : f.1 x <;> cases hg : g.1 x <;> simp
  · have hg' : g.1 y = true := Bool.eq_true_of_true_le (hg ▸ g.2 x y hxy)
    simp [hg']
  · have hf' : f.1 y = true := Bool.eq_true_of_true_le (hf ▸ f.2 x y hxy)
    simp [hf']
  · have hf' : f.1 y = true := Bool.eq_true_of_true_le (hf ▸ f.2 x y hxy)
    simp [hf']

/-- Generating inequalities of the monotone comparator circuit preorder `≤_{monCC}` (`§2.3`). -/
noncomputable def monCCGens (n : Nat) : List (Multi (MonCircuitElem n) × Multi (MonCircuitElem n)) :=
  [(single (some ⟨fnZero n, mon_zero⟩), zeroMulti),
   (single (some ⟨fnOne n, mon_one⟩), zeroMulti)] ++
  ((Finset.univ : Finset (Fin n)).toList.map fun i =>
    (single (some ⟨fnVar i, mon_var i⟩), single (none : MonCircuitElem n))) ++
  ((Finset.univ : Finset (MonBoolFn n)).toList.flatMap fun f =>
    (Finset.univ : Finset (MonBoolFn n)).toList.map fun g =>
      (addMulti (single (some ⟨fnOr f.1 g.1, mon_or f g⟩))
        (single (some ⟨fnAnd f.1 g.1, mon_and f g⟩)),
       addMulti (single (some f)) (single (some g))))

/-- Membership of the monotone zero-constant axiom `{{0}} ≤ {{}}` in `monCCGens n`. -/
theorem monCCGens_mem_zero (n : Nat) :
    (single (some ⟨fnZero n, mon_zero⟩), (zeroMulti : Multi (MonCircuitElem n))) ∈ monCCGens n := by
  simp [monCCGens]

/-- Membership of the monotone one-constant axiom `{{1}} ≤ {{}}` in `monCCGens n`. -/
theorem monCCGens_mem_one (n : Nat) :
    (single (some ⟨fnOne n, mon_one⟩), (zeroMulti : Multi (MonCircuitElem n))) ∈ monCCGens n := by
  simp [monCCGens]

/-- Membership of the variable axiom `{{x_i}} ≤ {{1}}` in `monCCGens n`. -/
theorem monCCGens_mem_var {n : Nat} (i : Fin n) :
    (single (some ⟨fnVar i, mon_var i⟩), single (none : MonCircuitElem n)) ∈ monCCGens n := by
  simp only [monCCGens, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and]
  left; right; exact ⟨i, rfl⟩

/-- Membership of the monotone comparator gate axiom `{{f ∨ g, f ∧ g}} ≤ {{f, g}}` in
`monCCGens n`. -/
theorem monCCGens_mem_comp {n : Nat} (f g : MonBoolFn n) :
    (addMulti (single (some ⟨fnOr f.1 g.1, mon_or f g⟩))
      (single (some ⟨fnAnd f.1 g.1, mon_and f g⟩)),
     addMulti (single (some f)) (single (some g))) ∈ monCCGens n := by
  simp only [monCCGens, List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and]
  right; exact ⟨f, g, rfl⟩

private def monListOr {n : Nat} : List (MonBoolFn n) → MonBoolFn n
  | [] => ⟨fnZero n, mon_zero⟩
  | g :: gs => ⟨fnOr g.1 (monListOr gs).1, mon_or g (monListOr gs)⟩

/-- Good preorder system `monCCPreorder n` for monotone comparator circuits (`§2.3`). -/
noncomputable def monCCPreorder (n : Nat) : GoodGenSystem (MonCircuitElem n) where
  unit := none
  gens := monCCGens n
  bounded_basis := by
    rintro (_ | ⟨f, hf⟩)
    · exact ⟨1, by simp [ofUnit, GenPreorder.refl]⟩
    · have hzero : GenPreorder (monCCGens n) (single (some ⟨fnZero n, mon_zero⟩))
          (ofUnit (none : MonCircuitElem n) 0) :=
        GenPreorder.of_gen (by simp [monCCGens])
      have hone : GenPreorder (monCCGens n) (single (some ⟨fnOne n, mon_one⟩))
          (ofUnit (none : MonCircuitElem n) 0) :=
        GenPreorder.of_gen (by simp [monCCGens])
      have hand : ∀ a b : MonBoolFn n,
          GenPreorder (monCCGens n) (single (some ⟨fnAnd a.1 b.1, mon_and a b⟩))
            (addMulti (single (some a)) (single (some b))) := fun a b =>
        GenPreorder.trans (GenPreorder.of_ptLe (by
          intro e; simp [addMulti_apply])) (GenPreorder.of_gen (monCCGens_mem_comp a b))
      have hor : ∀ a b : MonBoolFn n,
          GenPreorder (monCCGens n) (single (some ⟨fnOr a.1 b.1, mon_or a b⟩))
            (addMulti (single (some a)) (single (some b))) := fun a b =>
        GenPreorder.trans (GenPreorder.nonneg _ _ _) (GenPreorder.of_gen (monCCGens_mem_comp a b))
      let monMinterm : (Fin n → Bool) → MonBoolFn n := fun a =>
        ⟨fun x => decide (∀ i : Fin n, a i = true → x i = true), fun x y hxy => by
          by_cases hx : ∀ i : Fin n, a i = true → x i = true
          · have hy : ∀ i : Fin n, a i = true → y i = true := fun i hai =>
              Bool.eq_true_of_true_le ((hx i hai) ▸ hxy i)
            simp [decide_eq_true hx, decide_eq_true hy]
          · simp [decide_eq_false hx]⟩
      have hm_bound : ∀ a : Fin n → Bool,
          ∃ m : Nat, GenPreorder (monCCGens n) (single (some (monMinterm a))) (ofUnit none m) := by
        intro a
        let pref : (k : Nat) → k ≤ n → MonBoolFn n := fun k hk =>
          ⟨fun x => decide (∀ j : Fin n, j.1 < k → a j = true → x j = true), fun x y hxy => by
            by_cases hx : ∀ j : Fin n, j.1 < k → a j = true → x j = true
            · have hy : ∀ j : Fin n, j.1 < k → a j = true → y j = true := fun j hj haj =>
                Bool.eq_true_of_true_le ((hx j hj haj) ▸ hxy j)
              simp [decide_eq_true hx, decide_eq_true hy]
            · simp [decide_eq_false hx]⟩
        have hpref : ∀ (k : Nat) (hk : k ≤ n),
            ∃ m : Nat, GenPreorder (monCCGens n) (single (some (pref k hk))) (ofUnit none m) := by
          intro k
          induction k with
          | zero =>
              intro hk
              have h1 : pref 0 hk = ⟨fnOne n, mon_one⟩ := by
                ext x; simp [pref, fnOne]
              rw [h1]; exact ⟨0, hone⟩
          | succ k ih =>
              intro hk
              obtain ⟨m, hm⟩ := ih (Nat.le_of_succ_le hk)
              let ik : Fin n := ⟨k, hk⟩
              by_cases hai : a ik = true
              · have h_eq : pref (k + 1) hk =
                    ⟨fnAnd (pref k (Nat.le_of_succ_le hk)).1 (fnVar ik),
                      mon_and _ ⟨fnVar ik, mon_var ik⟩⟩ := by
                  ext x
                  rw [Bool.eq_iff_iff]
                  simp only [pref, fnAnd, fnVar, ik, Bool.and_eq_true, decide_eq_true_eq]
                  constructor
                  · intro h
                    refine ⟨fun j hj haj => h j (Nat.lt_succ_of_lt hj) haj, ?_⟩
                    exact h ⟨k, hk⟩ (Nat.lt_succ_self k) hai
                  · rintro ⟨hprev, hxk⟩ j hj haj
                    by_cases hjk : j.1 = k
                    · have : j = ⟨k, hk⟩ := Fin.ext hjk
                      subst this; exact hxk
                    · exact hprev j (by omega) haj
                rw [h_eq]
                refine ⟨m + 1, ?_⟩
                rw [ofUnit_add]
                exact GenPreorder.trans (hand _ ⟨fnVar ik, mon_var ik⟩)
                  (GenPreorder.add hm (by
                    rw [ofUnit, one_smulMulti]
                    exact GenPreorder.of_gen (monCCGens_mem_var ik)))
              · have h_eq : pref (k + 1) hk = pref k (Nat.le_of_succ_le hk) := by
                  ext x
                  rw [Bool.eq_iff_iff]
                  simp only [pref, decide_eq_true_eq]
                  refine ⟨fun h j hj => h j (Nat.lt_succ_of_lt hj), fun h j hj haj => ?_⟩
                  by_cases hjk : j.1 = k
                  · have : j = ik := Fin.ext hjk
                    subst this; exact absurd haj hai
                  · exact h j (by omega) haj
                rw [h_eq]; exact ⟨m, hm⟩
        obtain ⟨m, hm⟩ := hpref n le_rfl
        have heq : monMinterm a = pref n le_rfl := by
          ext x
          rw [Bool.eq_iff_iff]
          simp only [monMinterm, pref, decide_eq_true_eq]
          exact ⟨fun h j _ => h j, fun h j => h j j.isLt⟩
        rw [heq]; exact ⟨m, hm⟩
      have hmlist : ∀ l : List (MonBoolFn n),
          (∀ g ∈ l, ∃ m, GenPreorder (monCCGens n) (single (some g)) (ofUnit none m)) →
          ∃ m, GenPreorder (monCCGens n) (single (some (monListOr l))) (ofUnit none m) := by
        intro l hl
        induction l with
        | nil => exact ⟨0, hzero⟩
        | cons g gs ih =>
            obtain ⟨mg, hmg⟩ := hl g List.mem_cons_self
            obtain ⟨mgs, hmgs⟩ := ih fun g' hg' => hl g' (List.mem_cons_of_mem g hg')
            refine ⟨mg + mgs, ?_⟩
            rw [ofUnit_add]
            exact GenPreorder.trans (hor g (monListOr gs)) (GenPreorder.add hmg hmgs)
      let minList : List (MonBoolFn n) :=
        ((Finset.univ : Finset (Fin n → Bool)).filter (fun a => f a = true)).toList.map monMinterm
      have hor_mem : ∀ (l : List (MonBoolFn n)) (x : Fin n → Bool),
          (monListOr l).1 x = true ↔ ∃ g ∈ l, g.1 x = true := by
        intro l x
        induction l with
        | nil => simp [monListOr, fnZero]
        | cons g gs ih =>
            simp only [monListOr, fnOr, Bool.or_eq_true, ih]
            constructor
            · rintro (hg | ⟨g', hg', hx⟩)
              · exact ⟨g, List.mem_cons_self, hg⟩
              · exact ⟨g', List.mem_cons_of_mem g hg', hx⟩
            · rintro ⟨g', hg', hx⟩
              rcases List.mem_cons.mp hg' with rfl | hgs
              · exact Or.inl hx
              · exact Or.inr ⟨g', hgs, hx⟩
      have hf_eq : (⟨f, hf⟩ : MonBoolFn n) = monListOr minList := by
        ext x
        rw [Bool.eq_iff_iff, hor_mem]
        simp only [minList, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · intro hx
          refine ⟨monMinterm x, ⟨x, hx, rfl⟩, ?_⟩
          simp [monMinterm]
        · rintro ⟨_, ⟨a, ha, rfl⟩, hax⟩
          have hle : ∀ i : Fin n, a i ≤ x i := fun i => by
            by_cases hai : a i = true
            · have hax' : ∀ j, a j = true → x j = true := by simpa [monMinterm] using hax
              simp [hai, hax' i hai]
            · have : a i = false := Bool.eq_false_iff.mpr hai
              simp [this]
          exact Bool.eq_true_of_true_le (ha ▸ hf a x hle)
      rw [hf_eq]
      refine hmlist minList fun g hg => ?_
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
      exact hm_bound a

/-- Monotone submodular complexity measure on `MonBoolFn n` (`§2.3`, Razborov 1992). -/
structure MonSubmodularMeasure (n : Nat) where
  -- Real value assigned to each monotone Boolean function.
  val : MonBoolFn n → ℝ
  -- Non-negativity.
  nonneg : ∀ f, 0 ≤ val f
  -- Vanishing on constant `0` and constant `1`.
  zero_eq : val ⟨fnZero n, mon_zero⟩ = 0
  one_eq : val ⟨fnOne n, mon_one⟩ = 0
  -- Variable ceiling `μ(x_i) ≤ 1`.
  var_le_one : ∀ i : Fin n, val ⟨fnVar i, mon_var i⟩ ≤ 1
  -- Lattice submodularity `μ(f ∨ g) + μ(f ∧ g) ≤ μ(f) + μ(g)`.
  submod : ∀ f g : MonBoolFn n,
    val ⟨fnOr f.1 g.1, mon_or f g⟩ + val ⟨fnAnd f.1 g.1, mon_and f g⟩ ≤ val f + val g

/-- Embed any `MonSubmodularMeasure n` into `RAdditiveMonotone (monCCPreorder n)`. -/
def MonSubmodularMeasure.toRAdditiveMonotone {n : Nat} (μ : MonSubmodularMeasure n) :
    RAdditiveMonotone (monCCPreorder n) where
  val
    | none => 1
    | some f => μ.val f
  nonneg
    | none => zero_le_one
    | some f => μ.nonneg f
  mono_gens := by
    rintro ⟨v, w⟩ hp
    simp only [monCCPreorder, monCCGens, List.mem_append, List.mem_map, List.mem_flatMap,
      Finset.mem_toList, Finset.mem_univ, true_and] at hp
    rcases hp with ((h0 | ⟨i, hvar⟩) | ⟨f, g, hcomp⟩)
    · rcases List.mem_cons.mp h0 with h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        rw [evalR_zero, evalR_single]
        exact le_of_eq μ.zero_eq
      · have h' := List.mem_singleton.mp h
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
        rw [evalR_zero, evalR_single]
        exact le_of_eq μ.one_eq
    · rcases Prod.mk.inj hvar with ⟨rfl, rfl⟩
      simpa using μ.var_le_one i
    · rcases Prod.mk.inj hcomp with ⟨rfl, rfl⟩
      simpa [evalR_add] using μ.submod f g
  norm_unit := le_rfl

/-! ## Section 4: Examples 3.11–3.12 & Repaired Appendix A (`[RZ21-E5]`, `290` `M_{BP}` Axioms) -/

/-- Generators of Example 3.11 on `Fin 3` (`unit = 0`):
`(0, 1, 1) ≤ (1, 0, 1)`, `(0, 1, 0) ≤ (2, 0, 0)`, `(0, 0, 1) ≤ (2, 0, 0)`. -/
def ex311Gens : List (Multi (Fin 3) × Multi (Fin 3)) :=
  [(addMulti (single 1) (single 2), addMulti (single 0) (single 2)),
   (single 1, ofUnit 0 2),
   (single 2, ofUnit 0 2)]

/-- Good preorder system `ex311System` for Example 3.11. -/
def ex311System : GoodGenSystem (Fin 3) where
  unit := 0
  gens := ex311Gens
  bounded_basis i := by
    fin_cases i
    · exact ⟨1, by simp [ofUnit, GenPreorder.refl]⟩
    · exact ⟨2, GenPreorder.of_gen (by simp [ex311Gens])⟩
    · exact ⟨2, GenPreorder.of_gen (by simp [ex311Gens])⟩

-- Exact catalytic-threshold potential `Ψ(a, b, c) = a + b + 2c + (if c = 0 then min b 2 else 0)`.
private def ex311Potential (s : Multi (Fin 3)) : Nat :=
  s 0 + s 1 + 2 * s 2 + (if s 2 = 0 then min (s 1) 2 else 0)

private theorem ex311Potential_mono {a b : Multi (Fin 3)} (h : GenPreorder ex311Gens a b) :
    ∀ c : Multi (Fin 3), ex311Potential (addMulti a c) ≤ ex311Potential (addMulti b c) := by
  induction h with
  | @of_ptLe x y hpt =>
      intro c
      simp only [ex311Potential, addMulti_apply]
      have h0 : x 0 + c 0 ≤ y 0 + c 0 := Nat.add_le_add_right (hpt 0) _
      have h1 : x 1 + c 1 ≤ y 1 + c 1 := Nat.add_le_add_right (hpt 1) _
      have h2 : x 2 + c 2 ≤ y 2 + c 2 := Nat.add_le_add_right (hpt 2) _
      by_cases hxc : x 2 + c 2 = 0
      · have hxc0 : x 2 = 0 := by omega
        have hc0 : c 2 = 0 := by omega
        by_cases hyc : y 2 + c 2 = 0
        · simp only [hxc, hyc, ↓reduceIte]; omega
        · simp only [hxc, hyc, ↓reduceIte]; omega
      · by_cases hyc : y 2 + c 2 = 0
        · exfalso; omega
        · simp only [hxc, hyc, ↓reduceIte]; omega
  | @of_gen v w hmem =>
      intro c
      simp only [ex311Gens, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2 | h3
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        simp only [ex311Potential, addMulti_apply, single, Fin.isValue]
        split_ifs <;> omega
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        simp only [ex311Potential, addMulti_apply, single, ofUnit_apply, Fin.isValue]
        split_ifs <;> omega
      · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
        simp only [ex311Potential, addMulti_apply, single, ofUnit_apply, Fin.isValue]
        split_ifs <;> omega
  | @add p q r s _ _ ihp ihr =>
      intro c
      have h1 := ihp (addMulti r c)
      have h2 := ihr (addMulti q c)
      have hl : addMulti (addMulti p r) c = addMulti p (addMulti r c) := addMulti_assoc p r c
      have hm : addMulti q (addMulti r c) = addMulti r (addMulti q c) := by
        funext i; simp [addMulti_apply]; omega
      have hr : addMulti (addMulti q s) c = addMulti s (addMulti q c) := by
        funext i; simp [addMulti_apply]; omega
      rw [hl, hr]
      rw [← hm] at h2
      exact le_trans h1 h2
  | trans _ _ ih1 ih2 =>
      intro c
      exact le_trans (ih1 c) (ih2 c)

/-- **Example 3.11 (`R(e₁) = 2`, `R_cat(e₁) = 1`, `R̃(e₁) = 1`, & `m + 2` Catalytic Threshold):**
In `ex311System`, `R((0,1,0)) = 2`, `R_cat((0,1,0)) = 1`, `R̃((0,1,0)) = 1`, and for every `m ≥ 2`,
`R(m • (0,1,0)) = m + 2`. -/
theorem ex311_separations_and_m_plus_2_threshold :
    rank ex311System (single 1) = 2 ∧
    catRank ex311System (single 1) = 1 ∧
    amortRank ex311System (single 1) = 1 ∧
    (∀ m : Nat, 2 ≤ m → rank ex311System (smulMulti m (single 1)) = m + 2) := by
  have hr1 : rank ex311System (single 1) = 2 := by
    apply le_antisymm
    · rw [rank_le_iff]; exact GenPreorder.of_gen (by simp [ex311System, ex311Gens])
    · by_contra hlt
      have hle : rank ex311System (single 1) ≤ 1 := by omega
      have hp := ex311Potential_mono ((rank_le_iff _ _ _).mp hle) zeroMulti
      have h1 : ex311Potential (addMulti (single 1) zeroMulti) = 2 := by decide
      have h2 : ex311Potential (addMulti (ofUnit (0 : Fin 3) 1) zeroMulti) = 1 := by decide
      change ex311Potential (addMulti (single 1) zeroMulti) ≤
        ex311Potential (addMulti (ofUnit (0 : Fin 3) 1) zeroMulti) at hp
      omega
  have hcat_step : GenPreorder ex311Gens (addMulti (single 1) (single 2))
      (addMulti (ofUnit 0 1) (single 2)) := by
    rw [show ofUnit (0 : Fin 3) 1 = single 0 by funext i; fin_cases i <;> rfl]
    exact GenPreorder.of_gen (by simp [ex311Gens])
  have hc1 : catRank ex311System (single 1) = 1 := by
    apply le_antisymm
    · rw [catRank_le_iff]; exact ⟨single 2, hcat_step⟩
    · by_contra hlt
      have hle : catRank ex311System (single 1) = 0 := by omega
      obtain ⟨t, ht⟩ := (catRank_le_iff _ _ _).mp hle.le
      let μ : QAdditiveMonotone ex311System :=
        { val := fun i => if i = 2 then 0 else 1
          nonneg := fun i => by split_ifs <;> norm_num
          mono_gens := fun p hp => by
            simp only [ex311System, ex311Gens, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;>
              simp [evalQ, Fin.sum_univ_three, single, ofUnit_apply]
          norm_unit := by decide }
      have hev := μ.eval_le_of_gen ht
      change evalQ μ.val (addMulti (single 1) t) ≤
        evalQ μ.val (addMulti (ofUnit (0 : Fin 3) 0) t) at hev
      rw [evalQ_add, evalQ_add, evalQ_single, ofUnit_zero, evalQ_zero, zero_add] at hev
      have hμ1 : μ.val 1 = 1 := by decide
      linarith
  have hm2 : ∀ m : Nat, 2 ≤ m → rank ex311System (smulMulti m (single 1)) = m + 2 := by
    intro m hm
    apply le_antisymm
    · rw [rank_le_iff]
      have hboost := catalytic_boosting ex311Gens hcat_step m
      have h2 : GenPreorder ex311Gens (addMulti (ofUnit 0 m) (single 2)) (ofUnit 0 (m + 2)) := by
        rw [ofUnit_add]
        exact GenPreorder.add (GenPreorder.refl _ _) (GenPreorder.of_gen (by simp [ex311Gens]))
      have hm_eq : smulMulti m (ofUnit (0 : Fin 3) 1) = ofUnit (0 : Fin 3) m := by
        rw [smulMulti_ofUnit, Nat.mul_one]
      rw [hm_eq] at hboost
      exact GenPreorder.trans (GenPreorder.nonneg _ _ (single 2)) (GenPreorder.trans hboost h2)
    · by_contra hlt
      have hle : rank ex311System (smulMulti m (single 1)) ≤ m + 1 := by omega
      have hp := ex311Potential_mono ((rank_le_iff _ _ _).mp hle) zeroMulti
      have hl : ex311Potential (addMulti (smulMulti m (single 1)) zeroMulti) = m + 2 := by
        rw [addMulti_zero]
        have h0 : smulMulti m (single (1 : Fin 3)) 0 = 0 := by simp [single]
        have h1 : smulMulti m (single (1 : Fin 3)) 1 = m := by simp [single]
        have h2 : smulMulti m (single (1 : Fin 3)) 2 = 0 := by simp [single]
        unfold ex311Potential
        simp only [h0, h1, h2]
        simp [Nat.min_eq_right hm]
      have hr : ex311Potential (addMulti (ofUnit (0 : Fin 3) (m + 1)) zeroMulti) = m + 1 := by
        rw [addMulti_zero]
        have h0 : ofUnit (0 : Fin 3) (m + 1) 0 = m + 1 := by simp [ofUnit_apply]
        have h1 : ofUnit (0 : Fin 3) (m + 1) 1 = 0 := by simp [ofUnit_apply]
        have h2 : ofUnit (0 : Fin 3) (m + 1) 2 = 0 := by simp [ofUnit_apply]
        unfold ex311Potential
        simp only [h0, h1, h2]
        simp
      change ex311Potential (addMulti (smulMulti m (single 1)) zeroMulti) ≤
        ex311Potential (addMulti (ofUnit (0 : Fin 3) (m + 1)) zeroMulti) at hp
      omega
  have ham : amortRank ex311System (single 1) = 1 := by
    apply le_antisymm
    · have hc := amortRank_le_catRank ex311System (single 1)
      rw [hc1] at hc
      simpa using hc
    · let μ : QAdditiveMonotone ex311System :=
        { val := fun i => if i = 2 then 0 else 1
          nonneg := fun i => by split_ifs <;> norm_num
          mono_gens := fun p hp => by
            simp only [ex311System, ex311Gens, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;>
              simp [evalQ, Fin.sum_univ_three, single, ofUnit_apply]
          norm_unit := by decide }
      have hq := qAdditiveMonotone_le_amortRank ex311System μ (single 1)
      simpa [μ] using hq
  exact ⟨hr1, hc1, ham, hm2⟩

/-- Generator of Example 3.12 on `Fin 2` (`unit = 0`): `(0, 3) ≤ (2, 0)`. -/
def ex312Gens : List (Multi (Fin 2) × Multi (Fin 2)) :=
  [(smulMulti 3 (single 1), ofUnit 0 2)]

/-- Good preorder system `ex312System` for Example 3.12. -/
def ex312System : GoodGenSystem (Fin 2) where
  unit := 0
  gens := ex312Gens
  bounded_basis i := by
    fin_cases i
    · exact ⟨1, by simp [ofUnit, GenPreorder.refl]⟩
    · exact ⟨2, GenPreorder.trans (b := smulMulti 3 (single 1))
        (GenPreorder.of_ptLe fun j => by fin_cases j <;> decide)
        (GenPreorder.of_gen (List.mem_singleton.mpr rfl))⟩

/-- **Example 3.12 (`R = R_cat = 2`, `R̃ = 2/3`):**
In `ex312System`, `R((0,1)) = 2`, `R_cat((0,1)) = 2`, and `R̃((0,1)) = 2/3`. -/
theorem ex312_separations :
    rank ex312System (single 1) = 2 ∧
    catRank ex312System (single 1) = 2 ∧
    amortRank ex312System (single 1) = (2 : ℝ) / 3 := by
  have hcat2 : catRank ex312System (single 1) = 2 := by
    apply le_antisymm
    · exact le_trans (catRank_le_rank _ _)
        ((rank_le_iff _ _ _).mpr (GenPreorder.trans (b := smulMulti 3 (single 1))
          (GenPreorder.of_ptLe fun j => by fin_cases j <;> decide)
          (GenPreorder.of_gen (List.mem_singleton.mpr rfl))))
    · by_contra hlt
      have hle : catRank ex312System (single 1) ≤ 1 := by omega
      obtain ⟨t, ht⟩ := (catRank_le_iff _ _ _).mp hle
      obtain ⟨y, hy⟩ := (catalytic_iff_pointwise_cone ex312Gens (ofUnit 0 1) (single 1)).mp ⟨t, ht⟩
      have h0 := hy 0
      have h1 := hy 1
      let idx0 : Fin ex312Gens.length := ⟨0, by decide⟩
      have hs0 : ∀ i ∈ (Finset.univ : Finset (Fin ex312Gens.length)), i ≠ idx0 → False := fun i _ hne =>
        hne (Fin.ext (by have := i.isLt; simp [ex312Gens] at this; omega))
      dsimp [genWeightedSum, addMulti_apply] at h0 h1
      rw [Finset.sum_eq_single idx0 (fun i hi hne => absurd (hs0 i hi hne) id)
          (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single idx0 (fun i hi hne => absurd (hs0 i hi hne) id)
          (fun h => absurd (Finset.mem_univ _) h)] at h0 h1
      have ha0 : single (1 : Fin 2) 0 = 0 := by decide
      have ha1 : single (1 : Fin 2) 1 = 1 := by decide
      have hb0 : ofUnit (0 : Fin 2) 1 0 = 1 := by decide
      have hb1 : ofUnit (0 : Fin 2) 1 1 = 0 := by decide
      have hl0 : (ex312Gens[idx0.1]'idx0.isLt).1 0 = 0 := by decide
      have hl1 : (ex312Gens[idx0.1]'idx0.isLt).1 1 = 3 := by decide
      have hr0 : (ex312Gens[idx0.1]'idx0.isLt).2 0 = 2 := by decide
      have hr1 : (ex312Gens[idx0.1]'idx0.isLt).2 1 = 0 := by decide
      rw [ha0, hb0, hl0, hr0] at h0
      rw [ha1, hb1, hl1, hr1] at h1
      omega
  have hr2 : rank ex312System (single 1) = 2 := by
    apply le_antisymm
    · rw [rank_le_iff]
      exact GenPreorder.trans (b := smulMulti 3 (single 1))
        (GenPreorder.of_ptLe fun j => by fin_cases j <;> decide)
        (GenPreorder.of_gen (List.mem_singleton.mpr rfl))
    · have hle := catRank_le_rank ex312System (single 1)
      omega
  have ham : amortRank ex312System (single 1) = (2 : ℝ) / 3 := by
    apply le_antisymm
    · have h3m : ∀ k : Nat, k ≠ 0 →
          (rank ex312System (smulMulti (3 * k) (single 1)) : ℝ) / (3 * k : Nat) ≤ (2 : ℝ) / 3 := by
        intro k hk
        have hrk : rank ex312System (smulMulti (3 * k) (single 1)) ≤ 2 * k := by
          rw [rank_le_iff]
          have hg := GenPreorder.smul ex312Gens
            (GenPreorder.of_gen (List.mem_singleton.mpr rfl)) k
          rw [smulMulti_assoc, smulMulti_ofUnit] at hg
          rwa [Nat.mul_comm k 3, Nat.mul_comm k 2] at hg
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
        have hrk_r : (rank ex312System (smulMulti (3 * k) (single 1)) : ℝ) ≤ 2 * (k : ℝ) := by
          exact_mod_cast hrk
        rw [Nat.cast_mul, Nat.cast_ofNat, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hsub := tendsto_amortRank ex312System (single 1)
      have ht3 : Tendsto (fun k : Nat => 3 * k) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by omega⟩
      have hcomp := hsub.comp ht3
      exact le_of_tendsto hcomp (eventually_atTop.mpr ⟨1, fun k hk => h3m k (by omega)⟩)
    · let μ : QAdditiveMonotone ex312System :=
        { val := fun i => if i = 0 then 1 else (2 : ℚ) / 3
          nonneg := fun i => by fin_cases i <;> norm_num
          mono_gens := fun p hp => by
            rcases List.mem_singleton.mp hp with rfl
            simp [evalQ, Fin.sum_univ_two, ofUnit_apply, smulMulti_apply, single]
            norm_num
          norm_unit := by dsimp [ex312System]; norm_num }
      have hq := qAdditiveMonotone_le_amortRank ex312System μ (single 1)
      simpa [μ] using hq
  exact ⟨hr2, hcat2, ham⟩

/-! ### Appendix A (`[RZ21-E5]`): Explicit `16`-Entry Measure & All `290` `M_{BP}` Axioms -/

/-- Truth-table index `Fin 16` for a `2`-variable Boolean function `(x₀, x₁) ↦ Bool`. -/
def maskOfFn2 (f : BoolFn 2) : Fin 16 :=
  ⟨(if f (fun i => decide (i.val = 1) && false) then 1 else 0) +
   (if f (fun i => decide (i.val = 1)) then 2 else 0) +
   (if f (fun i => decide (i.val = 0)) then 4 else 0) +
   (if f (fun _ => true) then 8 else 0), by
    split_ifs <;> omega⟩

/-- Exact `16`-entry measure `μ` of Appendix A (`[RZ21-E5]`):
`∅ ↦ 2, {00} ↦ 2, {01} ↦ 1, {10} ↦ 1, {11} ↦ 2, {00,01} ↦ 1, {00,10} ↦ 1, {00,11} ↦ 2`
and complement `2 - μ(f)` on the remaining `8` truth tables. -/
def appAMaskVal (m : Fin 16) : Nat :=
  match m.1 with
  | 0 => 2   -- ∅
  | 1 => 2   -- {00}
  | 2 => 1   -- {01}
  | 3 => 1   -- {00, 01}
  | 4 => 1   -- {10}
  | 5 => 1   -- {00, 10}
  | 6 => 0   -- {01, 10}
  | 7 => 0   -- {00, 01, 10}
  | 8 => 2   -- {11}
  | 9 => 2   -- {00, 11}
  | 10 => 1  -- {01, 11}
  | 11 => 1  -- {00, 01, 11}
  | 12 => 1  -- {10, 11}
  | 13 => 1  -- {00, 10, 11}
  | 14 => 0  -- {01, 10, 11}
  | 15 => 0  -- {00, 01, 10, 11}
  | _ => 0

/-- Concrete `BoolFn 2 → Nat` representation of Appendix A's measure `μ`. -/
def appAMuNat (f : BoolFn 2) : Nat :=
  let b00 := f (fun _ => false)
  let b01 := f (fun i => i.val == 1)
  let b10 := f (fun i => i.val == 0)
  let b11 := f (fun _ => true)
  appAMaskVal ⟨(if b00 then 1 else 0) + (if b01 then 2 else 0) +
    (if b10 then 4 else 0) + (if b11 then 8 else 0), by split_ifs <;> omega⟩

/-- Permuted `16`-entry measure `μ'(f) := μ(f^{⊕_1})` attaining `μ'(x₀ ∧ ¬x₁) = 2` (`[RZ21-E5]`). -/
def appAMuPrimeNat (f : BoolFn 2) : Nat :=
  appAMuNat (fun x => f (fun i => if i.val == 1 then !x i else x i))

/-- Explicit `2`-variable measure `μ''(f) := 2 * [f(0,0) ∧ ¬f(1,0)]` attaining `μ''(¬x₀) = 2`. -/
def appAMuDoublePrimeNat (f : BoolFn 2) : Nat :=
  if f (fun _ => false) && !f (fun i => i.val == 0) then 2 else 0

/-- Evaluates a `2`-variable Boolean function encoded as a bitmask `m : Fin 16`. -/
def fn2OfMask (m : Fin 16) : BoolFn 2 := fun x =>
  let idx := (if x ⟨0, by omega⟩ then 2 else 0) + (if x ⟨1, by omega⟩ then 1 else 0)
  Nat.testBit m.1 idx

/-- Decidable check verifying all `290 = 256 + 32 + 2` `M_{BP}` axioms on `v : BoolFn 2 → Nat`. -/
def checkAll290BPMAxioms (v : BoolFn 2 → Nat) : Bool :=
  (List.finRange 16).all (fun m1 =>
    (List.finRange 16).all (fun m2 =>
      decide (v (fnOr (fn2OfMask m1) (fn2OfMask m2)) ≤ v (fn2OfMask m1) + v (fn2OfMask m2)))) &&
  (List.finRange 16).all (fun m =>
    (List.finRange 2).all (fun i =>
      decide (v (fnAnd (fn2OfMask m) (fnLit i true)) +
        v (fnAnd (fn2OfMask m) (fnLit i false)) ≤ v (fn2OfMask m) + 2))) &&
  (List.finRange 2).all (fun i =>
    decide (v (fnLit i true) + v (fnLit i false) ≤ 2))

private theorem testBit_mask4 (b0 b1 b2 b3 : Bool) :
    Nat.testBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) +
      (if b2 then 4 else 0) + (if b3 then 8 else 0)) 0 = b0 ∧
    Nat.testBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) +
      (if b2 then 4 else 0) + (if b3 then 8 else 0)) 1 = b1 ∧
    Nat.testBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) +
      (if b2 then 4 else 0) + (if b3 then 8 else 0)) 2 = b2 ∧
    Nat.testBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) +
      (if b2 then 4 else 0) + (if b3 then 8 else 0)) 3 = b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem fn2OfMask_mask_eq (f : BoolFn 2) :
    fn2OfMask ⟨(if f (fun _ => false) then 1 else 0) +
      (if f (fun i => i.val == 1) then 2 else 0) +
      (if f (fun i => i.val == 0) then 4 else 0) +
      (if f (fun _ => true) then 8 else 0), by split_ifs <;> omega⟩ = f := by
  funext x
  have hbits := testBit_mask4 (f (fun _ => false)) (f (fun i => i.val == 1))
    (f (fun i => i.val == 0)) (f (fun _ => true))
  dsimp [fn2OfMask]
  rcases Bool.dichotomy (x 0) with hx0 | hx0 <;> rcases Bool.dichotomy (x 1) with hx1 | hx1
  · have hx : x = fun _ => false := by funext i; fin_cases i <;> assumption
    rw [hx]; simpa using hbits.1
  · have hx : x = fun i => i.val == 1 := by funext i; fin_cases i <;> assumption
    rw [hx]; simpa using hbits.2.1
  · have hx : x = fun i => i.val == 0 := by funext i; fin_cases i <;> assumption
    rw [hx]; simpa using hbits.2.2.1
  · have hx : x = fun _ => true := by funext i; fin_cases i <;> assumption
    rw [hx]; simpa using hbits.2.2.2

private theorem exists_mask_eq (f : BoolFn 2) : ∃ m : Fin 16, fn2OfMask m = f :=
  ⟨_, fn2OfMask_mask_eq f⟩

private def qbpMeasure_of_checkAll290 (v : BoolFn 2 → Nat)
    (hchk : checkAll290BPMAxioms v = true) : QBPMeasure 2 where
  val f := (v f : ℚ)
  nonneg _ := Nat.cast_nonneg _
  or_le f g := by
    obtain ⟨m1, rfl⟩ := exists_mask_eq f
    obtain ⟨m2, rfl⟩ := exists_mask_eq g
    simp only [checkAll290BPMAxioms, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      decide_eq_true_eq] at hchk
    exact_mod_cast hchk.1.1 m1 (trivial) m2 (trivial)
  branch_le f i := by
    obtain ⟨m, rfl⟩ := exists_mask_eq f
    simp only [checkAll290BPMAxioms, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      decide_eq_true_eq] at hchk
    exact_mod_cast hchk.1.2 m (trivial) i (trivial)
  var_pair_le i := by
    simp only [checkAll290BPMAxioms, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      decide_eq_true_eq] at hchk
    exact_mod_cast hchk.2 i (trivial)

/-- Kernel-verified `decide` check of all `290` `M_{BP}` axioms on `μ`, `μ'`, and `μ''`. -/
theorem appA_all_290_axioms_verified :
    checkAll290BPMAxioms appAMuNat = true ∧
    checkAll290BPMAxioms appAMuPrimeNat = true ∧
    checkAll290BPMAxioms appAMuDoublePrimeNat = true := by
  decide

/-- Concrete `4`-edge `InductiveBP 2` computing `{{x₀ ∧ x₁, x₀ ∧ ¬x₁, ¬x₀}}` (`§2.2`, `App. A`). -/
def bpFourEdgeWitness : InductiveBP 2 :=
  .querySink (.addVar .empty 0) 0 1

/-- Exact sinks and `4`-edge cost of `bpFourEdgeWitness`. -/
theorem bpFourEdgeWitness_spec :
    bpFourEdgeWitness.edges = 4 ∧
    bpFourEdgeWitness.sinks =
      [fnAnd (fnLit 0 true) (fnLit 1 true),
       fnAnd (fnLit 0 true) (fnLit 1 false),
       fnLit 0 false] := by
  refine ⟨rfl, ?_⟩
  simp [bpFourEdgeWitness, InductiveBP.sinks]

/-- **Repaired Appendix A (`[RZ21-E5]`):**
1. All `290` `M_{BP}` axioms hold on `appAMuNat`, `appAMuPrimeNat`, and `appAMuDoublePrimeNat`,
   with `μ(x₀ ∧ x₁) = 2`, `μ'(x₀ ∧ ¬x₁) = 2` (fixing missing `= 2`), and `μ''(¬x₀) = 2`;
2. Consequently `BP̃(x₀ ∧ x₁) ≥ 2`, `BP̃(x₀ ∧ ¬x₁) ≥ 2`, `BP̃(¬x₀) ≥ 2`, while
   `BP̃({{x₀ ∧ x₁, x₀ ∧ ¬x₁, ¬x₀}}) ≤ 4 < 6`, proving `BP̃` is NOT additive and hence `BP̃ ∉ M_{BP}`. -/
theorem appA_nonadditivity_repaired :
    let f1 : BoolFn 2 := fnAnd (fnLit 0 true) (fnLit 1 true)
    let f2 : BoolFn 2 := fnAnd (fnLit 0 true) (fnLit 1 false)
    let f3 : BoolFn 2 := fnLit 0 false
    appAMuNat f1 = 2 ∧
    appAMuPrimeNat f2 = 2 ∧
    appAMuDoublePrimeNat f3 = 2 ∧
    (2 : ℝ) ≤ amortRank (bpPreorder 2) (single (some f1)) ∧
    (2 : ℝ) ≤ amortRank (bpPreorder 2) (single (some f2)) ∧
    (2 : ℝ) ≤ amortRank (bpPreorder 2) (single (some f3)) ∧
    amortRank (bpPreorder 2) (listToMulti bpFourEdgeWitness.sinks) ≤ 4 ∧
    amortRank (bpPreorder 2) (listToMulti bpFourEdgeWitness.sinks) <
      amortRank (bpPreorder 2) (single (some f1)) +
      amortRank (bpPreorder 2) (single (some f2)) +
      amortRank (bpPreorder 2) (single (some f3)) := by
  intro f1 f2 f3
  have hv1 : appAMuNat f1 = 2 := by decide
  have hv2 : appAMuPrimeNat f2 = 2 := by decide
  have hv3 : appAMuDoublePrimeNat f3 = 2 := by decide
  have hchk := appA_all_290_axioms_verified
  let μ1 := (qbpMeasure_of_checkAll290 appAMuNat hchk.1).toQAdditiveMonotone (by omega)
  let μ2 := (qbpMeasure_of_checkAll290 appAMuPrimeNat hchk.2.1).toQAdditiveMonotone (by omega)
  let μ3 := (qbpMeasure_of_checkAll290 appAMuDoublePrimeNat hchk.2.2).toQAdditiveMonotone (by omega)
  have hb1 : (2 : ℝ) ≤ amortRank (bpPreorder 2) (single (some f1)) := by
    have hq := qAdditiveMonotone_le_amortRank (bpPreorder 2) μ1 (single (some f1))
    rw [evalQ_single] at hq
    have hv1q : μ1.val (some f1) = (2 : ℚ) := by
      dsimp [μ1, QBPMeasure.toQAdditiveMonotone, qbpMeasure_of_checkAll290]; rw [hv1]; rfl
    rw [hv1q] at hq
    simpa using hq
  have hb2 : (2 : ℝ) ≤ amortRank (bpPreorder 2) (single (some f2)) := by
    have hq := qAdditiveMonotone_le_amortRank (bpPreorder 2) μ2 (single (some f2))
    rw [evalQ_single] at hq
    have hv2q : μ2.val (some f2) = (2 : ℚ) := by
      dsimp [μ2, QBPMeasure.toQAdditiveMonotone, qbpMeasure_of_checkAll290]; rw [hv2]; rfl
    rw [hv2q] at hq
    simpa using hq
  have hb3 : (2 : ℝ) ≤ amortRank (bpPreorder 2) (single (some f3)) := by
    have hq := qAdditiveMonotone_le_amortRank (bpPreorder 2) μ3 (single (some f3))
    rw [evalQ_single] at hq
    have hv3q : μ3.val (some f3) = (2 : ℚ) := by
      dsimp [μ3, QBPMeasure.toQAdditiveMonotone, qbpMeasure_of_checkAll290]; rw [hv3]; rfl
    rw [hv3q] at hq
    simpa using hq
  have hub : amortRank (bpPreorder 2) (listToMulti bpFourEdgeWitness.sinks) ≤ 4 := by
    have hgp := inductiveBP_genPreorder bpFourEdgeWitness
    rw [bpFourEdgeWitness_spec.1] at hgp
    have hr : rank (bpPreorder 2) (listToMulti bpFourEdgeWitness.sinks) ≤ 4 :=
      (rank_le_iff _ _ _).mpr hgp
    exact le_trans (amortRank_le_rank _ _) (by exact_mod_cast hr)
  exact ⟨hv1, hv2, hv3, hb1, hb2, hb3, hub, by linarith⟩

end PNP.RZ21SemigroupPreorderDualityCore
