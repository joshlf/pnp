/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.NearMaxCircuitAndLinearBounds

/-!
# Circuits with Medium Fan-In: Core Models, `Proposition 4`, `Proposition 5`, & `B₂` Embedding

This module is the first of four modules formalizing Pavel Hrubeš and Anup Rao, *Circuits with
Medium Fan-In*, *30th Conference on Computational Complexity (CCC 2015)*, LIPIcs Vol. 33,
pp. 381–391 (`https://doi.org/10.4230/LIPIcs.CCC.2015.381`; ECCC Report TR14-020,
`https://eccc.weizmann.ac.il/report/2014/020/`).

It establishes the foundational circuit, depth-2 circuit, formula, and subfunction-counting models,
together with the general-to-depth-2 simulation (`Proposition 4`), the constructive pointer-function
upper bound (`Proposition 5`), and the `B₂` embedding:

1. **Medium Fan-In Circuits (`MedFanInCircuit`, `C_k`, `C^*_k`, `Depth2MedFanInCircuit`, `C^2_k`):**
   - Models topological DAG circuits where each non-input gate `i` reads an explicit subset
     `inputVars ⊆ Fin n` of inputs and `gateDeps ⊆ Fin i` of earlier gates and computes an arbitrary
     Boolean function depending solely on those wires (`dependsOnly`).
   - Defines both standard total fan-in `HasFanIn k` (`|inputVars| + |gateDeps| ≤ k`, complexity
     `C_k`) and input-only fan-in `HasInputFanIn k` (`|inputVars| ≤ k`, counting only input-reading
     gates `starSize`, complexity `C^*_k`), verifying `C^*_k(f) ≤ C_k(f)` and `C^*_k(f) ≤ n`.
   - Defines layered depth-2 circuits `Depth2MedFanInCircuit` (`f = g(f₁, ..., fₘ)`, each `fᵢ`
     reading `≤ k` inputs, complexity `C^2_k`) and proves `C^2_k(f) ≤ n` for `k ≥ 1`.
2. **Medium Fan-In Formulas (`MedFanInFormula`, `L_k`) & `S`-Subfunction Counting (`numSubfuncs`):**
   - Inductive tree model for arbitrary-gate fan-in-`k` Boolean formulas with leaf counting
     (`varLeafCount`, `leafCountIn`) and gate counting (`gateCount`), proving
     `varLeafCount ≤ k * gateCount` for non-trivial formulas.
   - Exact `Finset`-based `S`-subfunction counting (`subfunc`, `subfuncs`, `numSubfuncs`) with the
     trivial ceilings `min(2^{2^{|S|}}, 2^{n - |S|})`, local-dependence ceiling `2^{2^{|V ∩ S|}}`,
     and depth-2 product bound `numSubfuncs S (g ∘ f) ≤ ∏ i, numSubfuncs S (f i)`.
3. **`Proposition 4` (`hr15_prop4_star`, `hr15_prop4_depth2_simulation`):**
   - Proves the constructive simulation `C^2_k(f) ≤ C^*_k(f) · 2^{C^*_k(f)} ≤ C_k(f) · 2^{C_k(f)}`
     together with the explicit DNF-of-consistency decomposition
     `C.eval x = ⋁_{σ : evalUnderStar σ out = true} ⋀_{i ∈ I} f_{i, σ}(x)` reused by `Propositions 9`
     and `10`.
4. **Pointer Function `f_{ptr}(x, y)` & `Proposition 5` (`hr15_prop5_ptr_circuit_ub`):**
   - Defines the explicit pointer function `ptrFn b : (Fin (ptrN b) → Bool) → Bool` on
     `ptrN b = (2 ^ b + b) + b * (b + 1)` bits (`ℓ = 2 ^ b`).
   - Proves the constructive upper bound `C_{(1-γ)n}(ptrFn b) ≤ 4 · ⌊2b / r⌋ + r + 1 = O(γ log n)`
     for every `0 < γ < 1 / 2` via the repaired partition parameter `r = ⌈1 / γ⌉ - 1` (`r ≥ 2`,
     `γ < 1 / r < 2γ`), two-part pigeonhole, and `(y, x \ a₀)` / `(y, x \ a₁)` advice routing,
     followed by the depth-2 corollary `C^2_{(1-γ)n}(ptrFn b) ≤ n^{cγ}` via `Proposition 4`.
5. **`B₂` Embedding (`hr15_b2Circuit_embedding`):**
   - Embeds every well-formed `NearMaxCircuitAndLinearBounds.B2Circuit` of size `s` into a
     fan-in-`2` `MedFanInCircuit` of size `≤ s + 1` (and `≤ s` when the output is a constant or an
     unnegated gate wire).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HR15MediumFanInCore

open scoped BigOperators
open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Medium Fan-In Circuits (`C_k`, `C^*_k`, and `C^2_k`) -/

section MediumFanInModels

/-- A Boolean function on `n` bits together with an explicit support `vars ⊆ Fin n` on which its
output solely depends. -/
structure LocalBoolFn (n : Nat) where
  -- Input coordinates read by this gate.
  vars : Finset (Fin n)
  -- Underlying Boolean function on `n` bits.
  fn : (Fin n → Bool) → Bool
  -- Output depends only on input coordinates inside `vars`.
  dependsOnly : ∀ x y : Fin n → Bool, (∀ v ∈ vars, x v = y v) → fn x = fn y

/-- A single non-input gate at topological index `idx` in a medium fan-in circuit on `n` inputs. -/
structure MedFanInGate (n idx : Nat) where
  -- Input variables directly read by this gate.
  inputVars : Finset (Fin n)
  -- Earlier non-input gates directly read by this gate.
  gateDeps : Finset (Fin idx)
  -- Arbitrary Boolean gate function of the inputs and earlier gate values.
  fn : (Fin n → Bool) → (Fin idx → Bool) → Bool
  -- Locality witness: `fn` depends only on `inputVars` and `gateDeps`.
  dependsOnly : ∀ (x x' : Fin n → Bool) (g g' : Fin idx → Bool),
    (∀ v ∈ inputVars, x v = x' v) →
    (∀ j ∈ gateDeps, g j = g' j) →
    fn x g = fn x' g'

/-- A topological DAG Boolean circuit of arbitrary gates on `n` input variables. -/
structure MedFanInCircuit (n : Nat) where
  -- Number of non-input gates in the circuit.
  size : Nat
  -- Topological sequence of non-input gates.
  gates : (i : Fin size) → MedFanInGate n i.val
  -- Output wire: either a Boolean constant `.inl b` or a non-input gate `.inr g`.
  out : Bool ⊕ Fin size

/-- Evaluate gate `i` of a `MedFanInCircuit` on input `x` by strong recursion on `i.val`. -/
def MedFanInCircuit.evalGate {n : Nat} (C : MedFanInCircuit n) (x : Fin n → Bool)
    (i : Fin C.size) : Bool :=
  (C.gates i).fn x (fun j => C.evalGate x ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)
termination_by i.val

/-- Unfolding equation for `MedFanInCircuit.evalGate`. -/
theorem MedFanInCircuit.evalGate_eq {n : Nat} (C : MedFanInCircuit n) (x : Fin n → Bool)
    (i : Fin C.size) :
    C.evalGate x i =
      (C.gates i).fn x (fun j => C.evalGate x ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) := by
  rw [MedFanInCircuit.evalGate]

/-- Evaluate the output of a `MedFanInCircuit` on input `x : Fin n → Bool`. -/
def MedFanInCircuit.eval {n : Nat} (C : MedFanInCircuit n) (x : Fin n → Bool) : Bool :=
  match C.out with
  | .inl b => b
  | .inr g => C.evalGate x g

/-- Every non-input gate in `C` has total fan-in (inputs plus earlier gates) at most `k`. -/
def MedFanInCircuit.HasFanIn {n : Nat} (C : MedFanInCircuit n) (k : Nat) : Prop :=
  ∀ i : Fin C.size, (C.gates i).inputVars.card + (C.gates i).gateDeps.card ≤ k

/-- Every non-input gate in `C` reads at most `k` input variables (arbitrary gate-to-gate fan-in). -/
def MedFanInCircuit.HasInputFanIn {n : Nat} (C : MedFanInCircuit n) (k : Nat) : Prop :=
  ∀ i : Fin C.size, (C.gates i).inputVars.card ≤ k

/-- The set of non-input gates in `C` that read at least one input variable. -/
def MedFanInCircuit.inputReadingGates {n : Nat} (C : MedFanInCircuit n) : Finset (Fin C.size) :=
  Finset.univ.filter fun i : Fin C.size => (C.gates i).inputVars.Nonempty

/-- Number of input-reading non-input gates (`C^*_k` size measure). -/
def MedFanInCircuit.starSize {n : Nat} (C : MedFanInCircuit n) : Nat :=
  C.inputReadingGates.card

/-- Total fan-in `≤ k` implies input-only fan-in `≤ k`. -/
theorem MedFanInCircuit.hasInputFanIn_of_hasFanIn {n k : Nat} {C : MedFanInCircuit n}
    (h : C.HasFanIn k) : C.HasInputFanIn k :=
  fun i => Nat.le_trans (Nat.le_add_right _ _) (h i)

/-- Total fan-in `HasFanIn` is monotone in `k`. -/
theorem MedFanInCircuit.hasFanIn_mono {n k₁ k₂ : Nat} {C : MedFanInCircuit n}
    (h : C.HasFanIn k₁) (hle : k₁ ≤ k₂) : C.HasFanIn k₂ :=
  fun i => Nat.le_trans (h i) hle

/-- Input-only fan-in `HasInputFanIn` is monotone in `k`. -/
theorem MedFanInCircuit.hasInputFanIn_mono {n k₁ k₂ : Nat} {C : MedFanInCircuit n}
    (h : C.HasInputFanIn k₁) (hle : k₁ ≤ k₂) : C.HasInputFanIn k₂ :=
  fun i => Nat.le_trans (h i) hle

/-- `C.starSize ≤ C.size` for every `MedFanInCircuit`. -/
theorem MedFanInCircuit.starSize_le_size {n : Nat} (C : MedFanInCircuit n) :
    C.starSize ≤ C.size := by
  unfold MedFanInCircuit.starSize MedFanInCircuit.inputReadingGates
  calc (Finset.univ.filter fun i : Fin C.size => (C.gates i).inputVars.Nonempty).card
      ≤ (Finset.univ : Finset (Fin C.size)).card := Finset.card_filter_le _ _
    _ = C.size := by simp

/-- Existence of a fan-in-`k` `MedFanInCircuit` of size at most `s` computing `f` (`C_k(f) ≤ s`). -/
def HasMedFanInSize {n : Nat} (f : (Fin n → Bool) → Bool) (k s : Nat) : Prop :=
  ∃ C : MedFanInCircuit n, C.HasFanIn k ∧ C.size ≤ s ∧ ∀ x, C.eval x = f x

/-- Existence of an input-fan-in-`k` `MedFanInCircuit` with at most `s` input-reading gates
computing `f` (`C^*_k(f) ≤ s`). -/
def HasMedFanInStarSize {n : Nat} (f : (Fin n → Bool) → Bool) (k s : Nat) : Prop :=
  ∃ C : MedFanInCircuit n, C.HasInputFanIn k ∧ C.starSize ≤ s ∧ ∀ x, C.eval x = f x

/-- `C^*_k(f) ≤ C_k(f)`: every fan-in-`k` size-`s` circuit witnesses `HasMedFanInStarSize`. -/
theorem hasMedFanInStarSize_of_hasMedFanInSize {n k s : Nat} {f : (Fin n → Bool) → Bool}
    (h : HasMedFanInSize f k s) : HasMedFanInStarSize f k s := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  exact ⟨C, C.hasInputFanIn_of_hasFanIn hfan, Nat.le_trans C.starSize_le_size hsz, hev⟩

/-- Trivial upper bound `C^*_k(f) ≤ n` (HR '15 §1, p. 383): for every `k ≥ 1`, any `n`-variate
Boolean function is computed using `n` 1-input relay gates plus one input-free output gate. -/
theorem hr15_starSize_le_n {n k : Nat} (hk : 1 ≤ k) (f : (Fin n → Bool) → Bool) :
    HasMedFanInStarSize f k n := by
  let C : MedFanInCircuit n := {
    size := n + 1
    gates := fun i =>
      if hi : i.val < n then
        { inputVars := {⟨i.val, hi⟩}
          gateDeps := ∅
          fn := fun x _ => x ⟨i.val, hi⟩
          dependsOnly := fun x x' _ _ hx _ => hx _ (Finset.mem_singleton_self _) }
      else
        { inputVars := ∅
          gateDeps := Finset.univ
          fn := fun _ g => f (fun v => g ⟨v.val, by omega⟩)
          dependsOnly := fun _ _ g g' _ hg => by
            congr 1; funext v; exact hg _ (Finset.mem_univ _) }
    out := .inr ⟨n, Nat.lt_succ_self n⟩
  }
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i
    dsimp only [C]
    split_ifs with hi
    · simpa using hk
    · simp
  · unfold MedFanInCircuit.starSize MedFanInCircuit.inputReadingGates
    have hsub : (Finset.univ.filter fun i : Fin C.size => (C.gates i).inputVars.Nonempty) ⊆
        Finset.univ.erase ⟨n, Nat.lt_succ_self n⟩ := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
      intro heq
      subst heq
      simp [C] at hi
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
    simpa [C] using hcard
  · intro x
    have hrelay : ∀ v : Fin n, C.evalGate x ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ = x v := by
      intro v
      rw [MedFanInCircuit.evalGate_eq]
      simp [C, v.isLt]
    dsimp only [MedFanInCircuit.eval]
    change C.evalGate x ⟨n, Nat.lt_succ_self n⟩ = f x
    rw [MedFanInCircuit.evalGate_eq]
    have hnot : ¬ (n < n) := Nat.lt_irrefl n
    simp only [C, hnot, ↓reduceDIte]
    congr 1
    funext v
    exact hrelay v

/-- A layered depth-2 medium fan-in circuit `f(x) = top(bottom_0(x), ..., bottom_{size-1}(x))`
where the top gate has unbounded fan-in and each bottom gate reads a bounded input subset. -/
structure Depth2MedFanInCircuit (n : Nat) where
  -- Number of bottom gates `m`.
  size : Nat
  -- Bottom gates `f₁, ..., fₘ` with explicit input supports.
  bottom : Fin size → LocalBoolFn n
  -- Arbitrary top Boolean combining function `g : {0,1}^m → {0,1}`.
  top : (Fin size → Bool) → Bool

/-- Evaluate a `Depth2MedFanInCircuit` on `x : Fin n → Bool`. -/
def Depth2MedFanInCircuit.eval {n : Nat} (C : Depth2MedFanInCircuit n) (x : Fin n → Bool) : Bool :=
  C.top (fun i => (C.bottom i).fn x)

/-- Every bottom gate of a `Depth2MedFanInCircuit` reads at most `k` input variables. -/
def Depth2MedFanInCircuit.HasFanIn {n : Nat} (C : Depth2MedFanInCircuit n) (k : Nat) : Prop :=
  ∀ i : Fin C.size, (C.bottom i).vars.card ≤ k

/-- Existence of a depth-2 fan-in-`k` circuit with at most `m` bottom gates computing `f`
(`C^2_k(f) ≤ m`). -/
def HasDepth2MedFanInSize {n : Nat} (f : (Fin n → Bool) → Bool) (k m : Nat) : Prop :=
  ∃ C : Depth2MedFanInCircuit n, C.HasFanIn k ∧ C.size ≤ m ∧ ∀ x, C.eval x = f x

/-- Trivial depth-2 upper bound `C^2_k(f) ≤ n` for every `k ≥ 1` (HR '15 §2, p. 383). -/
theorem hr15_depth2_size_le_n {n k : Nat} (hk : 1 ≤ k) (f : (Fin n → Bool) → Bool) :
    HasDepth2MedFanInSize f k n := by
  refine ⟨{
    size := n
    bottom := fun v => {
      vars := {v}
      fn := fun x => x v
      dependsOnly := fun x y h => h v (Finset.mem_singleton_self v)
    }
    top := f
  }, ?_, le_rfl, fun x => rfl⟩
  intro v
  simpa using hk

end MediumFanInModels

/-! ## Section 2: Medium Fan-In Formulas (`L_k`) and `S`-Subfunction Counting -/

section FormulasAndSubfunctions

/-- An arbitrary-gate Boolean formula (tree circuit) over `n` input variables. -/
inductive MedFanInFormula (n : Nat) where
  -- Constant Boolean leaf.
  | const (b : Bool)
  -- Variable leaf reading input `v : Fin n`.
  | var (v : Fin n)
  -- Arbitrary fan-in-`d` gate combining `d` subformulas.
  | gate (d : Nat) (fn : (Fin d → Bool) → Bool) (children : Fin d → MedFanInFormula n)

/-- Evaluate a `MedFanInFormula` on input `x : Fin n → Bool`. -/
def MedFanInFormula.eval {n : Nat} : MedFanInFormula n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var v, x => x v
  | .gate _ fn ch, x => fn (fun i => (ch i).eval x)

/-- Every gate in a `MedFanInFormula` has fan-in at most `k`. -/
def MedFanInFormula.HasFanIn {n : Nat} (k : Nat) : MedFanInFormula n → Prop
  | .const _ => True
  | .var _ => True
  | .gate d _ ch => d ≤ k ∧ ∀ i : Fin d, (ch i).HasFanIn k

/-- Number of variable leaves in a `MedFanInFormula`. -/
def MedFanInFormula.varLeafCount {n : Nat} : MedFanInFormula n → Nat
  | .const _ => 0
  | .var _ => 1
  | .gate _ _ ch => ∑ i, (ch i).varLeafCount

/-- Number of variable leaves labeled by variables inside `S ⊆ Fin n`. -/
def MedFanInFormula.leafCountIn {n : Nat} (S : Finset (Fin n)) : MedFanInFormula n → Nat
  | .const _ => 0
  | .var v => if v ∈ S then 1 else 0
  | .gate _ _ ch => ∑ i, (ch i).leafCountIn S

/-- Number of non-input gates in a `MedFanInFormula`. -/
def MedFanInFormula.gateCount {n : Nat} : MedFanInFormula n → Nat
  | .const _ => 0
  | .var _ => 0
  | .gate _ _ ch => 1 + ∑ i, (ch i).gateCount

/-- `leafCountIn` sums additively over pairwise disjoint variable blocks `B j`. -/
theorem MedFanInFormula.sum_leafCountIn_le_varLeafCount {n r : Nat}
    (B : Fin r → Finset (Fin n))
    (hdisj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) :
    ∀ F : MedFanInFormula n, (∑ j : Fin r, F.leafCountIn (B j)) ≤ F.varLeafCount
  | .const _ => by simp [MedFanInFormula.leafCountIn, MedFanInFormula.varLeafCount]
  | .var v => by
      simp only [MedFanInFormula.leafCountIn, MedFanInFormula.varLeafCount]
      have hcard : (Finset.univ.filter fun j : Fin r => v ∈ B j).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro j₁ hj₁ j₂ hj₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        by_contra hne
        exact (Finset.disjoint_left.mp (hdisj j₁ j₂ hne) hj₁) hj₂
      calc (∑ j : Fin r, if v ∈ B j then 1 else 0)
          = (Finset.univ.filter fun j : Fin r => v ∈ B j).card := by
            rw [Finset.card_filter]
        _ ≤ 1 := hcard
  | .gate d fn ch => by
      simp only [MedFanInFormula.leafCountIn, MedFanInFormula.varLeafCount]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ =>
        MedFanInFormula.sum_leafCountIn_le_varLeafCount B hdisj (ch i)

/-- Every fan-in-`k` formula satisfies `varLeafCount F ≤ k * gateCount F + 1` (and
`varLeafCount F ≤ k * gateCount F` whenever `F` has at least one gate). -/
theorem MedFanInFormula.varLeafCount_le_mul_gateCount_add_one {n k : Nat} (hk : 1 ≤ k) :
    ∀ F : MedFanInFormula n, F.HasFanIn k → F.varLeafCount ≤ k * F.gateCount + 1
  | .const _, _ => by simp [MedFanInFormula.varLeafCount, MedFanInFormula.gateCount]
  | .var _, _ => by simp [MedFanInFormula.varLeafCount, MedFanInFormula.gateCount]
  | .gate d fn ch, ⟨hd, hch⟩ => by
      simp only [MedFanInFormula.varLeafCount, MedFanInFormula.gateCount]
      have hsum : (∑ i : Fin d, (ch i).varLeafCount) ≤
          ∑ i : Fin d, (k * (ch i).gateCount + 1) :=
        Finset.sum_le_sum fun i _ =>
          MedFanInFormula.varLeafCount_le_mul_gateCount_add_one hk (ch i) (hch i)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at hsum
      have hmul : k * (1 + ∑ i : Fin d, (ch i).gateCount) =
          k + k * ∑ i : Fin d, (ch i).gateCount := by ring
      omega

/-- Stronger leaf-to-gate bound for formulas with at least one gate:
`varLeafCount F ≤ k * gateCount F` whenever `1 ≤ F.gateCount`. -/
theorem MedFanInFormula.varLeafCount_le_mul_gateCount {n k : Nat} (hk : 1 ≤ k) :
    ∀ F : MedFanInFormula n, F.HasFanIn k → 1 ≤ F.gateCount →
      F.varLeafCount ≤ k * F.gateCount
  | .const _, _, hg => by simp [MedFanInFormula.gateCount] at hg
  | .var _, _, hg => by simp [MedFanInFormula.gateCount] at hg
  | .gate d fn ch, ⟨hd, hch⟩, _ => by
      simp only [MedFanInFormula.varLeafCount, MedFanInFormula.gateCount]
      have hsum : (∑ i : Fin d, (ch i).varLeafCount) ≤
          ∑ i : Fin d, (k * (ch i).gateCount + 1) :=
        Finset.sum_le_sum fun i _ =>
          MedFanInFormula.varLeafCount_le_mul_gateCount_add_one hk (ch i) (hch i)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at hsum
      have hmul : k * (1 + ∑ i : Fin d, (ch i).gateCount) =
          k + k * ∑ i : Fin d, (ch i).gateCount := by ring
      omega

/-- Existence of a fan-in-`k` formula with at most `L` variable leaves computing `f` (`L_k(f) ≤ L`). -/
def HasMedFanInFormulaLeaves {n : Nat} (f : (Fin n → Bool) → Bool) (k L : Nat) : Prop :=
  ∃ F : MedFanInFormula n, F.HasFanIn k ∧ F.varLeafCount ≤ L ∧ ∀ x, F.eval x = f x

/-- Restrict `f : (Fin n → Bool) → Bool` to variable subset `S` under outside assignment `σ`. -/
def subfunc {n : Nat} (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool)
    (σ : {i : Fin n // i ∉ S} → Bool) : ({i : Fin n // i ∈ S} → Bool) → Bool :=
  fun xS => f (fun i => if h : i ∈ S then xS ⟨i, h⟩ else σ ⟨i, h⟩)

/-- The finite set of all distinct `S`-subfunctions of `f`. -/
noncomputable def subfuncs {n : Nat} (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) :
    Finset (({i : Fin n // i ∈ S} → Bool) → Bool) :=
  Finset.univ.image (subfunc S f)

/-- Exact count of distinct `S`-subfunctions of `f`. -/
noncomputable def numSubfuncs {n : Nat} (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : Nat :=
  (subfuncs S f).card

/-- `numSubfuncs` depends only on the extensional behavior of `f`. -/
theorem numSubfuncs_congr {n : Nat} (S : Finset (Fin n)) {f g : (Fin n → Bool) → Bool}
    (h : ∀ x, f x = g x) : numSubfuncs S f = numSubfuncs S g := by
  have hf : f = g := funext h
  subst hf
  rfl

/-- Trivial upper bound `numSubfuncs S f ≤ 2 ^ (2 ^ S.card)` (HR '15 §3.1, p. 385). -/
theorem numSubfuncs_le_two_pow_two_pow {n : Nat} (S : Finset (Fin n))
    (f : (Fin n → Bool) → Bool) :
    numSubfuncs S f ≤ 2 ^ (2 ^ S.card) := by
  unfold numSubfuncs
  calc (subfuncs S f).card
      ≤ Fintype.card (({i : Fin n // i ∈ S} → Bool) → Bool) := Finset.card_le_univ _
    _ = 2 ^ (2 ^ S.card) := by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- Complementary trivial upper bound `numSubfuncs S f ≤ 2 ^ (n - S.card)` (HR '15 §3.1, p. 385). -/
theorem numSubfuncs_le_two_pow_compl {n : Nat} (S : Finset (Fin n))
    (f : (Fin n → Bool) → Bool) :
    numSubfuncs S f ≤ 2 ^ (n - S.card) := by
  unfold numSubfuncs subfuncs
  calc (Finset.univ.image (subfunc S f)).card
      ≤ (Finset.univ : Finset ({i : Fin n // i ∉ S} → Bool)).card := Finset.card_image_le
    _ = 2 ^ (Sᶜ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
        congr 1
        have hcard : Fintype.card {i : Fin n // i ∉ S} = Fintype.card {i : Fin n // i ∈ Sᶜ} :=
          Fintype.card_congr (Equiv.subtypeEquivRight fun i => (Finset.mem_compl).symm)
        rw [hcard, Fintype.card_coe]
    _ = 2 ^ (n - S.card) := by
        rw [Finset.card_compl, Fintype.card_fin]

/-- Any `LocalBoolFn` with support `V` has at most `2 ^ (2 ^ (V ∩ S).card)` `S`-subfunctions. -/
theorem numSubfuncs_local_le {n : Nat} (S : Finset (Fin n)) (g : LocalBoolFn n) :
    numSubfuncs S g.fn ≤ 2 ^ (2 ^ (g.vars ∩ S).card) := by
  classical
  let proj : (({i : Fin n // i ∈ g.vars ∩ S} → Bool) → Bool) →
      (({i : Fin n // i ∈ S} → Bool) → Bool) :=
    fun h xS => h (fun v => xS ⟨v.1, (Finset.mem_inter.mp v.2).2⟩)
  have hsub : subfuncs S g.fn ⊆ Finset.univ.image proj := by
    intro φ hφ
    rw [subfuncs, Finset.mem_image] at hφ
    obtain ⟨σ, _, rfl⟩ := hφ
    rw [Finset.mem_image]
    let h : ({i : Fin n // i ∈ g.vars ∩ S} → Bool) → Bool := fun xVS =>
      g.fn (fun i =>
        if hi : i ∈ g.vars ∩ S then xVS ⟨i, hi⟩
        else if hs : i ∈ S then false
        else σ ⟨i, hs⟩)
    refine ⟨h, Finset.mem_univ _, ?_⟩
    funext xS
    dsimp only [proj, h, subfunc]
    apply g.dependsOnly
    intro v hv
    by_cases hvs : v ∈ S
    · have hvin : v ∈ g.vars ∩ S := Finset.mem_inter.mpr ⟨hv, hvs⟩
      simp [hvin, hvs]
    · have hvin : v ∉ g.vars ∩ S := fun h' => hvs (Finset.mem_inter.mp h').2
      simp [hvin, hvs]
  unfold numSubfuncs
  calc (subfuncs S g.fn).card
      ≤ (Finset.univ.image proj).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (({i : Fin n // i ∈ g.vars ∩ S} → Bool) → Bool)).card :=
        Finset.card_image_le
    _ = 2 ^ (2 ^ (g.vars ∩ S).card) := by
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- Depth-2 composition subfunction bound: `numSubfuncs S (top ∘ bottom) ≤ ∏ i, numSubfuncs S (bottom i)`. -/
theorem numSubfuncs_depth2_le_prod {n : Nat} (S : Finset (Fin n)) (C : Depth2MedFanInCircuit n) :
    numSubfuncs S C.eval ≤ ∏ i : Fin C.size, numSubfuncs S (C.bottom i).fn := by
  classical
  let combine : ((i : Fin C.size) → {φ // φ ∈ subfuncs S (C.bottom i).fn}) →
      (({i : Fin n // i ∈ S} → Bool) → Bool) :=
    fun tup xS => C.top (fun i => (tup i).1 xS)
  have hsub : subfuncs S C.eval ⊆ Finset.univ.image combine := by
    intro φ hφ
    rw [subfuncs, Finset.mem_image] at hφ
    obtain ⟨σ, _, rfl⟩ := hφ
    rw [Finset.mem_image]
    refine ⟨fun i => ⟨subfunc S (C.bottom i).fn σ,
      Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩⟩, Finset.mem_univ _, ?_⟩
    funext xS
    rfl
  unfold numSubfuncs
  calc (subfuncs S C.eval).card
      ≤ (Finset.univ.image combine).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ :
          Finset ((i : Fin C.size) → {φ // φ ∈ subfuncs S (C.bottom i).fn})).card :=
        Finset.card_image_le
    _ = ∏ i : Fin C.size, (subfuncs S (C.bottom i).fn).card := by
        simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_coe]

end FormulasAndSubfunctions

/-! ## Section 3: `Proposition 4` — Depth-2 Simulation (`C^2_k ≤ C^*_k · 2^{C^*_k} ≤ C_k · 2^{C_k}`) -/

section Proposition4

/-- Given a Boolean assignment `σ` to the input-reading gates `C.inputReadingGates`, evaluate every
gate `i : Fin C.size` deterministically (using `σ i` on input-reading gates and evaluating
input-free gates directly from earlier gate values). -/
def MedFanInCircuit.evalUnderStar {n : Nat} (C : MedFanInCircuit n)
    (σ : {i : Fin C.size // i ∈ C.inputReadingGates} → Bool) (i : Fin C.size) : Bool :=
  if hi : i ∈ C.inputReadingGates then
    σ ⟨i, hi⟩
  else
    (C.gates i).fn (fun _ => false)
      (fun j => C.evalUnderStar σ ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)
termination_by i.val

/-- Unfolding equation for `MedFanInCircuit.evalUnderStar`. -/
theorem MedFanInCircuit.evalUnderStar_eq {n : Nat} (C : MedFanInCircuit n)
    (σ : {i : Fin C.size // i ∈ C.inputReadingGates} → Bool) (i : Fin C.size) :
    C.evalUnderStar σ i =
      if hi : i ∈ C.inputReadingGates then
        σ ⟨i, hi⟩
      else
        (C.gates i).fn (fun _ => false)
          (fun j => C.evalUnderStar σ ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) := by
  rw [MedFanInCircuit.evalUnderStar]

/-- Output bit of `C` determined by an assignment `σ` to `C.inputReadingGates`. -/
def MedFanInCircuit.evalOutUnderStar {n : Nat} (C : MedFanInCircuit n)
    (σ : {i : Fin C.size // i ∈ C.inputReadingGates} → Bool) : Bool :=
  match C.out with
  | .inl b => b
  | .inr g => C.evalUnderStar σ g

/-- Consistency predicate `f_{i, σ}(x)` for an input-reading gate `i ∈ C.inputReadingGates` under
assignment `σ`: checks whether gate `i`, fed `x` and earlier values `evalUnderStar σ`, outputs `σ i`.
Its support is strictly `(C.gates i).inputVars`. -/
def MedFanInCircuit.starGateConsistency {n : Nat} (C : MedFanInCircuit n)
    (σ : {i : Fin C.size // i ∈ C.inputReadingGates} → Bool)
    (i : {i : Fin C.size // i ∈ C.inputReadingGates}) : LocalBoolFn n where
  vars := (C.gates i.1).inputVars
  fn := fun x =>
    ((C.gates i.1).fn x
      (fun j => C.evalUnderStar σ ⟨j.val, Nat.lt_trans j.isLt i.1.isLt⟩) == σ i)
  dependsOnly := fun x x' hx => by
    have hfn := (C.gates i.1).dependsOnly x x'
      (fun j => C.evalUnderStar σ ⟨j.val, Nat.lt_trans j.isLt i.1.isLt⟩)
      (fun j => C.evalUnderStar σ ⟨j.val, Nat.lt_trans j.isLt i.1.isLt⟩)
      hx (fun _ _ => rfl)
    rw [hfn]

/-- Exact characterization of the unique consistent gate assignment: `∀ i ∈ I, f_{i, σ}(x) = true`
iff `∀ j : Fin C.size, evalUnderStar σ j = evalGate x j`. -/
theorem MedFanInCircuit.all_starGateConsistency_iff {n : Nat} (C : MedFanInCircuit n)
    (σ : {i : Fin C.size // i ∈ C.inputReadingGates} → Bool) (x : Fin n → Bool) :
    (∀ i : {i : Fin C.size // i ∈ C.inputReadingGates},
      (C.starGateConsistency σ i).fn x = true) ↔
    (∀ j : Fin C.size, C.evalUnderStar σ j = C.evalGate x j) := by
  constructor
  · intro hall
    have hrec : ∀ (k : Nat) (hk : k < C.size),
        C.evalUnderStar σ ⟨k, hk⟩ = C.evalGate x ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        rw [C.evalUnderStar_eq, C.evalGate_eq]
        by_cases hmem : (⟨k, hk⟩ : Fin C.size) ∈ C.inputReadingGates
        · simp only [hmem, ↓reduceDIte]
          have hi := hall ⟨⟨k, hk⟩, hmem⟩
          simp only [MedFanInCircuit.starGateConsistency, beq_iff_eq] at hi
          have hdep : (C.gates ⟨k, hk⟩).fn x
              (fun j : Fin k => C.evalUnderStar σ ⟨j.val, Nat.lt_trans j.isLt hk⟩) =
              (C.gates ⟨k, hk⟩).fn x
              (fun j : Fin k => C.evalGate x ⟨j.val, Nat.lt_trans j.isLt hk⟩) := by
            apply (C.gates ⟨k, hk⟩).dependsOnly
            · intro _ _; rfl
            · intro j _; exact ih j.val j.isLt (Nat.lt_trans j.isLt hk)
          exact hi.symm.trans hdep
        · simp only [hmem, ↓reduceDIte]
          have hempty : (C.gates ⟨k, hk⟩).inputVars = ∅ := by
            by_contra hne
            have hnon : (C.gates ⟨k, hk⟩).inputVars.Nonempty :=
              Finset.nonempty_iff_ne_empty.mpr hne
            exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnon⟩)
          apply (C.gates ⟨k, hk⟩).dependsOnly
          · intro v hv; rw [hempty] at hv; exact absurd hv (Finset.notMem_empty v)
          · intro j _; exact ih j.val j.isLt (Nat.lt_trans j.isLt hk)
    exact fun j => hrec j.val j.isLt
  · intro heq i
    simp only [MedFanInCircuit.starGateConsistency, beq_iff_eq]
    have hdep : (C.gates i.1).fn x
        (fun j => C.evalUnderStar σ ⟨j.val, Nat.lt_trans j.isLt i.1.isLt⟩) =
        (C.gates i.1).fn x
        (fun j => C.evalGate x ⟨j.val, Nat.lt_trans j.isLt i.1.isLt⟩) := by
      apply (C.gates i.1).dependsOnly
      · intro _ _; rfl
      · intro j _; exact heq ⟨j.val, Nat.lt_trans j.isLt i.1.isLt⟩
    rw [hdep, ← C.evalGate_eq, ← heq i.1, C.evalUnderStar_eq]
    simp [i.2]

/-- Canonical realizing assignment `σ_x` restricting `C.evalGate x` to `C.inputReadingGates`. -/
def MedFanInCircuit.actualStarAssign {n : Nat} (C : MedFanInCircuit n) (x : Fin n → Bool) :
    {i : Fin C.size // i ∈ C.inputReadingGates} → Bool :=
  fun i => C.evalGate x i.1

/-- `actualStarAssign C x` agrees with `C.evalGate x` on every gate of `C`. -/
theorem MedFanInCircuit.evalUnderStar_actualStarAssign {n : Nat} (C : MedFanInCircuit n)
    (x : Fin n → Bool) (j : Fin C.size) :
    C.evalUnderStar (C.actualStarAssign x) j = C.evalGate x j := by
  have hrec : ∀ (k : Nat) (hk : k < C.size),
      C.evalUnderStar (C.actualStarAssign x) ⟨k, hk⟩ = C.evalGate x ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rw [C.evalUnderStar_eq]
      by_cases hmem : (⟨k, hk⟩ : Fin C.size) ∈ C.inputReadingGates
      · simp [hmem, MedFanInCircuit.actualStarAssign]
      · simp only [hmem, ↓reduceDIte]
        rw [C.evalGate_eq]
        have hempty : (C.gates ⟨k, hk⟩).inputVars = ∅ := by
          by_contra hne
          exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.nonempty_iff_ne_empty.mpr hne⟩)
        apply (C.gates ⟨k, hk⟩).dependsOnly
        · intro v hv; rw [hempty] at hv; exact absurd hv (Finset.notMem_empty v)
        · intro j' _; exact ih j'.val j'.isLt (Nat.lt_trans j'.isLt hk)
  exact hrec j.val j.isLt

/-- **Exact DNF-of-Consistency Decomposition (Core of `Propositions 4, 9, 10`):**
`C.eval x = true` iff there exists an assignment `σ` to `C.inputReadingGates` with
`evalOutUnderStar σ = true` such that `starGateConsistency σ i` holds for every input-reading
gate `i`. -/
theorem MedFanInCircuit.eval_eq_true_iff_exists_starAssign {n : Nat} (C : MedFanInCircuit n)
    (x : Fin n → Bool) :
    C.eval x = true ↔
      ∃ σ : {i : Fin C.size // i ∈ C.inputReadingGates} → Bool,
        C.evalOutUnderStar σ = true ∧
        ∀ i : {i : Fin C.size // i ∈ C.inputReadingGates},
          (C.starGateConsistency σ i).fn x = true := by
  constructor
  · intro hev
    refine ⟨C.actualStarAssign x, ?_, ?_⟩
    · unfold MedFanInCircuit.evalOutUnderStar MedFanInCircuit.eval at *
      cases hout : C.out with
      | inl b => simpa [hout] using hev
      | inr g =>
          dsimp only
          rw [C.evalUnderStar_actualStarAssign]
          simpa [hout] using hev
    · exact (C.all_starGateConsistency_iff (C.actualStarAssign x) x).mpr
        (C.evalUnderStar_actualStarAssign x)
  · rintro ⟨σ, hout, hall⟩
    have heq := (C.all_starGateConsistency_iff σ x).mp hall
    unfold MedFanInCircuit.eval MedFanInCircuit.evalOutUnderStar at *
    cases hco : C.out with
    | inl b => simpa [hco] using hout
    | inr g =>
        dsimp only
        rw [← heq g]
        simpa [hco] using hout

/-- **`Proposition 4` (Strong `C^*_k` Form, HR '15 §2, p. 384):**
Every `MedFanInCircuit` with input fan-in `≤ k` and `s = C.starSize` input-reading gates is
computed by a layered `Depth2MedFanInCircuit` of fan-in `≤ k` and size `s * 2 ^ s`. -/
theorem hr15_prop4_star {n k : Nat} (C : MedFanInCircuit n) (hfan : C.HasInputFanIn k) :
    ∃ D : Depth2MedFanInCircuit n,
      D.HasFanIn k ∧ D.size = C.starSize * 2 ^ C.starSize ∧ ∀ x, D.eval x = C.eval x := by
  classical
  let I := {i : Fin C.size // i ∈ C.inputReadingGates}
  let Assign := I → Bool
  have hcardI : Fintype.card I = C.starSize := Fintype.card_coe _
  have hcardA : Fintype.card Assign = 2 ^ C.starSize := by
    rw [Fintype.card_fun, Fintype.card_bool, hcardI]
  have hcardProd : Fintype.card (I × Assign) = C.starSize * 2 ^ C.starSize := by
    rw [Fintype.card_prod, hcardI, hcardA]
  let e : Fin (C.starSize * 2 ^ C.starSize) ≃ (I × Assign) :=
    (Fintype.equivFinOfCardEq hcardProd).symm
  let D : Depth2MedFanInCircuit n := {
    size := C.starSize * 2 ^ C.starSize
    bottom := fun idx => C.starGateConsistency (e idx).2 (e idx).1
    top := fun bits =>
      decide (∃ σ : Assign, C.evalOutUnderStar σ = true ∧
        ∀ i : I, bits (e.symm (i, σ)) = true)
  }
  refine ⟨D, ?_, rfl, ?_⟩
  · intro idx
    exact hfan (e idx).1.1
  · intro x
    apply Bool.eq_iff_iff.mpr
    dsimp only [Depth2MedFanInCircuit.eval, D]
    simp only [decide_eq_true_eq, Equiv.apply_symm_apply]
    exact (C.eval_eq_true_iff_exists_starAssign x).symm

/-- **`Proposition 4` (`C^2_k(f) ≤ C^*_k(f) · 2^{C^*_k(f)}` and `C^2_k(f) ≤ C_k(f) · 2^{C_k(f)}`):**
complexity-measure formulation of Hrubeš–Rao Proposition 4. -/
theorem hr15_prop4_depth2_simulation {n k s : Nat} {f : (Fin n → Bool) → Bool} :
    (HasMedFanInStarSize f k s → HasDepth2MedFanInSize f k (s * 2 ^ s)) ∧
    (HasMedFanInSize f k s → HasDepth2MedFanInSize f k (s * 2 ^ s)) := by
  have hstar : HasMedFanInStarSize f k s → HasDepth2MedFanInSize f k (s * 2 ^ s) := by
    rintro ⟨C, hfan, hsz, hev⟩
    obtain ⟨D, hDfan, hDsz, hDev⟩ := hr15_prop4_star C hfan
    refine ⟨D, hDfan, ?_, fun x => (hDev x).trans (hev x)⟩
    rw [hDsz]
    exact Nat.mul_le_mul hsz (Nat.pow_le_pow_right (by omega) hsz)
  exact ⟨hstar, fun h => hstar (hasMedFanInStarSize_of_hasMedFanInSize h)⟩

end Proposition4

/-! ## Section 4: Pointer Function `f_{ptr}(x, y)` and `Proposition 5` Upper Bound -/

section PointerFunctionAndProp5

/-- Number of `x`-bits in the pointer function `ptrFn b` (`ℓ + log₂ ℓ = 2^b + b`). -/
def ptrXLen (b : Nat) : Nat := 2 ^ b + b

/-- Number of `y`-bits in the pointer function `ptrFn b` (`b` indices of width `b + 1` bits). -/
def ptrYLen (b : Nat) : Nat := b * (b + 1)

/-- Total input length `n = ptrXLen b + ptrYLen b = 2^b + b + b(b + 1)` of `ptrFn b`. -/
def ptrN (b : Nat) : Nat := ptrXLen b + ptrYLen b

/-- Little-endian binary decoding of a `w`-bit vector `v : Fin w → Bool` into a natural number
`< 2 ^ w`. -/
def bitsToNat {w : Nat} (v : Fin w → Bool) : Nat :=
  ∑ t : Fin w, if v t then 2 ^ t.val else 0

private theorem sum_pow_two_add_one (w : Nat) : (∑ t : Fin w, 2 ^ t.val) + 1 = 2 ^ w := by
  induction w with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [pow_succ, Nat.mul_two]
      omega

/-- `bitsToNat v < 2 ^ w` for every `w`-bit vector `v`. -/
theorem bitsToNat_lt {w : Nat} (v : Fin w → Bool) : bitsToNat v < 2 ^ w := by
  unfold bitsToNat
  have hle : (∑ t : Fin w, if v t then 2 ^ t.val else 0) ≤ ∑ t : Fin w, 2 ^ t.val :=
    Finset.sum_le_sum fun t _ => by split_ifs <;> simp
  have hgeom := sum_pow_two_add_one w
  omega

/-- Little-endian binary encoding of `m : Nat` into `w` bits. -/
def natToBits (w m : Nat) : Fin w → Bool :=
  fun t => ((m / 2 ^ t.val) % 2 == 1)

/-- Round-trip identity: `bitsToNat (natToBits w m) = m` for every `m < 2 ^ w`. -/
theorem bitsToNat_natToBits {w m : Nat} (hm : m < 2 ^ w) :
    bitsToNat (natToBits w m) = m := by
  induction w generalizing m with
  | zero => simp at hm; simp [bitsToNat, hm]
  | succ k ih =>
      unfold bitsToNat natToBits
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ]
      have hhalf : m / 2 < 2 ^ k := by
        rw [pow_succ, Nat.mul_comm] at hm
        exact Nat.div_lt_of_lt_mul hm
      have hshift : (∑ x : Fin k, if ((m / 2 ^ (x.val + 1)) % 2 == 1) then 2 ^ (x.val + 1) else 0) =
          2 * bitsToNat (natToBits k (m / 2)) := by
        unfold bitsToNat natToBits
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        have hdiv : m / 2 ^ (x.val + 1) = (m / 2) / 2 ^ x.val := by
          rw [pow_succ, mul_comm, ← Nat.div_div_eq_div_mul]
        rw [hdiv]
        split_ifs <;> ring
      rw [hshift, ih hhalf]
      have hmod : (if (m % 2 == 1) = true then 1 else 0) = m % 2 := by
        have : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases this with h | h <;> simp [h]
      rw [hmod]
      omega

/-- Extract the `x`-coordinate vector (`ptrXLen b` bits) from a full `ptrN b`-bit input. -/
def ptrSplitX {b : Nat} (z : Fin (ptrN b) → Bool) : Fin (ptrXLen b) → Bool :=
  fun v => z ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)⟩

/-- Extract the `y`-coordinate vector (`ptrYLen b` bits) from a full `ptrN b`-bit input. -/
def ptrSplitY {b : Nat} (z : Fin (ptrN b) → Bool) : Fin (ptrYLen b) → Bool :=
  fun u => z ⟨ptrXLen b + u.val, Nat.add_lt_add_left u.isLt _⟩

/-- Decode the `t`-th index block (`b + 1` bits) of `y : Fin (ptrYLen b) → Bool` into a `Nat`. -/
def ptrYBlock (b : Nat) (y : Fin (ptrYLen b) → Bool) (t : Fin b) : Nat :=
  bitsToNat (fun s : Fin (b + 1) =>
    y ⟨t.val * (b + 1) + s.val, by
      have ht : t.val + 1 ≤ b := t.isLt
      have h1 : t.val * (b + 1) + s.val < (t.val + 1) * (b + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right (b + 1) ht)⟩)

/-- Decode `y` into an injective `b`-tuple of distinct `x`-coordinates, or `none` if any block is
out of range (`≥ 2^b + b`) or duplicated. -/
def decodePtrY (b : Nat) (y : Fin (ptrYLen b) → Bool) :
    Option {seq : Fin b → Fin (ptrXLen b) // Function.Injective seq} :=
  if hlt : ∀ t : Fin b, ptrYBlock b y t < ptrXLen b then
    let seq : Fin b → Fin (ptrXLen b) := fun t => ⟨ptrYBlock b y t, hlt t⟩
    if hinj : Function.Injective seq then some ⟨seq, hinj⟩ else none
  else
    none

/-- Encode any injective sequence `seq : Fin b → Fin (ptrXLen b)` into a `y`-string whose
`decodePtrY` recovers `seq` identically (for `b ≥ 1`). -/
def encodePtrY (b : Nat) (seq : Fin b → Fin (ptrXLen b)) : Fin (ptrYLen b) → Bool :=
  fun u =>
    let t : Nat := u.val / (b + 1)
    let s : Nat := u.val % (b + 1)
    if ht : t < b then
      natToBits (b + 1) (seq ⟨t, ht⟩).val ⟨s, Nat.mod_lt _ (Nat.succ_pos b)⟩
    else
      false

/-- For every `b`, `ptrXLen b ≤ 2 ^ (b + 1)`. -/
theorem ptrXLen_le_two_pow_succ (b : Nat) : ptrXLen b ≤ 2 ^ (b + 1) := by
  unfold ptrXLen
  have h1 : b ≤ 2 ^ b := Nat.le_of_lt (Nat.lt_two_pow_self)
  rw [pow_succ, Nat.mul_two]
  omega

/-- Round-trip decoding of `encodePtrY`: for injective `seq`,
`decodePtrY b (encodePtrY b seq) = some ⟨seq, hinj⟩`. -/
theorem decodePtrY_encodePtrY {b : Nat} {seq : Fin b → Fin (ptrXLen b)}
    (hinj : Function.Injective seq) :
    decodePtrY b (encodePtrY b seq) = some ⟨seq, hinj⟩ := by
  have hblk : ∀ t : Fin b, ptrYBlock b (encodePtrY b seq) t = (seq t).val := by
    intro t
    unfold ptrYBlock
    have hfun : (fun s : Fin (b + 1) =>
        encodePtrY b seq ⟨t.val * (b + 1) + s.val, by
          have ht : t.val + 1 ≤ b := t.isLt
          have h1 : t.val * (b + 1) + s.val < (t.val + 1) * (b + 1) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right (b + 1) ht)⟩) =
        natToBits (b + 1) (seq t).val := by
      funext s
      dsimp only [encodePtrY]
      have hdiv : (t.val * (b + 1) + s.val) / (b + 1) = t.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos b), Nat.div_eq_of_lt s.isLt, Nat.add_zero]
      have hmod : (t.val * (b + 1) + s.val) % (b + 1) = s.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
      simp only [hdiv, hmod, t.isLt, ↓reduceDIte, Fin.eta]
    rw [hfun]
    exact bitsToNat_natToBits (Nat.lt_of_lt_of_le (seq t).isLt (ptrXLen_le_two_pow_succ b))
  have hlt : ∀ t : Fin b, ptrYBlock b (encodePtrY b seq) t < ptrXLen b := by
    intro t; rw [hblk t]; exact (seq t).isLt
  have hseq_eq : (fun t : Fin b => (⟨ptrYBlock b (encodePtrY b seq) t, hlt t⟩ : Fin (ptrXLen b))) =
      seq := by
    funext t; ext; exact hblk t
  unfold decodePtrY
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  dsimp only
  rw [hseq_eq, dite_eq_left_of_eq_true (eq_true hinj)]

/-- Complement cardinality: for any injective `seq : Fin b → Fin (ptrXLen b)`, the complement
`(Finset.univ.image seq)ᶜ` in `Fin (ptrXLen b)` has exact cardinality `2 ^ b`. -/
theorem ptrCompl_card {b : Nat} {seq : Fin b → Fin (ptrXLen b)}
    (hinj : Function.Injective seq) :
    ((Finset.univ.image seq)ᶜ : Finset (Fin (ptrXLen b))).card = 2 ^ b := by
  rw [Finset.card_compl, Fintype.card_fin,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  unfold ptrXLen
  exact Nat.add_sub_cancel (2 ^ b) b

/-- Target coordinate in `S_y^c` indexed by the `b`-bit pointer `x|_{S_y}`. -/
def ptrTargetCoord {b : Nat} (seq : Fin b → Fin (ptrXLen b))
    (hinj : Function.Injective seq) (xS : Fin b → Bool) : Fin (ptrXLen b) :=
  let Sc : Finset (Fin (ptrXLen b)) := (Finset.univ.image seq)ᶜ
  let addr : Fin (2 ^ b) := ⟨bitsToNat xS, bitsToNat_lt xS⟩
  (Sc.orderIsoOfFin (ptrCompl_card hinj) addr).1

/-- **Hrubeš–Rao Pointer Function `f_{ptr}(x, y)` (HR '15 §3.2, p. 385–386):**
given `x ∈ {0,1}^{2^b + b}` and `y ∈ {0,1}^{b(b+1)}`, decodes `y` into a `b`-element subset
`S_y ⊆ Fin (2^b + b)` (ordered by `seq`), interprets `x_{S_y}` as a `b`-bit address in `[2^b]`,
and outputs the `x_{S_y}`-th bit of `x_{S_y^c}` (or `false` on malformed `y`). -/
def ptrFn (b : Nat) (z : Fin (ptrN b) → Bool) : Bool :=
  let x := ptrSplitX z
  let y := ptrSplitY z
  match decodePtrY b y with
  | none => false
  | some ⟨seq, hinj⟩ =>
      x (ptrTargetCoord seq hinj (fun t => x (seq t)))

/-- Repaired partition parameter `r = ⌈1 / γ⌉ - 1` for `Proposition 5` (`0 < γ < 1/2`). -/
noncomputable def prop5PartCount (γ : ℝ) : Nat := Nat.ceil (1 / γ) - 1

/-- Exact parameter bounds for `prop5PartCount γ = ⌈1 / γ⌉ - 1`: whenever `0 < γ < 1/2`,
`2 ≤ r` and `γ < 1 / r < 2 * γ`. -/
theorem prop5_partition_param_bounds {γ : ℝ} (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2) :
    let r := prop5PartCount γ
    2 ≤ r ∧ γ < 1 / (r : ℝ) ∧ 1 / (r : ℝ) < 2 * γ := by
  dsimp only [prop5PartCount]
  have hinv_gt2 : (2 : ℝ) < 1 / γ := by
    rw [lt_div_iff₀ hγ0]; linarith
  have hceil_ge3 : 3 ≤ Nat.ceil (1 / γ) := by
    by_contra hle
    have h2 : Nat.ceil (1 / γ) ≤ 2 := by omega
    have h2r : (Nat.ceil (1 / γ) : ℝ) ≤ 2 := by exact_mod_cast h2
    have hle_ceil : 1 / γ ≤ (Nat.ceil (1 / γ) : ℝ) := Nat.le_ceil _
    linarith
  set r := Nat.ceil (1 / γ) - 1
  have hr2 : 2 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hceil_eq : (Nat.ceil (1 / γ) : ℝ) = (r : ℝ) + 1 := by
    have : Nat.ceil (1 / γ) = r + 1 := by omega
    exact_mod_cast this
  have hr_lt_inv : (r : ℝ) < 1 / γ := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / γ)
    linarith
  have hinv_le_r1 : 1 / γ ≤ (r : ℝ) + 1 := by
    rw [← hceil_eq]
    exact Nat.le_ceil _
  refine ⟨hr2, ?_, ?_⟩
  · rw [lt_div_iff₀ hr_pos]
    have hmul := mul_lt_mul_of_pos_right hr_lt_inv hγ0
    rw [div_mul_cancel₀ _ hγ0.ne'] at hmul
    linarith
  · rw [div_lt_iff₀ hr_pos]
    have hmul := mul_le_mul_of_nonneg_right hinv_le_r1 hγ0.le
    rw [div_mul_cancel₀ _ hγ0.ne'] at hmul
    have hr_ge2r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    have hlt_r : (r : ℝ) + 1 < 2 * (r : ℝ) := by linarith
    have hmul2 := mul_lt_mul_of_pos_right hlt_r hγ0
    linarith

/-- Residue class `a_t = {v : Fin (ptrXLen b) | v.val % r = t.val}` of the `r`-way partition of
the `x`-variables. -/
def ptrPart (b r : Nat) (t : Fin r) : Finset (Fin (ptrXLen b)) :=
  Finset.univ.filter fun v : Fin (ptrXLen b) => v.val % r = t.val

/-- Every part `ptrPart b r t` has cardinality at least `ptrXLen b / r`. -/
theorem ptrPart_card_ge (b r : Nat) (t : Fin r) :
    ptrXLen b / r ≤ (ptrPart b r t).card := by
  let q := ptrXLen b / r
  let inj : Fin q → Fin (ptrXLen b) := fun k =>
    ⟨k.val * r + t.val, by
      have hkq : k.val + 1 ≤ q := k.isLt
      have h1 : k.val * r + t.val < (k.val + 1) * r := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (k.val + 1) * r ≤ q * r := Nat.mul_le_mul_right r hkq
      have h3 : q * r ≤ ptrXLen b := Nat.div_mul_le_self (ptrXLen b) r
      omega⟩
  have hinj : Function.Injective inj := by
    intro k₁ k₂ heq
    have hv : k₁.val * r + t.val = k₂.val * r + t.val := congrArg Fin.val heq
    have hrpos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
    have hmul : k₁.val * r = k₂.val * r := by omega
    ext
    exact Nat.eq_of_mul_eq_mul_right hrpos hmul
  have hsub : Finset.univ.image inj ⊆ ptrPart b r t := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨k, _, rfl⟩ := hv
    rw [ptrPart, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [inj]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
  calc q = (Finset.univ : Finset (Fin q)).card := by simp
    _ = (Finset.univ.image inj).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (ptrPart b r t).card := Finset.card_le_card hsub

/-- Two-part pigeonhole lemma (`Proposition 5`): for `r ≥ 2`, `b ≥ 1`, and any `b`-element subset
`S ⊆ Fin (ptrXLen b)`, there exist two distinct parts `t₁ ≠ t₂` in `Fin r` each intersecting `S`
in at most `⌊2b / r⌋` elements. -/
theorem exists_two_light_parts {b r : Nat} (_hb : 1 ≤ b) (hr : 2 ≤ r)
    (S : Finset (Fin (ptrXLen b))) (hS : S.card = b) :
    2 ≤ (Finset.univ.filter fun t : Fin r => (ptrPart b r t ∩ S).card ≤ 2 * b / r).card := by
  let light := Finset.univ.filter fun t : Fin r => (ptrPart b r t ∩ S).card ≤ 2 * b / r
  let heavy := Finset.univ.filter fun t : Fin r => ¬ ((ptrPart b r t ∩ S).card ≤ 2 * b / r)
  have hpart : light.card + heavy.card = r := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hsum_eq : (∑ t : Fin r, (ptrPart b r t ∩ S).card) = S.card := by
    have hbi : Finset.biUnion (Finset.univ : Finset (Fin r)) (fun t => ptrPart b r t ∩ S) = S := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, ptrPart,
        Finset.mem_filter]
      constructor
      · rintro ⟨_, ⟨_, hv⟩⟩; exact hv
      · intro hv
        exact ⟨⟨v.val % r, Nat.mod_lt _ (by omega)⟩, rfl, hv⟩
    symm
    conv_lhs => rw [← hbi]
    rw [Finset.card_biUnion]
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_inter, ptrPart, Finset.mem_filter] at hv₁ hv₂
    exact hne (Fin.ext (hv₁.1.2.symm.trans hv₂.1.2))
  have hheavy_lb : heavy.card * (2 * b / r + 1) ≤ b := by
    calc heavy.card * (2 * b / r + 1)
        = ∑ _t ∈ heavy, (2 * b / r + 1) := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ t ∈ heavy, (ptrPart b r t ∩ S).card := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hnt := (Finset.mem_filter.mp ht).2
          omega
      _ ≤ ∑ t : Fin r, (ptrPart b r t ∩ S).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = b := by rw [hsum_eq, hS]
  change 2 ≤ light.card
  by_contra hlt
  have hheavy_ge : r - 1 ≤ heavy.card := by omega
  have hstep1 : r * (2 * b / r + 1) > 2 * b := by
    have hdm := Nat.div_add_mod (2 * b) r
    have hmod : 2 * b % r < r := Nat.mod_lt _ (by omega)
    have : r * (2 * b / r + 1) = r * (2 * b / r) + r := by ring
    omega
  have hstep2 : 2 * (r - 1) ≥ r := by omega
  have hstep3 : 2 * (heavy.card * (2 * b / r + 1)) ≥ r * (2 * b / r + 1) := by
    calc 2 * (heavy.card * (2 * b / r + 1))
        = (2 * heavy.card) * (2 * b / r + 1) := by ring
      _ ≥ (2 * (r - 1)) * (2 * b / r + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hheavy_ge)
      _ ≥ r * (2 * b / r + 1) := Nat.mul_le_mul_right _ hstep2
  omega

/-- First canonical light part `i₀(y) : Fin r` for `Proposition 5`. -/
def prop5LightPart1 (b r : Nat) (hr : 2 ≤ r) (y : Fin (ptrYLen b) → Bool) : Fin r :=
  match decodePtrY b y with
  | none => ⟨0, by omega⟩
  | some ⟨seq, _⟩ =>
      let S := Finset.univ.image seq
      let light := Finset.univ.filter fun t : Fin r => (ptrPart b r t ∩ S).card ≤ 2 * b / r
      if h : light.Nonempty then light.min' h else ⟨0, by omega⟩

/-- Second canonical light part `j₀(y) : Fin r` distinct from `i₀(y)` for `Proposition 5`. -/
def prop5LightPart2 (b r : Nat) (hr : 2 ≤ r) (y : Fin (ptrYLen b) → Bool) : Fin r :=
  match decodePtrY b y with
  | none => ⟨1, by omega⟩
  | some ⟨seq, _⟩ =>
      let S := Finset.univ.image seq
      let light := Finset.univ.filter fun t : Fin r => (ptrPart b r t ∩ S).card ≤ 2 * b / r
      let p1 := prop5LightPart1 b r hr y
      let rest := light.erase p1
      if h : rest.Nonempty then rest.min' h else ⟨1, by omega⟩

/-- Specification of the two canonical light parts `i₀(y) ≠ j₀(y)` whenever
`decodePtrY b y = some ⟨seq, hinj⟩`. -/
theorem prop5LightParts_spec {b r : Nat} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {y : Fin (ptrYLen b) → Bool} {seq : Fin b → Fin (ptrXLen b)}
    {hinj : Function.Injective seq}
    (hdec : decodePtrY b y = some ⟨seq, hinj⟩) :
    let i₀ := prop5LightPart1 b r hr y
    let j₀ := prop5LightPart2 b r hr y
    let S := Finset.univ.image seq
    i₀ ≠ j₀ ∧
    (ptrPart b r i₀ ∩ S).card ≤ 2 * b / r ∧
    (ptrPart b r j₀ ∩ S).card ≤ 2 * b / r := by
  let S := Finset.univ.image seq
  have hScard : S.card = b := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let light := Finset.univ.filter fun t : Fin r => (ptrPart b r t ∩ S).card ≤ 2 * b / r
  have h2 : 2 ≤ light.card := exists_two_light_parts hb hr S hScard
  have hne1 : light.Nonempty := Finset.card_pos.mp (by omega)
  have hi₀_eq : prop5LightPart1 b r hr y = light.min' hne1 := by
    simp [prop5LightPart1, hdec, S, light, hne1]
  have hi₀_mem : prop5LightPart1 b r hr y ∈ light := by
    rw [hi₀_eq]; exact Finset.min'_mem light hne1
  let rest := light.erase (prop5LightPart1 b r hr y)
  have hrest_card : rest.card = light.card - 1 := Finset.card_erase_of_mem hi₀_mem
  have hne2 : rest.Nonempty := Finset.card_pos.mp (by omega)
  have hj₀_eq : prop5LightPart2 b r hr y = rest.min' hne2 := by
    simp [prop5LightPart2, hdec, S, light, rest, hne2]
  have hj₀_mem : prop5LightPart2 b r hr y ∈ rest := by
    rw [hj₀_eq]; exact Finset.min'_mem rest hne2
  have hj₀_ne : prop5LightPart2 b r hr y ≠ prop5LightPart1 b r hr y :=
    (Finset.mem_erase.mp hj₀_mem).1
  have hj₀_light : prop5LightPart2 b r hr y ∈ light :=
    (Finset.mem_erase.mp hj₀_mem).2
  exact ⟨hj₀_ne.symm, (Finset.mem_filter.mp hi₀_mem).2, (Finset.mem_filter.mp hj₀_light).2⟩

/-- Input coordinate set `(y, x \ a_t)` visible to a gate missing part `t : Fin r`. -/
def prop5ViewVars (b r : Nat) (t : Fin r) : Finset (Fin (ptrN b)) :=
  (Finset.univ.image fun u : Fin (ptrYLen b) =>
      (⟨ptrXLen b + u.val, Nat.add_lt_add_left u.isLt _⟩ : Fin (ptrN b))) ∪
  ((Finset.univ.filter fun v : Fin (ptrXLen b) => v.val % r ≠ t.val).image fun v =>
      (⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)⟩ : Fin (ptrN b)))

/-- Cardinality upper bound for `prop5ViewVars b r t`: at most `ptrN b - ptrXLen b / r`. -/
theorem prop5ViewVars_card_le (b r : Nat) (t : Fin r) :
    (prop5ViewVars b r t).card ≤ ptrN b - ptrXLen b / r := by
  let missing : Finset (Fin (ptrN b)) :=
    (ptrPart b r t).image fun v =>
      (⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)⟩ : Fin (ptrN b))
  have hdisj : Disjoint (prop5ViewVars b r t) missing := by
    rw [Finset.disjoint_left]
    intro z hz hzm
    simp only [missing, Finset.mem_image, ptrPart, Finset.mem_filter] at hzm
    obtain ⟨v, ⟨_, hmod⟩, rfl⟩ := hzm
    simp only [prop5ViewVars, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hz
    rcases hz with ⟨u, _, hu⟩ | ⟨v', ⟨_, hne⟩, hv'⟩
    · have : ptrXLen b + u.val = v.val := congrArg (fun x : Fin (ptrN b) => x.val) hu
      omega
    · have : v'.val = v.val := congrArg (fun x : Fin (ptrN b) => x.val) hv'
      exact hne (by rw [this, hmod])
  have hmiss_card : ptrXLen b / r ≤ missing.card := by
    have hinj : Function.Injective (fun v : Fin (ptrXLen b) =>
        (⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)⟩ : Fin (ptrN b))) := by
      intro v₁ v₂ h; ext; exact congrArg (fun x : Fin (ptrN b) => x.val) h
    rw [Finset.card_image_of_injective _ hinj]
    exact ptrPart_card_ge b r t
  have hunion : (prop5ViewVars b r t ∪ missing).card ≤ ptrN b := by
    calc (prop5ViewVars b r t ∪ missing).card
        ≤ (Finset.univ : Finset (Fin (ptrN b))).card := Finset.card_le_univ _
      _ = ptrN b := by simp
  rw [Finset.card_union_of_disjoint hdisj] at hunion
  omega

/-- Read `x_v` from `z` whenever `v.val % r ≠ t.val` (helper guaranteeing `prop5ViewVars` locality). -/
private def readXOutside (b r : Nat) (t : Fin r) (z : Fin (ptrN b) → Bool)
    (v : Fin (ptrXLen b)) : Bool :=
  if v.val % r ≠ t.val then
    z ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)⟩
  else
    false

private theorem readXOutside_congr {b r : Nat} {t : Fin r} {z z' : Fin (ptrN b) → Bool}
    (hz : ∀ w ∈ prop5ViewVars b r t, z w = z' w) (v : Fin (ptrXLen b)) :
    readXOutside b r t z v = readXOutside b r t z' v := by
  unfold readXOutside
  split_ifs with hne
  · apply hz
    unfold prop5ViewVars
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
  · rfl

private theorem ptrSplitY_congr_viewVars {b r : Nat} {t : Fin r} {z z' : Fin (ptrN b) → Bool}
    (hz : ∀ w ∈ prop5ViewVars b r t, z w = z' w) :
    ptrSplitY z = ptrSplitY z' := by
  funext u
  apply hz
  unfold prop5ViewVars
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)

/-- Sorted list of elements of `ptrPart b r t ∩ Finset.univ.image seq`. -/
private def missingList (b r : Nat) (t : Fin r) (seq : Fin b → Fin (ptrXLen b)) :
    List (Fin (ptrXLen b)) :=
  (ptrPart b r t ∩ Finset.univ.image seq).sort (· ≤ ·)

/-- Compute the `m`-th advice bit for target part `pSel` using view `viewPart` (valid whenever
`pSel ≠ viewPart`). -/
private def prop5AdviceBit (b r : Nat) (hr : 2 ≤ r) (useFirst : Bool) (expectZero : Bool)
    (m : Nat) (z : Fin (ptrN b) → Bool) : Bool :=
  let y := ptrSplitY z
  let viewPart : Fin r := if expectZero then ⟨1, by omega⟩ else ⟨0, by omega⟩
  match decodePtrY b y with
  | none => false
  | some ⟨seq, _⟩ =>
      let pSel := if useFirst then prop5LightPart1 b r hr y else prop5LightPart2 b r hr y
      if (pSel.val == 0) == expectZero then
        let L := missingList b r pSel seq
        match L[m]? with
        | none => false
        | some v => readXOutside b r viewPart z v
      else
        false

private theorem prop5AdviceBit_dependsOnly (b r : Nat) (hr : 2 ≤ r) (useFirst expectZero : Bool)
    (m : Nat) (z z' : Fin (ptrN b) → Bool)
    (hz : ∀ w ∈ prop5ViewVars b r (if expectZero then ⟨1, by omega⟩ else ⟨0, by omega⟩),
      z w = z' w) :
    prop5AdviceBit b r hr useFirst expectZero m z =
      prop5AdviceBit b r hr useFirst expectZero m z' := by
  unfold prop5AdviceBit
  have hy := ptrSplitY_congr_viewVars hz
  dsimp only
  rw [hy]
  cases decodePtrY b (ptrSplitY z') with
  | none => rfl
  | some s =>
      dsimp only
      set pSel := if useFirst then prop5LightPart1 b r hr (ptrSplitY z')
        else prop5LightPart2 b r hr (ptrSplitY z')
      by_cases hcond : ((pSel.val == 0) == expectZero) = true
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        set L := missingList b r pSel s.1
        cases L[m]? with
        | none => rfl
        | some v => exact readXOutside_congr hz v
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

/-- Look up the `m`-th bit of `missingList b r pSel seq` from the `4 * q` advice wire values `g`. -/
private def lookupAdvice {q idx : Nat} (hq : 4 * q ≤ idx) (useFirst : Bool) (pIsZero : Bool)
    (m : Nat) (hm : m < q) (g : Fin idx → Bool) : Bool :=
  let base := (if useFirst then 0 else 2 * q) + (if pIsZero then q else 0)
  g ⟨base + m, by
    change (if useFirst then 0 else 2 * q) + (if pIsZero then q else 0) + m < idx
    cases useFirst <;> cases pIsZero <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩

/-- Helper for `prop5BranchFn` parameterized by explicit `y` to keep locality rewrites clean. -/
private def prop5BranchFnAux (b r : Nat) (hr : 2 ≤ r) (t : Fin r) (y : Fin (ptrYLen b) → Bool)
    (z : Fin (ptrN b) → Bool) (g : Fin (4 * (2 * b / r) + t.val) → Bool) : Bool :=
  let q := 2 * b / r
  match decodePtrY b y with
  | none => false
  | some ⟨seq, hinj⟩ =>
      let i₀ := prop5LightPart1 b r hr y
      let j₀ := prop5LightPart2 b r hr y
      if t = i₀ then
        let L := missingList b r i₀ seq
        let xS : Fin b → Bool := fun k =>
          let v := seq k
          if v.val % r ≠ t.val then readXOutside b r t z v
          else
            let pos := L.idxOf v
            if hpos : pos < q then
              lookupAdvice (by omega) true (i₀.val == 0) pos hpos g
            else false
        let vstar := ptrTargetCoord seq hinj xS
        if vstar.val % r ≠ t.val then readXOutside b r t z vstar else false
      else if t = j₀ then
        let L := missingList b r j₀ seq
        let xS : Fin b → Bool := fun k =>
          let v := seq k
          if v.val % r ≠ t.val then readXOutside b r t z v
          else
            let pos := L.idxOf v
            if hpos : pos < q then
              lookupAdvice (by omega) false (j₀.val == 0) pos hpos g
            else false
        let vstar := ptrTargetCoord seq hinj xS
        if vstar.val % r = i₀.val then readXOutside b r t z vstar else false
      else
        false

/-- Evaluate branch gate `h_t` using only `(y, x \ a_t)` and the `4 * q` advice wires. -/
private def prop5BranchFn (b r : Nat) (hr : 2 ≤ r) (t : Fin r) (z : Fin (ptrN b) → Bool)
    (g : Fin (4 * (2 * b / r) + t.val) → Bool) : Bool :=
  prop5BranchFnAux b r hr t (ptrSplitY z) z g

private theorem prop5BranchFn_dependsOnly (b r : Nat) (hr : 2 ≤ r) (t : Fin r)
    (z z' : Fin (ptrN b) → Bool)
    (g g' : Fin (4 * (2 * b / r) + t.val) → Bool)
    (hz : ∀ w ∈ prop5ViewVars b r t, z w = z' w)
    (hg : ∀ j ∈ (Finset.univ.filter fun j : Fin (4 * (2 * b / r) + t.val) =>
        j.val < 4 * (2 * b / r)), g j = g' j) :
    prop5BranchFn b r hr t z g = prop5BranchFn b r hr t z' g' := by
  have hy := ptrSplitY_congr_viewVars hz
  have hlook : ∀ (uf pz : Bool) (m : Nat) (hm : m < 2 * b / r),
      lookupAdvice (by omega : 4 * (2 * b / r) ≤ 4 * (2 * b / r) + t.val) uf pz m hm g =
      lookupAdvice (by omega : 4 * (2 * b / r) ≤ 4 * (2 * b / r) + t.val) uf pz m hm g' := by
    intro uf pz m hm
    unfold lookupAdvice
    apply hg
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change (if uf then 0 else 2 * (2 * b / r)) + (if pz then 2 * b / r else 0) + m < 4 * (2 * b / r)
    cases uf <;> cases pz <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  unfold prop5BranchFn
  rw [hy]
  unfold prop5BranchFnAux
  cases decodePtrY b (ptrSplitY z') with
  | none => rfl
  | some s =>
      rcases s with ⟨seq, hinj⟩
      dsimp only
      by_cases ht1 : t = prop5LightPart1 b r hr (ptrSplitY z')
      · subst ht1
        simp only [↓reduceIte]
        have hxS : (fun k : Fin b =>
            let v := seq k
            if v.val % r ≠ (prop5LightPart1 b r hr (ptrSplitY z')).val then
              readXOutside b r (prop5LightPart1 b r hr (ptrSplitY z')) z v
            else
              let pos := (missingList b r (prop5LightPart1 b r hr (ptrSplitY z')) seq).idxOf v
              if hpos : pos < 2 * b / r then
                lookupAdvice (by omega) true ((prop5LightPart1 b r hr (ptrSplitY z')).val == 0)
                  pos hpos g
              else false) =
            (fun k : Fin b =>
            let v := seq k
            if v.val % r ≠ (prop5LightPart1 b r hr (ptrSplitY z')).val then
              readXOutside b r (prop5LightPart1 b r hr (ptrSplitY z')) z' v
            else
              let pos := (missingList b r (prop5LightPart1 b r hr (ptrSplitY z')) seq).idxOf v
              if hpos : pos < 2 * b / r then
                lookupAdvice (by omega) true ((prop5LightPart1 b r hr (ptrSplitY z')).val == 0)
                  pos hpos g'
              else false) := by
          funext k
          dsimp only
          by_cases hne : (seq k).val % r ≠ (prop5LightPart1 b r hr (ptrSplitY z')).val
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hne), ite_eq_left_of_eq_true _ _ (eq_true hne)]
            exact readXOutside_congr hz (seq k)
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hne), ite_eq_right_of_eq_false _ _ (eq_false hne)]
            by_cases hpos : (missingList b r (prop5LightPart1 b r hr (ptrSplitY z')) seq).idxOf (seq k) <
                2 * b / r
            · simp only [hpos, ↓reduceDIte]
              exact hlook true _ _ hpos
            · simp only [hpos, ↓reduceDIte]
        rw [hxS]
        split_ifs
        · exact readXOutside_congr hz _
        · rfl
      · simp only [ht1, ↓reduceIte]
        by_cases ht2 : t = prop5LightPart2 b r hr (ptrSplitY z')
        · subst ht2
          simp only [↓reduceIte]
          have hxS : (fun k : Fin b =>
              let v := seq k
              if v.val % r ≠ (prop5LightPart2 b r hr (ptrSplitY z')).val then
                readXOutside b r (prop5LightPart2 b r hr (ptrSplitY z')) z v
              else
                let pos := (missingList b r (prop5LightPart2 b r hr (ptrSplitY z')) seq).idxOf v
                if hpos : pos < 2 * b / r then
                  lookupAdvice (by omega) false ((prop5LightPart2 b r hr (ptrSplitY z')).val == 0)
                    pos hpos g
                else false) =
              (fun k : Fin b =>
              let v := seq k
              if v.val % r ≠ (prop5LightPart2 b r hr (ptrSplitY z')).val then
                readXOutside b r (prop5LightPart2 b r hr (ptrSplitY z')) z' v
              else
                let pos := (missingList b r (prop5LightPart2 b r hr (ptrSplitY z')) seq).idxOf v
                if hpos : pos < 2 * b / r then
                  lookupAdvice (by omega) false ((prop5LightPart2 b r hr (ptrSplitY z')).val == 0)
                    pos hpos g'
                else false) := by
            funext k
            dsimp only
            by_cases hne : (seq k).val % r ≠ (prop5LightPart2 b r hr (ptrSplitY z')).val
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hne), ite_eq_left_of_eq_true _ _ (eq_true hne)]
              exact readXOutside_congr hz (seq k)
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hne),
                ite_eq_right_of_eq_false _ _ (eq_false hne)]
              by_cases hpos : (missingList b r (prop5LightPart2 b r hr (ptrSplitY z')) seq).idxOf (seq k) <
                  2 * b / r
              · simp only [hpos, ↓reduceDIte]
                exact hlook false _ _ hpos
              · simp only [hpos, ↓reduceDIte]
          rw [hxS]
          split_ifs
          · exact readXOutside_congr hz _
          · rfl
        · simp only [ht2, ↓reduceIte]

/-- Constructive `Proposition 5` circuit for `ptrFn b` using `r`-way partition (`r ≥ 2`),
`4 * (2 * b / r)` advice gates, `r` branch gates, and `1` output `OR` gate. -/
def prop5Circuit (b r : Nat) (hr : 2 ≤ r) : MedFanInCircuit (ptrN b) :=
  let q := 2 * b / r
  { size := 4 * q + r + 1
    gates := fun i =>
      if h1 : i.val < q then
        { inputVars := prop5ViewVars b r ⟨0, by omega⟩
          gateDeps := ∅
          fn := fun z _ => prop5AdviceBit b r hr true false i.val z
          dependsOnly := fun z z' _ _ hz _ =>
            prop5AdviceBit_dependsOnly b r hr true false i.val z z' hz }
      else if h2 : i.val < 2 * q then
        { inputVars := prop5ViewVars b r ⟨1, by omega⟩
          gateDeps := ∅
          fn := fun z _ => prop5AdviceBit b r hr true true (i.val - q) z
          dependsOnly := fun z z' _ _ hz _ =>
            prop5AdviceBit_dependsOnly b r hr true true (i.val - q) z z' hz }
      else if h3 : i.val < 3 * q then
        { inputVars := prop5ViewVars b r ⟨0, by omega⟩
          gateDeps := ∅
          fn := fun z _ => prop5AdviceBit b r hr false false (i.val - 2 * q) z
          dependsOnly := fun z z' _ _ hz _ =>
            prop5AdviceBit_dependsOnly b r hr false false (i.val - 2 * q) z z' hz }
      else if h4 : i.val < 4 * q then
        { inputVars := prop5ViewVars b r ⟨1, by omega⟩
          gateDeps := ∅
          fn := fun z _ => prop5AdviceBit b r hr false true (i.val - 3 * q) z
          dependsOnly := fun z z' _ _ hz _ =>
            prop5AdviceBit_dependsOnly b r hr false true (i.val - 3 * q) z z' hz }
      else if h5 : i.val < 4 * q + r then
        let t : Fin r := ⟨i.val - 4 * q, by omega⟩
        { inputVars := prop5ViewVars b r t
          gateDeps := Finset.univ.filter fun j : Fin i.val => j.val < 4 * q
          fn := fun z g =>
            prop5BranchFn b r hr t z (fun j => g ⟨j.val, by dsimp only [t, q] at j ⊢; omega⟩)
          dependsOnly := fun z z' g g' hz hg => by
            apply prop5BranchFn_dependsOnly b r hr t z z' _ _ hz
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact hg ⟨j.val, by dsimp only [t, q] at j ⊢; omega⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) }
      else
        { inputVars := ∅
          gateDeps := Finset.univ.filter fun j : Fin i.val => 4 * q ≤ j.val
          fn := fun _ g =>
            decide (∃ t : Fin r, g ⟨4 * q + t.val, by omega⟩ = true)
          dependsOnly := fun _ _ g g' _ hg => by
            congr 1; apply propext
            constructor
            · rintro ⟨t, ht⟩
              refine ⟨t, ?_⟩
              have hmem : (⟨4 * q + t.val, by omega⟩ : Fin i.val) ∈
                  Finset.univ.filter (fun j : Fin i.val => 4 * q ≤ j.val) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
              rw [← hg ⟨4 * q + t.val, by omega⟩ hmem]
              exact ht
            · rintro ⟨t, ht⟩
              refine ⟨t, ?_⟩
              have hmem : (⟨4 * q + t.val, by omega⟩ : Fin i.val) ∈
                  Finset.univ.filter (fun j : Fin i.val => 4 * q ≤ j.val) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
              rw [hg ⟨4 * q + t.val, by omega⟩ hmem]
              exact ht }
    out := .inr ⟨4 * q + r, by omega⟩ }

/-- Every gate in `prop5Circuit b r hr` has total fan-in at most
`max (ptrN b - ptrXLen b / r + 4 * (2 * b / r)) r`. -/
theorem prop5Circuit_hasFanIn (b r : Nat) (hr : 2 ≤ r) :
    (prop5Circuit b r hr).HasFanIn (max (ptrN b - ptrXLen b / r + 4 * (2 * b / r)) r) := by
  let q := 2 * b / r
  intro i
  dsimp only [prop5Circuit]
  split_ifs with h1 h2 h3 h4 h5
  · have hv := prop5ViewVars_card_le b r ⟨0, by omega⟩
    simp only [Finset.card_empty, Nat.add_zero]
    exact Nat.le_trans hv (Nat.le_trans (Nat.le_add_right _ _) (le_max_left _ _))
  · have hv := prop5ViewVars_card_le b r ⟨1, by omega⟩
    simp only [Finset.card_empty, Nat.add_zero]
    exact Nat.le_trans hv (Nat.le_trans (Nat.le_add_right _ _) (le_max_left _ _))
  · have hv := prop5ViewVars_card_le b r ⟨0, by omega⟩
    simp only [Finset.card_empty, Nat.add_zero]
    exact Nat.le_trans hv (Nat.le_trans (Nat.le_add_right _ _) (le_max_left _ _))
  · have hv := prop5ViewVars_card_le b r ⟨1, by omega⟩
    simp only [Finset.card_empty, Nat.add_zero]
    exact Nat.le_trans hv (Nat.le_trans (Nat.le_add_right _ _) (le_max_left _ _))
  · have hv := prop5ViewVars_card_le b r ⟨i.val - 4 * q, by omega⟩
    have hd : (Finset.univ.filter fun j : Fin i.val => j.val < 4 * q).card ≤ 4 * q := by
      have hsub : (Finset.univ.filter fun j : Fin i.val => j.val < 4 * q) ⊆
          (Finset.univ : Finset (Fin (4 * q))).image (fun j => ⟨j.val, by omega⟩) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, rfl⟩
      calc (Finset.univ.filter fun j : Fin i.val => j.val < 4 * q).card
          ≤ ((Finset.univ : Finset (Fin (4 * q))).image
              (fun j : Fin (4 * q) => (⟨j.val, by omega⟩ : Fin i.val))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin (4 * q))).card := Finset.card_image_le
        _ = 4 * q := by simp
    exact Nat.le_trans (Nat.add_le_add hv hd) (le_max_left _ _)
  · have hd : (Finset.univ.filter fun j : Fin i.val => 4 * q ≤ j.val).card ≤ r := by
      have hi_eq : i.val = 4 * q + r := by omega
      have hsub : (Finset.univ.filter fun j : Fin i.val => 4 * q ≤ j.val) ⊆
          (Finset.univ : Finset (Fin r)).image (fun t => ⟨4 * q + t.val, by omega⟩) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine Finset.mem_image.mpr ⟨⟨j.val - 4 * q, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp only; omega
      calc (Finset.univ.filter fun j : Fin i.val => 4 * q ≤ j.val).card
          ≤ ((Finset.univ : Finset (Fin r)).image
              (fun t : Fin r => (⟨4 * q + t.val, by omega⟩ : Fin i.val))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
        _ = r := by simp
    simp only [Finset.card_empty, Nat.zero_add]
    exact Nat.le_trans hd (le_max_right _ _)

/-- Exact functional correctness of `prop5Circuit b r hr`: computes `ptrFn b` on every input `z`
whenever `1 ≤ b` and `2 ≤ r`. -/
theorem prop5Circuit_eval {b r : Nat} (hb : 1 ≤ b) (hr : 2 ≤ r) (z : Fin (ptrN b) → Bool) :
    (prop5Circuit b r hr).eval z = ptrFn b z := by
  let q := 2 * b / r
  let C := prop5Circuit b r hr
  have hadv1 : ∀ (m : Nat) (hm : m < q),
      C.evalGate z ⟨m, by dsimp [C, prop5Circuit]; omega⟩ =
        prop5AdviceBit b r hr true false m z := by
    intro m hm
    rw [MedFanInCircuit.evalGate_eq]
    simp [C, prop5Circuit, q, hm]
  have hadv2 : ∀ (m : Nat) (hm : m < q),
      C.evalGate z ⟨q + m, by dsimp [C, prop5Circuit]; omega⟩ =
        prop5AdviceBit b r hr true true m z := by
    intro m hm
    rw [MedFanInCircuit.evalGate_eq]
    have hnot1 : ¬ (q + m < q) := by omega
    have h2 : q + m < 2 * q := by omega
    have hsub : q + m - q = m := by omega
    simp [C, prop5Circuit, q, hnot1, h2, hsub]
  have hadv3 : ∀ (m : Nat) (hm : m < q),
      C.evalGate z ⟨2 * q + m, by dsimp [C, prop5Circuit]; omega⟩ =
        prop5AdviceBit b r hr false false m z := by
    intro m hm
    rw [MedFanInCircuit.evalGate_eq]
    have hnot1 : ¬ (2 * q + m < q) := by omega
    have hnot2 : ¬ (2 * q + m < 2 * q) := by omega
    have h3 : 2 * q + m < 3 * q := by omega
    have hsub : 2 * q + m - 2 * q = m := by omega
    simp [C, prop5Circuit, q, hnot1, hnot2, h3, hsub]
  have hadv4 : ∀ (m : Nat) (hm : m < q),
      C.evalGate z ⟨3 * q + m, by dsimp [C, prop5Circuit]; omega⟩ =
        prop5AdviceBit b r hr false true m z := by
    intro m hm
    rw [MedFanInCircuit.evalGate_eq]
    have hnot1 : ¬ (3 * q + m < q) := by omega
    have hnot2 : ¬ (3 * q + m < 2 * q) := by omega
    have hnot3 : ¬ (3 * q + m < 3 * q) := by omega
    have h4 : 3 * q + m < 4 * q := by omega
    have hsub : 3 * q + m - 3 * q = m := by omega
    simp [C, prop5Circuit, q, hnot1, hnot2, hnot3, h4, hsub]
  have hbranch : ∀ t : Fin r,
      C.evalGate z ⟨4 * q + t.val, by dsimp [C, prop5Circuit]; omega⟩ =
        prop5BranchFn b r hr t z
          (fun j => C.evalGate z ⟨j.val, by dsimp [C, prop5Circuit]; omega⟩) := by
    intro t
    rw [MedFanInCircuit.evalGate_eq]
    have h1 : ¬ (4 * q + t.val < q) := by omega
    have h2 : ¬ (4 * q + t.val < 2 * q) := by omega
    have h3 : ¬ (4 * q + t.val < 3 * q) := by omega
    have h4 : ¬ (4 * q + t.val < 4 * q) := by omega
    have h5 : 4 * q + t.val < 4 * q + r := by omega
    have hgate : (C.gates ⟨4 * q + t.val, by dsimp [C, prop5Circuit]; omega⟩).fn =
        fun z' g => prop5BranchFn b r hr ⟨4 * q + t.val - 4 * q, by omega⟩ z'
          (fun j => g ⟨j.val, by
            have hj := j.isLt
            have hsub : (⟨4 * q + t.val - 4 * q, by omega⟩ : Fin r).val = t.val := by simp
            dsimp only [q] at hj ⊢
            omega⟩) := by
      dsimp only [C, prop5Circuit]
      split_ifs <;> try omega
      rfl
    rw [hgate]
    dsimp only
    have hcongr : ∀ (t₁ t₂ : Fin r) (ht : t₁ = t₂)
        (g₁ : Fin (4 * q + t₁.val) → Bool) (g₂ : Fin (4 * q + t₂.val) → Bool),
        (∀ (m : Nat) (h1 : m < 4 * q + t₁.val) (h2 : m < 4 * q + t₂.val),
          g₁ ⟨m, h1⟩ = g₂ ⟨m, h2⟩) →
        prop5BranchFn b r hr t₁ z g₁ = prop5BranchFn b r hr t₂ z g₂ := by
      intro t₁ t₂ ht g₁ g₂ hg
      subst ht
      congr 1
      funext j
      exact hg j.val j.isLt j.isLt
    exact hcongr ⟨4 * q + t.val - 4 * q, by omega⟩ t (by ext; simp) _ _ (fun _ _ _ => rfl)
  have hout : C.eval z =
      decide (∃ t : Fin r,
        C.evalGate z ⟨4 * q + t.val, by dsimp [C, prop5Circuit]; omega⟩ = true) := by
    change C.evalGate z ⟨4 * q + r, by dsimp [C, prop5Circuit]; omega⟩ = _
    rw [MedFanInCircuit.evalGate_eq]
    have hgate : (C.gates ⟨4 * q + r, by dsimp [C, prop5Circuit]; omega⟩).fn =
        fun _ g => decide (∃ t : Fin r, g ⟨4 * q + t.val, by simp only; omega⟩ = true) := by
      dsimp only [C, prop5Circuit]
      split_ifs <;> try omega
      rfl
    rw [hgate]
  rw [hout]
  unfold ptrFn
  dsimp only
  cases hdec : decodePtrY b (ptrSplitY z) with
  | none =>
      simp only [decide_eq_false_iff_not, not_exists]
      intro t
      rw [hbranch t]
      unfold prop5BranchFn prop5BranchFnAux
      rw [hdec]
      simp
  | some s =>
      rcases s with ⟨seq, hinj⟩
      dsimp only
      obtain ⟨hne_ij, hcard_i, hcard_j⟩ := prop5LightParts_spec hb hr hdec
      set i₀ := prop5LightPart1 b r hr (ptrSplitY z)
      set j₀ := prop5LightPart2 b r hr (ptrSplitY z)
      have hreconstruct : ∀ (useFirst : Bool) (t : Fin r),
          t = (if useFirst then i₀ else j₀) →
          (ptrPart b r t ∩ Finset.univ.image seq).card ≤ q →
          ∀ k : Fin b,
            (if (seq k).val % r ≠ t.val then readXOutside b r t z (seq k)
             else if hpos : (missingList b r t seq).idxOf (seq k) < q then
               lookupAdvice (by omega : 4 * q ≤ 4 * q + t.val) useFirst (t.val == 0)
                 ((missingList b r t seq).idxOf (seq k)) hpos
                 (fun j => C.evalGate z ⟨j.val, by dsimp [C, prop5Circuit]; omega⟩)
             else false) = ptrSplitX z (seq k) := by
        intro useFirst t ht hcard k
        by_cases hmod : (seq k).val % r ≠ t.val
        · simp [hmod, readXOutside, ptrSplitX]
        · push Not at hmod
          simp only [hmod, ne_eq, not_true_eq_false, ↓reduceIte]
          have hmem_set : seq k ∈ ptrPart b r t ∩ Finset.univ.image seq := by
            refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod⟩
          set L := missingList b r t seq
          have hmem_list : seq k ∈ L := by
            dsimp only [L, missingList]
            exact (Finset.mem_sort (· ≤ ·)).mpr hmem_set
          have hlen : L.length ≤ q := by
            dsimp only [L, missingList]
            rw [Finset.length_sort]
            exact hcard
          set pos := L.idxOf (seq k)
          have hpos_lt_len : pos < L.length :=
            List.idxOf_lt_length_iff.mpr hmem_list
          have hpos_lt_q : pos < q := Nat.lt_of_lt_of_le hpos_lt_len hlen
          have hget : L[pos]? = some (seq k) := by
            rw [List.getElem?_eq_getElem hpos_lt_len, List.getElem_idxOf]
          simp only [show (missingList b r t seq).idxOf (seq k) = pos from rfl, hpos_lt_q, ↓reduceDIte]
          unfold lookupAdvice
          by_cases hzero : t.val = 0
          · have hbeq : (t.val == 0) = true := beq_iff_eq.mpr hzero
            have hne1 : (seq k).val % r ≠ 1 := by omega
            cases useFirst with
            | true =>
                simp only [↓reduceIte, hbeq, Nat.zero_add] at ht ⊢
                rw [hadv2 pos hpos_lt_q]
                unfold prop5AdviceBit
                dsimp only
                rw [hdec]
                have ht' : prop5LightPart1 b r hr (ptrSplitY z) = t := ht.symm
                simp only [↓reduceIte, ht', hbeq, beq_self_eq_true,
                  show missingList b r t seq = L from rfl, hget]
                simp [readXOutside, hne1, ptrSplitX]
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, hbeq] at ht ⊢
                have hidx : 2 * q + q + pos = 3 * q + pos := by omega
                have hfin : (⟨2 * q + q + pos, by dsimp [C, prop5Circuit]; omega⟩ : Fin C.size) =
                    ⟨3 * q + pos, by dsimp [C, prop5Circuit]; omega⟩ := by ext; exact hidx
                rw [hfin, hadv4 pos hpos_lt_q]
                unfold prop5AdviceBit
                dsimp only
                rw [hdec]
                have ht' : prop5LightPart2 b r hr (ptrSplitY z) = t := ht.symm
                simp only [Bool.false_eq_true, ↓reduceIte, ht', hbeq, beq_self_eq_true,
                  show missingList b r t seq = L from rfl, hget]
                simp [readXOutside, hne1, ptrSplitX]
          · have hbeq : (t.val == 0) = false := beq_false_of_ne hzero
            have hne0 : (seq k).val % r ≠ 0 := by omega
            cases useFirst with
            | true =>
                simp only [↓reduceIte, hbeq, Bool.false_eq_true, Nat.add_zero, Nat.zero_add] at ht ⊢
                rw [hadv1 pos hpos_lt_q]
                unfold prop5AdviceBit
                dsimp only
                rw [hdec]
                have ht' : prop5LightPart1 b r hr (ptrSplitY z) = t := ht.symm
                simp only [↓reduceIte, ht', hbeq, beq_self_eq_true,
                  show missingList b r t seq = L from rfl, hget]
                simp [readXOutside, hne0, ptrSplitX]
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Nat.add_zero] at ht ⊢
                rw [hadv3 pos hpos_lt_q]
                unfold prop5AdviceBit
                dsimp only
                rw [hdec]
                have ht' : prop5LightPart2 b r hr (ptrSplitY z) = t := ht.symm
                simp only [Bool.false_eq_true, ↓reduceIte, ht', hbeq, beq_self_eq_true,
                  show missingList b r t seq = L from rfl, hget]
                simp [readXOutside, hne0, ptrSplitX]
      let vstar := ptrTargetCoord seq hinj (fun k => ptrSplitX z (seq k))
      have hbi0 : C.evalGate z ⟨4 * q + i₀.val, by dsimp [C, prop5Circuit]; omega⟩ =
          if vstar.val % r ≠ i₀.val then ptrSplitX z vstar else false := by
        rw [hbranch i₀]
        unfold prop5BranchFn prop5BranchFnAux
        rw [hdec]
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        have hxS : (fun k : Fin b =>
            if (seq k).val % r ≠ i₀.val then readXOutside b r i₀ z (seq k)
            else if hpos : (missingList b r i₀ seq).idxOf (seq k) < q then
              lookupAdvice (by omega : 4 * q ≤ 4 * q + i₀.val) true (i₀.val == 0)
                ((missingList b r i₀ seq).idxOf (seq k)) hpos
                (fun j => C.evalGate z ⟨j.val, by dsimp [C, prop5Circuit]; omega⟩)
            else false) = fun k => ptrSplitX z (seq k) :=
          funext (hreconstruct true i₀ rfl hcard_i)
        rw [hxS]
        change (if vstar.val % r ≠ i₀.val then readXOutside b r i₀ z vstar else false) =
          if vstar.val % r ≠ i₀.val then ptrSplitX z vstar else false
        by_cases hv : vstar.val % r ≠ i₀.val
        · simp [hv, readXOutside, ptrSplitX]
        · simp [hv]
      have hbj0 : C.evalGate z ⟨4 * q + j₀.val, by dsimp [C, prop5Circuit]; omega⟩ =
          if vstar.val % r = i₀.val then ptrSplitX z vstar else false := by
        rw [hbranch j₀]
        unfold prop5BranchFn prop5BranchFnAux
        rw [hdec]
        dsimp only
        have hji : j₀ ≠ i₀ := hne_ij.symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hji), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        have hxS : (fun k : Fin b =>
            if (seq k).val % r ≠ j₀.val then readXOutside b r j₀ z (seq k)
            else if hpos : (missingList b r j₀ seq).idxOf (seq k) < q then
              lookupAdvice (by omega : 4 * q ≤ 4 * q + j₀.val) false (j₀.val == 0)
                ((missingList b r j₀ seq).idxOf (seq k)) hpos
                (fun j => C.evalGate z ⟨j.val, by dsimp [C, prop5Circuit]; omega⟩)
            else false) = fun k => ptrSplitX z (seq k) :=
          funext (hreconstruct false j₀ rfl hcard_j)
        rw [hxS]
        change (if vstar.val % r = i₀.val then readXOutside b r j₀ z vstar else false) =
          if vstar.val % r = i₀.val then ptrSplitX z vstar else false
        by_cases hv : vstar.val % r = i₀.val
        · have hvj : vstar.val % r ≠ j₀.val := fun heq =>
            hne_ij (Fin.ext (hv.symm.trans heq))
          have hne_val : i₀.val ≠ j₀.val := fun h => hne_ij (Fin.ext h)
          simp [hv, readXOutside, hvj, hne_val, ptrSplitX]
        · simp [hv]
      have hboth : ∀ t : Fin r, t ≠ i₀ → t ≠ j₀ →
          C.evalGate z ⟨4 * q + t.val, by dsimp [C, prop5Circuit]; omega⟩ = false := by
        intro t h1 h2
        rw [hbranch t]
        unfold prop5BranchFn prop5BranchFnAux
        rw [hdec]
        dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨t, ht⟩
        by_cases hti : t = i₀
        · subst hti; rw [hbi0] at ht
          split_ifs at ht with hv
          exact ht
        · by_cases htj : t = j₀
          · subst htj; rw [hbj0] at ht
            split_ifs at ht with hv
            exact ht
          · rw [hboth t hti htj] at ht; cases ht
      · intro hp
        by_cases hv : vstar.val % r = i₀.val
        · refine ⟨j₀, ?_⟩
          rw [hbj0]
          simp only [hv, ↓reduceIte]
          exact hp
        · refine ⟨i₀, ?_⟩
          rw [hbi0]
          simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte]
          exact hp

/-- **`Proposition 5` (Non-Asymptotic Constructive Upper Bound, HR '15 §3.2.1, p. 386–387):**
For every `0 < γ < 1 / 2`, setting `r = ⌈1 / γ⌉ - 1`, whenever `b ≥ 1` is large enough that
`γ · ptrN b + 4 · ⌊2b / r⌋ ≤ ⌊ptrXLen b / r⌋` and `r ≤ (1 - γ) · ptrN b`, the pointer function
`ptrFn b` has a fan-in-`⌊(1 - γ) · ptrN b⌋` circuit of size `4 · ⌊2b / r⌋ + r + 1`. -/
theorem hr15_prop5_ptr_circuit_ub {γ : ℝ} (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2) {b : Nat}
    (hb : 1 ≤ b)
    (hfan1 : γ * (ptrN b : ℝ) + (4 * (2 * b / prop5PartCount γ) : Nat) ≤
      (ptrXLen b / prop5PartCount γ : Nat))
    (hfan2 : (prop5PartCount γ : ℝ) ≤ (1 - γ) * (ptrN b : ℝ)) :
    HasMedFanInSize (ptrFn b) (Nat.floor ((1 - γ) * (ptrN b : ℝ)))
      (4 * (2 * b / prop5PartCount γ) + prop5PartCount γ + 1) := by
  obtain ⟨hr2, _, _⟩ := prop5_partition_param_bounds hγ0 hγhalf
  set r := prop5PartCount γ
  refine ⟨prop5Circuit b r hr2, ?_, le_rfl, prop5Circuit_eval hb hr2⟩
  apply MedFanInCircuit.hasFanIn_mono (prop5Circuit_hasFanIn b r hr2)
  apply Nat.le_floor
  rw [Nat.cast_max]
  apply max_le
  · have hle_sub : ptrXLen b / r ≤ ptrN b :=
      Nat.le_trans (Nat.div_le_self _ _) (Nat.le_add_right _ _)
    rw [Nat.cast_add, Nat.cast_sub hle_sub]
    linarith
  · exact hfan2

/-- Exponential growth helper: `2 ^ b` eventually dominates `A * (b ^ 2 + b + 1)` for any real `A`. -/
private theorem exists_pow_two_dominates_quad (A : ℝ) :
    ∃ B : Nat, 1 ≤ B ∧ ∀ b : Nat, B ≤ b →
      A * ((b : ℝ) ^ 2 + (b : ℝ) + 1) ≤ (2 : ℝ) ^ b := by
  have hcube : ∀ t : Nat, 10 ≤ t → t ^ 3 ≤ 2 ^ t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
        by_cases ht10 : t < 10
        · have : t = 9 := by omega
          subst this; norm_num
        · have ih' := ih (by omega)
          have hstep : (t + 1) ^ 3 ≤ 2 * t ^ 3 := by
            have ht4 : 10 ≤ t := by omega
            nlinarith [sq_nonneg t]
          calc (t + 1) ^ 3
              ≤ 2 * t ^ 3 := hstep
            _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 ih'
            _ = 2 ^ (t + 1) := by ring
  let M : Nat := Nat.ceil (max A 1)
  have hM_ge : A ≤ (M : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
  let B := max 10 (3 * M)
  refine ⟨B, by omega, fun b hb => ?_⟩
  have hb10 : 10 ≤ b := le_trans (le_max_left _ _) hb
  have hbM : 3 * M ≤ b := le_trans (le_max_right _ _) hb
  have hnat : M * (b ^ 2 + b + 1) ≤ 2 ^ b := by
    have hq : b ^ 2 + b + 1 ≤ 3 * b ^ 2 := by nlinarith
    calc M * (b ^ 2 + b + 1)
        ≤ M * (3 * b ^ 2) := Nat.mul_le_mul_left M hq
      _ = (3 * M) * b ^ 2 := by ring
      _ ≤ b * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hbM
      _ = b ^ 3 := by ring
      _ ≤ 2 ^ b := hcube b hb10
  have hreal : (M : ℝ) * ((b : ℝ) ^ 2 + (b : ℝ) + 1) ≤ (2 : ℝ) ^ b := by
    exact_mod_cast hnat
  have hnn : 0 ≤ (b : ℝ) ^ 2 + (b : ℝ) + 1 := by positivity
  exact le_trans (mul_le_mul_of_nonneg_right hM_ge hnn) hreal

/-- **`Proposition 5` (Asymptotic `O(γ log n)` and Depth-2 `n^{cγ}` Bounds, HR '15 §3.2.1):**
For every fixed `0 < γ < 1 / 2`, for all sufficiently large `b`, `ptrFn b` satisfies both
`C_{(1-γ)n}(ptrFn b) ≤ ⌊18 * γ * log₂ n⌋` and `C^2_{(1-γ)n}(ptrFn b) ≤ n^{20 * γ}` (via
`Proposition 4`). -/
theorem hr15_prop5_asymptotic_ub {γ : ℝ} (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2) :
    ∃ B : Nat, 1 ≤ B ∧ ∀ b : Nat, B ≤ b →
      HasMedFanInSize (ptrFn b) (Nat.floor ((1 - γ) * (ptrN b : ℝ)))
        (Nat.floor (18 * γ * (Nat.log 2 (ptrN b) : ℝ))) ∧
      ∃ m : Nat, HasDepth2MedFanInSize (ptrFn b) (Nat.floor ((1 - γ) * (ptrN b : ℝ))) m ∧
        (m : ℝ) ≤ ((ptrN b : ℝ)) ^ (20 * γ) := by
  obtain ⟨hr2, hγ_lt, hinv_lt⟩ := prop5_partition_param_bounds hγ0 hγhalf
  set r := prop5PartCount γ
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  set δ : ℝ := 1 / (r : ℝ) - γ
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨B₁, hB₁_pos, hdom⟩ := exists_pow_two_dominates_quad (10 / δ)
  let B₂ := Nat.ceil (((r : ℝ) + 1) / (2 * γ))
  let B₃ := Nat.ceil ((r : ℝ) / (1 - γ)) + 2
  let B₄ := Nat.ceil (10 / γ) + 4
  let B := max (max B₁ B₂) (max B₃ B₄)
  refine ⟨B, by omega, fun b hb => ?_⟩
  have hb1 : B₁ ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb
  have hb2 : B₂ ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
  have hb3 : B₃ ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have hb4 : B₄ ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hb
  have hb_pos : 1 ≤ b := by omega
  have hdom_b := hdom b hb1
  have hdiv_lb : (ptrXLen b : ℝ) / (r : ℝ) - 1 ≤ ((ptrXLen b / r : Nat) : ℝ) := by
    have hnat : ptrXLen b < (ptrXLen b / r + 1) * r := by
      have hdm := Nat.div_add_mod (ptrXLen b) r
      have hmod : ptrXLen b % r < r := Nat.mod_lt _ (by omega)
      have : (ptrXLen b / r + 1) * r = r * (ptrXLen b / r) + r := by ring
      omega
    have hreal : (ptrXLen b : ℝ) < ((ptrXLen b / r : Nat) + 1 : ℝ) * (r : ℝ) := by
      exact_mod_cast hnat
    have hdiv := (div_lt_iff₀ hr_pos).mpr hreal
    linarith
  have hq_ub : ((4 * (2 * b / r) : Nat) : ℝ) ≤ 8 * (b : ℝ) / (r : ℝ) := by
    have h1 : (2 * b / r : Nat) * r ≤ 2 * b := Nat.div_mul_le_self _ _
    have h1r : ((2 * b / r : Nat) : ℝ) * (r : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast h1
    have h2 : ((2 * b / r : Nat) : ℝ) ≤ 2 * (b : ℝ) / (r : ℝ) := (le_div_iff₀ hr_pos).mpr h1r
    have h4 : 4 * (2 * (b : ℝ) / (r : ℝ)) = 8 * (b : ℝ) / (r : ℝ) := by ring
    push_cast
    linarith
  have hfan1 : γ * (ptrN b : ℝ) + ((4 * (2 * b / r) : Nat) : ℝ) ≤ ((ptrXLen b / r : Nat) : ℝ) := by
    have hptrN : (ptrN b : ℝ) = (ptrXLen b : ℝ) + (ptrYLen b : ℝ) := by
      unfold ptrN; push_cast; ring
    have hptrX : (ptrXLen b : ℝ) = (2 : ℝ) ^ b + (b : ℝ) := by
      unfold ptrXLen; push_cast; ring
    have hptrY : (ptrYLen b : ℝ) = (b : ℝ) ^ 2 + (b : ℝ) := by
      unfold ptrYLen; push_cast; ring
    have hδ_mul : 10 * ((b : ℝ) ^ 2 + (b : ℝ) + 1) ≤ δ * (2 : ℝ) ^ b := by
      have hm := mul_le_mul_of_nonneg_left hdom_b hδ_pos.le
      have heq : δ * (10 / δ * ((b : ℝ) ^ 2 + (b : ℝ) + 1)) =
          10 * ((b : ℝ) ^ 2 + (b : ℝ) + 1) := by field_simp
      linarith
    have h8_le : 8 * (b : ℝ) / (r : ℝ) ≤ 4 * (b : ℝ) := by
      have hr2r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      rw [div_le_iff₀ hr_pos]
      nlinarith
    have hγY : γ * ((b : ℝ) ^ 2 + (b : ℝ)) ≤ (b : ℝ) ^ 2 + (b : ℝ) := by
      have : (0 : ℝ) ≤ (b : ℝ) ^ 2 + (b : ℝ) := by positivity
      nlinarith
    have hδb : (0 : ℝ) ≤ δ * (b : ℝ) := by positivity
    have hdiff : (ptrXLen b : ℝ) / (r : ℝ) - γ * (ptrXLen b : ℝ) = δ * (ptrXLen b : ℝ) := by
      dsimp only [δ]; ring
    have hdiff2 : δ * (ptrXLen b : ℝ) = δ * (2 : ℝ) ^ b + δ * (b : ℝ) := by
      rw [hptrX]; ring
    have hγY' : γ * (ptrYLen b : ℝ) ≤ (b : ℝ) ^ 2 + (b : ℝ) := by
      rw [hptrY]; exact hγY
    have hb2_nn : (0 : ℝ) ≤ (b : ℝ) ^ 2 := sq_nonneg _
    have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    rw [hptrN, mul_add]
    linarith
  have hfan2 : (r : ℝ) ≤ (1 - γ) * (ptrN b : ℝ) := by
    have h1m : 0 < 1 - γ := by linarith
    have hb_ge : (r : ℝ) / (1 - γ) ≤ (b : ℝ) := by
      have hceil : (r : ℝ) / (1 - γ) ≤ (Nat.ceil ((r : ℝ) / (1 - γ)) : ℝ) := Nat.le_ceil _
      have hb_r : (Nat.ceil ((r : ℝ) / (1 - γ)) : ℝ) ≤ (b : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((r : ℝ) / (1 - γ)) ≤ b)
      linarith
    have hble : (b : ℝ) ≤ (ptrN b : ℝ) := by
      unfold ptrN ptrXLen ptrYLen
      have : b ≤ 2 ^ b + b + b * (b + 1) :=
        Nat.le_trans (Nat.le_add_left b (2 ^ b)) (Nat.le_add_right _ _)
      exact_mod_cast this
    have hmul := mul_le_mul_of_nonneg_left (le_trans hb_ge hble) h1m.le
    rw [mul_div_cancel₀ _ h1m.ne'] at hmul
    exact hmul
  have hbase := hr15_prop5_ptr_circuit_ub hγ0 hγhalf hb_pos hfan1 hfan2
  have hlog_ge_b : b ≤ Nat.log 2 (ptrN b) := by
    apply Nat.le_log_of_pow_le (by omega)
    unfold ptrN ptrXLen
    omega
  have hr1_le : (r : ℝ) + 1 ≤ 2 * γ * (b : ℝ) := by
    have hceil : ((r : ℝ) + 1) / (2 * γ) ≤ (B₂ : ℝ) := Nat.le_ceil _
    have hB2_le : (B₂ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
    have hmul := mul_le_mul_of_nonneg_left (le_trans hceil hB2_le) (by positivity : 0 ≤ 2 * γ)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    linarith
  have hsz_le_real : ((4 * (2 * b / r) + r + 1 : Nat) : ℝ) ≤ 18 * γ * (b : ℝ) := by
    have hq_γ : ((4 * (2 * b / r) : Nat) : ℝ) ≤ 16 * γ * (b : ℝ) := by
      have hb_nn : (0 : ℝ) ≤ (b : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hinv_lt.le (show (0 : ℝ) ≤ 8 * (b : ℝ) by positivity)
      calc ((4 * (2 * b / r) : Nat) : ℝ)
          ≤ 8 * (b : ℝ) / (r : ℝ) := hq_ub
        _ = 8 * (b : ℝ) * (1 / (r : ℝ)) := by ring
        _ ≤ 8 * (b : ℝ) * (2 * γ) := hm
        _ = 16 * γ * (b : ℝ) := by ring
    push_cast at hq_γ ⊢
    linarith
  have hsz_le_log : ((4 * (2 * b / r) + r + 1 : Nat) : ℝ) ≤
      18 * γ * (Nat.log 2 (ptrN b) : ℝ) := by
    have hbr : (b : ℝ) ≤ (Nat.log 2 (ptrN b) : ℝ) := by exact_mod_cast hlog_ge_b
    have : 18 * γ * (b : ℝ) ≤ 18 * γ * (Nat.log 2 (ptrN b) : ℝ) :=
      mul_le_mul_of_nonneg_left hbr (by positivity)
    linarith
  have hsz_le_floor : 4 * (2 * b / r) + r + 1 ≤ Nat.floor (18 * γ * (Nat.log 2 (ptrN b) : ℝ)) :=
    Nat.le_floor hsz_le_log
  have hCk : HasMedFanInSize (ptrFn b) (Nat.floor ((1 - γ) * (ptrN b : ℝ)))
      (Nat.floor (18 * γ * (Nat.log 2 (ptrN b) : ℝ))) := by
    obtain ⟨C, hCf, hCs, hCe⟩ := hbase
    exact ⟨C, hCf, le_trans hCs hsz_le_floor, hCe⟩
  refine ⟨hCk, ?_⟩
  let s := 4 * (2 * b / r) + r + 1
  have hD2 : HasDepth2MedFanInSize (ptrFn b) (Nat.floor ((1 - γ) * (ptrN b : ℝ))) (s * 2 ^ s) :=
    hr15_prop4_depth2_simulation.2 hbase
  refine ⟨s * 2 ^ s, hD2, ?_⟩
  -- Bound `s * 2^s ≤ (ptrN b)^(20 * γ)`: since `s ≤ 18 * γ * b` and `s ≤ 2^(2 * γ * b)` for `b ≥ B₄`,
  -- we get `s * 2^s ≤ 2^(20 * γ * b) = (2^b)^(20 * γ) ≤ (ptrN b)^(20 * γ)`.
  have hs_le_18 : (s : ℝ) ≤ 18 * γ * (b : ℝ) := hsz_le_real
  have hγb_ge10 : 10 ≤ γ * (b : ℝ) := by
    have h1 : 10 / γ ≤ (Nat.ceil (10 / γ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (10 / γ) : ℝ) ≤ (b : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (10 / γ) ≤ b)
    have hm := mul_le_mul_of_nonneg_left (le_trans h1 h2) hγ0.le
    rw [mul_div_cancel₀ _ hγ0.ne'] at hm
    exact hm
  have hs_le_pow2 : (s : ℝ) ≤ (2 : ℝ) ^ (2 * γ * (b : ℝ)) := by
    -- Set `k = ⌊2 * γ * b⌋ ≥ 20`; for `k ≥ 20`, `9 * (k + 1) ≤ 2 ^ k`.
    let k := Nat.floor (2 * γ * (b : ℝ))
    have hk_ge20 : 20 ≤ k := Nat.le_floor (by push_cast; linarith)
    have h9k : 9 * (k + 1) ≤ 2 ^ k := by
      have hrec : ∀ m : Nat, 20 ≤ m → 9 * (m + 1) ≤ 2 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
            by_cases hm20 : m < 20
            · have : m = 19 := by omega
              subst this; norm_num
            · have ih' := ih (by omega)
              rw [pow_succ]; omega
      exact hrec k hk_ge20
    have h2γb_lt : 2 * γ * (b : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_le : (k : ℝ) ≤ 2 * γ * (b : ℝ) := Nat.floor_le (by positivity)
    calc (s : ℝ)
        ≤ 18 * γ * (b : ℝ) := hs_le_18
      _ = 9 * (2 * γ * (b : ℝ)) := by ring
      _ ≤ 9 * ((k : ℝ) + 1) := by linarith
      _ ≤ (2 : ℝ) ^ k := by exact_mod_cast h9k
      _ = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      _ ≤ (2 : ℝ) ^ (2 * γ * (b : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
  have h2s_le : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (18 * γ * (b : ℝ)) := by
    rw [← Real.rpow_natCast 2 s]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hs_le_18
  have h2b_le_n : (2 : ℝ) ^ b ≤ (ptrN b : ℝ) := by
    unfold ptrN ptrXLen
    have : 2 ^ b ≤ 2 ^ b + b + ptrYLen b := by omega
    exact_mod_cast this
  calc ((s * 2 ^ s : Nat) : ℝ)
      = (s : ℝ) * (2 : ℝ) ^ s := by push_cast; rfl
    _ ≤ (2 : ℝ) ^ (2 * γ * (b : ℝ)) * (2 : ℝ) ^ (18 * γ * (b : ℝ)) :=
        mul_le_mul hs_le_pow2 h2s_le (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (2 * γ * (b : ℝ) + 18 * γ * (b : ℝ)) :=
        (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
    _ = (2 : ℝ) ^ ((b : ℝ) * (20 * γ)) := by congr 1; ring
    _ = ((2 : ℝ) ^ (b : ℝ)) ^ (20 * γ) :=
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (b : ℝ) (20 * γ)
    _ = ((2 : ℝ) ^ b) ^ (20 * γ) := by rw [Real.rpow_natCast]
    _ ≤ ((ptrN b : ℝ)) ^ (20 * γ) :=
        Real.rpow_le_rpow (by positivity) h2b_le_n (by positivity)

end PointerFunctionAndProp5

/-! ## Section 5: `B₂` Circuit to Medium Fan-In Circuit Embedding -/

section B2Embedding

/-- Convert a Boolean input vector `x : Fin n → Bool` into a `Word` (`List Bool`) of length `n`. -/
def wordOfFun (n : Nat) (x : Fin n → Bool) : Word :=
  List.ofFn x

/-- Length of `wordOfFun n x` is `n`. -/
@[simp] theorem wordOfFun_length (n : Nat) (x : Fin n → Bool) :
    (wordOfFun n x).length = n := by
  simp [wordOfFun]

/-- Looking up coordinate `v : Fin n` in `wordOfFun n x` recovers `x v`. -/
theorem lookup_wordOfFun {n : Nat} (x : Fin n → Bool) (v : Fin n) :
    PNP.OracleCircuit.lookup (wordOfFun n x) v.val = x v := by
  rw [lookup_eq_getElem (by simp [wordOfFun, v.isLt])]
  simp [wordOfFun]

/-- Helper: wire lookup on `n` input wires plus `idx` gate wires. -/
private def readWire {n idx : Nat} (x : Fin n → Bool) (g : Fin idx → Bool) (w : Nat) : Bool :=
  if h1 : w < n then x ⟨w, h1⟩
  else if h2 : w - n < idx then g ⟨w - n, h2⟩
  else false

private def wireInputSet {n : Nat} (w : Nat) : Finset (Fin n) :=
  if h : w < n then {⟨w, h⟩} else ∅

private def wireGateSet {n idx : Nat} (w : Nat) : Finset (Fin idx) :=
  if _h1 : w < n then ∅
  else if h2 : w - n < idx then {⟨w - n, h2⟩}
  else ∅

private theorem wireSets_card_le_one (n idx w : Nat) :
    (@wireInputSet n w).card + (@wireGateSet n idx w).card ≤ 1 := by
  unfold wireInputSet wireGateSet
  split_ifs <;> simp

private theorem readWire_dependsOnly {n idx : Nat} {x x' : Fin n → Bool}
    {g g' : Fin idx → Bool} (w : Nat)
    (hx : ∀ v ∈ @wireInputSet n w, x v = x' v)
    (hg : ∀ j ∈ @wireGateSet n idx w, g j = g' j) :
    readWire x g w = readWire x' g' w := by
  unfold readWire
  split_ifs with h1 h2
  · exact hx ⟨w, h1⟩ (by simp [wireInputSet, h1])
  · exact hg ⟨w - n, h2⟩ (by simp [wireGateSet, h1, h2])
  · rfl

/-- Embed a well-formed `B2Circuit` into a fan-in-`2` `MedFanInCircuit` with at most `C.size + 1`
non-input gates (using `C.size` gates when `C.out` is `.const b` or `.wire idx false` with
`idx ≥ C.varCount`). -/
def b2CircuitToMedFanIn (C : B2Circuit) (_hWF : C.WellFormed) : MedFanInCircuit C.varCount :=
  let n := C.varCount
  let s := C.gates.length
  let mkGate : (i : Fin s) → MedFanInGate n i.val := fun i =>
    let bg := C.gates[i.val]
    { inputVars := @wireInputSet n bg.lhs ∪ @wireInputSet n bg.rhs
      gateDeps := @wireGateSet n i.val bg.lhs ∪ @wireGateSet n i.val bg.rhs
      fn := fun x g => bg.op.eval (readWire x g bg.lhs) (readWire x g bg.rhs)
      dependsOnly := fun x x' g g' hx hg => by
        have hl := readWire_dependsOnly bg.lhs
          (fun v hv => hx v (Finset.mem_union_left _ hv))
          (fun j hj => hg j (Finset.mem_union_left _ hj))
        have hr := readWire_dependsOnly bg.rhs
          (fun v hv => hx v (Finset.mem_union_right _ hv))
          (fun j hj => hg j (Finset.mem_union_right _ hj))
        rw [hl, hr] }
  match C.out with
  | .const b =>
      { size := s
        gates := mkGate
        out := .inl b }
  | .wire idx neg =>
      if hdirect : n ≤ idx ∧ idx < n + s ∧ neg = false then
        { size := s
          gates := mkGate
          out := .inr ⟨idx - n, by omega⟩ }
      else
        { size := s + 1
          gates := fun i =>
            if hi : i.val < s then
              mkGate ⟨i.val, hi⟩
            else
              { inputVars := @wireInputSet n idx
                gateDeps := @wireGateSet n i.val idx
                fn := fun x g => xor (readWire x g idx) neg
                dependsOnly := fun x x' g g' hx hg => by
                  rw [readWire_dependsOnly idx hx hg] }
          out := .inr ⟨s, Nat.lt_succ_self s⟩ }

/-- Evaluating `evalB2Gates gs vals` at wire `vals.length + i` matches recursive gate evaluation. -/
private theorem evalB2Gates_get_gate (gs : List B2Gate) (vals : Word)
    (i : Nat) (hi : i < gs.length) :
    PNP.OracleCircuit.lookup (evalB2Gates gs vals) (vals.length + i) =
      gs[i].op.eval
        (PNP.OracleCircuit.lookup (evalB2Gates (gs.take i) vals) gs[i].lhs)
        (PNP.OracleCircuit.lookup (evalB2Gates (gs.take i) vals) gs[i].rhs) := by
  have hsplit : gs = gs.take i ++ gs[i] :: gs.drop (i + 1) := by
    have h1 := (List.take_append_drop i gs).symm
    have h2 : gs.drop i = gs[i] :: gs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1
    exact h1
  conv_lhs => rw [hsplit]
  rw [evalB2Gates_append]
  dsimp only [evalB2Gates]
  have hlen : (evalB2Gates (gs.take i) vals).length = vals.length + i := by
    rw [evalB2Gates_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  rw [evalB2Gates_prefix (gs.drop (i + 1)) _
    (by rw [List.length_append, List.length_cons, List.length_nil, hlen]; omega)]
  rw [lookup_append_singleton_eq hlen]

/-- **`B₂` to Medium Fan-In Embedding (`hr15_b2Circuit_embedding`):**
Every well-formed `B2Circuit` `C` compiles to a fan-in-`2` `MedFanInCircuit C.varCount` computing
the identical Boolean function with size at most `C.size + 1` (and `≤ C.size` when `C.out` is a
constant or an unnegated gate wire). -/
theorem hr15_b2Circuit_embedding (C : B2Circuit) (hWF : C.WellFormed) :
    let M := b2CircuitToMedFanIn C hWF
    M.HasFanIn 2 ∧
    M.size ≤ C.size + 1 ∧
    (∀ x : Fin C.varCount → Bool, M.eval x = C.eval (wordOfFun C.varCount x)) := by
  let n := C.varCount
  let s := C.gates.length
  let baseGates : (i : Fin s) → MedFanInGate n i.val := fun i =>
    let bg := C.gates[i.val]
    { inputVars := @wireInputSet n bg.lhs ∪ @wireInputSet n bg.rhs
      gateDeps := @wireGateSet n i.val bg.lhs ∪ @wireGateSet n i.val bg.rhs
      fn := fun x g => bg.op.eval (readWire x g bg.lhs) (readWire x g bg.rhs)
      dependsOnly := fun x x' g g' hx hg => by
        have hl := readWire_dependsOnly bg.lhs
          (fun v hv => hx v (Finset.mem_union_left _ hv))
          (fun j hj => hg j (Finset.mem_union_left _ hj))
        have hr := readWire_dependsOnly bg.rhs
          (fun v hv => hx v (Finset.mem_union_right _ hv))
          (fun j hj => hg j (Finset.mem_union_right _ hj))
        rw [hl, hr] }
  have hbase_fan : ∀ i : Fin s,
      (baseGates i).inputVars.card + (baseGates i).gateDeps.card ≤ 2 := by
    intro i
    dsimp only [baseGates]
    have h1 := Finset.card_union_le (@wireInputSet n C.gates[i.val].lhs)
      (@wireInputSet n C.gates[i.val].rhs)
    have h2 := Finset.card_union_le (@wireGateSet n i.val C.gates[i.val].lhs)
      (@wireGateSet n i.val C.gates[i.val].rhs)
    have hl := wireSets_card_le_one n i.val C.gates[i.val].lhs
    have hr := wireSets_card_le_one n i.val C.gates[i.val].rhs
    omega
  have heval_prefix : ∀ (M : MedFanInCircuit n) (hsz : s ≤ M.size)
      (hagree : ∀ (i : Nat) (hi : i < s), M.gates ⟨i, lt_of_lt_of_le hi hsz⟩ = baseGates ⟨i, hi⟩)
      (x : Fin n → Bool) (k : Nat) (hk : k < s),
      M.evalGate x ⟨k, lt_of_lt_of_le hk hsz⟩ =
        PNP.OracleCircuit.lookup (evalB2Gates C.gates (padInput n (wordOfFun n x))) (n + k) := by
    intro M hsz hagree x k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rw [MedFanInCircuit.evalGate_eq, hagree k hk]
      have hpad : padInput n (wordOfFun n x) = wordOfFun n x := padInput_eq_self (wordOfFun_length n x)
      rw [hpad]
      have hstep := evalB2Gates_get_gate C.gates (wordOfFun n x) k hk
      rw [wordOfFun_length] at hstep
      rw [hstep]
      have hread : ∀ w : Nat, w < n + k →
          readWire x (fun j : Fin k => M.evalGate x ⟨j.val, lt_of_lt_of_le (Nat.lt_trans j.isLt hk) hsz⟩) w =
            PNP.OracleCircuit.lookup (evalB2Gates (C.gates.take k) (wordOfFun n x)) w := by
        intro w hw
        unfold readWire
        by_cases hw1 : w < n
        · simp only [hw1, ↓reduceDIte]
          rw [evalB2Gates_prefix (C.gates.take k) (wordOfFun n x) (by rw [wordOfFun_length]; exact hw1)]
          exact (lookup_wordOfFun x ⟨w, hw1⟩).symm
        · have hw2 : w - n < k := by omega
          simp only [hw1, hw2, ↓reduceDIte]
          rw [ih (w - n) hw2 (Nat.lt_trans hw2 hk), hpad]
          have hsplit : C.gates = C.gates.take k ++ C.gates.drop k := (List.take_append_drop k C.gates).symm
          conv_lhs => rw [hsplit]
          rw [evalB2Gates_append]
          have hlen : (evalB2Gates (C.gates.take k) (wordOfFun n x)).length = n + k := by
            rw [evalB2Gates_length, wordOfFun_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]
          have heq_w : n + (w - n) = w := by omega
          rw [heq_w, evalB2Gates_prefix (C.gates.drop k) _ (by omega)]
      have hwf_k := hWF.2 ⟨k, hk⟩
      dsimp only [baseGates]
      rw [hread C.gates[k].lhs hwf_k.1, hread C.gates[k].rhs hwf_k.2]
  dsimp only [b2CircuitToMedFanIn]
  cases hcout : C.out with
  | const b =>
      refine ⟨hbase_fan, Nat.le_succ _, fun x => ?_⟩
      simp [MedFanInCircuit.eval, B2Circuit.eval, B2Out.eval, hcout]
  | wire idx neg =>
      dsimp only
      have hidx_lt : idx < n + s := by
        have hv := hWF.1
        rw [hcout] at hv
        simpa [B2Out.valid, n, s] using hv
      by_cases hdir : C.varCount ≤ idx ∧ idx < C.varCount + C.gates.length ∧ neg = false
      · have hdir' : n ≤ idx ∧ idx < n + s ∧ neg = false := hdir
        simp only [hdir, and_self, ↓reduceDIte]
        refine ⟨hbase_fan, Nat.le_succ _, fun x => ?_⟩
        dsimp only [MedFanInCircuit.eval]
        have hlt : idx - n < s := by omega
        have heq := heval_prefix ⟨s, baseGates, .inr ⟨idx - n, hlt⟩⟩ le_rfl (fun _ _ => rfl) x
          (idx - n) hlt
        dsimp only at heq
        rw [heq]
        have hsum : n + (idx - n) = idx := by omega
        rw [hsum]
        simp [B2Circuit.eval, B2Out.eval, hcout, hdir'.2.2, n]
      · simp only [hdir, ↓reduceDIte]
        let M : MedFanInCircuit n := {
          size := s + 1
          gates := fun i =>
            if hi : i.val < s then baseGates ⟨i.val, hi⟩
            else
              { inputVars := @wireInputSet n idx
                gateDeps := @wireGateSet n i.val idx
                fn := fun x g => xor (readWire x g idx) neg
                dependsOnly := fun x x' g g' hx hg => by rw [readWire_dependsOnly idx hx hg] }
          out := .inr ⟨s, Nat.lt_succ_self s⟩
        }
        refine ⟨?_, le_rfl, fun x => ?_⟩
        · intro i
          dsimp only [M]
          split_ifs with hi
          · exact hbase_fan ⟨i.val, hi⟩
          · exact Nat.le_trans (wireSets_card_le_one n i.val idx) (by omega)
        · change M.evalGate x ⟨s, Nat.lt_succ_self s⟩ = C.eval (wordOfFun n x)
          rw [MedFanInCircuit.evalGate_eq]
          have hnot : ¬ (s < s) := Nat.lt_irrefl s
          have hgate : (M.gates ⟨s, Nat.lt_succ_self s⟩).fn =
              fun x' g => xor (readWire x' g idx) neg := by
            dsimp only [M]
            simp only [hnot, ↓reduceDIte]
          rw [hgate]
          dsimp only [B2Circuit.eval, B2Out.eval]
          rw [hcout]
          dsimp only [B2Out.eval]
          congr 1
          have hpad : padInput C.varCount (wordOfFun n x) = wordOfFun n x :=
            padInput_eq_self (wordOfFun_length n x)
          by_cases h1 : idx < n
          · have hread : readWire x
                (fun j : Fin s => M.evalGate x ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self s)⟩)
                idx = x ⟨idx, h1⟩ := by
              unfold readWire
              rw [dite_eq_left_of_eq_true (eq_true h1)]
            rw [hread, hpad,
              evalB2Gates_prefix C.gates (wordOfFun n x) (by rw [wordOfFun_length]; exact h1)]
            exact (lookup_wordOfFun x ⟨idx, h1⟩).symm
          · have h2 : idx - n < s := by omega
            have hread : readWire x
                (fun j : Fin s => M.evalGate x ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self s)⟩)
                idx = M.evalGate x ⟨idx - n, Nat.lt_succ_of_lt h2⟩ := by
              unfold readWire
              rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
            rw [hread]
            have heq := heval_prefix M (Nat.le_succ s)
              (fun i hi => by simp [M, hi]) x (idx - n) h2
            rw [heq]
            have hsum : n + (idx - n) = idx := by omega
            rw [hsum]

end B2Embedding

end PNP.HR15MediumFanInCore
