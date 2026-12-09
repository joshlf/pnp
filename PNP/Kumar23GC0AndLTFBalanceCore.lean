/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Hastad14CommonDecisionTreeCore
import PNP.Hastad14CircuitCollapseCore
import PNP.ThresholdAndNaturalProofsFrontier

/-!
# Generalized `AC⁰` (`GC⁰(k)`) Circuits, Gate Duality, and `k`-Balanced `TC⁰(k) ⊆ GC⁰(k)` (`Kumar '23`)

This module formalizes the foundational circuit classes, parity-cutoff gadgets, and threshold-gate
embedding from Vinayak M. Kumar (*"Tight Correlation Bounds for Circuits Between `AC⁰` and `TC⁰`"*,
CCC 2023, LIPIcs Vol. 264, Article 18, `https://doi.org/10.4230/LIPIcs.CCC.2023.18`,
Full Version: `https://eccc.weizmann.ac.il/report/2023/045/`):

1. **`G(k)` Gates (`orlike` / `andlike`), Closure, and Repaired Parity-Cutoff (`Section 1`):**
   - `GC0Polarity`, `boolHammingWeight`, `boolZeroCount`, `IsOrlikeGK`, `IsAndlikeGK`, `IsGKGate`,
     and bundled `GKGate m k`.
   - Proves closure under `k`-monotonicity (`GKGate.mono`), output negation (`GKGate.negateOutput`),
     full input-polarity dualization (`GKGate.negateAllInputs`, flipping `orlike ↔ andlike`),
     coordinate restriction (`GKGate.restrictEmb`, `GKGate.restrictList`), and unambiguous block
     lifting (`GKGate.liftBlocks`) for depth-reduction `DNF`/`CNF` substitution.
   - Constructs standard gates (`const`, `id` and `not` for `1 ≤ k`, `and`, `or`, `k-OR`, `k-AND`,
     `PAR_m` for `m ≤ k`) and the repaired odd-`k` parity-cutoff gate `parityCutoffG k m` returning
     `k mod 2` on Hamming weight `≥ k` so it belongs strictly to `G(k)` for every `k` while
     agreeing with `PAR_m` on all inputs of weight `≤ k`, alongside a concrete counterexample
     refuting the unpatched odd-`k` cutoff.
2. **`GC⁰(k)` DAGs, Layered `GC⁰_d(k)` Circuits, and `GC⁰_d(k) ◦ {AND, OR}_w` (`Section 2`):**
   - `GC0Node`, `GC0Dag` (measuring both `gateCount` and total input `wireCount`), `LayerWire`,
     `LayeredGC0` (strictly layered depth-`d` `GC⁰_d(k)`), and `GC0Dag.toLayered` compiling any
     well-formed `GC0Dag` of depth `≤ d` into `LayeredGC0` of depth `d` (for `1 ≤ k`).
   - `BottomGate`, `HybridBaseNode` (`G(k) ◦ {AND, OR}_w` enforcing `andTerm` under `orlike` and
     `orClause` under `andlike`), `HybridGC0` (`GC⁰_d(k) ◦ {AND, OR}_w`), and `LayeredGC0.toHybrid`
     embedding `GC⁰_d(k)` into `GC⁰_d(k) ◦ {AND, OR}_1`.
3. **Signed `LTF` Balance (`balance? : Option Nat`) & Repaired `Theorem 51` (`TC⁰(k) ⊆ GC⁰(k)`, `Section 3`):**
   - `SignedLTF n` (with exact equivalence `SignedLTF.ofLTFGate` to
     `ThresholdAndNaturalProofsFrontier.LTFGate`), computable sorted-magnitude balance
     `SignedLTF.balance? : Option Nat` returning `none` iff `(w = 0, θ = 0)`.
   - Proves repaired `Theorem 51` (`kumar23_thm51_ltf_in_gk`): negating coordinates with `w_i < 0`
     places every `k`-balanced `SignedLTF` into `orlike G(k)` when `θ ≥ 0` and into `andlike G(k)`
     when `θ < 0`, enforcing strict `< |θ|` so ties break cleanly.
   - Defines `TC0BoundedBalance` (`TC⁰(k)`) and compiles any `TC⁰(k)` DAG into a `GC0Dag` of
     identical depth (`tc0BoundedBalance_subseteq_gc0`), with kernel `decide` checks.
-/

set_option autoImplicit false

namespace PNP.Kumar23GC0AndLTFBalanceCore

open scoped BigOperators
open PNP.Hastad14CommonDecisionTreeCore
open PNP.Hastad14CircuitCollapseCore

/-! ## Section 1: `G(k)` Gates, Polarity Duality, Restriction Closure, and `parityCutoffG` -/

/-- Polarity of a `G(k)` gate: `orlike` gates are constant on Hamming weight `≥ k` (at least `k`
ones), while `andlike` gates are constant on inputs with at least `k` zeros. -/
inductive GC0Polarity where
  -- Constant on all inputs with at least `k` `true` bits.
  | orlike
  -- Constant on all inputs with at least `k` `false` bits.
  | andlike
  deriving DecidableEq, Repr

/-- Swaps `orlike` and `andlike` under simultaneous input and output dualization. -/
def GC0Polarity.flip : GC0Polarity → GC0Polarity
  | .orlike => .andlike
  | .andlike => .orlike

/-- Double flip of `GC0Polarity` is the identity. -/
@[simp] theorem GC0Polarity.flip_flip (p : GC0Polarity) : p.flip.flip = p := by
  cases p <;> rfl

/-- Hamming weight (number of `true` entries) of `y : Fin m → Bool`. -/
def boolHammingWeight {m : Nat} (y : Fin m → Bool) : Nat :=
  (Finset.univ.filter (fun i : Fin m => y i = true)).card

/-- Number of `false` (zero) entries of `y : Fin m → Bool`. -/
def boolZeroCount {m : Nat} (y : Fin m → Bool) : Nat :=
  (Finset.univ.filter (fun i : Fin m => y i = false)).card

/-- Sum of `true` count and `false` count on `Fin m → Bool` equals `m`. -/
theorem boolHammingWeight_add_boolZeroCount {m : Nat} (y : Fin m → Bool) :
    boolHammingWeight y + boolZeroCount y = m := by
  unfold boolHammingWeight boolZeroCount
  have hnot : (Finset.univ.filter (fun i : Fin m => y i = false)) =
      Finset.univ.filter (fun i : Fin m => ¬ (y i = true)) := by
    ext i
    cases y i <;> simp
  rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- Hamming weight of the pointwise negation `(! y ·)` equals `boolZeroCount y`. -/
@[simp] theorem boolHammingWeight_not {m : Nat} (y : Fin m → Bool) :
    boolHammingWeight (fun i => !(y i)) = boolZeroCount y := by
  unfold boolHammingWeight boolZeroCount
  congr 1; ext i; cases y i <;> simp

/-- Zero count of the pointwise negation `(! y ·)` equals `boolHammingWeight y`. -/
@[simp] theorem boolZeroCount_not {m : Nat} (y : Fin m → Bool) :
    boolZeroCount (fun i => !(y i)) = boolHammingWeight y := by
  unfold boolHammingWeight boolZeroCount
  congr 1; ext i; cases y i <;> simp

private theorem card_filter_fin_eq_list_count {m : Nat} (f : Fin m → Bool) (target : Bool) :
    (Finset.univ.filter (fun j : Fin m => f j = target)).card =
      ((List.finRange m).map f).count target := by
  have hu : Finset.univ.filter (fun j : Fin m => f j = target) =
      ((List.finRange m).filter (fun j => decide (f j = target))).toFinset := by
    ext j; simp
  rw [hu, List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  clear hu
  induction List.finRange m with
  | nil => simp
  | cons a ls ih =>
      simp only [List.filter_cons, List.map_cons, List.count_cons, beq_iff_eq]
      by_cases h : f a = target <;> simp [h, ih]

/-- Hamming weight agrees with `List.count true` over `List.ofFn y`. -/
theorem boolHammingWeight_eq_list_count {m : Nat} (y : Fin m → Bool) :
    boolHammingWeight y = (List.ofFn y).count true := by
  unfold boolHammingWeight
  rw [card_filter_fin_eq_list_count y true, List.ofFn_eq_map]

/-- Zero count agrees with `List.count false` over `List.ofFn y`. -/
theorem boolZeroCount_eq_list_count {m : Nat} (y : Fin m → Bool) :
    boolZeroCount y = (List.ofFn y).count false := by
  unfold boolZeroCount
  rw [card_filter_fin_eq_list_count y false, List.ofFn_eq_map]

/-- Predicate asserting that `f : (Fin m → Bool) → Bool` is `orlike` in `G(k)`: there exists a
constant `c` such that `f y = c` whenever `boolHammingWeight y ≥ k`. -/
def IsOrlikeGK (k : Nat) {m : Nat} (f : (Fin m → Bool) → Bool) : Prop :=
  ∃ c : Bool, ∀ y : Fin m → Bool, k ≤ boolHammingWeight y → f y = c

/-- Predicate asserting that `f : (Fin m → Bool) → Bool` is `andlike` in `G(k)`: there exists a
constant `c` such that `f y = c` whenever `boolZeroCount y ≥ k`. -/
def IsAndlikeGK (k : Nat) {m : Nat} (f : (Fin m → Bool) → Bool) : Prop :=
  ∃ c : Bool, ∀ y : Fin m → Bool, k ≤ boolZeroCount y → f y = c

/-- Predicate asserting that `f : (Fin m → Bool) → Bool` belongs to `G(k)` (`orlike` or
`andlike`). -/
def IsGKGate (k : Nat) {m : Nat} (f : (Fin m → Bool) → Bool) : Prop :=
  IsOrlikeGK k f ∨ IsAndlikeGK k f

/-- `IsOrlikeGK` is monotone in `k`. -/
theorem IsOrlikeGK.mono {k₁ k₂ m : Nat} {f : (Fin m → Bool) → Bool}
    (hk : k₁ ≤ k₂) (hf : IsOrlikeGK k₁ f) : IsOrlikeGK k₂ f :=
  let ⟨c, hc⟩ := hf
  ⟨c, fun y hy => hc y (le_trans hk hy)⟩

/-- `IsAndlikeGK` is monotone in `k`. -/
theorem IsAndlikeGK.mono {k₁ k₂ m : Nat} {f : (Fin m → Bool) → Bool}
    (hk : k₁ ≤ k₂) (hf : IsAndlikeGK k₁ f) : IsAndlikeGK k₂ f :=
  let ⟨c, hc⟩ := hf
  ⟨c, fun y hy => hc y (le_trans hk hy)⟩

/-- `IsGKGate` is monotone in `k`. -/
theorem IsGKGate.mono {k₁ k₂ m : Nat} {f : (Fin m → Bool) → Bool}
    (hk : k₁ ≤ k₂) (hf : IsGKGate k₁ f) : IsGKGate k₂ f :=
  hf.elim (fun h => Or.inl (h.mono hk)) (fun h => Or.inr (h.mono hk))

/-- Bundled `G(k)` gate over `m` Boolean inputs, carrying its polarity and tail constant. -/
structure GKGate (m k : Nat) where
  -- Boolean evaluation function of the gate.
  eval : (Fin m → Bool) → Bool
  -- Polarity (`orlike` vs `andlike`).
  polarity : GC0Polarity
  -- Constant output value on the heavy tail (`≥ k` ones or `≥ k` zeros).
  constVal : Bool
  -- Proof that `eval` equals `constVal` on every input in the heavy tail.
  tail_const : ∀ y : Fin m → Bool,
    (match polarity with
    | .orlike => k ≤ boolHammingWeight y
    | .andlike => k ≤ boolZeroCount y) → eval y = constVal

/-- Reindexes a `GKGate m₁ k` along an equality `h : m₁ = m₂`. -/
def GKGate.castLen {m₁ m₂ k : Nat} (h : m₁ = m₂) (g : GKGate m₁ k) : GKGate m₂ k :=
  h ▸ g

/-- Evaluation behavior of `GKGate.castLen`. -/
theorem GKGate.castLen_eval {m₁ m₂ k : Nat} (h : m₁ = m₂) (g : GKGate m₁ k)
    (y : Fin m₂ → Bool) :
    (g.castLen h).eval y = g.eval (fun j => y ⟨j.val, h ▸ j.isLt⟩) := by
  subst h
  rfl

/-- Polarity preservation of `GKGate.castLen`. -/
theorem GKGate.castLen_polarity {m₁ m₂ k : Nat} (h : m₁ = m₂) (g : GKGate m₁ k) :
    (g.castLen h).polarity = g.polarity := by
  subst h
  rfl

/-- Extracting `IsGKGate k g.eval` from a bundled `GKGate m k`. -/
theorem GKGate.isGKGate {m k : Nat} (g : GKGate m k) : IsGKGate k g.eval := by
  cases hp : g.polarity with
  | orlike =>
      left
      exact ⟨g.constVal, fun y hy => by simpa [hp] using g.tail_const y (by simpa [hp] using hy)⟩
  | andlike =>
      right
      exact ⟨g.constVal, fun y hy => by simpa [hp] using g.tail_const y (by simpa [hp] using hy)⟩

/-- Increasing parameter `k₁ ≤ k₂` preserves `GKGate`. -/
def GKGate.mono {m k₁ k₂ : Nat} (hk : k₁ ≤ k₂) (g : GKGate m k₁) : GKGate m k₂ where
  eval := g.eval
  polarity := g.polarity
  constVal := g.constVal
  tail_const := fun y hy => by
    apply g.tail_const y
    cases hp : g.polarity <;> simp only [hp] at hy ⊢ <;> omega

/-- Negating the output of a `GKGate` preserves its polarity and flips `constVal`. -/
def GKGate.negateOutput {m k : Nat} (g : GKGate m k) : GKGate m k where
  eval := fun y => !(g.eval y)
  polarity := g.polarity
  constVal := !(g.constVal)
  tail_const := fun y hy => by rw [g.tail_const y hy]

/-- Dualizing all inputs (`y ↦ (! y ·)`) flips polarity `orlike ↔ andlike`. -/
def GKGate.negateAllInputs {m k : Nat} (g : GKGate m k) : GKGate m k where
  eval := fun y => g.eval (fun i => !(y i))
  polarity := g.polarity.flip
  constVal := g.constVal
  tail_const := fun y hy => by
    apply g.tail_const
    cases hp : g.polarity
    · simp only [hp, GC0Polarity.flip] at hy
      simpa only [hp, boolHammingWeight_not] using hy
    · simp only [hp, GC0Polarity.flip] at hy
      simpa only [hp, boolZeroCount_not] using hy

/-- Dualizing both all inputs and the output flips `orlike ↔ andlike` and yields the exact
De Morgan dual gate. -/
def GKGate.deMorganDual {m k : Nat} (g : GKGate m k) : GKGate m k :=
  g.negateAllInputs.negateOutput

/-- Constant `b` gate belongs to `G(k)` for every `m, k` (as `orlike`). -/
def constGKGate (m k : Nat) (b : Bool) : GKGate m k where
  eval := fun _ => b
  polarity := .orlike
  constVal := b
  tail_const := fun _ _ => rfl

/-- Constant `b` gate also belongs to `G(k)` as `andlike`. -/
def constAndlikeGKGate (m k : Nat) (b : Bool) : GKGate m k where
  eval := fun _ => b
  polarity := .andlike
  constVal := b
  tail_const := fun _ _ => rfl

/-- Single-wire identity gate (`Fin 1 → Bool`) belongs to `G(k)` for every `1 ≤ k`. -/
def idGKGate (k : Nat) (hk : 1 ≤ k) : GKGate 1 k where
  eval := fun y => y ⟨0, Nat.zero_lt_one⟩
  polarity := .orlike
  constVal := true
  tail_const := fun y hy => by
    dsimp only at hy ⊢
    have hcard : 1 ≤ (Finset.univ.filter (fun i : Fin 1 => y i = true)).card :=
      le_trans hk hy
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hcard)
    have h0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst h0
    exact (Finset.mem_filter.mp hi).2

/-- Single-wire negation gate (`Fin 1 → Bool`) belongs to `G(k)` for every `1 ≤ k`. -/
def notGKGate (k : Nat) (hk : 1 ≤ k) : GKGate 1 k :=
  (idGKGate k hk).negateOutput

/-- Standard `m`-input `AND` gate belongs to `G(k)` (`andlike`) for every `1 ≤ k`. -/
def andGKGate (m k : Nat) (hk : 1 ≤ k) : GKGate m k where
  eval := fun y => (List.finRange m).all y
  polarity := .andlike
  constVal := false
  tail_const := fun y hy => by
    dsimp only at hy ⊢
    have hcard : 1 ≤ (Finset.univ.filter (fun i : Fin m => y i = false)).card :=
      le_trans hk hy
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hcard)
    have hfalse : y i = false := (Finset.mem_filter.mp hi).2
    by_contra hne
    have hall : (List.finRange m).all y = true := by
      cases h : (List.finRange m).all y
      · exfalso; exact hne h
      · rfl
    have ht : y i = true := (List.all_eq_true.mp hall) i (List.mem_finRange i)
    rw [hfalse] at ht
    cases ht

/-- Standard `m`-input `OR` gate belongs to `G(k)` (`orlike`) for every `1 ≤ k`. -/
def orGKGate (m k : Nat) (hk : 1 ≤ k) : GKGate m k where
  eval := fun y => (List.finRange m).any y
  polarity := .orlike
  constVal := true
  tail_const := fun y hy => by
    dsimp only at hy ⊢
    have hcard : 1 ≤ (Finset.univ.filter (fun i : Fin m => y i = true)).card :=
      le_trans hk hy
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hcard)
    have htrue : y i = true := (Finset.mem_filter.mp hi).2
    exact List.any_eq_true.mpr ⟨i, List.mem_finRange i, htrue⟩

/-- `k-OR` gate (outputs `true` iff at least `k` inputs are `true`), an `orlike G(k)` gate. -/
def kOrGKGate (m k : Nat) : GKGate m k where
  eval := fun y => decide (k ≤ boolHammingWeight y)
  polarity := .orlike
  constVal := true
  tail_const := fun _y hy => decide_eq_true hy

/-- `k-AND` gate (outputs `false` iff at least `k` inputs are `false`), an `andlike G(k)` gate. -/
def kAndGKGate (m k : Nat) : GKGate m k where
  eval := fun y => decide (boolZeroCount y < k)
  polarity := .andlike
  constVal := false
  tail_const := fun _y hy => decide_eq_false (Nat.not_lt_of_ge hy)

/-- Exact `m`-input parity belongs to `G(k)` whenever `m ≤ k` (`≥ k` ones iff `y = 1^k`). -/
def parityExactGKGate (m k : Nat) (hm : m ≤ k) : GKGate m k where
  eval := fun y => decide (boolHammingWeight y % 2 = 1)
  polarity := .orlike
  constVal := decide (k % 2 = 1)
  tail_const := fun y hy => by
    dsimp only at hy ⊢
    have hle : boolHammingWeight y ≤ m := by
      have h := boolHammingWeight_add_boolZeroCount y
      omega
    have heq : boolHammingWeight y = k := by omega
    rw [heq]

/-- **Repaired `[KUM23-E3]` Parity-Cutoff Gate (`parityCutoffG k m`):**
Outputs `boolHammingWeight y % 2 == 1` when `boolHammingWeight y < k`, and outputs `k % 2 == 1`
for all `boolHammingWeight y ≥ k`. This belongs strictly to `orlike G(k)` for every `k` (both
even and odd `k`) and computes `PAR_m` identically on all inputs with `boolHammingWeight y ≤ k`. -/
def parityCutoffG (k m : Nat) : GKGate m k where
  eval := fun y =>
    if boolHammingWeight y < k then decide (boolHammingWeight y % 2 = 1)
    else decide (k % 2 = 1)
  polarity := .orlike
  constVal := decide (k % 2 = 1)
  tail_const := fun _y hy => by
    dsimp only at hy ⊢
    simp [Nat.not_lt_of_ge hy]

/-- `parityCutoffG k m` computes exact parity whenever `boolHammingWeight y ≤ k`. -/
theorem parityCutoffG_eq_parity_of_le (k m : Nat) (y : Fin m → Bool)
    (hy : boolHammingWeight y ≤ k) :
    (parityCutoffG k m).eval y = decide (boolHammingWeight y % 2 = 1) := by
  unfold parityCutoffG
  dsimp only
  by_cases hlt : boolHammingWeight y < k
  · simp [hlt]
  · have heq : boolHammingWeight y = k := by omega
    simp [heq]

/-- Unpatched zero-tail parity cutoff (returning `false` for `hw ≥ k`) for `[KUM23-E3]`. -/
def unpatchedParityCutoff (k m : Nat) (y : Fin m → Bool) : Bool :=
  if boolHammingWeight y ≤ k then decide (boolHammingWeight y % 2 = 1) else false

/-- **`[KUM23-E3]` Exact Refutation of Unpatched Odd-`k` Cutoff (`k = 3, m = 4`):**
Kumar's unpatched cutoff returning `PAR(|y|)` on `|y| ≤ k` and `false` on `|y| > k` is NOT in `G(3)`
at `m = 4`, whereas `parityCutoffG 3 4` belongs strictly to `G(3)`. -/
theorem kumar_odd_cutoff_counterexample :
    ¬ IsGKGate 3 (unpatchedParityCutoff 3 4) ∧
    IsGKGate 4 (unpatchedParityCutoff 3 4) ∧
    IsGKGate 3 (parityCutoffG 3 4).eval := by
  refine ⟨?_, ?_, (parityCutoffG 3 4).isGKGate⟩
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
    · have h3 : unpatchedParityCutoff 3 4 (fun i : Fin 4 => decide (i.val < 3)) = c :=
        hc _ (by decide)
      have h4 : unpatchedParityCutoff 3 4 (fun _ : Fin 4 => true) = c :=
        hc _ (by decide)
      cases c <;> revert h3 h4 <;> decide
    · have h0 : unpatchedParityCutoff 3 4 (fun _ : Fin 4 => false) = c :=
        hc _ (by decide)
      have h1 : unpatchedParityCutoff 3 4 (fun i : Fin 4 => decide (i.val = 0)) = c :=
        hc _ (by decide)
      cases c <;> revert h0 h1 <;> decide
  · left
    refine ⟨false, fun y hy => ?_⟩
    unfold unpatchedParityCutoff
    have hgt : ¬ (boolHammingWeight y ≤ 3) := by omega
    simp [hgt]

private theorem card_filter_injective_le {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α → β) (hf : Function.Injective f)
    (P : α → Bool) (Q : β → Bool) (hPQ : ∀ a, P a = true → Q (f a) = true) :
    (Finset.univ.filter (fun a => P a = true)).card ≤
    (Finset.univ.filter (fun b => Q b = true)).card := by
  calc
    (Finset.univ.filter (fun a => P a = true)).card
        = ((Finset.univ.filter (fun a => P a = true)).image f).card :=
          (Finset.card_image_of_injective _ hf).symm
    _ ≤ (Finset.univ.filter (fun b => Q b = true)).card := by
          apply Finset.card_le_card
          intro b hb
          rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPQ a (Finset.mem_filter.mp ha).2⟩

/-- Expanding an `m'`-bit input along an injective embedding `emb : Fin m' → Fin m` and fixed
background values `fixVal : Fin m → Bool`. -/
def expandAlongEmb {m' m : Nat} (emb : Fin m' → Fin m) (fixVal : Fin m → Bool)
    (y : Fin m' → Bool) (i : Fin m) : Bool :=
  match (List.finRange m').find? (fun j => decide (emb j = i)) with
  | some j => y j
  | none => fixVal i

/-- On embedded indices `emb j`, `expandAlongEmb` evaluates to `y j`. -/
theorem expandAlongEmb_apply {m' m : Nat} {emb : Fin m' → Fin m} (hemb : Function.Injective emb)
    (fixVal : Fin m → Bool) (y : Fin m' → Bool) (j : Fin m') :
    expandAlongEmb emb fixVal y (emb j) = y j := by
  unfold expandAlongEmb
  cases hfind : (List.finRange m').find? (fun j' => decide (emb j' = emb j)) with
  | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind j (List.mem_finRange j)
      simp at hnone
  | some j' =>
      have hsat : decide (emb j' = emb j) = true :=
        List.find?_some (p := fun k => decide (emb k = emb j)) hfind
      have heq : j' = j := hemb (of_decide_eq_true hsat)
      simp [heq]

/-- Restricting a `GKGate m k` along an injective wire embedding `emb : Fin m' → Fin m` and fixed
constants `fixVal : Fin m → Bool` preserves `G(k)` (preserving `polarity` and `constVal`). -/
def GKGate.restrictEmb {m k m' : Nat} (g : GKGate m k) (emb : Fin m' → Fin m)
    (hemb : Function.Injective emb) (fixVal : Fin m → Bool) : GKGate m' k where
  eval := fun y => g.eval (expandAlongEmb emb fixVal y)
  polarity := g.polarity
  constVal := g.constVal
  tail_const := fun y hy => by
    apply g.tail_const
    cases hp : g.polarity
    · simp only [hp] at hy ⊢
      refine le_trans hy ?_
      exact card_filter_injective_le emb hemb (fun j => y j)
        (fun i => expandAlongEmb emb fixVal y i)
        (fun j hj => by rw [expandAlongEmb_apply hemb, hj])
    · simp only [hp] at hy ⊢
      refine le_trans hy ?_
      unfold boolZeroCount
      refine Finset.card_le_card_of_injOn emb (fun j hj => ?_) (fun _ _ _ _ h => hemb h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [expandAlongEmb_apply hemb, hj]

/-- Restricting a `GKGate m k` to a duplicate-free list `idxs : List (Fin m)` with fixed values
`fixVal : Fin m → Bool` produces a `GKGate idxs.length k`. -/
def GKGate.restrictList {m k : Nat} (g : GKGate m k) (idxs : List (Fin m)) (hnd : idxs.Nodup)
    (fixVal : Fin m → Bool) : GKGate idxs.length k :=
  g.restrictEmb (fun j : Fin idxs.length => idxs[j.val])
    (fun j₁ j₂ h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)) fixVal

/-- `GKGate.restrictList` agrees with evaluating `g` on the fixed background values everywhere
except at positions in `idxs`, where it takes the supplied values `y`. -/
theorem GKGate.restrictList_eval {m k : Nat} (g : GKGate m k) (idxs : List (Fin m))
    (hnd : idxs.Nodup) (fixVal : Fin m → Bool) (y : Fin idxs.length → Bool) :
    (g.restrictList idxs hnd fixVal).eval y =
      g.eval (expandAlongEmb (fun j : Fin idxs.length => idxs[j.val]) fixVal y) :=
  rfl

/-- Splits a flat list `xs` into consecutive blocks of lengths given by `lens`. -/
def splitBlocks {α : Type} : (lens : List Nat) → List α → List (List α)
  | [], _ => []
  | w :: ws, xs => xs.take w :: splitBlocks ws (xs.drop w)

/-- Length of `splitBlocks lens xs` equals `lens.length`. -/
theorem splitBlocks_length {α : Type} (lens : List Nat) (xs : List α) :
    (splitBlocks lens xs).length = lens.length := by
  induction lens generalizing xs with
  | nil => rfl
  | cons _ _ ih => simp [splitBlocks, ih]

private theorem count_splitBlocks_eq {lens : List Nat} (target : Bool) (xs : List Bool)
    (hlen : xs.length = lens.sum) :
    (splitBlocks lens xs).foldl (fun acc grp => acc + grp.count target) 0 = xs.count target := by
  have hgen : ∀ (l : List Nat) (zs : List Bool) (acc : Nat), zs.length = l.sum →
      (splitBlocks l zs).foldl (fun a grp => a + grp.count target) acc = acc + zs.count target := by
    intro l
    induction l with
    | nil =>
        intro zs acc hz
        obtain rfl : zs = [] := List.length_eq_zero_iff.mp hz
        simp [splitBlocks]
    | cons w ws ih =>
        intro zs acc hz
        simp only [List.sum_cons] at hz
        simp only [splitBlocks, List.foldl_cons]
        rw [ih (zs.drop w) (acc + (zs.take w).count target) (by simp [List.length_drop, hz])]
        have hcat : zs = zs.take w ++ zs.drop w := (List.take_append_drop w zs).symm
        conv_rhs => rw [hcat, List.count_append]
        omega
  simpa using hgen lens xs 0 hlen

private def liftBlocksEval {k : Nat} (lens : List Nat) (g : GKGate lens.length k)
    (z : Fin lens.sum → Bool) : Bool :=
  match g.polarity with
  | .orlike =>
      if k ≤ boolHammingWeight z then g.constVal
      else
        let groups := splitBlocks lens (List.ofFn z)
        g.eval (fun j =>
          (groups[j.val]'(by rw [splitBlocks_length]; exact j.isLt)).any id)
  | .andlike =>
      if k ≤ boolZeroCount z then g.constVal
      else
        let groups := splitBlocks lens (List.ofFn z)
        g.eval (fun j =>
          (groups[j.val]'(by rw [splitBlocks_length]; exact j.isLt)).all id)

/-- Collapses each group of wires in a `lens`-partitioned flat vector `Fin lens.sum → Bool` by
`any id` (`orlike`) or `all id` (`andlike`), enforcing `g.constVal` on weight `≥ k`.
Under the unambiguous condition (`grp.count true ≤ 1` for `orlike`, `grp.count false ≤ 1` for
`andlike`), this `GKGate lens.sum k` agrees identically with `g` applied to the collapsed wires! -/
def GKGate.liftBlocks {k : Nat} (lens : List Nat) (g : GKGate lens.length k) :
    GKGate lens.sum k :=
  { eval := liftBlocksEval lens g
    polarity := g.polarity
    constVal := g.constVal
    tail_const := fun z hz => by
      unfold liftBlocksEval
      cases hp : g.polarity <;> simp only [hp] at hz
      · simp only [hz, ↓reduceIte]
      · simp only [hz, ↓reduceIte] }

private theorem foldl_count_le_of_all_le_one (target : Bool) (grps : List (List Bool))
    (h1 : ∀ grp ∈ grps, grp.count target ≤ 1) :
    grps.foldl (fun acc grp => acc + grp.count target) 0 =
      (grps.map (fun grp => decide (0 < grp.count target))).count true := by
  have hgen : ∀ (l : List (List Bool)) (acc : Nat),
      (∀ grp ∈ l, grp.count target ≤ 1) →
      l.foldl (fun a grp => a + grp.count target) acc =
        acc + (l.map (fun grp => decide (0 < grp.count target))).count true := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons grp rest ih =>
        intro acc hl
        have hhd := hl grp List.mem_cons_self
        have htl := ih (acc + grp.count target) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        simp only [List.foldl_cons, List.map_cons, List.count_cons, beq_iff_eq]
        rw [htl]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhd with h0 | h1v
        · simp [h0]
        · simp [h1v]; omega
  simpa using hgen grps 0 h1

/-- Soundness of `GKGate.liftBlocks` whenever every block satisfies the unambiguous polarity
property: at most one `true` per block (`orlike`), or at most one `false` per block (`andlike`). -/
theorem GKGate.liftBlocks_eval_of_unambiguous {k : Nat} (lens : List Nat)
    (g : GKGate lens.length k) (z : Fin lens.sum → Bool)
    (hunambig : ∀ grp ∈ splitBlocks lens (List.ofFn z),
      match g.polarity with
      | .orlike => grp.count true ≤ 1
      | .andlike => grp.count false ≤ 1) :
    (g.liftBlocks lens).eval z =
      g.eval (fun j =>
        let groups := splitBlocks lens (List.ofFn z)
        let grp := groups[j.val]'(by rw [splitBlocks_length]; exact j.isLt)
        match g.polarity with
        | .orlike => grp.any id
        | .andlike => grp.all id) := by
  unfold GKGate.liftBlocks liftBlocksEval
  dsimp only
  set groups := splitBlocks lens (List.ofFn z)
  set collapsed : Fin lens.length → Bool := fun j =>
    let grp := groups[j.val]'(by rw [splitBlocks_length]; exact j.isLt)
    match g.polarity with
    | .orlike => grp.any id
    | .andlike => grp.all id
  have hgroups_len : groups.length = lens.length := splitBlocks_length lens _
  cases hp : g.polarity
  · by_cases htail : k ≤ boolHammingWeight z
    · simp only [htail, ↓reduceIte]
      have hcount_z : boolHammingWeight z = (List.ofFn z).count true :=
        boolHammingWeight_eq_list_count z
      have hsplit_sum : groups.foldl (fun acc grp => acc + grp.count true) 0 =
          (List.ofFn z).count true :=
        count_splitBlocks_eq true (List.ofFn z) List.length_ofFn
      have hun_or : ∀ grp ∈ groups, grp.count true ≤ 1 := fun grp hg => by
        have := hunambig grp hg
        simpa [hp] using this
      have hfold_map : groups.foldl (fun acc grp => acc + grp.count true) 0 =
          (groups.map (fun grp => decide (0 < grp.count true))).count true :=
        foldl_count_le_of_all_le_one true groups hun_or
      have hmap_eq : groups.map (fun grp => decide (0 < grp.count true)) =
          (List.finRange lens.length).map collapsed := by
        apply List.ext_getElem (by simp [hgroups_len])
        intro i hi1 hi2
        have hi_l : i < lens.length := by simpa using hi2
        dsimp only [collapsed]
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, hp]
        have hmem : 0 < groups[i].count true ↔ groups[i].any id = true := by
          rw [List.any_eq_true, List.count_pos_iff]
          simp only [id_eq, exists_eq_right]
        cases hbool : groups[i].any id
        · have hnot : ¬ (0 < groups[i].count true) := fun h => by
            have := hmem.mp h; rw [hbool] at this; cases this
          rw [decide_eq_false hnot]
        · have hyes : 0 < groups[i].count true := hmem.mpr hbool
          rw [decide_eq_true hyes]
      have hhw_coll : boolHammingWeight collapsed = boolHammingWeight z := by
        conv_lhs => unfold boolHammingWeight
        rw [card_filter_fin_eq_list_count collapsed true, ← hmap_eq, ← hfold_map, hsplit_sum,
          ← hcount_z]
      have htail_c : k ≤ boolHammingWeight collapsed := hhw_coll.symm ▸ htail
      exact (g.tail_const collapsed (by simpa [hp] using htail_c)).symm
    · simp only [htail, ↓reduceIte]
      congr 1; ext j
      simp [collapsed, groups, hp]
  · by_cases htail : k ≤ boolZeroCount z
    · simp only [htail, ↓reduceIte]
      have hcount_z : boolZeroCount z = (List.ofFn z).count false :=
        boolZeroCount_eq_list_count z
      have hsplit_sum : groups.foldl (fun acc grp => acc + grp.count false) 0 =
          (List.ofFn z).count false :=
        count_splitBlocks_eq false (List.ofFn z) List.length_ofFn
      have hun_and : ∀ grp ∈ groups, grp.count false ≤ 1 := fun grp hg => by
        have := hunambig grp hg
        simpa [hp] using this
      have hfold_map : groups.foldl (fun acc grp => acc + grp.count false) 0 =
          (groups.map (fun grp => decide (0 < grp.count false))).count true :=
        foldl_count_le_of_all_le_one false groups hun_and
      have hmap_eq : groups.map (fun grp => decide (0 < grp.count false)) =
          (List.finRange lens.length).map (fun j => !(collapsed j)) := by
        apply List.ext_getElem (by simp [hgroups_len])
        intro i hi1 hi2
        have hi_l : i < lens.length := by simpa using hi2
        dsimp only [collapsed]
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, hp]
        have hmem : 0 < groups[i].count false ↔ groups[i].all id = false := by
          rw [List.count_pos_iff]
          constructor
          · intro hmem_f
            by_contra hall
            have ht : groups[i].all id = true := by
              cases h : groups[i].all id
              · exfalso; exact hall h
              · rfl
            have htf : id false = true := (List.all_eq_true.mp ht) false hmem_f
            cases htf
          · intro hne
            by_contra hnot
            have hall : groups[i].all id = true := by
              apply List.all_eq_true.mpr
              intro b hb
              cases b
              · exfalso; exact hnot hb
              · rfl
            rw [hall] at hne
            cases hne
        cases hbool : groups[i].all id
        · have hyes : 0 < groups[i].count false := hmem.mpr hbool
          rw [decide_eq_true hyes]; rfl
        · have hnot : ¬ (0 < groups[i].count false) := fun h => by
            have := hmem.mp h; rw [hbool] at this; cases this
          rw [decide_eq_false hnot]; rfl
      have hzc_coll : boolZeroCount collapsed = boolZeroCount z := by
        conv_lhs => unfold boolZeroCount
        rw [card_filter_fin_eq_list_count collapsed false]
        have hcnt_not : ((List.finRange lens.length).map (fun j => !(collapsed j))).count true =
            ((List.finRange lens.length).map collapsed).count false := by
          have h1 : ∀ l : List (Fin lens.length),
              (l.map (fun j => !(collapsed j))).count true = (l.map collapsed).count false := by
            intro l
            induction l with
            | nil => simp
            | cons a ls ih =>
                simp only [List.map_cons, List.count_cons, beq_iff_eq, ih]
                cases collapsed a <;> simp [Nat.add_comm]
          exact h1 (List.finRange lens.length)
        rw [← hcnt_not, ← hmap_eq, ← hfold_map, hsplit_sum, ← hcount_z]
      have htail_c : k ≤ boolZeroCount collapsed := hzc_coll.symm ▸ htail
      exact (g.tail_const collapsed (by simpa [hp] using htail_c)).symm
    · simp only [htail, ↓reduceIte]
      congr 1; ext j
      simp [collapsed, groups, hp]


/-! ## Section 2: `GC⁰(k)` DAGs, Layered `GC⁰_d(k)` Circuits, and `GC⁰_d(k) ◦ {AND, OR}_w` -/

/-- A single `G(k)` gate node in an acyclic `GC⁰(k)` DAG over `n` Boolean inputs, recording both
its ordered input wires and its bundled `GKGate` of exact matching arity. -/
structure GC0Node (n k : Nat) where
  -- Ordered input wires feeding this gate.
  inputs : List (Wire n)
  -- `G(k)` gate evaluated over `inputs`.
  gate : GKGate inputs.length k

/-- Evaluates a `GC0Node` given primary input `x` and values `vals` of all preceding gates. -/
def GC0Node.eval {n k : Nat} (x : Fin n → Bool) (vals : List Bool) (g : GC0Node n k) : Bool :=
  g.gate.eval (fun j => ((g.inputs[j.val]'j.isLt)).eval x vals)

/-- Depth of a `GC0Node` given prior gate depths `ds`. -/
def GC0Node.depth {n k : Nat} (ds : List Nat) (g : GC0Node n k) : Nat :=
  1 + g.inputs.foldl (fun acc w => max acc (w.depth ds)) 0

/-- Acyclicity check for a `GC0Node` placed at topological index `prev`. -/
def GC0Node.valid {n k : Nat} (prev : Nat) (g : GC0Node n k) : Bool :=
  g.inputs.all (fun w => w.valid prev)

/-- An acyclic `GC⁰(k)` DAG circuit on `n` primary variables (`d = 0` for literals/constants,
`d` for depth-`d` `G(k)` DAGs). Tracks both `gateCount` and total input `wireCount`. -/
structure GC0Dag (n k : Nat) where
  -- Topologically ordered list of `G(k)` gates.
  gates : List (GC0Node n k)
  -- Output wire of the circuit.
  output : Wire n

/-- Number of `G(k)` gates in a `GC0Dag`. -/
def GC0Dag.gateCount {n k : Nat} (C : GC0Dag n k) : Nat := C.gates.length

/-- Total number of gate-input wires (`∑_{g ∈ C.gates} g.inputs.length`) in a `GC0Dag`. -/
def GC0Dag.wireCount {n k : Nat} (C : GC0Dag n k) : Nat :=
  (C.gates.map (fun g => g.inputs.length)).sum

/-- Evaluates a list of `GC0Node` gates in topological order, appending outputs to `vals`. -/
def GC0Dag.evalGates {n k : Nat} (x : Fin n → Bool) (gs : List (GC0Node n k))
    (vals : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.eval x acc]) vals

/-- Evaluates a `GC0Dag` on primary input `x : Fin n → Bool`. -/
def GC0Dag.eval {n k : Nat} (C : GC0Dag n k) (x : Fin n → Bool) : Bool :=
  C.output.eval x (GC0Dag.evalGates x C.gates [])

/-- Computes gate depths in topological order for a `GC0Dag`. -/
def GC0Dag.depths {n k : Nat} (gs : List (GC0Node n k)) : List Nat :=
  gs.foldl (fun ds g => ds ++ [g.depth ds]) []

/-- Overall depth of a `GC0Dag` (maximum gate depth, `0` when `gates = []`). -/
def GC0Dag.depth {n k : Nat} (C : GC0Dag n k) : Nat :=
  (GC0Dag.depths C.gates).foldl max 0

/-- Acyclicity / well-formedness of a `GC0Dag`. -/
def GC0Dag.WellFormed {n k : Nat} (C : GC0Dag n k) : Prop :=
  C.output.valid C.gates.length = true ∧
  ∀ i : Fin C.gates.length, (C.gates[i.val]).valid i.val = true

/-- Every `AC0Dag` embeds cleanly into `GC0Dag n k` for every `1 ≤ k` with identical `depth`,
identical `gateCount`, and identical evaluation semantics. -/
def ac0NodeToGC0Node {n k : Nat} (hk : 1 ≤ k) (g : DagGate n) : GC0Node n k where
  inputs := g.inputs
  gate := match g.kind with
    | .and => andGKGate g.inputs.length k hk
    | .or => orGKGate g.inputs.length k hk

/-- Evaluation of `ac0NodeToGC0Node` matches `DagGate.eval`. -/
theorem ac0NodeToGC0Node_eval {n k : Nat} (hk : 1 ≤ k) (x : Fin n → Bool)
    (vals : List Bool) (g : DagGate n) :
    (ac0NodeToGC0Node hk g).eval x vals = g.eval x vals := by
  unfold ac0NodeToGC0Node GC0Node.eval DagGate.eval
  cases hkind : g.kind <;> simp only [andGKGate, orGKGate]
  · apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro h w hw
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
      exact h ⟨j, hj⟩ (List.mem_finRange _)
    · intro h j _
      exact h g.inputs[j.val] (List.getElem_mem j.isLt)
  · apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨j, _, hj⟩
      exact ⟨g.inputs[j.val], List.getElem_mem j.isLt, hj⟩
    · rintro ⟨w, hw, hwev⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
      exact ⟨⟨j, hj⟩, List.mem_finRange _, hwev⟩

/-- Compiles any `AC0Dag n` into an equivalent `GC0Dag n k` (`1 ≤ k`) preserving size and depth. -/
def ac0DagToGC0Dag {n k : Nat} (hk : 1 ≤ k) (C : AC0Dag n) : GC0Dag n k where
  gates := C.gates.map (ac0NodeToGC0Node hk)
  output := C.output

private theorem ac0DagToGC0Dag_evalGates {n k : Nat} (hk : 1 ≤ k) (x : Fin n → Bool)
    (gs : List (DagGate n)) (vals : List Bool) :
    GC0Dag.evalGates x (gs.map (ac0NodeToGC0Node hk)) vals = AC0Dag.evalGates x gs vals := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, GC0Dag.evalGates, AC0Dag.evalGates, List.foldl_cons] at ih ⊢
      rw [ac0NodeToGC0Node_eval hk x vals g]
      exact ih (vals ++ [g.eval x vals])

/-- Semantics preservation for `ac0DagToGC0Dag`: `AC⁰ ⊆ GC⁰(k)` for every `1 ≤ k`. -/
theorem ac0DagToGC0Dag_eval {n k : Nat} (hk : 1 ≤ k) (C : AC0Dag n) (x : Fin n → Bool) :
    (ac0DagToGC0Dag hk C).eval x = C.eval x := by
  unfold ac0DagToGC0Dag GC0Dag.eval AC0Dag.eval
  dsimp only
  rw [ac0DagToGC0Dag_evalGates]

/-- `ac0DagToGC0Dag` preserves `gateCount = size`. -/
theorem ac0DagToGC0Dag_gateCount {n k : Nat} (hk : 1 ≤ k) (C : AC0Dag n) :
    (ac0DagToGC0Dag hk C).gateCount = C.size := by
  simp [ac0DagToGC0Dag, GC0Dag.gateCount, AC0Dag.size]

private theorem ac0DagToGC0Dag_depths {n k : Nat} (hk : 1 ≤ k) (gs : List (DagGate n))
    (ds : List Nat) :
    (gs.map (ac0NodeToGC0Node hk)).foldl (fun d g => d ++ [g.depth d]) ds =
      gs.foldl (fun d g => d ++ [g.depth d]) ds := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, List.foldl_cons]
      have hd : (ac0NodeToGC0Node hk g).depth ds = g.depth ds := rfl
      rw [hd]
      exact ih (ds ++ [g.depth ds])

/-- `ac0DagToGC0Dag` preserves depth exactly. -/
theorem ac0DagToGC0Dag_depth {n k : Nat} (hk : 1 ≤ k) (C : AC0Dag n) :
    (ac0DagToGC0Dag hk C).depth = C.depth := by
  unfold ac0DagToGC0Dag GC0Dag.depth GC0Dag.depths AC0Dag.depth AC0Dag.depths
  dsimp only
  rw [ac0DagToGC0Dag_depths]

/-- Well-formedness preservation for `ac0DagToGC0Dag`. -/
theorem ac0DagToGC0Dag_wellFormed {n k : Nat} (hk : 1 ≤ k) (C : AC0Dag n)
    (hwf : C.WellFormed) : (ac0DagToGC0Dag hk C).WellFormed := by
  refine ⟨?_, ?_⟩
  · simpa [ac0DagToGC0Dag] using hwf.1
  · intro i
    have hi : i.val < C.gates.length := by simpa [ac0DagToGC0Dag] using i.isLt
    have hw := hwf.2 ⟨i.val, hi⟩
    simp only [ac0DagToGC0Dag, GC0Node.valid, List.getElem_map, ac0NodeToGC0Node, List.all_eq_true]
    exact fun w hmem => hw w hmem

/-- Wire referencing either a constant, an input literal, or a gate `idx` from the preceding
layer in a layered `GC⁰_d(k)` circuit. -/
inductive LayerWire (n : Nat) where
  -- Constant Boolean wire.
  | const (b : Bool)
  -- Primary input literal wire.
  | lit (l : Lit n)
  -- Gate output index from the immediately preceding layer.
  | prev (idx : Nat)
  deriving DecidableEq, Repr

/-- Evaluates a `LayerWire` given input `x` and values `prevVals` of the previous layer. -/
def LayerWire.eval {n : Nat} (x : Fin n → Bool) (prevVals : List Bool) : LayerWire n → Bool
  | .const b => b
  | .lit l => l.eval x
  | .prev idx => prevVals.getD idx false

/-- Restricts a `LayerWire` under partial assignment `ρ : Restr n`. -/
def LayerWire.restrict {n : Nat} (ρ : Restr n) : LayerWire n → LayerWire n
  | .const b => .const b
  | .lit l => match l.restrict ρ with
      | some b => .const b
      | none => .lit l
  | .prev idx => .prev idx

/-- Restriction soundness for `LayerWire`. -/
theorem LayerWire.eval_restrict {n : Nat} (ρ : Restr n) (x : Fin n → Bool)
    (prevVals : List Bool) (w : LayerWire n) :
    (w.restrict ρ).eval x prevVals = w.eval (applyRestr ρ x) prevVals := by
  cases w
  · rfl
  · simp only [LayerWire.restrict, Lit.restrict]
    rename_i l
    cases hρ : ρ l.var with
    | none => simp [LayerWire.eval, Lit.eval, applyRestr, hρ]
    | some b => simp [LayerWire.eval, Lit.eval, applyRestr, hρ]
  · rfl

/-- A single node in a layered `GC⁰(k)` circuit. -/
structure LayeredGNode (n k : Nat) where
  -- Input wires feeding this `G(k)` gate from the previous layer (or constants/literals).
  inputs : List (LayerWire n)
  -- Underlying `G(k)` gate.
  gate : GKGate inputs.length k

/-- Evaluates a `LayeredGNode` on input `x` and previous-layer values `prevVals`. -/
def LayeredGNode.eval {n k : Nat} (x : Fin n → Bool) (prevVals : List Bool)
    (g : LayeredGNode n k) : Bool :=
  g.gate.eval (fun j => ((g.inputs[j.val]'j.isLt)).eval x prevVals)

/-- Layer-index validity check for a `LayeredGNode` given previous layer width `prevWidth`. -/
def LayeredGNode.valid {n k : Nat} (prevWidth : Nat) (g : LayeredGNode n k) : Bool :=
  g.inputs.all (fun w => match w with | .prev idx => decide (idx < prevWidth) | _ => true)

/-- Strictly layered `GC⁰_d(k)` circuit on `n` inputs, organized as `layers : List (List ...)`
where `layers.length = d` is the circuit depth (`0` for input/constant only). -/
structure LayeredGC0 (n k : Nat) where
  -- Layers in bottom-to-top order (`layers[0]` reads only constants/literals).
  layers : List (List (LayeredGNode n k))
  -- Output wire reading from the top layer (or directly from a literal/constant).
  output : LayerWire n

/-- Circuit depth (`layers.length`) of a `LayeredGC0`. -/
def LayeredGC0.depth {n k : Nat} (C : LayeredGC0 n k) : Nat := C.layers.length

/-- Total gate count (`size`) across all layers of a `LayeredGC0`. -/
def LayeredGC0.gateCount {n k : Nat} (C : LayeredGC0 n k) : Nat :=
  (C.layers.map List.length).sum

/-- Evaluates all layers bottom-to-top, returning the output values of the final layer. -/
def LayeredGC0.evalLayers {n k : Nat} (x : Fin n → Bool) :
    List (List (LayeredGNode n k)) → List Bool → List Bool
  | [], prev => prev
  | layer :: rest, prev =>
      LayeredGC0.evalLayers x rest (layer.map (fun g => g.eval x prev))

/-- Evaluates a `LayeredGC0` circuit on input `x`. -/
def LayeredGC0.eval {n k : Nat} (C : LayeredGC0 n k) (x : Fin n → Bool) : Bool :=
  C.output.eval x (LayeredGC0.evalLayers x C.layers [])

/-- Layer-to-layer wire validity predicate for `LayeredGC0`. -/
def LayeredGC0.layersValid {n k : Nat} : List (List (LayeredGNode n k)) → Nat → Prop
  | [], _ => True
  | layer :: rest, prevWidth =>
      (∀ g ∈ layer, g.valid prevWidth = true) ∧ LayeredGC0.layersValid rest layer.length

/-- Well-formedness of a `LayeredGC0`: valid layer references starting from `0` prior gates, and
valid output wire against the final layer. -/
def LayeredGC0.WellFormed {n k : Nat} (C : LayeredGC0 n k) : Prop :=
  LayeredGC0.layersValid C.layers 0 ∧
  (match C.output with
  | .prev idx => idx < (C.layers.getLastD []).length
  | _ => True)

private def wireToLayerWire {n : Nat} : Wire n → LayerWire n
  | .const b => .const b
  | .lit l => .lit l
  | .gate idx => .prev idx

private def gc0DagLayerAt {n k : Nat} (hk : 1 ≤ k) (ds : List Nat) (C : GC0Dag n k)
    (lvl : Nat) : List (LayeredGNode n k) :=
  (List.finRange C.gates.length).map (fun i =>
    let g := C.gates[i.val]
    let gd := ds.getD i.val 1
    if gd = lvl then
      let mapped := g.inputs.map wireToLayerWire
      { inputs := mapped
        gate := g.gate.castLen (List.length_map (f := wireToLayerWire)).symm }
    else if gd < lvl then
      { inputs := [.prev i.val]
        gate := idGKGate k hk }
    else
      { inputs := []
        gate := constGKGate 0 k false })

/-- Compiles any `GC0Dag` (for `1 ≤ k`) into a `LayeredGC0` of depth `d` (`C.depth ≤ d`) by
padding each gate `i` through pass-through `idGKGate k` gates at layers above its DAG depth;
its total `gateCount` equals `d * C.gateCount`. -/
def GC0Dag.toLayered {n k : Nat} (hk : 1 ≤ k) (d : Nat) (C : GC0Dag n k) : LayeredGC0 n k where
  layers := (List.range d).map (fun idx => gc0DagLayerAt hk (GC0Dag.depths C.gates) C (idx + 1))
  output := wireToLayerWire C.output

/-- Depth of `C.toLayered hk d` equals `d`. -/
theorem GC0Dag.toLayered_depth {n k : Nat} (hk : 1 ≤ k) (d : Nat) (C : GC0Dag n k) :
    (C.toLayered hk d).depth = d := by
  simp [GC0Dag.toLayered, LayeredGC0.depth]

/-- Gate count of `C.toLayered hk d` equals `d * C.gateCount`. -/
theorem GC0Dag.toLayered_gateCount {n k : Nat} (hk : 1 ≤ k) (d : Nat) (C : GC0Dag n k) :
    (C.toLayered hk d).gateCount = d * C.gateCount := by
  unfold GC0Dag.toLayered LayeredGC0.gateCount GC0Dag.gateCount
  dsimp only
  have hlen : ∀ lvl, (gc0DagLayerAt hk (GC0Dag.depths C.gates) C lvl).length = C.gates.length :=
    fun lvl => by simp [gc0DagLayerAt]
  have h1 : ∀ l : List Nat,
      (l.map (fun idx => (gc0DagLayerAt hk (GC0Dag.depths C.gates) C (idx + 1)).length)).sum =
        l.length * C.gates.length := by
    intro l
    induction l with
    | nil => simp
    | cons a ls ih =>
        simp only [List.map_cons, List.sum_cons, hlen (a + 1), ih, List.length_cons]
        ring
  rw [List.map_map]
  change (List.map (fun idx => (gc0DagLayerAt hk (GC0Dag.depths C.gates) C (idx + 1)).length)
    (List.range d)).sum = d * C.gates.length
  rw [h1 (List.range d), List.length_range]

private theorem foldl_append_length_gc0 {α β : Type} (f : List α → β → α) (gs : List β)
    (init : List α) :
    (gs.foldl (fun a b => a ++ [f a b]) init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp
  | cons b gs ih =>
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem foldl_append_getD_gc0 {α β : Type} (f : List α → β → α) (dflt : α)
    (gs : List β) (init : List α) (i : Nat) (hi : i < gs.length) :
    (gs.foldl (fun a b => a ++ [f a b]) init).getD (init.length + i) dflt =
      f ((gs.take i).foldl (fun a b => a ++ [f a b]) init) gs[i] := by
  induction gs generalizing init i with
  | nil => simp at hi
  | cons b gs ih =>
      cases i with
      | zero =>
          simp only [List.foldl_cons, Nat.add_zero, List.take_zero, List.foldl_nil,
            List.getElem_cons_zero]
          have hpres : ∀ (l : List β) (p : List α) (k : Nat), k < p.length →
              (l.foldl (fun a x => a ++ [f a x]) p).getD k dflt = p.getD k dflt := by
            intro l
            induction l with
            | nil => intro p k _; rfl
            | cons y ys ihl =>
                intro p k hk
                simp only [List.foldl_cons]
                rw [ihl (p ++ [f p y]) k (by simp; omega)]
                simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
          rw [hpres gs (init ++ [f init b]) init.length (by simp)]
          simp [List.getD_eq_getElem?_getD]
      | succ j =>
          simp only [List.foldl_cons, List.take_succ_cons, List.getElem_cons_succ]
          have hstep := ih (init ++ [f init b]) j (Nat.lt_of_succ_lt_succ hi)
          simp only [List.length_append, List.length_singleton] at hstep
          simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hstep

private theorem gc0Node_depth_pos {n k : Nat} (ds : List Nat) (g : GC0Node n k) :
    1 ≤ g.depth ds := by
  unfold GC0Node.depth; omega

private theorem wire_depth_lt_parent {n k : Nat} (ds : List Nat) (g : GC0Node n k)
    (w : Wire n) (hw : w ∈ g.inputs) : w.depth ds < g.depth ds := by
  unfold GC0Node.depth
  have hfold : ∀ (l : List (Wire n)) (acc : Nat),
      w ∈ l → w.depth ds ≤ l.foldl (fun a u => max a (u.depth ds)) acc := by
    intro l
    induction l with
    | nil => intro _ hmem; cases hmem
    | cons u us ih =>
        intro acc hmem
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · have hmono : ∀ (l' : List (Wire n)) (a : Nat),
              a ≤ l'.foldl (fun acc' v => max acc' (v.depth ds)) a := by
            intro l'
            induction l' with
            | nil => intro a; exact le_rfl
            | cons v vs ih' =>
                intro a
                simp only [List.foldl_cons]
                exact le_trans (le_max_left a _) (ih' _)
          exact le_trans (le_max_right _ _) (hmono us _)
        · exact ih _ hmem'
  have := hfold g.inputs 0 hw
  omega

private theorem gc0Dag_foldl_max_le {l : List Nat} {d : Nat} :
    (∀ x ∈ l, x ≤ d) → l.foldl max 0 ≤ d := by
  have hgen : ∀ (xs : List Nat) (acc : Nat), acc ≤ d → (∀ x ∈ xs, x ≤ d) →
      xs.foldl max acc ≤ d := by
    intro xs
    induction xs with
    | nil => intro acc ha _; exact ha
    | cons x xs ih =>
        intro acc ha hx
        simp only [List.foldl_cons]
        exact ih (max acc x) (max_le ha (hx x List.mem_cons_self))
          fun y hy => hx y (List.mem_cons_of_mem _ hy)
  exact hgen l 0 (Nat.zero_le d)

private theorem gc0Dag_le_foldl_max {l : List Nat} {x d : Nat} (hx : x ∈ l)
    (hmax : l.foldl max 0 ≤ d) : x ≤ d := by
  have hgen : ∀ (xs : List Nat) (acc : Nat), xs.foldl max acc ≤ d →
      acc ≤ d ∧ ∀ y ∈ xs, y ≤ d := by
    intro xs
    induction xs with
    | nil => intro acc h; exact ⟨h, fun _ hy => nomatch hy⟩
    | cons y ys ih =>
        intro acc h
        simp only [List.foldl_cons] at h
        obtain ⟨hmax_le, hys⟩ := ih (max acc y) h
        exact ⟨le_trans (le_max_left _ _) hmax_le, fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hmem
          · exact le_trans (le_max_right _ _) hmax_le
          · exact hys z hmem⟩
  exact (hgen l 0 hmax).2 x hx

/-- Correctness of `GC0Dag.toLayered`: for every `d ≥ C.depth` and well-formed `C : GC0Dag n k`,
`(C.toLayered hk d)` computes the exact same Boolean function as `C`. -/
theorem GC0Dag.toLayered_eval {n k : Nat} (hk : 1 ≤ k) {d : Nat} (C : GC0Dag n k)
    (hwf : C.WellFormed) (hdep : C.depth ≤ d) (x : Fin n → Bool) :
    (C.toLayered hk d).eval x = C.eval x := by
  let ds := GC0Dag.depths C.gates
  let vals := GC0Dag.evalGates x C.gates []
  have hds_len : ds.length = C.gates.length := by
    dsimp only [ds, GC0Dag.depths]
    rw [foldl_append_length_gc0]; simp
  have hvals_len : vals.length = C.gates.length := by
    dsimp only [vals, GC0Dag.evalGates]
    rw [foldl_append_length_gc0]; simp
  have hprefix_take_ds : ∀ (j : Nat), j ≤ C.gates.length →
      ∀ (a : Nat), a < j →
        ((C.gates.take j).foldl (fun acc g => acc ++ [g.depth acc]) []).getD a 0 = ds.getD a 0 := by
    intro j hj a ha
    have haj : a < (C.gates.take j).length := by rw [List.length_take]; omega
    have hac : a < C.gates.length := lt_of_lt_of_le ha hj
    have h1 := foldl_append_getD_gc0 (fun acc (g : GC0Node n k) => g.depth acc) 0
      (C.gates.take j) [] a haj
    have h2 := foldl_append_getD_gc0 (fun acc (g : GC0Node n k) => g.depth acc) 0
      C.gates [] a hac
    simp only [List.length_nil, Nat.zero_add, List.take_take, Nat.min_eq_left (le_of_lt ha),
      List.getElem_take] at h1 h2
    change _ = ds.getD a 0
    rw [h1]
    exact h2.symm
  have hprefix_take_vals : ∀ (j : Nat), j ≤ C.gates.length →
      ∀ (a : Nat), a < j →
        ((C.gates.take j).foldl (fun acc g => acc ++ [g.eval x acc]) []).getD a false =
          vals.getD a false := by
    intro j hj a ha
    have haj : a < (C.gates.take j).length := by rw [List.length_take]; omega
    have hac : a < C.gates.length := lt_of_lt_of_le ha hj
    have h1 := foldl_append_getD_gc0 (fun acc (g : GC0Node n k) => g.eval x acc) false
      (C.gates.take j) [] a haj
    have h2 := foldl_append_getD_gc0 (fun acc (g : GC0Node n k) => g.eval x acc) false
      C.gates [] a hac
    simp only [List.length_nil, Nat.zero_add, List.take_take, Nat.min_eq_left (le_of_lt ha),
      List.getElem_take] at h1 h2
    change _ = vals.getD a false
    rw [h1]
    exact h2.symm
  have hds_prop : ∀ (j : Fin C.gates.length),
      1 ≤ ds.getD j.val 0 ∧ ds.getD j.val 0 ≤ C.depth := by
    intro j
    have hj_d : j.val < ds.length := hds_len.symm ▸ j.isLt
    have hget := foldl_append_getD_gc0 (fun acc (g : GC0Node n k) => g.depth acc) 0
      C.gates [] j.val j.isLt
    simp only [List.length_nil, Nat.zero_add] at hget
    have hpos : 1 ≤ ds.getD j.val 0 := by
      change 1 ≤ (C.gates.foldl (fun a g => a ++ [g.depth a]) []).getD j.val 0
      rw [hget]
      exact gc0Node_depth_pos _ _
    have hle : ds.getD j.val 0 ≤ C.depth := by
      have hmem : ds[j.val]'hj_d ∈ ds := List.getElem_mem hj_d
      have hmax := gc0Dag_le_foldl_max hmem (le_refl C.depth)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_d] using hmax
    exact ⟨hpos, hle⟩
  have hlayer_inv : ∀ (r : Nat), r ≤ d →
      let outLayer := LayeredGC0.evalLayers x
        ((List.range r).map (fun idx => gc0DagLayerAt hk ds C (idx + 1))) []
      outLayer.length = (if r = 0 then 0 else C.gates.length) ∧
      ∀ (i : Fin C.gates.length), ds.getD i.val 0 ≤ r →
        outLayer.getD i.val false = vals.getD i.val false := by
    intro r hr
    induction r with
    | zero =>
        simp only [List.range_zero, List.map_nil, LayeredGC0.evalLayers, List.length_nil,
          ↓reduceIte, true_and]
        intro i hi
        have hpos := (hds_prop i).1
        omega
    | succ r' ih =>
        obtain ⟨ih_len, ih_val⟩ := ih (Nat.le_of_succ_le hr)
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
        have hev_app : ∀ (ls₁ ls₂ : List (List (LayeredGNode n k))) (p : List Bool),
            LayeredGC0.evalLayers x (ls₁ ++ ls₂) p =
              LayeredGC0.evalLayers x ls₂ (LayeredGC0.evalLayers x ls₁ p) := by
          intro ls₁
          induction ls₁ with
          | nil => intro ls₂ p; rfl
          | cons l ls₁' ihl => intro ls₂ p; exact ihl ls₂ _
        rw [hev_app]
        set prevLayer := LayeredGC0.evalLayers x
          ((List.range r').map (fun idx => gc0DagLayerAt hk ds C (idx + 1))) []
        simp only [LayeredGC0.evalLayers]
        refine ⟨by simp [gc0DagLayerAt], ?_⟩
        intro i hi
        have hj_d : i.val < ds.length := hds_len.symm ▸ i.isLt
        have hds_eq1 : ds.getD i.val 1 = ds.getD i.val 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_d]
        let nextLayer := gc0DagLayerAt hk ds C (r' + 1)
        have hnext_lt : i.val < nextLayer.length := by simp [nextLayer, gc0DagLayerAt]
        have hget : (nextLayer.map (fun g => g.eval x prevLayer)).getD i.val false =
            (nextLayer[i.val]'hnext_lt).eval x prevLayer := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hnext_lt]; rfl
        rw [hget]
        dsimp only [nextLayer]
        unfold gc0DagLayerAt
        let fr := List.finRange C.gates.length
        have hfr : fr[i.val]'(by simp [fr]) = i := Fin.ext (by simp [fr])
        let mappedLayer : List (LayeredGNode n k) := fr.map (fun i =>
            let g := C.gates[i.val]
            let gd := ds.getD i.val 1
            if gd = r' + 1 then
              let mapped := g.inputs.map wireToLayerWire
              { inputs := mapped, gate := g.gate.castLen (List.length_map (f := wireToLayerWire)).symm }
            else if gd < r' + 1 then
              { inputs := [.prev i.val], gate := idGKGate k hk }
            else
              { inputs := [], gate := constGKGate 0 k false })
        have hmap_len : mappedLayer.length = nextLayer.length := rfl
        change (mappedLayer[i.val]'(hmap_len.symm ▸ hnext_lt)).eval x prevLayer = _
        dsimp only [mappedLayer]
        rw [List.getElem_map, hfr]
        rw [hds_eq1]
        by_cases heq : ds.getD i.val 0 = r' + 1
        · simp only [heq, ↓reduceIte]
          have hval_i := foldl_append_getD_gc0 (fun acc (g : GC0Node n k) => g.eval x acc) false
            C.gates [] i.val i.isLt
          simp only [List.length_nil, Nat.zero_add] at hval_i
          have hvals_eq : vals.getD i.val false =
              C.gates[i.val].eval x
                ((C.gates.take i.val).foldl (fun acc g => acc ++ [g.eval x acc]) []) := hval_i
          rw [hvals_eq]
          unfold LayeredGNode.eval GC0Node.eval
          dsimp only
          rw [GKGate.castLen_eval]
          congr 1
          ext j
          have hj_in : j.val < C.gates[i.val].inputs.length := j.isLt
          have hw_mem : C.gates[i.val].inputs[j.val] ∈ C.gates[i.val].inputs :=
            List.getElem_mem hj_in
          have hw_valid : C.gates[i.val].inputs[j.val].valid i.val = true :=
            List.all_eq_true.mp (hwf.2 i) _ hw_mem
          simp only [List.getElem_map]
          cases hw : C.gates[i.val].inputs[j.val]
          · rfl
          · rfl
          · rename_i idx'
            have hidx_lt : idx' < i.val := by
              rw [hw] at hw_valid; exact of_decide_eq_true hw_valid
            have hlt_d : ds.getD idx' 0 < ds.getD i.val 0 := by
              have hds_pre := foldl_append_getD_gc0 (fun acc (g : GC0Node n k) => g.depth acc) 0
                C.gates [] i.val i.isLt
              simp only [List.length_nil, Nat.zero_add] at hds_pre
              have hw_lt_node := wire_depth_lt_parent
                ((C.gates.take i.val).foldl (fun acc g => acc ++ [g.depth acc]) [])
                C.gates[i.val] (.gate idx') (hw ▸ hw_mem)
              change Wire.depth _ (.gate idx') < _ at hw_lt_node
              dsimp only [Wire.depth] at hw_lt_node
              rw [hprefix_take_ds i.val (le_of_lt i.isLt) idx' hidx_lt] at hw_lt_node
              change (C.gates.foldl (fun acc g => acc ++ [g.depth acc]) []).getD i.val 0 = _
                at hds_pre
              change ds.getD i.val 0 = _ at hds_pre
              omega
            have hidx_le_r : ds.getD idx' 0 ≤ r' := by omega
            have hprev_eq := ih_val ⟨idx', lt_trans hidx_lt i.isLt⟩ hidx_le_r
            have htake_eq := hprefix_take_vals i.val (le_of_lt i.isLt) idx' hidx_lt
            unfold GC0Node.eval Wire.eval at htake_eq
            simp only [wireToLayerWire, LayerWire.eval, Wire.eval, List.getD_eq_getElem?_getD]
            simpa [List.getD_eq_getElem?_getD] using hprev_eq.trans htake_eq.symm
        · have hlt : ds.getD i.val 0 < r' + 1 := lt_of_le_of_ne hi heq
          simp only [heq, hlt, ↓reduceIte]
          simp only [LayeredGNode.eval, idGKGate, LayerWire.eval, List.getElem_cons_zero]
          exact ih_val i (Nat.lt_succ_iff.mp hlt)
  have htop := hlayer_inv d (le_refl d)
  unfold GC0Dag.toLayered LayeredGC0.eval GC0Dag.eval
  dsimp only
  cases hco : C.output
  · rfl
  · rfl
  · rename_i idx
    have hwv : Wire.valid C.gates.length (.gate idx) = true := hco ▸ hwf.1
    have hidx : idx < C.gates.length := of_decide_eq_true hwv
    exact htop.2 ⟨idx, hidx⟩ (le_trans (hds_prop ⟨idx, hidx⟩).2 hdep)

/-- Well-formedness of `C.toLayered hk d` whenever `C.WellFormed` and `C.depth ≤ d`. -/
theorem GC0Dag.toLayered_wellFormed {n k : Nat} (hk : 1 ≤ k) {d : Nat} (C : GC0Dag n k)
    (hwf : C.WellFormed) (hdep : C.depth ≤ d) :
    (C.toLayered hk d).WellFormed := by
  let ds := GC0Dag.depths C.gates
  have hds_len : ds.length = C.gates.length := by
    dsimp only [ds, GC0Dag.depths]; rw [foldl_append_length_gc0]; simp
  have hds_pos : ∀ i : Fin C.gates.length, 1 ≤ ds.getD i.val 0 := fun i => by
    have hget := foldl_append_getD_gc0 (fun acc (g : GC0Node n k) => g.depth acc) 0
      C.gates [] i.val i.isLt
    simp only [List.length_nil, Nat.zero_add] at hget
    change 1 ≤ (C.gates.foldl (fun a g => a ++ [g.depth a]) []).getD i.val 0
    rw [hget]
    exact gc0Node_depth_pos _ _
  have hprefix_take_ds : ∀ (j : Nat), j ≤ C.gates.length →
      ∀ (a : Nat), a < j →
        ((C.gates.take j).foldl (fun acc g => acc ++ [g.depth acc]) []).getD a 0 = ds.getD a 0 := by
    intro j hj a ha
    have haj : a < (C.gates.take j).length := by rw [List.length_take]; omega
    have hac : a < C.gates.length := lt_of_lt_of_le ha hj
    have h1 := foldl_append_getD_gc0 (fun acc (g : GC0Node n k) => g.depth acc) 0
      (C.gates.take j) [] a haj
    have h2 := foldl_append_getD_gc0 (fun acc (g : GC0Node n k) => g.depth acc) 0
      C.gates [] a hac
    simp only [List.length_nil, Nat.zero_add, List.take_take, Nat.min_eq_left (le_of_lt ha),
      List.getElem_take] at h1 h2
    change _ = ds.getD a 0
    rw [h1]
    exact h2.symm
  have hlayer_len : ∀ lvl, (gc0DagLayerAt hk ds C lvl).length = C.gates.length := fun lvl => by
    simp [gc0DagLayerAt]
  have hrange_pw : ∀ m : Nat, (List.range m).Pairwise (· < ·) := by
    intro m
    induction m with
    | zero => exact List.Pairwise.nil
    | succ m' ih =>
        rw [List.range_succ]
        exact List.pairwise_append.mpr ⟨ih, List.pairwise_singleton _ _,
          fun a ha _ hb => by rw [List.mem_singleton.mp hb]; exact List.mem_range.mp ha⟩
  have hlayer_valid : ∀ (ls : List Nat) (prevW : Nat),
      ls.Pairwise (· < ·) →
      (∀ r ls', ls = r :: ls' → (r = 0 ∧ prevW = 0) ∨ (1 ≤ r ∧ prevW = C.gates.length)) →
      LayeredGC0.layersValid (ls.map (fun idx => gc0DagLayerAt hk ds C (idx + 1))) prevW := by
    intro ls
    induction ls with
    | nil => intro _ _ _; trivial
    | cons r ls' ih =>
        intro prevW hpw_ls hr
        simp only [List.map_cons]
        refine ⟨?_, ?_⟩
        · intro g hg
          unfold gc0DagLayerAt at hg
          rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
          have hj_d : i.val < ds.length := hds_len.symm ▸ i.isLt
          have hds_eq1 : ds.getD i.val 1 = ds.getD i.val 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_d]
          have hpos_i := hds_pos i
          rcases hr r ls' rfl with ⟨rfl, rfl⟩ | ⟨hr1, rfl⟩
          · dsimp only
            by_cases heq : ds.getD i.val 1 = 0 + 1
            · simp only [heq, ↓reduceIte]
              unfold LayeredGNode.valid
              rw [List.all_eq_true]
              intro w hw_mem
              rcases List.mem_map.mp hw_mem with ⟨w0, hw0_mem, rfl⟩
              cases hw0 : w0
              · rfl
              · rfl
              · rename_i idx'
                exfalso
                have hvalid_w := List.all_eq_true.mp (hwf.2 i) w0 hw0_mem
                rw [hw0] at hvalid_w
                have hidx' : idx' < i.val := of_decide_eq_true hvalid_w
                have hds_pre := foldl_append_getD_gc0 (fun acc (g : GC0Node n k) => g.depth acc) 0
                  C.gates [] i.val i.isLt
                simp only [List.length_nil, Nat.zero_add] at hds_pre
                have hw_lt := wire_depth_lt_parent
                  ((C.gates.take i.val).foldl (fun acc g => acc ++ [g.depth acc]) [])
                  C.gates[i.val] (.gate idx') (hw0 ▸ hw0_mem)
                change Wire.depth _ (.gate idx') < _ at hw_lt
                dsimp only [Wire.depth] at hw_lt
                rw [hprefix_take_ds i.val (le_of_lt i.isLt) idx' hidx'] at hw_lt
                change (C.gates.foldl (fun acc g => acc ++ [g.depth acc]) []).getD i.val 0 = _
                  at hds_pre
                change ds.getD i.val 0 = _ at hds_pre
                have hpos_idx := hds_pos ⟨idx', lt_trans hidx' i.isLt⟩
                dsimp only at hpos_idx
                omega
            · have hnot_lt : ¬ (ds.getD i.val 1 < 0 + 1) := by omega
              simp only [heq, hnot_lt, ↓reduceIte]
              rfl
          · dsimp only
            by_cases heq : ds.getD i.val 1 = r + 1
            · simp only [heq, ↓reduceIte]
              unfold LayeredGNode.valid
              rw [List.all_eq_true]
              intro w hw_mem
              rcases List.mem_map.mp hw_mem with ⟨w0, hw0_mem, rfl⟩
              cases hw0 : w0
              · rfl
              · rfl
              · rename_i idx'
                have hvalid_w := List.all_eq_true.mp (hwf.2 i) w0 hw0_mem
                rw [hw0] at hvalid_w
                have hidx' : idx' < i.val := of_decide_eq_true hvalid_w
                exact decide_eq_true (lt_trans hidx' i.isLt)
            · by_cases hlt : ds.getD i.val 1 < r + 1
              · simp only [heq, hlt, ↓reduceIte]
                simp [LayeredGNode.valid]
              · simp only [heq, hlt, ↓reduceIte]
                rfl
        · obtain ⟨hrel_hd, hpw_tl⟩ := List.pairwise_cons.mp hpw_ls
          apply ih (gc0DagLayerAt hk ds C (r + 1)).length hpw_tl
          intro r2 ls2 heq
          subst heq
          right
          exact ⟨by have := hrel_hd r2 List.mem_cons_self; omega, hlayer_len (r + 1)⟩
  refine ⟨?_, ?_⟩
  · apply hlayer_valid (List.range d) 0 (hrange_pw d)
    intro r ls' hrs
    cases d with
    | zero => simp at hrs
    | succ d' =>
        left
        have hhead : (List.range (d' + 1)).head? = some 0 := by
          rw [List.range_succ_eq_map]; rfl
        rw [hrs] at hhead
        injection hhead with hr0
        exact ⟨hr0, rfl⟩
  · unfold GC0Dag.toLayered
    dsimp only
    cases hco : C.output
    · trivial
    · trivial
    · rename_i idx
      have hwv : Wire.valid C.gates.length (.gate idx) = true := hco ▸ hwf.1
      have hidx : idx < C.gates.length := of_decide_eq_true hwv
      have hcpos : 1 ≤ C.depth := by
        have hmem : ds[0]'(by omega) ∈ ds := List.getElem_mem (by omega)
        have hle := gc0Dag_le_foldl_max hmem (le_refl C.depth)
        have h0 := hds_pos ⟨0, by omega⟩
        dsimp only at h0
        have heq0 : ds[0]'(by omega) = ds.getD 0 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < ds.length)]
        omega
      have hd_pos : 1 ≤ d := le_trans hcpos hdep
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
      have hlast_app : ∀ {α : Type} (xs : List α) (y dflt : α),
          (xs ++ [y]).getLastD dflt = y := by
        intro _ xs y dflt
        induction xs with
        | nil => rfl
        | cons a xs ih =>
            cases xs <;> simp_all [List.getLastD]
      rw [hlast_app]
      simp only [wireToLayerWire, gc0DagLayerAt, List.length_map, List.length_finRange]
      exact hidx

/-- Bottom-layer gate in a hybrid circuit `GC⁰_d(k) ◦ {AND, OR}_w`: either an `AND` term (`Term n`)
or an `OR` clause (`Clause n`). -/
inductive BottomGate (n : Nat) where
  -- Bottom `AND` term (must feed `orlike` `G(k)` gates).
  | andTerm (t : Term n)
  -- Bottom `OR` clause (must feed `andlike` `G(k)` gates).
  | orClause (c : Clause n)
  deriving DecidableEq, Repr

/-- Evaluates a `BottomGate` on `x : Fin n → Bool`. -/
def BottomGate.eval {n : Nat} (x : Fin n → Bool) : BottomGate n → Bool
  | .andTerm t => Term.eval t x
  | .orClause c => Clause.eval c x

/-- Number of literals (bottom fan-in / width) of a `BottomGate`. -/
def BottomGate.width {n : Nat} : BottomGate n → Nat
  | .andTerm t => t.length
  | .orClause c => c.length

/-- Polarity discipline from `Kumar '23` Section 2.3: `andTerm` matches `orlike`, and `orClause`
matches `andlike`. -/
def BottomGate.matchesPolarity {n : Nat} (pol : GC0Polarity) : BottomGate n → Bool
  | .andTerm _ => match pol with | .orlike => true | .andlike => false
  | .orClause _ => match pol with | .orlike => false | .andlike => true

/-- Restricts a `Clause n` under `ρ : Restr n` via De Morgan duality to `Term.restrict`:
returns `none` if `c|_ρ ≡ true` (some literal satisfied), or `some c'` with `c'.length ≤ c.length`. -/
def clauseRestrict {n : Nat} (c : Clause n) (ρ : Restr n) : Option (Clause n) :=
  (Term.restrict (Clause.negateToTerm c) ρ).map Clause.negateToTerm

private theorem lit_negate_negate {n : Nat} (l : Lit n) : l.negate.negate = l := by
  cases l; simp [Lit.negate]

private theorem clause_negateToTerm_negateToTerm {n : Nat} (c : Clause n) :
    Clause.negateToTerm (Clause.negateToTerm c) = c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [Clause.negateToTerm, List.map_cons, lit_negate_negate] at ih ⊢
      exact congrArg (l :: ·) ih

/-- `clauseRestrict` preserves evaluation under `applyRestr ρ x` and never increases clause width. -/
theorem clauseRestrict_spec {n : Nat} (c : Clause n) (ρ : Restr n) :
    (clauseRestrict c ρ = none → ∀ x, Clause.eval c (applyRestr ρ x) = true) ∧
    (∀ c', clauseRestrict c ρ = some c' →
      c'.length ≤ c.length ∧ ∀ x, c'.eval x = Clause.eval c (applyRestr ρ x)) := by
  unfold clauseRestrict
  cases ht : Term.restrict (Clause.negateToTerm c) ρ with
  | none =>
      refine ⟨fun _ x => ?_, fun _ h => by simp at h⟩
      have hev := Term.eval_applyRestr_of_restrict_none (Clause.negateToTerm c) ρ ht x
      rw [Clause.eval_negateToTerm] at hev
      cases hcx : Clause.eval c (applyRestr ρ x) <;> simp_all
  | some lits =>
      refine ⟨fun h => by simp at h, fun c' hc' => ?_⟩
      simp only [Option.map_some, Option.some.injEq] at hc'
      subst hc'
      have hspec := Term.restrict_some_spec (Clause.negateToTerm c) ρ lits ht
      refine ⟨?_, fun x => ?_⟩
      · simpa [Clause.negateToTerm] using hspec.2.2.1
      · have hev := Term.eval_applyRestr_of_restrict_some (Clause.negateToTerm c) ρ lits ht x
        have hdual : Clause.negateToTerm (Clause.negateToTerm lits) = lits :=
          clause_negateToTerm_negateToTerm lits
        have hc_ev : Clause.eval (Clause.negateToTerm lits) x = !(Term.eval lits x) := by
          have := Clause.eval_negateToTerm (Clause.negateToTerm lits) x
          rw [hdual] at this
          cases h1 : Clause.eval (Clause.negateToTerm lits) x <;> simp_all
        rw [hc_ev, ← hev, Clause.eval_negateToTerm]
        simp

/-- Restricts a `BottomGate`: returns `Sum.inl constBool` when forced constant, or `Sum.inr b'`
preserving polarity match and width `≤ b.width`. -/
def BottomGate.restrictEval {n : Nat} (ρ : Restr n) : BottomGate n → Sum Bool (BottomGate n)
  | .andTerm t =>
      match Term.restrict t ρ with
      | none => Sum.inl false
      | some t' => Sum.inr (.andTerm t')
  | .orClause c =>
      match clauseRestrict c ρ with
      | none => Sum.inl true
      | some c' => Sum.inr (.orClause c')

/-- Correctness of `BottomGate.restrictEval`. -/
theorem BottomGate.restrictEval_sound {n : Nat} (ρ : Restr n) (x : Fin n → Bool)
    (b : BottomGate n) :
    (match b.restrictEval ρ with
    | Sum.inl c => c
    | Sum.inr b' => b'.eval x) = b.eval (applyRestr ρ x) := by
  cases b with
  | andTerm t =>
      simp only [BottomGate.restrictEval, BottomGate.eval]
      cases ht : Term.restrict t ρ with
      | none => exact (Term.eval_applyRestr_of_restrict_none t ρ ht x).symm
      | some t' => exact (Term.eval_applyRestr_of_restrict_some t ρ t' ht x).symm
  | orClause c =>
      simp only [BottomGate.restrictEval, BottomGate.eval]
      cases hc : clauseRestrict c ρ with
      | none => exact ((clauseRestrict_spec c ρ).1 hc x).symm
      | some c' => exact (clauseRestrict_spec c ρ).2 c' hc |>.2 x

/-- Depth-2 `G(k) ◦ {AND, OR}_w` subcircuit (`HybridBaseNode`): a `GKGate` fed by polarity-matched
`BottomGate`s (`andTerm` under `orlike`, `orClause` under `andlike`). -/
structure HybridBaseNode (n k : Nat) where
  -- Bottom `{AND, OR}` gates feeding this `G(k)` gate.
  bottoms : List (BottomGate n)
  -- Top `G(k)` gate evaluated over `bottoms`.
  gate : GKGate bottoms.length k
  -- Enforces Kumar's polarity restriction (`AND` under `orlike`, `OR` under `andlike`).
  polarity_match : bottoms.all (BottomGate.matchesPolarity gate.polarity) = true

/-- Evaluates a `HybridBaseNode` on `x : Fin n → Bool`. -/
def HybridBaseNode.eval {n k : Nat} (x : Fin n → Bool) (h : HybridBaseNode n k) : Bool :=
  h.gate.eval (fun j => ((h.bottoms[j.val]'j.isLt)).eval x)

/-- Maximum bottom width `w` of a `HybridBaseNode`. -/
def HybridBaseNode.HasWidth {n k : Nat} (w : Nat) (h : HybridBaseNode n k) : Prop :=
  ∀ b ∈ h.bottoms, b.width ≤ w

/-- Converting a `HybridBaseNode` of polarity `orlike` directly extracts its `Term n` list (`DNF`). -/
def HybridBaseNode.toTerms {n k : Nat} (h : HybridBaseNode n k) : List (Term n) :=
  h.bottoms.map (fun b => match b with | .andTerm t => t | .orClause c => c)

/-- Restricting a `HybridBaseNode` under `ρ : Restr n` keeps all unresolved `BottomGate`s while
folding constant (`true`/`false`) bottom gates directly into the `G(k)` gate via `restrictList`. -/
def HybridBaseNode.restrict {n k : Nat} (ρ : Restr n) (h : HybridBaseNode n k) :
    HybridBaseNode n k :=
  let evals := (List.finRange h.bottoms.length).map (fun j =>
    (j, ((h.bottoms[j.val]'j.isLt)).restrictEval ρ))
  let livePairs := evals.filter (fun p => match p.2 with | Sum.inr _ => true | Sum.inl _ => false)
  let liveIdxs : List (Fin h.bottoms.length) := livePairs.map Prod.fst
  let liveBots : List (BottomGate n) :=
    livePairs.map (fun p => match p.2 with | Sum.inr b' => b' | Sum.inl _ => .andTerm [])
  let fixVal : Fin h.bottoms.length → Bool := fun j =>
    match ((h.bottoms[j.val]'j.isLt)).restrictEval ρ with
    | Sum.inl c => c
    | Sum.inr _ => false
  have hnd : liveIdxs.Nodup := by
    have hnd_e : (evals.map Prod.fst).Nodup := by
      have hm : evals.map Prod.fst = List.finRange h.bottoms.length := by
        simp [evals, List.map_map, Function.comp_def]
      rw [hm]
      exact List.nodup_finRange _
    exact List.Sublist.nodup (List.Sublist.map Prod.fst List.filter_sublist) hnd_e
  have hlen : liveIdxs.length = liveBots.length := by simp [liveBots, liveIdxs]
  let g_cast := (h.gate.restrictList liveIdxs hnd fixVal).castLen hlen
  { bottoms := liveBots
    gate := g_cast
    polarity_match := by
      have hpol : g_cast.polarity = h.gate.polarity := GKGate.castLen_polarity hlen _
      rw [hpol, List.all_eq_true]
      intro b hb
      rcases List.mem_map.mp hb with ⟨p, hp_mem, rfl⟩
      have hp' := List.mem_filter.mp hp_mem
      rcases List.mem_map.mp hp'.1 with ⟨j, _, hj_eq⟩
      rw [← hj_eq] at hp' ⊢
      have hmatch := List.all_eq_true.mp h.polarity_match
        (h.bottoms[j.val]'j.isLt) (List.getElem_mem j.isLt)
      dsimp only at hp' ⊢
      cases hb_orig : h.bottoms[j.val]'j.isLt with
      | andTerm t =>
          rw [hb_orig] at hmatch hp'
          simp only [BottomGate.restrictEval] at hp' ⊢
          cases ht : Term.restrict t ρ with
          | none => rw [ht] at hp'; simp at hp'
          | some t' => exact hmatch
      | orClause c =>
          rw [hb_orig] at hmatch hp'
          simp only [BottomGate.restrictEval] at hp' ⊢
          cases hc : clauseRestrict c ρ with
          | none => rw [hc] at hp'; simp at hp'
          | some c' => exact hmatch }

/-- Semantic preservation of `HybridBaseNode.restrict` under `applyRestr ρ x`. -/
theorem HybridBaseNode.restrict_eval {n k : Nat} (ρ : Restr n) (h : HybridBaseNode n k)
    (x : Fin n → Bool) :
    (h.restrict ρ).eval x = h.eval (applyRestr ρ x) := by
  unfold HybridBaseNode.restrict HybridBaseNode.eval
  dsimp only
  rw [GKGate.castLen_eval, GKGate.restrictList_eval]
  congr 1
  ext i
  set evals := (List.finRange h.bottoms.length).map (fun j =>
    (j, ((h.bottoms[j.val]'j.isLt)).restrictEval ρ))
  set livePairs := evals.filter (fun p => match p.2 with | Sum.inr _ => true | Sum.inl _ => false)
  set liveIdxs := livePairs.map Prod.fst
  unfold expandAlongEmb
  cases hfind : (List.finRange liveIdxs.length).find? (fun j => decide (liveIdxs[j.val] = i)) with
  | some j =>
      have hsat_dec : decide (liveIdxs[j.val] = i) = true := (List.find?_eq_some_iff_append.mp hfind).1
      have hsat : liveIdxs[j.val] = i := of_decide_eq_true hsat_dec
      have hj_p : j.val < livePairs.length := by simpa [liveIdxs] using j.isLt
      have hmem_p : livePairs[j.val] ∈ livePairs := List.getElem_mem hj_p
      have hfst : livePairs[j.val].1 = i := by simpa [liveIdxs, List.getElem_map] using hsat
      have heval_mem : livePairs[j.val] ∈ evals := (List.mem_filter.mp hmem_p).1
      rcases List.mem_map.mp heval_mem with ⟨i', _, hi'_eq⟩
      have hi_eq : i' = i := by
        have := congrArg Prod.fst hi'_eq
        dsimp only at this
        rw [hfst] at this
        exact this
      subst hi_eq
      have hsnd : livePairs[j.val].2 = ((h.bottoms[i'.val]'i'.isLt)).restrictEval ρ := by
        rw [← hi'_eq]
      have hflt : (match livePairs[j.val].2 with | Sum.inr _ => true | Sum.inl _ => false) = true :=
        (List.mem_filter.mp hmem_p).2
      simp only [List.getElem_map]
      cases hres : ((h.bottoms[i'.val]'i'.isLt)).restrictEval ρ with
      | inl c => rw [hsnd, hres] at hflt; cases hflt
      | inr b' =>
          have hsnd' : livePairs[j.val].2 = Sum.inr b' := hsnd.trans hres
          rw [hsnd']
          have hsound := BottomGate.restrictEval_sound ρ x (h.bottoms[i'.val]'i'.isLt)
          rw [hres] at hsound
          exact hsound
  | none =>
      have hnone := List.find?_eq_none.mp hfind
      dsimp only
      cases hres : ((h.bottoms[i.val]'i.isLt)).restrictEval ρ with
      | inl c =>
          have hsound := BottomGate.restrictEval_sound ρ x (h.bottoms[i.val]'i.isLt)
          rw [hres] at hsound
          exact hsound
      | inr b' =>
          exfalso
          have hmem_e : (i, Sum.inr b') ∈ evals :=
            List.mem_map.mpr ⟨i, List.mem_finRange i, by simp [hres]⟩
          have hmem_p : (i, Sum.inr b') ∈ livePairs := List.mem_filter.mpr ⟨hmem_e, rfl⟩
          have hmem_idx : i ∈ liveIdxs := List.mem_map.mpr ⟨(i, Sum.inr b'), hmem_p, rfl⟩
          obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem_idx
          have hbad := hnone ⟨j, hj⟩ (List.mem_finRange _)
          simp [hjeq] at hbad

/-- Preserves bottom width bound `≤ w` under `HybridBaseNode.restrict`. -/
theorem HybridBaseNode.restrict_hasWidth {n k w : Nat} (ρ : Restr n) (h : HybridBaseNode n k)
    (hw : h.HasWidth w) : (h.restrict ρ).HasWidth w := by
  intro b hb
  unfold HybridBaseNode.restrict at hb
  rcases List.mem_map.mp hb with ⟨p, hp_mem, rfl⟩
  have hp' := List.mem_filter.mp hp_mem
  rcases List.mem_map.mp hp'.1 with ⟨j, _, hj_eq⟩
  rw [← hj_eq] at hp' ⊢
  dsimp only at hp' ⊢
  have hwj := hw (h.bottoms[j.val]'j.isLt) (List.getElem_mem j.isLt)
  cases hb_orig : h.bottoms[j.val]'j.isLt with
  | andTerm t =>
      rw [hb_orig] at hp' hwj
      simp only [BottomGate.restrictEval] at hp' ⊢
      cases ht : Term.restrict t ρ with
      | none => simp [ht] at hp'
      | some t' =>
          dsimp only [BottomGate.width] at hwj ⊢
          exact le_trans (Term.restrict_some_spec t ρ t' ht).2.2.1 hwj
  | orClause c =>
      rw [hb_orig] at hp' hwj
      simp only [BottomGate.restrictEval] at hp' ⊢
      cases hc : clauseRestrict c ρ with
      | none => simp [hc] at hp'
      | some c' =>
          dsimp only [BottomGate.width] at hwj ⊢
          exact le_trans ((clauseRestrict_spec c ρ).2 c' hc).1 hwj

/-- Layered hybrid circuit `GC⁰_d(k) ◦ {AND, OR}_w` (`d = upperLayers.length + 1 ≥ 1`):
`baseLayer` holds `G(k) ◦ {AND, OR}_w` subcircuits at distance 2 from inputs, and `upperLayers`
holds `d - 1` strictly layered `G(k)` layers above `baseLayer`. -/
structure HybridGC0 (n k : Nat) where
  -- Bottom depth-2 `G(k) ◦ {AND, OR}_w` layer.
  baseLayer : List (HybridBaseNode n k)
  -- Upper `G(k)` layers (`upperLayers.length + 1` total `G(k)` layers).
  upperLayers : List (List (LayeredGNode n k))
  -- Output wire reading from the topmost layer (`baseLayer` when `upperLayers = []`).
  output : LayerWire n

/-- Number of `G(k)` layers in `HybridGC0` (`upperLayers.length + 1`). -/
def HybridGC0.depth {n k : Nat} (C : HybridGC0 n k) : Nat := C.upperLayers.length + 1

/-- Effective size of `HybridGC0` (`Kumar '23`, Section 4.4): total number of `G(k)` gates at
distance `≥ 2` from inputs (`baseLayer.length + sum (upperLayers.map List.length)`). -/
def HybridGC0.effectiveSize {n k : Nat} (C : HybridGC0 n k) : Nat :=
  C.baseLayer.length + (C.upperLayers.map List.length).sum

/-- Evaluates a `HybridGC0` circuit on `x : Fin n → Bool`. -/
def HybridGC0.eval {n k : Nat} (C : HybridGC0 n k) (x : Fin n → Bool) : Bool :=
  let baseVals := C.baseLayer.map (fun h => h.eval x)
  let topVals := LayeredGC0.evalLayers x C.upperLayers baseVals
  C.output.eval x topVals

/-- Every `HybridBaseNode` in `C.baseLayer` has bottom width `≤ w`. -/
def HybridGC0.HasWidth {n k : Nat} (w : Nat) (C : HybridGC0 n k) : Prop :=
  ∀ h ∈ C.baseLayer, h.HasWidth w

/-- Well-formedness of a `HybridGC0`. -/
def HybridGC0.WellFormed {n k : Nat} (C : HybridGC0 n k) : Prop :=
  LayeredGC0.layersValid C.upperLayers C.baseLayer.length ∧
  (match C.output with
  | .prev idx =>
      match C.upperLayers with
      | [] => idx < C.baseLayer.length
      | _ => idx < (C.upperLayers.getLastD []).length
  | _ => True)

/-- Compiles any single `LayeredGNode` reading only constants/literals into a width-`1`
`HybridBaseNode` (`orlike` reads `AND_1` terms, `andlike` reads `OR_1` clauses, constants folded
into `GKGate`). -/
def layeredGNodeToHybridBase {n k : Nat} (g : LayeredGNode n k) : HybridBaseNode n k :=
  let livePairs := (List.finRange g.inputs.length).filterMap (fun j =>
    match g.inputs[j.val]'j.isLt with
    | .lit l =>
        let b := match g.gate.polarity with
          | .orlike => BottomGate.andTerm [l]
          | .andlike => BottomGate.orClause [l]
        some (j, b)
    | .const _ => none
    | .prev _ => none)
  let liveIdxs := livePairs.map Prod.fst
  let liveBots := livePairs.map Prod.snd
  let fixVal : Fin g.inputs.length → Bool := fun j =>
    match g.inputs[j.val]'j.isLt with
    | .const c => c
    | .lit _ => false
    | .prev _ => false
  have hnd : liveIdxs.Nodup := by
    have hnd_fr : (List.finRange g.inputs.length).Nodup := List.nodup_finRange _
    have hinj : ∀ (l : List (Fin g.inputs.length)), l.Nodup →
        (l.filterMap (fun j =>
          match g.inputs[j.val]'j.isLt with
          | .lit _ => some j
          | .const _ => none
          | .prev _ => none)).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons a ls ih =>
          have ⟨ha_not, hls⟩ := List.nodup_cons.mp hl
          simp only [List.filterMap_cons]
          cases hinp : g.inputs[a.val]'a.isLt
          · exact ih hls
          · refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hls⟩
            rcases List.mem_filterMap.mp hmem with ⟨b, hb_mem, hb_eq⟩
            cases hbinp : g.inputs[b.val]'b.isLt
            · simp [hbinp] at hb_eq
            · rw [hbinp] at hb_eq
              injection hb_eq with hab
              subst hab
              exact ha_not hb_mem
            · simp [hbinp] at hb_eq
          · exact ih hls
    have hfm : liveIdxs = (List.finRange g.inputs.length).filterMap (fun j =>
        match g.inputs[j.val]'j.isLt with
        | .lit _ => some j
        | .const _ => none
        | .prev _ => none) := by
      dsimp only [liveIdxs, livePairs]
      clear hinj hnd_fr
      induction List.finRange g.inputs.length with
      | nil => rfl
      | cons a ls ih =>
          simp only [List.filterMap_cons]
          cases g.inputs[a.val]'a.isLt <;> simp [ih]
    rw [hfm]
    exact hinj _ hnd_fr
  have hlen : liveIdxs.length = liveBots.length := by simp [liveBots, liveIdxs]
  let g_cast := (g.gate.restrictList liveIdxs hnd fixVal).castLen hlen
  { bottoms := liveBots
    gate := g_cast
    polarity_match := by
      have hpol : g_cast.polarity = g.gate.polarity := GKGate.castLen_polarity hlen _
      rw [hpol, List.all_eq_true]
      intro b hb
      rcases List.mem_map.mp hb with ⟨p, hp_mem, rfl⟩
      rcases List.mem_filterMap.mp hp_mem with ⟨j, _, hj_eq⟩
      cases hj_w : g.inputs[j.val]'j.isLt
      · simp [hj_w] at hj_eq
      · rw [hj_w] at hj_eq
        injection hj_eq with hp_eq
        rw [← hp_eq]
        cases g.gate.polarity <;> rfl
      · simp [hj_w] at hj_eq }

/-- Evaluation and width-`1` preservation for `layeredGNodeToHybridBase` when `g` has no `.prev`
wires (`g.valid 0 = true`). -/
theorem layeredGNodeToHybridBase_eval {n k : Nat} (g : LayeredGNode n k)
    (hg : g.valid 0 = true) (x : Fin n → Bool) (prevVals : List Bool) :
    (layeredGNodeToHybridBase g).eval x = g.eval x prevVals ∧
    (layeredGNodeToHybridBase g).HasWidth 1 := by
  refine ⟨?_, ?_⟩
  · unfold layeredGNodeToHybridBase HybridBaseNode.eval LayeredGNode.eval
    dsimp only
    rw [GKGate.castLen_eval, GKGate.restrictList_eval]
    congr 1
    ext i
    set livePairs := (List.finRange g.inputs.length).filterMap (fun j =>
      match g.inputs[j.val]'j.isLt with
      | .lit l =>
          some (j, match g.gate.polarity with
            | .orlike => BottomGate.andTerm [l]
            | .andlike => BottomGate.orClause [l])
      | .const _ => none
      | .prev _ => none)
    set liveIdxs := livePairs.map Prod.fst
    unfold expandAlongEmb
    cases hfind : (List.finRange liveIdxs.length).find? (fun j => decide (liveIdxs[j.val] = i)) with
    | some j =>
        have hsat_dec : decide (liveIdxs[j.val] = i) = true := (List.find?_eq_some_iff_append.mp hfind).1
        have hsat : liveIdxs[j.val] = i := of_decide_eq_true hsat_dec
        have hj_p : j.val < livePairs.length := by simpa [liveIdxs] using j.isLt
        have hmem_p : livePairs[j.val] ∈ livePairs := List.getElem_mem hj_p
        rcases List.mem_filterMap.mp hmem_p with ⟨i', _, hi'_eq⟩
        have hi_eq : i' = i := by
          cases hi_w : g.inputs[i'.val]'i'.isLt
          · simp [hi_w] at hi'_eq
          · rw [hi_w] at hi'_eq
            injection hi'_eq with hp_eq
            have hfst : livePairs[j.val].1 = i := by simpa [liveIdxs] using hsat
            have h1 := congrArg Prod.fst hp_eq
            rw [hfst] at h1
            exact h1
          · simp [hi_w] at hi'_eq
        subst hi_eq
        cases hi_w : g.inputs[i'.val]'i'.isLt
        · simp [hi_w] at hi'_eq
        · rename_i l
          rw [hi_w] at hi'_eq
          injection hi'_eq with hp_eq
          let liveBots := livePairs.map Prod.snd
          have hbot : liveBots[j.val]'(by simp [liveBots]; exact hj_p) =
              (match g.gate.polarity with
                | .orlike => BottomGate.andTerm [l]
                | .andlike => BottomGate.orClause [l]) := by
            simp [liveBots, ← hp_eq]
          change (BottomGate.eval x (liveBots[j.val]'(by simp [liveBots]; exact hj_p))) = _
          simp only [hbot]
          cases g.gate.polarity <;> simp [BottomGate.eval, LayerWire.eval, Term.eval, Clause.eval]
        · simp [hi_w] at hi'_eq
    | none =>
        have hnone := List.find?_eq_none.mp hfind
        dsimp only
        have hival : (match g.inputs[i.val]'i.isLt with
            | .prev idx => decide (idx < 0)
            | _ => true) = true :=
          List.all_eq_true.mp hg (g.inputs[i.val]'i.isLt) (List.getElem_mem i.isLt)
        cases hi_w : g.inputs[i.val]'i.isLt
        · rfl
        · rename_i l
          exfalso
          have hmem_p : (i, match g.gate.polarity with
              | .orlike => BottomGate.andTerm [l]
              | .andlike => BottomGate.orClause [l]) ∈ livePairs :=
            List.mem_filterMap.mpr ⟨i, List.mem_finRange i, by simp [hi_w]⟩
          have hmem_idx : i ∈ liveIdxs := List.mem_map.mpr ⟨_, hmem_p, rfl⟩
          obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem_idx
          have hbad := hnone ⟨j, hj⟩ (List.mem_finRange _)
          simp [hjeq] at hbad
        · rename_i idx
          rw [hi_w] at hival; simp at hival
  · intro b hb
    unfold layeredGNodeToHybridBase at hb
    rcases List.mem_map.mp hb with ⟨p, hp_mem, rfl⟩
    rcases List.mem_filterMap.mp hp_mem with ⟨j, _, hj_eq⟩
    cases hj_w : g.inputs[j.val]'j.isLt
    · simp [hj_w] at hj_eq
    · rw [hj_w] at hj_eq
      injection hj_eq with hp_eq
      rw [← hp_eq]
      cases g.gate.polarity <;> simp [BottomGate.width]
    · simp [hj_w] at hj_eq

/-- Embeds any well-formed `LayeredGC0` of depth `d ≥ 1` (`C.layers = l0 :: rest`) into an
equivalent width-`1` `HybridGC0` (`GC⁰_d(k) ◦ {AND, OR}_1`) of identical depth and effective size
`≤ C.gateCount`. -/
def LayeredGC0.toHybrid {n k : Nat} (C : LayeredGC0 n k) : HybridGC0 n k :=
  match C.layers with
  | [] =>
      { baseLayer := []
        upperLayers := []
        output := match C.output with | .prev _ => .const false | w => w }
  | l0 :: rest =>
      { baseLayer := l0.map layeredGNodeToHybridBase
        upperLayers := rest
        output := C.output }

/-- Semantics and width-`1` preservation for `LayeredGC0.toHybrid`. -/
theorem LayeredGC0.toHybrid_spec {n k : Nat} (C : LayeredGC0 n k) (hwf : C.WellFormed)
    (hne : C.layers ≠ []) :
    C.toHybrid.depth = C.depth ∧
    C.toHybrid.effectiveSize = C.gateCount ∧
    C.toHybrid.HasWidth 1 ∧
    C.toHybrid.WellFormed ∧
    ∀ x : Fin n → Bool, C.toHybrid.eval x = C.eval x := by
  rcases List.exists_cons_of_ne_nil hne with ⟨l0, rest, hlayers⟩
  have hwf' : LayeredGC0.layersValid (l0 :: rest) 0 ∧
      (match C.output with
      | .prev idx => idx < ((l0 :: rest).getLastD []).length
      | _ => True) := by
    simpa [LayeredGC0.WellFormed, hlayers] using hwf
  unfold LayeredGC0.toHybrid
  rw [hlayers]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [HybridGC0.depth, LayeredGC0.depth, hlayers]
  · simp [HybridGC0.effectiveSize, LayeredGC0.gateCount, hlayers]
  · intro h hh
    rcases List.mem_map.mp hh with ⟨g, hg, rfl⟩
    exact (layeredGNodeToHybridBase_eval g (hwf'.1.1 g hg) (fun _ => false) []).2
  · refine ⟨?_, ?_⟩
    · simpa [HybridGC0.WellFormed, List.length_map] using hwf'.1.2
    · cases hout : C.output
      · trivial
      · trivial
      · rename_i idx
        have hlast := hwf'.2
        rw [hout] at hlast
        cases rest with
        | nil => simpa [List.length_map] using hlast
        | cons l1 rs => simpa using hlast
  · intro x
    unfold HybridGC0.eval LayeredGC0.eval
    rw [hlayers]
    dsimp only [LayeredGC0.evalLayers]
    congr 2
    rw [List.map_map]
    apply List.map_congr_left
    intro g hg
    exact (layeredGNodeToHybridBase_eval g (hwf'.1.1 g hg) x []).1


/-! ## Section 3: Signed `LTF` Balance (`balance? : Option Nat`) & Repaired `Thm 51` (`TC⁰(k) ⊆ GC⁰(k)`) -/

/-- Boolean-to-`{±1}` conversion used in `Kumar '23` (`false ↦ +1`, `true ↦ -1`). -/
def boolPM1 (b : Bool) : Int := if b then -1 else 1

/-- Linear threshold gate over `{±1}^n` (`Kumar '23`, Definition 11): evaluates to `true` (`-1`)
iff `∑_{i < n} weights i * boolPM1 (x i) < threshold`. -/
structure SignedLTF (n : Nat) where
  -- Integer weights on the `n` input coordinates.
  weights : Fin n → Int
  -- Integer threshold (`true` when `∑ w_i (-1)^{x_i} < threshold`).
  threshold : Int

/-- Evaluates the signed linear form `∑_{i < n} weights i * boolPM1 (x i)`. -/
def SignedLTF.weightedSum {n : Nat} (g : SignedLTF n) (x : Fin n → Bool) : Int :=
  ((List.finRange n).map (fun i => g.weights i * boolPM1 (x i))).sum

/-- Boolean output of `SignedLTF`: `true` iff `g.weightedSum x < g.threshold`. -/
def SignedLTF.eval {n : Nat} (g : SignedLTF n) (x : Fin n → Bool) : Bool :=
  decide (g.weightedSum x < g.threshold)

/-- Exact embedding of `ThresholdAndNaturalProofsFrontier.LTFGate n` into `SignedLTF n`
(`2 * ∑_{x_i=1} w_i = ∑ w_i - ∑ w_i (-1)^{x_i}`). -/
def SignedLTF.ofLTFGate {n : Nat} (g : ThresholdAndNaturalProofsFrontier.LTFGate n) :
    SignedLTF n where
  weights := g.weights
  threshold := ((List.finRange n).map g.weights).sum - 2 * g.threshold + 1

private theorem intSum_eq_list_sum {α : Type} (l : List α) (f : α → Int) :
    ThresholdAndNaturalProofsFrontier.intSum l f = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a ls ih =>
      simp only [ThresholdAndNaturalProofsFrontier.intSum_cons, List.map_cons, List.sum_cons, ih]

/-- `SignedLTF.ofLTFGate` agrees identically with `ThresholdAndNaturalProofsFrontier.LTFGate.eval`
on all `x : Fin n → Bool`. -/
theorem SignedLTF.ofLTFGate_eval {n : Nat}
    (g : ThresholdAndNaturalProofsFrontier.LTFGate n) (x : Fin n → Bool) :
    (SignedLTF.ofLTFGate g).eval x = g.eval x := by
  unfold SignedLTF.ofLTFGate SignedLTF.eval SignedLTF.weightedSum
  unfold ThresholdAndNaturalProofsFrontier.LTFGate.eval
    ThresholdAndNaturalProofsFrontier.LTFGate.weightedSum
  rw [intSum_eq_list_sum]
  dsimp only
  have htwo : ∀ (l : List (Fin n)),
      2 * (l.map (fun i => if x i then g.weights i else 0)).sum =
        (l.map g.weights).sum - (l.map (fun i => g.weights i * boolPM1 (x i))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a ls ih =>
        rw [List.map_cons, List.sum_cons, mul_add, ih, List.map_cons, List.sum_cons,
          List.map_cons, List.sum_cons]
        cases hx : x a
        · simp [boolPM1]
        · simp [boolPM1]; omega
  have h := htwo (List.finRange n)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private def insertByAbs {n : Nat} (w : Fin n → Int) (x : Fin n) : List (Fin n) → List (Fin n)
  | [] => [x]
  | y :: ys => if (w x).natAbs ≤ (w y).natAbs then x :: y :: ys else y :: insertByAbs w x ys

private theorem insertByAbs_perm {n : Nat} (w : Fin n → Int) (x : Fin n) (l : List (Fin n)) :
    (insertByAbs w x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
      simp only [insertByAbs]
      split_ifs with h
      · exact List.Perm.refl _
      · exact (ih.cons y).trans (List.Perm.swap x y ys)

private theorem insertByAbs_pairwise {n : Nat} (w : Fin n → Int) (x : Fin n) (l : List (Fin n))
    (hl : (l.map (fun i => (w i).natAbs)).Pairwise (· ≤ ·)) :
    ((insertByAbs w x l).map (fun i => (w i).natAbs)).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertByAbs]
  | cons y ys ih =>
      simp only [insertByAbs]
      split_ifs with hxy
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun b hb => ?_, hl⟩
        rw [List.map_cons, List.mem_cons] at hb
        rcases hb with rfl | hb'
        · exact hxy
        · rw [List.map_cons, List.pairwise_cons] at hl
          exact le_trans hxy (hl.1 b hb')
      · rw [List.map_cons, List.pairwise_cons] at hl ⊢
        refine ⟨fun b hb => ?_, ih hl.2⟩
        have hperm := (insertByAbs_perm w x ys).map (fun i => (w i).natAbs)
        rcases List.mem_cons.mp (hperm.subset hb) with rfl | hb'
        · exact Nat.le_of_not_ge hxy
        · exact hl.1 b hb'

/-- Indices `Fin n` sorted in non-decreasing order of `|w i|`. -/
def absSortedIndices {n : Nat} (w : Fin n → Int) : List (Fin n) :=
  (List.finRange n).foldr (insertByAbs w) []

/-- `absSortedIndices w` is a permutation of `List.finRange n`. -/
theorem absSortedIndices_perm {n : Nat} (w : Fin n → Int) :
    (absSortedIndices w).Perm (List.finRange n) := by
  unfold absSortedIndices
  induction List.finRange n with
  | nil => exact List.Perm.refl _
  | cons a ls ih => exact (insertByAbs_perm w a _).trans (ih.cons a)

/-- `absSortedIndices w` has length `n`. -/
theorem absSortedIndices_length {n : Nat} (w : Fin n → Int) :
    (absSortedIndices w).length = n := by
  rw [(absSortedIndices_perm w).length_eq, List.length_finRange]

/-- Weights along `absSortedIndices w` have non-decreasing absolute values. -/
theorem absSortedIndices_pairwise {n : Nat} (w : Fin n → Int) :
    ((absSortedIndices w).map (fun i => (w i).natAbs)).Pairwise (· ≤ ·) := by
  unfold absSortedIndices
  induction List.finRange n with
  | nil => simp
  | cons a ls ih => exact insertByAbs_pairwise w a _ ih

/-- Prefix `L¹` weight sum along `σ.take j`. -/
def prefixAbsNat {n : Nat} (w : Fin n → Int) (σ : List (Fin n)) (j : Nat) : Nat :=
  ((σ.take j).map (fun i => (w i).natAbs)).sum

/-- Suffix `L¹` weight sum along `σ.drop j`. -/
def suffixAbsNat {n : Nat} (w : Fin n → Int) (σ : List (Fin n)) (j : Nat) : Nat :=
  ((σ.drop j).map (fun i => (w i).natAbs)).sum

/-- Total `L¹` weight norm `∑_i |w i|` equals `prefixAbsNat + suffixAbsNat` at every split `j`. -/
theorem prefixAbsNat_add_suffixAbsNat {n : Nat} (w : Fin n → Int) (σ : List (Fin n)) (j : Nat) :
    prefixAbsNat w σ j + suffixAbsNat w σ j = (σ.map (fun i => (w i).natAbs)).sum := by
  unfold prefixAbsNat suffixAbsNat
  have hsplit : σ = σ.take j ++ σ.drop j := (List.take_append_drop j σ).symm
  conv_rhs => rw [hsplit, List.map_append, List.sum_append]

/-- **Computable `LTF` Balance (`SignedLTF.balance? : Option Nat`, `[KUM23-E1]`):**
Returns the smallest `k ≤ n` such that along non-decreasing `|w_{σ(0)}| ≤ … ≤ |w_{σ(n-1)}|`,
`-∑_{i < k} |w_{σ(i)}| + ∑_{i ≥ k} |w_{σ(i)}| < |θ|` (equivalently `suffix < |θ| + prefix`).
Returns `none` exclusively on the degenerate all-zero `(w = 0, θ = 0)` gate. -/
def SignedLTF.balance? {n : Nat} (g : SignedLTF n) : Option Nat :=
  let σ := absSortedIndices g.weights
  (List.range (n + 1)).find? (fun j =>
    decide (suffixAbsNat g.weights σ j < g.threshold.natAbs + prefixAbsNat g.weights σ j))

/-- Characterization of the `none` case of `SignedLTF.balance?`: it occurs iff both all weights
are `0` and `threshold = 0`. -/
theorem SignedLTF.balance?_eq_none_iff {n : Nat} (g : SignedLTF n) :
    g.balance? = none ↔ g.threshold = 0 ∧ ∀ i : Fin n, g.weights i = 0 := by
  unfold SignedLTF.balance?
  rw [List.find?_eq_none]
  set σ := absSortedIndices g.weights
  constructor
  · intro hnone
    have hn := hnone n (List.mem_range.mpr (Nat.lt_succ_self n))
    simp only [decide_eq_true_eq, not_lt] at hn
    have hdrop : σ.drop n = [] := by
      rw [List.drop_eq_nil_iff, absSortedIndices_length]
    have hpref : prefixAbsNat g.weights σ n = (σ.map (fun i => (g.weights i).natAbs)).sum := by
      have htake : σ.take n = σ := by
        rw [List.take_eq_self_iff, absSortedIndices_length]
      unfold prefixAbsNat; rw [htake]
    have hsuff : suffixAbsNat g.weights σ n = 0 := by unfold suffixAbsNat; rw [hdrop]; rfl
    rw [hsuff, hpref] at hn
    have hzero_sum : (σ.map (fun i => (g.weights i).natAbs)).sum = 0 := by omega
    have hzero_th : g.threshold.natAbs = 0 := by omega
    refine ⟨Int.natAbs_eq_zero.mp hzero_th, fun i => ?_⟩
    have hi_mem : i ∈ σ := (absSortedIndices_perm g.weights).symm.subset (List.mem_finRange i)
    have hle := List.single_le_sum (l := σ.map (fun j => (g.weights j).natAbs))
      (fun _ _ => Nat.zero_le _) (g.weights i).natAbs (List.mem_map.mpr ⟨i, hi_mem, rfl⟩)
    exact Int.natAbs_eq_zero.mp (by omega)
  · rintro ⟨hth, hw⟩ j hj
    have hpref0 : prefixAbsNat g.weights σ j = 0 := by
      unfold prefixAbsNat
      have hall : (σ.take j).map (fun i => (g.weights i).natAbs) =
          List.replicate (σ.take j).length 0 := by
        apply List.ext_getElem (by simp)
        intro m hm1 hm2
        simp [hw _]
      rw [hall]; simp
    have hsuff0 : suffixAbsNat g.weights σ j = 0 := by
      unfold suffixAbsNat
      have hall : (σ.drop j).map (fun i => (g.weights i).natAbs) =
          List.replicate (σ.drop j).length 0 := by
        apply List.ext_getElem (by simp)
        intro m hm1 hm2
        simp [hw _]
      rw [hall]; simp
    simp [hth, hpref0, hsuff0]

private theorem list_sum_nat_le_of_all_le_all {α : Type} (w : α → Nat) (xs ys : List α)
    (hlen : xs.length ≤ ys.length) (hle : ∀ a ∈ xs, ∀ b ∈ ys, w a ≤ w b) :
    (xs.map w).sum ≤ (ys.map w).sum := by
  cases xs with
  | nil => simp
  | cons a xs' =>
      have hex_max : ∃ a0 ∈ (a :: xs'), ∀ x ∈ (a :: xs'), w x ≤ w a0 := by
        clear hlen hle
        induction xs' generalizing a with
        | nil => exact ⟨a, List.mem_cons_self, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hnil
            · exact le_rfl
            · cases hnil⟩
        | cons b bs ih =>
            obtain ⟨m, hm_mem, hm_max⟩ := ih b
            by_cases hbm : w a ≤ w m
            · exact ⟨m, List.mem_cons_of_mem _ hm_mem, fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hrest
                · exact hbm
                · exact hm_max x hrest⟩
            · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hrest
              · exact le_rfl
              · exact le_trans (hm_max x hrest) (Nat.le_of_not_ge hbm)
      obtain ⟨a0, ha0_mem, ha0_max⟩ := hex_max
      have hxs_le : ((a :: xs').map w).sum ≤ (a :: xs').length * w a0 := by
        have hgen : ∀ l : List α, (∀ x ∈ l, w x ≤ w a0) → (l.map w).sum ≤ l.length * w a0 := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons c cs ihc =>
              intro hc
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
              have hc0 := hc c List.mem_cons_self
              have hcs := ihc fun y hy => hc y (List.mem_cons_of_mem _ hy)
              omega
        exact hgen (a :: xs') ha0_max
      have hys_ge : ys.length * w a0 ≤ (ys.map w).sum := by
        have hgen : ∀ l : List α, (∀ b ∈ l, w a0 ≤ w b) → l.length * w a0 ≤ (l.map w).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons c cs ihc =>
              intro hc
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
              have hc0 := hc c List.mem_cons_self
              have hcs := ihc fun y hy => hc y (List.mem_cons_of_mem _ hy)
              omega
        exact hgen ys fun b hb => hle a0 ha0_mem b hb
      exact le_trans hxs_le (le_trans (Nat.mul_le_mul_right (w a0) hlen) hys_ge)

private theorem list_filter_count_true_add_false {α : Type} (l : List α) (p : α → Bool) :
    (l.filter (fun x => p x)).length + (l.filter (fun x => !(p x))).length = l.length := by
  induction l with
  | nil => simp
  | cons a ls ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p a <;> simp <;> omega

private theorem boolHammingWeight_eq_filter_perm {m : Nat} (y : Fin m → Bool)
    {σ : List (Fin m)} (hperm : σ.Perm (List.finRange m)) :
    (σ.filter (fun i => y i)).length = boolHammingWeight y := by
  have h1 : ∀ l : List (Fin m), (l.filter (fun i => y i)).length = (l.map y).count true := by
    intro l
    induction l with
    | nil => simp
    | cons a ls ih =>
        simp only [List.filter_cons, List.map_cons, List.count_cons, beq_iff_eq]
        cases y a <;> simp [ih]
  rw [h1, (hperm.map y).count_eq true, ← List.ofFn_eq_map, ← boolHammingWeight_eq_list_count]

private theorem boolZeroCount_eq_filter_perm {m : Nat} (y : Fin m → Bool)
    {σ : List (Fin m)} (hperm : σ.Perm (List.finRange m)) :
    (σ.filter (fun i => !(y i))).length = boolZeroCount y := by
  have hadd := list_filter_count_true_add_false σ y
  rw [boolHammingWeight_eq_filter_perm y hperm] at hadd
  have hlen : σ.length = m := by rw [hperm.length_eq, List.length_finRange]
  have hsum := boolHammingWeight_add_boolZeroCount y
  omega

private theorem list_sum_abs_mul_pm1_neg_false {n : Nat} (w : Fin n → Int) (y : Fin n → Bool)
    (l : List (Fin n)) :
    (l.map (fun i => ((w i).natAbs : Int) * boolPM1 (y i))).sum =
      -((l.map (fun i => ((w i).natAbs : Int))).sum) +
      2 * (((l.filter (fun i => !(y i))).map (fun i => ((w i).natAbs : Int))).sum) := by
  induction l with
  | nil => simp
  | cons i ls ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases hyi : y i <;> simp [boolPM1] <;> omega

private theorem list_sum_abs_mul_pm1_pos_true {n : Nat} (w : Fin n → Int) (y : Fin n → Bool)
    (l : List (Fin n)) :
    (l.map (fun i => ((w i).natAbs : Int) * boolPM1 (y i))).sum =
      ((l.map (fun i => ((w i).natAbs : Int))).sum) -
      2 * (((l.filter (fun i => y i)).map (fun i => ((w i).natAbs : Int))).sum) := by
  induction l with
  | nil => simp
  | cons i ls ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases hyi : y i <;> simp [boolPM1] <;> omega

private theorem list_sum_abs_int_eq_nat {n : Nat} (w : Fin n → Int) (l : List (Fin n)) :
    (l.map (fun i => ((w i).natAbs : Int))).sum = ((l.map (fun i => (w i).natAbs)).sum : Int) := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, Nat.cast_add]

/-- **Repaired `[KUM23-E1]` Theorem 51 (`kumar23_thm51_ltf_in_gk`):**
For every non-degenerate `SignedLTF n` with `g.balance? = some k`, flipping coordinates
`flipBits i := decide (g.weights i < 0)` yields a `GKGate n k` computing
`g.eval (fun i => xor (y i) (flipBits i))`:
- `orlike` with `constVal = true` when `0 ≤ g.threshold`,
- `andlike` with `constVal = false` when `g.threshold < 0`. -/
def kumar23_thm51_ltf_in_gk {n k : Nat} (g : SignedLTF n) (hbal : g.balance? = some k) :
    { gate : GKGate n k //
      (∀ y : Fin n → Bool,
        gate.eval y = g.eval (fun i => xor (y i) (decide (g.weights i < 0)))) ∧
      (0 ≤ g.threshold → gate.polarity = .orlike ∧ gate.constVal = true) ∧
      (g.threshold < 0 → gate.polarity = .andlike ∧ gate.constVal = false) } :=
  let flipBits : Fin n → Bool := fun i => decide (g.weights i < 0)
  let evalNorm : (Fin n → Bool) → Bool := fun y => g.eval (fun i => xor (y i) (flipBits i))
  let σ := absSortedIndices g.weights
  let A := σ.take k
  let B := σ.drop k
  have hk_and_ineq : k ≤ n ∧
      (suffixAbsNat g.weights σ k : Int) - (prefixAbsNat g.weights σ k : Int) <
        (g.threshold.natAbs : Int) := by
    have hball := List.find?_eq_some_iff_append.mp hbal
    rcases hball with ⟨hk_sat, as, _, hrange_eq, _⟩
    have hk_mem : k ∈ List.range (n + 1) := by
      rw [hrange_eq]; exact List.mem_append_right as List.mem_cons_self
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hk_mem)
    have hs := of_decide_eq_true hk_sat
    dsimp only [σ]
    omega
  have hperm : σ.Perm (List.finRange n) := absSortedIndices_perm g.weights
  have hσ_len : σ.length = n := absSortedIndices_length g.weights
  have hA_len : A.length = k := by simp [A, List.length_take, hσ_len, hk_and_ineq.1]
  have hσ_split : σ = A ++ B := (List.take_append_drop k σ).symm
  have hpw_AB : ∀ a ∈ A, ∀ b ∈ B, (g.weights a).natAbs ≤ (g.weights b).natAbs := by
    have hpw : (σ.map (fun i => (g.weights i).natAbs)).Pairwise (· ≤ ·) :=
      absSortedIndices_pairwise g.weights
    have hpw' : (A.map (fun i => (g.weights i).natAbs) ++
        B.map (fun i => (g.weights i).natAbs)).Pairwise (· ≤ ·) := by
      rw [← List.map_append, ← hσ_split]; exact hpw
    have hrel := List.pairwise_append.mp hpw'
    intro a ha b hb
    exact hrel.2.2 _ (List.mem_map.mpr ⟨a, ha, rfl⟩) _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
  have hnorm_sum : ∀ y : Fin n → Bool,
      g.weightedSum (fun i => xor (y i) (flipBits i)) =
        ((A.map (fun i => ((g.weights i).natAbs : Int) * boolPM1 (y i))).sum) +
        ((B.map (fun i => ((g.weights i).natAbs : Int) * boolPM1 (y i))).sum) := by
    intro y
    unfold SignedLTF.weightedSum
    have hperm_map : (σ.map (fun i => g.weights i * boolPM1 (xor (y i) (flipBits i)))).sum =
        ((List.finRange n).map (fun i => g.weights i * boolPM1 (xor (y i) (flipBits i)))).sum :=
      (hperm.map _).sum_eq
    rw [← hperm_map]
    conv_lhs => rw [hσ_split, List.map_append, List.sum_append]
    have hpt : ∀ i : Fin n,
        g.weights i * boolPM1 (xor (y i) (flipBits i)) =
          ((g.weights i).natAbs : Int) * boolPM1 (y i) := by
      intro i
      dsimp only [flipBits, boolPM1]
      by_cases hneg : g.weights i < 0
      · have habs : ((g.weights i).natAbs : Int) = -g.weights i := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
        cases y i <;> simp [hneg, habs]
      · have habs : ((g.weights i).natAbs : Int) = g.weights i := Int.natAbs_of_nonneg (Int.not_lt.mp hneg)
        cases y i <;> simp [hneg, habs]
    rw [List.map_congr_left (fun i _ => hpt i), List.map_congr_left (fun i _ => hpt i)]
  if hth : 0 ≤ g.threshold then
    ⟨{
      eval := evalNorm
      polarity := .orlike
      constVal := true
      tail_const := fun y hy => by
        dsimp only at hy ⊢
        simp only [evalNorm, SignedLTF.eval, decide_eq_true_eq]
        rw [hnorm_sum y, list_sum_abs_mul_pm1_neg_false g.weights y A,
          list_sum_abs_mul_pm1_pos_true g.weights y B]
        have hth_abs : (g.threshold.natAbs : Int) = g.threshold := Int.natAbs_of_nonneg hth
        have hlen_le : (A.filter (fun i => !(y i))).length ≤ (B.filter (fun i => y i)).length := by
          have hA_sum := list_filter_count_true_add_false A y
          have hhw_y : (σ.filter (fun i => y i)).length = boolHammingWeight y :=
            boolHammingWeight_eq_filter_perm y hperm
          have hAB_filt : (σ.filter (fun i => y i)).length =
              (A.filter (fun i => y i)).length + (B.filter (fun i => y i)).length := by
            conv_lhs => rw [hσ_split, List.filter_append, List.length_append]
          have hAlen : A.length = k := hA_len
          have hhy : k ≤ boolHammingWeight y := hy
          omega
        have hsum_nat_le := list_sum_nat_le_of_all_le_all (fun i => (g.weights i).natAbs)
          (A.filter (fun i => !(y i))) (B.filter (fun i => y i)) hlen_le
          (fun a ha b hb => hpw_AB a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1)
        have hcast_le : (((A.filter (fun i => !(y i))).map (fun i => ((g.weights i).natAbs : Int))).sum) ≤
            (((B.filter (fun i => y i)).map (fun i => ((g.weights i).natAbs : Int))).sum) := by
          rw [list_sum_abs_int_eq_nat, list_sum_abs_int_eq_nat]
          exact Int.ofNat_le.mpr hsum_nat_le
        have hp_cast : ((A.map (fun i => ((g.weights i).natAbs : Int))).sum) =
            (prefixAbsNat g.weights σ k : Int) := list_sum_abs_int_eq_nat g.weights A
        have hs_cast : ((B.map (fun i => ((g.weights i).natAbs : Int))).sum) =
            (suffixAbsNat g.weights σ k : Int) := list_sum_abs_int_eq_nat g.weights B
        rw [hp_cast, hs_cast]
        have hineq := hk_and_ineq.2
        omega },
      fun _ => rfl,
      fun _ => ⟨rfl, rfl⟩,
      fun hneg => False.elim (not_lt_of_ge hth hneg)⟩
  else
    ⟨{
      eval := evalNorm
      polarity := .andlike
      constVal := false
      tail_const := fun y hy => by
        dsimp only at hy ⊢
        simp only [evalNorm, SignedLTF.eval, decide_eq_false_iff_not, not_lt]
        rw [hnorm_sum y, list_sum_abs_mul_pm1_pos_true g.weights y A,
          list_sum_abs_mul_pm1_neg_false g.weights y B]
        have hneg : g.threshold < 0 := Int.lt_of_not_ge hth
        have hth_abs : (g.threshold.natAbs : Int) = -g.threshold := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
        have hlen_le : (A.filter (fun i => y i)).length ≤ (B.filter (fun i => !(y i))).length := by
          have hA_sum := list_filter_count_true_add_false A y
          have hzc_y : (σ.filter (fun i => !(y i))).length = boolZeroCount y :=
            boolZeroCount_eq_filter_perm y hperm
          have hAB_filt : (σ.filter (fun i => !(y i))).length =
              (A.filter (fun i => !(y i))).length + (B.filter (fun i => !(y i))).length := by
            conv_lhs => rw [hσ_split, List.filter_append, List.length_append]
          have hAlen : A.length = k := hA_len
          have hhy : k ≤ boolZeroCount y := hy
          omega
        have hsum_nat_le := list_sum_nat_le_of_all_le_all (fun i => (g.weights i).natAbs)
          (A.filter (fun i => y i)) (B.filter (fun i => !(y i))) hlen_le
          (fun a ha b hb => hpw_AB a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1)
        have hcast_le : (((A.filter (fun i => y i)).map (fun i => ((g.weights i).natAbs : Int))).sum) ≤
            (((B.filter (fun i => !(y i))).map (fun i => ((g.weights i).natAbs : Int))).sum) := by
          rw [list_sum_abs_int_eq_nat, list_sum_abs_int_eq_nat]
          exact Int.ofNat_le.mpr hsum_nat_le
        have hp_cast : ((A.map (fun i => ((g.weights i).natAbs : Int))).sum) =
            (prefixAbsNat g.weights σ k : Int) := list_sum_abs_int_eq_nat g.weights A
        have hs_cast : ((B.map (fun i => ((g.weights i).natAbs : Int))).sum) =
            (suffixAbsNat g.weights σ k : Int) := list_sum_abs_int_eq_nat g.weights B
        rw [hp_cast, hs_cast]
        have hineq := hk_and_ineq.2
        omega },
      fun _ => rfl,
      fun hnonneg => False.elim (hth hnonneg),
      fun _ => ⟨rfl, rfl⟩⟩

/-- Balanced-LTF node in a `TC⁰(k)` DAG (`Kumar '23`, Definition 11): a `SignedLTF` gate over
`inputs : List (Wire n)` with `balance? = some b` and `b ≤ k` (or degenerate all-zero constant). -/
structure TC0BalancedNode (n k : Nat) where
  -- Input wires feeding this `LTF` gate.
  inputs : List (Wire n)
  -- Signed threshold gate over `inputs`.
  ltf : SignedLTF inputs.length
  -- Proof that either the gate has balance `≤ k` or is the degenerate `0`-weight `0`-threshold gate.
  balance_le : ∃ b ≤ k, ltf.balance? = some b ∨ (ltf.balance? = none)

/-- Evaluates a `TC0BalancedNode` on `x` and prior gate values `vals`. -/
def TC0BalancedNode.eval {n k : Nat} (x : Fin n → Bool) (vals : List Bool)
    (g : TC0BalancedNode n k) : Bool :=
  g.ltf.eval (fun j => ((g.inputs[j.val]'j.isLt)).eval x vals)

/-- Depth of a `TC0BalancedNode` given prior depths `ds`. -/
def TC0BalancedNode.depth {n k : Nat} (ds : List Nat) (g : TC0BalancedNode n k) : Nat :=
  1 + g.inputs.foldl (fun acc w => max acc (w.depth ds)) 0

/-- Acyclicity check for a `TC0BalancedNode`. -/
def TC0BalancedNode.valid {n k : Nat} (prev : Nat) (g : TC0BalancedNode n k) : Bool :=
  g.inputs.all (fun w => w.valid prev)

/-- A `TC⁰(k)` circuit (`TC0BoundedBalance n k`): acyclic DAG of `LTF` gates of balance `≤ k`. -/
structure TC0BoundedBalance (n k : Nat) where
  -- Topologically ordered balanced `LTF` gates.
  gates : List (TC0BalancedNode n k)
  -- Output wire of the `TC⁰(k)` circuit.
  output : Wire n

/-- Evaluates gates of a `TC0BoundedBalance` circuit sequentially. -/
def TC0BoundedBalance.evalGates {n k : Nat} (x : Fin n → Bool) (gs : List (TC0BalancedNode n k))
    (vals : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.eval x acc]) vals

/-- Evaluates a `TC0BoundedBalance` circuit on primary input `x`. -/
def TC0BoundedBalance.eval {n k : Nat} (C : TC0BoundedBalance n k) (x : Fin n → Bool) : Bool :=
  C.output.eval x (TC0BoundedBalance.evalGates x C.gates [])

/-- Computes gate depths in topological order for a `TC0BoundedBalance`. -/
def TC0BoundedBalance.depths {n k : Nat} (gs : List (TC0BalancedNode n k)) : List Nat :=
  gs.foldl (fun ds g => ds ++ [g.depth ds]) []

/-- Overall depth of a `TC0BoundedBalance`. -/
def TC0BoundedBalance.depth {n k : Nat} (C : TC0BoundedBalance n k) : Nat :=
  (TC0BoundedBalance.depths C.gates).foldl max 0

/-- Well-formedness of a `TC0BoundedBalance`. -/
def TC0BoundedBalance.WellFormed {n k : Nat} (C : TC0BoundedBalance n k) : Prop :=
  C.output.valid C.gates.length = true ∧
  ∀ i : Fin C.gates.length, (C.gates[i.val]).valid i.val = true

/-- A `SignedLTF` with `balance? = none` evaluates identically to `false` on all inputs. -/
theorem SignedLTF.eval_of_balance?_none {n : Nat} (g : SignedLTF n)
    (hnone : g.balance? = none) (y : Fin n → Bool) : g.eval y = false := by
  obtain ⟨hth, hw⟩ := (SignedLTF.balance?_eq_none_iff g).mp hnone
  unfold SignedLTF.eval SignedLTF.weightedSum
  have hzero : ((List.finRange n).map (fun i => g.weights i * boolPM1 (y i))).sum = 0 := by
    have hall : (List.finRange n).map (fun i => g.weights i * boolPM1 (y i)) =
        List.replicate n 0 := by
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      simp [hw _]
    rw [hall]; simp
  rw [hzero, hth]
  rfl

private def tc0FlipWire {n k : Nat} (g : TC0BalancedNode n k) (j : Fin g.inputs.length) : Wire n :=
  let flip : Bool := decide (g.ltf.weights j < 0)
  match g.inputs[j.val]'j.isLt with
  | .const c => .const (xor c flip)
  | .lit l => .lit (if flip then l.negate else l)
  | .gate idx => .gate (if flip then 2 * idx + 1 else 2 * idx)

/-- Compiles a single `TC0BalancedNode` into a `(posNode, negNode)` pair of `GC0Node n k` gates
of equal depth: `posNode` computes the threshold gate and `negNode` computes its negation, so
downstream negative-weight coordinates route directly to odd indices `2 * idx + 1` with zero
extra circuit depth (`TC⁰(k) ⊆ GC⁰(k)`). -/
def tc0NodeToPairGC0 {n k : Nat} (g : TC0BalancedNode n k) :
    GC0Node n k × GC0Node n k :=
  let hgate : GKGate g.inputs.length k :=
    match hbal : g.ltf.balance? with
    | none => constGKGate g.inputs.length k false
    | some b =>
        have hb_le : b ≤ k := by
          rcases g.balance_le with ⟨b', hb'_le, hb' | hnone⟩
          · rw [hbal] at hb'; injection hb' with heq; subst heq; exact hb'_le
          · rw [hbal] at hnone; cases hnone
        ((kumar23_thm51_ltf_in_gk g.ltf hbal).1.mono hb_le)
  let routedInputs : List (Wire n) := (List.finRange g.inputs.length).map (tc0FlipWire g)
  let hlen : g.inputs.length = routedInputs.length := by simp [routedInputs]
  let gPos := hgate.castLen hlen
  let gNeg := gPos.negateOutput
  ({ inputs := routedInputs, gate := gPos }, { inputs := routedInputs, gate := gNeg })

/-- Compiles any `TC0BoundedBalance n k` DAG into a `GC0Dag n k` of at most `2 * C.gates.length`
gates and identical depth `= C.depth`. -/
def tc0BoundedBalanceToGC0Dag {n k : Nat} (C : TC0BoundedBalance n k) : GC0Dag n k where
  gates := C.gates.flatMap (fun g => let p := tc0NodeToPairGC0 g; [p.1, p.2])
  output := match C.output with
    | .const b => .const b
    | .lit l => .lit l
    | .gate idx => .gate (2 * idx)

private theorem tc0_pair_eval_and_depth {n k : Nat} (x : Fin n → Bool)
    (gs : List (TC0BalancedNode n k))
    (hwf : ∀ i : Fin gs.length, (gs[i.val]).valid i.val = true) :
    let tcVals := TC0BoundedBalance.evalGates x gs []
    let gcGates := gs.flatMap (fun g => let p := tc0NodeToPairGC0 g; [p.1, p.2])
    let gcVals := GC0Dag.evalGates x gcGates []
    let tcDs := TC0BoundedBalance.depths gs
    let gcDs := GC0Dag.depths gcGates
    gcVals.length = 2 * tcVals.length ∧
    gcDs.length = 2 * tcDs.length ∧
    (∀ idx, idx < gs.length →
      gcVals.getD (2 * idx) false = tcVals.getD idx false ∧
      gcVals.getD (2 * idx + 1) false = !(tcVals.getD idx false) ∧
      gcDs.getD (2 * idx) 0 = tcDs.getD idx 0 ∧
      gcDs.getD (2 * idx + 1) 0 = tcDs.getD idx 0) := by
  induction gs using List.reverseRecOn with
  | nil => simp [TC0BoundedBalance.evalGates, GC0Dag.evalGates, TC0BoundedBalance.depths, GC0Dag.depths]
  | append_singleton gs g ih =>
      have hwf_gs : ∀ i : Fin gs.length, (gs[i.val]).valid i.val = true := fun i => by
        have h := hwf ⟨i.val, by simp [Nat.lt_succ_of_lt i.isLt]⟩
        simpa [List.getElem_append_left i.isLt] using h
      have hwf_g : g.valid gs.length = true := by
        have h := hwf ⟨gs.length, by simp⟩
        simpa [List.getElem_append_right (le_refl gs.length)] using h
      obtain ⟨ih_vlen, ih_dlen, ih_idx⟩ := ih hwf_gs
      have h_flat : (gs ++ [g]).flatMap (fun u => let p := tc0NodeToPairGC0 u; [p.1, p.2]) =
          (gs.flatMap (fun u => let p := tc0NodeToPairGC0 u; [p.1, p.2])) ++
            [(tc0NodeToPairGC0 g).1, (tc0NodeToPairGC0 g).2] := by
        simp [List.flatMap_append]
      have h_tc_ev : TC0BoundedBalance.evalGates x (gs ++ [g]) [] =
          TC0BoundedBalance.evalGates x gs [] ++ [g.eval x (TC0BoundedBalance.evalGates x gs [])] := by
        simp [TC0BoundedBalance.evalGates, List.foldl_append]
      have h_gc_ev : GC0Dag.evalGates x
            ((gs.flatMap (fun u => let p := tc0NodeToPairGC0 u; [p.1, p.2])) ++
              [(tc0NodeToPairGC0 g).1, (tc0NodeToPairGC0 g).2]) [] =
          let v0 := GC0Dag.evalGates x (gs.flatMap (fun u => let p := tc0NodeToPairGC0 u; [p.1, p.2])) []
          let v1 := v0 ++ [(tc0NodeToPairGC0 g).1.eval x v0]
          v1 ++ [(tc0NodeToPairGC0 g).2.eval x v1] := by
        simp [GC0Dag.evalGates, List.foldl_append]
      have h_tc_dp : TC0BoundedBalance.depths (gs ++ [g]) =
          TC0BoundedBalance.depths gs ++ [g.depth (TC0BoundedBalance.depths gs)] := by
        simp [TC0BoundedBalance.depths, List.foldl_append]
      have h_gc_dp : GC0Dag.depths
            ((gs.flatMap (fun u => let p := tc0NodeToPairGC0 u; [p.1, p.2])) ++
              [(tc0NodeToPairGC0 g).1, (tc0NodeToPairGC0 g).2]) =
          let d0 := GC0Dag.depths (gs.flatMap (fun u => let p := tc0NodeToPairGC0 u; [p.1, p.2]))
          let d1 := d0 ++ [(tc0NodeToPairGC0 g).1.depth d0]
          d1 ++ [(tc0NodeToPairGC0 g).2.depth d1] := by
        simp [GC0Dag.depths, List.foldl_append]
      set v0 := GC0Dag.evalGates x (gs.flatMap (fun u => let p := tc0NodeToPairGC0 u; [p.1, p.2])) []
      set tv0 := TC0BoundedBalance.evalGates x gs []
      set d0 := GC0Dag.depths (gs.flatMap (fun u => let p := tc0NodeToPairGC0 u; [p.1, p.2]))
      set td0 := TC0BoundedBalance.depths gs
      have htv0_len : tv0.length = gs.length := by
        dsimp only [tv0, TC0BoundedBalance.evalGates]
        rw [foldl_append_length_gc0]; simp
      have htd0_len : td0.length = gs.length := by
        dsimp only [td0, TC0BoundedBalance.depths]
        rw [foldl_append_length_gc0]; simp
      have hv0_len : v0.length = 2 * gs.length := by rw [ih_vlen, htv0_len]
      have hd0_len : d0.length = 2 * gs.length := by rw [ih_dlen, htd0_len]
      have hrouted_val : ∀ (vals' : List Bool),
          v0.length ≤ vals'.length → (∀ k < v0.length, vals'.getD k false = v0.getD k false) →
          ∀ j : Fin g.inputs.length,
            (tc0FlipWire g j).eval x vals' =
              xor ((g.inputs[j.val]'j.isLt).eval x tv0) (decide (g.ltf.weights j < 0)) := by
        intro vals' _ hvs j
        have hw_v : (g.inputs[j.val]'j.isLt).valid gs.length = true :=
          List.all_eq_true.mp hwf_g (g.inputs[j.val]'j.isLt) (List.getElem_mem j.isLt)
        unfold tc0FlipWire
        cases hw : g.inputs[j.val]'j.isLt
        · simp [Wire.eval]
        · cases decide (g.ltf.weights j < 0) <;> simp [Wire.eval, Lit.eval_negate]
        · rename_i idx
          rw [hw] at hw_v
          have hidx_lt : idx < gs.length := of_decide_eq_true hw_v
          obtain ⟨hv_pos, hv_neg, _, _⟩ := ih_idx idx hidx_lt
          have h20 : 2 * idx < v0.length := by omega
          have h21 : 2 * idx + 1 < v0.length := by omega
          cases decide (g.ltf.weights j < 0)
          · simp only [Wire.eval, Bool.false_eq_true, ↓reduceIte, Bool.bne_false]
            rw [hvs (2 * idx) h20, hv_pos]
          · simp only [Wire.eval, ↓reduceIte, Bool.bne_true]
            rw [hvs (2 * idx + 1) h21, hv_neg]
      have hp1_eq : (tc0NodeToPairGC0 g).1.eval x v0 = g.eval x tv0 := by
        unfold GC0Node.eval TC0BalancedNode.eval tc0NodeToPairGC0
        dsimp only
        rw [GKGate.castLen_eval]
        let routed : List (Wire n) := (List.finRange g.inputs.length).map (tc0FlipWire g)
        have hev_arg : (fun j : Fin g.inputs.length =>
            (routed[j.val]'(by simp [routed])).eval x v0) =
            (fun j : Fin g.inputs.length =>
              xor ((g.inputs[j.val]'j.isLt).eval x tv0) (decide (g.ltf.weights j < 0))) := by
          ext j
          simp only [routed, List.getElem_map, List.getElem_finRange]
          exact hrouted_val v0 (le_refl _) (fun _ _ => rfl) j
        change (match hbal : g.ltf.balance? with
            | none => constGKGate g.inputs.length k false
            | some b => ((kumar23_thm51_ltf_in_gk g.ltf hbal).1.mono _)).eval
              (fun j => (routed[j.val]'(by simp [routed])).eval x v0) =
            g.ltf.eval (fun j => ((g.inputs[j.val]'j.isLt)).eval x tv0)
        rw [hev_arg]
        split
        · next hbal =>
            simp only [constGKGate]
            exact (SignedLTF.eval_of_balance?_none g.ltf hbal _).symm
        · next b hbal =>
            dsimp only [GKGate.mono]
            rw [(kumar23_thm51_ltf_in_gk g.ltf hbal).2.1]
            congr 1; ext j
            simp
      have hp2_eq : (tc0NodeToPairGC0 g).2.eval x (v0 ++ [(tc0NodeToPairGC0 g).1.eval x v0]) =
          !(g.eval x tv0) := by
        set v1 := v0 ++ [(tc0NodeToPairGC0 g).1.eval x v0]
        have hv1_agree : ∀ k < v0.length, v1.getD k false = v0.getD k false := fun k hk => by
          simp [v1, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
        unfold GC0Node.eval TC0BalancedNode.eval tc0NodeToPairGC0 GKGate.negateOutput
        dsimp only
        rw [GKGate.castLen_eval]
        let routed : List (Wire n) := (List.finRange g.inputs.length).map (tc0FlipWire g)
        have hev_arg : (fun j : Fin g.inputs.length =>
            (routed[j.val]'(by simp [routed])).eval x v1) =
            (fun j : Fin g.inputs.length =>
              xor ((g.inputs[j.val]'j.isLt).eval x tv0) (decide (g.ltf.weights j < 0))) := by
          ext j
          simp only [routed, List.getElem_map, List.getElem_finRange]
          exact hrouted_val v1 (by simp [v1]) hv1_agree j
        congr 1
        change (match hbal : g.ltf.balance? with
            | none => constGKGate g.inputs.length k false
            | some b => ((kumar23_thm51_ltf_in_gk g.ltf hbal).1.mono _)).eval
              (fun j => (routed[j.val]'(by simp [routed])).eval x v1) =
            g.ltf.eval (fun j => ((g.inputs[j.val]'j.isLt)).eval x tv0)
        rw [hev_arg]
        split
        · next hbal =>
            simp only [constGKGate]
            exact (SignedLTF.eval_of_balance?_none g.ltf hbal _).symm
        · next b hbal =>
            dsimp only [GKGate.mono]
            rw [(kumar23_thm51_ltf_in_gk g.ltf hbal).2.1]
            congr 1; ext j
            simp
      have hd_fold : ∀ (d_list : List Nat),
          (∀ k < d0.length, d_list.getD k 0 = d0.getD k 0) →
          (tc0NodeToPairGC0 g).1.inputs.foldl (fun acc w => max acc (w.depth d_list)) 0 =
            g.inputs.foldl (fun acc w => max acc (w.depth td0)) 0 := by
        intro d_list hd_ag
        have hgen : ∀ (js : List (Fin g.inputs.length)) (acc : Nat),
            (∀ j ∈ js, (g.inputs[j.val]'j.isLt).valid gs.length = true) →
            (js.map (tc0FlipWire g)).foldl (fun a w => max a (w.depth d_list)) acc =
              (js.map (fun j => g.inputs[j.val]'j.isLt)).foldl
                (fun a w => max a (w.depth td0)) acc := by
          intro js
          induction js with
          | nil => intro acc _; rfl
          | cons j js' ihj =>
              intro acc hvalid
              simp only [List.map_cons, List.foldl_cons]
              have hjv := hvalid j List.mem_cons_self
              have hw_eq : (tc0FlipWire g j).depth d_list = (g.inputs[j.val]'j.isLt).depth td0 := by
                unfold tc0FlipWire
                cases hw : g.inputs[j.val]'j.isLt
                · rfl
                · cases decide (g.ltf.weights j < 0) <;> rfl
                · rename_i idx
                  rw [hw] at hjv
                  have hidx_lt : idx < gs.length := of_decide_eq_true hjv
                  obtain ⟨_, _, hd_pos, hd_neg⟩ := ih_idx idx hidx_lt
                  have h20 : 2 * idx < d0.length := by omega
                  have h21 : 2 * idx + 1 < d0.length := by omega
                  cases decide (g.ltf.weights j < 0)
                  · simp only [Wire.depth, Bool.false_eq_true, ↓reduceIte]
                    rw [hd_ag (2 * idx) h20, hd_pos]
                  · simp only [Wire.depth, ↓reduceIte]
                    rw [hd_ag (2 * idx + 1) h21, hd_neg]
              rw [hw_eq]
              exact ihj (max acc ((g.inputs[j.val]'j.isLt).depth td0))
                (fun j' hj' => hvalid j' (List.mem_cons_of_mem _ hj'))
        have hres := hgen (List.finRange g.inputs.length) 0 (fun j _ =>
          List.all_eq_true.mp hwf_g _ (List.getElem_mem j.isLt))
        have hfin_map : (List.finRange g.inputs.length).map (fun j => g.inputs[j.val]'j.isLt) =
            g.inputs := by
          apply List.ext_getElem (by simp)
          intro i hi1 hi2
          simp
        rw [hfin_map] at hres
        exact hres
      have hd1_eq : (tc0NodeToPairGC0 g).1.depth d0 = g.depth td0 := by
        unfold GC0Node.depth TC0BalancedNode.depth
        exact congrArg (1 + ·) (hd_fold d0 (fun _ _ => rfl))
      have hd2_eq : (tc0NodeToPairGC0 g).2.depth (d0 ++ [(tc0NodeToPairGC0 g).1.depth d0]) =
          g.depth td0 := by
        unfold GC0Node.depth TC0BalancedNode.depth
        change 1 + (tc0NodeToPairGC0 g).1.inputs.foldl
            (fun acc w => max acc (w.depth (d0 ++ [(tc0NodeToPairGC0 g).1.depth d0]))) 0 =
          1 + g.inputs.foldl (fun acc w => max acc (w.depth td0)) 0
        exact congrArg (1 + ·) (hd_fold (d0 ++ [(tc0NodeToPairGC0 g).1.depth d0]) (fun k hk => by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]))
      dsimp only
      rw [h_flat, h_tc_ev, h_gc_ev, h_tc_dp, h_gc_dp]
      dsimp only
      refine ⟨by simp [hv0_len, htv0_len]; omega, by simp [hd0_len, htd0_len]; omega, ?_⟩
      intro idx hidx
      simp only [List.length_append, List.length_singleton] at hidx
      by_cases hlt : idx < gs.length
      · obtain ⟨hv_p, hv_n, hd_p, hd_n⟩ := ih_idx idx hlt
        have h20_v : 2 * idx < v0.length := by omega
        have h21_v : 2 * idx + 1 < v0.length := by omega
        have h20_d : 2 * idx < d0.length := by omega
        have h21_d : 2 * idx + 1 < d0.length := by omega
        have hidx_tv : idx < tv0.length := by omega
        have hidx_td : idx < td0.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.append_assoc] at hv_p hv_n hd_p hd_n ⊢
        rw [List.getElem?_append_left h20_v, List.getElem?_append_left h21_v,
          List.getElem?_append_left h20_d, List.getElem?_append_left h21_d,
          List.getElem?_append_left hidx_tv, List.getElem?_append_left hidx_td]
        exact ⟨hv_p, hv_n, hd_p, hd_n⟩
      · have heq : idx = gs.length := by omega
        subst heq
        simp only [List.getD_eq_getElem?_getD, List.append_assoc]
        let v2 := v0 ++ [(tc0NodeToPairGC0 g).1.eval x v0,
          (tc0NodeToPairGC0 g).2.eval x (v0 ++ [(tc0NodeToPairGC0 g).1.eval x v0])]
        let tv1 := tv0 ++ [g.eval x tv0]
        let d2 := d0 ++ [(tc0NodeToPairGC0 g).1.depth d0,
          (tc0NodeToPairGC0 g).2.depth (d0 ++ [(tc0NodeToPairGC0 g).1.depth d0])]
        let td1 := td0 ++ [g.depth td0]
        have h_a1 : v2[2 * gs.length]? = some ((tc0NodeToPairGC0 g).1.eval x v0) := by
          dsimp only [v2]
          rw [← hv0_len, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
        have h_a2 : v2[2 * gs.length + 1]? =
            some ((tc0NodeToPairGC0 g).2.eval x (v0 ++ [(tc0NodeToPairGC0 g).1.eval x v0])) := by
          dsimp only [v2]
          rw [List.getElem?_append_right (by omega), show 2 * gs.length + 1 - v0.length = 1 by omega]; rfl
        have h_b1 : tv1[gs.length]? = some (g.eval x tv0) := by
          dsimp only [tv1]
          rw [← htv0_len, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
        have h_c1 : d2[2 * gs.length]? = some ((tc0NodeToPairGC0 g).1.depth d0) := by
          dsimp only [d2]
          rw [← hd0_len, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
        have h_c2 : d2[2 * gs.length + 1]? =
            some ((tc0NodeToPairGC0 g).2.depth (d0 ++ [(tc0NodeToPairGC0 g).1.depth d0])) := by
          dsimp only [d2]
          rw [List.getElem?_append_right (by omega), show 2 * gs.length + 1 - d0.length = 1 by omega]; rfl
        have h_d1 : td1[gs.length]? = some (g.depth td0) := by
          dsimp only [td1]
          rw [← htd0_len, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · change v2[2 * gs.length]?.getD false = tv1[gs.length]?.getD false
          rw [h_a1, h_b1, hp1_eq]
        · change v2[2 * gs.length + 1]?.getD false = !(tv1[gs.length]?.getD false)
          rw [h_a2, h_b1, hp2_eq]; rfl
        · change d2[2 * gs.length]?.getD 0 = td1[gs.length]?.getD 0
          rw [h_c1, h_d1, hd1_eq]
        · change d2[2 * gs.length + 1]?.getD 0 = td1[gs.length]?.getD 0
          rw [h_c2, h_d1, hd2_eq]

private theorem flatMap_tc0Pair_length {n k : Nat} (gs : List (TC0BalancedNode n k)) :
    (gs.flatMap (fun g => let p := tc0NodeToPairGC0 g; [p.1, p.2])).length = 2 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.flatMap_cons, List.length_cons, List.length_append, List.length_nil, ih]; omega

private theorem flatMap_tc0Pair_getElem {n k : Nat} (gs : List (TC0BalancedNode n k)) (m : Nat)
    (hm : m < (gs.flatMap (fun g => let p := tc0NodeToPairGC0 g; [p.1, p.2])).length) :
    let flat := gs.flatMap (fun g => let p := tc0NodeToPairGC0 g; [p.1, p.2])
    ∃ j : Fin gs.length, (m = 2 * j.val ∨ m = 2 * j.val + 1) ∧
      flat[m]'hm =
        (if m % 2 = 0 then (tc0NodeToPairGC0 gs[j.val]).1 else (tc0NodeToPairGC0 gs[j.val]).2) := by
  induction gs generalizing m with
  | nil => simp at hm
  | cons g gs ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append]
      cases m with
      | zero => exact ⟨⟨0, by simp⟩, Or.inl rfl, rfl⟩
      | succ m' =>
          cases m' with
          | zero => exact ⟨⟨0, by simp⟩, Or.inr rfl, rfl⟩
          | succ m'' =>
              have hm'' : m'' < (gs.flatMap (fun g => let p := tc0NodeToPairGC0 g; [p.1, p.2])).length := by
                rw [flatMap_tc0Pair_length]
                rw [flatMap_tc0Pair_length] at hm
                simp only [List.length_cons] at hm
                omega
              obtain ⟨j, hj_eq, hget⟩ := ih m'' hm''
              refine ⟨⟨j.val + 1, by simp [j.isLt]⟩, ?_, ?_⟩
              · rcases hj_eq with rfl | rfl
                · left; dsimp only; omega
                · right; dsimp only; omega
              · have hmod : (m'' + 2) % 2 = m'' % 2 := by omega
                simp only [List.getElem_cons_succ, hmod]
                exact hget

/-- **Theorem 51 DAG Closure (`TC⁰(k) ⊆ GC⁰(k)`):**
Every well-formed `TC0BoundedBalance n k` circuit compiles to a well-formed `GC0Dag n k`
computing the identical Boolean function with `gateCount = 2 * C.gates.length` and depth
`= C.depth`. -/
theorem tc0BoundedBalance_subseteq_gc0 {n k : Nat} (C : TC0BoundedBalance n k)
    (hwf : C.WellFormed) :
    (tc0BoundedBalanceToGC0Dag C).WellFormed ∧
    (tc0BoundedBalanceToGC0Dag C).gateCount = 2 * C.gates.length ∧
    (tc0BoundedBalanceToGC0Dag C).depth = C.depth ∧
    ∀ x : Fin n → Bool, (tc0BoundedBalanceToGC0Dag C).eval x = C.eval x := by
  have hwf_gs : ∀ i : Fin C.gates.length, (C.gates[i.val]).valid i.val = true := hwf.2
  have hflat_len := flatMap_tc0Pair_length C.gates
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold tc0BoundedBalanceToGC0Dag
    dsimp only
    rw [hflat_len]
    have hwv := hwf.1
    cases hco : C.output
    · rfl
    · rfl
    · rename_i idx
      rw [hco] at hwv
      have hlt : idx < C.gates.length := of_decide_eq_true hwv
      exact decide_eq_true (by omega)
  · intro i
    have hi_len := i.isLt
    simp only [tc0BoundedBalanceToGC0Dag] at hi_len ⊢
    obtain ⟨j, hj_eq, hget⟩ := flatMap_tc0Pair_getElem C.gates i.val hi_len
    rw [hget]
    have hw_j := hwf.2 j
    have hcheck : ∀ b : Bool,
        (if b then (tc0NodeToPairGC0 C.gates[j.val]).1 else
          (tc0NodeToPairGC0 C.gates[j.val]).2).valid i.val = true := by
      intro b
      unfold GC0Node.valid
      cases b <;> dsimp only [tc0NodeToPairGC0] <;> rw [List.all_eq_true] <;>
        intro w hw_mem <;> rcases List.mem_map.mp hw_mem with ⟨q, _, rfl⟩ <;>
        have hqv := List.all_eq_true.mp hw_j (C.gates[j.val].inputs[q.val]'q.isLt)
          (List.getElem_mem q.isLt) <;>
        unfold tc0FlipWire <;>
        cases hqw : C.gates[j.val].inputs[q.val]'q.isLt
      · rfl
      · cases decide (C.gates[j.val].ltf.weights q < 0) <;> rfl
      · rename_i idx
        rw [hqw] at hqv
        have hidx : idx < j.val := of_decide_eq_true hqv
        cases decide (C.gates[j.val].ltf.weights q < 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact decide_eq_true (by rcases hj_eq with h | h <;> omega)
        · simp only [↓reduceIte]
          exact decide_eq_true (by rcases hj_eq with h | h <;> omega)
      · rfl
      · cases decide (C.gates[j.val].ltf.weights q < 0) <;> rfl
      · rename_i idx
        rw [hqw] at hqv
        have hidx : idx < j.val := of_decide_eq_true hqv
        cases decide (C.gates[j.val].ltf.weights q < 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact decide_eq_true (by rcases hj_eq with h | h <;> omega)
        · simp only [↓reduceIte]
          exact decide_eq_true (by rcases hj_eq with h | h <;> omega)
    by_cases hmod : i.val % 2 = 0
    · simp only [hmod, ↓reduceIte]; exact hcheck true
    · simp only [hmod, ↓reduceIte]; exact hcheck false
  · simp [tc0BoundedBalanceToGC0Dag, GC0Dag.gateCount, hflat_len]
  · have ⟨_, hd_len, hd_idx⟩ := tc0_pair_eval_and_depth (fun _ => false) C.gates hwf_gs
    unfold tc0BoundedBalanceToGC0Dag GC0Dag.depth TC0BoundedBalance.depth
    dsimp only
    let gcDs := GC0Dag.depths (C.gates.flatMap (fun g => let p := tc0NodeToPairGC0 g; [p.1, p.2]))
    let tcDs := TC0BoundedBalance.depths C.gates
    change gcDs.foldl max 0 = tcDs.foldl max 0
    have hlen_td : tcDs.length = C.gates.length := by
      dsimp only [tcDs, TC0BoundedBalance.depths]; rw [foldl_append_length_gc0]; simp
    apply Nat.le_antisymm
    · apply gc0Dag_foldl_max_le
      intro d hd_mem
      rcases List.mem_iff_getElem.mp hd_mem with ⟨m, hm, rfl⟩
      have hm2 : m < 2 * C.gates.length := by
        change gcDs.length = 2 * tcDs.length at hd_len
        omega
      have hidx : m / 2 < C.gates.length := by omega
      obtain ⟨_, _, hd0, hd1⟩ := hd_idx (m / 2) hidx
      have htd_len : m / 2 < tcDs.length := by omega
      have hmem_td : tcDs[m / 2] ∈ tcDs := List.getElem_mem htd_len
      have hle_c : tcDs[m / 2] ≤ tcDs.foldl max 0 := gc0Dag_le_foldl_max hmem_td (le_refl _)
      have hm_cases : m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1 := by omega
      rcases hm_cases with hm_eq | hm_eq
      · have hm20 : 2 * (m / 2) < gcDs.length := hm_eq ▸ hm
        have h0' : gcDs[2 * (m / 2)]'hm20 = tcDs[m / 2]'htd_len := by
          simpa [gcDs, tcDs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm20,
            List.getElem?_eq_getElem htd_len] using hd0
        have hm_get : gcDs[m]'hm = gcDs[2 * (m / 2)]'hm20 := by congr 1
        rw [hm_get, h0']; exact hle_c
      · have hm21 : 2 * (m / 2) + 1 < gcDs.length := hm_eq ▸ hm
        have h1' : gcDs[2 * (m / 2) + 1]'hm21 = tcDs[m / 2]'htd_len := by
          simpa [gcDs, tcDs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm21,
            List.getElem?_eq_getElem htd_len] using hd1
        have hm_get : gcDs[m]'hm = gcDs[2 * (m / 2) + 1]'hm21 := by congr 1
        rw [hm_get, h1']; exact hle_c
    · apply gc0Dag_foldl_max_le
      intro d hd_mem
      rcases List.mem_iff_getElem.mp hd_mem with ⟨idx, hidx, rfl⟩
      have hidx_gs : idx < C.gates.length := by omega
      obtain ⟨_, _, hd0, _⟩ := hd_idx idx hidx_gs
      have hgc_len : 2 * idx < gcDs.length := by
        change gcDs.length = 2 * tcDs.length at hd_len
        omega
      have hmem_gc := List.getElem_mem hgc_len
      have hle_gc := gc0Dag_le_foldl_max hmem_gc (le_refl _)
      have h0' : gcDs[2 * idx]'hgc_len = tcDs[idx]'hidx := by
        simpa [gcDs, tcDs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgc_len,
          List.getElem?_eq_getElem hidx] using hd0
      rw [← h0']
      exact hle_gc
  · intro x
    obtain ⟨_, _, h_idx⟩ := tc0_pair_eval_and_depth x C.gates hwf_gs
    unfold tc0BoundedBalanceToGC0Dag GC0Dag.eval TC0BoundedBalance.eval
    dsimp only
    cases hco : C.output
    · rfl
    · rfl
    · rename_i idx
      have hwv := hwf.1
      rw [hco] at hwv
      have hidx : idx < C.gates.length := of_decide_eq_true hwv
      exact (h_idx idx hidx).1

/-- Kernel-checked `[KUM23-E1]` examples verifying exact `SignedLTF.balance?` behavior on:
(1) mixed-sign weights `[1, -2, 3, -1, 4, 2]`, `θ = 5` (`balance? = some 4`, `orlike`),
(2) positive weights `[1, 1, 2, 2, 3, 4]` with negative threshold `θ = -5` (`balance? = some 4`,
`andlike` rather than `orlike`),
(3) degenerate all-zero `(w = 0, θ = 0)` (`balance? = none`), and
(4) strict-inequality tie `[1, 1, 1, 1]`, `θ = 2` (`balance? = some 2`, not `1`). -/
theorem probe1_ltf_balance_decide_checks :
    let wPos : Fin 6 → Int := ![1, -2, 3, -1, 4, 2]
    let gPos : SignedLTF 6 := ⟨wPos, 5⟩
    let gNeg : SignedLTF 6 := ⟨![1, 1, 2, 2, 3, 4], -5⟩
    let gZero : SignedLTF 4 := ⟨fun _ => 0, 0⟩
    let gTie : SignedLTF 4 := ⟨fun _ => 1, 2⟩
    gPos.balance? = some 4 ∧
    gNeg.balance? = some 4 ∧
    gZero.balance? = none ∧
    gTie.balance? = some 2 := by
  decide

end PNP.Kumar23GC0AndLTFBalanceCore
