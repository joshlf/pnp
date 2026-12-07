/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Allender89ProbGF2PolyAndParityCore
import Mathlib.Order.Interval.Finset.Nat

/-!
# Depth-3 Threshold Collapse and Majority Derandomization (`PNP.Allender89Depth3ThresholdCollapseCore`)

This module formalizes the threshold-circuit collapse and derandomization core of Eric Allender's
1989 simulation of `AC⁰` by quasipolynomial depth-3 unweighted threshold circuits (`MAJ ∘ MAJ ∘ AND`):

- Eric Allender (1989), *"A note on the power of threshold circuits"*,
  *Proceedings of the 30th Annual Symposium on Foundations of Computer Science (FOCS 1989)*,
  pp. 580–584 (`doi:10.1109/sfcs.1989.63538`).

Specifically, this module establishes:

1. **Concrete Depth-3 Unweighted Threshold Circuits (`Depth3MAJCircuit n`):**
   - Layer 1 (`ANDGate n`): conjunctions of Boolean literals (`Literal n`), with computable
     translation from `GF2Poly` monomials (`ANDGate.ofMonomial`).
   - Layer 2 (`UnweightedThrGate`): unweighted threshold gates summing unit-weight `+1` wires (each
     pointing to a Layer-1 `AND` gate or its negation) against a natural-number threshold `θ`.
   - Layer 3 (`Depth3MAJCircuit n`): a single unweighted top majority gate (`2 * count > topFanIn`)
     with explicit `WellFormed`, `topFanIn`, `maxMidFanIn`, `maxAndFanIn`, `totalSize`, and `eval`.
2. **Exact Telescoping `PARITY → MAJ ∘ MAJ` Identity (`parity_eq_alt_sum_thresholds`):**
   For every `S ≤ m`,
   `(if S % 2 = 1 then (1 : Int) else 0) = ∑_{j=1}^m (-1)^{j-1} · [j ≤ S]`.
   Replacing each negative term `-[j ≤ S]` by `[m + 1 - j ≤ m - S] - 1` (negated input wires,
   unit weight `+1`) yields the exact natural-number identity
   `posParityThresholdCount m S = m / 2 + (if S % 2 = 1 then 1 else 0)`.
   Summing across any odd number `T` of `GF(2)` polynomials (`PARITY ∘ AND` subcircuits) and
   padding with at most `T` constant-`false` Layer-2 gates compiles `MAJ(P₁, …, P_T)` with **zero
   error** into a single well-formed `Depth3MAJCircuit n` of size `≤ 1 + T * (2 * M + 1)`.
3. **Pure-`ℕ` Majority Amplification and Adleman Union Bound (`allender89_adleman_majority_derand`):**
   Using a pure-`ℕ` moment-generating weight `3 ^ (#bad)` on `T = 8 * n + 1` independent trials,
   error rate `≤ 1/4` amplifies to `2 * 2^n * badTupleCard ≤ N^T`, guaranteeing by the union bound
   a single fixed `(8 * n + 1)`-tuple of seeds whose majority agrees with `C.eval x` on **every**
   `x : Fin n → Bool` simultaneously (`allender89_ac0_to_depth3_maj`).
-/

namespace PNP.Allender89Depth3ThresholdCollapseCore

open PNP.Allender89ProbGF2PolyAndParityCore

/-! ## Section 1: Concrete Depth-3 Unweighted Threshold Circuits (`MAJ ∘ MAJ ∘ AND`) -/

/-- A Boolean literal over `n` variables, representing `x_var` when `negated = false` and
`!(x_var)` when `negated = true`. -/
structure Literal (n : Nat) where
  -- Variable index in `Fin n`.
  var : Fin n
  -- Polarity flag: `false` for positive `x_i`, `true` for negated `!x_i`.
  negated : Bool
  deriving DecidableEq

namespace Literal

/-- Evaluates a literal on an input vector `x : Fin n → Bool`. -/
def eval {n : Nat} (l : Literal n) (x : Fin n → Bool) : Bool :=
  if l.negated then !(x l.var) else x l.var

end Literal

/-- Layer-1 conjunction gate (`ANDGate n`) computing the `AND` of an explicit list of literals. -/
structure ANDGate (n : Nat) where
  -- Literals entering this conjunction gate.
  lits : List (Literal n)
  deriving DecidableEq

namespace ANDGate

/-- Fan-in of an `ANDGate`, equal to the number of literals in its conjunction. -/
def fanIn {n : Nat} (g : ANDGate n) : Nat :=
  g.lits.length

/-- Evaluates an `ANDGate` on an input `x : Fin n → Bool`. -/
def eval {n : Nat} (g : ANDGate n) (x : Fin n → Bool) : Bool :=
  g.lits.all (fun l => l.eval x)

/-- Computably converts a multilinear monomial `m : Finset (Fin n)` into a positive `ANDGate n`
with exact fan-in `m.card`. -/
def ofMonomial {n : Nat} (m : Finset (Fin n)) : ANDGate n :=
  ⟨((List.finRange n).filter (fun i => decide (i ∈ m))).map (fun i => ⟨i, false⟩)⟩

/-- `ANDGate.ofMonomial m` evaluates identically to `evalMono m x`. -/
theorem eval_ofMonomial {n : Nat} (m : Finset (Fin n)) (x : Fin n → Bool) :
    (ofMonomial m).eval x = evalMono m x := by
  unfold eval ofMonomial evalMono
  rw [List.all_map]
  by_cases h : ∀ i ∈ m, x i = true
  · rw [decide_eq_true_eq.mpr h, List.all_eq_true]
    intro i hi
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
    simpa [Literal.eval] using h i hi
  · rw [decide_eq_false_iff_not.mpr h]
    rw [Bool.eq_false_iff]
    intro hall
    apply h
    intro i hi
    have hmem : i ∈ (List.finRange n).filter (fun j => decide (j ∈ m)) := by
      simp [hi]
    have hi_true := List.all_eq_true.mp hall i hmem
    simpa [Literal.eval] using hi_true

/-- `ANDGate.ofMonomial m` has fan-in equal to `m.card`. -/
theorem fanIn_ofMonomial {n : Nat} (m : Finset (Fin n)) :
    (ofMonomial m).fanIn = m.card := by
  unfold fanIn ofMonomial
  rw [List.length_map]
  let L := (List.finRange n).filter (fun i => decide (i ∈ m))
  have hnodup : L.Nodup := (List.nodup_finRange n).filter _
  have htoFinset : L.toFinset = m := by
    ext i
    simp [L]
  change L.length = m.card
  rw [← htoFinset, List.toFinset_card_of_nodup hnodup]

end ANDGate

/-- Layer-2 unweighted threshold gate: outputs `true` iff at least `threshold` of its unit-weight
input wires (each referencing a Layer-1 `ANDGate` index and a polarity flag) evaluate to `true`. -/
structure UnweightedThrGate where
  -- Input wire references `(andIdx, negated)` with unit weight `+1`.
  inputs : List (Nat × Bool)
  -- Natural-number unweighted threshold `θ`.
  threshold : Nat
  deriving DecidableEq

namespace UnweightedThrGate

/-- Fan-in of an `UnweightedThrGate`. -/
def fanIn (g : UnweightedThrGate) : Nat :=
  g.inputs.length

/-- Evaluates a single wire reference `(idx, neg)` against a vector of Layer-1 `AND` values. -/
def evalWire (andVals : List Bool) (w : Nat × Bool) : Bool :=
  let v := andVals.getD w.1 false
  if w.2 then !v else v

/-- Evaluates an `UnweightedThrGate` against a list of Layer-1 `AND` gate outputs. -/
def eval (g : UnweightedThrGate) (andVals : List Bool) : Bool :=
  decide (g.threshold ≤ g.inputs.countP (evalWire andVals))

/-- Constant-`false` Layer-2 threshold gate (`0` inputs, threshold `1`). -/
def constFalse : UnweightedThrGate :=
  ⟨[], 1⟩

/-- `constFalse` always evaluates to `false`. -/
@[simp] theorem eval_constFalse (andVals : List Bool) :
    constFalse.eval andVals = false := by
  simp [constFalse, eval]

/-- `constFalse` has fan-in `0`. -/
@[simp] theorem fanIn_constFalse : constFalse.fanIn = 0 := rfl

end UnweightedThrGate

/-- Concrete unweighted depth-3 `MAJ ∘ MAJ ∘ AND` circuit on `n` Boolean inputs:
Layer 1 is a shared bank of `ANDGate n`s, Layer 2 is a list of `UnweightedThrGate`s reading from
Layer 1, and Layer 3 is a single unweighted strict-majority gate (`2 * trueCount > midGates.length`)
with unit `+1` weights and zero large integer weights. -/
structure Depth3MAJCircuit (n : Nat) where
  -- Layer-1 bank of `AND` gates.
  andGates : List (ANDGate n)
  -- Layer-2 bank of unweighted threshold gates feeding the top `MAJ` gate.
  midGates : List UnweightedThrGate
  deriving DecidableEq

namespace Depth3MAJCircuit

/-- Well-formedness predicate: every Layer-2 wire index points to a valid Layer-1 `ANDGate`. -/
def WellFormed {n : Nat} (C : Depth3MAJCircuit n) : Prop :=
  ∀ g ∈ C.midGates, ∀ w ∈ g.inputs, w.1 < C.andGates.length

/-- Fan-in of the top `MAJ` gate (number of Layer-2 unweighted threshold gates). -/
def topFanIn {n : Nat} (C : Depth3MAJCircuit n) : Nat :=
  C.midGates.length

/-- Maximum fan-in among all Layer-2 unweighted threshold gates. -/
def maxMidFanIn {n : Nat} (C : Depth3MAJCircuit n) : Nat :=
  C.midGates.foldr (fun g acc => max g.fanIn acc) 0

/-- Maximum fan-in among all Layer-1 `AND` gates. -/
def maxAndFanIn {n : Nat} (C : Depth3MAJCircuit n) : Nat :=
  C.andGates.foldr (fun g acc => max g.fanIn acc) 0

/-- Total gate count of a `Depth3MAJCircuit`: 1 top `MAJ` gate plus Layer-2 and Layer-1 gates. -/
def totalSize {n : Nat} (C : Depth3MAJCircuit n) : Nat :=
  1 + C.midGates.length + C.andGates.length

/-- Evaluates a `Depth3MAJCircuit n` on input `x : Fin n → Bool`. -/
def eval {n : Nat} (C : Depth3MAJCircuit n) (x : Fin n → Bool) : Bool :=
  let andVals := C.andGates.map (fun g => g.eval x)
  decide (2 * C.midGates.countP (fun g => g.eval andVals) > C.midGates.length)

private theorem foldr_max_le {α : Type} (l : List α) (f : α → Nat) (B : Nat)
    (h : ∀ a ∈ l, f a ≤ B) : l.foldr (fun a acc => max (f a) acc) 0 ≤ B := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.foldr_cons]
      exact Nat.max_le.mpr ⟨h a List.mem_cons_self,
        ih (fun b hb => h b (List.mem_cons_of_mem a hb))⟩

/-- `maxAndFanIn C ≤ D` whenever every Layer-1 `ANDGate` has fan-in at most `D`. -/
theorem maxAndFanIn_le_of_forall {n : Nat} (C : Depth3MAJCircuit n) (D : Nat)
    (h : ∀ g ∈ C.andGates, g.fanIn ≤ D) : C.maxAndFanIn ≤ D :=
  foldr_max_le C.andGates ANDGate.fanIn D h

/-- `maxMidFanIn C ≤ M` whenever every Layer-2 `UnweightedThrGate` has fan-in at most `M`. -/
theorem maxMidFanIn_le_of_forall {n : Nat} (C : Depth3MAJCircuit n) (M : Nat)
    (h : ∀ g ∈ C.midGates, g.fanIn ≤ M) : C.maxMidFanIn ≤ M :=
  foldr_max_le C.midGates UnweightedThrGate.fanIn M h

end Depth3MAJCircuit

/-! ## Section 2: Exact Telescoping `PARITY → MAJ ∘ MAJ` Identity -/

/-- Exact telescoping identity (Allender 1989): for every `m` and `S ≤ m`,
the parity bit `(S % 2 = 1)` equals the alternating sum of threshold indicators
`∑_{j=1}^m (-1)^{j - 1} · [j ≤ S]`. -/
theorem parity_eq_alt_sum_thresholds (m S : Nat) (hS : S ≤ m) :
    (if S % 2 = 1 then (1 : Int) else 0) =
      ∑ j ∈ Finset.Icc 1 m,
        (if j % 2 = 1 then (1 : Int) else -1) * (if j ≤ S then 1 else 0) := by
  induction m generalizing S with
  | zero =>
      have hS0 : S = 0 := Nat.le_zero.mp hS
      subst hS0
      simp
  | succ m' ih =>
      have hsplit : Finset.Icc 1 (m' + 1) = insert (m' + 1) (Finset.Icc 1 m') := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m' + 1 ∉ Finset.Icc 1 m' := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnotmem]
      by_cases hlt : S ≤ m'
      · have htop : ¬ (m' + 1 ≤ S) := by omega
        simp only [htop, ↓reduceIte, mul_zero, zero_add]
        exact ih S hlt
      · have hEq : S = m' + 1 := by omega
        subst hEq
        have htail :
            ∑ j ∈ Finset.Icc 1 m',
              (if j % 2 = 1 then (1 : Int) else -1) * (if j ≤ m' + 1 then 1 else 0) =
            ∑ j ∈ Finset.Icc 1 m',
              (if j % 2 = 1 then (1 : Int) else -1) * (if j ≤ m' then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro j hj
          simp only [Finset.mem_Icc] at hj
          have hj1 : j ≤ m' + 1 := Nat.le_succ_of_le hj.2
          simp [hj.2, hj1]
        rw [htail, ← ih m' (Nat.le_refl m')]
        simp only [Nat.le_refl, ↓reduceIte, mul_one]
        by_cases hpar : m' % 2 = 1
        · have hsucc : (m' + 1) % 2 = 0 := by omega
          simp [hpar, hsucc]
        · have h0 : m' % 2 = 0 := by omega
          have hsucc : (m' + 1) % 2 = 1 := by omega
          simp [h0, hsucc]

/-- Parity of a list of Booleans via `foldr Bool.xor false`. -/
def listParity (ys : List Bool) : Bool :=
  ys.foldr Bool.xor false

/-- `listParity ys` is `true` iff the number of `true` entries in `ys` is odd. -/
theorem listParity_eq_count_mod_two (ys : List Bool) :
    listParity ys = decide (ys.countP (fun b => b) % 2 = 1) := by
  induction ys with
  | nil => rfl
  | cons b rest ih =>
      simp only [listParity, List.foldr_cons, List.countP_cons] at ih ⊢
      rw [ih]
      cases b
      · simp
      · simp only [↓reduceIte, Bool.true_xor]
        by_cases h : rest.countP (fun x => x) % 2 = 1
        · have h2 : (rest.countP (fun x => x) + 1) % 2 = 0 := by omega
          simp [h, h2]
        · have h2 : (rest.countP (fun x => x) + 1) % 2 = 1 := by omega
          simp [h, h2]

/-- Evaluating a `GF2Poly n` equals `listParity` of the evaluations of its monomials. -/
theorem gf2Poly_eval_eq_listParity {n : Nat} (p : GF2Poly n) (x : Fin n → Bool) :
    GF2Poly.eval p x = listParity (p.map (fun m => evalMono m x)) := by
  induction p with
  | nil => rfl
  | cons m rest ih =>
      simp only [GF2Poly.eval_cons, List.map_cons, listParity, List.foldr_cons] at ih ⊢
      rw [ih]

/-- Specification of the `m` unweighted unit-weight Layer-2 threshold gates representing `PARITY_m`:
for each `j ∈ {1, …, m}`, odd `j` emits `(false, j)` (testing `S ≥ j` on positive wires) and even
`j` emits `(true, m + 1 - j)` (testing `m - S ≥ m + 1 - j`, i.e., `S < j`, on negated wires). -/
def parityThrSpecs (m : Nat) : List (Bool × Nat) :=
  (List.range m).map (fun idx =>
    let j := idx + 1
    if j % 2 = 1 then (false, j) else (true, m + 1 - j))

/-- `parityThrSpecs m` has exact length `m`. -/
@[simp] theorem length_parityThrSpecs (m : Nat) : (parityThrSpecs m).length = m := by
  simp [parityThrSpecs]

private theorem countP_range_eq_sum_Icc (m : Nat) (p : Nat → Bool) :
    ((List.range m).countP (fun idx => p (idx + 1)) : Int) =
      ∑ j ∈ Finset.Icc 1 m, if p j = true then (1 : Int) else 0 := by
  induction m with
  | zero => simp
  | succ m' ih =>
      rw [List.range_succ, List.countP_append, List.countP_singleton]
      have hsplit : Finset.Icc 1 (m' + 1) = insert (m' + 1) (Finset.Icc 1 m') := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m' + 1 ∉ Finset.Icc 1 m' := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnotmem, Nat.cast_add, ih]
      cases p (m' + 1) <;> simp [add_comm]

private theorem card_even_Icc (m : Nat) :
    (∑ j ∈ Finset.Icc 1 m, if j % 2 = 1 then (0 : Int) else 1) = ((m / 2 : Nat) : Int) := by
  induction m with
  | zero => simp
  | succ m' ih =>
      have hsplit : Finset.Icc 1 (m' + 1) = insert (m' + 1) (Finset.Icc 1 m') := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m' + 1 ∉ Finset.Icc 1 m' := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnotmem, ih]
      by_cases h : (m' + 1) % 2 = 1
      · have hdiv : (m' + 1) / 2 = m' / 2 := by omega
        simp only [h, ↓reduceIte, zero_add, hdiv]
      · have hdiv : (m' + 1) / 2 = m' / 2 + 1 := by omega
        simp only [h, ↓reduceIte, hdiv, Nat.cast_add, Nat.cast_one]
        omega

/-- **Exact Nonnegative Unit-Weight Telescoping Identity (`posParityThresholdCount_eq`):**
Summing the `m` unit-weight positive/negated threshold gates of `parityThrSpecs m` on any count
`S ≤ m` yields **exactly `m / 2 + (if S % 2 = 1 then 1 else 0)`**. -/
theorem posParityThresholdCount_eq (m S : Nat) (hS : S ≤ m) :
    (parityThrSpecs m).countP (fun sp => decide (sp.2 ≤ (if sp.1 then m - S else S))) =
      m / 2 + (if S % 2 = 1 then 1 else 0) := by
  apply Int.ofNat.inj
  unfold parityThrSpecs
  rw [List.countP_map]
  let p : Nat → Bool := fun j =>
    if j % 2 = 1 then decide (j ≤ S) else decide (m + 1 - j ≤ m - S)
  have hfun : (fun idx =>
      decide ((if (idx + 1) % 2 = 1 then (false, idx + 1) else (true, m + 1 - (idx + 1))).2 ≤
        if (if (idx + 1) % 2 = 1 then (false, idx + 1) else (true, m + 1 - (idx + 1))).1
        then m - S else S)) = (fun idx => p (idx + 1)) := by
    funext idx
    dsimp only [p]
    split <;> simp
  change ((List.range m).countP
    (fun idx =>
      decide ((if (idx + 1) % 2 = 1 then (false, idx + 1) else (true, m + 1 - (idx + 1))).2 ≤
        if (if (idx + 1) % 2 = 1 then (false, idx + 1) else (true, m + 1 - (idx + 1))).1
        then m - S else S)) : Int) = _
  rw [hfun, countP_range_eq_sum_Icc]
  have hterm :
      ∑ j ∈ Finset.Icc 1 m, (if p j = true then (1 : Int) else 0) =
      ∑ j ∈ Finset.Icc 1 m,
        ((if j % 2 = 1 then (0 : Int) else 1) +
          (if j % 2 = 1 then (1 : Int) else -1) * (if j ≤ S then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_Icc] at hj
    dsimp only [p]
    by_cases hodd : j % 2 = 1
    · by_cases hjS : j ≤ S <;> simp [hodd, hjS]
    · by_cases hjS : j ≤ S
      · have hnot : ¬ (m + 1 - j ≤ m - S) := by omega
        simp [hodd, hjS, hnot]
      · have hyes : m + 1 - j ≤ m - S := by omega
        simp [hodd, hjS, hyes]
  rw [hterm, Finset.sum_add_distrib, card_even_Icc, ← parity_eq_alt_sum_thresholds m S hS]
  split <;> simp

/-! ## Section 3: Exact Zero-Error Compilation of `MAJ(P₁, …, P_T)` into `Depth3MAJCircuit` -/

/-- Builds the `m = p.length` Layer-2 unweighted threshold gates for a single `GF2Poly` whose
`m` Layer-1 `AND` gates occupy slice `[base, base + m)` of `andGates`. -/
def compilePolyMidGates (base m : Nat) : List UnweightedThrGate :=
  (parityThrSpecs m).map (fun sp =>
    ⟨(List.range m).map (fun i => (base + i, sp.1)), sp.2⟩)

/-- `compilePolyMidGates base m` emits exactly `m` Layer-2 threshold gates. -/
@[simp] theorem length_compilePolyMidGates (base m : Nat) :
    (compilePolyMidGates base m).length = m := by
  simp [compilePolyMidGates]

/-- Every gate in `compilePolyMidGates base m` has fan-in equal to `m`. -/
theorem fanIn_mem_compilePolyMidGates {base m : Nat} {g : UnweightedThrGate}
    (hg : g ∈ compilePolyMidGates base m) : g.fanIn = m := by
  simp only [compilePolyMidGates, List.mem_map] at hg
  rcases hg with ⟨sp, _, rfl⟩
  simp [UnweightedThrGate.fanIn]

/-- Every wire reference inside `compilePolyMidGates base m` lies strictly below `base + m`. -/
theorem wire_lt_compilePolyMidGates {base m : Nat} {g : UnweightedThrGate}
    (hg : g ∈ compilePolyMidGates base m) {w : Nat × Bool} (hw : w ∈ g.inputs) :
    w.1 < base + m := by
  simp only [compilePolyMidGates, List.mem_map] at hg
  rcases hg with ⟨sp, _, rfl⟩
  simp only [List.mem_map, List.mem_range] at hw
  rcases hw with ⟨i, hi, rfl⟩
  omega

private theorem countP_range_slice (andVals : List Bool) (base m : Nat) (neg : Bool) :
    ((List.range m).map (fun i => (base + i, neg))).countP (UnweightedThrGate.evalWire andVals) =
      if neg then
        m - ((List.range m).countP (fun i => andVals.getD (base + i) false))
      else
        (List.range m).countP (fun i => andVals.getD (base + i) false) := by
  rw [List.countP_map]
  cases neg
  · simp [UnweightedThrGate.evalWire, Function.comp_def]
  · simp only [↓reduceIte]
    have h := List.length_eq_countP_add_countP (l := List.range m)
      (p := fun i => andVals.getD (base + i) false)
    rw [List.length_range] at h
    have hneg :
        (List.range m).countP (fun i => decide (¬ (andVals.getD (base + i) false = true))) =
        (List.range m).countP (fun i => !(andVals.getD (base + i) false)) := by
      apply List.countP_congr
      intro i _
      cases andVals.getD (base + i) false <;> simp
    rw [hneg] at h
    have heq : (fun i => UnweightedThrGate.evalWire andVals (base + i, true)) =
        (fun i => !(andVals.getD (base + i) false)) := by
      funext i
      simp [UnweightedThrGate.evalWire]
    change (List.range m).countP (fun i => UnweightedThrGate.evalWire andVals (base + i, true)) = _
    rw [heq]
    omega

private theorem countP_range_eq_countP_slice {α : Type} (l : List α) (f : α → Bool) :
    (List.range l.length).countP (fun i => (l.map f).getD i false) = l.countP f := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
      simp only [List.map_cons, List.getD_cons_zero, List.countP_cons]
      have hshift : (fun x => (f a :: rest.map f).getD (x + 1) false) =
          (fun x => (rest.map f).getD x false) := by
        funext x
        simp
      change (List.range rest.length).countP (fun x => (f a :: rest.map f).getD (x + 1) false) +
          (if f a = true then 1 else 0) = rest.countP f + (if f a = true then 1 else 0)
      rw [hshift, ih]

private theorem countP_range_append_slice (pre mid post : List Bool) :
    (List.range mid.length).countP (fun i => (pre ++ mid ++ post).getD (pre.length + i) false) =
      (List.range mid.length).countP (fun i => mid.getD i false) := by
  apply List.countP_congr
  intro i hi
  rw [List.mem_range] at hi
  rw [List.append_assoc]
  have h1 : pre.length + i < (pre ++ (mid ++ post)).length := by
    simp only [List.length_append]; omega
  simp only [List.getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getElem_append_right (Nat.le_add_right _ _)]
  have hsub : pre.length + i - pre.length = i := Nat.add_sub_cancel_left _ _
  simp only [hsub, List.getElem_append_left hi]

/-- Exact evaluation of `compilePolyMidGates` on any `andVals = pre ++ mid ++ post` where
`mid = p.map (fun m => evalMono m x)`: the count of satisfied Layer-2 threshold gates is
**exactly `p.length / 2 + (if p.eval x then 1 else 0)`**. -/
theorem countP_compilePolyMidGates {n : Nat} (p : GF2Poly n) (x : Fin n → Bool)
    (pre post : List Bool) :
    let mid := p.map (fun m => evalMono m x)
    let andVals := pre ++ mid ++ post
    (compilePolyMidGates pre.length p.length).countP (fun g => g.eval andVals) =
      p.length / 2 + (if GF2Poly.eval p x then 1 else 0) := by
  intro mid andVals
  have hmidLen : mid.length = p.length := List.length_map ..
  unfold compilePolyMidGates
  rw [List.countP_map]
  let S := p.countP (fun m => evalMono m x)
  have hS_le : S ≤ p.length := List.countP_le_length
  have hS_eq : (List.range p.length).countP (fun i => andVals.getD (pre.length + i) false) = S := by
    rw [← hmidLen]
    rw [countP_range_append_slice pre mid post]
    rw [hmidLen]
    simpa [mid, S] using countP_range_eq_countP_slice p (fun m => evalMono m x)
  have hfun : (fun sp : Bool × Nat =>
      UnweightedThrGate.eval ⟨(List.range p.length).map (fun i => (pre.length + i, sp.1)), sp.2⟩
        andVals) =
      (fun sp : Bool × Nat => decide (sp.2 ≤ (if sp.1 then p.length - S else S))) := by
    funext sp
    unfold UnweightedThrGate.eval
    rw [countP_range_slice andVals pre.length p.length sp.1, hS_eq]
  change (parityThrSpecs p.length).countP
    (fun sp => UnweightedThrGate.eval
      ⟨(List.range p.length).map (fun i => (pre.length + i, sp.1)), sp.2⟩ andVals) = _
  rw [hfun, posParityThresholdCount_eq p.length S hS_le]
  have hpar : GF2Poly.eval p x = decide (S % 2 = 1) := by
    rw [gf2Poly_eval_eq_listParity, listParity_eq_count_mod_two, List.countP_map]
    rfl
  rw [hpar]
  by_cases hodd : S % 2 = 1 <;> simp [hodd]

/-- Accumulates Layer-1 `AND` gates for a list of `GF2Poly n`s by concatenating
`ANDGate.ofMonomial` across all monomials. -/
def concatPolyAndGates {n : Nat} (ps : List (GF2Poly n)) : List (ANDGate n) :=
  ps.flatMap (fun p => p.map ANDGate.ofMonomial)

/-- Recursively constructs the Layer-2 threshold gates for a list of `GF2Poly n`s starting at
Layer-1 offset `base`. -/
def concatPolyMidGates {n : Nat} (base : Nat) : List (GF2Poly n) → List UnweightedThrGate
  | [] => []
  | p :: rest => compilePolyMidGates base p.length ++ concatPolyMidGates (base + p.length) rest

/-- Total number of monomials across a list of `GF2Poly n`s. -/
def totalMonomials {n : Nat} (ps : List (GF2Poly n)) : Nat :=
  (ps.map List.length).sum

/-- Sum of `p.length / 2` across all `p ∈ ps` (the exact additive baseline of the unit-weight
telescoping encoding). -/
def totalHalfBaseline {n : Nat} (ps : List (GF2Poly n)) : Nat :=
  (ps.map (fun p => p.length / 2)).sum

/-- Number of constant-`false` padding gates needed to turn the unweighted threshold sum
`≥ totalHalfBaseline ps + (ps.length + 1) / 2` into pure strict majority (`2 * sum > topFanIn`). -/
def majPadCount {n : Nat} (ps : List (GF2Poly n)) : Nat :=
  2 * (totalHalfBaseline ps + (ps.length + 1) / 2) - 1 - totalMonomials ps

/-- **Exact `MAJ(P₁, …, P_T) → Depth3MAJCircuit` Compiler (`compileMajOfGF2Polys`):**
Given a list `ps` of `GF(2)` polynomials (each a `PARITY ∘ AND` subcircuit), compiles their
majority into a single unweighted `Depth3MAJCircuit n` with zero large weights and zero negative
weights at the top gate. -/
def compileMajOfGF2Polys {n : Nat} (ps : List (GF2Poly n)) : Depth3MAJCircuit n where
  andGates := concatPolyAndGates ps
  midGates := concatPolyMidGates 0 ps ++ List.replicate (majPadCount ps) UnweightedThrGate.constFalse

/-- Length of `concatPolyAndGates ps` equals `totalMonomials ps`. -/
theorem length_concatPolyAndGates {n : Nat} (ps : List (GF2Poly n)) :
    (concatPolyAndGates ps).length = totalMonomials ps := by
  induction ps with
  | nil => simp [concatPolyAndGates, totalMonomials]
  | cons p rest ih =>
      simp only [concatPolyAndGates, List.flatMap_cons, List.length_append, List.length_map,
        totalMonomials, List.map_cons, List.sum_cons] at ih ⊢
      omega

/-- Length of `concatPolyMidGates base ps` equals `totalMonomials ps`. -/
theorem length_concatPolyMidGates {n : Nat} (base : Nat) (ps : List (GF2Poly n)) :
    (concatPolyMidGates base ps).length = totalMonomials ps := by
  induction ps generalizing base with
  | nil => simp [concatPolyMidGates, totalMonomials]
  | cons p rest ih =>
      have htot : totalMonomials (p :: rest) = p.length + totalMonomials rest := rfl
      rw [htot]
      simp only [concatPolyMidGates, List.length_append, length_compilePolyMidGates, ih]

private theorem wire_lt_concatPolyMidGates {n : Nat} (base : Nat) (ps : List (GF2Poly n)) :
    ∀ g ∈ concatPolyMidGates base ps, ∀ w ∈ g.inputs, w.1 < base + totalMonomials ps := by
  induction ps generalizing base with
  | nil => intro _ hg; cases hg
  | cons p rest ih =>
      intro g hg w hw
      simp only [concatPolyMidGates, List.mem_append] at hg
      have htot : totalMonomials (p :: rest) = p.length + totalMonomials rest := rfl
      rw [htot]
      rcases hg with hhead | htail
      · have hlt := wire_lt_compilePolyMidGates hhead hw
        omega
      · have hlt := ih (base + p.length) g htail w hw
        omega

/-- Every `Depth3MAJCircuit` produced by `compileMajOfGF2Polys` is `WellFormed`. -/
theorem compileMajOfGF2Polys_wellFormed {n : Nat} (ps : List (GF2Poly n)) :
    (compileMajOfGF2Polys ps).WellFormed := by
  intro g hg w hw
  dsimp only [compileMajOfGF2Polys] at hg ⊢
  rw [List.mem_append] at hg
  rw [length_concatPolyAndGates]
  rcases hg with hmain | hpad
  · have hlt := wire_lt_concatPolyMidGates 0 ps g hmain w hw
    simpa using hlt
  · have hcf := List.eq_of_mem_replicate hpad
    subst hcf
    cases hw

private theorem eval_concatPolyAndGates {n : Nat} (ps : List (GF2Poly n)) (x : Fin n → Bool) :
    (concatPolyAndGates ps).map (fun g => g.eval x) =
      ps.flatMap (fun p => p.map (fun m => evalMono m x)) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      change (p.map ANDGate.ofMonomial ++ concatPolyAndGates rest).map (fun g => g.eval x) = _
      rw [List.map_append, ih, List.map_map, List.flatMap_cons]
      congr 1
      apply List.map_congr_left
      intro m _
      exact ANDGate.eval_ofMonomial m x

private theorem countP_concatPolyMidGates {n : Nat} (ps : List (GF2Poly n)) (x : Fin n → Bool)
    (pre : List Bool) :
    let body := ps.flatMap (fun p => p.map (fun m => evalMono m x))
    (concatPolyMidGates pre.length ps).countP (fun g => g.eval (pre ++ body)) =
      totalHalfBaseline ps + ps.countP (fun p => GF2Poly.eval p x) := by
  induction ps generalizing pre with
  | nil => simp [concatPolyMidGates, totalHalfBaseline]
  | cons p rest ih =>
      intro body
      have hhb : totalHalfBaseline (p :: rest) = p.length / 2 + totalHalfBaseline rest := rfl
      rw [hhb]
      simp only [concatPolyMidGates, List.countP_append, List.countP_cons]
      let mid := p.map (fun m => evalMono m x)
      let tail := rest.flatMap (fun q => q.map (fun m => evalMono m x))
      have hbody : pre ++ body = pre ++ mid ++ tail := by
        simp [body, mid, tail, List.append_assoc]
      have hhead : (compilePolyMidGates pre.length p.length).countP
          (fun g => g.eval (pre ++ body)) =
          p.length / 2 + (if GF2Poly.eval p x then 1 else 0) := by
        rw [hbody]
        exact countP_compilePolyMidGates p x pre tail
      have hlen : (pre ++ mid).length = pre.length + p.length := by
        simp [mid]
      have htail : (concatPolyMidGates (pre.length + p.length) rest).countP
          (fun g => g.eval (pre ++ body)) =
          totalHalfBaseline rest + rest.countP (fun q => GF2Poly.eval q x) := by
        rw [hbody, ← hlen]
        exact ih (pre ++ mid)
      rw [hhead, htail]
      omega

private theorem two_mul_halfBaseline_bounds {n : Nat} (ps : List (GF2Poly n)) :
    totalMonomials ps ≤ 2 * totalHalfBaseline ps + ps.length ∧
    2 * totalHalfBaseline ps ≤ totalMonomials ps := by
  induction ps with
  | nil => simp [totalMonomials, totalHalfBaseline]
  | cons p rest ih =>
      have htot : totalMonomials (p :: rest) = p.length + totalMonomials rest := rfl
      have hhb : totalHalfBaseline (p :: rest) = p.length / 2 + totalHalfBaseline rest := rfl
      rw [htot, hhb, List.length_cons]
      omega

/-- Exact padding-count upper bound: for any odd-length list `ps`, `majPadCount ps ≤ ps.length`
and `totalMonomials ps + majPadCount ps = 2 * (totalHalfBaseline ps + (ps.length + 1) / 2) - 1`. -/
theorem majPadCount_spec {n : Nat} (ps : List (GF2Poly n)) (hodd : ps.length % 2 = 1) :
    majPadCount ps ≤ ps.length ∧
    totalMonomials ps + majPadCount ps =
      2 * (totalHalfBaseline ps + (ps.length + 1) / 2) - 1 := by
  have ⟨h1, h2⟩ := two_mul_halfBaseline_bounds ps
  unfold majPadCount
  omega

/-- **Exact Zero-Error `MAJ ∘ PARITY ∘ AND → MAJ ∘ MAJ ∘ AND` Equivalence
(`compileMajOfGF2Polys_eval`):**
For ANY odd-length list `ps` of `GF(2)` polynomials and EVERY input `x : Fin n → Bool`,
`(compileMajOfGF2Polys ps).eval x` equals the exact majority `2 * #{p ∈ ps | p.eval x} > ps.length`
with **zero error**. -/
theorem compileMajOfGF2Polys_eval {n : Nat} (ps : List (GF2Poly n)) (hodd : ps.length % 2 = 1)
    (x : Fin n → Bool) :
    (compileMajOfGF2Polys ps).eval x =
      decide (2 * ps.countP (fun p => GF2Poly.eval p x) > ps.length) := by
  unfold Depth3MAJCircuit.eval compileMajOfGF2Polys
  simp only [List.countP_append, List.length_append, List.length_replicate,
    length_concatPolyMidGates]
  rw [eval_concatPolyAndGates]
  have hpadZero :
      (List.replicate (majPadCount ps) UnweightedThrGate.constFalse).countP
        (fun g => g.eval (ps.flatMap (fun p => p.map (fun m => evalMono m x)))) = 0 := by
    rw [List.countP_eq_zero]
    intro g hg
    have hcf := List.eq_of_mem_replicate hg
    subst hcf
    simp
  rw [hpadZero, Nat.add_zero]
  have hmain := countP_concatPolyMidGates ps x []
  simp only [List.length_nil, List.nil_append] at hmain
  rw [hmain]
  have ⟨_, htot⟩ := majPadCount_spec ps hodd
  rw [htot]
  by_cases hmaj : 2 * ps.countP (fun p => GF2Poly.eval p x) > ps.length
  · have hlhs : 2 * (totalHalfBaseline ps + ps.countP (fun p => GF2Poly.eval p x)) >
        2 * (totalHalfBaseline ps + (ps.length + 1) / 2) - 1 := by omega
    simp [hmaj, hlhs]
  · have hlhs : ¬ (2 * (totalHalfBaseline ps + ps.countP (fun p => GF2Poly.eval p x)) >
        2 * (totalHalfBaseline ps + (ps.length + 1) / 2) - 1) := by omega
    simp [hmaj, hlhs]

private theorem totalMonomials_le {n : Nat} (ps : List (GF2Poly n)) (M : Nat)
    (hM : ∀ p ∈ ps, GF2Poly.monomialCount p ≤ M) :
    totalMonomials ps ≤ ps.length * M := by
  induction ps with
  | nil => simp [totalMonomials]
  | cons p rest ih =>
      simp only [totalMonomials, List.map_cons, List.sum_cons, List.length_cons]
      have hp : p.length ≤ M := hM p List.mem_cons_self
      have hrest := ih (fun q hq => hM q (List.mem_cons_of_mem p hq))
      calc p.length + totalMonomials rest
          ≤ M + rest.length * M := Nat.add_le_add hp hrest
        _ = (rest.length + 1) * M := by rw [Nat.succ_mul, Nat.add_comm]

private theorem maxMidFanIn_concat_le {n : Nat} (base : Nat) (ps : List (GF2Poly n)) (M : Nat)
    (hM : ∀ p ∈ ps, GF2Poly.monomialCount p ≤ M) :
    ∀ g ∈ concatPolyMidGates base ps, g.fanIn ≤ M := by
  induction ps generalizing base with
  | nil => intro _ hg; cases hg
  | cons p rest ih =>
      intro g hg
      simp only [concatPolyMidGates, List.mem_append] at hg
      rcases hg with hhead | htail
      · rw [fanIn_mem_compilePolyMidGates hhead]
        exact hM p List.mem_cons_self
      · exact ih (base + p.length) (fun q hq => hM q (List.mem_cons_of_mem p hq)) g htail

/-- Explicit structural size and fan-in bounds for `compileMajOfGF2Polys ps` when every `p ∈ ps`
has degree `≤ D` and monomial count `≤ M`. -/
theorem compileMajOfGF2Polys_bounds {n : Nat} (ps : List (GF2Poly n)) (hodd : ps.length % 2 = 1)
    (D M : Nat) (hD : ∀ p ∈ ps, GF2Poly.deg p ≤ D)
    (hM : ∀ p ∈ ps, GF2Poly.monomialCount p ≤ M) :
    let C := compileMajOfGF2Polys ps
    C.WellFormed ∧
    C.maxAndFanIn ≤ D ∧
    C.maxMidFanIn ≤ M ∧
    C.andGates.length ≤ ps.length * M ∧
    C.topFanIn ≤ ps.length * (M + 1) ∧
    C.totalSize ≤ 1 + ps.length * (2 * M + 1) := by
  intro C
  have hwf : C.WellFormed := compileMajOfGF2Polys_wellFormed ps
  have handFan : C.maxAndFanIn ≤ D := by
    apply Depth3MAJCircuit.maxAndFanIn_le_of_forall
    intro g hg
    simp only [C, compileMajOfGF2Polys, concatPolyAndGates, List.mem_flatMap, List.mem_map] at hg
    rcases hg with ⟨p, hp, m, hm, rfl⟩
    rw [ANDGate.fanIn_ofMonomial]
    exact Nat.le_trans (GF2Poly.card_le_deg hm) (hD p hp)
  have hmidFan : C.maxMidFanIn ≤ M := by
    apply Depth3MAJCircuit.maxMidFanIn_le_of_forall
    intro g hg
    simp only [C, compileMajOfGF2Polys, List.mem_append] at hg
    rcases hg with hmain | hpad
    · exact maxMidFanIn_concat_le 0 ps M hM g hmain
    · have hcf := List.eq_of_mem_replicate hpad
      subst hcf
      simp
  have htotMon : totalMonomials ps ≤ ps.length * M := totalMonomials_le ps M hM
  have handLen : C.andGates.length ≤ ps.length * M := by
    simpa [C, compileMajOfGF2Polys, length_concatPolyAndGates] using htotMon
  have ⟨hpadLe, _⟩ := majPadCount_spec ps hodd
  have htop : C.topFanIn ≤ ps.length * (M + 1) := by
    simp only [C, Depth3MAJCircuit.topFanIn, compileMajOfGF2Polys, List.length_append,
      length_concatPolyMidGates, List.length_replicate]
    calc totalMonomials ps + majPadCount ps
        ≤ ps.length * M + ps.length := Nat.add_le_add htotMon hpadLe
      _ = ps.length * (M + 1) := by rw [Nat.mul_succ]
  have htotSize : C.totalSize ≤ 1 + ps.length * (2 * M + 1) := by
    simp only [Depth3MAJCircuit.totalSize]
    change 1 + C.topFanIn + C.andGates.length ≤ 1 + ps.length * (2 * M + 1)
    have hmul : ps.length * (M + 1) + ps.length * M = ps.length * (2 * M + 1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    omega
  exact ⟨hwf, handFan, hmidFan, handLen, htop, htotSize⟩

/-! ## Section 4: Pure-`ℕ` Majority Amplification and Adleman Union Bound -/

/-- Pure-`ℕ` exponential weight assigned to a `T`-tuple of seeds: multiplies `3` for every bad
coordinate and `1` for every good coordinate. -/
def badWeight {Ω : Type} [DecidableEq Ω] (bad : Finset Ω) (a : Ω) : Nat :=
  if a ∈ bad then 3 else 1

/-- Exact product-of-sums identity for `badWeight` over independent `T`-tuples. -/
theorem sum_prod_badWeight {Ω : Type} [Fintype Ω] [DecidableEq Ω] (bad : Finset Ω) (T : Nat) :
    (∑ ω : Fin T → Ω, ∏ i : Fin T, badWeight bad (ω i)) =
      (∑ a : Ω, badWeight bad a) ^ T := by
  have h := (Fintype.prod_sum (fun (_ : Fin T) (a : Ω) => badWeight bad a)).symm
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

/-- Exact value of the single-coordinate sum `∑ a, badWeight bad a = N + 2 * bad.card`. -/
theorem sum_badWeight_eq {Ω : Type} [Fintype Ω] [DecidableEq Ω] (bad : Finset Ω) :
    (∑ a : Ω, badWeight bad a) = Fintype.card Ω + 2 * bad.card := by
  have hpart : (∑ a : Ω, badWeight bad a) =
      (∑ a ∈ bad, badWeight bad a) + (∑ a ∈ Finset.univ \ bad, badWeight bad a) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    have hunion : bad ∪ (Finset.univ \ bad) = Finset.univ := by
      ext a
      simp
    rw [hunion]
  have h1 : (∑ a ∈ bad, badWeight bad a) = 3 * bad.card := by
    have hcongr : (∑ a ∈ bad, badWeight bad a) = ∑ _a ∈ bad, 3 := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [badWeight, ha]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  have h2 : (∑ a ∈ Finset.univ \ bad, badWeight bad a) = Fintype.card Ω - bad.card := by
    have hcongr : (∑ a ∈ Finset.univ \ bad, badWeight bad a) = ∑ _a ∈ Finset.univ \ bad, 1 := by
      apply Finset.sum_congr rfl
      intro a ha
      simp only [Finset.mem_sdiff] at ha
      simp [badWeight, ha.2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one, Finset.card_sdiff,
      Finset.inter_univ, Finset.card_univ]
  have hle : bad.card ≤ Fintype.card Ω := Finset.card_le_univ bad
  rw [hpart, h1, h2]
  omega

/-- Exact power form of `∏ i, badWeight bad (ω i)`: equals `3 ^ (#{i | ω i ∈ bad})`. -/
theorem prod_badWeight_eq_three_pow {Ω : Type} [DecidableEq Ω] (bad : Finset Ω) {T : Nat}
    (ω : Fin T → Ω) :
    (∏ i : Fin T, badWeight bad (ω i)) =
      3 ^ (Finset.univ.filter (fun i : Fin T => ω i ∈ bad)).card := by
  let S := Finset.univ.filter (fun i : Fin T => ω i ∈ bad)
  have hpart : (∏ i : Fin T, badWeight bad (ω i)) =
      (∏ i ∈ S, badWeight bad (ω i)) * (∏ i ∈ Finset.univ \ S, badWeight bad (ω i)) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff]
    have hunion : S ∪ (Finset.univ \ S) = Finset.univ := by
      ext i
      simp
    rw [hunion]
  have h1 : (∏ i ∈ S, badWeight bad (ω i)) = 3 ^ S.card := by
    have hcongr : (∏ i ∈ S, badWeight bad (ω i)) = ∏ _i ∈ S, 3 := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [S, Finset.mem_filter] at hi
      simp [badWeight, hi.2]
    rw [hcongr, Finset.prod_const]
  have h2 : (∏ i ∈ Finset.univ \ S, badWeight bad (ω i)) = 1 := by
    have hcongr : (∏ i ∈ Finset.univ \ S, badWeight bad (ω i)) = ∏ _i ∈ Finset.univ \ S, 1 := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [badWeight, hi]
    rw [hcongr, Finset.prod_const_one]
  rw [hpart, h1, h2, Nat.mul_one]

/-- **Pure-`ℕ` Majority Amplification Bound (`majority_amplification_bad_bound`):**
If `4 * bad.card ≤ N` (`error ≤ 1/4`), then among all `N ^ (2 * k + 1)` tuples of length
`T = 2 * k + 1`, the number of majority-failing tuples (`≥ k + 1` bad coordinates) satisfies
`2 * 4 ^ k * badTupleCard ≤ 3 ^ k * N ^ (2 * k + 1)`. -/
theorem majority_amplification_bad_bound {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (bad : Finset Ω) (hbad : 4 * bad.card ≤ Fintype.card Ω) (k : Nat) :
    let T := 2 * k + 1
    let BadTuples := Finset.univ.filter (fun ω : Fin T → Ω =>
      k + 1 ≤ (Finset.univ.filter (fun i : Fin T => ω i ∈ bad)).card)
    2 * 4 ^ k * BadTuples.card ≤ 3 ^ k * (Fintype.card Ω) ^ T := by
  intro T BadTuples
  have hlower : 3 ^ (k + 1) * BadTuples.card ≤
      ∑ ω : Fin T → Ω, ∏ i : Fin T, badWeight bad (ω i) := by
    calc 3 ^ (k + 1) * BadTuples.card
        = ∑ _ω ∈ BadTuples, 3 ^ (k + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
      _ ≤ ∑ ω ∈ BadTuples, ∏ i : Fin T, badWeight bad (ω i) := by
            apply Finset.sum_le_sum
            intro ω hω
            simp only [BadTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hω
            rw [prod_badWeight_eq_three_pow]
            exact Nat.pow_le_pow_right (by decide : 0 < 3) hω
      _ ≤ ∑ ω : Fin T → Ω, ∏ i : Fin T, badWeight bad (ω i) := by
            apply Finset.sum_le_univ_sum_of_nonneg
            intro ω
            exact Nat.zero_le _
  have hsingle : 2 * (∑ a : Ω, badWeight bad a) ≤ 3 * Fintype.card Ω := by
    rw [sum_badWeight_eq]
    omega
  have hpow : 2 ^ T * (∑ a : Ω, badWeight bad a) ^ T ≤ 3 ^ T * (Fintype.card Ω) ^ T := by
    have h := Nat.pow_le_pow_left hsingle T
    simpa [Nat.mul_pow] using h
  have hcomb : 2 ^ T * (3 ^ (k + 1) * BadTuples.card) ≤ 3 ^ T * (Fintype.card Ω) ^ T := by
    calc 2 ^ T * (3 ^ (k + 1) * BadTuples.card)
        ≤ 2 ^ T * (∑ ω : Fin T → Ω, ∏ i : Fin T, badWeight bad (ω i)) :=
            Nat.mul_le_mul_left _ hlower
      _ = 2 ^ T * (∑ a : Ω, badWeight bad a) ^ T := by rw [sum_prod_badWeight]
      _ ≤ 3 ^ T * (Fintype.card Ω) ^ T := hpow
  have h3split : 3 ^ T = 3 ^ (k + 1) * 3 ^ k := by
    have hT : T = (k + 1) + k := by omega
    rw [hT, Nat.pow_add]
  have h2split : 2 ^ T = 2 * 4 ^ k := by
    have hT : T = 2 * k + 1 := rfl
    rw [hT, Nat.pow_succ, Nat.pow_mul, Nat.mul_comm]
  have hcancel : 3 ^ (k + 1) * (2 * 4 ^ k * BadTuples.card) ≤
      3 ^ (k + 1) * (3 ^ k * (Fintype.card Ω) ^ T) := by
    calc 3 ^ (k + 1) * (2 * 4 ^ k * BadTuples.card)
        = 2 ^ T * (3 ^ (k + 1) * BadTuples.card) := by
            rw [h2split]; ac_rfl
      _ ≤ 3 ^ T * (Fintype.card Ω) ^ T := hcomb
      _ = 3 ^ (k + 1) * (3 ^ k * (Fintype.card Ω) ^ T) := by
            rw [h3split, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_left hcancel (Nat.pow_pos (by decide : 0 < 3))

/-- Exponential majority-amplification bound at `T = 8 * n + 1`:
`2 * (2 ^ n * badTupleCard) ≤ (Fintype.card Ω) ^ (8 * n + 1)`. -/
theorem majority_amplification_exp_bound {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (bad : Finset Ω) (hbad : 4 * bad.card ≤ Fintype.card Ω) (n : Nat) :
    let T := 8 * n + 1
    let BadTuples := Finset.univ.filter (fun ω : Fin T → Ω =>
      4 * n + 1 ≤ (Finset.univ.filter (fun i : Fin T => ω i ∈ bad)).card)
    2 * (2 ^ n * BadTuples.card) ≤ (Fintype.card Ω) ^ T := by
  intro T BadTuples
  have hbase := majority_amplification_bad_bound bad hbad (4 * n)
  have hT_eq : 2 * (4 * n) + 1 = T := by omega
  let BadTuples' := Finset.univ.filter (fun ω : Fin (2 * (4 * n) + 1) → Ω =>
    4 * n + 1 ≤ (Finset.univ.filter (fun i : Fin (2 * (4 * n) + 1) => ω i ∈ bad)).card)
  have hcard_eq : BadTuples.card = BadTuples'.card := by
    refine Finset.card_bij (fun ω _ i => ω (Fin.cast hT_eq i)) ?_ ?_ ?_
    · intro ω hω
      simp only [BadTuples, BadTuples', Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      have hinner :
          (Finset.univ.filter (fun i : Fin (2 * (4 * n) + 1) => ω (Fin.cast hT_eq i) ∈ bad)).card =
          (Finset.univ.filter (fun i : Fin T => ω i ∈ bad)).card := by
        refine Finset.card_bij (fun i _ => Fin.cast hT_eq i) ?_ ?_ ?_
        · intro i hi
          simpa using hi
        · intro i₁ _ i₂ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj
          refine ⟨Fin.cast hT_eq.symm j, ?_, by ext; rfl⟩
          simpa using hj
      rw [hinner]
      exact hω
    · intro ω₁ _ ω₂ _ heq
      funext j
      have h := congrFun heq (Fin.cast hT_eq.symm j)
      simpa using h
    · intro ω' hω'
      refine ⟨fun j => ω' (Fin.cast hT_eq.symm j), ?_, ?_⟩
      · simp only [BadTuples, BadTuples', Finset.mem_filter, Finset.mem_univ, true_and] at hω' ⊢
        have hinner :
            (Finset.univ.filter (fun j : Fin T => ω' (Fin.cast hT_eq.symm j) ∈ bad)).card =
            (Finset.univ.filter (fun i : Fin (2 * (4 * n) + 1) => ω' i ∈ bad)).card := by
          refine Finset.card_bij (fun j _ => Fin.cast hT_eq.symm j) ?_ ?_ ?_
          · intro j hj
            simpa using hj
          · intro j₁ _ j₂ _ h
            exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro i hi
            refine ⟨Fin.cast hT_eq i, ?_, by ext; rfl⟩
            simpa using hi
        rw [hinner]
        exact hω'
      · funext i
        simp
  have hbase' : 2 * 4 ^ (4 * n) * BadTuples.card ≤ 3 ^ (4 * n) * (Fintype.card Ω) ^ T := by
    rw [hcard_eq, ← hT_eq]
    exact hbase
  have h162 : 2 ^ n * 3 ^ (4 * n) = 162 ^ n := by
    rw [Nat.pow_mul, ← Nat.mul_pow]
  have h256 : 4 ^ (4 * n) = 256 ^ n := by
    rw [Nat.pow_mul]
  have h162_le_256 : 162 ^ n ≤ 256 ^ n := Nat.pow_le_pow_left (by decide : 162 ≤ 256) n
  have hmul : 162 ^ n * (2 * (2 ^ n * BadTuples.card)) ≤ 162 ^ n * (Fintype.card Ω) ^ T := by
    calc 162 ^ n * (2 * (2 ^ n * BadTuples.card))
        ≤ 256 ^ n * (2 * (2 ^ n * BadTuples.card)) := Nat.mul_le_mul_right _ h162_le_256
      _ = 2 ^ n * (2 * 4 ^ (4 * n) * BadTuples.card) := by
            rw [h256]; ac_rfl
      _ ≤ 2 ^ n * (3 ^ (4 * n) * (Fintype.card Ω) ^ T) := Nat.mul_le_mul_left _ hbase'
      _ = 162 ^ n * (Fintype.card Ω) ^ T := by
            rw [← Nat.mul_assoc, h162]
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide : 0 < 162))

/-- **Adleman Majority Derandomization (`allender89_adleman_majority_derand`):**
Given any `3/4`-accurate randomized predictor `P : Ω → (Fin n → Bool) → Bool` for `f` over a
nonempty finite seed space `Ω`, there exists a **single fixed tuple `ω : Fin (8 * n + 1) → Ω`**
whose majority computes `f x` **simultaneously for EVERY `x : Fin n → Bool`**. -/
theorem allender89_adleman_majority_derand {n : Nat} {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (hΩ : 0 < Fintype.card Ω) (f : (Fin n → Bool) → Bool) (P : Ω → (Fin n → Bool) → Bool)
    (hacc : ∀ x : Fin n → Bool,
      4 * (Finset.univ.filter (fun r : Ω => P r x ≠ f x)).card ≤ Fintype.card Ω) :
    ∃ ω : Fin (8 * n + 1) → Ω,
      ∀ x : Fin n → Bool,
        decide (2 * ((List.finRange (8 * n + 1)).countP (fun i => P (ω i) x)) > 8 * n + 1) =
          f x := by
  let T := 8 * n + 1
  let BadFor : (Fin n → Bool) → Finset (Fin T → Ω) := fun x =>
    Finset.univ.filter (fun ω : Fin T → Ω =>
      4 * n + 1 ≤ (Finset.univ.filter (fun i : Fin T =>
        ω i ∈ Finset.univ.filter (fun r : Ω => P r x ≠ f x))).card)
  let AllBad : Finset (Fin T → Ω) := Finset.univ.biUnion BadFor
  have hbound : 2 * AllBad.card ≤ (Fintype.card Ω) ^ T := by
    have hbu : AllBad.card ≤ ∑ x : Fin n → Bool, (BadFor x).card := Finset.card_biUnion_le
    have hmul : 2 ^ n * (2 * AllBad.card) ≤ 2 ^ n * (Fintype.card Ω) ^ T := by
      calc 2 ^ n * (2 * AllBad.card)
          ≤ 2 ^ n * (2 * ∑ x : Fin n → Bool, (BadFor x).card) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbu)
        _ = ∑ x : Fin n → Bool, 2 * (2 ^ n * (BadFor x).card) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x _
              ac_rfl
        _ ≤ ∑ _x : Fin n → Bool, (Fintype.card Ω) ^ T := by
              apply Finset.sum_le_sum
              intro x _
              exact majority_amplification_exp_bound
                (Finset.univ.filter (fun r : Ω => P r x ≠ f x)) (hacc x) n
        _ = 2 ^ n * (Fintype.card Ω) ^ T := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide : 0 < 2))
  have hpos : 0 < (Fintype.card Ω) ^ T := Nat.pow_pos hΩ
  have hlt : AllBad.card < (Finset.univ : Finset (Fin T → Ω)).card := by
    have hcard : (Finset.univ : Finset (Fin T → Ω)).card = (Fintype.card Ω) ^ T := by
      simp [Finset.card_univ, Fintype.card_fin]
    omega
  have hne : (Finset.univ \ AllBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin T → Ω)) ⊆ AllBad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  rcases hne with ⟨ω, hω⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hω
  refine ⟨ω, ?_⟩
  intro x
  have hnotBad : ω ∉ BadFor x := by
    intro hmem
    apply hω
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, hmem⟩
  simp only [BadFor, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotBad
  have hbadCount_eq :
      (Finset.univ.filter (fun i : Fin T => P (ω i) x ≠ f x)).card =
      ((List.finRange T).countP (fun i => decide (P (ω i) x ≠ f x))) := by
    have hnodup : ((List.finRange T).filter (fun i => decide (P (ω i) x ≠ f x))).Nodup :=
      (List.nodup_finRange T).filter _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext i
    simp
  have hbadLt : (List.finRange T).countP (fun i => decide (P (ω i) x ≠ f x)) < 4 * n + 1 := by
    simpa [hbadCount_eq] using hnotBad
  have hpart := List.length_eq_countP_add_countP (l := List.finRange T)
    (p := fun i => decide (P (ω i) x = f x))
  rw [List.length_finRange] at hpart
  have hnegEq :
      (List.finRange T).countP (fun a => decide (¬ (decide (P (ω a) x = f x) = true))) =
      (List.finRange T).countP (fun i => decide (P (ω i) x ≠ f x)) := by
    apply List.countP_congr
    intro i _
    simp
  rw [hnegEq] at hpart
  have hgoodGe : 4 * n + 1 ≤ (List.finRange T).countP (fun i => decide (P (ω i) x = f x)) := by
    omega
  cases hfx : f x
  · have hcomp :
        (List.finRange T).countP (fun i => P (ω i) x) =
        (List.finRange T).countP (fun i => decide (P (ω i) x ≠ f x)) := by
      apply List.countP_congr
      intro i _
      cases P (ω i) x <;> simp [hfx]
    rw [hcomp]
    have hnot : ¬ (2 * (List.finRange T).countP (fun i => decide (P (ω i) x ≠ f x)) > T) := by
      omega
    exact decide_eq_false hnot
  · have hcomp :
        (List.finRange T).countP (fun i => P (ω i) x) =
        (List.finRange T).countP (fun i => decide (P (ω i) x = f x)) := by
      apply List.countP_congr
      intro i _
      cases P (ω i) x <;> simp [hfx]
    rw [hcomp]
    have hyes : 2 * (List.finRange T).countP (fun i => decide (P (ω i) x = f x)) > T := by
      omega
    exact decide_eq_true hyes

/-- **End-to-End `AC⁰ → Depth-3 Unweighted MAJ ∘ MAJ ∘ AND` Theorem
(`allender89_ac0_to_depth3_maj`):**
Every concrete layered `AC0Circuit n d` of size `s = C.size` is computed **EXACTLY on all
`x : Fin n → Bool`** by a well-formed unweighted `Depth3MAJCircuit n` with:
- Layer-1 `AND` fan-in `≤ D := (Nat.log 2 (4 * s) + 1) ^ d`,
- Layer-2 threshold fan-in `≤ (n + 1) ^ D`,
- Top `MAJ` fan-in `≤ (8 * n + 1) * ((n + 1) ^ D + 1)`,
- Total unweighted gate count `≤ 1 + (8 * n + 1) * (2 * (n + 1) ^ D + 1)`. -/
theorem allender89_ac0_to_depth3_maj {n d : Nat} (C : AC0Circuit n d) :
    let D := (allenderRepParam C.size) ^ d
    ∃ M : Depth3MAJCircuit n,
      M.WellFormed ∧
      (∀ x : Fin n → Bool, M.eval x = C.eval x) ∧
      M.maxAndFanIn ≤ D ∧
      M.maxMidFanIn ≤ (n + 1) ^ D ∧
      M.topFanIn ≤ (8 * n + 1) * ((n + 1) ^ D + 1) ∧
      M.totalSize ≤ 1 + (8 * n + 1) * (2 * (n + 1) ^ D + 1) := by
  intro D
  have ⟨hdeg, hmon, herr, _⟩ := allender89_ac0_prob_gf2_poly C
  let t := allenderRepParam C.size
  have hcardPos : 0 < Fintype.card (PolySeed C.maxFanIn t) := by
    rw [card_polySeed]
    exact Nat.pow_pos (by decide : 0 < 2)
  obtain ⟨ω, hω⟩ := allender89_adleman_majority_derand hcardPos C.eval
    (fun r x => GF2Poly.eval (compileAC0Poly C r) x) herr
  let ps : List (GF2Poly n) := (List.finRange (8 * n + 1)).map (fun i => compileAC0Poly C (ω i))
  have hpsLen : ps.length = 8 * n + 1 := by simp [ps]
  have hodd : ps.length % 2 = 1 := by omega
  let M := compileMajOfGF2Polys ps
  have hbounds := compileMajOfGF2Polys_bounds ps hodd D ((n + 1) ^ D)
    (fun p hp => by
      simp only [ps, List.mem_map] at hp
      rcases hp with ⟨i, _, rfl⟩
      exact hdeg (ω i))
    (fun p hp => by
      simp only [ps, List.mem_map] at hp
      rcases hp with ⟨i, _, rfl⟩
      exact hmon (ω i))
  refine ⟨M, hbounds.1, ?_, hbounds.2.1, hbounds.2.2.1, ?_, ?_⟩
  · intro x
    rw [compileMajOfGF2Polys_eval ps hodd x]
    have hcount : ps.countP (fun p => GF2Poly.eval p x) =
        (List.finRange (8 * n + 1)).countP (fun i => GF2Poly.eval (compileAC0Poly C (ω i)) x) := by
      simp [ps, List.countP_map, Function.comp_def]
    rw [hcount, hpsLen]
    exact hω x
  · simpa [hpsLen] using hbounds.2.2.2.2.1
  · simpa [hpsLen] using hbounds.2.2.2.2.2

end PNP.Allender89Depth3ThresholdCollapseCore
