/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PNP.NearMaxCircuitAndLinearBounds

/-!
# GKW '21 `B₂` Circuit Rewiring, Depth Re-Sorting, Cascaded Elimination, & Paired-Coordinate CNF Core

Dedicated structural rewiring infrastructure over `PNP.NearMaxCircuitAndLinearBounds.B2Circuit`
supporting the unbounded-depth `B₂` circuit depth reductions of Golovnev, Kulikov, and Williams
(*ITCS 2021*, LIPIcs Vol. 185, Art. 24, `https://doi.org/10.4230/LIPIcs.ITCS.2021.24`;
`arXiv:1811.04828`):

1. **Section 1 — Wire Evaluation, Gate Depth, Generic Topological Permutation, & Depth Re-Sorting:**
   - Defines `evalWire`, `wireDepth`, `depthSum`, and generic topological gate permutation
     `permuteGates`, proving `permuteGates_spec` (preserving `WellFormed`, `size`, `evalWire`,
     `eval`, `wireDepth`, `depthSum`, `gateRefCount`, `wireUses`, and `nonDegenerateCount`).
   - Instantiates `depthSort` (producing `IsDepthSorted` circuits without changing `size` or
     `depthSum`) and the Case 2.1 depth-1 reordering (`moveDepth1AfterOthers`, guaranteeing
     `wD' < wA' < wB'` before replacing `A` with `D ⊕ b ⊕ c`).
2. **Section 2 — `(size, depthSum)` Lexicographic Optimality & Structural Invariants:**
   - Minimizes `(C.size, (depthSum C))` (invariant under topological reordering) and applies
     `depthSort`, yielding `IsLexOptimal` circuits that are `Reduced`, have `C.out = .wire (n + s - 1) neg`
     when `1 ≤ s`, and forbid any shared successor `U(A, B)` in Case 2.2.2 (`depth(U)` drops from
     `3` to `2`, strictly decreasing `depthSum`).
3. **Section 3 — Subcircuit Extraction (`≤ 2^d - 1`), Support Bound (`≤ r + 1`), & Cascaded Elimination:**
   - Extracts `subcircuit` of size `≤ 2 ^ wireDepth - 1` (`≤ 15` at depth `≤ 4`), proves the
     repaired base case (`depth(jOut) ≤ 4 → C.size ≤ 15`), proves every size-`r` `B2Circuit`
     depends on at most `r + 1` input variables, and proves exact `nonDegenerateCount` drops for
     constant-propagation, sole-user peeling, and Case 2.2.2 double-constant elimination (`≥ 5`).
4. **Section 4 — Constructive Paired-Coordinate `≤ 2^{m - 1}`-Clause `m`-CNF Conversion:**
   - Defines `B2Literal`, `B2Clause`, `B2CNF`, proves every `m`-variable Boolean function (`m ≥ 1`)
     has an exact `m`-CNF with at most `2 ^ (m - 1)` clauses by pairing inputs on the final
     coordinate, and lifts this to `b2Circuit_to_cnf` (`size ≤ r → (r + 1)`-CNF with `≤ 2^r`
     clauses for `r ≥ 1`, and `≤ 1` clause for `r = 0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.GKW21B2CircuitRewiringCore

open scoped BigOperators
open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Wire Evaluation, Wire Depth, Generic Topological Permutation, & Depth Re-Sorting -/

/-- Value of wire `w` when evaluating `C : B2Circuit` on input word `z`. -/
def evalWire (C : B2Circuit) (z : Word) (w : Nat) : Bool :=
  OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z)) w

/-- Evaluating an input wire `w < C.varCount` reads coordinate `w` of `z`. -/
theorem evalWire_input (C : B2Circuit) (z : Word) {w : Nat} (hw : w < C.varCount) :
    (evalWire C) z w = OracleCircuit.lookup z w := by
  dsimp only [evalWire]
  rw [evalB2Gates_prefix _ _ (by rw [padInput_length]; exact hw), lookup_padInput z hw]

/-- Evaluating internal gate `j` equals applying `g.op.eval` to its left and right wire values. -/
theorem evalWire_gate (C : B2Circuit) (hwf : C.WellFormed) (z : Word)
    {j : Nat} (hj : j < C.gates.length) :
    (evalWire C) z (C.varCount + j) =
      (C.gates[j]'hj).op.eval ((evalWire C) z (C.gates[j]'hj).lhs)
        ((evalWire C) z (C.gates[j]'hj).rhs) := by
  let pfx := evalB2Gates (C.gates.take j) (padInput C.varCount z)
  have hpfx_len : pfx.length = C.varCount + j := by
    dsimp only [pfx]
    rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt hj)]
  have hsp : C.gates = (C.gates.take j ++ [C.gates[j]'hj]) ++ C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1
    simpa only [List.append_assoc, List.singleton_append] using h1.symm
  have hall : evalB2Gates C.gates (padInput C.varCount z) =
      evalB2Gates (C.gates.drop (j + 1))
        (pfx ++ [(C.gates[j]'hj).op.eval (OracleCircuit.lookup pfx (C.gates[j]'hj).lhs)
          (OracleCircuit.lookup pfx (C.gates[j]'hj).rhs)]) := by
    conv_lhs => rw [hsp]
    rw [evalB2Gates_append, evalB2Gates_append]
    rfl
  have hwf_j := hwf.2 ⟨j, hj⟩
  have hpre : ∀ w < C.varCount + j, (evalWire C) z w = OracleCircuit.lookup pfx w := by
    intro w hw
    dsimp only [evalWire]
    rw [hall, evalB2Gates_prefix _ _ (by simp [hpfx_len]; omega),
      lookup_append_left_lt (hpfx_len.symm ▸ hw)]
  rw [hpre _ hwf_j.1, hpre _ hwf_j.2]
  dsimp only [evalWire]
  rw [hall, evalB2Gates_prefix _ _ (by simp [hpfx_len]),
    lookup_append_singleton_eq hpfx_len]

/-- Depth table for all wires of a `B2Circuit`: inputs have depth `0`, gates have
`1 + max(depth(lhs), depth(rhs))`. -/
def evalB2DepthTable : List B2Gate → List Nat → List Nat
  | [], ds => ds
  | g :: gs, ds =>
      let dl := ds.getD g.lhs 0
      let dr := ds.getD g.rhs 0
      evalB2DepthTable gs (ds ++ [1 + max dl dr])

/-- Length of `evalB2DepthTable gs ds`. -/
theorem evalB2DepthTable_length (gs : List B2Gate) (ds : List Nat) :
    (evalB2DepthTable gs ds).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => simp [evalB2DepthTable]
  | cons g gs ih =>
      simp only [evalB2DepthTable, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Helper: `getD` on `l₁ ++ l₂` at index `< l₁.length` reads from `l₁`. -/
private theorem list_getD_append_left {α : Type} {l₁ l₂ : List α} {k : Nat}
    (hk : k < l₁.length) (d : α) :
    (l₁ ++ l₂).getD k d = l₁.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- Helper: `getD` on `l ++ [x]` at index `l.length` returns `x`. -/
private theorem list_getD_append_singleton_eq {α : Type} {l : List α} {x d : α} {k : Nat}
    (hk : l.length = k) :
    (l ++ [x]).getD k d = x := by
  simp [List.getD_eq_getElem?_getD, hk]

/-- `evalB2DepthTable` composes across list concatenation. -/
theorem evalB2DepthTable_append (gs₁ gs₂ : List B2Gate) (ds : List Nat) :
    evalB2DepthTable (gs₁ ++ gs₂) ds = evalB2DepthTable gs₂ (evalB2DepthTable gs₁ ds) := by
  induction gs₁ generalizing ds with
  | nil => rfl
  | cons g gs₁ ih => simp only [List.cons_append, evalB2DepthTable, ih]

/-- Earlier depth-table entries are preserved as later gates are appended. -/
theorem evalB2DepthTable_prefix (gs : List B2Gate) (ds : List Nat) {k : Nat}
    (hk : k < ds.length) :
    (evalB2DepthTable gs ds).getD k 0 = ds.getD k 0 := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalB2DepthTable]
      rw [ih (ds ++ [_]) (by simp; omega), list_getD_append_left hk]

/-- Depth of wire `w` in `C : B2Circuit`. -/
def wireDepth (C : B2Circuit) (w : Nat) : Nat :=
  (evalB2DepthTable C.gates (List.replicate C.varCount 0)).getD w 0

/-- Every input wire `w < C.varCount` has `wireDepth = 0`. -/
theorem wireDepth_input (C : B2Circuit) {w : Nat} (hw : w < C.varCount) :
    (wireDepth C) w = 0 := by
  dsimp only [wireDepth]
  rw [evalB2DepthTable_prefix _ _ (by simp [hw])]
  simp [hw]

/-- Depth recurrence for internal gate `j` of a well-formed `B2Circuit`. -/
theorem wireDepth_gate (C : B2Circuit) (hwf : C.WellFormed)
    {j : Nat} (hj : j < C.gates.length) :
    (wireDepth C) (C.varCount + j) =
      1 + max ((wireDepth C) (C.gates[j]'hj).lhs) ((wireDepth C) (C.gates[j]'hj).rhs) := by
  let pfx := evalB2DepthTable (C.gates.take j) (List.replicate C.varCount 0)
  have hpfx_len : pfx.length = C.varCount + j := by
    dsimp only [pfx]
    rw [evalB2DepthTable_length, List.length_replicate, List.length_take_of_le (Nat.le_of_lt hj)]
  have hsp : C.gates = (C.gates.take j ++ [C.gates[j]'hj]) ++ C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1
    simpa only [List.append_assoc, List.singleton_append] using h1.symm
  have hall : evalB2DepthTable C.gates (List.replicate C.varCount 0) =
      evalB2DepthTable (C.gates.drop (j + 1))
        (pfx ++ [1 + max (pfx.getD (C.gates[j]'hj).lhs 0)
          (pfx.getD (C.gates[j]'hj).rhs 0)]) := by
    conv_lhs => rw [hsp]
    rw [evalB2DepthTable_append, evalB2DepthTable_append]
    rfl
  have hwf_j : (C.gates[j]'hj).lhs < C.varCount + j ∧ (C.gates[j]'hj).rhs < C.varCount + j :=
    hwf.2 ⟨j, hj⟩
  have hpre : ∀ w < C.varCount + j, (wireDepth C) w = pfx.getD w 0 := by
    intro w hw
    dsimp only [wireDepth]
    rw [hall, evalB2DepthTable_prefix _ _ (by simp [hpfx_len]; omega),
      list_getD_append_left (hpfx_len.symm ▸ hw)]
  rw [hpre _ hwf_j.1, hpre _ hwf_j.2]
  dsimp only [wireDepth]
  rw [hall, evalB2DepthTable_prefix _ _ (by simp [hpfx_len]),
    list_getD_append_singleton_eq hpfx_len]

/-- Every internal gate of a well-formed `B2Circuit` has depth at least `1`. -/
theorem wireDepth_gate_pos (C : B2Circuit) (hwf : C.WellFormed)
    {j : Nat} (hj : j < C.gates.length) :
    1 ≤ (wireDepth C) (C.varCount + j) := by
  rw [(wireDepth_gate C) hwf hj]; omega

/-- Sum of gate depths across all internal gates of `C` — a topological-order-invariant secondary
potential for `(size, depthSum)` lexicographic minimization. -/
def depthSum (C : B2Circuit) : Nat :=
  ((List.range C.gates.length).map fun j => (wireDepth C) (C.varCount + j)).sum

/-- `C` is depth-sorted if gate depths are non-decreasing along `C.gates`. -/
def IsDepthSorted (C : B2Circuit) : Prop :=
  ∀ i j, i < C.gates.length → j < C.gates.length →
    i ≤ j → (wireDepth C) (C.varCount + i) ≤ (wireDepth C) (C.varCount + j)

/-- Generic topological wire remapper induced by a gate-index permutation `order`. -/
def remapWireBy (n : Nat) (order : List Nat) (w : Nat) : Nat :=
  if w < n then w else n + order.idxOf (w - n)

/-- Permute the internal gates of `C` according to `order : List Nat` (a permutation of
`List.range C.gates.length`), remapping every wire index accordingly. -/
def permuteGates (C : B2Circuit) (order : List Nat) : B2Circuit :=
  let rwW := remapWireBy C.varCount order
  { varCount := C.varCount
    gates := order.map fun j =>
      let g := C.gates[j]!
      ⟨g.op, rwW g.lhs, rwW g.rhs⟩
    out := match C.out with
      | .const b => .const b
      | .wire w neg => .wire (rwW w) neg }

/-- Helper: element `t` of `(permuteGates C order).gates`. -/
private theorem permuteGates_getElem (C : B2Circuit) (order : List Nat) {t : Nat}
    (ht : t < order.length) (ht' : t < (permuteGates C order).gates.length) :
    (permuteGates C order).gates[t]'ht' =
      ⟨(C.gates[order[t]'ht]!).op,
       remapWireBy C.varCount order (C.gates[order[t]'ht]!).lhs,
       remapWireBy C.varCount order (C.gates[order[t]'ht]!).rhs⟩ := by
  dsimp only [permuteGates]
  exact List.getElem_map _

/-- Helper: for any `order` that is a permutation of `List.range s`, `order.idxOf (order[t]) = t`. -/
private theorem perm_range_idxOf_getElem {s : Nat} {order : List Nat}
    (hperm : order.Perm (List.range s)) {t : Nat} (ht : t < order.length) :
    order.idxOf (order[t]'ht) = t := by
  have hnd : order.Nodup := hperm.nodup_iff.mpr List.nodup_range
  exact List.Nodup.idxOf_getElem hnd t ht

/-- Helper: for any `order` permuting `List.range s`, `j < s → order.idxOf j < s` and
`order[order.idxOf j] = j`. -/
private theorem perm_range_getElem_idxOf {s : Nat} {order : List Nat}
    (hperm : order.Perm (List.range s)) {j : Nat} (hj : j < s) :
    order.idxOf j < order.length ∧
    order[order.idxOf j]'(List.idxOf_lt_length_iff.mpr (hperm.mem_iff.mpr (List.mem_range.mpr hj))) = j := by
  have hmem : j ∈ order := hperm.mem_iff.mpr (List.mem_range.mpr hj)
  exact ⟨List.idxOf_lt_length_iff.mpr hmem, List.getElem_idxOf _⟩

/-- Helper: `remapWireBy n order` is injective on `[0, n + s)` when `order.Perm (List.range s)`. -/
private theorem remapWireBy_inj {n s : Nat} {order : List Nat}
    (hperm : order.Perm (List.range s)) {u v : Nat} (hu : u < n + s) (hv : v < n + s)
    (heq : remapWireBy n order u = remapWireBy n order v) :
    u = v := by
  have hlen : order.length = s := hperm.length_eq.trans (List.length_range)
  dsimp only [remapWireBy] at heq
  by_cases hun : u < n <;> by_cases hvn : v < n
  · simp only [hun, hvn, ↓reduceIte] at heq; exact heq
  · simp only [hun, hvn, ↓reduceIte] at heq; omega
  · simp only [hun, hvn, ↓reduceIte] at heq; omega
  · simp only [hun, hvn, ↓reduceIte] at heq
    have hidx : order.idxOf (u - n) = order.idxOf (v - n) := by omega
    have hu1 := (perm_range_getElem_idxOf hperm (by omega : u - n < s)).2
    have hv1 := (perm_range_getElem_idxOf hperm (by omega : v - n < s)).2
    have hsub : u - n = v - n := by rw [← hu1, ← hv1]; congr 1
    omega

/-- **Master Topological Permutation Specification (`permuteGates_spec`):**
If `order` is a permutation of `List.range C.gates.length` respecting all internal DAG edges
(`order.idxOf (g.lhs - n) < t` and `order.idxOf (g.rhs - n) < t` whenever `g = C.gates[order[t]]`),
then `C' := (permuteGates C) order` preserves `varCount`, `size`, `WellFormed`, every `evalWire`,
`eval`, every `wireDepth`, `depthSum`, `nonDegenerateCount`, `gateRefCount`, and `wireUses`. -/
theorem permuteGates_spec (C : B2Circuit) (hwf : C.WellFormed)
    {order : List Nat} (hperm : order.Perm (List.range C.gates.length))
    (htopo : ∀ (t : Nat) (ht : t < order.length),
      let j := order[t]'ht
      have hj : j < C.gates.length := List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem ht))
      ((C.gates[j]'hj).lhs ≥ C.varCount → order.idxOf ((C.gates[j]'hj).lhs - C.varCount) < t) ∧
      ((C.gates[j]'hj).rhs ≥ C.varCount → order.idxOf ((C.gates[j]'hj).rhs - C.varCount) < t)) :
    let C' := (permuteGates C) order
    let rwW := remapWireBy C.varCount order
    C'.varCount = C.varCount ∧
    C'.size = C.size ∧
    C'.WellFormed ∧
    (∀ z w, w < C.varCount + C.size → (evalWire C') z (rwW w) = (evalWire C) z w) ∧
    (∀ z, z.length = C.varCount → C'.eval z = C.eval z) ∧
    (∀ w, w < C.varCount + C.size → (wireDepth C') (rwW w) = (wireDepth C) w) ∧
    (depthSum C') = (depthSum C) ∧
    C'.nonDegenerateCount = C.nonDegenerateCount ∧
    (∀ w, w < C.varCount + C.size → gateRefCount C' (rwW w) = gateRefCount C w) ∧
    (∀ w, w < C.varCount + C.size → wireUses C' (rwW w) = wireUses C w) := by
  dsimp only
  let C' := (permuteGates C) order
  let rwW := remapWireBy C.varCount order
  have hlen : order.length = C.gates.length := hperm.length_eq.trans List.length_range
  have hC'len : C'.gates.length = C.gates.length := by
    dsimp only [C', permuteGates]; rw [List.length_map, hlen]
  have hmem_lt : ∀ t (ht : t < order.length), order[t]'ht < C.gates.length := fun t ht =>
    List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem ht))
  have hgate_eq : ∀ (t : Nat) (ht : t < order.length),
      C'.gates[t]'(by dsimp only [C', permuteGates]; rw [List.length_map]; exact ht) =
        ⟨(C.gates[order[t]'ht]'(hmem_lt t ht)).op,
         rwW (C.gates[order[t]'ht]'(hmem_lt t ht)).lhs,
         rwW (C.gates[order[t]'ht]'(hmem_lt t ht)).rhs⟩ := by
    intro t ht
    dsimp only [C', permuteGates]
    rw [List.getElem_map]
    simp only [getElem!_pos, hmem_lt t ht, rwW]
  have hwf' : C'.WellFormed := by
    apply B2Circuit.wellFormed_of_forall
    · rw [hC'len]
      have hco := hwf.1
      dsimp only [C', permuteGates]
      cases ho : C.out with
      | const _ => rfl
      | wire w neg =>
          rw [ho] at hco
          have hw : w < C.varCount + C.gates.length := of_decide_eq_true hco
          simp only [B2Out.valid, decide_eq_true_eq]
          dsimp only [remapWireBy]
          by_cases hwn : w < C.varCount
          · simp [hwn]; omega
          · simp only [hwn, ↓reduceIte]
            have hidx := (perm_range_getElem_idxOf hperm (by omega : w - C.varCount < C.gates.length)).1
            omega
    · intro t ht
      have ht' : t < order.length := by rw [hlen]; omega
      rw [hgate_eq t ht']
      have ht_topo := htopo t ht'
      dsimp only [rwW, remapWireBy]
      have hC'vc : C'.varCount = C.varCount := rfl
      rw [hC'vc]
      constructor
      · by_cases hl : (C.gates[order[t]'ht']'(hmem_lt t ht')).lhs < C.varCount
        · simp [hl]; omega
        · simp only [hl, ↓reduceIte]; have := ht_topo.1 (by omega); omega
      · by_cases hr : (C.gates[order[t]'ht']'(hmem_lt t ht')).rhs < C.varCount
        · simp [hr]; omega
        · simp only [hr, ↓reduceIte]; have := ht_topo.2 (by omega); omega
  -- Wire evaluation agreement by strong induction on new wire index `u = rwW w`.
  have hevalWire : ∀ z w, w < C.varCount + C.size → (evalWire C') z (rwW w) = (evalWire C) z w := by
    intro z
    have hind : ∀ (u : Nat), u < C.varCount + C.gates.length →
        ∀ w, w < C.varCount + C.gates.length → rwW w = u → (evalWire C') z u = (evalWire C) z w := by
      intro u
      induction u using Nat.strongRecOn with
      | ind u ih =>
          intro hu w hw hru
          by_cases hwn : w < C.varCount
          · have hu_eq : u = w := by rw [← hru]; simp [rwW, remapWireBy, hwn]
            subst hu_eq
            rw [(evalWire_input C') z hwn, (evalWire_input C) z hwn]
          · have hj : w - C.varCount < C.gates.length := by omega
            let t := order.idxOf (w - C.varCount)
            have ht_lt : t < order.length := (perm_range_getElem_idxOf hperm hj).1
            have hord_t : order[t]'ht_lt = w - C.varCount := (perm_range_getElem_idxOf hperm hj).2
            have hu_eq : u = C'.varCount + t := by rw [← hru]; simp [rwW, remapWireBy, C', permuteGates, hwn, t]
            have hw_eq : w = C.varCount + (w - C.varCount) := by omega
            have ht_C' : t < C'.gates.length := by rw [hC'len, ← hlen]; exact ht_lt
            rw [hu_eq, (evalWire_gate C') hwf' z ht_C', hgate_eq t ht_lt]
            dsimp only
            have hwf_j : (C.gates[w - C.varCount]'hj).lhs < C.varCount + (w - C.varCount) ∧
                (C.gates[w - C.varCount]'hj).rhs < C.varCount + (w - C.varCount) :=
              hwf.2 ⟨w - C.varCount, hj⟩
            have hwf'_t : (C'.gates[t]'ht_C').lhs < C'.varCount + t ∧
                (C'.gates[t]'ht_C').rhs < C'.varCount + t := hwf'.2 ⟨t, ht_C'⟩
            rw [hgate_eq t ht_lt] at hwf'_t
            dsimp only at hwf'_t
            have hwf_ord : (C.gates[order[t]'ht_lt]'(hmem_lt t ht_lt)).lhs < C.varCount + order[t]'ht_lt ∧
                (C.gates[order[t]'ht_lt]'(hmem_lt t ht_lt)).rhs < C.varCount + order[t]'ht_lt :=
              hwf.2 ⟨order[t]'ht_lt, hmem_lt t ht_lt⟩
            have hC'vc : C'.varCount = C.varCount := rfl
            have hl_eq := ih (rwW (C.gates[order[t]'ht_lt]'(hmem_lt t ht_lt)).lhs)
              (by omega) (by omega) _ (by omega) rfl
            have hr_eq := ih (rwW (C.gates[order[t]'ht_lt]'(hmem_lt t ht_lt)).rhs)
              (by omega) (by omega) _ (by omega) rfl
            rw [hl_eq, hr_eq]
            conv_rhs => rw [hw_eq, (evalWire_gate C) hwf z hj]
            simp only [hord_t]
    intro w hw
    have hrw_lt : rwW w < C.varCount + C.gates.length := by
      dsimp only [rwW, remapWireBy]
      by_cases hwn : w < C.varCount
      · simp [hwn]; omega
      · simp only [hwn, ↓reduceIte]
        have hsub : w - C.varCount < C.gates.length := by dsimp only [B2Circuit.size] at hw; omega
        have := (perm_range_getElem_idxOf hperm hsub).1
        omega
    exact hind (rwW w) hrw_lt w hw rfl
  -- Depth agreement by identical strong induction on `u = rwW w`.
  have hdepth : ∀ w, w < C.varCount + C.size → (wireDepth C') (rwW w) = (wireDepth C) w := by
    have hind : ∀ (u : Nat), u < C.varCount + C.gates.length →
        ∀ w, w < C.varCount + C.gates.length → rwW w = u → (wireDepth C') u = (wireDepth C) w := by
      intro u
      induction u using Nat.strongRecOn with
      | ind u ih =>
          intro hu w hw hru
          by_cases hwn : w < C.varCount
          · have hu_eq : u = w := by rw [← hru]; simp [rwW, remapWireBy, hwn]
            subst hu_eq
            rw [(wireDepth_input C') hwn, (wireDepth_input C) hwn]
          · have hj : w - C.varCount < C.gates.length := by omega
            let t := order.idxOf (w - C.varCount)
            have ht_lt : t < order.length := (perm_range_getElem_idxOf hperm hj).1
            have hord_t : order[t]'ht_lt = w - C.varCount := (perm_range_getElem_idxOf hperm hj).2
            have hu_eq : u = C'.varCount + t := by rw [← hru]; simp [rwW, remapWireBy, C', permuteGates, hwn, t]
            have hw_eq : w = C.varCount + (w - C.varCount) := by omega
            have ht_C' : t < C'.gates.length := by rw [hC'len, ← hlen]; exact ht_lt
            rw [hu_eq, (wireDepth_gate C') hwf' ht_C', hgate_eq t ht_lt]
            dsimp only
            have hwf'_t : (C'.gates[t]'ht_C').lhs < C'.varCount + t ∧
                (C'.gates[t]'ht_C').rhs < C'.varCount + t := hwf'.2 ⟨t, ht_C'⟩
            rw [hgate_eq t ht_lt] at hwf'_t
            dsimp only at hwf'_t
            have hwf_ord : (C.gates[order[t]'ht_lt]'(hmem_lt t ht_lt)).lhs < C.varCount + order[t]'ht_lt ∧
                (C.gates[order[t]'ht_lt]'(hmem_lt t ht_lt)).rhs < C.varCount + order[t]'ht_lt :=
              hwf.2 ⟨order[t]'ht_lt, hmem_lt t ht_lt⟩
            have hC'vc : C'.varCount = C.varCount := rfl
            have hl_eq := ih (rwW (C.gates[order[t]'ht_lt]'(hmem_lt t ht_lt)).lhs)
              (by omega) (by omega) _ (by omega) rfl
            have hr_eq := ih (rwW (C.gates[order[t]'ht_lt]'(hmem_lt t ht_lt)).rhs)
              (by omega) (by omega) _ (by omega) rfl
            rw [hl_eq, hr_eq]
            conv_rhs => rw [hw_eq, (wireDepth_gate C) hwf hj]
            simp only [hord_t]
    intro w hw
    have hrw_lt : rwW w < C.varCount + C.gates.length := by
      dsimp only [rwW, remapWireBy]
      by_cases hwn : w < C.varCount
      · simp [hwn]; omega
      · simp only [hwn, ↓reduceIte]
        have hsub : w - C.varCount < C.gates.length := by dsimp only [B2Circuit.size] at hw; omega
        have := (perm_range_getElem_idxOf hperm hsub).1
        omega
    exact hind (rwW w) hrw_lt w hw rfl
  -- Depth sum equality via `order.Perm (List.range C.gates.length)`.
  have hdepthSum : (depthSum C') = (depthSum C) := by
    dsimp only [depthSum]
    rw [hC'len]
    have h1 : (List.range C.gates.length).map (fun t => (wireDepth C') (C'.varCount + t)) =
        order.map (fun j => (wireDepth C) (C.varCount + j)) := by
      refine List.ext_getElem (by simp [hlen]) fun t ht1 ht2 => ?_
      simp only [List.getElem_map, List.getElem_range]
      have ht_ord : t < order.length := by simp at ht2; exact ht2
      have hj_lt : order[t]'ht_ord < C.gates.length := hmem_lt t ht_ord
      have hrw_eq : rwW (C.varCount + order[t]'ht_ord) = C'.varCount + t := by
        dsimp only [rwW, remapWireBy, C', permuteGates]
        have hnot : ¬ (C.varCount + order[t]'ht_ord < C.varCount) := by omega
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [perm_range_idxOf_getElem hperm ht_ord]
      rw [← hrw_eq]
      exact hdepth (C.varCount + order[t]'ht_ord) (by dsimp only [B2Circuit.size]; omega)
    rw [h1]
    exact (hperm.map _).sum_eq
  -- Helper: mapping `f` over `C'.gates` equals mapping over `order` then `C.gates`!
  have hgates_perm : C'.gates.Perm
      (C.gates.map fun g => ⟨g.op, rwW g.lhs, rwW g.rhs⟩) := by
    have hidx_eq : C.gates = (List.range C.gates.length).map (fun j => C.gates[j]!) := by
      refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      simp only [List.getElem_map, List.getElem_range, getElem!_pos, hj1]
    dsimp only [C', permuteGates]
    conv_rhs => rw [hidx_eq, List.map_map]
    exact hperm.map _
  have hndc : C'.nonDegenerateCount = C.nonDegenerateCount := by
    dsimp only [B2Circuit.nonDegenerateCount]
    rw [(hgates_perm.filter _).length_eq, List.filter_map, List.length_map]
    rfl
  have hwf_all : ∀ g ∈ C.gates, g.lhs < C.varCount + C.size ∧ g.rhs < C.varCount + C.size := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have hwf_j : (C.gates[j]'hj).lhs < C.varCount + j ∧ (C.gates[j]'hj).rhs < C.varCount + j :=
      hwf.2 ⟨j, hj⟩
    dsimp only [B2Circuit.size]; omega
  have hgateRef : ∀ w, w < C.varCount + C.size → gateRefCount C' (rwW w) = gateRefCount C w := by
    intro w hw
    dsimp only [gateRefCount]
    rw [(hgates_perm.filter _).length_eq, List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun g hg => ?_
    obtain ⟨hl, hr⟩ := hwf_all g hg
    have hiffL : rwW g.lhs = rwW w ↔ g.lhs = w :=
      ⟨remapWireBy_inj hperm hl hw, congrArg rwW⟩
    have hiffR : rwW g.rhs = rwW w ↔ g.rhs = w :=
      ⟨remapWireBy_inj hperm hr hw, congrArg rwW⟩
    simp [hiffL, hiffR]
  have hwireUses : ∀ w, w < C.varCount + C.size → wireUses C' (rwW w) = wireUses C w := by
    intro w hw
    dsimp only [wireUses]
    congr 1
    · rw [(hgates_perm.map _).sum_eq, List.map_map]
      congr 1
      refine List.map_congr_left fun g hg => ?_
      obtain ⟨hl, hr⟩ := hwf_all g hg
      have hiffL : rwW g.lhs = rwW w ↔ g.lhs = w :=
        ⟨remapWireBy_inj hperm hl hw, congrArg rwW⟩
      have hiffR : rwW g.rhs = rwW w ↔ g.rhs = w :=
        ⟨remapWireBy_inj hperm hr hw, congrArg rwW⟩
      simp [hiffL, hiffR]
    · have hco := hwf.1
      dsimp only [C', permuteGates]
      cases ho : C.out with
      | const _ => rfl
      | wire idx neg =>
          rw [ho] at hco
          have hidx : idx < C.varCount + C.size := of_decide_eq_true hco
          have hiff : rwW idx = rwW w ↔ idx = w :=
            ⟨remapWireBy_inj hperm hidx hw, congrArg rwW⟩
          dsimp only [rwW] at hiff ⊢
          simp [hiff]
  refine ⟨rfl, hC'len, hwf', hevalWire, ?_, hdepth, hdepthSum, hndc, hgateRef, hwireUses⟩
  intro z _
  dsimp only [B2Circuit.eval, C', permuteGates]
  have hco := hwf.1
  cases ho : C.out with
  | const b => rfl
  | wire idx neg =>
      rw [ho] at hco
      have hidx : idx < C.varCount + C.size := of_decide_eq_true hco
      dsimp only [B2Out.eval]
      have h1 := hevalWire z idx hidx
      dsimp only [evalWire, C', permuteGates] at h1
      rw [h1]

/-- Depth-sorted gate order: merge-sort `List.range C.gates.length` by non-decreasing `wireDepth`. -/
def depthSortOrder (C : B2Circuit) : List Nat :=
  (List.range C.gates.length).mergeSort
    (fun a b => decide ((wireDepth C) (C.varCount + a) ≤ (wireDepth C) (C.varCount + b)))

/-- Topologically depth-sort `C : B2Circuit` so gate depths are non-decreasing. -/
def depthSort (C : B2Circuit) : B2Circuit :=
  (permuteGates C) (depthSortOrder C)

/-- **Topological Depth Re-Sorting Theorem (`[P2-GKW21-B2-REWIRE]`):**
For any well-formed `C : B2Circuit`, `(depthSort C)` is well-formed, `IsDepthSorted`, preserves
`varCount`, `size`, `depthSum`, and `eval` on all inputs of length `C.varCount`. -/
theorem depthSort_spec (C : B2Circuit) (hwf : C.WellFormed) :
    (depthSort C).varCount = C.varCount ∧
    (depthSort C).size = C.size ∧
    (depthSort C).WellFormed ∧
    (IsDepthSorted (depthSort C)) ∧
    depthSum (depthSort C) = (depthSum C) ∧
    (∀ z, z.length = C.varCount → (depthSort C).eval z = C.eval z) := by
  let leB : Nat → Nat → Bool :=
    fun a b => decide ((wireDepth C) (C.varCount + a) ≤ (wireDepth C) (C.varCount + b))
  let ord := depthSortOrder C
  have hperm : ord.Perm (List.range C.gates.length) := List.mergeSort_perm _ _
  have hpw_b : ord.Pairwise (fun a b => leB a b = true) := by
    apply List.pairwise_mergeSort
    · intro a b c hab hbc
      simp only [leB, decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc
    · intro a b
      simp only [leB, Bool.or_eq_true]
      by_cases h : (wireDepth C) (C.varCount + a) ≤ (wireDepth C) (C.varCount + b)
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (decide_eq_true (by omega))
  have hpw_depth : ∀ (i j : Nat) (hi : i < ord.length) (hj : j < ord.length),
      i < j → (wireDepth C) (C.varCount + ord[i]'hi) ≤
        (wireDepth C) (C.varCount + ord[j]'hj) := by
    intro i j hi hj hij
    have hrel := List.pairwise_iff_getElem.mp hpw_b i j hi hj hij
    simpa only [leB, decide_eq_true_eq] using hrel
  have htopo : ∀ (t : Nat) (ht : t < ord.length),
      let j := ord[t]'ht
      have hj : j < C.gates.length := List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem ht))
      ((C.gates[j]'hj).lhs ≥ C.varCount → ord.idxOf ((C.gates[j]'hj).lhs - C.varCount) < t) ∧
      ((C.gates[j]'hj).rhs ≥ C.varCount → ord.idxOf ((C.gates[j]'hj).rhs - C.varCount) < t) := by
    intro t ht
    let j := ord[t]'ht
    have hj : j < C.gates.length := List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem ht))
    have hdj := (wireDepth_gate C) hwf hj
    have hwf_j : (C.gates[j]'hj).lhs < C.varCount + j ∧ (C.gates[j]'hj).rhs < C.varCount + j :=
      hwf.2 ⟨j, hj⟩
    have hstep : ∀ w, w < C.varCount + j → (wireDepth C) w < (wireDepth C) (C.varCount + j) →
        w ≥ C.varCount → ord.idxOf (w - C.varCount) < t := by
      intro w hw hdw hge
      let u := ord.idxOf (w - C.varCount)
      have hu_lt : u < ord.length :=
        (perm_range_getElem_idxOf hperm (by omega : w - C.varCount < C.gates.length)).1
      have hu_eq : ord[u]'hu_lt = w - C.varCount :=
        (perm_range_getElem_idxOf hperm (by omega : w - C.varCount < C.gates.length)).2
      by_contra hnot
      have htu : t ≤ u := Nat.le_of_not_lt hnot
      by_cases heq : t = u
      · have : j = w - C.varCount := by dsimp only [j]; rw [← hu_eq]; congr 1
        omega
      · have hle := hpw_depth t u ht hu_lt (by omega)
        rw [hu_eq, show C.varCount + (w - C.varCount) = w by omega] at hle
        dsimp only [j] at hdw
        omega
    exact ⟨hstep _ hwf_j.1 (by dsimp only [j] at hdj ⊢; omega),
      hstep _ hwf_j.2 (by dsimp only [j] at hdj ⊢; omega)⟩
  rcases (permuteGates_spec C) hwf hperm htopo with
    ⟨hvc, hsz, hwf', _, heval, hdepth, hds, _, _, _⟩
  refine ⟨hvc, hsz, hwf', ?_, hds, heval⟩
  intro i j hi hj hij
  have hlen : ord.length = C.gates.length := hperm.length_eq.trans List.length_range
  have hi' : i < ord.length := by
    change i < (permuteGates C ord).gates.length at hi
    dsimp only [B2Circuit.size] at hsz; omega
  have hj' : j < ord.length := by
    change j < (permuteGates C ord).gates.length at hj
    dsimp only [B2Circuit.size] at hsz; omega
  have hrwi : remapWireBy C.varCount ord (C.varCount + ord[i]'hi') =
      (permuteGates C ord).varCount + i := by
    dsimp only [remapWireBy, permuteGates]
    have hnot : ¬ (C.varCount + ord[i]'hi' < C.varCount) := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [perm_range_idxOf_getElem hperm hi']
  have hrwj : remapWireBy C.varCount ord (C.varCount + ord[j]'hj') =
      (permuteGates C ord).varCount + j := by
    dsimp only [remapWireBy, permuteGates]
    have hnot : ¬ (C.varCount + ord[j]'hj' < C.varCount) := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [perm_range_idxOf_getElem hperm hj']
  have hmi : ord[i]'hi' < C.gates.length :=
    List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem hi'))
  have hmj : ord[j]'hj' < C.gates.length :=
    List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem hj'))
  change (wireDepth (permuteGates C ord)) ((permuteGates C ord).varCount + i) ≤
    (wireDepth (permuteGates C ord)) ((permuteGates C ord).varCount + j)
  rw [← hrwi, ← hrwj, hdepth _ (by dsimp only [B2Circuit.size]; omega),
    hdepth _ (by dsimp only [B2Circuit.size]; omega)]
  by_cases heq : i = j
  · subst heq; exact le_refl _
  · exact hpw_depth i j hi' hj' (by omega)

/-- Helper: partitioning any list `l` by predicate `p` yields a permutation of `l`. -/
private theorem list_perm_filter_append_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p ++ l.filter (fun x => !p x)).Perm l := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.filter_cons]
      cases hp : p a
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        exact List.perm_middle.trans (ih.cons a)
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
        exact ih.cons a

/-- **Case 2.1 Depth-1 Wire Reordering (`[P2-GKW21-B2-REWIRE]`):**
Given a top gate `jA` (`depth = 1`) and another wire `wD` of `depth ≤ 1` (`wD ≠ n + jA`), moves
all depth-`1` gates other than `jA` ahead of `jA` (and all other gates), yielding an equivalent
well-formed circuit `C'` of the same `size` and `nonDegenerateCount` in which `wD' < wA' < wB'`
for every successor `B` of `A`! -/
theorem reorder_depth1_before_gate (C : B2Circuit) (hwf : C.WellFormed)
    {jA jB wD : Nat} (hjA : jA < C.gates.length) (hjB : jB < C.gates.length)
    (hwD_lt : wD < C.varCount + C.gates.length)
    (hdD : (wireDepth C) wD ≤ 1) (hwD_ne_A : wD ≠ C.varCount + jA)
    (hB_reads_A : (C.gates[jB]'hjB).lhs = C.varCount + jA ∨ (C.gates[jB]'hjB).rhs = C.varCount + jA) :
    ∃ (C' : B2Circuit) (jA' jB' wD' : Nat)
      (hjA' : jA' < C'.gates.length) (hjB' : jB' < C'.gates.length),
      C'.varCount = C.varCount ∧
      C'.size = C.size ∧
      C'.WellFormed ∧
      C'.nonDegenerateCount = C.nonDegenerateCount ∧
      (∀ z, z.length = C.varCount → C'.eval z = C.eval z) ∧
      wD' < C'.varCount + jA' ∧
      jA' < jB' ∧
      gateRefCount C' (C'.varCount + jB') = gateRefCount C (C.varCount + jB) ∧
      (C'.gates[jA']'hjA').op.isDegenerate = (C.gates[jA]'hjA).op.isDegenerate ∧
      (C'.gates[jB']'hjB').op.isDegenerate = (C.gates[jB]'hjB).op.isDegenerate ∧
      (∀ z, (evalWire C') z (C'.varCount + jA') = (evalWire C) z (C.varCount + jA)) ∧
      (∀ z, (evalWire C') z (C'.varCount + jB') = (evalWire C) z (C.varCount + jB)) ∧
      (∀ z, (evalWire C') z wD' = (evalWire C) z wD) := by
  let p : Nat → Bool := fun j => decide ((wireDepth C) (C.varCount + j) ≤ 1 ∧ j ≠ jA)
  let trueIdx := (List.range C.gates.length).filter p
  let falseIdx := (List.range C.gates.length).filter (fun j => !p j)
  let order := trueIdx ++ falseIdx
  have hperm : order.Perm (List.range C.gates.length) :=
    list_perm_filter_append_not p (List.range C.gates.length)
  have hnd : order.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have htrue_pw : trueIdx.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hfalse_pw : falseIdx.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hidx_append_left : ∀ {x}, x ∈ trueIdx → order.idxOf x = trueIdx.idxOf x := fun hx =>
    List.idxOf_append_of_mem hx
  have hidx_append_right : ∀ {x}, x ∉ trueIdx → order.idxOf x = trueIdx.length + falseIdx.idxOf x :=
    fun hx => List.idxOf_append_of_notMem hx
  have hpw_idx : ∀ (xs : List Nat), xs.Pairwise (· < ·) →
      ∀ a b, a ∈ xs → b ∈ xs → a < b → xs.idxOf a < xs.idxOf b := by
    intro xs hpw a b ha hb hab
    have hnd_xs : xs.Nodup := hpw.imp Nat.ne_of_lt
    have hia := List.idxOf_lt_length_iff.mpr ha
    have hib := List.idxOf_lt_length_iff.mpr hb
    by_contra hnot
    have hle : xs.idxOf b ≤ xs.idxOf a := Nat.le_of_not_lt hnot
    by_cases heq : xs.idxOf b = xs.idxOf a
    · have : b = a := by rw [← List.getElem_idxOf hib, ← List.getElem_idxOf hia]; congr 1
      omega
    · have hlt := List.pairwise_iff_getElem.mp hpw _ _ hib hia (by omega)
      rw [List.getElem_idxOf hib, List.getElem_idxOf hia] at hlt
      omega
  have htopo : ∀ (t : Nat) (ht : t < order.length),
      let j := order[t]'ht
      have hj : j < C.gates.length := List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem ht))
      ((C.gates[j]'hj).lhs ≥ C.varCount → order.idxOf ((C.gates[j]'hj).lhs - C.varCount) < t) ∧
      ((C.gates[j]'hj).rhs ≥ C.varCount → order.idxOf ((C.gates[j]'hj).rhs - C.varCount) < t) := by
    intro t ht
    let j := order[t]'ht
    have hj : j < C.gates.length := List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem ht))
    have hwf_j : (C.gates[j]'hj).lhs < C.varCount + j ∧ (C.gates[j]'hj).rhs < C.varCount + j :=
      hwf.2 ⟨j, hj⟩
    have ht_eq : order.idxOf j = t := perm_range_idxOf_getElem hperm ht
    have hstep2 : ∀ w, (w = (C.gates[j]'hj).lhs ∨ w = (C.gates[j]'hj).rhs) →
        w ≥ C.varCount → order.idxOf (w - C.varCount) < t := by
      intro w hpin hge
      have hw_lt : w < C.varCount + j := by rcases hpin with rfl | rfl; exact hwf_j.1; exact hwf_j.2
      let u := w - C.varCount
      have huj : u < j := by omega
      have hu_lt : u < C.gates.length := by omega
      have hdu : 1 ≤ (wireDepth C) w := by
        have : w = C.varCount + u := by omega
        rw [this]; exact (wireDepth_gate_pos C) hwf hu_lt
      have hdj : 2 ≤ (wireDepth C) (C.varCount + j) := by
        have h1 := (wireDepth_gate C) hwf hj
        rcases hpin with rfl | rfl <;> omega
      have hpj : p j = false := by simp [p]; omega
      have hj_false : j ∈ falseIdx := List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simp [hpj]⟩
      have hj_not_true : j ∉ trueIdx := fun h => by
        have := (List.mem_filter.mp h).2; rw [hpj] at this; cases this
      rw [← ht_eq, hidx_append_right hj_not_true]
      by_cases hpu : p u = true
      · have hu_true : u ∈ trueIdx := List.mem_filter.mpr ⟨List.mem_range.mpr hu_lt, hpu⟩
        rw [hidx_append_left hu_true]
        have := List.idxOf_lt_length_iff.mpr hu_true
        omega
      · have hpu' : p u = false := Bool.eq_false_iff.mpr hpu
        have hu_false : u ∈ falseIdx := List.mem_filter.mpr ⟨List.mem_range.mpr hu_lt, by simp [hpu']⟩
        have hu_not_true : u ∉ trueIdx := fun h => by
          have := (List.mem_filter.mp h).2; rw [hpu'] at this; cases this
        rw [hidx_append_right hu_not_true]
        have := hpw_idx falseIdx hfalse_pw u j hu_false hj_false huj
        omega
    exact ⟨hstep2 _ (Or.inl rfl), hstep2 _ (Or.inr rfl)⟩
  rcases (permuteGates_spec C) hwf hperm htopo with
    ⟨hvc, hsz, hwf', hevalW, heval, _, _, hndc, hgateRef, _⟩
  let C' := (permuteGates C) order
  let rwW := remapWireBy C.varCount order
  let jA' := order.idxOf jA
  let jB' := order.idxOf jB
  let wD' := rwW wD
  have hlen : order.length = C.gates.length := hperm.length_eq.trans List.length_range
  have hC'len : C'.gates.length = C.gates.length := by
    dsimp only [C', permuteGates]; rw [List.length_map, hlen]
  have hC'vc : C'.varCount = C.varCount := rfl
  have hjA'_lt : jA' < C'.gates.length := by
    have := (perm_range_getElem_idxOf hperm hjA).1
    omega
  have hjB'_lt : jB' < C'.gates.length := by
    have := (perm_range_getElem_idxOf hperm hjB).1
    omega
  have hrwA : rwW (C.varCount + jA) = C'.varCount + jA' := by
    dsimp only [rwW, remapWireBy, C', permuteGates, jA']
    have hnot : ¬ (C.varCount + jA < C.varCount) := by omega
    simp [hnot]
  have hrwB : rwW (C.varCount + jB) = C'.varCount + jB' := by
    dsimp only [rwW, remapWireBy, C', permuteGates, jB']
    have hnot : ¬ (C.varCount + jB < C.varCount) := by omega
    simp [hnot]
  -- `wD' < C'.varCount + jA'`:
  have hwD'_lt : wD' < C'.varCount + jA' := by
    dsimp only [wD', rwW, remapWireBy]
    rw [hC'vc]
    by_cases hDn : wD < C.varCount
    · simp only [hDn, ↓reduceIte]; omega
    · simp only [hDn, ↓reduceIte]
      let jD := wD - C.varCount
      have hjD_lt : jD < C.gates.length := by omega
      have hjD_ne : jD ≠ jA := by omega
      have hpD : p jD = true := by
        simp only [p, decide_eq_true_eq]
        have heq : C.varCount + jD = wD := by omega
        exact ⟨heq.symm ▸ hdD, hjD_ne⟩
      have hjD_true : jD ∈ trueIdx := List.mem_filter.mpr ⟨List.mem_range.mpr hjD_lt, hpD⟩
      have hpA : p jA = false := by simp [p]
      have hjA_not_true : jA ∉ trueIdx := fun h => by
        have := (List.mem_filter.mp h).2; rw [hpA] at this; cases this
      have h1 : order.idxOf jD = trueIdx.idxOf jD := hidx_append_left hjD_true
      have h2 : jA' = trueIdx.length + falseIdx.idxOf jA := hidx_append_right hjA_not_true
      have h3 : trueIdx.idxOf jD < trueIdx.length := List.idxOf_lt_length_iff.mpr hjD_true
      dsimp only [jD] at h1 h3
      rw [h1, h2]
      omega
  -- `jA' < jB'` because `B` reads `A` and `C'` is well-formed!
  have hjB'_ord : jB' < order.length := by omega
  have hjA'_lt_jB' : jA' < jB' := by
    have hordB : order[jB']'hjB'_ord = jB := (perm_range_getElem_idxOf hperm hjB).2
    have htop := htopo jB' hjB'_ord
    rcases hB_reads_A with hl | hr
    · have h1 := htop.1 (by simp only [hordB, hl]; omega)
      simp only [hordB, hl, Nat.add_sub_cancel_left] at h1
      exact h1
    · have h1 := htop.2 (by simp only [hordB, hr]; omega)
      simp only [hordB, hr, Nat.add_sub_cancel_left] at h1
      exact h1
  have hjA'_ord : jA' < order.length := by omega
  have hopA : (C'.gates[jA']'hjA'_lt).op = (C.gates[jA]'hjA).op := by
    rw [permuteGates_getElem C order hjA'_ord hjA'_lt]
    have hordA : order[jA']'hjA'_ord = jA := (perm_range_getElem_idxOf hperm hjA).2
    simp only [hordA, getElem!_pos, hjA]
  have hopB : (C'.gates[jB']'hjB'_lt).op = (C.gates[jB]'hjB).op := by
    rw [permuteGates_getElem C order hjB'_ord hjB'_lt]
    have hordB : order[jB']'hjB'_ord = jB := (perm_range_getElem_idxOf hperm hjB).2
    simp only [hordB, getElem!_pos, hjB]
  refine ⟨C', jA', jB', wD', hjA'_lt, hjB'_lt, hvc, hsz, hwf', hndc, heval, hwD'_lt, hjA'_lt_jB',
    ?_, by rw [hopA], by rw [hopB], ?_, ?_, ?_⟩
  · rw [← hrwB]; exact hgateRef (C.varCount + jB) (by dsimp only [B2Circuit.size]; omega)
  · intro z; rw [← hrwA]; exact hevalW z (C.varCount + jA) (by dsimp only [B2Circuit.size]; omega)
  · intro z; rw [← hrwB]; exact hevalW z (C.varCount + jB) (by dsimp only [B2Circuit.size]; omega)
  · intro z; exact hevalW z wD (by dsimp only [B2Circuit.size]; omega)

/-! ## Section 2: `(size, depthSum)` Lexicographic Optimality & Structural Invariants -/

/-- `C` is depth-sorted lexicographically optimal if it is well-formed, depth-sorted, and minimizes
`(C.size, (depthSum C))` among all well-formed `B2Circuit`s computing the same function on `{0, 1}^n`. -/
def IsLexOptimal (C : B2Circuit) : Prop :=
  C.WellFormed ∧
  (IsDepthSorted C) ∧
  ∀ C' : B2Circuit, C'.WellFormed → C'.varCount = C.varCount →
    (∀ z : Word, z.length = C.varCount → C'.eval z = C.eval z) →
    C.size < C'.size ∨ (C.size = C'.size ∧ (depthSum C) ≤ (depthSum C'))

/-- Every well-formed `B2Circuit` admits an equivalent `IsLexOptimal` circuit of size `≤ C.size`. -/
theorem exists_lexOptimal_equiv (C : B2Circuit) (hwf : C.WellFormed) :
    ∃ C' : B2Circuit, (IsLexOptimal C') ∧ C'.varCount = C.varCount ∧ C'.size ≤ C.size ∧
      (∀ z : Word, z.length = C.varCount → C'.eval z = C.eval z) := by
  classical
  let PSize : Nat → Prop := fun s =>
    ∃ D : B2Circuit, D.WellFormed ∧ D.varCount = C.varCount ∧ D.size = s ∧
      ∀ z : Word, z.length = C.varCount → D.eval z = C.eval z
  have hexS : ∃ s, PSize s := ⟨C.size, C, hwf, rfl, rfl, fun _ _ => rfl⟩
  let sMin := Nat.find hexS
  have hsMin_le : sMin ≤ C.size := Nat.find_min' hexS ⟨C, hwf, rfl, rfl, fun _ _ => rfl⟩
  let PDepth : Nat → Prop := fun d =>
    ∃ D : B2Circuit, D.WellFormed ∧ D.varCount = C.varCount ∧ D.size = sMin ∧ (depthSum D) = d ∧
      ∀ z : Word, z.length = C.varCount → D.eval z = C.eval z
  have hexD : ∃ d, PDepth d := by
    obtain ⟨D, hDwf, hDvc, hDsz, hDev⟩ := Nat.find_spec hexS
    exact ⟨(depthSum D), D, hDwf, hDvc, hDsz, rfl, hDev⟩
  obtain ⟨D, hDwf, hDvc, hDsz, hDds, hDev⟩ := Nat.find_spec hexD
  let D' := (depthSort D)
  obtain ⟨hD'vc, hD'sz, hD'wf, hD'sort, hD'ds, hD'ev⟩ := (depthSort_spec D) hDwf
  have hD'sz_eq : D'.size = D.size := hD'sz
  have hD'ds_eq : depthSum D' = depthSum D := hD'ds
  refine ⟨D', ⟨hD'wf, hD'sort, ?_⟩, hD'vc.trans hDvc, by omega,
    fun z hz => (hD'ev z (hDvc ▸ hz)).trans (hDev z hz)⟩
  intro E hEwf hEvc hEev
  have hEvcC : E.varCount = C.varCount := hEvc.trans (hD'vc.trans hDvc)
  have hEevC : ∀ z : Word, z.length = C.varCount → E.eval z = C.eval z := fun z hz =>
    (hEev z (by omega)).trans ((hD'ev z (by omega)).trans (hDev z hz))
  have hs_le : sMin ≤ E.size := Nat.find_min' hexS ⟨E, hEwf, hEvcC, rfl, hEevC⟩
  by_cases hlt : D'.size < E.size
  · exact Or.inl hlt
  · have heq : E.size = sMin := by omega
    have hd_le : Nat.find hexD ≤ depthSum E :=
      Nat.find_min' hexD ⟨E, hEwf, hEvcC, heq, rfl, hEevC⟩
    exact Or.inr ⟨by omega, by omega⟩

/-- Every `IsLexOptimal` circuit is `Reduced` (all gates non-degenerate, distinct inputs, used). -/
theorem lexOptimal_reduced (C : B2Circuit) (hopt : (IsLexOptimal C)) : C.Reduced := by
  by_contra hnot
  cases hstep : C.simplifyStep with
  | none => exact hnot (C.simplifyStep_none_reduced hstep)
  | some C' =>
      rcases C.simplifyStep_spec hstep with ⟨hvc, hsz, _, hwf_ev, _⟩
      obtain ⟨hwf', hev'⟩ := hwf_ev hopt.1
      rcases hopt.2.2 C' hwf' hvc hev' with hlt | ⟨heq, _⟩ <;> omega

/-- In an `IsLexOptimal` circuit, `C.nonDegenerateCount = C.size`. -/
theorem lexOptimal_nonDegenerateCount (C : B2Circuit) (hopt : (IsLexOptimal C)) :
    C.nonDegenerateCount = C.size := by
  have hred := (lexOptimal_reduced C) hopt
  dsimp only [B2Circuit.nonDegenerateCount, B2Circuit.size]
  rw [List.filter_eq_self.mpr]
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
  simp [(hred j hj).1]

/-- In any `Reduced` well-formed circuit with `1 ≤ C.size`, the circuit output MUST be the last
gate `C.varCount + (C.size - 1)` (with some polarity `neg : Bool`). -/
theorem reduced_out_eq_last (C : B2Circuit) (hwf : C.WellFormed) (hred : C.Reduced)
    (hsz : 1 ≤ C.size) :
    ∃ neg : Bool, C.out = .wire (C.varCount + (C.gates.length - 1)) neg := by
  have hj_lt : C.gates.length - 1 < C.gates.length := by dsimp only [B2Circuit.size] at hsz; omega
  have huse := (hred (C.gates.length - 1) hj_lt).2.2
  have hno_gate : ∀ g ∈ C.gates,
      g.lhs ≠ C.varCount + (C.gates.length - 1) ∧ g.rhs ≠ C.varCount + (C.gates.length - 1) := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    have hwf_i : (C.gates[i]'hi).lhs < C.varCount + i ∧ (C.gates[i]'hi).rhs < C.varCount + i :=
      hwf.2 ⟨i, hi⟩
    exact ⟨by omega, by omega⟩
  have hsum0 : (C.gates.map fun g : B2Gate =>
      (if g.lhs = C.varCount + (C.gates.length - 1) then 1 else 0) +
      (if g.rhs = C.varCount + (C.gates.length - 1) then 1 else 0)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨g, hg, rfl⟩
    obtain ⟨hl, hr⟩ := hno_gate g hg
    simp [hl, hr]
  dsimp only [wireUses] at huse
  rw [hsum0, Nat.zero_add] at huse
  cases ho : C.out with
  | const b => rw [ho] at huse; dsimp only at huse; omega
  | wire idx neg =>
      rw [ho] at huse
      by_cases heq : idx = C.varCount + (C.gates.length - 1)
      · exact ⟨neg, by rw [heq]⟩
      · simp [heq] at huse

/-- For any gate `j` in a `Reduced` circuit that is NOT the circuit output wire,
`wireUses C (C.varCount + j) = gateRefCount C (C.varCount + j)`. -/
theorem wireUses_eq_gateRefCount_of_ne_out (C : B2Circuit) (hred : C.Reduced)
    {w : Nat} (hno_out : ∀ neg, C.out ≠ .wire w neg) :
    wireUses C w = gateRefCount C w := by
  dsimp only [wireUses, gateRefCount]
  have hout0 : (match C.out with | .const _ => 0 | .wire idx _ => if idx = w then 1 else 0) = 0 := by
    cases ho : C.out with
    | const _ => rfl
    | wire idx neg =>
        have hne : idx ≠ w := fun h => hno_out neg (by rw [ho, h])
        simp [hne]
  cases ho : C.out with
  | const _ =>
      rw [Nat.add_zero]
      have haux : ∀ (gs : List B2Gate), (∀ g ∈ gs, g.lhs ≠ g.rhs) →
          (gs.map fun g => (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)).sum =
          (gs.filter fun g => decide (g.lhs = w ∨ g.rhs = w)).length := by
        intro gs hne
        induction gs with
        | nil => simp
        | cons g gs ih =>
            have hg := hne g List.mem_cons_self
            have ih' := ih fun g' hg' => hne g' (List.mem_cons_of_mem g hg')
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            by_cases hl : g.lhs = w
            · have hr : g.rhs ≠ w := fun h => hg (hl.trans h.symm)
              have hdec : decide (g.lhs = w ∨ g.rhs = w) = true := decide_eq_true (Or.inl hl)
              rw [hdec]; simp only [hl, hr, ↓reduceIte, List.length_cons]; omega
            · by_cases hr : g.rhs = w
              · have hdec : decide (g.lhs = w ∨ g.rhs = w) = true := decide_eq_true (Or.inr hr)
                rw [hdec]; simp only [hl, hr, ↓reduceIte, List.length_cons]; omega
              · have hdec : decide (g.lhs = w ∨ g.rhs = w) = false :=
                  decide_eq_false (by intro h; rcases h with h | h <;> [exact hl h; exact hr h])
                rw [hdec]; simp only [hl, hr, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]; exact ih'
      exact haux C.gates fun g hg => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
        exact (hred j hj).2.1
  | wire idx neg =>
      have hne : idx ≠ w := fun h => hno_out neg (by rw [ho, h])
      simp only [hne, ↓reduceIte, Nat.add_zero]
      have haux : ∀ (gs : List B2Gate), (∀ g ∈ gs, g.lhs ≠ g.rhs) →
          (gs.map fun g => (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)).sum =
          (gs.filter fun g => decide (g.lhs = w ∨ g.rhs = w)).length := by
        intro gs hne
        induction gs with
        | nil => simp
        | cons g gs ih =>
            have hg := hne g List.mem_cons_self
            have ih' := ih fun g' hg' => hne g' (List.mem_cons_of_mem g hg')
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            by_cases hl : g.lhs = w
            · have hr : g.rhs ≠ w := fun h => hg (hl.trans h.symm)
              have hdec : decide (g.lhs = w ∨ g.rhs = w) = true := decide_eq_true (Or.inl hl)
              rw [hdec]; simp only [hl, hr, ↓reduceIte, List.length_cons]; omega
            · by_cases hr : g.rhs = w
              · have hdec : decide (g.lhs = w ∨ g.rhs = w) = true := decide_eq_true (Or.inr hr)
                rw [hdec]; simp only [hl, hr, ↓reduceIte, List.length_cons]; omega
              · have hdec : decide (g.lhs = w ∨ g.rhs = w) = false :=
                  decide_eq_false (by intro h; rcases h with h | h <;> [exact hl h; exact hr h])
                rw [hdec]; simp only [hl, hr, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]; exact ih'
      exact haux C.gates fun g hg => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
        exact (hred j hj).2.1

/-- Helper: replacing gate `jU` in-place by a new gate `gNew` with strictly smaller depth
(and inputs `< n + jU`) preserves `WellFormed`, `size`, and strictly decreases `depthSum`! -/
private theorem replaceGate_in_place_depthSum_lt {C : B2Circuit} (hwf : C.WellFormed)
    {jU : Nat} (hjU : jU < C.gates.length) (gNew : B2Gate)
    (hl : gNew.lhs < C.varCount + jU) (hr : gNew.rhs < C.varCount + jU)
    (hd_lt : 1 + max ((wireDepth C) gNew.lhs) ((wireDepth C) gNew.rhs) <
      (wireDepth C) (C.varCount + jU)) :
    let C' : B2Circuit := ⟨C.varCount, C.gates.set jU gNew, C.out⟩
    C'.WellFormed ∧ C'.size = C.size ∧ (depthSum C') < (depthSum C) := by
  dsimp only
  let C' : B2Circuit := ⟨C.varCount, C.gates.set jU gNew, C.out⟩
  have hlen : C'.gates.length = C.gates.length := List.length_set
  have hwf' : C'.WellFormed := by
    apply B2Circuit.wellFormed_of_forall
    · dsimp only [C']; rw [List.length_set]; exact hwf.1
    · intro i hi
      dsimp only [C'] at hi ⊢
      rw [List.length_set] at hi
      by_cases hiu : i = jU
      · subst hiu
        rw [List.getElem_set_self]
        exact ⟨hl, hr⟩
      · rw [List.getElem_set_ne (Ne.symm hiu)]
        exact hwf.2 ⟨i, hi⟩
  have hC'get_self : ∀ (hi' : jU < C'.gates.length), C'.gates[jU]'hi' = gNew := fun _ => by
    dsimp only [C']; exact List.getElem_set_self _
  have hC'get_ne : ∀ (i : Nat) (hi : i < C.gates.length) (hi' : i < C'.gates.length),
      i ≠ jU → C'.gates[i]'hi' = C.gates[i]'hi := fun _ _ _ hne => by
    dsimp only [C']; exact List.getElem_set_ne (Ne.symm hne) _
  -- Prove by strong induction on `w`: `(wireDepth C') w ≤ (wireDepth C) w` for all `w`,
  -- and strictly `<` at `w = C.varCount + jU`!
  have hd_le : ∀ w < C.varCount + C.gates.length, (wireDepth C') w ≤ (wireDepth C) w := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
        intro hw
        by_cases hwn : w < C.varCount
        · rw [(wireDepth_input C') hwn, (wireDepth_input C) hwn]
        · let i := w - C.varCount
          have hi : i < C.gates.length := by omega
          have hi' : i < C'.gates.length := hlen.symm ▸ hi
          have hw_eq : w = C.varCount + i := by omega
          have hw_eq' : w = C'.varCount + i := hw_eq
          rw [hw_eq', (wireDepth_gate C') hwf' hi']
          rw [← hw_eq', hw_eq, (wireDepth_gate C) hwf hi]
          by_cases hiu : i = jU
          · subst hiu
            rw [hC'get_self hi']
            have h1 := ih gNew.lhs (by omega) (by omega)
            have h2 := ih gNew.rhs (by omega) (by omega)
            have hC_jU := (wireDepth_gate C) hwf hjU
            omega
          · rw [hC'get_ne i hi hi' hiu]
            have hwf_i : (C.gates[i]'hi).lhs < C.varCount + i ∧ (C.gates[i]'hi).rhs < C.varCount + i :=
              hwf.2 ⟨i, hi⟩
            have h1 := ih (C.gates[i]'hi).lhs (by omega) (by omega)
            have h2 := ih (C.gates[i]'hi).rhs (by omega) (by omega)
            omega
  have hd_strict : (wireDepth C') (C.varCount + jU) < (wireDepth C) (C.varCount + jU) := by
    have hjU' : jU < C'.gates.length := hlen.symm ▸ hjU
    change (wireDepth C') (C'.varCount + jU) < (wireDepth C) (C.varCount + jU)
    rw [(wireDepth_gate C') hwf' hjU', hC'get_self hjU']
    have h1 := hd_le gNew.lhs (by omega)
    have h2 := hd_le gNew.rhs (by omega)
    omega
  refine ⟨hwf', hlen, ?_⟩
  dsimp only [depthSum]
  rw [hlen]
  have hsum_le_all : ∀ (xs : List Nat), (∀ k ∈ xs, k < C.gates.length) →
      (xs.map fun k => (wireDepth C') (C.varCount + k)).sum ≤
      (xs.map fun k => (wireDepth C) (C.varCount + k)).sum := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons b bs ihb =>
        intro hall
        simp only [List.map_cons, List.sum_cons]
        have hb := hd_le (C.varCount + b) (by have := hall b List.mem_cons_self; omega)
        have hbs := ihb fun k hk => hall k (List.mem_cons_of_mem _ hk)
        omega
  have haux : ∀ (l : List Nat), (∀ k ∈ l, k < C.gates.length) →
      jU ∈ l →
      (l.map fun k => (wireDepth C') (C.varCount + k)).sum <
      (l.map fun k => (wireDepth C) (C.varCount + k)).sum := by
    intro l
    induction l with
    | nil => intro _ hmem; cases hmem
    | cons a as ih =>
        intro hall hmem
        simp only [List.map_cons, List.sum_cons]
        have ha_le : (wireDepth C') (C.varCount + a) ≤ (wireDepth C) (C.varCount + a) :=
          hd_le _ (by have := hall a List.mem_cons_self; omega)
        have hsum_le := hsum_le_all as (fun k hk => hall k (List.mem_cons_of_mem _ hk))
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · omega
        · have := ih (fun k hk => hall k (List.mem_cons_of_mem _ hk)) hmem'
          omega
  exact haux (List.range C.gates.length) (fun k hk => List.mem_range.mp hk) (List.mem_range.mpr hjU)

/-- **Case 2.2.2 No-Shared-Successor Lemma (`lexOptimal_no_shared_AB_successor`):**
In any `IsLexOptimal` circuit `C`, if `A` has `wireDepth = 1` and `B` has `wireDepth = 2` with
inputs `{A, D}` (so `wireDepth D ≤ 1`), then **no** gate `U` in `C` reads both `A` and `B`. -/
theorem lexOptimal_no_shared_AB_successor {C : B2Circuit} (hopt : (IsLexOptimal C))
    {jA jB jU wD : Nat} (hjA : jA < C.gates.length) (hjB : jB < C.gates.length)
    (hjU : jU < C.gates.length)
    (hdA : (wireDepth C) (C.varCount + jA) = 1)
    (hdB : (wireDepth C) (C.varCount + jB) = 2)
    (hB_in : ((C.gates[jB]'hjB).lhs = C.varCount + jA ∧ (C.gates[jB]'hjB).rhs = wD) ∨
             ((C.gates[jB]'hjB).lhs = wD ∧ (C.gates[jB]'hjB).rhs = C.varCount + jA))
    (hU_both : ((C.gates[jU]'hjU).lhs = C.varCount + jA ∧ (C.gates[jU]'hjU).rhs = C.varCount + jB) ∨
               ((C.gates[jU]'hjU).lhs = C.varCount + jB ∧ (C.gates[jU]'hjU).rhs = C.varCount + jA)) :
    False := by
  have hwf := hopt.1
  have hsort := hopt.2.1
  have hwfB : (C.gates[jB]'hjB).lhs < C.varCount + jB ∧ (C.gates[jB]'hjB).rhs < C.varCount + jB :=
    hwf.2 ⟨jB, hjB⟩
  have hwfU : (C.gates[jU]'hjU).lhs < C.varCount + jU ∧ (C.gates[jU]'hjU).rhs < C.varCount + jU :=
    hwf.2 ⟨jU, hjU⟩
  have hdD : (wireDepth C) wD ≤ 1 := by
    have h1 := (wireDepth_gate C) hwf hjB
    rcases hB_in with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> (rw [hl, hr] at h1; omega)
  have hwD_lt_jB : wD < C.varCount + jB := by
    rcases hB_in with ⟨_, hr⟩ | ⟨hl, _⟩ <;> omega
  have hjB_lt_jU : jB < jU := by
    rcases hU_both with ⟨_, hr⟩ | ⟨hl, _⟩ <;> omega
  have hwA_lt_jU : C.varCount + jA < C.varCount + jU := by
    rcases hU_both with ⟨hl, _⟩ | ⟨_, hr⟩ <;> omega
  have hwD_lt_jU : wD < C.varCount + jU := by omega
  have hdU : (wireDepth C) (C.varCount + jU) = 3 := by
    rw [(wireDepth_gate C) hwf hjU]
    rcases hU_both with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr, hdA, hdB] <;> decide
  -- Build the replacement `B2Op` computing `U(A, B(A, D))` directly from `(A, D)`.
  let fNew : Bool → Bool → Bool := fun a d =>
    let bVal := match hB_in with
      | _ => if (C.gates[jB]'hjB).lhs = C.varCount + jA then (C.gates[jB]'hjB).op.eval a d
             else (C.gates[jB]'hjB).op.eval d a
    if (C.gates[jU]'hjU).lhs = C.varCount + jA then (C.gates[jU]'hjU).op.eval a bVal
    else (C.gates[jU]'hjU).op.eval bVal a
  let opNew : B2Op := ⟨fNew false false, fNew false true, fNew true false, fNew true true⟩
  have hopNew : ∀ a d, opNew.eval a d = fNew a d := fun a d => by cases a <;> cases d <;> rfl
  let gNew : B2Gate := ⟨opNew, C.varCount + jA, wD⟩
  have hdNew_lt : 1 + max ((wireDepth C) gNew.lhs) ((wireDepth C) gNew.rhs) <
      (wireDepth C) (C.varCount + jU) := by
    dsimp only [gNew]; rw [hdA, hdU]; omega
  obtain ⟨hwf', hsz', hds_lt⟩ :=
    replaceGate_in_place_depthSum_lt hwf hjU gNew hwA_lt_jU hwD_lt_jU hdNew_lt
  let C' : B2Circuit := ⟨C.varCount, C.gates.set jU gNew, C.out⟩
  -- Prove `C'.eval z = C.eval z` by showing every wire `w` evaluates identically in `C'` and `C`!
  have heval_eq : ∀ z : Word, z.length = C.varCount → C'.eval z = C.eval z := by
    intro z _
    have hwire_eq : ∀ w < C.varCount + C.gates.length, (evalWire C') z w = (evalWire C) z w := by
      intro w
      induction w using Nat.strongRecOn with
      | ind w ih =>
          intro hw
          by_cases hwn : w < C.varCount
          · rw [(evalWire_input C') z hwn, (evalWire_input C) z hwn]
          · let i := w - C.varCount
            have hi : i < C.gates.length := by omega
            have hi' : i < C'.gates.length := by dsimp only [C']; rw [List.length_set]; exact hi
            have hw_eq : w = C.varCount + i := by omega
            have hw_eq' : w = C'.varCount + i := hw_eq
            rw [hw_eq', (evalWire_gate C') hwf' z hi', ← hw_eq', hw_eq, (evalWire_gate C) hwf z hi]
            by_cases hiu : i = jU
            · have hC'i : C'.gates[i]'hi' = gNew := by
                subst hiu; dsimp only [C']; exact List.getElem_set_self _
              rw [hC'i]
              dsimp only [gNew]
              rw [ih (C.varCount + jA) (by omega) (by omega),
                ih wD (by omega) (by omega), hopNew]
              dsimp only [fNew]
              have hB_ev := (evalWire_gate C) hwf z hjB
              have hB_val : (if (C.gates[jB]'hjB).lhs = C.varCount + jA then
                  (C.gates[jB]'hjB).op.eval ((evalWire C) z (C.varCount + jA)) ((evalWire C) z wD)
                else (C.gates[jB]'hjB).op.eval ((evalWire C) z wD) ((evalWire C) z (C.varCount + jA))) =
                (evalWire C) z (C.varCount + jB) := by
                rcases hB_in with ⟨hl, hr⟩ | ⟨hl, hr⟩
                · simp only [hl, ↓reduceIte]; rw [hB_ev, hl, hr]
                · by_cases hEq : (C.gates[jB]'hjB).lhs = C.varCount + jA
                  · simp only [hEq, ↓reduceIte]; rw [hB_ev, hEq, hr, ← hl, hEq]
                  · simp only [hEq, ↓reduceIte]; rw [hB_ev, hl, hr]
              rw [hB_val]
              have hgi : C.gates[i]'hi = C.gates[jU]'hjU := by congr 1
              rw [hgi]
              rcases hU_both with ⟨hl, hr⟩ | ⟨hl, hr⟩
              · simp only [hl, ↓reduceIte]; rw [hr]
              · by_cases hEq : (C.gates[jU]'hjU).lhs = C.varCount + jA
                · simp only [hEq, ↓reduceIte]; rw [hr, ← hl, hEq]
                · simp only [hEq, ↓reduceIte]; rw [hl, hr]
            · have hC'i : C'.gates[i]'hi' = C.gates[i]'hi := by
                dsimp only [C']; exact List.getElem_set_ne (Ne.symm hiu) _
              rw [hC'i]
              have hwf_i : (C.gates[i]'hi).lhs < C.varCount + i ∧ (C.gates[i]'hi).rhs < C.varCount + i :=
                hwf.2 ⟨i, hi⟩
              rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
    dsimp only [B2Circuit.eval, C']
    have hco := hwf.1
    cases ho : C.out with
    | const b => rfl
    | wire idx neg =>
        rw [ho] at hco
        have hidx : idx < C.varCount + C.gates.length := of_decide_eq_true hco
        dsimp only [B2Out.eval]
        have h1 := hwire_eq idx hidx
        dsimp only [evalWire, C'] at h1
        rw [h1]
  have hsz_eq : C'.size = C.size := hsz'
  have hds_lt' : depthSum C' < depthSum C := hds_lt
  rcases hopt.2.2 C' hwf' rfl heval_eq with hlt | ⟨_, hle⟩ <;> omega

/-! ## Section 3: Subcircuit Extraction (`≤ 2^d - 1`), Support Bound, & Cascaded Elimination -/

/-- Compute the reachable wire set backwards from wire `w` in `C` via `k` steps of pin expansion. -/
def reachStepB2 (C : B2Circuit) (S : Finset Nat) : Finset Nat :=
  S ∪ (Finset.univ.filter fun j : Fin C.gates.length => C.varCount + j.val ∈ S).biUnion
    (fun j => {(C.gates[j.val]'j.isLt).lhs, (C.gates[j.val]'j.isLt).rhs})

/-- Iterated backward reachability `reachIterB2 C k S`. -/
def reachIterB2 (C : B2Circuit) : Nat → Finset Nat → Finset Nat
  | 0, S => S
  | k + 1, S => reachIterB2 C k (reachStepB2 C S)

/-- `reachIterB2` is equivalent to iterating `reachStepB2` from the outside. -/
private theorem reachIterB2_succ (C : B2Circuit) (k : Nat) (S : Finset Nat) :
    reachIterB2 C (k + 1) S = reachStepB2 C (reachIterB2 C k S) := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih => exact ih (reachStepB2 C S)

/-- `reachStepB2` is monotone (`S ⊆ T → reachStepB2 C S ⊆ reachStepB2 C T`). -/
private theorem reachStepB2_mono (C : B2Circuit) {S T : Finset Nat} (hST : S ⊆ T) :
    reachStepB2 C S ⊆ reachStepB2 C T := by
  refine Finset.union_subset_union hST ?_
  refine Finset.biUnion_subset_biUnion_of_subset_left _ fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hST hj

/-- `S ⊆ reachStepB2 C S`. -/
private theorem subset_reachStepB2 (C : B2Circuit) (S : Finset Nat) : S ⊆ reachStepB2 C S :=
  Finset.subset_union_left

/-- `reachStepB2` distributes over union. -/
private theorem reachStepB2_union (C : B2Circuit) (S T : Finset Nat) :
    reachStepB2 C (S ∪ T) = reachStepB2 C S ∪ reachStepB2 C T := by
  ext u
  simp only [reachStepB2, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ((hS | hT) | ⟨a, hST | hTT, hu⟩)
    · exact Or.inl (Or.inl hS)
    · exact Or.inr (Or.inl hT)
    · exact Or.inl (Or.inr ⟨a, hST, hu⟩)
    · exact Or.inr (Or.inr ⟨a, hTT, hu⟩)
  · rintro ((hS | ⟨a, hS, hu⟩) | (hT | ⟨a, hT, hu⟩))
    · exact Or.inl (Or.inl hS)
    · exact Or.inr ⟨a, Or.inl hS, hu⟩
    · exact Or.inl (Or.inr hT)
    · exact Or.inr ⟨a, Or.inr hT, hu⟩

/-- `reachIterB2` distributes over union. -/
private theorem reachIterB2_union (C : B2Circuit) (k : Nat) (S T : Finset Nat) :
    reachIterB2 C k (S ∪ T) = reachIterB2 C k S ∪ reachIterB2 C k T := by
  induction k generalizing S T with
  | zero => rfl
  | succ k ih =>
      simp only [reachIterB2, reachStepB2_union, ih]

/-- Ancestor wire closure of wire `w` in `C` (exact fixed point of `reachStepB2`). -/
def ancWires (C : B2Circuit) (w : Nat) : Finset Nat :=
  reachIterB2 C (C.varCount + C.gates.length) {w}

/-- Ancestor internal gates of wire `w` in `C`. -/
def ancGates (C : B2Circuit) (w : Nat) : Finset (Fin C.gates.length) :=
  Finset.univ.filter fun j : Fin C.gates.length => C.varCount + j.val ∈ (ancWires C) w

/-- `w ∈ (ancWires C) w`. -/
theorem mem_ancWires_self (C : B2Circuit) (w : Nat) : w ∈ (ancWires C) w := by
  have hsub : ∀ k S, S ⊆ reachIterB2 C k S := by
    intro k
    induction k with
    | zero => intro S; exact Finset.Subset.rfl
    | succ k ih => intro S; exact (subset_reachStepB2 C S).trans (ih _)
  exact hsub _ {w} (Finset.mem_singleton_self w)

/-- For a well-formed circuit, `reachIterB2 C k {w}` contains only wires `≤ w`. -/
private theorem reachIterB2_le_self {C : B2Circuit} (hwf : C.WellFormed)
    (k : Nat) {w : Nat} (_hw : w < C.varCount + C.gates.length) :
    ∀ u ∈ reachIterB2 C k {w}, u ≤ w := by
  induction k with
  | zero => intro u hu; rw [Finset.mem_singleton.mp hu]
  | succ k ih =>
      intro u hu
      rw [reachIterB2_succ] at hu
      rcases Finset.mem_union.mp hu with hu' | huB
      · exact ih u hu'
      · rcases Finset.mem_biUnion.mp huB with ⟨j, hj, hmem⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hle := ih _ hj
        have hwf_j := hwf.2 j
        rcases Finset.mem_insert.mp hmem with rfl | h2
        · omega
        · rw [Finset.mem_singleton.mp h2]; omega

/-- Fixed-point property: `reachStepB2 C ((ancWires C) w) = (ancWires C) w` when `w < n + s`. -/
theorem ancWires_closed (C : B2Circuit) (hwf : C.WellFormed)
    {w : Nat} (hw : w < C.varCount + C.gates.length) :
    reachStepB2 C ((ancWires C) w) = (ancWires C) w := by
  let N := C.varCount + C.gates.length
  have hfp_step : ∀ k, reachStepB2 C (reachIterB2 C k {w}) = reachIterB2 C k {w} →
      ∀ m, reachIterB2 C (k + m) {w} = reachIterB2 C k {w} := by
    intro k hk m
    induction m with
    | zero => rfl
    | succ m ih => rw [← Nat.add_assoc, reachIterB2_succ, ih, hk]
  have hex : ∃ k ≤ N, reachStepB2 C (reachIterB2 C k {w}) = reachIterB2 C k {w} := by
    by_contra hno
    push Not at hno
    have hge : ∀ k ≤ N + 1, k + 1 ≤ (reachIterB2 C k {w}).card := by
      intro k
      induction k with
      | zero => intro _; simp [reachIterB2]
      | succ k ih =>
          intro hk
          have hne := hno k (by omega)
          have hss : reachIterB2 C k {w} ⊂ reachStepB2 C (reachIterB2 C k {w}) :=
            lt_of_le_of_ne (subset_reachStepB2 C _) hne.symm
          have hlt := Finset.card_lt_card hss
          have ih' := ih (by omega)
          rw [reachIterB2_succ]
          omega
    have hle : (reachIterB2 C (N + 1) {w}).card ≤ N := by
      calc
        (reachIterB2 C (N + 1) {w}).card ≤ (Finset.range N).card :=
          Finset.card_le_card fun u hu =>
            Finset.mem_range.mpr (lt_of_le_of_lt (reachIterB2_le_self hwf (N + 1) hw u hu) hw)
        _ = N := Finset.card_range N
    have := hge (N + 1) (Nat.le_refl _)
    omega
  obtain ⟨k0, hk0, hfp⟩ := hex
  have hEq : (ancWires C) w = reachIterB2 C k0 {w} := by
    dsimp only [ancWires]
    have hN : C.varCount + C.gates.length = k0 + (N - k0) := by omega
    rw [hN, hfp_step k0 hfp (N - k0)]
  rw [hEq, hfp]

/-- Exact recursion for `ancWires` of gate `j`:
`ancWires (n + j) = {n + j} ∪ ancWires g.lhs ∪ ancWires g.rhs`. -/
theorem ancWires_gate_subset (C : B2Circuit) (hwf : C.WellFormed)
    {j : Nat} (hj : j < C.gates.length) :
    (ancWires C) (C.varCount + j) ⊆
      insert (C.varCount + j) ((ancWires C) (C.gates[j]'hj).lhs ∪ (ancWires C) (C.gates[j]'hj).rhs) := by
  let S := insert (C.varCount + j) ((ancWires C) (C.gates[j]'hj).lhs ∪ (ancWires C) (C.gates[j]'hj).rhs)
  have hS_closed : reachStepB2 C S ⊆ S := by
    intro u hu
    rcases Finset.mem_union.mp hu with huS | huB
    · exact huS
    · rcases Finset.mem_biUnion.mp huB with ⟨t, ht, hmem⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases Finset.mem_insert.mp ht with heq | hor
      · have htj : t.val = j := by omega
        have htg : C.gates[t.val]'t.isLt = C.gates[j]'hj := by congr 1
        rw [htg] at hmem
        rcases Finset.mem_insert.mp hmem with rfl | h2
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ((mem_ancWires_self C) _))
        · rw [Finset.mem_singleton.mp h2]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ ((mem_ancWires_self C) _))
      · have hwf_j : (C.gates[j]'hj).lhs < C.varCount + j ∧ (C.gates[j]'hj).rhs < C.varCount + j :=
          hwf.2 ⟨j, hj⟩
        rcases Finset.mem_union.mp hor with hL | hR
        · have hcl := (ancWires_closed C) hwf (by omega : (C.gates[j]'hj).lhs < C.varCount + C.gates.length)
          have hstep : u ∈ reachStepB2 C ((ancWires C) (C.gates[j]'hj).lhs) := by
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, ?_, hmem⟩)
            simp [hL]
          rw [hcl] at hstep
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hstep)
        · have hcl := (ancWires_closed C) hwf (by omega : (C.gates[j]'hj).rhs < C.varCount + C.gates.length)
          have hstep : u ∈ reachStepB2 C ((ancWires C) (C.gates[j]'hj).rhs) := by
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, ?_, hmem⟩)
            simp [hR]
          rw [hcl] at hstep
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hstep)
  have hiter : ∀ k, reachIterB2 C k {C.varCount + j} ⊆ S := by
    intro k
    induction k with
    | zero => intro u hu; rw [Finset.mem_singleton.mp hu]; exact Finset.mem_insert_self _ _
    | succ k ih =>
        rw [reachIterB2_succ]
        exact (reachStepB2_mono C ih).trans hS_closed
  exact hiter _

/-- **Depth-`d` Subcircuit Size Ceiling (`ancGates.card ≤ 2^d - 1`):**
Every wire `w` of depth `d` in a well-formed `B2Circuit` has at most `2 ^ d - 1` internal-gate
ancestors (in particular, depth `≤ 4` implies `≤ 15` internal gates). -/
theorem ancGates_card_le_pow_depth (C : B2Circuit) (hwf : C.WellFormed) :
    ∀ w < C.varCount + C.gates.length, ((ancGates C) w).card ≤ 2 ^ (wireDepth C) w - 1 := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
      intro hw
      by_cases hwn : w < C.varCount
      · have hempty : (ancGates C) w = ∅ := by
          ext j
          simp only [ancGates, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          intro hmem
          have hle := reachIterB2_le_self hwf (C.varCount + C.gates.length) hw _ hmem
          omega
        rw [hempty, Finset.card_empty]; omega
      · let j := w - C.varCount
        have hj : j < C.gates.length := by omega
        have hw_eq : w = C.varCount + j := by omega
        have hwf_j : (C.gates[j]'hj).lhs < C.varCount + j ∧ (C.gates[j]'hj).rhs < C.varCount + j :=
          hwf.2 ⟨j, hj⟩
        have hsub : (ancGates C) w ⊆
            insert ⟨j, hj⟩ ((ancGates C) (C.gates[j]'hj).lhs ∪ (ancGates C) (C.gates[j]'hj).rhs) := by
          intro t ht
          simp only [ancGates, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          have hmem := (ancWires_gate_subset C) hwf hj (hw_eq ▸ ht)
          rcases Finset.mem_insert.mp hmem with heq | hor
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp; omega)))
          · rcases Finset.mem_union.mp hor with hL | hR
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp [ancGates, hL]))
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [ancGates, hR]))
        have h1 := ih (C.gates[j]'hj).lhs (by omega) (by omega)
        have h2 := ih (C.gates[j]'hj).rhs (by omega) (by omega)
        have hd := (wireDepth_gate C) hwf hj
        rw [← hw_eq] at hd
        have hcard : ((ancGates C) w).card ≤
            1 + ((ancGates C) (C.gates[j]'hj).lhs).card + ((ancGates C) (C.gates[j]'hj).rhs).card := by
          calc
            ((ancGates C) w).card ≤
                (insert ⟨j, hj⟩ ((ancGates C) (C.gates[j]'hj).lhs ∪ (ancGates C) (C.gates[j]'hj).rhs)).card :=
              Finset.card_le_card hsub
            _ ≤ ((ancGates C) (C.gates[j]'hj).lhs ∪ (ancGates C) (C.gates[j]'hj).rhs).card + 1 :=
              Finset.card_insert_le _ _
            _ ≤ ((ancGates C) (C.gates[j]'hj).lhs).card + ((ancGates C) (C.gates[j]'hj).rhs).card + 1 := by
              have := Finset.card_union_le ((ancGates C) (C.gates[j]'hj).lhs) ((ancGates C) (C.gates[j]'hj).rhs)
              omega
            _ = 1 + ((ancGates C) (C.gates[j]'hj).lhs).card + ((ancGates C) (C.gates[j]'hj).rhs).card := by
              omega
        have hm := max ((wireDepth C) (C.gates[j]'hj).lhs) ((wireDepth C) (C.gates[j]'hj).rhs)
        have hp1 : 2 ^ (wireDepth C) (C.gates[j]'hj).lhs ≤
            2 ^ max ((wireDepth C) (C.gates[j]'hj).lhs) ((wireDepth C) (C.gates[j]'hj).rhs) :=
          Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        have hp2 : 2 ^ (wireDepth C) (C.gates[j]'hj).rhs ≤
            2 ^ max ((wireDepth C) (C.gates[j]'hj).lhs) ((wireDepth C) (C.gates[j]'hj).rhs) :=
          Nat.pow_le_pow_right (by omega) (le_max_right _ _)
        have hpow_pos : 1 ≤ 2 ^ max ((wireDepth C) (C.gates[j]'hj).lhs) ((wireDepth C) (C.gates[j]'hj).rhs) :=
          Nat.one_le_pow _ _ (by omega)
        have hpow_succ : 2 ^ (1 + max ((wireDepth C) (C.gates[j]'hj).lhs)
            ((wireDepth C) (C.gates[j]'hj).rhs)) =
            2 * 2 ^ max ((wireDepth C) (C.gates[j]'hj).lhs) ((wireDepth C) (C.gates[j]'hj).rhs) := by
          rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
        rw [hd, hpow_succ]
        omega

/-- **Repaired Base-Case Size Bound (`[GKW21-E2]`):**
In a `Reduced` well-formed circuit with `1 ≤ C.size`, EVERY gate reaches `jOut = C.size - 1`, so
`(wireDepth C) (C.varCount + (C.size - 1)) ≤ 4` implies **`C.size ≤ 15`** (whereas depth `5` /
`dist = 4` allows `2^5 - 1 = 31` gates). -/
theorem reduced_size_le_15_of_depth_le_4 {C : B2Circuit} (hwf : C.WellFormed)
    (hred : C.Reduced) (hsz : 1 ≤ C.size)
    (hd : (wireDepth C) (C.varCount + (C.gates.length - 1)) ≤ 4) :
    C.size ≤ 15 := by
  obtain ⟨neg, hout⟩ := (reduced_out_eq_last C) hwf hred hsz
  let wOut := C.varCount + (C.gates.length - 1)
  -- Every gate `j < C.gates.length` belongs to `(ancWires C) wOut` (reverse induction from `s - 1` down)!
  have hall_anc : ∀ k ≤ C.gates.length - 1, C.varCount + (C.gates.length - 1 - k) ∈ (ancWires C) wOut := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro hk
        by_cases hk0 : k = 0
        · subst hk0; exact (mem_ancWires_self C) wOut
        · let j := C.gates.length - 1 - k
          have hj : j < C.gates.length := by dsimp only [B2Circuit.size] at hsz; omega
          have hj_ne : j ≠ C.gates.length - 1 := by omega
          have hno_out : ∀ b, C.out ≠ .wire (C.varCount + j) b := by
            intro b h; rw [hout] at h; injection h with hw _; omega
          have huse := (hred j hj).2.2
          rw [(wireUses_eq_gateRefCount_of_ne_out C) hred hno_out] at huse
          dsimp only [gateRefCount] at huse
          obtain ⟨g, hg_mem⟩ := List.length_pos_iff_exists_mem.mp huse
          obtain ⟨hg_in, hg_read⟩ := List.mem_filter.mp hg_mem
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg_in
          have hread : (C.gates[i]'hi).lhs = C.varCount + j ∨ (C.gates[i]'hi).rhs = C.varCount + j :=
            of_decide_eq_true hg_read
          have hwf_i : (C.gates[i]'hi).lhs < C.varCount + i ∧ (C.gates[i]'hi).rhs < C.varCount + i :=
            hwf.2 ⟨i, hi⟩
          have hj_lt_i : j < i := by rcases hread with h | h <;> omega
          have hi_anc : C.varCount + i ∈ (ancWires C) wOut := by
            have hk' : C.gates.length - 1 - i < k := by omega
            have heq : C.gates.length - 1 - (C.gates.length - 1 - i) = i := by omega
            have := ih (C.gates.length - 1 - i) hk' (by omega)
            rwa [heq] at this
          have hcl := (ancWires_closed C) hwf
            (by dsimp only [B2Circuit.size] at hsz; omega : wOut < C.varCount + C.gates.length)
          have hstep : C.varCount + j ∈ reachStepB2 C ((ancWires C) wOut) := by
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, ?_, ?_⟩)
            · simp [hi_anc]
            · rcases hread with h | h <;> simp [h]
          rwa [hcl] at hstep
  have hcard_eq : ((ancGates C) wOut).card = C.size := by
    have huniv : (ancGates C) wOut = Finset.univ := by
      ext j
      simp only [ancGates, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have h1 := hall_anc (C.gates.length - 1 - j.val) (by omega)
      have h2 : C.gates.length - 1 - (C.gates.length - 1 - j.val) = j.val := by omega
      rwa [h2] at h1
    rw [huniv, Finset.card_univ, Fintype.card_fin]; rfl
  have hbound := (ancGates_card_le_pow_depth C) hwf wOut (by dsimp only [B2Circuit.size] at hsz; omega)
  have hpow : 2 ^ (wireDepth C) wOut ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hd
  rw [hcard_eq] at hbound
  omega

/-- Extract the minimal subcircuit computing wire `(C.varCount + jG) ^^ neg` using ONLY the
ancestor gates in `(ancGates C) (C.varCount + jG)`. -/
def subcircuit (C : B2Circuit) (jG : Nat) (neg : Bool) : B2Circuit :=
  let ancIdx := (List.range C.gates.length).filter (fun j => decide (C.varCount + j ∈ (ancWires C) (C.varCount + jG)))
  let rwW : Nat → Nat := fun w =>
    if w < C.varCount then w else C.varCount + ancIdx.idxOf (w - C.varCount)
  { varCount := C.varCount
    gates := ancIdx.map fun j =>
      let g := C.gates[j]!
      ⟨g.op, rwW g.lhs, rwW g.rhs⟩
    out := .wire (rwW (C.varCount + jG)) neg }

/-- Helper: element `t` of `(subcircuit C jG neg).gates`. -/
private theorem subcircuit_getElem (C : B2Circuit) (jG : Nat) (neg : Bool) {t : Nat}
    (ht : t < ((List.range C.gates.length).filter
      (fun j => decide (C.varCount + j ∈ (ancWires C) (C.varCount + jG)))).length)
    (ht' : t < (subcircuit C jG neg).gates.length) :
    let ancIdx := (List.range C.gates.length).filter
      (fun j => decide (C.varCount + j ∈ (ancWires C) (C.varCount + jG)))
    let rwW : Nat → Nat := fun w =>
      if w < C.varCount then w else C.varCount + ancIdx.idxOf (w - C.varCount)
    (subcircuit C jG neg).gates[t]'ht' =
      ⟨(C.gates[ancIdx[t]'ht]!).op, rwW (C.gates[ancIdx[t]'ht]!).lhs,
       rwW (C.gates[ancIdx[t]'ht]!).rhs⟩ := by
  dsimp only [subcircuit]
  exact List.getElem_map _

/-- **Subcircuit Extraction Specification:**
For any gate `jG < C.gates.length` of a well-formed `C : B2Circuit`, `S := (subcircuit C) jG neg`
is well-formed, has `S.varCount = C.varCount`, `S.size = ((ancGates C) (C.varCount + jG)).card ≤ 2 ^ wireDepth - 1`,
and computes `xor ((evalWire C) z (C.varCount + jG)) neg` on every input `z`. -/
theorem subcircuit_spec {C : B2Circuit} (hwf : C.WellFormed)
    {jG : Nat} (hjG : jG < C.gates.length) (neg : Bool) :
    let S := (subcircuit C) jG neg
    S.WellFormed ∧
    S.varCount = C.varCount ∧
    S.size = ((ancGates C) (C.varCount + jG)).card ∧
    S.size ≤ 2 ^ (wireDepth C) (C.varCount + jG) - 1 ∧
    ∀ z : Word, S.eval z = xor ((evalWire C) z (C.varCount + jG)) neg := by
  dsimp only
  let wG := C.varCount + jG
  let ancIdx := (List.range C.gates.length).filter (fun j => decide (C.varCount + j ∈ (ancWires C) wG))
  let rwW : Nat → Nat := fun w =>
    if w < C.varCount then w else C.varCount + ancIdx.idxOf (w - C.varCount)
  let S := (subcircuit C) jG neg
  have hnd : ancIdx.Nodup := List.Nodup.filter _ List.nodup_range
  have hpw : ancIdx.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hmem_anc : ∀ j, j ∈ ancIdx ↔ j < C.gates.length ∧ C.varCount + j ∈ (ancWires C) wG := by
    intro j; simp [ancIdx]
  have hcl := (ancWires_closed C) hwf (by omega : wG < C.varCount + C.gates.length)
  have hpin_in : ∀ (j : Nat) (hj : j ∈ ancIdx),
      (C.gates[j]'(hmem_anc j |>.mp hj |>.1)).lhs ∈ (ancWires C) wG ∧
      (C.gates[j]'(hmem_anc j |>.mp hj |>.1)).rhs ∈ (ancWires C) wG := by
    intro j hj
    have hj_lt := (hmem_anc j).mp hj |>.1
    have hj_w := (hmem_anc j).mp hj |>.2
    have hsub : {(C.gates[j]'hj_lt).lhs, (C.gates[j]'hj_lt).rhs} ⊆ reachStepB2 C ((ancWires C) wG) := by
      have hmemF : (⟨j, hj_lt⟩ : Fin C.gates.length) ∈
          (Finset.univ.filter fun t : Fin C.gates.length => C.varCount + t.val ∈ (ancWires C) wG) := by
        simp [hj_w]
      refine (Finset.subset_biUnion_of_mem
        (fun t : Fin C.gates.length => {(C.gates[t.val]'t.isLt).lhs, (C.gates[t.val]'t.isLt).rhs})
        hmemF).trans Finset.subset_union_right
    rw [hcl] at hsub
    exact ⟨hsub (by simp), hsub (by simp)⟩
  have hidx_lt : ∀ a b, a ∈ ancIdx → b ∈ ancIdx → a < b → ancIdx.idxOf a < ancIdx.idxOf b := by
    intro a b ha hb hab
    have hia := List.idxOf_lt_length_iff.mpr ha
    have hib := List.idxOf_lt_length_iff.mpr hb
    by_contra hnot
    have hle : ancIdx.idxOf b ≤ ancIdx.idxOf a := Nat.le_of_not_lt hnot
    by_cases heq : ancIdx.idxOf b = ancIdx.idxOf a
    · have : b = a := by rw [← List.getElem_idxOf hib, ← List.getElem_idxOf hia]; congr 1
      omega
    · have hlt := List.pairwise_iff_getElem.mp hpw _ _ hib hia (by omega)
      rw [List.getElem_idxOf hib, List.getElem_idxOf hia] at hlt
      omega
  have hjG_in : jG ∈ ancIdx := (hmem_anc jG).mpr ⟨hjG, (mem_ancWires_self C) wG⟩
  have hS_len : S.gates.length = ancIdx.length := by
    dsimp only [S, subcircuit]; rw [List.length_map]
  have hwfS : S.WellFormed := by
    apply B2Circuit.wellFormed_of_forall
    · dsimp only [S, subcircuit, B2Out.valid]
      rw [List.length_map, decide_eq_true_eq]
      have hnot : ¬ (C.varCount + jG < C.varCount) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
      have hlt : ancIdx.idxOf jG < ancIdx.length := List.idxOf_lt_length_iff.mpr hjG_in
      dsimp only [ancIdx, wG] at hlt
      omega
    · intro t ht
      have ht' : t < ancIdx.length := hS_len ▸ ht
      let j := ancIdx[t]'ht'
      have hj_in : j ∈ ancIdx := List.getElem_mem ht'
      have hj_lt : j < C.gates.length := ((hmem_anc j).mp hj_in).1
      have hpins := hpin_in j hj_in
      have hwf_j : (C.gates[j]'hj_lt).lhs < C.varCount + j ∧ (C.gates[j]'hj_lt).rhs < C.varCount + j :=
        hwf.2 ⟨j, hj_lt⟩
      have ht_idx : ancIdx.idxOf j = t := List.Nodup.idxOf_getElem hnd t ht'
      have hSg : S.gates[t]'ht =
          ⟨(C.gates[j]'hj_lt).op, rwW (C.gates[j]'hj_lt).lhs, rwW (C.gates[j]'hj_lt).rhs⟩ := by
        have h1 := subcircuit_getElem C jG neg ht' ht
        dsimp only at h1
        rw [h1]
        simp only [getElem!_pos, hj_lt, j, rwW, ancIdx, wG]
      rw [hSg]
      dsimp only [rwW]
      have hSvc : S.varCount = C.varCount := rfl
      rw [hSvc]
      constructor
      · by_cases hl : (C.gates[j]'hj_lt).lhs < C.varCount
        · simp [hl]; omega
        · simp only [hl, ↓reduceIte]
          have hlin : (C.gates[j]'hj_lt).lhs - C.varCount ∈ ancIdx :=
            (hmem_anc _).mpr ⟨by omega, by
              have : C.varCount + ((C.gates[j]'hj_lt).lhs - C.varCount) = (C.gates[j]'hj_lt).lhs := by omega
              rw [this]; exact hpins.1⟩
          have := hidx_lt _ _ hlin hj_in (by omega)
          omega
      · by_cases hr : (C.gates[j]'hj_lt).rhs < C.varCount
        · simp [hr]; omega
        · simp only [hr, ↓reduceIte]
          have hrin : (C.gates[j]'hj_lt).rhs - C.varCount ∈ ancIdx :=
            (hmem_anc _).mpr ⟨by omega, by
              have : C.varCount + ((C.gates[j]'hj_lt).rhs - C.varCount) = (C.gates[j]'hj_lt).rhs := by omega
              rw [this]; exact hpins.2⟩
          have := hidx_lt _ _ hrin hj_in (by omega)
          omega
  -- Size equals `((ancGates C) wG).card`.
  have hsz_eq : S.size = ((ancGates C) wG).card := by
    dsimp only [B2Circuit.size]
    rw [hS_len]
    have hcard : ancIdx.toFinset.card = ((ancGates C) wG).card := by
      refine Finset.card_bij (fun j _ => ⟨j, ((hmem_anc j).mp (List.mem_toFinset.mp ‹_›)).1⟩) ?_ ?_ ?_
      · intro j hj
        have h1 := (hmem_anc j).mp (List.mem_toFinset.mp hj)
        simp [ancGates, h1.2]
      · intro a _ b _ h; exact congrArg Fin.val h
      · intro b hb
        simp only [ancGates, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact ⟨b.val, List.mem_toFinset.mpr ((hmem_anc b.val).mpr ⟨b.isLt, hb⟩), Fin.ext rfl⟩
    rw [← List.toFinset_card_of_nodup hnd, hcard]
  -- Wire evaluation agreement for every `w ∈ (ancWires C) wG`.
  have hevalW : ∀ z w, w ∈ (ancWires C) wG → (evalWire S) z (rwW w) = (evalWire C) z w := by
    intro z w
    induction w using Nat.strongRecOn with
    | ind w ih =>
        intro hw
        by_cases hwn : w < C.varCount
        · have hrw : rwW w = w := by simp [rwW, hwn]
          rw [hrw, (evalWire_input S) z hwn, (evalWire_input C) z hwn]
        · have hw_le := reachIterB2_le_self hwf (C.varCount + C.gates.length) (by omega) w hw
          let j := w - C.varCount
          have hj_lt : j < C.gates.length := by omega
          have hw_eq : w = C.varCount + j := by omega
          have hj_in : j ∈ ancIdx := (hmem_anc j).mpr ⟨hj_lt, hw_eq ▸ hw⟩
          let t := ancIdx.idxOf j
          have ht_lt : t < ancIdx.length := List.idxOf_lt_length_iff.mpr hj_in
          have ht_S : t < S.gates.length := hS_len.symm ▸ ht_lt
          have hget : ancIdx[t]'ht_lt = j := List.getElem_idxOf ht_lt
          have hrw : rwW w = S.varCount + t := by simp [rwW, hwn, S, subcircuit, t, j]
          rw [hrw, (evalWire_gate S) hwfS z ht_S]
          have hSg : S.gates[t]'ht_S =
              ⟨(C.gates[j]'hj_lt).op, rwW (C.gates[j]'hj_lt).lhs, rwW (C.gates[j]'hj_lt).rhs⟩ := by
            have h1 := subcircuit_getElem C jG neg ht_lt ht_S
            dsimp only at h1
            rw [h1]
            simp only [hget, getElem!_pos, hj_lt, rwW, ancIdx, wG]
          rw [hSg]
          dsimp only
          have hpins := hpin_in j hj_in
          have hwf_j : (C.gates[j]'hj_lt).lhs < C.varCount + j ∧ (C.gates[j]'hj_lt).rhs < C.varCount + j :=
            hwf.2 ⟨j, hj_lt⟩
          rw [ih _ (by omega) hpins.1, ih _ (by omega) hpins.2]
          conv_rhs => rw [hw_eq, (evalWire_gate C) hwf z hj_lt]
  refine ⟨hwfS, rfl, hsz_eq, hsz_eq.symm ▸ (ancGates_card_le_pow_depth C) hwf wG (by omega), fun z => ?_⟩
  dsimp only [B2Circuit.eval, S, subcircuit, B2Out.eval]
  have h1 := hevalW z wG ((mem_ancWires_self C) wG)
  dsimp only [evalWire, S, subcircuit, rwW, ancIdx, wG] at h1
  rw [h1]; rfl

/-- **DAG Variable-Support Bound (`size + 1` Variables):**
Every well-formed `B2Circuit` `C` of size `r` depends on at most `r + 1` input variables
(`∃ S : Finset (Fin C.varCount), S.card ≤ C.size + 1 ∧ ...`). -/
theorem depends_on_le_size_add_one (C : B2Circuit) (hwf : C.WellFormed) :
    ∃ S : Finset (Fin C.varCount), S.card ≤ C.size + 1 ∧
      ∀ z₁ z₂ : Word, z₁.length = C.varCount → z₂.length = C.varCount →
        (∀ i ∈ S, OracleCircuit.lookup z₁ i.val = OracleCircuit.lookup z₂ i.val) →
        C.eval z₁ = C.eval z₂ := by
  cases ho : C.out with
  | const b =>
      refine ⟨∅, by simp, fun z₁ z₂ _ _ _ => ?_⟩
      simp [B2Circuit.eval, ho, B2Out.eval]
  | wire wOut neg =>
      have hwOut : wOut < C.varCount + C.gates.length := by
        have hco := hwf.1; rw [ho] at hco; exact of_decide_eq_true hco
      by_cases hwn : wOut < C.varCount
      · refine ⟨{⟨wOut, hwn⟩}, by simp, fun z₁ z₂ _ _ hagree => ?_⟩
        dsimp only [B2Circuit.eval]; rw [ho]; dsimp only [B2Out.eval]
        have h1 := (evalWire_input C) z₁ hwn
        have h2 := (evalWire_input C) z₂ hwn
        dsimp only [evalWire] at h1 h2
        rw [h1, h2, hagree ⟨wOut, hwn⟩ (Finset.mem_singleton_self _)]
      · let R := (ancWires C) wOut
        let A := (ancGates C) wOut
        let I : Finset (Fin C.varCount) := Finset.univ.filter fun i : Fin C.varCount => i.val ∈ R
        have hcl := (ancWires_closed C) hwf hwOut
        -- Every wire in `R \ {wOut}` is a pin of some gate in `A`.
        have hpin : ∀ u ∈ R, u ≠ wOut →
            u ∈ A.biUnion (fun j => {(C.gates[j.val]'j.isLt).lhs, (C.gates[j.val]'j.isLt).rhs}) := by
          have haux : ∀ k, ∀ u ∈ reachIterB2 C k {wOut}, u ≠ wOut →
              ∃ j : Fin C.gates.length, C.varCount + j.val ∈ reachIterB2 C k {wOut} ∧
                (u = (C.gates[j.val]'j.isLt).lhs ∨ u = (C.gates[j.val]'j.isLt).rhs) := by
            intro k
            induction k with
            | zero => intro u hu hne; exact absurd (Finset.mem_singleton.mp hu) hne
            | succ k ih =>
                intro u hu hne
                rw [reachIterB2_succ] at hu
                rcases Finset.mem_union.mp hu with hu' | huB
                · obtain ⟨j, hj, hp⟩ := ih u hu' hne
                  exact ⟨j, by rw [reachIterB2_succ]; exact subset_reachStepB2 C _ hj, hp⟩
                · rcases Finset.mem_biUnion.mp huB with ⟨j, hj, hmem⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  refine ⟨j, by rw [reachIterB2_succ]; exact subset_reachStepB2 C _ hj, ?_⟩
                  rcases Finset.mem_insert.mp hmem with rfl | h2
                  · exact Or.inl rfl
                  · exact Or.inr (Finset.mem_singleton.mp h2)
          intro u hu hne
          obtain ⟨j, hj, hlr⟩ := haux _ u hu hne
          refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, ?_⟩
          rcases hlr with rfl | rfl <;> simp
        -- Pin-counting: `I.card + (A.card - 1) ≤ 2 * A.card`, so `I.card ≤ A.card + 1 ≤ C.size + 1`!
        let Iw : Finset Nat := I.image Fin.val
        let Aw : Finset Nat := (A.image (fun j : Fin C.gates.length => C.varCount + j.val)).erase wOut
        have hdisj : Disjoint Iw Aw := by
          rw [Finset.disjoint_left]
          intro u huI huA
          rcases Finset.mem_image.mp huI with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_of_mem_erase huA) with ⟨j, _, heq⟩
          omega
        have hsub_pins : Iw ∪ Aw ⊆
            A.biUnion (fun j => {(C.gates[j.val]'j.isLt).lhs, (C.gates[j.val]'j.isLt).rhs}) := by
          intro u hu
          rcases Finset.mem_union.mp hu with huI | huA
          · rcases Finset.mem_image.mp huI with ⟨i, hi, rfl⟩
            exact hpin i.val (Finset.mem_filter.mp hi).2 (by omega)
          · have hne := Finset.ne_of_mem_erase huA
            rcases Finset.mem_image.mp (Finset.mem_of_mem_erase huA) with ⟨j, hj, rfl⟩
            exact hpin _ (Finset.mem_filter.mp hj).2 hne
        have hcard_Iw : Iw.card = I.card := Finset.card_image_of_injective I Fin.val_injective
        have hcard_Aimg : (A.image (fun j : Fin C.gates.length => C.varCount + j.val)).card = A.card :=
          Finset.card_image_of_injective A (fun a b h => Fin.ext (by omega))
        have hw_in_A : wOut ∈ A.image (fun j : Fin C.gates.length => C.varCount + j.val) := by
          refine Finset.mem_image.mpr ⟨⟨wOut - C.varCount, by omega⟩, ?_, by dsimp; omega⟩
          simp only [A, ancGates, Finset.mem_filter, Finset.mem_univ, true_and]
          have : C.varCount + (wOut - C.varCount) = wOut := by omega
          rw [this]; exact (mem_ancWires_self C) wOut
        have hcard_Aw : Aw.card = A.card - 1 := by
          dsimp only [Aw]; rw [Finset.card_erase_of_mem hw_in_A, hcard_Aimg]
        have hA_pos : 1 ≤ A.card := by rw [← hcard_Aimg]; exact Finset.card_pos.mpr ⟨wOut, hw_in_A⟩
        have hA_le : A.card ≤ C.size := by
          calc A.card ≤ (Finset.univ : Finset (Fin C.gates.length)).card := Finset.card_le_univ _
            _ = C.size := by simp [B2Circuit.size]
        have hpins_card :
            (A.biUnion (fun j => {(C.gates[j.val]'j.isLt).lhs, (C.gates[j.val]'j.isLt).rhs})).card ≤
              2 * A.card := by
          calc
            _ ≤ ∑ j ∈ A, ({(C.gates[j.val]'j.isLt).lhs, (C.gates[j.val]'j.isLt).rhs} : Finset Nat).card :=
              Finset.card_biUnion_le
            _ ≤ ∑ _j ∈ A, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
            _ = 2 * A.card := by simp [Nat.mul_comm]
        have hI_le : I.card ≤ C.size + 1 := by
          have h1 : I.card + (A.card - 1) = (Iw ∪ Aw).card := by
            rw [Finset.card_union_of_disjoint hdisj, hcard_Iw, hcard_Aw]
          have h2 : (Iw ∪ Aw).card ≤ 2 * A.card := (Finset.card_le_card hsub_pins).trans hpins_card
          omega
        refine ⟨I, hI_le, fun z₁ z₂ _ _ hagree => ?_⟩
        -- By strong induction on `u`, `u ∈ R → (evalWire C) z₁ u = (evalWire C) z₂ u`.
        have heq_wire : ∀ u, u ∈ R → (evalWire C) z₁ u = (evalWire C) z₂ u := by
          intro u
          induction u using Nat.strongRecOn with
          | ind u ih =>
              intro hu
              by_cases hun : u < C.varCount
              · rw [(evalWire_input C) z₁ hun, (evalWire_input C) z₂ hun]
                exact hagree ⟨u, hun⟩ (by simp [I, hu])
              · have hu_le := reachIterB2_le_self hwf (C.varCount + C.gates.length) hwOut u hu
                let j := u - C.varCount
                have hj : j < C.gates.length := by omega
                have hu_eq : u = C.varCount + j := by omega
                have hsub : {(C.gates[j]'hj).lhs, (C.gates[j]'hj).rhs} ⊆ reachStepB2 C R := by
                  have hmemF : (⟨j, hj⟩ : Fin C.gates.length) ∈
                      (Finset.univ.filter fun t : Fin C.gates.length => C.varCount + t.val ∈ R) := by
                    simp [hu_eq ▸ hu]
                  refine (Finset.subset_biUnion_of_mem
                    (fun t : Fin C.gates.length => {(C.gates[t.val]'t.isLt).lhs, (C.gates[t.val]'t.isLt).rhs})
                    hmemF).trans Finset.subset_union_right
                rw [hcl] at hsub
                have hwf_j : (C.gates[j]'hj).lhs < C.varCount + j ∧ (C.gates[j]'hj).rhs < C.varCount + j :=
                  hwf.2 ⟨j, hj⟩
                rw [hu_eq, (evalWire_gate C) hwf z₁ hj, (evalWire_gate C) hwf z₂ hj,
                  ih _ (by omega) (hsub (by simp)), ih _ (by omega) (hsub (by simp))]
        dsimp only [B2Circuit.eval]; rw [ho]; dsimp only [B2Out.eval]
        have h1 := heq_wire wOut ((mem_ancWires_self C) wOut)
        dsimp only [evalWire] at h1
        rw [h1]

/-- Helper: pointwise shifted lookup for `B2Circuit.removeGate`. -/
private theorem lookup_shift_eq_b2 {k : Nat} {v₁ v₂ : Word}
    (hl1 : k ≤ v₁.length) (hl2 : v₂.length = v₁.length + 1)
    (hagree : ∀ w < v₁.length, OracleCircuit.lookup v₁ w =
      OracleCircuit.lookup v₂ (if w < k then w else w + 1))
    {w : Nat} (hne : w ≠ k) :
    OracleCircuit.lookup v₁ (if w < k then w else w - 1) = OracleCircuit.lookup v₂ w := by
  by_cases hlt : w < k
  · simp only [hlt, ↓reduceIte]
    simpa only [hlt, ↓reduceIte] using hagree w (Nat.lt_of_lt_of_le hlt hl1)
  · simp only [hlt, ↓reduceIte]
    have hgt : k < w := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
    by_cases hwb : w < v₂.length
    · have ha := hagree (w - 1) (by omega)
      have hnot : ¬ (w - 1 < k) := by omega
      simp only [hnot, ↓reduceIte] at ha
      rwa [Nat.sub_add_cancel (by omega)] at ha
    · have hge1 : v₁.length ≤ w - 1 := by omega
      simp only [OracleCircuit.lookup, List.getElem?_eq_none hge1,
        List.getElem?_eq_none (Nat.le_of_not_lt hwb)]

/-- **Pointwise `B2Circuit.removeGate` Wire & Evaluation Preservation:**
For a single fixed input `z` (for example on `{z | G(z) = b}`), if `rep` evaluates to the same bit
as wire `C.varCount + j` on `z`, then `C.removeGate j rep` agrees with `C` on all wires
`< C.varCount + j` and on the circuit output `C.eval z`. -/
theorem removeGate_evalWire_at_z (C : B2Circuit)
    {j : Nat} (hj : j < C.gates.length) {rep : B2Out}
    (hrep : rep.valid (C.varCount + j) = true)
    (z : Word)
    (heq_z : rep.eval (evalB2Gates C.gates (padInput C.varCount z)) =
      (evalWire C) z (C.varCount + j)) :
    (∀ w < C.varCount + j, evalWire (C.removeGate j rep) z w = (evalWire C) z w) ∧
    (C.removeGate j rep).eval z = C.eval z := by
  let k := C.varCount + j
  let pfx := evalB2Gates (C.gates.take j) (padInput C.varCount z)
  have hpfx_len : pfx.length = k := by
    dsimp only [pfx, k]
    rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt hj)]
  have hsp : C.gates = (C.gates.take j ++ [C.gates[j]'hj]) ++ C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1
    simpa only [List.append_assoc, List.singleton_append] using h1.symm
  let vj := (C.gates[j]'hj).op.eval (OracleCircuit.lookup pfx (C.gates[j]'hj).lhs)
    (OracleCircuit.lookup pfx (C.gates[j]'hj).rhs)
  have hR : evalB2Gates C.gates (padInput C.varCount z) =
      evalB2Gates (C.gates.drop (j + 1)) (pfx ++ [vj]) := by
    conv_lhs => rw [hsp]
    rw [evalB2Gates_append, evalB2Gates_append]
    rfl
  have hrep_pfx : rep.eval pfx = vj := by
    have h1 : (evalWire C) z k = vj := by
      dsimp only [evalWire]
      rw [hR, evalB2Gates_prefix _ _ (by simp [hpfx_len]), lookup_append_singleton_eq hpfx_len]
    have h2 : rep.eval (evalB2Gates C.gates (padInput C.varCount z)) = rep.eval pfx := by
      cases rep with
      | const _ => rfl
      | wire w sgn =>
          have hw : w < k := of_decide_eq_true hrep
          dsimp only [B2Out.eval]
          rw [hR, evalB2Gates_prefix _ _ (by simp [hpfx_len]; omega),
            lookup_append_left_lt (hpfx_len.symm ▸ hw)]
    rw [← h2, heq_z, h1]
  have hstep_gate : ∀ (g : B2Gate) (v₁ v₂ : Word),
      k ≤ v₁.length → v₂.length = v₁.length + 1 →
      rep.eval v₁ = OracleCircuit.lookup v₂ k →
      (∀ w < v₁.length, OracleCircuit.lookup v₁ w =
        OracleCircuit.lookup v₂ (if w < k then w else w + 1)) →
      (substWireInGate k rep g).op.eval
        (OracleCircuit.lookup v₁ (substWireInGate k rep g).lhs)
        (OracleCircuit.lookup v₁ (substWireInGate k rep g).rhs) =
      g.op.eval (OracleCircuit.lookup v₂ g.lhs) (OracleCircuit.lookup v₂ g.rhs) := by
    intro g v₁ v₂ hkv1 hv2 hrepv hagree
    cases rep with
    | const b =>
        dsimp only [B2Out.eval] at hrepv
        dsimp only [substWireInGate]
        by_cases hl : g.lhs = k <;> by_cases hr : g.rhs = k
        · simp only [hl, hr, and_self, ↓reduceIte, B2Op.eval_constOp]; rw [← hrepv]
        · simp only [hl, hr, and_false, ↓reduceIte, B2Op.eval_fixLeft]
          rw [← hrepv, lookup_shift_eq_b2 hkv1 hv2 hagree hr]
        · simp only [hl, hr, false_and, ↓reduceIte, B2Op.eval_fixRight]
          rw [← hrepv, lookup_shift_eq_b2 hkv1 hv2 hagree hl]
        · simp only [hl, hr, false_and, ↓reduceIte]
          rw [lookup_shift_eq_b2 hkv1 hv2 hagree hl, lookup_shift_eq_b2 hkv1 hv2 hagree hr]
    | wire w sgn =>
        dsimp only [B2Out.eval] at hrepv
        dsimp only [substWireInGate]
        have hfl : ∀ (op : B2Op) (p x y : Bool), (if p then op.flipLeft else op).eval x y =
            op.eval (if p then !x else x) y := fun op p x y => by cases p <;> simp
        have hfr : ∀ (op : B2Op) (p x y : Bool), (if p then op.flipRight else op).eval x y =
            op.eval x (if p then !y else y) := fun op p x y => by cases p <;> simp
        rw [hfr, hfl]
        have hpin_eq : ∀ u,
            (if decide (u = k) && sgn then !OracleCircuit.lookup v₁ (if u = k then w else if u < k then u else u - 1)
             else OracleCircuit.lookup v₁ (if u = k then w else if u < k then u else u - 1)) =
            OracleCircuit.lookup v₂ u := by
          intro u
          by_cases huk : u = k
          · subst huk
            simp only [decide_true, Bool.true_and, ↓reduceIte]
            rw [← hrepv]; cases sgn <;> simp
          · simp only [huk, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact lookup_shift_eq_b2 hkv1 hv2 hagree huk
        rw [hpin_eq g.lhs, hpin_eq g.rhs]
  have hind : ∀ (tail : List B2Gate) (v₁ v₂ : Word),
      k ≤ v₁.length → v₂.length = v₁.length + 1 →
      rep.eval v₁ = OracleCircuit.lookup v₂ k →
      (∀ w < v₁.length, OracleCircuit.lookup v₁ w =
        OracleCircuit.lookup v₂ (if w < k then w else w + 1)) →
      let r₁ := evalB2Gates (tail.map (substWireInGate k rep)) v₁
      let r₂ := evalB2Gates tail v₂
      r₁.length = v₁.length + tail.length ∧ r₂.length = v₂.length + tail.length ∧
      OracleCircuit.lookup r₂ k = OracleCircuit.lookup v₂ k ∧
      (∀ w < r₁.length, OracleCircuit.lookup r₁ w =
        OracleCircuit.lookup r₂ (if w < k then w else w + 1)) := by
    intro tail
    induction tail with
    | nil => intro v₁ v₂ _ _ _ hag; exact ⟨rfl, rfl, rfl, hag⟩
    | cons g gs ih =>
        intro v₁ v₂ hkv1 hv2 hrepv hag
        let b₁ := (substWireInGate k rep g).op.eval
          (OracleCircuit.lookup v₁ (substWireInGate k rep g).lhs)
          (OracleCircuit.lookup v₁ (substWireInGate k rep g).rhs)
        let b₂ := g.op.eval (OracleCircuit.lookup v₂ g.lhs) (OracleCircuit.lookup v₂ g.rhs)
        have hbit : b₁ = b₂ := hstep_gate g v₁ v₂ hkv1 hv2 hrepv hag
        have hkv1' : k ≤ (v₁ ++ [b₁]).length := by simp; omega
        have hv2' : (v₂ ++ [b₂]).length = (v₁ ++ [b₁]).length + 1 := by simp [hv2]
        have hrep' : rep.eval (v₁ ++ [b₁]) = OracleCircuit.lookup (v₂ ++ [b₂]) k := by
          rw [lookup_append_left_lt (by rw [hv2]; omega), ← hrepv]
          cases rep with
          | const _ => rfl
          | wire w sgn =>
              dsimp only [B2Out.eval]
              rw [lookup_append_left_lt (Nat.lt_of_lt_of_le (of_decide_eq_true hrep) hkv1)]
        have hag' : ∀ w < (v₁ ++ [b₁]).length,
            OracleCircuit.lookup (v₁ ++ [b₁]) w =
              OracleCircuit.lookup (v₂ ++ [b₂]) (if w < k then w else w + 1) := by
          intro w hw
          rw [List.length_append, List.length_singleton] at hw
          by_cases hlast : w = v₁.length
          · subst hlast
            simp only [Nat.not_lt_of_ge hkv1, ↓reduceIte]
            rw [lookup_append_singleton_eq rfl, lookup_append_singleton_eq hv2, hbit]
          · have hlt : w < v₁.length := by omega
            have hlt2 : (if w < k then w else w + 1) < v₂.length := by rw [hv2]; split_ifs <;> omega
            rw [lookup_append_left_lt hlt, lookup_append_left_lt hlt2]
            exact hag w hlt
        rcases ih (v₁ ++ [b₁]) (v₂ ++ [b₂]) hkv1' hv2' hrep' hag' with ⟨hl1, hl2, hlk, hag2⟩
        refine ⟨?_, ?_, ?_, hag2⟩
        · rw [List.map_cons]; dsimp only [evalB2Gates]; rw [hl1]; simp; omega
        · dsimp only [evalB2Gates]; rw [hl2]; simp; omega
        · dsimp only [evalB2Gates]; rw [hlk, lookup_append_left_lt (by rw [hv2]; omega)]
  have hbase_rep : rep.eval pfx = OracleCircuit.lookup (pfx ++ [vj]) k := by
    rw [lookup_append_singleton_eq hpfx_len, hrep_pfx]
  rcases hind (C.gates.drop (j + 1)) pfx (pfx ++ [vj]) (Nat.le_of_eq hpfx_len.symm)
      (by simp) hbase_rep
      (fun w hw => by
        have hwk : w < k := hpfx_len ▸ hw
        simp only [hwk, ↓reduceIte]
        exact (lookup_append_left_lt hw).symm) with
    ⟨hl1, hl2, hlk, hagree⟩
  have hL : evalB2Gates (C.removeGate j rep).gates (padInput (C.removeGate j rep).varCount z) =
      evalB2Gates ((C.gates.drop (j + 1)).map (substWireInGate k rep)) pfx := by
    dsimp only [B2Circuit.removeGate]; rw [evalB2Gates_append]
  have hlen1 : (evalB2Gates ((C.gates.drop (j + 1)).map (substWireInGate k rep)) pfx).length =
      k + (C.gates.drop (j + 1)).length := by rw [hl1, hpfx_len]
  have hlen2 : (evalB2Gates (C.gates.drop (j + 1)) (pfx ++ [vj])).length =
      (evalB2Gates ((C.gates.drop (j + 1)).map (substWireInGate k rep)) pfx).length + 1 := by
    rw [hl1, hl2, List.length_append, List.length_singleton]; omega
  refine ⟨?_, ?_⟩
  · intro w hw
    dsimp only [evalWire]
    rw [hL, hR]
    have hwk : w < k := hw
    simpa only [hwk, ↓reduceIte] using hagree w (by rw [hlen1]; omega)
  · dsimp only [B2Circuit.eval]
    rw [hL, hR]
    dsimp only [B2Circuit.removeGate]
    cases ho : C.out with
    | const _ => rfl
    | wire idx neg =>
        dsimp only [substWireInOut]
        by_cases heq : idx = k
        · have heq' : idx = C.varCount + j := heq
          simp only [heq', ↓reduceIte]
          dsimp only [B2Out.eval]
          change (B2Out.applyNeg neg rep).eval
              (evalB2Gates ((C.gates.drop (j + 1)).map (substWireInGate k rep)) pfx) =
            xor (OracleCircuit.lookup (evalB2Gates (C.gates.drop (j + 1)) (pfx ++ [vj])) k) neg
          rw [hlk, lookup_append_singleton_eq hpfx_len, ← hrep_pfx]
          cases rep with
          | const _ => rfl
          | wire w sgn =>
              dsimp only [B2Out.applyNeg, B2Out.eval]
              rw [evalB2Gates_prefix _ pfx (hpfx_len.symm ▸ of_decide_eq_true hrep)]
              cases OracleCircuit.lookup pfx w <;> cases sgn <;> cases neg <;> rfl
        · have heq' : idx ≠ C.varCount + j := heq
          simp only [heq', ↓reduceIte, B2Out.eval]
          have hsh := lookup_shift_eq_b2 (by rw [hlen1]; omega) hlen2 hagree heq
          dsimp only [k] at hsh
          rw [hsh]

/-- **Multi-Successor Constant-Elimination Drop:**
In a well-formed circuit `C` where every gate in `C.gates` is non-degenerate (`C.nonDegenerateCount = C.size`),
removing gate `j` with `.const b` drops `nonDegenerateCount` by at least `1 + gateRefCount C (n + j)`! -/
theorem nonDegenerateCount_removeGate_const_all (C : B2Circuit) (hwf : C.WellFormed)
    (_hnd : ∀ g ∈ C.gates, g.op.isDegenerate = false)
    {j : Nat} (hj : j < C.gates.length) (b : Bool) :
    (C.removeGate j (.const b)).nonDegenerateCount + 1 + gateRefCount C (C.varCount + j) ≤ C.size := by
  let k := C.varCount + j
  have hsp : C.gates = C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1; exact h1.symm
  -- No gate in `C.gates.take (j + 1)` reads wire `k` (by well-formedness).
  have hno_pre : ∀ g ∈ C.gates.take j, g.lhs ≠ k ∧ g.rhs ≠ k := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    rw [List.getElem_take]
    have hi_lt : i < j := by rw [List.length_take] at hi; omega
    have hwf_i : (C.gates[i]'(Nat.lt_trans hi_lt hj)).lhs < C.varCount + i ∧
        (C.gates[i]'(Nat.lt_trans hi_lt hj)).rhs < C.varCount + i :=
      hwf.2 ⟨i, Nat.lt_trans hi_lt hj⟩
    exact ⟨by omega, by omega⟩
  have hno_j : (C.gates[j]'hj).lhs ≠ k ∧ (C.gates[j]'hj).rhs ≠ k := by
    have hwf_j : (C.gates[j]'hj).lhs < C.varCount + j ∧ (C.gates[j]'hj).rhs < C.varCount + j :=
      hwf.2 ⟨j, hj⟩
    exact ⟨by omega, by omega⟩
  have href_eq : gateRefCount C k =
      ((C.gates.drop (j + 1)).filter fun g => decide (g.lhs = k ∨ g.rhs = k)).length := by
    dsimp only [gateRefCount]
    conv_lhs => rw [hsp, List.filter_append, List.filter_cons, List.length_append]
    have hpre0 : ((C.gates.take j).filter fun g => decide (g.lhs = k ∨ g.rhs = k)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro g hg; obtain ⟨hl, hr⟩ := hno_pre g hg; simp [hl, hr]
    have hjf : decide ((C.gates[j]'hj).lhs = k ∨ (C.gates[j]'hj).rhs = k) = false := by
      simp [hno_j.1, hno_j.2]
    rw [hpre0, hjf]; simp
  have htail_drop : ∀ (xs : List B2Gate),
      ((xs.map (substWireInGate k (.const b))).filter fun g => !g.op.isDegenerate).length +
      (xs.filter fun g => decide (g.lhs = k ∨ g.rhs = k)).length ≤ xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons g gs ih =>
        simp only [List.map_cons, List.filter_cons, List.length_cons]
        by_cases hor : g.lhs = k ∨ g.rhs = k
        · have hdeg : (substWireInGate k (.const b) g).op.isDegenerate = true := by
            dsimp only [substWireInGate]
            by_cases hl : g.lhs = k <;> by_cases hr : g.rhs = k
            · simp only [hl, hr, and_self, ↓reduceIte]
              cases g.op.eval b b <;> decide
            · simp only [hl, hr, and_false, ↓reduceIte]; exact B2Op.fixLeft_isDegenerate _ _
            · simp only [hl, hr, false_and, ↓reduceIte]; exact B2Op.fixRight_isDegenerate _ _
            · rcases hor with h | h <;> [exact absurd h hl; exact absurd h hr]
          have hdec : decide (g.lhs = k ∨ g.rhs = k) = true := decide_eq_true hor
          rw [hdec]
          simp only [hdeg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        · have hdec : decide (g.lhs = k ∨ g.rhs = k) = false := decide_eq_false hor
          rw [hdec]
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hdg : (substWireInGate k (.const b) g).op.isDegenerate
          · simp only [Bool.not_false, ↓reduceIte, List.length_cons]; omega
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega
  dsimp only [B2Circuit.nonDegenerateCount, B2Circuit.removeGate, B2Circuit.size]
  rw [List.filter_append, List.length_append]
  have htake_le : ((C.gates.take j).filter fun g => !g.op.isDegenerate).length ≤ j := by
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
  have htd := htail_drop (C.gates.drop (j + 1))
  rw [List.length_drop] at htd
  dsimp only [k] at href_eq htd
  rw [href_eq]
  omega

/-- Clean sole-user wire-use annihilation for internal gates (`1 ≤ w < C.varCount + j`). -/
theorem wireUses_zero_after_remove_const_sole_user {C : B2Circuit}
    {j w : Nat} (hj : j < C.gates.length) (hw_pos : 1 ≤ w) (hw_lt : w < C.varCount + j) (b : Bool)
    (hsole : wireUses C w = 1)
    (hj_reads : (C.gates[j]'hj).lhs = w ∨ (C.gates[j]'hj).rhs = w) :
    wireUses (C.removeGate j (.const b)) w = 0 := by
  have hsp : C.gates = C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1; exact h1.symm
  have hcontrib : 1 ≤ (if (C.gates[j]'hj).lhs = w then 1 else 0) +
      (if (C.gates[j]'hj).rhs = w then 1 else 0) := by
    rcases hj_reads with h | h <;> simp [h]
  dsimp only [wireUses] at hsole
  rw [hsp, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hsole
  have htake0 : (List.map (fun g : B2Gate => (if g.lhs = w then 1 else 0) +
      (if g.rhs = w then 1 else 0)) (C.gates.take j)).sum = 0 := by omega
  have hdrop0 : (List.map (fun g : B2Gate => (if g.lhs = w then 1 else 0) +
      (if g.rhs = w then 1 else 0)) (C.gates.drop (j + 1))).sum = 0 := by omega
  have hout0 : ∀ idx neg, C.out = .wire idx neg → idx ≠ w := by
    intro idx neg ho heq
    rw [ho, heq] at hsole
    simp only [↓reduceIte] at hsole
    omega
  let k := C.varCount + j
  have hsh_ne : ∀ u, u ≠ k → u ≠ w → (if u < k then u else u - 1) ≠ w := by
    intro u huk hu; dsimp only [k] at huk ⊢; split_ifs <;> omega
  have hdrop_map0 : (List.map (fun g : B2Gate => (if g.lhs = w then 1 else 0) +
      (if g.rhs = w then 1 else 0))
      ((C.gates.drop (j + 1)).map (substWireInGate k (.const b)))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨g', hg', rfl⟩
    rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
    have hle : (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) ≤
        (List.map (fun g1 : B2Gate => (if g1.lhs = w then 1 else 0) +
          (if g1.rhs = w then 1 else 0)) (C.gates.drop (j + 1))).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨g, hg, rfl⟩)
    have hgl : g.lhs ≠ w := fun h => by rw [h] at hle; simp only [↓reduceIte] at hle; omega
    have hgr : g.rhs ≠ w := fun h => by rw [h] at hle; simp only [↓reduceIte] at hle; omega
    dsimp only [substWireInGate]
    by_cases h1 : g.lhs = k <;> by_cases h2 : g.rhs = k <;>
      simp [h1, h2, show (0 : Nat) ≠ w by omega, hsh_ne g.lhs, hsh_ne g.rhs, hgl, hgr]
  dsimp only [wireUses, B2Circuit.removeGate]
  rw [List.map_append, List.sum_append, htake0, hdrop_map0]
  cases ho : C.out with
  | const _ => rfl
  | wire idx neg =>
      have hne : idx ≠ w := hout0 idx neg ho
      dsimp only [substWireInOut]
      by_cases hik : idx = C.varCount + j
      · simp [hik, B2Out.applyNeg]
      · have hsh := hsh_ne idx hik hne
        dsimp only [k] at hsh
        simp [hik, hsh]

/-- Exact same sole-user preservation lemma for keeping an earlier `wireUses w = 1` intact across
removing a later gate `j` that does NOT read `w` (`1 ≤ w < C.varCount + j`). -/
theorem wireUses_keep_after_remove_const {C : B2Circuit}
    {j w jU : Nat} (hj : j < C.gates.length) (hw_pos : 1 ≤ w) (hw_lt : w < C.varCount + j) (b : Bool)
    (_hj_neL : (C.gates[j]'hj).lhs ≠ w) (_hj_neR : (C.gates[j]'hj).rhs ≠ w)
    (hsole : wireUses C w = 1)
    (hjU : jU < j) (hU_reads : (C.gates[jU]'(by omega)).lhs = w ∨ (C.gates[jU]'(by omega)).rhs = w) :
    wireUses (C.removeGate j (.const b)) w = 1 := by
  have hU_contrib : 1 ≤ (if (C.gates[jU]'(by omega)).lhs = w then 1 else 0) +
      (if (C.gates[jU]'(by omega)).rhs = w then 1 else 0) := by
    rcases hU_reads with h | h <;> simp [h]
  have hU_mem : C.gates[jU]'(by omega) ∈ C.gates.take j := by
    let tk := C.gates.take j
    have htk : jU < tk.length := by dsimp only [tk]; rw [List.length_take]; omega
    have h1 : tk[jU]'htk = C.gates[jU]'(by omega) := List.getElem_take
    rw [← h1]; exact List.getElem_mem htk
  have htake_ge : 1 ≤ (List.map (fun g : B2Gate => (if g.lhs = w then 1 else 0) +
      (if g.rhs = w then 1 else 0)) (C.gates.take j)).sum :=
    le_trans hU_contrib (List.le_sum_of_mem (List.mem_map.mpr ⟨_, hU_mem, rfl⟩))
  have hsp : C.gates = C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1; exact h1.symm
  dsimp only [wireUses] at hsole
  rw [hsp, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hsole
  have htake_eq : (List.map (fun g : B2Gate => (if g.lhs = w then 1 else 0) +
      (if g.rhs = w then 1 else 0)) (C.gates.take j)).sum = 1 := by omega
  have hdrop0 : (List.map (fun g : B2Gate => (if g.lhs = w then 1 else 0) +
      (if g.rhs = w then 1 else 0)) (C.gates.drop (j + 1))).sum = 0 := by omega
  have hout0 : ∀ idx neg, C.out = .wire idx neg → idx ≠ w := by
    intro idx neg ho heq
    rw [ho, heq] at hsole
    simp only [↓reduceIte] at hsole
    omega
  let k := C.varCount + j
  have hsh_ne : ∀ u, u ≠ k → u ≠ w → (if u < k then u else u - 1) ≠ w := by
    intro u huk hu; dsimp only [k] at huk ⊢; split_ifs <;> omega
  have hdrop_map0 : (List.map (fun g : B2Gate => (if g.lhs = w then 1 else 0) +
      (if g.rhs = w then 1 else 0))
      ((C.gates.drop (j + 1)).map (substWireInGate k (.const b)))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨g', hg', rfl⟩
    rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
    have hle : (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) ≤
        (List.map (fun g1 : B2Gate => (if g1.lhs = w then 1 else 0) +
          (if g1.rhs = w then 1 else 0)) (C.gates.drop (j + 1))).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨g, hg, rfl⟩)
    have hgl : g.lhs ≠ w := fun h => by rw [h] at hle; simp only [↓reduceIte] at hle; omega
    have hgr : g.rhs ≠ w := fun h => by rw [h] at hle; simp only [↓reduceIte] at hle; omega
    dsimp only [substWireInGate]
    by_cases h1 : g.lhs = k <;> by_cases h2 : g.rhs = k <;>
      simp [h1, h2, show (0 : Nat) ≠ w by omega, hsh_ne g.lhs, hsh_ne g.rhs, hgl, hgr]
  dsimp only [wireUses, B2Circuit.removeGate]
  rw [List.map_append, List.sum_append, htake_eq, hdrop_map0]
  cases ho : C.out with
  | const _ => rfl
  | wire idx neg =>
      have hne : idx ≠ w := hout0 idx neg ho
      dsimp only [substWireInOut]
      by_cases hik : idx = C.varCount + j
      · simp [hik, B2Out.applyNeg]
      · have hsh := hsh_ne idx hik hne
        dsimp only [k] at hsh
        simp [hik, hsh]

/-- **Unique Forcing Characterization of `isAndType` Operations (`8` operations):**
Every AND-type `B2Op` has a unique forcing output value `bF` attained on a unique input pair
`(aF, dF)`, i.e., `op.eval a d = bF ↔ (a = aF ∧ d = dF)`. -/
theorem b2Op_isAndType_unique_forcing {op : B2Op} (h : op.isAndType = true) :
    ∃ aF dF bF : Bool, ∀ a d : Bool, op.eval a d = bF ↔ (a = aF ∧ d = dF) := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> intro h
  all_goals first
    | (exfalso; revert h; decide)
    | (refine ⟨false, false, false, ?_⟩; decide)
    | (refine ⟨false, false, true,  ?_⟩; decide)
    | (refine ⟨false, true,  false, ?_⟩; decide)
    | (refine ⟨false, true,  true,  ?_⟩; decide)
    | (refine ⟨true,  false, false, ?_⟩; decide)
    | (refine ⟨true,  false, true,  ?_⟩; decide)
    | (refine ⟨true,  true,  false, ?_⟩; decide)
    | (refine ⟨true,  true,  true,  ?_⟩; decide)

/-- **Case 2.2.2 Double-Constant Cascaded Elimination (`≥ 5` Gates Dropped):**
Given `jA < jB` in a well-formed circuit `C` where every gate is non-degenerate, `B` has
`≥ 2` successor gates, `A` has a successor gate `jU ≠ jB` that does NOT read `B`, removing `jB`
with `.const bF` and then `jA` with `.const aF` drops `nonDegenerateCount` by at least `5`, so
`((C.removeGate jB (.const bF)).removeGate jA (.const aF)).simplify.size + 5 ≤ C.size`! -/
theorem cascaded_elim_case_2_2_2 {C : B2Circuit} (hwf : C.WellFormed)
    (hnd : ∀ g ∈ C.gates, g.op.isDegenerate = false)
    {jA jB jU : Nat} (hjA : jA < C.gates.length) (hjB : jB < C.gates.length)
    (hjU : jU < C.gates.length) (hjAB : jA < jB)
    (hB_ref2 : 2 ≤ gateRefCount C (C.varCount + jB))
    (hjU_ne_B : jU ≠ jB)
    (hU_reads_A : (C.gates[jU]'hjU).lhs = C.varCount + jA ∨ (C.gates[jU]'hjU).rhs = C.varCount + jA)
    (hU_not_B : (C.gates[jU]'hjU).lhs ≠ C.varCount + jB ∧ (C.gates[jU]'hjU).rhs ≠ C.varCount + jB)
    (bF aF : Bool) :
    let C1 := C.removeGate jB (.const bF)
    let C2 := C1.removeGate jA (.const aF)
    C2.WellFormed ∧ C2.simplify.size + 5 ≤ C.size := by
  dsimp only
  let C1 := C.removeGate jB (.const bF)
  have hC1_wf : C1.WellFormed := C.removeGate_wellFormed hwf hjB (by simp [B2Out.valid])
  have hC1_sz : C1.size + 1 = C.size := C.removeGate_size hjB (.const bF)
  have hjA1 : jA < C1.gates.length := by dsimp only [B2Circuit.size] at hC1_sz; omega
  have hC1_nd : C1.nonDegenerateCount + 3 ≤ C.size := by
    have h1 := (nonDegenerateCount_removeGate_const_all C) hwf hnd hjB bF
    dsimp only [C1]
    omega
  -- Gate `jA` is untouched in `C1` (still non-degenerate!).
  have hrem_lt : ∀ (i0 : Nat) (hi0 : i0 < jB) (hi' : i0 < C1.gates.length),
      C1.gates[i0]'hi' = C.gates[i0]'(Nat.lt_trans hi0 hjB) := by
    intro i0 hi0 hi'
    let tk := C.gates.take jB
    have htk : i0 < tk.length := by dsimp only [tk]; rw [List.length_take]; omega
    let gs' := tk ++ (C.gates.drop (jB + 1)).map (substWireInGate (C.varCount + jB) (.const bF))
    have h1 : gs'[i0]'hi' = tk[i0]'htk := List.getElem_append_left htk
    exact h1.trans List.getElem_take
  have hgA1 : C1.gates[jA]'hjA1 = C.gates[jA]'hjA := hrem_lt jA hjAB hjA1
  have hnd_A1 : (C1.gates[jA]'hjA1).op.isDegenerate = false := by
    rw [hgA1]; exact hnd _ (List.getElem_mem hjA)
  -- Locate the image `jU1` of `jU` in `C1`: `jU1 > jA`, non-degenerate, and reads `C.varCount + jA`!
  have hjA_lt_jU : jA < jU := by
    have hwfU : (C.gates[jU]'hjU).lhs < C.varCount + jU ∧ (C.gates[jU]'hjU).rhs < C.varCount + jU :=
      hwf.2 ⟨jU, hjU⟩
    rcases hU_reads_A with h | h <;> omega
  let jU1 := if jU < jB then jU else jU - 1
  have hjU1_lt : jU1 < C1.gates.length := by
    dsimp only [jU1, B2Circuit.size] at hC1_sz ⊢; split_ifs <;> omega
  have hjA_lt_jU1 : jA < jU1 := by dsimp only [jU1]; split_ifs <;> omega
  have hU1_props : (C1.gates[jU1]'hjU1_lt).op.isDegenerate = false ∧
      ((C1.gates[jU1]'hjU1_lt).lhs = C1.varCount + jA ∨
       (C1.gates[jU1]'hjU1_lt).rhs = C1.varCount + jA) := by
    by_cases hUB : jU < jB
    · have hjU1_eq : jU1 = jU := by simp [jU1, hUB]
      have hgU1 : C1.gates[jU1]'hjU1_lt = C.gates[jU]'hjU := by
        have h1 := hrem_lt jU1 (by omega) hjU1_lt
        simpa only [hjU1_eq] using h1
      rw [hgU1]
      exact ⟨hnd _ (List.getElem_mem hjU), hU_reads_A⟩
    · have hgt : jB < jU := by omega
      have hjU1_eq : jU1 = jU - 1 := by simp [jU1, hUB]
      have hgU1 : C1.gates[jU1]'hjU1_lt =
          substWireInGate (C.varCount + jB) (.const bF) (C.gates[jU]'hjU) := by
        let tk := C.gates.take jB
        let drp := C.gates.drop (jB + 1)
        let mp := drp.map (substWireInGate (C.varCount + jB) (.const bF))
        have htk : tk.length = jB := List.length_take_of_le (Nat.le_of_lt hjB)
        let gs' := tk ++ mp
        have hmp_lt : jU1 - tk.length < mp.length := by
          dsimp only [mp, drp]; rw [List.length_map, List.length_drop, htk]; omega
        have hdrp_lt : jU1 - tk.length < drp.length := by
          dsimp only [drp]; rw [List.length_drop, htk]; omega
        have h1 : gs'[jU1]'hjU1_lt = mp[jU1 - tk.length]'hmp_lt :=
          List.getElem_append_right (by rw [htk]; omega)
        have h2 : mp[jU1 - tk.length]'hmp_lt =
            substWireInGate (C.varCount + jB) (.const bF) (drp[jU1 - tk.length]'hdrp_lt) := by
          dsimp only [mp]; rw [List.getElem_map]
        have h3 : drp[jU1 - tk.length]'hdrp_lt =
            C.gates[jB + 1 + (jU1 - tk.length)]'(by rw [htk]; omega) := List.getElem_drop
        have hidx : jB + 1 + (jU1 - tk.length) = jU := by rw [htk, hjU1_eq]; omega
        change gs'[jU1]'hjU1_lt = substWireInGate (C.varCount + jB) (.const bF) (C.gates[jU]'hjU)
        rw [h1, h2, h3]
        congr 1; simp only [hidx]
      rw [hgU1]
      dsimp only [substWireInGate]
      simp only [hU_not_B.1, hU_not_B.2, false_and, ↓reduceIte]
      refine ⟨hnd _ (List.getElem_mem hjU), ?_⟩
      rcases hU_reads_A with hl | hr
      · left; simp [hl, show C.varCount + jA < C.varCount + jB by omega]; rfl
      · right; simp [hr, show C.varCount + jA < C.varCount + jB by omega]; rfl
  let C2 := C1.removeGate jA (.const aF)
  have hC2_wf : C2.WellFormed := C1.removeGate_wellFormed hC1_wf hjA1 (by simp [B2Out.valid])
  have hdrop2 := C1.nonDegenerateCount_removeGate_const_reads hjA1 hjA_lt_jU1 hjU1_lt aF
    hU1_props.1 hU1_props.2
  rw [hnd_A1] at hdrop2
  simp only [Bool.false_eq_true, ↓reduceIte] at hdrop2
  have hsimp := C2.simplify_size_le_nonDegenerate
  dsimp only [C2] at hsimp
  exact ⟨hC2_wf, by dsimp only [C1] at hsimp hdrop2 hC1_nd ⊢; omega⟩

/-! ## Section 4: Constructive Paired-Coordinate `≤ 2^{m - 1}`-Clause `m`-CNF Conversion -/

/-- A Boolean literal `(var, neg)` evaluating on `z : Word` to `xor (lookup z var) neg`
(`neg = false` is `x_var`, `neg = true` is `¬x_var`). -/
structure B2Literal where
  -- Input variable index.
  var : Nat
  -- Negation flag (`false` = positive literal `x_var`, `true` = negative literal `¬x_var`).
  neg : Bool
  deriving DecidableEq, Repr

/-- Evaluate a `B2Literal` on input word `z`. -/
def B2Literal.eval (l : B2Literal) (z : Word) : Bool :=
  xor (OracleCircuit.lookup z l.var) l.neg

/-- A CNF clause is a disjunction (`List.any`) of `B2Literal`s. -/
abbrev B2Clause := List B2Literal

/-- Evaluate a `B2Clause` on input word `z`. -/
def B2Clause.eval (cl : B2Clause) (z : Word) : Bool :=
  cl.any fun l => l.eval z

/-- A CNF formula is a conjunction (`List.all`) of `B2Clause`s. -/
abbrev B2CNF := List B2Clause

/-- Evaluate a `B2CNF` on input word `z`. -/
def B2CNF.eval (cnf : B2CNF) (z : Word) : Bool :=
  cnf.all fun cl => cl.eval z

/-- A `B2CNF` is a valid `(n, q, k)`-CNF if it has `≤ q` clauses, each clause has width `≤ k`,
and every literal references a variable index `< n`. -/
def B2CNF.HasParams (cnf : B2CNF) (n q k : Nat) : Prop :=
  cnf.length ≤ q ∧
  ∀ cl ∈ cnf, cl.length ≤ k ∧ ∀ l ∈ cl, l.var < n

/-- Build a clause forbidding an assignment `a : Fin m → Bool` on variables `vars : Fin m → Nat`:
`⋁_{i : Fin m} (x_{vars i} ≠ a i)`. Evaluates to `false` iff `∀ i, lookup z (vars i) = a i`. -/
def forbidClause {m : Nat} (vars : Fin m → Nat) (a : Fin m → Bool) : B2Clause :=
  (List.finRange m).map fun i => ⟨vars i, a i⟩

/-- Length of `forbidClause vars a` is `m`. -/
@[simp] theorem forbidClause_length {m : Nat} (vars : Fin m → Nat) (a : Fin m → Bool) :
    (forbidClause vars a).length = m := by
  simp [forbidClause]

/-- Evaluation of `forbidClause vars a`: returns `false` iff `∀ i, lookup z (vars i) = a i`. -/
theorem forbidClause_eval {m : Nat} (vars : Fin m → Nat) (a : Fin m → Bool) (z : Word) :
    (forbidClause vars a).eval z = false ↔ ∀ i : Fin m, OracleCircuit.lookup z (vars i) = a i := by
  dsimp only [B2Clause.eval, forbidClause]
  rw [List.any_eq_false]
  constructor
  · intro h i
    have hi := h ⟨vars i, a i⟩ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    dsimp only [B2Literal.eval] at hi
    cases h1 : OracleCircuit.lookup z (vars i) <;> cases h2 : a i <;> simp_all
  · intro h l hl
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    dsimp only [B2Literal.eval]
    rw [h i, Bool.xor_self]; decide

/-- All `2^k` Boolean assignments `Fin k → Bool` as a `List`. -/
def allBoolFns : (k : Nat) → List (Fin k → Bool)
  | 0 => [Fin.elim0]
  | k + 1 =>
      (allBoolFns k).flatMap fun f =>
        [fun i : Fin (k + 1) => if h : i.val < k then f ⟨i.val, h⟩ else false,
         fun i : Fin (k + 1) => if h : i.val < k then f ⟨i.val, h⟩ else true]

/-- Length of `allBoolFns k` is `2 ^ k`. -/
theorem allBoolFns_length (k : Nat) : (allBoolFns k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [allBoolFns]
      have hfm : ∀ (xs : List (Fin k → Bool)),
          (xs.flatMap fun f =>
            [fun i : Fin (k + 1) => if h : i.val < k then f ⟨i.val, h⟩ else false,
             fun i : Fin (k + 1) => if h : i.val < k then f ⟨i.val, h⟩ else true]).length =
          2 * xs.length := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ihx => simp [List.flatMap_cons, ihx]; omega
      rw [hfm, ih, Nat.pow_succ, Nat.mul_comm]

/-- Every `a : Fin k → Bool` belongs to `allBoolFns k`. -/
theorem mem_allBoolFns : ∀ (k : Nat) (a : Fin k → Bool), a ∈ allBoolFns k
  | 0, a => by
      have : a = Fin.elim0 := funext fun i => Fin.elim0 i
      subst this; exact List.mem_cons_self
  | k + 1, a => by
      dsimp only [allBoolFns]
      let f : Fin k → Bool := fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      refine List.mem_flatMap.mpr ⟨f, mem_allBoolFns k f, ?_⟩
      cases hlast : a ⟨k, Nat.lt_succ_self k⟩
      · simp only [List.mem_cons]
        left
        funext i
        by_cases hi : i.val < k
        · simp [f, hi]
        · have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          subst this; simp [hlast]
      · simp only [List.mem_cons]
        right; left
        funext i
        by_cases hi : i.val < k
        · simp [f, hi]
        · have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          subst this; simp [hlast]

/-- Extend a `(k)`-bit prefix `y` by a final bit `b` to a `(k + 1)`-bit assignment. -/
def snocBool {k : Nat} (y : Fin k → Bool) (b : Bool) : Fin (k + 1) → Bool :=
  fun i => if h : i.val < k then y ⟨i.val, h⟩ else b

/-- **Constructive Paired-Coordinate `≤ 2^{m - 1}`-Clause `m`-CNF Builder:**
Given `f : (Fin (k + 1) → Bool) → Bool` and variable indices `vars : Fin (k + 1) → Nat`,
for each of the `2^k` prefixes `y : Fin k → Bool`, emits:
- `0` clauses if `f (y, false) = true ∧ f (y, true) = true`,
- `1` clause of width `k` forbidding `y` if both are `false`,
- `1` clause of width `k + 1` forbidding `(y, false)` or `(y, true)` if exactly one is `false`. -/
def pairedCoordCNF {k : Nat} (vars : Fin (k + 1) → Nat) (f : (Fin (k + 1) → Bool) → Bool) : B2CNF :=
  let varsInit : Fin k → Nat := fun i => vars ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  (allBoolFns k).filterMap fun y =>
    match f (snocBool y false), f (snocBool y true) with
    | true,  true  => none
    | false, false => some (forbidClause varsInit y)
    | false, true  => some (forbidClause vars (snocBool y false))
    | true,  false => some (forbidClause vars (snocBool y true))

/-- **Paired-Coordinate `m`-CNF Exactness & Clause-Count Theorem:**
For every `f : (Fin (k + 1) → Bool) → Bool` and `vars : Fin (k + 1) → Nat` (`∀ i, vars i < n`),
`pairedCoordCNF vars f` has at most `2 ^ k` clauses, width at most `k + 1`, all variables `< n`,
and evaluates identically to `f (fun i => lookup z (vars i))` on every `z : Word`! -/
theorem pairedCoordCNF_spec {k n : Nat} (vars : Fin (k + 1) → Nat)
    (hvars : ∀ i, vars i < n) (f : (Fin (k + 1) → Bool) → Bool) :
    (pairedCoordCNF vars f).HasParams n (2 ^ k) (k + 1) ∧
    ∀ z : Word, (pairedCoordCNF vars f).eval z = f (fun i => OracleCircuit.lookup z (vars i)) := by
  let varsInit : Fin k → Nat := fun i => vars ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  constructor
  · refine ⟨?_, ?_⟩
    · dsimp only [pairedCoordCNF]
      exact le_trans (List.length_filterMap_le _ _) (by rw [allBoolFns_length])
    · intro cl hcl
      dsimp only [pairedCoordCNF] at hcl
      obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp hcl
      cases hf0 : f (snocBool y false) <;> cases hf1 : f (snocBool y true) <;>
        simp [hf0, hf1] at hy
      · rw [← hy]; refine ⟨by simp, fun l hl => ?_⟩
        rcases List.mem_map.mp hl with ⟨i, _, rfl⟩; exact hvars _
      · rw [← hy]; refine ⟨by simp, fun l hl => ?_⟩
        rcases List.mem_map.mp hl with ⟨i, _, rfl⟩; exact hvars _
      · rw [← hy]; refine ⟨by simp, fun l hl => ?_⟩
        rcases List.mem_map.mp hl with ⟨i, _, rfl⟩; exact hvars _
  · intro z
    let a : Fin (k + 1) → Bool := fun i => OracleCircuit.lookup z (vars i)
    let aInit : Fin k → Bool := fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let aLast : Bool := a ⟨k, Nat.lt_succ_self k⟩
    have ha_eq : snocBool aInit aLast = a := by
      funext i
      dsimp only [snocBool, aInit, aLast]
      by_cases hi : i.val < k
      · simp [hi]
      · have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        subst this; simp
    cases hfa : f a with
    | true =>
        dsimp only [B2CNF.eval, pairedCoordCNF]
        rw [List.all_eq_true]
        intro cl hcl
        obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp hcl
        by_contra hfalse
        have hclf : cl.eval z = false := Bool.eq_false_iff.mpr hfalse
        cases hf0 : f (snocBool y false) <;> cases hf1 : f (snocBool y true) <;>
          simp [hf0, hf1] at hy
        · rw [← hy] at hclf
          have hy_eq := (forbidClause_eval varsInit y z).mp hclf
          have hy_init : y = aInit := funext fun i => (hy_eq i).symm
          rw [hy_init] at hf0 hf1
          cases hlast : aLast
          · rw [hlast] at ha_eq; rw [ha_eq, hfa] at hf0; cases hf0
          · rw [hlast] at ha_eq; rw [ha_eq, hfa] at hf1; cases hf1
        · rw [← hy] at hclf
          have hy_eq := (forbidClause_eval vars (snocBool y false) z).mp hclf
          have heq : snocBool y false = a := funext fun i => (hy_eq i).symm
          rw [heq, hfa] at hf0; cases hf0
        · rw [← hy] at hclf
          have hy_eq := (forbidClause_eval vars (snocBool y true) z).mp hclf
          have heq : snocBool y true = a := funext fun i => (hy_eq i).symm
          rw [heq, hfa] at hf1; cases hf1
    | false =>
        dsimp only [B2CNF.eval, pairedCoordCNF]
        rw [List.all_eq_false]
        have hy_mem : aInit ∈ allBoolFns k := mem_allBoolFns k aInit
        cases hlast : aLast
        · rw [hlast] at ha_eq
          have hf0 : f (snocBool aInit false) = false := ha_eq.symm ▸ hfa
          cases hf1 : f (snocBool aInit true)
          · refine ⟨forbidClause varsInit aInit, ?_, ?_⟩
            · exact List.mem_filterMap.mpr ⟨aInit, hy_mem, by simp [hf0, hf1]; rfl⟩
            · simp [(forbidClause_eval varsInit aInit z).mpr (fun _ => rfl)]
          · refine ⟨forbidClause vars (snocBool aInit false), ?_, ?_⟩
            · exact List.mem_filterMap.mpr ⟨aInit, hy_mem, by simp [hf0, hf1]⟩
            · simp [(forbidClause_eval vars (snocBool aInit false) z).mpr (fun i => by rw [ha_eq])]
        · rw [hlast] at ha_eq
          have hf1 : f (snocBool aInit true) = false := ha_eq.symm ▸ hfa
          cases hf0 : f (snocBool aInit false)
          · refine ⟨forbidClause varsInit aInit, ?_, ?_⟩
            · exact List.mem_filterMap.mpr ⟨aInit, hy_mem, by simp [hf0, hf1]; rfl⟩
            · simp [(forbidClause_eval varsInit aInit z).mpr (fun _ => rfl)]
          · refine ⟨forbidClause vars (snocBool aInit true), ?_, ?_⟩
            · exact List.mem_filterMap.mpr ⟨aInit, hy_mem, by simp [hf0, hf1]⟩
            · simp [(forbidClause_eval vars (snocBool aInit true) z).mpr (fun i => by rw [ha_eq])]

/-- **Size-`r` `B2Circuit` → `(r + 1)`-CNF Conversion (`≤ 2^r` Clauses):**
Every well-formed `B2Circuit` `C` of size `C.size ≤ r` can be expressed as an `(r + 1)`-CNF on
`C.varCount` variables with at most `2 ^ r` clauses (agreeing on all `z` of length `C.varCount`). -/
theorem b2Circuit_to_cnf {C : B2Circuit} (hwf : C.WellFormed) {r : Nat} (hsz : C.size ≤ r) :
    ∃ cnf : B2CNF, cnf.HasParams C.varCount (2 ^ r) (r + 1) ∧
      ∀ z : Word, z.length = C.varCount → cnf.eval z = C.eval z := by
  obtain ⟨S, hScard, hSdep⟩ := (depends_on_le_size_add_one C) hwf
  by_cases hS0 : S.card = 0
  · -- Constant function on `{0, 1}^n`: `0` clauses for `true`, `1` empty clause `[]` for `false`!
    let z0 : Word := List.replicate C.varCount false
    have hz0 : z0.length = C.varCount := List.length_replicate
    have hconst : ∀ z : Word, z.length = C.varCount → C.eval z = C.eval z0 := fun z hz =>
      hSdep z z0 hz hz0 fun i hi => absurd (Finset.card_eq_zero.mp hS0 ▸ hi) (Finset.notMem_empty i)
    cases hc : C.eval z0
    · refine ⟨[[]], ⟨by simp [Nat.one_le_pow], fun cl hcl => by
        rw [List.mem_singleton.mp hcl]; exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩⟩, fun z hz => ?_⟩
      rw [hconst z hz, hc]; rfl
    · refine ⟨[], ⟨Nat.zero_le _, fun _ h => nomatch h⟩, fun z hz => ?_⟩
      rw [hconst z hz, hc]; rfl
  · -- `1 ≤ S.card ≤ r + 1`: enumerate `S` via `S.equivFin`, apply `pairedCoordCNF`!
    have hSpos : 1 ≤ S.card := by omega
    let k := S.card - 1
    have hk_eq : k + 1 = S.card := by omega
    have hk_le : k ≤ r := by omega
    let e : Fin (k + 1) ≃ S := (finCongr hk_eq).trans (S.equivFin.symm)
    let vars : Fin (k + 1) → Nat := fun i => (e i).val.val
    have hvars : ∀ i, vars i < C.varCount := fun i => (e i).val.isLt
    -- Reconstruct a full `Word` of length `C.varCount` from an assignment `a : Fin (k + 1) → Bool`.
    let liftWord : (Fin (k + 1) → Bool) → Word := fun a =>
      (List.finRange C.varCount).map fun j =>
        if hj : j ∈ S then a (e.symm ⟨j, hj⟩) else false
    have hlift_len : ∀ a, (liftWord a).length = C.varCount := fun a => by
      simp [liftWord]
    have hlift_lu : ∀ a (j : Fin C.varCount),
        OracleCircuit.lookup (liftWord a) j.val =
          if hj : j ∈ S then a (e.symm ⟨j, hj⟩) else false := by
      intro a j
      dsimp only [OracleCircuit.lookup, liftWord]
      rw [List.getElem?_map, List.getElem?_eq_getElem (by simp [j.isLt] : j.val < (List.finRange C.varCount).length)]
      simp [List.getElem_finRange]
    let f : (Fin (k + 1) → Bool) → Bool := fun a => C.eval (liftWord a)
    obtain ⟨hparams, heval⟩ := pairedCoordCNF_spec vars hvars f
    refine ⟨pairedCoordCNF vars f, ?_, fun z hz => ?_⟩
    · refine ⟨le_trans hparams.1 (Nat.pow_le_pow_right (by omega) hk_le), fun cl hcl => ?_⟩
      obtain ⟨hw, hv⟩ := hparams.2 cl hcl
      exact ⟨by omega, hv⟩
    · rw [heval z]
      dsimp only [f]
      let az : Fin (k + 1) → Bool := fun i => OracleCircuit.lookup z (vars i)
      refine hSdep (liftWord az) z (hlift_len az) hz fun j hj => ?_
      rw [hlift_lu az j]
      simp only [hj, ↓reduceDIte]
      have hvars_eq : vars (e.symm ⟨j, hj⟩) = j.val := by
        dsimp only [vars]; rw [Equiv.apply_symm_apply]
      dsimp only [az]; rw [hvars_eq]

/-- Executable `decide` witness verifying `pairedCoordCNF` exactness and `≤ 2 ^ (m - 1)` clause
count on `2`-variable `XOR`, `3`-variable `XOR`, and `3`-variable `AND`! -/
theorem pairedCoordCNF_decide_witnesses :
    (pairedCoordCNF (k := 1) (fun i => i.val) (fun a => xor (a 0) (a 1))).length ≤ 2 ∧
    (pairedCoordCNF (k := 2) (fun i => i.val) (fun a => xor (a 0) (xor (a 1) (a 2)))).length ≤ 4 ∧
    (∀ b0 b1 b2 : Bool,
      (pairedCoordCNF (k := 2) (fun i => i.val) (fun a => xor (a 0) (xor (a 1) (a 2)))).eval
        [b0, b1, b2] = xor b0 (xor b1 b2)) ∧
    (∀ b0 b1 b2 : Bool,
      (pairedCoordCNF (k := 2) (fun i => i.val) (fun a => a 0 && a 1 && a 2)).eval
        [b0, b1, b2] = (b0 && b1 && b2)) := by
  decide

end PNP.GKW21B2CircuitRewiringCore
