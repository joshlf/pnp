/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE for details.
-/
import PNP.FGHK16QuadSubstAndCircuitCore

/-!
# Gate-Elimination Primitives, Unconditional `3n - 4d` & FGHK (2016) Better-Than-`3n` Potentials

This module builds the complete `LPCircuit` wire-elimination, linear-layer collapse, quadratic
substitution, and gate-elimination machinery for Find, Golovnev, Hirsch, and Kulikov (2016),
*"A Better-Than-`3n` Lower Bound for the Circuit Complexity of an Explicit Function"*,
*FOCS 2016*, pp. 89–98 (`doi:10.1109/focs.2016.19`).

## Main Results
1. **Nonlinear Gate Elimination & FGHK Potentials (`Section 1`):**
   - `LPCircuit.removeNlGate`, wire-degree accounting (`varLinUses`, `varNlUses`, `varGateDeg`,
     `activeInputs`), FGHK troubled gates (`isTroubledGateAt`, `troubledCount`), and the
     unconditional half-input ceiling `LPCircuit.two_mul_troubledCount_le_activeInputs`
     (`2 * troubledCount ≤ activeInputs ≤ varCount`).
   - Integer-scaled potentials `dkPotential`, `fghkPotential86` (`≤ 86 * size + 87 * varCount`),
     and `fghkWeightedPotential20` (`≤ 20 * size + 20 * varCount`).
2. **Linear-Prefix & Substitution Primitives (`Section 2`):**
   - `linEq_contains_linWire_of_linValid` and `linWire_used_in_linEqs_of_linValid` via
     `gf2_row_dep_of_more_rows`.
   - `LPCircuit.dropUnusedVar`, `LPCircuit.collapseLinEqAt`, `LPCircuit.collapseAllWidthLe2`,
     `LPCircuit.restrictVarConst`, `LPCircuit.imposeLinWireConst` (affine substitution eliminating
     a linear wire in a possibly cyclic `GF(2)` prefix), and `LPCircuit.substQuadReadOnce`
     (quadratic `QuadStep.andPair` substitution eliminating a read-once nonlinear variable).
3. **Unconditional Demenkov–Kulikov (2011) `3n - 4d` Bound Over All `B_2` Circuits (`Section 3`):**
   - `demenkov_kulikov_unconditional_3n_lower_bound`: for EVERY `B_2` circuit `C` computing an
     `(n, d)`-affine disperser `f` (with NO acyclicity or cycle-compression hypothesis),
     `3 * n - 4 * d ≤ C.size`.
4. **Better-Than-`3n` Quadratic-Substitution & Amortized Potential Theorems (`Section 4`):**
   - `substQuadReadOnce_kills_xor_consumer`: concrete verified 4-gate quadratic-substitution kill
     on a troubled gate feeding a fanout-`≥ 2` `XOR` consumer.
   - `fghk20_better_than_3n_lower_bound`: exact `(3 + 1/20) n - 5 d` (`61 * n - 100 * d ≤ 20 * size`)
     lower bound under the weighted `20`-scaled potential step invariant.
   - `fghk16_exact_86_potential_lower_bound`: exact FGHK (2016) `(3 + 1/86) n - (173/43) d`
     (`259 * n - 346 * d ≤ 86 * size`) master theorem from `fghkPotential86_le` and the
     `346`-decrement step interface.
-/

namespace PNP.FGHK16

open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Nonlinear Gate Elimination, Wire Degrees, Troubled Gates & Potentials -/

/-- Shifts a wire index down by `1` whenever strictly above `k`. -/
def shiftDownIdx (k w : Nat) : Nat :=
  if k < w then w - 1 else w

/-- Right-side lookup law for list concatenation: for `xs.length ≤ k`,
`OracleCircuit.lookup (xs ++ ys) k = OracleCircuit.lookup ys (k - xs.length)`. -/
theorem lookup_append_right_ge {xs ys : Word} {k : Nat} (h : xs.length ≤ k) :
    OracleCircuit.lookup (xs ++ ys) k = OracleCircuit.lookup ys (k - xs.length) := by
  simp only [OracleCircuit.lookup, List.getElem?_append_right h]

/-- Substitutes a wire `k` by `rep` inside a `B2Gate`, remapping wire indices strictly above `k`
down by `1` (matching `NearMaxCircuitAndLinearBounds.substWireInGate`). -/
def substWireInGateLP (k : Nat) (rep : B2Out) (g : B2Gate) : B2Gate :=
  let g1 : B2Gate :=
    if g.lhs = k then
      match rep with
      | .const c => ⟨g.op.fixLeft c, 0, shiftDownIdx k g.rhs⟩
      | .wire u neg => ⟨if neg then g.op.flipLeft else g.op, shiftDownIdx k u, shiftDownIdx k g.rhs⟩
    else
      ⟨g.op, shiftDownIdx k g.lhs, shiftDownIdx k g.rhs⟩
  if g.rhs = k then
    match rep with
    | .const c => ⟨g1.op.fixRight c, g1.lhs, 0⟩
    | .wire u neg => ⟨if neg then g1.op.flipRight else g1.op, g1.lhs, shiftDownIdx k u⟩
  else
    g1

/-- Substitutes a wire `k` by `rep` inside a `B2Out`, shifting indices `> k` down by `1`. -/
def substWireInOutLP (k : Nat) (rep : B2Out) : B2Out → B2Out
  | .const c => .const c
  | .wire w neg =>
      if w = k then
        match rep with
        | .const c => .const (xor c neg)
        | .wire u rneg => .wire (shiftDownIdx k u) (xor rneg neg)
      else
        .wire (shiftDownIdx k w) neg

/-- `shiftDownIdx` preserves `lookup` under `dropBit`. -/
theorem lookup_dropBit_shiftDown {vals : Word} {k w : Nat}
    (hk : k < vals.length) (hw : w < vals.length) (hne : w ≠ k) :
    OracleCircuit.lookup (dropBit vals k) (shiftDownIdx k w) = OracleCircuit.lookup vals w := by
  dsimp only [dropBit, shiftDownIdx]
  have htk : (vals.take k).length = k := by rw [List.length_take]; omega
  by_cases hgt : k < w
  · simp only [hgt, ↓reduceIte]
    have hlen : (vals.take k ++ vals.drop (k + 1)).length = vals.length - 1 := by
      rw [List.length_append, htk, List.length_drop]; omega
    rw [lookup_eq_getElem (by omega), List.getElem_append_right (by omega), List.getElem_drop]
    have hidx : k + 1 + (w - 1 - (vals.take k).length) = w := by omega
    simp only [hidx, ← lookup_eq_getElem hw]
  · simp only [hgt, ↓reduceIte]
    have hlt : w < k := by omega
    rw [lookup_append_left_lt (by omega), lookup_eq_getElem (by omega), List.getElem_take,
      ← lookup_eq_getElem hw]

/-- `B2Out.eval` compatibility with `substWireInOutLP` under `dropBit`. -/
theorem substWireInOutLP_eval {vals : Word} {k : Nat} {rep o : B2Out}
    (hk : k < vals.length) (ho : o.valid vals.length = true)
    (hrep_v : rep.valid vals.length = true)
    (hrep_ne : ∀ u neg, rep = .wire u neg → u ≠ k)
    (hval : OracleCircuit.lookup vals k = rep.eval vals) :
    (substWireInOutLP k rep o).eval (dropBit vals k) = o.eval vals := by
  cases o with
  | const c => rfl
  | wire w neg =>
      simp only [B2Out.valid, decide_eq_true_eq] at ho
      dsimp only [substWireInOutLP]
      by_cases hwk : w = k
      · subst hwk
        simp only [↓reduceIte]
        cases hrep : rep with
        | const c =>
            rw [hrep] at hval
            simp only [B2Out.eval, hval]
        | wire u rneg =>
            rw [hrep] at hval hrep_v
            have hu_lt : u < vals.length := by
              simpa only [B2Out.valid, decide_eq_true_eq] using hrep_v
            have hu_ne : u ≠ w := hrep_ne u rneg hrep
            simp only [B2Out.eval, hval]
            rw [lookup_dropBit_shiftDown hk hu_lt hu_ne, Bool.xor_assoc]
      · simp only [hwk, ↓reduceIte, B2Out.eval]
        rw [lookup_dropBit_shiftDown hk ho hwk]

/-- `B2Gate` evaluation compatibility with `substWireInGateLP` under `dropBit`. -/
theorem substWireInGateLP_eval {vals : Word} {k : Nat} {rep : B2Out} {g : B2Gate}
    (hk : k < vals.length) (hl : g.lhs < vals.length) (hr : g.rhs < vals.length)
    (hrep_v : rep.valid vals.length = true)
    (hrep_ne : ∀ u neg, rep = .wire u neg → u ≠ k)
    (hval : OracleCircuit.lookup vals k = rep.eval vals) :
    let g' := substWireInGateLP k rep g
    g'.op.eval (OracleCircuit.lookup (dropBit vals k) g'.lhs)
      (OracleCircuit.lookup (dropBit vals k) g'.rhs) =
      g.op.eval (OracleCircuit.lookup vals g.lhs) (OracleCircuit.lookup vals g.rhs) := by
  have hflipL : ∀ (op : B2Op) (neg a b : Bool),
      (if neg then op.flipLeft else op).eval a b = op.eval (xor a neg) b := fun op neg a b => by
    cases neg <;> cases a <;> cases b <;> rfl
  have hflipR : ∀ (op : B2Op) (neg a b : Bool),
      (if neg then op.flipRight else op).eval a b = op.eval a (xor b neg) := fun op neg a b => by
    cases neg <;> cases a <;> cases b <;> rfl
  have hfixL : ∀ (op : B2Op) (c a b : Bool),
      (op.fixLeft c).eval a b = op.eval c b := fun op c a b => by
    cases c <;> cases a <;> cases b <;> rfl
  have hfixR : ∀ (op : B2Op) (c a b : Bool),
      (op.fixRight c).eval a b = op.eval a c := fun op c a b => by
    cases c <;> cases a <;> cases b <;> rfl
  dsimp only [substWireInGateLP]
  by_cases hlk : g.lhs = k <;> by_cases hrk : g.rhs = k
  · simp only [hlk, hrk, ↓reduceIte]
    cases hrep : rep with
    | const c =>
        rw [hrep] at hval
        dsimp only [B2Out.eval] at hval
        rw [hfixR, hfixL, hval]
    | wire u neg =>
        rw [hrep] at hval hrep_v
        have hu_lt : u < vals.length := by simpa only [B2Out.valid, decide_eq_true_eq] using hrep_v
        have hu_ne : u ≠ k := hrep_ne u neg hrep
        dsimp only [B2Out.eval] at hval
        rw [hflipR, hflipL, lookup_dropBit_shiftDown hk hu_lt hu_ne, hval]
  · simp only [hlk, hrk, ↓reduceIte]
    cases hrep : rep with
    | const c =>
        rw [hrep] at hval
        dsimp only [B2Out.eval] at hval
        rw [hfixL, hval, lookup_dropBit_shiftDown hk hr hrk]
    | wire u neg =>
        rw [hrep] at hval hrep_v
        have hu_lt : u < vals.length := by simpa only [B2Out.valid, decide_eq_true_eq] using hrep_v
        have hu_ne : u ≠ k := hrep_ne u neg hrep
        dsimp only [B2Out.eval] at hval
        rw [hflipL, lookup_dropBit_shiftDown hk hu_lt hu_ne,
          lookup_dropBit_shiftDown hk hr hrk, hval]
  · simp only [hlk, hrk, ↓reduceIte]
    cases hrep : rep with
    | const c =>
        rw [hrep] at hval
        dsimp only [B2Out.eval] at hval
        rw [hfixR, hval, lookup_dropBit_shiftDown hk hl hlk]
    | wire u neg =>
        rw [hrep] at hval hrep_v
        have hu_lt : u < vals.length := by simpa only [B2Out.valid, decide_eq_true_eq] using hrep_v
        have hu_ne : u ≠ k := hrep_ne u neg hrep
        dsimp only [B2Out.eval] at hval
        rw [hflipR, lookup_dropBit_shiftDown hk hu_lt hu_ne,
          lookup_dropBit_shiftDown hk hl hlk, hval]
  · simp only [hlk, hrk, ↓reduceIte]
    rw [lookup_dropBit_shiftDown hk hl hlk, lookup_dropBit_shiftDown hk hr hrk]

/-- Evaluating a list of `substWireInGateLP k rep`-transformed gates on `dropBit vals k` equals
`dropBit` of evaluating the original gates on `vals`. -/
theorem evalB2Gates_substWireInGateLP (gs : List B2Gate) (vals : Word)
    (k : Nat) (rep : B2Out)
    (hk : k < vals.length)
    (hrep_v : rep.valid vals.length = true)
    (hrep_ne : ∀ u neg, rep = .wire u neg → u ≠ k)
    (hval : OracleCircuit.lookup vals k = rep.eval vals)
    (hwf : ∀ (j : Nat) (hj : j < gs.length),
      (gs[j]'hj).lhs < vals.length + j ∧ (gs[j]'hj).rhs < vals.length + j) :
    evalB2Gates (gs.map (substWireInGateLP k rep)) (dropBit vals k) =
      dropBit (evalB2Gates gs vals) k := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      have hg := hwf 0 (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero, Nat.add_zero] at hg
      simp only [List.map_cons, evalB2Gates]
      rw [substWireInGateLP_eval hk hg.1 hg.2 hrep_v hrep_ne hval]
      set v := g.op.eval (OracleCircuit.lookup vals g.lhs) (OracleCircuit.lookup vals g.rhs)
      have happ_drop : dropBit vals k ++ [v] = dropBit (vals ++ [v]) k := by
        dsimp only [dropBit]
        rw [List.take_append_of_le_length (Nat.le_of_lt hk), List.drop_append_of_le_length hk,
          List.append_assoc]
      rw [happ_drop]
      have hlen1 : (vals ++ [v]).length = vals.length + 1 := by simp
      have hrep_v' : rep.valid (vals ++ [v]).length = true := by
        cases rep with
        | const _ => rfl
        | wire u neg =>
            simp only [B2Out.valid, decide_eq_true_eq] at hrep_v ⊢
            omega
      have hval' : OracleCircuit.lookup (vals ++ [v]) k = rep.eval (vals ++ [v]) := by
        rw [lookup_append_left_lt hk, hval]
        cases rep with
        | const _ => rfl
        | wire u neg =>
            simp only [B2Out.valid, decide_eq_true_eq] at hrep_v
            simp only [B2Out.eval, lookup_append_left_lt hrep_v]
      refine ih (vals ++ [v]) (by omega) hrep_v' hval' fun j hj => ?_
      have hj' := hwf (j + 1) (Nat.succ_lt_succ hj)
      simp only [List.getElem_cons_succ] at hj'
      rw [hlen1]
      exact ⟨by omega, by omega⟩

/-- Removes nonlinear gate `j < C.nlGates.length` from `C : LPCircuit`, replacing its wire
`C.varCount + C.linCount + j` in all later nonlinear gates and `C.out` by `rep`. -/
def LPCircuit.removeNlGate (C : LPCircuit) (j : Nat) (rep : B2Out) : LPCircuit :=
  let wireIdx := C.varCount + C.linCount + j
  let before := C.nlGates.take j
  let after := (C.nlGates.drop (j + 1)).map (substWireInGateLP wireIdx rep)
  ⟨C.varCount, C.linCount, C.linEqs, before ++ after, substWireInOutLP wireIdx rep C.out⟩

/-- `removeNlGate` reduces `size` by exactly `1` when `j < C.nlGates.length`. -/
theorem LPCircuit.removeNlGate_size {C : LPCircuit} {j : Nat} (hj : j < C.nlGates.length)
    (rep : B2Out) :
    (C.removeNlGate j rep).size + 1 = C.size := by
  simp only [LPCircuit.removeNlGate, LPCircuit.size, List.length_append, List.length_take,
    List.length_map, List.length_drop]
  omega

/-- Well-formedness preservation for `LPCircuit.removeNlGate` when `rep` is valid strictly before
gate `j` (`rep.valid (C.varCount + C.linCount + j) = true`). -/
theorem LPCircuit.removeNlGate_wellFormed {C : LPCircuit} (hwf : C.WellFormed)
    {j : Nat} (hj : j < C.nlGates.length) {rep : B2Out}
    (hrep : rep.valid (C.varCount + C.linCount + j) = true) :
    (C.removeNlGate j rep).WellFormed := by
  rcases hwf with ⟨hlen, heqs, hnlwf, hout⟩
  have hrep_lt : ∀ u neg, rep = .wire u neg → u < C.varCount + C.linCount + j := by
    intro u neg h; rw [h] at hrep; simpa only [B2Out.valid, decide_eq_true_eq] using hrep
  have hnl_len : (C.removeNlGate j rep).nlGates.length = C.nlGates.length - 1 := by
    simp only [LPCircuit.removeNlGate, List.length_append, List.length_take, List.length_map,
      List.length_drop]
    omega
  have hpos0 : 0 < C.varCount + C.linCount := by
    have h0 := (hnlwf 0 (by omega)).1
    omega
  refine ⟨hlen, heqs, ?_, ?_⟩
  · intro t ht
    have ht' : t < C.nlGates.length - 1 := hnl_len ▸ ht
    have htk : (C.nlGates.take j).length = j := by
      rw [List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt hj)
    by_cases htj : t < j
    · have hg_eq : (C.removeNlGate j rep).nlGates[t]'ht = C.nlGates[t]'(by omega) := by
        simp only [LPCircuit.removeNlGate]
        rw [List.getElem_append_left (by omega), List.getElem_take]
      rw [hg_eq]
      exact hnlwf t (by omega)
    · have hg_eq : (C.removeNlGate j rep).nlGates[t]'ht =
          substWireInGateLP (C.varCount + C.linCount + j) rep (C.nlGates[t + 1]'(by omega)) := by
        simp only [LPCircuit.removeNlGate]
        rw [List.getElem_append_right (by omega), List.getElem_map, List.getElem_drop]
        have hidx : j + 1 + (t - (C.nlGates.take j).length) = t + 1 := by omega
        simp only [hidx]
      rw [hg_eq]
      have hg := hnlwf (t + 1) (by omega)
      set g := C.nlGates[t + 1]'(by omega)
      set k := C.varCount + C.linCount + j
      have hpos : 0 < C.varCount + C.linCount := by
        have := hnlwf 0 (by omega); omega
      have hsh : ∀ w, w < C.varCount + C.linCount + (t + 1) → w ≠ k →
          shiftDownIdx k w < C.varCount + C.linCount + t := by
        intro w hw _; dsimp only [shiftDownIdx]; split <;> omega
      have hsh_u : ∀ u neg, rep = .wire u neg →
          shiftDownIdx k u < C.varCount + C.linCount + t := by
        intro u neg hu; have := hrep_lt u neg hu; dsimp only [shiftDownIdx]; split <;> omega
      dsimp only [LPCircuit.removeNlGate, substWireInGateLP]
      cases hrep_eq : rep with
      | const c =>
          by_cases hlk : g.lhs = k <;> by_cases hrk : g.rhs = k <;>
            simp only [hlk, hrk, ↓reduceIte]
          · exact ⟨by omega, by omega⟩
          · exact ⟨by omega, hsh g.rhs hg.2 hrk⟩
          · exact ⟨hsh g.lhs hg.1 hlk, by omega⟩
          · exact ⟨hsh g.lhs hg.1 hlk, hsh g.rhs hg.2 hrk⟩
      | wire u neg =>
          have hsu := hsh_u u neg hrep_eq
          by_cases hlk : g.lhs = k <;> by_cases hrk : g.rhs = k <;>
            simp only [hlk, hrk, ↓reduceIte]
          · exact ⟨hsu, hsu⟩
          · exact ⟨hsu, hsh g.rhs hg.2 hrk⟩
          · exact ⟨hsh g.lhs hg.1 hlk, hsu⟩
          · exact ⟨hsh g.lhs hg.1 hlk, hsh g.rhs hg.2 hrk⟩
  · dsimp only [LPCircuit.removeNlGate]
    rw [show (C.nlGates.take j ++ (C.nlGates.drop (j + 1)).map
      (substWireInGateLP (C.varCount + C.linCount + j) rep)).length = C.nlGates.length - 1 from hnl_len]
    cases ho : C.out with
    | const _ => rfl
    | wire w neg =>
        rw [ho] at hout
        simp only [B2Out.valid, decide_eq_true_eq] at hout
        dsimp only [substWireInOutLP]
        split
        · cases hrep_eq : rep with
          | const _ => rfl
          | wire u rneg =>
              have hu := hrep_lt u rneg hrep_eq
              simp only [B2Out.valid, decide_eq_true_eq]
              dsimp only [shiftDownIdx]; split <;> omega
        · rename_i hne_w
          simp only [B2Out.valid, decide_eq_true_eq]
          dsimp only [shiftDownIdx]; split <;> omega

/-- Semantic preservation for `LPCircuit.removeNlGate`: if for every valid linear-prefix valuation
`x ++ w`, gate `j` evaluates to `rep.eval` on the prefix before gate `j`, then `C.removeNlGate j rep`
computes the same function `f`. -/
theorem LPCircuit.removeNlGate_computes {C : LPCircuit} {f : Word → Bool}
    (hcomp : C.Computes f) {j : Nat} (hj : j < C.nlGates.length) {rep : B2Out}
    (hrep : rep.valid (C.varCount + C.linCount + j) = true)
    (heq_j : ∀ (x w : Word), x.length = C.varCount → w.length = C.linCount →
      (∀ e ∈ C.linEqs, e.Satisfied (x ++ w)) →
      let pre := evalB2Gates (C.nlGates.take j) (x ++ w)
      let g := C.nlGates[j]'hj
      g.op.eval (OracleCircuit.lookup pre g.lhs) (OracleCircuit.lookup pre g.rhs) = rep.eval pre) :
    (C.removeNlGate j rep).Computes f := by
  rcases hcomp with ⟨⟨hwf, hlin⟩, heval⟩
  refine ⟨⟨C.removeNlGate_wellFormed hwf hj hrep, hlin⟩, fun x hx w hw hsat => ?_⟩
  let pre := evalB2Gates (C.nlGates.take j) (x ++ w)
  have hpre_len : pre.length = C.varCount + C.linCount + j := by
    rw [evalB2Gates_length, List.length_append, hx, hw, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj)]; rfl
  let g := C.nlGates[j]'hj
  let v := g.op.eval (OracleCircuit.lookup pre g.lhs) (OracleCircuit.lookup pre g.rhs)
  have hprev_len : (pre ++ [v]).length = C.varCount + C.linCount + j + 1 := by
    rw [List.length_append, hpre_len, List.length_singleton]
  have hsplit : C.nlGates = C.nlGates.take j ++ [g] ++ C.nlGates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.nlGates
    have h2 : C.nlGates.drop j = g :: C.nlGates.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [List.append_assoc, List.singleton_append, ← h2, h1]
  have hpre_drop : dropBit (pre ++ [v]) (C.varCount + C.linCount + j) = pre := by
    dsimp only [dropBit]
    rw [List.take_append_of_le_length (Nat.le_of_eq hpre_len.symm),
      List.take_of_length_le (Nat.le_of_eq hpre_len),
      List.drop_of_length_le (by omega), List.append_nil]
  have hrep_v : rep.valid (pre ++ [v]).length = true := by
    cases rep with
    | const _ => rfl
    | wire u neg =>
        simp only [B2Out.valid, decide_eq_true_eq] at hrep ⊢
        omega
  have hrep_ne : ∀ u neg, rep = .wire u neg → u ≠ C.varCount + C.linCount + j := by
    intro u neg h; rw [h] at hrep; simp only [B2Out.valid, decide_eq_true_eq] at hrep; omega
  have hval_k : OracleCircuit.lookup (pre ++ [v]) (C.varCount + C.linCount + j) =
      rep.eval (pre ++ [v]) := by
    rw [lookup_append_singleton_eq hpre_len]
    have h1 := heq_j x w hx hw hsat
    change v = rep.eval pre at h1
    rw [h1]
    cases rep with
    | const _ => rfl
    | wire u neg =>
        simp only [B2Out.valid, decide_eq_true_eq] at hrep
        simp only [B2Out.eval, lookup_append_left_lt (hpre_len.symm ▸ hrep)]
  let after := C.nlGates.drop (j + 1)
  have hafter_wf : ∀ (t : Nat) (ht : t < after.length),
      (after[t]'ht).lhs < (pre ++ [v]).length + t ∧
      (after[t]'ht).rhs < (pre ++ [v]).length + t := by
    intro t ht
    simp only [after, List.getElem_drop]
    have h := hwf.2.2.1 (j + 1 + t) (by simp only [after, List.length_drop] at ht; omega)
    rw [hprev_len]
    exact ⟨by omega, by omega⟩
  have hmain := evalB2Gates_substWireInGateLP after (pre ++ [v])
    (C.varCount + C.linCount + j) rep (by omega) hrep_v hrep_ne hval_k hafter_wf
  rw [hpre_drop] at hmain
  dsimp only [LPCircuit.removeNlGate]
  rw [evalB2Gates_append]
  change (substWireInOutLP (C.varCount + C.linCount + j) rep C.out).eval
    (evalB2Gates (after.map (substWireInGateLP (C.varCount + C.linCount + j) rep)) pre) = f x
  rw [hmain]
  have hfull_eq : evalB2Gates after (pre ++ [v]) = evalB2Gates C.nlGates (x ++ w) := by
    conv_rhs => rw [hsplit]
    rw [evalB2Gates_append, evalB2Gates_append]
    rfl
  rw [hfull_eq]
  have htot_len : (evalB2Gates C.nlGates (x ++ w)).length =
      C.varCount + C.linCount + C.nlGates.length := by
    rw [evalB2Gates_length, List.length_append, hx, hw]; rfl
  have hrep_v_tot : rep.valid (evalB2Gates C.nlGates (x ++ w)).length = true := by
    cases rep with
    | const _ => rfl
    | wire u neg =>
        simp only [B2Out.valid, decide_eq_true_eq] at hrep ⊢
        omega
  have hval_tot : OracleCircuit.lookup (evalB2Gates C.nlGates (x ++ w))
      (C.varCount + C.linCount + j) = rep.eval (evalB2Gates C.nlGates (x ++ w)) := by
    rw [← hfull_eq, evalB2Gates_prefix after (pre ++ [v]) (by omega), hval_k]
    cases rep with
    | const _ => rfl
    | wire u neg =>
        simp only [B2Out.valid, decide_eq_true_eq] at hrep
        simp only [B2Out.eval]
        rw [evalB2Gates_prefix after (pre ++ [v]) (by omega)]
  rw [substWireInOutLP_eval (by omega) (htot_len.symm ▸ hwf.2.2.2)
    hrep_v_tot hrep_ne hval_tot]
  exact heval x hx w hw hsat

/-- Whether a binary Boolean operation `op : B2Op` genuinely depends on its left argument. -/
def b2OpDependsLeft (op : B2Op) : Bool :=
  (op.f00 != op.f10) || (op.f01 != op.f11)

/-- Whether a binary Boolean operation `op : B2Op` genuinely depends on its right argument. -/
def b2OpDependsRight (op : B2Op) : Bool :=
  (op.f00 != op.f01) || (op.f10 != op.f11)

/-- Fixing the left input eliminates left dependence. -/
theorem b2Op_fixLeft_not_dependsLeft (op : B2Op) (c : Bool) :
    b2OpDependsLeft (op.fixLeft c) = false := by
  cases op with | mk a b d e => cases a <;> cases b <;> cases d <;> cases e <;> cases c <;> rfl

/-- Fixing the right input eliminates right dependence. -/
theorem b2Op_fixRight_not_dependsRight (op : B2Op) (c : Bool) :
    b2OpDependsRight (op.fixRight c) = false := by
  cases op with | mk a b d e => cases a <;> cases b <;> cases d <;> cases e <;> cases c <;> rfl

/-- Fixing the left input never creates new right dependence. -/
theorem b2Op_fixLeft_dependsRight_le (op : B2Op) (c : Bool)
    (h : b2OpDependsRight (op.fixLeft c) = true) : b2OpDependsRight op = true := by
  cases op with | mk a b d e =>
    cases a <;> cases b <;> cases d <;> cases e <;> cases c <;>
      simp_all [B2Op.fixLeft, b2OpDependsRight]

/-- Fixing the right input never creates new left dependence. -/
theorem b2Op_fixRight_dependsLeft_le (op : B2Op) (c : Bool)
    (h : b2OpDependsLeft (op.fixRight c) = true) : b2OpDependsLeft op = true := by
  cases op with | mk a b d e =>
    cases a <;> cases b <;> cases d <;> cases e <;> cases c <;>
      simp_all [B2Op.fixRight, b2OpDependsLeft]

/-- Flipping either input preserves `b2OpDependsLeft` and `b2OpDependsRight`. -/
theorem b2Op_flip_depends (op : B2Op) :
    b2OpDependsLeft op.flipLeft = b2OpDependsLeft op ∧
    b2OpDependsRight op.flipLeft = b2OpDependsRight op ∧
    b2OpDependsLeft op.flipRight = b2OpDependsLeft op ∧
    b2OpDependsRight op.flipRight = b2OpDependsRight op := by
  cases op with | mk a b d e => cases a <;> cases b <;> cases d <;> cases e <;> decide

/-- Every `AND`-type operation genuinely depends on both inputs. -/
theorem b2Op_andType_depends {op : B2Op} (h : op.isAndType = true) :
    b2OpDependsLeft op = true ∧ b2OpDependsRight op = true := by
  cases op with | mk a b d e =>
    revert h; cases a <;> cases b <;> cases d <;> cases e <;> decide

/-- Every `XOR`-type operation genuinely depends on both inputs. -/
theorem b2Op_xorType_depends {op : B2Op} (h : op.isLinearXor = true) :
    b2OpDependsLeft op = true ∧ b2OpDependsRight op = true := by
  cases op with | mk a b d e =>
    revert h; cases a <;> cases b <;> cases d <;> cases e <;> decide

/-- When `b2OpDependsLeft op = false`, `op.eval` ignores its left argument. -/
theorem b2Op_eval_indep_left {op : B2Op} (h : b2OpDependsLeft op = false) (a₁ a₂ b : Bool) :
    op.eval a₁ b = op.eval a₂ b := by
  cases op with | mk x y z w =>
    cases x <;> cases y <;> cases z <;> cases w <;> cases a₁ <;> cases a₂ <;> cases b <;>
      simp_all [b2OpDependsLeft, B2Op.eval]

/-- When `b2OpDependsRight op = false`, `op.eval` ignores its right argument. -/
theorem b2Op_eval_indep_right {op : B2Op} (h : b2OpDependsRight op = false) (a b₁ b₂ : Bool) :
    op.eval a b₁ = op.eval a b₂ := by
  cases op with | mk x y z w =>
    cases x <;> cases y <;> cases z <;> cases w <;> cases a <;> cases b₁ <;> cases b₂ <;>
      simp_all [b2OpDependsRight, B2Op.eval]

/-- Semantic wire-read predicate on a `B2Gate`: `true` iff wire `w` appears on an argument slot
that `g.op` genuinely depends on. Dummy wire indices on constant/unary slots are ignored. -/
def gateReadsWire (g : B2Gate) (w : Nat) : Bool :=
  (b2OpDependsLeft g.op && decide (g.lhs = w)) || (b2OpDependsRight g.op && decide (g.rhs = w))

/-- Monotonicity of `gateReadsWire` under `substWireInGateLP k rep`: any wire `t` genuinely read by
`substWireInGateLP k rep g` came either from a wire `w ≠ k` genuinely read by `g` with
`shiftDownIdx k w = t`, OR from `rep = .wire v _` with `shiftDownIdx k v = t` (never from dummy
wire `0` created by `.const c`!). -/
theorem substWireInGateLP_readsWire {k t : Nat} {rep : B2Out} {g : B2Gate}
    (hr : gateReadsWire (substWireInGateLP k rep g) t = true) :
    (gateReadsWire g (shiftUpIdx k t) = true) ∨
    (∃ v neg, rep = .wire v neg ∧ shiftDownIdx k v = t) := by
  have hsh_eq : ∀ w, w ≠ k → (if k < w then w - 1 else w) = t → w = shiftUpIdx k t := by
    intro w hne h; dsimp only [shiftUpIdx]; split at h <;> split <;> omega
  dsimp only [substWireInGateLP, gateReadsWire] at hr
  by_cases hlk : g.lhs = k <;> by_cases hrk : g.rhs = k
  · simp only [hlk, hrk, ↓reduceIte] at hr
    cases hrep : rep with
    | const c =>
        rw [hrep] at hr
        simp only [b2Op_fixRight_not_dependsRight, Bool.false_and, Bool.or_false,
          Bool.and_eq_true, decide_eq_true_eq] at hr
        have hdl := b2Op_fixRight_dependsLeft_le _ c hr.1
        rw [b2Op_fixLeft_not_dependsLeft] at hdl
        cases hdl
    | wire v neg =>
        rw [hrep] at hr
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
        rcases hr with ⟨_, hv⟩ | ⟨_, hv⟩
        · exact Or.inr ⟨v, neg, rfl, hv⟩
        · exact Or.inr ⟨v, neg, rfl, hv⟩
  · simp only [hlk, hrk, ↓reduceIte] at hr
    cases hrep : rep with
    | const c =>
        rw [hrep] at hr
        simp only [b2Op_fixLeft_not_dependsLeft, Bool.false_and, Bool.false_or,
          Bool.and_eq_true, decide_eq_true_eq] at hr
        left
        have hdr := b2Op_fixLeft_dependsRight_le g.op c hr.1
        have hgr := hsh_eq g.rhs hrk hr.2
        simp only [gateReadsWire, hdr, hgr, decide_true, Bool.and_true, Bool.or_true]
    | wire v neg =>
        rw [hrep] at hr
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
        rcases hr with ⟨_, hv⟩ | ⟨hdr, hgr⟩
        · exact Or.inr ⟨v, neg, rfl, hv⟩
        · left
          have hdr' : b2OpDependsRight g.op = true := by
            cases neg <;> simp_all [b2Op_flip_depends]
          have hgr' := hsh_eq g.rhs hrk hgr
          simp only [gateReadsWire, hdr', hgr', decide_true, Bool.and_true, Bool.or_true]
  · simp only [hlk, hrk, ↓reduceIte] at hr
    cases hrep : rep with
    | const c =>
        rw [hrep] at hr
        simp only [b2Op_fixRight_not_dependsRight, Bool.false_and, Bool.or_false,
          Bool.and_eq_true, decide_eq_true_eq] at hr
        left
        have hdl := b2Op_fixRight_dependsLeft_le g.op c hr.1
        have hgl := hsh_eq g.lhs hlk hr.2
        simp only [gateReadsWire, hdl, hgl, decide_true, Bool.and_true, Bool.true_or]
    | wire v neg =>
        rw [hrep] at hr
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
        rcases hr with ⟨hdl, hgl⟩ | ⟨_, hv⟩
        · left
          have hdl' : b2OpDependsLeft g.op = true := by
            cases neg <;> simp_all [b2Op_flip_depends]
          have hgl' := hsh_eq g.lhs hlk hgl
          simp only [gateReadsWire, hdl', hgl', decide_true, Bool.and_true, Bool.true_or]
        · exact Or.inr ⟨v, neg, rfl, hv⟩
  · simp only [hlk, hrk, ↓reduceIte] at hr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    left
    rcases hr with ⟨hdl, hgl⟩ | ⟨hdr, hgr⟩
    · have hgl' := hsh_eq g.lhs hlk hgl
      simp only [gateReadsWire, hdl, hgl', decide_true, Bool.and_true, Bool.true_or]
    · have hgr' := hsh_eq g.rhs hrk hgr
      simp only [gateReadsWire, hdr, hgr', decide_true, Bool.and_true, Bool.or_true]

/-- Number of equations in `C.linEqs` that reference wire `w`. -/
def LPCircuit.varLinUses (C : LPCircuit) (w : Nat) : Nat :=
  (C.linEqs.filter fun e => decide (w ∈ e.wires)).length

/-- Number of nonlinear-layer gates in `C.nlGates` that semantically read wire `w`. -/
def LPCircuit.varNlUses (C : LPCircuit) (w : Nat) : Nat :=
  (C.nlGates.filter fun g => gateReadsWire g w).length

/-- Witnessing `0 < C.varLinUses w` from a linear equation `e ∈ C.linEqs` containing `w`. -/
theorem varLinUses_pos_of_mem {C : LPCircuit} {e : LinEq} {w : Nat}
    (he : e ∈ C.linEqs) (hw : w ∈ e.wires) : 0 < C.varLinUses w := by
  dsimp only [LPCircuit.varLinUses]
  have hm : e ∈ C.linEqs.filter (fun eq => decide (w ∈ eq.wires)) :=
    List.mem_filter.mpr ⟨he, decide_eq_true hw⟩
  exact List.length_pos_of_mem hm

/-- Witnessing `0 < C.varNlUses w` from a nonlinear gate `g ∈ C.nlGates` reading `w`. -/
theorem varNlUses_pos_of_mem {C : LPCircuit} {g : B2Gate} {w : Nat}
    (hg : g ∈ C.nlGates) (hw : gateReadsWire g w = true) : 0 < C.varNlUses w := by
  dsimp only [LPCircuit.varNlUses]
  have hm : g ∈ C.nlGates.filter (fun g' => gateReadsWire g' w) :=
    List.mem_filter.mpr ⟨hg, hw⟩
  exact List.length_pos_of_mem hm

/-- Whether `C.out` directly reads wire `w`. -/
def LPCircuit.outUses (C : LPCircuit) (w : Nat) : Nat :=
  match C.out with
  | .const _ => 0
  | .wire idx _ => if idx = w then 1 else 0

/-- Total gate degree of wire `w` across both `linEqs` and `nlGates`. -/
def LPCircuit.varGateDeg (C : LPCircuit) (w : Nat) : Nat :=
  C.varLinUses w + C.varNlUses w

/-- Total reference count of wire `w` across `linEqs`, `nlGates`, and `out`. -/
def LPCircuit.varTotalUses (C : LPCircuit) (w : Nat) : Nat :=
  C.varGateDeg w + C.outUses w

/-- Number of active input variables (`i < C.varCount` with `varTotalUses C i > 0`). -/
def LPCircuit.activeInputs (C : LPCircuit) : Nat :=
  ((List.range C.varCount).filter fun i => decide (0 < C.varTotalUses i)).length

/-- `activeInputs` never exceeds `C.varCount`. -/
theorem LPCircuit.activeInputs_le_varCount (C : LPCircuit) :
    C.activeInputs ≤ C.varCount := by
  dsimp only [LPCircuit.activeInputs]
  calc ((List.range C.varCount).filter _).length
      ≤ (List.range C.varCount).length := List.length_filter_le _ _
    _ = C.varCount := List.length_range

/-- Monotonicity of `activeInputs` when `varCount` is unchanged and every active input in `C'`
was already active in `C`. -/
theorem activeInputs_le_of_subset {C C' : LPCircuit}
    (hvc : C'.varCount = C.varCount)
    (hsub : ∀ i, i < C.varCount → 0 < C'.varTotalUses i → 0 < C.varTotalUses i) :
    C'.activeInputs ≤ C.activeInputs := by
  dsimp only [LPCircuit.activeInputs]
  rw [hvc]
  refine List.Nodup.length_le_of_subset (List.nodup_range.filter _) ?_
  intro i hi
  rcases List.mem_filter.mp hi with ⟨hr, hu⟩
  refine List.mem_filter.mpr ⟨hr, ?_⟩
  simp only [decide_eq_true_eq] at hu ⊢
  exact hsub i (List.mem_range.mp hr) hu

/-- Dropping an active input `k < C.varCount` lowers `activeInputs` by at least `1` whenever
every surviving active input `i < C.varCount - 1` came from an active input `shiftUpIdx k i`. -/
theorem activeInputs_drop_one_le {C C' : LPCircuit} {k : Nat}
    (hk : k < C.varCount) (hvc : C'.varCount = C.varCount - 1)
    (hk_act : 0 < C.varTotalUses k)
    (hsub : ∀ i, i < C.varCount - 1 → 0 < C'.varTotalUses i →
      0 < C.varTotalUses (shiftUpIdx k i)) :
    C'.activeInputs + 1 ≤ C.activeInputs := by
  let L' := (List.range C'.varCount).filter fun i => decide (0 < C'.varTotalUses i)
  let L := (List.range C.varCount).filter fun i => decide (0 < C.varTotalUses i)
  let mapped := k :: L'.map (shiftUpIdx k)
  have hshift_inj : ∀ a b, shiftUpIdx k a = shiftUpIdx k b → a = b := by
    intro a b h
    dsimp only [shiftUpIdx] at h
    split at h <;> split at h <;> omega
  have hshift_ne : ∀ a, shiftUpIdx k a ≠ k := by
    intro a; dsimp only [shiftUpIdx]; split <;> omega
  have hnd : mapped.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, (List.nodup_range.filter _).map hshift_inj⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨a, _, ha⟩
    exact hshift_ne a ha
  have hsubL : ∀ w ∈ mapped, w ∈ L := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr hk, decide_eq_true hk_act⟩
    · rcases List.mem_map.mp hmem with ⟨i, hi, rfl⟩
      rcases List.mem_filter.mp hi with ⟨hr, hu⟩
      have hi_lt : i < C.varCount - 1 := hvc ▸ List.mem_range.mp hr
      have hu' : 0 < C'.varTotalUses i := of_decide_eq_true hu
      refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_, decide_eq_true (hsub i hi_lt hu')⟩
      dsimp only [shiftUpIdx]; split <;> omega
  have hle := List.Nodup.length_le_of_subset hnd hsubL
  simp only [mapped, List.length_cons, List.length_map] at hle
  exact hle

/-- Dropping an active input `k` while also deactivating a second active input `v ≠ k` lowers
`activeInputs` by at least `2`. -/
theorem activeInputs_drop_two_le {C C' : LPCircuit} {k v : Nat}
    (hk : k < C.varCount) (hv : v < C.varCount) (hne : v ≠ k)
    (hvc : C'.varCount = C.varCount - 1)
    (hk_act : 0 < C.varTotalUses k) (hv_act : 0 < C.varTotalUses v)
    (hv_dead : C'.varTotalUses (shiftDownIdx k v) = 0)
    (hsub : ∀ i, i < C.varCount - 1 → 0 < C'.varTotalUses i →
      0 < C.varTotalUses (shiftUpIdx k i)) :
    C'.activeInputs + 2 ≤ C.activeInputs := by
  let L' := (List.range C'.varCount).filter fun i => decide (0 < C'.varTotalUses i)
  let L := (List.range C.varCount).filter fun i => decide (0 < C.varTotalUses i)
  let mapped := k :: v :: L'.map (shiftUpIdx k)
  have hshift_inj : ∀ a b, shiftUpIdx k a = shiftUpIdx k b → a = b := by
    intro a b h; dsimp only [shiftUpIdx] at h; split at h <;> split at h <;> omega
  have hshift_ne_k : ∀ a, shiftUpIdx k a ≠ k := fun a => by dsimp only [shiftUpIdx]; split <;> omega
  have hv_notin : v ∉ L'.map (shiftUpIdx k) := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨i, hi, hsh⟩
    rcases List.mem_filter.mp hi with ⟨_, hu⟩
    have hu' : 0 < C'.varTotalUses i := of_decide_eq_true hu
    have hi_eq : i = shiftDownIdx k v := by
      dsimp only [shiftUpIdx] at hsh; dsimp only [shiftDownIdx]; split at hsh <;> split <;> omega
    rw [hi_eq, hv_dead] at hu'
    omega
  have hnd : mapped.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hv_notin,
      (List.nodup_range.filter _).map hshift_inj⟩⟩
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact hne rfl
    · rcases List.mem_map.mp hm with ⟨a, _, ha⟩; exact hshift_ne_k a ha
  have hsubL : ∀ w ∈ mapped, w ∈ L := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr hk, decide_eq_true hk_act⟩
    · rcases List.mem_cons.mp hw' with rfl | hmem
      · exact List.mem_filter.mpr ⟨List.mem_range.mpr hv, decide_eq_true hv_act⟩
      · rcases List.mem_map.mp hmem with ⟨i, hi, rfl⟩
        rcases List.mem_filter.mp hi with ⟨hr, hu⟩
        have hi_lt : i < C.varCount - 1 := hvc ▸ List.mem_range.mp hr
        have hu' : 0 < C'.varTotalUses i := of_decide_eq_true hu
        refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_, decide_eq_true (hsub i hi_lt hu')⟩
        dsimp only [shiftUpIdx]; split <;> omega
  have hle := List.Nodup.length_le_of_subset hnd hsubL
  simp only [mapped, List.length_cons, List.length_map] at hle
  dsimp only [LPCircuit.activeInputs]
  exact hle

/-- Number of `AND`-type gates in `C.nlGates` that read input wire `w`. -/
def LPCircuit.varAndUses (C : LPCircuit) (w : Nat) : Nat :=
  (C.nlGates.filter fun g => g.op.isAndType && decide (g.lhs = w ∨ g.rhs = w)).length

/-- FGHK (2016) **Troubled Gate** predicate on nonlinear gate index `j < C.nlGates.length`:
gate `g = C.nlGates[j]` is an `AND`-type gate whose two inputs `u = g.lhs` and `v = g.rhs` are
distinct input variables (`u < C.varCount`, `v < C.varCount`, `u ≠ v`), each of total gate degree
`2` feeding `g` as its unique `AND`-type gate (`varAndUses = 1`), and `g` itself has nonlinear
outdegree `1` (`varNlUses (C.varCount + C.linCount + j) = 1`). -/
def LPCircuit.isTroubledGateAt (C : LPCircuit) (j : Nat) : Bool :=
  match C.nlGates[j]? with
  | none => false
  | some g =>
      g.op.isAndType &&
      decide (g.lhs < C.varCount) &&
      decide (g.rhs < C.varCount) &&
      decide (g.lhs ≠ g.rhs) &&
      decide (C.varGateDeg g.lhs = 2) &&
      decide (C.varGateDeg g.rhs = 2) &&
      decide (C.varAndUses g.lhs = 1) &&
      decide (C.varAndUses g.rhs = 1) &&
      decide (C.varNlUses (C.varCount + C.linCount + j) = 1)

/-- Number of FGHK troubled gates in `C`. -/
def LPCircuit.troubledCount (C : LPCircuit) : Nat :=
  ((List.range C.nlGates.length).filter fun j => C.isTroubledGateAt j).length

/-- Pairwise input disjointness of FGHK troubled gates: distinct troubled gates `j₁ ≠ j₂` have
disjoint input pairs `{lhs₁, rhs₁} ∩ {lhs₂, rhs₂} = ∅`, because every input to a troubled gate has
`varAndUses = 1`. -/
theorem LPCircuit.troubled_gates_disjoint_inputs {C : LPCircuit}
    {j₁ j₂ : Nat} (h1 : j₁ < C.nlGates.length) (h2 : j₂ < C.nlGates.length)
    (hne : j₁ ≠ j₂)
    (ht1 : C.isTroubledGateAt j₁ = true) (ht2 : C.isTroubledGateAt j₂ = true) :
    let g₁ := C.nlGates[j₁]'h1
    let g₂ := C.nlGates[j₂]'h2
    g₁.lhs ≠ g₂.lhs ∧ g₁.lhs ≠ g₂.rhs ∧ g₁.rhs ≠ g₂.lhs ∧ g₁.rhs ≠ g₂.rhs := by
  have h1' := ht1
  have h2' := ht2
  simp only [LPCircuit.isTroubledGateAt, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Bool.and_eq_true, decide_eq_true_eq] at h1' h2'
  have hge2 : ∀ (w : Nat),
      (C.nlGates[j₁]'h1).op.isAndType = true →
      ((C.nlGates[j₁]'h1).lhs = w ∨ (C.nlGates[j₁]'h1).rhs = w) →
      (C.nlGates[j₂]'h2).op.isAndType = true →
      ((C.nlGates[j₂]'h2).lhs = w ∨ (C.nlGates[j₂]'h2).rhs = w) →
      2 ≤ C.varAndUses w := by
    intro w ha1 hr1 ha2 hr2
    have haux : ∀ (gs : List B2Gate) (p : B2Gate → Bool) (a b : Nat),
        (ha : a < gs.length) → (hb : b < gs.length) → a ≠ b →
        p (gs[a]'ha) = true → p (gs[b]'hb) = true →
        2 ≤ (gs.filter p).length := by
      intro gs p
      induction gs with
      | nil => intro a _ ha; exact absurd ha (Nat.not_lt_zero a)
      | cons g gs ih =>
          intro a b ha hb hab hpa hpb
          cases a with
          | zero =>
              cases b with
              | zero => exact absurd rfl hab
              | succ b' =>
                  simp only [List.getElem_cons_zero] at hpa
                  simp only [List.getElem_cons_succ] at hpb
                  simp only [List.filter_cons, hpa, ↓reduceIte, List.length_cons]
                  have hpos : 1 ≤ (gs.filter p).length := by
                    have hmem : gs[b']'(Nat.lt_of_succ_lt_succ hb) ∈ gs.filter p :=
                      List.mem_filter.mpr ⟨List.getElem_mem _, hpb⟩
                    exact List.length_pos_of_mem hmem
                  omega
          | succ a' =>
              cases b with
              | zero =>
                  simp only [List.getElem_cons_succ] at hpa
                  simp only [List.getElem_cons_zero] at hpb
                  simp only [List.filter_cons, hpb, ↓reduceIte, List.length_cons]
                  have hpos : 1 ≤ (gs.filter p).length := by
                    have hmem : gs[a']'(Nat.lt_of_succ_lt_succ ha) ∈ gs.filter p :=
                      List.mem_filter.mpr ⟨List.getElem_mem _, hpa⟩
                    exact List.length_pos_of_mem hmem
                  omega
              | succ b' =>
                  simp only [List.getElem_cons_succ] at hpa hpb
                  have hrec := ih a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
                    (by omega) hpa hpb
                  cases hpg : p g
                  · simp only [List.filter_cons, hpg, Bool.false_eq_true, ↓reduceIte]; exact hrec
                  · simp only [List.filter_cons, hpg, ↓reduceIte, List.length_cons]; omega
    exact haux C.nlGates (fun g => g.op.isAndType && decide (g.lhs = w ∨ g.rhs = w))
      j₁ j₂ h1 h2 hne
      (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨ha1, hr1⟩)
      (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨ha2, hr2⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have h := hge2 (C.nlGates[j₁]'h1).lhs h1'.1.1.1.1.1.1.1.1 (Or.inl rfl)
      h2'.1.1.1.1.1.1.1.1 (Or.inl heq.symm)
    omega
  · intro heq
    have h := hge2 (C.nlGates[j₁]'h1).lhs h1'.1.1.1.1.1.1.1.1 (Or.inl rfl)
      h2'.1.1.1.1.1.1.1.1 (Or.inr heq.symm)
    omega
  · intro heq
    have h := hge2 (C.nlGates[j₁]'h1).rhs h1'.1.1.1.1.1.1.1.1 (Or.inr rfl)
      h2'.1.1.1.1.1.1.1.1 (Or.inl heq.symm)
    omega
  · intro heq
    have h := hge2 (C.nlGates[j₁]'h1).rhs h1'.1.1.1.1.1.1.1.1 (Or.inr rfl)
      h2'.1.1.1.1.1.1.1.1 (Or.inr heq.symm)
    omega

/-- **FGHK (2016) Troubled-Gate Half-Input Ceiling (`|T(C)| ≤ activeInputs(C) / 2`):**
In every `LPCircuit`, the troubled gates claim pairwise-disjoint pairs of active input variables,
so `2 * C.troubledCount ≤ C.activeInputs`. -/
theorem LPCircuit.two_mul_troubledCount_le_activeInputs (C : LPCircuit) :
    2 * C.troubledCount ≤ C.activeInputs := by
  let T := (List.range C.nlGates.length).filter fun j => C.isTroubledGateAt j
  let active := (List.range C.varCount).filter fun i => decide (0 < C.varTotalUses i)
  let pairs : List Nat := T.flatMap fun j =>
    match C.nlGates[j]? with
    | none => []
    | some g => [g.lhs, g.rhs]
  have hT_nodup : T.Nodup := (List.nodup_range).filter _
  have hT_lt : ∀ j ∈ T, j < C.nlGates.length ∧ C.isTroubledGateAt j = true := by
    intro j hj
    rcases List.mem_filter.mp hj with ⟨hr, ht⟩
    exact ⟨List.mem_range.mp hr, ht⟩
  have hpairs_len : pairs.length = 2 * T.length := by
    have haux : ∀ (js : List Nat), (∀ j ∈ js, j < C.nlGates.length) →
        (js.flatMap fun j => match C.nlGates[j]? with | none => [] | some g => [g.lhs, g.rhs]).length =
          2 * js.length := by
      intro js; induction js with
      | nil => intro _; rfl
      | cons j js ih =>
          intro hjs
          have hj := hjs j List.mem_cons_self
          simp only [List.flatMap_cons, List.getElem?_eq_getElem hj, List.length_append,
            List.length_cons, List.length_nil, ih (fun u hu => hjs u (List.mem_cons_of_mem j hu))]
          omega
    exact haux T (fun j hj => (hT_lt j hj).1)
  have hpairs_sub : ∀ w ∈ pairs, w ∈ active := by
    intro w hw
    rcases List.mem_flatMap.mp hw with ⟨j, hj, hmem⟩
    have ⟨hj_lt, hj_tr⟩ := hT_lt j hj
    rw [List.getElem?_eq_getElem hj_lt] at hmem
    have htr := hj_tr
    simp only [LPCircuit.isTroubledGateAt, List.getElem?_eq_getElem hj_lt,
      Bool.and_eq_true, decide_eq_true_eq] at htr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · refine List.mem_filter.mpr ⟨List.mem_range.mpr htr.1.1.1.1.1.1.1.2, ?_⟩
      have hdeg := htr.1.1.1.1.2
      simp only [decide_eq_true_eq, LPCircuit.varTotalUses, hdeg]
      omega
    · refine List.mem_filter.mpr ⟨List.mem_range.mpr htr.1.1.1.1.1.1.2, ?_⟩
      have hdeg := htr.1.1.1.2
      simp only [decide_eq_true_eq, LPCircuit.varTotalUses, hdeg]
      omega
  have hpairs_nodup : pairs.Nodup := by
    have haux : ∀ (js : List Nat), js.Nodup →
        (∀ j ∈ js, j < C.nlGates.length ∧ C.isTroubledGateAt j = true) →
        (js.flatMap fun j => match C.nlGates[j]? with | none => [] | some g => [g.lhs, g.rhs]).Nodup := by
      intro js; induction js with
      | nil => intro _ _; exact List.nodup_nil
      | cons j js ih =>
          intro hnd hjs
          rcases List.nodup_cons.mp hnd with ⟨hnotin, hnd_js⟩
          have ⟨hj_lt, hj_tr⟩ := hjs j List.mem_cons_self
          have hjs_rest := fun u hu => hjs u (List.mem_cons_of_mem j hu)
          simp only [List.flatMap_cons, List.getElem?_eq_getElem hj_lt]
          refine List.nodup_append.mpr ⟨?_, ih hnd_js hjs_rest, ?_⟩
          · have htr := hj_tr
            simp only [LPCircuit.isTroubledGateAt, List.getElem?_eq_getElem hj_lt,
              Bool.and_eq_true, decide_eq_true_eq] at htr
            exact List.nodup_cons.mpr ⟨by simp [htr.1.1.1.1.1.2], List.nodup_singleton _⟩
          · intro a ha b hb heq
            subst heq
            rcases List.mem_flatMap.mp hb with ⟨j', hj', hmem'⟩
            have ⟨hj'_lt, hj'_tr⟩ := hjs_rest j' hj'
            have hne : j ≠ j' := fun h => hnotin (h ▸ hj')
            rw [List.getElem?_eq_getElem hj'_lt] at hmem'
            have hdisj := C.troubled_gates_disjoint_inputs hj_lt hj'_lt hne hj_tr hj'_tr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hmem'
            rcases ha with rfl | rfl <;> rcases hmem' with h | h
            · exact hdisj.1 h
            · exact hdisj.2.1 h
            · exact hdisj.2.2.1 h
            · exact hdisj.2.2.2 h
    exact haux T hT_nodup hT_lt
  have hle := List.Nodup.length_le_of_subset hpairs_nodup hpairs_sub
  rw [hpairs_len] at hle
  exact hle

/-- Corollary: `2 * C.troubledCount ≤ C.varCount` for every `LPCircuit`. -/
theorem LPCircuit.two_mul_troubledCount_le_varCount (C : LPCircuit) :
    2 * C.troubledCount ≤ C.varCount :=
  Nat.le_trans C.two_mul_troubledCount_le_activeInputs C.activeInputs_le_varCount

/-- Demenkov–Kulikov (2011) complexity measure `μ_DK(C) = size(C) + activeInputs(C)`. -/
def dkPotential (C : LPCircuit) : Nat :=
  C.size + C.activeInputs

/-- Upper bound `dkPotential C ≤ C.size + C.varCount`. -/
theorem dkPotential_le (C : LPCircuit) : dkPotential C ≤ C.size + C.varCount :=
  Nat.add_le_add_left C.activeInputs_le_varCount C.size

/-- FGHK (2016) `86`-scaled pure-integer amortized potential
`μ_86(C) = 86 * size(C) + 86 * activeInputs(C) + 2 * troubledCount(C)`. -/
def fghkPotential86 (C : LPCircuit) : Nat :=
  86 * C.size + 86 * C.activeInputs + 2 * C.troubledCount

/-- Exact FGHK (2016) initial ceiling `fghkPotential86 C ≤ 86 * C.size + 87 * C.varCount`. -/
theorem fghkPotential86_le (C : LPCircuit) :
    fghkPotential86 C ≤ 86 * C.size + 87 * C.varCount := by
  have h1 := C.activeInputs_le_varCount
  have h2 := C.two_mul_troubledCount_le_varCount
  dsimp only [fghkPotential86]
  omega

/-- Pure-`Nat` weighted input classification for the `20`-scaled FGHK potential (`0`, `17`, `18`,
or `20`). -/
def LPCircuit.inputWeight20 (C : LPCircuit) (i : Nat) : Nat :=
  if C.varTotalUses i = 0 then 0
  else if C.varGateDeg i = 1 ∧ C.outUses i = 0 then
    if C.varNlUses i = 1 then
      match C.nlGates.find? (fun g => decide (g.lhs = i ∨ g.rhs = i)) with
      | none => 20
      | some g =>
          let other := if g.lhs = i then g.rhs else g.lhs
          if g.op.isAndType && decide (other < C.varCount + C.linCount) then 17
          else
            match C.nlGates.findIdx? (fun g' => decide (g'.lhs = i ∨ g'.rhs = i)) with
            | none => 20
            | some idx =>
                if C.varNlUses (C.varCount + C.linCount + idx) ≤ 1 then 18 else 20
    else 17
  else 20

/-- Every input has weight at most `20` under `inputWeight20`. -/
theorem LPCircuit.inputWeight20_le_20 (C : LPCircuit) (i : Nat) :
    C.inputWeight20 i ≤ 20 := by
  dsimp only [LPCircuit.inputWeight20]
  by_cases h0 : C.varTotalUses i = 0
  · simp only [h0, ↓reduceIte]; decide
  · simp only [h0, ↓reduceIte]
    by_cases h1 : C.varGateDeg i = 1 ∧ C.outUses i = 0
    · simp only [h1]
      by_cases h2 : C.varNlUses i = 1
      · simp only [h2, ↓reduceIte]
        cases C.nlGates.find? (fun g => decide (g.lhs = i ∨ g.rhs = i)) with
        | none => exact Nat.le_refl 20
        | some g =>
            dsimp only
            by_cases h3 : (g.op.isAndType &&
                decide ((if g.lhs = i then g.rhs else g.lhs) < C.varCount + C.linCount)) = true
            · simp only [h3, ↓reduceIte]; decide
            · simp only [h3]
              cases C.nlGates.findIdx? (fun g' => decide (g'.lhs = i ∨ g'.rhs = i)) with
              | none => exact Nat.le_refl 20
              | some idx =>
                  dsimp only
                  by_cases h4 : C.varNlUses (C.varCount + C.linCount + idx) ≤ 1
                  · simp only [h4, ↓reduceIte]; decide
                  · simp only [h4, ↓reduceIte]; exact Nat.le_refl 20
      · simp only [h2, ↓reduceIte]; decide
    · simp only [h1, ↓reduceIte]; exact Nat.le_refl 20

/-- Total weighted input potential `∑_{i < varCount} inputWeight20 C i`. -/
def LPCircuit.weightedInputSum20 (C : LPCircuit) : Nat :=
  ((List.range C.varCount).map (C.inputWeight20)).foldl (· + ·) 0

/-- Upper bound `weightedInputSum20 C ≤ 20 * C.varCount`. -/
theorem LPCircuit.weightedInputSum20_le (C : LPCircuit) :
    C.weightedInputSum20 ≤ 20 * C.varCount := by
  have haux : ∀ (xs : List Nat) (init : Nat), (∀ x ∈ xs, x ≤ 20) →
      xs.foldl (· + ·) init ≤ init + 20 * xs.length := by
    intro xs; induction xs with
    | nil =>
        intro init _
        simp only [List.foldl_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
        exact Nat.le_refl _
    | cons x xs ih =>
        intro init hxs
        have hx := hxs x List.mem_cons_self
        have hrest := fun y hy => hxs y (List.mem_cons_of_mem x hy)
        simp only [List.foldl_cons, List.length_cons]
        have h1 := ih (init + x) hrest
        omega
  have h := haux ((List.range C.varCount).map C.inputWeight20) 0 (fun x hx => by
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact C.inputWeight20_le_20 i)
  simp only [List.length_map, List.length_range, Nat.zero_add] at h
  exact h

/-- `20`-scaled FGHK weighted complexity measure
`μ_20(C) = 20 * size(C) + weightedInputSum20(C)`. -/
def fghkWeightedPotential20 (C : LPCircuit) : Nat :=
  20 * C.size + C.weightedInputSum20

/-- Initial upper bound `fghkWeightedPotential20 C ≤ 20 * C.size + 20 * C.varCount`. -/
theorem fghkWeightedPotential20_le (C : LPCircuit) :
    fghkWeightedPotential20 C ≤ 20 * C.size + 20 * C.varCount :=
  Nat.add_le_add_left C.weightedInputSum20_le (20 * C.size)

/-! ## Section 2: Linear-Prefix Collapse, Variable Restriction & Quadratic Substitution -/

/-- Number of equations in `C.linEqs` of width at most `2`. -/
def LPCircuit.widthLe2Count (C : LPCircuit) : Nat :=
  (C.linEqs.filter fun e => decide (e.wires.length ≤ 2)).length

/-- In any valid `LPCircuit`, every linear equation `e ∈ C.linEqs` must mention at least one linear
wire `u` with `C.varCount ≤ u < C.varCount + C.linCount`.
Proof: if `e.wires` is empty, the remaining `linCount - 1` equations on `linCount` unknowns have a
nonzero homogeneous kernel vector by `gf2_row_dep_of_more_rows`, contradicting `LinValid`
uniqueness; if `e.wires` mentions only free inputs `< C.varCount`, toggling one input flips
`e.lhsVal` while `e.rhs` stays fixed, contradicting `LinValid` existence. -/
theorem linEq_contains_linWire_of_linValid {C : LPCircuit} (hv : C.Valid)
    {q : Nat} (hq : q < C.linEqs.length) :
    ∃ u ∈ (C.linEqs[q]'hq).wires, C.varCount ≤ u ∧ u < C.varCount + C.linCount := by
  rcases hv with ⟨⟨hlen, heqs, _, _⟩, hlin⟩
  set e := C.linEqs[q]'hq
  have he_mem : e ∈ C.linEqs := List.getElem_mem hq
  rcases heqs e he_mem with ⟨_, hnd, hlt⟩
  by_contra hnone
  have hall_var : ∀ w ∈ e.wires, w < C.varCount := by
    intro w hw
    have hw_lt := hlt w hw
    by_contra hge
    exact hnone ⟨w, hw, Nat.le_of_not_lt hge, hw_lt⟩
  cases hws : e.wires with
  | nil =>
      -- `e` is vacuous; the other `linCount - 1` equations have a nonzero kernel vector!
      let otherEqs := C.linEqs.eraseIdx q
      have hother_len : otherEqs.length = C.linCount - 1 := by
        rw [List.length_eraseIdx_of_lt hq, hlen]
      let colRows : List Word :=
        (List.range C.linCount).map fun c =>
          otherEqs.map fun eq => decide (C.varCount + c ∈ eq.wires)
      have hcol_len : colRows.length = C.linCount := by simp [colRows]
      have hcol_cols : ∀ row ∈ colRows, row.length = C.linCount - 1 := by
        intro row hrow
        rcases List.mem_map.mp hrow with ⟨c, _, rfl⟩
        simp only [List.length_map, hother_len]
      have hlin_pos : 0 < C.linCount := by omega
      obtain ⟨dw, hdw_len, ⟨c0, hc0, hdw_c0⟩, hdw_sum⟩ :=
        gf2_row_dep_of_more_rows (C.linCount - 1) colRows hcol_cols (by omega)
      have hdw_lc : dw.length = C.linCount := hdw_len.trans hcol_len
      -- Show `eq.lhsVal (zeroWord varCount ++ dw) = false` for every `eq ∈ otherEqs`
      have hcol_bit : ∀ (rs : List Word) (cs : Word) (idx : Nat),
          (∀ r ∈ rs, r.length = C.linCount - 1) → cs.length = rs.length →
          OracleCircuit.lookup (xorRows (C.linCount - 1) rs cs) idx =
            dotMod2 cs (rs.map fun r => OracleCircuit.lookup r idx) := by
        intro rs cs idx hrs hcs
        induction rs generalizing cs with
        | nil =>
            cases cs with
            | nil => exact lookup_zeroWord _ _
            | cons _ _ => cases hcs
        | cons r rs ih =>
            cases cs with
            | nil => cases hcs
            | cons b bs =>
                have hr := hrs r List.mem_cons_self
                have hrsl := fun w hw => hrs w (List.mem_cons_of_mem r hw)
                cases b
                · simp only [xorRows, List.map_cons, dotMod2, Bool.false_eq_true, ↓reduceIte,
                    Bool.false_and, Bool.false_xor]
                  exact ih bs hrsl (Nat.succ.inj hcs)
                · simp only [xorRows, List.map_cons, dotMod2, ↓reduceIte, Bool.true_and]
                  rw [lookup_wordXor hr (xorRows_length hrsl), ih bs hrsl (Nat.succ.inj hcs)]
      have hker_other : ∀ eq ∈ otherEqs, eq.lhsVal (zeroWord C.varCount ++ dw) = false := by
        intro eq heq_m
        rcases List.getElem_of_mem heq_m with ⟨ridx, hridx, rfl⟩
        have hsum_r : OracleCircuit.lookup (xorRows (C.linCount - 1) colRows dw) ridx = false := by
          rw [hdw_sum, lookup_zeroWord]
        rw [hcol_bit colRows dw ridx hcol_cols hdw_len] at hsum_r
        have hmap_eq : (colRows.map fun r => OracleCircuit.lookup r ridx) =
            (List.range C.linCount).map fun c => decide (C.varCount + c ∈ (otherEqs[ridx]'hridx).wires) := by
          refine List.ext_getElem (by simp [colRows]) fun t ht1 ht2 => ?_
          have ht_lc : t < C.linCount := by simp only [List.length_map, List.length_range] at ht2; exact ht2
          simp only [List.getElem_map, colRows, List.getElem_range, OracleCircuit.lookup,
            List.getElem?_map, List.getElem?_eq_getElem hridx, Option.map_some, Option.getD_some]
        rw [hmap_eq] at hsum_r
        -- Relate `eq.lhsVal (zeroWord varCount ++ dw)` to `dotMod2 dw (indicator of eq.wires)`
        have heq_in : otherEqs[ridx]'hridx ∈ C.linEqs := List.mem_of_mem_eraseIdx (List.getElem_mem hridx)
        rcases heqs _ heq_in with ⟨_, heq_nd, heq_lt⟩
        have hdot_lhs : ∀ (ws : List Nat) (r : Bool), ws.Nodup →
            (∀ u ∈ ws, u < C.varCount + C.linCount) →
            (LinEq.mk ws r).lhsVal (zeroWord C.varCount ++ dw) =
              dotMod2 dw ((List.range C.linCount).map fun c => decide (C.varCount + c ∈ ws)) := by
          intro ws r hws_nd hws_lt
          induction ws with
          | nil =>
              have hzero_map : ((List.range C.linCount).map fun c =>
                  decide (C.varCount + c ∈ ([] : List Nat))) = zeroWord C.linCount := by
                refine List.ext_getElem (by simp [zeroWord]) fun t ht1 ht2 => ?_
                simp only [List.getElem_map, List.not_mem_nil, decide_false,
                  zeroWord, List.getElem_replicate]
              rw [hzero_map, dotMod2_zeroWord_right]
              rfl
          | cons u us ihu =>
              rcases List.nodup_cons.mp hws_nd with ⟨hu_notin, hus_nd⟩
              have hu_lt := hws_lt u List.mem_cons_self
              have hus_lt := fun z hz => hws_lt z (List.mem_cons_of_mem u hz)
              rw [LinEq.lhsVal_cons, ihu hus_nd hus_lt]
              by_cases hu_var : u < C.varCount
              · rw [lookup_append_left_lt (by rw [zeroWord_length]; exact hu_var), lookup_zeroWord,
                  Bool.false_xor]
                congr 1
                refine List.ext_getElem (by simp) fun t ht1 ht2 => ?_
                simp only [List.getElem_map, List.getElem_range, List.mem_cons]
                have hne : C.varCount + t ≠ u := by omega
                simp only [hne, false_or]
              · have hc_lt : u - C.varCount < C.linCount := by omega
                have hlook_u : OracleCircuit.lookup (zeroWord C.varCount ++ dw) u =
                    OracleCircuit.lookup dw (u - C.varCount) := by
                  rw [lookup_append_right_ge (by rw [zeroWord_length]; omega), zeroWord_length]
                have hmap_xor :
                    ((List.range C.linCount).map fun c => decide (C.varCount + c ∈ u :: us)) =
                    wordXor (unitWord C.linCount (u - C.varCount))
                      ((List.range C.linCount).map fun c => decide (C.varCount + c ∈ us)) := by
                  refine List.ext_getElem
                    (by rw [List.length_map, List.length_range,
                      wordXor_len (unitWord_length C.linCount _) (by simp)])
                    fun t ht1 ht2 => ?_
                  have ht_lc : t < C.linCount := by simp at ht1; exact ht1
                  rw [← lookup_eq_getElem ht1, ← lookup_eq_getElem ht2,
                    lookup_wordXor (unitWord_length C.linCount _) (by simp),
                    lookup_unitWord ht_lc]
                  rw [lookup_eq_getElem (by simp; exact ht_lc),
                    lookup_eq_getElem (by simp; exact ht_lc)]
                  simp only [List.getElem_map, List.getElem_range, List.mem_cons]
                  by_cases htu : t = u - C.varCount
                  · subst htu
                    have heq_u : C.varCount + (u - C.varCount) = u := by omega
                    simp only [heq_u, hu_notin, or_false, decide_true, decide_false,
                      Bool.true_xor, Bool.not_false]
                  · have hne_u : C.varCount + t ≠ u := by omega
                    simp only [hne_u, false_or, decide_eq_false htu, Bool.false_xor]
                rw [hmap_xor, dotMod2_wordXor_right dw _ _
                  ((unitWord_length C.linCount _).trans (by simp)),
                  dotMod2_unitWord hdw_lc hc_lt, hlook_u]
        rw [hdot_lhs _ _ heq_nd heq_lt, hsum_r]
      -- Now `w₀` and `wordXor w₀ dw` are TWO DISTINCT solutions on `x = zeroWord C.varCount`!
      obtain ⟨w₀, ⟨hw₀_len, hw₀_sat⟩, hw₀_uniq⟩ := hlin (zeroWord C.varCount) (zeroWord_length _)
      let w₁ := wordXor w₀ dw
      have hw₁_len : w₁.length = C.linCount := wordXor_len hw₀_len hdw_lc
      have hw₁_sat : ∀ eq ∈ C.linEqs, eq.Satisfied (zeroWord C.varCount ++ w₁) := by
        intro eq heq_m
        rcases List.getElem_of_mem heq_m with ⟨idx, hidx, rfl⟩
        by_cases hiq : idx = q
        · subst hiq
          have he0 := hw₀_sat (C.linEqs[idx]'hidx) (List.getElem_mem hidx)
          dsimp only [LinEq.Satisfied, LinEq.lhsVal] at he0 ⊢
          change (e.wires.foldl _ false) = e.rhs at he0 ⊢
          rw [hws] at he0 ⊢
          exact he0
        · have hmem_other : C.linEqs[idx]'hidx ∈ otherEqs := by
            by_cases hlt_q : idx < q
            · refine List.mem_iff_getElem.mpr ⟨idx, by rw [hother_len, ← hlen]; omega, ?_⟩
              simp only [otherEqs, List.getElem_eraseIdx, hlt_q, ↓reduceDIte]
            · refine List.mem_iff_getElem.mpr ⟨idx - 1, by rw [hother_len, ← hlen]; omega, ?_⟩
              have hnot : ¬ (idx - 1 < q) := by omega
              simp only [otherEqs, List.getElem_eraseIdx, hnot, ↓reduceDIte]
              have hadd : idx - 1 + 1 = idx := by omega
              simp only [hadd]
          have hker := hker_other _ hmem_other
          have hsat0 := hw₀_sat _ (List.getElem_mem hidx)
          dsimp only [LinEq.Satisfied] at hsat0 ⊢
          have happ : zeroWord C.varCount ++ w₁ =
              wordXor (zeroWord C.varCount ++ w₀) (zeroWord C.varCount ++ dw) := by
            rw [wordXor_append (rfl : (zeroWord C.varCount).length = (zeroWord C.varCount).length),
              wordXor_self (zeroWord_length C.varCount)]
          rw [happ,
            (C.linEqs[idx]'hidx).lhsVal_wordXor
              (by rw [List.length_append, zeroWord_length, hw₀_len])
              (by rw [List.length_append, zeroWord_length, hdw_lc]),
            hsat0, hker, Bool.xor_false]
      have heq_w : w₁ = w₀ := hw₀_uniq w₁ ⟨hw₁_len, hw₁_sat⟩
      have hbit := congrArg (fun w => OracleCircuit.lookup w c0) heq_w
      dsimp only [w₁] at hbit
      rw [lookup_wordXor hw₀_len hdw_lc, hdw_c0] at hbit
      cases hb : OracleCircuit.lookup w₀ c0 <;> rw [hb] at hbit <;> cases hbit
  | cons u us =>
      have hu_lt : u < C.varCount := hall_var u (hws ▸ List.mem_cons_self)
      have hu_notin : u ∉ us := by rw [hws] at hnd; exact (List.nodup_cons.mp hnd).1
      obtain ⟨w₀, ⟨hw₀_len, hw₀_sat⟩, _⟩ := hlin (zeroWord C.varCount) (zeroWord_length _)
      obtain ⟨w₁, ⟨hw₁_len, hw₁_sat⟩, _⟩ := hlin (unitWord C.varCount u) (unitWord_length _ _)
      have hs0 := hw₀_sat e he_mem
      have hs1 := hw₁_sat e he_mem
      have hzero_ws : ∀ (ws : List Nat) (r : Bool) (w : Word),
          (∀ v ∈ ws, v < C.varCount) →
          (LinEq.mk ws r).lhsVal (zeroWord C.varCount ++ w) = false := by
        intro ws r w hws_v
        induction ws with
        | nil => rfl
        | cons v vs ihv =>
            rw [LinEq.lhsVal_cons,
              lookup_append_left_lt (by rw [zeroWord_length]; exact hws_v v List.mem_cons_self),
              lookup_zeroWord, Bool.false_xor]
            exact ihv (fun z hz => hws_v z (List.mem_cons_of_mem v hz))
      have hunit_ws : ∀ (ws : List Nat) (r : Bool) (w : Word),
          (∀ v ∈ ws, v < C.varCount) → u ∉ ws →
          (LinEq.mk ws r).lhsVal (unitWord C.varCount u ++ w) = false := by
        intro ws r w hws_v hnot
        induction ws with
        | nil => rfl
        | cons v vs ihv =>
            have hv := hws_v v List.mem_cons_self
            have hne : v ≠ u := fun h => hnot (h ▸ List.mem_cons_self)
            rw [LinEq.lhsVal_cons,
              lookup_append_left_lt (by rw [unitWord_length]; exact hv),
              lookup_unitWord hv, decide_eq_false hne, Bool.false_xor]
            exact ihv (fun z hz => hws_v z (List.mem_cons_of_mem v hz))
              (fun h => hnot (List.mem_cons_of_mem v h))
      have h0 : e.lhsVal (zeroWord C.varCount ++ w₀) = false := by
        rcases e with ⟨ew, er⟩
        exact hzero_ws ew er w₀ hall_var
      have h1 : e.lhsVal (unitWord C.varCount u ++ w₁) = true := by
        rcases e with ⟨ew, er⟩
        dsimp only at hws hall_var
        subst hws
        rw [LinEq.lhsVal_cons,
          lookup_append_left_lt (by rw [unitWord_length]; exact hu_lt),
          lookup_unitWord hu_lt, decide_eq_true rfl,
          hunit_ws us er w₁ (fun z hz => hall_var z (List.mem_cons_of_mem u hz)) hu_notin]
        rfl
      dsimp only [LinEq.Satisfied] at hs0 hs1
      rw [h0] at hs0
      rw [h1] at hs1
      exact Bool.false_ne_true (hs0.trans hs1.symm)

/-- In any valid `LPCircuit`, every linear wire `u` (`C.varCount ≤ u < C.varCount + C.linCount`)
appears in at least one linear equation `e ∈ C.linEqs` (`0 < C.varLinUses u`).
Proof: otherwise flipping bit `u - C.varCount` in `w` produces a second distinct solution to all
equations in `C.linEqs`, contradicting `LinValid` uniqueness. -/
theorem linWire_used_in_linEqs_of_linValid {C : LPCircuit} (hv : C.Valid)
    {u : Nat} (hlo : C.varCount ≤ u) (hhi : u < C.varCount + C.linCount) :
    0 < C.varLinUses u := by
  by_contra h0
  have hnone : ∀ e ∈ C.linEqs, u ∉ e.wires := by
    intro e he hmem
    have hpos := varLinUses_pos_of_mem he hmem
    omega
  obtain ⟨w₀, ⟨hw₀_len, hw₀_sat⟩, hw₀_uniq⟩ := hv.2 (zeroWord C.varCount) (zeroWord_length _)
  let c := u - C.varCount
  have hc : c < C.linCount := by omega
  let w₁ := wordXor w₀ (unitWord C.linCount c)
  have hw₁_len : w₁.length = C.linCount := wordXor_len hw₀_len (unitWord_length _ _)
  have hw₁_sat : ∀ e ∈ C.linEqs, e.Satisfied (zeroWord C.varCount ++ w₁) := by
    intro e he
    have hu_not := hnone e he
    have hsat0 := hw₀_sat e he
    dsimp only [LinEq.Satisfied] at hsat0 ⊢
    have heq_lhs : ∀ (ws : List Nat) (r : Bool), u ∉ ws →
        (LinEq.mk ws r).lhsVal (zeroWord C.varCount ++ w₁) =
          (LinEq.mk ws r).lhsVal (zeroWord C.varCount ++ w₀) := by
      intro ws r hnot
      induction ws with
      | nil => rfl
      | cons v vs ih =>
          have hv_ne : v ≠ u := fun h => hnot (h ▸ List.mem_cons_self)
          rw [LinEq.lhsVal_cons, LinEq.lhsVal_cons, ih (fun h => hnot (List.mem_cons_of_mem v h))]
          congr 1
          by_cases hv_lt : v < C.varCount
          · rw [lookup_append_left_lt (by rw [zeroWord_length]; exact hv_lt),
              lookup_append_left_lt (by rw [zeroWord_length]; exact hv_lt)]
          · by_cases hv_tot : v < C.varCount + C.linCount
            · have hv' : v - C.varCount < C.linCount := by omega
              rw [lookup_append_right_ge (by rw [zeroWord_length]; omega),
                lookup_append_right_ge (by rw [zeroWord_length]; omega), zeroWord_length]
              dsimp only [w₁]
              rw [lookup_wordXor hw₀_len (unitWord_length _ _), lookup_unitWord hv',
                decide_eq_false (by omega), Bool.xor_false]
            · simp only [OracleCircuit.lookup]
              rw [List.getElem?_eq_none (by rw [List.length_append, zeroWord_length, hw₁_len]; omega),
                List.getElem?_eq_none (by rw [List.length_append, zeroWord_length, hw₀_len]; omega)]
    rw [heq_lhs e.wires e.rhs hu_not]
    exact hsat0
  have heq := hw₀_uniq w₁ ⟨hw₁_len, hw₁_sat⟩
  have hbit := congrArg (fun w => OracleCircuit.lookup w c) heq
  dsimp only [w₁] at hbit
  rw [lookup_wordXor hw₀_len (unitWord_length _ _), lookup_unitWord hc, decide_eq_true rfl] at hbit
  cases hb : OracleCircuit.lookup w₀ c <;> rw [hb] at hbit <;> cases hbit

/-- Removes an unused input variable `i < C.varCount` (`C.varTotalUses i = 0`) from `C`, shifting
all wire indices `> i` down by `1`. -/
def LPCircuit.dropUnusedVar (C : LPCircuit) (i : Nat) : LPCircuit :=
  ⟨C.varCount - 1, C.linCount,
    C.linEqs.map (LinEq.mapWires (shiftDownIdx i)),
    C.nlGates.map (substWireInGateLP i (.const false)),
    substWireInOutLP i (.const false) C.out⟩

/-- `dropUnusedVar` preserves gate count `size` exactly. -/
@[simp] theorem LPCircuit.dropUnusedVar_size (C : LPCircuit) (i : Nat) :
    (C.dropUnusedVar i).size = C.size := by
  simp only [LPCircuit.dropUnusedVar, LPCircuit.size, List.length_map]

/-- `dropUnusedVar` preserves `Computes` on `fun z' => f (insertBit z' i false)`, guarantees
`f (insertBit z' i false) = f (insertBit z' i true)` (so `isAffineDisperser_restrictVar_unused`
applies), and never increases `activeInputs`. -/
theorem LPCircuit.dropUnusedVar_spec {C : LPCircuit} {f : Word → Bool} {i : Nat}
    (hcomp : C.Computes f) (h2 : 2 ≤ C.varCount) (hi : i < C.varCount) (h0 : C.varTotalUses i = 0) :
    (C.dropUnusedVar i).Computes (fun z' => f (insertBit z' i false)) ∧
    (∀ z' : Word, z'.length = C.varCount - 1 →
      f (insertBit z' i false) = f (insertBit z' i true)) ∧
    (C.dropUnusedVar i).activeInputs ≤ C.activeInputs := by
  rcases hcomp with ⟨⟨hwf, hlin⟩, heval⟩
  rcases hwf with ⟨hlen, heqs, hnlwf, hout⟩
  have hlin0 : ∀ e ∈ C.linEqs, i ∉ e.wires := by
    intro e he hmem
    have hpos := varLinUses_pos_of_mem he hmem
    dsimp only [LPCircuit.varTotalUses, LPCircuit.varGateDeg] at h0
    omega
  have hnl0 : ∀ g ∈ C.nlGates, gateReadsWire g i = false := by
    intro g hg
    cases h : gateReadsWire g i
    · rfl
    · have hpos := varNlUses_pos_of_mem hg h
      dsimp only [LPCircuit.varTotalUses, LPCircuit.varGateDeg] at h0
      omega
  have hout0 : ∀ neg, C.out ≠ .wire i neg := by
    intro neg h
    dsimp only [LPCircuit.varTotalUses, LPCircuit.outUses] at h0
    rw [h] at h0; simp only [↓reduceIte] at h0; omega
  have hwf' : (C.dropUnusedVar i).WellFormed := by
    refine ⟨by simp only [LPCircuit.dropUnusedVar, List.length_map, hlen], ?_, ?_, ?_⟩
    · intro e' he'
      rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      rcases heqs e he with ⟨hl3, _, hlt⟩
      refine ⟨Nat.le_trans (cancelWireDups_length_le _) (by rw [List.length_map]; exact hl3),
        cancelWireDups_nodup _, ?_⟩
      intro w hw
      rcases List.mem_map.mp (cancelWireDups_subset hw) with ⟨u, hu, rfl⟩
      have hu_lt := hlt u hu
      have hu_ne : u ≠ i := fun h => hlin0 e he (h ▸ hu)
      dsimp only [LPCircuit.dropUnusedVar, shiftDownIdx]
      split <;> omega
    · intro j hj
      simp only [LPCircuit.dropUnusedVar, List.length_map] at hj
      simp only [LPCircuit.dropUnusedVar, List.getElem_map]
      have hg := hnlwf j hj
      dsimp only [substWireInGateLP]
      by_cases hlk : (C.nlGates[j]'hj).lhs = i <;> by_cases hrk : (C.nlGates[j]'hj).rhs = i <;>
        simp only [hlk, hrk, ↓reduceIte]
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by dsimp only [shiftDownIdx]; split <;> omega⟩
      · exact ⟨by dsimp only [shiftDownIdx]; split <;> omega, by omega⟩
      · exact ⟨by dsimp only [shiftDownIdx]; split <;> omega,
          by dsimp only [shiftDownIdx]; split <;> omega⟩
    · simp only [LPCircuit.dropUnusedVar, List.length_map]
      cases ho : C.out with
      | const _ => rfl
      | wire w neg =>
          rw [ho] at hout
          simp only [B2Out.valid, decide_eq_true_eq] at hout
          have hne : w ≠ i := fun h => hout0 neg (h ▸ ho)
          dsimp only [substWireInOutLP]
          simp only [hne, ↓reduceIte, B2Out.valid, decide_eq_true_eq]
          dsimp only [shiftDownIdx]; split <;> omega
  have hdrop_ins : ∀ (z' w : Word) (b : Bool), z'.length = C.varCount - 1 →
      dropBit (insertBit z' i b ++ w) i = z' ++ w := by
    intro z' w b hz'
    have hins_len : (insertBit z' i b).length = C.varCount := insertBit_length hz' hi
    dsimp only [dropBit]
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      ← List.append_assoc]
    congr 1
    exact dropBit_insertBit hz' hi
  have hmap_lhs : ∀ (e : LinEq) (z' w : Word) (b : Bool), e ∈ C.linEqs →
      z'.length = C.varCount - 1 → w.length = C.linCount →
      (e.mapWires (shiftDownIdx i)).lhsVal (z' ++ w) = e.lhsVal (insertBit z' i b ++ w) := by
    intro e z' w b he hz' hw
    have hins_len : (insertBit z' i b).length = C.varCount := insertBit_length hz' hi
    have htot : (insertBit z' i b ++ w).length = C.varCount + C.linCount := by
      rw [List.length_append, hins_len, hw]
    rw [← hdrop_ins z' w b hz']
    refine LinEq.mapWires_lhsVal fun u hu => ?_
    have hu_lt := (heqs e he).2.2 u hu
    have hu_ne : u ≠ i := fun h => hlin0 e he (h ▸ hu)
    exact lookup_dropBit_shiftDown (by omega) (by omega) hu_ne
  have hlin' : (C.dropUnusedVar i).LinValid := by
    intro z' hz'
    have hz'' : z'.length = C.varCount - 1 := hz'
    obtain ⟨w, ⟨hw, hwsat⟩, hwuniq⟩ := hlin (insertBit z' i false) (insertBit_length hz'' hi)
    refine ⟨w, ⟨hw, fun e' he' => ?_⟩, fun w' ⟨hw', hsat'⟩ => ?_⟩
    · rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      dsimp only [LinEq.Satisfied]
      rw [hmap_lhs e z' w false he hz'' hw]
      exact hwsat e he
    · refine hwuniq w' ⟨hw', fun e he => ?_⟩
      have h := hsat' (e.mapWires (shiftDownIdx i)) (List.mem_map.mpr ⟨e, he, rfl⟩)
      dsimp only [LinEq.Satisfied] at h ⊢
      rw [← hmap_lhs e z' w' false he hz'' hw']
      exact h
  have hcomp_bit : ∀ (b : Bool), (C.dropUnusedVar i).Computes (fun z' => f (insertBit z' i b)) := by
    intro b
    refine ⟨⟨hwf', hlin'⟩, fun z' hz' w hw hsat' => ?_⟩
    have hz'' : z'.length = C.varCount - 1 := hz'
    have hins_len : (insertBit z' i b).length = C.varCount := insertBit_length hz'' hi
    have hsat : ∀ e ∈ C.linEqs, e.Satisfied (insertBit z' i b ++ w) := by
      intro e he
      have h := hsat' (e.mapWires (shiftDownIdx i)) (List.mem_map.mpr ⟨e, he, rfl⟩)
      dsimp only [LinEq.Satisfied] at h ⊢
      rw [← hmap_lhs e z' w b he hz'' hw]
      exact h
    -- Since no gate semantically reads wire `i`, evaluating `C.nlGates` gives the same values on
    -- all wires `≠ i` regardless of `b`!
    have hev_ignore : ∀ (gs : List B2Gate) (vals : Word),
        i < vals.length →
        (∀ g ∈ gs, gateReadsWire g i = false) →
        (∀ (j : Nat) (hj : j < gs.length),
          (gs[j]'hj).lhs < vals.length + j ∧ (gs[j]'hj).rhs < vals.length + j) →
        evalB2Gates (gs.map (substWireInGateLP i (.const false))) (dropBit vals i) =
          dropBit (evalB2Gates gs vals) i := by
      intro gs; induction gs with
      | nil => intro _ _ _ _; rfl
      | cons g gs ih =>
          intro vals hi_v hgs hwf_g
          have hg0 := hgs g List.mem_cons_self
          have hg_wf := hwf_g 0 (Nat.zero_lt_succ _)
          simp only [List.getElem_cons_zero, Nat.add_zero] at hg_wf
          simp only [List.map_cons, evalB2Gates]
          have hstep : (substWireInGateLP i (.const false) g).op.eval
              (OracleCircuit.lookup (dropBit vals i) (substWireInGateLP i (.const false) g).lhs)
              (OracleCircuit.lookup (dropBit vals i) (substWireInGateLP i (.const false) g).rhs) =
              g.op.eval (OracleCircuit.lookup vals g.lhs) (OracleCircuit.lookup vals g.rhs) := by
            have hdl_f : g.lhs = i → b2OpDependsLeft g.op = false := by
              intro hl; simp only [gateReadsWire, hl, decide_true, Bool.and_true,
                Bool.or_eq_false_iff] at hg0; exact hg0.1
            have hdr_f : g.rhs = i → b2OpDependsRight g.op = false := by
              intro hr; simp only [gateReadsWire, hr, decide_true, Bool.and_true,
                Bool.or_eq_false_iff] at hg0; exact hg0.2
            have hfixL : ∀ (op : B2Op) (c a b : Bool), (op.fixLeft c).eval a b = op.eval c b :=
              fun op c a b => by cases c <;> cases a <;> cases b <;> rfl
            have hfixR : ∀ (op : B2Op) (c a b : Bool), (op.fixRight c).eval a b = op.eval a c :=
              fun op c a b => by cases c <;> cases a <;> cases b <;> rfl
            dsimp only [substWireInGateLP]
            by_cases hlk : g.lhs = i <;> by_cases hrk : g.rhs = i <;> simp only [hlk, hrk, ↓reduceIte]
            · rw [hfixR, hfixL,
                b2Op_eval_indep_left (hdl_f hlk) false (OracleCircuit.lookup vals g.lhs) false,
                b2Op_eval_indep_right (hdr_f hrk) (OracleCircuit.lookup vals g.lhs)
                  false (OracleCircuit.lookup vals g.rhs), hlk, hrk]
            · rw [hfixL,
                b2Op_eval_indep_left (hdl_f hlk) false (OracleCircuit.lookup vals g.lhs),
                lookup_dropBit_shiftDown hi_v hg_wf.2 hrk, hlk]
            · rw [hfixR,
                b2Op_eval_indep_right (hdr_f hrk) _ false (OracleCircuit.lookup vals g.rhs),
                lookup_dropBit_shiftDown hi_v hg_wf.1 hlk, hrk]
            · rw [lookup_dropBit_shiftDown hi_v hg_wf.1 hlk,
                lookup_dropBit_shiftDown hi_v hg_wf.2 hrk]
          rw [hstep]
          set v := g.op.eval (OracleCircuit.lookup vals g.lhs) (OracleCircuit.lookup vals g.rhs)
          have happ : dropBit vals i ++ [v] = dropBit (vals ++ [v]) i := by
            dsimp only [dropBit]
            rw [List.take_append_of_le_length (Nat.le_of_lt hi_v),
              List.drop_append_of_le_length hi_v, List.append_assoc]
          rw [happ]
          refine ih (vals ++ [v]) (by simp; omega)
            (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) fun j hj => ?_
          have h := hwf_g (j + 1) (Nat.succ_lt_succ hj)
          simp only [List.getElem_cons_succ] at h
          simp only [List.length_append, List.length_singleton]
          exact ⟨by omega, by omega⟩
    dsimp only [LPCircuit.dropUnusedVar]
    rw [← hdrop_ins z' w b hz'',
      hev_ignore C.nlGates (insertBit z' i b ++ w) (by rw [List.length_append, hins_len, hw]; omega)
        hnl0 (fun j hj => by rw [List.length_append, hins_len, hw]; exact hnlwf j hj)]
    have htot_len : (evalB2Gates C.nlGates (insertBit z' i b ++ w)).length =
        C.varCount + C.linCount + C.nlGates.length := by
      rw [evalB2Gates_length, List.length_append, hins_len, hw]; rfl
    cases ho : C.out with
    | const c =>
        have h1 := heval _ hins_len w hw hsat
        rw [ho] at h1; exact h1
    | wire u neg =>
        have hu_ne : u ≠ i := fun h => hout0 neg (h ▸ ho)
        have hu_lt : u < (evalB2Gates C.nlGates (insertBit z' i b ++ w)).length := by
          rw [ho] at hout; simp only [B2Out.valid, decide_eq_true_eq] at hout; omega
        dsimp only [substWireInOutLP]
        simp only [hu_ne, ↓reduceIte, B2Out.eval]
        rw [lookup_dropBit_shiftDown (by omega) hu_lt hu_ne]
        have h1 := heval _ hins_len w hw hsat
        rw [ho] at h1; exact h1
  have hunused : ∀ z' : Word, z'.length = C.varCount - 1 →
      f (insertBit z' i false) = f (insertBit z' i true) := by
    intro z' hz'
    obtain ⟨w, ⟨hw, hsat⟩, _⟩ := hlin' z' hz'
    have h0' := (hcomp_bit false).2 z' hz' w hw hsat
    have h1' := (hcomp_bit true).2 z' hz' w hw hsat
    exact h0'.symm.trans h1'
  refine ⟨hcomp_bit false, hunused, ?_⟩
  let L' := (List.range (C.dropUnusedVar i).varCount).filter fun t =>
    decide (0 < (C.dropUnusedVar i).varTotalUses t)
  let L := (List.range C.varCount).filter fun t => decide (0 < C.varTotalUses t)
  have hshift_inj : ∀ a b, shiftUpIdx i a = shiftUpIdx i b → a = b := by
    intro a b h; dsimp only [shiftUpIdx] at h; split at h <;> split at h <;> omega
  have hsubL : ∀ w ∈ L'.map (shiftUpIdx i), w ∈ L := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨t, ht, rfl⟩
    rcases List.mem_filter.mp ht with ⟨hr, hu⟩
    have ht_lt : t < C.varCount - 1 := List.mem_range.mp hr
    have hu' : 0 < (C.dropUnusedVar i).varTotalUses t := of_decide_eq_true hu
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (by dsimp only [shiftUpIdx]; split <;> omega), ?_⟩
    simp only [decide_eq_true_eq]
    dsimp only [LPCircuit.varTotalUses, LPCircuit.varGateDeg] at hu' ⊢
    by_cases hlin_p : 0 < (C.dropUnusedVar i).varLinUses t
    · obtain ⟨e', he'⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hlin_p)
      rcases List.mem_filter.mp he' with ⟨he'_m, ht_in⟩
      rcases List.mem_map.mp he'_m with ⟨e, he, rfl⟩
      rcases List.mem_map.mp (cancelWireDups_subset (of_decide_eq_true ht_in)) with ⟨u, hu_e, hu_sh⟩
      have hu_ne : u ≠ i := fun h => hlin0 e he (h ▸ hu_e)
      have hu_eq : u = shiftUpIdx i t := by
        dsimp only [shiftDownIdx] at hu_sh; dsimp only [shiftUpIdx]; split at hu_sh <;> split <;> omega
      have hpos := varLinUses_pos_of_mem he (hu_eq ▸ hu_e)
      omega
    · by_cases hnl_p : 0 < (C.dropUnusedVar i).varNlUses t
      · obtain ⟨g', hg'⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hnl_p)
        rcases List.mem_filter.mp hg' with ⟨hg'_m, ht_in⟩
        rcases List.mem_map.mp hg'_m with ⟨g, hg, rfl⟩
        rcases substWireInGateLP_readsWire ht_in with hg_rd | ⟨_, _, hcontra, _⟩
        · have hpos := varNlUses_pos_of_mem hg hg_rd
          omega
        · cases hcontra
      · have hout_p : 0 < (C.dropUnusedVar i).outUses t := by omega
        cases ho : C.out with
        | const _ =>
            dsimp only [LPCircuit.outUses, LPCircuit.dropUnusedVar] at hout_p
            rw [ho] at hout_p; simp only [substWireInOutLP] at hout_p; omega
        | wire w neg =>
            have hw_ne : w ≠ i := fun h => hout0 neg (h ▸ ho)
            dsimp only [LPCircuit.outUses, LPCircuit.dropUnusedVar] at hout_p ⊢
            rw [ho] at hout_p ⊢
            simp only [substWireInOutLP, hw_ne, ↓reduceIte] at hout_p
            by_cases hshw : shiftDownIdx i w = t
            · have hw_eq : w = shiftUpIdx i t := by
                dsimp only [shiftDownIdx] at hshw; dsimp only [shiftUpIdx]; split at hshw <;> split <;> omega
              simp only [hw_eq, ↓reduceIte]; omega
            · simp only [hshw, ↓reduceIte] at hout_p; omega
  have hle := List.Nodup.length_le_of_subset ((List.nodup_range.filter _).map hshift_inj) hsubL
  rw [List.length_map] at hle
  exact hle

/-- Eliminates linear wire `u` (`C.varCount ≤ u < C.varCount + C.linCount`) using equation
`q < C.linEqs.length` of width `≤ 2` (`e_q.wires = [u]`, `[u, v]`, or `[v, u]`): substitutes
`u := rep` into every remaining linear equation, nonlinear gate, and `out`, erases equation `q`,
and shifts wire indices `> u` down by `1`. -/
def LPCircuit.elimLinWire (C : LPCircuit) (q u : Nat) (rep : B2Out) : LPCircuit :=
  ⟨C.varCount, C.linCount - 1,
    ((C.linEqs.eraseIdx q).map fun e => (e.substWire u rep).mapWires (shiftDownIdx u)),
    C.nlGates.map (substWireInGateLP u rep),
    substWireInOutLP u rep C.out⟩

/-- `elimLinWire` reduces `size` by `1` whenever `q < C.linEqs.length`. -/
theorem LPCircuit.elimLinWire_size {C : LPCircuit} {q : Nat} (hq : q < C.linEqs.length)
    (u : Nat) (rep : B2Out) :
    (C.elimLinWire q u rep).size + 1 = C.size := by
  simp only [LPCircuit.elimLinWire, LPCircuit.size, List.length_map, List.length_eraseIdx_of_lt hq]
  omega

/-- Complete specification of `LPCircuit.collapseLinEqAt`: given ANY equation `q < C.linEqs.length`
with width `≤ 2` in a valid circuit `C` computing `f`, there exists an `LPCircuit` `C'` with:
1. `C'.varCount = C.varCount`,
2. `C'.size + 1 = C.size` and `C'.nlGates.length = C.nlGates.length`,
3. `C'.Computes f`,
4. `C'.activeInputs ≤ C.activeInputs`,
5. `C.widthLe2Count - 1 ≤ C'.widthLe2Count`. -/
theorem LPCircuit.collapseLinEqAt {C : LPCircuit} {f : Word → Bool}
    (hcomp : C.Computes f) (hvc_pos : 0 < C.varCount) {q : Nat} (hq : q < C.linEqs.length)
    (hw2 : (C.linEqs[q]'hq).wires.length ≤ 2) :
    ∃ (u : Nat) (rep : B2Out),
      let C' := C.elimLinWire q u rep
      C.varCount ≤ u ∧ u < C.varCount + C.linCount ∧
      C'.varCount = C.varCount ∧
      C'.size + 1 = C.size ∧
      C'.nlGates.length = C.nlGates.length ∧
      C'.Computes f ∧
      C'.activeInputs ≤ C.activeInputs ∧
      C.widthLe2Count - 1 ≤ C'.widthLe2Count := by
  rcases hcomp with ⟨hv, heval⟩
  have ⟨hwf, hlin⟩ := hv
  rcases hwf with ⟨hlen, heqs, hnlwf, hout⟩
  obtain ⟨u, hu_mem, hu_lo, hu_hi⟩ := linEq_contains_linWire_of_linValid hv hq
  set eq := C.linEqs[q]'hq
  have heq_mem : eq ∈ C.linEqs := List.getElem_mem hq
  rcases heqs eq heq_mem with ⟨_, heq_nd, heq_lt⟩
  have hex_rep : ∃ rep : B2Out,
      rep.valid (C.varCount + C.linCount) = true ∧
      (∀ v neg, rep = .wire v neg → v ≠ u ∧ v ∈ eq.wires) ∧
      (∀ vals : Word, eq.Satisfied vals ↔ OracleCircuit.lookup vals u = rep.eval vals) := by
    have hrest_len : (eq.wires.erase u).length ≤ 1 := by
      have h1 := List.length_erase_of_mem hu_mem
      have h2 : eq.wires.length ≤ 2 := hw2
      omega
    cases hrw : eq.wires.erase u with
    | nil =>
        refine ⟨.const eq.rhs, rfl, (fun _ _ h => nomatch h), fun vals => ?_⟩
        have hlhs := lhsVal_erase_mem vals (r := eq.rhs) hu_mem
        rw [hrw] at hlhs
        dsimp only [LinEq.Satisfied, B2Out.eval]
        have hl0 : (LinEq.mk [] eq.rhs).lhsVal vals = false := rfl
        rw [hl0] at hlhs
        change (LinEq.mk eq.wires eq.rhs).lhsVal vals = eq.rhs ↔ _
        generalize (LinEq.mk eq.wires eq.rhs).lhsVal vals = lv at hlhs ⊢
        generalize eq.rhs = r at hlhs ⊢
        generalize OracleCircuit.lookup vals u = bu at hlhs ⊢
        revert hlhs; cases lv <;> cases bu <;> cases r <;> decide
    | cons v vs =>
        have hvs_nil : vs = [] := by
          have : (v :: vs).length ≤ 1 := hrw ▸ hrest_len
          cases vs with
          | nil => rfl
          | cons _ _ => simp only [List.length_cons] at this; omega
        subst hvs_nil
        have hv_in_er : v ∈ eq.wires.erase u := by rw [hrw]; exact List.mem_cons_self
        have hv_in : v ∈ eq.wires := List.mem_of_mem_erase hv_in_er
        have hv_ne : v ≠ u := by
          intro hvu; subst hvu
          exact (List.Nodup.not_mem_erase heq_nd) hv_in_er
        refine ⟨.wire v eq.rhs,
          by simp only [B2Out.valid, decide_eq_true_eq]; exact heq_lt v hv_in,
          (fun v' neg h => by rcases B2Out.wire.inj h with ⟨rfl, rfl⟩; exact ⟨hv_ne, hv_in⟩),
          fun vals => ?_⟩
        have hlhs := lhsVal_erase_mem vals (r := eq.rhs) hu_mem
        rw [hrw] at hlhs
        have hl1 : (LinEq.mk [v] eq.rhs).lhsVal vals = OracleCircuit.lookup vals v := by
          simp only [LinEq.lhsVal, List.foldl_cons, List.foldl_nil, Bool.false_xor]
        rw [hl1] at hlhs
        dsimp only [LinEq.Satisfied, B2Out.eval]
        change (LinEq.mk eq.wires eq.rhs).lhsVal vals = eq.rhs ↔ _
        generalize (LinEq.mk eq.wires eq.rhs).lhsVal vals = lv at hlhs ⊢
        generalize eq.rhs = r at hlhs ⊢
        generalize OracleCircuit.lookup vals u = bu at hlhs ⊢
        generalize OracleCircuit.lookup vals v = bv at hlhs ⊢
        revert hlhs; cases lv <;> cases bu <;> cases bv <;> cases r <;> decide
  obtain ⟨rep, hrep_val, hrep_ne_mem, hrep_iff⟩ := hex_rep
  let C' := C.elimLinWire q u rep
  have hrep_ne : ∀ v neg, rep = .wire v neg → v ≠ u := fun v neg h => (hrep_ne_mem v neg h).1
  have hrep_cases : (∃ c, rep = .const c) ∨ (∃ v neg, rep = .wire v neg) := by
    cases rep with
    | const c => exact Or.inl ⟨c, rfl⟩
    | wire v neg => exact Or.inr ⟨v, neg, rfl⟩
  have hwf' : C'.WellFormed := by
    refine ⟨by simp only [C', LPCircuit.elimLinWire, List.length_map, List.length_eraseIdx_of_lt hq, hlen],
      ?_, ?_, ?_⟩
    · intro e' he'
      rcases List.mem_map.mp he' with ⟨e, he_er, rfl⟩
      have he_in : e ∈ C.linEqs := List.mem_of_mem_eraseIdx he_er
      rcases heqs e he_in with ⟨hl3, hnd_e, hlt_e⟩
      refine ⟨Nat.le_trans (cancelWireDups_length_le _) (by
          rw [List.length_map]; exact Nat.le_trans (e.substWire_length_le u rep) hl3),
        cancelWireDups_nodup _, ?_⟩
      intro w hw
      rcases List.mem_map.mp (cancelWireDups_subset hw) with ⟨z, hz, rfl⟩
      have hz_props : z < C.varCount + C.linCount ∧ z ≠ u := by
        dsimp only [LinEq.substWire] at hz
        split at hz
        · rcases hrep_cases with ⟨_, hrep_c⟩ | ⟨v, neg, hrep_c⟩
          · rw [hrep_c] at hz
            have hz_er := cancelWireDups_subset hz
            exact ⟨hlt_e z (List.mem_of_mem_erase hz_er),
              fun hzu => (List.Nodup.not_mem_erase hnd_e) (hzu ▸ hz_er)⟩
          · rw [hrep_c] at hz
            rcases List.mem_cons.mp (cancelWireDups_subset hz) with hzv | hz_er
            · exact ⟨hzv ▸ heq_lt v (hrep_ne_mem v neg hrep_c).2, hzv ▸ hrep_ne v neg hrep_c⟩
            · exact ⟨hlt_e z (List.mem_of_mem_erase hz_er),
                fun hzu => (List.Nodup.not_mem_erase hnd_e) (hzu ▸ hz_er)⟩
        · exact ⟨hlt_e z hz, fun hzu => ‹u ∉ e.wires› (hzu ▸ hz)⟩
      dsimp only [C', LPCircuit.elimLinWire, shiftDownIdx]
      split <;> omega
    · intro j hj
      simp only [C', LPCircuit.elimLinWire, List.length_map] at hj
      simp only [C', LPCircuit.elimLinWire, List.getElem_map]
      have hg := hnlwf j hj
      have hsh : ∀ w, w < C.varCount + C.linCount + j → w ≠ u →
          shiftDownIdx u w < C.varCount + (C.linCount - 1) + j := by
        intro w hw _; dsimp only [shiftDownIdx]; split <;> omega
      suffices hstep : ∀ g : B2Gate,
          g.lhs < C.varCount + C.linCount + j → g.rhs < C.varCount + C.linCount + j →
          (substWireInGateLP u rep g).lhs < C.varCount + (C.linCount - 1) + j ∧
          (substWireInGateLP u rep g).rhs < C.varCount + (C.linCount - 1) + j from
        hstep _ hg.1 hg.2
      intro g hgl hgr
      rcases hrep_cases with ⟨c, hrep_c⟩ | ⟨v, neg, hrep_c⟩
      · rw [hrep_c]; dsimp only [substWireInGateLP]
        by_cases hlk : g.lhs = u <;> by_cases hrk : g.rhs = u <;>
          simp only [hlk, hrk, ↓reduceIte]
        · exact ⟨by omega, by omega⟩
        · exact ⟨by omega, hsh _ hgr hrk⟩
        · exact ⟨hsh _ hgl hlk, by omega⟩
        · exact ⟨hsh _ hgl hlk, hsh _ hgr hrk⟩
      · rw [hrep_c]; dsimp only [substWireInGateLP]
        have hv_lt := heq_lt v (hrep_ne_mem v neg hrep_c).2
        have hv_ne := hrep_ne v neg hrep_c
        have hsh_v : shiftDownIdx u v < C.varCount + (C.linCount - 1) + j :=
          hsh v (by omega) hv_ne
        by_cases hlk : g.lhs = u <;> by_cases hrk : g.rhs = u <;>
          simp only [hlk, hrk, ↓reduceIte]
        · exact ⟨hsh_v, hsh_v⟩
        · exact ⟨hsh_v, hsh _ hgr hrk⟩
        · exact ⟨hsh _ hgl hlk, hsh_v⟩
        · exact ⟨hsh _ hgl hlk, hsh _ hgr hrk⟩
    · simp only [C', LPCircuit.elimLinWire, List.length_map]
      cases ho : C.out with
      | const _ => rfl
      | wire w neg =>
          rw [ho] at hout
          simp only [B2Out.valid, decide_eq_true_eq] at hout
          dsimp only [substWireInOutLP]
          split
          · rcases hrep_cases with ⟨_, hrep_c⟩ | ⟨v, rneg, hrep_c⟩
            · rw [hrep_c]; rfl
            · rw [hrep_c]
              have h1 := heq_lt v (hrep_ne_mem v rneg hrep_c).2
              have h2 := hrep_ne v rneg hrep_c
              dsimp only [B2Out.valid, shiftDownIdx]; rw [decide_eq_true_eq]; split <;> omega
          · rename_i hne_w
            dsimp only [B2Out.valid, shiftDownIdx]; rw [decide_eq_true_eq]; split <;> omega
  have hdrop_xw : ∀ (x w : Word), x.length = C.varCount → w.length = C.linCount →
      dropBit (x ++ w) u = x ++ dropBit w (u - C.varCount) := by
    intro x w hx hw
    dsimp only [dropBit]
    rw [List.take_append, List.drop_append, hx,
      List.take_of_length_le (by omega), List.drop_of_length_le (by omega),
      List.nil_append, List.append_assoc]
    have hadd : u + 1 - C.varCount = (u - C.varCount) + 1 := by omega
    rw [hadd]
  have hlift_w : ∀ (x w' : Word), x.length = C.varCount → w'.length = C.linCount - 1 →
      ∃ w : Word, w.length = C.linCount ∧
        dropBit w (u - C.varCount) = w' ∧ eq.Satisfied (x ++ w) := by
    intro x w' hx hw'
    rcases hrep_cases with ⟨b, hrep_c⟩ | ⟨v, neg, hrep_c⟩
    · let w := insertBit w' (u - C.varCount) b
      have hw_len : w.length = C.linCount := insertBit_length hw' (by omega)
      have hdw : dropBit w (u - C.varCount) = w' := dropBit_insertBit hw' (by omega)
      refine ⟨w, hw_len, hdw, (hrep_iff (x ++ w)).mpr ?_⟩
      rw [hrep_c, lookup_append_right_ge (by omega), hx]
      dsimp only [w, B2Out.eval]
      rw [lookup_insertBit_cases (by omega) (by omega)]
      simp only [Nat.lt_irrefl, ↓reduceIte]
    · let b_u := xor (OracleCircuit.lookup (x ++ w') (shiftDownIdx u v)) neg
      let w := insertBit w' (u - C.varCount) b_u
      have hw_len : w.length = C.linCount := insertBit_length hw' (by omega)
      have hdw : dropBit w (u - C.varCount) = w' := dropBit_insertBit hw' (by omega)
      refine ⟨w, hw_len, hdw, (hrep_iff (x ++ w)).mpr ?_⟩
      rw [hrep_c, lookup_append_right_ge (by omega), hx]
      have hlu : OracleCircuit.lookup w (u - C.varCount) = b_u := by
        dsimp only [w]
        rw [lookup_insertBit_cases (by omega) (by omega)]
        simp only [Nat.lt_irrefl, ↓reduceIte]
      rw [hlu]
      have hv_lt := heq_lt v (hrep_ne_mem v neg hrep_c).2
      have hv_ne := hrep_ne v neg hrep_c
      have hdrop_eq : dropBit (x ++ w) u = x ++ w' := by
        rw [hdrop_xw x w hx hw_len, hdw]
      have hxw_l : (x ++ w).length = C.varCount + C.linCount := by
        rw [List.length_append, hx, hw_len]
      dsimp only [b_u, B2Out.eval]
      rw [← hdrop_eq, lookup_dropBit_shiftDown (by omega) (by omega) hv_ne]
  have hmap_sat : ∀ (e : LinEq) (x w : Word), e ∈ C.linEqs →
      x.length = C.varCount → w.length = C.linCount → eq.Satisfied (x ++ w) →
      (((e.substWire u rep).mapWires (shiftDownIdx u)).Satisfied (x ++ dropBit w (u - C.varCount)) ↔
        e.Satisfied (x ++ w)) := by
    intro e x w he hx hw hsat_eq
    have hval_u := (hrep_iff (x ++ w)).mp hsat_eq
    rcases heqs e he with ⟨_, hnd_e, hlt_e⟩
    have hlhs : ((e.substWire u rep).mapWires (shiftDownIdx u)).lhsVal (x ++ dropBit w (u - C.varCount)) =
        (e.substWire u rep).lhsVal (x ++ w) := by
      rw [← hdrop_xw x w hx hw]
      refine LinEq.mapWires_lhsVal fun z hz => ?_
      have hz_props : z < C.varCount + C.linCount ∧ z ≠ u := by
        dsimp only [LinEq.substWire] at hz
        split at hz
        · rcases hrep_cases with ⟨_, hrep_c⟩ | ⟨v, neg, hrep_c⟩
          · rw [hrep_c] at hz
            have hz_er := cancelWireDups_subset hz
            exact ⟨hlt_e z (List.mem_of_mem_erase hz_er),
              fun hzu => (List.Nodup.not_mem_erase hnd_e) (hzu ▸ hz_er)⟩
          · rw [hrep_c] at hz
            rcases List.mem_cons.mp (cancelWireDups_subset hz) with hzv | hz_er
            · exact ⟨hzv ▸ heq_lt v (hrep_ne_mem v neg hrep_c).2, hzv ▸ hrep_ne v neg hrep_c⟩
            · exact ⟨hlt_e z (List.mem_of_mem_erase hz_er),
                fun hzu => (List.Nodup.not_mem_erase hnd_e) (hzu ▸ hz_er)⟩
        · exact ⟨hlt_e z hz, fun hzu => ‹u ∉ e.wires› (hzu ▸ hz)⟩
      exact lookup_dropBit_shiftDown (by rw [List.length_append, hx, hw]; omega)
        (by rw [List.length_append, hx, hw]; omega) hz_props.2
    have hiff := LinEq.substWire_satisfied_iff (e := e) hval_u
    dsimp only [LinEq.Satisfied] at hiff ⊢
    rw [hlhs]
    exact hiff
  have hlin' : C'.LinValid := by
    intro x hx
    obtain ⟨w, ⟨hw, hwsat⟩, hwuniq⟩ := hlin x hx
    refine ⟨dropBit w (u - C.varCount),
      ⟨by rw [dropBit_length (by omega), hw]; rfl, fun e' he' => ?_⟩, fun w' ⟨hw', hsat'⟩ => ?_⟩
    · rcases List.mem_map.mp he' with ⟨e, he_er, rfl⟩
      have he_in := List.mem_of_mem_eraseIdx he_er
      exact (hmap_sat e x w he_in hx hw (hwsat eq heq_mem)).mpr (hwsat e he_in)
    · obtain ⟨w1, hw1_len, hdw1, hsat_eq1⟩ := hlift_w x w' hx hw'
      have hw1_all : ∀ e ∈ C.linEqs, e.Satisfied (x ++ w1) := by
        intro e he
        rcases List.getElem_of_mem he with ⟨idx, hidx, rfl⟩
        by_cases hiq : idx = q
        · subst hiq; exact hsat_eq1
        · have hmem_er : C.linEqs[idx]'hidx ∈ C.linEqs.eraseIdx q := by
            by_cases hlt_q : idx < q
            · refine List.mem_iff_getElem.mpr ⟨idx, by rw [List.length_eraseIdx_of_lt hq]; omega, ?_⟩
              simp only [List.getElem_eraseIdx, hlt_q, ↓reduceDIte]
            · refine List.mem_iff_getElem.mpr ⟨idx - 1, by rw [List.length_eraseIdx_of_lt hq]; omega, ?_⟩
              have hnotlt : ¬ (idx - 1 < q) := by omega
              simp only [List.getElem_eraseIdx, hnotlt, ↓reduceDIte]
              have hadd : idx - 1 + 1 = idx := by omega
              simp only [hadd]
          have hs := hsat' ((C.linEqs[idx]'hidx).substWire u rep |>.mapWires (shiftDownIdx u))
            (List.mem_map.mpr ⟨_, hmem_er, rfl⟩)
          rw [← hdw1] at hs
          exact (hmap_sat _ x w1 (List.getElem_mem hidx) hx hw1_len hsat_eq1).mp hs
      have hw1_eq : w1 = w := hwuniq w1 ⟨hw1_len, hw1_all⟩
      rw [← hdw1, hw1_eq]
  have hcomp' : C'.Computes f := by
    refine ⟨⟨hwf', hlin'⟩, fun x hx w' hw' hsat' => ?_⟩
    obtain ⟨w, ⟨hw, hwsat⟩, _⟩ := hlin x hx
    have hdw_eq : w' = dropBit w (u - C.varCount) := by
      have hspec := (hlin' x hx).choose_spec
      have h1 := hspec.2 w' ⟨hw', hsat'⟩
      have h2 := hspec.2 (dropBit w (u - C.varCount))
        ⟨by rw [dropBit_length (by omega), hw]; rfl, fun e' he' => by
          rcases List.mem_map.mp he' with ⟨e, he_er, rfl⟩
          have he_in := List.mem_of_mem_eraseIdx he_er
          exact (hmap_sat e x w he_in hx hw (hwsat eq heq_mem)).mpr (hwsat e he_in)⟩
      exact h1.trans h2.symm
    rw [hdw_eq, ← hdrop_xw x w hx hw]
    have hval_u := (hrep_iff (x ++ w)).mp (hwsat eq heq_mem)
    have hxw_len : (x ++ w).length = C.varCount + C.linCount := by
      rw [List.length_append, hx, hw]; rfl
    have hev_map := evalB2Gates_substWireInGateLP C.nlGates (x ++ w) u rep
      (by omega) (hxw_len.symm ▸ hrep_val) hrep_ne hval_u
      (fun j hj => by rw [hxw_len]; exact hnlwf j hj)
    dsimp only [C', LPCircuit.elimLinWire]
    rw [hev_map]
    have htot_len : (evalB2Gates C.nlGates (x ++ w)).length =
        C.varCount + C.linCount + C.nlGates.length := by
      rw [evalB2Gates_length, hxw_len]
    have hrep_v_tot : rep.valid (evalB2Gates C.nlGates (x ++ w)).length = true := by
      cases rep with
      | const _ => rfl
      | wire v neg =>
          simp only [B2Out.valid, decide_eq_true_eq] at hrep_val ⊢
          omega
    have hval_tot : OracleCircuit.lookup (evalB2Gates C.nlGates (x ++ w)) u =
        rep.eval (evalB2Gates C.nlGates (x ++ w)) := by
      rw [evalB2Gates_prefix C.nlGates (x ++ w) (by rw [hxw_len]; omega), hval_u]
      cases rep with
      | const _ => rfl
      | wire v neg =>
          simp only [B2Out.valid, decide_eq_true_eq] at hrep_val
          dsimp only [B2Out.eval]
          rw [evalB2Gates_prefix C.nlGates (x ++ w) (by rw [hxw_len]; omega)]
    rw [substWireInOutLP_eval (by omega) (htot_len.symm ▸ hout) hrep_v_tot hrep_ne hval_tot]
    exact heval x hx w hw hwsat
  have hact' : C'.activeInputs ≤ C.activeInputs := by
    refine activeInputs_le_of_subset rfl fun i hi hpos => ?_
    have hi_lt_u : i < u := by omega
    have hsh_i : ∀ w, shiftDownIdx u w = i → w = i := by
      intro w h; dsimp only [shiftDownIdx] at h; split at h <;> omega
    dsimp only [LPCircuit.varTotalUses, LPCircuit.varGateDeg] at hpos ⊢
    by_cases hlin_p : 0 < C'.varLinUses i
    · obtain ⟨e', he'⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hlin_p)
      rcases List.mem_filter.mp he' with ⟨he'_m, hi_in⟩
      rcases List.mem_map.mp he'_m with ⟨e, he_er, rfl⟩
      have he_in := List.mem_of_mem_eraseIdx he_er
      rcases List.mem_map.mp (cancelWireDups_subset (of_decide_eq_true hi_in)) with ⟨z, hz, hz_sh⟩
      have hz_eq := hsh_i z hz_sh
      subst hz_eq
      dsimp only [LinEq.substWire] at hz
      split at hz
      · cases hrep_c : rep with
        | const _ =>
            rw [hrep_c] at hz
            have hi_e := List.mem_of_mem_erase (cancelWireDups_subset hz)
            have hp := varLinUses_pos_of_mem he_in hi_e
            omega
        | wire v neg =>
            rw [hrep_c] at hz
            rcases List.mem_cons.mp (cancelWireDups_subset hz) with hzv | hi_er
            · have hp := varLinUses_pos_of_mem heq_mem (hzv ▸ (hrep_ne_mem v neg hrep_c).2)
              omega
            · have hi_e := List.mem_of_mem_erase hi_er
              have hp := varLinUses_pos_of_mem he_in hi_e
              omega
      · have hp := varLinUses_pos_of_mem he_in hz
        omega
    · by_cases hnl_p : 0 < C'.varNlUses i
      · obtain ⟨g', hg'⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hnl_p)
        rcases List.mem_filter.mp hg' with ⟨hg'_m, hi_rd⟩
        rcases List.mem_map.mp hg'_m with ⟨g, hg, rfl⟩
        rcases substWireInGateLP_readsWire hi_rd with hg_rd | ⟨v, neg, hv_r, hshv⟩
        · have hsh_eq : shiftUpIdx u i = i := by
            dsimp only [shiftUpIdx]; simp only [hi_lt_u, ↓reduceIte]
          rw [hsh_eq] at hg_rd
          have hp := varNlUses_pos_of_mem hg hg_rd
          omega
        · have hv_eq : v = i := hsh_i v hshv
          have hp := varLinUses_pos_of_mem heq_mem (hv_eq ▸ (hrep_ne_mem v neg hv_r).2)
          omega
      · have hout_p : 0 < C'.outUses i := by omega
        cases ho : C.out with
        | const _ =>
            dsimp only [LPCircuit.outUses, C', LPCircuit.elimLinWire] at hout_p
            rw [ho] at hout_p; simp only [substWireInOutLP] at hout_p; omega
        | wire w neg =>
            dsimp only [LPCircuit.outUses, C', LPCircuit.elimLinWire] at hout_p ⊢
            rw [ho] at hout_p ⊢
            dsimp only [substWireInOutLP] at hout_p
            by_cases hwu : w = u
            · simp only [hwu, ↓reduceIte] at hout_p
              cases hrep_c : rep with
              | const _ => rw [hrep_c] at hout_p; dsimp only at hout_p; omega
              | wire v rneg =>
                  rw [hrep_c] at hout_p
                  dsimp only at hout_p
                  by_cases hshv : shiftDownIdx u v = i
                  · have hv_eq : v = i := hsh_i v hshv
                    have hp := varLinUses_pos_of_mem heq_mem (hv_eq ▸ (hrep_ne_mem v rneg hrep_c).2)
                    omega
                  · simp only [hshv, ↓reduceIte] at hout_p; omega
            · simp only [hwu, ↓reduceIte] at hout_p
              by_cases hshw : shiftDownIdx u w = i
              · have hw_eq : w = i := hsh_i w hshw
                simp only [hw_eq, ↓reduceIte]; omega
              · simp only [hshw, ↓reduceIte] at hout_p; omega
  have hw2' : C.widthLe2Count - 1 ≤ C'.widthLe2Count := by
    dsimp only [LPCircuit.widthLe2Count, C', LPCircuit.elimLinWire]
    have hmap_len : ∀ (es : List LinEq),
        (es.filter fun e => decide (e.wires.length ≤ 2)).length ≤
        ((es.map fun e => (e.substWire u rep).mapWires (shiftDownIdx u)).filter
          fun e => decide (e.wires.length ≤ 2)).length := by
      intro es; induction es with
      | nil => exact Nat.le_refl 0
      | cons e es ih =>
          simp only [List.map_cons, List.filter_cons]
          by_cases h2 : e.wires.length ≤ 2
          · have h2' : ((e.substWire u rep).mapWires (shiftDownIdx u)).wires.length ≤ 2 := by
              dsimp only [LinEq.mapWires]
              exact Nat.le_trans (cancelWireDups_length_le _)
                (by rw [List.length_map]; exact Nat.le_trans (e.substWire_length_le u rep) h2)
            simp only [decide_eq_true h2, decide_eq_true h2', ↓reduceIte, List.length_cons]
            omega
          · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
            split
            · simp only [List.length_cons]; omega
            · exact ih
    have her_filter : (C.linEqs.filter fun e => decide (e.wires.length ≤ 2)).length - 1 ≤
        ((C.linEqs.eraseIdx q).filter fun e => decide (e.wires.length ≤ 2)).length := by
      have haux : ∀ (es : List LinEq) (p : LinEq → Bool) (idx : Nat),
          (es.filter p).length - 1 ≤ ((es.eraseIdx idx).filter p).length := by
        intro es p; induction es with
        | nil => intro _; exact Nat.zero_le _
        | cons e es ih =>
            intro idx; cases idx with
            | zero =>
                simp only [List.eraseIdx_zero, List.tail_cons, List.filter_cons]
                split
                · simp only [List.length_cons]; omega
                · omega
            | succ idx' =>
                simp only [List.eraseIdx_cons_succ, List.filter_cons]
                have hrec := ih idx'
                split
                · simp only [List.length_cons]; omega
                · exact hrec
      exact haux C.linEqs _ q
    exact Nat.le_trans her_filter (hmap_len (C.linEqs.eraseIdx q))
  exact ⟨u, rep, hu_lo, hu_hi, rfl, C.elimLinWire_size hq u rep,
    by simp only [LPCircuit.elimLinWire, List.length_map], hcomp', hact', hw2'⟩

/-- Predicate: `op` is a constant or unary `B_2` gate (does not depend on both inputs). -/
def isConstOrUnaryOp (op : B2Op) : Bool :=
  (!b2OpDependsLeft op) || (!b2OpDependsRight op)

/-- Equivalence between `isConstOrUnaryOp` and `classifyB2Op ∈ {.const, .unary}`. -/
theorem isConstOrUnaryOp_iff (op : B2Op) :
    isConstOrUnaryOp op = true ↔
      (classifyB2Op op = .const ∨ classifyB2Op op = .unary) := by
  rcases op with ⟨a, b, c, d⟩
  dsimp only [isConstOrUnaryOp, b2OpDependsLeft, b2OpDependsRight, classifyB2Op]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Number of non-linear gates whose operation is constant or unary. -/
def LPCircuit.constUnaryNlCount (C : LPCircuit) : Nat :=
  (C.nlGates.filter fun g => isConstOrUnaryOp g.op).length

/-- Constant operations are preserved (with the same constant value) by `substWireInGateLP`. -/
theorem substWireInGateLP_preserves_constOp (k : Nat) (rep : B2Out) (g : B2Gate)
    (hc : classifyB2Op g.op = .const) :
    classifyB2Op (substWireInGateLP k rep g).op = .const ∧
    (substWireInGateLP k rep g).op.eval false false = g.op.eval false false := by
  have hfixL : ∀ (op : B2Op) (c : Bool), classifyB2Op op = .const →
      classifyB2Op (op.fixLeft c) = .const ∧ (op.fixLeft c).eval false false = op.eval false false := by
    intro op c; rcases op with ⟨a, b, c', d⟩
    cases a <;> cases b <;> cases c' <;> cases d <;> cases c <;> decide
  have hfixR : ∀ (op : B2Op) (c : Bool), classifyB2Op op = .const →
      classifyB2Op (op.fixRight c) = .const ∧ (op.fixRight c).eval false false = op.eval false false := by
    intro op c; rcases op with ⟨a, b, c', d⟩
    cases a <;> cases b <;> cases c' <;> cases d <;> cases c <;> decide
  have hflL : ∀ (op : B2Op), classifyB2Op op = .const →
      classifyB2Op op.flipLeft = .const ∧ op.flipLeft.eval false false = op.eval false false := by
    intro op; rcases op with ⟨a, b, c', d⟩; cases a <;> cases b <;> cases c' <;> cases d <;> decide
  have hflR : ∀ (op : B2Op), classifyB2Op op = .const →
      classifyB2Op op.flipRight = .const ∧ op.flipRight.eval false false = op.eval false false := by
    intro op; rcases op with ⟨a, b, c', d⟩; cases a <;> cases b <;> cases c' <;> cases d <;> decide
  dsimp only [substWireInGateLP]
  cases rep with
  | const c =>
      by_cases h1 : g.lhs = k <;> by_cases h2 : g.rhs = k <;> simp only [h1, h2, ↓reduceIte]
      · have hL := hfixL g.op c hc
        have hR := hfixR (g.op.fixLeft c) c hL.1
        exact ⟨hR.1, hR.2.trans hL.2⟩
      · exact hfixL g.op c hc
      · exact hfixR g.op c hc
      · exact ⟨hc, trivial⟩
  | wire u neg =>
      by_cases h1 : g.lhs = k <;> by_cases h2 : g.rhs = k <;> simp only [h1, h2, ↓reduceIte]
      · cases neg with
        | false => exact ⟨hc, rfl⟩
        | true =>
            have hL := hflL g.op hc; have hR := hflR g.op.flipLeft hL.1
            exact ⟨hR.1, hR.2.trans hL.2⟩
      · cases neg with | false => exact ⟨hc, rfl⟩ | true => exact hflL g.op hc
      · cases neg with | false => exact ⟨hc, rfl⟩ | true => exact hflR g.op hc
      · exact ⟨hc, trivial⟩

/-- `isConstOrUnaryOp` is preserved by every `substWireInGateLP`. -/
theorem substWireInGateLP_preserves_constOrUnary (k : Nat) (rep : B2Out) (g : B2Gate)
    (h : isConstOrUnaryOp g.op = true) :
    isConstOrUnaryOp (substWireInGateLP k rep g).op = true := by
  have hfixL : ∀ op c, isConstOrUnaryOp op = true → isConstOrUnaryOp (op.fixLeft c) = true := by
    intro op c; rcases op with ⟨a, b, c', d⟩
    dsimp only [isConstOrUnaryOp, b2OpDependsLeft, b2OpDependsRight, B2Op.fixLeft]
    cases a <;> cases b <;> cases c' <;> cases d <;> cases c <;> decide
  have hfixR : ∀ op c, isConstOrUnaryOp op = true → isConstOrUnaryOp (op.fixRight c) = true := by
    intro op c; rcases op with ⟨a, b, c', d⟩
    dsimp only [isConstOrUnaryOp, b2OpDependsLeft, b2OpDependsRight, B2Op.fixRight]
    cases a <;> cases b <;> cases c' <;> cases d <;> cases c <;> decide
  have hflL : ∀ op, isConstOrUnaryOp op = true → isConstOrUnaryOp op.flipLeft = true := by
    intro op; rcases op with ⟨a, b, c', d⟩
    dsimp only [isConstOrUnaryOp, b2OpDependsLeft, b2OpDependsRight, B2Op.flipLeft]
    cases a <;> cases b <;> cases c' <;> cases d <;> decide
  have hflR : ∀ op, isConstOrUnaryOp op = true → isConstOrUnaryOp op.flipRight = true := by
    intro op; rcases op with ⟨a, b, c', d⟩
    dsimp only [isConstOrUnaryOp, b2OpDependsLeft, b2OpDependsRight, B2Op.flipRight]
    cases a <;> cases b <;> cases c' <;> cases d <;> decide
  dsimp only [substWireInGateLP]
  cases rep with
  | const c =>
      by_cases h1 : g.lhs = k <;> by_cases h2 : g.rhs = k <;> simp only [h1, h2, ↓reduceIte]
      · exact hfixR _ c (hfixL _ c h)
      · exact hfixL _ c h
      · exact hfixR _ c h
      · exact h
  | wire u neg =>
      by_cases h1 : g.lhs = k <;> by_cases h2 : g.rhs = k <;> simp only [h1, h2, ↓reduceIte]
      · cases neg with | false => exact h | true => exact hflR _ (hflL _ h)
      · cases neg with | false => exact h | true => exact hflL _ h
      · cases neg with | false => exact h | true => exact hflR _ h
      · exact h

/-- Substituting a constant `.const c` for either input wire of `g` makes `g` constant or unary. -/
theorem substWireInGateLP_const_hit (k : Nat) (c : Bool) (g : B2Gate)
    (hhit : g.lhs = k ∨ g.rhs = k) :
    isConstOrUnaryOp (substWireInGateLP k (.const c) g).op = true := by
  have hfixL : ∀ (op : B2Op) (c : Bool), isConstOrUnaryOp (op.fixLeft c) = true := by
    intro op c; rcases op with ⟨a, b, c', d⟩
    dsimp only [isConstOrUnaryOp, b2OpDependsLeft, b2OpDependsRight, B2Op.fixLeft]
    cases a <;> cases b <;> cases c' <;> cases d <;> cases c <;> decide
  have hfixR : ∀ (op : B2Op) (c : Bool), isConstOrUnaryOp (op.fixRight c) = true := by
    intro op c; rcases op with ⟨a, b, c', d⟩
    dsimp only [isConstOrUnaryOp, b2OpDependsLeft, b2OpDependsRight, B2Op.fixRight]
    cases a <;> cases b <;> cases c' <;> cases d <;> cases c <;> decide
  dsimp only [substWireInGateLP]
  by_cases h1 : g.lhs = k <;> by_cases h2 : g.rhs = k <;> simp only [h1, h2, ↓reduceIte]
  · exact hfixR _ c
  · exact hfixL _ c
  · exact hfixR _ c
  · rcases hhit with h | h <;> contradiction

/-- Substituting a wire `u < w` preserves wire equality `g.lhs = w` (or `g.rhs = w`) shifted down
by 1. -/
theorem substWireInGateLP_hit_gt {u w : Nat} (hgt : u < w) (rep : B2Out) (g : B2Gate) :
    (g.lhs = w → (substWireInGateLP u rep g).lhs = w - 1) ∧
    (g.rhs = w → (substWireInGateLP u rep g).rhs = w - 1) := by
  have hne : w ≠ u := by omega
  have hsh : shiftDownIdx u w = w - 1 := by
    dsimp only [shiftDownIdx]; simp only [hgt, ↓reduceIte]
  constructor
  · intro hl
    dsimp only [substWireInGateLP]
    rw [hl]
    cases rep with
    | const c =>
        by_cases hr : g.rhs = u <;> simp only [hne, hr, ↓reduceIte, hsh]
    | wire v neg =>
        by_cases hr : g.rhs = u <;> simp only [hne, hr, ↓reduceIte, hsh]
  · intro hr
    dsimp only [substWireInGateLP]
    rw [hr]
    cases rep with
    | const c =>
        by_cases hl : g.lhs = u <;> simp only [hl, hne, ↓reduceIte, hsh]
    | wire v neg =>
        by_cases hl : g.lhs = u <;> simp only [hl, hne, ↓reduceIte, hsh]

/-- Exhaustively collapse all linear equations of width `≤ 2` in `C`, eliminating at least
`C.widthLe2Count` gates while preserving `varCount`, `f`, `nlGates.length`, `constOp` /
`constOrUnaryOp` flags, and `k₀ = varCount + linCount` references on every non-linear gate. -/
theorem LPCircuit.collapseAllWidthLe2 {C : LPCircuit} {f : Word → Bool}
    (hcomp : C.Computes f) (hvc_pos : 0 < C.varCount) :
    ∃ C' : LPCircuit,
      C'.varCount = C.varCount ∧
      C'.size + C.widthLe2Count ≤ C.size ∧
      C'.nlGates.length = C.nlGates.length ∧
      C'.Computes f ∧
      C'.activeInputs ≤ C.activeInputs ∧
      C'.widthLe2Count = 0 ∧
      (∀ j (hj : j < C.nlGates.length) (hj' : j < C'.nlGates.length),
        (classifyB2Op (C.nlGates[j]'hj).op = .const →
          classifyB2Op (C'.nlGates[j]'hj').op = .const ∧
          (C'.nlGates[j]'hj').op.eval false false =
            (C.nlGates[j]'hj).op.eval false false) ∧
        (isConstOrUnaryOp (C.nlGates[j]'hj).op = true →
          isConstOrUnaryOp (C'.nlGates[j]'hj').op = true) ∧
        ((C.nlGates[j]'hj).lhs = C.varCount + C.linCount →
          (C'.nlGates[j]'hj').lhs = C'.varCount + C'.linCount) ∧
        ((C.nlGates[j]'hj).rhs = C.varCount + C.linCount →
          (C'.nlGates[j]'hj').rhs = C'.varCount + C'.linCount)) := by
  suffices haux : ∀ (k : Nat) (C : LPCircuit), C.linCount = k → C.Computes f → 0 < C.varCount →
      ∃ C' : LPCircuit,
        C'.varCount = C.varCount ∧
        C'.size + C.widthLe2Count ≤ C.size ∧
        C'.nlGates.length = C.nlGates.length ∧
        C'.Computes f ∧
        C'.activeInputs ≤ C.activeInputs ∧
        C'.widthLe2Count = 0 ∧
        (∀ j (hj : j < C.nlGates.length) (hj' : j < C'.nlGates.length),
          (classifyB2Op (C.nlGates[j]'hj).op = .const →
            classifyB2Op (C'.nlGates[j]'hj').op = .const ∧
            (C'.nlGates[j]'hj').op.eval false false =
              (C.nlGates[j]'hj).op.eval false false) ∧
          (isConstOrUnaryOp (C.nlGates[j]'hj).op = true →
            isConstOrUnaryOp (C'.nlGates[j]'hj').op = true) ∧
          ((C.nlGates[j]'hj).lhs = C.varCount + C.linCount →
            (C'.nlGates[j]'hj').lhs = C'.varCount + C'.linCount) ∧
          ((C.nlGates[j]'hj).rhs = C.varCount + C.linCount →
            (C'.nlGates[j]'hj').rhs = C'.varCount + C'.linCount)) from
    haux C.linCount C rfl hcomp hvc_pos
  intro k; induction k with
  | zero =>
      intro C hk hcomp _
      have hlen0 : C.linEqs.length = 0 := hcomp.1.1.1.trans hk
      have hw0 : C.widthLe2Count = 0 := by
        dsimp only [LPCircuit.widthLe2Count]
        have hnil : C.linEqs = [] := List.eq_nil_of_length_eq_zero hlen0
        rw [hnil]; rfl
      exact ⟨C, rfl, by omega, rfl, hcomp, Nat.le_refl _, hw0,
        fun j hj _ => ⟨fun h => ⟨h, rfl⟩, id, id, id⟩⟩
  | succ k ih =>
      intro C hk hcomp hvc
      by_cases hw0 : C.widthLe2Count = 0
      · exact ⟨C, rfl, by omega, rfl, hcomp, Nat.le_refl _, hw0,
          fun j hj _ => ⟨fun h => ⟨h, rfl⟩, id, id, id⟩⟩
      · have hpos : 0 < C.widthLe2Count := Nat.pos_of_ne_zero hw0
        obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
        rcases List.mem_filter.mp he with ⟨he_mem, he_w2⟩
        rcases List.getElem_of_mem he_mem with ⟨q, hq, rfl⟩
        obtain ⟨u, rep, hu_lo, hu_hi, hvc1, hsz1, hnl1, hcomp1, hact1, hw1⟩ :=
          C.collapseLinEqAt hcomp hvc hq (of_decide_eq_true he_w2)
        set C1 := C.elimLinWire q u rep
        have hlc1 : C1.linCount = k := by
          dsimp only [C1, LPCircuit.elimLinWire]; omega
        obtain ⟨C', hvc', hsz', hnl', hcomp', hact', hw', hpres'⟩ :=
          ih C1 hlc1 hcomp1 (by omega)
        refine ⟨C', hvc'.trans hvc1, by omega, hnl'.trans hnl1, hcomp',
          Nat.le_trans hact' hact1, hw', fun j hj hj' => ?_⟩
        have hj1 : j < C1.nlGates.length := by omega
        have hg1 : C1.nlGates[j]'hj1 = substWireInGateLP u rep (C.nlGates[j]'hj) := by
          simp only [C1, LPCircuit.elimLinWire, List.getElem_map]
        have hp' := hpres' j hj1 hj'
        have hgt : u < C.varCount + C.linCount := hu_hi
        have hk1 : C1.varCount + C1.linCount = C.varCount + C.linCount - 1 := by
          dsimp only [C1, LPCircuit.elimLinWire]; omega
        refine ⟨fun hc => ?_, fun hcu => ?_, fun hl => ?_, fun hr => ?_⟩
        · have h1 := substWireInGateLP_preserves_constOp u rep (C.nlGates[j]'hj) hc
          rw [← hg1] at h1
          have h2 := hp'.1 h1.1
          exact ⟨h2.1, h2.2.trans h1.2⟩
        · have h1 := substWireInGateLP_preserves_constOrUnary u rep (C.nlGates[j]'hj) hcu
          rw [← hg1] at h1
          exact hp'.2.1 h1
        · have h1 := (substWireInGateLP_hit_gt hgt rep (C.nlGates[j]'hj)).1 hl
          rw [← hg1, ← hk1] at h1
          exact hp'.2.2.1 h1
        · have h1 := (substWireInGateLP_hit_gt hgt rep (C.nlGates[j]'hj)).2 hr
          rw [← hg1, ← hk1] at h1
          exact hp'.2.2.2 h1

/-- If a replacement wire `rep` never introduces a fresh inactive input variable (`< C.varCount`),
then `C.removeNlGate j rep` never increases `activeInputs` (and preserves `varTotalUses i = 0`). -/
theorem LPCircuit.removeNlGate_varTotalUses_zero {C : LPCircuit} {j : Nat} {rep : B2Out}
    (hrep_no_new : ∀ u neg, rep = .wire u neg → u < C.varCount → 0 < C.varTotalUses u)
    {i : Nat} (hi : i < C.varCount) (h0 : C.varTotalUses i = 0) :
    (C.removeNlGate j rep).varTotalUses i = 0 := by
  have hk_gt : i < C.varCount + C.linCount + j := by omega
  have hsh_i : ∀ w, shiftDownIdx (C.varCount + C.linCount + j) w = i → w = i := by
    intro w h; dsimp only [shiftDownIdx] at h; split at h <;> omega
  dsimp only [LPCircuit.varTotalUses, LPCircuit.varGateDeg] at h0 ⊢
  have hlin0 : (C.removeNlGate j rep).varLinUses i = 0 := by
    change C.varLinUses i = 0; omega
  have hnl0 : (C.removeNlGate j rep).varNlUses i = 0 := by
    by_contra hne
    have hpos : 0 < (C.removeNlGate j rep).varNlUses i := Nat.pos_of_ne_zero hne
    obtain ⟨g', hg'⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
    rcases List.mem_filter.mp hg' with ⟨hg'_m, hi_rd⟩
    dsimp only [LPCircuit.removeNlGate] at hg'_m
    rcases List.mem_append.mp hg'_m with hg_tk | hg_dp
    · have hp := varNlUses_pos_of_mem (List.mem_of_mem_take hg_tk) hi_rd; omega
    · rcases List.mem_map.mp hg_dp with ⟨g, hg_d, rfl⟩
      rcases substWireInGateLP_readsWire hi_rd with hord | ⟨u, neg, hrep_u, hshu⟩
      · have hsh_eq : shiftUpIdx (C.varCount + C.linCount + j) i = i := by
          dsimp only [shiftUpIdx]; simp only [hk_gt, ↓reduceIte]
        rw [hsh_eq] at hord
        have hp := varNlUses_pos_of_mem (List.mem_of_mem_drop hg_d) hord; omega
      · have hu_eq : u = i := hsh_i u hshu
        have hp := hrep_no_new u neg hrep_u (by omega)
        subst hu_eq; dsimp only [LPCircuit.varTotalUses, LPCircuit.varGateDeg] at hp; omega
  have hout0 : (C.removeNlGate j rep).outUses i = 0 := by
    cases ho : C.out with
    | const _ =>
        dsimp only [LPCircuit.outUses, LPCircuit.removeNlGate]
        rw [ho]; rfl
    | wire w neg =>
        dsimp only [LPCircuit.outUses, LPCircuit.removeNlGate]
        rw [ho]; dsimp only [substWireInOutLP]
        by_cases hwk : w = C.varCount + C.linCount + j
        · simp only [hwk, ↓reduceIte]
          cases hrep_c : rep with
          | const _ => rfl
          | wire u rneg =>
              dsimp only
              by_cases hshu : shiftDownIdx (C.varCount + C.linCount + j) u = i
              · have hu_eq : u = i := hsh_i u hshu
                have hp := hrep_no_new u rneg hrep_c (by omega)
                subst hu_eq; dsimp only [LPCircuit.varTotalUses, LPCircuit.varGateDeg] at hp; omega
              · simp only [hshu, ↓reduceIte]
        · simp only [hwk, ↓reduceIte]
          by_cases hshw : shiftDownIdx (C.varCount + C.linCount + j) w = i
          · have hw_eq : w = i := hsh_i w hshw
            have hout_orig : C.outUses i = 0 := by omega
            dsimp only [LPCircuit.outUses] at hout_orig
            rw [ho] at hout_orig; simp only [hw_eq, ↓reduceIte] at hout_orig; omega
          · simp only [hshw, ↓reduceIte]
  omega

/-- `LPCircuit.removeNlGate` never increases `activeInputs` whenever `rep` does not reference an
inactive input variable. -/
theorem LPCircuit.removeNlGate_activeInputs_le {C : LPCircuit} {j : Nat} {rep : B2Out}
    (hrep_no_new : ∀ u neg, rep = .wire u neg → u < C.varCount → 0 < C.varTotalUses u) :
    (C.removeNlGate j rep).activeInputs ≤ C.activeInputs := by
  refine activeInputs_le_of_subset rfl fun i hi hpos => ?_
  by_contra hnot
  have h0 : C.varTotalUses i = 0 := by omega
  have h0' := C.removeNlGate_varTotalUses_zero (j := j) hrep_no_new hi h0
  omega

/-- Any degenerate non-linear gate (constant, unary, or equal inputs `g.lhs = g.rhs`) can be
removed from `C`, reducing `C.size` by `1` while preserving `varCount`, `f`, `activeInputs`, and
every `varTotalUses i = 0`. -/
theorem LPCircuit.removeDegenerateNlGate {C : LPCircuit} {f : Word → Bool}
    (hcomp : C.Computes f) {j : Nat} (hj : j < C.nlGates.length)
    (hdeg : isConstOrUnaryOp (C.nlGates[j]'hj).op = true ∨
      (C.nlGates[j]'hj).lhs = (C.nlGates[j]'hj).rhs) :
    ∃ rep : B2Out,
      let C' := C.removeNlGate j rep
      C'.varCount = C.varCount ∧
      C'.size + 1 = C.size ∧
      C'.Computes f ∧
      C'.activeInputs ≤ C.activeInputs ∧
      (∀ i < C.varCount, C.varTotalUses i = 0 → C'.varTotalUses i = 0) ∧
      C.constUnaryNlCount - 1 ≤ C'.constUnaryNlCount := by
  set g := C.nlGates[j]'hj
  have hwf_j := hcomp.1.1.2.2.1 j hj
  have hg_mem : g ∈ C.nlGates := List.getElem_mem hj
  -- Truth-table helpers (zero `simp_all`, pure `decide`)
  have hdiag_dep : ∀ op : B2Op, op.eval false false ≠ op.eval true true →
      b2OpDependsLeft op = true ∨ b2OpDependsRight op = true := by
    intro op; rcases op with ⟨a, b, c, d⟩
    dsimp only [B2Op.eval, b2OpDependsLeft, b2OpDependsRight]
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have hdiag_fn : ∀ (op : B2Op) (x : Bool), op.eval false false ≠ op.eval true true →
      op.eval x x = xor x (op.eval false false) := by
    intro op x; rcases op with ⟨a, b, c, d⟩
    dsimp only [B2Op.eval]
    cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> decide
  have hcu_left : ∀ (op : B2Op) (x y : Bool),
      isConstOrUnaryOp op = true → b2OpDependsLeft op = true →
      op.eval x y = xor x (op.eval false false) := by
    intro op x y; rcases op with ⟨a, b, c, d⟩
    dsimp only [isConstOrUnaryOp, b2OpDependsLeft, b2OpDependsRight, B2Op.eval]
    cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;> decide
  have hcu_right : ∀ (op : B2Op) (x y : Bool),
      isConstOrUnaryOp op = true → b2OpDependsLeft op = false → b2OpDependsRight op = true →
      op.eval x y = xor y (op.eval false false) := by
    intro op x y; rcases op with ⟨a, b, c, d⟩
    dsimp only [isConstOrUnaryOp, b2OpDependsLeft, b2OpDependsRight, B2Op.eval]
    cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;> decide
  have hcu_const : ∀ (op : B2Op) (x y : Bool),
      b2OpDependsLeft op = false → b2OpDependsRight op = false →
      op.eval x y = op.eval false false := by
    intro op x y; rcases op with ⟨a, b, c, d⟩
    dsimp only [b2OpDependsLeft, b2OpDependsRight, B2Op.eval]
    cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;> decide
  have hex_rep : ∃ rep : B2Out,
      rep.valid (C.varCount + C.linCount + j) = true ∧
      (∀ u neg, rep = .wire u neg → u < C.varCount → 0 < C.varTotalUses u) ∧
      (∀ vals : Word,
        g.op.eval (OracleCircuit.lookup vals g.lhs) (OracleCircuit.lookup vals g.rhs) =
          rep.eval vals) := by
    by_cases hdl : b2OpDependsLeft g.op = false ∧ b2OpDependsRight g.op = false
    · exact ⟨.const (g.op.eval false false), rfl, (fun _ _ h => nomatch h),
        fun vals => hcu_const g.op _ _ hdl.1 hdl.2⟩
    · by_cases hlr : g.lhs = g.rhs
      · by_cases hdiag : g.op.eval false false = g.op.eval true true
        · refine ⟨.const (g.op.eval false false), rfl, (fun _ _ h => nomatch h), fun vals => ?_⟩
          rw [hlr]; dsimp only [B2Out.eval]
          cases OracleCircuit.lookup vals g.rhs
          · rfl
          · exact hdiag.symm
        · refine ⟨.wire g.lhs (g.op.eval false false),
            by simp only [B2Out.valid, decide_eq_true_eq]; exact hwf_j.1, ?_, fun vals => ?_⟩
          · intro u neg h _
            rcases B2Out.wire.inj h with ⟨rfl, rfl⟩
            have hreads : gateReadsWire g g.lhs = true := by
              dsimp only [gateReadsWire]
              rcases hdiag_dep g.op hdiag with hL | hR
              · simp only [hL, decide_true, Bool.and_true, Bool.true_or]
              · simp only [hR, hlr, decide_true, Bool.and_true, Bool.or_true]
            have hp := varNlUses_pos_of_mem hg_mem hreads
            dsimp only [LPCircuit.varTotalUses, LPCircuit.varGateDeg]; omega
          · rw [hlr]; exact hdiag_fn g.op _ hdiag
      · have hcu : isConstOrUnaryOp g.op = true := hdeg.resolve_right hlr
        by_cases hdepL : b2OpDependsLeft g.op = true
        · refine ⟨.wire g.lhs (g.op.eval false false),
            by simp only [B2Out.valid, decide_eq_true_eq]; exact hwf_j.1, ?_,
            fun vals => hcu_left g.op _ _ hcu hdepL⟩
          intro u neg h _
          rcases B2Out.wire.inj h with ⟨rfl, rfl⟩
          have hreads : gateReadsWire g g.lhs = true := by
            dsimp only [gateReadsWire]; simp only [hdepL, decide_true, Bool.and_true, Bool.true_or]
          have hp := varNlUses_pos_of_mem hg_mem hreads
          dsimp only [LPCircuit.varTotalUses, LPCircuit.varGateDeg]; omega
        · have hdepLf : b2OpDependsLeft g.op = false := Bool.eq_false_iff.mpr hdepL
          have hdepR : b2OpDependsRight g.op = true := by
            cases hr : b2OpDependsRight g.op
            · exact absurd ⟨hdepLf, hr⟩ hdl
            · rfl
          refine ⟨.wire g.rhs (g.op.eval false false),
            by simp only [B2Out.valid, decide_eq_true_eq]; exact hwf_j.2, ?_,
            fun vals => hcu_right g.op _ _ hcu hdepLf hdepR⟩
          intro u neg h _
          rcases B2Out.wire.inj h with ⟨rfl, rfl⟩
          have hreads : gateReadsWire g g.rhs = true := by
            dsimp only [gateReadsWire]; simp only [hdepR, decide_true, Bool.and_true, Bool.or_true]
          have hp := varNlUses_pos_of_mem hg_mem hreads
          dsimp only [LPCircuit.varTotalUses, LPCircuit.varGateDeg]; omega
  obtain ⟨rep, hrep_v, hrep_no_new, hrep_ev⟩ := hex_rep
  refine ⟨rep, rfl, C.removeNlGate_size hj rep,
    C.removeNlGate_computes hcomp hj hrep_v (fun _ _ _ _ _ => hrep_ev _),
    C.removeNlGate_activeInputs_le hrep_no_new,
    fun i hi h0 => C.removeNlGate_varTotalUses_zero hrep_no_new hi h0, ?_⟩
  dsimp only [LPCircuit.constUnaryNlCount, LPCircuit.removeNlGate]
  rw [List.filter_append, List.length_append]
  have hsplit : C.nlGates = C.nlGates.take j ++ [g] ++ C.nlGates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.nlGates
    have h2 : C.nlGates.drop j = g :: C.nlGates.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [List.append_assoc, List.singleton_append, ← h2, h1]
  have horig : (C.nlGates.filter fun x => isConstOrUnaryOp x.op).length =
      ((C.nlGates.take j).filter fun x => isConstOrUnaryOp x.op).length +
      (([g]).filter fun x => isConstOrUnaryOp x.op).length +
      ((C.nlGates.drop (j + 1)).filter fun x => isConstOrUnaryOp x.op).length := by
    conv_lhs => rw [hsplit]
    rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
  have hmap_le : ∀ (gs : List B2Gate),
      (gs.filter fun x => isConstOrUnaryOp x.op).length ≤
      ((gs.map (substWireInGateLP (C.varCount + C.linCount + j) rep)).filter
        fun x => isConstOrUnaryOp x.op).length := by
    intro gs; induction gs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
        simp only [List.map_cons, List.filter_cons]
        by_cases hx : isConstOrUnaryOp x.op = true
        · have hx' := substWireInGateLP_preserves_constOrUnary
            (C.varCount + C.linCount + j) rep x hx
          simp only [hx, hx', ↓reduceIte, List.length_cons]; omega
        · simp only [Bool.eq_false_iff.mpr hx, Bool.false_eq_true, ↓reduceIte]
          split
          · simp only [List.length_cons]; omega
          · exact ih
  have hg1 : (([g]).filter fun x => isConstOrUnaryOp x.op).length ≤ 1 := by
    have := List.length_filter_le (p := fun x : B2Gate => isConstOrUnaryOp x.op) [g]
    simpa only [List.length_singleton] using this
  have htail := hmap_le (C.nlGates.drop (j + 1))
  omega

/-- Exhaustively remove all constant/unary non-linear gates from `C`, reducing `C.size` by at
least `C.constUnaryNlCount` while preserving `varCount`, `f`, `activeInputs`, and inactive vars. -/
theorem LPCircuit.removeAllConstUnaryNl {C : LPCircuit} {f : Word → Bool}
    (hcomp : C.Computes f) :
    ∃ C' : LPCircuit,
      C'.varCount = C.varCount ∧
      C'.size + C.constUnaryNlCount ≤ C.size ∧
      C'.Computes f ∧
      C'.activeInputs ≤ C.activeInputs ∧
      (∀ i < C.varCount, C.varTotalUses i = 0 → C'.varTotalUses i = 0) := by
  suffices haux : ∀ (m : Nat) (C : LPCircuit), C.nlGates.length = m → C.Computes f →
      ∃ C' : LPCircuit,
        C'.varCount = C.varCount ∧
        C'.size + C.constUnaryNlCount ≤ C.size ∧
        C'.Computes f ∧
        C'.activeInputs ≤ C.activeInputs ∧
        (∀ i < C.varCount, C.varTotalUses i = 0 → C'.varTotalUses i = 0) from
    haux C.nlGates.length C rfl hcomp
  intro m; induction m with
  | zero =>
      intro C hm hcomp
      have hnil : C.nlGates = [] := List.eq_nil_of_length_eq_zero hm
      have hc0 : C.constUnaryNlCount = 0 := by
        dsimp only [LPCircuit.constUnaryNlCount]; rw [hnil]; rfl
      exact ⟨C, rfl, by omega, hcomp, Nat.le_refl _, fun _ _ h => h⟩
  | succ m ih =>
      intro C hm hcomp
      by_cases hc0 : C.constUnaryNlCount = 0
      · exact ⟨C, rfl, by omega, hcomp, Nat.le_refl _, fun _ _ h => h⟩
      · have hpos : 0 < C.constUnaryNlCount := Nat.pos_of_ne_zero hc0
        obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
        rcases List.mem_filter.mp hg with ⟨hg_mem, hg_cu⟩
        rcases List.getElem_of_mem hg_mem with ⟨j, hj, rfl⟩
        obtain ⟨rep, hvc1, hsz1, hcomp1, hact1, hzero1, hcu1⟩ :=
          C.removeDegenerateNlGate hcomp hj (Or.inl hg_cu)
        set C1 := C.removeNlGate j rep
        have hvc1' : C1.varCount = C.varCount := rfl
        have hlen1 : C1.nlGates.length = m := by
          have h1 : C1.size + 1 = C.size := C.removeNlGate_size hj rep
          dsimp only [LPCircuit.size] at h1
          have hle : C1.linEqs.length = C.linEqs.length := rfl
          omega
        obtain ⟨C', hvc', hsz', hcomp', hact', hzero'⟩ := ih C1 hlen1 hcomp1
        exact ⟨C', hvc'.trans hvc1', by omega, hcomp', Nat.le_trans hact' hact1,
          fun i hi h0 => hzero' i (hvc1'.symm ▸ hi) (hzero1 i hi h0)⟩

/-- Removing an unread top non-linear gate `0` (when neither any later non-linear gate nor `C.out`
reads wire `k₀ = C.varCount + C.linCount`) preserves `f` and reduces `C.size` by `1`. -/
theorem LPCircuit.removeUnreadNlGate0 {C : LPCircuit} {f : Word → Bool}
    (hcomp : C.Computes f) (h0 : 0 < C.nlGates.length)
    (hno_nl : ∀ g ∈ C.nlGates.drop 1, gateReadsWire g (C.varCount + C.linCount) = false)
    (hout_ne : C.outUses (C.varCount + C.linCount) = 0) :
    (C.removeNlGate 0 (.const false)).Computes f ∧
    (C.removeNlGate 0 (.const false)).size + 1 = C.size ∧
    (C.removeNlGate 0 (.const false)).activeInputs ≤ C.activeInputs := by
  set k₀ := C.varCount + C.linCount
  have hwf := hcomp.1.1
  refine ⟨⟨⟨C.removeNlGate_wellFormed hwf h0 rfl, hcomp.1.2⟩, fun x hx w hw hsat => ?_⟩,
    C.removeNlGate_size h0 (.const false),
    C.removeNlGate_activeInputs_le (fun _ _ h => nomatch h)⟩
  have hxw : (x ++ w).length = k₀ := by rw [List.length_append, hx, hw]; rfl
  have hev_ign : ∀ (gs : List B2Gate) (vals : Word), k₀ < vals.length →
      (∀ g ∈ gs, gateReadsWire g k₀ = false) →
      (∀ t (ht : t < gs.length), (gs[t]'ht).lhs < vals.length + t ∧ (gs[t]'ht).rhs < vals.length + t) →
      evalB2Gates (gs.map (substWireInGateLP k₀ (.const false))) (dropBit vals k₀) =
        dropBit (evalB2Gates gs vals) k₀ := by
    intro gs; induction gs with
    | nil => intro _ _ _ _; rfl
    | cons g rest ih =>
        intro vals hk_v hgs hwf_g
        simp only [List.map_cons, evalB2Gates]
        have hg0 := hgs g List.mem_cons_self
        have hg_wf := hwf_g 0 (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero, Nat.add_zero] at hg_wf
        have hstep : (substWireInGateLP k₀ (.const false) g).op.eval
            (OracleCircuit.lookup (dropBit vals k₀) (substWireInGateLP k₀ (.const false) g).lhs)
            (OracleCircuit.lookup (dropBit vals k₀) (substWireInGateLP k₀ (.const false) g).rhs) =
            g.op.eval (OracleCircuit.lookup vals g.lhs) (OracleCircuit.lookup vals g.rhs) := by
          have hdl_f : g.lhs = k₀ → b2OpDependsLeft g.op = false := by
            intro hl; simp only [gateReadsWire, hl, decide_true, Bool.and_true,
              Bool.or_eq_false_iff] at hg0; exact hg0.1
          have hdr_f : g.rhs = k₀ → b2OpDependsRight g.op = false := by
            intro hr; simp only [gateReadsWire, hr, decide_true, Bool.and_true,
              Bool.or_eq_false_iff] at hg0; exact hg0.2
          have hfixL : ∀ (op : B2Op) (c a b : Bool), (op.fixLeft c).eval a b = op.eval c b :=
            fun op c a b => by cases c <;> cases a <;> cases b <;> rfl
          have hfixR : ∀ (op : B2Op) (c a b : Bool), (op.fixRight c).eval a b = op.eval a c :=
            fun op c a b => by cases c <;> cases a <;> cases b <;> rfl
          dsimp only [substWireInGateLP]
          by_cases hlk : g.lhs = k₀ <;> by_cases hrk : g.rhs = k₀ <;> simp only [hlk, hrk, ↓reduceIte]
          · rw [hfixR, hfixL,
              b2Op_eval_indep_left (hdl_f hlk) false (OracleCircuit.lookup vals g.lhs) false,
              b2Op_eval_indep_right (hdr_f hrk) (OracleCircuit.lookup vals g.lhs)
                false (OracleCircuit.lookup vals g.rhs), hlk, hrk]
          · rw [hfixL, b2Op_eval_indep_left (hdl_f hlk) false (OracleCircuit.lookup vals g.lhs),
              lookup_dropBit_shiftDown hk_v hg_wf.2 hrk, hlk]
          · rw [hfixR, b2Op_eval_indep_right (hdr_f hrk) _ false (OracleCircuit.lookup vals g.rhs),
              lookup_dropBit_shiftDown hk_v hg_wf.1 hlk, hrk]
          · rw [lookup_dropBit_shiftDown hk_v hg_wf.1 hlk,
              lookup_dropBit_shiftDown hk_v hg_wf.2 hrk]
        rw [hstep]
        set v := g.op.eval (OracleCircuit.lookup vals g.lhs) (OracleCircuit.lookup vals g.rhs)
        have happ : dropBit vals k₀ ++ [v] = dropBit (vals ++ [v]) k₀ := by
          dsimp only [dropBit]
          rw [List.take_append_of_le_length (Nat.le_of_lt hk_v),
            List.drop_append_of_le_length hk_v, List.append_assoc]
        rw [happ]
        refine ih (vals ++ [v]) (by simp; omega)
          (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) fun t ht => ?_
        have h := hwf_g (t + 1) (Nat.succ_lt_succ ht)
        simp only [List.getElem_cons_succ, List.length_append, List.length_singleton] at h ⊢
        exact ⟨by omega, by omega⟩
  let v0 := (C.nlGates[0]'h0).op.eval
    (OracleCircuit.lookup (x ++ w) (C.nlGates[0]'h0).lhs)
    (OracleCircuit.lookup (x ++ w) (C.nlGates[0]'h0).rhs)
  have hdrop0 : dropBit ((x ++ w) ++ [v0]) k₀ = x ++ w := by
    dsimp only [dropBit]
    rw [List.take_append_of_le_length (Nat.le_of_eq hxw.symm),
      List.take_of_length_le (Nat.le_of_eq hxw),
      List.drop_of_length_le (by rw [List.length_append, hxw, List.length_singleton]),
      List.append_nil]
  have hsplit : C.nlGates = [C.nlGates[0]'h0] ++ C.nlGates.drop 1 := by
    have := List.take_append_drop 1 C.nlGates
    have htk1 : C.nlGates.take 1 = [C.nlGates[0]'h0] := by
      rw [List.take_succ_eq_append_getElem h0, List.take_zero, List.nil_append]
    rw [← htk1, this]
  have hfull : evalB2Gates (C.nlGates.drop 1) ((x ++ w) ++ [v0]) =
      evalB2Gates C.nlGates (x ++ w) := by
    conv_rhs => rw [hsplit, evalB2Gates_append]
    rfl
  dsimp only [LPCircuit.removeNlGate]
  simp only [List.take_zero, List.nil_append, Nat.add_zero]
  rw [← hdrop0,
    hev_ign (C.nlGates.drop 1) ((x ++ w) ++ [v0])
      (by rw [List.length_append, hxw, List.length_singleton]; omega) hno_nl
      (fun t ht => by
        rw [List.getElem_drop, List.length_append, hxw, List.length_singleton]
        have h := hwf.2.2.1 (1 + t) (by rw [List.length_drop] at ht; omega)
        exact ⟨by omega, by omega⟩),
    hfull]
  have htot_len : (evalB2Gates C.nlGates (x ++ w)).length = k₀ + C.nlGates.length := by
    rw [evalB2Gates_length, hxw]
  cases ho : C.out with
  | const c =>
      have h1 := hcomp.2 x hx w hw hsat; rw [ho] at h1; exact h1
  | wire u neg =>
      have hu_ne : u ≠ k₀ := by
        intro heq; subst heq
        dsimp only [LPCircuit.outUses] at hout_ne
        rw [ho] at hout_ne; simp only [↓reduceIte] at hout_ne; omega
      have hu_lt : u < (evalB2Gates C.nlGates (x ++ w)).length := by
        have hout_v := hwf.2.2.2; rw [ho] at hout_v
        simp only [B2Out.valid, decide_eq_true_eq] at hout_v; omega
      change B2Out.eval _ (substWireInOutLP k₀ (.const false) (.wire u neg)) = f x
      dsimp only [substWireInOutLP]
      simp only [hu_ne, ↓reduceIte, B2Out.eval]
      rw [lookup_dropBit_shiftDown (by omega) hu_lt hu_ne]
      have h1 := hcomp.2 x hx w hw hsat; rw [ho] at h1; exact h1

/-- **Triangle elimination on gate `0`:** if non-degenerate `g₀ = C.nlGates[0]` has wire
`k₀ = C.varCount + C.linCount`, `C.out` does not read `k₀`, and `k₀` has a UNIQUE consumer
`g₁ = C.nlGates[j₁]` (`1 ≤ j₁`) whose other input is `g₀.lhs` or `g₀.rhs`, then merging `g₀` into
`g₁` removes `1` gate while preserving `varCount`, `f`, and `activeInputs`. -/
theorem LPCircuit.compressTriangleAt {C : LPCircuit} {f : Word → Bool}
    (hcomp : C.Computes f) (h0 : 0 < C.nlGates.length)
    (hdepL0 : b2OpDependsLeft (C.nlGates[0]'h0).op = true)
    (hdepR0 : b2OpDependsRight (C.nlGates[0]'h0).op = true)
    (hout_ne : C.outUses (C.varCount + C.linCount) = 0)
    {j₁ : Nat} (hj₁ : j₁ < C.nlGates.length) (hj₁_pos : 1 ≤ j₁)
    (huniq : ∀ j (hj : j < C.nlGates.length),
      gateReadsWire (C.nlGates[j]'hj) (C.varCount + C.linCount) = true → j = j₁)
    (htri : ((C.nlGates[j₁]'hj₁).lhs = C.varCount + C.linCount ∧
        ((C.nlGates[j₁]'hj₁).rhs = (C.nlGates[0]'h0).lhs ∨
         (C.nlGates[j₁]'hj₁).rhs = (C.nlGates[0]'h0).rhs)) ∨
      ((C.nlGates[j₁]'hj₁).rhs = C.varCount + C.linCount ∧
        ((C.nlGates[j₁]'hj₁).lhs = (C.nlGates[0]'h0).lhs ∨
         (C.nlGates[j₁]'hj₁).lhs = (C.nlGates[0]'h0).rhs))) :
    ∃ C' : LPCircuit,
      C'.varCount = C.varCount ∧
      C'.size + 1 = C.size ∧
      C'.Computes f ∧
      C'.activeInputs ≤ C.activeInputs := by
  set k₀ := C.varCount + C.linCount
  set g₀ := C.nlGates[0]'h0
  set g₁ := C.nlGates[j₁]'hj₁
  have hwf0 := hcomp.1.1.2.2.1 0 h0
  have hg0_l : g₀.lhs < k₀ := hwf0.1
  have hg0_r : g₀.rhs < k₀ := hwf0.2
  obtain ⟨opM, hopM⟩ := b2Op_complete (fun a b =>
    if g₁.lhs = k₀ then
      g₁.op.eval (g₀.op.eval a b) (if g₁.rhs = g₀.lhs then a else b)
    else
      g₁.op.eval (if g₁.lhs = g₀.lhs then a else b) (g₀.op.eval a b))
  let g₁' : B2Gate := { op := opM, lhs := g₀.lhs, rhs := g₀.rhs }
  let C_mid : LPCircuit :=
    { varCount := C.varCount
      linCount := C.linCount
      linEqs := C.linEqs
      nlGates := C.nlGates.set j₁ g₁'
      out := C.out }
  have hmid_wf : C_mid.WellFormed := by
    refine ⟨hcomp.1.1.1, hcomp.1.1.2.1, ?_, ?_⟩
    · intro j hj
      dsimp only [C_mid] at hj ⊢
      rw [List.length_set] at hj
      by_cases hjj : j = j₁
      · subst hjj; simp only [List.getElem_set_self, g₁']; exact ⟨by omega, by omega⟩
      · simp only [List.getElem_set_ne (Ne.symm hjj)]; exact hcomp.1.1.2.2.1 j hj
    · dsimp only [C_mid]; rw [List.length_set]; exact hcomp.1.1.2.2.2
  have hmid_eval : ∀ (x w : Word), x.length = C.varCount → w.length = C.linCount →
      evalB2Gates C_mid.nlGates (x ++ w) = evalB2Gates C.nlGates (x ++ w) := by
    intro x w hx hw
    have hxw : (x ++ w).length = k₀ := by rw [List.length_append, hx, hw]
    have hpre_eq : ∀ t (ht : t ≤ C.nlGates.length),
        evalB2Gates (C_mid.nlGates.take t) (x ++ w) = evalB2Gates (C.nlGates.take t) (x ++ w) := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ t ih =>
          intro ht
          have ht_mid : t < C_mid.nlGates.length := by dsimp only [C_mid]; rw [List.length_set]; exact ht
          have htk_mid : C_mid.nlGates.take (t + 1) =
              C_mid.nlGates.take t ++ [C_mid.nlGates[t]'ht_mid] :=
            List.take_succ_eq_append_getElem ht_mid
          have htk_orig : C.nlGates.take (t + 1) = C.nlGates.take t ++ [C.nlGates[t]'ht] :=
            List.take_succ_eq_append_getElem ht
          rw [htk_mid, htk_orig, evalB2Gates_append, evalB2Gates_append, ih (Nat.le_of_lt ht)]
          set pre := evalB2Gates (C.nlGates.take t) (x ++ w)
          by_cases htt : t = j₁
          · subst t
            simp only [C_mid, List.getElem_set_self, evalB2Gates, g₁']
            have h0_val : OracleCircuit.lookup pre k₀ =
                g₀.op.eval (OracleCircuit.lookup pre g₀.lhs) (OracleCircuit.lookup pre g₀.rhs) := by
              have hsplit0 : C.nlGates.take j₁ = [g₀] ++ (C.nlGates.take j₁).drop 1 := by
                have := List.take_append_drop 1 (C.nlGates.take j₁)
                have htk1 : (C.nlGates.take j₁).take 1 = [g₀] := by
                  rw [List.take_take, Nat.min_eq_left hj₁_pos,
                    List.take_succ_eq_append_getElem h0, List.take_zero, List.nil_append]
                rw [← htk1, this]
              have hpre_pref : pre = evalB2Gates ((C.nlGates.take j₁).drop 1)
                  (evalB2Gates [g₀] (x ++ w)) := by
                dsimp only [pre]; conv_lhs => rw [hsplit0]
                rw [evalB2Gates_append]
              have h1len : (evalB2Gates [g₀] (x ++ w)).length = k₀ + 1 := by
                rw [evalB2Gates_length, hxw]; simp only [List.length_singleton]
              rw [hpre_pref,
                evalB2Gates_prefix ((C.nlGates.take j₁).drop 1) (evalB2Gates [g₀] (x ++ w))
                  (by rw [h1len]; omega),
                evalB2Gates_prefix ((C.nlGates.take j₁).drop 1) (evalB2Gates [g₀] (x ++ w))
                  (by rw [h1len]; omega),
                evalB2Gates_prefix ((C.nlGates.take j₁).drop 1) (evalB2Gates [g₀] (x ++ w))
                  (by rw [h1len]; omega)]
              simp only [evalB2Gates]
              rw [lookup_append_singleton_eq hxw,
                lookup_append_left_lt (xs := x ++ w) (hxw.symm ▸ hg0_l),
                lookup_append_left_lt (xs := x ++ w) (hxw.symm ▸ hg0_r)]
            have htri' : (g₁.lhs = k₀ ∧ (g₁.rhs = g₀.lhs ∨ g₁.rhs = g₀.rhs)) ∨
                (g₁.rhs = k₀ ∧ (g₁.lhs = g₀.lhs ∨ g₁.lhs = g₀.rhs)) := htri
            have hge : opM.eval (OracleCircuit.lookup pre g₀.lhs) (OracleCircuit.lookup pre g₀.rhs) =
                g₁.op.eval (OracleCircuit.lookup pre g₁.lhs) (OracleCircuit.lookup pre g₁.rhs) := by
              rw [hopM]
              rcases htri' with ⟨hl, hr | hr⟩ | ⟨hr, hl | hl⟩
              · simp only [hl, hr, ↓reduceIte, h0_val]
              · simp only [hl, hr, ↓reduceIte, h0_val]
                split
                · rename_i heq; rw [heq]
                · rfl
              · have hnk : g₀.lhs ≠ k₀ := by omega
                simp only [hl, hr, hnk, ↓reduceIte, h0_val]
              · have hnk : g₀.rhs ≠ k₀ := by omega
                simp only [hl, hr, hnk, ↓reduceIte, h0_val]
                split
                · rename_i heq; rw [heq]
                · rfl
            exact congrArg (fun b => pre ++ [b]) hge
          · simp only [C_mid, List.getElem_set_ne (Ne.symm htt)]
    have hfull := hpre_eq C.nlGates.length (Nat.le_refl _)
    rw [List.take_of_length_le (by dsimp only [C_mid]; rw [List.length_set]),
      List.take_of_length_le (Nat.le_refl _)] at hfull
    exact hfull
  have hmid_comp : C_mid.Computes f :=
    ⟨⟨hmid_wf, hcomp.1.2⟩, fun x hx w hw hsat => by
      dsimp only [C_mid]; rw [hmid_eval x w hx hw]; exact hcomp.2 x hx w hw hsat⟩
  have hmid_h0 : 0 < C_mid.nlGates.length := by dsimp only [C_mid]; rw [List.length_set]; exact h0
  have hmid_no_k0 : ∀ g ∈ C_mid.nlGates.drop 1, gateReadsWire g k₀ = false := by
    intro g hg
    rcases List.getElem_of_mem hg with ⟨t, ht, rfl⟩
    rw [List.getElem_drop]
    have hlt : 1 + t < C.nlGates.length := by
      dsimp only [C_mid] at ht; rw [List.length_drop, List.length_set] at ht; omega
    dsimp only [C_mid]
    by_cases hjj : 1 + t = j₁
    · simp only [hjj, List.getElem_set_self, g₁', gateReadsWire]
      have h1 : g₀.lhs ≠ k₀ := by omega
      have h2 : g₀.rhs ≠ k₀ := by omega
      simp only [decide_eq_false h1, decide_eq_false h2, Bool.and_false, Bool.or_self]
    · simp only [List.getElem_set_ne (Ne.symm hjj)]
      cases hrd : gateReadsWire (C.nlGates[1 + t]'hlt) k₀ with
      | false => rfl
      | true => exact absurd (huniq (1 + t) hlt hrd) hjj
  have hrm := C_mid.removeUnreadNlGate0 hmid_comp hmid_h0 hmid_no_k0 hout_ne
  have hmid_act : C_mid.activeInputs ≤ C.activeInputs := by
    refine activeInputs_le_of_subset rfl fun i hi hpos => ?_
    dsimp only [LPCircuit.varTotalUses, LPCircuit.varGateDeg] at hpos ⊢
    by_cases hnl_p : 0 < C_mid.varNlUses i
    · obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hnl_p)
      rcases List.mem_filter.mp hg with ⟨hg_m, hi_rd⟩
      rcases List.getElem_of_mem hg_m with ⟨idx, hidx, rfl⟩
      dsimp only [C_mid] at hidx hi_rd
      rw [List.length_set] at hidx
      by_cases hjj : idx = j₁
      · subst hjj; simp only [List.getElem_set_self, g₁', gateReadsWire] at hi_rd
        have hg0_rd : gateReadsWire g₀ i = true := by
          dsimp only [gateReadsWire]
          rcases Bool.or_eq_true_iff.mp hi_rd with h1 | h2
          · have hli := of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2
            simp only [hdepL0, hli, decide_true, Bool.and_true, Bool.true_or]
          · have hri := of_decide_eq_true (Bool.and_eq_true_iff.mp h2).2
            simp only [hdepR0, hri, decide_true, Bool.and_true, Bool.or_true]
        have hp := varNlUses_pos_of_mem (List.getElem_mem h0) hg0_rd; omega
      · simp only [List.getElem_set_ne (Ne.symm hjj)] at hi_rd
        have hp := varNlUses_pos_of_mem (List.getElem_mem hidx) hi_rd; omega
    · have h1 : C_mid.varLinUses i = C.varLinUses i := rfl
      have h2 : C_mid.outUses i = C.outUses i := rfl
      omega
  have hsz' : (C_mid.removeNlGate 0 (.const false)).size + 1 = C.size := by
    have h2 : C_mid.size = C.size := by dsimp only [C_mid, LPCircuit.size]; rw [List.length_set]
    omega
  exact ⟨C_mid.removeNlGate 0 (.const false), rfl, hsz', hrm.1, Nat.le_trans hrm.2.2 hmid_act⟩

/-- Restrict input variable `i < C.varCount` of an `LPCircuit` to constant `b : Bool`. -/
def LPCircuit.restrictVarConst (C : LPCircuit) (i : Nat) (b : Bool) : LPCircuit where
  varCount := C.varCount - 1
  linCount := C.linCount
  linEqs := C.linEqs.map fun e => (e.substWire i (.const b)).mapWires (shiftDownIdx i)
  nlGates := C.nlGates.map (substWireInGateLP i (.const b))
  out := substWireInOutLP i (.const b) C.out

/-- Complete specification of `LPCircuit.restrictVarConst`: restricting `x_i := b` (with
`2 ≤ C.varCount` and `i < C.varCount`) yields a valid `LPCircuit` of the same size computing
`fun z' => f (insertBit z' i b)` with at least `C.varLinUses i` linear equations of width `≤ 2`. -/
theorem LPCircuit.restrictVarConst_spec {C : LPCircuit} {f : Word → Bool}
    (hcomp : C.Computes f) (h2 : 2 ≤ C.varCount) {i : Nat} (hi : i < C.varCount) (b : Bool) :
    let C' := C.restrictVarConst i b
    C'.varCount = C.varCount - 1 ∧
    C'.linCount = C.linCount ∧
    C'.size = C.size ∧
    C'.nlGates.length = C.nlGates.length ∧
    C'.Computes (fun z' => f (insertBit z' i b)) ∧
    C.varLinUses i ≤ C'.widthLe2Count := by
  rcases hcomp with ⟨⟨hwf, hlin⟩, heval⟩
  rcases hwf with ⟨hlen, heqs, hnlwf, hout⟩
  set C' := C.restrictVarConst i b
  have hdrop_ins : ∀ (z' w : Word), z'.length = C.varCount - 1 →
      dropBit (insertBit z' i b ++ w) i = z' ++ w := by
    intro z' w hz'
    have hins : (insertBit z' i b).length = C.varCount := insertBit_length hz' hi
    dsimp only [dropBit]
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      ← List.append_assoc]
    have hdb : dropBit (insertBit z' i b) i = z' := dropBit_insertBit hz' hi
    dsimp only [dropBit] at hdb
    rw [hdb]
  have hwf' : C'.WellFormed := by
    refine ⟨by simp only [C', LPCircuit.restrictVarConst, List.length_map, hlen], ?_, ?_, ?_⟩
    · intro e' he'
      rcases List.mem_map.mp he' with ⟨e, he_in, rfl⟩
      rcases heqs e he_in with ⟨hl3, hnd_e, hlt_e⟩
      refine ⟨Nat.le_trans (cancelWireDups_length_le _) (by
          rw [List.length_map]; exact Nat.le_trans (e.substWire_length_le i (.const b)) hl3),
        cancelWireDups_nodup _, ?_⟩
      intro w hw
      rcases List.mem_map.mp (cancelWireDups_subset hw) with ⟨z, hz, rfl⟩
      have hz_p : z < C.varCount + C.linCount ∧ z ≠ i := by
        dsimp only [LinEq.substWire] at hz
        split at hz
        · have hz_er := cancelWireDups_subset hz
          exact ⟨hlt_e z (List.mem_of_mem_erase hz_er),
            fun hzi => (List.Nodup.not_mem_erase hnd_e) (hzi ▸ hz_er)⟩
        · exact ⟨hlt_e z hz, fun hzi => ‹i ∉ e.wires› (hzi ▸ hz)⟩
      dsimp only [C', LPCircuit.restrictVarConst, shiftDownIdx]; split <;> omega
    · intro j hj
      simp only [C', LPCircuit.restrictVarConst, List.length_map] at hj
      simp only [C', LPCircuit.restrictVarConst, List.getElem_map]
      have hg := hnlwf j hj
      have hsh : ∀ w, w < C.varCount + C.linCount + j → w ≠ i →
          shiftDownIdx i w < (C.varCount - 1) + C.linCount + j := by
        intro w hw _; dsimp only [shiftDownIdx]; split <;> omega
      dsimp only [substWireInGateLP]
      by_cases h1 : (C.nlGates[j]'hj).lhs = i <;> by_cases h2' : (C.nlGates[j]'hj).rhs = i <;>
        simp only [h1, h2', ↓reduceIte]
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, hsh _ hg.2 h2'⟩
      · exact ⟨hsh _ hg.1 h1, by omega⟩
      · exact ⟨hsh _ hg.1 h1, hsh _ hg.2 h2'⟩
    · simp only [C', LPCircuit.restrictVarConst, List.length_map]
      cases ho : C.out with
      | const _ => rfl
      | wire u neg =>
          rw [ho] at hout; simp only [B2Out.valid, decide_eq_true_eq] at hout
          dsimp only [substWireInOutLP]; split
          · rfl
          · rename_i hne; dsimp only [B2Out.valid, shiftDownIdx]; rw [decide_eq_true_eq]
            split <;> omega
  have hmap_sat : ∀ (e : LinEq) (z' w : Word), e ∈ C.linEqs →
      z'.length = C.varCount - 1 → w.length = C.linCount →
      (((e.substWire i (.const b)).mapWires (shiftDownIdx i)).Satisfied (z' ++ w) ↔
        e.Satisfied (insertBit z' i b ++ w)) := by
    intro e z' w he hz' hw
    have hins : (insertBit z' i b).length = C.varCount := insertBit_length hz' hi
    have hlook_i : OracleCircuit.lookup (insertBit z' i b ++ w) i = b := by
      rw [lookup_append_left_lt (by omega), lookup_insertBit_cases (by omega) (by omega)]
      simp only [Nat.lt_irrefl, ↓reduceIte]
    rcases heqs e he with ⟨_, hnd_e, hlt_e⟩
    have hlhs : ((e.substWire i (.const b)).mapWires (shiftDownIdx i)).lhsVal (z' ++ w) =
        (e.substWire i (.const b)).lhsVal (insertBit z' i b ++ w) := by
      rw [← hdrop_ins z' w hz']
      refine LinEq.mapWires_lhsVal fun z hz => ?_
      have hz_p : z < C.varCount + C.linCount ∧ z ≠ i := by
        dsimp only [LinEq.substWire] at hz
        split at hz
        · have hz_er := cancelWireDups_subset hz
          exact ⟨hlt_e z (List.mem_of_mem_erase hz_er),
            fun hzi => (List.Nodup.not_mem_erase hnd_e) (hzi ▸ hz_er)⟩
        · exact ⟨hlt_e z hz, fun hzi => ‹i ∉ e.wires› (hzi ▸ hz)⟩
      exact lookup_dropBit_shiftDown (by rw [List.length_append, hins, hw]; omega)
        (by rw [List.length_append, hins, hw]; omega) hz_p.2
    have hiff := LinEq.substWire_satisfied_iff (e := e) (w := i) (rep := .const b) hlook_i
    dsimp only [LinEq.Satisfied] at hiff ⊢
    rw [hlhs]; exact hiff
  have hlin' : C'.LinValid := by
    intro z' hz'
    have hz'' : z'.length = C.varCount - 1 := hz'
    obtain ⟨w, ⟨hw, hwsat⟩, hwuniq⟩ := hlin (insertBit z' i b) (insertBit_length hz'' hi)
    refine ⟨w, ⟨hw, fun e' he' => ?_⟩, fun w' ⟨hw', hsat'⟩ => hwuniq w' ⟨hw', fun e he => ?_⟩⟩
    · rcases List.mem_map.mp he' with ⟨e, he_in, rfl⟩
      exact (hmap_sat e z' w he_in hz'' hw).mpr (hwsat e he_in)
    · exact (hmap_sat e z' w' he hz'' hw').mp (hsat' _ (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hcomp' : C'.Computes (fun z' => f (insertBit z' i b)) := by
    refine ⟨⟨hwf', hlin'⟩, fun z' hz' w hw hsat => ?_⟩
    have hz'' : z'.length = C.varCount - 1 := hz'
    have hins : (insertBit z' i b).length = C.varCount := insertBit_length hz'' hi
    have hsat_orig : ∀ e ∈ C.linEqs, e.Satisfied (insertBit z' i b ++ w) :=
      fun e he => (hmap_sat e z' w he hz'' hw).mp (hsat _ (List.mem_map.mpr ⟨e, he, rfl⟩))
    have hlook_i : OracleCircuit.lookup (insertBit z' i b ++ w) i = b := by
      rw [lookup_append_left_lt (by omega), lookup_insertBit_cases (by omega) (by omega)]
      simp only [Nat.lt_irrefl, ↓reduceIte]
    have hxw_len : (insertBit z' i b ++ w).length = C.varCount + C.linCount := by
      rw [List.length_append, hins, hw]; rfl
    dsimp only [C', LPCircuit.restrictVarConst]
    rw [← hdrop_ins z' w hz'',
      evalB2Gates_substWireInGateLP C.nlGates (insertBit z' i b ++ w) i (.const b)
        (by omega) rfl (fun _ _ h => nomatch h) hlook_i
        (fun j hj => by rw [hxw_len]; exact hnlwf j hj)]
    have htot_len : (evalB2Gates C.nlGates (insertBit z' i b ++ w)).length =
        C.varCount + C.linCount + C.nlGates.length := by
      rw [evalB2Gates_length, hxw_len]
    have hval_tot : OracleCircuit.lookup (evalB2Gates C.nlGates (insertBit z' i b ++ w)) i =
        (B2Out.const b).eval (evalB2Gates C.nlGates (insertBit z' i b ++ w)) := by
      rw [evalB2Gates_prefix C.nlGates (insertBit z' i b ++ w) (by omega), hlook_i]; rfl
    rw [substWireInOutLP_eval (rep := .const b) (by omega) (htot_len.symm ▸ hout) rfl
      (fun _ _ h => nomatch h) hval_tot]
    exact heval (insertBit z' i b) hins w hw hsat_orig
  have hw2' : C.varLinUses i ≤ C'.widthLe2Count := by
    dsimp only [LPCircuit.varLinUses, LPCircuit.widthLe2Count, C', LPCircuit.restrictVarConst]
    have haux : ∀ es : List LinEq, (∀ e ∈ es, e.wires.length ≤ 3) →
        (es.filter fun e => decide (i ∈ e.wires)).length ≤
        ((es.map fun e => (e.substWire i (.const b)).mapWires (shiftDownIdx i)).filter
          fun e => decide (e.wires.length ≤ 2)).length := by
      intro es; induction es with
      | nil => intro _; exact Nat.le_refl 0
      | cons e es ih =>
          intro h3
          simp only [List.map_cons, List.filter_cons]
          have hrec := ih (fun x hx => h3 x (List.mem_cons_of_mem e hx))
          by_cases him : i ∈ e.wires
          · have hl2 : ((e.substWire i (.const b)).mapWires (shiftDownIdx i)).wires.length ≤ 2 := by
              dsimp only [LinEq.mapWires, LinEq.substWire]
              simp only [him, ↓reduceIte]
              have h1 := cancelWireDups_length_le ((cancelWireDups (e.wires.erase i)).map (shiftDownIdx i))
              rw [List.length_map] at h1
              have h2 := cancelWireDups_length_le (e.wires.erase i)
              have h3e := List.length_erase_of_mem him
              have he3 := h3 e List.mem_cons_self
              omega
            simp only [decide_eq_true him, decide_eq_true hl2, ↓reduceIte, List.length_cons]; omega
          · simp only [decide_eq_false him, Bool.false_eq_true, ↓reduceIte]
            split
            · simp only [List.length_cons]; omega
            · exact hrec
    exact haux C.linEqs (fun e he => (heqs e he).1)
  refine ⟨rfl, rfl, ?_, by simp only [C', LPCircuit.restrictVarConst, List.length_map], hcomp', hw2'⟩
  simp only [C', LPCircuit.restrictVarConst, LPCircuit.size, List.length_map]

/-- Wire-index involution swapping wire `i` with wire `u` and fixing every other wire. -/
def swapIdx (i u w : Nat) : Nat :=
  if w = i then u else if w = u then i else w

/-- `swapIdx i u` is an involution. -/
theorem swapIdx_invol (i u w : Nat) : swapIdx i u (swapIdx i u w) = w := by
  dsimp only [swapIdx]
  by_cases h1 : w = i
  · subst w; by_cases h2 : u = i <;> simp only [h2, ↓reduceIte]
  · by_cases h2 : w = u
    · subst w; simp only [h1, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]

/-- `dotMod2` split at a bit `i` where `mask` has `true`:
`dotMod2 mask (insertBit z' i bx) = dotMod2 (dropBit mask i) z' ⊕ bx`. -/
theorem dotMod2_insertBit_of_true {n i : Nat} {mask z' : Word}
    (hmask_len : mask.length = n) (hz' : z'.length = n - 1) (hi : i < n)
    (hmask_i : OracleCircuit.lookup mask i = true) (bx : Bool) :
    dotMod2 mask (insertBit z' i bx) = xor (dotMod2 (dropBit mask i) z') bx := by
  have hdot_comm : ∀ a b : Word, a.length = b.length → dotMod2 a b = dotMod2 b a := by
    intro a; induction a with
    | nil => intro b hb; cases b with | nil => rfl | cons _ _ => cases hb
    | cons x xs ih =>
        intro b hb; cases b with
        | nil => cases hb
        | cons y ys => simp only [dotMod2, Bool.and_comm x y, ih ys (Nat.succ.inj hb)]
  have hmd_len : (dropBit mask i).length = n - 1 := by rw [dropBit_length (by omega), hmask_len]
  have hmi_len : (insertBit (dropBit mask i) i false).length = n := insertBit_length hmd_len hi
  have hmask_eq : mask = wordXor (insertBit (dropBit mask i) i false) (unitWord n i) := by
    refine List.ext_getElem (by rw [hmask_len, wordXor_len hmi_len (unitWord_length n i)])
      fun t ht1 ht2 => ?_
    have ht_n : t < n := hmask_len ▸ ht1
    rw [← lookup_eq_getElem ht1, ← lookup_eq_getElem ht2,
      lookup_wordXor hmi_len (unitWord_length n i), lookup_unitWord ht_n,
      lookup_insertBit_cases (by omega) (by omega)]
    by_cases hlt : t < i
    · have hne : t ≠ i := by omega
      have hsh : shiftDownIdx i t = t := by
        dsimp only [shiftDownIdx]
        have hnot : ¬ (i < t) := by omega
        simp only [hnot, ↓reduceIte]
      simp only [hlt, hne, decide_false, Bool.xor_false, ↓reduceIte]
      conv_rhs => rw [← hsh]
      rw [lookup_dropBit_shiftDown (by omega) (by omega) hne]
    · by_cases heq : t = i
      · subst heq; simp only [Nat.lt_irrefl, decide_true, Bool.false_xor, ↓reduceIte, hmask_i]
      · have hgt : i < t := by omega
        have hsh : shiftDownIdx i t = t - 1 := by
          dsimp only [shiftDownIdx]; simp only [hgt, ↓reduceIte]
        simp only [hlt, heq, decide_false, Bool.xor_false, ↓reduceIte]
        conv_rhs => rw [← hsh]
        rw [lookup_dropBit_shiftDown (by omega) (by omega) heq]
  have hins_len : (insertBit z' i bx).length = n := insertBit_length hz' hi
  conv_lhs => rw [hmask_eq]
  rw [dotMod2_wordXor_left _ _ _ (hmi_len.trans (unitWord_length n i).symm),
    dotMod2_insertBit_false (hmd_len.trans hz'.symm) (by omega),
    hdot_comm (unitWord n i) (insertBit z' i bx) ((unitWord_length n i).trans hins_len.symm),
    dotMod2_unitWord hins_len hi,
    lookup_insertBit_cases (by omega) (by omega)]
  simp only [Nat.lt_irrefl, ↓reduceIte]

/-- Swap input wire `i < C.varCount` with linear wire `u` (`C.varCount ≤ u < C.varCount + C.linCount`)
across all equations, non-linear gates, and output of an `LPCircuit`. -/
def LPCircuit.swapInputAndLin (C : LPCircuit) (i u : Nat) : LPCircuit where
  varCount := C.varCount
  linCount := C.linCount
  linEqs := C.linEqs.map fun e => e.mapWires (swapIdx i u)
  nlGates := C.nlGates.map fun g =>
    { op := g.op, lhs := swapIdx i u g.lhs, rhs := swapIdx i u g.rhs }
  out := match C.out with | .const b => .const b | .wire w neg => .wire (swapIdx i u w) neg

/-- Complete specification of `LPCircuit.swapInputAndLin`: if linear wire `u` computes the affine
function `dotMod2 mask x ⊕ c₀` with `OracleCircuit.lookup mask i = true`, then swapping `i ↔ u`
yields a valid `LPCircuit` of the same size computing
`fun x' => f (insertBit (dropBit x' i) i (dotMod2 (dropBit mask i) (dropBit x' i) ⊕ x'[i] ⊕ c₀))`
with `C.varLinUses u ≤ C'.varLinUses i`. -/
theorem LPCircuit.swapInputAndLin_spec {C : LPCircuit} {f : Word → Bool}
    (hcomp : C.Computes f) {i u : Nat} (hi : i < C.varCount)
    (hu_lo : C.varCount ≤ u) (hu_hi : u < C.varCount + C.linCount)
    {mask : Word} (hmask_len : mask.length = C.varCount) (hmask_i : OracleCircuit.lookup mask i = true)
    (c₀ : Bool)
    (hu_form : ∀ (x w : Word), x.length = C.varCount → w.length = C.linCount →
      (∀ e ∈ C.linEqs, e.Satisfied (x ++ w)) →
      OracleCircuit.lookup w (u - C.varCount) = xor (dotMod2 mask x) c₀) :
    let C' := C.swapInputAndLin i u
    C'.varCount = C.varCount ∧
    C'.linCount = C.linCount ∧
    C'.size = C.size ∧
    C'.nlGates.length = C.nlGates.length ∧
    C'.Computes (fun x' =>
      f (insertBit (dropBit x' i) i
        (xor (dotMod2 (dropBit mask i) (dropBit x' i)) (xor (OracleCircuit.lookup x' i) c₀)))) ∧
    C.varLinUses u ≤ C'.varLinUses i := by
  rcases hcomp with ⟨⟨hwf, hlin⟩, heval⟩
  rcases hwf with ⟨hlen, heqs, hnlwf, hout⟩
  set C' := C.swapInputAndLin i u
  have hswap_lt : ∀ {B w : Nat}, C.varCount + C.linCount ≤ B → w < B → swapIdx i u w < B := by
    intro B w hB hw; dsimp only [swapIdx]; split <;> [omega; split <;> omega]
  have hwf' : C'.WellFormed := by
    refine ⟨by simp only [C', LPCircuit.swapInputAndLin, List.length_map, hlen], ?_, ?_, ?_⟩
    · intro e' he'
      rcases List.mem_map.mp he' with ⟨e, he_in, rfl⟩
      rcases heqs e he_in with ⟨hl3, _, hlt_e⟩
      refine ⟨Nat.le_trans (cancelWireDups_length_le _) (by rw [List.length_map]; exact hl3),
        cancelWireDups_nodup _, fun w hw => ?_⟩
      rcases List.mem_map.mp (cancelWireDups_subset hw) with ⟨z, hz, rfl⟩
      exact hswap_lt (Nat.le_refl _) (hlt_e z hz)
    · intro j hj
      simp only [C', LPCircuit.swapInputAndLin, List.length_map] at hj
      simp only [C', LPCircuit.swapInputAndLin, List.getElem_map]
      have hg := hnlwf j hj
      exact ⟨hswap_lt (by omega) hg.1, hswap_lt (by omega) hg.2⟩
    · simp only [C', LPCircuit.swapInputAndLin, List.length_map]
      cases ho : C.out with
      | const _ => rfl
      | wire w neg =>
          rw [ho] at hout; simp only [B2Out.valid, decide_eq_true_eq] at hout ⊢
          exact hswap_lt (by omega) hout
  -- Helper: swapping bit `i` of `x` and bit `u - varCount` of `w`
  let setBitAt : Word → Nat → Bool → Word := fun s idx val => insertBit (dropBit s idx) idx val
  have hset_len : ∀ (s : Word) (idx : Nat) (val : Bool), idx < s.length →
      (setBitAt s idx val).length = s.length := by
    intro s idx val hidx
    dsimp only [setBitAt]
    exact insertBit_length (dropBit_length hidx) hidx
  have hset_lookup : ∀ (s : Word) (idx k : Nat) (val : Bool), idx < s.length → k < s.length →
      OracleCircuit.lookup (setBitAt s idx val) k =
        if k = idx then val else OracleCircuit.lookup s k := by
    intro s idx k val hidx hk
    dsimp only [setBitAt]
    have h1 := dropBit_length hidx
    rw [lookup_insertBit_cases (by omega) (by omega)]
    by_cases hlt : k < idx
    · have hne : k ≠ idx := by omega
      simp only [hlt, hne, ↓reduceIte]
      have hsh : shiftDownIdx idx k = k := by
        dsimp only [shiftDownIdx]
        have hnot : ¬ (idx < k) := by omega
        simp only [hnot, ↓reduceIte]
      conv_lhs => rw [← hsh]
      rw [lookup_dropBit_shiftDown hidx hk hne]
    · by_cases heq : k = idx
      · subst heq; simp only [Nat.lt_irrefl, ↓reduceIte]
      · simp only [hlt, heq, ↓reduceIte]
        have hgt : idx < k := by omega
        have hsh : shiftDownIdx idx k = k - 1 := by
          dsimp only [shiftDownIdx]; simp only [hgt, ↓reduceIte]
        rw [← hsh, lookup_dropBit_shiftDown hidx hk heq]
  have hset_self : ∀ (s : Word) (idx : Nat), idx < s.length →
      setBitAt s idx (OracleCircuit.lookup s idx) = s := by
    intro s idx hidx
    dsimp only [setBitAt]
    exact insertBit_dropBit_eq hidx
  have hset_idem : ∀ (s : Word) (idx : Nat) (v1 v2 : Bool), idx < s.length →
      setBitAt (setBitAt s idx v1) idx v2 = setBitAt s idx v2 := by
    intro s idx v1 v2 hidx
    dsimp only [setBitAt]
    rw [dropBit_insertBit (dropBit_length hidx) hidx]
  have hswap_lookup : ∀ (x w : Word) (z : Nat),
      x.length = C.varCount → w.length = C.linCount → z < C.varCount + C.linCount →
      OracleCircuit.lookup
        (setBitAt x i (OracleCircuit.lookup w (u - C.varCount)) ++
         setBitAt w (u - C.varCount) (OracleCircuit.lookup x i)) (swapIdx i u z) =
      OracleCircuit.lookup (x ++ w) z := by
    intro x w z hx hw hz
    have hxl : (setBitAt x i (OracleCircuit.lookup w (u - C.varCount))).length = C.varCount :=
      (hset_len x i _ (by omega)).trans hx
    have hwl : (setBitAt w (u - C.varCount) (OracleCircuit.lookup x i)).length = C.linCount :=
      (hset_len w (u - C.varCount) _ (by omega)).trans hw
    dsimp only [swapIdx]
    by_cases hzi : z = i
    · subst z
      simp only [↓reduceIte]
      rw [lookup_append_right_ge (by omega), hxl,
        hset_lookup w (u - C.varCount) (u - C.varCount) _ (by omega) (by omega),
        lookup_append_left_lt (by omega)]
      simp only [↓reduceIte]
    · by_cases hzu : z = u
      · subst z
        simp only [hzi, ↓reduceIte]
        rw [lookup_append_left_lt (by omega),
          hset_lookup x i i _ (by omega) (by omega),
          lookup_append_right_ge (by omega), hx]
        simp only [↓reduceIte]
      · simp only [hzi, hzu, ↓reduceIte]
        by_cases hzx : z < C.varCount
        · rw [lookup_append_left_lt (by omega), lookup_append_left_lt (by omega),
            hset_lookup x i z _ (by omega) (by omega)]
          simp only [hzi, ↓reduceIte]
        · have hne_u : z - C.varCount ≠ u - C.varCount := by omega
          rw [lookup_append_right_ge (by omega), lookup_append_right_ge (by omega), hxl, hx,
            hset_lookup w (u - C.varCount) (z - C.varCount) _ (by omega) (by omega)]
          simp only [hne_u, ↓reduceIte]
  have hsat_swap : ∀ (e : LinEq) (x w : Word), e ∈ C.linEqs →
      x.length = C.varCount → w.length = C.linCount →
      ((e.mapWires (swapIdx i u)).Satisfied
        (setBitAt x i (OracleCircuit.lookup w (u - C.varCount)) ++
         setBitAt w (u - C.varCount) (OracleCircuit.lookup x i)) ↔
        e.Satisfied (x ++ w)) := by
    intro e x w he hx hw
    dsimp only [LinEq.Satisfied]
    rw [LinEq.mapWires_lhsVal (fun z hz => hswap_lookup x w z hx hw ((heqs e he).2.2 z hz))]
    exact Iff.rfl
  have hdot_split : ∀ (z' : Word) (bx : Bool), z'.length = C.varCount - 1 →
      dotMod2 mask (insertBit z' i bx) = xor (dotMod2 (dropBit mask i) z') bx :=
    fun z' bx hz' => dotMod2_insertBit_of_true hmask_len hz' hi hmask_i bx
  -- Forward/inverse bijection between `(x', w')` of `C'` and `(x, w)` of `C`
  have hlin' : C'.LinValid := by
    intro x' hx'
    have hx'' : x'.length = C.varCount := hx'
    have hdb_x' : (dropBit x' i).length = C.varCount - 1 := by rw [dropBit_length (by omega), hx'']
    let bx := xor (dotMod2 (dropBit mask i) (dropBit x' i)) (xor (OracleCircuit.lookup x' i) c₀)
    let x := insertBit (dropBit x' i) i bx
    have hx_len : x.length = C.varCount := insertBit_length hdb_x' hi
    obtain ⟨w, ⟨hw, hwsat⟩, hwuniq⟩ := hlin x hx_len
    have hwu_val : OracleCircuit.lookup w (u - C.varCount) = OracleCircuit.lookup x' i := by
      rw [hu_form x w hx_len hw hwsat]
      dsimp only [x]
      rw [hdot_split (dropBit x' i) bx hdb_x']
      dsimp only [bx]
      cases dotMod2 (dropBit mask i) (dropBit x' i) <;>
        cases OracleCircuit.lookup x' i <;> cases c₀ <;> decide
    have hx_sw : setBitAt x i (OracleCircuit.lookup w (u - C.varCount)) = x' := by
      rw [hwu_val]; dsimp only [x]; rw [hset_idem x' i bx (OracleCircuit.lookup x' i) (by omega)]
      exact hset_self x' i (by omega)
    let w' := setBitAt w (u - C.varCount) (OracleCircuit.lookup x i)
    have hw'_len : w'.length = C.linCount := (hset_len w _ _ (by omega)).trans hw
    refine ⟨w', ⟨hw'_len, fun e' he' => ?_⟩, fun w1' ⟨hw1', hsat1'⟩ => ?_⟩
    · rcases List.mem_map.mp he' with ⟨e, he_in, rfl⟩
      rw [← hx_sw]
      exact (hsat_swap e x w he_in hx_len hw).mpr (hwsat e he_in)
    · have hw1'' : w1'.length = C.linCount := hw1'
      let x1 := setBitAt x' i (OracleCircuit.lookup w1' (u - C.varCount))
      let w1 := setBitAt w1' (u - C.varCount) (OracleCircuit.lookup x' i)
      have hx1_len : x1.length = C.varCount := (hset_len x' i _ (by omega)).trans hx''
      have hw1_len : w1.length = C.linCount := (hset_len w1' _ _ (by omega)).trans hw1''
      have hsw_back : setBitAt x1 i (OracleCircuit.lookup w1 (u - C.varCount)) = x' ∧
          setBitAt w1 (u - C.varCount) (OracleCircuit.lookup x1 i) = w1' := by
        have h1 : OracleCircuit.lookup w1 (u - C.varCount) = OracleCircuit.lookup x' i := by
          dsimp only [w1]; rw [hset_lookup w1' _ _ _ (by omega) (by omega)]; simp only [↓reduceIte]
        have h2 : OracleCircuit.lookup x1 i = OracleCircuit.lookup w1' (u - C.varCount) := by
          dsimp only [x1]; rw [hset_lookup x' _ _ _ (by omega) (by omega)]; simp only [↓reduceIte]
        exact ⟨by rw [h1]; dsimp only [x1]; rw [hset_idem x' i _ _ (by omega)]; exact hset_self x' i (by omega),
          by rw [h2]; dsimp only [w1]; rw [hset_idem w1' _ _ _ (by omega)]; exact hset_self w1' _ (by omega)⟩
      have hw1_sat : ∀ e ∈ C.linEqs, e.Satisfied (x1 ++ w1) := by
        intro e he
        have hs := hsat1' (e.mapWires (swapIdx i u)) (List.mem_map.mpr ⟨e, he, rfl⟩)
        rw [← hsw_back.1, ← hsw_back.2] at hs
        exact (hsat_swap e x1 w1 he hx1_len hw1_len).mp hs
      have hu1 := hu_form x1 w1 hx1_len hw1_len hw1_sat
      have hwu1 : OracleCircuit.lookup w1 (u - C.varCount) = OracleCircuit.lookup x' i := by
        dsimp only [w1]; rw [hset_lookup w1' _ _ _ (by omega) (by omega)]; simp only [↓reduceIte]
      rw [hwu1] at hu1
      dsimp only [x1, setBitAt] at hu1
      rw [hdot_split (dropBit x' i) _ hdb_x'] at hu1
      have hbx1 : OracleCircuit.lookup w1' (u - C.varCount) = bx := by
        dsimp only [bx]
        revert hu1
        cases dotMod2 (dropBit mask i) (dropBit x' i) <;>
          cases OracleCircuit.lookup w1' (u - C.varCount) <;>
          cases OracleCircuit.lookup x' i <;> cases c₀ <;> decide
      have hx1_eq : x1 = x := by dsimp only [x1, setBitAt, x]; rw [hbx1]
      have hw1_eq : w1 = w := hwuniq w1 ⟨hw1_len, hx1_eq ▸ hw1_sat⟩
      rw [← hsw_back.2, hw1_eq, hx1_eq]
  have hcomp' : C'.Computes (fun x' =>
      f (insertBit (dropBit x' i) i
        (xor (dotMod2 (dropBit mask i) (dropBit x' i)) (xor (OracleCircuit.lookup x' i) c₀)))) := by
    refine ⟨⟨hwf', hlin'⟩, fun x' hx' w' hw' hsat' => ?_⟩
    have hx'' : x'.length = C.varCount := hx'
    have hw'' : w'.length = C.linCount := hw'
    have hdb_x' : (dropBit x' i).length = C.varCount - 1 := by rw [dropBit_length (by omega), hx'']
    let bx := xor (dotMod2 (dropBit mask i) (dropBit x' i)) (xor (OracleCircuit.lookup x' i) c₀)
    let x := insertBit (dropBit x' i) i bx
    have hx_len : x.length = C.varCount := insertBit_length hdb_x' hi
    obtain ⟨w, ⟨hw, hwsat⟩, _⟩ := hlin x hx_len
    have hwu_val : OracleCircuit.lookup w (u - C.varCount) = OracleCircuit.lookup x' i := by
      rw [hu_form x w hx_len hw hwsat]
      dsimp only [x]; rw [hdot_split (dropBit x' i) bx hdb_x']
      dsimp only [bx]
      cases dotMod2 (dropBit mask i) (dropBit x' i) <;>
        cases OracleCircuit.lookup x' i <;> cases c₀ <;> decide
    have hx_sw : setBitAt x i (OracleCircuit.lookup w (u - C.varCount)) = x' := by
      rw [hwu_val]; dsimp only [x]; rw [hset_idem x' i _ _ (by omega)]; exact hset_self x' i (by omega)
    have hw'_eq : w' = setBitAt w (u - C.varCount) (OracleCircuit.lookup x i) := by
      have hspec := (hlin' x' hx').choose_spec
      have h1 := hspec.2 w' ⟨hw', hsat'⟩
      have h2 := hspec.2 (setBitAt w (u - C.varCount) (OracleCircuit.lookup x i))
        ⟨(hset_len w _ _ (by omega)).trans hw, fun e' he' => by
          rcases List.mem_map.mp he' with ⟨e, he_in, rfl⟩
          rw [← hx_sw]; exact (hsat_swap e x w he_in hx_len hw).mpr (hwsat e he_in)⟩
      exact h1.trans h2.symm
    have hev_sw : ∀ (gs : List B2Gate) (vs vs' : Word),
        vs.length = vs'.length → C.varCount + C.linCount ≤ vs.length →
        (∀ z < vs.length, OracleCircuit.lookup vs' (swapIdx i u z) = OracleCircuit.lookup vs z) →
        (∀ t (ht : t < gs.length), (gs[t]'ht).lhs < vs.length + t ∧ (gs[t]'ht).rhs < vs.length + t) →
        ∀ z < vs.length + gs.length,
          OracleCircuit.lookup (evalB2Gates (gs.map fun g =>
            { op := g.op, lhs := swapIdx i u g.lhs, rhs := swapIdx i u g.rhs }) vs') (swapIdx i u z) =
          OracleCircuit.lookup (evalB2Gates gs vs) z := by
      intro gs; induction gs with
      | nil => intro vs vs' _ _ hlu _ z hz; exact hlu z hz
      | cons g rest ih =>
          intro vs vs' hlen_v hB hlu hwf_g z hz
          simp only [List.map_cons, evalB2Gates]
          have hg0 := hwf_g 0 (Nat.zero_lt_succ _)
          simp only [List.getElem_cons_zero, Nat.add_zero] at hg0
          rw [hlu g.lhs hg0.1, hlu g.rhs hg0.2]
          set v := g.op.eval (OracleCircuit.lookup vs g.lhs) (OracleCircuit.lookup vs g.rhs)
          refine ih (vs ++ [v]) (vs' ++ [v]) (by simp [hlen_v]) (by simp; omega)
            (fun w hw_l => ?_) (fun t ht => ?_) z (by simp only [List.length_cons, List.length_append] at hz ⊢; omega)
          · simp only [List.length_append, List.length_singleton] at hw_l
            by_cases hlt : w < vs.length
            · have hsw_lt := hswap_lt hB hlt
              rw [lookup_append_left_lt (by omega), lookup_append_left_lt hlt, hlu w hlt]
            · have heq : w = vs.length := by omega
              subst heq
              have hsw_fix : swapIdx i u vs.length = vs.length := by
                dsimp only [swapIdx]
                have h1 : vs.length ≠ i := by omega
                have h2 : vs.length ≠ u := by omega
                simp only [h1, h2, ↓reduceIte]
              rw [hsw_fix, lookup_append_singleton_eq hlen_v.symm, lookup_append_singleton_eq rfl]
          · have h := hwf_g (t + 1) (Nat.succ_lt_succ ht)
            simp only [List.getElem_cons_succ, List.length_append, List.length_singleton] at h ⊢
            exact ⟨by omega, by omega⟩
    have hxw_l : (x ++ w).length = C.varCount + C.linCount := by rw [List.length_append, hx_len, hw]
    have hxw'_l : (x' ++ w').length = C.varCount + C.linCount := by rw [List.length_append, hx'', hw'']
    have hlu0 : ∀ z < (x ++ w).length,
        OracleCircuit.lookup (x' ++ w') (swapIdx i u z) = OracleCircuit.lookup (x ++ w) z := by
      intro z hz; rw [← hx_sw, hw'_eq]; exact hswap_lookup x w z hx_len hw (hxw_l ▸ hz)
    have hall := hev_sw C.nlGates (x ++ w) (x' ++ w') (hxw_l.trans hxw'_l.symm) (by omega) hlu0
      (fun j hj => by rw [hxw_l]; exact hnlwf j hj)
    dsimp only [C', LPCircuit.swapInputAndLin]
    cases ho : C.out with
    | const b =>
        have h1 := heval x hx_len w hw hwsat; rw [ho] at h1; exact h1
    | wire z neg =>
        rw [ho] at hout; simp only [B2Out.valid, decide_eq_true_eq] at hout
        dsimp only [B2Out.eval]
        rw [hall z (by omega)]
        have h1 := heval x hx_len w hw hwsat; rw [ho] at h1; exact h1
  have hlin_u : C.varLinUses u ≤ C'.varLinUses i := by
    dsimp only [LPCircuit.varLinUses, C', LPCircuit.swapInputAndLin]
    have hinj : ∀ a b, swapIdx i u a = swapIdx i u b → a = b := fun a b h => by
      have := congrArg (swapIdx i u) h; rw [swapIdx_invol, swapIdx_invol] at this; exact this
    have hmem_map : ∀ (e : LinEq), e.wires.Nodup → u ∈ e.wires →
        i ∈ (e.mapWires (swapIdx i u)).wires := by
      intro e hnd hu_m
      have hnd_m : (e.wires.map (swapIdx i u)).Nodup :=
        List.Nodup.map hinj hnd
      have hcan : cancelWireDups (e.wires.map (swapIdx i u)) = e.wires.map (swapIdx i u) := by
        have haux : ∀ l : List Nat, l.Nodup → cancelWireDups l = l := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons a as ih =>
              intro hnd_l
              rcases List.nodup_cons.mp hnd_l with ⟨ha, hnd_as⟩
              dsimp only [cancelWireDups]
              rw [ih hnd_as]; simp only [ha, ↓reduceIte]
        exact haux _ hnd_m
      dsimp only [LinEq.mapWires]
      rw [hcan]
      refine List.mem_map.mpr ⟨u, hu_m, ?_⟩
      dsimp only [swapIdx]
      have hne : u ≠ i := by omega
      simp only [hne, ↓reduceIte]
    have haux : ∀ es : List LinEq, (∀ e ∈ es, e.wires.Nodup) →
        (es.filter fun e => decide (u ∈ e.wires)).length ≤
        ((es.map fun e => e.mapWires (swapIdx i u)).filter fun e => decide (i ∈ e.wires)).length := by
      intro es; induction es with
      | nil => intro _; exact Nat.le_refl 0
      | cons e es ih =>
          intro hnds
          simp only [List.map_cons, List.filter_cons]
          have hrec := ih (fun x hx => hnds x (List.mem_cons_of_mem e hx))
          by_cases hum : u ∈ e.wires
          · have him := hmem_map e (hnds e List.mem_cons_self) hum
            simp only [decide_eq_true hum, decide_eq_true him, ↓reduceIte, List.length_cons]; omega
          · simp only [decide_eq_false hum, Bool.false_eq_true, ↓reduceIte]
            split
            · simp only [List.length_cons]; omega
            · exact hrec
    exact haux C.linEqs (fun e he => (heqs e he).2.1)
  refine ⟨rfl, rfl, ?_, by simp only [C', LPCircuit.swapInputAndLin, List.length_map], hcomp', hlin_u⟩
  simp only [C', LPCircuit.swapInputAndLin, LPCircuit.size, List.length_map]

/-! ## Section 3: `moveTopXorToLin` Active-Input Invariance -/

/-- Moving a top `XOR`/`XNOR` gate into `linEqs` never increases `activeInputs`. -/
theorem LPCircuit.moveTopXorToLin_activeInputs_le {C : LPCircuit}
    {g₀ : B2Gate} {rest : List B2Gate}
    (hnl : C.nlGates = g₀ :: rest) (hxor : g₀.op.isLinearXor = true) :
    (C.moveTopXorToLin g₀ rest).activeInputs ≤ C.activeInputs := by
  have hdeps : b2OpDependsLeft g₀.op = true ∧ b2OpDependsRight g₀.op = true := by
    have aux : ∀ op : B2Op, op.isLinearXor = true →
        b2OpDependsLeft op = true ∧ b2OpDependsRight op = true := by
      intro op; rcases op with ⟨a, b, c, d⟩
      dsimp only [B2Op.isLinearXor, b2OpDependsLeft, b2OpDependsRight]
      cases a <;> cases b <;> cases c <;> cases d <;> decide
    exact aux g₀.op hxor
  refine activeInputs_le_of_subset rfl fun i hi hpos => ?_
  dsimp only [LPCircuit.varTotalUses, LPCircuit.varGateDeg] at hpos ⊢
  by_cases hlin_p : 0 < (C.moveTopXorToLin g₀ rest).varLinUses i
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hlin_p)
    rcases List.mem_filter.mp he with ⟨he_m, hi_in⟩
    dsimp only [LPCircuit.moveTopXorToLin] at he_m
    rcases List.mem_append.mp he_m with he_orig | he_new
    · have hp := varLinUses_pos_of_mem he_orig (of_decide_eq_true hi_in); omega
    · rcases List.mem_singleton.mp he_new with rfl
      have hi_mem := cancelWireDups_subset (of_decide_eq_true hi_in)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_mem
      rcases hi_mem with h1 | h2 | h3
      · omega
      · have hrd : gateReadsWire g₀ i = true := by
          dsimp only [gateReadsWire]; simp only [hdeps.1, h2, decide_true, Bool.and_true, Bool.true_or]
        have hp := varNlUses_pos_of_mem (hnl ▸ List.mem_cons_self) hrd; omega
      · have hrd : gateReadsWire g₀ i = true := by
          dsimp only [gateReadsWire]; simp only [hdeps.2, h3, decide_true, Bool.and_true, Bool.or_true]
        have hp := varNlUses_pos_of_mem (hnl ▸ List.mem_cons_self) hrd; omega
  · by_cases hnl_p : 0 < (C.moveTopXorToLin g₀ rest).varNlUses i
    · obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hnl_p)
      rcases List.mem_filter.mp hg with ⟨hg_m, hi_rd⟩
      dsimp only [LPCircuit.moveTopXorToLin] at hg_m
      have hp := varNlUses_pos_of_mem (hnl ▸ List.mem_cons_of_mem g₀ hg_m) hi_rd; omega
    · have ho : (C.moveTopXorToLin g₀ rest).outUses i = C.outUses i := rfl
      omega

end PNP.FGHK16
