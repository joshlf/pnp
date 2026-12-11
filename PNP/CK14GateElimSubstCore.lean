/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NearMaxCircuitAndLinearBounds

/-!
# Chen–Kabanets (2014) Gate-Elimination Circuit Simplification & Rule (5) XOR Normalization

Zero-Mathlib foundation module formalizing Rules (1)–(4) (`Lemma 2.1`) and **`[CK14-E1]`**
Rule (5) pure-`⊕` cone normalization from Ruiwen Chen and Valentine Kabanets, *Correlation
Bounds and `#SAT` Algorithms for Small Linear-Size Circuits* (ECCC Report No. 184, 2014,
`https://eccc.weizmann.ac.il/report/2014/184/`; COCOON 2015, LNCS pp. 211–222,
`https://doi.org/10.1007/978-3-319-21398-9_17`; *Theoretical Computer Science* 654, pp. 2–10,
2016, `https://doi.org/10.1016/j.tcs.2016.05.005`):

1. **Active Variables & Potential `μ(C) = s(C) + N(C)` (`Section 1`):**
   - Defines `opReadsLeft`, `opReadsRight`, `trueWireUses`, `activeVars`, `activeVarCount`,
     and `mu C = C.size + activeVarCount C` over `PNP.NearMaxCircuitAndLinearBounds.B2Circuit`.
   - Proves exact `U_2` closure under Rule (4) triangle composition over all `16 × 16` `B2Op`
     operations and characterizes `opBadVal` / `opGoodVal` (`1` vs `3` satisfying pairs).
2. **Simplification Rules (1)–(4) (`Lemma 2.1`) & `[CK14-E1]` Rule (5) (`Section 2`):**
   - Implements Rule (4) `(x, u, v)` triangle elimination (`rule4Step`, `simplifyRules14`)
     preserving `B2Circuit.eval`, `WellFormed`, and `IsU2`, and never increasing `size` or `mu`.
   - Implements **`[CK14-E1]`** Rule (5) linear-`⊕` tree normalization (`xorCone?`,
     `normalizeXorStep`, `simplifyCK14`) ensuring every pure-`⊕` cone `T_u` before the first
     fanout-`≥2` `⊕`-gate or `∧`-gate has support `|I| ≥ 2` and minimal size `|T_u| = |I| - 1`,
     along with a kernel-checked `decide` counterexample (`ck14_e1_rule14_cancellation_witness`)
     where Rules (1)–(4) alone fail to simplify a constant `⊕`-DAG (`|I| = 0`).
-/

set_option autoImplicit false

namespace PNP.CK14GateElimSubstCore

open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Active Variables, Potential `μ(C) = s(C) + N(C)`, & `B2Op` Structure -/

section PotentialAndOps

/-- True left-pin sensitivity: `op` actually depends on its left input (`!op.dependsOnlyRight`). -/
def opReadsLeft (op : B2Op) : Bool :=
  !op.dependsOnlyRight

/-- True right-pin sensitivity: `op` actually depends on its right input (`!op.dependsOnlyLeft`). -/
def opReadsRight (op : B2Op) : Bool :=
  !op.dependsOnlyLeft

/-- Non-degenerate `B2Op` operations read both left and right input pins. -/
theorem opReadsLR_of_not_deg {op : B2Op} (hnd : op.isDegenerate = false) :
    opReadsLeft op = true ∧ opReadsRight op = true := by
  dsimp only [opReadsLeft, opReadsRight]
  dsimp only [B2Op.isDegenerate] at hnd
  cases hl : op.dependsOnlyLeft <;> cases hr : op.dependsOnlyRight <;> simp [hl, hr] at hnd ⊢

private theorem opReadsLR_flipLeft (op : B2Op) :
    opReadsLeft op.flipLeft = opReadsLeft op ∧ opReadsRight op.flipLeft = opReadsRight op := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem opReadsLR_flipRight (op : B2Op) :
    opReadsLeft op.flipRight = opReadsLeft op ∧ opReadsRight op.flipRight = opReadsRight op := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Fixing the left input pin eliminates left sensitivity and preserves right non-sensitivity. -/
theorem opReadsLR_fixLeft (op : B2Op) (b : Bool) :
    opReadsLeft (op.fixLeft b) = false ∧
    (opReadsRight (op.fixLeft b) = true → opReadsRight op = true) := by
  rcases op with ⟨a, b0, c, d⟩
  cases a <;> cases b0 <;> cases c <;> cases d <;> cases b <;> decide

/-- Fixing the right input pin eliminates right sensitivity and preserves left non-sensitivity. -/
theorem opReadsLR_fixRight (op : B2Op) (b : Bool) :
    opReadsRight (op.fixRight b) = false ∧
    (opReadsLeft (op.fixRight b) = true → opReadsLeft op = true) := by
  rcases op with ⟨a, b0, c, d⟩
  cases a <;> cases b0 <;> cases c <;> cases d <;> cases b <;> decide

/-- Constant `B2Op.constOp b` operations read neither input pin. -/
theorem opReadsLR_constOp (b : Bool) :
    opReadsLeft (B2Op.constOp b) = false ∧ opReadsRight (B2Op.constOp b) = false := by
  cases b <;> decide

private theorem toOut_wire_reads {g : B2Gate} {w : Nat} {neg : Bool}
    (hd : g.op.isDegenerate = true) (hto : g.toOut = .wire w neg) :
    (w = g.lhs ∧ opReadsLeft g.op = true) ∨ (w = g.rhs ∧ opReadsRight g.op = true) := by
  dsimp only [B2Gate.toOut, B2Op.isDegenerate, B2Op.isConst, B2Op.dependsOnlyLeft,
    B2Op.dependsOnlyRight, opReadsLeft, opReadsRight] at hd hto ⊢
  rcases g with ⟨⟨a, b, c, d⟩, l, r⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem diagOp_toOut_wire {op : B2Op} {l r w : Nat} {neg : Bool}
    (hto : (B2Gate.mk op.diagOp l r).toOut = .wire w neg) : w = l := by
  dsimp only [B2Gate.toOut, B2Op.diagOp, B2Op.isConst, B2Op.dependsOnlyLeft,
    B2Op.dependsOnlyRight] at hto
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Sensitivity-filtered wire use count: counts every gate input pin that the gate operation
actually depends on (`opReadsLeft` on `lhs`, `opReadsRight` on `rhs`), plus `C.out`.
Coincides with `wireUses C w` on every `Reduced` circuit, while remaining invariant under
dummy `0` pins inside degenerate gates created by `removeGate` / `restrictVar`. -/
def trueWireUses (C : B2Circuit) (w : Nat) : Nat :=
  (C.gates.map fun g =>
    (if opReadsLeft g.op && g.lhs == w then 1 else 0) +
    (if opReadsRight g.op && g.rhs == w then 1 else 0)).sum +
  match C.out with
  | .const _ => 0
  | .wire idx _ => if idx = w then 1 else 0

/-- On any `Reduced` circuit, `trueWireUses C w = wireUses C w`. -/
theorem trueWireUses_eq_wireUses {C : B2Circuit} (hred : C.Reduced) (w : Nat) :
    trueWireUses C w = wireUses C w := by
  dsimp only [trueWireUses, wireUses]
  congr 1
  have hlen : ∀ (gs : List B2Gate), (∀ g ∈ gs, g.op.isDegenerate = false) →
      (gs.map fun g =>
        (if opReadsLeft g.op && g.lhs == w then 1 else 0) +
        (if opReadsRight g.op && g.rhs == w then 1 else 0)).sum =
      (gs.map fun g => (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)).sum := by
    intro gs hnd
    induction gs with
    | nil => rfl
    | cons g gs ih =>
        have hg := opReadsLR_of_not_deg (hnd g List.mem_cons_self)
        simp only [List.map_cons, List.sum_cons, hg.1, hg.2, Bool.true_and, beq_iff_eq]
        rw [ih fun g' hg' => hnd g' (List.mem_cons_of_mem _ hg')]
  exact hlen C.gates fun g hg => by
    rcases List.mem_iff_getElem.mp hg with ⟨j, hj, rfl⟩
    exact (hred j hj).1

/-- Any sensitive gate pin reading wire `w` witnesses `0 < trueWireUses C w`. -/
theorem trueWireUses_pos_of_gate {C : B2Circuit} {g : B2Gate} (hg : g ∈ C.gates) {w : Nat}
    (hor : (opReadsLeft g.op = true ∧ g.lhs = w) ∨ (opReadsRight g.op = true ∧ g.rhs = w)) :
    0 < trueWireUses C w := by
  have hle : (if opReadsLeft g.op && g.lhs == w then 1 else 0) +
      (if opReadsRight g.op && g.rhs == w then 1 else 0) ≤
      (C.gates.map fun g0 =>
        (if opReadsLeft g0.op && g0.lhs == w then 1 else 0) +
        (if opReadsRight g0.op && g0.rhs == w then 1 else 0)).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨g, hg, rfl⟩)
  dsimp only [trueWireUses]
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [h1, h2, beq_self_eq_true, Bool.true_and, ↓reduceIte] at hle <;> omega

/-- List of active input variable indices `i < C.varCount` with `0 < trueWireUses C i`. -/
def activeVars (C : B2Circuit) : List Nat :=
  (List.range C.varCount).filter (fun i => decide (0 < trueWireUses C i))

/-- Number of active inputs `N(C)` that circuit `C` depends on. -/
def activeVarCount (C : B2Circuit) : Nat :=
  (activeVars C).length

/-- Chen–Kabanets circuit potential `μ(C) = s(C) + N(C)`. -/
def mu (C : B2Circuit) : Nat :=
  C.size + activeVarCount C

/-- Active variable count never exceeds `C.varCount`. -/
theorem activeVarCount_le_varCount (C : B2Circuit) : activeVarCount C ≤ C.varCount := by
  dsimp only [activeVarCount, activeVars]
  exact (List.length_filter_le _ _).trans (by rw [List.length_range])

/-- A constant gate-free circuit has potential `μ(C) = 0`. -/
theorem mu_const {C : B2Circuit} (hg : C.gates = []) {b : Bool} (ho : C.out = .const b) : mu C = 0 := by
  have h0 : ∀ i, trueWireUses C i = 0 := fun i => by dsimp only [trueWireUses]; rw [hg, ho]; rfl
  have hf : activeVars C = [] := by
    dsimp only [activeVars]; rw [List.filter_eq_nil_iff]; intro i _; simp [h0 i]
  dsimp only [mu, B2Circuit.size, activeVarCount]; rw [hg, hf]; rfl

/-- A single-literal gate-free circuit (`C.gates = []`, `C.out = .wire i neg`, `i < C.varCount`)
has potential `μ(C) = 1`. -/
theorem mu_literal {C : B2Circuit} (hg : C.gates = []) {i : Nat} {neg : Bool}
    (ho : C.out = .wire i neg) (hi : i < C.varCount) : mu C = 1 := by
  have hwu : ∀ k, trueWireUses C k = if k = i then 1 else 0 := fun k => by
    dsimp only [trueWireUses]; rw [hg, ho]; simp only [List.map_nil, List.sum_nil, Nat.zero_add]
    by_cases hk : i = k <;> simp [hk, Ne.symm]
  have hf : activeVars C = [i] := by
    dsimp only [activeVars]
    have hcongr : (List.range C.varCount).filter (fun k => decide (0 < trueWireUses C k)) =
        (List.range C.varCount).filter (fun k => decide (k = i)) :=
      List.filter_congr fun k _ => by rw [hwu k]; by_cases hk : k = i <;> simp [hk]
    rw [hcongr]
    have h1 : ∀ (m : Nat), i < m → (List.range m).filter (fun k => decide (k = i)) = [i] := by
      intro m hm; induction m with
      | zero => omega
      | succ m ih =>
          rw [List.range_succ, List.filter_append, List.filter_singleton]
          by_cases him : i < m
          · rw [ih him, show decide (m = i) = false from decide_eq_false (by omega)]; rfl
          · have heq : m = i := by omega
            subst heq
            rw [List.filter_eq_nil_iff.mpr fun k hk => by simp [Nat.ne_of_lt (List.mem_range.mp hk)]]; simp
    exact h1 C.varCount hi
  dsimp only [mu, B2Circuit.size, activeVarCount]; rw [hg, hf]; rfl

/-- Sum of a mapped `Nat` list vanishes when every element maps to `0`. -/
theorem sum_map_eq_zero_of_all {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem x hy)]

/-- If `C` is `WellFormed` and `C.gates ≠ []` and `C.Reduced`, then `C.out` must wire to the last
gate `C.varCount + C.gates.length - 1`. -/
theorem out_eq_lastGate_of_reduced {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    (hne : 0 < C.gates.length) : ∃ neg, C.out = .wire (C.varCount + (C.gates.length - 1)) neg := by
  let last := C.gates.length - 1; have hlast : last < C.gates.length := Nat.sub_lt hne Nat.one_pos
  have hwu := (hred last hlast).2.2
  have hsum0 : (C.gates.map fun g =>
      (if g.lhs = C.varCount + last then 1 else 0) +
      (if g.rhs = C.varCount + last then 1 else 0)).sum = 0 :=
    sum_map_eq_zero_of_all C.gates _ fun g hg => by
      rcases List.mem_iff_getElem.mp hg with ⟨k, hk, rfl⟩
      have hgk := hwf.2 ⟨k, hk⟩; dsimp only at hgk; have hk_le : k ≤ last := Nat.le_pred_of_lt hk
      simp [show (C.gates[k]'hk).lhs ≠ C.varCount + last by omega,
        show (C.gates[k]'hk).rhs ≠ C.varCount + last by omega]
  dsimp only [wireUses] at hwu; rw [hsum0, Nat.zero_add] at hwu
  cases ho : C.out with
  | const _ => rw [ho] at hwu; simp at hwu
  | wire idx neg => rw [ho] at hwu; by_cases heq : idx = C.varCount + last
                    · exact ⟨neg, by rw [heq]⟩
                    · simp [heq] at hwu

/-- For any `WellFormed` `Reduced` circuit `C` with `1 ≤ C.gates.length`, at least `2` inputs are
active (`2 ≤ activeVarCount C`) and therefore `3 ≤ mu C`. -/
theorem three_le_mu_of_reduced_nonempty {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    (hne : 0 < C.gates.length) : 2 ≤ activeVarCount C ∧ 3 ≤ mu C := by
  let g₀ := C.gates[0]'hne; have hg₀ := hwf.2 ⟨0, hne⟩; dsimp only at hg₀
  have hl : g₀.lhs < C.varCount := by simpa [Nat.add_zero] using hg₀.1
  have hr : g₀.rhs < C.varCount := by simpa [Nat.add_zero] using hg₀.2
  have hne_lr := (hred 0 hne).2.1
  have hwuL : 0 < trueWireUses C g₀.lhs := by
    have hLR := opReadsLR_of_not_deg (hred 0 hne).1
    exact trueWireUses_pos_of_gate (List.getElem_mem hne) (Or.inl ⟨hLR.1, rfl⟩)
  have hwuR : 0 < trueWireUses C g₀.rhs := by
    have hLR := opReadsLR_of_not_deg (hred 0 hne).1
    exact trueWireUses_pos_of_gate (List.getElem_mem hne) (Or.inr ⟨hLR.2, rfl⟩)
  have hmemL : g₀.lhs ∈ activeVars C := List.mem_filter.mpr ⟨List.mem_range.mpr hl, decide_eq_true hwuL⟩
  have hmemR : g₀.rhs ∈ activeVars C := List.mem_filter.mpr ⟨List.mem_range.mpr hr, decide_eq_true hwuR⟩
  have h1 : ∀ {xs : List Nat} {a b : Nat}, a ∈ xs → b ∈ xs → a ≠ b → 2 ≤ xs.length := by
    intro xs a b ha hb hne; induction xs with
    | nil => cases ha
    | cons _ _ ih => rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
                     · exact absurd rfl hne
                     · have := List.length_pos_of_mem hb'; simp only [List.length_cons]; omega
                     · have := List.length_pos_of_mem ha'; simp only [List.length_cons]; omega
                     · have := ih ha' hb'; simp only [List.length_cons]; omega
  have hcard : 2 ≤ activeVarCount C := h1 hmemL hmemR hne_lr
  exact ⟨hcard, by dsimp only [mu, B2Circuit.size]; omega⟩

/-- Rule (4) binary composition `fun x w => vOp.eval x (uOp.eval x w)`. -/
def rule4LR (vOp uOp : B2Op) : B2Op :=
  ⟨vOp.eval false (uOp.eval false false),
   vOp.eval false (uOp.eval false true),
   vOp.eval true (uOp.eval true false),
   vOp.eval true (uOp.eval true true)⟩

/-- Rule (4) binary composition `fun x w => vOp.eval x (uOp.eval w x)`. -/
def rule4LRSwapped (vOp uOp : B2Op) : B2Op :=
  ⟨vOp.eval false (uOp.eval false false),
   vOp.eval false (uOp.eval true false),
   vOp.eval true (uOp.eval false true),
   vOp.eval true (uOp.eval true true)⟩

/-- Rule (4) binary composition `fun x w => vOp.eval (uOp.eval x w) x`. -/
def rule4RL (vOp uOp : B2Op) : B2Op :=
  ⟨vOp.eval (uOp.eval false false) false,
   vOp.eval (uOp.eval false true) false,
   vOp.eval (uOp.eval true false) true,
   vOp.eval (uOp.eval true true) true⟩

/-- Rule (4) binary composition `fun x w => vOp.eval (uOp.eval w x) x`. -/
def rule4RLSwapped (vOp uOp : B2Op) : B2Op :=
  ⟨vOp.eval (uOp.eval false false) false,
   vOp.eval (uOp.eval true false) false,
   vOp.eval (uOp.eval false true) true,
   vOp.eval (uOp.eval true true) true⟩

/-- Evaluation of `rule4LR`. -/
@[simp] theorem eval_rule4LR (vOp uOp : B2Op) (x w : Bool) :
    (rule4LR vOp uOp).eval x w = vOp.eval x (uOp.eval x w) := by
  cases x <;> cases w <;> rfl

/-- Evaluation of `rule4LRSwapped`. -/
@[simp] theorem eval_rule4LRSwapped (vOp uOp : B2Op) (x w : Bool) :
    (rule4LRSwapped vOp uOp).eval x w = vOp.eval x (uOp.eval w x) := by
  cases x <;> cases w <;> rfl

/-- Evaluation of `rule4RL`. -/
@[simp] theorem eval_rule4RL (vOp uOp : B2Op) (x w : Bool) :
    (rule4RL vOp uOp).eval x w = vOp.eval (uOp.eval x w) x := by
  cases x <;> cases w <;> rfl

/-- Evaluation of `rule4RLSwapped`. -/
@[simp] theorem eval_rule4RLSwapped (vOp uOp : B2Op) (x w : Bool) :
    (rule4RLSwapped vOp uOp).eval x w = vOp.eval (uOp.eval w x) x := by
  cases x <;> cases w <;> rfl

/-- **Exhaustive `U_2` Rule (4) Closure:**
for every `vOp, uOp ∈ U_2`, all four Rule (4) wire-collapse compositions remain in `U_2`. -/
theorem u2_closed_under_rule4 :
    ∀ vOp ∈ allB2Ops, ∀ uOp ∈ allB2Ops,
      vOp.isU2 = true → uOp.isU2 = true →
        (rule4LR vOp uOp).isU2 = true ∧
        (rule4LRSwapped vOp uOp).isU2 = true ∧
        (rule4RL vOp uOp).isU2 = true ∧
        (rule4RLSwapped vOp uOp).isU2 = true := by
  decide

/-- Pointwise `U_2` Rule (4) closure for arbitrary `vOp, uOp : B2Op`. -/
theorem rule4_isU2 {vOp uOp : B2Op} (hv : vOp.isU2 = true) (hu : uOp.isU2 = true) :
    (rule4LR vOp uOp).isU2 = true ∧
    (rule4LRSwapped vOp uOp).isU2 = true ∧
    (rule4RL vOp uOp).isU2 = true ∧
    (rule4RLSwapped vOp uOp).isU2 = true :=
  u2_closed_under_rule4 vOp (mem_allB2Ops vOp) uOp (mem_allB2Ops uOp) hv hu

/-- Every degenerate `B2Op` belongs to `U_2`. -/
theorem isU2_of_isDegenerate {op : B2Op} (hd : op.isDegenerate = true) : op.isU2 = true := by
  rcases op with ⟨a, b, c, d⟩
  revert hd
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- For any `AND`-type operation `op`, the unique output value with `1` preimage (`opBadVal`). -/
def opBadVal (op : B2Op) : Bool :=
  !(op.f00 == op.f01 && op.f00 == op.f10 && op.f00 == op.f11) &&
  if (if op.f00 then 1 else 0) + (if op.f01 then 1 else 0) +
     (if op.f10 then 1 else 0) + (if op.f11 then 1 else 0) == 1 then true else false

/-- For any `AND`-type operation `op`, the output value with `3` preimages
(`opGoodVal = !opBadVal`). -/
def opGoodVal (op : B2Op) : Bool :=
  !(opBadVal op)

/-- Exact preimage counts for every `AND`-type operation: `1` pair gives `opBadVal` and `3` pairs
give `opGoodVal`. -/
theorem andType_preimage_counts {op : B2Op} (h : op.isAndType = true) :
    ([(false, false), (false, true), (true, false), (true, true)].filter
      fun p => op.eval p.1 p.2 == opBadVal op).length = 1 ∧
    ([(false, false), (false, true), (true, false), (true, true)].filter
      fun p => op.eval p.1 p.2 == opGoodVal op).length = 3 := by
  rcases op with ⟨a, b, c, d⟩
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Explicit good-pair split for any `AND`-type operation: fixing `x` to `op.andFixLeftVal` forces
`op.eval x y = opGoodVal op` for both `y ∈ {false, true}`, while fixing `x` to
`!op.andFixLeftVal` forces `op.eval x y = opGoodVal op` iff `y = op.andFixRightVal`. -/
theorem andType_branch_split {op : B2Op} (h : op.isAndType = true) :
    (∀ y : Bool, op.eval op.andFixLeftVal y = opGoodVal op) ∧
    (op.eval (!op.andFixLeftVal) op.andFixRightVal = opGoodVal op) ∧
    (op.eval (!op.andFixLeftVal) (!op.andFixRightVal) = opBadVal op) := by
  rcases op with ⟨a, b, c, d⟩
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end PotentialAndOps

/-! ## Section 2: Simplification Rules (1)–(4) (`Lemma 2.1`) & `[CK14-E1]` Rule (5) -/

section SimplificationRules

/-- Total sum of gate input wire indices (`∑ (g.lhs + g.rhs)`), strictly decreased by Rule (4)
rewiring. -/
def wireIndexSum (C : B2Circuit) : Nat :=
  (C.gates.map fun g => g.lhs + g.rhs).sum

/-- Helper matching a Rule (4) triangle along one input pin (`pinU` = `u`, `pinX` = `x`) of `g_v`. -/
def rule4MatchSide? (C : B2Circuit) (j_v : Nat) (g_v : B2Gate) (pinU pinX : Nat)
    (mkLR mkSwapped : B2Op → B2Op → B2Op) : Option B2Gate :=
  if !g_v.op.isDegenerate && C.varCount ≤ pinU then
    let j_u := pinU - C.varCount
    if j_u < j_v then
      match C.gates[j_u]? with
      | none => none
      | some g_u =>
          if !g_u.op.isDegenerate then
            if g_u.lhs = pinX then some ⟨mkLR g_v.op g_u.op, pinX, g_u.rhs⟩
            else if g_u.rhs = pinX then some ⟨mkSwapped g_v.op g_u.op, pinX, g_u.lhs⟩
            else none
          else none
    else none
  else none

/-- Predicate testing if gate `j_v` forms a Rule (4) triangle with earlier gate `j_u < j_v` and
shared wire `x` (`x → u, x → v, u → v`), returning the replacement `B2Gate` for `j_v` if so. -/
def rule4Match? (C : B2Circuit) (j_v : Nat) : Option B2Gate :=
  match C.gates[j_v]? with
  | none => none
  | some g_v =>
      match rule4MatchSide? C j_v g_v g_v.rhs g_v.lhs rule4LR rule4LRSwapped with
      | some g' => some g'
      | none => rule4MatchSide? C j_v g_v g_v.lhs g_v.rhs rule4RL rule4RLSwapped

/-- Replace gate at index `j_v` in `C.gates` with `g'`. -/
def replaceGate (C : B2Circuit) (j_v : Nat) (g' : B2Gate) : B2Circuit :=
  ⟨C.varCount, C.gates.set j_v g', C.out⟩

/-- One Rule (4) triangle-elimination step: find the first gate `j_v` with `rule4Match? C j_v =
some g'` and replace it, preserving `eval`, `size`, `varCount`, `WellFormed`, and `IsU2`, and
strictly decreasing `wireIndexSum`. -/
def rule4Step (C : B2Circuit) : Option B2Circuit :=
  match (List.range C.gates.length).find? (fun j_v => (rule4Match? C j_v).isSome) with
  | none => none
  | some j_v => (rule4Match? C j_v).map (replaceGate C j_v)

private theorem wireIndexSum_set_lt {C : B2Circuit} {j_v : Nat} (hj : j_v < C.gates.length)
    {g' : B2Gate} (hlt : g'.lhs + g'.rhs < (C.gates[j_v]'hj).lhs + (C.gates[j_v]'hj).rhs) :
    wireIndexSum (replaceGate C j_v g') < wireIndexSum C := by
  dsimp only [wireIndexSum, replaceGate]
  have hmap : ((C.gates.set j_v g').map fun g => g.lhs + g.rhs) =
      (C.gates.map fun g => g.lhs + g.rhs).set j_v (g'.lhs + g'.rhs) := by
    rw [List.map_set]
  rw [hmap]
  clear hmap
  have hsum_set : ∀ (xs : List Nat) (k : Nat) (hk : k < xs.length) (v : Nat),
      v < xs[k]'hk → (xs.set k v).sum < xs.sum := by
    intro xs
    induction xs with
    | nil => intro k hk; cases hk
    | cons x xs ih =>
        intro k hk v hv
        cases k with
        | zero =>
            simp only [List.set_cons_zero, List.sum_cons]
            simp only [List.getElem_cons_zero] at hv
            omega
        | succ k' =>
            simp only [List.set_cons_succ, List.sum_cons]
            have hk' : k' < xs.length := by simpa using hk
            have hv' : v < xs[k']'hk' := by simpa using hv
            have := ih k' hk' v hv'
            omega
  exact hsum_set _ j_v (by rw [List.length_map]; exact hj) _ (by rw [List.getElem_map]; exact hlt)

private theorem evalB2Gates_wire_eq (gs : List B2Gate) (vals : Word) (n : Nat)
    (hn : vals.length = n)
    (_hwf : ∀ i (hi : i < gs.length), gs[i].lhs < n + i ∧ gs[i].rhs < n + i) :
    ∀ j (hj : j < gs.length),
      let r := evalB2Gates (gs.take j) vals
      let u := gs[j]'hj
      OracleCircuit.lookup (evalB2Gates gs vals) (n + j) =
        u.op.eval (OracleCircuit.lookup r u.lhs) (OracleCircuit.lookup r u.rhs) := by
  intro j hj
  dsimp only
  have hsp : gs = gs.take j ++ gs[j]'hj :: gs.drop (j + 1) := by
    have h1 := List.take_append_drop j gs
    rw [List.drop_eq_getElem_cons hj] at h1
    exact h1.symm
  conv_lhs => rw [hsp, evalB2Gates_append]
  dsimp only [evalB2Gates]
  have hlen : (evalB2Gates (gs.take j) vals).length = n + j := by
    rw [evalB2Gates_length, hn, List.length_take_of_le (Nat.le_of_lt hj)]
  have hlt : n + j < (evalB2Gates (gs.take j) vals ++
      [(gs[j]'hj).op.eval
        (OracleCircuit.lookup (evalB2Gates (gs.take j) vals) (gs[j]'hj).lhs)
        (OracleCircuit.lookup (evalB2Gates (gs.take j) vals) (gs[j]'hj).rhs)]).length := by
    rw [List.length_append, List.length_singleton, hlen]; omega
  rw [evalB2Gates_prefix (gs.drop (j + 1)) _ hlt, lookup_append_singleton_eq hlen]

private theorem rule4Match_spec {C : B2Circuit} (hwf : C.WellFormed) {j_v : Nat}
    (hj_v : j_v < C.gates.length) {g' : B2Gate} (hm : rule4Match? C j_v = some g') :
    g'.lhs < C.varCount + j_v ∧ g'.rhs < C.varCount + j_v ∧
    g'.lhs + g'.rhs < (C.gates[j_v]'hj_v).lhs + (C.gates[j_v]'hj_v).rhs ∧
    (C.IsU2 → g'.op.isU2 = true) ∧
    (∀ i < C.varCount, g'.lhs = i ∨ g'.rhs = i → 0 < trueWireUses C i) ∧
    (∀ z : Word, z.length = C.varCount →
      let vals := evalB2Gates (C.gates.take j_v) (padInput C.varCount z)
      g'.op.eval (OracleCircuit.lookup vals g'.lhs) (OracleCircuit.lookup vals g'.rhs) =
        (C.gates[j_v]'hj_v).op.eval
          (OracleCircuit.lookup vals (C.gates[j_v]'hj_v).lhs)
          (OracleCircuit.lookup vals (C.gates[j_v]'hj_v).rhs)) := by
  dsimp only [rule4Match?] at hm; rw [List.getElem?_eq_getElem hj_v] at hm; dsimp only at hm
  set g_v := C.gates[j_v]'hj_v; have hgv_wf := hwf.2 ⟨j_v, hj_v⟩; dsimp only at hgv_wf
  have hmem_v : g_v ∈ C.gates := List.getElem_mem hj_v
  have hwu_in : ∀ (g : B2Gate), g ∈ C.gates → ∀ w, g.op.isDegenerate = false →
      (g.lhs = w ∨ g.rhs = w) → 0 < trueWireUses C w := fun g hg w hnd hw =>
    let hLR := opReadsLR_of_not_deg hnd
    trueWireUses_pos_of_gate hg (hw.elim (fun h => Or.inl ⟨hLR.1, h⟩) (fun h => Or.inr ⟨hLR.2, h⟩))
  have hvals_gate : ∀ (z : Word), z.length = C.varCount → ∀ (j_u : Nat) (hju_lt : j_u < j_v),
      let vals := evalB2Gates (C.gates.take j_v) (padInput C.varCount z)
      let g_u := C.gates[j_u]'(Nat.lt_trans hju_lt hj_v)
      OracleCircuit.lookup vals (C.varCount + j_u) =
        g_u.op.eval (OracleCircuit.lookup vals g_u.lhs) (OracleCircuit.lookup vals g_u.rhs) := by
    intro z _ j_u hju_lt; let ts := C.gates.take j_v
    have htake : ts.length = j_v := List.length_take_of_le (Nat.le_of_lt hj_v)
    have hwf_take : ∀ i (hi : i < ts.length), ts[i].lhs < C.varCount + i ∧ ts[i].rhs < C.varCount + i :=
      fun i hi => by dsimp only [ts]; rw [List.getElem_take]; exact hwf.2 ⟨i, Nat.lt_trans (htake ▸ hi) hj_v⟩
    have hev := evalB2Gates_wire_eq ts (padInput C.varCount z) C.varCount (padInput_length C.varCount z)
      hwf_take j_u (htake.symm ▸ hju_lt)
    dsimp only [ts] at hev; rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hju_lt)] at hev
    simp only [List.getElem_take] at hev
    have hgu_wf := hwf.2 ⟨j_u, Nat.lt_trans hju_lt hj_v⟩; dsimp only at hgu_wf
    have hlen_ju : (evalB2Gates (C.gates.take j_u) (padInput C.varCount z)).length = C.varCount + j_u := by
      rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt (Nat.lt_trans hju_lt hj_v))]
    have htk2 : C.gates.take j_v = C.gates.take j_u ++ (C.gates.take j_v).drop j_u := by
      have := List.take_append_drop j_u (C.gates.take j_v)
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hju_lt)] at this; exact this.symm
    have hpre : ∀ w < C.varCount + j_u,
        OracleCircuit.lookup (evalB2Gates (C.gates.take j_v) (padInput C.varCount z)) w =
        OracleCircuit.lookup (evalB2Gates (C.gates.take j_u) (padInput C.varCount z)) w := fun w hw => by
      rw [htk2, evalB2Gates_append, evalB2Gates_prefix _ _ (by rw [hlen_ju]; exact hw)]
    dsimp only; rw [hev, hpre _ hgu_wf.1, hpre _ hgu_wf.2]
  have hside : ∀ (isRight : Bool) (pinU pinX : Nat) (mkLR mkSwapped : B2Op → B2Op → B2Op) (g1 : B2Gate),
      (if isRight then pinU = g_v.rhs ∧ pinX = g_v.lhs else pinU = g_v.lhs ∧ pinX = g_v.rhs) →
      (∀ vOp uOp x w, (mkLR vOp uOp).eval x w =
        if isRight then vOp.eval x (uOp.eval x w) else vOp.eval (uOp.eval x w) x) →
      (∀ vOp uOp x w, (mkSwapped vOp uOp).eval x w =
        if isRight then vOp.eval x (uOp.eval w x) else vOp.eval (uOp.eval w x) x) →
      (∀ vOp uOp, vOp.isU2 = true → uOp.isU2 = true →
        (mkLR vOp uOp).isU2 = true ∧ (mkSwapped vOp uOp).isU2 = true) →
      rule4MatchSide? C j_v g_v pinU pinX mkLR mkSwapped = some g1 →
      g1.lhs < C.varCount + j_v ∧ g1.rhs < C.varCount + j_v ∧ g1.lhs + g1.rhs < g_v.lhs + g_v.rhs ∧
      (C.IsU2 → g1.op.isU2 = true) ∧ (∀ i < C.varCount, g1.lhs = i ∨ g1.rhs = i → 0 < trueWireUses C i) ∧
      (∀ z : Word, z.length = C.varCount →
        let vals := evalB2Gates (C.gates.take j_v) (padInput C.varCount z)
        g1.op.eval (OracleCircuit.lookup vals g1.lhs) (OracleCircuit.lookup vals g1.rhs) =
          g_v.op.eval (OracleCircuit.lookup vals g_v.lhs) (OracleCircuit.lookup vals g_v.rhs)) := by
    intro isRight pinU pinX mkLR mkSwapped g1 hpin hLR hSW hu2 hms
    dsimp only [rule4MatchSide?] at hms; split_ifs at hms with hvc_both hju
    · have hnd_v : g_v.op.isDegenerate = false :=
        Bool.eq_false_iff.mpr (by simpa using ((Bool.and_eq_true _ _).mp hvc_both).1)
      have hvc : C.varCount ≤ pinU := of_decide_eq_true ((Bool.and_eq_true _ _).mp hvc_both).2
      have hju_lt : pinU - C.varCount < C.gates.length := Nat.lt_trans hju hj_v
      rw [List.getElem?_eq_getElem hju_lt] at hms; dsimp only at hms
      set g_u := C.gates[pinU - C.varCount]'hju_lt
      have hgu_wf := hwf.2 ⟨pinU - C.varCount, hju_lt⟩; dsimp only at hgu_wf
      have hpin_eq : C.varCount + (pinU - C.varCount) = pinU := Nat.add_sub_of_le hvc
      have hpx_lt : pinX < C.varCount + j_v := by
        cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpin <;>
          [exact hpin.2 ▸ hgv_wf.2; exact hpin.2 ▸ hgv_wf.1]
      have hfinish : ∀ (op1 : B2Op) (pin1 : Nat) (_ : g_u.op.isDegenerate = false), pin1 < pinU →
          (C.IsU2 → op1.isU2 = true) → (∀ i < C.varCount, pin1 = i → 0 < trueWireUses C i) →
          (∀ z : Word, z.length = C.varCount →
            let vals := evalB2Gates (C.gates.take j_v) (padInput C.varCount z)
            op1.eval (OracleCircuit.lookup vals pinX) (OracleCircuit.lookup vals pin1) =
              g_v.op.eval (OracleCircuit.lookup vals g_v.lhs) (OracleCircuit.lookup vals g_v.rhs)) →
          g1 = ⟨op1, pinX, pin1⟩ →
          g1.lhs < C.varCount + j_v ∧ g1.rhs < C.varCount + j_v ∧ g1.lhs + g1.rhs < g_v.lhs + g_v.rhs ∧
          (C.IsU2 → g1.op.isU2 = true) ∧ (∀ i < C.varCount, g1.lhs = i ∨ g1.rhs = i → 0 < trueWireUses C i) ∧
          (∀ z : Word, z.length = C.varCount →
            let vals := evalB2Gates (C.gates.take j_v) (padInput C.varCount z)
            g1.op.eval (OracleCircuit.lookup vals g1.lhs) (OracleCircuit.lookup vals g1.rhs) =
              g_v.op.eval (OracleCircuit.lookup vals g_v.lhs) (OracleCircuit.lookup vals g_v.rhs)) := by
        rintro op1 pin1 _ hpin1 hop1 hw1 hev1 rfl
        have hsum1 : pinX + pin1 < g_v.lhs + g_v.rhs := by
          cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpin <;> rcases hpin with ⟨rfl, rfl⟩ <;> omega
        refine ⟨hpx_lt, Nat.lt_trans hpin1 (by omega), hsum1, hop1, fun i hi => ?_, hev1⟩
        rintro (h | h)
        · cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpin
          · exact hwu_in g_v hmem_v i hnd_v (Or.inr (hpin.2 ▸ h))
          · exact hwu_in g_v hmem_v i hnd_v (Or.inl (hpin.2 ▸ h))
        · exact hw1 i hi h
      split_ifs at hms with hnd_u_b hl1 hr1 <;> injection hms with hg1
      · have hnd_u : g_u.op.isDegenerate = false := Bool.eq_false_iff.mpr (by simpa using hnd_u_b)
        refine hfinish _ g_u.rhs hnd_u (hpin_eq ▸ hgu_wf.2)
          (fun hu => (hu2 g_v.op g_u.op (hu g_v hmem_v) (hu g_u (List.getElem_mem hju_lt))).1)
          (fun i _ h => hwu_in g_u (List.getElem_mem hju_lt) i hnd_u (Or.inr h)) (fun z hz => ?_) hg1.symm
        have hu_ev := hvals_gate z hz (pinU - C.varCount) hju; rw [hpin_eq] at hu_ev; dsimp only; rw [hLR]
        cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpin ⊢ <;>
          rcases hpin with ⟨hU, hX⟩ <;> rw [← hU, ← hX, ← hl1, ← hu_ev]
      · have hnd_u : g_u.op.isDegenerate = false := Bool.eq_false_iff.mpr (by simpa using hnd_u_b)
        refine hfinish _ g_u.lhs hnd_u (hpin_eq ▸ hgu_wf.1)
          (fun hu => (hu2 g_v.op g_u.op (hu g_v hmem_v) (hu g_u (List.getElem_mem hju_lt))).2)
          (fun i _ h => hwu_in g_u (List.getElem_mem hju_lt) i hnd_u (Or.inl h)) (fun z hz => ?_) hg1.symm
        have hu_ev := hvals_gate z hz (pinU - C.varCount) hju; rw [hpin_eq] at hu_ev; dsimp only; rw [hSW]
        cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpin ⊢ <;>
          rcases hpin with ⟨hU, hX⟩ <;> rw [← hU, ← hX, ← hr1, ← hu_ev]
  cases htry : rule4MatchSide? C j_v g_v g_v.rhs g_v.lhs rule4LR rule4LRSwapped with
  | some g1 =>
      rw [htry] at hm; injection hm with heq; subst heq
      exact hside true g_v.rhs g_v.lhs rule4LR rule4LRSwapped g1 ⟨rfl, rfl⟩
        (fun _ _ _ _ => by simp [eval_rule4LR]) (fun _ _ _ _ => by simp [eval_rule4LRSwapped])
        (fun _ _ hv hu => ⟨(rule4_isU2 hv hu).1, (rule4_isU2 hv hu).2.1⟩) htry
  | none =>
      rw [htry] at hm
      exact hside false g_v.lhs g_v.rhs rule4RL rule4RLSwapped g' ⟨rfl, rfl⟩
        (fun _ _ _ _ => by simp [eval_rule4RL]) (fun _ _ _ _ => by simp [eval_rule4RLSwapped])
        (fun _ _ hv hu => ⟨(rule4_isU2 hv hu).2.2.1, (rule4_isU2 hv hu).2.2.2⟩) hm

/-- Index-level characterization of `List.set` via `take` and `drop`. -/
theorem list_set_eq_take_cons_drop {α : Type} :
    ∀ (xs : List α) (j : Nat) (x : α), j < xs.length → xs.set j x = xs.take j ++ x :: xs.drop (j + 1)
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, j + 1, x, hj => by
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      congr 1; exact list_set_eq_take_cons_drop xs j x (Nat.lt_of_succ_lt_succ hj)

private theorem list_mem_set {α : Type} :
    ∀ {xs : List α} {j : Nat} {x a : α}, a ∈ xs.set j x → a ∈ xs ∨ a = x
  | [], _, _, _, ha => by simp at ha
  | _ :: _, 0, _, _, ha => (List.mem_cons.mp ha).elim (fun h => Or.inr h) (fun h => Or.inl (List.mem_cons_of_mem _ h))
  | _ :: xs, j + 1, x, a, ha => (List.mem_cons.mp ha).elim (fun h => Or.inl (h ▸ List.mem_cons_self)) fun h =>
      (list_mem_set h).elim (fun h1 => Or.inl (List.mem_cons_of_mem _ h1)) Or.inr

/-- Subset length bound for duplicate-free natural-number lists (`xs ⊆ ys → xs.length ≤ ys.length`). -/
theorem nodup_subset_length_le :
    ∀ {xs ys : List Nat}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
      obtain ⟨hx_not, hnd'⟩ := List.nodup_cons.mp hnd
      have hx_ys : x ∈ ys := hsub x List.mem_cons_self
      have hlen := List.length_erase_of_mem hx_ys
      have ih := nodup_subset_length_le hnd' fun z hz =>
        (List.mem_erase_of_ne (fun h => by subst h; exact hx_not hz)).mpr (hsub z (List.mem_cons_of_mem _ hz))
      have hpos : 0 < ys.length := List.length_pos_of_mem hx_ys
      simp only [List.length_cons]; omega

/-- Removing gate `j` with a degenerate/constant replacement preserves `B2Circuit.IsU2`. -/
theorem removeGate_isU2 {C : B2Circuit} {j : Nat} (hj : j < C.gates.length)
    (rep : B2Out) (hu : C.IsU2) : (C.removeGate j rep).IsU2 := fun g hg =>
  if hd : g.op.isDegenerate = true then isU2_of_isDegenerate hd
  else C.removeGate_everyNonDeg_isU2 (C.isU2_implies_everyNonDeg hu) hj rep g hg (Bool.eq_false_iff.mpr hd)

private theorem activeVarCount_le_of_subset {C₁ C₂ : B2Circuit}
    (h : ∀ i ∈ activeVars C₁, i ∈ activeVars C₂) : activeVarCount C₁ ≤ activeVarCount C₂ :=
  nodup_subset_length_le (List.Nodup.filter _ List.nodup_range) h

private theorem replaceGate_spec {C : B2Circuit} (hwf : C.WellFormed) {j_v : Nat}
    (hj_v : j_v < C.gates.length) {g' : B2Gate} (hm : rule4Match? C j_v = some g') :
    let C' := replaceGate C j_v g'
    C'.varCount = C.varCount ∧ C'.size = C.size ∧ wireIndexSum C' < wireIndexSum C ∧
    (∀ i ∈ activeVars C', i ∈ activeVars C) ∧ C'.WellFormed ∧ (C.IsU2 → C'.IsU2) ∧
    (∀ z : Word, z.length = C.varCount → C'.eval z = C.eval z) := by
  obtain ⟨hl', hr', hsum_lt, hu2', hwu', hev_step⟩ := rule4Match_spec hwf hj_v hm
  dsimp only; refine ⟨rfl, by simp [replaceGate, B2Circuit.size], wireIndexSum_set_lt hj_v hsum_lt, ?_, ?_, ?_, ?_⟩
  · intro i hi; rcases List.mem_filter.mp hi with ⟨hir, hwu_new⟩
    have hi_lt : i < C.varCount := List.mem_range.mp hir
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hi_lt, decide_eq_true ?_⟩
    simp only [decide_eq_true_eq] at hwu_new
    by_cases h_in_g' : g'.lhs = i ∨ g'.rhs = i
    · exact hwu' i hi_lt h_in_g'
    · have hsplit : C.gates = C.gates.take j_v ++ (C.gates[j_v]'hj_v) :: C.gates.drop (j_v + 1) := by
        have h1 := List.take_append_drop j_v C.gates; rw [List.drop_eq_getElem_cons hj_v] at h1; exact h1.symm
      have hg'_zero : (if opReadsLeft g'.op && g'.lhs == i then 1 else 0) +
          (if opReadsRight g'.op && g'.rhs == i then 1 else 0) = 0 := by
        simp [beq_false_of_ne (fun h => h_in_g' (Or.inl h)), beq_false_of_ne (fun h => h_in_g' (Or.inr h))]
      dsimp only [trueWireUses, replaceGate] at hwu_new ⊢
      rw [list_set_eq_take_cons_drop C.gates j_v g' hj_v, List.map_append, List.map_cons, List.sum_append,
        List.sum_cons, hg'_zero, Nat.zero_add] at hwu_new
      conv_rhs => rw [hsplit, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      omega
  · apply B2Circuit.wellFormed_of_forall; · simpa [replaceGate] using hwf.1
    intro i hi; dsimp only [replaceGate] at hi ⊢; rw [List.length_set] at hi
    by_cases hij : i = j_v
    · subst hij; rw [List.getElem_set_self]; exact ⟨hl', hr'⟩
    · rw [List.getElem_set_ne (Ne.symm hij)]; exact hwf.2 ⟨i, hi⟩
  · intro hu g hg; dsimp only [replaceGate] at hg
    exact (list_mem_set hg).elim (hu g) (fun heq => heq ▸ hu2' hu)
  · intro z hz
    have hsplit : C.gates = C.gates.take j_v ++ (C.gates[j_v]'hj_v) :: C.gates.drop (j_v + 1) := by
      have h1 := List.take_append_drop j_v C.gates; rw [List.drop_eq_getElem_cons hj_v] at h1; exact h1.symm
    dsimp only [B2Circuit.eval, replaceGate]; congr 1
    rw [list_set_eq_take_cons_drop C.gates j_v g' hj_v, evalB2Gates_append]
    conv_rhs => rw [hsplit, evalB2Gates_append]
    dsimp only [evalB2Gates]; rw [hev_step z hz]

/-- One `rule4Step` never activates new input variables. -/
theorem rule4Step_activeVars_subset {C C' : B2Circuit} (hwf : C.WellFormed)
    (hstep : rule4Step C = some C') : ∀ i ∈ activeVars C', i ∈ activeVars C := by
  dsimp only [rule4Step] at hstep
  cases hfind : (List.range C.gates.length).find? (fun j_v => (rule4Match? C j_v).isSome) with
  | none => rw [hfind] at hstep; simp at hstep
  | some j_v =>
      have hj_v : j_v < C.gates.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      rw [hfind] at hstep; change Option.map (replaceGate C j_v) (rule4Match? C j_v) = some C' at hstep
      cases hm : rule4Match? C j_v with
      | none => rw [hm] at hstep; simp at hstep
      | some g' =>
          rw [hm] at hstep; dsimp only [Option.map] at hstep; injection hstep with heq; subst heq
          exact (replaceGate_spec hwf hj_v hm).2.2.2.1

/-- One step of `rule4Step` preserves `varCount`, `size`, `WellFormed`, `IsU2`, and `eval`, does
not increase `activeVarCount`, and strictly decreases `wireIndexSum`. -/
theorem rule4Step_spec {C C' : B2Circuit} (hwf : C.WellFormed) (hstep : rule4Step C = some C') :
    C'.varCount = C.varCount ∧
    C'.size = C.size ∧
    wireIndexSum C' < wireIndexSum C ∧
    activeVarCount C' ≤ activeVarCount C ∧
    C'.WellFormed ∧
    (C.IsU2 → C'.IsU2) ∧
    (∀ z : Word, z.length = C.varCount → C'.eval z = C.eval z) := by
  dsimp only [rule4Step] at hstep
  cases hfind : (List.range C.gates.length).find? (fun j_v => (rule4Match? C j_v).isSome) with
  | none => rw [hfind] at hstep; simp at hstep
  | some j_v =>
      have hj_v : j_v < C.gates.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      rw [hfind] at hstep
      change Option.map (replaceGate C j_v) (rule4Match? C j_v) = some C' at hstep
      cases hm : rule4Match? C j_v with
      | none => rw [hm] at hstep; simp at hstep
      | some g' =>
          rw [hm] at hstep; dsimp only [Option.map] at hstep; injection hstep with heq; subst heq
          obtain ⟨hvc, hsz, hwi, hsub, hwf', hu, hev⟩ := replaceGate_spec hwf hj_v hm
          exact ⟨hvc, hsz, hwi, activeVarCount_le_of_subset hsub, hwf', hu, hev⟩

/-- Predicate stating that `C` has no Rule (4) `(x, u, v)` triangles. -/
def NoRule4Triangles (C : B2Circuit) : Prop :=
  ∀ j_v < C.gates.length, rule4Match? C j_v = none

private theorem rule4Step_none_iff {C : B2Circuit} :
    rule4Step C = none ↔ NoRule4Triangles C := by
  dsimp only [rule4Step, NoRule4Triangles]
  cases hfind : (List.range C.gates.length).find? (fun j_v => (rule4Match? C j_v).isSome) with
  | none =>
      simp only [true_iff]
      intro j hj
      have hf := List.find?_eq_none.mp hfind j (List.mem_range.mpr hj)
      cases hm : rule4Match? C j with
      | none => rfl
      | some g' => rw [hm] at hf; simp at hf
  | some j_v =>
      have hj_v : j_v < C.gates.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hsome := List.find?_some hfind
      cases hm : rule4Match? C j_v with
      | none => rw [hm] at hsome; simp at hsome
      | some g' =>
          change Option.map (replaceGate C j_v) (rule4Match? C j_v) = none ↔ _
          rw [hm]
          constructor <;> intro h
          · simp at h
          · have := h j_v hj_v; rw [hm] at this; cases this

/-- Wire-index preimage equality for `substWireInGate` / `substWireInOut` below `k`. -/
theorem shWire_eq_lt {n j w i : Nat} (hne : w ≠ n + j) (hi : i < n)
    (heq : (if w < n + j then w else w - 1) = i) : w = i := by
  by_cases hlt : w < n + j
  · simp only [hlt, ↓reduceIte] at heq; exact heq
  · simp only [hlt, ↓reduceIte] at heq; omega

private theorem substWireInGate_reads_true_iff (k : Nat) (rep : B2Out) (g : B2Gate) (i : Nat) :
    (opReadsLeft (substWireInGate k rep g).op = true ∧ (substWireInGate k rep g).lhs = i →
      match rep with
      | .const _ => g.lhs ≠ k ∧ opReadsLeft g.op = true ∧ (if g.lhs < k then g.lhs else g.lhs - 1) = i
      | .wire w _ => opReadsLeft g.op = true ∧
          ((g.lhs = k ∧ w = i) ∨ (g.lhs ≠ k ∧ (if g.lhs < k then g.lhs else g.lhs - 1) = i))) ∧
    (opReadsRight (substWireInGate k rep g).op = true ∧ (substWireInGate k rep g).rhs = i →
      match rep with
      | .const _ => g.rhs ≠ k ∧ opReadsRight g.op = true ∧ (if g.rhs < k then g.rhs else g.rhs - 1) = i
      | .wire w _ => opReadsRight g.op = true ∧
          ((g.rhs = k ∧ w = i) ∨ (g.rhs ≠ k ∧ (if g.rhs < k then g.rhs else g.rhs - 1) = i))) := by
  dsimp only [substWireInGate]
  cases rep with
  | const b =>
      constructor <;> rintro ⟨hread, hpin⟩
      · by_cases hl : g.lhs = k <;> by_cases hr : g.rhs = k <;>
          simp only [hl, hr, and_self, and_false, false_and, ↓reduceIte] at hread hpin
        · rw [(opReadsLR_constOp _).1] at hread; cases hread
        · rw [(opReadsLR_fixLeft _ _).1] at hread; cases hread
        · exact ⟨hl, (opReadsLR_fixRight g.op b).2 hread, hpin⟩
        · exact ⟨hl, hread, hpin⟩
      · by_cases hl : g.lhs = k <;> by_cases hr : g.rhs = k <;>
          simp only [hl, hr, and_self, and_false, false_and, ↓reduceIte] at hread hpin
        · rw [(opReadsLR_constOp _).2] at hread; cases hread
        · exact ⟨hr, (opReadsLR_fixLeft g.op b).2 hread, hpin⟩
        · rw [(opReadsLR_fixRight _ _).1] at hread; cases hread
        · exact ⟨hr, hread, hpin⟩
  | wire w sgn =>
      dsimp only
      have hrl : opReadsLeft (if (decide (g.rhs = k) && sgn) = true then
          (if (decide (g.lhs = k) && sgn) = true then g.op.flipLeft else g.op).flipRight
          else if (decide (g.lhs = k) && sgn) = true then g.op.flipLeft else g.op) =
          opReadsLeft g.op := by
        cases (decide (g.rhs = k) && sgn) <;> cases (decide (g.lhs = k) && sgn) <;>
          simp [opReadsLR_flipLeft, opReadsLR_flipRight]
      have hrr : opReadsRight (if (decide (g.rhs = k) && sgn) = true then
          (if (decide (g.lhs = k) && sgn) = true then g.op.flipLeft else g.op).flipRight
          else if (decide (g.lhs = k) && sgn) = true then g.op.flipLeft else g.op) =
          opReadsRight g.op := by
        cases (decide (g.rhs = k) && sgn) <;> cases (decide (g.lhs = k) && sgn) <;>
          simp [opReadsLR_flipLeft, opReadsLR_flipRight]
      constructor <;> rintro ⟨hread, hpin⟩
      · rw [hrl] at hread
        refine ⟨hread, ?_⟩
        by_cases hlk : g.lhs = k
        · simp only [hlk, ↓reduceIte] at hpin; exact Or.inl ⟨hlk, hpin⟩
        · simp only [hlk, ↓reduceIte] at hpin; exact Or.inr ⟨hlk, hpin⟩
      · rw [hrr] at hread
        refine ⟨hread, ?_⟩
        by_cases hrk : g.rhs = k
        · simp only [hrk, ↓reduceIte] at hpin; exact Or.inl ⟨hrk, hpin⟩
        · simp only [hrk, ↓reduceIte] at hpin; exact Or.inr ⟨hrk, hpin⟩

private theorem sum_reads_eq_zero {gs : List B2Gate} {i : Nat}
    (h : ∀ g ∈ gs, ¬((opReadsLeft g.op = true ∧ g.lhs = i) ∨ (opReadsRight g.op = true ∧ g.rhs = i))) :
    (gs.map fun g =>
      (if opReadsLeft g.op && g.lhs == i then 1 else 0) +
      (if opReadsRight g.op && g.rhs == i then 1 else 0)).sum = 0 :=
  sum_map_eq_zero_of_all _ _ fun g hg => by
    have hL : (opReadsLeft g.op && g.lhs == i) = false := by
      cases h1 : opReadsLeft g.op <;> cases h2 : (g.lhs == i) <;>
        first | rfl | exact False.elim (h g hg (Or.inl ⟨h1, beq_iff_eq.mp h2⟩))
    have hR : (opReadsRight g.op && g.rhs == i) = false := by
      cases h1 : opReadsRight g.op <;> cases h2 : (g.rhs == i) <;>
        first | rfl | exact False.elim (h g hg (Or.inr ⟨h1, beq_iff_eq.mp h2⟩))
    simp [hL, hR]

/-- Removing gate `j` with valid wire replacement never activates new inputs. -/
theorem activeVars_subset_removeGate {C : B2Circuit} {j : Nat} (_hj : j < C.gates.length)
    {rep : B2Out}
    (hrep : ∀ w neg, rep = .wire w neg → w < C.varCount + j ∧ (w < C.varCount → 0 < trueWireUses C w)) :
    ∀ i ∈ activeVars (C.removeGate j rep), i ∈ activeVars C := by
  intro i hi; rcases List.mem_filter.mp hi with ⟨hir, hwu_new⟩
  have hi_lt : i < C.varCount := by simpa [B2Circuit.removeGate] using List.mem_range.mp hir
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hi_lt, decide_eq_true ?_⟩
  simp only [decide_eq_true_eq] at hwu_new
  have h_post : ∀ g ∈ C.gates.drop (j + 1),
      ((opReadsLeft (substWireInGate (C.varCount + j) rep g).op = true ∧
        (substWireInGate (C.varCount + j) rep g).lhs = i) ∨
       (opReadsRight (substWireInGate (C.varCount + j) rep g).op = true ∧
        (substWireInGate (C.varCount + j) rep g).rhs = i)) → 0 < trueWireUses C i := fun g hg hor => by
    have hg_mem := List.mem_of_mem_drop hg; have hs := substWireInGate_reads_true_iff (C.varCount + j) rep g i
    rcases hor with hL | hR
    · cases rep with
      | const _ => rcases hs.1 hL with ⟨hl, hrl, hsh⟩
                   exact trueWireUses_pos_of_gate hg_mem (Or.inl ⟨hrl, shWire_eq_lt hl hi_lt hsh⟩)
      | wire w sgn => rcases hs.1 hL with ⟨hrl, ⟨_, rfl⟩ | ⟨hl, hsh⟩⟩
                      · exact (hrep w sgn rfl).2 hi_lt
                      · exact trueWireUses_pos_of_gate hg_mem (Or.inl ⟨hrl, shWire_eq_lt hl hi_lt hsh⟩)
    · cases rep with
      | const _ => rcases hs.2 hR with ⟨hr, hrr, hsh⟩
                   exact trueWireUses_pos_of_gate hg_mem (Or.inr ⟨hrr, shWire_eq_lt hr hi_lt hsh⟩)
      | wire w sgn => rcases hs.2 hR with ⟨hrr, ⟨_, rfl⟩ | ⟨hr, hsh⟩⟩
                      · exact (hrep w sgn rfl).2 hi_lt
                      · exact trueWireUses_pos_of_gate hg_mem (Or.inr ⟨hrr, shWire_eq_lt hr hi_lt hsh⟩)
  dsimp only [trueWireUses, B2Circuit.removeGate] at hwu_new
  by_cases h_in_pre : ∃ g ∈ C.gates.take j,
      (opReadsLeft g.op = true ∧ g.lhs = i) ∨ (opReadsRight g.op = true ∧ g.rhs = i)
  · exact let ⟨_, hg, hor⟩ := h_in_pre; trueWireUses_pos_of_gate (List.mem_of_mem_take hg) hor
  · by_cases h_in_post : ∃ g ∈ C.gates.drop (j + 1),
        (opReadsLeft (substWireInGate (C.varCount + j) rep g).op = true ∧
          (substWireInGate (C.varCount + j) rep g).lhs = i) ∨
        (opReadsRight (substWireInGate (C.varCount + j) rep g).op = true ∧
          (substWireInGate (C.varCount + j) rep g).rhs = i)
    · exact let ⟨g, hg, hor⟩ := h_in_post; h_post g hg hor
    · have hs1 := sum_reads_eq_zero (fun g hg hor => h_in_pre ⟨g, hg, hor⟩)
      have hs2 := sum_reads_eq_zero (fun g hg hor => by
        rcases List.mem_map.mp hg with ⟨g0, hg0, rfl⟩; exact h_in_post ⟨g0, hg0, hor⟩)
      rw [List.map_append, List.sum_append, hs1, hs2, Nat.zero_add] at hwu_new
      cases ho : C.out with
      | const _ => rw [ho] at hwu_new; simp [substWireInOut] at hwu_new
      | wire idx neg =>
          rw [ho] at hwu_new; dsimp only [substWireInOut] at hwu_new
          by_cases hj_idx : idx = C.varCount + j
          · simp only [hj_idx, ↓reduceIte] at hwu_new
            cases rep with
            | const _ => simp [B2Out.applyNeg] at hwu_new
            | wire w sgn =>
                have hwi : w = i := by by_contra hne; dsimp only [B2Out.applyNeg] at hwu_new; simp [hne] at hwu_new
                subst hwi; exact (hrep w sgn rfl).2 hi_lt
          · simp only [hj_idx, ↓reduceIte] at hwu_new
            have hidx_i : (if idx < C.varCount + j then idx else idx - 1) = i := by by_contra hne; simp [hne] at hwu_new
            dsimp only [trueWireUses]; rw [ho, shWire_eq_lt hj_idx hi_lt hidx_i]; simp

/-- One `B2Circuit.simplifyStep` never activates new input variables. -/
theorem activeVars_subset_simplifyStep {C C' : B2Circuit} (hwf : C.WellFormed)
    (hstep : C.simplifyStep = some C') : ∀ i ∈ activeVars C', i ∈ activeVars C := by
  dsimp only [B2Circuit.simplifyStep] at hstep; split at hstep
  · cases hstep
  · next j hfind =>
      have hj := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hgj_wf := hwf.2 ⟨j, hj⟩; dsimp only at hgj_wf
      rw [List.getElem?_eq_getElem hj] at hstep; dsimp only at hstep
      split_ifs at hstep with hdeg heq <;> injection hstep with hC' <;> subst hC'
      · exact activeVars_subset_removeGate hj fun w _ hto => by
          rcases toOut_wire_reads hdeg hto with ⟨rfl, hrl⟩ | ⟨rfl, hrr⟩
          · exact ⟨hgj_wf.1, fun _ => trueWireUses_pos_of_gate (List.getElem_mem hj) (Or.inl ⟨hrl, rfl⟩)⟩
          · exact ⟨hgj_wf.2, fun _ => trueWireUses_pos_of_gate (List.getElem_mem hj) (Or.inr ⟨hrr, rfl⟩)⟩
      · exact activeVars_subset_removeGate hj fun _ _ hto => by
          have hLR := opReadsLR_of_not_deg (Bool.eq_false_iff.mpr hdeg); rw [diagOp_toOut_wire hto]
          exact ⟨hgj_wf.1, fun _ => trueWireUses_pos_of_gate (List.getElem_mem hj) (Or.inl ⟨hLR.1, rfl⟩)⟩
      · exact activeVars_subset_removeGate hj fun _ _ hto => by cases hto

/-- Full `B2Circuit.simplify` never activates new input variables. -/
theorem activeVars_subset_simplify {C : B2Circuit} (hwf : C.WellFormed) :
    ∀ i ∈ activeVars C.simplify, i ∈ activeVars C := by
  have hfuel : ∀ k (C₀ : B2Circuit), C₀.WellFormed →
      ∀ i ∈ activeVars (C₀.simplifyFuel k), i ∈ activeVars C₀ := by
    intro k; induction k with
    | zero => exact fun _ _ _ h => h
    | succ k ih =>
        intro C₀ hwf0 i hi; dsimp only [B2Circuit.simplifyFuel] at hi
        cases hs : C₀.simplifyStep with
        | none => rw [hs] at hi; exact hi
        | some C₁ =>
            rw [hs] at hi
            exact activeVars_subset_simplifyStep hwf0 hs i
              (ih C₁ ((C₀.simplifyStep_spec hs).2.2.2.1 hwf0).1 i hi)
  exact hfuel C.gates.length C hwf

/-- Full `B2Circuit.simplify` never increases `activeVarCount` (nor `mu`) when `C.WellFormed`. -/
theorem activeVarCount_simplify_le {C : B2Circuit} (hwf : C.WellFormed) :
    activeVarCount C.simplify ≤ activeVarCount C ∧ mu C.simplify ≤ mu C := by
  have hav := activeVarCount_le_of_subset (activeVars_subset_simplify hwf)
  exact ⟨hav, Nat.add_le_add C.simplify_size_le hav⟩

/-- Apply `rule4Step` repeatedly up to `k` times until no Rule (4) triangles remain. -/
def rule4Loop : Nat → B2Circuit → B2Circuit
  | 0, C => C
  | k + 1, C =>
      match rule4Step C with
      | none => C
      | some C' => rule4Loop k C'

/-- Specification of `rule4Loop`: when `C.WellFormed` and `wireIndexSum C ≤ k`, terminates with
`NoRule4Triangles`, preserving `varCount`, `size`, `WellFormed`, `IsU2`, and `eval`, and not
increasing `activeVarCount` or `mu`. -/
theorem rule4Loop_spec :
    ∀ (k : Nat) (C : B2Circuit) (_hwf : C.WellFormed) (_hk : wireIndexSum C ≤ k),
      let C' := rule4Loop k C
      C'.varCount = C.varCount ∧ C'.size = C.size ∧ activeVarCount C' ≤ activeVarCount C ∧
      mu C' ≤ mu C ∧ NoRule4Triangles C' ∧ C'.WellFormed ∧
      (∀ z, z.length = C.varCount → C'.eval z = C.eval z) ∧ (C.IsU2 → C'.IsU2) := by
  intro k; induction k with
  | zero =>
      intro C hwf hk; dsimp only [rule4Loop]
      have hnone : rule4Step C = none := by
        by_contra hne; cases hs : rule4Step C with
        | none => exact hne hs
        | some C₁ => have hlt := (rule4Step_spec hwf hs).2.2.1; omega
      exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, rule4Step_none_iff.mp hnone, hwf, fun _ _ => rfl, id⟩
  | succ k ih =>
      intro C hwf hk; dsimp only [rule4Loop]; cases hs : rule4Step C with
      | none => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, rule4Step_none_iff.mp hs, hwf, fun _ _ => rfl, id⟩
      | some C₁ =>
          rcases rule4Step_spec hwf hs with ⟨hvc, hsz, hsum, hav, hwf1, hu2, hev⟩
          rcases ih C₁ hwf1 (by omega) with ⟨hvc2, hsz2, hav2, hmu2, hnr2, hwf2, hev2, hu22⟩
          exact ⟨hvc2.trans hvc, hsz2.trans hsz, le_trans hav2 hav,
            le_trans hmu2 (by dsimp only [mu]; omega), hnr2, hwf2,
            fun z hz => (hev2 z (hvc ▸ hz)).trans (hev z hz), fun hu => hu22 (hu2 hu)⟩

/-- Alternating Rules (1)–(3) (`B2Circuit.simplify`) and Rule (4) (`rule4Loop`) up to `k` outer
iterations until both `Reduced` and `NoRule4Triangles` hold. -/
def simplifyRules14Fuel : Nat → B2Circuit → B2Circuit
  | 0, C => C.simplify
  | k + 1, C =>
      let C₁ := C.simplify
      let C₂ := rule4Loop (wireIndexSum C₁) C₁
      match C₂.simplifyStep with
      | none => C₂
      | some C₃ => simplifyRules14Fuel k C₃

/-- Full Rules (1)–(4) circuit simplification (`Lemma 2.1`). -/
def simplifyRules14 (C : B2Circuit) : B2Circuit :=
  simplifyRules14Fuel C.size C

/-- **Lemma 2.1 (`ck14_lemma2_1_simplifyRules14`):**
For any well-formed circuit `C`, `simplifyRules14 C` produces an equivalent `Reduced` circuit with
`NoRule4Triangles`, preserving `varCount` and `IsU2`, and never increasing `size`,
`activeVarCount`, or `mu`. -/
theorem simplifyRules14_spec (C : B2Circuit) (hwf : C.WellFormed) :
    let C' := simplifyRules14 C
    C'.varCount = C.varCount ∧ C'.size ≤ C.size ∧ activeVarCount C' ≤ activeVarCount C ∧
    mu C' ≤ mu C ∧ C'.Reduced ∧ NoRule4Triangles C' ∧ C'.WellFormed ∧
    (∀ z, z.length = C.varCount → C'.eval z = C.eval z) ∧ (C.IsU2 → C'.IsU2) := by
  have hfuel : ∀ k (C₀ : B2Circuit), C₀.WellFormed → C₀.size ≤ k →
      let C' := simplifyRules14Fuel k C₀
      C'.varCount = C₀.varCount ∧ C'.size ≤ C₀.size ∧ activeVarCount C' ≤ activeVarCount C₀ ∧
      mu C' ≤ mu C₀ ∧ C'.Reduced ∧ NoRule4Triangles C' ∧ C'.WellFormed ∧
      (∀ z, z.length = C₀.varCount → C'.eval z = C₀.eval z) ∧ (C₀.IsU2 → C'.IsU2) := by
    intro k; induction k with
    | zero =>
        intro C₀ hwf0 hsz0; dsimp only [simplifyRules14Fuel]
        have hnr : NoRule4Triangles C₀.simplify := fun j hj => by
          have hsz_le := C₀.simplify_size_le; dsimp only [B2Circuit.size] at hsz_le hsz0; omega
        exact ⟨C₀.simplify_varCount, C₀.simplify_size_le, (activeVarCount_simplify_le hwf0).1,
          (activeVarCount_simplify_le hwf0).2, C₀.simplify_reduced, hnr,
          C₀.simplify_wellFormed hwf0, fun z hz => C₀.simplify_eval hwf0 hz,
          fun hu => C₀.simplify_isU2 (C₀.isU2_implies_everyNonDeg hu)⟩
    | succ k ih =>
        intro C₀ hwf0 hsz0; dsimp only [simplifyRules14Fuel]
        set C₁ := C₀.simplify; have hwf1 := C₀.simplify_wellFormed hwf0
        rcases rule4Loop_spec (wireIndexSum C₁) C₁ hwf1 (Nat.le_refl _) with
          ⟨hvc2, hsz2, hav2, hmu2, hnr2, hwf2, hev2, hu22⟩
        set C₂ := rule4Loop (wireIndexSum C₁) C₁
        cases hs : C₂.simplifyStep with
        | none =>
            refine ⟨hvc2.trans C₀.simplify_varCount, hsz2 ▸ C₀.simplify_size_le,
              le_trans hav2 (activeVarCount_simplify_le hwf0).1,
              le_trans hmu2 (activeVarCount_simplify_le hwf0).2, C₂.simplifyStep_none_reduced hs, hnr2, hwf2,
              fun z hz => by rw [hev2 z (C₀.simplify_varCount.symm ▸ hz), C₀.simplify_eval hwf0 hz],
              fun hu => hu22 (C₀.simplify_isU2 (C₀.isU2_implies_everyNonDeg hu))⟩
        | some C₃ =>
            rcases C₂.simplifyStep_spec hs with ⟨hvc3, hsz3, _, hwfev3, hu3⟩
            rcases hwfev3 hwf2 with ⟨hwf3, hev3⟩
            have hsz_le : C₁.size ≤ C₀.size := C₀.simplify_size_le
            have hk3 : C₃.size ≤ k := by dsimp only [B2Circuit.size] at hsz3 hsz2 hsz_le hsz0 ⊢; omega
            rcases ih C₃ hwf3 hk3 with ⟨hvc4, hsz4, hav4, hmu4, hred4, hnr4, hwf4, hev4, hu4⟩
            have hav3 := activeVarCount_le_of_subset (activeVars_subset_simplifyStep hwf2 hs)
            have hmu3 : mu C₃ ≤ mu C₂ := by dsimp only [mu]; omega
            refine ⟨hvc4.trans (hvc3.trans (hvc2.trans C₀.simplify_varCount)),
              le_trans hsz4 (Nat.le_trans (by dsimp only [B2Circuit.size] at hsz3 ⊢; omega) (hsz2.trans_le hsz_le)),
              le_trans hav4 (le_trans hav3 (le_trans hav2 (activeVarCount_simplify_le hwf0).1)),
              le_trans hmu4 (le_trans hmu3 (le_trans hmu2 (activeVarCount_simplify_le hwf0).2)),
              hred4, hnr4, hwf4, fun z hz => by
                have h1 := C₀.simplify_varCount.symm ▸ hz; have h2 := hvc2.symm ▸ h1; have h3 := hvc3.symm ▸ h2
                rw [hev4 z h3, hev3 z h2, hev2 z h1, C₀.simplify_eval hwf0 hz],
              fun hu => hu4 fun g hg =>
                if hdeg : g.op.isDegenerate = true then isU2_of_isDegenerate hdeg
                else hu3 (C₂.isU2_implies_everyNonDeg (hu22 (C₀.simplify_isU2 (C₀.isU2_implies_everyNonDeg hu))))
                  g hg (Bool.eq_false_iff.mpr hdeg)⟩
  exact hfuel C.size C hwf (Nat.le_refl _)




end SimplificationRules

/-! ### `[CK14-E1]` Rule (5): Pure-`⊕` Tree Cone Normalization -/

section Rule5XorNormalization

/-- Canonical affine linear form `c ⊕ ⊕_{i ∈ supp} x_i` with strictly sorted support `supp`. -/
structure XorForm where
  -- Sorted duplicate-free list of variable indices in the affine support.
  supp : List Nat
  -- Constant parity offset (`true` iff negated, i.e., `XNOR`-parity).
  const : Bool
  deriving DecidableEq, Repr

private def symmDiffAux (x : Nat) (xs : List Nat) (recXs : List Nat → List Nat) : List Nat → List Nat
  | [] => x :: xs
  | y :: ys =>
      if x < y then x :: recXs (y :: ys)
      else if y < x then y :: symmDiffAux x xs recXs ys
      else recXs ys

/-- Symmetric difference of two strictly increasing lists of natural numbers. -/
def symmDiffSorted : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => symmDiffAux x xs (symmDiffSorted xs) ys

private theorem symmDiffSorted_nil_right (xs : List Nat) : symmDiffSorted xs [] = xs := by
  cases xs <;> rfl

private theorem symmDiffSorted_cons_cons (x : Nat) (xs : List Nat) (y : Nat) (ys : List Nat) :
    symmDiffSorted (x :: xs) (y :: ys) =
      if x < y then x :: symmDiffSorted xs (y :: ys)
      else if y < x then y :: symmDiffSorted (x :: xs) ys
      else symmDiffSorted xs ys :=
  rfl

/-- Parity XOR over a list of variable indices applied to input word `z`. -/
def evalXorList (is : List Nat) (z : Word) : Bool :=
  is.foldr (fun i acc => xor (z.getD i false) acc) false

/-- Evaluation of `XorForm` on input word `z`: `f.const ^^ evalXorList f.supp z`. -/
def evalXorForm (f : XorForm) (z : Word) : Bool :=
  xor f.const (evalXorList f.supp z)

/-- Combine two `XorForm`s under a linear `B2Op` (`xorOp` or `xnorOp`). -/
def combineXorForm (op : B2Op) (fL fR : XorForm) : XorForm :=
  ⟨symmDiffSorted fL.supp fR.supp, xor (xor fL.const fR.const) (op == B2Op.xnorOp)⟩

/-- Unfolding equation for `evalXorList (i :: is) z`. -/
theorem evalXorList_cons (i : Nat) (is : List Nat) (z : Word) :
    evalXorList (i :: is) z = xor (z.getD i false) (evalXorList is z) :=
  rfl

private theorem evalXorList_symmDiffSorted (xs ys : List Nat) (z : Word) :
    evalXorList (symmDiffSorted xs ys) z = xor (evalXorList xs z) (evalXorList ys z) := by
  induction xs generalizing ys with
  | nil => simp [symmDiffSorted, evalXorList]
  | cons x xs ihx =>
      induction ys with
      | nil => rw [symmDiffSorted_nil_right]; simp [evalXorList]
      | cons y ys ihy =>
          rw [symmDiffSorted_cons_cons]
          split_ifs with hxy hyx
          · rw [evalXorList_cons, ihx (y :: ys), evalXorList_cons, evalXorList_cons]
            cases z.getD x false <;> cases evalXorList xs z <;> cases z.getD y false <;>
              cases evalXorList ys z <;> rfl
          · rw [evalXorList_cons, ihy, evalXorList_cons, evalXorList_cons]
            cases z.getD x false <;> cases evalXorList xs z <;> cases z.getD y false <;>
              cases evalXorList ys z <;> rfl
          · have : x = y := by omega
            subst this
            rw [ihx ys, evalXorList_cons, evalXorList_cons]
            cases z.getD x false <;> cases evalXorList xs z <;> cases evalXorList ys z <;> rfl

private theorem mem_symmDiffSorted {xs ys : List Nat} {w : Nat}
    (h : w ∈ symmDiffSorted xs ys) : w ∈ xs ∨ w ∈ ys := by
  induction xs generalizing ys with
  | nil => exact Or.inr h
  | cons x xs ihx =>
      induction ys with
      | nil => rw [symmDiffSorted_nil_right] at h; exact Or.inl h
      | cons y ys ihy =>
          rw [symmDiffSorted_cons_cons] at h
          split_ifs at h with hxy hyx
          · rcases List.mem_cons.mp h with rfl | h'
            · exact Or.inl List.mem_cons_self
            · exact (ihx h').elim (fun h1 => Or.inl (List.mem_cons_of_mem _ h1)) Or.inr
          · rcases List.mem_cons.mp h with rfl | h'
            · exact Or.inr List.mem_cons_self
            · exact (ihy h').elim Or.inl (fun h2 => Or.inr (List.mem_cons_of_mem _ h2))
          · exact (ihx h).elim (fun h1 => Or.inl (List.mem_cons_of_mem _ h1))
              (fun h2 => Or.inr (List.mem_cons_of_mem _ h2))

private theorem symmDiffSorted_sorted {xs ys : List Nat}
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) :
    (symmDiffSorted xs ys).Pairwise (· < ·) := by
  induction xs generalizing ys with
  | nil => exact hy
  | cons x xs ihx =>
      induction ys with
      | nil => rw [symmDiffSorted_nil_right]; exact hx
      | cons y ys ihy =>
          obtain ⟨hx_lt, hx_tail⟩ := List.pairwise_cons.mp hx
          obtain ⟨hy_lt, hy_tail⟩ := List.pairwise_cons.mp hy
          rw [symmDiffSorted_cons_cons]
          split_ifs with hxy hyx
          · refine List.pairwise_cons.mpr ⟨fun a ha => ?_, ihx hx_tail hy⟩
            rcases mem_symmDiffSorted ha with h1 | h2
            · exact hx_lt a h1
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · exact hxy
              · exact Nat.lt_trans hxy (hy_lt a h2')
          · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ihy hy_tail⟩
            rcases mem_symmDiffSorted hb with h1 | h2
            · rcases List.mem_cons.mp h1 with rfl | h1'
              · exact hyx
              · exact Nat.lt_trans hyx (hx_lt b h1')
            · exact hy_lt b h2
          · exact ihx hx_tail hy_tail

private theorem eval_combineXorForm {op : B2Op} (hlx : op.isLinearXor = true)
    (fL fR : XorForm) (z : Word) :
    evalXorForm (combineXorForm op fL fR) z = op.eval (evalXorForm fL z) (evalXorForm fR z) := by
  dsimp only [combineXorForm, evalXorForm]
  rw [evalXorList_symmDiffSorted]
  rcases op with ⟨a, b, c, d⟩
  dsimp only [B2Op.isLinearXor, B2Op.xorOp, B2Op.xnorOp] at hlx ⊢
  revert hlx
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases fL.const <;> cases fR.const <;>
    cases evalXorList fL.supp z <;> cases evalXorList fR.supp z <;> decide

/-- Fuel-bounded pure-`⊕` subtree inspection (`xorSubtree? C w := xorSubtreeFuel? C (w + 1) w`),
structurally recursive on `fuel` and `getElem?` for fast kernel evaluation. -/
def xorSubtreeFuel? (C : B2Circuit) : Nat → Nat → Option (XorForm × List Nat)
  | 0, _ => none
  | fuel + 1, w =>
      if w < C.varCount then
        some (⟨[w], false⟩, [])
      else
        let j := w - C.varCount
        match C.gates[j]? with
        | none => none
        | some g =>
            if g.op.isLinearXor && (wireUses C w == 1) && Nat.blt g.lhs w && Nat.blt g.rhs w then
              match xorSubtreeFuel? C fuel g.lhs, xorSubtreeFuel? C fuel g.rhs with
              | some (fL, gL), some (fR, gR) =>
                  some (combineXorForm g.op fL fR, j :: (gL ++ gR))
              | _, _ => none
            else none

/-- Inspect an internal wire `w` to see if its cone is a pure `isLinearXor` tree whose gates all
have `wireUses C = 1`, returning `(form, internalGateIndices)`. -/
def xorSubtree? (C : B2Circuit) (w : Nat) : Option (XorForm × List Nat) :=
  xorSubtreeFuel? C (w + 1) w

private theorem xorSubtreeFuel_mono (C : B2Circuit) :
    ∀ (fuel₁ fuel₂ w : Nat), w < fuel₁ → fuel₁ ≤ fuel₂ →
      xorSubtreeFuel? C fuel₁ w = xorSubtreeFuel? C fuel₂ w := by
  intro fuel₁
  induction fuel₁ with
  | zero => intro _ _ hw; omega
  | succ f₁ ih =>
      intro fuel₂ w hw hle
      cases fuel₂ with
      | zero => omega
      | succ f₂ =>
          dsimp only [xorSubtreeFuel?]
          by_cases hvc : w < C.varCount
          · simp [hvc]
          · simp only [hvc, ↓reduceIte]
            cases C.gates[w - C.varCount]? with
            | none => rfl
            | some g =>
                by_cases hc : (g.op.isLinearXor && (wireUses C w == 1) && Nat.blt g.lhs w && Nat.blt g.rhs w) = true
                · have hblt := hc
                  simp only [Bool.and_eq_true, Nat.blt_eq] at hblt
                  simp only [hc, ↓reduceIte]
                  rw [ih f₂ _ (by omega) (by omega), ih f₂ _ (by omega) (by omega)]
                · simp [hc]

/-- Fuel-free recursive unfolding equation for `xorSubtree?`. -/
theorem xorSubtree_unfold (C : B2Circuit) (w : Nat) :
    xorSubtree? C w =
      if w < C.varCount then
        some (⟨[w], false⟩, [])
      else
        let j := w - C.varCount
        match C.gates[j]? with
        | none => none
        | some g =>
            if g.op.isLinearXor && (wireUses C w == 1) && Nat.blt g.lhs w && Nat.blt g.rhs w then
              match xorSubtree? C g.lhs, xorSubtree? C g.rhs with
              | some (fL, gL), some (fR, gR) =>
                  some (combineXorForm g.op fL fR, j :: (gL ++ gR))
              | _, _ => none
            else none := by
  conv_lhs => dsimp only [xorSubtree?, xorSubtreeFuel?]
  by_cases hvc : w < C.varCount
  · simp [hvc]
  · simp only [hvc, ↓reduceIte]
    cases C.gates[w - C.varCount]? with
    | none => rfl
    | some g =>
        by_cases hc : (g.op.isLinearXor && (wireUses C w == 1) && Nat.blt g.lhs w && Nat.blt g.rhs w) = true
        · have hblt := hc
          simp only [Bool.and_eq_true, Nat.blt_eq] at hblt
          simp only [hc, ↓reduceIte]
          rw [← xorSubtreeFuel_mono C (g.lhs + 1) w _ (by omega) hblt.1.2,
            ← xorSubtreeFuel_mono C (g.rhs + 1) w _ (by omega) hblt.2]
          rfl
        · simp [hc]

/-- Inspect gate `j` to see if it is the root of a pure `isLinearXor` tree whose strict
predecessor gates all have `wireUses C = 1`, returning `(form, strictPredecessorGates)`. -/
def xorCone? (C : B2Circuit) (j : Nat) : Option (XorForm × List Nat) :=
  match C.gates[j]? with
  | none => none
  | some g =>
      if g.op.isLinearXor then
        match xorSubtree? C g.lhs, xorSubtree? C g.rhs with
        | some (fL, gL), some (fR, gR) =>
            some (combineXorForm g.op fL fR, gL ++ gR)
        | _, _ => none
      else none

/-- Every `isLinearXor` operation reads both input pins. -/
theorem opReadsLR_of_linearXor {op : B2Op} (hlx : op.isLinearXor = true) :
    opReadsLeft op = true ∧ opReadsRight op = true := by
  rcases op with ⟨a, b, c, d⟩
  revert hlx; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Any pin feeding a linear-`⊕` gate has positive `trueWireUses`. -/
theorem trueWireUses_pos_of_linearXor_pin {C : B2Circuit} {j pin : Nat}
    (hj : j < C.gates.length) (hlx : (C.gates[j]'hj).op.isLinearXor = true)
    (hor : (C.gates[j]'hj).lhs = pin ∨ (C.gates[j]'hj).rhs = pin) :
    0 < trueWireUses C pin := by
  have hLR := opReadsLR_of_linearXor hlx
  exact trueWireUses_pos_of_gate (List.getElem_mem hj)
    (hor.elim (fun h => Or.inl ⟨hLR.1, h⟩) (fun h => Or.inr ⟨hLR.2, h⟩))

/-- Evaluation value at internal gate wire `vals.length + j` inside `evalB2Gates`. -/
theorem evalB2Gates_lookup_gate (gs : List B2Gate) (vals : Word) {j : Nat}
    (hj : j < gs.length)
    (hl : (gs[j]'hj).lhs < vals.length + j) (hr : (gs[j]'hj).rhs < vals.length + j) :
    OracleCircuit.lookup (evalB2Gates gs vals) (vals.length + j) =
      (gs[j]'hj).op.eval
        (OracleCircuit.lookup (evalB2Gates gs vals) (gs[j]'hj).lhs)
        (OracleCircuit.lookup (evalB2Gates gs vals) (gs[j]'hj).rhs) := by
  set g := gs[j]'hj
  have hsp : gs = (gs.take j ++ [g]) ++ gs.drop (j + 1) := by
    have h := List.take_append_drop j gs
    rw [List.drop_eq_getElem_cons hj, ← List.singleton_append, ← List.append_assoc] at h
    exact h.symm
  let pfx := evalB2Gates (gs.take j) vals
  have hpfx_len : pfx.length = vals.length + j := by
    dsimp only [pfx]; rw [evalB2Gates_length, List.length_take_of_le (Nat.le_of_lt hj)]
  let mid := evalB2Gates (gs.take j ++ [g]) vals
  have hmid_eq : mid = pfx ++ [g.op.eval (OracleCircuit.lookup pfx g.lhs) (OracleCircuit.lookup pfx g.rhs)] := by
    dsimp only [mid, pfx]; rw [evalB2Gates_append]; rfl
  have hmid_len : vals.length + j < mid.length := by
    rw [hmid_eq, List.length_append, List.length_singleton, hpfx_len]; omega
  have hpfx : ∀ w < vals.length + j, OracleCircuit.lookup (evalB2Gates gs vals) w = OracleCircuit.lookup pfx w := by
    intro w hw
    conv_lhs => rw [hsp, evalB2Gates_append]
    rw [evalB2Gates_prefix (gs.drop (j + 1)) _ (Nat.lt_trans hw hmid_len), hmid_eq,
      lookup_append_left_lt (hpfx_len ▸ hw)]
  rw [hpfx _ hl, hpfx _ hr]
  conv_lhs => rw [hsp, evalB2Gates_append]
  rw [evalB2Gates_prefix (gs.drop (j + 1)) _ hmid_len, hmid_eq, lookup_append_singleton_eq hpfx_len]

private theorem xorSubtree_unfold_gate {C : B2Circuit} {w : Nat} (hw : C.varCount ≤ w)
    {f : XorForm} {gs : List Nat} (hsub : xorSubtree? C w = some (f, gs)) :
    ∃ (hj : w - C.varCount < C.gates.length) (fL fR : XorForm) (gL gR : List Nat),
      let g := C.gates[w - C.varCount]'hj
      g.op.isLinearXor = true ∧
      wireUses C w = 1 ∧
      g.lhs < w ∧ g.rhs < w ∧
      xorSubtree? C g.lhs = some (fL, gL) ∧
      xorSubtree? C g.rhs = some (fR, gR) ∧
      f = combineXorForm g.op fL fR ∧
      gs = (w - C.varCount) :: (gL ++ gR) := by
  rw [xorSubtree_unfold] at hsub
  simp only [Nat.not_lt_of_ge hw, ↓reduceIte] at hsub
  cases hget : C.gates[w - C.varCount]? with
  | none => rw [hget] at hsub; cases hsub
  | some g =>
      rw [hget] at hsub
      have hj : w - C.varCount < C.gates.length := by
        by_contra hnl
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hnl)] at hget; cases hget
      have hg_eq : C.gates[w - C.varCount]'hj = g := by
        rw [List.getElem?_eq_getElem hj] at hget; exact Option.some.inj hget
      dsimp only at hsub
      by_cases hcond : (g.op.isLinearXor && (wireUses C w == 1) && Nat.blt g.lhs w && Nat.blt g.rhs w) = true
      · simp only [hcond, ↓reduceIte] at hsub
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hcond
        cases hL : xorSubtree? C g.lhs with
        | none => rw [hL] at hsub; cases hsub
        | some pL =>
            rcases pL with ⟨fL, gL⟩
            cases hR : xorSubtree? C g.rhs with
            | none => rw [hL, hR] at hsub; cases hsub
            | some pR =>
                rcases pR with ⟨fR, gR⟩
                rw [hL, hR] at hsub
                injection hsub with hfgs
                have hcond' : (C.gates[w - C.varCount]'hj).op.isLinearXor = true ∧
                    wireUses C w = 1 ∧ (C.gates[w - C.varCount]'hj).lhs < w ∧
                    (C.gates[w - C.varCount]'hj).rhs < w ∧
                    xorSubtree? C (C.gates[w - C.varCount]'hj).lhs = some (fL, gL) ∧
                    xorSubtree? C (C.gates[w - C.varCount]'hj).rhs = some (fR, gR) := by
                  rw [hg_eq]; exact ⟨hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2, hL, hR⟩
                refine ⟨hj, fL, fR, gL, gR, hcond'.1, hcond'.2.1, hcond'.2.2.1, hcond'.2.2.2.1,
                  hcond'.2.2.2.2.1, hcond'.2.2.2.2.2, ?_, (congrArg Prod.snd hfgs).symm⟩
                rw [hg_eq]; exact (congrArg Prod.fst hfgs).symm
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hsub; cases hsub

private theorem length_symmDiffSorted_le (xs ys : List Nat) :
    (symmDiffSorted xs ys).length ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [symmDiffSorted]
  | cons x xs ihx =>
      induction ys with
      | nil => rw [symmDiffSorted_nil_right]; simp
      | cons y ys ihy =>
          rw [symmDiffSorted_cons_cons]
          split_ifs
          · have := ihx (y :: ys); simp only [List.length_cons] at this ⊢; omega
          · simp only [List.length_cons] at ihy ⊢; omega
          · have := ihx ys; simp only [List.length_cons] at this ⊢; omega

/-- Soundness, linearity, support-sorting, and single-fanout invariants for `xorSubtree?`. -/
theorem xorSubtree_spec (C : B2Circuit) :
    ∀ (w : Nat) {f : XorForm} {gs : List Nat}, xorSubtree? C w = some (f, gs) →
      f.supp.Pairwise (· < ·) ∧ f.supp.length ≤ gs.length + 1 ∧
      (∀ i ∈ f.supp, i < C.varCount ∧ (w < C.varCount ∧ i = w ∨ 0 < trueWireUses C i)) ∧
      (∀ z : Word, z.length = C.varCount →
        evalXorForm f z = OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z)) w) ∧
      (w < C.varCount → gs = []) ∧
      (C.varCount ≤ w → ∃ j, j < C.gates.length ∧ w = C.varCount + j ∧ ∃ rest, gs = j :: rest ∧
        (∀ k ∈ gs, k < C.gates.length ∧ C.varCount + k ≤ w ∧ wireUses C (C.varCount + k) = 1 ∧
          (C.varCount + k = w ∨ ∃ p ∈ gs, k < p ∧ ∃ hp : p < C.gates.length,
            (C.gates[p]'hp).lhs = C.varCount + k ∨ (C.gates[p]'hp).rhs = C.varCount + k))) := by
  intro w; induction w using Nat.strong_induction_on with
  | h w ih =>
      intro f gs hsub; rcases Nat.lt_or_ge w C.varCount with hvc | hvc
      · rw [xorSubtree_unfold] at hsub; simp only [hvc, ↓reduceIte] at hsub
        injection hsub with hfgs; cases hfgs
        refine ⟨List.pairwise_singleton _ _, Nat.le_refl _,
          fun i hi => by rcases List.mem_singleton.mp hi with rfl; exact ⟨hvc, Or.inl ⟨hvc, rfl⟩⟩,
          fun z hz => by
            simp only [evalXorForm, evalXorList, List.foldr, Bool.xor_false, Bool.false_xor]
            rw [evalB2Gates_prefix C.gates (padInput C.varCount z) (by rw [padInput_length]; exact hvc),
              lookup_padInput z hvc]
            dsimp only [OracleCircuit.lookup]; simp [hz ▸ hvc],
          fun _ => rfl, fun hle => by omega⟩
      · obtain ⟨hj, fL, fR, gL, gR, hlx, hwu1, hltL, hltR, hL, hR, hf, hgs⟩ := xorSubtree_unfold_gate hvc hsub
        subst hf; subst hgs; set j := w - C.varCount; set g := C.gates[j]'hj
        obtain ⟨hL_pw, hL_sl, hL_vars, hL_ev, _, _⟩ := ih g.lhs hltL hL
        obtain ⟨hR_pw, hR_sl, hR_vars, hR_ev, _, _⟩ := ih g.rhs hltR hR
        have hside_var : ∀ (w0 : Nat) (hpar : g.lhs = w0 ∨ g.rhs = w0) (f0 : XorForm),
            (∀ i ∈ f0.supp, i < C.varCount ∧ (w0 < C.varCount ∧ i = w0 ∨ 0 < trueWireUses C i)) →
            ∀ i ∈ f0.supp, i < C.varCount ∧ 0 < trueWireUses C i := fun w0 hpar f0 h0 i hi =>
          let ⟨hivc, hc⟩ := h0 i hi; ⟨hivc, hc.elim (fun ⟨_, rfl⟩ => trueWireUses_pos_of_linearXor_pin hj hlx hpar) id⟩
        refine ⟨symmDiffSorted_sorted hL_pw hR_pw, ?_, ?_, ?_, fun _ => by omega, ?_⟩
        · dsimp only [combineXorForm]; have := length_symmDiffSorted_le fL.supp fR.supp
          simp only [List.length_cons, List.length_append]; omega
        · intro i hi; rcases mem_symmDiffSorted hi with hiL | hiR
          · exact let ⟨hivc, hpos⟩ := hside_var g.lhs (Or.inl rfl) fL hL_vars i hiL; ⟨hivc, Or.inr hpos⟩
          · exact let ⟨hivc, hpos⟩ := hside_var g.rhs (Or.inr rfl) fR hR_vars i hiR; ⟨hivc, Or.inr hpos⟩
        · intro z hz; rw [eval_combineXorForm hlx fL fR z, hL_ev z hz, hR_ev z hz]
          have hw_eq : w = C.varCount + j := (Nat.add_sub_of_le hvc).symm; rw [hw_eq]
          have hge := evalB2Gates_lookup_gate C.gates (padInput C.varCount z) hj
            (by rw [padInput_length]; exact hltL.trans_eq hw_eq) (by rw [padInput_length]; exact hltR.trans_eq hw_eq)
          rw [padInput_length] at hge; exact hge.symm
        · intro _; have hw_eq : w = C.varCount + j := (Nat.add_sub_of_le hvc).symm
          refine ⟨j, hj, hw_eq, gL ++ gR, rfl, fun k hk => ?_⟩
          rcases List.mem_cons.mp hk with rfl | hk_tail
          · exact ⟨hj, by omega, hw_eq ▸ hwu1, Or.inl hw_eq.symm⟩
          · have hchild : ∀ {w0 : Nat} {f0 : XorForm} {gs0 : List Nat},
                w0 < w → xorSubtree? C w0 = some (f0, gs0) → (g.lhs = w0 ∨ g.rhs = w0) →
                (∀ x ∈ gs0, x ∈ gL ++ gR) → k ∈ gs0 →
                k < C.gates.length ∧ C.varCount + k ≤ w ∧ wireUses C (C.varCount + k) = 1 ∧
                  (C.varCount + k = w ∨ ∃ p ∈ j :: (gL ++ gR), k < p ∧ ∃ hp : p < C.gates.length,
                    (C.gates[p]'hp).lhs = C.varCount + k ∨ (C.gates[p]'hp).rhs = C.varCount + k) := by
              intro w0 f0 gs0 hw0 hsub0 hpar hsub_mem hk0
              obtain ⟨_, _, _, _, hlt0, hge0⟩ := ih w0 hw0 hsub0
              have hw0_ge : C.varCount ≤ w0 := by by_contra hlt; rw [hlt0 (Nat.lt_of_not_le hlt)] at hk0; cases hk0
              obtain ⟨_, _, hw0_eq, _, _, hmem0⟩ := hge0 hw0_ge; obtain ⟨hk_len, hk_le, hk_wu, hroot⟩ := hmem0 k hk0
              refine ⟨hk_len, Nat.le_trans hk_le (Nat.le_of_lt hw0), hk_wu, Or.inr ?_⟩
              rcases hroot with hroot | ⟨p, hp_mem, hkp, hp_len, hpin_p⟩
              · exact ⟨j, List.mem_cons_self, by omega, hj,
                  hpar.elim (fun hgl => Or.inl (hgl.trans hroot.symm)) (fun hgr => Or.inr (hgr.trans hroot.symm))⟩
              · exact ⟨p, List.mem_cons_of_mem _ (hsub_mem p hp_mem), hkp, hp_len, hpin_p⟩
            exact (List.mem_append.mp hk_tail).elim
              (hchild hltL hL (Or.inl rfl) fun x => List.mem_append_left _)
              (hchild hltR hR (Or.inr rfl) fun x => List.mem_append_right _)

/-- Non-empty gate trace in `xorSubtree? C w` implies `C.varCount ≤ w`. -/
theorem xorSubtree_mem_ge_varCount {C : B2Circuit} {w : Nat} {f : XorForm} {gs : List Nat}
    (hsub : xorSubtree? C w = some (f, gs)) {k : Nat} (hk : k ∈ gs) : C.varCount ≤ w := by
  by_contra hlt
  rw [(xorSubtree_spec C w hsub).2.2.2.2.1 (Nat.lt_of_not_le hlt)] at hk
  cases hk

/-- Two distinct gates referencing wire `w` witness `2 ≤ wireUses C w`. -/
theorem gate_uses_wire_gt_one {C : B2Circuit} {p₁ p₂ : Nat}
    (hp₁ : p₁ < C.gates.length) (hp₂ : p₂ < C.gates.length) (hne : p₁ ≠ p₂) {w : Nat}
    (h1 : (C.gates[p₁]'hp₁).lhs = w ∨ (C.gates[p₁]'hp₁).rhs = w)
    (h2 : (C.gates[p₂]'hp₂).lhs = w ∨ (C.gates[p₂]'hp₂).rhs = w) :
    2 ≤ wireUses C w := by
  have hsplit_sum : ∀ {i j : Nat} (hi : i < C.gates.length) (hj : j < C.gates.length), i < j →
      ((if (C.gates[i]'hi).lhs = w then 1 else 0) + (if (C.gates[i]'hi).rhs = w then 1 else 0)) +
      ((if (C.gates[j]'hj).lhs = w then 1 else 0) + (if (C.gates[j]'hj).rhs = w then 1 else 0)) ≤
      (C.gates.map fun g => (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)).sum := by
    intro i j hi hj hij
    have hsp1 : C.gates = C.gates.take j ++ (C.gates[j]'hj) :: C.gates.drop (j + 1) := by
      have h := List.take_append_drop j C.gates
      rw [List.drop_eq_getElem_cons hj] at h; exact h.symm
    have hti : i < (C.gates.take j).length := by rw [List.length_take_of_le (Nat.le_of_lt hj)]; exact hij
    have hi_take : C.gates[i]'hi ∈ C.gates.take j := by rw [← List.getElem_take (h := hti)]; exact List.getElem_mem hti
    have hle1 : (if (C.gates[i]'hi).lhs = w then 1 else 0) + (if (C.gates[i]'hi).rhs = w then 1 else 0) ≤
        ((C.gates.take j).map fun g => (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨_, hi_take, rfl⟩)
    conv_rhs => rw [hsp1, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  dsimp only [wireUses]
  have h1_ge : 1 ≤ (if (C.gates[p₁]'hp₁).lhs = w then 1 else 0) + (if (C.gates[p₁]'hp₁).rhs = w then 1 else 0) := by
    rcases h1 with h | h <;> simp [h]
  have h2_ge : 1 ≤ (if (C.gates[p₂]'hp₂).lhs = w then 1 else 0) + (if (C.gates[p₂]'hp₂).rhs = w then 1 else 0) := by
    rcases h2 with h | h <;> simp [h]
  rcases Nat.lt_or_gt.mp hne with hij | hji
  · have := hsplit_sum hp₁ hp₂ hij; omega
  · have := hsplit_sum hp₂ hp₁ hji; omega

private theorem xorSubtree_linear_chain (C : B2Circuit) :
    ∀ (N w₁ w₂ : Nat), w₁ + w₂ ≤ N →
      ∀ {f₁ gs₁ f₂ gs₂ k}, xorSubtree? C w₁ = some (f₁, gs₁) → xorSubtree? C w₂ = some (f₂, gs₂) →
        k ∈ gs₁ → k ∈ gs₂ → (w₁ - C.varCount) ∈ gs₂ ∨ (w₂ - C.varCount) ∈ gs₁ := by
  intro N; induction N with
  | zero =>
      intro w₁ w₂ hN f₁ gs₁ f₂ gs₂ k h1 _ hk1 hk2
      have hw1 : w₁ = 0 := by omega
      subst hw1
      have hvc := xorSubtree_mem_ge_varCount h1 hk1
      obtain ⟨_, _, _, _, _, hmem1⟩ := (xorSubtree_spec C 0 h1).2.2.2.2.2 hvc
      have := (hmem1 k hk1).2.1; have hk0 : k = 0 := by omega
      have hvc0 : 0 - C.varCount = 0 := by omega
      subst hk0; rw [hvc0]; exact Or.inl hk2
  | succ N ih =>
      intro w₁ w₂ hN f₁ gs₁ f₂ gs₂ k h1 h2 hk1 hk2
      have hvc1 := xorSubtree_mem_ge_varCount h1 hk1; have hvc2 := xorSubtree_mem_ge_varCount h2 hk2
      obtain ⟨_, _, _, _, _, hmem₁⟩ := (xorSubtree_spec C w₁ h1).2.2.2.2.2 hvc1
      obtain ⟨_, _, _, _, _, hmem₂⟩ := (xorSubtree_spec C w₂ h2).2.2.2.2.2 hvc2
      obtain ⟨_, _, _, hroot₁⟩ := hmem₁ k hk1; obtain ⟨_, _, _, hroot₂⟩ := hmem₂ k hk2
      rcases hroot₁ with _ | ⟨p₁, hp₁_mem, _, _, _⟩; · exact Or.inl ((by omega : w₁ - C.varCount = k) ▸ hk2)
      rcases hroot₂ with _ | ⟨_, _, _, _, _⟩; · exact Or.inr ((by omega : w₂ - C.varCount = k) ▸ hk1)
      obtain ⟨hjj1, _, _, gL1, gR1, _, _, hltL1, hltR1, hL1, hR1, _, hgs1_eq⟩ := xorSubtree_unfold_gate hvc1 h1
      have hk1_tail : k ∈ gL1 ++ gR1 := by
        rw [hgs1_eq] at hk1; rcases List.mem_cons.mp hk1 with _ | hk_t
        · have := (hmem₁ p₁ hp₁_mem).2.1; omega
        · exact hk_t
      have step_child : ∀ {c : Nat} {fc : XorForm} {gc : List Nat}, c < w₁ → xorSubtree? C c = some (fc, gc) →
          ((C.gates[w₁ - C.varCount]'hjj1).lhs = c ∨ (C.gates[w₁ - C.varCount]'hjj1).rhs = c) →
          (∀ x ∈ gc, x ∈ gs₁) → k ∈ gc → (w₁ - C.varCount) ∈ gs₂ ∨ (w₂ - C.varCount) ∈ gs₁ := by
        intro c fc gc hc_lt hc_sub hpar hgc_sub hkc
        rcases ih c w₂ (by omega) hc_sub h2 hkc hk2 with hc_in_2 | hw2_in_c
        · have hvc_c := xorSubtree_mem_ge_varCount hc_sub hkc
          obtain ⟨jc, _, hc_eq, _, hgc_eq, _⟩ := (xorSubtree_spec C c hc_sub).2.2.2.2.2 hvc_c
          have hjc_mem : jc ∈ gs₂ := (by omega : jc = c - C.varCount) ▸ hc_in_2
          obtain ⟨_, _, hwu_c, hroot_c⟩ := hmem₂ jc hjc_mem
          rcases hroot_c with _ | ⟨pc, hpc_mem, _, hpc_len, hpin_pc⟩
          · exact Or.inr ((by omega : w₂ - C.varCount = jc) ▸ hgc_sub _ (by rw [hgc_eq]; exact List.mem_cons_self))
          · by_cases heq_pj : pc = w₁ - C.varCount
            · exact Or.inl (heq_pj ▸ hpc_mem)
            · have h2le := gate_uses_wire_gt_one hjj1 hpc_len (Ne.symm heq_pj) hpar (hc_eq ▸ hpin_pc)
              rw [hc_eq, hwu_c] at h2le; omega
        · exact Or.inr (hgc_sub _ hw2_in_c)
      exact (List.mem_append.mp hk1_tail).elim
        (step_child hltL1 hL1 (Or.inl rfl) fun x hx => by
          rw [hgs1_eq]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx))
        (step_child hltR1 hR1 (Or.inr rfl) fun x hx => by
          rw [hgs1_eq]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hx))

private theorem xorGate_children_disjoint {C : B2Circuit} (hred : C.Reduced) {j : Nat}
    (hj : j < C.gates.length) {fL fR : XorForm} {gL gR : List Nat}
    (hwL : (C.gates[j]'hj).lhs < C.varCount + j) (hwR : (C.gates[j]'hj).rhs < C.varCount + j)
    (hL : xorSubtree? C (C.gates[j]'hj).lhs = some (fL, gL))
    (hR : xorSubtree? C (C.gates[j]'hj).rhs = some (fR, gR)) : List.Disjoint gL gR := by
  intro k hkL hkR; set g := C.gates[j]'hj; have hne_lr := (hred j hj).2.1
  have hside : ∀ {wA wB : Nat} {fA fB : XorForm} {gA gB : List Nat}, wA ≠ wB → wB < C.varCount + j →
      xorSubtree? C wA = some (fA, gA) → xorSubtree? C wB = some (fB, gB) → (g.lhs = wA ∨ g.rhs = wA) →
      k ∈ gA → wA - C.varCount ∈ gB → False := by
    intro wA wB fA fB gA gB hne _ hA hB hpinA hkA hmA
    have hvcA := xorSubtree_mem_ge_varCount hA hkA; have hvcB := xorSubtree_mem_ge_varCount hB hmA
    obtain ⟨_, _, _, _, _, hmB⟩ := (xorSubtree_spec C wB hB).2.2.2.2.2 hvcB
    obtain ⟨_, _, hwuA, hrootA⟩ := hmB (wA - C.varCount) hmA
    rcases hrootA with _ | ⟨p, hp_mem, _, hp, hpin_p⟩
    · exact hne (by omega)
    · have hp_le := (hmB p hp_mem).2.1
      have h2le := gate_uses_wire_gt_one hj hp (by omega) hpinA ((Nat.add_sub_of_le hvcA) ▸ hpin_p)
      have : wireUses C wA = 1 := (Nat.add_sub_of_le hvcA) ▸ hwuA; omega
  exact (xorSubtree_linear_chain C (g.lhs + g.rhs) g.lhs g.rhs (Nat.le_refl _) hL hR hkL hkR).elim
    (hside hne_lr hwR hL hR (Or.inl rfl) hkL) (hside (Ne.symm hne_lr) hwL hR hL (Or.inr rfl) hkR)

private theorem xorSubtree_nodup {C : B2Circuit} (hred : C.Reduced) :
    ∀ (w : Nat) {f : XorForm} {gs : List Nat}, xorSubtree? C w = some (f, gs) → gs.Nodup := by
  intro w; induction w using Nat.strong_induction_on with
  | h w ih =>
      intro f gs hsub; rcases Nat.lt_or_ge w C.varCount with hvc | hvc
      · rw [xorSubtree_unfold] at hsub; simp only [hvc, ↓reduceIte] at hsub
        injection hsub with hfgs; cases hfgs; exact List.nodup_nil
      · obtain ⟨hj, _, _, gL, gR, _, _, hltL, hltR, hL, hR, _, hgs_eq⟩ := xorSubtree_unfold_gate hvc hsub
        subst hgs_eq; set j := w - C.varCount; set g := C.gates[j]'hj
        have hdisj := xorGate_children_disjoint hred hj (by rw [Nat.add_sub_of_le hvc]; exact hltL)
          (by rw [Nat.add_sub_of_le hvc]; exact hltR) hL hR
        have hj_not_app : j ∉ gL ++ gR := fun hm => (List.mem_append.mp hm).elim
          (fun hm => by obtain ⟨_, _, _, _, _, hml⟩ := (xorSubtree_spec C g.lhs hL).2.2.2.2.2
                          (xorSubtree_mem_ge_varCount hL hm); have := (hml j hm).2.1; omega)
          (fun hm => by obtain ⟨_, _, _, _, _, hmr⟩ := (xorSubtree_spec C g.rhs hR).2.2.2.2.2
                          (xorSubtree_mem_ge_varCount hR hm); have := (hmr j hm).2.1; omega)
        exact List.nodup_cons.mpr ⟨hj_not_app, List.Nodup.append (ih _ hltL hL) (ih _ hltR hR) hdisj⟩

/-- Soundness, sorted support, gate-exclusivity, and evaluation invariant for `xorCone?`. -/
theorem xorCone_spec {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    {j : Nat} (hj : j < C.gates.length) {f : XorForm} {gs : List Nat}
    (hcone : xorCone? C j = some (f, gs)) :
    f.supp.Pairwise (· < ·) ∧ f.supp.length ≤ gs.length + 2 ∧ gs.Nodup ∧
    (∀ i ∈ f.supp, i < C.varCount ∧ 0 < trueWireUses C i) ∧
    (∀ z : Word, z.length = C.varCount →
      evalXorForm f z = OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z)) (C.varCount + j)) ∧
    (∀ k ∈ gs, k < j ∧ wireUses C (C.varCount + k) = 1 ∧ ∃ p ∈ j :: gs, k < p ∧
      ∃ hp : p < C.gates.length, (C.gates[p]'hp).lhs = C.varCount + k ∨ (C.gates[p]'hp).rhs = C.varCount + k) := by
  dsimp only [xorCone?] at hcone; rw [List.getElem?_eq_getElem hj] at hcone; dsimp only at hcone
  set g := C.gates[j]'hj
  by_cases hlx : g.op.isLinearXor = true
  swap; · simp only [hlx, Bool.false_eq_true, ↓reduceIte] at hcone; cases hcone
  simp only [hlx, ↓reduceIte] at hcone
  cases hL : xorSubtree? C g.lhs with
  | none => rw [hL] at hcone; cases hcone
  | some pL => rcases pL with ⟨fL, gL⟩; cases hR : xorSubtree? C g.rhs with
    | none => rw [hL, hR] at hcone; cases hcone
    | some pR =>
        rcases pR with ⟨fR, gR⟩; rw [hL, hR] at hcone; injection hcone with hfgs
        have hf_eq : f = combineXorForm g.op fL fR := (congrArg Prod.fst hfgs).symm
        have hgs_eq : gs = gL ++ gR := (congrArg Prod.snd hfgs).symm
        subst hf_eq; subst hgs_eq
        obtain ⟨hL_pw, _, hL_vars, hL_ev, _, _⟩ := xorSubtree_spec C g.lhs hL
        obtain ⟨hR_pw, _, hR_vars, hR_ev, _, _⟩ := xorSubtree_spec C g.rhs hR
        have hgw := hwf.2 ⟨j, hj⟩; dsimp only at hgw
        have hdisj := xorGate_children_disjoint hred hj hgw.1 hgw.2 hL hR
        refine ⟨symmDiffSorted_sorted hL_pw hR_pw, ?_,
          List.Nodup.append (xorSubtree_nodup hred g.lhs hL) (xorSubtree_nodup hred g.rhs hR) hdisj, ?_, ?_, ?_⟩
        · dsimp only [combineXorForm]; have := length_symmDiffSorted_le fL.supp fR.supp
          simp only [List.length_append]; omega
        · intro i hi; exact (mem_symmDiffSorted hi).elim
            (fun h => let ⟨hivc, hc⟩ := hL_vars i h
              ⟨hivc, hc.elim (fun ⟨_, heq⟩ => trueWireUses_pos_of_linearXor_pin hj hlx (Or.inl heq.symm)) id⟩)
            (fun h => let ⟨hivc, hc⟩ := hR_vars i h
              ⟨hivc, hc.elim (fun ⟨_, heq⟩ => trueWireUses_pos_of_linearXor_pin hj hlx (Or.inr heq.symm)) id⟩)
        · intro z hz; rw [eval_combineXorForm hlx fL fR z, hL_ev z hz, hR_ev z hz]
          have hge := evalB2Gates_lookup_gate C.gates (padInput C.varCount z) hj
            (by rw [padInput_length]; exact hgw.1) (by rw [padInput_length]; exact hgw.2)
          rw [padInput_length] at hge; exact hge.symm
        · intro k hk
          have hside : ∀ {w0 : Nat} {f0 : XorForm} {gs0 : List Nat}, w0 < C.varCount + j →
              xorSubtree? C w0 = some (f0, gs0) → (g.lhs = w0 ∨ g.rhs = w0) →
              (∀ x ∈ gs0, x ∈ gL ++ gR) → k ∈ gs0 →
              k < j ∧ wireUses C (C.varCount + k) = 1 ∧ ∃ p ∈ j :: (gL ++ gR), k < p ∧
                ∃ hp : p < C.gates.length, (C.gates[p]'hp).lhs = C.varCount + k ∨
                  (C.gates[p]'hp).rhs = C.varCount + k := by
            intro w0 f0 gs0 hw0 hsub0 hpar hsub_mem hk0
            obtain ⟨_, _, _, _, _, hm0⟩ := (xorSubtree_spec C w0 hsub0).2.2.2.2.2
              (xorSubtree_mem_ge_varCount hsub0 hk0)
            obtain ⟨_, hk_le, hk_wu, hroot⟩ := hm0 k hk0; refine ⟨by omega, hk_wu, ?_⟩
            rcases hroot with hroot | ⟨p, hp_mem, hkp, hp_len, hpin_p⟩
            · exact ⟨j, List.mem_cons_self, by omega, hj,
                hpar.elim (fun hgl => Or.inl (hgl.trans hroot.symm)) (fun hgr => Or.inr (hgr.trans hroot.symm))⟩
            · exact ⟨p, List.mem_cons_of_mem _ (hsub_mem p hp_mem), hkp, hp_len, hpin_p⟩
          exact (List.mem_append.mp hk).elim
            (hside hgw.1 hL (Or.inl rfl) fun x => List.mem_append_left _)
            (hside hgw.2 hR (Or.inr rfl) fun x => List.mem_append_right _)

/-- Insert `x` into a strictly descending list, deduplicating. -/
def insertDescUnique (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      if x > y then x :: y :: ys
      else if x = y then y :: ys
      else y :: insertDescUnique x ys

/-- Deduplicate and sort a list of gate indices into strictly descending order. -/
def sortDescUnique (xs : List Nat) : List Nat :=
  xs.foldr insertDescUnique []

private theorem mem_insertDescUnique {x a : Nat} {ys : List Nat} :
    a ∈ insertDescUnique x ys ↔ a = x ∨ a ∈ ys := by
  induction ys with
  | nil => simp [insertDescUnique]
  | cons y ys ih =>
      dsimp only [insertDescUnique]
      split_ifs with hxy heq
      · simp [List.mem_cons]
      · subst heq; simp only [List.mem_cons]; tauto
      · simp only [List.mem_cons, ih]; tauto

private theorem insertDescUnique_pairwise {x : Nat} {ys : List Nat}
    (h : ys.Pairwise (· > ·)) : (insertDescUnique x ys).Pairwise (· > ·) := by
  induction ys with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
      dsimp only [insertDescUnique]
      obtain ⟨hy_lt, hys⟩ := List.pairwise_cons.mp h
      split_ifs with hxy heq
      · refine List.pairwise_cons.mpr ⟨fun a ha => ?_, h⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hxy
        · exact Nat.lt_trans (hy_lt a ha') hxy
      · exact h
      · refine List.pairwise_cons.mpr ⟨fun a ha => ?_, ih hys⟩
        rcases mem_insertDescUnique.mp ha with rfl | ha'
        · omega
        · exact hy_lt a ha'

/-- Strict descending order and membership preservation for `sortDescUnique`. -/
theorem sortDescUnique_spec (xs : List Nat) :
    (sortDescUnique xs).Pairwise (· > ·) ∧ (∀ x, x ∈ sortDescUnique xs ↔ x ∈ xs) := by
  induction xs with
  | nil => exact ⟨List.Pairwise.nil, fun _ => Iff.rfl⟩
  | cons x xs ih =>
      dsimp only [sortDescUnique] at ih ⊢
      refine ⟨insertDescUnique_pairwise ih.1, fun a => ?_⟩
      rw [List.foldr_cons, mem_insertDescUnique, ih.2, List.mem_cons]

/-- Length preservation of `sortDescUnique` on `Nodup` lists. -/
theorem sortDescUnique_length_of_nodup {xs : List Nat} (hnd : xs.Nodup) :
    (sortDescUnique xs).length = xs.length := by
  have hnd' : (sortDescUnique xs).Nodup :=
    List.Pairwise.imp (fun {a b} (h : a > b) => Nat.ne_of_gt h) (sortDescUnique_spec xs).1
  have h1 := nodup_subset_length_le hnd' fun x hx => (sortDescUnique_spec xs).2 x |>.mp hx
  have h2 := nodup_subset_length_le hnd fun x hx => (sortDescUnique_spec xs).2 x |>.mpr hx
  omega

/-- Descending list `S` of gate indices `< C.gates.length` whose wires are referenced ONLY by gates
strictly inside `S` (and never by `C.out`), so dropping elements of `S` in order hits `wireUses = 0`
at each step. -/
def ClosedDeadSuffix (C : B2Circuit) (S : List Nat) : Prop :=
  S.Pairwise (· > ·) ∧
  (∀ k ∈ S, k < C.gates.length) ∧
  (∀ k ∈ S, (∀ neg, C.out ≠ .wire (C.varCount + k) neg) ∧
    (∀ p (hp : p < C.gates.length),
      ((C.gates[p]'hp).lhs = C.varCount + k ∨ (C.gates[p]'hp).rhs = C.varCount + k) → p ∈ S))

/-- Drop gates `S` in descending order, guarding each step by `wireUses = 0` and bounds so
preservation lemmas hold unconditionally. -/
def dropDeadGates (C : B2Circuit) : List Nat → B2Circuit
  | [] => C
  | k :: ks =>
      let C' := if wireUses C (C.varCount + k) == 0 && decide (k < C.gates.length) then
        C.dropUnusedGate k else C
      dropDeadGates C' ks

/-- Unconditional `varCount`, `size`, `WellFormed`, `activeVars`, `IsU2`, and `eval`
preservation for `dropDeadGates`. -/
theorem dropDeadGates_preserves (C : B2Circuit) (S : List Nat) (hwf : C.WellFormed) :
    let C' := dropDeadGates C S
    C'.varCount = C.varCount ∧
    C'.size ≤ C.size ∧
    C'.WellFormed ∧
    (∀ i ∈ activeVars C', i ∈ activeVars C) ∧
    (C.IsU2 → C'.IsU2) ∧
    (∀ z : Word, z.length = C.varCount → C'.eval z = C.eval z) := by
  induction S generalizing C with
  | nil => exact ⟨rfl, Nat.le_refl _, hwf, fun _ h => h, id, fun _ _ => rfl⟩
  | cons k ks ih =>
      dsimp only [dropDeadGates]
      by_cases hcond : (wireUses C (C.varCount + k) == 0 && decide (k < C.gates.length)) = true
      · simp only [hcond, ↓reduceIte]
        have hwu0 : wireUses C (C.varCount + k) = 0 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hcond).1
        have hk : k < C.gates.length := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).2
        have hwf1 : (C.dropUnusedGate k).WellFormed :=
          C.removeGate_wellFormed hwf hk (rep := .const false) rfl
        have hsub1 : ∀ i ∈ activeVars (C.dropUnusedGate k), i ∈ activeVars C :=
          activeVars_subset_removeGate hk (fun _ _ h => by cases h)
        have hsz1 : (C.dropUnusedGate k).size + 1 = C.size := C.removeGate_size hk _
        rcases ih (C.dropUnusedGate k) hwf1 with ⟨hvc2, hsz2, hwf2, hsub2, hu2, hev2⟩
        exact ⟨hvc2, by dsimp only [B2Circuit.size] at hsz1 hsz2 ⊢; omega, hwf2,
          fun i hi => hsub1 i (hsub2 i hi), fun hu => hu2 (removeGate_isU2 hk (.const false) hu),
          fun z hz => (hev2 z hz).trans (C.dropUnusedGate_eval hwf hk hwu0 z hz)⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact ih C hwf

/-- Head gate index of a `ClosedDeadSuffix` has zero `wireUses`. -/
theorem closedDeadSuffix_head_wireUses {C : B2Circuit} {k : Nat} {ks : List Nat}
    (hwf : C.WellFormed) (hcds : ClosedDeadSuffix C (k :: ks)) : wireUses C (C.varCount + k) = 0 := by
  rcases hcds with ⟨hpw, _, hclosed⟩
  have hk_lt := (List.pairwise_cons.mp hpw).1; obtain ⟨hout_ne, hgates⟩ := hclosed k List.mem_cons_self
  have hsum : (C.gates.map fun g =>
      (if g.lhs = C.varCount + k then 1 else 0) + (if g.rhs = C.varCount + k then 1 else 0)).sum = 0 :=
    sum_map_eq_zero_of_all _ _ fun g hg => by
      rcases List.mem_iff_getElem.mp hg with ⟨p, hp, rfl⟩
      have hgw := hwf.2 ⟨p, hp⟩; dsimp only at hgw
      have hneL : (C.gates[p]'hp).lhs ≠ C.varCount + k := fun heq =>
        (List.mem_cons.mp (hgates p hp (Or.inl heq))).elim (fun _ => by omega) (fun hm => by have := hk_lt p hm; omega)
      have hneR : (C.gates[p]'hp).rhs ≠ C.varCount + k := fun heq =>
        (List.mem_cons.mp (hgates p hp (Or.inr heq))).elim (fun _ => by omega) (fun hm => by have := hk_lt p hm; omega)
      simp [hneL, hneR]
  dsimp only [wireUses]; rw [hsum, Nat.zero_add]; cases ho : C.out with
  | const _ => rfl
  | wire idx neg =>
      have hne : idx ≠ C.varCount + k := fun heq => hout_ne neg (ho.trans (congrArg (B2Out.wire · neg) heq))
      simp [hne]

/-- Dropping the head of a `ClosedDeadSuffix` preserves `ClosedDeadSuffix` for the tail. -/
theorem closedDeadSuffix_tail {C : B2Circuit} {k : Nat} {ks : List Nat}
    (hwf : C.WellFormed) (hcds : ClosedDeadSuffix C (k :: ks)) : ClosedDeadSuffix (C.dropUnusedGate k) ks := by
  have hzg := wireUses_eq_zero_gates (closedDeadSuffix_head_wireUses hwf hcds)
  rcases hcds with ⟨hpw, hlen, hclosed⟩
  have hk_lt := (List.pairwise_cons.mp hpw).1; have hk_len := hlen k List.mem_cons_self
  refine ⟨(List.pairwise_cons.mp hpw).2, fun k' hk' => ?_, fun k' hk' => ?_⟩
  · have := hlen k' (List.mem_cons_of_mem _ hk'); have := hk_lt k' hk'
    dsimp only [B2Circuit.dropUnusedGate, B2Circuit.removeGate]
    rw [List.length_append, List.length_take_of_le (Nat.le_of_lt hk_len), List.length_map, List.length_drop]; omega
  · have hk'_lt := hk_lt k' hk'; obtain ⟨hout', hgates'⟩ := hclosed k' (List.mem_cons_of_mem _ hk')
    refine ⟨fun neg h => ?_, fun p hp hor => ?_⟩
    · dsimp only [B2Circuit.dropUnusedGate, B2Circuit.removeGate] at h
      cases ho : C.out with
      | const _ => rw [ho] at h; cases h
      | wire idx sgn =>
          rw [ho] at h; dsimp only [substWireInOut] at h
          by_cases heq : idx = C.varCount + k
          · simp only [heq, ↓reduceIte, B2Out.applyNeg] at h; cases h
          · simp only [heq, ↓reduceIte] at h; injection h with hidx _
            have hid : idx = C.varCount + k' := by split_ifs at hidx <;> omega
            exact hout' sgn (ho.trans (by rw [hid]))
    · dsimp only [B2Circuit.dropUnusedGate, B2Circuit.removeGate] at hp ⊢
      by_cases hpk : p < k
      · have hg_eq : ((C.dropUnusedGate k).gates[p]'hp) = C.gates[p]'(Nat.lt_trans hpk hk_len) := by
          dsimp only [B2Circuit.dropUnusedGate, B2Circuit.removeGate]
          rw [List.getElem_append_left (by rw [List.length_take_of_le (Nat.le_of_lt hk_len)]; exact hpk),
            List.getElem_take]
        rw [hg_eq] at hor
        exact (List.mem_cons.mp (hgates' p (Nat.lt_trans hpk hk_len) hor)).elim (fun _ => by omega) id
      · have htk_len : (C.gates.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk_len)
        have hp1_len : p + 1 < C.gates.length := by
          rw [List.length_append, htk_len, List.length_map, List.length_drop] at hp; omega
        have hg_eq : ((C.dropUnusedGate k).gates[p]'hp) =
            substWireInGate (C.varCount + k) (.const false) (C.gates[p + 1]'hp1_len) := by
          dsimp only [B2Circuit.dropUnusedGate, B2Circuit.removeGate]
          rw [List.getElem_append_right (by omega), List.getElem_map, List.getElem_drop]; congr 2; rw [htk_len]; omega
        have hnz := hzg _ (List.getElem_mem hp1_len)
        rw [hg_eq] at hor; dsimp only [substWireInGate, B2Circuit.dropUnusedGate, B2Circuit.removeGate] at hor
        simp [hnz.1, hnz.2] at hor
        have hor' : (C.gates[p + 1]'hp1_len).lhs = C.varCount + k' ∨
            (C.gates[p + 1]'hp1_len).rhs = C.varCount + k' :=
          hor.elim (fun hL => Or.inl (by split_ifs at hL <;> omega))
            (fun hR => Or.inr (by split_ifs at hR <;> omega))
        exact (List.mem_cons.mp (hgates' (p + 1) hp1_len hor')).elim (fun _ => by omega)
          fun hm => by have := hk_lt (p + 1) hm; omega

/-- Exact size reduction `(dropDeadGates C S).size + S.length = C.size` under `ClosedDeadSuffix`. -/
theorem dropDeadGates_size_of_closed (C : B2Circuit) (S : List Nat) (hwf : C.WellFormed)
    (hcds : ClosedDeadSuffix C S) : (dropDeadGates C S).size + S.length = C.size := by
  induction S generalizing C with
  | nil => simp [dropDeadGates]
  | cons k ks ih =>
      have hk_len := hcds.2.1 k List.mem_cons_self
      have hwu0 := closedDeadSuffix_head_wireUses hwf hcds
      dsimp only [dropDeadGates]; simp only [hwu0, beq_self_eq_true, hk_len, decide_true, Bool.and_self, ↓reduceIte]
      have hih := ih (C.dropUnusedGate k) (C.removeGate_wellFormed hwf hk_len (rep := .const false) rfl)
        (closedDeadSuffix_tail hwf hcds)
      have hsz1 := C.removeGate_size hk_len (.const false)
      dsimp only [B2Circuit.size, B2Circuit.dropUnusedGate] at hsz1 hih ⊢; simp only [List.length_cons]; omega

/-- Build a minimal `(supp.length - 1)`-gate `XOR`/`XNOR` chain starting at gate index `base`
for `supp = a :: b :: rest` and polarity `const`. -/
def buildXorChainAux (accWire nextIdx : Nat) : List Nat → List B2Gate
  | [] => []
  | r :: rs => ⟨B2Op.xorOp, accWire, r⟩ :: buildXorChainAux nextIdx (nextIdx + 1) rs

/-- Canonical `(f.supp.length - 1)`-gate XOR chain realizing `f` when `2 ≤ f.supp.length`. -/
def buildXorChain (base : Nat) (f : XorForm) : List B2Gate :=
  match f.supp with
  | a :: b :: rest =>
      ⟨if f.const then B2Op.xnorOp else B2Op.xorOp, a, b⟩ ::
        buildXorChainAux base (base + 1) rest
  | _ => []

private theorem buildXorChainAux_length (aw ni : Nat) (rs : List Nat) :
    (buildXorChainAux aw ni rs).length = rs.length := by
  induction rs generalizing aw ni with
  | nil => rfl
  | cons r rs ih => simp [buildXorChainAux, ih]

/-- Length identity `(buildXorChain base f).length + 1 = f.supp.length` when `2 ≤ f.supp.length`. -/
theorem buildXorChain_length (base : Nat) (f : XorForm) (h : 2 ≤ f.supp.length) :
    (buildXorChain base f).length + 1 = f.supp.length := by
  rcases f with ⟨supp, c⟩
  rcases supp with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at h
  simp [buildXorChain, buildXorChainAux_length]

private theorem buildXorChainAux_spec (n : Nat) (rest : List Nat) (z : Word) (_hz : z.length = n) :
    ∀ (aw ni : Nat) (vals : Word),
      (∀ r ∈ rest, r < n) → aw < vals.length → n ≤ vals.length → ni = vals.length →
      (∀ i < n, OracleCircuit.lookup vals i = z.getD i false) →
      let aux := buildXorChainAux aw ni rest
      (∀ (idx : Nat) (hi : idx < aux.length),
        let g := aux[idx]'hi; g.lhs < vals.length + idx ∧ g.rhs < vals.length + idx ∧
        (∀ w < n, (g.lhs = w ∨ g.rhs = w) → w = aw ∨ w ∈ rest) ∧ g.op.isLinearXor = true) ∧
      OracleCircuit.lookup (evalB2Gates aux vals)
          (if rest.isEmpty then aw else vals.length + rest.length - 1) =
        xor (OracleCircuit.lookup vals aw) (evalXorList rest z) := by
  induction rest with
  | nil => exact fun _ _ _ _ _ _ _ _ => ⟨fun _ hi => by simp [buildXorChainAux] at hi,
      by simp [buildXorChainAux, evalB2Gates, evalXorList]⟩
  | cons r rs ih =>
      intro aw ni vals hr_lt haw hvc_len hni hagree; subst hni
      have hr_vc := hr_lt r List.mem_cons_self; let g0 : B2Gate := ⟨B2Op.xorOp, aw, r⟩
      let vals' := vals ++ [g0.op.eval (OracleCircuit.lookup vals aw) (OracleCircuit.lookup vals r)]
      have hv'_len : vals'.length = vals.length + 1 := by simp [vals']
      have hih := ih vals.length vals'.length vals' (fun x hx => hr_lt x (List.mem_cons_of_mem _ hx))
        (by omega) (by omega) rfl fun i hi => by
          rw [lookup_append_left_lt (Nat.lt_of_lt_of_le hi hvc_len), hagree i hi]
      have hch : buildXorChainAux vals.length (vals.length + 1) rs =
          buildXorChainAux vals.length vals'.length rs := by rw [hv'_len]
      refine ⟨fun idx hi => ?_, ?_⟩
      · cases idx with
        | zero => dsimp only [buildXorChainAux]; exact ⟨haw, Nat.lt_of_lt_of_le hr_vc hvc_len, fun _ _ hor =>
            hor.elim (fun h => Or.inl h.symm) (fun h => Or.inr (h ▸ List.mem_cons_self)), rfl⟩
        | succ idx' =>
            dsimp only [buildXorChainAux] at hi; rw [List.length_cons] at hi
            have hi' : idx' < (buildXorChainAux vals.length vals'.length rs).length := by
              rw [buildXorChainAux_length]; rw [buildXorChainAux_length] at hi; omega
            have hsub := hih.1 idx' hi'; simp only [buildXorChainAux, List.getElem_cons_succ, hch]
            exact ⟨Nat.lt_of_lt_of_eq hsub.1 (by omega), Nat.lt_of_lt_of_eq hsub.2.1 (by omega),
              fun w hw hor => (hsub.2.2.1 w hw hor).elim (fun _ => by omega)
                (fun hm => Or.inr (List.mem_cons_of_mem _ hm)), hsub.2.2.2⟩
      · dsimp only [buildXorChainAux, evalB2Gates]
        rw [show (if (r :: rs).isEmpty then aw else vals.length + (r :: rs).length - 1) =
            if rs.isEmpty then vals.length else vals'.length + rs.length - 1 from by
              cases rs <;> (simp [vals']; try omega), hch, hih.2, evalXorList_cons]
        have hv0_eq : OracleCircuit.lookup vals' vals.length = xor (OracleCircuit.lookup vals aw) (z.getD r false) := by
          dsimp only [vals', g0]; rw [lookup_append_singleton_eq rfl, hagree r hr_vc]
          cases OracleCircuit.lookup vals aw <;> cases z.getD r false <;> rfl
        dsimp only [vals', g0] at hv0_eq ⊢; rw [hv0_eq]
        cases OracleCircuit.lookup vals aw <;> cases z.getD r false <;> cases evalXorList rs z <;> rfl

/-- Well-formedness and semantic correctness of `buildXorChain`. -/
theorem buildXorChain_spec (C : B2Circuit) (f : XorForm) (hf2 : 2 ≤ f.supp.length)
    (hvars : ∀ i ∈ f.supp, i < C.varCount) :
    let gs := buildXorChain C.varCount f
    (∀ idx (hi : idx < gs.length), (gs[idx]'hi).lhs < C.varCount + idx ∧ (gs[idx]'hi).rhs < C.varCount + idx ∧
      (∀ w < C.varCount, ((gs[idx]'hi).lhs = w ∨ (gs[idx]'hi).rhs = w) → w ∈ f.supp) ∧
      (gs[idx]'hi).op.isLinearXor = true) ∧
    (∀ z : Word, z.length = C.varCount →
      OracleCircuit.lookup (evalB2Gates gs (padInput C.varCount z)) (C.varCount + gs.length - 1) =
        evalXorForm f z) := by
  rcases f with ⟨supp, c⟩; rcases supp with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> try (simp at hf2; done)
  have ha_vc := hvars a List.mem_cons_self; have hb_vc := hvars b (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨fun idx hi => ?_, fun z hz => ?_⟩
  · cases idx with
    | zero => dsimp only [buildXorChain]; exact ⟨ha_vc, hb_vc, fun _ _ hor => hor.elim
        (fun h => h ▸ List.mem_cons_self) (fun h => h ▸ List.mem_cons_of_mem _ List.mem_cons_self), by cases c <;> rfl⟩
    | succ idx' =>
        dsimp only [buildXorChain] at hi ⊢; rw [List.length_cons] at hi
        have hi' : idx' < (buildXorChainAux C.varCount (C.varCount + 1) rest).length := by
          rw [buildXorChainAux_length]; rw [buildXorChainAux_length] at hi; omega
        let valsRep := List.replicate (C.varCount + 1) false
        have hr := (buildXorChainAux_spec C.varCount rest (List.replicate C.varCount false) (by simp)
          C.varCount (C.varCount + 1) valsRep
          (fun r hr => hvars r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
          (by simp [valsRep]) (by simp [valsRep]) (by simp [valsRep])
          (fun i hiv => by dsimp only [valsRep, OracleCircuit.lookup]; simp [hiv])).1 idx' hi'
        simp only [List.getElem_cons_succ, valsRep, List.length_replicate] at hr ⊢
        exact ⟨by omega, by omega, fun w hw hor => (hr.2.2.1 w hw hor).elim (fun _ => by omega)
          (fun hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)), hr.2.2.2⟩
  · dsimp only [buildXorChain, evalB2Gates]
    let vals0 := padInput C.varCount z; have hv0_len : vals0.length = C.varCount := padInput_length _ _
    let g0 : B2Gate := ⟨if c then B2Op.xnorOp else B2Op.xorOp, a, b⟩
    let vals1 := vals0 ++ [g0.op.eval (OracleCircuit.lookup vals0 a) (OracleCircuit.lookup vals0 b)]
    have hv1_len : vals1.length = C.varCount + 1 := by rw [List.length_append, List.length_singleton, hv0_len]
    have haux2 := (buildXorChainAux_spec C.varCount rest z hz C.varCount (C.varCount + 1) vals1
      (fun r hr => hvars r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))) (by omega) (by omega) hv1_len.symm
      (fun i hi => by rw [lookup_append_left_lt (hv0_len ▸ hi), lookup_padInput z hi]
                      dsimp only [OracleCircuit.lookup]; simp [hz ▸ hi])).2
    rw [hv1_len] at haux2
    rw [show C.varCount + (g0 :: buildXorChainAux C.varCount (C.varCount + 1) rest).length - 1 =
        if rest.isEmpty then C.varCount else C.varCount + 1 + rest.length - 1 from by
          rw [List.length_cons, buildXorChainAux_length]; cases rest <;> (simp; try omega)]
    dsimp only [vals1, g0, vals0] at haux2 ⊢; rw [haux2]
    have hv0_eq : OracleCircuit.lookup (padInput C.varCount z ++
        [(if c then B2Op.xnorOp else B2Op.xorOp).eval (OracleCircuit.lookup (padInput C.varCount z) a)
          (OracleCircuit.lookup (padInput C.varCount z) b)]) C.varCount =
        xor c (xor (z.getD a false) (z.getD b false)) := by
      rw [lookup_append_singleton_eq hv0_len, lookup_padInput z ha_vc, lookup_padInput z hb_vc]
      have ha_g : OracleCircuit.lookup z a = z.getD a false := by dsimp only [OracleCircuit.lookup]; simp [hz ▸ ha_vc]
      have hb_g : OracleCircuit.lookup z b = z.getD b false := by dsimp only [OracleCircuit.lookup]; simp [hz ▸ hb_vc]
      rw [ha_g, hb_g]; cases c <;> cases z.getD a false <;> cases z.getD b false <;> rfl
    rw [hv0_eq]; dsimp only [evalXorForm]; rw [evalXorList_cons, evalXorList_cons]
    cases c <;> cases z.getD a false <;> cases z.getD b false <;> cases evalXorList rest z <;> rfl

/-- Prepend gates `gs` at the front of `C`, shifting every internal gate wire `≥ C.varCount`
up by `gs.length`. -/
def prependGates (C : B2Circuit) (gs : List B2Gate) : B2Circuit :=
  let m := gs.length
  let sh : Nat → Nat := fun w => if w < C.varCount then w else w + m
  ⟨C.varCount, gs ++ C.gates.map (fun g => ⟨g.op, sh g.lhs, sh g.rhs⟩),
    match C.out with
    | .const b => .const b
    | .wire idx neg => .wire (sh idx) neg⟩

/-- Unconditional preservation of `varCount`, `size`, `WellFormed`, wire values, and explicit
`activeVars` union bound for `prependGates` (without requiring `gs` variables to be active in `C`). -/
theorem prependGates_spec_general (C : B2Circuit) (gs : List B2Gate) (hwf : C.WellFormed)
    (hgs : ∀ idx (hi : idx < gs.length), (gs[idx]'hi).lhs < C.varCount + idx ∧
      (gs[idx]'hi).rhs < C.varCount + idx) :
    let C' := prependGates C gs
    C'.varCount = C.varCount ∧ C'.size = C.size + gs.length ∧ C'.WellFormed ∧
    (∀ i ∈ activeVars C', i ∈ activeVars C ∨ ∃ g ∈ gs, g.lhs = i ∨ g.rhs = i) ∧
    (∀ z : Word, z.length = C.varCount → C'.eval z = C.eval z) ∧
    (∀ z : Word, z.length = C.varCount → ∀ w, w < C.varCount + C.gates.length →
      OracleCircuit.lookup (evalB2Gates C'.gates (padInput C'.varCount z))
          (if w < C.varCount then w else w + gs.length) =
        OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z)) w) := by
  let m := gs.length; let sh : Nat → Nat := fun w => if w < C.varCount then w else w + m
  have hsh_lt : ∀ {w k : Nat}, w < C.varCount + k → sh w < C.varCount + (m + k) := fun hw => by
    dsimp only [sh]; split_ifs <;> omega
  have hwf_new : (prependGates C gs).WellFormed := by
    apply B2Circuit.wellFormed_of_forall
    · dsimp only [prependGates]; rw [List.length_append, List.length_map]
      cases ho : C.out with
      | const _ => rfl
      | wire idx _ =>
          have hco := hwf.1; rw [ho] at hco; simp only [B2Out.valid, decide_eq_true_eq] at hco ⊢; exact hsh_lt hco
    · intro i hi; dsimp only [prependGates] at hi ⊢; rw [List.length_append, List.length_map] at hi
      by_cases him : i < m
      · rw [List.getElem_append_left him]; exact hgs i him
      · have hi_c : i - m < C.gates.length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt him), List.getElem_map]
        have hg := hwf.2 ⟨i - m, hi_c⟩; dsimp only at hg ⊢
        have hl := hsh_lt hg.1; have hr := hsh_lt hg.2
        have hix : C.varCount + (m + (i - m)) = C.varCount + i := by omega
        rw [hix] at hl hr; exact ⟨hl, hr⟩
  have hsub : ∀ i ∈ activeVars (prependGates C gs),
      i ∈ activeVars C ∨ ∃ g ∈ gs, g.lhs = i ∨ g.rhs = i := by
    intro i hi; rcases List.mem_filter.mp hi with ⟨hir, hwu_new⟩
    have hi_lt : i < C.varCount := List.mem_range.mp hir
    simp only [decide_eq_true_eq] at hwu_new
    by_cases h_in_gs : ∃ g ∈ gs, g.lhs = i ∨ g.rhs = i
    · exact Or.inr h_in_gs
    · left; refine List.mem_filter.mpr ⟨List.mem_range.mpr hi_lt, decide_eq_true ?_⟩
      have hs1 := sum_map_eq_zero_of_all gs (fun g =>
          (if opReadsLeft g.op && g.lhs == i then 1 else 0) +
          (if opReadsRight g.op && g.rhs == i then 1 else 0)) fun g hg => by
        simp [beq_false_of_ne fun h => h_in_gs ⟨g, hg, Or.inl h⟩,
              beq_false_of_ne fun h => h_in_gs ⟨g, hg, Or.inr h⟩]
      have hsh_beq : ∀ w, (sh w == i) = (w == i) := fun w => by
        dsimp only [sh]; by_cases h : w < C.varCount
        · simp [h]
        · simp only [h, ↓reduceIte, beq_false_of_ne (by omega : w + m ≠ i), beq_false_of_ne (by omega : w ≠ i)]
      have hmap_eq : ((C.gates.map fun g : B2Gate => B2Gate.mk g.op (sh g.lhs) (sh g.rhs)).map fun g =>
          (if opReadsLeft g.op && g.lhs == i then 1 else 0) +
          (if opReadsRight g.op && g.rhs == i then 1 else 0)) =
          (C.gates.map fun g => (if opReadsLeft g.op && g.lhs == i then 1 else 0) +
            (if opReadsRight g.op && g.rhs == i then 1 else 0)) := by
        rw [List.map_map]; apply List.map_congr_left; intro g _
        dsimp only [Function.comp_def]; rw [hsh_beq, hsh_beq]
      have hout_eq : (match (match C.out with
          | B2Out.const b => B2Out.const b | B2Out.wire idx neg => B2Out.wire (sh idx) neg) with
          | B2Out.const _ => 0 | B2Out.wire idx _ => if idx = i then 1 else 0) =
          (match C.out with | B2Out.const _ => 0 | B2Out.wire idx _ => if idx = i then 1 else 0) := by
        cases C.out with
        | const _ => rfl
        | wire idx _ =>
            dsimp only [sh]; by_cases hlt : idx < C.varCount
            · simp only [hlt, ↓reduceIte]
            · simp only [hlt, ↓reduceIte, show idx + m ≠ i by omega, show idx ≠ i by omega]
      dsimp only [trueWireUses, prependGates] at hwu_new ⊢
      rw [List.map_append, List.sum_append, hs1, Nat.zero_add] at hwu_new; change _ + _ > 0 at hwu_new
      rw [show (List.map (fun g : B2Gate => B2Gate.mk g.op (sh g.lhs) (sh g.rhs)) C.gates |>.map _) = _ from hmap_eq,
        hout_eq] at hwu_new; exact hwu_new
  have hev_wires : ∀ (z : Word), z.length = C.varCount → ∀ (k : Nat) (_ : k ≤ C.gates.length),
      let pfx' := evalB2Gates (gs ++ (C.gates.take k).map fun g => ⟨g.op, sh g.lhs, sh g.rhs⟩) (padInput C.varCount z)
      let pfx := evalB2Gates (C.gates.take k) (padInput C.varCount z)
      pfx'.length = C.varCount + m + k ∧ pfx.length = C.varCount + k ∧
      ∀ w < C.varCount + k, OracleCircuit.lookup pfx' (sh w) = OracleCircuit.lookup pfx w := by
    intro z _ k; induction k with
    | zero =>
        intro _
        simp only [List.take_zero, List.map_nil, List.append_nil, evalB2Gates_length, padInput_length,
          Nat.add_zero]
        refine ⟨rfl, rfl, fun w hw => ?_⟩
        rw [show sh w = w by simp only [sh, hw, ↓reduceIte],
          evalB2Gates_prefix gs (padInput C.varCount z) (by rw [padInput_length]; exact hw)]
        rfl
    | succ k ih =>
        intro hk; have hk0 : k < C.gates.length := by omega
        rcases ih (by omega) with ⟨hl1, hl2, hagree⟩
        set v₁ := evalB2Gates (gs ++ (C.gates.take k).map fun g => ⟨g.op, sh g.lhs, sh g.rhs⟩) (padInput C.varCount z)
        set v₂ := evalB2Gates (C.gates.take k) (padInput C.varCount z)
        let g := C.gates[k]'hk0; have hg := hwf.2 ⟨k, hk0⟩
        have hpfx1 : evalB2Gates (gs ++ (C.gates.take (k + 1)).map fun g => ⟨g.op, sh g.lhs, sh g.rhs⟩)
            (padInput C.varCount z) =
            v₁ ++ [g.op.eval (OracleCircuit.lookup v₁ (sh g.lhs)) (OracleCircuit.lookup v₁ (sh g.rhs))] := by
          rw [List.take_succ_eq_append_getElem hk0, List.map_append, List.map_singleton,
            ← List.append_assoc, evalB2Gates_append]; rfl
        have hpfx2 : evalB2Gates (C.gates.take (k + 1)) (padInput C.varCount z) =
            v₂ ++ [g.op.eval (OracleCircuit.lookup v₂ g.lhs) (OracleCircuit.lookup v₂ g.rhs)] := by
          rw [List.take_succ_eq_append_getElem hk0, evalB2Gates_append]; rfl
        dsimp only; rw [hpfx1, hpfx2]
        refine ⟨by rw [List.length_append, List.length_singleton, hl1]; omega,
          by rw [List.length_append, List.length_singleton, hl2]; omega, fun w hw => ?_⟩
        by_cases hlast : w = C.varCount + k
        · subst hlast
          have hshw : sh (C.varCount + k) = C.varCount + m + k := by
            dsimp only [sh]; simp only [show ¬ C.varCount + k < C.varCount by omega, ↓reduceIte]; omega
          rw [hshw, lookup_append_singleton_eq hl1, lookup_append_singleton_eq hl2,
            hagree g.lhs hg.1, hagree g.rhs hg.2]
        · have hlt : w < C.varCount + k := by omega
          rw [lookup_append_left_lt (by rw [hl1]; exact (hsh_lt hlt).trans_eq (by omega)),
            lookup_append_left_lt (hl2 ▸ hlt)]; exact hagree w hlt
  refine ⟨rfl, by dsimp only [B2Circuit.size, prependGates]; rw [List.length_append, List.length_map, Nat.add_comm],
    hwf_new, hsub, fun z hz => ?_, fun z hz w hw => ?_⟩
  · rcases hev_wires z hz C.gates.length (Nat.le_refl _) with ⟨_, _, hagree⟩
    rw [List.take_length] at hagree; dsimp only [B2Circuit.eval, prependGates]
    cases ho : C.out with
    | const _ => rfl
    | wire idx _ =>
        have hco := hwf.1; rw [ho] at hco; simp only [B2Out.valid, decide_eq_true_eq] at hco
        dsimp only [B2Out.eval]; rw [hagree idx hco]
  · have hall := hev_wires z hz C.gates.length (Nat.le_refl _); rw [List.take_length] at hall; exact hall.2.2 w hw

/-- Preservation of `varCount`, `WellFormed`, `activeVars`, and wire values for `prependGates`. -/
theorem prependGates_spec (C : B2Circuit) (gs : List B2Gate) (hwf : C.WellFormed)
    (hgs : ∀ idx (hi : idx < gs.length), (gs[idx]'hi).lhs < C.varCount + idx ∧
      (gs[idx]'hi).rhs < C.varCount + idx)
    (hgs_vars : ∀ g ∈ gs, ∀ w < C.varCount, (g.lhs = w ∨ g.rhs = w) → 0 < trueWireUses C w) :
    let C' := prependGates C gs
    C'.varCount = C.varCount ∧ C'.size = C.size + gs.length ∧ C'.WellFormed ∧
    (∀ i ∈ activeVars C', i ∈ activeVars C) ∧ (∀ z : Word, z.length = C.varCount → C'.eval z = C.eval z) ∧
    (∀ z : Word, z.length = C.varCount → ∀ w, w < C.varCount + C.gates.length →
      OracleCircuit.lookup (evalB2Gates C'.gates (padInput C'.varCount z))
          (if w < C.varCount then w else w + gs.length) =
        OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z)) w) := by
  obtain ⟨h1, h2, h3, hsub, h5, h6⟩ := prependGates_spec_general C gs hwf hgs
  refine ⟨h1, h2, h3, fun i hi => ?_, h5, h6⟩
  rcases hsub i hi with hmem | ⟨g, hg, hor⟩
  · exact hmem
  · have hi_vc : i < C.varCount := by have := (List.mem_filter.mp hi).1; rw [List.mem_range] at this; exact h1 ▸ this
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hi_vc, decide_eq_true (hgs_vars g hg i hi_vc hor)⟩

/-- Predicate stating that every pure-`⊕` cone in `C` is non-constant (`|I| ≥ 2`) and minimal
size (`gs.length + 1 = f.supp.length - 1`). -/
def XorNormalized (C : B2Circuit) : Prop :=
  ∀ j, j < C.gates.length → ∀ f gs, xorCone? C j = some (f, gs) →
    2 ≤ f.supp.length ∧ gs.length + 1 = f.supp.length - 1

/-- Check whether gate `j` has a non-minimal or degenerate pure-`⊕` cone (`[CK14-E1]` Rule (5)). -/
def normalizeXorAt? (C : B2Circuit) (j : Nat) : Option B2Circuit :=
  match xorCone? C j with
  | none => none
  | some (f, gs) =>
      if f.supp.length = 0 then
        some (C.removeGate j (.const f.const))
      else if h1 : f.supp.length = 1 then
        let i := f.supp[0]'(by omega)
        some (C.removeGate j (.wire i f.const))
      else if f.supp.length < gs.length + 2 then
        let chain := buildXorChain C.varCount f
        let m := chain.length
        let C₁ := prependGates C chain
        let C₂ := C₁.removeGate (m + j) (.wire (C.varCount + m - 1) false)
        let S := (sortDescUnique gs).map (· + m)
        some (dropDeadGates C₂ S)
      else
        none

/-- One Rule (5) normalization step on the first non-minimal pure-`⊕` cone gate. -/
def normalizeXorStep (C : B2Circuit) : Option B2Circuit :=
  (List.range C.gates.length).findSome? (normalizeXorAt? C)

private theorem closedDeadSuffix_removeGate_of_prepend {C : B2Circuit} (hwf : C.WellFormed)
    (hred : C.Reduced) {j : Nat} (hj : j < C.gates.length) {f : XorForm} {gs : List Nat}
    (hcone : xorCone? C j = some (f, gs)) {chain : List B2Gate}
    (hchain : ∀ idx (hi : idx < chain.length), (chain[idx]'hi).lhs < C.varCount + idx ∧
      (chain[idx]'hi).rhs < C.varCount + idx) (_hm_pos : 0 < chain.length) :
    let m := chain.length
    ClosedDeadSuffix ((prependGates C chain).removeGate (m + j) (.wire (C.varCount + m - 1) false))
      ((sortDescUnique gs).map (· + m)) := by
  obtain ⟨_, _, _, _, _, hmem_gs⟩ := xorCone_spec hwf hred hj hcone
  let m := chain.length; let C₁ := prependGates C chain; let rep := B2Out.wire (C.varCount + m - 1) false
  let C₂ := C₁.removeGate (m + j) rep; let dead := sortDescUnique gs; have hd_spec := sortDescUnique_spec gs
  have hmem_dead : ∀ k ∈ dead, k ∈ gs := fun k hk => (hd_spec.2 k).mp hk
  have huniq_use : ∀ k ∈ gs, ∀ (neg : Bool), C.out ≠ .wire (C.varCount + k) neg := fun k hk neg hco => by
    obtain ⟨_, hwu, p, _, _, hp, hpin⟩ := hmem_gs k hk
    have hle : (if (C.gates[p]'hp).lhs = C.varCount + k then 1 else 0) +
        (if (C.gates[p]'hp).rhs = C.varCount + k then 1 else 0) ≤
        (C.gates.map fun g =>
          (if g.lhs = C.varCount + k then 1 else 0) + (if g.rhs = C.varCount + k then 1 else 0)).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨C.gates[p]'hp, List.getElem_mem hp, rfl⟩)
    rcases hpin with h | h <;> simp only [h, ↓reduceIte] at hle
    all_goals (dsimp only [wireUses] at hwu; rw [hco] at hwu; simp only [↓reduceIte] at hwu; omega)
  have huniq_gate : ∀ k ∈ gs, ∀ q (hq : q < C.gates.length),
      ((C.gates[q]'hq).lhs = C.varCount + k ∨ (C.gates[q]'hq).rhs = C.varCount + k) →
      q ≤ j ∧ (q < j → q ∈ gs) := by
    intro k hk q hq hpin_q; obtain ⟨_, _, p, hp_mem, _, hp, hpin_p⟩ := hmem_gs k hk
    have hp_eq : p = q := by by_contra hne; have := gate_uses_wire_gt_one hp hq hne hpin_p hpin_q; omega
    subst hp_eq; exact (List.mem_cons.mp hp_mem).elim (fun h => h ▸ ⟨Nat.le_refl _, fun h' => by omega⟩)
      fun hm => ⟨Nat.le_of_lt (hmem_gs p hm).1, fun _ => hm⟩
  refine ⟨List.pairwise_map.mpr (List.Pairwise.imp (fun {a b} (h : a > b) => Nat.add_lt_add_right h m) hd_spec.1),
    fun k' hk' => ?_, fun k' hk' => ?_⟩
  · rcases List.mem_map.mp hk' with ⟨k, hk, rfl⟩; have := (hmem_gs k (hmem_dead k hk)).1
    dsimp only [C₂, B2Circuit.removeGate, C₁, prependGates]
    rw [List.length_append, List.length_take_of_le (by rw [List.length_append, List.length_map]; omega),
      List.length_map, List.length_drop, List.length_append, List.length_map]; omega
  · rcases List.mem_map.mp hk' with ⟨k, hk, rfl⟩; have hk_gs := hmem_dead k hk; have hkj := (hmem_gs k hk_gs).1
    refine ⟨fun neg hout => ?_, fun q hq hor => ?_⟩
    · dsimp only [C₂, B2Circuit.removeGate, C₁, prependGates] at hout
      cases ho : C.out with
      | const _ => rw [ho] at hout; cases hout
      | wire idx sgn =>
          rw [ho] at hout; dsimp only [substWireInOut] at hout; let idx1 := if idx < C.varCount then idx else idx + m
          change (if idx1 = C.varCount + (m + j) then rep.applyNeg sgn
            else B2Out.wire (if idx1 < C.varCount + (m + j) then idx1 else idx1 - 1) sgn) =
            B2Out.wire (C.varCount + (k + m)) neg at hout
          by_cases heq : idx1 = C.varCount + (m + j)
          · simp only [heq, ↓reduceIte, rep, B2Out.applyNeg] at hout; injection hout with hidx _; omega
          · simp only [heq, ↓reduceIte] at hout; injection hout with hidx _
            have hid_eq : idx1 = C.varCount + (k + m) := by split_ifs at hidx <;> omega
            have hidx_k : idx = C.varCount + k := by dsimp only [idx1] at hid_eq; split_ifs at hid_eq <;> omega
            exact huniq_use k hk_gs sgn (ho.trans (by rw [hidx_k]))
    · have hc1_len : C₁.gates.length = m + C.gates.length := by
        dsimp only [C₁, prependGates]; rw [List.length_append, List.length_map]
      have htk_len : (C₁.gates.take (m + j)).length = m + j := List.length_take_of_le (by omega)
      dsimp only [C₂, B2Circuit.removeGate] at hq hor
      let gs2 := C₁.gates.take (m + j) ++
        (C₁.gates.drop (m + j + 1)).map (substWireInGate (C.varCount + (m + j)) rep)
      change q < gs2.length at hq
      change (gs2[q]'hq).lhs = C.varCount + (k + m) ∨ (gs2[q]'hq).rhs = C.varCount + (k + m) at hor
      let shG := fun g : B2Gate => B2Gate.mk g.op
        (if g.lhs < C.varCount then g.lhs else g.lhs + m) (if g.rhs < C.varCount then g.rhs else g.rhs + m)
      have hc1_get : ∀ i (hi : i < C₁.gates.length), C₁.gates[i]'hi =
          if h : i < m then chain[i]'h else shG (C.gates[i - m]'(by dsimp only [m] at h; omega)) := by
        intro i hi; dsimp only [C₁, prependGates]; by_cases h : i < m
        · simp only [h, ↓reduceDIte]; exact List.getElem_append_left (by dsimp only [m] at h; exact h)
        · simp only [h, ↓reduceDIte]; let cg := chain ++ C.gates.map shG
          have hi' : i < cg.length := by simpa [cg, C₁, prependGates] using hi
          have hcg : cg[i]'hi' = shG (C.gates[i - m]'(by dsimp only [m] at h; omega)) := by
            dsimp only [cg]; rw [List.getElem_append_right (by dsimp only [m] at h; omega), List.getElem_map]
          exact hcg
      by_cases hqm : q < m
      · have hs1 : gs2[q]'hq = C₁.gates[q]'(by omega) := by
          dsimp only [gs2]; rw [List.getElem_append_left (by rw [htk_len]; omega), List.getElem_take]
        rw [hs1, hc1_get q (by omega)] at hor; simp only [hqm, ↓reduceDIte] at hor
        have := hchain q hqm; omega
      · by_cases hqj : q < m + j
        · have hqm_c : q - m < C.gates.length := by omega
          have hs1 : gs2[q]'hq = C₁.gates[q]'(by omega) := by
            dsimp only [gs2]; rw [List.getElem_append_left (by rw [htk_len]; exact hqj), List.getElem_take]
          rw [hs1, hc1_get q (by omega)] at hor; simp only [hqm, ↓reduceDIte] at hor
          have hor_c : (C.gates[q - m]'hqm_c).lhs = C.varCount + k ∨
              (C.gates[q - m]'hqm_c).rhs = C.varCount + k := hor.elim
            (fun hL => Or.inl (by dsimp only [shG] at hL; split_ifs at hL <;> omega))
            (fun hR => Or.inr (by dsimp only [shG] at hR; split_ifs at hR <;> omega))
          exact List.mem_map.mpr
            ⟨q - m, (hd_spec.2 (q - m)).mpr ((huniq_gate k hk_gs (q - m) hqm_c hor_c).2 (by omega)), by omega⟩
        · have hqp1_c : q + 1 - m < C.gates.length := by
            dsimp only [gs2] at hq
            rw [List.length_append, htk_len, List.length_map, List.length_drop, hc1_len] at hq; omega
          have hqp1_lt : q + 1 < C₁.gates.length := by omega
          have hs1 : gs2[q]'hq = substWireInGate (C.varCount + (m + j)) rep (C₁.gates[q + 1]'hqp1_lt) := by
            dsimp only [gs2]
            rw [List.getElem_append_right (by rw [htk_len]; exact Nat.le_of_not_lt hqj),
              List.getElem_map, List.getElem_drop]; congr 2; rw [htk_len]; omega
          rw [hs1, hc1_get (q + 1) hqp1_lt] at hor; simp only [show ¬ q + 1 < m by omega, ↓reduceDIte] at hor
          have hnot_c : ¬ ((C.gates[q + 1 - m]'hqp1_c).lhs = C.varCount + k ∨
              (C.gates[q + 1 - m]'hqp1_c).rhs = C.varCount + k) := fun h => by
            have := (huniq_gate k hk_gs (q + 1 - m) hqp1_c h).1; omega
          have hpin_sh : ∀ w, (if (if w < C.varCount then w else w + m) = C.varCount + (m + j) then
              C.varCount + m - 1 else if (if w < C.varCount then w else w + m) < C.varCount + (m + j) then
                (if w < C.varCount then w else w + m) else (if w < C.varCount then w else w + m) - 1) =
              C.varCount + (k + m) → w = C.varCount + k := fun w hw => by split_ifs at hw <;> omega
          exfalso; rcases hor with hL | hR
          · dsimp only [substWireInGate, rep, shG] at hL; exact hnot_c (Or.inl (hpin_sh _ hL))
          · dsimp only [substWireInGate, rep, shG] at hR; exact hnot_c (Or.inr (hpin_sh _ hR))

/-- Correctness and strict size decrease of one `[CK14-E1]` Rule (5) `normalizeXorStep`. -/
theorem normalizeXorStep_spec {C C' : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    (hstep : normalizeXorStep C = some C') :
    C'.varCount = C.varCount ∧ C'.size < C.size ∧ (∀ i ∈ activeVars C', i ∈ activeVars C) ∧
    C'.WellFormed ∧ (C.IsU2 → C'.IsU2) ∧ (∀ z : Word, z.length = C.varCount → C'.eval z = C.eval z) := by
  dsimp only [normalizeXorStep] at hstep
  obtain ⟨j, hj_mem, hsome⟩ := List.exists_of_findSome?_eq_some hstep
  have hj : j < C.gates.length := List.mem_range.mp hj_mem
  dsimp only [normalizeXorAt?] at hsome; cases hcone : xorCone? C j with
  | none => rw [hcone] at hsome; cases hsome
  | some p =>
      rcases p with ⟨f, gs⟩; rw [hcone] at hsome
      obtain ⟨_, _, hnd_gs, hvars, hev_cone, _⟩ := xorCone_spec hwf hred hj hcone
      have hgate_rep : ∀ (rep : B2Out),
          (∀ z : Word, z.length = C.varCount →
            rep.eval (evalB2Gates (C.gates.take j) (padInput C.varCount z)) = evalXorForm f z) →
          ∀ z : Word, z.length = C.varCount →
            rep.eval (evalB2Gates (C.gates.take j) (padInput C.varCount z)) =
              (C.gates[j]'hj).op.eval
                (OracleCircuit.lookup (evalB2Gates (C.gates.take j) (padInput C.varCount z)) (C.gates[j]'hj).lhs)
                (OracleCircuit.lookup (evalB2Gates (C.gates.take j) (padInput C.varCount z)) (C.gates[j]'hj).rhs) := by
        intro rep hrep z hz; rw [hrep z hz, hev_cone z hz]; have hgw := hwf.2 ⟨j, hj⟩
        have hlu := evalB2Gates_lookup_gate C.gates (padInput C.varCount z) hj
          (by rw [padInput_length]; exact hgw.1) (by rw [padInput_length]; exact hgw.2)
        rw [padInput_length] at hlu; rw [hlu]
        have hpfx : ∀ w < C.varCount + j,
            OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z)) w =
            OracleCircuit.lookup (evalB2Gates (C.gates.take j) (padInput C.varCount z)) w := fun w hw => by
          conv_lhs => rw [← List.take_append_drop j C.gates, evalB2Gates_append]
          rw [evalB2Gates_prefix (C.gates.drop j) _ (by
            rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt hj)]; exact hw)]
        rw [hpfx _ hgw.1, hpfx _ hgw.2]
      by_cases hf0 : f.supp.length = 0
      · simp only [hf0, ↓reduceIte] at hsome; injection hsome with hC'; subst hC'
        have hsz := C.removeGate_size hj (.const f.const); have hnil := List.eq_nil_of_length_eq_zero hf0
        exact ⟨rfl, by omega, activeVars_subset_removeGate hj (fun _ _ h => by cases h),
          C.removeGate_wellFormed hwf hj rfl, removeGate_isU2 hj (.const f.const),
          C.removeGate_eval hwf hj rfl (hgate_rep _ fun _ _ => by simp [evalXorForm, hnil, evalXorList, B2Out.eval])⟩
      · simp only [hf0, ↓reduceIte] at hsome; by_cases hf1 : f.supp.length = 1
        · simp only [hf1, ↓reduceDIte] at hsome; injection hsome with hC'; subst hC'
          let i := f.supp[0]'(by omega); obtain ⟨hi_vc, hi_wu⟩ := hvars i (List.getElem_mem (by omega))
          have hsz := C.removeGate_size hj (.wire i f.const)
          have hfs : f.supp = [i] := List.ext_getElem (by simp [hf1]) fun | 0, _, _ => rfl
          have hval : (B2Out.wire i f.const).valid (C.varCount + j) = true := by
            simpa [B2Out.valid] using Nat.lt_of_lt_of_le hi_vc (Nat.le_add_right _ _)
          exact ⟨rfl, by dsimp only [i] at hsz; omega,
            activeVars_subset_removeGate hj (fun _ _ h => by
              injection h with hw _; subst hw; exact ⟨by omega, fun _ => hi_wu⟩),
            C.removeGate_wellFormed hwf hj hval, removeGate_isU2 hj (.wire i f.const),
            C.removeGate_eval hwf hj hval (hgate_rep _ fun z hz => by
              dsimp only [B2Out.eval, evalXorForm]
              rw [evalB2Gates_prefix _ _ (by rw [padInput_length]; exact hi_vc), lookup_padInput z hi_vc, hfs]
              simp only [evalXorList, List.foldr, Bool.xor_false]
              have hg_eq : z.getD i false = OracleCircuit.lookup z i := by
                dsimp only [OracleCircuit.lookup]; simp [hz ▸ hi_vc]
              rw [hg_eq]; cases OracleCircuit.lookup z i <;> cases f.const <;> rfl)⟩
        · simp only [hf1, ↓reduceDIte] at hsome; by_cases hlt_g : f.supp.length < gs.length + 2
          swap; · simp only [hlt_g, ↓reduceIte] at hsome; cases hsome
          simp only [hlt_g, ↓reduceIte] at hsome; injection hsome with hC'; subst hC'
          have hf2 : 2 ≤ f.supp.length := by omega
          let chain := buildXorChain C.varCount f; let m := chain.length
          have hm_len : m + 1 = f.supp.length := buildXorChain_length C.varCount f hf2
          have hm_pos : 0 < m := by omega
          obtain ⟨hch_wf, hch_ev⟩ := buildXorChain_spec C f hf2 (fun i hi => (hvars i hi).1)
          have hch_vars : ∀ g ∈ chain, ∀ w < C.varCount, (g.lhs = w ∨ g.rhs = w) → 0 < trueWireUses C w :=
            fun g hg w hw hor => by rcases List.mem_iff_getElem.mp hg with ⟨idx, hi, rfl⟩
                                    exact (hvars w ((hch_wf idx hi).2.2.1 w hw hor)).2
          obtain ⟨h1_vc, h1_sz, h1_wf, h1_av, h1_ev, h1_wires⟩ :=
            prependGates_spec C chain hwf (fun idx hi => ⟨(hch_wf idx hi).1, (hch_wf idx hi).2.1⟩) hch_vars
          let C₁ := prependGates C chain; let rep := B2Out.wire (C.varCount + m - 1) false
          have hmj_lt : m + j < C₁.gates.length := by
            change m + j < C₁.size; have : C₁.size = C.size + m := h1_sz; have : j < C.size := hj; omega
          have hrep_val : rep.valid (C₁.varCount + (m + j)) = true := by
            dsimp only [rep, B2Out.valid]; rw [h1_vc, decide_eq_true_eq]
            exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.add_pos_right C.varCount hm_pos) Nat.one_pos)
              (Nat.add_le_add_left (Nat.le_add_right m j) C.varCount)
          have hrep_ev : ∀ z : Word, z.length = C₁.varCount →
              rep.eval (evalB2Gates (C₁.gates.take (m + j)) (padInput C₁.varCount z)) =
                (C₁.gates[m + j]'hmj_lt).op.eval
                  (OracleCircuit.lookup (evalB2Gates (C₁.gates.take (m + j)) (padInput C₁.varCount z))
                    (C₁.gates[m + j]'hmj_lt).lhs)
                  (OracleCircuit.lookup (evalB2Gates (C₁.gates.take (m + j)) (padInput C₁.varCount z))
                    (C₁.gates[m + j]'hmj_lt).rhs) := by
            intro z hz; have hzc : z.length = C.varCount := h1_vc ▸ hz; dsimp only [rep, B2Out.eval]
            have hprefix_mj : OracleCircuit.lookup (evalB2Gates (C₁.gates.take (m + j)) (padInput C₁.varCount z))
                (C.varCount + m - 1) =
                OracleCircuit.lookup (evalB2Gates chain (padInput C.varCount z)) (C.varCount + m - 1) := by
              have hsp_tk : C₁.gates.take (m + j) = chain ++ ((C₁.gates.take (m + j)).drop m) := by
                have h := List.take_append_drop m (C₁.gates.take (m + j))
                have htm : C₁.gates.take m = chain := by
                  dsimp only [C₁, prependGates]; rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
                rw [List.take_take, Nat.min_eq_left (Nat.le_add_right m j), htm] at h; exact h.symm
              rw [hsp_tk, evalB2Gates_append, h1_vc,
                evalB2Gates_prefix _ _ (by rw [evalB2Gates_length, padInput_length]; omega)]
            rw [hprefix_mj, hch_ev z hzc, Bool.xor_false, hev_cone z hzc]
            have hlu1 := evalB2Gates_lookup_gate C₁.gates (padInput C₁.varCount z) hmj_lt
              (by rw [padInput_length]; exact (h1_wf.2 ⟨m + j, hmj_lt⟩).1)
              (by rw [padInput_length]; exact (h1_wf.2 ⟨m + j, hmj_lt⟩).2)
            rw [padInput_length, h1_vc] at hlu1
            have hmj_w : OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z)) (C.varCount + j) =
                OracleCircuit.lookup (evalB2Gates C₁.gates (padInput C₁.varCount z)) (C₁.varCount + (m + j)) := by
              have hw := h1_wires z hzc (C.varCount + j) (by omega)
              simp only [show ¬ C.varCount + j < C.varCount by omega, ↓reduceIte] at hw
              rw [show C.varCount + j + m = C₁.varCount + (m + j) by omega, h1_vc] at hw; exact hw.symm
            rw [hmj_w]
            have hpfx1 : ∀ w < C₁.varCount + (m + j),
                OracleCircuit.lookup (evalB2Gates C₁.gates (padInput C₁.varCount z)) w =
                OracleCircuit.lookup (evalB2Gates (C₁.gates.take (m + j)) (padInput C₁.varCount z)) w := fun w hw => by
              conv_lhs => rw [← List.take_append_drop (m + j) C₁.gates, evalB2Gates_append]
              rw [evalB2Gates_prefix _ _ (by
                rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt hmj_lt)]; exact hw)]
            have hgw1 := h1_wf.2 ⟨m + j, hmj_lt⟩
            exact hlu1.trans (congrArg₂ (C₁.gates[m + j]'hmj_lt).op.eval (hpfx1 _ hgw1.1) (hpfx1 _ hgw1.2))
          let C₂ := C₁.removeGate (m + j) rep; have h2_wf := C₁.removeGate_wellFormed h1_wf hmj_lt hrep_val
          have h2_sz := C₁.removeGate_size hmj_lt rep
          have h2_av : ∀ i ∈ activeVars C₂, i ∈ activeVars C₁ := activeVars_subset_removeGate hmj_lt fun w _ h => by
            injection h with hw _; subst hw
            exact ⟨by rw [h1_vc]; exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.add_pos_right C.varCount hm_pos)
              Nat.one_pos) (Nat.add_le_add_left (Nat.le_add_right m j) C.varCount),
              fun hw_lt => False.elim (Nat.not_le_of_lt hw_lt (Nat.le_sub_one_of_lt (Nat.lt_add_of_pos_right hm_pos)))⟩
          have h2_ev := C₁.removeGate_eval h1_wf hmj_lt hrep_val hrep_ev
          let S := (sortDescUnique gs).map (· + m)
          have hcds := closedDeadSuffix_removeGate_of_prepend hwf hred hj hcone
            (fun idx hi => ⟨(hch_wf idx hi).1, (hch_wf idx hi).2.1⟩) hm_pos
          obtain ⟨h3_vc, _, h3_wf, h3_av, _, h3_ev⟩ := dropDeadGates_preserves C₂ S h2_wf
          have h3_sz := dropDeadGates_size_of_closed C₂ S h2_wf hcds
          have hS_len : S.length = gs.length := (List.length_map ..).trans (sortDescUnique_length_of_nodup hnd_gs)
          have hsz_lt : (dropDeadGates C₂ S).size < C.size := by
            rw [hS_len] at h3_sz; dsimp only [C₂, C₁, m, B2Circuit.size] at h1_sz h2_sz h3_sz ⊢; omega
          refine ⟨h3_vc.trans h1_vc, hsz_lt,
            fun i hi => h1_av i (h2_av i (h3_av i hi)), h3_wf, fun hu => by
            exfalso
            have hlx : (C.gates[j]'hj).op.isLinearXor = true := by
              dsimp only [xorCone?] at hcone; rw [List.getElem?_eq_getElem hj] at hcone
              by_cases hl : (C.gates[j]'hj).op.isLinearXor = true <;> simp [hl] at hcone; exact hl
            have hu_j := hu (C.gates[j]'hj) (List.getElem_mem hj)
            dsimp only [B2Op.isU2, B2Op.isLinearXor] at hu_j hlx; revert hu_j hlx
            rcases (C.gates[j]'hj).op with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide,
            fun z hz => by rw [h3_ev z (h1_vc ▸ hz), h2_ev z (h1_vc ▸ hz), h1_ev z hz]⟩

/-- Full Chen–Kabanets circuit simplification (`Rules (1)–(4)` + `[CK14-E1]` Rule (5)), bounded by
fuel `k ≤ C.size`. -/
def simplifyCK14Fuel : Nat → B2Circuit → B2Circuit
  | 0, C => simplifyRules14 C
  | k + 1, C =>
      let C₁ := simplifyRules14 C
      match normalizeXorStep C₁ with
      | none => C₁
      | some C₂ => simplifyCK14Fuel k C₂

/-- Canonical Rules (1)–(5) Chen–Kabanets circuit simplification. -/
def simplifyCK14 (C : B2Circuit) : B2Circuit :=
  simplifyCK14Fuel C.size C

/-- **`[CK14-E1]` Rules (1)–(5) Simplification Theorem (`ck14_simplify_spec`):**
For any well-formed `B_2` circuit `C`, `simplifyCK14 C` produces an equivalent circuit satisfying
`Reduced`, `NoRule4Triangles`, and `XorNormalized` (every pure-`⊕` cone has support `|I| ≥ 2` and
minimal size `|T_u| = |I| - 1`), while preserving `varCount` and `IsU2` and never increasing
`size`, `activeVarCount`, or `mu`. -/
theorem simplifyCK14_spec (C : B2Circuit) (hwf : C.WellFormed) :
    let C' := simplifyCK14 C
    C'.varCount = C.varCount ∧ C'.size ≤ C.size ∧ activeVarCount C' ≤ activeVarCount C ∧
    mu C' ≤ mu C ∧ C'.Reduced ∧ NoRule4Triangles C' ∧ XorNormalized C' ∧ C'.WellFormed ∧
    (C.IsU2 → C'.IsU2) ∧ (∀ z : Word, z.length = C.varCount → C'.eval z = C.eval z) := by
  have hfuel : ∀ k (C₀ : B2Circuit), C₀.WellFormed → C₀.size ≤ k →
      let C' := simplifyCK14Fuel k C₀
      C'.varCount = C₀.varCount ∧ C'.size ≤ C₀.size ∧ activeVarCount C' ≤ activeVarCount C₀ ∧
      mu C' ≤ mu C₀ ∧ C'.Reduced ∧ NoRule4Triangles C' ∧ XorNormalized C' ∧ C'.WellFormed ∧
      (C₀.IsU2 → C'.IsU2) ∧ (∀ z : Word, z.length = C₀.varCount → C'.eval z = C₀.eval z) := by
    intro k
    induction k with
    | zero =>
        intro C₀ hwf0 hsz0
        dsimp only [simplifyCK14Fuel]
        rcases simplifyRules14_spec C₀ hwf0 with ⟨hvc, hsz, hav, hmu, hred, hnr, hwf1, hev, hu⟩
        have hxn : XorNormalized (simplifyRules14 C₀) := fun j hj => by
          dsimp only [B2Circuit.size] at hsz hsz0; omega
        exact ⟨hvc, hsz, hav, hmu, hred, hnr, hxn, hwf1, hu, hev⟩
    | succ k ih =>
        intro C₀ hwf0 hsz0
        dsimp only [simplifyCK14Fuel]
        set C₁ := simplifyRules14 C₀
        rcases simplifyRules14_spec C₀ hwf0 with ⟨hvc1, hsz1, hav1, hmu1, hred1, hnr1, hwf1, hev1, hu1⟩
        cases hstep : normalizeXorStep C₁ with
        | none =>
            have hxn1 : XorNormalized C₁ := by
              intro j hj f gs hcone
              have hna : normalizeXorAt? C₁ j = none :=
                List.findSome?_eq_none_iff.mp hstep j (List.mem_range.mpr hj)
              dsimp only [normalizeXorAt?] at hna
              rw [hcone] at hna
              obtain ⟨_, hsupp_le, _, _, _, _⟩ := xorCone_spec hwf1 hred1 hj hcone
              by_cases hf0 : f.supp.length = 0
              · simp [hf0] at hna
              · by_cases hf1 : f.supp.length = 1
                · simp [hf1] at hna
                · by_cases hlt : f.supp.length < gs.length + 2
                  · simp [hf0, hf1, hlt] at hna
                  · exact ⟨by omega, by omega⟩
            exact ⟨hvc1, hsz1, hav1, hmu1, hred1, hnr1, hxn1, hwf1, hu1, hev1⟩
        | some C₂ =>
            rcases normalizeXorStep_spec hwf1 hred1 hstep with ⟨hvc2, hsz2, hsub2, hwf2, hu2, hev2⟩
            have hav2 : activeVarCount C₂ ≤ activeVarCount C₁ := activeVarCount_le_of_subset hsub2
            have hsz_lt : C₂.size < C₀.size := Nat.lt_of_lt_of_le hsz2 hsz1
            have hk2 : C₂.size ≤ k := by dsimp only [B2Circuit.size] at hsz_lt hsz0 ⊢; omega
            rcases ih C₂ hwf2 hk2 with ⟨hvc3, hsz3, hav3, hmu3, hred3, hnr3, hxn3, hwf3, hu3, hev3⟩
            have hmu2 : mu C₂ ≤ mu C₁ := Nat.add_le_add (Nat.le_of_lt hsz2) hav2
            refine ⟨hvc3.trans (hvc2.trans hvc1), le_trans hsz3 (le_trans (Nat.le_of_lt hsz2) hsz1),
              le_trans hav3 (le_trans hav2 hav1), le_trans hmu3 (le_trans hmu2 hmu1),
              hred3, hnr3, hxn3, hwf3, fun hu => hu3 (hu2 (hu1 hu)), fun z hz => by
                rw [hev3 z (hvc2 ▸ hvc1 ▸ hz), hev2 z (hvc1 ▸ hz), hev1 z hz]⟩
  exact hfuel C.size C hwf (Nat.le_refl _)

/-- Explicit 3-variable, 5-gate `XOR` circuit `((x₀ ⊕ x₁) ⊕ x₂) ⊕ (x₀ ⊕ (x₁ ⊕ x₂))` witnessing
`[CK14-E1]`: it is already a fixed point of Rules (1)–(4) (`simplifyRules14`, `size = 5`, `μ = 8 > 4`)
yet computes constant `false` and collapses under Rule (5) (`simplifyCK14`) to `size = 0, μ = 0`. -/
def ck14E1CancellationCircuit : B2Circuit :=
  { varCount := 3
    gates :=
      [ ⟨B2Op.xorOp, 0, 1⟩
      , ⟨B2Op.xorOp, 3, 2⟩
      , ⟨B2Op.xorOp, 1, 2⟩
      , ⟨B2Op.xorOp, 0, 5⟩
      , ⟨B2Op.xorOp, 4, 6⟩ ]
    out := .wire 7 false }

/-- Kernel-checked `decide` proof of **`[CK14-E1]`**: Rules (1)–(4) fail to simplify
`ck14E1CancellationCircuit`, whereas `simplifyCK14` collapses it to constant `false` (`μ = 0`). -/
theorem ck14_e1_rule14_cancellation_witness :
    ck14E1CancellationCircuit.WellFormed ∧
    ck14E1CancellationCircuit.Reduced ∧
    NoRule4Triangles ck14E1CancellationCircuit ∧
    simplifyRules14 ck14E1CancellationCircuit = ck14E1CancellationCircuit ∧
    mu ck14E1CancellationCircuit = 8 ∧
    (∀ b₀ b₁ b₂ : Bool, ck14E1CancellationCircuit.eval [b₀, b₁, b₂] = false) ∧
    simplifyCK14 ck14E1CancellationCircuit = ⟨3, [], .const false⟩ ∧
    mu (simplifyCK14 ck14E1CancellationCircuit) = 0 := by
  have h14 : simplifyRules14 ck14E1CancellationCircuit = ck14E1CancellationCircuit := by decide
  have hstep1 : normalizeXorStep ck14E1CancellationCircuit =
      some (ck14E1CancellationCircuit.removeGate 4 (.const false)) := by decide
  have hnext : simplifyRules14 (ck14E1CancellationCircuit.removeGate 4 (.const false)) =
      ⟨3, [], .const false⟩ := by decide
  have hfinal : simplifyCK14 ck14E1CancellationCircuit = ⟨3, [], .const false⟩ := by
    dsimp only [simplifyCK14, ck14E1CancellationCircuit]
    change simplifyCK14Fuel 5 ck14E1CancellationCircuit = _
    dsimp only [simplifyCK14Fuel]; rw [h14, hstep1]
    dsimp only [simplifyCK14Fuel]; rw [hnext]; decide
  refine ⟨?_, ck14E1CancellationCircuit.simplifyStep_none_reduced (by decide), ?_,
    h14, by decide, fun b₀ b₁ b₂ => by cases b₀ <;> cases b₁ <;> cases b₂ <;> rfl,
    hfinal, by rw [hfinal]; decide⟩
  · apply B2Circuit.wellFormed_of_forall; · decide
    intro i hi; dsimp only [ck14E1CancellationCircuit, List.length] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
      exact of_decide_eq_true rfl
  · intro j hj; dsimp only [ck14E1CancellationCircuit, List.length] at hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
      exact of_decide_eq_true rfl

end Rule5XorNormalization

/-! ## Section 3: Structural Circuit, Consumer, & Indexing Helpers for Shrinkage -/

section ShrinkageHelpers

private theorem activeVars_subset_rule4Loop :
    ∀ (k : Nat) (C : B2Circuit), C.WellFormed → ∀ i ∈ activeVars (rule4Loop k C), i ∈ activeVars C
  | 0, _, _, _, hi => hi
  | k + 1, C, hwf, i, hi => by
      dsimp only [rule4Loop] at hi; cases hs : rule4Step C with
      | none => rw [hs] at hi; exact hi
      | some C₁ =>
          rw [hs] at hi; exact rule4Step_activeVars_subset hwf hs i
            (activeVars_subset_rule4Loop k C₁ (rule4Step_spec hwf hs).2.2.2.2.1 i hi)

private theorem activeVars_subset_simplifyRules14 (C : B2Circuit) (hwf : C.WellFormed) :
    ∀ i ∈ activeVars (simplifyRules14 C), i ∈ activeVars C := by
  have hfuel : ∀ k (C₀ : B2Circuit), C₀.WellFormed →
      ∀ i ∈ activeVars (simplifyRules14Fuel k C₀), i ∈ activeVars C₀ := by
    intro k; induction k with
    | zero => exact fun _ hwf0 i hi => activeVars_subset_simplify hwf0 i hi
    | succ k ih =>
        intro C₀ hwf0 i hi; dsimp only [simplifyRules14Fuel] at hi
        set C₁ := C₀.simplify; have hwf1 := C₀.simplify_wellFormed hwf0
        set C₂ := rule4Loop (wireIndexSum C₁) C₁
        have hwf2 := (rule4Loop_spec (wireIndexSum C₁) C₁ hwf1 (Nat.le_refl _)).2.2.2.2.2.1
        cases hs : C₂.simplifyStep with
        | none => rw [hs] at hi
                  exact activeVars_subset_simplify hwf0 i (activeVars_subset_rule4Loop _ C₁ hwf1 i hi)
        | some C₃ =>
            rw [hs] at hi; exact activeVars_subset_simplify hwf0 i (activeVars_subset_rule4Loop _ C₁ hwf1 i
              (activeVars_subset_simplifyStep hwf2 hs i (ih C₃ ((C₂.simplifyStep_spec hs).2.2.2.1 hwf2).1 i hi)))
  exact hfuel C.size C hwf

/-- `simplifyCK14 C` never activates any variable that was inactive in `C`. -/
theorem activeVars_subset_simplifyCK14 {C : B2Circuit} (hwf : C.WellFormed) :
    ∀ i ∈ activeVars (simplifyCK14 C), i ∈ activeVars C := by
  have hfuel : ∀ k (C₀ : B2Circuit), C₀.WellFormed →
      ∀ i ∈ activeVars (simplifyCK14Fuel k C₀), i ∈ activeVars C₀ := by
    intro k; induction k with
    | zero => exact fun C₀ hwf0 i hi => activeVars_subset_simplifyRules14 C₀ hwf0 i hi
    | succ k ih =>
        intro C₀ hwf0 i hi; dsimp only [simplifyCK14Fuel] at hi
        set C₁ := simplifyRules14 C₀; have h1 := simplifyRules14_spec C₀ hwf0
        cases hs : normalizeXorStep C₁ with
        | none => rw [hs] at hi; exact activeVars_subset_simplifyRules14 C₀ hwf0 i hi
        | some C₂ =>
            rw [hs] at hi; have hs2 := normalizeXorStep_spec h1.2.2.2.2.2.2.1 h1.2.2.2.2.1 hs
            exact activeVars_subset_simplifyRules14 C₀ hwf0 i (hs2.2.2.1 i (ih C₂ hs2.2.2.2.1 i hi))
  exact hfuel C.size C hwf

/-- Membership in `activeVars C` is equivalent to `i < C.varCount ∧ 0 < trueWireUses C i`. -/
theorem mem_activeVars_iff {C : B2Circuit} {i : Nat} :
    i ∈ activeVars C ↔ i < C.varCount ∧ 0 < trueWireUses C i := by
  simp [activeVars, List.mem_filter, List.mem_range]

/-- Dropping `1` active variable `a ∈ activeVars C` reduces `activeVarCount` by at least `1`. -/
theorem activeVarCount_drop_one {C C' : B2Circuit} {a : Nat}
    (hsub : ∀ i ∈ activeVars C', i ∈ activeVars C) (ha : a ∈ activeVars C) (ha' : a ∉ activeVars C') :
    activeVarCount C' + 1 ≤ activeVarCount C := by
  have hnd : (a :: activeVars C').Nodup := List.nodup_cons.mpr ⟨ha', List.Nodup.filter _ List.nodup_range⟩
  have hle := nodup_subset_length_le hnd fun x hx =>
    (List.mem_cons.mp hx).elim (fun h => h ▸ ha) (hsub x)
  dsimp only [activeVarCount] at hle ⊢; simpa [List.length_cons] using hle

/-- Dropping `2` distinct active variables `a, b ∈ activeVars C` reduces `activeVarCount` by at least `2`. -/
theorem activeVarCount_drop_two {C C' : B2Circuit} {a b : Nat} (hne : a ≠ b)
    (hsub : ∀ i ∈ activeVars C', i ∈ activeVars C) (ha : a ∈ activeVars C) (hb : b ∈ activeVars C)
    (ha' : a ∉ activeVars C') (hb' : b ∉ activeVars C') :
    activeVarCount C' + 2 ≤ activeVarCount C := by
  have hnd' : (activeVars C').Nodup := List.Nodup.filter _ List.nodup_range
  have hnd : (a :: b :: activeVars C').Nodup :=
    List.nodup_cons.mpr ⟨by simp [hne, ha'], List.nodup_cons.mpr ⟨hb', hnd'⟩⟩
  have hle := nodup_subset_length_le hnd fun x hx =>
    (List.mem_cons.mp hx).elim (fun h => h ▸ ha) fun hx1 =>
      (List.mem_cons.mp hx1).elim (fun h => h ▸ hb) (hsub x)
  dsimp only [activeVarCount] at hle ⊢; simpa [List.length_cons, Nat.add_assoc] using hle

/-- Every step in `simplifyCK14 C` satisfies `(simplifyCK14 C).size ≤ C.nonDegenerateCount`. -/
theorem simplifyCK14_size_le_nonDeg (C : B2Circuit) (hwf : C.WellFormed) :
    (simplifyCK14 C).size ≤ C.nonDegenerateCount := by
  have h14 : ∀ k (C₀ : B2Circuit), C₀.WellFormed → (simplifyRules14Fuel k C₀).size ≤ C₀.nonDegenerateCount := by
    intro k; induction k with
    | zero => exact fun C₀ _ => C₀.simplify_size_le_nonDegenerate
    | succ k ih =>
        intro C₀ hwf0; dsimp only [simplifyRules14Fuel]
        set C₁ := C₀.simplify; have hwf1 := C₀.simplify_wellFormed hwf0
        set C₂ := rule4Loop (wireIndexSum C₁) C₁
        have hspec2 := rule4Loop_spec (wireIndexSum C₁) C₁ hwf1 (Nat.le_refl _)
        have hsz1 : C₁.size ≤ C₀.nonDegenerateCount := C₀.simplify_size_le_nonDegenerate
        cases hs : C₂.simplifyStep with
        | none => rw [hspec2.2.1]; exact hsz1
        | some C₃ =>
            have hs3 := C₂.simplifyStep_spec hs
            have hih := ih C₃ (hs3.2.2.2.1 hspec2.2.2.2.2.2.1).1
            have hle3 := hs3.2.2.1; have h2nd : C₂.nonDegenerateCount ≤ C₂.size := List.length_filter_le _ _
            have hsz2 := hspec2.2.1; have hsz3 := hs3.2.1
            have hsz_le : C₁.size ≤ C₀.nonDegenerateCount := hsz1
            dsimp only [B2Circuit.size] at hih hle3 h2nd hsz_le hsz2 hsz3 ⊢
            change C₃.gates.length + 1 = C₂.gates.length at hsz3
            change C₂.gates.length = C₁.gates.length at hsz2
            omega
  have hck : ∀ k (C₀ : B2Circuit), C₀.WellFormed → (simplifyCK14Fuel k C₀).size ≤ (simplifyRules14 C₀).size := by
    intro k; induction k with
    | zero => exact fun _ _ => Nat.le_refl _
    | succ k ih =>
        intro C₀ hwf0; dsimp only [simplifyCK14Fuel]; set C₁ := simplifyRules14 C₀
        have hsp1 := simplifyRules14_spec C₀ hwf0
        cases hst : normalizeXorStep C₁ with
        | none => exact Nat.le_refl _
        | some C₂ =>
            have hs2 := normalizeXorStep_spec hsp1.2.2.2.2.2.2.1 hsp1.2.2.2.2.1 hst
            exact le_trans (ih C₂ hs2.2.2.2.1)
              (le_trans (simplifyRules14_spec C₂ hs2.2.2.2.1).2.1 (Nat.le_of_lt hs2.2.1))
  exact le_trans (hck C.size C hwf) (h14 C.size C hwf)

private theorem pairwise_lt_map_pred {S : List Nat} (hpw : S.Pairwise (· < ·))
    (hpos : ∀ x ∈ S, 0 < x) : (S.map (· - 1)).Pairwise (· < ·) := by
  induction S with
  | nil => exact List.Pairwise.nil
  | cons a S' ih =>
      obtain ⟨ha, hpw'⟩ := List.pairwise_cons.mp hpw
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih hpw' fun x hx => hpos x (List.mem_cons_of_mem _ hx)⟩
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      have ha0 : 0 < a := hpos a List.mem_cons_self
      have hx0 : 0 < x := hpos x (List.mem_cons_of_mem _ hx)
      have ha_lt : a < x := ha x hx
      show a - 1 < x - 1
      omega

/-- Mapping `f` that preserves degeneracy over gates drops at least `S.length` non-degenerate gates
when `S` indexes non-degenerate gates mapped to degenerate gates. -/
theorem nonDeg_drop_count (f : B2Gate → B2Gate)
    (hdeg : ∀ g, g.op.isDegenerate = true → (f g).op.isDegenerate = true) :
    ∀ (gs : List B2Gate) (S : List Nat), S.Pairwise (· < ·) →
      (∀ k ∈ S, ∃ hk : k < gs.length,
        (gs[k]'hk).op.isDegenerate = false ∧ (f (gs[k]'hk)).op.isDegenerate = true) →
      ((gs.map f).filter fun g => !g.op.isDegenerate).length + S.length ≤
        (gs.filter fun g => !g.op.isDegenerate).length := by
  intro gs; induction gs with
  | nil => intro S _ hS; cases S with
    | nil => simp
    | cons k _ => exact False.elim (by obtain ⟨hk, _⟩ := hS k List.mem_cons_self; simp at hk)
  | cons g gs ih =>
      intro S hpw hS; simp only [List.map_cons, List.filter_cons]; let ggs := g :: gs
      have hsub_ih : ∀ (S₀ : List Nat), S₀.Pairwise (· < ·) → (∀ k ∈ S₀, 0 < k) →
          (∀ k ∈ S₀, ∃ hk : k < ggs.length,
            (ggs[k]'hk).op.isDegenerate = false ∧ (f (ggs[k]'hk)).op.isDegenerate = true) →
          ((gs.map f).filter fun x => !x.op.isDegenerate).length + S₀.length ≤
            (gs.filter fun x => !x.op.isDegenerate).length := by
        intro S₀ hpw0 hpos0 hS0
        have hih := ih (S₀.map (· - 1)) (pairwise_lt_map_pred hpw0 hpos0) fun k' hk' => by
          rcases List.mem_map.mp hk' with ⟨k, hk, rfl⟩; have hk0 := hpos0 k hk
          obtain ⟨hk_len, hnd, hfd⟩ := hS0 k hk
          have hk1 : k - 1 < gs.length := by simp only [ggs, List.length_cons] at hk_len; omega
          have hget : gs[k - 1]'hk1 = ggs[k]'hk_len := by cases k with | zero => omega | succ _ => rfl
          exact ⟨hk1, hget ▸ hnd, hget ▸ hfd⟩
        rwa [List.length_map] at hih
      cases S with
      | nil =>
          simp only [List.length_nil, Nat.add_zero]
          have h0 := hsub_ih [] List.Pairwise.nil (fun _ h => by cases h) (fun _ h => by cases h)
          simp only [List.length_nil, Nat.add_zero] at h0
          by_cases hg : g.op.isDegenerate = true
          · simp [hg, hdeg g hg]; exact h0
          · have hgf := Bool.eq_false_iff.mpr hg; cases (f g).op.isDegenerate <;> simp [hgf] <;> omega
      | cons a S' =>
          by_cases ha0 : a = 0
          · subst ha0; obtain ⟨_, hg_nd, hfg_d⟩ := hS 0 List.mem_cons_self
            have hg_nd' : g.op.isDegenerate = false := hg_nd; have hfg_d' : (f g).op.isDegenerate = true := hfg_d
            have ha_lt := (List.pairwise_cons.mp hpw).1
            have h0 := hsub_ih S' (List.pairwise_cons.mp hpw).2 (fun x hx => ha_lt x hx)
              (fun x hx => hS x (List.mem_cons_of_mem _ hx))
            simp only [hg_nd', hfg_d', Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              List.length_cons]; omega
          · have ha_lt := (List.pairwise_cons.mp hpw).1
            have hpos : ∀ x ∈ a :: S', 0 < x := fun x hx => (List.mem_cons.mp hx).elim
              (fun h => by omega) (fun hx' => by have := ha_lt x hx'; omega)
            have h0 := hsub_ih (a :: S') hpw hpos hS
            by_cases hg : g.op.isDegenerate = true
            · simp [hg, hdeg g hg]; exact h0
            · have hgf := Bool.eq_false_iff.mpr hg
              cases (f g).op.isDegenerate <;> simp only [hgf, Bool.not_false, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, List.length_cons] at h0 ⊢ <;> omega

/-- Constant `B2Op` operations are degenerate. -/
theorem constOp_isDegenerate (b : Bool) : (B2Op.constOp b).isDegenerate = true := by cases b <;> rfl

/-- Constant substitution into an already-degenerate gate stays degenerate. -/
theorem substWireInGate_const_pres_deg (w : Nat) (b : Bool) (g : B2Gate)
    (hg : g.op.isDegenerate = true) : (substWireInGate w (.const b) g).op.isDegenerate = true := by
  dsimp only [substWireInGate]; by_cases hl : g.lhs = w <;> by_cases hr : g.rhs = w <;>
    simp [hl, hr, constOp_isDegenerate, B2Op.fixLeft_isDegenerate, B2Op.fixRight_isDegenerate, hg]

/-- Removing a non-degenerate gate `j` with constant replacement drops `nonDegenerateCount`
by at least `1 + S.length` where `S` indexes later non-degenerate gates reading wire `j`. -/
theorem nonDeg_removeGate_const_drops {C : B2Circuit} {j : Nat} (hj : j < C.gates.length)
    (b : Bool) (hnd_j : (C.gates[j]'hj).op.isDegenerate = false) (S : List Nat) (hpw : S.Pairwise (· < ·))
    (hS : ∀ q ∈ S, j < q ∧ ∃ hq : q < C.gates.length, (C.gates[q]'hq).op.isDegenerate = false ∧
      ((C.gates[q]'hq).lhs = C.varCount + j ∨ (C.gates[q]'hq).rhs = C.varCount + j)) :
    (C.removeGate j (.const b)).nonDegenerateCount + (1 + S.length) ≤ C.nonDegenerateCount := by
  dsimp only [B2Circuit.nonDegenerateCount, B2Circuit.removeGate]
  have hsplit : C.gates = C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates; rw [List.drop_eq_getElem_cons hj] at h1; exact h1.symm
  let tail := C.gates.drop (j + 1); let S' := S.map (· - (j + 1))
  have hpw' : S'.Pairwise (· < ·) := List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun {x y} hx hy _ => by have := (hS x hx).1; have := (hS y hy).1; show x - (j + 1) < y - (j + 1); omega) hpw)
  have hdrop := nonDeg_drop_count (substWireInGate (C.varCount + j) (.const b))
    (substWireInGate_const_pres_deg (C.varCount + j) b) tail S' hpw' fun k hk => by
      rcases List.mem_map.mp hk with ⟨q, hq_mem, rfl⟩; obtain ⟨hjq, hq, hnd_q, hreads⟩ := hS q hq_mem
      have hk_len : q - (j + 1) < tail.length := by dsimp only [tail]; rw [List.length_drop]; omega
      have hget : tail[q - (j + 1)]'hk_len = C.gates[q]'hq := by
        dsimp only [tail]; rw [List.getElem_drop]; congr 1; omega
      refine ⟨hk_len, hget ▸ hnd_q, ?_⟩; rw [hget]; dsimp only [substWireInGate]
      by_cases hl : (C.gates[q]'hq).lhs = C.varCount + j <;> by_cases hr : (C.gates[q]'hq).rhs = C.varCount + j
      · simp only [hl, hr, and_self, ↓reduceIte]; exact constOp_isDegenerate _
      · simp only [hl, hr, and_false, ↓reduceIte]; exact B2Op.fixLeft_isDegenerate _ _
      · simp only [hl, hr, false_and, ↓reduceIte]; exact B2Op.fixRight_isDegenerate _ _
      · rcases hreads with h | h <;> [exact absurd h hl; exact absurd h hr]
  have hS_len : S'.length = S.length := List.length_map ..
  rw [List.filter_append, List.length_append]
  conv_rhs => rw [hsplit, List.filter_append, List.filter_cons, List.length_append]
  simp only [hnd_j, Bool.not_false, ↓reduceIte, List.length_cons]; dsimp only [tail] at hdrop; omega

/-- Restricting variable `v` in `C` (`restrictVarKeep`) drops `nonDegenerateCount` by at least `S.length`
over non-degenerate consumers `S` of `v`. -/
theorem nonDeg_restrictVarKeep_drops {C : B2Circuit} {v : Nat} (b : Bool) (S : List Nat)
    (hpw : S.Pairwise (· < ·))
    (hS : ∀ q ∈ S, ∃ hq : q < C.gates.length, (C.gates[q]'hq).op.isDegenerate = false ∧
      ((C.gates[q]'hq).lhs = v ∨ (C.gates[q]'hq).rhs = v)) :
    (C.restrictVarKeep v b).nonDegenerateCount + S.length ≤ C.nonDegenerateCount := by
  let dummy := if v = 0 then 1 else 0
  let fixGate : B2Gate → B2Gate := fun g =>
    if g.lhs = v ∧ g.rhs = v then ⟨.constOp (g.op.eval b b), dummy, dummy⟩
    else if g.lhs = v then ⟨g.op.fixLeft b, dummy, g.rhs⟩
    else if g.rhs = v then ⟨g.op.fixRight b, g.lhs, dummy⟩ else g
  dsimp only [B2Circuit.nonDegenerateCount, B2Circuit.restrictVarKeep]
  exact nonDeg_drop_count fixGate (fun g hg => by
    dsimp only [fixGate]; split_ifs
    · exact constOp_isDegenerate _
    · exact B2Op.fixLeft_isDegenerate _ _
    · exact B2Op.fixRight_isDegenerate _ _
    · exact hg) C.gates S hpw fun q hq => by
      obtain ⟨hq_lt, hnd, hreads⟩ := hS q hq; refine ⟨hq_lt, hnd, ?_⟩; dsimp only [fixGate]
      by_cases hl : (C.gates[q]'hq_lt).lhs = v <;> by_cases hr : (C.gates[q]'hq_lt).rhs = v
      · simp only [hl, hr, and_self, ↓reduceIte]; exact constOp_isDegenerate _
      · simp only [hl, hr, and_false, ↓reduceIte]; exact B2Op.fixLeft_isDegenerate _ _
      · simp only [hl, hr, false_and, ↓reduceIte]; exact B2Op.fixRight_isDegenerate _ _
      · rcases hreads with h | h <;> [exact absurd h hl; exact absurd h hr]

/-- Every variable remaining active after `C.restrictVarKeep i b` was active in `C` and differs from `i`. -/
theorem restrictVarKeep_activeVars_subset (C : B2Circuit) (i : Nat) (b : Bool) :
    ∀ w ∈ activeVars (C.restrictVarKeep i b), w ∈ activeVars C ∧ w ≠ i := by
  intro w hw; rcases mem_activeVars_iff.mp hw with ⟨hw_vc, hwu⟩; have hw_vc' : w < C.varCount := hw_vc
  have hne : w ≠ i := by
    intro rfl; have := wireUses_restrictVarKeep C w b
    have hle : trueWireUses (C.restrictVarKeep w b) w ≤ wireUses (C.restrictVarKeep w b) w := by
      dsimp only [trueWireUses, wireUses]; refine Nat.add_le_add_right ?_ _
      clear * -; induction (C.restrictVarKeep w b).gates with
      | nil => simp
      | cons g gs ih =>
          simp only [List.map_cons, List.sum_cons]
          have hL : (if opReadsLeft g.op && g.lhs == w then 1 else 0) ≤ if g.lhs = w then 1 else 0 := by
            cases opReadsLeft g.op <;> by_cases h : g.lhs = w <;> simp [h]
          have hR : (if opReadsRight g.op && g.rhs == w then 1 else 0) ≤ if g.rhs = w then 1 else 0 := by
            cases opReadsRight g.op <;> by_cases h : g.rhs = w <;> simp [h]
          exact Nat.add_le_add (Nat.add_le_add hL hR) ih
    omega
  refine ⟨mem_activeVars_iff.mpr ⟨hw_vc', ?_⟩, hne⟩; by_contra h0
  have hwu0 : trueWireUses C w = 0 := Nat.eq_zero_of_not_pos h0
  have hzero_gates : ∀ g ∈ C.gates, (opReadsLeft g.op = true → g.lhs ≠ w) ∧
      (opReadsRight g.op = true → g.rhs ≠ w) := fun g hg => by
    dsimp only [trueWireUses] at hwu0
    have hs0 : (C.gates.map fun g => (if opReadsLeft g.op && g.lhs == w then 1 else 0) +
        (if opReadsRight g.op && g.rhs == w then 1 else 0)).sum = 0 := by omega
    have hle : ((if opReadsLeft g.op && g.lhs == w then 1 else 0) +
        (if opReadsRight g.op && g.rhs == w then 1 else 0) : Nat) ≤
        (C.gates.map fun g => (if opReadsLeft g.op && g.lhs == w then 1 else 0) +
          (if opReadsRight g.op && g.rhs == w then 1 else 0)).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨g, hg, rfl⟩)
    rw [hs0] at hle; constructor <;> intro hr heq <;> simp [hr, heq] at hle
  have hzero_out : ∀ neg, C.out ≠ .wire w neg := fun neg ho => by
    dsimp only [trueWireUses] at hwu0; rw [ho] at hwu0; simp at hwu0
  have hnew_sum : ((C.restrictVarKeep i b).gates.map fun g =>
      (if opReadsLeft g.op && g.lhs == w then 1 else 0) +
      (if opReadsRight g.op && g.rhs == w then 1 else 0)).sum = 0 := by
    dsimp only [B2Circuit.restrictVarKeep]; refine sum_map_eq_zero_of_all _ _ fun g' hg' => ?_
    rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩; obtain ⟨hL0, hR0⟩ := hzero_gates g hg
    by_cases hl : g.lhs = i <;> by_cases hr : g.rhs = i
    · simp [hl, hr, (opReadsLR_constOp _).1, (opReadsLR_constOp _).2]
    · simp only [hl, hr, and_false, ↓reduceIte, (opReadsLR_fixLeft _ _).1, Bool.false_and, ↓reduceIte]
      by_cases hrr : opReadsRight (g.op.fixLeft b) = true
      · simp [hR0 ((opReadsLR_fixLeft g.op b).2 hrr)]
      · simp [Bool.eq_false_iff.mpr hrr]
    · simp only [hl, hr, false_and, ↓reduceIte, (opReadsLR_fixRight _ _).1, Bool.false_and, ↓reduceIte]
      by_cases hrl : opReadsLeft (g.op.fixRight b) = true
      · simp [hL0 ((opReadsLR_fixRight g.op b).2 hrl)]
      · simp [Bool.eq_false_iff.mpr hrl]
    · simp only [hl, hr, false_and, ↓reduceIte]
      have h1 : (opReadsLeft g.op && g.lhs == w) = false := by cases hrl : opReadsLeft g.op <;> simp; exact hL0 hrl
      have h2 : (opReadsRight g.op && g.rhs == w) = false := by cases hrr : opReadsRight g.op <;> simp; exact hR0 hrr
      simp [h1, h2]
  dsimp only [trueWireUses] at hwu; rw [hnew_sum, Nat.zero_add] at hwu
  dsimp only [B2Circuit.restrictVarKeep] at hwu; cases ho : C.out with
  | const _ => rw [ho] at hwu; simp at hwu
  | wire idx neg => rw [ho] at hwu; dsimp only at hwu; by_cases hi : idx = i
                    · simp [hi] at hwu
                    · have hne' : idx ≠ w := fun heq => hzero_out neg (ho.trans (by rw [heq])); simp [hi, hne'] at hwu

/-- If `C.out = .const b` and `C.WellFormed`, `simplifyCK14 C` collapses completely (`gates = []`, `mu = 0`). -/
theorem simplifyCK14_of_out_const {C : B2Circuit} (hwf : C.WellFormed) {b : Bool}
    (ho : C.out = .const b) :
    (simplifyCK14 C).gates = [] ∧ (simplifyCK14 C).out = .const b ∧ mu (simplifyCK14 C) = 0 := by
  have hrm : ∀ (C₀ : B2Circuit) j rep, C₀.out = .const b → (C₀.removeGate j rep).out = .const b :=
    fun C₀ j rep h => by dsimp only [B2Circuit.removeGate, substWireInOut]; rw [h]
  have hdd : ∀ S (C₀ : B2Circuit), C₀.out = .const b → (dropDeadGates C₀ S).out = .const b := fun S => by
    induction S with
    | nil => exact fun _ h => h
    | cons k ks ih => intro C₀ h; dsimp only [dropDeadGates]; split_ifs
                      · exact ih _ (hrm _ _ _ h)
                      · exact ih _ h
  have hstep : ∀ C₀ C₁ : B2Circuit, C₀.out = .const b → C₀.simplifyStep = some C₁ → C₁.out = .const b := by
    intro C₀ C₁ h0 hs; dsimp only [B2Circuit.simplifyStep] at hs; split at hs
    · cases hs
    · next j _ => cases hg : C₀.gates[j]? with
      | none => rw [hg] at hs; simp at hs
      | some g => rw [hg] at hs; dsimp only at hs
                  split_ifs at hs <;> injection hs with hC' <;> subst hC' <;> exact hrm _ _ _ h0
  have hsimp : ∀ k (C₀ : B2Circuit), C₀.out = .const b → (C₀.simplifyFuel k).out = .const b := fun k => by
    induction k with
    | zero => exact fun _ h => h
    | succ k ih => intro C₀ h; dsimp only [B2Circuit.simplifyFuel]; cases hs : C₀.simplifyStep with
      | none => exact h | some C₁ => exact ih C₁ (hstep C₀ C₁ h hs)
  have hrule4 : ∀ k (C₀ : B2Circuit), C₀.out = .const b → (rule4Loop k C₀).out = .const b := fun k => by
    induction k with
    | zero => exact fun _ h => h
    | succ k ih => intro C₀ h; dsimp only [rule4Loop]; cases hs : rule4Step C₀ with
      | none => exact h
      | some C₁ => apply ih C₁; dsimp only [rule4Step] at hs
                   cases hf : (List.range C₀.gates.length).find? (fun j_v => (rule4Match? C₀ j_v).isSome) with
                   | none => rw [hf] at hs; simp at hs
                   | some j_v => rw [hf] at hs; dsimp only at hs; cases hm : rule4Match? C₀ j_v with
                     | none => rw [hm] at hs; simp at hs
                     | some g' => rw [hm] at hs; injection hs with hC'; subst hC'; exact h
  have hr14 : ∀ k (C₀ : B2Circuit), C₀.out = .const b → (simplifyRules14Fuel k C₀).out = .const b := fun k => by
    induction k with
    | zero => exact fun _ h => hsimp _ _ h
    | succ k ih => intro C₀ h; dsimp only [simplifyRules14Fuel]
                   have h2 := hrule4 (wireIndexSum C₀.simplify) C₀.simplify (hsimp C₀.gates.length C₀ h)
                   cases hs : (rule4Loop (wireIndexSum C₀.simplify) C₀.simplify).simplifyStep with
                   | none => exact h2 | some C₃ => exact ih C₃ (hstep _ C₃ h2 hs)
  have hnx : ∀ C₀ C₁ : B2Circuit, C₀.out = .const b → normalizeXorStep C₀ = some C₁ → C₁.out = .const b := by
    intro C₀ C₁ h0 hs; dsimp only [normalizeXorStep] at hs
    obtain ⟨j, _, hsome⟩ := List.exists_of_findSome?_eq_some hs
    dsimp only [normalizeXorAt?] at hsome; cases hc : xorCone? C₀ j with
    | none => rw [hc] at hsome; cases hsome
    | some p =>
        rcases p with ⟨f, gs⟩; rw [hc] at hsome; dsimp only at hsome
        by_cases hf0 : f.supp.length = 0
        · simp only [hf0, ↓reduceIte] at hsome; injection hsome with hC'; subst hC'; exact hrm _ _ _ h0
        · simp only [hf0, ↓reduceIte] at hsome
          by_cases hf1 : f.supp.length = 1
          · simp only [hf1, ↓reduceDIte] at hsome; injection hsome with hC'; subst hC'; exact hrm _ _ _ h0
          · simp only [hf1, ↓reduceDIte] at hsome
            by_cases hlt : f.supp.length < gs.length + 2
            · simp only [hlt, ↓reduceIte] at hsome; injection hsome with hC'; subst hC'
              exact hdd _ _ (hrm _ _ _ (by dsimp only [prependGates]; rw [h0]))
            · simp only [hlt, ↓reduceIte] at hsome; cases hsome
  have hck : ∀ k (C₀ : B2Circuit), C₀.out = .const b → (simplifyCK14Fuel k C₀).out = .const b := fun k => by
    induction k with
    | zero => exact fun C₀ h => hr14 _ C₀ h
    | succ k ih => intro C₀ h; dsimp only [simplifyCK14Fuel]; have h1 := hr14 C₀.size C₀ h
                   cases hs : normalizeXorStep (simplifyRules14 C₀) with
                   | none => exact h1 | some C₂ => exact ih C₂ (hnx _ C₂ h1 hs)
  have hout : (simplifyCK14 C).out = .const b := hck C.size C ho; have hsp := simplifyCK14_spec C hwf
  have hnil : (simplifyCK14 C).gates = [] := by
    by_contra hne; obtain ⟨_, hw⟩ := out_eq_lastGate_of_reduced hsp.2.2.2.2.2.2.2.1 hsp.2.2.2.2.1
      (List.length_pos_iff.mpr hne)
    rw [hout] at hw; cases hw
  exact ⟨hnil, hout, mu_const hnil hout⟩

/-- If `j + 1 < C.gates.length` in a `WellFormed` `Reduced` circuit `C`, gate `j` feeds at least one
later gate `q > j`. -/
theorem exists_consumer_of_lt_last {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    {j : Nat} (hj : j + 1 < C.gates.length) :
    ∃ q, j < q ∧ ∃ hq : q < C.gates.length,
      (C.gates[q]'hq).lhs = C.varCount + j ∨ (C.gates[q]'hq).rhs = C.varCount + j := by
  have hj_lt : j < C.gates.length := Nat.lt_of_succ_lt hj
  obtain ⟨_, ho⟩ := out_eq_lastGate_of_reduced hwf hred (Nat.lt_trans (Nat.zero_lt_succ _) hj)
  have hwu := (hred j hj_lt).2.2
  dsimp only [wireUses] at hwu; rw [ho] at hwu
  simp only [show C.varCount + (C.gates.length - 1) ≠ C.varCount + j by omega, ↓reduceIte, Nat.add_zero] at hwu
  have hne0 : ∃ g ∈ C.gates, g.lhs = C.varCount + j ∨ g.rhs = C.varCount + j := by
    by_contra hnone
    have hz : (C.gates.map fun g => (if g.lhs = C.varCount + j then 1 else 0) +
        (if g.rhs = C.varCount + j then 1 else 0)).sum = 0 :=
      sum_map_eq_zero_of_all _ _ fun g hg => by
        simp [show g.lhs ≠ C.varCount + j from fun h => hnone ⟨g, hg, Or.inl h⟩,
          show g.rhs ≠ C.varCount + j from fun h => hnone ⟨g, hg, Or.inr h⟩]
    omega
  rcases hne0 with ⟨g, hg, hor⟩; rcases List.mem_iff_getElem.mp hg with ⟨q, hq, rfl⟩
  have hgw := hwf.2 ⟨q, hq⟩; dsimp only at hgw
  exact ⟨q, by rcases hor with h | h <;> omega, hq, hor⟩

/-- Collect gate indices (in ascending order) from `gs` (starting at index `idx`) that read wire `v`. -/
def varConsumersAux (v idx : Nat) : List B2Gate → List Nat
  | [] => []
  | g :: gs => if g.lhs = v ∨ g.rhs = v then idx :: varConsumersAux v (idx + 1) gs else varConsumersAux v (idx + 1) gs

/-- Specification of `varConsumersAux`: strict order, gate-reading membership, and use-count bound. -/
theorem varConsumersAux_spec (v : Nat) : ∀ (idx : Nat) (gs : List B2Gate),
    (varConsumersAux v idx gs).Pairwise (· < ·) ∧
    (∀ q ∈ varConsumersAux v idx gs, idx ≤ q ∧ ∃ hq : q - idx < gs.length,
      (gs[q - idx]'hq).lhs = v ∨ (gs[q - idx]'hq).rhs = v) ∧
    ((∀ g ∈ gs, g.lhs ≠ g.rhs) →
      (gs.map fun g => (if g.lhs = v then 1 else 0) + (if g.rhs = v then 1 else 0)).sum ≤
        (varConsumersAux v idx gs).length) := by
  intro idx gs; induction gs generalizing idx with
    | nil => exact ⟨List.Pairwise.nil, (fun _ h => by cases h), fun _ => Nat.le_refl _⟩
    | cons g gs ih =>
        let ggs := g :: gs
        obtain ⟨hpw, hmem, hsum⟩ := ih (idx + 1)
        have hsub : ∀ q ∈ varConsumersAux v (idx + 1) gs, idx + 1 ≤ q ∧ ∃ hq : q - idx < ggs.length,
            (ggs[q - idx]'hq).lhs = v ∨ (ggs[q - idx]'hq).rhs = v := fun q hq => by
          obtain ⟨hle, hlen, hreads⟩ := hmem q hq
          have hq1 : q - idx < ggs.length := by simp only [ggs, List.length_cons]; omega
          have heq : ggs[q - idx]'hq1 = gs[q - (idx + 1)]'hlen := by
            obtain ⟨d, _⟩ := Nat.exists_eq_add_of_le hle
            simp only [ggs, show q - idx = d + 1 by omega, show q - (idx + 1) = d by omega, List.getElem_cons_succ]
          exact ⟨hle, hq1, heq ▸ hreads⟩
        dsimp only [varConsumersAux]; split_ifs with hreads
        · refine ⟨List.pairwise_cons.mpr ⟨fun q hq => (hmem q hq).1, hpw⟩, fun q hq => ?_, fun hne => ?_⟩
          · rcases List.mem_cons.mp hq with rfl | hq'
            · exact ⟨Nat.le_refl _, by simp, by simp [hreads]⟩
            · exact ⟨Nat.le_of_lt (hsub q hq').1, (hsub q hq').2⟩
          · have h1 := hsum fun g' hg' => hne g' (List.mem_cons_of_mem _ hg')
            have hg_ne := hne g List.mem_cons_self
            have hadd : (if g.lhs = v then 1 else 0) + (if g.rhs = v then 1 else 0) = 1 := by
              rcases hreads with rfl | rfl
              · simp [Ne.symm hg_ne]
              · simp [hg_ne]
            rw [List.map_cons, List.sum_cons, List.length_cons, hadd, Nat.add_comm 1 _]
            exact Nat.add_le_add_right h1 1
        · refine ⟨hpw, fun q hq => ⟨Nat.le_of_lt (hsub q hq).1, (hsub q hq).2⟩, fun hne => ?_⟩
          have h1 := hsum fun g' hg' => hne g' (List.mem_cons_of_mem _ hg')
          have hnl : g.lhs ≠ v := fun h => hreads (Or.inl h)
          have hnr : g.rhs ≠ v := fun h => hreads (Or.inr h)
          simp only [List.map_cons, List.sum_cons, hnl, hnr, ↓reduceIte, Nat.zero_add]; exact h1

/-- List of gate indices in `C` referencing wire `v` (strictly ascending). -/
def varConsumers (C : B2Circuit) (v : Nat) : List Nat :=
  varConsumersAux v 0 C.gates

/-- Any `WellFormed`, `Reduced` circuit with `NoRule4Triangles` and `2 ≤ C.gates.length` satisfies
`5 ≤ mu C` (so `0 < mu C ≤ 4` occurs ONLY for gate-free literals or `1`-gate circuits). -/
theorem five_le_mu_of_two_le_gates {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    (hnr : NoRule4Triangles C) (hs2 : 2 ≤ C.gates.length) : 5 ≤ mu C := by
  by_cases hs3 : 3 ≤ C.gates.length
  · have h3 := (three_le_mu_of_reduced_nonempty hwf hred (by omega)).1
    dsimp only [mu, B2Circuit.size]; omega
  · have hs_eq : C.gates.length = 2 := by omega
    obtain ⟨q, hq0, hq_len, hor⟩ := exists_consumer_of_lt_last hwf hred (j := 0) (by omega)
    have hq_eq : q = 1 := by omega
    subst hq_eq
    set g₀ := C.gates[0]'(by omega); set g₁ := C.gates[1]'hq_len
    have hg₀ := hwf.2 ⟨0, by omega⟩; have hg₁ := hwf.2 ⟨1, hq_len⟩; dsimp only at hg₀ hg₁
    have hnd0 := (hred 0 (by omega)).1; have hnd1 := (hred 1 hq_len).1
    have hne0 := (hred 0 (by omega)).2.1; have hne1 := (hred 1 hq_len).2.1
    have hLR0 := opReadsLR_of_not_deg hnd0; have hLR1 := opReadsLR_of_not_deg hnd1
    have hactive : ∀ {w : Nat}, w < C.varCount → 0 < trueWireUses C w → w ∈ activeVars C :=
      fun hw hwu => mem_activeVars_iff.mpr ⟨hw, hwu⟩
    have ha0 : g₀.lhs ∈ activeVars C := hactive (by simpa using hg₀.1)
      (trueWireUses_pos_of_gate (List.getElem_mem (by omega)) (Or.inl ⟨hLR0.1, rfl⟩))
    have ha1 : g₀.rhs ∈ activeVars C := hactive (by simpa using hg₀.2)
      (trueWireUses_pos_of_gate (List.getElem_mem (by omega)) (Or.inr ⟨hLR0.2, rfl⟩))
    have hr4 := hnr 1 hq_len
    dsimp only [rule4Match?] at hr4; rw [List.getElem?_eq_getElem hq_len] at hr4; dsimp only at hr4
    have hnot_tri : ∀ (pinU pinX : Nat) (mkLR mkSW : B2Op → B2Op → B2Op),
        rule4MatchSide? C 1 g₁ pinU pinX mkLR mkSW = none →
        pinU = C.varCount → pinX ≠ g₀.lhs ∧ pinX ≠ g₀.rhs := by
      intro pinU pinX mkLR mkSW hm_none hU
      dsimp only [rule4MatchSide?] at hm_none
      have hsub0 : pinU - C.varCount = 0 := by omega
      have hcond : (!g₁.op.isDegenerate && decide (C.varCount ≤ pinU)) = true := by
        dsimp only [g₁]; simp [hnd1, hU]
      have hnd0_b : (!C.gates[0].op.isDegenerate) = true := by simp [hnd0]
      simp only [hcond, ↓reduceIte, hsub0, Nat.zero_lt_one,
        List.getElem?_eq_getElem (by omega : 0 < C.gates.length), hnd0_b] at hm_none
      constructor <;> (intro heq; dsimp only [g₀] at heq; rw [heq] at hm_none)
      · simp only [↓reduceIte] at hm_none; cases hm_none
      · by_cases hL : C.gates[0].lhs = C.gates[0].rhs <;>
          simp only [hL, ↓reduceIte] at hm_none <;> cases hm_none
    obtain ⟨v, hv_lt, hv_ne0, hv_ne1, hv_in⟩ :
        ∃ v < C.varCount, v ≠ g₀.lhs ∧ v ≠ g₀.rhs ∧ v ∈ activeVars C := by
      rcases hor with hL | hR
      · have hL_lt : g₁.rhs < C.varCount := by dsimp only [g₁] at *; omega
        have hm_r : rule4MatchSide? C 1 g₁ g₁.lhs g₁.rhs rule4RL rule4RLSwapped = none := by
          have hn1 : rule4MatchSide? C 1 g₁ g₁.rhs g₁.lhs rule4LR rule4LRSwapped = none := by
            dsimp only [rule4MatchSide?]; simp [Nat.not_le_of_lt hL_lt]
          rw [hn1] at hr4; exact hr4
        have hnt := hnot_tri g₁.lhs g₁.rhs rule4RL rule4RLSwapped hm_r (by simpa using hL)
        refine ⟨g₁.rhs, hL_lt, hnt.1, hnt.2, ?_⟩
        exact hactive hL_lt (trueWireUses_pos_of_gate (List.getElem_mem hq_len) (Or.inr ⟨hLR1.2, rfl⟩))
      · have hm_l : rule4MatchSide? C 1 g₁ g₁.rhs g₁.lhs rule4LR rule4LRSwapped = none := by
          cases h : rule4MatchSide? C 1 g₁ g₁.rhs g₁.lhs rule4LR rule4LRSwapped with
          | none => rfl | some _ => rw [h] at hr4; cases hr4
        have hnt := hnot_tri g₁.rhs g₁.lhs rule4LR rule4LRSwapped hm_l (by simpa using hR)
        refine ⟨g₁.lhs, by dsimp only [g₁] at *; omega, hnt.1, hnt.2, ?_⟩
        exact hactive (by dsimp only [g₁] at *; omega)
          (trueWireUses_pos_of_gate (List.getElem_mem hq_len) (Or.inl ⟨hLR1.1, rfl⟩))
    have hcard : 3 ≤ activeVarCount C := by
      dsimp only [g₀] at hv_ne0 hv_ne1 ⊢
      have hnd3 : ([g₀.lhs, g₀.rhs, v] : List Nat).Nodup :=
        List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim
          (fun h1 => hne0 h1) (fun h1 => hv_ne0 (List.mem_singleton.mp h1).symm),
          List.nodup_cons.mpr ⟨fun h => hv_ne1 (List.mem_singleton.mp h).symm,
            List.nodup_singleton _⟩⟩
      have hle := nodup_subset_length_le hnd3 fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact ha0
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact ha1
          · rw [List.mem_singleton.mp hx2]; exact hv_in
      dsimp only [activeVarCount] at hle ⊢; simpa using hle
    dsimp only [mu, B2Circuit.size]; omega

/-- Constant-forcing branch value `b` for an `AND`-type gate `g` reading variable `v` (`lhs = v` or `rhs = v`). -/
def andConstBranch (g : B2Gate) (v : Nat) : Bool :=
  if g.lhs = v then g.op.andFixLeftVal else g.op.andFixRightVal

/-- Constant `B2Op` operations satisfy `isConst = true`. -/
theorem constOp_isConst (b : Bool) : (B2Op.constOp b).isConst = true := by
  cases b <;> rfl

/-- Fixing either input of an `isAndType` operator to `andFixLeftVal`/`andFixRightVal` yields a constant op. -/
theorem andType_restrict_const {op : B2Op} (hand : op.isAndType = true) :
    (op.fixLeft op.andFixLeftVal).isConst = true ∧ (op.fixRight op.andFixRightVal).isConst = true := by
  rcases op with ⟨a, b, c, d⟩; revert hand; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Element lookup at index `q` of `C.restrictVarKeep v b`. -/
theorem restrictVarKeep_getElem (C : B2Circuit) (v : Nat) (b : Bool) {q : Nat}
    (hq : q < (C.restrictVarKeep v b).gates.length) (hq0 : q < C.gates.length) :
    (C.restrictVarKeep v b).gates[q]'hq =
      let d := if v = 0 then 1 else 0; let g := C.gates[q]'hq0
      if g.lhs = v ∧ g.rhs = v then ⟨.constOp (g.op.eval b b), d, d⟩
      else if g.lhs = v then ⟨g.op.fixLeft b, d, g.rhs⟩
      else if g.rhs = v then ⟨g.op.fixRight b, g.lhs, d⟩ else g := by
  let m := C.gates.map fun g =>
    let d := if v = 0 then 1 else 0
    if g.lhs = v ∧ g.rhs = v then ⟨.constOp (g.op.eval b b), d, d⟩
    else if g.lhs = v then ⟨g.op.fixLeft b, d, g.rhs⟩
    else if g.rhs = v then ⟨g.op.fixRight b, g.lhs, d⟩ else g
  have h1 : (C.restrictVarKeep v b).gates[q]'hq = m[q]'(by dsimp only [m]; rw [List.length_map]; exact hq0) := rfl
  rw [h1]; dsimp only [m]; rw [List.getElem_map]

/-- Setting `v := andConstBranch g v` renders an `AND`-type gate `q` reading `v` constant. -/
theorem restrictVarKeep_andGate_isConst {C : B2Circuit} {v q : Nat} (hq : q < C.gates.length)
    (hand : (C.gates[q]'hq).op.isAndType = true)
    (hreads : (C.gates[q]'hq).lhs = v ∨ (C.gates[q]'hq).rhs = v)
    {b : Bool} (hb : b = andConstBranch (C.gates[q]'hq) v) :
    ((C.restrictVarKeep v b).gates[q]'(by simp [B2Circuit.restrictVarKeep]; exact hq)).op.isConst = true := by
  have hq' : q < (C.restrictVarKeep v b).gates.length := by simp [B2Circuit.restrictVarKeep]; exact hq
  rw [restrictVarKeep_getElem C v b hq' hq]; subst hb; dsimp only [andConstBranch]
  set g := C.gates[q]'hq
  by_cases hl : g.lhs = v <;> by_cases hr : g.rhs = v
  · simp [hl, hr, constOp_isConst]
  · simp [hl, hr, (andType_restrict_const hand).1]
  · simp [hl, hr, (andType_restrict_const hand).2]
  · rcases hreads with h | h <;> [exact absurd h hl; exact absurd h hr]

/-- Element at index `q < j` of `C.removeGate j rep` equals `C.gates[q]`. -/
theorem removeGate_getElem_lt (C : B2Circuit) (j : Nat) (rep : B2Out) (hj : j < C.gates.length)
    {q : Nat} (hq : q < (C.removeGate j rep).gates.length) (hqj : q < j) :
    (C.removeGate j rep).gates[q]'hq = C.gates[q]'(Nat.lt_trans hqj hj) := by
  have htk : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  dsimp only [B2Circuit.removeGate] at hq ⊢
  rw [List.getElem_append_left (by rw [htk]; exact hqj), List.getElem_take]

/-- Element at index `q ≥ j` of `C.removeGate j rep` is `substWireInGate` applied to `C.gates[q + 1]`. -/
theorem removeGate_getElem_ge (C : B2Circuit) (j : Nat) (rep : B2Out) (hj : j < C.gates.length)
    {q : Nat} (hq : q < (C.removeGate j rep).gates.length) (hqj : j ≤ q) :
    ∃ hqp1 : q + 1 < C.gates.length,
      (C.removeGate j rep).gates[q]'hq = substWireInGate (C.varCount + j) rep (C.gates[q + 1]'hqp1) := by
  have htk : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  have hqp1 : q + 1 < C.gates.length := by
    have hsz := C.removeGate_size hj rep; dsimp only [B2Circuit.size] at hsz; omega
  refine ⟨hqp1, ?_⟩
  dsimp only [B2Circuit.removeGate] at hq ⊢
  rw [List.getElem_append_right (by rw [htk]; exact hqj), List.getElem_map, List.getElem_drop]
  congr 2; rw [htk]; omega

/-- Element lookup at index `q` of `D.substVarKeep p w sgn`. -/
theorem substVarKeep_getElem (D : B2Circuit) (p w : Nat) (sgn : Bool) {q : Nat}
    (hq : q < (D.substVarKeep p w sgn).gates.length) (hq0 : q < D.gates.length) :
    (D.substVarKeep p w sgn).gates[q]'hq =
      let g := D.gates[q]'hq0
      let op1 := if g.lhs = p && sgn then g.op.flipLeft else g.op
      let op2 := if g.rhs = p && sgn then op1.flipRight else op1
      { op := op2, lhs := if g.lhs = p then w else g.lhs, rhs := if g.rhs = p then w else g.rhs } := by
  dsimp only [B2Circuit.substVarKeep] at hq ⊢
  rw [List.getElem_map]

/-- Gate lookup at index `gs.length + i` of `prependGates D gs`. -/
theorem prependGates_getElem_ge (D : B2Circuit) (gs : List B2Gate) {i : Nat}
    (hi : i < D.gates.length) (hid : gs.length + i < (prependGates D gs).gates.length) :
    (prependGates D gs).gates[gs.length + i]'hid =
      let g := D.gates[i]'hi
      { op := g.op,
        lhs := if g.lhs < D.varCount then g.lhs else g.lhs + gs.length,
        rhs := if g.rhs < D.varCount then g.rhs else g.rhs + gs.length } := by
  dsimp only [prependGates] at hid ⊢
  rw [List.getElem_append_right (Nat.le_add_right _ _), List.getElem_map]
  have hsub : gs.length + i - gs.length = i := by omega
  simp [hsub]

end ShrinkageHelpers

end PNP.CK14GateElimSubstCore
