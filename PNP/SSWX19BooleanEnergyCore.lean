/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import PNP.NearMaxCircuitAndLinearBounds

/-!
# Boolean Circuit Energy Complexity Core (`SSWX19` §2 & §4.1)

This module formalizes the standard-basis `{∨₂, ∧₂, ¬}` Boolean circuit model and core energy
complexity bounds from Xiaoming Sun, Yuan Sun, Kewen Wu, and Zhiyu Xia, *"On the Relationship
between Energy Complexity and other Boolean Function Measures"*, *COCOON 2019*
(`doi:10.1007/978-3-030-26176-4_43`) and *J. Comb. Optim.* (`2022`,
`doi:10.1007/s10878-020-00689-8`, preprint `arXiv:1810.03811`,
`doi:10.48550/arXiv.1810.03811`):

1. **Standard-Basis Circuits & Energy Complexity (`StdGateOp`, `StdCircuit`, `energyOn`,
   `energyComplexity`):**
   - Represents fan-in-`2` Boolean circuits over `{∨₂, ∧₂, ¬}` (plus `0`-energy constant input
     wires `const b`) as topologically indexed DAGs over `Fin n` input wires.
   - Defines `StdCircuit.energyOn C x` (the number of activated inner `{∨₂, ∧₂, ¬}` gates on
     input `x`), worst-case circuit energy `StdCircuit.energy C`, and function energy complexity
     `energyComplexity f := min_{C computes f} EC(C)`.
2. **Faithful `B2Circuit` Compilation (`toB2Circuit`, `toB2Circuit_isU2`, `eval_toB2Circuit`):**
   - Compiles every well-formed `StdCircuit n` to a `PNP.NearMaxCircuitAndLinearBounds.B2Circuit`
     using exclusively unate basis gates (`B2Circuit.IsU2`), preserving evaluation identically.
3. **Dead-Gate-Safe `Remark 1` Normalization (`simplifyWithSubst`, `simplifyConstFold`,
   `pruneUnreachable`, `normalizeRemark1`):**
   - Eliminates constant gates, double negations (`¬¬u → u`), duplicate negations sharing the same
     incoming wire, and unreachable dead gates (preventing dead `¬`-gates such as the orphaned
     `¬x₀` in `¬(¬x₀)` from firing), while monotonically preserving `energyOn C' x ≤ energyOn C x`.
4. **Core Lower Bounds (`Lemma 1`, `Lemma 2`, Positive Sensitivity & `AND_n`):**
   - `lemma1_monotone_reach_energy_lb`: any monotone circuit depending on `m` variables has
     `m - 1 ≤ EC(C)`.
   - `lemma2_remark1_negCount_le_energy`: any `Remark 1`-valid circuit satisfies `negCount C ≤ EC(C)`
     via an explicit injection on `0^n`.
   - `inlined_psens_le_two_ec_plus_one` and `andn_energy_lb`: self-contained proof that
     `psens f a ≤ 2 * EC(C) + 1`, yielding `(n - 1) / 2 ≤ energyComplexity (andFn n)`.
-/

namespace PNP.SSWX19BooleanEnergyCore

open PNP.FiniteSearch (Assignment)
open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Standard-Basis `{∨₂, ∧₂, ¬}` Circuits & Energy Measures -/

/-- Gate operations over the standard Boolean basis `{∨₂, ∧₂, ¬}` together with `0`-energy
constant input wires `const b`. -/
inductive StdGateOp where
  -- Constant Boolean wire (`0`-energy input wire, not counted as an inner gate).
  | const (b : Bool)
  -- Fan-in-`1` negation gate `¬ src`.
  | not (src : Nat)
  -- Fan-in-`2` conjunction gate `lhs ∧ rhs`.
  | and (lhs rhs : Nat)
  -- Fan-in-`2` disjunction gate `lhs ∨ rhs`.
  | or (lhs rhs : Nat)
  deriving DecidableEq, Repr

/-- Decidable check whether a `StdGateOp` is a constant wire. -/
def StdGateOp.isConst : StdGateOp → Bool
  | .const _ => true
  | _ => false

/-- Decidable check whether a `StdGateOp` is a `¬`-gate. -/
def StdGateOp.isNot : StdGateOp → Bool
  | .not _ => true
  | _ => false

/-- Decidable check whether a `StdGateOp` is an inner `{∨₂, ∧₂, ¬}` gate (excluding `const`). -/
def StdGateOp.isInnerGate : StdGateOp → Bool
  | .const _ => false
  | _ => true

/-- Decidable check whether all input wire indices of `g` lie strictly below `bound`. -/
def StdGateOp.inputsLt (bound : Nat) : StdGateOp → Bool
  | .const _ => true
  | .not s => decide (s < bound)
  | .and l r => decide (l < bound ∧ r < bound)
  | .or l r => decide (l < bound ∧ r < bound)

/-- Evaluate a single `StdGateOp` against the wire-value table `vals`. -/
def StdGateOp.eval (vals : List Bool) : StdGateOp → Bool
  | .const b => b
  | .not s => !(OracleCircuit.lookup vals s)
  | .and l r => (OracleCircuit.lookup vals l) && (OracleCircuit.lookup vals r)
  | .or l r => (OracleCircuit.lookup vals l) || (OracleCircuit.lookup vals r)

/-- Set of input wire indices read by `g`. -/
def StdGateOp.inputFinset : StdGateOp → Finset Nat
  | .const _ => ∅
  | .not s => {s}
  | .and l r => {l, r}
  | .or l r => {l, r}

/-- Wire-indexed DAG Boolean circuit over `n` input wires `0 .. n - 1` and topological inner
gates `n .. n + gates.length - 1`. -/
structure StdCircuit (n : Nat) where
  -- Topologically ordered list of circuit gates.
  gates : List StdGateOp
  -- Output wire index (`< n + gates.length`).
  out : Nat
  deriving DecidableEq, Repr

/-- Decidable well-formedness check for `StdCircuit n`. -/
def StdCircuit.wellFormedBool {n : Nat} (C : StdCircuit n) : Bool :=
  decide (C.out < n + C.gates.length) &&
    (List.finRange C.gates.length).all fun i => C.gates[i].inputsLt (n + i.val)

/-- Topological well-formedness of a `StdCircuit n`. -/
def StdCircuit.WellFormed {n : Nat} (C : StdCircuit n) : Prop :=
  C.out < n + C.gates.length ∧
    ∀ i : Fin C.gates.length, C.gates[i].inputsLt (n + i.val) = true

/-- Equivalence between `StdCircuit.wellFormedBool = true` and `StdCircuit.WellFormed`. -/
theorem StdCircuit.wellFormedBool_eq_true {n : Nat} (C : StdCircuit n) :
    C.wellFormedBool = true ↔ C.WellFormed := by
  simp only [StdCircuit.wellFormedBool, StdCircuit.WellFormed, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies]

/-- Construct `StdCircuit.WellFormed` from universal `Nat`-indexed bounds. -/
theorem StdCircuit.wellFormed_of_forall {n : Nat} {C : StdCircuit n}
    (hout : C.out < n + C.gates.length)
    (hg : ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].inputsLt (n + i) = true) :
    C.WellFormed :=
  ⟨hout, fun i => hg i.val i.isLt⟩

/-- Computable enumeration of all `2 ^ n` Boolean assignments `Fin n → Bool`. -/
def allAssignmentsList : (n : Nat) → List (Assignment n)
  | 0 => [Fin.elim0]
  | n + 1 =>
      (allAssignmentsList n).map (fun x => Fin.cases (motive := fun _ => Bool) false x) ++
        (allAssignmentsList n).map (fun x => Fin.cases (motive := fun _ => Bool) true x)

/-- Every `x : Assignment n` appears in `allAssignmentsList n`. -/
theorem mem_allAssignmentsList : ∀ (n : Nat) (x : Assignment n), x ∈ allAssignmentsList n
  | 0, x => by
      have hx : x = Fin.elim0 := funext fun i => i.elim0
      subst hx
      simp [allAssignmentsList]
  | n + 1, x => by
      have hx : x = Fin.cases (motive := fun _ => Bool) (x 0) (fun i => x i.succ) :=
        funext (Fin.cases rfl (fun _ => rfl))
      have htail : (fun i => x i.succ) ∈ allAssignmentsList n :=
        mem_allAssignmentsList n (fun i => x i.succ)
      rw [hx]
      cases h0 : x 0
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, htail, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, htail, rfl⟩)

/-- `allAssignmentsList n` is always nonempty. -/
theorem allAssignmentsList_ne_nil (n : Nat) : allAssignmentsList n ≠ [] := by
  exact List.ne_nil_of_mem (mem_allAssignmentsList n (fun _ => false))

/-- Evaluate a list of `StdGateOp`s sequentially onto the wire-value prefix `vals`. -/
def evalStdGates : List StdGateOp → List Bool → List Bool
  | [], vals => vals
  | g :: gs, vals => evalStdGates gs (vals ++ [g.eval vals])

/-- Length of `evalStdGates gs vals`. -/
theorem evalStdGates_length (gs : List StdGateOp) (vals : List Bool) :
    (evalStdGates gs vals).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalStdGates]
  | cons g gs ih =>
      simp only [evalStdGates, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Sequential composition of `evalStdGates` over list append. -/
theorem evalStdGates_append (gs₁ gs₂ : List StdGateOp) (vals : List Bool) :
    evalStdGates (gs₁ ++ gs₂) vals = evalStdGates gs₂ (evalStdGates gs₁ vals) := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs₁ ih => simp [List.cons_append, evalStdGates, ih]

/-- Appending gates does not alter earlier wire values `i < vals.length`. -/
theorem evalStdGates_prefix (gs : List StdGateOp) (vals : List Bool) {i : Nat}
    (hi : i < vals.length) :
    OracleCircuit.lookup (evalStdGates gs vals) i = OracleCircuit.lookup vals i := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalStdGates]
      rw [ih (vals ++ [_]) (by simp only [List.length_append, List.length_singleton]; omega)]
      exact lookup_append_left_lt hi

/-- Value of wire `w` in `C` under input `x : Assignment n`. -/
def StdCircuit.evalWire {n : Nat} (C : StdCircuit n) (x : Assignment n) (w : Nat) : Bool :=
  OracleCircuit.lookup (evalStdGates C.gates (List.ofFn x)) w

/-- Evaluate `StdCircuit n` on input `x : Assignment n`. -/
def StdCircuit.eval {n : Nat} (C : StdCircuit n) (x : Assignment n) : Bool :=
  C.evalWire x C.out

/-- Predicate asserting that `C` computes Boolean function `f` on all inputs. -/
def StdCircuit.Computes {n : Nat} (C : StdCircuit n) (f : Assignment n → Bool) : Prop :=
  ∀ x, C.eval x = f x

/-- Look up `OracleCircuit.lookup (List.ofFn x) i` for `i < n`. -/
theorem lookup_ofFn {n i : Nat} (x : Assignment n) (hi : i < n) :
    OracleCircuit.lookup (List.ofFn x) i = x ⟨i, hi⟩ := by
  rw [lookup_eq_getElem (by simpa using hi)]
  simp

/-- Any input wire `i < n` evaluates to `x ⟨i, hi⟩`. -/
theorem StdCircuit.evalWire_input {n : Nat} (C : StdCircuit n) (x : Assignment n)
    {i : Nat} (hi : i < n) :
    C.evalWire x i = x ⟨i, hi⟩ := by
  unfold StdCircuit.evalWire
  rw [evalStdGates_prefix C.gates (List.ofFn x) (by simpa using hi)]
  exact lookup_ofFn x hi

/-- Evaluating `StdCircuit.evalWire` at gate index `n + j` (`j < C.gates.length`). -/
theorem StdCircuit.evalWire_gate {n : Nat} (C : StdCircuit n) (x : Assignment n)
    {j : Nat} (hj : j < C.gates.length) :
    C.evalWire x (n + j) =
      C.gates[j].eval (evalStdGates (C.gates.take j) (List.ofFn x)) := by
  unfold StdCircuit.evalWire
  have hsp : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1
    exact h1.symm
  conv_lhs => rw [hsp]
  rw [evalStdGates_append]
  dsimp only [evalStdGates]
  let pfx := evalStdGates (C.gates.take j) (List.ofFn x)
  have hpfx_len : pfx.length = n + j := by
    dsimp only [pfx]
    rw [evalStdGates_length, List.length_ofFn, List.length_take_of_le (Nat.le_of_lt hj)]
  rw [evalStdGates_prefix (C.gates.drop (j + 1)) _ (by
    rw [List.length_append, List.length_singleton, hpfx_len]; omega)]
  exact lookup_append_singleton_eq hpfx_len

/-- Evaluating `evalGate` on `take j` agrees with `C.evalWire` on all inputs `< n + j`. -/
theorem StdGateOp.eval_eq_evalWire {n : Nat} (C : StdCircuit n) (x : Assignment n)
    {j : Nat} (hj : j < C.gates.length) (hb : C.gates[j].inputsLt (n + j) = true) :
    C.gates[j].eval (evalStdGates (C.gates.take j) (List.ofFn x)) =
      match C.gates[j] with
      | .const b => b
      | .not s => !(C.evalWire x s)
      | .and l r => C.evalWire x l && C.evalWire x r
      | .or l r => C.evalWire x l || C.evalWire x r := by
  have hpfx_len : (evalStdGates (C.gates.take j) (List.ofFn x)).length = n + j := by
    rw [evalStdGates_length, List.length_ofFn, List.length_take_of_le (Nat.le_of_lt hj)]
  have hpref : ∀ w, w < n + j →
      OracleCircuit.lookup (evalStdGates (C.gates.take j) (List.ofFn x)) w = C.evalWire x w := by
    intro w hw
    unfold StdCircuit.evalWire
    have hsp : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
    conv_rhs => rw [hsp]
    rw [evalStdGates_append, evalStdGates_prefix (C.gates.drop j) _ (hpfx_len.symm ▸ hw)]
  cases hg : C.gates[j] with
  | const b => rfl
  | not s =>
      simp only [StdGateOp.inputsLt, hg, decide_eq_true_eq] at hb
      simp only [StdGateOp.eval, hpref s hb]
  | and l r =>
      simp only [StdGateOp.inputsLt, hg, decide_eq_true_eq] at hb
      simp only [StdGateOp.eval, hpref l hb.1, hpref r hb.2]
  | or l r =>
      simp only [StdGateOp.inputsLt, hg, decide_eq_true_eq] at hb
      simp only [StdGateOp.eval, hpref l hb.1, hpref r hb.2]

/-- Wire evaluation lemma for `.const` gates. -/
theorem StdCircuit.evalWire_const {n : Nat} {C : StdCircuit n} (x : Assignment n)
    {j : Nat} (hj : j < C.gates.length) {b : Bool} (hg : C.gates[j] = .const b) :
    C.evalWire x (n + j) = b := by
  rw [C.evalWire_gate x hj, hg]; rfl

/-- Wire evaluation lemma for `.not` gates. -/
theorem StdCircuit.evalWire_not {n : Nat} {C : StdCircuit n} (hwf : C.WellFormed)
    (x : Assignment n) {j : Nat} (hj : j < C.gates.length) {s : Nat}
    (hg : C.gates[j] = .not s) :
    C.evalWire x (n + j) = !(C.evalWire x s) := by
  have hb := hwf.2 ⟨j, hj⟩
  rw [C.evalWire_gate x hj, StdGateOp.eval_eq_evalWire C x hj hb, hg]

/-- Wire evaluation lemma for `.and` gates. -/
theorem StdCircuit.evalWire_and {n : Nat} {C : StdCircuit n} (hwf : C.WellFormed)
    (x : Assignment n) {j : Nat} (hj : j < C.gates.length) {l r : Nat}
    (hg : C.gates[j] = .and l r) :
    C.evalWire x (n + j) = (C.evalWire x l && C.evalWire x r) := by
  have hb := hwf.2 ⟨j, hj⟩
  rw [C.evalWire_gate x hj, StdGateOp.eval_eq_evalWire C x hj hb, hg]

/-- Wire evaluation lemma for `.or` gates. -/
theorem StdCircuit.evalWire_or {n : Nat} {C : StdCircuit n} (hwf : C.WellFormed)
    (x : Assignment n) {j : Nat} (hj : j < C.gates.length) {l r : Nat}
    (hg : C.gates[j] = .or l r) :
    C.evalWire x (n + j) = (C.evalWire x l || C.evalWire x r) := by
  have hb := hwf.2 ⟨j, hj⟩
  rw [C.evalWire_gate x hj, StdGateOp.eval_eq_evalWire C x hj hb, hg]

/-- Count activated inner gates (`not`/`and`/`or`) sequentially over `gs` starting from `vals`. -/
def energyOnAux : List StdGateOp → List Bool → Nat
  | [], _ => 0
  | g :: gs, vals =>
      let v := g.eval vals
      (if g.isInnerGate && v then 1 else 0) + energyOnAux gs (vals ++ [v])

/-- `energyOnAux` splits additively across list append. -/
theorem energyOnAux_append (gs₁ gs₂ : List StdGateOp) (vals : List Bool) :
    energyOnAux (gs₁ ++ gs₂) vals =
      energyOnAux gs₁ vals + energyOnAux gs₂ (evalStdGates gs₁ vals) := by
  induction gs₁ generalizing vals with
  | nil => simp [energyOnAux, evalStdGates]
  | cons g gs₁ ih =>
      simp only [List.cons_append, energyOnAux, evalStdGates, ih]
      omega

/-- Number of activated inner gates in `C` under input `x` (`EC(C, x)`). -/
def StdCircuit.energyOn {n : Nat} (C : StdCircuit n) (x : Assignment n) : Nat :=
  energyOnAux C.gates (List.ofFn x)

/-- Worst-case circuit energy complexity `EC(C) := max_x EC(C, x)`. -/
def StdCircuit.energy {n : Nat} (C : StdCircuit n) : Nat :=
  (allAssignmentsList n).foldl (fun acc x => max acc (C.energyOn x)) 0

private theorem foldl_max_ge_init {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl init
  | cons y ys ih =>
      simp only [List.foldl_cons]
      exact (Nat.le_max_left init (f y)).trans (ih _)

private theorem le_foldl_max_of_mem {α : Type} {xs : List α} {f : α → Nat} {init : Nat}
    {x : α} (hx : x ∈ xs) :
    f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact (Nat.le_max_right init (f x)).trans (foldl_max_ge_init ys f _)
      · exact ih hmem

private theorem foldl_max_le {α : Type} {xs : List α} {f : α → Nat} {init bound : Nat}
    (hinit : init ≤ bound) (hxs : ∀ x ∈ xs, f x ≤ bound) :
    xs.foldl (fun acc x => max acc (f x)) init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons y ys ih =>
      simp only [List.foldl_cons]
      exact ih (max_le hinit (hxs y List.mem_cons_self)) fun x hx =>
        hxs x (List.mem_cons_of_mem y hx)

private theorem exists_eq_foldl_max_of_ne_nil {α : Type} {xs : List α} (hne : xs ≠ []) (f : α → Nat) :
    ∃ x ∈ xs, f x = xs.foldl (fun acc y => max acc (f y)) 0 := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons y ys ih =>
      cases ys with
      | nil => exact ⟨y, List.mem_cons_self, by simp⟩
      | cons z zs =>
          have hne' : z :: zs ≠ [] := List.cons_ne_nil _ _
          have hstep : (y :: z :: zs).foldl (fun acc w => max acc (f w)) 0 =
              max (f y) ((z :: zs).foldl (fun acc w => max acc (f w)) 0) := by
            have hgen : ∀ (l : List α) (a : Nat),
                l.foldl (fun acc w => max acc (f w)) a =
                max a (l.foldl (fun acc w => max acc (f w)) 0) := by
              intro l
              induction l with
              | nil => intro a; simp
              | cons u us ihu =>
                  intro a
                  simp only [List.foldl_cons]
                  rw [ihu, ihu (max 0 (f u)), Nat.zero_max, Nat.max_assoc]
            simp only [List.foldl_cons, Nat.zero_max]
            exact hgen (z :: zs) (f y)
          obtain ⟨w, hw_mem, hw_eq⟩ := ih hne'
          rw [hstep]
          rcases Nat.le_total (f y) (f w) with hle | hle
          · refine ⟨w, List.mem_cons_of_mem y hw_mem, ?_⟩
            rw [hw_eq, max_eq_right (hw_eq ▸ hle)]
          · refine ⟨y, List.mem_cons_self, ?_⟩
            rw [← hw_eq, max_eq_left hle]

/-- Pointwise energy never exceeds worst-case circuit energy: `EC(C, x) ≤ EC(C)`. -/
theorem StdCircuit.energyOn_le_energy {n : Nat} (C : StdCircuit n) (x : Assignment n) :
    C.energyOn x ≤ C.energy :=
  le_foldl_max_of_mem (mem_allAssignmentsList n x)

/-- Upper bound on `C.energy` from a uniform bound on `C.energyOn`. -/
theorem StdCircuit.energy_le_of_forall {n : Nat} {C : StdCircuit n} {k : Nat}
    (h : ∀ x, C.energyOn x ≤ k) : C.energy ≤ k :=
  foldl_max_le (Nat.zero_le k) fun x _ => h x

/-- Worst-case circuit energy is attained at some input `x`. -/
theorem StdCircuit.exists_energyOn_eq_energy {n : Nat} (C : StdCircuit n) :
    ∃ x : Assignment n, C.energyOn x = C.energy := by
  obtain ⟨x, _, hx⟩ := exists_eq_foldl_max_of_ne_nil (allAssignmentsList_ne_nil n) C.energyOn
  exact ⟨x, hx⟩

private theorem card_filter_fin_succ (m : Nat) (p : Fin (m + 1) → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (if p 0 then 1 else 0) + (Finset.univ.filter fun i : Fin m => p i.succ).card := by
      rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]

/-- Express `energyOnAux gs vals` as the cardinality of activated inner gate indices in `Fin gs.length`. -/
theorem energyOnAux_eq_card (gs : List StdGateOp) (vals : List Bool) :
    energyOnAux gs vals =
      (Finset.univ.filter fun i : Fin gs.length =>
        gs[i].isInnerGate = true ∧
          OracleCircuit.lookup (evalStdGates gs vals) (vals.length + i.val) = true).card := by
  induction gs generalizing vals with
  | nil => simp [energyOnAux]
  | cons g gs ih =>
      let ggs := g :: gs
      rw [card_filter_fin_succ gs.length]
      have h0 : vals.length + 0 < (vals ++ [g.eval vals]).length := by simp
      have hfst : OracleCircuit.lookup (evalStdGates ggs vals)
          (vals.length + (0 : Fin (gs.length + 1)).val) = g.eval vals := by
        simp only [Fin.val_zero, ggs, evalStdGates]
        rw [evalStdGates_prefix gs _ h0, Nat.add_zero, lookup_append_singleton_eq rfl]
      have hfst_eq : (if g.isInnerGate && g.eval vals then 1 else 0) =
          if ggs[(0 : Fin (gs.length + 1))].isInnerGate = true ∧
              OracleCircuit.lookup (evalStdGates ggs vals)
                (vals.length + (0 : Fin (gs.length + 1)).val) = true then 1 else 0 := by
        rw [hfst]; have h0g : ggs[(0 : Fin (gs.length + 1))] = g := rfl
        rw [h0g]; cases g.isInnerGate <;> cases g.eval vals <;> decide
      have htail_eq :
          (Finset.univ.filter fun i : Fin gs.length =>
            ggs[i.succ].isInnerGate = true ∧
              OracleCircuit.lookup (evalStdGates ggs vals) (vals.length + i.succ.val) = true).card =
          (Finset.univ.filter fun i : Fin gs.length =>
            gs[i].isInnerGate = true ∧
              OracleCircuit.lookup (evalStdGates gs (vals ++ [g.eval vals]))
                ((vals ++ [g.eval vals]).length + i.val) = true).card := by
        rw [Finset.card_filter, Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hg_eq : ggs[i.succ] = gs[i] := rfl
        have hlen : vals.length + i.succ.val = (vals ++ [g.eval vals]).length + i.val := by
          simp only [Fin.val_succ, List.length_append, List.length_singleton]; omega
        simp only [ggs, evalStdGates] at hg_eq ⊢; rw [hg_eq, hlen]
        exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
      dsimp only [energyOnAux]; rw [hfst_eq, htail_eq, ← ih (vals ++ [g.eval vals])]

/-- Cardinality characterization of `C.energyOn x` as activated inner gates. -/
theorem StdCircuit.energyOn_eq_card {n : Nat} (C : StdCircuit n) (x : Assignment n) :
    C.energyOn x =
      (Finset.univ.filter fun i : Fin C.gates.length =>
        C.gates[i].isInnerGate = true ∧ C.evalWire x (n + i.val) = true).card := by
  unfold StdCircuit.energyOn StdCircuit.evalWire
  rw [energyOnAux_eq_card, List.length_ofFn]

/-- Upper-bound `C'.energyOn x' ≤ C.energyOn x` from an injection mapping every active inner gate
of `C'` to a distinct active inner gate of `C`. -/
theorem StdCircuit.energyOn_le_of_inj {n : Nat} {C' C : StdCircuit n}
    {x' x : Assignment n}
    (f : Fin C'.gates.length → Fin C.gates.length)
    (hinj : ∀ i₁ i₂, C'.gates[i₁].isInnerGate = true → C'.evalWire x' (n + i₁.val) = true →
      C'.gates[i₂].isInnerGate = true → C'.evalWire x' (n + i₂.val) = true →
      f i₁ = f i₂ → i₁ = i₂)
    (hmap : ∀ i, C'.gates[i].isInnerGate = true → C'.evalWire x' (n + i.val) = true →
      C.gates[f i].isInnerGate = true ∧ C.evalWire x (n + (f i).val) = true) :
    C'.energyOn x' ≤ C.energyOn x := by
  rw [C'.energyOn_eq_card, C.energyOn_eq_card]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨_, hg, hv⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap i hg hv⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    rcases Finset.mem_filter.mp hi₁ with ⟨_, hg₁, hv₁⟩
    rcases Finset.mem_filter.mp hi₂ with ⟨_, hg₂, hv₂⟩
    exact hinj i₁ i₂ hg₁ hv₁ hg₂ hv₂ heq

/-- Number of negation gates (`¬`) in `C`. -/
def StdCircuit.negCount {n : Nat} (C : StdCircuit n) : Nat :=
  C.gates.countP StdGateOp.isNot

/-- `C.negCount` equals the cardinality of `Finset.univ.filter (fun i => C.gates[i].isNot)`. -/
theorem StdCircuit.negCount_eq_card {n : Nat} (C : StdCircuit n) :
    C.negCount = (Finset.univ.filter fun i : Fin C.gates.length => C.gates[i].isNot = true).card := by
  unfold StdCircuit.negCount
  rcases C with ⟨gs, _⟩
  induction gs with
  | nil => simp
  | cons g gs ih =>
      dsimp only at ih ⊢
      let ggs := g :: gs
      rw [List.countP_cons, card_filter_fin_succ gs.length]
      have h0 : ggs[(0 : Fin (gs.length + 1))] = g := rfl
      have htail :
          (Finset.univ.filter fun i : Fin gs.length => ggs[i.succ].isNot = true) =
          (Finset.univ.filter fun i : Fin gs.length => gs[i].isNot = true) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [htail, ← ih, h0]
      cases g.isNot <;> (simp; try omega)

/-- A circuit is monotone iff it contains zero negation gates (`¬`). -/
def StdCircuit.IsMonotone {n : Nat} (C : StdCircuit n) : Prop :=
  ∀ g ∈ C.gates, g.isNot = false

/-- A circuit is `ConstFree` iff no gate in `C.gates` is `.const b`. -/
def StdCircuit.ConstFree {n : Nat} (C : StdCircuit n) : Prop :=
  ∀ g ∈ C.gates, g.isConst = false

/-- `Remark 1` validity (`SSWX19` §2.2): every `¬`-gate has an incoming wire that is either an
input wire `< n` or a binary `{∧₂, ∨₂}` gate, and no two distinct `¬`-gates share an incoming wire. -/
def StdCircuit.Remark1Valid {n : Nat} (C : StdCircuit n) : Prop :=
  (∀ i : Fin C.gates.length, ∀ s, C.gates[i] = .not s →
    s < n ∨ ∃ (hs : s - n < C.gates.length),
      C.gates[s - n].isNot = false ∧ C.gates[s - n].isConst = false) ∧
  (∀ i j : Fin C.gates.length, ∀ s, C.gates[i] = .not s → C.gates[j] = .not s → i = j)

/-- A circuit is constant-clean if it is either a trivial constant output (`gates = [.const b], out = n`)
or completely free of `.const` gates (`ConstFree`). -/
def StdCircuit.ConstClean {n : Nat} (C : StdCircuit n) : Prop :=
  (∃ b : Bool, C.gates = [.const b] ∧ C.out = n) ∨ C.ConstFree

/-- Flip bit `i` of assignment `x : Assignment n`. -/
def flipBit {n : Nat} (x : Assignment n) (i : Fin n) : Assignment n :=
  fun j => if j = i then !(x i) else x j

/-- Overwrite coordinates in `K` of `x` using values from `a`. -/
def overwrite {n : Nat} (x : Assignment n) (K : Finset (Fin n)) (a : Assignment n) :
    Assignment n :=
  fun i => if i ∈ K then a i else x i

/-- Semantic dependence of `f` on variable subset `S`. -/
def DependsOnVars {n : Nat} (f : Assignment n → Bool) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∃ x : Assignment n, f (flipBit x i) ≠ f x

/-- A Boolean function on `n` variables is non-degenerate iff it depends on all `n` variables. -/
def NonDegenerate {n : Nat} (f : Assignment n → Bool) : Prop :=
  DependsOnVars f Finset.univ

/-! ## Section 2: Faithful Compilation to `PNP.NearMaxCircuitAndLinearBounds.B2Circuit` -/

/-- `B2Op` implementing unary negation on its left input (`!(a)`). -/
def notB2Op : B2Op := ⟨true, true, false, false⟩

/-- `notB2Op` belongs to the unate basis `U_2`. -/
theorem notB2Op_isU2 : notB2Op.isU2 = true := by decide

/-- `notB2Op` evaluates to `!a` regardless of `b`. -/
@[simp] theorem notB2Op_eval (a b : Bool) : notB2Op.eval a b = !a := by
  cases a <;> cases b <;> rfl

/-- Translate a `StdGateOp` into a `B2Gate` in `U_2`. -/
def stdGateToB2 : StdGateOp → B2Gate
  | .const b => ⟨B2Op.constOp b, 0, 0⟩
  | .not s => ⟨notB2Op, s, s⟩
  | .and l r => ⟨B2Op.andOp, l, r⟩
  | .or l r => ⟨B2Op.orOp, l, r⟩

/-- Every translated `stdGateToB2` gate lies in `U_2`. -/
theorem stdGateToB2_isU2 (g : StdGateOp) : (stdGateToB2 g).op.isU2 = true := by
  cases g <;> simp [stdGateToB2, B2Op.isU2, notB2Op, B2Op.constOp, B2Op.andOp, B2Op.orOp,
    B2Op.xorOp, B2Op.xnorOp]

/-- Compile `StdCircuit n` into a `B2Circuit` (`0`-input circuits collapse directly to `B2Out.const`). -/
def StdCircuit.toB2Circuit {n : Nat} (C : StdCircuit n) : B2Circuit :=
  if hn : n = 0 then
    ⟨0, [], .const (C.eval (hn ▸ Fin.elim0))⟩
  else
    ⟨n, C.gates.map stdGateToB2, .wire C.out false⟩

/-- Compilation preserves the variable count `varCount = n`. -/
theorem StdCircuit.toB2Circuit_varCount {n : Nat} (C : StdCircuit n) :
    C.toB2Circuit.varCount = n := by
  by_cases hn : n = 0 <;> simp [StdCircuit.toB2Circuit, hn]

/-- Every gate in `C.toB2Circuit` belongs to the unate basis `U_2`. -/
theorem StdCircuit.toB2Circuit_isU2 {n : Nat} (C : StdCircuit n) :
    C.toB2Circuit.IsU2 := by
  intro g hg
  by_cases hn : n = 0
  · simp [StdCircuit.toB2Circuit, hn] at hg
  · simp only [StdCircuit.toB2Circuit, hn, ↓reduceDIte, List.mem_map] at hg
    rcases hg with ⟨g₀, _, rfl⟩
    exact stdGateToB2_isU2 g₀

/-- Well-formedness of `StdCircuit n` transfers to `C.toB2Circuit.WellFormed`. -/
theorem StdCircuit.toB2Circuit_wellFormed {n : Nat} {C : StdCircuit n}
    (hwf : C.WellFormed) : C.toB2Circuit.WellFormed := by
  by_cases hn : n = 0
  · simp only [StdCircuit.toB2Circuit, hn, ↓reduceDIte]
    exact B2Circuit.wellFormed_of_forall rfl (fun _ hi => by simp at hi)
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    simp only [StdCircuit.toB2Circuit, hn, ↓reduceDIte]
    refine B2Circuit.wellFormed_of_forall ?_ ?_
    · simp only [B2Out.valid, decide_eq_true_eq, List.length_map]
      exact hwf.1
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      have hb := hwf.2 ⟨i, hi⟩
      change C.gates[i].inputsLt (n + i) = true at hb
      cases hg : C.gates[i] with
      | const b =>
          simp only [stdGateToB2]
          exact ⟨by omega, by omega⟩
      | not s =>
          rw [hg] at hb
          simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hb
          simp only [stdGateToB2]
          exact ⟨hb, hb⟩
      | and l r =>
          rw [hg] at hb
          simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hb
          simpa only [stdGateToB2] using hb
      | or l r =>
          rw [hg] at hb
          simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hb
          simpa only [stdGateToB2] using hb

private theorem evalB2Gates_map_stdGateToB2 (gs : List StdGateOp) (vals : Word) :
    evalB2Gates (gs.map stdGateToB2) vals = evalStdGates gs vals := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, evalB2Gates, evalStdGates]
      have hbit : (stdGateToB2 g).op.eval
          (OracleCircuit.lookup vals (stdGateToB2 g).lhs)
          (OracleCircuit.lookup vals (stdGateToB2 g).rhs) = g.eval vals := by
        cases g <;> simp only [stdGateToB2, StdGateOp.eval, B2Op.andOp, B2Op.orOp, B2Op.constOp,
          notB2Op, B2Op.eval]
        · cases OracleCircuit.lookup vals 0 <;> rfl
        · cases OracleCircuit.lookup vals _ <;> rfl
        · cases OracleCircuit.lookup vals _ <;> cases OracleCircuit.lookup vals _ <;> rfl
        · cases OracleCircuit.lookup vals _ <;> cases OracleCircuit.lookup vals _ <;> rfl
      rw [hbit]
      exact ih (vals ++ [g.eval vals])

/-- Faithful semantic equivalence: `C.toB2Circuit.eval (List.ofFn x) = C.eval x`. -/
theorem StdCircuit.eval_toB2Circuit {n : Nat} (C : StdCircuit n) (x : Assignment n) :
    C.toB2Circuit.eval (List.ofFn x) = C.eval x := by
  by_cases hn : n = 0
  · subst hn
    have hx : x = Fin.elim0 := funext fun i => i.elim0
    subst hx
    simp [StdCircuit.toB2Circuit, B2Circuit.eval, B2Out.eval]
  · simp only [StdCircuit.toB2Circuit, hn, ↓reduceDIte, B2Circuit.eval, B2Out.eval,
      padInput_eq_self (List.length_ofFn), evalB2Gates_map_stdGateToB2, Bool.xor_false]
    rfl

/-! ## Section 3: Existence of `StdCircuit` & Function Energy Complexity `EC(f)` -/

private def buildShannonGates {n : Nat} (f : Assignment n → Bool) :
    (k : Nat) → k ≤ n → Assignment n → List StdGateOp → Nat × List StdGateOp
  | 0, _, acc, gs => (n + gs.length, gs ++ [.const (f acc)])
  | k + 1, hk, acc, gs =>
      let v : Fin n := ⟨k, hk⟩
      let r0 := buildShannonGates f k (Nat.le_of_lt hk) (fun u => if u = v then false else acc u) gs
      let r1 := buildShannonGates f k (Nat.le_of_lt hk) (fun u => if u = v then true else acc u) r0.2
      let w0 := r0.1
      let w1 := r1.1
      let gs1 := r1.2
      let negIdx := n + gs1.length
      let and0Idx := negIdx + 1
      let and1Idx := negIdx + 2
      let orIdx := negIdx + 3
      (orIdx, gs1 ++ [.not k, .and negIdx w0, .and k w1, .or and0Idx and1Idx])

private theorem buildShannonGates_spec {n : Nat} (f : Assignment n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n) (acc : Assignment n) (gs : List StdGateOp),
      (∀ (i : Nat) (hi : i < gs.length), gs[i].inputsLt (n + i) = true) →
      let res := buildShannonGates f k hk acc gs
      gs.length < res.2.length ∧
      res.1 < n + res.2.length ∧
      (∀ (i : Nat) (hi : i < res.2.length), res.2[i].inputsLt (n + i) = true) ∧
      (∀ (i : Nat) (hi : i < gs.length), res.2[i]? = some gs[i]) ∧
      ∀ (x : Assignment n),
        OracleCircuit.lookup (evalStdGates res.2 (List.ofFn x)) res.1 =
          f (fun i => if i.val < k then x i else acc i) := by
  intro k
  induction k with
  | zero =>
      intro hk acc gs hwf
      simp only [buildShannonGates]
      refine ⟨by simp, by simp, ?_, ?_, ?_⟩
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < gs.length
        · rw [List.getElem_append_left hlt]; exact hwf i hlt
        · have heq : i = gs.length := by omega
          subst heq
          simp [List.getElem_append_right (Nat.le_refl _), StdGateOp.inputsLt]
      · intro i hi
        rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
      · intro x
        rw [evalStdGates_append]
        dsimp only [evalStdGates]
        have hlen : (evalStdGates gs (List.ofFn x)).length = n + gs.length := by
          rw [evalStdGates_length, List.length_ofFn]
        rw [lookup_append_singleton_eq hlen]
        have hfun : (fun i : Fin n => if i.val < 0 then x i else acc i) = acc := by
          funext i; simp
        rw [hfun]
        rfl
  | succ k ih =>
      intro hk acc gs hwf
      let v : Fin n := ⟨k, hk⟩
      let acc0 : Assignment n := fun u => if u = v then false else acc u
      let acc1 : Assignment n := fun u => if u = v then true else acc u
      have ih0 := ih (Nat.le_of_lt hk) acc0 gs hwf
      set r0 := buildShannonGates f k (Nat.le_of_lt hk) acc0 gs
      have ih1 := ih (Nat.le_of_lt hk) acc1 r0.2 ih0.2.2.1
      set r1 := buildShannonGates f k (Nat.le_of_lt hk) acc1 r0.2
      have hw0_lt : r0.1 < n + r1.2.length := lt_of_lt_of_le ih0.2.1 (by omega)
      have hw1_lt : r1.1 < n + r1.2.length := ih1.2.1
      have hlen_lt : gs.length < r1.2.length := lt_trans ih0.1 ih1.1
      let tail : List StdGateOp :=
        [.not k, .and (n + r1.2.length) r0.1, .and k r1.1,
         .or (n + r1.2.length + 1) (n + r1.2.length + 2)]
      let gsOut : List StdGateOp := r1.2 ++ tail
      have hwf_out : ∀ (i : Nat) (hi : i < gsOut.length),
          gsOut[i].inputsLt (n + i) = true := by
        intro i hi
        have hi_len := hi
        simp only [gsOut, List.length_append, tail, List.length_cons, List.length_nil] at hi_len
        by_cases hlt : i < r1.2.length
        · rw [List.getElem_append_left hlt]; exact ih1.2.2.1 i hlt
        · have hge : r1.2.length ≤ i := Nat.le_of_not_lt hlt
          dsimp only [gsOut]
          rw [List.getElem_append_right hge]
          have hdiff : i - r1.2.length = 0 ∨ i - r1.2.length = 1 ∨
              i - r1.2.length = 2 ∨ i - r1.2.length = 3 := by omega
          rcases hdiff with h | h | h | h
          · simp only [h, tail, List.getElem_cons_zero, StdGateOp.inputsLt, decide_eq_true_eq]
            omega
          · simp only [h, tail, List.getElem_cons_succ, List.getElem_cons_zero,
              StdGateOp.inputsLt, decide_eq_true_eq]
            omega
          · simp only [h, tail, List.getElem_cons_succ, List.getElem_cons_zero,
              StdGateOp.inputsLt, decide_eq_true_eq]
            omega
          · simp only [h, tail, List.getElem_cons_succ, List.getElem_cons_zero,
              StdGateOp.inputsLt, decide_eq_true_eq]
            omega
      refine ⟨?_, ?_, hwf_out, ?_, ?_⟩
      · change gs.length < gsOut.length
        simp only [gsOut, List.length_append, tail, List.length_cons, List.length_nil]
        omega
      · change n + r1.2.length + 3 < n + gsOut.length
        simp only [gsOut, List.length_append, tail, List.length_cons, List.length_nil]
        omega
      · intro i hi
        have hlt1 : i < r1.2.length := lt_trans hi hlen_lt
        have hlt0 : i < r0.2.length := lt_trans hi ih0.1
        change gsOut[i]? = some gs[i]
        dsimp only [gsOut]
        have h1 := ih1.2.2.2.1 i hlt0
        have h0 := ih0.2.2.2.1 i hi
        rw [List.getElem?_append_left hlt1, h1, ← List.getElem?_eq_getElem hlt0, h0]
      · intro x
        change OracleCircuit.lookup (evalStdGates gsOut (List.ofFn x))
            (n + r1.2.length + 3) =
          f (fun i => if i.val < k + 1 then x i else acc i)
        dsimp only [gsOut]
        rw [evalStdGates_append]
        let pfx := evalStdGates r1.2 (List.ofFn x)
        have hpfx_len : pfx.length = n + r1.2.length := by
          dsimp only [pfx]; rw [evalStdGates_length, List.length_ofFn]
        have hxk : OracleCircuit.lookup pfx k = x v := by
          dsimp only [pfx]
          rw [evalStdGates_prefix r1.2 (List.ofFn x) (by rw [List.length_ofFn]; exact hk)]
          exact lookup_ofFn x hk
        have hw0_val : OracleCircuit.lookup pfx r0.1 =
            f (fun i => if i.val < k then x i else acc0 i) := by
          have hr1_pfx : evalStdGates r1.2 (List.ofFn x) =
              evalStdGates (r1.2.drop r0.2.length) (evalStdGates r0.2 (List.ofFn x)) := by
            have htake : r1.2 = r0.2 ++ r1.2.drop r0.2.length := by
              refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
              by_cases hlt : i < r0.2.length
              · rw [List.getElem_append_left hlt]
                have hlt1' : i < r1.2.length := hi1
                have heq := ih1.2.2.2.1 i hlt
                rw [List.getElem?_eq_getElem hlt1', Option.some.injEq] at heq
                exact heq
              · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_drop]
                congr 1; omega
            conv_lhs => rw [htake]
            rw [evalStdGates_append]
          dsimp only [pfx]
          rw [hr1_pfx, evalStdGates_prefix _ _ (by
            rw [evalStdGates_length, List.length_ofFn]; exact ih0.2.1)]
          exact ih0.2.2.2.2 x
        have hw1_val : OracleCircuit.lookup pfx r1.1 =
            f (fun i => if i.val < k then x i else acc1 i) := ih1.2.2.2.2 x
        have htail_eval :
            evalStdGates tail pfx =
              pfx ++ [!(x v), (!(x v)) && OracleCircuit.lookup pfx r0.1,
                x v && OracleCircuit.lookup pfx r1.1,
                ((!(x v)) && OracleCircuit.lookup pfx r0.1) ||
                  (x v && OracleCircuit.lookup pfx r1.1)] := by
          dsimp only [tail, evalStdGates]
          have h1 : (StdGateOp.not k).eval pfx = !(x v) := by
            simp only [StdGateOp.eval, hxk]
          rw [h1]
          have h2 : (StdGateOp.and (n + r1.2.length) r0.1).eval (pfx ++ [!(x v)]) =
              ((!(x v)) && OracleCircuit.lookup pfx r0.1) := by
            dsimp only [StdGateOp.eval]
            rw [lookup_append_singleton_eq hpfx_len,
              lookup_append_left_lt (hpfx_len.symm ▸ hw0_lt)]
          rw [h2]
          have h3 : (StdGateOp.and k r1.1).eval
              (pfx ++ [!(x v)] ++ [(!(x v)) && OracleCircuit.lookup pfx r0.1]) =
              (x v && OracleCircuit.lookup pfx r1.1) := by
            dsimp only [StdGateOp.eval]
            simp only [List.append_assoc]
            have hkp : k < pfx.length := hpfx_len ▸ Nat.lt_of_lt_of_le hk (Nat.le_add_right n r1.2.length)
            have hw1p : r1.1 < pfx.length := hpfx_len ▸ hw1_lt
            rw [lookup_append_left_lt hkp, hxk, lookup_append_left_lt hw1p]
          rw [h3]
          have h4 : (StdGateOp.or (n + r1.2.length + 1) (n + r1.2.length + 2)).eval
              (pfx ++ [!(x v)] ++ [(!(x v)) && OracleCircuit.lookup pfx r0.1] ++
                [x v && OracleCircuit.lookup pfx r1.1]) =
              (((!(x v)) && OracleCircuit.lookup pfx r0.1) ||
                (x v && OracleCircuit.lookup pfx r1.1)) := by
            simp only [StdGateOp.eval, List.append_assoc, List.cons_append, List.nil_append]
            rw [(lookup_append_right_eq hpfx_len).1, (lookup_append_right_eq hpfx_len).2]
          rw [h4]
          simp [List.append_assoc]
        rw [htail_eval]
        have hlen3 : (pfx ++ [!(x v), (!(x v)) && OracleCircuit.lookup pfx r0.1,
            x v && OracleCircuit.lookup pfx r1.1]).length = n + r1.2.length + 3 := by
          simp [hpfx_len]
        rw [show pfx ++ [!(x v), (!(x v)) && OracleCircuit.lookup pfx r0.1,
            x v && OracleCircuit.lookup pfx r1.1,
            ((!(x v)) && OracleCircuit.lookup pfx r0.1) ||
              (x v && OracleCircuit.lookup pfx r1.1)] =
            (pfx ++ [!(x v), (!(x v)) && OracleCircuit.lookup pfx r0.1,
              x v && OracleCircuit.lookup pfx r1.1]) ++
            [((!(x v)) && OracleCircuit.lookup pfx r0.1) ||
              (x v && OracleCircuit.lookup pfx r1.1)] by simp]
        rw [lookup_append_singleton_eq hlen3, hw0_val, hw1_val]
        cases hxv : x v
        · simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false]
          congr 1; funext i
          by_cases hik : i.val < k
          · have hik1 : i.val < k + 1 := by omega
            simp [hik, hik1]
          · by_cases heq : i.val = k
            · have hiv : i = v := Fin.ext heq
              rw [hiv]
              simp [v, acc0, hxv]
            · have hik1 : ¬ (i.val < k + 1) := by omega
              have hiv : i ≠ v := fun h => heq (congrArg Fin.val h)
              simp [acc0, hik, hik1, hiv]
        · simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or]
          congr 1; funext i
          by_cases hik : i.val < k
          · have hik1 : i.val < k + 1 := by omega
            simp [hik, hik1]
          · by_cases heq : i.val = k
            · have hiv : i = v := Fin.ext heq
              rw [hiv]
              simp [v, acc1, hxv]
            · have hik1 : ¬ (i.val < k + 1) := by omega
              have hiv : i ≠ v := fun h => heq (congrArg Fin.val h)
              simp [acc1, hik, hik1, hiv]
where
  lookup_append_right_eq {l : List Bool} {m : Nat} (hl : l.length = m) :
      ∀ {a b c : Bool},
        (OracleCircuit.lookup (l ++ [a, b, c]) (m + 1) = b) ∧
        (OracleCircuit.lookup (l ++ [a, b, c]) (m + 2) = c) := by
    intro a b c
    subst hl
    constructor <;> simp [OracleCircuit.lookup]

/-- Every total Boolean function `f : Assignment n → Bool` is computed by a well-formed `StdCircuit n`. -/
theorem exists_stdCircuit_computes {n : Nat} (f : Assignment n → Bool) :
    ∃ C : StdCircuit n, C.WellFormed ∧ C.Computes f := by
  let res := buildShannonGates f n (Nat.le_refl n) (fun _ => false) []
  have hspec := buildShannonGates_spec f n (Nat.le_refl n) (fun _ => false) [] (fun _ hi => by simp at hi)
  refine ⟨⟨res.2, res.1⟩, StdCircuit.wellFormed_of_forall hspec.2.1 hspec.2.2.1, fun x => ?_⟩
  change OracleCircuit.lookup (evalStdGates res.2 (List.ofFn x)) res.1 = f x
  rw [hspec.2.2.2.2 x]
  congr 1; funext i
  simp

/-- Circuit energy complexity `EC(f)` of a Boolean function `f : (Fin n → Bool) → Bool`:
the minimum `C.energy` over all well-formed standard-basis circuits `C` computing `f`. -/
noncomputable def energyComplexity {n : Nat} (f : Assignment n → Bool) : Nat :=
  @Nat.find (fun k => ∃ C : StdCircuit n, C.WellFormed ∧ C.Computes f ∧ C.energy ≤ k)
    (Classical.decPred _)
    (let ⟨C, hwf, hc⟩ := exists_stdCircuit_computes f; ⟨C.energy, C, hwf, hc, le_rfl⟩)

/-- There exists a well-formed circuit `C` computing `f` with `C.energy ≤ energyComplexity f`. -/
theorem exists_circuit_energyComplexity {n : Nat} (f : Assignment n → Bool) :
    ∃ C : StdCircuit n, C.WellFormed ∧ C.Computes f ∧ C.energy ≤ energyComplexity f := by
  unfold energyComplexity
  exact @Nat.find_spec
    (fun k => ∃ C : StdCircuit n, C.WellFormed ∧ C.Computes f ∧ C.energy ≤ k)
    (Classical.decPred _) _

/-- Upper bound on `energyComplexity f` from any well-formed circuit computing `f`. -/
theorem energyComplexity_le {n : Nat} {f : Assignment n → Bool} {C : StdCircuit n}
    (hwf : C.WellFormed) (hf : C.Computes f) :
    energyComplexity f ≤ C.energy := by
  unfold energyComplexity
  exact @Nat.find_min'
    (fun k => ∃ C : StdCircuit n, C.WellFormed ∧ C.Computes f ∧ C.energy ≤ k)
    (Classical.decPred _) _ C.energy ⟨C, hwf, hf, le_rfl⟩

/-- `energyComplexity` respects pointwise equality of Boolean functions. -/
theorem energyComplexity_congr {n : Nat} {f g : Assignment n → Bool} (hfg : ∀ x, f x = g x) :
    energyComplexity f = energyComplexity g := by
  apply le_antisymm
  · obtain ⟨C, hwf, hc, he⟩ := exists_circuit_energyComplexity g
    exact (energyComplexity_le hwf fun x => (hc x).trans (hfg x).symm).trans he
  · obtain ⟨C, hwf, hc, he⟩ := exists_circuit_energyComplexity f
    exact (energyComplexity_le hwf fun x => (hc x).trans (hfg x)).trans he

/-- Constant Boolean functions have energy complexity `0`. -/
theorem energyComplexity_const_eq_zero {n : Nat} {f : Assignment n → Bool}
    (hconst : ∀ x y, f x = f y) :
    energyComplexity f = 0 := by
  let b := f (fun _ => false)
  let C : StdCircuit n := ⟨[.const b], n⟩
  have hwf : C.WellFormed := StdCircuit.wellFormed_of_forall (by simp [C]) fun i hi => by
    have : i = 0 := by simp [C] at hi; exact hi
    subst this; rfl
  have hc : C.Computes f := fun x => by
    have hcout : C.eval x = C.evalWire x (n + 0) := rfl
    rw [hcout, C.evalWire_const x (by simp [C]) rfl, hconst x (fun _ => false)]
  have he : C.energy ≤ 0 := StdCircuit.energy_le_of_forall fun x => by
    simp [C, StdCircuit.energyOn, energyOnAux, StdGateOp.isInnerGate]
  exact Nat.eq_zero_of_le_zero ((energyComplexity_le hwf hc).trans he)

/-! ## Section 4: Dead-Gate-Safe `Remark 1` Normalization & `Lemma 2` -/

/-- Symbolic reference produced during topological constant folding and `¬`-normalization. -/
inductive SimpRef where
  -- Constant Boolean value.
  | const (b : Bool)
  -- Wire index in the simplified circuit.
  | wire (w : Nat)
  deriving DecidableEq, Repr

private def findNotGate (u : Nat) : List StdGateOp → Option Nat
  | [] => none
  | g :: gs =>
      if g == .not u then some 0
      else (findNotGate u gs).map (· + 1)

private theorem findNotGate_some {u k : Nat} {gs : List StdGateOp}
    (h : findNotGate u gs = some k) : k < gs.length ∧ gs[k]? = some (.not u) := by
  induction gs generalizing k with
  | nil => simp [findNotGate] at h
  | cons g gs ih =>
      simp only [findNotGate] at h
      split_ifs at h with heq
      · simp only [Option.some.injEq] at h
        subst h
        simp [beq_iff_eq.mp heq]
      · rcases Option.map_eq_some_iff.mp h with ⟨k', hk', rfl⟩
        have ih' := ih hk'
        exact ⟨Nat.succ_lt_succ ih'.1, ih'.2⟩

private theorem findNotGate_none {u : Nat} {gs : List StdGateOp}
    (h : findNotGate u gs = none) : ∀ g ∈ gs, g ≠ .not u := by
  induction gs with
  | nil => intro _ hg; cases hg
  | cons g gs ih =>
      simp only [findNotGate] at h
      by_cases heq : (g == .not u) = true
      · simp [heq] at h
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at h
        intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hm
        · exact fun hc => heq (beq_iff_eq.mpr hc)
        · exact ih h g' hm

private def simpStep (n : Nat) (st : List SimpRef × List StdGateOp) (g : StdGateOp) :
    List SimpRef × List StdGateOp :=
  let rep := st.1
  let gs := st.2
  let refOf := fun w => rep.getD w (.const false)
  match g with
  | .const b => (rep ++ [.const b], gs)
  | .not s =>
      match refOf s with
      | .const b => (rep ++ [.const (!b)], gs)
      | .wire u =>
          if u ≥ n then
            match gs[u - n]? with
            | some (.not u₀) => (rep ++ [.wire u₀], gs)
            | _ =>
                match findNotGate u gs with
                | some k => (rep ++ [.wire (n + k)], gs)
                | none => (rep ++ [.wire (n + gs.length)], gs ++ [.not u])
          else
            match findNotGate u gs with
            | some k => (rep ++ [.wire (n + k)], gs)
            | none => (rep ++ [.wire (n + gs.length)], gs ++ [.not u])
  | .and l r =>
      match refOf l, refOf r with
      | .const false, _ => (rep ++ [.const false], gs)
      | _, .const false => (rep ++ [.const false], gs)
      | .const true, rf => (rep ++ [rf], gs)
      | lf, .const true => (rep ++ [lf], gs)
      | .wire u, .wire v => (rep ++ [.wire (n + gs.length)], gs ++ [.and u v])
  | .or l r =>
      match refOf l, refOf r with
      | .const true, _ => (rep ++ [.const true], gs)
      | _, .const true => (rep ++ [.const true], gs)
      | .const false, rf => (rep ++ [rf], gs)
      | lf, .const false => (rep ++ [lf], gs)
      | .wire u, .wire v => (rep ++ [.wire (n + gs.length)], gs ++ [.or u v])

private def evalSimpRef (vals : List Bool) : SimpRef → Bool
  | .const b => b
  | .wire w => OracleCircuit.lookup vals w

/-- Single-pass topological constant-folding and `Remark 1` normalization under optional coordinate
substitution `subst : Fin n → Option Bool`. -/
def simplifyWithSubst {n : Nat} (subst : Fin n → Option Bool) (C : StdCircuit n) :
    StdCircuit n :=
  let initRep : List SimpRef :=
    (List.finRange n).map fun i =>
      match subst i with
      | some b => .const b
      | none => .wire i.val
  let st := C.gates.foldl (simpStep n) (initRep, [])
  match st.1.getD C.out (.const false) with
  | .const b => ⟨[.const b], n⟩
  | .wire w => ⟨st.2, w⟩

/-- Constant-fold and `Remark 1`-normalize a circuit without variable substitutions. -/
def simplifyConstFold {n : Nat} (C : StdCircuit n) : StdCircuit n :=
  simplifyWithSubst (fun _ => none) C

private def markReach (n : Nat) (gs : List StdGateOp) : Nat → Finset Nat → Finset Nat
  | 0, S => S
  | j + 1, S =>
      let S' :=
        if n + j ∈ S then
          match gs[j]? with
          | some g => S ∪ g.inputFinset
          | none => S
        else S
      markReach n gs j S'

private theorem markReach_subset {n : Nat} (gs : List StdGateOp) :
    ∀ k S, S ⊆ markReach n gs k S
  | 0, _ => Finset.Subset.rfl
  | k + 1, S => by
      dsimp only [markReach]
      split_ifs
      · cases gs[k]? <;>
          [exact markReach_subset gs k S;
           exact Finset.Subset.trans Finset.subset_union_left (markReach_subset gs k _)]
      · exact markReach_subset gs k S

private theorem markReach_mono {n : Nat} (gs : List StdGateOp) :
    ∀ k {S₁ S₂ : Finset Nat}, S₁ ⊆ S₂ → markReach n gs k S₁ ⊆ markReach n gs k S₂
  | 0, _, _, h => h
  | k + 1, S₁, S₂, h => by
      dsimp only [markReach]
      split_ifs with h1 h2
      · cases hg : gs[k]?
        · exact markReach_mono gs k h
        · exact markReach_mono gs k (Finset.union_subset_union_left h)
      · exact absurd (h h1) h2
      · cases hg : gs[k]?
        · exact markReach_mono gs k h
        · exact markReach_mono gs k (Finset.Subset.trans h Finset.subset_union_left)
      · exact markReach_mono gs k h

private theorem markReach_closed_aux {n : Nat} (gs : List StdGateOp)
    (hwf : ∀ i : Fin gs.length, gs[i].inputsLt (n + i.val) = true) :
    ∀ k S, ∀ j < k, ∀ hj : j < gs.length, n + j ∈ markReach n gs k S →
      ∀ u ∈ gs[j].inputFinset, u ∈ markReach n gs k S := by
  intro k
  induction k with
  | zero => intro S j hj; omega
  | succ k ih =>
      intro S j hjk hj hmem u hu
      dsimp only [markReach] at hmem ⊢
      by_cases hjk_eq : j = k
      · subst hjk_eq
        by_cases hk : n + j ∈ S
        · simp only [hk, ↓reduceIte, List.getElem?_eq_getElem hj]
          exact markReach_subset gs j _ (Finset.mem_union_right _ hu)
        · simp only [hk, ↓reduceIte] at hmem
          have hno : ∀ m R, (∀ i < m, ∀ hi : i < gs.length, ∀ w ∈ gs[i].inputFinset, w < n + j) →
              n + j ∉ R → n + j ∉ markReach n gs m R := by
            intro m
            induction m with
            | zero => intro R _ hnr; exact hnr
            | succ m ihm =>
                intro R hlt hnr
                dsimp only [markReach]
                split_ifs with hm
                · cases hg : gs[m]? with
                  | none => exact ihm R (fun i hi => hlt i (by omega)) hnr
                  | some g =>
                      refine ihm _ (fun i hi => hlt i (by omega)) ?_
                      intro hu_in
                      rcases Finset.mem_union.mp hu_in with hR | hg_in
                      · exact hnr hR
                      · have hm_lt : m < gs.length := List.getElem?_eq_some_iff.mp hg |>.1
                        have hg_eq : g = gs[m] := by
                          rw [List.getElem?_eq_getElem hm_lt] at hg
                          exact (Option.some.inj hg).symm
                        have := hlt m (Nat.lt_succ_self m) hm_lt (n + j) (hg_eq ▸ hg_in)
                        omega
                · exact ihm R (fun i hi => hlt i (by omega)) hnr
          have hlt_all : ∀ i < j, ∀ hi : i < gs.length, ∀ w ∈ gs[i].inputFinset, w < n + j := by
            intro i hij hi w hw
            have hb := hwf ⟨i, hi⟩
            change gs[i].inputsLt (n + i) = true at hb
            cases hg : gs[i] <;> rw [hg] at hb hw
            · simp [StdGateOp.inputFinset] at hw
            · simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hb
              simp only [StdGateOp.inputFinset, Finset.mem_singleton] at hw
              subst hw; omega
            · simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hb
              simp only [StdGateOp.inputFinset, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> omega
            · simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hb
              simp only [StdGateOp.inputFinset, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> omega
          exact absurd hmem (hno j S hlt_all hk)
      · have hlt : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk) hjk_eq
        by_cases hk : n + k ∈ S
        · simp only [hk, ↓reduceIte] at hmem ⊢
          cases hg : gs[k]? <;> simp only [hg] at hmem ⊢
          · exact ih S j hlt hj hmem u hu
          · exact ih _ j hlt hj hmem u hu
        · simp only [hk, ↓reduceIte] at hmem ⊢
          exact ih S j hlt hj hmem u hu

private def remapWire (n : Nat) (kept : List Nat) (w : Nat) : Nat :=
  if w < n then w else n + kept.idxOf (w - n)

private def remapGate (n : Nat) (kept : List Nat) : StdGateOp → StdGateOp
  | .const b => .const b
  | .not s => .not (remapWire n kept s)
  | .and l r => .and (remapWire n kept l) (remapWire n kept r)
  | .or l r => .or (remapWire n kept l) (remapWire n kept r)

/-- Dead-gate elimination (`pruneUnreachable`): retains only the gates reachable from `C.out`,
preserving well-formedness, evaluation, `Remark1Valid`, and never increasing `energyOn`. -/
def pruneUnreachable {n : Nat} (C : StdCircuit n) : StdCircuit n :=
  let reach := markReach n C.gates C.gates.length {C.out}
  let kept := (List.range C.gates.length).filter fun j => decide (n + j ∈ reach)
  let newGates := kept.map fun j => remapGate n kept (C.gates.getD j (.const false))
  ⟨newGates, remapWire n kept C.out⟩

/-- `Remark 1` normalization with dead-gate elimination: constant-folds, removes `¬¬` and
duplicate `¬` gates, and prunes unreachable gates. -/
def normalizeRemark1 {n : Nat} (C : StdCircuit n) : StdCircuit n :=
  pruneUnreachable (simplifyConstFold C)

-- Let's prove the core specification theorems for `simplifyWithSubst` and `pruneUnreachable`!
private def simpStateInv {n : Nat} (subst : Fin n → Option Bool) (C : StdCircuit n)
    (k : Nat) (st : List SimpRef × List StdGateOp) : Prop :=
  st.1.length = n + k ∧
  (∀ i : Fin st.2.length, st.2[i].inputsLt (n + i.val) = true) ∧
  (∀ r ∈ st.1, match r with | .const _ => True | .wire w => w < n + st.2.length) ∧
  (∀ g ∈ st.2, g.isConst = false) ∧
  (∀ i : Fin st.2.length, ∀ s, st.2[i] = .not s →
    s < n ∨ ∃ (hs : s - n < st.2.length), st.2[s - n].isNot = false ∧ st.2[s - n].isConst = false) ∧
  (∀ i j : Fin st.2.length, ∀ s, st.2[i] = .not s → st.2[j] = .not s → i = j) ∧
  (∀ r ∈ st.1, ∀ w, r = .wire w → ∀ i : Fin n, subst i ≠ none → w ≠ i.val) ∧
  (∀ g ∈ st.2, ∀ u ∈ g.inputFinset, ∀ i : Fin n, subst i ≠ none → u ≠ i.val) ∧
  (∀ x : Assignment n, ∀ w, w < n + k →
    evalSimpRef (evalStdGates st.2 (List.ofFn x)) (st.1.getD w (.const false)) =
      C.evalWire (fun i => (subst i).getD (x i)) w) ∧
  (∃ orig : Fin st.2.length → Fin C.gates.length,
    Function.Injective orig ∧
    (∀ m : Fin st.2.length, (orig m).val < k) ∧
    (∀ m : Fin st.2.length, st.2[m].isNot = C.gates[orig m].isNot) ∧
    (∀ m : Fin st.2.length, C.gates[orig m].isInnerGate = true) ∧
    (∀ x : Assignment n, ∀ m : Fin st.2.length,
      OracleCircuit.lookup (evalStdGates st.2 (List.ofFn x)) (n + m.val) =
        C.evalWire (fun i => (subst i).getD (x i)) (n + (orig m).val)) ∧
    (∀ k₀ : Fin C.gates.length, ∀ s, k₀.val < k → C.gates[k₀] = .not s →
      (∃ b, st.1.getD s (.const false) = .const b) → ∀ m : Fin st.2.length, orig m ≠ k₀))

private theorem simpRef_getD_eq {rep : List SimpRef} {w : Nat} (hw : w < rep.length) :
    rep.getD w (.const false) = rep[w] := by
  simp [List.getD, List.getElem?_eq_getElem hw]

private theorem simpStateInv_init {n : Nat} (subst : Fin n → Option Bool) (C : StdCircuit n) :
    simpStateInv subst C 0
      ((List.finRange n).map fun i => match subst i with | some b => .const b | none => .wire i.val,
        ([] : List StdGateOp)) := by
  refine ⟨by simp, fun m => False.elim (Nat.not_lt_zero m.val (by exact m.isLt)), ?_, by simp,
    fun m => False.elim (Nat.not_lt_zero m.val (by exact m.isLt)),
    fun m => False.elim (Nat.not_lt_zero m.val (by exact m.isLt)), ?_, by simp, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with ⟨i, rfl⟩
    cases subst i with
    | some b => trivial
    | none => simp [i.isLt]
  · intro r hr w hw i hsub
    simp only [List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with ⟨i', hi'⟩
    cases hs : subst i' with
    | some b => simp [hs] at hi'; subst hi'; cases hw
    | none =>
        simp only [hs] at hi'
        subst hi'
        injection hw with hval
        intro hw_eq
        have : i = i' := Fin.ext (hw_eq.symm.trans hval.symm)
        subst this
        exact absurd hs hsub
  · intro x w hw
    have hw_lt : w < n := by omega
    rw [simpRef_getD_eq (by simp [hw_lt])]
    simp only [List.getElem_map, List.getElem_finRange]
    rw [C.evalWire_input _ hw_lt]
    change evalSimpRef (evalStdGates [] (List.ofFn x))
        (match subst ⟨w, hw_lt⟩ with | some b => .const b | none => .wire w) =
      (subst ⟨w, hw_lt⟩).getD (x ⟨w, hw_lt⟩)
    cases subst ⟨w, hw_lt⟩ with
    | some b => simp [evalSimpRef]
    | none =>
        simp only [evalSimpRef, Option.getD_none, evalStdGates]
        exact lookup_ofFn x hw_lt
  · exact ⟨fun m => False.elim (Nat.not_lt_zero m.val (by exact m.isLt)),
      fun m => False.elim (Nat.not_lt_zero m.val (by exact m.isLt)),
      fun m => False.elim (Nat.not_lt_zero m.val (by exact m.isLt)),
      fun m => False.elim (Nat.not_lt_zero m.val (by exact m.isLt)),
      fun m => False.elim (Nat.not_lt_zero m.val (by exact m.isLt)),
      fun _ m => False.elim (Nat.not_lt_zero m.val (by exact m.isLt)),
      fun _ _ _ _ _ m => False.elim (Nat.not_lt_zero m.val (by exact m.isLt))⟩

private theorem simpStep_preserves {n : Nat} (subst : Fin n → Option Bool)
    {C : StdCircuit n} (hwf : C.WellFormed)
    {k : Nat} (hk : k < C.gates.length) {st : List SimpRef × List StdGateOp}
    (hinv : simpStateInv subst C k st) :
    simpStateInv subst C (k + 1) (simpStep n st C.gates[k]) := by
  rcases hinv with ⟨hlen, hgs_wf, hrep_bd, hno_const, hrem1_a, hrem1_b, hno_sub_r,
    hno_sub_g, heval_rep, orig, horig_inj, horig_lt, horig_not, horig_inner, heval_orig, horig_avoid⟩
  have hgk_wf := hwf.2 ⟨k, hk⟩
  change C.gates[k].inputsLt (n + k) = true at hgk_wf
  -- Helper to lift existing `rep` invariants when appending 1 element without adding gates
  have mk_no_gate : ∀ r_new : SimpRef,
      (match r_new with | .const _ => True | .wire w => w < n + st.2.length) →
      (∀ w, r_new = .wire w → ∀ i : Fin n, subst i ≠ none → w ≠ i.val) →
      (∀ x : Assignment n, evalSimpRef (evalStdGates st.2 (List.ofFn x)) r_new =
        C.evalWire (fun i => (subst i).getD (x i)) (n + k)) →
      simpStateInv subst C (k + 1) (st.1 ++ [r_new], st.2) := by
    intro r_new hr_bd hr_sub hr_eval
    refine ⟨by simp [hlen]; omega, hgs_wf, ?_, hno_const, hrem1_a, hrem1_b, ?_, hno_sub_g, ?_, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hm | hm
      · exact hrep_bd r hm
      · simp only [List.mem_singleton] at hm; subst hm; exact hr_bd
    · intro r hr w hw i hsub
      rcases List.mem_append.mp hr with hm | hm
      · exact hno_sub_r r hm w hw i hsub
      · simp only [List.mem_singleton] at hm; subst hm; exact hr_sub w hw i hsub
    · intro x w hw
      have hw_len : w < (st.1 ++ [r_new]).length := by
        simp only [List.length_append, List.length_singleton, hlen]; omega
      rw [simpRef_getD_eq hw_len]
      by_cases hlt : w < n + k
      · rw [List.getElem_append_left (by omega)]
        have hev := heval_rep x w hlt
        rw [simpRef_getD_eq (by omega)] at hev
        exact hev
      · have heq : w = n + k := by omega
        subst heq
        rw [List.getElem_append_right (by omega)]
        simp only [hlen, Nat.sub_self, List.getElem_singleton]
        exact hr_eval x
    · refine ⟨orig, horig_inj, fun m => Nat.lt_succ_of_lt (horig_lt m), horig_not,
        horig_inner, heval_orig, fun k₀ s hk0_lt hk0_not hsb m => ?_⟩
      by_cases hk0_eq : k₀.val = k
      · have hm_lt := horig_lt m
        intro heq
        have := congrArg Fin.val heq
        omega
      · have hk0_lt' : k₀.val < k := by omega
        have hbw := hwf.2 k₀
        change C.gates[k₀].inputsLt (n + k₀.val) = true at hbw
        rw [hk0_not] at hbw
        simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
        rcases hsb with ⟨b, hb⟩
        have hs_len1 : s < (st.1 ++ [r_new]).length := by
          simp only [List.length_append, List.length_singleton, hlen]; omega
        have hs_len0 : s < st.1.length := by rw [hlen]; omega
        rw [simpRef_getD_eq hs_len1, List.getElem_append_left hs_len0,
          ← simpRef_getD_eq hs_len0] at hb
        exact horig_avoid k₀ s hk0_lt' hk0_not ⟨b, hb⟩ m
  -- Helper to lift invariants when appending 1 gate `g_new`
  have mk_add_gate : ∀ (g_new : StdGateOp)
      (hg_wf : g_new.inputsLt (n + st.2.length) = true)
      (hg_nc : g_new.isConst = false)
      (hg_r1a : ∀ s, g_new = .not s →
        s < n ∨ ∃ (hs : s - n < st.2.length), st.2[s - n].isNot = false ∧ st.2[s - n].isConst = false)
      (hg_r1b : ∀ s, g_new = .not s → ∀ i : Fin st.2.length, st.2[i] ≠ .not s)
      (hg_sub : ∀ u ∈ g_new.inputFinset, ∀ i : Fin n, subst i ≠ none → u ≠ i.val)
      (hg_not : g_new.isNot = C.gates[k].isNot)
      (hg_inner : C.gates[k].isInnerGate = true)
      (hg_no_avoid : ∀ s, C.gates[k] = .not s → ¬ ∃ b, st.1.getD s (.const false) = .const b)
      (hg_eval : ∀ x : Assignment n,
        g_new.eval (evalStdGates st.2 (List.ofFn x)) =
          C.evalWire (fun i => (subst i).getD (x i)) (n + k)),
      simpStateInv subst C (k + 1)
        (st.1 ++ [.wire (n + st.2.length)], st.2 ++ [g_new]) := by
    intro g_new hg_wf hg_nc hg_r1a hg_r1b hg_sub hg_not hg_inner hg_no_avoid hg_eval
    have hap_eval : ∀ x : Assignment n,
        evalStdGates (st.2 ++ [g_new]) (List.ofFn x) =
          evalStdGates st.2 (List.ofFn x) ++ [g_new.eval (evalStdGates st.2 (List.ofFn x))] := by
      intro x; rw [evalStdGates_append]; rfl
    have hgs_len : ∀ x : Assignment n,
        (evalStdGates st.2 (List.ofFn x)).length = n + st.2.length := by
      intro x; rw [evalStdGates_length, List.length_ofFn]
    refine ⟨by simp [hlen]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      let gs' := st.2 ++ [g_new]
      have hi_len : i.val < st.2.length + 1 := by simpa using i.isLt
      by_cases hlt : i.val < st.2.length
      · change gs'[i.val].inputsLt (n + i.val) = true
        dsimp only [gs']
        rw [List.getElem_append_left hlt]; exact hgs_wf ⟨i.val, hlt⟩
      · have heq : i.val = st.2.length := by omega
        change gs'[i.val].inputsLt (n + i.val) = true
        dsimp only [gs']
        rw [List.getElem_append_right (Nat.le_of_eq heq.symm)]
        simp only [heq, Nat.sub_self, List.getElem_singleton]
        exact hg_wf
    · intro r hr
      dsimp only at hr ⊢
      rcases List.mem_append.mp hr with hm | hm
      · have hbd := hrep_bd r hm
        cases r with
        | const _ => trivial
        | wire w => simp only [List.length_append, List.length_singleton]; omega
      · simp only [List.mem_singleton] at hm; subst hm
        simp only [List.length_append, List.length_singleton]; omega
    · intro g hm
      dsimp only at hm
      rcases List.mem_append.mp hm with hm' | hm'
      · exact hno_const g hm'
      · simp only [List.mem_singleton] at hm'; subst hm'; exact hg_nc
    · intro i s hnot
      dsimp only at hnot ⊢
      let gs' := st.2 ++ [g_new]
      have hi_len : i.val < st.2.length + 1 := by simpa using i.isLt
      change gs'[i.val] = .not s at hnot
      by_cases hlt : i.val < st.2.length
      · dsimp only [gs'] at hnot
        rw [List.getElem_append_left hlt] at hnot
        rcases hrem1_a ⟨i.val, hlt⟩ s hnot with hs_n | ⟨hs_lt, hsn, hsc⟩
        · exact Or.inl hs_n
        · right
          have hsn_lt : s - n < gs'.length := by dsimp only [gs']; simp; omega
          refine ⟨hsn_lt, ?_, ?_⟩
          · change (gs'[s - n]'hsn_lt).isNot = false
            dsimp only [gs']; rw [List.getElem_append_left hs_lt]; exact hsn
          · change (gs'[s - n]'hsn_lt).isConst = false
            dsimp only [gs']; rw [List.getElem_append_left hs_lt]; exact hsc
      · have heq : i.val = st.2.length := by omega
        dsimp only [gs'] at hnot
        rw [List.getElem_append_right (Nat.le_of_eq heq.symm)] at hnot
        simp only [heq, Nat.sub_self, List.getElem_singleton] at hnot
        rcases hg_r1a s hnot with hs_n | ⟨hs_lt, hsn, hsc⟩
        · exact Or.inl hs_n
        · right
          have hsn_lt : s - n < gs'.length := by dsimp only [gs']; simp; omega
          refine ⟨hsn_lt, ?_, ?_⟩
          · change (gs'[s - n]'hsn_lt).isNot = false
            dsimp only [gs']; rw [List.getElem_append_left hs_lt]; exact hsn
          · change (gs'[s - n]'hsn_lt).isConst = false
            dsimp only [gs']; rw [List.getElem_append_left hs_lt]; exact hsc
    · intro i j s hi hj
      dsimp only at hi hj
      let gs' := st.2 ++ [g_new]
      have hi_len : i.val < st.2.length + 1 := by simpa using i.isLt
      have hj_len : j.val < st.2.length + 1 := by simpa using j.isLt
      change gs'[i.val] = .not s at hi
      change gs'[j.val] = .not s at hj
      dsimp only [gs'] at hi hj
      by_cases hli : i.val < st.2.length <;> by_cases hlj : j.val < st.2.length
      · rw [List.getElem_append_left hli] at hi
        rw [List.getElem_append_left hlj] at hj
        have h12 : (⟨i.val, hli⟩ : Fin st.2.length) = ⟨j.val, hlj⟩ :=
          hrem1_b ⟨i.val, hli⟩ ⟨j.val, hlj⟩ s hi hj
        exact Fin.ext (congrArg (@Fin.val st.2.length) h12)
      · have heq : j.val = st.2.length := by omega
        rw [List.getElem_append_left hli] at hi
        rw [List.getElem_append_right (Nat.le_of_eq heq.symm)] at hj
        simp only [heq, Nat.sub_self, List.getElem_singleton] at hj
        exact absurd hi (hg_r1b s hj ⟨i.val, hli⟩)
      · have heq : i.val = st.2.length := by omega
        rw [List.getElem_append_right (Nat.le_of_eq heq.symm)] at hi
        simp only [heq, Nat.sub_self, List.getElem_singleton] at hi
        rw [List.getElem_append_left hlj] at hj
        exact absurd hj (hg_r1b s hi ⟨j.val, hlj⟩)
      · exact Fin.ext (by omega)
    · intro r hr w hw i hsub
      dsimp only at hr
      rcases List.mem_append.mp hr with hm | hm
      · exact hno_sub_r r hm w hw i hsub
      · simp only [List.mem_singleton] at hm; subst hm; injection hw with hval; omega
    · intro g hm u hu i hsub
      dsimp only at hm
      rcases List.mem_append.mp hm with hm' | hm'
      · exact hno_sub_g g hm' u hu i hsub
      · simp only [List.mem_singleton] at hm'; subst hm'; exact hg_sub u hu i hsub
    · intro x w hw
      dsimp only
      have hw_len : w < (st.1 ++ [SimpRef.wire (n + st.2.length)]).length := by
        simp only [List.length_append, List.length_singleton, hlen]; omega
      rw [simpRef_getD_eq hw_len, hap_eval x]
      by_cases hlt : w < n + k
      · rw [List.getElem_append_left (by omega)]
        have hbd := hrep_bd (st.1[w]'(by omega)) (List.getElem_mem _)
        have hev := heval_rep x w hlt
        rw [simpRef_getD_eq (by omega)] at hev
        cases hr : st.1[w]'(by omega) with
        | const b => simpa [hr, evalSimpRef] using hev
        | wire u =>
            rw [hr] at hbd hev
            dsimp only [evalSimpRef] at hev ⊢
            rw [lookup_append_left_lt (by rw [hgs_len]; exact hbd)]
            exact hev
      · have heq : w = n + k := by omega
        subst heq
        rw [List.getElem_append_right (by omega)]
        simp only [hlen, Nat.sub_self, List.getElem_singleton, evalSimpRef]
        rw [lookup_append_singleton_eq (hgs_len x)]
        exact hg_eval x
    · let orig' : Fin (st.2 ++ [g_new]).length → Fin C.gates.length := fun m =>
        if hm : m.val < st.2.length then orig ⟨m.val, hm⟩ else ⟨k, hk⟩
      refine ⟨orig', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro m₁ m₂ heq
        by_cases h1 : m₁.val < st.2.length <;> by_cases h2 : m₂.val < st.2.length
        · simp only [orig', h1, h2, ↓reduceDIte] at heq
          have h12 : orig ⟨m₁.val, h1⟩ = orig ⟨m₂.val, h2⟩ := heq
          exact Fin.ext (congrArg (@Fin.val st.2.length) (horig_inj h12))
        · simp only [orig', h1, h2, ↓reduceDIte] at heq
          have hlt1 := horig_lt ⟨m₁.val, h1⟩
          have hval := congrArg Fin.val heq
          dsimp only at hval
          omega
        · simp only [orig', h1, h2, ↓reduceDIte] at heq
          have hlt2 := horig_lt ⟨m₂.val, h2⟩
          have hval := congrArg Fin.val heq
          dsimp only at hval
          omega
        · have hm1 : m₁.val < st.2.length + 1 := by simpa using m₁.isLt
          have hm2 : m₂.val < st.2.length + 1 := by simpa using m₂.isLt
          exact Fin.ext (by omega)
      · intro m
        by_cases hm : m.val < st.2.length
        · simp only [orig', hm, ↓reduceDIte]; exact Nat.lt_succ_of_lt (horig_lt _)
        · simp only [orig', hm, ↓reduceDIte]; exact Nat.lt_succ_self k
      · intro m
        let gs' := st.2 ++ [g_new]
        have hm_lt : m.val < st.2.length + 1 := by simpa using m.isLt
        change gs'[m.val].isNot = C.gates[orig' m].isNot
        dsimp only [gs']
        by_cases hm : m.val < st.2.length
        · simp only [orig', hm, ↓reduceDIte]
          rw [List.getElem_append_left hm]
          exact horig_not ⟨m.val, hm⟩
        · have heq : m.val = st.2.length := by omega
          simp only [orig', hm, ↓reduceDIte]
          rw [List.getElem_append_right (Nat.le_of_eq heq.symm)]
          simp only [heq, Nat.sub_self, List.getElem_singleton]
          exact hg_not
      · intro m
        by_cases hm : m.val < st.2.length
        · simp only [orig', hm, ↓reduceDIte]; exact horig_inner ⟨m.val, hm⟩
        · simp only [orig', hm, ↓reduceDIte]; exact hg_inner
      · intro x m
        have hm_lt : m.val < st.2.length + 1 := by simpa using m.isLt
        change OracleCircuit.lookup (evalStdGates (st.2 ++ [g_new]) (List.ofFn x)) (n + m.val) =
          C.evalWire (fun i => (subst i).getD (x i)) (n + (orig' m).val)
        rw [hap_eval x]
        by_cases hm : m.val < st.2.length
        · simp only [orig', hm, ↓reduceDIte]
          rw [lookup_append_left_lt (by rw [hgs_len]; omega)]
          exact heval_orig x ⟨m.val, hm⟩
        · have heq : m.val = st.2.length := by omega
          simp only [orig', hm, ↓reduceDIte]
          rw [heq, lookup_append_singleton_eq (hgs_len x)]
          exact hg_eval x
      · intro k₀ s hk0_lt hk0_not hsb m
        have hbw := hwf.2 k₀
        change C.gates[k₀].inputsLt (n + k₀.val) = true at hbw
        rw [hk0_not] at hbw
        simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
        rcases hsb with ⟨b, hb⟩
        have hs_len1 : s < (st.1 ++ [SimpRef.wire (n + st.2.length)]).length := by
          simp only [List.length_append, List.length_singleton, hlen]; omega
        have hs_len0 : s < st.1.length := by rw [hlen]; omega
        rw [simpRef_getD_eq hs_len1, List.getElem_append_left hs_len0,
          ← simpRef_getD_eq hs_len0] at hb
        by_cases hk0_eq : k₀.val = k
        · by_cases hm : m.val < st.2.length
          · simp only [orig', hm, ↓reduceDIte]
            have hlt_m := horig_lt ⟨m.val, hm⟩
            intro heq; have := congrArg Fin.val heq; omega
          · simp only [orig', hm, ↓reduceDIte]
            have hk0_fin : k₀ = ⟨k, hk⟩ := Fin.ext hk0_eq
            subst hk0_fin
            exact absurd ⟨b, hb⟩ (hg_no_avoid s hk0_not)
        · have hk0_lt' : k₀.val < k := by omega
          by_cases hm : m.val < st.2.length
          · simp only [orig', hm, ↓reduceDIte]
            exact horig_avoid k₀ s hk0_lt' hk0_not ⟨b, hb⟩ ⟨m.val, hm⟩
          · intro heq
            have hkm : (orig' m).val = k := by simp [orig', hm]
            rw [heq] at hkm; omega
  -- Dispatch by constructor of `C.gates[k]`
  cases hg : C.gates[k] with
  | const b =>
      dsimp only [simpStep]
      exact mk_no_gate (.const b) trivial (fun _ h => by cases h)
        (fun x => by rw [C.evalWire_const _ hk hg]; rfl)
  | not s =>
      rw [hg] at hgk_wf
      simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hgk_wf
      have hs_len : s < st.1.length := by rw [hlen]; exact hgk_wf
      dsimp only [simpStep]
      rw [simpRef_getD_eq hs_len]
      cases hrs : st.1[s] with
      | const b =>
          refine mk_no_gate (.const (!b)) trivial (fun _ h => by cases h) (fun x => ?_)
          rw [C.evalWire_not hwf _ hk hg]
          have h1 := heval_rep x s hgk_wf
          rw [simpRef_getD_eq hs_len, hrs] at h1
          simpa [evalSimpRef] using congrArg not h1
      | wire u =>
          have hu_bd : u < n + st.2.length := hrep_bd (.wire u) (hrs ▸ List.getElem_mem _)
          have hu_sub : ∀ i : Fin n, subst i ≠ none → u ≠ i.val :=
            hno_sub_r (.wire u) (hrs ▸ List.getElem_mem _) u rfl
          have hu_val : ∀ x : Assignment n,
              OracleCircuit.lookup (evalStdGates st.2 (List.ofFn x)) u =
                C.evalWire (fun i => (subst i).getD (x i)) s := by
            intro x
            have h1 := heval_rep x s hgk_wf
            rw [simpRef_getD_eq hs_len, hrs] at h1
            exact h1
          have add_not_from_nonnot :
              (u < n ∨ ∃ (hs : u - n < st.2.length),
                st.2[u - n].isNot = false ∧ st.2[u - n].isConst = false) →
              simpStateInv subst C (k + 1)
                (match findNotGate u st.2 with
                 | some k' => (st.1 ++ [.wire (n + k')], st.2)
                 | none => (st.1 ++ [.wire (n + st.2.length)], st.2 ++ [.not u])) := by
            intro hur
            cases hfnd : findNotGate u st.2 with
            | some k' =>
                obtain ⟨hk'_lt, hk'_eq⟩ := findNotGate_some hfnd
                rw [List.getElem?_eq_getElem hk'_lt] at hk'_eq
                have hk'_g : st.2[k'] = .not u := Option.some.inj hk'_eq
                refine mk_no_gate (.wire (n + k')) (by omega)
                  (fun _ h => by cases h; omega) (fun x => ?_)
                rw [C.evalWire_not hwf _ hk hg, ← hu_val x]
                dsimp only [evalSimpRef]
                have hsp : st.2 = st.2.take k' ++ st.2[k'] :: st.2.drop (k' + 1) := by
                  have h1 := List.take_append_drop k' st.2
                  rw [List.drop_eq_getElem_cons hk'_lt] at h1
                  exact h1.symm
                conv_lhs => rw [hsp]
                rw [evalStdGates_append]
                dsimp only [evalStdGates]
                let pfx := evalStdGates (st.2.take k') (List.ofFn x)
                have hpfx_len : pfx.length = n + k' := by
                  dsimp only [pfx]
                  rw [evalStdGates_length, List.length_ofFn, List.length_take_of_le (Nat.le_of_lt hk'_lt)]
                rw [evalStdGates_prefix (st.2.drop (k' + 1)) _ (by
                  rw [List.length_append, List.length_singleton, hpfx_len]; omega)]
                rw [lookup_append_singleton_eq hpfx_len, hk'_g]
                dsimp only [StdGateOp.eval]
                have hbw := hgs_wf ⟨k', hk'_lt⟩
                change st.2[k'].inputsLt (n + k') = true at hbw
                rw [hk'_g] at hbw
                simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
                congr 1
                conv_rhs => rw [hsp]
                rw [evalStdGates_append, evalStdGates_prefix (st.2[k'] :: st.2.drop (k' + 1)) _
                  (hpfx_len.symm ▸ hbw)]
            | none =>
                have hnone := findNotGate_none hfnd
                refine mk_add_gate (.not u) (by simp [StdGateOp.inputsLt, hu_bd]) rfl
                  (fun s' hs' => by injection hs' with hsu; subst hsu; exact hur)
                  (fun s' hs' i hi => by
                    injection hs' with hsu; subst hsu
                    exact hnone st.2[i] (List.getElem_mem _) hi)
                  (fun w hw i hsub => by
                    simp only [StdGateOp.inputFinset, Finset.mem_singleton] at hw
                    subst hw; exact hu_sub i hsub)
                  (by rw [hg]; rfl) (by rw [hg]; rfl)
                  (fun s' hs' hb => by
                    rw [hg] at hs'; injection hs' with hsu; subst hsu
                    rw [simpRef_getD_eq hs_len, hrs] at hb
                    rcases hb with ⟨_, h⟩; cases h)
                  (fun x => by
                    rw [C.evalWire_not hwf _ hk hg, ← hu_val x]
                    rfl)
          by_cases hun : u ≥ n
          · simp only [hun, ↓reduceIte]
            have hun_lt : u - n < st.2.length := by omega
            rw [List.getElem?_eq_getElem hun_lt]
            cases hgu : st.2[u - n] with
            | not u₀ =>
                have hbu := hgs_wf ⟨u - n, hun_lt⟩
                change st.2[u - n].inputsLt (n + (u - n)) = true at hbu
                rw [hgu] at hbu
                simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbu
                have hu0_sub : ∀ i : Fin n, subst i ≠ none → u₀ ≠ i.val :=
                  hno_sub_g (.not u₀) (hgu ▸ List.getElem_mem _) u₀ (by simp [StdGateOp.inputFinset])
                refine mk_no_gate (.wire u₀) (by omega)
                  (fun _ h => by cases h; exact hu0_sub) (fun x => ?_)
                rw [C.evalWire_not hwf _ hk hg, ← hu_val x]
                have hsp : st.2 = st.2.take (u - n) ++ st.2[u - n] :: st.2.drop (u - n + 1) := by
                  have h1 := List.take_append_drop (u - n) st.2
                  rw [List.drop_eq_getElem_cons hun_lt] at h1
                  exact h1.symm
                have hu_eq : u = n + (u - n) := by omega
                conv_rhs => rw [hu_eq, hsp]
                rw [evalStdGates_append]
                dsimp only [evalStdGates]
                let pfx := evalStdGates (st.2.take (u - n)) (List.ofFn x)
                have hpfx_len : pfx.length = n + (u - n) := by
                  dsimp only [pfx]
                  rw [evalStdGates_length, List.length_ofFn,
                    List.length_take_of_le (Nat.le_of_lt hun_lt)]
                rw [evalStdGates_prefix (st.2.drop (u - n + 1)) _ (by
                  rw [List.length_append, List.length_singleton, hpfx_len]; omega)]
                rw [lookup_append_singleton_eq hpfx_len, hgu]
                dsimp only [StdGateOp.eval]
                have hbw := hgs_wf ⟨u - n, hun_lt⟩
                change st.2[u - n].inputsLt (n + (u - n)) = true at hbw
                rw [hgu] at hbw
                simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
                rw [Bool.not_not]
                conv_lhs => rw [hsp]
                dsimp only [evalSimpRef]
                rw [evalStdGates_append,
                  evalStdGates_prefix (st.2[u - n] :: st.2.drop (u - n + 1)) _
                    (hpfx_len.symm ▸ hbw)]
            | const b =>
                have hnc := hno_const _ (List.getElem_mem hun_lt)
                rw [hgu] at hnc
                simp [StdGateOp.isConst] at hnc
            | and l' r' =>
                exact add_not_from_nonnot (Or.inr ⟨hun_lt, by simp [hgu, StdGateOp.isNot],
                  by simp [hgu, StdGateOp.isConst]⟩)
            | or l' r' =>
                exact add_not_from_nonnot (Or.inr ⟨hun_lt, by simp [hgu, StdGateOp.isNot],
                  by simp [hgu, StdGateOp.isConst]⟩)
          · simp only [hun, ↓reduceIte]
            exact add_not_from_nonnot (Or.inl (by omega))
  | and l r =>
      rw [hg] at hgk_wf; simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hgk_wf
      have hl_len : l < st.1.length := by rw [hlen]; exact hgk_wf.1
      have hr_len : r < st.1.length := by rw [hlen]; exact hgk_wf.2
      dsimp only [simpStep]; rw [simpRef_getD_eq hl_len, simpRef_getD_eq hr_len]
      have hl_val : ∀ x, evalSimpRef (evalStdGates st.2 (List.ofFn x)) st.1[l] =
          C.evalWire (fun i => (subst i).getD (x i)) l := fun x => by
        have h1 := heval_rep x l hgk_wf.1; rw [simpRef_getD_eq hl_len] at h1; exact h1
      have hr_val : ∀ x, evalSimpRef (evalStdGates st.2 (List.ofFn x)) st.1[r] =
          C.evalWire (fun i => (subst i).getD (x i)) r := fun x => by
        have h1 := heval_rep x r hgk_wf.2; rw [simpRef_getD_eq hr_len] at h1; exact h1
      cases hrl : st.1[l] with
      | const bl => cases hrr : st.1[r] with
        | const br =>
            cases bl <;> cases br <;> refine mk_no_gate _ trivial (fun _ h => by cases h) (fun x => ?_) <;>
              (rw [C.evalWire_and hwf _ hk hg, ← hl_val x, ← hr_val x]; simp [hrl, hrr, evalSimpRef])
        | wire wr =>
            have hwr_bd := hrep_bd (.wire wr) (hrr ▸ List.getElem_mem _)
            have hwr_sub := hno_sub_r (.wire wr) (hrr ▸ List.getElem_mem _) wr rfl
            cases bl
            · refine mk_no_gate (.const false) trivial (fun _ h => by cases h) (fun x => ?_)
              rw [C.evalWire_and hwf _ hk hg, ← hl_val x]; simp [hrl, evalSimpRef]
            · refine mk_no_gate (.wire wr) hwr_bd (fun _ h => by cases h; exact hwr_sub) (fun x => ?_)
              rw [C.evalWire_and hwf _ hk hg, ← hl_val x, ← hr_val x]; simp [hrl, hrr, evalSimpRef]
      | wire wl => cases hrr : st.1[r] with
        | const br =>
            have hwl_bd := hrep_bd (.wire wl) (hrl ▸ List.getElem_mem _)
            have hwl_sub := hno_sub_r (.wire wl) (hrl ▸ List.getElem_mem _) wl rfl
            cases br
            · refine mk_no_gate (.const false) trivial (fun _ h => by cases h) (fun x => ?_)
              rw [C.evalWire_and hwf _ hk hg, ← hr_val x]; simp [hrr, evalSimpRef]
            · refine mk_no_gate (.wire wl) hwl_bd (fun _ h => by cases h; exact hwl_sub) (fun x => ?_)
              rw [C.evalWire_and hwf _ hk hg, ← hl_val x, ← hr_val x]; simp [hrl, hrr, evalSimpRef]
        | wire wr =>
            have hwl_bd := hrep_bd (.wire wl) (hrl ▸ List.getElem_mem _)
            have hwr_bd := hrep_bd (.wire wr) (hrr ▸ List.getElem_mem _)
            have hwl_sub := hno_sub_r (.wire wl) (hrl ▸ List.getElem_mem _) wl rfl
            have hwr_sub := hno_sub_r (.wire wr) (hrr ▸ List.getElem_mem _) wr rfl
            refine mk_add_gate (.and wl wr) (by simp [StdGateOp.inputsLt, hwl_bd, hwr_bd]) rfl
              (fun _ h => by cases h) (fun _ h => by cases h)
              (fun w hw i hsub => by
                simp only [StdGateOp.inputFinset, Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> [exact hwl_sub i hsub; exact hwr_sub i hsub])
              (by rw [hg]; rfl) (by rw [hg]; rfl) (fun s' hs' => by rw [hg] at hs'; cases hs')
              (fun x => by
                rw [C.evalWire_and hwf _ hk hg, ← hl_val x, ← hr_val x]
                simp [hrl, hrr, evalSimpRef, StdGateOp.eval])
  | or l r =>
      rw [hg] at hgk_wf; simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hgk_wf
      have hl_len : l < st.1.length := by rw [hlen]; exact hgk_wf.1
      have hr_len : r < st.1.length := by rw [hlen]; exact hgk_wf.2
      dsimp only [simpStep]; rw [simpRef_getD_eq hl_len, simpRef_getD_eq hr_len]
      have hl_val : ∀ x, evalSimpRef (evalStdGates st.2 (List.ofFn x)) st.1[l] =
          C.evalWire (fun i => (subst i).getD (x i)) l := fun x => by
        have h1 := heval_rep x l hgk_wf.1; rw [simpRef_getD_eq hl_len] at h1; exact h1
      have hr_val : ∀ x, evalSimpRef (evalStdGates st.2 (List.ofFn x)) st.1[r] =
          C.evalWire (fun i => (subst i).getD (x i)) r := fun x => by
        have h1 := heval_rep x r hgk_wf.2; rw [simpRef_getD_eq hr_len] at h1; exact h1
      cases hrl : st.1[l] with
      | const bl => cases hrr : st.1[r] with
        | const br =>
            cases bl <;> cases br <;> refine mk_no_gate _ trivial (fun _ h => by cases h) (fun x => ?_) <;>
              (rw [C.evalWire_or hwf _ hk hg, ← hl_val x, ← hr_val x]; simp [hrl, hrr, evalSimpRef])
        | wire wr =>
            have hwr_bd := hrep_bd (.wire wr) (hrr ▸ List.getElem_mem _)
            have hwr_sub := hno_sub_r (.wire wr) (hrr ▸ List.getElem_mem _) wr rfl
            cases bl
            · refine mk_no_gate (.wire wr) hwr_bd (fun _ h => by cases h; exact hwr_sub) (fun x => ?_)
              rw [C.evalWire_or hwf _ hk hg, ← hl_val x, ← hr_val x]; simp [hrl, hrr, evalSimpRef]
            · refine mk_no_gate (.const true) trivial (fun _ h => by cases h) (fun x => ?_)
              rw [C.evalWire_or hwf _ hk hg, ← hl_val x]; simp [hrl, evalSimpRef]
      | wire wl => cases hrr : st.1[r] with
        | const br =>
            have hwl_bd := hrep_bd (.wire wl) (hrl ▸ List.getElem_mem _)
            have hwl_sub := hno_sub_r (.wire wl) (hrl ▸ List.getElem_mem _) wl rfl
            cases br
            · refine mk_no_gate (.wire wl) hwl_bd (fun _ h => by cases h; exact hwl_sub) (fun x => ?_)
              rw [C.evalWire_or hwf _ hk hg, ← hl_val x, ← hr_val x]; simp [hrl, hrr, evalSimpRef]
            · refine mk_no_gate (.const true) trivial (fun _ h => by cases h) (fun x => ?_)
              rw [C.evalWire_or hwf _ hk hg, ← hr_val x]; simp [hrr, evalSimpRef]
        | wire wr =>
            have hwl_bd := hrep_bd (.wire wl) (hrl ▸ List.getElem_mem _)
            have hwr_bd := hrep_bd (.wire wr) (hrr ▸ List.getElem_mem _)
            have hwl_sub := hno_sub_r (.wire wl) (hrl ▸ List.getElem_mem _) wl rfl
            have hwr_sub := hno_sub_r (.wire wr) (hrr ▸ List.getElem_mem _) wr rfl
            refine mk_add_gate (.or wl wr) (by simp [StdGateOp.inputsLt, hwl_bd, hwr_bd]) rfl
              (fun _ h => by cases h) (fun _ h => by cases h)
              (fun w hw i hsub => by
                simp only [StdGateOp.inputFinset, Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> [exact hwl_sub i hsub; exact hwr_sub i hsub])
              (by rw [hg]; rfl) (by rw [hg]; rfl) (fun s' hs' => by rw [hg] at hs'; cases hs')
              (fun x => by
                rw [C.evalWire_or hwf _ hk hg, ← hl_val x, ← hr_val x]
                simp [hrl, hrr, evalSimpRef, StdGateOp.eval])

private theorem foldl_simpStep_inv {n : Nat} (subst : Fin n → Option Bool)
    {C : StdCircuit n} (hwf : C.WellFormed) :
    ∀ k ≤ C.gates.length,
      simpStateInv subst C k
        ((C.gates.take k).foldl (simpStep n)
          ((List.finRange n).map fun i => match subst i with | some b => .const b | none => .wire i.val,
            ([] : List StdGateOp))) := by
  intro k hk
  induction k with
  | zero => simpa using simpStateInv_init subst C
  | succ k ih =>
      have htake : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]'hk] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk]
        simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact simpStep_preserves subst hwf hk (ih (Nat.le_of_lt hk))

/-- Complete specification of `simplifyWithSubst subst C`: preserves well-formedness, evaluates
as `C.eval (fun i => (subst i).getD (x i))`, produces `Remark1Valid` and `ConstClean` output,
never increases `energyOn` pointwise, and eliminates substituted variables syntactically. -/
theorem simplifyWithSubst_spec {n : Nat} (subst : Fin n → Option Bool)
    {C : StdCircuit n} (hwf : C.WellFormed) :
    let C' := simplifyWithSubst subst C
    C'.WellFormed ∧
    C'.Remark1Valid ∧
    C'.ConstClean ∧
    (∀ x : Assignment n, C'.eval x = C.eval (fun i => (subst i).getD (x i))) ∧
    (∀ x : Assignment n, C'.energyOn x ≤ C.energyOn (fun i => (subst i).getD (x i))) ∧
    (∀ x : Assignment n, C'.energyOn x ≤ C.energy) ∧
    (∀ g ∈ C'.gates, ∀ u ∈ g.inputFinset, ∀ i : Fin n, subst i ≠ none → u ≠ i.val) ∧
    (∀ i : Fin n, subst i ≠ none → C'.out ≠ i.val) := by
  set st := C.gates.foldl (simpStep n)
    ((List.finRange n).map fun i => match subst i with | some b => .const b | none => .wire i.val,
      ([] : List StdGateOp))
  have hinv : simpStateInv subst C C.gates.length st := by
    have h0 := foldl_simpStep_inv subst hwf C.gates.length (Nat.le_refl _)
    rw [List.take_length] at h0
    exact h0
  rcases hinv with ⟨hlen, hgs_wf, hrep_bd, hno_const, hrem1_a, hrem1_b, hno_sub_r,
    hno_sub_g, heval_rep, orig, horig_inj, _, horig_not, horig_inner, heval_orig, horig_avoid⟩
  have hcout : C.out < st.1.length := by rw [hlen]; exact hwf.1
  have hgetD : st.1.getD C.out (.const false) = st.1[C.out]'hcout :=
    simpRef_getD_eq hcout
  dsimp only [simplifyWithSubst]
  change let C' : StdCircuit n := match st.1.getD C.out (.const false) with
    | .const b => ⟨[.const b], n⟩
    | .wire w => ⟨st.2, w⟩; _
  rw [hgetD]
  cases hout : st.1[C.out]'hcout with
  | const b =>
      dsimp only
      have hcb_rem : (⟨[.const b], n⟩ : StdCircuit n).Remark1Valid := by
        let l1 : List StdGateOp := [.const b]
        constructor
        · intro i _ hnot
          have hiz : i.val = 0 := Nat.lt_one_iff.mp i.isLt
          have hg0 : (⟨[.const b], n⟩ : StdCircuit n).gates[i] = .const b := by
            change l1[i.val] = .const b; simp [l1]
          rw [hg0] at hnot; cases hnot
        · intro i _ _ hi
          have hiz : i.val = 0 := Nat.lt_one_iff.mp i.isLt
          have hg0 : (⟨[.const b], n⟩ : StdCircuit n).gates[i] = .const b := by
            change l1[i.val] = .const b; simp [l1]
          rw [hg0] at hi; cases hi
      refine ⟨StdCircuit.wellFormed_of_forall (by simp) fun i hi => by
          have : i = 0 := by simp at hi; exact hi
          subst this; rfl,
        hcb_rem, Or.inl ⟨b, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro x
        have hev := heval_rep x C.out hwf.1
        rw [hgetD, hout] at hev
        have hcout0 : (⟨[.const b], n⟩ : StdCircuit n).eval x =
            (⟨[.const b], n⟩ : StdCircuit n).evalWire x (n + 0) := rfl
        rw [hcout0, StdCircuit.evalWire_const x Nat.zero_lt_one rfl]
        exact hev
      · intro x
        simp [StdCircuit.energyOn, energyOnAux, StdGateOp.isInnerGate]
      · intro x
        simp [StdCircuit.energyOn, energyOnAux, StdGateOp.isInnerGate]
      · intro g hg u hu
        simp only [List.mem_singleton] at hg; subst hg
        simp [StdGateOp.inputFinset] at hu
      · intro i _; omega
  | wire w =>
      dsimp only
      have hw_bd : w < n + st.2.length := hrep_bd (.wire w) (hout ▸ List.getElem_mem _)
      have hw_sub := hno_sub_r (.wire w) (hout ▸ List.getElem_mem _) w rfl
      have hpt : ∀ x : Assignment n,
          (⟨st.2, w⟩ : StdCircuit n).energyOn x ≤
            C.energyOn (fun i => (subst i).getD (x i)) := fun x =>
        StdCircuit.energyOn_le_of_inj (C' := ⟨st.2, w⟩) (x' := x) orig
          (fun i₁ i₂ _ _ _ _ heq => horig_inj heq)
          (fun m _ hm_val => ⟨horig_inner m, (heval_orig x m).symm.trans hm_val⟩)
      refine ⟨⟨hw_bd, hgs_wf⟩, ⟨hrem1_a, hrem1_b⟩, Or.inr hno_const, ?_, hpt,
        fun x => (hpt x).trans (C.energyOn_le_energy _), hno_sub_g, hw_sub⟩
      · intro x
        have hev := heval_rep x C.out hwf.1
        rw [hgetD, hout] at hev
        exact hev

private theorem foldl_simpStep_prefix {n : Nat} (subst : Fin n → Option Bool)
    {C : StdCircuit n} (hwf : C.WellFormed) :
    ∀ m k, k ≤ m → m ≤ C.gates.length → ∀ w, w < n + k →
      ((C.gates.take m).foldl (simpStep n)
        ((List.finRange n).map fun i => match subst i with | some b => .const b | none => .wire i.val,
          ([] : List StdGateOp))).1.getD w (.const false) =
      ((C.gates.take k).foldl (simpStep n)
        ((List.finRange n).map fun i => match subst i with | some b => .const b | none => .wire i.val,
          ([] : List StdGateOp))).1.getD w (.const false) := by
  intro m
  induction m with
  | zero => intro k hkm _ w hw; obtain rfl := Nat.eq_zero_of_le_zero hkm; rfl
  | succ m ih =>
      intro k hkm hm w hw
      by_cases hkeq : k = m + 1
      · subst hkeq; rfl
      · have hm_lt : m < C.gates.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
        rw [← ih k (by omega) (Nat.le_of_lt hm) w (by omega)]
        have htake : C.gates.take (m + 1) = C.gates.take m ++ [C.gates[m]'hm_lt] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hm_lt]; simp
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set stm := (C.gates.take m).foldl (simpStep n)
          ((List.finRange n).map fun i => match subst i with | some b => .const b | none => .wire i.val,
            ([] : List StdGateOp))
        have hlen_m : stm.1.length = n + m := (foldl_simpStep_inv subst hwf m (Nat.le_of_lt hm_lt)).1
        have hstep_fst : ∃ r, (simpStep n stm (C.gates[m]'hm_lt)).1 = stm.1 ++ [r] := by
          cases C.gates[m]'hm_lt with
          | const _ => exact ⟨_, rfl⟩
          | not s =>
              dsimp only [simpStep]
              cases stm.1.getD s (.const false) with
              | const _ => exact ⟨_, rfl⟩
              | wire u =>
                  by_cases hun : u ≥ n <;> simp only [hun, ↓reduceIte]
                  · cases stm.2[u - n]? with
                    | some g' =>
                        cases g' with
                        | not _ => exact ⟨_, rfl⟩
                        | const _ | and _ _ | or _ _ => cases findNotGate u stm.2 <;> exact ⟨_, rfl⟩
                    | none => cases findNotGate u stm.2 <;> exact ⟨_, rfl⟩
                  · cases findNotGate u stm.2 <;> exact ⟨_, rfl⟩
          | and l r | or l r =>
              dsimp only [simpStep]
              cases stm.1.getD l (.const false) with
              | const bl => cases bl <;> cases stm.1.getD r (.const false) with
                | const br => cases br <;> exact ⟨_, rfl⟩
                | wire _ => exact ⟨_, rfl⟩
              | wire _ => cases stm.1.getD r (.const false) with
                | const br => cases br <;> exact ⟨_, rfl⟩
                | wire _ => exact ⟨_, rfl⟩
        rcases hstep_fst with ⟨r, hr⟩
        rw [hr, simpRef_getD_eq (by simp [hlen_m]; omega), List.getElem_append_left (by omega),
          ← simpRef_getD_eq (by omega)]

/-- `simplifyWithSubst` never creates negation gates when `C` is monotone. -/
theorem simplifyWithSubst_preserves_monotone {n : Nat} (subst : Fin n → Option Bool)
    {C : StdCircuit n} (hwf : C.WellFormed) (hmon : C.IsMonotone) :
    (simplifyWithSubst subst C).IsMonotone := by
  have hinv := foldl_simpStep_inv subst hwf C.gates.length (Nat.le_refl _)
  rw [List.take_length] at hinv
  rcases hinv with ⟨hlen, _, _, _, _, _, _, _, _, orig, _, _, horig_not, _⟩
  set st := C.gates.foldl (simpStep n)
    ((List.finRange n).map fun i => match subst i with | some b => .const b | none => .wire i.val,
      ([] : List StdGateOp))
  dsimp only [simplifyWithSubst]
  cases hout : st.1.getD C.out (.const false) with
  | const b => intro g hg; simp only [List.mem_singleton] at hg; subst hg; rfl
  | wire w =>
      intro g hg; obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hg
      exact (horig_not ⟨m, hm⟩).trans (hmon _ (List.getElem_mem _))

/-- `simplifyWithSubst` never increases `negCount`. -/
theorem simplifyWithSubst_negCount_le {n : Nat} (subst : Fin n → Option Bool)
    {C : StdCircuit n} (hwf : C.WellFormed) :
    (simplifyWithSubst subst C).negCount ≤ C.negCount := by
  set st := C.gates.foldl (simpStep n)
    ((List.finRange n).map fun i => match subst i with | some b => .const b | none => .wire i.val,
      ([] : List StdGateOp))
  have hinv := foldl_simpStep_inv subst hwf C.gates.length (Nat.le_refl _)
  rw [List.take_length] at hinv
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, orig, horig_inj, _, horig_not, _⟩
  dsimp only [simplifyWithSubst]
  change (match st.1.getD C.out (.const false) with
    | .const b => (⟨[.const b], n⟩ : StdCircuit n)
    | .wire w => (⟨st.2, w⟩ : StdCircuit n)).negCount ≤ C.negCount
  cases st.1.getD C.out (.const false) with
  | const b => simp [StdCircuit.negCount, StdGateOp.isNot]
  | wire w =>
      rw [StdCircuit.negCount_eq_card, C.negCount_eq_card]
      refine Finset.card_le_card_of_injOn orig ?_ (fun _ _ _ _ heq => horig_inj heq)
      intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      exact (horig_not m).symm.trans hm

/-- Set of circuit wire indices reachable from wire `w` in `C`. -/
def reachableWires {n : Nat} (C : StdCircuit n) (w : Nat) : Finset Nat :=
  markReach n C.gates C.gates.length {w}

/-- Set of input variable indices `i : Fin n` reachable from wire `w` in `C`. -/
def reachableInputs {n : Nat} (C : StdCircuit n) (w : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val ∈ reachableWires C w

/-- Set of gate indices reachable from wire `w` in `C`. -/
def reachableGates {n : Nat} (C : StdCircuit n) (w : Nat) : Finset (Fin C.gates.length) :=
  Finset.univ.filter fun j : Fin C.gates.length => n + j.val ∈ reachableWires C w

/-- Every wire `w` belongs to `reachableWires C w`. -/
theorem reachableWires_self {n : Nat} (C : StdCircuit n) (w : Nat) : w ∈ reachableWires C w :=
  markReach_subset C.gates C.gates.length {w} (Finset.mem_singleton_self w)

/-- Reachable wires are downward closed under gate inputs. -/
theorem reachableWires_closed {n : Nat} {C : StdCircuit n} (hwf : C.WellFormed) {w j : Nat}
    (hj : j < C.gates.length) (hmem : n + j ∈ reachableWires C w) :
    ∀ u ∈ C.gates[j].inputFinset, u ∈ reachableWires C w :=
  markReach_closed_aux C.gates hwf.2 C.gates.length {w} j hj hj hmem

/-- Every wire reachable from `w₀ < bound` is strictly less than `bound`. -/
theorem reachableWires_lt {n : Nat} {C : StdCircuit n} (hwf : C.WellFormed)
    {w₀ bound : Nat} (hw₀ : w₀ < bound) :
    ∀ w ∈ reachableWires C w₀, w < bound := by
  have hgen : ∀ k S, (∀ u ∈ S, u < bound) → ∀ w ∈ markReach n C.gates k S, w < bound := by
    intro k; induction k with
    | zero => intro S hS w hw; exact hS w hw
    | succ k ih =>
        intro S hS w hw; dsimp only [markReach] at hw
        by_cases hn : n + k ∈ S
        · simp only [hn, ↓reduceIte] at hw
          cases hg : C.gates[k]? with
          | none => rw [hg] at hw; exact ih S hS w hw
          | some g =>
              rw [hg] at hw
              have hk_lt : k < C.gates.length := (List.getElem?_eq_some_iff.mp hg).1
              have hg_eq : g = C.gates[k] := by
                rw [List.getElem?_eq_getElem hk_lt] at hg; exact (Option.some.inj hg).symm
              have hbw := hwf.2 ⟨k, hk_lt⟩
              change C.gates[k].inputsLt (n + k) = true at hbw
              rw [← hg_eq] at hbw
              refine ih _ (fun u hu => ?_) w hw
              rcases Finset.mem_union.mp hu with hS' | hg'
              · exact hS u hS'
              · have hu_lt : u < n + k := by
                  cases g with
                  | const _ => simp [StdGateOp.inputFinset] at hg'
                  | not _ =>
                      simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
                      simp only [StdGateOp.inputFinset, Finset.mem_singleton] at hg'
                      subst hg'; exact hbw
                  | and _ _ | or _ _ =>
                      simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
                      simp only [StdGateOp.inputFinset, Finset.mem_insert,
                        Finset.mem_singleton] at hg'
                      rcases hg' with rfl | rfl <;> [exact hbw.1; exact hbw.2]
                exact lt_trans hu_lt (hS (n + k) hn)
        · simp only [hn, ↓reduceIte] at hw; exact ih S hS w hw
  exact hgen C.gates.length {w₀} fun u hu => by
    simp only [Finset.mem_singleton] at hu; subst hu; exact hw₀

/-- `C.evalWire x w` depends only on the coordinates of `x` in `reachableInputs C w`. -/
theorem evalWire_eq_of_agree_reachableInputs {n : Nat} {C : StdCircuit n} (hwf : C.WellFormed)
    (w₀ : Nat) (x y : Assignment n) (hag : ∀ i ∈ reachableInputs C w₀, x i = y i) :
    ∀ w < n + C.gates.length, w ∈ reachableWires C w₀ → C.evalWire x w = C.evalWire y w := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
      intro hw hreach
      by_cases hwn : w < n
      · rw [C.evalWire_input x hwn, C.evalWire_input y hwn]
        exact hag ⟨w, hwn⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩)
      · have hj_lt : w - n < C.gates.length := by omega
        have hw_eq : w = n + (w - n) := by omega
        rw [hw_eq]
        have hcl := reachableWires_closed hwf hj_lt (hw_eq ▸ hreach)
        have hbw := hwf.2 ⟨w - n, hj_lt⟩
        change C.gates[w - n].inputsLt (n + (w - n)) = true at hbw
        cases hg : C.gates[w - n] with
        | const b => rw [C.evalWire_const x hj_lt hg, C.evalWire_const y hj_lt hg]
        | not s =>
            rw [hg] at hbw hcl; simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
            rw [C.evalWire_not hwf x hj_lt hg, C.evalWire_not hwf y hj_lt hg,
              ih s (by omega) (by omega) (hcl s (by simp [StdGateOp.inputFinset]))]
        | and l r =>
            rw [hg] at hbw hcl; simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
            rw [C.evalWire_and hwf x hj_lt hg, C.evalWire_and hwf y hj_lt hg,
              ih l (by omega) (by omega) (hcl l (by simp [StdGateOp.inputFinset])),
              ih r (by omega) (by omega) (hcl r (by simp [StdGateOp.inputFinset]))]
        | or l r =>
            rw [hg] at hbw hcl; simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
            rw [C.evalWire_or hwf x hj_lt hg, C.evalWire_or hwf y hj_lt hg,
              ih l (by omega) (by omega) (hcl l (by simp [StdGateOp.inputFinset])),
              ih r (by omega) (by omega) (hcl r (by simp [StdGateOp.inputFinset]))]

private theorem simplifyWithSubst_wire_const_of_reachable {n : Nat}
    (subst : Fin n → Option Bool) {C : StdCircuit n} (hwf : C.WellFormed) {w₀ : Nat}
    (hreach_sub : ∀ i : Fin n, i.val ∈ reachableWires C w₀ → subst i ≠ none) :
    ∀ w < n + C.gates.length, w ∈ reachableWires C w₀ →
      ∃ b : Bool, (C.gates.foldl (simpStep n)
        ((List.finRange n).map fun i => match subst i with | some b => .const b | none => .wire i.val,
          ([] : List StdGateOp))).1.getD w (.const false) = .const b := by
  set st := C.gates.foldl (simpStep n)
    ((List.finRange n).map fun i => match subst i with | some b => .const b | none => .wire i.val,
      ([] : List StdGateOp))
  have hinv := foldl_simpStep_inv subst hwf C.gates.length (Nat.le_refl _)
  rw [List.take_length] at hinv
  rcases hinv with ⟨hlen, _⟩
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
      intro hw hmem
      by_cases hwn : w < n
      · have hpref0 := foldl_simpStep_prefix subst hwf C.gates.length 0 (Nat.zero_le _) le_rfl w (by omega)
        rw [List.take_length] at hpref0
        change (C.gates.foldl (simpStep n) _).1.getD w (.const false) = _ at hpref0
        rw [hpref0, List.take_zero, List.foldl_nil, simpRef_getD_eq (by simp [hwn])]
        simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        have hsub := hreach_sub ⟨w, hwn⟩ hmem
        cases hs : subst ⟨w, hwn⟩ with
        | none => exact absurd hs hsub
        | some b => exact ⟨b, rfl⟩
      · have hk_lt : w - n < C.gates.length := by omega
        have hw_eq : w = n + (w - n) := by omega
        have hcl := reachableWires_closed hwf hk_lt (hw_eq ▸ hmem)
        have hbw := hwf.2 ⟨w - n, hk_lt⟩
        change C.gates[w - n].inputsLt (n + (w - n)) = true at hbw
        have hk_st := foldl_simpStep_prefix subst hwf C.gates.length (w - n + 1) (by omega)
          (le_rfl) w (by omega)
        rw [List.take_length] at hk_st
        change st.1.getD w (.const false) = _ at hk_st
        rw [hk_st]
        have htake : C.gates.take (w - n + 1) = C.gates.take (w - n) ++ [C.gates[w - n]'hk_lt] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hk_lt]; simp
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set stk := (C.gates.take (w - n)).foldl (simpStep n)
          ((List.finRange n).map fun i => match subst i with | some b => .const b | none => .wire i.val,
            ([] : List StdGateOp))
        have hlen_k : stk.1.length = n + (w - n) :=
          (foldl_simpStep_inv subst hwf (w - n) (Nat.le_of_lt hk_lt)).1
        have hget_stk : ∀ u, u < n + (w - n) → u ∈ reachableWires C w₀ →
            ∃ b, stk.1.getD u (.const false) = .const b := by
          intro u hu hur
          obtain ⟨b, hb⟩ := ih u (by omega) (by omega) hur
          have hpref := foldl_simpStep_prefix subst hwf C.gates.length (w - n)
            (Nat.le_of_lt hk_lt) (le_rfl) u hu
          rw [List.take_length] at hpref
          change st.1.getD u (.const false) = stk.1.getD u (.const false) at hpref
          exact ⟨b, hpref.symm.trans hb⟩
        cases hg : C.gates[w - n] with
        | const b =>
            dsimp only [simpStep]
            rw [simpRef_getD_eq (by simp [hlen_k]; omega), List.getElem_append_right (by omega)]
            simp [hlen_k, show w - (n + (w - n)) = 0 by omega]
        | not s =>
            rw [hg] at hbw hcl; simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
            obtain ⟨bs, hbs⟩ := hget_stk s hbw (hcl s (by simp [StdGateOp.inputFinset]))
            dsimp only [simpStep]; rw [hbs]
            rw [simpRef_getD_eq (by simp [hlen_k]; omega), List.getElem_append_right (by omega)]
            simp [hlen_k, show w - (n + (w - n)) = 0 by omega]
        | and l r | or l r =>
            rw [hg] at hbw hcl; simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
            obtain ⟨bl, hbl⟩ := hget_stk l hbw.1 (hcl l (by simp [StdGateOp.inputFinset]))
            obtain ⟨br, hbr⟩ := hget_stk r hbw.2 (hcl r (by simp [StdGateOp.inputFinset]))
            dsimp only [simpStep]; rw [hbl, hbr]
            cases bl <;> cases br <;>
              (rw [simpRef_getD_eq (by simp [hlen_k]; omega), List.getElem_append_right (by omega)];
               simp [hlen_k, show w - (n + (w - n)) = 0 by omega])

/-- Strictly decreases `negCount` (`C'.negCount < C.negCount`) whenever a `¬`-gate `C.gates[k₀]`
has all reachable inputs of its operand substituted. -/
theorem simplifyWithSubst_negCount_lt_of_reachable_subst {n : Nat}
    (subst : Fin n → Option Bool) {C : StdCircuit n} (hwf : C.WellFormed)
    {k₀ : Fin C.gates.length} {src : Nat} (hg0 : C.gates[k₀] = .not src)
    (hreach_sub : ∀ i : Fin n, i.val ∈ reachableWires C src → subst i ≠ none) :
    (simplifyWithSubst subst C).negCount < C.negCount := by
  set st := C.gates.foldl (simpStep n)
    ((List.finRange n).map fun i => match subst i with | some b => .const b | none => .wire i.val,
      ([] : List StdGateOp))
  have hinv := foldl_simpStep_inv subst hwf C.gates.length (Nat.le_refl _)
  rw [List.take_length] at hinv
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, orig, horig_inj, _, horig_not, _, _, horig_avoid⟩
  have hbw0 := hwf.2 k₀
  change C.gates[k₀].inputsLt (n + k₀.val) = true at hbw0
  rw [hg0] at hbw0; simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw0
  have hsrc_const := simplifyWithSubst_wire_const_of_reachable subst hwf hreach_sub src
    (by omega) (reachableWires_self C src)
  have hnot_mem : ∀ m : Fin st.2.length, orig m ≠ k₀ := horig_avoid k₀ src k₀.isLt hg0 hsrc_const
  have hneg_pos : 0 < C.negCount := by
    rw [C.negCount_eq_card]
    exact Finset.card_pos.mpr ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hg0]; rfl⟩⟩
  dsimp only [simplifyWithSubst]
  change (match st.1.getD C.out (.const false) with
    | .const b => (⟨[.const b], n⟩ : StdCircuit n)
    | .wire w => (⟨st.2, w⟩ : StdCircuit n)).negCount < C.negCount
  cases st.1.getD C.out (.const false) with
  | const b => simpa [StdCircuit.negCount, StdGateOp.isNot] using hneg_pos
  | wire w =>
      rw [StdCircuit.negCount_eq_card, C.negCount_eq_card]
      have hssub :
          (Finset.univ.filter fun m : Fin st.2.length => st.2[m].isNot = true).image orig ⊂
          (Finset.univ.filter fun j : Fin C.gates.length => C.gates[j].isNot = true) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hg0]; rfl⟩, ?_⟩
          rw [Finset.mem_image]
          rintro ⟨m, _, hk_eq⟩
          exact hnot_mem m hk_eq
        · intro j hj
          rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          exact (horig_not m).symm.trans hm
      have hcard_lt := Finset.card_lt_card hssub
      rw [Finset.card_image_of_injective _ horig_inj] at hcard_lt
      exact hcard_lt

private theorem pairwise_idxOf_lt {l : List Nat} (hp : List.Pairwise (· < ·) l)
    {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a < b) : l.idxOf a < l.idxOf b := by
  by_contra hle
  have hba : l.idxOf b ≤ l.idxOf a := Nat.le_of_not_lt hle
  have hia : l.idxOf a < l.length := List.idxOf_lt_length_iff.mpr ha
  have hib : l.idxOf b < l.length := List.idxOf_lt_length_iff.mpr hb
  have hne : l.idxOf b ≠ l.idxOf a := by
    intro heq
    have h1 := List.getElem_idxOf hib
    have h2 := List.getElem_idxOf hia
    have h12 : l[l.idxOf b]'hib = l[l.idxOf a]'hia := by simp only [heq]
    rw [h1, h2] at h12; omega
  have hlt : l.idxOf b < l.idxOf a := Nat.lt_of_le_of_ne hba hne
  have hrel := List.pairwise_iff_getElem.mp hp _ _ hib hia hlt
  rw [List.getElem_idxOf hib, List.getElem_idxOf hia] at hrel; omega

private theorem remapWire_inj_on {n : Nat} {reach : Finset Nat} {kept : List Nat}
    (hreach_kept : ∀ w ∈ reach, n ≤ w → w - n ∈ kept) :
    ∀ w₁ ∈ reach, ∀ w₂ ∈ reach, remapWire n kept w₁ = remapWire n kept w₂ → w₁ = w₂ := by
  intro w₁ hw₁ w₂ hw₂ heq
  by_cases h1 : w₁ < n <;> by_cases h2 : w₂ < n
  · simpa [remapWire, h1, h2] using heq
  · have := hreach_kept w₂ hw₂ (Nat.le_of_not_lt h2)
    simp only [remapWire, h1, h2, ↓reduceIte] at heq; omega
  · have := hreach_kept w₁ hw₁ (Nat.le_of_not_lt h1)
    simp only [remapWire, h1, h2, ↓reduceIte] at heq; omega
  · have h1k := hreach_kept w₁ hw₁ (Nat.le_of_not_lt h1)
    have h2k := hreach_kept w₂ hw₂ (Nat.le_of_not_lt h2)
    simp only [remapWire, h1, h2, ↓reduceIte] at heq
    have hidx : kept.idxOf (w₁ - n) = kept.idxOf (w₂ - n) := by omega
    have hlen1 := List.idxOf_lt_length_iff.mpr h1k
    have hlen2 := List.idxOf_lt_length_iff.mpr h2k
    have g1 := List.getElem_idxOf hlen1
    have g2 := List.getElem_idxOf hlen2
    have g12 : kept[kept.idxOf (w₁ - n)]'hlen1 = kept[kept.idxOf (w₂ - n)]'hlen2 := by simp only [hidx]
    rw [g1, g2] at g12; omega

/-- Complete specification of dead-gate elimination `pruneUnreachable C`: preserves well-formedness,
evaluation, `Remark1Valid`, `ConstClean`, monotonicity, and never increases `energyOn` or `negCount`. -/
theorem pruneUnreachable_spec {n : Nat} {C : StdCircuit n} (hwf : C.WellFormed) :
    let C' := pruneUnreachable C
    C'.WellFormed ∧
    (∀ x : Assignment n, C'.eval x = C.eval x) ∧
    (∀ x : Assignment n, C'.energyOn x ≤ C.energyOn x) ∧
    (∀ x : Assignment n, C'.energyOn x ≤ C.energy) ∧
    (C.Remark1Valid → C'.Remark1Valid) ∧
    (C.ConstClean → C'.ConstClean) ∧
    (C.IsMonotone → C'.IsMonotone) ∧
    (C'.negCount ≤ C.negCount) := by
  let reach := markReach n C.gates C.gates.length {C.out}
  let kept := (List.range C.gates.length).filter fun j => decide (n + j ∈ reach)
  have hkept_iff : ∀ j, j ∈ kept ↔ j < C.gates.length ∧ n + j ∈ reach := by
    intro j; simp [kept, List.mem_filter, List.mem_range]
  have hkept_pw : List.Pairwise (· < ·) kept := (List.pairwise_lt_range).filter _
  have hkept_nd : kept.Nodup := hkept_pw.imp Nat.ne_of_lt
  have hgate_inp_lt : ∀ k (hk : k < C.gates.length), ∀ u ∈ C.gates[k].inputFinset, u < n + k := by
    intro k hk u hu
    have hbw := hwf.2 ⟨k, hk⟩; change C.gates[k].inputsLt (n + k) = true at hbw
    cases hg : C.gates[k] <;> rw [hg] at hbw hu
    · simp [StdGateOp.inputFinset] at hu
    · simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
      simp only [StdGateOp.inputFinset, Finset.mem_singleton] at hu; subst hu; exact hbw
    · simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
      simp only [StdGateOp.inputFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> [exact hbw.1; exact hbw.2]
    · simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
      simp only [StdGateOp.inputFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> [exact hbw.1; exact hbw.2]
  have hreach_bd : ∀ w ∈ reach, w < n + C.gates.length := by
    have hgen : ∀ k S, (∀ u ∈ S, u < n + C.gates.length) →
        ∀ w ∈ markReach n C.gates k S, w < n + C.gates.length := by
      intro k; induction k with
      | zero => intro S hS w hw; exact hS w hw
      | succ k ih =>
          intro S hS w hw; dsimp only [markReach] at hw
          by_cases hn : n + k ∈ S
          · simp only [hn, ↓reduceIte] at hw
            cases hg : C.gates[k]? with
            | none => rw [hg] at hw; exact ih S hS w hw
            | some g =>
                rw [hg] at hw
                have hk_lt : k < C.gates.length := List.getElem?_eq_some_iff.mp hg |>.1
                have hg_eq : g = C.gates[k] := by
                  rw [List.getElem?_eq_getElem hk_lt] at hg; exact (Option.some.inj hg).symm
                refine ih _ (fun u hu => ?_) w hw
                rcases Finset.mem_union.mp hu with hS' | hg'
                · exact hS u hS'
                · exact (hgate_inp_lt k hk_lt u (hg_eq ▸ hg')).trans (by omega)
          · simp only [hn, ↓reduceIte] at hw; exact ih S hS w hw
    exact hgen C.gates.length {C.out} fun u hu => by
      simp only [Finset.mem_singleton] at hu; subst hu; exact hwf.1
  have hreach_kept : ∀ w ∈ reach, n ≤ w → w - n ∈ kept := fun w hw hnw =>
    (hkept_iff _).mpr ⟨by have := hreach_bd w hw; omega, by
      have : n + (w - n) = w := by omega
      rwa [this]⟩
  have hcl : ∀ j (hj : j ∈ kept), ∀ u ∈ C.gates[j]'(hkept_iff j |>.mp hj).1 |>.inputFinset,
      u ∈ reach := fun j hj u hu =>
    markReach_closed_aux C.gates hwf.2 C.gates.length {C.out} j
      (hkept_iff j |>.mp hj).1 (hkept_iff j |>.mp hj).1 (hkept_iff j |>.mp hj).2 u hu
  have hwire_lt_of_lt : ∀ {j u}, j ∈ kept → u ∈ reach → u < n + j →
      remapWire n kept u < n + kept.idxOf j := by
    intro j u hj hu hlt
    by_cases hun : u < n
    · simp only [remapWire, hun, ↓reduceIte]; omega
    · have huk : u - n ∈ kept := hreach_kept u hu (Nat.le_of_not_lt hun)
      have hidx := pairwise_idxOf_lt hkept_pw huk hj (by omega)
      simp only [remapWire, hun, ↓reduceIte]; omega
  let C' : StdCircuit n := pruneUnreachable C
  have hwf' : C'.WellFormed := by
    refine StdCircuit.wellFormed_of_forall ?_ ?_
    · change remapWire n kept C.out < n + (kept.map _).length; rw [List.length_map]
      have hcout_reach : C.out ∈ reach :=
        markReach_subset C.gates C.gates.length {C.out} (Finset.mem_singleton_self _)
      by_cases hcn : C.out < n
      · simp only [remapWire, hcn, ↓reduceIte]; omega
      · have hidx := List.idxOf_lt_length_iff.mpr (hreach_kept C.out hcout_reach (Nat.le_of_not_lt hcn))
        simp only [remapWire, hcn, ↓reduceIte]; omega
    · intro idx hi
      have hidx_len : idx < kept.length := by
        simpa only [C', pruneUnreachable, List.length_map] using hi
      have hgate_eq : C'.gates[idx] = remapGate n kept (C.gates.getD (kept[idx]) (.const false)) := by
        let kg := kept.map fun j => remapGate n kept (C.gates.getD j (.const false))
        have hcg : C'.gates[idx] = kg[idx]'(by simpa [kg] using hidx_len) := rfl
        rw [hcg, List.getElem_map]
      have hj_mem : kept[idx] ∈ kept := List.getElem_mem hidx_len
      have hj_lt : kept[idx] < C.gates.length := (hkept_iff _).mp hj_mem |>.1
      have hidx_of : kept.idxOf kept[idx] = idx :=
        (List.Nodup.getElem_inj_iff hkept_nd).mp
          (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hj_mem))
      have hgd : C.gates.getD (kept[idx]) (.const false) = C.gates[kept[idx]] := by
        simp [List.getD, List.getElem?_eq_getElem hj_lt]
      rw [hgate_eq, hgd]
      have hbw := hwf.2 ⟨kept[idx], hj_lt⟩
      change C.gates[kept[idx]].inputsLt (n + kept[idx]) = true at hbw
      cases hg : C.gates[kept[idx]] with
      | const b => rfl
      | not s =>
          rw [hg] at hbw; simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
          have hs_reach := hcl kept[idx] hj_mem s (by simp [hg, StdGateOp.inputFinset])
          have hlt' := hwire_lt_of_lt hj_mem hs_reach hbw
          rw [hidx_of] at hlt'; simp [remapGate, StdGateOp.inputsLt, hlt']
      | and l r | or l r =>
          rw [hg] at hbw; simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
          have hl' := hwire_lt_of_lt hj_mem (hcl kept[idx] hj_mem l (by simp [hg, StdGateOp.inputFinset])) hbw.1
          have hr' := hwire_lt_of_lt hj_mem (hcl kept[idx] hj_mem r (by simp [hg, StdGateOp.inputFinset])) hbw.2
          rw [hidx_of] at hl' hr'; simp [remapGate, StdGateOp.inputsLt, hl', hr']
  have heval_wire : ∀ x : Assignment n, ∀ w ∈ reach,
      C'.evalWire x (remapWire n kept w) = C.evalWire x w := by
    intro x w
    induction w using Nat.strong_induction_on with
    | h w ih =>
        intro hw_reach
        by_cases hwn : w < n
        · simp only [remapWire, hwn, ↓reduceIte]
          rw [C'.evalWire_input x hwn, C.evalWire_input x hwn]
        · have hw_bd := hreach_bd w hw_reach
          have hj_lt : w - n < C.gates.length := by omega
          have hj_mem : w - n ∈ kept := hreach_kept w hw_reach (Nat.le_of_not_lt hwn)
          have hidx_len : kept.idxOf (w - n) < kept.length := List.idxOf_lt_length_iff.mpr hj_mem
          have hidx_lt : kept.idxOf (w - n) < C'.gates.length := by
            dsimp only [C', pruneUnreachable]; rw [List.length_map]; exact hidx_len
          have hrm : remapWire n kept w = n + kept.idxOf (w - n) := by simp [remapWire, hwn]
          have hgate_eq : C'.gates[kept.idxOf (w - n)] = remapGate n kept C.gates[w - n] := by
            let kg := kept.map fun j => remapGate n kept (C.gates.getD j (.const false))
            have hcg : C'.gates[kept.idxOf (w - n)] = kg[kept.idxOf (w - n)]'(by simpa [kg] using hidx_len) := rfl
            rw [hcg, List.getElem_map, List.getElem_idxOf hidx_len, List.getD, List.getElem?_eq_getElem hj_lt]; rfl
          have hw_eq : w = n + (w - n) := by omega
          rw [hrm]; conv_rhs => rw [hw_eq]
          have hbw := hwf.2 ⟨w - n, hj_lt⟩
          change C.gates[w - n].inputsLt (n + (w - n)) = true at hbw
          have hcl' : ∀ u ∈ C.gates[w - n].inputFinset, u ∈ reach := fun u hu =>
            markReach_closed_aux C.gates hwf.2 C.gates.length {C.out} (w - n) hj_lt hj_lt
              (hw_eq ▸ hw_reach) u hu
          cases hg : C.gates[w - n] with
          | const b =>
              have hg' : C'.gates[kept.idxOf (w - n)] = .const b := by rw [hgate_eq, hg]; rfl
              rw [C'.evalWire_const x hidx_lt hg', C.evalWire_const x hj_lt hg]
          | not s =>
              rw [hg] at hbw hcl'; simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
              have hg' : C'.gates[kept.idxOf (w - n)] = .not (remapWire n kept s) := by
                rw [hgate_eq, hg]; rfl
              rw [C'.evalWire_not hwf' x hidx_lt hg', C.evalWire_not hwf x hj_lt hg,
                ih s (by omega) (hcl' s (by simp [StdGateOp.inputFinset]))]
          | and l r =>
              rw [hg] at hbw hcl'; simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
              have hg' : C'.gates[kept.idxOf (w - n)] =
                  .and (remapWire n kept l) (remapWire n kept r) := by rw [hgate_eq, hg]; rfl
              rw [C'.evalWire_and hwf' x hidx_lt hg', C.evalWire_and hwf x hj_lt hg,
                ih l (by omega) (hcl' l (by simp [StdGateOp.inputFinset])),
                ih r (by omega) (hcl' r (by simp [StdGateOp.inputFinset]))]
          | or l r =>
              rw [hg] at hbw hcl'; simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
              have hg' : C'.gates[kept.idxOf (w - n)] =
                  .or (remapWire n kept l) (remapWire n kept r) := by rw [hgate_eq, hg]; rfl
              rw [C'.evalWire_or hwf' x hidx_lt hg', C.evalWire_or hwf x hj_lt hg,
                ih l (by omega) (hcl' l (by simp [StdGateOp.inputFinset])),
                ih r (by omega) (hcl' r (by simp [StdGateOp.inputFinset]))]
  let orig : Fin C'.gates.length → Fin C.gates.length := fun idx =>
    have h1 : idx.val < kept.length := by
      have hi := idx.isLt; dsimp only [C', pruneUnreachable] at hi; simpa only [List.length_map] using hi
    ⟨kept[idx.val]'h1, (hkept_iff _).mp (List.getElem_mem h1) |>.1⟩
  have horig_inj : Function.Injective orig := by
    intro i₁ i₂ heq
    have h1 : i₁.val < kept.length := by
      have hi := i₁.isLt; dsimp only [C', pruneUnreachable] at hi; simpa [List.length_map] using hi
    have h2 : i₂.val < kept.length := by
      have hi := i₂.isLt; dsimp only [C', pruneUnreachable] at hi; simpa [List.length_map] using hi
    exact Fin.ext ((List.Nodup.getElem_inj_iff hkept_nd).mp (congrArg Fin.val heq))
  have horig_eq : ∀ idx : Fin C'.gates.length, C'.gates[idx] = remapGate n kept C.gates[orig idx] := by
    intro idx
    have h1 : idx.val < kept.length := by
      have hi := idx.isLt; dsimp only [C', pruneUnreachable] at hi; simpa [List.length_map] using hi
    have hj_lt := (hkept_iff _).mp (List.getElem_mem h1) |>.1
    change C'.gates[idx.val] = _; dsimp only [C', pruneUnreachable]
    simp only [List.getElem_map, orig, List.getD]; rw [List.getElem?_eq_getElem hj_lt]; rfl
  have henergy : ∀ x : Assignment n, C'.energyOn x ≤ C.energyOn x := fun x => by
    refine StdCircuit.energyOn_le_of_inj orig (fun i₁ i₂ _ _ _ _ heq => horig_inj heq)
      (fun idx hinner hval => ?_)
    have h1 : idx.val < kept.length := by
      have hi := idx.isLt; dsimp only [C', pruneUnreachable] at hi; simpa [List.length_map] using hi
    have hj_reach : n + (orig idx).val ∈ reach := (hkept_iff _).mp (List.getElem_mem h1) |>.2
    have hrm : remapWire n kept (n + (orig idx).val) = n + idx.val := by
      have hidx_of : kept.idxOf kept[idx.val] = idx.val :=
        (List.Nodup.getElem_inj_iff hkept_nd).mp
          (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem h1)))
      simp [remapWire, orig, hidx_of]
    have hinner' : C.gates[orig idx].isInnerGate = true := by
      have hg := horig_eq idx
      cases hco : C.gates[orig idx] <;> rw [hco, remapGate] at hg <;> rw [hg] at hinner <;>
        simp [StdGateOp.isInnerGate] at hinner ⊢
    refine ⟨hinner', ?_⟩
    rw [← heval_wire x (n + (orig idx).val) hj_reach, hrm]; exact hval
  refine ⟨hwf', fun x => heval_wire x C.out (markReach_subset _ _ _ (Finset.mem_singleton_self _)),
    henergy, fun x => (henergy x).trans (C.energyOn_le_energy x), ?_, ?_, ?_, ?_⟩
  · intro hrem1
    constructor
    · intro idx s' hnot
      have hg := horig_eq idx; rw [hnot] at hg
      cases hco : C.gates[orig idx] with
      | const _ | and _ _ | or _ _ => simp [hco, remapGate] at hg
      | not s =>
          rw [hco, remapGate] at hg; injection hg with hs'_eq
          by_cases hsn_lt : s < n
          · left; rw [hs'_eq]; simp [remapWire, hsn_lt]
          · rcases hrem1.1 (orig idx) s hco with hsn | ⟨hs_lt, hsn, hsc⟩
            · exact absurd hsn hsn_lt
            · have hidx_len : idx.val < kept.length := by
                have hi := idx.isLt; dsimp only [C', pruneUnreachable] at hi; simpa [List.length_map] using hi
              have hs_in : s ∈ C.gates[orig idx].inputFinset := by rw [hco]; simp [StdGateOp.inputFinset]
              have hs_reach := hcl _ (List.getElem_mem hidx_len) s hs_in
              have hsn_ge : n ≤ s := Nat.le_of_not_lt hsn_lt
              have hsk := hreach_kept s hs_reach hsn_ge
              have hs_idx : kept.idxOf (s - n) < C'.gates.length := by
                dsimp only [C', pruneUnreachable]; rw [List.length_map]
                exact List.idxOf_lt_length_iff.mpr hsk
              have hs'_val : s' = n + kept.idxOf (s - n) := by rw [hs'_eq]; simp [remapWire, hsn_lt]
              have hs'_sub : s' - n < C'.gates.length := by
                rw [hs'_val, Nat.add_sub_cancel_left]; exact hs_idx
              have heq_s := horig_eq ⟨s' - n, hs'_sub⟩
              have horig_s : orig ⟨s' - n, hs'_sub⟩ = ⟨s - n, hs_lt⟩ := by
                apply Fin.ext; simp only [orig, hs'_val, Nat.add_sub_cancel_left]
                exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hsk)
              rw [horig_s] at heq_s
              have heq_s' : C'.gates[s' - n]'hs'_sub = remapGate n kept (C.gates[s - n]'hs_lt) := heq_s
              right; refine ⟨hs'_sub, ?_, ?_⟩
              · change (C'.gates[s' - n]'hs'_sub).isNot = false
                rw [heq_s']
                change (C.gates[s - n]'hs_lt).isNot = false at hsn
                cases hcs : C.gates[s - n]'hs_lt <;> simp [hcs, StdGateOp.isNot, remapGate] at hsn ⊢
              · change (C'.gates[s' - n]'hs'_sub).isConst = false
                rw [heq_s']
                change (C.gates[s - n]'hs_lt).isConst = false at hsc
                cases hcs : C.gates[s - n]'hs_lt <;> simp [hcs, StdGateOp.isConst, remapGate] at hsc ⊢
    · intro idx₁ idx₂ s' h1 h2
      have hg1 := horig_eq idx₁; have hg2 := horig_eq idx₂; rw [h1] at hg1; rw [h2] at hg2
      cases hc1 : C.gates[orig idx₁] with
      | const _ | and _ _ | or _ _ => simp [hc1, remapGate] at hg1
      | not s₁ =>
          cases hc2 : C.gates[orig idx₂] with
          | const _ | and _ _ | or _ _ => simp [hc2, remapGate] at hg2
          | not s₂ =>
              rw [hc1, remapGate] at hg1; rw [hc2, remapGate] at hg2
              injection hg1 with hs1_eq; injection hg2 with hs2_eq
              have hlen1 : idx₁.val < kept.length := by
                have hi := idx₁.isLt; dsimp only [C', pruneUnreachable] at hi; simpa [List.length_map] using hi
              have hlen2 : idx₂.val < kept.length := by
                have hi := idx₂.isLt; dsimp only [C', pruneUnreachable] at hi; simpa [List.length_map] using hi
              have hs1_in : s₁ ∈ C.gates[orig idx₁].inputFinset := by rw [hc1]; simp [StdGateOp.inputFinset]
              have hs2_in : s₂ ∈ C.gates[orig idx₂].inputFinset := by rw [hc2]; simp [StdGateOp.inputFinset]
              have hr1 := hcl _ (List.getElem_mem hlen1) s₁ hs1_in
              have hr2 := hcl _ (List.getElem_mem hlen2) s₂ hs2_in
              have hs_eq := remapWire_inj_on hreach_kept s₁ hr1 s₂ hr2 (hs1_eq.symm.trans hs2_eq)
              subst hs_eq; exact horig_inj (hrem1.2 (orig idx₁) (orig idx₂) s₁ hc1 hc2)
  · intro hcc
    rcases hcc with ⟨b, hgs, hout⟩ | hcf
    · left
      have hreach_sub : reach = {n} := by
        dsimp only [reach]; rw [hgs, hout]
        simp [markReach, StdGateOp.inputFinset]
      have hkept_eq : kept = [0] := by simp [kept, hgs, hreach_sub]
      refine ⟨b, ?_, ?_⟩
      · change (kept.map fun j => remapGate n kept (C.gates.getD j (.const false))) = [.const b]
        rw [hkept_eq, hgs]; rfl
      · change remapWire n kept C.out = n; rw [hkept_eq, hout]; simp [remapWire]
    · right; intro g hg; obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hg
      have heq : (pruneUnreachable C).gates[idx] = remapGate n kept C.gates[orig ⟨idx, hidx⟩] :=
        horig_eq ⟨idx, hidx⟩
      have hnc : C.gates[orig ⟨idx, hidx⟩].isConst = false := hcf _ (List.getElem_mem (orig ⟨idx, hidx⟩).isLt)
      rw [heq]
      cases hco : C.gates[orig ⟨idx, hidx⟩] with
      | const _ => rw [hco] at hnc; cases hnc
      | not _ | and _ _ | or _ _ => rfl
  · intro hmon g hg; obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hg
    have heq : (pruneUnreachable C).gates[idx] = remapGate n kept C.gates[orig ⟨idx, hidx⟩] :=
      horig_eq ⟨idx, hidx⟩
    have hnm : C.gates[orig ⟨idx, hidx⟩].isNot = false := hmon _ (List.getElem_mem (orig ⟨idx, hidx⟩).isLt)
    rw [heq]
    cases hco : C.gates[orig ⟨idx, hidx⟩] with
    | not _ => rw [hco] at hnm; cases hnm
    | const _ | and _ _ | or _ _ => rfl
  · rw [C'.negCount_eq_card, C.negCount_eq_card]
    refine Finset.card_le_card_of_injOn orig ?_ (fun _ _ _ _ heq => horig_inj heq)
    intro idx hm; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    have heq := horig_eq idx; rw [heq] at hm
    cases hco : C.gates[orig idx] <;> simp [hco, StdGateOp.isNot, remapGate] at hm ⊢

/-- Complete specification of `normalizeRemark1`: combines `simplifyConstFold` and
`pruneUnreachable` into a single dead-gate-safe `Remark 1` normalizer. -/
theorem normalizeRemark1_spec {n : Nat} {C : StdCircuit n} (hwf : C.WellFormed) :
    let C' := normalizeRemark1 C
    C'.WellFormed ∧
    C'.Remark1Valid ∧
    C'.ConstClean ∧
    (∀ x : Assignment n, C'.eval x = C.eval x) ∧
    (∀ x : Assignment n, C'.energyOn x ≤ C.energyOn x) ∧
    (∀ x : Assignment n, C'.energyOn x ≤ C.energy) ∧
    (C'.negCount ≤ C.negCount) := by
  have hs := simplifyWithSubst_spec (fun _ => none) hwf
  have hp := pruneUnreachable_spec hs.1
  have hneg := simplifyWithSubst_negCount_le (fun _ => none) hwf
  refine ⟨hp.1, hp.2.2.2.2.1 hs.2.1, hp.2.2.2.2.2.1 hs.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [normalizeRemark1, simplifyConstFold]
    rw [hp.2.1 x, hs.2.2.2.1 x]
    rfl
  · intro x
    dsimp only [normalizeRemark1, simplifyConstFold]
    exact (hp.2.2.1 x).trans (by simpa using hs.2.2.2.2.1 x)
  · intro x
    dsimp only [normalizeRemark1, simplifyConstFold]
    exact (hp.2.2.1 x).trans (hs.2.2.2.2.2.1 x)
  · dsimp only [normalizeRemark1, simplifyConstFold]
    exact hp.2.2.2.2.2.2.2.trans hneg

/-! ## Section 5: DAG Wire-Expansion, `Lemma 1` (Monotone), & `Lemma 2` (`Remark 1` Negations) -/

private def activeWires (n k : Nat) (S : Finset Nat) : Finset Nat :=
  S.filter fun w => w < n + k

private def expandedGates (n k : Nat) (gs : List StdGateOp) (S : Finset Nat) :
    Finset (Fin gs.length) :=
  Finset.univ.filter fun j : Fin gs.length => k ≤ j.val ∧ n + j.val ∈ S ∧ gs[j].isInnerGate = true

private theorem card_inputFinset_le_two (g : StdGateOp) : g.inputFinset.card ≤ 2 := by
  cases g <;> simp only [StdGateOp.inputFinset]
  · exact Nat.zero_le 2
  · simp
  · exact Finset.card_le_two
  · exact Finset.card_le_two

private theorem markReach_expansion_inv (n : Nat) (gs : List StdGateOp)
    (hwf : ∀ i : Fin gs.length, gs[i].inputsLt (n + i.val) = true) :
    ∀ k ≤ gs.length, ∀ S : Finset Nat,
      (activeWires n 0 (markReach n gs k S)).card + (expandedGates n k gs S).card ≤
      (expandedGates n 0 gs (markReach n gs k S)).card + (activeWires n k S).card := by
  intro k
  induction k with
  | zero =>
      intro _ S
      simp [markReach, Nat.add_comm]
  | succ k ih =>
      intro hk S
      have hk_lt : k < gs.length := hk
      dsimp only [markReach]
      by_cases hn_k : n + k ∈ S
      · simp only [hn_k, ↓reduceIte, List.getElem?_eq_getElem hk_lt]
        set S' := S ∪ gs[k].inputFinset
        have hih := ih (Nat.le_of_lt hk_lt) S'
        have hbw := hwf ⟨k, hk_lt⟩
        change gs[k].inputsLt (n + k) = true at hbw
        have hinp_lt : ∀ u ∈ gs[k].inputFinset, u < n + k := by
          intro u hu
          cases hg : gs[k] <;> rw [hg] at hbw hu
          · simp [StdGateOp.inputFinset] at hu
          · simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
            simp only [StdGateOp.inputFinset, Finset.mem_singleton] at hu; subst hu; exact hbw
          · simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
            simp only [StdGateOp.inputFinset, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> [exact hbw.1; exact hbw.2]
          · simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
            simp only [StdGateOp.inputFinset, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> [exact hbw.1; exact hbw.2]
        have hact_sub : activeWires n k S' =
            (activeWires n (k + 1) S).erase (n + k) ∪ gs[k].inputFinset := by
          ext u
          simp only [activeWires, S', Finset.mem_filter, Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro ⟨hs | hg, hu⟩
            · left; exact ⟨by omega, hs, by omega⟩
            · right; exact hg
          · rintro (⟨_, hs, hu⟩ | hg)
            · exact ⟨Or.inl hs, by omega⟩
            · exact ⟨Or.inr hg, hinp_lt u hg⟩
        have hact_k_mem : n + k ∈ activeWires n (k + 1) S :=
          Finset.mem_filter.mpr ⟨hn_k, by omega⟩
        have hcard_act : (activeWires n k S').card ≤
            (activeWires n (k + 1) S).card - 1 + gs[k].inputFinset.card := by
          rw [hact_sub]
          calc ((activeWires n (k + 1) S).erase (n + k) ∪ gs[k].inputFinset).card
              ≤ ((activeWires n (k + 1) S).erase (n + k)).card + gs[k].inputFinset.card :=
                  Finset.card_union_le _ _
            _ = (activeWires n (k + 1) S).card - 1 + gs[k].inputFinset.card := by
                  rw [Finset.card_erase_of_mem hact_k_mem]
        have hact_pos : 1 ≤ (activeWires n (k + 1) S).card :=
          Finset.card_pos.mpr ⟨n + k, hact_k_mem⟩
        have hexp_sub : ∀ j : Fin gs.length,
            (k ≤ j.val ∧ n + j.val ∈ S' ∧ gs[j].isInnerGate = true) ↔
            ((k + 1 ≤ j.val ∧ n + j.val ∈ S ∧ gs[j].isInnerGate = true) ∨
              (j = ⟨k, hk_lt⟩ ∧ gs[k].isInnerGate = true)) := by
          intro j
          constructor
          · rintro ⟨hkj, hmem, hg⟩
            by_cases hjeq : j.val = k
            · have hjk : j = ⟨k, hk_lt⟩ := Fin.ext hjeq
              subst hjk; right; exact ⟨rfl, hg⟩
            · left; refine ⟨by omega, ?_, hg⟩
              rcases Finset.mem_union.mp hmem with hS | hinp
              · exact hS
              · have := hinp_lt (n + j.val) hinp; omega
          · rintro (⟨hkj, hmem, hg⟩ | ⟨rfl, hg⟩)
            · exact ⟨by omega, Finset.mem_union_left _ hmem, hg⟩
            · exact ⟨le_rfl, Finset.mem_union_left _ hn_k, hg⟩
        have hk_not_mem : ⟨k, hk_lt⟩ ∉ expandedGates n (k + 1) gs S := by simp [expandedGates]
        cases hinner : gs[k].isInnerGate
        · have hinp_empty : gs[k].inputFinset = ∅ := by
            cases hg : gs[k] <;> simp [hg, StdGateOp.isInnerGate, StdGateOp.inputFinset] at hinner ⊢
          have hexp_eq : expandedGates n k gs S' = expandedGates n (k + 1) gs S := by
            ext j; simp only [expandedGates, Finset.mem_filter, Finset.mem_univ, true_and, hexp_sub j,
              hinner, Bool.false_eq_true, and_false, or_false]
          rw [hexp_eq] at hih
          have hcard_a' : (activeWires n k S').card ≤ (activeWires n (k + 1) S).card := by
            rw [hinp_empty, Finset.card_empty, Nat.add_zero] at hcard_act; omega
          exact hih.trans (Nat.add_le_add_left hcard_a' _)
        · have hexp_eq : expandedGates n k gs S' =
              insert ⟨k, hk_lt⟩ (expandedGates n (k + 1) gs S) := by
            ext j; simp only [expandedGates, Finset.mem_filter, Finset.mem_univ, true_and, hexp_sub j,
              hinner, and_true, Finset.mem_insert, or_comm]
          have hcard_exp : (expandedGates n k gs S').card = (expandedGates n (k + 1) gs S).card + 1 := by
            rw [hexp_eq, Finset.card_insert_of_notMem hk_not_mem]
          have hinp_card := card_inputFinset_le_two gs[k]
          rw [hcard_exp] at hih; omega
      · simp only [hn_k, ↓reduceIte]
        have hih := ih (Nat.le_of_lt hk_lt) S
        have hact_eq : activeWires n k S = activeWires n (k + 1) S := by
          ext u; simp only [activeWires, Finset.mem_filter]; constructor
          · rintro ⟨hu, hlt⟩; exact ⟨hu, by omega⟩
          · rintro ⟨hu, hlt⟩; refine ⟨hu, ?_⟩
            by_cases heq : u = n + k
            · subst heq; exact absurd hu hn_k
            · omega
        have hexp_eq : expandedGates n k gs S = expandedGates n (k + 1) gs S := by
          ext j; simp only [expandedGates, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
          · rintro ⟨hkj, hmem, hg⟩; refine ⟨?_, hmem, hg⟩
            by_cases heq : j.val = k
            · rw [heq] at hmem; exact absurd hmem hn_k
            · omega
          · rintro ⟨hkj, hmem, hg⟩; exact ⟨by omega, hmem, hg⟩
        rw [hact_eq, hexp_eq] at hih; exact hih

/-- Wire-expansion invariant: the number of input wires reachable from `w` never exceeds the number
of inner `{∨₂, ∧₂, ¬}` gates reachable from `w` plus `1`. -/
theorem card_reachableInputs_le_inner_succ {n : Nat} {C : StdCircuit n} (hwf : C.WellFormed)
    {w : Nat} (hw : w < n + C.gates.length) :
    (reachableInputs C w).card ≤
      (Finset.univ.filter fun j : Fin C.gates.length =>
        n + j.val ∈ reachableWires C w ∧ C.gates[j].isInnerGate = true).card + 1 := by
  have hinv := markReach_expansion_inv n C.gates hwf.2 C.gates.length (le_rfl) {w}
  have hexp_empty : expandedGates n C.gates.length C.gates {w} = ∅ := by ext j; simp [expandedGates]
  have hact_singleton : (activeWires n C.gates.length {w}).card = 1 := by
    have hsub : activeWires n C.gates.length {w} = {w} := by
      ext u; simp only [activeWires, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hw⟩⟩
    rw [hsub, Finset.card_singleton]
  rw [hexp_empty, Finset.card_empty, Nat.add_zero, hact_singleton] at hinv
  have hexp0 : expandedGates n 0 C.gates (reachableWires C w) =
      Finset.univ.filter fun j : Fin C.gates.length =>
        n + j.val ∈ reachableWires C w ∧ C.gates[j].isInnerGate = true := by
    ext j; simp [expandedGates]
  change (activeWires n 0 (reachableWires C w)).card ≤
    (expandedGates n 0 C.gates (reachableWires C w)).card + 1 at hinv
  rw [hexp0] at hinv
  have hinp_card : (reachableInputs C w).card ≤ (activeWires n 0 (reachableWires C w)).card := by
    have hmap : (reachableInputs C w).image Fin.val ⊆ activeWires n 0 (reachableWires C w) := by
      intro u hu; rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, by omega⟩
    rw [← Finset.card_image_of_injective (reachableInputs C w) Fin.val_injective]
    exact Finset.card_le_card hmap
  exact hinp_card.trans hinv

/-- **SSWX19 Lemma 1 (`lemma1_monotone_reach_energy_lb`):** Any monotone standard-basis circuit `C`
whose output depends on a variable subset `S` satisfies `S.card - 1 ≤ EC(C)`. -/
theorem lemma1_monotone_reach_energy_lb {n : Nat} {C : StdCircuit n}
    (hwf : C.WellFormed) (hmon : C.IsMonotone) (S : Finset (Fin n))
    (hdep : DependsOnVars C.eval S) :
    S.card - 1 ≤ C.energy := by
  let C' := simplifyConstFold C
  have hs := simplifyWithSubst_spec (fun _ => none) hwf
  have hmon' := simplifyWithSubst_preserves_monotone (fun _ => none) hwf hmon
  have hwf' : C'.WellFormed := hs.1
  have heval' : ∀ x, C'.eval x = C.eval x := fun x => by
    simpa [C', simplifyConstFold] using hs.2.2.2.1 x
  have hec' : C'.energy ≤ C.energy := C'.energy_le_of_forall fun x => hs.2.2.2.2.2.1 x
  rcases hs.2.2.1 with ⟨b, hgs, hout⟩ | hcf
  · change C'.gates = [.const b] at hgs; change C'.out = n at hout
    have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
      obtain ⟨x, hx⟩ := hdep i hi
      have hconst0 : ∀ y : Assignment n, C'.evalWire y C'.out = b := fun y => by
        rw [hout]
        change C'.evalWire y (n + 0) = b
        exact C'.evalWire_const y (by simp [hgs]) (by simp [hgs])
      rw [← heval' (flipBit x i), ← heval' x] at hx
      dsimp only [StdCircuit.eval] at hx
      rw [hconst0 (flipBit x i), hconst0 x] at hx
      exact hx rfl
    rw [hS0, Finset.card_empty]; simp
  · have hallOne : ∀ w < n + C'.gates.length, C'.evalWire (fun _ => true) w = true := by
      intro w
      induction w using Nat.strong_induction_on with
      | h w ih =>
          intro hw
          by_cases hwn : w < n
          · exact C'.evalWire_input _ hwn
          · have hj : w - n < C'.gates.length := by omega
            have hw_eq : w = n + (w - n) := by omega
            rw [hw_eq]
            have hbw := hwf'.2 ⟨w - n, hj⟩
            change C'.gates[w - n].inputsLt (n + (w - n)) = true at hbw
            have hnm := hmon' _ (List.getElem_mem hj)
            have hnc := hcf _ (List.getElem_mem hj)
            cases hg : C'.gates[w - n] <;> rw [hg] at hbw hnm hnc
            · simp [StdGateOp.isConst] at hnc
            · simp [StdGateOp.isNot] at hnm
            · simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
              rw [C'.evalWire_and hwf' _ hj hg, ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
              rfl
            · simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
              rw [C'.evalWire_or hwf' _ hj hg, ih _ (by omega) (by omega)]
              rfl
    have hsub : S ⊆ reachableInputs C' C'.out := by
      intro i hi
      by_contra hnot
      obtain ⟨x, hx⟩ := hdep i hi
      have heq := evalWire_eq_of_agree_reachableInputs hwf' C'.out (flipBit x i) x (fun j hj => by
        have hji : j ≠ i := fun h => hnot (h ▸ hj)
        simp [flipBit, hji]) C'.out hwf'.1 (reachableWires_self C' C'.out)
      rw [← heval' (flipBit x i), ← heval' x] at hx
      exact hx heq
    have hcard := (Finset.card_le_card hsub).trans
      (card_reachableInputs_le_inner_succ hwf' hwf'.1)
    have hgates_le :
        (Finset.univ.filter fun j : Fin C'.gates.length =>
          n + j.val ∈ reachableWires C' C'.out ∧ C'.gates[j].isInnerGate = true).card ≤
        C'.energyOn (fun _ => true) := by
      rw [C'.energyOn_eq_card]
      refine Finset.card_le_card fun j hj => ?_
      rcases Finset.mem_filter.mp hj with ⟨_, _, hinner⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinner,
        hallOne (n + j.val) (by have := j.isLt; omega)⟩
    have he1 := hcard.trans (Nat.add_le_add_right (hgates_le.trans (C'.energyOn_le_energy _)) 1)
    omega

/-- **SSWX19 Lemma 2 (`lemma2_remark1_negCount_le_energy`):** Any `Remark 1`-valid and
`ConstClean` circuit `C` satisfies `C.negCount ≤ C.energyOn 0^n ≤ C.energy`. -/
theorem lemma2_remark1_negCount_le_energy {n : Nat} {C : StdCircuit n}
    (hwf : C.WellFormed) (hr1 : C.Remark1Valid) (hcc : C.ConstClean) :
    C.negCount ≤ C.energyOn (fun _ => false) ∧
    C.negCount ≤ C.energy := by
  let z₀ : Assignment n := fun _ => false
  have hpt : C.negCount ≤ C.energyOn z₀ := by
    rcases hcc with ⟨b, hgs, _⟩ | hcf
    · simp [StdCircuit.negCount, hgs, StdGateOp.isNot]
    · rw [C.negCount_eq_card, C.energyOn_eq_card]
      classical
      let fVal : Fin C.gates.length → Nat := fun i =>
        match C.gates[i] with
        | .not s =>
            if s < n then i.val
            else if C.evalWire z₀ s then s - n else i.val
        | _ => i.val
      let f : Fin C.gates.length → Fin C.gates.length := fun i =>
        @dite _ (fVal i < C.gates.length) (Nat.decLt _ _) (fun h => ⟨fVal i, h⟩) (fun _ => i)
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        cases hg : C.gates[i] with
        | const _ | and _ _ | or _ _ => rw [hg] at hi; simp [StdGateOp.isNot] at hi
        | not s =>
            have hfv_base : fVal i =
                (if s < n then i.val else if C.evalWire z₀ s then s - n else i.val) := by
              dsimp only [fVal]; rw [hg]
            by_cases hsn : s < n
            · have hf_eq : f i = i := by
                have hfv : fVal i = i.val := by simp [hfv_base, hsn]
                simp [f, hfv, i.isLt]
              rw [hf_eq, hg]
              refine ⟨rfl, ?_⟩
              rw [C.evalWire_not hwf z₀ i.isLt hg, C.evalWire_input z₀ hsn]; rfl
            · by_cases hval : C.evalWire z₀ s = true
              · rcases hr1.1 i s hg with hlt | ⟨hs_lt, _, hsc⟩
                · exact absurd hlt hsn
                · have hfv : fVal i = s - n := by simp [hfv_base, hsn, hval]
                  have hf_eq : f i = ⟨s - n, hs_lt⟩ := by simp [f, hfv, hs_lt]
                  rw [hf_eq]
                  have hsn_eq : n + (s - n) = s := by omega
                  refine ⟨?_, by change C.evalWire z₀ (n + (s - n)) = true; rw [hsn_eq]; exact hval⟩
                  change C.gates[s - n].isInnerGate = true
                  cases hgs : C.gates[s - n] <;> simp [hgs, StdGateOp.isConst, StdGateOp.isInnerGate] at hsc ⊢
              · have hf_eq : f i = i := by
                  have hfv : fVal i = i.val := by simp [hfv_base, hsn, hval]
                  simp [f, hfv, i.isLt]
                rw [hf_eq, hg]
                refine ⟨rfl, ?_⟩
                rw [C.evalWire_not hwf z₀ i.isLt hg, Bool.eq_false_iff.mpr hval]; rfl
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        cases hg1 : C.gates[i₁] with
        | const _ | and _ _ | or _ _ => rw [hg1] at hi₁; simp [StdGateOp.isNot] at hi₁
        | not s₁ =>
            cases hg2 : C.gates[i₂] with
            | const _ | and _ _ | or _ _ => rw [hg2] at hi₂; simp [StdGateOp.isNot] at hi₂
            | not s₂ =>
                have hf1 : f i₁ = i₁ ∨
                    (¬ s₁ < n ∧ C.evalWire z₀ s₁ = true ∧ (f i₁).val = s₁ - n ∧
                      C.gates[f i₁].isNot = false) := by
                  have hfv1 : fVal i₁ =
                      (if s₁ < n then i₁.val else if C.evalWire z₀ s₁ then s₁ - n else i₁.val) := by
                    dsimp only [fVal]; rw [hg1]
                  by_cases h1 : s₁ < n
                  · have hf_eq : f i₁ = i₁ := by
                      have hfv : fVal i₁ = i₁.val := by simp [hfv1, h1]
                      simp [f, hfv, i₁.isLt]
                    exact Or.inl hf_eq
                  · by_cases hv1 : C.evalWire z₀ s₁ = true
                    · rcases hr1.1 i₁ s₁ hg1 with h | ⟨hs_lt, hsn, _⟩
                      · exact absurd h h1
                      · have hfv : fVal i₁ = s₁ - n := by simp [hfv1, h1, hv1]
                        have hf_eq : f i₁ = ⟨s₁ - n, hs_lt⟩ := by simp [f, hfv, hs_lt]
                        have hget1 : C.gates[f i₁] = C.gates[s₁ - n] := congrArg (fun j => C.gates[j.val]) hf_eq
                        right; refine ⟨h1, hv1, by simp [hf_eq], ?_⟩
                        rw [hget1]; exact hsn
                    · have hf_eq : f i₁ = i₁ := by
                        have hfv : fVal i₁ = i₁.val := by simp [hfv1, h1, hv1]
                        simp [f, hfv, i₁.isLt]
                      exact Or.inl hf_eq
                have hf2 : f i₂ = i₂ ∨
                    (¬ s₂ < n ∧ C.evalWire z₀ s₂ = true ∧ (f i₂).val = s₂ - n ∧
                      C.gates[f i₂].isNot = false) := by
                  have hfv2 : fVal i₂ =
                      (if s₂ < n then i₂.val else if C.evalWire z₀ s₂ then s₂ - n else i₂.val) := by
                    dsimp only [fVal]; rw [hg2]
                  by_cases h2 : s₂ < n
                  · have hf_eq : f i₂ = i₂ := by
                      have hfv : fVal i₂ = i₂.val := by simp [hfv2, h2]
                      simp [f, hfv, i₂.isLt]
                    exact Or.inl hf_eq
                  · by_cases hv2 : C.evalWire z₀ s₂ = true
                    · rcases hr1.1 i₂ s₂ hg2 with h | ⟨hs_lt, hsn, _⟩
                      · exact absurd h h2
                      · have hfv : fVal i₂ = s₂ - n := by simp [hfv2, h2, hv2]
                        have hf_eq : f i₂ = ⟨s₂ - n, hs_lt⟩ := by simp [f, hfv, hs_lt]
                        have hget2 : C.gates[f i₂] = C.gates[s₂ - n] := congrArg (fun j => C.gates[j.val]) hf_eq
                        right; refine ⟨h2, hv2, by simp [hf_eq], ?_⟩
                        rw [hget2]; exact hsn
                    · have hf_eq : f i₂ = i₂ := by
                        have hfv : fVal i₂ = i₂.val := by simp [hfv2, h2, hv2]
                        simp [f, hfv, i₂.isLt]
                      exact Or.inl hf_eq
                rcases hf1 with ha1 | ⟨_, _, hval1, hnot1⟩ <;> rcases hf2 with ha2 | ⟨_, _, hval2, hnot2⟩
                · exact ha1.symm.trans (heq.trans ha2)
                · exfalso
                  have hg_eq : C.gates[f i₂] = C.gates[i₁] :=
                    congrArg (fun j => C.gates[j.val]) (ha1.symm.trans heq).symm
                  rw [hg_eq, hg1] at hnot2; cases hnot2
                · exfalso
                  have hg_eq : C.gates[f i₁] = C.gates[i₂] := congrArg (fun j => C.gates[j.val]) (heq.trans ha2)
                  rw [hg_eq, hg2] at hnot1; cases hnot1
                · have hval : s₁ - n = s₂ - n := hval1.symm.trans ((congrArg Fin.val heq).trans hval2)
                  have hs_eq : s₁ = s₂ := by omega
                  subst hs_eq; exact hr1.2 i₁ i₂ s₁ hg1 hg2
  exact ⟨hpt, hpt.trans (C.energyOn_le_energy z₀)⟩

/-! ## Section 6: Positive Sensitivity vs. Circuit Energy & `AND_n` Lower Bound -/

/-- Positive sensitivity `psens(f, a)` at input `a`: number of coordinates `i` with `a i = true`
whose flip changes `f`. -/
def psensAt {n : Nat} (f : Assignment n → Bool) (a : Assignment n) : Nat :=
  (Finset.univ.filter fun i : Fin n => a i = true ∧ f (flipBit a i) ≠ f a).card

/-- `n`-bit conjunction Boolean function `AND_n`. -/
def andBool (n : Nat) : Assignment n → Bool :=
  fun x => decide (∀ i : Fin n, x i = true)

/-- `n`-bit disjunction Boolean function `OR_n`. -/
def orBool (n : Nat) : Assignment n → Bool :=
  fun x => decide (∃ i : Fin n, x i = true)

/-- Inlined positive-sensitivity circuit-energy lower bound (`SSWX19` §3.2):
`psens(f, a) ≤ 2 * EC(C) + 1` for every well-formed `StdCircuit n` computing `f` and every
assignment `a`. In fact `psens(f, a) ≤ 2 * EC(C)` whenever the simplified circuit output is a
gate wire (`C'.out ≥ n`), and `≤ 1` when `C'.out < n`. -/
theorem inlined_psens_le_two_ec_plus_one {n : Nat} {f : Assignment n → Bool} {C : StdCircuit n}
    (hwf : C.WellFormed) (hc : C.Computes f) (a : Assignment n) :
    psensAt f a ≤ 2 * C.energy + 1 := by
  let C' := simplifyConstFold C
  have hs := simplifyWithSubst_spec (fun _ => none) hwf
  have hwf' : C'.WellFormed := hs.1
  have hcc' : C'.ConstClean := hs.2.2.1
  have hc' : C'.Computes f := fun x => by
    have h1 := hs.2.2.2.1 x
    dsimp only [C', simplifyConstFold] at h1 ⊢
    rw [h1]
    exact hc x
  have hec' : C'.energy ≤ C.energy := C'.energy_le_of_forall fun x => hs.2.2.2.2.2.1 x
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => a i = true ∧ f (flipBit a i) ≠ f a
  have hS_def : psensAt f a = S.card := rfl
  rcases hcc' with ⟨b, hgs, hout⟩ | hcf
  · change C'.gates = [.const b] at hgs; change C'.out = n at hout
    have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
      have hne := (Finset.mem_filter.mp hi).2.2
      have hconst0 : ∀ y : Assignment n, C'.evalWire y C'.out = b := fun y => by
        rw [hout]
        change C'.evalWire y (n + 0) = b
        exact C'.evalWire_const y (by simp [hgs]) (by simp [hgs])
      rw [← hc' (flipBit a i), ← hc' a] at hne; dsimp only [StdCircuit.eval] at hne
      rw [hconst0 (flipBit a i), hconst0 a] at hne
      exact hne rfl
    rw [hS_def, hS0, Finset.card_empty]; omega
  · by_cases hcout : C'.out < n
    · have hS_sub : S ⊆ {⟨C'.out, hcout⟩} := by
        intro i hi; rw [Finset.mem_singleton]; by_contra hne
        have hfa := (Finset.mem_filter.mp hi).2.2
        rw [← hc' (flipBit a i), ← hc' a] at hfa; dsimp only [StdCircuit.eval] at hfa
        rw [C'.evalWire_input _ hcout, C'.evalWire_input _ hcout] at hfa
        have hne' : (⟨C'.out, hcout⟩ : Fin n) ≠ i := fun h => hne h.symm
        simp [flipBit, hne'] at hfa
      have hcard := Finset.card_le_card hS_sub; rw [Finset.card_singleton] at hcard; rw [hS_def]; omega
    · classical
      have hinner_of_nc : ∀ j : Fin C'.gates.length, C'.gates[j].isInnerGate = true := fun j => by
        have hnc : C'.gates[j.val].isConst = false := hcf _ (List.getElem_mem j.isLt)
        change C'.gates[j.val].isInnerGate = true
        cases hg : C'.gates[j.val] with
        | const _ => rw [hg] at hnc; cases hnc
        | not _ | and _ _ | or _ _ => rfl
      let S_act : Finset (Fin n) := S.filter fun i : Fin n =>
        ∃ j : Fin C'.gates.length, C'.gates[j].isNot = false ∧
          C'.evalWire a (n + j.val) = true ∧ i.val ∈ C'.gates[j].inputFinset
      let S_not : Finset (Fin n) := S \ S_act
      have hsplit : S.card = S_not.card + S_act.card := by
        have := Finset.card_sdiff_add_card_inter S S_act
        rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at this
        change S_not.card + S_act.card = S.card at this; exact this.symm
      have hnot_gate : ∀ i ∈ S_not, ∃ j : Fin C'.gates.length, C'.gates[j] = .not i.val := by
        intro i hi; rcases Finset.mem_sdiff.mp hi with ⟨hiS, hiAct⟩
        by_contra hno; push Not at hno
        have hai : a i = true := (Finset.mem_filter.mp hiS).2.1
        have heq_wire : ∀ w < n + C'.gates.length, w ≠ i.val →
            C'.evalWire (flipBit a i) w = C'.evalWire a w := by
          intro w
          induction w using Nat.strong_induction_on with
          | h w ih =>
              intro hw hwi
              by_cases hwn : w < n
              · rw [C'.evalWire_input _ hwn, C'.evalWire_input _ hwn]
                have hne_fin : (⟨w, hwn⟩ : Fin n) ≠ i := fun h => hwi (congrArg Fin.val h)
                simp [flipBit, hne_fin]
              · have hj_lt : w - n < C'.gates.length := by omega
                have hw_eq : w = n + (w - n) := by omega
                rw [hw_eq]; have hbw := hwf'.2 ⟨w - n, hj_lt⟩
                change C'.gates[w - n].inputsLt (n + (w - n)) = true at hbw
                cases hg : C'.gates[w - n] with
                | const b => rw [C'.evalWire_const _ hj_lt hg, C'.evalWire_const _ hj_lt hg]
                | not s =>
                    rw [hg] at hbw; simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
                    have hsi : s ≠ i.val := fun h => hno ⟨w - n, hj_lt⟩ (h ▸ hg)
                    rw [C'.evalWire_not hwf' _ hj_lt hg, C'.evalWire_not hwf' _ hj_lt hg,
                      ih s (by omega) (by omega) hsi]
                | and l r =>
                    rw [hg] at hbw; simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
                    rw [C'.evalWire_and hwf' _ hj_lt hg, C'.evalWire_and hwf' _ hj_lt hg]
                    by_cases hact_j : C'.evalWire a (n + (w - n)) = true
                    · have hli : l ≠ i.val := fun h => hiAct (Finset.mem_filter.mpr
                        ⟨hiS, ⟨⟨w - n, hj_lt⟩, by simp [hg, StdGateOp.isNot], hact_j,
                          by simp [hg, StdGateOp.inputFinset, h]⟩⟩)
                      have hri : r ≠ i.val := fun h => hiAct (Finset.mem_filter.mpr
                        ⟨hiS, ⟨⟨w - n, hj_lt⟩, by simp [hg, StdGateOp.isNot], hact_j,
                          by simp [hg, StdGateOp.inputFinset, h]⟩⟩)
                      rw [ih l (by omega) (by omega) hli, ih r (by omega) (by omega) hri]
                    · have hfa : C'.evalWire a (n + (w - n)) = false := Bool.eq_false_iff.mpr hact_j
                      rw [C'.evalWire_and hwf' _ hj_lt hg] at hfa
                      rcases Bool.and_eq_false_iff.mp hfa with hl0 | hr0
                      · have hli : l ≠ i.val := fun hl_eq => by
                          have : C'.evalWire a l = true := by
                            rw [hl_eq, C'.evalWire_input a i.isLt]; exact hai
                          rw [this] at hl0; cases hl0
                        rw [ih l (by omega) (by omega) hli, hl0, Bool.false_and, Bool.false_and]
                      · have hri : r ≠ i.val := fun hr_eq => by
                          have : C'.evalWire a r = true := by
                            rw [hr_eq, C'.evalWire_input a i.isLt]; exact hai
                          rw [this] at hr0; cases hr0
                        rw [ih r (by omega) (by omega) hri, hr0, Bool.and_false, Bool.and_false]
                | or l r =>
                    rw [hg] at hbw; simp only [StdGateOp.inputsLt, decide_eq_true_eq] at hbw
                    rw [C'.evalWire_or hwf' _ hj_lt hg, C'.evalWire_or hwf' _ hj_lt hg]
                    have hli : l ≠ i.val := fun hl_eq => hiAct (Finset.mem_filter.mpr
                      ⟨hiS, ⟨⟨w - n, hj_lt⟩, by simp [hg, StdGateOp.isNot],
                        by rw [C'.evalWire_or hwf' _ hj_lt hg, hl_eq, C'.evalWire_input a i.isLt, hai,
                          Bool.true_or], by simp [hg, StdGateOp.inputFinset, hl_eq]⟩⟩)
                    have hri : r ≠ i.val := fun hr_eq => hiAct (Finset.mem_filter.mpr
                      ⟨hiS, ⟨⟨w - n, hj_lt⟩, by simp [hg, StdGateOp.isNot],
                        by rw [C'.evalWire_or hwf' _ hj_lt hg, hr_eq, C'.evalWire_input a i.isLt, hai,
                          Bool.or_true], by simp [hg, StdGateOp.inputFinset, hr_eq]⟩⟩)
                    rw [ih l (by omega) (by omega) hli, ih r (by omega) (by omega) hri]
        have hneq := (Finset.mem_filter.mp hiS).2.2
        rw [← hc' (flipBit a i), ← hc' a] at hneq
        exact absurd (heq_wire C'.out hwf'.1 (by omega)) hneq
      let a' : Assignment n := fun k => if k ∈ S_not then false else a k
      let U : Finset (Fin C'.gates.length) := Finset.univ.filter fun j : Fin C'.gates.length =>
        C'.gates[j].isNot = false ∧ C'.evalWire a (n + j.val) = true ∧ C'.evalWire a' (n + j.val) = true
      let W : Finset (Fin C'.gates.length) := Finset.univ.filter fun j : Fin C'.gates.length =>
        C'.gates[j].isNot = false ∧ C'.evalWire a (n + j.val) = true ∧ C'.evalWire a' (n + j.val) = false
      let G_not : Finset (Fin C'.gates.length) := Finset.univ.filter fun j : Fin C'.gates.length =>
        C'.gates[j].isNot = true ∧ C'.evalWire a' (n + j.val) = true
      have hSnot_le : S_not.card ≤ G_not.card := by
        let pick : Fin n → Fin C'.gates.length := fun i =>
          if hi : i ∈ S_not then Classical.choose (hnot_gate i hi) else ⟨0, by have := hwf'.1; omega⟩
        refine Finset.card_le_card_of_injOn pick ?_ ?_
        · intro i hi; have hi' : i ∈ S_not := hi
          have hpg : C'.gates[pick i] = .not i.val := by
            simp only [pick, hi', ↓reduceDIte]; exact Classical.choose_spec (hnot_gate i hi')
          simp only [Finset.mem_coe, G_not, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by rw [hpg]; rfl, ?_⟩
          rw [C'.evalWire_not hwf' a' (pick i).isLt hpg, C'.evalWire_input a' i.isLt]; simp [a', hi']
        · intro i₁ hi₁ i₂ hi₂ heq; have hi1 : i₁ ∈ S_not := hi₁; have hi2 : i₂ ∈ S_not := hi₂
          have h1 : C'.gates[pick i₁] = .not i₁.val := by
            simp only [pick, hi1, ↓reduceDIte]; exact Classical.choose_spec (hnot_gate i₁ hi1)
          have h2 : C'.gates[pick i₂] = .not i₂.val := by
            simp only [pick, hi2, ↓reduceDIte]; exact Classical.choose_spec (hnot_gate i₂ hi2)
          have h12 : C'.gates[pick i₁] = C'.gates[pick i₂] := congrArg (fun j => C'.gates[j]) heq
          rw [h12, h2] at h1; injection h1 with hval; exact Fin.ext hval.symm
      have ha'_lb : G_not.card + U.card ≤ C'.energyOn a' := by
        have hdisj : Disjoint G_not U := Finset.disjoint_left.mpr fun j h1 h2 => by
          have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; simp_all
        rw [← Finset.card_union_of_disjoint hdisj, C'.energyOn_eq_card]
        refine Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinner_of_nc j, ?_⟩
        rcases Finset.mem_union.mp hj with hG | hU
        · exact (Finset.mem_filter.mp hG).2.2
        · exact (Finset.mem_filter.mp hU).2.2.2
      have ha_lb : U.card + W.card ≤ C'.energyOn a := by
        have hdisj : Disjoint U W := Finset.disjoint_left.mpr fun j h1 h2 => by
          have := (Finset.mem_filter.mp h1).2.2.2; have := (Finset.mem_filter.mp h2).2.2.2; simp_all
        rw [← Finset.card_union_of_disjoint hdisj, C'.energyOn_eq_card]
        refine Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinner_of_nc j, ?_⟩
        rcases Finset.mem_union.mp hj with hU | hW
        · exact (Finset.mem_filter.mp hU).2.2.1
        · exact (Finset.mem_filter.mp hW).2.2.1
      have hSact_sub : S_act.image Fin.val ⊆ (U.biUnion fun j => C'.gates[j].inputFinset) ∪
          (W.biUnion fun j => C'.gates[j].inputFinset.filter fun u =>
            u < n ∧ ∀ k : Fin n, u = k.val → k ∈ S_act) := by
        intro u hu; rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
        rcases Finset.mem_filter.mp hi with ⟨hiS, j, hj_not, hj_val, hi_mem⟩
        by_cases hj_a' : C'.evalWire a' (n + j.val) = true
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hj_not, hj_val, hj_a'⟩, hi_mem⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hj_not, hj_val, Bool.eq_false_iff.mpr hj_a'⟩,
            Finset.mem_filter.mpr ⟨hi_mem, i.isLt, fun k hk =>
              by have : k = i := Fin.ext hk.symm; subst this; exact hi⟩⟩)
      have hW_cap : ∀ j ∈ W, (C'.gates[j].inputFinset.filter fun u =>
          u < n ∧ ∀ k : Fin n, u = k.val → k ∈ S_act).card ≤ 1 := by
        intro j hj; rcases Finset.mem_filter.mp hj with ⟨_, hnot, ha_j, ha'_j⟩
        have hdrop : ∃ u ∈ C'.gates[j].inputFinset, C'.evalWire a u = true ∧ C'.evalWire a' u = false := by
          cases hg : C'.gates[j] <;> rw [hg] at hnot
          · rw [C'.evalWire_const a j.isLt hg] at ha_j; rw [C'.evalWire_const a' j.isLt hg] at ha'_j
            rw [ha_j] at ha'_j; cases ha'_j
          · simp [StdGateOp.isNot] at hnot
          · rw [C'.evalWire_and hwf' a j.isLt hg] at ha_j
            rw [C'.evalWire_and hwf' a' j.isLt hg] at ha'_j
            rcases Bool.and_eq_true_iff.mp ha_j with ⟨hl1, hr1⟩
            rcases Bool.and_eq_false_iff.mp ha'_j with hl0 | hr0
            · exact ⟨_, by simp [StdGateOp.inputFinset], hl1, hl0⟩
            · exact ⟨_, by simp [StdGateOp.inputFinset], hr1, hr0⟩
          · rw [C'.evalWire_or hwf' a j.isLt hg] at ha_j
            rw [C'.evalWire_or hwf' a' j.isLt hg] at ha'_j
            rcases Bool.or_eq_true_iff.mp ha_j with hl1 | hr1
            · obtain ⟨hl0, _⟩ := Bool.or_eq_false_iff.mp ha'_j
              exact ⟨_, by simp [StdGateOp.inputFinset], hl1, hl0⟩
            · obtain ⟨_, hr0⟩ := Bool.or_eq_false_iff.mp ha'_j
              exact ⟨_, by simp [StdGateOp.inputFinset], hr1, hr0⟩
        rcases hdrop with ⟨u₀, hu0_mem, _, hu0_false⟩
        have hu0_not_act : ¬ (u₀ < n ∧ ∀ k : Fin n, u₀ = k.val → k ∈ S_act) := by
          rintro ⟨hu0_lt, hact⟩; have hk_act := hact ⟨u₀, hu0_lt⟩ rfl
          have hka := (Finset.mem_filter.mp (Finset.mem_filter.mp hk_act).1).2.1
          have hk_notsnot : ⟨u₀, hu0_lt⟩ ∉ S_not := fun hm => (Finset.mem_sdiff.mp hm).2 hk_act
          rw [C'.evalWire_input a' hu0_lt] at hu0_false
          simp only [a', hk_notsnot, ↓reduceIte, hka] at hu0_false; cases hu0_false
        have hsub_erase : (C'.gates[j].inputFinset.filter fun u =>
              u < n ∧ ∀ k : Fin n, u = k.val → k ∈ S_act) ⊆ C'.gates[j].inputFinset.erase u₀ :=
          fun u hu => Finset.mem_erase.mpr
            ⟨fun h => hu0_not_act (h ▸ (Finset.mem_filter.mp hu).2), (Finset.mem_filter.mp hu).1⟩
        have hcard_in := card_inputFinset_le_two C'.gates[j]
        have hcard_er : (C'.gates[j].inputFinset.erase u₀).card ≤ 1 := by
          rw [Finset.card_erase_of_mem hu0_mem]; omega
        exact (Finset.card_le_card hsub_erase).trans hcard_er
      have hSact_le : S_act.card ≤ 2 * U.card + W.card := by
        rw [← Finset.card_image_of_injective S_act Fin.val_injective]
        calc (S_act.image Fin.val).card
            ≤ ((U.biUnion fun j => C'.gates[j].inputFinset) ∪
                (W.biUnion fun j => C'.gates[j].inputFinset.filter fun u =>
                  u < n ∧ ∀ k : Fin n, u = k.val → k ∈ S_act)).card := Finset.card_le_card hSact_sub
          _ ≤ (U.biUnion fun j => C'.gates[j].inputFinset).card +
                (W.biUnion fun j => C'.gates[j].inputFinset.filter fun u =>
                  u < n ∧ ∀ k : Fin n, u = k.val → k ∈ S_act).card := Finset.card_union_le _ _
          _ ≤ (∑ j ∈ U, (C'.gates[j].inputFinset).card) +
                (∑ j ∈ W, (C'.gates[j].inputFinset.filter fun u =>
                  u < n ∧ ∀ k : Fin n, u = k.val → k ∈ S_act).card) :=
                Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
          _ ≤ (∑ _j ∈ U, 2) + (∑ _j ∈ W, 1) :=
                Nat.add_le_add (Finset.sum_le_sum fun j _ => card_inputFinset_le_two _) (Finset.sum_le_sum hW_cap)
          _ = 2 * U.card + W.card := by simp [Nat.mul_comm]
      have hsum : S.card ≤ C'.energyOn a' + C'.energyOn a := by rw [hsplit]; omega
      have h2ec : S.card ≤ 2 * C'.energy :=
        hsum.trans ((Nat.add_le_add (C'.energyOn_le_energy a') (C'.energyOn_le_energy a)).trans (by omega))
      rw [hS_def]; omega

/-- **SSWX19 `AND_n` Energy Lower Bound (`andn_energy_lb`):** `(n - 1) / 2 ≤ EC(AND_n)`. -/
theorem andn_energy_lb (n : Nat) : (n - 1) / 2 ≤ energyComplexity (andBool n) := by
  obtain ⟨C, hwf, hc, _⟩ := exists_circuit_energyComplexity (andBool n)
  let a : Assignment n := fun _ => true
  have hps : psensAt (andBool n) a = n := by
    have hsub : (Finset.univ.filter fun i : Fin n =>
        a i = true ∧ andBool n (flipBit a i) ≠ andBool n a) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨rfl, ?_⟩
      have htrue : andBool n a = true := by simp [andBool, a]
      have hfalse : andBool n (flipBit a i) = false := by
        simp only [andBool, decide_eq_false_iff_not, not_forall, Bool.not_eq_true]
        exact ⟨i, by simp [flipBit, a]⟩
      rw [htrue, hfalse]; decide
    dsimp only [psensAt]; rw [hsub, Finset.card_univ, Fintype.card_fin]
  have h1 := inlined_psens_le_two_ec_plus_one hwf hc a; rw [hps] at h1; omega

end PNP.SSWX19BooleanEnergyCore
