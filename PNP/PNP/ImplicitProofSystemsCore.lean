/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ExtendedResEquivEF

/-!
# Implicit Proof Systems `[P, Q]`: Circuits, Local Formats, and Soundness

This module formalizes the core of Jan Krajíček's *implicit proofs*
(*The Journal of Symbolic Logic* 69(2):387–397, 2004, `doi:10.2178/jsl/1082418532`).
An implicit `[P, Q]`-proof of a CNF `τ` describes a possibly exponentially long `P`-proof by
polynomial-size Boolean circuits, together with `Q`-proofs certifying that the described
`P`-proof is locally correct at every one of its exponentially many positions.

## Model

We work with a *layered* presentation of implicit proofs:

* A generated `P`-proof has `L + 1` layers `0, …, L`, each with `2 ^ k` positions indexed by
  bit-vectors `p : Fin k → Bool`; it therefore has `(L + 1) * 2 ^ k` lines.
* Layer `t` is described by an and-inverter circuit `gens t` (`Gen`) that maps a position `p` to
  the line at `(t, p)` (a bit-vector of the format's width) and to two *pointers* into layer
  `t + 1`, naming the premises used at `(t, p)`.
* Layer `L` must consist of axiom lines, layer `0` must consist of final (contradictory) lines,
  and every line of a layer `t < L` must be an axiom line or follow from its two premises.
* For every layer `t`, the statement "the generated line at `(t, p)` is locally correct for every
  `p`" is compiled (`layerCircuit`) into one and-inverter circuit with `k` inputs, and then into a
  CNF `layerCert` via the Tseitin encoding together with the unit clause negating the output.
  The implicit proof contains one `Q`-refutation of each `layerCert P τ … t`.

Krajíček's original definition lets the circuit index the steps of the generated proof linearly
by `i < 2 ^ k` with arbitrary back-pointers `j < i`, and certifies all local checks by a single
`Q`-proof. The layered form fixes the depth to `L + 1` (polynomial in the proof size) and uses
one certificate per layer, which replaces the arithmetic comparisons `j < i` by the syntactic
layer discipline. All theorems below are stated and proved for this layered form.

## Main Results

1. **Circuit layer (`Wire`, `evalGates`, `BForm`, `compile`, `Gen.instGates`):** and-inverter circuits
   with constant folding, exact evaluation lemmas for formula compilation (`compile_spec`) and
   for instantiating a generator on arbitrary input wires (`Gen.inst_eval`).
2. **Tseitin certificates (`tseitinCNF`, `certCNF`):** `certCNF_sat_of_false` shows that an input
   on which the circuit outputs `false` yields a satisfying assignment, hence a `Q`-refutation of
   `certCNF` certifies that the circuit outputs `true` on all `2 ^ k` inputs
   (`certCNF_unsat_imp_true`).
3. **Locally checkable formats (`LocalFormat`) and implicit proofs (`ImplicitProof`):**
   unconditional soundness `implicitProof_sound` for every format `P` and every sound
   `CNFProofSystem` `Q`, by unfolding the `(L + 1) * 2 ^ k` generated lines layer by layer
   (`LayeredDeriv.holds`, `LayeredDeriv.sound`), and the packaged system
   `implicitSystem P Q shape`.
4. **Resolution format (`resFormat`):** lines are clauses encoded by `2 * n` occurrence bits; the
   rule check is resolution on an existentially chosen pivot with exact resolvent.
5. **Monotonicity (`implicit_mono_cert`, `implicit_tree_le_dag`):** `[P, Q₁] ≤_p [P, Q₂]` whenever
   `Q₂` `p`-simulates `Q₁`, and tree-shaped implicit proofs embed into DAG-shaped ones.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.ImplicitProofs

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.ExtendedResAndPR

/-! ## Section 1: And-Inverter Circuits with Constants -/

/-- A circuit wire: a Boolean constant or a (possibly negated) reference to wire `i`
(`pol = true` reads the wire, `pol = false` reads its negation). -/
inductive Wire where
  | const (b : Bool)
  | var (i : Nat) (pol : Bool)
  deriving DecidableEq, Repr

/-- Negation of a wire (flips constants and polarities; costs no gate). -/
def Wire.neg : Wire → Wire
  | .const b => .const (!b)
  | .var i p => .var i (!p)

/-- Value of a wire given the list `ws` of wire values computed so far; references beyond the
end of `ws` read `false`. -/
def Wire.eval (ws : List Bool) : Wire → Bool
  | .const b => b
  | .var i p => ws.getD i false == p

/-- A wire is bounded by `m` if it is a constant or references a wire below `m`. -/
def Wire.Bounded (m : Nat) : Wire → Prop
  | .const _ => True
  | .var i _ => i < m

/-- Negation flips the value of a wire. -/
@[simp] theorem Wire.eval_neg (ws : List Bool) (w : Wire) : w.neg.eval ws = !(w.eval ws) := by
  cases w with
  | const b => rfl
  | var i p =>
      simp only [Wire.neg, Wire.eval]
      cases ws.getD i false <;> cases p <;> rfl

/-- Negation is an involution. -/
@[simp] theorem Wire.neg_neg (w : Wire) : w.neg.neg = w := by
  cases w <;> simp [Wire.neg]

/-- Negation preserves boundedness. -/
theorem Wire.bounded_neg {m : Nat} {w : Wire} (h : w.Bounded m) : w.neg.Bounded m := by
  cases w <;> exact h

/-- Boundedness is monotone in the bound. -/
theorem Wire.Bounded.mono {m m' : Nat} {w : Wire} (h : w.Bounded m) (hm : m ≤ m') :
    w.Bounded m' := by
  cases w with
  | const _ => trivial
  | var i _ => exact Nat.lt_of_lt_of_le h hm

/-- An and-gate with two input wires. -/
abbrev Gate := Wire × Wire

/-- Sequentially evaluate gates, appending each gate's value to the wire list. -/
def evalGates : List Bool → List Gate → List Bool
  | ws, [] => ws
  | ws, g :: gs => evalGates (ws ++ [g.1.eval ws && g.2.eval ws]) gs

/-- Gate evaluation appends exactly one value per gate. -/
@[simp] theorem evalGates_length : ∀ (ws : List Bool) (gs : List Gate),
    (evalGates ws gs).length = ws.length + gs.length
  | ws, [] => by simp [evalGates]
  | ws, g :: gs => by
      rw [evalGates, evalGates_length]; simp only [List.length_append, List.length_cons,
        List.length_singleton, List.length_nil]; omega

/-- Gate evaluation over a concatenation of gate lists. -/
theorem evalGates_append : ∀ (ws : List Bool) (gs₁ gs₂ : List Gate),
    evalGates ws (gs₁ ++ gs₂) = evalGates (evalGates ws gs₁) gs₂
  | ws, [], gs₂ => rfl
  | ws, g :: gs₁, gs₂ => by
      rw [List.cons_append, evalGates, evalGates, evalGates_append]

/-- `getD` on a list extended at the end agrees with the original below its length. -/
theorem getD_append_lt {ws ext : List Bool} {i : Nat} (h : i < ws.length) :
    (ws ++ ext).getD i false = ws.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- Gate evaluation never changes already-computed wire values. -/
theorem evalGates_getD_lt : ∀ (ws : List Bool) (gs : List Gate) {i : Nat},
    i < ws.length → (evalGates ws gs).getD i false = ws.getD i false
  | ws, [], _, _ => rfl
  | ws, g :: gs, i, h => by
      rw [evalGates, evalGates_getD_lt _ gs (by simp only [List.length_append]; omega)]
      exact getD_append_lt h

/-- Bounded wires evaluate identically after more gates are evaluated. -/
theorem Wire.eval_evalGates {ws : List Bool} {w : Wire} (h : w.Bounded ws.length)
    (gs : List Gate) : w.eval (evalGates ws gs) = w.eval ws := by
  cases w with
  | const b => rfl
  | var i p => simp only [Wire.eval, evalGates_getD_lt ws gs h]

/-- Bounded wires evaluate identically on extended lists. -/
theorem Wire.eval_append {ws ext : List Bool} {w : Wire} (h : w.Bounded ws.length) :
    w.eval (ws ++ ext) = w.eval ws := by
  cases w with
  | const b => rfl
  | var i p => simp only [Wire.eval, getD_append_lt h]

/-- The value of the gate at position `ws.length` after evaluating `g :: gs`. -/
theorem evalGates_getD_self (ws : List Bool) (g : Gate) (gs : List Gate) :
    (evalGates ws (g :: gs)).getD ws.length false = (g.1.eval ws && g.2.eval ws) := by
  have hlt : ws.length < (ws ++ [g.1.eval ws && g.2.eval ws]).length := by simp
  rw [evalGates, evalGates_getD_lt _ gs hlt]
  simp

/-! ## Section 2: Tseitin Encoding and Certificate CNFs -/

/-- Clamp a wire read by the gate at position `pos`: a reference at or beyond `pos` reads the
default value `false` during evaluation, so it is replaced by the constant it evaluates to. -/
def Wire.clamp (pos : Nat) : Wire → Wire
  | .const b => .const b
  | .var i p => if i < pos then .var i p else .const (!p)

/-- Clamping is invisible to evaluation: evaluating the clamped wire on any extension `full` of
the prefix `ws` (of length `pos`) agrees with evaluating the original wire on `ws`. -/
theorem Wire.eval_clamp {ws full : List Bool} (hpre : ∀ i < ws.length, full.getD i false =
    ws.getD i false) (w : Wire) : (w.clamp ws.length).eval full = w.eval ws := by
  cases w with
  | const b => rfl
  | var i p =>
      by_cases hi : i < ws.length
      · simp only [Wire.clamp, hi, ↓reduceIte, Wire.eval, hpre i hi]
      · have hd : ws.getD i false = false := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
            Option.getD_none]
        simp only [Wire.clamp, hi, ↓reduceIte, Wire.eval, hd]
        cases p <;> rfl

/-- The assignment over `N` variables reading wire values from `full`. -/
def toAssign (N : Nat) (full : List Bool) : Assignment N :=
  fun v => full.getD v.val false

/-- Clause over `N` variables for a disjunction of wires: `none` when the disjunction is trivially
true (it contains the constant `true`) or references a wire outside the `N` variables. -/
def wiresClause (N : Nat) : List Wire → Option (Clause N)
  | [] => some []
  | .const true :: _ => none
  | .const false :: ws => wiresClause N ws
  | .var i p :: ws =>
      if h : i < N then (wiresClause N ws).map (fun c => ⟨⟨i, h⟩, p⟩ :: c) else none

/-- Semantics of `wiresClause`: the clause is true exactly when some wire is true. -/
theorem wiresClause_eval {N : Nat} (full : List Bool) :
    ∀ (ws : List Wire) {c : Clause N}, wiresClause N ws = some c →
      c.eval (toAssign N full) = ws.any (Wire.eval full)
  | [], c, h => by
      simp only [wiresClause, Option.some.injEq] at h; subst h; rfl
  | .const true :: _, c, h => by simp [wiresClause] at h
  | .const false :: ws, c, h => by
      simp only [wiresClause] at h
      rw [wiresClause_eval full ws h]; simp [Wire.eval]
  | .var i p :: ws, c, h => by
      simp only [wiresClause] at h
      by_cases hi : i < N
      · simp only [hi, ↓reduceDIte] at h
        obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h
        rw [Clause.eval_cons, wiresClause_eval full ws hc', List.any_cons]
        rfl
      · simp only [hi, ↓reduceDIte] at h; cases h

/-- A CNF built by `filterMap id` is true when every present clause is true. -/
theorem eval_filterMap_id {N : Nat} (a : Assignment N) :
    ∀ (os : List (Option (Clause N))), (∀ c, some c ∈ os → c.eval a = true) →
      CNF.eval (os.filterMap id) a = true
  | [], _ => rfl
  | none :: os, h => by
      simp only [List.filterMap_cons, id]
      exact eval_filterMap_id a os (fun c hc => h c (List.mem_cons_of_mem _ hc))
  | some c :: os, h => by
      simp only [List.filterMap_cons, id, CNF.eval, List.all_cons, Bool.and_eq_true]
      exact ⟨h c List.mem_cons_self, eval_filterMap_id a os
        (fun c hc => h c (List.mem_cons_of_mem _ hc))⟩

/-- The three Tseitin clauses `(¬z ∨ a)`, `(¬z ∨ b)`, `(z ∨ ¬a ∨ ¬b)` of the and-gate `g` at
position `pos`, with inputs clamped at `pos` and trivially true clauses dropped. -/
def gateCNF (N pos : Nat) (g : Gate) : CNF N :=
  [ wiresClause N [(Wire.var pos true).neg, g.1.clamp pos]
  , wiresClause N [(Wire.var pos true).neg, g.2.clamp pos]
  , wiresClause N [Wire.var pos true, (g.1.clamp pos).neg, (g.2.clamp pos).neg] ].filterMap id

/-- Tseitin clauses of a gate list whose first gate sits at position `pos`. -/
def tseitinCNF (N : Nat) : Nat → List Gate → CNF N
  | _, [] => []
  | pos, g :: gs => gateCNF N pos g ++ tseitinCNF N (pos + 1) gs

/-- `CNF.eval` distributes over concatenation. -/
theorem cnf_eval_append {N : Nat} (F G : CNF N) (a : Assignment N) :
    CNF.eval (F ++ G) a = (CNF.eval F a && CNF.eval G a) := by
  simp only [CNF.eval, List.all_append]

/-- **Tseitin satisfaction:** the wire values `evalGates ws gs` satisfy every Tseitin clause of
`gs` (placed at positions `ws.length, ws.length + 1, …`). -/
theorem tseitinCNF_eval {N : Nat} : ∀ (ws : List Bool) (gs : List Gate),
    CNF.eval (tseitinCNF N ws.length gs) (toAssign N (evalGates ws gs)) = true
  | ws, [] => rfl
  | ws, g :: gs => by
      have hrest := tseitinCNF_eval (N := N) (ws ++ [g.1.eval ws && g.2.eval ws]) gs
      simp only [List.length_append, List.length_singleton] at hrest
      rw [tseitinCNF, cnf_eval_append, Bool.and_eq_true]
      refine ⟨?_, by simpa only [evalGates] using hrest⟩
      have hself := evalGates_getD_self ws g gs
      have hpre : ∀ i < ws.length, (evalGates ws (g :: gs)).getD i false = ws.getD i false :=
        fun i hi => evalGates_getD_lt ws (g :: gs) hi
      set full := evalGates ws (g :: gs)
      have hz : (Wire.var ws.length true).eval full = (g.1.eval ws && g.2.eval ws) := by
        show (full.getD ws.length false == true) = _
        rw [hself]; simp
      have h1 := Wire.eval_clamp hpre g.1
      have h2 := Wire.eval_clamp hpre g.2
      apply eval_filterMap_id
      intro c hc
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with hc | hc | hc
      · rw [wiresClause_eval full _ hc.symm]
        simp only [List.any_cons, List.any_nil, Bool.or_false, Wire.eval_neg, hz, h1]
        cases g.1.eval ws <;> cases g.2.eval ws <;> rfl
      · rw [wiresClause_eval full _ hc.symm]
        simp only [List.any_cons, List.any_nil, Bool.or_false, Wire.eval_neg, hz, h2]
        cases g.1.eval ws <;> cases g.2.eval ws <;> rfl
      · rw [wiresClause_eval full _ hc.symm]
        simp only [List.any_cons, List.any_nil, Bool.or_false, Wire.eval_neg, hz, h1, h2]
        cases g.1.eval ws <;> cases g.2.eval ws <;> rfl

/-- The certificate CNF of a circuit with `k` inputs, gates `gs` and output wire `out`: the
Tseitin clauses of `gs` together with the clause asserting that `out` is false. It is a CNF over
the `k + gs.length` wire variables. -/
def certCNF (k : Nat) (gs : List Gate) (out : Wire) : CNF (k + gs.length) :=
  tseitinCNF (k + gs.length) k gs ++ (wiresClause (k + gs.length) [out.neg]).toList

/-- **A falsifying input satisfies the certificate CNF:** if the circuit outputs `false` on the
input `ws` (of length `k`), the wire values satisfy `certCNF k gs out`. -/
theorem certCNF_sat_of_false {k : Nat} {gs : List Gate} {out : Wire} {ws : List Bool}
    (hk : ws.length = k) (hout : out.eval (evalGates ws gs) = false) :
    CNF.eval (certCNF k gs out) (toAssign (k + gs.length) (evalGates ws gs)) = true := by
  subst hk
  rw [certCNF, cnf_eval_append, tseitinCNF_eval, Bool.true_and]
  cases hc : wiresClause (ws.length + gs.length) [out.neg] with
  | none => rfl
  | some c =>
      simp only [Option.toList, CNF.eval, List.all_cons, List.all_nil, Bool.and_true]
      rw [wiresClause_eval _ _ hc]
      simp [Wire.eval_neg, hout]

/-- **Certificates certify universal truth:** if `certCNF k gs out` is unsatisfiable, the circuit
outputs `true` on every input of length `k`. -/
theorem certCNF_unsat_imp_true {k : Nat} {gs : List Gate} {out : Wire}
    (h : (certCNF k gs out).Unsatisfiable) :
    ∀ ws : List Bool, ws.length = k → out.eval (evalGates ws gs) = true := by
  intro ws hk
  cases hout : out.eval (evalGates ws gs) with
  | true => rfl
  | false =>
      have := h (toAssign (k + gs.length) (evalGates ws gs))
      rw [certCNF_sat_of_false hk hout] at this
      cases this

/-! ## Section 3: Check Formulas and Their Compilation with Constant Folding -/

/-- Check formulas over `m` leaves (bits of the lines being checked), with negation, conjunction
and equivalence. -/
inductive BForm (m : Nat) where
  | leaf (i : Fin m)
  | const (b : Bool)
  | neg (a : BForm m)
  | and (a b : BForm m)
  | iff (a b : BForm m)
  deriving Repr

/-- Evaluation of a check formula under a leaf assignment. -/
def BForm.eval {m : Nat} (σ : Fin m → Bool) : BForm m → Bool
  | .leaf i => σ i
  | .const b => b
  | .neg a => !(a.eval σ)
  | .and a b => a.eval σ && b.eval σ
  | .iff a b => a.eval σ == b.eval σ

/-- Number of nodes of a check formula. -/
def BForm.size {m : Nat} : BForm m → Nat
  | .leaf _ => 1
  | .const _ => 1
  | .neg a => a.size + 1
  | .and a b => a.size + b.size + 1
  | .iff a b => a.size + b.size + 1

/-- Rename the leaves of a check formula. -/
def BForm.mapLeaves {m m' : Nat} (f : Fin m → Fin m') : BForm m → BForm m'
  | .leaf i => .leaf (f i)
  | .const b => .const b
  | .neg a => .neg (a.mapLeaves f)
  | .and a b => .and (a.mapLeaves f) (b.mapLeaves f)
  | .iff a b => .iff (a.mapLeaves f) (b.mapLeaves f)

/-- Evaluation commutes with leaf renaming. -/
theorem BForm.eval_mapLeaves {m m' : Nat} (f : Fin m → Fin m') (σ : Fin m' → Bool) :
    ∀ e : BForm m, (e.mapLeaves f).eval σ = e.eval (σ ∘ f)
  | .leaf _ => rfl
  | .const _ => rfl
  | .neg a => by simp only [BForm.mapLeaves, BForm.eval, BForm.eval_mapLeaves f σ a]
  | .and a b => by
      simp only [BForm.mapLeaves, BForm.eval, BForm.eval_mapLeaves f σ a, BForm.eval_mapLeaves f σ b]
  | .iff a b => by
      simp only [BForm.mapLeaves, BForm.eval, BForm.eval_mapLeaves f σ a, BForm.eval_mapLeaves f σ b]

/-- Leaf renaming preserves size. -/
theorem BForm.size_mapLeaves {m m' : Nat} (f : Fin m → Fin m') :
    ∀ e : BForm m, (e.mapLeaves f).size = e.size
  | .leaf _ => rfl
  | .const _ => rfl
  | .neg a => by simp only [BForm.mapLeaves, BForm.size, BForm.size_mapLeaves f a]
  | .and a b => by
      simp only [BForm.mapLeaves, BForm.size, BForm.size_mapLeaves f a, BForm.size_mapLeaves f b]
  | .iff a b => by
      simp only [BForm.mapLeaves, BForm.size, BForm.size_mapLeaves f a, BForm.size_mapLeaves f b]

/-- Disjunction `a ∨ b := ¬(¬a ∧ ¬b)`. -/
def BForm.or {m : Nat} (a b : BForm m) : BForm m := .neg (.and (.neg a) (.neg b))

/-- Conjunction of a list of formulas (`true` for the empty list). -/
def BForm.andList {m : Nat} : List (BForm m) → BForm m
  | [] => .const true
  | e :: es => .and e (BForm.andList es)

/-- Disjunction of a list of formulas (`false` for the empty list). -/
def BForm.orList {m : Nat} (es : List (BForm m)) : BForm m :=
  .neg (BForm.andList (es.map BForm.neg))

/-- Semantics of disjunction. -/
@[simp] theorem BForm.eval_or {m : Nat} (σ : Fin m → Bool) (a b : BForm m) :
    (BForm.or a b).eval σ = (a.eval σ || b.eval σ) := by
  simp only [BForm.or, BForm.eval]; cases a.eval σ <;> cases b.eval σ <;> rfl

/-- `andList` is true iff every member is true. -/
theorem BForm.eval_andList {m : Nat} (σ : Fin m → Bool) :
    ∀ es : List (BForm m), (BForm.andList es).eval σ = es.all (BForm.eval σ)
  | [] => rfl
  | e :: es => by simp only [BForm.andList, BForm.eval, BForm.eval_andList σ es, List.all_cons]

/-- `orList` is true iff some member is true. -/
theorem BForm.eval_orList {m : Nat} (σ : Fin m → Bool) (es : List (BForm m)) :
    (BForm.orList es).eval σ = es.any (BForm.eval σ) := by
  simp only [BForm.orList, BForm.eval, BForm.eval_andList, List.all_map]
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [List.all_cons, List.any_cons, Function.comp, BForm.eval, Bool.not_and,
        Bool.not_not] at ih ⊢
      rw [ih]

/-- Size of `andList`. -/
theorem BForm.size_andList {m : Nat} :
    ∀ es : List (BForm m), (BForm.andList es).size = (es.map BForm.size).sum + es.length + 1
  | [] => rfl
  | e :: es => by
      simp only [BForm.andList, BForm.size, BForm.size_andList es, List.map_cons, List.sum_cons,
        List.length_cons]; omega

/-- And-gate with constant folding and idempotence: returns the emitted gates and the output. -/
def andW (next : Nat) (a b : Wire) : List Gate × Wire :=
  if a = .const false ∨ b = .const false then ([], .const false)
  else if a = .const true then ([], b)
  else if b = .const true then ([], a)
  else if a = b then ([], a)
  else ([(a, b)], .var next true)

/-- Equivalence with constant folding (three and-gates in the general case). -/
def iffW (next : Nat) (a b : Wire) : List Gate × Wire :=
  if a = .const true then ([], b)
  else if a = .const false then ([], b.neg)
  else if b = .const true then ([], a)
  else if b = .const false then ([], a.neg)
  else if a = b then ([], .const true)
  else if a = b.neg then ([], .const false)
  else ([(a, b.neg), (a.neg, b), (.var next false, .var (next + 1) false)], .var (next + 2) true)

/-- `andW` emits at most one gate. -/
theorem andW_length (next : Nat) (a b : Wire) : (andW next a b).1.length ≤ 1 := by
  unfold andW; split_ifs <;> simp

/-- `iffW` emits at most three gates. -/
theorem iffW_length (next : Nat) (a b : Wire) : (iffW next a b).1.length ≤ 3 := by
  unfold iffW; split_ifs <;> simp

/-- Constants evaluate to themselves. -/
@[simp] theorem Wire.eval_const (ws : List Bool) (b : Bool) : (Wire.const b).eval ws = b := rfl

/-- Reading the wire at position `ws.length + t` of an extended list. -/
theorem Wire.eval_var_len_add (ws L : List Bool) (t : Nat) (p : Bool) :
    (Wire.var (ws.length + t) p).eval (ws ++ L) = (L.getD t false == p) := by
  simp only [Wire.eval, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Reading the wire at position `ws.length` of an extended list. -/
theorem Wire.eval_var_len (ws L : List Bool) (p : Bool) :
    (Wire.var ws.length p).eval (ws ++ L) = (L.getD 0 false == p) := by
  simpa using Wire.eval_var_len_add ws L 0 p

/-- Exact semantics and boundedness of `andW`. -/
theorem andW_spec (ws : List Bool) (a b : Wire) (ha : a.Bounded ws.length)
    (hb : b.Bounded ws.length) :
    (andW ws.length a b).2.eval (evalGates ws (andW ws.length a b).1) = (a.eval ws && b.eval ws) ∧
    (andW ws.length a b).2.Bounded (ws.length + (andW ws.length a b).1.length) := by
  unfold andW
  split_ifs with h1 h2 h3 h4
  · rcases h1 with rfl | rfl
    · exact ⟨by simp [evalGates], trivial⟩
    · exact ⟨by simp [evalGates], trivial⟩
  · subst h2; exact ⟨by simp [evalGates], by simpa using hb⟩
  · subst h3; exact ⟨by simp [evalGates], by simpa using ha⟩
  · subst h4; exact ⟨by simp [evalGates], by simpa using ha⟩
  · refine ⟨?_, by simp [Wire.Bounded]⟩
    simp only [evalGates, Wire.eval_var_len]
    simp

/-- Exact semantics and boundedness of `iffW`. -/
theorem iffW_spec (ws : List Bool) (a b : Wire) (ha : a.Bounded ws.length)
    (hb : b.Bounded ws.length) :
    (iffW ws.length a b).2.eval (evalGates ws (iffW ws.length a b).1) = (a.eval ws == b.eval ws) ∧
    (iffW ws.length a b).2.Bounded (ws.length + (iffW ws.length a b).1.length) := by
  unfold iffW
  split_ifs with h1 h2 h3 h4 h5 h6
  · subst h1; exact ⟨by simp [evalGates], by simpa using hb⟩
  · subst h2; refine ⟨?_, by simpa using Wire.bounded_neg hb⟩
    simp only [evalGates, Wire.eval_neg, Wire.eval_const]; cases b.eval ws <;> rfl
  · subst h3; refine ⟨?_, by simpa using ha⟩
    simp only [evalGates, Wire.eval_const]; cases a.eval ws <;> rfl
  · subst h4; refine ⟨?_, by simpa using Wire.bounded_neg ha⟩
    simp only [evalGates, Wire.eval_neg, Wire.eval_const]; cases a.eval ws <;> rfl
  · subst h5; refine ⟨?_, trivial⟩
    simp only [evalGates, Wire.eval_const]; cases a.eval ws <;> rfl
  · subst h6; refine ⟨?_, trivial⟩
    simp only [evalGates, Wire.eval_neg, Wire.eval_const]; cases b.eval ws <;> rfl
  · refine ⟨?_, by simp [Wire.Bounded]⟩
    simp only [evalGates, List.append_assoc, List.cons_append, List.nil_append, Wire.eval_neg,
      Wire.eval_append ha, Wire.eval_append hb, Wire.eval_var_len, Wire.eval_var_len_add]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]
    cases a.eval ws <;> cases b.eval ws <;> rfl

/-- Compile a check formula into and-gates starting at position `next`, with leaves wired to
`env`; returns the emitted gates and the output wire. Negations cost no gates; conjunctions and
equivalences are constant-folded. -/
def compile {m : Nat} (env : Fin m → Wire) : BForm m → Nat → List Gate × Wire
  | .leaf i, _ => ([], env i)
  | .const b, _ => ([], .const b)
  | .neg a, next => ((compile env a next).1, (compile env a next).2.neg)
  | .and a b, next =>
      let ra := compile env a next
      let rb := compile env b (next + ra.1.length)
      let rc := andW (next + ra.1.length + rb.1.length) ra.2 rb.2
      (ra.1 ++ rb.1 ++ rc.1, rc.2)
  | .iff a b, next =>
      let ra := compile env a next
      let rb := compile env b (next + ra.1.length)
      let rc := iffW (next + ra.1.length + rb.1.length) ra.2 rb.2
      (ra.1 ++ rb.1 ++ rc.1, rc.2)

/-- Compilation emits at most three gates per formula node. -/
theorem compile_length {m : Nat} (env : Fin m → Wire) :
    ∀ (e : BForm m) (next : Nat), (compile env e next).1.length ≤ 3 * e.size
  | .leaf _, _ => by simp [compile]
  | .const _, _ => by simp [compile]
  | .neg a, next => by
      have := compile_length env a next; simp only [compile, BForm.size]; omega
  | .and a b, next => by
      have h1 := compile_length env a next
      have h2 := compile_length env b (next + (compile env a next).1.length)
      have h3 := andW_length (next + (compile env a next).1.length +
        (compile env b (next + (compile env a next).1.length)).1.length)
        (compile env a next).2 (compile env b (next + (compile env a next).1.length)).2
      simp only [compile, BForm.size, List.length_append]; omega
  | .iff a b, next => by
      have h1 := compile_length env a next
      have h2 := compile_length env b (next + (compile env a next).1.length)
      have h3 := iffW_length (next + (compile env a next).1.length +
        (compile env b (next + (compile env a next).1.length)).1.length)
        (compile env a next).2 (compile env b (next + (compile env a next).1.length)).2
      simp only [compile, BForm.size, List.length_append]; omega

/-- **Compilation is exact:** if every leaf wire is bounded by `ws.length`, the compiled output
evaluates to the formula's value on the leaf values, and is bounded by the new wire count. -/
theorem compile_spec {m : Nat} (env : Fin m → Wire) :
    ∀ (e : BForm m) (ws : List Bool), (∀ i, (env i).Bounded ws.length) →
      (compile env e ws.length).2.eval (evalGates ws (compile env e ws.length).1) =
        e.eval (fun i => (env i).eval ws) ∧
      (compile env e ws.length).2.Bounded (ws.length + (compile env e ws.length).1.length)
  | .leaf i, ws, henv => by
      refine ⟨by simp [compile, evalGates, BForm.eval], ?_⟩
      simpa [compile] using henv i
  | .const b, ws, _ => ⟨by simp [compile, evalGates, BForm.eval, Wire.eval], trivial⟩
  | .neg a, ws, henv => by
      obtain ⟨h1, h2⟩ := compile_spec env a ws henv
      exact ⟨by simp only [compile, Wire.eval_neg, BForm.eval, h1], Wire.bounded_neg h2⟩
  | .and a b, ws, henv => by
      obtain ⟨ha1, ha2⟩ := compile_spec env a ws henv
      set ra := compile env a ws.length
      set ws1 := evalGates ws ra.1
      have hl1 : ws1.length = ws.length + ra.1.length := by simp [ws1]
      have henv1 : ∀ i, (env i).Bounded ws1.length := fun i => (henv i).mono (by omega)
      obtain ⟨hb1, hb2⟩ := compile_spec env b ws1 henv1
      rw [hl1] at hb1 hb2
      set rb := compile env b (ws.length + ra.1.length)
      set ws2 := evalGates ws1 rb.1
      have hl2 : ws2.length = ws.length + ra.1.length + rb.1.length := by simp [ws2, hl1]
      have hra : ra.2.Bounded ws2.length := ha2.mono (by omega)
      have hrb : rb.2.Bounded ws2.length := by rw [hl2]; exact hb2
      obtain ⟨hc1, hc2⟩ := andW_spec ws2 ra.2 rb.2 hra hrb
      rw [hl2] at hc1 hc2
      have hra' : ra.2.eval ws2 = a.eval (fun i => (env i).eval ws) := by
        rw [Wire.eval_evalGates (by rw [hl1]; exact ha2), ha1]
      have hrb' : rb.2.eval ws2 = b.eval (fun i => (env i).eval ws) := by
        rw [hb1]; congr 1; funext i; exact Wire.eval_evalGates (henv i) _
      refine ⟨?_, ?_⟩
      · show (andW _ ra.2 rb.2).2.eval (evalGates ws (ra.1 ++ rb.1 ++ _)) = _
        rw [evalGates_append, evalGates_append, hc1, hra', hrb']; rfl
      · show (andW _ ra.2 rb.2).2.Bounded (ws.length + (ra.1 ++ rb.1 ++ _).length)
        simp only [List.length_append, ← Nat.add_assoc]; exact hc2
  | .iff a b, ws, henv => by
      obtain ⟨ha1, ha2⟩ := compile_spec env a ws henv
      set ra := compile env a ws.length
      set ws1 := evalGates ws ra.1
      have hl1 : ws1.length = ws.length + ra.1.length := by simp [ws1]
      have henv1 : ∀ i, (env i).Bounded ws1.length := fun i => (henv i).mono (by omega)
      obtain ⟨hb1, hb2⟩ := compile_spec env b ws1 henv1
      rw [hl1] at hb1 hb2
      set rb := compile env b (ws.length + ra.1.length)
      set ws2 := evalGates ws1 rb.1
      have hl2 : ws2.length = ws.length + ra.1.length + rb.1.length := by simp [ws2, hl1]
      have hra : ra.2.Bounded ws2.length := ha2.mono (by omega)
      have hrb : rb.2.Bounded ws2.length := by rw [hl2]; exact hb2
      obtain ⟨hc1, hc2⟩ := iffW_spec ws2 ra.2 rb.2 hra hrb
      rw [hl2] at hc1 hc2
      have hra' : ra.2.eval ws2 = a.eval (fun i => (env i).eval ws) := by
        rw [Wire.eval_evalGates (by rw [hl1]; exact ha2), ha1]
      have hrb' : rb.2.eval ws2 = b.eval (fun i => (env i).eval ws) := by
        rw [hb1]; congr 1; funext i; exact Wire.eval_evalGates (henv i) _
      refine ⟨?_, ?_⟩
      · show (iffW _ ra.2 rb.2).2.eval (evalGates ws (ra.1 ++ rb.1 ++ _)) = _
        rw [evalGates_append, evalGates_append, hc1, hra', hrb']; rfl
      · show (iffW _ ra.2 rb.2).2.Bounded (ws.length + (ra.1 ++ rb.1 ++ _).length)
        simp only [List.length_append, ← Nat.add_assoc]; exact hc2

/-! ## Section 4: Generator Circuits and Their Instantiation -/

/-- A generator circuit with `k` inputs (wires `0, …, k - 1`) describing one layer of an implicit
proof: and-gates `gates` (wires `k, k + 1, …`), the `w` output wires of the generated line, and
the two `k`-bit pointers into the next layer. -/
structure Gen (k w : Nat) where
  gates : List Gate
  line : Fin w → Wire
  ptr0 : Fin k → Wire
  ptr1 : Fin k → Wire

/-- Size of a generator: gates plus output wires. -/
def Gen.size {k w : Nat} (C : Gen k w) : Nat := C.gates.length + w + k + k

/-- All wire values of the generator on the position `p`. -/
def Gen.wires {k w : Nat} (C : Gen k w) (p : Fin k → Bool) : List Bool :=
  evalGates (List.ofFn p) C.gates

/-- The generated line at position `p`. -/
def Gen.lineVal {k w : Nat} (C : Gen k w) (p : Fin k → Bool) : Fin w → Bool :=
  fun j => (C.line j).eval (C.wires p)

/-- The pointer `b` (premise `0` or `1`) at position `p`. -/
def Gen.ptrVal {k w : Nat} (C : Gen k w) (p : Fin k → Bool) (b : Bool) : Fin k → Bool :=
  fun i => ((if b then C.ptr1 else C.ptr0) i).eval (C.wires p)

/-- Remap a generator wire when the generator is instantiated with input wires `inp` and its
gates are placed at positions `next, next + 1, …`. -/
def remapWire (k next : Nat) (inp : Fin k → Wire) : Wire → Wire
  | .const b => .const b
  | .var i p =>
      if h : i < k then (if p then inp ⟨i, h⟩ else (inp ⟨i, h⟩).neg) else .var (next + (i - k)) p

/-- The gates of a generator instantiated with input wires `inp` at offset `next`. -/
def Gen.instGates {k w : Nat} (C : Gen k w) (inp : Fin k → Wire) (next : Nat) : List Gate :=
  C.gates.map fun g => (remapWire k next inp g.1, remapWire k next inp g.2)

/-- A clamped wire is bounded by the clamping position. -/
theorem Wire.bounded_clamp (m : Nat) (w : Wire) : (w.clamp m).Bounded m := by
  cases w with
  | const b => trivial
  | var i p =>
      by_cases h : i < m
      · simp only [Wire.clamp, h, ↓reduceIte]; exact h
      · simp only [Wire.clamp, h, ↓reduceIte]; trivial

/-- Clamping at the full length of a wire list is invisible to evaluation on that list. -/
theorem Wire.eval_clamp_self (full : List Bool) (w : Wire) :
    (w.clamp full.length).eval full = w.eval full :=
  Wire.eval_clamp (fun _ _ => rfl) w

/-- Remapping a bounded wire yields a bounded wire. -/
theorem remapWire_bounded {k next m : Nat} {inp : Fin k → Wire}
    (hinp : ∀ i, (inp i).Bounded next) {w : Wire} (hw : w.Bounded (k + m)) :
    (remapWire k next inp w).Bounded (next + m) := by
  cases w with
  | const b => trivial
  | var i p =>
      simp only [remapWire]
      by_cases h : i < k
      · simp only [h, ↓reduceDIte]
        cases p
        · exact (Wire.bounded_neg (hinp _)).mono (by omega)
        · exact (hinp _).mono (by omega)
      · simp only [h, ↓reduceDIte]
        show next + (i - k) < next + m
        have : i < k + m := hw
        omega

/-- Extending two corresponding lists by the same value preserves the shifted agreement
`A[k + t] = A'[next + t]`. -/
theorem shifted_agree_append {A A' : List Bool} {k next j : Nat} (hA : A.length = k + j)
    (hA' : A'.length = next + j) (h : ∀ t, A.getD (k + t) false = A'.getD (next + t) false)
    (v : Bool) (t : Nat) :
    (A ++ [v]).getD (k + t) false = (A' ++ [v]).getD (next + t) false := by
  rcases Nat.lt_trichotomy t j with ht | ht | ht
  · rw [getD_append_lt (by omega), getD_append_lt (by omega)]; exact h t
  · subst ht
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : A.length ≤ k + t),
      List.getElem?_append_right (by omega : A'.length ≤ next + t), hA, hA', Nat.sub_self,
      List.getElem?_cons_zero]
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega),
      List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega)]

/-- Invariant relating the original evaluation `S` of a generator and the evaluation `S'` of its
instantiation. -/
structure InstInv (k next : Nat) (inp : Fin k → Wire) (ws S S' : List Bool) (j : Nat) : Prop where
  lenS : S.length = k + j
  lenS' : S'.length = next + j
  inputs : ∀ (i : Nat) (h : i < k), S.getD i false = (inp ⟨i, h⟩).eval ws
  shifted : ∀ t, S.getD (k + t) false = S'.getD (next + t) false
  pre : ∀ i < next, S'.getD i false = ws.getD i false

/-- Under the invariant, remapped wires evaluate like the original wires. -/
theorem InstInv.remap_eval {k next j : Nat} {inp : Fin k → Wire} {ws S S' : List Bool}
    (_hws : ws.length = next) (hinp : ∀ i, (inp i).Bounded next)
    (I : InstInv k next inp ws S S' j) (w : Wire) :
    (remapWire k next inp w).eval S' = w.eval S := by
  cases w with
  | const b => rfl
  | var i p =>
      simp only [remapWire]
      by_cases h : i < k
      · simp only [h, ↓reduceDIte]
        have hin : (inp ⟨i, h⟩).eval S' = (inp ⟨i, h⟩).eval ws := by
          have hb := hinp ⟨i, h⟩
          cases hw : inp ⟨i, h⟩ with
          | const b => rfl
          | var i' p' =>
              rw [hw] at hb
              show (S'.getD i' false == p') = (ws.getD i' false == p')
              rw [I.pre i' hb]
        cases p
        · simp only [Bool.false_eq_true, ↓reduceIte, Wire.eval_neg, hin]
          show _ = (S.getD i false == false)
          rw [I.inputs i h]; cases (inp ⟨i, h⟩).eval ws <;> rfl
        · simp only [↓reduceIte, hin]
          show _ = (S.getD i false == true)
          rw [I.inputs i h]; cases (inp ⟨i, h⟩).eval ws <;> rfl
      · simp only [h, ↓reduceDIte, Wire.eval]
        have := I.shifted (i - k)
        rw [show k + (i - k) = i by omega] at this
        rw [this]

/-- One gate step preserves the instantiation invariant. -/
theorem InstInv.step {k next j : Nat} {inp : Fin k → Wire} {ws S S' : List Bool}
    (hws : ws.length = next) (hinp : ∀ i, (inp i).Bounded next)
    (I : InstInv k next inp ws S S' j) (g : Gate) :
    InstInv k next inp ws (S ++ [g.1.eval S && g.2.eval S])
      (S' ++ [(remapWire k next inp g.1).eval S' && (remapWire k next inp g.2).eval S']) (j + 1) := by
  rw [I.remap_eval hws hinp g.1, I.remap_eval hws hinp g.2]
  refine ⟨by simp [I.lenS]; omega, by simp [I.lenS']; omega, fun i h => ?_, fun t => ?_,
    fun i hi => ?_⟩
  · rw [getD_append_lt (by rw [I.lenS]; omega)]; exact I.inputs i h
  · exact shifted_agree_append I.lenS I.lenS' I.shifted _ t
  · rw [getD_append_lt (by rw [I.lenS']; omega)]; exact I.pre i hi

/-- Evaluating all gates preserves the instantiation invariant. -/
theorem InstInv.run {k next : Nat} {inp : Fin k → Wire} {ws : List Bool}
    (hws : ws.length = next) (hinp : ∀ i, (inp i).Bounded next) :
    ∀ (gs : List Gate) (S S' : List Bool) (j : Nat), InstInv k next inp ws S S' j →
      InstInv k next inp ws (evalGates S gs)
        (evalGates S' (gs.map fun g => (remapWire k next inp g.1, remapWire k next inp g.2)))
        (j + gs.length)
  | [], S, S', j, I => by simpa [evalGates] using I
  | g :: gs, S, S', j, I => by
      have := InstInv.run hws hinp gs _ _ (j + 1) (I.step hws hinp g)
      simp only [List.map_cons, evalGates, List.length_cons]
      rw [show j + (gs.length + 1) = j + 1 + gs.length by omega]
      exact this

/-- `getD` of `List.ofFn`. -/
theorem getD_ofFn {k : Nat} (f : Fin k → Bool) (i : Nat) (h : i < k) :
    (List.ofFn f).getD i false = f ⟨i, h⟩ := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h]

/-- `getD` of `List.ofFn` beyond its length. -/
theorem getD_ofFn_ge {k : Nat} (f : Fin k → Bool) (i : Nat) (h : k ≤ i) :
    (List.ofFn f).getD i false = false := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none (by simp only [List.length_ofFn]; omega)]; rfl

/-- **Instantiation is exact:** after placing the instantiated gates on top of `ws`, every
remapped generator wire evaluates like the original wire on the inputs `inp` (evaluated on
`ws`). -/
theorem Gen.inst_eval {k w : Nat} (C : Gen k w) (inp : Fin k → Wire) (ws : List Bool)
    (hinp : ∀ i, (inp i).Bounded ws.length) (x : Wire) :
    (remapWire k ws.length inp x).eval (evalGates ws (C.instGates inp ws.length)) =
      x.eval (C.wires fun i => (inp i).eval ws) := by
  have I0 : InstInv k ws.length inp ws (List.ofFn fun i => (inp i).eval ws) ws 0 := by
    refine ⟨by simp, by simp, fun i h => getD_ofFn _ i h, fun t => ?_, fun _ _ => rfl⟩
    rw [getD_ofFn_ge _ _ (by omega)]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega)]; rfl
  exact (InstInv.run rfl hinp C.gates _ _ 0 I0).remap_eval rfl hinp x

/-- Output wire of an instantiated generator (clamped, then remapped). -/
def outWire (k next m : Nat) (inp : Fin k → Wire) (x : Wire) : Wire :=
  remapWire k next inp (x.clamp (k + m))

/-- Output wires of an instantiated generator evaluate to the generator's outputs and are
bounded by the new wire count. -/
theorem Gen.outWire_spec {k w : Nat} (C : Gen k w) (inp : Fin k → Wire) (ws : List Bool)
    (hinp : ∀ i, (inp i).Bounded ws.length) (x : Wire) :
    (outWire k ws.length C.gates.length inp x).eval (evalGates ws (C.instGates inp ws.length)) =
      x.eval (C.wires fun i => (inp i).eval ws) ∧
    (outWire k ws.length C.gates.length inp x).Bounded (ws.length + C.gates.length) := by
  refine ⟨?_, remapWire_bounded hinp (Wire.bounded_clamp _ x)⟩
  rw [outWire, C.inst_eval inp ws hinp]
  have hl : (C.wires fun i => (inp i).eval ws).length = k + C.gates.length := by
    simp [Gen.wires]
  rw [← hl]; exact Wire.eval_clamp_self _ x

/-- Instantiated gate lists have the generator's gate count. -/
@[simp] theorem Gen.instGates_length {k w : Nat} (C : Gen k w) (inp : Fin k → Wire) (next : Nat) :
    (C.instGates inp next).length = C.gates.length := by
  simp [Gen.instGates]

/-! ## Section 5: Locally Checkable Formats and Layered Derivations -/

/-- Concatenation of three bit-blocks of width `w` (current line, premise `0`, premise `1`). -/
def join3 {w : Nat} {α : Type} (x y z : Fin w → α) : Fin (w + w + w) → α :=
  Fin.append (Fin.append x y) z

/-- Leaf index of bit `i` of the current line. -/
def blk0 {w : Nat} (i : Fin w) : Fin (w + w + w) := Fin.castAdd w (Fin.castAdd w i)

/-- Leaf index of bit `i` of premise `0`. -/
def blk1 {w : Nat} (i : Fin w) : Fin (w + w + w) := Fin.castAdd w (Fin.natAdd w i)

/-- Leaf index of bit `i` of premise `1`. -/
def blk2 {w : Nat} (i : Fin w) : Fin (w + w + w) := Fin.natAdd (w + w) i

/-- Reading the current-line block of `join3`. -/
@[simp] theorem join3_blk0 {w : Nat} {α : Type} (x y z : Fin w → α) (i : Fin w) :
    join3 x y z (blk0 i) = x i := by simp only [join3, blk0, Fin.append_left]

/-- Reading the premise-`0` block of `join3`. -/
@[simp] theorem join3_blk1 {w : Nat} {α : Type} (x y z : Fin w → α) (i : Fin w) :
    join3 x y z (blk1 i) = y i := by
  simp only [join3, blk1, Fin.append_left, Fin.append_right]

/-- Reading the premise-`1` block of `join3`. -/
@[simp] theorem join3_blk2 {w : Nat} {α : Type} (x y z : Fin w → α) (i : Fin w) :
    join3 x y z (blk2 i) = z i := by simp only [join3, blk2, Fin.append_right]

/-- Post-composition distributes over `join3`. -/
theorem comp_join3 {w : Nat} {α β : Type} (f : α → β) (x y z : Fin w → α) :
    (fun i => f (join3 x y z i)) = join3 (f ∘ x) (f ∘ y) (f ∘ z) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp only [join3, Fin.append_left, Function.comp]
    · simp only [join3, Fin.append_left, Fin.append_right, Function.comp]
  · simp only [join3, Fin.append_right, Function.comp]

/-- `join3 x y z ∘ blk0 = x`. -/
theorem join3_comp_blk0 {w : Nat} {α : Type} (x y z : Fin w → α) :
    (join3 x y z ∘ blk0) = x := by funext i; simp

/-- **Locally checkable proof format.** For each CNF `τ`, lines are bit-vectors of width
`width τ` with a semantic meaning `Holds τ a line` under assignments `a`; three check formulas
recognise axiom lines, correct inferences from two premises, and final (contradictory) lines. The
three soundness fields make the format sound, and `fsize` bounds the check formulas
polynomially in the size of `τ`. -/
structure LocalFormat where
  width : {n : Nat} → CNF n → Nat
  Holds : {n : Nat} → (τ : CNF n) → Assignment n → (Fin (width τ) → Bool) → Prop
  axiomF : {n : Nat} → (τ : CNF n) → BForm (width τ)
  ruleF : {n : Nat} → (τ : CNF n) → BForm (width τ + width τ + width τ)
  finalF : {n : Nat} → (τ : CNF n) → BForm (width τ)
  axiom_sound : ∀ {n : Nat} (τ : CNF n) (a : Assignment n), τ.eval a = true →
    ∀ x, (axiomF τ).eval x = true → Holds τ a x
  rule_sound : ∀ {n : Nat} (τ : CNF n) (a : Assignment n), τ.eval a = true →
    ∀ x y z, (ruleF τ).eval (join3 x y z) = true → Holds τ a y → Holds τ a z → Holds τ a x
  final_sound : ∀ {n : Nat} (τ : CNF n) (a : Assignment n) (x : Fin (width τ) → Bool),
    (finalF τ).eval x = true → ¬ Holds τ a x
  fsize : ∃ c d : Nat, ∀ {n : Nat} (τ : CNF n),
    width τ + (axiomF τ).size + (ruleF τ).size + (finalF τ).size ≤ c * (cnfSize τ + n + 2) ^ d

/-- The local correctness formula of a layer: in layer `0` (`first`) the line must be final; in
the last layer (`last`) it must be an axiom; otherwise it must be an axiom or follow from its two
premises. -/
def layerForm (P : LocalFormat) {n : Nat} (τ : CNF n) (first last : Bool) :
    BForm (P.width τ + P.width τ + P.width τ) :=
  .and (if first then (P.finalF τ).mapLeaves blk0 else .const true)
    (if last then (P.axiomF τ).mapLeaves blk0 else BForm.or ((P.axiomF τ).mapLeaves blk0) (P.ruleF τ))

/-- Semantics of the layer formula. -/
theorem layerForm_eval (P : LocalFormat) {n : Nat} (τ : CNF n) (first last : Bool)
    (x y z : Fin (P.width τ) → Bool) :
    (layerForm P τ first last).eval (join3 x y z) =
      ((!first || (P.finalF τ).eval x) &&
        ((P.axiomF τ).eval x || (!last && (P.ruleF τ).eval (join3 x y z)))) := by
  cases first <;> cases last <;>
    simp [layerForm, BForm.eval, BForm.eval_mapLeaves, join3_comp_blk0]

/-- Size of the layer formula. -/
theorem layerForm_size (P : LocalFormat) {n : Nat} (τ : CNF n) (first last : Bool) :
    (layerForm P τ first last).size ≤
      (P.axiomF τ).size + (P.ruleF τ).size + (P.finalF τ).size + 6 := by
  cases first <;> cases last <;>
    simp [layerForm, BForm.size, BForm.or, BForm.size_mapLeaves] <;> omega

/-- An explicit layered derivation: `L + 1` layers of `2 ^ k` lines each, with two premise
pointers per line into the next layer. -/
structure LayeredDeriv (w k L : Nat) where
  line : Fin (L + 1) → (Fin k → Bool) → Fin w → Bool
  ptr : Fin (L + 1) → (Fin k → Bool) → Bool → Fin k → Bool

/-- The check arguments `(line, premise 0, premise 1)` at position `p` of layer `t`. -/
def LayeredDeriv.args {w k L : Nat} (D : LayeredDeriv w k L) (t : Fin (L + 1))
    (p : Fin k → Bool) : Fin (w + w + w) → Bool :=
  if h : t.val < L then
    join3 (D.line t p) (D.line ⟨t.val + 1, by omega⟩ (D.ptr t p false))
      (D.line ⟨t.val + 1, by omega⟩ (D.ptr t p true))
  else join3 (D.line t p) (fun _ => false) (fun _ => false)

/-- Validity of a layered derivation: every one of its `(L + 1) * 2 ^ k` lines passes the local
check of its layer. -/
def LayeredDeriv.Valid (P : LocalFormat) {n : Nat} (τ : CNF n) {k L : Nat}
    (D : LayeredDeriv (P.width τ) k L) : Prop :=
  ∀ (t : Fin (L + 1)) (p : Fin k → Bool),
    (layerForm P τ (decide (t.val = 0)) (!decide (t.val < L))).eval (D.args t p) = true

/-- Every line of a valid layered derivation holds under every satisfying assignment (downward
induction from the axiom layer `L`). -/
theorem LayeredDeriv.holds (P : LocalFormat) {n : Nat} (τ : CNF n) {k L : Nat}
    (D : LayeredDeriv (P.width τ) k L) (hV : D.Valid P τ) (a : Assignment n)
    (ha : τ.eval a = true) :
    ∀ (d : Nat) (t : Fin (L + 1)) (p : Fin k → Bool), t.val + d = L → P.Holds τ a (D.line t p)
  | 0, t, p, ht => by
      have hv := hV t p
      have hnl : ¬ t.val < L := by omega
      simp only [LayeredDeriv.args, hnl, ↓reduceDIte, layerForm_eval, decide_false,
        Bool.not_false, Bool.not_true, Bool.false_and, Bool.or_false, Bool.and_eq_true] at hv
      exact P.axiom_sound τ a ha _ hv.2
  | d + 1, t, p, ht => by
      have hv := hV t p
      have hl : t.val < L := by omega
      simp only [LayeredDeriv.args, hl, ↓reduceDIte, layerForm_eval, decide_true,
        Bool.not_true, Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true] at hv
      rcases hv.2 with hax | hr
      · exact P.axiom_sound τ a ha _ hax
      · have h0 := LayeredDeriv.holds P τ D hV a ha d ⟨t.val + 1, by omega⟩ (D.ptr t p false)
          (by simp only; omega)
        have h1 := LayeredDeriv.holds P τ D hV a ha d ⟨t.val + 1, by omega⟩ (D.ptr t p true)
          (by simp only; omega)
        exact P.rule_sound τ a ha _ _ _ hr h0 h1

/-- **Soundness of layered derivations:** a valid layered derivation refutes `τ`. -/
theorem LayeredDeriv.sound (P : LocalFormat) {n : Nat} (τ : CNF n) {k L : Nat}
    (D : LayeredDeriv (P.width τ) k L) (hV : D.Valid P τ) : τ.Unsatisfiable := by
  intro a
  cases ha : τ.eval a with
  | false => rfl
  | true =>
      exfalso
      let t0 : Fin (L + 1) := ⟨0, Nat.succ_pos L⟩
      let p0 : Fin k → Bool := fun _ => false
      have hh := D.holds P τ hV a ha L t0 p0 (by simp [t0])
      have hv := hV t0 p0
      have hfin : (P.finalF τ).eval (D.line t0 p0) = true := by
        unfold LayeredDeriv.args at hv
        split at hv <;>
          simp only [layerForm_eval, t0, decide_true, Bool.not_true, Bool.false_or,
            Bool.and_eq_true] at hv <;> exact hv.1
      exact P.final_sound τ a _ hfin hh

/-! ## Section 6: Layer Circuits, Implicit Proofs `[P, Q]`, and Unconditional Soundness -/

/-- Input wires `0, …, k - 1` (the position bits). -/
def identWires (k : Nat) : Fin k → Wire := fun i => .var i.val true

/-- Identity input wires read the position bits. -/
theorem identWires_eval {k : Nat} (p : Fin k → Bool) :
    (fun i => (identWires k i).eval (List.ofFn p)) = p := by
  funext i
  show ((List.ofFn p).getD i.val false == true) = p i
  rw [getD_ofFn p i.val i.isLt]; simp

/-- Identity input wires are bounded by `k`. -/
theorem identWires_bounded (k : Nat) (i : Fin k) : (identWires k i).Bounded k := i.isLt

/-- **The circuit of layer `t`:** it instantiates the generator of layer `t` on the position
bits, the generator of layer `t + 1` twice on the two pointers (when `t < L`), and compiles the
layer formula on the resulting line wires. Returns the gate list and the output wire. -/
def layerCircuit (P : LocalFormat) {n : Nat} (τ : CNF n) (k L : Nat)
    (gens : Fin (L + 1) → Gen k (P.width τ)) (t : Fin (L + 1)) : List Gate × Wire :=
  let C := gens t
  let n1 := k + C.gates.length
  let o := outWire k k C.gates.length (identWires k)
  if h : t.val < L then
    let D := gens ⟨t.val + 1, by omega⟩
    let in0 : Fin k → Wire := fun i => o (C.ptr0 i)
    let in1 : Fin k → Wire := fun i => o (C.ptr1 i)
    let n2 := n1 + D.gates.length
    let env := join3 (fun j => o (C.line j)) (fun j => outWire k n1 D.gates.length in0 (D.line j))
      (fun j => outWire k n2 D.gates.length in1 (D.line j))
    let rc := compile env (layerForm P τ (decide (t.val = 0)) false) (n2 + D.gates.length)
    (C.instGates (identWires k) k ++ D.instGates in0 n1 ++ D.instGates in1 n2 ++ rc.1, rc.2)
  else
    let env := join3 (fun j => o (C.line j)) (fun _ => .const false) (fun _ => .const false)
    let rc := compile env (layerForm P τ (decide (t.val = 0)) true) n1
    (C.instGates (identWires k) k ++ rc.1, rc.2)

/-- The certificate CNF of layer `t`. -/
def layerCert (P : LocalFormat) {n : Nat} (τ : CNF n) (k L : Nat)
    (gens : Fin (L + 1) → Gen k (P.width τ)) (t : Fin (L + 1)) :
    CNF (k + (layerCircuit P τ k L gens t).1.length) :=
  certCNF k (layerCircuit P τ k L gens t).1 (layerCircuit P τ k L gens t).2

/-- The explicit layered derivation generated by the circuits `gens`. -/
def unfoldGens {w k L : Nat} (gens : Fin (L + 1) → Gen k w) : LayeredDeriv w k L where
  line := fun t p => (gens t).lineVal p
  ptr := fun t p b => (gens t).ptrVal p b

/-- Wire facts for the generator of the current layer, instantiated on the position bits. -/
theorem layer_pre {k w : Nat} (C : Gen k w) (p : Fin k → Bool) :
    (evalGates (List.ofFn p) (C.instGates (identWires k) k)).length = k + C.gates.length ∧
    ∀ x, (outWire k k C.gates.length (identWires k) x).eval
        (evalGates (List.ofFn p) (C.instGates (identWires k) k)) = x.eval (C.wires p) ∧
      (outWire k k C.gates.length (identWires k) x).Bounded (k + C.gates.length) := by
  have hl0 : (List.ofFn p).length = k := by simp
  have hid : ∀ i, (identWires k i).Bounded (List.ofFn p).length := fun i => by
    rw [hl0]; exact identWires_bounded k i
  refine ⟨by simp, fun x => ?_⟩
  have := C.outWire_spec (identWires k) (List.ofFn p) hid x
  rw [hl0, identWires_eval] at this
  exact this

/-- **Exactness of layer circuits:** on position `p`, the layer circuit computes the layer
formula on the generated line and its two generated premises. -/
theorem layerCircuit_eval (P : LocalFormat) {n : Nat} (τ : CNF n) (k L : Nat)
    (gens : Fin (L + 1) → Gen k (P.width τ)) (t : Fin (L + 1)) (p : Fin k → Bool) :
    (layerCircuit P τ k L gens t).2.eval (evalGates (List.ofFn p) (layerCircuit P τ k L gens t).1) =
      (layerForm P τ (decide (t.val = 0)) (!decide (t.val < L))).eval ((unfoldGens gens).args t p) := by
  obtain ⟨hl1, ho⟩ := layer_pre (gens t) p
  unfold layerCircuit
  by_cases h : t.val < L
  · simp only [h, ↓reduceDIte, decide_true, Bool.not_true]
    set C := gens t with hC
    set ws1 := evalGates (List.ofFn p) (C.instGates (identWires k) k) with hws1
    set D := gens ⟨t.val + 1, by omega⟩ with hD
    set in0 : Fin k → Wire := fun i => outWire k k C.gates.length (identWires k) (C.ptr0 i)
    set in1 : Fin k → Wire := fun i => outWire k k C.gates.length (identWires k) (C.ptr1 i)
    have hin0 : ∀ i, (in0 i).Bounded ws1.length := fun i => by rw [hl1]; exact (ho _).2
    have hin1b : ∀ i, (in1 i).Bounded ws1.length := fun i => by rw [hl1]; exact (ho _).2
    set ws2 := evalGates ws1 (D.instGates in0 (k + C.gates.length)) with hws2
    have hl2 : ws2.length = k + C.gates.length + D.gates.length := by simp [ws2, hl1]
    have hin1 : ∀ i, (in1 i).Bounded ws2.length := fun i => (hin1b i).mono (by omega)
    set ws3 := evalGates ws2 (D.instGates in1 (k + C.gates.length + D.gates.length)) with hws3
    have hl3 : ws3.length = k + C.gates.length + D.gates.length + D.gates.length := by
      simp [ws3, hl2]
    have hv0 : (fun i => (in0 i).eval ws1) = C.ptrVal p false := by
      funext i; exact (ho _).1
    have hv1 : (fun i => (in1 i).eval ws2) = C.ptrVal p true := by
      funext i
      rw [Wire.eval_evalGates (hin1b i)]; exact (ho _).1
    have hoA : ∀ x, (outWire k (k + C.gates.length) D.gates.length in0 x).eval ws2 =
        x.eval (D.wires (C.ptrVal p false)) ∧
        (outWire k (k + C.gates.length) D.gates.length in0 x).Bounded ws2.length := by
      intro x
      have := D.outWire_spec in0 ws1 hin0 x
      rw [hl1, hv0] at this
      exact ⟨this.1, by rw [hl2]; exact this.2⟩
    have hoB : ∀ x, (outWire k (k + C.gates.length + D.gates.length) D.gates.length in1 x).eval
        ws3 = x.eval (D.wires (C.ptrVal p true)) ∧
        (outWire k (k + C.gates.length + D.gates.length) D.gates.length in1 x).Bounded
          ws3.length := by
      intro x
      have := D.outWire_spec in1 ws2 hin1 x
      rw [hl2, hv1] at this
      exact ⟨this.1, by rw [hl3]; exact this.2⟩
    set env := join3 (fun j => outWire k k C.gates.length (identWires k) (C.line j))
      (fun j => outWire k (k + C.gates.length) D.gates.length in0 (D.line j))
      (fun j => outWire k (k + C.gates.length + D.gates.length) D.gates.length in1 (D.line j))
    have henv : ∀ i, (env i).Bounded ws3.length := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
        · simp only [env, join3, Fin.append_left]; exact (ho _).2.mono (by omega)
        · simp only [env, join3, Fin.append_left, Fin.append_right]
          exact (hoA _).2.mono (by omega)
      · simp only [env, join3, Fin.append_right]; exact (hoB _).2
    have hcs := compile_spec env (layerForm P τ (decide (t.val = 0)) false) ws3 henv
    rw [hl3] at hcs
    rw [evalGates_append, evalGates_append, evalGates_append, ← hws1, ← hws2, ← hws3, hcs.1]
    congr 1
    rw [comp_join3]
    simp only [LayeredDeriv.args, h, ↓reduceDIte, unfoldGens]
    congr 1
    · funext j
      simp only [Function.comp]
      rw [Wire.eval_evalGates ((ho _).2.mono (by omega)), Wire.eval_evalGates
        ((ho _).2.mono (by omega)), (ho _).1]; rfl
    · funext j
      simp only [Function.comp]
      rw [Wire.eval_evalGates (hoA _).2, (hoA _).1]; rfl
    · funext j
      simp only [Function.comp]
      rw [(hoB _).1]; rfl
  · simp only [h, ↓reduceDIte, decide_false, Bool.not_false]
    set C := gens t with hC
    set ws1 := evalGates (List.ofFn p) (C.instGates (identWires k) k) with hws1
    set env : Fin (P.width τ + P.width τ + P.width τ) → Wire :=
      join3 (fun j => outWire k k C.gates.length (identWires k) (C.line j))
        (fun _ => .const false) (fun _ => .const false)
    have henv : ∀ i, (env i).Bounded ws1.length := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
        · simp only [env, join3, Fin.append_left]; rw [hl1]; exact (ho _).2
        · simp only [env, join3, Fin.append_left, Fin.append_right]; trivial
      · simp only [env, join3, Fin.append_right]; trivial
    have hcs := compile_spec env (layerForm P τ (decide (t.val = 0)) true) ws1 henv
    rw [hl1] at hcs
    rw [evalGates_append, ← hws1, hcs.1]
    congr 1
    rw [comp_join3]
    simp only [LayeredDeriv.args, h, ↓reduceDIte, unfoldGens]
    congr 1
    funext j
    simp only [Function.comp]
    rw [(ho _).1]; rfl

/-- Shape of an implicit proof: general (`dag`) or tree-like (`tree`). -/
inductive Shape where
  | dag
  | tree
  deriving DecidableEq, Repr

/-- Canonical tree pointers of layer `t`: premise `b` of position `p` is `p` with bit `t` set to
`b`. -/
def treePtr (k t : Nat) (b : Bool) : Fin k → Wire :=
  fun i => if i.val = t then .const b else .var i.val true

/-- Shape constraint: tree-shaped implicit proofs have at most `k` layers below the root and use
the canonical tree pointers, so that the generated derivation unfolds into a binary tree whose
node at layer `t` is determined by the first `t` position bits. -/
def ShapeOK {w : Nat} (shape : Shape) (k L : Nat) (gens : Fin (L + 1) → Gen k w) : Prop :=
  shape = .tree → L ≤ k ∧ ∀ t : Fin (L + 1), t.val < L →
    (gens t).ptr0 = treePtr k t.val false ∧ (gens t).ptr1 = treePtr k t.val true

/-- **Implicit proof `[P, Q]` of `τ`.** Generator circuits for the `L + 1` layers of a
derivation with `2 ^ k` lines per layer, and one `Q`-refutation of the certificate CNF of every
layer. -/
structure ImplicitProof (P : LocalFormat) (Q : CNFProofSystem) (shape : Shape) {n : Nat}
    (τ : CNF n) where
  k : Nat
  L : Nat
  gens : Fin (L + 1) → Gen k (P.width τ)
  shapeOK : ShapeOK shape k L gens
  certs : ∀ t : Fin (L + 1), Q.Proof (layerCert P τ k L gens t)

/-- Size of an implicit proof: parameters, generator sizes, and certificate sizes. -/
def ImplicitProof.size {P : LocalFormat} {Q : CNFProofSystem} {shape : Shape} {n : Nat}
    {τ : CNF n} (π : ImplicitProof P Q shape τ) : Nat :=
  π.k + π.L + 1 + ((List.finRange (π.L + 1)).map fun t => (π.gens t).size + Q.size (π.certs t)).sum

/-- The certificates force every generated line to be locally correct. -/
theorem ImplicitProof.unfold_valid {P : LocalFormat} {Q : CNFProofSystem} {shape : Shape}
    {n : Nat} {τ : CNF n} (π : ImplicitProof P Q shape τ) :
    (unfoldGens π.gens).Valid P τ := by
  intro t p
  rw [← layerCircuit_eval]
  exact certCNF_unsat_imp_true (Q.sound (π.certs t)) (List.ofFn p) (by simp)

/-- **Unconditional soundness of implicit proofs (`implicitProof_sound`):** for every sound
local format `P` and every sound `CNFProofSystem` `Q`, an implicit `[P, Q]`-proof of `τ`
certifies that `τ` is unsatisfiable. The proof unfolds the generators into the explicit
`(L + 1) * 2 ^ k`-line layered derivation and applies `LayeredDeriv.sound`. -/
theorem implicitProof_sound {P : LocalFormat} {Q : CNFProofSystem} {shape : Shape} {n : Nat}
    {τ : CNF n} (π : ImplicitProof P Q shape τ) : τ.Unsatisfiable :=
  LayeredDeriv.sound P τ (unfoldGens π.gens) π.unfold_valid

/-- The implicit proof system `[P, Q]` (of the given shape) as a `CNFProofSystem`. -/
def implicitSystem (P : LocalFormat) (Q : CNFProofSystem) (shape : Shape) : CNFProofSystem where
  Proof := ImplicitProof P Q shape
  size := ImplicitProof.size
  sound := implicitProof_sound

/-! ## Section 7: The Resolution Format -/

/-- Bit `v` of a resolution line: "the clause contains `x_v`". -/
def posIdx {n : Nat} (v : Fin n) : Fin (n + n) := Fin.castAdd n v

/-- Bit `n + v` of a resolution line: "the clause contains `¬x_v`". -/
def negIdx {n : Nat} (v : Fin n) : Fin (n + n) := Fin.natAdd n v

/-- The occurrence bit of a literal. -/
def litIdx {n : Nat} (l : Lit n) : Fin (n + n) := if l.sign then posIdx l.var else negIdx l.var

/-- Truth of the clause encoded by the occurrence bits `x` under the assignment `a`. -/
def clauseHolds {n : Nat} (a : Assignment n) (x : Fin (n + n) → Bool) : Bool :=
  (List.finRange n).any fun v => (x (posIdx v) && a v) || (x (negIdx v) && !a v)

/-- Axiom check: the line contains (is a weakening of) some clause of `τ`. -/
def resAxiomF {n : Nat} (τ : CNF n) : BForm (n + n) :=
  BForm.orList (τ.map fun c => BForm.andList (c.map fun l => .leaf (litIdx l)))

/-- Final check: the line is the empty clause. -/
def resFinalF (n : Nat) : BForm (n + n) :=
  BForm.andList ((List.finRange (n + n)).map fun i => .neg (.leaf i))

/-- The resolvent bit for a positive occurrence of `x_u` when resolving on `x_v`. -/
def resPosF {n : Nat} (v u : Fin n) : BForm (n + n + (n + n) + (n + n)) :=
  if u = v then .leaf (blk2 (posIdx u)) else BForm.or (.leaf (blk1 (posIdx u))) (.leaf (blk2 (posIdx u)))

/-- The resolvent bit for a negative occurrence of `x_u` when resolving on `x_v`. -/
def resNegF {n : Nat} (v u : Fin n) : BForm (n + n + (n + n) + (n + n)) :=
  if u = v then .leaf (blk1 (negIdx u)) else BForm.or (.leaf (blk1 (negIdx u))) (.leaf (blk2 (negIdx u)))

/-- Resolution on the pivot `x_v`: premise `0` contains `x_v`, premise `1` contains `¬x_v`, and
the current line is exactly the resolvent. -/
def resTerm {n : Nat} (v : Fin n) : BForm (n + n + (n + n) + (n + n)) :=
  BForm.andList ([.leaf (blk1 (posIdx v)), .leaf (blk2 (negIdx v))] ++
    ((List.finRange n).map fun u => .iff (.leaf (blk0 (posIdx u))) (resPosF v u)) ++
    ((List.finRange n).map fun u => .iff (.leaf (blk0 (negIdx u))) (resNegF v u)))

/-- Rule check: resolution on some pivot. -/
def resRuleF (n : Nat) : BForm (n + n + (n + n) + (n + n)) :=
  BForm.orList ((List.finRange n).map resTerm)

/-- A true `andList` makes every member true. -/
theorem BForm.andList_true {m : Nat} {σ : Fin m → Bool} {es : List (BForm m)}
    (h : (BForm.andList es).eval σ = true) : ∀ e ∈ es, e.eval σ = true := by
  rw [BForm.eval_andList, List.all_eq_true] at h; exact h

/-- A true `orList` has a true member. -/
theorem BForm.orList_true {m : Nat} {σ : Fin m → Bool} {es : List (BForm m)}
    (h : (BForm.orList es).eval σ = true) : ∃ e ∈ es, e.eval σ = true := by
  rw [BForm.eval_orList, List.any_eq_true] at h; exact h

/-- Unfolding `clauseHolds`. -/
theorem clauseHolds_iff {n : Nat} (a : Assignment n) (x : Fin (n + n) → Bool) :
    clauseHolds a x = true ↔
      ∃ v, (x (posIdx v) = true ∧ a v = true) ∨ (x (negIdx v) = true ∧ a v = false) := by
  simp only [clauseHolds, List.any_eq_true, List.mem_finRange, true_and, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true']

/-- Soundness of the resolution axiom check. -/
theorem resAxiomF_sound {n : Nat} (τ : CNF n) (a : Assignment n) (ha : τ.eval a = true)
    (x : Fin (n + n) → Bool) (hx : (resAxiomF τ).eval x = true) : clauseHolds a x = true := by
  obtain ⟨e, he, hev⟩ := BForm.orList_true hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
  have hall := BForm.andList_true hev
  obtain ⟨l, hl, hlt⟩ := (Clause.eval_eq_true_iff c a).mp ((CNF.eval_eq_true_iff τ a).mp ha c hc)
  have hxl : x (litIdx l) = true := hall _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
  rw [clauseHolds_iff]
  refine ⟨l.var, ?_⟩
  rcases l with ⟨v, s⟩
  simp only [Lit.eval, beq_iff_eq] at hlt
  cases s
  · right; exact ⟨by simpa [litIdx] using hxl, hlt⟩
  · left; exact ⟨by simpa [litIdx] using hxl, hlt⟩

/-- Soundness of the resolution final check. -/
theorem resFinalF_sound {n : Nat} (a : Assignment n) (x : Fin (n + n) → Bool)
    (hx : (resFinalF n).eval x = true) : clauseHolds a x = false := by
  have hall := BForm.andList_true hx
  have h0 : ∀ i, x i = false := fun i => by
    have := hall _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    simpa [BForm.eval] using this
  cases hc : clauseHolds a x with
  | false => rfl
  | true =>
      obtain ⟨v, hv | hv⟩ := (clauseHolds_iff a x).mp hc
      · rw [h0] at hv; cases hv.1
      · rw [h0] at hv; cases hv.1

/-- Soundness of the resolution rule check. -/
theorem resRuleF_sound {n : Nat} (a : Assignment n) (x y z : Fin (n + n) → Bool)
    (hr : (resRuleF n).eval (join3 x y z) = true) (hy : clauseHolds a y = true)
    (hz : clauseHolds a z = true) : clauseHolds a x = true := by
  obtain ⟨e, he, hev⟩ := BForm.orList_true hr
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp he
  have hall := BForm.andList_true hev
  have hP : ∀ u, x (posIdx u) = (resPosF v u).eval (join3 x y z) := fun u => by
    have := hall _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)))
    simpa [BForm.eval] using this
  have hN : ∀ u, x (negIdx u) = (resNegF v u).eval (join3 x y z) := fun u => by
    have := hall _ (List.mem_append_right _ (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩))
    simpa [BForm.eval] using this
  have hPu : ∀ u, u ≠ v → x (posIdx u) = (y (posIdx u) || z (posIdx u)) := fun u hu => by
    rw [hP u]; simp [resPosF, hu, BForm.eval]
  have hNu : ∀ u, u ≠ v → x (negIdx u) = (y (negIdx u) || z (negIdx u)) := fun u hu => by
    rw [hN u]; simp [resNegF, hu, BForm.eval]
  have hPv : x (posIdx v) = z (posIdx v) := by rw [hP v]; simp [resPosF, BForm.eval]
  have hNv : x (negIdx v) = y (negIdx v) := by rw [hN v]; simp [resNegF, BForm.eval]
  rw [clauseHolds_iff]
  cases hav : a v with
  | true =>
      obtain ⟨u, hu | hu⟩ := (clauseHolds_iff a z).mp hz
      · by_cases huv : u = v
        · subst huv; exact ⟨u, Or.inl ⟨by rw [hPv]; exact hu.1, hu.2⟩⟩
        · exact ⟨u, Or.inl ⟨by rw [hPu u huv, hu.1, Bool.or_true], hu.2⟩⟩
      · have huv : u ≠ v := fun h => by subst h; rw [hav] at hu; cases hu.2
        exact ⟨u, Or.inr ⟨by rw [hNu u huv, hu.1, Bool.or_true], hu.2⟩⟩
  | false =>
      obtain ⟨u, hu | hu⟩ := (clauseHolds_iff a y).mp hy
      · have huv : u ≠ v := fun h => by subst h; rw [hav] at hu; cases hu.2
        exact ⟨u, Or.inl ⟨by rw [hPu u huv, hu.1, Bool.true_or], hu.2⟩⟩
      · by_cases huv : u = v
        · subst huv; exact ⟨u, Or.inr ⟨by rw [hNv]; exact hu.1, hu.2⟩⟩
        · exact ⟨u, Or.inr ⟨by rw [hNu u huv, hu.1, Bool.true_or], hu.2⟩⟩

/-- Uniform size bound for `andList`. -/
theorem BForm.size_andList_le {m : Nat} (B : Nat) :
    ∀ es : List (BForm m), (∀ e ∈ es, e.size ≤ B) → (BForm.andList es).size ≤ es.length * (B + 1) + 1
  | [], _ => by simp [BForm.andList, BForm.size]
  | e :: es, h => by
      have h1 := h e List.mem_cons_self
      have h2 := BForm.size_andList_le B es (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
      simp only [BForm.andList, BForm.size, List.length_cons]
      rw [Nat.add_mul]; omega

/-- Uniform size bound for `orList`. -/
theorem BForm.size_orList_le {m : Nat} (B : Nat) (es : List (BForm m))
    (h : ∀ e ∈ es, e.size ≤ B) : (BForm.orList es).size ≤ es.length * (B + 2) + 2 := by
  have := BForm.size_andList_le (B + 1) (es.map BForm.neg) (fun e he => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    have := h e' he'; simp only [BForm.size]; omega)
  have e2 : B + 1 + 1 = B + 2 := rfl
  rw [e2] at this
  simp only [BForm.orList, BForm.size, List.length_map] at this ⊢; omega

/-- `orList` size over a cons. -/
theorem BForm.size_orList_cons {m : Nat} (e : BForm m) (es : List (BForm m)) :
    (BForm.orList (e :: es)).size = (BForm.orList es).size + e.size + 2 := by
  simp only [BForm.orList, List.map_cons, BForm.andList, BForm.size]; omega

/-- Size of the resolution axiom check. -/
theorem resAxiomF_size {n : Nat} : ∀ τ : CNF n, (resAxiomF τ).size ≤ 3 * cnfSize τ + 2
  | [] => by simp [resAxiomF, BForm.orList, BForm.andList, BForm.size, cnfSize]
  | c :: cs => by
      have ih := resAxiomF_size cs
      have hc : (BForm.andList (c.map fun l => (BForm.leaf (litIdx l) : BForm (n + n)))).size ≤
          2 * c.length + 1 := by
        have := BForm.size_andList_le 1 (c.map fun l => (BForm.leaf (litIdx l) : BForm (n + n)))
          (fun e he => by obtain ⟨l, -, rfl⟩ := List.mem_map.mp he; simp [BForm.size])
        simp only [List.length_map] at this; omega
      simp only [resAxiomF, List.map_cons] at ih ⊢
      rw [BForm.size_orList_cons]
      simp only [cnfSize]; omega

/-- Size of the resolution final check. -/
theorem resFinalF_size (n : Nat) : (resFinalF n).size ≤ 6 * n + 1 := by
  have := BForm.size_andList_le 2 ((List.finRange (n + n)).map fun i =>
    (BForm.neg (BForm.leaf i) : BForm (n + n)))
    (fun e he => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp he; simp [BForm.size])
  simp only [List.length_map, List.length_finRange] at this
  unfold resFinalF; omega

/-- Size of the resolution rule check. -/
theorem resRuleF_size (n : Nat) : (resRuleF n).size ≤ 20 * (n + 2) * (n + 2) := by
  have hpos : ∀ v u : Fin n, (resPosF v u).size ≤ 6 := fun v u => by
    unfold resPosF; split <;> simp [BForm.size, BForm.or]
  have hneg : ∀ v u : Fin n, (resNegF v u).size ≤ 6 := fun v u => by
    unfold resNegF; split <;> simp [BForm.size, BForm.or]
  have hterm : ∀ v : Fin n, (resTerm v).size ≤ (2 + n + n) * 9 + 1 := fun v => by
    have := BForm.size_andList_le 8 ([.leaf (blk1 (posIdx v)), .leaf (blk2 (negIdx v))] ++
      ((List.finRange n).map fun u => .iff (.leaf (blk0 (posIdx u))) (resPosF v u)) ++
      ((List.finRange n).map fun u => .iff (.leaf (blk0 (negIdx u))) (resNegF v u))) (by
        intro e he
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map,
          List.mem_finRange, true_and] at he
        rcases he with ((rfl | rfl) | ⟨u, rfl⟩) | ⟨u, rfl⟩
        · simp [BForm.size]
        · simp [BForm.size]
        · have := hpos v u; simp only [BForm.size]; omega
        · have := hneg v u; simp only [BForm.size]; omega)
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_finRange] at this
    unfold resTerm; omega
  have := BForm.size_orList_le ((2 + n + n) * 9 + 1) ((List.finRange n).map resTerm) (by
    intro e he; obtain ⟨v, -, rfl⟩ := List.mem_map.mp he; exact hterm v)
  simp only [List.length_map, List.length_finRange] at this
  unfold resRuleF
  have h2 : n * ((2 + n + n) * 9 + 1 + 2) + 2 ≤ 20 * (n + 2) * (n + 2) := by
    have : n * ((2 + n + n) * 9 + 1 + 2) = 18 * n * n + 21 * n := by ring
    rw [this]; nlinarith
  omega

/-- **The resolution format `resFormat`:** lines are clauses over the variables of `τ`, encoded
by `2 * n` occurrence bits; axioms are weakenings of clauses of `τ`; inferences are resolution
steps with exact resolvent on an existentially chosen pivot; final lines are the empty clause.
Tree-like and DAG-like resolution correspond to the shapes `Shape.tree` and `Shape.dag`. -/
def resFormat : LocalFormat where
  width := fun {n} _ => n + n
  Holds := fun {_} _ a x => clauseHolds a x = true
  axiomF := fun τ => resAxiomF τ
  ruleF := fun {n} _ => resRuleF n
  finalF := fun {n} _ => resFinalF n
  axiom_sound := fun τ a ha x hx => resAxiomF_sound τ a ha x hx
  rule_sound := fun _ a _ x y z hr hy hz => resRuleF_sound a x y z hr hy hz
  final_sound := fun _ a x hx h => by rw [resFinalF_sound a x hx] at h; cases h
  fsize := ⟨40, 2, fun {n} τ => by
    have h1 := resAxiomF_size τ
    have h2 := resRuleF_size n
    have h3 := resFinalF_size n
    show n + n + (resAxiomF τ).size + (resRuleF n).size + (resFinalF n).size ≤ _
    have : (n + 2) * (n + 2) ≤ (cnfSize τ + n + 2) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    have h4 : cnfSize τ ≤ (cnfSize τ + n + 2) ^ 2 := by
      rw [Nat.pow_two]; nlinarith
    nlinarith⟩

/-- Implicit DAG-like resolution with certificates in `Q`: `[DAGRes, Q]`. -/
def iResSystem (Q : CNFProofSystem) : CNFProofSystem := implicitSystem resFormat Q .dag

/-- Implicit tree-like resolution with certificates in `Q`: `[TreeRes, Q]`. -/
def iTreeResSystem (Q : CNFProofSystem) : CNFProofSystem := implicitSystem resFormat Q .tree

/-! ## Section 8: Size Bounds and Monotonicity -/

/-- `wiresClause` never produces more literals than wires. -/
theorem wiresClause_length {N : Nat} :
    ∀ (ws : List Wire) {c : Clause N}, wiresClause N ws = some c → c.length ≤ ws.length
  | [], c, h => by simp only [wiresClause, Option.some.injEq] at h; subst h; simp
  | .const true :: _, c, h => by simp [wiresClause] at h
  | .const false :: ws, c, h => by
      simp only [wiresClause] at h
      have := wiresClause_length ws h; simp only [List.length_cons]; omega
  | .var i p :: ws, c, h => by
      simp only [wiresClause] at h
      by_cases hi : i < N
      · simp only [hi, ↓reduceDIte] at h
        obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h
        have := wiresClause_length ws hc'; simp only [List.length_cons]; omega
      · simp only [hi, ↓reduceDIte] at h; cases h

/-- Size of a `filterMap id` CNF of short clauses. -/
theorem cnfSize_filterMap_le {N : Nat} (b : Nat) :
    ∀ (os : List (Option (Clause N))), (∀ c, some c ∈ os → c.length ≤ b) →
      cnfSize (os.filterMap id) ≤ os.length * (b + 1)
  | [], _ => by simp [cnfSize]
  | none :: os, h => by
      have := cnfSize_filterMap_le b os (fun c hc => h c (List.mem_cons_of_mem _ hc))
      have e : List.filterMap id (none :: os) = List.filterMap id os := rfl
      rw [e, List.length_cons, Nat.add_mul]; omega
  | some c :: os, h => by
      have h1 := h c List.mem_cons_self
      have := cnfSize_filterMap_le b os (fun c hc => h c (List.mem_cons_of_mem _ hc))
      have e : List.filterMap id (some c :: os) = c :: List.filterMap id os := rfl
      rw [e, List.length_cons, Nat.add_mul, cnfSize]; omega

/-- Each gate contributes at most `12` to the size of the Tseitin CNF. -/
theorem cnfSize_tseitinCNF {N : Nat} :
    ∀ (pos : Nat) (gs : List Gate), cnfSize (tseitinCNF N pos gs) ≤ 12 * gs.length
  | _, [] => by simp [tseitinCNF, cnfSize]
  | pos, g :: gs => by
      have ih := cnfSize_tseitinCNF (N := N) (pos + 1) gs
      have hg : cnfSize (gateCNF N pos g) ≤ 12 := by
        have := cnfSize_filterMap_le (N := N) 3 [ wiresClause N [(Wire.var pos true).neg, g.1.clamp pos]
          , wiresClause N [(Wire.var pos true).neg, g.2.clamp pos]
          , wiresClause N [Wire.var pos true, (g.1.clamp pos).neg, (g.2.clamp pos).neg] ] (by
            intro c hc
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
            rcases hc with hc | hc | hc <;> have := wiresClause_length _ hc.symm <;>
              simp only [List.length_cons, List.length_nil] at this <;> omega)
        simpa [gateCNF] using this
      rw [tseitinCNF, cnfSize_append]; simp only [List.length_cons]; omega

/-- Size of a certificate CNF: at most `12` per gate plus `2`. -/
theorem cnfSize_certCNF (k : Nat) (gs : List Gate) (out : Wire) :
    cnfSize (certCNF k gs out) ≤ 12 * gs.length + 2 := by
  rw [certCNF, cnfSize_append]
  have h1 := cnfSize_tseitinCNF (N := k + gs.length) k gs
  cases hc : wiresClause (k + gs.length) [out.neg] with
  | none => simp [Option.toList, cnfSize]; omega
  | some c =>
      have := wiresClause_length _ hc
      simp only [List.length_cons, List.length_nil] at this
      simp only [Option.toList, cnfSize]; omega

/-- Gate count of a layer circuit, given a bound `M` on the gate counts of all generators. -/
theorem layerCircuit_length (P : LocalFormat) {n : Nat} (τ : CNF n) (k L : Nat)
    (gens : Fin (L + 1) → Gen k (P.width τ)) (t : Fin (L + 1)) (M : Nat)
    (hM : ∀ t', (gens t').gates.length ≤ M) :
    (layerCircuit P τ k L gens t).1.length ≤
      3 * M + 3 * ((P.axiomF τ).size + (P.ruleF τ).size + (P.finalF τ).size + 6) := by
  have hf0 := layerForm_size P τ (decide (t.val = 0)) false
  have hf1 := layerForm_size P τ (decide (t.val = 0)) true
  have hC := hM t
  unfold layerCircuit
  by_cases h : t.val < L
  · simp only [h, ↓reduceDIte, List.length_append, Gen.instGates_length]
    have hD := hM ⟨t.val + 1, by omega⟩
    refine Nat.le_trans (Nat.add_le_add_left (compile_length _ _ _) _) ?_
    omega
  · simp only [h, ↓reduceDIte, List.length_append, Gen.instGates_length]
    refine Nat.le_trans (Nat.add_le_add_left (compile_length _ _ _) _) ?_
    omega

/-- A member's value is at most the sum of a mapped list. -/
theorem le_sum_map_of_mem {α : Type} (f : α → Nat) {x : α} :
    ∀ {l : List α}, x ∈ l → f x ≤ (l.map f).sum
  | _ :: _, List.Mem.head _ => by simp only [List.map_cons, List.sum_cons]; omega
  | _ :: _, List.Mem.tail _ h => by
      have := le_sum_map_of_mem f h; simp only [List.map_cons, List.sum_cons]; omega

/-- A sum of uniformly bounded values. -/
theorem sum_map_le_length_mul {α : Type} (f : α → Nat) (B : Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B
  | [], _ => by simp
  | x :: l, h => by
      have h1 := h x List.mem_cons_self
      have := sum_map_le_length_mul f B l (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- Finite dependent choice over `Fin m` (constructive). -/
theorem fin_choice {m : Nat} {β : Fin m → Type} {R : ∀ t, β t → Prop}
    (h : ∀ t, ∃ x, R t x) : ∃ f : ∀ t, β t, ∀ t, R t (f t) := by
  induction m with
  | zero => exact ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
  | succ m ih =>
      obtain ⟨x0, hx0⟩ := h 0
      obtain ⟨g, hg⟩ := @ih (fun t => β t.succ) (fun t => R t.succ) (fun t => h t.succ)
      refine ⟨Fin.cons x0 g, fun t => ?_⟩
      refine Fin.cases ?_ (fun i => ?_) t
      · simpa using hx0
      · simpa using hg i

/-- The generator of each layer is no larger than the whole implicit proof. -/
theorem ImplicitProof.gen_size_le {P : LocalFormat} {Q : CNFProofSystem} {shape : Shape}
    {n : Nat} {τ : CNF n} (π : ImplicitProof P Q shape τ) (t : Fin (π.L + 1)) :
    (π.gens t).size + Q.size (π.certs t) ≤ π.size := by
  have := le_sum_map_of_mem (fun t => (π.gens t).size + Q.size (π.certs t))
    (List.mem_finRange t)
  unfold ImplicitProof.size; omega

/-- Each layer's certificate CNF (with its variable count) is linear in the proof size and the
size of the format's check formulas. -/
theorem ImplicitProof.cert_size_le {P : LocalFormat} {Q : CNFProofSystem} {shape : Shape}
    {n : Nat} {τ : CNF n} (π : ImplicitProof P Q shape τ) (t : Fin (π.L + 1)) :
    Q.size (π.certs t) + cnfSize (layerCert P τ π.k π.L π.gens t) +
      (π.k + (layerCircuit P τ π.k π.L π.gens t).1.length) + 2 ≤
      200 * (π.size + (P.axiomF τ).size + (P.ruleF τ).size + (P.finalF τ).size + 2) := by
  have h1 := π.gen_size_le t
  have hM : ∀ t', (π.gens t').gates.length ≤ π.size := fun t' => by
    have := π.gen_size_le t'
    have : (π.gens t').gates.length ≤ (π.gens t').size := by unfold Gen.size; omega
    omega
  have h2 := layerCircuit_length P τ π.k π.L π.gens t π.size hM
  have h3 : cnfSize (layerCert P τ π.k π.L π.gens t) ≤
      12 * (layerCircuit P τ π.k π.L π.gens t).1.length + 2 := cnfSize_certCNF _ _ _
  have hk : π.k ≤ π.size := by unfold ImplicitProof.size; omega
  omega

/-- Polynomial arithmetic: `X ≤ (c + 3) * S ^ (d + 1)` when `X ≤ S + c * S ^ d + 2` and `S ≥ 1`. -/
theorem poly_absorb {S c d : Nat} (hS : 1 ≤ S) : S + c * S ^ d + 2 ≤ (c + 3) * S ^ (d + 1) := by
  have h1 : S ≤ S ^ (d + 1) := by
    calc S = S ^ 1 := (Nat.pow_one S).symm
      _ ≤ S ^ (d + 1) := Nat.pow_le_pow_right hS (by omega)
  have h2 : S ^ d ≤ S ^ (d + 1) := Nat.pow_le_pow_right hS (by omega)
  have h3 : 1 ≤ S ^ (d + 1) := Nat.one_le_pow _ _ hS
  have h4 : c * S ^ d ≤ c * S ^ (d + 1) := Nat.mul_le_mul_left c h2
  rw [Nat.add_mul]
  omega

/-- **Monotonicity in the certificate system (`implicit_mono_cert`):** if `Q₂` `p`-simulates
`Q₁`, then `[P, Q₂]` `p`-simulates `[P, Q₁]` (for either shape), by translating every layer
certificate. -/
theorem implicit_mono_cert (P : LocalFormat) {Q₁ Q₂ : CNFProofSystem} (shape : Shape)
    (h : PSimulates Q₂ Q₁) : PSimulates (implicitSystem P Q₂ shape) (implicitSystem P Q₁ shape) := by
  obtain ⟨c, d, hsim⟩ := h
  obtain ⟨cP, dP, hP⟩ := P.fsize
  refine ⟨(1 + c * 200 ^ d) * (200 * cP + 603) ^ (d + 1), (dP + 1) * (d + 1), fun {n τ} π => ?_⟩
  change ImplicitProof P Q₁ shape τ at π
  have hch := fin_choice (β := fun t => Q₂.Proof (layerCert P τ π.k π.L π.gens t))
    (R := fun t π' => Q₂.size π' ≤ c * (Q₁.size (π.certs t) +
      cnfSize (layerCert P τ π.k π.L π.gens t) + (π.k + (layerCircuit P τ π.k π.L π.gens t).1.length) +
        2) ^ d) (fun t => hsim (π.certs t))
  obtain ⟨certs', hcerts'⟩ := hch
  refine ⟨⟨π.k, π.L, π.gens, π.shapeOK, certs'⟩, ?_⟩
  change ImplicitProof.size ⟨π.k, π.L, π.gens, π.shapeOK, certs'⟩ ≤ _
  set S := π.size + cnfSize τ + n + 2 with hS
  have hfP := hP τ
  set Fτ := (P.axiomF τ).size + (P.ruleF τ).size + (P.finalF τ).size
  set X := π.size + Fτ + 2 with hX
  have hS1 : 1 ≤ S := by omega
  have hXS : X ≤ (cP + 3) * S ^ (dP + 1) := by
    have hT : cnfSize τ + n + 2 ≤ S := by omega
    have hFτ : Fτ ≤ cP * S ^ dP := by
      have : (cnfSize τ + n + 2) ^ dP ≤ S ^ dP := Nat.pow_le_pow_left hT dP
      have := Nat.mul_le_mul_left cP this
      omega
    have := poly_absorb (c := cP) (d := dP) hS1
    have : π.size ≤ S := by omega
    omega
  have hcert : ∀ t, Q₂.size (certs' t) ≤ c * (200 * X) ^ d := by
    intro t
    refine Nat.le_trans (hcerts' t) (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d))
    have := π.cert_size_le t
    omega
  have hsum : ((List.finRange (π.L + 1)).map fun t => (π.gens t).size + Q₂.size (certs' t)).sum ≤
      ((List.finRange (π.L + 1)).map fun t => (π.gens t).size).sum +
        (π.L + 1) * (c * (200 * X) ^ d) := by
    rw [List.sum_map_add]
    have := sum_map_le_length_mul (fun t => Q₂.size (certs' t)) (c * (200 * X) ^ d)
      (List.finRange (π.L + 1)) (fun t _ => hcert t)
    simp only [List.length_finRange] at this
    omega
  have hgsum : ((List.finRange (π.L + 1)).map fun t => (π.gens t).size).sum ≤ π.size := by
    have : ((List.finRange (π.L + 1)).map fun t => (π.gens t).size).sum ≤
        ((List.finRange (π.L + 1)).map fun t => (π.gens t).size + Q₁.size (π.certs t)).sum := by
      rw [List.sum_map_add]; omega
    unfold ImplicitProof.size; omega
  have hL : π.L + 1 ≤ X := by unfold ImplicitProof.size at hX; omega
  have hk2 : π.k + π.L + 1 + ((List.finRange (π.L + 1)).map fun t => (π.gens t).size).sum ≤
      π.size := by
    unfold ImplicitProof.size; rw [List.sum_map_add]; omega
  have hsz : ImplicitProof.size ⟨π.k, π.L, π.gens, π.shapeOK, certs'⟩ ≤
      X + X * (c * (200 * X) ^ d) := by
    have := Nat.mul_le_mul_right (c * (200 * X) ^ d) hL
    unfold ImplicitProof.size
    simp only at hsum ⊢
    omega
  have hX1 : 1 ≤ X := by omega
  have hpow : (200 * X) ^ d ≤ 200 ^ d * X ^ d := by rw [Nat.mul_pow]
  have hfin : X + X * (c * (200 * X) ^ d) ≤ (1 + c * 200 ^ d) * X ^ (d + 1) := by
    have hXd : X ≤ X ^ (d + 1) := by
      calc X = X ^ 1 := (Nat.pow_one X).symm
        _ ≤ X ^ (d + 1) := Nat.pow_le_pow_right hX1 (by omega)
    have : X * (c * (200 * X) ^ d) ≤ c * 200 ^ d * X ^ (d + 1) := by
      calc X * (c * (200 * X) ^ d) ≤ X * (c * (200 ^ d * X ^ d)) :=
            Nat.mul_le_mul_left X (Nat.mul_le_mul_left c hpow)
        _ = c * 200 ^ d * X ^ (d + 1) := by rw [Nat.pow_succ]; ring
    have e : (1 + c * 200 ^ d) * X ^ (d + 1) = X ^ (d + 1) + c * 200 ^ d * X ^ (d + 1) := by ring
    omega
  have hXpow : X ^ (d + 1) ≤ (200 * cP + 603) ^ (d + 1) * S ^ ((dP + 1) * (d + 1)) := by
    have : X ≤ (200 * cP + 603) * S ^ (dP + 1) := by
      have : (cP + 3) * S ^ (dP + 1) ≤ (200 * cP + 603) * S ^ (dP + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    calc X ^ (d + 1) ≤ ((200 * cP + 603) * S ^ (dP + 1)) ^ (d + 1) := Nat.pow_le_pow_left this _
      _ = (200 * cP + 603) ^ (d + 1) * S ^ ((dP + 1) * (d + 1)) := by
          rw [Nat.mul_pow, ← Nat.pow_mul]
  calc ImplicitProof.size ⟨π.k, π.L, π.gens, π.shapeOK, certs'⟩
      ≤ (1 + c * 200 ^ d) * X ^ (d + 1) := Nat.le_trans hsz hfin
    _ ≤ (1 + c * 200 ^ d) * ((200 * cP + 603) ^ (d + 1) * S ^ ((dP + 1) * (d + 1))) :=
        Nat.mul_le_mul_left _ hXpow
    _ = (1 + c * 200 ^ d) * (200 * cP + 603) ^ (d + 1) * S ^ ((dP + 1) * (d + 1)) := by ring

/-- **Tree-shaped implicit proofs are DAG-shaped implicit proofs** (no size change). -/
def ImplicitProof.toDag {P : LocalFormat} {Q : CNFProofSystem} {n : Nat} {τ : CNF n}
    (π : ImplicitProof P Q .tree τ) : ImplicitProof P Q .dag τ :=
  ⟨π.k, π.L, π.gens, (fun h => by cases h), π.certs⟩

/-- `[P, Q]` with DAG shape `p`-simulates `[P, Q]` with tree shape. -/
theorem implicit_tree_le_dag (P : LocalFormat) (Q : CNFProofSystem) :
    PSimulates (implicitSystem P Q .dag) (implicitSystem P Q .tree) := by
  refine ⟨1, 1, fun {_ _} π => ⟨ImplicitProof.toDag π, ?_⟩⟩
  have e : (implicitSystem P Q .dag).size (ImplicitProof.toDag π) =
      (implicitSystem P Q .tree).size π := rfl
  rw [e, Nat.pow_one, Nat.one_mul]; omega

/-- `p`-simulation is transitive. -/
theorem pSimulates_trans {A B C : CNFProofSystem} (hAB : PSimulates A B) (hBC : PSimulates B C) :
    PSimulates A C := by
  obtain ⟨c₁, k₁, h₁⟩ := hAB
  obtain ⟨c₂, k₂, h₂⟩ := hBC
  refine ⟨c₁ * (c₂ + 1) ^ k₁, k₂ * k₁ + k₁, fun {n cnf} π => ?_⟩
  obtain ⟨ρ₂, hρ₂⟩ := h₂ π
  obtain ⟨ρ₁, hρ₁⟩ := h₁ ρ₂
  refine ⟨ρ₁, Nat.le_trans hρ₁ ?_⟩
  set T := C.size π + cnfSize cnf + n + 2
  have hT : 1 ≤ T := by omega
  have hB : B.size ρ₂ + cnfSize cnf + n + 2 ≤ (c₂ + 1) * T ^ (k₂ + 1) := by
    have h1 : T ≤ T ^ (k₂ + 1) := by
      calc T = T ^ 1 := (Nat.pow_one T).symm
        _ ≤ T ^ (k₂ + 1) := Nat.pow_le_pow_right hT (by omega)
    have h2 : T ^ k₂ ≤ T ^ (k₂ + 1) := Nat.pow_le_pow_right hT (by omega)
    have h3 : c₂ * T ^ k₂ ≤ c₂ * T ^ (k₂ + 1) := Nat.mul_le_mul_left _ h2
    rw [Nat.add_mul, Nat.one_mul]; omega
  calc c₁ * (B.size ρ₂ + cnfSize cnf + n + 2) ^ k₁
      ≤ c₁ * ((c₂ + 1) * T ^ (k₂ + 1)) ^ k₁ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB _)
    _ = c₁ * (c₂ + 1) ^ k₁ * T ^ (k₂ * k₁ + k₁) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.add_mul, Nat.one_mul]; ring

end PNP.ImplicitProofs
