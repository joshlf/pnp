/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneAlgebraicCore
import PNP.MonotoneKWAndRazborovBarrier
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness
import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Jerrum–Snir & Valiant Monotone Algebraic Separations (`mVP ⊊ mVNP` & `mVP ⊊ VP`)

This module proves unconditional exponential lower bounds for monotone algebraic
circuits and establishes both fundamental separations of monotone algebraic
complexity theory—`mVP ⊊ mVNP` via the Permanent polynomial (Jerrum–Snir 1982)
and `mVP ⊊ VP` via the Directed Spanning Arborescence polynomial computed with
subtraction by Bird's division-free determinant algorithm and Tutte's Directed
Matrix-Tree Theorem (Valiant 1980; Jerrum–Snir 1982)—culminating in a unified
synthesis contrasting Boolean and algebraic monotone vs. general complexity:

1. **Verified Expression-Over-Wires DAG Compilers (`MonoExpr`, `GenWireExpr`):**
   - Compiles monotone algebraic formulas `MonoExpr N` into `MonotoneAlgCirc N`
     and general algebraic expressions `GenWireExpr R N` over existing DAG wire
     handles into `GenAlgCirc R N`, preserving topological `WellFormed`ness,
     exact gate counts, and ring/semiring evaluations while enabling wire reuse
     across matrix-recurrence layers.

2. **Theorem 2 — Jerrum–Snir Permanent Lower Bound & `mVP ⊊ mVNP`:**
   - Defines `permFamily` (`permSupport n`, matching `Matrix.permanent`) and proves
     permutation rectangle invariance (`perm_rect_card_le`): in any nonempty
     product rectangle `minkowskiSum A B ⊆ permSupport n` with `A` homogeneous of
     degree `k`, every `a ∈ A` shares the same `k`-row set `R₁` and `k`-column
     set `C₁`, forcing `(minkowskiSum A B).card ≤ k! * (n - k)!`.
   - Proves `n.choose ⌈n / 3⌉ ≤ 2 * C.size * n` and `2 ^ ⌈n / 3⌉ ≤ 2 * C.size * n`
     for every `n ≥ 2` and every well-formed `MonotoneAlgCirc (n * n)` agreeing
     with `Permanent` on `Int` inputs (`perm_monotone_exp_lower_bound`), plus an
     explicit `O(n ^ 3)` monotone hypercube verifier circuit proving
     `permFamily ∈ mVNP` and `mvp_strict_subset_mvnp` (`mVP ⊊ mVNP`).

3. **Theorem 3 — Exponential Power of Subtraction (`mVP ⊊ VP`):**
   - Compiles Bird's (2011) `O(n ^ 4)` division-free determinant recurrence
     (`BirdDet.Spec.birdDet`, equal to `Matrix.det` by `BirdDet.birdDetSpec_eq_det`)
     into `GenAlgCirc` (`compileBirdDet_spec`, `birdDetCirc_spec`).
   - Proves Tutte's Directed Matrix-Tree Theorem (`det_reducedDirLaplacian_eq_arb`)
     for rooted spanning arborescences on `K_{n + 1}` and evaluates the all-ones
     Laplacian determinant `(n + 1) ^ (n - 1)` (`card_arborescenceSupport`),
     placing `arborescenceFamily ∈ VP` via `O(n ^ 4)` general gates with subtraction.
   - Proves a pure-`Nat` AM-GM inequality (`nat_am_gm`) and Jerrum–Snir's
     cross-reachability 2-cycle exclusion bound (`arb_rect_card_bound`):
     `n ^ n * (minkowskiSum A B).card ≤ (n ^ 2 - k * (n - k)) ^ n`, yielding
     `2 ^ (n / 3) ≤ 2 * n ^ 2 * C.size` for every monotone circuit computing
     `arborescenceFamily` (`arborescence_monotone_exp_lower_bound`) and
     `mvp_strict_subset_vp` (`mVP ⊊ VP`).

4. **Theorem 4 — Boolean vs. Algebraic Monotone Complexity Synthesis:**
   - Contrasts Boolean monotone circuit lower bounds (`CLIQUE` via Razborov–Alon–Boppana
     and `PARITY` via negation sensitivity in `PNP.MonotoneKWAndRazborovBarrier`)
     against algebraic monotone lower bounds (`Permanent ∉ mVP`, `mVP ⊊ mVNP`, and
     the exponential cancellation speedup `arborescenceFamily ∈ VP \ mVP`).
-/

namespace PNP.JerrumSnirMonotoneSeparations

open scoped BigOperators
open PNP.MonotoneAlgebraicCore

/-! ## Section 1: Verified Expression-Over-Wires DAG Compilers -/

/-- Topological validity invariant for a gate list in `MonotoneAlgCirc N`. -/
def MonoGatesWF {N : Nat} (gs : List (MonoAlgGate N)) : Prop :=
  ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true

/-- Topological validity invariant for a gate list in `GenAlgCirc R N`. -/
def GenGatesWF {R : Type*} {N : Nat} (gs : List (GenAlgGate R N)) : Prop :=
  ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true

private theorem evalMonoAlgGates_append {N : Nat} {S : Type*} [Semiring S]
    (x : Fin N → S) (gs₁ gs₂ : List (MonoAlgGate N)) (acc : List S) :
    evalMonoAlgGates x (gs₁ ++ gs₂) acc =
      evalMonoAlgGates x gs₂ (evalMonoAlgGates x gs₁ acc) :=
  List.foldl_append

private theorem evalMonoAlgGates_length {N : Nat} {S : Type*} [Semiring S] :
    ∀ (x : Fin N → S) (gs : List (MonoAlgGate N)) (acc : List S),
      (evalMonoAlgGates x gs acc).length = acc.length + gs.length
  | _, [], acc => by simp [evalMonoAlgGates]
  | x, g :: gs, acc => by
      have hcons : evalMonoAlgGates x (g :: gs) acc =
          evalMonoAlgGates x gs (acc ++ [g.eval x acc]) := rfl
      rw [hcons, evalMonoAlgGates_length x gs (acc ++ [g.eval x acc])]
      simp; omega

private theorem evalMonoAlgGates_prefix_getD {N : Nat} {S : Type*} [Semiring S] :
    ∀ (x : Fin N → S) (gs : List (MonoAlgGate N)) (acc : List S) (idx : Nat),
      idx < acc.length →
      (evalMonoAlgGates x gs acc).getD idx 0 = acc.getD idx 0
  | _, [], _, _, _ => rfl
  | x, g :: gs, acc, idx, hidx => by
      have hcons : evalMonoAlgGates x (g :: gs) acc =
          evalMonoAlgGates x gs (acc ++ [g.eval x acc]) := rfl
      have hidx' : idx < (acc ++ [g.eval x acc]).length := by simp; omega
      rw [hcons, evalMonoAlgGates_prefix_getD x gs (acc ++ [g.eval x acc]) idx hidx',
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hidx]

/-- Valid monotone wires evaluate identically after appending any suffix `ext` of gates. -/
theorem monoWire_eval_append {N : Nat} {S : Type*} [Semiring S]
    (x : Fin N → S) (gs ext : List (MonoAlgGate N))
    {w : MonoAlgWire N} (hw : w.valid gs.length = true) :
    w.eval x (evalMonoAlgGates x (gs ++ ext) []) =
      w.eval x (evalMonoAlgGates x gs []) := by
  cases w with
  | const _ => rfl
  | var _ => rfl
  | gate idx =>
      have hlt : idx < gs.length := of_decide_eq_true hw
      have hlen : (evalMonoAlgGates x gs []).length = gs.length := by
        rw [evalMonoAlgGates_length]; simp
      have hlt' : idx < (evalMonoAlgGates x gs []).length := by omega
      rw [evalMonoAlgGates_append]
      exact evalMonoAlgGates_prefix_getD x ext (evalMonoAlgGates x gs []) idx hlt'

/-- Valid monotone wires remain valid under gate-list extension `b₁ ≤ b₂`. -/
theorem monoWire_valid_mono {N : Nat} {b₁ b₂ : Nat} (hb : b₁ ≤ b₂)
    {w : MonoAlgWire N} (hw : w.valid b₁ = true) : w.valid b₂ = true := by
  cases w with
  | const _ => rfl
  | var _ => rfl
  | gate idx =>
      simp only [MonoAlgWire.valid, decide_eq_true_eq] at hw ⊢
      omega

/-- Append a single `MonoAlgGate` to `gs` and return the new gate list and output wire. -/
def emitMonoGate {N : Nat} (gs : List (MonoAlgGate N)) (g : MonoAlgGate N) :
    List (MonoAlgGate N) × MonoAlgWire N :=
  (gs ++ [g], .gate gs.length)

private theorem emitMonoGate_spec {N : Nat} (gs : List (MonoAlgGate N)) (g : MonoAlgGate N)
    (hWF : MonoGatesWF gs) (hg : g.valid gs.length = true) :
    MonoGatesWF (emitMonoGate gs g).1 ∧
      (emitMonoGate gs g).1.length = gs.length + 1 ∧
      (emitMonoGate gs g).2.valid (emitMonoGate gs g).1.length = true ∧
      ∀ {S : Type*} [Semiring S] (x : Fin N → S),
        (emitMonoGate gs g).2.eval x (evalMonoAlgGates x (emitMonoGate gs g).1 []) =
          g.eval x (evalMonoAlgGates x gs []) := by
  dsimp only [emitMonoGate]
  refine ⟨?_, by simp, by simp [MonoAlgWire.valid], ?_⟩
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < gs.length
    · rw [List.getElem_append_left hlt]
      exact hWF i hlt
    · have heq : i = gs.length := by omega
      subst heq
      simp [hg]
  · intro S _ x
    rw [evalMonoAlgGates_append]
    have hstep : evalMonoAlgGates x [g] (evalMonoAlgGates x gs []) =
        evalMonoAlgGates x gs [] ++ [g.eval x (evalMonoAlgGates x gs [])] := rfl
    rw [hstep]
    let vals := evalMonoAlgGates x gs []
    have hlen : vals.length = gs.length := by
      dsimp [vals]; rw [evalMonoAlgGates_length]; simp
    simp only [MonoAlgWire.eval, ← hlen, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (Nat.le_refl vals.length)]
    simp

/-- Algebraic expression tree for building monotone circuits without manual index tracking. -/
inductive MonoExpr (N : Nat) where
  | const (c : Nat)
  | var (i : Fin N)
  | add (l r : MonoExpr N)
  | mul (l r : MonoExpr N)

namespace MonoExpr

/-- Number of `{add, mul}` gates emitted when compiling a `MonoExpr`. -/
def gateCount {N : Nat} : MonoExpr N → Nat
  | .const _ => 0
  | .var _ => 0
  | .add l r => l.gateCount + r.gateCount + 1
  | .mul l r => l.gateCount + r.gateCount + 1

/-- Direct semiring evaluation of a `MonoExpr`. -/
def eval {N : Nat} {S : Type*} [Semiring S] (x : Fin N → S) : MonoExpr N → S
  | .const c => (c : S)
  | .var i => x i
  | .add l r => l.eval x + r.eval x
  | .mul l r => l.eval x * r.eval x

/-- Compile a `MonoExpr N` onto an existing gate list `gs`. -/
def compile {N : Nat} (gs : List (MonoAlgGate N)) :
    MonoExpr N → List (MonoAlgGate N) × MonoAlgWire N
  | .const c => (gs, .const c)
  | .var i => (gs, .var i)
  | .add l r =>
      let s₁ := l.compile gs
      let s₂ := r.compile s₁.1
      emitMonoGate s₂.1 (.add s₁.2 s₂.2)
  | .mul l r =>
      let s₁ := l.compile gs
      let s₂ := r.compile s₁.1
      emitMonoGate s₂.1 (.mul s₁.2 s₂.2)

/-- Compile a `MonoExpr N` into a standalone `MonotoneAlgCirc N`. -/
def toCirc {N : Nat} (e : MonoExpr N) : MonotoneAlgCirc N :=
  let (gs, out) := e.compile []
  { gates := gs, output := out }

private theorem compile_spec {N : Nat} :
    ∀ (e : MonoExpr N) (gs : List (MonoAlgGate N)),
      MonoGatesWF gs →
      MonoGatesWF (e.compile gs).1 ∧
        (e.compile gs).1.length = gs.length + e.gateCount ∧
        (∃ ext, (e.compile gs).1 = gs ++ ext) ∧
        (e.compile gs).2.valid (e.compile gs).1.length = true ∧
        ∀ {S : Type*} [Semiring S] (x : Fin N → S),
          (e.compile gs).2.eval x (evalMonoAlgGates x (e.compile gs).1 []) = e.eval x
  | .const c, gs, hWF =>
      ⟨hWF, by simp [compile, gateCount], ⟨[], by simp [compile]⟩, rfl, fun _ => rfl⟩
  | .var i, gs, hWF =>
      ⟨hWF, by simp [compile, gateCount], ⟨[], by simp [compile]⟩, rfl, fun _ => rfl⟩
  | .add l r, gs, hWF => by
      obtain ⟨hWF₁, hlen₁, ⟨ext₁, hext₁⟩, hv₁, hev₁⟩ := compile_spec l gs hWF
      obtain ⟨hWF₂, hlen₂, ⟨ext₂, hext₂⟩, hv₂, hev₂⟩ := compile_spec r (l.compile gs).1 hWF₁
      have hv₁' : (l.compile gs).2.valid (r.compile (l.compile gs).1).1.length = true :=
        monoWire_valid_mono (by omega) hv₁
      have hg_v : (MonoAlgGate.add (l.compile gs).2 (r.compile (l.compile gs).1).2).valid
          (r.compile (l.compile gs).1).1.length = true := by simp [MonoAlgGate.valid, hv₁', hv₂]
      obtain ⟨hWF₃, hlen₃, hv₃, hev₃⟩ := emitMonoGate_spec (r.compile (l.compile gs).1).1
        (.add (l.compile gs).2 (r.compile (l.compile gs).1).2) hWF₂ hg_v
      dsimp only [compile]
      have hlist : (r.compile (l.compile gs).1).1 = gs ++ (ext₁ ++ ext₂) := by
        rw [hext₂, hext₁, List.append_assoc]
      refine ⟨hWF₃, by simp [gateCount]; omega,
        ⟨ext₁ ++ ext₂ ++ [.add (l.compile gs).2 (r.compile (l.compile gs).1).2],
          by simp only [emitMonoGate, hlist, List.append_assoc]⟩,
        hv₃, fun x => ?_⟩
      rw [hev₃ x]
      dsimp [MonoAlgGate.eval, eval]
      rw [hext₂, monoWire_eval_append x (l.compile gs).1 ext₂ hv₁, hev₁ x, ← hext₂, hev₂ x]
  | .mul l r, gs, hWF => by
      obtain ⟨hWF₁, hlen₁, ⟨ext₁, hext₁⟩, hv₁, hev₁⟩ := compile_spec l gs hWF
      obtain ⟨hWF₂, hlen₂, ⟨ext₂, hext₂⟩, hv₂, hev₂⟩ := compile_spec r (l.compile gs).1 hWF₁
      have hv₁' : (l.compile gs).2.valid (r.compile (l.compile gs).1).1.length = true :=
        monoWire_valid_mono (by omega) hv₁
      have hg_v : (MonoAlgGate.mul (l.compile gs).2 (r.compile (l.compile gs).1).2).valid
          (r.compile (l.compile gs).1).1.length = true := by simp [MonoAlgGate.valid, hv₁', hv₂]
      obtain ⟨hWF₃, hlen₃, hv₃, hev₃⟩ := emitMonoGate_spec (r.compile (l.compile gs).1).1
        (.mul (l.compile gs).2 (r.compile (l.compile gs).1).2) hWF₂ hg_v
      dsimp only [compile]
      have hlist : (r.compile (l.compile gs).1).1 = gs ++ (ext₁ ++ ext₂) := by
        rw [hext₂, hext₁, List.append_assoc]
      refine ⟨hWF₃, by simp [gateCount]; omega,
        ⟨ext₁ ++ ext₂ ++ [.mul (l.compile gs).2 (r.compile (l.compile gs).1).2],
          by simp only [emitMonoGate, hlist, List.append_assoc]⟩,
        hv₃, fun x => ?_⟩
      rw [hev₃ x]
      dsimp [MonoAlgGate.eval, eval]
      rw [hext₂, monoWire_eval_append x (l.compile gs).1 ext₂ hv₁, hev₁ x, ← hext₂, hev₂ x]

/-- Well-formedness and gate count for `MonoExpr.toCirc`. -/
theorem toCirc_wf_size {N : Nat} (e : MonoExpr N) :
    e.toCirc.WellFormed ∧ e.toCirc.size = e.gateCount := by
  have h0 : MonoGatesWF ([] : List (MonoAlgGate N)) :=
    fun _ hi => absurd hi (Nat.not_lt_zero _)
  obtain ⟨hWF, hlen, _, hv, _⟩ := compile_spec.{0} e [] h0
  exact ⟨⟨hv, hWF⟩, by simpa [toCirc, MonotoneAlgCirc.size] using hlen⟩

/-- Universal specification for `MonoExpr.toCirc`: well-formed, exact gate count, and exact eval. -/
theorem toCirc_spec {N : Nat} (e : MonoExpr N) :
    e.toCirc.WellFormed ∧
      e.toCirc.size = e.gateCount ∧
      ∀ {S : Type*} [Semiring S] (x : Fin N → S), evalMonotone e.toCirc x = e.eval x := by
  have h0 : MonoGatesWF ([] : List (MonoAlgGate N)) :=
    fun _ hi => absurd hi (Nat.not_lt_zero _)
  obtain ⟨hWF, hlen, _, hv, hev⟩ := compile_spec e [] h0
  exact ⟨⟨hv, hWF⟩, by simpa [toCirc, MonotoneAlgCirc.size] using hlen, fun x => hev x⟩

/-- Right-nested sum of a list of `MonoExpr N` expressions (`const 0` when empty). -/
def bigSum {N : Nat} : List (MonoExpr N) → MonoExpr N
  | [] => .const 0
  | [e] => e
  | e :: u :: es => .add e (bigSum (u :: es))

/-- Evaluation and gate-count bound for `MonoExpr.bigSum`. -/
theorem bigSum_spec {N : Nat} :
    ∀ (es : List (MonoExpr N)),
      (bigSum es).gateCount ≤ (es.map gateCount).sum + es.length ∧
      ∀ {S : Type*} [Semiring S] (x : Fin N → S),
        (bigSum es).eval x = (es.map (eval x)).sum
  | [] => ⟨by simp [bigSum, gateCount], fun _ => by simp [bigSum, eval]⟩
  | [e] => ⟨by simp [bigSum], fun _ => by simp [bigSum]⟩
  | e :: u :: es => by
      obtain ⟨hcnt, hev⟩ := bigSum_spec (u :: es)
      refine ⟨?_, ?_⟩
      · simp only [bigSum, gateCount, List.map_cons, List.sum_cons, List.length_cons] at hcnt ⊢
        omega
      · intro S _ x
        simp only [bigSum, eval, hev x, List.map_cons, List.sum_cons]

/-- Right-nested product of a list of `MonoExpr N` expressions (`const 1` when empty). -/
def bigProd {N : Nat} : List (MonoExpr N) → MonoExpr N
  | [] => .const 1
  | [e] => e
  | e :: u :: es => .mul e (bigProd (u :: es))

/-- Evaluation and gate-count bound for `MonoExpr.bigProd`. -/
theorem bigProd_spec {N : Nat} :
    ∀ (es : List (MonoExpr N)),
      (bigProd es).gateCount ≤ (es.map gateCount).sum + es.length ∧
      ∀ {S : Type*} [Semiring S] (x : Fin N → S),
        (bigProd es).eval x = (es.map (eval x)).prod
  | [] => ⟨by simp [bigProd, gateCount], fun _ => by simp [bigProd, eval]⟩
  | [e] => ⟨by simp [bigProd], fun _ => by simp [bigProd]⟩
  | e :: u :: es => by
      obtain ⟨hcnt, hev⟩ := bigProd_spec (u :: es)
      refine ⟨?_, ?_⟩
      · simp only [bigProd, gateCount, List.map_cons, List.sum_cons, List.length_cons] at hcnt ⊢
        omega
      · intro S _ x
        simp only [bigProd, eval, hev x, List.map_cons, List.prod_cons]

end MonoExpr

/-! ### General Algebraic Expression-Over-Wires Compiler (`GenWireExpr`) -/

private theorem evalGenAlgGates_append {R : Type*} [Ring R] {N : Nat}
    (x : Fin N → R) (gs₁ gs₂ : List (GenAlgGate R N)) (acc : List R) :
    evalGenAlgGates x (gs₁ ++ gs₂) acc =
      evalGenAlgGates x gs₂ (evalGenAlgGates x gs₁ acc) :=
  List.foldl_append

private theorem evalGenAlgGates_length {R : Type*} [Ring R] {N : Nat} :
    ∀ (x : Fin N → R) (gs : List (GenAlgGate R N)) (acc : List R),
      (evalGenAlgGates x gs acc).length = acc.length + gs.length
  | _, [], acc => by simp [evalGenAlgGates]
  | x, g :: gs, acc => by
      have hcons : evalGenAlgGates x (g :: gs) acc =
          evalGenAlgGates x gs (acc ++ [g.eval x acc]) := rfl
      rw [hcons, evalGenAlgGates_length x gs (acc ++ [g.eval x acc])]
      simp; omega

private theorem evalGenAlgGates_prefix_getD {R : Type*} [Ring R] {N : Nat} :
    ∀ (x : Fin N → R) (gs : List (GenAlgGate R N)) (acc : List R) (idx : Nat),
      idx < acc.length →
      (evalGenAlgGates x gs acc).getD idx 0 = acc.getD idx 0
  | _, [], _, _, _ => rfl
  | x, g :: gs, acc, idx, hidx => by
      have hcons : evalGenAlgGates x (g :: gs) acc =
          evalGenAlgGates x gs (acc ++ [g.eval x acc]) := rfl
      have hidx' : idx < (acc ++ [g.eval x acc]).length := by simp; omega
      rw [hcons, evalGenAlgGates_prefix_getD x gs (acc ++ [g.eval x acc]) idx hidx',
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hidx]

/-- Valid general wires evaluate identically after appending any suffix `ext` of gates. -/
theorem genWire_eval_append {R : Type*} [Ring R] {N : Nat}
    (x : Fin N → R) (gs ext : List (GenAlgGate R N))
    {w : GenAlgWire R N} (hw : w.valid gs.length = true) :
    w.eval x (evalGenAlgGates x (gs ++ ext) []) =
      w.eval x (evalGenAlgGates x gs []) := by
  cases w with
  | const _ => rfl
  | var _ => rfl
  | gate idx =>
      have hlt : idx < gs.length := of_decide_eq_true hw
      have hlen : (evalGenAlgGates x gs []).length = gs.length := by
        rw [evalGenAlgGates_length]; simp
      have hlt' : idx < (evalGenAlgGates x gs []).length := by omega
      rw [evalGenAlgGates_append]
      exact evalGenAlgGates_prefix_getD x ext (evalGenAlgGates x gs []) idx hlt'

/-- Valid general wires remain valid under gate-list extension `b₁ ≤ b₂`. -/
theorem genWire_valid_mono {R : Type*} {N b₁ b₂ : Nat} (hb : b₁ ≤ b₂)
    {w : GenAlgWire R N} (hw : w.valid b₁ = true) : w.valid b₂ = true := by
  cases w with
  | const _ => rfl
  | var _ => rfl
  | gate idx =>
      simp only [GenAlgWire.valid, decide_eq_true_eq] at hw ⊢
      omega

/-- Append a single `GenAlgGate` to `gs` and return the new gate list and output wire. -/
def emitGenGate {R : Type*} {N : Nat} (gs : List (GenAlgGate R N)) (g : GenAlgGate R N) :
    List (GenAlgGate R N) × GenAlgWire R N :=
  (gs ++ [g], .gate gs.length)

private theorem emitGenGate_spec {R : Type*} [Ring R] {N : Nat}
    (gs : List (GenAlgGate R N)) (g : GenAlgGate R N)
    (hWF : GenGatesWF gs) (hg : g.valid gs.length = true) :
    GenGatesWF (emitGenGate gs g).1 ∧
      (emitGenGate gs g).1.length = gs.length + 1 ∧
      (emitGenGate gs g).2.valid (emitGenGate gs g).1.length = true ∧
      ∀ (x : Fin N → R),
        (emitGenGate gs g).2.eval x (evalGenAlgGates x (emitGenGate gs g).1 []) =
          g.eval x (evalGenAlgGates x gs []) := by
  dsimp only [emitGenGate]
  refine ⟨?_, by simp, by simp [GenAlgWire.valid], ?_⟩
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < gs.length
    · rw [List.getElem_append_left hlt]
      exact hWF i hlt
    · have heq : i = gs.length := by omega
      subst heq
      simp [hg]
  · intro x
    rw [evalGenAlgGates_append]
    have hstep : evalGenAlgGates x [g] (evalGenAlgGates x gs []) =
        evalGenAlgGates x gs [] ++ [g.eval x (evalGenAlgGates x gs [])] := rfl
    rw [hstep]
    let vals := evalGenAlgGates x gs []
    have hlen : vals.length = gs.length := by
      dsimp [vals]; rw [evalGenAlgGates_length]; simp
    simp only [GenAlgWire.eval, ← hlen, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (Nat.le_refl vals.length)]
    simp

/-- Algebraic expression tree over existing DAG wires `GenAlgWire R N` (with negation & subtraction). -/
inductive GenWireExpr (R : Type*) (N : Nat) where
  | wire (w : GenAlgWire R N)
  | neg (e : GenWireExpr R N)
  | add (l r : GenWireExpr R N)
  | sub (l r : GenWireExpr R N)
  | mul (l r : GenWireExpr R N)

namespace GenWireExpr

/-- Number of gates emitted when compiling a `GenWireExpr`. -/
def gateCount {R : Type*} {N : Nat} : GenWireExpr R N → Nat
  | .wire _ => 0
  | .neg e => e.gateCount + 1
  | .add l r => l.gateCount + r.gateCount + 1
  | .sub l r => l.gateCount + r.gateCount + 1
  | .mul l r => l.gateCount + r.gateCount + 1

/-- Check that every leaf wire in a `GenWireExpr` is valid below `bound`. -/
def valid {R : Type*} {N : Nat} (bound : Nat) : GenWireExpr R N → Bool
  | .wire w => w.valid bound
  | .neg e => e.valid bound
  | .add l r => l.valid bound && r.valid bound
  | .sub l r => l.valid bound && r.valid bound
  | .mul l r => l.valid bound && r.valid bound

/-- Evaluate a `GenWireExpr` given a wire valuation `valOf : GenAlgWire R N → R`. -/
def eval {R : Type*} [Ring R] {N : Nat} (valOf : GenAlgWire R N → R) :
    GenWireExpr R N → R
  | .wire w => valOf w
  | .neg e => -(e.eval valOf)
  | .add l r => l.eval valOf + r.eval valOf
  | .sub l r => l.eval valOf - r.eval valOf
  | .mul l r => l.eval valOf * r.eval valOf

/-- Compile a `GenWireExpr` onto an existing DAG gate list `gs`. -/
def compile {R : Type*} {N : Nat} (gs : List (GenAlgGate R N)) :
    GenWireExpr R N → List (GenAlgGate R N) × GenAlgWire R N
  | .wire w => (gs, w)
  | .neg e =>
      let s₁ := e.compile gs
      emitGenGate s₁.1 (.neg s₁.2)
  | .add l r =>
      let s₁ := l.compile gs
      let s₂ := r.compile s₁.1
      emitGenGate s₂.1 (.add s₁.2 s₂.2)
  | .sub l r =>
      let s₁ := l.compile gs
      let s₂ := r.compile s₁.1
      emitGenGate s₂.1 (.sub s₁.2 s₂.2)
  | .mul l r =>
      let s₁ := l.compile gs
      let s₂ := r.compile s₁.1
      emitGenGate s₂.1 (.mul s₁.2 s₂.2)

private theorem valid_mono {R : Type*} {N b₁ b₂ : Nat} (hb : b₁ ≤ b₂)
    {e : GenWireExpr R N} : e.valid b₁ = true → e.valid b₂ = true := by
  induction e with
  | wire _ => exact genWire_valid_mono hb
  | neg _ ih => exact ih
  | add _ _ ihl ihr | sub _ _ ihl ihr | mul _ _ ihl ihr =>
      intro h
      simp only [valid, Bool.and_eq_true] at h ⊢
      exact ⟨ihl h.1, ihr h.2⟩

private theorem eval_congr_valid {R : Type*} [Ring R] {N bound : Nat}
    {v₁ v₂ : GenAlgWire R N → R}
    (hv : ∀ w : GenAlgWire R N, w.valid bound = true → v₁ w = v₂ w)
    {e : GenWireExpr R N} : e.valid bound = true → e.eval v₁ = e.eval v₂ := by
  induction e with
  | wire w => exact hv w
  | neg _ ih => intro he; exact congrArg Neg.neg (ih he)
  | add _ _ ihl ihr =>
      intro h; simp only [valid, Bool.and_eq_true] at h; simp [eval, ihl h.1, ihr h.2]
  | sub _ _ ihl ihr =>
      intro h; simp only [valid, Bool.and_eq_true] at h; simp [eval, ihl h.1, ihr h.2]
  | mul _ _ ihl ihr =>
      intro h; simp only [valid, Bool.and_eq_true] at h; simp [eval, ihl h.1, ihr h.2]

private theorem compile_bin_spec {R : Type*} [Ring R] {N : Nat}
    (mkGate : GenAlgWire R N → GenAlgWire R N → GenAlgGate R N)
    (rOp : R → R → R)
    (hg_valid : ∀ (b : Nat) (w₁ w₂ : GenAlgWire R N),
      w₁.valid b = true → w₂.valid b = true → (mkGate w₁ w₂).valid b = true)
    (hg_eval : ∀ (x : Fin N → R) (vals : List R) (w₁ w₂ : GenAlgWire R N),
      (mkGate w₁ w₂).eval x vals = rOp (w₁.eval x vals) (w₂.eval x vals))
    (l r : GenWireExpr R N) (gs : List (GenAlgGate R N))
    (_hWF : GenGatesWF gs) (_hl_v : l.valid gs.length = true) (hr_v : r.valid gs.length = true)
    (ihl : GenGatesWF (l.compile gs).1 ∧ (l.compile gs).1.length = gs.length + l.gateCount ∧
      (∃ ext, (l.compile gs).1 = gs ++ ext) ∧ (l.compile gs).2.valid (l.compile gs).1.length = true ∧
      ∀ x, (l.compile gs).2.eval x (evalGenAlgGates x (l.compile gs).1 []) =
        l.eval (fun w => w.eval x (evalGenAlgGates x gs [])))
    (ihr : ∀ gs', GenGatesWF gs' → r.valid gs'.length = true →
      GenGatesWF (r.compile gs').1 ∧ (r.compile gs').1.length = gs'.length + r.gateCount ∧
      (∃ ext, (r.compile gs').1 = gs' ++ ext) ∧ (r.compile gs').2.valid (r.compile gs').1.length = true ∧
      ∀ x, (r.compile gs').2.eval x (evalGenAlgGates x (r.compile gs').1 []) =
        r.eval (fun w => w.eval x (evalGenAlgGates x gs' []))) :
    let out := emitGenGate (r.compile (l.compile gs).1).1
      (mkGate (l.compile gs).2 (r.compile (l.compile gs).1).2)
    GenGatesWF out.1 ∧ out.1.length = gs.length + (l.gateCount + r.gateCount + 1) ∧
      (∃ ext, out.1 = gs ++ ext) ∧ out.2.valid out.1.length = true ∧
      ∀ x : Fin N → R, out.2.eval x (evalGenAlgGates x out.1 []) =
        rOp (l.eval (fun w => w.eval x (evalGenAlgGates x gs [])))
          (r.eval (fun w => w.eval x (evalGenAlgGates x gs []))) := by
  obtain ⟨hWF₁, hlen₁, ⟨ext₁, hext₁⟩, hv₁, hev₁⟩ := ihl
  have hr_v₁ : r.valid (l.compile gs).1.length = true := valid_mono (by omega) hr_v
  obtain ⟨hWF₂, hlen₂, ⟨ext₂, hext₂⟩, hv₂, hev₂⟩ := ihr (l.compile gs).1 hWF₁ hr_v₁
  have hv₁' : (l.compile gs).2.valid (r.compile (l.compile gs).1).1.length = true :=
    genWire_valid_mono (by rw [hlen₂]; omega) hv₁
  have hg_v := hg_valid _ _ _ hv₁' hv₂
  obtain ⟨hWF₃, hlen₃, hv₃, hev₃⟩ := emitGenGate_spec _ _ hWF₂ hg_v
  have hlist : (r.compile (l.compile gs).1).1 = gs ++ (ext₁ ++ ext₂) := by
    rw [hext₂, hext₁, List.append_assoc]
  refine ⟨hWF₃, by omega,
    ⟨ext₁ ++ ext₂ ++ [mkGate (l.compile gs).2 (r.compile (l.compile gs).1).2],
      by simp only [emitGenGate, hlist, List.append_assoc]⟩,
    hv₃, fun x => ?_⟩
  rw [hev₃ x, hg_eval]
  have hl_ext : (l.compile gs).2.eval x (evalGenAlgGates x (r.compile (l.compile gs).1).1 []) =
      l.eval (fun w => w.eval x (evalGenAlgGates x gs [])) := by
    rw [hext₂, genWire_eval_append x (l.compile gs).1 ext₂ hv₁]; exact hev₁ x
  have hr_ext : r.eval (fun w => w.eval x (evalGenAlgGates x (l.compile gs).1 [])) =
      r.eval (fun w => w.eval x (evalGenAlgGates x gs [])) :=
    eval_congr_valid (fun w hw => by rw [hext₁]; exact genWire_eval_append x gs ext₁ hw) hr_v
  rw [hl_ext, hev₂ x, hr_ext]

/-- Correctness, topological validity, and gate-count preservation for `GenWireExpr.compile`. -/
theorem compile_spec {R : Type*} [Ring R] {N : Nat} :
    ∀ (e : GenWireExpr R N) (gs : List (GenAlgGate R N)),
      GenGatesWF gs →
      e.valid gs.length = true →
      GenGatesWF (e.compile gs).1 ∧
        (e.compile gs).1.length = gs.length + e.gateCount ∧
        (∃ ext, (e.compile gs).1 = gs ++ ext) ∧
        (e.compile gs).2.valid (e.compile gs).1.length = true ∧
        ∀ (x : Fin N → R),
          (e.compile gs).2.eval x (evalGenAlgGates x (e.compile gs).1 []) =
            e.eval (fun w => w.eval x (evalGenAlgGates x gs []))
  | .wire w, gs, hWF, hw =>
      ⟨hWF, by simp [compile, gateCount], ⟨[], by simp [compile]⟩, hw, fun _ => rfl⟩
  | .neg e, gs, hWF, he => by
      obtain ⟨hWF₁, hlen₁, ⟨ext₁, hext₁⟩, hv₁, hev₁⟩ := compile_spec e gs hWF he
      have hg_v : (GenAlgGate.neg (e.compile gs).2).valid (e.compile gs).1.length = true := hv₁
      obtain ⟨hWF₂, hlen₂, hv₂, hev₂⟩ :=
        emitGenGate_spec (e.compile gs).1 (.neg (e.compile gs).2) hWF₁ hg_v
      dsimp only [compile]
      refine ⟨hWF₂, by simp [gateCount]; omega,
        ⟨ext₁ ++ [.neg (e.compile gs).2],
          by simp [emitGenGate, hext₁, List.append_assoc]⟩, hv₂, fun x => ?_⟩
      rw [hev₂ x]; simp [GenAlgGate.eval, eval, hev₁ x]
  | .add l r, gs, hWF, h => by
      simp only [valid, Bool.and_eq_true] at h
      exact compile_bin_spec .add (· + ·)
        (fun _ _ _ h1 h2 => by simp [GenAlgGate.valid, h1, h2]) (fun _ _ _ _ => rfl)
        l r gs hWF h.1 h.2 (compile_spec l gs hWF h.1) (compile_spec r)
  | .sub l r, gs, hWF, h => by
      simp only [valid, Bool.and_eq_true] at h
      exact compile_bin_spec .sub (· - ·)
        (fun _ _ _ h1 h2 => by simp [GenAlgGate.valid, h1, h2]) (fun _ _ _ _ => rfl)
        l r gs hWF h.1 h.2 (compile_spec l gs hWF h.1) (compile_spec r)
  | .mul l r, gs, hWF, h => by
      simp only [valid, Bool.and_eq_true] at h
      exact compile_bin_spec .mul (· * ·)
        (fun _ _ _ h1 h2 => by simp [GenAlgGate.valid, h1, h2]) (fun _ _ _ _ => rfl)
        l r gs hWF h.1 h.2 (compile_spec l gs hWF h.1) (compile_spec r)

/-- Right-nested sum of `GenWireExpr` expressions (`wire (.const 0)` when empty). -/
def bigSum {R : Type*} [Zero R] {N : Nat} : List (GenWireExpr R N) → GenWireExpr R N
  | [] => .wire (.const 0)
  | [e] => e
  | e :: u :: es => .add e (bigSum (u :: es))

/-- Validity, gate-count bound, and evaluation for `GenWireExpr.bigSum`. -/
theorem bigSum_spec {R : Type*} [Ring R] {N bound : Nat} :
    ∀ (es : List (GenWireExpr R N)),
      (∀ e ∈ es, e.valid bound = true) →
      (bigSum es).valid bound = true ∧
        (bigSum es).gateCount ≤ (es.map gateCount).sum + es.length ∧
        ∀ (valOf : GenAlgWire R N → R), (∀ c : R, valOf (.const c) = c) →
          (bigSum es).eval valOf = (es.map (eval valOf)).sum
  | [], _ =>
      ⟨rfl, by simp [bigSum, gateCount], fun valOf hc => by simp [bigSum, eval, hc 0]⟩
  | [e], hes =>
      ⟨hes e List.mem_cons_self, by simp [bigSum], fun _ _ => by simp [bigSum]⟩
  | e :: u :: es, hes => by
      have he := hes e List.mem_cons_self
      obtain ⟨hv, hcnt, hev⟩ :=
        bigSum_spec (u :: es) (fun v hv => hes v (List.mem_cons_of_mem e hv))
      refine ⟨by simp [bigSum, valid, he, hv], ?_, ?_⟩
      · simp only [bigSum, gateCount, List.map_cons, List.sum_cons, List.length_cons] at hcnt ⊢
        omega
      · intro valOf hc
        simp [bigSum, eval, hev valOf hc]

end GenWireExpr

/-! ## Section 2: Jerrum–Snir Exponential Monotone Lower Bound for `Permanent` & `mVP ⊊ mVNP` -/

/-- Row-major variable index `r * n + c : Fin (n * n)` for an `n × n` matrix. -/
def matIdx {n : Nat} (r c : Fin n) : Fin (n * n) :=
  ⟨r.val * n + c.val, by
    have hr : r.val + 1 ≤ n := r.isLt
    have hc : c.val < n := c.isLt
    calc
      r.val * n + c.val < r.val * n + n := Nat.add_lt_add_left hc _
      _ = (r.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hr⟩

/-- Row coordinate `idx / n : Fin n` of `idx : Fin (n * n)`. -/
def matRow {n : Nat} (idx : Fin (n * n)) : Fin n :=
  ⟨idx.val / n, by
    have hn : 0 < n := by
      by_contra h0
      have : n = 0 := by omega
      subst this
      exact Nat.not_lt_zero _ idx.isLt
    exact (Nat.div_lt_iff_lt_mul hn).mpr idx.isLt⟩

/-- Column coordinate `idx % n : Fin n` of `idx : Fin (n * n)`. -/
def matCol {n : Nat} (idx : Fin (n * n)) : Fin n :=
  ⟨idx.val % n, by
    have hn : 0 < n := by
      by_contra h0
      have : n = 0 := by omega
      subst this
      exact Nat.not_lt_zero _ idx.isLt
    exact Nat.mod_lt _ hn⟩

/-- `matRow (matIdx r c) = r`. -/
@[simp]
theorem matRow_matIdx {n : Nat} (r c : Fin n) : matRow (matIdx r c) = r := by
  ext
  dsimp [matRow, matIdx]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  rw [Nat.mul_comm r.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt c.isLt, Nat.add_zero]

/-- `matCol (matIdx r c) = c`. -/
@[simp]
theorem matCol_matIdx {n : Nat} (r c : Fin n) : matCol (matIdx r c) = c := by
  ext
  dsimp [matCol, matIdx]
  rw [Nat.mul_comm r.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]

/-- `matIdx (matRow idx) (matCol idx) = idx`. -/
@[simp]
theorem matIdx_matRow_matCol {n : Nat} (idx : Fin (n * n)) :
    matIdx (matRow idx) (matCol idx) = idx := by
  ext
  dsimp [matIdx, matRow, matCol]
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- Bijection `(Fin n × Fin n) ≃ Fin (n * n)` given by row-major indexing. -/
def matEquiv (n : Nat) : Fin n × Fin n ≃ Fin (n * n) where
  toFun p := matIdx p.1 p.2
  invFun idx := (matRow idx, matCol idx)
  left_inv p := by ext <;> simp
  right_inv idx := matIdx_matRow_matCol idx

private theorem sum_fin_mul_eq {M : Type*} [AddCommMonoid M] {n : Nat}
    (f : Fin (n * n) → M) :
    (∑ idx : Fin (n * n), f idx) = ∑ r : Fin n, ∑ c : Fin n, f (matIdx r c) := by
  rw [← Equiv.sum_comp (matEquiv n)]
  dsimp [matEquiv]
  rw [← Finset.univ_product_univ, Finset.sum_product]

private theorem prod_fin_mul_eq {M : Type*} [CommMonoid M] {n : Nat}
    (f : Fin (n * n) → M) :
    (∏ idx : Fin (n * n), f idx) = ∏ r : Fin n, ∏ c : Fin n, f (matIdx r c) := by
  rw [← Equiv.prod_comp (matEquiv n)]
  dsimp [matEquiv]
  rw [← Finset.univ_product_univ, Finset.prod_product]

/-- Permutation monomial `∏ r : Fin n, x_{r, σ(r)}` associated to `σ : Equiv.Perm (Fin n)`. -/
def permMonomial {n : Nat} (σ : Equiv.Perm (Fin n)) : Monomial (n * n) :=
  ⟨fun idx => if matCol idx = σ (matRow idx) then 1 else 0⟩

/-- Exponent of `permMonomial σ` at `(r, c)`. -/
@[simp]
theorem permMonomial_exp_matIdx {n : Nat} (σ : Equiv.Perm (Fin n)) (r c : Fin n) :
    (permMonomial σ).exp (matIdx r c) = if c = σ r then 1 else 0 := by
  simp [permMonomial]

/-- `permMonomial` is injective on `Equiv.Perm (Fin n)`. -/
theorem permMonomial_injective (n : Nat) :
    Function.Injective (@permMonomial n) := by
  intro σ τ h
  ext r
  have hexp := congrFun (congrArg Monomial.exp h) (matIdx r (σ r))
  simp only [permMonomial_exp_matIdx, ↓reduceIte] at hexp
  by_cases hστ : σ r = τ r
  · exact congrArg Fin.val hστ
  · simp [hστ] at hexp

/-- Every permutation monomial `permMonomial σ` has total degree `n`. -/
@[simp]
theorem permMonomial_degree {n : Nat} (σ : Equiv.Perm (Fin n)) :
    (permMonomial σ).degree = n := by
  unfold Monomial.degree
  rw [sum_fin_mul_eq]
  simp_rw [permMonomial_exp_matIdx]
  simp

/-- Evaluating `permMonomial σ` on `x` yields `∏ r : Fin n, x (matIdx r (σ r))`. -/
theorem permMonomial_eval {n : Nat} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) (x : Fin (n * n) → R) :
    (permMonomial σ).eval x = ∏ r : Fin n, x (matIdx r (σ r)) := by
  unfold Monomial.eval
  rw [prod_fin_mul_eq]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Finset.prod_eq_single (σ r)]
  · simp
  · intro c _ hne; simp [hne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Monomial support `{permMonomial σ | σ ∈ Perm (Fin n)}` of the `n × n` Permanent. -/
def permSupport (n : Nat) : Finset (Monomial (n * n)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).image permMonomial

/-- Membership in `permSupport n`. -/
@[simp]
theorem mem_permSupport {n : Nat} {m : Monomial (n * n)} :
    m ∈ permSupport n ↔ ∃ σ : Equiv.Perm (Fin n), permMonomial σ = m := by
  simp [permSupport]

/-- Exact cardinality `(permSupport n).card = n!`. -/
@[simp]
theorem card_permSupport (n : Nat) : (permSupport n).card = n.factorial := by
  unfold permSupport
  rw [Finset.card_image_of_injective _ (permMonomial_injective n),
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Formal `PolyFamily` for the `n × n` Permanent polynomial (`{0, 1}` coefficients). -/
def permFamily : PolyFamily where
  numVars n := n * n
  supp n := permSupport n
  coeff n m := if m ∈ permSupport n then 1 else 0
  mem_supp_iff n m := by
    by_cases hm : m ∈ permSupport n <;> simp [hm]

/-- `permFamily` is a monotone polynomial family. -/
theorem permFamily_isMonotone : permFamily.IsMonotone := by
  intro n m
  dsimp [permFamily]
  split_ifs <;> omega

/-- Assemble `x : Fin (n * n) → R` into `Matrix (Fin n) (Fin n) R`. -/
def varMatrix {n : Nat} {R : Type*} (x : Fin (n * n) → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of (fun r c => x (matIdx r c))

/-- `permFamily.eval n x` agrees with Mathlib's `Matrix.permanent (varMatrix x)`. -/
theorem permFamily_eval_eq_matrix_permanent {R : Type*} [CommRing R]
    (n : Nat) (x : Fin (n * n) → R) :
    permFamily.eval n x = (varMatrix x).permanent := by
  unfold PolyFamily.eval permFamily
  dsimp only
  have hsum :
      (∑ m ∈ permSupport n, ((if m ∈ permSupport n then (1 : Int) else 0 : Int) : R) * m.eval x) =
        ∑ m ∈ permSupport n, m.eval x := by
    refine Finset.sum_congr rfl fun m hm => ?_
    simp [hm]
  rw [hsum]
  unfold permSupport
  rw [Finset.sum_image (fun _ _ _ _ h => permMonomial_injective n h)]
  simp_rw [permMonomial_eval]
  rw [← Matrix.permanent_transpose]
  rfl

/-- Row degree `∑ c, m.exp (matIdx r c)` of a monomial `m : Monomial (n * n)`. -/
def rowWeight {n : Nat} (m : Monomial (n * n)) (r : Fin n) : Nat :=
  ∑ c : Fin n, m.exp (matIdx r c)

/-- Column degree `∑ r, m.exp (matIdx r c)` of a monomial `m : Monomial (n * n)`. -/
def colWeight {n : Nat} (m : Monomial (n * n)) (c : Fin n) : Nat :=
  ∑ r : Fin n, m.exp (matIdx r c)

private theorem rowWeight_add {n : Nat} (a b : Monomial (n * n)) (r : Fin n) :
    rowWeight (a + b) r = rowWeight a r + rowWeight b r := by
  simp [rowWeight, Finset.sum_add_distrib]

private theorem colWeight_add {n : Nat} (a b : Monomial (n * n)) (c : Fin n) :
    colWeight (a + b) c = colWeight a c + colWeight b c := by
  simp [colWeight, Finset.sum_add_distrib]

private theorem sum_rowWeight_eq_degree {n : Nat} (m : Monomial (n * n)) :
    (∑ r : Fin n, rowWeight m r) = m.degree := by
  unfold Monomial.degree rowWeight
  rw [sum_fin_mul_eq]

private theorem finset_sum_comm_local {α β γ : Type*} [DecidableEq α] [AddCommMonoid γ]
    (s : Finset α) (t : Finset β) (f : α → β → γ) :
    (∑ x ∈ s, ∑ y ∈ t, f x y) = ∑ y ∈ t, ∑ x ∈ s, f x y := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [ih, ← Finset.sum_add_distrib]

private theorem sum_colWeight_eq_degree {n : Nat} (m : Monomial (n * n)) :
    (∑ c : Fin n, colWeight m c) = m.degree := by
  unfold Monomial.degree colWeight
  rw [sum_fin_mul_eq]
  exact finset_sum_comm_local _ _ _

private theorem rowWeight_permMonomial {n : Nat} (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    rowWeight (permMonomial σ) r = 1 := by
  unfold rowWeight
  simp [permMonomial_exp_matIdx]

private theorem colWeight_permMonomial {n : Nat} (σ : Equiv.Perm (Fin n)) (c : Fin n) :
    colWeight (permMonomial σ) c = 1 := by
  unfold colWeight
  simp_rw [permMonomial_exp_matIdx]
  rw [Finset.sum_eq_single (σ.symm c)]
  · simp
  · intro r _ hne
    have hne' : c ≠ σ r := fun hc => hne (by rw [hc, Equiv.symm_apply_apply])
    simp [hne']
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private theorem card_perms_preserving_subset {n k : Nat}
    (R₁ C₁ : Finset (Fin n)) (hR : R₁.card = k) (hC : C₁.card = k) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ => ∀ r ∈ R₁, σ r ∈ C₁)).card ≤ k.factorial * (n - k).factorial := by
  let Good := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun σ => ∀ r ∈ R₁, σ r ∈ C₁)
  have hcomp : ∀ σ ∈ Good, ∀ r ∈ R₁ᶜ, σ r ∈ C₁ᶜ := by
    intro σ hσ r hr
    have hmap : ∀ x ∈ R₁, σ x ∈ C₁ := (Finset.mem_filter.mp hσ).2
    have hsub : R₁.image σ ⊆ C₁ := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hmap x hx
    have hcard_img : (R₁.image σ).card = C₁.card := by
      rw [Finset.card_image_of_injective _ σ.injective, hR, hC]
    have himg_eq : R₁.image σ = C₁ := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [Finset.mem_compl] at hr ⊢
    intro hmem
    rw [← himg_eq, Finset.mem_image] at hmem
    obtain ⟨x, hx, heq⟩ := hmem
    exact hr (σ.injective heq ▸ hx)
  have hsymm_R : ∀ σ ∈ Good, ∀ y ∈ C₁, σ.symm y ∈ R₁ := by
    intro σ hσ y hy
    by_contra hnot
    have hc := hcomp σ hσ (σ.symm y) (Finset.mem_compl.mpr hnot)
    rw [Equiv.apply_symm_apply, Finset.mem_compl] at hc
    exact hc hy
  have hsymm_Rc : ∀ σ ∈ Good, ∀ y ∈ C₁ᶜ, σ.symm y ∈ R₁ᶜ := by
    intro σ hσ y hy
    rw [Finset.mem_compl] at hy ⊢
    intro hmem
    have himg : σ (σ.symm y) ∈ C₁ := (Finset.mem_filter.mp hσ).2 (σ.symm y) hmem
    rw [Equiv.apply_symm_apply] at himg
    exact hy himg
  have hcard_Rc : (R₁ᶜ).card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hR]
  have hcard_Cc : (C₁ᶜ).card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hC]
  let restrictGood (σ : Equiv.Perm (Fin n)) :
      ({x // x ∈ R₁} ≃ {y // y ∈ C₁}) × ({x // x ∈ R₁ᶜ} ≃ {y // y ∈ C₁ᶜ}) :=
    if hσ : σ ∈ Good then
      ( { toFun := fun x => ⟨σ x.1, (Finset.mem_filter.mp hσ).2 x.1 x.2⟩
          invFun := fun y => ⟨σ.symm y.1, hsymm_R σ hσ y.1 y.2⟩
          left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1) },
        { toFun := fun x => ⟨σ x.1, hcomp σ hσ x.1 x.2⟩
          invFun := fun y => ⟨σ.symm y.1, hsymm_Rc σ hσ y.1 y.2⟩
          left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1) } )
    else
      (Fintype.equivOfCardEq (by simp [hR, hC]),
       Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_Rc, hcard_Cc]))
  have hinj : Set.InjOn restrictGood (Good : Set (Equiv.Perm (Fin n))) := by
    intro σ₁ h₁ σ₂ h₂ heq
    rw [Finset.mem_coe] at h₁ h₂
    dsimp only [restrictGood] at heq
    simp only [h₁, h₂, ↓reduceDIte] at heq
    injection heq with he₁ he₂
    ext r
    by_cases hr : r ∈ R₁
    · exact congrArg (fun (e : {x // x ∈ R₁} ≃ {y // y ∈ C₁}) => (e ⟨r, hr⟩).1.val) he₁
    · have hr' : r ∈ R₁ᶜ := Finset.mem_compl.mpr hr
      exact congrArg (fun (e : {x // x ∈ R₁ᶜ} ≃ {y // y ∈ C₁ᶜ}) => (e ⟨r, hr'⟩).1.val) he₂
  have hle_univ : Good.card ≤
      Fintype.card (({x // x ∈ R₁} ≃ {y // y ∈ C₁}) × ({x // x ∈ R₁ᶜ} ≃ {y // y ∈ C₁ᶜ})) := by
    calc
      Good.card = (Good.image restrictGood).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = _ := Finset.card_univ
  have heq₁ : Fintype.card ({x // x ∈ R₁} ≃ {y // y ∈ C₁}) = k.factorial := by
    have eR : {x // x ∈ R₁} ≃ Fin k := Fintype.equivFinOfCardEq (by simp [hR])
    have eC : {y // y ∈ C₁} ≃ Fin k := Fintype.equivFinOfCardEq (by simp [hC])
    rw [Fintype.card_congr (Equiv.equivCongr eR eC), Fintype.card_perm, Fintype.card_fin]
  have heq₂ : Fintype.card ({x // x ∈ R₁ᶜ} ≃ {y // y ∈ C₁ᶜ}) = (n - k).factorial := by
    have eRc : {x // x ∈ R₁ᶜ} ≃ Fin (n - k) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_Rc])
    have eCc : {y // y ∈ C₁ᶜ} ≃ Fin (n - k) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_Cc])
    rw [Fintype.card_congr (Equiv.equivCongr eRc eCc), Fintype.card_perm, Fintype.card_fin]
  rw [Fintype.card_prod, heq₁, heq₂] at hle_univ
  exact hle_univ

/-- **Jerrum–Snir Permutation Rectangle Bound (`perm_rect_card_le`):**
For any nonempty product rectangle `minkowskiSum A B ⊆ permSupport n` where
every monomial in `A` has degree `k`, `(minkowskiSum A B).card ≤ k! * (n - k)!`. -/
theorem perm_rect_card_le {n k : Nat} {A B : Finset (Monomial (n * n))}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hA_deg : ∀ a ∈ A, a.degree = k)
    (hsub : minkowskiSum A B ⊆ permSupport n) :
    (minkowskiSum A B).card ≤ k.factorial * (n - k).factorial := by
  obtain ⟨a₀, ha₀⟩ := hA_ne
  obtain ⟨b₀, hb₀⟩ := hB_ne
  have hsum₀ : a₀ + b₀ ∈ permSupport n := hsub (mem_minkowskiSum.mpr ⟨a₀, ha₀, b₀, hb₀, rfl⟩)
  obtain ⟨σ₀, hσ₀⟩ := mem_permSupport.mp hsum₀
  have hrow_const : ∀ a ∈ A, ∀ r : Fin n,
      rowWeight a r = rowWeight a₀ r ∧ rowWeight a r ≤ 1 := by
    intro a ha r
    obtain ⟨σ, hσ⟩ := mem_permSupport.mp (hsub (mem_minkowskiSum.mpr ⟨a, ha, b₀, hb₀, rfl⟩))
    have h₁ : rowWeight a r + rowWeight b₀ r = 1 := by
      rw [← rowWeight_add, ← hσ, rowWeight_permMonomial]
    have h₂ : rowWeight a₀ r + rowWeight b₀ r = 1 := by
      rw [← rowWeight_add, ← hσ₀, rowWeight_permMonomial]
    omega
  have hcol_const : ∀ a ∈ A, ∀ c : Fin n,
      colWeight a c = colWeight a₀ c ∧ colWeight a c ≤ 1 := by
    intro a ha c
    obtain ⟨σ, hσ⟩ := mem_permSupport.mp (hsub (mem_minkowskiSum.mpr ⟨a, ha, b₀, hb₀, rfl⟩))
    have h₁ : colWeight a c + colWeight b₀ c = 1 := by
      rw [← colWeight_add, ← hσ, colWeight_permMonomial]
    have h₂ : colWeight a₀ c + colWeight b₀ c = 1 := by
      rw [← colWeight_add, ← hσ₀, colWeight_permMonomial]
    omega
  let R₁ : Finset (Fin n) := Finset.univ.filter (fun r => rowWeight a₀ r = 1)
  let C₁ : Finset (Fin n) := Finset.univ.filter (fun c => colWeight a₀ c = 1)
  have hR_card : R₁.card = k := by
    have hsum_R : (∑ r : Fin n, rowWeight a₀ r) = R₁.card := by
      calc
        (∑ r : Fin n, rowWeight a₀ r) =
            ∑ r : Fin n, if rowWeight a₀ r = 1 then 1 else 0 := by
              refine Finset.sum_congr rfl fun r _ => ?_
              have hle := (hrow_const a₀ ha₀ r).2
              by_cases h1 : rowWeight a₀ r = 1
              · simp [h1]
              · simp [h1]; omega
        _ = R₁.card := by simp [R₁]
    rw [← hsum_R, sum_rowWeight_eq_degree, hA_deg a₀ ha₀]
  have hC_card : C₁.card = k := by
    have hsum_C : (∑ c : Fin n, colWeight a₀ c) = C₁.card := by
      calc
        (∑ c : Fin n, colWeight a₀ c) =
            ∑ c : Fin n, if colWeight a₀ c = 1 then 1 else 0 := by
              refine Finset.sum_congr rfl fun c _ => ?_
              have hle := (hcol_const a₀ ha₀ c).2
              by_cases h1 : colWeight a₀ c = 1
              · simp [h1]
              · simp [h1]; omega
        _ = C₁.card := by simp [C₁]
    rw [← hsum_C, sum_colWeight_eq_degree, hA_deg a₀ ha₀]
  let Good := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun σ => ∀ r ∈ R₁, σ r ∈ C₁)
  have hsub_good : minkowskiSum A B ⊆ Good.image permMonomial := by
    intro m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_minkowskiSum.mp hm
    obtain ⟨σ, hσ⟩ := mem_permSupport.mp (hsub hm)
    refine Finset.mem_image.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hσ⟩
    intro r hr
    have hr_a₀ : rowWeight a₀ r = 1 := (Finset.mem_filter.mp hr).2
    have hr_a : rowWeight a r = 1 := by rw [(hrow_const a ha r).1, hr_a₀]
    have hr_ab : rowWeight (a + b) r = 1 := by rw [← hσ, rowWeight_permMonomial]
    have hr_b : rowWeight b r = 0 := by have := rowWeight_add a b r; omega
    have hb_entry : b.exp (matIdx r (σ r)) = 0 := by
      have hle : b.exp (matIdx r (σ r)) ≤ rowWeight b r :=
        Finset.single_le_sum (f := fun c => b.exp (matIdx r c))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (σ r))
      omega
    have hab_entry : (a + b).exp (matIdx r (σ r)) = 1 := by
      rw [← hσ, permMonomial_exp_matIdx]; simp
    have ha_entry : a.exp (matIdx r (σ r)) = 1 := by
      rw [Monomial.add_exp] at hab_entry; omega
    have hcol_ge : 1 ≤ colWeight a (σ r) := by
      have hle : a.exp (matIdx r (σ r)) ≤ colWeight a (σ r) :=
        Finset.single_le_sum (f := fun r' => a.exp (matIdx r' (σ r)))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      omega
    have hcol_a₀ : colWeight a₀ (σ r) = 1 := by
      have ⟨hc_eq, hc_le⟩ := hcol_const a ha (σ r)
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_a₀⟩
  calc
    (minkowskiSum A B).card ≤ (Good.image permMonomial).card := Finset.card_le_card hsub_good
    _ ≤ Good.card := Finset.card_image_le
    _ ≤ k.factorial * (n - k).factorial := card_perms_preserving_subset R₁ C₁ hR_card hC_card

private theorem factorial_prod_mono_left :
    ∀ (d a n : Nat), 2 * (a + d) ≤ n →
      (a + d).factorial * (n - (a + d)).factorial ≤ a.factorial * (n - a).factorial
  | 0, _, _, _ => by simp
  | d + 1, a, n, h2 => by
      have ih := factorial_prod_mono_left d a n (by omega)
      have hstep : (a + d + 1).factorial * (n - (a + d + 1)).factorial ≤
          (a + d).factorial * (n - (a + d)).factorial := by
        have hsub : n - (a + d) = (n - (a + d + 1)) + 1 := by omega
        rw [Nat.factorial_succ (a + d), hsub, Nat.factorial_succ (n - (a + d + 1))]
        have hle : a + d + 1 ≤ n - (a + d + 1) + 1 := by omega
        calc
          ((a + d + 1) * (a + d).factorial) * (n - (a + d + 1)).factorial
            = (a + d + 1) * ((a + d).factorial * (n - (a + d + 1)).factorial) := by ring
          _ ≤ (n - (a + d + 1) + 1) * ((a + d).factorial * (n - (a + d + 1)).factorial) :=
              Nat.mul_le_mul_right _ hle
          _ = (a + d).factorial * ((n - (a + d + 1) + 1) * (n - (a + d + 1)).factorial) := by ring
      exact Nat.le_trans hstep ih

private theorem factorial_prod_le_symm_interval {n a k : Nat}
    (ha_lo : a ≤ k) (ha_hi : k ≤ n - a) :
    k.factorial * (n - k).factorial ≤ a.factorial * (n - a).factorial := by
  by_cases hhalf : 2 * k ≤ n
  · have hk : k = a + (k - a) := by omega
    rw [hk]
    exact factorial_prod_mono_left (k - a) a n (by omega)
  · let k' := n - k
    have hnk' : n - k' = k := by omega
    have hk'_eq : k' = a + (k' - a) := by omega
    have hbound := factorial_prod_mono_left (k' - a) a n (by omega)
    rw [← hk'_eq, hnk', mul_comm] at hbound
    exact hbound

private theorem two_pow_le_choose_of_two_mul_le {n k : Nat} (hk : 2 * k ≤ n) :
    2 ^ k ≤ n.choose k := by
  have hfact : ∀ (j m : Nat),
      2 ^ j * j.factorial * (m + j).factorial ≤ (m + 2 * j).factorial := by
    intro j
    induction j with
    | zero => intro m; simp
    | succ j ih =>
        intro m
        have hprev := ih m
        have h1 : m + 2 * (j + 1) = (m + 2 * j + 1) + 1 := by omega
        have h2 : m + (j + 1) = (m + j) + 1 := by omega
        rw [pow_succ', Nat.factorial_succ j, h2, Nat.factorial_succ (m + j),
          h1, Nat.factorial_succ (m + 2 * j + 1), Nat.factorial_succ (m + 2 * j)]
        have hmul_factors : (2 * (j + 1)) * (m + j + 1) ≤
            (m + 2 * j + 2) * (m + 2 * j + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        calc
          2 * 2 ^ j * ((j + 1) * j.factorial) * ((m + j + 1) * (m + j).factorial)
            = ((2 * (j + 1)) * (m + j + 1)) * (2 ^ j * j.factorial * (m + j).factorial) := by ring
          _ ≤ ((m + 2 * j + 2) * (m + 2 * j + 1)) * (m + 2 * j).factorial :=
              Nat.mul_le_mul hmul_factors hprev
          _ = (m + 2 * j + 1 + 1) * ((m + 2 * j + 1) * (m + 2 * j).factorial) := by ring
  let m := n - 2 * k
  have hm_eq : m + 2 * k = n := by omega
  have hmk_eq : m + k = n - k := by omega
  have hmain := hfact k m
  rw [hm_eq, hmk_eq] at hmain
  have hchoose := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
  have hpos : 0 < k.factorial * (n - k).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hrewrite : 2 ^ k * (k.factorial * (n - k).factorial) ≤
      n.choose k * (k.factorial * (n - k).factorial) := by
    calc
      2 ^ k * (k.factorial * (n - k).factorial)
        = 2 ^ k * k.factorial * (n - k).factorial := by ring
      _ ≤ n.factorial := hmain
      _ = n.choose k * k.factorial * (n - k).factorial := hchoose.symm
      _ = n.choose k * (k.factorial * (n - k).factorial) := by ring
  exact Nat.le_of_mul_le_mul_right hrewrite hpos

/-- **Theorem 2 (Jerrum–Snir 1982 Exponential Monotone Algebraic Lower Bound for `Permanent`):**
For every `n ≥ 2` and every well-formed `MonotoneAlgCirc (n * n)` `C` that agrees
with the `n × n` Permanent polynomial on all `Int` inputs,
`n.choose ((n + 2) / 3) ≤ 2 * C.size * n` and `2 ^ ((n + 2) / 3) ≤ 2 * C.size * n`. -/
theorem perm_monotone_exp_lower_bound {n : Nat} (hn : 2 ≤ n)
    (C : MonotoneAlgCirc (n * n)) (hWF : C.WellFormed)
    (heval : ∀ x : Fin (n * n) → Int, evalMonotone C x = permFamily.eval n x) :
    n.choose ((n + 2) / 3) ≤ 2 * C.size * n ∧
      2 ^ ((n + 2) / 3) ≤ 2 * C.size * n := by
  have ⟨hP_valid, hP_eval⟩ := permFamily.toMonoFormalPoly_valid permFamily_isMonotone n
  have hsupp_eq : monomialSupport C = permSupport n :=
    (monomialSupport_eq_of_eval_int C (permFamily.toMonoFormalPoly n) hP_valid
      (fun x => (heval x).trans (hP_eval x).symm)).2
  have hhomog : homogSlice (monomialSupport C) n = permSupport n := by
    rw [hsupp_eq]
    refine homogSlice_eq_self_of_homog fun m hm => ?_
    obtain ⟨σ, rfl⟩ := mem_permSupport.mp hm
    exact permMonomial_degree σ
  let lo := (n + 2) / 3
  let hi := (2 * n) / 3
  have hcap : ∀ R : Finset (Monomial (n * n)) × Finset (Monomial (n * n)),
      IsBalancedRect n R → minkowskiSum R.1 R.2 ⊆ permSupport n →
        1 * (minkowskiSum R.1 R.2).card ≤ lo.factorial * hi.factorial := by
    rintro ⟨A, B⟩ ⟨hA_ne, hB_ne, k, hk_lo, hk_hi, hA_deg, _⟩ hsub
    rw [Nat.one_mul]
    have hrect := perm_rect_card_le hA_ne hB_ne hA_deg hsub
    have hhi_eq : hi = n - lo := by omega
    rw [hhi_eq]
    exact Nat.le_trans hrect (factorial_prod_le_symm_interval hk_lo (by omega))
  have hmaster := monotone_size_lower_bound_of_rect_cap C hWF hn (permSupport n) hhomog
    1 (lo.factorial * hi.factorial) hcap
  rw [Nat.one_mul, card_permSupport] at hmaster
  have hhi_sub : hi = n - lo := by omega
  rw [hhi_sub] at hmaster
  have hchoose_eq := Nat.choose_mul_factorial_mul_factorial (by omega : lo ≤ n)
  have hpos : 0 < lo.factorial * (n - lo).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hchoose_le : n.choose lo ≤ 2 * C.size * n := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc
      n.choose lo * (lo.factorial * (n - lo).factorial)
        = n.choose lo * lo.factorial * (n - lo).factorial := by ring
      _ = n.factorial := hchoose_eq
      _ ≤ (2 * C.size * n) * (lo.factorial * (n - lo).factorial) := hmaster
  have htwo_le : 2 ^ lo ≤ n.choose lo :=
    two_pow_le_choose_of_two_mul_le (by omega : 2 * lo ≤ n)
  exact ⟨hchoose_le, Nat.le_trans htwo_le hchoose_le⟩

/-- `permFamily` does NOT belong to `mVP`. -/
theorem permFamily_not_inMVP : ¬ InMVP permFamily := by
  refine not_inMVP_of_exp_lower_bound (n₀ := 2) (step := 3) (a := 2) (b := 1) (by omega) ?_
  intro n hn C hWF heval
  have hlb := (perm_monotone_exp_lower_bound hn C hWF heval).2
  have hpow : 2 ^ (n / 3) ≤ 2 ^ ((n + 2) / 3) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  calc
    2 ^ (n / 3) ≤ 2 ^ ((n + 2) / 3) := hpow
    _ ≤ 2 * C.size * n := hlb
    _ ≤ 2 * (n + 1) ^ 1 * C.size := by
          rw [pow_one]
          calc
            2 * C.size * n = 2 * n * C.size := by ring
            _ ≤ 2 * (n + 1) * C.size :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))

/-! ### Explicit `O(n ^ 3)` Monotone Hypercube Verifier Proving `permFamily ∈ mVNP` & `mVP ⊊ mVNP` -/

private def matVarIdx (n : Nat) (r c : Fin n) : Fin (n * n + 2 * (n * n)) :=
  ⟨(matIdx r c).val, by have := (matIdx r c).isLt; omega⟩

private def posWitIdx (n : Nat) (r c : Fin n) : Fin (n * n + 2 * (n * n)) :=
  ⟨n * n + (matIdx r c).val, by have := (matIdx r c).isLt; omega⟩

private def negWitIdx (n : Nat) (r c : Fin n) : Fin (n * n + 2 * (n * n)) :=
  ⟨n * n + n * n + (matIdx r c).val, by have := (matIdx r c).isLt; omega⟩

private def uniqueOneExpr {n N : Nat} (posIdx negIdx : Fin n → Fin N) : MonoExpr N :=
  MonoExpr.bigSum ((List.finRange n).map fun j =>
    .mul (.var (posIdx j))
      (MonoExpr.bigProd (((List.finRange n).filter (fun j' => j' != j)).map fun j' =>
        .var (negIdx j'))))

private def permRowOneExpr (n : Nat) (r : Fin n) : MonoExpr (n * n + 2 * (n * n)) :=
  uniqueOneExpr (posWitIdx n r) (negWitIdx n r)

private def permColOneExpr (n : Nat) (c : Fin n) : MonoExpr (n * n + 2 * (n * n)) :=
  uniqueOneExpr (fun r => posWitIdx n r c) (fun r => negWitIdx n r c)

private def permValExpr (n : Nat) : MonoExpr (n * n + 2 * (n * n)) :=
  MonoExpr.bigProd ((List.finRange n).map fun r =>
    MonoExpr.bigSum ((List.finRange n).map fun c =>
      .mul (.var (posWitIdx n r c)) (.var (matVarIdx n r c))))

/-- Monotone verifier formula `P_n(x, B, 1 - B)` for the `n × n` Permanent. -/
def permVerifierExpr (n : Nat) : MonoExpr (n * n + 2 * (n * n)) :=
  .mul
    (.mul
      (MonoExpr.bigProd ((List.finRange n).map (permRowOneExpr n)))
      (MonoExpr.bigProd ((List.finRange n).map (permColOneExpr n))))
    (permValExpr n)

/-- Compiled `MonotoneAlgCirc` verifier for `permFamily ∈ mVNP`. -/
def permVerifierCirc (n : Nat) : MonotoneAlgCirc (n * n + 2 * (n * n)) :=
  (permVerifierExpr n).toCirc

private theorem list_sum_map_le_length_mul {α : Type*} :
    ∀ (xs : List α) (f : α → Nat) (M : Nat), (∀ a ∈ xs, f a ≤ M) → (xs.map f).sum ≤ xs.length * M
  | [], _, _, _ => by simp
  | a :: xs, f, M, h => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := h a List.mem_cons_self
      have hxs := list_sum_map_le_length_mul xs f M (fun b hb => h b (List.mem_cons_of_mem a hb))
      omega

private theorem uniqueOneExpr_gateCount {n N : Nat} (posIdx negIdx : Fin n → Fin N) :
    (uniqueOneExpr posIdx negIdx).gateCount ≤ 2 * (n + 1) ^ 2 := by
  unfold uniqueOneExpr
  have hbs := (MonoExpr.bigSum_spec.{0} ((List.finRange n).map fun j =>
    MonoExpr.mul (.var (posIdx j))
      (MonoExpr.bigProd (((List.finRange n).filter (fun j' => j' != j)).map fun j' =>
        .var (negIdx j'))))).1
  have hsum_le := list_sum_map_le_length_mul (List.finRange n) (fun j =>
      (MonoExpr.mul (.var (posIdx j))
        (MonoExpr.bigProd (((List.finRange n).filter (fun j' => j' != j)).map fun j' =>
          .var (negIdx j')))).gateCount) (n + 1) (by
    intro j _
    let fl := (List.finRange n).filter (fun j' => j' != j)
    have hbp := (MonoExpr.bigProd_spec.{0} (fl.map fun j' => MonoExpr.var (negIdx j'))).1
    have hzeros : ((fl.map fun j' => MonoExpr.var (negIdx j')).map MonoExpr.gateCount).sum = 0 := by
      rw [List.map_map]
      exact List.sum_eq_zero fun z hz => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; rfl
    have hfl_len : fl.length ≤ n := Nat.le_trans (List.length_filter_le _ _) (by simp)
    dsimp only [fl] at hbp hzeros hfl_len
    simp only [MonoExpr.gateCount, hzeros, List.length_map] at hbp ⊢
    omega)
  rw [List.map_map] at hbs
  dsimp only [Function.comp_def] at hbs
  simp only [List.length_map, List.length_finRange] at hbs hsum_le
  have hquad : n * (n + 1) + n ≤ 2 * (n + 1) ^ 2 := by
    have : 2 * (n + 1) ^ 2 = n * (n + 1) + n + (n ^ 2 + 2 * n + 2) := by ring
    omega
  omega

private theorem permVerifierCirc_size_bound (n : Nat) :
    (permVerifierCirc n).size ≤ 16 * (n + 1) ^ 3 := by
  have hval : (permValExpr n).gateCount ≤ 3 * (n + 1) ^ 2 := by
    unfold permValExpr
    have hbp := (MonoExpr.bigProd_spec.{0} ((List.finRange n).map fun r =>
      MonoExpr.bigSum ((List.finRange n).map fun c =>
        .mul (.var (posWitIdx n r c)) (.var (matVarIdx n r c))))).1
    have hrow_sum : ∀ r : Fin n,
        (MonoExpr.bigSum ((List.finRange n).map fun c =>
          MonoExpr.mul (.var (posWitIdx n r c)) (.var (matVarIdx n r c)))).gateCount ≤ 2 * n := by
      intro r
      have hbs := (MonoExpr.bigSum_spec.{0} ((List.finRange n).map fun c =>
        MonoExpr.mul (.var (posWitIdx n r c)) (.var (matVarIdx n r c)))).1
      have hones := list_sum_map_le_length_mul (List.finRange n)
        (fun c => (MonoExpr.mul (.var (posWitIdx n r c)) (.var (matVarIdx n r c))).gateCount) 1
        (fun _ _ => Nat.le_refl 1)
      rw [List.map_map] at hbs
      dsimp only [Function.comp_def] at hbs
      simp only [List.length_map, List.length_finRange] at hbs hones
      omega
    have hsum_le := list_sum_map_le_length_mul (List.finRange n) (fun r =>
      (MonoExpr.bigSum ((List.finRange n).map fun c =>
        MonoExpr.mul (.var (posWitIdx n r c)) (.var (matVarIdx n r c)))).gateCount) (2 * n)
      (fun r _ => hrow_sum r)
    rw [List.map_map] at hbp
    dsimp only [Function.comp_def] at hbp
    simp only [List.length_map, List.length_finRange] at hbp hsum_le
    have hquad : n * (2 * n) + n ≤ 3 * (n + 1) ^ 2 := by
      have : 3 * (n + 1) ^ 2 = n * (2 * n) + n + (n ^ 2 + 5 * n + 3) := by ring
      omega
    omega
  have hrows_all : (MonoExpr.bigProd ((List.finRange n).map (permRowOneExpr n))).gateCount ≤
      3 * (n + 1) ^ 3 := by
    have hbp := (MonoExpr.bigProd_spec.{0} ((List.finRange n).map (permRowOneExpr n))).1
    have hsum_le := list_sum_map_le_length_mul (List.finRange n)
      (fun r => (permRowOneExpr n r).gateCount) (2 * (n + 1) ^ 2)
      (fun r _ => uniqueOneExpr_gateCount _ _)
    rw [List.map_map] at hbp
    dsimp only [Function.comp_def] at hbp
    simp only [List.length_map, List.length_finRange] at hbp hsum_le
    have hcub : n * (2 * (n + 1) ^ 2) + n ≤ 3 * (n + 1) ^ 3 := by
      have : 3 * (n + 1) ^ 3 = n * (2 * (n + 1) ^ 2) + n +
        (n ^ 3 + 5 * n ^ 2 + 6 * n + 3) := by ring
      omega
    omega
  have hcols_all : (MonoExpr.bigProd ((List.finRange n).map (permColOneExpr n))).gateCount ≤
      3 * (n + 1) ^ 3 := by
    have hbp := (MonoExpr.bigProd_spec.{0} ((List.finRange n).map (permColOneExpr n))).1
    have hsum_le := list_sum_map_le_length_mul (List.finRange n)
      (fun c => (permColOneExpr n c).gateCount) (2 * (n + 1) ^ 2)
      (fun c _ => uniqueOneExpr_gateCount _ _)
    rw [List.map_map] at hbp
    dsimp only [Function.comp_def] at hbp
    simp only [List.length_map, List.length_finRange] at hbp hsum_le
    have hcub : n * (2 * (n + 1) ^ 2) + n ≤ 3 * (n + 1) ^ 3 := by
      have : 3 * (n + 1) ^ 3 = n * (2 * (n + 1) ^ 2) + n +
        (n ^ 3 + 5 * n ^ 2 + 6 * n + 3) := by ring
      omega
    omega
  unfold permVerifierCirc
  rw [(MonoExpr.toCirc_wf_size (permVerifierExpr n)).2]
  unfold permVerifierExpr
  simp only [MonoExpr.gateCount]
  have hcub2 : 3 * (n + 1) ^ 3 + 3 * (n + 1) ^ 3 + 1 + 3 * (n + 1) ^ 2 + 1 ≤
      16 * (n + 1) ^ 3 := by
    have : 16 * (n + 1) ^ 3 =
      (3 * (n + 1) ^ 3 + 3 * (n + 1) ^ 3 + 1 + 3 * (n + 1) ^ 2 + 1) +
      (10 * n ^ 3 + 27 * n ^ 2 + 24 * n + 5) := by ring
    omega
  omega

private theorem pack_matVar {n : Nat} (x : Fin (n * n) → Int) (b : Fin (n * n) → Bool)
    (r c : Fin n) :
    packWitnessLiterals x b (matVarIdx n r c) = x (matIdx r c) := by
  dsimp [packWitnessLiterals, matVarIdx]
  have hlt : (matIdx r c).val < n * n := (matIdx r c).isLt
  simp [hlt]

private theorem pack_posWit {n : Nat} (x : Fin (n * n) → Int) (b : Fin (n * n) → Bool)
    (r c : Fin n) :
    packWitnessLiterals x b (posWitIdx n r c) = if b (matIdx r c) then 1 else 0 := by
  dsimp [packWitnessLiterals, posWitIdx]
  have hlt : (matIdx r c).val < n * n := (matIdx r c).isLt
  have h1 : ¬ (n * n + (matIdx r c).val < n * n) := by omega
  simp [h1, hlt]

private theorem pack_negWit {n : Nat} (x : Fin (n * n) → Int) (b : Fin (n * n) → Bool)
    (r c : Fin n) :
    packWitnessLiterals x b (negWitIdx n r c) = if b (matIdx r c) then 0 else 1 := by
  dsimp [packWitnessLiterals, negWitIdx]
  have hlt : (matIdx r c).val < n * n := (matIdx r c).isLt
  have h1 : ¬ (n * n + n * n + (matIdx r c).val < n * n) := by omega
  have h2 : ¬ (n * n + n * n + (matIdx r c).val - n * n < n * n) := by omega
  have hsub : (⟨n * n + n * n + (matIdx r c).val - n * n - n * n, by omega⟩ : Fin (n * n)) =
      matIdx r c := by
    ext; dsimp; omega
  simp [h1, h2, hsub]

private def permWitness {n : Nat} (σ : Equiv.Perm (Fin n)) : Fin (n * n) → Bool :=
  fun idx => decide (matCol idx = σ (matRow idx))

private theorem permWitness_injective (n : Nat) :
    Function.Injective (@permWitness n) := by
  intro σ τ h
  refine Equiv.Perm.ext fun r => ?_
  have hrc := congrFun h (matIdx r (σ r))
  simp [permWitness] at hrc
  exact hrc

private theorem list_prod_eq_zero_of_mem {R : Type*} [Semiring R] :
    ∀ {xs : List R}, (0 : R) ∈ xs → xs.prod = 0
  | [], h => False.elim (List.not_mem_nil h)
  | x :: xs, h => by
      rcases List.mem_cons.mp h with rfl | htail
      · simp
      · simp [list_prod_eq_zero_of_mem htail]

open Classical in
private theorem uniqueOneExpr_eval {n N : Nat} (v : Fin N → Int)
    (posIdx negIdx : Fin n → Fin N) (prop : Fin n → Bool)
    (hpos : ∀ j, v (posIdx j) = if prop j then 1 else 0)
    (hneg : ∀ j, v (negIdx j) = if prop j then 0 else 1) :
    (uniqueOneExpr posIdx negIdx).eval v =
      if ∃! j : Fin n, prop j = true then 1 else 0 := by
  unfold uniqueOneExpr
  rw [(MonoExpr.bigSum_spec _).2]
  let termVal (j : Fin n) : Int :=
    (if prop j then (1 : Int) else 0) *
      (((List.finRange n).filter (fun j' => j' != j)).map
        (fun j' => if prop j' then (0 : Int) else 1)).prod
  have hmap : (((List.finRange n).map fun j =>
      MonoExpr.mul (.var (posIdx j))
        (MonoExpr.bigProd (((List.finRange n).filter (fun j' => j' != j)).map fun j' =>
          .var (negIdx j')))).map (MonoExpr.eval v)) =
      (List.finRange n).map termVal := by
    rw [List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, MonoExpr.eval, hpos, (MonoExpr.bigProd_spec _).2, List.map_map]
    congr 1; congr 1
    refine List.map_congr_left fun j' _ => ?_
    simp [MonoExpr.eval, hneg]
  rw [hmap, ← Fin.sum_univ_def]
  by_cases hex : ∃! j : Fin n, prop j = true
  · simp only [hex, ↓reduceIte]
    obtain ⟨j₀, hj₀, huniq⟩ := hex
    rw [Finset.sum_eq_single j₀]
    · dsimp [termVal]; rw [hj₀]; simp only [↓reduceIte, one_mul]
      refine List.prod_eq_one fun w hw => ?_
      obtain ⟨j', hj'_mem, rfl⟩ := List.mem_map.mp hw
      have hj'_ne : j' ≠ j₀ := by simpa [bne_iff_ne] using (List.mem_filter.mp hj'_mem).2
      have hfalse : prop j' = false := by
        cases hb : prop j' with
        | false => rfl
        | true => exact False.elim (hj'_ne (huniq j' hb))
      simp [hfalse]
    · intro j _ hne
      dsimp [termVal]
      have hfalse : prop j = false := by
        cases hb : prop j with
        | false => rfl
        | true => exact False.elim (hne (huniq j hb))
      simp [hfalse]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · simp only [hex, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    dsimp [termVal]
    cases hbj : prop j with
    | false => simp
    | true =>
        have hex2 : ∃ j' : Fin n, j' ≠ j ∧ prop j' = true := by
          by_contra hno
          refine hex ⟨j, hbj, fun j' hj' => ?_⟩
          by_contra hne; exact hno ⟨j', hne, hj'⟩
        obtain ⟨j', hne, hbj'⟩ := hex2
        have hmem_zero : (0 : Int) ∈ (((List.finRange n).filter (fun d => d != j)).map
            (fun d => if prop d then (0 : Int) else 1)) := by
          refine List.mem_map.mpr ⟨j', List.mem_filter.mpr ⟨List.mem_finRange j', ?_⟩, ?_⟩
          · simpa [bne_iff_ne] using hne
          · simp [hbj']
        rw [list_prod_eq_zero_of_mem hmem_zero, mul_zero]

open Classical in
private theorem permRowOneExpr_eval {n : Nat} (x : Fin (n * n) → Int)
    (b : Fin (n * n) → Bool) (r : Fin n) :
    (permRowOneExpr n r).eval (packWitnessLiterals x b) =
      if ∃! c : Fin n, b (matIdx r c) = true then 1 else 0 :=
  uniqueOneExpr_eval _ _ _ (fun c => b (matIdx r c)) (pack_posWit x b r) (pack_negWit x b r)

open Classical in
private theorem permColOneExpr_eval {n : Nat} (x : Fin (n * n) → Int)
    (b : Fin (n * n) → Bool) (c : Fin n) :
    (permColOneExpr n c).eval (packWitnessLiterals x b) =
      if ∃! r : Fin n, b (matIdx r c) = true then 1 else 0 :=
  uniqueOneExpr_eval _ _ _ (fun r => b (matIdx r c))
    (fun r => pack_posWit x b r c) (fun r => pack_negWit x b r c)

private theorem permVerifier_eval (n : Nat) (x : Fin (n * n) → Int) :
    (∑ b : Fin (n * n) → Bool,
      evalMonotone (permVerifierCirc n) (packWitnessLiterals x b)) = permFamily.eval n x := by
  classical
  let permSet : Finset (Fin (n * n) → Bool) :=
    (Finset.univ : Finset (Equiv.Perm (Fin n))).image permWitness
  have heval_each : ∀ b : Fin (n * n) → Bool,
      evalMonotone (permVerifierCirc n) (packWitnessLiterals x b) =
        if b ∈ permSet then
          ∏ r : Fin n, ∑ c : Fin n, (if b (matIdx r c) then 1 else 0) * x (matIdx r c)
        else 0 := by
    intro b
    unfold permVerifierCirc
    rw [(MonoExpr.toCirc_spec (permVerifierExpr n)).2.2]
    unfold permVerifierExpr
    simp only [MonoExpr.eval, (MonoExpr.bigProd_spec _).2, List.map_map]
    have hrows_map : ((List.finRange n).map
        ((MonoExpr.eval (packWitnessLiterals x b)) ∘ permRowOneExpr n)).prod =
        ∏ r : Fin n, if ∃! c : Fin n, b (matIdx r c) = true then (1 : Int) else 0 := by
      rw [← Fin.prod_univ_def]
      congr 1
      funext r
      exact permRowOneExpr_eval x b r
    have hcols_map : ((List.finRange n).map
        ((MonoExpr.eval (packWitnessLiterals x b)) ∘ permColOneExpr n)).prod =
        ∏ c : Fin n, if ∃! r : Fin n, b (matIdx r c) = true then (1 : Int) else 0 := by
      rw [← Fin.prod_univ_def]
      congr 1
      funext c
      exact permColOneExpr_eval x b c
    have hval_map : (permValExpr n).eval (packWitnessLiterals x b) =
        ∏ r : Fin n, ∑ c : Fin n, (if b (matIdx r c) then (1 : Int) else 0) * x (matIdx r c) := by
      unfold permValExpr
      rw [(MonoExpr.bigProd_spec _).2, List.map_map, ← Fin.prod_univ_def]
      congr 1
      funext r
      simp only [Function.comp_apply, (MonoExpr.bigSum_spec _).2, List.map_map, ← Fin.sum_univ_def]
      congr 1
      funext c
      simp [MonoExpr.eval, pack_posWit, pack_matVar]
    rw [hrows_map, hcols_map, hval_map]
    by_cases hmem : b ∈ permSet
    · simp only [hmem, ↓reduceIte]
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hmem
      have hr1 : ∀ r : Fin n, ∃! c : Fin n, permWitness σ (matIdx r c) = true := by
        intro r
        refine ⟨σ r, by simp [permWitness], fun c hc => ?_⟩
        simpa [permWitness] using hc
      have hc1 : ∀ c : Fin n, ∃! r : Fin n, permWitness σ (matIdx r c) = true := by
        intro c
        refine ⟨σ.symm c, by simp [permWitness], fun r hr => ?_⟩
        have hcr : c = σ r := by simpa [permWitness] using hr
        rw [hcr, Equiv.symm_apply_apply]
      have hp1 : (∏ r : Fin n,
          if ∃! c : Fin n, permWitness σ (matIdx r c) = true then (1 : Int) else 0) = 1 := by
        refine Finset.prod_eq_one fun r _ => ?_
        simp [hr1 r]
      have hp2 : (∏ c : Fin n,
          if ∃! r : Fin n, permWitness σ (matIdx r c) = true then (1 : Int) else 0) = 1 := by
        refine Finset.prod_eq_one fun c _ => ?_
        simp [hc1 c]
      rw [hp1, hp2, one_mul, one_mul]
    · simp only [hmem, ↓reduceIte]
      -- Not a permutation matrix: either some row or some column fails unique-`1`.
      by_cases hall : (∀ r : Fin n, ∃! c : Fin n, b (matIdx r c) = true) ∧
          (∀ c : Fin n, ∃! r : Fin n, b (matIdx r c) = true)
      · -- Construct `σ` contradicting `b ∉ permSet`!
        exfalso
        let rowPick (r : Fin n) : Fin n :=
          ((Finset.univ.filter (fun c => b (matIdx r c) = true)).toList.headD r)
        have hrowPick : ∀ r : Fin n, b (matIdx r (rowPick r)) = true := by
          intro r
          obtain ⟨c₀, hc₀, huniq⟩ := hall.1 r
          have hflt : Finset.univ.filter (fun c => b (matIdx r c) = true) = {c₀} := by
            ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => huniq c h, fun h => h ▸ hc₀⟩
          dsimp [rowPick]
          rw [hflt]
          simpa using hc₀
        have hinj : Function.Injective rowPick := by
          intro r₁ r₂ heq
          obtain ⟨_, _, huniq_col⟩ := hall.2 (rowPick r₁)
          have h₁ := hrowPick r₁
          have h₂ := heq ▸ hrowPick r₂
          exact (huniq_col r₁ h₁).trans (huniq_col r₂ h₂).symm
        let σ : Equiv.Perm (Fin n) := Equiv.ofBijective rowPick (Finite.injective_iff_bijective.mp hinj)
        have hb_eq : permWitness σ = b := by
          funext idx
          rw [← matIdx_matRow_matCol idx]
          let r := matRow idx
          let c := matCol idx
          simp only [permWitness, matCol_matIdx, matRow_matIdx]
          have hσr : σ r = rowPick r := rfl
          rw [hσr]
          obtain ⟨_, _, huniq_r⟩ := hall.1 r
          cases hbc : b (matIdx r c) with
          | true =>
              have heq := huniq_r c hbc
              have heq' := huniq_r (rowPick r) (hrowPick r)
              have hcr : matCol idx = rowPick r := heq.trans heq'.symm
              simp [hcr]
          | false =>
              have hne : matCol idx ≠ rowPick r := fun hc => by
                have hcb : c = rowPick r := hc
                rw [hcb, hrowPick r] at hbc; cases hbc
              simp [hne]
        exact hmem (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, hb_eq⟩)
      · by_cases hrow_all : ∀ r : Fin n, ∃! c : Fin n, b (matIdx r c) = true
        · have hcol_bad : ∃ c : Fin n, ¬ ∃! r : Fin n, b (matIdx r c) = true := by
            by_contra hno
            exact hall ⟨hrow_all, fun c => by by_contra hc; exact hno ⟨c, hc⟩⟩
          obtain ⟨c, hc⟩ := hcol_bad
          have hzero : (∏ c' : Fin n,
              if ∃! r : Fin n, b (matIdx r c') = true then (1 : Int) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])
          rw [hzero, mul_zero, zero_mul]
        · have hrow_bad : ∃ r : Fin n, ¬ ∃! c : Fin n, b (matIdx r c) = true := by
            by_contra hno
            exact hrow_all fun r => by by_contra hr; exact hno ⟨r, hr⟩
          obtain ⟨r, hr⟩ := hrow_bad
          have hzero : (∏ r' : Fin n,
              if ∃! c : Fin n, b (matIdx r' c) = true then (1 : Int) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
          rw [hzero, zero_mul, zero_mul]
  simp_rw [heval_each]
  rw [← Finset.sum_subset (Finset.subset_univ permSet)]
  · have hperm_eval : permFamily.eval n x =
        ∑ σ : Equiv.Perm (Fin n), ∏ r : Fin n, x (matIdx r (σ r)) := by
      rw [permFamily_eval_eq_matrix_permanent, ← Matrix.permanent_transpose]
      rfl
    have hmem_fn : ∀ σ : Equiv.Perm (Fin n),
        permWitness σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).image permWitness :=
      fun σ => Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩
    dsimp only [permSet]
    rw [Finset.sum_image (fun _ _ _ _ h => permWitness_injective n h), hperm_eval]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [hmem_fn σ, ↓reduceIte]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (σ r)]
    · simp [permWitness]
    · intro c _ hne; simp [permWitness, hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · intro b _ hb; simp [hb]

/-- `permFamily` belongs to `mVNP` via `permVerifierCirc`. -/
theorem permFamily_inMVNP : InMVNP permFamily := by
  refine ⟨⟨1, 2, fun n => by
      dsimp [permFamily]
      have : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
      omega⟩,
    ⟨1, 1, fun n => by
      unfold PolyFamily.degree permFamily
      dsimp only
      simp only [pow_one, one_mul]
      refine Finset.sup_le fun m hm => ?_
      obtain ⟨σ, rfl⟩ := mem_permSupport.mp hm
      rw [permMonomial_degree]
      omega⟩,
    fun n => n * n, permVerifierCirc,
    ⟨1, 2, fun n => by
      dsimp only
      have : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
      omega⟩,
    fun n => (MonoExpr.toCirc_wf_size (permVerifierExpr n)).1,
    ⟨16, 3, permVerifierCirc_size_bound⟩, fun n x => permVerifier_eval n x⟩

/-- **Unconditional Separation `mVP ⊊ mVNP` (`mvp_strict_subset_mvnp`):**
Every family in `mVP` lies in `mVNP`, whereas `permFamily ∈ mVNP \ mVP`. -/
theorem mvp_strict_subset_mvnp :
    (∀ F : PolyFamily, InMVP F → InMVNP F) ∧
      ∃ F : PolyFamily, F.IsMonotone ∧ InMVNP F ∧ ¬ InMVP F :=
  ⟨fun _ => mvp_subset_mvnp, permFamily, permFamily_isMonotone, permFamily_inMVNP,
    permFamily_not_inMVP⟩

/-! ## Section 3: Bird's `O(n ^ 4)` Division-Free Determinant, Matrix-Tree, & `mVP ⊊ VP` -/

/-- Expression for one `(i, j)` entry of `BirdDet.Spec.stepEntry` over DAG wires `A_w, F_w`. -/
def birdStepExpr {R : Type*} [Ring R] {N n : Nat}
    (A_w F_w : Fin n → Fin n → GenAlgWire R N) (i j : Fin n) : GenWireExpr R N :=
  let ks := (List.finRange n).filter (fun k => decide (i < k))
  let diagSum := GenWireExpr.bigSum (ks.map (fun k => .wire (F_w k k)))
  let rowSum := GenWireExpr.bigSum (ks.map (fun k => .mul (.wire (F_w i k)) (.wire (A_w k j))))
  .add (.mul (.neg diagSum) (.wire (A_w i j))) rowSum

private theorem birdStepExpr_spec {R : Type*} [CommRing R] {N n bound : Nat}
    (A_w F_w : Fin n → Fin n → GenAlgWire R N)
    (hA : ∀ i j, (A_w i j).valid bound = true)
    (hF : ∀ i j, (F_w i j).valid bound = true)
    (i j : Fin n) :
    (birdStepExpr A_w F_w i j).valid bound = true ∧
      (birdStepExpr A_w F_w i j).gateCount ≤ 3 * n + 3 ∧
      ∀ (valOf : GenAlgWire R N → R), (∀ c : R, valOf (.const c) = c) →
        (birdStepExpr A_w F_w i j).eval valOf =
          BirdDet.Spec.stepEntry
            (Matrix.of fun r c => valOf (A_w r c))
            (Matrix.of fun r c => valOf (F_w r c)) i j := by
  unfold birdStepExpr
  let ks := (List.finRange n).filter (fun k => decide (i < k))
  have hks_len : ks.length ≤ n :=
    Nat.le_trans (List.length_filter_le _ _) (by simp)
  obtain ⟨hv_d, hcnt_d, hev_d⟩ := GenWireExpr.bigSum_spec (bound := bound)
    (ks.map (fun k => GenWireExpr.wire (F_w k k))) (by
      intro e he
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
      exact hF k k)
  obtain ⟨hv_r, hcnt_r, hev_r⟩ := GenWireExpr.bigSum_spec (bound := bound)
    (ks.map (fun k => GenWireExpr.mul (.wire (F_w i k)) (.wire (A_w k j)))) (by
      intro e he
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
      dsimp [GenWireExpr.valid]
      rw [hF i k, hA k j]
      rfl)
  have hsum_d0 : ((ks.map (fun k => GenWireExpr.wire (F_w k k))).map
      GenWireExpr.gateCount).sum = 0 := by
    rw [List.map_map]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
    rfl
  have hsum_r1 : ((ks.map (fun k =>
      GenWireExpr.mul (.wire (F_w i k)) (.wire (A_w k j)))).map
      GenWireExpr.gateCount).sum ≤ n := by
    have hle := list_sum_map_le_length_mul ks
      (fun k => (GenWireExpr.mul (.wire (F_w i k)) (.wire (A_w k j))).gateCount) 1
      (fun _ _ => Nat.le_refl 1)
    rw [List.map_map]
    dsimp only [Function.comp_def]
    omega
  simp only [List.length_map] at hcnt_d hcnt_r
  have hks_nodup : ks.Nodup := (List.nodup_finRange n).filter _
  have hks_toFinset : ks.toFinset = Finset.Ioi i := by ext k; simp [ks]
  dsimp only [ks] at hv_d hv_r hcnt_d hcnt_r hev_d hev_r hsum_d0 hsum_r1 hks_len hks_nodup hks_toFinset
  refine ⟨by simp [GenWireExpr.valid, hv_d, hv_r, hA i j], ?_, ?_⟩
  · simp only [GenWireExpr.gateCount]
    omega
  · intro valOf hc
    simp only [GenWireExpr.eval, hev_d valOf hc, hev_r valOf hc, List.map_map,
      BirdDet.Spec.stepEntry_eq, Matrix.of_apply]
    have hsum1 : (((List.finRange n).filter (fun k => decide (i < k))).map
        ((GenWireExpr.eval valOf) ∘ fun k => GenWireExpr.wire (F_w k k))).sum =
        ∑ k ∈ Finset.Ioi i, valOf (F_w k k) := by
      rw [← hks_toFinset, List.sum_toFinset _ hks_nodup]; rfl
    have hsum2 : (((List.finRange n).filter (fun k => decide (i < k))).map
        ((GenWireExpr.eval valOf) ∘
          fun k => GenWireExpr.mul (.wire (F_w i k)) (.wire (A_w k j)))).sum =
        ∑ k ∈ Finset.Ioi i, valOf (F_w i k) * valOf (A_w k j) := by
      rw [← hks_toFinset, List.sum_toFinset _ hks_nodup]; rfl
    rw [hsum1, hsum2]

-- Sequentially compile an indexed list of `GenWireExpr`s onto `gs`, accumulating `(idx, outWire)`.
private def compileIndexedExprs {R : Type*} {N : Nat} {α : Type*} [DecidableEq α]
    (gs : List (GenAlgGate R N)) (defaultWire : GenAlgWire R N) :
    List (α × GenWireExpr R N) → List (GenAlgGate R N) × (α → GenAlgWire R N)
  | [] => (gs, fun _ => defaultWire)
  | (a, e) :: rest =>
      let (gs₁, w_a) := e.compile gs
      let (gs₂, f_rest) := compileIndexedExprs gs₁ defaultWire rest
      (gs₂, fun b => if b = a then w_a else f_rest b)

private theorem compileIndexedExprs_spec {R : Type*} [Ring R] {N : Nat} {α : Type*} [DecidableEq α]
    (defaultWire : GenAlgWire R N) (M_gate : Nat) :
    ∀ (items : List (α × GenWireExpr R N)) (gs : List (GenAlgGate R N)),
      (items.map Prod.fst).Nodup →
      GenGatesWF gs →
      defaultWire.valid gs.length = true →
      (∀ p ∈ items, p.2.valid gs.length = true ∧ p.2.gateCount ≤ M_gate) →
      let res := compileIndexedExprs gs defaultWire items
      GenGatesWF res.1 ∧
        res.1.length ≤ gs.length + items.length * M_gate ∧
        (∃ ext, res.1 = gs ++ ext) ∧
        (∀ b : α, (res.2 b).valid res.1.length = true) ∧
        ∀ (p : α × GenWireExpr R N), p ∈ items →
          ∀ (x : Fin N → R),
            (res.2 p.1).eval x (evalGenAlgGates x res.1 []) =
              p.2.eval (fun w => w.eval x (evalGenAlgGates x gs []))
  | [], gs, _, hWF, hdef, _ =>
      ⟨hWF, by simp [compileIndexedExprs], ⟨[], by simp [compileIndexedExprs]⟩,
        fun _ => hdef, fun _ hp => False.elim (List.not_mem_nil hp)⟩
  | (a, e) :: rest, gs, hnodup, hWF, hdef, hitems => by
      rw [List.map_cons, List.nodup_cons] at hnodup
      obtain ⟨ha_not_keys, hnodup_rest⟩ := hnodup
      have ⟨he_v, he_cnt⟩ := hitems (a, e) List.mem_cons_self
      obtain ⟨hWF₁, hlen₁, ⟨ext₁, hext₁⟩, hw_a_v, hw_a_ev⟩ :=
        GenWireExpr.compile_spec e gs hWF he_v
      have hdef₁ : defaultWire.valid (e.compile gs).1.length = true :=
        genWire_valid_mono (by omega) hdef
      have hrest_items : ∀ p ∈ rest,
          p.2.valid (e.compile gs).1.length = true ∧ p.2.gateCount ≤ M_gate := by
        intro p hp
        obtain ⟨hp_v, hp_c⟩ := hitems p (List.mem_cons_of_mem _ hp)
        exact ⟨GenWireExpr.valid_mono (by omega) hp_v, hp_c⟩
      obtain ⟨hWF₂, hlen₂, ⟨ext₂, hext₂⟩, hf_v, hf_ev⟩ :=
        compileIndexedExprs_spec defaultWire M_gate rest (e.compile gs).1
          hnodup_rest hWF₁ hdef₁ hrest_items
      dsimp only [compileIndexedExprs]
      refine ⟨hWF₂, ?_, ⟨ext₁ ++ ext₂, by rw [hext₂, hext₁, List.append_assoc]⟩, ?_, ?_⟩
      · have hec : (a, e).2.gateCount = e.gateCount := rfl
        rw [List.length_cons, Nat.succ_mul]
        omega
      · intro b
        by_cases hb : b = a
        · subst hb
          simp only [↓reduceIte]
          exact genWire_valid_mono (by rw [hext₂]; simp) hw_a_v
        · simp [hb, hf_v b]
      · intro p hp x
        rcases List.mem_cons.mp hp with rfl | hp_rest
        · simp only [↓reduceIte]
          rw [hext₂, genWire_eval_append x (e.compile gs).1 ext₂ hw_a_v]
          exact hw_a_ev x
        · have hne : p.1 ≠ a := fun heq =>
            ha_not_keys (heq ▸ List.mem_map.mpr ⟨p, hp_rest, rfl⟩)
          simp only [hne, ↓reduceIte]
          rw [hf_ev p hp_rest x]
          obtain ⟨hp_v, _⟩ := hitems p (List.mem_cons_of_mem _ hp_rest)
          refine GenWireExpr.eval_congr_valid (fun w hw => ?_) hp_v
          rw [hext₁]
          exact genWire_eval_append x gs ext₁ hw

/-- One layer of Bird's recurrence compiled onto `gs`, updating wire matrix `F_w` to `stepEntry A_w F_w`. -/
def compileBirdLayer {R : Type*} [Ring R] {N n : Nat}
    (gs : List (GenAlgGate R N)) (A_w F_w : Fin n → Fin n → GenAlgWire R N) :
    List (GenAlgGate R N) × (Fin n → Fin n → GenAlgWire R N) :=
  let pairs : List ((Fin n × Fin n) × GenWireExpr R N) :=
    ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)).map
      fun p => (p, birdStepExpr A_w F_w p.1 p.2)
  let (gs', lookup) := compileIndexedExprs gs (.const 0) pairs
  (gs', fun i j => lookup (i, j))

private theorem finRange_prod_nodup (n : Nat) :
    ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => (List.nodup_finRange n).map ?_, ?_⟩
  · intro j₁ j₂ h; injection h
  · refine (List.nodup_finRange n).pairwise_of_forall_ne fun i₁ _ i₂ _ hne => ?_
    intro p hp₁ hp₂
    obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hp₁
    obtain ⟨j₂, _, heq⟩ := List.mem_map.mp hp₂
    injection heq with hi _
    exact hne hi.symm

private theorem finRange_prod_length (n : Nat) :
    ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)).length = n * n := by
  rw [List.length_flatMap]
  simp [List.map_const', List.sum_replicate]

private theorem compileBirdLayer_spec {R : Type*} [CommRing R] {N n : Nat}
    (gs : List (GenAlgGate R N)) (A_w F_w : Fin n → Fin n → GenAlgWire R N)
    (hWF : GenGatesWF gs)
    (hA : ∀ i j, (A_w i j).valid gs.length = true)
    (hF : ∀ i j, (F_w i j).valid gs.length = true) :
    let res := compileBirdLayer gs A_w F_w
    GenGatesWF res.1 ∧
      res.1.length ≤ gs.length + n * n * (3 * n + 3) ∧
      (∃ ext, res.1 = gs ++ ext) ∧
      (∀ i j, (res.2 i j).valid res.1.length = true) ∧
      ∀ (x : Fin N → R) (i j : Fin n),
        (res.2 i j).eval x (evalGenAlgGates x res.1 []) =
          BirdDet.Spec.stepEntry
            (Matrix.of fun r c => (A_w r c).eval x (evalGenAlgGates x gs []))
            (Matrix.of fun r c => (F_w r c).eval x (evalGenAlgGates x gs [])) i j := by
  let grid := (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)
  let pairs := grid.map fun p => (p, birdStepExpr A_w F_w p.1 p.2)
  have hkeys : pairs.map Prod.fst = grid := by
    dsimp [pairs]; rw [List.map_map]; simp [Function.comp_def]
  have hnodup : (pairs.map Prod.fst).Nodup := hkeys ▸ finRange_prod_nodup n
  have hitems : ∀ p ∈ pairs, p.2.valid gs.length = true ∧ p.2.gateCount ≤ 3 * n + 3 := by
    intro p hp
    obtain ⟨ij, _, rfl⟩ := List.mem_map.mp hp
    have hb := birdStepExpr_spec A_w F_w hA hF ij.1 ij.2
    exact ⟨hb.1, hb.2.1⟩
  obtain ⟨hWF', hlen', hext', hv', hev'⟩ :=
    compileIndexedExprs_spec (R := R) (N := N) (.const 0) (3 * n + 3) pairs gs hnodup hWF rfl hitems
  have hplen : pairs.length = n * n := by
    rw [List.length_map]; exact finRange_prod_length n
  dsimp only [compileBirdLayer]
  refine ⟨hWF', by rw [hplen] at hlen'; exact hlen', hext',
    fun i j => hv' (i, j), ?_⟩
  intro x i j
  have hmem_grid : (i, j) ∈ grid := by
    refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have hmem_pairs : ((i, j), birdStepExpr A_w F_w i j) ∈ pairs :=
    List.mem_map.mpr ⟨(i, j), hmem_grid, rfl⟩
  rw [hev' _ hmem_pairs x]
  exact (birdStepExpr_spec A_w F_w hA hF i j).2.2
    (fun w => w.eval x (evalGenAlgGates x gs [])) (fun _ => rfl)

/-- Iterate `t` layers of Bird's matrix recurrence on `gs`. -/
def compileBirdIter {R : Type*} [Ring R] {N n : Nat}
    (A_w : Fin n → Fin n → GenAlgWire R N) :
    Nat → List (GenAlgGate R N) → (Fin n → Fin n → GenAlgWire R N) →
      List (GenAlgGate R N) × (Fin n → Fin n → GenAlgWire R N)
  | 0, gs, F_w => (gs, F_w)
  | t + 1, gs, F_w =>
      let (gs₁, F₁) := compileBirdIter A_w t gs F_w
      compileBirdLayer gs₁ A_w F₁

private theorem compileBirdIter_spec {R : Type*} [CommRing R] {N n : Nat}
    (A_w : Fin n → Fin n → GenAlgWire R N) :
    ∀ (t : Nat) (gs : List (GenAlgGate R N)) (F_w : Fin n → Fin n → GenAlgWire R N),
      GenGatesWF gs →
      (∀ i j, (A_w i j).valid gs.length = true) →
      (∀ i j, (F_w i j).valid gs.length = true) →
      let res := compileBirdIter A_w t gs F_w
      GenGatesWF res.1 ∧
        res.1.length ≤ gs.length + t * (n * n * (3 * n + 3)) ∧
        (∃ ext, res.1 = gs ++ ext) ∧
        (∀ i j, (res.2 i j).valid res.1.length = true) ∧
        ∀ (x : Fin N → R),
          (Matrix.of fun i j => (res.2 i j).eval x (evalGenAlgGates x res.1 [])) =
            (BirdDet.Spec.stepEntry
              (Matrix.of fun r c => (A_w r c).eval x (evalGenAlgGates x gs [])))^[t]
              (Matrix.of fun r c => (F_w r c).eval x (evalGenAlgGates x gs []))
  | 0, gs, F_w, hWF, _, hF =>
      ⟨hWF, by simp [compileBirdIter], ⟨[], by simp [compileBirdIter]⟩, hF,
        fun _ => by simp [compileBirdIter]⟩
  | t + 1, gs, F_w, hWF, hA, hF => by
      obtain ⟨hWF₁, hlen₁, ⟨ext₁, hext₁⟩, hF₁_v, hF₁_ev⟩ :=
        compileBirdIter_spec A_w t gs F_w hWF hA hF
      let gs₁ := (compileBirdIter A_w t gs F_w).1
      let F₁ := (compileBirdIter A_w t gs F_w).2
      have hA₁ : ∀ i j, (A_w i j).valid gs₁.length = true :=
        fun i j => genWire_valid_mono (by dsimp [gs₁]; rw [hext₁]; simp) (hA i j)
      obtain ⟨hWF₂, hlen₂, ⟨ext₂, hext₂⟩, hF₂_v, hF₂_ev⟩ :=
        compileBirdLayer_spec gs₁ A_w F₁ hWF₁ hA₁ hF₁_v
      dsimp only [gs₁, F₁] at hlen₂ hext₂ hF₂_v
      dsimp only [compileBirdIter]
      refine ⟨hWF₂, ?_, ⟨ext₁ ++ ext₂, by rw [hext₂, hext₁, List.append_assoc]⟩, hF₂_v, ?_⟩
      · rw [Nat.succ_mul]
        omega
      · intro x
        ext i j
        rw [Matrix.of_apply, hF₂_ev x i j]
        have hA_eq : (Matrix.of fun r c => (A_w r c).eval x (evalGenAlgGates x gs₁ [])) =
            (Matrix.of fun r c => (A_w r c).eval x (evalGenAlgGates x gs [])) := by
          ext r c
          simp only [Matrix.of_apply]
          dsimp [gs₁]
          rw [hext₁]
          exact genWire_eval_append x gs ext₁ (hA r c)
        rw [hA_eq, hF₁_ev x, Function.iterate_succ_apply']

/-- **Universal `O(n ^ 4)` Division-Free Determinant Compiler (`compileBirdDet`):**
Given any well-formed DAG gate list `gs` and wire matrix `A_w` computing an `n × n`
matrix `A(x)`, appends `≤ 3 * n ^ 4 + 3 * n ^ 3 + 1` gates computing `Matrix.det (A(x))`. -/
def compileBirdDet {R : Type*} [CommRing R] {N n : Nat}
    (gs : List (GenAlgGate R N)) (A_w : Fin n → Fin n → GenAlgWire R N) :
    GenAlgCirc R N :=
  match n with
  | 0 => { gates := gs, output := .const 1 }
  | k + 1 =>
      let (gs₁, F_final) := compileBirdIter A_w k gs A_w
      let (gs₂, w_out) := emitGenGate gs₁ (.mul (.const ((-1 : R) ^ k)) (F_final 0 0))
      { gates := gs₂, output := w_out }

private theorem birdDetSpec_eq_det_local {R : Type*} [CommRing R] {n : Nat}
    (M : Matrix (Fin n) (Fin n) R) :
    M.det = BirdDet.Spec.birdDet M := by
  let A : Array R := Array.ofFn (fun k : Fin (n * n) => M k.divNat k.modNat)
  have hA : A.size = n * n := Array.size_ofFn
  have hM : Matrix.ofArray A hA = M := Matrix.ofArray_ofFn M
  have hsum_ico : ∀ (lo : Nat) (f : Nat → R),
      BirdDet.sumFrom n lo f = ∑ k ∈ Finset.Ico lo n, f k := by
    intro lo f
    induction lo using BirdDet.sumFrom_induct n with
    | step lo hlo ih =>
        rw [BirdDet.sumFrom_step n lo f hlo, ih, ← Finset.sum_eq_sum_Ico_succ_bot hlo f]
    | stop lo hlo =>
        rw [BirdDet.sumFrom_stop n lo f hlo, Finset.Ico_eq_empty hlo, Finset.sum_empty]
  have hsum_tail : ∀ (i : Fin n) (f : Nat → R),
      BirdDet.sumFrom n (i.val + 1) f = ∑ k ∈ Finset.Ioi i, f k.val := by
    intro i f
    rw [hsum_ico]
    have hIco : Finset.Ico (i.val + 1) n = (Finset.Ioi i).image Fin.val := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_Ioi]
      exact ⟨fun ⟨hi, hm⟩ => ⟨⟨m, hm⟩, hi, rfl⟩,
        fun ⟨k, hk, heq⟩ => ⟨heq ▸ hk, heq ▸ k.isLt⟩⟩
    rw [hIco, Finset.sum_image (fun a _ b _ h => Fin.ext h)]
  have hstep : ∀ (t : Nat) (i j : Fin n),
      ((BirdDet.stepEntry n A)^[t] (BirdDet.get n A)) i.val j.val =
        (BirdDet.Spec.stepEntry (Matrix.ofArray A hA))^[t] (Matrix.ofArray A hA) i j := by
    intro t
    induction t with
    | zero =>
        intro i j
        rw [Function.iterate_zero_apply, Function.iterate_zero_apply, Matrix.ofArray_eq_of_getD]
        rfl
    | succ t ih =>
        intro i j
        simp_rw [Function.iterate_succ_apply', BirdDet.stepEntry_eq, BirdDet.Spec.stepEntry_eq,
          hsum_tail, ih, Matrix.ofArray_eq_of_getD, Matrix.of_apply, BirdDet.get_eq]
  have hspec_eq : BirdDet.birdDet n A = BirdDet.Spec.birdDet M := by
    rw [← hM]
    cases n with
    | zero => rw [BirdDet.birdDet_zero, BirdDet.Spec.birdDetSpec_zero]
    | succ k => simp [BirdDet.birdDet_succ, BirdDet.Spec.birdDetSpec_succ, ← hstep k 0 0]
  rw [← hM, BirdDet.det_eq_birdDet A hA, hspec_eq, hM]

/-- Correctness, `WellFormed`ness, and `O(n ^ 4)` gate-count bound for `compileBirdDet`. -/
theorem compileBirdDet_spec {R : Type*} [CommRing R] {N n : Nat}
    (gs : List (GenAlgGate R N)) (A_w : Fin n → Fin n → GenAlgWire R N)
    (hWF : GenGatesWF gs)
    (hA : ∀ i j, (A_w i j).valid gs.length = true) :
    (compileBirdDet gs A_w).WellFormed ∧
      (compileBirdDet gs A_w).size ≤ gs.length + 3 * n ^ 4 + 3 * n ^ 3 + 1 ∧
      ∀ x : Fin N → R,
        evalGen (compileBirdDet gs A_w) x =
          (Matrix.of fun i j => (A_w i j).eval x (evalGenAlgGates x gs [])).det := by
  cases n with
  | zero =>
      dsimp [compileBirdDet]
      refine ⟨⟨rfl, hWF⟩, by simp [GenAlgCirc.size], fun x => ?_⟩
      simp [evalGen, GenAlgWire.eval]
  | succ k =>
      obtain ⟨hWF₁, hlen₁, _, hF_v, hF_ev⟩ :=
        compileBirdIter_spec A_w k gs A_w hWF hA hA
      let gs₁ := (compileBirdIter A_w k gs A_w).1
      let F_final := (compileBirdIter A_w k gs A_w).2
      have hg_v : (GenAlgGate.mul (.const ((-1 : R) ^ k)) (F_final 0 0)).valid gs₁.length = true := by
        dsimp [GenAlgGate.valid, GenAlgWire.valid, gs₁, F_final]
        exact hF_v 0 0
      obtain ⟨hWF₂, hlen₂, hw_v, hw_ev⟩ :=
        emitGenGate_spec gs₁ (.mul (.const ((-1 : R) ^ k)) (F_final 0 0)) hWF₁ hg_v
      dsimp only [gs₁, F_final] at hlen₂ hw_v hw_ev hWF₂
      dsimp only [compileBirdDet]
      refine ⟨⟨hw_v, hWF₂⟩, ?_, ?_⟩
      · simp only [GenAlgCirc.size]
        have hbound : k * ((k + 1) * (k + 1) * (3 * (k + 1) + 3)) + 1 ≤
            3 * (k + 1) ^ 4 + 3 * (k + 1) ^ 3 + 1 := by
          have : 3 * (k + 1) ^ 4 + 3 * (k + 1) ^ 3 + 1 =
              k * ((k + 1) * (k + 1) * (3 * (k + 1) + 3)) + 1 +
                (3 * (k + 1) ^ 3 + 3 * (k + 1) ^ 2) := by ring
          omega
        omega
      · intro x
        unfold evalGen
        dsimp only
        rw [hw_ev x]
        dsimp [GenAlgGate.eval]
        have hc_ev : (GenAlgWire.const ((-1 : R) ^ k)).eval x
            (evalGenAlgGates x (compileBirdIter A_w k gs A_w).1 []) = (-1 : R) ^ k := rfl
        have h00 := congrFun (congrFun (hF_ev x) 0) 0
        simp only [Matrix.of_apply] at h00
        rw [hc_ev, h00, birdDetSpec_eq_det_local, BirdDet.Spec.birdDetSpec_succ]

/-- Explicit `O(n ^ 4)` division-free `GenAlgCirc R (n * n)` computing `Matrix.det`
directly on the `n × n` matrix of input variables `x_{i, j}` over any `[CommRing R]`. -/
def birdDetCirc (R : Type*) [CommRing R] (n : Nat) : GenAlgCirc R (n * n) :=
  compileBirdDet [] (fun i j => .var (matIdx i j))

/-- Correctness, `WellFormed`ness, and `≤ 3 * n ^ 4 + 3 * n ^ 3 + 1` gate bound for `birdDetCirc`. -/
theorem birdDetCirc_spec (R : Type*) [CommRing R] (n : Nat) :
    (birdDetCirc R n).WellFormed ∧
      (birdDetCirc R n).size ≤ 3 * n ^ 4 + 3 * n ^ 3 + 1 ∧
      ∀ x : Fin (n * n) → R,
        evalGen (birdDetCirc R n) x = (Matrix.of fun i j => x (matIdx i j)).det := by
  unfold birdDetCirc
  have h0WF : GenGatesWF ([] : List (GenAlgGate R (n * n))) :=
    fun _ hi => absurd hi (Nat.not_lt_zero _)
  obtain ⟨hWF, hsz, hev⟩ := compileBirdDet_spec [] (fun i j => .var (matIdx i j)) h0WF
    (fun _ _ => rfl)
  exact ⟨hWF, by simpa using hsz, fun x => hev x⟩

/-! ### Tutte's Directed Matrix-Tree Theorem & Cayley Count `(n + 1) ^ (n - 1)` -/

/-- Variable index `u * (n + 1) + p : Fin (n * (n + 1))` for directed edge `(u.succ → p)`. -/
def dirEdgeIdx {n : Nat} (u : Fin n) (p : Fin (n + 1)) : Fin (n * (n + 1)) :=
  ⟨u.val * (n + 1) + p.val, by
    have hu : u.val + 1 ≤ n := u.isLt
    have hp : p.val < n + 1 := p.isLt
    calc
      u.val * (n + 1) + p.val < u.val * (n + 1) + (n + 1) := Nat.add_lt_add_left hp _
      _ = (u.val + 1) * (n + 1) := by ring
      _ ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) hu⟩

/-- Source coordinate `idx / (n + 1) : Fin n` of `idx : Fin (n * (n + 1))`. -/
def dirEdgeSrc {n : Nat} (idx : Fin (n * (n + 1))) : Fin n :=
  ⟨idx.val / (n + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr idx.isLt⟩

/-- Destination coordinate `idx % (n + 1) : Fin (n + 1)` of `idx : Fin (n * (n + 1))`. -/
def dirEdgeDst {n : Nat} (idx : Fin (n * (n + 1))) : Fin (n + 1) :=
  ⟨idx.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- `dirEdgeSrc (dirEdgeIdx u p) = u`. -/
@[simp]
theorem dirEdgeSrc_dirEdgeIdx {n : Nat} (u : Fin n) (p : Fin (n + 1)) :
    dirEdgeSrc (dirEdgeIdx u p) = u := by
  ext
  dsimp [dirEdgeSrc, dirEdgeIdx]
  rw [Nat.mul_comm u.val (n + 1), Nat.mul_add_div (Nat.succ_pos n),
    Nat.div_eq_of_lt p.isLt, Nat.add_zero]

/-- `dirEdgeDst (dirEdgeIdx u p) = p`. -/
@[simp]
theorem dirEdgeDst_dirEdgeIdx {n : Nat} (u : Fin n) (p : Fin (n + 1)) :
    dirEdgeDst (dirEdgeIdx u p) = p := by
  ext
  dsimp [dirEdgeDst, dirEdgeIdx]
  rw [Nat.mul_comm u.val (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt p.isLt]

/-- `dirEdgeIdx (dirEdgeSrc idx) (dirEdgeDst idx) = idx`. -/
@[simp]
theorem dirEdgeIdx_src_dst {n : Nat} (idx : Fin (n * (n + 1))) :
    dirEdgeIdx (dirEdgeSrc idx) (dirEdgeDst idx) = idx := by
  ext
  dsimp [dirEdgeIdx, dirEdgeSrc, dirEdgeDst]
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- Bijection `(Fin n × Fin (n + 1)) ≃ Fin (n * (n + 1))`. -/
def dirEdgeEquiv (n : Nat) : Fin n × Fin (n + 1) ≃ Fin (n * (n + 1)) where
  toFun q := dirEdgeIdx q.1 q.2
  invFun idx := (dirEdgeSrc idx, dirEdgeDst idx)
  left_inv q := by ext <;> simp
  right_inv idx := dirEdgeIdx_src_dst idx

private theorem sum_dirEdge_eq {M : Type*} [AddCommMonoid M] {n : Nat}
    (f : Fin (n * (n + 1)) → M) :
    (∑ idx : Fin (n * (n + 1)), f idx) =
      ∑ u : Fin n, ∑ p : Fin (n + 1), f (dirEdgeIdx u p) := by
  rw [← Equiv.sum_comp (dirEdgeEquiv n)]
  dsimp [dirEdgeEquiv]
  rw [← Finset.univ_product_univ, Finset.sum_product]

private theorem prod_dirEdge_eq {M : Type*} [CommMonoid M] {n : Nat}
    (f : Fin (n * (n + 1)) → M) :
    (∏ idx : Fin (n * (n + 1)), f idx) =
      ∏ u : Fin n, ∏ p : Fin (n + 1), f (dirEdgeIdx u p) := by
  rw [← Equiv.prod_comp (dirEdgeEquiv n)]
  dsimp [dirEdgeEquiv]
  rw [← Finset.univ_product_univ, Finset.prod_product]

/-- One parent-pointer step `0 ↦ 0, u.succ ↦ f u` on `Fin (n + 1)`. -/
def arbStep {n : Nat} (f : Fin n → Fin (n + 1)) : Fin (n + 1) → Fin (n + 1) :=
  Fin.cases 0 f

/-- Computable Boolean test for whether `f : Fin n → Fin (n + 1)` forms a directed
spanning arborescence rooted at `0` (every vertex reaches `0` in `n` parent steps). -/
def IsArborescence {n : Nat} (f : Fin n → Fin (n + 1)) : Bool :=
  decide (∀ u : Fin n, (arbStep f)^[n] u.succ = 0)

private theorem arbStep_zero {n : Nat} (f : Fin n → Fin (n + 1)) :
    arbStep f 0 = 0 := rfl

private theorem arbStep_succ {n : Nat} (f : Fin n → Fin (n + 1)) (u : Fin n) :
    arbStep f u.succ = f u := rfl

private theorem arbStep_iter_zero {n : Nat} (f : Fin n → Fin (n + 1)) :
    ∀ t : Nat, (arbStep f)^[t] 0 = 0
  | 0 => rfl
  | t + 1 => by rw [Function.iterate_succ_apply, arbStep_zero, arbStep_iter_zero f t]

private theorem isArborescence_no_self_loop {n : Nat} {f : Fin n → Fin (n + 1)}
    (hf : IsArborescence f = true) (u : Fin n) : f u ≠ u.succ := by
  intro hloop
  have hreach := (of_decide_eq_true hf) u
  have hfix : ∀ t : Nat, (arbStep f)^[t] u.succ = u.succ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, arbStep_succ, hloop]
  rw [hfix n] at hreach
  exact Fin.succ_ne_zero u hreach

/-- Monomial `∏ u : Fin n, x_{u, f(u)}` of a parent map `f : Fin n → Fin (n + 1)`. -/
def arbMonomial {n : Nat} (f : Fin n → Fin (n + 1)) : Monomial (n * (n + 1)) :=
  ⟨fun idx => if dirEdgeDst idx = f (dirEdgeSrc idx) then 1 else 0⟩

/-- Exponent of `arbMonomial f` at `(u, p)`. -/
@[simp]
theorem arbMonomial_exp_dirEdgeIdx {n : Nat} (f : Fin n → Fin (n + 1))
    (u : Fin n) (p : Fin (n + 1)) :
    (arbMonomial f).exp (dirEdgeIdx u p) = if p = f u then 1 else 0 := by
  simp [arbMonomial]

/-- `arbMonomial` is injective on `Fin n → Fin (n + 1)`. -/
theorem arbMonomial_injective (n : Nat) :
    Function.Injective (@arbMonomial n) := by
  intro f g h
  funext u
  have hexp := congrFun (congrArg Monomial.exp h) (dirEdgeIdx u (f u))
  simp only [arbMonomial_exp_dirEdgeIdx, ↓reduceIte] at hexp
  by_cases hfg : f u = g u
  · exact hfg
  · simp [hfg] at hexp

/-- Every `arbMonomial f` has total degree `n`. -/
@[simp]
theorem arbMonomial_degree {n : Nat} (f : Fin n → Fin (n + 1)) :
    (arbMonomial f).degree = n := by
  unfold Monomial.degree
  rw [sum_dirEdge_eq]
  simp_rw [arbMonomial_exp_dirEdgeIdx]
  simp

/-- Evaluating `arbMonomial f` on `x` yields `∏ u : Fin n, x (dirEdgeIdx u (f u))`. -/
theorem arbMonomial_eval {n : Nat} {R : Type*} [CommSemiring R]
    (f : Fin n → Fin (n + 1)) (x : Fin (n * (n + 1)) → R) :
    (arbMonomial f).eval x = ∏ u : Fin n, x (dirEdgeIdx u (f u)) := by
  unfold Monomial.eval
  rw [prod_dirEdge_eq]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [Finset.prod_eq_single (f u)]
  · simp
  · intro p _ hne; simp [hne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Finite set of all directed spanning arborescences on `Fin (n + 1)` rooted at `0`. -/
def arborescenceFuncs (n : Nat) : Finset (Fin n → Fin (n + 1)) :=
  Finset.univ.filter (fun f => IsArborescence f = true)

/-- Monomial support of the Directed Spanning Arborescence polynomial. -/
def arborescenceSupport (n : Nat) : Finset (Monomial (n * (n + 1))) :=
  (arborescenceFuncs n).image arbMonomial

/-- Membership in `arborescenceSupport n`. -/
@[simp]
theorem mem_arborescenceSupport {n : Nat} {m : Monomial (n * (n + 1))} :
    m ∈ arborescenceSupport n ↔
      ∃ f : Fin n → Fin (n + 1), IsArborescence f = true ∧ arbMonomial f = m := by
  simp [arborescenceSupport, arborescenceFuncs]

/-- Formal `PolyFamily` for the Directed Spanning Arborescence polynomial (`{0, 1}` coefficients). -/
def arborescenceFamily : PolyFamily where
  numVars n := n * (n + 1)
  supp n := arborescenceSupport n
  coeff n m := if m ∈ arborescenceSupport n then 1 else 0
  mem_supp_iff n m := by
    by_cases hm : m ∈ arborescenceSupport n <;> simp [hm]

/-- `arborescenceFamily` is a monotone polynomial family (`{0, 1}` coefficients). -/
theorem arborescenceFamily_isMonotone : arborescenceFamily.IsMonotone := by
  intro n m
  dsimp [arborescenceFamily]
  split_ifs <;> omega

/-- Elementary incidence row `e_u` (for `p = 0`) or `e_u - e_v` (for `p = v.succ`). -/
def elemArbRow {n : Nat} {R : Type*} [Ring R] (u : Fin n) (p : Fin (n + 1)) : Fin n → R :=
  Fin.cases
    (fun j => if j = u then 1 else 0)
    (fun v j => (if j = u then 1 else 0) - (if j = v then 1 else 0))
    p

/-- Base `{0, +1, -1}` incidence matrix `M_f` of a parent map `f : Fin n → Fin (n + 1)`. -/
def arbBaseMatrix {n : Nat} (R : Type*) [Ring R]
    (f : Fin n → Fin (n + 1)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of (fun u j => elemArbRow u (f u) j)

/-- Reduced `n × n` directed Laplacian matrix `L(x)` of `K_{n + 1}` rooted at `0`. -/
def reducedDirLaplacian {n : Nat} {R : Type*} [CommRing R]
    (x : Fin (n * (n + 1)) → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of (fun u j => ∑ p : Fin (n + 1), x (dirEdgeIdx u p) * elemArbRow u p j)

private theorem update_zero_preserves_arborescence {n : Nat}
    {f : Fin n → Fin (n + 1)} (hf : IsArborescence f = true) (u₀ : Fin n) :
    IsArborescence (Function.update f u₀ 0) = true := by
  let f' := Function.update f u₀ 0
  have hpres : ∀ (s : Nat) (z : Fin (n + 1)),
      (arbStep f)^[s] z = 0 → (arbStep f')^[s] z = 0 := by
    intro s
    induction s with
    | zero => intro z hz; exact hz
    | succ s ih =>
        intro z hz
        rw [Function.iterate_succ_apply] at hz ⊢
        refine Fin.cases ?_ (fun v hv => ?_) z hz
        · intro _; exact arbStep_iter_zero f' s
        · by_cases hvu : v = u₀
          · subst hvu
            have h0 : arbStep f' v.succ = 0 := by simp [arbStep, f']
            rw [h0]
            exact arbStep_iter_zero f' s
          · have heq : arbStep f' v.succ = arbStep f v.succ := by simp [arbStep, f', hvu]
            rw [heq]
            exact ih _ hv
  exact decide_eq_true fun u => hpres n u.succ ((of_decide_eq_true hf) u)

private theorem det_arbBaseMatrix_of_arborescence {n : Nat} :
    ∀ {f : Fin n → Fin (n + 1)}, IsArborescence f = true →
      (arbBaseMatrix Int f).det = 1 := by
  -- Strong induction on the number of non-root pointers `{u | f u ≠ 0}.card`.
  suffices ∀ (wgt : Nat) (f : Fin n → Fin (n + 1)),
      (Finset.univ.filter (fun u : Fin n => f u ≠ 0)).card = wgt →
      IsArborescence f = true → (arbBaseMatrix Int f).det = 1 from
    fun {f} hf => this _ f rfl hf
  intro wgt
  induction wgt using Nat.strongRecOn with
  | ind wgt ih =>
      intro f hwgt hf
      by_cases hemp : (Finset.univ.filter (fun u : Fin n => f u ≠ 0)).Nonempty
      · obtain ⟨u₀, hu₀_mem⟩ := hemp
        have hu₀_nz : f u₀ ≠ 0 := (Finset.mem_filter.mp hu₀_mem).2
        have hreach_n : (arbStep f)^[n] u₀.succ = 0 := (of_decide_eq_true hf) u₀
        -- Walk along `arbStep f` from `u₀.succ` to find `u, w` with `f u = w.succ` and `f w = 0`.
        have hex_pair : ∃ u w : Fin n, f u = w.succ ∧ f w = 0 := by
          have hstep : ∀ (t : Nat) (z : Fin (n + 1)),
              z ≠ 0 → arbStep f z ≠ 0 → (arbStep f)^[t] z = 0 →
              ∃ u w : Fin n, f u = w.succ ∧ f w = 0 := by
            intro t
            induction t with
            | zero => intro z hz _ h0; exact False.elim (hz h0)
            | succ t iht =>
                intro z hz hnext h0
                rw [Function.iterate_succ_apply] at h0
                obtain ⟨u, rfl⟩ := Fin.eq_succ_of_ne_zero hz
                obtain ⟨w, hw⟩ := Fin.eq_succ_of_ne_zero hnext
                have hfu : f u = w.succ := hw
                by_cases hfw : f w = 0
                · exact ⟨u, w, hfu, hfw⟩
                · exact iht w.succ (Fin.succ_ne_zero w) hfw (hw ▸ h0)
          exact hstep n u₀.succ (Fin.succ_ne_zero u₀) hu₀_nz hreach_n
        obtain ⟨u, w, hfu, hfw⟩ := hex_pair
        have huw : u ≠ w := fun heq => by rw [heq, hfw] at hfu; exact Fin.succ_ne_zero w hfu.symm
        let f' := Function.update f u 0
        have hf'_arb : IsArborescence f' = true := update_zero_preserves_arborescence hf u
        have hdet_eq : (arbBaseMatrix Int f).det = (arbBaseMatrix Int f').det := by
          have hupd : (arbBaseMatrix Int f).updateRow u
              (arbBaseMatrix Int f u + arbBaseMatrix Int f w) = arbBaseMatrix Int f' := by
            ext i j
            by_cases hi : i = u
            · subst hi
              simp [Matrix.updateRow_self, arbBaseMatrix, f', hfu, hfw, elemArbRow]
            · simp [arbBaseMatrix, f', hi]
          rw [← hupd, Matrix.det_updateRow_add_self _ huw]
        have hwgt_lt : (Finset.univ.filter (fun v : Fin n => f' v ≠ 0)).card < wgt := by
          rw [← hwgt]
          refine Finset.card_lt_card ⟨?_, ?_⟩
          · intro v hv
            have hv' : f' v ≠ 0 := (Finset.mem_filter.mp hv).2
            have hvu : v ≠ u := fun heq => hv' (by subst heq; simp [f'])
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [f', hvu] using hv'⟩
          · intro hsub
            have hu_in : u ∈ Finset.univ.filter (fun v : Fin n => f v ≠ 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu ▸ Fin.succ_ne_zero w⟩
            have hu_in' := hsub hu_in
            have := (Finset.mem_filter.mp hu_in').2
            simp [f'] at this
        rw [hdet_eq]
        exact ih _ hwgt_lt f' rfl hf'_arb
      · have hall0 : ∀ u : Fin n, f u = 0 := by
          intro u
          by_contra hnz
          exact hemp ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩⟩
        have hmat1 : arbBaseMatrix Int f = 1 := by
          ext u j
          simp [arbBaseMatrix, hall0 u, elemArbRow, Matrix.one_apply, eq_comm]
        rw [hmat1, Matrix.det_one]

private theorem det_arbBaseMatrix_of_not_arborescence {n : Nat}
    {f : Fin n → Fin (n + 1)} (hf : IsArborescence f = false) :
    (arbBaseMatrix Int f).det = 0 := by
  have hnot : ¬ ∀ u : Fin n, (arbStep f)^[n] u.succ = 0 := by
    intro hall
    have : IsArborescence f = true := decide_eq_true hall
    rw [hf] at this
    cases this
  have hex_u₀ : ∃ u₀ : Fin n, (arbStep f)^[n] u₀.succ ≠ 0 := by
    by_contra hno
    exact hnot fun u => by by_contra hu; exact hno ⟨u, hu⟩
  obtain ⟨u₀, hu₀⟩ := hex_u₀
  -- Every iterate `≤ n` from `u₀.succ` is nonzero.
  have hnz_le : ∀ t ≤ n, (arbStep f)^[t] u₀.succ ≠ 0 := by
    intro t ht h0
    have hrem : n = (n - t) + t := by omega
    have hiter : (arbStep f)^[(n - t) + t] u₀.succ = 0 := by
      rw [Function.iterate_add_apply, h0, arbStep_iter_zero]
    have hiter' : (arbStep f)^[n] u₀.succ = 0 := by
      simpa [← hrem] using hiter
    exact hu₀ hiter'
  -- Map `t : Fin (n + 1)` to `Fin.pred ((arbStep f)^[t] u₀.succ) _ : Fin n`; pigeonhole gives `a < b`.
  let seq (t : Fin (n + 1)) : Fin n :=
    (arbStep f)^[t.val] u₀.succ |>.pred (hnz_le t.val (Nat.le_of_lt_succ t.isLt))
  have hcard_lt : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨t₁, t₂, hne_t, hseq_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt seq hcard_lt
  have hex_ab : ∃ a b : Nat, a < b ∧ b ≤ n ∧
      (arbStep f)^[a] u₀.succ = (arbStep f)^[b] u₀.succ := by
    have hval_eq : (arbStep f)^[t₁.val] u₀.succ = (arbStep f)^[t₂.val] u₀.succ := by
      have := congrArg Fin.succ hseq_eq
      simpa [seq] using this
    by_cases hlt : t₁.val < t₂.val
    · exact ⟨t₁.val, t₂.val, hlt, Nat.le_of_lt_succ t₂.isLt, hval_eq⟩
    · have hgt : t₂.val < t₁.val := by
        have hne_val : t₁.val ≠ t₂.val := fun h => hne_t (Fin.ext h)
        omega
      exact ⟨t₂.val, t₁.val, hgt, Nat.le_of_lt_succ t₁.isLt, hval_eq.symm⟩
  obtain ⟨a, b, hab_lt, hb_le, hperiod0⟩ := hex_ab
  let p := b - a
  have hp_pos : 0 < p := by omega
  let z₀ := (arbStep f)^[a] u₀.succ
  have hz₀_period : (arbStep f)^[p] z₀ = z₀ := by
    dsimp [z₀]
    rw [← Function.iterate_add_apply, show p + a = b by omega]
    exact hperiod0.symm
  have hz_nz : ∀ r : Nat, (arbStep f)^[r] z₀ ≠ 0 := by
    intro r
    have hmod_eq : ∀ q : Nat, (arbStep f)^[q * p + r % p] z₀ = (arbStep f)^[r % p] z₀ := by
      intro q
      induction q with
      | zero => simp
      | succ q ihq =>
          have h1 : (q + 1) * p + r % p = (q * p + r % p) + p := by ring
          rw [h1, Function.iterate_add_apply, hz₀_period, ihq]
    have hr_decomp : r = (r / p) * p + r % p := (Nat.div_add_mod' r p).symm
    rw [hr_decomp, hmod_eq (r / p)]
    dsimp [z₀]
    rw [← Function.iterate_add_apply]
    have hlt_p : r % p < p := Nat.mod_lt r hp_pos
    exact hnz_le (r % p + a) (by omega)
  let cycElem (r : Nat) : Fin n := ((arbStep f)^[r] z₀).pred (hz_nz r)
  let C : Finset (Fin n) := (Finset.range p).image cycElem
  have hC_ne : C.Nonempty := ⟨cycElem 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp_pos, rfl⟩⟩
  -- For every `u ∈ C`, `f u = (next u).succ` for some `next u ∈ C`, and `next` is surjective on `C`.
  have hC_closed : ∀ u ∈ C, ∃ w ∈ C, f u = w.succ := by
    intro u hu
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
    have hr_lt : r < p := Finset.mem_range.mp hr
    have hsucc_u : (cycElem r).succ = (arbStep f)^[r] z₀ := Fin.succ_pred _ _
    have hfu : f (cycElem r) = (arbStep f)^[r + 1] z₀ := by
      rw [← arbStep_succ f, hsucc_u, ← Function.iterate_succ_apply' (arbStep f)]
    by_cases hr1 : r + 1 < p
    · refine ⟨cycElem (r + 1), Finset.mem_image.mpr ⟨r + 1, Finset.mem_range.mpr hr1, rfl⟩, ?_⟩
      rw [hfu, Fin.succ_pred]
    · have hr_eq : r + 1 = p := by omega
      refine ⟨cycElem 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp_pos, rfl⟩, ?_⟩
      rw [hfu, hr_eq, hz₀_period]
      exact (Fin.succ_pred _ _).symm
  have hC_surj : ∀ w ∈ C, ∃ u ∈ C, f u = w.succ := by
    intro w hw
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hw
    have hr_lt : r < p := Finset.mem_range.mp hr
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨cycElem (p - 1),
        Finset.mem_image.mpr ⟨p - 1, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
      have hsucc : (cycElem (p - 1)).succ = (arbStep f)^[p - 1] z₀ := Fin.succ_pred _ _
      rw [← arbStep_succ f, hsucc, ← Function.iterate_succ_apply' (arbStep f),
        show (p - 1).succ = p by omega, hz₀_period]
      exact (Fin.succ_pred _ _).symm
    · refine ⟨cycElem (r - 1),
        Finset.mem_image.mpr ⟨r - 1, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
      have hsucc : (cycElem (r - 1)).succ = (arbStep f)^[r - 1] z₀ := Fin.succ_pred _ _
      rw [← arbStep_succ f, hsucc, ← Function.iterate_succ_apply' (arbStep f),
        show (r - 1).succ = r by omega]
      exact (Fin.succ_pred _ _).symm
  -- Map `g : {u // u ∈ C} → {u // u ∈ C}` is surjective hence bijective!
  let gC (u : {u // u ∈ C}) : {u // u ∈ C} :=
    ⟨(f u.1).pred (by obtain ⟨w, _, hw⟩ := hC_closed u.1 u.2; rw [hw]; exact Fin.succ_ne_zero w),
     by obtain ⟨w, hwC, hw⟩ := hC_closed u.1 u.2; simpa [hw] using hwC⟩
  have hgC_surj : Function.Surjective gC := by
    rintro ⟨w, hwC⟩
    obtain ⟨u, huC, hfu⟩ := hC_surj w hwC
    refine ⟨⟨u, huC⟩, ?_⟩
    ext
    simp [gC, hfu]
  have hgC_bij : Function.Bijective gC :=
    ⟨Finite.injective_iff_surjective.mpr hgC_surj, hgC_surj⟩
  -- Therefore the sum of rows of `arbBaseMatrix Int f` over `u ∈ C` vanishes identically!
  have hrow_sum_zero : ∀ j : Fin n,
      (∑ u : Fin n, (if u ∈ C then (1 : Int) else 0) * arbBaseMatrix Int f u j) = 0 := by
    intro j
    have hfilter : (∑ u : Fin n, (if u ∈ C then (1 : Int) else 0) * arbBaseMatrix Int f u j) =
        ∑ u ∈ C, arbBaseMatrix Int f u j := by
      simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    rw [hfilter, ← Finset.sum_attach]
    have hentry : ∀ u : {u // u ∈ C},
        arbBaseMatrix Int f u.1 j =
          (if j = u.1 then (1 : Int) else 0) - (if j = (gC u).1 then 1 else 0) := by
      intro u
      obtain ⟨w, _, hfu⟩ := hC_closed u.1 u.2
      simp [arbBaseMatrix, gC, hfu, elemArbRow]
    simp_rw [hentry, Finset.sum_sub_distrib]
    have hbij_eq : (∑ u : {u // u ∈ C}, if j = (gC u).1 then (1 : Int) else 0) =
        ∑ v : {u // u ∈ C}, if j = v.1 then (1 : Int) else 0 :=
      Fintype.sum_bijective gC hgC_bij _ _ (fun _ => rfl)
    exact sub_eq_zero.mpr hbij_eq.symm
  obtain ⟨uStar, huStar⟩ := hC_ne
  have hupd := Matrix.det_updateRow_sum (arbBaseMatrix Int f) uStar
    (fun u => if u ∈ C then (1 : Int) else 0)
  simp only [huStar, ↓reduceIte, one_smul] at hupd
  rw [← hupd]
  refine Matrix.det_eq_zero_of_row_eq_zero uStar fun j => ?_
  simp only [Matrix.updateRow_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact hrow_sum_zero j

/-- **Tutte's Directed Matrix-Tree Theorem (`det_reducedDirLaplacian_eq_arb`):**
Over any commutative ring `R`, `det (reducedDirLaplacian x)` equals the formal
evaluation of `arborescenceFamily` at `n`. -/
theorem det_reducedDirLaplacian_eq_arb {R : Type*} [CommRing R]
    (n : Nat) (x : Fin (n * (n + 1)) → R) :
    (reducedDirLaplacian x).det = arborescenceFamily.eval n x := by
  have hmult : (reducedDirLaplacian x).det =
      ∑ f : Fin n → Fin (n + 1),
        (∏ u : Fin n, x (dirEdgeIdx u (f u))) * (arbBaseMatrix R f).det := by
    have hmat_rows : reducedDirLaplacian x =
        Matrix.of (fun u => ∑ p : Fin (n + 1), (x (dirEdgeIdx u p)) • elemArbRow (R := R) u p) := by
      ext u j
      simp [reducedDirLaplacian, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hmat_rows]
    change (Matrix.detRowAlternating : (Fin n → R) [⋀^Fin n]→ₗ[R] R).toMultilinearMap
      (fun u => ∑ p : Fin (n + 1), (x (dirEdgeIdx u p)) • elemArbRow (R := R) u p) = _
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [show (Matrix.detRowAlternating : (Fin n → R) [⋀^Fin n]→ₗ[R] R).toMultilinearMap
        (fun u => (x (dirEdgeIdx u (f u))) • elemArbRow (R := R) u (f u)) =
      (Matrix.of fun u j => x (dirEdgeIdx u (f u)) * arbBaseMatrix R f u j).det from rfl]
    rw [Matrix.det_mul_column (fun u => x (dirEdgeIdx u (f u))) (arbBaseMatrix R f)]
  rw [hmult]
  have hbase_R : ∀ f : Fin n → Fin (n + 1),
      (arbBaseMatrix R f).det = if IsArborescence f = true then 1 else 0 := by
    intro f
    have hmap : arbBaseMatrix R f = (arbBaseMatrix Int f).map (fun z => (z : R)) := by
      ext u j
      dsimp [arbBaseMatrix, elemArbRow]
      cases f u using Fin.cases <;> simp
    rw [hmap, ← Int.cast_det]
    cases hf : IsArborescence f with
    | true => rw [det_arbBaseMatrix_of_arborescence hf]; simp
    | false => rw [det_arbBaseMatrix_of_not_arborescence hf]; simp
  simp_rw [hbase_R, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  unfold PolyFamily.eval arborescenceFamily
  dsimp only
  have hsum_supp :
      (∑ m ∈ arborescenceSupport n,
        ((if m ∈ arborescenceSupport n then (1 : Int) else 0 : Int) : R) * m.eval x) =
      ∑ m ∈ arborescenceSupport n, m.eval x := by
    refine Finset.sum_congr rfl fun m hm => ?_
    simp [hm]
  rw [hsum_supp]
  unfold arborescenceSupport
  rw [Finset.sum_image (fun _ _ _ _ h => arbMonomial_injective n h)]
  simp_rw [arbMonomial_eval]
  rfl

/-- **Cayley's Directed Arborescence Count (`card_arborescenceSupport`):**
For every `n ≥ 1`, `(arborescenceSupport n).card = (n + 1) ^ (n - 1)`. -/
theorem card_arborescenceSupport {n : Nat} (hn : 1 ≤ n) :
    (arborescenceSupport n).card = (n + 1) ^ (n - 1) := by
  let x₁ : Fin (n * (n + 1)) → Int := fun _ => 1
  have hrhs : arborescenceFamily.eval n x₁ = ((arborescenceSupport n).card : Int) := by
    simp only [PolyFamily.eval, arborescenceFamily, Int.cast_id]
    have h1 : ∀ m ∈ arborescenceSupport n,
        (if m ∈ arborescenceSupport n then (1 : Int) else 0) * m.eval x₁ = 1 := by
      intro m hm
      obtain ⟨f, _, rfl⟩ := mem_arborescenceSupport.mp hm
      simp [hm, arbMonomial_eval, x₁]
    rw [Finset.sum_congr rfl h1]
    simp
  have hlhs : (reducedDirLaplacian x₁).det = ((n + 1 : Int)) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    let L₁ := reducedDirLaplacian (n := m + 1) x₁
    have hL₁_entry : ∀ i j : Fin (m + 1),
        L₁ i j = (if i = j then (m + 2 : Int) else 0) - 1 := by
      intro i j
      dsimp [L₁, reducedDirLaplacian, x₁]
      rw [Fin.sum_univ_succ]
      simp only [one_mul, elemArbRow, Fin.cases_zero, Fin.cases_succ,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have hjv : (∑ v : Fin (m + 1), if j = v then (1 : Int) else 0) = 1 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro v _ hv; simp [hv.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rw [hjv]
      by_cases hij : i = j
      · subst hij; simp; ring
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    -- Step 1: Replace row `0` by the sum of all rows (`[1, 1, ..., 1]`).
    let M₁ := L₁.updateRow 0 (∑ u : Fin (m + 1), (1 : Int) • L₁ u)
    have hdet₁ : M₁.det = L₁.det := by
      have h := Matrix.det_updateRow_sum L₁ 0 (fun _ => (1 : Int))
      simpa [M₁] using h
    have hrow0 : ∀ j : Fin (m + 1), M₁ 0 j = 1 := by
      intro j
      dsimp [M₁]
      rw [Matrix.updateRow_self, Finset.sum_apply]
      simp_rw [Pi.smul_apply, one_smul, hL₁_entry, Finset.sum_sub_distrib]
      simp
    -- Step 2: Add `1 * M₁ 0` to every row `i ≠ 0`, clearing off-diagonal `-1`s.
    let M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) Int :=
      Matrix.of fun i j => if i = 0 then 1 else if i = j then (m + 2 : Int) else 0
    have hdet₂ : M₂.det = M₁.det := by
      refine Matrix.det_eq_of_forall_row_eq_smul_add_const
        (fun i => if i = 0 then (0 : Int) else 1) 0 (by simp) (fun i j => ?_)
      by_cases hi0 : i = 0
      · subst hi0; simp [M₂, hrow0 j]
      · simp only [M₂, Matrix.of_apply, hi0, ↓reduceIte, one_mul,
          M₁, Matrix.updateRow_ne hi0, hrow0 j, hL₁_entry]
        by_cases hij : i = j <;> simp [hij]
    -- Step 3: Expand `M₂.det` along column `0` (`M₂ (i.succ) 0 = 0`), leaving diagonal `(m + 2) * I_m`!
    have hdet₃ : M₂.det = ((m + 2 : Int)) ^ m := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have htail0 : (∑ i : Fin m, (-1 : Int) ^ (i.succ : Nat) * M₂ i.succ 0 *
          (M₂.submatrix i.succ.succAbove Fin.succ).det) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have h0 : M₂ i.succ 0 = 0 := by
          simp [M₂, Fin.succ_ne_zero i]
        rw [h0, mul_zero, zero_mul]
      rw [htail0, add_zero]
      have h00 : M₂ 0 0 = 1 := by simp [M₂]
      have hsub_diag : M₂.submatrix Fin.succ Fin.succ =
          Matrix.diagonal (fun _ : Fin m => (m + 2 : Int)) := by
        ext i j
        simp [M₂, Fin.succ_ne_zero i, Fin.succ_inj, Matrix.diagonal_apply]
      simp [h00, hsub_diag, Matrix.det_diagonal]
    have hm2 : ((↑(m + 1) + 1 : Int)) = (↑m + 2 : Int) := by push_cast; ring
    rw [hm2]
    exact hdet₁.symm.trans (hdet₂.symm.trans hdet₃)
  have heq_int : ((arborescenceSupport n).card : Int) = (((n + 1) ^ (n - 1) : Nat) : Int) := by
    rw [← hrhs, ← det_reducedDirLaplacian_eq_arb, hlhs, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  exact Int.ofNat.inj heq_int

/-! ### Explicit `O(n ^ 4)` General Circuit (`VP`) for `arborescenceFamily` -/

private def dirLapEntryExpr (n : Nat) (u j : Fin n) : GenWireExpr Int (n * (n + 1)) :=
  if u = j then
    GenWireExpr.bigSum
      (.wire (.var (dirEdgeIdx u 0)) ::
        ((List.finRange n).filter (fun w => w != u)).map (fun w =>
          .wire (.var (dirEdgeIdx u w.succ))))
  else
    .neg (.wire (.var (dirEdgeIdx u j.succ)))

/-- Explicit `O(n ^ 4)` division-free `GenAlgCirc Int` computing `arborescenceFamily` via subtraction. -/
def arborescenceGenCirc (n : Nat) : GenAlgCirc Int (n * (n + 1)) :=
  let pairs := ((List.finRange n).flatMap fun u => (List.finRange n).map fun j => (u, j)).map
    fun p => (p, dirLapEntryExpr n p.1 p.2)
  let (gs₀, lookupL) := compileIndexedExprs [] (.const 0) pairs
  compileBirdDet gs₀ (fun u j => lookupL (u, j))

private theorem dirLapEntryExpr_spec (n : Nat) (u j : Fin n) :
    (dirLapEntryExpr n u j).valid 0 = true ∧
      (dirLapEntryExpr n u j).gateCount ≤ n + 1 ∧
      ∀ x : Fin (n * (n + 1)) → Int,
        (dirLapEntryExpr n u j).eval (fun w => w.eval x []) =
          reducedDirLaplacian x u j := by
  unfold dirLapEntryExpr
  by_cases huj : u = j
  · subst huj
    simp only [↓reduceIte]
    let es : List (GenWireExpr Int (n * (n + 1))) :=
      .wire (.var (dirEdgeIdx u 0)) ::
        ((List.finRange n).filter (fun w => w != u)).map (fun w =>
          .wire (.var (dirEdgeIdx u w.succ)))
    obtain ⟨hv, hcnt, hev⟩ := GenWireExpr.bigSum_spec (bound := 0) es (by
      intro e he
      rcases List.mem_cons.mp he with rfl | htail
      · rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp htail; rfl)
    have hzeros : (es.map GenWireExpr.gateCount).sum = 0 := by
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
      rcases List.mem_cons.mp he with rfl | htail
      · rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp htail; rfl
    have hlen : es.length ≤ n + 1 := by
      have hfl : ((List.finRange n).filter (fun w => w != u)).length ≤ n :=
        Nat.le_trans (List.length_filter_le _ _) (by simp)
      have heslen : es.length = ((List.finRange n).filter (fun w => w != u)).length + 1 := by
        simp [es]
      omega
    rw [hzeros, Nat.zero_add] at hcnt
    refine ⟨hv, ?_, fun x => ?_⟩
    · change (GenWireExpr.bigSum es).gateCount ≤ n + 1
      omega
    rw [hev _ (fun _ => rfl)]
    dsimp [es, GenWireExpr.eval, GenAlgWire.eval, reducedDirLaplacian]
    rw [Fin.sum_univ_succ]
    simp only [elemArbRow, Fin.cases_zero, Fin.cases_succ, ↓reduceIte, mul_one,
      List.map_cons, List.sum_cons, List.map_map]
    congr 1
    let fl := (List.finRange n).filter (fun w => w != u)
    have hfl_nodup : fl.Nodup := (List.nodup_finRange n).filter _
    have hfl_set : fl.toFinset = Finset.univ.erase u := by
      ext w; simp [fl, bne_iff_ne]
    calc
      (fl.map (((GenWireExpr.eval fun w => w.eval x []) ∘ fun w =>
          GenWireExpr.wire (.var (dirEdgeIdx u w.succ))))).sum
        = ∑ w ∈ fl.toFinset, x (dirEdgeIdx u w.succ) :=
            (List.sum_toFinset _ hfl_nodup).symm
      _ = ∑ w ∈ Finset.univ.erase u, x (dirEdgeIdx u w.succ) := by rw [hfl_set]
      _ = ∑ w : Fin n, x (dirEdgeIdx u w.succ) * (1 - if u = w then 1 else 0) := by
            rw [← Finset.sum_subset (Finset.erase_subset u Finset.univ)]
            · refine Finset.sum_congr rfl fun w hw => ?_
              have hne : u ≠ w := Ne.symm (Finset.ne_of_mem_erase hw)
              simp [hne]
            · intro w _ hnot
              have heq : w = u := by
                by_contra hne
                exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ w⟩)
              subst heq; simp
  · refine ⟨by simp [huj, GenWireExpr.valid, GenAlgWire.valid],
      by simp [huj, GenWireExpr.gateCount], fun x => ?_⟩
    simp only [huj, ↓reduceIte, GenWireExpr.eval, GenAlgWire.eval]
    dsimp [reducedDirLaplacian]
    rw [Fin.sum_univ_succ]
    have hju : j ≠ u := Ne.symm huj
    simp only [elemArbRow, Fin.cases_zero, Fin.cases_succ, hju, ↓reduceIte, mul_zero, zero_add]
    rw [Finset.sum_eq_single j]
    · simp
    · intro v _ hne; simp [hne.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- **`arborescenceFamily ∈ VP` (`arborescenceGenCirc_spec`):**
`arborescenceGenCirc n` is well-formed, has `O(n ^ 4)` size (`≤ 8 * (n + 1) ^ 4`),
and computes `arborescenceFamily.eval n` over `Int` using subtraction/cancellation. -/
theorem arborescenceGenCirc_spec (n : Nat) :
    (arborescenceGenCirc n).WellFormed ∧
      (arborescenceGenCirc n).size ≤ 8 * (n + 1) ^ 4 ∧
      ∀ x : Fin (n * (n + 1)) → Int,
        evalGen (arborescenceGenCirc n) x = arborescenceFamily.eval n x := by
  let grid := (List.finRange n).flatMap fun u => (List.finRange n).map fun j => (u, j)
  let pairs := grid.map fun p => (p, dirLapEntryExpr n p.1 p.2)
  have hkeys : pairs.map Prod.fst = grid := by
    dsimp [pairs]; rw [List.map_map]; simp [Function.comp_def]
  have hnodup : (pairs.map Prod.fst).Nodup := hkeys ▸ finRange_prod_nodup n
  have h0WF : GenGatesWF ([] : List (GenAlgGate Int (n * (n + 1)))) :=
    fun _ hi => absurd hi (Nat.not_lt_zero _)
  have hitems : ∀ p ∈ pairs, p.2.valid 0 = true ∧ p.2.gateCount ≤ n + 1 := by
    intro p hp
    obtain ⟨uj, _, rfl⟩ := List.mem_map.mp hp
    have hd := dirLapEntryExpr_spec n uj.1 uj.2
    exact ⟨hd.1, hd.2.1⟩
  obtain ⟨hWF₀, hlen₀, _, hv₀, hev₀⟩ :=
    compileIndexedExprs_spec (R := Int) (N := n * (n + 1)) (.const 0) (n + 1)
      pairs [] hnodup h0WF rfl hitems
  let gs₀ := (compileIndexedExprs [] (.const 0) pairs).1
  let lookupL := (compileIndexedExprs [] (.const 0) pairs).2
  obtain ⟨hWF_det, hlen_det, hev_det⟩ :=
    compileBirdDet_spec gs₀ (fun u j => lookupL (u, j)) hWF₀ (fun u j => hv₀ (u, j))
  have hplen : pairs.length = n * n := by
    rw [List.length_map]; exact finRange_prod_length n
  dsimp only [gs₀, lookupL] at hlen_det hev_det
  dsimp only [arborescenceGenCirc]
  refine ⟨hWF_det, ?_, ?_⟩
  · rw [List.length_nil, Nat.zero_add, hplen] at hlen₀
    have hquart : n * n * (n + 1) + 3 * n ^ 4 + 3 * n ^ 3 + 1 ≤ 8 * (n + 1) ^ 4 := by
      have : 8 * (n + 1) ^ 4 =
          (n * n * (n + 1) + 3 * n ^ 4 + 3 * n ^ 3 + 1) +
          (5 * n ^ 4 + 28 * n ^ 3 + 47 * n ^ 2 + 32 * n + 7) := by ring
      omega
    dsimp only [pairs, grid] at hlen₀ hlen_det ⊢
    omega
  · intro x
    rw [hev_det x]
    have hmat_eq : (Matrix.of fun u j =>
        ((compileIndexedExprs [] (.const 0) pairs).2 (u, j)).eval x
          (evalGenAlgGates x (compileIndexedExprs [] (.const 0) pairs).1 [])) =
        reducedDirLaplacian x := by
      ext u j
      rw [Matrix.of_apply]
      have hmem_grid : (u, j) ∈ grid := by
        refine List.mem_flatMap.mpr ⟨u, List.mem_finRange u, ?_⟩
        exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      have hmem_pairs : ((u, j), dirLapEntryExpr n u j) ∈ pairs :=
        List.mem_map.mpr ⟨(u, j), hmem_grid, rfl⟩
      rw [hev₀ _ hmem_pairs x]
      exact (dirLapEntryExpr_spec n u j).2.2 x
    rw [hmat_eq, det_reducedDirLaplacian_eq_arb]

/-- `arborescenceFamily` belongs to Valiant's general algebraic class `VP`. -/
theorem arborescenceFamily_inVP : InVP arborescenceFamily := by
  refine ⟨⟨1, 2, fun n => by
      dsimp [arborescenceFamily]
      have : (n + 1) ^ 2 = n * (n + 1) + n + 1 := by ring
      omega⟩,
    ⟨1, 1, fun n => by
      unfold PolyFamily.degree arborescenceFamily
      dsimp only
      simp only [pow_one, one_mul]
      refine Finset.sup_le fun m hm => ?_
      obtain ⟨f, _, rfl⟩ := mem_arborescenceSupport.mp hm
      rw [arbMonomial_degree]
      omega⟩,
    arborescenceGenCirc,
    fun n => (arborescenceGenCirc_spec n).1,
    ⟨8, 4, fun n => (arborescenceGenCirc_spec n).2.1⟩,
    fun n x => (arborescenceGenCirc_spec n).2.2 x⟩

/-! ### Pure-`Nat` AM-GM & Jerrum–Snir Exponential Monotone Lower Bound for `arborescenceFamily` -/

private theorem bernoulli_am_gm_step :
    ∀ (n X D : Nat), X ^ n * (X + (n + 1) * D) ≤ (X + D) ^ (n + 1)
  | 0, X, D => by simp
  | n + 1, X, D => by
      have ih := bernoulli_am_gm_step n X D
      have hmul := Nat.mul_le_mul_right (X + D) ih
      have hexp : X ^ n * (X + (n + 1) * D) * (X + D) =
          X ^ (n + 1) * (X + (n + 1 + 1) * D) + (n + 1) * X ^ n * D ^ 2 := by ring
      rw [pow_succ (X + D) (n + 1)]
      omega

private theorem finset_exists_max_nat {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (a : α → Nat) :
    ∃ m ∈ s, ∀ x ∈ s, a x ≤ a m := by
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert b s hb ih =>
      by_cases hse : s.Nonempty
      · obtain ⟨m, hm, hmax⟩ := ih hse
        by_cases hle : a m ≤ a b
        · refine ⟨b, Finset.mem_insert_self b s, fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact Nat.le_refl _
          · exact Nat.le_trans (hmax x hxs) hle
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · omega
          · exact hmax x hxs
      · rw [Finset.not_nonempty_iff_eq_empty] at hse
        subst hse
        refine ⟨b, Finset.mem_singleton_self b, fun x hx => ?_⟩
        rw [Finset.mem_singleton.mp hx]

/-- **Pure-`Nat` Arithmetic-Geometric Mean Inequality (`nat_am_gm`):**
For every finite set `s : Finset α` and `a : α → Nat`,
`s.card ^ s.card * ∏ x ∈ s, a x ≤ (∑ x ∈ s, a x) ^ s.card`. -/
theorem nat_am_gm {α : Type*} [DecidableEq α] (s : Finset α) (a : α → Nat) :
    s.card ^ s.card * (∏ x ∈ s, a x) ≤ (∑ x ∈ s, a x) ^ s.card := by
  suffices ∀ (k : Nat) (t : Finset α), t.card = k →
      k ^ k * (∏ x ∈ t, a x) ≤ (∑ x ∈ t, a x) ^ k from
    this s.card s rfl
  intro k
  induction k with
  | zero =>
      intro t ht
      rw [Finset.card_eq_zero.mp ht]
      simp
  | succ k ih =>
      intro t ht
      cases k with
      | zero =>
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp ht
          simp
      | succ k' =>
          let n := k' + 1
          have hn_pos : 0 < n := Nat.succ_pos k'
          have hpow_pos : 0 < n ^ (n + 1) := Nat.pow_pos hn_pos
          have ht_ne : t.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨m, hm, hmax⟩ := finset_exists_max_nat t ht_ne a
          let t' := t.erase m
          have ht'_card : t'.card = n := by
            rw [Finset.card_erase_of_mem hm, ht]; rfl
          have iht' := ih t' ht'_card
          let S' := ∑ x ∈ t', a x
          let M := a m
          have hS'_le : S' ≤ n * M := by
            calc
              S' ≤ ∑ _x ∈ t', M := Finset.sum_le_sum fun x hx =>
                hmax x (Finset.mem_of_mem_erase hx)
              _ = n * M := by simp [ht'_card]
          let D := n * M - S'
          have hnM : n * M = S' + D := by omega
          have hsum_split : (∑ x ∈ t, a x) = S' + M := by
            rw [← Finset.add_sum_erase _ _ hm, add_comm]
          have hprod_split : (∏ x ∈ t, a x) = (∏ x ∈ t', a x) * M := by
            rw [← Finset.mul_prod_erase _ _ hm, mul_comm]
          rw [hsum_split, hprod_split]
          refine Nat.le_of_mul_le_mul_left ?_ hpow_pos
          calc
            n ^ (n + 1) * ((n + 1) ^ (n + 1) * ((∏ x ∈ t', a x) * M))
              = (n + 1) ^ (n + 1) * (n ^ n * ∏ x ∈ t', a x) * (n * M) := by
                  rw [pow_succ n n]; ring
            _ ≤ (n + 1) ^ (n + 1) * S' ^ n * (n * M) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ iht')
            _ = ((n + 1) * S') ^ n * ((n + 1) * S' + (n + 1) * D) := by
                  rw [hnM, mul_pow]; ring
            _ ≤ ((n + 1) * S' + D) ^ (n + 1) :=
                  bernoulli_am_gm_step n ((n + 1) * S') D
            _ = (n * (S' + M)) ^ (n + 1) := by
                  have hlin : (n + 1) * S' + D = n * (S' + M) := by
                    calc
                      (n + 1) * S' + D = n * S' + (S' + D) := by ring
                      _ = n * S' + n * M := by rw [← hnM]
                      _ = n * (S' + M) := by ring
                  rw [hlin]
            _ = n ^ (n + 1) * (S' + M) ^ (n + 1) := mul_pow n (S' + M) (n + 1)

/-- Out-degree `∑ p, m.exp (dirEdgeIdx u p)` at source `u : Fin n` in `m`. -/
def srcWeight {n : Nat} (m : Monomial (n * (n + 1))) (u : Fin n) : Nat :=
  ∑ p : Fin (n + 1), m.exp (dirEdgeIdx u p)

private theorem srcWeight_add {n : Nat} (a b : Monomial (n * (n + 1))) (u : Fin n) :
    srcWeight (a + b) u = srcWeight a u + srcWeight b u := by
  simp [srcWeight, Finset.sum_add_distrib]

private theorem sum_srcWeight_eq_degree {n : Nat} (m : Monomial (n * (n + 1))) :
    (∑ u : Fin n, srcWeight m u) = m.degree := by
  unfold Monomial.degree srcWeight
  rw [sum_dirEdge_eq]

private theorem srcWeight_arbMonomial {n : Nat} (f : Fin n → Fin (n + 1)) (u : Fin n) :
    srcWeight (arbMonomial f) u = 1 := by
  unfold srcWeight
  simp [arbMonomial_exp_dirEdgeIdx]

/-- **Jerrum–Snir Arborescence Rectangle Bound (`arb_rect_card_bound`):**
In any nonempty product rectangle `minkowskiSum A B ⊆ arborescenceSupport n`
where `A` is homogeneous of degree `k` (`1 ≤ k < n`),
`n ^ n * (minkowskiSum A B).card ≤ (n ^ 2 - k * (n - k)) ^ n`. -/
theorem arb_rect_card_bound {n k : Nat} (hk1 : 1 ≤ k) (hkn : k < n)
    {A B : Finset (Monomial (n * (n + 1)))}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hA_deg : ∀ a ∈ A, a.degree = k)
    (hsub : minkowskiSum A B ⊆ arborescenceSupport n) :
    n ^ n * (minkowskiSum A B).card ≤ (n ^ 2 - k * (n - k)) ^ n := by
  obtain ⟨a₀, ha₀⟩ := hA_ne
  obtain ⟨b₀, hb₀⟩ := hB_ne
  obtain ⟨f₀, _, hf₀⟩ := mem_arborescenceSupport.mp
    (hsub (mem_minkowskiSum.mpr ⟨a₀, ha₀, b₀, hb₀, rfl⟩))
  have hsrc_A : ∀ a ∈ A, ∀ u : Fin n, srcWeight a u = srcWeight a₀ u ∧ srcWeight a u ≤ 1 := by
    intro a ha u
    obtain ⟨f, _, hf⟩ := mem_arborescenceSupport.mp
      (hsub (mem_minkowskiSum.mpr ⟨a, ha, b₀, hb₀, rfl⟩))
    have h₁ : srcWeight a u + srcWeight b₀ u = 1 := by
      rw [← srcWeight_add, ← hf, srcWeight_arbMonomial]
    have h₂ : srcWeight a₀ u + srcWeight b₀ u = 1 := by
      rw [← srcWeight_add, ← hf₀, srcWeight_arbMonomial]
    omega
  have hsrc_B : ∀ b ∈ B, ∀ u : Fin n, srcWeight b u = 1 - srcWeight a₀ u := by
    intro b hb u
    obtain ⟨f, _, hf⟩ := mem_arborescenceSupport.mp
      (hsub (mem_minkowskiSum.mpr ⟨a₀, ha₀, b, hb, rfl⟩))
    have h₁ : srcWeight a₀ u + srcWeight b u = 1 := by
      rw [← srcWeight_add, ← hf, srcWeight_arbMonomial]
    omega
  let S₁ : Finset (Fin n) := Finset.univ.filter (fun u => srcWeight a₀ u = 1)
  let S₂ : Finset (Fin n) := S₁ᶜ
  have hS₁_card : S₁.card = k := by
    have hsum : (∑ u : Fin n, srcWeight a₀ u) = S₁.card := by
      calc
        (∑ u : Fin n, srcWeight a₀ u) =
            ∑ u : Fin n, if srcWeight a₀ u = 1 then 1 else 0 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              have hle := (hsrc_A a₀ ha₀ u).2
              by_cases h1 : srcWeight a₀ u = 1
              · simp [h1]
              · simp [h1]; omega
        _ = S₁.card := by simp [S₁]
    rw [← hsum, sum_srcWeight_eq_degree, hA_deg a₀ ha₀]
  have hS₂_card : S₂.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hS₁_card]
  -- Extract unique outgoing target for `a ∈ A` on `u ∈ S₁` and `b ∈ B` on `v ∈ S₂`.
  let targetOf (m : Monomial (n * (n + 1))) (u : Fin n) : Fin (n + 1) :=
    ((Finset.univ.filter (fun p : Fin (n + 1) => 0 < m.exp (dirEdgeIdx u p))).toList.headD 0)
  have htarget_spec : ∀ (m : Monomial (n * (n + 1))) (u : Fin n),
      srcWeight m u = 1 →
      m.exp (dirEdgeIdx u (targetOf m u)) = 1 ∧
        ∀ p : Fin (n + 1), m.exp (dirEdgeIdx u p) = if p = targetOf m u then 1 else 0 := by
    intro m u h1
    have hex_p : ∃ p₀ : Fin (n + 1), m.exp (dirEdgeIdx u p₀) = 1 ∧
        ∀ p : Fin (n + 1), p ≠ p₀ → m.exp (dirEdgeIdx u p) = 0 := by
      have hne_pos : (Finset.univ.filter (fun p => 0 < m.exp (dirEdgeIdx u p))).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : srcWeight m u = 0 := by
          refine Finset.sum_eq_zero fun p _ => ?_
          by_contra hp
          have hmem : p ∈ Finset.univ.filter (fun q => 0 < m.exp (dirEdgeIdx u q)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hp⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty p hmem
        omega
      obtain ⟨p₀, hp₀⟩ := hne_pos
      have hp₀_pos : 0 < m.exp (dirEdgeIdx u p₀) := (Finset.mem_filter.mp hp₀).2
      have hrest0 : ∀ p ≠ p₀, m.exp (dirEdgeIdx u p) = 0 := by
        intro p hne
        have htwo : m.exp (dirEdgeIdx u p₀) + m.exp (dirEdgeIdx u p) ≤ srcWeight m u := by
          unfold srcWeight
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
          have hp_er : p ∈ (Finset.univ : Finset (Fin (n + 1))).erase p₀ :=
            Finset.mem_erase.mpr ⟨hne, Finset.mem_univ p⟩
          have hle2 := Finset.single_le_sum (f := fun q => m.exp (dirEdgeIdx u q))
            (fun _ _ => Nat.zero_le _) hp_er
          omega
        omega
      have hp₀_eq1 : m.exp (dirEdgeIdx u p₀) = 1 := by
        have hsum_eq : srcWeight m u = m.exp (dirEdgeIdx u p₀) := by
          unfold srcWeight
          refine Finset.sum_eq_single p₀ ?_ ?_
          · intro p _ hne; exact hrest0 p hne
          · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        omega
      exact ⟨p₀, hp₀_eq1, hrest0⟩
    obtain ⟨p₀, hp₀1, hrest0⟩ := hex_p
    have hflt : Finset.univ.filter (fun p : Fin (n + 1) => 0 < m.exp (dirEdgeIdx u p)) = {p₀} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hp : p = p₀
      · subst hp; simp [hp₀1]
      · simp [hp, hrest0 p hp]
    have ht_eq : targetOf m u = p₀ := by dsimp [targetOf]; rw [hflt]; simp
    rw [ht_eq]
    refine ⟨hp₀1, fun p => ?_⟩
    by_cases hp : p = p₀
    · subst hp; simp [hp₀1]
    · simp [hp, hrest0 p hp]
  -- If `a ∈ A` and `b ∈ B`, then `a + b = arbMonomial f` has `f u = targetOf a u` on `S₁`
  -- and `f v = targetOf b v` on `S₂`.
  have hpair_arb : ∀ a ∈ A, ∀ b ∈ B,
      ∃ f : Fin n → Fin (n + 1), IsArborescence f = true ∧
        (∀ u ∈ S₁, f u = targetOf a u) ∧ (∀ v ∈ S₂, f v = targetOf b v) := by
    intro a ha b hb
    obtain ⟨f, hfarb, hf_eq⟩ := mem_arborescenceSupport.mp
      (hsub (mem_minkowskiSum.mpr ⟨a, ha, b, hb, rfl⟩))
    refine ⟨f, hfarb, ?_, ?_⟩
    · intro u hu
      have hu1 : srcWeight a u = 1 := by
        rw [(hsrc_A a ha u).1]; exact (Finset.mem_filter.mp hu).2
      have hexp_a := (htarget_spec a u hu1).1
      have hexp_ab : (arbMonomial f).exp (dirEdgeIdx u (targetOf a u)) ≥ 1 := by
        rw [hf_eq, Monomial.add_exp]; omega
      rw [arbMonomial_exp_dirEdgeIdx] at hexp_ab
      by_cases hft : targetOf a u = f u
      · exact hft.symm
      · simp [hft] at hexp_ab
    · intro v hv
      have hv0 : srcWeight a₀ v = 0 := by
        have hnot : ¬ (srcWeight a₀ v = 1) := by
          have := Finset.mem_compl.mp hv
          simpa [S₁] using this
        have hle := (hsrc_A a₀ ha₀ v).2
        omega
      have hv1 : srcWeight b v = 1 := by rw [hsrc_B b hb v, hv0]
      have hexp_b := (htarget_spec b v hv1).1
      have hexp_ab : (arbMonomial f).exp (dirEdgeIdx v (targetOf b v)) ≥ 1 := by
        rw [hf_eq, Monomial.add_exp]; omega
      rw [arbMonomial_exp_dirEdgeIdx] at hexp_ab
      by_cases hft : targetOf b v = f v
      · exact hft.symm
      · simp [hft] at hexp_ab
  let P₁ (u : Fin n) : Finset (Fin (n + 1)) := A.image (fun a => targetOf a u)
  let P₂ (v : Fin n) : Finset (Fin (n + 1)) := B.image (fun b => targetOf b v)
  let D₁ (u : Fin n) : Finset (Fin n) := S₂.filter (fun v => v.succ ∈ P₁ u)
  let D₂ (v : Fin n) : Finset (Fin n) := S₁.filter (fun u => u.succ ∈ P₂ v)
  -- Crucial 2-cycle exclusion: for `(u, v) ∈ S₁ × S₂`, we cannot have both `v ∈ D₁ u` and `u ∈ D₂ v`.
  have hno_2cycle : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ (v ∈ D₁ u ∧ u ∈ D₂ v) := by
    rintro u hu v hv ⟨hvD, huD⟩
    have hvP : v.succ ∈ P₁ u := (Finset.mem_filter.mp hvD).2
    have huP : u.succ ∈ P₂ v := (Finset.mem_filter.mp huD).2
    obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp hvP
    obtain ⟨b, hb, hb_eq⟩ := Finset.mem_image.mp huP
    obtain ⟨f, hfarb, hf_S₁, hf_S₂⟩ := hpair_arb a ha b hb
    have hfu : f u = v.succ := (hf_S₁ u hu).trans ha_eq
    have hfv : f v = u.succ := (hf_S₂ v hv).trans hb_eq
    have h2cyc : ∀ t : Nat,
        (arbStep f)^[t] u.succ = u.succ ∨ (arbStep f)^[t] u.succ = v.succ := by
      intro t
      induction t with
      | zero => exact Or.inl rfl
      | succ t ih =>
          rw [Function.iterate_succ_apply']
          rcases ih with h1 | h2
          · rw [h1, arbStep_succ, hfu]; exact Or.inr rfl
          · rw [h2, arbStep_succ, hfv]; exact Or.inl rfl
    have hreach0 := (of_decide_eq_true hfarb) u
    rcases h2cyc n with h_u | h_v
    · rw [hreach0] at h_u; exact Fin.succ_ne_zero u h_u.symm
    · rw [hreach0] at h_v; exact Fin.succ_ne_zero v h_v.symm
  -- Bound `(P₁ u).card ≤ k + (D₁ u).card` for `u ∈ S₁` and `(P₂ v).card ≤ (n - k) + (D₂ v).card`.
  have hP₁_card : ∀ u ∈ S₁, (P₁ u).card ≤ k + (D₁ u).card := by
    intro u hu
    let U₁ : Finset (Fin (n + 1)) :=
      ({0} ∪ (S₁.erase u).image Fin.succ) ∪ (D₁ u).image Fin.succ
    have hsub_U : P₁ u ⊆ U₁ := by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨f, hfarb, hf_S₁, _⟩ := hpair_arb a ha b₀ hb₀
      have hne_self : targetOf a u ≠ u.succ := by
        rw [← hf_S₁ u hu]
        exact isArborescence_no_self_loop hfarb u
      by_cases h0 : targetOf a u = 0
      · rw [h0]; simp [U₁]
      · obtain ⟨w, hw⟩ := Fin.eq_succ_of_ne_zero h0
        by_cases hwS₁ : w ∈ S₁
        · have hne_wu : w ≠ u := fun heq => hne_self (heq ▸ hw)
          have hw_er : w ∈ S₁.erase u := Finset.mem_erase.mpr ⟨hne_wu, hwS₁⟩
          rw [hw]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw_er))
        · have hwS₂ : w ∈ S₂ := Finset.mem_compl.mpr hwS₁
          have hwP : w.succ ∈ P₁ u := hw ▸ Finset.mem_image_of_mem _ ha
          have hwD : w ∈ D₁ u := Finset.mem_filter.mpr ⟨hwS₂, hwP⟩
          rw [hw]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hwD)
    have hcard_U : U₁.card ≤ k + (D₁ u).card := by
      have hc1 : U₁.card ≤
          (({0} : Finset (Fin (n + 1))) ∪ (S₁.erase u).image Fin.succ).card +
            ((D₁ u).image Fin.succ).card := Finset.card_union_le _ _
      have hc2 : (({0} : Finset (Fin (n + 1))) ∪ (S₁.erase u).image Fin.succ).card ≤
          ({0} : Finset (Fin (n + 1))).card + ((S₁.erase u).image Fin.succ).card :=
        Finset.card_union_le _ _
      have hc3 : ((S₁.erase u).image Fin.succ).card ≤ (S₁.erase u).card := Finset.card_image_le
      have hc4 : (S₁.erase u).card = k - 1 := by
        rw [Finset.card_erase_of_mem hu, hS₁_card]
      have hc5 : ((D₁ u).image Fin.succ).card ≤ (D₁ u).card := Finset.card_image_le
      have hc0 : ({0} : Finset (Fin (n + 1))).card = 1 := Finset.card_singleton 0
      omega
    exact Nat.le_trans (Finset.card_le_card hsub_U) hcard_U
  have hP₂_card : ∀ v ∈ S₂, (P₂ v).card ≤ (n - k) + (D₂ v).card := by
    intro v hv
    let U₂ : Finset (Fin (n + 1)) :=
      ({0} ∪ (S₂.erase v).image Fin.succ) ∪ (D₂ v).image Fin.succ
    have hsub_U : P₂ v ⊆ U₂ := by
      intro p hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨f, hfarb, _, hf_S₂⟩ := hpair_arb a₀ ha₀ b hb
      have hne_self : targetOf b v ≠ v.succ := by
        rw [← hf_S₂ v hv]
        exact isArborescence_no_self_loop hfarb v
      by_cases h0 : targetOf b v = 0
      · rw [h0]; simp [U₂]
      · obtain ⟨w, hw⟩ := Fin.eq_succ_of_ne_zero h0
        by_cases hwS₂ : w ∈ S₂
        · have hne_wv : w ≠ v := fun heq => hne_self (heq ▸ hw)
          have hw_er : w ∈ S₂.erase v := Finset.mem_erase.mpr ⟨hne_wv, hwS₂⟩
          rw [hw]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw_er))
        · have hwS₁ : w ∈ S₁ := by
            by_contra hnot
            exact hwS₂ (Finset.mem_compl.mpr hnot)
          have hwP : w.succ ∈ P₂ v := hw ▸ Finset.mem_image_of_mem _ hb
          have hwD : w ∈ D₂ v := Finset.mem_filter.mpr ⟨hwS₁, hwP⟩
          rw [hw]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hwD)
    have hcard_U : U₂.card ≤ (n - k) + (D₂ v).card := by
      have hc1 : U₂.card ≤
          (({0} : Finset (Fin (n + 1))) ∪ (S₂.erase v).image Fin.succ).card +
            ((D₂ v).image Fin.succ).card := Finset.card_union_le _ _
      have hc2 : (({0} : Finset (Fin (n + 1))) ∪ (S₂.erase v).image Fin.succ).card ≤
          ({0} : Finset (Fin (n + 1))).card + ((S₂.erase v).image Fin.succ).card :=
        Finset.card_union_le _ _
      have hc3 : ((S₂.erase v).image Fin.succ).card ≤ (S₂.erase v).card := Finset.card_image_le
      have hc4 : (S₂.erase v).card = (n - k) - 1 := by
        rw [Finset.card_erase_of_mem hv, hS₂_card]
      have hc5 : ((D₂ v).image Fin.succ).card ≤ (D₂ v).card := Finset.card_image_le
      have hc0 : ({0} : Finset (Fin (n + 1))).card = 1 := Finset.card_singleton 0
      omega
    exact Nat.le_trans (Finset.card_le_card hsub_U) hcard_U
  -- Inject `A` into `∏ w, boxA w` and `B` into `∏ w, boxB w`.
  let boxA (w : Fin n) : Finset (Fin (n + 1)) := if w ∈ S₁ then P₁ w else {0}
  let boxB (w : Fin n) : Finset (Fin (n + 1)) := if w ∈ S₂ then P₂ w else {0}
  let mapA (a : Monomial (n * (n + 1))) (w : Fin n) : Fin (n + 1) :=
    if w ∈ S₁ then targetOf a w else 0
  let mapB (b : Monomial (n * (n + 1))) (w : Fin n) : Fin (n + 1) :=
    if w ∈ S₂ then targetOf b w else 0
  have hexp_zero_of_srcWeight_zero : ∀ (m : Monomial (n * (n + 1))) (w : Fin n),
      srcWeight m w = 0 → ∀ p : Fin (n + 1), m.exp (dirEdgeIdx w p) = 0 := by
    intro m w hw0 p
    have hle := Finset.single_le_sum (f := fun q => m.exp (dirEdgeIdx w q))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
    change m.exp (dirEdgeIdx w p) ≤ srcWeight m w at hle
    omega
  have hA_card : A.card ≤ ∏ w : Fin n, (boxA w).card := by
    have hmem : A.image mapA ⊆ Fintype.piFinset boxA := by
      intro g hg
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg
      refine Fintype.mem_piFinset.mpr fun w => ?_
      dsimp [mapA, boxA]
      by_cases hw : w ∈ S₁
      · simp [hw, P₁, Finset.mem_image_of_mem _ ha]
      · simp [hw]
    have hinj : Set.InjOn mapA (A : Set (Monomial (n * (n + 1)))) := by
      intro a₁ ha₁ a₂ ha₂ heq
      ext idx
      rw [← dirEdgeIdx_src_dst idx]
      let w := dirEdgeSrc idx
      let p := dirEdgeDst idx
      by_cases hw : w ∈ S₁
      · have hw1₁ : srcWeight a₁ w = 1 := (hsrc_A a₁ ha₁ w).1.trans (Finset.mem_filter.mp hw).2
        have hw1₂ : srcWeight a₂ w = 1 := (hsrc_A a₂ ha₂ w).1.trans (Finset.mem_filter.mp hw).2
        have ht : targetOf a₁ w = targetOf a₂ w := by
          have h := congrFun heq w
          simpa [mapA, hw] using h
        rw [(htarget_spec a₁ w hw1₁).2 p, (htarget_spec a₂ w hw1₂).2 p, ht]
      · have hw0₀ : srcWeight a₀ w = 0 := by
          have hne1 : srcWeight a₀ w ≠ 1 := fun h1 =>
            hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          have hle := (hsrc_A a₀ ha₀ w).2
          omega
        have hw0₁ : srcWeight a₁ w = 0 := (hsrc_A a₁ ha₁ w).1.trans hw0₀
        have hw0₂ : srcWeight a₂ w = 0 := (hsrc_A a₂ ha₂ w).1.trans hw0₀
        rw [hexp_zero_of_srcWeight_zero a₁ w hw0₁ p, hexp_zero_of_srcWeight_zero a₂ w hw0₂ p]
    calc
      A.card = (A.image mapA).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Fintype.piFinset boxA).card := Finset.card_le_card hmem
      _ = ∏ w : Fin n, (boxA w).card := Fintype.card_piFinset boxA
  have hB_card : B.card ≤ ∏ w : Fin n, (boxB w).card := by
    have hmem : B.image mapB ⊆ Fintype.piFinset boxB := by
      intro g hg
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hg
      refine Fintype.mem_piFinset.mpr fun w => ?_
      dsimp [mapB, boxB]
      by_cases hw : w ∈ S₂
      · simp [hw, P₂, Finset.mem_image_of_mem _ hb]
      · simp [hw]
    have hinj : Set.InjOn mapB (B : Set (Monomial (n * (n + 1)))) := by
      intro b₁ hb₁ b₂ hb₂ heq
      ext idx
      rw [← dirEdgeIdx_src_dst idx]
      let w := dirEdgeSrc idx
      let p := dirEdgeDst idx
      by_cases hw : w ∈ S₂
      · have hw0₀ : srcWeight a₀ w = 0 := by
          have hnot : w ∉ S₁ := Finset.mem_compl.mp hw
          have hne1 : srcWeight a₀ w ≠ 1 := fun h1 =>
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          have hle := (hsrc_A a₀ ha₀ w).2
          omega
        have hw1₁ : srcWeight b₁ w = 1 := by rw [hsrc_B b₁ hb₁ w, hw0₀]
        have hw1₂ : srcWeight b₂ w = 1 := by rw [hsrc_B b₂ hb₂ w, hw0₀]
        have ht : targetOf b₁ w = targetOf b₂ w := by
          have h := congrFun heq w
          simpa [mapB, hw] using h
        rw [(htarget_spec b₁ w hw1₁).2 p, (htarget_spec b₂ w hw1₂).2 p, ht]
      · have hwS₁ : w ∈ S₁ := by
          by_contra hnot
          exact hw (Finset.mem_compl.mpr hnot)
        have hw1₀ : srcWeight a₀ w = 1 := (Finset.mem_filter.mp hwS₁).2
        have hw0₁ : srcWeight b₁ w = 0 := by rw [hsrc_B b₁ hb₁ w, hw1₀]
        have hw0₂ : srcWeight b₂ w = 0 := by rw [hsrc_B b₂ hb₂ w, hw1₀]
        rw [hexp_zero_of_srcWeight_zero b₁ w hw0₁ p, hexp_zero_of_srcWeight_zero b₂ w hw0₂ p]
    calc
      B.card = (B.image mapB).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Fintype.piFinset boxB).card := Finset.card_le_card hmem
      _ = ∏ w : Fin n, (boxB w).card := Fintype.card_piFinset boxB
  let factor (w : Fin n) : Nat := if w ∈ S₁ then k + (D₁ w).card else (n - k) + (D₂ w).card
  have hAB_prod : A.card * B.card ≤ ∏ w : Fin n, factor w := by
    calc
      A.card * B.card ≤ (∏ w : Fin n, (boxA w).card) * (∏ w : Fin n, (boxB w).card) :=
        Nat.mul_le_mul hA_card hB_card
      _ = ∏ w : Fin n, (boxA w).card * (boxB w).card := Finset.prod_mul_distrib.symm
      _ ≤ ∏ w : Fin n, factor w := by
            refine Finset.prod_le_prod fun w _ => ?_
            dsimp [boxA, boxB, factor]
            by_cases hw : w ∈ S₁
            · have hnot₂ : w ∉ S₂ := by simp [S₂, hw]
              simp only [hw, hnot₂, ↓reduceIte, Finset.card_singleton, mul_one]
              exact hP₁_card w hw
            · have hw₂ : w ∈ S₂ := Finset.mem_compl.mpr hw
              simp only [hw, hw₂, ↓reduceIte, Finset.card_singleton, one_mul]
              exact hP₂_card w hw₂
  -- Bound `∑ w, factor w ≤ n ^ 2 - k * (n - k)` via 2-cycle exclusion on `S₁ × S₂`.
  have hcross_sum : (∑ u ∈ S₁, (D₁ u).card) + (∑ v ∈ S₂, (D₂ v).card) ≤ k * (n - k) := by
    have hD₁_eq : ∀ u ∈ S₁, (D₁ u).card = ∑ v ∈ S₂, if v ∈ D₁ u then 1 else 0 := by
      intro u _
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (by dsimp only [D₁]; exact Finset.filter_subset _ S₂)]
      simp
    have hD₂_eq : ∀ v ∈ S₂, (D₂ v).card = ∑ u ∈ S₁, if u ∈ D₂ v then 1 else 0 := by
      intro v _
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (by dsimp only [D₂]; exact Finset.filter_subset _ S₁)]
      simp
    rw [Finset.sum_congr rfl hD₁_eq, Finset.sum_congr rfl hD₂_eq,
      Finset.sum_comm (s := S₂) (t := S₁)]
    simp_rw [← Finset.sum_add_distrib]
    calc
      (∑ u ∈ S₁, ∑ v ∈ S₂, ((if v ∈ D₁ u then 1 else 0) + (if u ∈ D₂ v then 1 else 0)))
        ≤ ∑ _u ∈ S₁, ∑ _v ∈ S₂, 1 := by
            refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
            by_cases h1 : v ∈ D₁ u
            · have h2 : u ∉ D₂ v := fun h2 => hno_2cycle u hu v hv ⟨h1, h2⟩
              simp [h1, h2]
            · by_cases h2 : u ∈ D₂ v <;> simp [h1, h2]
      _ = k * (n - k) := by simp [hS₁_card, hS₂_card]
  have hfactor_sum : (∑ w : Fin n, factor w) ≤ n ^ 2 - k * (n - k) := by
    have hsplit : (∑ w : Fin n, factor w) =
        (∑ u ∈ S₁, (k + (D₁ u).card)) + (∑ v ∈ S₂, ((n - k) + (D₂ v).card)) := by
      have hpw : ∀ w : Fin n, factor w =
          (if w ∈ S₁ then k + (D₁ w).card else 0) +
            (if w ∈ S₂ then (n - k) + (D₂ w).card else 0) := by
        intro w
        dsimp [factor]
        by_cases hw : w ∈ S₁
        · have hnot₂ : w ∉ S₂ := by simp [S₂, hw]
          simp [hw, hnot₂]
        · have hw₂ : w ∈ S₂ := Finset.mem_compl.mpr hw
          simp [hw, hw₂]
      simp_rw [hpw]
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.univ_inter]
    rw [hsplit]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hS₁_card, hS₂_card]
    have hnk : k + (n - k) = n := by omega
    have hsq : (k + (n - k)) ^ 2 =
        k * k + (n - k) * (n - k) + k * (n - k) + k * (n - k) := by ring
    rw [hnk] at hsq
    omega
  have hamgm := nat_am_gm (Finset.univ : Finset (Fin n)) factor
  simp only [Finset.card_univ, Fintype.card_fin] at hamgm
  calc
    n ^ n * (minkowskiSum A B).card
      ≤ n ^ n * (A.card * B.card) := Nat.mul_le_mul_left _ (minkowskiSum_card_le A B)
    _ ≤ n ^ n * (∏ w : Fin n, factor w) := Nat.mul_le_mul_left _ hAB_prod
    _ ≤ (∑ w : Fin n, factor w) ^ n := hamgm
    _ ≤ (n ^ 2 - k * (n - k)) ^ n := Nat.pow_le_pow_left hfactor_sum n

private theorem two_pow_div_three_mul_seven_pow_le_nine_pow (n : Nat) :
    2 ^ (n / 3) * 7 ^ n ≤ 9 ^ n := by
  have h3q : ∀ q : Nat, 2 ^ q * 7 ^ (3 * q) ≤ 9 ^ (3 * q) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        have hexp : 3 * (q + 1) = 3 + 3 * q := by omega
        calc
          2 ^ (q + 1) * 7 ^ (3 * (q + 1))
            = (2 * 7 ^ 3) * (2 ^ q * 7 ^ (3 * q)) := by
                rw [pow_succ', hexp, pow_add]; ring
          _ ≤ 9 ^ 3 * 9 ^ (3 * q) :=
                Nat.mul_le_mul (by decide : 2 * 7 ^ 3 ≤ 9 ^ 3) ih
          _ = 9 ^ (3 * (q + 1)) := by rw [← pow_add, ← hexp]
  let q := n / 3
  let r := n % 3
  have hn_eq : n = 3 * q + r := (Nat.div_add_mod n 3).symm
  calc
    2 ^ q * 7 ^ n = (2 ^ q * 7 ^ (3 * q)) * 7 ^ r := by
      conv_lhs => rw [hn_eq, pow_add]
      ring
    _ ≤ 9 ^ (3 * q) * 9 ^ r :=
      Nat.mul_le_mul (h3q q) (Nat.pow_le_pow_left (by omega) r)
    _ = 9 ^ n := by rw [← pow_add, ← hn_eq]

/-- **Theorem 3 (Valiant 1980 / Jerrum–Snir 1982 Exponential Monotone Algebraic Lower Bound
for `arborescenceFamily`):**
Whereas `arborescenceFamily` is computed by an explicit `O(n ^ 4)` general algebraic
circuit with subtraction (`arborescenceGenCirc_spec`), every well-formed monotone
algebraic circuit `C` agreeing with `arborescenceFamily.eval n` on `Int` (`n ≥ 2`)
satisfies `2 ^ (n / 3) ≤ 2 * n ^ 2 * C.size`. -/
theorem arborescence_monotone_exp_lower_bound {n : Nat} (hn : 2 ≤ n)
    (C : MonotoneAlgCirc (n * (n + 1))) (hWF : C.WellFormed)
    (heval : ∀ x : Fin (n * (n + 1)) → Int, evalMonotone C x = arborescenceFamily.eval n x) :
    2 ^ (n / 3) ≤ 2 * n ^ 2 * C.size := by
  have ⟨hP_valid, hP_eval⟩ :=
    arborescenceFamily.toMonoFormalPoly_valid arborescenceFamily_isMonotone n
  have hsupp_eq : monomialSupport C = arborescenceSupport n :=
    (monomialSupport_eq_of_eval_int C (arborescenceFamily.toMonoFormalPoly n) hP_valid
      (fun x => (heval x).trans (hP_eval x).symm)).2
  have hhomog : homogSlice (monomialSupport C) n = arborescenceSupport n := by
    rw [hsupp_eq]
    refine homogSlice_eq_self_of_homog fun m hm => ?_
    obtain ⟨f, _, rfl⟩ := mem_arborescenceSupport.mp hm
    exact arbMonomial_degree f
  let lo := (n + 2) / 3
  let hi := (2 * n) / 3
  have hcap : ∀ R : Finset (Monomial (n * (n + 1))) × Finset (Monomial (n * (n + 1))),
      IsBalancedRect n R → minkowskiSum R.1 R.2 ⊆ arborescenceSupport n →
        n ^ n * (minkowskiSum R.1 R.2).card ≤ (n ^ 2 - lo * hi) ^ n := by
    rintro ⟨A, B⟩ ⟨hA_ne, hB_ne, k, hk_lo, hk_hi, hA_deg, _⟩ hsub
    have hk1 : 1 ≤ k := by omega
    have hkn : k < n := by omega
    have hrect := arb_rect_card_bound hk1 hkn hA_ne hB_ne hA_deg hsub
    have hprod_ge : lo * hi ≤ k * (n - k) := by
      have hk_eq : k = lo + (k - lo) := by omega
      have hnk_eq : n - k = lo + (hi - k) := by omega
      have hhi_eq : hi = lo + (k - lo) + (hi - k) := by omega
      calc
        k * (n - k) = (lo + (k - lo)) * (lo + (hi - k)) := by rw [← hk_eq, ← hnk_eq]
        _ = lo * (lo + (k - lo) + (hi - k)) + (k - lo) * (hi - k) := by ring
        _ = lo * hi + (k - lo) * (hi - k) := by rw [← hhi_eq]
        _ ≥ lo * hi := Nat.le_add_right _ _
    exact Nat.le_trans hrect (Nat.pow_le_pow_left (Nat.sub_le_sub_left hprod_ge (n ^ 2)) n)
  have hmaster := monotone_size_lower_bound_of_rect_cap C hWF hn (arborescenceSupport n) hhomog
    (n ^ n) ((n ^ 2 - lo * hi) ^ n) hcap
  rw [card_arborescenceSupport (by omega : 1 ≤ n)] at hmaster
  have h29 : 2 * n ^ 2 ≤ 9 * lo * hi := by
    let q := n / 3
    let r := n % 3
    have hdiv : n = 3 * q + r := (Nat.div_add_mod n 3).symm
    have hr_lt : r < 3 := Nat.mod_lt n (by omega)
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr | hr | hr
    · have hn_eq : n = 3 * q := by omega
      have hlo : lo = q := by dsimp [lo]; omega
      have hhi : hi = 2 * q := by dsimp [hi]; omega
      rw [hlo, hhi, hn_eq]
      have hid : 9 * q * (2 * q) = 2 * (3 * q) ^ 2 := by ring
      omega
    · have hq : 1 ≤ q := by omega
      have hn_eq : n = 3 * q + 1 := by omega
      have hlo : lo = q + 1 := by dsimp [lo]; omega
      have hhi : hi = 2 * q := by dsimp [hi]; omega
      rw [hlo, hhi, hn_eq]
      have hid : 9 * (q + 1) * (2 * q) + 2 = 2 * (3 * q + 1) ^ 2 + 6 * q := by ring
      omega
    · have hn_eq : n = 3 * q + 2 := by omega
      have hlo : lo = q + 1 := by dsimp [lo]; omega
      have hhi : hi = 2 * q + 1 := by dsimp [hi]; omega
      rw [hlo, hhi, hn_eq]
      have hid : 9 * (q + 1) * (2 * q + 1) = 2 * (3 * q + 2) ^ 2 + (3 * q + 1) := by ring
      omega
  have hlohi_le : lo * hi ≤ n ^ 2 := by
    have : lo * hi ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
    simpa [pow_two] using this
  have h9sub : 9 * (n ^ 2 - lo * hi) ≤ 7 * n ^ 2 := by
    have hadd : (n ^ 2 - lo * hi) + lo * hi = n ^ 2 := Nat.sub_add_cancel hlohi_le
    have hmul9 : 9 * (n ^ 2 - lo * hi) + 9 * (lo * hi) = 7 * n ^ 2 + 2 * n ^ 2 := by
      calc
        9 * (n ^ 2 - lo * hi) + 9 * (lo * hi) = 9 * ((n ^ 2 - lo * hi) + lo * hi) := by ring
        _ = 9 * n ^ 2 := by rw [hadd]
        _ = 7 * n ^ 2 + 2 * n ^ 2 := by ring
    have hassoc : 9 * (lo * hi) = 9 * lo * hi := by ring
    omega
  have hpow97 : 9 ^ n * (n ^ 2 - lo * hi) ^ n ≤ 7 ^ n * n ^ (2 * n) := by
    calc
      9 ^ n * (n ^ 2 - lo * hi) ^ n
        = (9 * (n ^ 2 - lo * hi)) ^ n := (mul_pow 9 _ n).symm
      _ ≤ (7 * n ^ 2) ^ n := Nat.pow_le_pow_left h9sub n
      _ = 7 ^ n * (n ^ 2) ^ n := mul_pow 7 (n ^ 2) n
      _ = 7 ^ n * n ^ (2 * n) := by rw [← pow_mul]
  have hn_lhs : n ^ (2 * n - 1) ≤ n ^ n * (n + 1) ^ (n - 1) := by
    calc
      n ^ (2 * n - 1) = n ^ (n + (n - 1)) := by
        congr 1; omega
      _ = n ^ n * n ^ (n - 1) := pow_add n n (n - 1)
      _ ≤ n ^ n * (n + 1) ^ (n - 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) (n - 1))
  have hn_rhs_eq : (2 * C.size * n) * (7 ^ n * n ^ (2 * n)) =
      (2 * n ^ 2 * C.size) * (7 ^ n * n ^ (2 * n - 1)) := by
    have hexp : 2 * n = 1 + (2 * n - 1) := by omega
    conv_lhs => rw [hexp, pow_add, pow_one]
    ring
  have h97 := two_pow_div_three_mul_seven_pow_le_nine_pow n
  have hdenom_pos : 0 < 7 ^ n * n ^ (2 * n - 1) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  refine Nat.le_of_mul_le_mul_right ?_ hdenom_pos
  calc
    2 ^ (n / 3) * (7 ^ n * n ^ (2 * n - 1))
      = (2 ^ (n / 3) * 7 ^ n) * n ^ (2 * n - 1) := by ring
    _ ≤ 9 ^ n * n ^ (2 * n - 1) := Nat.mul_le_mul_right _ h97
    _ ≤ 9 ^ n * (n ^ n * (n + 1) ^ (n - 1)) := Nat.mul_le_mul_left _ hn_lhs
    _ ≤ 9 ^ n * ((2 * C.size * n) * (n ^ 2 - lo * hi) ^ n) := Nat.mul_le_mul_left _ hmaster
    _ = (2 * C.size * n) * (9 ^ n * (n ^ 2 - lo * hi) ^ n) := by ring
    _ ≤ (2 * C.size * n) * (7 ^ n * n ^ (2 * n)) := Nat.mul_le_mul_left _ hpow97
    _ = (2 * n ^ 2 * C.size) * (7 ^ n * n ^ (2 * n - 1)) := hn_rhs_eq

/-- `arborescenceFamily` does NOT belong to `mVP`. -/
theorem arborescenceFamily_not_inMVP : ¬ InMVP arborescenceFamily := by
  refine not_inMVP_of_exp_lower_bound (n₀ := 2) (step := 3) (a := 2) (b := 2) (by omega) ?_
  intro n hn C hWF heval
  calc
    2 ^ (n / 3) ≤ 2 * n ^ 2 * C.size :=
      arborescence_monotone_exp_lower_bound hn C hWF heval
    _ ≤ 2 * (n + 1) ^ 2 * C.size :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))

/-- **Unconditional Separation `mVP ⊊ VP` (`mvp_strict_subset_vp`):**
Every family in `mVP` lies in `VP`, whereas `arborescenceFamily` is a monotone
`{0, 1}`-coefficient polynomial family satisfying `arborescenceFamily ∈ VP \ mVP`. -/
theorem mvp_strict_subset_vp :
    (∀ F : PolyFamily, InMVP F → InVP F) ∧
      ∃ F : PolyFamily, F.IsMonotone ∧ InVP F ∧ ¬ InMVP F :=
  ⟨fun _ => mvp_subset_vp, arborescenceFamily, arborescenceFamily_isMonotone,
    arborescenceFamily_inVP, arborescenceFamily_not_inMVP⟩

/-! ## Section 4: Monotone vs. Non-Monotone Boolean & Algebraic Complexity Synthesis -/

/-- **Theorem 4 (Boolean & Algebraic Monotone vs. General Complexity Synthesis):**
Contrasts unconditional monotone lower bounds and the exponential power of negation
and cancellation across Boolean and algebraic circuit models:
1. **Boolean `CLIQUE` Monotone Lower Bound (`MonotoneKWAndRazborovBarrier`):**
   Every monotone Boolean circuit computing `(t ^ 2 + 1)`-Clique on `n ≥ 256 * t ^ 8`
   vertices (`t ≥ 2`) requires `≥ 2 ^ t` gates.
2. **Boolean Negation vs. Monotone Inapproximability (`PARITY`):**
   `parityFn m` (`m ≥ 2`) has a `4 * m`-gate general Boolean circuit with negation,
   while every monotone Boolean circuit errs on `≥ 2 ^ (m - 2)` inputs.
3. **Algebraic `Permanent` Lower Bound & `mVP ⊊ mVNP` (Jerrum–Snir 1982):**
   Every well-formed monotone algebraic circuit computing `permFamily` (`n ≥ 2`)
   satisfies `2 ^ ((n + 2) / 3) ≤ 2 * C.size * n`, separating `mVP ⊊ mVNP`.
4. **Algebraic Cancellation Power & `mVP ⊊ VP` (Valiant 1980 / Jerrum–Snir 1982):**
   Even for monotone `{0, 1}`-coefficient polynomials, subtraction yields an
   exponential speedup: `arborescenceFamily` has an explicit `≤ 8 * (n + 1) ^ 4`-gate
   general algebraic circuit via Bird's division-free determinant and Tutte's
   Directed Matrix-Tree Theorem, yet requires `2 ^ (n / 3) ≤ 2 * n ^ 2 * C.size`
   gates for every monotone algebraic circuit (`mVP ⊊ VP`). -/
theorem monotone_vs_general_boolean_and_algebraic_synthesis :
    (∀ t n : Nat, 2 ≤ t → 256 * t ^ 8 ≤ n →
      ∀ C : PNP.BoundedDepthFregeAndInterpolation.MonotoneCircuit (n * n),
        PNP.MonotoneKWAndRazborovBarrier.ComputesClique n (t ^ 2 + 1) C →
        2 ^ t ≤ C.size) ∧
    (∀ m : Nat, 2 ≤ m →
      (PNP.MonotoneKWAndRazborovBarrier.parityInterpCircuit m).size = 4 * m ∧
      (∀ x, (PNP.MonotoneKWAndRazborovBarrier.parityInterpCircuit m).eval x =
        PNP.MonotoneKWAndRazborovBarrier.parityFn m x) ∧
      ∀ C : PNP.BoundedDepthFregeAndInterpolation.MonotoneCircuit m,
        2 ^ (m - 2) ≤ (Finset.univ.filter
          (fun x => C.eval x ≠ PNP.MonotoneKWAndRazborovBarrier.parityFn m x)).card) ∧
    ((∀ F : PolyFamily, InMVP F → InMVNP F) ∧
      (∃ F : PolyFamily, F.IsMonotone ∧ InMVNP F ∧ ¬ InMVP F) ∧
      ∀ n : Nat, 2 ≤ n →
        ∀ C : MonotoneAlgCirc (n * n), C.WellFormed →
          (∀ x : Fin (n * n) → Int, evalMonotone C x = permFamily.eval n x) →
          2 ^ ((n + 2) / 3) ≤ 2 * C.size * n) ∧
    ((∀ F : PolyFamily, InMVP F → InVP F) ∧
      (∃ F : PolyFamily, F.IsMonotone ∧ InVP F ∧ ¬ InMVP F) ∧
      (∀ n : Nat, (arborescenceGenCirc n).WellFormed ∧
        (arborescenceGenCirc n).size ≤ 8 * (n + 1) ^ 4 ∧
        ∀ x : Fin (n * (n + 1)) → Int,
          evalGen (arborescenceGenCirc n) x = arborescenceFamily.eval n x) ∧
      ∀ n : Nat, 2 ≤ n →
        ∀ C : MonotoneAlgCirc (n * (n + 1)), C.WellFormed →
          (∀ x : Fin (n * (n + 1)) → Int, evalMonotone C x = arborescenceFamily.eval n x) →
          2 ^ (n / 3) ≤ 2 * n ^ 2 * C.size) :=
  ⟨fun _ _ ht hn _ hC =>
      PNP.MonotoneKWAndRazborovBarrier.razborov_alon_boppana_clique_lower_bound ht hn hC,
   fun _ hm =>
      let h := PNP.MonotoneKWAndRazborovBarrier.parity_linear_interp_vs_monotone_inapprox hm
      ⟨h.1.2.1, h.1.2.2, h.2⟩,
   ⟨mvp_strict_subset_mvnp.1, mvp_strict_subset_mvnp.2,
      fun _ hn C hWF heval => (perm_monotone_exp_lower_bound hn C hWF heval).2⟩,
   ⟨mvp_strict_subset_vp.1, mvp_strict_subset_vp.2, arborescenceGenCirc_spec,
      fun _ hn C hWF heval => arborescence_monotone_exp_lower_bound hn C hWF heval⟩⟩

end PNP.JerrumSnirMonotoneSeparations
