/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DAGResolutionWidthSize
import PNP.TreeCPDensityCore

/-!
# Bracket Principle Formulas, Prover Bisection, and Index-Width Translations

Formalizes Section 2, Section 3, and Appendix A of Göös, Maystre, Risse, & Sokolov
(*STOC 2025*, `doi:10.1145/3717823.3718229`, https://arxiv.org/abs/2411.14268 ):

1. **`DAGResProof.depth` and Step-Depth Accounting:**
   - Adds exact proof depth `DAGResProof.depth` (`0` for single-step proofs, `max(dL, dR) + 1`
     on resolution, `d₀ + 1` on weakening) over `PNP.DAGResolutionWidthSize.DAGResProof`.
2. **Bracket Alphabet, Pairs, Bit Encoding (`wideBrCNF`), and `3`-CNF Extension (`brCNF`):**
   - Defines bracket kinds `{tRed, tBlue, lRed, lBlue, rRed, rBlue}`, pairs `BracketPair n`,
     partial assignments `BracketPartial n`, and decidable falsification `falsifiesBracketAxiom`.
   - Encodes `(A1)–(A4)` and invalid-code exclusion as `wideBrCNF n` of boolean width
     `O(log n)` and index-width `≤ 4`, and translates `wideBrCNF n` into the `3`-CNF
     `brCNF n` of `poly(n)` variables and clauses via `single` and `axSuffix` extension vars.
3. **Index-Width Simulation (`Prop 5`) and Constructive `Prover` Bisection (`Theorem 3`):**
   - `wideToNarrow_dagRes` (`Prop 5`) compiles any non-tautological `DAGResProof (wideBrCNF n)`
     of index-width `W` into `DAGResProof (brCNF n)` of width `≤ 2 * W + 4` and size/depth
     scaled by `O(W)`.
   - A rank-memoized bisection `Prover` produces a `DAGResProof (wideBrCNF n)` of index-width
     `O(log n)` and size `n ^ O(log n)` and compiles via `Prop 5` to `DAGResProof (brCNF n)`.
4. **Backward Path Trace from `brCNF` Refutations to `Prover` (`Prop 6`):**
   - `dagResProof_to_prover` extracts a winning `BracketProver n` from any `π : DAGResProof (brCNF n)`
     with peak memory `≤ 4 * π.width + 4` indices and at most `5 * π.depth` rounds.
-/

set_option autoImplicit false

namespace PNP.BracketFormulaCore

open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.TreeCPDensityCore

/-! ## Section 1: General `DAGResProof` Depth and Clause Non-Tautology -/

/-- Step depth computed relative to the prefix list `depths` of previously derived steps. -/
def dagStepDepth {n : Nat} (depths : List Nat) : DAGResStep n → Nat
  | .axiomClause _ => 0
  | .weaken idx _ => depths.getD idx 0 + 1
  | .resolve _ iL iR _ => max (depths.getD iL 0) (depths.getD iR 0) + 1

/-- Helper accumulating step depths onto an initial prefix `init`. -/
def dagStepsDepthsFrom {n : Nat} (init : List Nat) (ss : List (DAGResStep n)) : List Nat :=
  ss.foldl (fun acc s => acc ++ [dagStepDepth acc s]) init

/-- List of step depths corresponding to each step in `steps`. -/
def dagStepsDepths {n : Nat} (steps : List (DAGResStep n)) : List Nat :=
  dagStepsDepthsFrom [] steps

/-- Proof depth of a `DAGResProof` (maximum root-to-axiom path length). -/
def dagResDepth {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : Nat :=
  (dagStepsDepths π.steps).getLastD 0

/-- Alias `.depth` dot-notation on `DAGResProof`. -/
def _root_.PNP.DAGResolutionWidthSize.DAGResProof.depth {n : Nat} {cnf : CNF n}
    (π : DAGResProof cnf) : Nat :=
  dagResDepth π

private theorem dagStepsDepths_append_aux {n : Nat} (ss : List (DAGResStep n)) (init : List Nat) :
    (dagStepsDepthsFrom init ss).length = init.length + ss.length ∧
    ∀ j < init.length, getElem? (dagStepsDepthsFrom init ss) j = getElem? init j := by
  induction ss generalizing init with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons s ss ih =>
      simp only [dagStepsDepthsFrom, List.foldl_cons, List.length_cons]
      have hsub := ih (init ++ [dagStepDepth init s])
      dsimp only [dagStepsDepthsFrom] at hsub
      refine ⟨by rw [hsub.1, List.length_append, List.length_singleton]; omega, fun j hj => ?_⟩
      have hj' : j < (init ++ [dagStepDepth init s]).length := by
        rw [List.length_append, List.length_singleton]; omega
      change getElem? _ j = getElem? init j
      rw [hsub.2 j hj']
      exact List.getElem?_append_left hj

/-- `dagStepsDepths steps` has the same length as `steps`. -/
theorem dagStepsDepths_length {n : Nat} (steps : List (DAGResStep n)) :
    (dagStepsDepths steps).length = steps.length := by
  simpa [dagStepsDepths] using (dagStepsDepths_append_aux steps []).1

private theorem dagStepsDepths_step_eq_aux {n : Nat} (ss : List (DAGResStep n)) :
    ∀ (init : List Nat) (k : Nat) (hk : k < ss.length),
      getElem? (dagStepsDepthsFrom init ss) (init.length + k) =
        some (dagStepDepth (dagStepsDepthsFrom init (ss.take k)) ss[k]) := by
  induction ss with
  | nil => intro init k hk; simp at hk
  | cons s ss ih =>
      intro init k hk
      cases k with
      | zero =>
          simp only [dagStepsDepthsFrom, List.foldl_cons, Nat.add_zero, List.take_zero,
            List.foldl_nil, List.getElem_cons_zero]
          have hsub := dagStepsDepths_append_aux ss (init ++ [dagStepDepth init s])
          have hlt : init.length < (init ++ [dagStepDepth init s]).length := by
            rw [List.length_append, List.length_singleton]; omega
          dsimp only [dagStepsDepthsFrom] at hsub
          change getElem? _ init.length = some (dagStepDepth init s)
          rw [hsub.2 init.length hlt]
          have hright := List.getElem?_append_right (l₁ := init) (l₂ := [dagStepDepth init s])
            (i := init.length) (Nat.le_refl _)
          change getElem? (init ++ [dagStepDepth init s]) init.length =
            some (dagStepDepth init s)
          rw [hright, Nat.sub_self]
          rfl
      | succ k =>
          simp only [dagStepsDepthsFrom, List.foldl_cons, List.take_succ_cons,
            List.getElem_cons_succ]
          have hk' : k < ss.length := by simp at hk; omega
          have hrec := ih (init ++ [dagStepDepth init s]) k hk'
          have hlen : (init ++ [dagStepDepth init s]).length + k = init.length + (k + 1) := by
            rw [List.length_append, List.length_singleton]; omega
          rw [← hlen]
          exact hrec

/-- Every entry `k < steps.length` of `dagStepsDepths steps` equals `dagStepDepth` applied to
the depth list of `steps.take k` and `steps[k]`. -/
theorem dagStepsDepths_getElem? {n : Nat} (steps : List (DAGResStep n))
    (k : Nat) (hk : k < steps.length) :
    getElem? (dagStepsDepths steps) k =
      some (dagStepDepth (dagStepsDepths (steps.take k)) steps[k]) := by
  simpa [dagStepsDepths] using dagStepsDepths_step_eq_aux steps [] k hk

private theorem getLastD_eq_getElem_of_pos (xs : List Nat) (d : Nat) (hpos : 0 < xs.length) :
    xs.getLastD d = xs[xs.length - 1] := by
  induction xs generalizing d with
  | nil => simp at hpos
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          let tail := y :: ys
          let full := x :: tail
          have hpos' : 0 < tail.length := by simp [tail]
          have hstep : tail.getLastD x = tail[tail.length - 1]' (Nat.sub_lt hpos' Nat.one_pos) :=
            ih x hpos'
          have hcons : full.getLastD d = tail.getLastD x := rfl
          have helem : full[full.length - 1] =
              tail[tail.length - 1]' (Nat.sub_lt hpos' Nat.one_pos) := by
            simp [full, tail]
          show full.getLastD d = full[full.length - 1]
          rw [hcons, hstep, helem]

private theorem dagStepsDepths_lt_succ_aux {n : Nat} {cnf : CNF n}
    (ss : List (DAGResStep n)) (prev : List (Clause n)) (init : List Nat)
    (hlen : prev.length = init.length)
    (hvalid : dagStepsValid cnf prev ss = true)
    (hinit : ∀ i (hi : i < init.length), init[i] ≤ i) :
    ∀ i, i < (dagStepsDepthsFrom init ss).length →
      (getElem? (dagStepsDepthsFrom init ss) i).getD 0 ≤ i := by
  induction ss generalizing prev init with
  | nil =>
      intro i hi
      dsimp only [dagStepsDepthsFrom, List.foldl_nil] at hi ⊢
      rw [List.getElem?_eq_getElem hi]
      exact hinit i hi
  | cons s ss ih =>
      intro i hi
      simp only [dagStepsDepthsFrom, List.foldl_cons] at hi ⊢
      simp only [dagStepsValid, Bool.and_eq_true] at hvalid
      refine ih (prev ++ [s.clause]) (init ++ [dagStepDepth init s])
        (by simp [hlen]) hvalid.2 (fun j hj => ?_) i hi
      rw [List.length_append, List.length_singleton] at hj
      by_cases hlt : j < init.length
      · rw [List.getElem_append_left hlt]; exact hinit j hlt
      · have hjEq : j = init.length := by omega
        subst hjEq
        let next := init ++ [dagStepDepth init s]
        have hr : next[init.length] = dagStepDepth init s := by simp [next]
        change next[init.length] ≤ init.length
        rw [hr]
        have hv := hvalid.1
        cases s with
        | axiomClause _ => dsimp only [dagStepDepth]; omega
        | weaken idx _ =>
            dsimp only [dagStepDepth]
            dsimp only [DAGResStep.isValid] at hv
            cases hget : prev[idx]? with
            | none => rw [hget] at hv; simp at hv
            | some c₀ =>
                have hidx_prev : idx < prev.length := (List.getElem?_eq_some_iff.mp hget).1
                have hidx : idx < init.length := by omega
                rw [List.getD_eq_getElem _ _ hidx]
                exact Nat.le_trans (Nat.succ_le_succ (hinit idx hidx)) hidx
        | resolve _ iL iR _ =>
            dsimp only [dagStepDepth]
            dsimp only [DAGResStep.isValid] at hv
            cases hLget : prev[iL]? with
            | none => rw [hLget] at hv; simp at hv
            | some cL =>
                cases hRget : prev[iR]? with
                | none => rw [hLget, hRget] at hv; simp at hv
                | some cR =>
                    have hiL : iL < init.length := by
                      have := (List.getElem?_eq_some_iff.mp hLget).1; omega
                    have hiR : iR < init.length := by
                      have := (List.getElem?_eq_some_iff.mp hRget).1; omega
                    rw [List.getD_eq_getElem _ _ hiL, List.getD_eq_getElem _ _ hiR]
                    have hbL : init[iL] + 1 ≤ init.length :=
                      Nat.le_trans (Nat.succ_le_succ (hinit iL hiL)) hiL
                    have hbR : init[iR] + 1 ≤ init.length :=
                      Nat.le_trans (Nat.succ_le_succ (hinit iR hiR)) hiR
                    omega

/-- Every step depth in `steps` is strictly less than `steps.length` (so `π.depth < π.size`). -/
theorem DAGResProof.depth_lt_size {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    π.depth < π.size := by
  dsimp only [PNP.DAGResolutionWidthSize.DAGResProof.depth, dagResDepth, DAGResProof.size]
  let ds := dagStepsDepths π.steps
  have hlen : ds.length = π.steps.length := dagStepsDepths_length π.steps
  have hpos : 0 < ds.length := by rw [hlen]; exact List.length_pos_of_ne_nil π.nonempty
  change ds.getLastD 0 < π.steps.length
  rw [getLastD_eq_getElem_of_pos ds 0 hpos]
  have hlt : ds.length - 1 < ds.length := Nat.sub_lt hpos Nat.one_pos
  have hle := dagStepsDepths_lt_succ_aux π.steps [] [] rfl π.valid
    (fun _ h => by simp at h) (ds.length - 1) hlt
  change (getElem? ds (ds.length - 1)).getD 0 ≤ ds.length - 1 at hle
  rw [List.getElem?_eq_getElem hlt] at hle
  dsimp only [Option.getD] at hle
  omega

/-- A clause is non-tautological if no variable occurs in it with both polarities. -/
def ClauseNonTautological {n : Nat} (c : Clause n) : Prop :=
  ∀ v : Fin n, ¬(⟨v, true⟩ ∈ c ∧ ⟨v, false⟩ ∈ c)

/-- Decidable check for `ClauseNonTautological`. -/
def clauseNonTautologicalBool {n : Nat} (c : Clause n) : Bool :=
  c.all fun l => !decide (⟨l.var, !l.sign⟩ ∈ c)

/-- `clauseNonTautologicalBool c = true` iff `ClauseNonTautological c`. -/
theorem clauseNonTautologicalBool_eq_true_iff {n : Nat} (c : Clause n) :
    clauseNonTautologicalBool c = true ↔ ClauseNonTautological c := by
  dsimp only [clauseNonTautologicalBool, ClauseNonTautological]
  rw [List.all_eq_true]
  constructor
  · intro h v ⟨ht, hf⟩
    have h1 := h ⟨v, true⟩ ht
    simp only [Bool.not_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    exact h1 hf
  · intro h l hl
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    rcases l with ⟨v, (_ | _)⟩
    · intro ht; exact h v ⟨ht, hl⟩
    · intro hf; exact h v ⟨hl, hf⟩

/-- All steps in a `DAGResProof` are non-tautological. -/
def _root_.PNP.DAGResolutionWidthSize.DAGResProof.NonTautological {n : Nat} {cnf : CNF n}
    (π : DAGResProof cnf) : Prop :=
  ∀ s ∈ π.steps, ClauseNonTautological s.clause

/-- Push a weakening step onto a `DAGResBuilder`. -/
def DAGResBuilder.pushWeaken {n : Nat} {cnf : CNF n} (b : DAGResBuilder cnf)
    (idx : Nat) (c₀ c : Clause n)
    (hidx : b.clauses[idx]? = some c₀)
    (hsub : ∀ l ∈ c₀, l ∈ c) :
    { p : DAGResBuilder cnf × Nat //
      p.1.steps.length = b.steps.length + 1 ∧
      (∀ (i : Nat) (cl : Clause n), b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      p.1.clauses[p.2]? = some c } := by
  have hval : (DAGResStep.weaken idx c).isValid cnf b.clauses = true := by
    dsimp only [DAGResStep.isValid]
    rw [hidx, List.all_eq_true]
    intro l hl; exact decide_eq_true (hsub l hl)
  obtain ⟨⟨b', out⟩, heq, _, hmono, hget⟩ := b.push (.weaken idx c) hval
  exact ⟨(b', out), by rw [heq, List.length_append, List.length_singleton], hmono, hget⟩

/-! ## Section 2: Bracket Principle Alphabet, Axioms `(A1)–(A4)`, `wideBrCNF`, and `brCNF` -/

/-- The two colors of brackets in the bracket principle. -/
inductive BracketColor where
  | red
  | blue
  deriving DecidableEq, Repr, Inhabited

/-- The six bracket types `Σ_kind = {tRed, tBlue, lRed, lBlue, rRed, rBlue}`. -/
inductive BracketKind where
  | tRed
  | tBlue
  | lRed
  | lBlue
  | rRed
  | rBlue
  deriving DecidableEq, Repr, Inhabited

/-- Color of a bracket kind (`red` or `blue`). -/
def BracketKind.color : BracketKind → BracketColor
  | .tRed | .lRed | .rRed => .red
  | .tBlue | .lBlue | .rBlue => .blue

/-- Opening bracket kind of a given color (`lRed` or `lBlue`). -/
def BracketColor.openKind : BracketColor → BracketKind
  | .red => .lRed
  | .blue => .lBlue

/-- Closing bracket kind of a given color (`rRed` or `rBlue`). -/
def BracketColor.closeKind : BracketColor → BracketKind
  | .red => .rRed
  | .blue => .rBlue

/-- Trivial bracket kind of a given color (`tRed` or `tBlue`). -/
def BracketColor.trivialKind : BracketColor → BracketKind
  | .red => .tRed
  | .blue => .tBlue

/-- Canonical embedding `BracketKind → Fin 6`. -/
def BracketKind.toFin6 : BracketKind → Fin 6
  | .tRed => ⟨0, by omega⟩
  | .tBlue => ⟨1, by omega⟩
  | .lRed => ⟨2, by omega⟩
  | .lBlue => ⟨3, by omega⟩
  | .rRed => ⟨4, by omega⟩
  | .rBlue => ⟨5, by omega⟩

/-- Inverse mapping `Fin 6 → BracketKind`. -/
def BracketKind.ofFin6 : Fin 6 → BracketKind
  | ⟨0, _⟩ => .tRed
  | ⟨1, _⟩ => .tBlue
  | ⟨2, _⟩ => .lRed
  | ⟨3, _⟩ => .lBlue
  | ⟨4, _⟩ => .rRed
  | ⟨5, _⟩ => .rBlue

/-- Roundtrip `ofFin6 (toFin6 k) = k`. -/
@[simp] theorem BracketKind.ofFin6_toFin6 (k : BracketKind) :
    BracketKind.ofFin6 k.toFin6 = k := by
  cases k <;> rfl

/-- Roundtrip `toFin6 (ofFin6 x) = x`. -/
@[simp] theorem BracketKind.toFin6_ofFin6 (x : Fin 6) :
    (BracketKind.ofFin6 x).toFin6 = x := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | k + 6 => omega

/-- List of all `6` bracket kinds. -/
def allBracketKinds : List BracketKind :=
  [.tRed, .tBlue, .lRed, .lBlue, .rRed, .rBlue]

/-- Every `BracketKind` belongs to `allBracketKinds`. -/
theorem mem_allBracketKinds (k : BracketKind) : k ∈ allBracketKinds := by
  cases k <;> simp [allBracketKinds]

/-- A symbol `σ = (kind, ptr) ∈ Σ` at a string position over `[n]`. -/
structure BracketSym (n : Nat) where
  kind : BracketKind
  ptr : Fin n
  deriving DecidableEq, Repr

/-- Enumerates all `6 * n` symbols in `BracketSym n`. -/
def allBracketSyms (n : Nat) : List (BracketSym n) :=
  allBracketKinds.flatMap fun k => (List.finRange n).map fun p => ⟨k, p⟩

/-- Every `σ : BracketSym n` appears in `allBracketSyms n`. -/
theorem mem_allBracketSyms {n : Nat} (σ : BracketSym n) : σ ∈ allBracketSyms n := by
  dsimp only [allBracketSyms]
  rw [List.mem_flatMap]
  refine ⟨σ.kind, mem_allBracketKinds σ.kind, List.mem_map.mpr ⟨σ.ptr, List.mem_finRange _, ?_⟩⟩
  cases σ; rfl

/-- Length of `allBracketSyms n` is `6 * n`. -/
theorem allBracketSyms_length (n : Nat) : (allBracketSyms n).length = 6 * n := by
  dsimp only [allBracketSyms, allBracketKinds]
  simp [List.length_finRange]; omega

/-- A bracket pair `P = (color, l, r)` with `l ≤ r` (trivial when `l = r`, matched when `l < r`). -/
structure BracketPair (n : Nat) where
  color : BracketColor
  l : Fin n
  r : Fin n
  hle : l.val ≤ r.val
  deriving DecidableEq, Repr

/-- Number of indices enclosed by `P`: `r - l + 1`. -/
def BracketPair.area {n : Nat} (P : BracketPair n) : Nat :=
  P.r.val - P.l.val + 1

/-- Whether index `i` is covered by `P` (`P.l ≤ i ≤ P.r`). -/
def BracketPair.covers {n : Nat} (P : BracketPair n) (i : Fin n) : Bool :=
  decide (P.l.val ≤ i.val ∧ i.val ≤ P.r.val)

/-- Whether `outer` strictly encloses `inner` (`outer.l < inner.l ∧ inner.r < outer.r`). -/
def BracketPair.encloses {n : Nat} (outer inner : BracketPair n) : Bool :=
  decide (outer.l.val < inner.l.val ∧ inner.r.val < outer.r.val)

/-- Whether `p` and `q` strictly cross (`p.l < q.l < p.r < q.r` or symmetric). -/
def BracketPair.crosses {n : Nat} (p q : BracketPair n) : Bool :=
  decide ((p.l.val < q.l.val ∧ q.l.val < p.r.val ∧ p.r.val < q.r.val) ∨
    (q.l.val < p.l.val ∧ p.l.val < q.r.val ∧ q.r.val < p.r.val))

/-- Whether `P` is a trivial single-position bracket (`P.l = P.r`). -/
def BracketPair.isTrivial {n : Nat} (P : BracketPair n) : Bool :=
  decide (P.l = P.r)

/-- Symbol placed at the left endpoint `P.l` of bracket pair `P`. -/
def BracketPair.leftSym {n : Nat} (P : BracketPair n) : BracketSym n :=
  ⟨if P.l = P.r then P.color.trivialKind else P.color.openKind, P.r⟩

/-- Symbol placed at the right endpoint `P.r` of bracket pair `P`. -/
def BracketPair.rightSym {n : Nat} (P : BracketPair n) : BracketSym n :=
  ⟨if P.l = P.r then P.color.trivialKind else P.color.closeKind, P.l⟩

/-- List of all `BracketPair n`s (`2 * n^2` upper bound on length). -/
def allBracketPairs (n : Nat) : List (BracketPair n) :=
  [BracketColor.red, BracketColor.blue].flatMap fun c =>
    (List.finRange n).flatMap fun l =>
      (List.finRange n).filterMap fun r =>
        if h : l.val ≤ r.val then some (⟨c, l, r, h⟩ : BracketPair n) else none

/-- Every `P : BracketPair n` belongs to `allBracketPairs n`. -/
theorem mem_allBracketPairs {n : Nat} (P : BracketPair n) : P ∈ allBracketPairs n := by
  dsimp only [allBracketPairs]
  rw [List.mem_flatMap]
  refine ⟨P.color, by cases P.color <;> simp, List.mem_flatMap.mpr ⟨P.l, List.mem_finRange _, ?_⟩⟩
  rw [List.mem_filterMap]
  refine ⟨P.r, List.mem_finRange _, ?_⟩
  simp [P.hle]

/-- `allBracketPairs n` is duplicate-free. -/
theorem allBracketPairs_nodup (n : Nat) : (allBracketPairs n).Nodup := by
  dsimp only [allBracketPairs]
  have hMidNodup : ∀ a : BracketColor,
      ((List.finRange n).flatMap fun l =>
        (List.finRange n).filterMap fun r =>
          if h : l.val ≤ r.val then some (⟨a, l, r, h⟩ : BracketPair n) else none).Nodup := by
    intro a
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro l _
      refine List.Nodup.filterMap ?_ (List.nodup_finRange n)
      intro r₁ r₂ y hy₁ hy₂
      simp only [Option.mem_def] at hy₁ hy₂
      split_ifs at hy₁
      · simp at hy₁
        split_ifs at hy₂
        · simp at hy₂; subst hy₁; exact congrArg BracketPair.r hy₂.symm
    · refine List.Pairwise.imp (fun {l₁ l₂} hne x hx₁ hx₂ => ?_) (List.nodup_finRange n)
      rw [List.mem_filterMap] at hx₁ hx₂
      rcases hx₁ with ⟨r₁, _, hx₁⟩; rcases hx₂ with ⟨r₂, _, hx₂⟩
      split_ifs at hx₁
      · simp at hx₁
        split_ifs at hx₂
        · simp at hx₂; rw [← hx₁] at hx₂; exact hne (congrArg BracketPair.l hx₂).symm
  have hDisj : ∀ x ∈ ((List.finRange n).flatMap fun l =>
        (List.finRange n).filterMap fun r =>
          if h : l.val ≤ r.val then some (⟨BracketColor.red, l, r, h⟩ : BracketPair n) else none),
      x ∉ ((List.finRange n).flatMap fun l =>
        (List.finRange n).filterMap fun r =>
          if h : l.val ≤ r.val then some (⟨BracketColor.blue, l, r, h⟩ : BracketPair n) else none) := by
    intro x hx hy
    rw [List.mem_flatMap] at hx hy
    rcases hx with ⟨l₁, _, hx⟩; rcases hy with ⟨l₂, _, hy⟩
    rw [List.mem_filterMap] at hx hy
    rcases hx with ⟨r₁, _, hx⟩; rcases hy with ⟨r₂, _, hy⟩
    split_ifs at hx
    · simp at hx
      split_ifs at hy
      · simp at hy
        rw [← hx] at hy
        have hc := congrArg BracketPair.color hy
        cases hc
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact List.nodup_append.mpr ⟨hMidNodup .red, hMidNodup .blue,
    fun x hx y hy heq => hDisj x hx (heq ▸ hy)⟩

/-- Length of `allBracketPairs n` is at most `2 * n * n`. -/
theorem allBracketPairs_length_le (n : Nat) : (allBracketPairs n).length ≤ 2 * n * n := by
  dsimp only [allBracketPairs]
  have hInner : ∀ (c : BracketColor) (l : Fin n),
      ((List.finRange n).filterMap fun r =>
        if h : l.val ≤ r.val then some (⟨c, l, r, h⟩ : BracketPair n) else none).length ≤ n := by
    intro c l
    have hle := List.length_filterMap_le (f := fun r =>
      if h : l.val ≤ r.val then some (⟨c, l, r, h⟩ : BracketPair n) else none) (List.finRange n)
    simpa [List.length_finRange] using hle
  have hMid : ∀ c : BracketColor,
      ((List.finRange n).flatMap fun l =>
        (List.finRange n).filterMap fun r =>
          if h : l.val ≤ r.val then some (⟨c, l, r, h⟩ : BracketPair n) else none).length ≤ n * n := by
    intro c
    rw [List.length_flatMap]
    calc ((List.finRange n).map fun l =>
          ((List.finRange n).filterMap fun r =>
            if h : l.val ≤ r.val then some (⟨c, l, r, h⟩ : BracketPair n) else none).length).sum
        ≤ ((List.finRange n).map fun _ => n).sum := by
          refine List.sum_le_sum ?_
          intro l _; exact hInner c l
      _ = n * n := by simp [List.sum_replicate, List.length_finRange]
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
  have h1 := hMid .red
  have h2 := hMid .blue
  calc _ ≤ n * n + n * n := Nat.add_le_add h1 h2
    _ = 2 * (n * n) := (Nat.two_mul _).symm
    _ = 2 * n * n := (Nat.mul_assoc 2 n n).symm

/-- Partial symbol assignment `ρ : Fin n → Option (BracketSym n)`. -/
abbrev BracketPartial (n : Nat) := Fin n → Option (BracketSym n)

/-- Ordered list of assigned indices in `ρ`. -/
def partialSupport {n : Nat} (ρ : BracketPartial n) : List (Fin n) :=
  (List.finRange n).filter fun i => (ρ i).isSome

/-- Number of indices currently assigned by `ρ`. -/
def partialSize {n : Nat} (ρ : BracketPartial n) : Nat :=
  (partialSupport ρ).length

/-- Every `i` with `ρ i = some σ` belongs to `partialSupport ρ`. -/
theorem mem_partialSupport_iff {n : Nat} (ρ : BracketPartial n) (i : Fin n) :
    i ∈ partialSupport ρ ↔ (ρ i).isSome = true := by
  dsimp only [partialSupport]
  simp [List.mem_filter, List.mem_finRange]

/-- Whether `σ₁, σ₂` form a valid matched pair `(lRed, rRed)` or `(lBlue, rBlue)`. -/
def isMatchingPairKind (k₁ k₂ : BracketKind) : Bool :=
  (k₁ == .lRed && k₂ == .rRed) || (k₁ == .lBlue && k₂ == .rBlue)

/-- Whether `(k₁, k₂)` violates `(A4)` adjacent red/blue transition. -/
def isForbiddenAdjKind (k₁ k₂ : BracketKind) : Bool :=
  (k₁ == .rRed || k₁ == .tRed) && (k₂ == .lBlue || k₂ == .tBlue)

/-- Decidable check whether partial symbol assignment `ρ` falsifies any axiom `(A1)–(A4)`. -/
def falsifiesBracketAxiom {n : Nat} (ρ : BracketPartial n) : Bool :=
  let a1Start :=
    match h : n with
    | 0 => false
    | _ + 1 =>
        match ρ ⟨0, by omega⟩ with
        | none => false
        | some σ => !(σ.kind == .tRed || σ.kind == .lRed)
  let a1End :=
    match h : n with
    | 0 => false
    | m + 1 =>
        match ρ ⟨m, by omega⟩ with
        | none => false
        | some σ => !(σ.kind == .tBlue || σ.kind == .rBlue)
  let a2Self := (List.finRange n).any fun i =>
    match ρ i with
    | none => false
    | some σ => σ.ptr == i && !(σ.kind == .tRed || σ.kind == .tBlue)
  let a2Ptr := (List.finRange n).any fun i =>
    match ρ i with
    | none => false
    | some σi =>
        match ρ σi.ptr with
        | none => false
        | some σj =>
            σj.ptr != i ||
            (decide (i.val < σi.ptr.val) && !isMatchingPairKind σi.kind σj.kind)
  let a3Cross := (List.finRange n).any fun i =>
    match ρ i with
    | none => false
    | some σi =>
        let j := σi.ptr
        match ρ j with
        | none => false
        | some σj =>
            decide (i.val < j.val) && σj.ptr == i &&
            (List.finRange n).any fun i' =>
              match ρ i' with
              | none => false
              | some σi' =>
                  let j' := σi'.ptr
                  match ρ j' with
                  | none => false
                  | some σj' =>
                      σj'.ptr == i' &&
                      decide (i.val < i'.val && i'.val < j.val && j.val < j'.val)
  let a4Adj := (List.finRange n).any fun i =>
    if h : i.val + 1 < n then
      match ρ i, ρ ⟨i.val + 1, h⟩ with
      | some σ₁, some σ₂ => isForbiddenAdjKind σ₁.kind σ₂.kind
      | _, _ => false
    else false
  a1Start || a1End || a2Self || a2Ptr || a3Cross || a4Adj

/-- Empty partial assignment `*^n`. -/
def emptyPartial (n : Nat) : BracketPartial n := fun _ => none

/-- Restriction of `ρ` keeping only indices in `keep`. -/
def restrictPartial {n : Nat} (ρ : BracketPartial n) (keep : List (Fin n)) : BracketPartial n :=
  fun i => if i ∈ keep then ρ i else none

/-- Updating `ρ` at index `i` to `some σ`. -/
def setPartial {n : Nat} (ρ : BracketPartial n) (i : Fin n) (σ : BracketSym n) : BracketPartial n :=
  fun j => if j = i then some σ else ρ j

/-- `partialSupport (restrictPartial ρ keep)` has length at most `keep.length`. -/
theorem partialSize_restrictPartial_le {n : Nat} (ρ : BracketPartial n) (keep : List (Fin n)) :
    partialSize (restrictPartial ρ keep) ≤ keep.length := by
  dsimp only [partialSize, partialSupport, restrictPartial]
  refine nodup_length_le_of_subset _ keep
    (List.Nodup.filter _ (List.nodup_finRange n)) ?_
  intro i hi
  simp only [List.mem_filter, List.mem_finRange, true_and] at hi
  split_ifs at hi with hmem
  · exact hmem
  · simp at hi

/-- `partialSize (setPartial ρ i σ) ≤ partialSize ρ + 1`. -/
theorem partialSize_setPartial_le {n : Nat} (ρ : BracketPartial n)
    (i : Fin n) (σ : BracketSym n) :
    partialSize (setPartial ρ i σ) ≤ partialSize ρ + 1 := by
  dsimp only [partialSize, partialSupport, setPartial]
  have hsub : ∀ x ∈ ((List.finRange n).filter fun j =>
      (if j = i then some σ else ρ j).isSome),
      x ∈ i :: ((List.finRange n).filter fun j => (ρ j).isSome) := by
    intro x hx
    simp only [List.mem_filter, List.mem_finRange, true_and] at hx
    by_cases heq : x = i
    · subst heq; exact List.mem_cons_self
    · simp only [heq, ↓reduceIte] at hx
      exact List.mem_cons_of_mem _ (by simp [List.mem_filter, List.mem_finRange, hx])
  have hle := nodup_length_le_of_subset _ _ (List.Nodup.filter _ (List.nodup_finRange n)) hsub
  simpa [List.length_cons] using hle

/-! ### Bit-Level Encoding `wideNumVars n` and Wide CNF `wideBrCNF n` -/

/-- Number of bits needed to encode a pointer `< n` (`ptrBits n = ⌊log₂ n⌋ + 1`). -/
def ptrBits (n : Nat) : Nat := Nat.log 2 n + 1

/-- Total Boolean variables per string index (`3` kind bits + `ptrBits n` pointer bits). -/
def symBits (n : Nat) : Nat := 3 + ptrBits n

/-- Every `n` is strictly below `2 ^ ptrBits n`. -/
theorem lt_two_pow_ptrBits (n : Nat) : n < 2 ^ ptrBits n := by
  dsimp only [ptrBits]
  rcases n with _ | m
  · decide
  · exact Nat.lt_pow_succ_log_self (by omega) _

/-- Bound `2 ^ symBits n ≤ 16 * max 1 n`. -/
theorem two_pow_symBits_le (n : Nat) : 2 ^ symBits n ≤ 16 * max 1 n := by
  dsimp only [symBits, ptrBits]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hexp : 2 ^ (3 + (Nat.log 2 n + 1)) = 16 * 2 ^ Nat.log 2 n := by
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
      have : 2 ^ 3 = 8 := rfl
      omega
    rw [hexp, max_eq_right hn]
    exact Nat.mul_le_mul_left 16 hlog

/-- Number of Boolean variables in the wide bracket formula `wideBrCNF n`. -/
def wideNumVars (n : Nat) : Nat := n * symBits n

/-- Canonical variable `(i, k)` in `Fin (wideNumVars n)`. -/
def wideVar {n : Nat} (i : Fin n) (k : Fin (symBits n)) : Fin (wideNumVars n) :=
  ⟨i.val * symBits n + k.val, by
    dsimp only [wideNumVars]
    calc i.val * symBits n + k.val < i.val * symBits n + symBits n := Nat.add_lt_add_left k.isLt _
      _ = (i.val + 1) * symBits n := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ n * symBits n := Nat.mul_le_mul_right _ i.isLt⟩

/-- Injectivity of `wideVar`. -/
theorem wideVar_inj {n : Nat} {i₁ i₂ : Fin n} {k₁ k₂ : Fin (symBits n)}
    (h : wideVar i₁ k₁ = wideVar i₂ k₂) : i₁ = i₂ ∧ k₁ = k₂ := by
  have hv : i₁.val * symBits n + k₁.val = i₂.val * symBits n + k₂.val :=
    congrArg Fin.val h
  have hk := k₁.isLt; have hk2 := k₂.isLt
  have h1 : i₁.val = i₂.val := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁.val + 1) * symBits n ≤ i₂.val * symBits n := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · have : (i₂.val + 1) * symBits n ≤ i₁.val * symBits n := Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
  have h2 : k₁.val = k₂.val := by rw [h1] at hv; omega
  exact ⟨Fin.ext h1, Fin.ext h2⟩

/-- Position index `Fin n` associated with wide Boolean variable `v`. -/
def wideVarIdx {n : Nat} (v : Fin (wideNumVars n)) : Fin n :=
  ⟨v.val / symBits n, by
    have hpos : 0 < symBits n := by dsimp only [symBits, ptrBits]; omega
    exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq v.isLt (Nat.mul_comm _ _))⟩

/-- Bit offset `Fin (symBits n)` associated with wide Boolean variable `v`. -/
def wideVarBit {n : Nat} (v : Fin (wideNumVars n)) : Fin (symBits n) :=
  ⟨v.val % symBits n, Nat.mod_lt _ (by dsimp only [symBits, ptrBits]; omega)⟩

/-- Roundtrip `wideVarIdx (wideVar i k) = i` and `wideVarBit (wideVar i k) = k`. -/
@[simp] theorem wideVarIdx_wideVar {n : Nat} (i : Fin n) (k : Fin (symBits n)) :
    wideVarIdx (wideVar i k) = i := by
  apply Fin.ext
  dsimp only [wideVarIdx, wideVar]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by dsimp only [symBits, ptrBits]; omega),
    Nat.div_eq_of_lt k.isLt, Nat.zero_add]

/-- Roundtrip `wideVarBit (wideVar i k) = k`. -/
@[simp] theorem wideVarBit_wideVar {n : Nat} (i : Fin n) (k : Fin (symBits n)) :
    wideVarBit (wideVar i k) = k := by
  apply Fin.ext
  dsimp only [wideVarBit, wideVar]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]

/-- Roundtrip reconstructing `v` from `wideVarIdx v` and `wideVarBit v`. -/
@[simp] theorem wideVar_idx_bit {n : Nat} (v : Fin (wideNumVars n)) :
    wideVar (wideVarIdx v) (wideVarBit v) = v := by
  apply Fin.ext
  dsimp only [wideVar, wideVarIdx, wideVarBit]
  exact Nat.div_add_mod' v.val (symBits n)

/-- Boolean value of bit `k` in the binary encoding of symbol `σ : BracketSym n`. -/
def encBit {n : Nat} (σ : BracketSym n) (k : Fin (symBits n)) : Bool :=
  if k.val < 3 then Nat.testBit σ.kind.toFin6.val k.val
  else Nat.testBit σ.ptr.val (k.val - 3)

/-- Bitmask pair `(pos, neg)` encoding a single-index clause over the `symBits n` bits of an
index `i : Fin n`. -/
structure SingleMask (n : Nat) where
  pos : Fin (2 ^ symBits n)
  neg : Fin (2 ^ symBits n)
  deriving DecidableEq, Repr

/-- Empty single-index mask `(0, 0)`. -/
def SingleMask.empty (n : Nat) : SingleMask n :=
  ⟨⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩⟩

/-- Disjunction (bitwise OR) of two `SingleMask n` values. -/
def SingleMask.union {n : Nat} (a b : SingleMask n) : SingleMask n :=
  ⟨⟨a.pos.val ||| b.pos.val, Nat.or_lt_two_pow a.pos.isLt b.pos.isLt⟩,
   ⟨a.neg.val ||| b.neg.val, Nat.or_lt_two_pow a.neg.isLt b.neg.isLt⟩⟩

/-- Single positive or negative literal mask at bit `k`. -/
def SingleMask.singleton {n : Nat} (k : Fin (symBits n)) (sign : Bool) : SingleMask n :=
  let bitVal := 2 ^ k.val
  have hlt : bitVal < 2 ^ symBits n := Nat.pow_lt_pow_right (by omega) k.isLt
  if sign then ⟨⟨bitVal, hlt⟩, ⟨0, Nat.two_pow_pos _⟩⟩
  else ⟨⟨0, Nat.two_pow_pos _⟩, ⟨bitVal, hlt⟩⟩

/-- Remove literal `(k, sign)` from `m`. -/
def SingleMask.eraseLit {n : Nat} (m : SingleMask n) (k : Fin (symBits n)) (sign : Bool) :
    SingleMask n :=
  let clr := fun x : Nat => if Nat.testBit x k.val then x ^^^ (2 ^ k.val) else x
  have hbit : 2 ^ k.val < 2 ^ symBits n := Nat.pow_lt_pow_right (by omega) k.isLt
  have hclr : ∀ (f : Fin (2 ^ symBits n)), clr f.val < 2 ^ symBits n := by
    intro f
    dsimp only [clr]
    split_ifs
    · exact Nat.xor_lt_two_pow f.isLt hbit
    · exact f.isLt
  if sign then ⟨⟨clr m.pos.val, hclr m.pos⟩, m.neg⟩
  else ⟨m.pos, ⟨clr m.neg.val, hclr m.neg⟩⟩

/-- Total number of `SingleMask n` values per position (`2^{2 * symBits n}`). -/
def numMasks (n : Nat) : Nat :=
  2 ^ symBits n * 2 ^ symBits n

/-- Bound `numMasks n ≤ 256 * (max 1 n) ^ 2`. -/
theorem numMasks_le (n : Nat) : numMasks n ≤ 256 * (max 1 n) ^ 2 := by
  dsimp only [numMasks]
  have h := two_pow_symBits_le n
  calc 2 ^ symBits n * 2 ^ symBits n
      ≤ (16 * max 1 n) * (16 * max 1 n) := Nat.mul_le_mul h h
    _ = 256 * (max 1 n) ^ 2 := by ring

/-- Convert a `SingleMask n` to `Fin (numMasks n)`. -/
def SingleMask.toFin {n : Nat} (m : SingleMask n) : Fin (numMasks n) :=
  ⟨m.pos.val * 2 ^ symBits n + m.neg.val, by
    dsimp only [numMasks]
    calc m.pos.val * 2 ^ symBits n + m.neg.val
        < m.pos.val * 2 ^ symBits n + 2 ^ symBits n := Nat.add_lt_add_left m.neg.isLt _
      _ = (m.pos.val + 1) * 2 ^ symBits n := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ symBits n * 2 ^ symBits n := Nat.mul_le_mul_right _ m.pos.isLt⟩

/-- Convert `Fin (numMasks n)` back to `SingleMask n`. -/
def SingleMask.ofFin {n : Nat} (f : Fin (numMasks n)) : SingleMask n :=
  let B := 2 ^ symBits n
  have hB : 0 < B := Nat.two_pow_pos _
  ⟨⟨f.val / B, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq f.isLt (Nat.mul_comm _ _))⟩,
   ⟨f.val % B, Nat.mod_lt _ hB⟩⟩

/-- Roundtrip `SingleMask.ofFin m.toFin = m`. -/
@[simp] theorem SingleMask.ofFin_toFin {n : Nat} (m : SingleMask n) :
    SingleMask.ofFin m.toFin = m := by
  dsimp only [SingleMask.ofFin, SingleMask.toFin]
  have hB : 0 < 2 ^ symBits n := Nat.two_pow_pos _
  rcases m with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  simp only [SingleMask.mk.injEq, Fin.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hq, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

/-- Roundtrip `SingleMask.toFin (SingleMask.ofFin f) = f`. -/
@[simp] theorem SingleMask.toFin_ofFin {n : Nat} (f : Fin (numMasks n)) :
    (SingleMask.ofFin f).toFin = f := by
  apply Fin.ext
  dsimp only [SingleMask.toFin, SingleMask.ofFin]
  exact Nat.div_add_mod' f.val (2 ^ symBits n)

/-- List of all `SingleMask n`s. -/
def allSingleMasks (n : Nat) : List (SingleMask n) :=
  (List.finRange (numMasks n)).map SingleMask.ofFin

/-- Every `m : SingleMask n` belongs to `allSingleMasks n`. -/
theorem mem_allSingleMasks {n : Nat} (m : SingleMask n) : m ∈ allSingleMasks n := by
  dsimp only [allSingleMasks]
  refine List.mem_map.mpr ⟨m.toFin, List.mem_finRange _, SingleMask.ofFin_toFin m⟩

/-- Check whether `SingleMask n` is tautological (`pos` and `neg` share a bit). -/
def SingleMask.isTaut {n : Nat} (m : SingleMask n) : Bool :=
  (m.pos.val &&& m.neg.val) != 0

/-- Check whether `SingleMask n` is the empty mask `(0, 0)`. -/
def SingleMask.isEmpty {n : Nat} (m : SingleMask n) : Bool :=
  m.pos.val == 0 && m.neg.val == 0

/-- Evaluate a `SingleMask n` against a bit assignment `bits : Fin (symBits n) → Bool`. -/
def SingleMask.evalBits {n : Nat} (bits : Fin (symBits n) → Bool) (m : SingleMask n) : Bool :=
  (List.finRange (symBits n)).any fun k =>
    (Nat.testBit m.pos.val k.val && bits k) || (Nat.testBit m.neg.val k.val && !bits k)

/-- Evaluate a `SingleMask n` at a bracket symbol `σ : BracketSym n`. -/
def SingleMask.evalSym {n : Nat} (σ : BracketSym n) (m : SingleMask n) : Bool :=
  m.evalBits (encBit σ)

/-- Render `(i, m)` as a clause over `Fin (wideNumVars n)`. -/
def SingleMask.toClause {n : Nat} (i : Fin n) (m : SingleMask n) : Clause (wideNumVars n) :=
  ((List.finRange (symBits n)).filterMap fun k =>
    if Nat.testBit m.pos.val k.val then some ⟨wideVar i k, true⟩ else none) ++
  ((List.finRange (symBits n)).filterMap fun k =>
    if Nat.testBit m.neg.val k.val then some ⟨wideVar i k, false⟩ else none)

/-- Literal membership characterization for `SingleMask.toClause`. -/
theorem mem_singleMask_toClause_iff {n : Nat} (i : Fin n) (m : SingleMask n)
    (l : Lit (wideNumVars n)) :
    l ∈ m.toClause i ↔
      ∃ k : Fin (symBits n), l.var = wideVar i k ∧
        (if l.sign then Nat.testBit m.pos.val k.val else Nat.testBit m.neg.val k.val) = true := by
  dsimp only [SingleMask.toClause]
  rw [List.mem_append, List.mem_filterMap, List.mem_filterMap]
  constructor
  · rintro (⟨k, _, hk⟩ | ⟨k, _, hk⟩)
    · split_ifs at hk with hbit
      cases hk; exact ⟨k, rfl, hbit⟩
    · split_ifs at hk with hbit
      cases hk; exact ⟨k, rfl, hbit⟩
  · rintro ⟨k, hvar, hbit⟩
    rcases l with ⟨v, (_ | _)⟩
    · right; refine ⟨k, List.mem_finRange _, ?_⟩
      dsimp only at hvar; subst hvar
      simp only [Bool.false_eq_true, ↓reduceIte] at hbit
      simp [hbit]
    · left; refine ⟨k, List.mem_finRange _, ?_⟩
      dsimp only at hvar; subst hvar
      simp only [↓reduceIte] at hbit
      simp [hbit]

/-- `SingleMask.toClause i (SingleMask.empty n)` is empty. -/
theorem singleMask_empty_toClause {n : Nat} (i : Fin n) :
    (SingleMask.empty n).toClause i = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro l hl
  obtain ⟨k, _, hbit⟩ := (mem_singleMask_toClause_iff i (SingleMask.empty n) l).mp hl
  dsimp only [SingleMask.empty] at hbit
  cases l.sign <;> simp at hbit

/-- Exact equivalence between `Clause.eval (m.toClause i) a` and `SingleMask.evalBits`. -/
theorem singleMask_toClause_eval_iff {n : Nat} (i : Fin n) (m : SingleMask n)
    (a : Fin (wideNumVars n) → Bool) :
    Clause.eval (m.toClause i) a = m.evalBits (fun k => a (wideVar i k)) := by
  apply Bool.eq_iff_iff.mpr
  dsimp only [Clause.eval, SingleMask.evalBits]
  rw [List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨l, hl, hlit⟩
    obtain ⟨k, hvar, hbit⟩ := (mem_singleMask_toClause_iff i m l).mp hl
    refine ⟨k, List.mem_finRange _, ?_⟩
    dsimp only [Lit.eval] at hlit
    rw [hvar] at hlit
    cases hs : l.sign
    · rw [hs] at hlit hbit
      simp only [Bool.false_eq_true, ↓reduceIte] at hbit
      have hfalse : a (wideVar i k) = false := by
        cases hval : a (wideVar i k) <;> simp_all
      simp [hbit, hfalse]
    · rw [hs] at hlit hbit
      simp only [↓reduceIte] at hbit
      have htrue : a (wideVar i k) = true := by
        cases hval : a (wideVar i k) <;> simp_all
      simp [hbit, htrue]
  · rintro ⟨k, _, hk⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hk
    rcases hk with ⟨hp, ha⟩ | ⟨hn, ha⟩
    · refine ⟨⟨wideVar i k, true⟩, (mem_singleMask_toClause_iff i m _).mpr ⟨k, rfl, hp⟩, ?_⟩
      dsimp only [Lit.eval]
      rw [ha]; rfl
    · refine ⟨⟨wideVar i k, false⟩, (mem_singleMask_toClause_iff i m _).mpr ⟨k, rfl, hn⟩, ?_⟩
      dsimp only [Lit.eval]
      rw [ha]; rfl

/-- Distributivity `evalBits bits (a.union b) = (evalBits bits a || evalBits bits b)`. -/
theorem singleMask_evalBits_union {n : Nat} (bits : Fin (symBits n) → Bool)
    (a b : SingleMask n) :
    (a.union b).evalBits bits = (a.evalBits bits || b.evalBits bits) := by
  apply Bool.eq_iff_iff.mpr
  dsimp only [SingleMask.evalBits, SingleMask.union]
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Nat.testBit_or, List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, ⟨hp | hp, hb⟩ | ⟨hn | hn, hb⟩⟩
    · exact Or.inl ⟨k, Or.inl ⟨hp, hb⟩⟩
    · exact Or.inr ⟨k, Or.inl ⟨hp, hb⟩⟩
    · exact Or.inl ⟨k, Or.inr ⟨hn, hb⟩⟩
    · exact Or.inr ⟨k, Or.inr ⟨hn, hb⟩⟩
  · rintro (⟨k, ⟨hp, hb⟩ | ⟨hn, hb⟩⟩ | ⟨k, ⟨hp, hb⟩ | ⟨hn, hb⟩⟩)
    · exact ⟨k, Or.inl ⟨Or.inl hp, hb⟩⟩
    · exact ⟨k, Or.inr ⟨Or.inl hn, hb⟩⟩
    · exact ⟨k, Or.inl ⟨Or.inr hp, hb⟩⟩
    · exact ⟨k, Or.inr ⟨Or.inr hn, hb⟩⟩

/-- A tautological mask evaluates to `true` under every bit vector `bits`. -/
theorem singleMask_evalBits_of_isTaut {n : Nat} (bits : Fin (symBits n) → Bool)
    {m : SingleMask n} (htaut : m.isTaut = true) : m.evalBits bits = true := by
  dsimp only [SingleMask.isTaut] at htaut
  have hne : m.pos.val &&& m.neg.val ≠ 0 := by
    simpa [bne_iff_ne] using htaut
  obtain ⟨k, hk⟩ : ∃ k : Nat, Nat.testBit (m.pos.val &&& m.neg.val) k = true := by
    by_contra hnone
    apply hne
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    cases hj : Nat.testBit (m.pos.val &&& m.neg.val) j
    · rfl
    · exact False.elim (hnone ⟨j, hj⟩)
  rw [Nat.testBit_and, Bool.and_eq_true] at hk
  have hklt : k < symBits n := by
    by_contra hge
    have hpow : m.pos.val < 2 ^ k :=
      Nat.lt_of_lt_of_le m.pos.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge))
    rw [Nat.testBit_lt_two_pow hpow] at hk
    cases hk.1
  dsimp only [SingleMask.evalBits]
  rw [List.any_eq_true]
  refine ⟨⟨k, hklt⟩, List.mem_finRange _, ?_⟩
  cases hb : bits ⟨k, hklt⟩ <;> simp [hk.1, hk.2]

/-- Empty mask evaluates to `false` under every bit vector `bits`. -/
theorem singleMask_evalBits_of_isEmpty {n : Nat} (bits : Fin (symBits n) → Bool)
    {m : SingleMask n} (hempty : m.isEmpty = true) : m.evalBits bits = false := by
  dsimp only [SingleMask.isEmpty] at hempty
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hempty
  dsimp only [SingleMask.evalBits]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [List.any_eq_true] at h
  rcases h with ⟨k, _, hk⟩
  simp [hempty.1, hempty.2] at hk

/-- Build a `SingleMask n` forbidding bit assignments matching `p`. -/
def maskOfPattern (n : Nat) (p : Fin (symBits n) → Option Bool) : SingleMask n :=
  (List.finRange (symBits n)).foldl (fun acc k =>
    match p k with
    | none => acc
    | some b => acc.union (SingleMask.singleton k (!b))) (SingleMask.empty n)

private theorem maskOfPattern_fold_spec (n : Nat) (p : Fin (symBits n) → Option Bool)
    (ks : List (Fin (symBits n))) (hnodup : ks.Nodup) (init : SingleMask n)
    (hinit : ∀ j : Fin (symBits n), j ∈ ks →
      Nat.testBit init.pos.val j.val = false ∧ Nat.testBit init.neg.val j.val = false) :
    ∀ j : Fin (symBits n),
      Nat.testBit (ks.foldl (fun acc k =>
        match p k with | none => acc | some b => acc.union (SingleMask.singleton k (!b))) init).pos.val j.val =
        (Nat.testBit init.pos.val j.val || (decide (j ∈ ks) && (p j == some false))) ∧
      Nat.testBit (ks.foldl (fun acc k =>
        match p k with | none => acc | some b => acc.union (SingleMask.singleton k (!b))) init).neg.val j.val =
        (Nat.testBit init.neg.val j.val || (decide (j ∈ ks) && (p j == some true))) := by
  induction ks generalizing init with
  | nil =>
      intro j
      simp
  | cons k ks ih =>
      simp only [List.foldl_cons]
      have hnd := List.nodup_cons.mp hnodup
      let step : SingleMask n := match p k with
        | none => init
        | some b => init.union (SingleMask.singleton k (!b))
      have hstep_ks : ∀ j ∈ ks,
          Nat.testBit step.pos.val j.val = false ∧ Nat.testBit step.neg.val j.val = false := by
        intro j hj
        have hjk : j ≠ k := fun heq => hnd.1 (heq ▸ hj)
        have hvalne : k.val ≠ j.val := Fin.val_ne_of_ne (Ne.symm hjk)
        have hj0 := hinit j (List.mem_cons_of_mem _ hj)
        dsimp only [step]
        cases hp : p k with
        | none => exact hj0
        | some b =>
            dsimp only [SingleMask.union, SingleMask.singleton]
            cases b <;> simp [Nat.testBit_or, hj0.1, hj0.2, hvalne]
      have hrec := ih hnd.2 step hstep_ks
      intro j
      have hj := hrec j
      by_cases hjk : j = k
      · subst hjk
        have hj0 := hinit j List.mem_cons_self
        have hnmem : j ∉ ks := hnd.1
        rw [hj.1, hj.2]
        simp only [decide_eq_false hnmem, Bool.false_and, Bool.or_false,
          List.mem_cons_self, decide_true, Bool.true_and]
        dsimp only [step]
        cases hp : p j with
        | none => simp [hj0.1, hj0.2]
        | some b =>
            dsimp only [SingleMask.union, SingleMask.singleton]
            cases b <;> simp [Nat.testBit_or, hj0.1, hj0.2]
      · have hvalne : k.val ≠ j.val := Fin.val_ne_of_ne (Ne.symm hjk)
        rw [hj.1, hj.2]
        simp only [List.mem_cons, hjk, false_or]
        dsimp only [step]
        cases hp : p k with
        | none => simp
        | some b =>
            dsimp only [SingleMask.union, SingleMask.singleton]
            cases b <;> simp [Nat.testBit_or, hvalne]

/-- Literal bits of `maskOfPattern n p` match `p`. -/
theorem maskOfPattern_bits {n : Nat} (p : Fin (symBits n) → Option Bool) (j : Fin (symBits n)) :
    Nat.testBit (maskOfPattern n p).pos.val j.val = (p j == some false) ∧
    Nat.testBit (maskOfPattern n p).neg.val j.val = (p j == some true) := by
  have h := maskOfPattern_fold_spec n p (List.finRange (symBits n)) (List.nodup_finRange _)
    (SingleMask.empty n) (fun _ _ => by simp [SingleMask.empty]) j
  simpa [maskOfPattern, SingleMask.empty, List.mem_finRange] using h

/-- `maskOfPattern` is always falsified iff all `some b` constraints of `p` hold. -/
theorem maskOfPattern_evalBits_eq_false {n : Nat} (p : Fin (symBits n) → Option Bool)
    (bits : Fin (symBits n) → Bool) :
    (maskOfPattern n p).evalBits bits = false ↔ ∀ k b, p k = some b → bits k = b := by
  dsimp only [SingleMask.evalBits]
  rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
  constructor
  · intro h k b hk
    by_contra hne
    apply h
    refine ⟨k, List.mem_finRange _, ?_⟩
    obtain ⟨hp, hn⟩ := maskOfPattern_bits p k
    cases b <;> cases hbk : bits k <;> simp [hk, hp, hn, hbk] at hne ⊢
  · rintro h ⟨k, _, hk⟩
    obtain ⟨hp, hn⟩ := maskOfPattern_bits p k
    rw [hp, hn] at hk
    cases hp_k : p k with
    | none => simp [hp_k] at hk
    | some b =>
        have hbk := h k b hp_k
        cases b <;> simp [hp_k, hbk] at hk

/-- A wide bracket axiom storing at most `4` distinct position indices and their single-index
forbidden masks. -/
structure WideAxiom (n : Nat) where
  parts : List (Fin n × SingleMask n)
  len_le : parts.length ≤ 4
  nodup_idx : (parts.map Prod.fst).Nodup

/-- Expand a `WideAxiom` into a flat clause over `wideNumVars n`. -/
def WideAxiom.toClause {n : Nat} (ax : WideAxiom n) : Clause (wideNumVars n) :=
  ax.parts.flatMap fun p => p.2.toClause p.1

/-- Pattern matching a specific `BracketKind` on the low `3` kind bits. -/
def kindPat {n : Nat} (bk : BracketKind) (k : Fin (symBits n)) : Option Bool :=
  if k.val < 3 then some (Nat.testBit bk.toFin6.val k.val) else none

/-- Pattern matching a specific pointer `j : Fin n` on the upper `ptrBits n` pointer bits. -/
def ptrPat {n : Nat} (j : Fin n) (k : Fin (symBits n)) : Option Bool :=
  if k.val < 3 then none else some (Nat.testBit j.val (k.val - 3))

/-- Pattern matching a full symbol `(bk, j)`. -/
def symPat {n : Nat} (bk : BracketKind) (j : Fin n) (k : Fin (symBits n)) : Option Bool :=
  if k.val < 3 then some (Nat.testBit bk.toFin6.val k.val)
  else some (Nat.testBit j.val (k.val - 3))

/-- Invalid-kind (`kind ∈ {6, 7}`) axioms on every position `i`. -/
def invalidKindAxioms (n : Nat) : List (WideAxiom n) :=
  (List.finRange n).map fun i =>
    let pat : Fin (symBits n) → Option Bool := fun k =>
      if k.val = 1 ∨ k.val = 2 then some true else none
    ⟨[(i, maskOfPattern n pat)], by simp, by simp⟩

/-- Invalid-pointer (`ptr ≥ n`) prefix-trie axioms on every position `i`. -/
def invalidPtrAxioms (n : Nat) : List (WideAxiom n) :=
  match n with
  | 0 => []
  | m + 1 =>
      (List.finRange (m + 1)).flatMap fun i =>
        (List.finRange (ptrBits (m + 1))).filterMap fun b =>
          if Nat.testBit m b.val then none
          else
            let pat : Fin (symBits (m + 1)) → Option Bool := fun k =>
              if k.val < 3 then none
              else
                let q := k.val - 3
                if b.val < q then some (Nat.testBit m q)
                else if q = b.val then some true
                else none
            some ⟨[(i, maskOfPattern (m + 1) pat)], by simp, by simp⟩

/-- Axiom `(A1)` boundary color axioms at index `0` and index `n - 1`. -/
def a1Axioms (n : Nat) : List (WideAxiom n) :=
  match n with
  | 0 => []
  | m + 1 =>
      let startBad : List BracketKind := [.tBlue, .lBlue, .rRed, .rBlue]
      let endBad : List BracketKind := [.tRed, .lRed, .rRed, .lBlue]
      (startBad.map fun bk =>
        ⟨[(⟨0, by omega⟩, maskOfPattern (m + 1) (kindPat bk))], by simp, by simp⟩) ++
      (endBad.map fun bk =>
        ⟨[(⟨m, by omega⟩, maskOfPattern (m + 1) (kindPat bk))], by simp, by simp⟩)

/-- Axiom `(A2)` self-loop axioms forbidding non-trivial brackets with `ptr = i`. -/
def a2SelfAxioms (n : Nat) : List (WideAxiom n) :=
  let nonTriv : List BracketKind := [.lRed, .lBlue, .rRed, .rBlue]
  (List.finRange n).flatMap fun i =>
    nonTriv.map fun bk =>
      ⟨[(i, maskOfPattern n (symPat bk i))], by simp, by simp⟩

/-- Axiom `(A2)` pointer symmetry axioms enforcing `p(s_i) = j → p(s_j) = i`. -/
def a2PtrAxioms (n : Nat) : List (WideAxiom n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      if hne : i = j then []
      else
        (List.finRange (ptrBits n)).map fun b =>
          let patJ : Fin (symBits n) → Option Bool := fun k =>
            if k.val = 3 + b.val then some (!Nat.testBit i.val b.val) else none
          ⟨[(i, maskOfPattern n (ptrPat j)), (j, maskOfPattern n patJ)],
            by simp, by simp [hne]⟩

/-- Axiom `(A2)` color and open/close matching axioms for `i < j`. -/
def a2MatchAxioms (n : Nat) : List (WideAxiom n) :=
  let badPairs : List (BracketKind × BracketKind) :=
    (allBracketKinds.flatMap fun k₁ => allBracketKinds.map fun k₂ => (k₁, k₂)).filter
      fun p => !isMatchingPairKind p.1 p.2
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      if hlt : i.val < j.val then
        badPairs.map fun p =>
          ⟨[(i, maskOfPattern n (symPat p.1 j)), (j, maskOfPattern n (symPat p.2 i))],
            by simp, by simp [Fin.ext_iff, Nat.ne_of_lt hlt]⟩
      else []

/-- Axiom `(A3)` no-crossing axioms for `i < i' < j < j'`. -/
def a3CrossAxioms (n : Nat) : List (WideAxiom n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun i' =>
      (List.finRange n).flatMap fun j =>
        (List.finRange n).filterMap fun j' =>
          if hord : i.val < i'.val ∧ i'.val < j.val ∧ j.val < j'.val then
            have h12 : i ≠ i' := fun h => by subst h; omega
            have h13 : i ≠ j := fun h => by subst h; omega
            have h14 : i ≠ j' := fun h => by subst h; omega
            have h23 : i' ≠ j := fun h => by subst h; omega
            have h24 : i' ≠ j' := fun h => by subst h; omega
            have h34 : j ≠ j' := fun h => by subst h; omega
            some ⟨[(i, maskOfPattern n (ptrPat j)), (i', maskOfPattern n (ptrPat j')),
                   (j, maskOfPattern n (ptrPat i)), (j', maskOfPattern n (ptrPat i'))],
              by simp, by simp [h12, h13, h14, h23, h24, h34]⟩
          else none

/-- Axiom `(A4)` adjacent red/blue transition axioms. -/
def a4AdjAxioms (n : Nat) : List (WideAxiom n) :=
  let badAdj : List (BracketKind × BracketKind) :=
    (allBracketKinds.flatMap fun k₁ => allBracketKinds.map fun k₂ => (k₁, k₂)).filter
      fun p => isForbiddenAdjKind p.1 p.2
  (List.finRange n).flatMap fun i =>
    if hnext : i.val + 1 < n then
      badAdj.map fun p =>
        let j : Fin n := ⟨i.val + 1, hnext⟩
        have hne : i ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp only [j] at this; omega
        ⟨[(i, maskOfPattern n (kindPat p.1)), (j, maskOfPattern n (kindPat p.2))],
          by simp, by simp [hne]⟩
    else []

/-- Complete list of `WideAxiom n` entries generating `wideBrCNF n`. -/
def wideAxioms (n : Nat) : List (WideAxiom n) :=
  invalidKindAxioms n ++ invalidPtrAxioms n ++ a1Axioms n ++ a2SelfAxioms n ++
  a2PtrAxioms n ++ a2MatchAxioms n ++ a3CrossAxioms n ++ a4AdjAxioms n

/-- The wide `O(log n)`-width, index-width-`≤ 4` CNF formula `wideBrCNF n` encoding `(A1)–(A4)`
and binary representation validity over `wideNumVars n` variables. -/
def wideBrCNF (n : Nat) : CNF (wideNumVars n) :=
  (wideAxioms n).map WideAxiom.toClause

/-- Number of wide axioms in `wideBrCNF n`. -/
def numWideAxioms (n : Nat) : Nat :=
  (wideAxioms n).length

/-- Extension variable identifiers for the narrow `3`-CNF `brCNF n`: either a single-index mask
variable `y_{i, m}` or an axiom suffix split variable `y_{ax, stage}`. -/
inductive ExtVar (n : Nat) where
  | single (i : Fin n) (m : SingleMask n)
  | axSuffix (axIdx : Fin (numWideAxioms n)) (stage : Fin 4)
  deriving DecidableEq, Repr

/-- Number of Boolean variables in `brCNF n`. -/
def brNumVars (n : Nat) : Nat :=
  n * numMasks n + numWideAxioms n * 4

/-- Encode an `ExtVar n` as a variable index in `Fin (brNumVars n)`. -/
def brVar {n : Nat} : ExtVar n → Fin (brNumVars n)
  | .single i m =>
      ⟨i.val * numMasks n + m.toFin.val, by
        dsimp only [brNumVars]
        have hm := m.toFin.isLt
        have hi := i.isLt
        calc i.val * numMasks n + m.toFin.val
            < i.val * numMasks n + numMasks n := Nat.add_lt_add_left hm _
          _ = (i.val + 1) * numMasks n := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ n * numMasks n := Nat.mul_le_mul_right _ hi
          _ ≤ n * numMasks n + numWideAxioms n * 4 := Nat.le_add_right _ _⟩
  | .axSuffix idx stage =>
      ⟨n * numMasks n + idx.val * 4 + stage.val, by
        dsimp only [brNumVars]
        have hs := stage.isLt
        have hidx := idx.isLt
        have h4 : idx.val * 4 + stage.val < numWideAxioms n * 4 := by omega
        omega⟩

/-- Decode `Fin (brNumVars n)` back to `ExtVar n`. -/
def finToExtVar {n : Nat} (v : Fin (brNumVars n)) : ExtVar n :=
  let base := n * numMasks n
  if h : v.val < base then
    have hM : 0 < numMasks n := by
      dsimp only [numMasks]; exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    let i : Fin n := ⟨v.val / numMasks n,
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h (Nat.mul_comm _ _))⟩
    let mf : Fin (numMasks n) := ⟨v.val % numMasks n, Nat.mod_lt _ hM⟩
    .single i (SingleMask.ofFin mf)
  else
    let off := v.val - base
    have hv : v.val < brNumVars n := v.isLt
    have hoff : off < numWideAxioms n * 4 := by dsimp only [brNumVars] at hv; omega
    let idx : Fin (numWideAxioms n) := ⟨off / 4, by omega⟩
    let stage : Fin 4 := ⟨off % 4, by omega⟩
    .axSuffix idx stage

/-- Roundtrip `finToExtVar (brVar e) = e`. -/
@[simp] theorem finToExtVar_brVar {n : Nat} (e : ExtVar n) :
    finToExtVar (brVar e) = e := by
  cases e with
  | single i m =>
      dsimp only [finToExtVar, brVar]
      have hM : 0 < numMasks n := by
        dsimp only [numMasks]; exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      have hlt : i.val * numMasks n + m.toFin.val < n * numMasks n := by
        calc i.val * numMasks n + m.toFin.val
            < i.val * numMasks n + numMasks n := Nat.add_lt_add_left m.toFin.isLt _
          _ = (i.val + 1) * numMasks n := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ n * numMasks n := Nat.mul_le_mul_right _ i.isLt
      split_ifs
      simp only [ExtVar.single.injEq]
      constructor
      · apply Fin.ext
        change (i.val * numMasks n + m.toFin.val) / numMasks n = i.val
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt m.toFin.isLt, Nat.zero_add]
      · have hmod : (i.val * numMasks n + m.toFin.val) % numMasks n = m.toFin.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt m.toFin.isLt]
        have hmf : (⟨(i.val * numMasks n + m.toFin.val) % numMasks n,
            Nat.mod_lt _ hM⟩ : Fin (numMasks n)) = m.toFin := Fin.ext hmod
        rw [hmf, SingleMask.ofFin_toFin]
  | axSuffix idx stage =>
      dsimp only [finToExtVar, brVar]
      have hge : ¬(n * numMasks n + idx.val * 4 + stage.val < n * numMasks n) := by omega
      split_ifs
      have hdiv : (n * numMasks n + idx.val * 4 + stage.val - n * numMasks n) / 4 = idx.val := by
        have hs := stage.isLt; omega
      have hmod : (n * numMasks n + idx.val * 4 + stage.val - n * numMasks n) % 4 = stage.val := by
        have hs := stage.isLt; omega
      simp [hdiv, hmod]

/-- Roundtrip `brVar (finToExtVar v) = v`. -/
@[simp] theorem brVar_finToExtVar {n : Nat} (v : Fin (brNumVars n)) :
    brVar (finToExtVar v) = v := by
  apply Fin.ext
  dsimp only [finToExtVar]
  split_ifs with h
  · dsimp only [brVar]
    rw [SingleMask.toFin_ofFin]
    exact Nat.div_add_mod' v.val (numMasks n)
  · dsimp only [brVar]
    omega

/-- Top-level `wideBrCNF` axiom unit clauses `[y_{ax, 0}]`. -/
def brAxiomRootClauses (n : Nat) : CNF (brNumVars n) :=
  (List.finRange (numWideAxioms n)).map fun idx =>
    [⟨brVar (.axSuffix idx ⟨0, by omega⟩), true⟩]

/-- Empty single-index falsity clauses `[¬y_{i, ∅}]`. -/
def brEmptySingleClauses (n : Nat) : CNF (brNumVars n) :=
  (List.finRange n).map fun i =>
    [⟨brVar (.single i (SingleMask.empty n)), false⟩]

/-- Complementary single-literal axioms `y_x ∨ y_{¬x}` and `¬y_x ∨ ¬y_{¬x}`. -/
def brBitNegClauses (n : Nat) : CNF (brNumVars n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange (symBits n)).flatMap fun k =>
      let yPos := brVar (.single i (SingleMask.singleton k true))
      let yNeg := brVar (.single i (SingleMask.singleton k false))
      [[⟨yPos, true⟩, ⟨yNeg, true⟩], [⟨yPos, false⟩, ⟨yNeg, false⟩]]

/-- Disjunction equivalence clauses `y_{m₁ ∪ m₂} ↔ y_{m₁} ∨ y_{m₂}` on each index `i`. -/
def brSingleUnionClauses (n : Nat) : CNF (brNumVars n) :=
  (List.finRange n).flatMap fun i =>
    (allSingleMasks n).flatMap fun m₁ =>
      (allSingleMasks n).flatMap fun m₂ =>
        let y₁ := brVar (.single i m₁)
        let y₂ := brVar (.single i m₂)
        let yU := brVar (.single i (m₁.union m₂))
        [[⟨y₁, false⟩, ⟨yU, true⟩],
         [⟨y₂, false⟩, ⟨yU, true⟩],
         [⟨yU, false⟩, ⟨y₁, true⟩, ⟨y₂, true⟩]]

/-- Retrieve the wide bracket axiom at index `idx : Fin (numWideAxioms n)`. -/
def wideAxAt (n : Nat) (idx : Fin (numWideAxioms n)) : WideAxiom n :=
  (wideAxioms n).get idx

/-- Axiom suffix-decomposition `3`-CNF clauses linking `y_{ax, stage}` across `≤ 4` parts. -/
def brAxSplitClauses (n : Nat) : CNF (brNumVars n) :=
  (List.finRange (numWideAxioms n)).flatMap fun idx =>
    let ax := wideAxAt n idx
    (List.finRange 4).flatMap fun stage =>
      let rem := ax.parts.drop stage.val
      let yCur := brVar (.axSuffix idx stage)
      match rem with
      | [] => [[⟨yCur, false⟩]]
      | [(i, m)] =>
          let yS := brVar (.single i m)
          [[⟨yCur, false⟩, ⟨yS, true⟩], [⟨yS, false⟩, ⟨yCur, true⟩]]
      | (i, m) :: _ :: _ =>
          if hnext : stage.val + 1 < 4 then
            let yS := brVar (.single i m)
            let yN := brVar (.axSuffix idx ⟨stage.val + 1, hnext⟩)
            [[⟨yS, false⟩, ⟨yCur, true⟩],
             [⟨yN, false⟩, ⟨yCur, true⟩],
             [⟨yCur, false⟩, ⟨yS, true⟩, ⟨yN, true⟩]]
          else []

/-- The narrow `3`-CNF bracket principle formula `brCNF n` over `brNumVars n` variables. -/
def brCNF (n : Nat) : CNF (brNumVars n) :=
  brAxiomRootClauses n ++ brEmptySingleClauses n ++ brBitNegClauses n ++
  brSingleUnionClauses n ++ brAxSplitClauses n

/-- Every clause of `brCNF n` has width at most `3` (`cnfWidth (brCNF n) ≤ 3`). -/
theorem brCNF_width_le_three (n : Nat) : cnfWidth (brCNF n) ≤ 3 := by
  refine cnfWidth_le_of_all ?_
  intro c hc
  refine Nat.le_trans (length_dedupLits_le c) ?_
  dsimp only [brCNF, brAxiomRootClauses, brEmptySingleClauses, brBitNegClauses,
    brSingleUnionClauses, brAxSplitClauses] at hc
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hc
  rcases hc with (((⟨idx, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, k, _, h⟩) |
    ⟨i, _, m₁, _, m₂, _, h⟩) | ⟨idx, _, stage, _, h⟩
  · simp
  · simp
  · rcases List.mem_cons.mp h with rfl | h
    · simp
    · rcases List.mem_singleton.mp h with rfl; simp
  · rcases List.mem_cons.mp h with rfl | h
    · simp
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · rcases List.mem_singleton.mp h with rfl; simp
  · split at h
    · rcases List.mem_singleton.mp h with rfl; simp
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · rcases List.mem_singleton.mp h with rfl; simp
    · split_ifs at h
      · rcases List.mem_cons.mp h with rfl | h
        · simp
        · rcases List.mem_cons.mp h with rfl | h
          · simp
          · rcases List.mem_singleton.mp h with rfl; simp
      · cases h

/-! ## Section 3: Index-Width Simulation (`Proposition 5`: `wideToNarrow_dagRes`) -/

private theorem dagStepsDepthsFrom_snoc {n : Nat} (init : List Nat) (ss : List (DAGResStep n))
    (s : DAGResStep n) :
    dagStepsDepthsFrom init (ss ++ [s]) =
      dagStepsDepthsFrom init ss ++ [dagStepDepth (dagStepsDepthsFrom init ss) s] := by
  induction ss generalizing init with
  | nil => simp [dagStepsDepthsFrom]
  | cons x xs ih =>
      simp only [List.cons_append, dagStepsDepthsFrom, List.foldl_cons]
      exact ih (init ++ [dagStepDepth init x])

/-- Appending one step `s` to `steps` appends `dagStepDepth (dagStepsDepths steps) s` to
`dagStepsDepths steps`. -/
theorem dagStepsDepths_snoc {n : Nat} (steps : List (DAGResStep n)) (s : DAGResStep n) :
    dagStepsDepths (steps ++ [s]) =
      dagStepsDepths steps ++ [dagStepDepth (dagStepsDepths steps) s] :=
  dagStepsDepthsFrom_snoc [] steps s

/-- Depth entries `< steps.length` are preserved when appending a step `s`. -/
theorem dagStepsDepths_snoc_getD {n : Nat} (steps : List (DAGResStep n)) (s : DAGResStep n)
    (i : Nat) (hi : i < steps.length) :
    (dagStepsDepths (steps ++ [s])).getD i 0 = (dagStepsDepths steps).getD i 0 := by
  rw [dagStepsDepths_snoc]
  have hlen : i < (dagStepsDepths steps).length := by rw [dagStepsDepths_length]; exact hi
  rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ (by
    rw [List.length_append, List.length_singleton]; omega), List.getElem_append_left hlen]

/-- Depth at the newly appended index `steps.length` equals `dagStepDepth (dagStepsDepths steps) s`. -/
theorem dagStepsDepths_snoc_last {n : Nat} (steps : List (DAGResStep n)) (s : DAGResStep n) :
    (dagStepsDepths (steps ++ [s])).getD steps.length 0 =
      dagStepDepth (dagStepsDepths steps) s := by
  rw [dagStepsDepths_snoc, ← dagStepsDepths_length steps]
  have hlt : (dagStepsDepths steps).length <
      (dagStepsDepths steps ++ [dagStepDepth (dagStepsDepths steps) s]).length := by
    rw [List.length_append, List.length_singleton]; omega
  rw [List.getD_eq_getElem _ _ hlt]
  simp

private theorem dagStepsWidth_foldl_max {n : Nat} (ss : List (DAGResStep n)) (init : Nat) :
    ss.foldl (fun m d => max m (clauseWidth d.clause)) init =
      max init (ss.foldl (fun m d => max m (clauseWidth d.clause)) 0) := by
  induction ss generalizing init with
  | nil => simp
  | cons s ss ih =>
      simp only [List.foldl_cons, Nat.zero_max]
      rw [ih (max init (clauseWidth s.clause)), ih (clauseWidth s.clause)]
      exact Nat.max_assoc init (clauseWidth s.clause) _

/-- Appending one step `s` updates `dagStepsWidth` by `max` with `clauseWidth s.clause`. -/
theorem dagStepsWidth_snoc {n : Nat} (steps : List (DAGResStep n)) (s : DAGResStep n) :
    dagStepsWidth (steps ++ [s]) = max (dagStepsWidth steps) (clauseWidth s.clause) := by
  dsimp only [dagStepsWidth]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Deduplicate a list over a decidable-equality type preserving membership. -/
def dedupEq {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedupEq xs else x :: dedupEq xs

/-- Membership characterization for `dedupEq`. -/
theorem mem_dedupEq {α : Type*} [DecidableEq α] {xs : List α} {x : α} :
    x ∈ dedupEq xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupEq]
  | cons y ys ih =>
      dsimp only [dedupEq]
      split_ifs with hmem
      · rw [ih, List.mem_cons]
        exact ⟨Or.inr, fun h => h.elim (fun heq => heq ▸ hmem) id⟩
      · rw [List.mem_cons, List.mem_cons, ih]

/-- `dedupEq` is duplicate-free. -/
theorem nodup_dedupEq {α : Type*} [DecidableEq α] (xs : List α) : (dedupEq xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
      dsimp only [dedupEq]
      split_ifs with hmem
      · exact ih
      · exact List.nodup_cons.mpr ⟨fun h => hmem (mem_dedupEq.mp h), ih⟩

/-- Length of `dedupEq xs` is at most `xs.length`. -/
theorem length_dedupEq_le {α : Type*} [DecidableEq α] (xs : List α) :
    (dedupEq xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [dedupEq]
  | cons y ys ih =>
      dsimp only [dedupEq]
      split_ifs
      · exact Nat.le_trans ih (Nat.le_succ _)
      · simpa using Nat.succ_le_succ ih

/-- Deduplicated list of string indices `Fin n` mentioned by a wide clause `c`. -/
def wideClauseIndices {n : Nat} (c : Clause (wideNumVars n)) : List (Fin n) :=
  dedupEq (c.map fun l => wideVarIdx l.var)

/-- Index-width of a wide clause (number of distinct positions `i ∈ Fin n` mentioned). -/
def wideClauseIndexWidth {n : Nat} (c : Clause (wideNumVars n)) : Nat :=
  (wideClauseIndices c).length

/-- Index-width of a sequence of wide resolution steps. -/
def wideStepsIndexWidth {n : Nat} (steps : List (DAGResStep (wideNumVars n))) : Nat :=
  steps.foldl (fun m s => max m (wideClauseIndexWidth s.clause)) 0

/-- Every step in `steps` has `wideClauseIndexWidth` at most `wideStepsIndexWidth steps`. -/
theorem wideClauseIndexWidth_le_steps {n : Nat} {steps : List (DAGResStep (wideNumVars n))}
    {s : DAGResStep (wideNumVars n)} (hs : s ∈ steps) :
    wideClauseIndexWidth s.clause ≤ wideStepsIndexWidth steps := by
  suffices h : ∀ (ss : List (DAGResStep (wideNumVars n))) (init : Nat),
      (∀ x ∈ ss, wideClauseIndexWidth x.clause ≤
        ss.foldl (fun m d => max m (wideClauseIndexWidth d.clause)) init) ∧
      init ≤ ss.foldl (fun m d => max m (wideClauseIndexWidth d.clause)) init from
    (h steps 0).1 s hs
  intro ss
  induction ss with
  | nil => intro init; refine ⟨fun _ hx => False.elim (by cases hx), Nat.le_refl _⟩
  | cons d ds ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init (wideClauseIndexWidth d.clause))
      refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 x hmem

/-- `i ∈ wideClauseIndices c` iff some literal in `c` has `wideVarIdx l.var = i`. -/
theorem mem_wideClauseIndices_iff {n : Nat} (c : Clause (wideNumVars n)) (i : Fin n) :
    i ∈ wideClauseIndices c ↔ ∃ l ∈ c, wideVarIdx l.var = i := by
  dsimp only [wideClauseIndices]
  rw [mem_dedupEq, List.mem_map]

/-- Single-index `SingleMask n` extracted from all literals of `c` belonging to index `i`. -/
def maskAt {n : Nat} (c : Clause (wideNumVars n)) (i : Fin n) : SingleMask n :=
  c.foldl (fun acc l =>
    if wideVarIdx l.var = i then acc.union (SingleMask.singleton (wideVarBit l.var) l.sign)
    else acc) (SingleMask.empty n)

private theorem maskAt_fold_spec {n : Nat} (i : Fin n) (c : Clause (wideNumVars n))
    (init : SingleMask n) (k : Fin (symBits n)) :
    (Nat.testBit (c.foldl (fun acc l =>
      if wideVarIdx l.var = i then acc.union (SingleMask.singleton (wideVarBit l.var) l.sign)
      else acc) init).pos.val k.val = true ↔
      Nat.testBit init.pos.val k.val = true ∨ ⟨wideVar i k, true⟩ ∈ c) ∧
    (Nat.testBit (c.foldl (fun acc l =>
      if wideVarIdx l.var = i then acc.union (SingleMask.singleton (wideVarBit l.var) l.sign)
      else acc) init).neg.val k.val = true ↔
      Nat.testBit init.neg.val k.val = true ∨ ⟨wideVar i k, false⟩ ∈ c) := by
  induction c generalizing init with
  | nil => simp
  | cons l ls ih =>
      simp only [List.foldl_cons]
      let step := if wideVarIdx l.var = i then
        init.union (SingleMask.singleton (wideVarBit l.var) l.sign) else init
      have hrec := ih step
      constructor
      · rw [hrec.1]
        dsimp only [step]
        by_cases hi : wideVarIdx l.var = i
        · simp only [hi, ↓reduceIte]
          dsimp only [SingleMask.union, SingleMask.singleton]
          cases hs : l.sign
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Nat.zero_testBit,
              Bool.or_false, List.mem_cons]
            constructor
            · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
            · rintro (h | heq | h)
              · exact Or.inl h
              · cases heq; simp at hs
              · exact Or.inr h
          · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
              List.mem_cons]
            constructor
            · rintro ((h | hbit) | h)
              · exact Or.inl h
              · right; left
                have hk : wideVarBit l.var = k := Fin.ext (of_decide_eq_true hbit)
                rcases l with ⟨v, b⟩
                dsimp only at hi hk hs
                have hb : b = true := hs
                subst hb
                have hv : v = wideVar i k := by rw [← wideVar_idx_bit v, hi, hk]
                subst hv; rfl
              · exact Or.inr (Or.inr h)
            · rintro (h | heq | h)
              · exact Or.inl (Or.inl h)
              · left; right; subst heq; simp
              · exact Or.inr h
        · simp only [hi, ↓reduceIte, List.mem_cons]
          constructor
          · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
          · rintro (h | heq | h)
            · exact Or.inl h
            · subst heq; simp at hi
            · exact Or.inr h
      · rw [hrec.2]
        dsimp only [step]
        by_cases hi : wideVarIdx l.var = i
        · simp only [hi, ↓reduceIte]
          dsimp only [SingleMask.union, SingleMask.singleton]
          cases hs : l.sign
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow,
              Bool.or_eq_true, List.mem_cons]
            constructor
            · rintro ((h | hbit) | h)
              · exact Or.inl h
              · right; left
                have hk : wideVarBit l.var = k := Fin.ext (of_decide_eq_true hbit)
                rcases l with ⟨v, b⟩
                dsimp only at hi hk hs
                have hb : b = false := hs
                subst hb
                have hv : v = wideVar i k := by rw [← wideVar_idx_bit v, hi, hk]
                subst hv; rfl
              · exact Or.inr (Or.inr h)
            · rintro (h | heq | h)
              · exact Or.inl (Or.inl h)
              · left; right; subst heq; simp
              · exact Or.inr h
          · simp only [↓reduceIte, Nat.testBit_or, Nat.zero_testBit, Bool.or_false, List.mem_cons]
            constructor
            · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
            · rintro (h | heq | h)
              · exact Or.inl h
              · cases heq; simp at hs
              · exact Or.inr h
        · simp only [hi, ↓reduceIte, List.mem_cons]
          constructor
          · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
          · rintro (h | heq | h)
            · exact Or.inl h
            · subst heq; simp at hi
            · exact Or.inr h

/-- `maskAt c i` has positive bit `k` iff `⟨wideVar i k, true⟩ ∈ c`. -/
theorem mem_maskAt_pos_iff {n : Nat} (c : Clause (wideNumVars n)) (i : Fin n)
    (k : Fin (symBits n)) :
    Nat.testBit (maskAt c i).pos.val k.val = true ↔ ⟨wideVar i k, true⟩ ∈ c := by
  have h := (maskAt_fold_spec i c (SingleMask.empty n) k).1
  simpa [maskAt, SingleMask.empty] using h

/-- `maskAt c i` has negative bit `k` iff `⟨wideVar i k, false⟩ ∈ c`. -/
theorem mem_maskAt_neg_iff {n : Nat} (c : Clause (wideNumVars n)) (i : Fin n)
    (k : Fin (symBits n)) :
    Nat.testBit (maskAt c i).neg.val k.val = true ↔ ⟨wideVar i k, false⟩ ∈ c := by
  have h := (maskAt_fold_spec i c (SingleMask.empty n) k).2
  simpa [maskAt, SingleMask.empty] using h

/-- Equality of `SingleMask n` follows from matching `.pos` and `.neg` test bits `< symBits n`. -/
theorem SingleMask.ext_bits {n : Nat} {a b : SingleMask n}
    (hp : ∀ k : Fin (symBits n), Nat.testBit a.pos.val k.val = Nat.testBit b.pos.val k.val)
    (hn : ∀ k : Fin (symBits n), Nat.testBit a.neg.val k.val = Nat.testBit b.neg.val k.val) :
    a = b := by
  have hfn : ∀ (x y : Fin (2 ^ symBits n)),
      (∀ k : Fin (symBits n), Nat.testBit x.val k.val = Nat.testBit y.val k.val) → x = y := by
    intro x y hk
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < symBits n
    · exact hk ⟨j, hj⟩
    · have hpx : x.val < 2 ^ j :=
        Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj))
      have hpy : y.val < 2 ^ j :=
        Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj))
      rw [Nat.testBit_lt_two_pow hpx, Nat.testBit_lt_two_pow hpy]
  cases a; cases b; simp only [SingleMask.mk.injEq]
  exact ⟨hfn _ _ hp, hfn _ _ hn⟩

/-- If `c₀ ⊆ c`, then `(maskAt c₀ i).union (maskAt c i) = maskAt c i`. -/
theorem maskAt_union_of_subset {n : Nat} {c₀ c : Clause (wideNumVars n)}
    (hsub : ∀ l ∈ c₀, l ∈ c) (i : Fin n) :
    (maskAt c₀ i).union (maskAt c i) = maskAt c i := by
  apply SingleMask.ext_bits
  · intro k
    apply Bool.eq_iff_iff.mpr
    dsimp only [SingleMask.union]
    rw [Nat.testBit_or, Bool.or_eq_true, mem_maskAt_pos_iff, mem_maskAt_pos_iff]
    exact ⟨fun h => h.elim (fun h0 => hsub _ h0) id, Or.inr⟩
  · intro k
    apply Bool.eq_iff_iff.mpr
    dsimp only [SingleMask.union]
    rw [Nat.testBit_or, Bool.or_eq_true, mem_maskAt_neg_iff, mem_maskAt_neg_iff]
    exact ⟨fun h => h.elim (fun h0 => hsub _ h0) id, Or.inr⟩

/-- If `m.isEmpty = true`, then `m = SingleMask.empty n`. -/
theorem singleMask_eq_empty_of_isEmpty {n : Nat} {m : SingleMask n} (he : m.isEmpty = true) :
    m = SingleMask.empty n := by
  dsimp only [SingleMask.isEmpty] at he
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at he
  rcases m with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  simp only [SingleMask.empty, SingleMask.mk.injEq, Fin.mk.injEq]
  exact he

/-- If `(maskAt c i).isEmpty = false`, then `i ∈ wideClauseIndices c`. -/
theorem mem_wideClauseIndices_of_maskAt_nonempty {n : Nat} {c : Clause (wideNumVars n)}
    {i : Fin n} (hne : (maskAt c i).isEmpty = false) : i ∈ wideClauseIndices c := by
  by_contra hnot
  have ht : (maskAt c i).isEmpty = true := by
    dsimp only [SingleMask.isEmpty]
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    have hzero : ∀ (f : Fin (2 ^ symBits n)),
        (∀ k : Fin (symBits n), Nat.testBit f.val k.val = false) → f.val = 0 := by
      intro f hf
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.zero_testBit]
      by_cases hj : j < symBits n
      · exact hf ⟨j, hj⟩
      · have hp : f.val < 2 ^ j :=
          Nat.lt_of_lt_of_le f.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj))
        exact Nat.testBit_lt_two_pow hp
    constructor
    · apply hzero
      intro k
      cases htb : Nat.testBit (maskAt c i).pos.val k.val
      · rfl
      · have hmem := (mem_maskAt_pos_iff c i k).mp htb
        exact absurd ((mem_wideClauseIndices_iff c i).mpr ⟨_, hmem, wideVarIdx_wideVar i k⟩) hnot
    · apply hzero
      intro k
      cases htb : Nat.testBit (maskAt c i).neg.val k.val
      · rfl
      · have hmem := (mem_maskAt_neg_iff c i k).mp htb
        exact absurd ((mem_wideClauseIndices_iff c i).mpr ⟨_, hmem, wideVarIdx_wideVar i k⟩) hnot
  rw [hne] at ht
  cases ht

/-- Splitting `(maskAt c i)` at literal `⟨wideVar i k, b⟩ ∈ c` yields
`SingleMask.singleton k b ∪ (maskAt c i).eraseLit k b = maskAt c i`. -/
theorem maskAt_split_singleton {n : Nat} {c : Clause (wideNumVars n)} (i : Fin n)
    (k : Fin (symBits n)) (b : Bool) (hmem : ⟨wideVar i k, b⟩ ∈ c) :
    (SingleMask.singleton k b).union ((maskAt c i).eraseLit k b) = maskAt c i := by
  apply SingleMask.ext_bits <;> intro j
  · dsimp only [SingleMask.union, SingleMask.singleton, SingleMask.eraseLit]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Nat.zero_testBit, Bool.false_or]
    · by_cases hjk : j = k
      · subst hjk
        have hpos : Nat.testBit (maskAt c i).pos.val j.val = true := (mem_maskAt_pos_iff c i j).mpr hmem
        simp [Nat.testBit_or, hpos]
      · have hne : k.val ≠ j.val := Fin.val_ne_of_ne (Ne.symm hjk)
        simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow]
        split_ifs <;> simp [Nat.testBit_xor, hne]
  · dsimp only [SingleMask.union, SingleMask.singleton, SingleMask.eraseLit]
    cases b
    · by_cases hjk : j = k
      · subst hjk
        have hneg : Nat.testBit (maskAt c i).neg.val j.val = true := (mem_maskAt_neg_iff c i j).mpr hmem
        simp [Nat.testBit_or, hneg]
      · have hne : k.val ≠ j.val := Fin.val_ne_of_ne (Ne.symm hjk)
        simp only [Nat.testBit_or]
        split_ifs <;> simp [Nat.testBit_xor, hne]
    · simp only [↓reduceIte, Nat.testBit_or, Nat.zero_testBit, Bool.false_or]

/-- Narrow extension clause `τ(c)` over `brNumVars n` corresponding to wide clause `c`. -/
def tauClause {n : Nat} (c : Clause (wideNumVars n)) : Clause (brNumVars n) :=
  (wideClauseIndices c).map fun i => ⟨brVar (.single i (maskAt c i)), true⟩

/-- Width of `tauClause c` is bounded by `wideClauseIndexWidth c`. -/
theorem clauseWidth_tauClause_le {n : Nat} (c : Clause (wideNumVars n)) :
    clauseWidth (tauClause c) ≤ wideClauseIndexWidth c := by
  calc clauseWidth (tauClause c) ≤ (tauClause c).length := length_dedupLits_le _
    _ = wideClauseIndexWidth c := by simp [tauClause, wideClauseIndexWidth]

/-- Empty wide clause translates to empty narrow clause (`tauClause [] = []`). -/
theorem tauClause_nil (n : Nat) : tauClause ([] : Clause (wideNumVars n)) = [] := rfl

private theorem list_length_filter_lt_of_mem {α : Type*} [DecidableEq α] {xs : List α} {x : α}
    (hx : x ∈ xs) : (xs.filter fun y => decide (y ≠ x)).length + 1 ≤ xs.length := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.filter_cons, List.mem_cons] at hx ⊢
      by_cases hyx : y = x
      · subst hyx
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        exact Nat.succ_le_succ (List.length_filter_le _ _)
      · have hx' : x ∈ ys := hx.elim (fun h => absurd h.symm hyx) id
        have ih' := ih hx'
        simp only [ne_eq, hyx, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
        dsimp only [ne_eq] at ih' ⊢
        omega

private theorem singleMask_union_empty_right {n : Nat} (m : SingleMask n) :
    m.union (SingleMask.empty n) = m := by
  apply SingleMask.ext_bits <;> intro k <;> simp [SingleMask.union, SingleMask.empty]

private theorem singleMask_nonempty_of_union_sub {n : Nat} {m g : SingleMask n}
    (hm : m.isEmpty = false) (hu : m.union g = g) : g.isEmpty = false := by
  cases hg : g.isEmpty with
  | false => rfl
  | true =>
      have h1 : g = SingleMask.empty n := singleMask_eq_empty_of_isEmpty hg
      rw [h1, singleMask_union_empty_right] at hu
      have h2 : m.isEmpty = true := by rw [hu]; simp [SingleMask.empty, SingleMask.isEmpty]
      rw [hm] at h2; cases h2

private theorem dagResBuilder_idx_lt {n : Nat} {cnf : CNF n} (b : DAGResBuilder cnf)
    {idx : Nat} {c : Clause n} (h : b.clauses[idx]? = some c) : idx < b.steps.length := by
  have hlt : idx < b.clauses.length := (List.getElem?_eq_some_iff.mp h).1
  simpa [DAGResBuilder.clauses] using hlt

private def pushAxStep {n : Nat} {cnf : CNF n} (b : DAGResBuilder cnf)
    (c : Clause n) (hc : c ∈ cnf) :
    { p : DAGResBuilder cnf × Nat //
      p.1.steps = b.steps ++ [.axiomClause c] ∧
      p.2 = b.steps.length ∧
      (∀ (i : Nat) (cl : Clause n), b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      p.1.clauses[p.2]? = some c } :=
  b.push (.axiomClause c) (by dsimp only [DAGResStep.isValid]; exact decide_eq_true hc)

private def pushWeakenStep {n : Nat} {cnf : CNF n} (b : DAGResBuilder cnf)
    (idx : Nat) (c₀ c : Clause n) (hidx : b.clauses[idx]? = some c₀)
    (hsub : ∀ l ∈ c₀, l ∈ c) :
    { p : DAGResBuilder cnf × Nat //
      p.1.steps = b.steps ++ [.weaken idx c] ∧
      p.2 = b.steps.length ∧
      (∀ (i : Nat) (cl : Clause n), b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      p.1.clauses[p.2]? = some c } :=
  b.push (.weaken idx c) (by
    dsimp only [DAGResStep.isValid]
    rw [hidx, List.all_eq_true]
    intro l hl; exact decide_eq_true (hsub l hl))

private def pushResolveStep {n : Nat} {cnf : CNF n} (b : DAGResBuilder cnf)
    (v : Fin n) (iL iR : Nat) (cL cR c : Clause n)
    (hL : b.clauses[iL]? = some cL) (hR : b.clauses[iR]? = some cR)
    (hpos : ⟨v, true⟩ ∈ cL) (hneg : ⟨v, false⟩ ∈ cR)
    (hsubL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c)
    (hsubR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c) :
    { p : DAGResBuilder cnf × Nat //
      p.1.steps = b.steps ++ [.resolve v iL iR c] ∧
      p.2 = b.steps.length ∧
      (∀ (i : Nat) (cl : Clause n), b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      p.1.clauses[p.2]? = some c } :=
  b.push (.resolve v iL iR c) (by
    dsimp only [DAGResStep.isValid]
    rw [hL, hR]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    exact ⟨⟨⟨hpos, hneg⟩, hsubL⟩, hsubR⟩)

/-- Membership lemma for `brEmptySingleClauses n ⊆ brCNF n`. -/
theorem mem_brCNF_emptySingle {n : Nat} (i : Fin n) :
    [⟨brVar (.single i (SingleMask.empty n)), false⟩] ∈ brCNF n := by
  dsimp only [brCNF, brEmptySingleClauses]
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨i, rfl⟩

/-- Membership lemma for `brBitNegClauses n ⊆ brCNF n`. -/
theorem mem_brCNF_bitNeg {n : Nat} (i : Fin n) (k : Fin (symBits n)) :
    [⟨brVar (.single i (SingleMask.singleton k true)), false⟩,
     ⟨brVar (.single i (SingleMask.singleton k false)), false⟩] ∈ brCNF n := by
  dsimp only [brCNF, brBitNegClauses]
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  refine Or.inl <| Or.inl <| Or.inr ⟨i, k, ?_⟩
  simp

/-- Membership lemma for `brSingleUnionClauses n ⊆ brCNF n` (left inclusion `¬y₁ ∨ y_{m₁ ∪ m₂}`). -/
theorem mem_brCNF_union_left {n : Nat} (i : Fin n) (m₁ m₂ : SingleMask n) :
    [⟨brVar (.single i m₁), false⟩, ⟨brVar (.single i (m₁.union m₂)), true⟩] ∈ brCNF n := by
  dsimp only [brCNF, brSingleUnionClauses]
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  refine Or.inl <| Or.inr ⟨i, m₁, mem_allSingleMasks m₁, m₂, mem_allSingleMasks m₂, ?_⟩
  simp

/-- Membership lemma for `brSingleUnionClauses n ⊆ brCNF n` (`¬y_{m₁ ∪ m₂} ∨ y₁ ∨ y₂`). -/
theorem mem_brCNF_union_split {n : Nat} (i : Fin n) (m₁ m₂ : SingleMask n) :
    [⟨brVar (.single i (m₁.union m₂)), false⟩,
     ⟨brVar (.single i m₁), true⟩, ⟨brVar (.single i m₂), true⟩] ∈ brCNF n := by
  dsimp only [brCNF, brSingleUnionClauses]
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  refine Or.inl <| Or.inr ⟨i, m₁, mem_allSingleMasks m₁, m₂, mem_allSingleMasks m₂, ?_⟩
  simp

/-- Membership lemma for `brAxiomRootClauses n ⊆ brCNF n`. -/
theorem mem_brCNF_axRoot {n : Nat} (idx : Fin (numWideAxioms n)) :
    [⟨brVar (.axSuffix idx ⟨0, by omega⟩), true⟩] ∈ brCNF n := by
  dsimp only [brCNF, brAxiomRootClauses]
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inl ⟨idx, rfl⟩

/-- Membership lemma for `brAxSplitClauses n ⊆ brCNF n` on empty remainder. -/
theorem mem_brCNF_axSplit_nil {n : Nat} (idx : Fin (numWideAxioms n)) (stage : Fin 4)
    (hrem : (wideAxAt n idx).parts.drop stage.val = []) :
    [⟨brVar (.axSuffix idx stage), false⟩] ∈ brCNF n := by
  dsimp only [brCNF, brAxSplitClauses]
  refine List.mem_append.mpr <| Or.inr <| List.mem_flatMap.mpr ⟨idx, List.mem_finRange _,
    List.mem_flatMap.mpr ⟨stage, List.mem_finRange _, ?_⟩⟩
  simp [hrem]

/-- Membership lemma for `brAxSplitClauses n ⊆ brCNF n` on singleton remainder. -/
theorem mem_brCNF_axSplit_single {n : Nat} (idx : Fin (numWideAxioms n)) (stage : Fin 4)
    (i : Fin n) (m : SingleMask n)
    (hrem : (wideAxAt n idx).parts.drop stage.val = [(i, m)]) :
    [⟨brVar (.axSuffix idx stage), false⟩, ⟨brVar (.single i m), true⟩] ∈ brCNF n := by
  dsimp only [brCNF, brAxSplitClauses]
  refine List.mem_append.mpr <| Or.inr <| List.mem_flatMap.mpr ⟨idx, List.mem_finRange _,
    List.mem_flatMap.mpr ⟨stage, List.mem_finRange _, ?_⟩⟩
  simp [hrem]

/-- Membership lemma for `brAxSplitClauses n ⊆ brCNF n` on multi-element remainder. -/
theorem mem_brCNF_axSplit_cons {n : Nat} (idx : Fin (numWideAxioms n)) (stage : Fin 4)
    (i : Fin n) (m : SingleMask n) (p₂ : Fin n × SingleMask n) (ps : List (Fin n × SingleMask n))
    (hnext : stage.val + 1 < 4)
    (hrem : (wideAxAt n idx).parts.drop stage.val = (i, m) :: p₂ :: ps) :
    [⟨brVar (.axSuffix idx stage), false⟩, ⟨brVar (.single i m), true⟩,
     ⟨brVar (.axSuffix idx ⟨stage.val + 1, hnext⟩), true⟩] ∈ brCNF n := by
  dsimp only [brCNF, brAxSplitClauses]
  refine List.mem_append.mpr <| Or.inr <| List.mem_flatMap.mpr ⟨idx, List.mem_finRange _,
    List.mem_flatMap.mpr ⟨stage, List.mem_finRange _, ?_⟩⟩
  simp [hrem, hnext]

/-- Derive `tauClause cOut` from an already-derived clause `cur` whose literals all belong to
`todo` or `tauClause cOut`, using at most `2 * todo.length + 1` steps. -/
def transformMaskList {n : Nat} (b : DAGResBuilder (brCNF n)) (cOut : Clause (wideNumVars n))
    (curIdx : Nat) (cur : Clause (brNumVars n)) (todo : List (Fin n × SingleMask n))
    (hcur : b.clauses[curIdx]? = some cur)
    (hmem : ∀ l ∈ cur, (∃ p ∈ todo, l = ⟨brVar (.single p.1 p.2), true⟩) ∨ l ∈ tauClause cOut)
    (hsub : ∀ p ∈ todo, p.2.isEmpty = true ∨ p.2.union (maskAt cOut p.1) = maskAt cOut p.1) :
    { p : DAGResBuilder (brCNF n) × Nat //
      p.1.steps.length ≤ b.steps.length + 2 * todo.length + 1 ∧
      (∀ (i : Nat) (cl : Clause (brNumVars n)), b.clauses[i]? = some cl →
        p.1.clauses[i]? = some cl) ∧
      p.1.clauses[p.2]? = some (tauClause cOut) ∧
      dagStepsWidth p.1.steps ≤
        max (dagStepsWidth b.steps) (max cur.length (max 2 (wideClauseIndexWidth cOut))) ∧
      (dagStepsDepths p.1.steps).getD p.2 0 ≤
        (dagStepsDepths b.steps).getD curIdx 0 + todo.length + 1 ∧
      (∀ j < b.steps.length,
        (dagStepsDepths p.1.steps).getD j 0 = (dagStepsDepths b.steps).getD j 0) } := by
  induction todo generalizing b curIdx cur with
  | nil =>
      have hnil : ∀ l ∈ cur, l ∈ tauClause cOut := by
        intro l hl
        rcases hmem l hl with ⟨p, hp, _⟩ | htau
        · cases hp
        · exact htau
      obtain ⟨⟨b', idx'⟩, hsteps, hidx', hmono', hget'⟩ :=
        pushWeakenStep b curIdx cur (tauClause cOut) hcur hnil
      have hw : dagStepsWidth b'.steps ≤
          max (dagStepsWidth b.steps) (max cur.length (max 2 (wideClauseIndexWidth cOut))) := by
        rw [hsteps, dagStepsWidth_snoc]
        dsimp only [DAGResStep.clause]
        have hcw := clauseWidth_tauClause_le cOut
        omega
      have hd : (dagStepsDepths b'.steps).getD idx' 0 ≤
          (dagStepsDepths b.steps).getD curIdx 0 + 0 + 1 := by
        dsimp only at hidx'
        rw [hsteps, hidx', dagStepsDepths_snoc_last]
        dsimp only [dagStepDepth]
        omega
      refine ⟨(b', idx'), ?_, hmono', hget', hw, hd, fun j hj => by
        rw [hsteps, dagStepsDepths_snoc_getD _ _ _ hj]⟩
      rw [hsteps, List.length_append, List.length_singleton]; omega
  | cons hd tl ih =>
      rcases hd with ⟨i, m⟩
      let tgtLit : Lit (brNumVars n) := ⟨brVar (.single i m), true⟩
      by_cases hlit : tgtLit ∈ cur
      · cases hem : m.isEmpty
        · -- Non-empty mask: replace `tgtLit` by `y_{i, maskAt cOut i}` if distinct.
          let mGoal := maskAt cOut i
          have hsub_hd : m.union mGoal = mGoal := by
            rcases hsub (i, m) List.mem_cons_self with he | hu
            · rw [hem] at he; cases he
            · exact hu
          have hmGoal_ne : mGoal.isEmpty = false :=
            singleMask_nonempty_of_union_sub hem hsub_hd
          have hi_in : i ∈ wideClauseIndices cOut :=
            mem_wideClauseIndices_of_maskAt_nonempty hmGoal_ne
          let litGoal : Lit (brNumVars n) := ⟨brVar (.single i mGoal), true⟩
          have hlitGoal : litGoal ∈ tauClause cOut :=
            List.mem_map.mpr ⟨i, hi_in, rfl⟩
          by_cases heqm : m = mGoal
          · have hmem' : ∀ l ∈ cur,
                (∃ p ∈ tl, l = ⟨brVar (.single p.1 p.2), true⟩) ∨ l ∈ tauClause cOut := by
              intro l hl
              rcases hmem l hl with ⟨p, hp, rfl⟩ | htau
              · rcases List.mem_cons.mp hp with rfl | htl
                · right; simpa [litGoal, heqm] using hlitGoal
                · exact Or.inl ⟨p, htl, rfl⟩
              · exact Or.inr htau
            obtain ⟨⟨b', out⟩, hlen, hmono, hget, hw, hd, hk⟩ :=
              ih b curIdx cur hcur hmem' (fun p hp => hsub p (List.mem_cons_of_mem _ hp))
            exact ⟨(b', out), by simp only [List.length_cons] at hlen ⊢; omega,
              hmono, hget, hw, by simp only [List.length_cons] at hd ⊢; omega, hk⟩
          · let ax : Clause (brNumVars n) := [⟨brVar (.single i m), false⟩, litGoal]
            have hax : ax ∈ brCNF n := by
              have h := mem_brCNF_union_left i m mGoal
              rwa [hsub_hd] at h
            obtain ⟨⟨b₁, axIdx⟩, hb₁_steps, haxIdx, hmono₁, haxGet⟩ := pushAxStep b ax hax
            have hcur₁ : b₁.clauses[curIdx]? = some cur := hmono₁ curIdx cur hcur
            let cur' := litGoal :: cur.filter fun l => decide (l ≠ tgtLit)
            have hcur'_len : cur'.length ≤ cur.length := by
              have hlt := list_length_filter_lt_of_mem hlit
              simpa [cur'] using hlt
            have hsubL : ∀ l ∈ cur, l = tgtLit ∨ l ∈ cur' := by
              intro l hl
              by_cases hlEq : l = tgtLit
              · exact Or.inl hlEq
              · right; exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hl, decide_eq_true hlEq⟩)
            have hsubR : ∀ l ∈ ax, l = ⟨brVar (.single i m), false⟩ ∨ l ∈ cur' := by
              intro l hl
              rcases List.mem_cons.mp hl with rfl | hl'
              · exact Or.inl rfl
              · right; rw [List.mem_singleton.mp hl']; exact List.mem_cons_self
            obtain ⟨⟨b₂, curIdx'⟩, hb₂_steps, hcurIdx', hmono₂, hcurGet'⟩ :=
              pushResolveStep b₁ (brVar (.single i m)) curIdx axIdx cur ax cur'
                hcur₁ haxGet hlit List.mem_cons_self hsubL hsubR
            have hmem' : ∀ l ∈ cur',
                (∃ p ∈ tl, l = ⟨brVar (.single p.1 p.2), true⟩) ∨ l ∈ tauClause cOut := by
              intro l hl
              rcases List.mem_cons.mp hl with rfl | hfilt
              · exact Or.inr hlitGoal
              · obtain ⟨hl_cur, hl_ne⟩ := List.mem_filter.mp hfilt
                have hne : l ≠ tgtLit := of_decide_eq_true hl_ne
                rcases hmem l hl_cur with ⟨p, hp, rfl⟩ | htau
                · rcases List.mem_cons.mp hp with rfl | htl
                  · exact absurd rfl hne
                  · exact Or.inl ⟨p, htl, rfl⟩
                · exact Or.inr htau
            obtain ⟨⟨b₃, out⟩, hlen₃, hmono₃, hget₃, hw₃, hd₃, hk₃⟩ :=
              ih b₂ curIdx' cur' hcurGet' hmem' (fun p hp => hsub p (List.mem_cons_of_mem _ hp))
            dsimp only at haxIdx hcurIdx'
            have hcur_lt : curIdx < b.steps.length := dagResBuilder_idx_lt b hcur
            have hb₁_len : b₁.steps.length = b.steps.length + 1 := by
              rw [hb₁_steps, List.length_append, List.length_singleton]
            have hb₂_len : b₂.steps.length = b₁.steps.length + 1 := by
              rw [hb₂_steps, List.length_append, List.length_singleton]
            have hd₁_cur : (dagStepsDepths b₁.steps).getD curIdx 0 = (dagStepsDepths b.steps).getD curIdx 0 := by
              rw [hb₁_steps, dagStepsDepths_snoc_getD _ _ _ hcur_lt]
            have hd₁_ax : (dagStepsDepths b₁.steps).getD axIdx 0 = 0 := by
              rw [hb₁_steps, haxIdx, dagStepsDepths_snoc_last]; rfl
            have hd₂ : (dagStepsDepths b₂.steps).getD curIdx' 0 ≤
                (dagStepsDepths b.steps).getD curIdx 0 + 1 := by
              rw [hb₂_steps, hcurIdx', dagStepsDepths_snoc_last]
              dsimp only [dagStepDepth]
              rw [hd₁_cur, hd₁_ax]; omega
            have hw₁ : dagStepsWidth b₁.steps ≤ max (dagStepsWidth b.steps) 2 := by
              rw [hb₁_steps, dagStepsWidth_snoc]
              dsimp only [DAGResStep.clause]
              have haxw : clauseWidth ax ≤ 2 := Nat.le_trans (length_dedupLits_le ax) (by simp [ax])
              omega
            have hw₂ : dagStepsWidth b₂.steps ≤
                max (dagStepsWidth b.steps) (max cur.length (max 2 (wideClauseIndexWidth cOut))) := by
              rw [hb₂_steps, dagStepsWidth_snoc]
              dsimp only [DAGResStep.clause]
              have hcw' : clauseWidth cur' ≤ cur'.length := length_dedupLits_le cur'
              omega
            refine ⟨(b₃, out), ?_, fun i cl hcl => hmono₃ i cl (hmono₂ i cl (hmono₁ i cl hcl)),
              hget₃, ?_, ?_, ?_⟩
            · simp only [List.length_cons] at *; omega
            · omega
            · simp only [List.length_cons] at *; omega
            · intro j hj
              rw [hk₃ j (by omega), hb₂_steps, dagStepsDepths_snoc_getD _ _ _ (by omega),
                hb₁_steps, dagStepsDepths_snoc_getD _ _ _ hj]
        · -- Empty mask `m`: cancel `tgtLit` against `[¬y_{i, ∅}] ∈ brCNF n`.
          let ax : Clause (brNumVars n) := [⟨brVar (.single i m), false⟩]
          have heq_m : m = SingleMask.empty n := singleMask_eq_empty_of_isEmpty hem
          have hax : ax ∈ brCNF n := by
            simpa [ax, heq_m] using mem_brCNF_emptySingle i
          obtain ⟨⟨b₁, axIdx⟩, hb₁_steps, haxIdx, hmono₁, haxGet⟩ := pushAxStep b ax hax
          have hcur₁ : b₁.clauses[curIdx]? = some cur := hmono₁ curIdx cur hcur
          let cur' := cur.filter fun l => decide (l ≠ tgtLit)
          have hcur'_len : cur'.length ≤ cur.length := List.length_filter_le _ _
          have hsubL : ∀ l ∈ cur, l = tgtLit ∨ l ∈ cur' := by
            intro l hl
            by_cases hlEq : l = tgtLit
            · exact Or.inl hlEq
            · right; exact List.mem_filter.mpr ⟨hl, decide_eq_true hlEq⟩
          have hsubR : ∀ l ∈ ax, l = ⟨brVar (.single i m), false⟩ ∨ l ∈ cur' := by
            intro l hl; exact Or.inl (List.mem_singleton.mp hl)
          obtain ⟨⟨b₂, curIdx'⟩, hb₂_steps, hcurIdx', hmono₂, hcurGet'⟩ :=
            pushResolveStep b₁ (brVar (.single i m)) curIdx axIdx cur ax cur'
              hcur₁ haxGet hlit List.mem_cons_self hsubL hsubR
          have hmem' : ∀ l ∈ cur',
              (∃ p ∈ tl, l = ⟨brVar (.single p.1 p.2), true⟩) ∨ l ∈ tauClause cOut := by
            intro l hl
            obtain ⟨hl_cur, hl_ne⟩ := List.mem_filter.mp hl
            have hne : l ≠ tgtLit := of_decide_eq_true hl_ne
            rcases hmem l hl_cur with ⟨p, hp, rfl⟩ | htau
            · rcases List.mem_cons.mp hp with rfl | htl
              · exact absurd rfl hne
              · exact Or.inl ⟨p, htl, rfl⟩
            · exact Or.inr htau
          obtain ⟨⟨b₃, out⟩, hlen₃, hmono₃, hget₃, hw₃, hd₃, hk₃⟩ :=
            ih b₂ curIdx' cur' hcurGet' hmem' (fun p hp => hsub p (List.mem_cons_of_mem _ hp))
          dsimp only at haxIdx hcurIdx'
          have hcur_lt : curIdx < b.steps.length := dagResBuilder_idx_lt b hcur
          have hb₁_len : b₁.steps.length = b.steps.length + 1 := by
            rw [hb₁_steps, List.length_append, List.length_singleton]
          have hb₂_len : b₂.steps.length = b₁.steps.length + 1 := by
            rw [hb₂_steps, List.length_append, List.length_singleton]
          have hd₁_cur : (dagStepsDepths b₁.steps).getD curIdx 0 = (dagStepsDepths b.steps).getD curIdx 0 := by
            rw [hb₁_steps, dagStepsDepths_snoc_getD _ _ _ hcur_lt]
          have hd₁_ax : (dagStepsDepths b₁.steps).getD axIdx 0 = 0 := by
            rw [hb₁_steps, haxIdx, dagStepsDepths_snoc_last]; rfl
          have hd₂ : (dagStepsDepths b₂.steps).getD curIdx' 0 ≤
              (dagStepsDepths b.steps).getD curIdx 0 + 1 := by
            rw [hb₂_steps, hcurIdx', dagStepsDepths_snoc_last]
            dsimp only [dagStepDepth]
            rw [hd₁_cur, hd₁_ax]; omega
          have hw₁ : dagStepsWidth b₁.steps ≤ max (dagStepsWidth b.steps) 2 := by
            rw [hb₁_steps, dagStepsWidth_snoc]
            dsimp only [DAGResStep.clause]
            have haxw : clauseWidth ax ≤ 2 := Nat.le_trans (length_dedupLits_le ax) (by simp [ax])
            omega
          have hw₂ : dagStepsWidth b₂.steps ≤
              max (dagStepsWidth b.steps) (max cur.length (max 2 (wideClauseIndexWidth cOut))) := by
            rw [hb₂_steps, dagStepsWidth_snoc]
            dsimp only [DAGResStep.clause]
            have hcw' : clauseWidth cur' ≤ cur'.length := length_dedupLits_le cur'
            omega
          refine ⟨(b₃, out), ?_, fun i cl hcl => hmono₃ i cl (hmono₂ i cl (hmono₁ i cl hcl)),
            hget₃, ?_, ?_, ?_⟩
          · simp only [List.length_cons] at *; omega
          · omega
          · simp only [List.length_cons] at *; omega
          · intro j hj
            rw [hk₃ j (by omega), hb₂_steps, dagStepsDepths_snoc_getD _ _ _ (by omega),
              hb₁_steps, dagStepsDepths_snoc_getD _ _ _ hj]
      · -- `tgtLit` does not occur in `cur`: skip directly.
        have hmem' : ∀ l ∈ cur,
            (∃ p ∈ tl, l = ⟨brVar (.single p.1 p.2), true⟩) ∨ l ∈ tauClause cOut := by
          intro l hl
          rcases hmem l hl with ⟨p, hp, rfl⟩ | htau
          · rcases List.mem_cons.mp hp with rfl | htl
            · exact absurd hl hlit
            · exact Or.inl ⟨p, htl, rfl⟩
          · exact Or.inr htau
        obtain ⟨⟨b', out⟩, hlen, hmono, hget, hw, hd, hk⟩ :=
          ih b curIdx cur hcur hmem' (fun p hp => hsub p (List.mem_cons_of_mem _ hp))
        exact ⟨(b', out), by simp only [List.length_cons] at hlen ⊢; omega,
          hmono, hget, hw, by simp only [List.length_cons] at hd ⊢; omega, hk⟩

/-- Characterization of clauses in `wideBrCNF n` via `wideAxAt`. -/
theorem mem_wideBrCNF_iff {n : Nat} {c : Clause (wideNumVars n)} :
    c ∈ wideBrCNF n ↔ ∃ idx : Fin (numWideAxioms n), (wideAxAt n idx).toClause = c := by
  dsimp only [wideBrCNF, wideAxAt]
  rw [List.mem_map]
  constructor
  · rintro ⟨ax, hax, rfl⟩
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hax
    have hk' : k < numWideAxioms n := hk
    exact ⟨⟨k, hk'⟩, by
      have h : (wideAxioms n).get ⟨k, hk⟩ = ax := by simpa [List.get_eq_getElem] using hget
      exact congrArg WideAxiom.toClause h⟩
  · rintro ⟨idx, rfl⟩
    exact ⟨(wideAxioms n).get idx, List.get_mem _ _, rfl⟩

/-- Every `(i, m)` in `(ax : WideAxiom n).parts` satisfies `m ⊆ maskAt ax.toClause i`. -/
theorem wideAxiom_part_union_maskAt {n : Nat} (ax : WideAxiom n) {p : Fin n × SingleMask n}
    (hp : p ∈ ax.parts) :
    p.2.isEmpty = true ∨ p.2.union (maskAt ax.toClause p.1) = maskAt ax.toClause p.1 := by
  right
  apply SingleMask.ext_bits
  · intro k
    dsimp only [SingleMask.union]
    rw [Nat.testBit_or, Bool.eq_iff_iff, Bool.or_eq_true, mem_maskAt_pos_iff]
    refine ⟨fun h => h.elim (fun hm => ?_) id, Or.inr⟩
    dsimp only [WideAxiom.toClause]
    exact List.mem_flatMap.mpr ⟨p, hp, (mem_singleMask_toClause_iff p.1 p.2 _).mpr ⟨k, rfl, hm⟩⟩
  · intro k
    dsimp only [SingleMask.union]
    rw [Nat.testBit_or, Bool.eq_iff_iff, Bool.or_eq_true, mem_maskAt_neg_iff]
    refine ⟨fun h => h.elim (fun hm => ?_) id, Or.inr⟩
    dsimp only [WideAxiom.toClause]
    exact List.mem_flatMap.mpr ⟨p, hp, (mem_singleMask_toClause_iff p.1 p.2 _).mpr ⟨k, rfl, hm⟩⟩

private def deriveAxFromStage {n : Nat} (b : DAGResBuilder (brCNF n))
    (idx : Fin (numWideAxioms n)) (stage : Nat) (hstage : stage < 4)
    (acc : List (Fin n × SingleMask n)) (curIdx : Nat)
    (haccSub : ∀ p ∈ acc, p ∈ (wideAxAt n idx).parts)
    (haccLen : acc.length ≤ stage)
    (hcur : b.clauses[curIdx]? = some
      (⟨brVar (.axSuffix idx ⟨stage, hstage⟩), true⟩ ::
        acc.map fun p => ⟨brVar (.single p.1 p.2), true⟩)) :
    { p : DAGResBuilder (brCNF n) × Nat //
      p.1.steps.length ≤ b.steps.length + 2 * (4 - stage) + 2 * 4 + 1 ∧
      (∀ (i : Nat) (cl : Clause (brNumVars n)), b.clauses[i]? = some cl →
        p.1.clauses[i]? = some cl) ∧
      p.1.clauses[p.2]? = some (tauClause (wideAxAt n idx).toClause) ∧
      dagStepsWidth p.1.steps ≤
        max (dagStepsWidth b.steps) (max 5 (wideClauseIndexWidth (wideAxAt n idx).toClause)) ∧
      (dagStepsDepths p.1.steps).getD p.2 0 ≤
        (dagStepsDepths b.steps).getD curIdx 0 + (4 - stage) + 4 + 1 ∧
      (∀ j < b.steps.length,
        (dagStepsDepths p.1.steps).getD j 0 = (dagStepsDepths b.steps).getD j 0) } := by
  let st : Fin 4 := ⟨stage, hstage⟩
  let yCur : Fin (brNumVars n) := brVar (.axSuffix idx st)
  let cur : Clause (brNumVars n) := ⟨yCur, true⟩ :: acc.map fun p => ⟨brVar (.single p.1 p.2), true⟩
  have hcur_mem : b.clauses[curIdx]? = some cur := hcur
  match hrem : (wideAxAt n idx).parts.drop stage with
  | [] =>
      let clAx : Clause (brNumVars n) := [⟨yCur, false⟩]
      have hclAx : clAx ∈ brCNF n := mem_brCNF_axSplit_nil idx st hrem
      obtain ⟨⟨b₁, axIdx⟩, hb₁_steps, haxIdx, hmono₁, haxGet⟩ := pushAxStep b clAx hclAx
      have hcur₁ : b₁.clauses[curIdx]? = some cur := hmono₁ curIdx cur hcur_mem
      let cur' : Clause (brNumVars n) := acc.map fun p => ⟨brVar (.single p.1 p.2), true⟩
      have hsubL : ∀ l ∈ cur, l = ⟨yCur, true⟩ ∨ l ∈ cur' := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr hrest
      have hsubR : ∀ l ∈ clAx, l = ⟨yCur, false⟩ ∨ l ∈ cur' := by
        intro l hl; exact Or.inl (List.mem_singleton.mp hl)
      obtain ⟨⟨b₂, curIdx'⟩, hb₂_steps, hcurIdx', hmono₂, hcurGet'⟩ :=
        pushResolveStep b₁ yCur curIdx axIdx cur clAx cur'
          hcur₁ haxGet List.mem_cons_self List.mem_cons_self hsubL hsubR
      obtain ⟨⟨b₃, out⟩, hlen₃, hmono₃, hget₃, hw₃, hd₃, hk₃⟩ :=
        transformMaskList b₂ (wideAxAt n idx).toClause curIdx' cur' acc hcurGet'
          (fun l hl => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
            exact Or.inl ⟨p, hp, rfl⟩)
          (fun p hp => wideAxiom_part_union_maskAt (wideAxAt n idx) (haccSub p hp))
      dsimp only at haxIdx hcurIdx' hlen₃ hw₃ hd₃ hk₃
      have hcur_lt : curIdx < b.steps.length := dagResBuilder_idx_lt b hcur_mem
      have hb₁_len : b₁.steps.length = b.steps.length + 1 := by
        rw [hb₁_steps, List.length_append, List.length_singleton]
      have hb₂_len : b₂.steps.length = b₁.steps.length + 1 := by
        rw [hb₂_steps, List.length_append, List.length_singleton]
      have hd₁_cur : (dagStepsDepths b₁.steps).getD curIdx 0 = (dagStepsDepths b.steps).getD curIdx 0 := by
        rw [hb₁_steps, dagStepsDepths_snoc_getD _ _ _ hcur_lt]
      have hd₁_ax : (dagStepsDepths b₁.steps).getD axIdx 0 = 0 := by
        rw [hb₁_steps, haxIdx, dagStepsDepths_snoc_last]; rfl
      have hd₂ : (dagStepsDepths b₂.steps).getD curIdx' 0 ≤
          (dagStepsDepths b.steps).getD curIdx 0 + 1 := by
        rw [hb₂_steps, hcurIdx', dagStepsDepths_snoc_last]
        dsimp only [dagStepDepth]
        rw [hd₁_cur, hd₁_ax]; omega
      have hcur'_len : cur'.length ≤ 4 := by
        simp only [cur', List.length_map]; omega
      have hw₁ : dagStepsWidth b₁.steps ≤ max (dagStepsWidth b.steps) 5 := by
        rw [hb₁_steps, dagStepsWidth_snoc]
        dsimp only [DAGResStep.clause]
        have haxw : clauseWidth clAx ≤ 1 := Nat.le_trans (length_dedupLits_le clAx) (by simp [clAx])
        omega
      have hw₂ : dagStepsWidth b₂.steps ≤
          max (dagStepsWidth b.steps) (max 5 (wideClauseIndexWidth (wideAxAt n idx).toClause)) := by
        rw [hb₂_steps, dagStepsWidth_snoc]
        dsimp only [DAGResStep.clause]
        have hcw' : clauseWidth cur' ≤ cur'.length := length_dedupLits_le cur'
        omega
      have hlen_fin : b₃.steps.length ≤ b.steps.length + 2 * (4 - stage) + 2 * 4 + 1 := by omega
      have hw_fin : dagStepsWidth b₃.steps ≤
          max (dagStepsWidth b.steps) (max 5 (wideClauseIndexWidth (wideAxAt n idx).toClause)) := by omega
      have hd_fin : (dagStepsDepths b₃.steps).getD out 0 ≤
          (dagStepsDepths b.steps).getD curIdx 0 + (4 - stage) + 4 + 1 := by omega
      exact ⟨(b₃, out), hlen_fin, fun i cl hcl => hmono₃ i cl (hmono₂ i cl (hmono₁ i cl hcl)),
        hget₃, hw_fin, hd_fin, fun j hj => by
          rw [hk₃ j (by omega), hb₂_steps, dagStepsDepths_snoc_getD _ _ _ (by omega),
            hb₁_steps, dagStepsDepths_snoc_getD _ _ _ hj]⟩
  | [(i, m)] =>
      let yS : Fin (brNumVars n) := brVar (.single i m)
      let clAx : Clause (brNumVars n) := [⟨yCur, false⟩, ⟨yS, true⟩]
      have hclAx : clAx ∈ brCNF n := mem_brCNF_axSplit_single idx st i m hrem
      obtain ⟨⟨b₁, axIdx⟩, hb₁_steps, haxIdx, hmono₁, haxGet⟩ := pushAxStep b clAx hclAx
      have hcur₁ : b₁.clauses[curIdx]? = some cur := hmono₁ curIdx cur hcur_mem
      let acc' := (i, m) :: acc
      let cur' : Clause (brNumVars n) := acc'.map fun p => ⟨brVar (.single p.1 p.2), true⟩
      have hsubL : ∀ l ∈ cur, l = ⟨yCur, true⟩ ∨ l ∈ cur' := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hrest
        · exact Or.inl rfl
        · right; exact List.mem_cons_of_mem _ hrest
      have hsubR : ∀ l ∈ clAx, l = ⟨yCur, false⟩ ∨ l ∈ cur' := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hrest
        · exact Or.inl rfl
        · right; rw [List.mem_singleton.mp hrest]; exact List.mem_cons_self
      obtain ⟨⟨b₂, curIdx'⟩, hb₂_steps, hcurIdx', hmono₂, hcurGet'⟩ :=
        pushResolveStep b₁ yCur curIdx axIdx cur clAx cur'
          hcur₁ haxGet List.mem_cons_self List.mem_cons_self hsubL hsubR
      have him_in : (i, m) ∈ (wideAxAt n idx).parts := by
        have hmem_drop : (i, m) ∈ (wideAxAt n idx).parts.drop stage := by rw [hrem]; simp
        exact List.mem_of_mem_drop hmem_drop
      obtain ⟨⟨b₃, out⟩, hlen₃, hmono₃, hget₃, hw₃, hd₃, hk₃⟩ :=
        transformMaskList b₂ (wideAxAt n idx).toClause curIdx' cur' acc' hcurGet'
          (fun l hl => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
            exact Or.inl ⟨p, hp, rfl⟩)
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hacc
            · exact wideAxiom_part_union_maskAt (wideAxAt n idx) him_in
            · exact wideAxiom_part_union_maskAt (wideAxAt n idx) (haccSub p hacc))
      dsimp only at haxIdx hcurIdx' hlen₃ hw₃ hd₃ hk₃
      have hcur_lt : curIdx < b.steps.length := dagResBuilder_idx_lt b hcur_mem
      have hb₁_len : b₁.steps.length = b.steps.length + 1 := by
        rw [hb₁_steps, List.length_append, List.length_singleton]
      have hb₂_len : b₂.steps.length = b₁.steps.length + 1 := by
        rw [hb₂_steps, List.length_append, List.length_singleton]
      have hd₁_cur : (dagStepsDepths b₁.steps).getD curIdx 0 = (dagStepsDepths b.steps).getD curIdx 0 := by
        rw [hb₁_steps, dagStepsDepths_snoc_getD _ _ _ hcur_lt]
      have hd₁_ax : (dagStepsDepths b₁.steps).getD axIdx 0 = 0 := by
        rw [hb₁_steps, haxIdx, dagStepsDepths_snoc_last]; rfl
      have hd₂ : (dagStepsDepths b₂.steps).getD curIdx' 0 ≤
          (dagStepsDepths b.steps).getD curIdx 0 + 1 := by
        rw [hb₂_steps, hcurIdx', dagStepsDepths_snoc_last]
        dsimp only [dagStepDepth]
        rw [hd₁_cur, hd₁_ax]; omega
      have hcur'_len : cur'.length ≤ 4 := by
        simp only [cur', acc', List.length_map, List.length_cons]; omega
      have hw₁ : dagStepsWidth b₁.steps ≤ max (dagStepsWidth b.steps) 5 := by
        rw [hb₁_steps, dagStepsWidth_snoc]
        dsimp only [DAGResStep.clause]
        have haxw : clauseWidth clAx ≤ 2 := Nat.le_trans (length_dedupLits_le clAx) (by simp [clAx])
        omega
      have hw₂ : dagStepsWidth b₂.steps ≤
          max (dagStepsWidth b.steps) (max 5 (wideClauseIndexWidth (wideAxAt n idx).toClause)) := by
        rw [hb₂_steps, dagStepsWidth_snoc]
        dsimp only [DAGResStep.clause]
        have hcw' : clauseWidth cur' ≤ cur'.length := length_dedupLits_le cur'
        omega
      have hlen_fin : b₃.steps.length ≤ b.steps.length + 2 * (4 - stage) + 2 * 4 + 1 := by
        simp only [acc', List.length_cons] at hlen₃; omega
      have hw_fin : dagStepsWidth b₃.steps ≤
          max (dagStepsWidth b.steps) (max 5 (wideClauseIndexWidth (wideAxAt n idx).toClause)) := by omega
      have hd_fin : (dagStepsDepths b₃.steps).getD out 0 ≤
          (dagStepsDepths b.steps).getD curIdx 0 + (4 - stage) + 4 + 1 := by
        simp only [acc', List.length_cons] at hd₃; omega
      exact ⟨(b₃, out), hlen_fin,
        fun i cl hcl => hmono₃ i cl (hmono₂ i cl (hmono₁ i cl hcl)),
        hget₃, hw_fin, hd_fin, fun j hj => by
          rw [hk₃ j (by omega), hb₂_steps, dagStepsDepths_snoc_getD _ _ _ (by omega),
            hb₁_steps, dagStepsDepths_snoc_getD _ _ _ hj]⟩
  | (i, m) :: p₂ :: ps =>
      have hnext : stage + 1 < 4 := by
        have hlen_drop : ((wideAxAt n idx).parts.drop stage).length =
            (wideAxAt n idx).parts.length - stage := List.length_drop
        have hge : 2 ≤ ((wideAxAt n idx).parts.drop stage).length := by rw [hrem]; simp
        have hle4 := (wideAxAt n idx).len_le
        omega
      let yS : Fin (brNumVars n) := brVar (.single i m)
      let yN : Fin (brNumVars n) := brVar (.axSuffix idx ⟨stage + 1, hnext⟩)
      let clAx : Clause (brNumVars n) := [⟨yCur, false⟩, ⟨yS, true⟩, ⟨yN, true⟩]
      have hclAx : clAx ∈ brCNF n := mem_brCNF_axSplit_cons idx st i m p₂ ps hnext hrem
      obtain ⟨⟨b₁, axIdx⟩, hb₁_steps, haxIdx, hmono₁, haxGet⟩ := pushAxStep b clAx hclAx
      have hcur₁ : b₁.clauses[curIdx]? = some cur := hmono₁ curIdx cur hcur_mem
      let acc' := (i, m) :: acc
      let cur' : Clause (brNumVars n) :=
        ⟨yN, true⟩ :: acc'.map fun p => ⟨brVar (.single p.1 p.2), true⟩
      have hsubL : ∀ l ∈ cur, l = ⟨yCur, true⟩ ∨ l ∈ cur' := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hrest
        · exact Or.inl rfl
        · right; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)
      have hsubR : ∀ l ∈ clAx, l = ⟨yCur, false⟩ ∨ l ∈ cur' := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hrest
        · exact Or.inl rfl
        · rcases List.mem_cons.mp hrest with rfl | hrest2
          · right; exact List.mem_cons_of_mem _ List.mem_cons_self
          · right; rw [List.mem_singleton.mp hrest2]; exact List.mem_cons_self
      obtain ⟨⟨b₂, curIdx'⟩, hb₂_steps, hcurIdx', hmono₂, hcurGet'⟩ :=
        pushResolveStep b₁ yCur curIdx axIdx cur clAx cur'
          hcur₁ haxGet List.mem_cons_self List.mem_cons_self hsubL hsubR
      have him_in : (i, m) ∈ (wideAxAt n idx).parts := by
        have hmem_drop : (i, m) ∈ (wideAxAt n idx).parts.drop stage := by rw [hrem]; simp
        exact List.mem_of_mem_drop hmem_drop
      obtain ⟨⟨b₃, out⟩, hlen₃, hmono₃, hget₃, hw₃, hd₃, hk₃⟩ :=
        deriveAxFromStage b₂ idx (stage + 1) hnext acc' curIdx'
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hacc
            · exact him_in
            · exact haccSub p hacc)
          (by simp only [acc', List.length_cons]; omega)
          hcurGet'
      dsimp only at haxIdx hcurIdx' hlen₃ hw₃ hd₃ hk₃
      have hcur_lt : curIdx < b.steps.length := dagResBuilder_idx_lt b hcur_mem
      have hb₁_len : b₁.steps.length = b.steps.length + 1 := by
        rw [hb₁_steps, List.length_append, List.length_singleton]
      have hb₂_len : b₂.steps.length = b₁.steps.length + 1 := by
        rw [hb₂_steps, List.length_append, List.length_singleton]
      have hd₁_cur : (dagStepsDepths b₁.steps).getD curIdx 0 = (dagStepsDepths b.steps).getD curIdx 0 := by
        rw [hb₁_steps, dagStepsDepths_snoc_getD _ _ _ hcur_lt]
      have hd₁_ax : (dagStepsDepths b₁.steps).getD axIdx 0 = 0 := by
        rw [hb₁_steps, haxIdx, dagStepsDepths_snoc_last]; rfl
      have hd₂ : (dagStepsDepths b₂.steps).getD curIdx' 0 ≤
          (dagStepsDepths b.steps).getD curIdx 0 + 1 := by
        rw [hb₂_steps, hcurIdx', dagStepsDepths_snoc_last]
        dsimp only [dagStepDepth]
        rw [hd₁_cur, hd₁_ax]; omega
      have hcur'_len : cur'.length ≤ 5 := by
        simp only [cur', acc', List.length_cons, List.length_map]; omega
      have hw₁ : dagStepsWidth b₁.steps ≤ max (dagStepsWidth b.steps) 5 := by
        rw [hb₁_steps, dagStepsWidth_snoc]
        dsimp only [DAGResStep.clause]
        have haxw : clauseWidth clAx ≤ 3 := Nat.le_trans (length_dedupLits_le clAx) (by simp [clAx])
        omega
      have hw₂ : dagStepsWidth b₂.steps ≤
          max (dagStepsWidth b.steps) (max 5 (wideClauseIndexWidth (wideAxAt n idx).toClause)) := by
        rw [hb₂_steps, dagStepsWidth_snoc]
        dsimp only [DAGResStep.clause]
        have hcw' : clauseWidth cur' ≤ cur'.length := length_dedupLits_le cur'
        omega
      have hlen_fin : b₃.steps.length ≤ b.steps.length + 2 * (4 - stage) + 2 * 4 + 1 := by omega
      have hw_fin : dagStepsWidth b₃.steps ≤
          max (dagStepsWidth b.steps) (max 5 (wideClauseIndexWidth (wideAxAt n idx).toClause)) := by omega
      have hd_fin : (dagStepsDepths b₃.steps).getD out 0 ≤
          (dagStepsDepths b.steps).getD curIdx 0 + (4 - stage) + 4 + 1 := by omega
      exact ⟨(b₃, out), hlen_fin, fun i cl hcl => hmono₃ i cl (hmono₂ i cl (hmono₁ i cl hcl)),
        hget₃, hw_fin, hd_fin, fun j hj => by
          rw [hk₃ j (by omega), hb₂_steps, dagStepsDepths_snoc_getD _ _ _ (by omega),
            hb₁_steps, dagStepsDepths_snoc_getD _ _ _ hj]⟩
termination_by 4 - stage

/-- Derive `tauClause (wideAxAt n idx).toClause` inside `brCNF n` in `≤ 18` steps and width `≤ 5`. -/
def deriveAxiomTau {n : Nat} (b : DAGResBuilder (brCNF n))
    (idx : Fin (numWideAxioms n)) :
    { p : DAGResBuilder (brCNF n) × Nat //
      p.1.steps.length ≤ b.steps.length + 18 ∧
      (∀ (i : Nat) (cl : Clause (brNumVars n)), b.clauses[i]? = some cl →
        p.1.clauses[i]? = some cl) ∧
      p.1.clauses[p.2]? = some (tauClause (wideAxAt n idx).toClause) ∧
      dagStepsWidth p.1.steps ≤
        max (dagStepsWidth b.steps) (max 5 (wideClauseIndexWidth (wideAxAt n idx).toClause)) ∧
      (dagStepsDepths p.1.steps).getD p.2 0 ≤ 9 ∧
      (∀ j < b.steps.length,
        (dagStepsDepths p.1.steps).getD j 0 = (dagStepsDepths b.steps).getD j 0) } := by
  let clRoot : Clause (brNumVars n) := [⟨brVar (.axSuffix idx ⟨0, by omega⟩), true⟩]
  obtain ⟨⟨b₁, rootIdx⟩, hb₁_steps, hrootIdx, hmono₁, hrootGet⟩ :=
    pushAxStep b clRoot (mem_brCNF_axRoot idx)
  obtain ⟨⟨b₂, out⟩, hlen₂, hmono₂, hget₂, hw₂, hd₂, hk₂⟩ :=
    deriveAxFromStage b₁ idx 0 (by omega) [] rootIdx (fun _ h => by cases h) (by simp) hrootGet
  dsimp only at hrootIdx
  have hb₁_len : b₁.steps.length = b.steps.length + 1 := by
    rw [hb₁_steps, List.length_append, List.length_singleton]
  have hd₁_root : (dagStepsDepths b₁.steps).getD rootIdx 0 = 0 := by
    rw [hb₁_steps, hrootIdx, dagStepsDepths_snoc_last]; rfl
  have hw₁ : dagStepsWidth b₁.steps ≤ max (dagStepsWidth b.steps) 5 := by
    rw [hb₁_steps, dagStepsWidth_snoc]
    dsimp only [DAGResStep.clause]
    have hrw : clauseWidth clRoot ≤ 1 := Nat.le_trans (length_dedupLits_le clRoot) (by simp [clRoot])
    omega
  refine ⟨(b₂, out), by omega, fun i cl hcl => hmono₂ i cl (hmono₁ i cl hcl), hget₂, ?_, ?_, ?_⟩
  · exact Nat.le_trans hw₂ (by omega)
  · rw [hd₁_root] at hd₂; omega
  · intro j hj
    rw [hk₂ j (by omega), hb₁_steps, dagStepsDepths_snoc_getD _ _ _ hj]

private theorem dagStepsValid_prefix_elem {n : Nat} {cnf : CNF n} (steps : List (DAGResStep n))
    (hval : dagStepsValid cnf [] steps = true) (k : Nat) (hk : k < steps.length) :
    (steps[k]'hk).isValid cnf ((steps.take k).map DAGResStep.clause) = true := by
  suffices h : ∀ (ss : List (DAGResStep n)) (prev : List (Clause n)) (k : Nat) (hk : k < ss.length),
      dagStepsValid cnf prev ss = true →
      (ss[k]'hk).isValid cnf (prev ++ (ss.take k).map DAGResStep.clause) = true by
    simpa using h steps [] k hk hval
  intro ss
  induction ss with
  | nil => intro _ k hk; simp at hk
  | cons s ss ih =>
      intro prev k hk hv
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      cases k with
      | zero => simpa using hv.1
      | succ k' =>
          have hk' : k' < ss.length := by simp at hk; omega
          have hrec := ih (prev ++ [s.clause]) k' hk' hv.2
          simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using hrec

private theorem dagStepsDepths_step_getD {n : Nat} (steps : List (DAGResStep n))
    (k : Nat) (hk : k < steps.length) :
    (dagStepsDepths steps).getD k 0 =
      dagStepDepth (dagStepsDepths (steps.take k)) (steps[k]'hk) := by
  let ds := dagStepsDepths steps
  have hlt : k < ds.length := by dsimp only [ds]; rw [dagStepsDepths_length]; exact hk
  have hget : ds[k]? = some (dagStepDepth (dagStepsDepths (steps.take k)) (steps[k]'hk)) :=
    dagStepsDepths_getElem? steps k hk
  rw [show (dagStepsDepths steps).getD k 0 = ds.getD k 0 from rfl]
  rw [List.getD_eq_getElem ds 0 hlt]
  have heq : ds[k]? = some (ds[k]'hlt) := List.getElem?_eq_getElem hlt
  rw [heq] at hget
  exact Option.some.inj hget

private theorem dagStepsDepths_take_getD {n : Nat} (steps : List (DAGResStep n))
    (k j : Nat) (hj : j < k) (hk : k ≤ steps.length) :
    (dagStepsDepths (steps.take k)).getD j 0 = (dagStepsDepths steps).getD j 0 := by
  suffices h : ∀ (ss : List (DAGResStep n)) (init : List Nat) (k j : Nat),
      j < init.length + k → k ≤ ss.length →
      (dagStepsDepthsFrom init (ss.take k)).getD j 0 = (dagStepsDepthsFrom init ss).getD j 0 by
    exact h steps [] k j (by simpa using hj) hk
  intro ss
  induction ss with
  | nil =>
      intro init k j _ hk0
      simp only [List.length_nil] at hk0
      have : k = 0 := by omega
      subst this; rfl
  | cons s ss ih =>
      intro init k j hj hk
      cases k with
      | zero =>
          simp only [Nat.add_zero] at hj
          let init' := init ++ [dagStepDepth init s]
          change init.getD j 0 = (dagStepsDepthsFrom init' ss).getD j 0
          have hsub := dagStepsDepths_append_aux ss init'
          have hj' : j < init'.length := by
            dsimp only [init']; rw [List.length_append, List.length_singleton]; omega
          have hj_out : j < (dagStepsDepthsFrom init' ss).length := by
            rw [hsub.1]; omega
          rw [List.getD_eq_getElem init 0 hj,
            List.getD_eq_getElem (dagStepsDepthsFrom init' ss) 0 hj_out]
          have hopt := hsub.2 j hj'
          let rhs := dagStepsDepthsFrom init' ss
          have h1 : rhs[j]? = some (rhs[j]'hj_out) := List.getElem?_eq_getElem hj_out
          have h2 : init'[j]? = some (init[j]'hj) := by
            dsimp only [init']; rw [List.getElem?_append_left hj]; exact List.getElem?_eq_getElem hj
          change rhs[j]? = init'[j]? at hopt
          rw [h1, h2] at hopt
          exact (Option.some.inj hopt).symm
      | succ k' =>
          simp only [List.take_succ_cons, dagStepsDepthsFrom, List.foldl_cons]
          exact ih (init ++ [dagStepDepth init s]) k' j
            (by rw [List.length_append, List.length_singleton]; omega) (by simp at hk; omega)

private theorem list_getD_append_left {α : Type*} (xs ys : List α) (d : α)
    {j : Nat} (hj : j < xs.length) : (xs ++ ys).getD j d = xs.getD j d := by
  have hj2 : j < (xs ++ ys).length := by rw [List.length_append]; omega
  rw [List.getD_eq_getElem _ _ hj2, List.getD_eq_getElem _ _ hj, List.getElem_append_left hj]

private theorem list_getD_append_right_singleton {α : Type*} (xs : List α) (x d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  have hj : xs.length < (xs ++ [x]).length := by rw [List.length_append, List.length_singleton]; omega
  rw [List.getD_eq_getElem _ _ hj]
  simp

private theorem dagStepsDepths_snoc_getLastD {n : Nat} (steps : List (DAGResStep n))
    (s : DAGResStep n) :
    (dagStepsDepths (steps ++ [s])).getLastD 0 = dagStepDepth (dagStepsDepths steps) s := by
  rw [dagStepsDepths_snoc]
  have hpos : 0 < (dagStepsDepths steps ++ [dagStepDepth (dagStepsDepths steps) s]).length := by
    rw [List.length_append, List.length_singleton]; omega
  rw [getLastD_eq_getElem_of_pos _ 0 hpos]
  simp

private theorem testBit_clr_lt {B : Nat} (k₀ k : Fin B) (x : Nat) (hx : x < 2 ^ B)
    (hk₀ : 2 ^ k₀.val < 2 ^ B) :
    Nat.testBit (if Nat.testBit x k₀.val then x ^^^ 2 ^ k₀.val else x) k.val = true ↔
      k ≠ k₀ ∧ Nat.testBit x k.val = true := by
  have _hx := hx; have _hk₀ := hk₀
  by_cases htest : Nat.testBit x k₀.val = true
  · simp only [htest, ↓reduceIte, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hkk : k = k₀
    · subst hkk; simp [htest]
    · have hne : k₀.val ≠ k.val := Fin.val_ne_of_ne (Ne.symm hkk)
      have hklt : k.val < B := k.isLt
      simp [hne, hkk]
  · have hf : Nat.testBit x k₀.val = false := by cases h : Nat.testBit x k₀.val <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h => ⟨fun hkk => ?_, h⟩, fun ⟨_, h⟩ => h⟩
    subst hkk; rw [hf] at h; cases h

private theorem eraseLit_union_maskAt {n : Nat} {cSrc cDst : Clause (wideNumVars n)}
    (i₀ : Fin n) (k₀ : Fin (symBits n)) (b₀ : Bool)
    (hsub : ∀ l ∈ cSrc, l = ⟨wideVar i₀ k₀, b₀⟩ ∨ l ∈ cDst) :
    ((maskAt cSrc i₀).eraseLit k₀ b₀).union (maskAt cDst i₀) = maskAt cDst i₀ := by
  apply SingleMask.ext_bits
  · intro k
    dsimp only [SingleMask.union, SingleMask.eraseLit]
    cases b₀
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_or]
      rw [Bool.eq_iff_iff, Bool.or_eq_true]
      refine ⟨fun h => h.elim (fun hp => ?_) id, Or.inr⟩
      have hmem : ⟨wideVar i₀ k, true⟩ ∈ cSrc := (mem_maskAt_pos_iff cSrc i₀ k).mp hp
      rcases hsub _ hmem with heq | hmemDst
      · cases congrArg Lit.sign heq
      · exact (mem_maskAt_pos_iff cDst i₀ k).mpr hmemDst
    · simp only [↓reduceIte, Nat.testBit_or]
      rw [Bool.eq_iff_iff, Bool.or_eq_true]
      refine ⟨fun h => h.elim (fun hp => ?_) id, Or.inr⟩
      obtain ⟨hne, htb⟩ := (testBit_clr_lt k₀ k (maskAt cSrc i₀).pos.val
        (maskAt cSrc i₀).pos.isLt (Nat.pow_lt_pow_right (by omega) k₀.isLt)).mp hp
      have hmem : ⟨wideVar i₀ k, true⟩ ∈ cSrc := (mem_maskAt_pos_iff cSrc i₀ k).mp htb
      rcases hsub _ hmem with heq | hmemDst
      · exfalso
        have hv := congrArg (fun l : Lit (wideNumVars n) => wideVarBit l.var) heq
        dsimp only at hv; rw [wideVarBit_wideVar, wideVarBit_wideVar] at hv
        exact hne hv
      · exact (mem_maskAt_pos_iff cDst i₀ k).mpr hmemDst
  · intro k
    dsimp only [SingleMask.union, SingleMask.eraseLit]
    cases b₀
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_or]
      rw [Bool.eq_iff_iff, Bool.or_eq_true]
      refine ⟨fun h => h.elim (fun hp => ?_) id, Or.inr⟩
      obtain ⟨hne, htb⟩ := (testBit_clr_lt k₀ k (maskAt cSrc i₀).neg.val
        (maskAt cSrc i₀).neg.isLt (Nat.pow_lt_pow_right (by omega) k₀.isLt)).mp hp
      have hmem : ⟨wideVar i₀ k, false⟩ ∈ cSrc := (mem_maskAt_neg_iff cSrc i₀ k).mp htb
      rcases hsub _ hmem with heq | hmemDst
      · exfalso
        have hv := congrArg (fun l : Lit (wideNumVars n) => wideVarBit l.var) heq
        dsimp only at hv; rw [wideVarBit_wideVar, wideVarBit_wideVar] at hv
        exact hne hv
      · exact (mem_maskAt_neg_iff cDst i₀ k).mpr hmemDst
    · simp only [↓reduceIte, Nat.testBit_or]
      rw [Bool.eq_iff_iff, Bool.or_eq_true]
      refine ⟨fun h => h.elim (fun hp => ?_) id, Or.inr⟩
      have hmem : ⟨wideVar i₀ k, false⟩ ∈ cSrc := (mem_maskAt_neg_iff cSrc i₀ k).mp hp
      rcases hsub _ hmem with heq | hmemDst
      · cases congrArg Lit.sign heq
      · exact (mem_maskAt_neg_iff cDst i₀ k).mpr hmemDst

private theorem maskAt_otherIdx_union {n : Nat} {cSrc cDst : Clause (wideNumVars n)}
    (i₀ i : Fin n) (k₀ : Fin (symBits n)) (b₀ : Bool) (hne : i ≠ i₀)
    (hsub : ∀ l ∈ cSrc, l = ⟨wideVar i₀ k₀, b₀⟩ ∨ l ∈ cDst) :
    (maskAt cSrc i).union (maskAt cDst i) = maskAt cDst i := by
  apply SingleMask.ext_bits <;> intro k
  · dsimp only [SingleMask.union]
    rw [Nat.testBit_or, Bool.eq_iff_iff, Bool.or_eq_true, mem_maskAt_pos_iff]
    refine ⟨fun h => h.elim (fun hp => ?_) id, Or.inr⟩
    rcases hsub _ hp with heq | hmem
    · exfalso
      have hv := congrArg (fun l : Lit (wideNumVars n) => wideVarIdx l.var) heq
      dsimp only at hv
      rw [wideVarIdx_wideVar, wideVarIdx_wideVar] at hv
      exact hne hv
    · exact (mem_maskAt_pos_iff cDst i k).mpr hmem
  · dsimp only [SingleMask.union]
    rw [Nat.testBit_or, Bool.eq_iff_iff, Bool.or_eq_true, mem_maskAt_neg_iff]
    refine ⟨fun h => h.elim (fun hp => ?_) id, Or.inr⟩
    rcases hsub _ hp with heq | hmem
    · exfalso
      have hv := congrArg (fun l : Lit (wideNumVars n) => wideVarIdx l.var) heq
      dsimp only at hv
      rw [wideVarIdx_wideVar, wideVarIdx_wideVar] at hv
      exact hne hv
    · exact (mem_maskAt_neg_iff cDst i k).mpr hmem

/-- Proposition 5 (`wideToNarrow_dagRes`): every non-tautological general DAG Resolution refutation
`π : DAGResProof (wideBrCNF n)` of index-width `W = wideStepsIndexWidth π.steps` translates
into a `DAGResProof (brCNF n)` of width `≤ 2 * W + 5`, size `≤ (4 * W + 25) * π.size`, and
depth `≤ (2 * W + 13) * (π.depth + 1)`. -/
theorem wideToNarrow_dagRes {n : Nat} (π : DAGResProof (wideBrCNF n))
    (hnt : π.NonTautological) :
    let W := wideStepsIndexWidth π.steps
    ∃ π' : DAGResProof (brCNF n),
      π'.width ≤ 2 * W + 5 ∧
      π'.size ≤ (4 * W + 25) * π.size ∧
      π'.depth ≤ (2 * W + 13) * (π.depth + 1) := by
  intro W
  let Invariant (k : Nat) (_hk : k ≤ π.steps.length) : Prop :=
    ∃ (b : DAGResBuilder (brCNF n)) (idxMap : List Nat),
      idxMap.length = k ∧
      b.steps.length ≤ k * (4 * W + 24) ∧
      dagStepsWidth b.steps ≤ 2 * W + 5 ∧
      (∀ (j : Nat) (hj : j < k),
        b.clauses[idxMap.getD j 0]? = some (tauClause (π.steps[j]'(by omega)).clause)) ∧
      (∀ (j : Nat) (hj : j < k),
        (dagStepsDepths b.steps).getD (idxMap.getD j 0) 0 ≤
          (2 * W + 12) * ((dagStepsDepths π.steps).getD j 0 + 1))
  have _unused_hnt := hnt
  have buildPrefix : ∀ (k : Nat) (hk : k ≤ π.steps.length), Invariant k hk := by
    intro k
    induction k with
    | zero =>
        intro hk
        exact ⟨DAGResBuilder.empty (brCNF n), [], rfl, by simp [DAGResBuilder.empty],
          by simp [dagStepsWidth, DAGResBuilder.empty], fun j hj => by omega, fun j hj => by omega⟩
    | succ k ih =>
        intro hk1
        have hk : k ≤ π.steps.length := Nat.le_of_succ_le hk1
        have hklt : k < π.steps.length := hk1
        obtain ⟨b, idxMap, hlen, hsz, hwid, hcl, hd⟩ := ih hk
        let s := π.steps[k]'hklt
        have hs_mem : s ∈ π.steps := List.getElem_mem hklt
        have hs_iw : wideClauseIndexWidth s.clause ≤ W := wideClauseIndexWidth_le_steps hs_mem
        have hs_val := dagStepsValid_prefix_elem π.steps π.valid k hklt
        have hs_depth := dagStepsDepths_step_getD π.steps k hklt
        cases hs_eq : s with
        | axiomClause c =>
            have hv : s.isValid (wideBrCNF n) ((π.steps.take k).map DAGResStep.clause) = true :=
              hs_val
            have hc_mem : c ∈ wideBrCNF n := by
              rw [hs_eq] at hv; exact of_decide_eq_true hv
            obtain ⟨axIdx, haxEq⟩ := mem_wideBrCNF_iff.mp hc_mem
            obtain ⟨⟨b', out⟩, hlen', hmono', hget', hw', hd', hkeep'⟩ := deriveAxiomTau b axIdx
            dsimp only at hlen' hget' hw' hd' hkeep'
            have htauEq : tauClause (wideAxAt n axIdx).toClause = tauClause c := by rw [haxEq]
            have hwi_ax : wideClauseIndexWidth (wideAxAt n axIdx).toClause ≤ W := by
              have hs_iw' : wideClauseIndexWidth s.clause ≤ W := hs_iw
              rw [hs_eq] at hs_iw'
              dsimp only [DAGResStep.clause] at hs_iw'
              rw [haxEq]; exact hs_iw'
            have hget_out : (idxMap ++ [out]).getD k 0 = out := by
              rw [← hlen]; exact list_getD_append_right_singleton idxMap out 0
            refine ⟨b', idxMap ++ [out], by simp [hlen], by rw [Nat.succ_mul]; omega,
              by omega, ?_, ?_⟩
            · intro j hj
              by_cases hjk : j < k
              · rw [list_getD_append_left idxMap [out] 0 (by omega)]
                exact hmono' _ _ (hcl j hjk)
              · have hjEq : j = k := by omega
                subst j
                rw [hget_out]
                have hcl_eq : (π.steps[k]'hklt).clause = c := by
                  change s.clause = c; rw [hs_eq]; rfl
                change b'.clauses[out]? = some (tauClause (π.steps[k]'hklt).clause)
                rw [hcl_eq, ← htauEq]; exact hget'
            · intro j hj
              by_cases hjk : j < k
              · have hlt_j : idxMap.getD j 0 < b.steps.length :=
                  dagResBuilder_idx_lt b (hcl j hjk)
                rw [list_getD_append_left idxMap [out] 0 (by omega), hkeep' _ hlt_j]
                exact hd j hjk
              · have hjEq : j = k := by omega
                subst j
                rw [hget_out]
                calc (dagStepsDepths b'.steps).getD out 0
                    ≤ 9 := hd'
                  _ ≤ (2 * W + 12) * 1 := by omega
                  _ ≤ (2 * W + 12) * ((dagStepsDepths π.steps).getD k 0 + 1) :=
                      Nat.mul_le_mul_left _ (by omega)
        | weaken idx c =>
            have hv : s.isValid (wideBrCNF n) ((π.steps.take k).map DAGResStep.clause) = true :=
              hs_val
            rw [hs_eq] at hv
            dsimp only [DAGResStep.isValid] at hv
            let prevC := (π.steps.take k).map DAGResStep.clause
            cases hget0 : prevC[idx]? with
            | none => rw [hget0] at hv; simp at hv
            | some c₀ =>
                rw [hget0] at hv
                have hsub : ∀ l ∈ c₀, l ∈ c := fun l hl =>
                  of_decide_eq_true ((List.all_eq_true.mp hv) l hl)
                have hidx_lt : idx < k := by
                  have hlt := (List.getElem?_eq_some_iff.mp hget0).1
                  simp only [prevC, List.length_map, List.length_take] at hlt; omega
                have hc₀_eq : c₀ = (π.steps[idx]'(by omega)).clause := by
                  have hget_prev : prevC[idx]? = some (π.steps[idx]'(by omega)).clause := by
                    dsimp only [prevC]
                    rw [List.getElem?_map, List.getElem?_take_of_lt hidx_lt,
                      List.getElem?_eq_getElem (by omega)]
                    rfl
                  rw [hget0] at hget_prev; exact Option.some.inj hget_prev
                let j₀ := idxMap.getD idx 0
                have hj₀_get : b.clauses[j₀]? = some (tauClause c₀) := by
                  rw [hc₀_eq]; exact hcl idx hidx_lt
                have hlen_tau0 : (tauClause c₀).length ≤ W := by
                  simp only [tauClause, List.length_map]
                  rw [hc₀_eq]
                  exact wideClauseIndexWidth_le_steps (List.getElem_mem (by omega))
                have hsub_mask : ∀ p ∈ ((wideClauseIndices c₀).map fun i => (i, maskAt c₀ i)),
                    p.2.isEmpty = true ∨ p.2.union (maskAt c p.1) = maskAt c p.1 := by
                  rintro p hp
                  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
                  right; exact maskAt_union_of_subset hsub i
                obtain ⟨⟨b', out⟩, hlen', hmono', hget', hw', hd', hkeep'⟩ :=
                  transformMaskList b c j₀ (tauClause c₀)
                    ((wideClauseIndices c₀).map fun i => (i, maskAt c₀ i))
                    hj₀_get
                    (fun l hl => by
                      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
                      exact Or.inl ⟨(i, maskAt c₀ i), List.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩)
                    hsub_mask
                dsimp only at hlen' hget' hw' hd' hkeep'
                have hc_iw : wideClauseIndexWidth c ≤ W := by
                  have hs_iw' : wideClauseIndexWidth s.clause ≤ W := hs_iw
                  rw [hs_eq] at hs_iw'; exact hs_iw'
                have hd_j₀ : (dagStepsDepths b.steps).getD j₀ 0 ≤
                    (2 * W + 12) * ((dagStepsDepths π.steps).getD idx 0 + 1) := hd idx hidx_lt
                have hd_step : (dagStepsDepths π.steps).getD k 0 =
                    (dagStepsDepths π.steps).getD idx 0 + 1 := by
                  have hd' : (dagStepsDepths π.steps).getD k 0 =
                      dagStepDepth (dagStepsDepths (π.steps.take k)) s := hs_depth
                  rw [hd', hs_eq]; dsimp only [dagStepDepth]
                  rw [dagStepsDepths_take_getD π.steps k idx hidx_lt hk]
                have hget_out : (idxMap ++ [out]).getD k 0 = out := by
                  rw [← hlen]; exact list_getD_append_right_singleton idxMap out 0
                refine ⟨b', idxMap ++ [out], by simp [hlen], by
                    simp only [List.length_map] at hlen'
                    have : (wideClauseIndices c₀).length ≤ W := by simpa [tauClause] using hlen_tau0
                    rw [Nat.succ_mul]; omega,
                  ?_, ?_, ?_⟩
                · refine Nat.le_trans hw' ?_
                  omega
                · intro j hj
                  by_cases hjk : j < k
                  · rw [list_getD_append_left idxMap [out] 0 (by omega)]
                    exact hmono' _ _ (hcl j hjk)
                  · have hjEq : j = k := by omega
                    subst j
                    rw [hget_out]
                    have hcl_eq : (π.steps[k]'hklt).clause = c := by
                      change s.clause = c; rw [hs_eq]; rfl
                    change b'.clauses[out]? = some (tauClause (π.steps[k]'hklt).clause)
                    rw [hcl_eq]; exact hget'
                · intro j hj
                  by_cases hjk : j < k
                  · have hlt_j : idxMap.getD j 0 < b.steps.length :=
                      dagResBuilder_idx_lt b (hcl j hjk)
                    rw [list_getD_append_left idxMap [out] 0 (by omega), hkeep' _ hlt_j]
                    exact hd j hjk
                  · have hjEq : j = k := by omega
                    subst j
                    rw [hget_out, hd_step]
                    have hmap_len : ((wideClauseIndices c₀).map fun i => (i, maskAt c₀ i)).length ≤ W := by
                      simpa [tauClause] using hlen_tau0
                    calc (dagStepsDepths b'.steps).getD out 0
                        ≤ (dagStepsDepths b.steps).getD j₀ 0 + W + 1 := by omega
                      _ ≤ (2 * W + 12) * ((dagStepsDepths π.steps).getD idx 0 + 1) + (2 * W + 12) := by
                          omega
                      _ = (2 * W + 12) * (((dagStepsDepths π.steps).getD idx 0 + 1) + 1) := by ring
        | resolve v iL iR c =>
            have hv : s.isValid (wideBrCNF n) ((π.steps.take k).map DAGResStep.clause) = true :=
              hs_val
            rw [hs_eq] at hv
            dsimp only [DAGResStep.isValid] at hv
            let prevC := (π.steps.take k).map DAGResStep.clause
            cases hLget : prevC[iL]? with
            | none => rw [hLget] at hv; simp at hv
            | some cL =>
                cases hRget : prevC[iR]? with
                | none => rw [hLget, hRget] at hv; simp at hv
                | some cR =>
                    rw [hLget, hRget] at hv
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true] at hv
                    obtain ⟨⟨⟨hvL, hvR⟩, hsubL⟩, hsubR⟩ := hv
                    have hiL_lt : iL < k := by
                      have hlt := (List.getElem?_eq_some_iff.mp hLget).1
                      simp only [prevC, List.length_map, List.length_take] at hlt; omega
                    have hiR_lt : iR < k := by
                      have hlt := (List.getElem?_eq_some_iff.mp hRget).1
                      simp only [prevC, List.length_map, List.length_take] at hlt; omega
                    have hcL_eq : cL = (π.steps[iL]'(by omega)).clause := by
                      have hp : prevC[iL]? = some (π.steps[iL]'(by omega)).clause := by
                        dsimp only [prevC]
                        rw [List.getElem?_map, List.getElem?_take_of_lt hiL_lt,
                          List.getElem?_eq_getElem (by omega)]; rfl
                      rw [hLget] at hp; exact Option.some.inj hp
                    have hcR_eq : cR = (π.steps[iR]'(by omega)).clause := by
                      have hp : prevC[iR]? = some (π.steps[iR]'(by omega)).clause := by
                        dsimp only [prevC]
                        rw [List.getElem?_map, List.getElem?_take_of_lt hiR_lt,
                          List.getElem?_eq_getElem (by omega)]; rfl
                      rw [hRget] at hp; exact Option.some.inj hp
                    have hwiL : wideClauseIndexWidth cL ≤ W := by
                      rw [hcL_eq]; exact wideClauseIndexWidth_le_steps (List.getElem_mem (by omega))
                    have hwiR : wideClauseIndexWidth cR ≤ W := by
                      rw [hcR_eq]; exact wideClauseIndexWidth_le_steps (List.getElem_mem (by omega))
                    have hc_iw : wideClauseIndexWidth c ≤ W := by
                      have hs_iw' : wideClauseIndexWidth s.clause ≤ W := hs_iw
                      rw [hs_eq] at hs_iw'; exact hs_iw'
                    let jL := idxMap.getD iL 0
                    let jR := idxMap.getD iR 0
                    have hjL_get : b.clauses[jL]? = some (tauClause cL) := by
                      rw [hcL_eq]; exact hcl iL hiL_lt
                    have hjR_get : b.clauses[jR]? = some (tauClause cR) := by
                      rw [hcR_eq]; exact hcl iR hiR_lt
                    let i₀ := wideVarIdx v
                    let k₀ := wideVarBit v
                    have hv_eq : wideVar i₀ k₀ = v := wideVar_idx_bit v
                    have hvL' : ⟨wideVar i₀ k₀, true⟩ ∈ cL := by rw [hv_eq]; exact hvL
                    have hvR' : ⟨wideVar i₀ k₀, false⟩ ∈ cR := by rw [hv_eq]; exact hvR
                    have hsubL' : ∀ l ∈ cL, l = ⟨wideVar i₀ k₀, true⟩ ∨ l ∈ c := by
                      intro l hl; simpa [hv_eq] using hsubL l hl
                    have hsubR' : ∀ l ∈ cR, l = ⟨wideVar i₀ k₀, false⟩ ∨ l ∈ c := by
                      intro l hl; simpa [hv_eq] using hsubR l hl
                    have hi₀L : i₀ ∈ wideClauseIndices cL :=
                      (mem_wideClauseIndices_iff cL i₀).mpr ⟨⟨v, true⟩, hvL, rfl⟩
                    have hi₀R : i₀ ∈ wideClauseIndices cR :=
                      (mem_wideClauseIndices_iff cR i₀).mpr ⟨⟨v, false⟩, hvR, rfl⟩
                    let mL := maskAt cL i₀
                    let mR := maskAt cR i₀
                    let mL' := mL.eraseLit k₀ true
                    let mR' := mR.eraseLit k₀ false
                    let vL := brVar (.single i₀ mL)
                    let vR := brVar (.single i₀ mR)
                    let vPos := brVar (.single i₀ (SingleMask.singleton k₀ true))
                    let vNeg := brVar (.single i₀ (SingleMask.singleton k₀ false))
                    let vL' := brVar (.single i₀ mL')
                    let vR' := brVar (.single i₀ mR')
                    let yL : Lit (brNumVars n) := ⟨vL, true⟩
                    let yR : Lit (brNumVars n) := ⟨vR, true⟩
                    have hyL : yL ∈ tauClause cL := List.mem_map.mpr ⟨i₀, hi₀L, rfl⟩
                    have hyR : yR ∈ tauClause cR := List.mem_map.mpr ⟨i₀, hi₀R, rfl⟩
                    let axL : Clause (brNumVars n) := [⟨vL, false⟩, ⟨vPos, true⟩, ⟨vL', true⟩]
                    let axR : Clause (brNumVars n) := [⟨vR, false⟩, ⟨vNeg, true⟩, ⟨vR', true⟩]
                    have haxL : axL ∈ brCNF n := by
                      have hm := maskAt_split_singleton i₀ k₀ true hvL'
                      have h := mem_brCNF_union_split i₀ (SingleMask.singleton k₀ true) mL'
                      rwa [hm] at h
                    have haxR : axR ∈ brCNF n := by
                      have hm := maskAt_split_singleton i₀ k₀ false hvR'
                      have h := mem_brCNF_union_split i₀ (SingleMask.singleton k₀ false) mR'
                      rwa [hm] at h
                    let restL := (tauClause cL).filter fun l => decide (l ≠ yL)
                    let restR := (tauClause cR).filter fun l => decide (l ≠ yR)
                    let curL := ⟨vPos, true⟩ :: ⟨vL', true⟩ :: restL
                    let curR := ⟨vNeg, true⟩ :: ⟨vR', true⟩ :: restR
                    have hrestL_len : restL.length + 1 ≤ W := by
                      have hlt := list_length_filter_lt_of_mem hyL
                      have htl : (tauClause cL).length ≤ W := by
                        simp only [tauClause, List.length_map]; exact hwiL
                      dsimp only [restL]; omega
                    have hrestR_len : restR.length + 1 ≤ W := by
                      have hlt := list_length_filter_lt_of_mem hyR
                      have htr : (tauClause cR).length ≤ W := by
                        simp only [tauClause, List.length_map]; exact hwiR
                      dsimp only [restR]; omega
                    -- Step 1: split L
                    obtain ⟨⟨b₁, idxAxL⟩, hb₁_steps, hidxAxL, hmono₁, hgetAxL⟩ :=
                      pushAxStep b axL haxL
                    dsimp only at hidxAxL
                    have hsubL1 : ∀ l ∈ tauClause cL, l = yL ∨ l ∈ curL := fun l hl =>
                      if heq : l = yL then Or.inl heq else Or.inr (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hl, decide_eq_true heq⟩)))
                    have hsubL2 : ∀ l ∈ axL, l = ⟨vL, false⟩ ∨ l ∈ curL := fun l hl => by
                      rcases List.mem_cons.mp hl with rfl | hl'
                      · exact Or.inl rfl
                      · rcases List.mem_cons.mp hl' with rfl | hl''
                        · right; exact List.mem_cons_self
                        · right; rw [List.mem_singleton.mp hl'']
                          exact List.mem_cons_of_mem _ List.mem_cons_self
                    obtain ⟨⟨b₂, idxCurL⟩, hb₂_steps, hidxCurL, hmono₂, hgetCurL⟩ :=
                      pushResolveStep b₁ vL jL idxAxL (tauClause cL) axL curL
                        (hmono₁ _ _ hjL_get) hgetAxL hyL List.mem_cons_self hsubL1 hsubL2
                    dsimp only at hidxCurL
                    -- Step 2: split R
                    obtain ⟨⟨b₃, idxAxR⟩, hb₃_steps, hidxAxR, hmono₃, hgetAxR⟩ :=
                      pushAxStep b₂ axR haxR
                    dsimp only at hidxAxR
                    have hsubR1 : ∀ l ∈ tauClause cR, l = yR ∨ l ∈ curR := fun l hl =>
                      if heq : l = yR then Or.inl heq else Or.inr (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hl, decide_eq_true heq⟩)))
                    have hsubR2 : ∀ l ∈ axR, l = ⟨vR, false⟩ ∨ l ∈ curR := fun l hl => by
                      rcases List.mem_cons.mp hl with rfl | hl'
                      · exact Or.inl rfl
                      · rcases List.mem_cons.mp hl' with rfl | hl''
                        · right; exact List.mem_cons_self
                        · right; rw [List.mem_singleton.mp hl'']
                          exact List.mem_cons_of_mem _ List.mem_cons_self
                    obtain ⟨⟨b₄, idxCurR⟩, hb₄_steps, hidxCurR, hmono₄, hgetCurR⟩ :=
                      pushResolveStep b₃ vR jR idxAxR (tauClause cR) axR curR
                        (hmono₃ _ _ (hmono₂ _ _ (hmono₁ _ _ hjR_get))) hgetAxR
                        hyR List.mem_cons_self hsubR1 hsubR2
                    dsimp only at hidxCurR
                    -- Step 3: resolve `curL` with `[¬vPos, ¬vNeg]` then `curR`
                    let axPN : Clause (brNumVars n) := [⟨vPos, false⟩, ⟨vNeg, false⟩]
                    have haxPN : axPN ∈ brCNF n := mem_brCNF_bitNeg i₀ k₀
                    obtain ⟨⟨b₅, idxPN⟩, hb₅_steps, hidxPN, hmono₅, hgetPN⟩ :=
                      pushAxStep b₄ axPN haxPN
                    dsimp only at hidxPN
                    let curMid := ⟨vNeg, false⟩ :: ⟨vL', true⟩ :: restL
                    have hsubM1 : ∀ l ∈ curL, l = ⟨vPos, true⟩ ∨ l ∈ curMid := fun l hl => by
                      rcases List.mem_cons.mp hl with rfl | hrest
                      · exact Or.inl rfl
                      · exact Or.inr (List.mem_cons_of_mem _ hrest)
                    have hsubM2 : ∀ l ∈ axPN, l = ⟨vPos, false⟩ ∨ l ∈ curMid := fun l hl => by
                      rcases List.mem_cons.mp hl with rfl | hrest
                      · exact Or.inl rfl
                      · right; rw [List.mem_singleton.mp hrest]; exact List.mem_cons_self
                    obtain ⟨⟨b₆, idxMid⟩, hb₆_steps, hidxMid, hmono₆, hgetMid⟩ :=
                      pushResolveStep b₅ vPos idxCurL idxPN curL axPN curMid
                        (hmono₅ _ _ (hmono₄ _ _ (hmono₃ _ _ hgetCurL))) hgetPN
                        List.mem_cons_self List.mem_cons_self hsubM1 hsubM2
                    dsimp only at hidxMid
                    let curMerged := (⟨vL', true⟩ :: restL) ++ (⟨vR', true⟩ :: restR)
                    have hcurMerged_len : curMerged.length ≤ 2 * W := by
                      dsimp only [curMerged]
                      rw [List.length_append, List.length_cons, List.length_cons]
                      omega
                    have hsubF1 : ∀ l ∈ curMid, l = ⟨vNeg, false⟩ ∨ l ∈ curMerged := fun l hl => by
                      rcases List.mem_cons.mp hl with rfl | hrest
                      · exact Or.inl rfl
                      · right; exact List.mem_append_left _ hrest
                    have hsubF2 : ∀ l ∈ curR, l = ⟨vNeg, true⟩ ∨ l ∈ curMerged := fun l hl => by
                      rcases List.mem_cons.mp hl with rfl | hrest
                      · exact Or.inl rfl
                      · right; exact List.mem_append_right _ hrest
                    obtain ⟨⟨b₇, idxMerged⟩, hb₇_steps, hidxMerged, hmono₇, hgetMerged⟩ :=
                      pushResolveStep b₆ vNeg idxCurR idxMid curR curMid curMerged
                        (hmono₆ _ _ (hmono₅ _ _ hgetCurR)) hgetMid
                        List.mem_cons_self List.mem_cons_self hsubF2 hsubF1
                    dsimp only at hidxMerged
                    -- Step 4: normalize `curMerged` to `tauClause c` via `transformMaskList`
                    let idxLRem := (wideClauseIndices cL).filter fun i => decide (i ≠ i₀)
                    let idxRRem := (wideClauseIndices cR).filter fun i => decide (i ≠ i₀)
                    let todo : List (Fin n × SingleMask n) :=
                      (i₀, mL') :: (i₀, mR') ::
                        ((idxLRem.map fun i => (i, maskAt cL i)) ++
                         (idxRRem.map fun i => (i, maskAt cR i)))
                    have htodo_len : todo.length ≤ 2 * W + 2 := by
                      dsimp only [todo]
                      rw [List.length_cons, List.length_cons, List.length_append,
                        List.length_map, List.length_map]
                      have hl1 : idxLRem.length ≤ W :=
                        Nat.le_trans (List.length_filter_le _ _) hwiL
                      have hl2 : idxRRem.length ≤ W :=
                        Nat.le_trans (List.length_filter_le _ _) hwiR
                      omega
                    have hmem_todo : ∀ l ∈ curMerged,
                        (∃ p ∈ todo, l = ⟨brVar (.single p.1 p.2), true⟩) ∨ l ∈ tauClause c := by
                      intro l hl
                      left
                      rcases List.mem_append.mp hl with hlL | hlR
                      · rcases List.mem_cons.mp hlL with rfl | hrl
                        · exact ⟨(i₀, mL'), List.mem_cons_self, rfl⟩
                        · obtain ⟨hl_tau, hl_ne⟩ := List.mem_filter.mp hrl
                          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl_tau
                          have hne_i : i ≠ i₀ := fun heq => by
                            subst heq
                            exact (of_decide_eq_true hl_ne) rfl
                          have hi_rem : i ∈ idxLRem :=
                            List.mem_filter.mpr ⟨hi, decide_eq_true hne_i⟩
                          exact ⟨(i, maskAt cL i), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_append_left _ (List.mem_map.mpr ⟨i, hi_rem, rfl⟩))), rfl⟩
                      · rcases List.mem_cons.mp hlR with rfl | hrr
                        · exact ⟨(i₀, mR'), List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
                        · obtain ⟨hl_tau, hl_ne⟩ := List.mem_filter.mp hrr
                          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl_tau
                          have hne_i : i ≠ i₀ := fun heq => by
                            subst heq
                            exact (of_decide_eq_true hl_ne) rfl
                          have hi_rem : i ∈ idxRRem :=
                            List.mem_filter.mpr ⟨hi, decide_eq_true hne_i⟩
                          exact ⟨(i, maskAt cR i), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_append_right _ (List.mem_map.mpr ⟨i, hi_rem, rfl⟩))), rfl⟩
                    have hsub_todo : ∀ p ∈ todo,
                        p.2.isEmpty = true ∨ p.2.union (maskAt c p.1) = maskAt c p.1 := by
                      intro p hp
                      right
                      rcases List.mem_cons.mp hp with rfl | hp1
                      · exact eraseLit_union_maskAt i₀ k₀ true hsubL'
                      · rcases List.mem_cons.mp hp1 with rfl | hp2
                        · exact eraseLit_union_maskAt i₀ k₀ false hsubR'
                        · rcases List.mem_append.mp hp2 with hpL | hpR
                          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hpL
                            have hne_i : i ≠ i₀ := of_decide_eq_true (List.mem_filter.mp hi).2
                            exact maskAt_otherIdx_union i₀ i k₀ true hne_i hsubL'
                          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hpR
                            have hne_i : i ≠ i₀ := of_decide_eq_true (List.mem_filter.mp hi).2
                            exact maskAt_otherIdx_union i₀ i k₀ false hne_i hsubR'
                    obtain ⟨⟨b₈, out⟩, hlen₈, hmono₈, hget₈, hw₈, hd₈, hk₈⟩ :=
                      transformMaskList b₇ c idxMerged curMerged todo hgetMerged hmem_todo hsub_todo
                    dsimp only at hlen₈ hw₈ hd₈ hk₈
                    -- Step 5: track lengths, widths, depths across `b ↦ b₁ ↦ ... ↦ b₈`
                    have hjL_lt : jL < b.steps.length := dagResBuilder_idx_lt b hjL_get
                    have hjR_lt : jR < b.steps.length := dagResBuilder_idx_lt b hjR_get
                    have hb₁_len : b₁.steps.length = b.steps.length + 1 := by
                      rw [hb₁_steps, List.length_append, List.length_singleton]
                    have hb₂_len : b₂.steps.length = b₁.steps.length + 1 := by
                      rw [hb₂_steps, List.length_append, List.length_singleton]
                    have hb₃_len : b₃.steps.length = b₂.steps.length + 1 := by
                      rw [hb₃_steps, List.length_append, List.length_singleton]
                    have hb₄_len : b₄.steps.length = b₃.steps.length + 1 := by
                      rw [hb₄_steps, List.length_append, List.length_singleton]
                    have hb₅_len : b₅.steps.length = b₄.steps.length + 1 := by
                      rw [hb₅_steps, List.length_append, List.length_singleton]
                    have hb₆_len : b₆.steps.length = b₅.steps.length + 1 := by
                      rw [hb₆_steps, List.length_append, List.length_singleton]
                    have hb₇_len : b₇.steps.length = b₆.steps.length + 1 := by
                      rw [hb₇_steps, List.length_append, List.length_singleton]
                    have hw₁ : dagStepsWidth b₁.steps ≤ 2 * W + 5 := by
                      rw [hb₁_steps, dagStepsWidth_snoc]
                      dsimp only [DAGResStep.clause]
                      have hcw : clauseWidth axL ≤ 3 :=
                        Nat.le_trans (length_dedupLits_le axL) (by simp [axL])
                      omega
                    have hw₂ : dagStepsWidth b₂.steps ≤ 2 * W + 5 := by
                      rw [hb₂_steps, dagStepsWidth_snoc]
                      dsimp only [DAGResStep.clause]
                      have hcw : clauseWidth curL ≤ curL.length := length_dedupLits_le curL
                      have hclen : curL.length ≤ W + 1 := by
                        dsimp only [curL]; rw [List.length_cons, List.length_cons]; omega
                      omega
                    have hw₃ : dagStepsWidth b₃.steps ≤ 2 * W + 5 := by
                      rw [hb₃_steps, dagStepsWidth_snoc]
                      dsimp only [DAGResStep.clause]
                      have hcw : clauseWidth axR ≤ 3 :=
                        Nat.le_trans (length_dedupLits_le axR) (by simp [axR])
                      omega
                    have hw₄ : dagStepsWidth b₄.steps ≤ 2 * W + 5 := by
                      rw [hb₄_steps, dagStepsWidth_snoc]
                      dsimp only [DAGResStep.clause]
                      have hcw : clauseWidth curR ≤ curR.length := length_dedupLits_le curR
                      have hclen : curR.length ≤ W + 1 := by
                        dsimp only [curR]; rw [List.length_cons, List.length_cons]; omega
                      omega
                    have hw₅ : dagStepsWidth b₅.steps ≤ 2 * W + 5 := by
                      rw [hb₅_steps, dagStepsWidth_snoc]
                      dsimp only [DAGResStep.clause]
                      have hcw : clauseWidth axPN ≤ 2 :=
                        Nat.le_trans (length_dedupLits_le axPN) (by simp [axPN])
                      omega
                    have hw₆ : dagStepsWidth b₆.steps ≤ 2 * W + 5 := by
                      rw [hb₆_steps, dagStepsWidth_snoc]
                      dsimp only [DAGResStep.clause]
                      have hcw : clauseWidth curMid ≤ curMid.length := length_dedupLits_le curMid
                      have hclen : curMid.length ≤ W + 1 := by
                        dsimp only [curMid]; rw [List.length_cons, List.length_cons]; omega
                      omega
                    have hw₇ : dagStepsWidth b₇.steps ≤ 2 * W + 5 := by
                      rw [hb₇_steps, dagStepsWidth_snoc]
                      dsimp only [DAGResStep.clause]
                      have hcw : clauseWidth curMerged ≤ curMerged.length :=
                        length_dedupLits_le curMerged
                      omega
                    have hd_axL : (dagStepsDepths b₁.steps).getD idxAxL 0 = 0 := by
                      rw [hb₁_steps, hidxAxL, dagStepsDepths_snoc_last]; rfl
                    have hd_curL : (dagStepsDepths b₂.steps).getD idxCurL 0 ≤
                        (dagStepsDepths b.steps).getD jL 0 + 1 := by
                      rw [hb₂_steps, hidxCurL, dagStepsDepths_snoc_last]
                      dsimp only [dagStepDepth]
                      rw [hb₁_steps, dagStepsDepths_snoc_getD _ _ _ hjL_lt, ← hb₁_steps, hd_axL]
                      omega
                    have hd_axR : (dagStepsDepths b₃.steps).getD idxAxR 0 = 0 := by
                      rw [hb₃_steps, hidxAxR, dagStepsDepths_snoc_last]; rfl
                    have hd_curR : (dagStepsDepths b₄.steps).getD idxCurR 0 ≤
                        (dagStepsDepths b.steps).getD jR 0 + 1 := by
                      rw [hb₄_steps, hidxCurR, dagStepsDepths_snoc_last]
                      dsimp only [dagStepDepth]
                      have h1 : (dagStepsDepths b₃.steps).getD jR 0 = (dagStepsDepths b.steps).getD jR 0 := by
                        rw [hb₃_steps, dagStepsDepths_snoc_getD _ _ _ (by omega),
                          hb₂_steps, dagStepsDepths_snoc_getD _ _ _ (by omega),
                          hb₁_steps, dagStepsDepths_snoc_getD _ _ _ hjR_lt]
                      rw [h1, hd_axR]
                      omega
                    have hd_axPN : (dagStepsDepths b₅.steps).getD idxPN 0 = 0 := by
                      rw [hb₅_steps, hidxPN, dagStepsDepths_snoc_last]; rfl
                    have hd_curMid : (dagStepsDepths b₆.steps).getD idxMid 0 ≤
                        (dagStepsDepths b.steps).getD jL 0 + 2 := by
                      rw [hb₆_steps, hidxMid, dagStepsDepths_snoc_last]
                      dsimp only [dagStepDepth]
                      have h1 : (dagStepsDepths b₅.steps).getD idxCurL 0 =
                          (dagStepsDepths b₂.steps).getD idxCurL 0 := by
                        rw [hb₅_steps, dagStepsDepths_snoc_getD _ _ _ (by omega),
                          hb₄_steps, dagStepsDepths_snoc_getD _ _ _ (by omega),
                          hb₃_steps, dagStepsDepths_snoc_getD _ _ _ (by omega)]
                      rw [h1, hd_axPN]
                      omega
                    have hd_curMerged : (dagStepsDepths b₇.steps).getD idxMerged 0 ≤
                        max ((dagStepsDepths b.steps).getD jL 0)
                          ((dagStepsDepths b.steps).getD jR 0) + 3 := by
                      rw [hb₇_steps, hidxMerged, dagStepsDepths_snoc_last]
                      dsimp only [dagStepDepth]
                      have h1 : (dagStepsDepths b₆.steps).getD idxCurR 0 =
                          (dagStepsDepths b₄.steps).getD idxCurR 0 := by
                        rw [hb₆_steps, dagStepsDepths_snoc_getD _ _ _ (by omega),
                          hb₅_steps, dagStepsDepths_snoc_getD _ _ _ (by omega)]
                      rw [h1]
                      omega
                    have hd_step : (dagStepsDepths π.steps).getD k 0 =
                        max ((dagStepsDepths π.steps).getD iL 0)
                          ((dagStepsDepths π.steps).getD iR 0) + 1 := by
                      have hd' : (dagStepsDepths π.steps).getD k 0 =
                          dagStepDepth (dagStepsDepths (π.steps.take k)) s := hs_depth
                      rw [hd', hs_eq]; dsimp only [dagStepDepth]
                      rw [dagStepsDepths_take_getD π.steps k iL hiL_lt hk,
                        dagStepsDepths_take_getD π.steps k iR hiR_lt hk]
                    have hd_max_b : max ((dagStepsDepths b.steps).getD jL 0)
                        ((dagStepsDepths b.steps).getD jR 0) ≤
                        (2 * W + 12) * (dagStepsDepths π.steps).getD k 0 := by
                      have hdL : (dagStepsDepths b.steps).getD jL 0 ≤
                          (2 * W + 12) * ((dagStepsDepths π.steps).getD iL 0 + 1) := hd iL hiL_lt
                      have hdR : (dagStepsDepths b.steps).getD jR 0 ≤
                          (2 * W + 12) * ((dagStepsDepths π.steps).getD iR 0 + 1) := hd iR hiR_lt
                      have hmL : (dagStepsDepths π.steps).getD iL 0 + 1 ≤
                          (dagStepsDepths π.steps).getD k 0 := by omega
                      have hmR : (dagStepsDepths π.steps).getD iR 0 + 1 ≤
                          (dagStepsDepths π.steps).getD k 0 := by omega
                      have hmL2 : (2 * W + 12) * ((dagStepsDepths π.steps).getD iL 0 + 1) ≤
                          (2 * W + 12) * (dagStepsDepths π.steps).getD k 0 :=
                        Nat.mul_le_mul_left _ hmL
                      have hmR2 : (2 * W + 12) * ((dagStepsDepths π.steps).getD iR 0 + 1) ≤
                          (2 * W + 12) * (dagStepsDepths π.steps).getD k 0 :=
                        Nat.mul_le_mul_left _ hmR
                      omega
                    have hmono_all : ∀ (i : Nat) (cl : Clause (brNumVars n)),
                        b.clauses[i]? = some cl → b₈.clauses[i]? = some cl :=
                      fun i cl hcl =>
                        hmono₈ i cl (hmono₇ i cl (hmono₆ i cl (hmono₅ i cl
                          (hmono₄ i cl (hmono₃ i cl (hmono₂ i cl (hmono₁ i cl hcl)))))))
                    have hget_out : (idxMap ++ [out]).getD k 0 = out := by
                      rw [← hlen]; exact list_getD_append_right_singleton idxMap out 0
                    refine ⟨b₈, idxMap ++ [out], by simp [hlen], by rw [Nat.succ_mul]; omega,
                      by omega, ?_, ?_⟩
                    · intro j hj
                      by_cases hjk : j < k
                      · rw [list_getD_append_left idxMap [out] 0 (by omega)]
                        exact hmono_all _ _ (hcl j hjk)
                      · have hjEq : j = k := by omega
                        subst j
                        rw [hget_out]
                        have hcl_eq : (π.steps[k]'hklt).clause = c := by
                          change s.clause = c; rw [hs_eq]; rfl
                        change b₈.clauses[out]? = some (tauClause (π.steps[k]'hklt).clause)
                        rw [hcl_eq]; exact hget₈
                    · intro j hj
                      by_cases hjk : j < k
                      · have hlt_j : idxMap.getD j 0 < b.steps.length :=
                          dagResBuilder_idx_lt b (hcl j hjk)
                        rw [list_getD_append_left idxMap [out] 0 (by omega),
                          hk₈ _ (by omega),
                          hb₇_steps, dagStepsDepths_snoc_getD _ _ _ (by omega),
                          hb₆_steps, dagStepsDepths_snoc_getD _ _ _ (by omega),
                          hb₅_steps, dagStepsDepths_snoc_getD _ _ _ (by omega),
                          hb₄_steps, dagStepsDepths_snoc_getD _ _ _ (by omega),
                          hb₃_steps, dagStepsDepths_snoc_getD _ _ _ (by omega),
                          hb₂_steps, dagStepsDepths_snoc_getD _ _ _ (by omega),
                          hb₁_steps, dagStepsDepths_snoc_getD _ _ _ hlt_j]
                        exact hd j hjk
                      · have hjEq : j = k := by omega
                        subst j
                        rw [hget_out]
                        calc (dagStepsDepths b₈.steps).getD out 0
                            ≤ (dagStepsDepths b₇.steps).getD idxMerged 0 + todo.length + 1 := hd₈
                          _ ≤ (2 * W + 12) * (dagStepsDepths π.steps).getD k 0 + 3 +
                              (2 * W + 2) + 1 := by omega
                          _ ≤ (2 * W + 12) * (dagStepsDepths π.steps).getD k 0 + (2 * W + 12) := by
                              omega
                          _ = (2 * W + 12) * ((dagStepsDepths π.steps).getD k 0 + 1) := by ring
  obtain ⟨bLast, idxMap, hlen, hsz, hwid, hcl, hd⟩ := buildPrefix π.steps.length (Nat.le_refl _)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let kLast := π.steps.length - 1
  have hkLast_lt : kLast < π.steps.length := Nat.sub_lt hpos Nat.one_pos
  have hlast_clause : (π.steps[kLast]'hkLast_lt).clause = [] := by
    have heq := π.last_nil
    rw [List.getLast_eq_getElem π.nonempty] at heq
    exact heq
  let jLast := idxMap.getD kLast 0
  have hjLast_get : bLast.clauses[jLast]? = some [] := by
    have h := hcl kLast hkLast_lt
    rwa [hlast_clause, tauClause_nil] at h
  obtain ⟨⟨bFin, outFin⟩, hbFin_steps, houtFin, _, hgetFin⟩ :=
    pushWeakenStep bLast jLast [] [] hjLast_get (fun _ h => by cases h)
  dsimp only at hbFin_steps houtFin hgetFin
  have hne_fin : bFin.steps ≠ [] := by
    intro hnil
    have hl : bFin.steps.length = bLast.steps.length + 1 := by
      rw [hbFin_steps, List.length_append, List.length_singleton]
    rw [hnil, List.length_nil] at hl
    omega
  have hlast_fin : bFin.steps.getLast hne_fin = .weaken jLast [] := by
    have hgl := List.getLast_eq_getElem hne_fin
    rw [hgl]; simp [hbFin_steps]
  let π' : DAGResProof (brCNF n) :=
    { steps := bFin.steps
      valid := bFin.valid
      nonempty := hne_fin
      last_nil := by rw [hlast_fin]; rfl }
  have hπ'_width : π'.width ≤ 2 * W + 5 := by
    show dagStepsWidth bFin.steps ≤ 2 * W + 5
    rw [hbFin_steps, dagStepsWidth_snoc]
    dsimp only [DAGResStep.clause]
    have hcw0 : clauseWidth ([] : Clause (brNumVars n)) ≤ 0 := by simp [clauseWidth, dedupLits]
    omega
  have hπ'_size : π'.size ≤ (4 * W + 25) * π.size := by
    show bFin.steps.length ≤ (4 * W + 25) * π.steps.length
    have hl : bFin.steps.length = bLast.steps.length + 1 := by
      rw [hbFin_steps, List.length_append, List.length_singleton]
    calc bFin.steps.length
        ≤ π.steps.length * (4 * W + 24) + 1 := by omega
      _ ≤ π.steps.length * (4 * W + 24) + π.steps.length := by omega
      _ = (4 * W + 25) * π.steps.length := by ring
  have hdepth_kLast : (dagStepsDepths π.steps).getD kLast 0 ≤ π.depth := by
    have hpos_d : 0 < (dagStepsDepths π.steps).length := by
      rw [dagStepsDepths_length]; exact hpos
    have hlast_eq : π.depth = (dagStepsDepths π.steps).getD kLast 0 := by
      show (dagStepsDepths π.steps).getLastD 0 = (dagStepsDepths π.steps).getD kLast 0
      rw [getLastD_eq_getElem_of_pos _ 0 hpos_d, List.getD_eq_getElem _ 0 (by
        rw [dagStepsDepths_length]; exact hkLast_lt)]
      simp only [kLast, dagStepsDepths_length]
    omega
  have hπ'_depth : π'.depth ≤ (2 * W + 13) * (π.depth + 1) := by
    show (dagStepsDepths bFin.steps).getLastD 0 ≤ (2 * W + 13) * (π.depth + 1)
    rw [hbFin_steps, dagStepsDepths_snoc_getLastD]
    dsimp only [dagStepDepth]
    have hd_jLast : (dagStepsDepths bLast.steps).getD jLast 0 ≤
        (2 * W + 12) * ((dagStepsDepths π.steps).getD kLast 0 + 1) := hd kLast hkLast_lt
    calc (dagStepsDepths bLast.steps).getD jLast 0 + 1
        ≤ (2 * W + 12) * ((dagStepsDepths π.steps).getD kLast 0 + 1) + 1 := Nat.succ_le_succ hd_jLast
      _ ≤ (2 * W + 12) * (π.depth + 1) + (π.depth + 1) := by
          have : (2 * W + 12) * ((dagStepsDepths π.steps).getD kLast 0 + 1) ≤
              (2 * W + 12) * (π.depth + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
      _ = (2 * W + 13) * (π.depth + 1) := by ring
  exact ⟨π', hπ'_width, hπ'_size, hπ'_depth⟩
