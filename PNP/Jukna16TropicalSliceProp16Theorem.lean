/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import PNP.MonotoneAlgebraicCore
import PNP.TropicalSemiringNonSubtractionCore
import PNP.JerrumSnirMonotoneSeparations
import PNP.Jukna16MonotoneCountingCore
import PNP.Jukna16IsolPerLowerBoundTheorem

/-!
# Tropical Min-Degree Pruning & `Proposition 16` Separation (Jukna '16 §4.2, `[JUK16-0BB]`)

This module formalizes the self-contained tropical `{min, +}` lower bound for `Isol'_m` and the
incomparability separation (`Proposition 16`) between tropical complexity `T(f)` and monotone
counting complexity `C_{0/1}(f)` from Stasys Jukna, *Lower Bounds for Monotone Counting Circuits*
(`https://eccc.weizmann.ac.il/report/2014/169/`, `https://arxiv.org/abs/1502.01865`,
*Discrete Appl. Math.* **211** (2016), `https://doi.org/10.1016/j.dam.2016.04.024`):

1. **Inline Min-Degree Tropical AST Pruning (`[JUK16-0BB]`, `Section 1`):**
   - Defines constructive formal tropical polynomial expansion (`tropTerms` over `Monomial N × Nat`)
     and min-degree tracking (`minDegTropWire`, `minDegTropGates`) for `TropPolyCirc N`.
   - Defines `pruneMinDegTropCirc : TropPolyCirc N → TropPolyCirc N` (`C ↦ C'`, preserving `.size`
     and `.WellFormed`), proving exact gate-by-gate retention of minimum-degree terms without
     invoking external results `[10, 13]`.
   - Embeds `TropPolyCirc N` into `MonotoneAlgCirc N` (`tropToAlgCirc`) and exposes a bridge
     `tropCircToPolyCirc` from matrix `PNP.TropicalSemiring.TropCirc`.

2. **Tropical `Isol'_m` Lower Bound, `K_{2,2}` Witnesses, & `Proposition 16` (`Section 2`):**
   - Proves directly from `C.ComputesTrop (isolPrimeLinPoly m)` (`m ≥ 2`) via scaling `a(t)`,
     witness test `a_S`, and permutation test `a_σ` that `minDeg(C) = m` and
     `polySup (tropToAlgCirc (pruneMinDegTropCirc C)).formalPoly = polySup (Per_m)`, yielding
     `2 ^ ((m + 2) / 3) ≤ tropicalComplexity (isolPrimeLinPoly m)` via `jukna16_theorem8_approx`.
   - Gives a concrete `K_{2,2}` positive min-degree slice extracting `{ {0, 3}, {1, 2} }` (`Per_2`)
     and a concrete negative control rejecting `2 * x₀` at `![1, 3, 3, 3]` (`2 < 4`).
   - Proves **Proposition 16** (`jukna16_prop16_tropical_vs_counting_incomparable`):
     `T(Per_m + ∑ x_{ij}) ≤ m^2` vs `C_{0/1}(Per_m + ∑ x_{ij}) ≥ 2 ^ ((m + 2) / 3)` (`m ≥ 4`),
     while `C_{0/1}(lin(Isol'_m)) ≤ 2 * m^2` vs `T(lin(Isol'_m)) ≥ 2 ^ ((m + 2) / 3)` (`m ≥ 2`),
     paired with `PNP.TropicalSemiring.tropical_vs_ring_subtraction_contrast`.
-/

namespace PNP.Jukna16TropicalSliceProp16Theorem

open scoped BigOperators
open PNP.MonotoneAlgebraicCore
open PNP.TropicalSemiring
open PNP.JerrumSnirMonotoneSeparations
open PNP.Jukna16MonotoneCountingCore
open PNP.Jukna16IsolPerLowerBoundTheorem

/-! ## Section 1: Inline Min-Degree Tropical AST Pruning `[JUK16-0BB]` & `TropCirc` Bridge -/

/-- Tropical addition on optional minimum degrees (`min` with `none` = `+∞`). -/
def tropMinOpt : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

/-- Tropical multiplication on optional minimum degrees (`+` with `none` = `+∞` absorbing). -/
def tropAddOpt : Option Nat → Option Nat → Option Nat
  | none, _ => none
  | _, none => none
  | some a, some b => some (a + b)

/-- Minimum total degree of a `TropPolyWire N` given precomputed gate minimum degrees. -/
def minDegTropWire {N : Nat} (degs : List (Option Nat)) : TropPolyWire N → Option Nat
  | .const _ => some 0
  | .top => none
  | .var _ => some 1
  | .gate idx => degs.getD idx none

/-- Minimum total degree of a `TropPolyGate N`. -/
def minDegTropGate {N : Nat} (degs : List (Option Nat)) : TropPolyGate N → Option Nat
  | .add l r => tropMinOpt (minDegTropWire degs l) (minDegTropWire degs r)
  | .mul l r => tropAddOpt (minDegTropWire degs l) (minDegTropWire degs r)

/-- Sequentially compute minimum degrees of all gates in a `TropPolyCirc N`. -/
def minDegTropGates {N : Nat} (gs : List (TropPolyGate N)) (acc : List (Option Nat)) :
    List (Option Nat) :=
  gs.foldl (fun degs g => degs ++ [minDegTropGate degs g]) acc

/-- Prune higher-degree `add` branches of a `TropPolyGate N` to `.top` (`+∞`). -/
def pruneMinDegTropGate {N : Nat} (degs : List (Option Nat)) :
    TropPolyGate N → TropPolyGate N
  | .add l r =>
      match minDegTropWire degs l, minDegTropWire degs r with
      | none, _ => .add .top r
      | _, none => .add l .top
      | some dl, some dr =>
          if dl < dr then .add l .top
          else if dr < dl then .add .top r
          else .add l r
  | .mul l r => .mul l r

/-- Constructive `[JUK16-0BB]` min-degree pruning `C ↦ C'` of a tropical `{min, +}` circuit. -/
def pruneMinDegTropCirc {N : Nat} (C : TropPolyCirc N) : TropPolyCirc N where
  gates := C.gates.map (pruneMinDegTropGate (minDegTropGates C.gates []))
  output := C.output

/-- `pruneMinDegTropCirc C` preserves gate count exactly (`C'.size = C.size`). -/
@[simp]
theorem pruneMinDegTropCirc_size {N : Nat} (C : TropPolyCirc N) :
    (pruneMinDegTropCirc C).size = C.size := by
  simp [pruneMinDegTropCirc, TropPolyCirc.size]

private theorem pruneMinDegTropGate_valid {N : Nat} (degs : List (Option Nat))
    {i : Nat} {g : TropPolyGate N} (hg : g.valid i = true) :
    (pruneMinDegTropGate degs g).valid i = true := by
  cases g with
  | mul l r => simpa [pruneMinDegTropGate] using hg
  | add l r =>
      simp only [TropPolyGate.valid, Bool.and_eq_true] at hg
      unfold pruneMinDegTropGate
      dsimp only
      cases minDegTropWire degs l with
      | none =>
          dsimp only
          simp only [TropPolyGate.valid, Bool.and_eq_true]
          exact ⟨rfl, hg.2⟩
      | some dl =>
          cases minDegTropWire degs r with
          | none =>
              dsimp only
              simp only [TropPolyGate.valid, Bool.and_eq_true]
              exact ⟨hg.1, rfl⟩
          | some dr =>
              dsimp only
              split_ifs <;> simp only [TropPolyGate.valid, Bool.and_eq_true]
              · exact ⟨hg.1, rfl⟩
              · exact ⟨rfl, hg.2⟩
              · exact hg

/-- `pruneMinDegTropCirc` preserves `TropPolyCirc.WellFormed`. -/
theorem pruneMinDegTropCirc_wf {N : Nat} {C : TropPolyCirc N} (hWF : C.WellFormed) :
    (pruneMinDegTropCirc C).WellFormed := by
  refine ⟨?_, fun i hi => ?_⟩
  · simpa [pruneMinDegTropCirc] using hWF.1
  · simp only [pruneMinDegTropCirc, List.length_map] at hi ⊢
    rw [List.getElem_map]
    exact pruneMinDegTropGate_valid _ (hWF.2 i hi)

/-- Evaluate a list of tropical monomial-plus-constant pairs `(m, c)` (`c + ⟨m, a⟩`). -/
def tropEvalTerms {N : Nat} (ts : List (Monomial N × Nat)) (a : Fin N → Nat) : TropInt :=
  ts.foldl
    (fun acc mc => tropAdd acc (.finite ((mc.2 + ∑ i : Fin N, mc.1.exp i * a i : Nat) : ℤ)))
    .top

/-- Expand a `TropPolyWire N` to its list of `(monomial, additiveConst)` pairs. -/
def tropWireTerms {N : Nat} (tss : List (List (Monomial N × Nat))) :
    TropPolyWire N → List (Monomial N × Nat)
  | .const c => [(0, c)]
  | .top => []
  | .var i => [(Monomial.single i, 0)]
  | .gate idx => tss.getD idx []

/-- Expand a `TropPolyGate N` to its list of `(monomial, additiveConst)` pairs. -/
def tropGateTerms {N : Nat} (tss : List (List (Monomial N × Nat))) :
    TropPolyGate N → List (Monomial N × Nat)
  | .add l r => tropWireTerms tss l ++ tropWireTerms tss r
  | .mul l r =>
      (tropWireTerms tss l).flatMap fun mc₁ =>
        (tropWireTerms tss r).map fun mc₂ => (mc₁.1 + mc₂.1, mc₁.2 + mc₂.2)

/-- Sequentially expand all gates of a `TropPolyCirc N` to term lists. -/
def evalTropGatesTerms {N : Nat} (gs : List (TropPolyGate N))
    (acc : List (List (Monomial N × Nat))) : List (List (Monomial N × Nat)) :=
  gs.foldl (fun tss g => tss ++ [tropGateTerms tss g]) acc

/-- Output term list of a `TropPolyCirc N`. -/
def tropCircTerms {N : Nat} (C : TropPolyCirc N) : List (Monomial N × Nat) :=
  tropWireTerms (evalTropGatesTerms C.gates []) C.output

private theorem foldl_tropAdd_init_local {α : Type*} (f : α → TropInt) :
    ∀ (xs : List α) (init : TropInt),
      xs.foldl (fun acc x => tropAdd acc (f x)) init =
        tropAdd init (xs.foldl (fun acc x => tropAdd acc (f x)) .top)
  | [], _ => by simp
  | x :: xs, init => by
      simp only [List.foldl_cons, top_tropAdd]
      rw [foldl_tropAdd_init_local f xs (tropAdd init (f x)),
        foldl_tropAdd_init_local f xs (f x), tropAdd_assoc]

private theorem tropEvalTerms_append {N : Nat} (ts₁ ts₂ : List (Monomial N × Nat))
    (a : Fin N → Nat) :
    tropEvalTerms (ts₁ ++ ts₂) a = tropAdd (tropEvalTerms ts₁ a) (tropEvalTerms ts₂ a) := by
  unfold tropEvalTerms
  rw [List.foldl_append]
  exact foldl_tropAdd_init_local _ ts₂ _

private theorem tropEvalTerms_map_mul {N : Nat} (mc₁ : Monomial N × Nat)
    (ts₂ : List (Monomial N × Nat)) (a : Fin N → Nat) :
    tropEvalTerms (ts₂.map fun mc₂ => (mc₁.1 + mc₂.1, mc₁.2 + mc₂.2)) a =
      tropMul (.finite ((mc₁.2 + ∑ i : Fin N, mc₁.1.exp i * a i : Nat) : ℤ))
        (tropEvalTerms ts₂ a) := by
  induction ts₂ with
  | nil => simp [tropEvalTerms]
  | cons mc₂ rest ih =>
      unfold tropEvalTerms at ih ⊢
      simp only [List.map_cons, List.foldl_cons, top_tropAdd] at ih ⊢
      rw [foldl_tropAdd_init_local _ (rest.map _), foldl_tropAdd_init_local _ rest,
        ih, tropMul_tropAdd]
      congr 1
      have hsum : (mc₁.2 + mc₂.2) + ∑ i : Fin N, (mc₁.1 + mc₂.1).exp i * a i =
          (mc₁.2 + ∑ i : Fin N, mc₁.1.exp i * a i) +
            (mc₂.2 + ∑ i : Fin N, mc₂.1.exp i * a i) := by
        have hdot : ∑ i : Fin N, (mc₁.1 + mc₂.1).exp i * a i =
            (∑ i : Fin N, mc₁.1.exp i * a i) + (∑ i : Fin N, mc₂.1.exp i * a i) := by
          simp_rw [Monomial.add_exp, add_mul, Finset.sum_add_distrib]
        omega
      simp only [tropMul, hsum, Nat.cast_add]

private theorem tropEvalTerms_flatMap_mul {N : Nat}
    (ts₁ ts₂ : List (Monomial N × Nat)) (a : Fin N → Nat) :
    tropEvalTerms (ts₁.flatMap fun mc₁ =>
        ts₂.map fun mc₂ => (mc₁.1 + mc₂.1, mc₁.2 + mc₂.2)) a =
      tropMul (tropEvalTerms ts₁ a) (tropEvalTerms ts₂ a) := by
  induction ts₁ with
  | nil => simp [tropEvalTerms]
  | cons mc₁ rest ih =>
      simp only [List.flatMap_cons]
      rw [tropEvalTerms_append, tropEvalTerms_map_mul, ih]
      have hfold : tropEvalTerms (mc₁ :: rest) a =
          tropAdd (.finite ((mc₁.2 + ∑ i : Fin N, mc₁.1.exp i * a i : Nat) : ℤ))
            (tropEvalTerms rest a) := by
        unfold tropEvalTerms
        simp only [List.foldl_cons, top_tropAdd]
        exact foldl_tropAdd_init_local _ rest _
      rw [hfold, tropAdd_tropMul]

private theorem evalTropGatesTerms_map_eval {N : Nat} (a : Fin N → Nat) :
    ∀ (gs : List (TropPolyGate N)) (acc : List (List (Monomial N × Nat))),
      (evalTropGatesTerms gs acc).map (fun ts => tropEvalTerms ts a) =
        evalTropPolyGates (fun j => .finite (a j : ℤ)) gs
          (acc.map (fun ts => tropEvalTerms ts a))
  | [], acc => rfl
  | g :: gs, acc => by
      change (evalTropGatesTerms gs (acc ++ [tropGateTerms acc g])).map
          (fun ts => tropEvalTerms ts a) =
        evalTropPolyGates (fun j => .finite (a j : ℤ)) gs
          (acc.map (fun ts => tropEvalTerms ts a) ++
            [g.eval (fun j => .finite (a j : ℤ)) (acc.map (fun ts => tropEvalTerms ts a))])
      have hwire : ∀ w : TropPolyWire N,
          tropEvalTerms (tropWireTerms acc w) a =
            w.eval (fun j => .finite (a j : ℤ)) (acc.map (fun ts => tropEvalTerms ts a)) := by
        intro w
        cases w with
        | const c => simp [tropWireTerms, tropEvalTerms, TropPolyWire.eval]
        | top => simp [tropWireTerms, tropEvalTerms, TropPolyWire.eval]
        | var i => simp [tropWireTerms, tropEvalTerms, TropPolyWire.eval]
        | gate idx =>
            simp only [tropWireTerms, TropPolyWire.eval, List.getD_eq_getElem?_getD,
              List.getElem?_map]
            cases acc[idx]? with
            | none => simp [tropEvalTerms]
            | some ts => rfl
      have hg : tropEvalTerms (tropGateTerms acc g) a =
          g.eval (fun j => .finite (a j : ℤ)) (acc.map (fun ts => tropEvalTerms ts a)) := by
        cases g with
        | add l r =>
            simp only [tropGateTerms, TropPolyGate.eval]
            rw [tropEvalTerms_append, hwire l, hwire r]
        | mul l r =>
            simp only [tropGateTerms, TropPolyGate.eval]
            rw [tropEvalTerms_flatMap_mul, hwire l, hwire r]
      rw [evalTropGatesTerms_map_eval a gs (acc ++ [tropGateTerms acc g]), List.map_append,
        List.map_singleton, hg]

/-- `tropEvalTerms (tropCircTerms C) a = C.eval a` for every circuit `C` and input `a`. -/
theorem tropEvalTerms_circ {N : Nat} (C : TropPolyCirc N) (a : Fin N → Nat) :
    tropEvalTerms (tropCircTerms C) a = C.eval a := by
  unfold tropCircTerms TropPolyCirc.eval
  have hm := evalTropGatesTerms_map_eval a C.gates []
  simp only [List.map_nil] at hm
  have hwire : ∀ w : TropPolyWire N,
      tropEvalTerms (tropWireTerms (evalTropGatesTerms C.gates []) w) a =
        w.eval (fun j => .finite (a j : ℤ))
          (evalTropPolyGates (fun j => .finite (a j : ℤ)) C.gates []) := by
    intro w
    cases w with
    | const c => simp [tropWireTerms, tropEvalTerms, TropPolyWire.eval]
    | top => simp [tropWireTerms, tropEvalTerms, TropPolyWire.eval]
    | var i => simp [tropWireTerms, tropEvalTerms, TropPolyWire.eval]
    | gate idx =>
        let l := evalTropGatesTerms C.gates []
        change tropEvalTerms (l.getD idx []) a =
          (evalTropPolyGates (fun j => .finite (a j : ℤ)) C.gates []).getD idx .top
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← hm, List.getElem?_map]
        cases l[idx]? with
        | none => simp [tropEvalTerms]
        | some ts => rfl
  dsimp only
  exact hwire C.output

/-- For any `(m, c) ∈ ts`, `tropEvalTerms ts a ≤ .finite (c + ⟨m, a⟩)`. -/
theorem tropEvalTerms_le_mem {N : Nat} {ts : List (Monomial N × Nat)} {mc : Monomial N × Nat}
    (hmc : mc ∈ ts) (a : Fin N → Nat) :
    tropLe (tropEvalTerms ts a)
      (.finite ((mc.2 + ∑ i : Fin N, mc.1.exp i * a i : Nat) : ℤ)) := by
  unfold tropEvalTerms
  induction ts with
  | nil => cases hmc
  | cons x xs ih =>
      simp only [List.foldl_cons, top_tropAdd]
      rw [foldl_tropAdd_init_local]
      rcases List.mem_cons.mp hmc with rfl | hxs
      · exact tropAdd_le_left _ _
      · exact tropLe_trans (tropAdd_le_right _ _) (ih hxs)

/-- When `ts ≠ []`, `tropEvalTerms ts a` is attained by some `(m, c) ∈ ts`. -/
theorem tropEvalTerms_exists_min {N : Nat} {ts : List (Monomial N × Nat)} (hne : ts ≠ [])
    (a : Fin N → Nat) :
    ∃ mc ∈ ts, tropEvalTerms ts a =
      .finite ((mc.2 + ∑ i : Fin N, mc.1.exp i * a i : Nat) : ℤ) := by
  let f : Monomial N × Nat → TropInt :=
    fun k => .finite ((k.2 + ∑ i : Fin N, k.1.exp i * a i : Nat) : ℤ)
  unfold tropEvalTerms
  induction ts with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
      cases xs with
      | nil => exact ⟨x, List.mem_cons_self, by simp⟩
      | cons y ys =>
          obtain ⟨m, hm, heq⟩ := ih (List.cons_ne_nil y ys)
          have hfold : (x :: y :: ys).foldl (fun acc k => tropAdd acc (f k)) .top =
              tropAdd (f x) ((y :: ys).foldl (fun acc k => tropAdd acc (f k)) .top) := by
            rw [List.foldl_cons, top_tropAdd, foldl_tropAdd_init_local f]
          rw [hfold, heq]
          rcases tropLe_total (f x) (f m) with h | h
          · refine ⟨x, List.mem_cons_self, tropLe_antisymm (tropAdd_le_left _ _)
              ((tropLe_tropAdd_iff _ _ _).mpr ⟨tropLe_refl _, h⟩)⟩
          · refine ⟨m, List.mem_cons_of_mem x hm, tropLe_antisymm (tropAdd_le_right _ _)
              ((tropLe_tropAdd_iff _ _ _).mpr ⟨h, tropLe_refl _⟩)⟩

private def MinDegTermsInv {N : Nat} (degs : List (Option Nat))
    (tss : List (List (Monomial N × Nat))) : Prop :=
  degs.length = tss.length ∧
    ∀ idx : Nat,
      (tss.getD idx [] = [] ↔ degs.getD idx none = none) ∧
      (∀ d : Nat, degs.getD idx none = some d →
        (∀ mc ∈ tss.getD idx [], d ≤ mc.1.degree) ∧
        (∃ mc ∈ tss.getD idx [], mc.1.degree = d))

private theorem minDegWire_of_inv {N : Nat} {degs : List (Option Nat)}
    {tss : List (List (Monomial N × Nat))} (hinv : MinDegTermsInv degs tss)
    (w : TropPolyWire N) :
    (tropWireTerms tss w = [] ↔ minDegTropWire degs w = none) ∧
    (∀ d : Nat, minDegTropWire degs w = some d →
      (∀ mc ∈ tropWireTerms tss w, d ≤ mc.1.degree) ∧
      (∃ mc ∈ tropWireTerms tss w, mc.1.degree = d)) := by
  cases w with
  | const c =>
      refine ⟨by simp [tropWireTerms, minDegTropWire], fun d hd => ?_⟩
      cases hd
      exact ⟨fun mc hmc => by rcases List.mem_singleton.mp hmc with rfl; simp,
        ⟨(0, c), List.mem_singleton.mpr rfl, by simp⟩⟩
  | top =>
      refine ⟨by simp [tropWireTerms, minDegTropWire], fun _ hd => by cases hd⟩
  | var i =>
      refine ⟨by simp [tropWireTerms, minDegTropWire], fun d hd => ?_⟩
      cases hd
      refine ⟨fun mc hmc => by rcases List.mem_singleton.mp hmc with rfl; simp,
        ⟨(Monomial.single i, 0), List.mem_singleton.mpr rfl, by simp⟩⟩
  | gate idx => exact hinv.2 idx

private theorem minDegTropGates_inv {N : Nat} :
    ∀ (gs : List (TropPolyGate N)) (degs : List (Option Nat))
      (tss : List (List (Monomial N × Nat))),
      MinDegTermsInv degs tss →
      MinDegTermsInv (minDegTropGates gs degs) (evalTropGatesTerms gs tss)
  | [], degs, tss, h => h
  | g :: gs, degs, tss, h => by
      apply minDegTropGates_inv gs (degs ++ [minDegTropGate degs g]) (tss ++ [tropGateTerms tss g])
      refine ⟨by simp [h.1], fun idx => ?_⟩
      by_cases hlt : idx < degs.length
      · have hlt' : idx < tss.length := h.1 ▸ hlt
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
          List.getElem?_append_left hlt']
        simpa [List.getD_eq_getElem?_getD] using h.2 idx
      · by_cases heq : idx = degs.length
        · subst heq
          have hdegs : (degs ++ [minDegTropGate degs g]).getD degs.length none =
              minDegTropGate degs g := by simp [List.getD_eq_getElem?_getD]
          have htss : (tss ++ [tropGateTerms tss g]).getD degs.length [] =
              tropGateTerms tss g := by
            simp only [List.getD_eq_getElem?_getD, h.1, List.getElem?_append_right (le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hdegs, htss]
          cases g with
          | add l r =>
              have hl := minDegWire_of_inv h l
              have hr := minDegWire_of_inv h r
              dsimp only [tropGateTerms, minDegTropGate]
              cases hdl : minDegTropWire degs l with
              | none =>
                  have hel := hl.1.mpr hdl
                  cases hdr : minDegTropWire degs r with
                  | none =>
                      have her := hr.1.mpr hdr
                      simp [tropMinOpt, hel, her]
                  | some dr =>
                      have hnr : tropWireTerms tss r ≠ [] := fun h0 => by
                        have := hr.1.mp h0; rw [hdr] at this; cases this
                      refine ⟨by simp [tropMinOpt, hnr], fun d hd => ?_⟩
                      have : dr = d := Option.some.inj (by simpa [tropMinOpt] using hd)
                      subst this
                      obtain ⟨mcr, hmcr, hdr_eq⟩ := (hr.2 dr hdr).2
                      exact ⟨fun mc hmc => by
                        simp only [hel, List.nil_append] at hmc
                        exact (hr.2 dr hdr).1 mc hmc,
                        ⟨mcr, by simp [hel, hmcr], hdr_eq⟩⟩
              | some dl =>
                  have hnl : tropWireTerms tss l ≠ [] := fun h0 => by
                    have := hl.1.mp h0; rw [hdl] at this; cases this
                  cases hdr : minDegTropWire degs r with
                  | none =>
                      have her := hr.1.mpr hdr
                      refine ⟨by simp [tropMinOpt, hnl], fun d hd => ?_⟩
                      have : dl = d := Option.some.inj (by simpa [tropMinOpt] using hd)
                      subst this
                      obtain ⟨mcl, hmcl, hdl_eq⟩ := (hl.2 dl hdl).2
                      exact ⟨fun mc hmc => by
                        simp only [her, List.append_nil] at hmc
                        exact (hl.2 dl hdl).1 mc hmc,
                        ⟨mcl, by simp [her, hmcl], hdl_eq⟩⟩
                  | some dr =>
                      refine ⟨by simp [tropMinOpt, hnl], fun d hd => ?_⟩
                      have : min dl dr = d := Option.some.inj (by simpa [tropMinOpt] using hd)
                      subst this
                      constructor
                      · intro mc hmc
                        rcases List.mem_append.mp hmc with h1 | h2
                        · exact le_trans (min_le_left _ _) ((hl.2 dl hdl).1 mc h1)
                        · exact le_trans (min_le_right _ _) ((hr.2 dr hdr).1 mc h2)
                      · by_cases hle : dl ≤ dr
                        · rw [min_eq_left hle]
                          obtain ⟨mcl, hmcl, hdl_eq⟩ := (hl.2 dl hdl).2
                          exact ⟨mcl, List.mem_append_left _ hmcl, hdl_eq⟩
                        · rw [min_eq_right (le_of_not_ge hle)]
                          obtain ⟨mcr, hmcr, hdr_eq⟩ := (hr.2 dr hdr).2
                          exact ⟨mcr, List.mem_append_right _ hmcr, hdr_eq⟩
          | mul l r =>
              have hl := minDegWire_of_inv h l
              have hr := minDegWire_of_inv h r
              dsimp only [tropGateTerms, minDegTropGate]
              cases hdl : minDegTropWire degs l with
              | none =>
                  have hel := hl.1.mpr hdl
                  simp [hel, tropAddOpt]
              | some dl =>
                  have hnl : tropWireTerms tss l ≠ [] := fun h0 => by
                    have := hl.1.mp h0; rw [hdl] at this; cases this
                  cases hdr : minDegTropWire degs r with
                  | none =>
                      have her := hr.1.mpr hdr
                      simp [her, tropAddOpt]
                  | some dr =>
                      obtain ⟨mcl, hmcl, hdl_eq⟩ := (hl.2 dl hdl).2
                      obtain ⟨mcr, hmcr, hdr_eq⟩ := (hr.2 dr hdr).2
                      have hne_mul : ((tropWireTerms tss l).flatMap fun mc₁ =>
                          (tropWireTerms tss r).map fun mc₂ => (mc₁.1 + mc₂.1, mc₁.2 + mc₂.2)) ≠ [] :=
                        List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨mcl, hmcl,
                          List.mem_map.mpr ⟨mcr, hmcr, rfl⟩⟩)
                      refine ⟨by simp [tropAddOpt, hne_mul], fun d hd => ?_⟩
                      have : dl + dr = d := Option.some.inj (by simpa [tropAddOpt] using hd)
                      subst this
                      constructor
                      · intro mc hmc
                        obtain ⟨mc₁, h1, hmc'⟩ := List.mem_flatMap.mp hmc
                        obtain ⟨mc₂, h2, rfl⟩ := List.mem_map.mp hmc'
                        have hle1 := (hl.2 dl hdl).1 mc₁ h1
                        have hle2 := (hr.2 dr hdr).1 mc₂ h2
                        dsimp only
                        rw [Monomial.degree_add]
                        omega
                      · refine ⟨(mcl.1 + mcr.1, mcl.2 + mcr.2),
                          List.mem_flatMap.mpr ⟨mcl, hmcl, List.mem_map.mpr ⟨mcr, hmcr, rfl⟩⟩, ?_⟩
                        dsimp only
                        rw [Monomial.degree_add, hdl_eq, hdr_eq]
        · have hlen_eq := h.1
          have hge1 : (degs ++ [minDegTropGate degs g]).length ≤ idx := by simp; omega
          have hge2 : (tss ++ [tropGateTerms tss g]).length ≤ idx := by simp; omega
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none hge1, List.getElem?_eq_none hge2, Option.getD_none]
          exact ⟨by simp, fun _ hd => by cases hd⟩

private theorem minDegTropGates_len {N : Nat} :
    ∀ (gs : List (TropPolyGate N)) (acc : List (Option Nat)),
      (minDegTropGates gs acc).length = acc.length + gs.length
  | [], acc => by simp [minDegTropGates]
  | g :: gs, acc => by
      change (minDegTropGates gs (acc ++ [minDegTropGate acc g])).length = acc.length + (gs.length + 1)
      rw [minDegTropGates_len gs _]; simp; omega

private theorem minDegTropGates_pref {N : Nat} :
    ∀ (gs : List (TropPolyGate N)) (acc : List (Option Nat)) (idx : Nat),
      idx < acc.length → (minDegTropGates gs acc).getD idx none = acc.getD idx none
  | [], _, _, _ => rfl
  | g :: gs, acc, idx, hidx => by
      have hidx' : idx < (acc ++ [minDegTropGate acc g]).length := by simp; omega
      change (minDegTropGates gs (acc ++ [minDegTropGate acc g])).getD idx none = acc.getD idx none
      rw [minDegTropGates_pref gs _ idx hidx', List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]

private theorem evalTropGatesTerms_len {N : Nat} :
    ∀ (gs : List (TropPolyGate N)) (acc : List (List (Monomial N × Nat))),
      (evalTropGatesTerms gs acc).length = acc.length + gs.length
  | [], acc => by simp [evalTropGatesTerms]
  | g :: gs, acc => by
      change (evalTropGatesTerms gs (acc ++ [tropGateTerms acc g])).length = acc.length + (gs.length + 1)
      rw [evalTropGatesTerms_len gs _]; simp; omega

private theorem evalTropGatesTerms_pref {N : Nat} :
    ∀ (gs : List (TropPolyGate N)) (acc : List (List (Monomial N × Nat))) (idx : Nat),
      idx < acc.length → (evalTropGatesTerms gs acc).getD idx [] = acc.getD idx []
  | [], _, _, _ => rfl
  | g :: gs, acc, idx, hidx => by
      have hidx' : idx < (acc ++ [tropGateTerms acc g]).length := by simp; omega
      change (evalTropGatesTerms gs (acc ++ [tropGateTerms acc g])).getD idx [] = acc.getD idx []
      rw [evalTropGatesTerms_pref gs _ idx hidx', List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]

private theorem wire_minDeg_take {N : Nat} (gs : List (TropPolyGate N)) {i : Nat}
    (hi : i < gs.length) {w : TropPolyWire N} (hw : w.valid i = true) :
    minDegTropWire (minDegTropGates (gs.take i) []) w =
      minDegTropWire (minDegTropGates gs []) w := by
  cases w with
  | const _ | top | var _ => rfl
  | gate j =>
      have hj : j < i := of_decide_eq_true hw
      have hlen : (minDegTropGates (gs.take i) []).length = i := by
        rw [minDegTropGates_len, List.length_nil, Nat.zero_add,
          List.length_take_of_le (Nat.le_of_lt hi)]
      have hsplit : gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
      simp only [minDegTropWire]
      conv_rhs => rw [hsplit]
      have hfold : minDegTropGates (gs.take i ++ gs.drop i) [] =
          minDegTropGates (gs.drop i) (minDegTropGates (gs.take i) []) := by
        unfold minDegTropGates; rw [List.foldl_append]
      rw [hfold]
      exact (minDegTropGates_pref (gs.drop i) _ j (by omega)).symm

private theorem wire_terms_take {N : Nat} (gs : List (TropPolyGate N)) {i : Nat}
    (hi : i < gs.length) {w : TropPolyWire N} (hw : w.valid i = true) :
    tropWireTerms (evalTropGatesTerms (gs.take i) []) w =
      tropWireTerms (evalTropGatesTerms gs []) w := by
  cases w with
  | const _ | top | var _ => rfl
  | gate j =>
      have hj : j < i := of_decide_eq_true hw
      have hlen : (evalTropGatesTerms (gs.take i) []).length = i := by
        rw [evalTropGatesTerms_len, List.length_nil, Nat.zero_add,
          List.length_take_of_le (Nat.le_of_lt hi)]
      have hsplit : gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
      simp only [tropWireTerms]
      conv_rhs => rw [hsplit]
      have hfold : evalTropGatesTerms (gs.take i ++ gs.drop i) [] =
          evalTropGatesTerms (gs.drop i) (evalTropGatesTerms (gs.take i) []) := by
        unfold evalTropGatesTerms; rw [List.foldl_append]
      rw [hfold]
      exact (evalTropGatesTerms_pref (gs.drop i) _ j (by omega)).symm

private theorem gate_minDeg_at_step {N : Nat} :
    ∀ (gs : List (TropPolyGate N)) (acc : List (Option Nat)) (i : Nat) (hi : i < gs.length),
      (minDegTropGates gs acc).getD (acc.length + i) none =
        minDegTropGate (minDegTropGates (gs.take i) acc) (gs[i]'hi)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | g :: gs, acc, 0, _ => by
      have hlt : acc.length < (acc ++ [minDegTropGate acc g]).length := by simp
      change (minDegTropGates gs (acc ++ [minDegTropGate acc g])).getD acc.length none =
        minDegTropGate acc g
      rw [minDegTropGates_pref gs _ acc.length hlt]
      simp [List.getD_eq_getElem?_getD]
  | g :: gs, acc, i + 1, hi => by
      have hlen : acc.length + (i + 1) = (acc ++ [minDegTropGate acc g]).length + i := by
        simp; omega
      change (minDegTropGates gs (acc ++ [minDegTropGate acc g])).getD (acc.length + (i + 1)) none =
        minDegTropGate (minDegTropGates ((g :: gs).take (i + 1)) acc) (gs[i]'(Nat.lt_of_succ_lt_succ hi))
      rw [List.take_succ_cons, show minDegTropGates (g :: gs.take i) acc =
        minDegTropGates (gs.take i) (acc ++ [minDegTropGate acc g]) from rfl, hlen]
      exact gate_minDeg_at_step gs (acc ++ [minDegTropGate acc g]) i (Nat.lt_of_succ_lt_succ hi)

private theorem gate_terms_at_step {N : Nat} :
    ∀ (gs : List (TropPolyGate N)) (acc : List (List (Monomial N × Nat))) (i : Nat) (hi : i < gs.length),
      (evalTropGatesTerms gs acc).getD (acc.length + i) [] =
        tropGateTerms (evalTropGatesTerms (gs.take i) acc) (gs[i]'hi)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | g :: gs, acc, 0, _ => by
      have hlt : acc.length < (acc ++ [tropGateTerms acc g]).length := by simp
      change (evalTropGatesTerms gs (acc ++ [tropGateTerms acc g])).getD acc.length [] =
        tropGateTerms acc g
      rw [evalTropGatesTerms_pref gs _ acc.length hlt]
      simp [List.getD_eq_getElem?_getD]
  | g :: gs, acc, i + 1, hi => by
      have hlen : acc.length + (i + 1) = (acc ++ [tropGateTerms acc g]).length + i := by
        simp; omega
      change (evalTropGatesTerms gs (acc ++ [tropGateTerms acc g])).getD (acc.length + (i + 1)) [] =
        tropGateTerms (evalTropGatesTerms ((g :: gs).take (i + 1)) acc) (gs[i]'(Nat.lt_of_succ_lt_succ hi))
      rw [List.take_succ_cons, show evalTropGatesTerms (g :: gs.take i) acc =
        evalTropGatesTerms (gs.take i) (acc ++ [tropGateTerms acc g]) from rfl, hlen]
      exact gate_terms_at_step gs (acc ++ [tropGateTerms acc g]) i (Nat.lt_of_succ_lt_succ hi)

private theorem empty_inv {N : Nat} : MinDegTermsInv (N := N) [] [] :=
  ⟨rfl, fun _ => ⟨by simp, fun _ hd => by cases hd⟩⟩

/-- Exact characterization of `pruneMinDegTropCirc C`:
- If `minDegTropWire (minDegTropGates C.gates []) C.output = none`, `tropCircTerms C' = []`.
- If `= some d`, then `(m, c) ∈ tropCircTerms C' ↔ (m, c) ∈ tropCircTerms C ∧ m.degree = d`
  (and `tropCircTerms C' ≠ []`). -/
theorem pruneMinDegTropCirc_terms {N : Nat} {C : TropPolyCirc N} (hWF : C.WellFormed) :
    let degs := minDegTropGates C.gates []
    let ts := tropCircTerms C
    let ts' := tropCircTerms (pruneMinDegTropCirc C)
    (minDegTropWire degs C.output = none → ts' = []) ∧
    (∀ d : Nat, minDegTropWire degs C.output = some d →
      ts' ≠ [] ∧ ∀ mc : Monomial N × Nat, mc ∈ ts' ↔ mc ∈ ts ∧ mc.1.degree = d) := by
  intro degs ts ts'
  let tss := evalTropGatesTerms C.gates []
  let tss' := evalTropGatesTerms (pruneMinDegTropCirc C).gates []
  have hinv := minDegTropGates_inv C.gates [] [] empty_inv
  have hgates : ∀ i : Nat, i < C.gates.length →
      (degs.getD i none = none → tss'.getD i [] = []) ∧
      (∀ d : Nat, degs.getD i none = some d →
        ∀ mc : Monomial N × Nat, mc ∈ tss'.getD i [] ↔ mc ∈ tss.getD i [] ∧ mc.1.degree = d) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
        intro hi
        have hi' : i < (pruneMinDegTropCirc C).gates.length := by simp [pruneMinDegTropCirc, hi]
        have hstep_d : degs.getD i none =
            minDegTropGate (minDegTropGates (C.gates.take i) []) (C.gates[i]'hi) := by
          simpa [degs] using gate_minDeg_at_step C.gates [] i hi
        have hstep_t : tss.getD i [] =
            tropGateTerms (evalTropGatesTerms (C.gates.take i) []) (C.gates[i]'hi) := by
          simpa [tss] using gate_terms_at_step C.gates [] i hi
        have hstep_t' : tss'.getD i [] =
            tropGateTerms (evalTropGatesTerms ((pruneMinDegTropCirc C).gates.take i) [])
              ((pruneMinDegTropCirc C).gates[i]'hi') := by
          simpa [tss'] using gate_terms_at_step (pruneMinDegTropCirc C).gates [] i hi'
        have hwire : ∀ w : TropPolyWire N, w.valid i = true →
            (minDegTropWire degs w = none → tropWireTerms tss' w = []) ∧
            (∀ d : Nat, minDegTropWire degs w = some d →
              ∀ mc, mc ∈ tropWireTerms tss' w ↔ mc ∈ tropWireTerms tss w ∧ mc.1.degree = d) := by
          intro w hw
          cases w with
          | const c =>
              refine ⟨(fun h => nomatch h), fun d hd mc => ?_⟩
              cases hd
              simp only [tropWireTerms, List.mem_singleton]
              exact ⟨fun h => ⟨h, by rw [h]; simp⟩, fun h => h.1⟩
          | top => exact ⟨fun _ => rfl, fun _ hd => by cases hd⟩
          | var v =>
              refine ⟨(fun h => nomatch h), fun d hd mc => ?_⟩
              cases hd
              simp only [tropWireTerms, List.mem_singleton]
              exact ⟨fun h => ⟨h, by rw [h]; simp⟩, fun h => h.1⟩
          | gate j =>
              have hj : j < i := of_decide_eq_true hw
              exact ih j hj (lt_trans hj hi)
        have hgv := hWF.2 i hi
        have hg_map : (pruneMinDegTropCirc C).gates[i]'hi' =
            pruneMinDegTropGate degs (C.gates[i]'hi) := by
          simp [pruneMinDegTropCirc, degs]
        rw [hstep_d, hstep_t, hstep_t', hg_map]
        cases hg : C.gates[i]'hi with
        | add l r =>
            rw [hg] at hgv
            simp only [TropPolyGate.valid, Bool.and_eq_true] at hgv
            have hd_l := wire_minDeg_take C.gates hi hgv.1
            have hd_r := wire_minDeg_take C.gates hi hgv.2
            have ht_l := wire_terms_take C.gates hi hgv.1
            have ht_r := wire_terms_take C.gates hi hgv.2
            have ht'_l := wire_terms_take (pruneMinDegTropCirc C).gates hi' hgv.1
            have ht'_r := wire_terms_take (pruneMinDegTropCirc C).gates hi' hgv.2
            have hwl := hwire l hgv.1
            have hwr := hwire r hgv.2
            have hil := minDegWire_of_inv hinv l
            have hir := minDegWire_of_inv hinv r
            dsimp only [minDegTropGate, tropGateTerms, pruneMinDegTropGate]
            rw [hd_l, hd_r, ht_l, ht_r]
            cases hL : minDegTropWire degs l with
            | none =>
                have hel := hil.1.mpr hL
                dsimp only [tropGateTerms]
                rw [ht'_r]
                have hnone : tropMinOpt none (minDegTropWire degs r) = minDegTropWire degs r := rfl
                rw [hnone]
                refine ⟨fun hr_n => ?_, fun d hd mc => ?_⟩
                · rw [show tropWireTerms (evalTropGatesTerms ((pruneMinDegTropCirc C).gates.take i) [])
                      .top = [] from rfl, List.nil_append]
                  exact hwr.1 hr_n
                · rw [show tropWireTerms (evalTropGatesTerms ((pruneMinDegTropCirc C).gates.take i) [])
                      .top = [] from rfl, List.nil_append, hel, List.nil_append]
                  exact hwr.2 d hd mc
            | some dl =>
                cases hR : minDegTropWire degs r with
                | none =>
                    have her := hir.1.mpr hR
                    dsimp only [tropGateTerms]
                    rw [ht'_l]
                    have hnone : tropMinOpt (some dl) none = some dl := rfl
                    rw [hnone]
                    refine ⟨(fun h => nomatch h), fun d hd mc => ?_⟩
                    have heqd : dl = d := Option.some.inj hd
                    subst heqd
                    rw [show tropWireTerms (evalTropGatesTerms ((pruneMinDegTropCirc C).gates.take i) [])
                        .top = [] from rfl, List.append_nil, her, List.append_nil]
                    exact hwl.2 dl hL mc
                | some dr =>
                    dsimp only [tropMinOpt]
                    by_cases hlt1 : dl < dr
                    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hlt1))]
                      dsimp only [tropGateTerms]
                      rw [ht'_l]
                      refine ⟨(fun h => nomatch h), fun d hd mc => ?_⟩
                      have heqd : min dl dr = d := Option.some.inj hd
                      rw [min_eq_left hlt1.le] at heqd
                      subst heqd
                      rw [show tropWireTerms (evalTropGatesTerms ((pruneMinDegTropCirc C).gates.take i) [])
                          .top = [] from rfl, List.append_nil, List.mem_append]
                      rw [hwl.2 dl hL]
                      constructor
                      · rintro ⟨hm, hdeg⟩; exact ⟨Or.inl hm, hdeg⟩
                      · rintro ⟨h1 | h2, hdeg⟩
                        · exact ⟨h1, hdeg⟩
                        · have hge := (hir.2 dr hR).1 mc h2; omega
                    · by_cases hlt2 : dr < dl
                      · rw [ite_eq_right_iff.mpr (fun hp => False.elim (hlt1 hp)),
                          ite_eq_left_iff.mpr (fun hn => False.elim (hn hlt2))]
                        dsimp only [tropGateTerms]
                        rw [ht'_r]
                        refine ⟨(fun h => nomatch h), fun d hd mc => ?_⟩
                        have heqd : min dl dr = d := Option.some.inj hd
                        rw [min_eq_right hlt2.le] at heqd
                        subst heqd
                        rw [show tropWireTerms (evalTropGatesTerms ((pruneMinDegTropCirc C).gates.take i) [])
                            .top = [] from rfl, List.nil_append, List.mem_append]
                        rw [hwr.2 dr hR]
                        constructor
                        · rintro ⟨hm, hdeg⟩; exact ⟨Or.inr hm, hdeg⟩
                        · rintro ⟨h1 | h2, hdeg⟩
                          · have hge := (hil.2 dl hL).1 mc h1; omega
                          · exact ⟨h2, hdeg⟩
                      · have heq : dl = dr := by omega
                        subst heq
                        rw [ite_eq_right_iff.mpr (fun hp => False.elim (hlt1 hp)),
                          ite_eq_right_iff.mpr (fun hp => False.elim (hlt2 hp))]
                        dsimp only [tropGateTerms]
                        rw [ht'_l, ht'_r]
                        refine ⟨(fun h => nomatch h), fun d hd mc => ?_⟩
                        have heqd : min dl dl = d := Option.some.inj hd
                        rw [min_self] at heqd
                        subst heqd
                        simp only [List.mem_append]
                        rw [hwl.2 dl hL, hwr.2 dl hR]
                        tauto
        | mul l r =>
            rw [hg] at hgv
            simp only [TropPolyGate.valid, Bool.and_eq_true] at hgv
            have hd_l := wire_minDeg_take C.gates hi hgv.1
            have hd_r := wire_minDeg_take C.gates hi hgv.2
            have ht_l := wire_terms_take C.gates hi hgv.1
            have ht_r := wire_terms_take C.gates hi hgv.2
            have ht'_l := wire_terms_take (pruneMinDegTropCirc C).gates hi' hgv.1
            have ht'_r := wire_terms_take (pruneMinDegTropCirc C).gates hi' hgv.2
            have hwl := hwire l hgv.1
            have hwr := hwire r hgv.2
            have hil := minDegWire_of_inv hinv l
            have hir := minDegWire_of_inv hinv r
            dsimp only [minDegTropGate, tropGateTerms, pruneMinDegTropGate]
            rw [hd_l, hd_r, ht_l, ht_r, ht'_l, ht'_r]
            cases hL : minDegTropWire degs l with
            | none =>
                have hel' := hwl.1 hL
                refine ⟨(fun _ => by rw [hel']; simp), fun _ h => nomatch h⟩
            | some dl =>
                cases hR : minDegTropWire degs r with
                | none =>
                    have her' := hwr.1 hR
                    refine ⟨(fun _ => List.flatMap_eq_nil_iff.mpr fun _ _ => by rw [her']; rfl),
                      (fun _ h => nomatch h)⟩
                | some dr =>
                    refine ⟨(fun h => nomatch h), fun d hd mc => ?_⟩
                    have heqd : dl + dr = d := Option.some.inj (by simpa [tropAddOpt] using hd)
                    subst heqd
                    simp only [List.mem_flatMap, List.mem_map]
                    constructor
                    · rintro ⟨mc₁, h1, mc₂, h2, rfl⟩
                      obtain ⟨hm1, hd1⟩ := (hwl.2 dl hL mc₁).mp h1
                      obtain ⟨hm2, hd2⟩ := (hwr.2 dr hR mc₂).mp h2
                      exact ⟨⟨mc₁, hm1, mc₂, hm2, rfl⟩, by dsimp only; rw [Monomial.degree_add, hd1, hd2]⟩
                    · rintro ⟨⟨mc₁, hm1, mc₂, hm2, rfl⟩, hdeg⟩
                      have hge1 := (hil.2 dl hL).1 mc₁ hm1
                      have hge2 := (hir.2 dr hR).1 mc₂ hm2
                      dsimp only at hdeg
                      rw [Monomial.degree_add] at hdeg
                      exact ⟨mc₁, (hwl.2 dl hL mc₁).mpr ⟨hm1, by omega⟩,
                        mc₂, (hwr.2 dr hR mc₂).mpr ⟨hm2, by omega⟩, rfl⟩
  have hmain : (minDegTropWire degs C.output = none → ts' = []) ∧
      (∀ d : Nat, minDegTropWire degs C.output = some d →
        ∀ mc, mc ∈ ts' ↔ mc ∈ ts ∧ mc.1.degree = d) := by
    cases hout : C.output with
    | const c =>
        refine ⟨(fun h => nomatch h), fun d hd mc => ?_⟩
        cases hd
        simp only [ts', ts, tropCircTerms, pruneMinDegTropCirc, hout, tropWireTerms,
          List.mem_singleton]
        exact ⟨fun h => ⟨h, by rw [h]; simp⟩, fun h => h.1⟩
    | top =>
        exact ⟨fun _ => by simp [ts', tropCircTerms, pruneMinDegTropCirc, hout, tropWireTerms],
          fun _ hd => by cases hd⟩
    | var v =>
        refine ⟨(fun h => nomatch h), fun d hd mc => ?_⟩
        cases hd
        simp only [ts', ts, tropCircTerms, pruneMinDegTropCirc, hout, tropWireTerms,
          List.mem_singleton]
        exact ⟨fun h => ⟨h, by rw [h]; simp⟩, fun h => h.1⟩
    | gate idx =>
        have hv := hWF.1
        rw [hout] at hv
        dsimp only [ts', ts, tropCircTerms, pruneMinDegTropCirc]
        rw [hout]
        simp only [minDegTropWire, tropWireTerms]
        exact hgates idx (of_decide_eq_true hv)
  refine ⟨hmain.1, fun d hd => ?_⟩
  have hout_inv := minDegWire_of_inv hinv C.output
  obtain ⟨mc₀, hmc₀, hdeg₀⟩ := (hout_inv.2 d hd).2
  have hmem' : mc₀ ∈ ts' := (hmain.2 d hd mc₀).mpr ⟨hmc₀, hdeg₀⟩
  exact ⟨List.ne_nil_of_mem hmem', hmain.2 d hd⟩

/-- Monotonicity of evaluation under min-degree pruning: `C.eval a ≤ C'.eval a`. -/
theorem eval_le_pruneMinDegTropCirc_eval {N : Nat} {C : TropPolyCirc N} (hWF : C.WellFormed)
    (a : Fin N → Nat) : tropLe (C.eval a) ((pruneMinDegTropCirc C).eval a) := by
  rw [← tropEvalTerms_circ C a, ← tropEvalTerms_circ (pruneMinDegTropCirc C) a]
  have hp := pruneMinDegTropCirc_terms hWF
  cases hmin : minDegTropWire (minDegTropGates C.gates []) C.output with
  | none =>
      rw [hp.1 hmin, tropEvalTerms]
      exact tropLe_top _
  | some d =>
      obtain ⟨hne, hmem⟩ := hp.2 d hmin
      obtain ⟨mc, hmc_in', heq'⟩ := tropEvalTerms_exists_min hne a
      rw [heq']
      exact tropEvalTerms_le_mem ((hmem mc).mp hmc_in').1 a

/-- Translate a `TropPolyWire N` to a `{+, ×}` wire (`const c ↦ 1`, `top ↦ 0`). -/
def tropWireToAlg {N : Nat} : TropPolyWire N → MonoAlgWire N
  | .const _ => .const 1
  | .top => .const 0
  | .var i => .var i
  | .gate idx => .gate idx

/-- Translate a `TropPolyGate N` (`min` ↦ `+`, `+` ↦ `×`). -/
def tropGateToAlg {N : Nat} : TropPolyGate N → MonoAlgGate N
  | .add l r => .add (tropWireToAlg l) (tropWireToAlg r)
  | .mul l r => .mul (tropWireToAlg l) (tropWireToAlg r)

/-- Support-equivalent `{+, ×}` `MonotoneAlgCirc N` projection of a `TropPolyCirc N`. -/
def tropToAlgCirc {N : Nat} (C : TropPolyCirc N) : MonotoneAlgCirc N where
  gates := C.gates.map tropGateToAlg
  output := tropWireToAlg C.output

/-- `tropToAlgCirc C` has size equal to `C.size`. -/
@[simp]
theorem tropToAlgCirc_size {N : Nat} (C : TropPolyCirc N) :
    (tropToAlgCirc C).size = C.size := by
  simp [tropToAlgCirc, MonotoneAlgCirc.size, TropPolyCirc.size]

/-- `tropToAlgCirc` preserves well-formedness. -/
theorem tropToAlgCirc_wf {N : Nat} {C : TropPolyCirc N} (hWF : C.WellFormed) :
    (tropToAlgCirc C).WellFormed := by
  have hwire : ∀ (b : Nat) (w : TropPolyWire N),
      w.valid b = true → (tropWireToAlg w).valid b = true := by
    intro b w hw
    cases w with
    | gate j => simpa [tropWireToAlg, TropPolyWire.valid, MonoAlgWire.valid] using hw
    | _ => rfl
  refine ⟨?_, fun i hi => ?_⟩
  · simpa [tropToAlgCirc] using hwire C.gates.length C.output hWF.1
  · simp only [tropToAlgCirc, List.length_map] at hi ⊢
    rw [List.getElem_map]
    have hg := hWF.2 i hi
    cases hg_eq : C.gates[i] with
    | add l r | mul l r =>
        rw [hg_eq] at hg
        simp only [TropPolyGate.valid, Bool.and_eq_true] at hg
        simp only [tropGateToAlg, MonoAlgGate.valid, Bool.and_eq_true]
        exact ⟨hwire i l hg.1, hwire i r hg.2⟩

private def AlgTermsInv {N : Nat} (ps : List (MonoFormalPoly N))
    (tss : List (List (Monomial N × Nat))) : Prop :=
  ps.length = tss.length ∧
  (∀ p ∈ ps, p.Valid) ∧
  ∀ idx : Nat, ∀ m : Monomial N,
    m ∈ (ps.getD idx (MonoFormalPoly.zeroPoly N)).supp ↔ ∃ c : Nat, (m, c) ∈ tss.getD idx []

private theorem tropWireToAlg_inv {N : Nat} {ps : List (MonoFormalPoly N)}
    {tss : List (List (Monomial N × Nat))} (hinv : AlgTermsInv ps tss)
    (w : TropPolyWire N) :
    ((tropWireToAlg w).formalPoly ps).Valid ∧
    ∀ m : Monomial N,
      m ∈ ((tropWireToAlg w).formalPoly ps).supp ↔ ∃ c : Nat, (m, c) ∈ tropWireTerms tss w := by
  cases w with
  | const c =>
      refine ⟨MonoFormalPoly.valid_const 1, fun m => ?_⟩
      simp [tropWireToAlg, MonoAlgWire.formalPoly, MonoFormalPoly.constPoly, tropWireTerms]
  | top =>
      refine ⟨MonoFormalPoly.valid_const 0, fun m => ?_⟩
      simp [tropWireToAlg, MonoAlgWire.formalPoly, MonoFormalPoly.constPoly, tropWireTerms]
  | var i =>
      refine ⟨MonoFormalPoly.valid_var i, fun m => ?_⟩
      simp [tropWireToAlg, MonoAlgWire.formalPoly, MonoFormalPoly.varPoly, tropWireTerms]
  | gate idx =>
      refine ⟨?_, hinv.2.2 idx⟩
      simp only [tropWireToAlg, MonoAlgWire.formalPoly, List.getD_eq_getElem?_getD]
      cases hget : ps[idx]? with
      | none => exact MonoFormalPoly.valid_zero N
      | some p => exact hinv.2.1 p (List.mem_of_getElem? hget)

private theorem formalPolyMonoGates_algTermsInv {N : Nat} :
    ∀ (gs : List (TropPolyGate N)) (ps : List (MonoFormalPoly N))
      (tss : List (List (Monomial N × Nat))),
      AlgTermsInv ps tss →
      AlgTermsInv (formalPolyMonoGates (gs.map tropGateToAlg) ps) (evalTropGatesTerms gs tss)
  | [], ps, tss, h => h
  | g :: gs, ps, tss, h => by
      have hw := fun w => tropWireToAlg_inv h w
      have hgate_val : ((tropGateToAlg g).formalPoly ps).Valid := by
        cases g with
        | add l r => exact MonoFormalPoly.valid_add (hw l).1 (hw r).1
        | mul l r => exact MonoFormalPoly.valid_mul (hw l).1 (hw r).1
      apply formalPolyMonoGates_algTermsInv gs (ps ++ [(tropGateToAlg g).formalPoly ps])
        (tss ++ [tropGateTerms tss g])
      refine ⟨by simp [h.1], fun p hp => ?_, fun idx m => ?_⟩
      · rcases List.mem_append.mp hp with hp' | hp'
        · exact h.2.1 p hp'
        · rw [List.mem_singleton.mp hp']; exact hgate_val
      · by_cases hlt : idx < ps.length
        · have hlt' : idx < tss.length := h.1 ▸ hlt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            List.getElem?_append_left hlt']
          simpa [List.getD_eq_getElem?_getD] using h.2.2 idx m
        · by_cases heq : idx = ps.length
          · subst heq
            have hps : (ps ++ [(tropGateToAlg g).formalPoly ps]).getD ps.length
                (MonoFormalPoly.zeroPoly N) = (tropGateToAlg g).formalPoly ps := by
              simp [List.getD_eq_getElem?_getD]
            have htss : (tss ++ [tropGateTerms tss g]).getD ps.length [] =
                tropGateTerms tss g := by
              simp only [List.getD_eq_getElem?_getD, h.1, List.getElem?_append_right (le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hps, htss]
            cases g with
            | add l r =>
                simp only [tropGateToAlg, MonoAlgGate.formalPoly, MonoFormalPoly.addPoly,
                  Finset.mem_union, tropGateTerms, List.mem_append]
                rw [(hw l).2 m, (hw r).2 m]
                constructor
                · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
                  · exact ⟨c, Or.inl hc⟩
                  · exact ⟨c, Or.inr hc⟩
                · rintro ⟨c, hc | hc⟩
                  · exact Or.inl ⟨c, hc⟩
                  · exact Or.inr ⟨c, hc⟩
            | mul l r =>
                simp only [tropGateToAlg, MonoAlgGate.formalPoly, MonoFormalPoly.mulPoly,
                  mem_minkowskiSum, tropGateTerms, List.mem_flatMap, List.mem_map]
                constructor
                · rintro ⟨a, ha, b, hb, rfl⟩
                  obtain ⟨c₁, hc₁⟩ := ((hw l).2 a).mp ha
                  obtain ⟨c₂, hc₂⟩ := ((hw r).2 b).mp hb
                  exact ⟨c₁ + c₂, ⟨a, c₁⟩, hc₁, ⟨b, c₂⟩, hc₂, rfl⟩
                · rintro ⟨_, ⟨a, c₁⟩, hc₁, ⟨b, c₂⟩, hc₂, heq_pair⟩
                  have hm_eq := congrArg Prod.fst heq_pair
                  exact ⟨a, ((hw l).2 a).mpr ⟨c₁, hc₁⟩, b, ((hw r).2 b).mpr ⟨c₂, hc₂⟩, hm_eq⟩
          · have hlen_eq := h.1
            have hge1 : (ps ++ [(tropGateToAlg g).formalPoly ps]).length ≤ idx := by simp; omega
            have hge2 : (tss ++ [tropGateTerms tss g]).length ≤ idx := by simp; omega
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_eq_none hge1, List.getElem?_eq_none hge2, Option.getD_none]
            simp [MonoFormalPoly.zeroPoly]

/-- Support characterization: `m ∈ (tropToAlgCirc C).formalPoly.supp ↔ ∃ c, (m, c) ∈ tropCircTerms C`. -/
theorem tropToAlgCirc_supp_iff {N : Nat} (C : TropPolyCirc N) (m : Monomial N) :
    m ∈ (tropToAlgCirc C).formalPoly.supp ↔ ∃ c : Nat, (m, c) ∈ tropCircTerms C := by
  have hinv := formalPolyMonoGates_algTermsInv C.gates [] []
    ⟨rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ => by simp [MonoFormalPoly.zeroPoly]⟩
  exact (tropWireToAlg_inv hinv C.output).2 m

private def mkMatIdxA (r p q : ℕ) (i : Fin r) (k : Fin p) : Fin (r * p + p * q) :=
  ⟨i.1 * p + k.1, by
    have : i.1 * p + k.1 < r * p := by
      calc i.1 * p + k.1 < i.1 * p + p := by omega
        _ = (i.1 + 1) * p := by ring
        _ ≤ r * p := Nat.mul_le_mul_right p i.2
    omega⟩

private def mkMatIdxB (r p q : ℕ) (k : Fin p) (j : Fin q) : Fin (r * p + p * q) :=
  ⟨r * p + (k.1 * q + j.1), by
    have : k.1 * q + j.1 < p * q := by
      calc k.1 * q + j.1 < k.1 * q + q := by omega
        _ = (k.1 + 1) * q := by ring
        _ ≤ p * q := Nat.mul_le_mul_right q k.2
    omega⟩

/-- Gate-level translation from `PNP.TropicalSemiring.TropGate` to `TropPolyGate`. -/
def tropMatGateToPolyGate {r p q : ℕ} (t : ℕ) :
    TropGate r p q → TropPolyGate (r * p + p * q)
  | .inputA i k => .add (.var (mkMatIdxA r p q i k)) .top
  | .inputB k j => .add (.var (mkMatIdxB r p q k j)) .top
  | .const (.finite z) => .add (.const z.toNat) .top
  | .const .top => .add .top .top
  | .add u v => if u < t ∧ v < t then .add (.gate u) (.gate v) else .add .top .top
  | .mul u v => .mul (if u < t then .gate u else .top) (if v < t then .gate v else .top)

/-- Bridge from matrix-multiplication `PNP.TropicalSemiring.TropCirc` to `TropPolyCirc` at entry `(i₀, j₀)`. -/
def tropCircToPolyCirc {r p q : ℕ} (C : TropCirc r p q) (i₀ : Fin r) (j₀ : Fin q) :
    TropPolyCirc (r * p + p * q) where
  gates := C.gates.mapIdx tropMatGateToPolyGate
  output := .gate (C.out i₀ j₀)

/-- `tropCircToPolyCirc` preserves size and is unconditionally `WellFormed`. -/
theorem tropCircToPolyCirc_wf_size {r p q : ℕ} (C : TropCirc r p q) (i₀ : Fin r) (j₀ : Fin q) :
    (tropCircToPolyCirc C i₀ j₀).WellFormed ∧
      (tropCircToPolyCirc C i₀ j₀).size = C.gates.length := by
  have hlen : (C.gates.mapIdx tropMatGateToPolyGate).length = C.gates.length :=
    List.length_mapIdx ..
  refine ⟨⟨?_, fun i hi => ?_⟩, ?_⟩
  · simp only [tropCircToPolyCirc, TropPolyWire.valid, decide_eq_true_eq, hlen]
    exact C.out_lt i₀ j₀
  · simp only [tropCircToPolyCirc, hlen] at hi
    simp only [tropCircToPolyCirc, List.getElem_mapIdx]
    cases hg : C.gates[i] with
    | inputA _ _ | inputB _ _ =>
        simp [tropMatGateToPolyGate, TropPolyGate.valid, TropPolyWire.valid]
    | const c =>
        cases c <;> simp [tropMatGateToPolyGate, TropPolyGate.valid, TropPolyWire.valid]
    | add u v =>
        dsimp only [tropMatGateToPolyGate]
        split_ifs with h <;> simp [TropPolyGate.valid, TropPolyWire.valid, h]
    | mul u v =>
        simp only [tropMatGateToPolyGate, TropPolyGate.valid, Bool.and_eq_true]
        constructor <;> split_ifs <;> simp [TropPolyWire.valid, *]
  · simp [tropCircToPolyCirc, TropPolyCirc.size, hlen]

/-- Non-negativity predicate on `TropGate` constants for `ℤ → ℕ` flattening. -/
def TropGate.NonnegConst {r p q : ℕ} : TropGate r p q → Prop
  | .const (.finite z) => 0 ≤ z
  | _ => True

private theorem evalTropPolyGates_len_local {N : Nat} :
    ∀ (x : Fin N → TropInt) (gs : List (TropPolyGate N)) (acc : List TropInt),
      (evalTropPolyGates x gs acc).length = acc.length + gs.length
  | _, [], acc => by simp [evalTropPolyGates]
  | x, g :: gs, acc => by
      change (evalTropPolyGates x gs (acc ++ [g.eval x acc])).length = acc.length + (gs.length + 1)
      rw [evalTropPolyGates_len_local x gs _]; simp; omega

private theorem evalTropPolyGates_pref_local {N : Nat} :
    ∀ (x : Fin N → TropInt) (gs : List (TropPolyGate N)) (acc : List TropInt) (idx : Nat),
      idx < acc.length → (evalTropPolyGates x gs acc).getD idx .top = acc.getD idx .top
  | _, [], _, _, _ => rfl
  | x, g :: gs, acc, idx, hidx => by
      have hidx' : idx < (acc ++ [g.eval x acc]).length := by simp; omega
      change (evalTropPolyGates x gs (acc ++ [g.eval x acc])).getD idx .top = acc.getD idx .top
      rw [evalTropPolyGates_pref_local x gs _ idx hidx', List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]

private theorem evalTropPolyGate_at_step {N : Nat} :
    ∀ (x : Fin N → TropInt) (gs : List (TropPolyGate N)) (acc : List TropInt)
      (i : Nat) (hi : i < gs.length),
      (evalTropPolyGates x gs acc).getD (acc.length + i) .top =
        (gs[i]'hi).eval x (evalTropPolyGates x (gs.take i) acc)
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x, g :: gs, acc, 0, _ => by
      have hlt : acc.length < (acc ++ [g.eval x acc]).length := by simp
      change (evalTropPolyGates x gs (acc ++ [g.eval x acc])).getD acc.length .top = g.eval x acc
      rw [evalTropPolyGates_pref_local x gs _ acc.length hlt]
      simp [List.getD_eq_getElem?_getD]
  | x, g :: gs, acc, i + 1, hi => by
      have hlen : acc.length + (i + 1) = (acc ++ [g.eval x acc]).length + i := by simp; omega
      change (evalTropPolyGates x gs (acc ++ [g.eval x acc])).getD (acc.length + (i + 1)) .top =
        (gs[i]'(Nat.lt_of_succ_lt_succ hi)).eval x (evalTropPolyGates x ((g :: gs).take (i + 1)) acc)
      rw [List.take_succ_cons, show evalTropPolyGates x (g :: gs.take i) acc =
        evalTropPolyGates x (gs.take i) (acc ++ [g.eval x acc]) from rfl, hlen]
      exact evalTropPolyGate_at_step x gs (acc ++ [g.eval x acc]) i (Nat.lt_of_succ_lt_succ hi)

private theorem wire_eval_take_local {N : Nat} (x : Fin N → TropInt) (gs : List (TropPolyGate N))
    {i : Nat} (hi : i < gs.length) {w : TropPolyWire N} (hw : w.valid i = true) :
    w.eval x (evalTropPolyGates x (gs.take i) []) = w.eval x (evalTropPolyGates x gs []) := by
  cases w with
  | const _ | top | var _ => rfl
  | gate j =>
      have hj : j < i := of_decide_eq_true hw
      have hlen : (evalTropPolyGates x (gs.take i) []).length = i := by
        rw [evalTropPolyGates_len_local, List.length_nil, Nat.zero_add,
          List.length_take_of_le (Nat.le_of_lt hi)]
      have hsplit : gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
      simp only [TropPolyWire.eval]
      conv_rhs => rw [hsplit]
      have hfold : evalTropPolyGates x (gs.take i ++ gs.drop i) [] =
          evalTropPolyGates x (gs.drop i) (evalTropPolyGates x (gs.take i) []) := by
        unfold evalTropPolyGates; rw [List.foldl_append]
      rw [hfold]
      exact (evalTropPolyGates_pref_local x (gs.drop i) _ j (by omega)).symm

/-- Exact evaluation agreement between `tropCircToPolyCirc` and `TropCirc` on non-negative weights. -/
theorem tropCircToPolyCirc_eval {r p q : ℕ} (C : TropCirc r p q)
    (hnn : ∀ g ∈ C.gates, TropGate.NonnegConst g) (i₀ : Fin r) (j₀ : Fin q)
    (v : Fin (r * p + p * q) → Nat) :
    (tropCircToPolyCirc C i₀ j₀).eval v =
      evalTropGate C.gates (fun i k => .finite (v (mkMatIdxA r p q i k) : ℤ))
        (fun k j => .finite (v (mkMatIdxB r p q k j) : ℤ)) (C.out i₀ j₀) := by
  let A : TropRect r p := fun i k => .finite (v (mkMatIdxA r p q i k) : ℤ)
  let B : TropRect p q := fun k j => .finite (v (mkMatIdxB r p q k j) : ℤ)
  let x : Fin (r * p + p * q) → TropInt := fun idx => .finite (v idx : ℤ)
  let pgs := (tropCircToPolyCirc C i₀ j₀).gates
  have hwf := (tropCircToPolyCirc_wf_size C i₀ j₀).1
  have hgate_eq : ∀ t : Nat, t < C.gates.length →
      (evalTropPolyGates x pgs []).getD t .top = evalTropGate C.gates A B t := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
        intro ht
        have ht' : t < pgs.length := by simp [pgs, tropCircToPolyCirc, ht]
        have hstep_ev := evalTropPolyGate_at_step x pgs [] t ht'
        simp only [List.length_nil, Nat.zero_add] at hstep_ev
        rw [hstep_ev]
        have hstep : pgs[t]'ht' = tropMatGateToPolyGate t (C.gates[t]'ht) := by
          simp [pgs, tropCircToPolyCirc]
        have hgv := hwf.2 t ht'
        rw [hstep]
        conv_rhs => rw [evalTropGate.eq_def]
        dsimp only
        rw [List.getElem?_eq_getElem ht]
        have hmem := List.getElem_mem ht
        have hnnt := hnn (C.gates[t]'ht) hmem
        cases hg : C.gates[t]'ht with
        | inputA i k =>
            simp [tropMatGateToPolyGate, TropPolyGate.eval, TropPolyWire.eval, A, x]
        | inputB k j =>
            simp [tropMatGateToPolyGate, TropPolyGate.eval, TropPolyWire.eval, B, x]
        | const c =>
            cases c with
            | top => simp [tropMatGateToPolyGate, TropPolyGate.eval, TropPolyWire.eval]
            | finite z =>
                rw [hg] at hnnt
                dsimp only [TropGate.NonnegConst] at hnnt
                simp [tropMatGateToPolyGate, TropPolyGate.eval, TropPolyWire.eval,
                  Int.toNat_of_nonneg hnnt]
        | add u v =>
            dsimp only [tropMatGateToPolyGate]
            by_cases hu : u < t
            · by_cases hv : v < t
              · have hvu : (TropPolyWire.gate (N := r * p + p * q) u).valid t = true :=
                  by simp [TropPolyWire.valid, hu]
                have hvv : (TropPolyWire.gate (N := r * p + p * q) v).valid t = true :=
                  by simp [TropPolyWire.valid, hv]
                simp only [hu, hv, and_self, ↓reduceIte, ↓reduceDIte, TropPolyGate.eval]
                rw [wire_eval_take_local x pgs ht' hvu, wire_eval_take_local x pgs ht' hvv]
                simp only [TropPolyWire.eval]
                rw [ih u hu (lt_trans hu ht), ih v hv (lt_trans hv ht)]
              · simp [hu, hv, TropPolyGate.eval, TropPolyWire.eval]
            · simp [hu, TropPolyGate.eval, TropPolyWire.eval]
        | mul u v =>
            dsimp only [tropMatGateToPolyGate, TropPolyGate.eval]
            by_cases hu : u < t
            · by_cases hv : v < t
              · have hvu : (TropPolyWire.gate (N := r * p + p * q) u).valid t = true :=
                  by simp [TropPolyWire.valid, hu]
                have hvv : (TropPolyWire.gate (N := r * p + p * q) v).valid t = true :=
                  by simp [TropPolyWire.valid, hv]
                simp only [hu, hv, ↓reduceIte, ↓reduceDIte]
                rw [wire_eval_take_local x pgs ht' hvu, wire_eval_take_local x pgs ht' hvv]
                simp only [TropPolyWire.eval]
                rw [ih u hu (lt_trans hu ht), ih v hv (lt_trans hv ht)]
              · simp [hu, hv, TropPolyWire.eval]
            · simp [hu, TropPolyWire.eval]
  unfold TropPolyCirc.eval tropCircToPolyCirc
  dsimp only [TropPolyWire.eval]
  exact hgate_eq (C.out i₀ j₀) (C.out_lt i₀ j₀)

/-! ## Section 2: `Isol'_m` Tropical Lower Bound, `K_{2,2}` Witnesses & `Proposition 16` -/

private theorem card_varSupport_le_degree {N : Nat} (m : Monomial N) :
    (varSupport m).card ≤ m.degree := by
  unfold Monomial.degree
  calc (varSupport m).card
      = ∑ _i ∈ varSupport m, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ i ∈ varSupport m, m.exp i := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact mem_varSupport.mp hi
    _ ≤ ∑ i : Fin N, m.exp i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

private theorem linPoly_supp_degree_eq_card {N : Nat} {P : MonoFormalPoly N} {k : Monomial N}
    (hk : k ∈ (linPoly P).supp) : k.degree = (varSupport k).card := by
  unfold linPoly at hk
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hk
  rw [degree_setToMonomial, varSupport_setToMonomial]

private theorem isolPrimeLinPoly_deg_and_mem {m : Nat} (hm : 2 ≤ m) :
    (∀ k ∈ (isolPrimeLinPoly m).supp, m ≤ k.degree) ∧
      (∀ σ : Equiv.Perm (Fin m), permMonomial σ ∈ (isolPrimeLinPoly m).supp) := by
  have hsame := (jukna16_theorem2_isolPrime hm).2.1
  have hmem_perm : ∀ σ : Equiv.Perm (Fin m),
      permMonomial σ ∈ (lowerEnvelope (isolPrimeLinPoly m)).supp := by
    intro σ
    rw [hsame.2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ σ)
  constructor
  · intro k hk
    have h0 := mem_lowerEnvelope_supp.mp (hmem_perm (Equiv.refl (Fin m)))
    have hflt := h0.2 k hk
    rw [permMonomial_degree] at hflt
    exact hflt
  · intro σ
    exact (mem_lowerEnvelope_supp.mp (hmem_perm σ)).1

private theorem isolPrimeLinPoly_trop_eval_const {m : Nat} (hm : 2 ≤ m) (t : Nat) :
    tropEvalPoly (isolPrimeLinPoly m) (fun _ => t) = .finite ((m * t : Nat) : ℤ) := by
  obtain ⟨hdeg, hmem⟩ := isolPrimeLinPoly_deg_and_mem hm
  have hmem_id := hmem (Equiv.refl (Fin m))
  have hle := tropEvalPoly_le_mem hmem_id (fun _ => t)
  have hsum_id : ∑ i : Fin (m * m), (permMonomial (Equiv.refl (Fin m))).exp i * t = m * t := by
    rw [← Finset.sum_mul]
    have hdeg_id : ∑ i : Fin (m * m), (permMonomial (Equiv.refl (Fin m))).exp i = m :=
      permMonomial_degree (Equiv.refl (Fin m))
    rw [hdeg_id]
  rw [hsum_id] at hle
  have hge : tropLe (.finite ((m * t : Nat) : ℤ)) (tropEvalPoly (isolPrimeLinPoly m) (fun _ => t)) := by
    rw [le_tropEvalPoly_iff]
    intro k hk
    rw [tropLe_finite_iff]
    have hdk : m ≤ ∑ i : Fin (m * m), k.exp i := hdeg k hk
    have hmul : ∑ i : Fin (m * m), k.exp i * t = (∑ i : Fin (m * m), k.exp i) * t :=
      (Finset.sum_mul _ _ _).symm
    rw [hmul]
    exact Int.ofNat_le.mpr (Nat.mul_le_mul_right t hdk)
  exact tropLe_antisymm hle hge

private theorem isolPrime_tropCirc_minDeg_eq {m : Nat} (hm : 2 ≤ m)
    {C : TropPolyCirc (m * m)} (hWF : C.WellFormed)
    (hcomp : C.ComputesTrop (isolPrimeLinPoly m)) :
    minDegTropWire (minDegTropGates C.gates []) C.output = some m ∧
      ∀ mc ∈ tropCircTerms C, m ≤ mc.1.degree := by
  have hdeg_ge : ∀ mc ∈ tropCircTerms C, m ≤ mc.1.degree := by
    intro mc hmc
    let t := mc.2 + 1
    let a : Fin (m * m) → Nat := fun _ => t
    have hev : C.eval a = .finite ((m * t : Nat) : ℤ) := by
      rw [hcomp a, isolPrimeLinPoly_trop_eval_const hm t]
    have hle := tropEvalTerms_le_mem hmc a
    rw [tropEvalTerms_circ, hev, tropLe_finite_iff] at hle
    have hdot : ∑ i : Fin (m * m), mc.1.exp i * a i = mc.1.degree * t := by
      unfold Monomial.degree
      exact (Finset.sum_mul _ _ t).symm
    rw [hdot] at hle
    have hnat : m * t ≤ mc.2 + mc.1.degree * t := Int.ofNat_le.mp hle
    by_contra hlt
    have hlt' : mc.1.degree + 1 ≤ m := by omega
    have hbound : (mc.1.degree + 1) * t ≤ m * t := Nat.mul_le_mul_right t hlt'
    have hexpand : (mc.1.degree + 1) * t = mc.1.degree * t + mc.2 + 1 := by
      dsimp only [t]; ring
    omega
  have hinv := minDegTropGates_inv C.gates [] [] empty_inv
  have hout := minDegWire_of_inv hinv C.output
  cases hmin : minDegTropWire (minDegTropGates C.gates []) C.output with
  | none =>
      exfalso
      have he := hout.1.mpr hmin
      have h1 : C.eval (fun _ => 0) = .top := by
        rw [← tropEvalTerms_circ C (fun _ => 0)]
        unfold tropCircTerms
        rw [he]
        rfl
      have h2 : C.eval (fun _ => 0) = .finite ((m * 0 : Nat) : ℤ) := by
        rw [hcomp (fun _ => 0), isolPrimeLinPoly_trop_eval_const hm 0]
      rw [h1] at h2
      cases h2
  | some d =>
      obtain ⟨mc₀, hmc₀, hd₀⟩ := (hout.2 d hmin).2
      have hmd : m ≤ d := hd₀ ▸ hdeg_ge mc₀ hmc₀
      have hne : tropCircTerms C ≠ [] := List.ne_nil_of_mem hmc₀
      obtain ⟨mc₁, hmc₁, heq₁⟩ := tropEvalTerms_exists_min hne (fun _ => 1)
      have h2 : tropEvalTerms (tropCircTerms C) (fun _ => 1) = .finite ((m * 1 : Nat) : ℤ) := by
        rw [tropEvalTerms_circ, hcomp (fun _ => 1), isolPrimeLinPoly_trop_eval_const hm 1]
      rw [heq₁] at h2
      have hsum1 : mc₁.2 + ∑ i : Fin (m * m), mc₁.1.exp i * 1 = m := by
        have := Int.ofNat.inj (TropInt.finite.inj h2)
        omega
      have hdeg1 : mc₁.1.degree ≤ m := by
        have hdot : ∑ i : Fin (m * m), mc₁.1.exp i * 1 = mc₁.1.degree := by
          unfold Monomial.degree
          simp
        omega
      have hle_d := (hout.2 d hmin).1 mc₁ hmc₁
      have heq_dm : d = m := by omega
      subst heq_dm
      exact ⟨rfl, hdeg_ge⟩

private theorem isolPrime_pruneMinDeg_polySup_eq {m : Nat} (hm : 2 ≤ m)
    {C : TropPolyCirc (m * m)} (hWF : C.WellFormed)
    (hcomp : C.ComputesTrop (isolPrimeLinPoly m)) :
    polySup (tropToAlgCirc (pruneMinDegTropCirc C)).formalPoly =
      polySup (permSubsetPoly m Finset.univ) := by
  let C' := pruneMinDegTropCirc C
  obtain ⟨hmin_deg, hdeg_ge⟩ := isolPrime_tropCirc_minDeg_eq hm hWF hcomp
  obtain ⟨hprune_none, hprune_some⟩ := pruneMinDegTropCirc_terms hWF
  obtain ⟨hne_ts', hmem_ts'⟩ := hprune_some m hmin_deg
  obtain ⟨hg_deg, hg_mem⟩ := isolPrimeLinPoly_deg_and_mem hm
  have hsame_env := (jukna16_theorem2_isolPrime hm).2.1
  have hleft : ∀ s ∈ polySup (tropToAlgCirc C').formalPoly,
      s ∈ polySup (permSubsetPoly m Finset.univ) := by
    intro s hs
    obtain ⟨e, he_supp, rfl⟩ := mem_polySup.mp hs
    obtain ⟨c, hc_ts'⟩ := (tropToAlgCirc_supp_iff C' e).mp he_supp
    obtain ⟨hc_ts, he_deg⟩ := (hmem_ts' (e, c)).mp hc_ts'
    have hs_le : (varSupport e).card ≤ m := le_trans (card_varSupport_le_degree e) (le_of_eq he_deg)
    let aS : Fin (m * m) → Nat := fun i => if i ∈ varSupport e then 1 else m + c + 1
    have he_eval : ∑ i : Fin (m * m), e.exp i * aS i = m := by
      have hterm : ∀ i : Fin (m * m), e.exp i * aS i = e.exp i := by
        intro i
        dsimp only [aS]
        by_cases hi : i ∈ varSupport e
        · simp [hi]
        · have h0 : e.exp i = 0 := Nat.eq_zero_of_not_pos (mt mem_varSupport.mpr hi)
          simp [h0]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      exact he_deg
    have hle_aS : tropLe (tropEvalPoly (isolPrimeLinPoly m) aS) (.finite ((c + m : Nat) : ℤ)) := by
      rw [← hcomp aS, ← tropEvalTerms_circ C aS]
      simpa [he_eval] using tropEvalTerms_le_mem hc_ts aS
    have hne_g : (isolPrimeLinPoly m).supp.Nonempty := ⟨permMonomial (Equiv.refl (Fin m)), hg_mem _⟩
    obtain ⟨k₀, hk₀_supp, hk₀_eq⟩ := tropEvalPoly_exists_min hne_g aS
    rw [hk₀_eq, tropLe_finite_iff] at hle_aS
    have hk₀_le_nat : ∑ i : Fin (m * m), k₀.exp i * aS i ≤ c + m := Int.ofNat_le.mp hle_aS
    have hsub : varSupport k₀ ⊆ varSupport e := by
      intro i hi
      by_contra hnot
      have hi_pos : 1 ≤ k₀.exp i := mem_varSupport.mp hi
      have haS_i : aS i = m + c + 1 := by
        dsimp only [aS]
        exact ite_eq_right_iff.mpr (fun hp => False.elim (hnot hp))
      have hsingle : m + c + 1 ≤ ∑ j : Fin (m * m), k₀.exp j * aS j := by
        calc m + c + 1
            = 1 * (m + c + 1) := by ring
          _ ≤ k₀.exp i * aS i := by rw [haS_i]; exact Nat.mul_le_mul_right _ hi_pos
          _ ≤ _ := Finset.single_le_sum (f := fun j => k₀.exp j * aS j)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hk₀_deg_card : k₀.degree = (varSupport k₀).card :=
      linPoly_supp_degree_eq_card hk₀_supp
    have hk₀_ge : m ≤ k₀.degree := hg_deg k₀ hk₀_supp
    have hk₀_card_eq : (varSupport k₀).card = (varSupport e).card := by
      have hle1 : (varSupport k₀).card ≤ (varSupport e).card := Finset.card_le_card hsub
      omega
    have heq_vs : varSupport k₀ = varSupport e :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hk₀_card_eq.symm)
    have hk₀_deg : k₀.degree = m := by omega
    have hk₀_in_env : k₀ ∈ (lowerEnvelope (isolPrimeLinPoly m)).supp := by
      refine mem_lowerEnvelope_supp.mpr ⟨hk₀_supp, fun k' hk' => ?_⟩
      rw [hk₀_deg]
      exact hg_deg k' hk'
    rw [hsame_env.2] at hk₀_in_env
    rw [← heq_vs]
    exact mem_polySup.mpr ⟨k₀, hk₀_in_env, rfl⟩
  ext s
  constructor
  · exact hleft s
  · intro hs
    rw [polySup_permSubsetPoly] at hs
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hs
    let aσ : Fin (m * m) → Nat := fun i => if i ∈ permSet m σ then 1 else m + 1
    have hperm_eval : ∑ i : Fin (m * m), (permMonomial σ).exp i * aσ i = m := by
      have hterm : ∀ i : Fin (m * m), (permMonomial σ).exp i * aσ i = (permMonomial σ).exp i := by
        intro i
        dsimp only [aσ]
        by_cases hi : i ∈ permSet m σ
        · simp [hi]
        · have h0 : (permMonomial σ).exp i = 0 := by
            rw [← varSupport_permMonomial m σ] at hi
            exact Nat.eq_zero_of_not_pos (mt mem_varSupport.mpr hi)
          simp [h0]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      exact permMonomial_degree σ
    have hle_perm : tropLe (tropEvalPoly (isolPrimeLinPoly m) aσ) (.finite ((m : Nat) : ℤ)) := by
      simpa [hperm_eval] using tropEvalPoly_le_mem (hg_mem σ) aσ
    have hne_ts : tropCircTerms C ≠ [] := by
      intro h0
      unfold tropCircTerms at h0
      have hmin_none := (minDegWire_of_inv (minDegTropGates_inv C.gates [] [] empty_inv) C.output).1.mp h0
      rw [hmin_none] at hmin_deg
      cases hmin_deg
    obtain ⟨⟨e, c⟩, hec_ts, hec_eq⟩ := tropEvalTerms_exists_min hne_ts aσ
    rw [← hcomp aσ, ← tropEvalTerms_circ C aσ, hec_eq, tropLe_finite_iff] at hle_perm
    have hec_nat : c + ∑ i : Fin (m * m), e.exp i * aσ i ≤ m := Int.ofNat_le.mp hle_perm
    have haσ_ge1 : ∀ i : Fin (m * m), 1 ≤ aσ i := fun i => by dsimp only [aσ]; split_ifs <;> omega
    have he_deg_le : e.degree ≤ m := by
      calc e.degree
          = ∑ i : Fin (m * m), e.exp i := rfl
        _ ≤ ∑ i : Fin (m * m), e.exp i * aσ i :=
            Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (haσ_ge1 i)
        _ ≤ m := by omega
    have he_deg_ge : m ≤ e.degree := hdeg_ge (e, c) hec_ts
    have he_deg : e.degree = m := by omega
    have hec_ts' : (e, c) ∈ tropCircTerms C' := (hmem_ts' (e, c)).mpr ⟨hec_ts, he_deg⟩
    have he_alg_supp : e ∈ (tropToAlgCirc C').formalPoly.supp :=
      (tropToAlgCirc_supp_iff C' e).mpr ⟨c, hec_ts'⟩
    have hve_in_C' : varSupport e ∈ polySup (tropToAlgCirc C').formalPoly :=
      mem_polySup.mpr ⟨e, he_alg_supp, rfl⟩
    have hsub : varSupport e ⊆ permSet m σ := by
      intro i hi
      by_contra hnot
      have hi_pos : 1 ≤ e.exp i := mem_varSupport.mp hi
      have haσ_i : aσ i = m + 1 := by
        dsimp only [aσ]
        exact ite_eq_right_iff.mpr (fun hp => False.elim (hnot hp))
      have hsingle : m + 1 ≤ ∑ j : Fin (m * m), e.exp j * aσ j := by
        calc m + 1
            = 1 * (m + 1) := by ring
          _ ≤ e.exp i * aσ i := by rw [haσ_i]; exact Nat.mul_le_mul_right _ hi_pos
          _ ≤ _ := Finset.single_le_sum (f := fun j => e.exp j * aσ j)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hve_in_perm : varSupport e ∈ polySup (permSubsetPoly m Finset.univ) :=
      hleft _ hve_in_C'
    rw [polySup_permSubsetPoly] at hve_in_perm
    obtain ⟨τ, _, hτ_eq⟩ := Finset.mem_image.mp hve_in_perm
    have hcard_eq : (varSupport e).card = (permSet m σ).card := by
      rw [← hτ_eq, card_permSet, card_permSet]
    have heq_sets : varSupport e = permSet m σ :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    exact heq_sets ▸ hve_in_C'

/-- **Tropical `Isol'_m` Lower Bound (`jukna16_theorem2_isolPrime_tropical_lb`, `[JUK16-0BB]`):**
For every `m ≥ 2`, any well-formed tropical `{min, +}` circuit computing `lin(Isol'_m)` requires
exponential size `2 ^ ((m + 2) / 3) ≤ T(lin(Isol'_m))`. -/
theorem jukna16_theorem2_isolPrime_tropical_lb {m : Nat} (hm : 2 ≤ m) :
    2 ^ ((m + 2) / 3) ≤ tropicalComplexity (isolPrimeLinPoly m) := by
  refine le_tropicalComplexity_of_forall fun C hWF hcomp => ?_
  let C_alg := tropToAlgCirc (pruneMinDegTropCirc C)
  have hWF_alg : C_alg.WellFormed := tropToAlgCirc_wf (pruneMinDegTropCirc_wf hWF)
  have hpsup : polySup C_alg.formalPoly = polySup (permSubsetPoly m Finset.univ) :=
    isolPrime_pruneMinDeg_polySup_eq hm hWF hcomp
  have happrox : ApproxSupPoly C_alg
      (MonoFormalPoly.addPoly (permSubsetPoly m Finset.univ) (MonoFormalPoly.zeroPoly (m * m))) := by
    unfold ApproxSupPoly
    rw [hpsup, polySup_addPoly]
    ext u
    simp [polySup, MonoFormalPoly.zeroPoly]
  have hg_len : ∀ u ∈ polySup (permSubsetPoly m Finset.univ), m ≤ u.card := by
    intro u hu
    rw [polySup_permSubsetPoly] at hu
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hu
    rw [card_permSet]
  have hh_len : ∀ v ∈ polySup (MonoFormalPoly.zeroPoly (m * m)), 3 * v.card < m := by
    intro v hv
    simp [polySup, MonoFormalPoly.zeroPoly] at hv
  obtain ⟨r, hlo, hhi, hle⟩ := jukna16_theorem8_approx hm hWF_alg happrox hg_len hh_len
  have hsup_card : (polySup (permSubsetPoly m Finset.univ)).card = m.factorial := by
    rw [polySup_permSubsetPoly, Finset.card_image_of_injective _ (permSet_injective m)]
    simp [Fintype.card_perm]
  have hhd1 : hashDeg r (polySup (permSubsetPoly m Finset.univ)) ≤ (m - r).factorial :=
    hashDeg_permSubsetPoly_le Finset.univ
  have hhd2 : hashDeg (m - r) (polySup (permSubsetPoly m Finset.univ)) ≤ (m - (m - r)).factorial :=
    hashDeg_permSubsetPoly_le Finset.univ
  have hrr : m - (m - r) = r := by omega
  rw [hrr] at hhd2
  have hmul : hashDeg r (polySup (permSubsetPoly m Finset.univ)) *
      hashDeg (m - r) (polySup (permSubsetPoly m Finset.univ)) ≤ r.factorial * (m - r).factorial := by
    rw [Nat.mul_comm r.factorial]
    exact Nat.mul_le_mul hhd1 hhd2
  rw [hsup_card] at hle
  have hle_fac : m.factorial ≤ C_alg.size * (r.factorial * (m - r).factorial) :=
    le_trans hle (Nat.mul_le_mul_left _ hmul)
  have hchoose_eq := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ m)
  have hpos : 0 < r.factorial * (m - r).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hchoose_le : m.choose r ≤ C_alg.size := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc
      m.choose r * (r.factorial * (m - r).factorial)
        = m.choose r * r.factorial * (m - r).factorial := by ring
      _ = m.factorial := hchoose_eq
      _ ≤ C_alg.size * (r.factorial * (m - r).factorial) := hle_fac
  have hbound := choose_third_le_choose_balanced hm hlo hhi
  have hsz_eq : C_alg.size = C.size := by simp [C_alg]
  rw [hsz_eq] at hchoose_le
  exact le_trans hbound.1 (le_trans hbound.2 hchoose_le)

/-- Concrete `K_{2,2}` `{min, +}` witness circuit containing `Per_2` (`x₀ + x₃` and `x₁ + x₂`)
together with a strictly higher-degree cubic monomial `x₀ + x₁ + x₂` (degree `3`). -/
def k22MinDegSliceCirc : TropPolyCirc 4 where
  gates :=
    [ .mul (.var 0) (.var 3)
    , .mul (.var 1) (.var 2)
    , .mul (.var 0) (.var 1)
    , .mul (.gate 2) (.var 2)
    , .add (.gate 1) (.gate 3)
    , .add (.gate 0) (.gate 4) ]
  output := .gate 5

/-- Concrete negative control `{min, +}` circuit computing `2 * x₀ = x₀ + x₀` (degree `2` on
variable `0` alone). -/
def bad2x0TermCirc : TropPolyCirc 4 where
  gates := [.mul (.var 0) (.var 0)]
  output := .gate 0

/-- **Concrete `K_{2,2}` Positive Min-Degree Slice Witness (`k22_positive_minDeg_slice_witness`):**
Pruning `k22MinDegSliceCirc` replaces the degree-`3` branch (`x₀ + x₁ + x₂`) with `.top` and retains
the exact `2` permutation supports `{ {0, 3}, {1, 2} } = polySup (Per_2)`. -/
theorem k22_positive_minDeg_slice_witness :
    k22MinDegSliceCirc.WellFormed ∧
      (pruneMinDegTropCirc k22MinDegSliceCirc).WellFormed ∧
      minDegTropWire (minDegTropGates k22MinDegSliceCirc.gates []) k22MinDegSliceCirc.output = some 2 ∧
      (tropCircTerms (pruneMinDegTropCirc k22MinDegSliceCirc) =
        [(Monomial.single 0 + Monomial.single 3, 0),
         (Monomial.single 1 + Monomial.single 2, 0)]) ∧
      polySup (tropToAlgCirc (pruneMinDegTropCirc k22MinDegSliceCirc)).formalPoly =
        polySup (permSubsetPoly 2 Finset.univ) := by
  have hwf : k22MinDegSliceCirc.WellFormed := by
    refine ⟨by decide, fun i hi => ?_⟩
    simp only [k22MinDegSliceCirc, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [k22MinDegSliceCirc] <;> decide
  have hwf' := pruneMinDegTropCirc_wf hwf
  have hdeg : minDegTropWire (minDegTropGates k22MinDegSliceCirc.gates [])
      k22MinDegSliceCirc.output = some 2 := by decide
  have hts : tropCircTerms (pruneMinDegTropCirc k22MinDegSliceCirc) =
      [(Monomial.single 0 + Monomial.single 3, 0),
       (Monomial.single 1 + Monomial.single 2, 0)] := by decide
  have hpsup : polySup (tropToAlgCirc (pruneMinDegTropCirc k22MinDegSliceCirc)).formalPoly =
      polySup (permSubsetPoly 2 Finset.univ) := by
    ext s
    rw [mem_polySup]
    simp_rw [tropToAlgCirc_supp_iff, hts]
    rw [polySup_permSubsetPoly]
    constructor
    · rintro ⟨m, ⟨c, hmc⟩, rfl⟩
      rcases List.mem_cons.mp hmc with h0 | h1
      · have hm : m = Monomial.single 0 + Monomial.single 3 := congrArg Prod.fst h0
        subst hm
        refine Finset.mem_image.mpr ⟨Equiv.refl (Fin 2), Finset.mem_univ _, ?_⟩
        rw [varSupport_add, varSupport_single, varSupport_single]
        decide
      · rcases List.mem_singleton.mp h1 with h1'
        have hm : m = Monomial.single 1 + Monomial.single 2 := congrArg Prod.fst h1'
        subst hm
        refine Finset.mem_image.mpr ⟨Equiv.swap (0 : Fin 2) 1, Finset.mem_univ _, ?_⟩
        rw [varSupport_add, varSupport_single, varSupport_single]
        decide
    · intro hs
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hs
      have h2perm : σ = Equiv.refl (Fin 2) ∨ σ = Equiv.swap (0 : Fin 2) 1 := by
        by_cases h0 : σ 0 = 0
        · left
          ext i
          fin_cases i
          · simp [h0]
          · have hne : σ 1 ≠ 0 := fun h1 => by
              have hinj := σ.injective (h1.trans h0.symm)
              cases hinj
            have hlt := (σ 1).2
            change (σ 1).1 = 1
            have : (σ 1).1 ≠ 0 := fun hz => hne (Fin.ext hz)
            omega
        · right
          have h01 : σ 0 = 1 := by
            have hlt := (σ 0).2
            apply Fin.ext
            change (σ 0).1 = 1
            have : (σ 0).1 ≠ 0 := fun hz => h0 (Fin.ext hz)
            omega
          ext i
          fin_cases i
          · simp [h01]
          · have hne : σ 1 ≠ 1 := fun h1 => by
              have hinj := σ.injective (h1.trans h01.symm)
              cases hinj
            have hlt := (σ 1).2
            change (σ 1).1 = 0
            have : (σ 1).1 ≠ 1 := fun hz => hne (Fin.ext hz)
            omega
      rcases h2perm with rfl | rfl
      · refine ⟨Monomial.single 0 + Monomial.single 3, ⟨0, by simp⟩, ?_⟩
        rw [varSupport_add, varSupport_single, varSupport_single]; decide
      · refine ⟨Monomial.single 1 + Monomial.single 2, ⟨0, by simp⟩, ?_⟩
        rw [varSupport_add, varSupport_single, varSupport_single]; decide
  exact ⟨hwf, hwf', hdeg, hts, hpsup⟩

/-- **Concrete `2x₀` Negative Control (`bad2x0_rejected_against_isol2`):**
At input `a = ![1, 3, 3, 3]`, `bad2x0TermCirc` evaluates to `.finite 2`, strictly less than
`tropEvalPoly (isolPrimeLinPoly 2) a = .finite 4`, certifying that `2 * x₀` cannot compute
`lin(Isol'_2)` or `Per_2`. -/
theorem bad2x0_rejected_against_isol2 :
    let a : Fin 4 → Nat := ![1, 3, 3, 3]
    bad2x0TermCirc.WellFormed ∧
      bad2x0TermCirc.eval a = .finite 2 ∧
      tropEvalPoly (permSubsetPoly 2 Finset.univ) a = .finite 4 ∧
      tropEvalPoly (isolPrimeLinPoly 2) a = .finite 4 ∧
      ¬bad2x0TermCirc.ComputesTrop (isolPrimeLinPoly 2) := by
  intro a
  have hwf : bad2x0TermCirc.WellFormed := by
    refine ⟨by decide, fun i hi => ?_⟩
    simp only [bad2x0TermCirc, List.length_singleton] at hi
    interval_cases i; simp [bad2x0TermCirc]; decide
  have hev_bad : bad2x0TermCirc.eval a = .finite 2 := by decide
  have hperm_val : tropEvalPoly (permSubsetPoly 2 Finset.univ) a = .finite 4 := by
    have hle := tropEvalPoly_le_mem (P := permSubsetPoly 2 Finset.univ)
      (Finset.mem_image_of_mem _ (Finset.mem_univ (Equiv.refl (Fin 2)))) a
    have hsum_id : ∑ i : Fin 4, (permMonomial (Equiv.refl (Fin 2))).exp i * a i = 4 := by
      have hvs := varSupport_permMonomial 2 (Equiv.refl (Fin 2))
      have hexp : ∀ i : Fin 4, (permMonomial (Equiv.refl (Fin 2))).exp i =
          if i = 0 ∨ i = 3 then 1 else 0 := by
        intro i; fin_cases i <;> decide
      simp [hexp, a, Fin.sum_univ_four]
    rw [hsum_id] at hle
    have hge : tropLe (.finite 4) (tropEvalPoly (permSubsetPoly 2 Finset.univ) a) := by
      rw [le_tropEvalPoly_iff]
      intro m hm
      rw [tropLe_finite_iff]
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hm
      have h2perm : σ = Equiv.refl (Fin 2) ∨ σ = Equiv.swap (0 : Fin 2) 1 := by
        by_cases h0 : σ 0 = 0
        · left; ext i; fin_cases i
          · simp [h0]
          · have hne : σ 1 ≠ 0 := fun h1 => by cases σ.injective (h1.trans h0.symm)
            have hlt := (σ 1).2; change (σ 1).1 = 1
            have : (σ 1).1 ≠ 0 := fun hz => hne (Fin.ext hz); omega
        · right
          have h01 : σ 0 = 1 := by
            have hlt := (σ 0).2; apply Fin.ext; change (σ 0).1 = 1
            have : (σ 0).1 ≠ 0 := fun hz => h0 (Fin.ext hz); omega
          ext i; fin_cases i
          · simp [h01]
          · have hne : σ 1 ≠ 1 := fun h1 => by cases σ.injective (h1.trans h01.symm)
            have hlt := (σ 1).2; change (σ 1).1 = 0
            have : (σ 1).1 ≠ 1 := fun hz => hne (Fin.ext hz); omega
      rcases h2perm with rfl | rfl
      · exact Int.ofNat_le.mpr (le_of_eq hsum_id.symm)
      · have hsum_sw : ∑ i : Fin 4, (permMonomial (Equiv.swap (0 : Fin 2) 1)).exp i * a i = 6 := by
          have hexp : ∀ i : Fin 4, (permMonomial (Equiv.swap (0 : Fin 2) 1)).exp i =
              if i = 1 ∨ i = 2 then 1 else 0 := by
            intro i; fin_cases i <;> decide
          simp [hexp, a, Fin.sum_univ_four]
        change (4 : ℤ) ≤ ∑ i : Fin 4, (permMonomial (Equiv.swap (0 : Fin 2) 1)).exp i * a i
        omega
    exact tropLe_antisymm hle hge
  have hisol_val : tropEvalPoly (isolPrimeLinPoly 2) a = .finite 4 := by
    obtain ⟨hdeg, hmem⟩ := isolPrimeLinPoly_deg_and_mem (by decide : 2 ≤ 2)
    have hle := tropEvalPoly_le_mem (hmem (Equiv.refl (Fin 2))) a
    have hsum_id : ∑ i : Fin 4, (permMonomial (Equiv.refl (Fin 2))).exp i * a i = 4 := by
      have hexp : ∀ i : Fin 4, (permMonomial (Equiv.refl (Fin 2))).exp i =
          if i = 0 ∨ i = 3 then 1 else 0 := by
        intro i; fin_cases i <;> decide
      simp [hexp, a, Fin.sum_univ_four]
    rw [hsum_id] at hle
    have hge : tropLe (.finite 4) (tropEvalPoly (isolPrimeLinPoly 2) a) := by
      rw [le_tropEvalPoly_iff]
      intro k hk
      rw [tropLe_finite_iff]
      have hk_deg := hdeg k hk
      have hk_card : 2 ≤ (varSupport k).card := by
        rw [← linPoly_supp_degree_eq_card hk]; exact hk_deg
      have ha_cases : 4 ≤ ∑ i : Fin 4, k.exp i * a i := by
        by_cases h0 : (0 : Fin 4) ∈ varSupport k
        · obtain ⟨j, hj, hj0⟩ : ∃ j ∈ varSupport k, j ≠ 0 := by
            by_contra hnone
            push Not at hnone
            have hsub : varSupport k ⊆ {0} := fun x hx => Finset.mem_singleton.mpr (hnone x hx)
            have := Finset.card_le_card hsub
            simp at this
            omega
          have h0pos : 1 ≤ k.exp 0 := mem_varSupport.mp h0
          have hjpos : 1 ≤ k.exp j := mem_varSupport.mp hj
          have haj : a j = 3 := by fin_cases j <;> simp_all [a]
          have hpair : ∑ i ∈ ({0, j} : Finset (Fin 4)), k.exp i * a i ≤
              ∑ i : Fin 4, k.exp i * a i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
          rw [Finset.sum_pair hj0.symm] at hpair
          have ha0 : a 0 = 1 := rfl
          nlinarith
        · have hall3 : ∀ i ∈ varSupport k, 3 ≤ a i := fun i hi => by
            have hi0 : i ≠ 0 := fun h => h0 (h ▸ hi)
            fin_cases i <;> simp_all [a]
          have hsub : ∑ i ∈ varSupport k, k.exp i * a i ≤ ∑ i : Fin 4, k.exp i * a i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
          have h3 : 3 * (varSupport k).card ≤ ∑ i ∈ varSupport k, k.exp i * a i := by
            calc 3 * (varSupport k).card
                = ∑ _i ∈ varSupport k, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ i ∈ varSupport k, k.exp i * a i := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  have hipos : 1 ≤ k.exp i := mem_varSupport.mp hi
                  have hai := hall3 i hi
                  nlinarith
          omega
      exact Int.ofNat_le.mpr ha_cases
    exact tropLe_antisymm hle hge
  refine ⟨hwf, hev_bad, hperm_val, hisol_val, fun hcomp => ?_⟩
  have heq := hcomp a
  rw [hev_bad, hisol_val] at heq
  cases heq

private def tropBigMinAux {N : Nat} :
    List (TropPolyWire N) → List (TropPolyGate N) → List (TropPolyGate N) × TropPolyWire N
  | [], gs => (gs, .top)
  | [w], gs => (gs, w)
  | w :: w' :: ws, gs =>
      let res := tropBigMinAux (w' :: ws) gs
      (res.1 ++ [.add w res.2], .gate res.1.length)

private theorem tropBigMinAux_spec {N : Nat} :
    ∀ (ws : List (TropPolyWire N)) (gs : List (TropPolyGate N))
      (b : Nat), gs.length = b →
      (∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true) →
      (∀ w ∈ ws, w.valid b = true) →
      (∀ (i : Nat) (hi : i < (tropBigMinAux ws gs).1.length),
        (tropBigMinAux ws gs).1[i].valid i = true) ∧
      (tropBigMinAux ws gs).2.valid (tropBigMinAux ws gs).1.length = true ∧
      gs.length ≤ (tropBigMinAux ws gs).1.length ∧
      (∃ ext, (tropBigMinAux ws gs).1 = gs ++ ext) ∧
      (ws ≠ [] → (tropBigMinAux ws gs).1.length ≤ gs.length + (ws.length - 1)) ∧
      ∀ (x : Fin N → TropInt),
        (tropBigMinAux ws gs).2.eval x (evalTropPolyGates x (tropBigMinAux ws gs).1 []) =
          ws.foldl (fun acc w => tropAdd acc (w.eval x (evalTropPolyGates x gs []))) .top := by
  intro ws
  induction ws with
  | nil =>
      intro gs b _ hWF _
      exact ⟨hWF, rfl, le_refl _, ⟨[], by simp [tropBigMinAux]⟩, fun h => absurd rfl h,
        fun _ => rfl⟩
  | cons w rest ih =>
      intro gs b hgs_len hWF hws
      cases rest with
      | nil =>
          refine ⟨hWF, ?_, le_refl _, ⟨[], by simp [tropBigMinAux]⟩, fun _ => by simp [tropBigMinAux],
            fun x => by simp [tropBigMinAux]⟩
          exact hgs_len ▸ hws w List.mem_cons_self
      | cons w' ws =>
          obtain ⟨hWF₁, hv₁, hlen₁, ⟨ext₁, hext₁⟩, hsz₁, hev₁⟩ :=
            ih gs b hgs_len hWF (fun u hu => hws u (List.mem_cons_of_mem w hu))
          let s₁ := tropBigMinAux (w' :: ws) gs
          have hw_val : w.valid s₁.1.length = true := by
            have h0 := hgs_len ▸ hws w List.mem_cons_self
            have hlen₁' : gs.length ≤ s₁.1.length := hlen₁
            cases w with
            | const _ | top | var _ => rfl
            | gate idx =>
                simp only [TropPolyWire.valid, decide_eq_true_eq] at h0 ⊢
                omega
          let gs₂ := s₁.1 ++ [TropPolyGate.add w s₁.2]
          have hWF₂ : ∀ (i : Nat) (hi : i < gs₂.length), gs₂[i].valid i = true := by
            intro i hi
            simp only [gs₂, List.length_append, List.length_singleton] at hi
            by_cases hlt : i < s₁.1.length
            · simp only [gs₂, List.getElem_append_left hlt]; exact hWF₁ i hlt
            · have heq_i : i = s₁.1.length := by omega
              subst heq_i
              simp only [gs₂, List.getElem_append_right (le_refl _), Nat.sub_self,
                List.getElem_cons_zero, TropPolyGate.valid, Bool.and_eq_true]
              exact ⟨hw_val, hv₁⟩
          refine ⟨hWF₂, by simp [tropBigMinAux, TropPolyWire.valid],
            by dsimp only [tropBigMinAux, s₁] at *; simp only [List.length_append, List.length_singleton]; omega,
            ⟨ext₁ ++ [.add w s₁.2], by
              dsimp only [tropBigMinAux, s₁]; rw [hext₁, List.append_assoc]⟩,
            fun _ => by
              have h1 := hsz₁ (List.cons_ne_nil _ _)
              dsimp only [tropBigMinAux, s₁] at h1 ⊢
              simp only [List.length_append, List.length_cons, List.length_nil,
                Nat.add_sub_cancel] at h1 ⊢
              omega,
            fun x => ?_⟩
          dsimp only [tropBigMinAux]
          change (TropPolyWire.gate s₁.1.length).eval x
              (evalTropPolyGates x (s₁.1 ++ [TropPolyGate.add w s₁.2]) []) = _
          have hfold : evalTropPolyGates x (s₁.1 ++ [.add w s₁.2]) [] =
              evalTropPolyGates x s₁.1 [] ++
                [(TropPolyGate.add w s₁.2).eval x (evalTropPolyGates x s₁.1 [])] := by
            unfold evalTropPolyGates; rw [List.foldl_append]; rfl
          have hlen_eval : (evalTropPolyGates x s₁.1 []).length = s₁.1.length := by
            rw [evalTropPolyGates_len_local]; simp
          rw [hfold]
          simp only [TropPolyWire.eval, List.getD_eq_getElem?_getD, ← hlen_eval,
            List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some, TropPolyGate.eval]
          have hw_ext : w.eval x (evalTropPolyGates x s₁.1 []) =
              w.eval x (evalTropPolyGates x gs []) := by
            have h0 := hws w List.mem_cons_self
            cases w with
            | const _ | top | var _ => rfl
            | gate idx =>
                have hlt_gs : idx < gs.length := hgs_len ▸ of_decide_eq_true h0
                have hlen_gs := evalTropPolyGates_len_local x gs []
                rw [List.length_nil, Nat.zero_add] at hlen_gs
                rw [hext₁]
                change (evalTropPolyGates x (gs ++ ext₁) []).getD idx .top =
                  (evalTropPolyGates x gs []).getD idx .top
                unfold evalTropPolyGates
                rw [List.foldl_append]
                exact evalTropPolyGates_pref_local x ext₁ _ idx (by
                  change idx < (evalTropPolyGates x gs []).length; omega)
          change tropAdd (w.eval x (evalTropPolyGates x s₁.1 []))
              (s₁.2.eval x (evalTropPolyGates x s₁.1 [])) =
            List.foldl (fun acc u => tropAdd acc (u.eval x (evalTropPolyGates x gs [])))
              .top (w :: w' :: ws)
          rw [hw_ext, hev₁ x]
          conv_rhs =>
            rw [List.foldl_cons, top_tropAdd, foldl_tropAdd_init_local]

/-- Tropical upper bound `T(Per_m + ∑_{i, j} x_{ij}) ≤ m * m` for all `m ≥ 1`. -/
theorem permPlusVarSum_trop_upper {m : Nat} (hm : 1 ≤ m) :
    tropicalComplexity
      (MonoFormalPoly.addPoly (permSubsetPoly m Finset.univ) (matrixVarSumPoly m)) ≤ m * m := by
  let ws : List (TropPolyWire (m * m)) := (List.finRange (m * m)).map TropPolyWire.var
  let res := tropBigMinAux ws []
  let C : TropPolyCirc (m * m) := ⟨res.1, res.2⟩
  have hspec := tropBigMinAux_spec ws [] 0 rfl (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun w hw => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; rfl)
  have hWF : C.WellFormed := ⟨hspec.2.1, hspec.1⟩
  have hws_ne : ws ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp only [ws, List.length_map, List.length_finRange, List.length_nil] at this
    have hpos : 0 < m * m := Nat.mul_pos hm hm
    omega
  have hsz : C.size ≤ m * m := by
    have h1 := hspec.2.2.2.2.1 hws_ne
    simp only [ws, List.length_nil, List.length_map, List.length_finRange, Nat.zero_add] at h1
    exact le_trans h1 (Nat.sub_le _ 1)
  have hcomp : C.ComputesTrop
      (MonoFormalPoly.addPoly (permSubsetPoly m Finset.univ) (matrixVarSumPoly m)) := by
    intro a
    unfold TropPolyCirc.eval
    dsimp only [C]
    rw [hspec.2.2.2.2.2]
    let f := MonoFormalPoly.addPoly (permSubsetPoly m Finset.univ) (matrixVarSumPoly m)
    have hC_fold : (ws.foldl (fun acc w => tropAdd acc
        (w.eval (fun j => .finite (a j : ℤ)) (evalTropPolyGates (fun j => .finite (a j : ℤ)) [] []))) .top) =
        (List.finRange (m * m)).foldl
          (fun acc idx => tropAdd acc (.finite (a idx : ℤ))) .top := by
      simp [ws, List.foldl_map, TropPolyWire.eval]
    rw [hC_fold]
    have hle_each : ∀ idx : Fin (m * m),
        tropLe (tropEvalPoly f a) (.finite (a idx : ℤ)) := by
      intro idx
      have hmem_s : Monomial.single idx ∈ f.supp := by
        unfold f MonoFormalPoly.addPoly matrixVarSumPoly
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ idx))
      have hle := tropEvalPoly_le_mem hmem_s a
      simpa [Monomial.single_exp] using hle
    have hmin_le : ∀ idx : Fin (m * m),
        tropLe ((List.finRange (m * m)).foldl
          (fun acc j => tropAdd acc (.finite (a j : ℤ))) .top) (.finite (a idx : ℤ)) := by
      intro idx
      have hfold : ∀ (xs : List (Fin (m * m))), idx ∈ xs →
          tropLe (xs.foldl (fun acc j => tropAdd acc (.finite (a j : ℤ))) .top)
            (.finite (a idx : ℤ)) := by
        intro xs hxs
        induction xs with
        | nil => cases hxs
        | cons x xs ih =>
            simp only [List.foldl_cons, top_tropAdd]
            rw [foldl_tropAdd_init_local]
            rcases List.mem_cons.mp hxs with rfl | hrest
            · exact tropAdd_le_left _ _
            · exact tropLe_trans (tropAdd_le_right _ _) (ih hrest)
      exact hfold (List.finRange (m * m)) (List.mem_finRange idx)
    have hle_f : tropLe (tropEvalPoly f a)
        ((List.finRange (m * m)).foldl (fun acc j => tropAdd acc (.finite (a j : ℤ))) .top) := by
      have hfold : ∀ (xs : List (Fin (m * m))) (init : TropInt),
          tropLe (tropEvalPoly f a) init →
          tropLe (tropEvalPoly f a)
            (xs.foldl (fun acc j => tropAdd acc (.finite (a j : ℤ))) init) := by
        intro xs
        induction xs with
        | nil => intro init h; exact h
        | cons x xs ih =>
            intro init hinit
            simp only [List.foldl_cons]
            exact ih _ ((tropLe_tropAdd_iff _ _ _).mpr ⟨hinit, hle_each x⟩)
      exact hfold (List.finRange (m * m)) .top (tropLe_top _)
    have hge_f : tropLe
        ((List.finRange (m * m)).foldl (fun acc j => tropAdd acc (.finite (a j : ℤ))) .top)
        (tropEvalPoly f a) := by
      rw [le_tropEvalPoly_iff]
      intro k hk
      unfold f MonoFormalPoly.addPoly at hk
      rcases Finset.mem_union.mp hk with hperm | hvar
      · unfold permSubsetPoly at hperm
        obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hperm
        let i0 : Fin m := ⟨0, hm⟩
        have hm0 := hmin_le (matIdx i0 (σ i0))
        have hle_sum : a (matIdx i0 (σ i0)) ≤ ∑ idx : Fin (m * m), (permMonomial σ).exp idx * a idx := by
          calc a (matIdx i0 (σ i0))
              = (permMonomial σ).exp (matIdx i0 (σ i0)) * a (matIdx i0 (σ i0)) := by
                  simp [permMonomial_exp_matIdx]
            _ ≤ _ := Finset.single_le_sum (f := fun idx => (permMonomial σ).exp idx * a idx)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ (matIdx i0 (σ i0)))
        exact tropLe_trans hm0 (by rw [tropLe_finite_iff]; exact Int.ofNat_le.mpr hle_sum)
      · unfold matrixVarSumPoly at hvar
        obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hvar
        simpa [Monomial.single_exp] using hmin_le idx
    exact tropLe_antisymm hge_f hle_f
  exact le_trans (tropicalComplexity_le_of_exists hWF hcomp) hsz

/-- **Proposition 16 & Ring-Subtraction Contrast (`jukna16_prop16_tropical_vs_counting_incomparable`):**
Establishes full incomparability between tropical complexity `T` and monotone counting complexity
`C_{0/1}`, paired with the subtraction-free vs. ring-subtraction matrix separation:
1. For `m ≥ 4`, `f = Per_m + ∑ x_{ij}` has `T(f) ≤ m^2` and `2 ^ ((m + 2) / 3) ≤ C_{0/1}(f)`.
2. For `m ≥ 2`, `g = lin(Isol'_m)` has `C_{0/1}(g) ≤ 2 * m^2` and `2 ^ ((m + 2) / 3) ≤ T(g)`.
3. Subtraction-free tropical circuits vs. Strassen / ring-subtraction circuits obey
   `PNP.TropicalSemiring.tropical_vs_ring_subtraction_contrast`. -/
theorem jukna16_prop16_tropical_vs_counting_incomparable :
    (∀ {m : Nat}, 4 ≤ m →
      let f := MonoFormalPoly.addPoly (permSubsetPoly m Finset.univ) (matrixVarSumPoly m)
      tropicalComplexity f ≤ m * m ∧ 2 ^ ((m + 2) / 3) ≤ countingComplexity f) ∧
    (∀ {m : Nat}, 2 ≤ m →
      let g := isolPrimeLinPoly m
      countingComplexity g ≤ 2 * m * m ∧ 2 ^ ((m + 2) / 3) ≤ tropicalComplexity g) ∧
    (type_of% @tropical_vs_ring_subtraction_contrast) := by
  refine ⟨fun {m} hm => ?_, fun {m} hm => ?_, @tropical_vs_ring_subtraction_contrast⟩
  · exact ⟨permPlusVarSum_trop_upper (by omega), (jukna16_theorem3_per_plus_sum hm).2⟩
  · exact ⟨(jukna16_theorem2_isolPrime hm).1, jukna16_theorem2_isolPrime_tropical_lb hm⟩

end PNP.Jukna16TropicalSliceProp16Theorem

