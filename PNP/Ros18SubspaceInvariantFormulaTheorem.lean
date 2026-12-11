/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Ros18LinearSubspaceStretchCore
import PNP.RazTalAC0FourierTailCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subspace-Invariant `AC⁰` Formula Bounds, Cycle-Space Witnesses, & Query Bounds (`Ros18`)

This module formalizes the remaining core theorems of Benjamin Rossman, *Subspace-Invariant `AC⁰`
Formulas*, *Logical Methods in Computer Science* **15**(3):3:1–3:12 (2019),
`https://doi.org/10.23638/LMCS-15(3:3)2019` (`arXiv:1806.04831`), with zero external black boxes:

1. **Deduplicated `RosFormula` & Full `AC0Formula` Bridge (`§2.1`–`§2.2`):**
   - `RosFormula n d`: depth-indexed `AC⁰` formulas whose internal nodes store nonempty `Finset`s of
     depth-`d` children, with `size` counting depth-`1` subformulas (`leafsize` counting depth-`0`
     leaves), `𝔽₂^n` literal-flipping action `act`, and De Morgan duality `dual`.
   - Full bidirectional bridge to `PNP.RazTalAC0FourierTailCore.AC0Formula` (`toAC0Formula` and
     `ofAC0Formula`), preserving semantics, exact depth, and `size ≤ gateCount`.
2. **`P`-Invariant `PARITY_n` Upper Bound (`Proposition 2.1`, `§2.3`):**
   - Constructive `evenWeightSubspace n`-invariant depth-`(d + 1)` formulas for `PARITY_n` with
     either `.or` or `.and` output gate, achieving `leafsize ≤ n * 2^{d * n^{1/d}}` in general and
     `leafsize ≤ n * 2^{d * (n^{1/d} - 1)}` whenever `n` is an exact `d`-th power.
3. **Depth-2 Base Case (`Lemma 4.1`), Weighted AM-GM (`Lemma 4.2`), & `Theorem 1.1` (`§4`):**
   - `depth2_subspace_nonconst_lb` (`Lemma 4.1`): `size ≥ 2^{m - 1}` and `leafsize ≥ m * 2^{m - 1}`
     without `U`-invariance at depth `2`.
   - `am_gm_power_ineq` (`Lemma 4.2`), repaired Equation (4.3) (`d * m^{1/d}` via Weighted AM-GM),
     and `eq43_printed_typo_counterexample` refuting the printed `d * (m / a)^{1/d}` at
     `(d, m, a) = (2, 1, 1/2)`.
   - `subspaceInv_ac0_formula_lb` (`Theorem 1.1`): `size ≥ 2^{d(m^{1/d} - 1)}` for every
     `U`-invariant depth-`(d + 1)` formula non-constant on `V ⊃ U`, plus `PARITY_n` and
     `AC0Formula` corollaries.
4. **Cycle-Space Formulas (`§5.1`) & `d`-Round Linear-Query Lower Bounds (`§5.2`):**
   - Exact characterization `perpSubspace (cycleSpace G) = cutSpace G`, giving
     `m = |E(G)| - maxCut(G)` for every non-bipartite loopless graph `G`, `cycleSpace_ac0_formula_lb`,
     and kernel-checked `decide` witnesses for `K₃`, `K₄`, `C₅`, and `K₅`.
   - `linearQuery_subspace_search_lb` (`§5.2`): `d(m^{1/d} - 1)` lower bound on deterministic
     `d`-round linear-query algorithms solving the `V \ U` search problem.
-/

set_option autoImplicit false

namespace PNP.Ros18SubspaceInvariantFormulaTheorem

open scoped BigOperators
open PNP.Ros18LinearSubspaceStretchCore
open PNP.RazTalAC0FourierTailCore (DecisionTree AC0Formula)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: `RosFormula`, Group Action, Duality, and `AC0Formula` Bridge -/

/-- Gate kind for unbounded fan-in Boolean formulas (`AND` / `OR`). -/
inductive GateKind : Type
  | and
  | or
  deriving DecidableEq

/-- Dual gate kind swapping `AND` and `OR`. -/
def GateKind.dual : GateKind → GateKind
  | .and => .or
  | .or => .and

/-- `GateKind.dual` is an involution. -/
@[simp] theorem GateKind.dual_dual (k : GateKind) : k.dual.dual = k := by
  cases k <;> rfl

/-- Depth-0 atoms (`0`, `1`, `X_i`, `¬X_i`) over `n` Boolean variables. -/
inductive RosAtom (n : ℕ) : Type
  | const (b : Bool)
  | var (i : Fin n) (pos : Bool)
  deriving DecidableEq

/-- Evaluate an atom on `x : F2Vec n`. -/
def RosAtom.eval {n : ℕ} : RosAtom n → F2Vec n → Bool
  | .const b, _ => b
  | .var i pos, x => decide (x i = 1) == pos

/-- `𝔽₂^n` negation-flipping action on atoms. -/
def RosAtom.act {n : ℕ} (u : F2Vec n) : RosAtom n → RosAtom n
  | .const b => .const b
  | .var i pos => .var i (if u i = 0 then pos else !pos)

/-- Dual atom negating its Boolean value. -/
def RosAtom.dual {n : ℕ} : RosAtom n → RosAtom n
  | .const b => .const (!b)
  | .var i pos => .var i (!pos)

@[simp] private theorem eval_atom_act {n : ℕ} (u x : F2Vec n) (a : RosAtom n) :
    (a.act u).eval x = a.eval (x + u) := by
  cases a with
  | const b => rfl
  | var i pos =>
      simp only [RosAtom.act, RosAtom.eval, Pi.add_apply]
      rcases zmod2_cases (u i) with hui | hui <;> rcases zmod2_cases (x i) with hxi | hxi <;>
        cases pos <;> simp [hui, hxi]

private theorem atom_act_zero {n : ℕ} (a : RosAtom n) : a.act 0 = a := by
  cases a with
  | const _ => rfl
  | var i pos => simp [RosAtom.act]

private theorem atom_act_add {n : ℕ} (u v : F2Vec n) (a : RosAtom n) :
    (a.act u).act v = a.act (u + v) := by
  cases a with
  | const _ => rfl
  | var i pos =>
      simp only [RosAtom.act, Pi.add_apply]
      rcases zmod2_cases (u i) with hui | hui <;> rcases zmod2_cases (v i) with hvi | hvi <;>
        (simp [hui, hvi]; try decide)

private theorem atom_dual_dual {n : ℕ} (a : RosAtom n) : a.dual.dual = a := by
  cases a with
  | const b => simp [RosAtom.dual]
  | var i pos => simp [RosAtom.dual]

private theorem atom_eval_dual {n : ℕ} (a : RosAtom n) (x : F2Vec n) :
    a.dual.eval x = !(a.eval x) := by
  cases a with
  | const b => rfl
  | var i pos => cases pos <;> simp [RosAtom.dual, RosAtom.eval]

private theorem atom_dual_act {n : ℕ} (u : F2Vec n) (a : RosAtom n) :
    (a.act u).dual = a.dual.act u := by
  cases a with
  | const b => rfl
  | var i pos =>
      simp only [RosAtom.act, RosAtom.dual]
      rcases zmod2_cases (u i) with hui | hui <;> simp [hui]

/-- Depth-indexed `AC⁰` formulas over `n` variables with nonempty `Finset`-deduplicated gate
children, matching Rossman's inductive hierarchy `F_d`. -/
def RosFormula (n : ℕ) : ℕ → Type
  | 0 => RosAtom n
  | d + 1 => GateKind × { G : Finset (RosFormula n d) // G.Nonempty }

/-- Recursive decidable equality on `RosFormula n d`. -/
def instDecidableEqRosFormula (n : ℕ) : ∀ d : ℕ, DecidableEq (RosFormula n d)
  | 0 => inferInstanceAs (DecidableEq (RosAtom n))
  | d + 1 =>
      let _ : DecidableEq (RosFormula n d) := instDecidableEqRosFormula n d
      inferInstanceAs (DecidableEq (GateKind × { G : Finset (RosFormula n d) // G.Nonempty }))

instance (n d : ℕ) : DecidableEq (RosFormula n d) := instDecidableEqRosFormula n d

/-- Evaluate a `RosFormula n d` on `x : F2Vec n`. -/
noncomputable def RosFormula.eval {n : ℕ} : ∀ {d : ℕ}, RosFormula n d → F2Vec n → Bool
  | 0, a, x => RosAtom.eval a x
  | _ + 1, (.and, G), x => G.1.toList.all fun g => g.eval x
  | _ + 1, (.or, G), x => G.1.toList.any fun g => g.eval x

/-- Evaluation criterion for `.and` formulas. -/
theorem RosFormula.eval_and_iff {n d : ℕ} (G : { s : Finset (RosFormula n d) // s.Nonempty })
    (x : F2Vec n) :
    RosFormula.eval (d := d + 1) (.and, G) x = true ↔ ∀ g ∈ G.1, g.eval x = true := by
  simp [RosFormula.eval, List.all_eq_true, Finset.mem_toList]

/-- Evaluation criterion for `.or` formulas. -/
theorem RosFormula.eval_or_iff {n d : ℕ} (G : { s : Finset (RosFormula n d) // s.Nonempty })
    (x : F2Vec n) :
    RosFormula.eval (d := d + 1) (.or, G) x = true ↔ ∃ g ∈ G.1, g.eval x = true := by
  simp [RosFormula.eval, List.any_eq_true, Finset.mem_toList]

/-- Leafsize of a `RosFormula n d` (number of depth-`0` subformula occurrences). -/
def RosFormula.leafsize {n : ℕ} : ∀ {d : ℕ}, RosFormula n d → ℕ
  | 0, _ => 1
  | _ + 1, (_, G) => ∑ g ∈ G.1, g.leafsize

/-- Size of a `RosFormula n d` (number of depth-`1` subformula occurrences, `0` at depth `0`). -/
def RosFormula.size {n : ℕ} : ∀ {d : ℕ}, RosFormula n d → ℕ
  | 0, _ => 0
  | 1, _ => 1
  | _ + 2, (_, G) => ∑ g ∈ G.1, g.size

/-- Every formula of depth `≥ 1` has `1 ≤ size F`. -/
theorem RosFormula.one_le_size {n : ℕ} : ∀ {d : ℕ} (F : RosFormula n (d + 1)), 1 ≤ F.size
  | 0, _ => le_rfl
  | d + 1, (_, G) => by
      obtain ⟨g, hg⟩ := G.2
      have hg1 : 1 ≤ g.size := RosFormula.one_le_size g
      calc 1 ≤ g.size := hg1
        _ ≤ ∑ g' ∈ G.1, g'.size := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hg
        _ = RosFormula.size (d := d + 2) (_, G) := rfl

/-- `size F ≤ leafsize F` for every `F : RosFormula n d`. -/
theorem RosFormula.size_le_leafsize {n : ℕ} : ∀ {d : ℕ} (F : RosFormula n d),
    F.size ≤ F.leafsize
  | 0, _ => Nat.zero_le _
  | 1, (_, G) => by
      obtain ⟨g, hg⟩ := G.2
      change 1 ≤ ∑ g' ∈ G.1, RosFormula.leafsize (d := 0) g'
      calc 1 = RosFormula.leafsize (d := 0) g := rfl
        _ ≤ ∑ g' ∈ G.1, RosFormula.leafsize (d := 0) g' :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hg
  | d + 2, (_, G) => by
      change ∑ g ∈ G.1, g.size ≤ ∑ g ∈ G.1, g.leafsize
      exact Finset.sum_le_sum fun g _ => RosFormula.size_le_leafsize g

/-- `𝔽₂^n` group action on `RosFormula n d` exchanging `X_i` and `¬X_i` where `u_i = 1`. -/
def RosFormula.act {n : ℕ} (u : F2Vec n) : ∀ {d : ℕ}, RosFormula n d → RosFormula n d
  | 0, a => RosAtom.act u a
  | _ + 1, (k, G) => (k, ⟨G.1.image (RosFormula.act u), G.2.image _⟩)

/-- Acting by `0` fixes every formula. -/
@[simp] theorem RosFormula.act_zero {n : ℕ} : ∀ {d : ℕ} (F : RosFormula n d), F.act 0 = F
  | 0, a => atom_act_zero a
  | d + 1, (k, G) => by
      simp only [RosFormula.act]
      congr 1
      apply Subtype.ext
      dsimp only
      have hcongr : G.1.image (RosFormula.act 0) = G.1.image id :=
        Finset.image_congr fun g _ => RosFormula.act_zero (d := d) g
      rw [hcongr, Finset.image_id]

/-- Group action law: `(F.act u).act v = F.act (u + v)`. -/
theorem RosFormula.act_add {n : ℕ} (u v : F2Vec n) :
    ∀ {d : ℕ} (F : RosFormula n d), (F.act u).act v = F.act (u + v)
  | 0, a => atom_act_add u v a
  | d + 1, (k, G) => by
      simp only [RosFormula.act]
      congr 1
      apply Subtype.ext
      dsimp only
      rw [Finset.image_image]
      exact Finset.image_congr fun g _ => RosFormula.act_add u v (d := d) g

/-- Acting twice by `u` returns the original formula. -/
@[simp] theorem RosFormula.act_involutive {n : ℕ} (u : F2Vec n) {d : ℕ} (F : RosFormula n d) :
    (F.act u).act u = F := by
  rw [RosFormula.act_add, f2Vec_add_self, RosFormula.act_zero]

/-- `RosFormula.act u` is injective. -/
theorem RosFormula.act_injective {n : ℕ} (u : F2Vec n) {d : ℕ} :
    Function.Injective (RosFormula.act (n := n) (d := d) u) :=
  fun _ _ h => by
    have := congrArg (RosFormula.act u) h
    simpa only [RosFormula.act_involutive] using this

/-- Semantic shift under `act`: `(F.act u).eval x = F.eval (x + u)`. -/
@[simp] theorem RosFormula.eval_act {n : ℕ} (u : F2Vec n) :
    ∀ {d : ℕ} (F : RosFormula n d) (x : F2Vec n), (F.act u).eval x = F.eval (x + u)
  | 0, a, x => eval_atom_act u x a
  | d + 1, (.and, G), x => by
      apply Bool.eq_iff_iff.mpr
      simp only [RosFormula.act, RosFormula.eval_and_iff, Finset.mem_image]
      constructor
      · intro h g hg
        rw [← RosFormula.eval_act u g x]
        exact h _ ⟨g, hg, rfl⟩
      · rintro h g' ⟨g, hg, rfl⟩
        rw [RosFormula.eval_act u g x]
        exact h g hg
  | d + 1, (.or, G), x => by
      apply Bool.eq_iff_iff.mpr
      simp only [RosFormula.act, RosFormula.eval_or_iff, Finset.mem_image]
      constructor
      · rintro ⟨g', ⟨g, hg, rfl⟩, hgx⟩
        exact ⟨g, hg, (RosFormula.eval_act u g x).symm.trans hgx⟩
      · rintro ⟨g, hg, hgx⟩
        exact ⟨g.act u, ⟨g, hg, rfl⟩, (RosFormula.eval_act u g x).trans hgx⟩

/-- `act u` preserves `leafsize`. -/
@[simp] theorem RosFormula.leafsize_act {n : ℕ} (u : F2Vec n) :
    ∀ {d : ℕ} (F : RosFormula n d), (F.act u).leafsize = F.leafsize
  | 0, _ => rfl
  | d + 1, (_, G) => by
      change ∑ g' ∈ G.1.image (RosFormula.act u), g'.leafsize = ∑ g ∈ G.1, g.leafsize
      rw [Finset.sum_image (fun x _ y _ h => RosFormula.act_injective u h)]
      exact Finset.sum_congr rfl fun g _ => RosFormula.leafsize_act u (d := d) g

/-- `act u` preserves `size`. -/
@[simp] theorem RosFormula.size_act {n : ℕ} (u : F2Vec n) :
    ∀ {d : ℕ} (F : RosFormula n d), (F.act u).size = F.size
  | 0, _ => rfl
  | 1, _ => rfl
  | d + 2, (_, G) => by
      change ∑ g' ∈ G.1.image (RosFormula.act u), g'.size = ∑ g ∈ G.1, g.size
      rw [Finset.sum_image (fun x _ y _ h => RosFormula.act_injective u h)]
      exact Finset.sum_congr rfl fun g _ => RosFormula.size_act u (d := d + 1) g

/-- De Morgan dual of `RosFormula n d`. -/
def RosFormula.dual {n : ℕ} : ∀ {d : ℕ}, RosFormula n d → RosFormula n d
  | 0, a => RosAtom.dual a
  | _ + 1, (k, G) => (k.dual, ⟨G.1.image RosFormula.dual, G.2.image _⟩)

/-- `RosFormula.dual` is an involution. -/
@[simp] theorem RosFormula.dual_dual {n : ℕ} :
    ∀ {d : ℕ} (F : RosFormula n d), F.dual.dual = F
  | 0, a => atom_dual_dual a
  | d + 1, (k, G) => by
      simp only [RosFormula.dual, GateKind.dual_dual]
      congr 1
      apply Subtype.ext
      dsimp only
      rw [Finset.image_image]
      have hc : G.1.image (RosFormula.dual ∘ RosFormula.dual) = G.1.image id :=
        Finset.image_congr fun g _ => RosFormula.dual_dual (d := d) g
      rw [hc, Finset.image_id]

/-- `RosFormula.dual` is injective. -/
theorem RosFormula.dual_injective {n d : ℕ} :
    Function.Injective (RosFormula.dual (n := n) (d := d)) :=
  fun _ _ h => by
    have := congrArg RosFormula.dual h
    simpa only [RosFormula.dual_dual] using this

/-- `F.act u` preserves the top-level gate kind. -/
@[simp] theorem RosFormula.fst_act {n d : ℕ} (u : F2Vec n) (F : RosFormula n (d + 1)) :
    (F.act u).1 = F.1 := rfl

/-- `F.dual` dualizes the top-level gate kind. -/
@[simp] theorem RosFormula.fst_dual {n d : ℕ} (F : RosFormula n (d + 1)) :
    F.dual.1 = F.1.dual := rfl

/-- `F.dual.eval x = !(F.eval x)`. -/
@[simp] theorem RosFormula.eval_dual {n : ℕ} :
    ∀ {d : ℕ} (F : RosFormula n d) (x : F2Vec n), F.dual.eval x = !(F.eval x)
  | 0, a, x => atom_eval_dual a x
  | d + 1, (.and, G), x => by
      cases hge : RosFormula.eval (d := d + 1) (.and, G) x
      · rw [RosFormula.dual, GateKind.dual, Bool.not_false]
        rw [RosFormula.eval_or_iff]
        have hnot : ¬ ∀ g ∈ G.1, g.eval x = true := fun h =>
          Bool.false_ne_true (hge ▸ (RosFormula.eval_and_iff G x).mpr h)
        push Not at hnot
        obtain ⟨g, hg, hgx⟩ := hnot
        refine ⟨g.dual, Finset.mem_image_of_mem _ hg, ?_⟩
        rw [RosFormula.eval_dual g x]
        cases hgx' : g.eval x
        · rfl
        · exact absurd hgx' hgx
      · rw [RosFormula.dual, GateKind.dual, Bool.not_true, ← Bool.not_eq_true]
        change RosFormula.eval (d := d + 1) (.or, _) x ≠ true
        rw [ne_eq, RosFormula.eval_or_iff]
        rintro ⟨g', hg', hgx⟩
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
        have hall := (RosFormula.eval_and_iff G x).mp hge g hg
        rw [RosFormula.eval_dual g x, hall] at hgx
        cases hgx
  | d + 1, (.or, G), x => by
      cases hge : RosFormula.eval (d := d + 1) (.or, G) x
      · rw [RosFormula.dual, GateKind.dual, Bool.not_false]
        rw [RosFormula.eval_and_iff]
        intro g' hg'
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
        rw [RosFormula.eval_dual g x]
        have hgf : g.eval x ≠ true := fun h =>
          Bool.false_ne_true (hge ▸ (RosFormula.eval_or_iff G x).mpr ⟨g, hg, h⟩)
        cases hgx : g.eval x
        · rfl
        · exact absurd hgx hgf
      · rw [RosFormula.dual, GateKind.dual, Bool.not_true, ← Bool.not_eq_true]
        change RosFormula.eval (d := d + 1) (.and, _) x ≠ true
        rw [ne_eq, RosFormula.eval_and_iff]
        intro hall
        obtain ⟨g, hg, hgx⟩ := (RosFormula.eval_or_iff G x).mp hge
        have hgd := hall g.dual (Finset.mem_image_of_mem _ hg)
        rw [RosFormula.eval_dual g x, hgx] at hgd
        cases hgd

/-- `RosFormula.dual` commutes with `RosFormula.act`. -/
theorem RosFormula.dual_act {n : ℕ} (u : F2Vec n) :
    ∀ {d : ℕ} (F : RosFormula n d), (F.act u).dual = F.dual.act u
  | 0, a => atom_dual_act u a
  | d + 1, (k, G) => by
      simp only [RosFormula.act, RosFormula.dual]
      congr 1
      apply Subtype.ext
      dsimp only
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun g _ => RosFormula.dual_act u (d := d) g

/-- `RosFormula.dual` preserves `leafsize`. -/
@[simp] theorem RosFormula.leafsize_dual {n : ℕ} :
    ∀ {d : ℕ} (F : RosFormula n d), F.dual.leafsize = F.leafsize
  | 0, _ => rfl
  | d + 1, (_, G) => by
      change ∑ g' ∈ G.1.image RosFormula.dual, g'.leafsize = ∑ g ∈ G.1, g.leafsize
      rw [Finset.sum_image (fun x _ y _ h => RosFormula.dual_injective h)]
      exact Finset.sum_congr rfl fun g _ => RosFormula.leafsize_dual (d := d) g

/-- `RosFormula.dual` preserves `size`. -/
@[simp] theorem RosFormula.size_dual {n : ℕ} :
    ∀ {d : ℕ} (F : RosFormula n d), F.dual.size = F.size
  | 0, _ => rfl
  | 1, _ => rfl
  | d + 2, (_, G) => by
      change ∑ g' ∈ G.1.image RosFormula.dual, g'.size = ∑ g ∈ G.1, g.size
      rw [Finset.sum_image (fun x _ y _ h => RosFormula.dual_injective h)]
      exact Finset.sum_congr rfl fun g _ => RosFormula.size_dual (d := d + 1) g

/-- Syntactic `U`-invariance: `F.act u = F` for all `u ∈ U`. -/
def IsSubspaceInvariant {n d : ℕ} (U : Subspace (ZMod 2) (F2Vec n)) (F : RosFormula n d) : Prop :=
  ∀ u ∈ U, F.act u = F

/-- Semantic `U`-invariance: `F(x + u) = F(x)` for all `u ∈ U` and `x ∈ 𝔽₂^n`. -/
def IsSemSubspaceInvariant {n d : ℕ} (U : Subspace (ZMod 2) (F2Vec n))
    (F : RosFormula n d) : Prop :=
  ∀ u ∈ U, ∀ x : F2Vec n, F.eval (x + u) = F.eval x

/-- Every syntactically `U`-invariant formula is semantically `U`-invariant. -/
theorem IsSubspaceInvariant.semInvariant {n d : ℕ} {U : Subspace (ZMod 2) (F2Vec n)}
    {F : RosFormula n d} (h : IsSubspaceInvariant U F) : IsSemSubspaceInvariant U F := by
  intro u hu x
  rw [← RosFormula.eval_act u F x, h u hu]

/-- Every syntactically `U`-invariant formula is constant on `U`. -/
theorem IsSubspaceInvariant.const_on_subspace {n d : ℕ} {U : Subspace (ZMod 2) (F2Vec n)}
    {F : RosFormula n d} (h : IsSubspaceInvariant U F) :
    ∀ u ∈ U, F.eval u = F.eval 0 := by
  intro u hu
  have hs := h.semInvariant u hu 0
  rwa [zero_add] at hs

/-- For `(U, V) ∈ L2`, any `U`-invariant formula is constant on `V \ U`. -/
theorem IsSubspaceInvariant.const_on_sdiff_of_l2 {n d : ℕ} {U V : Subspace (ZMod 2) (F2Vec n)}
    (hUV : IsL2Pair U V) {F : RosFormula n d} (h : IsSubspaceInvariant U F)
    {v w : F2Vec n} (hvV : v ∈ V) (hvU : v ∉ U) (hwV : w ∈ V) (hwU : w ∉ U) :
    F.eval v = F.eval w := by
  have hsum : v + w ∈ U := hUV.add_mem_of_notMem hvV hvU hwV hwU
  have hs := h.semInvariant (v + w) hsum w
  have heq : w + (v + w) = v := by
    ext i
    simp only [Pi.add_apply]
    have h2 : w i + w i = 0 := f2_add_self (w i)
    calc w i + (v i + w i) = v i + (w i + w i) := by ring
      _ = v i + 0 := by rw [h2]
      _ = v i := add_zero _
  rwa [heq] at hs

private theorem toggle_flip {n : ℕ} (u v : F2Vec n) : u + (u + v) = v := by
  rw [← add_assoc, f2Vec_add_self, zero_add]

/-- Non-constancy of `F` on subspace `V`: `∃ v₁, v₂ ∈ V` with `F(v₁) ≠ F(v₂)`. -/
def IsNonConstantOn {n d : ℕ} (V : Subspace (ZMod 2) (F2Vec n)) (F : RosFormula n d) : Prop :=
  ∃ v₁ ∈ V, ∃ v₂ ∈ V, F.eval v₁ ≠ F.eval v₂

/-- For `(U, V) ∈ L2`, any `U`-invariant formula non-constant on `V` takes opposite Boolean
values on `U` and `V \ U`. -/
theorem IsSubspaceInvariant.exists_sep_bool_of_l2 {n d : ℕ} {U V : Subspace (ZMod 2) (F2Vec n)}
    (hUV : IsL2Pair U V) {F : RosFormula n d} (h : IsSubspaceInvariant U F)
    (hnc : IsNonConstantOn V F) :
    ∃ b : Bool, (∀ u ∈ U, F.eval u = b) ∧ (∀ w ∈ V, w ∉ U → F.eval w = !b) := by
  obtain ⟨v₀, hv₀V, v₁, hv₁V, hne⟩ := hnc
  have hw_ex : ∃ w₀ ∈ V, w₀ ∉ U ∧ F.eval w₀ ≠ F.eval 0 := by
    by_cases h0 : F.eval v₀ = F.eval 0
    · refine ⟨v₁, hv₁V, fun hm => ?_, fun h1 => hne (h0.trans h1.symm)⟩
      rw [h.const_on_subspace v₁ hm] at hne
      exact hne h0
    · exact ⟨v₀, hv₀V, fun hm => h0 (h.const_on_subspace v₀ hm), h0⟩
  obtain ⟨w₀, hw₀V, hw₀U, _⟩ := hw_ex
  refine ⟨F.eval 0, h.const_on_subspace, fun w hwV hwU => ?_⟩
  rw [h.const_on_sdiff_of_l2 hUV hwV hwU hw₀V hw₀U]
  cases h0 : F.eval 0 <;> cases hw : F.eval w₀ <;> simp_all

/-- Duality preserves `U`-invariance. -/
theorem IsSubspaceInvariant.dual {n d : ℕ} {U : Subspace (ZMod 2) (F2Vec n)}
    {F : RosFormula n d} (h : IsSubspaceInvariant U F) : IsSubspaceInvariant U F.dual := by
  intro u hu
  rw [← RosFormula.dual_act, h u hu]

/-- Duality preserves `IsNonConstantOn V`. -/
theorem IsNonConstantOn.dual {n d : ℕ} {V : Subspace (ZMod 2) (F2Vec n)}
    {F : RosFormula n d} (h : IsNonConstantOn V F) : IsNonConstantOn V F.dual := by
  obtain ⟨v₁, hv1, v₂, hv2, hne⟩ := h
  refine ⟨v₁, hv1, v₂, hv2, ?_⟩
  simp only [RosFormula.eval_dual, ne_eq, Bool.not_inj_iff]
  exact hne

/-! ### Bridge between `RosFormula` and `RazTalAC0FourierTailCore.AC0Formula` -/

/-- Convert a Boolean assignment `Fin n → Bool` to `F2Vec n`. -/
def boolToF2Vec {n : ℕ} (b : Fin n → Bool) : F2Vec n :=
  fun i => if b i then 1 else 0

/-- Convert `F2Vec n` to a Boolean assignment `Fin n → Bool`. -/
def f2VecToBool {n : ℕ} (x : F2Vec n) : Fin n → Bool :=
  fun i => decide (x i = 1)

/-- Round-trip `boolToF2Vec (f2VecToBool x) = x`. -/
@[simp] theorem boolToF2Vec_f2VecToBool {n : ℕ} (x : F2Vec n) :
    boolToF2Vec (f2VecToBool x) = x := by
  ext i
  rcases zmod2_cases (x i) with h | h <;> simp [boolToF2Vec, f2VecToBool, h]

/-- Round-trip `f2VecToBool (boolToF2Vec b) = b`. -/
@[simp] theorem f2VecToBool_boolToF2Vec {n : ℕ} (b : Fin n → Bool) :
    f2VecToBool (boolToF2Vec b) = b := by
  ext i
  cases hbi : b i <;> simp [boolToF2Vec, f2VecToBool, hbi]

/-- Compile a `RosAtom n` into a depth-`≤ 1` `DecisionTree n`. -/
def RosAtom.toDecisionTree {n : ℕ} : RosAtom n → DecisionTree n
  | .const b => .leaf b
  | .var i true => .branch i (.leaf false) (.leaf true)
  | .var i false => .branch i (.leaf true) (.leaf false)

/-- `RosAtom.toDecisionTree` preserves evaluation. -/
@[simp] theorem RosAtom.toDecisionTree_eval {n : ℕ} (a : RosAtom n) (b : Fin n → Bool) :
    a.toDecisionTree.eval b = a.eval (boolToF2Vec b) := by
  cases a with
  | const c => rfl
  | var i pos =>
      cases pos <;> cases hbi : b i <;>
        simp [RosAtom.toDecisionTree, DecisionTree.eval, RosAtom.eval, boolToF2Vec, hbi]

/-- `RosAtom.toDecisionTree` has depth at most `1`. -/
theorem RosAtom.toDecisionTree_depth_le {n : ℕ} (a : RosAtom n) : a.toDecisionTree.depth ≤ 1 := by
  cases a with
  | const _ => simp [RosAtom.toDecisionTree, DecisionTree.depth]
  | var _ pos => cases pos <;> simp [RosAtom.toDecisionTree, DecisionTree.depth]

/-- Compile a `RosFormula n d` into a `RazTalAC0FourierTailCore.AC0Formula n`. -/
noncomputable def RosFormula.toAC0Formula {n : ℕ} :
    ∀ {d : ℕ}, RosFormula n d → AC0Formula n
  | 0, a => .dt a.toDecisionTree
  | _ + 1, (.and, G) => .and (G.1.toList.map RosFormula.toAC0Formula)
  | _ + 1, (.or, G) => .or (G.1.toList.map RosFormula.toAC0Formula)

/-- `RosFormula.toAC0Formula` agrees semantically with `RosFormula.eval` on all inputs. -/
theorem RosFormula.toAC0Formula_eval {n : ℕ} :
    ∀ {d : ℕ} (F : RosFormula n d) (b : Fin n → Bool),
      F.toAC0Formula.eval b = F.eval (boolToF2Vec b)
  | 0, a, b => by
      rw [RosFormula.toAC0Formula, AC0Formula.eval_dt]
      exact RosAtom.toDecisionTree_eval a b
  | d + 1, (.and, G), b => by
      apply Bool.eq_iff_iff.mpr
      simp only [RosFormula.toAC0Formula, AC0Formula.eval_and, List.all_map, List.all_eq_true,
        Function.comp_apply, Finset.mem_toList, RosFormula.eval_and_iff]
      constructor
      · intro h g hg
        rw [← RosFormula.toAC0Formula_eval g b]
        exact h g hg
      · intro h g hg
        rw [RosFormula.toAC0Formula_eval g b]
        exact h g hg
  | d + 1, (.or, G), b => by
      apply Bool.eq_iff_iff.mpr
      simp only [RosFormula.toAC0Formula, AC0Formula.eval_or, List.any_map, List.any_eq_true,
        Function.comp_apply, Finset.mem_toList, RosFormula.eval_or_iff]
      constructor
      · rintro ⟨g, hg, hgb⟩
        exact ⟨g, hg, (RosFormula.toAC0Formula_eval g b).symm.trans hgb⟩
      · rintro ⟨g, hg, hgb⟩
        exact ⟨g, hg, (RosFormula.toAC0Formula_eval g b).trans hgb⟩

/-- `RosFormula.toAC0Formula` has exact `AC0Formula.depth = d`. -/
theorem RosFormula.toAC0Formula_depth {n : ℕ} :
    ∀ {d : ℕ} (F : RosFormula n d), F.toAC0Formula.depth = d
  | 0, a => by simp [RosFormula.toAC0Formula]
  | d + 1, (k, G) => by
      have hfold : ((G.1.toList.map RosFormula.toAC0Formula).map AC0Formula.depth).foldr max 0 =
          d := by
        apply Nat.le_antisymm
        · apply PNP.RazTalAC0FourierTailCore.foldr_max_le
          intro x hx
          rw [List.mem_map] at hx
          obtain ⟨c, hc, rfl⟩ := hx
          rw [List.mem_map] at hc
          obtain ⟨g, _, rfl⟩ := hc
          exact le_of_eq (RosFormula.toAC0Formula_depth (d := d) g)
        · obtain ⟨g, hg⟩ := G.2
          have hmem : d ∈ (G.1.toList.map RosFormula.toAC0Formula).map AC0Formula.depth := by
            rw [List.mem_map]
            refine ⟨g.toAC0Formula, List.mem_map_of_mem (Finset.mem_toList.mpr hg), ?_⟩
            exact RosFormula.toAC0Formula_depth (d := d) g
          exact PNP.RazTalAC0FourierTailCore.le_foldr_max hmem
      cases k <;> simp only [RosFormula.toAC0Formula, AC0Formula.depth] <;>
        rw [List.map_map] at hfold ⊢ <;> rw [hfold] <;> omega

/-- `RosFormula.toAC0Formula` always has `bottomWidth ≤ 1`. -/
theorem RosFormula.toAC0Formula_bottomWidth_le {n : ℕ} :
    ∀ {d : ℕ} (F : RosFormula n d), F.toAC0Formula.bottomWidth ≤ 1
  | 0, a => by simpa [RosFormula.toAC0Formula, AC0Formula.bottomWidth] using a.toDecisionTree_depth_le
  | d + 1, (k, G) => by
      have hsub : ∀ x ∈ (G.1.toList.map RosFormula.toAC0Formula).map AC0Formula.bottomWidth,
          x ≤ 1 := by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨c, hc, rfl⟩ := hx
        rw [List.mem_map] at hc
        obtain ⟨g, _, rfl⟩ := hc
        exact RosFormula.toAC0Formula_bottomWidth_le (d := d) g
      cases k <;> simp only [RosFormula.toAC0Formula, AC0Formula.bottomWidth] <;>
        exact PNP.RazTalAC0FourierTailCore.foldr_max_le hsub

private theorem list_sum_toFinset_le {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ l : List α, ∑ x ∈ l.toFinset, f x ≤ (l.map f).sum
  | [] => by simp
  | a :: l => by
      by_cases ha : a ∈ l
      · simpa [List.toFinset_cons, ha] using (list_sum_toFinset_le f l).trans (Nat.le_add_left _ _)
      · have hnot : a ∉ l.toFinset := by simp [ha]
        simp only [List.toFinset_cons, Finset.sum_insert hnot, List.map_cons, List.sum_cons]
        exact Nat.add_le_add_left (list_sum_toFinset_le f l) (f a)

/-- `F.size ≤ F.toAC0Formula.gateCount` for every formula of depth `≥ 1`. -/
theorem RosFormula.size_le_toAC0Formula_gateCount {n : ℕ} :
    ∀ {d : ℕ} (F : RosFormula n (d + 1)), F.size ≤ F.toAC0Formula.gateCount
  | 0, (k, _) => by
      cases k <;> simp [RosFormula.size, RosFormula.toAC0Formula, AC0Formula.gateCount]
  | d + 1, (k, G) => by
      have h_toList : ∑ g ∈ G.1, g.size ≤ (G.1.toList.map RosFormula.size).sum := by
        have h1 := list_sum_toFinset_le (RosFormula.size (n := n) (d := d + 1)) G.1.toList
        rw [Finset.toList_toFinset] at h1
        exact h1
      have hsum :
          (G.1.toList.map RosFormula.size).sum ≤
            (G.1.toList.map fun g => g.toAC0Formula.gateCount).sum := by
        clear k h_toList
        induction G.1.toList with
        | nil => simp
        | cons g gs ih =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (RosFormula.size_le_toAC0Formula_gateCount (d := d) g) ih
      have hle : ∑ g ∈ G.1, g.size ≤
          (G.1.toList.map (AC0Formula.gateCount ∘ RosFormula.toAC0Formula)).sum := by
        simpa only [Function.comp_def] using h_toList.trans hsum
      cases k <;>
        simp only [RosFormula.size, RosFormula.toAC0Formula, AC0Formula.gateCount, List.map_map] <;>
        omega

/-- Predicate characterizing layered `AC0Formula n` terms of uniform depth `d` with nonempty
gate children and single-variable or constant leaves (`IsUniformLitFormula`). -/
inductive IsUniformLitFormula {n : ℕ} : ℕ → AC0Formula n → Prop where
  | const (b : Bool) : IsUniformLitFormula 0 (.dt (.leaf b))
  | var (i : Fin n) (lo hi : Bool) : IsUniformLitFormula 0 (.dt (.branch i (.leaf lo) (.leaf hi)))
  | and {d : ℕ} (cs : List (AC0Formula n)) (hne : cs ≠ [])
      (hc : ∀ c ∈ cs, IsUniformLitFormula d c) : IsUniformLitFormula (d + 1) (.and cs)
  | or {d : ℕ} (cs : List (AC0Formula n)) (hne : cs ≠ [])
      (hc : ∀ c ∈ cs, IsUniformLitFormula d c) : IsUniformLitFormula (d + 1) (.or cs)

private def atomOfBranch {n : ℕ} (i : Fin n) : Bool → Bool → RosAtom n
  | false, false => .const false
  | true, true => .const true
  | false, true => .var i true
  | true, false => .var i false

private theorem atomOfBranch_eval {n : ℕ} (i : Fin n) (lo hi : Bool) (b : Fin n → Bool) :
    (atomOfBranch i lo hi).eval (boolToF2Vec b) =
      (DecisionTree.branch i (.leaf lo) (.leaf hi)).eval b := by
  cases lo <;> cases hi <;> cases hbi : b i <;>
    simp [atomOfBranch, RosAtom.eval, DecisionTree.eval, boolToF2Vec, hbi]

private def fallbackRosFormula (n : ℕ) : ∀ d : ℕ, RosFormula n d
  | 0 => RosAtom.const false
  | d + 1 => (.and, ⟨{fallbackRosFormula n d}, Finset.singleton_nonempty _⟩)

private def ofAC0Formula0 {n : ℕ} : AC0Formula n → RosAtom n
  | .dt (.leaf b) => .const b
  | .dt (.branch i (.leaf lo) (.leaf hi)) => atomOfBranch i lo hi
  | _ => .const false

private noncomputable def ofAC0FormulaStep {n d : ℕ}
    (rec : AC0Formula n → RosFormula n d) : AC0Formula n → RosFormula n (d + 1)
  | .and (c :: cs) =>
      let pairs := (c :: cs).map rec
      (.and, ⟨pairs.toFinset, ⟨rec c,
        List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self)⟩⟩)
  | .or (c :: cs) =>
      let pairs := (c :: cs).map rec
      (.or, ⟨pairs.toFinset, ⟨rec c,
        List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self)⟩⟩)
  | _ => fallbackRosFormula n (d + 1)

/-- Compile a uniform literal-leaf `AC0Formula n` back to `RosFormula n d`. -/
noncomputable def RosFormula.ofAC0Formula {n : ℕ} : (d : ℕ) → AC0Formula n → RosFormula n d
  | 0, C => ofAC0Formula0 C
  | d + 1, C => ofAC0FormulaStep (RosFormula.ofAC0Formula d) C

private theorem ofAC0FormulaStep_eval_and {n d : ℕ}
    (rec : AC0Formula n → RosFormula n d) (c : AC0Formula n) (cs : List (AC0Formula n))
    (x : F2Vec n) :
    (ofAC0FormulaStep rec (.and (c :: cs))).eval x = true ↔
      ∀ c' ∈ c :: cs, (rec c').eval x = true := by
  change RosFormula.eval (d := d + 1)
    (.and, ⟨((c :: cs).map rec).toFinset, _⟩) x = true ↔ _
  rw [RosFormula.eval_and_iff]
  constructor
  · intro h c' hc'
    exact h _ (List.mem_toFinset.mpr (List.mem_map_of_mem hc'))
  · intro h g hg
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    exact h c' hc'

private theorem ofAC0FormulaStep_eval_or {n d : ℕ}
    (rec : AC0Formula n → RosFormula n d) (c : AC0Formula n) (cs : List (AC0Formula n))
    (x : F2Vec n) :
    (ofAC0FormulaStep rec (.or (c :: cs))).eval x = true ↔
      ∃ c' ∈ c :: cs, (rec c').eval x = true := by
  change RosFormula.eval (d := d + 1)
    (.or, ⟨((c :: cs).map rec).toFinset, _⟩) x = true ↔ _
  rw [RosFormula.eval_or_iff]
  constructor
  · rintro ⟨g, hg, hge⟩
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    exact ⟨c', hc', hge⟩
  · rintro ⟨c', hc', hce⟩
    exact ⟨rec c', List.mem_toFinset.mpr (List.mem_map_of_mem hc'), hce⟩

/-- `RosFormula.ofAC0Formula` preserves Boolean evaluation identically on uniform formulas. -/
theorem RosFormula.ofAC0Formula_eval {n : ℕ} :
    ∀ {d : ℕ} (C : AC0Formula n), IsUniformLitFormula d C → ∀ (b : Fin n → Bool),
      (RosFormula.ofAC0Formula d C).eval (boolToF2Vec b) = C.eval b
  | 0, .dt (.leaf _), _, _ => by
      rw [RosFormula.ofAC0Formula, ofAC0Formula0, AC0Formula.eval_dt]; rfl
  | 0, .dt (.branch i (.leaf lo) (.leaf hi)), _, b => by
      rw [RosFormula.ofAC0Formula, ofAC0Formula0, AC0Formula.eval_dt]
      exact atomOfBranch_eval i lo hi b
  | d + 1, .and cs, .and _ hne hc, b => by
      cases cs with
      | nil => exact absurd rfl hne
      | cons c cs' =>
          apply Bool.eq_iff_iff.mpr
          have hstep : (RosFormula.ofAC0Formula (d + 1) (.and (c :: cs'))).eval (boolToF2Vec b) =
              (ofAC0FormulaStep (RosFormula.ofAC0Formula d) (.and (c :: cs'))).eval
                (boolToF2Vec b) := rfl
          rw [hstep, ofAC0FormulaStep_eval_and, AC0Formula.eval_and, List.all_eq_true]
          constructor
          · intro h x hx
            rw [← RosFormula.ofAC0Formula_eval x (hc x hx) b]
            exact h x hx
          · intro h x hx
            rw [RosFormula.ofAC0Formula_eval x (hc x hx) b]
            exact h x hx
  | d + 1, .or cs, .or _ hne hc, b => by
      cases cs with
      | nil => exact absurd rfl hne
      | cons c cs' =>
          apply Bool.eq_iff_iff.mpr
          have hstep : (RosFormula.ofAC0Formula (d + 1) (.or (c :: cs'))).eval (boolToF2Vec b) =
              (ofAC0FormulaStep (RosFormula.ofAC0Formula d) (.or (c :: cs'))).eval
                (boolToF2Vec b) := rfl
          rw [hstep, ofAC0FormulaStep_eval_or, AC0Formula.eval_or, List.any_eq_true]
          constructor
          · rintro ⟨x, hx, hxe⟩
            exact ⟨x, hx, (RosFormula.ofAC0Formula_eval x (hc x hx) b).symm.trans hxe⟩
          · rintro ⟨x, hx, hxe⟩
            exact ⟨x, hx, (RosFormula.ofAC0Formula_eval x (hc x hx) b).trans hxe⟩

private theorem ofAC0Formula_step_size_le {n d : ℕ} (cs : List (AC0Formula n))
    (hrec : ∀ c ∈ cs, (RosFormula.ofAC0Formula (d + 1) c).size ≤ c.gateCount) :
    ∑ g ∈ (cs.map (RosFormula.ofAC0Formula (d + 1))).toFinset, g.size ≤
      1 + (cs.map AC0Formula.gateCount).sum := by
  have h1 := list_sum_toFinset_le (RosFormula.size (n := n) (d := d + 1))
    (cs.map (RosFormula.ofAC0Formula (d + 1)))
  rw [List.map_map] at h1
  have h2 : (cs.map (RosFormula.size ∘ RosFormula.ofAC0Formula (n := n) (d + 1))).sum ≤
      (cs.map AC0Formula.gateCount).sum := by
    clear h1
    induction cs with
    | nil => simp
    | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]
        exact Nat.add_le_add (hrec a List.mem_cons_self)
          (ih fun x hx => hrec x (List.mem_cons_of_mem a hx))
  omega

/-- `RosFormula.ofAC0Formula` has size at most `C.gateCount`. -/
theorem RosFormula.ofAC0Formula_size_le {n : ℕ} :
    ∀ {d : ℕ} (C : AC0Formula n), IsUniformLitFormula d C →
      (RosFormula.ofAC0Formula d C).size ≤ C.gateCount
  | 0, _, _ => Nat.zero_le _
  | 1, .and (_ :: _), .and _ _ _ => by rw [RosFormula.size, AC0Formula.gateCount]; omega
  | 1, .or (_ :: _), .or _ _ _ => by rw [RosFormula.size, AC0Formula.gateCount]; omega
  | 1, .and [], .and _ hne _ => absurd rfl hne
  | 1, .or [], .or _ hne _ => absurd rfl hne
  | d + 2, .and (c :: cs), .and _ _ hc => by
      have hsz : (RosFormula.ofAC0Formula (d + 2) (.and (c :: cs))).size =
          ∑ g ∈ ((c :: cs).map (RosFormula.ofAC0Formula (d + 1))).toFinset, g.size := rfl
      rw [hsz, AC0Formula.gateCount]
      exact ofAC0Formula_step_size_le (c :: cs) fun x hx => RosFormula.ofAC0Formula_size_le x (hc x hx)
  | d + 2, .or (c :: cs), .or _ _ hc => by
      have hsz : (RosFormula.ofAC0Formula (d + 2) (.or (c :: cs))).size =
          ∑ g ∈ ((c :: cs).map (RosFormula.ofAC0Formula (d + 1))).toFinset, g.size := rfl
      rw [hsz, AC0Formula.gateCount]
      exact ofAC0Formula_step_size_le (c :: cs) fun x hx => RosFormula.ofAC0Formula_size_le x (hc x hx)
  | d + 2, .and [], .and _ hne _ => absurd rfl hne
  | d + 2, .or [], .or _ hne _ => absurd rfl hne

/-! ## Section 2: `P`-Invariant `PARITY_n` Upper Bound (`Proposition 2.1`) -/

/-- `n`-variable parity function `PARITY_n(x) = (∑ i, x_i = 1 mod 2)`. -/
def parityVec {n : ℕ} (x : F2Vec n) : Bool :=
  decide (∑ i : Fin n, x i = 1)

/-- `parityVec` is semantically `evenWeightSubspace n`-invariant. -/
theorem parityVec_add_of_even {n : ℕ} {x u : F2Vec n} (hu : u ∈ evenWeightSubspace n) :
    parityVec (x + u) = parityVec x := by
  simp only [parityVec, Pi.add_apply, Finset.sum_add_distrib]
  change ∑ i : Fin n, u i = 0 at hu
  rw [hu, add_zero]

/-- Reindex a `RosFormula m d` along an injective variable embedding `φ : Fin m ↪ Fin n`. -/
def liftFormula {m n : ℕ} (φ : Fin m ↪ Fin n) : ∀ {d : ℕ}, RosFormula m d → RosFormula n d
  | 0, .const b => .const b
  | 0, .var i pos => .var (φ i) pos
  | _ + 1, (k, G) => (k, ⟨G.1.image (liftFormula φ), G.2.image _⟩)

/-- `liftFormula` preserves the top-level gate kind. -/
@[simp] theorem fst_liftFormula {m n d : ℕ} (φ : Fin m ↪ Fin n) (F : RosFormula m (d + 1)) :
    (liftFormula φ F).1 = F.1 := rfl

/-- `liftFormula φ` is injective. -/
theorem liftFormula_injective {m n : ℕ} (φ : Fin m ↪ Fin n) :
    ∀ {d : ℕ}, Function.Injective (liftFormula (d := d) φ)
  | 0, .const b₁, .const b₂, h => by cases h; rfl
  | 0, .var i₁ p₁, .var i₂ p₂, h => by
      injection h with hi hp
      exact congrArg₂ RosAtom.var (φ.injective hi) hp
  | d + 1, (k₁, G₁), (k₂, G₂), h => by
      have hk : k₁ = k₂ := by
        have := congrArg Prod.fst h
        simpa [liftFormula] using this
      subst hk
      have hG : G₁.1.image (liftFormula (d := d) φ) = G₂.1.image (liftFormula (d := d) φ) := by
        have := congrArg (fun X : RosFormula n (d + 1) => X.2.1) h
        simpa [liftFormula] using this
      have hGeq : G₁.1 = G₂.1 :=
        Finset.image_injective (liftFormula_injective (d := d) φ) hG
      congr 1
      exact Subtype.ext hGeq

/-- `liftFormula` preserves `leafsize`. -/
@[simp] theorem liftFormula_leafsize {m n : ℕ} (φ : Fin m ↪ Fin n) :
    ∀ {d : ℕ} (F : RosFormula m d), (liftFormula φ F).leafsize = F.leafsize
  | 0, .const _ => rfl
  | 0, .var _ _ => rfl
  | d + 1, (_, G) => by
      change ∑ g' ∈ G.1.image (liftFormula φ), g'.leafsize = ∑ g ∈ G.1, g.leafsize
      rw [Finset.sum_image (fun x _ y _ h => liftFormula_injective φ h)]
      exact Finset.sum_congr rfl fun g _ => liftFormula_leafsize φ (d := d) g

/-- Evaluation of `liftFormula`: `(liftFormula φ F).eval x = F.eval (x ∘ φ)`. -/
@[simp] theorem liftFormula_eval {m n : ℕ} (φ : Fin m ↪ Fin n) :
    ∀ {d : ℕ} (F : RosFormula m d) (x : F2Vec n),
      (liftFormula φ F).eval x = F.eval (fun i => x (φ i))
  | 0, .const b, _ => rfl
  | 0, .var i pos, x => rfl
  | d + 1, (.and, G), x => by
      apply Bool.eq_iff_iff.mpr
      simp only [liftFormula, RosFormula.eval_and_iff, Finset.mem_image]
      constructor
      · intro h g hg
        rw [← liftFormula_eval φ g x]
        exact h _ ⟨g, hg, rfl⟩
      · rintro h g' ⟨g, hg, rfl⟩
        rw [liftFormula_eval φ g x]
        exact h g hg
  | d + 1, (.or, G), x => by
      apply Bool.eq_iff_iff.mpr
      simp only [liftFormula, RosFormula.eval_or_iff, Finset.mem_image]
      constructor
      · rintro ⟨g', ⟨g, hg, rfl⟩, hgx⟩
        exact ⟨g, hg, (liftFormula_eval φ g x).symm.trans hgx⟩
      · rintro ⟨g, hg, hgx⟩
        exact ⟨liftFormula φ g, ⟨g, hg, rfl⟩, (liftFormula_eval φ g x).trans hgx⟩

/-- Action on `liftFormula`: `(liftFormula φ F).act u = liftFormula φ (F.act (u ∘ φ))`. -/
theorem liftFormula_act {m n : ℕ} (φ : Fin m ↪ Fin n) (u : F2Vec n) :
    ∀ {d : ℕ} (F : RosFormula m d),
      (liftFormula φ F).act u = liftFormula φ (F.act (fun i => u (φ i)))
  | 0, .const _ => rfl
  | 0, .var _ _ => rfl
  | d + 1, (k, G) => by
      simp only [liftFormula, RosFormula.act]
      congr 1
      apply Subtype.ext
      dsimp only
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun g _ => liftFormula_act φ u (d := d) g

private def clauseOfVec {n : ℕ} (hn : 1 ≤ n) (a : F2Vec n) : RosFormula n 1 :=
  (.and, ⟨Finset.univ.image (fun i : Fin n => RosAtom.var i (decide (a i = 1))),
    ⟨RosAtom.var ⟨0, hn⟩ (decide (a ⟨0, hn⟩ = 1)),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩)

private theorem clauseOfVec_leafsize {n : ℕ} (hn : 1 ≤ n) (a : F2Vec n) :
    (clauseOfVec hn a).leafsize = n := by
  change ∑ _ ∈ Finset.univ.image (fun i : Fin n => RosAtom.var i (decide (a i = 1))), 1 = n
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_image_of_injective]
  · simp
  · intro i j h; cases h; rfl

private theorem clauseOfVec_eval {n : ℕ} (hn : 1 ≤ n) (a x : F2Vec n) :
    (clauseOfVec hn a).eval x = decide (x = a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [clauseOfVec, RosFormula.eval_and_iff, decide_eq_true_eq]
  constructor
  · intro h
    ext i
    have hi := h (RosAtom.var i (decide (a i = 1)))
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    change (decide (x i = 1) == decide (a i = 1)) = true at hi
    rcases zmod2_cases (x i) with hxi | hxi <;> rcases zmod2_cases (a i) with hai | hai <;>
      simp_all
  · rintro rfl g hg
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
    change (decide (x i = 1) == decide (x i = 1)) = true
    simp

private theorem clauseOfVec_act {n : ℕ} (hn : 1 ≤ n) (u a : F2Vec n) :
    (clauseOfVec hn a).act u = clauseOfVec hn (a + u) := by
  simp only [clauseOfVec, RosFormula.act]
  congr 1
  apply Subtype.ext
  change (Finset.univ.image (fun i : Fin n => RosAtom.var i (decide (a i = 1)))).image
      (RosAtom.act u) =
    Finset.univ.image (fun i : Fin n => RosAtom.var i (decide ((a + u) i = 1)))
  rw [Finset.image_image]
  refine Finset.image_congr fun i _ => ?_
  simp only [Function.comp_def, RosAtom.act, Pi.add_apply]
  rcases zmod2_cases (a i) with hai | hai <;> rcases zmod2_cases (u i) with hui | hui <;>
    (simp [hai, hui]; try decide)

private theorem card_oddWeight_vecs {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun a : F2Vec n => parityVec a = true).card = 2 ^ (n - 1) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : F2Vec n := Pi.single i₀ 1
  let oddSet := Finset.univ.filter fun a : F2Vec n => parityVec a = true
  let evenSet := Finset.univ.filter fun a : F2Vec n => parityVec a = false
  have heq : oddSet.card = evenSet.card := by
    refine Finset.card_bij (fun a _ => a + e₀) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hodd : ∑ i : Fin n, a i = 1 := by simpa [parityVec] using ha.2
      simp only [parityVec, Pi.add_apply, Finset.sum_add_distrib, hodd, e₀,
        Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, decide_eq_false_iff_not]
      decide
    · intro a₁ _ a₂ _ h
      have h2 := congrArg (· + e₀) h
      simpa only [add_assoc, f2Vec_add_self, add_zero] using h2
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨b + e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hev : ∑ i : Fin n, b i ≠ 1 := by simpa [parityVec] using hb.2
        have h0 : ∑ i : Fin n, b i = 0 := by
          rcases zmod2_cases (∑ i : Fin n, b i) with h | h
          · exact h
          · exact absurd h hev
        simp only [parityVec, Pi.add_apply, Finset.sum_add_distrib, h0, zero_add, e₀,
          Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, decide_eq_true_eq]
      · simp only [add_assoc, f2Vec_add_self, add_zero]
  have hsum : oddSet.card + evenSet.card = 2 ^ n := by
    have hdisj : Disjoint oddSet evenSet := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2
      rw [h1] at h2
      cases h2
    have hunion : oddSet ∪ evenSet = Finset.univ := by
      ext a
      simp only [oddSet, evenSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      cases parityVec a <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  change oddSet.card = 2 ^ (n - 1)
  omega

private def parityDNF {n : ℕ} (hn : 1 ≤ n) : RosFormula n 2 :=
  let oddSet := Finset.univ.filter fun a : F2Vec n => parityVec a = true
  have hne : oddSet.Nonempty := ⟨Pi.single ⟨0, hn⟩ 1, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simp [parityVec]⟩⟩
  (.or, ⟨oddSet.image (clauseOfVec hn), hne.image _⟩)

private theorem parityDNF_spec {n : ℕ} (hn : 1 ≤ n) :
    (parityDNF hn).1 = .or ∧
    IsSubspaceInvariant (evenWeightSubspace n) (parityDNF hn) ∧
    (∀ x, (parityDNF hn).eval x = parityVec x) ∧
    (parityDNF hn).leafsize ≤ n * 2 ^ (n - 1) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro u hu
    simp only [parityDNF, RosFormula.act]
    congr 1
    apply Subtype.ext
    dsimp only
    rw [Finset.image_image]
    ext C
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a + u, ?_, (clauseOfVec_act hn u a).symm⟩
      rw [parityVec_add_of_even hu]
      exact ha
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a + u, ?_, ?_⟩
      · rw [parityVec_add_of_even hu]; exact ha
      · change (clauseOfVec hn (a + u)).act u = clauseOfVec hn a
        rw [clauseOfVec_act hn u (a + u), add_assoc, f2Vec_add_self, add_zero]
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp only [parityDNF, RosFormula.eval_or_iff, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hax⟩
      rw [clauseOfVec_eval hn a x, decide_eq_true_eq] at hax
      rwa [hax]
    · intro hx
      exact ⟨clauseOfVec hn x, ⟨x, hx, rfl⟩, by rw [clauseOfVec_eval hn x x, decide_eq_true_eq]⟩
  · change ∑ C ∈ (Finset.univ.filter fun a : F2Vec n => parityVec a = true).image
        (clauseOfVec hn), C.leafsize ≤ n * 2 ^ (n - 1)
    have hle : ∑ C ∈ (Finset.univ.filter fun a : F2Vec n => parityVec a = true).image
        (clauseOfVec hn), C.leafsize ≤
        ∑ a ∈ Finset.univ.filter fun a : F2Vec n => parityVec a = true,
          (clauseOfVec hn a).leafsize :=
      Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
    refine hle.trans ?_
    simp_rw [clauseOfVec_leafsize hn]
    rw [Finset.sum_const, smul_eq_mul, card_oddWeight_vecs hn, mul_comm]

private def splitSizes (B : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
      if B = 0 then [n + 1]
      else if n + 1 ≤ B then [n + 1]
      else B :: splitSizes B (n + 1 - B)
termination_by n => n

private theorem splitSizes_spec (r B : ℕ) (hB : 1 ≤ B) :
    ∀ n : ℕ, 1 ≤ n → n ≤ r * B →
      1 ≤ (splitSizes B n).length ∧ (splitSizes B n).length ≤ r ∧
      (splitSizes B n).sum = n ∧ ∀ s ∈ splitSizes B n, 1 ≤ s ∧ s ≤ B := by
  intro n hn hle
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
      rcases n with _ | m
      · exact absurd hn (by omega)
      · have hB0 : B ≠ 0 := by omega
        by_cases hleB : m + 1 ≤ B
        · have hsp : splitSizes B (m + 1) = [m + 1] := by
            rw [splitSizes]
            simp [hB0, hleB]
          rw [hsp]
          have hr : 1 ≤ r := by
            by_contra hr0
            have hr' : r = 0 := by omega
            subst hr'
            simp at hle
          refine ⟨le_rfl, hr, by simp, fun s hs => ?_⟩
          simp only [List.mem_singleton] at hs
          subst hs
          exact ⟨hn, hleB⟩
        · have hsp : splitSizes B (m + 1) = B :: splitSizes B (m + 1 - B) := by
            rw [splitSizes]
            simp [hB0, hleB]
          have hrem_pos : 1 ≤ m + 1 - B := by omega
          have hrem_lt : m + 1 - B < m + 1 := by omega
          have hr1 : 1 ≤ r := by
            by_contra hr0
            have hr' : r = 0 := by omega
            subst hr'
            simp at hle
          have hrem_le : m + 1 - B ≤ (r - 1) * B := by
            have hmul : r * B = (r - 1) * B + B := by
              conv_lhs => rw [show r = (r - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
            omega
          obtain ⟨hlen1, hlenr, hsum, hmem⟩ :=
            ih (m + 1 - B) hrem_lt (r - 1) hrem_pos hrem_le
          rw [hsp]
          refine ⟨by simp, by simp; omega, by simp [hsum]; omega, fun s hs => ?_⟩
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact ⟨hB, le_rfl⟩
          · exact hmem s hs'

private def blockEmbedding {n : ℕ} (off s : ℕ) (hbound : off + s ≤ n) : Fin s ↪ Fin n where
  toFun j := ⟨off + j.1, by have := j.isLt; omega⟩
  inj' j₁ j₂ h := Fin.ext (by simp at h; omega)

private theorem sum_blocks_eq {m n : ℕ} (s : Fin m → ℕ) (off : Fin m → ℕ)
    (hoff_def : ∀ j, off j = ∑ i : Fin m with i.1 < j.1, s i)
    (hoff_bound : ∀ j, off j + s j ≤ n) (hs_sum : ∑ j : Fin m, s j = n)
    (f : Fin n → ZMod 2) :
    (∑ j : Fin m, ∑ k : Fin (s j), f (blockEmbedding (off j) (s j) (hoff_bound j) k)) =
      ∑ i : Fin n, f i := by
  let φ : ((j : Fin m) × Fin (s j)) → Fin n :=
    fun p => blockEmbedding (off p.1) (s p.1) (hoff_bound p.1) p.2
  have hinj : Function.Injective φ := by
    intro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ heq
    have hval : off j₁ + k₁.1 = off j₂ + k₂.1 := congrArg Fin.val heq
    by_cases hj : j₁ = j₂
    · subst hj
      have hk : k₁ = k₂ := Fin.ext (by omega)
      subst hk
      rfl
    · exfalso
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
      · have hle : off j₁ + s j₁ ≤ off j₂ := by
          rw [hoff_def j₂]
          have hsub : insert j₁ (Finset.univ.filter fun i : Fin m => i.1 < j₁.1) ⊆
              Finset.univ.filter fun i : Fin m => i.1 < j₂.1 := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            rcases hi with rfl | hi'
            · exact hlt
            · exact hi'.trans hlt
          have hnot : j₁ ∉ Finset.univ.filter fun i : Fin m => i.1 < j₁.1 := by simp
          have hsum_le := Finset.sum_le_sum_of_subset (f := s) hsub
          rw [Finset.sum_insert hnot, ← hoff_def j₁] at hsum_le
          omega
        have hk1 : k₁.1 < s j₁ := k₁.isLt
        omega
      · have hle : off j₂ + s j₂ ≤ off j₁ := by
          rw [hoff_def j₁]
          have hsub : insert j₂ (Finset.univ.filter fun i : Fin m => i.1 < j₂.1) ⊆
              Finset.univ.filter fun i : Fin m => i.1 < j₁.1 := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            rcases hi with rfl | hi'
            · exact hgt
            · exact hi'.trans hgt
          have hnot : j₂ ∉ Finset.univ.filter fun i : Fin m => i.1 < j₂.1 := by simp
          have hsum_le := Finset.sum_le_sum_of_subset (f := s) hsub
          rw [Finset.sum_insert hnot, ← hoff_def j₂] at hsum_le
          omega
        have hk2 : k₂.1 < s j₂ := k₂.isLt
        omega
  have hcard : Fintype.card ((j : Fin m) × Fin (s j)) = Fintype.card (Fin n) := by
    simp [Fintype.card_sigma, Fintype.card_fin, hs_sum]
  have hbij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩
  have hsum_bij := Fintype.sum_bijective φ hbij (fun p => f (φ p)) f fun _ => rfl
  rw [← hsum_bij, Fintype.sum_sigma]

private theorem ros18_sum_biUnion_le {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      have hu : ∑ x ∈ t i ∪ s.biUnion t, f x ≤ ∑ x ∈ t i, f x + ∑ x ∈ s.biUnion t, f x := by
        calc ∑ x ∈ t i ∪ s.biUnion t, f x
            ≤ ∑ x ∈ t i ∪ s.biUnion t, f x + ∑ x ∈ t i ∩ s.biUnion t, f x := Nat.le_add_right _ _
          _ = ∑ x ∈ t i, f x + ∑ x ∈ s.biUnion t, f x := Finset.sum_union_inter
      exact hu.trans (Nat.add_le_add_left ih _)

private noncomputable def flipParityToAnd {n d : ℕ} (hn1 : 1 ≤ n)
    (For : RosFormula n (d + 1)) (hk : For.1 = GateKind.or)
    (hinv : IsSubspaceInvariant (evenWeightSubspace n) For)
    (heval : ∀ x : F2Vec n, For.eval x = parityVec x) :
    { F : RosFormula n (d + 1) //
      F.1 = GateKind.and ∧ IsSubspaceInvariant (evenWeightSubspace n) F ∧
      (∀ x, F.eval x = parityVec x) ∧ F.leafsize = For.leafsize } :=
  let F := For.dual.act (Pi.single ⟨0, hn1⟩ 1)
  have hFk : F.1 = .and := by
    simp [F, hk, GateKind.dual]
  have hFinv : IsSubspaceInvariant (evenWeightSubspace n) F := fun u hu => by
    simp only [F, RosFormula.act_add]
    rw [add_comm _ u, ← RosFormula.act_add, hinv.dual u hu]
  have hFeval : ∀ x, F.eval x = parityVec x := fun x => by
    simp only [F, RosFormula.eval_act, RosFormula.eval_dual, heval]
    have he : ∑ i : Fin n, (Pi.single ⟨0, hn1⟩ (1 : ZMod 2) : F2Vec n) i = 1 := by simp
    simp only [parityVec, Pi.add_apply, Finset.sum_add_distrib, he]
    rcases zmod2_cases (∑ i : Fin n, x i) with h | h <;> (simp [h]; try decide)
  have hFleaf : F.leafsize = For.leafsize := by simp [F]
  ⟨F, hFk, hFinv, hFeval, hFleaf⟩

private noncomputable def buildParityFormula (r : ℕ) (hr : 1 ≤ r) :
    ∀ (d : ℕ) (n : ℕ) (_hd : 1 ≤ d) (_hn1 : 1 ≤ n) (_hn2 : n ≤ r ^ d) (k : GateKind),
      { F : RosFormula n (d + 1) //
        F.1 = k ∧ IsSubspaceInvariant (evenWeightSubspace n) F ∧
        (∀ x, F.eval x = parityVec x) ∧ F.leafsize ≤ n * 2 ^ (d * (r - 1)) }
  | 0, _, hd, _, _, _ => absurd hd (by omega)
  | 1, n, _, hn1, hn2, k => by
      have hspec := parityDNF_spec hn1
      have hleaf_or : (parityDNF hn1).leafsize ≤ n * 2 ^ (1 * (r - 1)) := by
        simp only [Nat.one_mul]
        have hpow : 2 ^ (n - 1) ≤ 2 ^ (r - 1) := by
          apply Nat.pow_le_pow_right (by decide)
          have : n ≤ r := by simpa using hn2
          omega
        exact hspec.2.2.2.trans (Nat.mul_le_mul_left n hpow)
      rcases k with _ | _
      · obtain ⟨F, hk, hinv, heval, hleaf⟩ :=
          flipParityToAnd hn1 (parityDNF hn1) hspec.1 hspec.2.1 hspec.2.2.1
        exact ⟨F, hk, hinv, heval, hleaf.symm ▸ hleaf_or⟩
      · exact ⟨parityDNF hn1, hspec.1, hspec.2.1, hspec.2.2.1, hleaf_or⟩
  | d + 2, n, _, hn1, hn2, .and => by
      obtain ⟨For, hFor_k, hFor_inv, hFor_eval, hFor_leaf⟩ :=
        buildParityFormula r hr (d + 2) n (by omega) hn1 hn2 .or
      obtain ⟨F, hk, hinv, heval, hleaf⟩ :=
        flipParityToAnd hn1 For hFor_k hFor_inv hFor_eval
      exact ⟨F, hk, hinv, heval, hleaf.symm ▸ hFor_leaf⟩
  | d + 2, n, _, hn1, hn2, .or => by
      let B : ℕ := r ^ (d + 1)
      have hB : 1 ≤ B := Nat.one_le_pow (d + 1) r hr
      have hn_le_rB : n ≤ r * B := by
        dsimp only [B]
        rw [pow_succ'] at hn2
        exact hn2
      obtain ⟨hlen1, hlenr, hsum, hmem⟩ := splitSizes_spec r B hB n hn1 hn_le_rB
      let sz := splitSizes B n
      let m := sz.length
      have hm1 : 1 ≤ m := hlen1
      let s : Fin m → ℕ := fun j => sz[j.1]
      have hs_pos : ∀ j : Fin m, 1 ≤ s j := fun j => (hmem (s j) (List.getElem_mem j.isLt)).1
      have hs_le : ∀ j : Fin m, s j ≤ B := fun j => (hmem (s j) (List.getElem_mem j.isLt)).2
      have hs_sum : ∑ j : Fin m, s j = n := by
        rw [← hsum]
        have hlist : ∀ l : List ℕ, (∑ j : Fin l.length, l[j.1]) = l.sum := fun l => by
          induction l with
          | nil => simp
          | cons a l ih => simp [Fin.sum_univ_succ, ih]
        exact hlist sz
      let off : Fin m → ℕ := fun j => ∑ i : Fin m with i.1 < j.1, s i
      have hoff_bound : ∀ j : Fin m, off j + s j ≤ n := fun j => by
        rw [← hs_sum]
        have hsub : (Finset.univ.filter fun i : Fin m => i.1 < j.1) ⊆ Finset.univ.erase j := by
          intro i hi
          rw [Finset.mem_filter] at hi
          exact Finset.mem_erase.mpr ⟨Fin.ne_of_lt hi.2, Finset.mem_univ _⟩
        have hle := Finset.sum_le_sum_of_subset (f := s) hsub
        have hadd := Finset.add_sum_erase Finset.univ s (Finset.mem_univ j)
        dsimp only [off]
        omega
      let φ : ∀ j : Fin m, Fin (s j) ↪ Fin n := fun j => blockEmbedding (off j) (s j) (hoff_bound j)
      let sub : ∀ j : Fin m,
          { G : RosFormula (s j) (d + 2) //
            G.1 = .and ∧ IsSubspaceInvariant (evenWeightSubspace (s j)) G ∧
            (∀ y, G.eval y = parityVec y) ∧ G.leafsize ≤ s j * 2 ^ ((d + 1) * (r - 1)) } :=
        fun j => buildParityFormula r hr (d + 1) (s j) (by omega) (hs_pos j) (hs_le j) .and
      let G0 : ∀ j : Fin m, RosFormula (s j) (d + 2) := fun j => (sub j).1
      let G_lifted : ∀ j : Fin m, RosFormula n (d + 2) := fun j => liftFormula (φ j) (G0 j)
      let ej : ∀ j : Fin m, F2Vec n := fun j => Pi.single (φ j ⟨0, hs_pos j⟩) 1
      let H_lifted : ∀ j : Fin m, RosFormula n (d + 2) := fun j => (G_lifted j).act (ej j)
      let C_set : Fin m → Finset (RosFormula n (d + 1)) := fun j => (G_lifted j).2.1
      let D_set : Fin m → Finset (RosFormula n (d + 1)) := fun j => (H_lifted j).2.1
      have hG_eval : ∀ j x, (G_lifted j).eval x = parityVec (fun k => x (φ j k)) := fun j x => by
        rw [liftFormula_eval]
        exact (sub j).2.2.2.1 _
      have hH_eval : ∀ j x, (H_lifted j).eval x = !(parityVec (fun k => x (φ j k))) := fun j x => by
        simp only [H_lifted, RosFormula.eval_act, hG_eval j]
        have he : ∑ k : Fin (s j), (ej j) (φ j k) = 1 := by
          have h0 : ∀ k : Fin (s j), (ej j) (φ j k) =
              if k = ⟨0, hs_pos j⟩ then (1 : ZMod 2) else 0 := fun k => by
            dsimp only [ej]
            by_cases hk : k = ⟨0, hs_pos j⟩
            · subst hk; simp
            · have hne : φ j k ≠ φ j ⟨0, hs_pos j⟩ := fun h => hk ((φ j).injective h)
              simp [hne, hk]
          simp_rw [h0]
          simp
        simp only [parityVec, Pi.add_apply, Finset.sum_add_distrib, he]
        rcases zmod2_cases (∑ k : Fin (s j), x (φ j k)) with h | h <;> (simp [h]; try decide)
      have hG_eq : ∀ j, G_lifted j = (.and, (G_lifted j).2) := fun j =>
        Prod.ext (sub j).2.1 rfl
      have hH_eq : ∀ j, H_lifted j = (.and, (H_lifted j).2) := fun j =>
        Prod.ext ((RosFormula.fst_act (ej j) (G_lifted j)).trans
          ((fst_liftFormula (φ j) (G0 j)).trans (sub j).2.1)) rfl
      have hG_and : ∀ j x, (G_lifted j).eval x = true ↔ ∀ c ∈ C_set j, c.eval x = true := fun j x => by
        rw [hG_eq j, RosFormula.eval_and_iff]
      have hH_and : ∀ j x, (H_lifted j).eval x = true ↔ ∀ c ∈ D_set j, c.eval x = true := fun j x => by
        rw [hH_eq j, RosFormula.eval_and_iff]
      have hG_act_same : ∀ j (u : F2Vec n),
          (∑ k : Fin (s j), u (φ j k)) = 0 →
          (G_lifted j).act u = G_lifted j ∧ (H_lifted j).act u = H_lifted j := by
        intro j u hsum0
        have hu_mem : (fun k => u (φ j k)) ∈ evenWeightSubspace (s j) := hsum0
        have hG1 : (G_lifted j).act u = G_lifted j := by
          dsimp only [G_lifted]
          rw [liftFormula_act, (sub j).2.2.1 _ hu_mem]
        have hH1 : (H_lifted j).act u = H_lifted j := by
          simp only [H_lifted, RosFormula.act_add]
          rw [add_comm (ej j) u, ← RosFormula.act_add, hG1]
        exact ⟨hG1, hH1⟩
      have hG_act_flip : ∀ j (u : F2Vec n),
          (∑ k : Fin (s j), u (φ j k)) = 1 →
          (G_lifted j).act u = H_lifted j ∧ (H_lifted j).act u = G_lifted j := by
        intro j u hsum1
        let e0_loc : F2Vec (s j) := Pi.single ⟨0, hs_pos j⟩ 1
        have he_eq : (fun k => (ej j) (φ j k)) = e0_loc := by
          ext k
          dsimp only [ej, e0_loc]
          by_cases hk : k = ⟨0, hs_pos j⟩
          · subst hk; simp
          · have hne : φ j k ≠ φ j ⟨0, hs_pos j⟩ := fun h => hk ((φ j).injective h)
            simp [hne, hk]
        have hu_plus : (fun k => u (φ j k)) + e0_loc ∈ evenWeightSubspace (s j) := by
          simp only [mem_evenWeightSubspace, Pi.add_apply, Finset.sum_add_distrib, hsum1, e0_loc,
            Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
          decide
        have hinv := (sub j).2.2.1 _ hu_plus
        have hG_flip_loc : (G0 j).act (fun k => u (φ j k)) = (G0 j).act e0_loc := by
          dsimp only [G0]
          calc (sub j).1.act (fun k => u (φ j k))
              = (sub j).1.act (((fun k => u (φ j k)) + e0_loc) + e0_loc) := by
                  rw [add_assoc, f2Vec_add_self, add_zero]
            _ = ((sub j).1.act ((fun k => u (φ j k)) + e0_loc)).act e0_loc :=
                (RosFormula.act_add _ _ _).symm
            _ = (sub j).1.act e0_loc := by rw [hinv]
        have hG1 : (G_lifted j).act u = H_lifted j := by
          calc (G_lifted j).act u
              = liftFormula (φ j) ((G0 j).act (fun k => u (φ j k))) := liftFormula_act (φ j) u (G0 j)
            _ = liftFormula (φ j) ((G0 j).act e0_loc) := by rw [hG_flip_loc]
            _ = liftFormula (φ j) ((G0 j).act (fun k => (ej j) (φ j k))) := by rw [he_eq]
            _ = (G_lifted j).act (ej j) := (liftFormula_act (φ j) (ej j) (G0 j)).symm
        have hH1 : (H_lifted j).act u = G_lifted j := by
          calc (H_lifted j).act u
              = ((G_lifted j).act (ej j)).act u := rfl
            _ = ((G_lifted j).act u).act (ej j) := by
                rw [RosFormula.act_add, add_comm (ej j) u, ← RosFormula.act_add]
            _ = (H_lifted j).act (ej j) := by rw [hG1]
            _ = G_lifted j := RosFormula.act_involutive (ej j) (G_lifted j)
        exact ⟨hG1, hH1⟩
      let M : F2Vec m → RosFormula n (d + 2) := fun a =>
        let unionSet := Finset.univ.biUnion fun j : Fin m =>
          if a j = 1 then C_set j else D_set j
        have hne : unionSet.Nonempty := by
          let j0 : Fin m := ⟨0, hm1⟩
          by_cases ha : a j0 = 1
          · obtain ⟨c, hc⟩ := (G_lifted j0).2.2
            exact ⟨c, Finset.mem_biUnion.mpr ⟨j0, Finset.mem_univ _, by simp [ha, C_set]; exact hc⟩⟩
          · obtain ⟨c, hc⟩ := (H_lifted j0).2.2
            exact ⟨c, Finset.mem_biUnion.mpr ⟨j0, Finset.mem_univ _, by simp [ha, D_set]; exact hc⟩⟩
        (.and, ⟨unionSet, hne⟩)
      have hM_eval : ∀ a x, (M a).eval x = true ↔
          ∀ j : Fin m, parityVec (fun k => x (φ j k)) = decide (a j = 1) := by
        intro a x
        simp only [M, RosFormula.eval_and_iff, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · intro h j
          by_cases ha : a j = 1
          · have hc : ∀ c ∈ C_set j, c.eval x = true := fun c hmem =>
              h c ⟨j, by simp [ha, hmem]⟩
            have hGe := (hG_and j x).mpr hc
            rw [hG_eval] at hGe
            simp [ha, hGe]
          · have hc : ∀ c ∈ D_set j, c.eval x = true := fun c hmem =>
              h c ⟨j, by simp [ha, hmem]⟩
            have hHe := (hH_and j x).mpr hc
            rw [hH_eval] at hHe
            have hpf : parityVec (fun k => x (φ j k)) = false := by
              cases hp : parityVec (fun k => x (φ j k))
              · rfl
              · rw [hp] at hHe; cases hHe
            simp [ha, hpf]
        · intro h c ⟨j, hj⟩
          by_cases ha : a j = 1
          · simp only [ha, ↓reduceIte] at hj
            have hGe : (G_lifted j).eval x = true := by
              rw [hG_eval, h j]; simp [ha]
            exact (hG_and j x).mp hGe c hj
          · simp only [ha, ↓reduceIte] at hj
            have hHe : (H_lifted j).eval x = true := by
              rw [hH_eval, h j]; simp [ha]
            exact (hH_and j x).mp hHe c hj
      have hM_act : ∀ a (u : F2Vec n),
          let pu : F2Vec m := fun j => ∑ k : Fin (s j), u (φ j k)
          (M a).act u = M (a + pu) := by
        intro a u pu
        simp only [M, RosFormula.act]
        congr 1
        apply Subtype.ext
        dsimp only
        have himg_bi :
            (Finset.univ.biUnion fun j : Fin m => if a j = 1 then C_set j else D_set j).image
                (RosFormula.act u) =
              Finset.univ.biUnion fun j : Fin m =>
                (if a j = 1 then C_set j else D_set j).image (RosFormula.act u) := by
          ext c
          simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun ⟨g, ⟨j, hj⟩, hg⟩ => ⟨j, g, hj, hg⟩, fun ⟨j, g, hj, hg⟩ => ⟨g, ⟨j, hj⟩, hg⟩⟩
        rw [himg_bi]
        refine Finset.biUnion_congr rfl fun j _ => ?_
        have hC_img : (C_set j).image (RosFormula.act u) = ((G_lifted j).act u).2.1 := rfl
        have hD_img : (D_set j).image (RosFormula.act u) = ((H_lifted j).act u).2.1 := rfl
        rcases zmod2_cases (pu j) with hpu | hpu
        · have ⟨hG1, hH1⟩ := hG_act_same j u hpu
          have ha_eq : (a + pu) j = a j := by simp [Pi.add_apply, hpu]
          by_cases ha : a j = 1
          · simp only [ha, ↓reduceIte, ha_eq, hC_img, hG1]; rfl
          · simp only [ha, ↓reduceIte, ha_eq, hD_img, hH1]; rfl
        · have ⟨hG1, hH1⟩ := hG_act_flip j u hpu
          have ha_flip : (a + pu) j = 1 ↔ a j ≠ 1 := by
            simp only [Pi.add_apply, hpu]
            rcases zmod2_cases (a j) with h | h <;> (simp [h]; try decide)
          by_cases ha : a j = 1
          · have hne : (a + pu) j ≠ 1 := fun h => absurd ha (ha_flip.mp h)
            simp only [ha, ↓reduceIte, hne, hC_img, hG1]; rfl
          · have h1 : (a + pu) j = 1 := ha_flip.mpr ha
            simp only [ha, ↓reduceIte, h1, hD_img, hH1]; rfl
      have hM_leaf : ∀ a, (M a).leafsize ≤ n * 2 ^ ((d + 1) * (r - 1)) := by
        intro a
        change ∑ c ∈ Finset.univ.biUnion (fun j : Fin m =>
            if a j = 1 then C_set j else D_set j), c.leafsize ≤ _
        refine (ros18_sum_biUnion_le Finset.univ
            (fun j : Fin m => if a j = 1 then C_set j else D_set j)
            (fun c : RosFormula n (d + 1) => c.leafsize)).trans ?_
        have hterm : ∀ j : Fin m,
            (∑ c ∈ (if a j = 1 then C_set j else D_set j), c.leafsize) ≤
              s j * 2 ^ ((d + 1) * (r - 1)) := by
          intro j
          by_cases ha : a j = 1
          · simp only [ha, ↓reduceIte]
            have hle_g : ∑ c ∈ C_set j, c.leafsize = (G_lifted j).leafsize := rfl
            rw [hle_g, liftFormula_leafsize]
            exact (sub j).2.2.2.2
          · simp only [ha, ↓reduceIte]
            have hle_h : ∑ c ∈ D_set j, c.leafsize = (H_lifted j).leafsize := rfl
            rw [hle_h, RosFormula.leafsize_act, liftFormula_leafsize]
            exact (sub j).2.2.2.2
        calc (∑ j : Fin m, ∑ c ∈ (if a j = 1 then C_set j else D_set j), c.leafsize)
            ≤ ∑ j : Fin m, s j * 2 ^ ((d + 1) * (r - 1)) :=
              Finset.sum_le_sum fun j _ => hterm j
          _ = (∑ j : Fin m, s j) * 2 ^ ((d + 1) * (r - 1)) := (Finset.sum_mul _ _ _).symm
          _ = n * 2 ^ ((d + 1) * (r - 1)) := by rw [hs_sum]
      let oddSet := Finset.univ.filter fun a : F2Vec m => parityVec a = true
      have hodd_ne : oddSet.Nonempty := ⟨Pi.single ⟨0, hm1⟩ 1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [parityVec]⟩⟩
      let F : RosFormula n (d + 3) := (.or, ⟨oddSet.image M, hodd_ne.image _⟩)
      refine ⟨F, rfl, ?_, ?_, ?_⟩
      · intro u hu
        simp only [F, RosFormula.act]
        congr 1
        apply Subtype.ext
        dsimp only
        rw [Finset.image_image]
        let pu : F2Vec m := fun j => ∑ k : Fin (s j), u (φ j k)
        have hpu_even : pu ∈ evenWeightSubspace m := by
          rw [mem_evenWeightSubspace]
          dsimp only [pu]
          rw [sum_blocks_eq s off (fun _ => rfl) hoff_bound hs_sum u]
          exact hu
        ext G'
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨a, ha, rfl⟩
          refine ⟨a + pu, ?_, ?_⟩
          · rw [Finset.mem_filter] at ha ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [parityVec_add_of_even hpu_even]
            exact ha.2
          · exact (hM_act a u).symm
        · rintro ⟨a, ha, rfl⟩
          refine ⟨a + pu, ?_, ?_⟩
          · rw [Finset.mem_filter] at ha ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [parityVec_add_of_even hpu_even]
            exact ha.2
          · change (M (a + pu)).act u = M a
            rw [hM_act (a + pu) u, add_assoc, f2Vec_add_self, add_zero]
      · intro x
        apply Bool.eq_iff_iff.mpr
        simp only [F, RosFormula.eval_or_iff, Finset.mem_image]
        let ax : F2Vec m := fun j => if parityVec (fun k => x (φ j k)) then 1 else 0
        have hpar_eq : parityVec x = parityVec ax := by
          have hsum_x : (∑ j : Fin m, ax j) = ∑ i : Fin n, x i := by
            rw [← sum_blocks_eq s off (fun _ => rfl) hoff_bound hs_sum x]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [ax, parityVec, φ]
            rcases zmod2_cases (∑ k : Fin (s j), x (blockEmbedding (off j) (s j) (hoff_bound j) k))
              with h | h <;> simp [h]
          simp only [parityVec, hsum_x]
        rw [hpar_eq]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, hMa⟩
          rw [hM_eval] at hMa
          have hax_eq : a = ax := by
            ext j
            have hj := hMa j
            dsimp only [ax]
            rcases zmod2_cases (a j) with ha0 | ha1
            · have hpf : parityVec (fun k => x (φ j k)) = false := by
                simpa [ha0] using hj.symm
              simp [ha0, hpf]
            · have hpt : parityVec (fun k => x (φ j k)) = true := by
                simpa [ha1] using hj.symm
              simp [ha1, hpt]
          rw [← hax_eq]
          exact (Finset.mem_filter.mp ha).2
        · intro hax_odd
          refine ⟨M ax, ⟨ax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax_odd⟩, rfl⟩,
            (hM_eval ax x).mpr fun j => ?_⟩
          dsimp only [ax]
          by_cases hp : parityVec (fun k => x (φ j k)) = true <;> simp [hp]
      · change ∑ g ∈ oddSet.image M, g.leafsize ≤ n * 2 ^ ((d + 2) * (r - 1))
        refine (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ?_
        have hsum_le : (∑ a ∈ oddSet, (M a).leafsize) ≤
            ∑ _ ∈ oddSet, n * 2 ^ ((d + 1) * (r - 1)) :=
          Finset.sum_le_sum fun a _ => hM_leaf a
        refine hsum_le.trans ?_
        rw [Finset.sum_const, smul_eq_mul, card_oddWeight_vecs hm1]
        have hmr : m - 1 ≤ r - 1 := by
          dsimp only [m, sz] at hlenr ⊢
          omega
        have hpow_m : 2 ^ (m - 1) ≤ 2 ^ (r - 1) :=
          Nat.pow_le_pow_right (by decide) hmr
        calc 2 ^ (m - 1) * (n * 2 ^ ((d + 1) * (r - 1)))
            ≤ 2 ^ (r - 1) * (n * 2 ^ ((d + 1) * (r - 1))) :=
              Nat.mul_le_mul_right _ hpow_m
          _ = n * (2 ^ (r - 1) * 2 ^ ((d + 1) * (r - 1))) := by ring
          _ = n * 2 ^ ((r - 1) + (d + 1) * (r - 1)) := by rw [pow_add]
          _ = n * 2 ^ ((d + 2) * (r - 1)) := by ring
termination_by d _ _ _ _ k => (d, match k with | .or => 0 | .and => 1)

/-- **Rossman Proposition 2.1 (Exact `d`-th Root Form):**
If `1 ≤ d`, `1 ≤ r`, and `n = r ^ d`, then `PARITY_n` has a `P`-invariant depth-`(d + 1)`
formula with either `.and` or `.or` output gate and `leafsize ≤ n * 2 ^ (d * (r - 1))`
(i.e. `≤ n * 2 ^ (d * (n^{1/d} - 1))`). -/
theorem parity_pInvariant_upper_bound_exact_root (d r : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (k : GateKind) :
    let n := r ^ d
    ∃ F : RosFormula n (d + 1),
      F.1 = k ∧ IsSubspaceInvariant (evenWeightSubspace n) F ∧
      (∀ x : F2Vec n, F.eval x = parityVec x) ∧
      F.leafsize ≤ n * 2 ^ (d * (r - 1)) ∧
      (F.leafsize : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ ((d : ℝ) * ((n : ℝ) ^ (1 / (d : ℝ)) - 1)) := by
  intro n
  have hn1 : 1 ≤ n := Nat.one_le_pow d r hr
  obtain ⟨F, hk, hinv, heval, hleaf⟩ := buildParityFormula r hr d n hd hn1 le_rfl k
  refine ⟨F, hk, hinv, heval, hleaf, ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hroot : (n : ℝ) ^ (1 / (d : ℝ)) = (r : ℝ) := by
    have hn_cast : (n : ℝ) = (r : ℝ) ^ d := by push_cast [n]; rfl
    rw [hn_cast, ← Real.rpow_natCast (r : ℝ) d, ← Real.rpow_mul hr_pos.le,
      mul_one_div_cancel hd_ne, Real.rpow_one]
  rw [hroot]
  have hleaf_r : (F.leafsize : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (d * (r - 1)) := by exact_mod_cast hleaf
  have hexp : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub hr, Nat.cast_one]
  rw [← Real.rpow_natCast (2 : ℝ) (d * (r - 1))] at hleaf_r
  push_cast at hleaf_r
  rwa [hexp] at hleaf_r

/-- **Rossman Proposition 2.1 (`parity_pInvariant_upper_bound`):**
For all `d, n ≥ 1` and either gate `k ∈ {.and, .or}`, `PARITY_n` is computable by a
`P`-invariant depth-`(d + 1)` formula with output gate `k` and
`leafsize ≤ n * 2 ^ (d * n^{1/d})`. -/
theorem parity_pInvariant_upper_bound (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (k : GateKind) :
    ∃ F : RosFormula n (d + 1),
      F.1 = k ∧ IsSubspaceInvariant (evenWeightSubspace n) F ∧
      (∀ x : F2Vec n, F.eval x = parityVec x) ∧
      (F.leafsize : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ ((d : ℝ) * (n : ℝ) ^ (1 / (d : ℝ))) := by
  classical
  have hex : ∃ r : ℕ, n ≤ r ^ d := ⟨n, Nat.le_self_pow (by omega) n⟩
  let r := Nat.find hex
  have hr_spec : n ≤ r ^ d := Nat.find_spec hex
  have hr1 : 1 ≤ r := by
    by_contra hr0
    have hr' : r = 0 := by omega
    rw [hr', zero_pow (by omega)] at hr_spec
    omega
  have hr_min : (r - 1) ^ d < n := by
    have hlt : r - 1 < r := by omega
    exact Nat.lt_of_not_le (Nat.find_min hex hlt)
  obtain ⟨F, hk, hinv, heval, hleaf⟩ := buildParityFormula r hr1 d n hd hn hr_spec k
  refine ⟨F, hk, hinv, heval, ?_⟩
  have hr_min_r : ((r - 1 : ℕ) : ℝ) ^ (d : ℝ) < (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hr_min
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hrm1_le : ((r - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / (d : ℝ)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hr_min_r.le (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hd_pos.ne', Real.rpow_one] at h1
  have hpow_le : (2 : ℝ) ^ (d * (r - 1)) ≤ (2 : ℝ) ^ ((d : ℝ) * (n : ℝ) ^ (1 / (d : ℝ))) := by
    rw [← Real.rpow_natCast (2 : ℝ) (d * (r - 1))]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    exact mul_le_mul_of_nonneg_left hrm1_le hd_pos.le
  calc (F.leafsize : ℝ)
      ≤ ((n * 2 ^ (d * (r - 1)) : ℕ) : ℝ) := by exact_mod_cast hleaf
    _ = (n : ℝ) * (2 : ℝ) ^ (d * (r - 1)) := by push_cast; rfl
    _ ≤ (n : ℝ) * (2 : ℝ) ^ ((d : ℝ) * (n : ℝ) ^ (1 / (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)


/-! ## Section 3: Depth-2 Base Case (`Lemma 4.1`), Weighted AM-GM (`Lemma 4.2`), & `Theorem 1.1` -/

private theorem exists_mem_sdiff_of_lt {n : ℕ} {U V : Subspace (ZMod 2) (F2Vec n)}
    (h : U < V) : ∃ w ∈ V, w ∉ U := by
  obtain ⟨w, hw⟩ := sdiffFinset_nonempty_of_lt h
  exact ⟨w, (mem_sdiffFinset.mp hw).1, (mem_sdiffFinset.mp hw).2⟩

private theorem f2_sub (a b : ZMod 2) : a - b = a + b := by
  revert a b; decide

private theorem minHammingSdiff_mono_sdiff {n : ℕ} {A B C D : Subspace (ZMod 2) (F2Vec n)}
    (hsub : sdiffFinset A B ⊆ sdiffFinset C D) (hne : (sdiffFinset A B).Nonempty) :
    minHammingSdiff C D ≤ minHammingSdiff A B := by
  obtain ⟨x, hxA, hxB, hwx⟩ := exists_minHammingSdiff_witness hne
  have hxCD := hsub (mem_sdiffFinset.mpr ⟨hxA, hxB⟩)
  rw [mem_sdiffFinset] at hxCD
  rw [← hwx]
  exact minHammingSdiff_le hxCD.1 hxCD.2

/-- Adding a vector `w₀ ∈ V \ U` produces an `L2` subspace `W ≤ V`. -/
theorem isL2Pair_sup_singleton {n : ℕ} {U V : Subspace (ZMod 2) (F2Vec n)} (hUV : U ≤ V)
    {w₀ : F2Vec n} (hwV : w₀ ∈ V) (hwU : w₀ ∉ U) :
    IsL2Pair U (U ⊔ Submodule.span (ZMod 2) {w₀}) ∧
      U ⊔ Submodule.span (ZMod 2) {w₀} ≤ V := by
  refine ⟨⟨le_sup_left, ?_⟩, sup_le hUV (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwV))⟩
  have hinf : U ⊓ Submodule.span (ZMod 2) {w₀} = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxU, hxS⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hxS
    obtain ⟨c, rfl⟩ := hxS
    rcases zmod2_cases c with rfl | rfl
    · simp
    · simp only [one_smul] at hxU
      exact absurd hxU hwU
  have hne : w₀ ≠ 0 := fun h0 => hwU (h0 ▸ Submodule.zero_mem U)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 2) {w₀})
  rw [hinf, finrank_bot, finrank_span_singleton hne, add_zero] at hdim
  exact hdim

private theorem atom_sep_implies_m_eq_one {n : ℕ} {U V : Subspace (ZMod 2) (F2Vec n)}
    (hL2 : IsL2Pair U V) (a : RosAtom n) (hU : ∀ u ∈ U, a.eval u = false)
    (hv : ∃ v₁ ∈ V, a.eval v₁ = true) :
    minHammingSdiff (perpSubspace U) (perpSubspace V) = 1 := by
  obtain ⟨v₁, hv₁V, hav₁⟩ := hv
  have h0 : a.eval 0 = false := hU 0 (Submodule.zero_mem U)
  cases a with
  | const b =>
      cases b
      · simp [RosAtom.eval] at hav₁
      · simp [RosAtom.eval] at h0
  | var i pos =>
      cases pos
      · simp [RosAtom.eval] at h0
      · have heiU : (Pi.single i (1 : ZMod 2) : F2Vec n) ∈ perpSubspace U := by
          rw [mem_perpSubspace]
          intro u hu
          rw [f2Dot_single_left]
          have hu0 := hU u hu
          simp only [RosAtom.eval, beq_true, decide_eq_false_iff_not] at hu0
          rcases zmod2_cases (u i) with hui | hui
          · exact hui
          · exact absurd hui hu0
        have heiV : (Pi.single i (1 : ZMod 2) : F2Vec n) ∉ perpSubspace V := by
          rw [mem_perpSubspace]
          intro hV
          have h1 := hV v₁ hv₁V
          rw [f2Dot_single_left] at h1
          simp only [RosAtom.eval, beq_true, decide_eq_true_eq] at hav₁
          rw [hav₁] at h1
          exact absurd h1 (by decide)
        have hle : minHammingSdiff (perpSubspace U) (perpSubspace V) ≤ 1 := by
          calc minHammingSdiff (perpSubspace U) (perpSubspace V)
              ≤ hammingWeight (Pi.single i (1 : ZMod 2) : F2Vec n) :=
                  minHammingSdiff_le heiU heiV
            _ = 1 := hammingWeight_single i
        have hpos : 0 < minHammingSdiff (perpSubspace U) (perpSubspace V) :=
          minHammingSdiff_pos_of_lt (perpSubspace_lt_iff.mpr hL2.lt)
        omega

private theorem sum_flip_indicator {n : ℕ} (v₀ : F2Vec n) (I : Finset (Fin n))
    (u_fn : Fin n → F2Vec n)
    (hdelta : ∀ i ∈ I, ∀ j ∈ I, (u_fn i + v₀) j = if i = j then 1 else 0)
    {D : Finset (Fin n)} (hDI : D ⊆ I) :
    (∑ i ∈ D, (u_fn i + v₀)) = (∑ i ∈ D, u_fn i) + (D.card : ZMod 2) • v₀ ∧
      ∀ j ∈ I, (∑ i ∈ D, (u_fn i + v₀)) j = if j ∈ D then 1 else 0 := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_add_distrib]
    congr 1
    clear hDI
    induction D using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
          Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm, ih, add_comm]
  · intro j hjI
    rw [Finset.sum_apply]
    have hcongr : ∑ i ∈ D, (u_fn i + v₀) j = ∑ i ∈ D, (if i = j then (1 : ZMod 2) else 0) :=
      Finset.sum_congr rfl fun i hiD => hdelta i (hDI hiD) j hjI
    rw [hcongr]
    simp only [Finset.sum_ite_eq']

private theorem f2Dot_indicator_card {n : ℕ} (I' D : Finset (Fin n)) (hDI : D ⊆ I')
    (v : F2Vec n) (hv : ∀ j ∈ I', j ∈ D ↔ v j = 1) :
    (D.card : ZMod 2) = f2Dot (fun j => if j ∈ I' then 1 else 0) v := by
  have hflt : I'.filter (· ∈ D) = D := by
    ext j; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hDI h, h⟩⟩
  have heq : (D.card : ZMod 2) = ∑ j ∈ I', (if j ∈ D then (1 : ZMod 2) else 0) := by
    rw [← Finset.sum_filter, hflt]; simp
  rw [heq]
  unfold f2Dot
  have huf : Finset.univ.filter (· ∈ I') = I' := by ext j; simp
  simp only [ite_mul, one_mul, zero_mul]
  conv_rhs => rw [← Finset.sum_filter, huf]
  refine Finset.sum_congr rfl fun j hjI' => ?_
  have hj := hv j hjI'
  rcases zmod2_cases (v j) with h | h <;> split_ifs with hd <;> simp_all

open Classical in
private theorem l2_sdiff_card_eq {n : ℕ} {U V : Subspace (ZMod 2) (F2Vec n)} (hL2 : IsL2Pair U V) :
    let Ufin : Finset (F2Vec n) := Finset.univ.filter (· ∈ U)
    let Vfin : Finset (F2Vec n) := Finset.univ.filter (· ∈ V)
    let VU : Finset (F2Vec n) := Finset.univ.filter (fun v => v ∈ V ∧ v ∉ U)
    VU.card = Ufin.card ∧ Vfin.card = 2 * Ufin.card := by
  intro Ufin Vfin VU
  obtain ⟨w₀, hw₀V, hw₀U⟩ := exists_mem_sdiff_of_lt hL2.lt
  have hVU_eq : VU = Ufin.image (fun u => u + w₀) := by
    ext v
    simp only [VU, Ufin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hvV, hvU⟩
      refine ⟨v + w₀, hL2.add_mem_of_notMem hvV hvU hw₀V hw₀U, ?_⟩
      ext i; simp [Pi.add_apply]; rw [add_assoc, f2_add_self, add_zero]
    · rintro ⟨u, huU, rfl⟩
      refine ⟨V.add_mem (hL2.1 huU) hw₀V, fun huw => hw₀U ?_⟩
      rw [← toggle_flip u w₀]
      exact U.add_mem huU huw
  have hinj_w : Function.Injective (fun u : F2Vec n => u + w₀) := fun a b hab => by
    have := congrArg (· + w₀) hab
    simpa only [add_assoc, f2Vec_add_self, add_zero] using this
  have hVU_card : VU.card = Ufin.card := by rw [hVU_eq, Finset.card_image_of_injective _ hinj_w]
  have hdisj : Disjoint Ufin VU := by
    rw [Finset.disjoint_left]; intro x hxU hxVU
    simp only [Ufin, VU, Finset.mem_filter, Finset.mem_univ, true_and] at hxU hxVU
    exact hxVU.2 hxU
  have hunion : Vfin = Ufin ∪ VU := by
    ext x; simp only [Vfin, Ufin, VU, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hxV; by_cases hxU : x ∈ U <;> [exact Or.inl hxU; exact Or.inr ⟨hxV, hxU⟩]
    · rintro (hxU | ⟨hxV, _⟩); exact hL2.1 hxU; exact hxV
  refine ⟨hVU_card, ?_⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hVU_card]
  omega

open Classical in
private theorem ros18_minimal_and_clause_lb {n : ℕ} {U V : Subspace (ZMod 2) (F2Vec n)}
    (hL2 : IsL2Pair U V) (S : Finset (RosAtom n)) (hS : S.Nonempty)
    (hS_ne1 : S.card ≠ 1) (hG_U : ∀ u ∈ U, RosFormula.eval (d := 1) (.and, ⟨S, hS⟩) u = false)
    (hv₀_ex : ∃ v ∈ V, RosFormula.eval (d := 1) (.and, ⟨S, hS⟩) v = true)
    (hred : ∀ a ∈ S, ∀ (hS' : (S.erase a).Nonempty),
      ∃ u ∈ U, RosFormula.eval (d := 1) (.and, ⟨S.erase a, hS'⟩) u = true) :
    minHammingSdiff (perpSubspace U) (perpSubspace V) ≤
        RosFormula.leafsize (d := 1) (.and, ⟨S, hS⟩) ∧
      (Finset.univ.filter fun v : F2Vec n =>
          v ∈ V ∧ v ∉ U ∧ RosFormula.eval (d := 1) (.and, ⟨S, hS⟩) v = true).card *
        2 ^ minHammingSdiff (perpSubspace U) (perpSubspace V) ≤
      (Finset.univ.filter (· ∈ V)).card := by
  let m := minHammingSdiff (perpSubspace U) (perpSubspace V)
  have hS_ge2 : 2 ≤ S.card := by have := hS.card_pos; omega
  obtain ⟨v₀, hv₀V, hv₀_true⟩ := hv₀_ex
  rw [RosFormula.eval_and_iff] at hv₀_true
  have hS_lit : ∀ a ∈ S, ∃ i pos, a = .var i pos := by
    intro a haS
    cases a with
    | const b =>
        cases b
        · have hb := hv₀_true (.const false) haS; cases hb
        · have hS'_ne : (S.erase (.const true)).Nonempty :=
            Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haS]; omega)
          obtain ⟨u, huU, hu1⟩ := hred (.const true) haS hS'_ne
          rw [RosFormula.eval_and_iff] at hu1
          have hGu : RosFormula.eval (d := 1) (.and, ⟨S, hS⟩) u = true := by
            rw [RosFormula.eval_and_iff]; intro c hc
            by_cases hct : c = .const true
            · subst hct; rfl
            · exact hu1 c (Finset.mem_erase.mpr ⟨hct, hc⟩)
          rw [hG_U u huU] at hGu; cases hGu
    | var i pos => exact ⟨i, pos, rfl⟩
  let coordOf : RosAtom n → Fin n := fun a =>
    match a with
    | .var i _ => i
    | .const _ => ⟨0, by obtain ⟨a₀, ha₀⟩ := hS; obtain ⟨i, _, _⟩ := hS_lit a₀ ha₀; exact i.pos⟩
  let I' : Finset (Fin n) := S.image coordOf
  have hinj_coord : Set.InjOn coordOf S := by
    intro a₁ ha₁ a₂ ha₂ heq
    obtain ⟨i₁, p₁, rfl⟩ := hS_lit a₁ ha₁
    obtain ⟨i₂, p₂, rfl⟩ := hS_lit a₂ ha₂
    dsimp [coordOf] at heq; subst heq
    have h1 := hv₀_true (.var i₁ p₁) ha₁
    have h2 := hv₀_true (.var i₁ p₂) ha₂
    change RosAtom.eval (.var i₁ p₁) v₀ = true at h1
    change RosAtom.eval (.var i₁ p₂) v₀ = true at h2
    cases p₁ <;> cases p₂ <;> simp_all [RosAtom.eval]
  have hleaf_eq : RosFormula.leafsize (d := 1) (.and, ⟨S, hS⟩) = I'.card := by
    have h1 : RosFormula.leafsize (d := 1) (.and, ⟨S, hS⟩) = S.card := by
      change ∑ _ ∈ S, (1 : ℕ) = S.card; simp
    rw [h1, Finset.card_image_of_injOn hinj_coord]
  have hu_exists : ∀ i : Fin n, i ∈ I' →
      ∃ u ∈ U, ∀ j ∈ I', (u + v₀) j = if i = j then 1 else 0 := by
    intro i hiI'
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hiI'
    obtain ⟨ia, pa, rfl⟩ := hS_lit a haS
    dsimp [coordOf]
    have hS'_ne : (S.erase (.var ia pa)).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haS]; omega)
    obtain ⟨u, huU, hu_true⟩ := hred (.var ia pa) haS hS'_ne
    rw [RosFormula.eval_and_iff] at hu_true
    refine ⟨u, huU, fun j hjI' => ?_⟩
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp hjI'
    obtain ⟨jb, pb, rfl⟩ := hS_lit b hbS
    dsimp [coordOf]
    by_cases hij : ia = jb
    · subst hij
      simp only [↓reduceIte]
      have hau_false : RosAtom.eval (.var ia pa) u = false := by
        cases hae : RosAtom.eval (.var ia pa) u
        · rfl
        · exfalso
          have hGu : RosFormula.eval (d := 1) (.and, ⟨S, hS⟩) u = true := by
            rw [RosFormula.eval_and_iff]; intro c hc
            by_cases hca : c = .var ia pa
            · subst hca; exact hae
            · exact hu_true c (Finset.mem_erase.mpr ⟨hca, hc⟩)
          rw [hG_U u huU] at hGu; cases hGu
      have hva := hv₀_true (.var ia pa) haS
      change RosAtom.eval (.var ia pa) v₀ = true at hva
      rcases zmod2_cases (u ia) with hui | hui <;>
        rcases zmod2_cases (v₀ ia) with hvi | hvi <;>
        cases pa <;> simp_all [RosAtom.eval]
    · simp only [hij, ↓reduceIte]
      have hne_b : RosAtom.var jb pb ≠ .var ia pa := fun heq => by
        injection heq with hc _; exact hij hc.symm
      have hub := hu_true (.var jb pb) (Finset.mem_erase.mpr ⟨hne_b, hbS⟩)
      have hvb := hv₀_true (.var jb pb) hbS
      change RosAtom.eval (.var jb pb) u = true at hub
      change RosAtom.eval (.var jb pb) v₀ = true at hvb
      rcases zmod2_cases (u jb) with huj | huj <;>
        rcases zmod2_cases (v₀ jb) with hvj | hvj <;>
        cases pb <;> simp_all [RosAtom.eval]
      exact f2_add_self 1
  choose! u_fn hu_in hu_delta using hu_exists
  have h_agree_absurd : ∀ z : F2Vec n, z ∈ U → (∀ i ∈ I', z i = v₀ i) → False := by
    intro z hzU hzi
    have hzG : RosFormula.eval (d := 1) (.and, ⟨S, hS⟩) z = true := by
      rw [RosFormula.eval_and_iff]; intro a haS
      obtain ⟨i, p, rfl⟩ := hS_lit a haS
      have hiI' : i ∈ I' := Finset.mem_image.mpr ⟨.var i p, haS, rfl⟩
      have hva := hv₀_true (.var i p) haS
      change RosAtom.eval (.var i p) z = true
      change RosAtom.eval (.var i p) v₀ = true at hva
      simpa [RosAtom.eval, hzi i hiI'] using hva
    rw [hG_U z hzU] at hzG; cases hzG
  let eI : F2Vec n := fun j => if j ∈ I' then 1 else 0
  have hv₀_dot : f2Dot eI v₀ = 1 := by
    rcases zmod2_cases (f2Dot eI v₀) with h0 | h1
    · exfalso
      let D₁ := I'.filter fun j => v₀ j = 1
      have hD₁I : D₁ ⊆ I' := Finset.filter_subset _ _
      obtain ⟨hz_sum, hz_coord⟩ := sum_flip_indicator v₀ I' u_fn hu_delta hD₁I
      have hcard_even : (D₁.card : ZMod 2) = 0 := by
        rw [f2Dot_indicator_card I' D₁ hD₁I v₀ fun j hj => by simp [D₁, hj], h0]
      refine h_agree_absurd (∑ i ∈ D₁, (u_fn i + v₀)) ?_ fun i hiI' => ?_
      · rw [hz_sum, hcard_even, zero_smul, add_zero]
        exact U.sum_mem fun i hiD₁ => hu_in i (hD₁I hiD₁)
      · rw [hz_coord i hiI']; simp only [D₁, Finset.mem_filter, hiI', true_and]
        rcases zmod2_cases (v₀ i) with hv | hv <;> simp [hv]
    · exact h1
  have heI_perpV : eI ∉ perpSubspace V := fun hV => by
    have h1 := (mem_perpSubspace.mp hV) v₀ hv₀V
    rw [hv₀_dot] at h1; exact absurd h1 (by decide)
  have heI_perpU : eI ∈ perpSubspace U := by
    rw [mem_perpSubspace]; intro u huU
    rcases zmod2_cases (f2Dot eI u) with h0 | h1
    · exact h0
    · exfalso
      let D₂ := I'.filter fun j => u j ≠ v₀ j
      have hD₂I : D₂ ⊆ I' := Finset.filter_subset _ _
      obtain ⟨hz_sum, hz_coord⟩ := sum_flip_indicator v₀ I' u_fn hu_delta hD₂I
      have hcard_even : (D₂.card : ZMod 2) = 0 := by
        have hdot := f2Dot_indicator_card I' D₂ hD₂I (u + v₀) fun j hj => by
          simp only [D₂, Finset.mem_filter, hj, true_and, Pi.add_apply]
          rcases zmod2_cases (u j) with hu | hu <;> rcases zmod2_cases (v₀ j) with hv | hv <;>
            simp [hu, hv]
        rw [hdot, f2Dot_add_right, h1, hv₀_dot]; decide
      refine h_agree_absurd (u + ∑ i ∈ D₂, (u_fn i + v₀)) ?_ fun i hiI' => ?_
      · rw [hz_sum, hcard_even, zero_smul, add_zero]
        exact U.add_mem huU (U.sum_mem fun i hiD₂ => hu_in i (hD₂I hiD₂))
      · rw [Pi.add_apply, hz_coord i hiI']; simp only [D₂, Finset.mem_filter, hiI', true_and]
        rcases zmod2_cases (u i) with hu | hu <;> rcases zmod2_cases (v₀ i) with hv | hv <;>
          simp [hu, hv]
        decide
  have hm_le_I : m ≤ I'.card := by
    have hfilt : (Finset.univ.filter fun j : Fin n => eI j ≠ 0) = I' := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; dsimp [eI]
      split_ifs with h <;> simp [h]
    have hwt : hammingWeight eI = I'.card := by simp [hammingWeight, hfilt]
    rw [← hwt]; exact minHammingSdiff_le heI_perpU heI_perpV
  refine ⟨hleaf_eq ▸ hm_le_I, ?_⟩
  let Kfin := Finset.univ.filter fun k : F2Vec n => k ∈ V ∧ ∀ j ∈ I', k j = 0
  let Vfin := Finset.univ.filter fun v : F2Vec n => v ∈ V
  let Gvfin := Finset.univ.filter fun v : F2Vec n =>
    v ∈ V ∧ v ∉ U ∧ RosFormula.eval (d := 1) (.and, ⟨S, hS⟩) v = true
  have hGv_le_K : Gvfin.card ≤ Kfin.card := by
    refine Finset.card_le_card_of_injOn (fun v => v + v₀) ?_ ?_
    · intro v hv
      simp only [Gvfin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Kfin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨V.add_mem hv.1 hv₀V, fun j hjI' => ?_⟩
      obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hjI'
      obtain ⟨ja, pa, rfl⟩ := hS_lit a haS
      dsimp [coordOf]
      have hGv := hv.2.2; rw [RosFormula.eval_and_iff] at hGv
      have hva := hGv (.var ja pa) haS
      have hv0a := hv₀_true (.var ja pa) haS
      change RosAtom.eval (.var ja pa) v = true at hva
      change RosAtom.eval (.var ja pa) v₀ = true at hv0a
      change v ja + v₀ ja = 0
      rcases zmod2_cases (v ja) with hv0 | hv1 <;>
        rcases zmod2_cases (v₀ ja) with hv00 | hv01 <;>
        cases pa <;> simp_all [RosAtom.eval]
      exact f2_add_self 1
    · intro v₁ _ v₂ _ heq
      have := congrArg (· + v₀) heq
      simpa only [add_assoc, f2Vec_add_self, add_zero] using this
  have hKV_inj : Kfin.card * 2 ^ I'.card ≤ Vfin.card := by
    rw [← Finset.card_powerset I', ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun p => p.1 + ∑ i ∈ p.2, (u_fn i + v₀)) ?_ ?_
    · rintro ⟨k, D⟩ hp
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at hp
      simp only [Kfin, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Vfin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact V.add_mem hp.1.1 (V.sum_mem fun i hiD => V.add_mem (hL2.1 (hu_in i (hp.2 hiD))) hv₀V)
    · rintro ⟨k₁, D₁⟩ hp₁ ⟨k₂, D₂⟩ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at hp₁ hp₂
      simp only [Kfin, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      dsimp only at heq
      have hD_mem : ∀ {A B : Finset (Fin n)} {a₁ a₂ : F2Vec n},
          (∀ j ∈ I', a₁ j = 0) → (∀ j ∈ I', a₂ j = 0) → A ⊆ I' → B ⊆ I' →
          a₁ + ∑ i ∈ A, (u_fn i + v₀) = a₂ + ∑ i ∈ B, (u_fn i + v₀) →
          ∀ j ∈ A, j ∈ B := by
        intro A B a₁ a₂ ha₁ ha₂ hAI hBI heq' j hjA
        have hjI' := hAI hjA
        have hej := congrFun heq' j
        rw [Pi.add_apply, Pi.add_apply, ha₁ j hjI', ha₂ j hjI', zero_add, zero_add] at hej
        obtain ⟨_, hcoord₁⟩ := sum_flip_indicator v₀ I' u_fn hu_delta hAI
        obtain ⟨_, hcoord₂⟩ := sum_flip_indicator v₀ I' u_fn hu_delta hBI
        rw [hcoord₁ j hjI', hcoord₂ j hjI'] at hej
        simp only [hjA, ↓reduceIte] at hej
        by_contra hjB
        simp only [hjB, ↓reduceIte] at hej
        exact absurd hej (by decide)
      have hD : D₁ = D₂ := Finset.ext fun j =>
        ⟨hD_mem hp₁.1.2 hp₂.1.2 hp₁.2 hp₂.2 heq j,
         hD_mem hp₂.1.2 hp₁.1.2 hp₂.2 hp₁.2 heq.symm j⟩
      subst hD
      have hk : k₁ = k₂ := by
        have := congrArg (· + ∑ i ∈ D₁, (u_fn i + v₀)) heq
        simpa only [add_assoc, f2Vec_add_self, add_zero] using this
      subst hk; rfl
  have hpow_le : 2 ^ m ≤ 2 ^ I'.card := Nat.pow_le_pow_right (by omega) hm_le_I
  calc Gvfin.card * 2 ^ m ≤ Kfin.card * 2 ^ m := Nat.mul_le_mul_right _ hGv_le_K
    _ ≤ Kfin.card * 2 ^ I'.card := Nat.mul_le_mul_left _ hpow_le
    _ ≤ Vfin.card := hKV_inj

private theorem bool_eq_true_of_ne_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b <;> [exact absurd rfl h; rfl]

open Classical in
private theorem depth2_or_false_true_aux {n : ℕ} {U V : Subspace (ZMod 2) (F2Vec n)}
    (hL2 : IsL2Pair U V) :
    ∀ M : ℕ, ∀ F : RosFormula n 2,
      F.size + F.leafsize ≤ M →
      F.1 = GateKind.or →
      (∀ u ∈ U, F.eval u = false) →
      (∀ w ∈ V, w ∉ U → F.eval w = true) →
      2 ^ (minHammingSdiff (perpSubspace U) (perpSubspace V) - 1) ≤ F.size ∧
        minHammingSdiff (perpSubspace U) (perpSubspace V) *
          2 ^ (minHammingSdiff (perpSubspace U) (perpSubspace V) - 1) ≤ F.leafsize := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
      intro F hM hkind hU hVU
      rcases F with ⟨k, ⟨Gset, hGset⟩⟩
      dsimp only at hkind; subst hkind
      let F₀ : RosFormula n 2 := (.or, ⟨Gset, hGset⟩)
      let m := minHammingSdiff (perpSubspace U) (perpSubspace V)
      have hm_pos : 1 ≤ m := minHammingSdiff_pos_of_lt (perpSubspace_lt_iff.mpr hL2.lt)
      obtain ⟨w₀, hw₀V, hw₀U⟩ := exists_mem_sdiff_of_lt hL2.lt
      have hw₀_true : F₀.eval w₀ = true := hVU w₀ hw₀V hw₀U
      by_cases hdead : ∃ G ∈ Gset, ∀ v ∈ V, G.eval v = false
      · obtain ⟨G, hGG, hGfalse⟩ := hdead
        let Gset' := Gset.erase G
        have hGset'_ne : Gset'.Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          have hsub : Gset = {G} := by
            ext g
            constructor
            · intro hg
              by_contra hgne
              have : g ∈ Gset' := Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hgne, hg⟩
              rw [hne] at this; exact absurd this (Finset.notMem_empty g)
            · intro hg; rw [Finset.mem_singleton] at hg; exact hg ▸ hGG
          have hw₀' := hw₀_true
          change RosFormula.eval (d := 2) (.or, ⟨Gset, hGset⟩) w₀ = true at hw₀'
          rw [RosFormula.eval_or_iff] at hw₀'
          obtain ⟨g, hg, hgw⟩ := hw₀'
          dsimp only at hg; rw [hsub, Finset.mem_singleton] at hg; subst hg
          rw [hGfalse w₀ hw₀V] at hgw; cases hgw
        let F' : RosFormula n 2 := (.or, ⟨Gset', hGset'_ne⟩)
        have hdrop_size : F'.size < F₀.size := by
          change ∑ g ∈ Gset.erase G, g.size < ∑ g ∈ Gset, g.size
          have h1 : 1 ≤ G.size := RosFormula.one_le_size G
          have hsum := Finset.add_sum_erase Gset (fun g : RosFormula n 1 => g.size) hGG
          omega
        have hdrop_leaf : F'.leafsize ≤ F₀.leafsize := by
          change ∑ g ∈ Gset.erase G, g.leafsize ≤ ∑ g ∈ Gset, g.leafsize
          have hsum := Finset.add_sum_erase Gset (fun g : RosFormula n 1 => g.leafsize) hGG
          omega
        have hU' : ∀ u ∈ U, F'.eval u = false := fun u hu => by
          rw [← Bool.not_eq_true]; intro hu1; rw [RosFormula.eval_or_iff] at hu1
          obtain ⟨g, hg, hgu⟩ := hu1
          have hfalse := hU u hu; rw [← Bool.not_eq_true, RosFormula.eval_or_iff] at hfalse
          exact hfalse ⟨g, Finset.mem_of_mem_erase hg, hgu⟩
        have hVU' : ∀ w ∈ V, w ∉ U → F'.eval w = true := fun w hwV hwU => by
          have hw1 := hVU w hwV hwU; rw [RosFormula.eval_or_iff] at hw1 ⊢
          obtain ⟨g, hg, hgw⟩ := hw1
          by_cases hge : g = G
          · subst hge; rw [hGfalse w hwV] at hgw; cases hgw
          · exact ⟨g, Finset.mem_erase.mpr ⟨hge, hg⟩, hgw⟩
        have hlt : F'.size + F'.leafsize < M := by
          have hm1 : F'.size + F'.leafsize < F₀.size + F₀.leafsize := by omega
          have hm2 : F₀.size + F₀.leafsize ≤ M := hM
          exact hm1.trans_le hm2
        obtain ⟨hs, hl⟩ := ih _ hlt F' le_rfl rfl hU' hVU'
        exact ⟨hs.trans hdrop_size.le, hl.trans hdrop_leaf⟩
      · push Not at hdead
        by_cases hor_child : ∃ G ∈ Gset, G.1 = GateKind.or
        · obtain ⟨⟨gk, ⟨S, hS⟩⟩, hGG, hgk⟩ := hor_child
          dsimp only at hgk; subst hgk
          obtain ⟨v₁, hv₁V, hv₁G⟩ := hdead (.or, ⟨S, hS⟩) hGG
          have hv₁_true : RosFormula.eval (d := 1) (.or, ⟨S, hS⟩) v₁ = true := by
            cases hge : RosFormula.eval (d := 1) (.or, ⟨S, hS⟩) v₁
            · exact absurd hge hv₁G
            · rfl
          rw [RosFormula.eval_or_iff] at hv₁_true
          obtain ⟨a, haS, hav₁⟩ := hv₁_true
          have haU : ∀ u ∈ U, a.eval u = false := fun u hu => by
            have hFu := hU u hu
            rw [← Bool.not_eq_true, RosFormula.eval_or_iff] at hFu
            have hGu : RosFormula.eval (d := 1) (.or, ⟨S, hS⟩) u ≠ true :=
              fun h => hFu ⟨(.or, ⟨S, hS⟩), hGG, h⟩
            rw [ne_eq, RosFormula.eval_or_iff] at hGu
            cases hae : a.eval u
            · rfl
            · exact absurd ⟨a, haS, hae⟩ hGu
          have hm1 : m = 1 := atom_sep_implies_m_eq_one hL2 a haU ⟨v₁, hv₁V, hav₁⟩
          have hF_size : 1 ≤ F₀.size := RosFormula.one_le_size F₀
          have hF_leaf : 1 ≤ F₀.leafsize := hF_size.trans (RosFormula.size_le_leafsize F₀)
          change 2 ^ (m - 1) ≤ F₀.size ∧ m * 2 ^ (m - 1) ≤ F₀.leafsize
          rw [hm1]; simpa using ⟨hF_size, hF_leaf⟩
        · push Not at hor_child
          have hand_all : ∀ G ∈ Gset, G.1 = GateKind.and := fun G hG => by
            cases hg1 : G.1; rfl; exact absurd hg1 (hor_child G hG)
          by_cases hred_lit :
              ∃ (G : RosFormula n 1) (hG : G ∈ Gset) (S : Finset (RosAtom n)) (hS : S.Nonempty),
                G = (.and, ⟨S, hS⟩) ∧ ∃ a ∈ S, ∃ (hS' : (S.erase a).Nonempty),
                  ∀ u ∈ U, RosFormula.eval (d := 1) (.and, ⟨S.erase a, hS'⟩) u = false
          · obtain ⟨G, hGG, S, hS, rfl, a, haS, hS', haU'⟩ := hred_lit
            let G' : RosFormula n 1 := (.and, ⟨S.erase a, hS'⟩)
            let Gset' : Finset (RosFormula n 1) := insert G' (Gset.erase (.and, ⟨S, hS⟩))
            let F' : RosFormula n 2 := (.or, ⟨Gset', Finset.insert_nonempty G' _⟩)
            have hG'_lt : G'.leafsize < RosFormula.leafsize (d := 1) (.and, ⟨S, hS⟩) := by
              change ∑ b ∈ S.erase a, (1 : ℕ) < ∑ b ∈ S, (1 : ℕ)
              simp only [Finset.sum_const, smul_eq_mul, mul_one]
              exact Finset.card_erase_lt_of_mem haS
            have hF'_size : F'.size ≤ F₀.size := by
              change ∑ g ∈ Gset', g.size ≤ ∑ g ∈ Gset, g.size
              have hle1 : ∑ g ∈ Gset', g.size ≤
                  G'.size + ∑ g ∈ Gset.erase (.and, ⟨S, hS⟩), g.size := by
                by_cases hmem : G' ∈ Gset.erase (.and, ⟨S, hS⟩)
                · simp only [Gset', Finset.insert_eq_of_mem hmem]; exact Nat.le_add_left _ _
                · simp only [Gset', Finset.sum_insert hmem]; exact le_rfl
              have hG_sz : G'.size = RosFormula.size (d := 1) (.and, ⟨S, hS⟩) := rfl
              rw [hG_sz, Finset.add_sum_erase Gset _ hGG] at hle1; exact hle1
            have hF'_leaf : F'.leafsize < F₀.leafsize := by
              change ∑ g ∈ Gset', g.leafsize < ∑ g ∈ Gset, g.leafsize
              have hle1 : ∑ g ∈ Gset', g.leafsize ≤
                  G'.leafsize + ∑ g ∈ Gset.erase (.and, ⟨S, hS⟩), g.leafsize := by
                by_cases hmem : G' ∈ Gset.erase (.and, ⟨S, hS⟩)
                · simp only [Gset', Finset.insert_eq_of_mem hmem]; exact Nat.le_add_left _ _
                · simp only [Gset', Finset.sum_insert hmem]; exact le_rfl
              have hlt1 : G'.leafsize + ∑ g ∈ Gset.erase (.and, ⟨S, hS⟩), g.leafsize <
                  RosFormula.leafsize (d := 1) (.and, ⟨S, hS⟩) +
                    ∑ g ∈ Gset.erase (.and, ⟨S, hS⟩), g.leafsize := by omega
              rw [Finset.add_sum_erase Gset _ hGG] at hlt1; omega
            have hU' : ∀ u ∈ U, F'.eval u = false := fun u hu => by
              rw [← Bool.not_eq_true, RosFormula.eval_or_iff]; rintro ⟨g, hg, hgu⟩
              rcases Finset.mem_insert.mp hg with rfl | hg'
              · rw [haU' u hu] at hgu; cases hgu
              · have hFu := hU u hu; rw [← Bool.not_eq_true, RosFormula.eval_or_iff] at hFu
                exact hFu ⟨g, Finset.mem_of_mem_erase hg', hgu⟩
            have hVU' : ∀ w ∈ V, w ∉ U → F'.eval w = true := fun w hwV hwU => by
              have hw1 := hVU w hwV hwU; rw [RosFormula.eval_or_iff] at hw1 ⊢
              obtain ⟨g, hg, hgw⟩ := hw1
              by_cases hge : g = (.and, ⟨S, hS⟩)
              · refine ⟨G', Finset.mem_insert_self _ _, ?_⟩
                subst hge; rw [RosFormula.eval_and_iff] at hgw ⊢
                exact fun b hb => hgw b (Finset.mem_of_mem_erase hb)
              · exact ⟨g, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hge, hg⟩), hgw⟩
            have hlt : F'.size + F'.leafsize < M := by
              have hm1 : F'.size + F'.leafsize < F₀.size + F₀.leafsize := by omega
              have hm2 : F₀.size + F₀.leafsize ≤ M := hM
              exact hm1.trans_le hm2
            obtain ⟨hs, hl⟩ := ih _ hlt F' le_rfl rfl hU' hVU'
            exact ⟨hs.trans hF'_size, hl.trans hF'_leaf.le⟩
          · by_cases hcard1 : ∃ G ∈ Gset, ∃ (S : Finset (RosAtom n)) (hS : S.Nonempty),
                G = (.and, ⟨S, hS⟩) ∧ S.card = 1
            · obtain ⟨G, hGG, S, hS, rfl, hS1⟩ := hcard1
              obtain ⟨a, hSa⟩ := Finset.card_eq_one.mp hS1
              obtain ⟨v₁, hv₁V, hv₁G⟩ := hdead (.and, ⟨S, hS⟩) hGG
              have hv₁_true : RosFormula.eval (d := 1) (.and, ⟨S, hS⟩) v₁ = true := by
                cases hge : RosFormula.eval (d := 1) (.and, ⟨S, hS⟩) v₁
                · exact absurd hge hv₁G
                · rfl
              rw [RosFormula.eval_and_iff] at hv₁_true
              have hav₁ : a.eval v₁ = true := hv₁_true a (hSa ▸ Finset.mem_singleton_self a)
              have haU : ∀ u ∈ U, a.eval u = false := fun u hu => by
                have hFu := hU u hu; rw [← Bool.not_eq_true, RosFormula.eval_or_iff] at hFu
                have hGu : RosFormula.eval (d := 1) (.and, ⟨S, hS⟩) u ≠ true :=
                  fun h => hFu ⟨(.and, ⟨S, hS⟩), hGG, h⟩
                rw [ne_eq, RosFormula.eval_and_iff] at hGu
                cases hae : a.eval u
                · rfl
                · exfalso
                  have hall : ∀ b ∈ S, RosFormula.eval (d := 0) b u = true := fun b hb => by
                    rw [hSa, Finset.mem_singleton] at hb; subst hb; exact hae
                  exact hGu hall
              have hm1 : m = 1 := atom_sep_implies_m_eq_one hL2 a haU ⟨v₁, hv₁V, hav₁⟩
              have hF_size : 1 ≤ F₀.size := RosFormula.one_le_size F₀
              have hF_leaf : 1 ≤ F₀.leafsize := hF_size.trans (RosFormula.size_le_leafsize F₀)
              change 2 ^ (m - 1) ≤ F₀.size ∧ m * 2 ^ (m - 1) ≤ F₀.leafsize
              rw [hm1]; simpa using ⟨hF_size, hF_leaf⟩
            · push Not at hred_lit hcard1
              have hclause_lb : ∀ G ∈ Gset, m ≤ G.leafsize ∧
                  ((Finset.univ.filter fun v : F2Vec n => v ∈ V ∧ v ∉ U ∧ G.eval v = true).card *
                    2 ^ m ≤ (Finset.univ.filter (· ∈ V)).card) := by
                intro G hGG
                rcases G with ⟨gk, ⟨S, hS⟩⟩
                have hgk : gk = GateKind.and := hand_all (_, ⟨S, hS⟩) hGG
                subst hgk
                refine ros18_minimal_and_clause_lb hL2 S hS (hcard1 _ hGG S hS rfl) ?_ ?_ ?_
                · intro u hu
                  have hFu := hU u hu; rw [← Bool.not_eq_true, RosFormula.eval_or_iff] at hFu
                  cases hge : RosFormula.eval (d := 1) (.and, ⟨S, hS⟩) u
                  · rfl
                  · exact absurd ⟨(.and, ⟨S, hS⟩), hGG, hge⟩ hFu
                · obtain ⟨v, hvV, hvG⟩ := hdead (.and, ⟨S, hS⟩) hGG
                  refine ⟨v, hvV, ?_⟩
                  cases hge : RosFormula.eval (d := 1) (.and, ⟨S, hS⟩) v
                  · exact absurd hge hvG
                  · rfl
                · intro a haS hS'
                  obtain ⟨u, huU, hne⟩ := hred_lit (.and, ⟨S, hS⟩) hGG S hS rfl a haS hS'
                  exact ⟨u, huU, bool_eq_true_of_ne_false hne⟩
              let VU := Finset.univ.filter fun v : F2Vec n => v ∈ V ∧ v ∉ U
              let Vfin := Finset.univ.filter fun v : F2Vec n => v ∈ V
              obtain ⟨hVU_eq_U, hV_eq_2U⟩ := l2_sdiff_card_eq hL2
              have hVU_pos : 0 < VU.card := Finset.card_pos.mpr ⟨w₀, by simp [VU, hw₀V, hw₀U]⟩
              have hcover : VU ⊆ Gset.biUnion fun G =>
                  Finset.univ.filter fun v : F2Vec n => v ∈ V ∧ v ∉ U ∧ G.eval v = true := by
                intro v hv
                simp only [VU, Finset.mem_filter, Finset.mem_univ, true_and] at hv
                have hv1 := hVU v hv.1 hv.2; rw [RosFormula.eval_or_iff] at hv1
                obtain ⟨G, hGG, hGv⟩ := hv1
                exact Finset.mem_biUnion.mpr ⟨G, hGG, by simp [hv.1, hv.2, hGv]⟩
              have hsum_card : VU.card ≤ ∑ G ∈ Gset,
                  (Finset.univ.filter fun v : F2Vec n =>
                    v ∈ V ∧ v ∉ U ∧ G.eval v = true).card :=
                (Finset.card_le_card hcover).trans Finset.card_biUnion_le
              have hmul_bound : VU.card * 2 ^ m ≤ Gset.card * (2 * VU.card) := by
                calc VU.card * 2 ^ m
                    ≤ (∑ G ∈ Gset, (Finset.univ.filter fun v : F2Vec n =>
                        v ∈ V ∧ v ∉ U ∧ G.eval v = true).card) * 2 ^ m :=
                        Nat.mul_le_mul_right _ hsum_card
                  _ = ∑ G ∈ Gset, (Finset.univ.filter fun v : F2Vec n =>
                        v ∈ V ∧ v ∉ U ∧ G.eval v = true).card * 2 ^ m := Finset.sum_mul _ _ _
                  _ ≤ ∑ _ ∈ Gset, Vfin.card := Finset.sum_le_sum fun G hG => (hclause_lb G hG).2
                  _ = Gset.card * Vfin.card := by simp
                  _ = Gset.card * (2 * VU.card) := by rw [hV_eq_2U, hVU_eq_U]
              have h2m : 2 ^ m = 2 ^ (m - 1) * 2 := by
                calc 2 ^ m = 2 ^ ((m - 1) + 1) := by congr 1; omega
                  _ = 2 ^ (m - 1) * 2 := by rw [pow_succ]
              have hGcard : 2 ^ (m - 1) ≤ Gset.card := by
                rw [h2m] at hmul_bound
                have hcancel : 2 ^ (m - 1) * (2 * VU.card) ≤ Gset.card * (2 * VU.card) := by
                  nlinarith
                exact Nat.le_of_mul_le_mul_right hcancel (by omega)
              have hF_size : F₀.size = Gset.card := by
                change ∑ G ∈ Gset, G.size = Gset.card
                have h1 : ∀ G ∈ Gset, G.size = 1 := fun G _ => rfl
                rw [Finset.sum_congr rfl h1]; simp
              have hF_leaf : m * Gset.card ≤ F₀.leafsize := by
                change m * Gset.card ≤ ∑ G ∈ Gset, G.leafsize
                calc m * Gset.card = ∑ _ ∈ Gset, m := by simp [mul_comm]
                  _ ≤ ∑ G ∈ Gset, G.leafsize :=
                      Finset.sum_le_sum fun G hG => (hclause_lb G hG).1
              refine ⟨hF_size ▸ hGcard, ?_⟩
              calc m * 2 ^ (m - 1) ≤ m * Gset.card := Nat.mul_le_mul_left m hGcard
                _ ≤ F₀.leafsize := hF_leaf

private theorem depth2_or_const_lb {n : ℕ} {U V : Subspace (ZMod 2) (F2Vec n)}
    (hL2 : IsL2Pair U V) (F : RosFormula n 2) (hk : F.1 = GateKind.or)
    (b : Bool) (hbU : ∀ u ∈ U, F.eval u = b) (hbVU : ∀ w ∈ V, w ∉ U → F.eval w = !b) :
    2 ^ (minHammingSdiff (perpSubspace U) (perpSubspace V) - 1) ≤ F.size ∧
      minHammingSdiff (perpSubspace U) (perpSubspace V) *
        2 ^ (minHammingSdiff (perpSubspace U) (perpSubspace V) - 1) ≤ F.leafsize := by
  cases b
  · exact depth2_or_false_true_aux hL2 _ F le_rfl hk hbU hbVU
  · obtain ⟨w₀, hw₀V, hw₀U⟩ := exists_mem_sdiff_of_lt hL2.lt
    let F' := F.act w₀
    have hF'_U : ∀ u ∈ U, F'.eval u = false := fun u hu => by
      rw [RosFormula.eval_act]
      have huwU : u + w₀ ∉ U := fun hm => hw₀U (toggle_flip u w₀ ▸ U.add_mem hu hm)
      exact hbVU (u + w₀) (V.add_mem (hL2.1 hu) hw₀V) huwU
    have hF'_VU : ∀ w ∈ V, w ∉ U → F'.eval w = true := fun w hwV hwU => by
      rw [RosFormula.eval_act]
      exact hbU (w + w₀) (hL2.add_mem_of_notMem hwV hwU hw₀V hw₀U)
    simpa only [F', RosFormula.size_act, RosFormula.leafsize_act] using
      depth2_or_false_true_aux hL2 _ F' le_rfl (by simp [F', hk]) hF'_U hF'_VU

/-- **Rossman Lemma 4.1 (`depth2_subspace_nonconst_lb`):**
For any `(U, V) ∈ L2` and any depth-`2` formula `F` that separates `U` from `V \ U` (without
requiring syntactic `U`-invariance), `size F ≥ 2 ^ (m - 1)` and `leafsize F ≥ m * 2 ^ (m - 1)`
where `m = min { |x| : x ∈ U^⊥ \ V^⊥ }`. -/
theorem depth2_subspace_nonconst_lb {n : ℕ} {U V : Subspace (ZMod 2) (F2Vec n)}
    (hL2 : IsL2Pair U V) (F : RosFormula n 2)
    (hsep : ∃ b : Bool, (∀ u ∈ U, F.eval u = b) ∧ (∀ w ∈ V, w ∉ U → F.eval w = !b)) :
    2 ^ (minHammingSdiff (perpSubspace U) (perpSubspace V) - 1) ≤ F.size ∧
      minHammingSdiff (perpSubspace U) (perpSubspace V) *
        2 ^ (minHammingSdiff (perpSubspace U) (perpSubspace V) - 1) ≤ F.leafsize := by
  obtain ⟨b, hbU, hbVU⟩ := hsep
  cases hk : F.1
  · simpa only [RosFormula.size_dual, RosFormula.leafsize_dual] using
      depth2_or_const_lb hL2 F.dual (by simp [hk, GateKind.dual]) (!b)
        (fun u hu => by simp [hbU u hu]) (fun w hwV hwU => by simp [hbVU w hwV hwU])
  · exact depth2_or_const_lb hL2 F hk b hbU hbVU

/-- General Weighted AM-GM power inequality for positive reals `a, b, c > 0`:
`a + c * (b / a) ^ (1 / c) ≥ (c + 1) * b ^ (1 / (c + 1))`, with equality iff `a = b ^ (1 / (c + 1))`. -/
theorem am_gm_power_ineq_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (c + 1) * b ^ (1 / (c + 1)) ≤ a + c * (b / a) ^ (1 / c) ∧
      ((c + 1) * b ^ (1 / (c + 1)) = a + c * (b / a) ^ (1 / c) ↔ a = b ^ (1 / (c + 1))) := by
  let B : ℝ := b ^ (1 / (c + 1))
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hb _
  have hc1_pos : 0 < c + 1 := by linarith
  have hB_pow : B ^ (c + 1) = b := by
    dsimp [B]
    rw [← Real.rpow_mul hb.le, one_div_mul_cancel hc1_pos.ne', Real.rpow_one]
  let x : ℝ := a / B
  have hx_pos : 0 < x := div_pos ha hB_pos
  have ha_eq : a = B * x := (mul_div_cancel₀ a hB_pos.ne').symm
  have hrhs_term : (b / a) ^ (1 / c) = B * Real.exp (-(1 / c) * Real.log x) := by
    have hdiv : b / a = B ^ c * x⁻¹ := by
      rw [← hB_pow, ha_eq]
      have hBc : B ^ (c + 1) = B ^ c * B := by rw [Real.rpow_add hB_pos, Real.rpow_one]
      rw [hBc]; field_simp
    rw [hdiv, Real.mul_rpow (Real.rpow_pos_of_pos hB_pos _).le (inv_nonneg.mpr hx_pos.le)]
    have hBc' : (B ^ c) ^ (1 / c) = B := by
      rw [← Real.rpow_mul hB_pos.le, mul_one_div_cancel hc.ne', Real.rpow_one]
    have hx' : (x⁻¹) ^ (1 / c) = Real.exp (-(1 / c) * Real.log x) := by
      rw [Real.rpow_def_of_pos (inv_pos.mpr hx_pos), Real.log_inv]; ring_nf
    rw [hBc', hx']
  have hexp_inv : -(1 / c) * Real.log x + 1 ≤ Real.exp (-(1 / c) * Real.log x) :=
    Real.add_one_le_exp _
  have hc_term : c * (-(1 / c) * Real.log x + 1) = -Real.log x + c := by field_simp
  have hmul := hc_term ▸ mul_le_mul_of_nonneg_left hexp_inv hc.le
  have hexp_x : Real.log x + 1 ≤ x := by
    have h := Real.add_one_le_exp (Real.log x); rwa [Real.exp_log hx_pos] at h
  have hcore : c + 1 ≤ x + c * Real.exp (-(1 / c) * Real.log x) := by linarith
  have hineq : (c + 1) * B ≤ a + c * (b / a) ^ (1 / c) := by
    rw [hrhs_term, ha_eq]
    calc (c + 1) * B = B * (c + 1) := by ring
      _ ≤ B * (x + c * Real.exp (-(1 / c) * Real.log x)) := mul_le_mul_of_nonneg_left hcore hB_pos.le
      _ = B * x + c * (B * Real.exp (-(1 / c) * Real.log x)) := by ring
  refine ⟨hineq, ?_⟩
  constructor
  · intro heq
    by_contra hne
    have hx_ne : x ≠ 1 := fun h => hne (by rw [ha_eq, h, mul_one])
    have hlog_ne : Real.log x ≠ 0 := fun h => by
      rcases Real.log_eq_zero.mp h with h0 | h1 | hm1
      · linarith
      · exact hx_ne h1
      · linarith
    have hstrict : Real.log x + 1 < x := by
      have h := Real.add_one_lt_exp hlog_ne; rwa [Real.exp_log hx_pos] at h
    have hcore_lt : c + 1 < x + c * Real.exp (-(1 / c) * Real.log x) := by linarith
    have hlt : (c + 1) * B < a + c * (b / a) ^ (1 / c) := by
      rw [hrhs_term, ha_eq]
      calc (c + 1) * B = B * (c + 1) := by ring
        _ < B * (x + c * Real.exp (-(1 / c) * Real.log x)) := mul_lt_mul_of_pos_left hcore_lt hB_pos
        _ = B * x + c * (B * Real.exp (-(1 / c) * Real.log x)) := by ring
    exact hlt.ne heq
  · intro hB
    have hx1 : x = 1 := by dsimp [x, B] at *; rw [hB, div_self hB_pos.ne']
    rw [hrhs_term, ha_eq, hx1, Real.log_one]
    simp only [mul_zero, Real.exp_zero, mul_one]
    ring

/-- **Rossman Lemma 4.2 (`am_gm_power_ineq`):**
For all real `a, b, c ≥ 1`, `a + c * (b / a) ^ (1 / c) ≥ (c + 1) * b ^ (1 / (c + 1))`, with
equality iff `a = b ^ (1 / (c + 1))`. -/
theorem am_gm_power_ineq {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (c + 1) * b ^ (1 / (c + 1)) ≤ a + c * (b / a) ^ (1 / c) ∧
      ((c + 1) * b ^ (1 / (c + 1)) = a + c * (b / a) ^ (1 / c) ↔ a = b ^ (1 / (c + 1))) :=
  am_gm_power_ineq_pos (by linarith) (by linarith) (by linarith)

/-- **Repaired Equation (4.3) (`[Ros18-E1]`):**
For `d ≥ 2`, `m > 0`, and `a > 0`, `a + (d - 1) * (m / a) ^ (1 / (d - 1)) ≥ d * m ^ (1 / d)`. -/
theorem eq43_repaired_am_gm {d : ℕ} (hd : 2 ≤ d) {m a : ℝ} (hm : 0 < m) (ha : 0 < a) :
    (d : ℝ) * m ^ (1 / (d : ℝ)) ≤
      a + ((d : ℝ) - 1) * (m / a) ^ (1 / ((d : ℝ) - 1)) := by
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h := (am_gm_power_ineq_pos ha hm (by linarith : 0 < (d : ℝ) - 1)).1
  have h1 : ((d : ℝ) - 1) + 1 = (d : ℝ) := by ring
  rwa [h1] at h

/-- **Falsification Counterexample for Printed Eq. (4.3) (`[Ros18-E1]`):**
In the printed text of *LMCS* 2019 (`Eq. (4.3)`), the right-hand side appears as
`d * (m / a) ^ (1 / d)` instead of `d * m ^ (1 / d)`. At `(d, m, a) = (2, 1, 1/2)` (which
also satisfies `1/2 > 0`), the printed bound `2 * (1 / (1/2)) ^ (1/2) = 2 * √2 > 5/2` fails
strictly against `a + (d - 1) * (m / a) ^ (1 / (d - 1)) = 5/2`, whereas the repaired bound
`d * m ^ (1 / d) = 2 ≤ 5/2` holds. -/
theorem eq43_printed_typo_counterexample :
    let d : ℝ := 2
    let m : ℝ := 1
    let a : ℝ := 1 / 2
    a + (d - 1) * (m / a) ^ (1 / (d - 1)) < d * (m / a) ^ (1 / d) ∧
      d * m ^ (1 / d) ≤ a + (d - 1) * (m / a) ^ (1 / (d - 1)) := by
  intro d m a
  have hlhs : a + (d - 1) * (m / a) ^ (1 / (d - 1)) = 5 / 2 := by
    dsimp [d, m, a]
    norm_num
  have hm_one : d * m ^ (1 / d) = 2 := by
    dsimp [d, m]
    norm_num
  let s : ℝ := (2 : ℝ) ^ (1 / (2 : ℝ))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
  have hs_sq : s * s = 2 := by
    have hpow : s ^ (2 : ℕ) = 2 := by
      dsimp [s]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / (2 : ℝ))) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith [sq s]
  have hrhs_eq : d * (m / a) ^ (1 / d) = 2 * s := by
    dsimp [d, m, a, s]
    norm_num
  have hlt : 5 / 2 < 2 * s := by
    nlinarith
  rw [hlhs, hm_one, hrhs_eq]
  exact ⟨hlt, by norm_num⟩

open Classical in
private theorem subspace_card_eq_pow_finrank {n : ℕ} (U : Subspace (ZMod 2) (F2Vec n)) :
    (Finset.univ.filter (· ∈ U)).card = 2 ^ Module.finrank (ZMod 2) U := by
  let B := Module.finBasis (ZMod 2) U
  have hcard1 : Fintype.card U = 2 ^ Module.finrank (ZMod 2) U := by
    have he := Fintype.card_congr B.equivFun.toEquiv
    rw [he, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hcard2 : (Finset.univ.filter (· ∈ U)).card = Fintype.card U := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
      fun u => ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [hcard2, hcard1]

open Classical in
private theorem orb_card_eq_pow_codim {n d : ℕ} (U : Subspace (ZMod 2) (F2Vec n))
    (G : RosFormula n d) :
    let Ufin := Finset.univ.filter (· ∈ U)
    let orb := Ufin.image (fun u => G.act u)
    let S : Subspace (ZMod 2) (F2Vec n) :=
      { carrier := { u | u ∈ U ∧ G.act u = G }
        zero_mem' := ⟨U.zero_mem, G.act_zero⟩
        add_mem' := fun {x y} hx hy =>
          ⟨U.add_mem hx.1 hy.1, by rw [← RosFormula.act_add, hx.2, hy.2]⟩
        smul_mem' := fun c x hx => by
          rcases zmod2_cases c with rfl | rfl
          · simp [U.zero_mem]
          · simpa using hx }
    S ≤ U ∧ orb.card = 2 ^ (Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) S) := by
  intro Ufin orb S
  have hSU : S ≤ U := fun _ hx => hx.1
  refine ⟨hSU, ?_⟩
  let Sfin := Finset.univ.filter (· ∈ S)
  have hcard_fiber : ∀ G' ∈ orb, (Ufin.filter (fun u => G.act u = G')).card = Sfin.card := by
    intro G' hG'
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hG'
    have hu₀U : u₀ ∈ U := by simpa [Ufin] using hu₀
    have hfilt : Ufin.filter (fun u => G.act u = G.act u₀) = Sfin.image (fun s => s + u₀) := by
      ext u
      simp only [Ufin, Sfin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨huU, hact⟩
        refine ⟨u + u₀, ⟨U.add_mem huU hu₀U, ?_⟩, ?_⟩
        · rw [← RosFormula.act_add, hact, RosFormula.act_involutive]
        · ext i; simp [Pi.add_apply]; rw [add_assoc, f2_add_self, add_zero]
      · rintro ⟨s, ⟨hsU, hsG⟩, rfl⟩
        refine ⟨U.add_mem hsU hu₀U, ?_⟩
        rw [← RosFormula.act_add, hsG]
    rw [hfilt]
    exact Finset.card_image_of_injective Sfin fun a b hab => by
      have := congrArg (· + u₀) hab
      simpa only [add_assoc, f2Vec_add_self, add_zero] using this
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun u => G.act u) (s := Ufin) (t := orb)
    (fun u hu => Finset.mem_image_of_mem _ hu)
  have hU_eq : Ufin.card = orb.card * Sfin.card := by
    rw [hsum, Finset.sum_congr rfl hcard_fiber]
    simp
  rw [subspace_card_eq_pow_finrank U, subspace_card_eq_pow_finrank S] at hU_eq
  have hle : Module.finrank (ZMod 2) S ≤ Module.finrank (ZMod 2) U := Submodule.finrank_mono hSU
  have hpow_mul : 2 ^ Module.finrank (ZMod 2) U =
      2 ^ (Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) S) *
        2 ^ Module.finrank (ZMod 2) S := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow_mul] at hU_eq
  exact (Nat.mul_right_cancel (Nat.pow_pos (by omega)) hU_eq).symm

open Classical in
private theorem extract_transitive_or_nonconst {n d : ℕ}
    {U V : Subspace (ZMod 2) (F2Vec n)} (hL2 : IsL2Pair U V) :
    ∀ k : ℕ, ∀ F : RosFormula n (d + 2),
      F.1 = GateKind.or →
      IsSubspaceInvariant U F →
      IsNonConstantOn V F →
      match F with
      | (_, ⟨Gset, _⟩) => Gset.card ≤ k →
        ∃ G : RosFormula n (d + 1), ∃ (horb : (Finset.univ.filter (· ∈ U) |>.image G.act).Nonempty),
          let orb := (Finset.univ.filter (· ∈ U)).image G.act
          let Forb : RosFormula n (d + 2) := (.or, ⟨orb, horb⟩)
          IsSubspaceInvariant U Forb ∧ IsNonConstantOn V Forb ∧ Forb.size ≤ F.size := by
  intro k
  induction k with
  | zero =>
      intro F _ _ _ hk
      rcases F with ⟨_, ⟨Gset, hGset⟩⟩
      dsimp only at hk
      have hpos : 0 < Gset.card := hGset.card_pos
      omega
  | succ k ih =>
      intro F hkind hinv hnc hk
      rcases F with ⟨gk, ⟨Gset, hGset⟩⟩
      dsimp only at hkind hk
      subst hkind
      have ⟨G, hGG⟩ := hGset
      let Ufin := Finset.univ.filter (· ∈ U)
      let orb := Ufin.image (fun u => G.act u)
      have horb_ne : orb.Nonempty := ⟨G, Finset.mem_image.mpr
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, U.zero_mem⟩, G.act_zero⟩⟩
      let Forb : RosFormula n (d + 2) := (.or, ⟨orb, horb_ne⟩)
      have horb_sub : orb ⊆ Gset := by
        intro G' hG'
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hG'
        have huU : u ∈ U := (Finset.mem_filter.mp hu).2
        have hact : G.act u ∈ (Gset.image (RosFormula.act u)) := Finset.mem_image_of_mem _ hGG
        have hset : Gset.image (RosFormula.act u) = Gset := by
          simpa [RosFormula.act] using congrArg (fun X : RosFormula n (d + 2) => X.2.1) (hinv u huU)
        rwa [← hset]
      have horb_inv : IsSubspaceInvariant U Forb := by
        intro u huU
        simp only [Forb, RosFormula.act]
        congr 1; apply Subtype.ext; ext G'
        simp only [orb, Ufin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨G'', ⟨v, hvU, rfl⟩, rfl⟩
          exact ⟨v + u, U.add_mem hvU huU, (G.act_add v u).symm⟩
        · rintro ⟨v, hvU, rfl⟩
          refine ⟨G.act (v + u), ⟨v + u, U.add_mem hvU huU, rfl⟩, ?_⟩
          rw [RosFormula.act_add, add_assoc, f2Vec_add_self, add_zero]
      have horb_size : Forb.size ≤ RosFormula.size (d := d + 2) (.or, ⟨Gset, hGset⟩) :=
        Finset.sum_le_sum_of_subset horb_sub
      by_cases hnc_orb : IsNonConstantOn V Forb
      · exact ⟨G, horb_ne, horb_inv, hnc_orb, horb_size⟩
      · have hconst_orb : ∃ b : Bool, ∀ v ∈ V, Forb.eval v = b := by
          refine ⟨Forb.eval 0, fun v hv => ?_⟩
          by_contra hne
          exact hnc_orb ⟨0, V.zero_mem, v, hv, Ne.symm hne⟩
        obtain ⟨b, hb⟩ := hconst_orb
        have hb_false : b = false := by
          cases b
          · rfl
          · exfalso
            obtain ⟨v₀, hv₀V, v₁, hv₁V, hne⟩ := hnc
            have hall_true : ∀ v ∈ V, RosFormula.eval (d := d + 2) (.or, ⟨Gset, hGset⟩) v = true := by
              intro v hvV
              have h1 := hb v hvV; rw [RosFormula.eval_or_iff] at h1 ⊢
              obtain ⟨g, hg, hgv⟩ := h1; exact ⟨g, horb_sub hg, hgv⟩
            rw [hall_true v₀ hv₀V, hall_true v₁ hv₁V] at hne; exact hne rfl
        subst hb_false
        let Gset' := Gset \ orb
        have hGset'_ne : Gset'.Nonempty := by
          obtain ⟨bF, hbFU, hbFVU⟩ := hinv.exists_sep_bool_of_l2 hL2 hnc
          obtain ⟨w₀, hw₀V, hw₀U⟩ := exists_mem_sdiff_of_lt hL2.lt
          cases bF
          · obtain ⟨g, hg, hgw⟩ := (RosFormula.eval_or_iff _ _).mp (hbFVU w₀ hw₀V hw₀U)
            refine ⟨g, Finset.mem_sdiff.mpr ⟨hg, fun hgo => ?_⟩⟩
            have h0 := hb w₀ hw₀V; rw [← Bool.not_eq_true, RosFormula.eval_or_iff] at h0
            exact h0 ⟨g, hgo, hgw⟩
          · obtain ⟨g, hg, hg0⟩ := (RosFormula.eval_or_iff _ _).mp (hbFU 0 U.zero_mem)
            refine ⟨g, Finset.mem_sdiff.mpr ⟨hg, fun hgo => ?_⟩⟩
            have h0 := hb 0 V.zero_mem; rw [← Bool.not_eq_true, RosFormula.eval_or_iff] at h0
            exact h0 ⟨g, hgo, hg0⟩
        let F' : RosFormula n (d + 2) := (.or, ⟨Gset', hGset'_ne⟩)
        have hF'_inv : IsSubspaceInvariant U F' := by
          intro u huU
          have hset : Gset.image (RosFormula.act u) = Gset := by
            simpa [RosFormula.act] using congrArg (fun X : RosFormula n (d + 2) => X.2.1) (hinv u huU)
          have horb_act : ∀ X : RosFormula n (d + 1), X.act u ∈ orb → X ∈ orb := by
            intro X hmem
            obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hmem
            have hvU : v ∈ U := (Finset.mem_filter.mp hv).2
            refine Finset.mem_image.mpr ⟨v + u,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, U.add_mem hvU huU⟩, ?_⟩
            simpa [RosFormula.act_add] using congrArg (RosFormula.act u) heq
          simp only [F', RosFormula.act]
          congr 1; apply Subtype.ext; ext G'
          simp only [Gset', Finset.mem_image, Finset.mem_sdiff]
          constructor
          · rintro ⟨G'', ⟨hG''_in, hG''_not⟩, rfl⟩
            exact ⟨hset ▸ Finset.mem_image_of_mem _ hG''_in, fun h => hG''_not (horb_act G'' h)⟩
          · rintro ⟨hG'_in, hG'_not⟩
            refine ⟨G'.act u, ⟨hset ▸ Finset.mem_image_of_mem _ hG'_in,
              fun h => hG'_not (horb_act G' (by simpa using h))⟩,
              RosFormula.act_involutive u G'⟩
        have hF'_eval : ∀ v ∈ V, F'.eval v = RosFormula.eval (d := d + 2) (.or, ⟨Gset, hGset⟩) v := by
          intro v hvV; apply Bool.eq_iff_iff.mpr
          simp only [F', RosFormula.eval_or_iff, Gset', Finset.mem_sdiff]
          constructor
          · rintro ⟨g, ⟨hg, _⟩, hgv⟩; exact ⟨g, hg, hgv⟩
          · rintro ⟨g, hg, hgv⟩
            refine ⟨g, ⟨hg, fun hgo => ?_⟩, hgv⟩
            have h0 := hb v hvV; rw [← Bool.not_eq_true, RosFormula.eval_or_iff] at h0
            exact h0 ⟨g, hgo, hgv⟩
        have hF'_nc : IsNonConstantOn V F' := by
          obtain ⟨v₀, hv₀V, v₁, hv₁V, hne⟩ := hnc
          exact ⟨v₀, hv₀V, v₁, hv₁V, by rwa [hF'_eval v₀ hv₀V, hF'_eval v₁ hv₁V]⟩
        have hG_mem_orb : G ∈ orb := Finset.mem_image.mpr
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, U.zero_mem⟩, G.act_zero⟩
        have hcard_lt : Gset'.card ≤ k := by
          have : Gset' ⊂ Gset := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.sdiff_subset, fun heq =>
              (Finset.mem_sdiff.mp (heq ▸ hGG)).2 hG_mem_orb⟩
          have hlt := Finset.card_lt_card this; omega
        obtain ⟨G₀, h_orb0, h0_inv, h0_nc, h0_sz⟩ := ih F' rfl hF'_inv hF'_nc hcard_lt
        exact ⟨G₀, h_orb0, h0_inv, h0_nc, h0_sz.trans (Finset.sum_le_sum_of_subset Finset.sdiff_subset)⟩

open Classical in
private theorem theorem11_l2 {n : ℕ} :
    ∀ d : ℕ, ∀ (U V : Subspace (ZMod 2) (F2Vec n)), IsL2Pair U V →
      ∀ F : RosFormula n (d + 2),
        IsSubspaceInvariant U F → IsNonConstantOn V F →
        (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) *
          ((minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ) ^
            (1 / ((d + 1 : ℕ) : ℝ)) - 1)) ≤ (F.size : ℝ) := by
  intro d
  induction d with
  | zero =>
      intro U V hL2 F hinv hnc
      obtain ⟨hsz, _⟩ := depth2_subspace_nonconst_lb hL2 F (hinv.exists_sep_bool_of_l2 hL2 hnc)
      have hcast : (2 : ℝ) ^ (minHammingSdiff (perpSubspace U) (perpSubspace V) - 1) ≤ (F.size : ℝ) := by
        exact_mod_cast hsz
      have hm_pos : 1 ≤ minHammingSdiff (perpSubspace U) (perpSubspace V) :=
        minHammingSdiff_pos_of_lt (perpSubspace_lt_iff.mpr hL2.lt)
      have hexp : (((0 + 1 : ℕ) : ℝ) *
          ((minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ) ^ (1 / ((0 + 1 : ℕ) : ℝ)) - 1)) =
          ((minHammingSdiff (perpSubspace U) (perpSubspace V) - 1 : ℕ) : ℝ) := by
        simp only [Nat.cast_one, zero_add, div_one, Real.rpow_one, one_mul]
        rw [Nat.cast_sub hm_pos, Nat.cast_one]
      rw [hexp, Real.rpow_natCast]
      exact hcast
  | succ d ih =>
      intro U V hL2 F hinv hnc
      suffices h_or : ∀ F₀ : RosFormula n (d + 3), F₀.1 = GateKind.or →
          IsSubspaceInvariant U F₀ → IsNonConstantOn V F₀ →
          (2 : ℝ) ^ (((d + 2 : ℕ) : ℝ) *
            ((minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ) ^
              (1 / ((d + 2 : ℕ) : ℝ)) - 1)) ≤ (F₀.size : ℝ) by
        cases hk : F.1
        · have := h_or F.dual (by simp [hk, GateKind.dual]) hinv.dual hnc.dual
          simpa only [RosFormula.size_dual] using this
        · exact h_or F hk hinv hnc
      intro F₀ hkind hinv₀ hnc₀
      rcases F₀ with ⟨gk, ⟨Gset, hGset⟩⟩
      dsimp only at hkind; subst hkind
      obtain ⟨G, h_orb_ne, hForb_inv, hForb_nc, hForb_sz⟩ :=
        extract_transitive_or_nonconst hL2 Gset.card (.or, ⟨Gset, hGset⟩) rfl hinv₀ hnc₀ le_rfl
      let Ufin := Finset.univ.filter (· ∈ U)
      let orb := Ufin.image (fun u => G.act u)
      let Forb : RosFormula n (d + 3) := (.or, ⟨orb, h_orb_ne⟩)
      let S : Subspace (ZMod 2) (F2Vec n) :=
        { carrier := { u | u ∈ U ∧ G.act u = G }
          zero_mem' := ⟨U.zero_mem, G.act_zero⟩
          add_mem' := fun {x y} hx hy =>
            ⟨U.add_mem hx.1 hy.1, by rw [← RosFormula.act_add, hx.2, hy.2]⟩
          smul_mem' := fun c x hx => by
            rcases zmod2_cases c with rfl | rfl
            · simp [U.zero_mem]
            · simpa using hx }
      have hSU_orb := orb_card_eq_pow_codim U G
      have hSU : S ≤ U := hSU_orb.1
      have horb_card : orb.card = 2 ^ (Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) S) :=
        hSU_orb.2
      let a_nat := Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) S + 1
      have hForb_sz_eq : Forb.size = 2 ^ (a_nat - 1) * G.size := by
        change ∑ G' ∈ orb, G'.size = 2 ^ (a_nat - 1) * G.size
        have hconst : ∀ G' ∈ orb, G'.size = G.size := by
          intro G' hG'
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hG'
          exact RosFormula.size_act u G
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, horb_card]
        rfl
      obtain ⟨T, hL4, hTV, hm_div⟩ := exists_l4Quad_extend_left_real hL2 hSU
      have hST : IsL2Pair S T := hL4.left
      obtain ⟨w₁, hw₁T, hw₁S⟩ := exists_mem_sdiff_of_lt hST.lt
      have hw₁U : w₁ ∉ U := fun hm => hw₁S (hL4.2.2.1 ▸ Submodule.mem_inf.mpr ⟨hw₁T, hm⟩)
      have hw₁V : w₁ ∈ V := hTV hw₁T
      obtain ⟨b, hbU, hbVU⟩ := hForb_inv.exists_sep_bool_of_l2 hL2 hForb_nc
      have hex_u : ∃ u ∈ U, IsNonConstantOn T (G.act u) := by
        cases b
        · have h1 := hbVU w₁ hw₁V hw₁U
          rw [Bool.not_false, RosFormula.eval_or_iff] at h1
          obtain ⟨G', hG', hG'w⟩ := h1
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hG'
          refine ⟨u, (Finset.mem_filter.mp hu).2, 0, T.zero_mem, w₁, hw₁T, ?_⟩
          have h0 := hbU 0 U.zero_mem
          rw [← Bool.not_eq_true, RosFormula.eval_or_iff] at h0
          have hG0 : (G.act u).eval 0 = false := by
            cases hge : (G.act u).eval 0 <;> [rfl; exact absurd ⟨G.act u, hG', hge⟩ h0]
          rw [hG0, hG'w]; decide
        · have h1 := hbU 0 U.zero_mem
          rw [RosFormula.eval_or_iff] at h1
          obtain ⟨G', hG', hG'0⟩ := h1
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hG'
          refine ⟨u, (Finset.mem_filter.mp hu).2, 0, T.zero_mem, w₁, hw₁T, ?_⟩
          have h0 := hbVU w₁ hw₁V hw₁U
          rw [Bool.not_true, ← Bool.not_eq_true, RosFormula.eval_or_iff] at h0
          have hGw : (G.act u).eval w₁ = false := by
            cases hge : (G.act u).eval w₁ <;> [rfl; exact absurd ⟨G.act u, hG', hge⟩ h0]
          rw [hG'0, hGw]; decide
      obtain ⟨u₀, hu₀U, hGu_nc⟩ := hex_u
      have hGu_inv : IsSubspaceInvariant S (G.act u₀) := fun s hsS => by
        rw [RosFormula.act_add, add_comm u₀ s, ← RosFormula.act_add, hsS.2]
      have hih := ih S T hST (G.act u₀) hGu_inv hGu_nc
      rw [RosFormula.size_act] at hih
      let m : ℝ := (minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ)
      let m' : ℝ := (minHammingSdiff (perpSubspace S) (perpSubspace T) : ℝ)
      let a : ℝ := (a_nat : ℝ)
      have ha1 : (1 : ℝ) ≤ a := by dsimp [a, a_nat]; exact_mod_cast (by omega : 1 ≤ a_nat)
      have hm1 : (1 : ℝ) ≤ m := by
        dsimp [m]; exact_mod_cast minHammingSdiff_pos_of_lt (perpSubspace_lt_iff.mpr hL2.lt)
      have hrpow_le : (m / a) ^ (1 / ((d + 1 : ℕ) : ℝ)) ≤ m' ^ (1 / ((d + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hm_div (by positivity)
      have hexp_le1 : ((d + 1 : ℕ) : ℝ) * ((m / a) ^ (1 / ((d + 1 : ℕ) : ℝ)) - 1) ≤
          ((d + 1 : ℕ) : ℝ) * (m' ^ (1 / ((d + 1 : ℕ) : ℝ)) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hG_lb : (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) * ((m / a) ^ (1 / ((d + 1 : ℕ) : ℝ)) - 1)) ≤
          (G.size : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le1).trans hih
      have ha_pow : (2 : ℝ) ^ (a - 1) = ((2 ^ (a_nat - 1) : ℕ) : ℝ) := by
        have hsub : ((a_nat - 1 : ℕ) : ℝ) = a - 1 := by dsimp [a, a_nat]; push_cast; ring
        rw [← hsub, Real.rpow_natCast]; push_cast; rfl
      have hForb_r : (2 : ℝ) ^ (a - 1) *
          (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) * ((m / a) ^ (1 / ((d + 1 : ℕ) : ℝ)) - 1)) ≤
          (Forb.size : ℝ) := by
        rw [ha_pow, hForb_sz_eq]
        have hmul := mul_le_mul_of_nonneg_left hG_lb (by positivity : (0 : ℝ) ≤ ((2 ^ (a_nat - 1) : ℕ) : ℝ))
        exact hmul.trans_eq (by push_cast; rfl)
      have h_amgm := eq43_repaired_am_gm (by omega : 2 ≤ d + 2) (by linarith : 0 < m)
        (by linarith : 0 < a)
      have h_eq_d : ((d + 2 : ℕ) : ℝ) - 1 = ((d + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h_eq_d] at h_amgm
      have hexp_combine :
          ((d + 2 : ℕ) : ℝ) * (m ^ (1 / ((d + 2 : ℕ) : ℝ)) - 1) ≤
            (a - 1) + ((d + 1 : ℕ) : ℝ) * ((m / a) ^ (1 / ((d + 1 : ℕ) : ℝ)) - 1) := by
        push_cast at h_amgm ⊢; linarith
      have hpow_comb :
          (2 : ℝ) ^ (((d + 2 : ℕ) : ℝ) * (m ^ (1 / ((d + 2 : ℕ) : ℝ)) - 1)) ≤
            (2 : ℝ) ^ (a - 1) *
              (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) * ((m / a) ^ (1 / ((d + 1 : ℕ) : ℝ)) - 1)) := by
        rw [← Real.rpow_add (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_combine
      exact hpow_comb.trans (hForb_r.trans (by exact_mod_cast hForb_sz))

/-- **Rossman Theorem 1.1 (`subspaceInv_ac0_formula_lb`):**
For any linear subspaces `U < V` of `𝔽₂^n` and `d ≥ 1`, every `U`-invariant depth-`(d + 1)`
formula `F` that is non-constant on `V` has `size F ≥ 2 ^ (d * (m^{1/d} - 1))`, where
`m = min { |x| : x ∈ U^⊥ \ V^⊥ }`. -/
theorem subspaceInv_ac0_formula_lb {n d : ℕ} (hd : 1 ≤ d)
    {U V : Subspace (ZMod 2) (F2Vec n)} (hUV : U < V)
    (F : RosFormula n (d + 1)) (hinv : IsSubspaceInvariant U F) (hnc : IsNonConstantOn V F) :
    (2 : ℝ) ^ ((d : ℝ) *
      ((minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ) ^ (1 / (d : ℝ)) - 1)) ≤
      (F.size : ℝ) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨v₀, hv₀V, v₁, hv₁V, hne⟩ := hnc
  have hw_ex : ∃ w₀ ∈ V, w₀ ∉ U ∧ F.eval w₀ ≠ F.eval 0 := by
    by_cases h0 : F.eval v₀ = F.eval 0
    · refine ⟨v₁, hv₁V, fun hm => ?_, fun h1 => hne (h0.trans h1.symm)⟩
      rw [hinv.const_on_subspace v₁ hm] at hne
      exact hne h0
    · exact ⟨v₀, hv₀V, fun hm => h0 (hinv.const_on_subspace v₀ hm), h0⟩
  obtain ⟨w₀, hw₀V, hw₀U, hne₀⟩ := hw_ex
  let W := U ⊔ Submodule.span (ZMod 2) {w₀}
  obtain ⟨hUW_l2, hWV⟩ := isL2Pair_sup_singleton hUV.le hw₀V hw₀U
  have hnc_W : IsNonConstantOn W F := ⟨0, W.zero_mem, w₀, Submodule.mem_sup_right
    (Submodule.subset_span (Set.mem_singleton w₀)), Ne.symm hne₀⟩
  have hbase := theorem11_l2 d' U W hUW_l2 F hinv hnc_W
  have hm_mono : minHammingSdiff (perpSubspace U) (perpSubspace V) ≤
      minHammingSdiff (perpSubspace U) (perpSubspace W) := by
    apply minHammingSdiff_mono_sdiff _ (sdiffFinset_nonempty_of_lt (perpSubspace_lt_iff.mpr hUW_l2.lt))
    intro x hx
    rw [mem_sdiffFinset] at hx ⊢
    exact ⟨hx.1, fun hV => hx.2 (perpSubspace_antitone hWV hV)⟩
  have hm_pos : (0 : ℝ) ≤ (minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ) := by positivity
  have hm_r : (minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ) ≤
      (minHammingSdiff (perpSubspace U) (perpSubspace W) : ℝ) := by exact_mod_cast hm_mono
  have hrpow : (minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ) ^ (1 / ((d' + 1 : ℕ) : ℝ)) ≤
      (minHammingSdiff (perpSubspace U) (perpSubspace W) : ℝ) ^ (1 / ((d' + 1 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow hm_pos hm_r (by positivity)
  have hexp : ((d' + 1 : ℕ) : ℝ) *
      ((minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ) ^ (1 / ((d' + 1 : ℕ) : ℝ)) - 1) ≤
      ((d' + 1 : ℕ) : ℝ) *
        ((minHammingSdiff (perpSubspace U) (perpSubspace W) : ℝ) ^ (1 / ((d' + 1 : ℕ) : ℝ)) - 1) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hbase

/-- Specialization of `Theorem 1.1` to `P`-invariant depth-`(d + 1)` formulas computing
`PARITY_n` (`U = evenWeightSubspace n`, `V = ⊤`, `m = n`): `size F ≥ 2 ^ (d * (n^{1/d} - 1))`. -/
theorem parity_pInvariant_ac0_formula_lb {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (F : RosFormula n (d + 1)) (hinv : IsSubspaceInvariant (evenWeightSubspace n) F)
    (heval : ∀ x : F2Vec n, F.eval x = parityVec x) :
    (2 : ℝ) ^ ((d : ℝ) * ((n : ℝ) ^ (1 / (d : ℝ)) - 1)) ≤ (F.size : ℝ) := by
  have hL2 := isL2Pair_evenWeightSubspace_top hn
  have hnc : IsNonConstantOn (⊤ : Subspace (ZMod 2) (F2Vec n)) F := by
    refine ⟨0, Submodule.mem_top, Pi.single ⟨0, hn⟩ 1, Submodule.mem_top, ?_⟩
    rw [heval 0, heval (Pi.single ⟨0, hn⟩ 1)]
    simp [parityVec]
  have hlb := subspaceInv_ac0_formula_lb hd hL2.lt F hinv hnc
  rwa [minHammingSdiff_evenWeightSubspace_top hn] at hlb

/-- `AC0Formula` corollary of `Theorem 1.1` via `RosFormula.ofAC0Formula`: any depth-`(d + 1)`
uniform literal `AC0Formula n` whose translated `RosFormula` is `U`-invariant and non-constant on
`V ⊃ U` satisfies `2 ^ (d * (m^{1/d} - 1)) ≤ Φ.gateCount`. -/
theorem ac0Formula_subspaceInv_lb {n d : ℕ} (hd : 1 ≤ d)
    {U V : Subspace (ZMod 2) (F2Vec n)} (hUV : U < V)
    (Φ : AC0Formula n) (hunif : IsUniformLitFormula (d + 1) Φ)
    (hinv : IsSubspaceInvariant U (RosFormula.ofAC0Formula (d + 1) Φ))
    (hnc : IsNonConstantOn V (RosFormula.ofAC0Formula (d + 1) Φ)) :
    (2 : ℝ) ^ ((d : ℝ) *
      ((minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ) ^ (1 / (d : ℝ)) - 1)) ≤
      (Φ.gateCount : ℝ) := by
  have h1 := subspaceInv_ac0_formula_lb hd hUV (RosFormula.ofAC0Formula (d + 1) Φ) hinv hnc
  have h2 : ((RosFormula.ofAC0Formula (d + 1) Φ).size : ℝ) ≤ (Φ.gateCount : ℝ) := by
    exact_mod_cast RosFormula.ofAC0Formula_size_le Φ hunif
  exact h1.trans h2

/-! ## Section 4: Cycle-Space Formulas (`§5.1`) & Concrete Non-Bipartite Witnesses (`[Ros18-E3]`) -/

/-- Loopless indexed graph with `v` vertices and `n` edges (`endpoints` maps each edge `i` to
distinct `(u_i, w_i)`). -/
structure EdgeGraph (v n : ℕ) : Type where
  -- Endpoints `(u_i, w_i)` of edge `i : Fin n`.
  endpoints : Fin n → Fin v × Fin v
  -- Every edge is loopless (`u_i ≠ w_i`).
  loopless : ∀ i : Fin n, (endpoints i).1 ≠ (endpoints i).2

/-- Modulo-`2` vertex degree vector of an edge indicator `z : F2Vec n` in `G`. -/
def degMod2 {v n : ℕ} (G : EdgeGraph v n) (z : F2Vec n) : Fin v → ZMod 2 :=
  fun x => ∑ i : Fin n, if (G.endpoints i).1 = x ∨ (G.endpoints i).2 = x then z i else 0

private def degMod2Map {v n : ℕ} (G : EdgeGraph v n) : F2Vec n →ₗ[ZMod 2] (Fin v → ZMod 2) where
  toFun := degMod2 G
  map_add' z₁ z₂ := by
    ext x
    simp only [degMod2, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  map_smul' c z := by
    ext x
    simp only [degMod2, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp

/-- Cycle space `Z(G) = { z ∈ 𝔽₂^n : degMod2 G z = 0 }` of spanning Eulerian subgraphs. -/
def cycleSpace {v n : ℕ} (G : EdgeGraph v n) : Subspace (ZMod 2) (F2Vec n) :=
  LinearMap.ker (degMod2Map G)

/-- Membership criterion for `cycleSpace G`. -/
@[simp] theorem mem_cycleSpace {v n : ℕ} {G : EdgeGraph v n} {z : F2Vec n} :
    z ∈ cycleSpace G ↔ degMod2 G z = 0 := Iff.rfl

/-- Even-weight cycle space `Z₀(G) = Z(G) ∩ P` of `G`. -/
def evenCycleSpace {v n : ℕ} (G : EdgeGraph v n) : Subspace (ZMod 2) (F2Vec n) :=
  cycleSpace G ⊓ evenWeightSubspace n

/-- Cut incidence vector `cutVec G χ ∈ 𝔽₂^n` of a `2`-coloring `χ : Fin v → ZMod 2`. -/
def cutVec {v n : ℕ} (G : EdgeGraph v n) (χ : Fin v → ZMod 2) : F2Vec n :=
  fun i => χ (G.endpoints i).1 + χ (G.endpoints i).2

private def cutMap {v n : ℕ} (G : EdgeGraph v n) : (Fin v → ZMod 2) →ₗ[ZMod 2] F2Vec n where
  toFun := cutVec G
  map_add' χ₁ χ₂ := by
    ext i; simp only [cutVec, Pi.add_apply]; ring
  map_smul' c χ := by
    ext i; simp only [cutVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Cut space `cutSpace G ⊆ 𝔽₂^n` generated by all vertex bipartitions. -/
def cutSpace {v n : ℕ} (G : EdgeGraph v n) : Subspace (ZMod 2) (F2Vec n) :=
  LinearMap.range (cutMap G)

/-- Membership criterion for `cutSpace G`. -/
@[simp] theorem mem_cutSpace {v n : ℕ} {G : EdgeGraph v n} {y : F2Vec n} :
    y ∈ cutSpace G ↔ ∃ χ : Fin v → ZMod 2, cutVec G χ = y := Iff.rfl

/-- Fundamental cycle–cut adjointness: `⟨cutVec G χ, z⟩ = ∑ x, χ x * degMod2 G z x`. -/
theorem f2Dot_cutVec {v n : ℕ} (G : EdgeGraph v n) (χ : Fin v → ZMod 2) (z : F2Vec n) :
    f2Dot (cutVec G χ) z = ∑ x : Fin v, χ x * degMod2 G z x := by
  unfold f2Dot cutVec degMod2
  have h1 : (∑ i : Fin n, (χ (G.endpoints i).1 + χ (G.endpoints i).2) * z i) =
      ∑ i : Fin n, ∑ x : Fin v,
        χ x * (if (G.endpoints i).1 = x ∨ (G.endpoints i).2 = x then z i else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : (∑ x : Fin v,
        χ x * (if (G.endpoints i).1 = x ∨ (G.endpoints i).2 = x then z i else 0)) =
        (∑ x : Fin v, if (G.endpoints i).1 = x then χ x * z i else 0) +
        (∑ x : Fin v, if (G.endpoints i).2 = x then χ x * z i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hne := G.loopless i
      by_cases hx1 : (G.endpoints i).1 = x <;> by_cases hx2 : (G.endpoints i).2 = x
      · exact absurd (hx1.trans hx2.symm) hne
      · simp [hx1, hx2]
      · simp [hx1, hx2]
      · simp [hx1, hx2]
    rw [hsplit]
    simp [Finset.sum_ite_eq, add_mul]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]

/-- Exact orthogonal duality between cycle space and cut space: `Z(G)^⊥ = cutSpace G`. -/
theorem perpSubspace_cycleSpace_eq_cutSpace {v n : ℕ} (G : EdgeGraph v n) :
    perpSubspace (cycleSpace G) = cutSpace G := by
  have hperp_cut : perpSubspace (cutSpace G) = cycleSpace G := by
    ext z
    rw [mem_perpSubspace, mem_cycleSpace]
    constructor
    · intro h
      ext x
      have hx := h (cutVec G (Pi.single x 1)) ⟨Pi.single x 1, rfl⟩
      rw [f2Dot_comm, f2Dot_cutVec] at hx
      simpa [Pi.single_apply] using hx
    · rintro hz y ⟨χ, rfl⟩
      change f2Dot z (cutVec G χ) = 0
      rw [f2Dot_comm, f2Dot_cutVec, hz]
      simp
  rw [← hperp_cut, perpSubspace_perpSubspace]

/-- Number of edges crossed by bipartition `χ : Fin v → ZMod 2`. -/
def cutSize {v n : ℕ} (G : EdgeGraph v n) (χ : Fin v → ZMod 2) : ℕ :=
  hammingWeight (cutVec G χ)

/-- Maximum cut size `maxCut G` over all vertex `2`-colorings of `G`. -/
def maxCut {v n : ℕ} (G : EdgeGraph v n) : ℕ :=
  (Finset.univ.image (cutSize G)).max' (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- Upper bound property: `cutSize G χ ≤ maxCut G` for every coloring `χ`. -/
theorem cutSize_le_maxCut {v n : ℕ} (G : EdgeGraph v n) (χ : Fin v → ZMod 2) :
    cutSize G χ ≤ maxCut G :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ χ))

/-- Achievability property: there exists a coloring `χ` with `cutSize G χ = maxCut G`. -/
theorem exists_cutSize_eq_maxCut {v n : ℕ} (G : EdgeGraph v n) :
    ∃ χ : Fin v → ZMod 2, cutSize G χ = maxCut G := by
  have hmem := Finset.max'_mem (Finset.univ.image (cutSize G))
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
  exact Finset.mem_image.mp hmem |> fun ⟨χ, _, h⟩ => ⟨χ, h⟩

/-- `G` is bipartite iff some `2`-coloring cuts every edge (`cutVec G χ = 1^n`). -/
def IsBipartite {v n : ℕ} (G : EdgeGraph v n) : Prop :=
  ∃ χ : Fin v → ZMod 2, cutVec G χ = allOnes n

/-- `G` is non-bipartite iff `IsBipartite G` fails (equivalently `1^n ∉ cutSpace G`). -/
def NonBipartite {v n : ℕ} (G : EdgeGraph v n) : Prop :=
  ¬ IsBipartite G

/-- If `G` is non-bipartite, then `(evenCycleSpace G, cycleSpace G) ∈ L2`. -/
theorem isL2Pair_evenCycleSpace_cycleSpace {v n : ℕ} {G : EdgeGraph v n}
    (hnb : NonBipartite G) : IsL2Pair (evenCycleSpace G) (cycleSpace G) := by
  have hall_nmem : allOnes n ∉ perpSubspace (cycleSpace G) := by
    rw [perpSubspace_cycleSpace_eq_cutSpace]
    exact hnb
  rw [mem_perpSubspace] at hall_nmem
  push Not at hall_nmem
  obtain ⟨z₀, hz₀Z, hz₀_dot⟩ := hall_nmem
  have hz₀_notP : z₀ ∉ evenWeightSubspace n := by
    intro hz₀P
    exact hz₀_dot (by simpa [f2Dot, allOnes] using hz₀P)
  have hsup : evenCycleSpace G ⊔ Submodule.span (ZMod 2) {z₀} = cycleSpace G := by
    refine le_antisymm (sup_le inf_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz₀Z))) ?_
    intro z hzZ
    by_cases hzP : z ∈ evenWeightSubspace n
    · exact Submodule.mem_sup_left ⟨hzZ, hzP⟩
    · have hz_sum1 : ∑ i : Fin n, z i = 1 :=
        (zmod2_cases (∑ i : Fin n, z i)).resolve_left hzP
      have hz₀_sum1 : ∑ i : Fin n, z₀ i = 1 :=
        (zmod2_cases (∑ i : Fin n, z₀ i)).resolve_left hz₀_notP
      have hdiffP : z + z₀ ∈ evenWeightSubspace n := by
        simp [mem_evenWeightSubspace, Finset.sum_add_distrib, hz_sum1, hz₀_sum1]; decide
      have hdecomp : z = (z + z₀) + z₀ := by rw [add_assoc, f2Vec_add_self, add_zero]
      rw [hdecomp]
      exact Submodule.add_mem_sup ⟨(cycleSpace G).add_mem hzZ hz₀Z, hdiffP⟩
        (Submodule.subset_span (Set.mem_singleton z₀))
  have hinf : evenCycleSpace G ⊓ Submodule.span (ZMod 2) {z₀} = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxE, hxS⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hxS
    obtain ⟨c, rfl⟩ := hxS
    rcases zmod2_cases c with rfl | rfl
    · simp
    · exact absurd hxE.2 (by simpa using hz₀_notP)
  have hz₀_ne : z₀ ≠ 0 := fun h0 => hz₀_notP (h0 ▸ Submodule.zero_mem _)
  refine ⟨inf_le_left, ?_⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (evenCycleSpace G)
    (Submodule.span (ZMod 2) {z₀})
  rw [hsup, hinf, finrank_bot, finrank_span_singleton hz₀_ne, add_zero] at hdim
  exact hdim

/-- Exact §5.1 minimum-weight identity for any non-bipartite graph `G`:
`min { |x| : x ∈ Z₀(G)^⊥ \ Z(G)^⊥ } = n - maxCut G`. -/
theorem minHammingSdiff_cycleSpace_eq_sub_maxCut {v n : ℕ} {G : EdgeGraph v n}
    (hnb : NonBipartite G) :
    minHammingSdiff (perpSubspace (evenCycleSpace G)) (perpSubspace (cycleSpace G)) =
      n - maxCut G := by
  have hall_comp : ∀ χ : Fin v → ZMod 2,
      hammingWeight (allOnes n + cutVec G χ) = n - cutSize G χ := by
    intro χ
    unfold hammingWeight cutSize
    have h1 : ∀ i : Fin n,
        (if (allOnes n + cutVec G χ) i ≠ 0 then 1 else 0) +
          (if cutVec G χ i ≠ 0 then 1 else 0) = 1 := fun i => by
      simp only [Pi.add_apply, allOnes]
      rcases zmod2_cases (cutVec G χ i) with h | h <;> simp [h]
      decide
    have hcount : (∑ i : Fin n, if (allOnes n + cutVec G χ) i ≠ 0 then 1 else 0) +
        (∑ i : Fin n, if cutVec G χ i ≠ 0 then 1 else 0) = n := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => h1 i]
      simp
    have hle := hammingWeight_le (cutVec G χ)
    unfold hammingWeight at hle ⊢
    simp only [Finset.card_filter] at hle ⊢
    omega
  have hperp_Z₀ : perpSubspace (evenCycleSpace G) =
      cutSpace G ⊔ Submodule.span (ZMod 2) {allOnes n} := by
    rw [evenCycleSpace, perpSubspace_inf, perpSubspace_cycleSpace_eq_cutSpace,
      perpSubspace_evenWeightSubspace]
  have hsdiff_iff : ∀ x : F2Vec n,
      (x ∈ perpSubspace (evenCycleSpace G) ∧ x ∉ perpSubspace (cycleSpace G)) ↔
        ∃ χ : Fin v → ZMod 2, x = allOnes n + cutVec G χ := by
    intro x
    rw [hperp_Z₀, perpSubspace_cycleSpace_eq_cutSpace]
    constructor
    · rintro ⟨hx_sup, hx_not⟩
      rw [Submodule.mem_sup] at hx_sup
      obtain ⟨y, hy, z, hz, rfl⟩ := hx_sup
      rw [Submodule.mem_span_singleton] at hz
      obtain ⟨c, rfl⟩ := hz
      rcases zmod2_cases c with rfl | rfl
      · exact absurd (by simpa using hy) hx_not
      · obtain ⟨χ, rfl⟩ := hy
        refine ⟨χ, ?_⟩
        simp only [one_smul]
        change (cutMap G) χ + allOnes n = allOnes n + cutVec G χ
        rw [add_comm]; rfl
    · rintro ⟨χ, rfl⟩
      refine ⟨?_, ?_⟩
      · have hcomm : allOnes n + cutVec G χ = cutVec G χ + allOnes n := add_comm _ _
        rw [hcomm]
        exact Submodule.add_mem_sup ⟨χ, rfl⟩
          (Submodule.subset_span (Set.mem_singleton (allOnes n)))
      · intro hcut
        obtain ⟨χ', hχ'⟩ := hcut
        apply hnb
        refine ⟨χ' - χ, ?_⟩
        ext i
        have hi := congrFun hχ' i
        change cutVec G χ' i = (allOnes n + cutVec G χ) i at hi
        simp only [cutVec, Pi.sub_apply, Pi.add_apply, allOnes] at hi ⊢
        calc (χ' (G.endpoints i).1 - χ (G.endpoints i).1) +
              (χ' (G.endpoints i).2 - χ (G.endpoints i).2)
            = (χ' (G.endpoints i).1 + χ (G.endpoints i).1) +
              (χ' (G.endpoints i).2 + χ (G.endpoints i).2) := by rw [f2_sub, f2_sub]
          _ = (χ' (G.endpoints i).1 + χ' (G.endpoints i).2) +
              (χ (G.endpoints i).1 + χ (G.endpoints i).2) := by ring
          _ = 1 + (χ (G.endpoints i).1 + χ (G.endpoints i).2) +
              (χ (G.endpoints i).1 + χ (G.endpoints i).2) := by rw [← hi]
          _ = 1 := by rw [add_assoc, f2_add_self, add_zero]
  have hL2 := isL2Pair_evenCycleSpace_cycleSpace hnb
  obtain ⟨x_min, hx_mem, hx_not, hwx⟩ := exists_minHammingSdiff_witness
    (sdiffFinset_nonempty_of_lt (perpSubspace_lt_iff.mpr hL2.lt))
  obtain ⟨χ_min, rfl⟩ := (hsdiff_iff x_min).mp ⟨hx_mem, hx_not⟩
  obtain ⟨χ_max, hχ_max⟩ := exists_cutSize_eq_maxCut G
  have h_le : minHammingSdiff (perpSubspace (evenCycleSpace G)) (perpSubspace (cycleSpace G)) ≤
      n - maxCut G := by
    have hmem := (hsdiff_iff (allOnes n + cutVec G χ_max)).mpr ⟨χ_max, rfl⟩
    calc minHammingSdiff (perpSubspace (evenCycleSpace G)) (perpSubspace (cycleSpace G))
        ≤ hammingWeight (allOnes n + cutVec G χ_max) := minHammingSdiff_le hmem.1 hmem.2
      _ = n - cutSize G χ_max := hall_comp χ_max
      _ = n - maxCut G := by rw [hχ_max]
  have h_ge : n - maxCut G ≤
      minHammingSdiff (perpSubspace (evenCycleSpace G)) (perpSubspace (cycleSpace G)) := by
    rw [← hwx, hall_comp χ_min]
    exact Nat.sub_le_sub_left (cutSize_le_maxCut G χ_min) n
  omega

/-- **Rossman §5.1 Cycle-Space Formula Lower Bound (`cycleSpace_ac0_formula_lb`):**
For any non-bipartite loopless graph `G` with `n` edges and `d ≥ 1`, every `Z₀(G)`-invariant
depth-`(d + 1)` formula non-constant on `Z(G)` has
`size F ≥ 2 ^ (d * ((n - maxCut G)^{1/d} - 1))`. -/
theorem cycleSpace_ac0_formula_lb {v n d : ℕ} (hd : 1 ≤ d) {G : EdgeGraph v n}
    (hnb : NonBipartite G) (F : RosFormula n (d + 1))
    (hinv : IsSubspaceInvariant (evenCycleSpace G) F) (hnc : IsNonConstantOn (cycleSpace G) F) :
    (2 : ℝ) ^ ((d : ℝ) * (((n - maxCut G : ℕ) : ℝ) ^ (1 / (d : ℝ)) - 1)) ≤ (F.size : ℝ) := by
  have hL2 := isL2Pair_evenCycleSpace_cycleSpace hnb
  have hlb := subspaceInv_ac0_formula_lb hd hL2.lt F hinv hnc
  rwa [minHammingSdiff_cycleSpace_eq_sub_maxCut hnb] at hlb

/-- Complete graph `K_3` as an `EdgeGraph 3 3`. -/
def k3Graph : EdgeGraph 3 3 :=
  ⟨![(0, 1), (1, 2), (0, 2)], fun i => by fin_cases i <;> decide⟩

/-- Complete graph `K_4` as an `EdgeGraph 4 6`. -/
def k4Graph : EdgeGraph 4 6 :=
  ⟨![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], fun i => by fin_cases i <;> decide⟩

/-- `5`-cycle `C_5` as an `EdgeGraph 5 5`. -/
def c5Graph : EdgeGraph 5 5 :=
  ⟨![(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], fun i => by fin_cases i <;> decide⟩

/-- Complete graph `K_5` as an `EdgeGraph 5 10`. -/
def k5Graph : EdgeGraph 5 10 :=
  ⟨![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)],
   fun i => by fin_cases i <;> decide⟩

private theorem maxCut_eq_of_le {v n : ℕ} (G : EdgeGraph v n) (B : ℕ)
    (h_le : ∀ χ : Fin v → ZMod 2, cutSize G χ ≤ B)
    (χ₀ : Fin v → ZMod 2) (h_ex : cutSize G χ₀ = B) : maxCut G = B := by
  apply le_antisymm
  · rw [maxCut, Finset.max'_le_iff]; intro c hc
    obtain ⟨χ, _, rfl⟩ := Finset.mem_image.mp hc; exact h_le χ
  · exact h_ex ▸ cutSize_le_maxCut G χ₀

/-- Kernel-checked `decide` witnesses for `[Ros18-E3]` (`§5.1`) on `K₃`, `K₄`, `C₅`, and `K₅`,
certifying non-bipartiteness, exact `maxCut`, and `n - maxCut` (`1, 2, 1, 4`). -/
theorem cycleSpace_small_graph_witnesses :
    (NonBipartite k3Graph ∧ maxCut k3Graph = 2 ∧ 3 - maxCut k3Graph = 1) ∧
    (NonBipartite k4Graph ∧ maxCut k4Graph = 4 ∧ 6 - maxCut k4Graph = 2) ∧
    (NonBipartite c5Graph ∧ maxCut c5Graph = 4 ∧ 5 - maxCut c5Graph = 1) ∧
    (NonBipartite k5Graph ∧ maxCut k5Graph = 6 ∧ 10 - maxCut k5Graph = 4) := by
  have hk3_nb : NonBipartite k3Graph := by
    rintro ⟨χ, hχ⟩
    have h0 : χ 0 + χ 1 = 1 := congrFun hχ 0
    have h1 : χ 1 + χ 2 = 1 := congrFun hχ 1
    have h2 : χ 0 + χ 2 = 1 := congrFun hχ 2
    have hsum : (χ 0 + χ 1) + (χ 1 + χ 2) + (χ 0 + χ 2) = 1 + 1 + 1 := by rw [h0, h1, h2]
    have hzero : (χ 0 + χ 1) + (χ 1 + χ 2) + (χ 0 + χ 2) = 0 := by
      calc (χ 0 + χ 1) + (χ 1 + χ 2) + (χ 0 + χ 2)
          = (χ 0 + χ 0) + (χ 1 + χ 1) + (χ 2 + χ 2) := by ring
        _ = 0 := by simp only [f2_add_self, add_zero]
    rw [hzero] at hsum; exact absurd hsum (by decide)
  have hk3_max : maxCut k3Graph = 2 := maxCut_eq_of_le k3Graph 2 (fun c => by
    simp only [cutSize, hammingWeight, Fin.isValue, cutVec, k3Graph]
    revert c; decide) ![0, 1, 0] rfl
  have hk4_nb : NonBipartite k4Graph := fun ⟨χ, hχ⟩ => hk3_nb ⟨![χ 0, χ 1, χ 2], funext fun i => by
    fin_cases i <;> [exact congrFun hχ 0; exact congrFun hχ 3; exact congrFun hχ 1]⟩
  have hk4_max : maxCut k4Graph = 4 := maxCut_eq_of_le k4Graph 4 (fun c => by
    simp only [cutSize, hammingWeight, Fin.isValue, cutVec, k4Graph]
    revert c; decide) ![0, 0, 1, 1] rfl
  have hc5_nb : NonBipartite c5Graph := by
    rintro ⟨χ, hχ⟩
    have h0 : χ 0 + χ 1 = 1 := congrFun hχ 0; have h1 : χ 1 + χ 2 = 1 := congrFun hχ 1
    have h2 : χ 2 + χ 3 = 1 := congrFun hχ 2; have h3 : χ 3 + χ 4 = 1 := congrFun hχ 3
    have h4 : χ 0 + χ 4 = 1 := congrFun hχ 4
    have hsum : (χ 0 + χ 1) + (χ 1 + χ 2) + (χ 2 + χ 3) + (χ 3 + χ 4) + (χ 0 + χ 4) =
        1 + 1 + 1 + 1 + 1 := by rw [h0, h1, h2, h3, h4]
    have hzero : (χ 0 + χ 1) + (χ 1 + χ 2) + (χ 2 + χ 3) + (χ 3 + χ 4) + (χ 0 + χ 4) = 0 := by
      calc (χ 0 + χ 1) + (χ 1 + χ 2) + (χ 2 + χ 3) + (χ 3 + χ 4) + (χ 0 + χ 4)
          = (χ 0 + χ 0) + (χ 1 + χ 1) + (χ 2 + χ 2) + (χ 3 + χ 3) + (χ 4 + χ 4) := by ring
        _ = 0 := by simp only [f2_add_self, add_zero]
    rw [hzero] at hsum; exact absurd hsum (by decide)
  have hc5_max : maxCut c5Graph = 4 := maxCut_eq_of_le c5Graph 4 (fun c => by
    simp only [cutSize, hammingWeight, Fin.isValue, cutVec, c5Graph]
    revert c; decide) ![0, 1, 0, 1, 1] rfl
  have hk5_nb : NonBipartite k5Graph := fun ⟨χ, hχ⟩ => hk3_nb ⟨![χ 0, χ 1, χ 2], funext fun i => by
    fin_cases i <;> [exact congrFun hχ 0; exact congrFun hχ 4; exact congrFun hχ 1]⟩
  have hk5_max : maxCut k5Graph = 6 := maxCut_eq_of_le k5Graph 6 (fun c => by
    simp only [cutSize, hammingWeight, Fin.isValue, cutVec, k5Graph]
    revert c; decide) ![0, 0, 0, 1, 1] rfl
  exact ⟨⟨hk3_nb, hk3_max, by omega⟩, ⟨hk4_nb, hk4_max, by omega⟩,
    ⟨hc5_nb, hc5_max, by omega⟩, ⟨hk5_nb, hk5_max, by omega⟩⟩

/-- Explicit non-trivial depth-3 formula lower bounds on `K_4` (`m = 2`) and `K_5` (`m = 4`)
from `cycleSpace_ac0_formula_lb` and `cycleSpace_small_graph_witnesses`. -/
theorem cycleSpace_k4_k5_explicit_bounds :
    (∀ F : RosFormula 6 3, IsSubspaceInvariant (evenCycleSpace k4Graph) F →
      IsNonConstantOn (cycleSpace k4Graph) F →
      (2 : ℝ) ^ ((2 : ℝ) * ((2 : ℝ) ^ (1 / (2 : ℝ)) - 1)) ≤ (F.size : ℝ)) ∧
    (∀ F : RosFormula 10 3, IsSubspaceInvariant (evenCycleSpace k5Graph) F →
      IsNonConstantOn (cycleSpace k5Graph) F →
      (4 : ℝ) ≤ (F.size : ℝ)) := by
  have hw := cycleSpace_small_graph_witnesses
  refine ⟨fun F hinv hnc => ?_, fun F hinv hnc => ?_⟩
  · have hlb := cycleSpace_ac0_formula_lb (by omega : 1 ≤ 2) hw.2.1.1 F hinv hnc
    rw [hw.2.1.2.2] at hlb
    simpa using hlb
  · have hlb := cycleSpace_ac0_formula_lb (by omega : 1 ≤ 2) hw.2.2.2.1 F hinv hnc
    rw [hw.2.2.2.2.2] at hlb
    have hroot : ((4 : ℕ) : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = 2 := by
      have h4eq : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4eq, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h4 : (2 : ℝ) ^ (((2 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) - 1)) = 4 := by
      rw [hroot]; norm_num
    exact h4 ▸ hlb

/-! ## Section 5: `d`-Round Linear-Query Lower Bounds for `V \ U` Search (`§5.2`) -/

/-- Deterministic `d`-round adaptive linear-query algorithm over `𝔽₂^n` returning a coordinate
index `i : Fin n`. -/
inductive LinearQueryAlg (n : ℕ) : ℕ → Type
  | output : Fin n → LinearQueryAlg n 0
  | round {d : ℕ} (qs : List (F2Vec n))
      (next : (Fin qs.length → Bool) → LinearQueryAlg n d) : LinearQueryAlg n (d + 1)

/-- Output coordinate computed by `A` on input `x : F2Vec n`. -/
def LinearQueryAlg.eval {n : ℕ} : ∀ {d : ℕ}, LinearQueryAlg n d → F2Vec n → Fin n
  | 0, .output i, _ => i
  | _ + 1, .round qs next, x =>
      (next (fun k => decide (f2Dot (qs.get k) x = 1))).eval x

/-- Total number of linear queries issued by `A` on input `x : F2Vec n`. -/
def LinearQueryAlg.queriesOn {n : ℕ} : ∀ {d : ℕ}, LinearQueryAlg n d → F2Vec n → ℕ
  | 0, .output _, _ => 0
  | _ + 1, .round qs next, x =>
      qs.length + (next (fun k => decide (f2Dot (qs.get k) x = 1))).queriesOn x

/-- Correctness condition for the `V \ U` search problem: for every hidden `w ∈ V \ U`, `A`
returns a coordinate `i` where `w i = 1`. -/
def SolvesSubspaceDiffSearch {n d : ℕ} (U V : Subspace (ZMod 2) (F2Vec n))
    (A : LinearQueryAlg n d) : Prop :=
  ∀ w : F2Vec n, w ∈ V → w ∉ U → w (A.eval w) = 1

open Classical in
private theorem codim_inf_perp_span_le {n : ℕ} (U : Subspace (ZMod 2) (F2Vec n))
    (qs : List (F2Vec n)) :
    let K := perpSubspace (Submodule.span (ZMod 2) (Set.range qs.get))
    Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) ↥(U ⊓ K) ≤ qs.length := by
  intro K
  let φ : U →ₗ[ZMod 2] (Fin qs.length → ZMod 2) :=
    { toFun := fun u k => f2Dot (qs.get k) u.1
      map_add' := fun u v => by ext k; exact f2Dot_add_right _ _ _
      map_smul' := fun c u => by
        ext k; change f2Dot (qs.get k) (c • u.1) = c * f2Dot (qs.get k) u.1
        exact f2Dot_smul_right _ _ _ }
  have hker_eq : (LinearMap.ker φ).map U.subtype = U ⊓ K := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists,
      Submodule.mem_inf, K, mem_perpSubspace]
    constructor
    · rintro ⟨w, hwU, hφ, rfl⟩
      refine ⟨hwU, fun y hy => ?_⟩
      induction hy using Submodule.span_induction with
      | mem z hz =>
          obtain ⟨k, rfl⟩ := hz
          rw [f2Dot_comm]
          exact congrFun hφ k
      | zero => simp [f2Dot]
      | add a b _ _ ha hb => rw [f2Dot_add_right, ha, hb, add_zero]
      | smul c a _ ha => rw [f2Dot_smul_right, ha, mul_zero]
    · rintro ⟨hxU, hxK⟩
      refine ⟨x, hxU, funext fun k => ?_, rfl⟩
      change f2Dot (qs.get k) x = 0
      rw [f2Dot_comm]
      exact hxK (qs.get k) (Submodule.subset_span ⟨k, rfl⟩)
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker φ) =
      Module.finrank (ZMod 2) ↥(U ⊓ K) := by
    rw [← hker_eq]
    exact LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective U.subtype Subtype.val_injective (LinearMap.ker φ))
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hrng : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ qs.length := by
    calc Module.finrank (ZMod 2) (LinearMap.range φ)
        ≤ Module.finrank (ZMod 2) (Fin qs.length → ZMod 2) := Submodule.finrank_le _
      _ = qs.length := by rw [Module.finrank_pi, Fintype.card_fin]
  omega

open Classical in
private theorem linearQuery_l2_lb {n : ℕ} :
    ∀ d' : ℕ, ∀ (U V : Subspace (ZMod 2) (F2Vec n)), IsL2Pair U V →
      ∀ A : LinearQueryAlg n (d' + 1), SolvesSubspaceDiffSearch U V A →
        ∃ w ∈ V, w ∉ U ∧
          ((d' + 1 : ℕ) : ℝ) *
            ((minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ) ^
              (1 / ((d' + 1 : ℕ) : ℝ)) - 1) ≤ (A.queriesOn w : ℝ) := by
  intro d'
  induction d' with
  | zero =>
      intro U V hL2 A hsol
      cases A with
      | round qs next =>
          let K := perpSubspace (Submodule.span (ZMod 2) (Set.range qs.get))
          let S := U ⊓ K
          have hSU : S ≤ U := inf_le_left
          have hcodim : Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) S ≤ qs.length :=
            codim_inf_perp_span_le U qs
          obtain ⟨T, hL4, hTV, hm_div⟩ := exists_l4Quad_extend_left_real hL2 hSU
          have hST : IsL2Pair S T := hL4.left
          obtain ⟨w₀, hw₀T, hw₀S⟩ := exists_mem_sdiff_of_lt hST.lt
          have hw₀U : w₀ ∉ U := fun hm => hw₀S (hL4.2.2.1 ▸ Submodule.mem_inf.mpr ⟨hw₀T, hm⟩)
          have hw₀V : w₀ ∈ V := hTV hw₀T
          let ans : Fin qs.length → Bool := fun k => decide (f2Dot (qs.get k) w₀ = 1)
          cases hnext : next ans with
          | output i =>
              have hwi_eq : ∀ s ∈ S, s i = 0 := by
                intro s hsS
                have hswT : s + w₀ ∈ T := T.add_mem (hST.1 hsS) hw₀T
                have hswS : s + w₀ ∉ S := fun hm => hw₀S (toggle_flip s w₀ ▸ S.add_mem hsS hm)
                have hswU : s + w₀ ∉ U := fun hm =>
                  hswS (hL4.2.2.1 ▸ Submodule.mem_inf.mpr ⟨hswT, hm⟩)
                have hswV : s + w₀ ∈ V := hTV hswT
                have hans_eq : (fun k => decide (f2Dot (qs.get k) (s + w₀) = 1)) = ans := by
                  ext k
                  have hks : f2Dot (qs.get k) s = 0 := by
                    rw [f2Dot_comm]
                    exact hsS.2 (qs.get k) (Submodule.subset_span ⟨k, rfl⟩)
                  rw [f2Dot_add_right, hks, zero_add]
                have heval_sw : (LinearQueryAlg.round qs next).eval (s + w₀) = i := by
                  change (next _).eval (s + w₀) = i; rw [hans_eq, hnext]; rfl
                have heval_w₀ : (LinearQueryAlg.round qs next).eval w₀ = i := by
                  change (next ans).eval w₀ = i; rw [hnext]; rfl
                have h1 := hsol (s + w₀) hswV hswU
                have h0 := hsol w₀ hw₀V hw₀U
                rw [heval_sw, Pi.add_apply] at h1
                rw [heval_w₀] at h0
                rw [h0] at h1
                exact add_right_cancel (h1.trans (zero_add (1 : ZMod 2)).symm)
              have hwi : w₀ i = 1 := by
                have h0 := hsol w₀ hw₀V hw₀U
                have heval_w₀ : (LinearQueryAlg.round qs next).eval w₀ = i := by
                  change (next ans).eval w₀ = i; rw [hnext]; rfl
                rwa [heval_w₀] at h0
              have heiS : (Pi.single i (1 : ZMod 2) : F2Vec n) ∈ perpSubspace S := by
                rw [mem_perpSubspace]; intro s hs; rw [f2Dot_single_left]; exact hwi_eq s hs
              have heiT : (Pi.single i (1 : ZMod 2) : F2Vec n) ∉ perpSubspace T := by
                rw [mem_perpSubspace]; intro hT
                have h1 := hT w₀ hw₀T; rw [f2Dot_single_left, hwi] at h1; exact absurd h1 (by decide)
              have hm'_le : minHammingSdiff (perpSubspace S) (perpSubspace T) ≤ 1 :=
                (minHammingSdiff_le heiS heiT).trans_eq (hammingWeight_single i)
              have ha_nat : minHammingSdiff (perpSubspace U) (perpSubspace V) ≤ qs.length + 1 := by
                have hm'_r : (minHammingSdiff (perpSubspace S) (perpSubspace T) : ℝ) ≤ 1 := by
                  exact_mod_cast hm'_le
                have hm_le_a : (minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ) ≤
                    ((Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) S + 1 : ℕ) : ℝ) := by
                  have hdiv := hm_div.trans hm'_r; rw [div_le_one (by positivity)] at hdiv; exact hdiv
                have hm_nat : minHammingSdiff (perpSubspace U) (perpSubspace V) ≤
                    Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) S + 1 := by exact_mod_cast hm_le_a
                omega
              refine ⟨w₀, hw₀V, hw₀U, ?_⟩
              have hq : (LinearQueryAlg.round qs next).queriesOn w₀ = qs.length := by
                change qs.length + (next ans).queriesOn w₀ = qs.length; rw [hnext]; rfl
              rw [hq]
              simp only [Nat.cast_one, zero_add, div_one, Real.rpow_one, one_mul]
              have hr : (minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ) ≤
                  (qs.length : ℝ) + 1 := by exact_mod_cast ha_nat
              linarith
  | succ d' ih =>
      intro U V hL2 A hsol
      cases A with
      | round qs next =>
          let K := perpSubspace (Submodule.span (ZMod 2) (Set.range qs.get))
          let S := U ⊓ K
          have hSU : S ≤ U := inf_le_left
          have hcodim : Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) S ≤ qs.length :=
            codim_inf_perp_span_le U qs
          obtain ⟨T, hL4, hTV, hm_div⟩ := exists_l4Quad_extend_left_real hL2 hSU
          have hST : IsL2Pair S T := hL4.left
          obtain ⟨w₀, hw₀T, hw₀S⟩ := exists_mem_sdiff_of_lt hST.lt
          let ans : Fin qs.length → Bool := fun k => decide (f2Dot (qs.get k) w₀ = 1)
          let A' := next ans
          have hans_T : ∀ t ∈ T, t ∉ S → (fun k => decide (f2Dot (qs.get k) t = 1)) = ans := by
            intro t htT htS; ext k
            have hts : t + w₀ ∈ S := hST.add_mem_of_notMem htT htS hw₀T hw₀S
            have hks : f2Dot (qs.get k) (t + w₀) = 0 := by
              rw [f2Dot_comm]; exact hts.2 (qs.get k) (Submodule.subset_span ⟨k, rfl⟩)
            rw [f2Dot_add_right] at hks
            have hkt : f2Dot (qs.get k) t = f2Dot (qs.get k) w₀ := by
              calc f2Dot (qs.get k) t = (f2Dot (qs.get k) t + f2Dot (qs.get k) w₀) +
                    f2Dot (qs.get k) w₀ := by rw [add_assoc, f2_add_self, add_zero]
                _ = f2Dot (qs.get k) w₀ := by rw [hks, zero_add]
            rw [hkt]
          have hsol' : SolvesSubspaceDiffSearch S T A' := fun t htT htS => by
            have htU : t ∉ U := fun hm => htS (hL4.2.2.1 ▸ Submodule.mem_inf.mpr ⟨htT, hm⟩)
            have heval_eq : (LinearQueryAlg.round qs next).eval t = A'.eval t := by
              change (next _).eval t = (next ans).eval t; rw [hans_T t htT htS]
            have heval := hsol t (hTV htT) htU
            rwa [heval_eq] at heval
          obtain ⟨w, hwT, hwS, hih⟩ := ih S T hST A' hsol'
          have hwU : w ∉ U := fun hm => hwS (hL4.2.2.1 ▸ Submodule.mem_inf.mpr ⟨hwT, hm⟩)
          refine ⟨w, hTV hwT, hwU, ?_⟩
          have hq : (LinearQueryAlg.round qs next).queriesOn w = qs.length + A'.queriesOn w := by
            change qs.length + (next _).queriesOn w = qs.length + A'.queriesOn w; rw [hans_T w hwT hwS]
          rw [hq, Nat.cast_add qs.length]
          let a_nat := Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) S + 1
          let a : ℝ := (a_nat : ℝ)
          let m : ℝ := (minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ)
          let m' : ℝ := (minHammingSdiff (perpSubspace S) (perpSubspace T) : ℝ)
          have ha_pos : 0 < a := by dsimp [a, a_nat]; positivity
          have hm_pos : 0 < m := by
            dsimp [m]; exact_mod_cast minHammingSdiff_pos_of_lt (perpSubspace_lt_iff.mpr hL2.lt)
          have ha_le_q : a - 1 ≤ (qs.length : ℝ) := by
            have h1 : ((Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) S : ℕ) : ℝ) ≤
                (qs.length : ℝ) := by exact_mod_cast hcodim
            have ha_eq : a - 1 = ((Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) S : ℕ) : ℝ) := by
              dsimp [a, a_nat]; push_cast; ring
            linarith
          have hrpow : (m / a) ^ (1 / ((d' + 1 : ℕ) : ℝ)) ≤ m' ^ (1 / ((d' + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hm_div (by positivity)
          have hih' : ((d' + 1 : ℕ) : ℝ) * ((m / a) ^ (1 / ((d' + 1 : ℕ) : ℝ)) - 1) ≤
              (A'.queriesOn w : ℝ) :=
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hih
          have h_amgm := eq43_repaired_am_gm (by omega : 2 ≤ d' + 2) hm_pos ha_pos
          have h_eq_d : ((d' + 2 : ℕ) : ℝ) - 1 = ((d' + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [h_eq_d] at h_amgm
          change ((d' + 2 : ℕ) : ℝ) * (m ^ (1 / ((d' + 2 : ℕ) : ℝ)) - 1) ≤
            (qs.length : ℝ) + (A'.queriesOn w : ℝ)
          have hmul : ((d' + 2 : ℕ) : ℝ) * (m ^ (1 / ((d' + 2 : ℕ) : ℝ)) - 1) =
              ((d' + 2 : ℕ) : ℝ) * m ^ (1 / ((d' + 2 : ℕ) : ℝ)) - ((d' + 2 : ℕ) : ℝ) := by ring
          have hmul2 : ((d' + 1 : ℕ) : ℝ) * ((m / a) ^ (1 / ((d' + 1 : ℕ) : ℝ)) - 1) =
              ((d' + 1 : ℕ) : ℝ) * (m / a) ^ (1 / ((d' + 1 : ℕ) : ℝ)) - ((d' + 1 : ℕ) : ℝ) := by ring
          have h_eq_d2 : ((d' + 2 : ℕ) : ℝ) = ((d' + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          linarith

/-- **Rossman §5.2 `d`-Round Linear-Query Lower Bound (`linearQuery_subspace_search_lb`):**
Any deterministic `d`-round linear-query algorithm solving the `V \ U` nonzero-coordinate
search problem (`U < V`) requires at least `d * (m^{1/d} - 1)` queries on some input `w ∈ V \ U`,
where `m = min { |x| : x ∈ U^⊥ \ V^⊥ }`. -/
theorem linearQuery_subspace_search_lb {n d : ℕ} {U V : Subspace (ZMod 2) (F2Vec n)}
    (hUV : U < V) (A : LinearQueryAlg n d) (hsol : SolvesSubspaceDiffSearch U V A) :
    ∃ w ∈ V, w ∉ U ∧
      (d : ℝ) * ((minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ) ^ (1 / (d : ℝ)) - 1) ≤
        (A.queriesOn w : ℝ) := by
  cases d with
  | zero =>
      obtain ⟨w, hwV, hwU⟩ := exists_mem_sdiff_of_lt hUV
      exact ⟨w, hwV, hwU, by simp⟩
  | succ d' =>
      obtain ⟨w₀, hw₀V, hw₀U⟩ := exists_mem_sdiff_of_lt hUV
      obtain ⟨hUW_l2, hWV⟩ := isL2Pair_sup_singleton hUV.le hw₀V hw₀U
      have hsol_W : SolvesSubspaceDiffSearch U (U ⊔ Submodule.span (ZMod 2) {w₀}) A :=
        fun w hwW hwU => hsol w (hWV hwW) hwU
      obtain ⟨w, hwW, hwU, hlb⟩ := linearQuery_l2_lb d' U _ hUW_l2 A hsol_W
      have hm_mono : minHammingSdiff (perpSubspace U) (perpSubspace V) ≤
          minHammingSdiff (perpSubspace U) (perpSubspace (U ⊔ Submodule.span (ZMod 2) {w₀})) := by
        apply minHammingSdiff_mono_sdiff _
          (sdiffFinset_nonempty_of_lt (perpSubspace_lt_iff.mpr hUW_l2.lt))
        intro x hx
        rw [mem_sdiffFinset] at hx ⊢
        exact ⟨hx.1, fun hV => hx.2 (perpSubspace_antitone hWV hV)⟩
      have hm_r : (minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ) ≤
          (minHammingSdiff (perpSubspace U)
            (perpSubspace (U ⊔ Submodule.span (ZMod 2) {w₀})) : ℝ) := by
        exact_mod_cast hm_mono
      have hrpow : (minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ) ^
          (1 / ((d' + 1 : ℕ) : ℝ)) ≤
          (minHammingSdiff (perpSubspace U)
            (perpSubspace (U ⊔ Submodule.span (ZMod 2) {w₀})) : ℝ) ^
            (1 / ((d' + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hm_r (by positivity)
      refine ⟨w, hWV hwW, hwU, ?_⟩
      have hle : ((d' + 1 : ℕ) : ℝ) *
          ((minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ) ^
            (1 / ((d' + 1 : ℕ) : ℝ)) - 1) ≤
          ((d' + 1 : ℕ) : ℝ) *
            ((minHammingSdiff (perpSubspace U)
              (perpSubspace (U ⊔ Submodule.span (ZMod 2) {w₀})) : ℝ) ^
              (1 / ((d' + 1 : ℕ) : ℝ)) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact hle.trans hlb

end PNP.Ros18SubspaceInvariantFormulaTheorem
