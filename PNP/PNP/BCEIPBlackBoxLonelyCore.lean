/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BCEIPBlackBoxTFNPCore

/-!
# Black-Box `PPA` (`Lonely`) Sherali–Adams Lower Bound & Glueability Compiler

This module establishes the proof-complexity and disambiguation infrastructure for `Lonely`
(`PPA` = `PPA_2`, Beame–Cook–Edmonds–Impagliazzo–Pitassi *JCSS* 1998, Section 3.1;
Göös–Hollender–Jain–Maystre–Pires–Robere–Tao *JACM* 2024, Section 8.1):

1. **`Lonely` Sherali–Adams Axioms & `SAQueryDomain` with `NoJunta`:**
   Constructs `lonelySAAxioms n` over `(2 * n + 1) ^ 2` Boolean partner indicators `x_{u, v}`
   and builds a choice-free `SAQueryDomain (lonelySAAxioms n) (lonelyProblem n)` obeying
   `SAQueryDomain.NoJunta`.
2. **Unconditional Linear `Ω(n)` Sherali–Adams Lower Bound (`lonely_saPoly_degree_lower_bound`):**
   Constructs a block-consistent local distribution `lonelyBlockLocalDist` of partial perfect
   matchings on `Fin (2 * n + 1)` via inductive extension (`coverMatchings`), weighted by
   `1 / fallingEven n k`, proving `n ≤ π.degree` and `n / 2 ≤ π.degree` for every
   `π : SAPolyProof (lonelySAAxioms n)`.
3. **Generic GHJMPRT Glueability Compiler & `Lonely` Specialization (`lonely_glueable_to_sinkOfLine`):**
   Formalizes `RPigeon`, the `O(1)` reduction `rpigeon_reduces_to_sinkOfLine`, and the generic
   hole-disambiguation compiler `glueable_pigeon_to_sinkOfLine`, instantiating it on
   `lonelyProblem n` to compile `QueryReduces qd sd (lonelyProblem n) (pigeonProblem m)`
   (`2 * qd + sd < n`) into `QueryReduces (4 * qd * qd) (max sd (2 * qd)) (lonelyProblem n)
   (sinkOfLineProblem (2 * m))`.
-/

set_option maxHeartbeats 1600000

namespace PNP.BCEIPTFNP

open PNP.QueryTFNP
open PNP.QueryTFNPBridge
open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.PigeonholeTreeResolution
open PNP.SheraliAdamsCore
open PNP.SheraliAdamsPHPLowerBound
open PNP.DAGResolutionWidthSize
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append
  intSum_map intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right
  intSum_const intSum_comm)

private theorem ratSum_singleton {α : Type} (x : α) (f : α → ℚ) : ratSum [x] f = f x := by
  simp only [ratSum_cons, ratSum_nil, add_zero]

private theorem ratSum_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → ℚ) :
    ratSum (xs.flatMap g) f = ratSum xs (fun x => ratSum (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.flatMap_cons, ratSum_append, ratSum_cons, ih]

private theorem ratSum_const {α : Type} (xs : List α) (c : ℚ) :
    ratSum xs (fun _ => c) = (xs.length : ℚ) * c := by
  induction xs with
  | nil => simp only [ratSum_nil, List.length_nil, Nat.cast_zero, zero_mul]
  | cons x rest ih =>
    simp only [ratSum_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

private theorem ratSum_single {α : Type} {xs : List α} (hnd : xs.Nodup)
    {a : α} (ha : a ∈ xs) {f : α → ℚ} (hz : ∀ w ∈ xs, w ≠ a → f w = 0) : ratSum xs f = f a :=
  ratSum_single_nodup hnd ha hz

private theorem ratSum_eq_zero_of_all {α : Type} {xs : List α} {f : α → ℚ}
    (h : ∀ x ∈ xs, f x = 0) : ratSum xs f = 0 :=
  ratSum_zero_of_all h

private theorem ratSum_perm {α : Type} {xs ys : List α} (h : xs.Perm ys) (f : α → ℚ) :
    ratSum xs f = ratSum ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [ratSum_cons, ih]
  | swap _ _ _ => simp only [ratSum_cons]; ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem ratSum_filter_partition {α : Type} (xs : List α) (p : α → Bool) (f : α → ℚ) :
    ratSum xs f = ratSum (xs.filter p) f + ratSum (xs.filter fun x => !p x) f := by
  induction xs with
  | nil => simp only [List.filter_nil, ratSum_nil, add_zero]
  | cons x rest ih =>
    rw [List.filter_cons, List.filter_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ratSum_cons, ih]; ring
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, ratSum_cons, ih]; ring

private theorem filter_le_of_imp {α : Type*} (xs : List α) {p q : α → Bool}
    (h : ∀ x, p x = true → q x = true) : (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · exact absurd (h x hp) (by simp [hq])
    · simp only [↓reduceIte, List.length_cons]; omega

/-! ## Section 1: `Lonely` Sherali–Adams Axioms, `SAQueryDomain`, & `NoJunta` -/

/-- Variable count `(2 * n + 1) ^ 2` for partner indicators of `lonelyProblem n`. -/
def lonelyVarCount (n : Nat) : Nat := (2 * n + 1) * (2 * n + 1)

/-- Indicator variable encoding directed partner claim `x u = v` in `Lonely n`. -/
def lonelyVar (n : Nat) (u v : Fin (2 * n + 1)) : Fin (lonelyVarCount n) :=
  ⟨u.val * (2 * n + 1) + v.val, by
    have hu := u.isLt; have hv := v.isLt
    dsimp only [lonelyVarCount]
    calc u.val * (2 * n + 1) + v.val < u.val * (2 * n + 1) + (2 * n + 1) := Nat.add_lt_add_left hv _
      _ = (u.val + 1) * (2 * n + 1) := by ring
      _ ≤ (2 * n + 1) * (2 * n + 1) := Nat.mul_le_mul_right _ hu⟩

/-- Decode an indicator index in `Fin (lonelyVarCount n)` back to `(u, v)`. -/
def decodeLonelyVar (n : Nat) (w : Fin (lonelyVarCount n)) :
    Fin (2 * n + 1) × Fin (2 * n + 1) :=
  let b := 2 * n + 1
  have hb : 0 < b := by omega
  (⟨w.val / b, Nat.div_lt_of_lt_mul (by simpa [lonelyVarCount, b] using w.isLt)⟩,
   ⟨w.val % b, Nat.mod_lt w.val hb⟩)

/-- Decoding `lonelyVar n u v` recovers `(u, v)`. -/
@[simp] theorem decodeLonelyVar_lonelyVar (n : Nat) (u v : Fin (2 * n + 1)) :
    decodeLonelyVar n (lonelyVar n u v) = (u, v) := by
  have hb : 0 < 2 * n + 1 := by omega
  have hv := v.isLt
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · dsimp only [decodeLonelyVar, lonelyVar]
    have h1 : (u.val * (2 * n + 1) + v.val) / (2 * n + 1) = u.val := by
      have hcomm : u.val * (2 * n + 1) + v.val = v.val + (2 * n + 1) * u.val := by ring
      rw [hcomm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hv, Nat.zero_add]
    exact h1
  · dsimp only [decodeLonelyVar, lonelyVar]
    have h2 : (u.val * (2 * n + 1) + v.val) % (2 * n + 1) = v.val := by
      have hcomm : u.val * (2 * n + 1) + v.val = v.val + (2 * n + 1) * u.val := by ring
      rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
    exact h2

/-- Encoding a decoded `Lonely` indicator recovers the original variable index. -/
@[simp] theorem lonelyVar_decodeLonelyVar (n : Nat) (w : Fin (lonelyVarCount n)) :
    lonelyVar n (decodeLonelyVar n w).1 (decodeLonelyVar n w).2 = w := by
  apply Fin.ext
  dsimp only [lonelyVar, decodeLonelyVar]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod w.val (2 * n + 1)

/-- Injectivity of `lonelyVar n`. -/
theorem lonelyVar_inj (n : Nat) {u₁ v₁ u₂ v₂ : Fin (2 * n + 1)}
    (h : lonelyVar n u₁ v₁ = lonelyVar n u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have h' := congrArg (decodeLonelyVar n) h
  rw [decodeLonelyVar_lonelyVar, decodeLonelyVar_lonelyVar] at h'
  exact Prod.ext_iff.mp h'

private theorem lonely_var_bool_eval {N : Nat} (w : Fin N) (b : Bool) (a : Assignment N) :
    (JuntaTerm.ofLit ⟨w, b⟩).toMLPoly.eval a = if a w = b then 1 else 0 := by
  rw [MLPoly.eval_eq_of_equiv (JuntaTerm.toMLPoly_ofLit_equiv _), litPoly_eval]
  cases b <;> cases h : a w <;> simp [Lit.eval, h]

private theorem lonely_foldr_var_eval {N : Nat} {α : Type*} (xs : List α) (f : α → Fin N)
    (a : Assignment N) :
    (xs.foldr (fun x acc => (MLPoly.var (f x)).add acc) (MLPoly.zero N)).eval a =
      (xs.map fun x => if a (f x) then (1 : Int) else 0).sum := by
  induction xs with
  | nil => simp [MLPoly.eval_zero]
  | cons x rest ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, MLPoly.eval_add, ih]
    congr 1
    dsimp only [MLPoly.var, MLPoly.eval]
    rw [intSum_cons, intSum_nil, Int.add_zero, Monomial.eval_var]

private theorem lonely_foldr_var_maxDeg_le_one {N : Nat} {α : Type*} (xs : List α) (f : α → Fin N) :
    ∀ mc ∈ (xs.foldr (fun x acc => (MLPoly.var (f x)).add acc) (MLPoly.zero N)).terms,
      mc.1.deg ≤ 1 := by
  induction xs with
  | nil => intro _ h; cases h
  | cons x rest ih =>
    intro mc hmc
    dsimp only [List.foldr_cons, MLPoly.add] at hmc
    rcases List.mem_append.mp hmc with hx | hr
    · obtain rfl := List.mem_singleton.mp hx; simp [Monomial.var, Monomial.deg]
    · exact ih mc hr

private theorem lonely_foldr_var_varsIn {N : Nat} {P : Fin N → Prop} {α : Type*}
    (xs : List α) (f : α → Fin N) (hxs : ∀ x ∈ xs, P (f x)) :
    ∀ mc ∈ (xs.foldr (fun x acc => (MLPoly.var (f x)).add acc) (MLPoly.zero N)).terms,
      ∀ w ∈ mc.1.vars, P w := by
  induction xs with
  | nil => intro _ h; cases h
  | cons x rest ih =>
    intro mc hmc w hw
    dsimp only [List.foldr_cons, MLPoly.add] at hmc
    rcases List.mem_append.mp hmc with hx | hr
    · obtain rfl := List.mem_singleton.mp hx
      simp only [Monomial.var, List.mem_singleton] at hw
      subst hw; exact hxs x List.mem_cons_self
    · exact ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) mc hr w hw

/-- Exact-one totality lower axiom `(∑_{v} x_{u, v}) - 1 ≥ 0` for `Lonely n`. -/
def lonelyTotPos (n : Nat) (u : Fin (2 * n + 1)) : MLPoly (lonelyVarCount n) :=
  ((List.finRange (2 * n + 1)).foldr (fun v acc => (MLPoly.var (lonelyVar n u v)).add acc)
    (MLPoly.zero (lonelyVarCount n))).add (MLPoly.const (lonelyVarCount n) (-1))

/-- Exact-one totality upper axiom `1 - ∑_{v} x_{u, v} ≥ 0` for `Lonely n`. -/
def lonelyTotNeg (n : Nat) (u : Fin (2 * n + 1)) : MLPoly (lonelyVarCount n) :=
  (MLPoly.one (lonelyVarCount n)).add
    ((List.finRange (2 * n + 1)).foldr (fun v acc => (MLPoly.var (lonelyVar n u v)).add acc)
      (MLPoly.zero (lonelyVarCount n))).neg

/-- Pairwise at-most-one axiom `1 - x_{u, v₁} - x_{u, v₂} ≥ 0` for `Lonely n`. -/
def lonelyAtMostOne (n : Nat) (u v₁ v₂ : Fin (2 * n + 1)) : MLPoly (lonelyVarCount n) :=
  (MLPoly.one (lonelyVarCount n)).add
    (((MLPoly.var (lonelyVar n u v₁)).neg).add ((MLPoly.var (lonelyVar n u v₂)).neg))

/-- No-self-loop axiom `- x_{u, u} ≥ 0` for `Lonely n`. -/
def lonelyNoSelf (n : Nat) (u : Fin (2 * n + 1)) : MLPoly (lonelyVarCount n) :=
  (MLPoly.var (lonelyVar n u u)).neg

/-- Symmetry axiom `x_{v, u} - x_{u, v} ≥ 0` for `Lonely n`. -/
def lonelySym (n : Nat) (u v : Fin (2 * n + 1)) : MLPoly (lonelyVarCount n) :=
  (MLPoly.var (lonelyVar n v u)).add (MLPoly.var (lonelyVar n u v)).neg

/-- Complete linear Sherali–Adams inequality list encoding "no lonely vertex exists" in
`lonelyProblem n`: totality `∑_v x_{u, v} = 1`, no two partners per vertex, no self-loops
`x_{u, u} = 0`, and symmetry `x_{u, v} = x_{v, u}`. -/
def lonelySAAxioms (n : Nat) : List (MLPoly (lonelyVarCount n)) :=
  let vs := List.finRange (2 * n + 1)
  vs.map (lonelyTotPos n) ++
  vs.map (lonelyTotNeg n) ++
  vs.map (lonelyNoSelf n) ++
  (vs.flatMap fun u => vs.flatMap fun v₁ =>
    (vs.filter fun v₂ => decide (v₁ ≠ v₂)).map fun v₂ => lonelyAtMostOne n u v₁ v₂) ++
  (vs.flatMap fun u =>
    (vs.filter fun v => decide (u ≠ v)).map fun v => lonelySym n u v)

private theorem mlPoly_eval_neg {N : Nat} (p : MLPoly N) (a : Assignment N) :
    p.neg.eval a = -(p.eval a) := by
  dsimp only [MLPoly.neg]; rw [MLPoly.eval_scale]; ring

private theorem mlPoly_eval_var {N : Nat} (v : Fin N) (a : Assignment N) :
    (MLPoly.var v).eval a = if a v then 1 else 0 := by
  dsimp only [MLPoly.var, MLPoly.eval]
  rw [intSum_cons, intSum_nil, Int.add_zero, Monomial.eval_var]

/-- Evaluating `lonelyTotPos n u` yields `(∑_v x_{u, v}) - 1`. -/
theorem lonelyTotPos_eval (n : Nat) (u : Fin (2 * n + 1)) (a : Assignment (lonelyVarCount n)) :
    (lonelyTotPos n u).eval a =
      ((List.finRange (2 * n + 1)).map fun v => if a (lonelyVar n u v) then (1 : Int) else 0).sum - 1 := by
  dsimp only [lonelyTotPos]
  rw [MLPoly.eval_add, lonely_foldr_var_eval, MLPoly.eval_const]
  omega

/-- Evaluating `lonelyTotNeg n u` yields `1 - ∑_v x_{u, v}`. -/
theorem lonelyTotNeg_eval (n : Nat) (u : Fin (2 * n + 1)) (a : Assignment (lonelyVarCount n)) :
    (lonelyTotNeg n u).eval a =
      1 - ((List.finRange (2 * n + 1)).map fun v => if a (lonelyVar n u v) then (1 : Int) else 0).sum := by
  dsimp only [lonelyTotNeg]
  rw [MLPoly.eval_add, MLPoly.eval_one, mlPoly_eval_neg, lonely_foldr_var_eval]
  omega

/-- Evaluating `lonelyAtMostOne n u v₁ v₂` yields `1 - x_{u, v₁} - x_{u, v₂}`. -/
theorem lonelyAtMostOne_eval (n : Nat) (u v₁ v₂ : Fin (2 * n + 1))
    (a : Assignment (lonelyVarCount n)) :
    (lonelyAtMostOne n u v₁ v₂).eval a =
      1 - (if a (lonelyVar n u v₁) then (1 : Int) else 0) -
        (if a (lonelyVar n u v₂) then (1 : Int) else 0) := by
  dsimp only [lonelyAtMostOne]
  rw [MLPoly.eval_add, MLPoly.eval_one, MLPoly.eval_add, mlPoly_eval_neg, mlPoly_eval_neg,
    mlPoly_eval_var, mlPoly_eval_var]
  omega

/-- Evaluating `lonelyNoSelf n u` yields `- x_{u, u}`. -/
theorem lonelyNoSelf_eval (n : Nat) (u : Fin (2 * n + 1)) (a : Assignment (lonelyVarCount n)) :
    (lonelyNoSelf n u).eval a = -(if a (lonelyVar n u u) then (1 : Int) else 0) := by
  dsimp only [lonelyNoSelf]
  rw [mlPoly_eval_neg, mlPoly_eval_var]

/-- Evaluating `lonelySym n u v` yields `x_{v, u} - x_{u, v}`. -/
theorem lonelySym_eval (n : Nat) (u v : Fin (2 * n + 1)) (a : Assignment (lonelyVarCount n)) :
    (lonelySym n u v).eval a =
      (if a (lonelyVar n v u) then (1 : Int) else 0) -
        (if a (lonelyVar n u v) then (1 : Int) else 0) := by
  dsimp only [lonelySym]
  rw [MLPoly.eval_add, mlPoly_eval_neg, mlPoly_eval_var, mlPoly_eval_var]
  omega

private theorem lonelyTotPos_mem (n : Nat) (u : Fin (2 * n + 1)) :
    lonelyTotPos n u ∈ lonelySAAxioms n := by
  simp only [lonelySAAxioms, List.mem_append, List.mem_map]
  left; left; left; left; exact ⟨u, List.mem_finRange u, rfl⟩

private theorem lonelyTotNeg_mem (n : Nat) (u : Fin (2 * n + 1)) :
    lonelyTotNeg n u ∈ lonelySAAxioms n := by
  simp only [lonelySAAxioms, List.mem_append, List.mem_map]
  left; left; left; right; exact ⟨u, List.mem_finRange u, rfl⟩

private theorem lonelyNoSelf_mem (n : Nat) (u : Fin (2 * n + 1)) :
    lonelyNoSelf n u ∈ lonelySAAxioms n := by
  simp only [lonelySAAxioms, List.mem_append, List.mem_map]
  left; left; right; exact ⟨u, List.mem_finRange u, rfl⟩

private theorem lonelyAtMostOne_mem (n : Nat) (u : Fin (2 * n + 1))
    {v₁ v₂ : Fin (2 * n + 1)} (hne : v₁ ≠ v₂) :
    lonelyAtMostOne n u v₁ v₂ ∈ lonelySAAxioms n := by
  simp only [lonelySAAxioms, List.mem_append, List.mem_flatMap, List.mem_filter,
    decide_eq_true_eq, List.mem_map]
  left; right
  exact ⟨u, List.mem_finRange u, v₁, List.mem_finRange v₁, v₂, ⟨List.mem_finRange v₂, hne⟩, rfl⟩

private theorem lonelySym_mem (n : Nat) {u v : Fin (2 * n + 1)} (hne : u ≠ v) :
    lonelySym n u v ∈ lonelySAAxioms n := by
  simp only [lonelySAAxioms, List.mem_append, List.mem_flatMap, List.mem_filter,
    decide_eq_true_eq, List.mem_map]
  right
  exact ⟨u, List.mem_finRange u, v, ⟨List.mem_finRange v, hne⟩, rfl⟩

private def findLonelyAxIdx {N : Nat} (xs : List (MLPoly N)) (p : MLPoly N) : Nat :=
  xs.findIdx fun q => decide (q = p)

private theorem findLonelyAxIdx_spec {N : Nat} {xs : List (MLPoly N)} {p : MLPoly N} (hp : p ∈ xs) :
    findLonelyAxIdx xs p < xs.length ∧ xs.getD (findLonelyAxIdx xs p) (MLPoly.zero N) = p := by
  have hlen : findLonelyAxIdx xs p < xs.length :=
    List.findIdx_lt_length_of_exists ⟨p, hp, decide_eq_true rfl⟩
  refine ⟨hlen, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  exact of_decide_eq_true (List.findIdx_getElem (w := hlen))

private theorem lonely_maxDeg_le_of_all {N : Nat} {p : MLPoly N} {d : Nat}
    (h : ∀ mc ∈ p.terms, mc.1.deg ≤ d) : p.maxDeg ≤ d := by
  dsimp only [MLPoly.maxDeg]
  suffices hs : ∀ (ts : List (Monomial N × Int)) (init : Nat), init ≤ d →
      (∀ mc ∈ ts, mc.1.deg ≤ d) →
      ts.foldl (fun acc mc => if mc.2 = 0 then acc else max acc mc.1.deg) init ≤ d from
    hs p.terms 0 (Nat.zero_le d) h
  intro ts
  induction ts with
  | nil => intro init hi _; exact hi
  | cons mc rest ih =>
    intro init hi hts
    dsimp only [List.foldl_cons]
    refine ih _ ?_ fun x hx => hts x (List.mem_cons_of_mem _ hx)
    split_ifs
    · exact hi
    · exact max_le hi (hts mc List.mem_cons_self)

private theorem lonelySAAxiom_maxDeg_le_one {n : Nat} {f : MLPoly (lonelyVarCount n)}
    (hf : f ∈ lonelySAAxioms n) : f.maxDeg ≤ 1 := by
  refine lonely_maxDeg_le_of_all fun mc hmc => ?_
  simp only [lonelySAAxioms, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    decide_eq_true_eq] at hf
  rcases hf with (((⟨u, _, rfl⟩ | ⟨u, _, rfl⟩) | ⟨u, _, rfl⟩) |
      ⟨u, _, v₁, _, v₂, ⟨_, _⟩, rfl⟩) | ⟨u, _, v, ⟨_, _⟩, rfl⟩
  · dsimp only [lonelyTotPos, MLPoly.add] at hmc
    rcases List.mem_append.mp hmc with h1 | h2
    · exact lonely_foldr_var_maxDeg_le_one _ _ mc h1
    · obtain rfl := List.mem_singleton.mp h2; simp [Monomial.one, Monomial.deg]
  · dsimp only [lonelyTotNeg, MLPoly.add, MLPoly.neg, MLPoly.scale] at hmc
    rcases List.mem_append.mp hmc with h1 | h2
    · obtain rfl := List.mem_singleton.mp h1; simp [Monomial.one, Monomial.deg]
    · by_cases hcz : (-1 : Int) = 0
      · omega
      · simp only [hcz, ↓reduceIte] at h2
        obtain ⟨mc₀, hmc₀, rfl⟩ := List.mem_map.mp h2
        exact lonely_foldr_var_maxDeg_le_one _ _ mc₀ hmc₀
  · dsimp only [lonelyNoSelf, MLPoly.neg, MLPoly.scale, MLPoly.var] at hmc
    obtain rfl := List.mem_singleton.mp hmc; simp [Monomial.var, Monomial.deg]
  · dsimp only [lonelyAtMostOne, MLPoly.add, MLPoly.neg, MLPoly.scale, MLPoly.var, MLPoly.one] at hmc
    rcases List.mem_append.mp hmc with h1 | h2
    · obtain rfl := List.mem_singleton.mp h1; simp [Monomial.one, Monomial.deg]
    · rcases List.mem_append.mp h2 with h21 | h22
      · obtain rfl := List.mem_singleton.mp h21; simp [Monomial.var, Monomial.deg]
      · obtain rfl := List.mem_singleton.mp h22; simp [Monomial.var, Monomial.deg]
  · dsimp only [lonelySym, MLPoly.add, MLPoly.neg, MLPoly.scale, MLPoly.var] at hmc
    rcases List.mem_append.mp hmc with h1 | h2
    · obtain rfl := List.mem_singleton.mp h1; simp [Monomial.var, Monomial.deg]
    · obtain rfl := List.mem_singleton.mp h2; simp [Monomial.var, Monomial.deg]

private def lonelyFoldrJunta {n : Nat} : List (Fin (2 * n + 1) × Fin (2 * n + 1)) →
    JuntaTerm (lonelyVarCount n)
  | [] => JuntaTerm.one (lonelyVarCount n)
  | p :: rest => (JuntaTerm.ofLit ⟨lonelyVar n p.1 p.2, true⟩).mul (lonelyFoldrJunta rest)

private theorem lonelyFoldrJunta_eq {n : Nat} (ρ : List (Fin (2 * n + 1) × Fin (2 * n + 1))) :
    ρ.foldr (fun p acc => (JuntaTerm.ofLit ⟨lonelyVar n p.1 p.2, true⟩).mul acc)
      (JuntaTerm.one (lonelyVarCount n)) = lonelyFoldrJunta ρ := by
  induction ρ with
  | nil => rfl
  | cons p rest ih => simp [List.foldr_cons, lonelyFoldrJunta, ih]

private theorem lonelyFoldrJunta_deg {n : Nat} (ρ : List (Fin (2 * n + 1) × Fin (2 * n + 1))) :
    (lonelyFoldrJunta ρ).deg ≤ ρ.length := by
  induction ρ with
  | nil => simp [lonelyFoldrJunta]
  | cons p rest ih =>
    dsimp only [lonelyFoldrJunta, List.length_cons]
    have hm := JuntaTerm.deg_mul_le (JuntaTerm.ofLit ⟨lonelyVar n p.1 p.2, true⟩) (lonelyFoldrJunta rest)
    have h1 : (JuntaTerm.ofLit ⟨lonelyVar n p.1 p.2, true⟩).deg ≤ 1 := (JuntaTerm.deg_ofLit _).le
    omega

private theorem lonelyFoldrJunta_eval_spec {n : Nat}
    (ρ : List (Fin (2 * n + 1) × Fin (2 * n + 1))) (x : Assignment (lonelyVarCount n)) :
    (lonelyFoldrJunta ρ).toMLPoly.eval x = 0 ∨
      ((lonelyFoldrJunta ρ).toMLPoly.eval x = 1 ∧
        ∀ p ∈ ρ, x (lonelyVar n p.1 p.2) = true) := by
  induction ρ with
  | nil => right; exact ⟨by simp [lonelyFoldrJunta], fun _ h => nomatch h⟩
  | cons p rest ih =>
    dsimp only [lonelyFoldrJunta]
    rw [MLPoly.eval_eq_of_equiv (JuntaTerm.toMLPoly_mul_equiv _ _), MLPoly.eval_mul,
      lonely_var_bool_eval]
    rcases ih with h0 | ⟨h1, hmem⟩
    · left; rw [h0, Int.mul_zero]
    · cases hx : x (lonelyVar n p.1 p.2) with
      | false => left; simp
      | true =>
        right
        refine ⟨by simp [h1], fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hrest
        · exact hx
        · exact hmem q hrest

private def lonelyAxComb (n : Nat) (J : JuntaTerm (lonelyVarCount n))
    (ax : MLPoly (lonelyVarCount n)) (hax : ax ∈ lonelySAAxioms n) :
    SAAlgComb (lonelySAAxioms n) :=
  SAAlgComb.ofAxiom (lonelySAAxioms n) J (findLonelyAxIdx (lonelySAAxioms n) ax)
    (findLonelyAxIdx_spec hax).1

private theorem lonelyAxComb_eval {n : Nat} (J : JuntaTerm (lonelyVarCount n))
    {ax : MLPoly (lonelyVarCount n)} (hax : ax ∈ lonelySAAxioms n)
    (x : Assignment (lonelyVarCount n)) :
    (lonelyAxComb n J ax hax).eval x = J.toMLPoly.eval x * ax.eval x := by
  dsimp only [lonelyAxComb]
  rw [SAAlgComb.eval_ofAxiom, (findLonelyAxIdx_spec hax).2]

private theorem lonelyAxComb_degBound {n : Nat} (J : JuntaTerm (lonelyVarCount n))
    {ax : MLPoly (lonelyVarCount n)} (hax : ax ∈ lonelySAAxioms n) {d : Nat}
    (hd : J.deg + 1 ≤ d) : (lonelyAxComb n J ax hax).degBound d := by
  refine SAAlgComb.degBound_ofAxiom _ _ ?_
  rw [(findLonelyAxIdx_spec hax).2]
  have hm := lonelySAAxiom_maxDeg_le_one hax
  omega

private theorem lonelyAxComb_jw {n : Nat} (J : JuntaTerm (lonelyVarCount n))
    {ax : MLPoly (lonelyVarCount n)} (hax : ax ∈ lonelySAAxioms n) :
    (lonelyAxComb n J ax hax).juntaWeight = 0 :=
  SAAlgComb.juntaWeight_ofAxiom _ _ _ _

private def lonelyConflictNeg (n : Nat) (J : JuntaTerm (lonelyVarCount n))
    (u v₁ v₂ : Fin (2 * n + 1)) (hne : v₁ ≠ v₂) : SAAlgComb (lonelySAAxioms n) :=
  lonelyAxComb n (J.mul (JuntaTerm.ofLit ⟨lonelyVar n u v₁, true⟩))
    (lonelyAtMostOne n u v₁ v₂) (lonelyAtMostOne_mem n u hne)

private theorem lonelyConflictNeg_deg {n : Nat} (J : JuntaTerm (lonelyVarCount n))
    (u v₁ v₂ : Fin (2 * n + 1)) (hne : v₁ ≠ v₂) :
    (lonelyConflictNeg n J u v₁ v₂ hne).degBound (J.deg + 2) := by
  refine lonelyAxComb_degBound _ _ ?_
  have hm := JuntaTerm.deg_mul_le J (JuntaTerm.ofLit ⟨lonelyVar n u v₁, true⟩)
  have h1 := JuntaTerm.deg_ofLit (⟨lonelyVar n u v₁, true⟩ : Lit (lonelyVarCount n))
  omega

private theorem lonelyConflictNeg_eval {n : Nat} (J : JuntaTerm (lonelyVarCount n))
    (u v₁ v₂ : Fin (2 * n + 1)) (hne : v₁ ≠ v₂) (x : Assignment (lonelyVarCount n)) :
    (lonelyConflictNeg n J u v₁ v₂ hne).eval x =
      -(J.toMLPoly.eval x *
        ((JuntaTerm.ofLit ⟨lonelyVar n u v₁, true⟩).toMLPoly.eval x *
         (JuntaTerm.ofLit ⟨lonelyVar n u v₂, true⟩).toMLPoly.eval x)) := by
  dsimp only [lonelyConflictNeg]
  rw [lonelyAxComb_eval, MLPoly.eval_eq_of_equiv (JuntaTerm.toMLPoly_mul_equiv _ _), MLPoly.eval_mul,
    lonely_var_bool_eval, lonely_var_bool_eval, lonelyAtMostOne_eval]
  cases x (lonelyVar n u v₁) <;> cases x (lonelyVar n u v₂) <;> simp

private def lonelyKillEdge {n : Nat} (J : JuntaTerm (lonelyVarCount n))
    (s w u_w : Fin (2 * n + 1)) (hsw : s ≠ w) (huws : u_w ≠ s) : SAAlgComb (lonelySAAxioms n) :=
  SAAlgComb.add
    (lonelyAxComb n J (lonelySym n s w) (lonelySym_mem n hsw))
    (lonelyAxComb n J (lonelyAtMostOne n w u_w s) (lonelyAtMostOne_mem n w huws))

private theorem lonelyKillEdge_deg {n : Nat} {J : JuntaTerm (lonelyVarCount n)}
    {s w u_w : Fin (2 * n + 1)} (hsw : s ≠ w) (huws : u_w ≠ s) {d : Nat} (hd : J.deg + 1 ≤ d) :
    (lonelyKillEdge J s w u_w hsw huws).degBound d :=
  SAAlgComb.degBound_add (lonelyAxComb_degBound _ _ hd) (lonelyAxComb_degBound _ _ hd)

private theorem lonelyKillEdge_jw {n : Nat} {J : JuntaTerm (lonelyVarCount n)}
    {s w u_w : Fin (2 * n + 1)} (hsw : s ≠ w) (huws : u_w ≠ s) :
    (lonelyKillEdge J s w u_w hsw huws).juntaWeight = 0 := by
  simp [lonelyKillEdge, lonelyAxComb_jw]

private theorem lonelyKillEdge_eval {n : Nat} {J : JuntaTerm (lonelyVarCount n)}
    {s w u_w : Fin (2 * n + 1)} (hsw : s ≠ w) (huws : u_w ≠ s)
    {x : Assignment (lonelyVarCount n)}
    (hx_uw : J.toMLPoly.eval x = 1 → x (lonelyVar n w u_w) = true) :
    (lonelyKillEdge J s w u_w hsw huws).eval x =
      -(J.toMLPoly.eval x * (if x (lonelyVar n s w) then (1 : Int) else 0)) := by
  dsimp only [lonelyKillEdge]
  rw [SAAlgComb.eval_add, lonelyAxComb_eval, lonelyAxComb_eval, lonelySym_eval, lonelyAtMostOne_eval]
  by_cases hJ : J.toMLPoly.eval x = 0
  · rw [hJ]; simp
  · have hJ1 : J.toMLPoly.eval x = 1 := by
      have hb := JuntaTerm.toMLPoly_eval J x
      cases hjb : J.evalBool x <;> rw [hjb] at hb <;> simp at hb
      · exact absurd hb hJ
      · exact hb
    rw [hJ1, hx_uw hJ1]
    simp; ring

private def lonelyKillNoneAux {n : Nat} (J : JuntaTerm (lonelyVarCount n))
    (ρ : List (Fin (2 * n + 1) × Fin (2 * n + 1))) (s : Fin (2 * n + 1)) :
    SAAlgComb (lonelySAAxioms n) :=
  let perW := (List.finRange (2 * n + 1)).map fun w =>
    if hsw : s = w then SAAlgComb.zero (lonelySAAxioms n)
    else
      match ρ.lookup w with
      | none => SAAlgComb.zero (lonelySAAxioms n)
      | some u_w =>
        if huw : u_w = s then SAAlgComb.zero (lonelySAAxioms n)
        else lonelyKillEdge J s w u_w hsw huw
  SAAlgComb.add
    (lonelyAxComb n J (lonelyTotPos n s) (lonelyTotPos_mem n s))
    (SAAlgComb.add
      (lonelyAxComb n J (lonelyNoSelf n s) (lonelyNoSelf_mem n s))
      (SAAlgComb.sumList (lonelySAAxioms n) perW))

private def lonelyPathKillsAux (n : Nat)
    (ρ : List (Fin (2 * n + 1) × Fin (2 * n + 1))) (s : Fin (2 * n + 1)) (hnd : NodupKeys ρ)
    (hv : ∀ f : Fin (2 * n + 1) → Fin (2 * n + 1), (∀ p ∈ ρ, f p.1 = p.2) →
      (lonelyProblem n).Verify f s) :
    Σ' c : SAAlgComb (lonelySAAxioms n),
      c.degBound (ρ.length + 2) ∧ c.juntaWeight = 0 ∧
      ∀ x : Assignment (lonelyVarCount n),
        c.eval x = - ((ρ.foldr (fun p acc =>
          (JuntaTerm.ofLit ⟨lonelyVar n p.1 p.2, true⟩).mul acc)
          (JuntaTerm.one (lonelyVarCount n))).toMLPoly.eval x) := by
  let J := lonelyFoldrJunta ρ
  have hJdeg : J.deg ≤ ρ.length := lonelyFoldrJunta_deg ρ
  have hJeq : ρ.foldr (fun p acc => (JuntaTerm.ofLit ⟨lonelyVar n p.1 p.2, true⟩).mul acc)
      (JuntaTerm.one (lonelyVarCount n)) = J := lonelyFoldrJunta_eq ρ
  have hverify_pair : ∀ f : Fin (2 * n + 1) → Fin (2 * n + 1), (∀ p ∈ ρ, f p.1 = p.2) →
      f s = s ∨ f (f s) ≠ s := by
    intro f hf
    have hvf := hv f hf
    dsimp only [lonelyProblem, lonelyPaired] at hvf
    by_contra hbad
    push Not at hbad
    have ht : decide (f s ≠ s ∧ f (f s) = s) = true := decide_eq_true hbad
    rw [ht] at hvf; cases hvf
  match hls : ρ.lookup s with
  | some t =>
    by_cases hts : t = s
    · subst t
      refine ⟨lonelyAxComb n J (lonelyNoSelf n s) (lonelyNoSelf_mem n s),
        lonelyAxComb_degBound _ _ (by omega), lonelyAxComb_jw _ _, fun x => ?_⟩
      rw [hJeq, lonelyAxComb_eval, lonelyNoSelf_eval]
      rcases lonelyFoldrJunta_eval_spec ρ x with h0 | ⟨h1, hmem⟩
      · rw [h0]; simp
      · have hmem_ss := hmem (s, s) (mem_of_lookup_some hls)
        rw [h1, hmem_ss]; simp
    · match hlt : ρ.lookup t with
      | none =>
        exfalso
        let f : Fin (2 * n + 1) → Fin (2 * n + 1) := fun u =>
          if u = t then s else (ρ.lookup u).getD 0
        have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by
          have hpne : p.1 ≠ t := fun h =>
            not_mem_fst_of_lookup_none hlt (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
          dsimp only [f]; rw [ite_eq_right_iff.mpr fun h => absurd h hpne]
          simp [lookup_eq_some_of_mem hnd hp]
        have hfs : f s = t := by
          dsimp only [f]; rw [ite_eq_right_iff.mpr fun h => absurd h.symm hts, hls]; rfl
        have hft : f t = s := by simp [f]
        rcases hverify_pair f hf with h1 | h2
        · exact hts (hfs.symm.trans h1)
        · rw [hfs, hft] at h2; exact h2 rfl
      | some w =>
        by_cases hws : w = s
        · exfalso
          let f : Fin (2 * n + 1) → Fin (2 * n + 1) := fun u => (ρ.lookup u).getD 0
          have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by simp [f, lookup_eq_some_of_mem hnd hp]
          have hfs : f s = t := by simp [f, hls]
          have hft : f t = s := by simp [f, hlt, hws]
          rcases hverify_pair f hf with h1 | h2
          · exact hts (hfs.symm.trans h1)
          · rw [hfs, hft] at h2; exact h2 rfl
        · have hst : s ≠ t := fun h => hts h.symm
          refine ⟨lonelyKillEdge J s t w hst hws,
            lonelyKillEdge_deg hst hws (by omega), lonelyKillEdge_jw hst hws, fun x => ?_⟩
          rw [hJeq]
          rcases lonelyFoldrJunta_eval_spec ρ x with h0 | ⟨h1, hmem⟩
          · rw [lonelyKillEdge_eval hst hws (fun h => by rw [h0] at h; cases h)]
            rw [h0]; simp
          · have hx_tw : x (lonelyVar n t w) = true := hmem (t, w) (mem_of_lookup_some hlt)
            have hx_st : x (lonelyVar n s t) = true := hmem (s, t) (mem_of_lookup_some hls)
            rw [lonelyKillEdge_eval hst hws (fun _ => hx_tw)]
            rw [h1, hx_st]; simp
  | none =>
    have hw_lookup : ∀ w : Fin (2 * n + 1), w ≠ s →
        ∃ u_w, ρ.lookup w = some u_w ∧ u_w ≠ s := by
      intro w hws
      match hlw : ρ.lookup w with
      | none =>
        exfalso
        let f : Fin (2 * n + 1) → Fin (2 * n + 1) := fun u =>
          if u = s then w else if u = w then s else (ρ.lookup u).getD 0
        have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by
          have hsne : p.1 ≠ s := fun h =>
            not_mem_fst_of_lookup_none hls (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
          have hwne : p.1 ≠ w := fun h =>
            not_mem_fst_of_lookup_none hlw (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
          dsimp only [f]
          rw [ite_eq_right_iff.mpr fun h => absurd h hsne,
            ite_eq_right_iff.mpr fun h => absurd h hwne]
          simp [lookup_eq_some_of_mem hnd hp]
        have hfs : f s = w := by simp [f]
        have hfw : f w = s := by simp [f, hws]
        rcases hverify_pair f hf with h1 | h2
        · exact hws (hfs.symm.trans h1)
        · rw [hfs, hfw] at h2; exact h2 rfl
      | some u_w =>
        by_cases huws : u_w = s
        · exfalso
          let f : Fin (2 * n + 1) → Fin (2 * n + 1) := fun u =>
            if u = s then w else (ρ.lookup u).getD 0
          have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by
            have hsne : p.1 ≠ s := fun h =>
              not_mem_fst_of_lookup_none hls (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
            dsimp only [f]; rw [ite_eq_right_iff.mpr fun h => absurd h hsne]
            simp [lookup_eq_some_of_mem hnd hp]
          have hfs : f s = w := by simp [f]
          have hfw : f w = s := by simp [f, hws, hlw, huws]
          rcases hverify_pair f hf with h1 | h2
          · exact hws (hfs.symm.trans h1)
          · rw [hfs, hfw] at h2; exact h2 rfl
        · exact ⟨u_w, rfl, huws⟩
    refine ⟨lonelyKillNoneAux J ρ s, ?_, ?_, fun x => ?_⟩
    · refine SAAlgComb.degBound_add (lonelyAxComb_degBound _ _ (by omega))
        (SAAlgComb.degBound_add (lonelyAxComb_degBound _ _ (by omega))
          (SAAlgComb.degBound_sumList _ fun c hc => ?_))
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hc
      split_ifs with hsw
      · exact SAAlgComb.degBound_zero _ _
      · cases hlw : ρ.lookup w with
        | none => exact SAAlgComb.degBound_zero _ _
        | some u_w =>
          dsimp only; split_ifs
          · exact SAAlgComb.degBound_zero _ _
          · exact lonelyKillEdge_deg hsw _ (by omega)
    · simp only [lonelyKillNoneAux, SAAlgComb.juntaWeight_add, lonelyAxComb_jw, Nat.zero_add,
        SAAlgComb.juntaWeight_sumList, List.map_map]
      apply List.sum_eq_zero; intro k hk
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hk
      dsimp only [Function.comp_def]
      split_ifs with hsw
      · rfl
      · cases ρ.lookup w with
        | none => rfl
        | some u_w =>
          dsimp only; split_ifs with huws
          · rfl
          · exact lonelyKillEdge_jw hsw huws
    · rw [hJeq]
      dsimp only [lonelyKillNoneAux]
      rw [SAAlgComb.eval_add, SAAlgComb.eval_add, lonelyAxComb_eval, lonelyAxComb_eval,
        lonelyTotPos_eval, lonelyNoSelf_eval, SAAlgComb.eval_sumList, List.map_map]
      rcases lonelyFoldrJunta_eval_spec ρ x with h0 | ⟨h1, hmem⟩
      · have hzero : ∀ c ∈ ((List.finRange (2 * n + 1)).map
            ((fun c : SAAlgComb (lonelySAAxioms n) => c.eval x) ∘ fun w =>
              if hsw : s = w then SAAlgComb.zero (lonelySAAxioms n)
              else match ρ.lookup w with
                | none => SAAlgComb.zero (lonelySAAxioms n)
                | some u_w => if huw : u_w = s then SAAlgComb.zero (lonelySAAxioms n)
                  else lonelyKillEdge J s w u_w hsw huw)), c = 0 := by
          intro c hc
          obtain ⟨w, _, rfl⟩ := List.mem_map.mp hc
          dsimp only [Function.comp_def]
          split_ifs with hsw
          · exact SAAlgComb.eval_zero _ _
          · cases hlw : ρ.lookup w with
            | none => exact SAAlgComb.eval_zero _ _
            | some u_w =>
              dsimp only; split_ifs with huws
              · exact SAAlgComb.eval_zero _ _
              · rw [lonelyKillEdge_eval hsw huws (fun h => by rw [h0] at h; cases h)]
                rw [h0]; simp
        rw [List.sum_eq_zero hzero]
        rw [h0]; simp
      · have hmap_eq : ((List.finRange (2 * n + 1)).map
            ((fun c : SAAlgComb (lonelySAAxioms n) => c.eval x) ∘ fun w =>
              if hsw : s = w then SAAlgComb.zero (lonelySAAxioms n)
              else match ρ.lookup w with
                | none => SAAlgComb.zero (lonelySAAxioms n)
                | some u_w => if huw : u_w = s then SAAlgComb.zero (lonelySAAxioms n)
                  else lonelyKillEdge J s w u_w hsw huw)).sum =
            ((List.finRange (2 * n + 1)).map fun w =>
              if w = s then (0 : Int) else -(if x (lonelyVar n s w) then (1 : Int) else 0)).sum := by
          congr 1; apply List.map_congr_left; intro w _
          dsimp only [Function.comp_def]
          by_cases hsw : s = w
          · have hws : w = s := hsw.symm
            split_ifs
            exact SAAlgComb.eval_zero _ _
          · have hws : w ≠ s := fun h => hsw h.symm
            obtain ⟨u_w, hlu, huws⟩ := hw_lookup w hws
            simp only [hsw, ↓reduceDIte, hlu, huws, hws, ↓reduceIte]
            rw [lonelyKillEdge_eval hsw huws (fun _ => hmem (w, u_w) (mem_of_lookup_some hlu))]
            rw [h1, Int.one_mul]
        have htot_split : ((List.finRange (2 * n + 1)).map fun w =>
            if x (lonelyVar n s w) then (1 : Int) else 0).sum =
            (if x (lonelyVar n s s) then (1 : Int) else 0) +
            ((List.finRange (2 * n + 1)).map fun w =>
              if w = s then 0 else if x (lonelyVar n s w) then (1 : Int) else 0).sum := by
          have h1s : ∀ (l : List (Fin (2 * n + 1))), l.Nodup → s ∈ l →
              (l.map fun w => if x (lonelyVar n s w) then (1 : Int) else 0).sum =
                (if x (lonelyVar n s s) then (1 : Int) else 0) +
                (l.map fun w => if w = s then 0 else if x (lonelyVar n s w) then (1 : Int) else 0).sum := by
            intro l hl hsl
            induction l with
            | nil => cases hsl
            | cons a rest ihl =>
              rcases List.nodup_cons.mp hl with ⟨ha, hrnd⟩
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hsl with rfl | hsr
              · have hcongr : (rest.map fun w => if x (lonelyVar n s w) then (1 : Int) else 0).sum =
                    (rest.map fun w => if w = s then 0 else
                      if x (lonelyVar n s w) then (1 : Int) else 0).sum := by
                  congr 1; apply List.map_congr_left; intro w hw
                  have hne : w ≠ s := fun h => ha (h ▸ hw)
                  simp [hne]
                rw [show (if s = s then (0 : Int) else
                    if x (lonelyVar n s s) = true then 1 else 0) = 0 from ite_eq_left_iff.mpr (fun h => absurd rfl h)]
                rw [Int.zero_add, hcongr]
              · have hne : a ≠ s := fun h => ha (h ▸ hsr)
                rw [ihl hrnd hsr]; simp [hne]; omega
          exact h1s (List.finRange (2 * n + 1)) (List.nodup_finRange _) (List.mem_finRange s)
        have hneg_sum : ((List.finRange (2 * n + 1)).map fun w =>
            if w = s then (0 : Int) else -(if x (lonelyVar n s w) then (1 : Int) else 0)).sum =
            -((List.finRange (2 * n + 1)).map fun w =>
              if w = s then (0 : Int) else if x (lonelyVar n s w) then (1 : Int) else 0).sum := by
          clear hmap_eq htot_split hw_lookup
          induction (List.finRange (2 * n + 1)) with
          | nil => simp
          | cons w rest ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            by_cases hw : w = s
            · simp [hw]
            · simp [hw]; ring
        rw [hmap_eq, hneg_sum, htot_split]
        rw [h1]; ring

private theorem lonelyPartSum {n : Nat} (u : Fin (2 * n + 1)) (x : Assignment (lonelyVarCount n)) :
    (lonelyTotPos n u).eval x =
      ((List.finRange (2 * n + 1)).map fun v =>
        (JuntaTerm.ofLit ⟨lonelyVar n u v, true⟩).toMLPoly.eval x).sum - 1 := by
  rw [lonelyTotPos_eval]
  congr 1; congr 1; apply List.map_congr_left; intro v _
  rw [lonely_var_bool_eval]

private theorem lonelyPartSumNeg {n : Nat} (u : Fin (2 * n + 1)) (x : Assignment (lonelyVarCount n)) :
    (lonelyTotNeg n u).eval x =
      1 - ((List.finRange (2 * n + 1)).map fun v =>
        (JuntaTerm.ofLit ⟨lonelyVar n u v, true⟩).toMLPoly.eval x).sum := by
  rw [lonelyTotNeg_eval]
  congr 2; apply List.map_congr_left; intro v _
  rw [lonely_var_bool_eval]

/-- Choice-free `SAQueryDomain` for `lonelyProblem n` with `NoJunta`. -/
def lonelySAQueryDomain (n : Nat) : SAQueryDomain (lonelySAAxioms n) (lonelyProblem n) where
  ansList := List.finRange (2 * n + 1)
  ansComplete := List.mem_finRange
  litJunta u v := JuntaTerm.ofLit ⟨lonelyVar n u v, true⟩
  litDeg _ _ := Nat.le_refl 1
  partPos u := lonelyAxComb n (JuntaTerm.one _) (lonelyTotPos n u) (lonelyTotPos_mem n u)
  partPosDeg u := lonelyAxComb_degBound _ _ (by simp [JuntaTerm.deg_one])
  partPos_eq u x := by
    rw [lonelyAxComb_eval, JuntaTerm.toMLPoly_one, MLPoly.eval_one, Int.one_mul]
    exact lonelyPartSum u x
  partNeg u := lonelyAxComb n (JuntaTerm.one _) (lonelyTotNeg n u) (lonelyTotNeg_mem n u)
  partNegDeg u := lonelyAxComb_degBound _ _ (by simp [JuntaTerm.deg_one])
  partNeg_eq u x := by
    rw [lonelyAxComb_eval, JuntaTerm.toMLPoly_one, MLPoly.eval_one, Int.one_mul]
    exact lonelyPartSumNeg u x
  conflictNeg J u v₁ v₂ hne := lonelyConflictNeg n J u v₁ v₂ hne
  conflictNegDeg J u v₁ v₂ hne := lonelyConflictNeg_deg J u v₁ v₂ hne
  conflictNeg_eq := lonelyConflictNeg_eval
  extendTotal ρ hnd := by
    let ρ' : List (Fin (2 * n + 1) × Fin (2 * n + 1)) := ρ
    have hnd' : NodupKeys ρ' := hnd
    exact ⟨fun (u : Fin (2 * n + 1)) => (ρ'.lookup u).getD 0, fun p hp => by
      have hp' : p ∈ ρ' := hp
      dsimp only
      rw [lookup_eq_some_of_mem hnd' hp']
      rfl⟩
  pathKills ρ s hnd hv :=
    let res := lonelyPathKillsAux n ρ s hnd hv
    ⟨res.1, res.2.1, res.2.2.2⟩

/-- `lonelySAQueryDomain n` uses zero pure conical junta terms (`NoJunta`). -/
theorem lonelySAQueryDomain_noJunta (n : Nat) : (lonelySAQueryDomain n).NoJunta where
  partPos_jw u := lonelyAxComb_jw _ (lonelyTotPos_mem n u)
  partNeg_jw u := lonelyAxComb_jw _ (lonelyTotNeg_mem n u)
  conflictNeg_jw _J u _v₁ _v₂ hne := lonelyAxComb_jw _ (lonelyAtMostOne_mem n u hne)
  pathKills_jw ρ s hnd hv := (lonelyPathKillsAux n ρ s hnd hv).2.2.1

/-! ## Section 2: `Ω(n)` Sherali–Adams Lower Bound on `Lonely n` via Partial Matchings -/

/-- Double factorial `(2n) * (2n - 2) * ... * (2n - 2(k - 1))` counting extensions of a
partial matching on `Fin (2 * n + 1)`. -/
def fallingEven (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => fallingEven n k * (2 * n - 2 * k)

private theorem fallingEven_pos {n k : Nat} (hk : k ≤ n) : 0 < fallingEven n k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    dsimp only [fallingEven]
    exact Nat.mul_pos (ih (Nat.le_of_succ_le hk)) (by omega)

private def ordPair {V : Nat} (a b : Fin V) : Fin V × Fin V :=
  if a.val ≤ b.val then (a, b) else (b, a)

private theorem ordPair_symm {V : Nat} (a b : Fin V) : ordPair a b = ordPair b a := by
  by_cases h : a.val = b.val
  · have : a = b := Fin.ext h; subst this; rfl
  · dsimp only [ordPair]
    by_cases h1 : a.val ≤ b.val
    · have h2 : ¬ b.val ≤ a.val := by omega
      simp [h1, h2]
    · have h2 : b.val ≤ a.val := by omega
      simp [h1, h2]

private def edgeHits {V : Nat} (u : Fin V) (e : Fin V × Fin V) : Bool :=
  decide (e.1 = u ∨ e.2 = u)

private def vertsMatched {V : Nat} (M : List (Fin V × Fin V)) (u : Fin V) : Bool :=
  M.any (edgeHits u)

private theorem vertsMatched_cons {V : Nat} (e : Fin V × Fin V) (M : List (Fin V × Fin V))
    (u : Fin V) :
    vertsMatched (e :: M) u = (edgeHits u e || vertsMatched M u) := rfl

private theorem vertsMatched_append {V : Nat} (M₁ M₂ : List (Fin V × Fin V)) (u : Fin V) :
    vertsMatched (M₁ ++ M₂) u = (vertsMatched M₁ u || vertsMatched M₂ u) := by
  dsimp only [vertsMatched]; rw [List.any_append]

private def pairDisjoint {V : Nat} (e₁ e₂ : Fin V × Fin V) : Prop :=
  e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

private def ValidPM {V : Nat} (M : List (Fin V × Fin V)) : Prop :=
  (∀ e ∈ M, e.1.val < e.2.val) ∧ M.Pairwise pairDisjoint

private theorem pairDisjoint_symm {V : Nat} {e₁ e₂ : Fin V × Fin V}
    (h : pairDisjoint e₁ e₂) : pairDisjoint e₂ e₁ :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

private theorem validPM_pairwise_ne {V : Nat} {req : List (Fin V × Fin V)} (hV : ValidPM req) :
    ∀ e₁ ∈ req, ∀ e₂ ∈ req, e₁ ≠ e₂ → pairDisjoint e₁ e₂ := by
  induction req with
  | nil => intro _ h; cases h
  | cons z zs ih =>
    intro e₁ h1 e₂ h2 hne
    obtain ⟨hz, hzp⟩ := List.pairwise_cons.mp hV.2
    rcases List.mem_cons.mp h1 with rfl | h1r <;> rcases List.mem_cons.mp h2 with rfl | h2r
    · exact False.elim (hne rfl)
    · exact hz e₂ h2r
    · exact pairDisjoint_symm (hz e₁ h1r)
    · exact ih ⟨fun w hw => hV.1 w (List.mem_cons_of_mem _ hw), hzp⟩ e₁ h1r e₂ h2r hne

private theorem nodup_mem_erase_iff {α : Type*} [BEq α] [LawfulBEq α] {a x : α} :
    ∀ {xs : List α}, xs.Nodup → (x ∈ xs.erase a ↔ x ≠ a ∧ x ∈ xs)
  | [], _ => by simp
  | y :: rest, hnd => by
    obtain ⟨hyn, hr⟩ := List.nodup_cons.mp hnd
    by_cases hy : y = a
    · subst hy
      have hyb : (y == y) = true := beq_self_eq_true y
      simp only [List.erase_cons, hyb, ↓reduceIte, List.mem_cons]
      exact ⟨fun h => ⟨fun hxy => hyn (hxy ▸ h), Or.inr h⟩,
        fun ⟨hne, h⟩ => h.resolve_left hne⟩
    · have hy' : (y == a) = false := beq_false_of_ne hy
      have ih := nodup_mem_erase_iff hr (a := a) (x := x)
      simp only [List.erase_cons, hy', Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      exact ⟨fun h => h.elim (fun hxy => ⟨hxy ▸ hy, Or.inl hxy⟩) fun ⟨hne, hr'⟩ => ⟨hne, Or.inr hr'⟩,
        fun ⟨hne, h⟩ => h.elim Or.inl fun hr' => Or.inr ⟨hne, hr'⟩⟩

private theorem pairDisjoint_of_not_vertsMatched {V : Nat} {M : List (Fin V × Fin V)}
    {u w : Fin V} (_hne : u ≠ w) (hu : vertsMatched M u = false) (hw : vertsMatched M w = false) :
    ∀ e ∈ M, pairDisjoint (ordPair u w) e := by
  intro e he
  have h1 : edgeHits u e = false := Bool.eq_false_iff.mpr ((List.any_eq_false.mp hu) e he)
  have h2 : edgeHits w e = false := Bool.eq_false_iff.mpr ((List.any_eq_false.mp hw) e he)
  have hu1 : u ≠ e.1 := fun h => by simp [edgeHits, h] at h1
  have hu2 : u ≠ e.2 := fun h => by simp [edgeHits, h] at h1
  have hw1 : w ≠ e.1 := fun h => by simp [edgeHits, h] at h2
  have hw2 : w ≠ e.2 := fun h => by simp [edgeHits, h] at h2
  dsimp only [ordPair]
  split_ifs
  · exact ⟨hu1, hu2, hw1, hw2⟩
  · exact ⟨hw1, hw2, hu1, hu2⟩

private theorem ordPair_lt {V : Nat} {u w : Fin V} (hne : u ≠ w) :
    (ordPair u w).1.val < (ordPair u w).2.val := by
  dsimp only [ordPair]
  have hv : u.val ≠ w.val := fun h => hne (Fin.ext h)
  split_ifs with h
  · exact Nat.lt_of_le_of_ne h hv
  · exact Nat.lt_of_not_le h

private theorem validPM_cons {V : Nat} {M : List (Fin V × Fin V)} {u w : Fin V}
    (hM : ValidPM M) (hne : u ≠ w) (hu : vertsMatched M u = false) (hw : vertsMatched M w = false) :
    ValidPM (ordPair u w :: M) := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | hm
    · exact ordPair_lt hne
    · exact hM.1 e hm
  · exact List.pairwise_cons.mpr ⟨pairDisjoint_of_not_vertsMatched hne hu hw, hM.2⟩

private theorem validPM_erase {V : Nat} [DecidableEq (Fin V × Fin V)]
    {M : List (Fin V × Fin V)} (hM : ValidPM M) (e₀ : Fin V × Fin V) :
    ValidPM (M.erase e₀) :=
  ⟨fun e he => hM.1 e (List.mem_of_mem_erase he), hM.2.sublist List.erase_sublist⟩

private theorem validPM_eq_of_hit {V : Nat} {M : List (Fin V × Fin V)} (hM : ValidPM M)
    {e₁ e₂ : Fin V × Fin V} (h1 : e₁ ∈ M) (h2 : e₂ ∈ M) {u : Fin V}
    (hu1 : edgeHits u e₁ = true) (hu2 : edgeHits u e₂ = true) : e₁ = e₂ := by
  by_contra hne
  have hd : pairDisjoint e₁ e₂ := by
    induction M with
    | nil => cases h1
    | cons a rest ih =>
      obtain ⟨ha, hpr⟩ := List.pairwise_cons.mp hM.2
      rcases List.mem_cons.mp h1 with rfl | h1r <;> rcases List.mem_cons.mp h2 with rfl | h2r
      · exact False.elim (hne rfl)
      · exact ha e₂ h2r
      · exact pairDisjoint_symm (ha e₁ h1r)
      · exact ih ⟨fun e he => hM.1 e (List.mem_cons_of_mem _ he), hpr⟩ h1r h2r
  rcases of_decide_eq_true hu1 with he1 | he1 <;> rcases of_decide_eq_true hu2 with he2 | he2
  · exact hd.1 (he1.trans he2.symm)
  · exact hd.2.1 (he1.trans he2.symm)
  · exact hd.2.2.1 (he1.trans he2.symm)
  · exact hd.2.2.2 (he1.trans he2.symm)

private theorem validPM_nodup {V : Nat} {M : List (Fin V × Fin V)} (hM : ValidPM M) : M.Nodup := by
  induction M with
  | nil => exact List.nodup_nil
  | cons e rest ih =>
    obtain ⟨ha, hpr⟩ := List.pairwise_cons.mp hM.2
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih ⟨fun x hx => hM.1 x (List.mem_cons_of_mem _ hx), hpr⟩⟩
    exact (ha e hmem).1 rfl

private theorem validPM_matched_card {V : Nat} {M : List (Fin V × Fin V)} (hM : ValidPM M) :
    ((List.finRange V).filter fun w => vertsMatched M w).length = 2 * M.length := by
  have hnodup : ∀ {l : List (Fin V × Fin V)}, ValidPM l →
      (l.flatMap fun e => [e.1, e.2]).Nodup ∧
        ∀ w, w ∈ l.flatMap (fun e => [e.1, e.2]) ↔ vertsMatched l w = true := by
    intro l hl
    induction l with
    | nil => simp [vertsMatched]
    | cons e rest ih =>
      obtain ⟨hlt, hpr⟩ := hl
      obtain ⟨ha, hrp⟩ := List.pairwise_cons.mp hpr
      obtain ⟨ihnd, ihmem⟩ := ih ⟨fun x hx => hlt x (List.mem_cons_of_mem _ hx), hrp⟩
      have he12 : e.1 ≠ e.2 := by
        have hlt0 := hlt e List.mem_cons_self
        exact fun h => Nat.ne_of_lt hlt0 (congrArg Fin.val h)
      have hn1 : e.1 ∉ rest.flatMap (fun x => [x.1, x.2]) := by
        intro hm
        obtain ⟨x, hx, hxw⟩ := List.mem_flatMap.mp hm
        have hdx : e.1 ≠ x.1 ∧ e.1 ≠ x.2 ∧ e.2 ≠ x.1 ∧ e.2 ≠ x.2 := ha x hx
        rcases List.mem_cons.mp hxw with h | h
        · exact hdx.1 h
        · exact hdx.2.1 (List.mem_singleton.mp h)
      have hn2 : e.2 ∉ rest.flatMap (fun x => [x.1, x.2]) := by
        intro hm
        obtain ⟨x, hx, hxw⟩ := List.mem_flatMap.mp hm
        have hdx : e.1 ≠ x.1 ∧ e.1 ≠ x.2 ∧ e.2 ≠ x.1 ∧ e.2 ≠ x.2 := ha x hx
        rcases List.mem_cons.mp hxw with h | h
        · exact hdx.2.2.1 h
        · exact hdx.2.2.2 (List.mem_singleton.mp h)
      refine ⟨?_, fun w => ?_⟩
      · simp only [List.flatMap_cons, List.cons_append, List.nil_append]
        exact List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_cons.mp h with h' | h'
          · exact he12 h'
          · exact hn1 h', List.nodup_cons.mpr ⟨hn2, ihnd⟩⟩
      · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons,
          vertsMatched_cons, Bool.or_eq_true, edgeHits, decide_eq_true_eq, ihmem w]
        tauto
  obtain ⟨hnd_flat, hmem_flat⟩ := hnodup hM
  have hperm : ((List.finRange V).filter fun w => vertsMatched M w).Perm
      (M.flatMap fun e => [e.1, e.2]) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange V).filter _) hnd_flat).mpr fun w => ?_
    simp [List.mem_filter, List.mem_finRange, hmem_flat]
  rw [hperm.length_eq]
  clear hnd_flat hmem_flat hperm
  induction M with
  | nil => simp
  | cons e rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
    rw [ih ⟨fun x hx => hM.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hM.2).2⟩]
    omega

private theorem filter_avail_length {V : Nat} {M : List (Fin V × Fin V)} (hM : ValidPM M)
    {u : Fin V} (hu : vertsMatched M u = false) :
    ((List.finRange V).filter fun w => decide (w ≠ u) && !vertsMatched M w).length =
      V - 1 - 2 * M.length := by
  have h1 : ((List.finRange V).filter fun w => decide (w ≠ u) && !vertsMatched M w).length +
      ((List.finRange V).filter fun w => !(decide (w ≠ u) && !vertsMatched M w)).length = V := by
    have hsplit : ∀ (xs : List (Fin V)) (p : Fin V → Bool),
        (xs.filter p).length + (xs.filter fun a => !p a).length = xs.length := by
      intro xs p
      induction xs with
      | nil => simp
      | cons x rest ih =>
        rw [List.filter_cons, List.filter_cons]
        cases p x <;> simp <;> omega
    simpa [List.length_finRange] using hsplit (List.finRange V) (fun w => decide (w ≠ u) && !vertsMatched M w)
  have h2 : ((List.finRange V).filter fun w => !(decide (w ≠ u) && !vertsMatched M w)).length =
      1 + 2 * M.length := by
    have heq : (List.finRange V).filter (fun w => !(decide (w ≠ u) && !vertsMatched M w)) =
        (List.finRange V).filter (fun w => decide (w = u) || vertsMatched M w) := by
      congr 1; funext w; cases vertsMatched M w <;> by_cases hw : w = u <;> simp [hw]
    rw [heq]
    have hcons : ((List.finRange V).filter fun w => decide (w = u) || vertsMatched M w).Perm
        (u :: (List.finRange V).filter fun w => vertsMatched M w) := by
      refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange V).filter _) ?_).mpr fun w => ?_
      · exact List.nodup_cons.mpr ⟨by simp [List.mem_filter, hu], (List.nodup_finRange V).filter _⟩
      · simp only [List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true, decide_eq_true_eq,
          List.mem_cons]
    rw [hcons.length_eq, List.length_cons, validPM_matched_card hM]
    rw [Nat.add_comm]
  omega

private def coverMatchings (V : Nat) :
    List (Fin V × Fin V) → List (Fin V) → List (List (Fin V × Fin V))
  | M, [] => [M]
  | M, u :: rest =>
    if vertsMatched M u then coverMatchings V M rest
    else
      ((List.finRange V).filter fun w => decide (w ≠ u) && !vertsMatched M w).flatMap fun w =>
        coverMatchings V (ordPair u w :: M) rest

private theorem coverMatchings_mem_spec {V : Nat} :
    ∀ (P : List (Fin V)) (M M' : List (Fin V × Fin V)),
      ValidPM M → M' ∈ coverMatchings V M P →
      ValidPM M' ∧ (∀ e ∈ M, e ∈ M') ∧ ∀ u ∈ P, vertsMatched M' u = true := by
  intro P
  induction P with
  | nil =>
    intro M M' hM hmem
    simp only [coverMatchings, List.mem_singleton] at hmem
    subst hmem
    exact ⟨hM, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons u rest ih =>
    intro M M' hM hmem
    dsimp only [coverMatchings] at hmem
    split_ifs at hmem with hu
    · obtain ⟨hV, hsub, hcov⟩ := ih M M' hM hmem
      refine ⟨hV, hsub, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzr
      · exact (List.any_eq_true.mpr (let ⟨e, he, hee⟩ := List.any_eq_true.mp hu; ⟨e, hsub _ he, hee⟩))
      · exact hcov z hzr
    · obtain ⟨w, hw, hmem_w⟩ := List.mem_flatMap.mp hmem
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hw
      have huF : vertsMatched M u = false := Bool.eq_false_of_not_eq_true hu
      have hM1 := validPM_cons hM hw.2.1.symm huF hw.2.2
      obtain ⟨hV, hsub, hcov⟩ := ih (ordPair u w :: M) M' hM1 hmem_w
      refine ⟨hV, fun e he => hsub _ (List.mem_cons_of_mem _ he), fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzr
      · have he_hit : edgeHits z (ordPair z w) = true := by
          dsimp only [edgeHits, ordPair]; split_ifs <;> simp
        exact List.any_eq_true.mpr ⟨ordPair z w, hsub _ List.mem_cons_self, he_hit⟩
      · exact hcov z hzr

private theorem coverMatchings_weight_sum {n : Nat} :
    ∀ (P : List (Fin (2 * n + 1))) (M : List (Fin (2 * n + 1) × Fin (2 * n + 1))),
      ValidPM M → P.Nodup →
      M.length + (P.filter fun u => !vertsMatched M u).length ≤ n →
      ratSum (coverMatchings (2 * n + 1) M P) (fun M' => (1 : ℚ) / (fallingEven n M'.length : ℚ)) =
        (1 : ℚ) / (fallingEven n M.length : ℚ) := by
  intro P
  induction P with
  | nil =>
    intro M _ _ _
    simp [coverMatchings]
  | cons u rest ih =>
    intro M hM hnd hbound
    obtain ⟨huni, hrnd⟩ := List.nodup_cons.mp hnd
    dsimp only [coverMatchings]
    by_cases hu : vertsMatched M u = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hu h)]
      have hbound' : M.length + (rest.filter fun z => !vertsMatched M z).length ≤ n := by
        simp only [List.filter_cons, hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbound
        exact hbound
      exact ih M hM hrnd hbound'
    · have huF : vertsMatched M u = false := Bool.eq_false_of_not_eq_true hu
      rw [ite_eq_right_iff.mpr (fun h => absurd h hu)]
      have hfilter_cons : (u :: rest |>.filter fun z => !vertsMatched M z).length =
          1 + (rest.filter fun z => !vertsMatched M z).length := by
        simp [huF]; omega
      have hM_lt : M.length < n := by omega
      have hstep_pos : 0 < 2 * n - 2 * M.length := by omega
      rw [ratSum_flatMap]
      have hinner : ∀ w ∈ (List.finRange (2 * n + 1)).filter
            (fun w => decide (w ≠ u) && !vertsMatched M w),
          ratSum (coverMatchings (2 * n + 1) (ordPair u w :: M) rest)
            (fun M' => (1 : ℚ) / (fallingEven n M'.length : ℚ)) =
            (1 : ℚ) / (fallingEven n (M.length + 1) : ℚ) := by
        intro w hw
        have hwc := (List.mem_filter.mp hw).2
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hwc
        have hM1 := validPM_cons hM hwc.1.symm huF hwc.2
        have hfilt_le : (rest.filter fun z => !vertsMatched (ordPair u w :: M) z).length ≤
            (rest.filter fun z => !vertsMatched M z).length :=
          filter_le_of_imp rest fun z hz => by
            cases hm : vertsMatched M z with
            | false => rfl
            | true =>
              have hz1 : vertsMatched (ordPair u w :: M) z = true := by
                rw [vertsMatched_cons, hm, Bool.or_true]
              simp [hz1] at hz
        exact ih (ordPair u w :: M) hM1 hrnd (by simp only [List.length_cons]; omega)
      rw [ratSum_congr hinner, ratSum_const, filter_avail_length hM huF]
      have hlen_eq : 2 * n + 1 - 1 - 2 * M.length = 2 * n - 2 * M.length := by omega
      rw [hlen_eq]
      dsimp only [fallingEven]
      have hp1 : (fallingEven n M.length : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (fallingEven_pos (Nat.le_of_lt hM_lt)))
      have hp2 : ((2 * n - 2 * M.length : Nat) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hstep_pos)
      rw [Nat.cast_mul]
      field_simp [hp1, hp2]

private theorem uncov_req_le {V n : Nat}
    {P : List (Fin V)} (_hnd : P.Nodup) (hlen : P.length ≤ n)
    (req : List (Fin V × Fin V)) (hValid : ValidPM req)
    (hreq_in : ∀ e ∈ req, e.1 ∈ P ∨ e.2 ∈ P) :
    req.length + (P.filter fun u => !vertsMatched [] u && !vertsMatched req u).length ≤ n := by
  have hun : req.length ≤ (P.filter fun u => vertsMatched req u).length := by
    have hsub : req.map (fun e => if e.1 ∈ P then e.1 else e.2) ⊆
        P.filter (fun u => vertsMatched req u) := by
      intro u hu
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
      refine List.mem_filter.mpr ⟨?_, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩
      · rcases hreq_in e he with h1 | h2
        · simp [h1]
        · split_ifs with h1 <;> [exact h1; exact h2]
      · dsimp only [edgeHits]; split_ifs <;> simp
    have hnd_map : (req.map fun e => if e.1 ∈ P then e.1 else e.2).Nodup := by
      clear hsub hlen hreq_in
      induction req with
      | nil => exact List.nodup_nil
      | cons e rest ih =>
        obtain ⟨ha, hrp⟩ := List.pairwise_cons.mp hValid.2
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih ⟨fun x hx => hValid.1 x (List.mem_cons_of_mem _ hx), hrp⟩⟩
        obtain ⟨e', he', heq⟩ := List.mem_map.mp hm
        have hd := ha e' he'
        by_cases h1 : e'.1 ∈ P <;> by_cases h2 : e.1 ∈ P <;> simp [h1, h2] at heq
        · exact hd.1 heq.symm
        · exact hd.2.2.1 heq.symm
        · exact hd.2.1 heq.symm
        · exact hd.2.2.2 heq.symm
    have hle := nodup_length_le_of_subset _ _ hnd_map hsub
    simpa [List.length_map] using hle
  have hsplit : (P.filter fun u => !vertsMatched [] u && !vertsMatched req u).length +
      (P.filter fun u => vertsMatched req u).length = P.length := by
    clear hun hreq_in hValid hlen _hnd
    induction P with
    | nil => simp
    | cons u rest ih =>
      simp only [List.filter_cons, List.length_cons]
      have hz : vertsMatched [] u = false := rfl
      cases h2 : vertsMatched req u
      · simp only [hz, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.false_eq_true, List.length_cons]
        rw [← ih]; omega
      · simp only [hz, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        rw [← ih]; omega
  omega

private theorem coverMatchings_filter_weight_sum {n : Nat} :
    ∀ (P : List (Fin (2 * n + 1)))
      (M req : List (Fin (2 * n + 1) × Fin (2 * n + 1))),
      ValidPM (M ++ req) → P.Nodup →
      (∀ e ∈ req, e.1 ∈ P ∨ e.2 ∈ P) →
      M.length + req.length +
        (P.filter fun u => !vertsMatched M u && !vertsMatched req u).length ≤ n →
      ratSum (coverMatchings (2 * n + 1) M P)
        (fun M' => if req.all (fun e => decide (e ∈ M')) then
          (1 : ℚ) / (fallingEven n M'.length : ℚ) else 0) =
        (1 : ℚ) / (fallingEven n (M.length + req.length) : ℚ) := by
  intro P
  induction P with
  | nil =>
    intro M req _ _ hreq_in _
    have hnil : req = [] := by
      cases req with
      | nil => rfl
      | cons e _ => cases hreq_in e List.mem_cons_self <;> cases ‹_ ∈ []›
    subst hnil
    simp [coverMatchings]
  | cons u rest ih =>
    intro M req hValid hnd hreq_in hbound
    obtain ⟨huni, hrnd⟩ := List.nodup_cons.mp hnd
    have hM_valid : ValidPM M :=
      ⟨fun e he => hValid.1 e (List.mem_append_left _ he),
       hValid.2.sublist (List.sublist_append_left M req)⟩
    have hreq_valid : ValidPM req :=
      ⟨fun e he => hValid.1 e (List.mem_append_right _ he),
       hValid.2.sublist (List.sublist_append_right M req)⟩
    have hdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ req, pairDisjoint e₁ e₂ := fun e₁ h1 e₂ h2 => by
      have hp := hValid.2
      rw [List.pairwise_append] at hp
      exact hp.2.2 e₁ h1 e₂ h2
    dsimp only [coverMatchings]
    by_cases huM : vertsMatched M u = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd huM h)]
      have huReq : vertsMatched req u = false := by
        by_contra htr
        obtain ⟨e₁, h1, eh1⟩ := List.any_eq_true.mp huM
        obtain ⟨e₂, h2, eh2⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false htr)
        have hd := hdisj e₁ h1 e₂ h2
        rcases of_decide_eq_true eh1 with h | h <;> rcases of_decide_eq_true eh2 with h' | h'
        · exact hd.1 (h.trans h'.symm)
        · exact hd.2.1 (h.trans h'.symm)
        · exact hd.2.2.1 (h.trans h'.symm)
        · exact hd.2.2.2 (h.trans h'.symm)
      have hreq_rest : ∀ e ∈ req, e.1 ∈ rest ∨ e.2 ∈ rest := fun e he => by
        rcases hreq_in e he with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | hr
          · have hfl := (List.any_eq_false.mp huReq) e he
            simp [edgeHits] at hfl
          · exact Or.inl hr
        · rcases List.mem_cons.mp h2 with rfl | hr
          · have hfl := (List.any_eq_false.mp huReq) e he
            simp [edgeHits] at hfl
          · exact Or.inr hr
      have hbound' : M.length + req.length +
          (rest.filter fun z => !vertsMatched M z && !vertsMatched req z).length ≤ n := by
        simp only [List.filter_cons, huM, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hbound
        exact hbound
      exact ih M req hValid hrnd hreq_rest hbound'
    · have huMF : vertsMatched M u = false := Bool.eq_false_of_not_eq_true huM
      rw [ite_eq_right_iff.mpr (fun h => absurd h huM)]
      by_cases huReq : vertsMatched req u = true
      · obtain ⟨e₀, he₀_mem, he₀_hit⟩ := List.any_eq_true.mp huReq
        have he₀_lt := hreq_valid.1 e₀ he₀_mem
        have hv₀ : ∃ v₀, v₀ ≠ u ∧ ordPair u v₀ = e₀ := by
          rcases of_decide_eq_true he₀_hit with h1 | h2
          · refine ⟨e₀.2, fun h => Nat.ne_of_lt he₀_lt (congrArg Fin.val (h1.trans h.symm)), ?_⟩
            dsimp only [ordPair]; rw [← h1, ite_eq_left_iff.mpr (fun h => absurd (le_of_lt he₀_lt) h)]
          · refine ⟨e₀.1, fun h => Nat.ne_of_lt he₀_lt (congrArg Fin.val (h.trans h2.symm)), ?_⟩
            dsimp only [ordPair]; rw [← h2]
            have hng : ¬ (e₀.2.val ≤ e₀.1.val) := by omega
            simp [hng]
        obtain ⟨v₀, hv₀_ne, hv₀_ord⟩ := hv₀
        have hv₀_notM : vertsMatched M v₀ = false := by
          by_contra htr
          obtain ⟨e₁, h1, eh1⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false htr)
          have hd := hdisj e₁ h1 e₀ he₀_mem
          have hv_hit : e₀.1 = v₀ ∨ e₀.2 = v₀ := by
            rw [← hv₀_ord]; dsimp only [ordPair]; split_ifs <;> simp
          rcases of_decide_eq_true eh1 with h | h <;> rcases hv_hit with h' | h'
          · exact hd.1 (h.trans h'.symm)
          · exact hd.2.1 (h.trans h'.symm)
          · exact hd.2.2.1 (h.trans h'.symm)
          · exact hd.2.2.2 (h.trans h'.symm)
        have hperm_hit : ∀ w ∈ (List.finRange (2 * n + 1)).filter
            (fun w => decide (w ≠ u) && !vertsMatched M w),
            w ≠ v₀ →
            ratSum (coverMatchings (2 * n + 1) (ordPair u w :: M) rest)
              (fun M' => if req.all (fun e => decide (e ∈ M')) then
                (1 : ℚ) / (fallingEven n M'.length : ℚ) else 0) = 0 := by
          intro w hw hne
          have hwc := (List.mem_filter.mp hw).2
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hwc
          have hM1 := validPM_cons hM_valid hwc.1.symm huMF hwc.2
          refine ratSum_eq_zero_of_all fun M' hM' => ?_
          obtain ⟨hVM', hsubM', _⟩ := coverMatchings_mem_spec rest (ordPair u w :: M) M' hM1 hM'
          by_cases hreq : req.all (fun e => decide (e ∈ M')) = true
          · exfalso
            have he₀M' : e₀ ∈ M' := of_decide_eq_true (List.all_eq_true.mp hreq e₀ he₀_mem)
            have huwM' : ordPair u w ∈ M' := hsubM' _ List.mem_cons_self
            have hhit1 : edgeHits u (ordPair u w) = true := by
              dsimp only [edgeHits, ordPair]; split_ifs <;> simp
            have heq := validPM_eq_of_hit hVM' huwM' he₀M' hhit1 he₀_hit
            rw [← hv₀_ord] at heq
            have hne_pair : ordPair u w ≠ ordPair u v₀ := by
              intro heq'
              have hw1 : edgeHits w (ordPair u v₀) = true := by
                rw [← heq']; dsimp only [edgeHits, ordPair]; split_ifs <;> simp
              dsimp only [edgeHits, ordPair] at hw1
              split_ifs at hw1
              · rcases of_decide_eq_true hw1 with h | h <;> [exact hwc.1 h.symm; exact hne h.symm]
              · rcases of_decide_eq_true hw1 with h | h <;> [exact hne h.symm; exact hwc.1 h.symm]
            exact hne_pair heq
          · simp [hreq]
        have hv₀_mem : v₀ ∈ (List.finRange (2 * n + 1)).filter
            (fun w => decide (w ≠ u) && !vertsMatched M w) :=
          List.mem_filter.mpr ⟨List.mem_finRange v₀,
            by simp [hv₀_ne, hv₀_notM]⟩
        rw [ratSum_flatMap]
        rw [ratSum_single ((List.nodup_finRange _).filter _) hv₀_mem hperm_hit]
        rw [hv₀_ord]
        let req' := req.erase e₀
        have hValid' : ValidPM ((e₀ :: M) ++ req') := by
          have he₀_nin_M : e₀ ∉ M := fun h => (hdisj e₀ h e₀ he₀_mem).1 rfl
          refine ⟨fun x hx => ?_, List.pairwise_cons.mpr ⟨?_, ?_⟩⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact he₀_lt
            · rcases List.mem_append.mp hx' with h1 | h2
              · exact hM_valid.1 x h1
              · exact hreq_valid.1 x (List.mem_of_mem_erase h2)
          · intro y hy
            rcases List.mem_append.mp hy with h1 | h2
            · exact pairDisjoint_symm (hdisj y h1 e₀ he₀_mem)
            · have hy_mem : y ∈ req := List.mem_of_mem_erase h2
              have h2e : y ∈ req.erase e₀ := h2
              have hy_ne : y ≠ e₀ := ((nodup_mem_erase_iff (validPM_nodup hreq_valid)).mp h2e).1
              exact validPM_pairwise_ne hreq_valid e₀ he₀_mem y hy_mem hy_ne.symm
          · change List.Pairwise pairDisjoint (M ++ req')
            rw [List.pairwise_append]
            exact ⟨hM_valid.2, hreq_valid.2.sublist List.erase_sublist,
              fun a ha b hb => hdisj a ha b (List.mem_of_mem_erase hb)⟩
        have hreq_rest : ∀ e ∈ req', e.1 ∈ rest ∨ e.2 ∈ rest := fun e he => by
          have he_mem : e ∈ req := List.mem_of_mem_erase he
          have hee : e ∈ req.erase e₀ := he
          have he_ne : e ≠ e₀ := ((nodup_mem_erase_iff (validPM_nodup hreq_valid)).mp hee).1
          have he_not_u : edgeHits u e = false := by
            by_contra htr
            have := validPM_eq_of_hit hreq_valid he_mem he₀_mem (Bool.eq_true_of_not_eq_false htr) he₀_hit
            exact he_ne this
          rcases hreq_in e he_mem with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | hr
            · simp [edgeHits] at he_not_u
            · exact Or.inl hr
          · rcases List.mem_cons.mp h2 with rfl | hr
            · simp [edgeHits] at he_not_u
            · exact Or.inr hr
        have hlen_eq : (e₀ :: M).length + req'.length = M.length + req.length := by
          simp only [List.length_cons, req', List.length_erase_of_mem he₀_mem]
          have hpos : 0 < req.length := List.length_pos_of_mem he₀_mem
          omega
        have hfilt_le : (rest.filter fun z => !vertsMatched (e₀ :: M) z && !vertsMatched req' z).length ≤
            ((u :: rest).filter fun z => !vertsMatched M z && !vertsMatched req z).length := by
          have hsub_f : (rest.filter fun z => !vertsMatched (e₀ :: M) z && !vertsMatched req' z) ⊆
              (u :: rest).filter fun z => !vertsMatched M z && !vertsMatched req z := by
            intro z hz
            obtain ⟨hzr, hzc⟩ := List.mem_filter.mp hz
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hzc
            refine List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hzr, ?_⟩
            have hzM : vertsMatched M z = false := by
              cases hm : vertsMatched M z
              · rfl
              · have : vertsMatched (e₀ :: M) z = true := by rw [vertsMatched_cons, hm, Bool.or_true]
                rw [this] at hzc; cases hzc.1
            have hzReq : vertsMatched req z = false := by
              by_contra htr
              obtain ⟨e₁, h1, eh1⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false htr)
              by_cases heq1 : e₁ = e₀
              · subst e₁
                have : vertsMatched (e₀ :: M) z = true := by rw [vertsMatched_cons, eh1, Bool.true_or]
                rw [this] at hzc; cases hzc.1
              · have h1' : e₁ ∈ req' :=
                  show e₁ ∈ req.erase e₀ from (nodup_mem_erase_iff (validPM_nodup hreq_valid)).mpr ⟨heq1, h1⟩
                have : vertsMatched req' z = true := List.any_eq_true.mpr ⟨e₁, h1', eh1⟩
                rw [this] at hzc; cases hzc.2
            simp [hzM, hzReq]
          exact nodup_length_le_of_subset _ _ (hrnd.filter _) hsub_f
        have hcongr_sum : ratSum (coverMatchings (2 * n + 1) (e₀ :: M) rest)
            (fun M' => if req.all (fun e => decide (e ∈ M')) then
              (1 : ℚ) / (fallingEven n M'.length : ℚ) else 0) =
            ratSum (coverMatchings (2 * n + 1) (e₀ :: M) rest)
              (fun M' => if req'.all (fun e => decide (e ∈ M')) then
                (1 : ℚ) / (fallingEven n M'.length : ℚ) else 0) := by
          refine ratSum_congr fun M' hM' => ?_
          have hM1 := validPM_cons hM_valid hv₀_ne.symm huMF hv₀_notM
          rw [hv₀_ord] at hM1
          have he₀M' : e₀ ∈ M' :=
            (coverMatchings_mem_spec rest (e₀ :: M) M' hM1 hM').2.1 e₀ List.mem_cons_self
          have heqv : req.all (fun e => decide (e ∈ M')) = req'.all (fun e => decide (e ∈ M')) := by
            cases h1 : req.all (fun e => decide (e ∈ M')) with
            | true =>
              symm; exact List.all_eq_true.mpr fun e he =>
                List.all_eq_true.mp h1 e (List.mem_of_mem_erase he)
            | false =>
              cases h2 : req'.all (fun e => decide (e ∈ M')) with
              | false => rfl
              | true =>
                exfalso
                have hall : req.all (fun e => decide (e ∈ M')) = true :=
                  List.all_eq_true.mpr fun e he => by
                    by_cases heq : e = e₀
                    · subst e; exact decide_eq_true he₀M'
                    · exact List.all_eq_true.mp h2 e
                        (show e ∈ req' from (nodup_mem_erase_iff (validPM_nodup hreq_valid)).mpr ⟨heq, he⟩)
                rw [hall] at h1; cases h1
          rw [heqv]
        rw [hcongr_sum, ih (e₀ :: M) req' hValid' hrnd hreq_rest (by omega), hlen_eq]
      · have huReqF : vertsMatched req u = false := Bool.eq_false_of_not_eq_true huReq
        have hreq_rest : ∀ e ∈ req, e.1 ∈ rest ∨ e.2 ∈ rest := fun e he => by
          have he_not_u : edgeHits u e = false := Bool.eq_false_iff.mpr ((List.any_eq_false.mp huReqF) e he)
          rcases hreq_in e he with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | hr
            · simp [edgeHits] at he_not_u
            · exact Or.inl hr
          · rcases List.mem_cons.mp h2 with rfl | hr
            · simp [edgeHits] at he_not_u
            · exact Or.inr hr
        have hfilt_cons : ((u :: rest).filter fun z => !vertsMatched M z && !vertsMatched req z).length =
            1 + (rest.filter fun z => !vertsMatched M z && !vertsMatched req z).length := by
          simp [huMF, huReqF]; omega
        have htot_lt : M.length + req.length < n := by omega
        have hstep_pos : 0 < 2 * n - 2 * (M.length + req.length) := by omega
        rw [ratSum_flatMap]
        have hsplit_sum : ratSum ((List.finRange (2 * n + 1)).filter
              (fun w => decide (w ≠ u) && !vertsMatched M w))
            (fun w => ratSum (coverMatchings (2 * n + 1) (ordPair u w :: M) rest)
              (fun M' => if req.all (fun e => decide (e ∈ M')) then
                (1 : ℚ) / (fallingEven n M'.length : ℚ) else 0)) =
            ratSum ((List.finRange (2 * n + 1)).filter
              (fun w => decide (w ≠ u) && !(vertsMatched (M ++ req) w)))
            (fun _ => (1 : ℚ) / (fallingEven n (M.length + req.length + 1) : ℚ)) := by
          have hsub_ext : ((List.finRange (2 * n + 1)).filter
                (fun w => decide (w ≠ u) && !(vertsMatched (M ++ req) w))).Perm
              (((List.finRange (2 * n + 1)).filter
                (fun w => decide (w ≠ u) && !vertsMatched M w)).filter
                (fun w => !vertsMatched req w)) := by
            refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
              (((List.nodup_finRange _).filter _).filter _)).mpr fun w => ?_
            simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
              decide_eq_true_eq, Bool.not_eq_true', vertsMatched_append, Bool.or_eq_false_iff]
            tauto
          have hpart := ratSum_filter_partition
            ((List.finRange (2 * n + 1)).filter (fun w => decide (w ≠ u) && !vertsMatched M w))
            (fun w => !vertsMatched req w)
            (fun w => ratSum (coverMatchings (2 * n + 1) (ordPair u w :: M) rest)
              (fun M' => if req.all (fun e => decide (e ∈ M')) then
                (1 : ℚ) / (fallingEven n M'.length : ℚ) else 0))
          have hbad0 : ratSum (((List.finRange (2 * n + 1)).filter
                (fun w => decide (w ≠ u) && !vertsMatched M w)).filter
                (fun w => !(!vertsMatched req w)))
              (fun w => ratSum (coverMatchings (2 * n + 1) (ordPair u w :: M) rest)
                (fun M' => if req.all (fun e => decide (e ∈ M')) then
                  (1 : ℚ) / (fallingEven n M'.length : ℚ) else 0)) = 0 := by
            refine ratSum_eq_zero_of_all fun w hw => ?_
            have hwf := List.mem_filter.mp hw
            have hwc := (List.mem_filter.mp hwf.1).2
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hwc
            have hwReq : vertsMatched req w = true := by simpa using hwf.2
            obtain ⟨e₀, he₀, eh₀⟩ := List.any_eq_true.mp hwReq
            have hM1 := validPM_cons hM_valid hwc.1.symm huMF hwc.2
            refine ratSum_eq_zero_of_all fun M' hM' => ?_
            obtain ⟨hVM', hsubM', _⟩ := coverMatchings_mem_spec rest (ordPair u w :: M) M' hM1 hM'
            by_cases hreq : req.all (fun e => decide (e ∈ M')) = true
            · exfalso
              have he₀M' : e₀ ∈ M' := of_decide_eq_true (List.all_eq_true.mp hreq e₀ he₀)
              have huwM' : ordPair u w ∈ M' := hsubM' _ List.mem_cons_self
              have hhitw : edgeHits w (ordPair u w) = true := by
                dsimp only [edgeHits, ordPair]; split_ifs <;> simp
              have heq := validPM_eq_of_hit hVM' huwM' he₀M' hhitw eh₀
              have hhit_u : edgeHits u (ordPair u w) = true := by
                dsimp only [edgeHits, ordPair]; split_ifs <;> simp
              rw [heq] at hhit_u
              have : vertsMatched req u = true := List.any_eq_true.mpr ⟨e₀, he₀, hhit_u⟩
              rw [this] at huReqF; cases huReqF
            · simp [hreq]
          rw [hpart, hbad0, add_zero, ratSum_perm hsub_ext]
          refine ratSum_congr fun w hw => ?_
          have hwf := List.mem_filter.mp hw
          have hwc := (List.mem_filter.mp hwf.1).2
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hwc
          have hwReqF : vertsMatched req w = false := by simpa using hwf.2
          have hValid1 : ValidPM ((ordPair u w :: M) ++ req) := by
            refine ⟨fun e he => ?_, List.pairwise_cons.mpr ⟨?_, hValid.2⟩⟩
            · rcases List.mem_cons.mp he with rfl | he'
              · exact ordPair_lt hwc.1.symm
              · exact hValid.1 e he'
            · intro e he
              have he_not_u : vertsMatched (M ++ req) u = false := by
                rw [vertsMatched_append, huMF, huReqF]; rfl
              have he_not_w : vertsMatched (M ++ req) w = false := by
                rw [vertsMatched_append, hwc.2, hwReqF]; rfl
              exact pairDisjoint_of_not_vertsMatched hwc.1.symm he_not_u he_not_w e he
          have hfilt_le : (rest.filter fun z => !vertsMatched (ordPair u w :: M) z && !vertsMatched req z).length ≤
              (rest.filter fun z => !vertsMatched M z && !vertsMatched req z).length :=
            filter_le_of_imp rest fun z hz => by
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz ⊢
              refine ⟨?_, hz.2⟩
              cases hm : vertsMatched M z with
              | false => rfl
              | true =>
                have hz1 : vertsMatched (ordPair u w :: M) z = true := by
                  rw [vertsMatched_cons, hm, Bool.or_true]
                rw [hz1] at hz; cases hz.1
          have hlen_eq : (ordPair u w :: M).length + req.length = M.length + req.length + 1 := by
            simp only [List.length_cons]; omega
          rw [← hlen_eq]
          exact ih (ordPair u w :: M) req hValid1 hrnd hreq_rest (by omega)
        rw [hsplit_sum, ratSum_const]
        have huMR : vertsMatched (M ++ req) u = false := by
          rw [vertsMatched_append, huMF, huReqF]; rfl
        rw [filter_avail_length hValid huMR, List.length_append]
        have hlen_eq : 2 * n + 1 - 1 - 2 * (M.length + req.length) = 2 * n - 2 * (M.length + req.length) := by
          omega
        rw [hlen_eq]
        dsimp only [fallingEven]
        have hp1 : (fallingEven n (M.length + req.length) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (fallingEven_pos (Nat.le_of_lt htot_lt)))
        have hp2 : ((2 * n - 2 * (M.length + req.length) : Nat) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt hstep_pos)
        rw [Nat.cast_mul]
        field_simp [hp1, hp2]

private def buildValidPM? {V : Nat} :
    List (Fin V × Fin V) → List (Fin V × Fin V) → Option (List (Fin V × Fin V))
  | [], acc => some acc
  | (u, v) :: rest, acc =>
    if u = v then none
    else
      let p := ordPair u v
      if p ∈ acc then buildValidPM? rest acc
      else if vertsMatched acc u || vertsMatched acc v then none
      else buildValidPM? rest (p :: acc)

private theorem buildValidPM?_acc_subset {V : Nat} :
    ∀ (ps acc req : List (Fin V × Fin V)),
      buildValidPM? ps acc = some req → acc ⊆ req := by
  intro ps
  induction ps with
  | nil =>
    intro acc req hsome; simp only [buildValidPM?, Option.some.injEq] at hsome; subst hsome; exact .refl _
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    intro acc req hsome
    dsimp only [buildValidPM?] at hsome
    by_cases huv : u = v
    · rw [ite_eq_left_iff.mpr fun h => absurd huv h] at hsome; cases hsome
    · rw [ite_eq_right_iff.mpr fun h => absurd h huv] at hsome
      by_cases hp : ordPair u v ∈ acc
      · rw [ite_eq_left_iff.mpr fun h => absurd hp h] at hsome; exact ih acc req hsome
      · rw [ite_eq_right_iff.mpr fun h => absurd h hp] at hsome
        by_cases hhit : (vertsMatched acc u || vertsMatched acc v) = true
        · rw [ite_eq_left_iff.mpr fun h => absurd hhit h] at hsome; cases hsome
        · rw [ite_eq_right_iff.mpr fun h => absurd h hhit] at hsome
          exact List.Subset.trans (List.subset_cons_self _ _) (ih _ req hsome)

private theorem buildValidPM?_some_spec {V : Nat} :
    ∀ (ps acc req : List (Fin V × Fin V)),
      ValidPM acc → buildValidPM? ps acc = some req →
      ValidPM req ∧
      (∀ e ∈ req, e ∈ acc ∨ ∃ uv ∈ ps, e = ordPair uv.1 uv.2) ∧
      ∀ M' : List (Fin V × Fin V), ValidPM M' → (∀ e ∈ acc, e ∈ M') →
        ((∀ uv ∈ ps, uv.1 ≠ uv.2 ∧ ordPair uv.1 uv.2 ∈ M') ↔ ∀ e ∈ req, e ∈ M') := by
  intro ps
  induction ps with
  | nil =>
    intro acc req hAcc hsome
    simp only [buildValidPM?, Option.some.injEq] at hsome
    subst hsome
    exact ⟨hAcc, fun _ h => Or.inl h, fun _ _ hsub => ⟨fun _ => hsub, fun _ _ h => nomatch h⟩⟩
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    intro acc req hAcc hsome
    dsimp only [buildValidPM?] at hsome
    by_cases huv : u = v
    · rw [ite_eq_left_iff.mpr fun h => absurd huv h] at hsome; cases hsome
    · rw [ite_eq_right_iff.mpr fun h => absurd h huv] at hsome
      let p := ordPair u v
      by_cases hp : p ∈ acc
      · change (if p ∈ acc then buildValidPM? rest acc else _) = some req at hsome
        rw [ite_eq_left_iff.mpr fun h => absurd hp h] at hsome
        obtain ⟨hV, hsrc, hiff⟩ := ih acc req hAcc hsome
        refine ⟨hV, fun e he => ?_, fun M' hM' hsub => ?_⟩
        · rcases hsrc e he with h1 | ⟨uv', huv', heq⟩
          · exact Or.inl h1
          · exact Or.inr ⟨uv', List.mem_cons_of_mem _ huv', heq⟩
        · have heq := hiff M' hM' hsub
          constructor
          · intro hall
            exact heq.mp fun uv' huv' => hall uv' (List.mem_cons_of_mem _ huv')
          · intro hreq uv' huv'
            rcases List.mem_cons.mp huv' with rfl | hrest
            · exact ⟨huv, hsub p hp⟩
            · exact (heq.mpr hreq) uv' hrest
      · change (if p ∈ acc then buildValidPM? rest acc else _) = some req at hsome
        rw [ite_eq_right_iff.mpr fun h => absurd h hp] at hsome
        by_cases hhit : (vertsMatched acc u || vertsMatched acc v) = true
        · change (if (vertsMatched acc u || vertsMatched acc v) = true then none else _) = some req at hsome
          rw [ite_eq_left_iff.mpr fun h => absurd hhit h] at hsome; cases hsome
        · have hhitF : vertsMatched acc u = false ∧ vertsMatched acc v = false := by
            have := Bool.eq_false_of_not_eq_true hhit
            exact Bool.or_eq_false_iff.mp this
          change (if (vertsMatched acc u || vertsMatched acc v) = true then none else _) = some req at hsome
          rw [ite_eq_right_iff.mpr fun h => absurd h hhit] at hsome
          have hAcc1 := validPM_cons hAcc huv hhitF.1 hhitF.2
          obtain ⟨hV, hsrc, hiff⟩ := ih (p :: acc) req hAcc1 hsome
          have hsub_req := buildValidPM?_acc_subset rest (p :: acc) req hsome
          refine ⟨hV, fun e he => ?_, fun M' hM' hsub => ?_⟩
          · rcases hsrc e he with h1 | ⟨uv', huv', heq⟩
            · rcases List.mem_cons.mp h1 with rfl | h1'
              · exact Or.inr ⟨(u, v), List.mem_cons_self, rfl⟩
              · exact Or.inl h1'
            · exact Or.inr ⟨uv', List.mem_cons_of_mem _ huv', heq⟩
          · constructor
            · intro hall
              have hpM' : p ∈ M' := (hall (u, v) List.mem_cons_self).2
              have hsub1 : ∀ e ∈ p :: acc, e ∈ M' := fun e he => by
                rcases List.mem_cons.mp he with rfl | he'
                · exact hpM'
                · exact hsub e he'
              exact (hiff M' hM' hsub1).mp fun uv' huv' => hall uv' (List.mem_cons_of_mem _ huv')
            · intro hreq uv' huv'
              have hpM' : p ∈ M' := hreq p (hsub_req List.mem_cons_self)
              have hsub1 : ∀ e ∈ p :: acc, e ∈ M' := fun e he => by
                rcases List.mem_cons.mp he with rfl | he'
                · exact hpM'
                · exact hsub e he'
              rcases List.mem_cons.mp huv' with rfl | hrest
              · exact ⟨huv, hpM'⟩
              · exact ((hiff M' hM' hsub1).mpr hreq) uv' hrest

private theorem list_sum_ite_eq_one {α : Type*} [DecidableEq α] :
    ∀ (xs : List α), xs.Nodup → ∀ a ∈ xs, (xs.map fun x => if x = a then (1 : Int) else 0).sum = 1
  | [], _, _, ha => nomatch ha
  | x :: rest, hnd, a, ha => by
    obtain ⟨hx, hr⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | har
    · have hz : (rest.map fun y => if y = a then (1 : Int) else 0).sum = 0 :=
        List.sum_eq_zero fun c hc => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
          have hne : y ≠ a := fun h => hx (h ▸ hy)
          simp [hne]
      simp [hz]
    · have hne : x ≠ a := fun h => hx (h ▸ har)
      simp [hne, list_sum_ite_eq_one rest hr a har]

private theorem buildValidPM?_none_spec {V : Nat} :
    ∀ (ps acc : List (Fin V × Fin V)),
      ValidPM acc → buildValidPM? ps acc = none →
      ∀ M' : List (Fin V × Fin V), ValidPM M' → (∀ e ∈ acc, e ∈ M') →
        ¬ (∀ uv ∈ ps, uv.1 ≠ uv.2 ∧ ordPair uv.1 uv.2 ∈ M') := by
  intro ps
  induction ps with
  | nil =>
    intro acc _ hnone; cases hnone
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    intro acc hAcc hnone M' hM' hsub hall
    dsimp only [buildValidPM?] at hnone
    by_cases huv : u = v
    · exact (hall (u, v) List.mem_cons_self).1 huv
    · rw [ite_eq_right_iff.mpr fun h => absurd h huv] at hnone
      let p := ordPair u v
      by_cases hp : p ∈ acc
      · change (if p ∈ acc then buildValidPM? rest acc else _) = none at hnone
        rw [ite_eq_left_iff.mpr fun h => absurd hp h] at hnone
        exact ih acc hAcc hnone M' hM' hsub fun uv' huv' => hall uv' (List.mem_cons_of_mem _ huv')
      · change (if p ∈ acc then buildValidPM? rest acc else _) = none at hnone
        rw [ite_eq_right_iff.mpr fun h => absurd h hp] at hnone
        by_cases hhit : (vertsMatched acc u || vertsMatched acc v) = true
        · have hpM' : p ∈ M' := (hall (u, v) List.mem_cons_self).2
          rcases Bool.or_eq_true_iff.mp hhit with hu | hv
          · obtain ⟨e, he, eh⟩ := List.any_eq_true.mp hu
            have heM' := hsub e he
            have hp_hit : edgeHits u p = true := by dsimp only [p, edgeHits, ordPair]; split_ifs <;> simp
            exact hp ((validPM_eq_of_hit hM' hpM' heM' hp_hit eh) ▸ he)
          · obtain ⟨e, he, eh⟩ := List.any_eq_true.mp hv
            have heM' := hsub e he
            have hp_hit : edgeHits v p = true := by dsimp only [p, edgeHits, ordPair]; split_ifs <;> simp
            exact hp ((validPM_eq_of_hit hM' hpM' heM' hp_hit eh) ▸ he)
        · have hhitF : vertsMatched acc u = false ∧ vertsMatched acc v = false := by
            have := Bool.eq_false_of_not_eq_true hhit
            exact Bool.or_eq_false_iff.mp this
          change (if (vertsMatched acc u || vertsMatched acc v) = true then none else _) = none at hnone
          rw [ite_eq_right_iff.mpr fun h => absurd h hhit] at hnone
          have hAcc1 := validPM_cons hAcc huv hhitF.1 hhitF.2
          have hpM' : p ∈ M' := (hall (u, v) List.mem_cons_self).2
          have hsub1 : ∀ e ∈ p :: acc, e ∈ M' := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact hpM'
            · exact hsub e he'
          exact ih (p :: acc) hAcc1 hnone M' hM' hsub1 fun uv' huv' => hall uv' (List.mem_cons_of_mem _ huv')

private def matchAssign (n : Nat) (M : List (Fin (2 * n + 1) × Fin (2 * n + 1))) :
    Assignment (lonelyVarCount n) :=
  fun w =>
    let uv := decodeLonelyVar n w
    decide (uv.1 ≠ uv.2 ∧ ordPair uv.1 uv.2 ∈ M)

private theorem matchAssign_eval_monomial {n : Nat}
    {M : List (Fin (2 * n + 1) × Fin (2 * n + 1))} (_hM : ValidPM M)
    (m : Monomial (lonelyVarCount n)) :
    (m.eval (matchAssign n M) = true) ↔
      ∀ uv ∈ m.vars.map (decodeLonelyVar n), uv.1 ≠ uv.2 ∧ ordPair uv.1 uv.2 ∈ M := by
  dsimp only [Monomial.eval, matchAssign]
  rw [List.all_eq_true]
  constructor
  · intro h uv huv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp huv
    exact of_decide_eq_true (h w hw)
  · intro h w hw
    exact decide_eq_true (h (decodeLonelyVar n w) (List.mem_map.mpr ⟨w, hw, rfl⟩))

private def lonelyMonoMoment (n : Nat) (m : Monomial (lonelyVarCount n)) : ℚ :=
  match buildValidPM? (m.vars.map (decodeLonelyVar n)) [] with
  | none => 0
  | some req => (1 : ℚ) / (fallingEven n req.length : ℚ)

private theorem lonelyMonoMoment_consistent {n : Nat}
    {P : List (Fin (2 * n + 1))} (hnd : P.Nodup) (hlen : P.length ≤ n)
    (m : Monomial (lonelyVarCount n))
    (hdom : ∀ w ∈ m.vars, (decodeLonelyVar n w).1 ∈ P) :
    lonelyMonoMoment n m =
      ratSum (coverMatchings (2 * n + 1) [] P)
        (fun M => if m.eval (matchAssign n M) then (1 : ℚ) / (fallingEven n M.length : ℚ) else 0) := by
  have hvalidNil : ValidPM ([] : List (Fin (2 * n + 1) × Fin (2 * n + 1))) :=
    ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩
  unfold lonelyMonoMoment
  cases hb : buildValidPM? (m.vars.map (decodeLonelyVar n)) [] with
  | none =>
    symm
    refine ratSum_eq_zero_of_all fun M hM => ?_
    obtain ⟨hVM, _, _⟩ := coverMatchings_mem_spec P [] M hvalidNil hM
    cases hm : m.eval (matchAssign n M) with
    | false => simp
    | true =>
      exfalso
      have hbad := buildValidPM?_none_spec (m.vars.map (decodeLonelyVar n)) [] hvalidNil hb M hVM
        (fun _ h => nomatch h)
      exact hbad ((matchAssign_eval_monomial hVM m).mp hm)
  | some req =>
    obtain ⟨hVreq, hsrc, hiff⟩ := buildValidPM?_some_spec (m.vars.map (decodeLonelyVar n)) [] req hvalidNil hb
    have hcongr : ratSum (coverMatchings (2 * n + 1) [] P)
        (fun M => if m.eval (matchAssign n M) then (1 : ℚ) / (fallingEven n M.length : ℚ) else 0) =
        ratSum (coverMatchings (2 * n + 1) [] P)
          (fun M => if req.all (fun e => decide (e ∈ M)) then
            (1 : ℚ) / (fallingEven n M.length : ℚ) else 0) := by
      refine ratSum_congr fun M hM => ?_
      obtain ⟨hVM, _, _⟩ := coverMatchings_mem_spec P [] M hvalidNil hM
      have heqv : (m.eval (matchAssign n M) = true) ↔ (req.all (fun e => decide (e ∈ M)) = true) := by
        rw [matchAssign_eval_monomial hVM m, hiff M hVM (fun _ h => nomatch h), List.all_eq_true]
        exact ⟨fun h e he => decide_eq_true (h e he), fun h e he => of_decide_eq_true (h e he)⟩
      by_cases hm : m.eval (matchAssign n M) = true
      · simp [hm, heqv.mp hm]
      · have hrF : req.all (fun e => decide (e ∈ M)) = false := by
          cases hr : req.all (fun e => decide (e ∈ M))
          · rfl
          · exact False.elim (hm (heqv.mpr hr))
        simp [hm, hrF]
    have hreq_in : ∀ e ∈ req, e.1 ∈ P ∨ e.2 ∈ P := fun e he => by
      rcases hsrc e he with h1 | ⟨uv, huv, rfl⟩
      · cases h1
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp huv
        have hwin := hdom w hw
        dsimp only [ordPair]; split_ifs <;> [exact Or.inl hwin; exact Or.inr hwin]
    have hbound := uncov_req_le hnd hlen req hVreq hreq_in
    rw [hcongr, coverMatchings_filter_weight_sum P [] req hVreq hnd hreq_in (by simpa using hbound),
      List.length_nil, Nat.zero_add]

private theorem lonelyEval_eq_expectation {n : Nat}
    {P : List (Fin (2 * n + 1))} (hnd : P.Nodup) (hlen : P.length ≤ n)
    {p : MLPoly (lonelyVarCount n)} (hvars : p.varsIn (fun w => (decodeLonelyVar n w).1 ∈ P)) :
    evalLinear (lonelyMonoMoment n) p =
      ratSum (coverMatchings (2 * n + 1) [] P)
        (fun M => (1 : ℚ) / (fallingEven n M.length : ℚ) * (p.eval (matchAssign n M) : ℚ)) := by
  dsimp only [evalLinear]
  have h1 : ratSum p.terms (fun mc => (mc.2 : ℚ) * lonelyMonoMoment n mc.1) =
      ratSum p.terms (fun mc =>
        ratSum (coverMatchings (2 * n + 1) [] P)
          (fun M => (1 : ℚ) / (fallingEven n M.length : ℚ) *
            (if mc.1.eval (matchAssign n M) then (mc.2 : ℚ) else 0))) := by
    refine ratSum_congr fun mc hmc => ?_
    rw [lonelyMonoMoment_consistent hnd hlen mc.1 (hvars mc hmc), ← ratSum_mul_left]
    refine ratSum_congr fun M _ => ?_
    cases mc.1.eval (matchAssign n M)
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
    · simp only [↓reduceIte]; ring
  rw [h1, ratSum_comm]
  refine ratSum_congr fun M _ => ?_
  rw [ratSum_mul_left]
  congr 1
  dsimp only [MLPoly.eval]
  rw [← ratSum_intCast]
  refine ratSum_congr fun mc _ => ?_
  cases mc.1.eval (matchAssign n M) <;> simp only [↓reduceIte, Bool.false_eq_true, Int.cast_zero]

private def lonelyJuntaML {N : Nat} (J : JuntaTerm N) : MLPoly N :=
  (dedupLits J.lits).foldr (fun l acc => (litPoly l).mul acc) (MLPoly.one N)

private theorem lonelyJuntaML_eval {N : Nat} (J : JuntaTerm N) (a : Assignment N) :
    (lonelyJuntaML J).eval a = J.toMLPoly.eval a := by
  have h1 : (lonelyJuntaML J).eval a = if (dedupLits J.lits).all (fun l => l.eval a) then 1 else 0 := by
    dsimp only [lonelyJuntaML]
    induction (dedupLits J.lits) with
    | nil => simp [MLPoly.eval_one]
    | cons l rest ih =>
      rw [List.foldr_cons, MLPoly.eval_mul, litPoly_eval, ih, List.all_cons]
      cases l.eval a <;> cases rest.all (fun l => l.eval a) <;> simp
  have hmem : (dedupLits J.lits).all (fun l => l.eval a) = J.evalBool a := by
    dsimp only [JuntaTerm.evalBool]
    cases h : J.lits.all (fun l => l.eval a) with
    | true => exact List.all_eq_true.mpr fun l hl => List.all_eq_true.mp h l (mem_dedupLits.mp hl)
    | false =>
      cases h2 : (dedupLits J.lits).all (fun l => l.eval a) with
      | false => rfl
      | true =>
        exfalso
        have ht : J.lits.all (fun l => l.eval a) = true :=
          List.all_eq_true.mpr fun l hl => List.all_eq_true.mp h2 l (mem_dedupLits.mpr hl)
        rw [ht] at h; cases h
  rw [h1, hmem, J.toMLPoly_eval]

private theorem lonelyJuntaML_varsIn {N B : Nat} (blockOf : Fin N → Fin B) (J : JuntaTerm N)
    (P : List (Fin B)) (hsub : ∀ l ∈ J.lits, blockOf l.var ∈ P) :
    (lonelyJuntaML J).varsIn (fun v => blockOf v ∈ P) := by
  dsimp only [lonelyJuntaML]
  have hls : ∀ ls : List (Lit N), (∀ l ∈ ls, blockOf l.var ∈ P) →
      (ls.foldr (fun l acc => (litPoly l).mul acc) (MLPoly.one N)).varsIn (fun v => blockOf v ∈ P) := by
    intro ls
    induction ls with
    | nil =>
      intro _ mc hmc v hv
      dsimp only [List.foldr_nil, MLPoly.one] at hmc
      obtain rfl := List.mem_singleton.mp hmc; cases hv
    | cons l rest ih =>
      intro hls mc hmc v hv
      dsimp only [List.foldr_cons, MLPoly.mul] at hmc
      obtain ⟨mc₁, hmc₁, hmap⟩ := List.mem_flatMap.mp hmc
      obtain ⟨mc₂, hmc₂, rfl⟩ := List.mem_map.mp hmap
      rcases (Monomial.mem_mul mc₁.1 mc₂.1 v).mp hv with hv1 | hv2
      · rcases l with ⟨w, (_ | _)⟩ <;> dsimp only [litPoly, MLPoly.var] at hmc₁
        · rcases List.mem_cons.mp hmc₁ with rfl | hr
          · cases hv1
          · obtain rfl := List.mem_singleton.mp hr
            simp only [Monomial.var, List.mem_singleton] at hv1
            subst hv1; exact hls _ List.mem_cons_self
        · obtain rfl := List.mem_singleton.mp hmc₁
          simp only [Monomial.var, List.mem_singleton] at hv1
          subst hv1; exact hls _ List.mem_cons_self
      · exact ih (fun x hx => hls x (List.mem_cons_of_mem _ hx)) mc₂ hmc₂ v hv2
  exact hls (dedupLits J.lits) fun l hl => hsub l (mem_dedupLits.mp hl)

private theorem lonelyAx_blocks_and_nonneg (n : Nat) (_hn : 1 ≤ n)
    {f : MLPoly (lonelyVarCount n)} (hf : f ∈ lonelySAAxioms n) :
    ∃ bs : List (Fin (2 * n + 1)), bs.length ≤ 2 ∧
      f.varsIn (fun w => (decodeLonelyVar n w).1 ∈ bs) ∧
      ∀ (P : List (Fin (2 * n + 1))), P.Nodup → P.length ≤ n →
        (∀ b ∈ bs, b ∈ P) →
        ∀ M ∈ coverMatchings (2 * n + 1) [] P, 0 ≤ f.eval (matchAssign n M) := by
  have hvalidNil : ValidPM ([] : List (Fin (2 * n + 1) × Fin (2 * n + 1))) :=
    ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩
  have hsum_one : ∀ (P : List (Fin (2 * n + 1))) (u : Fin (2 * n + 1)) (huP : u ∈ P)
      (M : List (Fin (2 * n + 1) × Fin (2 * n + 1))),
      M ∈ coverMatchings (2 * n + 1) [] P →
      ((List.finRange (2 * n + 1)).map fun v =>
        if matchAssign n M (lonelyVar n u v) then (1 : Int) else 0).sum = 1 := by
    intro P u huP M hM
    obtain ⟨hVM, _, hcov⟩ := coverMatchings_mem_spec P [] M hvalidNil hM
    obtain ⟨e₀, he₀, he₀_hit⟩ := List.any_eq_true.mp (hcov u huP)
    have he₀_lt := hVM.1 e₀ he₀
    have hv₀ : ∃ v₀, v₀ ≠ u ∧ ordPair u v₀ = e₀ := by
      rcases of_decide_eq_true he₀_hit with h1 | h2
      · refine ⟨e₀.2, fun h => Nat.ne_of_lt he₀_lt (congrArg Fin.val (h1.trans h.symm)), ?_⟩
        dsimp only [ordPair]; rw [← h1, ite_eq_left_iff.mpr (fun h => absurd (le_of_lt he₀_lt) h)]
      · refine ⟨e₀.1, fun h => Nat.ne_of_lt he₀_lt (congrArg Fin.val (h.trans h2.symm)), ?_⟩
        dsimp only [ordPair]; rw [← h2]
        have hng : ¬ (e₀.2.val ≤ e₀.1.val) := by omega
        simp [hng]
    obtain ⟨v₀, hv₀_ne, hv₀_ord⟩ := hv₀
    have hcongr : ((List.finRange (2 * n + 1)).map fun v =>
        if matchAssign n M (lonelyVar n u v) then (1 : Int) else 0) =
        (List.finRange (2 * n + 1)).map fun v => if v = v₀ then (1 : Int) else 0 := by
      congr 1; funext v
      dsimp only [matchAssign]
      simp only [decodeLonelyVar_lonelyVar]
      by_cases hvv₀ : v = v₀
      · subst hvv₀
        have : u ≠ v ∧ ordPair u v ∈ M := ⟨hv₀_ne.symm, hv₀_ord ▸ he₀⟩
        simp [this]
      · have hnot : ¬ (u ≠ v ∧ ordPair u v ∈ M) := by
          rintro ⟨huv, huvM⟩
          have hhit_u : edgeHits u (ordPair u v) = true := by
            dsimp only [edgeHits, ordPair]; split_ifs <;> simp
          have heq := validPM_eq_of_hit hVM huvM he₀ hhit_u he₀_hit
          rw [← hv₀_ord] at heq
          have hv_hit : edgeHits v (ordPair u v) = true := by
            dsimp only [edgeHits, ordPair]; split_ifs <;> simp
          rw [heq] at hv_hit
          rcases of_decide_eq_true hv_hit with h | h <;>
            dsimp only [ordPair] at h <;> split_ifs at h
          · exact huv h
          · exact hvv₀ h.symm
          · exact hvv₀ h.symm
          · exact huv h
        simp [hvv₀, hnot]
    rw [hcongr]
    exact list_sum_ite_eq_one (List.finRange (2 * n + 1)) (List.nodup_finRange _) v₀ (List.mem_finRange v₀)
  simp only [lonelySAAxioms, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    decide_eq_true_eq] at hf
  rcases hf with (((⟨u, _, rfl⟩ | ⟨u, _, rfl⟩) | ⟨u, _, rfl⟩) |
      ⟨u, _, v₁, _, v₂, ⟨_, hne⟩, rfl⟩) | ⟨u, _, v, ⟨_, _⟩, rfl⟩
  · refine ⟨[u], by simp, ?_, fun P _ _ hP M hM => ?_⟩
    · intro mc hmc w hw
      dsimp only [lonelyTotPos, MLPoly.add] at hmc
      rcases List.mem_append.mp hmc with h1 | h2
      · exact lonely_foldr_var_varsIn (P := fun x => (decodeLonelyVar n x).1 ∈ [u])
          (List.finRange (2 * n + 1)) (lonelyVar n u)
          (fun v _ => by simp only [decodeLonelyVar_lonelyVar, List.mem_singleton]) mc h1 w hw
      · obtain rfl := List.mem_singleton.mp h2; cases hw
    · rw [lonelyTotPos_eval, hsum_one P u (hP u List.mem_cons_self) M hM]; omega
  · refine ⟨[u], by simp, ?_, fun P _ _ hP M hM => ?_⟩
    · intro mc hmc w hw
      dsimp only [lonelyTotNeg, MLPoly.add, MLPoly.neg, MLPoly.scale] at hmc
      rcases List.mem_append.mp hmc with h1 | h2
      · obtain rfl := List.mem_singleton.mp h1; cases hw
      · by_cases hcz : (-1 : Int) = 0
        · omega
        · simp only [hcz, ↓reduceIte] at h2
          obtain ⟨mc₀, hmc₀, rfl⟩ := List.mem_map.mp h2
          exact lonely_foldr_var_varsIn (P := fun x => (decodeLonelyVar n x).1 ∈ [u])
            (List.finRange (2 * n + 1)) (lonelyVar n u)
            (fun v _ => by simp only [decodeLonelyVar_lonelyVar, List.mem_singleton]) mc₀ hmc₀ w hw
    · rw [lonelyTotNeg_eval, hsum_one P u (hP u List.mem_cons_self) M hM]; omega
  · refine ⟨[u], by simp, ?_, fun P _ _ hP M hM => ?_⟩
    · intro mc hmc w hw
      dsimp only [lonelyNoSelf, MLPoly.neg, MLPoly.scale, MLPoly.var] at hmc
      obtain rfl := List.mem_singleton.mp hmc
      simp only [Monomial.var, List.mem_singleton] at hw
      subst hw; simp only [decodeLonelyVar_lonelyVar, List.mem_singleton]
    · rw [lonelyNoSelf_eval]
      have hfalse : matchAssign n M (lonelyVar n u u) = false := by
        simp [matchAssign]
      simp [hfalse]
  · refine ⟨[u], by simp, ?_, fun P _ _ hP M hM => ?_⟩
    · intro mc hmc w hw
      dsimp only [lonelyAtMostOne, MLPoly.add, MLPoly.neg, MLPoly.scale, MLPoly.var, MLPoly.one] at hmc
      rcases List.mem_append.mp hmc with h1 | h2
      · obtain rfl := List.mem_singleton.mp h1; cases hw
      · rcases List.mem_append.mp h2 with h21 | h22
        · obtain rfl := List.mem_singleton.mp h21
          simp only [Monomial.var, List.mem_singleton] at hw
          subst hw; simp only [decodeLonelyVar_lonelyVar, List.mem_singleton]
        · obtain rfl := List.mem_singleton.mp h22
          simp only [Monomial.var, List.mem_singleton] at hw
          subst hw; simp only [decodeLonelyVar_lonelyVar, List.mem_singleton]
    · rw [lonelyAtMostOne_eval]
      obtain ⟨hVM, _, _⟩ := coverMatchings_mem_spec P [] M hvalidNil hM
      by_cases hb1 : matchAssign n M (lonelyVar n u v₁) = true
      · have hnot2 : matchAssign n M (lonelyVar n u v₂) = false := by
          by_contra htr
          have h1 := of_decide_eq_true (by simpa [matchAssign] using hb1)
          have h2 := of_decide_eq_true (by simpa [matchAssign] using Bool.eq_true_of_not_eq_false htr)
          have hhit1 : edgeHits u (ordPair u v₁) = true := by
            dsimp only [edgeHits, ordPair]; split_ifs <;> simp
          have hhit2 : edgeHits u (ordPair u v₂) = true := by
            dsimp only [edgeHits, ordPair]; split_ifs <;> simp
          have heq := validPM_eq_of_hit hVM h1.2 h2.2 hhit1 hhit2
          have hv2 : edgeHits v₂ (ordPair u v₁) = true := by
            rw [heq]; dsimp only [edgeHits, ordPair]; split_ifs <;> simp
          rcases of_decide_eq_true hv2 with h | h <;> dsimp only [ordPair] at h <;> split_ifs at h
          · exact h2.1 h
          · exact hne h
          · exact hne h
          · exact h2.1 h
        simp [hb1, hnot2]
      · have hb1F : matchAssign n M (lonelyVar n u v₁) = false := Bool.eq_false_of_not_eq_true hb1
        cases matchAssign n M (lonelyVar n u v₂) <;> simp [hb1F]
  · refine ⟨[u, v], by simp, ?_, fun P _ _ hP M hM => ?_⟩
    · intro mc hmc w hw
      dsimp only [lonelySym, MLPoly.add, MLPoly.neg, MLPoly.scale, MLPoly.var] at hmc
      rcases List.mem_append.mp hmc with h1 | h2
      · obtain rfl := List.mem_singleton.mp h1
        simp only [Monomial.var, List.mem_singleton] at hw
        subst hw; simp [decodeLonelyVar_lonelyVar]
      · obtain rfl := List.mem_singleton.mp h2
        simp only [Monomial.var, List.mem_singleton] at hw
        subst hw; simp [decodeLonelyVar_lonelyVar]
    · rw [lonelySym_eval]
      have heq : matchAssign n M (lonelyVar n v u) = matchAssign n M (lonelyVar n u v) := by
        simp only [matchAssign, decodeLonelyVar_lonelyVar, ordPair_symm v u, ne_comm]
      rw [heq]; omega

private theorem mlPoly_coeff_var_var {N : Nat} (u v : Fin N) :
    (MLPoly.var u).coeff (Monomial.var v) = if u = v then 1 else 0 := by
  dsimp only [MLPoly.var, MLPoly.coeff]
  rw [intSum_cons, intSum_nil, Int.add_zero]
  by_cases h : u = v
  · subst h; simp
  · have hm : Monomial.var u ≠ Monomial.var v := fun hm => by
      have hw := congrArg Monomial.vars hm
      simp only [Monomial.var, List.cons.injEq, and_true] at hw
      exact h hw
    simp [h, hm]

private theorem foldr_lonely_var_coeff_zero (n : Nat) (u : Fin (2 * n + 1)) :
    ∀ rest : List (Fin (2 * n + 1)), (0 : Fin (2 * n + 1)) ∉ rest →
      (rest.foldr (fun v acc => (MLPoly.var (lonelyVar n u v)).add acc)
        (MLPoly.zero (lonelyVarCount n))).coeff (Monomial.var (lonelyVar n u 0)) = 0
  | [], _ => rfl
  | x :: xs, hnotin => by
    rw [List.foldr_cons, MLPoly.coeff_add, mlPoly_coeff_var_var]
    have hx0 : lonelyVar n u x ≠ lonelyVar n u 0 := fun h =>
      hnotin ((lonelyVar_inj n h).2 ▸ List.mem_cons_self)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hx0), Int.zero_add]
    exact foldr_lonely_var_coeff_zero n u xs fun h => hnotin (List.mem_cons_of_mem _ h)

private theorem lonelySAAxiom_one_le_maxDeg {n : Nat} {f : MLPoly (lonelyVarCount n)}
    (hf : f ∈ lonelySAAxioms n) : 1 ≤ f.maxDeg := by
  have hfold_one : ∀ u : Fin (2 * n + 1),
      ((List.finRange (2 * n + 1)).foldr (fun v acc => (MLPoly.var (lonelyVar n u v)).add acc)
        (MLPoly.zero (lonelyVarCount n))).coeff (Monomial.var (lonelyVar n u 0)) = 1 := by
    intro u
    have hcoeff : ∀ (l : List (Fin (2 * n + 1))), l.Nodup → (0 : Fin (2 * n + 1)) ∈ l →
        (l.foldr (fun v acc => (MLPoly.var (lonelyVar n u v)).add acc)
          (MLPoly.zero (lonelyVarCount n))).coeff (Monomial.var (lonelyVar n u 0)) = 1 := by
      intro l hl h0
      induction l with
      | nil => cases h0
      | cons v rest ih =>
        rcases List.nodup_cons.mp hl with ⟨hvn, hrnd⟩
        rw [List.foldr_cons, MLPoly.coeff_add, mlPoly_coeff_var_var]
        rcases List.mem_cons.mp h0 with rfl | h0r
        · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), foldr_lonely_var_coeff_zero n u rest hvn]; rfl
        · have hne : lonelyVar n u v ≠ lonelyVar n u 0 := fun h => hvn ((lonelyVar_inj n h).2 ▸ h0r)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne), Int.zero_add]; exact ih hrnd h0r
    exact hcoeff (List.finRange (2 * n + 1)) (List.nodup_finRange _) (List.mem_finRange 0)
  have hone_ne : ∀ w : Fin (lonelyVarCount n), Monomial.one (lonelyVarCount n) ≠ Monomial.var w :=
    fun w h => by have := congrArg Monomial.deg h; simp at this
  simp only [lonelySAAxioms, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    decide_eq_true_eq] at hf
  rcases hf with (((⟨u, _, rfl⟩ | ⟨u, _, rfl⟩) | ⟨u, _, rfl⟩) |
      ⟨u, _, v₁, _, v₂, ⟨_, hne⟩, rfl⟩) | ⟨u, _, v, ⟨_, hne⟩, rfl⟩
  · have hnz : (lonelyTotPos n u).coeff (Monomial.var (lonelyVar n u 0)) ≠ 0 := by
      dsimp only [lonelyTotPos]
      rw [MLPoly.coeff_add, hfold_one u, MLPoly.coeff_const,
        ite_eq_right_iff.mpr (fun h => absurd h (hone_ne _))]
      omega
    exact le_trans (by simp : 1 ≤ (Monomial.var (lonelyVar n u 0)).deg)
      (MLPoly.deg_le_maxDeg_of_coeff_ne_zero (p := lonelyTotPos n u) hnz)
  · have hnz : (lonelyTotNeg n u).coeff (Monomial.var (lonelyVar n u 0)) ≠ 0 := by
      dsimp only [lonelyTotNeg]
      rw [MLPoly.coeff_add, MLPoly.coeff_neg, MLPoly.coeff_one, hfold_one u,
        ite_eq_right_iff.mpr (fun h => absurd h (hone_ne _))]
      omega
    exact le_trans (by simp : 1 ≤ (Monomial.var (lonelyVar n u 0)).deg)
      (MLPoly.deg_le_maxDeg_of_coeff_ne_zero (p := lonelyTotNeg n u) hnz)
  · have hnz : (lonelyNoSelf n u).coeff (Monomial.var (lonelyVar n u u)) ≠ 0 := by
      dsimp only [lonelyNoSelf]
      rw [MLPoly.coeff_neg, mlPoly_coeff_var_var, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      omega
    exact le_trans (by simp : 1 ≤ (Monomial.var (lonelyVar n u u)).deg)
      (MLPoly.deg_le_maxDeg_of_coeff_ne_zero (p := lonelyNoSelf n u) hnz)
  · have hnz : (lonelyAtMostOne n u v₁ v₂).coeff (Monomial.var (lonelyVar n u v₁)) ≠ 0 := by
      dsimp only [lonelyAtMostOne]
      rw [MLPoly.coeff_add, MLPoly.coeff_add, MLPoly.coeff_neg, MLPoly.coeff_neg, MLPoly.coeff_one,
        ite_eq_right_iff.mpr (fun h => absurd h (hone_ne _)), mlPoly_coeff_var_var,
        mlPoly_coeff_var_var, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have h2 : lonelyVar n u v₂ ≠ lonelyVar n u v₁ := fun h => hne (lonelyVar_inj n h).2.symm
      rw [ite_eq_right_iff.mpr (fun h => absurd h h2)]; omega
    exact le_trans (by simp : 1 ≤ (Monomial.var (lonelyVar n u v₁)).deg)
      (MLPoly.deg_le_maxDeg_of_coeff_ne_zero (p := lonelyAtMostOne n u v₁ v₂) hnz)
  · have hnz : (lonelySym n u v).coeff (Monomial.var (lonelyVar n v u)) ≠ 0 := by
      dsimp only [lonelySym]
      rw [MLPoly.coeff_add, MLPoly.coeff_neg, mlPoly_coeff_var_var, mlPoly_coeff_var_var,
        ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have h1 : lonelyVar n u v ≠ lonelyVar n v u := fun h => hne (lonelyVar_inj n h).1
      rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]; omega
    exact le_trans (by simp : 1 ≤ (Monomial.var (lonelyVar n v u)).deg)
      (MLPoly.deg_le_maxDeg_of_coeff_ne_zero (p := lonelySym n u v) hnz)

/-- **BCEIP Linear `Ω(n)` Sherali–Adams Lower Bound on `Lonely`:**
Every static `SAPolyProof (lonelySAAxioms n)` requires degree at least `n`. -/
theorem lonely_saPoly_degree_lower_bound_exact (n : Nat)
    (π : SAPolyProof (lonelySAAxioms n)) : n ≤ π.degree := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
    by_contra hlt
    have hdeg : π.degree ≤ m := by omega
    let n := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    let blockOf : Fin (lonelyVarCount n) → Fin (2 * n + 1) := fun w => (decodeLonelyVar n w).1
    have href := (MLPoly.equivBool_eq_true_iff _ _).mp π.refutes
    have hvalidNil : ValidPM ([] : List (Fin (2 * n + 1) × Fin (2 * n + 1))) :=
      ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩
    have heq_mono : ∀ p q : MLPoly (lonelyVarCount n), p.Equiv q →
        evalLinear (lonelyMonoMoment n) p = evalLinear (lonelyMonoMoment n) q :=
      fun _ _ hpq => evalLinear_eq_of_equiv (lonelyMonoMoment n) hpq
    have heval := heq_mono _ _ href
    have hnorm : evalLinear (lonelyMonoMoment n) (MLPoly.const (lonelyVarCount n) (-(π.denom : Int))) =
        -(π.denom : ℚ) := by
      rw [evalLinear_const]
      have hone : lonelyMonoMoment n (Monomial.one (lonelyVarCount n)) = 1 := by
        have hp1 := lonelyEval_eq_expectation (n := n) (P := []) List.nodup_nil (Nat.zero_le n)
          (fun mc hmc v hv => by
            change mc ∈ (MLPoly.one (lonelyVarCount n)).terms at hmc
            dsimp only [MLPoly.one] at hmc; obtain rfl := List.mem_singleton.mp hmc; cases hv)
        rw [evalLinear_one] at hp1
        rw [hp1]
        have h1 : ratSum (coverMatchings (2 * n + 1) [] [])
            (fun M => (1 : ℚ) / (fallingEven n M.length : ℚ) *
              ((MLPoly.one (lonelyVarCount n)).eval (matchAssign n M) : ℚ)) =
            ratSum (coverMatchings (2 * n + 1) [] [])
              (fun M => (1 : ℚ) / (fallingEven n M.length : ℚ)) :=
          ratSum_congr fun M _ => by rw [MLPoly.eval_one, Int.cast_one, mul_one]
        rw [h1, coverMatchings_weight_sum [] [] hvalidNil List.nodup_nil (by simp)]
        simp [fallingEven]
      rw [hone, mul_one, Int.cast_neg, Int.cast_natCast]
    rw [hnorm, evalLinear_add] at heval
    obtain ⟨hax_deg, hju_deg⟩ := (SAPolyProof.degree_le_iff π m).mp hdeg
    have hax_nn : 0 ≤ evalLinear (lonelyMonoMoment n) (π.axiomTerms.foldr
        (fun t acc => ((t.junta.toMLPoly.mul ((lonelySAAxioms n).getD t.axIdx
          (MLPoly.zero _))).scale t.coeff).add acc)
        (MLPoly.zero _)) := by
      suffices hs : ∀ (ts : List (SAPolyAxTerm (lonelyVarCount n))),
          (∀ t ∈ ts, decide (t.axIdx < (lonelySAAxioms n).length) = true) →
          (∀ t ∈ ts, t.junta.deg + ((lonelySAAxioms n).getD t.axIdx (MLPoly.zero _)).maxDeg ≤ m) →
          0 ≤ evalLinear (lonelyMonoMoment n) (ts.foldr
            (fun t acc => ((t.junta.toMLPoly.mul ((lonelySAAxioms n).getD t.axIdx
              (MLPoly.zero _))).scale t.coeff).add acc)
            (MLPoly.zero _)) from
        hs π.axiomTerms (List.all_eq_true.mp π.indices_valid) hax_deg
      intro ts
      induction ts with
      | nil => intro _ _; rw [List.foldr_nil, evalLinear_zero]
      | cons t rest ih =>
        intro hv hd
        rw [List.foldr_cons, evalLinear_add, evalLinear_scale]
        have hlt_idx : t.axIdx < (lonelySAAxioms n).length := of_decide_eq_true (hv t List.mem_cons_self)
        let f := (lonelySAAxioms n).getD t.axIdx (MLPoly.zero (lonelyVarCount n))
        have hf_mem : f ∈ lonelySAAxioms n := by
          simp only [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_idx, Option.getD_some]
          exact List.getElem_mem hlt_idx
        have hf_deg1 : 1 ≤ f.maxDeg := lonelySAAxiom_one_le_maxDeg hf_mem
        have hf_eq : f = (lonelySAAxioms n).getD t.axIdx (MLPoly.zero (lonelyVarCount n)) := rfl
        have ht_deg := hd t List.mem_cons_self
        rw [← hf_eq] at ht_deg
        have hJ_deg : t.junta.deg ≤ m - 1 := by omega
        obtain ⟨bs, hbs_len, hbs_vars, hbs_nn⟩ := lonelyAx_blocks_and_nonneg n hn hf_mem
        let P := dedupLits ((dedupLits t.junta.lits).map (fun l => blockOf l.var) ++ bs)
        have hP_nd : P.Nodup := nodup_dedupLits _
        have hP_len : P.length ≤ n := by
          have h1 := length_dedupLits_le ((dedupLits t.junta.lits).map (fun l => blockOf l.var) ++ bs)
          rw [List.length_append, List.length_map] at h1
          have h2 : (dedupLits t.junta.lits).length = t.junta.deg := rfl
          have hnm : n = m + 1 := rfl
          calc P.length ≤ (dedupLits t.junta.lits).length + bs.length := h1
            _ ≤ (m - 1) + 2 := Nat.add_le_add (h2 ▸ hJ_deg) hbs_len
            _ ≤ n := by omega
        have hvars : ((lonelyJuntaML t.junta).mul f).varsIn (fun w => blockOf w ∈ P) := by
          intro mc hmc w hw
          dsimp only [MLPoly.mul] at hmc
          obtain ⟨mc₁, hmc₁, hmap⟩ := List.mem_flatMap.mp hmc
          obtain ⟨mc₂, hmc₂, rfl⟩ := List.mem_map.mp hmap
          rcases (Monomial.mem_mul mc₁.1 mc₂.1 w).mp hw with hv1 | hv2
          · exact mem_dedupLits.mpr (List.mem_append_left _
              (lonelyJuntaML_varsIn blockOf t.junta ((dedupLits t.junta.lits).map (fun l => blockOf l.var))
                (fun l hl => List.mem_map.mpr ⟨l, mem_dedupLits.mpr hl, rfl⟩) mc₁ hmc₁ w hv1))
          · exact mem_dedupLits.mpr (List.mem_append_right _ (hbs_vars mc₂ hmc₂ w hv2))
        have heq_mul : (t.junta.toMLPoly.mul f).Equiv ((lonelyJuntaML t.junta).mul f) :=
          PNP.SheraliAdamsCore.MLPoly.equiv_mul
            (PNP.QueryTFNPBridge.MLPoly.equiv_of_eval_eq fun a => (lonelyJuntaML_eval t.junta a).symm)
            (MLPoly.Equiv.refl f)
        have hterm_nn : 0 ≤ evalLinear (lonelyMonoMoment n) (t.junta.toMLPoly.mul f) := by
          rw [heq_mono _ _ heq_mul, lonelyEval_eq_expectation hP_nd hP_len hvars]
          refine ratSum_nonneg fun M hM => ?_
          have hw : (0 : ℚ) ≤ 1 / (fallingEven n M.length : ℚ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
          obtain ⟨kf, hkf⟩ := Int.eq_ofNat_of_zero_le
            (hbs_nn P hP_nd hP_len (fun b hb => mem_dedupLits.mpr (List.mem_append_right _ hb)) M hM)
          have hf_a : (0 : ℚ) ≤ (f.eval (matchAssign n M) : ℚ) := by
            rw [hkf, Int.cast_natCast]; exact Nat.cast_nonneg kf
          obtain ⟨kJ, hkJ⟩ := Int.eq_ofNat_of_zero_le (t.junta.toMLPoly_eval_nonneg (matchAssign n M))
          have hJ_a : (0 : ℚ) ≤ ((lonelyJuntaML t.junta).eval (matchAssign n M) : ℚ) := by
            rw [lonelyJuntaML_eval, hkJ, Int.cast_natCast]; exact Nat.cast_nonneg kJ
          rw [MLPoly.eval_mul, Int.cast_mul]
          exact mul_nonneg hw (mul_nonneg hJ_a hf_a)
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hterm_nn)
          (ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
            (fun x hx => hd x (List.mem_cons_of_mem _ hx)))
    have hju_nn : 0 ≤ evalLinear (lonelyMonoMoment n) (π.juntaTerms.foldr
        (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero _)) := by
      suffices hs : ∀ (hs' : List (SAJuntaTerm (lonelyVarCount n))),
          (∀ h ∈ hs', h.junta.deg ≤ m) →
          0 ≤ evalLinear (lonelyMonoMoment n) (hs'.foldr
            (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero _)) from
        hs π.juntaTerms hju_deg
      intro hs'
      induction hs' with
      | nil => intro _; rw [List.foldr_nil, evalLinear_zero]
      | cons h rest ih =>
        intro hd
        rw [List.foldr_cons, evalLinear_add, evalLinear_scale]
        let P := dedupLits ((dedupLits h.junta.lits).map (fun l => blockOf l.var))
        have hP_nd : P.Nodup := nodup_dedupLits _
        have hP_len : P.length ≤ n := by
          have h1 := length_dedupLits_le ((dedupLits h.junta.lits).map (fun l => blockOf l.var))
          rw [List.length_map] at h1
          have hd0 := hd h List.mem_cons_self
          have h2 : (dedupLits h.junta.lits).length = h.junta.deg := rfl
          have hnm : n = m + 1 := rfl
          calc P.length ≤ (dedupLits h.junta.lits).length := h1
            _ ≤ m := h2 ▸ hd0
            _ ≤ n := by omega
        have hvars := lonelyJuntaML_varsIn blockOf h.junta P fun l hl =>
          mem_dedupLits.mpr (List.mem_map.mpr ⟨l, mem_dedupLits.mpr hl, rfl⟩)
        have hterm_nn : 0 ≤ evalLinear (lonelyMonoMoment n) h.junta.toMLPoly := by
          rw [heq_mono _ _ (PNP.QueryTFNPBridge.MLPoly.equiv_of_eval_eq fun a => (lonelyJuntaML_eval h.junta a).symm),
            lonelyEval_eq_expectation hP_nd hP_len hvars]
          refine ratSum_nonneg fun M hM => ?_
          have hw : (0 : ℚ) ≤ 1 / (fallingEven n M.length : ℚ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
          obtain ⟨kj, hkj⟩ := Int.eq_ofNat_of_zero_le (h.junta.toMLPoly_eval_nonneg (matchAssign n M))
          have hj_a : (0 : ℚ) ≤ ((lonelyJuntaML h.junta).eval (matchAssign n M) : ℚ) := by
            rw [lonelyJuntaML_eval, hkj, Int.cast_natCast]; exact Nat.cast_nonneg kj
          exact mul_nonneg hw hj_a
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hterm_nn)
          (ih fun x hx => hd x (List.mem_cons_of_mem _ hx))
    have hdenom : (0 : ℚ) < (π.denom : ℚ) := Nat.cast_pos.mpr π.denom_pos
    linarith

/-- Linear Sherali–Adams lower bound `n / 2 ≤ π.degree` for every `SAPolyProof (lonelySAAxioms n)`. -/
theorem lonely_saPoly_degree_lower_bound (n : Nat) (π : SAPolyProof (lonelySAAxioms n)) :
    n / 2 ≤ π.degree :=
  le_trans (Nat.div_le_self n 2) (lonely_saPoly_degree_lower_bound_exact n π)

/-! ## Section 3: GHJMPRT Glueability Engine & `Lonely` → `SinkOfLine` Compiler -/

private def rpigeonFwd {m : Nat} (hm : 1 ≤ m)
    (x : Sum (Fin (m + 1)) (Fin m) → Sum (Fin m) (Option (Fin (m + 1))))
    (i : Fin (m + 1)) : Fin m :=
  match x (Sum.inl i) with
  | Sum.inl j => j
  | Sum.inr _ => ⟨0, hm⟩

private def rpigeonRev {m : Nat}
    (x : Sum (Fin (m + 1)) (Fin m) → Sum (Fin m) (Option (Fin (m + 1))))
    (j : Fin m) : Option (Fin (m + 1)) :=
  match x (Sum.inr j) with
  | Sum.inr opt => opt
  | Sum.inl _ => none

/-- Reversible-Pigeonhole (`RPigeon`) total search problem (GHJMPRT Section 8.2): find either
a pigeon collision `f i₁ = f i₂` or a forward/backward pointer mismatch `p (f i) ≠ some i`. -/
def rpigeonProblem (m : Nat) (hm : 1 ≤ m) : QueryTFNPProblem where
  Q := Sum (Fin (m + 1)) (Fin m)
  Ans := Sum (Fin m) (Option (Fin (m + 1)))
  Sol := Sum (Fin (m + 1) × Fin (m + 1)) (Fin (m + 1))
  Verify x s :=
    match s with
    | Sum.inl p => p.1 ≠ p.2 ∧ rpigeonFwd hm x p.1 = rpigeonFwd hm x p.2
    | Sum.inr i => rpigeonRev x (rpigeonFwd hm x i) ≠ some i
  total x := by
    obtain ⟨p, hne, heq⟩ := pigeon_total_gen (Nat.lt_succ_self m) (rpigeonFwd hm x)
    exact ⟨Sum.inl p, hne, heq⟩

private def rpigeonToSinkQuery (m : Nat) (hm : 1 ≤ m)
    (q : Bool × Fin (2 * m + 1)) :
    QueryDT (Sum (Fin (m + 1)) (Fin m)) (Sum (Fin m) (Option (Fin (m + 1))))
      (Option (Fin (2 * m + 1))) :=
  if hle : q.2.val ≤ m then
    if q.1 then
      if hv : q.2.val = 0 then .leaf none
      else .leaf (some ⟨m + 1 + (q.2.val - 1), by omega⟩)
    else
      .branch (Sum.inl ⟨q.2.val, by omega⟩) fun a =>
        match a with
        | Sum.inl j => .leaf (some ⟨m + 1 + j.val, by have := j.isLt; omega⟩)
        | Sum.inr _ => .leaf (some ⟨m + 1 + 0, by omega⟩)
  else
    let k : Fin m := ⟨q.2.val - (m + 1), by omega⟩
    if q.1 then
      .branch (Sum.inr k) fun a =>
        match a with
        | Sum.inr (some i) => .leaf (some ⟨i.val, by have := i.isLt; omega⟩)
        | _ => .leaf none
    else
      .leaf (some ⟨k.val + 1, by have := k.isLt; omega⟩)

private def rpigeonToSinkOracle {m : Nat} (hm : 1 ≤ m)
    (x : Sum (Fin (m + 1)) (Fin m) → Sum (Fin m) (Option (Fin (m + 1))))
    (q : Bool × Fin (2 * m + 1)) : Option (Fin (2 * m + 1)) :=
  if hle : q.2.val ≤ m then
    if q.1 then
      if hv : q.2.val = 0 then none
      else some ⟨m + 1 + (q.2.val - 1), by omega⟩
    else
      some ⟨m + 1 + (rpigeonFwd hm x ⟨q.2.val, by omega⟩).val,
        by have := (rpigeonFwd hm x ⟨q.2.val, by omega⟩).isLt; omega⟩
  else
    let k : Fin m := ⟨q.2.val - (m + 1), by omega⟩
    if q.1 then
      match rpigeonRev x k with
      | some i => some ⟨i.val, by have := i.isLt; omega⟩
      | none => none
    else
      some ⟨k.val + 1, by have := k.isLt; omega⟩

private theorem rpigeonFwd_branch_eval {m : Nat} (hm : 1 ≤ m)
    (x : Sum (Fin (m + 1)) (Fin m) → Sum (Fin m) (Option (Fin (m + 1))))
    (q : Fin (m + 1)) :
    (QueryDT.branch (Sum.inl q) fun a =>
      match a with
      | Sum.inl j => QueryDT.leaf (some (⟨m + 1 + j.val, by have := j.isLt; omega⟩ : Fin (2 * m + 1)))
      | Sum.inr _ => QueryDT.leaf (some (⟨m + 1 + 0, by omega⟩ : Fin (2 * m + 1)))).eval x =
      some (⟨m + 1 + (match x (Sum.inl q) with | Sum.inl j => j | Sum.inr _ => ⟨0, hm⟩).val,
        by cases x (Sum.inl q) with
          | inl j => exact (by have := j.isLt; omega)
          | inr _ => omega⟩ : Fin (2 * m + 1)) := by
  dsimp only [QueryDT.eval]
  cases x (Sum.inl q) <;> rfl

private theorem rpigeonToSinkQuery_eval {m : Nat} (hm : 1 ≤ m)
    (x : Sum (Fin (m + 1)) (Fin m) → Sum (Fin m) (Option (Fin (m + 1))))
    (q : Bool × Fin (2 * m + 1)) :
    (rpigeonToSinkQuery m hm q).eval x = rpigeonToSinkOracle hm x q := by
  dsimp only [rpigeonToSinkQuery, rpigeonToSinkOracle, rpigeonFwd, rpigeonRev]
  by_cases hle : q.2.val ≤ m
  · simp only [hle, ↓reduceDIte]
    cases q.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact rpigeonFwd_branch_eval hm x ⟨q.2.val, by omega⟩
    · simp only [↓reduceIte]; split_ifs <;> rfl
  · simp only [hle, ↓reduceDIte]
    cases q.1
    · simp only [Bool.false_eq_true, ↓reduceIte, QueryDT.eval]
    · simp only [↓reduceIte, QueryDT.eval]
      cases x (Sum.inr ⟨q.2.val - (m + 1), by omega⟩) with
      | inl _ => rfl
      | inr opt => cases opt <;> rfl

private theorem rpigeon_sink_sound {m : Nat} (hm : 1 ≤ m)
    (x : Sum (Fin (m + 1)) (Fin m) → Sum (Fin m) (Option (Fin (m + 1))))
    (v : Fin (2 * m + 1))
    (hv : sinkOfLineVerify (rpigeonToSinkOracle hm x) v = true) :
    (rpigeonProblem m hm).Verify x
      (if hv : v.val ≤ m then Sum.inr ⟨v.val, by omega⟩ else Sum.inr ⟨0, by omega⟩) := by
  dsimp only [rpigeonProblem, rpigeonFwd, rpigeonRev]
  let y := rpigeonToSinkOracle hm x
  change sinkOfLineVerify y v = true at hv
  by_cases hvle : v.val ≤ m
  · simp only [hvle, ↓reduceDIte]
    let i : Fin (m + 1) := ⟨v.val, by omega⟩
    let j := rpigeonFwd hm x i
    let hj : Fin (2 * m + 1) := ⟨m + 1 + j.val, by have := j.isLt; omega⟩
    have hne_ih : v ≠ hj := fun h => by
      have := congrArg Fin.val h; dsimp only [hj] at this; omega
    have hNext_none : lineNext y v = none := by
      by_cases hv0 : v = 0
      · subst hv0
        have hpi : y (true, 0) = none := by simp [y, rpigeonToSinkOracle]
        have hlp : linePrev y 0 = none := by simp [linePrev, hpi]
        have hli : lineHasIn y 0 = false := by simp [lineHasIn, hlp]
        have hlo : lineHasOut y 0 = false := by
          dsimp only [sinkOfLineVerify] at hv
          simp only [ite_true, hli, Bool.false_or, Bool.not_eq_true'] at hv
          exact hv
        by_contra hsome
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hsome
        have hloT : lineHasOut y 0 = true := by simp [lineHasOut, hw]
        rw [hloT] at hlo; cases hlo
      · have hlo : lineHasOut y v = false := by
          dsimp only [sinkOfLineVerify] at hv
          rw [ite_eq_right_iff.mpr fun h => absurd h hv0] at hv
          have h2 := (Bool.and_eq_true _ _).mp hv |>.2
          simpa using h2
        by_contra hsome
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hsome
        have hloT : lineHasOut y v = true := by simp [lineHasOut, hw]
        rw [hloT] at hlo; cases hlo
    have hy_out : y (false, v) = some hj := by
      dsimp only [y, rpigeonToSinkOracle]
      simp only [Bool.false_eq_true, ↓reduceIte, hvle, ↓reduceDIte]
      rfl
    intro hrev
    have hy_in : y (true, hj) = some v := by
      dsimp only [y, rpigeonToSinkOracle, rpigeonRev]
      have hngt : ¬ (hj.val ≤ m) := by dsimp only [hj]; omega
      simp only [↓reduceIte, hngt, ↓reduceDIte]
      have hk : (⟨hj.val - (m + 1), by omega⟩ : Fin m) = j := Fin.ext (by dsimp only [hj]; omega)
      change (match x (Sum.inr j) with | Sum.inr opt => opt | Sum.inl _ => none) = some i at hrev
      rw [hk, hrev]
    have hln : lineNext y v = some hj := by
      simp [lineNext, hy_out, hne_ih, hy_in]
    rw [hln] at hNext_none; cases hNext_none
  · exfalso
    have hvgt : m < v.val := by omega
    have hv0 : v ≠ 0 := fun h => by rw [h] at hvgt; simp at hvgt
    let k : Fin m := ⟨v.val - (m + 1), by omega⟩
    let w : Fin (2 * m + 1) := ⟨k.val + 1, by have := k.isLt; omega⟩
    have hne_vw : v ≠ w := fun h => by
      have := congrArg Fin.val h; dsimp only [w, k] at this; have := v.isLt; omega
    have hy_out : y (false, v) = some w := by
      dsimp only [y, rpigeonToSinkOracle]
      simp only [Bool.false_eq_true, ↓reduceIte, hvle, ↓reduceDIte]
      rfl
    have hy_in : y (true, w) = some v := by
      dsimp only [y, rpigeonToSinkOracle]
      have hwle : w.val ≤ m := by dsimp only [w, k]; have := v.isLt; omega
      have hw0 : w.val ≠ 0 := by dsimp only [w]; omega
      simp only [↓reduceIte, hwle, ↓reduceDIte, hw0]
      exact congrArg some (Fin.ext (by dsimp only [w, k]; omega))
    have hln : lineNext y v = some w := by simp [lineNext, hy_out, hne_vw, hy_in]
    have hloT : lineHasOut y v = true := by simp [lineHasOut, hln]
    dsimp only [sinkOfLineVerify] at hv
    rw [ite_eq_right_iff.mpr fun h => absurd h hv0, hloT] at hv
    simp at hv

/-- Constant-depth `(1, 0)` reduction `RPigeon m ≤ SinkOfLine (2 * m)` (`PPADS`). -/
def rpigeon_reduces_to_sinkOfLine (m : Nat) (hm : 1 ≤ m) :
    QueryReduces 1 0 (rpigeonProblem m hm) (sinkOfLineProblem (2 * m)) where
  queryMap := rpigeonToSinkQuery m hm
  solMap v := .leaf (if hv : v.val ≤ m then Sum.inr ⟨v.val, by omega⟩ else Sum.inr ⟨0, by omega⟩)
  queryDepth q := by
    dsimp only [rpigeonToSinkQuery]
    by_cases hle : q.2.val ≤ m
    · simp only [hle, ↓reduceDIte]
      cases hq1 : q.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro a; cases a <;> simp [QueryDT.DepthLe]
      · simp only [↓reduceIte]
        by_cases hv : q.2.val = 0 <;> simp [hv, QueryDT.DepthLe]
    · simp only [hle, ↓reduceDIte]
      cases hq1 : q.1
      · simp [QueryDT.DepthLe]
      · simp only [↓reduceIte]
        intro a; cases a with | inl _ => simp [QueryDT.DepthLe] | inr opt => cases opt <;> simp [QueryDT.DepthLe]
  solDepth _ := trivial
  sound x v hv := by
    have hv' : sinkOfLineVerify (rpigeonToSinkOracle hm x) v = true := by
      have hy : (fun q => (rpigeonToSinkQuery m hm q).eval x) = rpigeonToSinkOracle hm x := by
        funext q; exact rpigeonToSinkQuery_eval hm x q
      dsimp only [sinkOfLineProblem] at hv
      rw [← hy]; exact hv
    exact rpigeon_sink_sound hm x v hv'

/-- Leaf-completion specification witnessing GHJMPRT Lemma 12 glueability for a given
reduction `r : QueryReduces qd sd P (pigeonProblem m)`. -/
structure GlueablePigeonSpec {qd sd m : Nat} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (r : QueryReduces qd sd P (pigeonProblem m)) where
  -- Exhaustive list of oracle answers for enumerating tree leaves.
  ansList : List P.Ans
  -- Completeness of `ansList`.
  ansComplete : ∀ a : P.Ans, a ∈ ansList
  -- Completed depth bound `d ≥ 1`.
  d : Nat
  -- Positivity of `d`.
  d_pos : 1 ≤ d
  -- Completed query trees agreeing with `r.queryMap`.
  T' : Fin (m + 1) → QueryDT P.Q P.Ans (Fin m)
  -- Uniform depth bound `d` on each completed tree.
  T'_depth : ∀ i, (T' i).DepthLe d
  -- Functional equivalence `(T' i).eval x = (r.queryMap i).eval x`.
  T'_eval : ∀ i x, (T' i).eval x = (r.queryMap i).eval x
  -- Witnessing certificate on leaf transcripts (`some s` witnesses `P.Verify x s`).
  witSol : Fin (m + 1) → List (P.Q × P.Ans) → Option P.Sol
  -- Soundness of witnessing certificates.
  wit_sound : ∀ i ρ s x, witSol i ρ = some s → (∀ p ∈ ρ, x p.1 = p.2) → P.Verify x s
  -- Pairwise inconsistency of distinct non-witnessing leaves mapping to the same hole `j`.
  glue_inconsistent : ∀ {i₁ i₂ : Fin (m + 1)} {ρ₁ ρ₂ : List (P.Q × P.Ans)} {j : Fin m},
    i₁ ≠ i₂ →
    (ρ₁, j) ∈ partialLeaves ansList (T' i₁) [] →
    (ρ₂, j) ∈ partialLeaves ansList (T' i₂) [] →
    witSol i₁ ρ₁ = none → witSol i₂ ρ₂ = none →
    ¬ (∀ q a₁ a₂, (q, a₁) ∈ ρ₁ → (q, a₂) ∈ ρ₂ → a₁ = a₂)

private def queryVarsDT {Q Ans Out : Type*} :
    List Q → (List (Q × Ans) → QueryDT Q Ans Out) → QueryDT Q Ans Out
  | [], k => k []
  | q :: qs, k => .branch q fun a => queryVarsDT qs fun ext => k ((q, a) :: ext)

private theorem queryVarsDT_eval {Q Ans Out : Type*} (qs : List Q)
    (k : List (Q × Ans) → QueryDT Q Ans Out) (x : Q → Ans) :
    (queryVarsDT qs k).eval x = (k (qs.map fun q => (q, x q))).eval x := by
  induction qs generalizing k with
  | nil => rfl
  | cons q rest ih =>
    dsimp only [queryVarsDT, QueryDT.eval, List.map_cons]
    exact ih (fun ext => k ((q, x q) :: ext))

private theorem queryVarsDT_depthLe {Q Ans Out : Type*} (qs : List Q) {d : Nat}
    (k : List (Q × Ans) → QueryDT Q Ans Out) (hk : ∀ ext, (k ext).DepthLe d) :
    (queryVarsDT qs k).DepthLe (qs.length + d) := by
  induction qs generalizing k with
  | nil => simpa [queryVarsDT] using hk []
  | cons q rest ih =>
    dsimp only [queryVarsDT, List.length_cons]
    have hsub : (QueryDT.branch q fun a => queryVarsDT rest fun ext => k ((q, a) :: ext)).DepthLe
        ((rest.length + d) + 1) := by
      intro a
      exact ih (fun ext => k ((q, a) :: ext)) (fun ext => hk _)
    rwa [Nat.add_right_comm] at hsub

private theorem partialLeaves_mem_of_eval {Q Ans Out : Type*} [DecidableEq Q]
    (ansList : List Ans) (hans : ∀ a, a ∈ ansList)
    (t : QueryDT Q Ans Out) (x : Q → Ans) :
    ∀ ρ₀ : List (Q × Ans), (∀ p ∈ ρ₀, x p.1 = p.2) →
      ∃ ρ, (ρ, t.eval x) ∈ partialLeaves ansList t ρ₀ ∧ ∀ p ∈ ρ, x p.1 = p.2 := by
  induction t with
  | leaf out =>
    intro ρ₀ h0
    exact ⟨ρ₀, by simp [partialLeaves, QueryDT.eval], h0⟩
  | branch q k ih =>
    intro ρ₀ h0
    unfold partialLeaves QueryDT.eval
    cases hlu : ρ₀.lookup q with
    | some a =>
      have ha : x q = a := h0 (q, a) (mem_of_lookup_some hlu)
      rw [ha]
      exact ih a ρ₀ h0
    | none =>
      obtain ⟨ρ, hmem, hag⟩ := ih (x q) ((q, x q) :: ρ₀) fun p hp => by
        rcases List.mem_cons.mp hp with rfl | h0'
        · rfl
        · exact h0 p h0'
      exact ⟨ρ, List.mem_flatMap.mpr ⟨x q, hans (x q), hmem⟩, hag⟩

private theorem partialLeaves_same_tree_disagree {Q Ans Out : Type*} [DecidableEq Q] [DecidableEq Ans]
    (ansList : List Ans) (t : QueryDT Q Ans Out) :
    ∀ {τ ρ₁ ρ₂ : List (Q × Ans)} {o₁ o₂ : Out},
      NodupKeys τ →
      (ρ₁, o₁) ∈ partialLeaves ansList t τ →
      (ρ₂, o₂) ∈ partialLeaves ansList t τ →
      ρ₁ = ρ₂ ∨ ∃ q a₁ a₂, (q, a₁) ∈ ρ₁ ∧ (q, a₂) ∈ ρ₂ ∧ a₁ ≠ a₂ := by
  induction t with
  | leaf _ =>
    intro τ ρ₁ ρ₂ o₁ o₂ _ h1 h2
    simp only [partialLeaves, List.mem_singleton, Prod.mk.injEq] at h1 h2
    left; exact h1.1.trans h2.1.symm
  | branch q k ih =>
    intro τ ρ₁ ρ₂ o₁ o₂ hnd h1 h2
    unfold partialLeaves at h1 h2
    cases hlu : τ.lookup q with
    | some a =>
      rw [hlu] at h1 h2; exact ih a hnd h1 h2
    | none =>
      rw [hlu] at h1 h2
      obtain ⟨a₁, _, h1a⟩ := List.mem_flatMap.mp h1
      obtain ⟨a₂, _, h2a⟩ := List.mem_flatMap.mp h2
      by_cases heq : a₁ = a₂
      · subst heq
        exact ih a₁ (show NodupKeys ((q, a₁) :: τ) from
          List.nodup_cons.mpr ⟨not_mem_fst_of_lookup_none hlu, hnd⟩) h1a h2a
      · right
        have hs1 := partialLeaves_subset ansList (k a₁) h1a
        have hs2 := partialLeaves_subset ansList (k a₂) h2a
        exact ⟨q, a₁, a₂, hs1 List.mem_cons_self, hs2 List.mem_cons_self, heq⟩

private noncomputable def revTreeAux {m : Nat} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (rounds d : Nat) (seen : List (P.Q × P.Ans))
    (cands : List (Fin (m + 1) × List (P.Q × P.Ans))) :
    QueryDT P.Q P.Ans (Option (Fin (m + 1))) :=
  match rounds with
  | 0 => match cands with | [] => .leaf none | p :: _ => .leaf (some p.1)
  | rounds' + 1 =>
    match cands with
    | [] => .leaf none
    | p₁ :: rest =>
      if rest.all (fun p => decide (p.1 = p₁.1)) then .leaf (some p₁.1)
      else
        let qs := (p₁.2.map Prod.fst).filter (fun q => decide (seen.lookup q = none))
        queryVarsDT qs fun ext =>
          let seen' := ext ++ seen
          let cands' :=
            cands.filter fun p =>
              @decide (∀ pa ∈ p.2, ∀ a ∈ seen'.lookup pa.1, a = pa.2) (Classical.propDecidable _)
          revTreeAux rounds' d seen' cands'

private theorem revTreeAux_depthLe {m : Nat} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (rounds d : Nat) :
    ∀ (seen : List (P.Q × P.Ans)) (cands : List (Fin (m + 1) × List (P.Q × P.Ans))),
      (∀ p ∈ cands, p.2.length ≤ d) →
      (revTreeAux rounds d seen cands).DepthLe (rounds * d) := by
  induction rounds with
  | zero =>
    intro seen cands _
    dsimp only [revTreeAux, Nat.zero_mul]
    cases cands <;> simp [QueryDT.DepthLe]
  | succ r ih =>
    intro seen cands hcands
    dsimp only [revTreeAux]
    cases cands with
    | nil => rw [Nat.succ_mul]; cases _h : r * d + d <;> simp [QueryDT.DepthLe]
    | cons p₁ rest =>
      by_cases hall : rest.all (fun p => decide (p.1 = p₁.1)) = true
      · change QueryDT.DepthLe ((r + 1) * d)
          (if rest.all (fun p => decide (p.1 = p₁.1)) = true then QueryDT.leaf (some p₁.1) else
            queryVarsDT ((p₁.2.map Prod.fst).filter fun q => decide (seen.lookup q = none)) fun ext =>
              revTreeAux r d (ext ++ seen) ((p₁ :: rest).filter fun p =>
                @decide (∀ pa ∈ p.2, ∀ a ∈ (ext ++ seen).lookup pa.1, a = pa.2)
                  (Classical.propDecidable _)))
        rw [ite_eq_left_iff.mpr fun h => absurd hall h]
        rw [Nat.succ_mul]; cases _h : r * d + d <;> simp [QueryDT.DepthLe]
      · change QueryDT.DepthLe ((r + 1) * d)
          (if rest.all (fun p => decide (p.1 = p₁.1)) = true then QueryDT.leaf (some p₁.1) else
            queryVarsDT ((p₁.2.map Prod.fst).filter fun q => decide (seen.lookup q = none)) fun ext =>
              revTreeAux r d (ext ++ seen) ((p₁ :: rest).filter fun p =>
                @decide (∀ pa ∈ p.2, ∀ a ∈ (ext ++ seen).lookup pa.1, a = pa.2)
                  (Classical.propDecidable _)))
        rw [ite_eq_right_iff.mpr fun h => absurd h hall]
        have hp1 : p₁.2.length ≤ d := hcands p₁ List.mem_cons_self
        let qs := (p₁.2.map Prod.fst).filter (fun q => decide (seen.lookup q = none))
        have hqs : qs.length ≤ d := by
          have := List.length_filter_le (fun q => decide (seen.lookup q = none)) (p₁.2.map Prod.fst)
          rw [List.length_map] at this; exact le_trans this hp1
        let candsFn : List (P.Q × P.Ans) → List (Fin (m + 1) × List (P.Q × P.Ans)) := fun ext =>
          (p₁ :: rest).filter fun p =>
            @decide (∀ pa ∈ p.2, ∀ a ∈ (ext ++ seen).lookup pa.1, a = pa.2) (Classical.propDecidable _)
        have hsub := queryVarsDT_depthLe qs (fun ext => revTreeAux r d (ext ++ seen) (candsFn ext))
          (fun ext => ih (ext ++ seen) (candsFn ext) fun p hp =>
            hcands p (List.mem_filter.mp hp).1)
        have hsum : qs.length + r * d ≤ (r + 1) * d := by rw [Nat.succ_mul]; omega
        exact QueryDT.depthLe_mono hsum hsub

private noncomputable def annotateLeafDT {Q Ans Out : Type*} [DecidableEq Q]
    (ρ : List (Q × Ans)) : QueryDT Q Ans Out → QueryDT Q Ans (List (Q × Ans) × Out)
  | .leaf out => .leaf (ρ, out)
  | .branch q k =>
    match ρ.lookup q with
    | some a => annotateLeafDT ρ (k a)
    | none => .branch q fun a => annotateLeafDT ((q, a) :: ρ) (k a)

private theorem annotateLeafDT_depthLe {Q Ans Out : Type*} [DecidableEq Q] {d : Nat}
    (t : QueryDT Q Ans Out) (ht : t.DepthLe d) (ρ : List (Q × Ans)) :
    (annotateLeafDT ρ t).DepthLe d := by
  induction d generalizing t ρ with
  | zero => cases t with | leaf _ => trivial | branch _ _ => cases ht
  | succ d ih =>
    cases t with
    | leaf _ => trivial
    | branch q k =>
      unfold annotateLeafDT
      cases hlu : ρ.lookup q with
      | some a => exact QueryDT.depthLe_mono (Nat.le_succ d) (ih (k a) (ht a) ρ)
      | none => intro a; exact ih (k a) (ht a) _

private theorem annotateLeafDT_spec {Q Ans Out : Type*} [DecidableEq Q]
    (ansList : List Ans) (hans : ∀ a, a ∈ ansList)
    (t : QueryDT Q Ans Out) (x : Q → Ans) :
    ∀ ρ : List (Q × Ans), (∀ p ∈ ρ, x p.1 = p.2) →
      ∃ ρ', (annotateLeafDT ρ t).eval x = (ρ', t.eval x) ∧
        (∀ p ∈ ρ', x p.1 = p.2) ∧
        (ρ', t.eval x) ∈ partialLeaves ansList t ρ := by
  induction t with
  | leaf out =>
    intro ρ hag
    exact ⟨ρ, by simp [annotateLeafDT, QueryDT.eval], hag, by simp [partialLeaves, QueryDT.eval]⟩
  | branch q k ih =>
    intro ρ hag
    cases hlu : ρ.lookup q with
    | some a =>
      have ha : x q = a := hag (q, a) (mem_of_lookup_some hlu)
      obtain ⟨ρ', hev, hag', hmem⟩ := ih a ρ hag
      refine ⟨ρ', ?_, hag', ?_⟩
      · simpa [annotateLeafDT, hlu, QueryDT.eval, ha] using hev
      · simpa [partialLeaves, QueryDT.eval, hlu, ha] using hmem
    | none =>
      have hag' : ∀ p ∈ (q, x q) :: ρ, x p.1 = p.2 := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · rfl
        · exact hag p hp'
      obtain ⟨ρ', hev, hag'', hmem⟩ := ih (x q) ((q, x q) :: ρ) hag'
      refine ⟨ρ', ?_, hag'', ?_⟩
      · simpa [annotateLeafDT, hlu, QueryDT.eval] using hev
      · simp only [partialLeaves, hlu]
        exact List.mem_flatMap.mpr ⟨x q, hans (x q), hmem⟩

private theorem lookup_append_eq {α β : Type*} [BEq α] (l₁ l₂ : List (α × β)) (k : α) :
    (l₁ ++ l₂).lookup k = match l₁.lookup k with | some v => some v | none => l₂.lookup k := by
  induction l₁ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    dsimp only [List.cons_append, List.lookup]
    cases k == a
    · exact ih
    · rfl

private theorem lookup_map_ne_none {Q Ans : Type*} [DecidableEq Q] (f : Q → Ans) :
    ∀ {qs : List Q} {q : Q}, q ∈ qs → (qs.map fun z => (z, f z)).lookup q ≠ none
  | [], _, hq => nomatch hq
  | x :: rest, q, hq => by
    by_cases hqx : q = x
    · subst hqx; simp
    · have hbf : (q == x) = false := beq_false_of_ne hqx
      have hmap : ((x :: rest).map fun z => (z, f z)).lookup q =
          (rest.map fun z => (z, f z)).lookup q := by
        change List.lookup q ((x, f x) :: rest.map fun z => (z, f z)) = _
        dsimp only [List.lookup]; rw [hbf]
      rw [hmap]
      exact lookup_map_ne_none f ((List.mem_cons.mp hq).resolve_left hqx)

private theorem length_filter_strict_lt {α : Type*} (xs : List α) {p q : α → Bool}
    (himp : ∀ x, p x = true → q x = true)
    {x₀ : α} (hx₀ : x₀ ∈ xs) (hp0 : p x₀ = false) (hq0 : q x₀ = true) :
    (xs.filter p).length < (xs.filter q).length := by
  induction xs with
  | nil => cases hx₀
  | cons a rest ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hx₀ with rfl | hrest
    · simp only [hp0, Bool.false_eq_true, ↓reduceIte, hq0, List.length_cons]
      have hle := filter_le_of_imp rest himp
      omega
    · have hih := ih hrest
      cases hpa : p a <;> cases hqa : q a
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hih
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · exact absurd (himp a hpa) (by simp [hqa])
      · simp only [↓reduceIte, List.length_cons]; omega

private theorem revTreeAux_spec {m : Nat} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (x : P.Q → P.Ans) (i₀ : Fin (m + 1)) (ρ₀ : List (P.Q × P.Ans))
    (hag0 : ∀ p ∈ ρ₀, x p.1 = p.2) :
    ∀ (rounds d : Nat) (seen : List (P.Q × P.Ans))
      (cands : List (Fin (m + 1) × List (P.Q × P.Ans))),
      (∀ p ∈ seen, x p.1 = p.2) →
      (i₀, ρ₀) ∈ cands →
      (ρ₀.filter fun pa => decide (seen.lookup pa.1 = none)).length ≤ rounds →
      (∀ p ∈ cands, ∀ pa ∈ p.2, ∀ a ∈ seen.lookup pa.1, a = pa.2) →
      (∀ p ∈ cands, p = (i₀, ρ₀) ∨ ∃ q a₁ a₂, (q, a₁) ∈ p.2 ∧ (q, a₂) ∈ ρ₀ ∧ a₁ ≠ a₂) →
      (revTreeAux rounds d seen cands).eval x = some i₀ := by
  intro rounds
  induction rounds with
  | zero =>
    intro d seen cands hagSeen hi₀ hunc hcons hdis
    dsimp only [revTreeAux]
    cases cands with
    | nil => cases hi₀
    | cons p₁ rest =>
      dsimp only [QueryDT.eval]
      rcases hdis p₁ List.mem_cons_self with rfl | ⟨q, a₁, a₂, hq1, hq2, hne⟩
      · rfl
      · exfalso
        have hnot : (q, a₂) ∉ ρ₀.filter fun pa => decide (seen.lookup pa.1 = none) := by
          intro hm
          rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hunc)] at hm
          cases hm
        have hseen_ne : seen.lookup q ≠ none := fun hnone =>
          hnot (List.mem_filter.mpr ⟨hq2, decide_eq_true hnone⟩)
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hseen_ne
        have hbx : b = x q := (hagSeen (q, b) (mem_of_lookup_some hb)).symm
        have hba2 : b = a₂ := hbx.trans (hag0 (q, a₂) hq2)
        have hba1 : b = a₁ := hcons p₁ List.mem_cons_self (q, a₁) hq1 b hb
        exact hne (hba1.symm.trans hba2)
  | succ r ih =>
    intro d seen cands hagSeen hi₀ hunc hcons hdis
    dsimp only [revTreeAux]
    cases cands with
    | nil => cases hi₀
    | cons p₁ rest =>
      by_cases hall : rest.all (fun p => decide (p.1 = p₁.1)) = true
      · simp only [hall, ↓reduceIte, QueryDT.eval]
        rcases List.mem_cons.mp hi₀ with h | hr
        · subst h; rfl
        · have heq := of_decide_eq_true (List.all_eq_true.mp hall (i₀, ρ₀) hr)
          exact congrArg some heq.symm
      · change (if rest.all (fun p => decide (p.1 = p₁.1)) = true then QueryDT.leaf (some p₁.1)
            else queryVarsDT (List.filter (fun q => decide (seen.lookup q = none))
              (p₁.2.map Prod.fst)) fun ext =>
              revTreeAux r d (ext ++ seen) ((p₁ :: rest).filter fun p =>
                @decide (∀ pa ∈ p.2, ∀ a ∈ (ext ++ seen).lookup pa.1, a = pa.2)
                  (Classical.propDecidable _))).eval x = some i₀
        rw [ite_eq_right_iff.mpr fun h => absurd h hall, queryVarsDT_eval]
        let qs := (p₁.2.map Prod.fst).filter (fun q => decide (seen.lookup q = none))
        let ext := qs.map fun q => (q, x q)
        let seen' := ext ++ seen
        let cands' := (p₁ :: rest).filter fun p =>
          @decide (∀ pa ∈ p.2, ∀ a ∈ seen'.lookup pa.1, a = pa.2) (Classical.propDecidable _)
        have hagSeen' : ∀ p ∈ seen', x p.1 = p.2 := fun p hp => by
          rcases List.mem_append.mp hp with h1 | h2
          · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h1; rfl
          · exact hagSeen p h2
        have hcons0 : ∀ pa ∈ ρ₀, ∀ a ∈ seen'.lookup pa.1, a = pa.2 := fun pa hpa a ha =>
          (hagSeen' (pa.1, a) (mem_of_lookup_some ha)).symm.trans (hag0 pa hpa)
        have hi₀' : (i₀, ρ₀) ∈ cands' :=
          List.mem_filter.mpr ⟨hi₀, @decide_eq_true _ (Classical.propDecidable _) hcons0⟩
        have hcons' : ∀ p ∈ cands', ∀ pa ∈ p.2, ∀ a ∈ seen'.lookup pa.1, a = pa.2 :=
          fun p hp => @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hp).2
        have hdis' : ∀ p ∈ cands', p = (i₀, ρ₀) ∨ ∃ q a₁ a₂, (q, a₁) ∈ p.2 ∧ (q, a₂) ∈ ρ₀ ∧ a₁ ≠ a₂ :=
          fun p hp => hdis p (List.mem_filter.mp hp).1
        have hseen'_ext : ∀ q, seen'.lookup q = none → seen.lookup q = none := fun q hnone => by
          rw [lookup_append_eq] at hnone
          cases he : ext.lookup q with
          | some _ => rw [he] at hnone; cases hnone
          | none => rw [he] at hnone; exact hnone
        have himp : ∀ pa : P.Q × P.Ans,
            decide (seen'.lookup pa.1 = none) = true → decide (seen.lookup pa.1 = none) = true :=
          fun pa h => decide_eq_true (hseen'_ext pa.1 (of_decide_eq_true h))
        have hunc' : (ρ₀.filter fun pa => decide (seen'.lookup pa.1 = none)).length ≤ r := by
          by_cases hp1_eq : p₁ = (i₀, ρ₀)
          · have hzero : (ρ₀.filter fun pa => decide (seen'.lookup pa.1 = none)).length = 0 := by
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
              intro pa hpa hdec
              have hnone' := of_decide_eq_true hdec
              have hnone := hseen'_ext pa.1 hnone'
              have hqs : pa.1 ∈ qs := List.mem_filter.mpr
                ⟨List.mem_map.mpr ⟨pa, by rw [hp1_eq]; exact hpa, rfl⟩, decide_eq_true hnone⟩
              have hext_ne := lookup_map_ne_none x hqs
              rw [lookup_append_eq] at hnone'
              cases he : ext.lookup pa.1 with
              | none => exact hext_ne he
              | some _ => rw [he] at hnone'; cases hnone'
            omega
          · rcases hdis p₁ List.mem_cons_self with h | ⟨q, a₁, a₂, hq1, hq2, hne⟩
            · exact False.elim (hp1_eq h)
            · have hq_none : seen.lookup q = none := by
                by_contra hsn
                obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hsn
                have hba2 : b = a₂ := (hagSeen (q, b) (mem_of_lookup_some hb)).symm.trans (hag0 (q, a₂) hq2)
                have hba1 : b = a₁ := hcons p₁ List.mem_cons_self (q, a₁) hq1 b hb
                exact hne (hba1.symm.trans hba2)
              have hqs : q ∈ qs := List.mem_filter.mpr
                ⟨List.mem_map.mpr ⟨(q, a₁), hq1, rfl⟩, decide_eq_true hq_none⟩
              have hq_ne' : seen'.lookup q ≠ none := fun hnone' => by
                rw [lookup_append_eq] at hnone'
                cases he : ext.lookup q with
                | none => exact lookup_map_ne_none x hqs he
                | some _ => rw [he] at hnone'; cases hnone'
              have hlt := length_filter_strict_lt ρ₀ himp hq2
                (Bool.eq_false_iff.mpr fun h => hq_ne' (of_decide_eq_true h))
                (decide_eq_true hq_none)
              omega
        exact ih d seen' cands' hagSeen' hi₀' hunc' hcons' hdis'

/-- **GHJMPRT Lemma 12 (Generic Glueability → `SinkOfLine` Reduction):**
Any glueable reduction `QueryReduces qd sd P (pigeonProblem m)` with `GlueablePigeonSpec`
compiles directly to `QueryReduces (d * d) (max sd d) P (sinkOfLineProblem (2 * m))`. -/
noncomputable def glueable_pigeon_to_sinkOfLine {qd sd m : Nat} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (hm : 1 ≤ m) (hAns : Nonempty P.Ans)
    (r : QueryReduces qd sd P (pigeonProblem m))
    (G : GlueablePigeonSpec r) :
    QueryReduces (G.d * G.d) (max sd G.d) P (sinkOfLineProblem (2 * m)) := by
  let fallbackSol : P.Sol := Classical.choose (P.total fun _ => hAns.some)
  let candsOfHole : Fin m → List (Fin (m + 1) × List (P.Q × P.Ans)) := fun j =>
    (List.finRange (m + 1)).flatMap fun i =>
      (partialLeaves G.ansList (G.T' i) []).filterMap fun p =>
        if p.2 = j ∧ G.witSol i p.1 = none then some (i, p.1) else none
  have hcands_mem_iff : ∀ j i ρ, (i, ρ) ∈ candsOfHole j ↔
      (ρ, j) ∈ partialLeaves G.ansList (G.T' i) [] ∧ G.witSol i ρ = none := by
    intro j i ρ
    dsimp only [candsOfHole]
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨i', _, hp2⟩
      obtain ⟨pl, hpl, hres⟩ := List.mem_filterMap.mp hp2
      split_ifs at hres with hc
      · injection hres with heq; have heq' := Prod.ext_iff.mp heq
        rcases heq' with ⟨rfl, rfl⟩
        rcases pl with ⟨ρ₀, j₀⟩; dsimp only at hc ⊢
        rw [hc.1] at hpl; exact ⟨hpl, hc.2⟩
    · rintro ⟨hpl, hwit⟩
      refine ⟨i, List.mem_finRange i, List.mem_filterMap.mpr ⟨(ρ, j), hpl, ?_⟩⟩
      simp [hwit]
  have hcands_len : ∀ j, ∀ p ∈ candsOfHole j, p.2.length ≤ G.d := by
    intro j p hp
    obtain ⟨hpl, _⟩ := (hcands_mem_iff j p.1 p.2).mp hp
    simpa using partialLeaves_length_le G.ansList (G.T'_depth p.1) hpl
  let r₁ : QueryReduces (G.d * G.d) (max sd G.d) P (rpigeonProblem m hm) :=
    { queryMap := fun q =>
        match q with
        | Sum.inl i => (G.T' i).bind fun j => .leaf (Sum.inl j)
        | Sum.inr j => (revTreeAux G.d G.d [] (candsOfHole j)).bind fun opt => .leaf (Sum.inr opt)
      solMap := fun s =>
        match s with
        | Sum.inl pair => r.solMap pair
        | Sum.inr i =>
          (annotateLeafDT [] (G.T' i)).bind fun p =>
            match G.witSol i p.1 with
            | some sol => .leaf sol
            | none => .leaf fallbackSol
      queryDepth := fun q => by
        cases q with
        | inl i =>
          have hsub : ((G.T' i).bind fun j => (QueryDT.leaf (Sum.inl j) :
              QueryDT P.Q P.Ans (Sum (Fin m) (Option (Fin (m + 1)))))).DepthLe (G.d + 0) :=
            QueryDT.bind_depthLe (G.T'_depth i) (fun _ => by simp [QueryDT.DepthLe])
          exact QueryDT.depthLe_mono (le_trans (Nat.le_of_eq (Nat.add_zero G.d).symm)
            (Nat.le_mul_of_pos_right G.d G.d_pos)) hsub
        | inr j =>
          have hsub : ((revTreeAux G.d G.d [] (candsOfHole j)).bind fun opt =>
              (QueryDT.leaf (Sum.inr opt) :
                QueryDT P.Q P.Ans (Sum (Fin m) (Option (Fin (m + 1)))))).DepthLe (G.d * G.d + 0) :=
            QueryDT.bind_depthLe (revTreeAux_depthLe G.d G.d [] (candsOfHole j) (hcands_len j))
              (fun _ => by simp [QueryDT.DepthLe])
          exact QueryDT.depthLe_mono (Nat.le_of_eq (Nat.add_zero (G.d * G.d))) hsub
      solDepth := fun s => by
        cases s with
        | inl pair => exact QueryDT.depthLe_mono (Nat.le_max_left sd G.d) (r.solDepth pair)
        | inr i =>
          have hsub : ((annotateLeafDT [] (G.T' i)).bind fun p =>
              match G.witSol i p.1 with | some sol => .leaf sol | none => .leaf fallbackSol).DepthLe
                (G.d + 0) :=
            QueryDT.bind_depthLe (annotateLeafDT_depthLe (G.T' i) (G.T'_depth i) []) fun p => by
              cases G.witSol i p.1 <;> simp [QueryDT.DepthLe]
          exact QueryDT.depthLe_mono (le_trans (Nat.le_of_eq (Nat.add_zero G.d)) (Nat.le_max_right sd G.d)) hsub
      sound := fun x s hs => by
        dsimp only [rpigeonProblem, rpigeonFwd, rpigeonRev] at hs
        have hfwd : ∀ i, ((G.T' i).bind fun j => (QueryDT.leaf (Sum.inl j) :
            QueryDT P.Q P.Ans (Sum (Fin m) (Option (Fin (m + 1)))))).eval x =
            Sum.inl ((r.queryMap i).eval x) := fun i => by
          rw [QueryDT.bind_eval, G.T'_eval i x]; rfl
        cases s with
        | inl pair =>
          dsimp only at hs ⊢
          rw [hfwd pair.1, hfwd pair.2] at hs
          exact r.sound x pair hs
        | inr i =>
          dsimp only at hs ⊢
          rw [hfwd i] at hs
          obtain ⟨ρ', hev', hag', hmem'⟩ :=
            annotateLeafDT_spec G.ansList G.ansComplete (G.T' i) x [] (fun _ h => nomatch h)
          rw [QueryDT.bind_eval, hev']
          cases hwit : G.witSol i ρ' with
          | some sol => exact G.wit_sound i ρ' sol x hwit hag'
          | none =>
            exfalso
            let j : Fin m := (G.T' i).eval x
            have hmem'' : (ρ', j) ∈ partialLeaves G.ansList (G.T' i) [] := hmem'
            have hi_mem : (i, ρ') ∈ candsOfHole j := (hcands_mem_iff j i ρ').mpr ⟨hmem'', hwit⟩
            have hunc : (ρ'.filter fun pa => decide (([] : List (P.Q × P.Ans)).lookup pa.1 = none)).length ≤ G.d := by
              have hlen := partialLeaves_length_le G.ansList (G.T'_depth i) hmem''
              have hfl := List.length_filter_le
                (fun pa : P.Q × P.Ans => decide (([] : List (P.Q × P.Ans)).lookup pa.1 = none)) ρ'
              simpa using le_trans hfl hlen
            have hdis : ∀ p ∈ candsOfHole j, p = (i, ρ') ∨
                ∃ q a₁ a₂, (q, a₁) ∈ p.2 ∧ (q, a₂) ∈ ρ' ∧ a₁ ≠ a₂ := fun p hp => by
              rcases p with ⟨i', ρ''⟩
              obtain ⟨hpl, hwit''⟩ := (hcands_mem_iff j i' ρ'').mp hp
              by_cases hieq : i' = i
              · subst hieq
                rcases partialLeaves_same_tree_disagree G.ansList (G.T' i')
                    (show NodupKeys ([] : List (P.Q × P.Ans)) from List.nodup_nil) hpl hmem'' with
                  rfl | ⟨q, a₁, a₂, h1, h2, hne⟩
                · left; rfl
                · right; exact ⟨q, a₁, a₂, h1, h2, hne⟩
              · right
                have hnot := G.glue_inconsistent hieq hpl hmem'' hwit'' hwit
                by_contra hno
                apply hnot; intro q a₁ a₂ h1 h2
                by_contra hne
                exact hno ⟨q, a₁, a₂, h1, h2, hne⟩
            have hrev := revTreeAux_spec x i ρ' hag' G.d G.d [] (candsOfHole j)
              (fun _ h => nomatch h) hi_mem hunc (fun _ _ _ _ _ ha => by simp at ha) hdis
            have hrev_y : (match ((revTreeAux G.d G.d [] (candsOfHole j)).bind fun opt =>
                (QueryDT.leaf (Sum.inr opt) :
                  QueryDT P.Q P.Ans (Sum (Fin m) (Option (Fin (m + 1)))))).eval x with
                | Sum.inr opt => opt | Sum.inl _ => none) = some i := by
              rw [QueryDT.bind_eval, hrev]; rfl
            have hj_eq : j = (r.queryMap i).eval x := G.T'_eval i x
            rw [← hj_eq] at hs
            exact hs hrev_y }
  exact QueryReduces.mono (by simp) (by simp) (QueryReduces.transExact r₁ (rpigeon_reduces_to_sinkOfLine m hm))

private def completeLonelyDT {n : Nat} {Out : Type*}
    (ρ : List (Fin (2 * n + 1) × Fin (2 * n + 1))) :
    QueryDT (Fin (2 * n + 1)) (Fin (2 * n + 1)) Out →
    QueryDT (Fin (2 * n + 1)) (Fin (2 * n + 1)) Out
  | .leaf out => queryVarsDT (ρ.map Prod.snd) fun _ => .leaf out
  | .branch q k =>
    match ρ.lookup q with
    | some a => completeLonelyDT ρ (k a)
    | none => .branch q fun a => completeLonelyDT ((q, a) :: ρ) (k a)

private theorem completeLonelyDT_depthLe {n : Nat} {Out : Type*} :
    ∀ (d : Nat) (ρ : List (Fin (2 * n + 1) × Fin (2 * n + 1)))
      (t : QueryDT (Fin (2 * n + 1)) (Fin (2 * n + 1)) Out),
      t.DepthLe d → (completeLonelyDT ρ t).DepthLe (ρ.length + 2 * d)
  | 0, ρ, .leaf out, _ => by
    dsimp only [completeLonelyDT]
    have hsub := queryVarsDT_depthLe (Q := Fin (2 * n + 1)) (Ans := Fin (2 * n + 1)) (d := 0)
      (ρ.map Prod.snd) (fun _ => QueryDT.leaf out) (fun _ => by simp [QueryDT.DepthLe])
    exact QueryDT.depthLe_mono (by simp only [List.length_map]; omega) hsub
  | 0, _, .branch _ _, ht => nomatch ht
  | d + 1, ρ, .leaf out, _ => by
    dsimp only [completeLonelyDT]
    have hsub := queryVarsDT_depthLe (Q := Fin (2 * n + 1)) (Ans := Fin (2 * n + 1)) (d := 0)
      (ρ.map Prod.snd) (fun _ => QueryDT.leaf out) (fun _ => by simp [QueryDT.DepthLe])
    exact QueryDT.depthLe_mono (by simp only [List.length_map]; omega) hsub
  | d + 1, ρ, .branch q k, ht => by
    unfold completeLonelyDT
    cases ρ.lookup q with
    | some a =>
      have hsub := completeLonelyDT_depthLe d ρ (k a) (ht a)
      exact QueryDT.depthLe_mono (by omega) hsub
    | none =>
      intro a
      have hsub := completeLonelyDT_depthLe d ((q, a) :: ρ) (k a) (ht a)
      simp only [List.length_cons] at hsub
      exact QueryDT.depthLe_mono
        (Nat.le_of_eq (show ρ.length + 1 + 2 * d = ρ.length.add (Nat.mul 2 d + 1) from by
          change ρ.length + 1 + 2 * d = ρ.length + (2 * d + 1); omega)) hsub

private theorem completeLonelyDT_eval {n : Nat} {Out : Type*}
    (x : Fin (2 * n + 1) → Fin (2 * n + 1)) :
    ∀ (t : QueryDT (Fin (2 * n + 1)) (Fin (2 * n + 1)) Out)
      (ρ : List (Fin (2 * n + 1) × Fin (2 * n + 1))),
      (∀ p ∈ ρ, x p.1 = p.2) → (completeLonelyDT ρ t).eval x = t.eval x
  | .leaf out, ρ, _ => by
    dsimp only [completeLonelyDT]
    rw [queryVarsDT_eval]
  | .branch q k, ρ, hag => by
    cases hlu : ρ.lookup q with
    | some a =>
      have ha : x q = a := hag (q, a) (mem_of_lookup_some hlu)
      simpa [completeLonelyDT, hlu, QueryDT.eval, ha] using
        completeLonelyDT_eval x (k a) ρ hag
    | none =>
      have hag' : ∀ p ∈ (q, x q) :: ρ, x p.1 = p.2 := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · rfl
        · exact hag p hp'
      simpa [completeLonelyDT, hlu, QueryDT.eval] using
        completeLonelyDT_eval x (k (x q)) ((q, x q) :: ρ) hag'

private theorem partialLeaves_queryVarsDT_mem {Q Ans Out : Type*} [DecidableEq Q]
    (ansList : List Ans) :
    ∀ (qs : List Q) (out : Out) (τ ρ : List (Q × Ans)) (o : Out),
      (ρ, o) ∈ partialLeaves ansList (queryVarsDT qs fun _ => .leaf out) τ →
      τ ⊆ ρ ∧ (∀ q ∈ qs, ∃ a, (q, a) ∈ ρ) ∧ (∀ p ∈ ρ, p ∈ τ ∨ p.1 ∈ qs)
  | [], out, τ, ρ, o, hmem => by
    simp only [queryVarsDT, partialLeaves, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨List.Subset.refl _, (fun _ h => nomatch h), (fun _ h => Or.inl h)⟩
  | q :: rest, out, τ, ρ, o, hmem => by
    unfold queryVarsDT partialLeaves at hmem
    cases hlu : τ.lookup q with
    | some a =>
      rw [hlu] at hmem
      obtain ⟨hsub, hqs, hsrc⟩ := partialLeaves_queryVarsDT_mem ansList rest out τ ρ o hmem
      refine ⟨hsub, fun q' hq' => ?_, fun p hp => ?_⟩
      · rcases List.mem_cons.mp hq' with rfl | hr
        · exact ⟨a, hsub (mem_of_lookup_some hlu)⟩
        · exact hqs q' hr
      · rcases hsrc p hp with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h2)
    | none =>
      rw [hlu] at hmem
      obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hmem
      obtain ⟨hsub, hqs, hsrc⟩ :=
        partialLeaves_queryVarsDT_mem ansList rest out ((q, b) :: τ) ρ o hb
      refine ⟨fun p hp => hsub (List.mem_cons_of_mem _ hp), fun q' hq' => ?_, fun p hp => ?_⟩
      · rcases List.mem_cons.mp hq' with rfl | hr
        · exact ⟨b, hsub List.mem_cons_self⟩
        · exact hqs q' hr
      · rcases hsrc p hp with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact Or.inr List.mem_cons_self
          · exact Or.inl h1'
        · exact Or.inr (List.mem_cons_of_mem _ h2)

private theorem partialLeaves_completeLonelyDT_mem {n : Nat} {Out : Type*}
    (ansList : List (Fin (2 * n + 1))) :
    ∀ (t : QueryDT (Fin (2 * n + 1)) (Fin (2 * n + 1)) Out)
      (ρ ρ' : List (Fin (2 * n + 1) × Fin (2 * n + 1))) (o : Out),
      (ρ', o) ∈ partialLeaves ansList (completeLonelyDT ρ t) ρ →
      ∀ p ∈ ρ', ∃ u, (p.2, u) ∈ ρ' ∨ (u, p.1) ∈ ρ'
  | .leaf out, ρ, ρ', o, hmem => by
    dsimp only [completeLonelyDT] at hmem
    obtain ⟨hsub, hqs, hsrc⟩ :=
      partialLeaves_queryVarsDT_mem ansList (ρ.map Prod.snd) out ρ ρ' o hmem
    intro p hp
    rcases hsrc p hp with h1 | h2
    · obtain ⟨w, hw⟩ := hqs p.2 (List.mem_map.mpr ⟨p, h1, rfl⟩)
      exact ⟨w, Or.inl hw⟩
    · obtain ⟨a, ha, ha2⟩ := List.mem_map.mp h2
      exact ⟨a.1, Or.inr (ha2 ▸ hsub ha)⟩
  | .branch q k, ρ, ρ', o, hmem => by
    cases hlu : ρ.lookup q with
    | some a =>
      simp only [completeLonelyDT, hlu] at hmem
      exact partialLeaves_completeLonelyDT_mem ansList (k a) ρ ρ' o hmem
    | none =>
      simp only [completeLonelyDT, partialLeaves, hlu] at hmem
      obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hmem
      exact partialLeaves_completeLonelyDT_mem ansList (k a) ((q, a) :: ρ) ρ' o ha

private def lonelyWitSol {n : Nat}
    (ρ : List (Fin (2 * n + 1) × Fin (2 * n + 1))) : Option (Fin (2 * n + 1)) :=
  ρ.findSome? fun p =>
    if p.1 = p.2 then some p.1
    else match ρ.lookup p.2 with
      | some w => if w ≠ p.1 then some p.1 else none
      | none => none

private theorem findSome?_mem_of_eq_some {α β : Type*} (f : α → Option β) (y : β) :
    ∀ (xs : List α), xs.findSome? f = some y → ∃ x ∈ xs, f x = some y
  | [], h => by cases h
  | x :: xs, h => by
    dsimp only [List.findSome?] at h
    cases hx : f x with
    | some b =>
      rw [hx] at h; cases h
      exact ⟨x, List.mem_cons_self, hx⟩
    | none =>
      rw [hx] at h
      obtain ⟨a, ha, hfa⟩ := findSome?_mem_of_eq_some f y xs h
      exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

private theorem findSome?_mem_eq_none {α β : Type*} (f : α → Option β) :
    ∀ (xs : List α), xs.findSome? f = none → ∀ x ∈ xs, f x = none
  | [], _, _, h => nomatch h
  | x :: xs, h, y, hy => by
    dsimp only [List.findSome?] at h
    cases hx : f x with
    | some _ => rw [hx] at h; cases h
    | none =>
      rw [hx] at h
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact findSome?_mem_eq_none f xs h y hy'

private theorem lonelyWitSol_sound {n : Nat}
    (ρ : List (Fin (2 * n + 1) × Fin (2 * n + 1))) (s : Fin (2 * n + 1))
    (hs : lonelyWitSol ρ = some s)
    (x : Fin (2 * n + 1) → Fin (2 * n + 1)) (hag : ∀ p ∈ ρ, x p.1 = p.2) :
    (lonelyProblem n).Verify x s := by
  dsimp only [lonelyWitSol] at hs
  obtain ⟨⟨u, v⟩, huv, hres⟩ := findSome?_mem_of_eq_some _ s ρ hs
  dsimp only at hres
  dsimp only [lonelyProblem, lonelyPaired]
  by_cases heq : u = v
  · subst heq
    simp only [↓reduceIte] at hres
    injection hres with hu; subst hu
    have hxu : x u = u := hag (u, u) huv
    simp [hxu]
  · simp only [heq, ↓reduceIte] at hres
    cases hlu : ρ.lookup v with
    | none => rw [hlu] at hres; cases hres
    | some w =>
      rw [hlu] at hres; dsimp only at hres
      split_ifs at hres with hwu
      injection hres with hu; subst hu
      have hxs : x u = v := hag (u, v) huv
      have hxv : x v = w := hag (v, w) (mem_of_lookup_some hlu)
      simp [hxs, hxv, hwu]

private theorem lonelyWitSol_none_closed {n : Nat}
    (ρ : List (Fin (2 * n + 1) × Fin (2 * n + 1)))
    (hnd : NodupKeys ρ)
    (hpred : ∀ p ∈ ρ, ∃ u, (p.2, u) ∈ ρ ∨ (u, p.1) ∈ ρ)
    (hnone : lonelyWitSol ρ = none) :
    ∀ u v, (u, v) ∈ ρ → u ≠ v ∧ (v, u) ∈ ρ := by
  have hcheck : ∀ a b, (a, b) ∈ ρ → a ≠ b ∧ ∀ w, ρ.lookup b = some w → w = a := by
    intro a b hab
    have hfn := findSome?_mem_eq_none _ ρ hnone (a, b) hab
    dsimp only at hfn
    constructor
    · intro heq; simp only [heq, ↓reduceIte] at hfn; cases hfn
    · intro w hw
      by_cases heq : a = b
      · simp only [heq, ↓reduceIte] at hfn; cases hfn
      · simp only [heq, ↓reduceIte] at hfn
        rw [hw] at hfn; dsimp only at hfn
        split_ifs at hfn with hwa
        exact not_not.mp hwa
  intro u v huv
  obtain ⟨hne1, hw1⟩ := hcheck u v huv
  refine ⟨hne1, ?_⟩
  rcases hpred (u, v) huv with ⟨w, hw | hw⟩
  · have heq := hw1 w (lookup_eq_some_of_mem hnd hw)
    exact heq ▸ hw
  · obtain ⟨_, hw2⟩ := hcheck w u hw
    have heq := hw2 v (lookup_eq_some_of_mem hnd huv)
    exact heq.symm ▸ hw

private def ClosedPM (n : Nat) (M : List (Fin (2 * n + 1) × Fin (2 * n + 1))) : Prop :=
  NodupKeys M ∧ ∀ u v, (u, v) ∈ M → u ≠ v ∧ (v, u) ∈ M

private def mergeClosedPM {n : Nat}
    (ρ₁ ρ₂ : List (Fin (2 * n + 1) × Fin (2 * n + 1))) :
    List (Fin (2 * n + 1) × Fin (2 * n + 1)) :=
  ρ₁ ++ ρ₂.filter fun p => decide (ρ₁.lookup p.1 = none)

private theorem mergeClosedPM_spec {n : Nat}
    (ρ₁ ρ₂ : List (Fin (2 * n + 1) × Fin (2 * n + 1)))
    (hc1 : ClosedPM n ρ₁) (hc2 : ClosedPM n ρ₂)
    (hcon : ∀ q a₁ a₂, (q, a₁) ∈ ρ₁ → (q, a₂) ∈ ρ₂ → a₁ = a₂) :
    (mergeClosedPM ρ₁ ρ₂).length ≤ ρ₁.length + ρ₂.length ∧
    ClosedPM n (mergeClosedPM ρ₁ ρ₂) ∧
    (∀ p ∈ ρ₁, p ∈ mergeClosedPM ρ₁ ρ₂) ∧
    (∀ p ∈ ρ₂, p ∈ mergeClosedPM ρ₁ ρ₂) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only [mergeClosedPM]; rw [List.length_append]
    exact Nat.add_le_add_left (List.length_filter_le _ _) _
  · dsimp only [ClosedPM, NodupKeys, mergeClosedPM]
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨hc1.1, ?_, fun q h1 q' h2 heq => ?_⟩
    · have hnd2 : (ρ₂.map Prod.fst).Nodup := hc2.1
      clear hc1 hc2 hcon
      induction ρ₂ with
      | nil => exact List.nodup_nil
      | cons p rest ih =>
        obtain ⟨hpn, hrnd⟩ := List.nodup_cons.mp hnd2
        rw [List.filter_cons]
        cases decide (ρ₁.lookup p.1 = none)
        · exact ih hrnd
        · exact List.nodup_cons.mpr ⟨fun hm => by
            obtain ⟨x, hx, hxq⟩ := List.mem_map.mp hm
            exact hpn (List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, hxq⟩), ih hrnd⟩
    · obtain ⟨p, hp, hpfst⟩ := List.mem_map.mp h2
      have hnone := of_decide_eq_true (List.mem_filter.mp hp).2
      rw [← hpfst] at heq; rw [heq] at h1
      exact not_mem_fst_of_lookup_none hnone h1
  · intro u v huv
    rcases List.mem_append.mp huv with h1 | h2
    · obtain ⟨hne, hvu⟩ := hc1.2 u v h1
      exact ⟨hne, List.mem_append_left _ hvu⟩
    · obtain ⟨hne, hvu⟩ := hc2.2 u v (List.mem_filter.mp h2).1
      refine ⟨hne, ?_⟩
      by_cases hlu : ρ₁.lookup v = none
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hvu, decide_eq_true hlu⟩)
      · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hlu
        have hwm := mem_of_lookup_some hw
        have hwu : w = u := hcon v w u hwm hvu
        subst hwu
        exact List.mem_append_left _ hwm
  · intro p hp; exact List.mem_append_left _ hp
  · intro p hp
    rcases p with ⟨u, v⟩
    by_cases hlu : ρ₁.lookup u = none
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hp, decide_eq_true hlu⟩)
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hlu
      have hwm := mem_of_lookup_some hw
      have hwv : w = v := hcon u w v hwm hp
      subst hwv
      exact List.mem_append_left _ hwm

private def freshUnmatched {V : Nat} (M : List (Fin V × Fin V)) (u : Fin V) : Fin V :=
  match (List.finRange V).filter fun w => decide (w ≠ u ∧ M.lookup w = none) with
  | w :: _ => w
  | [] => u

private theorem freshUnmatched_spec {V : Nat} {M : List (Fin V × Fin V)} {u : Fin V}
    (hlen : M.length + 2 ≤ V) :
    let w := freshUnmatched M u
    w ≠ u ∧ M.lookup w = none := by
  have hbad : ((List.finRange V).filter fun w => !(decide (w ≠ u ∧ M.lookup w = none))).length ≤
      1 + M.length := by
    have hnd : ((List.finRange V).filter fun w => !(decide (w ≠ u ∧ M.lookup w = none))).Nodup :=
      (List.nodup_finRange V).filter _
    have hsub : ((List.finRange V).filter fun w => !(decide (w ≠ u ∧ M.lookup w = none))) ⊆
        u :: M.map Prod.fst := by
      intro w hw
      have hc := (List.mem_filter.mp hw).2
      by_cases hwu : w = u
      · subst hwu; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ ?_
        have hne : M.lookup w ≠ none := fun hnone => by
          simp [hwu, hnone] at hc
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hne
        exact List.mem_map.mpr ⟨(w, a), mem_of_lookup_some ha, rfl⟩
    have hle := nodup_length_le_of_subset _ _ hnd hsub
    simpa [List.length_cons, List.length_map, Nat.add_comm] using hle
  have hsplit : ((List.finRange V).filter fun w => decide (w ≠ u ∧ M.lookup w = none)).length +
      ((List.finRange V).filter fun w => !(decide (w ≠ u ∧ M.lookup w = none))).length = V := by
    have hpart : ∀ (xs : List (Fin V)) (p : Fin V → Bool),
        (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := fun xs p => by
      induction xs with
      | nil => simp
      | cons a rest ih =>
        rw [List.filter_cons, List.filter_cons]
        cases p a <;> simp <;> omega
    simpa [List.length_finRange] using
      hpart (List.finRange V) (fun w => decide (w ≠ u ∧ M.lookup w = none))
  have hpos : 0 < ((List.finRange V).filter fun w => decide (w ≠ u ∧ M.lookup w = none)).length := by
    omega
  dsimp only [freshUnmatched]
  cases hf : (List.finRange V).filter fun w => decide (w ≠ u ∧ M.lookup w = none) with
  | nil => rw [hf, List.length_nil] at hpos; cases hpos
  | cons w rest =>
    have hmem : w ∈ (List.finRange V).filter fun w => decide (w ≠ u ∧ M.lookup w = none) := by
      rw [hf]; exact List.mem_cons_self
    exact of_decide_eq_true (List.mem_filter.mp hmem).2

private def extendClosedPM {n : Nat} :
    List (Fin (2 * n + 1) × Fin (2 * n + 1)) →
    QueryDT (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Fin (2 * n + 1)) →
    List (Fin (2 * n + 1) × Fin (2 * n + 1))
  | M, .leaf s =>
    match M.lookup s with
    | some _ => M
    | none =>
      let w := freshUnmatched M s
      (s, w) :: (w, s) :: M
  | M, .branch q k =>
    match M.lookup q with
    | some v => extendClosedPM M (k v)
    | none =>
      let w := freshUnmatched M q
      extendClosedPM ((q, w) :: (w, q) :: M) (k w)

private theorem extendClosedPM_branch_some {n : Nat}
    {M : List (Fin (2 * n + 1) × Fin (2 * n + 1))} {q v : Fin (2 * n + 1)}
    {k : Fin (2 * n + 1) → QueryDT (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Fin (2 * n + 1))}
    (h : M.lookup q = some v) :
    extendClosedPM M (.branch q k) = extendClosedPM M (k v) := by
  conv_lhs => unfold extendClosedPM
  rw [h]

private theorem extendClosedPM_branch_none {n : Nat}
    {M : List (Fin (2 * n + 1) × Fin (2 * n + 1))} {q : Fin (2 * n + 1)}
    {k : Fin (2 * n + 1) → QueryDT (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Fin (2 * n + 1))}
    (h : M.lookup q = none) :
    let w := freshUnmatched M q
    extendClosedPM M (.branch q k) = extendClosedPM ((q, w) :: (w, q) :: M) (k w) := by
  dsimp only
  conv_lhs => unfold extendClosedPM
  rw [h]

private theorem closedPM_cons2 {n : Nat} {M : List (Fin (2 * n + 1) × Fin (2 * n + 1))}
    (hc : ClosedPM n M) {u w : Fin (2 * n + 1)} (hne : w ≠ u) (hu : M.lookup u = none)
    (hw : M.lookup w = none) :
    ClosedPM n ((u, w) :: (w, u) :: M) := by
  dsimp only [ClosedPM, NodupKeys]
  refine ⟨List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨not_mem_fst_of_lookup_none hw, hc.1⟩⟩, ?_⟩
  · intro hm
    rcases List.mem_cons.mp hm with h1 | h2
    · exact hne h1.symm
    · exact not_mem_fst_of_lookup_none hu h2
  · intro a b hab
    rcases List.mem_cons.mp hab with h1 | h2
    · cases h1; exact ⟨hne.symm, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · rcases List.mem_cons.mp h2 with h2' | h3
      · cases h2'; exact ⟨hne, List.mem_cons_self⟩
      · obtain ⟨hab', hba'⟩ := hc.2 a b h3
        exact ⟨hab', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hba')⟩

private theorem extendClosedPM_spec {n : Nat} :
    ∀ (d : Nat) (M : List (Fin (2 * n + 1) × Fin (2 * n + 1)))
      (t : QueryDT (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Fin (2 * n + 1))),
      ClosedPM n M → t.DepthLe d → M.length + 2 * d + 2 ≤ 2 * n + 1 →
      let M' := extendClosedPM M t
      ClosedPM n M' ∧ (∀ p ∈ M, p ∈ M') ∧
        ∃ w, (t.eval (fun z => (M'.lookup z).getD z), w) ∈ M' := by
  intro d
  induction d with
  | zero =>
    intro M t hc ht hlen
    cases t with
    | branch _ _ => cases ht
    | leaf s =>
      dsimp only [extendClosedPM, QueryDT.eval]
      cases hlu : M.lookup s with
      | some v => exact ⟨hc, fun _ h => h, ⟨v, mem_of_lookup_some hlu⟩⟩
      | none =>
        obtain ⟨hne, hwn⟩ := freshUnmatched_spec (u := s) (by omega)
        refine ⟨closedPM_cons2 hc hne hlu hwn,
          fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp),
          ⟨freshUnmatched M s, List.mem_cons_self⟩⟩
  | succ d ih =>
    intro M t hc ht hlen
    cases t with
    | leaf s =>
      dsimp only [extendClosedPM, QueryDT.eval]
      cases hlu : M.lookup s with
      | some v => exact ⟨hc, fun _ h => h, ⟨v, mem_of_lookup_some hlu⟩⟩
      | none =>
        obtain ⟨hne, hwn⟩ := @freshUnmatched_spec (2 * n + 1) M s (by omega)
        refine ⟨closedPM_cons2 hc hne hlu hwn,
          fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp),
          ⟨freshUnmatched M s, List.mem_cons_self⟩⟩
    | branch q k =>
      dsimp only [QueryDT.eval]
      cases hlu : M.lookup q with
      | some v =>
        obtain ⟨hc', hsub, w, hw⟩ := ih M (k v) hc (ht v) (by omega)
        have hMeq : extendClosedPM M (QueryDT.branch q k) = extendClosedPM M (k v) :=
          extendClosedPM_branch_some hlu
        have hqv : (extendClosedPM M (k v)).lookup q = some v :=
          lookup_eq_some_of_mem hc'.1 (hsub (q, v) (mem_of_lookup_some hlu))
        have hxq : ((extendClosedPM M (k v)).lookup q).getD q = v := by simp [hqv]
        rw [hMeq, hxq]
        exact ⟨hc', hsub, w, hw⟩
      | none =>
        have hlen_step : M.length + 2 ≤ 2 * n + 1 := by omega
        obtain ⟨hne, hwn⟩ := @freshUnmatched_spec (2 * n + 1) M q hlen_step
        set w₀ := freshUnmatched M q
        set M1 := (q, w₀) :: (w₀, q) :: M
        have hc1 : ClosedPM n M1 := closedPM_cons2 hc hne hlu hwn
        have hlen1 : M1.length + 2 * d + 2 ≤ 2 * n + 1 := by
          simp only [M1, List.length_cons]; omega
        obtain ⟨hc', hsub, w, hw⟩ := ih M1 (k w₀) hc1 (ht w₀) hlen1
        have hMeq : extendClosedPM M (QueryDT.branch q k) = extendClosedPM M1 (k w₀) :=
          extendClosedPM_branch_none hlu
        have hqw : (extendClosedPM M1 (k w₀)).lookup q = some w₀ :=
          lookup_eq_some_of_mem hc'.1 (hsub (q, w₀) List.mem_cons_self)
        have hxq : ((extendClosedPM M1 (k w₀)).lookup q).getD q = w₀ := by simp [hqw]
        rw [hMeq, hxq]
        exact ⟨hc', fun p hp => hsub p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)), w, hw⟩

/-- `Lonely n` glueability compiler (`BECR / GHJMPRT`): any `QueryReduces qd sd (lonelyProblem n)
(pigeonProblem m)` with `2 * qd + sd < n` (`1 ≤ qd`, `1 ≤ m`) compiles directly into
`sinkOfLineProblem (2 * m)` in query/solution depth `(4 * qd * qd, max sd (2 * qd))`. -/
noncomputable def lonely_glueable_to_sinkOfLine {n qd sd m : Nat}
    (hqd : 1 ≤ qd) (hm : 1 ≤ m) (hlt : 2 * qd + sd < n)
    (r : QueryReduces qd sd (lonelyProblem n) (pigeonProblem m)) :
    QueryReduces (4 * qd * qd) (max sd (2 * qd)) (lonelyProblem n) (sinkOfLineProblem (2 * m)) := by
  have hAns : Nonempty (Fin (2 * n + 1)) := ⟨0⟩
  letI : DecidableEq (lonelyProblem n).Q := inferInstanceAs (DecidableEq (Fin (2 * n + 1)))
  letI : DecidableEq (lonelyProblem n).Ans := inferInstanceAs (DecidableEq (Fin (2 * n + 1)))
  let qt : Fin (m + 1) → QueryDT (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Fin m) := fun i => r.queryMap i
  let qht : ∀ i, (qt i).DepthLe qd := fun i => r.queryDepth i
  let hT' : ∀ i, (completeLonelyDT [] (qt i)).DepthLe (2 * qd) := fun i =>
    QueryDT.depthLe_mono (Nat.le_of_eq (Nat.zero_add (2 * qd)))
      (completeLonelyDT_depthLe qd [] (qt i) (qht i))
  let G : GlueablePigeonSpec r :=
    { ansList := List.finRange (2 * n + 1)
      ansComplete := List.mem_finRange
      d := 2 * qd
      d_pos := by omega
      T' := fun i => completeLonelyDT [] (qt i)
      T'_depth := hT'
      T'_eval := fun i x => completeLonelyDT_eval x (qt i) [] (fun _ h => nomatch h)
      witSol := fun _ ρ => lonelyWitSol ρ
      wit_sound := fun _ ρ s x hs hag => lonelyWitSol_sound ρ s hs x hag
      glue_inconsistent := fun {i₁ i₂ ρ₁ ρ₂ j} hne h1 h2 hw1 hw2 hcon => by
        let ρ₁' : List (Fin (2 * n + 1) × Fin (2 * n + 1)) := ρ₁
        let ρ₂' : List (Fin (2 * n + 1) × Fin (2 * n + 1)) := ρ₂
        let j' : Fin m := j
        let h1' : (ρ₁', j') ∈ partialLeaves (List.finRange (2 * n + 1)) (completeLonelyDT [] (qt i₁)) [] := h1
        let h2' : (ρ₂', j') ∈ partialLeaves (List.finRange (2 * n + 1)) (completeLonelyDT [] (qt i₂)) [] := h2
        have hnd1 := partialLeaves_nodupKeys (List.finRange (2 * n + 1))
          (completeLonelyDT [] (qt i₁))
          (show NodupKeys ([] : List (Fin (2 * n + 1) × Fin (2 * n + 1))) from List.nodup_nil) h1'
        have hnd2 := partialLeaves_nodupKeys (List.finRange (2 * n + 1))
          (completeLonelyDT [] (qt i₂))
          (show NodupKeys ([] : List (Fin (2 * n + 1) × Fin (2 * n + 1))) from List.nodup_nil) h2'
        have hp1 := partialLeaves_completeLonelyDT_mem (List.finRange (2 * n + 1))
          (qt i₁) [] ρ₁' j' h1'
        have hp2 := partialLeaves_completeLonelyDT_mem (List.finRange (2 * n + 1))
          (qt i₂) [] ρ₂' j' h2'
        have hc1 : ClosedPM n ρ₁' := ⟨hnd1, lonelyWitSol_none_closed ρ₁' hnd1 hp1 hw1⟩
        have hc2 : ClosedPM n ρ₂' := ⟨hnd2, lonelyWitSol_none_closed ρ₂' hnd2 hp2 hw2⟩
        have hl1 : ρ₁'.length ≤ 2 * qd := by
          have hsub := partialLeaves_length_le (List.finRange (2 * n + 1)) (hT' i₁) h1'
          simpa only [List.length_nil, Nat.zero_add] using hsub
        have hl2 : ρ₂'.length ≤ 2 * qd := by
          have hsub := partialLeaves_length_le (List.finRange (2 * n + 1)) (hT' i₂) h2'
          simpa only [List.length_nil, Nat.zero_add] using hsub
        obtain ⟨hm_len, hcM, hsub1, hsub2⟩ := mergeClosedPM_spec ρ₁' ρ₂' hc1 hc2 hcon
        let M := mergeClosedPM ρ₁' ρ₂'
        have hMlen : M.length + 2 * sd + 2 ≤ 2 * n + 1 := by
          have : M.length ≤ ρ₁'.length + ρ₂'.length := hm_len
          omega
        let sol : QueryDT (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Fin (2 * n + 1)) := r.solMap (i₁, i₂)
        have hsolDepth : sol.DepthLe sd := r.solDepth (i₁, i₂)
        obtain ⟨hcM', hsubM, w, hw⟩ := extendClosedPM_spec sd M sol hcM hsolDepth hMlen
        let M' := extendClosedPM M sol
        let x : Fin (2 * n + 1) → Fin (2 * n + 1) := fun z => (M'.lookup z).getD z
        have hx1 : ∀ p ∈ ρ₁', x p.1 = p.2 := fun p hp => by
          have hpm := hsubM p (hsub1 p hp)
          dsimp only [x, M']; rw [lookup_eq_some_of_mem hcM'.1 hpm]; rfl
        have hx2 : ∀ p ∈ ρ₂', x p.1 = p.2 := fun p hp => by
          have hpm := hsubM p (hsub2 p hp)
          dsimp only [x, M']; rw [lookup_eq_some_of_mem hcM'.1 hpm]; rfl
        have heq1 : (qt i₁).eval x = j' :=
          (completeLonelyDT_eval x (qt i₁) [] (fun _ h => nomatch h)).symm.trans
            (partialLeaves_eval (List.finRange (2 * n + 1))
              (completeLonelyDT [] (qt i₁)) x h1' hx1)
        have heq2 : (qt i₂).eval x = j' :=
          (completeLonelyDT_eval x (qt i₂) [] (fun _ h => nomatch h)).symm.trans
            (partialLeaves_eval (List.finRange (2 * n + 1))
              (completeLonelyDT [] (qt i₂)) x h2' hx2)
        have hv := r.sound x (i₁, i₂) ⟨hne, heq1.trans heq2.symm⟩
        change decide (x (sol.eval x) ≠ sol.eval x ∧ x (x (sol.eval x)) = sol.eval x) = false at hv
        let s : Fin (2 * n + 1) := sol.eval x
        obtain ⟨hne_sw, hws⟩ := hcM'.2 s w hw
        have hxs : x s = w := by
          dsimp only [x, s, M']; rw [lookup_eq_some_of_mem hcM'.1 hw]; rfl
        have hxw : x w = s := by
          dsimp only [x, M']; rw [lookup_eq_some_of_mem hcM'.1 hws]; rfl
        have hbad : decide (x s ≠ s ∧ x (x s) = s) = true := by
          rw [hxs, hxw]; exact decide_eq_true ⟨hne_sw.symm, rfl⟩
        change decide (x s ≠ s ∧ x (x s) = s) = false at hv
        rw [hbad] at hv; cases hv }
  exact QueryReduces.mono (Nat.le_of_eq (by dsimp only [G]; ring)) (le_refl _)
    (glueable_pigeon_to_sinkOfLine hm hAns r G)

end PNP.BCEIPTFNP


