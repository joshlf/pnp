/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import PNP.PebblingDAGAndBWCore
import PNP.ResolutionBlackboardSpaceCore

/-!
# Generalized Pebbling Substitution Formulas & Non-Authoritarian Gadgets (BSN 2008 Core)

Mechanizes the general `k`-ary Boolean-function pebbling substitution framework of
Ben-Sasson & Nordström (*FOCS 2008*, `doi:10.1109/focs.2008.42`; *J. ACM* 58(6), 2011) and
Nordström (*LMCS* 9(3):15, 2013, `doi:10.2168/lmcs-9(3:15)2013`):

1. **General `k`-ary Substitution Variable Encoding (`substVar`, `substVertOf`, `substCoordOf`):**
   Maps each vertex `v : Fin G.numVerts` and gadget coordinate `j : Fin k` to
   `k * v.val + j.val : Fin (k * G.numVerts)`, with exact injectivity, inverse projections
   (`substVertOf`, `substCoordOf`), and computable Boolean tuple enumeration `allBoolAssigns k`.
2. **Non-Forcing & Non-Authoritarian Boolean Functions (`IsNonForcing`, `IsNonAuthoritarian`):**
   Formalizes `m`-non-forcing Boolean functions `f : (Fin k → Bool) → Bool` (every partial
   assignment fixing at most `m` coordinates extends to both `false` and `true`) and specializes
   at `m = 1` to Ben-Sasson–Nordström's non-authoritarian property (`IsNonAuthoritarian f`).
   Proves `isNonAuthoritarian_iff`, `two_le_of_isNonAuthoritarian`, optimal `(k - 1)`-non-forcing
   for `xorGadget k` (`2 ≤ k`), non-authoritarianism for `eq2Gadget` and `maj3Gadget`, and
   authoritarianism for `idGadget`, `or2Gadget`, and `and2Gadget`.
3. **Generalized Substituted Pebbling Contradictions (`pebSubstCNF G f`):**
   Encodes source, internal propagation, and sink constraints using `forbidBlockClause`, proving
   exact constant width `cnfWidth (pebSubstCNF G f) ≤ 3 * k`, linear clause count
   `(pebSubstCNF G f).length ≤ G.numVerts * 2 ^ (3 * k) + 2 ^ k`, and universal
   unsatisfiability `pebSubstCNF_unsat` for every `G : PebDAG` and every `f`.
4. **Linear-Length Constant-Width Resolution Upper Bound (`pebSubstCNF_linear_length_const_width`):**
   Constructs a weakening-free `ResConfigProof (pebSubstCNF G f)` of length `O_k(G.numVerts)` and
   clause width `≤ 3 * k` via topological subclause elimination with zero weakening steps, and
   derives `DAGResProof` (`pebSubstCNF_dagRes_linear_const_width`) and `ResSpaceProof`
   (`pebSubstCNF_resSpace_linear_const_width`) corollaries.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BSNSubstitutionPebblingCore

open PNP
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore

/-! ## Section 1: Variable Substitution Coordinates & Finite Boolean Tuple Enumeration -/

/-- Variable index `k * v + j` corresponding to vertex `v : Fin G.numVerts` and coordinate
`j : Fin k` in a `k`-ary substituted pebbling formula over `G`. -/
def substVar {G : PebDAG} (k : Nat) (v : Fin G.numVerts) (j : Fin k) :
    Fin (k * G.numVerts) :=
  ⟨k * v.val + j.val, by
    have hv : v.val + 1 ≤ G.numVerts := v.isLt
    have hj : j.val < k := j.isLt
    calc
      k * v.val + j.val < k * v.val + k := Nat.add_lt_add_left hj (k * v.val)
      _ = k * (v.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ k * G.numVerts := Nat.mul_le_mul_left k hv⟩

/-- Injectivity of `substVar`: equality of substituted variable indices implies equality of both
vertex and gadget coordinate indices. -/
theorem substVar_inj {G : PebDAG} {k : Nat} {v₁ v₂ : Fin G.numVerts} {j₁ j₂ : Fin k}
    (h : substVar k v₁ j₁ = substVar k v₂ j₂) : v₁ = v₂ ∧ j₁ = j₂ := by
  have hval : k * v₁.val + j₁.val = k * v₂.val + j₂.val := congrArg Fin.val h
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.isLt
  have hdiv : (k * v₁.val + j₁.val) / k = v₁.val := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt j₁.isLt, Nat.add_zero]
  have hdiv' : (k * v₂.val + j₂.val) / k = v₂.val := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt j₂.isLt, Nat.add_zero]
  have hmod : (k * v₁.val + j₁.val) % k = j₁.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j₁.isLt]
  have hmod' : (k * v₂.val + j₂.val) % k = j₂.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j₂.isLt]
  constructor
  · exact Fin.ext (by rw [← hdiv, hval, hdiv'])
  · exact Fin.ext (by rw [← hmod, hval, hmod'])

/-- Equality characterization for substituted variable indices `substVar`. -/
@[simp] theorem substVar_eq_iff {G : PebDAG} {k : Nat}
    (v₁ v₂ : Fin G.numVerts) (j₁ j₂ : Fin k) :
    substVar k v₁ j₁ = substVar k v₂ j₂ ↔ v₁ = v₂ ∧ j₁ = j₂ :=
  ⟨substVar_inj, fun ⟨hv, hj⟩ => by subst hv; subst hj; rfl⟩

/-- Substituted variable indices belonging to distinct DAG vertices are always distinct. -/
theorem substVar_ne_of_vert_ne {G : PebDAG} {k : Nat}
    {v₁ v₂ : Fin G.numVerts} (hv : v₁ ≠ v₂) (j₁ j₂ : Fin k) :
    substVar k v₁ j₁ ≠ substVar k v₂ j₂ :=
  fun h => hv (substVar_inj h).1

/-- Recover the DAG vertex `v` from a variable index `u : Fin (k * G.numVerts)` when `1 ≤ k`. -/
def substVertOf {G : PebDAG} {k : Nat} (_hk : 1 ≤ k) (u : Fin (k * G.numVerts)) :
    Fin G.numVerts :=
  ⟨u.val / k, Nat.div_lt_of_lt_mul u.isLt⟩

/-- Recover the gadget coordinate `j` from a variable index `u : Fin (k * G.numVerts)` when
`1 ≤ k`. -/
def substCoordOf {G : PebDAG} {k : Nat} (hk : 1 ≤ k) (u : Fin (k * G.numVerts)) : Fin k :=
  ⟨u.val % k, Nat.mod_lt u.val hk⟩

/-- Vertex projection recovers `v` from `substVar k v j`. -/
@[simp] theorem substVertOf_substVar {G : PebDAG} {k : Nat} (hk : 1 ≤ k)
    (v : Fin G.numVerts) (j : Fin k) :
    substVertOf hk (substVar k v j) = v := by
  ext
  simp only [substVertOf, substVar]
  rw [Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

/-- Coordinate projection recovers `j` from `substVar k v j`. -/
@[simp] theorem substCoordOf_substVar {G : PebDAG} {k : Nat} (hk : 1 ≤ k)
    (v : Fin G.numVerts) (j : Fin k) :
    substCoordOf hk (substVar k v j) = j := by
  ext
  simp only [substCoordOf, substVar]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- Reconstructing a substituted variable index from its vertex and coordinate projections. -/
@[simp] theorem substVar_vert_coord {G : PebDAG} {k : Nat} (hk : 1 ≤ k)
    (u : Fin (k * G.numVerts)) :
    substVar k (substVertOf hk u) (substCoordOf hk u) = u := by
  ext
  simp only [substVar, substVertOf, substCoordOf]
  exact Nat.div_add_mod u.val k

/-- Semantic gadget value `f(α(x_{v,0}), ..., α(x_{v,k-1}))` of vertex `v` under assignment `α`. -/
def substVal {G : PebDAG} {k : Nat} (f : (Fin k → Bool) → Bool)
    (α : Assignment (k * G.numVerts)) (v : Fin G.numVerts) : Bool :=
  f (fun j => α (substVar k v j))

/-- Extend a length-`m` Boolean tuple `σ` by appending bit `b` at coordinate index `m`. -/
def snocBool {m : Nat} (σ : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool :=
  fun j => if hj : j.val < m then σ ⟨j.val, hj⟩ else b

/-- Value of `snocBool σ b` at coordinate indices `< m`. -/
theorem snocBool_lt {m : Nat} (σ : Fin m → Bool) (b : Bool) (j : Nat) (hj : j < m) :
    snocBool σ b ⟨j, Nat.lt_succ_of_lt hj⟩ = σ ⟨j, hj⟩ := by
  simp [snocBool, hj]

/-- Value of `snocBool σ b` at the final coordinate `m`. -/
theorem snocBool_last {m : Nat} (σ : Fin m → Bool) (b : Bool) :
    snocBool σ b ⟨m, Nat.lt_succ_self m⟩ = b := by
  simp [snocBool]

/-- Injectivity of `snocBool` in both the prefix tuple and the appended bit. -/
theorem snocBool_inj {m : Nat} {σ₁ σ₂ : Fin m → Bool} {b₁ b₂ : Bool}
    (h : snocBool σ₁ b₁ = snocBool σ₂ b₂) : σ₁ = σ₂ ∧ b₁ = b₂ := by
  constructor
  · funext j
    have hj := congrFun h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    simpa [snocBool, j.isLt] using hj
  · have hm := congrFun h ⟨m, Nat.lt_succ_self m⟩
    simpa [snocBool] using hm

/-- Every `(m + 1)`-tuple decomposes via `snocBool` of its `m`-prefix and last bit. -/
theorem snocBool_eta {m : Nat} (σ : Fin (m + 1) → Bool) :
    snocBool (fun j : Fin m => σ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      (σ ⟨m, Nat.lt_succ_self m⟩) = σ := by
  funext j
  by_cases hj : j.val < m
  · simp [snocBool, hj]
  · have hjeq : j.val = m := by have := j.isLt; omega
    have hjfin : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjeq
    subst hjfin
    simp [snocBool]

/-- Complete list of all `2 ^ k` Boolean assignments `Fin k → Bool`. -/
def allBoolAssigns : (k : Nat) → List (Fin k → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 =>
    ((allBoolAssigns k).map (fun σ => snocBool σ false)) ++
    ((allBoolAssigns k).map (fun σ => snocBool σ true))

/-- Every Boolean tuple `σ : Fin k → Bool` belongs to `allBoolAssigns k`. -/
theorem mem_allBoolAssigns (k : Nat) (σ : Fin k → Bool) : σ ∈ allBoolAssigns k := by
  induction k with
  | zero =>
    simp only [allBoolAssigns, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    let τ : Fin k → Bool := fun j => σ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    have hτ : τ ∈ allBoolAssigns k := ih τ
    have heq : snocBool τ (σ ⟨k, Nat.lt_succ_self k⟩) = σ := snocBool_eta σ
    rw [← heq]
    simp only [allBoolAssigns, List.mem_append, List.mem_map]
    cases hlast : σ ⟨k, Nat.lt_succ_self k⟩ with
    | false => left; exact ⟨τ, hτ, rfl⟩
    | true => right; exact ⟨τ, hτ, rfl⟩

/-- Exact length `(allBoolAssigns k).length = 2 ^ k`. -/
theorem length_allBoolAssigns (k : Nat) : (allBoolAssigns k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allBoolAssigns, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- `allBoolAssigns k` contains no duplicates. -/
theorem nodup_allBoolAssigns (k : Nat) : (allBoolAssigns k).Nodup := by
  induction k with
  | zero => exact List.nodup_singleton _
  | succ k ih =>
    simp only [allBoolAssigns, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact ih.map fun _ _ h => (snocBool_inj h).1
    · exact ih.map fun _ _ h => (snocBool_inj h).1
    · intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      obtain ⟨σ₁, _, rfl⟩ := hx
      obtain ⟨σ₂, _, rfl⟩ := hy
      have hb := (snocBool_inj hxy).2
      cases hb

/-! ## Section 2: `m`-Non-Forcing & Non-Authoritarian Boolean Functions -/

/-- Number of coordinates fixed by a partial assignment `ρ : Fin k → Option Bool`. -/
def partialFixedCard {k : Nat} (ρ : Fin k → Option Bool) : Nat :=
  (Finset.univ.filter (fun j : Fin k => (ρ j).isSome)).card

/-- A Boolean function `f : (Fin k → Bool) → Bool` is `m`-non-forcing if every partial assignment
fixing at most `m` input coordinates can be extended to achieve both `false` and `true`. -/
def IsNonForcing (m : Nat) {k : Nat} (f : (Fin k → Bool) → Bool) : Prop :=
  ∀ (ρ : Fin k → Option Bool), partialFixedCard ρ ≤ m → ∀ y : Bool,
    ∃ σ : Fin k → Bool, (∀ j b, ρ j = some b → σ j = b) ∧ f σ = y

/-- Ben-Sasson–Nordström's non-authoritarian property: `f` is `1`-non-forcing, meaning no single
input bit `x_j = b` forces `f(x)` to `false` or to `true`. -/
def IsNonAuthoritarian {k : Nat} (f : (Fin k → Bool) → Bool) : Prop :=
  IsNonForcing 1 f

/-- A Boolean function is authoritarian if it is not non-authoritarian (some single fixed input bit,
or empty input, forces the output value). -/
def IsAuthoritarian {k : Nat} (f : (Fin k → Bool) → Bool) : Prop :=
  ¬ IsNonAuthoritarian f

/-- `IsNonForcing` is downward monotone in the restriction size `m`. -/
theorem isNonForcing_mono {m₁ m₂ k : Nat} {f : (Fin k → Bool) → Bool}
    (h : m₁ ≤ m₂) (hf : IsNonForcing m₂ f) : IsNonForcing m₁ f :=
  fun ρ hcard => hf ρ (Nat.le_trans hcard h)

/-- Every non-authoritarian Boolean function is surjective onto `Bool`. -/
theorem isNonAuthoritarian_surj {k : Nat} {f : (Fin k → Bool) → Bool}
    (hf : IsNonAuthoritarian f) (y : Bool) : ∃ σ : Fin k → Bool, f σ = y := by
  have hzero : partialFixedCard (fun _ : Fin k => (none : Option Bool)) ≤ 1 := by
    simp [partialFixedCard]
  obtain ⟨σ, _, hval⟩ := hf (fun _ => none) hzero y
  exact ⟨σ, hval⟩

/-- Every non-authoritarian Boolean function allows fixing any single coordinate `j` to `b` while
still realizing either target output `y : Bool`. -/
theorem isNonAuthoritarian_single {k : Nat} {f : (Fin k → Bool) → Bool}
    (hf : IsNonAuthoritarian f) (j : Fin k) (b y : Bool) :
    ∃ σ : Fin k → Bool, σ j = b ∧ f σ = y := by
  let ρ : Fin k → Option Bool := fun i => if i = j then some b else none
  have hsub : Finset.univ.filter (fun i : Fin k => (ρ i).isSome) ⊆ ({j} : Finset (Fin k)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    dsimp only [ρ] at hx
    split_ifs at hx with hxj
    · exact Finset.mem_singleton.mpr hxj
    · cases hx.2
  have hle : partialFixedCard ρ ≤ 1 := by
    unfold partialFixedCard
    exact le_trans (Finset.card_le_card hsub) (by simp)
  obtain ⟨σ, hext, hval⟩ := hf ρ hle y
  refine ⟨σ, hext j b (by simp [ρ]), hval⟩

/-- Single-coordinate characterization of `IsNonAuthoritarian`. -/
theorem isNonAuthoritarian_iff {k : Nat} (f : (Fin k → Bool) → Bool) :
    IsNonAuthoritarian f ↔
      (∀ y : Bool, ∃ σ : Fin k → Bool, f σ = y) ∧
      (∀ (j : Fin k) (b y : Bool), ∃ σ : Fin k → Bool, σ j = b ∧ f σ = y) := by
  constructor
  · intro hf
    exact ⟨isNonAuthoritarian_surj hf, isNonAuthoritarian_single hf⟩
  · rintro ⟨hsurj, hsingle⟩ ρ hcard y
    by_cases hnone : ∀ j : Fin k, ρ j = none
    · obtain ⟨σ, hy⟩ := hsurj y
      refine ⟨σ, fun j b hjb => ?_, hy⟩
      rw [hnone j] at hjb
      cases hjb
    · push Not at hnone
      obtain ⟨j₀, hj₀⟩ := hnone
      cases hval₀ : ρ j₀ with
      | none => exact absurd hval₀ hj₀
      | some b₀ =>
        obtain ⟨σ, hσj, hσy⟩ := hsingle j₀ b₀ y
        refine ⟨σ, fun j b hjb => ?_, hσy⟩
        have hj_mem : j ∈ Finset.univ.filter (fun i : Fin k => (ρ i).isSome) := by
          simp [hjb]
        have hj0_mem : j₀ ∈ Finset.univ.filter (fun i : Fin k => (ρ i).isSome) := by
          simp [hval₀]
        have heq : j = j₀ := Finset.card_le_one.mp hcard j hj_mem j₀ hj0_mem
        subst heq
        rw [hval₀] at hjb
        cases hjb
        exact hσj

/-- Any non-authoritarian Boolean function has arity at least `2`. -/
theorem two_le_of_isNonAuthoritarian {k : Nat} {f : (Fin k → Bool) → Bool}
    (hf : IsNonAuthoritarian f) : 2 ≤ k := by
  by_contra hlt
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl
  · obtain ⟨σ₀, h0⟩ := isNonAuthoritarian_surj hf false
    obtain ⟨σ₁, h1⟩ := isNonAuthoritarian_surj hf true
    have heq : σ₀ = σ₁ := funext fun i => Fin.elim0 i
    rw [heq, h1] at h0
    cases h0
  · let j₀ : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    obtain ⟨σ₀, h0b, h0f⟩ := isNonAuthoritarian_single hf j₀ true false
    obtain ⟨σ₁, h1b, h1f⟩ := isNonAuthoritarian_single hf j₀ true true
    have heq : σ₀ = σ₁ := by
      funext i
      have hi : i = j₀ := Fin.ext (by omega)
      rw [hi, h0b, h1b]
    rw [heq, h1f] at h0f
    cases h0f

/-- `k`-ary parity (XOR) gadget `x₀ ⊕ x₁ ⊕ ... ⊕ x_{k-1}`. -/
def xorGadget (k : Nat) : (Fin k → Bool) → Bool :=
  fun σ => (List.finRange k).foldl (fun acc i => acc != σ i) false

/-- Negated `k`-ary parity (XNOR / equality for `k = 2`) gadget `!(x₀ ⊕ ... ⊕ x_{k-1})`. -/
def xnorGadget (k : Nat) : (Fin k → Bool) → Bool :=
  fun σ => !(xorGadget k σ)

/-- Binary equivalence gadget `EQ₂(x₀, x₁) = (x₀ == x₁)`. -/
def eq2Gadget : (Fin 2 → Bool) → Bool :=
  fun σ => !(σ ⟨0, by decide⟩ != σ ⟨1, by decide⟩)

/-- Ternary majority gadget `MAJ₃(x₀, x₁, x₂)`. -/
def maj3Gadget : (Fin 3 → Bool) → Bool :=
  fun σ =>
    (σ ⟨0, by decide⟩ && σ ⟨1, by decide⟩) ||
    (σ ⟨1, by decide⟩ && σ ⟨2, by decide⟩) ||
    (σ ⟨0, by decide⟩ && σ ⟨2, by decide⟩)

/-- `1`-ary identity gadget `id(x₀) = x₀`. -/
def idGadget : (Fin 1 → Bool) → Bool :=
  fun σ => σ ⟨0, by decide⟩

/-- `2`-ary disjunction gadget `OR₂(x₀, x₁) = x₀ || x₁`. -/
def or2Gadget : (Fin 2 → Bool) → Bool :=
  fun σ => σ ⟨0, by decide⟩ || σ ⟨1, by decide⟩

/-- `2`-ary conjunction gadget `AND₂(x₀, x₁) = x₀ && x₁`. -/
def and2Gadget : (Fin 2 → Bool) → Bool :=
  fun σ => σ ⟨0, by decide⟩ && σ ⟨1, by decide⟩

/-- Helper showing how `foldl (· != σ ·)` shifts its accumulator linearly over `Bool`. -/
private theorem foldl_bne_init {α : Type} (l : List α) (g : α → Bool) (a : Bool) :
    l.foldl (fun acc i => acc != g i) a = (a != l.foldl (fun acc i => acc != g i) false) := by
  induction l generalizing a with
  | nil => cases a <;> rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Bool.false_bne]
    rw [ih (a != g x), ih (g x)]
    cases a <;> cases g x <;> cases xs.foldl (fun acc i => acc != g i) false <;> rfl

/-- Updating coordinate `j` in `σ` toggles `xorGadget k σ` iff `σ j ≠ b`. -/
private theorem xorGadget_update {k : Nat} (σ : Fin k → Bool) (j : Fin k) (b : Bool) :
    xorGadget k (fun i => if i = j then b else σ i) =
      (xorGadget k σ != (σ j != b)) := by
  unfold xorGadget
  have hmem : j ∈ List.finRange k := List.mem_finRange j
  have hnd : (List.finRange k).Nodup := List.nodup_finRange k
  suffices h : ∀ (l : List (Fin k)), l.Nodup → j ∈ l →
      l.foldl (fun acc i => acc != (if i = j then b else σ i)) false =
        (l.foldl (fun acc i => acc != σ i) false != (σ j != b)) from
    h (List.finRange k) hnd hmem
  intro l
  induction l with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    intro hnd' hm
    obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd'
    simp only [List.foldl_cons, Bool.false_bne]
    by_cases hxj : x = j
    · subst hxj
      simp only [↓reduceIte]
      have hcongr : ∀ y ∈ xs, (if y = x then b else σ y) = σ y := fun y hy => by
        have hne : y ≠ x := fun h => hx_nin (h ▸ hy)
        simp [hne]
      have hfold_gen : ∀ (b0 : Bool) (ys : List (Fin k)),
          (∀ y ∈ ys, (if y = x then b else σ y) = σ y) →
          ys.foldl (fun acc i => acc != (if i = x then b else σ i)) b0 =
            ys.foldl (fun acc i => acc != σ i) b0 := by
        intro b0 ys hys
        induction ys generalizing b0 with
        | nil => rfl
        | cons z zs ihz =>
          simp only [List.foldl_cons]
          rw [hys z List.mem_cons_self]
          exact ihz _ (fun y hy => hys y (List.mem_cons_of_mem z hy))
      have hfold : xs.foldl (fun acc i => acc != (if i = x then b else σ i)) b =
          xs.foldl (fun acc i => acc != σ i) b := hfold_gen b xs hcongr
      rw [hfold, foldl_bne_init xs σ b, foldl_bne_init xs σ (σ x)]
      cases b <;> cases σ x <;> cases xs.foldl (fun acc i => acc != σ i) false <;> rfl
    · have hj_xs : j ∈ xs := by
        rcases List.mem_cons.mp hm with rfl | h
        · exact absurd rfl hxj
        · exact h
      simp only [hxj, ↓reduceIte]
      rw [foldl_bne_init xs (fun i => if i = j then b else σ i) (σ x),
          ih hxs_nd hj_xs, foldl_bne_init xs σ (σ x)]
      cases σ x <;> cases σ j <;> cases b <;>
        cases xs.foldl (fun acc i => acc != σ i) false <;> rfl

/-- `xorGadget k` is `(k - 1)`-non-forcing for every `1 ≤ k`: leaving any single coordinate
unfixed allows realizing both `false` and `true`. -/
theorem xorGadget_isNonForcing_pred {k : Nat} (hk : 1 ≤ k) :
    IsNonForcing (k - 1) (xorGadget k) := by
  intro ρ hcard y
  unfold partialFixedCard at hcard
  have hlt : (Finset.univ.filter (fun j : Fin k => (ρ j).isSome)).card < k := by omega
  have hnot : Finset.univ.filter (fun j : Fin k => (ρ j).isSome) ≠ Finset.univ := by
    intro heq
    rw [heq, Finset.card_univ, Fintype.card_fin] at hlt
    exact Nat.lt_irrefl k hlt
  have hex : ∃ j₀ : Fin k, ρ j₀ = none := by
    by_contra hall
    push Not at hall
    apply hnot
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases h : ρ j with
    | none => exact absurd h (hall j)
    | some _ => rfl
  obtain ⟨j₀, hj₀⟩ := hex
  let base : Fin k → Bool := fun j => (ρ j).getD false
  let targetBit : Bool := if xorGadget k base = y then base j₀ else !(base j₀)
  let σ : Fin k → Bool := fun j => if j = j₀ then targetBit else base j
  refine ⟨σ, fun j b hjb => ?_, ?_⟩
  · have hne : j ≠ j₀ := fun h => by subst h; rw [hj₀] at hjb; cases hjb
    simp [σ, hne, base, hjb]
  · dsimp only [σ]
    rw [xorGadget_update base j₀ targetBit]
    dsimp only [targetBit]
    by_cases hy : xorGadget k base = y
    · simp only [hy, ↓reduceIte]
      cases h1 : xorGadget k base <;> cases h2 : base j₀ <;> simp_all
    · simp only [hy, ↓reduceIte]
      cases h1 : xorGadget k base <;> cases h2 : y <;> cases h3 : base j₀ <;> simp_all

/-- `xorGadget k` is non-authoritarian for every `2 ≤ k`. -/
theorem xorGadget_isNonAuthoritarian {k : Nat} (hk : 2 ≤ k) :
    IsNonAuthoritarian (xorGadget k) :=
  isNonForcing_mono (by omega) (xorGadget_isNonForcing_pred (by omega))

/-- `xnorGadget k` is `(k - 1)`-non-forcing for every `1 ≤ k`. -/
theorem xnorGadget_isNonForcing_pred {k : Nat} (hk : 1 ≤ k) :
    IsNonForcing (k - 1) (xnorGadget k) := by
  intro ρ hcard y
  obtain ⟨σ, hext, hval⟩ := xorGadget_isNonForcing_pred hk ρ hcard (!y)
  refine ⟨σ, hext, ?_⟩
  simp [xnorGadget, hval]

/-- `eq2Gadget` is non-authoritarian. -/
theorem eq2Gadget_isNonAuthoritarian : IsNonAuthoritarian eq2Gadget := by
  rw [isNonAuthoritarian_iff]
  constructor
  · intro y
    cases y
    · exact ⟨fun j => j.val == 0, by decide⟩
    · exact ⟨fun _ => false, by decide⟩
  · intro j b y
    fin_cases j <;> cases b <;> cases y
    · refine ⟨fun i => if i = ⟨0, by decide⟩ then false else true, rfl, by decide⟩
    · refine ⟨fun _ => false, rfl, by decide⟩
    · refine ⟨fun i => if i = ⟨0, by decide⟩ then true else false, rfl, by decide⟩
    · refine ⟨fun _ => true, rfl, by decide⟩
    · refine ⟨fun i => if i = ⟨1, by decide⟩ then false else true, rfl, by decide⟩
    · refine ⟨fun _ => false, rfl, by decide⟩
    · refine ⟨fun i => if i = ⟨1, by decide⟩ then true else false, rfl, by decide⟩
    · refine ⟨fun _ => true, rfl, by decide⟩

/-- `maj3Gadget` is non-authoritarian. -/
theorem maj3Gadget_isNonAuthoritarian : IsNonAuthoritarian maj3Gadget := by
  rw [isNonAuthoritarian_iff]
  constructor
  · intro y
    cases y
    · exact ⟨fun _ => false, by decide⟩
    · exact ⟨fun _ => true, by decide⟩
  · intro j b y
    fin_cases j <;> cases b <;> cases y
    · exact ⟨fun _ => false, rfl, by decide⟩
    · exact ⟨fun i => i.val ≠ 0, rfl, by decide⟩
    · exact ⟨fun i => i.val == 0, rfl, by decide⟩
    · exact ⟨fun _ => true, rfl, by decide⟩
    · exact ⟨fun _ => false, rfl, by decide⟩
    · exact ⟨fun i => i.val ≠ 1, rfl, by decide⟩
    · exact ⟨fun i => i.val == 1, rfl, by decide⟩
    · exact ⟨fun _ => true, rfl, by decide⟩
    · exact ⟨fun _ => false, rfl, by decide⟩
    · exact ⟨fun i => i.val ≠ 2, rfl, by decide⟩
    · exact ⟨fun i => i.val == 2, rfl, by decide⟩
    · exact ⟨fun _ => true, rfl, by decide⟩

/-- `maj3Gadget` fails `2`-non-forcing: fixing two inputs to `true` forces output `true`. -/
theorem maj3Gadget_not_isNonForcing2 : ¬ IsNonForcing 2 maj3Gadget := by
  intro hf
  let ρ : Fin 3 → Option Bool := fun i =>
    if i = ⟨0, by decide⟩ then some true
    else if i = ⟨1, by decide⟩ then some true
    else none
  have hle : partialFixedCard ρ ≤ 2 := by
    unfold partialFixedCard
    have hsub : Finset.univ.filter (fun j : Fin 3 => (ρ j).isSome) ⊆
        ({(⟨0, by decide⟩ : Fin 3), (⟨1, by decide⟩ : Fin 3)} : Finset (Fin 3)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ρ] at hi
      split_ifs at hi with h0 h1
      · simp [h0]
      · simp [h1]
      · cases hi
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  obtain ⟨σ, hext, hval⟩ := hf ρ hle false
  have h0 : σ 0 = true := hext ⟨0, by decide⟩ true (by simp [ρ])
  have h1 : σ 1 = true := hext ⟨1, by decide⟩ true (by simp [ρ])
  have hmaj : maj3Gadget σ = true := by
    simp [maj3Gadget, h0, h1]
  rw [hmaj] at hval
  cases hval

/-- `idGadget` is authoritarian (single-variable projection has arity `1`). -/
theorem idGadget_isAuthoritarian : IsAuthoritarian idGadget := by
  intro hf
  have h2 := two_le_of_isNonAuthoritarian hf
  omega

/-- `or2Gadget` is authoritarian: setting either coordinate to `true` forces output `true`. -/
theorem or2Gadget_isAuthoritarian : IsAuthoritarian or2Gadget := by
  intro hf
  obtain ⟨σ, h0, hval⟩ := isNonAuthoritarian_single hf ⟨0, by decide⟩ true false
  have h0' : σ 0 = true := h0
  have hor : or2Gadget σ = true := by simp [or2Gadget, h0']
  rw [hor] at hval
  cases hval

/-- `and2Gadget` is authoritarian: setting either coordinate to `false` forces output `false`. -/
theorem and2Gadget_isAuthoritarian : IsAuthoritarian and2Gadget := by
  intro hf
  obtain ⟨σ, h0, hval⟩ := isNonAuthoritarian_single hf ⟨0, by decide⟩ false true
  have h0' : σ 0 = false := h0
  have hand : and2Gadget σ = false := by simp [and2Gadget, h0']
  rw [hand] at hval
  cases hval

/-! ## Section 3: Generalized Substituted Pebbling Contradictions `pebSubstCNF G f` -/

/-- Clause forbidding the local `k`-bit block `(fun j => α (vars j))` from equaling `σ`. -/
def forbidBlockClause {n k : Nat} (vars : Fin k → Fin n) (σ : Fin k → Bool) : Clause n :=
  (List.finRange k).map (fun j => ⟨vars j, !(σ j)⟩)

/-- Prefix clause forbidding the first `m` coordinates `(j.val < m)` of `(fun j => α (vars j))`
from agreeing with `σ`. -/
def partialForbidClause {n k : Nat} (vars : Fin k → Fin n) (m : Nat)
    (σ : Fin k → Bool) : Clause n :=
  ((List.finRange k).filter (fun j => decide (j.val < m))).map (fun j => ⟨vars j, !(σ j)⟩)

/-- Exact length of `forbidBlockClause`. -/
theorem forbidBlockClause_length {n k : Nat} (vars : Fin k → Fin n) (σ : Fin k → Bool) :
    (forbidBlockClause vars σ).length = k := by
  simp [forbidBlockClause]

/-- Length of `partialForbidClause` is bounded by `k`. -/
theorem partialForbidClause_length_le {n k : Nat} (vars : Fin k → Fin n) (m : Nat)
    (σ : Fin k → Bool) : (partialForbidClause vars m σ).length ≤ k := by
  unfold partialForbidClause
  rw [List.length_map]
  exact le_trans (List.length_filter_le ..) (by simp)

/-- At `m = 0`, `partialForbidClause` is the empty clause. -/
@[simp] theorem partialForbidClause_zero {n k : Nat} (vars : Fin k → Fin n)
    (σ : Fin k → Bool) : partialForbidClause vars 0 σ = [] := by
  simp [partialForbidClause]

/-- At `m = k`, `partialForbidClause` coincides with `forbidBlockClause`. -/
theorem partialForbidClause_k {n k : Nat} (vars : Fin k → Fin n) (σ : Fin k → Bool) :
    partialForbidClause vars k σ = forbidBlockClause vars σ := by
  unfold partialForbidClause forbidBlockClause
  have hf : (List.finRange k).filter (fun j => decide (j.val < k)) = List.finRange k := by
    rw [List.filter_eq_self]
    intro j _
    exact decide_eq_true j.isLt
  rw [hf]

/-- Evaluation of `forbidBlockClause`: false iff `fun j => α (vars j)` equals `σ`. -/
theorem forbidBlockClause_eval_false_iff {n k : Nat} (vars : Fin k → Fin n)
    (σ : Fin k → Bool) (α : Assignment n) :
    Clause.eval (forbidBlockClause vars σ) α = false ↔ (fun j => α (vars j)) = σ := by
  unfold forbidBlockClause Clause.eval Lit.eval
  simp only [List.any_eq_false, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro h
    funext j
    have hj := h j
    cases ha : α (vars j) <;> cases hb : σ j <;> simp_all
  · intro h j
    have hj := congrFun h j
    rw [hj]
    cases σ j <;> decide

/-- Evaluation of `forbidBlockClause`: true iff `(fun j => α (vars j)) ≠ σ`. -/
theorem forbidBlockClause_eval_iff {n k : Nat} (vars : Fin k → Fin n)
    (σ : Fin k → Bool) (α : Assignment n) :
    Clause.eval (forbidBlockClause vars σ) α = true ↔ (fun j => α (vars j)) ≠ σ := by
  rw [← Bool.not_eq_false, forbidBlockClause_eval_false_iff]

/-- Evaluation of clause concatenation as disjunction of clause evaluations. -/
theorem clauseEval_append {n : Nat} (c₁ c₂ : Clause n) (α : Assignment n) :
    Clause.eval (c₁ ++ c₂) α = (Clause.eval c₁ α || Clause.eval c₂ α) := by
  simp [Clause.eval, List.any_append]

/-- Source clauses for vertex `v`: forbid every `σ` with `f σ = false`. -/
def pebSubstSourceClauses (G : PebDAG) {k : Nat} (f : (Fin k → Bool) → Bool)
    (v : Fin G.numVerts) : List (Clause (k * G.numVerts)) :=
  ((allBoolAssigns k).filter (fun σ => !(f σ))).map
    (fun σ => forbidBlockClause (substVar k v) σ)

/-- Internal propagation clauses at `v` with parents `(u, w)`: forbid every `(σu, σw, σv)`
satisfying `f σu = true`, `f σw = true`, and `f σv = false`. -/
def pebSubstInternalClauses (G : PebDAG) {k : Nat} (f : (Fin k → Bool) → Bool)
    (u w v : Fin G.numVerts) : List (Clause (k * G.numVerts)) :=
  ((allBoolAssigns k).filter (fun σ => f σ)).flatMap fun σu =>
    ((allBoolAssigns k).filter (fun σ => f σ)).flatMap fun σw =>
      ((allBoolAssigns k).filter (fun σ => !(f σ))).map fun σv =>
        forbidBlockClause (substVar k u) σu ++
        forbidBlockClause (substVar k w) σw ++
        forbidBlockClause (substVar k v) σv

/-- CNF clauses emitted for vertex `v` of `G`. -/
def pebSubstVertexClauses (G : PebDAG) {k : Nat} (f : (Fin k → Bool) → Bool)
    (v : Fin G.numVerts) : List (Clause (k * G.numVerts)) :=
  match G.parents v with
  | none => pebSubstSourceClauses G f v
  | some (u, w) => pebSubstInternalClauses G f u w v

/-- Sink clauses forbidding `substVal f α G.sink = true`. -/
def pebSubstSinkClauses (G : PebDAG) {k : Nat} (f : (Fin k → Bool) → Bool) :
    List (Clause (k * G.numVerts)) :=
  ((allBoolAssigns k).filter (fun σ => f σ)).map
    (fun σ => forbidBlockClause (substVar k G.sink) σ)

/-- Generalized `f`-substituted pebbling contradiction `pebSubstCNF G f` over `k * G.numVerts`
Boolean variables. -/
def pebSubstCNF (G : PebDAG) {k : Nat} (f : (Fin k → Bool) → Bool) :
    CNF (k * G.numVerts) :=
  ((List.finRange G.numVerts).flatMap (pebSubstVertexClauses G f)) ++ pebSubstSinkClauses G f

/-- Every source clause has length `k`. -/
theorem pebSubstSourceClauses_length {G : PebDAG} {k : Nat} {f : (Fin k → Bool) → Bool}
    {v : Fin G.numVerts} {c : Clause (k * G.numVerts)}
    (hc : c ∈ pebSubstSourceClauses G f v) : c.length ≤ 3 * k := by
  simp only [pebSubstSourceClauses, List.mem_map] at hc
  obtain ⟨σ, _, rfl⟩ := hc
  rw [forbidBlockClause_length]
  omega

/-- Every internal propagation clause has length `3 * k`. -/
theorem pebSubstInternalClauses_length {G : PebDAG} {k : Nat} {f : (Fin k → Bool) → Bool}
    {u w v : Fin G.numVerts} {c : Clause (k * G.numVerts)}
    (hc : c ∈ pebSubstInternalClauses G f u w v) : c.length ≤ 3 * k := by
  simp only [pebSubstInternalClauses, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨σu, _, σw, _, σv, _, rfl⟩ := hc
  simp only [List.length_append, forbidBlockClause_length]
  omega

/-- Every sink clause has length `k`. -/
theorem pebSubstSinkClauses_length {G : PebDAG} {k : Nat} {f : (Fin k → Bool) → Bool}
    {c : Clause (k * G.numVerts)} (hc : c ∈ pebSubstSinkClauses G f) : c.length ≤ 3 * k := by
  simp only [pebSubstSinkClauses, List.mem_map] at hc
  obtain ⟨σ, _, rfl⟩ := hc
  rw [forbidBlockClause_length]
  omega

/-- Every clause in `pebSubstCNF G f` has length at most `3 * k`. -/
theorem pebSubstCNF_clause_length_le {G : PebDAG} {k : Nat} {f : (Fin k → Bool) → Bool}
    {c : Clause (k * G.numVerts)} (hc : c ∈ pebSubstCNF G f) : c.length ≤ 3 * k := by
  simp only [pebSubstCNF, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hc
  rcases hc with ⟨v, hv⟩ | hsink
  · unfold pebSubstVertexClauses at hv
    cases hp : G.parents v with
    | none => rw [hp] at hv; exact pebSubstSourceClauses_length hv
    | some uw => rw [hp] at hv; exact pebSubstInternalClauses_length hv
  · exact pebSubstSinkClauses_length hsink

/-- Constant width bound: `cnfWidth (pebSubstCNF G f) ≤ 3 * k`. -/
theorem cnfWidth_pebSubstCNF_le (G : PebDAG) {k : Nat} (f : (Fin k → Bool) → Bool) :
    cnfWidth (pebSubstCNF G f) ≤ 3 * k :=
  cnfWidth_le_of_all fun _ hc =>
    le_trans (clauseWidth_le_length _) (pebSubstCNF_clause_length_le hc)

/-- Number of clauses emitted for any single vertex is at most `2 ^ (3 * k)`. -/
private theorem pebSubstVertexClauses_length_le (G : PebDAG) {k : Nat}
    (f : (Fin k → Bool) → Bool) (v : Fin G.numVerts) :
    (pebSubstVertexClauses G f v).length ≤ 2 ^ (3 * k) := by
  have h2le : 2 ^ k ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow3 : 2 ^ k * (2 ^ k * 2 ^ k) = 2 ^ (3 * k) := by
    calc
      2 ^ k * (2 ^ k * 2 ^ k) = 2 ^ k * 2 ^ (k + k) := by rw [Nat.pow_add]
      _ = 2 ^ (k + (k + k)) := by rw [← Nat.pow_add]
      _ = 2 ^ (3 * k) := by congr 1; omega
  have hlen_filt : ∀ p : (Fin k → Bool) → Bool,
      ((allBoolAssigns k).filter p).length ≤ 2 ^ k := fun p =>
    le_trans (List.length_filter_le ..) (le_of_eq (length_allBoolAssigns k))
  unfold pebSubstVertexClauses
  cases G.parents v with
  | none =>
    simp only [pebSubstSourceClauses, List.length_map]
    exact le_trans (hlen_filt _) h2le
  | some uw =>
    dsimp only [pebSubstInternalClauses]
    have hinner : ∀ σu σw,
        (((allBoolAssigns k).filter (fun σ => !(f σ))).map fun σv =>
          forbidBlockClause (substVar k uw.1) σu ++
          forbidBlockClause (substVar k uw.2) σw ++
          forbidBlockClause (substVar k v) σv).length ≤ 2 ^ k := by
      intro _ _
      rw [List.length_map]
      exact hlen_filt _
    have hflat_le : ∀ {α β : Type} (xs : List α) (g : α → List β) (B : Nat),
        (∀ x ∈ xs, (g x).length ≤ B) → (xs.flatMap g).length ≤ xs.length * B := by
      intro α β xs g B hg
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        exact Nat.add_le_add (ih fun y hy => hg y (List.mem_cons_of_mem x hy))
          (hg x List.mem_cons_self) |> fun h => by omega
    have hmid : ∀ σu,
        (((allBoolAssigns k).filter (fun σ => f σ)).flatMap fun σw =>
          ((allBoolAssigns k).filter (fun σ => !(f σ))).map fun σv =>
            forbidBlockClause (substVar k uw.1) σu ++
            forbidBlockClause (substVar k uw.2) σw ++
            forbidBlockClause (substVar k v) σv).length ≤ 2 ^ k * 2 ^ k := by
      intro σu
      refine le_trans (hflat_le _ _ (2 ^ k) fun σw _ => hinner σu σw) ?_
      exact Nat.mul_le_mul_right _ (hlen_filt _)
    refine le_trans (hflat_le _ _ (2 ^ k * 2 ^ k) fun σu _ => hmid σu) ?_
    calc
      ((allBoolAssigns k).filter (fun σ => f σ)).length * (2 ^ k * 2 ^ k)
          ≤ 2 ^ k * (2 ^ k * 2 ^ k) := Nat.mul_le_mul_right _ (hlen_filt _)
      _ = 2 ^ (3 * k) := hpow3

/-- Linear clause-count bound in `G.numVerts` for fixed arity `k`:
`(pebSubstCNF G f).length ≤ G.numVerts * 2 ^ (3 * k) + 2 ^ k`. -/
theorem pebSubstCNF_length_le (G : PebDAG) {k : Nat} (f : (Fin k → Bool) → Bool) :
    (pebSubstCNF G f).length ≤ G.numVerts * 2 ^ (3 * k) + 2 ^ k := by
  unfold pebSubstCNF
  rw [List.length_append]
  have hflat : ∀ (vs : List (Fin G.numVerts)),
      (vs.flatMap (pebSubstVertexClauses G f)).length ≤ vs.length * 2 ^ (3 * k) := by
    intro vs
    induction vs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := pebSubstVertexClauses_length_le G f x
      omega
  have hv := hflat (List.finRange G.numVerts)
  rw [List.length_finRange] at hv
  have hs : (pebSubstSinkClauses G f).length ≤ 2 ^ k := by
    simp only [pebSubstSinkClauses, List.length_map]
    exact le_trans (List.length_filter_le ..) (le_of_eq (length_allBoolAssigns k))
  omega

/-- Source clauses hold under `α` iff `substVal f α v = true`. -/
theorem pebSubstSourceClauses_eval_iff {G : PebDAG} {k : Nat} {f : (Fin k → Bool) → Bool}
    (α : Assignment (k * G.numVerts)) (v : Fin G.numVerts) :
    (∀ c ∈ pebSubstSourceClauses G f v, Clause.eval c α = true) ↔
      substVal f α v = true := by
  simp only [pebSubstSourceClauses, List.mem_map, List.mem_filter, Bool.not_eq_true',
    forall_exists_index, and_imp]
  constructor
  · intro h
    cases hval : substVal f α v with
    | true => rfl
    | false =>
      have hfalse := h (forbidBlockClause (substVar k v) (fun j => α (substVar k v j)))
        (fun j => α (substVar k v j)) (mem_allBoolAssigns k _) hval rfl
      rw [forbidBlockClause_eval_iff] at hfalse
      exact absurd rfl hfalse
  · intro h _ σ _ hσf rfl
    rw [forbidBlockClause_eval_iff]
    intro heq
    have hf : substVal f α v = f σ := by unfold substVal; rw [heq]
    rw [h, hσf] at hf
    cases hf

/-- Internal clauses at `v` (`u`, `w`) hold iff `(substVal f α u ∧ substVal f α w) → substVal f α v`. -/
theorem pebSubstInternalClauses_eval_iff {G : PebDAG} {k : Nat} {f : (Fin k → Bool) → Bool}
    (α : Assignment (k * G.numVerts)) (u w v : Fin G.numVerts) :
    (∀ c ∈ pebSubstInternalClauses G f u w v, Clause.eval c α = true) ↔
      (substVal f α u = true → substVal f α w = true → substVal f α v = true) := by
  simp only [pebSubstInternalClauses, List.mem_flatMap, List.mem_map, List.mem_filter,
    Bool.not_eq_true', forall_exists_index, and_imp]
  constructor
  · intro h hu hw
    cases hv : substVal f α v with
    | true => rfl
    | false =>
      let σu := fun j => α (substVar k u j)
      let σw := fun j => α (substVar k w j)
      let σv := fun j => α (substVar k v j)
      have hcl := h _ σu (mem_allBoolAssigns k σu) hu σw (mem_allBoolAssigns k σw) hw
        σv (mem_allBoolAssigns k σv) hv rfl
      simp only [clauseEval_append, Bool.or_eq_true, forbidBlockClause_eval_iff] at hcl
      rcases hcl with (hne | hne) | hne <;> exact absurd rfl hne
  · intro h _ σu _ hfu σw _ hfw σv _ hfv rfl
    simp only [clauseEval_append, Bool.or_eq_true, forbidBlockClause_eval_iff]
    by_cases hu : (fun j => α (substVar k u j)) = σu
    · by_cases hw : (fun j => α (substVar k w j)) = σw
      · right
        intro hv
        have h1 : substVal f α u = true := by unfold substVal; rw [hu, hfu]
        have h2 : substVal f α w = true := by unfold substVal; rw [hw, hfw]
        have h3 : substVal f α v = false := by unfold substVal; rw [hv, hfv]
        have h4 := h h1 h2
        rw [h3] at h4
        cases h4
      · left; right; exact hw
    · left; left; exact hu

/-- Sink clauses hold under `α` iff `substVal f α G.sink = false`. -/
theorem pebSubstSinkClauses_eval_iff {G : PebDAG} {k : Nat} {f : (Fin k → Bool) → Bool}
    (α : Assignment (k * G.numVerts)) :
    (∀ c ∈ pebSubstSinkClauses G f, Clause.eval c α = true) ↔
      substVal f α G.sink = false := by
  simp only [pebSubstSinkClauses, List.mem_map, List.mem_filter, forall_exists_index, and_imp]
  constructor
  · intro h
    cases hval : substVal f α G.sink with
    | false => rfl
    | true =>
      have hcl := h _ (fun j => α (substVar k G.sink j)) (mem_allBoolAssigns k _) hval rfl
      rw [forbidBlockClause_eval_iff] at hcl
      exact absurd rfl hcl
  · intro h _ σ _ hσt rfl
    rw [forbidBlockClause_eval_iff]
    intro heq
    have hf : substVal f α G.sink = true := by unfold substVal; rw [heq, hσt]
    rw [h] at hf
    cases hf

/-- **Universal Unsatisfiability (`pebSubstCNF_unsat`):**
`pebSubstCNF G f` is unsatisfiable for EVERY fan-in-`2` DAG `G` and EVERY Boolean gadget
`f : (Fin k → Bool) → Bool`. -/
theorem pebSubstCNF_unsat (G : PebDAG) {k : Nat} (f : (Fin k → Bool) → Bool) :
    CNF.Unsatisfiable (pebSubstCNF G f) := by
  intro α
  by_contra hne
  have hsat : ∀ c ∈ pebSubstCNF G f, Clause.eval c α = true := by
    intro c hc
    cases hce : Clause.eval c α with
    | true => rfl
    | false =>
      have hcf : (pebSubstCNF G f).eval α = false := by
        simp only [CNF.eval, List.all_eq_false]
        exact ⟨c, hc, by simp [hce]⟩
      exact absurd hcf hne
  have hvert : ∀ (m : Nat) (v : Fin G.numVerts), v.val < m → substVal f α v = true := by
    intro m
    induction m with
    | zero => intro v hv; omega
    | succ m ih =>
      intro v hv
      have hvc : pebSubstVertexClauses G f v ⊆ pebSubstCNF G f := fun c hc => by
        simp only [pebSubstCNF, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        left
        exact ⟨v, hc⟩
      have hsat_v : ∀ c ∈ pebSubstVertexClauses G f v, Clause.eval c α = true :=
        fun c hc => hsat c (hvc hc)
      unfold pebSubstVertexClauses at hsat_v
      cases hp : G.parents v with
      | none =>
        rw [hp] at hsat_v
        exact (pebSubstSourceClauses_eval_iff α v).mp hsat_v
      | some uw =>
        rw [hp] at hsat_v
        obtain ⟨hu_lt, hw_lt⟩ := G.acyclic v uw.1 uw.2 hp
        exact (pebSubstInternalClauses_eval_iff α uw.1 uw.2 v).mp hsat_v
          (ih uw.1 (by omega)) (ih uw.2 (by omega))
  have hsink_true : substVal f α G.sink = true := hvert G.numVerts G.sink G.sink.isLt
  have hsink_sat : ∀ c ∈ pebSubstSinkClauses G f, Clause.eval c α = true := fun c hc => by
    apply hsat
    simp only [pebSubstCNF, List.mem_append]
    right
    exact hc
  have hsink_false : substVal f α G.sink = false := (pebSubstSinkClauses_eval_iff α).mp hsink_sat
  rw [hsink_true] at hsink_false
  cases hsink_false

/-! ## Section 4: Linear-Length & Constant-Width Resolution Refutations of `pebSubstCNF` -/

private theorem getD_append_left {α : Type} (l₁ l₂ : List α) {i : Nat} (d : α)
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_self {α : Type} (l₁ : List α) (x : α) (l₂ : List α) (d : α) :
    ((l₁ ++ [x]) ++ l₂).getD l₁.length d = x := by
  simp [List.getD_eq_getElem?_getD]

private theorem getElem_eq_getD {α : Type} (l : List α) {i : Nat} (hi : i < l.length) (d : α) :
    l[i] = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- Helper: truncate a `k`-bit assignment prefix `Fin m → Bool` (`m ≤ k`) with `false` above `m`. -/
private def padAssign {m k : Nat} (_hm : m ≤ k) (σ : Fin m → Bool) : Fin k → Bool :=
  fun j => if hj : j.val < m then σ ⟨j.val, hj⟩ else false

private theorem padAssign_snoc_lt {m k : Nat} (hm : m + 1 ≤ k) (σ : Fin m → Bool) (b : Bool)
    {j : Fin k} (hj : j.val < m) :
    padAssign hm (snocBool σ b) j = padAssign (Nat.le_of_lt hm) σ j := by
  have hj1 : j.val < m + 1 := Nat.lt_succ_of_lt hj
  simp [padAssign, hj, hj1, snocBool]

private theorem padAssign_snoc_eq {m k : Nat} (hm : m + 1 ≤ k) (σ : Fin m → Bool) (b : Bool) :
    padAssign hm (snocBool σ b) ⟨m, hm⟩ = b := by
  have hlt : m < m + 1 := Nat.lt_succ_self m
  simp [padAssign, hlt, snocBool]

private theorem mem_partialForbid_succ_iff {n k : Nat} {vars : Fin k → Fin n}
    (_hvars_inj : ∀ j₁ j₂, vars j₁ = vars j₂ → j₁ = j₂)
    {m : Nat} (hm : m + 1 ≤ k) (σ : Fin m → Bool) (b : Bool) (lt : Lit n) :
    lt ∈ partialForbidClause vars (m + 1) (padAssign hm (snocBool σ b)) ↔
      lt = ⟨vars ⟨m, hm⟩, !b⟩ ∨
      lt ∈ partialForbidClause vars m (padAssign (Nat.le_of_lt hm) σ) := by
  simp only [partialForbidClause, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj_lt, rfl⟩
    by_cases hj : j.val < m
    · right
      refine ⟨j, hj, ?_⟩
      simp only [Lit.mk.injEq, true_and]
      exact congrArg Bool.not (padAssign_snoc_lt hm σ b hj).symm
    · left
      have hjeq : j.val = m := by omega
      have hjfin : j = ⟨m, hm⟩ := Fin.ext hjeq
      subst hjfin
      rw [padAssign_snoc_eq hm σ b]
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · refine ⟨⟨m, hm⟩, Nat.lt_succ_self m, ?_⟩
      rw [padAssign_snoc_eq hm σ b]
    · refine ⟨j, Nat.lt_succ_of_lt hj, ?_⟩
      simp only [Lit.mk.injEq, true_and]
      exact congrArg Bool.not (padAssign_snoc_lt hm σ b hj)

private theorem clauseWidth_le_of_sublist_bound {n : Nat} {c target : Clause n}
    (hsub : ∀ lt ∈ c, lt ∈ target) : clauseWidth c ≤ target.length :=
  le_trans (clauseWidth_subset_le hsub) (clauseWidth_le_length target)

/-- Download layer over `allBoolAssigns k`: for each `σ ∈ xs`, either reuse an existing blackboard
slot (`Sum.inl idx`) or download an axiom clause (`Sum.inr ax`) covering `pref ++ forbidBlock vars σ`.
Maintains `resConfigRun` as a strict append extension so all prior slot indices stay valid. -/
private def downloadAssignList {n k : Nat} (xs : List (Fin k → Bool))
    (cfg : List (Clause n)) (spec : (Fin k → Bool) → Sum Nat (Clause n)) :
    List (ResConfigStep n) × ((Fin k → Bool) → Nat) :=
  match xs with
  | [] => ([], fun _ => 0)
  | x :: xs' =>
    match spec x with
    | .inl i =>
      let (ss, slot) := downloadAssignList xs' cfg spec
      (ss, fun σ => if σ = x then i else slot σ)
    | .inr ax =>
      let idxNew := cfg.length
      let (ss, slot) := downloadAssignList xs' (cfg ++ [ax]) spec
      (.download ax :: ss, fun σ => if σ = x then idxNew else slot σ)

private theorem downloadAssignList_spec {n k : Nat} (cnf : CNF n)
    (vars : Fin k → Fin n) (pref : Clause n) (maxW : Nat)
    (hprefW : pref.length + k ≤ maxW)
    (xs : List (Fin k → Bool)) (cfg : List (Clause n))
    (hcfgW : cfgMaxWidth cfg ≤ maxW)
    (spec : (Fin k → Bool) → Sum Nat (Clause n))
    (hspec : ∀ σ,
      (∀ i, spec σ = .inl i →
        i < cfg.length ∧ ∀ lt ∈ cfg.getD i [], lt ∈ pref ++ forbidBlockClause vars σ) ∧
      (∀ ax, spec σ = .inr ax →
        ax ∈ cnf ∧ ∀ lt ∈ ax, lt ∈ pref ++ forbidBlockClause vars σ)) :
    let (ss, slot) := downloadAssignList xs cfg spec
    ss.length ≤ xs.length ∧
    resConfigValid cnf cfg ss = true ∧
    (∃ ext : List (Clause n), resConfigRun cfg ss = cfg ++ ext) ∧
    cfgMaxWidth (resConfigRun cfg ss) ≤ maxW ∧
    (∀ σ ∈ xs, slot σ < (resConfigRun cfg ss).length ∧
      ∀ lt ∈ (resConfigRun cfg ss).getD (slot σ) [], lt ∈ pref ++ forbidBlockClause vars σ) := by
  induction xs generalizing cfg with
  | nil =>
    refine ⟨Nat.le_refl 0, rfl, ⟨[], by simp [resConfigRun]⟩, ?_, fun _ hx => by cases hx⟩
    simpa [resConfigRun] using hcfgW
  | cons x xs' ih =>
    dsimp only [downloadAssignList]
    cases hsx : spec x with
    | inl i =>
      have hsp_x := (hspec x).1 i hsx
      dsimp only
      obtain ⟨hlen, hval, ⟨ext, hrun⟩, hw, hslot⟩ := ih cfg hcfgW hspec
      refine ⟨Nat.le_trans hlen (Nat.le_succ _), hval, ⟨ext, hrun⟩, hw, ?_⟩
      intro σ hσ
      rcases List.mem_cons.mp hσ with rfl | hmem
      · simp only [↓reduceIte]
        rw [hrun]
        refine ⟨Nat.lt_of_lt_of_le hsp_x.1 (by simp), ?_⟩
        rw [getD_append_left _ _ _ hsp_x.1]
        exact hsp_x.2
      · by_cases hEq : σ = x
        · subst hEq
          simp only [↓reduceIte]
          rw [hrun]
          refine ⟨Nat.lt_of_lt_of_le hsp_x.1 (by simp), ?_⟩
          rw [getD_append_left _ _ _ hsp_x.1]
          exact hsp_x.2
        · simp only [hEq, ↓reduceIte]
          exact hslot σ hmem
    | inr ax =>
      have hsp_x := (hspec x).2 ax hsx
      dsimp only
      have hcfgW' : cfgMaxWidth (cfg ++ [ax]) ≤ maxW := by
        unfold cfgMaxWidth at hcfgW ⊢
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine max_le hcfgW ?_
        have hcw := clauseWidth_le_of_sublist_bound hsp_x.2
        rw [List.length_append, forbidBlockClause_length] at hcw
        omega
      have hspec' : ∀ σ,
          (∀ i, spec σ = .inl i → i < (cfg ++ [ax]).length ∧
            ∀ lt ∈ (cfg ++ [ax]).getD i [], lt ∈ pref ++ forbidBlockClause vars σ) ∧
          (∀ ax', spec σ = .inr ax' → ax' ∈ cnf ∧
            ∀ lt ∈ ax', lt ∈ pref ++ forbidBlockClause vars σ) := by
        intro σ
        refine ⟨fun i hsi => ?_, (hspec σ).2⟩
        have hσ := (hspec σ).1 i hsi
        refine ⟨Nat.lt_trans hσ.1 (by simp), ?_⟩
        rw [getD_append_left _ _ _ hσ.1]
        exact hσ.2
      obtain ⟨hlen, hval, ⟨ext, hrun⟩, hw, hslot⟩ := ih (cfg ++ [ax]) hcfgW' hspec'
      refine ⟨by simp only [List.length_cons]; omega, ?_, ⟨ax :: ext, ?_⟩, ?_, ?_⟩
      · simp only [resConfigValid, ResConfigStep.isValid, ResConfigStep.next, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨hsp_x.1, hval⟩
      · simpa only [resConfigRun, ResConfigStep.next, List.append_assoc, List.cons_append,
          List.nil_append] using hrun
      · simpa [resConfigRun, ResConfigStep.next] using hw
      · intro σ hσ
        simp only [resConfigRun, ResConfigStep.next]
        by_cases hEq : σ = x
        · subst hEq
          simp only [↓reduceIte]
          rw [hrun]
          have hlt : cfg.length < ((cfg ++ [ax]) ++ ext).length := by simp
          refine ⟨hlt, ?_⟩
          rw [getD_append_self cfg ax ext []]
          exact hsp_x.2
        · simp only [hEq, ↓reduceIte]
          rcases List.mem_cons.mp hσ with hbad | hmem
          · exact absurd hbad hEq
          · exact hslot σ hmem

/-- Single pivot-elimination layer reducing `partialForbidClause vars (m + 1)` down to
`partialForbidClause vars m` across `xs : List (Fin m → Bool)`. -/
private def resolveLayer {n k : Nat} (vars : Fin k → Fin n) (m : Nat) (hm : m < k)
    (xs : List (Fin m → Bool)) (cfg : List (Clause n)) (idx : (Fin (m + 1) → Bool) → Nat) :
    List (ResConfigStep n) × ((Fin m → Bool) → Nat) :=
  match xs with
  | [] => ([], fun _ => 0)
  | x :: xs' =>
    let p := vars ⟨m, hm⟩
    let iL := idx (snocBool x false)
    let iR := idx (snocBool x true)
    let cL := cfg.getD iL []
    let cR := cfg.getD iR []
    if decide (⟨p, true⟩ ∈ cL) && decide (⟨p, false⟩ ∈ cR) then
      let cNew := exactResolvent cL cR p
      let idxNew := cfg.length
      let (ss, slot) := resolveLayer vars m hm xs' (cfg ++ [cNew]) idx
      (.resolve p iL iR :: ss, fun σ => if σ = x then idxNew else slot σ)
    else if decide (⟨p, true⟩ ∈ cL) then
      let (ss, slot) := resolveLayer vars m hm xs' cfg idx
      (ss, fun σ => if σ = x then iR else slot σ)
    else
      let (ss, slot) := resolveLayer vars m hm xs' cfg idx
      (ss, fun σ => if σ = x then iL else slot σ)

private theorem resolveLayer_spec {n k : Nat} (cnf : CNF n) (vars : Fin k → Fin n)
    (hvars_inj : ∀ j₁ j₂, vars j₁ = vars j₂ → j₁ = j₂)
    (pref : Clause n) (_hpref_disj : ∀ lt ∈ pref, ∀ j : Fin k, lt.var ≠ vars j)
    (maxW : Nat) (hprefW : pref.length + k ≤ maxW)
    (m : Nat) (hm1 : m + 1 ≤ k)
    (xs : List (Fin m → Bool)) (cfg : List (Clause n))
    (hcfgW : cfgMaxWidth cfg ≤ maxW)
    (idx : (Fin (m + 1) → Bool) → Nat)
    (hidx : ∀ τ : Fin (m + 1) → Bool, idx τ < cfg.length ∧
      ∀ lt ∈ cfg.getD (idx τ) [],
        lt ∈ pref ++ partialForbidClause vars (m + 1) (padAssign hm1 τ)) :
    let (ss, slot) := resolveLayer vars m hm1 xs cfg idx
    ss.length ≤ xs.length ∧
    resConfigValid cnf cfg ss = true ∧
    (∃ ext : List (Clause n), resConfigRun cfg ss = cfg ++ ext) ∧
    cfgMaxWidth (resConfigRun cfg ss) ≤ maxW ∧
    (∀ σ ∈ xs, slot σ < (resConfigRun cfg ss).length ∧
      ∀ lt ∈ (resConfigRun cfg ss).getD (slot σ) [],
        lt ∈ pref ++ partialForbidClause vars m (padAssign (Nat.le_of_lt hm1) σ)) := by
  induction xs generalizing cfg with
  | nil =>
    refine ⟨Nat.le_refl 0, rfl, ⟨[], by simp [resConfigRun]⟩, ?_, fun _ hx => by cases hx⟩
    simpa [resConfigRun] using hcfgW
  | cons x xs' ih =>
    dsimp only [resolveLayer]
    set p : Fin n := vars ⟨m, hm1⟩
    set iL := idx (snocBool x false)
    set iR := idx (snocBool x true)
    set cL := cfg.getD iL []
    set cR := cfg.getD iR []
    have hL := hidx (snocBool x false)
    have hR := hidx (snocBool x true)
    have hL_mem : ∀ lt ∈ cL, lt = ⟨p, true⟩ ∨
        lt ∈ pref ++ partialForbidClause vars m (padAssign (Nat.le_of_lt hm1) x) := by
      intro lt hlt
      have hm' := hL.2 lt hlt
      rw [List.mem_append, mem_partialForbid_succ_iff hvars_inj hm1 x false lt] at hm'
      rcases hm' with hp | hpm | hm_p
      · right; exact List.mem_append_left _ hp
      · left; simpa [p] using hpm
      · right; exact List.mem_append_right _ hm_p
    have hR_mem : ∀ lt ∈ cR, lt = ⟨p, false⟩ ∨
        lt ∈ pref ++ partialForbidClause vars m (padAssign (Nat.le_of_lt hm1) x) := by
      intro lt hlt
      have hm' := hR.2 lt hlt
      rw [List.mem_append, mem_partialForbid_succ_iff hvars_inj hm1 x true lt] at hm'
      rcases hm' with hp | hpm | hm_p
      · right; exact List.mem_append_left _ hp
      · left; simpa [p] using hpm
      · right; exact List.mem_append_right _ hm_p
    by_cases hpL : (⟨p, true⟩ : Lit n) ∈ cL
    · by_cases hpR : (⟨p, false⟩ : Lit n) ∈ cR
      · have hcond : (decide (⟨p, true⟩ ∈ cL) && decide (⟨p, false⟩ ∈ cR)) = true := by
          simp [hpL, hpR]
        simp only [hcond, ↓reduceIte]
        set cNew := exactResolvent cL cR p
        have hcNew_sub : ∀ lt ∈ cNew,
            lt ∈ pref ++ partialForbidClause vars m (padAssign (Nat.le_of_lt hm1) x) := by
          intro lt hlt
          rcases (mem_exactResolvent cL cR p lt).mp hlt with ⟨hl, hne⟩ | ⟨hr, hne⟩
          · rcases hL_mem lt hl with rfl | hkeep
            · exact absurd rfl hne
            · exact hkeep
          · rcases hR_mem lt hr with rfl | hkeep
            · exact absurd rfl hne
            · exact hkeep
        have hcNewW : clauseWidth cNew ≤ maxW := by
          have hsubW := clauseWidth_le_of_sublist_bound hcNew_sub
          rw [List.length_append] at hsubW
          have hpW := partialForbidClause_length_le vars m (padAssign (Nat.le_of_lt hm1) x)
          omega
        have hcfgW' : cfgMaxWidth (cfg ++ [cNew]) ≤ maxW := by
          unfold cfgMaxWidth at hcfgW ⊢
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact max_le hcfgW hcNewW
        have hidx' : ∀ τ : Fin (m + 1) → Bool, idx τ < (cfg ++ [cNew]).length ∧
            ∀ lt ∈ (cfg ++ [cNew]).getD (idx τ) [],
              lt ∈ pref ++ partialForbidClause vars (m + 1) (padAssign hm1 τ) := by
          intro τ
          have hτ := hidx τ
          refine ⟨Nat.lt_trans hτ.1 (by simp), ?_⟩
          rw [getD_append_left _ _ _ hτ.1]
          exact hτ.2
        obtain ⟨hlen, hval, ⟨ext, hrun⟩, hw, hslot⟩ := ih (cfg ++ [cNew]) hcfgW' hidx'
        have hresValid : (ResConfigStep.resolve p iL iR).isValid cnf cfg = true := by
          simp only [ResConfigStep.isValid]
          rw [List.getElem?_eq_getElem hL.1, List.getElem?_eq_getElem hR.1]
          have hL_eq : cfg[iL] = cL := getElem_eq_getD cfg hL.1 []
          have hR_eq : cfg[iR] = cR := getElem_eq_getD cfg hR.1 []
          rw [hL_eq, hR_eq]
          simp [hpL, hpR]
        refine ⟨by simp only [List.length_cons]; omega, ?_, ⟨cNew :: ext, ?_⟩, ?_, ?_⟩
        · simp only [resConfigValid, ResConfigStep.next, Bool.and_eq_true]
          exact ⟨hresValid, by simpa [cNew, cL, cR] using hval⟩
        · simpa only [resConfigRun, ResConfigStep.next, List.append_assoc, List.cons_append,
            List.nil_append, cNew, cL, cR] using hrun
        · simpa only [resConfigRun, ResConfigStep.next, cNew, cL, cR] using hw
        · intro σ hσ
          simp only [resConfigRun, ResConfigStep.next]
          by_cases hEq : σ = x
          · subst hEq
            simp only [↓reduceIte]
            have hrun' : resConfigRun (cfg ++ [cNew])
                (resolveLayer vars m hm1 xs' (cfg ++ [cNew]) idx).1 = (cfg ++ [cNew]) ++ ext :=
              hrun
            rw [show resConfigRun (cfg ++ [exactResolvent cL cR p]) _ = (cfg ++ [cNew]) ++ ext from
              hrun']
            refine ⟨by simp, ?_⟩
            rw [getD_append_self cfg cNew ext []]
            exact hcNew_sub
          · simp only [hEq, ↓reduceIte]
            rcases List.mem_cons.mp hσ with hbad | hmem
            · exact absurd hbad hEq
            · exact hslot σ hmem
      · have hcond : ¬ (decide (⟨p, true⟩ ∈ cL) && decide (⟨p, false⟩ ∈ cR)) = true := by
          simp [hpR]
        split_ifs with hif1 hif2
        · exact absurd hif1 hcond
        · obtain ⟨hlen, hval, ⟨ext, hrun⟩, hw, hslot⟩ := ih cfg hcfgW hidx
          refine ⟨Nat.le_trans hlen (Nat.le_succ _), hval, ⟨ext, hrun⟩, hw, ?_⟩
          intro σ hσ
          by_cases hEq : σ = x
          · subst hEq
            simp only [↓reduceIte]
            rw [hrun]
            refine ⟨Nat.lt_of_lt_of_le hR.1 (by simp), ?_⟩
            rw [getD_append_left _ _ _ hR.1]
            intro lt hlt
            have hlt' : lt ∈ cR := hlt
            rcases hR_mem lt hlt' with rfl | hkeep
            · exact absurd hlt' hpR
            · exact hkeep
          · simp only [hEq, ↓reduceIte]
            rcases List.mem_cons.mp hσ with hbad | hmem
            · exact absurd hbad hEq
            · exact hslot σ hmem
        · exact absurd (decide_eq_true hpL) hif2
    · have hcond : ¬ (decide (⟨p, true⟩ ∈ cL) && decide (⟨p, false⟩ ∈ cR)) = true := by
        simp [hpL]
      split_ifs with hif1 hif2
      · exact absurd hif1 hcond
      · exact absurd hif2 (by simp [hpL])
      · obtain ⟨hlen, hval, ⟨ext, hrun⟩, hw, hslot⟩ := ih cfg hcfgW hidx
        refine ⟨Nat.le_trans hlen (Nat.le_succ _), hval, ⟨ext, hrun⟩, hw, ?_⟩
        intro σ hσ
        by_cases hEq : σ = x
        · subst hEq
          simp only [↓reduceIte]
          rw [hrun]
          refine ⟨Nat.lt_of_lt_of_le hL.1 (by simp), ?_⟩
          rw [getD_append_left _ _ _ hL.1]
          intro lt hlt
          have hlt' : lt ∈ cL := hlt
          rcases hL_mem lt hlt' with rfl | hkeep
          · exact absurd hlt' hpL
          · exact hkeep
        · simp only [hEq, ↓reduceIte]
          rcases List.mem_cons.mp hσ with hbad | hmem
          · exact absurd hbad hEq
          · exact hslot σ hmem

/-- Fold `resolveLayer` recursively from level `m` down to `0` to eliminate all `vars` literals
and produce a subclause of `pref`. -/
private def resolveDown {n k : Nat} (vars : Fin k → Fin n) :
    (m : Nat) → m ≤ k → List (Clause n) → ((Fin m → Bool) → Nat) →
    List (ResConfigStep n) × Nat
  | 0, _, _, idx => ([], idx (fun i => Fin.elim0 i))
  | m + 1, hm1, cfg, idx =>
    let (ss1, slot) := resolveLayer vars m hm1 (allBoolAssigns m) cfg idx
    let (ss2, outIdx) := resolveDown vars m (Nat.le_of_lt hm1) (resConfigRun cfg ss1) slot
    (ss1 ++ ss2, outIdx)

private theorem resolveDown_spec {n k : Nat} (cnf : CNF n) (vars : Fin k → Fin n)
    (hvars_inj : ∀ j₁ j₂, vars j₁ = vars j₂ → j₁ = j₂)
    (pref : Clause n) (hpref_disj : ∀ lt ∈ pref, ∀ j : Fin k, lt.var ≠ vars j)
    (maxW : Nat) (hprefW : pref.length + k ≤ maxW)
    (m : Nat) (hm : m ≤ k) (cfg : List (Clause n)) (hcfgW : cfgMaxWidth cfg ≤ maxW)
    (idx : (Fin m → Bool) → Nat)
    (hidx : ∀ σ : Fin m → Bool, idx σ < cfg.length ∧
      ∀ lt ∈ cfg.getD (idx σ) [], lt ∈ pref ++ partialForbidClause vars m (padAssign hm σ)) :
    let (ss, outIdx) := resolveDown vars m hm cfg idx
    ss.length + 1 ≤ 2 ^ m ∧
    resConfigValid cnf cfg ss = true ∧
    (∃ ext : List (Clause n), resConfigRun cfg ss = cfg ++ ext) ∧
    cfgMaxWidth (resConfigRun cfg ss) ≤ maxW ∧
    outIdx < (resConfigRun cfg ss).length ∧
    ∀ lt ∈ (resConfigRun cfg ss).getD outIdx [], lt ∈ pref := by
  induction m generalizing cfg with
  | zero =>
    dsimp only [resolveDown]
    have h0 := hidx (fun i => Fin.elim0 i)
    refine ⟨by simp, rfl, ⟨[], by simp [resConfigRun]⟩, ?_, ?_, ?_⟩
    · simpa [resConfigRun] using hcfgW
    · simpa [resConfigRun] using h0.1
    · intro lt hlt
      have := h0.2 lt (by simpa [resConfigRun] using hlt)
      simpa using this
  | succ m ih =>
    dsimp only [resolveDown]
    obtain ⟨hlen1, hval1, ⟨ext1, hrun1⟩, hw1, hslot1⟩ :=
      resolveLayer_spec cnf vars hvars_inj pref hpref_disj maxW hprefW m hm
        (allBoolAssigns m) cfg hcfgW idx hidx
    have hidx' : ∀ σ : Fin m → Bool,
        (resolveLayer vars m hm (allBoolAssigns m) cfg idx).2 σ <
          (resConfigRun cfg (resolveLayer vars m hm (allBoolAssigns m) cfg idx).1).length ∧
        ∀ lt ∈ (resConfigRun cfg (resolveLayer vars m hm (allBoolAssigns m) cfg idx).1).getD
            ((resolveLayer vars m hm (allBoolAssigns m) cfg idx).2 σ) [],
          lt ∈ pref ++ partialForbidClause vars m (padAssign (Nat.le_of_lt hm) σ) :=
      fun σ => hslot1 σ (mem_allBoolAssigns m σ)
    obtain ⟨hlen2, hval2, ⟨ext2, hrun2⟩, hw2, hout, hprefOut⟩ :=
      ih (Nat.le_of_lt hm)
        (resConfigRun cfg (resolveLayer vars m hm (allBoolAssigns m) cfg idx).1) hw1
        (resolveLayer vars m hm (allBoolAssigns m) cfg idx).2 hidx'
    rw [length_allBoolAssigns] at hlen1
    refine ⟨?_, ?_, ⟨ext1 ++ ext2, ?_⟩, ?_, ?_, ?_⟩
    · rw [List.length_append, Nat.pow_succ]
      omega
    · rw [resConfigValid_append, hval1, hval2, Bool.and_self]
    · rw [resConfigRun_append, hrun2, hrun1, List.append_assoc]
    · simpa [resConfigRun_append] using hw2
    · simpa [resConfigRun_append] using hout
    · simpa [resConfigRun_append] using hprefOut

/-- Every clause in `cfg` remains in `resConfigRun cfg ss` when `ss` has no `.erase` steps. -/
private theorem mem_resConfigRun_of_no_erase {n : Nat}
    (cfg : List (Clause n)) (ss : List (ResConfigStep n))
    (hne : ∀ s ∈ ss, ∀ keep, s ≠ .erase keep)
    {c : Clause n} (hc : c ∈ cfg) : c ∈ resConfigRun cfg ss := by
  induction ss generalizing cfg with
  | nil => simpa [resConfigRun] using hc
  | cons s ss' ih =>
    have hs_ne : ∀ keep, s ≠ .erase keep := hne s List.mem_cons_self
    have hss'_ne : ∀ t ∈ ss', ∀ keep, t ≠ .erase keep :=
      fun t ht => hne t (List.mem_cons_of_mem s ht)
    apply ih (s.next cfg) hss'_ne
    cases s with
    | download cl => exact List.mem_append_left [cl] hc
    | resolve v iL iR => exact List.mem_append_left _ hc
    | erase keep => exact absurd rfl (hs_ne keep)

/-- Every configuration on `resConfigTrace cfg ss` stays a subset of `resConfigRun cfg ss`
when `ss` contains no `.erase` steps. -/
private theorem mem_resConfigTrace_mem_run_of_no_erase {n : Nat}
    (cfg : List (Clause n)) (ss : List (ResConfigStep n))
    (hne : ∀ s ∈ ss, ∀ keep, s ≠ .erase keep)
    {cfg' : List (Clause n)} (hcfg' : cfg' ∈ resConfigTrace cfg ss)
    {c : Clause n} (hc : c ∈ cfg') : c ∈ resConfigRun cfg ss := by
  induction ss generalizing cfg with
  | nil =>
    simp only [resConfigTrace, List.mem_singleton] at hcfg'
    subst hcfg'
    simpa [resConfigRun] using hc
  | cons s ss' ih =>
    have hs_ne : ∀ keep, s ≠ .erase keep := hne s List.mem_cons_self
    have hss'_ne : ∀ t ∈ ss', ∀ keep, t ≠ .erase keep :=
      fun t ht => hne t (List.mem_cons_of_mem s ht)
    simp only [resConfigTrace, List.mem_cons] at hcfg'
    rcases hcfg' with heq | hmem
    · rw [heq] at hc
      apply mem_resConfigRun_of_no_erase (s.next cfg) ss' hss'_ne
      cases s with
      | download cl => exact List.mem_append_left [cl] hc
      | resolve v iL iR => exact List.mem_append_left _ hc
      | erase keep => exact absurd rfl (hs_ne keep)
    · exact ih (s.next cfg) hss'_ne hmem

private theorem cfgMaxWidth_le_of_subset {n : Nat} {cfg₁ cfg₂ : List (Clause n)}
    (hsub : ∀ c ∈ cfg₁, c ∈ cfg₂) : cfgMaxWidth cfg₁ ≤ cfgMaxWidth cfg₂ := by
  suffices h : ∀ (cs : List (Clause n)) (init : Nat),
      (∀ c ∈ cs, c ∈ cfg₂) → init ≤ cfgMaxWidth cfg₂ →
      cs.foldl (fun m c => max m (clauseWidth c)) init ≤ cfgMaxWidth cfg₂ from
    h cfg₁ 0 hsub (Nat.zero_le _)
  intro cs
  induction cs with
  | nil => intro init _ hi; exact hi
  | cons x xs ih =>
    intro init hsub' hi
    simp only [List.foldl_cons]
    apply ih
    · intro c hc; exact hsub' c (List.mem_cons_of_mem x hc)
    · exact max_le hi (clauseWidth_le_cfgMaxWidth (hsub' x List.mem_cons_self))

private theorem downloadAssignList_no_erase {n k : Nat} (xs : List (Fin k → Bool))
    (cfg : List (Clause n)) (spec : (Fin k → Bool) → Sum Nat (Clause n)) :
    ∀ s ∈ (downloadAssignList xs cfg spec).1, ∀ keep, s ≠ .erase keep := by
  induction xs generalizing cfg with
  | nil => intro s hs; cases hs
  | cons x xs' ih =>
    dsimp only [downloadAssignList]
    cases spec x with
    | inl _ => exact ih cfg
    | inr ax =>
      intro s hs keep
      rcases List.mem_cons.mp hs with rfl | hmem
      · intro h; cases h
      · exact ih (cfg ++ [ax]) s hmem keep

private theorem resolveLayer_no_erase {n k : Nat} (vars : Fin k → Fin n) (m : Nat) (hm : m < k)
    (xs : List (Fin m → Bool)) (cfg : List (Clause n)) (idx : (Fin (m + 1) → Bool) → Nat) :
    ∀ s ∈ (resolveLayer vars m hm xs cfg idx).1, ∀ keep, s ≠ .erase keep := by
  induction xs generalizing cfg with
  | nil => intro s hs; cases hs
  | cons x xs' ih =>
    dsimp only [resolveLayer]
    split_ifs
    · intro s hs keep
      rcases List.mem_cons.mp hs with rfl | hmem
      · intro h; cases h
      · exact ih _ s hmem keep
    · exact ih cfg
    · exact ih cfg

private theorem resolveDown_no_erase {n k : Nat} (vars : Fin k → Fin n) (m : Nat) (hm : m ≤ k)
    (cfg : List (Clause n)) (idx : (Fin m → Bool) → Nat) :
    ∀ s ∈ (resolveDown vars m hm cfg idx).1, ∀ keep, s ≠ .erase keep := by
  induction m generalizing cfg with
  | zero => intro s hs; cases hs
  | succ m ih =>
    dsimp only [resolveDown]
    intro s hs keep
    rcases List.mem_append.mp hs with h1 | h2
    · exact resolveLayer_no_erase vars m hm (allBoolAssigns m) cfg idx s h1 keep
    · exact ih (Nat.le_of_lt hm) _ _ s h2 keep

/-- Full block-elimination subproof deriving a subclause of `pref` from a `Sum Nat (Clause n)`
assignment oracle over `Fin k → Bool`, appending at most `2 ^ (k + 1)` steps. -/
private theorem eliminate_block_exists {n k : Nat} (cnf : CNF n)
    (vars : Fin k → Fin n) (hvars_inj : ∀ j₁ j₂, vars j₁ = vars j₂ → j₁ = j₂)
    (pref : Clause n) (hpref_disj : ∀ lt ∈ pref, ∀ j : Fin k, lt.var ≠ vars j)
    (maxW : Nat) (hprefW : pref.length + k ≤ maxW)
    (cfg : List (Clause n)) (hcfgW : cfgMaxWidth cfg ≤ maxW)
    (spec : (Fin k → Bool) → Sum Nat (Clause n))
    (hspec : ∀ σ,
      (∀ i, spec σ = .inl i →
        i < cfg.length ∧ ∀ lt ∈ cfg.getD i [], lt ∈ pref ++ forbidBlockClause vars σ) ∧
      (∀ ax, spec σ = .inr ax →
        ax ∈ cnf ∧ ∀ lt ∈ ax, lt ∈ pref ++ forbidBlockClause vars σ)) :
    ∃ (ss : List (ResConfigStep n)) (ext : List (Clause n)) (outIdx : Nat),
      ss.length ≤ 2 ^ (k + 1) ∧
      resConfigValid cnf cfg ss = true ∧
      resConfigRun cfg ss = cfg ++ ext ∧
      cfgMaxWidth (resConfigRun cfg ss) ≤ maxW ∧
      (∀ s ∈ ss, ∀ keep, s ≠ .erase keep) ∧
      outIdx < (resConfigRun cfg ss).length ∧
      ∀ lt ∈ (resConfigRun cfg ss).getD outIdx [], lt ∈ pref := by
  obtain ⟨hlen1, hval1, ⟨ext1, hrun1⟩, hw1, hslot1⟩ :=
    downloadAssignList_spec cnf vars pref maxW hprefW (allBoolAssigns k) cfg hcfgW spec hspec
  let cfg1 := resConfigRun cfg (downloadAssignList (allBoolAssigns k) cfg spec).1
  let slot1 := (downloadAssignList (allBoolAssigns k) cfg spec).2
  have hidx1 : ∀ σ : Fin k → Bool, slot1 σ < cfg1.length ∧
      ∀ lt ∈ cfg1.getD (slot1 σ) [],
        lt ∈ pref ++ partialForbidClause vars k (padAssign le_rfl σ) := by
    intro σ
    have hσ := hslot1 σ (mem_allBoolAssigns k σ)
    refine ⟨hσ.1, fun lt hlt => ?_⟩
    have hmem := hσ.2 lt hlt
    have hpad : padAssign le_rfl σ = σ := by
      funext j
      simp [padAssign, j.isLt]
    rw [hpad, partialForbidClause_k]
    exact hmem
  obtain ⟨hlen2, hval2, ⟨ext2, hrun2⟩, hw2, hout, hpref⟩ :=
    resolveDown_spec cnf vars hvars_inj pref hpref_disj maxW hprefW k le_rfl cfg1 hw1 slot1 hidx1
  let ss1 := (downloadAssignList (allBoolAssigns k) cfg spec).1
  let ss2 := (resolveDown vars k le_rfl cfg1 slot1).1
  let outIdx := (resolveDown vars k le_rfl cfg1 slot1).2
  refine ⟨ss1 ++ ss2, ext1 ++ ext2, outIdx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append]
    have hss1 : ss1.length ≤ 2 ^ k := by simpa [ss1, length_allBoolAssigns] using hlen1
    have hss2 : ss2.length + 1 ≤ 2 ^ k := hlen2
    rw [Nat.pow_succ]
    omega
  · rw [resConfigValid_append, hval1, hval2, Bool.and_self]
  · rw [resConfigRun_append, show resConfigRun cfg ss1 = cfg1 from rfl, hrun2]
    dsimp only [cfg1]
    rw [hrun1, List.append_assoc]
  · simpa [resConfigRun_append] using hw2
  · intro s hs keep
    rcases List.mem_append.mp hs with h1 | h2
    · exact downloadAssignList_no_erase (allBoolAssigns k) cfg spec s h1 keep
    · exact resolveDown_no_erase vars k le_rfl cfg1 slot1 s h2 keep
  · simpa [resConfigRun_append] using hout
  · simpa [resConfigRun_append] using hpref

/-- Membership of source clauses in `pebSubstCNF G f`. -/
private theorem mem_pebSubstSource_of_parents_none {G : PebDAG} {k : Nat}
    (f : (Fin k → Bool) → Bool) {v : Fin G.numVerts} (hp : G.parents v = none)
    {σ : Fin k → Bool} (hf : f σ = false) :
    forbidBlockClause (substVar k v) σ ∈ pebSubstCNF G f := by
  simp only [pebSubstCNF, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  left
  refine ⟨v, ?_⟩
  unfold pebSubstVertexClauses
  rw [hp]
  simp only [pebSubstSourceClauses, List.mem_map, List.mem_filter, Bool.not_eq_true']
  exact ⟨σ, ⟨mem_allBoolAssigns k σ, hf⟩, rfl⟩

/-- Membership of internal propagation clauses in `pebSubstCNF G f`. -/
private theorem mem_pebSubstInternal_of_parents_some {G : PebDAG} {k : Nat}
    (f : (Fin k → Bool) → Bool) {u w v : Fin G.numVerts} (hp : G.parents v = some (u, w))
    {σu σw σv : Fin k → Bool} (hfu : f σu = true) (hfw : f σw = true) (hfv : f σv = false) :
    (forbidBlockClause (substVar k u) σu ++ forbidBlockClause (substVar k w) σw ++
      forbidBlockClause (substVar k v) σv) ∈ pebSubstCNF G f := by
  simp only [pebSubstCNF, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  left
  refine ⟨v, ?_⟩
  unfold pebSubstVertexClauses
  rw [hp]
  simp only [pebSubstInternalClauses, List.mem_flatMap, List.mem_map, List.mem_filter,
    Bool.not_eq_true']
  exact ⟨σu, ⟨mem_allBoolAssigns k σu, hfu⟩, σw, ⟨mem_allBoolAssigns k σw, hfw⟩,
    σv, ⟨mem_allBoolAssigns k σv, hfv⟩, rfl⟩

/-- Membership of sink clauses in `pebSubstCNF G f`. -/
private theorem mem_pebSubstSink {G : PebDAG} {k : Nat}
    (f : (Fin k → Bool) → Bool) {σ : Fin k → Bool} (hf : f σ = true) :
    forbidBlockClause (substVar k G.sink) σ ∈ pebSubstCNF G f := by
  simp only [pebSubstCNF, List.mem_append]
  right
  simp only [pebSubstSinkClauses, List.mem_map, List.mem_filter]
  exact ⟨σ, ⟨mem_allBoolAssigns k σ, hf⟩, rfl⟩

/-- All literals in `forbidBlockClause (substVar k a) σ` belong to vertex `a`, hence avoid vertex
`b` whenever `a ≠ b`. -/
private theorem forbidBlock_disjoint_vert {G : PebDAG} {k : Nat}
    {a b : Fin G.numVerts} (hab : a ≠ b) (σ : Fin k → Bool) :
    ∀ lt ∈ forbidBlockClause (substVar k a) σ, ∀ j : Fin k, lt.var ≠ substVar k b j := by
  intro lt hlt j
  simp only [forbidBlockClause, List.mem_map] at hlt
  obtain ⟨i, _, rfl⟩ := hlt
  exact substVar_ne_of_vert_ne hab i j

/-- For a fixed vertex `v` and single target falsifying tuple `σv`, derive a subclause of
`forbidBlockClause (substVar k v) σv` in at most `(2 ^ k + 1) * 2 ^ (k + 1)` steps. -/
private theorem derive_single_false_tuple (G : PebDAG) {k : Nat} (f : (Fin k → Bool) → Bool)
    (v : Fin G.numVerts) (u w : Fin G.numVerts) (hp : G.parents v = some (u, w))
    (cfg : List (Clause (k * G.numVerts))) (hcfgW : cfgMaxWidth cfg ≤ 3 * k)
    (slot : Fin G.numVerts → (Fin k → Bool) → Nat)
    (hslot_u : ∀ σu, f σu = false → slot u σu < cfg.length ∧
      ∀ lt ∈ cfg.getD (slot u σu) [], lt ∈ forbidBlockClause (substVar k u) σu)
    (hslot_w : ∀ σw, f σw = false → slot w σw < cfg.length ∧
      ∀ lt ∈ cfg.getD (slot w σw) [], lt ∈ forbidBlockClause (substVar k w) σw)
    (σv : Fin k → Bool) (hfv : f σv = false) :
    ∃ (ss : List (ResConfigStep (k * G.numVerts))) (ext : List (Clause (k * G.numVerts)))
      (outIdx : Nat),
      ss.length ≤ (2 ^ k + 1) * 2 ^ (k + 1) ∧
      resConfigValid (pebSubstCNF G f) cfg ss = true ∧
      resConfigRun cfg ss = cfg ++ ext ∧
      cfgMaxWidth (resConfigRun cfg ss) ≤ 3 * k ∧
      (∀ s ∈ ss, ∀ keep, s ≠ .erase keep) ∧
      outIdx < (resConfigRun cfg ss).length ∧
      ∀ lt ∈ (resConfigRun cfg ss).getD outIdx [], lt ∈ forbidBlockClause (substVar k v) σv := by
  have hne_uw : u ≠ w := G.distinct_parents v u w hp
  have huv_lt := (G.acyclic v u w hp).1
  have hwv_lt := (G.acyclic v u w hp).2
  have hne_vw : v ≠ w := Fin.ne_of_gt hwv_lt
  have hne_vu : v ≠ u := Fin.ne_of_gt huv_lt
  let prefV := forbidBlockClause (substVar k v) σv
  have hprefV_len : prefV.length = k := forbidBlockClause_length _ _
  have hstepU : ∀ (xs : List (Fin k → Bool)) (cfg0 : List (Clause (k * G.numVerts))),
      cfgMaxWidth cfg0 ≤ 3 * k →
      (∃ ext0, cfg0 = cfg ++ ext0) →
      ∃ (ss : List (ResConfigStep (k * G.numVerts))) (ext : List (Clause (k * G.numVerts)))
        (idxU : (Fin k → Bool) → Nat),
        ss.length ≤ xs.length * 2 ^ (k + 1) ∧
        resConfigValid (pebSubstCNF G f) cfg0 ss = true ∧
        resConfigRun cfg0 ss = cfg0 ++ ext ∧
        cfgMaxWidth (resConfigRun cfg0 ss) ≤ 3 * k ∧
        (∀ s ∈ ss, ∀ keep, s ≠ .erase keep) ∧
        (∀ σu ∈ xs, f σu = true →
          idxU σu < (resConfigRun cfg0 ss).length ∧
          ∀ lt ∈ (resConfigRun cfg0 ss).getD (idxU σu) [],
            lt ∈ prefV ++ forbidBlockClause (substVar k u) σu) := by
    intro xs
    induction xs with
    | nil =>
      intro cfg0 h0W _
      refine ⟨[], [], fun _ => 0, by simp, rfl, by simp [resConfigRun],
        by simpa [resConfigRun] using h0W, ?_, fun _ hx => by cases hx⟩
      intro _ hs _; cases hs
    | cons σu xs' ih =>
      intro cfg0 h0W ⟨ext0, hcfg0_eq⟩
      by_cases hfu : f σu = true
      · let prefUV := forbidBlockClause (substVar k u) σu ++ prefV
        have hprefUV_disj : ∀ lt ∈ prefUV, ∀ j : Fin k, lt.var ≠ substVar k w j := by
          intro lt hlt j
          rcases List.mem_append.mp hlt with hlu | hlv
          · exact forbidBlock_disjoint_vert hne_uw σu lt hlu j
          · exact forbidBlock_disjoint_vert hne_vw σv lt hlv j
        have hprefUV_W : prefUV.length + k ≤ 3 * k := by
          simp only [prefUV, prefV, List.length_append, forbidBlockClause_length]
          omega
        let specW : (Fin k → Bool) → Sum Nat (Clause (k * G.numVerts)) := fun σw =>
          if f σw then
            .inr (forbidBlockClause (substVar k u) σu ++ forbidBlockClause (substVar k w) σw ++ prefV)
          else
            .inl (slot w σw)
        have hspecW : ∀ σw,
            (∀ i, specW σw = .inl i → i < cfg0.length ∧
              ∀ lt ∈ cfg0.getD i [], lt ∈ prefUV ++ forbidBlockClause (substVar k w) σw) ∧
            (∀ ax, specW σw = .inr ax → ax ∈ pebSubstCNF G f ∧
              ∀ lt ∈ ax, lt ∈ prefUV ++ forbidBlockClause (substVar k w) σw) := by
          intro σw
          constructor
          · intro i hi
            dsimp only [specW] at hi
            cases hfw : f σw with
            | true => simp [hfw] at hi
            | false =>
              simp only [hfw, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq] at hi
              subst hi
              have hw := hslot_w σw hfw
              rw [hcfg0_eq]
              refine ⟨Nat.lt_of_lt_of_le hw.1 (by simp), fun lt hlt => ?_⟩
              rw [getD_append_left _ _ _ hw.1] at hlt
              exact List.mem_append_right _ (hw.2 lt hlt)
          · intro ax ha
            dsimp only [specW] at ha
            cases hfw : f σw with
            | false => simp [hfw] at ha
            | true =>
              simp only [hfw, ↓reduceIte, Sum.inr.injEq] at ha
              subst ha
              refine ⟨mem_pebSubstInternal_of_parents_some f hp hfu hfw hfv, fun lt hlt => ?_⟩
              simp only [prefUV, List.mem_append] at hlt ⊢
              rcases hlt with (hlu | hlw) | hlv
              · left; left; exact hlu
              · right; exact hlw
              · left; right; exact hlv
        obtain ⟨ss1, ext1, idx1, hlen1, hval1, hrun1, hw1, hne1, hout1, hsub1⟩ :=
          eliminate_block_exists (pebSubstCNF G f) (substVar k w)
            (fun j₁ j₂ h => (substVar_inj h).2) prefUV hprefUV_disj (3 * k) hprefUV_W
            cfg0 h0W specW hspecW
        obtain ⟨ss2, ext2, idxU2, hlen2, hval2, hrun2, hw2, hne2, hsub2⟩ :=
          ih (resConfigRun cfg0 ss1) hw1 ⟨ext0 ++ ext1, by rw [hrun1, hcfg0_eq, List.append_assoc]⟩
        refine ⟨ss1 ++ ss2, ext1 ++ ext2, fun τ => if τ = σu then idx1 else idxU2 τ,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.length_append, List.length_cons, Nat.succ_mul]
          omega
        · rw [resConfigValid_append, hval1, hval2, Bool.and_self]
        · rw [resConfigRun_append, hrun2, hrun1, List.append_assoc]
        · simpa [resConfigRun_append] using hw2
        · intro s hs keep
          rcases List.mem_append.mp hs with h1 | h2
          · exact hne1 s h1 keep
          · exact hne2 s h2 keep
        · intro τ hτ hftau
          rw [resConfigRun_append]
          by_cases hEq : τ = σu
          · subst hEq
            simp only [↓reduceIte]
            rw [hrun2]
            refine ⟨Nat.lt_of_lt_of_le hout1 (by simp), fun lt hlt => ?_⟩
            rw [getD_append_left _ _ _ hout1] at hlt
            have hmem := hsub1 lt hlt
            rcases List.mem_append.mp hmem with hlu | hlv
            · exact List.mem_append_right _ hlu
            · exact List.mem_append_left _ hlv
          · simp only [hEq, ↓reduceIte]
            rcases List.mem_cons.mp hτ with hbad | hmem
            · exact absurd hbad hEq
            · exact hsub2 τ hmem hftau
      · obtain ⟨ss2, ext2, idxU2, hlen2, hval2, hrun2, hw2, hne2, hsub2⟩ :=
          ih cfg0 h0W ⟨ext0, hcfg0_eq⟩
        refine ⟨ss2, ext2, idxU2, ?_, hval2, hrun2, hw2, hne2, ?_⟩
        · rw [List.length_cons, Nat.succ_mul]
          exact le_trans hlen2 (Nat.le_add_right _ _)
        · intro τ hτ hftau
          rcases List.mem_cons.mp hτ with rfl | hmem
          · exact absurd hftau hfu
          · exact hsub2 τ hmem hftau
  obtain ⟨ss1, ext1, idxU, hlen1, hval1, hrun1, hw1, hne1, hsub1⟩ :=
    hstepU (allBoolAssigns k) cfg hcfgW ⟨[], by simp⟩
  let specU : (Fin k → Bool) → Sum Nat (Clause (k * G.numVerts)) := fun σu =>
    if f σu then .inl (idxU σu) else .inl (slot u σu)
  have hspecU : ∀ σu,
      (∀ i, specU σu = .inl i → i < (resConfigRun cfg ss1).length ∧
        ∀ lt ∈ (resConfigRun cfg ss1).getD i [], lt ∈ prefV ++ forbidBlockClause (substVar k u) σu) ∧
      (∀ ax, specU σu = .inr ax → ax ∈ pebSubstCNF G f ∧
        ∀ lt ∈ ax, lt ∈ prefV ++ forbidBlockClause (substVar k u) σu) := by
    intro σu
    constructor
    · intro i hi
      dsimp only [specU] at hi
      cases hfu : f σu with
      | true =>
        simp only [hfu, ↓reduceIte, Sum.inl.injEq] at hi
        subst hi
        exact hsub1 σu (mem_allBoolAssigns k σu) hfu
      | false =>
        simp only [hfu, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq] at hi
        subst hi
        have hu := hslot_u σu hfu
        rw [hrun1]
        refine ⟨Nat.lt_of_lt_of_le hu.1 (by simp), fun lt hlt => ?_⟩
        rw [getD_append_left _ _ _ hu.1] at hlt
        exact List.mem_append_right _ (hu.2 lt hlt)
    · intro ax ha
      dsimp only [specU] at ha
      by_cases hfu : f σu = true <;> simp [hfu] at ha
  have hprefV_disj : ∀ lt ∈ prefV, ∀ j : Fin k, lt.var ≠ substVar k u j :=
    fun lt hlt j => forbidBlock_disjoint_vert hne_vu σv lt hlt j
  have hprefV_W : prefV.length + k ≤ 3 * k := by omega
  obtain ⟨ss2, ext2, outIdx, hlen2, hval2, hrun2, hw2, hne2, hout2, hsub2⟩ :=
    eliminate_block_exists (pebSubstCNF G f) (substVar k u)
      (fun j₁ j₂ h => (substVar_inj h).2) prefV hprefV_disj (3 * k) hprefV_W
      (resConfigRun cfg ss1) hw1 specU hspecU
  rw [length_allBoolAssigns] at hlen1
  refine ⟨ss1 ++ ss2, ext1 ++ ext2, outIdx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hlen1 hlen2
  · rw [resConfigValid_append, hval1, hval2, Bool.and_self]
  · rw [resConfigRun_append, hrun2, hrun1, List.append_assoc]
  · simpa [resConfigRun_append] using hw2
  · intro s hs keep
    rcases List.mem_append.mp hs with h1 | h2
    · exact hne1 s h1 keep
    · exact hne2 s h2 keep
  · simpa [resConfigRun_append] using hout2
  · simpa [resConfigRun_append] using hsub2

/-- Download source axioms for all `σ ∈ xs` when `G.parents v = none`. -/
private def downloadSourceList (G : PebDAG) {k : Nat} (v : Fin G.numVerts)
    (xs : List (Fin k → Bool)) (cfg : List (Clause (k * G.numVerts))) :
    List (ResConfigStep (k * G.numVerts)) × ((Fin k → Bool) → Nat) :=
  match xs with
  | [] => ([], fun _ => 0)
  | x :: xs' =>
    let ax := forbidBlockClause (substVar k v) x
    let idxNew := cfg.length
    let (ss, slot) := downloadSourceList G v xs' (cfg ++ [ax])
    (.download ax :: ss, fun σ => if σ = x then idxNew else slot σ)

private theorem downloadSourceList_spec (G : PebDAG) {k : Nat} (f : (Fin k → Bool) → Bool)
    (v : Fin G.numVerts) (hp : G.parents v = none)
    (xs : List (Fin k → Bool)) (hxs : ∀ σ ∈ xs, f σ = false)
    (cfg : List (Clause (k * G.numVerts))) (hcfgW : cfgMaxWidth cfg ≤ 3 * k) :
    let (ss, slot) := downloadSourceList G v xs cfg
    ss.length ≤ xs.length ∧
    resConfigValid (pebSubstCNF G f) cfg ss = true ∧
    (∃ ext : List (Clause (k * G.numVerts)), resConfigRun cfg ss = cfg ++ ext) ∧
    cfgMaxWidth (resConfigRun cfg ss) ≤ 3 * k ∧
    (∀ σ ∈ xs, slot σ < (resConfigRun cfg ss).length ∧
      ∀ lt ∈ (resConfigRun cfg ss).getD (slot σ) [], lt ∈ forbidBlockClause (substVar k v) σ) := by
  induction xs generalizing cfg with
  | nil =>
    refine ⟨Nat.le_refl 0, rfl, ⟨[], by simp [resConfigRun]⟩, ?_, fun _ hx => by cases hx⟩
    simpa [resConfigRun] using hcfgW
  | cons x xs' ih =>
    dsimp only [downloadSourceList]
    have hfx : f x = false := hxs x List.mem_cons_self
    have hax_mem : forbidBlockClause (substVar k v) x ∈ pebSubstCNF G f :=
      mem_pebSubstSource_of_parents_none f hp hfx
    have hcfgW' : cfgMaxWidth (cfg ++ [forbidBlockClause (substVar k v) x]) ≤ 3 * k := by
      unfold cfgMaxWidth at hcfgW ⊢
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine max_le hcfgW ?_
      exact le_trans (clauseWidth_le_length (forbidBlockClause (substVar k v) x))
        (by rw [forbidBlockClause_length]; omega)
    obtain ⟨hlen, hval, ⟨ext, hrun⟩, hw, hslot⟩ :=
      ih (fun σ hσ => hxs σ (List.mem_cons_of_mem x hσ))
        (cfg ++ [forbidBlockClause (substVar k v) x]) hcfgW'
    refine ⟨by simp only [List.length_cons]; omega, ?_, ⟨forbidBlockClause (substVar k v) x :: ext, ?_⟩,
      ?_, ?_⟩
    · simp only [resConfigValid, ResConfigStep.isValid, ResConfigStep.next, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨hax_mem, hval⟩
    · simpa only [resConfigRun, ResConfigStep.next, List.append_assoc, List.cons_append,
        List.nil_append] using hrun
    · simpa [resConfigRun, ResConfigStep.next] using hw
    · intro σ hσ
      simp only [resConfigRun, ResConfigStep.next]
      by_cases hEq : σ = x
      · subst hEq
        simp only [↓reduceIte]
        rw [hrun]
        refine ⟨by simp, fun lt hlt => ?_⟩
        rw [getD_append_self cfg (forbidBlockClause (substVar k v) σ) ext []] at hlt
        exact hlt
      · simp only [hEq, ↓reduceIte]
        rcases List.mem_cons.mp hσ with hbad | hmem
        · exact absurd hbad hEq
        · exact hslot σ hmem

private theorem downloadSourceList_no_erase (G : PebDAG) {k : Nat} (v : Fin G.numVerts)
    (xs : List (Fin k → Bool)) (cfg : List (Clause (k * G.numVerts))) :
    ∀ s ∈ (downloadSourceList G v xs cfg).1, ∀ keep, s ≠ .erase keep := by
  induction xs generalizing cfg with
  | nil => intro s hs; cases hs
  | cons x xs' ih =>
    dsimp only [downloadSourceList]
    intro s hs keep
    rcases List.mem_cons.mp hs with rfl | hmem
    · intro h; cases h
    · exact ih (cfg ++ [forbidBlockClause (substVar k v) x]) s hmem keep

/-- Derive all falsifying `forbidBlockClause` subclauses for a single vertex `v`, assuming
all earlier vertices `< v.val` already have derived subclauses in `cfg`. -/
private theorem derive_vertex_all_false (G : PebDAG) {k : Nat} (f : (Fin k → Bool) → Bool)
    (v : Fin G.numVerts) (cfg : List (Clause (k * G.numVerts))) (hcfgW : cfgMaxWidth cfg ≤ 3 * k)
    (slot : Fin G.numVerts → (Fin k → Bool) → Nat)
    (hslot : ∀ x : Fin G.numVerts, x.val < v.val → ∀ σ, f σ = false →
      slot x σ < cfg.length ∧
      ∀ lt ∈ cfg.getD (slot x σ) [], lt ∈ forbidBlockClause (substVar k x) σ) :
    ∃ (ss : List (ResConfigStep (k * G.numVerts))) (ext : List (Clause (k * G.numVerts)))
      (slot' : Fin G.numVerts → (Fin k → Bool) → Nat),
      ss.length ≤ 2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1)) ∧
      resConfigValid (pebSubstCNF G f) cfg ss = true ∧
      resConfigRun cfg ss = cfg ++ ext ∧
      cfgMaxWidth (resConfigRun cfg ss) ≤ 3 * k ∧
      (∀ s ∈ ss, ∀ keep, s ≠ .erase keep) ∧
      (∀ x : Fin G.numVerts, x.val < v.val + 1 → ∀ σ, f σ = false →
        slot' x σ < (resConfigRun cfg ss).length ∧
        ∀ lt ∈ (resConfigRun cfg ss).getD (slot' x σ) [],
          lt ∈ forbidBlockClause (substVar k x) σ) := by
  cases hp : G.parents v with
  | none =>
    let xs := (allBoolAssigns k).filter (fun σ => !(f σ))
    have hxs : ∀ σ ∈ xs, f σ = false := fun σ hσ => by
      simpa [xs] using (List.mem_filter.mp hσ).2
    obtain ⟨hlen, hval, ⟨ext, hrun⟩, hw, hslot_v⟩ :=
      downloadSourceList_spec G f v hp xs hxs cfg hcfgW
    let slotV := (downloadSourceList G v xs cfg).2
    let ss := (downloadSourceList G v xs cfg).1
    refine ⟨ss, ext, fun x σ => if x = v then slotV σ else slot x σ, ?_, hval, hrun, hw, ?_, ?_⟩
    · have hxs_le : xs.length ≤ 2 ^ k :=
        le_trans (List.length_filter_le ..) (le_of_eq (length_allBoolAssigns k))
      have hmul : xs.length ≤ 2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1)) := by
        have hpos : 1 ≤ (2 ^ k + 1) * 2 ^ (k + 1) := by
          have h1 : 1 ≤ 2 ^ k + 1 := by omega
          have h2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
          exact Nat.mul_pos h1 h2
        calc
          xs.length ≤ 2 ^ k := hxs_le
          _ = 2 ^ k * 1 := (Nat.mul_one _).symm
          _ ≤ 2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1)) := Nat.mul_le_mul_left _ hpos
      exact le_trans hlen hmul
    · exact downloadSourceList_no_erase G v xs cfg
    · intro x hx σ hfσ
      by_cases hxv : x = v
      · subst hxv
        simp only [↓reduceIte]
        have hmem : σ ∈ xs := List.mem_filter.mpr ⟨mem_allBoolAssigns k σ, by simp [hfσ]⟩
        exact hslot_v σ hmem
      · simp only [hxv, ↓reduceIte]
        have hx_lt : x.val < v.val := by
          have hne : x.val ≠ v.val := fun h => hxv (Fin.ext h)
          omega
        have hx0 := hslot x hx_lt σ hfσ
        rw [hrun]
        refine ⟨Nat.lt_of_lt_of_le hx0.1 (by simp), fun lt hlt => ?_⟩
        rw [getD_append_left _ _ _ hx0.1] at hlt
        exact hx0.2 lt hlt
  | some uw =>
    obtain ⟨hu_lt, hw_lt⟩ := G.acyclic v uw.1 uw.2 hp
    have hloop : ∀ (xs : List (Fin k → Bool)) (cfg0 : List (Clause (k * G.numVerts))),
        cfgMaxWidth cfg0 ≤ 3 * k →
        (∃ ext0, cfg0 = cfg ++ ext0) →
        ∃ (ss : List (ResConfigStep (k * G.numVerts))) (ext : List (Clause (k * G.numVerts)))
          (slotV : (Fin k → Bool) → Nat),
          ss.length ≤ xs.length * ((2 ^ k + 1) * 2 ^ (k + 1)) ∧
          resConfigValid (pebSubstCNF G f) cfg0 ss = true ∧
          resConfigRun cfg0 ss = cfg0 ++ ext ∧
          cfgMaxWidth (resConfigRun cfg0 ss) ≤ 3 * k ∧
          (∀ s ∈ ss, ∀ keep, s ≠ .erase keep) ∧
          (∀ σv ∈ xs, f σv = false →
            slotV σv < (resConfigRun cfg0 ss).length ∧
            ∀ lt ∈ (resConfigRun cfg0 ss).getD (slotV σv) [],
              lt ∈ forbidBlockClause (substVar k v) σv) := by
      intro xs
      induction xs with
      | nil =>
        intro cfg0 h0W _
        refine ⟨[], [], fun _ => 0, by simp, rfl, by simp [resConfigRun],
          by simpa [resConfigRun] using h0W, ?_, fun _ hx => by cases hx⟩
        intro _ hs _; cases hs
      | cons σv xs' ih =>
        intro cfg0 h0W ⟨ext0, hcfg0_eq⟩
        by_cases hfv : f σv = false
        · have hslot_u : ∀ σu, f σu = false → slot uw.1 σu < cfg0.length ∧
              ∀ lt ∈ cfg0.getD (slot uw.1 σu) [],
                lt ∈ forbidBlockClause (substVar k uw.1) σu := by
            intro σu hfu
            have hu0 := hslot uw.1 hu_lt σu hfu
            rw [hcfg0_eq]
            refine ⟨Nat.lt_of_lt_of_le hu0.1 (by simp), fun lt hlt => ?_⟩
            rw [getD_append_left _ _ _ hu0.1] at hlt
            exact hu0.2 lt hlt
          have hslot_w : ∀ σw, f σw = false → slot uw.2 σw < cfg0.length ∧
              ∀ lt ∈ cfg0.getD (slot uw.2 σw) [],
                lt ∈ forbidBlockClause (substVar k uw.2) σw := by
            intro σw hfw
            have hw0 := hslot uw.2 hw_lt σw hfw
            rw [hcfg0_eq]
            refine ⟨Nat.lt_of_lt_of_le hw0.1 (by simp), fun lt hlt => ?_⟩
            rw [getD_append_left _ _ _ hw0.1] at hlt
            exact hw0.2 lt hlt
          obtain ⟨ss1, ext1, outIdx1, hlen1, hval1, hrun1, hw1, hne1, hout1, hsub1⟩ :=
            derive_single_false_tuple G f v uw.1 uw.2 hp cfg0 h0W slot hslot_u hslot_w σv hfv
          obtain ⟨ss2, ext2, slotV2, hlen2, hval2, hrun2, hw2, hne2, hsub2⟩ :=
            ih (resConfigRun cfg0 ss1) hw1 ⟨ext0 ++ ext1, by rw [hrun1, hcfg0_eq, List.append_assoc]⟩
          refine ⟨ss1 ++ ss2, ext1 ++ ext2, fun τ => if τ = σv then outIdx1 else slotV2 τ,
            ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [List.length_append, List.length_cons, Nat.succ_mul]
            omega
          · rw [resConfigValid_append, hval1, hval2, Bool.and_self]
          · rw [resConfigRun_append, hrun2, hrun1, List.append_assoc]
          · simpa [resConfigRun_append] using hw2
          · intro s hs keep
            rcases List.mem_append.mp hs with h1 | h2
            · exact hne1 s h1 keep
            · exact hne2 s h2 keep
          · intro τ hτ hfτ
            rw [resConfigRun_append]
            by_cases hEq : τ = σv
            · subst hEq
              simp only [↓reduceIte]
              rw [hrun2]
              refine ⟨Nat.lt_of_lt_of_le hout1 (by simp), fun lt hlt => ?_⟩
              rw [getD_append_left _ _ _ hout1] at hlt
              exact hsub1 lt hlt
            · simp only [hEq, ↓reduceIte]
              rcases List.mem_cons.mp hτ with hbad | hmem
              · exact absurd hbad hEq
              · exact hsub2 τ hmem hfτ
        · obtain ⟨ss2, ext2, slotV2, hlen2, hval2, hrun2, hw2, hne2, hsub2⟩ :=
            ih cfg0 h0W ⟨ext0, hcfg0_eq⟩
          refine ⟨ss2, ext2, slotV2, ?_, hval2, hrun2, hw2, hne2, ?_⟩
          · rw [List.length_cons, Nat.succ_mul]
            exact le_trans hlen2 (Nat.le_add_right _ _)
          · intro τ hτ hfτ
            rcases List.mem_cons.mp hτ with rfl | hmem
            · exact absurd hfτ hfv
            · exact hsub2 τ hmem hfτ
    obtain ⟨ss, ext, slotV, hlen, hval, hrun, hw, hne, hsub⟩ :=
      hloop (allBoolAssigns k) cfg hcfgW ⟨[], by simp⟩
    rw [length_allBoolAssigns] at hlen
    refine ⟨ss, ext, fun x σ => if x = v then slotV σ else slot x σ,
      hlen, hval, hrun, hw, hne, ?_⟩
    intro x hx σ hfσ
    by_cases hxv : x = v
    · subst hxv
      simp only [↓reduceIte]
      exact hsub σ (mem_allBoolAssigns k σ) hfσ
    · simp only [hxv, ↓reduceIte]
      have hx_lt : x.val < v.val := by
        have hne' : x.val ≠ v.val := fun h => hxv (Fin.ext h)
        omega
      have hx0 := hslot x hx_lt σ hfσ
      rw [hrun]
      refine ⟨Nat.lt_of_lt_of_le hx0.1 (by simp), fun lt hlt => ?_⟩
      rw [getD_append_left _ _ _ hx0.1] at hlt
      exact hx0.2 lt hlt

/-- **Linear-Length, Constant-Width Blackboard Refutation (`pebSubstCNF_linear_length_const_width`):**
for EVERY `G : PebDAG` and EVERY Boolean gadget `f : (Fin k → Bool) → Bool`, `pebSubstCNF G f`
admits a weakening-free `ResConfigProof` of length
`≤ G.numVerts * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) + 2 ^ (k + 1)` and maximum clause width
`≤ 3 * k`. -/
theorem pebSubstCNF_linear_length_const_width (G : PebDAG) {k : Nat}
    (f : (Fin k → Bool) → Bool) :
    ∃ π : ResConfigProof (pebSubstCNF G f),
      π.length ≤ G.numVerts * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) + 2 ^ (k + 1) ∧
      π.maxWidth ≤ 3 * k := by
  have hbuild : ∀ (m : Nat), m ≤ G.numVerts →
      ∃ (ss : List (ResConfigStep (k * G.numVerts)))
        (slot : Fin G.numVerts → (Fin k → Bool) → Nat),
        ss.length ≤ m * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) ∧
        resConfigValid (pebSubstCNF G f) [] ss = true ∧
        cfgMaxWidth (resConfigRun [] ss) ≤ 3 * k ∧
        (∀ s ∈ ss, ∀ keep, s ≠ .erase keep) ∧
        (∀ x : Fin G.numVerts, x.val < m → ∀ σ, f σ = false →
          slot x σ < (resConfigRun [] ss).length ∧
          ∀ lt ∈ (resConfigRun [] ss).getD (slot x σ) [],
            lt ∈ forbidBlockClause (substVar k x) σ) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨[], fun _ _ => 0, by simp, rfl, ?_, ?_, fun _ h => by omega⟩
      · simp [cfgMaxWidth, resConfigRun]
      · intro _ hs _; cases hs
    | succ m ih =>
      intro hm
      obtain ⟨ss1, slot1, hlen1, hval1, hw1, hne1, hslot1⟩ := ih (Nat.le_of_lt hm)
      let v : Fin G.numVerts := ⟨m, hm⟩
      let cfg1 := resConfigRun [] ss1
      obtain ⟨ss2, ext2, slot2, hlen2, hval2, hrun2, hw2, hne2, hslot2⟩ :=
        derive_vertex_all_false G f v cfg1 hw1 slot1 hslot1
      refine ⟨ss1 ++ ss2, slot2, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, Nat.succ_mul]
        omega
      · rw [resConfigValid_append, hval1, hval2, Bool.and_self]
      · simpa [resConfigRun_append] using hw2
      · intro s hs keep
        rcases List.mem_append.mp hs with h1 | h2
        · exact hne1 s h1 keep
        · exact hne2 s h2 keep
      · intro x hx σ hfσ
        rw [resConfigRun_append]
        exact hslot2 x (by simpa [v] using hx) σ hfσ
  obtain ⟨ss1, slot, hlen1, hval1, hw1, hne1, hslot⟩ := hbuild G.numVerts le_rfl
  let specSink : (Fin k → Bool) → Sum Nat (Clause (k * G.numVerts)) := fun σ =>
    if f σ then .inr (forbidBlockClause (substVar k G.sink) σ) else .inl (slot G.sink σ)
  have hspecSink : ∀ σ,
      (∀ i, specSink σ = .inl i → i < (resConfigRun [] ss1).length ∧
        ∀ lt ∈ (resConfigRun [] ss1).getD i [], lt ∈ [] ++ forbidBlockClause (substVar k G.sink) σ) ∧
      (∀ ax, specSink σ = .inr ax → ax ∈ pebSubstCNF G f ∧
        ∀ lt ∈ ax, lt ∈ [] ++ forbidBlockClause (substVar k G.sink) σ) := by
    intro σ
    constructor
    · intro i hi
      dsimp only [specSink] at hi
      cases hfs : f σ with
      | true => simp [hfs] at hi
      | false =>
        simp only [hfs, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq] at hi
        subst hi
        have hs := hslot G.sink G.sink.isLt σ hfs
        exact ⟨hs.1, fun lt hlt => by simpa using hs.2 lt hlt⟩
    · intro ax ha
      dsimp only [specSink] at ha
      cases hfs : f σ with
      | false => simp [hfs] at ha
      | true =>
        simp only [hfs, ↓reduceIte, Sum.inr.injEq] at ha
        subst ha
        exact ⟨mem_pebSubstSink f hfs, fun lt hlt => by simpa using hlt⟩
  have hprefSink_disj : ∀ lt ∈ ([] : Clause (k * G.numVerts)),
      ∀ j : Fin k, lt.var ≠ substVar k G.sink j := fun _ h => False.elim (List.not_mem_nil h)
  have hprefSink_W : ([] : Clause (k * G.numVerts)).length + k ≤ 3 * k := by
    simp only [List.length_nil, Nat.zero_add]; omega
  obtain ⟨ss2, _, outIdx, hlen2, hval2, _, hw2, hne2, hout2, hsub2⟩ :=
    eliminate_block_exists (pebSubstCNF G f) (substVar k G.sink)
      (fun j₁ j₂ h => (substVar_inj h).2) [] hprefSink_disj
      (3 * k) hprefSink_W (resConfigRun [] ss1) hw1 specSink hspecSink
  have hnil : ([] : Clause (k * G.numVerts)) ∈ resConfigRun [] (ss1 ++ ss2) := by
    rw [resConfigRun_append]
    have hget : (resConfigRun (resConfigRun [] ss1) ss2).getD outIdx [] = [] := by
      cases hc : (resConfigRun (resConfigRun [] ss1) ss2).getD outIdx [] with
      | nil => rfl
      | cons lt _ =>
        have hbad := hsub2 lt (by rw [hc]; exact List.mem_cons_self)
        cases hbad
    have hmem : (resConfigRun (resConfigRun [] ss1) ss2).getD outIdx [] ∈
        resConfigRun (resConfigRun [] ss1) ss2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hout2, Option.getD_some]
      exact List.getElem_mem hout2
    rwa [hget] at hmem
  have hneAll : ∀ s ∈ ss1 ++ ss2, ∀ keep, s ≠ .erase keep := fun s hs keep => by
    rcases List.mem_append.mp hs with h1 | h2
    · exact hne1 s h1 keep
    · exact hne2 s h2 keep
  refine ⟨{
    steps := ss1 ++ ss2
    valid := by rw [resConfigValid_append, hval1, hval2, Bool.and_self]
    derives_nil := hnil
  }, ?_, ?_⟩
  · simp only [ResConfigProof.length, List.length_append]
    omega
  · unfold ResConfigProof.maxWidth
    apply resConfigTraceMaxWidth_le
    intro cfg hcfg
    refine le_trans (cfgMaxWidth_le_of_subset fun c hc =>
      mem_resConfigTrace_mem_run_of_no_erase [] (ss1 ++ ss2) hneAll hcfg hc) ?_
    rw [resConfigRun_append]
    exact hw2

/-- **Linear-Size, Constant-Width DAG Resolution Upper Bound (`pebSubstCNF_dagRes_linear_const_width`):**
every `pebSubstCNF G f` admits a `DAGResProof` of size
`≤ G.numVerts * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) + 2 ^ (k + 1) + 1` and width `≤ 3 * k`. -/
theorem pebSubstCNF_dagRes_linear_const_width (G : PebDAG) {k : Nat}
    (f : (Fin k → Bool) → Bool) :
    ∃ π : DAGResProof (pebSubstCNF G f),
      π.size ≤ G.numVerts * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) + 2 ^ (k + 1) + 1 ∧
      π.width ≤ 3 * k := by
  obtain ⟨π₀, hlen, hw⟩ := pebSubstCNF_linear_length_const_width G f
  obtain ⟨hsz, hdw⟩ := resConfig_to_dagRes_spec π₀
  exact ⟨resConfig_to_dagRes π₀, by omega, by omega⟩

/-- **Linear-Step Blackboard Space Compilation (`pebSubstCNF_resSpace_linear_const_width`):**
every `pebSubstCNF G f` admits a `ResSpaceProof` of step count
`≤ G.numVerts * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) + 2 ^ (k + 1)`. -/
theorem pebSubstCNF_resSpace_linear_const_width (G : PebDAG) {k : Nat}
    (f : (Fin k → Bool) → Bool) :
    ∃ π : ResSpaceProof (pebSubstCNF G f),
      π.steps.length ≤ G.numVerts * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) + 2 ^ (k + 1) := by
  obtain ⟨π₀, hlen, _⟩ := pebSubstCNF_linear_length_const_width G f
  exact ⟨π₀.toResSpace, by rw [(resConfig_toResSpace_preserves π₀).1]; exact hlen⟩

end PNP.BSNSubstitutionPebblingCore
