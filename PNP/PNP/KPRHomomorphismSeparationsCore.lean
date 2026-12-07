/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneHomomorphismHierarchyCore

/-!
# KPR Monotone Homomorphism Core & `mVF ⊊ mVBP` Separation

This module formalizes Sections 1–2 of the monotone algebraic hierarchy separations of
Komarath, Pandey, and Rahul (*Algorithmica* 2023, `doi:10.1007/s00453-023-01108-0`,
`arXiv:2011.04778`) building on `PNP.MonotoneHomomorphismHierarchyCore`:

1. **Layered Pattern Homomorphism Polynomials & Boundary Freezing (`Section 1`):**
   - Defines edge-color block variables `lhomNumVars G V = G.edges.length * (V * V)`,
     `lhomVarIdx`, indicator monomials `lhomMonomial G V φ`, formal polynomials
     `lhomFormalPoly G V`, and `lhomPolyFamily`, proving injective coloring-to-monomial
     realization whenever `G` has no isolated vertices.
   - Proves the universal `2`-factor and `k`-factor boundary-color constancy theorems
     (`lhom_twoFactor_card_le`, `lhom_kway_card_le`): any factor partition whose Minkowski sum
     lies inside `(lhomFormalPoly G V).supp` freezes every vertex color on the active
     `patternBoundaryVerts` / `multiPartBoundary`, bounding support cardinality by
     `V ^ (G.numV - |Boundary|)`.
2. **`mVF ⊊ mVBP` via Layered Path Homomorphisms (`Section 2`):**
   - Defines `lhomPathFamily` (`LHom_{P_{n+2}, n+2}`).
   - Proves `lhomPathFamily_inMVBP` via the explicit layered polynomial-size `pathLhomABP`.
   - Proves `monoFormula_lhom_lower_bound` (`(n + 2) ^ Nat.log2 (n + 1) ≤ Φ.size`) by
     interval-partition structural induction along `P_{n+2}`, deducing
     `lhomPathFamily_not_inMVF`.

We credit `https://github.com/cslib-community/cslib-frontier`,
`https://github.com/kolinhuang0427/open-math-results` (`Balaji2014SkewCircuits.lean`, `@859c009a`),
`open-goat` (`GrenetMinor.lean`), and `PierreSenellart/descriptive-complexity`
(`Permanent/Minor.lean`) as related prior art.
-/

set_option autoImplicit false

namespace PNP.KPRHomomorphismSeparationsCore

open scoped BigOperators
open PNP.MonotoneAlgebraicCore
open PNP.MonotoneHomomorphismHierarchyCore

/-! ## Section 1: Layered Pattern Homomorphism Polynomials & Boundary Freezing -/

/-- Total variable count `|E(G)| * V^2` for the `V`-colored edge homomorphism polynomial of `G`. -/
def lhomNumVars (G : PatternGraph) (V : Nat) : Nat :=
  G.edges.length * (V * V)

private theorem lhomVarIdx_lt (G : PatternGraph) (V : Nat) (e : Fin G.edges.length)
    (a b : Fin V) : e.val * (V * V) + (a.val * V + b.val) < lhomNumVars G V := by
  have ha : a.val < V := a.isLt
  have hb : b.val < V := b.isLt
  have he : e.val < G.edges.length := e.isLt
  have hab : a.val * V + b.val < V * V := by
    calc a.val * V + b.val < a.val * V + V := Nat.add_lt_add_left hb _
    _ = (a.val + 1) * V := by ring
    _ ≤ V * V := Nat.mul_le_mul_right V ha
  have h1 : (e.val + 1) * (V * V) ≤ G.edges.length * (V * V) :=
    Nat.mul_le_mul_right (V * V) he
  have h2 : e.val * (V * V) + (a.val * V + b.val) < (e.val + 1) * (V * V) := by
    calc e.val * (V * V) + (a.val * V + b.val)
        < e.val * (V * V) + V * V := Nat.add_lt_add_left hab _
    _ = (e.val + 1) * (V * V) := by ring
  exact Nat.lt_of_lt_of_le h2 h1

/-- Canonical variable index `x_{e, a, b}` for graph edge `e` and endpoint colors `a, b < V`. -/
def lhomVarIdx (G : PatternGraph) (V : Nat) (e : Fin G.edges.length) (a b : Fin V) :
    Fin (lhomNumVars G V) :=
  ⟨e.val * (V * V) + (a.val * V + b.val), lhomVarIdx_lt G V e a b⟩

/-- Recover `e, a, b` uniquely from `lhomVarIdx G V e a b`. -/
theorem lhomVarIdx_inj {G : PatternGraph} {V : Nat}
    {e₁ e₂ : Fin G.edges.length} {a₁ a₂ b₁ b₂ : Fin V}
    (h : lhomVarIdx G V e₁ a₁ b₁ = lhomVarIdx G V e₂ a₂ b₂) :
    e₁ = e₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hv := congrArg Fin.val h
  dsimp only [lhomVarIdx] at hv
  have hV : 0 < V := Nat.lt_of_le_of_lt (Nat.zero_le _) a₁.isLt
  have hVV : 0 < V * V := Nat.mul_pos hV hV
  have hab1 : a₁.val * V + b₁.val < V * V := by
    calc a₁.val * V + b₁.val < a₁.val * V + V := Nat.add_lt_add_left b₁.isLt _
    _ = (a₁.val + 1) * V := by ring
    _ ≤ V * V := Nat.mul_le_mul_right V a₁.isLt
  have hab2 : a₂.val * V + b₂.val < V * V := by
    calc a₂.val * V + b₂.val < a₂.val * V + V := Nat.add_lt_add_left b₂.isLt _
    _ = (a₂.val + 1) * V := by ring
    _ ≤ V * V := Nat.mul_le_mul_right V a₂.isLt
  have he_val : e₁.val = e₂.val := by
    have hdiv1 : (e₁.val * (V * V) + (a₁.val * V + b₁.val)) / (V * V) = e₁.val := by
      rw [Nat.add_comm, Nat.mul_comm e₁.val, Nat.add_mul_div_left _ _ hVV,
        Nat.div_eq_of_lt hab1, Nat.zero_add]
    have hdiv2 : (e₂.val * (V * V) + (a₂.val * V + b₂.val)) / (V * V) = e₂.val := by
      rw [Nat.add_comm, Nat.mul_comm e₂.val, Nat.add_mul_div_left _ _ hVV,
        Nat.div_eq_of_lt hab2, Nat.zero_add]
    rw [← hdiv1, hv, hdiv2]
  have he : e₁ = e₂ := Fin.ext he_val
  have hrest : a₁.val * V + b₁.val = a₂.val * V + b₂.val := by
    rw [he_val] at hv; exact Nat.add_left_cancel hv
  have ha_val : a₁.val = a₂.val := by
    have d1 : (a₁.val * V + b₁.val) / V = a₁.val := by
      rw [Nat.add_comm, Nat.mul_comm a₁.val, Nat.add_mul_div_left _ _ hV,
        Nat.div_eq_of_lt b₁.isLt, Nat.zero_add]
    have d2 : (a₂.val * V + b₂.val) / V = a₂.val := by
      rw [Nat.add_comm, Nat.mul_comm a₂.val, Nat.add_mul_div_left _ _ hV,
        Nat.div_eq_of_lt b₂.isLt, Nat.zero_add]
    rw [← d1, hrest, d2]
  have hb_val : b₁.val = b₂.val := by rw [ha_val] at hrest; exact Nat.add_left_cancel hrest
  exact ⟨he, Fin.ext ha_val, Fin.ext hb_val⟩

/-- Recover the pattern edge `e` owning variable `idx : Fin (lhomNumVars G V)`. -/
def lhomEdgeOfIdx (G : PatternGraph) (V : Nat)
    (idx : Fin (lhomNumVars G V)) : Fin G.edges.length :=
  ⟨idx.val / (V * V), Nat.div_lt_of_lt_mul (by
    simpa [lhomNumVars, Nat.mul_comm] using idx.isLt)⟩

private theorem lhomEdgeOfIdx_varIdx (G : PatternGraph) (V : Nat) (hV : 0 < V)
    (e : Fin G.edges.length) (a b : Fin V) :
    lhomEdgeOfIdx G V (lhomVarIdx G V e a b) = e := by
  apply Fin.ext
  dsimp only [lhomEdgeOfIdx, lhomVarIdx]
  have hVV : 0 < V * V := Nat.mul_pos hV hV
  have hab : a.val * V + b.val < V * V := by
    calc a.val * V + b.val < a.val * V + V := Nat.add_lt_add_left b.isLt _
    _ = (a.val + 1) * V := by ring
    _ ≤ V * V := Nat.mul_le_mul_right V a.isLt
  rw [Nat.add_comm, Nat.mul_comm e.val, Nat.add_mul_div_left _ _ hVV,
    Nat.div_eq_of_lt hab, Nat.zero_add]

/-- Recover the source color `a : Fin V` encoded in variable `idx`. -/
def lhomColorLOfIdx (G : PatternGraph) (V : Nat) (hV : 0 < V)
    (idx : Fin (lhomNumVars G V)) : Fin V :=
  ⟨(idx.val % (V * V)) / V, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hV hV))⟩

/-- Recover the target color `b : Fin V` encoded in variable `idx`. -/
def lhomColorROfIdx (G : PatternGraph) (V : Nat) (hV : 0 < V)
    (idx : Fin (lhomNumVars G V)) : Fin V :=
  ⟨(idx.val % (V * V)) % V, Nat.mod_lt _ hV⟩

/-- Canonical round-trip decoding of `idx : Fin (lhomNumVars G V)`. -/
theorem lhomVarIdx_eta (G : PatternGraph) (V : Nat) (hV : 0 < V)
    (idx : Fin (lhomNumVars G V)) :
    lhomVarIdx G V (lhomEdgeOfIdx G V idx)
      (lhomColorLOfIdx G V hV idx) (lhomColorROfIdx G V hV idx) = idx := by
  apply Fin.ext
  dsimp only [lhomVarIdx, lhomEdgeOfIdx, lhomColorLOfIdx, lhomColorROfIdx]
  have hm1 : (idx.val % (V * V)) / V * V + (idx.val % (V * V)) % V = idx.val % (V * V) := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  rw [hm1, Nat.mul_comm (idx.val / (V * V)), Nat.div_add_mod]

private theorem lhomColorLOfIdx_varIdx (G : PatternGraph) (V : Nat) (hV : 0 < V)
    (e : Fin G.edges.length) (a b : Fin V) :
    lhomColorLOfIdx G V hV (lhomVarIdx G V e a b) = a :=
  (lhomVarIdx_inj ((lhomEdgeOfIdx_varIdx G V hV e a b ▸
    lhomVarIdx_eta G V hV (lhomVarIdx G V e a b)))).2.1

private theorem lhomColorROfIdx_varIdx (G : PatternGraph) (V : Nat) (hV : 0 < V)
    (e : Fin G.edges.length) (a b : Fin V) :
    lhomColorROfIdx G V hV (lhomVarIdx G V e a b) = b :=
  (lhomVarIdx_inj ((lhomEdgeOfIdx_varIdx G V hV e a b ▸
    lhomVarIdx_eta G V hV (lhomVarIdx G V e a b)))).2.2

/-- Left endpoint vertex index of edge `e` in `G : PatternGraph`. -/
def edgeU (G : PatternGraph) (e : Fin G.edges.length) : Fin G.numV :=
  ⟨(G.edges[e]).1, (G.wf _ (List.getElem_mem e.isLt)).1⟩

/-- Right endpoint vertex index of edge `e` in `G : PatternGraph`. -/
def edgeV (G : PatternGraph) (e : Fin G.edges.length) : Fin G.numV :=
  ⟨(G.edges[e]).2, (G.wf _ (List.getElem_mem e.isLt)).2.1⟩

/-- Monomial `∏_{e ∈ E(G)} x_{e, φ(u_e), φ(v_e)}` realizing vertex coloring `φ : Fin G.numV → Fin V`. -/
def lhomMonomial (G : PatternGraph) (V : Nat) (φ : Fin G.numV → Fin V) :
    Monomial (lhomNumVars G V) :=
  ⟨fun idx =>
    if 0 < V then
      let e := lhomEdgeOfIdx G V idx
      if idx = lhomVarIdx G V e (φ (edgeU G e)) (φ (edgeV G e)) then 1 else 0
    else 0⟩

private theorem lhomMonomial_exp_varIdx (G : PatternGraph) {V : Nat} (hV : 0 < V)
    (φ : Fin G.numV → Fin V) (e : Fin G.edges.length) (a b : Fin V) :
    (lhomMonomial G V φ).exp (lhomVarIdx G V e a b) =
      if a = φ (edgeU G e) ∧ b = φ (edgeV G e) then 1 else 0 := by
  dsimp only [lhomMonomial]
  rw [ite_eq_left hV]
  have hed : lhomEdgeOfIdx G V (lhomVarIdx G V e a b) = e := lhomEdgeOfIdx_varIdx G V hV e a b
  rw [hed]
  by_cases h : a = φ (edgeU G e) ∧ b = φ (edgeV G e)
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have hne : lhomVarIdx G V e a b ≠ lhomVarIdx G V e (φ (edgeU G e)) (φ (edgeV G e)) := by
      intro heq
      rcases lhomVarIdx_inj heq with ⟨_, h1, h2⟩
      exact h ⟨h1, h2⟩
    simp [h, hne]

private theorem lhomMonomial_eval {G : PatternGraph} {V : Nat} (hV : 0 < V)
    {S : Type*} [CommSemiring S] (φ : Fin G.numV → Fin V) (x : Fin (lhomNumVars G V) → S) :
    (lhomMonomial G V φ).eval x =
      ∏ e : Fin G.edges.length, x (lhomVarIdx G V e (φ (edgeU G e)) (φ (edgeV G e))) := by
  unfold Monomial.eval
  let equ : (Fin G.edges.length × (Fin V × Fin V)) ≃ Fin (lhomNumVars G V) :=
    { toFun := fun p => lhomVarIdx G V p.1 p.2.1 p.2.2
      invFun := fun idx =>
        (lhomEdgeOfIdx G V idx, (lhomColorLOfIdx G V hV idx, lhomColorROfIdx G V hV idx))
      left_inv := fun ⟨e, a, b⟩ => by
        simp [lhomEdgeOfIdx_varIdx G V hV, lhomColorLOfIdx_varIdx G V hV,
          lhomColorROfIdx_varIdx G V hV]
      right_inv := fun idx => lhomVarIdx_eta G V hV idx }
  rw [← Fintype.prod_equiv equ
    (fun p => (x (lhomVarIdx G V p.1 p.2.1 p.2.2)) ^
      ((lhomMonomial G V φ).exp (lhomVarIdx G V p.1 p.2.1 p.2.2)))
    (fun idx => (x idx) ^ ((lhomMonomial G V φ).exp idx)) (fun _ => rfl)]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Fintype.prod_prod_type]
  have hrow : ∀ a : Fin V,
      (∏ b : Fin V, (x (lhomVarIdx G V e a b)) ^
        ((lhomMonomial G V φ).exp (lhomVarIdx G V e a b))) =
        if a = φ (edgeU G e) then x (lhomVarIdx G V e (φ (edgeU G e)) (φ (edgeV G e))) else 1 := by
    intro a
    by_cases ha : a = φ (edgeU G e)
    · rw [ite_eq_left ha, Finset.prod_eq_single (φ (edgeV G e))]
      · rw [ha, lhomMonomial_exp_varIdx G hV φ e (φ (edgeU G e)) (φ (edgeV G e))]
        simp
      · intro b _ hne
        rw [lhomMonomial_exp_varIdx G hV φ e a b]
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right ha]
      refine Finset.prod_eq_one fun b _ => ?_
      rw [lhomMonomial_exp_varIdx G hV φ e a b]
      simp [ha]
  calc (∏ a : Fin V, ∏ b : Fin V,
          (x (lhomVarIdx G V e a b)) ^ ((lhomMonomial G V φ).exp (lhomVarIdx G V e a b)))
      = ∏ a : Fin V,
          (if a = φ (edgeU G e) then x (lhomVarIdx G V e (φ (edgeU G e)) (φ (edgeV G e))) else 1) :=
        Finset.prod_congr rfl fun a _ => hrow a
    _ = x (lhomVarIdx G V e (φ (edgeU G e)) (φ (edgeV G e))) := by
        rw [Finset.prod_eq_single (φ (edgeU G e))]
        · simp
        · intro a _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem lhomMonomial_degree_le {G : PatternGraph} {V : Nat} (φ : Fin G.numV → Fin V) :
    (lhomMonomial G V φ).degree ≤ G.edges.length := by
  by_cases hV : 0 < V
  · unfold Monomial.degree
    let equ : (Fin G.edges.length × (Fin V × Fin V)) ≃ Fin (lhomNumVars G V) :=
      { toFun := fun p => lhomVarIdx G V p.1 p.2.1 p.2.2
        invFun := fun idx =>
          (lhomEdgeOfIdx G V idx, (lhomColorLOfIdx G V hV idx, lhomColorROfIdx G V hV idx))
        left_inv := fun ⟨e, a, b⟩ => by
          simp [lhomEdgeOfIdx_varIdx G V hV, lhomColorLOfIdx_varIdx G V hV,
            lhomColorROfIdx_varIdx G V hV]
        right_inv := fun idx => lhomVarIdx_eta G V hV idx }
    rw [← Fintype.sum_equiv equ
      (fun p => (lhomMonomial G V φ).exp (lhomVarIdx G V p.1 p.2.1 p.2.2))
      (fun idx => (lhomMonomial G V φ).exp idx) (fun _ => rfl),
      Fintype.sum_prod_type]
    have hrow : ∀ e : Fin G.edges.length,
        (∑ p : Fin V × Fin V, (lhomMonomial G V φ).exp (lhomVarIdx G V e p.1 p.2)) = 1 := by
      intro e
      rw [Fintype.sum_prod_type]
      have ha : ∀ a : Fin V,
          (∑ b : Fin V, (lhomMonomial G V φ).exp (lhomVarIdx G V e a b)) =
            if a = φ (edgeU G e) then 1 else 0 := by
        intro a
        by_cases hau : a = φ (edgeU G e)
        · rw [ite_eq_left hau, Finset.sum_eq_single (φ (edgeV G e))]
          · rw [hau, lhomMonomial_exp_varIdx G hV φ e]; simp
          · intro b _ hne; rw [lhomMonomial_exp_varIdx G hV φ e a b]; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [ite_eq_right hau]
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [lhomMonomial_exp_varIdx G hV φ e a b]; simp [hau]
      calc (∑ a : Fin V, ∑ b : Fin V, (lhomMonomial G V φ).exp (lhomVarIdx G V e a b))
          = ∑ a : Fin V, (if a = φ (edgeU G e) then 1 else 0) :=
            Finset.sum_congr rfl fun a _ => ha a
        _ = 1 := by simp
    simp_rw [hrow]
    simp
  · unfold Monomial.degree
    have h0 : ∀ idx : Fin (lhomNumVars G V), (lhomMonomial G V φ).exp idx = 0 := by
      intro idx; dsimp [lhomMonomial]; rw [ite_eq_right hV]
    simp [h0]

/-- Non-isolated vertex property: every vertex of `G` is incident to at least one edge. -/
def NoIsolatedVerts (G : PatternGraph) : Prop :=
  ∀ v : Fin G.numV, ∃ e : Fin G.edges.length, edgeU G e = v ∨ edgeV G e = v

private theorem lhomMonomial_inj {G : PatternGraph} (hno : NoIsolatedVerts G)
    {V : Nat} (hV : 0 < V) :
    Function.Injective (lhomMonomial G V) := by
  intro φ₁ φ₂ h
  funext v
  obtain ⟨e, he⟩ := hno v
  have hexp : (lhomMonomial G V φ₁).exp (lhomVarIdx G V e (φ₁ (edgeU G e)) (φ₁ (edgeV G e))) =
      (lhomMonomial G V φ₂).exp (lhomVarIdx G V e (φ₁ (edgeU G e)) (φ₁ (edgeV G e))) := by
    rw [h]
  rw [lhomMonomial_exp_varIdx G hV φ₁ e, lhomMonomial_exp_varIdx G hV φ₂ e] at hexp
  simp only [and_self, ↓reduceIte] at hexp
  by_cases hc : φ₁ (edgeU G e) = φ₂ (edgeU G e) ∧ φ₁ (edgeV G e) = φ₂ (edgeV G e)
  · rcases he with rfl | rfl
    · exact hc.1
    · exact hc.2
  · simp [hc] at hexp

/-- Formal monotone homomorphism polynomial `∑_{φ : V(G) → Fin V} ∏_{e ∈ E(G)} x_{e, φ(u), φ(v)}`. -/
def lhomFormalPoly (G : PatternGraph) (V : Nat) : MonoFormalPoly (lhomNumVars G V) where
  supp := (Finset.univ : Finset (Fin G.numV → Fin V)).image (lhomMonomial G V)
  coeff m := if m ∈ (Finset.univ : Finset (Fin G.numV → Fin V)).image (lhomMonomial G V) then 1 else 0

/-- `lhomFormalPoly G V` satisfies the zero-cancellation `Valid` invariant. -/
theorem lhomFormalPoly_valid (G : PatternGraph) (V : Nat) :
    (lhomFormalPoly G V).Valid := by
  intro m
  dsimp only [lhomFormalPoly]
  split_ifs with hm
  · exact ⟨fun _ => Nat.zero_lt_one, fun _ => hm⟩
  · exact ⟨fun h => absurd h hm, fun h => absurd h (Nat.lt_irrefl 0)⟩

/-- Evaluate `(lhomFormalPoly G V)` on any commutative semiring `S`. -/
theorem lhomFormalPoly_eval {G : PatternGraph} (hno : NoIsolatedVerts G)
    {V : Nat} (hV : 0 < V) {S : Type*} [CommSemiring S] (x : Fin (lhomNumVars G V) → S) :
    (lhomFormalPoly G V).eval x =
      ∑ φ : Fin G.numV → Fin V,
        ∏ e : Fin G.edges.length, x (lhomVarIdx G V e (φ (edgeU G e)) (φ (edgeV G e))) := by
  unfold MonoFormalPoly.eval lhomFormalPoly
  dsimp only
  have hclean : (∑ m ∈ (Finset.univ : Finset (Fin G.numV → Fin V)).image (lhomMonomial G V),
      ((if m ∈ (Finset.univ : Finset (Fin G.numV → Fin V)).image (lhomMonomial G V)
        then 1 else 0 : Nat) : S) * m.eval x) =
      ∑ m ∈ (Finset.univ : Finset (Fin G.numV → Fin V)).image (lhomMonomial G V), m.eval x := by
    refine Finset.sum_congr rfl fun m hm => by simp [hm]
  rw [hclean, Finset.sum_image (fun a _ b _ h => lhomMonomial_inj hno hV h)]
  refine Finset.sum_congr rfl fun φ _ => lhomMonomial_eval hV φ x

/-- Support cardinality of `lhomFormalPoly G V` is `V ^ G.numV` when `G` has no isolated vertices. -/
theorem lhomFormalPoly_card {G : PatternGraph} (hno : NoIsolatedVerts G)
    {V : Nat} (hV : 0 < V) :
    (lhomFormalPoly G V).supp.card = V ^ G.numV := by
  dsimp only [lhomFormalPoly]
  rw [Finset.card_image_of_injective _ (lhomMonomial_inj hno hV), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Generic `PolyFamily` wrapper for `LHom_{G n, V n}` assuming non-isolated `G n` and `V n > 0`. -/
def lhomPolyFamily (G : Nat → PatternGraph) (V : Nat → Nat) : PolyFamily where
  numVars n := lhomNumVars (G n) (V n)
  supp n := (lhomFormalPoly (G n) (V n)).supp
  coeff n m := ((lhomFormalPoly (G n) (V n)).coeff m : Int)
  mem_supp_iff n m := by
    have hv := lhomFormalPoly_valid (G n) (V n) m
    constructor <;> intro h
    · exact Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hv.mp h))
    · exact hv.mpr (Nat.pos_of_ne_zero (Int.natCast_ne_zero.mp h))

/-- Degree of `lhomPolyFamily G V n` is at most `(G n).edges.length`. -/
theorem lhomPolyFamily_degree_le (G : Nat → PatternGraph) (V : Nat → Nat) (n : Nat) :
    (lhomPolyFamily G V).degree n ≤ (G n).edges.length := by
  unfold PolyFamily.degree lhomPolyFamily lhomFormalPoly
  dsimp only
  refine Finset.sup_le fun m hm => ?_
  rw [Finset.mem_image] at hm
  obtain ⟨φ, _, rfl⟩ := hm
  exact lhomMonomial_degree_le φ

/-- Pointwise evaluation of `lhomPolyFamily G V` equals `(lhomFormalPoly (G n) (V n)).eval`. -/
theorem lhomPolyFamily_eval (G : Nat → PatternGraph) (V : Nat → Nat)
    (n : Nat) {R : Type*} [CommRing R] (x : Fin ((lhomPolyFamily G V).numVars n) → R) :
    (lhomPolyFamily G V).eval n x = (lhomFormalPoly (G n) (V n)).eval x := by
  unfold PolyFamily.eval MonoFormalPoly.eval lhomPolyFamily
  dsimp only
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Int.cast_natCast]

/-- Edge-block exponent total `∑_{a, b < V} m.exp x_{e, a, b}` of monomial `m` on edge `e`. -/
def lhomBlockExp (G : PatternGraph) (V : Nat)
    (m : Monomial (lhomNumVars G V)) (e : Fin G.edges.length) : Nat :=
  ∑ a : Fin V, ∑ b : Fin V, m.exp (lhomVarIdx G V e a b)

/-- Additivity of `lhomBlockExp` under monomial multiplication. -/
theorem lhomBlockExp_add (G : PatternGraph) (V : Nat)
    (m₁ m₂ : Monomial (lhomNumVars G V)) (e : Fin G.edges.length) :
    lhomBlockExp G V (m₁ + m₂) e = lhomBlockExp G V m₁ e + lhomBlockExp G V m₂ e := by
  unfold lhomBlockExp
  simp only [Monomial.add_exp, Finset.sum_add_distrib]

/-- Every `lhomMonomial` has unit `lhomBlockExp` on every graph edge when `0 < V`. -/
theorem lhomBlockExp_lhomMonomial {G : PatternGraph} {V : Nat} (hV : 0 < V)
    (φ : Fin G.numV → Fin V) (e : Fin G.edges.length) :
    lhomBlockExp G V (lhomMonomial G V φ) e = 1 := by
  unfold lhomBlockExp
  have ha : ∀ a : Fin V,
      (∑ b : Fin V, (lhomMonomial G V φ).exp (lhomVarIdx G V e a b)) =
        if a = φ (edgeU G e) then 1 else 0 := by
    intro a
    by_cases hau : a = φ (edgeU G e)
    · rw [ite_eq_left hau, Finset.sum_eq_single (φ (edgeV G e))]
      · rw [hau, lhomMonomial_exp_varIdx G hV φ e]; simp
      · intro b _ hne; rw [lhomMonomial_exp_varIdx G hV φ e a b]; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right hau]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [lhomMonomial_exp_varIdx G hV φ e a b]; simp [hau]
  calc (∑ a : Fin V, ∑ b : Fin V, (lhomMonomial G V φ).exp (lhomVarIdx G V e a b))
      = ∑ a : Fin V, (if a = φ (edgeU G e) then 1 else 0) :=
        Finset.sum_congr rfl fun a _ => ha a
    _ = 1 := by simp

/-- Block exponent of `Monomial.single` indicator on variable `(e, a, b)`. -/
theorem lhomBlockExp_single {G : PatternGraph} {V : Nat}
    (e : Fin G.edges.length) (a b : Fin V) (e' : Fin G.edges.length) :
    lhomBlockExp G V (Monomial.single (lhomVarIdx G V e a b)) e' = if e' = e then 1 else 0 := by
  unfold lhomBlockExp
  by_cases he : e' = e
  · subst he
    rw [ite_eq_left rfl, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp only [Monomial.single_exp]
        split_ifs with h
        · exact absurd (lhomVarIdx_inj h).2.2 hb'
        · rfl
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ => ?_
      simp only [Monomial.single_exp]
      split_ifs with h
      · exact absurd (lhomVarIdx_inj h).2.1 ha'
      · rfl
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right he]
    refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => ?_
    simp only [Monomial.single_exp]
    split_ifs with h
    · exact absurd (lhomVarIdx_inj h).1 he
    · rfl

/-- Zero monomial has zero block exponent on every edge. -/
theorem lhomBlockExp_zero (G : PatternGraph) (V : Nat) (e : Fin G.edges.length) :
    lhomBlockExp G V 0 e = 0 := by
  simp [lhomBlockExp]

private theorem exp_le_lhomBlockExp {G : PatternGraph} {V : Nat}
    (m : Monomial (lhomNumVars G V)) (e : Fin G.edges.length) (a b : Fin V) :
    m.exp (lhomVarIdx G V e a b) ≤ lhomBlockExp G V m e := by
  unfold lhomBlockExp
  have h1 : m.exp (lhomVarIdx G V e a b) ≤
      ∑ b' : Fin V, m.exp (lhomVarIdx G V e a b') :=
    Finset.single_le_sum (f := fun b' : Fin V => m.exp (lhomVarIdx G V e a b'))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  have h2 : (∑ b' : Fin V, m.exp (lhomVarIdx G V e a b')) ≤
      ∑ a' : Fin V, ∑ b' : Fin V, m.exp (lhomVarIdx G V e a' b') :=
    Finset.single_le_sum (f := fun a' : Fin V =>
      ∑ b' : Fin V, m.exp (lhomVarIdx G V e a' b'))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  exact Nat.le_trans h1 h2

/-- Active pattern-edge set `E(P) ⊆ E(G)` touched by monomial factor `P`. -/
noncomputable def factorEdgeSet (G : PatternGraph) (V : Nat)
    (P : Finset (Monomial (lhomNumVars G V))) : Finset (Fin G.edges.length) :=
  by classical exact Finset.univ.filter fun e => ∃ a ∈ P, 0 < lhomBlockExp G V a e

/-- Membership equivalence for `factorEdgeSet`. -/
theorem mem_factorEdgeSet_iff {G : PatternGraph} {V : Nat}
    {P : Finset (Monomial (lhomNumVars G V))} {e : Fin G.edges.length} :
    e ∈ factorEdgeSet G V P ↔ ∃ a ∈ P, 0 < lhomBlockExp G V a e := by
  classical
  simp [factorEdgeSet]

/-- In a nonempty 2-factor decomposition inside `supp(LHom_{G, V})`, `factorEdgeSet` is invariant
across all monomials in `P` and its complement across all monomials in `Q`. -/
theorem factorEdgeSet_pair_partition {G : PatternGraph} {V : Nat} (hV : 0 < V)
    {P Q : Finset (Monomial (lhomNumVars G V))}
    (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hsub : minkowskiSum P Q ⊆ (lhomFormalPoly G V).supp) :
    (∀ a ∈ P, ∀ e, lhomBlockExp G V a e = if e ∈ factorEdgeSet G V P then 1 else 0) ∧
    (∀ b ∈ Q, ∀ e, lhomBlockExp G V b e = if e ∉ factorEdgeSet G V P then 1 else 0) := by
  have hsum1 : ∀ a ∈ P, ∀ b ∈ Q, ∀ e, lhomBlockExp G V a e + lhomBlockExp G V b e = 1 := by
    intro a ha b hb e
    have hm := hsub (mem_minkowskiSum.mpr ⟨a, ha, b, hb, rfl⟩)
    simp only [lhomFormalPoly, Finset.mem_image, Finset.mem_univ, true_and] at hm
    obtain ⟨φ, hφ⟩ := hm
    rw [← lhomBlockExp_add, ← hφ, lhomBlockExp_lhomMonomial hV φ e]
  refine ⟨fun a ha e => ?_, fun b hb e => ?_⟩
  · by_cases he : e ∈ factorEdgeSet G V P
    · rw [ite_eq_left he]
      obtain ⟨a', ha', hpos⟩ := mem_factorEdgeSet_iff.mp he
      obtain ⟨b₀, hb₀⟩ := hQ
      have h1 := hsum1 a' ha' b₀ hb₀ e
      have h2 := hsum1 a ha b₀ hb₀ e
      omega
    · rw [ite_eq_right he]
      by_contra hne
      exact he (mem_factorEdgeSet_iff.mpr ⟨a, ha, Nat.pos_of_ne_zero hne⟩)
  · by_cases he : e ∈ factorEdgeSet G V P
    · rw [ite_eq_right (not_not.mpr he)]
      obtain ⟨a', ha', hpos⟩ := mem_factorEdgeSet_iff.mp he
      have h1 := hsum1 a' ha' b hb e
      omega
    · rw [ite_eq_left he]
      obtain ⟨a₀, ha₀⟩ := hP
      have h1 := hsum1 a₀ ha₀ b hb e
      have ha0 : lhomBlockExp G V a₀ e = 0 := by
        by_contra hne
        exact he (mem_factorEdgeSet_iff.mpr ⟨a₀, ha₀, Nat.pos_of_ne_zero hne⟩)
      omega

private theorem factor_freeze_boundary_color {G : PatternGraph} {V : Nat} (hV : 0 < V)
    {P Q : Finset (Monomial (lhomNumVars G V))}
    (hQ : Q.Nonempty) (hsub : minkowskiSum P Q ⊆ (lhomFormalPoly G V).supp)
    {a₀ a : Monomial (lhomNumVars G V)} (ha₀ : a₀ ∈ P) (ha : a ∈ P)
    {b₀ b : Monomial (lhomNumVars G V)} (hb₀ : b₀ ∈ Q) (hb : b ∈ Q)
    {φ₀ φ : Fin G.numV → Fin V}
    (h0 : lhomMonomial G V φ₀ = a₀ + b₀) (h1 : lhomMonomial G V φ = a + b)
    {v : Fin G.numV} (hv : v ∈ patternBoundaryVerts G (factorEdgeSet G V P)) :
    φ v = φ₀ v := by
  have hm_mid := hsub (mem_minkowskiSum.mpr ⟨a, ha, b₀, hb₀, rfl⟩)
  simp only [lhomFormalPoly, Finset.mem_image, Finset.mem_univ, true_and] at hm_mid
  obtain ⟨φ_mid, hφ_mid⟩ := hm_mid
  have hpart := factorEdgeSet_pair_partition hV ⟨a₀, ha₀⟩ hQ hsub
  simp only [patternBoundaryVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rcases hv with ⟨⟨e₁, he₁, hinc1⟩, ⟨e₂, he₂, hinc2⟩⟩
  have hmid1 : φ (edgeU G e₁) = φ_mid (edgeU G e₁) ∧ φ (edgeV G e₁) = φ_mid (edgeV G e₁) := by
    have hb_z : lhomBlockExp G V b e₁ = 0 := by
      rw [hpart.2 b hb e₁, ite_eq_right (not_not.mpr he₁)]
    have hb0_z : lhomBlockExp G V b₀ e₁ = 0 := by
      rw [hpart.2 b₀ hb₀ e₁, ite_eq_right (not_not.mpr he₁)]
    have hexp_b : b.exp (lhomVarIdx G V e₁ (φ (edgeU G e₁)) (φ (edgeV G e₁))) = 0 :=
      Nat.eq_zero_of_le_zero (hb_z ▸ exp_le_lhomBlockExp b e₁ _ _)
    have hexp_b0 : b₀.exp (lhomVarIdx G V e₁ (φ (edgeU G e₁)) (φ (edgeV G e₁))) = 0 :=
      Nat.eq_zero_of_le_zero (hb0_z ▸ exp_le_lhomBlockExp b₀ e₁ _ _)
    have hL : (lhomMonomial G V φ).exp (lhomVarIdx G V e₁ (φ (edgeU G e₁)) (φ (edgeV G e₁))) =
        (lhomMonomial G V φ_mid).exp (lhomVarIdx G V e₁ (φ (edgeU G e₁)) (φ (edgeV G e₁))) := by
      rw [h1, hφ_mid, Monomial.add_exp, Monomial.add_exp, hexp_b, hexp_b0]
    rw [lhomMonomial_exp_varIdx G hV φ e₁, lhomMonomial_exp_varIdx G hV φ_mid e₁] at hL
    simp only [and_self, ↓reduceIte] at hL
    by_contra hne
    simp [hne] at hL
  have hmid2 : φ_mid (edgeU G e₂) = φ₀ (edgeU G e₂) ∧ φ_mid (edgeV G e₂) = φ₀ (edgeV G e₂) := by
    have ha_z : lhomBlockExp G V a e₂ = 0 := by rw [hpart.1 a ha e₂, ite_eq_right he₂]
    have ha0_z : lhomBlockExp G V a₀ e₂ = 0 := by rw [hpart.1 a₀ ha₀ e₂, ite_eq_right he₂]
    have hexp_a : a.exp (lhomVarIdx G V e₂ (φ₀ (edgeU G e₂)) (φ₀ (edgeV G e₂))) = 0 :=
      Nat.eq_zero_of_le_zero (ha_z ▸ exp_le_lhomBlockExp a e₂ _ _)
    have hexp_a0 : a₀.exp (lhomVarIdx G V e₂ (φ₀ (edgeU G e₂)) (φ₀ (edgeV G e₂))) = 0 :=
      Nat.eq_zero_of_le_zero (ha0_z ▸ exp_le_lhomBlockExp a₀ e₂ _ _)
    have hL : (lhomMonomial G V φ_mid).exp (lhomVarIdx G V e₂ (φ₀ (edgeU G e₂)) (φ₀ (edgeV G e₂))) =
        (lhomMonomial G V φ₀).exp (lhomVarIdx G V e₂ (φ₀ (edgeU G e₂)) (φ₀ (edgeV G e₂))) := by
      rw [hφ_mid, h0, Monomial.add_exp, Monomial.add_exp, hexp_a, hexp_a0]
    rw [lhomMonomial_exp_varIdx G hV φ_mid e₂, lhomMonomial_exp_varIdx G hV φ₀ e₂] at hL
    simp only [and_self, ↓reduceIte] at hL
    by_contra hne
    have hne' : ¬ (φ₀ (edgeU G e₂) = φ_mid (edgeU G e₂) ∧
        φ₀ (edgeV G e₂) = φ_mid (edgeV G e₂)) :=
      fun ⟨hU, hV'⟩ => hne ⟨hU.symm, hV'.symm⟩
    simp [hne'] at hL
  have hv1 : φ v = φ_mid v := by
    rcases hinc1 with hvU | hvV
    · have : edgeU G e₁ = v := Fin.ext hvU.symm
      rw [← this]; exact hmid1.1
    · have : edgeV G e₁ = v := Fin.ext hvV.symm
      rw [← this]; exact hmid1.2
  have hv2 : φ_mid v = φ₀ v := by
    rcases hinc2 with hvU | hvV
    · have : edgeU G e₂ = v := Fin.ext hvU.symm
      rw [← this]; exact hmid2.1
    · have : edgeV G e₂ = v := Fin.ext hvV.symm
      rw [← this]; exact hmid2.2
  exact hv1.trans hv2

private theorem fixedColor_card_le {V M : Nat} (B : Finset (Fin M)) (φ₀ : Fin M → Fin V) :
    Fintype.card {φ : Fin M → Fin V // ∀ v ∈ B, φ v = φ₀ v} ≤ V ^ (M - B.card) := by
  let R := Finset.univ \ B
  let equ : {φ : Fin M → Fin V // ∀ v ∈ B, φ v = φ₀ v} ≃ (R → Fin V) :=
    { toFun := fun ⟨φ, _⟩ v => φ v.1
      invFun := fun ψ =>
        ⟨fun v => if h : v ∈ B then φ₀ v else ψ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩⟩,
         fun v hv => by simp [hv]⟩
      left_inv := fun ⟨φ, hφ⟩ => Subtype.ext (funext fun v => by
        by_cases hv : v ∈ B <;> simp [hv, hφ])
      right_inv := fun ψ => funext fun ⟨v, hv⟩ => by
        have hnin : v ∉ B := (Finset.mem_sdiff.mp hv).2
        simp [hnin] }
  rw [Fintype.card_congr equ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hR : R.card = M - B.card := by
    dsimp [R]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ B), Finset.card_fin]
  rw [hR]

/-- **2-Factor Boundary Cardinality Bound (`lhom_twoFactor_card_le`):** if `P + Q ⊆ supp(LHom_{G, V})`
with `P, Q` nonempty, then `|P + Q| ≤ V ^ (|V(G)| - |∂E(P)|)`. -/
theorem lhom_twoFactor_card_le {G : PatternGraph} {V : Nat} (hV : 0 < V)
    {P Q : Finset (Monomial (lhomNumVars G V))} (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hsub : minkowskiSum P Q ⊆ (lhomFormalPoly G V).supp) :
    (minkowskiSum P Q).card ≤ V ^ (G.numV - (patternBoundaryVerts G (factorEdgeSet G V P)).card) := by
  classical
  obtain ⟨a₀, ha₀⟩ := hP
  obtain ⟨b₀, hb₀⟩ := hQ
  have h0_mem := hsub (mem_minkowskiSum.mpr ⟨a₀, ha₀, b₀, hb₀, rfl⟩)
  simp only [lhomFormalPoly, Finset.mem_image, Finset.mem_univ, true_and] at h0_mem
  obtain ⟨φ₀, hφ₀⟩ := h0_mem
  let B := patternBoundaryVerts G (factorEdgeSet G V P)
  let S := Finset.univ.filter (fun φ : Fin G.numV → Fin V => ∀ v ∈ B, φ v = φ₀ v)
  have hcov : minkowskiSum P Q ⊆ S.image (lhomMonomial G V) := by
    intro m hm
    rcases mem_minkowskiSum.mp hm with ⟨a, ha, b, hb, rfl⟩
    have hm_supp := hsub hm
    simp only [lhomFormalPoly, Finset.mem_image, Finset.mem_univ, true_and] at hm_supp
    obtain ⟨φ, hφ⟩ := hm_supp
    refine Finset.mem_image.mpr ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩, hφ⟩
    exact factor_freeze_boundary_color hV ⟨b₀, hb₀⟩ hsub ha₀ ha hb₀ hb hφ₀ hφ hv
  have hcard1 : (minkowskiSum P Q).card ≤ S.card :=
    Nat.le_trans (Finset.card_le_card hcov) Finset.card_image_le
  let injS : S → {φ : Fin G.numV → Fin V // ∀ v ∈ B, φ v = φ₀ v} :=
    fun ⟨φ, h⟩ => ⟨φ, (Finset.mem_filter.mp h).2⟩
  have hinj : Function.Injective injS := fun a b heq => by
    have hval : (injS a).1 = (injS b).1 := congrArg Subtype.val heq
    exact Subtype.ext hval
  have hcard2 : S.card ≤ Fintype.card {φ : Fin G.numV → Fin V // ∀ v ∈ B, φ v = φ₀ v} := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective injS hinj
  exact Nat.le_trans hcard1 (Nat.le_trans hcard2 (fixedColor_card_le B φ₀))

/-- Product-support Minkowski fold `P_0 + ... + P_{k-1}` over a list of factor supports. -/
def factorListSupp {N : Nat} : List (Finset (Monomial N)) → Finset (Monomial N)
  | [] => {0}
  | P :: Ps => minkowskiSum P (factorListSupp Ps)

private theorem factorListSupp_nonempty {N : Nat} :
    ∀ {Ps : List (Finset (Monomial N))}, (∀ P ∈ Ps, P.Nonempty) →
      (factorListSupp Ps).Nonempty
  | [], _ => ⟨0, Finset.mem_singleton_self 0⟩
  | P :: _, h =>
      minkowskiSum_nonempty_iff.mpr
        ⟨h P List.mem_cons_self, factorListSupp_nonempty fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)⟩

private theorem factorListSupp_eq_eraseIdx {N : Nat} :
    ∀ (Ps : List (Finset (Monomial N))) (i : Fin Ps.length),
      factorListSupp Ps = minkowskiSum (Ps[i]) (factorListSupp (Ps.eraseIdx i.val))
  | [], i => Fin.elim0 i
  | _ :: _, ⟨0, _⟩ => rfl
  | P :: Ps, ⟨k + 1, hk⟩ => by
      have hk_lt : k < Ps.length := Nat.lt_of_succ_lt_succ hk
      have ih := factorListSupp_eq_eraseIdx Ps ⟨k, hk_lt⟩
      dsimp only [Fin.getElem_fin] at ih ⊢
      dsimp only [factorListSupp, List.eraseIdx_cons_succ, List.getElem_cons_succ]
      rw [ih, ← minkowskiSum_assoc, minkowskiSum_comm P (Ps[k]'hk_lt), minkowskiSum_assoc]

private theorem factorListSupp_perm_comm {N : Nat} (A B : Finset (Monomial N))
    (Ps : List (Finset (Monomial N))) :
    factorListSupp (A :: B :: Ps) = factorListSupp (B :: A :: Ps) := by
  dsimp only [factorListSupp]
  rw [← minkowskiSum_assoc, minkowskiSum_comm A B, minkowskiSum_assoc]

private noncomputable def factorListRep {N : Nat} :
    ∀ (Ps : List (Finset (Monomial N))), (∀ P ∈ Ps, P.Nonempty) → Monomial N
  | [], _ => 0
  | P :: Ps, h => Classical.choose (h P List.mem_cons_self) +
      factorListRep Ps (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))

private theorem factorListRep_mem {N : Nat} :
    ∀ (Ps : List (Finset (Monomial N))) (h : ∀ P ∈ Ps, P.Nonempty),
      factorListRep Ps h ∈ factorListSupp Ps
  | [], _ => Finset.mem_singleton_self 0
  | P :: Ps, h => mem_minkowskiSum.mpr
      ⟨Classical.choose (h P List.mem_cons_self), Classical.choose_spec (h P List.mem_cons_self),
       factorListRep Ps _, factorListRep_mem Ps _, rfl⟩

private theorem factorListRep_split {N : Nat} :
    ∀ (Ps : List (Finset (Monomial N))) (h : ∀ P ∈ Ps, P.Nonempty) (i : Fin Ps.length),
      ∃ a ∈ Ps[i], ∃ b ∈ factorListSupp (Ps.eraseIdx i.val), factorListRep Ps h = a + b
  | [], _, i => Fin.elim0 i
  | P :: Ps, h, ⟨0, _⟩ =>
      ⟨Classical.choose (h P List.mem_cons_self), Classical.choose_spec (h P List.mem_cons_self),
       factorListRep Ps _, factorListRep_mem Ps _, rfl⟩
  | P :: Ps, h, ⟨k + 1, hk⟩ => by
      obtain ⟨a, ha, b, hb, heq⟩ :=
        factorListRep_split Ps (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))
          ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      refine ⟨a, ha, Classical.choose (h P List.mem_cons_self) + b, ?_, ?_⟩
      · exact mem_minkowskiSum.mpr
          ⟨Classical.choose (h P List.mem_cons_self), Classical.choose_spec (h P List.mem_cons_self),
           b, hb, rfl⟩
      · dsimp only [factorListRep]; rw [heq, add_left_comm]

private theorem factorListSupp_split_elem {N : Nat} :
    ∀ {Ps : List (Finset (Monomial N))} {m : Monomial N},
      m ∈ factorListSupp Ps → ∀ (i : Fin Ps.length),
        ∃ a ∈ Ps[i], ∃ b ∈ factorListSupp (Ps.eraseIdx i.val), m = a + b := by
  intro Ps m hm i
  rw [factorListSupp_eq_eraseIdx Ps i] at hm
  obtain ⟨a, ha, b, hb, heq⟩ := mem_minkowskiSum.mp hm
  exact ⟨a, ha, b, hb, heq.symm⟩

private theorem factorListSupp_two_elems_sum_mem {N : Nat} :
    ∀ (Ps : List (Finset (Monomial N))) (_h : ∀ P ∈ Ps, P.Nonempty)
      (i j : Fin Ps.length) (_hij : i ≠ j)
      (a b : Monomial N) (_ha : a ∈ Ps[i]) (_hb : b ∈ Ps[j]),
      ∃ rest : Monomial N, a + b + rest ∈ factorListSupp Ps
  | [], _, i, _, _, _, _, _, _ => Fin.elim0 i
  | _ :: _, _, ⟨0, _⟩, ⟨0, _⟩, hij, _, _, _, _ => absurd rfl hij
  | _ :: Ps, h, ⟨0, _⟩, ⟨k + 1, hk⟩, _, a, b, ha, hb => by
      have hk_lt : k < Ps.length := Nat.lt_of_succ_lt_succ hk
      have hex : ∃ m' ∈ factorListSupp Ps, ∃ r', m' = b + r' := by
        rw [factorListSupp_eq_eraseIdx Ps ⟨k, hk_lt⟩]
        have hne_er := factorListSupp_nonempty (Ps := Ps.eraseIdx k)
          (fun Q hQ => h Q (List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx hQ)))
        obtain ⟨r', hr'⟩ := hne_er
        exact ⟨b + r', mem_minkowskiSum.mpr ⟨b, hb, r', hr', rfl⟩, r', rfl⟩
      obtain ⟨m', hm', r', rfl⟩ := hex
      exact ⟨r', by
        have : a + b + r' = a + (b + r') := add_assoc a b r'
        rw [this]
        exact mem_minkowskiSum.mpr ⟨a, ha, b + r', hm', rfl⟩⟩
  | _ :: Ps, h, ⟨k + 1, hk⟩, ⟨0, _⟩, _, a, b, ha, hb => by
      have hk_lt : k < Ps.length := Nat.lt_of_succ_lt_succ hk
      have hex : ∃ m' ∈ factorListSupp Ps, ∃ r', m' = a + r' := by
        rw [factorListSupp_eq_eraseIdx Ps ⟨k, hk_lt⟩]
        have hne_er := factorListSupp_nonempty (Ps := Ps.eraseIdx k)
          (fun Q hQ => h Q (List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx hQ)))
        obtain ⟨r', hr'⟩ := hne_er
        exact ⟨a + r', mem_minkowskiSum.mpr ⟨a, ha, r', hr', rfl⟩, r', rfl⟩
      obtain ⟨m', hm', r', rfl⟩ := hex
      exact ⟨r', by
        have : a + b + r' = b + (a + r') := by rw [add_comm a b, add_assoc]
        rw [this]
        exact mem_minkowskiSum.mpr ⟨b, hb, a + r', hm', rfl⟩⟩
  | P :: Ps, h, ⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩, hij, a, b, ha, hb => by
      have hij' : (⟨i', Nat.lt_of_succ_lt_succ hi⟩ : Fin Ps.length) ≠
          ⟨j', Nat.lt_of_succ_lt_succ hj⟩ := fun he => by
        apply hij; exact Fin.ext (by have := congrArg Fin.val he; dsimp at this ⊢; omega)
      obtain ⟨r', hr'⟩ := factorListSupp_two_elems_sum_mem Ps
        (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))
        ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩ hij' a b ha hb
      let p₀ := Classical.choose (h P List.mem_cons_self)
      have hp₀ : p₀ ∈ P := Classical.choose_spec (h P List.mem_cons_self)
      refine ⟨p₀ + r', ?_⟩
      have : a + b + (p₀ + r') = p₀ + (a + b + r') := by ac_nf
      rw [this]
      exact mem_minkowskiSum.mpr ⟨p₀, hp₀, a + b + r', hr', rfl⟩

/-- Multi-part active vertex boundary `MultiPartBoundary Ps`: vertices incident to edges owned by
at least two distinct positions in the factor list `Ps`. -/
noncomputable def multiPartBoundary (G : PatternGraph) (V : Nat)
    (Ps : List (Finset (Monomial (lhomNumVars G V)))) : Finset (Fin G.numV) := by
  classical
  exact Finset.univ.filter fun v =>
    ∃ i : Fin Ps.length, ∃ j : Fin Ps.length, i ≠ j ∧
      (∃ e₁ ∈ factorEdgeSet G V (Ps[i]), v.val = (G.edges[e₁]).1 ∨ v.val = (G.edges[e₁]).2) ∧
      (∃ e₂ ∈ factorEdgeSet G V (Ps[j]), v.val = (G.edges[e₂]).1 ∨ v.val = (G.edges[e₂]).2)

private theorem factorEdgeSet_list_disjoint {G : PatternGraph} {V : Nat} (hV : 0 < V)
    {Ps : List (Finset (Monomial (lhomNumVars G V)))}
    (hne : ∀ P ∈ Ps, P.Nonempty)
    (hsub : factorListSupp Ps ⊆ (lhomFormalPoly G V).supp)
    {i j : Fin Ps.length} (hij : i ≠ j) {e : Fin G.edges.length}
    (hei : e ∈ factorEdgeSet G V (Ps[i])) :
    e ∉ factorEdgeSet G V (Ps[j]) := by
  intro hej
  obtain ⟨ai, hai, hai_pos⟩ := mem_factorEdgeSet_iff.mp hei
  obtain ⟨aj, haj, haj_pos⟩ := mem_factorEdgeSet_iff.mp hej
  obtain ⟨rest, hmem⟩ := factorListSupp_two_elems_sum_mem Ps hne i j hij ai aj hai haj
  have hm := hsub hmem
  simp only [lhomFormalPoly, Finset.mem_image, Finset.mem_univ, true_and] at hm
  obtain ⟨φ, hφ⟩ := hm
  have hblock := congrArg (fun m => lhomBlockExp G V m e) hφ.symm
  rw [lhomBlockExp_add, lhomBlockExp_add, lhomBlockExp_lhomMonomial hV φ e] at hblock
  omega

/-- **Multi-Factor Boundary Cardinality Bound (`lhom_kway_card_le`):** any product-list factor
support sitting inside `supp(LHom_{G, V})` has size at most `V ^ (|V(G)| - |MultiPartBoundary Ps|)`. -/
theorem lhom_kway_card_le {G : PatternGraph} {V : Nat} (hV : 0 < V)
    {Ps : List (Finset (Monomial (lhomNumVars G V)))}
    (hne : ∀ P ∈ Ps, P.Nonempty)
    (hsub : factorListSupp Ps ⊆ (lhomFormalPoly G V).supp) :
    (factorListSupp Ps).card ≤ V ^ (G.numV - (multiPartBoundary G V Ps).card) := by
  classical
  have hm₀_supp := hsub (factorListRep_mem Ps hne)
  simp only [lhomFormalPoly, Finset.mem_image, Finset.mem_univ, true_and] at hm₀_supp
  obtain ⟨φ₀, hφ₀⟩ := hm₀_supp
  let B := multiPartBoundary G V Ps
  let S := Finset.univ.filter (fun φ : Fin G.numV → Fin V => ∀ v ∈ B, φ v = φ₀ v)
  have hcov : factorListSupp Ps ⊆ S.image (lhomMonomial G V) := by
    intro m hm
    have hm_supp := hsub hm
    simp only [lhomFormalPoly, Finset.mem_image, Finset.mem_univ, true_and] at hm_supp
    obtain ⟨φ, hφ⟩ := hm_supp
    refine Finset.mem_image.mpr ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩, hφ⟩
    simp only [B, multiPartBoundary, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨i, j, hij, ⟨e₁, he₁, hinc1⟩, ⟨e₂, he₂, hinc2⟩⟩ := hv
    have he₂_nin : e₂ ∉ factorEdgeSet G V (Ps[i]) :=
      factorEdgeSet_list_disjoint hV hne hsub hij.symm he₂
    have hv_pb : v ∈ patternBoundaryVerts G (factorEdgeSet G V (Ps[i])) := by
      simp only [patternBoundaryVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨e₁, he₁, hinc1⟩, ⟨e₂, he₂_nin, hinc2⟩⟩
    obtain ⟨a₀, ha₀, b₀, hb₀, h0i⟩ := factorListRep_split Ps hne i
    obtain ⟨a, ha, b, hb, hi⟩ := factorListSupp_split_elem hm i
    have hQ_ne : (factorListSupp (Ps.eraseIdx i.val)).Nonempty :=
      factorListSupp_nonempty fun Q hQ => hne Q (List.mem_of_mem_eraseIdx hQ)
    have hsub_i : minkowskiSum (Ps[i]) (factorListSupp (Ps.eraseIdx i.val)) ⊆
        (lhomFormalPoly G V).supp := by
      rw [← factorListSupp_eq_eraseIdx Ps i]; exact hsub
    exact factor_freeze_boundary_color hV hQ_ne hsub_i ha₀ ha hb₀ hb
      (hφ₀.trans h0i) (hφ.trans hi) hv_pb
  have hcard1 : (factorListSupp Ps).card ≤ S.card :=
    Nat.le_trans (Finset.card_le_card hcov) Finset.card_image_le
  let injS : S → {φ : Fin G.numV → Fin V // ∀ v ∈ B, φ v = φ₀ v} :=
    fun ⟨φ, h⟩ => ⟨φ, (Finset.mem_filter.mp h).2⟩
  have hinj : Function.Injective injS := fun a b heq => by
    have hval : (injS a).1 = (injS b).1 := congrArg Subtype.val heq
    exact Subtype.ext hval
  have hcard2 : S.card ≤ Fintype.card {φ : Fin G.numV → Fin V // ∀ v ∈ B, φ v = φ₀ v} := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective injS hinj
  exact Nat.le_trans hcard1 (Nat.le_trans hcard2 (fixedColor_card_le B φ₀))

private theorem factorEdgeSet_head_eq_of_sub {G : PatternGraph} {V : Nat} (hV : 0 < V)
    {P₁ P₂ : Finset (Monomial (lhomNumVars G V))}
    {Ps : List (Finset (Monomial (lhomNumVars G V)))}
    (h1_ne : P₁.Nonempty) (h2_ne : P₂.Nonempty) (hne : ∀ Q ∈ Ps, Q.Nonempty)
    (h1 : factorListSupp (P₁ :: Ps) ⊆ (lhomFormalPoly G V).supp)
    (h2 : factorListSupp (P₂ :: Ps) ⊆ (lhomFormalPoly G V).supp) :
    factorEdgeSet G V P₁ = factorEdgeSet G V P₂ := by
  obtain ⟨b₀, hb₀⟩ := factorListSupp_nonempty hne
  have hp1 := factorEdgeSet_pair_partition hV h1_ne (factorListSupp_nonempty hne) h1
  have hp2 := factorEdgeSet_pair_partition hV h2_ne (factorListSupp_nonempty hne) h2
  ext e
  have hb1 := hp1.2 b₀ hb₀ e
  have hb2 := hp2.2 b₀ hb₀ e
  by_cases he1 : e ∈ factorEdgeSet G V P₁ <;> by_cases he2 : e ∈ factorEdgeSet G V P₂ <;>
    simp_all

private theorem multiPartBoundary_replace_head {G : PatternGraph} {V : Nat}
    {P₁ P₂ : Finset (Monomial (lhomNumVars G V))}
    {Ps : List (Finset (Monomial (lhomNumVars G V)))}
    (heq : factorEdgeSet G V P₁ = factorEdgeSet G V P₂) :
    multiPartBoundary G V (P₁ :: Ps) = multiPartBoundary G V (P₂ :: Ps) := by
  classical
  let L₁ := P₁ :: Ps
  let L₂ := P₂ :: Ps
  have hidx_eq : ∀ (k : Fin (Ps.length + 1)),
      factorEdgeSet G V (L₁[k.val]) = factorEdgeSet G V (L₂[k.val]) := by
    intro k
    refine Fin.cases (by exact heq) (fun _ => rfl) k
  ext v
  simp only [multiPartBoundary, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨i, j, hij, ⟨e₁, he₁, hv₁⟩, ⟨e₂, he₂, hv₂⟩⟩ <;> refine ⟨i, j, hij, ?_, ?_⟩
  · exact ⟨e₁, hidx_eq i ▸ he₁, hv₁⟩
  · exact ⟨e₂, hidx_eq j ▸ he₂, hv₂⟩
  · exact ⟨e₁, (hidx_eq i).symm ▸ he₁, hv₁⟩
  · exact ⟨e₂, (hidx_eq j).symm ▸ he₂, hv₂⟩

/-! ## Section 2: `mVF ⊊ mVBP` via Layered Path Homomorphisms -/

/-- Layered path homomorphism polynomial family `LHom_{P_{n+2}, n+2}`. -/
def lhomPathFamily : PolyFamily :=
  lhomPolyFamily (fun n => patternPath (n + 2)) (fun n => n + 2)

private theorem patternPath_edges_len (m : Nat) : (patternPath (m + 1)).edges.length = m := by
  simp [patternPath]

private theorem patternPath_edge_at (m : Nat) (e : Fin (patternPath (m + 1)).edges.length) :
    (patternPath (m + 1)).edges[e] = (e.val, e.val + 1) := by
  have he : e.val < m := by simpa [patternPath_edges_len] using e.isLt
  let es : List (Nat × Nat) := (List.range m).map fun i => (i, i + 1)
  change es[e.val]'(by simp [es, he]) = (e.val, e.val + 1)
  simp [es, List.getElem_map, List.getElem_range]

private theorem patternPath_noIsolated (n : Nat) : NoIsolatedVerts (patternPath (n + 2)) := by
  intro v
  by_cases hv : v.val < n + 1
  · let e : Fin (patternPath (n + 2)).edges.length := ⟨v.val, by simp [patternPath, hv]⟩
    refine ⟨e, Or.inl ?_⟩
    apply Fin.ext
    dsimp [edgeU]
    have hpa := patternPath_edge_at (n + 1) e
    change ((patternPath (n + 1 + 1)).edges[e]).1 = v.val
    rw [hpa]
  · have hv_eq : v.val = n + 1 := by
      have : v.val < n + 2 := v.isLt
      omega
    let e : Fin (patternPath (n + 2)).edges.length := ⟨n, by simp [patternPath]⟩
    refine ⟨e, Or.inr ?_⟩
    apply Fin.ext
    dsimp [edgeV]
    have hpa := patternPath_edge_at (n + 1) e
    change ((patternPath (n + 1 + 1)).edges[e]).2 = v.val
    rw [hpa]
    exact hv_eq.symm

/-- Equivalence converting list-mapped `List.finRange m` sums into finite `∑ i : Fin m` sums. -/
theorem sum_map_finRange {S : Type*} [AddCommMonoid S] :
    ∀ (m : Nat) (f : Fin m → S), ((List.finRange m).map f).sum = ∑ i : Fin m, f i
  | 0, _ => by simp
  | m + 1, f => by
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
      exact congrArg (f 0 + ·) (sum_map_finRange m fun i => f i.succ)

private theorem sum_map_flatMap {α β S : Type*} [AddCommMonoid S]
    (l : List α) (g : α → List β) (f : β → S) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private def pathVertIdx (W k : Nat) (c : Fin W) : Nat :=
  1 + k * W + c.val

private theorem pathVertIdx_inj {W k₁ k₂ : Nat} {c₁ c₂ : Fin W}
    (h : pathVertIdx W k₁ c₁ = pathVertIdx W k₂ c₂) : k₁ = k₂ ∧ c₁ = c₂ := by
  dsimp only [pathVertIdx] at h
  have h1 : k₁ * W + c₁.val = k₂ * W + c₂.val := by omega
  have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le _) c₁.isLt
  have hk : k₁ = k₂ := by
    have d1 : (k₁ * W + c₁.val) / W = k₁ := by
      rw [Nat.add_comm, Nat.mul_comm k₁, Nat.add_mul_div_left _ _ hW,
        Nat.div_eq_of_lt c₁.isLt, Nat.zero_add]
    have d2 : (k₂ * W + c₂.val) / W = k₂ := by
      rw [Nat.add_comm, Nat.mul_comm k₂, Nat.add_mul_div_left _ _ hW,
        Nat.div_eq_of_lt c₂.isLt, Nat.zero_add]
    rw [← d1, h1, d2]
  have hc : c₁.val = c₂.val := by rw [hk] at h1; exact Nat.add_left_cancel h1
  exact ⟨hk, Fin.ext hc⟩

/-- Constructive polynomial-size monotone ABP computing `lhomPathFamily n`. -/
def pathLhomABP (n : Nat) : MonoABP (lhomNumVars (patternPath (n + 2)) (n + 2)) :=
  let G := patternPath (n + 2)
  let W := n + 2
  let initEdges : List (MonoABPEdge (lhomNumVars G W)) :=
    (List.finRange W).map fun c => ⟨0, pathVertIdx W 0 c, .constNat 1⟩
  let stepEdges : List (MonoABPEdge (lhomNumVars G W)) :=
    (List.finRange (n + 1)).flatMap fun e =>
      (List.finRange W).flatMap fun a =>
        (List.finRange W).map fun b =>
          ⟨pathVertIdx W e.val a, pathVertIdx W (e.val + 1) b,
           .var (lhomVarIdx G W ⟨e.val, by rw [patternPath_edges_len]; exact e.isLt⟩ a b)⟩
  let endEdges : List (MonoABPEdge (lhomNumVars G W)) :=
    (List.finRange W).map fun c => ⟨pathVertIdx W (n + 1) c, 1 + (n + 2) * W, .constNat 1⟩
  { numVerts := 2 + (n + 2) * W
    hV := by omega
    edges := initEdges ++ stepEdges ++ endEdges
    wf := by
      intro ed hed
      rcases List.mem_append.mp hed with he1 | he3
      · rcases List.mem_append.mp he1 with heInit | heStep
        · obtain ⟨c, _, rfl⟩ := List.mem_map.mp heInit
          have hlt : pathVertIdx W 0 c < 2 + (n + 2) * W := by
            dsimp [pathVertIdx]; have := c.isLt; nlinarith
          exact ⟨by dsimp [pathVertIdx]; omega, hlt⟩
        · rw [List.mem_flatMap] at heStep
          obtain ⟨e, _, ha⟩ := heStep
          rw [List.mem_flatMap] at ha
          obtain ⟨a, _, hb⟩ := ha
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
          dsimp [pathVertIdx]
          have ha' := a.isLt; have hb' := b.isLt; have he' := e.isLt
          have h1 : e.val * W + a.val < (e.val + 1) * W := by nlinarith
          have h2 : (e.val + 1) * W + b.val < (e.val + 2) * W := by nlinarith
          have h3 : (e.val + 2) * W ≤ (n + 2) * W := Nat.mul_le_mul_right W (by omega)
          exact ⟨by omega, by omega⟩
      · obtain ⟨c, _, rfl⟩ := List.mem_map.mp he3
        dsimp [pathVertIdx]
        have hc := c.isLt
        have h1 : (n + 1) * W + c.val < (n + 2) * W := by nlinarith
        exact ⟨by omega, by omega⟩ }

private def pathPrefixSum (n : Nat) {S : Type*} [CommSemiring S]
    (x : Fin (lhomNumVars (patternPath (n + 2)) (n + 2)) → S) :
    Nat → Fin (n + 2) → S
  | 0, _ => 1
  | k + 1, c =>
      if hk : k < n + 1 then
        ∑ a : Fin (n + 2), pathPrefixSum n x k a *
          x (lhomVarIdx (patternPath (n + 2)) (n + 2)
            ⟨k, by rw [patternPath_edges_len]; exact hk⟩ a c)
      else 0

private theorem pathPrefixSum_eq_sum_colorings (n : Nat) {S : Type*} [CommSemiring S]
    (x : Fin (lhomNumVars (patternPath (n + 2)) (n + 2)) → S) :
    ∀ (k : Nat) (hk : k < n + 2) (c : Fin (n + 2)),
      pathPrefixSum n x k c =
        ∑ φ : Fin (k + 1) → Fin (n + 2),
          if φ ⟨k, Nat.lt_succ_self k⟩ = c then
            ∏ e : Fin k, x (lhomVarIdx (patternPath (n + 2)) (n + 2)
              ⟨e.val, by rw [patternPath_edges_len]; omega⟩
              (φ ⟨e.val, by omega⟩) (φ ⟨e.val + 1, by omega⟩))
          else 0
  | 0, _, c => by
      dsimp only [pathPrefixSum]
      let φc : Fin 1 → Fin (n + 2) := fun _ => c
      rw [Finset.sum_eq_single φc]
      · simp [φc]
      · intro φ _ hne
        have hneq : φ ⟨0, Nat.zero_lt_one⟩ ≠ c := by
          intro h0; apply hne; funext i; fin_cases i; exact h0
        change (if φ ⟨0, Nat.zero_lt_one⟩ = c then _ else 0) = 0
        rw [ite_eq_right hneq]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  | k + 1, hk, c => by
      have hk1 : k < n + 1 := by omega
      have hkx : k < n + 2 := by omega
      dsimp only [pathPrefixSum]
      rw [dite_eq_left hk1]
      let equ : ((Fin (k + 1) → Fin (n + 2)) × Fin (n + 2)) ≃ (Fin (k + 2) → Fin (n + 2)) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun ψ => (fun i => ψ i.castSucc, ψ (Fin.last (k + 1)))
          left_inv := fun ⟨f, y⟩ => by
            ext i
            · simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun ψ => by
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [Fin.snoc_last]
            · simp [Fin.snoc_castSucc] }
      rw [← Fintype.sum_equiv equ _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hdrop : ∀ f : Fin (k + 1) → Fin (n + 2),
          (∑ y : Fin (n + 2),
            if (Fin.snoc (α := fun _ => Fin (n + 2)) f y ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) = c then
              ∏ e : Fin (k + 1), x (lhomVarIdx (patternPath (n + 2)) (n + 2)
                ⟨e.val, by rw [patternPath_edges_len]; exact Nat.lt_of_lt_of_le e.isLt hk1⟩
                ((Fin.snoc (α := fun _ => Fin (n + 2)) f y)
                  ⟨e.val, Nat.lt_trans e.isLt (Nat.lt_succ_self (k + 1))⟩)
                ((Fin.snoc (α := fun _ => Fin (n + 2)) f y)
                  ⟨e.val + 1, Nat.succ_lt_succ e.isLt⟩))
            else 0) =
          (∏ e : Fin k, x (lhomVarIdx (patternPath (n + 2)) (n + 2)
            ⟨e.val, by rw [patternPath_edges_len]; have := e.isLt; omega⟩
            (f ⟨e.val, by have := e.isLt; omega⟩) (f ⟨e.val + 1, by have := e.isLt; omega⟩))) *
          x (lhomVarIdx (patternPath (n + 2)) (n + 2)
            ⟨k, by rw [patternPath_edges_len]; exact hk1⟩ (f ⟨k, Nat.lt_succ_self k⟩) c) := by
        intro f
        rw [Finset.sum_eq_single c]
        · have hsl : (Fin.snoc (α := fun _ => Fin (n + 2)) f c ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) = c := by
            simpa [Fin.last] using Fin.snoc_last (α := fun _ => Fin (n + 2)) c f
          rw [ite_eq_left hsl, Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun e _ => ?_
            simp only [Fin.val_castSucc]
            have hek : e.val < k := e.isLt
            have h0 : (Fin.snoc (α := fun _ => Fin (n + 2)) f c ⟨e.val, by omega⟩) =
                f ⟨e.val, by omega⟩ := by
              have := Fin.snoc_castSucc (α := fun _ => Fin (n + 2)) c f ⟨e.val, by omega⟩
              simpa using this
            have h1 : (Fin.snoc (α := fun _ => Fin (n + 2)) f c ⟨e.val + 1, by omega⟩) =
                f ⟨e.val + 1, by omega⟩ := by
              have := Fin.snoc_castSucc (α := fun _ => Fin (n + 2)) c f ⟨e.val + 1, by omega⟩
              simpa using this
            rw [h0, h1]
          · simp only [Fin.val_last]
            have h0 : (Fin.snoc (α := fun _ => Fin (n + 2)) f c ⟨k, by omega⟩) =
                f ⟨k, Nat.lt_succ_self k⟩ := by
              have := Fin.snoc_castSucc (α := fun _ => Fin (n + 2)) c f ⟨k, by omega⟩
              simpa using this
            have h1 : (Fin.snoc (α := fun _ => Fin (n + 2)) f c ⟨k + 1, by omega⟩) = c := by
              simpa [Fin.last] using Fin.snoc_last (α := fun _ => Fin (n + 2)) c f
            rw [h0, h1]
        · intro y _ hyc
          have hval : (Fin.snoc (α := fun _ => Fin (n + 2)) f y
              ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) = y := by
            simpa [Fin.last] using Fin.snoc_last (α := fun _ => Fin (n + 2)) y f
          have hne : (Fin.snoc (α := fun _ => Fin (n + 2)) f y
              ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) ≠ c := by
            rw [hval]; exact hyc
          rw [ite_eq_right hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hrhs_eq : (∑ f : Fin (k + 1) → Fin (n + 2), ∑ y : Fin (n + 2),
          if equ (f, y) ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = c then
            ∏ e : Fin (k + 1), x (lhomVarIdx (patternPath (n + 2)) (n + 2)
              ⟨e.val, by rw [patternPath_edges_len]; omega⟩
              (equ (f, y) ⟨e.val, by omega⟩) (equ (f, y) ⟨e.val + 1, by omega⟩))
          else 0) =
          ∑ f : Fin (k + 1) → Fin (n + 2),
            (∏ e : Fin k, x (lhomVarIdx (patternPath (n + 2)) (n + 2)
              ⟨e.val, by rw [patternPath_edges_len]; have := e.isLt; omega⟩
              (f ⟨e.val, by have := e.isLt; omega⟩) (f ⟨e.val + 1, by have := e.isLt; omega⟩))) *
            x (lhomVarIdx (patternPath (n + 2)) (n + 2)
              ⟨k, by rw [patternPath_edges_len]; exact hk1⟩ (f ⟨k, Nat.lt_succ_self k⟩) c) :=
        Finset.sum_congr rfl fun f _ => hdrop f
      rw [hrhs_eq]
      have hlhs : ∀ a : Fin (n + 2),
          pathPrefixSum n x k a *
            x (lhomVarIdx (patternPath (n + 2)) (n + 2)
              ⟨k, by rw [patternPath_edges_len]; exact hk1⟩ a c) =
          ∑ f : Fin (k + 1) → Fin (n + 2),
            if f ⟨k, Nat.lt_succ_self k⟩ = a then
              (∏ e : Fin k, x (lhomVarIdx (patternPath (n + 2)) (n + 2)
                ⟨e.val, by rw [patternPath_edges_len]; have := e.isLt; omega⟩
                (f ⟨e.val, by have := e.isLt; omega⟩) (f ⟨e.val + 1, by have := e.isLt; omega⟩))) *
              x (lhomVarIdx (patternPath (n + 2)) (n + 2)
                ⟨k, by rw [patternPath_edges_len]; exact hk1⟩ (f ⟨k, Nat.lt_succ_self k⟩) c)
            else 0 := by
        intro a
        rw [pathPrefixSum_eq_sum_colorings n x k hkx a, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs with hfa
        · rw [hfa]
        · rw [zero_mul]
      have hlhs_eq : (∑ a : Fin (n + 2), pathPrefixSum n x k a *
          x (lhomVarIdx (patternPath (n + 2)) (n + 2)
            ⟨k, by rw [patternPath_edges_len]; exact hk1⟩ a c)) =
          ∑ a : Fin (n + 2), ∑ f : Fin (k + 1) → Fin (n + 2),
            if f ⟨k, Nat.lt_succ_self k⟩ = a then
              (∏ e : Fin k, x (lhomVarIdx (patternPath (n + 2)) (n + 2)
                ⟨e.val, by rw [patternPath_edges_len]; have := e.isLt; omega⟩
                (f ⟨e.val, by have := e.isLt; omega⟩) (f ⟨e.val + 1, by have := e.isLt; omega⟩))) *
              x (lhomVarIdx (patternPath (n + 2)) (n + 2)
                ⟨k, by rw [patternPath_edges_len]; exact hk1⟩ (f ⟨k, Nat.lt_succ_self k⟩) c)
            else 0 := Finset.sum_congr rfl fun a _ => hlhs a
      rw [hlhs_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_eq_single (f ⟨k, Nat.lt_succ_self k⟩)]
      · simp
      · intro a _ hne; simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem pathLhomABP_edges_sum {S : Type*} [AddCommMonoid S] (n : Nat)
    (f : MonoABPEdge (lhomNumVars (patternPath (n + 2)) (n + 2)) → S) :
    ((pathLhomABP n).edges.map f).sum =
      (((List.finRange (n + 2)).map fun c' =>
        (⟨0, pathVertIdx (n + 2) 0 c', MonoABPLabel.constNat 1⟩ :
          MonoABPEdge (lhomNumVars (patternPath (n + 2)) (n + 2)))).map f).sum +
      (((List.finRange (n + 1)).flatMap fun e =>
        (List.finRange (n + 2)).flatMap fun a =>
          (List.finRange (n + 2)).map fun b =>
            (⟨pathVertIdx (n + 2) e.val a, pathVertIdx (n + 2) (e.val + 1) b,
             MonoABPLabel.var (lhomVarIdx (patternPath (n + 2)) (n + 2)
               ⟨e.val, by rw [patternPath_edges_len]; exact e.isLt⟩ a b)⟩ :
               MonoABPEdge (lhomNumVars (patternPath (n + 2)) (n + 2)))).map f).sum +
      (((List.finRange (n + 2)).map fun c' : Fin (n + 2) =>
        (⟨pathVertIdx (n + 2) (n + 1) c', 1 + (n + 2) * (n + 2),
          MonoABPLabel.constNat 1⟩ :
          MonoABPEdge (lhomNumVars (patternPath (n + 2)) (n + 2)))).map f).sum := by
  dsimp only [pathLhomABP]
  simp only [List.map_append, List.sum_append]

private theorem pathLhomABP_vert_eval (n : Nat) {S : Type*} [CommSemiring S]
    (x : Fin (lhomNumVars (patternPath (n + 2)) (n + 2)) → S) :
    ∀ (k : Nat), k < n + 2 → ∀ (c : Fin (n + 2)),
      monoABPEvalVert (pathLhomABP n).edges x (pathVertIdx (n + 2) k c) =
        pathPrefixSum n x k c
  | 0, _, c => by
      have hpos : 1 ≤ pathVertIdx (n + 2) 0 c := by dsimp [pathVertIdx]; omega
      have hsub1 : pathVertIdx (n + 2) 0 c - 1 + 1 = pathVertIdx (n + 2) 0 c := by omega
      rw [← hsub1, monoABPEvalVert, hsub1, pathLhomABP_edges_sum]
      have h2_zero : (((List.finRange (n + 1)).flatMap fun e =>
          (List.finRange (n + 2)).flatMap fun a =>
            (List.finRange (n + 2)).map fun b =>
              (⟨pathVertIdx (n + 2) e.val a, pathVertIdx (n + 2) (e.val + 1) b,
               MonoABPLabel.var (lhomVarIdx (patternPath (n + 2)) (n + 2)
                 ⟨e.val, by rw [patternPath_edges_len]; exact e.isLt⟩ a b)⟩ :
                 MonoABPEdge (lhomNumVars (patternPath (n + 2)) (n + 2)))).map fun ed =>
          if ed.v = pathVertIdx (n + 2) 0 c ∧ ed.u < pathVertIdx (n + 2) 0 c then
            monoABPEvalVert (pathLhomABP n).edges x ed.u * ed.label.eval x
          else 0).sum = 0 := by
        apply List.sum_eq_zero; intro s hs; obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp hs
        rw [List.mem_flatMap] at hed; obtain ⟨e, _, ha⟩ := hed
        rw [List.mem_flatMap] at ha; obtain ⟨a, _, hb⟩ := ha
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
        have hc := c.isLt
        have hne : pathVertIdx (n + 2) (e.val + 1) b ≠ pathVertIdx (n + 2) 0 c := by
          dsimp [pathVertIdx]; nlinarith
        simp [hne]
      have h3_zero : (((List.finRange (n + 2)).map fun c' : Fin (n + 2) =>
          (⟨pathVertIdx (n + 2) (n + 1) c', 1 + (n + 2) * (n + 2),
            MonoABPLabel.constNat 1⟩ :
            MonoABPEdge (lhomNumVars (patternPath (n + 2)) (n + 2)))).map fun ed =>
          if ed.v = pathVertIdx (n + 2) 0 c ∧ ed.u < pathVertIdx (n + 2) 0 c then
            monoABPEvalVert (pathLhomABP n).edges x ed.u * ed.label.eval x
          else 0).sum = 0 := by
        apply List.sum_eq_zero; intro s hs; obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp hs
        obtain ⟨c', _, rfl⟩ := List.mem_map.mp hed
        have hc := c.isLt
        have hne : 1 + (n + 2) * (n + 2) ≠ pathVertIdx (n + 2) 0 c := by
          dsimp [pathVertIdx]; nlinarith
        simp [hne]
      rw [h2_zero, h3_zero, add_zero, add_zero, List.map_map, sum_map_finRange]
      rw [Finset.sum_eq_single c]
      · dsimp [Function.comp_def, pathPrefixSum]
        rw [ite_eq_left ⟨rfl, hpos⟩, monoABPEvalVert]
        simp [MonoABPLabel.eval]
      · intro c' _ hne
        dsimp [Function.comp_def]
        have hneq : pathVertIdx (n + 2) 0 c' ≠ pathVertIdx (n + 2) 0 c := by
          intro h; apply hne; exact Fin.ext (by dsimp [pathVertIdx] at h; omega)
        simp [hneq]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  | k + 1, _, c => by
      have hpos : 1 ≤ pathVertIdx (n + 2) (k + 1) c := by dsimp [pathVertIdx]; omega
      have hsub1 : pathVertIdx (n + 2) (k + 1) c - 1 + 1 = pathVertIdx (n + 2) (k + 1) c := by omega
      rw [← hsub1, monoABPEvalVert, hsub1, pathLhomABP_edges_sum]
      have h1_zero : (((List.finRange (n + 2)).map fun c' =>
          (⟨0, pathVertIdx (n + 2) 0 c', MonoABPLabel.constNat 1⟩ :
            MonoABPEdge (lhomNumVars (patternPath (n + 2)) (n + 2)))).map fun ed =>
          if ed.v = pathVertIdx (n + 2) (k + 1) c ∧ ed.u < pathVertIdx (n + 2) (k + 1) c then
            monoABPEvalVert (pathLhomABP n).edges x ed.u * ed.label.eval x
          else 0).sum = 0 := by
        apply List.sum_eq_zero; intro s hs; obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp hs
        obtain ⟨c', _, rfl⟩ := List.mem_map.mp hed
        have hc' := c'.isLt
        have hne : pathVertIdx (n + 2) 0 c' ≠ pathVertIdx (n + 2) (k + 1) c := by
          dsimp [pathVertIdx]; nlinarith
        simp [hne]
      have h3_zero : (((List.finRange (n + 2)).map fun c' =>
          (⟨pathVertIdx (n + 2) (n + 1) c', 1 + (n + 2) * (n + 2),
            MonoABPLabel.constNat 1⟩ :
            MonoABPEdge (lhomNumVars (patternPath (n + 2)) (n + 2)))).map fun ed =>
          if ed.v = pathVertIdx (n + 2) (k + 1) c ∧ ed.u < pathVertIdx (n + 2) (k + 1) c then
            monoABPEvalVert (pathLhomABP n).edges x ed.u * ed.label.eval x
          else 0).sum = 0 := by
        apply List.sum_eq_zero; intro s hs; obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp hs
        obtain ⟨c', _, rfl⟩ := List.mem_map.mp hed
        have hc := c.isLt
        have hne : 1 + (n + 2) * (n + 2) ≠ pathVertIdx (n + 2) (k + 1) c := by
          dsimp [pathVertIdx]; nlinarith
        simp [hne]
      rw [h1_zero, zero_add, h3_zero, add_zero]
      rw [sum_map_flatMap, sum_map_finRange]
      have hk1 : k < n + 1 := by omega
      have hkx : k < n + 2 := by omega
      let ke : Fin (n + 1) := ⟨k, hk1⟩
      rw [Finset.sum_eq_single ke]
      · rw [sum_map_flatMap, sum_map_finRange]
        dsimp only [pathPrefixSum]
        rw [dite_eq_left hk1]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [List.map_map, sum_map_finRange, Finset.sum_eq_single c]
        · dsimp only [Function.comp_def, ke]
          have hu : pathVertIdx (n + 2) k a < pathVertIdx (n + 2) (k + 1) c := by
            dsimp [pathVertIdx]; have := a.isLt; nlinarith
          rw [ite_eq_left ⟨rfl, hu⟩, pathLhomABP_vert_eval n x k hkx a]
          rfl
        · intro b _ hbc
          dsimp only [Function.comp_def, ke]
          have hne : pathVertIdx (n + 2) (k + 1) b ≠ pathVertIdx (n + 2) (k + 1) c := by
            intro h; apply hbc; exact Fin.ext (by dsimp [pathVertIdx] at h; omega)
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro e _ hne
        rw [sum_map_flatMap]
        apply List.sum_eq_zero; intro s hs; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hs
        apply List.sum_eq_zero; intro s' hs'; obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp hs'
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hed
        have hnv : pathVertIdx (n + 2) (e.val + 1) b ≠ pathVertIdx (n + 2) (k + 1) c := by
          intro h
          have heq := (pathVertIdx_inj h).1
          exact hne (Fin.ext (by dsimp [ke]; omega))
        simp [hnv]
      · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem pathLhomABP_eval (n : Nat) {S : Type*} [CommSemiring S]
    (x : Fin (lhomNumVars (patternPath (n + 2)) (n + 2)) → S) :
    (pathLhomABP n).eval x = (lhomFormalPoly (patternPath (n + 2)) (n + 2)).eval x := by
  dsimp only [MonoABP.eval]
  have hsink : (pathLhomABP n).numVerts - 1 = 1 + (n + 2) * (n + 2) := by
    dsimp [pathLhomABP]; omega
  have hsub1 : (1 + (n + 2) * (n + 2) - 1) + 1 = 1 + (n + 2) * (n + 2) := by omega
  rw [hsink, ← hsub1, monoABPEvalVert, hsub1, pathLhomABP_edges_sum]
  have h1_zero : (((List.finRange (n + 2)).map fun c' =>
      (⟨0, pathVertIdx (n + 2) 0 c', MonoABPLabel.constNat 1⟩ :
        MonoABPEdge (lhomNumVars (patternPath (n + 2)) (n + 2)))).map fun ed =>
      if ed.v = 1 + (n + 2) * (n + 2) ∧ ed.u < 1 + (n + 2) * (n + 2) then
        monoABPEvalVert (pathLhomABP n).edges x ed.u * ed.label.eval x
      else 0).sum = 0 := by
    apply List.sum_eq_zero; intro s hs; obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp hs
    obtain ⟨c', _, rfl⟩ := List.mem_map.mp hed
    have hc' := c'.isLt
    have hne : pathVertIdx (n + 2) 0 c' ≠ 1 + (n + 2) * (n + 2) := by
      dsimp [pathVertIdx]; nlinarith
    simp [hne]
  have h2_zero : (((List.finRange (n + 1)).flatMap fun e =>
      (List.finRange (n + 2)).flatMap fun a =>
        (List.finRange (n + 2)).map fun b =>
          (⟨pathVertIdx (n + 2) e.val a, pathVertIdx (n + 2) (e.val + 1) b,
           MonoABPLabel.var (lhomVarIdx (patternPath (n + 2)) (n + 2)
             ⟨e.val, by rw [patternPath_edges_len]; exact e.isLt⟩ a b)⟩ :
             MonoABPEdge (lhomNumVars (patternPath (n + 2)) (n + 2)))).map fun ed =>
      if ed.v = 1 + (n + 2) * (n + 2) ∧ ed.u < 1 + (n + 2) * (n + 2) then
        monoABPEvalVert (pathLhomABP n).edges x ed.u * ed.label.eval x
      else 0).sum = 0 := by
    apply List.sum_eq_zero; intro s hs; obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp hs
    rw [List.mem_flatMap] at hed; obtain ⟨e, _, ha⟩ := hed
    rw [List.mem_flatMap] at ha; obtain ⟨a, _, hb⟩ := ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
    have hb' := b.isLt; have he' := e.isLt
    have hne : pathVertIdx (n + 2) (e.val + 1) b ≠ 1 + (n + 2) * (n + 2) := by
      dsimp [pathVertIdx]; nlinarith
    simp [hne]
  rw [h1_zero, h2_zero, zero_add, zero_add, List.map_map, sum_map_finRange]
  rw [lhomFormalPoly_eval (patternPath_noIsolated n) (by omega)]
  have hlhs : (∑ c : Fin (n + 2),
      ((fun ed : MonoABPEdge (lhomNumVars (patternPath (n + 2)) (n + 2)) =>
        if ed.v = 1 + (n + 2) * (n + 2) ∧ ed.u < 1 + (n + 2) * (n + 2) then
          monoABPEvalVert (pathLhomABP n).edges x ed.u * ed.label.eval x
        else 0)
        ⟨pathVertIdx (n + 2) (n + 1) c, 1 + (n + 2) * (n + 2), MonoABPLabel.constNat 1⟩)) =
      ∑ c : Fin (n + 2), pathPrefixSum n x (n + 1) c := by
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [Function.comp_def]
    have hlt : pathVertIdx (n + 2) (n + 1) c < 1 + (n + 2) * (n + 2) := by
      dsimp [pathVertIdx]; have := c.isLt; nlinarith
    rw [ite_eq_left ⟨rfl, hlt⟩, pathLhomABP_vert_eval n x (n + 1) (by omega) c]
    simp [MonoABPLabel.eval]
  dsimp only [Function.comp_def]
  rw [hlhs]
  simp_rw [pathPrefixSum_eq_sum_colorings n x (n + 1) (by omega)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.sum_eq_single (φ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)]
  · rw [ite_eq_left rfl]
    let equ : Fin (n + 1) ≃ Fin (patternPath (n + 2)).edges.length :=
      { toFun := fun e => ⟨e.val, by rw [patternPath_edges_len]; exact e.isLt⟩
        invFun := fun e => ⟨e.val, by rw [← patternPath_edges_len (n + 1)]; exact e.isLt⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Fintype.prod_equiv equ _ _ (fun _ => rfl)]
    refine Finset.prod_congr rfl fun e _ => ?_
    congr 2
    · refine congrArg φ (Fin.ext ?_)
      have hpa := patternPath_edge_at (n + 1) (equ e)
      change e.val = ((patternPath (n + 1 + 1)).edges[equ e]).1
      rw [hpa]; rfl
    · refine congrArg φ (Fin.ext ?_)
      have hpa := patternPath_edge_at (n + 1) (equ e)
      change e.val + 1 = ((patternPath (n + 1 + 1)).edges[equ e]).2
      rw [hpa]; rfl
  · intro c _ hne; simp [hne.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Upper Bound (`mVF ⊊ mVBP` Witness):** `lhomPathFamily ∈ mVBP`. -/
theorem lhomPathFamily_inMVBP : InMVBP lhomPathFamily := by
  refine ⟨⟨16, 3, fun n => ?_⟩, ⟨2, 1, fun n => ?_⟩, pathLhomABP, ⟨16, 3, fun n => ?_⟩,
    fun n x => ?_⟩
  · dsimp [lhomPathFamily, lhomPolyFamily, lhomNumVars]
    rw [patternPath_edges_len]
    have h1 : n + 1 ≤ n + 1 := le_rfl
    have h2 : n + 2 ≤ 2 * (n + 1) := by omega
    calc (n + 1) * ((n + 2) * (n + 2))
        ≤ (n + 1) * ((2 * (n + 1)) * (2 * (n + 1))) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h2)
      _ ≤ 16 * (n + 1) ^ 3 := by ring_nf; omega
  · calc lhomPathFamily.degree n ≤ (patternPath (n + 2)).edges.length :=
          lhomPolyFamily_degree_le _ _ n
      _ = n + 1 := patternPath_edges_len (n + 1)
      _ ≤ 2 * (n + 1) ^ 1 := by rw [pow_one]; omega
  · change (pathLhomABP n).size ≤ 16 * (n + 1) ^ 3
    dsimp [MonoABP.size, pathLhomABP]
    simp only [List.length_append, List.length_map, List.length_finRange, List.length_flatMap]
    have hstep : (List.map (fun _e : Fin (n + 1) =>
        (List.map (fun _a : Fin (n + 2) => n + 2)
          (List.finRange (n + 2))).sum) (List.finRange (n + 1))).sum =
        (n + 1) * ((n + 2) * (n + 2)) := by
      simp [List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [hstep]
    have h2 : (n + 2) * (n + 2) ≤ 4 * ((n + 1) * (n + 1)) := by nlinarith
    have hmul : (n + 1) * ((n + 2) * (n + 2)) ≤ (n + 1) * (4 * ((n + 1) * (n + 1))) :=
      Nat.mul_le_mul_left _ h2
    have hcubic : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow 3 (n + 1) (Nat.succ_pos n)
    have hlin : n + 2 ≤ 2 * (n + 1) ^ 3 := by
      calc n + 2 ≤ 2 * (n + 1) := by omega
        _ = 2 * ((n + 1) * 1) := by ring
        _ ≤ 2 * ((n + 1) * ((n + 1) * (n + 1))) := by nlinarith
        _ = 2 * (n + 1) ^ 3 := by ring
    nlinarith [pow_succ (n + 1) 2, pow_succ (n + 1) 1]
  · change (pathLhomABP n).eval x = (lhomPolyFamily _ _).eval n x
    rw [lhomPolyFamily_eval _ _ n x, pathLhomABP_eval n x]

private def switchPositions (P : Nat → Bool) (lo L : Nat) : Finset Nat :=
  (Finset.range (L - 1)).filter fun j => decide (P (lo + j) ≠ P (lo + j + 1))

private theorem path_partition_longest_run (P : Nat → Bool) :
    ∀ (L lo : Nat), 1 ≤ L →
      ∃ lo' L' b, 1 ≤ L' ∧ lo ≤ lo' ∧ lo' + L' ≤ lo + L ∧
        L ≤ ((switchPositions P lo L).card + 1) * L' ∧
        (∀ j, lo' ≤ j → j < lo' + L' → P j = b)
  | L', lo, hL => by
      let sw := switchPositions P lo L'
      by_cases hne : sw.Nonempty
      · have hmin_mem : sw.min' hne ∈ sw := Finset.min'_mem sw hne
        let j0 := sw.min' hne
        have hj0_lt : j0 < L' - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hmin_mem).1
        have hfirst_eq : ∀ j, lo ≤ j → j < lo + (j0 + 1) → P j = P lo := by
          intro j hj1 hj2
          suffices ∀ d, d ≤ j0 → P (lo + d) = P lo by
            have h := this (j - lo) (by omega)
            rwa [show lo + (j - lo) = j from by omega] at h
          intro d hd
          induction d with
          | zero => rfl
          | succ d ihd =>
              have hd_nin : d ∉ sw := fun hm =>
                Nat.not_lt.mpr (Finset.min'_le sw d hm) (by omega : d < j0)
              have hd_rng : d ∈ Finset.range (L' - 1) := Finset.mem_range.mpr (by omega)
              have hsame : P (lo + d) = P (lo + d + 1) := by
                by_contra hneq
                exact hd_nin (Finset.mem_filter.mpr ⟨hd_rng, decide_eq_true hneq⟩)
              exact hsame.symm.trans (ihd (by omega))
        let lo2 := lo + (j0 + 1)
        let L2 := L' - (j0 + 1)
        have hL2_lt : L2 < L' := by omega
        have hL2_pos : 1 ≤ L2 := by omega
        obtain ⟨lo2', L2', b2, h2p, h2lo, h2hi, h2mul, h2all⟩ :=
          path_partition_longest_run P L2 lo2 hL2_pos
        have hsw_map : ((switchPositions P lo2 L2).image (· + (j0 + 1))) ⊆ sw.erase j0 := by
          intro s hs
          rw [Finset.mem_image] at hs
          obtain ⟨t, ht, rfl⟩ := hs
          rw [switchPositions, Finset.mem_filter, Finset.mem_range] at ht
          refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
          have heq1 : lo + (t + (j0 + 1)) = lo2 + t := by dsimp [lo2]; omega
          have heq2 : lo + (t + (j0 + 1)) + 1 = lo2 + t + 1 := by dsimp [lo2]; omega
          have h1 : P (lo + (t + (j0 + 1))) = P (lo2 + t) := congrArg P heq1
          have h2 : P (lo + (t + (j0 + 1)) + 1) = P (lo2 + t + 1) := congrArg P heq2
          rw [h1, h2]
          exact ht.2
        have hcard_le : (switchPositions P lo2 L2).card + 1 ≤ sw.card := by
          have hinj : (switchPositions P lo2 L2).card =
              ((switchPositions P lo2 L2).image (· + (j0 + 1))).card :=
            (Finset.card_image_of_injective _ (fun _ _ h => by omega)).symm
          have hle_er := Finset.card_le_card hsw_map
          rw [Finset.card_erase_of_mem hmin_mem] at hle_er
          have hpos_sw : 1 ≤ sw.card := Finset.card_pos.mpr ⟨j0, hmin_mem⟩
          omega
        by_cases hcmp : j0 + 1 ≤ L2'
        · refine ⟨lo2', L2', b2, h2p, by omega, by omega, ?_, h2all⟩
          calc L' = (j0 + 1) + L2 := by omega
            _ ≤ L2' + ((switchPositions P lo2 L2).card + 1) * L2' := Nat.add_le_add hcmp h2mul
            _ = ((switchPositions P lo2 L2).card + 1 + 1) * L2' := by ring
            _ ≤ (sw.card + 1) * L2' := Nat.mul_le_mul_right L2' (by omega)
        · refine ⟨lo, j0 + 1, P lo, Nat.succ_pos _, le_rfl, by omega, ?_, hfirst_eq⟩
          have hL2'_le : L2' ≤ j0 + 1 := by omega
          calc L' = (j0 + 1) + L2 := by omega
            _ ≤ (j0 + 1) + ((switchPositions P lo2 L2).card + 1) * L2' :=
                  Nat.add_le_add_left h2mul _
            _ ≤ (j0 + 1) + ((switchPositions P lo2 L2).card + 1) * (j0 + 1) :=
                  Nat.add_le_add_left (Nat.mul_le_mul_left _ hL2'_le) _
            _ = ((switchPositions P lo2 L2).card + 1 + 1) * (j0 + 1) := by ring
            _ ≤ (sw.card + 1) * (j0 + 1) := Nat.mul_le_mul_right _ (by omega)
      · have hemp : switchPositions P lo L' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        refine ⟨lo, L', P lo, hL, le_rfl, le_rfl, ?_, fun j hj1 hj2 => ?_⟩
        · rw [hemp, Finset.card_empty, Nat.zero_add, Nat.one_mul]
        · suffices ∀ d, d < L' → P (lo + d) = P lo by
            have h := this (j - lo) (by omega)
            rwa [show lo + (j - lo) = j from by omega] at h
          intro d hd
          induction d with
          | zero => rfl
          | succ d ihd =>
              have hd_nin : d ∉ sw := by
                dsimp [sw]; rw [hemp]; exact Finset.notMem_empty d
              have hd_rng : d ∈ Finset.range (L' - 1) := Finset.mem_range.mpr (by omega)
              have hsame : P (lo + d) = P (lo + d + 1) := by
                by_contra hneq
                exact hd_nin (Finset.mem_filter.mpr ⟨hd_rng, decide_eq_true hneq⟩)
              exact hsame.symm.trans (ihd (by omega))
termination_by L' _ _ => L'
decreasing_by omega

/-- Every positive `m ≤ 2 ^ k` satisfies `Nat.log2 m ≤ k`. -/
theorem log2_le_of_le_two_pow {m k : Nat} (hm : 1 ≤ m) (hle : m ≤ 2 ^ k) :
    Nat.log2 m ≤ k := by
  have two_pow_log2 : ∀ t : Nat, 1 ≤ t → 2 ^ Nat.log2 t ≤ t := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t iht =>
        intro ht
        by_cases h2 : 2 ≤ t
        · rw [Nat.log2_def, ite_eq_left h2]
          have ih := iht (t / 2) (by omega) (by omega)
          rw [Nat.pow_succ]; omega
        · have ht1 : t = 1 := by omega
          subst ht1; decide
  by_contra hgt
  have hlt : k < Nat.log2 m := by omega
  have h1 : 2 ^ k < 2 ^ Nat.log2 m := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
  have h2 := two_pow_log2 m hm
  omega

private abbrev listAt {α : Type*} (l : List α) (i : Fin l.length) : α :=
  l[i]

private theorem multiPartBoundary_comm2 (G : PatternGraph) (V : Nat)
    (A B : Finset (Monomial (lhomNumVars G V)))
    (Ps : List (Finset (Monomial (lhomNumVars G V)))) :
    multiPartBoundary G V (A :: B :: Ps) = multiPartBoundary G V (B :: A :: Ps) := by
  classical
  ext v
  simp only [multiPartBoundary, Finset.mem_filter, Finset.mem_univ, true_and]
  let swapIdx : Fin (Ps.length + 2) → Fin (Ps.length + 2) := fun ⟨k, hk⟩ =>
    match k with
    | 0 => ⟨1, by omega⟩
    | 1 => ⟨0, by omega⟩
    | k + 2 => ⟨k + 2, hk⟩
  have hswap_inj : ∀ i j, swapIdx i = swapIdx j → i = j := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ h
    have hv := congrArg Fin.val h
    rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
      dsimp only [swapIdx] at hv <;> apply Fin.ext <;> omega
  have hswap_get : ∀ i : Fin (Ps.length + 2),
      listAt (A :: B :: Ps) i = listAt (B :: A :: Ps) (swapIdx i) := by
    intro ⟨a, ha⟩
    rcases a with _ | _ | a <;> rfl
  have hswap_get2 : ∀ i : Fin (Ps.length + 2),
      listAt (B :: A :: Ps) i = listAt (A :: B :: Ps) (swapIdx i) := by
    intro ⟨a, ha⟩
    rcases a with _ | _ | a <;> rfl
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    refine ⟨swapIdx i, swapIdx j, fun h => hij (hswap_inj i j h), ?_, ?_⟩
    · change ∃ e₁ ∈ factorEdgeSet G V (listAt (B :: A :: Ps) (swapIdx i)), _; rw [← hswap_get i]; exact hi
    · change ∃ e₂ ∈ factorEdgeSet G V (listAt (B :: A :: Ps) (swapIdx j)), _; rw [← hswap_get j]; exact hj
  · rintro ⟨i, j, hij, hi, hj⟩
    refine ⟨swapIdx i, swapIdx j, fun h => hij (hswap_inj i j h), ?_, ?_⟩
    · change ∃ e₁ ∈ factorEdgeSet G V (listAt (A :: B :: Ps) (swapIdx i)), _; rw [← hswap_get2 i]; exact hi
    · change ∃ e₂ ∈ factorEdgeSet G V (listAt (A :: B :: Ps) (swapIdx j)), _; rw [← hswap_get2 j]; exact hj

private theorem pathFormula_interval_bound (n : Nat) :
    ∀ (ψ : MonoAlgFormula (lhomNumVars (patternPath (n + 2)) (n + 2)))
      (Ps : List (Finset (Monomial (lhomNumVars (patternPath (n + 2)) (n + 2)))))
      (lo L : Nat),
      ψ.formalPoly.supp.Nonempty →
      (∀ P ∈ Ps, P.Nonempty) →
      factorListSupp (ψ.formalPoly.supp :: Ps) ⊆
        (lhomFormalPoly (patternPath (n + 2)) (n + 2)).supp →
      1 ≤ L → ∀ hloL : lo + L ≤ n + 1,
      (∀ (j : Nat) (hj : j < L),
        (⟨lo + j, by
          rw [patternPath_edges_len]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj lo) hloL⟩ :
          Fin (patternPath (n + 2)).edges.length) ∈
          factorEdgeSet (patternPath (n + 2)) (n + 2) ψ.formalPoly.supp) →
      n + 1 ≤ L * 2 ^ (multiPartBoundary (patternPath (n + 2)) (n + 2)
        (ψ.formalPoly.supp :: Ps)).card →
      (factorListSupp (ψ.formalPoly.supp :: Ps)).card ≤
        ψ.size * (n + 2) ^ ((patternPath (n + 2)).numV - Nat.log2 (n + 1))
  | .constNat c, _, _, L, _, _, _, hL, _, hedg, _ => by
      exfalso
      have he0 := hedg 0 hL
      obtain ⟨a, ha, ha_pos⟩ := mem_factorEdgeSet_iff.mp he0
      dsimp only [MonoAlgFormula.formalPoly, MonoFormalPoly.constPoly] at ha
      split_ifs at ha with hc
      · exact Finset.notMem_empty a ha
      · rw [Finset.mem_singleton] at ha
        subst ha
        rw [lhomBlockExp_zero] at ha_pos
        exact Nat.lt_irrefl 0 ha_pos
  | .var idx, Ps, lo, L, hne_ψ, hne_Ps, hsub, hL, hloL, hedg, hbound => by
      let G := patternPath (n + 2)
      let V := n + 2
      have hV : 0 < V := by omega
      have hL1 : L = 1 := by
        by_contra hne1
        have h2 : 2 ≤ L := by omega
        obtain ⟨a0, ha0, ha0_pos⟩ := mem_factorEdgeSet_iff.mp (hedg 0 (by omega))
        obtain ⟨a1, ha1, ha1_pos⟩ := mem_factorEdgeSet_iff.mp (hedg 1 (by omega))
        dsimp only [MonoAlgFormula.formalPoly, MonoFormalPoly.varPoly] at ha0 ha1
        rw [Finset.mem_singleton] at ha0 ha1
        subst ha0; subst ha1
        rw [← lhomVarIdx_eta G V hV idx] at ha0_pos ha1_pos
        rw [lhomBlockExp_single] at ha0_pos ha1_pos
        split_ifs at ha0_pos with h0
        · split_ifs at ha1_pos with h1
          · have : (⟨lo + 0, by rw [patternPath_edges_len]; omega⟩ : Fin G.edges.length) =
                ⟨lo + 1, by rw [patternPath_edges_len]; omega⟩ := h0.trans h1.symm
            have hv := congrArg Fin.val this
            dsimp at hv; omega
          · exact Nat.lt_irrefl 0 ha1_pos
        · exact Nat.lt_irrefl 0 ha0_pos
      rw [hL1, Nat.one_mul] at hbound
      have hlog_le : Nat.log2 (n + 1) ≤
          (multiPartBoundary G V ((MonoAlgFormula.var idx).formalPoly.supp :: Ps)).card :=
        log2_le_of_le_two_pow (Nat.succ_pos n) hbound
      have hne_all : ∀ P ∈ ((MonoAlgFormula.var idx).formalPoly.supp :: Ps), P.Nonempty := by
        intro P hP
        rcases List.mem_cons.mp hP with rfl | hP'
        · exact hne_ψ
        · exact hne_Ps P hP'
      have hk := lhom_kway_card_le hV hne_all hsub
      have hexp_le : G.numV - (multiPartBoundary G V
          ((MonoAlgFormula.var idx).formalPoly.supp :: Ps)).card ≤
          G.numV - Nat.log2 (n + 1) := by omega
      have hpow : V ^ (G.numV - (multiPartBoundary G V
            ((MonoAlgFormula.var idx).formalPoly.supp :: Ps)).card) ≤
          V ^ (G.numV - Nat.log2 (n + 1)) :=
        Nat.pow_le_pow_right hV hexp_le
      change (factorListSupp ((MonoAlgFormula.var idx).formalPoly.supp :: Ps)).card ≤
        1 * V ^ (G.numV - Nat.log2 (n + 1))
      rw [Nat.one_mul]
      exact Nat.le_trans hk hpow
  | .add a b, Ps, lo, L, _, hne_Ps, hsub, hL, hloL, hedg, hbound => by
      let G := patternPath (n + 2)
      let V := n + 2
      have hV : 0 < V := by omega
      have hunion : factorListSupp ((a.add b).formalPoly.supp :: Ps) =
          factorListSupp (a.formalPoly.supp :: Ps) ∪
          factorListSupp (b.formalPoly.supp :: Ps) := by
        dsimp only [factorListSupp, MonoAlgFormula.formalPoly, MonoFormalPoly.addPoly]
        exact minkowskiSum_union_left _ _ _
      rw [hunion]
      have hcard_u := Finset.card_union_le
        (factorListSupp (a.formalPoly.supp :: Ps)) (factorListSupp (b.formalPoly.supp :: Ps))
      have h_ab_ne : (a.add b).formalPoly.supp.Nonempty := by
        by_contra he
        have hemp := Finset.not_nonempty_iff_eq_empty.mp he
        have h0 := hedg 0 hL
        rw [mem_factorEdgeSet_iff] at h0
        obtain ⟨z, hz, _⟩ := h0
        rw [hemp] at hz; exact Finset.notMem_empty z hz
      have hA_bound : (factorListSupp (a.formalPoly.supp :: Ps)).card ≤
          a.size * V ^ (G.numV - Nat.log2 (n + 1)) := by
        by_cases ha_ne : a.formalPoly.supp.Nonempty
        · have hsub_a : factorListSupp (a.formalPoly.supp :: Ps) ⊆ (lhomFormalPoly G V).supp := by
            intro m hm; apply hsub; rw [hunion]; exact Finset.mem_union_left _ hm
          have he_eq := factorEdgeSet_head_eq_of_sub hV ha_ne h_ab_ne hne_Ps hsub_a hsub
          have hbd_eq := multiPartBoundary_replace_head (Ps := Ps) he_eq
          exact pathFormula_interval_bound n a Ps lo L ha_ne hne_Ps hsub_a hL hloL
            (fun j hj => he_eq.symm ▸ hedg j hj) (hbd_eq ▸ hbound)
        · have hemp : a.formalPoly.supp = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha_ne
          simp [factorListSupp, hemp]
      have hB_bound : (factorListSupp (b.formalPoly.supp :: Ps)).card ≤
          b.size * V ^ (G.numV - Nat.log2 (n + 1)) := by
        by_cases hb_ne : b.formalPoly.supp.Nonempty
        · have hsub_b : factorListSupp (b.formalPoly.supp :: Ps) ⊆ (lhomFormalPoly G V).supp := by
            intro m hm; apply hsub; rw [hunion]; exact Finset.mem_union_right _ hm
          have he_eq := factorEdgeSet_head_eq_of_sub hV hb_ne h_ab_ne hne_Ps hsub_b hsub
          have hbd_eq := multiPartBoundary_replace_head (Ps := Ps) he_eq
          exact pathFormula_interval_bound n b Ps lo L hb_ne hne_Ps hsub_b hL hloL
            (fun j hj => he_eq.symm ▸ hedg j hj) (hbd_eq ▸ hbound)
        · have hemp : b.formalPoly.supp = ∅ := Finset.not_nonempty_iff_eq_empty.mp hb_ne
          simp [factorListSupp, hemp]
      dsimp only [MonoAlgFormula.size]
      calc (factorListSupp (a.formalPoly.supp :: Ps) ∪
              factorListSupp (b.formalPoly.supp :: Ps)).card
          ≤ (factorListSupp (a.formalPoly.supp :: Ps)).card +
              (factorListSupp (b.formalPoly.supp :: Ps)).card := hcard_u
        _ ≤ a.size * V ^ (G.numV - Nat.log2 (n + 1)) +
              b.size * V ^ (G.numV - Nat.log2 (n + 1)) := Nat.add_le_add hA_bound hB_bound
        _ = (a.size + b.size) * V ^ (G.numV - Nat.log2 (n + 1)) := by ring
        _ ≤ (1 + a.size + b.size) * V ^ (G.numV - Nat.log2 (n + 1)) :=
              Nat.mul_le_mul_right _ (by omega)
  | .mul a b, Ps, lo, L, hne_ψ, hne_Ps, hsub, hL, hloL, hedg, hbound => by
      classical
      let G := patternPath (n + 2)
      let V := n + 2
      have hV : 0 < V := by omega
      have hne_ab : a.formalPoly.supp.Nonempty ∧ b.formalPoly.supp.Nonempty := by
        rw [← minkowskiSum_nonempty_iff]; exact hne_ψ
      obtain ⟨ha_ne, hb_ne⟩ := hne_ab
      have hsupp_eq : (a.mul b).formalPoly.supp =
          minkowskiSum a.formalPoly.supp b.formalPoly.supp := rfl
      have hlist_eq : factorListSupp ((a.mul b).formalPoly.supp :: Ps) =
          factorListSupp (a.formalPoly.supp :: b.formalPoly.supp :: Ps) := by
        dsimp only [factorListSupp]; rw [hsupp_eq, minkowskiSum_assoc]
      have hsub_ab : factorListSupp (a.formalPoly.supp :: b.formalPoly.supp :: Ps) ⊆
          (lhomFormalPoly G V).supp := hlist_eq ▸ hsub
      have hsub_ba : factorListSupp (b.formalPoly.supp :: a.formalPoly.supp :: Ps) ⊆
          (lhomFormalPoly G V).supp := by
        rw [factorListSupp_perm_comm]; exact hsub_ab
      have hEa_part : ∀ e : Fin G.edges.length,
          e ∈ factorEdgeSet G V (a.mul b).formalPoly.supp →
          e ∈ factorEdgeSet G V a.formalPoly.supp ∨ e ∈ factorEdgeSet G V b.formalPoly.supp := by
        intro e he
        obtain ⟨m, hm, hm_pos⟩ := mem_factorEdgeSet_iff.mp he
        rw [hsupp_eq, mem_minkowskiSum] at hm
        obtain ⟨ma, hma, mb, hmb, rfl⟩ := hm
        rw [lhomBlockExp_add] at hm_pos
        by_cases hpa : 0 < lhomBlockExp G V ma e
        · exact Or.inl (mem_factorEdgeSet_iff.mpr ⟨ma, hma, hpa⟩)
        · exact Or.inr (mem_factorEdgeSet_iff.mpr ⟨mb, hmb, by omega⟩)
      let P_pred : Nat → Bool := fun k =>
        if hk : k < n + 1 then
          decide ((⟨k, by rw [patternPath_edges_len]; exact hk⟩ : Fin G.edges.length) ∈
            factorEdgeSet G V a.formalPoly.supp)
        else false
      obtain ⟨lo', L', bSide, hL', hlo_le, hlo_hi, hmul_le, hrun⟩ :=
        path_partition_longest_run P_pred L lo hL
      let sw := switchPositions P_pred lo L
      let newVerts : Finset (Fin G.numV) :=
        Finset.univ.filter fun v => ∃ j ∈ sw, v.val = lo + j + 1
      have hnew_sub : newVerts ⊆ multiPartBoundary G V (a.formalPoly.supp :: b.formalPoly.supp :: Ps) := by
        intro v hv
        rw [Finset.mem_filter] at hv
        obtain ⟨_, j, hj, hv_eq⟩ := hv
        dsimp only [sw, switchPositions] at hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        have hlt1 : lo + j < n + 1 := by omega
        have hlt2 : lo + j + 1 < n + 1 := by omega
        let e1 : Fin G.edges.length := ⟨lo + j, by rw [patternPath_edges_len]; exact hlt1⟩
        let e2 : Fin G.edges.length := ⟨lo + j + 1, by rw [patternPath_edges_len]; exact hlt2⟩
        have h1_in_ab := hedg j (by omega)
        have h2_in_ab := hedg (j + 1) (by omega)
        have he1_V : v.val = (G.edges[e1]).2 := by
          rw [patternPath_edge_at (n + 1) e1, hv_eq]
        have he2_U : v.val = (G.edges[e2]).1 := by
          rw [patternPath_edge_at (n + 1) e2, hv_eq]
        have hne_p : P_pred (lo + j) ≠ P_pred (lo + j + 1) := by simpa using hj.2
        rw [multiPartBoundary, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_cases hpa1 : e1 ∈ factorEdgeSet G V a.formalPoly.supp
        · have hp1_t : P_pred (lo + j) = true := by
            dsimp [P_pred]; rw [dite_eq_left hlt1, decide_eq_true_eq]; exact hpa1
          have hpa2 : e2 ∉ factorEdgeSet G V a.formalPoly.supp := by
            intro h2a
            have hp2_t : P_pred (lo + j + 1) = true := by
              dsimp [P_pred]; rw [dite_eq_left hlt2, decide_eq_true_eq]; exact h2a
            exact hne_p (hp1_t.trans hp2_t.symm)
          have hpb2 : e2 ∈ factorEdgeSet G V b.formalPoly.supp := by
            have h2' : e2 ∈ factorEdgeSet G V (a.mul b).formalPoly.supp := by
              convert h2_in_ab using 1
            rcases hEa_part e2 h2' with h | h
            · exact absurd h hpa2
            · exact h
          exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩, by simp, ⟨e1, hpa1, Or.inr he1_V⟩,
            ⟨e2, hpb2, Or.inl he2_U⟩⟩
        · have hpb1 : e1 ∈ factorEdgeSet G V b.formalPoly.supp := by
            rcases hEa_part e1 h1_in_ab with h | h
            · exact absurd h hpa1
            · exact h
          have hp1_f : P_pred (lo + j) = false := by
            dsimp [P_pred]; rw [dite_eq_left hlt1, decide_eq_false]; exact hpa1
          have hpa2 : e2 ∈ factorEdgeSet G V a.formalPoly.supp := by
            by_contra hn
            have hp2_f : P_pred (lo + j + 1) = false := by
              dsimp [P_pred]; rw [dite_eq_left hlt2, decide_eq_false]; exact hn
            exact hne_p (hp1_f.trans hp2_f.symm)
          exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩, by simp, ⟨e1, hpb1, Or.inr he1_V⟩,
            ⟨e2, hpa2, Or.inl he2_U⟩⟩
      have hold_sub : multiPartBoundary G V ((a.mul b).formalPoly.supp :: Ps) ⊆
          multiPartBoundary G V (a.formalPoly.supp :: b.formalPoly.supp :: Ps) := by
        intro v hv
        rw [multiPartBoundary, Finset.mem_filter] at hv ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        obtain ⟨_, i, j, hij, ⟨e₁, he₁, hv1⟩, ⟨e₂, he₂, hv2⟩⟩ := hv
        let Lmul := (a.mul b).formalPoly.supp :: Ps
        let Lab := a.formalPoly.supp :: b.formalPoly.supp :: Ps
        have hLmul_len : Lmul.length = Ps.length + 1 := rfl
        have hLab_len : Lab.length = Ps.length + 2 := rfl
        have liftPos : ∀ (p : Fin Lmul.length) (e : Fin G.edges.length),
            e ∈ factorEdgeSet G V (listAt Lmul p) →
            ∃ p' : Fin Lab.length,
              (p.val = 0 → p'.val < 2) ∧ (0 < p.val → p'.val = p.val + 1) ∧
              e ∈ factorEdgeSet G V (listAt Lab p') := by
          intro ⟨pv, hpv⟩ e he
          cases pv with
          | zero =>
              have h0lt : 0 < Lab.length := by rw [hLab_len]; omega
              have h1lt : 1 < Lab.length := by rw [hLab_len]; omega
              rcases hEa_part e he with ha | hb
              · exact ⟨⟨0, h0lt⟩, fun _ => Nat.zero_lt_two, fun h => absurd h (Nat.lt_irrefl 0), ha⟩
              · exact ⟨⟨1, h1lt⟩, fun _ => Nat.one_lt_two, fun h => absurd h (Nat.lt_irrefl 0), hb⟩
          | succ k =>
              have hklt : k + 2 < Lab.length := by rw [hLmul_len] at hpv; rw [hLab_len]; omega
              exact ⟨⟨k + 2, hklt⟩, fun h => absurd h (Nat.succ_ne_zero k), fun _ => rfl, he⟩
        obtain ⟨pi, hpi0, hpi1, hepi⟩ := liftPos i e₁ he₁
        obtain ⟨pj, hpj0, hpj1, hepj⟩ := liftPos j e₂ he₂
        have hne_p : pi ≠ pj := by
          intro heq
          by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
          · exact hij (Fin.ext (hi0.trans hj0.symm))
          · have hlt2 := hpi0 hi0
            have he2 := hpj1 (Nat.pos_of_ne_zero hj0)
            have hv := congrArg Fin.val heq
            omega
          · have he1 := hpi1 (Nat.pos_of_ne_zero hi0)
            have hlt2 := hpj0 hj0
            have hv := congrArg Fin.val heq
            omega
          · have he1 := hpi1 (Nat.pos_of_ne_zero hi0)
            have he2 := hpj1 (Nat.pos_of_ne_zero hj0)
            have hv := congrArg Fin.val heq
            exact hij (Fin.ext (by omega))
        exact ⟨pi, pj, hne_p, ⟨e₁, hepi, hv1⟩, ⟨e₂, hepj, hv2⟩⟩
      have hdisj_new : Disjoint newVerts (multiPartBoundary G V ((a.mul b).formalPoly.supp :: Ps)) := by
        rw [Finset.disjoint_left]
        intro v hv_new hv_old
        rw [Finset.mem_filter] at hv_new
        obtain ⟨_, j, hj, hv_eq⟩ := hv_new
        dsimp only [sw, switchPositions] at hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        rw [multiPartBoundary, Finset.mem_filter] at hv_old
        obtain ⟨_, i, j', hij, ⟨e₁, he₁, hv1⟩, ⟨e₂, he₂, hv2⟩⟩ := hv_old
        have hne_all_mul : ∀ P ∈ (a.mul b).formalPoly.supp :: Ps, P.Nonempty := by
          intro P hP
          rcases List.mem_cons.mp hP with rfl | hP'
          · exact hne_ψ
          · exact hne_Ps P hP'
        let Lmul := (a.mul b).formalPoly.supp :: Ps
        have checkPos : ∀ (p : Fin Lmul.length) (e : Fin G.edges.length),
            0 < p.val →
            e ∈ factorEdgeSet G V (listAt Lmul p) →
            (lo + j + 1 = (G.edges[e]).1 ∨ lo + j + 1 = (G.edges[e]).2) → False := by
          intro p e hp he hinc
          rw [patternPath_edge_at (n + 1) e] at hinc
          have hmem_I : e ∈ factorEdgeSet G V (a.mul b).formalPoly.supp := by
            rcases hinc with hU | hV'
            · have hj1 : j + 1 < L := by omega
              convert hedg (j + 1) hj1 using 1
              apply Fin.ext; dsimp; omega
            · have hj0 : j < L := by omega
              convert hedg j hj0 using 1
              apply Fin.ext; dsimp; omega
          have hdis := factorEdgeSet_list_disjoint hV hne_all_mul hsub
            (i := ⟨0, by simp⟩) (j := p)
            (fun h => absurd (congrArg Fin.val h) (Nat.ne_of_lt hp)) hmem_I
          exact hdis he
        rw [hv_eq] at hv1 hv2
        by_cases hi0 : i.val = 0
        · have hjpos : 0 < j'.val := by
            by_contra h0; exact hij (Fin.ext (by omega))
          exact checkPos j' e₂ hjpos he₂ hv2
        · exact checkPos i e₁ (by omega) he₁ hv1
      have hcard_new : newVerts.card = sw.card := by
        let f : sw → Fin G.numV := fun ⟨j, hj⟩ => by
          have hj_lt : j < L - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          exact ⟨lo + j + 1, by dsimp [G, patternPath]; omega⟩
        have hbij : newVerts = Finset.univ.image f := by
          ext v
          simp only [newVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Subtype.exists]
          constructor
          · rintro ⟨j, hj, hv⟩
            refine ⟨j, hj, Fin.ext ?_⟩
            dsimp [f]; exact hv.symm
          · rintro ⟨j, hj, rfl⟩
            exact ⟨j, hj, rfl⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b hab => by
          apply Subtype.ext
          have := congrArg Fin.val hab; dsimp [f] at this; omega), Finset.card_univ, Fintype.card_coe]
      have hcard_union : (multiPartBoundary G V ((a.mul b).formalPoly.supp :: Ps)).card + sw.card ≤
          (multiPartBoundary G V (a.formalPoly.supp :: b.formalPoly.supp :: Ps)).card := by
        have hsub_u : newVerts ∪ multiPartBoundary G V ((a.mul b).formalPoly.supp :: Ps) ⊆
            multiPartBoundary G V (a.formalPoly.supp :: b.formalPoly.supp :: Ps) :=
          Finset.union_subset hnew_sub hold_sub
        have hcu := Finset.card_le_card hsub_u
        rw [Finset.card_union_of_disjoint hdisj_new, hcard_new] at hcu
        omega
      have h2pow_mul : n + 1 ≤ L' * 2 ^ (multiPartBoundary G V
          (a.formalPoly.supp :: b.formalPoly.supp :: Ps)).card := by
        have hsucc_pow : ∀ r : Nat, r + 1 ≤ 2 ^ r := by
          intro r; induction r with
          | zero => exact le_rfl
          | succ r ih => rw [Nat.pow_succ]; omega
        have h1 : L ≤ 2 ^ sw.card * L' :=
          Nat.le_trans hmul_le (Nat.mul_le_mul_right L' (hsucc_pow sw.card))
        have h2 : L * 2 ^ (multiPartBoundary G V ((a.mul b).formalPoly.supp :: Ps)).card ≤
            L' * 2 ^ ((multiPartBoundary G V ((a.mul b).formalPoly.supp :: Ps)).card + sw.card) := by
          calc L * 2 ^ (multiPartBoundary G V ((a.mul b).formalPoly.supp :: Ps)).card
              ≤ (2 ^ sw.card * L') *
                  2 ^ (multiPartBoundary G V ((a.mul b).formalPoly.supp :: Ps)).card :=
                Nat.mul_le_mul_right _ h1
            _ = L' * 2 ^ ((multiPartBoundary G V
                  ((a.mul b).formalPoly.supp :: Ps)).card + sw.card) := by
                rw [pow_add]; ring
        exact Nat.le_trans hbound (Nat.le_trans h2
          (Nat.mul_le_mul_left L' (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hcard_union)))
      have hne_bPs : ∀ P ∈ b.formalPoly.supp :: Ps, P.Nonempty := by
        intro P hP; rcases List.mem_cons.mp hP with rfl | hP'
        · exact hb_ne
        · exact hne_Ps P hP'
      have hne_aPs : ∀ P ∈ a.formalPoly.supp :: Ps, P.Nonempty := by
        intro P hP; rcases List.mem_cons.mp hP with rfl | hP'
        · exact ha_ne
        · exact hne_Ps P hP'
      have hsz_a : a.size ≤ (a.mul b).size := by dsimp [MonoAlgFormula.size]; omega
      have hsz_b : b.size ≤ (a.mul b).size := by dsimp [MonoAlgFormula.size]; omega
      cases bSide with
      | true =>
          have ih_a := pathFormula_interval_bound n a (b.formalPoly.supp :: Ps) lo' L' ha_ne hne_bPs
            hsub_ab hL' (by omega) (fun j hj => by
              have hlt' : lo' + j < n + 1 := by omega
              have hp := hrun (lo' + j) (by omega) (by omega)
              dsimp only [P_pred] at hp
              rw [dite_eq_left hlt', decide_eq_true_eq] at hp
              exact hp)
            h2pow_mul
          rw [hlist_eq]
          exact Nat.le_trans ih_a (Nat.mul_le_mul_right _ hsz_a)
      | false =>
          have hb_bd : (multiPartBoundary G V (b.formalPoly.supp :: a.formalPoly.supp :: Ps)).card =
              (multiPartBoundary G V (a.formalPoly.supp :: b.formalPoly.supp :: Ps)).card := by
            rw [multiPartBoundary_comm2 G V b.formalPoly.supp a.formalPoly.supp Ps]
          have ih_b := pathFormula_interval_bound n b (a.formalPoly.supp :: Ps) lo' L' hb_ne hne_aPs
            hsub_ba hL' (by omega) (fun j hj => by
              have hlt' : lo' + j < n + 1 := by omega
              have h_ab := hedg ((lo' - lo) + j) (by omega)
              have he_ab : (⟨lo' + j, by rw [patternPath_edges_len]; exact hlt'⟩ :
                  Fin G.edges.length) ∈ factorEdgeSet G V (a.mul b).formalPoly.supp := by
                convert h_ab using 1; apply Fin.ext; dsimp; omega
              have hp := hrun (lo' + j) (by omega) (by omega)
              dsimp only [P_pred] at hp
              rw [dite_eq_left hlt', decide_eq_false_iff_not] at hp
              rcases hEa_part _ he_ab with ha | hb
              · exact absurd ha hp
              · exact hb)
            (hb_bd ▸ h2pow_mul)
          rw [hlist_eq, factorListSupp_perm_comm]
          exact Nat.le_trans ih_b (Nat.mul_le_mul_right _ hsz_b)

/-- **Constructive KPR Formula Lower Bound (`monoFormula_lhom_lower_bound`):** every monotone
algebraic formula computing `lhomPathFamily n` has size at least `(n + 2) ^ Nat.log2 (n + 1)`. -/
theorem monoFormula_lhom_lower_bound (n : Nat)
    (Φ : MonoAlgFormula (lhomPathFamily.numVars n))
    (heval : ∀ x : Fin (lhomPathFamily.numVars n) → Int, Φ.eval x = lhomPathFamily.eval n x) :
    (n + 2) ^ Nat.log2 (n + 1) ≤ Φ.size := by
  let G := patternPath (n + 2)
  let V := n + 2
  have hvars : lhomPathFamily.numVars n = lhomNumVars G V := rfl
  let Φ' : MonoAlgFormula (lhomNumVars G V) := Φ
  have heval' : ∀ x : Fin (lhomNumVars G V) → Int, Φ'.eval x = (lhomFormalPoly G V).eval x := by
    intro x
    have h0 : Φ.eval x = lhomPathFamily.eval n x := heval x
    exact h0.trans (lhomPolyFamily_eval (fun k => patternPath (k + 2)) (fun k => k + 2) n x)
  have hext : Φ'.formalPoly.supp = (lhomFormalPoly G V).supp := by
    refine (formalPoly_ext_of_eval_nat (Φ'.formalPoly_valid) (lhomFormalPoly_valid G V) ?_).2
    intro x
    have hint := heval' (fun i => (x i : Int))
    rw [← Φ'.formalPoly_eval] at hint
    have hl : ((Φ'.formalPoly.eval x : Nat) : Int) = Φ'.formalPoly.eval (fun i => (x i : Int)) := by
      unfold MonoFormalPoly.eval
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Nat.cast_mul]
      exact congrArg (fun t => ((Φ'.formalPoly.coeff m : Nat) : Int) * t)
        (Monomial.map_eval (Nat.castRingHom Int) m x)
    have hr : (((lhomFormalPoly G V).eval x : Nat) : Int) =
        (lhomFormalPoly G V).eval (fun i => (x i : Int)) := by
      unfold MonoFormalPoly.eval
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Nat.cast_mul]
      exact congrArg (fun t => (((lhomFormalPoly G V).coeff m : Nat) : Int) * t)
        (Monomial.map_eval (Nat.castRingHom Int) m x)
    exact Int.ofNat.inj (hl.trans (hint.trans hr.symm))
  have hcard : (lhomFormalPoly G V).supp.card = V ^ G.numV :=
    lhomFormalPoly_card (patternPath_noIsolated n) (by omega)
  have hne : Φ'.formalPoly.supp.Nonempty := by
    rw [hext, ← Finset.card_pos, hcard]
    exact Nat.pow_pos (by omega : 0 < V)
  have hsub : factorListSupp [Φ'.formalPoly.supp] ⊆ (lhomFormalPoly G V).supp := by
    simp only [factorListSupp, minkowskiSum_singleton_zero_right, hext]
    exact Finset.Subset.rfl
  have hedg : ∀ (j : Nat) (hj : j < n + 1),
      (⟨0 + j, by rw [patternPath_edges_len]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 0) (by omega)⟩ :
        Fin G.edges.length) ∈ factorEdgeSet G V Φ'.formalPoly.supp := by
    intro j _
    rw [hext]
    let φ₀ : Fin G.numV → Fin V := fun _ => ⟨0, by omega⟩
    refine mem_factorEdgeSet_iff.mpr ⟨lhomMonomial G V φ₀,
      Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [lhomBlockExp_lhomMonomial (by omega : 0 < V)]
    exact Nat.zero_lt_one
  have h1 : n + 1 ≤ (n + 1) * 2 ^ (multiPartBoundary G V [Φ'.formalPoly.supp]).card :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))
  have hres := pathFormula_interval_bound n Φ' [] 0 (n + 1) hne (fun _ h => absurd h List.not_mem_nil)
    hsub (Nat.succ_pos n) (by omega) hedg h1
  simp only [factorListSupp, minkowskiSum_singleton_zero_right, hext, hcard] at hres
  have hlog_le : Nat.log2 (n + 1) ≤ n + 2 := by
    have hp : 2 ^ Nat.log2 (n + 1) ≤ n + 1 := by
      have : ∀ t : Nat, 1 ≤ t → 2 ^ Nat.log2 t ≤ t := by
        intro t
        induction t using Nat.strongRecOn with
        | ind t iht =>
            intro ht
            by_cases h2 : 2 ≤ t
            · rw [Nat.log2_def, ite_eq_left h2]
              have ih := iht (t / 2) (by omega) (by omega)
              rw [Nat.pow_succ]; omega
            · have ht1 : t = 1 := by omega
              subst ht1; decide
      exact this (n + 1) (Nat.succ_pos n)
    have hlt : Nat.log2 (n + 1) < 2 ^ Nat.log2 (n + 1) := Nat.lt_pow_self (by decide : 1 < 2)
    omega
  have hsplit : V ^ (G.numV : Nat) = V ^ Nat.log2 (n + 1) * V ^ (G.numV - Nat.log2 (n + 1)) := by
    rw [← pow_add, show Nat.log2 (n + 1) + (G.numV - Nat.log2 (n + 1)) = G.numV from by
      dsimp [G, patternPath]; omega]
  rw [hsplit] at hres
  have hpos : 0 < V ^ (G.numV - Nat.log2 (n + 1)) := Nat.pow_pos (by omega : 0 < V)
  exact Nat.le_of_mul_le_mul_right hres hpos

/-- **Separation `mVF ⊊ mVBP` (`lhomPathFamily_not_inMVF`):** `lhomPathFamily ∉ mVF`. -/
theorem lhomPathFamily_not_inMVF : ¬ InMVF lhomPathFamily := by
  rintro ⟨_, _, Φ, ⟨c, k, hsz⟩, heval⟩
  let m := k + c + 2
  let n := 2 ^ m - 1
  have hm_pow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hn1 : n + 1 = 2 ^ m := by dsimp [n]; omega
  have hlog : Nat.log2 (n + 1) = m := by
    rw [hn1]
    have go : ∀ t : Nat, Nat.log2 (2 ^ t) = t := by
      intro t; induction t with
      | zero => rfl
      | succ t ih =>
          rw [Nat.log2_def, ite_eq_left (by
            calc 2 ≤ 2 ^ 1 := le_rfl
              _ ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))]
          rw [Nat.pow_succ, Nat.mul_div_left _ (by decide : 0 < 2), ih, Nat.add_comm]
    exact go m
  have hlb := monoFormula_lhom_lower_bound n (Φ n) (heval n)
  have hub := hsz n
  rw [hlog] at hlb
  have hlb' : (n + 2) ^ m ≤ (Φ n).size := hlb
  have hub' : (Φ n).size ≤ c * (2 ^ m) ^ k := hn1 ▸ hub
  have hbase : 2 ^ m ≤ n + 2 := by omega
  have hlow : 2 ^ (m * m) ≤ (n + 2) ^ m := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hbase m
  have hc_lt : c < 2 ^ m := lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 2))
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
  have hhigh : c * (2 ^ m) ^ k < 2 ^ (m * m) := by
    calc c * (2 ^ m) ^ k < 2 ^ m * 2 ^ (m * k) := by
          rw [← pow_mul]; exact Nat.mul_lt_mul_of_pos_right hc_lt (Nat.pow_pos (by decide : 0 < 2))
      _ = 2 ^ ((k + 1) * m) := by rw [← pow_add, show m + m * k = (k + 1) * m from by ring]
      _ ≤ 2 ^ (m * m) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.mul_le_mul_right m (by omega))
  omega

end PNP.KPRHomomorphismSeparationsCore
