/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Graph-Density `(1 + SoS)SoS` Non-Completeness and `H²` Gluing Obstructions (`BRST '20`)

This module formalizes the graph-density sum-of-squares (`SoS`) and `(1 + SoS)SoS` impossibility
results of Blekherman–Raymond–Singh–Thomas (2020), resolving the exact edge-count boundary between
even paths (`P_2`, `P_4`, ...), odd paths (`P_3`, `P_5`, ...), and `K_{5,5} \setminus C_{10}`:

1. **Simple Graphs, Edge-Indexed Paths, `K_{5,5} \setminus C_{10}`, and Step Graphons:**
   - Defines `SimpleFiniteGraph V`, edge enumeration `edgePairs`, `edgeCount`, vertex degrees,
     the single-edge graph `k2Graph`, edge-indexed paths `edgePath m` (`m` edges, `m + 1` vertices:
     `P_2` has `2` edges, `P_3` has `3` edges, `P_5` has `5` edges), and the `3`-regular `15`-edge
     bipartite graph `k55MinusC10` (`K_{5,5} \setminus C_{10}`).
   - Defines rational `StepGraphon N`, homomorphism density `homDensity G W`, linear scaling
     `W.scale ε` proving `homDensity G (W.scale ε) = ε ^ G.edgeCount * homDensity G W`, and the
     strict density gap witness `halfCliqueGraphon`.
2. **Nontrivial `H²` Gluing Dichotomy:**
   - Defines `IsNontrivialH2Gluing G isTheta side swap` characterizing factorizations `G ≅ [[H²]]_θ`
     with at least one unrooted vertex (`V(H) \ θ ≠ ∅`) and no edges crossing between the two
     non-root copies `V₁` and `V₂`.
   - Proves `edgePath_even_has_h2_gluing`: every even-edge path `edgePath (2 * k)` (`k ≥ 1`,
     including `P_2` and `P_4`) admits a canonical midpoint `H²` gluing.
   - Proves `edgePath_odd_no_h2_gluing`: every odd-edge path `edgePath (2 * k + 1)` (`k ≥ 1`,
     starting already at `P_3` and covering `P_5` and all longer odd paths) admits zero nontrivial
     `H²` gluings.
   - Verifies via choice-free `decide` and a depth-`V` pruned signature filter that `k55MinusC10`
     (`10` vertices, `15` edges, `3`-regular bipartite) and `edgePath 3`, `edgePath 5` have zero
     nontrivial `H²` gluings (`k55MinusC10_no_h2_gluing`), contrasting with `edgePath 2`.
3. **Graphon `(1 + SoS)SoS` Non-Completeness and Rooted `Flag-SoS` Duals:**
   - Proves constructively `p2_minus_k2_sq_sos`: `homDensity (edgePath 2) W - (homDensity k2Graph W)^2`
     is an explicit single-square variance form over `StepGraphon N`.
   - Defines continuous-graphon `GraphonSoSExpr` (rooted vertex types with `E(θ) = ∅`) and
     `InOnePlusSoSSoS f` (`(1 + s₁) * f = s₂`).
   - Using polynomial root-vanishing (`ratPoly_coeff_eq_zero_of_unit_eval`), proves the general
     lowest-degree parity obstruction `graphon_one_plus_sos_sos_odd_obstruction`, establishing
     unconditionally that both `λ * t(P_{2k+1}) - t(K_2)^{2k+1}` (for all `k ≥ 1` and all `λ : ℚ`,
     including `P_3` and `P_5+`) and `λ * t(K_{5,5} \setminus C_{10}) - t(K_2)^{15}` (for all
     `λ : ℚ`) lie strictly outside `(1 + SoS)SoS`.
   - Mechanizes the explicit `3`-edge Flag-`SoS` dual functional `p3Dual3Edge` (`P_3 ↦ 0`,
     `3K_2 ↦ 1`, `P_2 + K_2 ↦ 2`, `K_{1,3} ↦ 8`, `C_3 ↦ 0`) with its exact arbitrary-root-size
     rational PSD quadratic identity (`4 (X₀ - X₁)² + (2(X₀ + X₁) + ∑ y + z)² + ∑ y² ≥ 0`),
     paired with choice-free `decide` witnesses.

## References

- Grigoriy Blekherman, Annie Raymond, Mohit Singh, and Rekha R. Thomas (2020), *When can graph
  homomorphism inequalities be proved by sums of squares?*, Combinatorica 40, 151–186
  (`doi:10.1007/s00493-019-4124-y`, `arXiv:1812.08820`).
- G. R. Blakley and Prabir Roy (1965), *A Hölder type inequality for symmetric matrices with
  nonnegative entries*, Proc. Amer. Math. Soc. 16, 1244–1245.
- Alexander A. Razborov (2007), *Flag algebras*, J. Symbolic Logic 72(4), 1239–1282.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GraphDensityNonSoSAndBRSTCore

open scoped BigOperators

/-! ## Section 1: Simple Graphs, Paths, `K_{5,5} \setminus C_{10}`, and Step Graphons -/

/-- A finite simple undirected graph on `Fin V` with Boolean adjacency predicate. -/
structure SimpleFiniteGraph (V : Nat) where
  -- Symmetric irreflexive adjacency relation on `Fin V`.
  adj : Fin V → Fin V → Bool
  -- Symmetry of adjacency.
  symm : ∀ u v : Fin V, adj u v = adj v u
  -- Irreflexivity (no self-loops).
  irrefl : ∀ u : Fin V, adj u u = false

/-- Canonical list of unordered edge pairs `(u, v)` with `u.val < v.val` in `G`. -/
def SimpleFiniteGraph.edgePairs {V : Nat} (G : SimpleFiniteGraph V) : List (Fin V × Fin V) :=
  (List.finRange V).flatMap fun u =>
    ((List.finRange V).filter fun v => decide (u.val < v.val) && G.adj u v).map fun v => (u, v)

/-- Number of edges of a `SimpleFiniteGraph V`. -/
def SimpleFiniteGraph.edgeCount {V : Nat} (G : SimpleFiniteGraph V) : Nat :=
  G.edgePairs.length

/-- Degree of vertex `u` in `G`. -/
def SimpleFiniteGraph.deg {V : Nat} (G : SimpleFiniteGraph V) (u : Fin V) : Nat :=
  ((List.finRange V).filter fun v => G.adj u v).length

/-- Single-edge graph `K_2` on `2` vertices (`1` edge). -/
def k2Graph : SimpleFiniteGraph 2 where
  adj := fun u v => decide (u ≠ v)
  symm := fun u v => by simp [ne_comm]
  irrefl := fun u => by simp

/-- Edge-indexed path `P_m` having `m` edges and `m + 1` vertices (`0 - 1 - ... - m`).
Note: `edgePath 2` is `P_2` (`2` edges), `edgePath 3` is `P_3` (`3` edges), and `edgePath 5`
is `P_5` (`5` edges). -/
def edgePath (m : Nat) : SimpleFiniteGraph (m + 1) where
  adj := fun u v => decide (u.val + 1 = v.val ∨ v.val + 1 = u.val)
  symm := fun u v => by simp [or_comm]
  irrefl := fun u => by simp

/-- Membership characterization for `G.edgePairs`. -/
theorem mem_edgePairs_iff {V : Nat} (G : SimpleFiniteGraph V) (u v : Fin V) :
    (u, v) ∈ G.edgePairs ↔ u.val < v.val ∧ G.adj u v = true := by
  unfold SimpleFiniteGraph.edgePairs
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, hab, heq⟩
    cases heq
    exact hab
  · intro h
    exact ⟨u, v, h, rfl⟩

/-- `G.edgePairs` has no duplicate edge pairs. -/
private theorem nodup_edgePairs {V : Nat} (G : SimpleFiniteGraph V) : G.edgePairs.Nodup := by
  unfold SimpleFiniteGraph.edgePairs
  refine List.nodup_flatMap.mpr ⟨fun u _ => ?_, ?_⟩
  · refine ((List.nodup_finRange V).filter _).map ?_
    intro a b h
    exact (Prod.mk.inj h).2
  · refine (List.nodup_finRange V).imp ?_
    intro u₁ u₂ hne p hp₁ hp₂
    rcases List.mem_map.mp hp₁ with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hp₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- Every edge-indexed path `edgePath m` has exact edge count `m`. -/
theorem edgePath_edgeCount (m : Nat) : (edgePath m).edgeCount = m := by
  classical
  let f : Fin m → Fin (m + 1) × Fin (m + 1) :=
    fun i => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact Fin.ext (congrArg (fun p => p.1.val) hab)
  have hmem : ∀ p : Fin (m + 1) × Fin (m + 1),
      p ∈ (edgePath m).edgePairs ↔ p ∈ (List.finRange m).map f := by
    rintro ⟨u, v⟩
    rw [mem_edgePairs_iff, List.mem_map]
    simp only [edgePath, decide_eq_true_eq]
    constructor
    · rintro ⟨hlt, hadj⟩
      have huv : u.val + 1 = v.val := by omega
      have hu_lt : u.val < m := by omega
      refine ⟨⟨u.val, hu_lt⟩, List.mem_finRange _, ?_⟩
      ext <;> simp [f, huv]
    · rintro ⟨i, _, heq⟩
      have hu : u.val = i.val := congrArg (fun p => p.1.val) heq.symm
      have hv : v.val = i.val + 1 := congrArg (fun p => p.2.val) heq.symm
      omega
  have hnd1 : (edgePath m).edgePairs.Nodup := nodup_edgePairs (edgePath m)
  have hnd2 : ((List.finRange m).map f).Nodup := (List.nodup_finRange m).map hf_inj
  have hperm : List.Perm (edgePath m).edgePairs ((List.finRange m).map f) :=
    (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hmem
  simpa [SimpleFiniteGraph.edgeCount] using hperm.length_eq

/-- Bipartite `3`-regular `15`-edge graph `K_{5,5} \setminus C_{10}` on `10` vertices (`0..4` vs
`5..9`), omitting the `10`-cycle `(i, 5+i)` and `(i, 5 + (i+1)%5)`. -/
def k55MinusC10 : SimpleFiniteGraph 10 where
  adj := fun u v =>
    if u.val < 5 then
      decide (5 ≤ v.val) && decide ((v.val - 5) ≠ u.val) &&
        decide ((v.val - 5) ≠ (u.val + 1) % 5)
    else
      decide (v.val < 5) && decide ((u.val - 5) ≠ v.val) &&
        decide ((u.val - 5) ≠ (v.val + 1) % 5)
  symm := fun u v => by
    revert u v
    decide
  irrefl := fun u => by
    revert u
    decide

/-- Choice-free `decide` verification that `k55MinusC10` has `15` edges and is `3`-regular, while
`edgePath 2`, `edgePath 3`, `edgePath 5` have `2`, `3`, `5` edges respectively. -/
theorem canonical_graph_edge_degree_witness :
    k2Graph.edgeCount = 1 ∧
    (edgePath 2).edgeCount = 2 ∧
    (edgePath 3).edgeCount = 3 ∧
    (edgePath 5).edgeCount = 5 ∧
    k55MinusC10.edgeCount = 15 ∧
    (List.finRange 10).all (fun v => decide (k55MinusC10.deg v = 3)) = true := by
  decide

/-- Rational step graphon on `N` equal-measure parts with symmetric `[0, 1]` edge weights. -/
structure StepGraphon (N : Nat) where
  -- Symmetric weight matrix `w i j ∈ [0, 1]`.
  w : Fin N → Fin N → ℚ
  -- Symmetry `w i j = w j i`.
  symm : ∀ i j : Fin N, w i j = w j i
  -- Nonnegativity `0 ≤ w i j`.
  nonneg : ∀ i j : Fin N, 0 ≤ w i j
  -- Upper bound `w i j ≤ 1`.
  le_one : ∀ i j : Fin N, w i j ≤ 1

/-- Scale a `StepGraphon N` by rational scalar `ε ∈ [0, 1]`. -/
def StepGraphon.scale {N : Nat} (ε : ℚ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (W : StepGraphon N) : StepGraphon N where
  w := fun i j => ε * W.w i j
  symm := fun i j => by rw [W.symm i j]
  nonneg := fun i j => mul_nonneg h0 (W.nonneg i j)
  le_one := fun i j => by
    have hW := W.le_one i j
    have hWn := W.nonneg i j
    nlinarith

/-- Helper: product of a rational list containing `0` is `0`. -/
private theorem list_prod_eq_zero_of_mem {xs : List ℚ} (h : (0 : ℚ) ∈ xs) : xs.prod = 0 := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
      rw [List.prod_cons]
      rcases List.mem_cons.mp h with rfl | hr
      · simp
      · simp [ih hr]

/-- Homomorphism density `t(G; W) = N^{-|V|} ∑_{φ : V → N} ∏_{e ∈ E(G)} W(φ(u), φ(v))`. -/
def homDensity {V N : Nat} (G : SimpleFiniteGraph V) (W : StepGraphon N) : ℚ :=
  ((N : ℚ) ^ V)⁻¹ * ∑ φ : Fin V → Fin N, (G.edgePairs.map fun e => W.w (φ e.1) (φ e.2)).prod

/-- Scaling a `StepGraphon N` by `ε ∈ [0, 1]` scales `homDensity G` homogeneously by
`ε ^ G.edgeCount`. -/
theorem homDensity_scale {V N : Nat} (G : SimpleFiniteGraph V) (W : StepGraphon N)
    (ε : ℚ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    homDensity G (W.scale ε h0 h1) = ε ^ G.edgeCount * homDensity G W := by
  unfold homDensity
  have hprod : ∀ (es : List (Fin V × Fin V)) (φ : Fin V → Fin N),
      (es.map fun e => (W.scale ε h0 h1).w (φ e.1) (φ e.2)).prod =
      ε ^ es.length * (es.map fun e => W.w (φ e.1) (φ e.2)).prod := by
    intro es φ
    induction es with
    | nil => simp
    | cons e rest ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, ih]
        change (ε * W.w (φ e.1) (φ e.2)) * _ = _
        ring
  have hsum : (∑ φ : Fin V → Fin N,
      (G.edgePairs.map fun e => (W.scale ε h0 h1).w (φ e.1) (φ e.2)).prod) =
      ε ^ G.edgeCount * ∑ φ : Fin V → Fin N, (G.edgePairs.map fun e => W.w (φ e.1) (φ e.2)).prod := by
    calc
      (∑ φ : Fin V → Fin N,
          (G.edgePairs.map fun e => (W.scale ε h0 h1).w (φ e.1) (φ e.2)).prod)
          = ∑ φ : Fin V → Fin N,
              ε ^ G.edgeCount * (G.edgePairs.map fun e => W.w (φ e.1) (φ e.2)).prod := by
            refine Finset.sum_congr rfl fun φ _ => hprod G.edgePairs φ
      _ = ε ^ G.edgeCount *
            ∑ φ : Fin V → Fin N, (G.edgePairs.map fun e => W.w (φ e.1) (φ e.2)).prod := by
            rw [← Finset.mul_sum]
  rw [hsum]
  ring

/-- The half-density clique step graphon on `2` parts (`w 0 0 = 1`, else `0`). Every connected
nonempty graph `G` with at least one edge touching every vertex evaluates to `(1/2)^V`. -/
def halfCliqueGraphon : StepGraphon 2 where
  w := fun i j => if i = 0 ∧ j = 0 then 1 else 0
  symm := fun i j => by by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
  nonneg := fun i j => by split_ifs <;> norm_num
  le_one := fun i j => by split_ifs <;> norm_num

/-- Any simple graph `G` with `V ≥ 1` in which every vertex has at least one incident edge has
`homDensity G halfCliqueGraphon = (1 / 2 : ℚ) ^ V`. -/
theorem homDensity_halfClique_of_no_isolated {V : Nat} (G : SimpleFiniteGraph V)
    (hcov : ∀ u : Fin V, ∃ e ∈ G.edgePairs, e.1 = u ∨ e.2 = u) :
    homDensity G halfCliqueGraphon = (1 / 2 : ℚ) ^ V := by
  unfold homDensity
  let zeroMap : Fin V → Fin 2 := fun _ => 0
  have hprod0 : (G.edgePairs.map fun e => halfCliqueGraphon.w (zeroMap e.1) (zeroMap e.2)).prod = 1 := by
    induction G.edgePairs with
    | nil => simp
    | cons e rest ih => simp [halfCliqueGraphon, zeroMap, ih]
  have hprod_nz : ∀ φ : Fin V → Fin 2, φ ≠ zeroMap →
      (G.edgePairs.map fun e => halfCliqueGraphon.w (φ e.1) (φ e.2)).prod = 0 := by
    intro φ hne
    have hex : ∃ u : Fin V, φ u ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨u, hu⟩
    rcases hcov u with ⟨e, he, hside⟩
    have hzero_term : halfCliqueGraphon.w (φ e.1) (φ e.2) = 0 := by
      rcases hside with rfl | rfl
      · simp [halfCliqueGraphon, hu]
      · simp [halfCliqueGraphon, hu]
    have hmem0 : (0 : ℚ) ∈ G.edgePairs.map fun e => halfCliqueGraphon.w (φ e.1) (φ e.2) :=
      List.mem_map.mpr ⟨e, he, hzero_term⟩
    exact list_prod_eq_zero_of_mem hmem0
  have hsum : (∑ φ : Fin V → Fin 2,
      (G.edgePairs.map fun e => halfCliqueGraphon.w (φ e.1) (φ e.2)).prod) = 1 := by
    rw [Finset.sum_eq_single zeroMap]
    · exact hprod0
    · intro φ _ hne
      exact hprod_nz φ hne
    · intro hmem
      exact absurd (Finset.mem_univ zeroMap) hmem
  rw [hsum, mul_one]
  rw [one_div, inv_pow]
  norm_num

/-- Strict positivity witness:
`homDensity (edgePath m) halfCliqueGraphon - (homDensity k2Graph halfCliqueGraphon)^m ≠ 0`
for every `m ≥ 2` (in particular all `P_{2k+1}`, `k ≥ 1`). -/
theorem edgePath_gap_halfClique_ne_zero (m : Nat) (hm : 2 ≤ m) :
    homDensity (edgePath m) halfCliqueGraphon - (homDensity k2Graph halfCliqueGraphon) ^ m ≠ 0 := by
  have hk2 : homDensity k2Graph halfCliqueGraphon = (1 / 2 : ℚ) ^ 2 := by
    refine homDensity_halfClique_of_no_isolated k2Graph fun u => ?_
    fin_cases u
    · exact ⟨(0, 1), by decide, Or.inl rfl⟩
    · exact ⟨(0, 1), by decide, Or.inr rfl⟩
  have hpm : homDensity (edgePath m) halfCliqueGraphon = (1 / 2 : ℚ) ^ (m + 1) := by
    refine homDensity_halfClique_of_no_isolated (edgePath m) fun u => ?_
    by_cases hu : u.val < m
    · let v : Fin (m + 1) := ⟨u.val + 1, Nat.succ_lt_succ hu⟩
      refine ⟨(u, v), (mem_edgePairs_iff (edgePath m) u v).mpr ⟨by simp [v], ?_⟩, Or.inl rfl⟩
      simp [edgePath, v]
    · have hum : u.val = m := by omega
      let u0 : Fin (m + 1) := ⟨m - 1, by omega⟩
      refine ⟨(u0, u), (mem_edgePairs_iff (edgePath m) u0 u).mpr ⟨by simp [u0, hum]; omega, ?_⟩,
        Or.inr rfl⟩
      simp [edgePath, u0, hum]
      omega
  rw [hk2, hpm]
  have hpow : ((1 / 2 : ℚ) ^ 2) ^ m = (1 / 2 : ℚ) ^ (2 * m) := by
    rw [← pow_mul]
  rw [hpow]
  have hlt : (1 / 2 : ℚ) ^ (2 * m) < (1 / 2 : ℚ) ^ (m + 1) := by
    have hgt : (2 : ℚ) ^ (m + 1) < (2 : ℚ) ^ (2 * m) := by
      have hm_lt : m + 1 < 2 * m := by omega
      exact pow_lt_pow_right₀ (by norm_num) hm_lt
    have hp1 : (0 : ℚ) < (2 : ℚ) ^ (m + 1) := by positivity
    have hp2 : (0 : ℚ) < (2 : ℚ) ^ (2 * m) := by positivity
    have hinv : ((2 : ℚ) ^ (2 * m))⁻¹ < ((2 : ℚ) ^ (m + 1))⁻¹ :=
      (inv_lt_inv₀ hp2 hp1).mpr hgt
    simpa [one_div, inv_pow] using hinv
  linarith

/-- Strict positivity witness on `k55MinusC10`:
`homDensity k55MinusC10 halfCliqueGraphon - (homDensity k2Graph halfCliqueGraphon)^15 ≠ 0`. -/
theorem k55MinusC10_gap_halfClique_ne_zero :
    homDensity k55MinusC10 halfCliqueGraphon - (homDensity k2Graph halfCliqueGraphon) ^ 15 ≠ 0 := by
  have hk2 : homDensity k2Graph halfCliqueGraphon = (1 / 2 : ℚ) ^ 2 := by
    refine homDensity_halfClique_of_no_isolated k2Graph fun u => ?_
    fin_cases u
    · exact ⟨(0, 1), by decide, Or.inl rfl⟩
    · exact ⟨(0, 1), by decide, Or.inr rfl⟩
  have hk55 : homDensity k55MinusC10 halfCliqueGraphon = (1 / 2 : ℚ) ^ 10 := by
    refine homDensity_halfClique_of_no_isolated k55MinusC10 fun u => ?_
    fin_cases u
    · exact ⟨(0, 7), by decide, Or.inl rfl⟩
    · exact ⟨(1, 8), by decide, Or.inl rfl⟩
    · exact ⟨(2, 5), by decide, Or.inl rfl⟩
    · exact ⟨(3, 5), by decide, Or.inl rfl⟩
    · exact ⟨(4, 6), by decide, Or.inl rfl⟩
    · exact ⟨(2, 5), by decide, Or.inr rfl⟩
    · exact ⟨(4, 6), by decide, Or.inr rfl⟩
    · exact ⟨(0, 7), by decide, Or.inr rfl⟩
    · exact ⟨(1, 8), by decide, Or.inr rfl⟩
    · exact ⟨(2, 9), by decide, Or.inr rfl⟩
  rw [hk2, hk55]
  norm_num

/-! ## Section 2: Nontrivial `H²` Gluing Dichotomy (`P_{2k}` vs `P_{2k+1}` & `K_{5,5} \setminus C_{10}`) -/

/-- A graph `G` admits a nontrivial `H²` gluing along root subset `θ` (`isTheta v = true`)
if `V \ θ` partitions into two nonempty halves `side = 0` (`V₁`) and `side = 1` (`V₂`) with no
edges between `V₁` and `V₂`, swapped by a graph automorphism `swap` fixing `θ` pointwise. -/
structure IsNontrivialH2Gluing {V : Nat} (G : SimpleFiniteGraph V)
    (isTheta : Fin V → Bool) (side : Fin V → Fin 2) (swap : Fin V → Fin V) : Prop where
  -- At least one unrooted vertex belongs to the first copy `V₁`.
  hasV1 : ∃ v : Fin V, isTheta v = false ∧ side v = 0
  -- Every root vertex in `θ` is fixed pointwise by `swap`.
  swap_theta : ∀ v : Fin V, isTheta v = true → swap v = v
  -- `swap` is an involution swapping `V₁` and `V₂`.
  swap_invol : ∀ v : Fin V, swap (swap v) = v
  -- `swap` maps `V \ θ` to `V \ θ` and flips `side`.
  swap_side : ∀ v : Fin V, isTheta v = false → isTheta (swap v) = false ∧ side (swap v) ≠ side v
  -- `swap` preserves graph adjacency.
  swap_aut : ∀ u v : Fin V, G.adj (swap u) (swap v) = G.adj u v
  -- No edges cross directly between unrooted halves `V₁` and `V₂`.
  no_cross : ∀ u v : Fin V, isTheta u = false → isTheta v = false → side u ≠ side v →
    G.adj u v = false

/-- Every even-edge path `edgePath (2 * k)` (`k ≥ 1`, including `P_2` and `P_4`) admits a
canonical nontrivial `H²` gluing at its midpoint vertex `k`. -/
theorem edgePath_even_has_h2_gluing (k : Nat) (hk : 1 ≤ k) :
    ∃ (isTheta : Fin (2 * k + 1) → Bool) (side : Fin (2 * k + 1) → Fin 2)
      (swap : Fin (2 * k + 1) → Fin (2 * k + 1)),
      Nonempty (IsNontrivialH2Gluing (edgePath (2 * k)) isTheta side swap) := by
  let isTheta : Fin (2 * k + 1) → Bool := fun v => decide (v.val = k)
  let side : Fin (2 * k + 1) → Fin 2 := fun v => if v.val < k then 0 else 1
  let swap : Fin (2 * k + 1) → Fin (2 * k + 1) := fun v => ⟨2 * k - v.val, by omega⟩
  refine ⟨isTheta, side, swap, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
    · simp only [isTheta, decide_eq_false_iff_not]
      omega
    · simp only [side]
      change (if 0 < k then (0 : Fin 2) else 1) = 0
      split_ifs <;> first | rfl | omega
  · intro v hv
    have hvk : v.val = k := of_decide_eq_true hv
    ext; simp [swap, hvk]; omega
  · intro v
    ext; simp [swap]; omega
  · intro v hv
    have hne : v.val ≠ k := by simpa [isTheta] using hv
    refine ⟨?_, ?_⟩
    · simp only [isTheta, swap, decide_eq_false_iff_not]
      omega
    · by_cases hlt : v.val < k
      · have hgt : ¬ (2 * k - v.val < k) := by omega
        simp [side, swap, hlt, hgt]
      · have hlt2 : 2 * k - v.val < k := by omega
        simp [side, swap, hlt, hlt2]
  · intro u v
    simp only [edgePath, swap]
    have hiff : ((2 * k - u.val) + 1 = 2 * k - v.val ∨ (2 * k - v.val) + 1 = 2 * k - u.val) ↔
        (u.val + 1 = v.val ∨ v.val + 1 = u.val) := by
      omega
    exact decide_eq_decide.mpr hiff
  · intro u v hu hv hside
    have huk : u.val ≠ k := by simpa [isTheta] using hu
    have hvk : v.val ≠ k := by simpa [isTheta] using hv
    simp only [edgePath, decide_eq_false_iff_not]
    by_cases h1 : u.val < k <;> by_cases h2 : v.val < k
    · exfalso; apply hside; simp [side, h1, h2]
    · omega
    · omega
    · exfalso; apply hside; simp [side, h1, h2]

/-- In `edgePath m`, endpoint `0` cannot be mapped by an automorphism involution `swap` to an
interior vertex `y` (`0 < y < m`). -/
private theorem edgePath_swap_endpoint_zero {m : Nat} (_hm : 1 ≤ m)
    (swap : Fin (m + 1) → Fin (m + 1)) (hinvol : ∀ x, swap (swap x) = x)
    (haut : ∀ u v, (edgePath m).adj (swap u) (swap v) = (edgePath m).adj u v)
    {x : Fin (m + 1)} (hx0 : x.val = 0) :
    (swap x).val = 0 ∨ (swap x).val = m := by
  by_contra hmid
  have hlt0 : 0 < (swap x).val := Nat.pos_of_ne_zero fun h => hmid (Or.inl h)
  have hltm : (swap x).val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (swap x).isLt)
    fun h => hmid (Or.inr h)
  let yL : Fin (m + 1) := ⟨(swap x).val - 1, by omega⟩
  let yR : Fin (m + 1) := ⟨(swap x).val + 1, by omega⟩
  have hy_ne : yL ≠ yR := fun h => by
    have := congrArg Fin.val h
    simp [yL, yR] at this
  have hadjL : (edgePath m).adj (swap x) yL = true := by
    simp [edgePath, yL]; omega
  have hadjR : (edgePath m).adj (swap x) yR = true := by
    simp [edgePath, yR]
  have hpreL : (edgePath m).adj x (swap yL) = true := by
    have h1 := haut x (swap yL)
    rw [hinvol yL] at h1
    exact h1.symm.trans hadjL
  have hpreR : (edgePath m).adj x (swap yR) = true := by
    have h1 := haut x (swap yR)
    rw [hinvol yR] at h1
    exact h1.symm.trans hadjR
  have hsL : (swap yL).val = 1 := by
    simp only [edgePath, decide_eq_true_eq] at hpreL
    omega
  have hsR : (swap yR).val = 1 := by
    simp only [edgePath, decide_eq_true_eq] at hpreR
    omega
  have hsy_eq : swap yL = swap yR := Fin.ext (hsL.trans hsR.symm)
  have heq : yL = yR := by
    calc
      yL = swap (swap yL) := (hinvol yL).symm
      _ = swap (swap yR) := congrArg swap hsy_eq
      _ = yR := hinvol yR
  exact hy_ne heq

/-- Endpoint `m` cannot be mapped by an automorphism involution `swap` to an interior vertex `y`
(`0 < y < m`). -/
private theorem edgePath_swap_endpoint_last {m : Nat} (hm : 1 ≤ m)
    (swap : Fin (m + 1) → Fin (m + 1)) (hinvol : ∀ x, swap (swap x) = x)
    (haut : ∀ u v, (edgePath m).adj (swap u) (swap v) = (edgePath m).adj u v)
    {x : Fin (m + 1)} (hxm : x.val = m) :
    (swap x).val = 0 ∨ (swap x).val = m := by
  by_contra hmid
  have hlt0 : 0 < (swap x).val := Nat.pos_of_ne_zero fun h => hmid (Or.inl h)
  have hltm : (swap x).val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (swap x).isLt)
    fun h => hmid (Or.inr h)
  let yL : Fin (m + 1) := ⟨(swap x).val - 1, by omega⟩
  let yR : Fin (m + 1) := ⟨(swap x).val + 1, by omega⟩
  have hy_ne : yL ≠ yR := fun h => by
    have := congrArg Fin.val h
    simp [yL, yR] at this
  have hadjL : (edgePath m).adj (swap x) yL = true := by
    simp [edgePath, yL]; omega
  have hadjR : (edgePath m).adj (swap x) yR = true := by
    simp [edgePath, yR]
  have hpreL : (edgePath m).adj x (swap yL) = true := by
    have h1 := haut x (swap yL)
    rw [hinvol yL] at h1
    exact h1.symm.trans hadjL
  have hpreR : (edgePath m).adj x (swap yR) = true := by
    have h1 := haut x (swap yR)
    rw [hinvol yR] at h1
    exact h1.symm.trans hadjR
  have hsL : (swap yL).val = m - 1 := by
    simp only [edgePath, decide_eq_true_eq] at hpreL
    omega
  have hsR : (swap yR).val = m - 1 := by
    simp only [edgePath, decide_eq_true_eq] at hpreR
    omega
  have hsy_eq : swap yL = swap yR := Fin.ext (hsL.trans hsR.symm)
  have heq : yL = yR := by
    calc
      yL = swap (swap yL) := (hinvol yL).symm
      _ = swap (swap yR) := congrArg swap hsy_eq
      _ = yR := hinvol yR
  exact hy_ne heq

/-- **Odd-Path Zero-`H²`-Gluing Theorem (`BRST '20`):** Every odd-edge path `edgePath (2 * k + 1)`
(`k ≥ 1`, starting already at `P_3` and covering `P_5` and all longer odd paths) admits ZERO
nontrivial `H²` gluings. -/
theorem edgePath_odd_no_h2_gluing (k : Nat) (hk : 1 ≤ k)
    (isTheta : Fin (2 * k + 2) → Bool) (side : Fin (2 * k + 2) → Fin 2)
    (swap : Fin (2 * k + 2) → Fin (2 * k + 2))
    (h : IsNontrivialH2Gluing (edgePath (2 * k + 1)) isTheta side swap) : False := by
  let m := 2 * k + 1
  have hm : 1 ≤ m := by omega
  rcases h.hasV1 with ⟨v₀, hv₀_t, _⟩
  let v₁ := swap v₀
  have hv₁_t : isTheta v₁ = false := (h.swap_side v₀ hv₀_t).1
  have hv₁_s : side v₁ ≠ side v₀ := (h.swap_side v₀ hv₀_t).2
  have hstep_adj : ∀ a b : Fin (m + 1), a.val < b.val →
      isTheta a = false → isTheta b = false → side a ≠ side b →
      ∃ w : Fin (m + 1), isTheta w = true ∧
        ∃ u : Fin (m + 1), isTheta u = false ∧ (edgePath m).adj w u = true := by
    intro a b hlt hat hbt hne
    have hwalk : ∀ d : Nat, ∀ (hd : a.val + d ≤ b.val),
        (∃ i : Nat, ∃ (hi : i ≤ d),
          isTheta ⟨a.val + i, by omega⟩ = true ∧
          ∃ u : Fin (m + 1), isTheta u = false ∧
            (edgePath m).adj ⟨a.val + i, by omega⟩ u = true) ∨
        (isTheta ⟨a.val + d, by omega⟩ = false ∧ side ⟨a.val + d, by omega⟩ = side a) := by
      intro d
      induction d with
      | zero =>
          intro hd
          right
          have ha0 : (⟨a.val + 0, by omega⟩ : Fin (m + 1)) = a := by ext; simp
          rw [ha0]
          exact ⟨hat, rfl⟩
      | succ d ih =>
          intro hd
          rcases ih (by omega) with hfound | ⟨hprev_t, hprev_s⟩
          · left
            rcases hfound with ⟨i, hi, hw⟩
            exact ⟨i, Nat.le_succ_of_le hi, hw⟩
          · let prev : Fin (m + 1) := ⟨a.val + d, by omega⟩
            let curr : Fin (m + 1) := ⟨a.val + (d + 1), by omega⟩
            cases hc_t : isTheta curr with
            | true =>
                left
                refine ⟨d + 1, Nat.le_refl _, hc_t, prev, hprev_t, ?_⟩
                simp only [edgePath, decide_eq_true_eq]
                right
                simp [prev, curr, Nat.add_assoc]
            | false =>
                right
                refine ⟨rfl, ?_⟩
                by_contra hdiff
                have hno := h.no_cross prev curr hprev_t hc_t
                  (by rw [hprev_s]; exact fun e => hdiff e.symm)
                have hadj : (edgePath m).adj prev curr = true := by
                  simp [edgePath, prev, curr, Nat.add_assoc]
                rw [hadj] at hno
                cases hno
    rcases hwalk (b.val - a.val) (by omega) with ⟨i, _, hw, u, hu, hadj⟩ | ⟨_, hs_eq⟩
    · exact ⟨⟨a.val + i, by omega⟩, hw, u, hu, hadj⟩
    · exfalso
      apply hne
      have hb_eq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (m + 1)) = b := by
        ext; simp; omega
      rw [hb_eq] at hs_eq
      exact hs_eq.symm
  have hv_ne : v₀.val ≠ v₁.val := fun he => hv₁_s (congrArg side (Fin.ext he.symm))
  have hex_wu : ∃ w : Fin (m + 1), isTheta w = true ∧
      ∃ u : Fin (m + 1), isTheta u = false ∧ (edgePath m).adj w u = true := by
    rcases Nat.lt_or_gt_of_ne hv_ne with hlt | hgt
    · exact hstep_adj v₀ v₁ hlt hv₀_t hv₁_t (fun e => hv₁_s e.symm)
    · exact hstep_adj v₁ v₀ hgt hv₁_t hv₀_t hv₁_s
  rcases hex_wu with ⟨w, hw_t, u, hu_t, hwu⟩
  let u' := swap u
  have hu'_ne : u ≠ u' := fun e => (h.swap_side u hu_t).2 (congrArg side e.symm)
  have hwu' : (edgePath m).adj w u' = true := by
    have hs := h.swap_aut w u
    rw [h.swap_theta w hw_t] at hs
    exact hs.trans hwu
  have hwu_idx : u.val + 1 = w.val ∨ w.val + 1 = u.val :=
    or_comm.mp (by simpa [edgePath] using hwu)
  have hwu'_idx : u'.val + 1 = w.val ∨ w.val + 1 = u'.val :=
    or_comm.mp (by simpa [edgePath] using hwu')
  have hw_pos : 0 < w.val ∧ w.val < m := by
    have hne_idx : u.val ≠ u'.val := fun e => hu'_ne (Fin.ext e)
    omega
  let wL : Fin (m + 1) := ⟨w.val - 1, by omega⟩
  let wR : Fin (m + 1) := ⟨w.val + 1, by omega⟩
  have hswap_LR : swap wL = wR ∧ swap wR = wL := by
    have hu_cases : u = wL ∨ u = wR := by
      rcases hwu_idx with h1 | h2
      · left; ext; simp [wL]; omega
      · right; ext; simp [wR]; omega
    have hu'_cases : u' = wL ∨ u' = wR := by
      rcases hwu'_idx with h1 | h2
      · left; ext; simp [wL]; omega
      · right; ext; simp [wR]; omega
    rcases hu_cases with rfl | rfl <;> rcases hu'_cases with h1 | h2
    · exact absurd h1.symm hu'_ne
    · exact ⟨h2, by rw [← h2]; exact h.swap_invol wL⟩
    · exact ⟨by rw [← h1]; exact h.swap_invol wR, h1⟩
    · exact absurd h2.symm hu'_ne
  have hmirror : ∀ j : Nat, ∀ (hjL : j ≤ w.val) (hjR : j ≤ m - w.val),
      swap ⟨w.val - j, by omega⟩ = ⟨w.val + j, by omega⟩ := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
        intro hjL hjR
        match j with
        | 0 =>
            have hw_eq : (⟨w.val - 0, by omega⟩ : Fin (m + 1)) = w := by ext; simp
            have hw_eq2 : (⟨w.val + 0, by omega⟩ : Fin (m + 1)) = w := by ext; simp
            rw [hw_eq, hw_eq2]
            exact h.swap_theta w hw_t
        | 1 => exact hswap_LR.1
        | j0 + 2 =>
            let a_cur : Fin (m + 1) := ⟨w.val - (j0 + 2), by omega⟩
            let a_prev : Fin (m + 1) := ⟨w.val - (j0 + 1), by omega⟩
            let a_prev2 : Fin (m + 1) := ⟨w.val - j0, by omega⟩
            let b_cur : Fin (m + 1) := ⟨w.val + (j0 + 2), by omega⟩
            let b_prev : Fin (m + 1) := ⟨w.val + (j0 + 1), by omega⟩
            let b_prev2 : Fin (m + 1) := ⟨w.val + j0, by omega⟩
            have hp1 : swap a_prev = b_prev := ih (j0 + 1) (by omega) (by omega) (by omega)
            have hp2 : swap a_prev2 = b_prev2 := ih j0 (by omega) (by omega) (by omega)
            have hadj_a : (edgePath m).adj a_prev a_cur = true := by
              simp [edgePath, a_prev, a_cur]; omega
            have hadj_sw : (edgePath m).adj b_prev (swap a_cur) = true := by
              have ha := h.swap_aut a_prev a_cur
              change (edgePath m).adj (swap a_prev) (swap a_cur) = (edgePath m).adj a_prev a_cur at ha
              rw [hp1] at ha
              exact ha.trans hadj_a
            have hnbrs : (swap a_cur).val + 1 = b_prev.val ∨ b_prev.val + 1 = (swap a_cur).val :=
              or_comm.mp (by simpa [edgePath] using hadj_sw)
            have hne_prev2 : swap a_cur ≠ b_prev2 := by
              intro heq
              have he2 : a_cur = a_prev2 := by
                calc
                  a_cur = swap (swap a_cur) := (h.swap_invol a_cur).symm
                  _ = swap b_prev2 := congrArg swap heq
                  _ = swap (swap a_prev2) := congrArg swap hp2.symm
                  _ = a_prev2 := h.swap_invol a_prev2
              have hv := congrArg Fin.val he2
              simp [a_cur, a_prev2] at hv
              omega
            have hne_val : (swap a_cur).val ≠ b_prev2.val := fun e => hne_prev2 (Fin.ext e)
            have hb_val : (swap a_cur).val = b_cur.val := by
              simp only [b_prev, b_prev2, b_cur] at hnbrs hne_val ⊢
              omega
            exact Fin.ext hb_val
  let jmin := min w.val (m - w.val)
  have hj_pos : 1 ≤ jmin := Nat.le_min.mpr ⟨hw_pos.1, by omega⟩
  have hsw_min := hmirror jmin (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  by_cases hLw : w.val ≤ m - w.val
  · have hj_eq : jmin = w.val := Nat.min_eq_left hLw
    have hx0 : (⟨w.val - jmin, by omega⟩ : Fin (m + 1)).val = 0 := by simp [hj_eq]
    have hend := edgePath_swap_endpoint_zero hm swap h.swap_invol h.swap_aut hx0
    rw [hsw_min] at hend
    have hw_val : w.val + jmin = m := by
      rcases hend with h0 | hm_eq
      · simp at h0; omega
      · exact hm_eq
    have heven : 2 * w.val = m := by omega
    omega
  · have hRw : m - w.val < w.val := Nat.lt_of_not_le hLw
    have hj_eq : jmin = m - w.val := Nat.min_eq_right (le_of_lt hRw)
    have hsw_rev : swap ⟨w.val + jmin, by omega⟩ = ⟨w.val - jmin, by omega⟩ := by
      rw [← hsw_min]; exact h.swap_invol _
    have hxm : (⟨w.val + jmin, by omega⟩ : Fin (m + 1)).val = m := by simp [hj_eq]; omega
    have hend := edgePath_swap_endpoint_last hm swap h.swap_invol h.swap_aut hxm
    rw [hsw_rev] at hend
    have hw_val : w.val - jmin = 0 := by
      rcases hend with h0 | hm_eq
      · exact h0
      · simp at hm_eq; omega
    have heven : 2 * w.val = m := by omega
    omega

/-- Depth-`V` pruned recursive search for candidate nontrivial `H²` splits `(θ, V₁, V₂)` in `G`.
Prunes immediately on imbalance (`|V₁| > |V₂| + |rest|`) and crossing edges `V₁ - V₂`, and checks
`(deg_in_half, N ∩ θ)` signature matching at leaves. -/
def hasCandidateH2SplitRec {V : Nat} (G : SimpleFiniteGraph V) :
    List (Fin V) → List (Fin V) → List (Fin V) → List (Fin V) → Bool
  | [], th, v1, v2 =>
      !v1.isEmpty && decide (v1.length = v2.length) &&
        let sigMatch (u v : Fin V) : Bool :=
          let d1 := (v1.filter fun w => G.adj u w).length
          let d2 := (v2.filter fun w => G.adj v w).length
          decide (d1 = d2) && th.all fun t => decide (G.adj u t = G.adj v t)
        v1.all (fun u => v2.any fun v => sigMatch u v) &&
          v2.all (fun v => v1.any fun u => sigMatch u v)
  | x :: rest, th, v1, v2 =>
      if v1.length > v2.length + rest.length + 1 ||
         v2.length > v1.length + rest.length + 1 then false
      else
        hasCandidateH2SplitRec G rest (x :: th) v1 v2 ||
        (if v2.any (G.adj x) then false else hasCandidateH2SplitRec G rest th (x :: v1) v2) ||
        (if v1.any (G.adj x) then false else hasCandidateH2SplitRec G rest th v1 (x :: v2))

/-- Top-level computable candidate `H²` split filter on `SimpleFiniteGraph V`. -/
def hasCandidateH2SplitBool {V : Nat} (G : SimpleFiniteGraph V) : Bool :=
  hasCandidateH2SplitRec G (List.finRange V) [] [] []

/-- Clean direct proof of `hasCandidateH2SplitBool_of_h2_gluing` via `hasCandidateH2SplitRec`. -/
theorem hasCandidateH2SplitBool_of_h2_gluing {V : Nat} (G : SimpleFiniteGraph V)
    {isTheta : Fin V → Bool} {side : Fin V → Fin 2} {swap : Fin V → Fin V}
    (h : IsNontrivialH2Gluing G isTheta side swap) : hasCandidateH2SplitBool G = true := by
  classical
  let allV := List.finRange V
  let theta_all := allV.filter isTheta
  let v1_all := allV.filter fun v => !isTheta v && decide (side v = 0)
  let v2_all := allV.filter fun v => !isTheta v && decide (side v = 1)
  have htheta_iff : ∀ v : Fin V, v ∈ theta_all ↔ isTheta v = true := fun v => by
    simp [theta_all, allV]
  have hv1_iff : ∀ v : Fin V, v ∈ v1_all ↔ isTheta v = false ∧ side v = 0 := fun v => by
    simp [v1_all, allV]
  have hv2_iff : ∀ v : Fin V, v ∈ v2_all ↔ isTheta v = false ∧ side v = 1 := fun v => by
    simp [v2_all, allV]
  have hv1_nd : v1_all.Nodup := (List.nodup_finRange V).filter _
  have hv2_nd : v2_all.Nodup := (List.nodup_finRange V).filter _
  have hswap_v1_v2 : ∀ u : Fin V, u ∈ v1_all ↔ swap u ∈ v2_all := by
    intro u
    rw [hv1_iff, hv2_iff]
    constructor
    · rintro ⟨hu_t, hu_s⟩
      have hs := h.swap_side u hu_t
      refine ⟨hs.1, ?_⟩
      by_cases hss : side (swap u) = 0
      · exfalso; exact hs.2 (hss.trans hu_s.symm)
      · exact Fin.ext (by
          have hlt := (side (swap u)).isLt
          have hnz : (side (swap u)).val ≠ 0 := fun e => hss (Fin.ext e)
          omega)
    · rintro ⟨hsu_t, hsu_s⟩
      have hu_t : isTheta u = false := by
        cases hut : isTheta u with
        | false => rfl
        | true =>
            have := h.swap_theta u hut
            rw [this] at hsu_t
            rw [hut] at hsu_t
            cases hsu_t
      have hs := h.swap_side u hu_t
      refine ⟨hu_t, ?_⟩
      by_cases hus : side u = 0
      · exact hus
      · exfalso
        have hus1 : side u = 1 := Fin.ext (by
          have hlt := (side u).isLt
          have hnz : (side u).val ≠ 0 := fun e => hus (Fin.ext e)
          omega)
        exact hs.2 (hsu_s.trans hus1.symm)
  have hlen_all : v1_all.length = v2_all.length := by
    have hnd_map : (v1_all.map swap).Nodup := hv1_nd.map fun a b hab => by
      have := congrArg swap hab
      simpa [h.swap_invol] using this
    have hperm : List.Perm (v1_all.map swap) v2_all :=
      (List.perm_ext_iff_of_nodup hnd_map hv2_nd).mpr fun x => by
        simp only [List.mem_map]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact (hswap_v1_v2 u).mp hu
        · intro hx
          refine ⟨swap x, ?_, h.swap_invol x⟩
          rw [hswap_v1_v2, h.swap_invol]
          exact hx
    simpa [List.length_map] using hperm.length_eq
  have hv1_pos : 0 < v1_all.length := by
    rcases h.hasV1 with ⟨w, hwt, hws⟩
    exact List.length_pos_of_mem ((hv1_iff w).mpr ⟨hwt, hws⟩)
  -- Track remaining elements cleanly as `rest ++ th ++ v1 ++ v2` having exact cover and `Nodup`.
  have hrec : ∀ (rest th v1 v2 : List (Fin V)),
      rest.Nodup → th.Nodup → v1.Nodup → v2.Nodup →
      (∀ x ∈ rest, x ∉ th ∧ x ∉ v1 ∧ x ∉ v2) →
      (∀ t ∈ th, isTheta t = true) →
      (∀ u ∈ v1, isTheta u = false ∧ side u = 0) →
      (∀ v ∈ v2, isTheta v = false ∧ side v = 1) →
      (∀ x : Fin V, x ∈ rest ∨ x ∈ th ∨ x ∈ v1 ∨ x ∈ v2) →
      hasCandidateH2SplitRec G rest th v1 v2 = true := by
    intro rest
    induction rest with
    | nil =>
        intro th v1 v2 _ _ hnd1 hnd2 _ hth hv1 hv2 hcov
        have hv1_eq : ∀ u : Fin V, u ∈ v1 ↔ u ∈ v1_all := fun u => by
          rw [hv1_iff]
          refine ⟨hv1 u, fun hu => ?_⟩
          rcases hcov u with hr | ht | h1 | h2
          · cases hr
          · rw [hth u ht] at hu; cases hu.1
          · exact h1
          · rw [(hv2 u h2).2] at hu; cases hu.2
        have hv2_eq : ∀ v : Fin V, v ∈ v2 ↔ v ∈ v2_all := fun v => by
          rw [hv2_iff]
          refine ⟨hv2 v, fun hv => ?_⟩
          rcases hcov v with hr | ht | h1 | h2
          · cases hr
          · rw [hth v ht] at hv; cases hv.1
          · rw [(hv1 v h1).2] at hv; cases hv.2
          · exact h2
        have hperm1 : List.Perm v1 v1_all := (List.perm_ext_iff_of_nodup hnd1 hv1_nd).mpr hv1_eq
        have hperm2 : List.Perm v2 v2_all := (List.perm_ext_iff_of_nodup hnd2 hv2_nd).mpr hv2_eq
        have hlen12 : v1.length = v2.length :=
          hperm1.length_eq.trans (hlen_all.trans hperm2.length_eq.symm)
        have hv1_ne : v1.isEmpty = false := by
          have hp : 0 < v1.length := hperm1.length_eq ▸ hv1_pos
          cases hv1_c : v1 with
          | nil => simp [hv1_c] at hp
          | cons _ _ => rfl
        have hsig_swap : ∀ u ∈ v1,
            (decide ((v1.filter fun w => G.adj u w).length =
                (v2.filter fun w => G.adj (swap u) w).length) &&
              th.all fun t => decide (G.adj u t = G.adj (swap u) t)) = true := by
          intro u hu
          rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
          constructor
          · have hnd_map : (v1.map swap).Nodup := hnd1.map fun a b hab => by
              have := congrArg swap hab
              simpa [h.swap_invol] using this
            have hperm : List.Perm ((v1.map swap).filter fun w => G.adj (swap u) w)
                (v2.filter fun w => G.adj (swap u) w) :=
              (List.perm_ext_iff_of_nodup (hnd_map.filter _) (hnd2.filter _)).mpr fun x => by
                simp only [List.mem_filter, List.mem_map]
                constructor
                · rintro ⟨⟨w, hw, rfl⟩, hadj⟩
                  exact ⟨(hv2_eq (swap w)).mpr ((hswap_v1_v2 w).mp ((hv1_eq w).mp hw)), hadj⟩
                · rintro ⟨hx, hadj⟩
                  exact ⟨⟨swap x, (hv1_eq (swap x)).mpr
                    ((hswap_v1_v2 (swap x)).mpr (by simpa [h.swap_invol] using (hv2_eq x).mp hx)),
                    h.swap_invol x⟩, hadj⟩
            have hfil_map : ((v1.map swap).filter fun w => G.adj (swap u) w).length =
                (v1.filter fun w => G.adj u w).length := by
              rw [List.filter_map, List.length_map]
              congr 1
              refine List.filter_congr fun w _ => ?_
              exact h.swap_aut u w
            rw [← hfil_map, hperm.length_eq]
          · intro t ht
            rw [decide_eq_true_eq]
            have hts : swap t = t := h.swap_theta t (hth t ht)
            have ha := h.swap_aut u t
            rw [hts] at ha
            exact ha.symm
        dsimp only [hasCandidateH2SplitRec]
        simp only [hv1_ne, Bool.not_false, hlen12, decide_true, Bool.true_and, Bool.and_eq_true,
          List.all_eq_true, List.any_eq_true]
        refine ⟨fun u hu => ⟨swap u, (hv2_eq (swap u)).mpr ((hswap_v1_v2 u).mp ((hv1_eq u).mp hu)),
            ?_⟩, ?_⟩
        · have hss := hsig_swap u hu
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hss ⊢
          exact hss
        · intro v hv
          have hsw_v : swap v ∈ v1 := (hv1_eq (swap v)).mpr
            ((hswap_v1_v2 (swap v)).mpr (by simpa [h.swap_invol] using (hv2_eq v).mp hv))
          have hs := hsig_swap (swap v) hsw_v
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, h.swap_invol] at hs ⊢
          exact ⟨swap v, hsw_v, hs⟩
    | cons x rest ih =>
        intro th v1 v2 hndr hndt hnd1 hnd2 hdisj hth hv1 hv2 hcov
        have hnd_r : x ∉ rest ∧ rest.Nodup := List.nodup_cons.mp hndr
        have hx_disj := hdisj x List.mem_cons_self
        have hdisj_rest : ∀ y ∈ rest, y ∉ th ∧ y ∉ v1 ∧ y ∉ v2 :=
          fun y hy => hdisj y (List.mem_cons_of_mem _ hy)
        -- First show size balance invariant holds so pruning does not reject `(x :: rest, th, v1, v2)`.
        have hbal : (v1.length > v2.length + rest.length + 1 ||
            v2.length > v1.length + rest.length + 1) = false := by
          have hsub1 : v1.length ≤ v2.length + (rest.length + 1) := by
            have hv1_sub : v1.toFinset ⊆ v1_all.toFinset := by
              intro u hu
              rw [List.mem_toFinset] at hu ⊢
              exact (hv1_iff u).mpr (hv1 u hu)
            have hv2_cov : v2_all.toFinset ⊆ v2.toFinset ∪ (x :: rest).toFinset := by
              intro w hw
              rw [List.mem_toFinset, hv2_iff] at hw
              rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
              rcases hcov w with hxr | ht | h1 | h2
              · right; exact hxr
              · rw [hth w ht] at hw; cases hw.1
              · rw [(hv1 w h1).2] at hw; cases hw.2
              · left; exact h2
            calc
              v1.length = v1.toFinset.card := (List.toFinset_card_of_nodup hnd1).symm
              _ ≤ v1_all.toFinset.card := Finset.card_le_card hv1_sub
              _ = v1_all.length := List.toFinset_card_of_nodup hv1_nd
              _ = v2_all.length := hlen_all
              _ = v2_all.toFinset.card := (List.toFinset_card_of_nodup hv2_nd).symm
              _ ≤ (v2.toFinset ∪ (x :: rest).toFinset).card := Finset.card_le_card hv2_cov
              _ ≤ v2.toFinset.card + (x :: rest).toFinset.card := Finset.card_union_le _ _
              _ ≤ v2.length + (x :: rest).length :=
                  Nat.add_le_add (List.toFinset_card_le v2) (List.toFinset_card_le (x :: rest))
              _ = v2.length + (rest.length + 1) := by simp
          have hsub2 : v2.length ≤ v1.length + (rest.length + 1) := by
            have hv2_sub : v2.toFinset ⊆ v2_all.toFinset := by
              intro v hv
              rw [List.mem_toFinset] at hv ⊢
              exact (hv2_iff v).mpr (hv2 v hv)
            have hv1_cov : v1_all.toFinset ⊆ v1.toFinset ∪ (x :: rest).toFinset := by
              intro w hw
              rw [List.mem_toFinset, hv1_iff] at hw
              rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
              rcases hcov w with hxr | ht | h1 | h2
              · right; exact hxr
              · rw [hth w ht] at hw; cases hw.1
              · left; exact h1
              · rw [(hv2 w h2).2] at hw; cases hw.2
            calc
              v2.length = v2.toFinset.card := (List.toFinset_card_of_nodup hnd2).symm
              _ ≤ v2_all.toFinset.card := Finset.card_le_card hv2_sub
              _ = v2_all.length := List.toFinset_card_of_nodup hv2_nd
              _ = v1_all.length := hlen_all.symm
              _ = v1_all.toFinset.card := (List.toFinset_card_of_nodup hv1_nd).symm
              _ ≤ (v1.toFinset ∪ (x :: rest).toFinset).card := Finset.card_le_card hv1_cov
              _ ≤ v1.toFinset.card + (x :: rest).toFinset.card := Finset.card_union_le _ _
              _ ≤ v1.length + (x :: rest).length :=
                  Nat.add_le_add (List.toFinset_card_le v1) (List.toFinset_card_le (x :: rest))
              _ = v1.length + (rest.length + 1) := by simp
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
          constructor <;> omega
        dsimp only [hasCandidateH2SplitRec]
        rw [hbal]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hdisj_sub : ∀ y ∈ rest, y ≠ x ∧ y ∉ th ∧ y ∉ v1 ∧ y ∉ v2 :=
          fun y hy => ⟨fun e => hnd_r.1 (e ▸ hy), hdisj_rest y hy⟩
        cases hxt : isTheta x with
        | true =>
            have ih1 : hasCandidateH2SplitRec G rest (x :: th) v1 v2 = true := by
              refine ih (x :: th) v1 v2 hnd_r.2 (List.nodup_cons.mpr ⟨hx_disj.1, hndt⟩) hnd1 hnd2
                (fun y hy => ⟨fun hm => ?_, (hdisj_sub y hy).2.2.1, (hdisj_sub y hy).2.2.2⟩)
                (fun t ht => ?_) hv1 hv2 (fun y => ?_)
              · rcases List.mem_cons.mp hm with rfl | hm'
                · exact (hdisj_sub y hy).1 rfl
                · exact (hdisj_sub y hy).2.1 hm'
              · rcases List.mem_cons.mp ht with rfl | ht'
                · exact hxt
                · exact hth t ht'
              · rcases hcov y with hyr | hyt | hy1 | hy2
                · rcases List.mem_cons.mp hyr with rfl | hyr'
                  · right; left; exact List.mem_cons_self
                  · left; exact hyr'
                · right; left; exact List.mem_cons_of_mem _ hyt
                · right; right; left; exact hy1
                · right; right; right; exact hy2
            simp [ih1]
        | false =>
            by_cases hxs : side x = 0
            · have hno2 : v2.any (G.adj x) = false := by
                rw [List.any_eq_false]
                intro v hv
                rw [h.no_cross x v hxt (hv2 v hv).1 (by rw [hxs, (hv2 v hv).2]; decide)]
                decide
              have ih2 : hasCandidateH2SplitRec G rest th (x :: v1) v2 = true := by
                refine ih th (x :: v1) v2 hnd_r.2 hndt (List.nodup_cons.mpr ⟨hx_disj.2.1, hnd1⟩) hnd2
                  (fun y hy => ⟨(hdisj_sub y hy).2.1, fun hm => ?_, (hdisj_sub y hy).2.2.2⟩)
                  hth (fun u hu => ?_) hv2 (fun y => ?_)
                · rcases List.mem_cons.mp hm with rfl | hm'
                  · exact (hdisj_sub y hy).1 rfl
                  · exact (hdisj_sub y hy).2.2.1 hm'
                · rcases List.mem_cons.mp hu with rfl | hu'
                  · exact ⟨hxt, hxs⟩
                  · exact hv1 u hu'
                · rcases hcov y with hyr | hyt | hy1 | hy2
                  · rcases List.mem_cons.mp hyr with rfl | hyr'
                    · right; right; left; exact List.mem_cons_self
                    · left; exact hyr'
                  · right; left; exact hyt
                  · right; right; left; exact List.mem_cons_of_mem _ hy1
                  · right; right; right; exact hy2
              simp [hno2, ih2]
            · have hxs1 : side x = 1 := Fin.ext (by
                have hlt := (side x).isLt
                have hnz : (side x).val ≠ 0 := fun e => hxs (Fin.ext e)
                omega)
              have hno1 : v1.any (G.adj x) = false := by
                rw [List.any_eq_false]
                intro u hu
                rw [h.no_cross x u hxt (hv1 u hu).1 (by rw [hxs1, (hv1 u hu).2]; decide)]
                decide
              have ih3 : hasCandidateH2SplitRec G rest th v1 (x :: v2) = true := by
                refine ih th v1 (x :: v2) hnd_r.2 hndt hnd1 (List.nodup_cons.mpr ⟨hx_disj.2.2, hnd2⟩)
                  (fun y hy => ⟨(hdisj_sub y hy).2.1, (hdisj_sub y hy).2.2.1, fun hm => ?_⟩)
                  hth hv1 (fun v hv => ?_) (fun y => ?_)
                · rcases List.mem_cons.mp hm with rfl | hm'
                  · exact (hdisj_sub y hy).1 rfl
                  · exact (hdisj_sub y hy).2.2.2 hm'
                · rcases List.mem_cons.mp hv with rfl | hv'
                  · exact ⟨hxt, hxs1⟩
                  · exact hv2 v hv'
                · rcases hcov y with hyr | hyt | hy1 | hy2
                  · rcases List.mem_cons.mp hyr with rfl | hyr'
                    · right; right; right; exact List.mem_cons_self
                    · left; exact hyr'
                  · right; left; exact hyt
                  · right; right; left; exact hy1
                  · right; right; right; exact List.mem_cons_of_mem _ hy2
              simp [hno1, ih3]
  exact hrec (List.finRange V) [] [] [] (List.nodup_finRange V) List.nodup_nil List.nodup_nil
    List.nodup_nil (fun _ _ => ⟨by simp, by simp, by simp⟩) (fun _ h => by cases h)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun x => Or.inl (List.mem_finRange x))

/-- Choice-free `decide` witness separating `edgePath 2` (which admits a candidate `H²` split)
from `edgePath 3`, `edgePath 5`, and `k55MinusC10` (all of which fail the candidate split test). -/
theorem edgePath_gluing_contrast_witness :
    hasCandidateH2SplitBool (edgePath 2) = true ∧
    hasCandidateH2SplitBool (edgePath 3) = false ∧
    hasCandidateH2SplitBool (edgePath 5) = false ∧
    hasCandidateH2SplitBool k55MinusC10 = false := by
  decide

/-- `K_{5,5} \setminus C_{10}` (`k55MinusC10`) admits no nontrivial `H²` gluing. -/
theorem k55MinusC10_no_h2_gluing
    (isTheta : Fin 10 → Bool) (side : Fin 10 → Fin 2) (swap : Fin 10 → Fin 10) :
    ¬ IsNontrivialH2Gluing k55MinusC10 isTheta side swap := by
  intro h
  have ht := hasCandidateH2SplitBool_of_h2_gluing k55MinusC10 h
  have hf := edgePath_gluing_contrast_witness.2.2.2
  rw [hf] at ht
  cases ht

/-! ## Section 3: Graphon `(1 + SoS)SoS` Non-Completeness and Odd-Edge Parity Obstruction -/

/-- Row average (fractional degree) `d_W(x) = N⁻¹ ∑_y W(x, y)` of a `StepGraphon N`. -/
def StepGraphon.rowAvg {N : Nat} (W : StepGraphon N) (x : Fin N) : ℚ :=
  ((N : ℚ))⁻¹ * ∑ y : Fin N, W.w x y

/-- Helper: sum over `Fin 2 → α` as nested double sum over `α`. -/
private theorem sum_fin2_eq {α : Type*} [Fintype α] [DecidableEq α] (f : α → α → ℚ) :
    (∑ φ : Fin 2 → α, f (φ 0) (φ 1)) = ∑ x : α, ∑ y : α, f x y := by
  let e : (α × α) ≃ (Fin 2 → α) :=
    { toFun := fun p i => if i = 0 then p.1 else p.2
      invFun := fun φ => (φ 0, φ 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun φ => by ext i; fin_cases i <;> rfl }
  calc
    (∑ φ : Fin 2 → α, f (φ 0) (φ 1))
        = ∑ p : α × α, f ((e p) 0) ((e p) 1) := (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    _ = ∑ p : α × α, f p.1 p.2 := rfl
    _ = ∑ x : α, ∑ y : α, f x y := Fintype.sum_prod_type _

/-- Helper: sum over `Fin 3 → α` as nested triple sum over `α`. -/
private theorem sum_fin3_eq {α : Type*} [Fintype α] [DecidableEq α] (f : α → α → α → ℚ) :
    (∑ φ : Fin 3 → α, f (φ 0) (φ 1) (φ 2)) = ∑ x : α, ∑ y : α, ∑ z : α, f x y z := by
  let e : (α × α × α) ≃ (Fin 3 → α) :=
    { toFun := fun t i => if i = 0 then t.1 else if i = 1 then t.2.1 else t.2.2
      invFun := fun φ => (φ 0, φ 1, φ 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun φ => by ext i; fin_cases i <;> rfl }
  calc
    (∑ φ : Fin 3 → α, f (φ 0) (φ 1) (φ 2))
        = ∑ t : α × α × α, f ((e t) 0) ((e t) 1) ((e t) 2) :=
          (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    _ = ∑ t : α × α × α, f t.1 t.2.1 t.2.2 := rfl
    _ = ∑ x : α, ∑ p : α × α, f x p.1 p.2 := Fintype.sum_prod_type _
    _ = ∑ x : α, ∑ y : α, ∑ z : α, f x y z := by
          refine Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _

/-- Exact `SoS` degree-`2` identity for `P_2`: `t(P_2; W) - t(K_2; W)^2` equals the degree variance
`N⁻¹ ∑_x (d_W(x) - t(K_2; W))^2` on every `StepGraphon N` (`N ≥ 1`). -/
theorem p2_minus_k2_sq_sos {N : Nat} (hN : 0 < N) (W : StepGraphon N) :
    homDensity (edgePath 2) W - (homDensity k2Graph W) ^ 2 =
      ((N : ℚ))⁻¹ * ∑ x : Fin N, (W.rowAvg x - homDensity k2Graph W) ^ 2 := by
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hk2_edges : k2Graph.edgePairs = [(0, 1)] := by decide
  have hp2_edges : (edgePath 2).edgePairs = [(0, 1), (1, 2)] := by decide
  have hmu : homDensity k2Graph W = ((N : ℚ))⁻¹ * ∑ x : Fin N, W.rowAvg x := by
    unfold homDensity StepGraphon.rowAvg
    rw [hk2_edges]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [sum_fin2_eq (fun x y => W.w x y)]
    rw [← Finset.mul_sum]
    ring
  have hp2 : homDensity (edgePath 2) W = ((N : ℚ))⁻¹ * ∑ y : Fin N, (W.rowAvg y) ^ 2 := by
    unfold homDensity StepGraphon.rowAvg
    rw [hp2_edges]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [sum_fin3_eq (fun x y z => W.w x y * W.w y z)]
    have hswap : (∑ x : Fin N, ∑ y : Fin N, ∑ z : Fin N, W.w x y * W.w y z) =
        ∑ y : Fin N, (∑ x : Fin N, W.w y x) * (∑ z : Fin N, W.w y z) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      calc
        (∑ x : Fin N, ∑ z : Fin N, W.w x y * W.w y z)
            = ∑ x : Fin N, W.w y x * ∑ z : Fin N, W.w y z := by
              refine Finset.sum_congr rfl fun x _ => by rw [W.symm x y, ← Finset.mul_sum]
        _ = (∑ x : Fin N, W.w y x) * (∑ z : Fin N, W.w y z) := (Finset.sum_mul _ _ _).symm
    rw [hswap]
    have hsq : ∀ y : Fin N,
        (∑ x : Fin N, W.w y x) * (∑ z : Fin N, W.w y z) =
          (N : ℚ) ^ 2 * (((N : ℚ))⁻¹ * ∑ z : Fin N, W.w y z) ^ 2 := by
      intro y
      field_simp [hNq]
    have hsum_sq : (∑ y : Fin N, (∑ x : Fin N, W.w y x) * (∑ z : Fin N, W.w y z)) =
        (N : ℚ) ^ 2 * ∑ y : Fin N, (((N : ℚ))⁻¹ * ∑ z : Fin N, W.w y z) ^ 2 := by
      calc
        (∑ y : Fin N, (∑ x : Fin N, W.w y x) * (∑ z : Fin N, W.w y z))
            = ∑ y : Fin N, (N : ℚ) ^ 2 * (((N : ℚ))⁻¹ * ∑ z : Fin N, W.w y z) ^ 2 :=
              Finset.sum_congr rfl fun y _ => hsq y
        _ = (N : ℚ) ^ 2 * ∑ y : Fin N, (((N : ℚ))⁻¹ * ∑ z : Fin N, W.w y z) ^ 2 := by
              rw [← Finset.mul_sum]
    rw [hsum_sq]
    field_simp [hNq]
  have hsum_row : (∑ x : Fin N, W.rowAvg x) = (N : ℚ) * homDensity k2Graph W := by
    rw [hmu]
    field_simp [hNq]
  have hexp : (∑ x : Fin N, (W.rowAvg x - homDensity k2Graph W) ^ 2) =
      (∑ x : Fin N, (W.rowAvg x) ^ 2) - 2 * homDensity k2Graph W * (∑ x : Fin N, W.rowAvg x) +
        (N : ℚ) * (homDensity k2Graph W) ^ 2 := by
    calc
      (∑ x : Fin N, (W.rowAvg x - homDensity k2Graph W) ^ 2)
          = ∑ x : Fin N, ((W.rowAvg x) ^ 2 - 2 * homDensity k2Graph W * W.rowAvg x +
              (homDensity k2Graph W) ^ 2) := by
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = ((∑ x : Fin N, (W.rowAvg x) ^ 2) -
            ∑ x : Fin N, 2 * homDensity k2Graph W * W.rowAvg x) +
            ∑ _x : Fin N, (homDensity k2Graph W) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ x : Fin N, (W.rowAvg x) ^ 2) -
            2 * homDensity k2Graph W * (∑ x : Fin N, W.rowAvg x) +
            (N : ℚ) * (homDensity k2Graph W) ^ 2 := by
            rw [← Finset.mul_sum]
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hp2, hexp, hsum_row]
  field_simp [hNq]
  ring

/-- Nonnegativity corollary of `p2_minus_k2_sq_sos` (`t(P_2; W) ≥ t(K_2; W)^2`). -/
theorem p2_minus_k2_sq_nonneg {N : Nat} (hN : 0 < N) (W : StepGraphon N) :
    0 ≤ homDensity (edgePath 2) W - (homDensity k2Graph W) ^ 2 := by
  rw [p2_minus_k2_sq_sos hN W]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A rooted continuous-graphon flag type over `k` root vertices and `m` free vertices with
`E(θ) = ∅` (no edges entirely within `Fin k`). -/
structure GraphonRootedFlag (k m : Nat) where
  -- Undirected edge list over `Fin (k + m)`.
  edges : List (Fin (k + m) × Fin (k + m))
  -- No edge has both endpoints inside the root set `Fin k`.
  no_root_edges : ∀ e ∈ edges, k ≤ e.1.val ∨ k ≤ e.2.val

/-- Lift vertex index `v : Fin (k + m)` using root map `ρ` and free map `ψ`. -/
def GraphonRootedFlag.liftIdx {k m N : Nat} (ρ : Fin k → Fin N) (ψ : Fin m → Fin N)
    (v : Fin (k + m)) : Fin N :=
  if hv : v.val < k then ρ ⟨v.val, hv⟩ else ψ ⟨v.val - k, by omega⟩

/-- Evaluate a `GraphonRootedFlag k m` on a `StepGraphon N` and root assignment `ρ`. -/
def GraphonRootedFlag.eval {k m N : Nat} (F : GraphonRootedFlag k m) (W : StepGraphon N)
    (ρ : Fin k → Fin N) : ℚ :=
  ((N : ℚ) ^ m)⁻¹ * ∑ ψ : Fin m → Fin N,
    (F.edges.map fun e =>
      W.w (GraphonRootedFlag.liftIdx ρ ψ e.1) (GraphonRootedFlag.liftIdx ρ ψ e.2)).prod

/-- Linear scaling of `GraphonRootedFlag.eval` under `W.scale ε`. -/
theorem GraphonRootedFlag.eval_scale {k m N : Nat} (F : GraphonRootedFlag k m)
    (W : StepGraphon N) (ρ : Fin k → Fin N) (ε : ℚ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    F.eval (W.scale ε h0 h1) ρ = ε ^ F.edges.length * F.eval W ρ := by
  unfold GraphonRootedFlag.eval
  have hprod : ∀ (es : List (Fin (k + m) × Fin (k + m))) (ψ : Fin m → Fin N),
      (es.map fun e =>
        (W.scale ε h0 h1).w (GraphonRootedFlag.liftIdx ρ ψ e.1)
          (GraphonRootedFlag.liftIdx ρ ψ e.2)).prod =
      ε ^ es.length *
        (es.map fun e =>
          W.w (GraphonRootedFlag.liftIdx ρ ψ e.1) (GraphonRootedFlag.liftIdx ρ ψ e.2)).prod := by
    intro es ψ
    induction es with
    | nil => simp
    | cons e rest ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, ih]
        change (ε * W.w _ _) * _ = _
        ring
  have hsum : (∑ ψ : Fin m → Fin N,
      (F.edges.map fun e =>
        (W.scale ε h0 h1).w (GraphonRootedFlag.liftIdx ρ ψ e.1)
          (GraphonRootedFlag.liftIdx ρ ψ e.2)).prod) =
      ε ^ F.edges.length *
        ∑ ψ : Fin m → Fin N,
          (F.edges.map fun e =>
            W.w (GraphonRootedFlag.liftIdx ρ ψ e.1) (GraphonRootedFlag.liftIdx ρ ψ e.2)).prod := by
    calc
      (∑ ψ : Fin m → Fin N,
          (F.edges.map fun e =>
            (W.scale ε h0 h1).w (GraphonRootedFlag.liftIdx ρ ψ e.1)
              (GraphonRootedFlag.liftIdx ρ ψ e.2)).prod)
          = ∑ ψ : Fin m → Fin N,
              ε ^ F.edges.length *
                (F.edges.map fun e =>
                  W.w (GraphonRootedFlag.liftIdx ρ ψ e.1)
                    (GraphonRootedFlag.liftIdx ρ ψ e.2)).prod := by
            refine Finset.sum_congr rfl fun ψ _ => hprod F.edges ψ
      _ = ε ^ F.edges.length * _ := by rw [← Finset.mul_sum]
  rw [hsum]
  ring

/-- Single weighted rooted flag term in a continuous-graphon `SoS` block over `k` roots. -/
structure GraphonFlagTerm (k : Nat) where
  -- Number of free (non-root) vertices.
  freeVerts : Nat
  -- Rational linear-combination coefficient.
  coeff : ℚ
  -- Continuous-graphon rooted flag with `E(θ) = ∅`.
  flag : GraphonRootedFlag k freeVerts

/-- One squared block `weight * 𝔼_ρ (∑ t ∈ terms, t.coeff * t.flag(ρ))²` in `GraphonSoSExpr`. -/
structure GraphonSoSBlock where
  -- Number of root vertices.
  roots : Nat
  -- Nonnegative rational outer weight.
  weight : ℚ
  -- Nonnegativity of outer weight.
  weight_nonneg : 0 ≤ weight
  -- Flag linear-combination terms.
  terms : List (GraphonFlagTerm roots)

/-- Continuous-graphon sum-of-squares expression. -/
abbrev GraphonSoSExpr := List GraphonSoSBlock

/-- Evaluate a single `GraphonSoSBlock` on a `StepGraphon N`. -/
def GraphonSoSBlock.eval (b : GraphonSoSBlock) {N : Nat} (W : StepGraphon N) : ℚ :=
  b.weight * ((N : ℚ) ^ b.roots)⁻¹ * ∑ ρ : Fin b.roots → Fin N,
    (b.terms.map fun t => t.coeff * t.flag.eval W ρ).sum ^ 2

/-- Evaluate a `GraphonSoSExpr` on a `StepGraphon N`. -/
def GraphonSoSExpr.eval (s : GraphonSoSExpr) {N : Nat} (W : StepGraphon N) : ℚ :=
  (s.map fun b => b.eval W).sum

/-- Predicate asserting that a step-graphon functional `f` lies in continuous-graphon `(1 + SoS)SoS`:
there exist `s₁, s₂ : GraphonSoSExpr` satisfying `(1 + s₁(W)) * f(W) = s₂(W)` on all step graphons. -/
def InOnePlusSoSSoS (f : ∀ {N : Nat}, StepGraphon N → ℚ) : Prop :=
  ∃ s₁ s₂ : GraphonSoSExpr, ∀ {N : Nat} (_hN : 0 < N) (W : StepGraphon N),
    (1 + GraphonSoSExpr.eval s₁ W) * f W = GraphonSoSExpr.eval s₂ W

/-- Constructive `GraphonSoSExpr` and `(1 + SoS)SoS` membership witness for
`t(P_2; W) - t(K_2; W)^2` (`s₁ = []`). -/
theorem p2_minus_k2_sq_in_one_plus_sos_sos :
    InOnePlusSoSSoS (fun {_N} W => homDensity (edgePath 2) W - (homDensity k2Graph W) ^ 2) := by
  let fP : GraphonRootedFlag 1 1 :=
    { edges := [(⟨0, by decide⟩, ⟨1, by decide⟩)]
      no_root_edges := fun e he => by
        rw [List.mem_singleton] at he
        subst he
        right; decide }
  let fK : GraphonRootedFlag 1 2 :=
    { edges := [(⟨1, by decide⟩, ⟨2, by decide⟩)]
      no_root_edges := fun e he => by
        rw [List.mem_singleton] at he
        subst he
        left; decide }
  let blk : GraphonSoSBlock :=
    { roots := 1
      weight := 1
      weight_nonneg := by norm_num
      terms := [⟨1, 1, fP⟩, ⟨2, -1, fK⟩] }
  refine ⟨[], [blk], fun {N} hN W => ?_⟩
  have hfP : ∀ ρ : Fin 1 → Fin N, fP.eval W ρ = W.rowAvg (ρ 0) := by
    intro ρ
    unfold GraphonRootedFlag.eval StepGraphon.rowAvg
    simp only [fP, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]
    let e1 : Fin N ≃ (Fin 1 → Fin N) :=
      { toFun := fun y _ => y
        invFun := fun ψ => ψ 0
        left_inv := fun _ => rfl
        right_inv := fun ψ => by ext i; fin_cases i; rfl }
    have hsum : (∑ ψ : Fin 1 → Fin N,
        W.w (GraphonRootedFlag.liftIdx ρ ψ ⟨0, by decide⟩)
            (GraphonRootedFlag.liftIdx ρ ψ ⟨1, by decide⟩)) =
        ∑ y : Fin N, W.w (ρ 0) y := by
      refine (Fintype.sum_equiv e1 _ _ (fun y => ?_)).symm
      rfl
    rw [hsum]
  have hfK : ∀ ρ : Fin 1 → Fin N, fK.eval W ρ = homDensity k2Graph W := by
    intro ρ
    unfold GraphonRootedFlag.eval homDensity
    have hk2 : k2Graph.edgePairs = [(0, 1)] := by decide
    rw [hk2]
    simp only [fK, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [sum_fin2_eq (fun y z => W.w y z)]
    have hsum : (∑ ψ : Fin 2 → Fin N,
        W.w (GraphonRootedFlag.liftIdx ρ ψ ⟨1, by decide⟩)
            (GraphonRootedFlag.liftIdx ρ ψ ⟨2, by decide⟩)) =
        ∑ y : Fin N, ∑ z : Fin N, W.w y z := by
      rw [← sum_fin2_eq (fun y z => W.w y z)]
      rfl
    rw [hsum]
  let eR : Fin N ≃ (Fin 1 → Fin N) :=
    { toFun := fun x _ => x
      invFun := fun ρ => ρ 0
      left_inv := fun _ => rfl
      right_inv := fun ρ => by ext i; fin_cases i; rfl }
  have hs1 : GraphonSoSExpr.eval [] W = 0 := by simp [GraphonSoSExpr.eval]
  dsimp only
  rw [hs1, add_zero, one_mul, p2_minus_k2_sq_sos hN W]
  simp only [GraphonSoSExpr.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, GraphonSoSBlock.eval, blk, pow_one, one_mul]
  congr 1
  refine Fintype.sum_equiv eR _ _ (fun x => ?_)
  have hx0 : eR x 0 = x := rfl
  have hp : fP.eval W (eR x) = W.rowAvg x := by rw [hfP (eR x), hx0]
  have hk : fK.eval W (eR x) = homDensity k2Graph W := hfK (eR x)
  rw [hp, hk]
  ring

/-- Rational polynomial encoded as coefficient list (least-degree first). -/
abbrev RatPoly := List ℚ

/-- `k`-th coefficient of a `RatPoly`. -/
def RatPoly.coeff : RatPoly → Nat → ℚ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: p, k + 1 => RatPoly.coeff p k

@[simp]
private theorem RatPoly.coeff_nil (k : Nat) : RatPoly.coeff [] k = 0 := by
  cases k <;> rfl

@[simp]
private theorem RatPoly.coeff_cons_zero (a : ℚ) (p : RatPoly) : RatPoly.coeff (a :: p) 0 = a := rfl

@[simp]
private theorem RatPoly.coeff_cons_succ (a : ℚ) (p : RatPoly) (k : Nat) :
    RatPoly.coeff (a :: p) (k + 1) = RatPoly.coeff p k := rfl

/-- Evaluate a `RatPoly` at rational `x`. -/
def RatPoly.eval : RatPoly → ℚ → ℚ
  | [], _ => 0
  | a :: p, x => a + x * RatPoly.eval p x

@[simp]
private theorem RatPoly.eval_nil (x : ℚ) : RatPoly.eval [] x = 0 := rfl

@[simp]
private theorem RatPoly.eval_cons (a : ℚ) (p : RatPoly) (x : ℚ) :
    RatPoly.eval (a :: p) x = a + x * RatPoly.eval p x := rfl

/-- Addition of two `RatPoly`s. -/
def RatPoly.add : RatPoly → RatPoly → RatPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: RatPoly.add p q

private theorem RatPoly.coeff_add (p q : RatPoly) (k : Nat) :
    RatPoly.coeff (RatPoly.add p q) k = RatPoly.coeff p k + RatPoly.coeff q k := by
  induction p generalizing q k with
  | nil => simp [RatPoly.add]
  | cons a p ih =>
      cases q with
      | nil => simp [RatPoly.add]
      | cons b q =>
          cases k with
          | zero => simp [RatPoly.add]
          | succ k => simpa [RatPoly.add] using ih q k

private theorem RatPoly.eval_add (p q : RatPoly) (x : ℚ) :
    RatPoly.eval (RatPoly.add p q) x = RatPoly.eval p x + RatPoly.eval q x := by
  induction p generalizing q with
  | nil => simp [RatPoly.add]
  | cons a p ih =>
      cases q with
      | nil => simp [RatPoly.add]
      | cons b q =>
          simp only [RatPoly.add, RatPoly.eval_cons, ih]
          ring

/-- Scalar multiplication of a `RatPoly`. -/
def RatPoly.smul (c : ℚ) : RatPoly → RatPoly
  | [] => []
  | a :: p => (c * a) :: RatPoly.smul c p

private theorem RatPoly.coeff_smul (c : ℚ) (p : RatPoly) (k : Nat) :
    RatPoly.coeff (RatPoly.smul c p) k = c * RatPoly.coeff p k := by
  induction p generalizing k with
  | nil => simp [RatPoly.smul]
  | cons a p ih =>
      cases k with
      | zero => simp [RatPoly.smul]
      | succ k => simpa [RatPoly.smul] using ih k

private theorem RatPoly.eval_smul (c : ℚ) (p : RatPoly) (x : ℚ) :
    RatPoly.eval (RatPoly.smul c p) x = c * RatPoly.eval p x := by
  induction p with
  | nil => simp [RatPoly.smul]
  | cons a p ih =>
      simp only [RatPoly.smul, RatPoly.eval_cons, ih]
      ring

/-- Polynomial multiplication of two `RatPoly`s. -/
def RatPoly.mul : RatPoly → RatPoly → RatPoly
  | [], _ => []
  | a :: p, q => RatPoly.add (RatPoly.smul a q) (0 :: RatPoly.mul p q)

private theorem RatPoly.eval_mul (p q : RatPoly) (x : ℚ) :
    RatPoly.eval (RatPoly.mul p q) x = RatPoly.eval p x * RatPoly.eval q x := by
  induction p with
  | nil => simp [RatPoly.mul]
  | cons a p ih =>
      simp only [RatPoly.mul, RatPoly.eval_add, RatPoly.eval_smul, RatPoly.eval_cons, ih]
      ring

private theorem RatPoly.coeff_mul (p q : RatPoly) (k : Nat) :
    RatPoly.coeff (RatPoly.mul p q) k =
      ∑ i ∈ Finset.range (k + 1), RatPoly.coeff p i * RatPoly.coeff q (k - i) := by
  induction p generalizing k with
  | nil => simp [RatPoly.mul]
  | cons a p ih =>
      cases k with
      | zero => simp [RatPoly.mul, RatPoly.coeff_add, RatPoly.coeff_smul]
      | succ k =>
          rw [RatPoly.mul, RatPoly.coeff_add, RatPoly.coeff_smul, RatPoly.coeff_cons_succ, ih k]
          conv_rhs => rw [Finset.sum_range_succ']
          simp [RatPoly.coeff_cons_zero, RatPoly.coeff_cons_succ, add_comm]

/-- Single monomial `c * X^d` as a `RatPoly`. -/
def RatPoly.monomial : Nat → ℚ → RatPoly
  | 0, c => [c]
  | d + 1, c => 0 :: RatPoly.monomial d c

private theorem RatPoly.eval_monomial (d : Nat) (c x : ℚ) :
    RatPoly.eval (RatPoly.monomial d c) x = c * x ^ d := by
  induction d with
  | zero => simp [RatPoly.monomial]
  | succ d ih =>
      simp only [RatPoly.monomial, RatPoly.eval_cons, ih]
      ring

private theorem RatPoly.coeff_monomial (d : Nat) (c : ℚ) (k : Nat) :
    RatPoly.coeff (RatPoly.monomial d c) k = if k = d then c else 0 := by
  induction d generalizing k with
  | zero =>
      cases k <;> simp [RatPoly.monomial]
  | succ d ih =>
      cases k with
      | zero => simp [RatPoly.monomial]
      | succ k =>
          simpa [RatPoly.monomial] using ih k

/-- Synthetic division by `(x - r)` in ascending order: `p(x) = (x - r) * q(x) + rem`. -/
def RatPoly.synthDiv : RatPoly → ℚ → RatPoly × ℚ
  | [], _ => ([], 0)
  | [a], _ => ([], a)
  | a :: b :: rest, r =>
      let res := RatPoly.synthDiv (b :: rest) r
      (res.2 :: res.1, a + r * res.2)

private theorem RatPoly.synthDiv_spec (p : RatPoly) (r x : ℚ) :
    RatPoly.eval p x =
      (x - r) * RatPoly.eval (RatPoly.synthDiv p r).1 x + (RatPoly.synthDiv p r).2 := by
  match p with
  | [] => simp [RatPoly.synthDiv]
  | [a] => simp [RatPoly.synthDiv]
  | a :: b :: rest =>
      have ih := RatPoly.synthDiv_spec (b :: rest) r x
      conv_lhs => rw [RatPoly.eval_cons, ih]
      simp only [RatPoly.synthDiv, RatPoly.eval_cons]
      ring

private theorem RatPoly.synthDiv_length_le :
    ∀ (p : RatPoly) (r : ℚ), (RatPoly.synthDiv p r).1.length ≤ p.length - 1
  | [], _ => by simp [RatPoly.synthDiv]
  | [_], _ => by simp [RatPoly.synthDiv]
  | _ :: b :: rest, r => by
      have ih := RatPoly.synthDiv_length_le (b :: rest) r
      simp only [RatPoly.synthDiv, List.length_cons] at ih ⊢
      omega

private theorem RatPoly.synthDiv_coeff_zero : ∀ (p : RatPoly) (r : ℚ),
    (∀ k : Nat, RatPoly.coeff (RatPoly.synthDiv p r).1 k = 0) →
    (RatPoly.synthDiv p r).2 = 0 →
    ∀ k : Nat, RatPoly.coeff p k = 0
  | [], _, _, _, k => by simp
  | [a], _, _, hrem, k => by
      have ha : a = 0 := by simpa [RatPoly.synthDiv] using hrem
      subst ha
      cases k with
      | zero => rfl
      | succ k => cases k <;> rfl
  | a :: b :: rest, r, hq, hrem, k => by
      simp only [RatPoly.synthDiv] at hq hrem
      have hrem_b : (RatPoly.synthDiv (b :: rest) r).2 = 0 := by
        simpa using hq 0
      have hq_b : ∀ j : Nat, RatPoly.coeff (RatPoly.synthDiv (b :: rest) r).1 j = 0 := fun j => by
        simpa using hq (j + 1)
      have ha : a = 0 := by
        rw [hrem_b, mul_zero, add_zero] at hrem
        exact hrem
      have hrest := RatPoly.synthDiv_coeff_zero (b :: rest) r hq_b hrem_b
      cases k with
      | zero => simpa using ha
      | succ k => simpa using hrest k

private theorem RatPoly.coeff_eq_zero_of_seq_eval :
    ∀ (n : Nat) (p : RatPoly), p.length ≤ n →
      ∀ (m : Nat), (∀ j : Nat, RatPoly.eval p (1 / ((m + j + 2 : Nat) : ℚ)) = 0) →
      ∀ k : Nat, RatPoly.coeff p k = 0
  | 0, [], _, _, _, k => by simp
  | 0, _ :: _, hlen, _, _, _ => by simp at hlen
  | n + 1, [], _, _, _, k => by simp
  | n + 1, a :: rest, hlen, m, hp, k => by
      let r : ℚ := 1 / ((m + 2 : Nat) : ℚ)
      have hroot : RatPoly.eval (a :: rest) r = 0 := by simpa [r] using hp 0
      have hspec_r := RatPoly.synthDiv_spec (a :: rest) r r
      have hrem : (RatPoly.synthDiv (a :: rest) r).2 = 0 := by linarith
      have hq_len : (RatPoly.synthDiv (a :: rest) r).1.length ≤ n := by
        have hs := RatPoly.synthDiv_length_le (a :: rest) r
        simp only [List.length_cons] at hlen hs
        omega
      have hq_eval : ∀ j : Nat, RatPoly.eval (RatPoly.synthDiv (a :: rest) r).1
          (1 / (((m + 1) + j + 2 : Nat) : ℚ)) = 0 := by
        intro j
        let y : ℚ := 1 / (((m + 1) + j + 2 : Nat) : ℚ)
        have hy_eval : RatPoly.eval (a :: rest) y = 0 := by
          have := hp (j + 1)
          have heq : m + (j + 1) + 2 = (m + 1) + j + 2 := by omega
          simpa [y, heq] using this
        have hspec_y := RatPoly.synthDiv_spec (a :: rest) r y
        rw [hy_eval, hrem, add_zero] at hspec_y
        have hne : y - r ≠ 0 := by
          have hy_lt : y < r := by
            have hd_pos1 : (0 : ℚ) < ((m + 2 : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
            have hd_pos2 : (0 : ℚ) < (((m + 1) + j + 2 : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
            have hd_lt : ((m + 2 : Nat) : ℚ) < (((m + 1) + j + 2 : Nat) : ℚ) := by
              exact_mod_cast (by omega : m + 2 < (m + 1) + j + 2)
            simpa [y, r, one_div] using (inv_lt_inv₀ hd_pos2 hd_pos1).mpr hd_lt
          linarith
        exact (mul_eq_zero.mp hspec_y.symm).resolve_left hne
      have hq_zero := RatPoly.coeff_eq_zero_of_seq_eval n (RatPoly.synthDiv (a :: rest) r).1
        hq_len (m + 1) hq_eval
      exact RatPoly.synthDiv_coeff_zero (a :: rest) r hq_zero hrem k

/-- Every `RatPoly` vanishing identically on rational `(0, 1]` has all coefficients zero. -/
theorem ratPoly_coeff_eq_zero_of_unit_eval (p : RatPoly)
    (hp : ∀ x : ℚ, 0 < x → x ≤ 1 → RatPoly.eval p x = 0) :
    ∀ k : Nat, RatPoly.coeff p k = 0 := by
  refine RatPoly.coeff_eq_zero_of_seq_eval p.length p (le_refl _) 0 fun j => hp _ ?_ ?_
  · exact div_pos one_pos (Nat.cast_pos.mpr (by omega))
  · rw [one_div]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 0 + j + 2))

/-- Polynomial representing `∑ (c, p) ∈ L, c * p(X)^2`. -/
private def sqPairPoly : List (ℚ × RatPoly) → RatPoly
  | [] => []
  | (c, p) :: rest => RatPoly.add (RatPoly.smul c (RatPoly.mul p p)) (sqPairPoly rest)

private theorem sqPairPoly_eval (L : List (ℚ × RatPoly)) (x : ℚ) :
    RatPoly.eval (sqPairPoly L) x = (L.map fun pair => pair.1 * (RatPoly.eval pair.2 x) ^ 2).sum := by
  induction L with
  | nil => simp [sqPairPoly]
  | cons pair rest ih =>
      rcases pair with ⟨c, p⟩
      simp only [sqPairPoly, RatPoly.eval_add, RatPoly.eval_smul, RatPoly.eval_mul, ih,
        List.map_cons, List.sum_cons]
      ring

private theorem sqPairPoly_coeff (L : List (ℚ × RatPoly)) (d : Nat) :
    RatPoly.coeff (sqPairPoly L) d =
      (L.map fun pair => pair.1 * RatPoly.coeff (RatPoly.mul pair.2 pair.2) d).sum := by
  induction L with
  | nil => simp [sqPairPoly]
  | cons pair rest ih =>
      rcases pair with ⟨c, p⟩
      simp only [sqPairPoly, RatPoly.coeff_add, RatPoly.coeff_smul, ih,
        List.map_cons, List.sum_cons]

private theorem sqPairPoly_coeff0_nonneg (L : List (ℚ × RatPoly))
    (hnn : ∀ pair ∈ L, 0 ≤ pair.1) : 0 ≤ RatPoly.coeff (sqPairPoly L) 0 := by
  induction L with
  | nil => simp [sqPairPoly]
  | cons pair rest ih =>
      rcases pair with ⟨c, p⟩
      rw [sqPairPoly, RatPoly.coeff_add, RatPoly.coeff_smul]
      have hc : 0 ≤ c := hnn (c, p) List.mem_cons_self
      have hp0 : 0 ≤ RatPoly.coeff (RatPoly.mul p p) 0 := by
        rw [RatPoly.coeff_mul]
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self]
        exact mul_self_nonneg _
      exact add_nonneg (mul_nonneg hc hp0) (ih fun q hq => hnn q (List.mem_cons_of_mem _ hq))

private theorem list_sum_nonneg_of_all {xs : List ℚ} (hnn : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      rw [List.sum_cons]
      exact add_nonneg (hnn a List.mem_cons_self) (ih fun x hx => hnn x (List.mem_cons_of_mem _ hx))

private theorem list_sum_eq_zero_of_nonneg {xs : List ℚ} (hnn : ∀ x ∈ xs, 0 ≤ x)
    (hsum : xs.sum = 0) : ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons a rest ih =>
      rw [List.sum_cons] at hsum
      have ha : 0 ≤ a := hnn a List.mem_cons_self
      have hrest : 0 ≤ rest.sum :=
        list_sum_nonneg_of_all fun x hx => hnn x (List.mem_cons_of_mem _ hx)
      have ha0 : a = 0 := by linarith
      have hr0 : rest.sum = 0 := by linarith
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha0
      · exact ih (fun y hy => hnn y (List.mem_cons_of_mem _ hy)) hr0 x hx'

-- Convert one `GraphonSoSBlock` to a `(weight, RatPoly)` list under scaling `W.scale ε`.
private noncomputable def blockToSqPairs (b : GraphonSoSBlock) {N : Nat} (W : StepGraphon N) :
    List (ℚ × RatPoly) :=
  (Finset.univ : Finset (Fin b.roots → Fin N)).toList.map fun ρ =>
    let p : RatPoly :=
      b.terms.foldr
        (fun t acc =>
          RatPoly.add (RatPoly.monomial t.flag.edges.length (t.coeff * t.flag.eval W ρ)) acc)
        []
    (b.weight * ((N : ℚ) ^ b.roots)⁻¹, p)

private theorem blockLin_foldr_eval {r : Nat} (terms : List (GraphonFlagTerm r)) {N : Nat}
    (W : StepGraphon N) (ρ : Fin r → Fin N) (ε : ℚ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    RatPoly.eval (terms.foldr
      (fun t acc =>
        RatPoly.add (RatPoly.monomial t.flag.edges.length (t.coeff * t.flag.eval W ρ)) acc)
      []) ε =
      (terms.map fun t => t.coeff * t.flag.eval (W.scale ε h0 h1) ρ).sum := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
      simp only [List.foldr_cons, RatPoly.eval_add, RatPoly.eval_monomial, ih,
        List.map_cons, List.sum_cons]
      rw [t.flag.eval_scale W ρ ε h0 h1]
      ring

private theorem finset_toList_map_sum {α : Type*} (s : Finset α) (f : α → ℚ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  dsimp only [Finset.toList]
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
  rfl

private theorem blockToSqPairs_eval (b : GraphonSoSBlock) {N : Nat} (W : StepGraphon N)
    (ε : ℚ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ((blockToSqPairs b W).map fun pair => pair.1 * (RatPoly.eval pair.2 ε) ^ 2).sum =
      b.eval (W.scale ε h0 h1) := by
  unfold blockToSqPairs GraphonSoSBlock.eval
  rw [List.map_map]
  have hcongr : (Finset.univ : Finset (Fin b.roots → Fin N)).toList.map
      ((fun pair => pair.1 * (RatPoly.eval pair.2 ε) ^ 2) ∘ fun ρ =>
        let p : RatPoly :=
          b.terms.foldr
            (fun t acc =>
              RatPoly.add (RatPoly.monomial t.flag.edges.length (t.coeff * t.flag.eval W ρ)) acc)
            []
        (b.weight * ((N : ℚ) ^ b.roots)⁻¹, p)) =
      (Finset.univ : Finset (Fin b.roots → Fin N)).toList.map
        (fun ρ => (b.weight * ((N : ℚ) ^ b.roots)⁻¹) *
          ((b.terms.map fun t => t.coeff * t.flag.eval (W.scale ε h0 h1) ρ).sum ^ 2)) := by
    refine List.map_congr_left fun ρ _ => ?_
    dsimp only [Function.comp_def]
    rw [blockLin_foldr_eval b.terms W ρ ε h0 h1]
  rw [hcongr]
  rw [finset_toList_map_sum (Finset.univ : Finset (Fin b.roots → Fin N))
    (fun ρ => (b.weight * ((N : ℚ) ^ b.roots)⁻¹) *
      ((b.terms.map fun t => t.coeff * t.flag.eval (W.scale ε h0 h1) ρ).sum ^ 2))]
  rw [← Finset.mul_sum]

private theorem blockToSqPairs_nonneg (b : GraphonSoSBlock) {N : Nat} (W : StepGraphon N) :
    ∀ pair ∈ blockToSqPairs b W, 0 ≤ pair.1 := by
  intro pair hp
  unfold blockToSqPairs at hp
  rw [List.mem_map] at hp
  rcases hp with ⟨_, _, rfl⟩
  exact mul_nonneg b.weight_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg N) _))

private noncomputable def exprToSqPairs (s : GraphonSoSExpr) {N : Nat} (W : StepGraphon N) :
    List (ℚ × RatPoly) :=
  s.flatMap fun b => blockToSqPairs b W

private theorem exprToSqPairs_eval (s : GraphonSoSExpr) {N : Nat} (W : StepGraphon N)
    (ε : ℚ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ((exprToSqPairs s W).map fun pair => pair.1 * (RatPoly.eval pair.2 ε) ^ 2).sum =
      GraphonSoSExpr.eval s (W.scale ε h0 h1) := by
  induction s with
  | nil => simp [exprToSqPairs, GraphonSoSExpr.eval]
  | cons b rest ih =>
      rw [exprToSqPairs, List.flatMap_cons, List.map_append, List.sum_append, blockToSqPairs_eval]
      change b.eval (W.scale ε h0 h1) +
          ((exprToSqPairs rest W).map fun pair => pair.1 * (RatPoly.eval pair.2 ε) ^ 2).sum = _
      rw [ih]
      rfl

private theorem exprToSqPairs_nonneg (s : GraphonSoSExpr) {N : Nat} (W : StepGraphon N) :
    ∀ pair ∈ exprToSqPairs s W, 0 ≤ pair.1 := by
  intro pair hp
  unfold exprToSqPairs at hp
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨b, _, hb⟩
  exact blockToSqPairs_nonneg b W pair hb

private theorem list_sum_eq_zero_of_all {α : Type*} (xs : List α) (f : α → ℚ)
    (hf : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [hf x List.mem_cons_self, zero_add]
      exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))

/-- General odd-edge parity obstruction (`BRST '20`): any `G` with odd edge count cannot make
`lam * t(G; W) - t(K_2; W)^e` lie in continuous-graphon `(1 + SoS)SoS` if some step graphon `W`
has nonzero discrepancy `lam * t(G; W) - t(K_2; W)^e ≠ 0`. -/
theorem graphon_one_plus_sos_sos_odd_obstruction {V : Nat} (G : SimpleFiniteGraph V)
    (hodd : G.edgeCount % 2 = 1) (lam : ℚ)
    (hgap : ∃ (N : Nat) (_ : 0 < N) (W : StepGraphon N),
      lam * homDensity G W - (homDensity k2Graph W) ^ G.edgeCount ≠ 0) :
    ¬ InOnePlusSoSSoS
        (fun {_N} W => lam * homDensity G W - (homDensity k2Graph W) ^ G.edgeCount) := by
  rintro ⟨s₁, s₂, h_eq⟩
  rcases hgap with ⟨N, hN, W, hΔ⟩
  let e := G.edgeCount
  have he_odd : e % 2 = 1 := hodd
  let Δ := lam * homDensity G W - (homDensity k2Graph W) ^ e
  let L₁ := exprToSqPairs s₁ W
  let L₂ := exprToSqPairs s₂ W
  let S₁ : RatPoly := RatPoly.add [1] (sqPairPoly L₁)
  let S₂ : RatPoly := sqPairPoly L₂
  let Pdiff : RatPoly := RatPoly.add (RatPoly.mul S₁ (RatPoly.monomial e Δ)) (RatPoly.smul (-1) S₂)
  have hunit : ∀ ε : ℚ, 0 < ε → ε ≤ 1 → RatPoly.eval Pdiff ε = 0 := by
    intro ε h0 h1
    have h0' : 0 ≤ ε := le_of_lt h0
    have hs := h_eq hN (W.scale ε h0' h1)
    have hk2_cnt : k2Graph.edgeCount = 1 := canonical_graph_edge_degree_witness.1
    have hLHS : (1 + GraphonSoSExpr.eval s₁ (W.scale ε h0' h1)) *
        (lam * homDensity G (W.scale ε h0' h1) -
          (homDensity k2Graph (W.scale ε h0' h1)) ^ e) =
        RatPoly.eval S₁ ε * (Δ * ε ^ e) := by
      have hs1_eq : 1 + GraphonSoSExpr.eval s₁ (W.scale ε h0' h1) = RatPoly.eval S₁ ε := by
        rw [← exprToSqPairs_eval s₁ W ε h0' h1]
        change 1 + (L₁.map fun pair => pair.1 * (RatPoly.eval pair.2 ε) ^ 2).sum = _
        rw [← sqPairPoly_eval L₁ ε]
        simp [S₁, RatPoly.eval_add, RatPoly.eval_cons, RatPoly.eval_nil]
      have hG_sc := homDensity_scale G W ε h0' h1
      have hK_sc := homDensity_scale k2Graph W ε h0' h1
      rw [hk2_cnt, pow_one] at hK_sc
      rw [hs1_eq, hG_sc, hK_sc, mul_pow]
      change RatPoly.eval S₁ ε *
          (lam * (ε ^ e * homDensity G W) - ε ^ e * (homDensity k2Graph W) ^ e) =
        RatPoly.eval S₁ ε * (Δ * ε ^ e)
      dsimp only [Δ]
      ring
    have hRHS : GraphonSoSExpr.eval s₂ (W.scale ε h0' h1) = RatPoly.eval S₂ ε := by
      rw [← exprToSqPairs_eval s₂ W ε h0' h1]
      exact (sqPairPoly_eval L₂ ε).symm
    simp only [Pdiff, RatPoly.eval_add, RatPoly.eval_mul, RatPoly.eval_smul,
      RatPoly.eval_monomial]
    rw [← hLHS, ← hRHS]
    have hs' : (1 + GraphonSoSExpr.eval s₁ (W.scale ε h0' h1)) *
        (lam * homDensity G (W.scale ε h0' h1) -
          (homDensity k2Graph (W.scale ε h0' h1)) ^ e) =
        GraphonSoSExpr.eval s₂ (W.scale ε h0' h1) := hs
    rw [hs']
    ring
  have hcoeff_eq : ∀ d : Nat,
      RatPoly.coeff (RatPoly.mul S₁ (RatPoly.monomial e Δ)) d = RatPoly.coeff S₂ d := by
    intro d
    have hz := ratPoly_coeff_eq_zero_of_unit_eval Pdiff hunit d
    simp only [Pdiff, RatPoly.coeff_add, RatPoly.coeff_smul] at hz
    linarith
  have hmul_lt : ∀ d : Nat, d < e →
      RatPoly.coeff (RatPoly.mul S₁ (RatPoly.monomial e Δ)) d = 0 := by
    intro d hd
    rw [RatPoly.coeff_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne : d - i ≠ e := by omega
    rw [RatPoly.coeff_monomial]
    simp [hne]
  have hmul_eq :
      RatPoly.coeff (RatPoly.mul S₁ (RatPoly.monomial e Δ)) e = RatPoly.coeff S₁ 0 * Δ := by
    rw [RatPoly.coeff_mul]
    rw [Finset.sum_eq_single 0]
    · simp [RatPoly.coeff_monomial]
    · intro i _ hi
      have hne : e - i ≠ e := by omega
      rw [RatPoly.coeff_monomial]
      simp [hne]
    · intro h0_mem
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ e)) h0_mem
  have hL₂_nn : ∀ pair ∈ L₂, 0 ≤ pair.1 := exprToSqPairs_nonneg s₂ W
  have hvanish : ∀ j : Nat, 2 * j < e → ∀ pair ∈ L₂, pair.1 * RatPoly.coeff pair.2 j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
        intro hj
        have hprev : ∀ pair ∈ L₂, ∀ t < j, pair.1 * RatPoly.coeff pair.2 t = 0 := fun pair hp t ht =>
          ih t ht (by omega) pair hp
        have hS2_eq : RatPoly.coeff S₂ (2 * j) =
            (L₂.map fun pair => pair.1 * (RatPoly.coeff pair.2 j) ^ 2).sum := by
          dsimp only [S₂]
          rw [sqPairPoly_coeff]
          congr 1
          refine List.map_congr_left fun ⟨c, p⟩ hp => ?_
          rw [RatPoly.coeff_mul, Finset.mul_sum]
          rw [Finset.sum_eq_single j]
          · rw [show 2 * j - j = j by omega]
            ring
          · intro i hi hij
            have hi_le : i ≤ 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            by_cases hil : i < j
            · have hcz := hprev (c, p) hp i hil
              change c * RatPoly.coeff p i = 0 at hcz
              calc
                c * (RatPoly.coeff p i * RatPoly.coeff p (2 * j - i))
                    = (c * RatPoly.coeff p i) * RatPoly.coeff p (2 * j - i) := by ring
                _ = 0 := by rw [hcz, zero_mul]
            · have hir : 2 * j - i < j := by omega
              have hcz := hprev (c, p) hp (2 * j - i) hir
              change c * RatPoly.coeff p (2 * j - i) = 0 at hcz
              calc
                c * (RatPoly.coeff p i * RatPoly.coeff p (2 * j - i))
                    = RatPoly.coeff p i * (c * RatPoly.coeff p (2 * j - i)) := by ring
                _ = 0 := by rw [hcz, mul_zero]
          · intro hj_mem
            exact absurd (Finset.mem_range.mpr (by omega : j < 2 * j + 1)) hj_mem
        have hS2_zero : RatPoly.coeff S₂ (2 * j) = 0 := by
          rw [← hcoeff_eq (2 * j), hmul_lt (2 * j) hj]
        rw [hS2_zero] at hS2_eq
        have hterm_zero : ∀ x ∈ L₂.map (fun pair => pair.1 * (RatPoly.coeff pair.2 j) ^ 2),
            x = 0 :=
          list_sum_eq_zero_of_nonneg (fun x hx => by
            rw [List.mem_map] at hx
            rcases hx with ⟨pair, hp, rfl⟩
            exact mul_nonneg (hL₂_nn pair hp) (sq_nonneg _)) hS2_eq.symm
        intro pair hp
        have hz_sq : pair.1 * (RatPoly.coeff pair.2 j) ^ 2 = 0 :=
          hterm_zero _ (List.mem_map.mpr ⟨pair, hp, rfl⟩)
        have hsq : (pair.1 * RatPoly.coeff pair.2 j) ^ 2 = 0 := by
          calc
            (pair.1 * RatPoly.coeff pair.2 j) ^ 2 =
                pair.1 * (pair.1 * (RatPoly.coeff pair.2 j) ^ 2) := by ring
            _ = 0 := by rw [hz_sq, mul_zero]
        exact sq_eq_zero_iff.mp hsq
  have hS2_odd : RatPoly.coeff S₂ e = 0 := by
    dsimp only [S₂]
    rw [sqPairPoly_coeff]
    have hmap_zero : ∀ pair ∈ L₂, pair.1 * RatPoly.coeff (RatPoly.mul pair.2 pair.2) e = 0 := by
      intro ⟨c, p⟩ hp
      rw [RatPoly.coeff_mul, Finset.mul_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_le : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hil : 2 * i < e
      · have hz := hvanish i hil (c, p) hp
        change c * RatPoly.coeff p i = 0 at hz
        calc
          c * (RatPoly.coeff p i * RatPoly.coeff p (e - i))
              = (c * RatPoly.coeff p i) * RatPoly.coeff p (e - i) := by ring
          _ = 0 := by rw [hz, zero_mul]
      · have hir : 2 * (e - i) < e := by omega
        have hz := hvanish (e - i) hir (c, p) hp
        change c * RatPoly.coeff p (e - i) = 0 at hz
        calc
          c * (RatPoly.coeff p i * RatPoly.coeff p (e - i))
              = RatPoly.coeff p i * (c * RatPoly.coeff p (e - i)) := by ring
          _ = 0 := by rw [hz, mul_zero]
    exact list_sum_eq_zero_of_all L₂ _ hmap_zero
  have hprod_zero : RatPoly.coeff S₁ 0 * Δ = 0 := by
    rw [← hmul_eq, hcoeff_eq e, hS2_odd]
  have hS1_ge1 : 1 ≤ RatPoly.coeff S₁ 0 := by
    dsimp only [S₁]
    rw [RatPoly.coeff_add, RatPoly.coeff_cons_zero]
    have h0 := sqPairPoly_coeff0_nonneg L₁ (exprToSqPairs_nonneg s₁ W)
    linarith
  have hΔ0 : Δ = 0 := (mul_eq_zero.mp hprod_zero).resolve_left (by linarith)
  exact hΔ hΔ0

/-- Complete single-vertex step graphon with edge density `1`. -/
def complete1Graphon : StepGraphon 1 where
  w := fun _ _ => 1
  symm := fun _ _ => rfl
  nonneg := fun _ _ => by norm_num
  le_one := fun _ _ => by norm_num

/-- Every graph `G` evaluates to homomorphism density `1` on `complete1Graphon`. -/
theorem homDensity_complete1 {V : Nat} (G : SimpleFiniteGraph V) :
    homDensity G complete1Graphon = 1 := by
  unfold homDensity
  let f0 : Fin V → Fin 1 := fun _ => 0
  have huniq : (Finset.univ : Finset (Fin V → Fin 1)) = {f0} := by
    ext φ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext v
    exact Fin.eq_zero (φ v)
  have hprod1 : ∀ es : List (Fin V × Fin V),
      (es.map fun e => complete1Graphon.w (f0 e.1) (f0 e.2)).prod = 1 := by
    intro es
    induction es with
    | nil => simp
    | cons _ _ ih => simp [complete1Graphon, ih]
  rw [huniq, Finset.sum_singleton, hprod1]
  simp

/-- Every odd-edge path `edgePath (2 * k + 1)` (`k ≥ 1`, starting at `P_3` and including `P_5+`)
escapes continuous-graphon `(1 + SoS)SoS` for EVERY rational scalar `lam : ℚ`. -/
theorem odd_path_not_in_one_plus_sos_sos (k : Nat) (hk : 1 ≤ k) (lam : ℚ) :
    ¬ InOnePlusSoSSoS (fun {_N} W =>
      lam * homDensity (edgePath (2 * k + 1)) W - (homDensity k2Graph W) ^ (2 * k + 1)) := by
  have hcnt : (edgePath (2 * k + 1)).edgeCount = 2 * k + 1 := edgePath_edgeCount (2 * k + 1)
  have hobs := graphon_one_plus_sos_sos_odd_obstruction (edgePath (2 * k + 1))
    (by rw [hcnt]; omega) lam
  have hfn : (fun {N : Nat} (W : StepGraphon N) =>
      lam * homDensity (edgePath (2 * k + 1)) W - (homDensity k2Graph W) ^ (2 * k + 1)) =
      (fun {N : Nat} (W : StepGraphon N) =>
        lam * homDensity (edgePath (2 * k + 1)) W -
          (homDensity k2Graph W) ^ (edgePath (2 * k + 1)).edgeCount) := by
    funext N W
    rw [hcnt]
  rw [hfn]
  refine hobs ?_
  by_cases hlam : lam = 1
  · subst hlam
    refine ⟨2, by omega, halfCliqueGraphon, ?_⟩
    rw [hcnt, one_mul]
    exact edgePath_gap_halfClique_ne_zero (2 * k + 1) (by omega)
  · refine ⟨1, by omega, complete1Graphon, ?_⟩
    rw [homDensity_complete1 (edgePath (2 * k + 1)), homDensity_complete1 k2Graph, one_pow, mul_one]
    exact sub_ne_zero.mpr hlam

/-- `K_{5,5} \setminus C_{10}` (`15` edges) escapes continuous-graphon `(1 + SoS)SoS` for EVERY
rational scalar `lam : ℚ`. -/
theorem k55MinusC10_not_in_one_plus_sos_sos (lam : ℚ) :
    ¬ InOnePlusSoSSoS (fun {_N} W =>
      lam * homDensity k55MinusC10 W - (homDensity k2Graph W) ^ 15) := by
  have hcnt : k55MinusC10.edgeCount = 15 := canonical_graph_edge_degree_witness.2.2.2.2.1
  rw [← hcnt]
  refine graphon_one_plus_sos_sos_odd_obstruction k55MinusC10 (by rw [hcnt]) lam ?_
  by_cases hlam : lam = 1
  · subst hlam
    refine ⟨2, by omega, halfCliqueGraphon, ?_⟩
    rw [hcnt, one_mul]
    exact k55MinusC10_gap_halfClique_ne_zero
  · refine ⟨1, by omega, complete1Graphon, ?_⟩
    rw [homDensity_complete1 k55MinusC10, homDensity_complete1 k2Graph, one_pow, mul_one]
    exact sub_ne_zero.mpr hlam

/-! ## Section 4: `3`-Edge Flag-`SoS` Dual for `P_3` (`{0, 1}` Rooted Types Permitted) -/

/-- Canonical `3`-edge graph isomorphism classes appearing in `Flag-SoS` duals for `t(P_3)`. -/
inductive ThreeEdgeType where
  -- Three-edge path `P_3`.
  | p3
  -- Three disjoint edges `3 K_2`.
  | threeK2
  -- Two-edge path plus isolated edge `P_2 + K_2`.
  | p2PlusK2
  -- Three-star `K_{1,3}`.
  | k13
  -- Triangle `C_3`.
  | c3
  deriving DecidableEq, Repr

/-- Explicit dual linear functional `p3Dual3Edge` (`P_3 ↦ 0`, `3K_2 ↦ 1`, `P_2 + K_2 ↦ 2`,
`K_{1,3} ↦ 8`, `C_3 ↦ 0`) separating `t(P_3) - t(K_2)^3` (`0 - 1 = -1 < 0`) while satisfying
positive semidefiniteness on rooted `3`-edge Flag-`SoS` blocks. -/
def p3Dual3Edge : ThreeEdgeType → ℤ
  | .p3 => 0
  | .threeK2 => 1
  | .p2PlusK2 => 2
  | .k13 => 8
  | .c3 => 0

/-- Gluing type obtained by pairing two `1`-extra-edge flags over root type `K_2 ∪ S` (`|S| = s`
isolated root vertices; basis indices `x₀, x₁`, `y r`, and free edge `z`). -/
def p3DualGlued3Edge (s : Nat) (a b : Fin (s + 3)) : ThreeEdgeType :=
  if a.val = 0 then
    if b.val = 0 then .k13 else if b.val = 1 then .p3 else .p2PlusK2
  else if a.val = 1 then
    if b.val = 0 then .p3 else if b.val = 1 then .k13 else .p2PlusK2
  else if b.val = 0 ∨ b.val = 1 then
    .p2PlusK2
  else if a.val = s + 2 ∨ b.val = s + 2 then
    .threeK2
  else if a = b then
    .p2PlusK2
  else
    .threeK2

/-- Helper decomposing a sum over `Fin (s + 3)` into indices `0, 1`, interior `Fin s`, and `s + 2`. -/
private theorem sum_fin_s_plus_3 (s : Nat) (f : Fin (s + 3) → ℚ) :
    (∑ i : Fin (s + 3), f i) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
        (∑ r : Fin s, f ⟨r.val + 2, by omega⟩) + f ⟨s + 2, by omega⟩ := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have heq : (∑ r : Fin s, f r.succ.succ.castSucc) = ∑ r : Fin s, f ⟨r.val + 2, by omega⟩ :=
    Finset.sum_congr rfl fun r _ => congrArg f (Fin.ext (by simp))
  have h0 : (0 : Fin (s + 2)).castSucc = ⟨0, by omega⟩ := Fin.ext rfl
  have h1 : (0 : Fin (s + 1)).succ.castSucc = ⟨1, by omega⟩ := Fin.ext rfl
  have hl : Fin.last (s + 2) = ⟨s + 2, by omega⟩ := Fin.ext rfl
  rw [heq, h0, h1, hl]
  ring

/-- Exact arbitrary-root-size (`∀ s : Nat`) quadratic PSD identity for `p3Dual3Edge` paired across
the `1`-extra-edge basis `{x₀, x₁, y_0, ..., y_{s-1}, z}` over root `K_2 ∪ S`. -/
theorem p3Dual_flag_quadratic_identity (s : Nat) (x₀ x₁ z : ℚ) (y : Fin s → ℚ) :
    let v : Fin (s + 3) → ℚ := fun i =>
      if hi0 : i.val = 0 then x₀
      else if hi1 : i.val = 1 then x₁
      else if his : i.val < s + 2 then y ⟨i.val - 2, by omega⟩
      else z
    (∑ i : Fin (s + 3), ∑ j : Fin (s + 3), (p3Dual3Edge (p3DualGlued3Edge s i j) : ℚ) * v i * v j) =
      4 * (x₀ - x₁) ^ 2 + (2 * (x₀ + x₁) + (∑ r : Fin s, y r) + z) ^ 2 +
        ∑ r : Fin s, (y r) ^ 2 := by
  intro v
  let coeffMat : Fin (s + 3) → Fin (s + 3) → ℚ := fun i j =>
    (p3Dual3Edge (p3DualGlued3Edge s i j) : ℚ)
  let sumAll : ℚ := x₀ + x₁ + (∑ r : Fin s, y r) + z
  have hv0 : v ⟨0, by omega⟩ = x₀ := by simp [v]
  have hv1 : v ⟨1, by omega⟩ = x₁ := by simp [v]
  have hvz : v ⟨s + 2, by omega⟩ = z := by simp [v]
  have hvy : ∀ r : Fin s, v ⟨r.val + 2, by omega⟩ = y r := by
    intro r
    have hne0 : ¬ (r.val + 2 = 0) := by omega
    have hne1 : ¬ (r.val + 2 = 1) := by omega
    have hlt : r.val + 2 < s + 2 := by omega
    simp [v, hne0, hne1, hlt]
  have hsum_v : (∑ j : Fin (s + 3), v j) = sumAll := by
    rw [sum_fin_s_plus_3 s v, hv0, hv1, hvz]
    simp only [sumAll, hvy]
  have hrow0 : (∑ j : Fin (s + 3), coeffMat ⟨0, by omega⟩ j * v j) =
      8 * x₀ + 2 * ((∑ r : Fin s, y r) + z) := by
    rw [sum_fin_s_plus_3 s (fun j => coeffMat ⟨0, by omega⟩ j * v j)]
    have hy_sum : (∑ r : Fin s, coeffMat ⟨0, by omega⟩ ⟨r.val + 2, by omega⟩ *
        v ⟨r.val + 2, by omega⟩) = 2 * ∑ r : Fin s, y r := by
      calc
        (∑ r : Fin s, coeffMat ⟨0, by omega⟩ ⟨r.val + 2, by omega⟩ * v ⟨r.val + 2, by omega⟩)
            = ∑ r : Fin s, 2 * y r := by
              refine Finset.sum_congr rfl fun r _ => ?_
              have hne0 : ¬ (r.val + 2 = 0) := by omega
              have hne1 : ¬ (r.val + 2 = 1) := by omega
              simp [coeffMat, p3DualGlued3Edge, p3Dual3Edge, hne0, hne1, hvy r]
        _ = 2 * ∑ r : Fin s, y r := by rw [← Finset.mul_sum]
    have hc00 : coeffMat ⟨0, by omega⟩ ⟨0, by omega⟩ = 8 := by
      simp [coeffMat, p3DualGlued3Edge, p3Dual3Edge]
    have hc01 : coeffMat ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
      simp [coeffMat, p3DualGlued3Edge, p3Dual3Edge]
    have hc0z : coeffMat ⟨0, by omega⟩ ⟨s + 2, by omega⟩ = 2 := by
      have hne0 : ¬ (s + 2 = 0) := by omega
      have hne1 : ¬ (s + 2 = 1) := by omega
      simp [coeffMat, p3DualGlued3Edge, p3Dual3Edge, hne0, hne1]
    rw [hc00, hc01, hc0z, hv0, hvz, hy_sum]
    ring
  have hrow1 : (∑ j : Fin (s + 3), coeffMat ⟨1, by omega⟩ j * v j) =
      8 * x₁ + 2 * ((∑ r : Fin s, y r) + z) := by
    rw [sum_fin_s_plus_3 s (fun j => coeffMat ⟨1, by omega⟩ j * v j)]
    have hy_sum : (∑ r : Fin s, coeffMat ⟨1, by omega⟩ ⟨r.val + 2, by omega⟩ *
        v ⟨r.val + 2, by omega⟩) = 2 * ∑ r : Fin s, y r := by
      calc
        (∑ r : Fin s, coeffMat ⟨1, by omega⟩ ⟨r.val + 2, by omega⟩ * v ⟨r.val + 2, by omega⟩)
            = ∑ r : Fin s, 2 * y r := by
              refine Finset.sum_congr rfl fun r _ => ?_
              have hne0 : ¬ (r.val + 2 = 0) := by omega
              have hne1 : ¬ (r.val + 2 = 1) := by omega
              simp [coeffMat, p3DualGlued3Edge, p3Dual3Edge, hne0, hne1, hvy r]
        _ = 2 * ∑ r : Fin s, y r := by rw [← Finset.mul_sum]
    have hc10 : coeffMat ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 := by
      simp [coeffMat, p3DualGlued3Edge, p3Dual3Edge]
    have hc11 : coeffMat ⟨1, by omega⟩ ⟨1, by omega⟩ = 8 := by
      simp [coeffMat, p3DualGlued3Edge, p3Dual3Edge]
    have hc1z : coeffMat ⟨1, by omega⟩ ⟨s + 2, by omega⟩ = 2 := by
      have hne0 : ¬ (s + 2 = 0) := by omega
      have hne1 : ¬ (s + 2 = 1) := by omega
      simp [coeffMat, p3DualGlued3Edge, p3Dual3Edge, hne0, hne1]
    rw [hc10, hc11, hc1z, hv1, hvz, hy_sum]
    ring
  have hrowz : (∑ j : Fin (s + 3), coeffMat ⟨s + 2, by omega⟩ j * v j) =
      2 * (x₀ + x₁) + (∑ r : Fin s, y r) + z := by
    have hcz : ∀ j : Fin (s + 3), coeffMat ⟨s + 2, by omega⟩ j =
        if j.val = 0 ∨ j.val = 1 then 2 else 1 := by
      intro j
      have h0n : ¬ (s + 2 = 0) := by omega
      have h1n : ¬ (s + 2 = 1) := by omega
      by_cases hj0 : j.val = 0
      · dsimp only [coeffMat, p3DualGlued3Edge]
        simp only [h0n, h1n, hj0, ↓reduceIte, true_or, p3Dual3Edge]
        norm_num
      · by_cases hj1 : j.val = 1
        · dsimp only [coeffMat, p3DualGlued3Edge]
          simp only [h0n, h1n, hj0, hj1, ↓reduceIte, or_true, p3Dual3Edge]
          norm_num
        · dsimp only [coeffMat, p3DualGlued3Edge]
          simp only [h0n, h1n, hj0, hj1, ↓reduceIte, or_self, or_true, true_or, p3Dual3Edge]
          norm_num
    calc
      (∑ j : Fin (s + 3), coeffMat ⟨s + 2, by omega⟩ j * v j)
          = ∑ j : Fin (s + 3), (v j + (if j.val = 0 ∨ j.val = 1 then v j else 0)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hcz j]
            split_ifs <;> ring
      _ = (∑ j : Fin (s + 3), v j) + (x₀ + x₁) := by
            rw [Finset.sum_add_distrib, hsum_v]
            congr 1
            rw [sum_fin_s_plus_3 s (fun j => if j.val = 0 ∨ j.val = 1 then v j else 0)]
            have h0s : (∑ r : Fin s, (if (r.val + 2 = 0 ∨ r.val + 2 = 1) then
                v ⟨r.val + 2, by omega⟩ else 0)) = 0 := by
              refine Finset.sum_eq_zero fun r _ => by
                simp only [show ¬ r.val + 2 = 0 by omega, show ¬ r.val + 2 = 1 by omega,
                  or_self, ↓reduceIte]
            have h_0 : (if ((⟨0, by omega⟩ : Fin (s + 3)).val = 0 ∨
                (⟨0, by omega⟩ : Fin (s + 3)).val = 1) then v ⟨0, by omega⟩ else 0) = x₀ := by
              simp only [Fin.val_mk, true_or, ↓reduceIte]
              exact hv0
            have h_1 : (if ((⟨1, by omega⟩ : Fin (s + 3)).val = 0 ∨
                (⟨1, by omega⟩ : Fin (s + 3)).val = 1) then v ⟨1, by omega⟩ else 0) = x₁ := by
              simp only [Fin.val_mk, or_true, ↓reduceIte]
              exact hv1
            have h_z : (if ((⟨s + 2, by omega⟩ : Fin (s + 3)).val = 0 ∨
                (⟨s + 2, by omega⟩ : Fin (s + 3)).val = 1) then v ⟨s + 2, by omega⟩ else 0) = 0 := by
              simp only [show ¬ s + 2 = 0 by omega, show ¬ s + 2 = 1 by omega, or_self, ↓reduceIte]
            rw [h_0, h_1, h_z, h0s]
            ring
      _ = 2 * (x₀ + x₁) + (∑ r : Fin s, y r) + z := by
            rw [hsum_v]
            change (x₀ + x₁ + (∑ r : Fin s, y r) + z) + (x₀ + x₁) = _
            ring
  have hrowy : ∀ r : Fin s, (∑ j : Fin (s + 3), coeffMat ⟨r.val + 2, by omega⟩ j * v j) =
      2 * (x₀ + x₁) + (∑ r' : Fin s, y r') + z + y r := by
    intro r
    let ir : Fin (s + 3) := ⟨r.val + 2, by omega⟩
    have hcr : ∀ j : Fin (s + 3), coeffMat ir j =
        1 + (if j.val = 0 ∨ j.val = 1 ∨ j = ir then 1 else 0) := by
      intro j
      have hir0 : ¬ (ir.val = 0) := by simp [ir]
      have hir1 : ¬ (ir.val = 1) := by simp [ir]
      have hirs : ¬ (ir.val = s + 2) := by simp [ir]; omega
      by_cases hj0 : j.val = 0
      · have hjne : j ≠ ir := fun h => hir0 (h ▸ hj0)
        dsimp only [coeffMat, p3DualGlued3Edge]
        simp only [hir0, hir1, hj0, hjne, ↓reduceIte, true_or, or_true, p3Dual3Edge]
        norm_num
      · by_cases hj1 : j.val = 1
        · have hjne : j ≠ ir := fun h => hir1 (h ▸ hj1)
          dsimp only [coeffMat, p3DualGlued3Edge]
          simp only [hir0, hir1, hj0, hj1, hjne, ↓reduceIte, or_true, p3Dual3Edge]
          norm_num
        · by_cases hjs : j.val = s + 2
          · have hjne : j ≠ ir := fun h => hirs (h ▸ hjs)
            dsimp only [coeffMat, p3DualGlued3Edge]
            simp only [hir0, hir1, hirs, hj0, hj1, hjs, hjne, ↓reduceIte, or_self, or_true,
              p3Dual3Edge]
            norm_num
          · by_cases hjr : j = ir
            · subst hjr
              dsimp only [coeffMat, p3DualGlued3Edge]
              simp only [hir0, hir1, hirs, ↓reduceIte, or_self, or_true, p3Dual3Edge]
              norm_num
            · have hirj : ir ≠ j := fun h => hjr h.symm
              dsimp only [coeffMat, p3DualGlued3Edge]
              simp only [hir0, hir1, hirs, hj0, hj1, hjs, hjr, hirj, ↓reduceIte, or_self,
                p3Dual3Edge]
              norm_num
    calc
      (∑ j : Fin (s + 3), coeffMat ir j * v j)
          = ∑ j : Fin (s + 3), (v j + (if j.val = 0 ∨ j.val = 1 ∨ j = ir then v j else 0)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hcr j]
            split_ifs <;> ring
      _ = (∑ j : Fin (s + 3), v j) +
            ∑ j : Fin (s + 3), (if j.val = 0 ∨ j.val = 1 ∨ j = ir then v j else 0) :=
          Finset.sum_add_distrib
      _ = sumAll + (x₀ + x₁ + y r) := by
            rw [hsum_v]
            congr 1
            rw [sum_fin_s_plus_3 s (fun j => if j.val = 0 ∨ j.val = 1 ∨ j = ir then v j else 0)]
            have hys : (∑ q : Fin s, (if (q.val + 2 = 0 ∨ q.val + 2 = 1 ∨
                (⟨q.val + 2, by omega⟩ : Fin (s + 3)) = ir) then v ⟨q.val + 2, by omega⟩ else 0)) =
                y r := by
              rw [Finset.sum_eq_single r]
              · simp [ir, hvy r]
              · intro q _ hq
                have hne : (⟨q.val + 2, by omega⟩ : Fin (s + 3)) ≠ ir := by
                  intro h; exact hq (Fin.ext (by simpa [ir] using congrArg Fin.val h))
                simp [hne, show ¬ q.val + 2 = 0 by omega, show ¬ q.val + 2 = 1 by omega]
              · intro hr
                exact absurd (Finset.mem_univ r) hr
            have hs_ne : (⟨s + 2, by omega⟩ : Fin (s + 3)) ≠ ir := by
              intro h; have := congrArg Fin.val h; simp [ir] at this; omega
            rw [hys, hv0, hv1]
            simp [hs_ne, show ¬ s + 2 = 0 by omega, show ¬ s + 2 = 1 by omega, add_assoc]
      _ = 2 * (x₀ + x₁) + (∑ r' : Fin s, y r') + z + y r := by simp only [sumAll]; ring
  have houter : (∑ i : Fin (s + 3), ∑ j : Fin (s + 3), coeffMat i j * v i * v j) =
      ∑ i : Fin (s + 3), (∑ j : Fin (s + 3), coeffMat i j * v j) * v i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      (∑ j : Fin (s + 3), coeffMat i j * v i * v j)
          = ∑ j : Fin (s + 3), (coeffMat i j * v j) * v i := by
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ j : Fin (s + 3), coeffMat i j * v j) * v i := (Finset.sum_mul _ _ _).symm
  rw [houter, sum_fin_s_plus_3 s (fun i => (∑ j : Fin (s + 3), coeffMat i j * v j) * v i)]
  rw [hrow0, hrow1, hrowz, hv0, hv1, hvz]
  have hy_outer : (∑ r : Fin s, (∑ j : Fin (s + 3), coeffMat ⟨r.val + 2, by omega⟩ j * v j) *
      v ⟨r.val + 2, by omega⟩) =
      (2 * (x₀ + x₁) + (∑ r' : Fin s, y r') + z) * (∑ r : Fin s, y r) + ∑ r : Fin s, (y r) ^ 2 := by
    calc
      (∑ r : Fin s, (∑ j : Fin (s + 3), coeffMat ⟨r.val + 2, by omega⟩ j * v j) *
          v ⟨r.val + 2, by omega⟩)
          = ∑ r : Fin s, ((2 * (x₀ + x₁) + (∑ r' : Fin s, y r') + z) * y r + (y r) ^ 2) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [hrowy r, hvy r]
            ring
      _ = (∑ r : Fin s, (2 * (x₀ + x₁) + (∑ r' : Fin s, y r') + z) * y r) +
            ∑ r : Fin s, (y r) ^ 2 := Finset.sum_add_distrib
      _ = (2 * (x₀ + x₁) + (∑ r' : Fin s, y r') + z) * (∑ r : Fin s, y r) +
            ∑ r : Fin s, (y r) ^ 2 := by rw [← Finset.mul_sum]
  rw [hy_outer]
  ring

/-- Nonnegativity corollary: `p3Dual_flag_quadratic_identity` defines a PSD quadratic form for
arbitrary isolated-root counts `s`. -/
theorem p3Dual_flag_quadratic_nonneg (s : Nat) (x₀ x₁ z : ℚ) (y : Fin s → ℚ) :
    let v : Fin (s + 3) → ℚ := fun i =>
      if hi0 : i.val = 0 then x₀
      else if hi1 : i.val = 1 then x₁
      else if his : i.val < s + 2 then y ⟨i.val - 2, by omega⟩
      else z
    0 ≤ ∑ i : Fin (s + 3), ∑ j : Fin (s + 3), (p3Dual3Edge (p3DualGlued3Edge s i j) : ℚ) * v i * v j := by
  dsimp only
  rw [p3Dual_flag_quadratic_identity s x₀ x₁ z y]
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Exact integer Cholesky factor matrix entry (`4 × 5` matrix `V` with `Vᵀ V = M₅`) for the
`s = 2` (`5 × 5`) `p3Dual3Edge` Gram matrix. -/
def p3DualCholeskyEntry : Fin 4 → Fin 5 → ℤ
  | 0, 0 => 2
  | 0, 1 => -2
  | 0, _ => 0
  | 1, 0 => 2
  | 1, 1 => 2
  | 1, _ => 1
  | 2, 2 => 1
  | 2, _ => 0
  | 3, 3 => 1
  | 3, _ => 0

/-- Choice-free `decide` witness verifying that `p3Dual3Edge` separates `P_3` from `3 K_2` and
matches the exact integer Gram factorization `Vᵀ V` on `s = 2` (`5 × 5` flag matrix). -/
theorem p3_dual_matrix_psd_witness_int :
    p3Dual3Edge .p3 - p3Dual3Edge .threeK2 = -1 ∧
    p3Dual3Edge .k13 = 8 ∧
    p3Dual3Edge .p2PlusK2 = 2 ∧
    p3Dual3Edge .c3 = 0 ∧
    (List.finRange 5).all (fun i =>
      (List.finRange 5).all fun j =>
        let dot := (List.finRange 4).foldl (fun acc r =>
          acc + p3DualCholeskyEntry r i * p3DualCholeskyEntry r j) 0
        decide (p3Dual3Edge (p3DualGlued3Edge 2 i j) = dot)) = true := by
  decide

end PNP.GraphDensityNonSoSAndBRSTCore
