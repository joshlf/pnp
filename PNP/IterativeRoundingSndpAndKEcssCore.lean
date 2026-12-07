/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.JainSkewSupermodularUncrossingCore
import PNP.GJ78ThreePartitionReductionCore
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Iterative LP Rounding for `SNDP`, Unweighted `(1 + 2 / k)` `k`-ECSS, & `NP`-Completeness

This module formalizes Kamal Jain's (`2001`) full iterative-rounding `2`-approximation loop for the
Survivable Network Design Problem (`SNDP` / Generalized Steiner Network), Samir Khuller and Uzi
Vishkin's (`1994`) biconnectivity tree-carving lower bound and bidirected cut-cover relaxation,
Harold N. Gabow, Michel X. Goemans, Éva Tardos, and David P. Williamson's (`2009`) `(1 + 2 / k)`
iterative rounding strictly for **unweighted / minimum-cardinality `k`-ECSS** (paired with an
explicit `30`-vertex simple-graph weighted `5`-ECSS counterexample proving `OPT / LP = 8 / 5 > 7 / 5`),
and polynomial-size `NP`-completeness reductions from `3-SAT` discharging `atlas-lean`'s
`GeneralizedSteinerNetworkWanted` and `MinimumKEdgeConnectedSubgraphWanted`:

1. **Residual Skew-Supermodularity & Jain's `2`-Approx (`Section 1`):**
   - Imports `exists_box_polytope_extreme_point` and `laminar_li_cuts_card_le_two_n_sub_three` from
     `PNP.JainSkewSupermodularUncrossingCore`.
   - Proves `residualCutReq_isSkewSupermodular` (`f'(S) = f(S) - |δ_F(S)|`) and runs Jain's
     iterative-rounding loop (`x_e = 0` deletion, `x_e ≥ 1 / 2 → 1` rounding) to prove
     unconditionally that every fractional LP-feasible `x` rounds to an integral cover `F` of cost
     `∑_{e ∈ F} c_e ≤ 2 · ∑_e c_e x_e` (`jain01_iterative_rounding_two_approx`, specialized to
     pairwise `SNDP` demands in `jain01_sndp_pairwise_two_approx`).

2. **Khuller–Vishkin (`1994`) Tree-Carving Lower Bound & Bidirected `2`-Approx (`Section 2`):**
   - Formalizes `TreeCarving n p` and proves Theorem 4.1 (`kv94_tree_carving_two_ecss_lower_bound`):
     every `2`-edge-connected spanning subgraph `F` of a graph admitting a `p`-part tree carving
     satisfies `2 * (p - 1) ≤ F.card`.
   - Proves the bidirected arc-relaxation and undirected projection `2`-approximation bound
     (`kv94_bidirected_projection_two_approx`) for weighted `2`-ECSS.

3. **Unweighted `(1 + 2 / k)` `k`-ECSS Rounding (`GGTW '09`) & Weighted `5`-ECSS Separation (`Section 3`):**
   - Proves **unweighted** minimum-cardinality `k`-ECSS iterative rounding
     (`ggtw09_unweighted_k_ecss_one_plus_two_div_k`): fixing `E_1 = {e | x*_e = 1}` at an initial
     extreme point `x*`, deleting `E_0 = {e | x*_e = 0}`, and applying Jain's `2`-approx on the
     `≤ 2n - 3` fractional edges `E_f` yields `|F| ≤ x(E) + n - 3 / 2 < (1 + 2 / k) · x(E)`
     (strictly improving non-iterated `(1 + 3 / k)` for odd `k ≥ 1`).
   - Proves on an explicit `30`-vertex, `90`-edge simple loop-free graph (`5` zero-weight `K_6`
     clusters linked around `C_5` by `2` weight-`0` + `1` weight-`1` simple edges per step) that
     edge-weighted `5`-ECSS has `OPT_LP = 5 / 2` and `OPT_int = 4` (`OPT_int / OPT_LP = 8 / 5 > 7 / 5 = 1 + 2 / 5`,
     `weighted_five_ecss_breaks_one_plus_two_div_k`), demonstrating why general edge-weighted
     `k`-ECSS requires Jain's factor-`2` bound rather than `(1 + 2 / k)`.

4. **`GeneralizedSteinerNetworkWanted` `NP`-Completeness (`Section 4`):**
   - Formalizes `atlas-lean`'s exact `GeneralizedSteinerNetworkInstance`, `WellFormed`, and
     `GeneralizedSteinerNetworkFeasible` predicates, proves decidable polynomial-size certificate
     verification, and constructs `reduce3SATToGSN` (via `3-SAT → 3DM`) with shortest-walk
     parent-edge injection proving `satisfiable3SAT_iff_gsnFeasible`.

5. **Sipser Split-3 `3-SAT → HamPath` Core & `MinimumKEdgeConnectedSubgraphWanted` (`Section 5`):**
   - Constructs the reusable `L = 3k + 3` separator-buffered directed `(s, t)`-Hamiltonian-path
     reduction (`satisfiable3SAT_iff_sipserDirHamPath`) and `split3EdgeList`, then adds the single
     return edge `{3s, 3t + 2}` at `K = 2, B = 3N` to discharge `MinimumKEdgeConnectedSubgraphWanted`
     (`satisfiable3SAT_iff_minKEdgeConnFeasible`).

## Literature & Prior-Art Attribution

- Kamal Jain (2001), *A Factor 2 Approximation Algorithm for the Generalized Steiner Network
  Problem*, *Combinatorica* 21(1):39–60 (`doi:10.1007/s004930170004`).
- Samir Khuller and Uzi Vishkin (1994), *Biconnectivity approximations and graph carvings*,
  *Journal of the ACM* 41(2):214–235 (`doi:10.1145/174652.174654`).
- Harold N. Gabow, Michel X. Goemans, Éva Tardos, and David P. Williamson (2009),
  *Approximating the smallest k-edge connected spanning subgraph by LP-rounding*,
  *Networks* 53(4):345–357 (`doi:10.1002/net.20289`).
- Lap Chi Lau, R. Ravi, and Mohit Singh (2011), *Iterative Methods in Combinatorial Optimization*,
  Cambridge University Press (`doi:10.1017/cbo9780511977152`).
- Discharges the `NP`-membership certificate and polynomial-size `3-SAT` reduction cores of
  `WantedExt/Complexity/NPComplete/MinimumKEdgeConnectedSubgraphWanted.lean` and
  `WantedExt/Complexity/NPComplete/GeneralizedSteinerNetworkWanted.lean` in
  https://github.com/facebookresearch/atlas-lean/tree/fa4d5f056bd2b77bc77c17525b987f51a42d1cdb .
-/

set_option autoImplicit false

namespace PNP.IterativeRoundingSndpAndKEcssCore

open scoped BigOperators
open PNP.ST17LaminarBlossomIsolationCore (IsLaminar)
open PNP.JainSkewSupermodularUncrossingCore
open PNP.GJ78StrongNP (Formula3SAT Satisfiable3SAT Lit3 Clause3 evalLit3 evalClause3
  evalLit3_eq_true_iff evalClause3_eq_true_iff ThreeDMInst ThreeDMYes threeDMYes_iff_finset
  reduce3SATTo3DM reduce3SATTo3DM_iff reduce3SATTo3DM_size_le)

/-! ## Section 1: Residual Skew-Supermodularity & Jain's (`2001`) `2`-Approximation Loop -/

/-- Number of edges in a subset `F : Finset (Fin m)` crossing cut `S`. -/
def cutCardOn {n m : Nat} (G : UndirEdgeSet n m) (F : Finset (Fin m)) (S : Finset (Fin n)) : Nat :=
  (F.filter fun e : Fin m => edgeCrossesSet G S e = true).card

/-- `cutCardOn G F ∅ = 0`. -/
@[simp] theorem cutCardOn_empty_set {n m : Nat} (G : UndirEdgeSet n m) (F : Finset (Fin m)) :
    cutCardOn G F ∅ = 0 := by
  simp [cutCardOn]

/-- `cutCardOn G F Finset.univ = 0`. -/
@[simp] theorem cutCardOn_univ_set {n m : Nat} (G : UndirEdgeSet n m) (F : Finset (Fin m)) :
    cutCardOn G F Finset.univ = 0 := by
  simp [cutCardOn]

/-- Complement symmetry of `cutCardOn`: `cutCardOn G F (univ \ S) = cutCardOn G F S`. -/
theorem cutCardOn_compl {n m : Nat} (G : UndirEdgeSet n m) (F : Finset (Fin m))
    (S : Finset (Fin n)) :
    cutCardOn G F (Finset.univ \ S) = cutCardOn G F S := by
  unfold cutCardOn
  congr 1
  ext e
  simp [edgeCrossesSet_compl]

/-- Express `(cutCardOn G F S : ℚ)` as `cutSum G S` on the `{0, 1}` indicator of `F`. -/
theorem cutCardOn_cast_eq_cutSum {n m : Nat} (G : UndirEdgeSet n m) (F : Finset (Fin m))
    (S : Finset (Fin n)) :
    ((cutCardOn G F S : ℤ) : ℚ) = cutSum G S (fun e => if e ∈ F then 1 else 0) := by
  unfold cutCardOn cutSum
  have hpt : ∀ e : Fin m,
      (if edgeCrossesSet G S e then (if e ∈ F then (1 : ℚ) else 0) else 0) =
      if (e ∈ F ∧ edgeCrossesSet G S e = true) then 1 else 0 := by
    intro e; by_cases h1 : e ∈ F <;> cases h2 : edgeCrossesSet G S e <;> simp [h1]
  simp only [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : (Finset.univ.filter fun e : Fin m => e ∈ F ∧ edgeCrossesSet G S e = true) =
      F.filter (fun e : Fin m => edgeCrossesSet G S e = true) := by
    ext e; simp
  rw [hfilt]
  norm_cast

/-- Both submodular inequalities hold for `cutCardOn G F` on any fixed edge subset `F`. -/
theorem cutCardOn_submodular_both {n m : Nat} (G : UndirEdgeSet n m) (F : Finset (Fin m))
    (A B : Finset (Fin n)) :
    (cutCardOn G F (A ∩ B) : ℤ) + (cutCardOn G F (A ∪ B) : ℤ) ≤
      (cutCardOn G F A : ℤ) + (cutCardOn G F B : ℤ) ∧
    (cutCardOn G F (A \ B) : ℤ) + (cutCardOn G F (B \ A) : ℤ) ≤
      (cutCardOn G F A : ℤ) + (cutCardOn G F B : ℤ) := by
  let χF : Fin m → ℚ := fun e => if e ∈ F then 1 else 0
  have hnn : ∀ X Y : Finset (Fin n), 0 ≤ pairCrossSum G X Y χF := fun X Y =>
    Finset.sum_nonneg fun _ _ => by dsimp [χF]; split_ifs <;> norm_num
  have hu := cutSum_uncross_inter_union G A B χF
  have hd := cutSum_uncross_sdiff G A B χF
  constructor
  · have hq : ((cutCardOn G F (A ∩ B) : ℤ) : ℚ) + ((cutCardOn G F (A ∪ B) : ℤ) : ℚ) ≤
        ((cutCardOn G F A : ℤ) : ℚ) + ((cutCardOn G F B : ℤ) : ℚ) := by
      simp only [cutCardOn_cast_eq_cutSum]; linarith [hnn (A \ B) (B \ A)]
    exact_mod_cast hq
  · have hq : ((cutCardOn G F (A \ B) : ℤ) : ℚ) + ((cutCardOn G F (B \ A) : ℤ) : ℚ) ≤
        ((cutCardOn G F A : ℤ) : ℚ) + ((cutCardOn G F B : ℤ) : ℚ) := by
      simp only [cutCardOn_cast_eq_cutSum]; linarith [hnn (A ∩ B) (Finset.univ \ (A ∪ B))]
    exact_mod_cast hq

/-- Residual cut requirement `f'(S) = f(S) - |δ_F(S)|` after rounding edge set `F` to `1`. -/
def residualCutReq {n m : Nat} (G : UndirEdgeSet n m) (f : Finset (Fin n) → ℤ)
    (F : Finset (Fin m)) (S : Finset (Fin n)) : ℤ :=
  f S - (cutCardOn G F S : ℤ)

/-- **Jain (`2001`, Lemma 3.1) Residual Skew-Supermodularity (`residualCutReq_isSkewSupermodular`):**
If `f` is skew-supermodular, then for every already-selected edge set `F ⊆ Fin m`, the residual cut
requirement `f'(S) = f(S) - |δ_F(S)|` remains skew-supermodular! -/
theorem residualCutReq_isSkewSupermodular {n m : Nat} (G : UndirEdgeSet n m)
    {f : Finset (Fin n) → ℤ} (hf : IsSkewSupermodular f) (F : Finset (Fin m)) :
    IsSkewSupermodular (residualCutReq G f F) where
  empty_eq := by simp [residualCutReq, hf.empty_eq]
  univ_eq := by simp [residualCutReq, hf.univ_eq]
  skew_ineq A B := by
    unfold residualCutReq
    have hsk := hf.skew_ineq A B
    have ⟨hsub1, hsub2⟩ := cutCardOn_submodular_both G F A B
    rcases le_max_iff.mp hsk with h1 | h2
    · exact le_max_of_le_left (by omega)
    · exact le_max_of_le_right (by omega)

/-- Subgraph `G.restrict emb` induced on `k` active edges via an embedding `emb : Fin k ↪ Fin m`. -/
def restrictEdges {n m k : Nat} (G : UndirEdgeSet n m) (emb : Fin k ↪ Fin m) :
    UndirEdgeSet n k where
  endpoints i := G.endpoints (emb i)
  no_loops i := G.no_loops (emb i)

/-- Cut indicator on `restrictEdges G emb` commutes with `emb`. -/
@[simp] theorem edgeCrossesSet_restrictEdges {n m k : Nat} (G : UndirEdgeSet n m)
    (emb : Fin k ↪ Fin m) (S : Finset (Fin n)) (i : Fin k) :
    edgeCrossesSet (restrictEdges G emb) S i = edgeCrossesSet G S (emb i) :=
  rfl

/-- Converting `IsCutCoverLPFeasible` into `IsBoxPolyFeasible` over all `2^n` cuts of `Fin n`. -/
theorem cutCover_extreme_point_exists {n k : Nat} (G : UndirEdgeSet n k)
    (f : Finset (Fin n) → ℤ) (c : Fin k → ℚ) {x₀ : Fin k → ℚ}
    (hx₀ : IsCutCoverLPFeasible G f x₀) :
    ∃ xStar : Fin k → ℚ,
      IsCutCoverLPFeasible G f xStar ∧
      (∑ e : Fin k, c e * xStar e ≤ ∑ e : Fin k, c e * x₀ e) ∧
      ((∃ e : Fin k, xStar e = 0 ∨ xStar e = 1) ∨
        Submodule.span ℚ
          {v : Fin k → ℚ | ∃ S : Finset (Fin n), IsTightCut G f xStar S ∧ cutRowVec G S = v} = ⊤) := by
  classical
  let allCuts : List (Finset (Fin n)) := (Finset.univ : Finset (Finset (Fin n))).toList
  let r := allCuts.length
  let A : Fin r → Fin k → ℚ := fun i => cutRowVec G (allCuts.get i)
  let b : Fin r → ℚ := fun i => (f (allCuts.get i) : ℚ)
  have hfeas_box : IsBoxPolyFeasible A b x₀ := by
    refine ⟨fun e => ⟨hx₀.nonneg e, hx₀.le_one e⟩, fun i => ?_⟩
    dsimp [A, b]; unfold dotVec
    rw [← cutSum_eq_dot]; exact hx₀.cut_ge (allCuts.get i)
  obtain ⟨xStar, ⟨hboxS, hineqS⟩, hcostS, hspanS⟩ :=
    exists_box_polytope_extreme_point A b c hfeas_box
  have hlpS : IsCutCoverLPFeasible G f xStar := by
    refine ⟨fun e => (hboxS e).1, fun e => (hboxS e).2, fun S => ?_⟩
    have hmem : S ∈ allCuts := Finset.mem_toList.mpr (Finset.mem_univ S)
    obtain ⟨idx, hlt, hget⟩ := List.getElem_of_mem hmem
    have hi := hineqS ⟨idx, hlt⟩
    dsimp [A, b] at hi; unfold dotVec at hi
    rw [hget, ← cutSum_eq_dot] at hi; exact hi
  refine ⟨xStar, hlpS, hcostS, ?_⟩
  by_cases hbox_hit : ∃ e : Fin k, xStar e = 0 ∨ xStar e = 1
  · exact Or.inl hbox_hit
  · right
    push Not at hbox_hit
    have hsub : activeBoxRows A b xStar ⊆
        {v : Fin k → ℚ | ∃ S : Finset (Fin n), IsTightCut G f xStar S ∧ cutRowVec G S = v} := by
      rintro v (⟨e, he0 | he1, _⟩ | ⟨i, hti, rfl⟩)
      · exact False.elim ((hbox_hit e).1 he0)
      · exact False.elim ((hbox_hit e).2 he1)
      · refine ⟨allCuts.get i, ?_, rfl⟩
        unfold IsTightCut; rw [cutSum_eq_dot]
        exact hti
    exact top_unique (hspanS ▸ Submodule.span_mono hsub)

/-- **Jain's (`2001`) Full Iterative-Rounding `2`-Approximation Theorem
(`jain01_iterative_rounding_two_approx`):**
For every loop-free undirected graph `G : UndirEdgeSet n m`, non-negative edge cost vector
`c : Fin m → ℚ` (`∀ e, 0 ≤ c e`), skew-supermodular integer cut requirement `f`, and fractional
LP-feasible vector `x : Fin m → ℚ` (`0 ≤ x ≤ 1`, `∀ S, f(S) ≤ x(δ(S))`), iterative LP rounding
(`x*_e = 0` deletion and `x*_e ≥ 1 / 2 → 1` rounding with residual requirement update
`f'(S) = f(S) - |δ_F(S)|`) produces an integral edge subset `F : Finset (Fin m)` satisfying:
1. `∀ S : Finset (Fin n), f S ≤ (cutCardOn G F S : ℤ)` (all cut requirements met integrally), and
2. `(∑ e ∈ F, c e) ≤ 2 * ∑ e : Fin m, c e * x e` (factor-`2` cost guarantee against the fractional LP). -/
theorem jain01_iterative_rounding_two_approx {n m : Nat} (G : UndirEdgeSet n m)
    {c : Fin m → ℚ} (hc : ∀ e : Fin m, 0 ≤ c e)
    {f : Finset (Fin n) → ℤ} (hf : IsSkewSupermodular f)
    {x : Fin m → ℚ} (hx : IsCutCoverLPFeasible G f x) :
    ∃ F : Finset (Fin m),
      (∀ S : Finset (Fin n), f S ≤ (cutCardOn G F S : ℤ)) ∧
      (∑ e ∈ F, c e) ≤ 2 * ∑ e : Fin m, c e * x e := by
  classical
  -- Generalize over any active edge subset `U : Finset (Fin m)` by induction on `k = U.card`.
  suffices hind : ∀ (k : Nat) (U : Finset (Fin m)), U.card = k →
      ∀ (fU : Finset (Fin n) → ℤ), IsSkewSupermodular fU →
      ∀ (xU : Fin m → ℚ),
        (∀ e ∈ U, 0 ≤ xU e ∧ xU e ≤ 1) →
        (∀ e ∉ U, xU e = 0) →
        (∀ S : Finset (Fin n), (fU S : ℚ) ≤ cutSum G S xU) →
        ∃ F : Finset (Fin m),
          F ⊆ U ∧
          (∀ S : Finset (Fin n), fU S ≤ (cutCardOn G F S : ℤ)) ∧
          (∑ e ∈ F, c e) ≤ 2 * ∑ e ∈ U, c e * xU e by
    obtain ⟨F, _, hcov, hcost⟩ := hind m Finset.univ (Finset.card_fin m) f hf x
      (fun e _ => ⟨hx.nonneg e, hx.le_one e⟩)
      (fun e he => False.elim (he (Finset.mem_univ e)))
      hx.cut_ge
    exact ⟨F, hcov, hcost⟩
  intro k
  induction k with
  | zero =>
      intro U hU0 fU _ xU _ hxOut hcut
      have hU_emp : U = ∅ := Finset.card_eq_zero.mp hU0
      subst hU_emp
      have hx0 : xU = 0 := funext fun e => hxOut e (Finset.notMem_empty e)
      refine ⟨∅, Finset.Subset.rfl, fun S => ?_, by simp⟩
      have hs := hcut S
      have hcs0 : cutSum G S 0 = 0 := by simp [cutSum]
      rw [hx0, hcs0] at hs
      have hf_le0 : fU S ≤ 0 := by exact_mod_cast hs
      simp only [cutCardOn, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]; exact hf_le0
  | succ k ih =>
      intro U hUk fU hfU xU hxIn hxOut hcut
      let eqvU : U ≃ Fin (k + 1) := U.equivFin.trans (finCongr hUk)
      let emb : Fin (k + 1) ↪ Fin m :=
        eqvU.symm.toEmbedding.trans (Function.Embedding.subtype _)
      have hemb_mem : ∀ i : Fin (k + 1), emb i ∈ U := fun i => (eqvU.symm i).2
      have hemb_im : Finset.univ.map emb = U := by
        ext e
        simp only [Finset.mem_map, Finset.mem_univ, true_and, emb,
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨i, rfl⟩; exact (eqvU.symm i).2
        · intro he
          exact ⟨eqvU ⟨e, he⟩, by simp⟩
      let G' := restrictEdges G emb
      let c' : Fin (k + 1) → ℚ := fun i => c (emb i)
      let x₀' : Fin (k + 1) → ℚ := fun i => xU (emb i)
      have hcs_eq : ∀ (S : Finset (Fin n)) (y : Fin m → ℚ),
          (∀ e ∉ U, y e = 0) →
          cutSum G' S (fun i => y (emb i)) = cutSum G S y := by
        intro S y hyOut; unfold cutSum
        have hmap := Finset.sum_map Finset.univ emb
          (fun e => if edgeCrossesSet G S e then y e else 0)
        rw [hemb_im] at hmap
        change (∑ i : Fin (k + 1), if edgeCrossesSet G S (emb i) then y (emb i) else 0) = _; rw [← hmap]
        refine Finset.sum_subset (Finset.subset_univ U) fun e _ heU => ?_
        simp [hyOut e heU]
      have hx₀'_feas : IsCutCoverLPFeasible G' fU x₀' := by
        refine ⟨fun i => (hxIn (emb i) (hemb_mem i)).1,
          fun i => (hxIn (emb i) (hemb_mem i)).2, fun S => ?_⟩
        dsimp [x₀']; rw [hcs_eq S xU hxOut]
        exact hcut S
      obtain ⟨xStar, hxS_feas, hxS_cost, hxS_bfs⟩ := cutCover_extreme_point_exists G' fU c' hx₀'_feas
      have hcost_U : (∑ i : Fin (k + 1), c' i * x₀' i) = ∑ e ∈ U, c e * xU e := by
        have := Finset.sum_map Finset.univ emb (fun e => c e * xU e)
        rw [hemb_im] at this; exact this.symm
      have hdich := jain01_box_bfs_dichotomy (Nat.succ_pos k) hfU hxS_feas hxS_bfs
      let xLift : Fin m → ℚ := fun e =>
        if he : e ∈ U then xStar (eqvU ⟨e, he⟩) else 0
      have hxLift_emb : ∀ i : Fin (k + 1), xLift (emb i) = xStar i := fun i => by
        have hmem_i : emb i ∈ U := hemb_mem i
        dsimp only [xLift]; simp only [hmem_i, ↓reduceDIte]
        have hsub : (⟨emb i, hmem_i⟩ : U) = eqvU.symm i := Subtype.ext rfl
        rw [hsub, Equiv.apply_symm_apply]
      have hxLift_out : ∀ e ∉ U, xLift e = 0 := fun e he => by
        dsimp only [xLift]; simp only [he, ↓reduceDIte]
      have hxLift_sum : ∑ e ∈ U, c e * xLift e = ∑ i : Fin (k + 1), c' i * xStar i := by
        rw [← hemb_im, Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ => by dsimp [c']; rw [hxLift_emb i]
      have hxLift_cut : ∀ S : Finset (Fin n), cutSum G S xLift = cutSum G' S xStar := fun S => by
        rw [← hcs_eq S xLift hxLift_out]
        congr 1; funext i; exact hxLift_emb i
      rcases hdich with ⟨i₀, hi₀⟩ | ⟨i₁, hi₁⟩
      · -- Case A: `xStar i₀ = 0` — delete `e₀ = emb i₀` from `U`!
        let e₀ := emb i₀
        have he₀U : e₀ ∈ U := hemb_mem i₀
        have hxLift_e₀ : xLift e₀ = 0 := by dsimp [e₀]; rw [hxLift_emb i₀, hi₀]
        let U' := U.erase e₀
        have hU'_card : U'.card = k := by rw [Finset.card_erase_of_mem he₀U, hUk]; rfl
        have hxOut' : ∀ e ∉ U', xLift e = 0 := fun e he' => by
          by_cases he : e = e₀
          · subst he; exact hxLift_e₀
          · exact hxLift_out e fun heU => he' (Finset.mem_erase.mpr ⟨he, heU⟩)
        have hxIn' : ∀ e ∈ U', 0 ≤ xLift e ∧ xLift e ≤ 1 := fun e he' => by
          have heU := Finset.mem_of_mem_erase he'
          obtain ⟨i, _, hi_eq⟩ := Finset.mem_map.mp (hemb_im ▸ heU)
          rw [← hi_eq, hxLift_emb i]; exact ⟨hxS_feas.nonneg i, hxS_feas.le_one i⟩
        obtain ⟨F, hFU', hcov, hcostF⟩ := ih U' hU'_card fU hfU xLift hxIn' hxOut'
          (fun S => by rw [hxLift_cut S]; exact hxS_feas.cut_ge S)
        refine ⟨F, hFU'.trans (Finset.erase_subset e₀ U), hcov, ?_⟩
        have hsum_er : ∑ e ∈ U', c e * xLift e = ∑ e ∈ U, c e * xLift e := by
          rw [← Finset.add_sum_erase U (fun e => c e * xLift e) he₀U, hxLift_e₀, mul_zero, zero_add]
        linarith
      · -- Case B: `xStar i₁ ≥ 1 / 2` — round `e₁ = emb i₁` into `F` (`x_e₁ → 1`) and update `fU`!
        let e₁ := emb i₁
        have he₁U : e₁ ∈ U := hemb_mem i₁
        have hxLift_e₁ : (1 / 2 : ℚ) ≤ xLift e₁ := by dsimp [e₁]; rw [hxLift_emb i₁]; exact hi₁
        let U' := U.erase e₁
        have hU'_card : U'.card = k := by rw [Finset.card_erase_of_mem he₁U, hUk]; rfl
        let xRem : Fin m → ℚ := fun e => if e = e₁ then 0 else xLift e
        let f' := residualCutReq G fU {e₁}
        have hf'_skew : IsSkewSupermodular f' := residualCutReq_isSkewSupermodular G hfU {e₁}
        have hxRem_in : ∀ e ∈ U', 0 ≤ xRem e ∧ xRem e ≤ 1 := fun e he' => by
          have hne : e ≠ e₁ := (Finset.mem_erase.mp he').1
          have heU : e ∈ U := (Finset.mem_erase.mp he').2
          dsimp [xRem]; simp only [hne, ↓reduceIte]
          obtain ⟨i, _, hi_eq⟩ := Finset.mem_map.mp (hemb_im ▸ heU)
          rw [← hi_eq, hxLift_emb i]; exact ⟨hxS_feas.nonneg i, hxS_feas.le_one i⟩
        have hxRem_out : ∀ e ∉ U', xRem e = 0 := fun e he' => by
          dsimp [xRem]
          by_cases hne : e = e₁
          · simp [hne]
          · simp only [hne, ↓reduceIte]
            exact hxLift_out e fun heU => he' (Finset.mem_erase.mpr ⟨hne, heU⟩)
        have hxRem_cut : ∀ S : Finset (Fin n), (f' S : ℚ) ≤ cutSum G S xRem := fun S => by
          dsimp [f', residualCutReq]
          push_cast
          have hsplit : cutSum G S xLift =
              cutSum G S xRem + (if edgeCrossesSet G S e₁ then xLift e₁ else 0) := by
            unfold cutSum
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e₁),
              ← Finset.sum_erase_add _ _ (Finset.mem_univ e₁)]
            have hrem0 : (if edgeCrossesSet G S e₁ then xRem e₁ else 0) = 0 := by simp [xRem]
            rw [hrem0, add_zero]
            congr 1
            refine Finset.sum_congr rfl fun e he => ?_
            have hne : e ≠ e₁ := Finset.ne_of_mem_erase he
            simp [xRem, hne]
          have hcard1 : (cutCardOn G {e₁} S : ℚ) =
              if edgeCrossesSet G S e₁ then 1 else 0 := by
            unfold cutCardOn
            cases hcr : edgeCrossesSet G S e₁
            · simp [Finset.filter_singleton, hcr]
            · simp [Finset.filter_singleton, hcr]
          rw [hcard1]
          have hge : (fU S : ℚ) ≤ cutSum G S xLift := by
            rw [hxLift_cut S]; exact hxS_feas.cut_ge S
          have hle1 : xLift e₁ ≤ 1 := by
            dsimp [e₁]; rw [hxLift_emb i₁]; exact hxS_feas.le_one i₁
          rw [hsplit] at hge
          cases hcr : edgeCrossesSet G S e₁
          · simp [hcr] at hge ⊢; exact hge
          · simp [hcr] at hge ⊢; linarith
        obtain ⟨F', hF'U', hcov', hcostF'⟩ :=
          ih U' hU'_card f' hf'_skew xRem hxRem_in hxRem_out hxRem_cut
        have he₁_not_F' : e₁ ∉ F' := fun h => (Finset.mem_erase.mp (hF'U' h)).1 rfl
        refine ⟨insert e₁ F', Finset.insert_subset he₁U (hF'U'.trans (Finset.erase_subset e₁ U)),
          fun S => ?_, ?_⟩
        · have hcard_ins : cutCardOn G (insert e₁ F') S =
              cutCardOn G {e₁} S + cutCardOn G F' S := by
            unfold cutCardOn
            have hdisj : Disjoint ({e₁} : Finset (Fin m)) F' :=
              Finset.disjoint_singleton_left.mpr he₁_not_F'
            have hun : insert e₁ F' = {e₁} ∪ F' := by ext x; simp
            rw [hun, Finset.filter_union,
              Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
          have hc' := hcov' S
          dsimp [f', residualCutReq] at hc'; rw [hcard_ins]
          omega
        · rw [Finset.sum_insert he₁_not_F']
          have hsum_er : ∑ e ∈ U, c e * xLift e =
              c e₁ * xLift e₁ + ∑ e ∈ U', c e * xRem e := by
            rw [← Finset.add_sum_erase U (fun e => c e * xLift e) he₁U]
            congr 1
            refine Finset.sum_congr rfl fun e he' => ?_
            have hne : e ≠ e₁ := (Finset.mem_erase.mp he').1
            simp [xRem, hne]
          have hce₁ : c e₁ ≤ 2 * (c e₁ * xLift e₁) := by
            have := mul_le_mul_of_nonneg_left hxLift_e₁ (hc e₁)
            linarith
          linarith

/-- **Pairwise `SNDP` Iterative-Rounding `2`-Approximation (`jain01_sndp_pairwise_two_approx`):**
Specialization of `jain01_iterative_rounding_two_approx` to symmetric pairwise connectivity demands
`r : Fin n → Fin n → ℕ` (`f(S) = max_{u ∈ S, v ∉ S} r(u, v)`). -/
theorem jain01_sndp_pairwise_two_approx {n m : Nat} (G : UndirEdgeSet n m)
    {c : Fin m → ℚ} (hc : ∀ e : Fin m, 0 ≤ c e)
    (r : Fin n → Fin n → Nat) (hr : ∀ u v : Fin n, r u v = r v u)
    {x : Fin m → ℚ} (hx : IsCutCoverLPFeasible G (sndpPairReq r) x) :
    ∃ F : Finset (Fin m),
      (∀ S : Finset (Fin n), sndpPairReq r S ≤ (cutCardOn G F S : ℤ)) ∧
      (∑ e ∈ F, c e) ≤ 2 * ∑ e : Fin m, c e * x e :=
  jain01_iterative_rounding_two_approx G hc (sndpPairReq_isSkewSupermodular hr) hx

/-! ## Section 2: Khuller–Vishkin (`1994`) Tree-Carving Lower Bound & Bidirected `2`-Approx -/

/-- **Khuller–Vishkin (`1994`, §4) Rooted Tree Carving (`TreeCarving n p`):**
A partition of `Fin n` into `p` nonempty pairwise-disjoint subsets `part : Fin p → Finset (Fin n)`
together with a rooted tree structure on `Fin p` (root `root : Fin p`, `parent : Fin p → Fin p`,
and `depth : Fin p → ℕ` with `depth i = 0 ↔ i = root` and `i ≠ root → depth (parent i) + 1 = depth i`)
such that every edge of `G` with endpoints in distinct parts connects a non-root part `i` and its
tree parent `parent i`. -/
structure TreeCarving {n m : Nat} (G : UndirEdgeSet n m) (p : Nat) where
  -- Carving vertex partition parts `V_0, ..., V_{p-1}`.
  part : Fin p → Finset (Fin n)
  -- Every part is nonempty.
  part_nonempty : ∀ i : Fin p, (part i).Nonempty
  -- Distinct parts are disjoint.
  part_disjoint : ∀ i j : Fin p, i ≠ j → Disjoint (part i) (part j)
  -- Every vertex `v : Fin n` belongs to a unique part `partOf v`.
  partOf : Fin n → Fin p
  -- Consistency of `partOf`: `v ∈ part i ↔ partOf v = i`.
  mem_part_iff : ∀ (v : Fin n) (i : Fin p), v ∈ part i ↔ partOf v = i
  -- Root index of the carving tree.
  root : Fin p
  -- Parent pointer on `Fin p` (`parent root = root`).
  parent : Fin p → Fin p
  -- Depth in the carving tree (`0` strictly at `root`).
  depth : Fin p → Nat
  -- Zero depth characterizes `root`.
  depth_eq_zero_iff : ∀ i : Fin p, depth i = 0 ↔ i = root
  -- Parent decreases depth by `1` on every non-root node.
  depth_parent : ∀ i : Fin p, i ≠ root → depth (parent i) + 1 = depth i
  -- Tree-carving adjacency property: every inter-part edge of `G` joins some `i ≠ root` with `parent i`.
  edge_tree_adj : ∀ e : Fin m,
    let a := partOf (G.endpoints e).1
    let b := partOf (G.endpoints e).2
    a ≠ b → (a ≠ root ∧ parent a = b) ∨ (b ≠ root ∧ parent b = a)

/-- `k`-fold iterate of `C.parent` tested for hitting `i`: true iff `j` lies in the subtree of `i`. -/
def inCarvingSubtree {n m p : Nat} {G : UndirEdgeSet n m} (C : TreeCarving G p)
    (i j : Fin p) : Bool :=
  (List.range (C.depth j + 1)).any fun s => decide ((C.parent^[s] j) = i)

/-- Subtree vertex union `S_i = ⋃_{j : inCarvingSubtree C i j} V_j` of a non-root carving node `i`. -/
def carvingSubtreeCut {n m p : Nat} {G : UndirEdgeSet n m} (C : TreeCarving G p)
    (i : Fin p) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => inCarvingSubtree C i (C.partOf v) = true

/-- **Khuller–Vishkin (`1994`, Theorem 4.1) Tree-Carving `2(p - 1)` Lower Bound
(`kv94_tree_carving_two_ecss_lower_bound`):**
If `G` admits a `p`-part `TreeCarving` (`p ≥ 2`), then every `2`-edge-connected spanning edge subset
`F ⊆ Fin m` (`∀ S, S ≠ ∅ → S ≠ univ → 2 ≤ cutCardOn G F S`) satisfies `2 * (p - 1) ≤ F.card`. -/
theorem kv94_tree_carving_two_ecss_lower_bound {n m p : Nat} {G : UndirEdgeSet n m}
    (_hp : 2 ≤ p) (C : TreeCarving G p) {F : Finset (Fin m)}
    (h2ec : ∀ S : Finset (Fin n), ¬(S = ∅ ∨ S = Finset.univ) → 2 ≤ cutCardOn G F S) :
    2 * (p - 1) ≤ F.card := by
  classical
  have hdepth_iter : ∀ (s : Nat) (j : Fin p),
      s ≤ C.depth j → C.depth (C.parent^[s] j) + s = C.depth j := by
    intro s
    induction s with
    | zero => intro j _; simp
    | succ s ih =>
        intro j hs; rw [Function.iterate_succ_apply']
        have hih := ih j (by omega)
        have hpos : 0 < C.depth (C.parent^[s] j) := by omega
        have hne_r : C.parent^[s] j ≠ C.root := fun hr => by
          rw [(C.depth_eq_zero_iff _).mpr hr] at hpos; omega
        have hdp := C.depth_parent (C.parent^[s] j) hne_r
        omega
  -- For `i ≠ root`, `j` and `parent j` (`j ≠ root`) belong to the same side of `inCarvingSubtree C i`
  -- EXCEPT strictly when `j = i`!
  have hsub_step : ∀ (i j : Fin p), i ≠ C.root → j ≠ C.root →
      (inCarvingSubtree C i j = true ↔ (j = i ∨ inCarvingSubtree C i (C.parent j) = true)) := by
    intro i j hi hj; simp only [inCarvingSubtree, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    have hdj : C.depth (C.parent j) + 1 = C.depth j := C.depth_parent j hj
    constructor
    · rintro ⟨s, hs, heq⟩
      cases s with
      | zero => exact Or.inl heq
      | succ s' =>
          right
          refine ⟨s', by omega, ?_⟩
          simpa [Function.iterate_succ_apply] using heq
    · rintro (rfl | ⟨s', hs', heq⟩)
      · exact ⟨0, by omega, rfl⟩
      · refine ⟨s' + 1, by omega, ?_⟩
        simpa [Function.iterate_succ_apply] using heq
  have hi_in : ∀ i : Fin p, inCarvingSubtree C i i = true := fun i => by
    simp only [inCarvingSubtree, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    exact ⟨0, by omega, rfl⟩
  have hroot_out : ∀ i : Fin p, i ≠ C.root → inCarvingSubtree C i C.root = false := fun i hi => by
    have hd0 : C.depth C.root = 0 := (C.depth_eq_zero_iff C.root).mpr rfl
    simp [inCarvingSubtree, hd0, Ne.symm hi]
  have hpar_i_out : ∀ i : Fin p, i ≠ C.root → inCarvingSubtree C i (C.parent i) = false := by
    intro i hi
    by_contra htr
    simp only [Bool.not_eq_false, inCarvingSubtree, List.any_eq_true, List.mem_range,
      decide_eq_true_eq] at htr
    obtain ⟨s, hs, heq⟩ := htr
    have hd := hdepth_iter s (C.parent i) (by omega)
    have hdi := C.depth_parent i hi
    rw [heq] at hd; omega
  -- Every edge `e` crossing `carvingSubtreeCut C i` (`i ≠ C.root`) uniquely determines `i` as the
  -- deeper endpoint part (`maxDepthPart e = i`)!
  let deeperPart : Fin m → Fin p := fun e =>
    let a := C.partOf (G.endpoints e).1
    let b := C.partOf (G.endpoints e).2
    if C.depth a ≤ C.depth b then b else a
  have hcross_imp_deeper : ∀ (i : Fin p), i ≠ C.root → ∀ e : Fin m,
      edgeCrossesSet G (carvingSubtreeCut C i) e = true → deeperPart e = i := by
    intro i hi e hcr
    let a := C.partOf (G.endpoints e).1
    let b := C.partOf (G.endpoints e).2
    have hab_ne : a ≠ b := by
      intro hab; dsimp [edgeCrossesSet] at hcr
      simp only [decide_eq_true_eq, carvingSubtreeCut, Finset.mem_filter, Finset.mem_univ,
        true_and] at hcr
      change (inCarvingSubtree C i a = true ∧ ¬inCarvingSubtree C i b = true) ∨
        (¬inCarvingSubtree C i a = true ∧ inCarvingSubtree C i b = true) at hcr
      rw [hab] at hcr
      tauto
    rcases C.edge_tree_adj e hab_ne with ⟨ha_nr, hpa⟩ | ⟨hb_nr, hpb⟩
    · -- `parent a = b`, so `depth b + 1 = depth a` and `deeperPart e = a`.
      change C.parent a = b at hpa
      have hda := C.depth_parent a ha_nr
      rw [hpa] at hda
      have hdeep : deeperPart e = a := by
        have hcmp : ¬(C.depth a ≤ C.depth b) := by omega
        change (if C.depth a ≤ C.depth b then b else a) = a; simp only [hcmp, ↓reduceIte]
      rw [hdeep]
      by_contra hne_ai
      have hiff := hsub_step i a hi ha_nr
      rw [hpa] at hiff
      have hsame : inCarvingSubtree C i a = inCarvingSubtree C i b := by
        cases hb_val : inCarvingSubtree C i b
        · cases ha_val : inCarvingSubtree C i a
          · rfl
          · exfalso
            rcases hiff.mp ha_val with heq | htr
            · exact hne_ai heq
            · rw [hb_val] at htr; exact Bool.false_ne_true htr
        · exact hiff.mpr (Or.inr hb_val)
      dsimp [edgeCrossesSet] at hcr
      simp only [decide_eq_true_eq, carvingSubtreeCut, Finset.mem_filter, Finset.mem_univ,
        true_and] at hcr
      change (inCarvingSubtree C i a = true ∧ ¬inCarvingSubtree C i b = true) ∨
        (¬inCarvingSubtree C i a = true ∧ inCarvingSubtree C i b = true) at hcr
      rw [hsame] at hcr
      tauto
    · -- `parent b = a`, so `depth a + 1 = depth b` and `deeperPart e = b`.
      change C.parent b = a at hpb
      have hdb := C.depth_parent b hb_nr
      rw [hpb] at hdb
      have hdeep : deeperPart e = b := by
        have hcmp : C.depth a ≤ C.depth b := by omega
        change (if C.depth a ≤ C.depth b then b else a) = b; simp only [hcmp, ↓reduceIte]
      rw [hdeep]
      by_contra hne_bi
      have hiff := hsub_step i b hi hb_nr
      rw [hpb] at hiff
      have hsame : inCarvingSubtree C i b = inCarvingSubtree C i a := by
        cases ha_val : inCarvingSubtree C i a
        · cases hb_val : inCarvingSubtree C i b
          · rfl
          · exfalso
            rcases hiff.mp hb_val with heq | htr
            · exact hne_bi heq
            · rw [ha_val] at htr; exact Bool.false_ne_true htr
        · exact hiff.mpr (Or.inr ha_val)
      dsimp [edgeCrossesSet] at hcr
      simp only [decide_eq_true_eq, carvingSubtreeCut, Finset.mem_filter, Finset.mem_univ,
        true_and] at hcr
      change (inCarvingSubtree C i a = true ∧ ¬inCarvingSubtree C i b = true) ∨
        (¬inCarvingSubtree C i a = true ∧ inCarvingSubtree C i b = true) at hcr
      rw [hsame] at hcr
      tauto
  -- For every `i ≠ C.root`, `carvingSubtreeCut C i` is nonempty and proper (`≠ univ`).
  let nonRoots : Finset (Fin p) := Finset.univ.erase C.root
  have hnr_card : nonRoots.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ C.root), Finset.card_univ, Fintype.card_fin]
  let cutEdges : Fin p → Finset (Fin m) := fun i =>
    F.filter fun e => edgeCrossesSet G (carvingSubtreeCut C i) e = true
  have hge2 : ∀ i ∈ nonRoots, 2 ≤ (cutEdges i).card := by
    intro i hi
    have hne_r : i ≠ C.root := Finset.ne_of_mem_erase hi
    refine h2ec (carvingSubtreeCut C i) ?_
    rintro (hemp | huniv)
    · obtain ⟨v, hv⟩ := C.part_nonempty i
      have hpi : C.partOf v = i := (C.mem_part_iff v i).mp hv
      have hmem : v ∈ carvingSubtreeCut C i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, by rw [hpi, hi_in i]⟩
      rw [hemp] at hmem; exact Finset.notMem_empty v hmem
    · obtain ⟨vr, hvr⟩ := C.part_nonempty C.root
      have hpr : C.partOf vr = C.root := (C.mem_part_iff vr C.root).mp hvr
      have hmem : vr ∈ carvingSubtreeCut C i := huniv ▸ Finset.mem_univ vr
      have htr := (Finset.mem_filter.mp hmem).2
      rw [hpr, hroot_out i hne_r] at htr; exact Bool.false_ne_true htr
  have hpw : (nonRoots : Set (Fin p)).PairwiseDisjoint cutEdges := by
    intro i hi j hj hij; change Disjoint (cutEdges i) (cutEdges j)
    rw [Finset.disjoint_left]; intro e hei hej
    have h1 := hcross_imp_deeper i (Finset.ne_of_mem_erase hi) e (Finset.mem_filter.mp hei).2
    have h2 := hcross_imp_deeper j (Finset.ne_of_mem_erase hj) e (Finset.mem_filter.mp hej).2
    exact hij (h1.symm.trans h2)
  calc 2 * (p - 1)
      = ∑ _i ∈ nonRoots, 2 := by rw [Finset.sum_const, hnr_card, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ nonRoots, (cutEdges i).card := Finset.sum_le_sum hge2
    _ = (nonRoots.biUnion cutEdges).card := (Finset.card_biUnion hpw).symm
    _ ≤ F.card := Finset.card_le_card fun e he => by
        rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
        exact (Finset.mem_filter.mp hei).1

/-- Directed out-cut capacity `∑_{e = (u, w)} (zPos_e · [u ∈ S, w ∉ S] + zNeg_e · [w ∈ S, u ∉ S])`
in the Khuller–Vishkin (`1994`, §5) bidirected augmentation of `G`. -/
def dirOutCutSum {n m : Nat} (G : UndirEdgeSet n m) (S : Finset (Fin n))
    (zPos zNeg : Fin m → ℚ) : ℚ :=
  ∑ e : Fin m,
    ((if decide ((G.endpoints e).1 ∈ S ∧ (G.endpoints e).2 ∉ S) then zPos e else 0) +
     (if decide ((G.endpoints e).2 ∈ S ∧ (G.endpoints e).1 ∉ S) then zNeg e else 0))

/-- **Khuller–Vishkin (`1994`) Bidirected Cut Identity & `2`-Approximation Theorem
(`kv94_bidirected_projection_two_approx`):**
1. For every `zPos, zNeg : Fin m → ℚ` and cut `S`,
   `dirOutCutSum G S zPos zNeg + dirOutCutSum G (univ \ S) zPos zNeg = cutSum G S (zPos + zNeg)`;
2. Symmetric bidirection `zPos = x, zNeg = x` of any fractional `k`-ECSS LP vector `x` satisfies
   `dirOutCutSum G S x x = cutSum G S x ≥ k` on every nonempty proper cut `S` at total directed cost
   `∑ e, c e * x e + ∑ e, c e * x e = 2 * ∑ e, c e * x e`;
3. Any anti-parallel-free integral arc selection `bPos, bNeg : Fin m → Bool`
   (`∀ e, ¬(bPos e = true ∧ bNeg e = true)`) with `1 ≤ dirOutCutSum` on every nonempty proper `S`
   projects to `F = {e | bPos e = true ∨ bNeg e = true}` satisfying **undirected `2`-ECSS**
   (`2 ≤ cutCardOn G F S`) with `∑_{e ∈ F} c e = ∑_e c e (bPos_e + bNeg_e)`. -/
theorem kv94_bidirected_projection_two_approx {n m : Nat} (G : UndirEdgeSet n m)
    {c : Fin m → ℚ} (_hc : ∀ e : Fin m, 0 ≤ c e) :
    (∀ (S : Finset (Fin n)) (zPos zNeg : Fin m → ℚ),
      dirOutCutSum G S zPos zNeg + dirOutCutSum G (Finset.univ \ S) zPos zNeg =
        cutSum G S (zPos + zNeg)) ∧
    (∀ (k : Nat) (x : Fin m → ℚ),
      IsCutCoverLPFeasible G (uniformKCutReq n k) x →
      (∀ S : Finset (Fin n), ¬(S = ∅ ∨ S = Finset.univ) → (k : ℚ) ≤ dirOutCutSum G S x x) ∧
      (∑ e : Fin m, c e * x e) + (∑ e : Fin m, c e * x e) = 2 * ∑ e : Fin m, c e * x e) ∧
    (∀ (bPos bNeg : Fin m → Bool),
      (∀ e : Fin m, ¬(bPos e = true ∧ bNeg e = true)) →
      (∀ S : Finset (Fin n), ¬(S = ∅ ∨ S = Finset.univ) →
        (1 : ℚ) ≤ dirOutCutSum G S
          (fun e => if bPos e then 1 else 0) (fun e => if bNeg e then 1 else 0)) →
      let F := Finset.univ.filter fun e : Fin m => bPos e = true ∨ bNeg e = true
      (∀ S : Finset (Fin n), ¬(S = ∅ ∨ S = Finset.univ) → 2 ≤ cutCardOn G F S) ∧
      (∑ e ∈ F, c e) =
        ∑ e : Fin m, c e * ((if bPos e then 1 else 0) + (if bNeg e then 1 else 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S zPos zNeg
    unfold dirOutCutSum cutSum; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp [edgeCrossesSet]
    by_cases h1 : (G.endpoints e).1 ∈ S <;> by_cases h2 : (G.endpoints e).2 ∈ S <;>
      simp [Finset.mem_sdiff, Finset.mem_univ, h1, h2, add_comm]
  · intro k x hx
    refine ⟨fun S htriv => ?_, by ring⟩
    have hsum : dirOutCutSum G S x x = cutSum G S x := by
      unfold dirOutCutSum cutSum
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp [edgeCrossesSet]
      by_cases h1 : (G.endpoints e).1 ∈ S <;> by_cases h2 : (G.endpoints e).2 ∈ S <;>
        simp [h1, h2]
    rw [hsum]
    have hge := hx.cut_ge S
    simp [uniformKCutReq, htriv] at hge; exact hge
  · intro bPos bNeg hanti hdir F
    refine ⟨fun S htriv => ?_, ?_⟩
    · have htriv_c : ¬(Finset.univ \ S = ∅ ∨ Finset.univ \ S = Finset.univ) := by
        rintro (he | hu)
        · apply htriv; right
          exact Finset.eq_univ_of_forall fun v => by
            by_contra hv
            have : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
            rw [he] at this; exact Finset.notMem_empty v this
        · apply htriv; left
          ext v
          simp only [Finset.notMem_empty, iff_false]; intro hv
          have : v ∈ Finset.univ \ S := by rw [hu]; exact Finset.mem_univ v
          exact (Finset.mem_sdiff.mp this).2 hv
      have h1 := hdir S htriv
      have h2 := hdir (Finset.univ \ S) htriv_c
      let zP : Fin m → ℚ := fun e => if bPos e then 1 else 0
      let zN : Fin m → ℚ := fun e => if bNeg e then 1 else 0
      have hid : dirOutCutSum G S zP zN + dirOutCutSum G (Finset.univ \ S) zP zN =
          cutSum G S (zP + zN) := by
        unfold dirOutCutSum cutSum; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp [edgeCrossesSet]
        by_cases ha : (G.endpoints e).1 ∈ S <;> by_cases hb : (G.endpoints e).2 ∈ S <;>
          simp [Finset.mem_sdiff, Finset.mem_univ, ha, hb, add_comm]
      have hvec_eq : (zP + zN) = fun e => if e ∈ F then (1 : ℚ) else 0 := by
        funext e
        have ha := hanti e
        dsimp [zP, zN, F]
        cases hp : bPos e <;> cases hn : bNeg e <;> simp [hp, hn] at ha ⊢
      have hq : (2 : ℚ) ≤ ((cutCardOn G F S : ℤ) : ℚ) := by
        rw [cutCardOn_cast_eq_cutSum, ← hvec_eq, ← hid]; linarith
      exact_mod_cast hq
    · dsimp only [F]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      have ha := hanti e
      cases hp : bPos e <;> cases hn : bNeg e <;> simp [hp, hn] at ha ⊢

/-! ## Section 3: Unweighted `(1 + 2 / k)` `k`-ECSS (`GGTW '09`) & Weighted `5`-ECSS Counterexample -/

/-- **Gabow–Goemans–Tardos–Williamson (`2009`) Unweighted `(1 + 2 / k)` `k`-ECSS Iterative Rounding
(`ggtw09_unweighted_k_ecss_one_plus_two_div_k`):**
Scoped strictly to **unweighted / minimum-cardinality `k`-ECSS** (`c_e = 1` for all `e : Fin m`):
for every loop-free undirected graph `G : UndirEdgeSet n m` on `n ≥ 2` vertices, connectivity
target `k ≥ 1`, and fractional `k`-ECSS LP-feasible vector `x : Fin m → ℚ`, iterative rounding
produces an integral `k`-edge-connected edge set `F : Finset (Fin m)` satisfying:
1. `∀ S : Finset (Fin n), ¬(S = ∅ ∨ S = Finset.univ) → k ≤ cutCardOn G F S` (`k`-edge-connectivity),
2. `(F.card : ℚ) ≤ (∑ e : Fin m, x e) + (n : ℚ) - 3 / 2` (additive `n - 3 / 2` LP gap when `E_f ≠ ∅`,
   or exact `≤ ∑ x` when `E_f = ∅` — universally `(F.card : ℚ) ≤ (∑ e, x e) + (n : ℚ) - 1`), and
   specifically **`(F.card : ℚ) < (1 + 2 / (k : ℚ)) * ∑ e : Fin m, x e`** (strictly beating the
   non-iterated `(1 + 3 / k)` bound of `GGTW '09`!). -/
theorem ggtw09_unweighted_k_ecss_one_plus_two_div_k {n m k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (G : UndirEdgeSet n m) {x : Fin m → ℚ}
    (hx : IsCutCoverLPFeasible G (uniformKCutReq n k) x) :
    ∃ F : Finset (Fin m),
      (∀ S : Finset (Fin n), ¬(S = ∅ ∨ S = Finset.univ) → k ≤ cutCardOn G F S) ∧
      (F.card : ℚ) ≤ (∑ e : Fin m, x e) + (n : ℚ) - 1 ∧
      (F.card : ℚ) < (1 + 2 / (k : ℚ)) * ∑ e : Fin m, x e := by
  classical
  -- Step 1: Move `x` to a full extreme point `x*` of the unweighted `k`-ECSS polytope (`c_e = 1`).
  let allCuts : List (Finset (Fin n)) := (Finset.univ : Finset (Finset (Fin n))).toList
  let r := allCuts.length
  let A : Fin r → Fin m → ℚ := fun i => cutRowVec G (allCuts.get i)
  let b : Fin r → ℚ := fun i => (uniformKCutReq n k (allCuts.get i) : ℚ)
  have hfeas₀ : IsBoxPolyFeasible A b x := by
    refine ⟨fun e => ⟨hx.nonneg e, hx.le_one e⟩, fun i => ?_⟩
    dsimp [A, b]; unfold dotVec; rw [← cutSum_eq_dot]; exact hx.cut_ge (allCuts.get i)
  obtain ⟨xStar, ⟨hboxS, hineqS⟩, hcostS, hspanS⟩ :=
    exists_box_polytope_extreme_point A b (fun _ => 1) hfeas₀
  have hcost_eq : ∀ y : Fin m → ℚ, dotVec (fun _ => 1) y = ∑ e : Fin m, y e := fun y => by
    unfold dotVec; simp
  rw [hcost_eq, hcost_eq] at hcostS
  have hxS_lp : IsCutCoverLPFeasible G (uniformKCutReq n k) xStar := by
    refine ⟨fun e => (hboxS e).1, fun e => (hboxS e).2, fun S => ?_⟩
    have hmem : S ∈ allCuts := Finset.mem_toList.mpr (Finset.mem_univ S)
    obtain ⟨idx, hlt, hget⟩ := List.getElem_of_mem hmem
    have hi := hineqS ⟨idx, hlt⟩
    dsimp [A, b] at hi; unfold dotVec at hi
    rw [hget, ← cutSum_eq_dot] at hi; exact hi
  -- Degree lower bound: `(n : ℚ) ≤ (2 / k) * ∑ e, xStar e` (and `0 < ∑ e, xStar e`).
  have hsum_deg : (n : ℚ) * (k : ℚ) ≤ 2 * ∑ e : Fin m, xStar e := by
    rw [← sum_singleton_cutSum_eq_two_mul G xStar]
    calc (n : ℚ) * (k : ℚ)
        = ∑ _v : Fin n, (k : ℚ) := by simp
      _ ≤ ∑ v : Fin n, cutSum G {v} xStar := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hnu : ({v} : Finset (Fin n)) ≠ Finset.univ := fun hu => by
            have hc := congrArg Finset.card hu
            simp at hc; omega
          have hge := hxS_lp.cut_ge {v}
          simp [uniformKCutReq, hnu] at hge; exact hge
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have hn_le_lp : (n : ℚ) ≤ (2 / (k : ℚ)) * ∑ e : Fin m, xStar e := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]; linarith
  -- Step 2: Partition `Fin m` at `xStar` into `E_0 = {xStar = 0}`, `E_1 = {xStar = 1}`, `E_f = {0 < xStar < 1}`.
  let E_1 : Finset (Fin m) := Finset.univ.filter fun e : Fin m => xStar e = 1
  let E_f : Finset (Fin m) := Finset.univ.filter fun e : Fin m => 0 < xStar e ∧ xStar e < 1
  have hdisj_1f : Disjoint E_1 E_f := by
    rw [Finset.disjoint_left]; intro e he1 hef
    have h1 := (Finset.mem_filter.mp he1).2
    have hf := (Finset.mem_filter.mp hef).2.2
    linarith
  have hsum_split : (∑ e : Fin m, xStar e) = (E_1.card : ℚ) + ∑ e ∈ E_f, xStar e := by
    have h1 : (E_1.card : ℚ) = ∑ e ∈ E_1, xStar e := by
      rw [Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp he).2,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, ← Finset.sum_union hdisj_1f]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
    simp only [Finset.mem_union, E_1, E_f, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at he
    have hnn := (hboxS e).1
    have hle1 := (hboxS e).2
    by_contra hnz
    have hpos : 0 < xStar e := lt_of_le_of_ne hnn (Ne.symm hnz)
    have hlt1 : xStar e < 1 := lt_of_le_of_ne hle1 he.1
    exact he.2 ⟨hpos, hlt1⟩
  -- Step 3: Restrict to `E_f` with residual skew-supermodular requirement `f'`.
  let q := E_f.card
  let emb : Fin q ↪ Fin m := E_f.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hemb_mem : ∀ i : Fin q, emb i ∈ E_f := fun i => (E_f.equivFin.symm i).2
  have hemb_im : Finset.univ.map emb = E_f := by
    ext e
    simp only [Finset.mem_map, Finset.mem_univ, true_and, emb,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (E_f.equivFin.symm i).2, fun he => ⟨E_f.equivFin ⟨e, he⟩, by simp⟩⟩
  let G_f := restrictEdges G emb
  let x_f : Fin q → ℚ := fun i => xStar (emb i)
  let f' := residualCutReq G (uniformKCutReq n k) E_1
  have hf'_skew : IsSkewSupermodular f' :=
    residualCutReq_isSkewSupermodular G (uniformKCutReq_isSkewSupermodular n k) E_1
  have hcut_f : ∀ S : Finset (Fin n),
      cutSum G S xStar = ((cutCardOn G E_1 S : ℤ) : ℚ) + cutSum G_f S x_f := by
    intro S; rw [cutCardOn_cast_eq_cutSum]
    unfold cutSum
    have hmap := Finset.sum_map Finset.univ emb
      (fun e => if edgeCrossesSet G S e then xStar e else 0)
    rw [hemb_im] at hmap
    change (∑ e : Fin m, if edgeCrossesSet G S e then xStar e else 0) =
      (∑ e : Fin m, if edgeCrossesSet G S e then (if e ∈ E_1 then 1 else 0) else 0) +
      ∑ i : Fin q, if edgeCrossesSet G S (emb i) then xStar (emb i) else 0
    rw [← hmap]
    have hEf_eq : (∑ e ∈ E_f, if edgeCrossesSet G S e then xStar e else 0) =
        ∑ e : Fin m, if e ∈ E_f then (if edgeCrossesSet G S e then xStar e else 0) else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hEf_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he1 : e ∈ E_1
    · have hnotf : e ∉ E_f := Finset.disjoint_left.mp hdisj_1f he1
      have hx1 : xStar e = 1 := (Finset.mem_filter.mp he1).2
      simp [he1, hnotf, hx1]
    · by_cases hef : e ∈ E_f
      · simp [he1, hef]
      · have hnn := (hboxS e).1
        have hle1 := (hboxS e).2
        have hx0 : xStar e = 0 := by
          by_contra hnz
          have hpos : 0 < xStar e := lt_of_le_of_ne hnn (Ne.symm hnz)
          have hlt1 : xStar e < 1 := lt_of_le_of_ne hle1 fun h1 =>
            he1 (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1⟩)
          exact hef (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hpos, hlt1⟩)
        simp [he1, hef, hx0]
  have hxf_lp : IsCutCoverLPFeasible G_f f' x_f := by
    refine ⟨fun i => le_of_lt (Finset.mem_filter.mp (hemb_mem i)).2.1,
      fun i => le_of_lt (Finset.mem_filter.mp (hemb_mem i)).2.2, fun S => ?_⟩
    dsimp [f', residualCutReq]
    have hge := hxS_lp.cut_ge S
    rw [hcut_f S] at hge
    push_cast at hge ⊢
    linarith
  -- Step 4: Project `Submodule.span ℚ (activeBoxRows A b xStar) = ⊤` onto `Fin q → ℚ` to show `q ≤ 2 * n - 3`!
  have hxf_pos : ∀ i : Fin q, 0 < x_f i := fun i => (Finset.mem_filter.mp (hemb_mem i)).2.1
  have hspan_f : Submodule.span ℚ
      {v : Fin q → ℚ | ∃ S : Finset (Fin n), IsTightCut G_f f' x_f S ∧ cutRowVec G_f S = v} = ⊤ := by
    let proj : (Fin m → ℚ) →ₗ[ℚ] (Fin q → ℚ) :=
      { toFun := fun v i => v (emb i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hsurj : Function.Surjective proj := by
      intro w
      refine ⟨fun e => if he : e ∈ E_f then w (E_f.equivFin ⟨e, he⟩) else 0, ?_⟩
      funext i
      have hmi : emb i ∈ E_f := hemb_mem i
      change (if he : emb i ∈ E_f then w (E_f.equivFin ⟨emb i, he⟩) else 0) = w i; simp only [hmi, ↓reduceDIte]
      have hsub : (⟨emb i, hmi⟩ : E_f) = E_f.equivFin.symm i := Subtype.ext rfl
      rw [hsub, Equiv.apply_symm_apply]
    rw [eq_top_iff]; intro w _
    obtain ⟨u, rfl⟩ := hsurj w
    have hu_mem : u ∈ Submodule.span ℚ (activeBoxRows A b xStar) := hspanS ▸ Submodule.mem_top
    have hmap_mem : proj u ∈ (Submodule.span ℚ (activeBoxRows A b xStar)).map proj :=
      Submodule.mem_map_of_mem hu_mem
    rw [Submodule.map_span] at hmap_mem
    refine Submodule.span_le.mpr ?_ hmap_mem
    rintro _ ⟨v, (⟨e, he01, rfl⟩ | ⟨idx, htidx, rfl⟩), rfl⟩
    · have hnotf : e ∉ E_f := by
        intro hef
        have ⟨hp, hl⟩ := (Finset.mem_filter.mp hef).2
        rcases he01 with h0 | h1 <;> linarith
      have hzero : proj (Pi.single e (1 : ℚ)) = 0 := by
        funext i
        dsimp [proj]
        have hne : emb i ≠ e := fun h => hnotf (h ▸ hemb_mem i)
        simp [hne]
      rw [hzero]; exact Submodule.zero_mem _
    · let S := allCuts.get idx
      refine Submodule.subset_span ⟨S, ?_, ?_⟩
      · unfold IsTightCut
        dsimp [A, b] at htidx; unfold dotVec at htidx
        rw [← cutSum_eq_dot] at htidx; change cutSum G S xStar = (uniformKCutReq n k S : ℚ) at htidx
        have hcf := hcut_f S
        dsimp [f', residualCutReq]
        push_cast at hcf ⊢
        linarith
      · funext i; rfl
  obtain ⟨ℒ, hlam, _, hli, hcardℒ⟩ := exists_laminar_tight_basis hf'_skew hxf_lp hxf_pos hspan_f
  have hq_le : q ≤ 2 * n - 3 := by
    rw [← hcardℒ]; exact laminar_li_cuts_card_le_two_n_sub_three hn G_f hlam hli
  -- Step 5: Run Jain's iterative rounding `2`-approx on `(G_f, f')` with unit costs `c = 1`!
  obtain ⟨F_f, hcov_f, hcost_f⟩ := jain01_iterative_rounding_two_approx G_f
    (c := fun _ => 1) (fun _ => by norm_num) hf'_skew hxf_lp
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hcost_f
  let F_res : Finset (Fin m) := F_f.map emb
  have hF_res_sub : F_res ⊆ E_f := by
    intro e he
    rcases Finset.mem_map.mp he with ⟨i, _, rfl⟩
    exact hemb_mem i
  have hdisj_1res : Disjoint E_1 F_res := Disjoint.mono_right hF_res_sub hdisj_1f
  let F : Finset (Fin m) := E_1 ∪ F_res
  refine ⟨F, fun S htriv => ?_, ?_, ?_⟩
  · have hcard_u : cutCardOn G F S = cutCardOn G E_1 S + cutCardOn G F_res S := by
      unfold cutCardOn
      rw [Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_1res)]
    have hcard_map : cutCardOn G F_res S = cutCardOn G_f F_f S := by
      unfold cutCardOn; dsimp [F_res]
      rw [Finset.filter_map, Finset.card_map]; rfl
    have hc := hcov_f S
    dsimp [f', residualCutReq] at hc; simp [uniformKCutReq, htriv] at hc
    rw [hcard_u, hcard_map]; omega
  · have hF_card : (F.card : ℚ) = (E_1.card : ℚ) + (F_f.card : ℚ) := by
      dsimp [F, F_res]; rw [Finset.card_union_of_disjoint hdisj_1res, Finset.card_map]
      push_cast; rfl
    have hsum_f_eq : (∑ i : Fin q, x_f i) = ∑ e ∈ E_f, xStar e := by
      have := Finset.sum_map Finset.univ emb xStar
      rw [hemb_im] at this; exact this.symm
    have hFf_le_q : (F_f.card : ℚ) ≤ (q : ℚ) := by
      have : F_f.card ≤ q := (Finset.card_le_univ F_f).trans (by simp)
      exact_mod_cast this
    have hq_q : (q : ℚ) ≤ 2 * (n : ℚ) - 2 := by
      have : q ≤ 2 * n - 2 := hq_le.trans (by omega)
      have h2n : 2 ≤ 2 * n := by omega
      have hcast : ((2 * n - 2 : Nat) : ℚ) = 2 * (n : ℚ) - 2 := by
        rw [Nat.cast_sub h2n]; push_cast; ring
      rw [← hcast]
      exact_mod_cast this
    rw [hF_card]; linarith [hcost_f, hFf_le_q, hq_q, hsum_f_eq, hsum_split, hcostS]
  · have hF_card : (F.card : ℚ) = (E_1.card : ℚ) + (F_f.card : ℚ) := by
      dsimp [F, F_res]; rw [Finset.card_union_of_disjoint hdisj_1res, Finset.card_map]
      push_cast; rfl
    have hsum_f_eq : (∑ i : Fin q, x_f i) = ∑ e ∈ E_f, xStar e := by
      have := Finset.sum_map Finset.univ emb xStar
      rw [hemb_im] at this; exact this.symm
    have hFf_le_q : (F_f.card : ℚ) ≤ (q : ℚ) := by
      have : F_f.card ≤ q := (Finset.card_le_univ F_f).trans (by simp)
      exact_mod_cast this
    have hq_2n3 : (q : ℚ) ≤ 2 * (n : ℚ) - 3 := by
      have h3 : 3 ≤ 2 * n := by omega
      have hcast : ((2 * n - 3 : Nat) : ℚ) = 2 * (n : ℚ) - 3 := by
        rw [Nat.cast_sub h3]; push_cast; ring
      rw [← hcast]
      exact_mod_cast hq_le
    have htight_avg : (F.card : ℚ) ≤ (∑ e : Fin m, xStar e) + (n : ℚ) - 3 / 2 := by
      rw [hF_card]; linarith [hcost_f, hFf_le_q, hq_2n3, hsum_f_eq, hsum_split]
    have hpos_coef : 0 ≤ 1 + 2 / (k : ℚ) := by positivity
    have hmono : (1 + 2 / (k : ℚ)) * ∑ e : Fin m, xStar e ≤
        (1 + 2 / (k : ℚ)) * ∑ e : Fin m, x e :=
      mul_le_mul_of_nonneg_left hcostS hpos_coef
    calc (F.card : ℚ)
        ≤ (∑ e : Fin m, xStar e) + (n : ℚ) - 3 / 2 := htight_avg
      _ ≤ (∑ e : Fin m, xStar e) + (2 / (k : ℚ)) * (∑ e : Fin m, xStar e) - 3 / 2 := by
          linarith [hn_le_lp]
      _ = (1 + 2 / (k : ℚ)) * (∑ e : Fin m, xStar e) - 3 / 2 := by ring
      _ < (1 + 2 / (k : ℚ)) * (∑ e : Fin m, xStar e) := by linarith
      _ ≤ (1 + 2 / (k : ℚ)) * (∑ e : Fin m, x e) := hmono

/-- Enumeration of the `15` simple undirected edges `(a < b)` of `K_6`. -/
def k6EdgePairs : Fin 15 → Fin 6 × Fin 6
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (0, 5)
  | 5 => (1, 2)
  | 6 => (1, 3)
  | 7 => (1, 4)
  | 8 => (1, 5)
  | 9 => (2, 3)
  | 10 => (2, 4)
  | 11 => (2, 5)
  | 12 => (3, 4)
  | 13 => (3, 5)
  | 14 => (4, 5)

/-- Explicit `30`-vertex, `90`-edge simple loop-free graph (`5` clusters of `K_6` on `6 * c + j`,
linked around `C_5` by `3` vertex-disjoint simple edges `(6c + r, 6((c+1)%5) + r + 3)` for `r ∈ {0, 1, 2}`). -/
def weighted5Ecss30Graph : UndirEdgeSet 30 90 where
  endpoints e :=
    if h : e.1 < 75 then
      let c := e.1 / 15
      let p := k6EdgePairs ⟨e.1 % 15, Nat.mod_lt _ (by decide)⟩
      (⟨6 * c + p.1.1, by omega⟩, ⟨6 * c + p.2.1, by omega⟩)
    else
      let idx := e.1 - 75
      let c := idx / 3
      let r := idx % 3
      let cNext := (c + 1) % 5
      (⟨6 * c + r, by omega⟩, ⟨6 * cNext + (r + 3), by omega⟩)
  no_loops e := by fin_cases e <;> decide

/-- Edge weights on `weighted5Ecss30Graph`: weight `1` strictly on the `5` third-spoke `C_5` edges
(`e = 75 + 3 * c + 2`, i.e. `e ∈ {77, 80, 83, 86, 89}`), and weight `0` on all other `85` edges. -/
def weighted5Ecss30Cost (e : Fin 90) : ℚ :=
  if 75 ≤ e.1 ∧ (e.1 - 75) % 3 = 2 then 1 else 0

/-- Fractional `5`-ECSS solution on `weighted5Ecss30Graph`: `1 / 2` on the `5` weight-`1` edges and
`1` on all `85` weight-`0` edges. -/
def weighted5Ecss30FracVec (e : Fin 90) : ℚ :=
  if 75 ≤ e.1 ∧ (e.1 - 75) % 3 = 2 then 1 / 2 else 1

/-- Cluster cut `V_c = {v : Fin 30 | v / 6 = c}` (`c : Fin 5`) of `weighted5Ecss30Graph`. -/
def weighted5Cluster (c : Fin 5) : Finset (Fin 30) :=
  Finset.univ.filter fun v : Fin 30 => v.1 / 6 = c.1

/-- **`30`-Vertex Simple-Graph Weighted `5`-ECSS Counterexample to `(1 + 2 / k)`
(`weighted_five_ecss_breaks_one_plus_two_div_k`):**
1. `weighted5Ecss30Graph` is a **simple** loop-free graph (no two distinct edges share the same
   unordered endpoint pair `s(u, w)`), and `weighted5Ecss30Cost` is non-negative;
2. `weighted5Ecss30FracVec` is `5`-ECSS LP-feasible across all `2^{30}` subsets of `Fin 30` with
   exact weighted LP optimum `5 / 2` (`∀ x, IsCutCoverLPFeasible ... x → 5 / 2 ≤ ∑ c_e x_e`);
3. Every integral `5`-ECSS edge set `F ⊆ Fin 90` has weighted cost `≥ 4` (attained at `4` by
   omitting `e = 89`), yielding exact weighted integrality ratio
   `4 / (5 / 2) = 8 / 5 > 7 / 5 = 1 + 2 / 5` (`k = 5`). -/
theorem weighted_five_ecss_breaks_one_plus_two_div_k :
    (∀ e₁ e₂ : Fin 90, e₁ ≠ e₂ →
      s((weighted5Ecss30Graph.endpoints e₁).1, (weighted5Ecss30Graph.endpoints e₁).2) ≠
      s((weighted5Ecss30Graph.endpoints e₂).1, (weighted5Ecss30Graph.endpoints e₂).2)) ∧
    IsCutCoverLPFeasible weighted5Ecss30Graph (uniformKCutReq 30 5) weighted5Ecss30FracVec ∧
    (∑ e : Fin 90, weighted5Ecss30Cost e * weighted5Ecss30FracVec e = (5 / 2 : ℚ)) ∧
    (∀ x : Fin 90 → ℚ,
      IsCutCoverLPFeasible weighted5Ecss30Graph (uniformKCutReq 30 5) x →
      (5 / 2 : ℚ) ≤ ∑ e : Fin 90, weighted5Ecss30Cost e * x e) ∧
    ((∀ S : Finset (Fin 30), ¬(S = ∅ ∨ S = Finset.univ) →
        5 ≤ cutCardOn weighted5Ecss30Graph (Finset.univ.erase ⟨89, by decide⟩) S) ∧
      (∑ e ∈ Finset.univ.erase (⟨89, by decide⟩ : Fin 90), weighted5Ecss30Cost e) = 4 ∧
      ∀ F : Finset (Fin 90),
        (∀ S : Finset (Fin 30), ¬(S = ∅ ∨ S = Finset.univ) →
          5 ≤ cutCardOn weighted5Ecss30Graph F S) →
        (4 : ℚ) ≤ ∑ e ∈ F, weighted5Ecss30Cost e) ∧
    ((4 : ℚ) / (5 / 2 : ℚ) = 8 / 5 ∧ (1 + 2 / (5 : ℚ) < (8 / 5 : ℚ))) := by
  have hsimple : ∀ e₁ e₂ : Fin 90, e₁ ≠ e₂ →
      s((weighted5Ecss30Graph.endpoints e₁).1, (weighted5Ecss30Graph.endpoints e₁).2) ≠
      s((weighted5Ecss30Graph.endpoints e₂).1, (weighted5Ecss30Graph.endpoints e₂).2) := by
    let normPair (e : Fin 90) : Nat × Nat :=
      let p := weighted5Ecss30Graph.endpoints e
      (min p.1.1 p.2.1, max p.1.1 p.2.1)
    have hnodup : ((List.finRange 90).map normPair).Nodup := by decide
    intro e₁ e₂ hne hs
    have h12 : normPair e₁ = normPair e₂ := by
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp [normPair]; rw [h1, h2]
      · dsimp [normPair]; rw [h1, h2, Nat.min_comm, Nat.max_comm]
    have hinj := List.nodup_map_iff_inj_on (List.nodup_finRange 90) |>.mp hnodup
    exact hne (hinj e₁ (List.mem_finRange e₁) e₂ (List.mem_finRange e₂) h12)
  have hk6_cut : ∀ T : Finset (Fin 6), ¬(T = ∅ ∨ T = Finset.univ) →
      5 ≤ (Finset.univ.filter fun p : Fin 15 =>
        let uv := k6EdgePairs p
        decide ((uv.1 ∈ T ∧ uv.2 ∉ T) ∨ (uv.1 ∉ T ∧ uv.2 ∈ T)) = true).card := by
    decide
  have hc5_cut : ∀ C : Finset (Fin 5), ¬(C = ∅ ∨ C = Finset.univ) →
      2 ≤ (Finset.univ.filter fun c : Fin 5 =>
        decide ((c ∈ C ∧ (⟨(c.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∉ C) ∨
          (c ∉ C ∧ (⟨(c.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∈ C)) = true).card := by
    decide
  let clVert (c : Fin 5) (j : Fin 6) : Fin 30 := ⟨6 * c.1 + j.1, by omega⟩
  let slice (c : Fin 5) (S : Finset (Fin 30)) : Finset (Fin 6) :=
    Finset.univ.filter fun j : Fin 6 => clVert c j ∈ S
  let intraIdx (c : Fin 5) (p : Fin 15) : Fin 90 := ⟨15 * c.1 + p.1, by omega⟩
  let interIdx (c : Fin 5) (r : Fin 3) : Fin 90 := ⟨75 + 3 * c.1 + r.1, by omega⟩
  have hintra_cross : ∀ (c : Fin 5) (p : Fin 15) (S : Finset (Fin 30)),
      edgeCrossesSet weighted5Ecss30Graph S (intraIdx c p) =
      decide (((k6EdgePairs p).1 ∈ slice c S ∧ (k6EdgePairs p).2 ∉ slice c S) ∨
        ((k6EdgePairs p).1 ∉ slice c S ∧ (k6EdgePairs p).2 ∈ slice c S)) := by
    intro c p S
    have hlt : 15 * c.1 + p.1 < 75 := by omega
    have hdiv : (15 * c.1 + p.1) / 15 = c.1 := by omega
    have hmod : (⟨(15 * c.1 + p.1) % 15, Nat.mod_lt _ (by decide)⟩ : Fin 15) = p :=
      Fin.ext (by dsimp; omega)
    unfold edgeCrossesSet weighted5Ecss30Graph; dsimp only [intraIdx, slice, clVert]
    simp only [hlt, ↓reduceDIte, hdiv, hmod, Finset.mem_filter, Finset.mem_univ, true_and]
  have hinter_cross : ∀ (c : Fin 5) (r : Fin 3) (S : Finset (Fin 30)),
      edgeCrossesSet weighted5Ecss30Graph S (interIdx c r) =
      decide ((clVert c ⟨r.1, by omega⟩ ∈ S ∧
          clVert ⟨(c.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ ⟨r.1 + 3, by omega⟩ ∉ S) ∨
        (clVert c ⟨r.1, by omega⟩ ∉ S ∧
          clVert ⟨(c.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ ⟨r.1 + 3, by omega⟩ ∈ S)) := by
    intro c r S
    have hnlt : ¬(75 + 3 * c.1 + r.1 < 75) := by omega
    have hsub : 75 + 3 * c.1 + r.1 - 75 = 3 * c.1 + r.1 := by omega
    have hdiv : (3 * c.1 + r.1) / 3 = c.1 := by omega
    have hmod : (3 * c.1 + r.1) % 3 = r.1 := by omega
    unfold edgeCrossesSet weighted5Ecss30Graph; dsimp only [interIdx, clVert]
    simp only [hnlt, ↓reduceDIte, hsub, hdiv, hmod]
  have hfeas_frac :
      IsCutCoverLPFeasible weighted5Ecss30Graph (uniformKCutReq 30 5) weighted5Ecss30FracVec := by
    refine ⟨fun e => by unfold weighted5Ecss30FracVec; split_ifs <;> norm_num,
      fun e => by unfold weighted5Ecss30FracVec; split_ifs <;> norm_num, fun S => ?_⟩
    by_cases htriv : S = ∅ ∨ S = Finset.univ
    · rcases htriv with rfl | rfl <;> simp [uniformKCutReq]
    · have hreq : (uniformKCutReq 30 5 S : ℚ) = 5 := by simp [uniformKCutReq, htriv]
      rw [hreq]
      have hterm_nn : ∀ e : Fin 90,
          0 ≤ (if edgeCrossesSet weighted5Ecss30Graph S e then weighted5Ecss30FracVec e else 0) :=
        fun e => by unfold weighted5Ecss30FracVec; split_ifs <;> norm_num
      by_cases hsplit : ∃ c : Fin 5, ¬(slice c S = ∅ ∨ slice c S = Finset.univ)
      · obtain ⟨c, hc_split⟩ := hsplit
        have hk6 := hk6_cut (slice c S) hc_split
        let emb_c : Fin 15 ↪ Fin 90 :=
          ⟨intraIdx c, fun p₁ p₂ h => Fin.ext (by
            have hv := congrArg Fin.val h; dsimp [intraIdx] at hv; omega)⟩
        have hsub_sum :
            (∑ p : Fin 15, if edgeCrossesSet weighted5Ecss30Graph S (emb_c p)
              then weighted5Ecss30FracVec (emb_c p) else 0) ≤
            cutSum weighted5Ecss30Graph S weighted5Ecss30FracVec := by
          unfold cutSum
          have hmap := Finset.sum_map Finset.univ emb_c
            (fun e => if edgeCrossesSet weighted5Ecss30Graph S e then weighted5Ecss30FracVec e else 0)
          change _ ≤ _; rw [← hmap]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => hterm_nn e
        have hval1 : ∀ p : Fin 15, weighted5Ecss30FracVec (emb_c p) = 1 := fun p => by
          have hp := p.2; have hc_lt := c.2
          have hn75 : ¬(75 ≤ 15 * c.1 + p.1 ∧ (15 * c.1 + p.1 - 75) % 3 = 2) := by omega
          change weighted5Ecss30FracVec (intraIdx c p) = 1; unfold weighted5Ecss30FracVec
          dsimp only [intraIdx]; simp only [hn75, ↓reduceIte]
        have heq_card : (∑ p : Fin 15, if edgeCrossesSet weighted5Ecss30Graph S (emb_c p)
            then weighted5Ecss30FracVec (emb_c p) else 0) =
            ((Finset.univ.filter fun p : Fin 15 =>
              decide (((k6EdgePairs p).1 ∈ slice c S ∧ (k6EdgePairs p).2 ∉ slice c S) ∨
                ((k6EdgePairs p).1 ∉ slice c S ∧ (k6EdgePairs p).2 ∈ slice c S)) = true).card : ℚ) := by
          simp only [hval1]
          have hc_eq : ∀ p : Fin 15, edgeCrossesSet weighted5Ecss30Graph S (emb_c p) =
              decide (((k6EdgePairs p).1 ∈ slice c S ∧ (k6EdgePairs p).2 ∉ slice c S) ∨
                ((k6EdgePairs p).1 ∉ slice c S ∧ (k6EdgePairs p).2 ∈ slice c S)) :=
            fun p => hintra_cross c p S
          simp only [hc_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        dsimp only at hk6
        have h5 : (5 : ℚ) ≤
            ((Finset.univ.filter fun p : Fin 15 =>
              decide (((k6EdgePairs p).1 ∈ slice c S ∧ (k6EdgePairs p).2 ∉ slice c S) ∨
                ((k6EdgePairs p).1 ∉ slice c S ∧ (k6EdgePairs p).2 ∈ slice c S)) = true).card : ℚ) := by
          exact_mod_cast hk6
        linarith
      · push Not at hsplit
        let C : Finset (Fin 5) := Finset.univ.filter fun c : Fin 5 => (0 : Fin 6) ∈ slice c S
        have hmem_iff : ∀ (c : Fin 5) (j : Fin 6), clVert c j ∈ S ↔ c ∈ C := by
          intro c j
          rcases hsplit c with hemp | huniv
          · constructor
            · intro h
              have : j ∈ slice c S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
              rw [hemp] at this; exact False.elim (Finset.notMem_empty j this)
            · intro hcC
              have : (0 : Fin 6) ∈ slice c S := (Finset.mem_filter.mp hcC).2
              rw [hemp] at this; exact False.elim (Finset.notMem_empty 0 this)
          · have hj : clVert c j ∈ S := by
              have : j ∈ slice c S := huniv ▸ Finset.mem_univ j
              exact (Finset.mem_filter.mp this).2
            have h0 : clVert c 0 ∈ S := by
              have : (0 : Fin 6) ∈ slice c S := huniv ▸ Finset.mem_univ 0
              exact (Finset.mem_filter.mp this).2
            simp [C, slice, hj, h0]
        have hCtriv : ¬(C = ∅ ∨ C = Finset.univ) := by
          rintro (hCe | hCu)
          · apply htriv; left
            ext v
            simp only [Finset.notMem_empty, iff_false]; intro hv
            let c : Fin 5 := ⟨v.1 / 6, by omega⟩
            let j : Fin 6 := ⟨v.1 % 6, by omega⟩
            have hv_eq : clVert c j = v := Fin.ext (by dsimp [clVert, c, j]; omega)
            rw [← hv_eq, hmem_iff c j, hCe] at hv; exact Finset.notMem_empty c hv
          · apply htriv; right
            ext v
            simp only [Finset.mem_univ, iff_true]
            let c : Fin 5 := ⟨v.1 / 6, by omega⟩
            let j : Fin 6 := ⟨v.1 % 6, by omega⟩
            have hv_eq : clVert c j = v := Fin.ext (by dsimp [clVert, c, j]; omega)
            rw [← hv_eq, hmem_iff c j, hCu]; exact Finset.mem_univ c
        have hc5 := hc5_cut C hCtriv
        let emb_inter : Fin 5 × Fin 3 ↪ Fin 90 :=
          ⟨fun cr => interIdx cr.1 cr.2, fun a b h => by
            have hv := congrArg Fin.val h
            dsimp [interIdx] at hv
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
        have hsub_sum :
            (∑ cr : Fin 5 × Fin 3, if edgeCrossesSet weighted5Ecss30Graph S (emb_inter cr)
              then weighted5Ecss30FracVec (emb_inter cr) else 0) ≤
            cutSum weighted5Ecss30Graph S weighted5Ecss30FracVec := by
          unfold cutSum
          have hmap := Finset.sum_map Finset.univ emb_inter
            (fun e => if edgeCrossesSet weighted5Ecss30Graph S e then weighted5Ecss30FracVec e else 0)
          rw [← hmap]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => hterm_nn e
        have hstep_val : ∀ c : Fin 5,
            (∑ r : Fin 3, if edgeCrossesSet weighted5Ecss30Graph S (interIdx c r)
              then weighted5Ecss30FracVec (interIdx c r) else 0) =
            if decide ((c ∈ C ∧ (⟨(c.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∉ C) ∨
              (c ∉ C ∧ (⟨(c.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∈ C)) = true
            then (5 / 2 : ℚ) else 0 := by
          intro c
          have hr_cr : ∀ r : Fin 3, edgeCrossesSet weighted5Ecss30Graph S (interIdx c r) =
              decide ((c ∈ C ∧ (⟨(c.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∉ C) ∨
                (c ∉ C ∧ (⟨(c.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∈ C)) := fun r => by
            rw [hinter_cross c r S]; simp only [hmem_iff]
          simp only [hr_cr, Fin.sum_univ_three]
          have hv0 : weighted5Ecss30FracVec (interIdx c 0) = 1 := by
            have h0 : ((interIdx c 0).1 - 75) % 3 ≠ 2 := by dsimp [interIdx]; omega
            unfold weighted5Ecss30FracVec; simp [h0]
          have hv1 : weighted5Ecss30FracVec (interIdx c 1) = 1 := by
            have h1 : ((interIdx c 1).1 - 75) % 3 ≠ 2 := by dsimp [interIdx]; omega
            unfold weighted5Ecss30FracVec; simp [h1]
          have hv2 : weighted5Ecss30FracVec (interIdx c 2) = 1 / 2 := by
            have h2a : 75 ≤ (interIdx c 2).1 := by dsimp [interIdx]; omega
            have h2b : ((interIdx c 2).1 - 75) % 3 = 2 := by dsimp [interIdx]; omega
            unfold weighted5Ecss30FracVec; simp [h2a, h2b]
          rw [hv0, hv1, hv2]
          cases decide ((c ∈ C ∧ (⟨(c.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∉ C) ∨
            (c ∉ C ∧ (⟨(c.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∈ C)) <;> norm_num
        have hprod_sum :
            (∑ cr : Fin 5 × Fin 3, if edgeCrossesSet weighted5Ecss30Graph S (emb_inter cr)
              then weighted5Ecss30FracVec (emb_inter cr) else 0) =
            ((Finset.univ.filter fun c : Fin 5 =>
              decide ((c ∈ C ∧ (⟨(c.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∉ C) ∨
                (c ∉ C ∧ (⟨(c.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∈ C)) = true).card : ℚ) *
              (5 / 2 : ℚ) := by
          rw [Fintype.sum_prod_type]
          change (∑ c : Fin 5, ∑ r : Fin 3,
              if edgeCrossesSet weighted5Ecss30Graph S (interIdx c r)
              then weighted5Ecss30FracVec (interIdx c r) else 0) = _
          simp only [hstep_val, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have h2q : (2 : ℚ) ≤ ((Finset.univ.filter fun c : Fin 5 =>
            decide ((c ∈ C ∧ (⟨(c.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∉ C) ∨
              (c ∉ C ∧ (⟨(c.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∈ C)) = true).card : ℚ) := by
          exact_mod_cast hc5
        linarith
  -- Dual LP lower bound `5 / 2 ≤ ∑ c_e x_e` by summing the `5` cluster cuts `weighted5Cluster c`!
  have hlp_lb : ∀ x : Fin 90 → ℚ,
      IsCutCoverLPFeasible weighted5Ecss30Graph (uniformKCutReq 30 5) x →
      (5 / 2 : ℚ) ≤ ∑ e : Fin 90, weighted5Ecss30Cost e * x e := by
    intro x hx
    have hCl_triv : ∀ c : Fin 5, ¬(weighted5Cluster c = ∅ ∨ weighted5Cluster c = Finset.univ) := by
      decide
    have hCl_sum : (25 : ℚ) ≤ ∑ c : Fin 5, cutSum weighted5Ecss30Graph (weighted5Cluster c) x := by
      calc (25 : ℚ) = ∑ _c : Fin 5, (5 : ℚ) := by norm_num
        _ ≤ ∑ c : Fin 5, cutSum weighted5Ecss30Graph (weighted5Cluster c) x := by
            refine Finset.sum_le_sum fun c _ => ?_
            have hge := hx.cut_ge (weighted5Cluster c)
            have hr : (uniformKCutReq 30 5 (weighted5Cluster c) : ℚ) = 5 := by
              simp [uniformKCutReq, hCl_triv c]
            rwa [hr] at hge
    have hpt_nat : ∀ e : Fin 90,
        (Finset.univ.filter fun c : Fin 5 =>
          edgeCrossesSet weighted5Ecss30Graph (weighted5Cluster c) e = true).card =
        if 75 ≤ e.1 then 2 else 0 := by
      decide
    have hpt_cl : ∀ e : Fin 90,
        (∑ c : Fin 5, if edgeCrossesSet weighted5Ecss30Graph (weighted5Cluster c) e
          then (1 : ℚ) else 0) =
        if 75 ≤ e.1 then 2 else 0 := by
      intro e; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hpt_nat e]
      split_ifs <;> norm_num
    have hexch : (∑ c : Fin 5, cutSum weighted5Ecss30Graph (weighted5Cluster c) x) =
        ∑ e : Fin 90, (if 75 ≤ e.1 then (2 : ℚ) else 0) * x e := by
      unfold cutSum; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← hpt_cl e, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
    -- Split `75 ≤ e` into the `10` weight-`0` inter-cluster edges (`x e ≤ 1`, contributing `≤ 20`)
    -- and the `5` weight-`1` inter-cluster edges (`2 * ∑ c_e x_e`)!
    have hbound_pt : ∀ e : Fin 90,
        (if 75 ≤ e.1 then (2 : ℚ) else 0) * x e ≤
          2 * (weighted5Ecss30Cost e * x e) +
          (if 75 ≤ e.1 ∧ (e.1 - 75) % 3 ≠ 2 then (2 : ℚ) else 0) := by
      intro e
      have hle1 := hx.le_one e
      have hnn := hx.nonneg e
      unfold weighted5Ecss30Cost
      by_cases h75 : 75 ≤ e.1
      · by_cases hm2 : (e.1 - 75) % 3 = 2
        · simp [h75, hm2]
        · simp [h75, hm2]; linarith
      · simp [h75]
    have hsum_le : (∑ e : Fin 90, (if 75 ≤ e.1 then (2 : ℚ) else 0) * x e) ≤
        2 * (∑ e : Fin 90, weighted5Ecss30Cost e * x e) +
        ∑ e : Fin 90, (if 75 ≤ e.1 ∧ (e.1 - 75) % 3 ≠ 2 then (2 : ℚ) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun e _ => hbound_pt e
    have hconst10 :
        (Finset.univ.filter fun e : Fin 90 => 75 ≤ e.1 ∧ (e.1 - 75) % 3 ≠ 2).card = 10 := by
      decide
    have hconst20 :
        (∑ e : Fin 90, (if 75 ≤ e.1 ∧ (e.1 - 75) % 3 ≠ 2 then (2 : ℚ) else 0)) = 20 := by
      rw [← Finset.sum_filter, Finset.sum_const, hconst10]; norm_num
    linarith
  let F89 : Finset (Fin 90) := Finset.univ.erase ⟨89, by decide⟩
  have hint_feas89 : ∀ S : Finset (Fin 30), ¬(S = ∅ ∨ S = Finset.univ) →
      5 ≤ cutCardOn weighted5Ecss30Graph F89 S := by
    intro S htriv
    by_cases hsplit : ∃ c : Fin 5, ¬(slice c S = ∅ ∨ slice c S = Finset.univ)
    · obtain ⟨c, hc_split⟩ := hsplit
      have hk6 := hk6_cut (slice c S) hc_split
      let emb_c : Fin 15 ↪ Fin 90 :=
        ⟨intraIdx c, fun p₁ p₂ h => Fin.ext (by
          have hv := congrArg Fin.val h; dsimp [intraIdx] at hv; omega)⟩
      have hsub : (Finset.univ.filter fun p : Fin 15 =>
          decide (((k6EdgePairs p).1 ∈ slice c S ∧ (k6EdgePairs p).2 ∉ slice c S) ∨
            ((k6EdgePairs p).1 ∉ slice c S ∧ (k6EdgePairs p).2 ∈ slice c S)) = true).map emb_c ⊆
          F89.filter (fun e => edgeCrossesSet weighted5Ecss30Graph S e = true) := by
        intro e he
        rcases Finset.mem_map.mp he with ⟨p, hp, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro h89
          have hp_lt := p.2; have hc_lt := c.2
          have hv : 15 * c.1 + p.1 = 89 := congrArg Fin.val h89
          omega
        · rw [show emb_c p = intraIdx c p from rfl, hintra_cross c p S]
          exact (Finset.mem_filter.mp hp).2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map] at hle; exact hk6.trans hle
    · push Not at hsplit
      let C : Finset (Fin 5) := Finset.univ.filter fun c : Fin 5 => (0 : Fin 6) ∈ slice c S
      have hmem_iff : ∀ (c : Fin 5) (j : Fin 6), clVert c j ∈ S ↔ c ∈ C := by
        intro c j
        rcases hsplit c with hemp | huniv
        · constructor
          · intro h
            have : j ∈ slice c S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
            rw [hemp] at this; exact False.elim (Finset.notMem_empty j this)
          · intro hcC
            have : (0 : Fin 6) ∈ slice c S := (Finset.mem_filter.mp hcC).2
            rw [hemp] at this; exact False.elim (Finset.notMem_empty 0 this)
        · have hj : clVert c j ∈ S := by
            have : j ∈ slice c S := huniv ▸ Finset.mem_univ j
            exact (Finset.mem_filter.mp this).2
          have h0 : clVert c 0 ∈ S := by
            have : (0 : Fin 6) ∈ slice c S := huniv ▸ Finset.mem_univ 0
            exact (Finset.mem_filter.mp this).2
          simp [C, slice, hj, h0]
      have hCtriv : ¬(C = ∅ ∨ C = Finset.univ) := by
        rintro (hCe | hCu)
        · apply htriv; left
          ext v; simp only [Finset.notMem_empty, iff_false]; intro hv
          let c : Fin 5 := ⟨v.1 / 6, by omega⟩
          let j : Fin 6 := ⟨v.1 % 6, by omega⟩
          have hv_eq : clVert c j = v := Fin.ext (by dsimp [clVert, c, j]; omega)
          rw [← hv_eq, hmem_iff c j, hCe] at hv; exact Finset.notMem_empty c hv
        · apply htriv; right
          ext v; simp only [Finset.mem_univ, iff_true]
          let c : Fin 5 := ⟨v.1 / 6, by omega⟩
          let j : Fin 6 := ⟨v.1 % 6, by omega⟩
          have hv_eq : clVert c j = v := Fin.ext (by dsimp [clVert, c, j]; omega)
          rw [← hv_eq, hmem_iff c j, hCu]; exact Finset.mem_univ c
      have hc5_five : ∀ D : Finset (Fin 5), ¬(D = ∅ ∨ D = Finset.univ) →
          5 ≤ (Finset.univ.filter fun cr : Fin 5 × Fin 3 =>
            !(cr.1 = 4 ∧ cr.2 = 2) &&
            decide ((cr.1 ∈ D ∧ (⟨(cr.1.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∉ D) ∨
              (cr.1 ∉ D ∧ (⟨(cr.1.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∈ D))).card := by
        decide
      let emb_inter : Fin 5 × Fin 3 ↪ Fin 90 :=
        ⟨fun cr => interIdx cr.1 cr.2, fun a b h => by
          have hv := congrArg Fin.val h; dsimp [interIdx] at hv
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
      have hsub : (Finset.univ.filter fun cr : Fin 5 × Fin 3 =>
          (!(cr.1 = 4 ∧ cr.2 = 2) &&
          decide ((cr.1 ∈ C ∧ (⟨(cr.1.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∉ C) ∨
            (cr.1 ∉ C ∧ (⟨(cr.1.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∈ C))) = true).map
          emb_inter ⊆
          F89.filter (fun e => edgeCrossesSet weighted5Ecss30Graph S e = true) := by
        intro e he
        rcases Finset.mem_map.mp he with ⟨⟨c, r⟩, hcr, rfl⟩
        have hcond := (Finset.mem_filter.mp hcr).2
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro h89
          have hc_lt := c.2; have hr_lt := r.2
          have hv : 75 + 3 * c.1 + r.1 = 89 := congrArg Fin.val h89
          exact hcond.1 ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
        · change edgeCrossesSet weighted5Ecss30Graph S (interIdx c r) = true
          rw [hinter_cross c r S]; simp only [hmem_iff]
          exact hcond.2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map] at hle; exact (hc5_five C hCtriv).trans hle
  have hint_lb : ∀ F : Finset (Fin 90),
      (∀ S : Finset (Fin 30), ¬(S = ∅ ∨ S = Finset.univ) →
        5 ≤ cutCardOn weighted5Ecss30Graph F S) →
      (4 : ℚ) ≤ ∑ e ∈ F, weighted5Ecss30Cost e := by
    intro F hF
    let bSpoke : Fin 5 → Bool := fun c => decide (interIdx c 2 ∈ F)
    have hspoke4 : 4 ≤ (Finset.univ.filter fun c : Fin 5 => bSpoke c = true).card := by
      by_contra hlt4
      have hexC : ∀ b : Fin 5 → Bool,
          ¬(4 ≤ (Finset.univ.filter fun c : Fin 5 => b c = true).card) →
          ∃ C : Finset (Fin 5), ¬(C = ∅ ∨ C = Finset.univ) ∧
            (Finset.univ.filter fun cr : Fin 5 × Fin 3 =>
              (decide (cr.2.1 < 2) || b cr.1) &&
              decide ((cr.1 ∈ C ∧ (⟨(cr.1.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∉ C) ∨
                (cr.1 ∉ C ∧ (⟨(cr.1.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∈ C))).card ≤ 4 := by
        decide
      obtain ⟨C, hCtriv, hle4⟩ := hexC bSpoke hlt4
      let S : Finset (Fin 30) := Finset.univ.filter fun v : Fin 30 =>
        (⟨v.1 / 6, by omega⟩ : Fin 5) ∈ C
      have hStriv : ¬(S = ∅ ∨ S = Finset.univ) := by
        rintro (hSe | hSu)
        · apply hCtriv; left
          ext c; simp only [Finset.notMem_empty, iff_false]; intro hc
          have : (⟨6 * c.1, by omega⟩ : Fin 30) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hdiv : (⟨6 * c.1 / 6, by omega⟩ : Fin 5) = c := Fin.ext (by dsimp; omega)
              rwa [hdiv]⟩
          rw [hSe] at this; exact Finset.notMem_empty _ this
        · apply hCtriv; right
          ext c; simp only [Finset.mem_univ, iff_true]
          have : (⟨6 * c.1, by omega⟩ : Fin 30) ∈ S := hSu ▸ Finset.mem_univ _
          have hmem := (Finset.mem_filter.mp this).2
          have hdiv : (⟨6 * c.1 / 6, by omega⟩ : Fin 5) = c := Fin.ext (by dsimp; omega)
          rwa [hdiv] at hmem
      let emb_inter : Fin 5 × Fin 3 ↪ Fin 90 :=
        ⟨fun cr => interIdx cr.1 cr.2, fun a b h => by
          have hv := congrArg Fin.val h; dsimp [interIdx] at hv
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
      have hsub_F : F.filter (fun e => edgeCrossesSet weighted5Ecss30Graph S e = true) ⊆
          (Finset.univ.filter fun cr : Fin 5 × Fin 3 =>
            ((decide (cr.2.1 < 2) || bSpoke cr.1) &&
            decide ((cr.1 ∈ C ∧ (⟨(cr.1.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∉ C) ∨
              (cr.1 ∉ C ∧ (⟨(cr.1.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ∈ C))) = true).map
          emb_inter := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heF, hcrS⟩
        by_cases h75 : e.1 < 75
        · let c : Fin 5 := ⟨e.1 / 15, by omega⟩
          let p : Fin 15 := ⟨e.1 % 15, by omega⟩
          have he_eq : e = intraIdx c p := Fin.ext (by dsimp [intraIdx, c, p]; omega)
          rw [he_eq, hintra_cross c p S] at hcrS
          simp only [decide_eq_true_eq, slice, Finset.mem_filter, Finset.mem_univ, true_and,
            S, clVert] at hcrS
          have hd1 : (⟨(6 * c.1 + (k6EdgePairs p).1.1) / 6, by omega⟩ : Fin 5) = c := by
            have := (k6EdgePairs p).1.2
            exact Fin.ext (by dsimp; omega)
          have hd2 : (⟨(6 * c.1 + (k6EdgePairs p).2.1) / 6, by omega⟩ : Fin 5) = c := by
            have := (k6EdgePairs p).2.2
            exact Fin.ext (by dsimp; omega)
          rcases hcrS with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hd1] at h1; rw [hd2] at h2; exact False.elim (h2 h1)
          · rw [hd1] at h1; rw [hd2] at h2; exact False.elim (h1 h2)
        · let c : Fin 5 := ⟨(e.1 - 75) / 3, by omega⟩
          let r : Fin 3 := ⟨(e.1 - 75) % 3, by omega⟩
          have he_eq : e = emb_inter (c, r) := Fin.ext (by
            change e.1 = 75 + 3 * c.1 + r.1; dsimp [c, r]; omega)
          rw [he_eq]
          refine Finset.mem_map_of_mem emb_inter (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
          refine ⟨?_, ?_⟩
          · by_cases hr2 : r.1 < 2
            · exact Or.inl hr2
            · right
              have hr_lt := r.2
              have hr_eq : r = 2 := Fin.ext (by dsimp; omega)
              have he2 : e = interIdx c 2 := by rw [he_eq, hr_eq]; rfl
              dsimp [bSpoke]; rw [decide_eq_true_eq, ← he2]
              exact heF
          · rw [he_eq] at hcrS
            change edgeCrossesSet weighted5Ecss30Graph S (interIdx c r) = true at hcrS
            rw [hinter_cross c r S] at hcrS
            simp only [decide_eq_true_eq, S, Finset.mem_filter, Finset.mem_univ, true_and,
              clVert] at hcrS
            have hr_lt := r.2; have hc_lt := c.2
            have hd1 : (⟨(6 * c.1 + r.1) / 6, by omega⟩ : Fin 5) = c := Fin.ext (by dsimp; omega)
            have hd2 : (⟨(6 * ((c.1 + 1) % 5) + (r.1 + 3)) / 6, by omega⟩ : Fin 5) =
                ⟨(c.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by dsimp; omega)
            rcases hcrS with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [hd1] at h1; rw [hd2] at h2; exact Or.inl ⟨h1, h2⟩
            · rw [hd1] at h1; rw [hd2] at h2; exact Or.inr ⟨h1, h2⟩
      have hcard_le : (F.filter (fun e => edgeCrossesSet weighted5Ecss30Graph S e = true)).card ≤ 4 :=
        (Finset.card_le_card hsub_F).trans (by rw [Finset.card_map]; exact hle4)
      have hcard_ge := hF S hStriv
      unfold cutCardOn at hcard_ge; omega
    let emb2 : Fin 5 ↪ Fin 90 :=
      ⟨fun c => interIdx c 2, fun c₁ c₂ h => Fin.ext (by
        have hv := congrArg Fin.val h; dsimp [interIdx] at hv; omega)⟩
    have hsub2 : (Finset.univ.filter fun c : Fin 5 => bSpoke c = true).map emb2 ⊆ F := by
      intro e he
      rcases Finset.mem_map.mp he with ⟨c, hc, rfl⟩
      have hb := (Finset.mem_filter.mp hc).2
      dsimp [bSpoke] at hb; exact of_decide_eq_true hb
    have hcost_ge : (∑ e ∈ (Finset.univ.filter fun c : Fin 5 => bSpoke c = true).map emb2,
        weighted5Ecss30Cost e) ≤ ∑ e ∈ F, weighted5Ecss30Cost e :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun e _ _ => by
        unfold weighted5Ecss30Cost; split_ifs <;> norm_num
    rw [Finset.sum_map] at hcost_ge
    have hc1 : ∀ c : Fin 5, weighted5Ecss30Cost (emb2 c) = 1 := fun c => by
      have hc_lt := c.2
      have h2 : 75 ≤ (interIdx c 2).1 ∧ ((interIdx c 2).1 - 75) % 3 = 2 := by
        dsimp [interIdx]; omega
      change weighted5Ecss30Cost (interIdx c 2) = 1; unfold weighted5Ecss30Cost
      simp only [h2, and_self, ↓reduceIte]
    simp only [hc1, Finset.sum_const, nsmul_eq_mul, mul_one] at hcost_ge
    have h4q : (4 : ℚ) ≤ ((Finset.univ.filter fun c : Fin 5 => bSpoke c = true).card : ℚ) := by
      exact_mod_cast hspoke4
    linarith
  have hcard5 :
      (Finset.univ.filter fun e : Fin 90 => 75 ≤ e.1 ∧ (e.1 - 75) % 3 = 2).card = 5 := by
    decide
  have hlp_val : ∑ e : Fin 90, weighted5Ecss30Cost e * weighted5Ecss30FracVec e = (5 / 2 : ℚ) := by
    have hpt : ∀ e : Fin 90, weighted5Ecss30Cost e * weighted5Ecss30FracVec e =
        if 75 ≤ e.1 ∧ (e.1 - 75) % 3 = 2 then (1 / 2 : ℚ) else 0 := fun e => by
      unfold weighted5Ecss30Cost weighted5Ecss30FracVec
      by_cases h : 75 ≤ e.1 ∧ (e.1 - 75) % 3 = 2
      · simp [h]
      · simp [h]
    simp only [hpt, ← Finset.sum_filter, Finset.sum_const, hcard5]; norm_num
  have hcard4 :
      (F89.filter fun e : Fin 90 => 75 ≤ e.1 ∧ (e.1 - 75) % 3 = 2).card = 4 := by
    decide
  have hcost89 : (∑ e ∈ F89, weighted5Ecss30Cost e) = 4 := by
    unfold weighted5Ecss30Cost; rw [← Finset.sum_filter, Finset.sum_const, hcard4]
    norm_num
  exact ⟨hsimple, hfeas_frac, hlp_val, hlp_lb, ⟨hint_feas89, hcost89, hint_lb⟩,
    ⟨by norm_num, by norm_num⟩⟩

/-!
## Section 4: `GeneralizedSteinerNetworkWanted` `NP`-Completeness via `3-SAT → 3DM`
-/

/-- Symmetrized loop-free simple graph on `Fin n` generated by an edge list `es`
(matching `atlas-lean`'s `edgeGraph`). -/
def edgeGraph (n : Nat) (es : List (Nat × Nat)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => ((u : Nat), (v : Nat)) ∈ es

/-- Adjacency in `edgeGraph n es` holds iff `u ≠ v` and `(u, v)` or `(v, u)` lies in `es`. -/
theorem edgeGraph_adj {n : Nat} {es : List (Nat × Nat)} {u v : Fin n} :
    (edgeGraph n es).Adj u v ↔ u ≠ v ∧ ((u.1, v.1) ∈ es ∨ (v.1, u.1) ∈ es) := by
  simp [edgeGraph, SimpleGraph.fromRel_adj]

/-- Decidable adjacency instance for `edgeGraph n es`. -/
instance instDecidableRelEdgeGraphAdj (n : Nat) (es : List (Nat × Nat)) :
    DecidableRel (edgeGraph n es).Adj := fun u v =>
  decidable_of_iff (u ≠ v ∧ ((u.1, v.1) ∈ es ∨ (v.1, u.1) ∈ es)) edgeGraph_adj.symm

/-- Exact `atlas-lean` `GeneralizedSteinerNetworkInstance` representation:
`(n, edges, demands, B)` where each edge is `(u, v, cost, capacity)` and each demand is
`(a, b, r)`. -/
abbrev GeneralizedSteinerNetworkInstance :=
  Nat × List (Nat × Nat × Nat × Nat) × List (Nat × Nat × Nat) × Nat

/-- Underlying simple graph of a `GeneralizedSteinerNetworkInstance`. -/
def gsnGraph (i : GeneralizedSteinerNetworkInstance) : SimpleGraph (Fin i.1) :=
  edgeGraph i.1 (i.2.1.map fun e => (e.1, e.2.1))

/-- Decidable adjacency instance for `gsnGraph i`. -/
instance instDecidableRelGsnGraphAdj (i : GeneralizedSteinerNetworkInstance) :
    DecidableRel (gsnGraph i).Adj := by
  unfold gsnGraph; infer_instance

/-- Exact `atlas-lean` `GeneralizedSteinerNetworkWellFormed` predicate. -/
def GeneralizedSteinerNetworkWellFormed (i : GeneralizedSteinerNetworkInstance) : Prop :=
  ((i.2.1.map fun e => (e.1, e.2.1)).Nodup ∧
    ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1 ∧
      (e.2.1, e.1) ∉ i.2.1.map fun e => (e.1, e.2.1)) ∧
  (i.2.2.1.map fun q => (q.1, q.2.1)).Nodup ∧
  (∀ q ∈ i.2.2.1, q.1 < i.1 ∧ q.2.1 < i.1 ∧ q.1 ≠ q.2.1) ∧
  0 < i.2.2.2

/-- Exact `atlas-lean` `GeneralizedSteinerNetworkFeasible` predicate: integer edge multiplicities
`f` within edge capacities and total cost `≤ B` supporting `r` paths per demand `(a, b, r)`
without exceeding `f k` on any edge `k`. -/
def GeneralizedSteinerNetworkFeasible (i : GeneralizedSteinerNetworkInstance) : Prop :=
  ∃ f : Fin i.2.1.length → Nat,
    (∀ k, f k ≤ (i.2.1.get k).2.2.2) ∧
    (∑ k, (i.2.1.get k).2.2.1 * f k ≤ i.2.2.2) ∧
    ∀ q ∈ i.2.2.1, ∀ (ha : q.1 < i.1) (hb : q.2.1 < i.1),
      ∃ paths : Fin q.2.2 → (gsnGraph i).Path ⟨q.1, ha⟩ ⟨q.2.1, hb⟩,
        ∀ k, (Finset.univ.filter fun l =>
          s((i.2.1.get k).1, (i.2.1.get k).2.1) ∈
            (paths l).1.edges.map (Sym2.map Fin.val)).card ≤ f k

/-- Construct a `SimpleGraph.Walk` from a non-empty `G.Adj`-chained list of vertices. -/
def walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ (vs : List V) (hne : vs ≠ []) (_hc : vs.IsChain G.Adj),
      G.Walk (vs.head hne) (vs.getLast hne)
  | [], hne, _ => False.elim (hne rfl)
  | [_], _, _ => SimpleGraph.Walk.nil
  | _ :: b :: rest, _, hc =>
      SimpleGraph.Walk.cons (List.isChain_cons_cons.mp hc).1
        (walkOfChain (b :: rest) (List.cons_ne_nil b rest) (List.isChain_cons_cons.mp hc).2)

/-- The vertex support of `walkOfChain vs hne hc` is identically `vs`. -/
theorem support_walkOfChain {V : Type*} {G : SimpleGraph V}
    (vs : List V) (hne : vs ≠ []) (hc : vs.IsChain G.Adj) :
    (walkOfChain vs hne hc).support = vs := by
  induction vs with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b rest' =>
          change a :: (walkOfChain (b :: rest') (List.cons_ne_nil b rest')
            (List.isChain_cons_cons.mp hc).2).support = a :: b :: rest'
          rw [ih (List.cons_ne_nil b rest') (List.isChain_cons_cons.mp hc).2]

/-- Every walk's vertex support satisfies `w.support.IsChain G.Adj`. -/
theorem walk_support_isChain {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support.IsChain G.Adj := by
  induction w with
  | nil => simp
  | @cons a b c h p ih =>
      cases hp : p.support with
      | nil => exact False.elim (SimpleGraph.Walk.support_ne_nil p hp)
      | cons x xs =>
          have hx : x = b := by
            have := SimpleGraph.Walk.head_support p
            simpa [hp] using this
          subst hx; rw [SimpleGraph.Walk.support_cons, hp]
          exact List.isChain_cons_cons.mpr ⟨h, hp ▸ ih⟩

/-- Consecutive vertex pairs of `w.support` coincide with `w.edges`. -/
theorem walk_edges_eq_zip_support {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.edges = (w.support.zip w.support.tail).map fun p => s(p.1, p.2) := by
  induction w with
  | nil => rfl
  | @cons a b c h p ih =>
      cases hp : p.support with
      | nil => exact False.elim (SimpleGraph.Walk.support_ne_nil p hp)
      | cons x xs =>
          have hx : x = b := by
            have := SimpleGraph.Walk.head_support p
            simpa [hp] using this
          subst hx; simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.support_cons, List.tail_cons]
          rw [ih]; simp [hp]

/-- Polynomial-size `NP` witness for `GeneralizedSteinerNetworkFeasible i`. -/
structure GSNCertificate (i : GeneralizedSteinerNetworkInstance) where
  -- Integer multiplicity bought on each edge index `k`.
  f : Fin i.2.1.length → Nat
  -- Simple vertex-support lists of length `≤ i.1` for each demand `d` and path slot `l`.
  walks : ∀ d : Fin i.2.2.1.length, Fin (i.2.2.1.get d).2.2 → List (Fin i.1)

/-- Polynomial-time decidable certificate verifier for `GeneralizedSteinerNetworkFeasible`. -/
def verifyGSNCertificate (i : GeneralizedSteinerNetworkInstance) (cert : GSNCertificate i) :
    Bool :=
  decide
    ((∀ k : Fin i.2.1.length, cert.f k ≤ (i.2.1.get k).2.2.2) ∧
     (∑ k : Fin i.2.1.length, (i.2.1.get k).2.2.1 * cert.f k ≤ i.2.2.2) ∧
     (∀ d : Fin i.2.2.1.length,
       (∀ l : Fin (i.2.2.1.get d).2.2,
         let vs := cert.walks d l
         vs.length ≤ i.1 ∧
         vs.Nodup ∧
         vs.head?.map Fin.val = some (i.2.2.1.get d).1 ∧
         vs.getLast?.map Fin.val = some (i.2.2.1.get d).2.1 ∧
         vs.IsChain (gsnGraph i).Adj) ∧
       (∀ k : Fin i.2.1.length,
         (Finset.univ.filter fun l : Fin (i.2.2.1.get d).2.2 =>
           s((i.2.1.get k).1, (i.2.1.get k).2.1) ∈
             ((cert.walks d l).zip (cert.walks d l).tail).map
               (fun p => s(p.1.1, p.2.1))).card ≤ cert.f k)))

/-- **`GeneralizedSteinerNetwork` `NP` Certificate Verification Theorem:**
For every well-formed `GeneralizedSteinerNetworkInstance`, feasibility is equivalent to the
existence of a polynomial-bounded `GSNCertificate` accepted by `verifyGSNCertificate`. -/
theorem gsnFeasible_iff_exists_certificate {i : GeneralizedSteinerNetworkInstance}
    (hwf : GeneralizedSteinerNetworkWellFormed i) :
    GeneralizedSteinerNetworkFeasible i ↔
      ∃ cert : GSNCertificate i, verifyGSNCertificate i cert = true := by
  constructor
  · rintro ⟨f, hcap, hcost, hdem⟩
    have hq_valid : ∀ d : Fin i.2.2.1.length,
        (i.2.2.1.get d).1 < i.1 ∧ (i.2.2.1.get d).2.1 < i.1 := fun d => by
      have hm := List.get_mem i.2.2.1 d
      exact ⟨(hwf.2.2.1 _ hm).1, (hwf.2.2.1 _ hm).2.1⟩
    have hex : ∀ d : Fin i.2.2.1.length,
        ∃ paths : Fin (i.2.2.1.get d).2.2 →
          (gsnGraph i).Path ⟨(i.2.2.1.get d).1, (hq_valid d).1⟩
            ⟨(i.2.2.1.get d).2.1, (hq_valid d).2⟩,
        ∀ k, (Finset.univ.filter fun l =>
          s((i.2.1.get k).1, (i.2.1.get k).2.1) ∈
            (paths l).1.edges.map (Sym2.map Fin.val)).card ≤ f k :=
      fun d => hdem (i.2.2.1.get d) (List.get_mem _ d) (hq_valid d).1 (hq_valid d).2
    choose pathsFn hpaths_le using hex
    refine ⟨⟨f, fun d l => (pathsFn d l).1.support⟩, ?_⟩
    simp only [verifyGSNCertificate, decide_eq_true_eq]
    refine ⟨hcap, hcost, fun d => ⟨fun l => ?_, fun k => ?_⟩⟩
    · set p := pathsFn d l
      have hnodup : p.1.support.Nodup := p.2.support_nodup
      have hlen : p.1.support.length ≤ i.1 := by
        simpa [Fintype.card_fin] using hnodup.length_le_card
      have hne : p.1.support ≠ [] := SimpleGraph.Walk.support_ne_nil p.1
      have hhead : p.1.support.head?.map Fin.val = some (i.2.2.1.get d).1 := by
        rw [List.head?_eq_some_head hne, Option.map_some, SimpleGraph.Walk.head_support]
      have hlast : p.1.support.getLast?.map Fin.val = some (i.2.2.1.get d).2.1 := by
        rw [List.getLast?_eq_some_getLast hne, Option.map_some, SimpleGraph.Walk.getLast_support]
      exact ⟨hlen, hnodup, hhead, hlast, walk_support_isChain p.1⟩
    · have heq_edges : ∀ l : Fin (i.2.2.1.get d).2.2,
          (((pathsFn d l).1.support.zip (pathsFn d l).1.support.tail).map
            fun p => s(p.1.1, p.2.1)) =
          (pathsFn d l).1.edges.map (Sym2.map Fin.val) := fun l => by
        rw [walk_edges_eq_zip_support (pathsFn d l).1, List.map_map]; rfl
      simpa only [heq_edges] using hpaths_le d k
  · rintro ⟨cert, hcert⟩
    simp only [verifyGSNCertificate, decide_eq_true_eq] at hcert
    rcases hcert with ⟨hcap, hcost, hdem⟩
    refine ⟨cert.f, hcap, hcost, fun q hq ha hb => ?_⟩
    obtain ⟨d, hd⟩ := List.mem_iff_get.mp hq
    subst hd
    have ⟨hwalks, hload⟩ := hdem d
    let buildPath : Fin (i.2.2.1.get d).2.2 →
        (gsnGraph i).Path ⟨(i.2.2.1.get d).1, ha⟩ ⟨(i.2.2.1.get d).2.1, hb⟩ := fun l =>
      let vs := cert.walks d l
      let hw := hwalks l
      have hne : vs ≠ [] := by
        intro hnil
        have hhead := hw.2.2.1
        change Option.map Fin.val vs.head? = some (i.2.2.1.get d).1 at hhead; simp [hnil] at hhead
      have hu : vs.head hne = ⟨(i.2.2.1.get d).1, ha⟩ := by
        have hhead := hw.2.2.1
        change Option.map Fin.val vs.head? = some (i.2.2.1.get d).1 at hhead
        rw [List.head?_eq_some_head hne, Option.map_some, Option.some.injEq] at hhead
        exact Fin.ext hhead
      have hv : vs.getLast hne = ⟨(i.2.2.1.get d).2.1, hb⟩ := by
        have hlast := hw.2.2.2.1
        change Option.map Fin.val vs.getLast? = some (i.2.2.1.get d).2.1 at hlast
        rw [List.getLast?_eq_some_getLast hne, Option.map_some, Option.some.injEq] at hlast
        exact Fin.ext hlast
      let w0 := (walkOfChain vs hne hw.2.2.2.2).copy hu hv
      have hsupp : w0.support = vs := by
        simp [w0, SimpleGraph.Walk.support_copy, support_walkOfChain]
      ⟨w0, SimpleGraph.Walk.IsPath.mk' (hsupp ▸ hw.2.1)⟩
    refine ⟨buildPath, fun k => ?_⟩
    have heq_edges : ∀ l : Fin (i.2.2.1.get d).2.2,
        (buildPath l).1.edges.map (Sym2.map Fin.val) =
          ((cert.walks d l).zip (cert.walks d l).tail).map (fun p => s(p.1.1, p.2.1)) := fun l => by
      have hsupp : (buildPath l).1.support = cert.walks d l := by
        simp [buildPath, SimpleGraph.Walk.support_copy, support_walkOfChain]
      rw [walk_edges_eq_zip_support (buildPath l).1, List.map_map, hsupp]; rfl
    simpa only [heq_edges] using hload k

/-- `reduce3SATTo3DM φ` always produces a strictly positive ground cardinality `0 < m`. -/
theorem reduce3SATTo3DM_m_pos (φ : GJ78StrongNP.Formula3SAT) :
    0 < (GJ78StrongNP.reduce3SATTo3DM φ).m := by
  cases hcl : φ.clauses with
  | nil => simp [GJ78StrongNP.reduce3SATTo3DM, hcl]
  | cons c cs =>
      have hn : 1 ≤ φ.numVars := Nat.lt_of_le_of_lt (Nat.zero_le _) c.l1.var.2
      simp only [GJ78StrongNP.reduce3SATTo3DM, hcl, List.length_cons]
      positivity

/-- The `4 * T` unit-cost, unit-capacity star-gadget edges `(u, v, 1, 1)` (`u < v`) for a `3DM`
instance `(m, M)`: for each triple index `t < T`, edge `4 * t + 0` connects root `0` to triple
vertex `1 + t`, and edges `4 * t + 1..3` connect `1 + t` to its three ground elements in
`[1 + T, 1 + T + 3 * m)`. -/
def gsnEdgeOfSlot (m : Nat) (M : List (Fin m × Fin m × Fin m)) (s : Fin (4 * M.length)) :
    Nat × Nat × Nat × Nat :=
  let T := M.length
  let t : Fin T := ⟨s.1 / 4, by omega⟩
  let tr := M.get t
  if s.1 % 4 = 0 then (0, 1 + t.1, 1, 1)
  else if s.1 % 4 = 1 then (1 + t.1, 1 + T + tr.1.1, 1, 1)
  else if s.1 % 4 = 2 then (1 + t.1, 1 + T + m + tr.2.1.1, 1, 1)
  else (1 + t.1, 1 + T + 2 * m + tr.2.2.1, 1, 1)

/-- Every `gsnEdgeOfSlot` edge has `u < v < 1 + T + 3 * m` and unit cost and capacity `(1, 1)`. -/
theorem gsnEdgeOfSlot_props {m : Nat} {M : List (Fin m × Fin m × Fin m)}
    (s : Fin (4 * M.length)) :
    (gsnEdgeOfSlot m M s).1 < (gsnEdgeOfSlot m M s).2.1 ∧
    (gsnEdgeOfSlot m M s).2.1 < 1 + M.length + 3 * m ∧
    (gsnEdgeOfSlot m M s).2.2.1 = 1 ∧
    (gsnEdgeOfSlot m M s).2.2.2 = 1 := by
  have ht : s.1 / 4 < M.length := by omega
  let t : Fin M.length := ⟨s.1 / 4, ht⟩
  have h1 := (M.get t).1.2
  have h2 := (M.get t).2.1.2
  have h3 := (M.get t).2.2.2
  unfold gsnEdgeOfSlot; dsimp only
  split_ifs <;> dsimp <;> exact ⟨by omega, by omega, rfl, rfl⟩

/-- Distinct edge slots `s₁ ≠ s₂` yield distinct endpoint pairs `(u, v)`. -/
theorem gsnEdgeOfSlot_pair_injective (m : Nat) (M : List (Fin m × Fin m × Fin m)) :
    Function.Injective fun s : Fin (4 * M.length) =>
      ((gsnEdgeOfSlot m M s).1, (gsnEdgeOfSlot m M s).2.1) := by
  intro s₁ s₂ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  let t₁ : Fin M.length := ⟨s₁.1 / 4, by omega⟩
  let t₂ : Fin M.length := ⟨s₂.1 / 4, by omega⟩
  have htr1_1 := (M.get t₁).1.2; have htr1_2 := (M.get t₁).2.1.2; have htr1_3 := (M.get t₁).2.2.2
  have htr2_1 := (M.get t₂).1.2; have htr2_2 := (M.get t₂).2.1.2; have htr2_3 := (M.get t₂).2.2.2
  unfold gsnEdgeOfSlot at h1 h2; dsimp only at h1 h2
  split_ifs at h1 h2 <;> dsimp at h1 h2 <;> exact Fin.ext (by dsimp [t₁, t₂] at *; omega)

/-- **Polynomial-Time Reduction `3-SAT ≤_p GeneralizedSteinerNetwork` (`reduce3SATToGSN`):**
Maps `φ` via `reduce3SATTo3DM φ = (m, M)` (`T = M.length`) to the `GeneralizedSteinerNetwork`
instance on `1 + T + 3 * m` vertices with `4 * T` unit-cost/unit-capacity edges, `3 * m` unit
connectivity demands `(0, 1 + T + g, 1)`, and total budget `B = 4 * m`. -/
def reduce3SATToGSN (φ : GJ78StrongNP.Formula3SAT) : GeneralizedSteinerNetworkInstance :=
  let inst := GJ78StrongNP.reduce3SATTo3DM φ
  let m := inst.m
  let M := inst.triples
  let T := M.length
  (1 + T + 3 * m,
   List.ofFn (gsnEdgeOfSlot m M),
   List.ofFn (fun g : Fin (3 * m) => (0, 1 + T + g.1, 1)),
   4 * m)

/-- `reduce3SATToGSN φ` is always well-formed and polynomial-sized (`≤ 32 · |φ|⁴`). -/
theorem reduce3SATToGSN_wellFormed_and_poly (φ : GJ78StrongNP.Formula3SAT) :
    GeneralizedSteinerNetworkWellFormed (reduce3SATToGSN φ) ∧
    (reduce3SATToGSN φ).1 ≤ 15 * φ.size ^ 4 ∧
    (reduce3SATToGSN φ).2.1.length ≤ 32 * φ.size ^ 4 ∧
    (reduce3SATToGSN φ).2.2.1.length ≤ 6 * φ.size ^ 2 ∧
    (reduce3SATToGSN φ).2.2.2 ≤ 8 * φ.size ^ 2 := by
  let inst := GJ78StrongNP.reduce3SATTo3DM φ
  let m := inst.m
  let M := inst.triples
  let T := M.length
  have hm_pos : 0 < m := reduce3SATTo3DM_m_pos φ
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · change ((List.ofFn (gsnEdgeOfSlot m M)).map fun e => (e.1, e.2.1)).Nodup
    rw [List.map_ofFn, List.nodup_ofFn]; exact gsnEdgeOfSlot_pair_injective m M
  · intro e he
    change e ∈ List.ofFn (gsnEdgeOfSlot m M) at he; rw [List.mem_ofFn] at he
    rcases he with ⟨s, rfl⟩
    have hp := gsnEdgeOfSlot_props s
    dsimp [m] at *
    change (gsnEdgeOfSlot inst.m M s).1 < 1 + T + 3 * inst.m ∧
      (gsnEdgeOfSlot inst.m M s).2.1 < 1 + T + 3 * inst.m ∧
      (gsnEdgeOfSlot inst.m M s).1 ≠ (gsnEdgeOfSlot inst.m M s).2.1 ∧
      ((gsnEdgeOfSlot inst.m M s).2.1, (gsnEdgeOfSlot inst.m M s).1) ∉
        (List.ofFn (gsnEdgeOfSlot inst.m M)).map fun e => (e.1, e.2.1)
    refine ⟨by omega, hp.2.1, by omega, ?_⟩
    intro hrev; rw [List.map_ofFn, List.mem_ofFn] at hrev
    rcases hrev with ⟨s', hs'⟩
    have hp' := (gsnEdgeOfSlot_props s').1
    dsimp [Function.comp] at hs'
    have h1 := congrArg Prod.fst hs'
    have h2 := congrArg Prod.snd hs'
    omega
  · change ((List.ofFn fun g : Fin (3 * m) => (0, 1 + T + g.1, 1)).map fun q => (q.1, q.2.1)).Nodup
    rw [List.map_ofFn, List.nodup_ofFn]; intro g₁ g₂ h
    dsimp [Function.comp] at h
    have h2 := congrArg Prod.snd h
    exact Fin.ext (by omega)
  · intro q hq
    change q ∈ List.ofFn (fun g : Fin (3 * m) => (0, 1 + T + g.1, 1)) at hq
    rw [List.mem_ofFn] at hq
    rcases hq with ⟨g, rfl⟩
    have hg := g.2
    change 0 < 1 + T + 3 * m ∧ 1 + T + g.1 < 1 + T + 3 * m ∧ 0 ≠ 1 + T + g.1
    exact ⟨by omega, by omega, by omega⟩
  · change 0 < 4 * m
    omega
  · obtain ⟨hm_le, hT_le⟩ := GJ78StrongNP.reduce3SATTo3DM_size_le φ
    have hs1 : 1 ≤ φ.size := by simp [GJ78StrongNP.Formula3SAT.size]
    have hs24 : φ.size ^ 2 ≤ φ.size ^ 4 := Nat.pow_le_pow_right hs1 (by decide)
    have hs04 : 1 ≤ φ.size ^ 4 := Nat.one_le_pow 4 _ hs1
    simp only [reduce3SATToGSN, List.length_ofFn]
    exact ⟨by nlinarith, by omega, by omega, by omega⟩

/-- **Exact Correctness of `3-SAT ≤_p GeneralizedSteinerNetwork` (`satisfiable3SAT_iff_gsnFeasible`):**
A `3-CNF` formula `φ` is satisfiable if and only if `reduce3SATToGSN φ` is feasible, discharging
the polynomial-time `NP`-hardness reduction core of `GeneralizedSteinerNetworkWanted`. -/
theorem satisfiable3SAT_iff_gsnFeasible (φ : GJ78StrongNP.Formula3SAT) :
    GJ78StrongNP.Satisfiable3SAT φ ↔ GeneralizedSteinerNetworkFeasible (reduce3SATToGSN φ) := by
  rw [GJ78StrongNP.reduce3SATTo3DM_iff φ]
  let inst := GJ78StrongNP.reduce3SATTo3DM φ
  let m := inst.m
  let M := inst.triples
  let T := M.length
  let i := reduce3SATToGSN φ
  have hm_pos : 0 < m := reduce3SATTo3DM_m_pos φ
  have hEdgesLen : i.2.1.length = 4 * T := by simp [i, reduce3SATToGSN, inst, M, T]
  have hget_edge : ∀ k : Fin i.2.1.length,
      i.2.1.get k = gsnEdgeOfSlot m M (k.cast hEdgesLen) := fun k => by
    change (List.ofFn (gsnEdgeOfSlot m M)).get k = gsnEdgeOfSlot m M (k.cast hEdgesLen); exact List.get_ofFn _ _
  constructor
  · -- Completeness: `3DM` matching `(fx, fy)` buys `4 * m` edges (`4` per matched triple).
    rintro ⟨fx, fy, hfx, hfy, hmem⟩
    have hex_t : ∀ w : Fin m, ∃ t : Fin T, M.get t = (w, fx w, fy w) :=
      fun w => List.mem_iff_get.mp (hmem w)
    choose tOf htOf using hex_t
    have htOf_inj : Function.Injective tOf := fun w₁ w₂ h => by
      have h1 := congrArg Prod.fst (htOf w₁)
      have h2 := congrArg Prod.fst (htOf w₂)
      rw [h] at h1; exact h1.symm.trans h2
    let Q : Finset (Fin T) := Finset.univ.image tOf
    have hQcard : Q.card = m := by
      rw [Finset.card_image_of_injective _ htOf_inj, Finset.card_univ, Fintype.card_fin]
    let fSlot : Fin (4 * T) → Nat := fun s =>
      if (⟨s.1 / 4, by omega⟩ : Fin T) ∈ Q then 1 else 0
    let f : Fin i.2.1.length → Nat := fun k => fSlot (k.cast hEdgesLen)
    refine ⟨f, ?_, ?_, ?_⟩
    · intro k
      have hp := (gsnEdgeOfSlot_props (k.cast hEdgesLen)).2.2.2
      rw [hget_edge k, hp]; dsimp [f, fSlot]; split_ifs <;> omega
    · change (∑ k : Fin i.2.1.length, (i.2.1.get k).2.2.1 * f k) ≤ 4 * m
      have hcost_eq : ∀ k : Fin i.2.1.length, (i.2.1.get k).2.2.1 * f k =
          fSlot (k.cast hEdgesLen) := fun k => by
        have hp := (gsnEdgeOfSlot_props (k.cast hEdgesLen)).2.2.1
        rw [hget_edge k, hp, one_mul]
      simp only [hcost_eq]
      have hsum_cast : (∑ k : Fin i.2.1.length, fSlot (k.cast hEdgesLen)) =
          ∑ s : Fin (4 * T), fSlot s :=
        Equiv.sum_comp (finCongr hEdgesLen) fSlot
      rw [hsum_cast]
      let eqv : Fin T × Fin 4 ≃ Fin (4 * T) :=
        { toFun := fun tr => ⟨4 * tr.1.1 + tr.2.1, by have := tr.1.2; have := tr.2.2; omega⟩
          invFun := fun s => (⟨s.1 / 4, by omega⟩, ⟨s.1 % 4, Nat.mod_lt _ (by decide)⟩)
          left_inv := fun ⟨t, r⟩ => by
            have := t.2; have := r.2
            exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
          right_inv := fun s => Fin.ext (by dsimp; omega) }
      rw [← Equiv.sum_comp eqv fSlot, Fintype.sum_prod_type]
      have hrow : ∀ t : Fin T, (∑ r : Fin 4, fSlot (eqv (t, r))) = if t ∈ Q then 4 else 0 := by
        intro t
        have hdiv : ∀ r : Fin 4, (⟨(eqv (t, r)).1 / 4, by omega⟩ : Fin T) = t := fun r => by
          have := r.2; exact Fin.ext (by dsimp [eqv]; omega)
        simp only [fSlot, hdiv]
        split_ifs <;> norm_num
      simp only [hrow, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul, hQcard]
      change m * 4 ≤ 4 * m; omega
    · intro q hq ha hb
      change q ∈ List.ofFn (fun g : Fin (3 * m) => (0, 1 + T + g.1, 1)) at hq
      rw [List.mem_ofFn] at hq
      rcases hq with ⟨g, rfl⟩
      -- Identify the matched triple `t` covering ground element `g` via slot `r ∈ {1, 2, 3}`.
      have hex_cov : ∃ (w : Fin m) (r : Fin 4),
          r.1 ≠ 0 ∧ (gsnEdgeOfSlot m M ⟨4 * (tOf w).1 + r.1, by
            have := (tOf w).2; have := r.2; omega⟩).2.1 = 1 + T + g.1 := by
        by_cases hg1 : g.1 < m
        · refine ⟨⟨g.1, hg1⟩, ⟨1, by decide⟩, by decide, ?_⟩
          have ht := htOf ⟨g.1, hg1⟩
          rw [List.get_eq_getElem] at ht
          have hdiv : (⟨(4 * (tOf ⟨g.1, hg1⟩).1 + 1) / 4, by omega⟩ : Fin T) = tOf ⟨g.1, hg1⟩ :=
            Fin.ext (by dsimp; omega)
          have hmod : (4 * (tOf ⟨g.1, hg1⟩).1 + 1) % 4 = 1 := by omega
          simp [gsnEdgeOfSlot, hmod, hdiv, ht, T]
        · by_cases hg2 : g.1 < 2 * m
          · obtain ⟨w, hw⟩ := hfx.2 ⟨g.1 - m, by dsimp [m, inst] at *; omega⟩
            refine ⟨w, ⟨2, by decide⟩, by decide, ?_⟩
            have ht := htOf w
            rw [List.get_eq_getElem] at ht
            have hdiv : (⟨(4 * (tOf w).1 + 2) / 4, by omega⟩ : Fin T) = tOf w :=
              Fin.ext (by dsimp; omega)
            have hmod : (4 * (tOf w).1 + 2) % 4 = 2 := by omega
            simp [gsnEdgeOfSlot, hmod, hdiv, ht, hw, T]; omega
          · have hg3 := g.2
            obtain ⟨w, hw⟩ := hfy.2 ⟨g.1 - 2 * m, by dsimp [m, inst] at *; omega⟩
            refine ⟨w, ⟨3, by decide⟩, by decide, ?_⟩
            have ht := htOf w
            rw [List.get_eq_getElem] at ht
            have hdiv : (⟨(4 * (tOf w).1 + 3) / 4, by omega⟩ : Fin T) = tOf w :=
              Fin.ext (by dsimp; omega)
            have hmod : (4 * (tOf w).1 + 3) % 4 = 3 := by omega
            simp [gsnEdgeOfSlot, hmod, hdiv, ht, hw, T]; omega
      obtain ⟨w, r, hr_ne0, hcov⟩ := hex_cov
      let t := tOf w
      have ht_lt : t.1 < T := t.2
      let v0 : Fin i.1 := ⟨0, ha⟩
      let vt : Fin i.1 := ⟨1 + t.1, by change 1 + t.1 < 1 + T + 3 * m; omega⟩
      let vg : Fin i.1 := ⟨1 + T + g.1, hb⟩
      have hadj0 : (gsnGraph i).Adj v0 vt := by
        rw [gsnGraph, edgeGraph_adj]
        refine ⟨by intro h; have := congrArg Fin.val h; dsimp [v0, vt] at this; omega, Or.inl ?_⟩
        change (0, 1 + t.1) ∈ (List.ofFn (gsnEdgeOfSlot m M)).map fun e => (e.1, e.2.1)
        rw [List.map_ofFn, List.mem_ofFn]
        refine ⟨⟨4 * t.1, by omega⟩, ?_⟩
        have hmod : (4 * t.1) % 4 = 0 := by omega
        simp [Function.comp, gsnEdgeOfSlot, hmod]
      have hadj1 : (gsnGraph i).Adj vt vg := by
        rw [gsnGraph, edgeGraph_adj]
        refine ⟨by intro h; have := congrArg Fin.val h; dsimp [vt, vg] at this; omega, Or.inl ?_⟩
        change (1 + t.1, 1 + T + g.1) ∈ (List.ofFn (gsnEdgeOfSlot m M)).map fun e => (e.1, e.2.1)
        rw [List.map_ofFn, List.mem_ofFn]
        let s1 : Fin (4 * T) := ⟨4 * t.1 + r.1, by have := r.2; omega⟩
        refine ⟨s1, ?_⟩
        have h1 : (gsnEdgeOfSlot m M s1).1 = 1 + t.1 := by
          have hr_lt := r.2
          unfold gsnEdgeOfSlot; dsimp only [s1]
          split_ifs <;> dsimp <;> omega
        dsimp [Function.comp, vt, vg]; exact Prod.ext h1 hcov
      let wPath : (gsnGraph i).Walk v0 vg :=
        SimpleGraph.Walk.cons hadj0 (SimpleGraph.Walk.cons hadj1 SimpleGraph.Walk.nil)
      have hwNodup : wPath.support.Nodup := by
        simp only [wPath, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
          List.nodup_nil, and_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
          (intro h; have hv := congrArg Fin.val h; dsimp [v0, vt, vg] at hv; omega)
      refine ⟨fun _ : Fin 1 => ⟨wPath, SimpleGraph.Walk.IsPath.mk' hwNodup⟩, fun k => ?_⟩
      let sk : Fin (4 * T) := k.cast hEdgesLen
      have hget : i.2.1.get k = gsnEdgeOfSlot m M sk := hget_edge k
      by_cases hmemQ : (⟨sk.1 / 4, by omega⟩ : Fin T) ∈ Q
      · have hfk : f k = 1 := by
          change (if (⟨sk.1 / 4, by omega⟩ : Fin T) ∈ Q then 1 else 0) = 1
          simp only [hmemQ, ↓reduceIte]
        rw [hfk]; exact (Finset.card_le_univ _).trans (by simp)
      · have hfk : f k = 0 := by
          change (if (⟨sk.1 / 4, by omega⟩ : Fin T) ∈ Q then 1 else 0) = 0
          simp only [hmemQ, ↓reduceIte]
        rw [hfk, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro l _
        rw [hget]
        simp only [wPath, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.map_cons,
          List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
        change s((gsnEdgeOfSlot m M sk).1, (gsnEdgeOfSlot m M sk).2.1) ≠ s(v0.1, vt.1) ∧
          s((gsnEdgeOfSlot m M sk).1, (gsnEdgeOfSlot m M sk).2.1) ≠ s(vt.1, vg.1)
        have ht_in_Q : t ∈ Q := Finset.mem_image_of_mem tOf (Finset.mem_univ w)
        have htk_ne : (⟨sk.1 / 4, by omega⟩ : Fin T) ≠ t := fun heq => hmemQ (heq ▸ ht_in_Q)
        have htk_val_ne : sk.1 / 4 ≠ t.1 := fun hv => htk_ne (Fin.ext hv)
        have hsk_has_tk : (gsnEdgeOfSlot m M sk).1 = 1 + sk.1 / 4 ∨
            (gsnEdgeOfSlot m M sk).2.1 = 1 + sk.1 / 4 := by
          unfold gsnEdgeOfSlot; dsimp only; split_ifs <;> simp
        refine ⟨?_, ?_⟩ <;> intro heq <;> rw [Sym2.eq_iff] at heq
        · dsimp [v0, vt] at heq
          rcases hsk_has_tk with hA | hB <;> rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · dsimp [vt, vg] at heq
          rcases hsk_has_tk with hA | hB <;> rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · -- Soundness: shortest-walk parent-edge injection bounds reachable triples `Q.card ≤ m`,
    -- while demand coverage makes all three coordinate projections `Q → Fin m` surjective!
    classical
    rintro ⟨f, _hcap, hcost, hdem⟩
    let ofSlot (s : Fin (4 * T)) : Fin i.2.1.length := s.cast hEdgesLen.symm
    let EB : Finset (Fin (4 * T)) := Finset.univ.filter fun s => 1 ≤ f (ofSlot s)
    have hEB_card : EB.card ≤ 4 * m := by
      have h1 : EB.card ≤ ∑ s : Fin (4 * T), f (ofSlot s) := by
        calc EB.card = ∑ _s ∈ EB, 1 := by simp
          _ ≤ ∑ s ∈ EB, f (ofSlot s) := Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2
          _ ≤ ∑ s : Fin (4 * T), f (ofSlot s) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have h2 : (∑ s : Fin (4 * T), f (ofSlot s)) =
          ∑ k : Fin i.2.1.length, (i.2.1.get k).2.2.1 * f k := by
        have hunit : ∀ k : Fin i.2.1.length, (i.2.1.get k).2.2.1 * f k = f k := fun k => by
          have hp := (gsnEdgeOfSlot_props (k.cast hEdgesLen)).2.2.1
          rw [hget_edge k, hp, one_mul]
        simp only [hunit]; exact Equiv.sum_comp (finCongr hEdgesLen.symm) f
      exact h1.trans (h2 ▸ hcost)
    let H : SimpleGraph (Fin i.1) :=
      SimpleGraph.fromRel fun u v =>
        ∃ s ∈ EB, (gsnEdgeOfSlot m M s).1 = u.1 ∧ (gsnEdgeOfSlot m M s).2.1 = v.1
    have hH_adj : ∀ u v : Fin i.1, H.Adj u v ↔
        ∃ s ∈ EB, s((gsnEdgeOfSlot m M s).1, (gsnEdgeOfSlot m M s).2.1) = s(u.1, v.1) := by
      intro u v; simp only [H, SimpleGraph.fromRel_adj, Sym2.eq_iff]
      constructor
      · rintro ⟨_, (⟨s, hs, h1, h2⟩ | ⟨s, hs, h1, h2⟩)⟩
        · exact ⟨s, hs, Or.inl ⟨h1, h2⟩⟩
        · exact ⟨s, hs, Or.inr ⟨h1, h2⟩⟩
      · rintro ⟨s, hs, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
        · have hlt := (gsnEdgeOfSlot_props s).1
          exact ⟨fun heq => by subst heq; dsimp [m] at *; omega, Or.inl ⟨s, hs, h1, h2⟩⟩
        · have hlt := (gsnEdgeOfSlot_props s).1
          exact ⟨fun heq => by subst heq; dsimp [m] at *; omega, Or.inr ⟨s, hs, h1, h2⟩⟩
    let root : Fin i.1 := ⟨0, by change 0 < 1 + T + 3 * m; omega⟩
    -- Every ground vertex `vg g` is reachable from `root` in `H`.
    have hvg_reach : ∀ g : Fin (3 * m),
        H.Reachable root ⟨1 + T + g.1, by change 1 + T + g.1 < 1 + T + 3 * m; omega⟩ := by
      intro g
      have hq_mem : (0, 1 + T + g.1, 1) ∈ i.2.2.1 := by
        change (0, 1 + T + g.1, 1) ∈ List.ofFn (fun g' : Fin (3 * m) => (0, 1 + T + g'.1, 1))
        exact List.mem_ofFn.mpr ⟨g, rfl⟩
      have ha : 0 < i.1 := root.2
      have hb : 1 + T + g.1 < i.1 := by change 1 + T + g.1 < 1 + T + 3 * m; omega
      obtain ⟨paths, hload⟩ := hdem (0, 1 + T + g.1, 1) hq_mem ha hb
      let w0 := (paths ⟨0, Nat.zero_lt_one⟩).1
      have htrans : ∀ e ∈ w0.edges, e ∈ H.edgeSet := by
        intro e he
        rcases e with ⟨u, v⟩
        have hadjG : (gsnGraph i).Adj u v := w0.adj_of_mem_edges he
        rw [gsnGraph, edgeGraph_adj] at hadjG
        have hex_s : ∃ s : Fin (4 * T),
            s((gsnEdgeOfSlot m M s).1, (gsnEdgeOfSlot m M s).2.1) = s(u.1, v.1) := by
          rcases hadjG.2 with h1 | h2
          · change (u.1, v.1) ∈ (List.ofFn (gsnEdgeOfSlot m M)).map (fun x => (x.1, x.2.1)) at h1
            rw [List.map_ofFn, List.mem_ofFn] at h1
            rcases h1 with ⟨s, hs⟩
            dsimp [Function.comp] at hs
            rcases Prod.mk.inj hs with ⟨ha1, ha2⟩
            exact ⟨s, by rw [ha1, ha2]⟩
          · change (v.1, u.1) ∈ (List.ofFn (gsnEdgeOfSlot m M)).map (fun x => (x.1, x.2.1)) at h2
            rw [List.map_ofFn, List.mem_ofFn] at h2
            rcases h2 with ⟨s, hs⟩
            dsimp [Function.comp] at hs
            rcases Prod.mk.inj hs with ⟨ha1, ha2⟩
            exact ⟨s, by rw [ha1, ha2, Sym2.eq_swap]⟩
        obtain ⟨s, hs_eq⟩ := hex_s
        have h1_le : 1 ≤ f (ofSlot s) := by
          have hle := hload (ofSlot s)
          have hget : i.2.1.get (ofSlot s) = gsnEdgeOfSlot m M s := by
            have hcast : (ofSlot s).cast hEdgesLen = s := Fin.ext rfl
            rw [hget_edge (ofSlot s), hcast]
          rw [hget, hs_eq] at hle
          have h0_mem : (⟨0, Nat.zero_lt_one⟩ : Fin 1) ∈ Finset.univ.filter (fun l : Fin 1 =>
              s(u.1, v.1) ∈ (paths l).1.edges.map (Sym2.map Fin.val)) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact List.mem_map.mpr ⟨s(u, v), he, rfl⟩
          exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨_, h0_mem⟩) |>.trans hle
        have hs_EB : s ∈ EB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1_le⟩
        change H.Adj u v; exact (hH_adj u v).mpr ⟨s, hs_EB, hs_eq⟩
      exact ⟨w0.transfer H htrans⟩
    -- Shortest-walk distance and parent-edge witness for every reachable non-root vertex.
    let hexDist (v : Fin i.1) (hr : H.Reachable root v) :
        ∃ l : Nat, ∃ w : H.Walk root v, w.length = l := by
      obtain ⟨w⟩ := hr; exact ⟨w.length, w, rfl⟩
    let distR (v : Fin i.1) (hr : H.Reachable root v) : Nat :=
      @Nat.find _ (Classical.decPred _) (hexDist v hr)
    have hParent : ∀ (v : Fin i.1) (hr : H.Reachable root v), v ≠ root →
        ∃ (u : Fin i.1) (hu : H.Reachable root u) (s : Fin (4 * T)),
          distR u hu < distR v hr ∧ s ∈ EB ∧
          s((gsnEdgeOfSlot m M s).1, (gsnEdgeOfSlot m M s).2.1) = s(u.1, v.1) := by
      intro v hr hne
      obtain ⟨w, hw⟩ := @Nat.find_spec _ (Classical.decPred _) (hexDist v hr)
      cases hrev : w.reverse with
      | nil =>
          exfalso
          have := SimpleGraph.Walk.Nil.eq (hrev ▸ SimpleGraph.Walk.Nil.nil)
          exact hne this
      | cons hadj q =>
          have hu : H.Reachable root _ := ⟨q.reverse⟩
          have hq_len : q.reverse.length + 1 = distR v hr := by
            have hl := congrArg SimpleGraph.Walk.length hrev
            rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at hl
            rw [SimpleGraph.Walk.length_reverse]
            change q.length + 1 = @Nat.find _ (Classical.decPred _) (hexDist v hr); omega
          have hlt : distR _ hu < distR v hr := by
            have hle : distR _ hu ≤ q.reverse.length :=
              @Nat.find_min' _ (Classical.decPred _) (hexDist _ hu) _ ⟨q.reverse, rfl⟩
            omega
          obtain ⟨s, hsEB, hsEq⟩ := (hH_adj _ v).mp hadj.symm
          exact ⟨_, hu, s, hlt, hsEB, hsEq⟩
    let embTr : Fin T ↪ Fin i.1 :=
      ⟨fun t => ⟨1 + t.1, by have := t.2; change 1 + t.1 < 1 + T + 3 * m; omega⟩,
       fun t₁ t₂ h => Fin.ext (by
         have hv : 1 + t₁.1 = 1 + t₂.1 := congrArg Fin.val h; omega)⟩
    let embGr : Fin (3 * m) ↪ Fin i.1 :=
      ⟨fun g => ⟨1 + T + g.1, by have := g.2; change 1 + T + g.1 < 1 + T + 3 * m; omega⟩,
       fun g₁ g₂ h => Fin.ext (by
         have hv : 1 + T + g₁.1 = 1 + T + g₂.1 := congrArg Fin.val h; omega)⟩
    let Q : Finset (Fin T) :=
      Finset.univ.filter fun t : Fin T => H.Reachable root (embTr t)
    -- Bound `Q.card + 3 * m ≤ EB.card` via injective parent-edge assignment!
    let VNR : Finset (Fin i.1) := Q.map embTr ∪ Finset.univ.map embGr
    have hVNR_disj : Disjoint (Q.map embTr) (Finset.univ.map embGr) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      rcases Finset.mem_map.mp hv1 with ⟨t, _, rfl⟩
      rcases Finset.mem_map.mp hv2 with ⟨g, _, hEq⟩
      have hv : 1 + T + g.1 = 1 + t.1 := congrArg Fin.val hEq
      have := t.2; omega
    have hVNR_card : VNR.card = Q.card + 3 * m := by
      dsimp [VNR]
      rw [Finset.card_union_of_disjoint hVNR_disj, Finset.card_map, Finset.card_map,
        Finset.card_univ, Fintype.card_fin]
    have hVNR_prop : ∀ v ∈ VNR, H.Reachable root v ∧ v ≠ root := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · rcases Finset.mem_map.mp hv1 with ⟨t, ht, rfl⟩
        refine ⟨(Finset.mem_filter.mp ht).2, fun h => ?_⟩
        have hv0 : 1 + t.1 = 0 := congrArg Fin.val h; omega
      · rcases Finset.mem_map.mp hv2 with ⟨g, _, rfl⟩
        refine ⟨hvg_reach g, fun h => ?_⟩
        have hv0 : 1 + T + g.1 = 0 := congrArg Fin.val h; omega
    have hex_par : ∀ v : {v // v ∈ VNR},
        ∃ (u : Fin i.1) (hu : H.Reachable root u) (s : Fin (4 * T)),
          distR u hu < distR v.1 (hVNR_prop v.1 v.2).1 ∧ s ∈ EB ∧
          s((gsnEdgeOfSlot m M s).1, (gsnEdgeOfSlot m M s).2.1) = s(u.1, v.1.1) :=
      fun v => hParent v.1 (hVNR_prop v.1 v.2).1 (hVNR_prop v.1 v.2).2
    choose uPar huPar sPar hdistPar hsParEB hsParEq using hex_par
    have hsPar_inj : Function.Injective sPar := by
      intro v₁ v₂ hs
      have hsym : s((uPar v₁).1, v₁.1.1) = s((uPar v₂).1, v₂.1.1) := by
        rw [← hsParEq v₁, hs, hsParEq v₂]
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, hv⟩ | ⟨hu1, hv1⟩
      · exact Subtype.ext (Fin.ext hv)
      · exfalso
        have heq1 : uPar v₁ = v₂.1 := Fin.ext hu1
        have heq2 : uPar v₂ = v₁.1 := Fin.ext hv1.symm
        have hd1 : distR v₂.1 (hVNR_prop v₂.1 v₂.2).1 < distR v₁.1 (hVNR_prop v₁.1 v₁.2).1 := by
          simpa [heq1] using hdistPar v₁
        have hd2 : distR v₁.1 (hVNR_prop v₁.1 v₁.2).1 < distR v₂.1 (hVNR_prop v₂.1 v₂.2).1 := by
          simpa [heq2] using hdistPar v₂
        omega
    have hQ_le_m : Q.card ≤ m := by
      have hsub : Finset.univ.image sPar ⊆ EB := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨v, _, rfl⟩
        exact hsParEB v
      have hle := (Finset.card_le_card hsub).trans hEB_card
      rw [Finset.card_image_of_injective _ hsPar_inj, Finset.card_univ, Fintype.card_coe,
        hVNR_card] at hle
      omega
    -- Every ground coordinate in `Fin m` is covered by some reachable triple `t ∈ Q`!
    have hcov_ground : ∀ g : Fin (3 * m),
        ∃ t : Fin T, t ∈ Q ∧
          (g.1 < m → (M.get t).1.1 = g.1) ∧
          (m ≤ g.1 ∧ g.1 < 2 * m → (M.get t).2.1.1 = g.1 - m) ∧
          (2 * m ≤ g.1 → (M.get t).2.2.1 = g.1 - 2 * m) := by
      intro g
      let vg : Fin i.1 := embGr g
      have hne : vg ≠ root := fun h => by
        have hv0 : 1 + T + g.1 = 0 := congrArg Fin.val h; omega
      obtain ⟨u, hu, s, _, _, hsEq⟩ := hParent vg (hvg_reach g) hne
      rw [Sym2.eq_iff] at hsEq
      have h1_le_T : (gsnEdgeOfSlot m M s).1 ≤ T := by
        have : s.1 / 4 < T := by omega
        unfold gsnEdgeOfSlot; dsimp only; split_ifs <;> (dsimp; omega)
      have hend : (gsnEdgeOfSlot m M s).1 = u.1 ∧ (gsnEdgeOfSlot m M s).2.1 = 1 + T + g.1 := by
        rcases hsEq with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩
        · exact ⟨ha1, ha2⟩
        · change (gsnEdgeOfSlot m M s).1 = 1 + T + g.1 at hb1; omega
      let t : Fin T := ⟨s.1 / 4, by omega⟩
      have ht_lt := t.2
      have htr1 := (M.get t).1.2; have htr2 := (M.get t).2.1.2; have htr3 := (M.get t).2.2.2
      have hs_mod_ne0 : s.1 % 4 ≠ 0 := by
        intro h0
        have : (gsnEdgeOfSlot m M s).2.1 = 1 + t.1 := by simp [gsnEdgeOfSlot, h0, t]
        omega
      have hu_eq : u = embTr t := by
        apply Fin.ext
        have : (gsnEdgeOfSlot m M s).1 = 1 + t.1 := by
          unfold gsnEdgeOfSlot; dsimp only [t]; split_ifs
          · omega
          · rfl
          · rfl
          · rfl
        change u.1 = 1 + t.1; omega
      have htQ : t ∈ Q := by
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]; exact hu_eq ▸ hu
      have hg3 := g.2
      have h2 := hend.2
      unfold gsnEdgeOfSlot at h2; dsimp only at h2
      refine ⟨t, htQ, ?_⟩
      by_cases hr0 : s.1 % 4 = 0
      · exact False.elim (hs_mod_ne0 hr0)
      · by_cases hr1 : s.1 % 4 = 1
        · simp only [hr1, ↓reduceIte] at h2
          change 1 + T + (M.get t).1.1 = 1 + T + g.1 at h2
          exact ⟨fun _ => by omega, fun h => by omega, fun h => by omega⟩
        · by_cases hr2 : s.1 % 4 = 2
          · simp only [hr2, ↓reduceIte] at h2
            change 1 + T + m + (M.get t).2.1.1 = 1 + T + g.1 at h2
            exact ⟨fun h => by omega, fun _ => by omega, fun h => by omega⟩
          · simp only [hr0, hr1, hr2, ↓reduceIte] at h2
            change 1 + T + 2 * m + (M.get t).2.2.1 = 1 + T + g.1 at h2
            exact ⟨fun h => by omega, fun h => by omega, fun _ => by omega⟩
    let proj1 : Q → Fin m := fun q => (M.get q.1).1
    let proj2 : Q → Fin m := fun q => (M.get q.1).2.1
    let proj3 : Q → Fin m := fun q => (M.get q.1).2.2
    have hsurj₁ : Function.Surjective proj1 := fun w => by
      obtain ⟨t, htQ, h1, _, _⟩ := hcov_ground ⟨w.1, by have := w.2; dsimp [m] at *; omega⟩
      exact ⟨⟨t, htQ⟩, Fin.ext (h1 w.2)⟩
    have hsurj₂ : Function.Surjective proj2 := fun x => by
      have hx_lt : x.1 < inst.m := x.2
      obtain ⟨t, htQ, _, h2, _⟩ := hcov_ground ⟨m + x.1, by dsimp [m]; omega⟩
      have hx2 := h2 ⟨by dsimp [m]; omega, by dsimp [m]; omega⟩
      dsimp at hx2; exact ⟨⟨t, htQ⟩, Fin.ext (by dsimp [proj2]; omega)⟩
    have hsurj₃ : Function.Surjective proj3 := fun y => by
      have hy_lt : y.1 < inst.m := y.2
      obtain ⟨t, htQ, _, _, h3⟩ := hcov_ground ⟨2 * m + y.1, by dsimp [m]; omega⟩
      have hy3 := h3 (by dsimp [m]; omega)
      dsimp at hy3; exact ⟨⟨t, htQ⟩, Fin.ext (by dsimp [proj3]; omega)⟩
    have hm_le_Q : m ≤ Q.card := by
      simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_surjective proj1 hsurj₁
    have hQ_eq : Fintype.card Q = Fintype.card (Fin m) := by
      rw [Fintype.card_coe, Fintype.card_fin]; omega
    have hbij₁ : Function.Bijective proj1 :=
      (Fintype.bijective_iff_surjective_and_card proj1).mpr ⟨hsurj₁, hQ_eq⟩
    have hbij₂ : Function.Bijective proj2 :=
      (Fintype.bijective_iff_surjective_and_card proj2).mpr ⟨hsurj₂, hQ_eq⟩
    have hbij₃ : Function.Bijective proj3 :=
      (Fintype.bijective_iff_surjective_and_card proj3).mpr ⟨hsurj₃, hQ_eq⟩
    let e₁ := Equiv.ofBijective proj1 hbij₁
    let e₂ := Equiv.ofBijective proj2 hbij₂
    let e₃ := Equiv.ofBijective proj3 hbij₃
    refine ⟨e₂ ∘ e₁.symm, e₃ ∘ e₁.symm, e₂.bijective.comp e₁.symm.bijective,
      e₃.bijective.comp e₁.symm.bijective, fun w => ?_⟩
    let q := e₁.symm w
    have hq1 : proj1 q = w := e₁.apply_symm_apply w
    have htr_eq : (w, (e₂ ∘ e₁.symm) w, (e₃ ∘ e₁.symm) w) = M.get q.1 := by
      change (w, proj2 q, proj3 q) = M.get q.1; rw [← hq1]
    rw [htr_eq]; exact List.get_mem M q.1

/-!
## Section 5: Undirected Split-3 Gadget & `MinimumKEdgeConnectedSubgraphWanted`

### Section 5A: Undirected Split-3 Gadget (`split3EdgeList` & `dirHamPath_of_split3_deg2_connected`)
-/

/-- Canonical strictly ordered undirected pair `(min x y, max x y)`. -/
def normEdgePair (x y : Nat) : Nat × Nat :=
  if x < y then (x, y) else (y, x)

/-- First internal Split-3 edge list `[(3v, 3v + 1)]` for `v : Fin N`. -/
def split3IntInMid (N : Nat) : List (Nat × Nat) :=
  (List.finRange N).map fun v => (3 * v.1, 3 * v.1 + 1)

/-- Second internal Split-3 edge list `[(3v + 1, 3v + 2)]` for `v : Fin N`. -/
def split3IntMidOut (N : Nat) : List (Nat × Nat) :=
  (List.finRange N).map fun v => (3 * v.1 + 1, 3 * v.1 + 2)

/-- Filtered directed-arc pairs `(u, w)` (`u ≠ w` and `adjB u w = true`) on `Fin N`. -/
def split3ArcPairs (N : Nat) (adjB : Fin N → Fin N → Bool) : List (Fin N × Fin N) :=
  ((List.finRange N).flatMap fun u => (List.finRange N).map fun w => (u, w)).filter fun p =>
    decide (p.1 ≠ p.2) && adjB p.1 p.2

/-- Membership and `Nodup` characterization for `split3ArcPairs N adjB`. -/
theorem split3ArcPairs_nodup_and_mem (N : Nat) (adjB : Fin N → Fin N → Bool) :
    (split3ArcPairs N adjB).Nodup ∧
    ∀ p : Fin N × Fin N, p ∈ split3ArcPairs N adjB ↔ p.1 ≠ p.2 ∧ adjB p.1 p.2 = true := by
  have hall_mem : ∀ p : Fin N × Fin N,
      p ∈ ((List.finRange N).flatMap fun u => (List.finRange N).map fun w => (u, w)) := by
    intro ⟨u, w⟩; simp [List.mem_flatMap]
  have hall_nd :
      ((List.finRange N).flatMap fun u => (List.finRange N).map fun w => (u, w)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => (List.nodup_finRange N).map fun w₁ w₂ h => (Prod.mk.inj h).2, ?_⟩
    refine (List.nodup_finRange N).pairwise_of_forall_ne fun u₁ _ u₂ _ hne => ?_
    intro p hp₁ hp₂; simp only [List.mem_map, List.mem_finRange, true_and] at hp₁ hp₂
    rcases hp₁ with ⟨_, rfl⟩; rcases hp₂ with ⟨_, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  refine ⟨hall_nd.filter _, fun p => ?_⟩
  simp [split3ArcPairs, hall_mem p]

/-- External Split-3 edge list `[normEdgePair (3u + 2) (3w)]` over `split3ArcPairs N adjB`. -/
def split3ExtEdges (N : Nat) (adjB : Fin N → Fin N → Bool) : List (Nat × Nat) :=
  (split3ArcPairs N adjB).map fun p => normEdgePair (3 * p.1.1 + 2) (3 * p.2.1)

/-- Full duplicate-free strictly-ordered (`e.1 < e.2 < 3 * N`) edge list of the undirected Split-3
gadget on `3 * N` vertices (`3v = v_in`, `3v + 1 = v_mid`, `3v + 2 = v_out`). -/
def split3EdgeList (N : Nat) (adjB : Fin N → Fin N → Bool) : List (Nat × Nat) :=
  split3IntInMid N ++ split3IntMidOut N ++ split3ExtEdges N adjB

/-- Simple graph on `Fin (3 * N)` induced by `split3EdgeList N adjB`. -/
def split3Graph (N : Nat) (adjB : Fin N → Fin N → Bool) : SimpleGraph (Fin (3 * N)) :=
  edgeGraph (3 * N) (split3EdgeList N adjB)

/-- Every pair in `split3EdgeList N adjB` satisfies `e.1 < e.2 < 3 * N`, and the list is `Nodup`
with no reverse pair `(e.2, e.1)`. -/
theorem split3EdgeList_wf (N : Nat) (adjB : Fin N → Fin N → Bool) :
    (split3EdgeList N adjB).Nodup ∧
    ∀ e ∈ split3EdgeList N adjB,
      e.1 < e.2 ∧ e.2 < 3 * N ∧ (e.2, e.1) ∉ split3EdgeList N adjB := by
  have harc := split3ArcPairs_nodup_and_mem N adjB
  have hlt : ∀ e ∈ split3EdgeList N adjB, e.1 < e.2 ∧ e.2 < 3 * N := by
    intro e he; simp only [split3EdgeList, List.mem_append] at he
    rcases he with (he | he) | he
    · simp only [split3IntInMid, List.mem_map, List.mem_finRange, true_and] at he
      rcases he with ⟨v, rfl⟩; exact ⟨by omega, by have := v.2; omega⟩
    · simp only [split3IntMidOut, List.mem_map, List.mem_finRange, true_and] at he
      rcases he with ⟨v, rfl⟩; exact ⟨by omega, by have := v.2; omega⟩
    · simp only [split3ExtEdges, List.mem_map] at he
      rcases he with ⟨⟨u, w⟩, _, rfl⟩
      dsimp [normEdgePair]; split_ifs <;> (dsimp; have := u.2; have := w.2; omega)
  have hmod1 : ∀ e ∈ split3IntInMid N, e.1 % 3 = 0 ∧ e.2 % 3 = 1 := by
    intro e he; simp only [split3IntInMid, List.mem_map, List.mem_finRange, true_and] at he
    rcases he with ⟨v, rfl⟩; omega
  have hmod2 : ∀ e ∈ split3IntMidOut N, e.1 % 3 = 1 ∧ e.2 % 3 = 2 := by
    intro e he; simp only [split3IntMidOut, List.mem_map, List.mem_finRange, true_and] at he
    rcases he with ⟨v, rfl⟩; omega
  have hmod3 : ∀ e ∈ split3ExtEdges N adjB, e.1 % 3 ≠ 1 ∧ e.2 % 3 ≠ 1 := by
    intro e he; simp only [split3ExtEdges, List.mem_map] at he
    rcases he with ⟨⟨u, w⟩, _, rfl⟩; dsimp [normEdgePair]; split_ifs <;> (dsimp; omega)
  have hnd1 : (split3IntInMid N).Nodup :=
    (List.nodup_finRange N).map fun _ _ h => Fin.ext (by have := Prod.mk.inj h; omega)
  have hnd2 : (split3IntMidOut N).Nodup :=
    (List.nodup_finRange N).map fun _ _ h => Fin.ext (by have := Prod.mk.inj h; omega)
  have hnd3 : (split3ExtEdges N adjB).Nodup := by
    refine harc.1.map fun p₁ p₂ h => ?_
    rcases p₁ with ⟨u₁, w₁⟩; rcases p₂ with ⟨u₂, w₂⟩
    change normEdgePair (3 * u₁.1 + 2) (3 * w₁.1) = normEdgePair (3 * u₂.1 + 2) (3 * w₂.1) at h
    unfold normEdgePair at h
    split_ifs at h <;> {
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    }
  have hnd12 : (split3IntInMid N ++ split3IntMidOut N).Nodup :=
    List.nodup_append.mpr ⟨hnd1, hnd2, fun e1 h1 e2 h2 heq => by
      subst heq; have := hmod1 e1 h1; have := hmod2 e1 h2; omega⟩
  have hnd : (split3EdgeList N adjB).Nodup :=
    List.nodup_append.mpr ⟨hnd12, hnd3, fun e1 h12 e2 h3 heq => by
      subst heq; have := hmod3 e1 h3
      rcases List.mem_append.mp h12 with h1 | h2
      · have := hmod1 e1 h1; omega
      · have := hmod2 e1 h2; omega⟩
  refine ⟨hnd, fun e he => ⟨(hlt e he).1, (hlt e he).2, fun hrev => ?_⟩⟩
  have h1 := (hlt e he).1; have h2 := (hlt (e.2, e.1) hrev).1; dsimp at h2; omega

/-- Exact characterization of adjacency in `split3Graph N adjB`. -/
theorem split3Graph_adj {N : Nat} {adjB : Fin N → Fin N → Bool} {x y : Fin (3 * N)} :
    (split3Graph N adjB).Adj x y ↔
      (∃ v : Fin N, (x.1 = 3 * v.1 ∧ y.1 = 3 * v.1 + 1) ∨
        (x.1 = 3 * v.1 + 1 ∧ y.1 = 3 * v.1)) ∨
      (∃ v : Fin N, (x.1 = 3 * v.1 + 1 ∧ y.1 = 3 * v.1 + 2) ∨
        (x.1 = 3 * v.1 + 2 ∧ y.1 = 3 * v.1 + 1)) ∨
      (∃ u w : Fin N, u ≠ w ∧ adjB u w = true ∧
        ((x.1 = 3 * u.1 + 2 ∧ y.1 = 3 * w.1) ∨ (x.1 = 3 * w.1 ∧ y.1 = 3 * u.1 + 2))) := by
  have harc := (split3ArcPairs_nodup_and_mem N adjB).2
  unfold split3Graph; rw [edgeGraph_adj]; constructor
  · rintro ⟨_, hmem | hmem⟩
    · simp only [split3EdgeList, split3IntInMid, split3IntMidOut, split3ExtEdges, List.mem_append,
        List.mem_map] at hmem
      rcases hmem with (⟨v, _, h⟩ | ⟨v, _, h⟩) | ⟨⟨u, w⟩, hp, h⟩
      · rcases Prod.mk.inj h with ⟨hx, hy⟩; exact Or.inl ⟨v, Or.inl ⟨hx.symm, hy.symm⟩⟩
      · rcases Prod.mk.inj h with ⟨hx, hy⟩; exact Or.inr (Or.inl ⟨v, Or.inl ⟨hx.symm, hy.symm⟩⟩)
      · obtain ⟨hne, hadj⟩ := (harc (u, w)).mp hp
        dsimp [normEdgePair] at h; split_ifs at h <;> rcases Prod.mk.inj h with ⟨hx, hy⟩
        · exact Or.inr (Or.inr ⟨u, w, hne, hadj, Or.inl ⟨hx.symm, hy.symm⟩⟩)
        · exact Or.inr (Or.inr ⟨u, w, hne, hadj, Or.inr ⟨hx.symm, hy.symm⟩⟩)
    · simp only [split3EdgeList, split3IntInMid, split3IntMidOut, split3ExtEdges, List.mem_append,
        List.mem_map] at hmem
      rcases hmem with (⟨v, _, h⟩ | ⟨v, _, h⟩) | ⟨⟨u, w⟩, hp, h⟩
      · rcases Prod.mk.inj h with ⟨hy, hx⟩; exact Or.inl ⟨v, Or.inr ⟨hx.symm, hy.symm⟩⟩
      · rcases Prod.mk.inj h with ⟨hy, hx⟩; exact Or.inr (Or.inl ⟨v, Or.inr ⟨hx.symm, hy.symm⟩⟩)
      · obtain ⟨hne, hadj⟩ := (harc (u, w)).mp hp
        dsimp [normEdgePair] at h; split_ifs at h <;> rcases Prod.mk.inj h with ⟨hy, hx⟩
        · exact Or.inr (Or.inr ⟨u, w, hne, hadj, Or.inr ⟨hx.symm, hy.symm⟩⟩)
        · exact Or.inr (Or.inr ⟨u, w, hne, hadj, Or.inl ⟨hx.symm, hy.symm⟩⟩)
  · intro h
    have hne : x ≠ y := by
      intro hxy; subst hxy
      rcases h with ⟨v, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ | ⟨v, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ |
        ⟨u, w, _, _, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ <;> omega
    refine ⟨hne, ?_⟩
    rcases h with ⟨v, (⟨hx, hy⟩ | ⟨hx, hy⟩)⟩ | ⟨v, (⟨hx, hy⟩ | ⟨hx, hy⟩)⟩ |
      ⟨u, w, hne', hadj, (⟨hx, hy⟩ | ⟨hx, hy⟩)⟩
    · left; simp only [split3EdgeList, List.mem_append]; left; left
      exact List.mem_map.mpr ⟨v, List.mem_finRange v, Prod.ext hx.symm hy.symm⟩
    · right; simp only [split3EdgeList, List.mem_append]; left; left
      exact List.mem_map.mpr ⟨v, List.mem_finRange v, Prod.ext hy.symm hx.symm⟩
    · left; simp only [split3EdgeList, List.mem_append]; left; right
      exact List.mem_map.mpr ⟨v, List.mem_finRange v, Prod.ext hx.symm hy.symm⟩
    · right; simp only [split3EdgeList, List.mem_append]; left; right
      exact List.mem_map.mpr ⟨v, List.mem_finRange v, Prod.ext hy.symm hx.symm⟩
    · have hp : (u, w) ∈ split3ArcPairs N adjB := (harc (u, w)).mpr ⟨hne', hadj⟩
      by_cases hlt : 3 * u.1 + 2 < 3 * w.1
      · left; simp only [split3EdgeList, List.mem_append]; right
        refine List.mem_map.mpr ⟨(u, w), hp, ?_⟩
        dsimp [normEdgePair]; simp only [hlt, ↓reduceIte]; exact Prod.ext hx.symm hy.symm
      · right; simp only [split3EdgeList, List.mem_append]; right
        refine List.mem_map.mpr ⟨(u, w), hp, ?_⟩
        dsimp [normEdgePair]; simp only [hlt, ↓reduceIte]; exact Prod.ext hy.symm hx.symm
    · have hp : (u, w) ∈ split3ArcPairs N adjB := (harc (u, w)).mpr ⟨hne', hadj⟩
      by_cases hlt : 3 * u.1 + 2 < 3 * w.1
      · right; simp only [split3EdgeList, List.mem_append]; right
        refine List.mem_map.mpr ⟨(u, w), hp, ?_⟩
        dsimp [normEdgePair]; simp only [hlt, ↓reduceIte]; exact Prod.ext hy.symm hx.symm
      · left; simp only [split3EdgeList, List.mem_append]; right
        refine List.mem_map.mpr ⟨(u, w), hp, ?_⟩
        dsimp [normEdgePair]; simp only [hlt, ↓reduceIte]; exact Prod.ext hx.symm hy.symm

/-- Lifted `3 * N`-vertex permutation expanding a directed Hamiltonian path `p : Fin N ≃ Fin N`
into `(3 * p(q / 3) + q % 3)`. -/
def split3Perm {N : Nat} (p : Fin N ≃ Fin N) : Fin (3 * N) ≃ Fin (3 * N) where
  toFun m := ⟨3 * (p ⟨m.1 / 3, by omega⟩).1 + m.1 % 3, by have := (p ⟨m.1 / 3, by omega⟩).2; omega⟩
  invFun x := ⟨3 * (p.symm ⟨x.1 / 3, by omega⟩).1 + x.1 % 3, by
    have := (p.symm ⟨x.1 / 3, by omega⟩).2; omega⟩
  left_inv m := by
    apply Fin.ext; dsimp
    have hfin : (⟨(3 * (p ⟨m.1 / 3, by omega⟩).1 + m.1 % 3) / 3, by
        have := (p ⟨m.1 / 3, by omega⟩).2; omega⟩ : Fin N) = p ⟨m.1 / 3, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin, p.symm_apply_apply]; dsimp; omega
  right_inv x := by
    apply Fin.ext; dsimp
    have hfin : (⟨(3 * (p.symm ⟨x.1 / 3, by omega⟩).1 + x.1 % 3) / 3, by
        have := (p.symm ⟨x.1 / 3, by omega⟩).2; omega⟩ : Fin N) = p.symm ⟨x.1 / 3, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin, p.apply_symm_apply]; dsimp; omega

/-- Consecutive vertices of `split3Perm p` are adjacent in `split3Graph N adjB` whenever `p`
follows `adjB`-arcs. -/
theorem split3Perm_step_adj {N : Nat} {adjB : Fin N → Fin N → Bool} (p : Fin N ≃ Fin N)
    (hpStep : ∀ (r : Nat) (hr : r + 1 < N), adjB (p ⟨r, Nat.lt_of_succ_lt hr⟩) (p ⟨r + 1, hr⟩) = true)
    (m : Nat) (hm : m + 1 < 3 * N) :
    (split3Graph N adjB).Adj (split3Perm p ⟨m, by omega⟩) (split3Perm p ⟨m + 1, hm⟩) := by
  rw [split3Graph_adj]
  by_cases hm0 : m % 3 = 0
  · left; refine ⟨p ⟨m / 3, by omega⟩, Or.inl ?_⟩
    have hfin : (⟨(m + 1) / 3, by omega⟩ : Fin N) = ⟨m / 3, by omega⟩ := Fin.ext (by dsimp; omega)
    dsimp [split3Perm]; rw [hfin]; omega
  · by_cases hm1 : m % 3 = 1
    · right; left; refine ⟨p ⟨m / 3, by omega⟩, Or.inl ?_⟩
      have hfin : (⟨(m + 1) / 3, by omega⟩ : Fin N) = ⟨m / 3, by omega⟩ := Fin.ext (by dsimp; omega)
      dsimp [split3Perm]; rw [hfin]; omega
    · right; right
      have hq : m / 3 + 1 < N := by omega
      have hfin : (⟨(m + 1) / 3, by omega⟩ : Fin N) = ⟨m / 3 + 1, hq⟩ := Fin.ext (by dsimp; omega)
      refine ⟨p ⟨m / 3, by omega⟩, p ⟨m / 3 + 1, hq⟩, ?_, hpStep (m / 3) hq, Or.inl ?_⟩
      · intro heq; have := congrArg Fin.val (p.injective heq); dsimp at this; omega
      · dsimp [split3Perm]; rw [hfin]; omega

/-- Order-preserving sublist of `split3EdgeList N adjB` selecting the `3 * N - 1` edges of
`split3Perm p`. -/
def split3PathSublist {N : Nat} (adjB : Fin N → Fin N → Bool) (p : Fin N ≃ Fin N) :
    List (Nat × Nat) :=
  (split3EdgeList N adjB).filter fun e =>
    (List.finRange (3 * N - 1)).any fun m =>
      decide (e = normEdgePair (split3Perm p ⟨m.1, by omega⟩).1
        (split3Perm p ⟨m.1 + 1, by omega⟩).1)

/-- `split3PathSublist adjB p` is a `Nodup` sublist of `split3EdgeList N adjB` of length
`3 * N - 1` whose induced `edgeGraph` is connected and realizes the exact path edges of
`split3Perm p`. -/
theorem split3PathSublist_props {N : Nat} (hN : 0 < N) (adjB : Fin N → Fin N → Bool)
    (p : Fin N ≃ Fin N)
    (hpStep : ∀ (r : Nat) (hr : r + 1 < N), adjB (p ⟨r, Nat.lt_of_succ_lt hr⟩) (p ⟨r + 1, hr⟩) = true) :
    (split3PathSublist adjB p).Sublist (split3EdgeList N adjB) ∧
    (split3PathSublist adjB p).Nodup ∧
    (split3PathSublist adjB p).length = 3 * N - 1 ∧
    (edgeGraph (3 * N) (split3PathSublist adjB p)).Connected ∧
    (∀ x y : Fin (3 * N), (edgeGraph (3 * N) (split3PathSublist adjB p)).Adj x y ↔
      ∃ m : Fin (3 * N - 1),
        (x = split3Perm p ⟨m.1, by omega⟩ ∧ y = split3Perm p ⟨m.1 + 1, by omega⟩) ∨
        (x = split3Perm p ⟨m.1 + 1, by omega⟩ ∧ y = split3Perm p ⟨m.1, by omega⟩)) := by
  let T := split3PathSublist adjB p
  have hwf := split3EdgeList_wf N adjB
  let stepPair (m : Fin (3 * N - 1)) : Nat × Nat :=
    normEdgePair (split3Perm p ⟨m.1, by omega⟩).1 (split3Perm p ⟨m.1 + 1, by omega⟩).1
  have hstep_mem : ∀ m : Fin (3 * N - 1), stepPair m ∈ split3EdgeList N adjB := by
    intro m
    have hadj := split3Perm_step_adj p hpStep m.1 (by have := m.2; omega)
    unfold split3Graph at hadj; rw [edgeGraph_adj] at hadj
    rcases hadj with ⟨_, h1 | h2⟩
    · have hlt := (hwf.2 _ h1).1; dsimp [stepPair, normEdgePair] at hlt ⊢
      simp only [hlt, ↓reduceIte]; exact h1
    · have hlt := (hwf.2 _ h2).1; dsimp [stepPair, normEdgePair] at hlt ⊢
      have hnot : ¬ (split3Perm p ⟨m.1, by omega⟩).1 < (split3Perm p ⟨m.1 + 1, by omega⟩).1 := by
        omega
      simp only [hnot, ↓reduceIte]; exact h2
  have hstep_inj : Function.Injective stepPair := by
    intro m₁ m₂ heq
    have hset : ({(split3Perm p ⟨m₁.1, by omega⟩).1,
        (split3Perm p ⟨m₁.1 + 1, by omega⟩).1} : Finset Nat) =
        {(split3Perm p ⟨m₂.1, by omega⟩).1, (split3Perm p ⟨m₂.1 + 1, by omega⟩).1} := by
      dsimp [stepPair, normEdgePair] at heq
      split_ifs at heq <;> rcases Prod.mk.inj heq with ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Finset.pair_comm]
      · rw [h1, h2, Finset.pair_comm]
      · rw [h1, h2]
    have hm1_in : (split3Perm p ⟨m₁.1, by omega⟩).1 ∈
        ({(split3Perm p ⟨m₂.1, by omega⟩).1, (split3Perm p ⟨m₂.1 + 1, by omega⟩).1} : Finset Nat) := by
      rw [← hset]; simp
    have hm1'_in : (split3Perm p ⟨m₁.1 + 1, by omega⟩).1 ∈
        ({(split3Perm p ⟨m₂.1, by omega⟩).1, (split3Perm p ⟨m₂.1 + 1, by omega⟩).1} : Finset Nat) := by
      rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1_in hm1'_in
    rcases hm1_in with hA | hA <;> rcases hm1'_in with hB | hB
    · have := congrArg Fin.val ((split3Perm p).injective (Fin.ext hA))
      have := congrArg Fin.val ((split3Perm p).injective (Fin.ext hB)); dsimp at *; omega
    · have := congrArg Fin.val ((split3Perm p).injective (Fin.ext hA)); dsimp at this
      exact Fin.ext this
    · have := congrArg Fin.val ((split3Perm p).injective (Fin.ext hA))
      have := congrArg Fin.val ((split3Perm p).injective (Fin.ext hB)); dsimp at *; omega
    · have := congrArg Fin.val ((split3Perm p).injective (Fin.ext hA))
      have := congrArg Fin.val ((split3Perm p).injective (Fin.ext hB)); dsimp at *; omega
  have hT_mem : ∀ e, e ∈ T ↔ ∃ m : Fin (3 * N - 1), e = stepPair m := by
    intro e
    simp only [T, split3PathSublist, List.mem_filter, List.any_eq_true, List.mem_finRange,
      true_and, decide_eq_true_eq]
    exact ⟨fun ⟨_, m, hm⟩ => ⟨m, hm⟩, fun ⟨m, he⟩ => ⟨he.symm ▸ hstep_mem m, m, he⟩⟩
  have hT_nd : T.Nodup := hwf.1.filter _
  have hT_len : T.length = 3 * N - 1 := by
    let L := (List.finRange (3 * N - 1)).map stepPair
    have hperm : T.Perm L := by
      rw [List.perm_ext_iff_of_nodup hT_nd ((List.nodup_finRange _).map hstep_inj)]; intro e; rw [hT_mem]
      simp only [List.mem_map, List.mem_finRange, true_and, eq_comm]
    rw [hperm.length_eq]; simp [L]
  have hT_adj : ∀ x y : Fin (3 * N), (edgeGraph (3 * N) T).Adj x y ↔
      ∃ m : Fin (3 * N - 1),
        (x = split3Perm p ⟨m.1, by omega⟩ ∧ y = split3Perm p ⟨m.1 + 1, by omega⟩) ∨
        (x = split3Perm p ⟨m.1 + 1, by omega⟩ ∧ y = split3Perm p ⟨m.1, by omega⟩) := by
    intro x y; rw [edgeGraph_adj]; constructor
    · rintro ⟨_, hm | hm⟩
      · obtain ⟨m, he⟩ := (hT_mem _).mp hm
        dsimp [stepPair, normEdgePair] at he; split_ifs at he <;> rcases Prod.mk.inj he with ⟨h1, h2⟩
        · exact ⟨m, Or.inl ⟨Fin.ext h1, Fin.ext h2⟩⟩
        · exact ⟨m, Or.inr ⟨Fin.ext h1, Fin.ext h2⟩⟩
      · obtain ⟨m, he⟩ := (hT_mem _).mp hm
        dsimp [stepPair, normEdgePair] at he; split_ifs at he <;> rcases Prod.mk.inj he with ⟨h1, h2⟩
        · exact ⟨m, Or.inr ⟨Fin.ext h2, Fin.ext h1⟩⟩
        · exact ⟨m, Or.inl ⟨Fin.ext h2, Fin.ext h1⟩⟩
    · rintro ⟨m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · refine ⟨fun h => by have := congrArg Fin.val ((split3Perm p).injective h); dsimp at this; omega, ?_⟩
        by_cases hlt : (split3Perm p ⟨m.1, by omega⟩).1 < (split3Perm p ⟨m.1 + 1, by omega⟩).1
        · left; rw [hT_mem]; refine ⟨m, ?_⟩; dsimp [stepPair, normEdgePair]; simp only [hlt, ↓reduceIte]
        · right; rw [hT_mem]; refine ⟨m, ?_⟩; dsimp [stepPair, normEdgePair]; simp only [hlt, ↓reduceIte]
      · refine ⟨fun h => by have := congrArg Fin.val ((split3Perm p).injective h); dsimp at this; omega, ?_⟩
        by_cases hlt : (split3Perm p ⟨m.1, by omega⟩).1 < (split3Perm p ⟨m.1 + 1, by omega⟩).1
        · right; rw [hT_mem]; refine ⟨m, ?_⟩; dsimp [stepPair, normEdgePair]; simp only [hlt, ↓reduceIte]
        · left; rw [hT_mem]; refine ⟨m, ?_⟩; dsimp [stepPair, normEdgePair]; simp only [hlt, ↓reduceIte]
  have hreach0 : ∀ k : Nat, (hk : k < 3 * N) →
      (edgeGraph (3 * N) T).Reachable (split3Perm p ⟨0, by omega⟩) (split3Perm p ⟨k, hk⟩) := by
    intro k; induction k with
    | zero => intro _; exact SimpleGraph.Reachable.rfl
    | succ k ih =>
        intro hk; refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        rw [hT_adj]; exact ⟨⟨k, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
  have hconn : (edgeGraph (3 * N) T).Connected := by
    have : Nonempty (Fin (3 * N)) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun x y => ?_⟩
    rw [← (split3Perm p).apply_symm_apply x, ← (split3Perm p).apply_symm_apply y]
    exact (hreach0 _ ((split3Perm p).symm x).2).symm.trans (hreach0 _ ((split3Perm p).symm y).2)
  exact ⟨List.filter_sublist, hT_nd, hT_len, hconn, hT_adj⟩

/-- Cardinality of `(edgeGraph n es).edgeSet` is at most `es.length` when all endpoints are `< n`. -/
theorem edgeGraph_edgeSet_ncard_le (n : Nat) (es : List (Nat × Nat))
    (hvalid : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (edgeGraph n es).edgeSet.ncard ≤ es.length := by
  classical
  let H := edgeGraph n es
  let toE (idx : Fin es.length) : Sym2 (Fin n) :=
    have hw := hvalid (es.get idx) (List.get_mem es idx)
    s(⟨(es.get idx).1, hw.1⟩, ⟨(es.get idx).2, hw.2⟩)
  have hsub_e : H.edgeFinset ⊆ Finset.univ.image toE := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        rcases (edgeGraph_adj.mp he).2 with hm | hm
        · obtain ⟨idx, hget⟩ := List.mem_iff_get.mp hm
          refine Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, ?_⟩
          exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (congrArg Prod.fst hget),
            Fin.ext (congrArg Prod.snd hget)⟩)
        · obtain ⟨idx, hget⟩ := List.mem_iff_get.mp hm
          refine Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, ?_⟩
          exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (congrArg Prod.fst hget),
            Fin.ext (congrArg Prod.snd hget)⟩)
  calc H.edgeSet.ncard = H.edgeFinset.card := by
        rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    _ ≤ (Finset.univ.image toE).card := Finset.card_le_card hsub_e
    _ ≤ (Finset.univ : Finset (Fin es.length)).card := Finset.card_image_le
    _ = es.length := by simp

/-- Stepwise index projection of `List.IsChain R l`. -/
theorem isChain_get_step {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.IsChain R → ∀ (m : Nat) (hm : m + 1 < l.length),
      R (l.get ⟨m, by omega⟩) (l.get ⟨m + 1, hm⟩)
  | [], _, _, hm => by simp at hm
  | [_], _, _, hm => by simp at hm
  | a :: b :: rest, hc, 0, _ => (List.isChain_cons_cons.mp hc).1
  | _ :: b :: rest, hc, m + 1, hm =>
      isChain_get_step (List.isChain_cons_cons.mp hc).2 m (by simp at hm ⊢; omega)

/-- In any graph `H` of maximum degree `≤ 2`, a simple path `vs` (`vs.Nodup`, `vs.IsChain H.Adj`)
between two vertices of degree `≤ 1` with `2 ≤ vs.length` is closed under `H.Adj`. -/
theorem chain_closed_of_deg_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {vs : List V}
    (hlen : 2 ≤ vs.length) (hnd : vs.Nodup) (hc : vs.IsChain H.Adj)
    (hdeg_all : ∀ v : V, H.degree v ≤ 2)
    (hdeg_head : H.degree (vs.get ⟨0, by omega⟩) ≤ 1)
    (hdeg_last : H.degree (vs.get ⟨vs.length - 1, by omega⟩) ≤ 1) :
    ∀ x ∈ vs, ∀ y : V, H.Adj x y → y ∈ vs := by
  intro x hx y hxy
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hx
  have hchain_get := isChain_get_step hc
  by_cases hk0 : k.1 = 0
  · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hk_eq] at hxy
    have hy1 : H.Adj (vs.get ⟨0, by omega⟩) (vs.get ⟨1, by omega⟩) := hchain_get 0 (by omega)
    have heq : y = vs.get ⟨1, by omega⟩ := Finset.card_le_one.mp hdeg_head
      y (by rw [SimpleGraph.mem_neighborFinset]; exact hxy)
      (vs.get ⟨1, by omega⟩) (by rw [SimpleGraph.mem_neighborFinset]; exact hy1)
    rw [heq]; exact List.get_mem vs ⟨1, by omega⟩
  · by_cases hkl : k.1 = vs.length - 1
    · have hk_eq : k = ⟨vs.length - 1, by omega⟩ := Fin.ext hkl
      rw [hk_eq] at hxy
      let y0 := vs.get ⟨vs.length - 2, by omega⟩
      have hy0 : H.Adj y0 (vs.get ⟨vs.length - 1, by omega⟩) := by
        have h1 := hchain_get (vs.length - 2) (by omega)
        have hidx : (⟨vs.length - 2 + 1, by omega⟩ : Fin vs.length) =
            ⟨vs.length - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simpa [y0, hidx] using h1
      have heq : y = y0 := Finset.card_le_one.mp hdeg_last
        y (by rw [SimpleGraph.mem_neighborFinset]; exact hxy)
        y0 (by rw [SimpleGraph.mem_neighborFinset]; exact hy0.symm)
      rw [heq]; exact List.get_mem vs ⟨vs.length - 2, by omega⟩
    · have hk_lt : k.1 + 1 < vs.length := by have := k.2; omega
      let y0 := vs.get ⟨k.1 - 1, by omega⟩
      let y1 := vs.get ⟨k.1 + 1, hk_lt⟩
      have hy0 : H.Adj y0 (vs.get k) := by
        have h1 := hchain_get (k.1 - 1) (by omega)
        have hidx : (⟨k.1 - 1 + 1, by omega⟩ : Fin vs.length) = k := Fin.ext (by dsimp; omega)
        simpa [y0, hidx] using h1
      have hy1 : H.Adj (vs.get k) y1 := hchain_get k.1 hk_lt
      have hne01 : y0 ≠ y1 := fun h => by
        have hinj : Function.Injective vs.get := List.nodup_iff_injective_get.mp hnd
        have := congrArg Fin.val (hinj h); dsimp at this; omega
      have hsub : ({y0, y1} : Finset V) ⊆ H.neighborFinset (vs.get k) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · rw [SimpleGraph.mem_neighborFinset]; exact hy0.symm
        · rw [SimpleGraph.mem_neighborFinset]; exact hy1
      have heq_set : ({y0, y1} : Finset V) = H.neighborFinset (vs.get k) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne01]; exact hdeg_all _)
      have hy_mem : y ∈ ({y0, y1} : Finset V) := by
        rw [heq_set, SimpleGraph.mem_neighborFinset]; exact hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
      rcases hy_mem with rfl | rfl
      · exact List.get_mem vs ⟨k.1 - 1, by omega⟩
      · exact List.get_mem vs ⟨k.1 + 1, hk_lt⟩

/-- **Split-3 Soundness (`dirHamPath_of_split3_deg2_connected`):**
Every connected spanning subgraph `H ≤ split3Graph N adjB` of maximum degree `≤ 2` on a digraph
with distinct source `s` (in-degree `0`) and sink `t` (out-degree `0`) induces a directed
`(s, t)`-Hamiltonian path `HasDirHamPath hN adjB s t`. -/
theorem dirHamPath_of_split3_deg2_connected {N : Nat} (hN : 0 < N)
    {adjB : Fin N → Fin N → Bool} {s t : Fin N} (hst : s ≠ t)
    (hs_in : ∀ u, adjB u s = false) (ht_out : ∀ w, adjB t w = false)
    {H : SimpleGraph (Fin (3 * N))} [DecidableRel H.Adj]
    (hsub : H ≤ split3Graph N adjB) (hconn : H.Connected)
    (hdeg : ∀ x : Fin (3 * N), H.degree x ≤ 2) :
    HasDirHamPath hN adjB s t := by
  have hN2 : 2 ≤ N := by
    by_contra hlt; have : s.1 = 0 ∧ t.1 = 0 := ⟨by have := s.2; omega, by have := t.2; omega⟩
    exact hst (Fin.ext (by omega))
  let sIn : Fin (3 * N) := ⟨3 * s.1, by have := s.2; omega⟩
  let sMid : Fin (3 * N) := ⟨3 * s.1 + 1, by have := s.2; omega⟩
  let tMid : Fin (3 * N) := ⟨3 * t.1 + 1, by have := t.2; omega⟩
  let tOut : Fin (3 * N) := ⟨3 * t.1 + 2, by have := t.2; omega⟩
  have hsIn_nbr : ∀ y : Fin (3 * N), H.Adj sIn y → y = sMid := by
    intro y hy
    rcases split3Graph_adj.mp (hsub hy) with ⟨v, (⟨h1, h2⟩ | ⟨h1, _⟩)⟩ |
      ⟨v, (⟨h1, _⟩ | ⟨h1, _⟩)⟩ | ⟨u, w, _, hadj, (⟨h1, _⟩ | ⟨h1, _⟩)⟩
    · exact Fin.ext (by dsimp [sIn, sMid] at *; omega)
    · dsimp [sIn] at h1; omega
    · dsimp [sIn] at h1; omega
    · dsimp [sIn] at h1; omega
    · dsimp [sIn] at h1; omega
    · have hw : w = s := Fin.ext (by dsimp [sIn] at h1; omega)
      subst hw; rw [hs_in u] at hadj; cases hadj
  have htOut_nbr : ∀ y : Fin (3 * N), H.Adj tOut y → y = tMid := by
    intro y hy
    rcases split3Graph_adj.mp (hsub hy) with ⟨v, (⟨h1, _⟩ | ⟨h1, _⟩)⟩ |
      ⟨v, (⟨h1, _⟩ | ⟨h1, h2⟩)⟩ | ⟨u, w, _, hadj, (⟨h1, _⟩ | ⟨h1, _⟩)⟩
    · dsimp [tOut] at h1; omega
    · dsimp [tOut] at h1; omega
    · dsimp [tOut] at h1; omega
    · exact Fin.ext (by dsimp [tOut, tMid] at *; omega)
    · have hu : u = t := Fin.ext (by dsimp [tOut] at h1; omega)
      subst hu; rw [ht_out w] at hadj; cases hadj
    · dsimp [tOut] at h1; omega
  have hdeg_sIn : H.degree sIn ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    simp only [SimpleGraph.mem_neighborFinset] at ha hb; rw [hsIn_nbr a ha, hsIn_nbr b hb]
  have hdeg_tOut : H.degree tOut ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    simp only [SimpleGraph.mem_neighborFinset] at ha hb; rw [htOut_nbr a ha, htOut_nbr b hb]
  obtain ⟨w, hw⟩ := (hconn.preconnected sIn tOut).exists_isPath
  have hs_ne_t : sIn ≠ tOut := fun h => by
    have := congrArg Fin.val h; dsimp [sIn, tOut] at this; omega
  have hlen_pos : 1 ≤ w.length := by
    by_contra h0
    have hw0 : w.length = 0 := by omega
    exact hs_ne_t (SimpleGraph.Walk.eq_of_length_eq_zero hw0)
  have hvs_len2 : 2 ≤ w.support.length := by
    rw [SimpleGraph.Walk.length_support]; omega
  have hvs_head : w.support.get ⟨0, by omega⟩ = sIn := by
    have hh := SimpleGraph.Walk.head_support w
    rw [List.head_eq_getElem] at hh; exact hh
  have hvs_last : w.support.get ⟨w.support.length - 1, by omega⟩ = tOut := by
    have hl := SimpleGraph.Walk.getLast_support w
    rw [List.getLast_eq_getElem] at hl; exact hl
  have hclosed : ∀ x ∈ w.support, ∀ y : Fin (3 * N), H.Adj x y → y ∈ w.support :=
    chain_closed_of_deg_le_two hvs_len2 hw.support_nodup (walk_support_isChain w) hdeg
      (by rw [hvs_head]; exact hdeg_sIn) (by rw [hvs_last]; exact hdeg_tOut)
  have hmem_all : ∀ z : Fin (3 * N), z ∈ w.support := by
    intro z; obtain ⟨p⟩ := hconn.preconnected sIn z
    have hwalk : ∀ {a b : Fin (3 * N)} (q : H.Walk a b), a ∈ w.support → b ∈ w.support := by
      intro a b q; induction q with
      | nil => exact id
      | cons hadj _ ih => exact fun ha => ih (hclosed _ ha _ hadj)
    exact hwalk p (SimpleGraph.Walk.start_mem_support w)
  have hvs_len : w.support.length = 3 * N := by
    have hcard : w.support.toFinset.card = 3 * N := by
      have huniv : w.support.toFinset = Finset.univ := by ext z; simp [hmem_all z]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    rwa [List.toFinset_card_of_nodup hw.support_nodup] at hcard
  let g_fn (m : Fin (3 * N)) : Fin (3 * N) := w.support.get ⟨m.1, by rw [hvs_len]; exact m.2⟩
  have hg_inj : Function.Injective g_fn := fun m₁ m₂ h => by
    have hinj : Function.Injective w.support.get :=
      List.nodup_iff_injective_get.mp hw.support_nodup
    exact Fin.ext (by simpa using congrArg Fin.val (hinj h))
  let g : Fin (3 * N) ≃ Fin (3 * N) :=
    Equiv.ofBijective g_fn (Finite.injective_iff_bijective.mp hg_inj)
  have hg0 : g ⟨0, by omega⟩ = sIn := hvs_head
  have hgLast : g ⟨3 * N - 1, by omega⟩ = tOut := by
    change w.support.get ⟨3 * N - 1, _⟩ = tOut
    have hidx : (⟨3 * N - 1, by rw [hvs_len]; omega⟩ : Fin w.support.length) =
        ⟨w.support.length - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]; exact hvs_last
  have hg_step : ∀ m (hm : m + 1 < 3 * N),
      (split3Graph N adjB).Adj (g ⟨m, by omega⟩) (g ⟨m + 1, hm⟩) := fun m hm =>
    hsub (isChain_get_step (walk_support_isChain w) m (by rw [hvs_len]; exact hm))
  have hmid_nbr : ∀ (v : Fin N) (y : Fin (3 * N)),
      (split3Graph N adjB).Adj ⟨3 * v.1 + 1, by have := v.2; omega⟩ y →
      y = ⟨3 * v.1, by have := v.2; omega⟩ ∨ y = ⟨3 * v.1 + 2, by have := v.2; omega⟩ := by
    intro v y hy
    rcases split3Graph_adj.mp hy with ⟨_, (⟨h1, _⟩ | ⟨h1, h2⟩)⟩ |
      ⟨_, (⟨h1, h2⟩ | ⟨h1, _⟩)⟩ | ⟨_, _, _, _, (⟨h1, _⟩ | ⟨h1, _⟩)⟩
    · dsimp at h1; omega
    · left; exact Fin.ext (by dsimp at *; omega)
    · right; exact Fin.ext (by dsimp at *; omega)
    · dsimp at h1; omega
    · dsimp at h1; omega
    · dsimp at h1; omega
  have hmid_lock : ∀ (v : Fin N) (m : Nat) (hm : m < 3 * N),
      g ⟨m, hm⟩ = ⟨3 * v.1, by have := v.2; omega⟩ →
      (m = 0 ∨ (∃ hm0 : 0 < m, (g ⟨m - 1, by omega⟩).1 % 3 ≠ 1)) →
      ∃ hm2 : m + 2 < 3 * N,
        g ⟨m + 1, by omega⟩ = ⟨3 * v.1 + 1, by have := v.2; omega⟩ ∧
        g ⟨m + 2, hm2⟩ = ⟨3 * v.1 + 2, by have := v.2; omega⟩ := by
    intro v m hm hgm hprev
    let vIn : Fin (3 * N) := ⟨3 * v.1, by have := v.2; omega⟩
    let vMid : Fin (3 * N) := ⟨3 * v.1 + 1, by have := v.2; omega⟩
    let vOut : Fin (3 * N) := ⟨3 * v.1 + 2, by have := v.2; omega⟩
    let km := g.symm vMid
    have hkm_eq : g km = vMid := g.apply_symm_apply vMid
    have hkm_gt0 : 0 < km.1 := by
      by_contra h0
      have hk0 : km = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk0, hg0] at hkm_eq
      have := congrArg Fin.val hkm_eq; dsimp [sIn, vMid] at this; omega
    have hkm_lt : km.1 + 1 < 3 * N := by
      by_contra hlast
      have hkl : km = ⟨3 * N - 1, by omega⟩ := Fin.ext (by have := km.2; dsimp; omega)
      rw [hkl, hgLast] at hkm_eq
      have := congrArg Fin.val hkm_eq; dsimp [tOut, vMid] at this; omega
    have hL : g ⟨km.1 - 1, by omega⟩ = vIn ∨ g ⟨km.1 - 1, by omega⟩ = vOut := by
      apply hmid_nbr v
      have h1 := (hg_step (km.1 - 1) (by omega)).symm
      have hidx : (⟨km.1 - 1 + 1, by omega⟩ : Fin (3 * N)) = km := Fin.ext (by dsimp; omega)
      rwa [hidx, hkm_eq] at h1
    have hR : g ⟨km.1 + 1, hkm_lt⟩ = vIn ∨ g ⟨km.1 + 1, hkm_lt⟩ = vOut := by
      apply hmid_nbr v
      have h1 := hg_step km.1 hkm_lt
      have hidx : (⟨km.1, by omega⟩ : Fin (3 * N)) = km := Fin.ext rfl
      rwa [hidx, hkm_eq] at h1
    have hLR_ne : g ⟨km.1 - 1, by omega⟩ ≠ g ⟨km.1 + 1, hkm_lt⟩ := fun h => by
      have := congrArg Fin.val (g.injective h); dsimp at this; omega
    rcases hL with hL1 | hL2
    · have hR2 : g ⟨km.1 + 1, hkm_lt⟩ = vOut :=
        hR.elim (fun hR1 => False.elim (hLR_ne (hL1.trans hR1.symm))) id
      have hm_eq : m = km.1 - 1 := congrArg Fin.val (g.injective (hgm.trans hL1.symm))
      refine ⟨by omega, ?_, ?_⟩
      · have hidx : (⟨m + 1, by omega⟩ : Fin (3 * N)) = km := Fin.ext (by dsimp; omega)
        rw [hidx, hkm_eq]
      · have hidx : (⟨m + 2, by omega⟩ : Fin (3 * N)) = ⟨km.1 + 1, hkm_lt⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, hR2]
    · have hR1 : g ⟨km.1 + 1, hkm_lt⟩ = vIn :=
        hR.elim id (fun hR2 => False.elim (hLR_ne (hL2.trans hR2.symm)))
      have hm_eq : m = km.1 + 1 := congrArg Fin.val (g.injective (hgm.trans hR1.symm))
      exfalso
      rcases hprev with rfl | ⟨_, hmod⟩
      · omega
      · apply hmod
        have hidx : (⟨m - 1, by omega⟩ : Fin (3 * N)) = km := Fin.ext (by dsimp; omega)
        rw [hidx, hkm_eq]; dsimp [vMid]; omega
  have hblock : ∀ q : Nat, (hq : q < N) →
      (g ⟨3 * q, by omega⟩).1 % 3 = 0 ∧
      g ⟨3 * q + 1, by omega⟩ = ⟨3 * ((g ⟨3 * q, by omega⟩).1 / 3) + 1, by
        have := (g ⟨3 * q, by omega⟩).2; omega⟩ ∧
      g ⟨3 * q + 2, by omega⟩ = ⟨3 * ((g ⟨3 * q, by omega⟩).1 / 3) + 2, by
        have := (g ⟨3 * q, by omega⟩).2; omega⟩ := by
    intro q; induction q with
    | zero =>
        intro _
        have h0_mod : (g ⟨0, by omega⟩).1 % 3 = 0 := by rw [hg0]; dsimp [sIn]; omega
        let v0 : Fin N := ⟨(g ⟨0, by omega⟩).1 / 3, by have := (g ⟨0, by omega⟩).2; omega⟩
        have hg0_v : g ⟨0, by omega⟩ = ⟨3 * v0.1, by have := v0.2; omega⟩ :=
          Fin.ext (by dsimp [v0]; omega)
        obtain ⟨_, h1, h2⟩ := hmid_lock v0 0 (by omega) hg0_v (Or.inl rfl)
        exact ⟨h0_mod, h1, h2⟩
    | succ q ih =>
        intro hq
        obtain ⟨_, hm1, hm2⟩ := ih (by omega)
        have hvq_lt : (g ⟨3 * q, by omega⟩).1 / 3 < N := by
          have := (g ⟨3 * q, by omega⟩).2; omega
        have hadj_out := hg_step (3 * q + 2) (by omega)
        rw [hm2] at hadj_out
        have hnext_in : ∃ w : Fin N, g ⟨3 * (q + 1), by omega⟩ =
            ⟨3 * w.1, by have := w.2; omega⟩ := by
          rcases split3Graph_adj.mp hadj_out with ⟨_, (⟨h1, _⟩ | ⟨h1, _⟩)⟩ |
            ⟨v', (⟨h1, _⟩ | ⟨h1, h2⟩)⟩ | ⟨_, w, _, _, (⟨_, h2⟩ | ⟨h1, _⟩)⟩
          · dsimp at h1; omega
          · dsimp at h1; omega
          · dsimp at h1; omega
          · exfalso
            have heq_mid : g ⟨3 * q + 2 + 1, by omega⟩ = g ⟨3 * q + 1, by omega⟩ := by
              rw [hm1]; exact Fin.ext (by dsimp at *; omega)
            have := congrArg Fin.val (g.injective heq_mid); dsimp at this; omega
          · exact ⟨w, Fin.ext (by dsimp at *; omega)⟩
          · dsimp at h1; omega
        obtain ⟨w, hw⟩ := hnext_in
        have hprev_mod : (g ⟨3 * (q + 1) - 1, by omega⟩).1 % 3 ≠ 1 := by
          have hidx : (⟨3 * (q + 1) - 1, by omega⟩ : Fin (3 * N)) =
              ⟨3 * q + 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx, hm2]; dsimp; omega
        obtain ⟨_, h1, h2⟩ := hmid_lock w (3 * (q + 1)) (by omega) hw
          (Or.inr ⟨by omega, hprev_mod⟩)
        have hdiv : (g ⟨3 * (q + 1), by omega⟩).1 / 3 = w.1 := by rw [hw]; dsimp; omega
        refine ⟨by rw [hw]; dsimp; omega, ?_, ?_⟩
        · rw [h1]; exact Fin.ext (by dsimp; omega)
        · rw [h2]; exact Fin.ext (by dsimp; omega)
  let p_fn (q : Fin N) : Fin N :=
    ⟨(g ⟨3 * q.1, by have := q.2; omega⟩).1 / 3, by
      have := (g ⟨3 * q.1, by have := q.2; omega⟩).2; omega⟩
  have hp_inj : Function.Injective p_fn := fun q₁ q₂ h => by
    have hd : (g ⟨3 * q₁.1, by have := q₁.2; omega⟩).1 / 3 =
        (g ⟨3 * q₂.1, by have := q₂.2; omega⟩).1 / 3 := congrArg Fin.val h
    have hm1 := (hblock q₁.1 q₁.2).1; have hm2 := (hblock q₂.1 q₂.2).1
    have hg_eq : g ⟨3 * q₁.1, by have := q₁.2; omega⟩ =
        g ⟨3 * q₂.1, by have := q₂.2; omega⟩ := Fin.ext (by omega)
    have := congrArg Fin.val (g.injective hg_eq); dsimp at this
    exact Fin.ext (by omega)
  let p : Fin N ≃ Fin N := Equiv.ofBijective p_fn (Finite.injective_iff_bijective.mp hp_inj)
  refine ⟨p, ?_, ?_, fun r hr => ?_⟩
  · apply Fin.ext; change (g ⟨0, _⟩).1 / 3 = s.1; rw [hg0]; dsimp [sIn]; omega
  · apply Fin.ext
    have hb := (hblock (N - 1) (Nat.sub_lt hN Nat.zero_lt_one)).2.2
    have hidx : (⟨3 * (N - 1) + 2, by omega⟩ : Fin (3 * N)) = ⟨3 * N - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hgLast] at hb
    have hval := congrArg Fin.val hb; dsimp [tOut] at hval
    change (g ⟨3 * (N - 1), _⟩).1 / 3 = t.1; omega
  · have hb_r := hblock r (Nat.lt_of_succ_lt hr)
    have hadj_out := hg_step (3 * r + 2) (by omega)
    rw [hb_r.2.2] at hadj_out
    rcases split3Graph_adj.mp hadj_out with ⟨_, (⟨h1, _⟩ | ⟨h1, _⟩)⟩ |
      ⟨_, (⟨h1, _⟩ | ⟨h1, h2⟩)⟩ | ⟨u, w, _, hadj, (⟨h1, h2⟩ | ⟨h1, _⟩)⟩
    · dsimp at h1; omega
    · dsimp at h1; omega
    · dsimp at h1; omega
    · exfalso
      have heq_mid : g ⟨3 * r + 2 + 1, by omega⟩ = g ⟨3 * r + 1, by omega⟩ := by
        rw [hb_r.2.1]; exact Fin.ext (by dsimp at *; omega)
      have := congrArg Fin.val (g.injective heq_mid); dsimp at this; omega
    · have hu : u = p ⟨r, Nat.lt_of_succ_lt hr⟩ :=
        Fin.ext (by change u.1 = (g ⟨3 * r, _⟩).1 / 3; dsimp at h1; omega)
      have hw : w = p ⟨r + 1, hr⟩ := by
        apply Fin.ext; change w.1 = (g ⟨3 * (r + 1), _⟩).1 / 3
        have hidx : (⟨3 * r + 2 + 1, by omega⟩ : Fin (3 * N)) =
            ⟨3 * (r + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at h2; omega
      rwa [← hu, ← hw]
    · dsimp at h1; omega

/-!
### Section 5B: `MinimumKEdgeConnectedSubgraphWanted` `NP`-Completeness
-/

/-- Exact `atlas-lean` `MinimumKConnectedSubgraphInstance` representation `(n, edges, K, B)`. -/
abbrev MinimumKConnectedSubgraphInstance :=
  Nat × List (Nat × Nat) × Nat × Nat

/-- Underlying host simple graph of a `MinimumKConnectedSubgraphInstance`. -/
def minKGraph (i : MinimumKConnectedSubgraphInstance) : SimpleGraph (Fin i.1) :=
  edgeGraph i.1 i.2.1

/-- Decidable adjacency instance for `minKGraph i`. -/
instance instDecidableRelMinKGraphAdj (i : MinimumKConnectedSubgraphInstance) :
    DecidableRel (minKGraph i).Adj := by
  unfold minKGraph; infer_instance

/-- Exact `atlas-lean` `MinimumKConnectedSubgraphWellFormed` predicate. -/
def MinimumKConnectedSubgraphWellFormed (i : MinimumKConnectedSubgraphInstance) : Prop :=
  (i.2.1.Nodup ∧
    ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
  0 < i.2.2.1 ∧ i.2.2.1 ≤ i.1 ∧ 0 < i.2.2.2 ∧ i.2.2.2 ≤ i.2.1.length

/-- Exact `atlas-lean` `MinimumKEdgeConnectedSubgraphFeasible` predicate: existence of a spanning
subgraph `H ≤ minKGraph i` with `H.edgeSet.ncard ≤ B` that is `K`-edge-connected. -/
def MinimumKEdgeConnectedSubgraphFeasible (i : MinimumKConnectedSubgraphInstance) : Prop :=
  ∃ H : SimpleGraph (Fin i.1),
    H ≤ minKGraph i ∧ H.edgeSet.ncard ≤ i.2.2.2 ∧ H.IsEdgeConnected i.2.2.1

/-- Computable certificate for `MinimumKEdgeConnectedSubgraphFeasible`: a Boolean selection mask
over the input edge list `i.2.1`. -/
structure MinKEdgeConnCertificate (i : MinimumKConnectedSubgraphInstance) where
  -- Selected subset of `i.2.1` indices.
  keep : Fin i.2.1.length → Bool

/-- Selected subgraph on `Fin i.1` defined by `cert : MinKEdgeConnCertificate i`. -/
def certMinKSubgraph (i : MinimumKConnectedSubgraphInstance) (cert : MinKEdgeConnCertificate i) :
    SimpleGraph (Fin i.1) :=
  edgeGraph i.1 (((List.finRange i.2.1.length).filter cert.keep).map i.2.1.get)

/-- Decidable adjacency instance for `certMinKSubgraph i cert`. -/
instance instDecidableRelCertMinKSubgraphAdj (i : MinimumKConnectedSubgraphInstance)
    (cert : MinKEdgeConnCertificate i) : DecidableRel (certMinKSubgraph i cert).Adj := by
  unfold certMinKSubgraph; infer_instance

/-- Finite decidability of `G.IsEdgeConnected k` on `Fin n` via subsets `S : Finset (Sym2 (Fin n))`
of cardinality `< k`. -/
theorem isEdgeConnected_iff_finset {n k : Nat} (G : SimpleGraph (Fin n)) :
    G.IsEdgeConnected k ↔
      ∀ (S : Finset (Sym2 (Fin n))), S.card < k →
        ∀ u v : Fin n, (G.deleteEdges (↑S : Set (Sym2 (Fin n)))).Reachable u v := by
  constructor
  · intro h S hS u v
    apply h u v; rw [Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_lt.mpr hS
  · intro h u v s hs
    have hfin : s.Finite := Set.toFinite s
    let S : Finset (Sym2 (Fin n)) := hfin.toFinset
    have heq : (S : Set (Sym2 (Fin n))) = s := hfin.coe_toFinset
    rw [← heq] at hs ⊢; rw [Set.encard_coe_eq_coe_finsetCard] at hs
    exact h S (Nat.cast_lt.mp hs) u v

/-- Computable `t`-step iterated neighborhood closure in a decidable graph on `Fin n`. -/
def reachSteps {n : Nat} (adj : Fin n → Fin n → Bool) (u : Fin n) : Nat → Finset (Fin n)
  | 0 => {u}
  | t + 1 =>
      let prev := reachSteps adj u t
      prev ∪ Finset.univ.filter fun w => (prev.filter fun x => adj x w).Nonempty

/-- Membership in `reachSteps` characterizes reachability within `≤ n` steps. -/
theorem mem_reachSteps_iff_reachable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) :
    v ∈ reachSteps (fun x y => decide (G.Adj x y)) u n ↔ G.Reachable u v := by
  let adjB (x y : Fin n) : Bool := decide (G.Adj x y)
  have hmono_le : ∀ {a b}, a ≤ b → reachSteps adjB u a ⊆ reachSteps adjB u b := by
    intro a b hab; induction hab with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact ih.trans Finset.subset_union_left
  have hstep : ∀ t x y, x ∈ reachSteps adjB u t → G.Adj x y → y ∈ reachSteps adjB u (t + 1) := by
    intro t x y hx hxy; simp only [reachSteps, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr ⟨x, Finset.mem_filter.mpr ⟨hx, decide_eq_true hxy⟩⟩
  have hsound : ∀ t z, z ∈ reachSteps adjB u t → G.Reachable u z := by
    intro t; induction t with
    | zero => intro z hz; simp only [reachSteps, Finset.mem_singleton] at hz; subst hz; rfl
    | succ t ih =>
        intro z hz; simp only [reachSteps, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rcases hz with hz | ⟨x, hx⟩
        · exact ih z hz
        · obtain ⟨hx_in, hxz⟩ := Finset.mem_filter.mp hx
          exact (ih x hx_in).trans (SimpleGraph.Adj.reachable (of_decide_eq_true hxz))
  refine ⟨hsound n v, fun hr => ?_⟩
  obtain ⟨w, hw⟩ := hr.exists_isPath
  have hlen : w.length ≤ n := by
    have hcard : w.support.toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup hw.support_nodup, SimpleGraph.Walk.length_support,
        Fintype.card_fin] at hcard; omega
  have hwalk : ∀ {a b : Fin n} (p : G.Walk a b) (t : Nat),
      a ∈ reachSteps adjB u t → b ∈ reachSteps adjB u (t + p.length) := by
    intro a b p; induction p with
    | nil => intro t ha; simpa using ha
    | @cons a c b hac q ih =>
        intro t ha
        simpa [SimpleGraph.Walk.length_cons, Nat.add_assoc, Nat.add_comm 1] using
          ih (t + 1) (hstep t a c ha hac)
  exact hmono_le hlen (by simpa using hwalk w 0 (Finset.mem_singleton_self u))

/-- Decidable certificate verifier for `MinimumKEdgeConnectedSubgraphFeasible`. -/
def verifyMinKEdgeConnCertificate (i : MinimumKConnectedSubgraphInstance)
    (cert : MinKEdgeConnCertificate i) : Bool :=
  decide ((Finset.univ.filter fun idx : Fin i.2.1.length => cert.keep idx = true).card ≤ i.2.2.2) &&
  decide (∀ S : Finset (Sym2 (Fin i.1)), S.card < i.2.2.1 →
    ∀ u v : Fin i.1,
      v ∈ reachSteps (fun x y => decide ((certMinKSubgraph i cert).Adj x y ∧ s(x, y) ∉ S)) u i.1)

/-- **`MinimumKEdgeConnectedSubgraph` `NP` Certificate Verification Theorem:**
For every well-formed `MinimumKConnectedSubgraphInstance`, feasibility is equivalent to the
existence of a Boolean edge-selection mask `MinKEdgeConnCertificate i` accepted by
`verifyMinKEdgeConnCertificate`. -/
theorem minKEdgeConnFeasible_iff_exists_certificate {i : MinimumKConnectedSubgraphInstance}
    (hwf : MinimumKConnectedSubgraphWellFormed i) :
    MinimumKEdgeConnectedSubgraphFeasible i ↔
      ∃ cert : MinKEdgeConnCertificate i, verifyMinKEdgeConnCertificate i cert = true := by
  constructor
  · rintro ⟨H, hsub, hcard, hconn⟩
    classical
    let endA (idx : Fin i.2.1.length) : Fin i.1 :=
      ⟨(i.2.1.get idx).1, (hwf.1.2 _ (List.get_mem _ idx)).1⟩
    let endB (idx : Fin i.2.1.length) : Fin i.1 :=
      ⟨(i.2.1.get idx).2, (hwf.1.2 _ (List.get_mem _ idx)).2.1⟩
    let cert : MinKEdgeConnCertificate i := ⟨fun idx => decide (H.Adj (endA idx) (endB idx))⟩
    have hH_eq : certMinKSubgraph i cert = H := by
      ext u v; unfold certMinKSubgraph; rw [edgeGraph_adj]
      constructor
      · rintro ⟨_, hm | hm⟩
        · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hm
          rcases hm with ⟨idx, hk, hget⟩
          have hadj : H.Adj (endA idx) (endB idx) := of_decide_eq_true hk
          have hu : endA idx = u := Fin.ext (congrArg Prod.fst hget)
          have hv : endB idx = v := Fin.ext (congrArg Prod.snd hget)
          rwa [← hu, ← hv]
        · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hm
          rcases hm with ⟨idx, hk, hget⟩
          have hadj : H.Adj (endA idx) (endB idx) := of_decide_eq_true hk
          have hv : endA idx = v := Fin.ext (congrArg Prod.fst hget)
          have hu : endB idx = u := Fin.ext (congrArg Prod.snd hget)
          rw [← hu, ← hv]; exact hadj.symm
      · intro huv; refine ⟨H.ne_of_adj huv, ?_⟩
        rcases (edgeGraph_adj.mp (hsub huv)).2 with hm | hm
        · obtain ⟨idx, hget⟩ := List.mem_iff_get.mp hm
          left; simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
          refine ⟨idx, ?_, hget⟩
          dsimp [cert]; rw [decide_eq_true_eq]
          have hu : endA idx = u := Fin.ext (congrArg Prod.fst hget)
          have hv : endB idx = v := Fin.ext (congrArg Prod.snd hget)
          rwa [hu, hv]
        · obtain ⟨idx, hget⟩ := List.mem_iff_get.mp hm
          right; simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
          refine ⟨idx, ?_, hget⟩
          dsimp [cert]; rw [decide_eq_true_eq]
          have hv : endA idx = v := Fin.ext (congrArg Prod.fst hget)
          have hu : endB idx = u := Fin.ext (congrArg Prod.snd hget)
          rw [hv, hu]; exact huv.symm
    refine ⟨cert, ?_⟩
    simp only [verifyMinKEdgeConnCertificate, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · let toEdge (idx : Fin i.2.1.length) : Sym2 (Fin i.1) := s(endA idx, endB idx)
      have hinj_kept : Set.InjOn toEdge
          ↑(Finset.univ.filter fun idx : Fin i.2.1.length => cert.keep idx = true) := by
        intro a _ b _ hab
        rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (List.nodup_iff_injective_get.mp hwf.1.1)
            (Prod.ext (congrArg Fin.val h1) (congrArg Fin.val h2))
        · exfalso
          have hrev : ((i.2.1.get a).2, (i.2.1.get a).1) = i.2.1.get b :=
            Prod.ext (congrArg Fin.val h2) (congrArg Fin.val h1)
          have hnot := (hwf.1.2 (i.2.1.get a) (List.get_mem _ a)).2.2.2
          rw [hrev] at hnot; exact hnot (List.get_mem _ b)
      have himg_sub : (Finset.univ.filter fun idx => cert.keep idx = true).image toEdge ⊆
          H.edgeFinset := by
        intro e he; obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact of_decide_eq_true hidx
      have hle1 : (Finset.univ.filter fun idx => cert.keep idx = true).card ≤ H.edgeFinset.card := by
        rw [← Finset.card_image_of_injOn hinj_kept]; exact Finset.card_le_card himg_sub
      have hncard : H.edgeSet.ncard = H.edgeFinset.card := by
        rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
      omega
    · intro S hS u v
      simp_rw [hH_eq]
      have hdel : (fun x y : Fin i.1 => decide (H.Adj x y ∧ s(x, y) ∉ S)) =
          (fun x y : Fin i.1 =>
            decide ((H.deleteEdges (↑S : Set (Sym2 (Fin i.1)))).Adj x y)) := by
        funext x y; simp [SimpleGraph.deleteEdges_adj]
      rw [hdel, mem_reachSteps_iff_reachable]; exact (isEdgeConnected_iff_finset H).mp hconn S hS u v
  · rintro ⟨cert, hver⟩
    simp only [verifyMinKEdgeConnCertificate, Bool.and_eq_true, decide_eq_true_eq] at hver
    rcases hver with ⟨hcard_kept, hreach_all⟩
    let keptIdx := (List.finRange i.2.1.length).filter cert.keep
    let keptList := keptIdx.map i.2.1.get
    let H := certMinKSubgraph i cert
    refine ⟨H, ?_, ?_, ?_⟩
    · intro u v huv; unfold H certMinKSubgraph at huv; unfold minKGraph
      rw [edgeGraph_adj] at huv ⊢; refine ⟨huv.1, huv.2.imp ?_ ?_⟩ <;> {
        intro hm; simp only [List.mem_map] at hm
        rcases hm with ⟨idx, _, hget⟩; rw [← hget]; exact List.get_mem _ idx
      }
    · have hvalid : ∀ e ∈ keptList, e.1 < i.1 ∧ e.2 < i.1 := by
        intro e he; simp only [keptList, List.mem_map] at he
        rcases he with ⟨idx, _, rfl⟩
        exact ⟨(hwf.1.2 _ (List.get_mem _ idx)).1, (hwf.1.2 _ (List.get_mem _ idx)).2.1⟩
      have hnd_idx : keptIdx.Nodup := (List.nodup_finRange _).filter _
      have hset_eq : keptIdx.toFinset =
          Finset.univ.filter fun idx : Fin i.2.1.length => cert.keep idx = true := by
        ext idx; simp [keptIdx]
      have hlen_eq : keptList.length =
          (Finset.univ.filter fun idx : Fin i.2.1.length => cert.keep idx = true).card := by
        rw [List.length_map, ← List.toFinset_card_of_nodup hnd_idx, hset_eq]
      exact (edgeGraph_edgeSet_ncard_le i.1 keptList hvalid).trans (by omega)
    · rw [isEdgeConnected_iff_finset]
      intro S hS u v
      have h := hreach_all S hS u v
      have hdel : (fun x y : Fin i.1 => decide (H.Adj x y ∧ s(x, y) ∉ S)) =
          (fun x y : Fin i.1 =>
            decide ((H.deleteEdges (↑S : Set (Sym2 (Fin i.1)))).Adj x y)) := by
        funext x y; simp [SimpleGraph.deleteEdges_adj]
      rw [hdel] at h; exact (mem_reachSteps_iff_reachable _ u v).mp h

/-- Polynomial-time reduction from `3-SAT` to `MinimumKConnectedSubgraphInstance` (`K = 2`,
`B = 3 * sipserNumVerts φ`), adding the single return edge `(0, 5) = (3 * s, 3 * t + 2)` to
`split3EdgeList`. -/
def reduce3SATToMinKEdgeConn (φ : GJ78StrongNP.Formula3SAT) :
    MinimumKConnectedSubgraphInstance :=
  let N := sipserNumVerts φ
  (3 * N, (0, 5) :: split3EdgeList N (sipserAdjBool φ), 2, 3 * N)

/-- `reduce3SATToMinKEdgeConn φ` is well-formed and polynomial-sized (`≤ 1 + 2 * N + N^2` edges). -/
theorem reduce3SATToMinKEdgeConn_wellFormed_and_poly (φ : GJ78StrongNP.Formula3SAT) :
    MinimumKConnectedSubgraphWellFormed (reduce3SATToMinKEdgeConn φ) ∧
    (reduce3SATToMinKEdgeConn φ).1 = 3 * sipserNumVerts φ ∧
    (reduce3SATToMinKEdgeConn φ).2.1.length ≤
      1 + 2 * sipserNumVerts φ + (sipserNumVerts φ) ^ 2 := by
  let N := sipserNumVerts φ
  have hN2 : 2 ≤ N := by unfold N sipserNumVerts; omega
  have hwf_sp := split3EdgeList_wf N (sipserAdjBool φ)
  have harc := split3ArcPairs_nodup_and_mem N (sipserAdjBool φ)
  have h05_not : (0, 5) ∉ split3EdgeList N (sipserAdjBool φ) := by
    intro hmem
    simp only [split3EdgeList, split3IntInMid, split3IntMidOut, split3ExtEdges, List.mem_append,
      List.mem_map] at hmem
    rcases hmem with (⟨v, _, h⟩ | ⟨v, _, h⟩) | ⟨⟨u, w⟩, hp, h⟩
    · have := Prod.mk.inj h; omega
    · have := Prod.mk.inj h; omega
    · obtain ⟨_, hadj⟩ := (harc.2 (u, w)).mp hp
      dsimp [normEdgePair] at h; split_ifs at h
      · rcases Prod.mk.inj h with ⟨h1, _⟩; omega
      · rcases Prod.mk.inj h with ⟨h1, _⟩
        have hw : w = sipserSource φ := Fin.ext (by dsimp [sipserSource]; omega)
        subst hw; rw [(sipser_source_sink_deg φ).1 u] at hadj; cases hadj
  have h50_not : (5, 0) ∉ (0, 5) :: split3EdgeList N (sipserAdjBool φ) := by
    simp only [List.mem_cons, Prod.mk.injEq, OfNat.ofNat_ne_zero, false_and, false_or]
    intro hm; have := (hwf_sp.2 (5, 0) hm).1; dsimp at this; omega
  have hlen_lb : 3 * N ≤ ((0, 5) :: split3EdgeList N (sipserAdjBool φ)).length := by
    simp only [List.length_cons, split3EdgeList, List.length_append, split3IntInMid,
      split3IntMidOut, split3ExtEdges, List.length_map, List.length_finRange]
    by_cases hn0 : φ.numVars = 0
    · have hk0 : φ.clauses.length = 0 := by
        cases hcl : φ.clauses with
        | nil => rfl
        | cons c _ => have := c.l1.var.2; omega
      have hN_eq : N = 2 := by unfold N sipserNumVerts; rw [hk0]; simp [hn0]
      have hmem_arc : (sipserSource φ, sipserSink φ) ∈ split3ArcPairs N (sipserAdjBool φ) := by
        rw [harc.2]; refine ⟨?_, ?_⟩
        · intro h; have := congrArg Fin.val h; dsimp [sipserSource, sipserSink] at this; omega
        · simp only [sipserAdjBool, decide_eq_true_eq]; exact Or.inl ⟨hn0, rfl, rfl⟩
      have hpos : 1 ≤ (split3ArcPairs N (sipserAdjBool φ)).length :=
        List.length_pos_of_mem hmem_arc
      omega
    · let arcPair (q : Fin φ.numVars × Fin (3 * φ.clauses.length + 2) × Bool) :
          Fin (sipserNumVerts φ) × Fin (sipserNumVerts φ) :=
        if q.2.2 then
          (sipserRowV φ q.1 q.2.1.1 (by have := q.2.1.2; omega),
           sipserRowV φ q.1 (q.2.1.1 + 1) (by have := q.2.1.2; omega))
        else
          (sipserRowV φ q.1 (q.2.1.1 + 1) (by have := q.2.1.2; omega),
           sipserRowV φ q.1 q.2.1.1 (by have := q.2.1.2; omega))
      let dom : Finset (Fin φ.numVars × Fin (3 * φ.clauses.length + 2) × Bool) := Finset.univ
      have harc_inj : Function.Injective arcPair := by
        intro ⟨i₁, r₁, b₁⟩ ⟨i₂, r₂, b₂⟩ h
        cases b₁ <;> cases b₂ <;> dsimp [arcPair] at h <;> rcases Prod.mk.inj h with ⟨h1, h2⟩
        · obtain ⟨hi, hr⟩ := sipserRowV_inj h2
          exact Prod.ext hi (Prod.ext (Fin.ext hr) rfl)
        · obtain ⟨_, hr1⟩ := sipserRowV_inj h1; obtain ⟨_, hr2⟩ := sipserRowV_inj h2; omega
        · obtain ⟨_, hr1⟩ := sipserRowV_inj h1; obtain ⟨_, hr2⟩ := sipserRowV_inj h2; omega
        · obtain ⟨hi, hr⟩ := sipserRowV_inj h1
          exact Prod.ext hi (Prod.ext (Fin.ext hr) rfl)
      have harc_mem : ∀ q ∈ dom, arcPair q ∈ (split3ArcPairs N (sipserAdjBool φ)).toFinset := by
        intro ⟨i, r, b⟩ _; rw [List.mem_toFinset, harc.2]
        cases b <;> dsimp [arcPair]
        · refine ⟨fun h => by have := (sipserRowV_inj h).2; omega, ?_⟩
          simp only [sipserAdjBool, decide_eq_true_eq]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, r, Or.inr ⟨rfl, rfl⟩⟩))))
        · refine ⟨fun h => by have := (sipserRowV_inj h).2; omega, ?_⟩
          simp only [sipserAdjBool, decide_eq_true_eq]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, r, Or.inl ⟨rfl, rfl⟩⟩))))
      have hcard_le : dom.card ≤ (split3ArcPairs N (sipserAdjBool φ)).length := by
        rw [← List.toFinset_card_of_nodup harc.1, ← Finset.card_image_of_injective dom harc_inj]
        exact Finset.card_le_card (Finset.image_subset_iff.mpr harc_mem)
      have hdom_card : dom.card = φ.numVars * (3 * φ.clauses.length + 2) * 2 := by
        simp [dom, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_assoc]
      have hN_def : N = 2 + φ.numVars * (3 * φ.clauses.length + 3) + φ.clauses.length := rfl
      have hn_pos : 1 ≤ φ.numVars := Nat.pos_of_ne_zero hn0
      have hmul : φ.numVars * (3 * φ.clauses.length + 3) + (3 * φ.clauses.length + 1) ≤
          φ.numVars * (3 * φ.clauses.length + 2) * 2 := by
        have : 1 * (3 * φ.clauses.length + 1) ≤ φ.numVars * (3 * φ.clauses.length + 1) :=
          Nat.mul_le_mul_right _ hn_pos
        nlinarith
      omega
  have hlen_ub : (reduce3SATToMinKEdgeConn φ).2.1.length ≤ 1 + 2 * N + N ^ 2 := by
    simp only [reduce3SATToMinKEdgeConn, List.length_cons, split3EdgeList, List.length_append,
      split3IntInMid, split3IntMidOut, split3ExtEdges, List.length_map, List.length_finRange]
    have harc_ub : (split3ArcPairs N (sipserAdjBool φ)).length ≤ N * N := by
      calc (split3ArcPairs N (sipserAdjBool φ)).length
        _ ≤ ((List.finRange N).flatMap fun u => (List.finRange N).map fun w => (u, w)).length :=
          List.length_filter_le _ _
        _ = N * N := by simp [List.length_flatMap]
    nlinarith
  refine ⟨⟨⟨List.nodup_cons.mpr ⟨h05_not, hwf_sp.1⟩, ?_⟩,
    by dsimp [reduce3SATToMinKEdgeConn]; omega,
    by dsimp [reduce3SATToMinKEdgeConn]; omega,
    by dsimp [reduce3SATToMinKEdgeConn]; omega, hlen_lb⟩, rfl, hlen_ub⟩
  intro e he; simp only [reduce3SATToMinKEdgeConn, List.mem_cons] at he
  rcases he with rfl | he
  · exact ⟨by dsimp [reduce3SATToMinKEdgeConn]; omega,
           by dsimp [reduce3SATToMinKEdgeConn]; omega,
           by decide, h50_not⟩
  · obtain ⟨h1, h2, hnot⟩ := hwf_sp.2 e he
    refine ⟨by dsimp [reduce3SATToMinKEdgeConn]; omega, h2, by omega, ?_⟩
    simp only [reduce3SATToMinKEdgeConn, List.mem_cons]
    rintro (h05 | hm)
    · rcases Prod.mk.inj h05 with ⟨he2, he1⟩; omega
    · exact hnot hm

/-- **Exact Correctness of `3-SAT → MinimumKEdgeConnectedSubgraph`
(`satisfiable3SAT_iff_minKEdgeConnFeasible`):**
`φ` is satisfiable if and only if `reduce3SATToMinKEdgeConn φ` admits a `2`-edge-connected
spanning subgraph with at most `3 * sipserNumVerts φ` edges. -/
theorem satisfiable3SAT_iff_minKEdgeConnFeasible (φ : GJ78StrongNP.Formula3SAT) :
    GJ78StrongNP.Satisfiable3SAT φ ↔
      MinimumKEdgeConnectedSubgraphFeasible (reduce3SATToMinKEdgeConn φ) := by
  rw [satisfiable3SAT_iff_sipserDirHamPath]
  dsimp [MinimumKEdgeConnectedSubgraphFeasible, minKGraph, reduce3SATToMinKEdgeConn]
  let N := sipserNumVerts φ
  have hN : 0 < N := by unfold N sipserNumVerts; omega
  have hN2 : 2 ≤ N := by unfold N sipserNumVerts; omega
  let s0 : Fin (3 * N) := ⟨0, by omega⟩
  let t5 : Fin (3 * N) := ⟨5, by omega⟩
  constructor
  · rintro ⟨p, hp0, hpLast, hpStep⟩
    let T := (0, 5) :: split3PathSublist (sipserAdjBool φ) p
    let H := edgeGraph (3 * N) T
    have hprops := split3PathSublist_props hN (sipserAdjBool φ) p hpStep
    have hp3_0 : split3Perm p ⟨0, by omega⟩ = s0 := by
      apply Fin.ext; dsimp [split3Perm, s0]
      have h0 : (⟨0 / 3, by omega⟩ : Fin N) = ⟨0, hN⟩ := Fin.ext rfl
      rw [h0, hp0]; dsimp [sipserSource]
    have hp3_last : split3Perm p ⟨3 * N - 1, by omega⟩ = t5 := by
      apply Fin.ext; dsimp [split3Perm, t5]
      have hmod : (3 * N - 1) % 3 = 2 := by omega
      have hfin : (⟨(3 * N - 1) / 3, by omega⟩ : Fin N) =
          ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
      rw [hfin, hpLast, hmod]; dsimp [sipserSink]
    have hT_sub : T.Sublist ((0, 5) :: split3EdgeList N (sipserAdjBool φ)) :=
      List.Sublist.cons_cons (0, 5) hprops.1
    have hH_sub : H ≤ edgeGraph (3 * N) ((0, 5) :: split3EdgeList N (sipserAdjBool φ)) := by
      intro u v huv; unfold H at huv; rw [edgeGraph_adj] at huv ⊢
      exact ⟨huv.1, huv.2.imp (fun h => hT_sub.subset h) (fun h => hT_sub.subset h)⟩
    have hT_len : T.length = 3 * N := by
      change ((0, 5) :: split3PathSublist (sipserAdjBool φ) p).length = 3 * N
      rw [List.length_cons, hprops.2.2.1]; omega
    have hH_card : H.edgeSet.ncard ≤ 3 * N := by
      have hwf_inst := (reduce3SATToMinKEdgeConn_wellFormed_and_poly φ).1
      have hvalid : ∀ e ∈ T, e.1 < 3 * N ∧ e.2 < 3 * N := fun e he =>
        ⟨(hwf_inst.1.2 e (hT_sub.subset he)).1, (hwf_inst.1.2 e (hT_sub.subset he)).2.1⟩
      exact (edgeGraph_edgeSet_ncard_le (3 * N) T hvalid).trans hT_len.le
    have hH_conn2 : H.IsEdgeConnected 2 := by
      let base := (List.finRange (3 * N)).map (split3Perm p)
      let vs := base ++ [s0]
      have hbase_ne : base ≠ [] := by
        intro h; have := congrArg List.length h; simp [base] at this; omega
      have hvs_ne : vs ≠ [] := by simp [vs]
      have hbase_chain : base.IsChain H.Adj := by
        rw [List.isChain_iff_getElem]; intro m hm
        have hlen : base.length = 3 * N := by simp [base]
        have hm_lt : m + 1 < 3 * N := by omega
        have hg1 : base[m]'(by omega) = split3Perm p ⟨m, by omega⟩ := by simp [base]
        have hg2 : base[m + 1]'hm = split3Perm p ⟨m + 1, hm_lt⟩ := by simp [base]
        rw [hg1, hg2]
        have hadj0 : (edgeGraph (3 * N) (split3PathSublist (sipserAdjBool φ) p)).Adj
            (split3Perm p ⟨m, by omega⟩) (split3Perm p ⟨m + 1, hm_lt⟩) := by
          rw [hprops.2.2.2.2]; exact ⟨⟨m, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
        rw [edgeGraph_adj] at hadj0 ⊢
        exact ⟨hadj0.1, hadj0.2.imp (List.mem_cons_of_mem (0, 5)) (List.mem_cons_of_mem (0, 5))⟩
      have hbase_last : base.getLast hbase_ne = t5 := by
        rw [List.getLast_eq_getElem]
        have hlen : base.length = 3 * N := by simp [base]
        have hg : base[base.length - 1] = split3Perm p ⟨3 * N - 1, by omega⟩ := by simp [base, hlen]
        rw [hg, hp3_last]
      have hadj_t5_s0 : H.Adj t5 s0 := by
        rw [edgeGraph_adj]
        refine ⟨fun h => by have := congrArg Fin.val h; dsimp [s0, t5] at this; omega, ?_⟩
        right; exact List.mem_cons_self
      have hvs_chain : vs.IsChain H.Adj := by
        refine isChain_append_link hbase_ne (List.cons_ne_nil s0 []) hbase_chain
          (List.IsChain.singleton s0) ?_
        rw [hbase_last]; exact hadj_t5_s0
      have hvs_head : vs.head hvs_ne = s0 := by
        have hget0 : vs[0]'(List.length_pos_iff.mpr hvs_ne) = split3Perm p ⟨0, by omega⟩ := by
          have : 0 < base.length := by simp [base]; omega
          rw [List.getElem_append_left this]; simp [base]
        rw [List.head_eq_getElem, hget0, hp3_0]
      have hvs_last : vs.getLast hvs_ne = s0 := by simp [vs]
      let wCyc : H.Walk s0 s0 := (walkOfChain vs hvs_ne hvs_chain).copy hvs_head hvs_last
      have hw_sup : wCyc.support = vs := by
        dsimp [wCyc]; rw [SimpleGraph.Walk.support_copy, support_walkOfChain]
      let cycEdge (r : Fin (3 * N)) : Sym2 (Fin (3 * N)) :=
        s(split3Perm p r, split3Perm p ⟨(r.1 + 1) % (3 * N), Nat.mod_lt _ (by omega)⟩)
      have hcyc_inj : Function.Injective cycEdge := by
        intro r₁ r₂ heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact (split3Perm p).injective h1
        · exfalso
          have e1 := congrArg Fin.val ((split3Perm p).injective h1)
          have e2 := congrArg Fin.val ((split3Perm p).injective h2)
          have hr1 := r₁.2; have hr2 := r₂.2
          dsimp at e1 e2
          by_cases h1lt : r₁.1 + 1 < 3 * N <;> by_cases h2lt : r₂.1 + 1 < 3 * N
          · rw [Nat.mod_eq_of_lt h2lt] at e1; rw [Nat.mod_eq_of_lt h1lt] at e2; omega
          · have hm2 : (r₂.1 + 1) % (3 * N) = 0 := by
              rw [show r₂.1 + 1 = 3 * N by omega, Nat.mod_self]
            rw [hm2] at e1; rw [Nat.mod_eq_of_lt h1lt] at e2; omega
          · have hm1 : (r₁.1 + 1) % (3 * N) = 0 := by
              rw [show r₁.1 + 1 = 3 * N by omega, Nat.mod_self]
            rw [Nat.mod_eq_of_lt h2lt] at e1; rw [hm1] at e2; omega
          · have hm2 : (r₂.1 + 1) % (3 * N) = 0 := by
              rw [show r₂.1 + 1 = 3 * N by omega, Nat.mod_self]
            rw [hm2] at e1; omega
      have hw_edges : wCyc.edges = (List.finRange (3 * N)).map cycEdge := by
        rw [walk_edges_eq_zip_support, hw_sup]; apply List.ext_getElem
        · have hlen_vs : vs.length = 3 * N + 1 := by simp [vs, base]
          simp [hlen_vs]
        · intro m hm1 hm2
          have hm_lt : m < 3 * N := by simp at hm2; exact hm2
          have hget_m : vs[m]'(by simp [vs, base]; omega) = split3Perm p ⟨m, hm_lt⟩ := by
            have : m < base.length := by simp [base]; exact hm_lt
            rw [List.getElem_append_left this]; simp [base]
          have hget_m1 : vs[m + 1]'(by simp [vs, base]; omega) =
              split3Perm p ⟨(m + 1) % (3 * N), Nat.mod_lt _ (by omega)⟩ := by
            by_cases hlast : m + 1 < 3 * N
            · have : m + 1 < base.length := by simp [base]; exact hlast
              rw [List.getElem_append_left this]
              have hmod : (m + 1) % (3 * N) = m + 1 := Nat.mod_eq_of_lt hlast
              simp [base, hmod]
            · have hm_eq : m + 1 = 3 * N := by omega
              have hge : base.length ≤ m + 1 := by simp [base]; omega
              rw [List.getElem_append_right hge]
              have hidx0 : m + 1 - base.length = 0 := by simp [base]; omega
              have hmod0 : (m + 1) % (3 * N) = 0 := by rw [hm_eq, Nat.mod_self]
              simp only [hidx0, List.getElem_cons_zero, hmod0]; exact hp3_0.symm
          simp only [List.getElem_map, List.getElem_zip, List.getElem_tail, List.getElem_finRange]
          rw [hget_m, hget_m1]; rfl
      have hw_trail : wCyc.IsTrail := by
        rw [SimpleGraph.Walk.isTrail_def, hw_edges]; exact (List.nodup_finRange _).map hcyc_inj
      have hmem_sup : ∀ x : Fin (3 * N), x ∈ wCyc.support := by
        intro x; rw [hw_sup]; apply List.mem_append_left
        simp only [base, List.mem_map, List.mem_finRange, true_and]
        exact ⟨(split3Perm p).symm x, (split3Perm p).apply_symm_apply x⟩
      intro u v; exact hw_trail.isEdgeReachable_two (hmem_sup u) (hmem_sup v)
    exact ⟨H, hH_sub, hH_card, hH_conn2⟩
  · rintro ⟨H_cyc, hsub, hcard, hconn2⟩
    classical
    have : Nontrivial (Fin (3 * N)) :=
      ⟨⟨s0, t5, fun h => by have := congrArg Fin.val h; dsimp [s0, t5] at this; omega⟩⟩
    have : Nonempty (Fin (3 * N)) := ⟨s0⟩
    have hdeg_ge : ∀ x : Fin (3 * N), 2 ≤ H_cyc.degree x := fun x => hconn2.le_degree
    have hncard : H_cyc.edgeSet.ncard = H_cyc.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    have hsum_le : ∑ x : Fin (3 * N), H_cyc.degree x ≤ ∑ _x : Fin (3 * N), 2 := by
      rw [H_cyc.sum_degrees_eq_twice_card_edges, ← hncard]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
    have hsum_ge : ∑ _x : Fin (3 * N), 2 ≤ ∑ x : Fin (3 * N), H_cyc.degree x :=
      Finset.sum_le_sum fun x _ => hdeg_ge x
    have hdeg_eq : ∀ x : Fin (3 * N), H_cyc.degree x = 2 := fun x =>
      ((Finset.sum_eq_sum_iff_of_le fun y _ => hdeg_ge y).mp
        (le_antisymm hsum_ge hsum_le) x (Finset.mem_univ x)).symm
    let H := H_cyc.deleteEdges ({s(s0, t5)} : Set (Sym2 (Fin (3 * N))))
    have hH_sub : H ≤ split3Graph N (sipserAdjBool φ) := by
      intro u v huv
      have huv' : H_cyc.Adj u v ∧ s(u, v) ∉ ({s(s0, t5)} : Set (Sym2 (Fin (3 * N)))) := by
        simpa [H, SimpleGraph.deleteEdges_adj] using huv
      rcases huv' with ⟨huv_cyc, hne_05⟩
      rw [Set.mem_singleton_iff] at hne_05
      have hmin := (edgeGraph_adj.mp (hsub huv_cyc))
      unfold split3Graph; rw [edgeGraph_adj]
      refine ⟨hmin.1, ?_⟩
      rcases hmin.2 with hleft | hright
      · rcases List.mem_cons.mp hleft with h05 | hm
        · exfalso; apply hne_05; rcases Prod.mk.inj h05 with ⟨hu, hv⟩
          rw [show u = s0 from Fin.ext hu, show v = t5 from Fin.ext hv]
        · exact Or.inl hm
      · rcases List.mem_cons.mp hright with h05 | hm
        · exfalso; apply hne_05; rcases Prod.mk.inj h05 with ⟨hv, hu⟩
          rw [show u = t5 from Fin.ext hu, show v = s0 from Fin.ext hv, Sym2.eq_swap]
        · exact Or.inr hm
    have hH_conn : H.Connected := ⟨(SimpleGraph.isEdgeConnected_two.mp hconn2) s(s0, t5)⟩
    have hH_deg : ∀ x : Fin (3 * N), H.degree x ≤ 2 := fun x =>
      (H.degree_le_of_le (SimpleGraph.deleteEdges_le _)).trans (hdeg_eq x).le
    have hst_ne : sipserSource φ ≠ sipserSink φ := fun h => by
      have := congrArg Fin.val h; dsimp [sipserSource, sipserSink] at this; omega
    exact dirHamPath_of_split3_deg2_connected hN hst_ne
      (sipser_source_sink_deg φ).1 (sipser_source_sink_deg φ).2 hH_sub hH_conn hH_deg

end PNP.IterativeRoundingSndpAndKEcssCore
