/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ChvatalGomoryRankCore
import PNP.QuantumPinskerSDPEntropyCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Rothvoß Matching Polytope `LP-EF` Lower Bound, `CG`-Rank `1`, & Common-Information Bottleneck

This module formalizes the polyhedral, combinatorial, and information-theoretic theory separating
the polynomial-time tractability and Chvátal–Gomory rank `1` of Edmonds's perfect matching
polytope `PM(K_{2n})` from its exponential linear-programming extended-formulation complexity
`xc(PM(K_{2n})) = 2 ^ Ω(n)`, following Thomas Rothvoß (*STOC '14*,
`doi:10.1145/2591796.2591834`; *J. ACM* '17, `doi:10.1145/3127497`), Gábor Braun and Sebastian
Pokutta (*SODA '15*, `doi:10.1137/1.9781611973730.57`), and Makrand Sinha (`arXiv:1711.10145`):

1. **Perfect Matchings on `K_{2n}`, Odd-Cut Parity, & Polynomial-Time Witnessing (`Section 1`):**
   - Models perfect matchings `PerfMatching n` as fixed-point-free involutions on `Fin (2 * n)`
     with executable verifier `verifyMatchingCert`, canonical linear-time matching witness
     `canonicalMatching n`, and Tutte–Berge odd-component obstruction soundness
     (`tutte_odd_component_obstruction`).
   - Proves unconditionally (`perfMatching_odd_cut_parity`) that for every odd vertex subset
     `U : Finset (Fin (2 * n))` (`Odd U.card`) and every `M : PerfMatching n`, the cut size
     `matchCutCount U M` is odd and at least `1`, making Edmonds's blossom slack
     `matchingSlack U M = matchCutCount U M - 1` a nonnegative even integer bounded by `n`.

2. **Exact Chvátal–Gomory Rank `= 1` for `PM(K_{2n})` (`Section 2`):**
   - Wires the fractional degree relaxation `fracMatchingSystem n : PolySystem (edgeCount2 n)`
     directly into `PNP.ChvatalGomoryRankCore.CGClosure` and `CGPolytope`.
   - Proves unconditionally (`blossomInnerIneq_in_cgClosure_one`, `blossomCutIneq_in_cgClosure_one`,
     `cgPolytope_one_satisfies_all_blossom_cuts`) that **every** Edmonds odd-set inequality lies in
     the first Chvátal–Gomory closure `CGClosure 1 (fracMatchingSystem n)`.
   - Exhibits the explicit half-integral two-triangles point `twoTrianglesHalf` on `K_6`, proving
     `FracSol (fracMatchingSystem 3) twoTrianglesHalf` while `¬ CGPolytope 1 (fracMatchingSystem 3)
     twoTrianglesHalf` (`fracMatchingSystem_cgRank_eq_one_K6`), establishing exact `CG`-rank `1`.

3. **Yannakakis Factorization, Fiorini–Rothvoß Hyperplane Separation, & `K_6` Fooling Bound
   (`Section 3`):**
   - Formalizes nonnegative factorizations (`NonnegMatFactor`), PSD factorizations (`PSDMatFactor`),
     the inclusion `xc_PSD <= xc` (`nonnegMatFactor_to_psdMatFactor`), and polyhedral extended
     formulations (`PolyhedralEF`), proving Yannakakis's theorem
     (`polyhedralEF_yields_nonnegMatFactor`) and the fooling-set bound
     (`nonnegMatFactor_ge_foolingSet`).
   - Proves unconditionally (`fiorini_rothvoss_hyperplane_separation`) the Fiorini–Rothvoß
     hyperplane separation bound `⟨W, S⟩ ≤ k * M_max * α` via exact threshold convex decomposition
     of normalized rank-1 factors into zero-free combinatorial rectangles.
   - Verifies by `decide` a concrete size-`10` fooling set inside the `K_6` odd-set matching slack
     matrix (`k6_matching_slack_fooling_ten`), forcing `10 ≤ k` for every nonnegative factorization
     and LP extended formulation of `PM(K_6)`.

4. **Common Information, Pseudocube Entropy, Rothvoß `Q_3`-vs-`Q_k` Hyperplane, Braun–Pokutta /
   Sinha Approximation Bounds, & Open `xc_{PSD}(PM(K_{2n}))` Boundary (`Section 4`):**
   - Bridges `PNP.QuantumPinskerSDPEntropyCore` (`klDiv`, `classical_pinsker_ineq`, `mutualInfo`,
     `mutualInfo_le_log_card`) to prove the Wyner common-information rank bottleneck
     (`nonnegMatFactor_commonInfo_le_log_rank`: `I(X; Y) ≤ log k`) and Boolean pseudocube
     subadditivity and Pinsker coordinate bias bounds (`pseudocube_entropy_subadditivity`,
     `pseudocube_pinsker_bias_bound`).
   - Constructs Rothvoß's explicit separating hyperplane weight matrix `rothvossWeightMatrix`
     comparing `Q_3` (`|M ∩ δ(U)| = 3`) against `Q_k` (`|M ∩ δ(U)| = k`), proves unconditionally
     that `Q_1, Q_3, Q_k` are nonempty and `1 ≤ ⟨W, S_{PM(K_{2n})}⟩` for every odd `k ≥ 401`
     (`rothvoss_hyperplane_inner_prod_ge_one`), and derives `2 ^ (δ * n) / n ≤ r` from
     `RothvossRectInequality n rCut k δ` (`rothvoss_matching_ef_exp_lb`), plus the Braun–Pokutta
     (*SODA '15*) / Sinha (`arXiv:1711.10145`) `(1 + ε)`-approximation lower-bound transfer
     (`braun_pokutta_sinha_approx_matching_ef_lb`).
   - Explicitly isolates the open SDP extended-formulation frontier `OpenMatchingPSDEFPoly`:
     **no** superpolynomial lower bound on `xc_{PSD}(PM(K_{2n}))` is claimed or proved here, as
     the semidefinite extension complexity of the matching polytope remains open.

## Scope & Literature Attribution

- Thomas Rothvoß, *The matching polytope has exponential extension complexity*, *STOC '14*,
  `doi:10.1145/2591796.2591834`, and *J. ACM* 64(6):41, 2017, `doi:10.1145/3127497`.
- Gábor Braun and Sebastian Pokutta, *The matching polytope does not admit fully-polynomial size
  relaxation schemes*, *SODA '15*, `doi:10.1137/1.9781611973730.57`.
- Makrand Sinha, *Lower bounds for approximating the matching polytope*, `arXiv:1711.10145`.
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`ExtendedFormulation/*` and `EdgeCSP/Blossom/*`).
- Scope note: `blossomCutIneq_in_cgClosure_one`, `fracMatchingSystem_cgRank_eq_one_K6`,
  `polyhedralEF_yields_nonnegMatFactor`, `fiorini_rothvoss_hyperplane_separation`,
  `k6_matching_slack_fooling_ten`, `nonnegMatFactor_commonInfo_le_log_rank`,
  `pseudocube_entropy_subadditivity`, and `rothvoss_hyperplane_inner_prod_ge_one` are proved
  unconditionally; the asymptotic `2 ^ Ω(n)` matching bound `rothvoss_matching_ef_exp_lb` and
  the `(1 + ε)`-approximation bound isolate Rothvoß's switching rectangle inequality
  (`RothvossRectInequality`) and Sinha's lopsided corruption bound (`SinhaApproxCorruptionBound`)
  as explicit structured hypotheses.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RothvossMatchingPolytopeEFLBCore

open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation (CPLineq ceilDiv)
open PNP.ChvatalGomoryRankCore
open PNP.QuantumPinskerSDPEntropyCore

/-! ## Section 1: Complete Graph `K_{2n}`, Perfect Matchings, & Odd-Cut Parity -/

/-- Ordered list of all undirected edges `(u, v)` (`u.val < v.val`) of the complete graph
`K_{2n}`. -/
def edgeList2 (n : Nat) : List (Fin (2 * n) × Fin (2 * n)) :=
  (List.finRange (2 * n)).flatMap fun u =>
    ((List.finRange (2 * n)).filter fun v => decide (u.val < v.val)).map fun v => (u, v)

/-- Number of undirected edges in `K_{2n}`. -/
def edgeCount2 (n : Nat) : Nat :=
  (edgeList2 n).length

/-- Endpoints `(u, v)` (with `u.val < v.val`) of edge index `e : Fin (edgeCount2 n)`. -/
def edgeEndpoints (n : Nat) (e : Fin (edgeCount2 n)) : Fin (2 * n) × Fin (2 * n) :=
  (edgeList2 n).get e

/-- Every edge `(u, v)` returned by `edgeEndpoints n e` satisfies `u.val < v.val`. -/
theorem edgeEndpoints_lt (n : Nat) (e : Fin (edgeCount2 n)) :
    (edgeEndpoints n e).1.val < (edgeEndpoints n e).2.val := by
  have hmem : edgeEndpoints n e ∈ edgeList2 n := List.get_mem (edgeList2 n) e
  simp only [edgeList2, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq] at hmem
  obtain ⟨u, v, hlt, heq⟩ := hmem
  rw [← heq]
  exact hlt

/-- Every edge `(u, v)` of `K_{2n}` has distinct endpoints `u ≠ v`. -/
theorem edgeEndpoints_ne (n : Nat) (e : Fin (edgeCount2 n)) :
    (edgeEndpoints n e).1 ≠ (edgeEndpoints n e).2 := by
  intro h
  have hlt := edgeEndpoints_lt n e
  rw [h] at hlt
  omega

/-- Decidable incidence test checking whether vertex `v` is an endpoint of edge `e`. -/
def edgeIncident (n : Nat) (v : Fin (2 * n)) (e : Fin (edgeCount2 n)) : Bool :=
  let p := edgeEndpoints n e
  (p.1 == v) || (p.2 == v)

/-- Decidable test checking whether edge `e` lies strictly inside vertex subset `U`. -/
def edgeInside (n : Nat) (U : Finset (Fin (2 * n))) (e : Fin (edgeCount2 n)) : Bool :=
  let p := edgeEndpoints n e
  decide (p.1 ∈ U ∧ p.2 ∈ U)

/-- Decidable test checking whether edge `e` crosses the cut `δ(U)`. -/
def edgeCrosses (n : Nat) (U : Finset (Fin (2 * n))) (e : Fin (edgeCount2 n)) : Bool :=
  let p := edgeEndpoints n e
  decide ((p.1 ∈ U ∧ p.2 ∉ U) ∨ (p.1 ∉ U ∧ p.2 ∈ U))

/-- Exact incidence-count identity for any subset `U` and edge `e`:
`|{v ∈ U : v ∈ e}| = 2 * 1_{e ∈ E(U)} + 1_{e ∈ δ(U)}`. -/
theorem edge_incidence_sum_eq (n : Nat) (U : Finset (Fin (2 * n))) (e : Fin (edgeCount2 n)) :
    (U.sum fun v => if edgeIncident n v e then (1 : Int) else 0) =
      (if edgeInside n U e then (2 : Int) else 0) +
      (if edgeCrosses n U e then (1 : Int) else 0) := by
  let p := edgeEndpoints n e
  have hne : p.1 ≠ p.2 := edgeEndpoints_ne n e
  have hfilt : (U.sum fun v => if edgeIncident n v e then (1 : Int) else 0) =
      (if p.1 ∈ U then (1 : Int) else 0) + (if p.2 ∈ U then (1 : Int) else 0) := by
    have hsplit : ∀ v : Fin (2 * n),
        (if edgeIncident n v e then (1 : Int) else 0) =
          (if v = p.1 then (1 : Int) else 0) + (if v = p.2 then (1 : Int) else 0) := by
      intro v
      dsimp only [edgeIncident, p]
      by_cases h1 : v = (edgeEndpoints n e).1
      · subst h1
        have h2 : (edgeEndpoints n e).1 ≠ (edgeEndpoints n e).2 := hne
        simp [h2, eq_comm]
      · by_cases h2 : v = (edgeEndpoints n e).2
        · subst h2
          simp [h1, eq_comm]
        · have hb1 : ((edgeEndpoints n e).1 == v) = false :=
            decide_eq_false (fun h => h1 h.symm)
          have hb2 : ((edgeEndpoints n e).2 == v) = false :=
            decide_eq_false (fun h => h2 h.symm)
          simp [hb1, hb2, h1, h2]
    rw [Finset.sum_congr rfl (fun v _ => hsplit v), Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  rw [hfilt]
  dsimp only [edgeInside, edgeCrosses, p]
  by_cases h1 : (edgeEndpoints n e).1 ∈ U <;> by_cases h2 : (edgeEndpoints n e).2 ∈ U <;>
    simp [h1, h2]

/-- A perfect matching of `K_{2n}` represented as a fixed-point-free involution on `Fin (2 * n)`. -/
structure PerfMatching (n : Nat) where
  -- Involution sending each vertex to its matched partner.
  partner : Fin (2 * n) → Fin (2 * n)
  -- Involution law: `partner (partner v) = v`.
  invol : ∀ v, partner (partner v) = v
  -- Fixed-point-free law: no vertex is matched to itself.
  no_fix : ∀ v, partner v ≠ v

/-- Decidable equality on `PerfMatching n` via pointwise equality on `Fin (2 * n)`. -/
instance (n : Nat) : DecidableEq (PerfMatching n) := fun M₁ M₂ =>
  if h : ∀ v : Fin (2 * n), M₁.partner v = M₂.partner v then
    isTrue (by
      cases M₁; cases M₂
      congr 1
      funext v
      exact h v)
  else
    isFalse (fun heq => h (fun v => by rw [heq]))

-- Finite enumeration of all perfect matchings on `K_{2n}` via embedding into
-- `Fin (2 * n) → Fin (2 * n)`.
noncomputable instance (n : Nat) : Fintype (PerfMatching n) :=
  Fintype.ofInjective (fun M : PerfMatching n => M.partner) (fun M₁ M₂ h => by
    cases M₁; cases M₂; cases h; rfl)

/-- Decidable polynomial-time verifier checking that a map `f : Fin (2 * n) → Fin (2 * n)` is a
valid perfect matching of `K_{2n}`. -/
def verifyMatchingCert (n : Nat) (f : Fin (2 * n) → Fin (2 * n)) : Bool :=
  (List.finRange (2 * n)).all fun v => (f (f v) == v) && (f v != v)

/-- Soundness and completeness of `verifyMatchingCert`: `verifyMatchingCert n f = true` iff `f`
defines a valid `PerfMatching n`. -/
theorem verifyMatchingCert_iff (n : Nat) (f : Fin (2 * n) → Fin (2 * n)) :
    verifyMatchingCert n f = true ↔ (∀ v, f (f v) = v) ∧ (∀ v, f v ≠ v) := by
  unfold verifyMatchingCert
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · intro h
    exact ⟨fun v => (h v (List.mem_finRange v)).1, fun v => (h v (List.mem_finRange v)).2⟩
  · intro ⟨h1, h2⟩ v _
    exact ⟨h1 v, h2 v⟩

/-- Canonical `O(n)`-computable perfect matching of `K_{2n}` pairing `2k ↔ 2k + 1`. -/
def canonicalMatching (n : Nat) : PerfMatching n where
  partner v :=
    if h : v.val % 2 = 0 then ⟨v.val + 1, by omega⟩
    else ⟨v.val - 1, by omega⟩
  invol v := by
    apply Fin.ext
    by_cases h : v.val % 2 = 0
    · simp only [h, ↓reduceDIte]
      have h1 : (v.val + 1) % 2 ≠ 0 := by omega
      simp only [h1, ↓reduceDIte]
      omega
    · simp only [h, ↓reduceDIte]
      have h1 : (v.val - 1) % 2 = 0 := by omega
      simp only [h1, ↓reduceDIte]
      omega
  no_fix v := by
    intro heq
    have hval := congrArg Fin.val heq
    by_cases h : v.val % 2 = 0
    · simp only [h, ↓reduceDIte] at hval; omega
    · simp only [h, ↓reduceDIte] at hval; omega

/-- `verifyMatchingCert` accepts `canonicalMatching n` for every `n`. -/
theorem verifyMatchingCert_canonical (n : Nat) :
    verifyMatchingCert n (canonicalMatching n).partner = true :=
  (verifyMatchingCert_iff n _).mpr ⟨(canonicalMatching n).invol, (canonicalMatching n).no_fix⟩

/-- Number of edges of perfect matching `M` crossing the cut `δ(U)`: equals the number of vertices
`u ∈ U` whose partner lies outside `U`. -/
def matchCutCount {n : Nat} (U : Finset (Fin (2 * n))) (M : PerfMatching n) : Nat :=
  (U.filter fun u => M.partner u ∉ U).card

/-- Number of vertices of `U` whose matched partner also lies inside `U`. -/
def matchInnerVertCount {n : Nat} (U : Finset (Fin (2 * n))) (M : PerfMatching n) : Nat :=
  (U.filter fun u => M.partner u ∈ U).card

/-- Any finite set `S` admitting a fixed-point-free involution has even cardinality. -/
theorem card_even_of_fpf_involution {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → α) (hmem : ∀ x ∈ S, f x ∈ S) (hinvol : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
      by_cases hneS : S.Nonempty
      · obtain ⟨a, ha⟩ := hneS
        have hfa : f a ∈ S := hmem a ha
        have hnea : f a ≠ a := hne a ha
        let S' : Finset α := (S.erase a).erase (f a)
        have hcardS' : S'.card + 2 = S.card := by
          have h1 : f a ∈ S.erase a := Finset.mem_erase.mpr ⟨hnea, hfa⟩
          have hc1 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
          have hc2 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one h1
          omega
        have hmem' : ∀ x ∈ S', f x ∈ S' := by
          intro x hx
          have hx1 := Finset.mem_erase.mp hx
          have hx2 := Finset.mem_erase.mp hx1.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hx2.2⟩⟩
          · intro hfx
            have := congrArg f hfx
            rw [hinvol x hx2.2, hinvol a ha] at this
            exact hx2.1 this
          · intro hfx
            have := congrArg f hfx
            rw [hinvol x hx2.2] at this
            exact hx1.1 this
        have hsub : S' ⊆ S :=
          Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        have hev' : Even S'.card :=
          ih S'.card (by omega) S' hmem' (fun x hx => hinvol x (hsub hx))
            (fun x hx => hne x (hsub hx)) rfl
        rcases hev' with ⟨m, hm⟩
        exact ⟨m + 1, by omega⟩
      · rw [← hn, Finset.not_nonempty_iff_eq_empty.mp hneS, Finset.card_empty]
        exact ⟨0, rfl⟩

-- Helper: `card (S.filter p) + card (S.filter (¬ p)) = S.card`.
private theorem card_filter_add_card_filter_not {α : Type*} [DecidableEq α] (S : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (S.filter p).card + (S.filter fun x => ¬ p x).card = S.card := by
  have h := Finset.sum_filter_add_sum_filter_not S p (fun _ => (1 : Nat))
  simpa using h

/-- The set of internally matched vertices of `U` has even cardinality. -/
theorem matchInnerVertCount_even {n : Nat} (U : Finset (Fin (2 * n))) (M : PerfMatching n) :
    Even (matchInnerVertCount U M) := by
  apply card_even_of_fpf_involution (U.filter fun u => M.partner u ∈ U) M.partner
  · intro x hx
    have hxf := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxf.2, by rw [M.invol x]; exact hxf.1⟩
  · intro x _; exact M.invol x
  · intro x _; exact M.no_fix x

/-- Exact partition identity `matchCutCount U M + matchInnerVertCount U M = U.card`. -/
theorem matchCutCount_add_inner {n : Nat} (U : Finset (Fin (2 * n))) (M : PerfMatching n) :
    matchCutCount U M + matchInnerVertCount U M = U.card := by
  unfold matchCutCount matchInnerVertCount
  rw [Nat.add_comm]
  exact card_filter_add_card_filter_not U (fun u => M.partner u ∈ U)

/-- **Odd-Cut Parity Theorem (`perfMatching_odd_cut_parity`):**
for every odd subset `U : Finset (Fin (2 * n))` (`Odd U.card`) and every perfect matching
`M : PerfMatching n`, the number of cut edges `matchCutCount U M` is odd and at least `1`. -/
theorem perfMatching_odd_cut_parity {n : Nat} {U : Finset (Fin (2 * n))} (hodd : Odd U.card)
    (M : PerfMatching n) :
    Odd (matchCutCount U M) ∧ 1 ≤ matchCutCount U M := by
  rcases hodd with ⟨k, hk⟩
  rcases matchInnerVertCount_even U M with ⟨m, hm⟩
  have hsum := matchCutCount_add_inner U M
  have hcut : matchCutCount U M = 2 * (k - m) + 1 := by omega
  exact ⟨⟨k - m, hcut⟩, by omega⟩

/-- Edmonds's odd-set blossom slack `S(U, M) = |M ∩ δ(U)| - 1` as an integer. -/
def matchingSlack {n : Nat} (U : Finset (Fin (2 * n))) (M : PerfMatching n) : Int :=
  (matchCutCount U M : Int) - 1

/-- For every odd subset `U` and every perfect matching `M`, `matchingSlack U M` is nonnegative,
even, and bounded above by `U.card - 1` and by `n`. -/
theorem matchingSlack_nonneg_even_le {n : Nat} {U : Finset (Fin (2 * n))} (hodd : Odd U.card)
    (M : PerfMatching n) :
    0 ≤ matchingSlack U M ∧
    (∃ q : Nat, matchingSlack U M = 2 * (q : Int)) ∧
    matchingSlack U M ≤ (U.card : Int) - 1 ∧
    matchingSlack U M ≤ (n : Int) := by
  obtain ⟨⟨q, hq⟩, hge1⟩ := perfMatching_odd_cut_parity hodd M
  have hcut_le_U : matchCutCount U M ≤ U.card := by
    have := matchCutCount_add_inner U M; omega
  have hcut_le_compl : matchCutCount U M ≤ (Finset.univ \ U).card := by
    have hinj : ∀ a ∈ U.filter (fun u => M.partner u ∉ U),
        ∀ b ∈ U.filter (fun u => M.partner u ∉ U), M.partner a = M.partner b → a = b := by
      intro a _ b _ hab
      have := congrArg M.partner hab
      rwa [M.invol, M.invol] at this
    have hmap : ∀ a ∈ U.filter (fun u => M.partner u ∉ U), M.partner a ∈ Finset.univ \ U := by
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
    exact Finset.card_le_card_of_injOn M.partner hmap hinj
  have hcard_tot : U.card + (Finset.univ \ U).card = 2 * n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  refine ⟨?_, ⟨q, ?_⟩, ?_, ?_⟩
  · unfold matchingSlack; omega
  · unfold matchingSlack; omega
  · unfold matchingSlack; omega
  · unfold matchingSlack; omega

/-- **Tutte–Berge Odd-Component Obstruction Soundness (`tutte_odd_component_obstruction`):**
if a graph `G` on `Fin (2 * n)` (given by adjacency `adj`) admits a separator `S` and a list of
`k > S.card` pairwise-disjoint odd vertex sets `Cs` with no edges from any `C ∈ Cs` outside
`C ∪ S`, then `G` has NO perfect matching. -/
theorem tutte_odd_component_obstruction {n : Nat} (adj : Fin (2 * n) → Fin (2 * n) → Prop)
    (S : Finset (Fin (2 * n))) (Cs : List (Finset (Fin (2 * n))))
    (hodd : ∀ C ∈ Cs, Odd C.card)
    (hpw : Cs.Pairwise Disjoint)
    (hisol : ∀ C ∈ Cs, ∀ u ∈ C, ∀ v, adj u v → v ∈ C ∨ v ∈ S)
    (hgt : S.card < Cs.length) :
    ¬ ∃ M : PerfMatching n, ∀ u, adj u (M.partner u) := by
  rintro ⟨M, hMadj⟩
  have hex : ∀ C ∈ Cs, ∃ s ∈ S, M.partner s ∈ C := by
    intro C hC
    obtain ⟨_, hge1⟩ := perfMatching_odd_cut_parity (hodd C hC) M
    have hne : (C.filter fun u => M.partner u ∉ C).Nonempty :=
      Finset.card_pos.mp (by unfold matchCutCount at hge1; omega)
    obtain ⟨u, hu⟩ := hne
    obtain ⟨huC, hpuNotC⟩ := Finset.mem_filter.mp hu
    rcases hisol C hC u huC (M.partner u) (hMadj u) with hInC | hInS
    · exact False.elim (hpuNotC hInC)
    · exact ⟨M.partner u, hInS, by rw [M.invol u]; exact huC⟩
  have hle : ∀ (L : List (Finset (Fin (2 * n)))) (T : Finset (Fin (2 * n))),
      L.Pairwise Disjoint → (∀ C ∈ L, ∃ s ∈ T, M.partner s ∈ C) → L.length ≤ T.card := by
    intro L
    induction L with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons C rest ih =>
        intro T hpwL hexL
        rw [List.pairwise_cons] at hpwL
        obtain ⟨s, hsT, hpsC⟩ := hexL C List.mem_cons_self
        have hrest : ∀ D ∈ rest, ∃ t ∈ T.erase s, M.partner t ∈ D := by
          intro D hD
          obtain ⟨t, htT, hptD⟩ := hexL D (List.mem_cons_of_mem C hD)
          have hne_ts : t ≠ s := by
            intro heq
            subst heq
            exact Finset.disjoint_left.mp (hpwL.1 D hD) hpsC hptD
          exact ⟨t, Finset.mem_erase.mpr ⟨hne_ts, htT⟩, hptD⟩
        have hsub := ih (T.erase s) hpwL.2 hrest
        have hcard := Finset.card_erase_add_one hsT
        simp only [List.length_cons]
        omega
  have hbound := hle Cs S hpw hex
  omega

/-! ## Section 2: Exact Chvátal–Gomory Rank `= 1` for `PM(K_{2n})` (`CGClosure 1`) -/

/-- Degree lower-bound inequality `∑_{e ∈ δ(v)} x_e ≥ 1` for vertex `v` of `K_{2n}`. -/
def degLowerIneq (n : Nat) (v : Fin (2 * n)) : CPLineq (edgeCount2 n) :=
  ⟨fun e => if edgeIncident n v e then 1 else 0, 1⟩

/-- Degree upper-bound inequality `∑_{e ∈ δ(v)} (-x_e) ≥ -1` (i.e. `∑_{e ∈ δ(v)} x_e ≤ 1`) for
vertex `v` of `K_{2n}`. -/
def degUpperIneq (n : Nat) (v : Fin (2 * n)) : CPLineq (edgeCount2 n) :=
  ⟨fun e => if edgeIncident n v e then -1 else 0, -1⟩

/-- Fractional perfect-matching degree relaxation `fracMatchingSystem n` on `K_{2n}`:
`x_e ∈ [0, 1]` (via `ConicClosure`) together with `∑_{e ∈ δ(v)} x_e = 1` for all `v`. -/
def fracMatchingSystem (n : Nat) : PolySystem (edgeCount2 n) :=
  (List.finRange (2 * n)).map (degLowerIneq n) ++ (List.finRange (2 * n)).map (degUpperIneq n)

/-- Edmonds's odd-set blossom inequality in inner-edge form: `∑_{e ∈ E(U)} (-x_e) ≥ -k`, i.e.,
`∑_{e ∈ E(U)} x_e ≤ k` for `|U| = 2 * k + 1`. -/
def blossomInnerIneq (n : Nat) (U : Finset (Fin (2 * n))) (k : Nat) : CPLineq (edgeCount2 n) :=
  ⟨fun e => if edgeInside n U e then -1 else 0, -(k : Int)⟩

/-- Edmonds's odd-set blossom inequality in cut form: `∑_{e ∈ δ(U)} x_e ≥ 1`. -/
def blossomCutIneq (n : Nat) (U : Finset (Fin (2 * n))) : CPLineq (edgeCount2 n) :=
  ⟨fun e => if edgeCrosses n U e then 1 else 0, 1⟩

-- Helper: folding `CPLineq.add` over a list yields an inequality in `CGClosure r P` whenever
-- `CGClosure r P (CPLineq.zero m)` holds and every summand lies in `CGClosure r P`.
private theorem cgClosure_foldr_add {m r : Nat} {P : PolySystem m} {α : Type*}
    (hz : CGClosure r P (CPLineq.zero m)) (L : List α) (f : α → CPLineq m)
    (hmem : ∀ a ∈ L, CGClosure r P (f a)) :
    CGClosure r P (L.foldr (fun a acc => (f a).add acc) (CPLineq.zero m)) := by
  induction L with
  | nil => exact hz
  | cons a rest ih =>
      dsimp only [List.foldr_cons]
      exact cgClosure_add (hmem a List.mem_cons_self)
        (ih fun b hb => hmem b (List.mem_cons_of_mem a hb))

-- Helper: coefficient of `L.foldr (fun a acc => (f a).add acc) (.zero m)` equals list sum.
private theorem foldr_add_coeffs {m : Nat} {α : Type*} (L : List α) (f : α → CPLineq m)
    (e : Fin m) :
    (L.foldr (fun a acc => (f a).add acc) (CPLineq.zero m)).coeffs e =
      (L.map fun a => (f a).coeffs e).sum := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
      rw [List.foldr_cons, List.map_cons, List.sum_cons, ← ih]
      rfl

-- Helper: RHS of `L.foldr (fun a acc => (f a).add acc) (.zero m)` equals list sum.
private theorem foldr_add_rhs {m : Nat} {α : Type*} (L : List α) (f : α → CPLineq m) :
    (L.foldr (fun a acc => (f a).add acc) (CPLineq.zero m)).rhs =
      (L.map fun a => (f a).rhs).sum := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
      rw [List.foldr_cons, List.map_cons, List.sum_cons, ← ih]
      rfl

-- Helper: summing `f` over `U.toList` equals `U.sum f`.
private theorem finset_toList_map_sum {α : Type*} [DecidableEq α] (U : Finset α) (f : α → Int) :
    (U.toList.map f).sum = U.sum f := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

-- Helper: `CPLineq.zero` lies in `CGClosure r (fracMatchingSystem n)` whenever `1 ≤ n`.
private theorem cgClosure_zero_fracMatching {n r : Nat} (hn : 1 ≤ n) :
    CGClosure r (fracMatchingSystem n) (CPLineq.zero (edgeCount2 n)) := by
  have hv : 0 < 2 * n := by omega
  have hmem : degLowerIneq n ⟨0, hv⟩ ∈ fracMatchingSystem n := by
    unfold fracMatchingSystem
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange _))
  have h0 : CGClosure 0 (fracMatchingSystem n) (degLowerIneq n ⟨0, hv⟩) :=
    ConicClosure.mem hmem
  have hr : CGClosure r (fracMatchingSystem n) (degLowerIneq n ⟨0, hv⟩) := by
    induction r with
    | zero => exact h0
    | succ r' ih => exact cgClosure_succ ih
  have hsc := cgClosure_scale 0 hr
  have heq : (degLowerIneq n ⟨0, hv⟩).scale 0 = CPLineq.zero (edgeCount2 n) := by
    apply CPLineq.ext
    · intro e; simp [CPLineq.scale, CPLineq.zero]
    · simp [CPLineq.scale, CPLineq.zero]
  rwa [heq] at hsc

-- Helper: exact `ceilDiv (-(2 * k + 1)) 2 = -k`.
private theorem ceilDiv_neg_odd_two (k : Nat) :
    ceilDiv (-((2 * k + 1 : Nat) : Int)) 2 = -(k : Int) := by
  unfold ceilDiv
  have h1 : -(-((2 * k + 1 : Nat) : Int)) = ((2 * k + 1 : Nat) : Int) := by omega
  rw [h1]
  have h2 : ((2 * k + 1 : Nat) : Int) / ((2 : Nat) : Int) = (k : Int) := by omega
  rw [h2]

/-- **Edmonds Blossom Inner-Edge Cut Has `CG`-Rank `≤ 1` (`blossomInnerIneq_in_cgClosure_one`):**
for every `n` and every odd vertex subset `U : Finset (Fin (2 * n))` with `U.card = 2 * k + 1`,
the odd-set inequality `∑_{e ∈ E(U)} (-x_e) ≥ -k` belongs to the first Chvátal–Gomory closure
`CGClosure 1 (fracMatchingSystem n)`. -/
theorem blossomInnerIneq_in_cgClosure_one (n : Nat) (U : Finset (Fin (2 * n))) (k : Nat)
    (hcard : U.card = 2 * k + 1) :
    CGClosure 1 (fracMatchingSystem n) (blossomInnerIneq n U k) := by
  have hn : 1 ≤ n := by
    have hle : U.card ≤ 2 * n := by
      have := Finset.card_le_univ U
      rwa [Fintype.card_fin] at this
    omega
  have hz0 : CGClosure 0 (fracMatchingSystem n) (CPLineq.zero (edgeCount2 n)) :=
    cgClosure_zero_fracMatching hn
  -- Sum `degUpperIneq n v` over `v ∈ U.toList`:
  let degSum := U.toList.foldr (fun v acc => (degUpperIneq n v).add acc)
    (CPLineq.zero (edgeCount2 n))
  have hdegSum : CGClosure 0 (fracMatchingSystem n) degSum := by
    refine cgClosure_foldr_add hz0 U.toList (degUpperIneq n) fun v _ => ?_
    refine ConicClosure.mem ?_
    unfold fracMatchingSystem
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange v))
  -- Add `boxNonneg e` for every edge `e` crossing `δ(U)`:
  let cutEdges := (List.finRange (edgeCount2 n)).filter (fun e => edgeCrosses n U e)
  let boxSum := cutEdges.foldr (fun e acc => (boxNonneg e).add acc)
    (CPLineq.zero (edgeCount2 n))
  have hboxSum : CGClosure 0 (fracMatchingSystem n) boxSum :=
    cgClosure_foldr_add hz0 cutEdges boxNonneg (fun e _ => cgClosure_axiomNonneg 0 _ e)
  let preDiv := degSum.add boxSum
  have hpreDiv : CGClosure 0 (fracMatchingSystem n) preDiv := cgClosure_add hdegSum hboxSum
  have hpreDiv_coeffs : ∀ e : Fin (edgeCount2 n),
      preDiv.coeffs e = if edgeInside n U e then (-2 : Int) else 0 := by
    intro e
    change degSum.coeffs e + boxSum.coeffs e = _
    dsimp only [degSum, boxSum]
    rw [foldr_add_coeffs, foldr_add_coeffs, finset_toList_map_sum]
    have hdeg_eq : (U.sum fun v => (degUpperIneq n v).coeffs e) =
        -(U.sum fun v => if edgeIncident n v e then (1 : Int) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [degUpperIneq]
      split_ifs <;> rfl
    have hbox_eq : (cutEdges.map fun e' => (boxNonneg e').coeffs e).sum =
        if edgeCrosses n U e then (1 : Int) else 0 := by
      have hnd : cutEdges.Nodup := (List.nodup_finRange _).filter _
      have hsum_single : ∀ (L : List (Fin (edgeCount2 n))), L.Nodup →
          (L.map fun e' => (boxNonneg e').coeffs e).sum = if e ∈ L then (1 : Int) else 0 := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons x xs ih =>
            intro hnd'
            obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd'
            simp only [List.map_cons, List.sum_cons, ih hxs_nd, List.mem_cons]
            dsimp only [boxNonneg]
            by_cases heq : e = x
            · subst heq
              simp [hx_nin]
            · have hbf : (e == x) = false := decide_eq_false heq
              simp [hbf, heq]
      rw [hsum_single cutEdges hnd]
      have hmem_iff : e ∈ cutEdges ↔ edgeCrosses n U e = true := by
        dsimp only [cutEdges]
        simp [List.mem_filter, List.mem_finRange]
      by_cases hc : edgeCrosses n U e = true
      · simp [hc, hmem_iff.mpr hc]
      · have hnot : e ∉ cutEdges := fun hm => hc (hmem_iff.mp hm)
        simp [hc, hnot]
    rw [hdeg_eq, edge_incidence_sum_eq n U e, hbox_eq]
    by_cases hi : edgeInside n U e = true <;> by_cases hc : edgeCrosses n U e = true <;>
      simp [hi, hc]
  have hpreDiv_rhs : preDiv.rhs = -((2 * k + 1 : Nat) : Int) := by
    change degSum.rhs + boxSum.rhs = _
    dsimp only [degSum, boxSum]
    rw [foldr_add_rhs, foldr_add_rhs, finset_toList_map_sum]
    have h1 : (U.sum fun v => (degUpperIneq n v).rhs) = -(U.card : Int) := by
      simp [degUpperIneq]
    have h2 : (cutEdges.map fun e => (boxNonneg e).rhs).sum = 0 := by
      have : ∀ L : List (Fin (edgeCount2 n)), (L.map fun e => (boxNonneg e).rhs).sum = 0 := by
        intro L; induction L with | nil => rfl | cons _ _ ih => simp [boxNonneg, ih]
      exact this cutEdges
    rw [h1, h2, hcard]
    omega
  have hdiv2 : ∀ e : Fin (edgeCount2 n), preDiv.coeffs e % (2 : Int) = 0 := by
    intro e
    rw [hpreDiv_coeffs e]
    split_ifs <;> decide
  have hcg1 : CGClosure 1 (fracMatchingSystem n) (preDiv.div 2) :=
    cgClosure_div 2 (by decide) hdiv2 hpreDiv
  have heq : preDiv.div 2 = blossomInnerIneq n U k := by
    apply CPLineq.ext
    · intro e
      dsimp only [CPLineq.div, blossomInnerIneq]
      rw [hpreDiv_coeffs e]
      split_ifs <;> decide
    · dsimp only [CPLineq.div, blossomInnerIneq]
      rw [hpreDiv_rhs]
      exact ceilDiv_neg_odd_two k
  rwa [heq] at hcg1

/-- **Edmonds Blossom Cut Inequality Has `CG`-Rank `≤ 1` (`blossomCutIneq_in_cgClosure_one`):**
for every odd subset `U : Finset (Fin (2 * n))` (`Odd U.card`), the cut inequality
`∑_{e ∈ δ(U)} x_e ≥ 1` lies directly in `CGClosure 1 (fracMatchingSystem n)`. -/
theorem blossomCutIneq_in_cgClosure_one (n : Nat) (U : Finset (Fin (2 * n)))
    (hodd : Odd U.card) :
    CGClosure 1 (fracMatchingSystem n) (blossomCutIneq n U) := by
  rcases hodd with ⟨k, hk⟩
  have hn : 1 ≤ n := by
    have hle : U.card ≤ 2 * n := by
      have := Finset.card_le_univ U
      rwa [Fintype.card_fin] at this
    omega
  have hz1 : CGClosure 1 (fracMatchingSystem n) (CPLineq.zero (edgeCount2 n)) :=
    cgClosure_zero_fracMatching hn
  have hinner : CGClosure 1 (fracMatchingSystem n) (blossomInnerIneq n U k) :=
    blossomInnerIneq_in_cgClosure_one n U k hk
  let degLoSum := U.toList.foldr (fun v acc => (degLowerIneq n v).add acc)
    (CPLineq.zero (edgeCount2 n))
  have hdegLoSum : CGClosure 1 (fracMatchingSystem n) degLoSum := by
    refine cgClosure_foldr_add hz1 U.toList (degLowerIneq n) fun v _ => ?_
    refine cgClosure_succ (ConicClosure.mem ?_)
    unfold fracMatchingSystem
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange v))
  have hcomb := cgClosure_add hdegLoSum (cgClosure_scale 2 hinner)
  have heq : degLoSum.add ((blossomInnerIneq n U k).scale 2) = blossomCutIneq n U := by
    apply CPLineq.ext
    · intro e
      change degLoSum.coeffs e + ((blossomInnerIneq n U k).scale 2).coeffs e =
        (blossomCutIneq n U).coeffs e
      dsimp only [CPLineq.scale, degLoSum, blossomInnerIneq, blossomCutIneq]
      rw [foldr_add_coeffs, finset_toList_map_sum]
      have hdeg_eq : (U.sum fun v => (degLowerIneq n v).coeffs e) =
          U.sum fun v => if edgeIncident n v e then (1 : Int) else 0 := rfl
      rw [hdeg_eq, edge_incidence_sum_eq n U e]
      by_cases hi : edgeInside n U e = true <;> by_cases hc : edgeCrosses n U e = true <;>
        simp [hi, hc]
    · change degLoSum.rhs + ((blossomInnerIneq n U k).scale 2).rhs = (blossomCutIneq n U).rhs
      dsimp only [CPLineq.scale, degLoSum, blossomInnerIneq, blossomCutIneq]
      rw [foldr_add_rhs, finset_toList_map_sum]
      have h1 : (U.sum fun v => (degLowerIneq n v).rhs) = (U.card : Int) := by
        simp [degLowerIneq]
      rw [h1, hk]
      omega
  rwa [heq] at hcomb

/-- Every point `x ∈ CGPolytope 1 (fracMatchingSystem n)` satisfies every Edmonds odd-set
blossom cut inequality `∑_{e ∈ δ(U)} x_e ≥ 1`. -/
theorem cgPolytope_one_satisfies_all_blossom_cuts (n : Nat)
    {x : Fin (edgeCount2 n) → ℚ} (hx : CGPolytope 1 (fracMatchingSystem n) x)
    (U : Finset (Fin (2 * n))) (hodd : Odd U.card) :
    cpHoldsQ (blossomCutIneq n U) x :=
  hx.2 (blossomCutIneq n U) (blossomCutIneq_in_cgClosure_one n U hodd)

/-- Explicit triangle `{0, 1, 2}` in `K_6`. -/
def k6Tri012 : Finset (Fin 6) := {0, 1, 2}

/-- Explicit half-integral two-triangles fractional point on `K_6`: places `1/2` on the `6` edges
inside `{0, 1, 2}` and `{3, 4, 5}`, and `0` on the `9` edges crossing between them. -/
def twoTrianglesHalf : Fin (edgeCount2 3) → ℚ := fun e =>
  let p := edgeEndpoints 3 e
  if (p.1.val < 3 ∧ p.2.val < 3) ∨ (3 ≤ p.1.val ∧ 3 ≤ p.2.val) then (1 / 2 : ℚ) else 0

/-- Scaled (`× 2`) integer version of `twoTrianglesHalf` for fast `decide` verification. -/
def twoTrianglesInt2 (e : Fin (edgeCount2 3)) : Int :=
  let p := edgeEndpoints 3 e
  if (p.1.val < 3 ∧ p.2.val < 3) ∨ (3 ≤ p.1.val ∧ 3 ≤ p.2.val) then 1 else 0

/-- Decidable check verifying that `twoTrianglesInt2` sums to `2` on every vertex star `δ(v)` of
`K_6` and sums to `0` on the odd cut `δ({0, 1, 2})`. -/
theorem k6_twoTriangles_decide_check :
    (∀ v : Fin 6,
      (List.finRange (edgeCount2 3)).foldr
        (fun e acc => (if edgeIncident 3 v e then (1 : Int) else 0) * twoTrianglesInt2 e + acc)
        0 = 2) ∧
    (List.finRange (edgeCount2 3)).foldr
      (fun e acc => (if edgeCrosses 3 k6Tri012 e then (1 : Int) else 0) * twoTrianglesInt2 e + acc)
      0 = 0 := by
  decide

private theorem ratSum_eq_half_foldr (f : Fin (edgeCount2 3) → Int) :
    ratSum (List.finRange (edgeCount2 3)) (fun e => (f e : ℚ) * twoTrianglesHalf e) =
      (((List.finRange (edgeCount2 3)).foldr (fun e acc => f e * twoTrianglesInt2 e + acc) 0 : Int)
        : ℚ) / 2 := by
  have hgen : ∀ L : List (Fin (edgeCount2 3)),
      ratSum L (fun e => (f e : ℚ) * twoTrianglesHalf e) =
        ((L.foldr (fun e acc => f e * twoTrianglesInt2 e + acc) 0 : Int) : ℚ) / 2 := by
    intro L
    induction L with
    | nil => simp [ratSum]
    | cons e es ih =>
        simp only [ratSum_cons, List.foldr_cons, ih, Int.cast_add, Int.cast_mul, add_div]
        congr 1
        dsimp only [twoTrianglesHalf, twoTrianglesInt2]
        split_ifs <;> ring
  exact hgen (List.finRange (edgeCount2 3))

/-- **Exact `CG`-Rank `= 1` Separation on `K_6` (`fracMatchingSystem_cgRank_eq_one_K6`):**
1. Every Edmonds blossom inequality on `K_{2n}` lies in `CGClosure 1 (fracMatchingSystem n)`.
2. On `K_6`, `twoTrianglesHalf` belongs to `CGPolytope 0 (fracMatchingSystem 3) = FracSol`,
   yet has `cpLhsQ (blossomCutIneq 3 k6Tri012) twoTrianglesHalf = 0 < 1`, so
   `¬ CGPolytope 1 (fracMatchingSystem 3) twoTrianglesHalf`. -/
theorem fracMatchingSystem_cgRank_eq_one_K6 :
    CGPolytope 0 (fracMatchingSystem 3) twoTrianglesHalf ∧
    cpLhsQ (blossomCutIneq 3 k6Tri012) twoTrianglesHalf = 0 ∧
    ¬ CGPolytope 1 (fracMatchingSystem 3) twoTrianglesHalf := by
  have hunit : InUnitCube twoTrianglesHalf := by
    intro e
    dsimp only [twoTrianglesHalf]
    split_ifs <;> constructor <;> norm_num
  have hfrac : FracSol (fracMatchingSystem 3) twoTrianglesHalf := by
    refine ⟨hunit, fun l hl => ?_⟩
    unfold fracMatchingSystem at hl
    rcases List.mem_append.mp hl with hlo | hhi
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlo
      dsimp only [cpHoldsQ, cpLhsQ, degLowerIneq]
      rw [ratSum_eq_half_foldr (fun e => if edgeIncident 3 v e then 1 else 0),
        k6_twoTriangles_decide_check.1 v]
      norm_num
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hhi
      dsimp only [cpHoldsQ, cpLhsQ, degUpperIneq]
      have hneg : ratSum (List.finRange (edgeCount2 3))
          (fun e => ((if edgeIncident 3 v e then (-1 : Int) else 0 : Int) : ℚ) *
            twoTrianglesHalf e) =
          -ratSum (List.finRange (edgeCount2 3))
            (fun e => ((if edgeIncident 3 v e then (1 : Int) else 0 : Int) : ℚ) *
              twoTrianglesHalf e) := by
        have h1 : ∀ e : Fin (edgeCount2 3),
            ((if edgeIncident 3 v e then (-1 : Int) else 0 : Int) : ℚ) * twoTrianglesHalf e =
              (-1 : ℚ) * (((if edgeIncident 3 v e then (1 : Int) else 0 : Int) : ℚ) *
                twoTrianglesHalf e) := by
          intro e; split_ifs <;> ring
        rw [ratSum_congr (fun e _ => h1 e), ratSum_mul_left, neg_one_mul]
      rw [hneg, ratSum_eq_half_foldr (fun e => if edgeIncident 3 v e then 1 else 0),
        k6_twoTriangles_decide_check.1 v]
      norm_num
  have hcg0 : CGPolytope 0 (fracMatchingSystem 3) twoTrianglesHalf :=
    (cgPolytope_zero_iff_fracSol (fracMatchingSystem 3) twoTrianglesHalf).mpr hfrac
  have hcut0 : cpLhsQ (blossomCutIneq 3 k6Tri012) twoTrianglesHalf = 0 := by
    dsimp only [cpLhsQ, blossomCutIneq]
    rw [ratSum_eq_half_foldr (fun e => if edgeCrosses 3 k6Tri012 e then 1 else 0),
      k6_twoTriangles_decide_check.2]
    norm_num
  have hnot1 : ¬ CGPolytope 1 (fracMatchingSystem 3) twoTrianglesHalf := by
    intro h1
    have hodd : Odd k6Tri012.card := ⟨1, by decide⟩
    have hbl := cgPolytope_one_satisfies_all_blossom_cuts 3 h1 k6Tri012 hodd
    dsimp only [cpHoldsQ] at hbl
    rw [hcut0] at hbl
    dsimp only [blossomCutIneq] at hbl
    norm_num at hbl
  exact ⟨hcg0, hcut0, hnot1⟩

/-! ## Section 3: Yannakakis Factorization, Hyperplane Separation, & `K_6` Fooling Bound -/

/-- A rank-`k` nonnegative factorization (`M i j = ∑_t u i t * v j t`, `u, v ≥ 0`) of a real
matrix `M : Fin R → Fin C → ℝ`. -/
structure NonnegMatFactor {R C : Nat} (M : Fin R → Fin C → ℝ) (k : Nat) where
  -- Left nonnegative factor `u : Fin R → Fin k → ℝ`.
  u : Fin R → Fin k → ℝ
  -- Right nonnegative factor `v : Fin C → Fin k → ℝ`.
  v : Fin C → Fin k → ℝ
  -- Entrywise nonnegativity of `u`.
  u_nonneg : ∀ i t, 0 ≤ u i t
  -- Entrywise nonnegativity of `v`.
  v_nonneg : ∀ j t, 0 ≤ v j t
  -- Exact matrix factorization `M i j = ∑_t u i t * v j t`.
  factor : ∀ i j, M i j = Finset.univ.sum (fun t => u i t * v j t)

/-- A `d`-dimensional positive semidefinite (PSD) factorization (`M i j = ⟨A i, B j⟩`) of a real
matrix `M : Fin R → Fin C → ℝ`, corresponding to SDP extended-formulation size `xc_{PSD}`. -/
structure PSDMatFactor {R C : Nat} (M : Fin R → Fin C → ℝ) (d : Nat) where
  -- Left symmetric PSD factor matrices `A i : RMat d`.
  A : Fin R → RMat d
  -- Right symmetric PSD factor matrices `B j : RMat d`.
  B : Fin C → RMat d
  -- PSD certification for `A`.
  A_psd : ∀ i, IsPSDMat (A i)
  -- PSD certification for `B`.
  B_psd : ∀ j, IsPSDMat (B j)
  -- Exact inner-product factorization `M i j = Tr(A i * B j)`.
  factor : ∀ i j, M i j = matInner (A i) (B j)

/-- **LP-in-SDP Inclusion (`nonnegMatFactor_to_psdMatFactor`):**
every rank-`k` nonnegative (LP) factorization embeds diagonally into a `k`-dimensional PSD (SDP)
factorization, certifying `xc_{PSD}(P) ≤ xc(P)`. -/
def nonnegMatFactor_to_psdMatFactor {R C k : Nat} {M : Fin R → Fin C → ℝ}
    (F : NonnegMatFactor M k) : PSDMatFactor M k where
  A := fun i a b => if a = b then F.u i a else 0
  B := fun j a b => if a = b then F.v j a else 0
  A_psd := fun i => by
    constructor
    · intro a b
      by_cases h : a = b
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro x
      have hdiag : Finset.univ.sum (fun a => Finset.univ.sum (fun b =>
          x a * (if a = b then F.u i a else 0) * x b)) =
          Finset.univ.sum (fun a => F.u i a * (x a) ^ 2) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have ht : ∀ b : Fin k, x a * (if a = b then F.u i a else 0) * x b =
            if a = b then F.u i a * (x a) ^ 2 else 0 := fun b => by split_ifs <;> subst_vars <;> ring
        rw [Finset.sum_congr rfl (fun b _ => ht b)]
        simp
      rw [hdiag]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (F.u_nonneg i a) (sq_nonneg _)
  B_psd := fun j => by
    constructor
    · intro a b
      by_cases h : a = b
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro x
      have hdiag : Finset.univ.sum (fun a => Finset.univ.sum (fun b =>
          x a * (if a = b then F.v j a else 0) * x b)) =
          Finset.univ.sum (fun a => F.v j a * (x a) ^ 2) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have ht : ∀ b : Fin k, x a * (if a = b then F.v j a else 0) * x b =
            if a = b then F.v j a * (x a) ^ 2 else 0 := fun b => by split_ifs <;> subst_vars <;> ring
        rw [Finset.sum_congr rfl (fun b _ => ht b)]
        simp
      rw [hdiag]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (F.v_nonneg j a) (sq_nonneg _)
  factor := fun i j => by
    rw [F.factor i j]
    unfold matInner
    refine Finset.sum_congr rfl fun a _ => ?_
    have ht : ∀ b : Fin k,
        (if a = b then F.u i a else 0) * (if a = b then F.v j a else 0) =
          if a = b then F.u i a * F.v j a else 0 := fun b => by split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun b _ => ht b)]
    simp

/-- A polyhedral extended formulation of size `k` for a polytope in `ℝ^d` with `C` vertices `verts`
and `R` valid inequalities `(a_i · x ≤ b_i)`: consists of `k` linear lift inequalities
`A_t · x + B_t · y ≤ c_t`, lift coordinates `y_j` making every vertex `(verts j, y_j)` feasible,
and dual Farkas multipliers `lam i t ≥ 0` expressing every valid inequality `i` as a nonnegative
combination of the `k` lift inequalities (canceling the auxiliary `y`-variables). -/
structure PolyhedralEF {d R C : Nat} (a : Fin R → Fin d → ℝ) (b : Fin R → ℝ)
    (verts : Fin C → Fin d → ℝ) (k : Nat) where
  -- Number of auxiliary lifted variables `y ∈ ℝ^rAux`.
  rAux : Nat
  -- Lift constraint matrix on original variables `x`.
  liftA : Fin k → Fin d → ℝ
  -- Lift constraint matrix on auxiliary variables `y`.
  liftB : Fin k → Fin rAux → ℝ
  -- Lift right-hand side vector `c`.
  liftC : Fin k → ℝ
  -- Feasible lifted coordinates `y_j` for each vertex `verts j`.
  liftY : Fin C → Fin rAux → ℝ
  -- Feasibility of `(verts j, liftY j)` for every lift constraint `t`.
  lift_feas : ∀ j t,
    Finset.univ.sum (fun p => liftA t p * verts j p) +
      Finset.univ.sum (fun q => liftB t q * liftY j q) ≤ liftC t
  -- Nonnegative Farkas multipliers expressing each facet `i` from the `k` lift constraints.
  farkasLam : Fin R → Fin k → ℝ
  -- Nonnegativity of Farkas multipliers.
  farkasLam_nonneg : ∀ i t, 0 ≤ farkasLam i t
  -- Exact reproduction of original-variable coefficients `a i p`.
  farkas_x : ∀ i p, Finset.univ.sum (fun t => farkasLam i t * liftA t p) = a i p
  -- Exact cancellation of auxiliary-variable coefficients `y`.
  farkas_y : ∀ i q, Finset.univ.sum (fun t => farkasLam i t * liftB t q) = 0
  -- Exact reproduction of the right-hand side `b i`.
  farkas_rhs : ∀ i, Finset.univ.sum (fun t => farkasLam i t * liftC t) = b i

/-- Slack matrix `S(i, j) = b i - ⟨a i, verts j⟩` associated with valid inequalities `(a, b)` and
vertices `verts`. -/
def polytopeSlackMat {d R C : Nat} (a : Fin R → Fin d → ℝ) (b : Fin R → ℝ)
    (verts : Fin C → Fin d → ℝ) (i : Fin R) (j : Fin C) : ℝ :=
  b i - Finset.univ.sum (fun p => a i p * verts j p)

/-- **Yannakakis's Factorization Theorem (`polyhedralEF_yields_nonnegMatFactor`):**
every size-`k` polyhedral extended formulation `E : PolyhedralEF a b verts k` yields an explicit
rank-`k` nonnegative factorization of the polytope slack matrix `polytopeSlackMat a b verts`. -/
def polyhedralEF_yields_nonnegMatFactor {d R C k : Nat} {a : Fin R → Fin d → ℝ} {b : Fin R → ℝ}
    {verts : Fin C → Fin d → ℝ} (E : PolyhedralEF a b verts k) :
    NonnegMatFactor (polytopeSlackMat a b verts) k where
  u := E.farkasLam
  v := fun j t =>
    E.liftC t -
      (Finset.univ.sum (fun p => E.liftA t p * verts j p) +
       Finset.univ.sum (fun q => E.liftB t q * E.liftY j q))
  u_nonneg := E.farkasLam_nonneg
  v_nonneg := fun j t => sub_nonneg.mpr (E.lift_feas j t)
  factor := fun i j => by
    unfold polytopeSlackMat
    have hsplit :
        Finset.univ.sum (fun t => E.farkasLam i t *
          (E.liftC t - (Finset.univ.sum (fun p => E.liftA t p * verts j p) +
            Finset.univ.sum (fun q => E.liftB t q * E.liftY j q)))) =
        Finset.univ.sum (fun t => E.farkasLam i t * E.liftC t) -
          (Finset.univ.sum (fun t => E.farkasLam i t *
              Finset.univ.sum (fun p => E.liftA t p * verts j p)) +
           Finset.univ.sum (fun t => E.farkasLam i t *
              Finset.univ.sum (fun q => E.liftB t q * E.liftY j q))) := by
      have hsub : ∀ t : Fin k, E.farkasLam i t *
          (E.liftC t - (Finset.univ.sum (fun p => E.liftA t p * verts j p) +
            Finset.univ.sum (fun q => E.liftB t q * E.liftY j q))) =
          E.farkasLam i t * E.liftC t -
            (E.farkasLam i t * Finset.univ.sum (fun p => E.liftA t p * verts j p) +
             E.farkasLam i t * Finset.univ.sum (fun q => E.liftB t q * E.liftY j q)) := by
        intro t; ring
      rw [Finset.sum_congr rfl (fun t _ => hsub t), Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsplit, E.farkas_rhs i]
    have hx : Finset.univ.sum (fun t => E.farkasLam i t *
        Finset.univ.sum (fun p => E.liftA t p * verts j p)) =
        Finset.univ.sum (fun p => a i p * verts j p) := by
      calc Finset.univ.sum (fun t => E.farkasLam i t *
              Finset.univ.sum (fun p => E.liftA t p * verts j p))
          = Finset.univ.sum (fun t => Finset.univ.sum
              (fun p => (E.farkasLam i t * E.liftA t p) * verts j p)) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by ring
        _ = Finset.univ.sum (fun p => Finset.univ.sum
              (fun t => (E.farkasLam i t * E.liftA t p) * verts j p)) := Finset.sum_comm
        _ = Finset.univ.sum (fun p =>
              (Finset.univ.sum (fun t => E.farkasLam i t * E.liftA t p)) * verts j p) := by
            refine Finset.sum_congr rfl fun p _ => (Finset.sum_mul ..).symm
        _ = Finset.univ.sum (fun p => a i p * verts j p) := by
            refine Finset.sum_congr rfl fun p _ => by rw [E.farkas_x i p]
    have hy : Finset.univ.sum (fun t => E.farkasLam i t *
        Finset.univ.sum (fun q => E.liftB t q * E.liftY j q)) = 0 := by
      calc Finset.univ.sum (fun t => E.farkasLam i t *
              Finset.univ.sum (fun q => E.liftB t q * E.liftY j q))
          = Finset.univ.sum (fun t => Finset.univ.sum
              (fun q => (E.farkasLam i t * E.liftB t q) * E.liftY j q)) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
        _ = Finset.univ.sum (fun q => Finset.univ.sum
              (fun t => (E.farkasLam i t * E.liftB t q) * E.liftY j q)) := Finset.sum_comm
        _ = Finset.univ.sum (fun q =>
              (Finset.univ.sum (fun t => E.farkasLam i t * E.liftB t q)) * E.liftY j q) := by
            refine Finset.sum_congr rfl fun q _ => (Finset.sum_mul ..).symm
        _ = Finset.univ.sum (fun q => (0 : ℝ) * E.liftY j q) := by
            refine Finset.sum_congr rfl fun q _ => by rw [E.farkas_y i q]
        _ = 0 := by simp
    rw [hx, hy, add_zero]

-- Helper: level-set induction decomposing any nonnegative vector `u` into positive support slices.
private theorem nonneg_vec_rect_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u f : ι → ℝ) (M β : ℝ)
    (hu_nn : ∀ i, 0 ≤ u i) (hu_le : ∀ i, u i ≤ M) (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (hrect : ∀ A : Finset ι, A.Nonempty → (∀ i ∈ A, 0 < u i) → A.sum f ≤ β) :
    Finset.univ.sum (fun i => u i * f i) ≤ M * β := by
  classical
  induction hcard : (Finset.univ.filter (fun i : ι => 0 < u i)).card
      using Nat.strong_induction_on generalizing u M with
  | h k ih =>
      let A : Finset ι := Finset.univ.filter (fun i : ι => 0 < u i)
      by_cases hAne : A.Nonempty
      · let m := A.inf' hAne u
        have hm_pos : 0 < m := by
          obtain ⟨i₀, hi₀A, hi₀eq⟩ := Finset.exists_mem_eq_inf' hAne u
          have hi₀pos : 0 < u i₀ := (Finset.mem_filter.mp hi₀A).2
          simpa [m, hi₀eq] using hi₀pos
        obtain ⟨i₀, hi₀A, hi₀eq⟩ := Finset.exists_mem_eq_inf' hAne u
        have hm_le : ∀ i ∈ A, m ≤ u i := fun i hi => Finset.inf'_le u hi
        have hm_le_M : m ≤ M := le_trans (hm_le i₀ hi₀A) (hu_le i₀)
        let u' : ι → ℝ := fun i => if i ∈ A then u i - m else 0
        have hu'_nn : ∀ i, 0 ≤ u' i := by
          intro i
          dsimp only [u']
          split_ifs with hi
          · linarith [hm_le i hi]
          · exact le_refl 0
        have hu'_le : ∀ i, u' i ≤ M - m := by
          intro i
          dsimp only [u']
          split_ifs with hi
          · linarith [hu_le i]
          · linarith
        have hsubA : Finset.univ.filter (fun i : ι => 0 < u' i) ⊆ A.erase i₀ := by
          intro i hi
          have hipos : 0 < u' i := (Finset.mem_filter.mp hi).2
          have hiA : i ∈ A := by
            by_contra hnin
            dsimp only [u'] at hipos
            simp [hnin] at hipos
          have hine : i ≠ i₀ := by
            intro heq
            subst heq
            dsimp only [u'] at hipos
            simp only [hiA, ↓reduceIte] at hipos
            have hmeq : u i = m := hi₀eq.symm
            linarith
          exact Finset.mem_erase.mpr ⟨hine, hiA⟩
        have hcard_lt : (Finset.univ.filter (fun i : ι => 0 < u' i)).card < k := by
          have h1 := Finset.card_le_card hsubA
          have h2 : (A.erase i₀).card + 1 = A.card := Finset.card_erase_add_one hi₀A
          have h3 : A.card = k := hcard
          omega
        have hrect' : ∀ B : Finset ι, B.Nonempty → (∀ i ∈ B, 0 < u' i) → B.sum f ≤ β := by
          intro B hBne hBpos
          refine hrect B hBne fun i hi => ?_
          have hpos' := hBpos i hi
          have hiA : i ∈ A := by
            by_contra hnin
            dsimp only [u'] at hpos'
            simp [hnin] at hpos'
          exact (Finset.mem_filter.mp hiA).2
        have hih := ih (Finset.univ.filter (fun i : ι => 0 < u' i)).card hcard_lt
          u' (M - m) hu'_nn hu'_le (by linarith) hrect' rfl
        have hsplit : ∀ i : ι, u i * f i = u' i * f i + (if i ∈ A then m * f i else 0) := by
          intro i
          dsimp only [u']
          by_cases hi : i ∈ A
          · simp only [hi, ↓reduceIte]; ring
          · have hui0 : u i = 0 := by
              have hnot : ¬ (0 < u i) := fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
              linarith [hu_nn i]
            simp [hi, hui0]
        rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib]
        have hAterm : Finset.univ.sum (fun i => if i ∈ A then m * f i else 0) = m * A.sum f := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
        rw [hAterm]
        have hAbound : A.sum f ≤ β := hrect A hAne fun i hi => (Finset.mem_filter.mp hi).2
        have hmA : m * A.sum f ≤ m * β := mul_le_mul_of_nonneg_left hAbound hm_pos.le
        linarith
      · have hzero : ∀ i : ι, u i = 0 := by
          intro i
          have hnot : i ∉ A := fun hm => hAne ⟨i, hm⟩
          have hle0 : ¬ (0 < u i) := fun hp => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
          linarith [hu_nn i]
        have hsum0 : Finset.univ.sum (fun i => u i * f i) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hzero i, zero_mul]
        rw [hsum0]
        exact mul_nonneg hM hβ

/-- **Fiorini–Rothvoß Hyperplane Separation Bound (`fiorini_rothvoss_hyperplane_separation`):**
for any finite nonnegative matrix `S : Fin R → Fin C → ℝ` bounded entrywise by `M_max ≥ 0`, any
rank-`k` nonnegative factorization `F : NonnegMatFactor S k`, any test hyperplane `W`, and any
`α ≥ 0` upper-bounding `∑_{i ∈ A, j ∈ B} W i j ≤ α` over every nonempty zero-free rectangle
`A × B` (`∀ i ∈ A, ∀ j ∈ B, 0 < S i j`), we have:
`∑_{i, j} W i j * S i j ≤ k * M_max * α`. -/
theorem fiorini_rothvoss_hyperplane_separation {R C k : Nat}
    {S : Fin R → Fin C → ℝ} (M_max α : ℝ)
    (hS_le : ∀ i j, S i j ≤ M_max) (hM : 0 ≤ M_max) (hα : 0 ≤ α)
    (F : NonnegMatFactor S k) (W : Fin R → Fin C → ℝ)
    (hrect : ∀ (A : Finset (Fin R)) (B : Finset (Fin C)),
      A.Nonempty → B.Nonempty →
      (∀ i ∈ A, ∀ j ∈ B, 0 < S i j) →
      A.sum (fun i => B.sum (fun j => W i j)) ≤ α) :
    Finset.univ.sum (fun i => Finset.univ.sum (fun j => W i j * S i j)) ≤
      (k : ℝ) * M_max * α := by
  classical
  have hterm : ∀ t : Fin k,
      Finset.univ.sum (fun i => Finset.univ.sum (fun j => W i j * (F.u i t * F.v j t))) ≤
        M_max * α := by
    intro t
    have hprod_le : ∀ i j, F.u i t * F.v j t ≤ S i j := by
      intro i j
      rw [F.factor i j]
      exact Finset.single_le_sum
        (fun s _ => mul_nonneg (F.u_nonneg i s) (F.v_nonneg j s)) (Finset.mem_univ t)
    by_cases hu_ex : ∃ i : Fin R, 0 < F.u i t
    · by_cases hv_ex : ∃ j : Fin C, 0 < F.v j t
      · have hRne : (Finset.univ : Finset (Fin R)).Nonempty :=
          let ⟨i, _⟩ := hu_ex; ⟨i, Finset.mem_univ i⟩
        have hCne : (Finset.univ : Finset (Fin C)).Nonempty :=
          let ⟨j, _⟩ := hv_ex; ⟨j, Finset.mem_univ j⟩
        let Umax := (Finset.univ : Finset (Fin R)).sup' hRne (fun i => F.u i t)
        let Vmax := (Finset.univ : Finset (Fin C)).sup' hCne (fun j => F.v j t)
        obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_eq_sup' hRne (fun i => F.u i t)
        obtain ⟨jStar, _, hjStar⟩ := Finset.exists_mem_eq_sup' hCne (fun j => F.v j t)
        have hUmax_nn : 0 ≤ Umax := by
          rw [show Umax = F.u iStar t from hiStar]; exact F.u_nonneg iStar t
        have hVmax_nn : 0 ≤ Vmax := by
          rw [show Vmax = F.v jStar t from hjStar]; exact F.v_nonneg jStar t
        have hUV_le : Umax * Vmax ≤ M_max := by
          rw [show Umax = F.u iStar t from hiStar, show Vmax = F.v jStar t from hjStar]
          exact le_trans (hprod_le iStar jStar) (hS_le iStar jStar)
        have hrearr :
            Finset.univ.sum (fun i => Finset.univ.sum (fun j => W i j * (F.u i t * F.v j t))) =
            Finset.univ.sum (fun i => F.u i t * Finset.univ.sum (fun j => F.v j t * W i j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hrearr]
        have hrow := nonneg_vec_rect_decomp (fun i => F.u i t)
          (fun i => Finset.univ.sum (fun j => F.v j t * W i j))
          Umax (Vmax * α) (fun i => F.u_nonneg i t)
          (fun i => Finset.le_sup' (fun i' => F.u i' t) (Finset.mem_univ i))
          hUmax_nn (mul_nonneg hVmax_nn hα) (fun A hAne hApos => by
            have hswap : A.sum (fun i => Finset.univ.sum (fun j => F.v j t * W i j)) =
                Finset.univ.sum (fun j => F.v j t * A.sum (fun i => W i j)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
            rw [hswap]
            exact nonneg_vec_rect_decomp (fun j => F.v j t) (fun j => A.sum (fun i => W i j))
              Vmax α (fun j => F.v_nonneg j t)
              (fun j => Finset.le_sup' (fun j' => F.v j' t) (Finset.mem_univ j))
              hVmax_nn hα (fun B hBne hBpos => by
                rw [Finset.sum_comm]
                exact hrect A B hAne hBne fun i hi j hj =>
                  lt_of_lt_of_le (mul_pos (hApos i hi) (hBpos j hj)) (hprod_le i j)))
        calc Finset.univ.sum (fun i => F.u i t * Finset.univ.sum (fun j => F.v j t * W i j))
            ≤ Umax * (Vmax * α) := hrow
          _ = (Umax * Vmax) * α := by ring
          _ ≤ M_max * α := mul_le_mul_of_nonneg_right hUV_le hα
      · have hv0 : ∀ j : Fin C, F.v j t = 0 := fun j =>
          le_antisymm (not_lt.mp fun hp => hv_ex ⟨j, hp⟩) (F.v_nonneg j t)
        have hz : Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
            W i j * (F.u i t * F.v j t))) = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          rw [hv0 j, mul_zero, mul_zero]
        rw [hz]
        exact mul_nonneg hM hα
    · have hu0 : ∀ i : Fin R, F.u i t = 0 := fun i =>
        le_antisymm (not_lt.mp fun hp => hu_ex ⟨i, hp⟩) (F.u_nonneg i t)
      have hz : Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
          W i j * (F.u i t * F.v j t))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rw [hu0 i, zero_mul, mul_zero]
      rw [hz]
      exact mul_nonneg hM hα
  have hsum_eq :
      Finset.univ.sum (fun i => Finset.univ.sum (fun j => W i j * S i j)) =
      Finset.univ.sum (fun t : Fin k =>
        Finset.univ.sum (fun i => Finset.univ.sum (fun j => W i j * (F.u i t * F.v j t)))) := by
    calc Finset.univ.sum (fun i => Finset.univ.sum (fun j => W i j * S i j))
        = Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
            Finset.univ.sum (fun t : Fin k => W i j * (F.u i t * F.v j t)))) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [F.factor i j, Finset.mul_sum]
      _ = Finset.univ.sum (fun i => Finset.univ.sum (fun t : Fin k =>
            Finset.univ.sum (fun j => W i j * (F.u i t * F.v j t)))) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = Finset.univ.sum (fun t : Fin k => Finset.univ.sum (fun i =>
            Finset.univ.sum (fun j => W i j * (F.u i t * F.v j t)))) := Finset.sum_comm
  rw [hsum_eq]
  calc Finset.univ.sum (fun t : Fin k =>
          Finset.univ.sum (fun i => Finset.univ.sum (fun j => W i j * (F.u i t * F.v j t))))
      ≤ Finset.univ.sum (fun _ : Fin k => M_max * α) := Finset.sum_le_sum (fun t _ => hterm t)
    _ = (k : ℝ) * (M_max * α) := by simp
    _ = (k : ℝ) * M_max * α := by ring

/-- **Fooling-Set Nonnegative-Rank Lower Bound (`nonnegMatFactor_ge_foolingSet`):**
if a nonnegative matrix `M : Fin R → Fin C → ℝ` has `m` fooling pairs `(rows a, cols a)` such that
`0 < M (rows a) (cols a)` for every `a` and `M (rows a) (cols b) = 0 ∨ M (rows b) (cols a) = 0`
for every `a ≠ b`, then every nonnegative factorization of `M` has rank `k ≥ m`. -/
theorem nonnegMatFactor_ge_foolingSet {R C k m : Nat} {M : Fin R → Fin C → ℝ}
    (F : NonnegMatFactor M k) (rows : Fin m → Fin R) (cols : Fin m → Fin C)
    (hdiag : ∀ a : Fin m, 0 < M (rows a) (cols a))
    (hoff : ∀ a b : Fin m, a ≠ b → M (rows a) (cols b) = 0 ∨ M (rows b) (cols a) = 0) :
    m ≤ k := by
  classical
  have hex : ∀ a : Fin m, ∃ t : Fin k, 0 < F.u (rows a) t ∧ 0 < F.v (cols a) t := by
    intro a
    by_contra hnone
    push Not at hnone
    have hsum0 : Finset.univ.sum (fun t : Fin k => F.u (rows a) t * F.v (cols a) t) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      rcases eq_or_lt_of_le (F.u_nonneg (rows a) t) with hu0 | hupos
      · rw [← hu0, zero_mul]
      · have hvle := hnone t hupos
        have hv0 : F.v (cols a) t = 0 := le_antisymm hvle (F.v_nonneg (cols a) t)
        rw [hv0, mul_zero]
    have hpos := hdiag a
    rw [F.factor] at hpos
    linarith
  choose φ hφ using hex
  have hinj : Function.Injective φ := by
    intro a b hab
    by_contra hne
    have hu_a : 0 < F.u (rows a) (φ a) := (hφ a).1
    have hv_a : 0 < F.v (cols a) (φ a) := (hφ a).2
    have hu_b : 0 < F.u (rows b) (φ a) := by rw [hab]; exact (hφ b).1
    have hv_b : 0 < F.v (cols b) (φ a) := by rw [hab]; exact (hφ b).2
    have hle1 : F.u (rows a) (φ a) * F.v (cols b) (φ a) ≤ M (rows a) (cols b) := by
      rw [F.factor]
      exact Finset.single_le_sum
        (fun s _ => mul_nonneg (F.u_nonneg _ s) (F.v_nonneg _ s)) (Finset.mem_univ _)
    have hle2 : F.u (rows b) (φ a) * F.v (cols a) (φ a) ≤ M (rows b) (cols a) := by
      rw [F.factor]
      exact Finset.single_le_sum
        (fun s _ => mul_nonneg (F.u_nonneg _ s) (F.v_nonneg _ s)) (Finset.mem_univ _)
    have hp1 : 0 < M (rows a) (cols b) := lt_of_lt_of_le (mul_pos hu_a hv_b) hle1
    have hp2 : 0 < M (rows b) (cols a) := lt_of_lt_of_le (mul_pos hu_b hv_a) hle2
    rcases hoff a b hne with h0 | h0 <;> linarith
  have hcard := Fintype.card_le_of_injective φ hinj
  simpa using hcard

/-- The `10` complementary `3`-cuts of `K_6` containing vertex `0`. -/
def k6FoolingSets : Fin 10 → Finset (Fin 6)
  | ⟨0, _⟩ => {0, 1, 2}
  | ⟨1, _⟩ => {0, 1, 3}
  | ⟨2, _⟩ => {0, 1, 4}
  | ⟨3, _⟩ => {0, 1, 5}
  | ⟨4, _⟩ => {0, 2, 3}
  | ⟨5, _⟩ => {0, 2, 4}
  | ⟨6, _⟩ => {0, 2, 5}
  | ⟨7, _⟩ => {0, 3, 4}
  | ⟨8, _⟩ => {0, 3, 5}
  | ⟨9, _⟩ => {0, 4, 5}

-- Helper constructing a `PerfMatching 3` from three explicit pairs.
private def mkK6Matching (p : Fin 6 → Fin 6)
    (hi : ∀ v, p (p v) = v) (hn : ∀ v, p v ≠ v) : PerfMatching 3 :=
  ⟨p, hi, hn⟩

/-- Explicit `10` perfect matchings of `K_6` forming a size-`10` fooling set with `k6FoolingSets`
inside the odd-set matching slack matrix of `PM(K_6)`. -/
def k6FoolingMatchings : Fin 10 → PerfMatching 3
  | ⟨0, _⟩ => mkK6Matching ![3, 4, 5, 0, 1, 2] (by decide) (by decide)
  | ⟨1, _⟩ => mkK6Matching ![2, 4, 0, 5, 1, 3] (by decide) (by decide)
  | ⟨2, _⟩ => mkK6Matching ![2, 5, 0, 4, 3, 1] (by decide) (by decide)
  | ⟨3, _⟩ => mkK6Matching ![2, 3, 0, 1, 5, 4] (by decide) (by decide)
  | ⟨4, _⟩ => mkK6Matching ![4, 2, 1, 5, 0, 3] (by decide) (by decide)
  | ⟨5, _⟩ => mkK6Matching ![1, 0, 3, 2, 5, 4] (by decide) (by decide)
  | ⟨6, _⟩ => mkK6Matching ![3, 5, 4, 0, 2, 1] (by decide) (by decide)
  | ⟨7, _⟩ => mkK6Matching ![1, 0, 4, 5, 2, 3] (by decide) (by decide)
  | ⟨8, _⟩ => mkK6Matching ![4, 5, 3, 2, 0, 1] (by decide) (by decide)
  | ⟨9, _⟩ => mkK6Matching ![1, 0, 5, 4, 3, 2] (by decide) (by decide)

/-- The `10 × 10` odd-set blossom slack submatrix of `PM(K_6)` over `ℝ`. -/
def k6Slack10 (i j : Fin 10) : ℝ :=
  (matchingSlack (k6FoolingSets i) (k6FoolingMatchings j) : ℝ)

/-- Executable `decide` witness verifying that `(k6FoolingSets, k6FoolingMatchings)` is an exact
size-`10` fooling set of `PM(K_6)` (`slack = 2` on diagonal, `0` on at least one off-diagonal
pair for every `i ≠ j`). -/
theorem k6_matching_slack_fooling_decide :
    (∀ i : Fin 10, (k6FoolingSets i).card = 3 ∧
      matchingSlack (k6FoolingSets i) (k6FoolingMatchings i) = 2) ∧
    (∀ i j : Fin 10, i ≠ j →
      matchingSlack (k6FoolingSets i) (k6FoolingMatchings j) = 0 ∨
      matchingSlack (k6FoolingSets j) (k6FoolingMatchings i) = 0) := by
  decide

/-- **Unconditional `K_6` Matching Polytope Nonnegative-Rank Lower Bound
(`k6_matching_slack_fooling_ten`):**
every nonnegative factorization (hence every LP extended formulation) of `PM(K_6)`'s odd-set
slack submatrix `k6Slack10` has rank at least `10`. -/
theorem k6_matching_slack_fooling_ten {k : Nat} (F : NonnegMatFactor k6Slack10 k) :
    10 ≤ k := by
  refine nonnegMatFactor_ge_foolingSet F id id (fun a => ?_) (fun a b hab => ?_)
  · dsimp only [id, k6Slack10]
    rw [(k6_matching_slack_fooling_decide.1 a).2]
    norm_num
  · dsimp only [id, k6Slack10]
    rcases k6_matching_slack_fooling_decide.2 a b hab with h0 | h0
    · left; rw [h0]; norm_num
    · right; rw [h0]; norm_num

/-! ## Section 4: Common Information, Pseudocube Entropy, Rothvoß `Q_3`-vs-`Q_k`, & Open `xc_PSD` -/

/-- Wyner common-information factorization of a nonnegative matrix `S` into a prior `pX` on rows
and a Markov kernel `K : MarkovKernel R k` into a `k`-valued common-information variable `T`
(Braun–Pokutta *SODA '15*, `doi:10.1137/1.9781611973730.57`). -/
noncomputable def nonnegFactorRowKernel {R C k : Nat} {S : Fin R → Fin C → ℝ}
    (F : NonnegMatFactor S k)
    (hrow : ∀ i : Fin R, 0 < Finset.univ.sum (fun t => F.u i t * Finset.univ.sum (fun j => F.v j t))) :
    MarkovKernel R k where
  prob := fun i t =>
    (F.u i t * Finset.univ.sum (fun j => F.v j t)) /
      Finset.univ.sum (fun s => F.u i s * Finset.univ.sum (fun j => F.v j s))
  nonneg := fun i t =>
    div_nonneg
      (mul_nonneg (F.u_nonneg i t) (Finset.sum_nonneg fun j _ => F.v_nonneg j t))
      (le_of_lt (hrow i))
  row_sum_one := fun i => by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_inv_cancel₀ (ne_of_gt (hrow i))]

/-- **Common-Information Bottleneck for Nonnegative Factorizations
(`nonnegMatFactor_commonInfo_le_log_rank`):**
for any rank-`k` (`0 < k`) nonnegative factorization `F : NonnegMatFactor S k` with strictly
positive row totals and any row prior `mu : ProbDist R`, the induced common-information channel
`K = nonnegFactorRowKernel hk F hrow` satisfies BOTH:
1. `I(X; T) ≤ log k` (common-information cardinality cap);
2. `(1 / 2) * E_x[‖K_x - K_* mu‖_1^2] ≤ I(X; T) ≤ log k` (Pinsker TV bottleneck). -/
theorem nonnegMatFactor_commonInfo_le_log_rank {R C k : Nat} {S : Fin R → Fin C → ℝ}
    (hk : 0 < k) (F : NonnegMatFactor S k)
    (hrow : ∀ i : Fin R, 0 < Finset.univ.sum (fun t => F.u i t * Finset.univ.sum (fun j => F.v j t)))
    (mu : ProbDist R) :
    let K := nonnegFactorRowKernel F hrow
    0 ≤ mutualInfo mu K ∧
    (1 / 2 : ℝ) * Finset.univ.sum (fun x =>
      mu.val x * (l1Dist
        { val := K.prob x, nonneg := K.nonneg x, sum_one := K.row_sum_one x }
        (pushforwardDist K mu)) ^ 2) ≤ mutualInfo mu K ∧
    mutualInfo mu K ≤ Real.log (k : ℝ) := by
  intro K
  have hpin := mutualInfo_pinsker_tv_bound mu K
  exact ⟨hpin.1, hpin.2, mutualInfo_le_log_card hk mu K⟩

/-- Binary Shannon entropy `h_2(p) = -p log p - (1 - p) log (1 - p)` (in nats) for `p ∈ [0, 1]`. -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-- The uniform distribution on `Fin 2` (`(1/2, 1/2)`). -/
noncomputable def unifBit : ProbDist 2 where
  val := fun _ => (1 / 2 : ℝ)
  nonneg := fun _ => by norm_num
  sum_one := by simp [Fin.sum_univ_two]

/-- Bernoulli probability distribution `Bern(p)` on `Fin 2` (`0 ↦ p`, `1 ↦ 1 - p`). -/
noncomputable def bernDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbDist 2 where
  val := fun b => if b = 0 then p else 1 - p
  nonneg := fun b => by
    fin_cases b
    · simpa using hp0
    · dsimp; linarith
  sum_one := by simp [Fin.sum_univ_two]

/-- Exact KL-to-entropy identity for a binary random variable:
`D_KL(Bern(p) ‖ Unif_2) = log 2 - binEntropy p`. -/
theorem klDiv_bern_unif_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    klDiv (bernDist p hp0 hp1) unifBit = Real.log 2 - binEntropy p := by
  unfold klDiv binEntropy bernDist unifBit
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.reduceEqDiff]
  have h1 : p * Real.log (p / (1 / 2)) = p * Real.log p + p * Real.log 2 := by
    rcases eq_or_lt_of_le hp0 with rfl | hpos
    · simp
    · rw [show p / (1 / 2 : ℝ) = p * 2 by ring, Real.log_mul hpos.ne' (by norm_num)]
      ring
  have h2 : (1 - p) * Real.log ((1 - p) / (1 / 2)) =
      (1 - p) * Real.log (1 - p) + (1 - p) * Real.log 2 := by
    rcases eq_or_lt_of_le (show 0 ≤ 1 - p by linarith) with h0 | hpos
    · have hp1' : 1 - p = 0 := h0.symm
      rw [hp1']; simp
    · rw [show (1 - p) / (1 / 2 : ℝ) = (1 - p) * 2 by ring,
        Real.log_mul hpos.ne' (by norm_num)]
      ring
  rw [h1, h2]
  ring

/-- **Binary Entropy Pinsker Bias Bound (`binEntropy_pinsker_bias`):**
for any `p ∈ [0, 1]`, `2 * (p - 1 / 2) ^ 2 ≤ log 2 - binEntropy p`. -/
theorem binEntropy_pinsker_bias (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    2 * (p - 1 / 2) ^ 2 ≤ Real.log 2 - binEntropy p := by
  have hac : AbsCont (bernDist p hp0 hp1) unifBit := fun i h => by
    dsimp only [unifBit] at h; norm_num at h
  have hpin := classical_pinsker_ineq hac
  rw [klDiv_bern_unif_eq p hp0 hp1] at hpin
  have hl1 : l1Dist (bernDist p hp0 hp1) unifBit = 2 * |p - 1 / 2| := by
    unfold l1Dist bernDist unifBit
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff]
    have habs : |1 - p - 1 / 2| = |p - 1 / 2| := by
      rw [show (1 - p - 1 / 2 : ℝ) = -(p - 1 / 2) by ring, abs_neg]
    rw [habs]
    ring
  rw [hl1] at hpin
  have hsq : (2 * |p - 1 / 2|) ^ 2 = 4 * (p - 1 / 2) ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  linarith

/-- **Pseudocube Coordinate-Marginal Entropy Subadditivity & Pinsker Bound
(`pseudocube_entropy_subadditivity`):**
for any nonempty subset `A ⊆ Fin m → Bool` of the `m`-dimensional Boolean pseudocube, if `p_i`
denotes the coordinate-`i` marginal fraction `|{x ∈ A : x i = true}| / |A|`, then:
1. `Real.log (A.card : ℝ) ≤ ∑_{i : Fin m} binEntropy (p i)` (subadditivity of Shannon entropy);
2. `2 * ∑_{i : Fin m} (p i - 1 / 2) ^ 2 ≤ m * log 2 - log |A|` (Pinsker bias cap: dense
   pseudocube subsets `|A| ≥ 2 ^ (m - d)` have total squared coordinate bias `≤ (d * log 2) / 2`). -/
theorem pseudocube_entropy_subadditivity {m : Nat} (A : Finset (Fin m → Bool)) (hAne : A.Nonempty) :
    let p : Fin m → ℝ := fun i => ((A.filter fun x => x i = true).card : ℝ) / (A.card : ℝ)
    Real.log (A.card : ℝ) ≤ Finset.univ.sum (fun i => binEntropy (p i)) ∧
    2 * Finset.univ.sum (fun i => (p i - 1 / 2) ^ 2) ≤
      (m : ℝ) * Real.log 2 - Real.log (A.card : ℝ) := by
  intro p
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hAne)
  have hp_bounds : ∀ i : Fin m, 0 ≤ p i ∧ p i ≤ 1 := by
    intro i
    dsimp only [p]
    refine ⟨div_nonneg (Nat.cast_nonneg _) hApos.le, ?_⟩
    rw [div_le_one hApos]
    exact Nat.cast_le.mpr (Finset.card_filter_le A _)
  have h1mp : ∀ i : Fin m, 1 - p i = ((A.filter fun x => x i = false).card : ℝ) / (A.card : ℝ) := by
    intro i
    dsimp only [p]
    have hsplit : (A.filter fun x => x i = true).card + (A.filter fun x => x i = false).card =
        A.card := by
      have h := card_filter_add_card_filter_not A (fun x => x i = true)
      have heq : (A.filter fun x => ¬ x i = true) = A.filter fun x => x i = false := by
        refine Finset.filter_congr fun x _ => by cases x i <;> simp
      rw [heq] at h
      exact h
    have hcast : ((A.filter fun x => x i = true).card : ℝ) +
        ((A.filter fun x => x i = false).card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast hsplit
    field_simp [hApos.ne']
    linarith
  -- Define product weight `q(x) = ∏_i (if x i then p i else 1 - p i)` on `Fin m → Bool`.
  let q : (Fin m → Bool) → ℝ := fun x =>
    Finset.univ.prod fun i : Fin m => if x i then p i else 1 - p i
  have hq_nn : ∀ x, 0 ≤ q x := fun x =>
    Finset.prod_nonneg fun i _ => by
      cases x i
      · simp; linarith [(hp_bounds i).2]
      · simp; exact (hp_bounds i).1
  have hq_sum_one : Finset.univ.sum q = 1 := by
    have hprod := Fintype.prod_sum (fun (i : Fin m) (b : Bool) => if b then p i else 1 - p i)
    have hrhs : Finset.univ.prod (fun i : Fin m =>
        Finset.univ.sum (fun b : Bool => if b then p i else 1 - p i)) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      simp [Fintype.sum_bool]
    rw [← hrhs, hprod]
  have hq_pos_on_A : ∀ x ∈ A, 0 < q x := by
    intro x hx
    refine Finset.prod_pos fun i _ => ?_
    cases hxi : x i
    · simp only [Bool.false_eq_true, ↓reduceIte, h1mp i]
      have hm : x ∈ A.filter (fun y => y i = false) := Finset.mem_filter.mpr ⟨hx, hxi⟩
      exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hm⟩)) hApos
    · simp only [↓reduceIte]
      dsimp only [p]
      have hm : x ∈ A.filter (fun y => y i = true) := Finset.mem_filter.mpr ⟨hx, hxi⟩
      exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hm⟩)) hApos
  -- Gibbs inequality between uniform distribution on `A` and product distribution `q`:
  have hgibbs : 0 ≤ A.sum (fun x => (1 / (A.card : ℝ)) * Real.log ((1 / (A.card : ℝ)) / q x)) := by
    have hpt : ∀ x ∈ A,
        (1 / (A.card : ℝ)) - q x ≤ (1 / (A.card : ℝ)) * Real.log ((1 / (A.card : ℝ)) / q x) :=
      fun x hx => sub_le_mul_log_div (div_nonneg zero_le_one hApos.le) (hq_pos_on_A x hx)
    have hsum_le := Finset.sum_le_sum hpt
    have hA_one : A.sum (fun _ => (1 / (A.card : ℝ))) = 1 := by
      simp [hApos.ne']
    have hqA_le : A.sum q ≤ 1 := by
      rw [← hq_sum_one]
      exact Finset.sum_le_univ_sum_of_nonneg hq_nn
    rw [Finset.sum_sub_distrib, hA_one] at hsum_le
    linarith
  have hlog_expand :
      A.sum (fun x => (1 / (A.card : ℝ)) * Real.log ((1 / (A.card : ℝ)) / q x)) =
      Finset.univ.sum (fun i => binEntropy (p i)) - Real.log (A.card : ℝ) := by
    have hper : ∀ x ∈ A,
        (1 / (A.card : ℝ)) * Real.log ((1 / (A.card : ℝ)) / q x) =
        -(1 / (A.card : ℝ)) * Real.log (A.card : ℝ) -
        (1 / (A.card : ℝ)) * Finset.univ.sum (fun i : Fin m =>
          Real.log (if x i then p i else 1 - p i)) := by
      intro x hx
      have hlog_div : Real.log ((1 / (A.card : ℝ)) / q x) =
          -Real.log (A.card : ℝ) - Real.log (q x) := by
        rw [Real.log_div (div_ne_zero one_ne_zero hApos.ne') (hq_pos_on_A x hx).ne',
          one_div, Real.log_inv]
      have hlog_prod : Real.log (q x) =
          Finset.univ.sum (fun i : Fin m => Real.log (if x i then p i else 1 - p i)) := by
        refine Real.log_prod fun i _ => ?_
        cases hxi : x i
        · simp only [Bool.false_eq_true, ↓reduceIte, h1mp i]
          have hm : x ∈ A.filter (fun y => y i = false) := Finset.mem_filter.mpr ⟨hx, hxi⟩
          exact (div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hm⟩)) hApos).ne'
        · simp only [↓reduceIte]
          dsimp only [p]
          have hm : x ∈ A.filter (fun y => y i = true) := Finset.mem_filter.mpr ⟨hx, hxi⟩
          exact (div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hm⟩)) hApos).ne'
      rw [hlog_div, hlog_prod]
      ring
    rw [Finset.sum_congr rfl hper, Finset.sum_sub_distrib]
    have hconst : A.sum (fun _ => -(1 / (A.card : ℝ)) * Real.log (A.card : ℝ)) =
        -Real.log (A.card : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      field_simp [hApos.ne']
    have hcoord :
        A.sum (fun x => (1 / (A.card : ℝ)) * Finset.univ.sum (fun i : Fin m =>
          Real.log (if x i then p i else 1 - p i))) =
        -Finset.univ.sum (fun i : Fin m => binEntropy (p i)) := by
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpart := (Finset.sum_filter_add_sum_filter_not A (fun x => x i = true)
        (fun x => Real.log (if x i then p i else 1 - p i))).symm
      rw [hpart]
      have hT : (A.filter fun x => x i = true).sum
          (fun x => Real.log (if x i then p i else 1 - p i)) =
          ((A.filter fun x => x i = true).card : ℝ) * Real.log (p i) := by
        rw [Finset.sum_congr rfl (g := fun _ => Real.log (p i)) (fun x hx => by
          have ht := (Finset.mem_filter.mp hx).2; simp [ht])]
        simp
      have hF : (A.filter fun x => ¬ x i = true).sum
          (fun x => Real.log (if x i then p i else 1 - p i)) =
          ((A.filter fun x => x i = false).card : ℝ) * Real.log (1 - p i) := by
        have hfeq : (A.filter fun x => ¬ x i = true) = A.filter fun x => x i = false :=
          Finset.filter_congr fun x _ => by cases x i <;> simp
        rw [hfeq, Finset.sum_congr rfl (g := fun _ => Real.log (1 - p i)) (fun x hx => by
          have hf := (Finset.mem_filter.mp hx).2; simp [hf])]
        simp
      rw [hT, hF]
      unfold binEntropy
      have hp_eq : (1 / (A.card : ℝ)) * ((A.filter fun x => x i = true).card : ℝ) = p i := by
        dsimp only [p]; ring
      have h1mp_eq : (1 / (A.card : ℝ)) * ((A.filter fun x => x i = false).card : ℝ) = 1 - p i := by
        rw [h1mp i]; ring
      calc (1 / (A.card : ℝ)) *
            (((A.filter fun x => x i = true).card : ℝ) * Real.log (p i) +
             ((A.filter fun x => x i = false).card : ℝ) * Real.log (1 - p i))
          = ((1 / (A.card : ℝ)) * ((A.filter fun x => x i = true).card : ℝ)) * Real.log (p i) +
            ((1 / (A.card : ℝ)) * ((A.filter fun x => x i = false).card : ℝ)) * Real.log (1 - p i) := by
              ring
        _ = p i * Real.log (p i) + (1 - p i) * Real.log (1 - p i) := by rw [hp_eq, h1mp_eq]
        _ = -(-(p i * Real.log (p i) + (1 - p i) * Real.log (1 - p i))) := by ring
    rw [hconst, hcoord]
    ring
  have hsubadd : Real.log (A.card : ℝ) ≤ Finset.univ.sum (fun i => binEntropy (p i)) := by
    linarith
  have hbias : 2 * Finset.univ.sum (fun i => (p i - 1 / 2) ^ 2) ≤
      (m : ℝ) * Real.log 2 - Real.log (A.card : ℝ) := by
    have hsum_pin : 2 * Finset.univ.sum (fun i => (p i - 1 / 2) ^ 2) ≤
        Finset.univ.sum (fun i : Fin m => Real.log 2 - binEntropy (p i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => binEntropy_pinsker_bias (p i) (hp_bounds i).1 (hp_bounds i).2
    rw [Finset.sum_sub_distrib] at hsum_pin
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_pin
    linarith
  exact ⟨hsubadd, hbias⟩

/-- Family of all odd-size subsets of `Fin (2 * n)` having exact cardinality `rCut`. -/
def OddCutDom (n rCut : Nat) : Type :=
  { U : Finset (Fin (2 * n)) // U.card = rCut }

noncomputable instance (n rCut : Nat) : Fintype (OddCutDom n rCut) :=
  Subtype.fintype (fun U : Finset (Fin (2 * n)) => U.card = rCut)

instance (n rCut : Nat) : DecidableEq (OddCutDom n rCut) :=
  Subtype.instDecidableEq

/-- The cut-level class `Q_l` consisting of all `(U, M)` pairs with `|U| = rCut` and exact cut
cardinality `|M ∩ δ(U)| = l`. -/
noncomputable def cutClass (n rCut l : Nat) :
    Finset (OddCutDom n rCut × PerfMatching n) :=
  Finset.univ.filter fun p => matchCutCount p.1.val p.2 = l

/-- Explicit construction proving `cutClass n rCut l` is nonempty whenever `Odd l`, `Odd rCut`,
`l ≤ rCut`, and `rCut + l ≤ 2 * n`. -/
theorem cutClass_nonempty {n rCut l : Nat} (hlOdd : Odd l) (hrOdd : Odd rCut)
    (hlr : l ≤ rCut) (hbound : rCut + l ≤ 2 * n) :
    (cutClass n rCut l).Nonempty := by
  let t := (rCut - l) / 2
  have ht_eq : l + 2 * t = rCut := by
    rcases hlOdd with ⟨a, ha⟩
    rcases hrOdd with ⟨b, hb⟩
    dsimp only [t]; omega
  -- Take `U` containing `{2j | j < l}` (cut edges) and `{2j, 2j+1 | l ≤ j < l + t}` (inner edges).
  let U : Finset (Fin (2 * n)) :=
    Finset.univ.filter fun v : Fin (2 * n) =>
      (v.val / 2 < l ∧ v.val % 2 = 0) ∨ (l ≤ v.val / 2 ∧ v.val / 2 < l + t)
  have hU_card : U.card = rCut := by
    let S1 := Finset.univ.filter fun v : Fin (2 * n) => v.val / 2 < l ∧ v.val % 2 = 0
    let S2 := Finset.univ.filter fun v : Fin (2 * n) => l ≤ v.val / 2 ∧ v.val / 2 < l + t
    have hunion : U = S1 ∪ S2 := by
      ext v; simp [U, S1, S2]
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      omega
    have hS1_card : S1.card = l := by
      have hbij : S1 = (Finset.univ : Finset (Fin l)).image
          (fun j : Fin l => (⟨2 * j.val, by omega⟩ : Fin (2 * n))) := by
        ext v
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro ⟨hdiv, hmod⟩
          exact ⟨⟨v.val / 2, hdiv⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨j, rfl⟩
          exact ⟨by dsimp; omega, by dsimp; omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => by
        have := congrArg Fin.val h; apply Fin.ext; dsimp at this; omega)]
      simp
    have hS2_card : S2.card = 2 * t := by
      have hbij : S2 = (Finset.univ : Finset (Fin (2 * t))).image
          (fun j : Fin (2 * t) => (⟨2 * l + j.val, by omega⟩ : Fin (2 * n))) := by
        ext v
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro ⟨hlo, hhi⟩
          exact ⟨⟨v.val - 2 * l, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨j, rfl⟩
          exact ⟨by dsimp; omega, by dsimp; omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => by
        have := congrArg Fin.val h; apply Fin.ext; dsimp at this; omega)]
      simp
    rw [hunion, Finset.card_union_of_disjoint hdisj, hS1_card, hS2_card, ht_eq]
  have hcut_eq : matchCutCount U (canonicalMatching n) = l := by
    unfold matchCutCount
    have hfilt : (U.filter fun u => (canonicalMatching n).partner u ∉ U) =
        Finset.univ.filter fun v : Fin (2 * n) => v.val / 2 < l ∧ v.val % 2 = 0 := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, canonicalMatching]
      constructor
      · intro ⟨hv, hp⟩
        rcases hv with ⟨hdiv, hmod⟩ | ⟨hlo, hhi⟩
        · exact ⟨hdiv, hmod⟩
        · exfalso
          apply hp
          right
          by_cases hm : v.val % 2 = 0 <;> simp only [hm, ↓reduceDIte] <;> omega
      · intro ⟨hdiv, hmod⟩
        refine ⟨Or.inl ⟨hdiv, hmod⟩, ?_⟩
        simp only [hmod, ↓reduceDIte]
        rintro (⟨_, hm2⟩ | ⟨hlo, _⟩) <;> omega
    rw [hfilt]
    have hbij : (Finset.univ.filter fun v : Fin (2 * n) => v.val / 2 < l ∧ v.val % 2 = 0) =
        (Finset.univ : Finset (Fin l)).image
          (fun j : Fin l => (⟨2 * j.val, by omega⟩ : Fin (2 * n))) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨hdiv, hmod⟩
        exact ⟨⟨v.val / 2, hdiv⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, rfl⟩
        exact ⟨by dsimp; omega, by dsimp; omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg Fin.val h; apply Fin.ext; dsimp at this; omega)]
    simp
  exact ⟨(⟨U, hU_card⟩, canonicalMatching n),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut_eq⟩⟩

/-- Uniform measure `μ_l(R) = |R ∩ Q_l| / |Q_l|` of a combinatorial rectangle `A × B` under cut
class `Q_l` (`|M ∩ δ(U)| = l`). -/
noncomputable def cutClassMeasure (n rCut l : Nat)
    (A : Finset (OddCutDom n rCut)) (B : Finset (PerfMatching n)) : ℝ :=
  (((A ×ˢ B) ∩ cutClass n rCut l).card : ℝ) / ((cutClass n rCut l).card : ℝ)

/-- Rothvoß's explicit separating hyperplane weight matrix on `OddCutDom n rCut × PerfMatching n`:
places positive weight `+1 / |Q_3|` on `Q_3` (`|M ∩ δ(U)| = 3`) and negative weight
`-400 / (k^2 * |Q_k|)` on `Q_k` (`|M ∩ δ(U)| = k`). -/
noncomputable def rothvossWeightMatrix (n rCut k : Nat)
    (U : OddCutDom n rCut) (M : PerfMatching n) : ℝ :=
  (if matchCutCount U.val M = 3 then (1 : ℝ) / ((cutClass n rCut 3).card : ℝ) else 0) -
  (if matchCutCount U.val M = k then
    (400 : ℝ) / (((k : ℝ) ^ 2) * ((cutClass n rCut k).card : ℝ)) else 0)

/-- **Unconditional Rothvoß Separating-Hyperplane Inner-Product Lower Bound
(`rothvoss_hyperplane_inner_prod_ge_one`):**
for every odd `k ≥ 401` and odd `rCut` with `k ≤ rCut` and `rCut + k ≤ 2 * n`, the Frobenius
inner product of `rothvossWeightMatrix n rCut k` with the exact blossom slack matrix
`matchingSlack U M` of `PM(K_{2n})` satisfies `1 ≤ ⟨W, S⟩`. -/
theorem rothvoss_hyperplane_inner_prod_ge_one {n rCut k : Nat}
    (hkOdd : Odd k) (hrOdd : Odd rCut) (hk401 : 401 ≤ k)
    (hkr : k ≤ rCut) (hbound : rCut + k ≤ 2 * n) :
    (1 : ℝ) ≤ Finset.univ.sum (fun U : OddCutDom n rCut =>
      Finset.univ.sum (fun M : PerfMatching n =>
        rothvossWeightMatrix n rCut k U M * (matchingSlack U.val M : ℝ))) := by
  have hQ3_ne : (cutClass n rCut 3).Nonempty :=
    cutClass_nonempty ⟨1, rfl⟩ hrOdd (by omega) (by omega)
  have hQk_ne : (cutClass n rCut k).Nonempty :=
    cutClass_nonempty hkOdd hrOdd hkr hbound
  have hQ3_pos : (0 : ℝ) < ((cutClass n rCut 3).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hQ3_ne)
  have hQk_pos : (0 : ℝ) < ((cutClass n rCut k).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hQk_ne)
  have hpair :
      Finset.univ.sum (fun U : OddCutDom n rCut =>
        Finset.univ.sum (fun M : PerfMatching n =>
          rothvossWeightMatrix n rCut k U M * (matchingSlack U.val M : ℝ))) =
      Finset.univ.sum (fun p : OddCutDom n rCut × PerfMatching n =>
        (if matchCutCount p.1.val p.2 = 3 then
          ((1 : ℝ) / ((cutClass n rCut 3).card : ℝ)) * (matchingSlack p.1.val p.2 : ℝ) else 0)) -
      Finset.univ.sum (fun p : OddCutDom n rCut × PerfMatching n =>
        (if matchCutCount p.1.val p.2 = k then
          ((400 : ℝ) / (((k : ℝ) ^ 2) * ((cutClass n rCut k).card : ℝ))) *
            (matchingSlack p.1.val p.2 : ℝ) else 0)) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold rothvossWeightMatrix
    split_ifs <;> ring
  rw [hpair]
  have hsum3 :
      Finset.univ.sum (fun p : OddCutDom n rCut × PerfMatching n =>
        (if matchCutCount p.1.val p.2 = 3 then
          ((1 : ℝ) / ((cutClass n rCut 3).card : ℝ)) * (matchingSlack p.1.val p.2 : ℝ) else 0)) =
      2 := by
    rw [← Finset.sum_filter]
    have hcongr : (Finset.univ.filter fun p : OddCutDom n rCut × PerfMatching n =>
        matchCutCount p.1.val p.2 = 3).sum (fun p =>
          ((1 : ℝ) / ((cutClass n rCut 3).card : ℝ)) * (matchingSlack p.1.val p.2 : ℝ)) =
        (cutClass n rCut 3).sum (fun _ => (2 : ℝ) / ((cutClass n rCut 3).card : ℝ)) := by
      unfold cutClass
      refine Finset.sum_congr rfl fun p hp => ?_
      have hc := (Finset.mem_filter.mp hp).2
      unfold matchingSlack
      rw [hc]
      norm_num
      ring
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    field_simp [hQ3_pos.ne']
  have hsumk :
      Finset.univ.sum (fun p : OddCutDom n rCut × PerfMatching n =>
        (if matchCutCount p.1.val p.2 = k then
          ((400 : ℝ) / (((k : ℝ) ^ 2) * ((cutClass n rCut k).card : ℝ))) *
            (matchingSlack p.1.val p.2 : ℝ) else 0)) =
      (400 : ℝ) * ((k : ℝ) - 1) / ((k : ℝ) ^ 2) := by
    rw [← Finset.sum_filter]
    have hcongr : (Finset.univ.filter fun p : OddCutDom n rCut × PerfMatching n =>
        matchCutCount p.1.val p.2 = k).sum (fun p =>
          ((400 : ℝ) / (((k : ℝ) ^ 2) * ((cutClass n rCut k).card : ℝ))) *
            (matchingSlack p.1.val p.2 : ℝ)) =
        (cutClass n rCut k).sum (fun _ =>
          (400 : ℝ) * ((k : ℝ) - 1) / (((k : ℝ) ^ 2) * ((cutClass n rCut k).card : ℝ))) := by
      unfold cutClass
      refine Finset.sum_congr rfl fun p hp => ?_
      have hc := (Finset.mem_filter.mp hp).2
      unfold matchingSlack
      rw [hc]
      push_cast
      ring
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hQk_pos.ne', hk_ne]
  rw [hsum3, hsumk]
  have hk_real : (401 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk401
  have hk_sq_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have h400 : (400 : ℝ) * ((k : ℝ) - 1) / ((k : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one hk_sq_pos]
    nlinarith
  linarith

/-- Rothvoß's Core Rectangle Switching Inequality (*STOC '14* / *J. ACM* '17): for every
combinatorial rectangle `A × B` disjoint from `Q_1` (`|M ∩ δ(U)| = 1`),
`μ_3(A × B) ≤ (400 / k^2) * μ_k(A × B) + 2 ^ (-(δ * n))`. -/
structure RothvossRectInequality (n rCut k : Nat) (δ : ℝ) : Prop where
  -- Strict positivity of the exponential decay rate `δ > 0`.
  δ_pos : 0 < δ
  -- Rectangle measure bound whenever `A × B` avoids `Q_1`.
  rect_bound : ∀ (A : Finset (OddCutDom n rCut)) (B : Finset (PerfMatching n)),
    (∀ U ∈ A, ∀ M ∈ B, matchCutCount U.val M ≠ 1) →
    cutClassMeasure n rCut 3 A B ≤
      ((400 : ℝ) / ((k : ℝ) ^ 2)) * cutClassMeasure n rCut k A B +
      Real.exp (-δ * (n : ℝ))

/-- **Rothvoß Exponential Matching Polytope `LP-EF` Lower Bound (`rothvoss_matching_ef_exp_lb`):**
combining our unconditional `rothvoss_hyperplane_inner_prod_ge_one` and
`fiorini_rothvoss_hyperplane_separation` with `RothvossRectInequality n rCut k δ`, every
nonnegative factorization (hence every LP extended formulation via
`polyhedralEF_yields_nonnegMatFactor`) of the odd-set slack matrix of `PM(K_{2n})` has rank
`r ≥ exp(δ * n) / n` (i.e. `xc(PM(K_{2n})) = 2 ^ Ω(n)`). -/
theorem rothvoss_matching_ef_exp_lb {n rCut k r : Nat} {δ : ℝ}
    (hn : 1 ≤ n) (hkOdd : Odd k) (hrOdd : Odd rCut) (hk401 : 401 ≤ k)
    (hkr : k ≤ rCut) (hbound : rCut + k ≤ 2 * n)
    (hRect : RothvossRectInequality n rCut k δ)
    (eU : Fin (Fintype.card (OddCutDom n rCut)) ≃ OddCutDom n rCut)
    (eM : Fin (Fintype.card (PerfMatching n)) ≃ PerfMatching n)
    (F : NonnegMatFactor (fun i j => (matchingSlack (eU i).val (eM j) : ℝ)) r) :
    Real.exp (δ * (n : ℝ)) / (n : ℝ) ≤ (r : ℝ) := by
  let S : Fin (Fintype.card (OddCutDom n rCut)) → Fin (Fintype.card (PerfMatching n)) → ℝ :=
    fun i j => (matchingSlack (eU i).val (eM j) : ℝ)
  let W : Fin (Fintype.card (OddCutDom n rCut)) → Fin (Fintype.card (PerfMatching n)) → ℝ :=
    fun i j => rothvossWeightMatrix n rCut k (eU i) (eM j)
  have hS_le : ∀ i j, S i j ≤ (n : ℝ) := by
    intro i j
    dsimp only [S]
    have hodd_i : Odd (eU i).val.card := by rw [(eU i).property]; exact hrOdd
    have hle := (matchingSlack_nonneg_even_le hodd_i (eM j)).2.2.2
    exact_mod_cast hle
  have hrect_W : ∀ (A : Finset (Fin (Fintype.card (OddCutDom n rCut))))
      (B : Finset (Fin (Fintype.card (PerfMatching n)))),
      A.Nonempty → B.Nonempty →
      (∀ i ∈ A, ∀ j ∈ B, 0 < S i j) →
      A.sum (fun i => B.sum (fun j => W i j)) ≤ Real.exp (-δ * (n : ℝ)) := by
    intro A B _ _ hpos
    let A' := A.image eU
    let B' := B.image eM
    have hdisj1 : ∀ U ∈ A', ∀ M ∈ B', matchCutCount U.val M ≠ 1 := by
      intro U hU M hM h1
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hU
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hM
      have hp := hpos i hi j hj
      dsimp only [S, matchingSlack] at hp
      rw [h1] at hp
      norm_num at hp
    have hsum_eq : A.sum (fun i => B.sum (fun j => W i j)) =
        cutClassMeasure n rCut 3 A' B' -
        ((400 : ℝ) / ((k : ℝ) ^ 2)) * cutClassMeasure n rCut k A' B' := by
      have hre : A.sum (fun i => B.sum (fun j => W i j)) =
          (A' ×ˢ B').sum (fun p => rothvossWeightMatrix n rCut k p.1 p.2) := by
        rw [Finset.sum_product]
        have h1 : A'.sum (fun U => B'.sum (fun M => rothvossWeightMatrix n rCut k U M)) =
            A.sum (fun i => B.sum (fun j => W i j)) := by
          rw [Finset.sum_image (fun a _ b _ h => eU.injective h)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_image (fun a _ b _ h => eM.injective h)]
        exact h1.symm
      rw [hre]
      unfold rothvossWeightMatrix cutClassMeasure
      rw [Finset.sum_sub_distrib]
      congr 1
      · rw [← Finset.sum_filter]
        have hfeq : ((A' ×ˢ B').filter fun p => matchCutCount p.1.val p.2 = 3) =
            (A' ×ˢ B') ∩ cutClass n rCut 3 := by
          ext p; simp [cutClass]
        rw [hfeq, Finset.sum_const, nsmul_eq_mul]
        ring
      · rw [← Finset.sum_filter]
        have hfeq : ((A' ×ˢ B').filter fun p => matchCutCount p.1.val p.2 = k) =
            (A' ×ˢ B') ∩ cutClass n rCut k := by
          ext p; simp [cutClass]
        rw [hfeq, Finset.sum_const, nsmul_eq_mul]
        ring
    rw [hsum_eq]
    linarith [hRect.rect_bound A' B' hdisj1]
  have hsep := fiorini_rothvoss_hyperplane_separation (n : ℝ) (Real.exp (-δ * (n : ℝ)))
    hS_le (Nat.cast_nonneg n) (Real.exp_pos _).le F W hrect_W
  have hge1 : (1 : ℝ) ≤ Finset.univ.sum (fun i => Finset.univ.sum (fun j => W i j * S i j)) := by
    have hre : Finset.univ.sum (fun i => Finset.univ.sum (fun j => W i j * S i j)) =
        Finset.univ.sum (fun U : OddCutDom n rCut =>
          Finset.univ.sum (fun M : PerfMatching n =>
            rothvossWeightMatrix n rCut k U M * (matchingSlack U.val M : ℝ))) := by
      rw [Fintype.sum_equiv eU _ (fun U => Finset.univ.sum (fun M =>
        rothvossWeightMatrix n rCut k U M * (matchingSlack U.val M : ℝ))) (fun i => by
        exact Fintype.sum_equiv eM _ _ (fun _ => rfl))]
    rw [hre]
    exact rothvoss_hyperplane_inner_prod_ge_one hkOdd hrOdd hk401 hkr hbound
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1_le : (1 : ℝ) ≤ (r : ℝ) * (n : ℝ) * Real.exp (-δ * (n : ℝ)) := le_trans hge1 hsep
  have hexp_pos : 0 < Real.exp (δ * (n : ℝ)) := Real.exp_pos _
  have hmul : Real.exp (δ * (n : ℝ)) ≤ (r : ℝ) * (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_right h1_le hexp_pos.le
    have hcancel : Real.exp (-δ * (n : ℝ)) * Real.exp (δ * (n : ℝ)) = 1 := by
      rw [← Real.exp_add]
      have : -δ * (n : ℝ) + δ * (n : ℝ) = 0 := by ring
      rw [this, Real.exp_zero]
    calc Real.exp (δ * (n : ℝ)) = 1 * Real.exp (δ * (n : ℝ)) := (one_mul _).symm
      _ ≤ (r : ℝ) * (n : ℝ) * Real.exp (-δ * (n : ℝ)) * Real.exp (δ * (n : ℝ)) := h
      _ = (r : ℝ) * (n : ℝ) * (Real.exp (-δ * (n : ℝ)) * Real.exp (δ * (n : ℝ))) := by ring
      _ = (r : ℝ) * (n : ℝ) := by rw [hcancel, mul_one]
  exact (div_le_iff₀ hn_pos).mpr hmul

/-- Braun–Pokutta (*SODA '15*, `doi:10.1137/1.9781611973730.57`) and Sinha (`arXiv:1711.10145`)
`(1 + ε)`-approximate LP extended-formulation corruption bound: any nonnegative matrix `S_eps`
approximating the matching polytope slack matrix to factor `(1 + ε)` (`2 / n ≤ ε ≤ 1`) satisfies
the lopsided common-information hyperplane separation bound yielding `C(n, ⌊α / ε⌋)` facets. -/
structure SinhaApproxCorruptionBound {R C : Nat} (n : Nat) (ε α : ℝ)
    (S_eps : Fin R → Fin C → ℝ) (W : Fin R → Fin C → ℝ) where
  -- Approximation tolerance in the matching regime `0 < ε ≤ 1`.
  ε_pos : 0 < ε
  -- Constant `α > 0` governing the binomial exponent `⌊α / ε⌋`.
  α_pos : 0 < α
  -- Upper bound `M_max` on entries of `S_eps`.
  M_max : ℝ
  -- Nonnegativity of `M_max`.
  M_max_pos : 0 < M_max
  -- Entrywise upper bound `S_eps i j ≤ M_max`.
  entry_le : ∀ i j, S_eps i j ≤ M_max
  -- Inner-product separation `⟨W, S_eps⟩ ≥ 1`.
  inner_ge_one : (1 : ℝ) ≤ Finset.univ.sum (fun i => Finset.univ.sum (fun j => W i j * S_eps i j))
  -- Zero-free rectangle cap `⟨W, 1_{A × B}⟩ ≤ 1 / (M_max * C(n, ⌊α / ε⌋))`.
  rect_cap : ∀ (A : Finset (Fin R)) (B : Finset (Fin C)),
    A.Nonempty → B.Nonempty → (∀ i ∈ A, ∀ j ∈ B, 0 < S_eps i j) →
    A.sum (fun i => B.sum (fun j => W i j)) ≤
      (1 : ℝ) / (M_max * ((Nat.choose n (Nat.floor (α / ε)) : Nat) : ℝ))
  -- Non-degeneracy of the binomial coefficient `1 ≤ C(n, ⌊α / ε⌋)`.
  choose_pos : 1 ≤ Nat.choose n (Nat.floor (α / ε))

/-- **Braun–Pokutta (*SODA '15*) & Sinha (`arXiv:1711.10145`) `(1 + ε)`-Approximation `LP-EF` Lower
Bound (`braun_pokutta_sinha_approx_matching_ef_lb`):**
no fully-polynomial size relaxation scheme (FPSRS) exists for `PM(K_{2n})`: every rank-`r`
nonnegative factorization of a `(1 + ε)`-approximate matching slack matrix satisfying
`SinhaApproxCorruptionBound` requires `Nat.choose n (Nat.floor (α / ε)) ≤ r`. -/
theorem braun_pokutta_sinha_approx_matching_ef_lb {R C n r : Nat} {ε α : ℝ}
    {S_eps W : Fin R → Fin C → ℝ}
    (hC : SinhaApproxCorruptionBound n ε α S_eps W)
    (F : NonnegMatFactor S_eps r) :
    (Nat.choose n (Nat.floor (α / ε)) : ℝ) ≤ (r : ℝ) := by
  have hch_pos : (0 : ℝ) < (Nat.choose n (Nat.floor (α / ε)) : ℝ) :=
    Nat.cast_pos.mpr hC.choose_pos
  have hdenom_pos : (0 : ℝ) < hC.M_max * (Nat.choose n (Nat.floor (α / ε)) : ℝ) :=
    mul_pos hC.M_max_pos hch_pos
  have hsep := fiorini_rothvoss_hyperplane_separation hC.M_max
    ((1 : ℝ) / (hC.M_max * (Nat.choose n (Nat.floor (α / ε)) : ℝ)))
    hC.entry_le hC.M_max_pos.le (div_nonneg zero_le_one hdenom_pos.le) F W hC.rect_cap
  have h1 : (1 : ℝ) ≤ (r : ℝ) * hC.M_max *
      ((1 : ℝ) / (hC.M_max * (Nat.choose n (Nat.floor (α / ε)) : ℝ))) :=
    le_trans hC.inner_ge_one hsep
  have hsimp : (r : ℝ) * hC.M_max *
      ((1 : ℝ) / (hC.M_max * (Nat.choose n (Nat.floor (α / ε)) : ℝ))) =
      (r : ℝ) / (Nat.choose n (Nat.floor (α / ε)) : ℝ) := by
    field_simp [hC.M_max_pos.ne', hch_pos.ne']
  rw [hsimp, one_le_div hch_pos] at h1
  exact h1

/-- **Open Frontier — Semidefinite Extension Complexity of Matching (`OpenMatchingPSDEFPoly`):**
Whether the perfect matching polytope `PM(K_{2n})` admits a polynomial-size semidefinite
extended formulation (`xc_{PSD}(PM(K_{2n})) = poly(n)`) remains a major **open problem**.
This proposition states the open polynomial-size PSD-EF question neutrally without claiming
either a proof or a refutation; we NEVER assert an SDP-EF lower bound for matching. -/
def OpenMatchingPSDEFPoly : Prop :=
  ∃ c k : Nat, ∀ n : Nat, 1 ≤ n →
    ∀ (rCut : Nat) (eU : Fin (Fintype.card (OddCutDom n rCut)) ≃ OddCutDom n rCut)
      (eM : Fin (Fintype.card (PerfMatching n)) ≃ PerfMatching n),
      Odd rCut →
      Nonempty (PSDMatFactor (fun i j => (matchingSlack (eU i).val (eM j) : ℝ))
        (c * (n + 1) ^ k))

/-- Honest structural contrast between `xc` and `xc_{PSD}` on `PM(K_{2n})`:
any size-`r` LP extended formulation immediately gives a size-`r` PSD extended formulation
(`xc_{PSD} ≤ xc`), while `OpenMatchingPSDEFPoly` itself remains unresolved. -/
theorem matching_lp_ef_embeds_in_psd_ef {n rCut r : Nat}
    (eU : Fin (Fintype.card (OddCutDom n rCut)) ≃ OddCutDom n rCut)
    (eM : Fin (Fintype.card (PerfMatching n)) ≃ PerfMatching n)
    (F : NonnegMatFactor (fun i j => (matchingSlack (eU i).val (eM j) : ℝ)) r) :
    Nonempty (PSDMatFactor (fun i j => (matchingSlack (eU i).val (eM j) : ℝ)) r) :=
  ⟨nonnegMatFactor_to_psdMatFactor F⟩

end PNP.RothvossMatchingPolytopeEFLBCore
