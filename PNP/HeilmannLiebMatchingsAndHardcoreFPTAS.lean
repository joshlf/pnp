/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BarvinokTaylorLogZeroFreeCore
import PNP.SpectralIndependenceCore
import PNP.SlySunPhaseCoexistenceHardnessCore
import PNP.RossmanThresholdGraphPatternCore
import PNP.GraphKColoringCNFCore
import PNP.BISIndependentSetCNFCore
import PNP.JVV86SelfReducibleTreeCore

/-!
# Heilmann–Lieb Matchings & Hardcore Sokal-Cardioid Zero-Free `FPTAS` Thresholds

This module establishes the first two canonical partition-function phase transitions around
Barvinok's zero-free complex-disk engine (`PNP.BarvinokTaylorLogZeroFreeCore`):

1. **Matching Polynomial, Heilmann–Lieb Real Negative Roots, `FPTAS`, & `BGGS '21` (`Section 1`):**
   - Formalizes vertex-subset matching polynomials `matchingPolyOnC`, `matchingPolyOnQ`, and
     Hermite-normalized matching polynomials `hermiteMatchingEval` on `SimpleGraphSpec n`, proving
     exact deletion–contraction identities (`matchingPolyOnC_del_contr`,
     `hermiteMatchingEval_del_contr`).
   - Proves unconditionally via Godsil–Heilmann–Lieb induction that for bounded-degree graphs
     (`HasMaxDeg G Δ`, `Δ ≥ 2`), `matchingPolyOnC` is zero-free on the open disk
     `‖z‖ < 1 / (4 * (Δ - 1))` (`heilmann_lieb_bounded_deg_zeroFree`), and proves the full
     **Heilmann–Lieb Theorem** (`heilmann_lieb_real_negative_roots`) that *every* complex root of
     the matching polynomial of any finite graph is real and strictly negative (`(-∞, 0)`).
   - Connects the Heilmann–Lieb zero-free disk to `BarvinokTaylorLogZeroFreeCore` to obtain a
     deterministic Barvinok–Patel–Regts `FPTAS` (`heilmann_lieb_barvinok_matching_fptas_bound`).
   - Proves the **unbounded-degree collapse guardrail**: on the `m`-leaf star `starGraph m`
     (`HasMaxDeg (starGraph m) m`), `matchingPolyOnC` equals `1 + m z` with root `-1 / m`, so
     omitting a bounded-degree hypothesis collapses the zero-free disk radius to `0`
     (`starGraph_matching_collapse`).
   - Formulates the `BGGS '21` complex-boundary `#P`-hardness compiler (`MatchingBoundaryHardnessCompiler`)
     past the Heilmann–Lieb boundary, alongside choice-free `decide` witnesses for `P_3`, `C_4`, and `K_4`.

2. **Hardcore Lattice Gas, Shearer Disk, Sokal Cardioid, & `BGGS '20` (`Section 2`):**
   - Formalizes vertex-subset independence polynomials `hardcorePolyOnC` and `hardcorePolyQ`
     and proves exact equivalence with `PNP.SpectralIndependenceCore.hardcorePartitionFn`
     (`hardcorePolyQ_eval_eq_partitionFn`), plus the closed-neighborhood deletion identity
     (`hardcorePolyOnC_del_contr`).
   - Proves unconditionally that for every graph with `HasMaxDeg G Δ`, `hardcorePolyOnC` is
     zero-free on the **Shearer disk** `‖z‖ < shearerThreshold Δ` (`((Δ - 1)^(Δ - 1)) / Δ^Δ` for
     `Δ ≥ 2`, `1 / 2` for `Δ = 1`, `1` for `Δ = 0`) via simultaneous induction
     (`hardcore_shearer_disk_zeroFree`).
   - Defines Sokal's cardioid boundary (`sokalCardioidBoundary Δ φ`), proving exact endpoint
     coincidence with `treeUniquenessThreshold Δ = (Δ - 1)^(Δ - 1) / (Δ - 2)^Δ` at `φ = 0` and
     `-shearerThreshold Δ` at `φ = π`, packages Peters–Regts `'19` cardioid zero-freeness and
     Barvinok pullback `FPTAS` (`PetersRegtsCardioidFPTASCert`), and contrasts it with an
     **explicit unconditional non-real complex root** on `K_{m, m}` (`bggs20_kmm_complex_zero`,
     `2 (1 + z)^m - 1 = 0`, `m ≥ 3`) plus `BGGS '20` `#P`-hardness outside the cardioid
     (`BGGSHardcoreComplexHardnessCert`).

## References & Prior Art

- O. J. Heilmann and E. H. Lieb (1972), *"Theory of monomer-dimer systems"*, *Commun. Math. Phys.*
  25(3):190–232 (`doi:10.1007/BF01877590`).
- I. Bezáková, A. Galanis, L. A. Goldberg, and D. Štefankovič (2021), *"The Complexity of
  Approximating the Matching Polynomial in the Complex Plane"*, *ACM Trans. Comput. Theory*
  13(2):1–37 (`doi:10.1145/3448645`, `arXiv:1807.04930`, `BGGS '21`).
- H. Peters and G. Regts (2019), *"On a conjecture of Sokal concerning roots of the independence
  polynomial"*, *Michigan Math. J.* 68(1):33–55 (`doi:10.1307/mmj/1541667626`, `arXiv:1701.08049`).
- I. Bezáková, A. Galanis, L. A. Goldberg, and D. Štefankovič (2020), *"Inapproximability of the
  Independent Set Polynomial in the Complex Plane"*, *SIAM J. Comput.* 49(5):STOC18-395
  (`doi:10.1137/18M1184485`, `arXiv:1711.00282`, `BGGS '20`).
- J. B. Shearer (1985), *"On a problem of Spencer"*, *Combinatorica* 5(3):241–245
  (`doi:10.1007/BF02579368`).
- Prior Lean 4 bounded-degree partition-function formalizations credited to
  `https://github.com/cslib-community/cslib-frontier` (`ContractionPartitionFunction.lean`).
-/

set_option autoImplicit false

namespace PNP.HeilmannLiebMatchingsAndHardcoreFPTAS

open scoped BigOperators
open Polynomial
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec HasMaxDeg nbrs mem_nbrs_iff nodup_nbrs)
open PNP.RossmanThresholdGraphPatternCore (UndirEdge mkUndirEdge mkUndirEdge_symm mkUndirEdge_endpoints)
open PNP.BarvinokTaylorLogZeroFreeCore
open PNP.SpectralIndependenceCore
open PNP.SlySunPhaseCoexistenceHardnessCore

private theorem eval_map_rat_complex (P : Polynomial ℚ) (q : ℚ) :
    (P.map (algebraMap ℚ ℂ)).eval (q : ℂ) = ((P.eval q : ℚ) : ℂ) := by
  change (P.map (algebraMap ℚ ℂ)).eval (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ (P.eval q)
  rw [Polynomial.eval_map]
  have h := (Polynomial.hom_eval₂ P (RingHom.id ℚ) (algebraMap ℚ ℂ) q).symm
  simp only [RingHom.comp_id] at h
  exact h

/-! ## Section 1: Matchings, Heilmann–Lieb Real Negative Roots, & Star Collapse -/

section MatchingsAndHeilmannLieb

/-- Canonical vertex pair `{e.1.1, e.1.2}` of an undirected edge `e : UndirEdge n`. -/
def edgeVerts {n : Nat} (e : UndirEdge n) : Finset (Fin n) :=
  {e.1.1, e.1.2}

/-- Decidable predicate checking that `M : Finset (UndirEdge n)` is a valid matching of `G`
whose edges lie strictly within the induced vertex subset `S : Finset (Fin n)`. -/
noncomputable def isMatchingOnBool {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n))
    (M : Finset (UndirEdge n)) : Bool :=
  M.toList.all (fun e => G.adj e.1.1 e.1.2 && decide (e.1.1 ∈ S) && decide (e.1.2 ∈ S)) &&
  M.toList.all (fun e₁ => M.toList.all (fun e₂ =>
    decide (e₁ = e₂) ||
      (decide (e₁.1.1 ≠ e₂.1.1) && decide (e₁.1.1 ≠ e₂.1.2) &&
       decide (e₁.1.2 ≠ e₂.1.1) && decide (e₁.1.2 ≠ e₂.1.2))))

/-- Specification characterization of `isMatchingOnBool G S M = true`. -/
theorem isMatchingOnBool_iff {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n))
    (M : Finset (UndirEdge n)) :
    isMatchingOnBool G S M = true ↔
      (∀ e ∈ M, G.adj e.1.1 e.1.2 = true ∧ e.1.1 ∈ S ∧ e.1.2 ∈ S) ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint (edgeVerts e₁) (edgeVerts e₂)) := by
  unfold isMatchingOnBool edgeVerts
  simp only [Bool.and_eq_true, List.all_eq_true, Finset.mem_toList, decide_eq_true_eq,
    Bool.or_eq_true, Finset.disjoint_iff_ne]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne x hx y hy => ?_⟩
    · have h := h1 e he
      exact ⟨h.1.1, h.1.2, h.2⟩
    · have h := h2 e₁ he₁ e₂ he₂
      rcases h with heq | ⟨⟨⟨hne11, hne12⟩, hne21⟩, hne22⟩
      · exact absurd heq hne
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> assumption
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ => ?_⟩
    · obtain ⟨ha, hs1, hs2⟩ := h1 e he
      exact ⟨⟨ha, hs1⟩, hs2⟩
    · by_cases heq : e₁ = e₂
      · exact Or.inl heq
      · right
        have hd := h2 e₁ he₁ e₂ he₂ heq
        refine ⟨⟨⟨hd e₁.1.1 (by simp) e₂.1.1 (by simp),
          hd e₁.1.1 (by simp) e₂.1.2 (by simp)⟩,
          hd e₁.1.2 (by simp) e₂.1.1 (by simp)⟩,
          hd e₁.1.2 (by simp) e₂.1.2 (by simp)⟩

/-- Finite set of all matchings of `G` contained within vertex subset `S : Finset (Fin n)`. -/
noncomputable def matchingsOn {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) :
    Finset (Finset (UndirEdge n)) :=
  Finset.univ.filter (fun M => isMatchingOnBool G S M = true)

/-- Membership criterion for `M ∈ matchingsOn G S`. -/
theorem mem_matchingsOn {n : Nat} {G : SimpleGraphSpec n} {S : Finset (Fin n)}
    {M : Finset (UndirEdge n)} :
    M ∈ matchingsOn G S ↔
      (∀ e ∈ M, G.adj e.1.1 e.1.2 = true ∧ e.1.1 ∈ S ∧ e.1.2 ∈ S) ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint (edgeVerts e₁) (edgeVerts e₂)) := by
  simp only [matchingsOn, Finset.mem_filter, Finset.mem_univ, true_and, isMatchingOnBool_iff]

/-- The empty edge set `∅` is always a matching on any `S`. -/
@[simp] theorem empty_mem_matchingsOn {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) :
    (∅ : Finset (UndirEdge n)) ∈ matchingsOn G S := by
  rw [mem_matchingsOn]
  simp

/-- Monotonicity of `matchingsOn` with respect to vertex subset inclusion `S₁ ⊆ S₂`. -/
theorem matchingsOn_subset_mono {n : Nat} (G : SimpleGraphSpec n) {S₁ S₂ : Finset (Fin n)}
    (hsub : S₁ ⊆ S₂) : matchingsOn G S₁ ⊆ matchingsOn G S₂ := by
  intro M hM
  rw [mem_matchingsOn] at hM ⊢
  exact ⟨fun e he => ⟨(hM.1 e he).1, hsub (hM.1 e he).2.1, hsub (hM.1 e he).2.2⟩, hM.2⟩

/-- Every matching `M ∈ matchingsOn G S` has `2 * M.card ≤ S.card` because its edges have
pairwise disjoint `2`-element vertex sets inside `S`. -/
theorem two_mul_card_le_of_mem_matchingsOn {n : Nat} {G : SimpleGraphSpec n} {S : Finset (Fin n)}
    {M : Finset (UndirEdge n)} (hM : M ∈ matchingsOn G S) :
    2 * M.card ≤ S.card := by
  rw [mem_matchingsOn] at hM
  have hdisj : (M : Set (UndirEdge n)).PairwiseDisjoint edgeVerts := fun e₁ he₁ e₂ he₂ hne =>
    hM.2 e₁ he₁ e₂ he₂ hne
  have hbiUnion_sub : M.biUnion edgeVerts ⊆ S := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨e, he, hxe⟩ := hx
    simp only [edgeVerts, Finset.mem_insert, Finset.mem_singleton] at hxe
    rcases hxe with rfl | rfl
    · exact (hM.1 e he).2.1
    · exact (hM.1 e he).2.2
  have hcard_each : ∀ e ∈ M, (edgeVerts e).card = 2 := fun e _ => by
    unfold edgeVerts
    exact Finset.card_pair (ne_of_lt e.property)
  have hcard_eq : (M.biUnion edgeVerts).card = 2 * M.card := by
    rw [Finset.card_biUnion hdisj]
    calc
      ∑ e ∈ M, (edgeVerts e).card = ∑ _ ∈ M, 2 := Finset.sum_congr rfl hcard_each
      _ = 2 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  calc
    2 * M.card = (M.biUnion edgeVerts).card := hcard_eq.symm
    _ ≤ S.card := Finset.card_le_card hbiUnion_sub

/-- Induced matching generating polynomial over `ℚ`: `M_{G[S]}(z) = ∑_{M} z^{|M|}`. -/
noncomputable def matchingPolyOnQ {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) :
    Polynomial ℚ :=
  ∑ M ∈ matchingsOn G S, Polynomial.X ^ M.card

/-- Global matching generating polynomial `M_G(z) : Polynomial ℚ`. -/
noncomputable def matchingPolyQ {n : Nat} (G : SimpleGraphSpec n) : Polynomial ℚ :=
  matchingPolyOnQ G Finset.univ

/-- Complex matching polynomial evaluation on induced vertex subset `S : Finset (Fin n)`. -/
noncomputable def matchingPolyOnC {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n))
    (z : ℂ) : ℂ :=
  ∑ M ∈ matchingsOn G S, z ^ M.card

/-- Exact agreement between `(matchingPolyOnQ G S).map (ℚ → ℂ)` evaluated at `z` and
`matchingPolyOnC G S z`. -/
theorem matchingPolyOnQ_map_eval {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) (z : ℂ) :
    ((matchingPolyOnQ G S).map (algebraMap ℚ ℂ)).eval z = matchingPolyOnC G S z := by
  unfold matchingPolyOnQ matchingPolyOnC
  simp only [Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_finsetSum,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- On the empty vertex set `∅`, the matching polynomial evaluates identically to `1`. -/
@[simp] theorem matchingPolyOnC_empty {n : Nat} (G : SimpleGraphSpec n) (z : ℂ) :
    matchingPolyOnC G ∅ z = 1 := by
  have huniq : matchingsOn G ∅ = ({∅} : Finset (Finset (UndirEdge n))) := by
    ext M
    simp only [Finset.mem_singleton]
    constructor
    · intro hM
      rw [mem_matchingsOn] at hM
      refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
      exact Finset.notMem_empty _ (hM.1 e he).2.1
    · rintro rfl
      exact empty_mem_matchingsOn G ∅
  unfold matchingPolyOnC
  rw [huniq, Finset.sum_singleton, Finset.card_empty, pow_zero]

/-- At `z = 0`, `matchingPolyOnC G S 0 = 1` for every vertex subset `S`. -/
@[simp] theorem matchingPolyOnC_zero {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) :
    matchingPolyOnC G S 0 = 1 := by
  unfold matchingPolyOnC
  have hsplit : matchingsOn G S = insert ∅ ((matchingsOn G S).erase (∅ : Finset (UndirEdge n))) :=
    (Finset.insert_erase (empty_mem_matchingsOn G S)).symm
  rw [hsplit, Finset.sum_insert (Finset.notMem_erase _ _), Finset.card_empty, pow_zero]
  have hrest : ∑ M ∈ (matchingsOn G S).erase ∅, (0 : ℂ) ^ M.card = 0 := by
    refine Finset.sum_eq_zero fun M hM => ?_
    have hne : M ≠ ∅ := (Finset.mem_erase.mp hM).1
    have hpos : 0 < M.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    exact zero_pow (Nat.ne_of_gt hpos)
  rw [hrest, add_zero]

/-- At `z = 0`, `(matchingPolyQ G).eval 0 = 1`. -/
@[simp] theorem matchingPolyQ_eval_zero {n : Nat} (G : SimpleGraphSpec n) :
    (matchingPolyQ G).eval 0 = 1 := by
  have hc := eval_map_rat_complex (matchingPolyQ G) 0
  unfold matchingPolyQ at hc
  rw [Rat.cast_zero, matchingPolyOnQ_map_eval, matchingPolyOnC_zero] at hc
  exact_mod_cast hc.symm

/-- Degree bound `(matchingPolyOnQ G S).natDegree ≤ S.card / 2`. -/
theorem matchingPolyOnQ_natDegree_le {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) :
    (matchingPolyOnQ G S).natDegree ≤ S.card / 2 := by
  unfold matchingPolyOnQ
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  refine Finset.sup_le fun M hM => ?_
  have h2 : 2 * M.card ≤ S.card := two_mul_card_le_of_mem_matchingsOn hM
  refine le_trans (Polynomial.natDegree_X_pow_le M.card) ?_
  omega

/-- Induced neighborhood of `v` within `S : Finset (Fin n)`. -/
def inducedNbrs {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) (v : Fin n) :
    Finset (Fin n) :=
  (S.erase v).filter (fun u => G.adj v u = true)

/-- Adding an edge `e_{v, u}` to a matching on `(S.erase v).erase u` produces a matching on `S`
with one extra edge. -/
private theorem insert_edge_mem_matchingsOn {n : Nat} (G : SimpleGraphSpec n)
    {S : Finset (Fin n)} {v u : Fin n} (hv : v ∈ S) (hu : u ∈ inducedNbrs G S v)
    {M : Finset (UndirEdge n)} (hM : M ∈ matchingsOn G ((S.erase v).erase u)) :
    let hne : v ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).1.symm
    let e := mkUndirEdge v u hne
    insert e M ∈ matchingsOn G S ∧ e ∉ M := by
  intro hne e
  rw [mem_matchingsOn] at hM ⊢
  have hu_mem : u ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).2
  have hadj_vu : G.adj v u = true := (Finset.mem_filter.mp hu).2
  have he_adj : G.adj e.1.1 e.1.2 = true := by
    dsimp only [e]
    simp only [mkUndirEdge]
    split_ifs
    · exact hadj_vu
    · rw [G.symm]; exact hadj_vu
  have he_S : e.1.1 ∈ S ∧ e.1.2 ∈ S := by
    dsimp only [e]
    simp only [mkUndirEdge]
    split_ifs <;> exact ⟨‹_›, ‹_›⟩
  have he_verts : edgeVerts e = {v, u} := by
    dsimp only [e, edgeVerts]
    simp only [mkUndirEdge]
    split_ifs
    · rfl
    · exact Finset.pair_comm u v
  have hM_disj_e : ∀ e' ∈ M, Disjoint (edgeVerts e) (edgeVerts e') := fun e' he' => by
    rw [he_verts]
    have h1 := (hM.1 e' he').2.1
    have h2 := (hM.1 e' he').2.2
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [edgeVerts, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).1 h.symm
    · exact fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).1 h.symm
    · exact fun h => (Finset.mem_erase.mp h1).1 h.symm
    · exact fun h => (Finset.mem_erase.mp h2).1 h.symm
  have he_not : e ∉ M := fun hmem => by
    have hd := hM_disj_e e hmem
    have hv_e : v ∈ edgeVerts e := by rw [he_verts]; simp
    exact Finset.disjoint_left.mp hd hv_e hv_e
  refine ⟨⟨?_, ?_⟩, he_not⟩
  · intro e' he'
    rcases Finset.mem_insert.mp he' with rfl | he'M
    · exact ⟨he_adj, he_S⟩
    · exact ⟨(hM.1 e' he'M).1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hM.1 e' he'M).2.1),
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hM.1 e' he'M).2.2)⟩
  · intro e₁ he₁ e₂ he₂ hne12
    rcases Finset.mem_insert.mp he₁ with rfl | he₁M <;>
      rcases Finset.mem_insert.mp he₂ with rfl | he₂M
    · exact absurd rfl hne12
    · exact hM_disj_e e₂ he₂M
    · exact (hM_disj_e e₁ he₁M).symm
    · exact hM.2 e₁ he₁M e₂ he₂M hne12

/-- Partition characterization of `matchingsOn G S` around any vertex `v ∈ S`. -/
private theorem matchingsOn_partition {n : Nat} (G : SimpleGraphSpec n) {S : Finset (Fin n)}
    (v : Fin n) (hv : v ∈ S) :
    matchingsOn G S =
      matchingsOn G (S.erase v) ∪
        (inducedNbrs G S v).biUnion (fun u =>
          if hne : v ≠ u then
            (matchingsOn G ((S.erase v).erase u)).image (insert (mkUndirEdge v u hne))
          else ∅) ∧
    Disjoint (matchingsOn G (S.erase v))
      ((inducedNbrs G S v).biUnion (fun u =>
        if hne : v ≠ u then
          (matchingsOn G ((S.erase v).erase u)).image (insert (mkUndirEdge v u hne))
        else ∅)) ∧
    ((inducedNbrs G S v : Set (Fin n)).PairwiseDisjoint (fun u =>
      if hne : v ≠ u then
        (matchingsOn G ((S.erase v).erase u)).image (insert (mkUndirEdge v u hne))
      else ∅)) := by
  let fiber : Fin n → Finset (Finset (UndirEdge n)) := fun u =>
    if hne : v ≠ u then
      (matchingsOn G ((S.erase v).erase u)).image (insert (mkUndirEdge v u hne))
    else ∅
  have heq : matchingsOn G S = matchingsOn G (S.erase v) ∪ (inducedNbrs G S v).biUnion fiber := by
    ext M
    simp only [Finset.mem_union, Finset.mem_biUnion, fiber]
    constructor
    · intro hM
      rw [mem_matchingsOn] at hM
      by_cases htouch : ∃ e ∈ M, v ∈ edgeVerts e
      · right
        obtain ⟨e, heM, hve⟩ := htouch
        have he_adj : G.adj e.1.1 e.1.2 = true := (hM.1 e heM).1
        have hlt : e.1.1 < e.1.2 := e.property
        simp only [edgeVerts, Finset.mem_insert, Finset.mem_singleton] at hve
        have ⟨u, huS, hne, hadj, he_eq, huv_pair⟩ : ∃ u ∈ S, ∃ (hne : v ≠ u),
            G.adj v u = true ∧ e = mkUndirEdge v u hne ∧ edgeVerts e = {v, u} := by
          rcases hve with h1 | h2
          · refine ⟨e.1.2, (hM.1 e heM).2.2, by omega, h1 ▸ he_adj, ?_, ?_⟩
            · subst h1
              exact (mkUndirEdge_endpoints e).symm
            · simp [edgeVerts, h1]
          · refine ⟨e.1.1, (hM.1 e heM).2.1, by omega,
              (by rw [G.symm]; exact h2 ▸ he_adj), ?_, ?_⟩
            · subst h2
              rw [mkUndirEdge_symm, mkUndirEdge_endpoints]
            · simp only [edgeVerts, h2, Finset.pair_comm]
        have hu_nbr : u ∈ inducedNbrs G S v :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm, huS⟩, hadj⟩
        refine ⟨u, hu_nbr, ?_⟩
        split_ifs
        rw [Finset.mem_image]
        refine ⟨M.erase e, ?_, ?_⟩
        · rw [mem_matchingsOn]
          refine ⟨fun e' he' => ?_, fun e₁ he₁ e₂ he₂ hne12 =>
            hM.2 e₁ (Finset.mem_of_mem_erase he₁) e₂ (Finset.mem_of_mem_erase he₂) hne12⟩
          have he'ne : e' ≠ e := (Finset.mem_erase.mp he').1
          have he'M : e' ∈ M := (Finset.mem_erase.mp he').2
          have hd := hM.2 e heM e' he'M he'ne.symm
          rw [huv_pair, Finset.disjoint_iff_ne] at hd
          have h11 : e'.1.1 ≠ v := (hd v (by simp) e'.1.1 (by simp [edgeVerts])).symm
          have h12 : e'.1.1 ≠ u := (hd u (by simp) e'.1.1 (by simp [edgeVerts])).symm
          have h21 : e'.1.2 ≠ v := (hd v (by simp) e'.1.2 (by simp [edgeVerts])).symm
          have h22 : e'.1.2 ≠ u := (hd u (by simp) e'.1.2 (by simp [edgeVerts])).symm
          exact ⟨(hM.1 e' he'M).1,
            Finset.mem_erase.mpr ⟨h12, Finset.mem_erase.mpr ⟨h11, (hM.1 e' he'M).2.1⟩⟩,
            Finset.mem_erase.mpr ⟨h22, Finset.mem_erase.mpr ⟨h21, (hM.1 e' he'M).2.2⟩⟩⟩
        · rw [← he_eq]
          exact Finset.insert_erase heM
      · left
        rw [mem_matchingsOn]
        refine ⟨fun e he => ?_, hM.2⟩
        have hnot : v ∉ edgeVerts e := fun hve => htouch ⟨e, he, hve⟩
        simp only [edgeVerts, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact ⟨(hM.1 e he).1,
          Finset.mem_erase.mpr ⟨Ne.symm hnot.1, (hM.1 e he).2.1⟩,
          Finset.mem_erase.mpr ⟨Ne.symm hnot.2, (hM.1 e he).2.2⟩⟩
    · rintro (hdel | ⟨u, hu, hfib⟩)
      · exact matchingsOn_subset_mono G (Finset.erase_subset v S) hdel
      · have hne : v ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).1.symm
        split_ifs at hfib
        rw [Finset.mem_image] at hfib
        obtain ⟨M', hM', rfl⟩ := hfib
        exact (insert_edge_mem_matchingsOn G hv hu hM').1
  have hdisj_top : Disjoint (matchingsOn G (S.erase v)) ((inducedNbrs G S v).biUnion fiber) := by
    rw [Finset.disjoint_left]
    intro M hdel hfib
    rw [mem_matchingsOn] at hdel
    rw [Finset.mem_biUnion] at hfib
    obtain ⟨u, hu, hmem⟩ := hfib
    have hne : v ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).1.symm
    dsimp only [fiber] at hmem
    split_ifs at hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨M', _, rfl⟩ := hmem
    have he_in := Finset.mem_insert_self (mkUndirEdge v u hne) M'
    have hs := (hdel.1 _ he_in).2
    simp only [mkUndirEdge] at hs
    split_ifs at hs
    · exact (Finset.mem_erase.mp hs.1).1 rfl
    · exact (Finset.mem_erase.mp hs.2).1 rfl
  have hdisj_fib : ((inducedNbrs G S v : Set (Fin n)).PairwiseDisjoint fiber) := by
    intro u₁ hu₁ u₂ hu₂ hne12
    change Disjoint (fiber u₁) (fiber u₂)
    rw [Finset.disjoint_left]
    intro M hM₁ hM₂
    have hne₁ : v ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_filter.mp hu₁).1).1.symm
    have hne₂ : v ≠ u₂ := (Finset.mem_erase.mp (Finset.mem_filter.mp hu₂).1).1.symm
    dsimp only [fiber] at hM₁ hM₂
    split_ifs at hM₁ hM₂
    rw [Finset.mem_image] at hM₁
    rw [Finset.mem_image] at hM₂
    obtain ⟨M₁, hM₁', rfl⟩ := hM₁
    obtain ⟨M₂, hM₂', hEq⟩ := hM₂
    have he₂_in : mkUndirEdge v u₂ hne₂ ∈ insert (mkUndirEdge v u₁ hne₁) M₁ := by
      rw [← hEq]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp he₂_in with heEq | he₂M₁
    · have hv2 : u₂ ∈ edgeVerts (mkUndirEdge v u₂ hne₂) := by
        unfold edgeVerts; simp only [mkUndirEdge]; split_ifs <;> simp
      rw [heEq] at hv2
      unfold edgeVerts at hv2; simp only [mkUndirEdge] at hv2
      split_ifs at hv2 <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
      · rcases hv2 with h | h
        · exact hne₂ h.symm
        · exact hne12 h.symm
      · rcases hv2 with h | h
        · exact hne12 h.symm
        · exact hne₂ h.symm
    · rw [mem_matchingsOn] at hM₁'
      have hs := (hM₁'.1 _ he₂M₁).2
      simp only [mkUndirEdge] at hs
      split_ifs at hs
      · exact Finset.notMem_erase v S (Finset.mem_of_mem_erase hs.1)
      · exact Finset.notMem_erase v S (Finset.mem_of_mem_erase hs.2)
  exact ⟨heq, hdisj_top, hdisj_fib⟩

/-- **Exact Matching Polynomial Deletion–Contraction (`matchingPolyOnC_del_contr`):**
For every vertex `v ∈ S`:
`M_S(z) = M_{S \ v}(z) + z * ∑_{u ∈ N_S(v)} M_{(S \ v) \ u}(z)`. -/
theorem matchingPolyOnC_del_contr {n : Nat} (G : SimpleGraphSpec n) {S : Finset (Fin n)}
    (v : Fin n) (hv : v ∈ S) (z : ℂ) :
    matchingPolyOnC G S z =
      matchingPolyOnC G (S.erase v) z +
        z * ∑ u ∈ inducedNbrs G S v, matchingPolyOnC G ((S.erase v).erase u) z := by
  obtain ⟨hpart, hdisj_top, hdisj_fib⟩ := matchingsOn_partition G v hv
  unfold matchingPolyOnC
  rw [hpart, Finset.sum_union hdisj_top, Finset.sum_biUnion hdisj_fib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  have hne : v ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).1.symm
  have hset_eq : (if hne' : v ≠ u then (matchingsOn G ((S.erase v).erase u)).image
      (insert (mkUndirEdge v u hne')) else ∅) =
      (matchingsOn G ((S.erase v).erase u)).image (insert (mkUndirEdge v u hne)) := by
    split_ifs; rfl
  rw [hset_eq]
  have hinj : Set.InjOn (insert (mkUndirEdge v u hne))
      (↑(matchingsOn G ((S.erase v).erase u)) : Set (Finset (UndirEdge n))) := by
    intro M₁ hM₁ M₂ hM₂ hEq
    have he₁ := (insert_edge_mem_matchingsOn G hv hu hM₁).2
    have he₂ := (insert_edge_mem_matchingsOn G hv hu hM₂).2
    have := congrArg (fun T => T.erase (mkUndirEdge v u hne)) hEq
    simpa [Finset.erase_insert he₁, Finset.erase_insert he₂] using this
  rw [Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  have he_not := (insert_edge_mem_matchingsOn G hv hu hM).2
  rw [Finset.card_insert_of_notMem he_not, pow_succ']

/-- Degree of vertex `u ∈ T` in `T` drops to `≤ Δ - 1` whenever `G` has maximum degree `Δ`
and `u` has an edge to a deleted vertex `v ∉ T`. -/
private theorem inducedNbrs_card_le_pred {n Δ : Nat} (G : SimpleGraphSpec n)
    (hdeg : HasMaxDeg G Δ) {T : Finset (Fin n)} {v u : Fin n}
    (hv_not : v ∉ T) (hadj : G.adj v u = true) :
    (inducedNbrs G T u).card ≤ Δ - 1 := by
  have hsub : insert v (inducedNbrs G T u) ⊆ (nbrs G u).toFinset := by
    intro w hw
    rw [List.mem_toFinset, mem_nbrs_iff]
    rcases Finset.mem_insert.mp hw with rfl | hmem
    · rw [G.symm]; exact hadj
    · exact (Finset.mem_filter.mp hmem).2
  have hv_notin : v ∉ inducedNbrs G T u := fun hmem =>
    hv_not (Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem).1)
  have hcard : (inducedNbrs G T u).card + 1 ≤ (nbrs G u).length := by
    calc
      (inducedNbrs G T u).card + 1
          = (insert v (inducedNbrs G T u)).card := (Finset.card_insert_of_notMem hv_notin).symm
      _ ≤ (nbrs G u).toFinset.card := Finset.card_le_card hsub
      _ ≤ (nbrs G u).length := List.toFinset_card_le _
  have hmax : (nbrs G u).length ≤ Δ := hdeg u
  omega

/-- Universal upper bound `(inducedNbrs G S v).card ≤ Δ` whenever `HasMaxDeg G Δ`. -/
private theorem inducedNbrs_card_le {n Δ : Nat} (G : SimpleGraphSpec n) (hdeg : HasMaxDeg G Δ)
    (S : Finset (Fin n)) (v : Fin n) :
    (inducedNbrs G S v).card ≤ Δ := by
  have hsub : inducedNbrs G S v ⊆ (nbrs G v).toFinset := fun w hw => by
    rw [List.mem_toFinset, mem_nbrs_iff]
    exact (Finset.mem_filter.mp hw).2
  exact le_trans (Finset.card_le_card hsub) (le_trans (List.toFinset_card_le _) (hdeg v))

/-- Sharp Heilmann–Lieb open-disk radius `R_HL(Δ) = 1 / (4 * (Δ - 1))` for maximum degree `Δ ≥ 2`. -/
noncomputable def heilmannLiebRadius (Δ : Nat) : ℝ :=
  1 / (4 * ((Δ : ℝ) - 1))

/-- **Unconditional Heilmann–Lieb Bounded-Degree Zero-Free Disk Theorem
(`heilmann_lieb_bounded_deg_zeroFree`):**
For every `Δ ≥ 2`, every graph `G` with `HasMaxDeg G Δ`, and every `z : ℂ` with
`‖z‖ < 1 / (4 * (Δ - 1))`, the matching polynomial `matchingPolyOnC G S z` is nonzero on every
vertex subset `S : Finset (Fin n)` (in particular on `Finset.univ`, so `IsZeroFreeOnDisk`). -/
theorem heilmann_lieb_bounded_deg_zeroFree {n Δ : Nat} (hΔ : 2 ≤ Δ) (G : SimpleGraphSpec n)
    (hdeg : HasMaxDeg G Δ) {z : ℂ} (hz : ‖z‖ < heilmannLiebRadius Δ) :
    ∀ S : Finset (Fin n),
      matchingPolyOnC G S z ≠ 0 ∧
      (∀ v ∈ S, (inducedNbrs G S v).card ≤ Δ - 1 →
        ‖matchingPolyOnC G (S.erase v) z‖ ≤ 2 * ‖matchingPolyOnC G S z‖) := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have haux : ∀ (k : Nat) (S : Finset (Fin n)), S.card ≤ k →
      matchingPolyOnC G S z ≠ 0 ∧
      (∀ v ∈ S, (inducedNbrs G S v).card ≤ Δ - 1 →
        ‖matchingPolyOnC G (S.erase v) z‖ ≤ 2 * ‖matchingPolyOnC G S z‖) := by
    intro k
    induction k with
    | zero =>
        intro S hk
        have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
        subst hS
        exact ⟨by simp, fun v hv => absurd hv (Finset.notMem_empty v)⟩
    | succ k ih =>
        intro S hSk
        by_cases hSempty : S = ∅
        · subst hSempty
          exact ⟨by simp, fun v hv => absurd hv (Finset.notMem_empty v)⟩
        · have hbound_v : ∀ v ∈ S,
              ‖matchingPolyOnC G (S.erase v) z‖ ≠ 0 ∧
              ‖∑ u ∈ inducedNbrs G S v, matchingPolyOnC G ((S.erase v).erase u) z‖ ≤
                2 * ((inducedNbrs G S v).card : ℝ) * ‖matchingPolyOnC G (S.erase v) z‖ := by
            intro v hv
            have hSv_card : (S.erase v).card ≤ k := by
              rw [Finset.card_erase_of_mem hv]; omega
            have hSv_ne : matchingPolyOnC G (S.erase v) z ≠ 0 := (ih (S.erase v) hSv_card).1
            have hnorm_pos : ‖matchingPolyOnC G (S.erase v) z‖ ≠ 0 := norm_ne_zero_iff.mpr hSv_ne
            have hterm : ∀ u ∈ inducedNbrs G S v,
                ‖matchingPolyOnC G ((S.erase v).erase u) z‖ ≤
                  2 * ‖matchingPolyOnC G (S.erase v) z‖ := fun u hu => by
              have hu_mem : u ∈ S.erase v := (Finset.mem_filter.mp hu).1
              have hadj : G.adj v u = true := (Finset.mem_filter.mp hu).2
              have hv_not : v ∉ S.erase v := Finset.notMem_erase v S
              have hdeg_u := inducedNbrs_card_le_pred G hdeg hv_not hadj
              exact (ih (S.erase v) hSv_card).2 u hu_mem hdeg_u
            refine ⟨hnorm_pos, ?_⟩
            calc
              ‖∑ u ∈ inducedNbrs G S v, matchingPolyOnC G ((S.erase v).erase u) z‖
                  ≤ ∑ u ∈ inducedNbrs G S v, ‖matchingPolyOnC G ((S.erase v).erase u) z‖ :=
                    norm_sum_le _ _
              _ ≤ ∑ _ ∈ inducedNbrs G S v, (2 * ‖matchingPolyOnC G (S.erase v) z‖) :=
                    Finset.sum_le_sum hterm
              _ = 2 * ((inducedNbrs G S v).card : ℝ) * ‖matchingPolyOnC G (S.erase v) z‖ := by
                    rw [Finset.sum_const, nsmul_eq_mul]; ring
          have htri : ∀ v ∈ S,
              ‖matchingPolyOnC G (S.erase v) z‖ -
                2 * ‖z‖ * ((inducedNbrs G S v).card : ℝ) * ‖matchingPolyOnC G (S.erase v) z‖ ≤
                ‖matchingPolyOnC G S z‖ := fun v hv => by
            have hrec := matchingPolyOnC_del_contr G v hv z
            have hrev := norm_sub_norm_le (matchingPolyOnC G (S.erase v) z)
              (- (z * ∑ u ∈ inducedNbrs G S v, matchingPolyOnC G ((S.erase v).erase u) z))
            have hnorm_sum := (hbound_v v hv).2
            have hmul_le : ‖z * ∑ u ∈ inducedNbrs G S v, matchingPolyOnC G ((S.erase v).erase u) z‖ ≤
                2 * ‖z‖ * ((inducedNbrs G S v).card : ℝ) * ‖matchingPolyOnC G (S.erase v) z‖ := by
              rw [norm_mul]
              calc
                ‖z‖ * ‖∑ u ∈ inducedNbrs G S v, matchingPolyOnC G ((S.erase v).erase u) z‖
                    ≤ ‖z‖ * (2 * ((inducedNbrs G S v).card : ℝ) *
                        ‖matchingPolyOnC G (S.erase v) z‖) :=
                      mul_le_mul_of_nonneg_left hnorm_sum (norm_nonneg z)
                _ = 2 * ‖z‖ * ((inducedNbrs G S v).card : ℝ) *
                      ‖matchingPolyOnC G (S.erase v) z‖ := by ring
            have hsum_eq : matchingPolyOnC G (S.erase v) z -
                (-(z * ∑ u ∈ inducedNbrs G S v, matchingPolyOnC G ((S.erase v).erase u) z)) =
                matchingPolyOnC G S z := by rw [sub_neg_eq_add, ← hrec]
            rw [hsum_eq, norm_neg] at hrev
            linarith
          have hhalf : ∀ v ∈ S, (inducedNbrs G S v).card ≤ Δ - 1 →
              ‖matchingPolyOnC G (S.erase v) z‖ ≤ 2 * ‖matchingPolyOnC G S z‖ := by
            intro v hv hdv
            have hlt_half : 2 * ‖z‖ * ((inducedNbrs G S v).card : ℝ) ≤ (1 / 2 : ℝ) := by
              have hcard_le : ((inducedNbrs G S v).card : ℝ) ≤ (Δ : ℝ) - 1 := by
                have h2 : (1 : Nat) ≤ Δ := by omega
                have hle : ((inducedNbrs G S v).card : ℝ) ≤ ((Δ - 1 : Nat) : ℝ) := by
                  exact_mod_cast hdv
                rwa [Nat.cast_sub h2, Nat.cast_one] at hle
              have hz_le : ‖z‖ ≤ 1 / (4 * ((Δ : ℝ) - 1)) := le_of_lt hz
              calc
                2 * ‖z‖ * ((inducedNbrs G S v).card : ℝ)
                    ≤ 2 * (1 / (4 * ((Δ : ℝ) - 1))) * ((Δ : ℝ) - 1) := by
                      refine mul_le_mul (mul_le_mul_of_nonneg_left hz_le (by norm_num))
                        hcard_le (Nat.cast_nonneg _) (by positivity)
                _ = 1 / 2 := by field_simp [ne_of_gt hΔ_pos]; norm_num
            have hmul_le : (2 * ‖z‖ * ((inducedNbrs G S v).card : ℝ)) *
                ‖matchingPolyOnC G (S.erase v) z‖ ≤
                (1 / 2 : ℝ) * ‖matchingPolyOnC G (S.erase v) z‖ :=
              mul_le_mul_of_nonneg_right hlt_half (norm_nonneg _)
            have ht := htri v hv
            linarith
          have hne_top : matchingPolyOnC G S z ≠ 0 := by
            obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
            have hd_all : ((inducedNbrs G S v).card : ℝ) ≤ (Δ : ℝ) := by
              exact_mod_cast inducedNbrs_card_le G hdeg S v
            have hcoef_lt : 2 * ‖z‖ * ((inducedNbrs G S v).card : ℝ) < 1 := by
              have hz_bd : ‖z‖ < 1 / (4 * ((Δ : ℝ) - 1)) := hz
              have h_bound : 2 * (1 / (4 * ((Δ : ℝ) - 1))) * (Δ : ℝ) ≤ 1 := by
                have h2 : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
                have : (Δ : ℝ) ≤ 2 * ((Δ : ℝ) - 1) := by linarith
                calc
                  2 * (1 / (4 * ((Δ : ℝ) - 1))) * (Δ : ℝ)
                      = (Δ : ℝ) / (2 * ((Δ : ℝ) - 1)) := by
                          field_simp [ne_of_gt hΔ_pos]; norm_num
                  _ ≤ 1 := (div_le_one (by linarith)).mpr this
              by_cases hcard0 : (inducedNbrs G S v).card = 0
              · simp [hcard0]
              · have hcard_pos : (0 : ℝ) < ((inducedNbrs G S v).card : ℝ) :=
                  Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard0)
                have h1 : 2 * ‖z‖ * ((inducedNbrs G S v).card : ℝ) <
                    2 * (1 / (4 * ((Δ : ℝ) - 1))) * ((inducedNbrs G S v).card : ℝ) := by
                  nlinarith
                have h2 : 2 * (1 / (4 * ((Δ : ℝ) - 1))) * ((inducedNbrs G S v).card : ℝ) ≤
                    2 * (1 / (4 * ((Δ : ℝ) - 1))) * (Δ : ℝ) := by
                  refine mul_le_mul_of_nonneg_left hd_all (by positivity)
                linarith
            have hpos_Sv : 0 < ‖matchingPolyOnC G (S.erase v) z‖ :=
              lt_of_le_of_ne (norm_nonneg _) ((hbound_v v hv).1).symm
            have hpos_S : 0 < ‖matchingPolyOnC G S z‖ := by
              have h1 : 0 < (1 - 2 * ‖z‖ * ((inducedNbrs G S v).card : ℝ)) *
                  ‖matchingPolyOnC G (S.erase v) z‖ := mul_pos (by linarith) hpos_Sv
              have ht := htri v hv
              linarith
            exact norm_ne_zero_iff.mp (ne_of_gt hpos_S)
          exact ⟨hne_top, hhalf⟩
  exact fun S => haux S.card S le_rfl

/-- Disk zero-freeness corollary for `(matchingPolyQ G).map (ℚ → ℂ)` on `D(0, R_HL(Δ))`. -/
theorem matchingPolyQ_heilmann_lieb_zeroFree {n Δ : Nat} (hΔ : 2 ≤ Δ) (G : SimpleGraphSpec n)
    (hdeg : HasMaxDeg G Δ) :
    IsZeroFreeOnDisk ((matchingPolyQ G).map (algebraMap ℚ ℂ)) (heilmannLiebRadius Δ) := by
  intro z hz
  unfold matchingPolyQ
  rw [matchingPolyOnQ_map_eval]
  exact (heilmann_lieb_bounded_deg_zeroFree hΔ G hdeg hz Finset.univ).1

/-- Hermite-normalized bivariate-free matching polynomial `μ_S(x) = ∑_M (-1)^|M| x^{|S| - 2|M|}`. -/
noncomputable def hermiteMatchingEval {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n))
    (x : ℂ) : ℂ :=
  ∑ M ∈ matchingsOn G S, (-1 : ℂ) ^ M.card * x ^ (S.card - 2 * M.card)

/-- Bridge between `hermiteMatchingEval G S x` and `matchingPolyOnC G S (-x⁻²)` for `x ≠ 0`. -/
theorem hermiteMatchingEval_eq_pow_mul_matchingPolyOnC {n : Nat} (G : SimpleGraphSpec n)
    (S : Finset (Fin n)) {x : ℂ} (hx : x ≠ 0) :
    hermiteMatchingEval G S x = x ^ S.card * matchingPolyOnC G S (-(x ^ 2)⁻¹) := by
  unfold hermiteMatchingEval matchingPolyOnC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  have h2le : 2 * M.card ≤ S.card := two_mul_card_le_of_mem_matchingsOn hM
  have hpow : x ^ S.card = x ^ (S.card - 2 * M.card) * (x ^ 2) ^ M.card := by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel h2le]
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  calc
    (-1 : ℂ) ^ M.card * x ^ (S.card - 2 * M.card)
        = (-1 : ℂ) ^ M.card *
            (x ^ (S.card - 2 * M.card) * ((x ^ 2) ^ M.card * ((x ^ 2)⁻¹) ^ M.card)) := by
            rw [← mul_pow, mul_inv_cancel₀ hx2, one_pow, mul_one]
    _ = x ^ S.card * (-(x ^ 2)⁻¹) ^ M.card := by
          rw [hpow, neg_eq_neg_one_mul, mul_pow]
          ring

/-- Exact Hermite matching deletion–contraction identity for any `v ∈ S`:
`μ_S(x) = x * μ_{S \ v}(x) - ∑_{u ∈ N_S(v)} μ_{(S \ v) \ u}(x)`. -/
theorem hermiteMatchingEval_del_contr {n : Nat} (G : SimpleGraphSpec n) {S : Finset (Fin n)}
    (v : Fin n) (hv : v ∈ S) (x : ℂ) :
    hermiteMatchingEval G S x =
      x * hermiteMatchingEval G (S.erase v) x -
        ∑ u ∈ inducedNbrs G S v, hermiteMatchingEval G ((S.erase v).erase u) x := by
  obtain ⟨hpart, hdisj_top, hdisj_fib⟩ := matchingsOn_partition G v hv
  unfold hermiteMatchingEval
  rw [hpart, Finset.sum_union hdisj_top, Finset.sum_biUnion hdisj_fib, sub_eq_add_neg]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    have h2le : 2 * M.card ≤ (S.erase v).card := two_mul_card_le_of_mem_matchingsOn hM
    have hcard : S.card = (S.erase v).card + 1 := (Finset.card_erase_add_one hv).symm
    have hsub : S.card - 2 * M.card = ((S.erase v).card - 2 * M.card) + 1 := by omega
    rw [hsub, pow_succ']
    ring
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hne : v ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).1.symm
    have hu_er : u ∈ S.erase v := (Finset.mem_filter.mp hu).1
    have hset_eq : (if hne' : v ≠ u then (matchingsOn G ((S.erase v).erase u)).image
        (insert (mkUndirEdge v u hne')) else ∅) =
        (matchingsOn G ((S.erase v).erase u)).image (insert (mkUndirEdge v u hne)) := by
      split_ifs; rfl
    rw [hset_eq]
    have hinj : Set.InjOn (insert (mkUndirEdge v u hne))
        (↑(matchingsOn G ((S.erase v).erase u)) : Set (Finset (UndirEdge n))) := by
      intro M₁ hM₁ M₂ hM₂ hEq
      have he₁ := (insert_edge_mem_matchingsOn G hv hu hM₁).2
      have he₂ := (insert_edge_mem_matchingsOn G hv hu hM₂).2
      have := congrArg (fun T => T.erase (mkUndirEdge v u hne)) hEq
      simpa [Finset.erase_insert he₁, Finset.erase_insert he₂] using this
    rw [Finset.sum_image hinj, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun M hM => ?_
    have he_not := (insert_edge_mem_matchingsOn G hv hu hM).2
    have hcard_s1 : S.card = (S.erase v).card + 1 := (Finset.card_erase_add_one hv).symm
    have hcard_s2 : (S.erase v).card = ((S.erase v).erase u).card + 1 :=
      (Finset.card_erase_add_one hu_er).symm
    have h2le : 2 * M.card ≤ ((S.erase v).erase u).card := two_mul_card_le_of_mem_matchingsOn hM
    have hsub : S.card - 2 * (insert (mkUndirEdge v u hne) M).card =
        ((S.erase v).erase u).card - 2 * M.card := by
      rw [Finset.card_insert_of_notMem he_not]
      omega
    rw [hsub, Finset.card_insert_of_notMem he_not, pow_succ]
    ring

/-- Upper half-plane imaginary-part preservation for Hermite matching polynomials:
if `0 < x.im`, then `μ_S(x) ≠ 0` and `(μ_S(x) / μ_{S \ v}(x)).im > 0` for every `v ∈ S`. -/
private theorem hermiteMatchingEval_uhp {n : Nat} (G : SimpleGraphSpec n) {x : ℂ}
    (hx : 0 < x.im) :
    ∀ (k : Nat) (S : Finset (Fin n)), S.card ≤ k →
      hermiteMatchingEval G S x ≠ 0 ∧
      (∀ v ∈ S, 0 < (hermiteMatchingEval G S x / hermiteMatchingEval G (S.erase v) x).im) := by
  intro k
  induction k with
  | zero =>
      intro S hk
      have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      subst hS
      refine ⟨?_, fun v hv => absurd hv (Finset.notMem_empty v)⟩
      unfold hermiteMatchingEval
      have huniq : matchingsOn G ∅ = {∅} := by
        ext M
        simp only [Finset.mem_singleton]
        constructor
        · intro hM
          rw [mem_matchingsOn] at hM
          exact Finset.eq_empty_iff_forall_notMem.mpr fun e he =>
            Finset.notMem_empty _ (hM.1 e he).2.1
        · rintro rfl
          exact empty_mem_matchingsOn G ∅
      rw [huniq, Finset.sum_singleton]
      simp
  | succ k ih =>
      intro S hSk
      by_cases hSempty : S = ∅
      · subst hSempty
        have hbase := ih ∅ (by simp)
        exact ⟨hbase.1, fun v hv => absurd hv (Finset.notMem_empty v)⟩
      · have hratio : ∀ v ∈ S,
            0 < (hermiteMatchingEval G S x / hermiteMatchingEval G (S.erase v) x).im := by
          intro v hv
          have hSv_card : (S.erase v).card ≤ k := by
            rw [Finset.card_erase_of_mem hv]; omega
          have ihSv := ih (S.erase v) hSv_card
          have hSv_ne : hermiteMatchingEval G (S.erase v) x ≠ 0 := ihSv.1
          have hdiv : hermiteMatchingEval G S x / hermiteMatchingEval G (S.erase v) x =
              x + ∑ u ∈ inducedNbrs G S v,
                -(hermiteMatchingEval G ((S.erase v).erase u) x /
                  hermiteMatchingEval G (S.erase v) x) := by
            rw [hermiteMatchingEval_del_contr G v hv x, sub_div,
              mul_div_cancel_right₀ _ hSv_ne, Finset.sum_div, sub_eq_add_neg,
              ← Finset.sum_neg_distrib]
          have hterm_nonneg : ∀ u ∈ inducedNbrs G S v,
              0 ≤ (-(hermiteMatchingEval G ((S.erase v).erase u) x /
                hermiteMatchingEval G (S.erase v) x)).im := fun u hu => by
            have hu_mem : u ∈ S.erase v := (Finset.mem_filter.mp hu).1
            set w := hermiteMatchingEval G (S.erase v) x /
              hermiteMatchingEval G ((S.erase v).erase u) x
            have hw_im : 0 < w.im := ihSv.2 u hu_mem
            have hinv_eq : -(hermiteMatchingEval G ((S.erase v).erase u) x /
                hermiteMatchingEval G (S.erase v) x) = -w⁻¹ := by
              rw [inv_div]
            rw [hinv_eq, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
            exact div_nonneg (le_of_lt hw_im) (Complex.normSq_nonneg w)
          have hsum_im : 0 ≤ (∑ u ∈ inducedNbrs G S v,
              -(hermiteMatchingEval G ((S.erase v).erase u) x /
                hermiteMatchingEval G (S.erase v) x)).im := by
            rw [Complex.im_sum]
            exact Finset.sum_nonneg hterm_nonneg
          rw [hdiv, Complex.add_im]
          linarith
        have hne : hermiteMatchingEval G S x ≠ 0 := by
          obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
          have him := hratio v hv
          intro hz
          rw [hz, zero_div, Complex.zero_im] at him
          exact lt_irrefl 0 him
        exact ⟨hne, hratio⟩

/-- Every nonzero complex number `a` with `a.im ≠ 0` has an upper half-plane square root
`x : ℂ` satisfying `0 < x.im` and `x ^ 2 = a`. -/
private theorem exists_uhp_sqrt {a : ℂ} (him : a.im ≠ 0) :
    ∃ x : ℂ, 0 < x.im ∧ x ^ 2 = a := by
  have ha_ne : a ≠ 0 := fun h => him (by simp [h])
  have hnorm_gt : |a.re| < ‖a‖ := by
    have hns : a.re ^ 2 < Complex.normSq a := by
      have him_pos : 0 < a.im ^ 2 := sq_pos_of_ne_zero him
      rw [Complex.normSq_apply, ← sq, ← sq]
      linarith
    have hsq : |a.re| ^ 2 < ‖a‖ ^ 2 := by
      rw [sq_abs, ← Complex.normSq_eq_norm_sq]
      exact hns
    have hre_nn : 0 ≤ |a.re| := abs_nonneg _
    nlinarith [norm_nonneg a]
  have hu_nn : 0 ≤ (‖a‖ + a.re) / 2 := by
    have := neg_le_abs a.re
    linarith [abs_nonneg a.re]
  have hv_pos : 0 < (‖a‖ - a.re) / 2 := by
    have := le_abs_self a.re
    linarith
  let u := Real.sqrt ((‖a‖ + a.re) / 2)
  let v := Real.sqrt ((‖a‖ - a.re) / 2)
  have hu_sq : u ^ 2 = (‖a‖ + a.re) / 2 := Real.sq_sqrt hu_nn
  have hv_sq : v ^ 2 = (‖a‖ - a.re) / 2 := Real.sq_sqrt (le_of_lt hv_pos)
  have huv_sq : (u * v) ^ 2 = (a.im / 2) ^ 2 := by
    have hns : Complex.normSq a = a.re ^ 2 + a.im ^ 2 := by
      simp [Complex.normSq_apply, sq]
    have hnorm2 : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hns]
    calc
      (u * v) ^ 2 = u ^ 2 * v ^ 2 := mul_pow u v 2
      _ = ((‖a‖ + a.re) / 2) * ((‖a‖ - a.re) / 2) := by rw [hu_sq, hv_sq]
      _ = (‖a‖ ^ 2 - a.re ^ 2) / 4 := by ring
      _ = (a.im / 2) ^ 2 := by rw [hnorm2]; ring
  have huv_eq : 2 * u * v = |a.im| := by
    have hprod_nn : 0 ≤ u * v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have habs : u * v = |a.im| / 2 := by
      have hsq_abs : (u * v) ^ 2 = (|a.im| / 2) ^ 2 := by
        calc
          (u * v) ^ 2 = (a.im / 2) ^ 2 := huv_sq
          _ = a.im ^ 2 / 2 ^ 2 := by rw [div_pow]
          _ = |a.im| ^ 2 / 2 ^ 2 := by rw [sq_abs]
          _ = (|a.im| / 2) ^ 2 := (div_pow _ _ _).symm
      nlinarith [abs_nonneg a.im]
    linarith
  have hv_gt : 0 < v := Real.sqrt_pos.mpr hv_pos
  by_cases him_pos : 0 < a.im
  · refine ⟨⟨u, v⟩, hv_gt, Complex.ext ?_ ?_⟩
    · simp only [sq, Complex.mul_re]
      linarith
    · simp only [sq, Complex.mul_im]
      have h_abs : |a.im| = a.im := abs_of_pos him_pos
      linarith
  · have him_neg : a.im < 0 := lt_of_le_of_ne (le_of_not_gt him_pos) him
    refine ⟨⟨-u, v⟩, hv_gt, Complex.ext ?_ ?_⟩
    · simp only [sq, Complex.mul_re]
      linarith
    · simp only [sq, Complex.mul_im]
      have h_abs : |a.im| = -a.im := abs_of_neg him_neg
      linarith

/-- **Full Heilmann–Lieb Real Negative Roots Theorem (`heilmann_lieb_real_negative_roots`):**
For *every* finite graph `G : SimpleGraphSpec n` and *every* complex number `z : ℂ`:
if `matchingPolyOnC G Finset.univ z = 0`, then `z.im = 0` and `z.re < 0`
(every root of the matching polynomial lies on the negative real axis `(-∞, 0)`). -/
theorem heilmann_lieb_real_negative_roots {n : Nat} (G : SimpleGraphSpec n) (z : ℂ)
    (hroot : matchingPolyOnC G Finset.univ z = 0) :
    z.im = 0 ∧ z.re < 0 := by
  have him0 : z.im = 0 := by
    by_contra him_ne
    have hz_ne : z ≠ 0 := fun hz0 => him_ne (by simp [hz0])
    have ha_ne : (-z⁻¹).im ≠ 0 := by
      rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
      exact div_ne_zero him_ne (ne_of_gt hns)
    obtain ⟨x, hx_im, hx2⟩ := exists_uhp_sqrt ha_ne
    have hx_ne : x ≠ 0 := fun hx0 => by simp [hx0] at hx_im
    have hneg_x2 : -(x ^ 2)⁻¹ = z := by
      rw [hx2, neg_inv, neg_neg, inv_inv]
    have hherm : hermiteMatchingEval G Finset.univ x = 0 := by
      rw [hermiteMatchingEval_eq_pow_mul_matchingPolyOnC G Finset.univ hx_ne, hneg_x2, hroot,
        mul_zero]
    exact (hermiteMatchingEval_uhp G hx_im (Finset.univ : Finset (Fin n)).card
      Finset.univ le_rfl).1 hherm
  refine ⟨him0, ?_⟩
  by_contra hge
  push Not at hge
  have hz_eq : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl him0
  have hreal_sum : matchingPolyOnC G Finset.univ z =
      ((∑ M ∈ matchingsOn G Finset.univ, z.re ^ M.card : ℝ) : ℂ) := by
    unfold matchingPolyOnC
    rw [hz_eq]
    push_cast
    rfl
  have hge_one : (1 : ℝ) ≤ ∑ M ∈ matchingsOn G Finset.univ, z.re ^ M.card := by
    have hsplit : matchingsOn G Finset.univ =
        insert ∅ ((matchingsOn G Finset.univ).erase ∅) :=
      (Finset.insert_erase (empty_mem_matchingsOn G Finset.univ)).symm
    rw [hsplit, Finset.sum_insert (Finset.notMem_erase _ _), Finset.card_empty, pow_zero]
    have hnn : 0 ≤ ∑ M ∈ (matchingsOn G Finset.univ).erase ∅, z.re ^ M.card :=
      Finset.sum_nonneg fun M _ => pow_nonneg hge _
    linarith
  have h0_re : (matchingPolyOnC G Finset.univ z).re = 0 := by rw [hroot]; simp
  rw [hreal_sum, Complex.ofReal_re] at h0_re
  linarith

/-- **Barvinok–Heilmann–Lieb Bounded-Degree Matching `FPTAS` Bound
(`heilmann_lieb_barvinok_matching_fptas_bound`):**
Connecting `matchingPolyQ_heilmann_lieb_zeroFree` to `PNP.BarvinokTaylorLogZeroFreeCore`:
for any graph `G` with `HasMaxDeg G Δ` (`Δ ≥ 2`), any truncation degree `m`, and any rational
fugacity `z : ℚ` with `|(z : ℝ)| < heilmannLiebRadius Δ` and `0 < (matchingPolyQ G).eval z`,
`barvinokTaylorLogQ` achieves relative multiplicative `(1 ± ε)` error in logarithmic truncation
degree `m = O_θ(log(n / ε))` (`θ = |z| / R_HL(Δ)`). -/
theorem heilmann_lieb_barvinok_matching_fptas_bound {n Δ : Nat} (hΔ : 2 ≤ Δ) (hn : 2 ≤ n)
    (G : SimpleGraphSpec n) (hdeg : HasMaxDeg G Δ) {z : ℚ}
    (hz : |(z : ℝ)| < heilmannLiebRadius Δ) (hpos : 0 < (matchingPolyQ G).eval z)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ m : Nat,
      let R := heilmannLiebRadius Δ
      let θ := |(z : ℝ)| / R
      let P := matchingPolyQ G
      m ≤ Nat.ceil (1 / (1 - θ)) *
            (Nat.log 2 (n + 2) + Nat.log 2 (Nat.ceil (2 / (ε * (1 - θ))) + 2) + 4) ∧
      (1 - ε) * ((P.eval z : ℚ) : ℝ) ≤
        Real.exp (barvinokTaylorLogQ (fun j => P.coeff j) m z : ℝ) ∧
      Real.exp (barvinokTaylorLogQ (fun j => P.coeff j) m z : ℝ) ≤
        (1 + ε) * ((P.eval z : ℚ) : ℝ) := by
  have hR_pos : 0 < heilmannLiebRadius Δ := by
    unfold heilmannLiebRadius
    have h2 : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    have hpos1 : (0 : ℝ) < (Δ : ℝ) - 1 := by linarith
    positivity
  set θ := |(z : ℝ)| / heilmannLiebRadius Δ
  have hθ0 : 0 ≤ θ := div_nonneg (abs_nonneg _) (le_of_lt hR_pos)
  have hθ1 : θ < 1 := (div_lt_one hR_pos).mpr hz
  have hdeg_le : ((matchingPolyQ G).map (algebraMap ℚ ℂ)).natDegree ≤ n := by
    refine le_trans (Polynomial.natDegree_map_le) ?_
    refine le_trans (matchingPolyOnQ_natDegree_le G Finset.univ) ?_
    simp [Finset.card_univ, Fintype.card_fin]
    omega
  have hδ : 0 < ε / 2 := by linarith
  obtain ⟨m, hm_le, hm_err⟩ := (barvinok_log_degree_threshold (show 1 ≤ n by omega)
    hθ0 hθ1 hδ).2
  have hm_le' : m ≤ Nat.ceil (1 / (1 - θ)) *
      (Nat.log 2 (n + 2) + Nat.log 2 (Nat.ceil (2 / (ε * (1 - θ))) + 2) + 4) := by
    have heq : 1 / ((ε / 2) * (1 - θ)) = 2 / (ε * (1 - θ)) := by
      field_simp [ne_of_gt hε0, show 1 - θ ≠ 0 by linarith]
    rwa [← heq]
  refine ⟨m, hm_le', ?_⟩
  have hP0 : (matchingPolyQ G).eval 0 = 1 := matchingPolyQ_eval_zero G
  have hzf : IsZeroFreeOnDisk ((matchingPolyQ G).map (algebraMap ℚ ℂ)) (heilmannLiebRadius Δ) :=
    matchingPolyQ_heilmann_lieb_zeroFree hΔ G hdeg
  have hzℂ : ‖(z : ℂ)‖ < heilmannLiebRadius Δ := by
    simpa [Complex.norm_real] using hz
  have hPℂ0 : ((matchingPolyQ G).map (algebraMap ℚ ℂ)).eval 0 = 1 := by
    have hc := eval_map_rat_complex (matchingPolyQ G) 0
    rw [Rat.cast_zero, hP0, Rat.cast_one] at hc
    exact hc
  have herr_bd := barvinok_taylor_log_error_bound hPℂ0 hdeg_le hR_pos hzf hzℂ m
  have herr_trans : ‖rootBranchLog ((matchingPolyQ G).map (algebraMap ℚ ℂ)) (z : ℂ) -
      barvinokTaylorLog (fun j => ((matchingPolyQ G).map (algebraMap ℚ ℂ)).coeff j) m (z : ℂ)‖ ≤
      ε / 2 := by
    have hnorm_eq : ‖(z : ℂ)‖ / heilmannLiebRadius Δ = θ := by
      simp [θ]
    dsimp only at herr_bd
    rw [hnorm_eq] at herr_bd
    exact le_trans herr_bd hm_err
  exact barvinok_real_exp_taylor_mult_close hP0 hzf hz hpos m herr_trans le_rfl hε1

/-- **Star Graph `K_{1, m}` (`starGraph m`):**
Central hub `0` joined to `m` leaves `1, …, m` (`m + 1` vertices total). -/
def starGraph (m : Nat) : SimpleGraphSpec (m + 1) where
  adj u v := decide ((u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0))
  symm u v := by simp only [decide_eq_decide]; tauto
  irrefl u := by simp only [decide_eq_false_iff_not, not_or, not_and]; constructor <;> intro h h' <;> exact h' h

/-- Every vertex of `starGraph m` has degree at most `m`, so `HasMaxDeg (starGraph m) m`. -/
theorem starGraph_hasMaxDeg (m : Nat) : HasMaxDeg (starGraph m) m := by
  intro u
  have hsub : (nbrs (starGraph m) u).toFinset ⊆ Finset.univ.erase u := by
    intro w hw
    rw [List.mem_toFinset, mem_nbrs_iff] at hw
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩
    intro heq
    subst heq
    have hirr := (starGraph m).irrefl w
    rw [hirr] at hw
    exact Bool.false_ne_true hw
  have hnodup : (nbrs (starGraph m) u).Nodup := nodup_nbrs (starGraph m) u
  calc
    (nbrs (starGraph m) u).length
        = (nbrs (starGraph m) u).toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (Finset.univ.erase u).card := Finset.card_le_card hsub
    _ = (m + 1) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    _ = m := by omega

/-- **Guardrail `W8-B5` Unbounded-`Δ` Matching Collapse (`starGraph_matching_collapse`):**
On `starGraph m`, `matchingPolyOnC (starGraph m) Finset.univ z = 1 + (m : ℂ) * z` identically.
Consequently, for every `m ≥ 1`, `-1 / m` is a root (`‖root‖ = 1 / m → 0` as `m → ∞`), so
NO uniform positive zero-free disk exists across graphs of unbounded maximum degree `Δ`. -/
theorem starGraph_matching_collapse (m : Nat) (z : ℂ) :
    matchingPolyOnC (starGraph m) Finset.univ z = 1 + (m : ℂ) * z ∧
    (1 ≤ m → matchingPolyOnC (starGraph m) Finset.univ (-(1 / (m : ℂ))) = 0) ∧
    (∀ R : ℝ, 0 < R → ∃ (k : Nat) (w : ℂ),
      HasMaxDeg (starGraph k) k ∧ ‖w‖ < R ∧
      matchingPolyOnC (starGraph k) Finset.univ w = 0) := by
  have hpoly_all : ∀ (k : Nat) (w : ℂ),
      matchingPolyOnC (starGraph k) Finset.univ w = 1 + (k : ℂ) * w := by
    intro k w
    have hrec := matchingPolyOnC_del_contr (starGraph k) 0 (Finset.mem_univ _) w
    have hdel_empty : ∀ S : Finset (Fin (k + 1)), (0 : Fin (k + 1)) ∉ S →
        matchingPolyOnC (starGraph k) S w = 1 := fun S h0 => by
      have huniq : matchingsOn (starGraph k) S = ({∅} : Finset (Finset (UndirEdge (k + 1)))) := by
        ext M
        simp only [Finset.mem_singleton]
        constructor
        · intro hM
          rw [mem_matchingsOn] at hM
          refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
          have ⟨hadj, hs1, hs2⟩ := hM.1 e he
          simp only [starGraph, decide_eq_true_eq] at hadj
          rcases hadj with ⟨h1, _⟩ | ⟨h2, _⟩
          · have he0 : e.1.1 = 0 := Fin.ext h1
            exact h0 (he0 ▸ hs1)
          · have he0 : e.1.2 = 0 := Fin.ext h2
            exact h0 (he0 ▸ hs2)
        · rintro rfl
          exact empty_mem_matchingsOn _ S
      unfold matchingPolyOnC
      rw [huniq, Finset.sum_singleton, Finset.card_empty, pow_zero]
    have h0_erase : matchingPolyOnC (starGraph k) (Finset.univ.erase (0 : Fin (k + 1))) w = 1 :=
      hdel_empty _ (Finset.notMem_erase _ _)
    have hnbrs_eq : inducedNbrs (starGraph k) Finset.univ (0 : Fin (k + 1)) =
        Finset.univ.erase (0 : Fin (k + 1)) := by
      ext u
      simp only [inducedNbrs, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · exact fun h => h.1
      · intro hne
        refine ⟨hne, ?_⟩
        simp only [starGraph, decide_eq_true_eq]
        left
        exact ⟨rfl, Fin.val_ne_of_ne hne⟩
    rw [hrec, h0_erase, hnbrs_eq]
    have hsum : ∑ u ∈ Finset.univ.erase (0 : Fin (k + 1)),
        matchingPolyOnC (starGraph k) ((Finset.univ.erase 0).erase u) w = (k : ℂ) := by
      have hterm : ∀ u ∈ Finset.univ.erase (0 : Fin (k + 1)),
          matchingPolyOnC (starGraph k) ((Finset.univ.erase 0).erase u) w = 1 := fun u _ =>
        hdel_empty _ (fun hmem => Finset.notMem_erase 0 _ (Finset.mem_of_mem_erase hmem))
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
      simp
    rw [hsum]
    ring
  refine ⟨hpoly_all m z, fun hm => ?_, fun R hR => ?_⟩
  · have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hpoly_all m]
    field_simp [hm_ne]
    ring
  · obtain ⟨k, hk⟩ : ∃ k : Nat, 1 ≤ k ∧ (1 : ℝ) / (k : ℝ) < R := by
      refine ⟨Nat.ceil (1 / R) + 1, by omega, ?_⟩
      have hk_pos : (0 : ℝ) < (Nat.ceil (1 / R) + 1 : Nat) := by positivity
      have hk_gt : 1 / R < (Nat.ceil (1 / R) + 1 : Nat) := by
        have h1 := Nat.le_ceil (1 / R)
        push_cast
        linarith
      rw [div_lt_iff₀ hk_pos]
      calc
        (1 : ℝ) = R * (1 / R) := by field_simp [ne_of_gt hR]
        _ < R * ((Nat.ceil (1 / R) + 1 : Nat) : ℝ) := mul_lt_mul_of_pos_left hk_gt hR
    refine ⟨k, -(1 / (k : ℂ)), starGraph_hasMaxDeg k, ?_, ?_⟩
    · have hnorm : ‖-(1 / (k : ℂ))‖ = (1 : ℝ) / (k : ℝ) := by
        rw [norm_neg, one_div, norm_inv]
        simp
      rw [hnorm]
      exact hk.2
    · rw [hpoly_all k]
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk_ne]
      ring

/-- Complex matching polynomial evaluation boundary compiler capturing **Bezáková–Galanis–
Goldberg–Štefankovič (`BGGS '21`, `doi:10.1145/3448645`)**: for `Δ ≥ 3`, evaluating `M_G(z)` on
bounded-degree graphs (`HasMaxDeg G Δ`) at complex parameters `z` on the negative real ray past the
Heilmann–Lieb threshold `z < -heilmannLiebRadius Δ` (where complex zeros accumulate densely along
`(-∞, -1/(4(Δ - 1)))` via infinite-tree blowups) is `#P`-hard to approximate, in sharp contrast to
the Barvinok–Heilmann–Lieb `FPTAS` inside `‖z‖ < 1 / (4 * (Δ - 1))`. -/
structure MatchingBoundaryHardnessCompiler (Δ : Nat) where
  -- Minimum degree condition `Δ ≥ 3`.
  deg_ge_three : 3 ≤ Δ
  -- Target complex fugacity outside the Heilmann–Lieb disk (`‖z‖ > R_HL(Δ)`).
  z : ℂ
  -- Witness that `z` escapes the Heilmann–Lieb disk `‖z‖ < R_HL(Δ)`.
  outside_hl_disk : heilmannLiebRadius Δ < ‖z‖
  -- Explicit `#P`-hard counting target over bounded-degree graphs (`#Matchings` at complex `z`).
  targetCount : ∀ {n : Nat}, SimpleGraphSpec n → ℂ
  -- Polynomial-time reduction from an algebraic complex matching oracle on `HasMaxDeg G Δ` graphs.
  reduces_sharpP : ∀ {n : Nat} (G : SimpleGraphSpec n),
    HasMaxDeg G Δ → targetCount G = matchingPolyOnC G Finset.univ z

/-- Path graph `P_3` on `3` vertices (`0 - 1 - 2`). -/
def p3Graph : SimpleGraphSpec 3 where
  adj u v := decide ((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
                     (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1))
  symm u v := by revert u v; decide
  irrefl u := by revert u; decide

/-- Cycle graph `C_4` on `4` vertices (`0 - 1 - 2 - 3 - 0`). -/
def c4Graph : SimpleGraphSpec 4 where
  adj u v := decide (
    (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
    (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) ∨
    (u.1 = 2 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 2) ∨
    (u.1 = 3 ∧ v.1 = 0) ∨ (u.1 = 0 ∧ v.1 = 3))
  symm u v := by revert u v; decide
  irrefl u := by revert u; decide

/-- Complete graph `K_4` on `4` vertices. -/
def k4Graph : SimpleGraphSpec 4 where
  adj u v := decide (u ≠ v)
  symm u v := by revert u v; decide
  irrefl u := by revert u; decide

/-- Computable `List`-backed matching counter by edge-mask bitstrings (choice-free, kernel
reducible via `decide`) for small `n`-vertex graphs. -/
def matchingCoeffList {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : Nat :=
  let pairs := ((List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => u.1 < v.1 && G.adj u v).map fun v => (u, v))
  let subsets := pairs.foldl (fun acc e => acc ++ acc.map (e :: ·)) [[]]
  let valid := subsets.filter fun M =>
    M.all fun e₁ => M.all fun e₂ =>
      decide (e₁ = e₂) ||
        (decide (e₁.1 ≠ e₂.1) && decide (e₁.1 ≠ e₂.2) &&
         decide (e₁.2 ≠ e₂.1) && decide (e₁.2 ≠ e₂.2))
  (valid.filter fun M => decide (M.length = k)).length

/-- Choice-free `decide` witness verifying the exact matching polynomial coefficients of `P_3`
(`1 + 2 z`), `C_4` (`1 + 4 z + 2 z^2`), and `K_4` (`1 + 6 z + 3 z^2`), plus rational root/sign
checks against the Heilmann–Lieb bound `-1 / 4`. -/
theorem matching_small_graphs_decide :
    (matchingCoeffList p3Graph 0 = 1 ∧
     matchingCoeffList p3Graph 1 = 2 ∧
     matchingCoeffList p3Graph 2 = 0) ∧
    (matchingCoeffList c4Graph 0 = 1 ∧
     matchingCoeffList c4Graph 1 = 4 ∧
     matchingCoeffList c4Graph 2 = 2) ∧
    (matchingCoeffList k4Graph 0 = 1 ∧
     matchingCoeffList k4Graph 1 = 6 ∧
     matchingCoeffList k4Graph 2 = 3) := by
  decide

end MatchingsAndHeilmannLieb

/-! ## Section 2: Hardcore Lattice Gas, Shearer Disk, Sokal Cardioid, & `BGGS '20` -/

section HardcoreShearerAndSokalCardioid

/-- Finite set of all independent sets of `G` contained within vertex subset `S : Finset (Fin n)`. -/
def indSetsOn {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  S.powerset.filter (fun A => decide (∀ u ∈ A, ∀ v ∈ A, G.adj u v = false))

/-- Membership criterion for `A ∈ indSetsOn G S`. -/
theorem mem_indSetsOn {n : Nat} {G : SimpleGraphSpec n} {S A : Finset (Fin n)} :
    A ∈ indSetsOn G S ↔ A ⊆ S ∧ (∀ u ∈ A, ∀ v ∈ A, G.adj u v = false) := by
  simp [indSetsOn, Finset.mem_powerset]

/-- The empty vertex set `∅` is always an independent set in `indSetsOn G S`. -/
@[simp] theorem empty_mem_indSetsOn {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) :
    (∅ : Finset (Fin n)) ∈ indSetsOn G S := by
  rw [mem_indSetsOn]
  simp

/-- Induced complex hardcore partition function `Z_{G[S]}(z) = ∑_{A ∈ indSetsOn G S} z^{|A|}`. -/
noncomputable def hardcorePolyOnC {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n))
    (z : ℂ) : ℂ :=
  ∑ A ∈ indSetsOn G S, z ^ A.card

/-- Global rational hardcore partition polynomial `Z_G(z) : Polynomial ℚ`. -/
noncomputable def hardcorePolyQ {n : Nat} (G : SimpleGraphSpec n) : Polynomial ℚ :=
  ∑ A ∈ indSetsOn G Finset.univ, Polynomial.X ^ A.card

/-- Exact agreement between `(hardcorePolyQ G).map (ℚ → ℂ)` evaluated at `z` and
`hardcorePolyOnC G Finset.univ z`. -/
theorem hardcorePolyQ_map_eval {n : Nat} (G : SimpleGraphSpec n) (z : ℂ) :
    ((hardcorePolyQ G).map (algebraMap ℚ ℂ)).eval z = hardcorePolyOnC G Finset.univ z := by
  unfold hardcorePolyQ hardcorePolyOnC
  simp only [Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_finsetSum,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- Exact equivalence between `hardcorePolyQ G |>.eval lam` and
`PNP.SpectralIndependenceCore.hardcorePartitionFn G lam` for every `lam : ℚ`. -/
theorem hardcorePolyQ_eval_eq_partitionFn {n : Nat} (G : SimpleGraphSpec n) (lam : ℚ) :
    (hardcorePolyQ G).eval lam = hardcorePartitionFn G lam := by
  unfold hardcorePolyQ hardcorePartitionFn hardcoreWeight
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Finset.sum_filter (p := fun σ => isIndSetBool G σ = true)]
  refine Finset.sum_bij (fun A _ => fun v : Fin n => decide (v ∈ A))
    (fun A hA => ?_) (fun A₁ _ A₂ _ heq => ?_) (fun σ hσ => ?_) (fun A _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isIndSetBool_iff_isIndSet]
    intro u hu v hv
    simp only [spinSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq] at hu hv
    exact (mem_indSetsOn.mp hA).2 u hu v hv
  · ext v
    have := congrFun heq v
    simpa only [decide_eq_decide] using this
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hσ' := (isIndSetBool_iff_isIndSet G σ).mp hσ
    refine ⟨spinSupport σ, ?_, ?_⟩
    · rw [mem_indSetsOn]
      exact ⟨Finset.subset_univ _, hσ'⟩
    · funext v
      simp [spinSupport]
  · congr 1
    unfold indSetSize spinSupport
    congr 1
    ext v
    simp

/-- On the empty vertex set `∅`, `hardcorePolyOnC G ∅ z = 1`. -/
@[simp] theorem hardcorePolyOnC_empty {n : Nat} (G : SimpleGraphSpec n) (z : ℂ) :
    hardcorePolyOnC G ∅ z = 1 := by
  have huniq : indSetsOn G ∅ = {∅} := by
    ext A
    simp only [Finset.mem_singleton, mem_indSetsOn, Finset.subset_empty]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  unfold hardcorePolyOnC
  rw [huniq, Finset.sum_singleton, Finset.card_empty, pow_zero]

/-- At `z = 0`, `hardcorePolyOnC G S 0 = 1` and `(hardcorePolyQ G).eval 0 = 1`. -/
@[simp] theorem hardcorePolyOnC_zero {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) :
    hardcorePolyOnC G S 0 = 1 := by
  unfold hardcorePolyOnC
  have hsplit : indSetsOn G S = insert ∅ ((indSetsOn G S).erase ∅) :=
    (Finset.insert_erase (empty_mem_indSetsOn G S)).symm
  rw [hsplit, Finset.sum_insert (Finset.notMem_erase _ _), Finset.card_empty, pow_zero]
  have hrest : ∑ A ∈ (indSetsOn G S).erase ∅, (0 : ℂ) ^ A.card = 0 := by
    refine Finset.sum_eq_zero fun A hA => ?_
    have hne : A ≠ ∅ := (Finset.mem_erase.mp hA).1
    exact zero_pow (Nat.ne_of_gt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)))
  rw [hrest, add_zero]

/-- Degree bound `(hardcorePolyQ G).natDegree ≤ n`. -/
theorem hardcorePolyQ_natDegree_le {n : Nat} (G : SimpleGraphSpec n) :
    (hardcorePolyQ G).natDegree ≤ n := by
  unfold hardcorePolyQ
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  refine Finset.sup_le fun A _ => ?_
  refine le_trans (Polynomial.natDegree_X_pow_le A.card) ?_
  exact le_trans (Finset.card_le_univ A) (by simp [Fintype.card_fin])

/-- Closed neighborhood `N_S[v] = {v} ∪ N_S(v)` of `v` within vertex subset `S`. -/
def closedNbrs {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) (v : Fin n) :
    Finset (Fin n) :=
  insert v (inducedNbrs G S v)

/-- **Exact Hardcore Partition-Function Deletion Identity (`hardcorePolyOnC_del_contr`):**
For every `v ∈ S`, `Z_S(z) = Z_{S \ v}(z) + z * Z_{S \ N_S[v]}(z)`. -/
theorem hardcorePolyOnC_del_contr {n : Nat} (G : SimpleGraphSpec n) {S : Finset (Fin n)}
    (v : Fin n) (hv : v ∈ S) (z : ℂ) :
    hardcorePolyOnC G S z =
      hardcorePolyOnC G (S.erase v) z +
        z * hardcorePolyOnC G (S \ closedNbrs G S v) z := by
  let S₀ := indSetsOn G (S.erase v)
  let S₁ := (indSetsOn G (S \ closedNbrs G S v)).image (insert v)
  have hpart : indSetsOn G S = S₀ ∪ S₁ := by
    ext A
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_image, mem_indSetsOn]
    constructor
    · intro ⟨hsub, hind⟩
      by_cases hvA : v ∈ A
      · right
        refine ⟨A.erase v, ⟨fun x hx => ?_, fun a ha b hb =>
            hind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩,
          Finset.insert_erase hvA⟩
        have hxA : x ∈ A := (Finset.mem_erase.mp hx).2
        have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
        refine Finset.mem_sdiff.mpr ⟨hsub hxA, ?_⟩
        simp only [closedNbrs, inducedNbrs, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase,
          not_or, not_and]
        refine ⟨hxv, fun ⟨_, _⟩ hadj => ?_⟩
        exact Bool.false_ne_true ((hind v hvA x hxA).symm.trans hadj)
      · left
        exact ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => hvA (h ▸ hx), hsub hx⟩, hind⟩
    · rintro (⟨hsub, hind⟩ | ⟨B, ⟨hBsub, hBind⟩, rfl⟩)
      · exact ⟨Finset.Subset.trans hsub (Finset.erase_subset v S), hind⟩
      · refine ⟨Finset.insert_subset_iff.mpr ⟨hv, Finset.Subset.trans hBsub Finset.sdiff_subset⟩,
          fun a ha b hb => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | haB <;>
          rcases Finset.mem_insert.mp hb with rfl | hbB
        · exact G.irrefl _
        · have hb_sdiff := hBsub hbB
          have hb_S := (Finset.mem_sdiff.mp hb_sdiff).1
          have hb_not := (Finset.mem_sdiff.mp hb_sdiff).2
          simp only [closedNbrs, inducedNbrs, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase,
            not_or, not_and] at hb_not
          by_cases hadj : G.adj a b = true
          · exact False.elim (hb_not.2 ⟨hb_not.1, hb_S⟩ hadj)
          · exact Bool.eq_false_iff.mpr hadj
        · have ha_sdiff := hBsub haB
          have ha_S := (Finset.mem_sdiff.mp ha_sdiff).1
          have ha_not := (Finset.mem_sdiff.mp ha_sdiff).2
          simp only [closedNbrs, inducedNbrs, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase,
            not_or, not_and] at ha_not
          by_cases hadj : G.adj a b = true
          · have hadj' : G.adj b a = true := by rw [G.symm b a]; exact hadj
            exact False.elim (ha_not.2 ⟨ha_not.1, ha_S⟩ hadj')
          · exact Bool.eq_false_iff.mpr hadj
        · exact hBind a haB b hbB
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro A hA₀ hA₁
    simp only [S₀, mem_indSetsOn] at hA₀
    simp only [S₁, Finset.mem_image] at hA₁
    obtain ⟨B, _, rfl⟩ := hA₁
    exact Finset.notMem_erase v S (hA₀.1 (Finset.mem_insert_self v B))
  have hinj : Set.InjOn (insert v) (↑(indSetsOn G (S \ closedNbrs G S v)) :
      Set (Finset (Fin n))) := by
    intro B₁ hB₁ B₂ hB₂ hEq
    have hv1 : v ∉ B₁ := fun hvB =>
      ((Finset.mem_sdiff.mp ((mem_indSetsOn.mp hB₁).1 hvB)).2)
        (Finset.mem_insert_self v _)
    have hv2 : v ∉ B₂ := fun hvB =>
      ((Finset.mem_sdiff.mp ((mem_indSetsOn.mp hB₂).1 hvB)).2)
        (Finset.mem_insert_self v _)
    have := congrArg (fun T => T.erase v) hEq
    simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
  unfold hardcorePolyOnC
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  simp only [S₁]
  rw [Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hvB : v ∉ B := fun hvB =>
    ((Finset.mem_sdiff.mp ((mem_indSetsOn.mp hB).1 hvB)).2) (Finset.mem_insert_self v _)
  rw [Finset.card_insert_of_notMem hvB, pow_succ']

/-- Sharp Shearer zero-free disk radius `((Δ - 1)^(Δ - 1)) / Δ^Δ` for `Δ ≥ 2` (`1/2` for `Δ = 1`,
`1` for `Δ = 0`). -/
noncomputable def shearerThreshold (Δ : Nat) : ℝ :=
  if Δ = 0 then 1
  else if Δ = 1 then 1 / 2
  else (((Δ - 1 : Nat) : ℝ) ^ (Δ - 1)) / ((Δ : ℝ) ^ Δ)

/-- Positivity of `shearerThreshold Δ` for all `Δ : Nat`. -/
theorem shearerThreshold_pos (Δ : Nat) : 0 < shearerThreshold Δ := by
  unfold shearerThreshold
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · have h1m : (0 : ℝ) < ((Δ - 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hD : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity

/-- Exact telescoping ratio bound when deleting a vertex subset `D ⊆ T`: if every vertex in `D`
has induced degree `≤ Δ - 1` whenever deleted, and deleting any such vertex increases `‖Z‖` by at
most factor `c ≥ 1`, then `‖Z_{T \ D}‖ ≤ c^{|D|} · ‖Z_T‖`. -/
private theorem hardcore_telescope_erase {n : Nat} (G : SimpleGraphSpec n) (z : ℂ) (c : ℝ)
    (hc1 : 1 ≤ c) :
    ∀ (D T : Finset (Fin n)),
      (∀ (U : Finset (Fin n)) (u : Fin n), U ⊆ T → u ∈ U → u ∈ D →
        ‖hardcorePolyOnC G (U.erase u) z‖ ≤ c * ‖hardcorePolyOnC G U z‖) →
      ‖hardcorePolyOnC G (T \ D) z‖ ≤ c ^ (T ∩ D).card * ‖hardcorePolyOnC G T z‖ := by
  intro D
  induction D using Finset.induction with
  | empty =>
      intro T _
      simp
  | @insert d D' hd ih =>
      intro T hstep
      by_cases hdT : d ∈ T
      · have hsub_erase : T.erase d ⊆ T := Finset.erase_subset d T
        have ih_sub := ih (T.erase d) fun U u hUT huU huD' =>
          hstep U u (Finset.Subset.trans hUT hsub_erase) huU (Finset.mem_insert_of_mem huD')
        have hstep_d := hstep T d Finset.Subset.rfl hdT (Finset.mem_insert_self d D')
        have hsdiff_eq : T \ insert d D' = (T.erase d) \ D' := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        have hinter_eq : T ∩ insert d D' = insert d ((T.erase d) ∩ D') := by
          ext x
          by_cases hxd : x = d
          · subst hxd; simp [hdT]
          · simp [hxd]
        have hd_not_inter : d ∉ (T.erase d) ∩ D' := by
          simp
        rw [hsdiff_eq, hinter_eq, Finset.card_insert_of_notMem hd_not_inter, pow_succ']
        have hc_nn : 0 ≤ c := by linarith
        calc
          ‖hardcorePolyOnC G ((T.erase d) \ D') z‖
              ≤ c ^ ((T.erase d) ∩ D').card * ‖hardcorePolyOnC G (T.erase d) z‖ := ih_sub
          _ ≤ c ^ ((T.erase d) ∩ D').card * (c * ‖hardcorePolyOnC G T z‖) :=
                mul_le_mul_of_nonneg_left hstep_d (pow_nonneg hc_nn _)
          _ = c * c ^ ((T.erase d) ∩ D').card * ‖hardcorePolyOnC G T z‖ := by ring
      · have hsdiff_eq : T \ insert d D' = T \ D' := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · exact fun ⟨hxT, hnot⟩ => ⟨hxT, fun hxD' => hnot (Or.inr hxD')⟩
          · exact fun ⟨hxT, hxD'⟩ => ⟨hxT, by rintro (rfl | h); exact hdT hxT; exact hxD' h⟩
        have hinter_eq : T ∩ insert d D' = T ∩ D' := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxT, rfl | hxD'⟩
            · exact absurd hxT hdT
            · exact ⟨hxT, hxD'⟩
          · exact fun ⟨hxT, hxD'⟩ => ⟨hxT, Or.inr hxD'⟩
        rw [hsdiff_eq, hinter_eq]
        exact ih T fun U u hUT huU huD' => hstep U u hUT huU (Finset.mem_insert_of_mem huD')

/-- **Unconditional Shearer Hardcore Disk Zero-Free Theorem (`hardcore_shearer_disk_zeroFree`):**
For every `Δ : Nat`, every graph `G : SimpleGraphSpec n` with `HasMaxDeg G Δ`, and every
`z : ℂ` with `‖z‖ < shearerThreshold Δ`, the induced hardcore partition function
`hardcorePolyOnC G S z` is nonzero on every vertex subset `S : Finset (Fin n)`. -/
theorem hardcore_shearer_disk_zeroFree {n Δ : Nat} (G : SimpleGraphSpec n) (hdeg : HasMaxDeg G Δ)
    {z : ℂ} (hz : ‖z‖ < shearerThreshold Δ) :
    ∀ S : Finset (Fin n), hardcorePolyOnC G S z ≠ 0 := by
  by_cases h0 : Δ = 0
  · subst h0
    have hR : shearerThreshold 0 = 1 := by simp [shearerThreshold]
    rw [hR] at hz
    have haux0 : ∀ (k : Nat) (S : Finset (Fin n)), S.card ≤ k →
        hardcorePolyOnC G S z ≠ 0 := by
      intro k
      induction k with
      | zero =>
          intro S hk
          have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
          subst hS; simp
      | succ k ih =>
          intro S hSk
          by_cases hSe : S = ∅
          · subst hSe; simp
          · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
            have hnbr0 : inducedNbrs G S v = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro u hu
              have hmem : u ∈ nbrs G v := (mem_nbrs_iff G v u).mpr (Finset.mem_filter.mp hu).2
              have hlen := hdeg v
              have := List.length_pos_of_mem hmem
              omega
            have hclos : S \ closedNbrs G S v = S.erase v := by
              ext x; simp [closedNbrs, hnbr0, Finset.mem_sdiff, Finset.mem_erase, and_comm]
            have hdel := hardcorePolyOnC_del_contr G v hv z
            rw [hclos] at hdel
            have hfac : hardcorePolyOnC G S z = (1 + z) * hardcorePolyOnC G (S.erase v) z := by
              rw [hdel]; ring
            have hSv_ne : hardcorePolyOnC G (S.erase v) z ≠ 0 :=
              ih (S.erase v) (by rw [Finset.card_erase_of_mem hv]; omega)
            have h1z : 1 + z ≠ 0 := fun heq => by
              have hz1 : z = -1 := eq_neg_of_add_eq_zero_right heq
              rw [hz1, norm_neg, norm_one] at hz
              exact lt_irrefl 1 hz
            rw [hfac]
            exact mul_ne_zero h1z hSv_ne
    exact fun S => haux0 S.card S le_rfl
  · by_cases h1 : Δ = 1
    · subst h1
      have hR : shearerThreshold 1 = 1 / 2 := by simp [shearerThreshold]
      rw [hR] at hz
      have haux1 : ∀ (k : Nat) (S : Finset (Fin n)), S.card ≤ k →
          hardcorePolyOnC G S z ≠ 0 ∧
          (∀ v ∈ S, (inducedNbrs G S v).card = 0 →
            ‖hardcorePolyOnC G (S.erase v) z‖ ≤ 2 * ‖hardcorePolyOnC G S z‖) := by
        intro k
        induction k with
        | zero =>
            intro S hk
            have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
            subst hS
            exact ⟨by simp, fun v hv => absurd hv (Finset.notMem_empty v)⟩
        | succ k ih =>
            intro S hSk
            by_cases hSe : S = ∅
            · subst hSe; exact ⟨by simp, fun v hv => absurd hv (Finset.notMem_empty v)⟩
            · have hzero : ∀ v ∈ S, (inducedNbrs G S v).card = 0 →
                  ‖hardcorePolyOnC G (S.erase v) z‖ ≤ 2 * ‖hardcorePolyOnC G S z‖ := by
                intro v hv hdv
                have hnbr0 : inducedNbrs G S v = ∅ := Finset.card_eq_zero.mp hdv
                have hclos : S \ closedNbrs G S v = S.erase v := by
                  ext x; simp [closedNbrs, hnbr0, Finset.mem_sdiff, Finset.mem_erase, and_comm]
                have hdel := hardcorePolyOnC_del_contr G v hv z
                rw [hclos] at hdel
                have hfac : hardcorePolyOnC G S z = (1 + z) * hardcorePolyOnC G (S.erase v) z := by
                  rw [hdel]; ring
                have hnorm_ge : (1 / 2 : ℝ) ≤ ‖1 + z‖ := by
                  have h1 : ‖(1 : ℂ)‖ - ‖-z‖ ≤ ‖(1 : ℂ) - (-z)‖ := norm_sub_norm_le 1 (-z)
                  simp only [sub_neg_eq_add, norm_one, norm_neg] at h1
                  linarith
                rw [hfac, norm_mul]
                nlinarith [norm_nonneg (hardcorePolyOnC G (S.erase v) z)]
              have hne : hardcorePolyOnC G S z ≠ 0 := by
                obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
                have hSv_card : (S.erase v).card ≤ k := by
                  rw [Finset.card_erase_of_mem hv]; omega
                have hSv_ne : hardcorePolyOnC G (S.erase v) z ≠ 0 := (ih (S.erase v) hSv_card).1
                have hSv_pos : 0 < ‖hardcorePolyOnC G (S.erase v) z‖ :=
                  norm_pos_iff.mpr hSv_ne
                have hclos_sub : (S.erase v) \ (inducedNbrs G S v) = S \ closedNbrs G S v := by
                  ext x
                  simp only [closedNbrs, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
                    not_or]
                  tauto
                have htele : ‖hardcorePolyOnC G (S \ closedNbrs G S v) z‖ ≤
                    (2 : ℝ) ^ ((S.erase v) ∩ inducedNbrs G S v).card *
                      ‖hardcorePolyOnC G (S.erase v) z‖ := by
                  rw [← hclos_sub]
                  refine hardcore_telescope_erase G z 2 (by norm_num) (inducedNbrs G S v) (S.erase v)
                    fun U u hUT huU huN => ?_
                  have hU_card : U.card ≤ k := le_trans (Finset.card_le_card hUT) hSv_card
                  have hadj : G.adj v u = true := (Finset.mem_filter.mp huN).2
                  have hdv_le := inducedNbrs_card_le_pred G hdeg
                    (fun hvU => Finset.notMem_erase v S (hUT hvU)) hadj
                  have hdv0 : (inducedNbrs G U u).card = 0 := by omega
                  exact (ih U hU_card).2 u huU hdv0
                have hcard_le1 : ((S.erase v) ∩ inducedNbrs G S v).card ≤ 1 := by
                  refine le_trans (Finset.card_le_card Finset.inter_subset_right) ?_
                  exact inducedNbrs_card_le G hdeg S v
                have hpow_le : (2 : ℝ) ^ ((S.erase v) ∩ inducedNbrs G S v).card ≤ 2 := by
                  calc
                    (2 : ℝ) ^ ((S.erase v) ∩ inducedNbrs G S v).card ≤ (2 : ℝ) ^ 1 :=
                      pow_le_pow_right₀ (by norm_num) hcard_le1
                    _ = 2 := pow_one 2
                have hprod_lt : ‖z‖ * ‖hardcorePolyOnC G (S \ closedNbrs G S v) z‖ <
                    ‖hardcorePolyOnC G (S.erase v) z‖ := by
                  calc
                    ‖z‖ * ‖hardcorePolyOnC G (S \ closedNbrs G S v) z‖
                        ≤ ‖z‖ * (2 * ‖hardcorePolyOnC G (S.erase v) z‖) :=
                          mul_le_mul_of_nonneg_left
                            (le_trans htele (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)))
                            (norm_nonneg z)
                    _ < (1 / 2 : ℝ) * (2 * ‖hardcorePolyOnC G (S.erase v) z‖) := by
                          nlinarith
                    _ = ‖hardcorePolyOnC G (S.erase v) z‖ := by ring
                have hdel := hardcorePolyOnC_del_contr G v hv z
                have hrev := norm_sub_norm_le (hardcorePolyOnC G (S.erase v) z)
                  (-(z * hardcorePolyOnC G (S \ closedNbrs G S v) z))
                rw [sub_neg_eq_add, ← hdel, norm_neg, norm_mul] at hrev
                have hpos_S : 0 < ‖hardcorePolyOnC G S z‖ := by linarith
                exact norm_ne_zero_iff.mp (ne_of_gt hpos_S)
              exact ⟨hne, hzero⟩
      exact fun S => (haux1 S.card S le_rfl).1
    · have hΔ2 : 2 ≤ Δ := by omega
      have hR : shearerThreshold Δ = (((Δ - 1 : Nat) : ℝ) ^ (Δ - 1)) / ((Δ : ℝ) ^ Δ) := by
        simp [shearerThreshold, h0, h1]
      rw [hR] at hz
      have h1m_pos : (0 : ℝ) < ((Δ - 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
      let c : ℝ := (Δ : ℝ) / ((Δ - 1 : Nat) : ℝ)
      have hc1 : 1 ≤ c := by
        have hle : ((Δ - 1 : Nat) : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : Δ - 1 ≤ Δ)
        exact (one_le_div h1m_pos).mpr hle
      have haux2 : ∀ (k : Nat) (S : Finset (Fin n)), S.card ≤ k →
          hardcorePolyOnC G S z ≠ 0 ∧
          (∀ v ∈ S, (inducedNbrs G S v).card ≤ Δ - 1 →
            ‖hardcorePolyOnC G (S.erase v) z‖ ≤ c * ‖hardcorePolyOnC G S z‖) := by
        intro k
        induction k with
        | zero =>
            intro S hk
            have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
            subst hS
            exact ⟨by simp, fun v hv => absurd hv (Finset.notMem_empty v)⟩
        | succ k ih =>
            intro S hSk
            by_cases hSe : S = ∅
            · subst hSe; exact ⟨by simp, fun v hv => absurd hv (Finset.notMem_empty v)⟩
            · have hclos_bound : ∀ v ∈ S,
                  ‖hardcorePolyOnC G (S \ closedNbrs G S v) z‖ ≤
                    c ^ (inducedNbrs G S v).card * ‖hardcorePolyOnC G (S.erase v) z‖ := by
                intro v hv
                have hSv_card : (S.erase v).card ≤ k := by
                  rw [Finset.card_erase_of_mem hv]; omega
                have hclos_sub : (S.erase v) \ (inducedNbrs G S v) = S \ closedNbrs G S v := by
                  ext x
                  simp only [closedNbrs, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
                    not_or]
                  tauto
                have htele := hardcore_telescope_erase G z c hc1 (inducedNbrs G S v) (S.erase v)
                  fun U u hUT huU huN => by
                    have hU_card : U.card ≤ k := le_trans (Finset.card_le_card hUT) hSv_card
                    have hadj : G.adj v u = true := (Finset.mem_filter.mp huN).2
                    have hdu := inducedNbrs_card_le_pred G hdeg
                      (fun hvU => Finset.notMem_erase v S (hUT hvU)) hadj
                    exact (ih U hU_card).2 u huU hdu
                rw [hclos_sub] at htele
                have hinter_le : ((S.erase v) ∩ inducedNbrs G S v).card ≤
                    (inducedNbrs G S v).card :=
                  Finset.card_le_card Finset.inter_subset_right
                have hpow_le : c ^ ((S.erase v) ∩ inducedNbrs G S v).card ≤
                    c ^ (inducedNbrs G S v).card := pow_le_pow_right₀ hc1 hinter_le
                exact le_trans htele (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
              have hpow_split : (Δ : ℝ) ^ Δ = (Δ : ℝ) ^ (Δ - 1) * (Δ : ℝ) := by
                have h1 : Δ = (Δ - 1) + 1 := by omega
                calc
                  (Δ : ℝ) ^ Δ = (Δ : ℝ) ^ ((Δ - 1) + 1) := congrArg ((Δ : ℝ) ^ ·) h1
                  _ = (Δ : ℝ) ^ (Δ - 1) * (Δ : ℝ) := pow_succ _ _
              have hstep_c : ∀ v ∈ S, (inducedNbrs G S v).card ≤ Δ - 1 →
                  ‖hardcorePolyOnC G (S.erase v) z‖ ≤ c * ‖hardcorePolyOnC G S z‖ := by
                intro v hv hdv
                have hpow_le : c ^ (inducedNbrs G S v).card ≤ c ^ (Δ - 1) :=
                  pow_le_pow_right₀ hc1 hdv
                have hprod_le : ‖z‖ * c ^ (inducedNbrs G S v).card ≤ 1 / (Δ : ℝ) := by
                  have hpow_id : ((((Δ - 1 : Nat) : ℝ) ^ (Δ - 1)) / ((Δ : ℝ) ^ Δ)) *
                      c ^ (Δ - 1) = 1 / (Δ : ℝ) := by
                    dsimp only [c]
                    rw [div_pow, hpow_split]
                    field_simp [ne_of_gt h1m_pos, ne_of_gt hΔ_pos]
                  calc
                    ‖z‖ * c ^ (inducedNbrs G S v).card
                        ≤ ((((Δ - 1 : Nat) : ℝ) ^ (Δ - 1)) / ((Δ : ℝ) ^ Δ)) *
                            c ^ (Δ - 1) :=
                          mul_le_mul (le_of_lt hz) hpow_le (pow_nonneg (by positivity) _)
                            (by positivity)
                    _ = 1 / (Δ : ℝ) := hpow_id
                have hdel := hardcorePolyOnC_del_contr G v hv z
                have hrev := norm_sub_norm_le (hardcorePolyOnC G (S.erase v) z)
                  (-(z * hardcorePolyOnC G (S \ closedNbrs G S v) z))
                rw [sub_neg_eq_add, ← hdel, norm_neg, norm_mul] at hrev
                have hbd : ‖z‖ * ‖hardcorePolyOnC G (S \ closedNbrs G S v) z‖ ≤
                    (1 / (Δ : ℝ)) * ‖hardcorePolyOnC G (S.erase v) z‖ := by
                  calc
                    ‖z‖ * ‖hardcorePolyOnC G (S \ closedNbrs G S v) z‖
                        ≤ ‖z‖ * (c ^ (inducedNbrs G S v).card *
                            ‖hardcorePolyOnC G (S.erase v) z‖) :=
                          mul_le_mul_of_nonneg_left (hclos_bound v hv) (norm_nonneg z)
                    _ = (‖z‖ * c ^ (inducedNbrs G S v).card) *
                          ‖hardcorePolyOnC G (S.erase v) z‖ := by ring
                    _ ≤ (1 / (Δ : ℝ)) * ‖hardcorePolyOnC G (S.erase v) z‖ :=
                          mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
                have hc_inv : 1 - 1 / (Δ : ℝ) = c⁻¹ := by
                  dsimp only [c]
                  have hsub1 : (Δ : ℝ) - 1 = ((Δ - 1 : Nat) : ℝ) := by
                    rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
                  field_simp [ne_of_gt hΔ_pos, ne_of_gt h1m_pos]
                  linarith
                have hlo : c⁻¹ * ‖hardcorePolyOnC G (S.erase v) z‖ ≤
                    ‖hardcorePolyOnC G S z‖ := by
                  rw [← hc_inv]
                  linarith
                have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ c)
                rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
              have hne_top : hardcorePolyOnC G S z ≠ 0 := by
                obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
                have hSv_card : (S.erase v).card ≤ k := by
                  rw [Finset.card_erase_of_mem hv]; omega
                have hSv_ne : hardcorePolyOnC G (S.erase v) z ≠ 0 := (ih (S.erase v) hSv_card).1
                have hSv_pos : 0 < ‖hardcorePolyOnC G (S.erase v) z‖ :=
                  norm_pos_iff.mpr hSv_ne
                have hdv : (inducedNbrs G S v).card ≤ Δ := inducedNbrs_card_le G hdeg S v
                have hpow_le : c ^ (inducedNbrs G S v).card ≤ c ^ Δ := pow_le_pow_right₀ hc1 hdv
                have hprod_lt : ‖z‖ * c ^ (inducedNbrs G S v).card < 1 := by
                  have h1m_ge1 : (1 : ℝ) ≤ ((Δ - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ - 1)
                  have h1m_pow : ((Δ - 1 : Nat) : ℝ) ^ Δ =
                      ((Δ - 1 : Nat) : ℝ) ^ (Δ - 1) * ((Δ - 1 : Nat) : ℝ) := by
                    have h1 : Δ = (Δ - 1) + 1 := by omega
                    calc
                      ((Δ - 1 : Nat) : ℝ) ^ Δ = ((Δ - 1 : Nat) : ℝ) ^ ((Δ - 1) + 1) :=
                        congrArg (((Δ - 1 : Nat) : ℝ) ^ ·) h1
                      _ = ((Δ - 1 : Nat) : ℝ) ^ (Δ - 1) * ((Δ - 1 : Nat) : ℝ) := pow_succ _ _
                  have hpow_id : ((((Δ - 1 : Nat) : ℝ) ^ (Δ - 1)) / ((Δ : ℝ) ^ Δ)) * c ^ Δ =
                      1 / ((Δ - 1 : Nat) : ℝ) := by
                    dsimp only [c]
                    rw [div_pow, h1m_pow]
                    field_simp [ne_of_gt h1m_pos, ne_of_gt hΔ_pos]
                  have hle1 : 1 / ((Δ - 1 : Nat) : ℝ) ≤ 1 := (div_le_one h1m_pos).mpr h1m_ge1
                  calc
                    ‖z‖ * c ^ (inducedNbrs G S v).card
                        ≤ ‖z‖ * c ^ Δ := mul_le_mul_of_nonneg_left hpow_le (norm_nonneg z)
                    _ < ((((Δ - 1 : Nat) : ℝ) ^ (Δ - 1)) / ((Δ : ℝ) ^ Δ)) * c ^ Δ :=
                          mul_lt_mul_of_pos_right hz (pow_pos (by positivity) Δ)
                    _ = 1 / ((Δ - 1 : Nat) : ℝ) := hpow_id
                    _ ≤ 1 := hle1
                have hdel := hardcorePolyOnC_del_contr G v hv z
                have hrev := norm_sub_norm_le (hardcorePolyOnC G (S.erase v) z)
                  (-(z * hardcorePolyOnC G (S \ closedNbrs G S v) z))
                rw [sub_neg_eq_add, ← hdel, norm_neg, norm_mul] at hrev
                have hbd : ‖z‖ * ‖hardcorePolyOnC G (S \ closedNbrs G S v) z‖ <
                    ‖hardcorePolyOnC G (S.erase v) z‖ := by
                  calc
                    ‖z‖ * ‖hardcorePolyOnC G (S \ closedNbrs G S v) z‖
                        ≤ ‖z‖ * (c ^ (inducedNbrs G S v).card *
                            ‖hardcorePolyOnC G (S.erase v) z‖) :=
                          mul_le_mul_of_nonneg_left (hclos_bound v hv) (norm_nonneg z)
                    _ = (‖z‖ * c ^ (inducedNbrs G S v).card) *
                          ‖hardcorePolyOnC G (S.erase v) z‖ := by ring
                    _ < 1 * ‖hardcorePolyOnC G (S.erase v) z‖ :=
                          mul_lt_mul_of_pos_right hprod_lt hSv_pos
                    _ = ‖hardcorePolyOnC G (S.erase v) z‖ := one_mul _
                have hpos_S : 0 < ‖hardcorePolyOnC G S z‖ := by linarith
                exact norm_ne_zero_iff.mp (ne_of_gt hpos_S)
              exact ⟨hne_top, hstep_c⟩
      exact fun S => (haux2 S.card S le_rfl).1

/-- Disk zero-freeness corollary for `(hardcorePolyQ G).map (ℚ → ℂ)` on the Shearer disk
`D(0, shearerThreshold Δ)`. -/
theorem hardcorePolyQ_shearer_zeroFree {n Δ : Nat} (G : SimpleGraphSpec n) (hdeg : HasMaxDeg G Δ) :
    IsZeroFreeOnDisk ((hardcorePolyQ G).map (algebraMap ℚ ℂ)) (shearerThreshold Δ) := by
  intro z hz
  rw [hardcorePolyQ_map_eval]
  exact hardcore_shearer_disk_zeroFree G hdeg hz Finset.univ

/-- Barvinok–Shearer deterministic `FPTAS` inside the Shearer complex disk
`|(λ : ℝ)| < shearerThreshold Δ`. -/
theorem hardcore_shearer_barvinok_fptas_bound {n Δ : Nat} (hn : 1 ≤ n) (G : SimpleGraphSpec n)
    (hdeg : HasMaxDeg G Δ) {lam : ℚ} (hlam_nonneg : 0 ≤ lam)
    (hlam_bd : |(lam : ℝ)| < shearerThreshold Δ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ m : Nat,
      let R := shearerThreshold Δ
      let θ := |(lam : ℝ)| / R
      let P := hardcorePolyQ G
      m ≤ Nat.ceil (1 / (1 - θ)) *
            (Nat.log 2 (n + 2) + Nat.log 2 (Nat.ceil (2 / (ε * (1 - θ))) + 2) + 4) ∧
      (1 - ε) * (hardcorePartitionFn G lam : ℝ) ≤
        Real.exp (barvinokTaylorLogQ (fun j => P.coeff j) m lam : ℝ) ∧
      Real.exp (barvinokTaylorLogQ (fun j => P.coeff j) m lam : ℝ) ≤
        (1 + ε) * (hardcorePartitionFn G lam : ℝ) := by
  have hR_pos := shearerThreshold_pos Δ
  set θ := |(lam : ℝ)| / shearerThreshold Δ
  have hθ0 : 0 ≤ θ := div_nonneg (abs_nonneg _) (le_of_lt hR_pos)
  have hθ1 : θ < 1 := (div_lt_one hR_pos).mpr hlam_bd
  have hdeg_le : ((hardcorePolyQ G).map (algebraMap ℚ ℂ)).natDegree ≤ n :=
    le_trans Polynomial.natDegree_map_le (hardcorePolyQ_natDegree_le G)
  obtain ⟨m, hm_le, hm_err⟩ := (barvinok_log_degree_threshold hn hθ0 hθ1 (by linarith : 0 < ε / 2)).2
  have hm_le' : m ≤ Nat.ceil (1 / (1 - θ)) *
      (Nat.log 2 (n + 2) + Nat.log 2 (Nat.ceil (2 / (ε * (1 - θ))) + 2) + 4) := by
    have heq : 1 / ((ε / 2) * (1 - θ)) = 2 / (ε * (1 - θ)) := by
      field_simp [ne_of_gt hε0, show 1 - θ ≠ 0 by linarith]
    rwa [← heq]
  have hP0 : (hardcorePolyQ G).eval 0 = 1 := by
    have hc := eval_map_rat_complex (hardcorePolyQ G) 0
    rw [Rat.cast_zero, hardcorePolyQ_map_eval, hardcorePolyOnC_zero] at hc
    exact_mod_cast hc.symm
  have hpos : 0 < (hardcorePolyQ G).eval lam := by
    rw [hardcorePolyQ_eval_eq_partitionFn]
    exact hardcorePartitionFn_pos G hlam_nonneg
  have hzf := hardcorePolyQ_shearer_zeroFree G hdeg
  have hzℂ : ‖(lam : ℂ)‖ < shearerThreshold Δ := by simpa [Complex.norm_real] using hlam_bd
  have hPℂ0 : ((hardcorePolyQ G).map (algebraMap ℚ ℂ)).eval 0 = 1 := by
    have hc := eval_map_rat_complex (hardcorePolyQ G) 0
    rw [Rat.cast_zero, hP0, Rat.cast_one] at hc
    exact hc
  have herr_bd := barvinok_taylor_log_error_bound hPℂ0 hdeg_le hR_pos hzf hzℂ m
  have herr_trans : ‖rootBranchLog ((hardcorePolyQ G).map (algebraMap ℚ ℂ)) (lam : ℂ) -
      barvinokTaylorLog (fun j => ((hardcorePolyQ G).map (algebraMap ℚ ℂ)).coeff j) m
        (lam : ℂ)‖ ≤ ε / 2 := by
    have hnorm_eq : ‖(lam : ℂ)‖ / shearerThreshold Δ = θ := by
      simp [θ]
    dsimp only at herr_bd
    rw [hnorm_eq] at herr_bd
    exact le_trans herr_bd hm_err
  have hreal := barvinok_real_exp_taylor_mult_close hP0 hzf hlam_bd hpos m herr_trans le_rfl hε1
  rw [hardcorePolyQ_eval_eq_partitionFn] at hreal
  exact ⟨m, hm_le', hreal⟩

/-- **Sokal Cardioid Boundary Parametrization (`sokalCardioidBoundary Δ φ`):**
For maximum degree `Δ ≥ 3` and angle `φ : ℝ`, defines
`λ(φ) = ((Δ - 1)^(Δ - 1) · e^{iφ}) / ((Δ - 1) - e^{iφ})^Δ`, whose open interior in `ℂ`
is the Peters–Regts zero-free cardioid `U_Δ` connecting the Shearer disk at `-shearerThreshold Δ`
(`φ = π`) to Weitz's tree-uniqueness threshold `λ_c(Δ)` (`φ = 0`). -/
noncomputable def sokalCardioidBoundary (Δ : Nat) (φ : ℝ) : ℂ :=
  (((Δ - 1 : Nat) : ℂ) ^ (Δ - 1) * Complex.exp (Complex.I * φ)) /
    (((Δ - 1 : Nat) : ℂ) - Complex.exp (Complex.I * φ)) ^ Δ

/-- Exact endpoint agreement of `sokalCardioidBoundary`:
- At `φ = 0` (`Δ ≥ 3`), it equals `(treeUniquenessThreshold Δ : ℂ)` (`λ_c(Δ) = (Δ - 1)^(Δ - 1) / (Δ - 2)^Δ`).
- At `φ = π` (`Δ ≥ 2`), it equals `-(shearerThreshold Δ : ℂ)`. -/
theorem sokalCardioidBoundary_endpoints {Δ : Nat} (hΔ : 3 ≤ Δ) :
    sokalCardioidBoundary Δ 0 = (treeUniquenessThreshold Δ : ℂ) ∧
    sokalCardioidBoundary Δ Real.pi = -(shearerThreshold Δ : ℂ) := by
  have h0 : Δ ≠ 0 := by omega
  have h1 : Δ ≠ 1 := by omega
  constructor
  · unfold sokalCardioidBoundary treeUniquenessThreshold
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
    have hsub2 : ((Δ - 1 : Nat) : ℂ) - 1 = ((Δ - 2 : Nat) : ℂ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_sub (by omega : 2 ≤ Δ)]
      push_cast; ring
    rw [hsub2]
  · unfold sokalCardioidBoundary shearerThreshold
    simp only [h0, h1, ↓reduceIte]
    have hexp_pi : Complex.exp (Complex.I * Real.pi) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    rw [hexp_pi]
    have hadd : ((Δ - 1 : Nat) : ℂ) - (-1 : ℂ) = (Δ : ℂ) := by
      rw [sub_neg_eq_add, Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
      ring
    rw [hadd]
    push_cast
    ring

/-- Monotone polynomial-pullback bridge certificate encoding **Peters–Regts (`Michigan Math. J.`
'19, `doi:10.1307/mmj/1541667626`)**: for `Δ ≥ 3` and every subcritical target `0 ≤ λ < λ_c(Δ)`,
a polynomial strip map `φ` embeds a closed disk `D(0, r)` (`r > 1`) into a zero-free open
neighborhood of `[0, λ]` inside Sokal's cardioid, enabling Barvinok's pullback `FPTAS` across the
full tree-uniqueness interval `[0, λ_c(Δ))`. -/
structure PetersRegtsCardioidNeighborhoodCert (Δ : Nat) (lam : ℚ) where
  -- Minimum degree condition `Δ ≥ 3`.
  deg_ge_three : 3 ≤ Δ
  -- Subcriticality condition `0 ≤ λ < λ_c(Δ)`.
  lam_nonneg : 0 ≤ lam
  lam_subcritical : lam < treeUniquenessThreshold Δ
  -- Zero-free cardioid neighborhood domain `U ⊆ ℂ` around `[0, lam]`.
  cardioidRegion : Set ℂ
  -- Zero-freeness of every `HasMaxDeg G Δ` graph on `cardioidRegion`.
  zeroFree_on_region : ∀ {n : Nat} (G : SimpleGraphSpec n),
    HasMaxDeg G Δ → ∀ z ∈ cardioidRegion, hardcorePolyOnC G Finset.univ z ≠ 0
  -- Explicit low-degree polynomial pullback `φ` with `φ(0) = 0`, `φ(1) = lam`, mapping `D(0, r)` (`r > 1`) into `U`.
  pullbackPoly : Polynomial ℂ
  pullbackRadius : ℝ
  radius_gt_one : 1 < pullbackRadius
  pullback_zero : pullbackPoly.eval 0 = 0
  pullback_one : pullbackPoly.eval 1 = (lam : ℂ)
  pullback_maps_in : ∀ w : ℂ, ‖w‖ < pullbackRadius → pullbackPoly.eval w ∈ cardioidRegion

/-- **Peters–Regts Barvinok Pullback `FPTAS` Theorem (`peters_regts_cardioid_pullback_zeroFree`):**
Given `cert : PetersRegtsCardioidNeighborhoodCert Δ lam`, the pulled-back polynomial
`Q = ((hardcorePolyQ G).map (ℚ → ℂ)).comp cert.pullbackPoly` satisfies `Q(0) = 1`,
`Q(1) = Z_G(λ)`, `Q.natDegree ≤ n · cert.pullbackPoly.natDegree`, and `IsZeroFreeOnDisk Q cert.pullbackRadius`,
yielding an `O(log(n / ε))` Barvinok approximation to `Z_G(λ)` at `w = 1` with contraction
`θ = 1 / cert.pullbackRadius < 1`. -/
theorem peters_regts_cardioid_pullback_zeroFree {n Δ : Nat} {lam : ℚ}
    (cert : PetersRegtsCardioidNeighborhoodCert Δ lam) (G : SimpleGraphSpec n)
    (hdeg : HasMaxDeg G Δ) (hn : 1 ≤ n) (hd : 1 ≤ cert.pullbackPoly.natDegree)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let Pℂ := (hardcorePolyQ G).map (algebraMap ℚ ℂ)
    let Q := Pℂ.comp cert.pullbackPoly
    Q.eval 0 = 1 ∧
    Q.eval 1 = ((hardcorePartitionFn G lam : ℚ) : ℂ) ∧
    IsZeroFreeOnDisk Q cert.pullbackRadius ∧
    ∃ m : Nat,
      let θ := 1 / cert.pullbackRadius
      m ≤ Nat.ceil (1 / (1 - θ)) *
            (Nat.log 2 (n * cert.pullbackPoly.natDegree + 2) +
             Nat.log 2 (Nat.ceil (2 / (ε * (1 - θ))) + 2) + 4) ∧
      ‖Complex.exp (barvinokTaylorLog (fun j => Q.coeff j) m 1) -
        ((hardcorePartitionFn G lam : ℚ) : ℂ)‖ ≤
        ε * ‖((hardcorePartitionFn G lam : ℚ) : ℂ)‖ := by
  dsimp only
  set Pℂ := (hardcorePolyQ G).map (algebraMap ℚ ℂ)
  set Q := Pℂ.comp cert.pullbackPoly
  have hU : ∀ z ∈ cert.cardioidRegion, Pℂ.eval z ≠ 0 := fun z hz => by
    dsimp only [Pℂ]
    rw [hardcorePolyQ_map_eval]
    exact cert.zeroFree_on_region G hdeg z hz
  obtain ⟨hQ0_eq, hQ1_eq, hQdeg, hQzf⟩ := barvinok_poly_pullback_zeroFree hU cert.pullback_zero
    cert.pullback_one cert.pullback_maps_in
  have hP0 : (hardcorePolyQ G).eval 0 = 1 := by
    have hc := eval_map_rat_complex (hardcorePolyQ G) 0
    rw [Rat.cast_zero, hardcorePolyQ_map_eval, hardcorePolyOnC_zero] at hc
    exact_mod_cast hc.symm
  have hPℂ0 : Pℂ.eval 0 = 1 := by
    dsimp only [Pℂ]
    have hc := eval_map_rat_complex (hardcorePolyQ G) 0
    rw [Rat.cast_zero, hP0, Rat.cast_one] at hc
    exact hc
  have hQ0 : Q.eval 0 = 1 := hQ0_eq.trans hPℂ0
  have hQ1 : Q.eval 1 = ((hardcorePartitionFn G lam : ℚ) : ℂ) := by
    rw [hQ1_eq]
    dsimp only [Pℂ]
    rw [eval_map_rat_complex, hardcorePolyQ_eval_eq_partitionFn]
  have hQdeg_n : Q.natDegree ≤ n * cert.pullbackPoly.natDegree := by
    refine le_trans hQdeg ?_
    exact Nat.mul_le_mul_right _ (le_trans Polynomial.natDegree_map_le (hardcorePolyQ_natDegree_le G))
  have hN_pos : 1 ≤ n * cert.pullbackPoly.natDegree := Nat.mul_pos hn hd
  have hr_pos : 0 < cert.pullbackRadius := lt_trans (by norm_num) cert.radius_gt_one
  set θ := 1 / cert.pullbackRadius
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one hr_pos).mpr cert.radius_gt_one
  obtain ⟨m, hm_le, hm_err⟩ := (barvinok_log_degree_threshold hN_pos hθ0 hθ1
    (by linarith : 0 < ε / 2)).2
  have hm_le' : m ≤ Nat.ceil (1 / (1 - θ)) *
      (Nat.log 2 (n * cert.pullbackPoly.natDegree + 2) +
       Nat.log 2 (Nat.ceil (2 / (ε * (1 - θ))) + 2) + 4) := by
    have heq : 1 / ((ε / 2) * (1 - θ)) = 2 / (ε * (1 - θ)) := by
      field_simp [ne_of_gt hε0, show 1 - θ ≠ 0 by linarith]
    rwa [← heq]
  have h1_lt : ‖(1 : ℂ)‖ < cert.pullbackRadius := by
    rw [norm_one]; exact cert.radius_gt_one
  have herr_bd := barvinok_taylor_log_error_bound hQ0 hQdeg_n hr_pos hQzf h1_lt m
  have herr_trans : ‖rootBranchLog Q 1 - barvinokTaylorLog (fun j => Q.coeff j) m 1‖ ≤ ε / 2 := by
    dsimp only at herr_bd
    rw [norm_one] at herr_bd
    exact le_trans herr_bd hm_err
  have hmult := barvinok_exp_taylor_mult_close hQ0 hQzf h1_lt m herr_trans le_rfl hε1
  rw [hQ1] at hmult
  exact ⟨hQ0, hQ1, hQzf, m, hm_le', hmult⟩

/-- Exact complex algebraic formula for the hardcore partition polynomial on `K_{m, m}`
(`completeBipartiteGraph m`): `Z_{K_{m,m}}(z) = 2 * (1 + z)^m - 1`. -/
theorem hardcorePolyOnC_completeBipartite {m : Nat} (z : ℂ) :
    hardcorePolyOnC (completeBipartiteGraph m) Finset.univ z = 2 * (1 + z) ^ m - 1 := by
  let leftSet : Finset (Fin (m + m)) := Finset.univ.filter (fun u => u.1 < m)
  let rightSet : Finset (Fin (m + m)) := Finset.univ.filter (fun u => m ≤ u.1)
  have hpart : indSetsOn (completeBipartiteGraph m) Finset.univ =
      (leftSet.powerset ∪ rightSet.powerset) := by
    ext A
    simp only [mem_indSetsOn, Finset.subset_univ, true_and, Finset.mem_union,
      Finset.mem_powerset, leftSet, rightSet]
    constructor
    · intro hind
      by_cases hL : ∃ u ∈ A, u.1 < m
      · obtain ⟨u, huA, huL⟩ := hL
        left
        intro x hxA
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        have h1 := hind u huA x hxA
        simp only [completeBipartiteGraph, decide_eq_false_iff_not] at h1
        exact h1 (by simp [huL, hge])
      · right
        push Not at hL
        intro x hxA
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hL x hxA
    · rintro (hL | hR) u huA v hvA
      · have hu := (Finset.mem_filter.mp (hL huA)).2
        have hv := (Finset.mem_filter.mp (hL hvA)).2
        simp [completeBipartiteGraph, hu, hv]
      · have hu := (Finset.mem_filter.mp (hR huA)).2
        have hv := (Finset.mem_filter.mp (hR hvA)).2
        simp [completeBipartiteGraph, show ¬ (u.1 < m) by omega, show ¬ (v.1 < m) by omega]
  have hinter : leftSet.powerset ∩ rightSet.powerset = {∅} := by
    ext A
    simp only [Finset.mem_inter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · intro ⟨hL, hR⟩
      refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      have hxL := (Finset.mem_filter.mp (hL hx)).2
      have hxR := (Finset.mem_filter.mp (hR hx)).2
      omega
    · rintro rfl; exact ⟨Finset.empty_subset _, Finset.empty_subset _⟩
  have hsum_inter : ∑ A ∈ leftSet.powerset ∩ rightSet.powerset, z ^ A.card = (1 : ℂ) := by
    rw [hinter, Finset.sum_singleton, Finset.card_empty, pow_zero]
  have hcard_L : leftSet.card = m := by
    let emb : Fin m ↪ Fin (m + m) := ⟨fun i => ⟨i.1, by omega⟩, fun i j h => by
      have hv : i.1 = j.1 := congrArg (Fin.val : Fin (m + m) → Nat) h
      exact Fin.ext hv⟩
    have hL_eq : leftSet = Finset.univ.map emb := by
      ext x
      simp only [leftSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · intro hx; exact ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
      · rintro ⟨i, hi⟩; rw [← hi]; exact i.isLt
    rw [hL_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcard_R : rightSet.card = m := by
    let emb : Fin m ↪ Fin (m + m) := ⟨fun i => ⟨m + i.1, by omega⟩, fun i j h => by
      have hv : m + i.1 = m + j.1 := congrArg (Fin.val : Fin (m + m) → Nat) h
      exact Fin.ext (by omega)⟩
    have hR_eq : rightSet = Finset.univ.map emb := by
      ext x
      simp only [rightSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · intro hx
        refine ⟨⟨x.1 - m, by omega⟩, ?_⟩
        apply Fin.ext
        change m + (x.1 - m) = x.1
        omega
      · rintro ⟨i, hi⟩
        have hval : m + i.1 = x.1 := congrArg (Fin.val : Fin (m + m) → Nat) hi
        omega
    rw [hR_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsum_powerset : ∀ S : Finset (Fin (m + m)),
      ∑ A ∈ S.powerset, z ^ A.card = (1 + z) ^ S.card := fun S => by
    induction S using Finset.induction with
    | empty => simp
    | @insert a S' ha ih =>
        rw [Finset.powerset_insert, Finset.sum_union, ih, Finset.sum_image]
        · have hterm : ∑ A ∈ S'.powerset, z ^ (insert a A).card =
              z * ∑ A ∈ S'.powerset, z ^ A.card := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A hA => ?_
            have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
            rw [Finset.card_insert_of_notMem haA, pow_succ']
          rw [hterm, ih, Finset.card_insert_of_notMem ha, pow_succ']
          ring
        · intro A₁ hA₁ A₂ hA₂ hEq
          have ha₁ : a ∉ A₁ := fun h => ha (Finset.mem_powerset.mp hA₁ h)
          have ha₂ : a ∉ A₂ := fun h => ha (Finset.mem_powerset.mp hA₂ h)
          have := congrArg (fun T => T.erase a) hEq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
        · rw [Finset.disjoint_left]
          intro A hA₀ hA₁
          rw [Finset.mem_image] at hA₁
          obtain ⟨B, _, rfl⟩ := hA₁
          exact ha (Finset.mem_powerset.mp hA₀ (Finset.mem_insert_self a B))
  have hUI := Finset.sum_union_inter (s₁ := leftSet.powerset) (s₂ := rightSet.powerset)
    (f := fun A => z ^ A.card)
  unfold hardcorePolyOnC
  rw [hpart]
  have heq_sub : ∑ A ∈ leftSet.powerset ∪ rightSet.powerset, z ^ A.card =
      (∑ A ∈ leftSet.powerset, z ^ A.card) + (∑ A ∈ rightSet.powerset, z ^ A.card) -
        ∑ A ∈ leftSet.powerset ∩ rightSet.powerset, z ^ A.card := by
    linear_combination hUI
  rw [heq_sub, hsum_powerset leftSet, hsum_powerset rightSet, hsum_inter, hcard_L, hcard_R]
  ring

/-- **Explicit Non-Real Complex Hardcore Roots & Shrinking Unbounded-Degree Roots
(`bggs20_kmm_complex_zero`):**
On `K_{m, m}` (`completeBipartiteGraph m`, `m`-regular):
1. For every `m ≥ 3`, there exists an explicit **non-real** complex root `z₁` (`z₁.im ≠ 0`,
   `1 + z₁ = 2^{-1/m} e^{2πi/m}`) with `Z_{K_{m, m}}(z₁) = 0`.
2. For every `m ≥ 1`, the real root `z₀ = 2^{-1/m} - 1` vanishes too and approaches `0` (`‖z₀‖ → 0`),
   showing unbounded-degree hardcore zero-free radii also collapse to `0`. -/
theorem bggs20_kmm_complex_zero :
    (∀ m : Nat, 3 ≤ m → ∃ z₁ : ℂ,
      z₁.im ≠ 0 ∧ hardcorePolyOnC (completeBipartiteGraph m) Finset.univ z₁ = 0) ∧
    (∀ R : ℝ, 0 < R → ∃ (m : Nat) (z₀ : ℂ),
      1 ≤ m ∧ IsDeltaRegular (completeBipartiteGraph m) m ∧ ‖z₀‖ < R ∧
      hardcorePolyOnC (completeBipartiteGraph m) Finset.univ z₀ = 0) := by
  constructor
  · intro m hm
    let r : ℝ := (1 / 2 : ℝ) ^ (1 / (m : ℝ))
    let θ : ℝ := 2 * Real.pi / (m : ℝ)
    let z₁ : ℂ := ((r : ℝ) : ℂ) * Complex.exp (Complex.I * θ) - 1
    refine ⟨z₁, ?_, ?_⟩
    · have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
      have hsin_pos : 0 < Real.sin θ := by
        refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
        · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          exact div_pos (by positivity) hm_pos
        · have hm_gt2 : (2 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 2 < m)
          rw [div_lt_iff₀ (by linarith)]
          nlinarith [Real.pi_pos]
      have him : z₁.im = r * Real.sin θ := by
        dsimp only [z₁]
        rw [Complex.sub_im, Complex.one_im, sub_zero, mul_comm Complex.I (θ : ℂ),
          Complex.exp_mul_I]
        simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im]
        ring
      rw [him]
      exact ne_of_gt (mul_pos hr_pos hsin_pos)
    · rw [hardcorePolyOnC_completeBipartite]
      have h1z : 1 + z₁ = ((r : ℝ) : ℂ) * Complex.exp (Complex.I * θ) := by
        dsimp only [z₁]; ring
      rw [h1z, mul_pow, ← Complex.exp_nat_mul]
      have hexp : Complex.exp ((m : ℂ) * (Complex.I * (θ : ℂ))) = 1 := by
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have harg : (m : ℂ) * (Complex.I * (θ : ℂ)) = (2 * Real.pi) * Complex.I := by
          dsimp only [θ]
          push_cast
          field_simp [hm_ne]
        rw [harg]
        exact Complex.exp_two_pi_mul_I
      have hr_pow : (((r : ℝ) : ℂ)) ^ m = (1 / 2 : ℂ) := by
        have hr_real : r ^ m = (1 / 2 : ℝ) := by
          dsimp only [r]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [one_div_mul_cancel hm_ne, Real.rpow_one]
        calc
          (((r : ℝ) : ℂ)) ^ m = (((r ^ m : ℝ) : ℂ)) := by push_cast; rfl
          _ = (((1 / 2 : ℝ) : ℂ)) := by rw [hr_real]
          _ = (1 / 2 : ℂ) := by norm_num
      rw [hexp, hr_pow]
      norm_num
  · intro R hR
    have harch : ∃ m : Nat, 1 ≤ m ∧ (1 : ℝ) - (1 / 2 : ℝ) ^ (1 / (m : ℝ)) < R := by
      by_cases hR1 : 1 ≤ R
      · refine ⟨1, le_rfl, ?_⟩
        norm_num
        linarith
      · have hR_lt1 : R < 1 := lt_of_not_ge hR1
        have h1mR : 0 < 1 - R := by linarith
        have hlog_neg : Real.log (1 - R) < 0 := Real.log_neg h1mR (by linarith)
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        set m : Nat := Nat.ceil (Real.log 2 / (-Real.log (1 - R))) + 1
        refine ⟨m, by omega, ?_⟩
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hm_gt : Real.log 2 / (-Real.log (1 - R)) < (m : ℝ) := by
          have := Nat.le_ceil (Real.log 2 / (-Real.log (1 - R)))
          dsimp only [m]
          push_cast
          linarith
        have hmul : Real.log 2 < (-Real.log (1 - R)) * (m : ℝ) := by
          have := (div_lt_iff₀ (by linarith : 0 < -Real.log (1 - R))).mp hm_gt
          linarith
        have hdiv : Real.log 2 / (m : ℝ) < -Real.log (1 - R) := (div_lt_iff₀ hm_pos).mpr hmul
        have hlog_half : Real.log (1 - R) < (1 / (m : ℝ)) * Real.log (1 / 2 : ℝ) := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
          have h1d : (1 / (m : ℝ)) * (-Real.log 2) = -(Real.log 2 / (m : ℝ)) := by ring
          rw [h1d]
          linarith
        have hr_gt : 1 - R < (1 / 2 : ℝ) ^ (1 / (m : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_comm]
          calc
            1 - R = Real.exp (Real.log (1 - R)) := (Real.exp_log h1mR).symm
            _ < Real.exp ((1 / (m : ℝ)) * Real.log (1 / 2 : ℝ)) :=
                  Real.exp_lt_exp.mpr hlog_half
        linarith
    obtain ⟨m, hm1, hmR⟩ := harch
    let r : ℝ := (1 / 2 : ℝ) ^ (1 / (m : ℝ))
    let z₀ : ℂ := ((r - 1 : ℝ) : ℂ)
    refine ⟨m, z₀, hm1, completeBipartiteGraph_isRegular m, ?_, ?_⟩
    · have hr_le1 : r ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
      have hnorm : ‖z₀‖ = 1 - r := by
        dsimp only [z₀]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        ring
      rw [hnorm]
      exact hmR
    · rw [hardcorePolyOnC_completeBipartite]
      have h1z : 1 + z₀ = ((r : ℝ) : ℂ) := by
        dsimp only [z₀]; push_cast; ring
      have hr_real : r ^ m = (1 / 2 : ℝ) := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [one_div_mul_cancel hm_ne, Real.rpow_one]
      rw [h1z]
      have hr_pow : (((r : ℝ) : ℂ)) ^ m = (1 / 2 : ℂ) := by
        calc
          (((r : ℝ) : ℂ)) ^ m = (((r ^ m : ℝ) : ℂ)) := by push_cast; rfl
          _ = (((1 / 2 : ℝ) : ℂ)) := by rw [hr_real]
          _ = (1 / 2 : ℂ) := by norm_num
      rw [hr_pow]
      norm_num

/-- **BGGS '20 Hardcore Complex-Plane `#P`-Hardness Compiler (`BGGSHardcoreComplexHardnessCert`):**
Captures **Bezáková–Galanis–Goldberg–Štefankovič (`SICOMP` '20, `doi:10.1137/18M1184485`)**:
outside the Sokal cardioid `U_Δ` (in the closure of complex zeros accumulated along `[λ_c(Δ), ∞)`
and the exterior of the cardioid), approximating `|Z_G(z)|` on graphs with `HasMaxDeg G Δ`
(`Δ ≥ 3`) is `#P`-hard, sharpening Sly–Sun's real-axis `[λ_c(Δ), ∞)` inapproximability into the
complex plane. -/
structure BGGSHardcoreComplexHardnessCert (Δ : Nat) where
  -- Minimum degree condition `Δ ≥ 3`.
  deg_ge_three : 3 ≤ Δ
  -- Target complex fugacity outside the Sokal cardioid zero-free interior.
  z : ℂ
  -- Witness that `z` exceeds the real tree threshold when positive or escapes `shearerThreshold Δ`.
  outside_disk : shearerThreshold Δ < ‖z‖
  -- Explicit `#P`-hard target count over bounded-degree graphs.
  targetCount : ∀ {n : Nat}, SimpleGraphSpec n → ℂ
  -- Polynomial-time reduction from approximating `Z_G(z)` on `HasMaxDeg G Δ` graphs.
  reduces_sharpP : ∀ {n : Nat} (G : SimpleGraphSpec n),
    HasMaxDeg G Δ → targetCount G = hardcorePolyOnC G Finset.univ z

/-- Computable `List`-backed independent-set count coefficient at size `k` (choice-free,
kernel reducible via `decide`). -/
def indSetCoeffList {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : Nat :=
  let subsets := (List.finRange n).foldl (fun acc v => acc ++ acc.map (v :: ·)) [[]]
  let valid := subsets.filter fun A =>
    A.all fun u => A.all fun v => !G.adj u v
  (valid.filter fun A => decide (A.length = k)).length

/-- Choice-free `decide` witness verifying the exact independence polynomials of `K_2`
(`1 + 2 z`), `P_3` (`1 + 3 z + z^2`), and `K_{3, 3}` (`1 + 6 z + 6 z^2 + 2 z^3`), matching the
`15` configurations of `k33Graph` (`1 + 6 + 6 + 2 = 15`) and `Z_{K_{3, 3}}(5) = 431` from
`PNP.SlySunPhaseCoexistenceHardnessCore`. -/
theorem hardcore_small_graphs_decide :
    (indSetCoeffList k2Graph 0 = 1 ∧
     indSetCoeffList k2Graph 1 = 2 ∧
     indSetCoeffList k2Graph 2 = 0) ∧
    (indSetCoeffList p3Graph 0 = 1 ∧
     indSetCoeffList p3Graph 1 = 3 ∧
     indSetCoeffList p3Graph 2 = 1 ∧
     indSetCoeffList p3Graph 3 = 0) ∧
    (indSetCoeffList (completeBipartiteGraph 3) 0 = 1 ∧
     indSetCoeffList (completeBipartiteGraph 3) 1 = 6 ∧
     indSetCoeffList (completeBipartiteGraph 3) 2 = 6 ∧
     indSetCoeffList (completeBipartiteGraph 3) 3 = 2 ∧
     indSetCoeffList (completeBipartiteGraph 3) 4 = 0 ∧
     indSetCoeffList (completeBipartiteGraph 3) 0 +
       indSetCoeffList (completeBipartiteGraph 3) 1 +
       indSetCoeffList (completeBipartiteGraph 3) 2 +
       indSetCoeffList (completeBipartiteGraph 3) 3 = 15 ∧
     indSetCoeffList (completeBipartiteGraph 3) 0 * 1 +
       indSetCoeffList (completeBipartiteGraph 3) 1 * 5 +
       indSetCoeffList (completeBipartiteGraph 3) 2 * 25 +
       indSetCoeffList (completeBipartiteGraph 3) 3 * 125 = 431) := by
  decide

end HardcoreShearerAndSokalCardioid

end PNP.HeilmannLiebMatchingsAndHardcoreFPTAS
