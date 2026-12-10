/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCC25BoundedTreewidthAndPathwidthCore
import PNP.BCC25MonotoneBoundedDepthHomCore
import PNP.BCC25MonotoneParseTreeExtractionCore
import PNP.KPRHomomorphismSeparationsCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# BCC '25 Exact `Θ(n^{ptw_Δ+1})` / `Θ(n^{ppw_Δ+1})` Laws & Repaired Monotone Depth Hierarchy

This module completes the lower-bound, exact two-sided characterization, and repaired depth
hierarchy theorems of C. S. Bhargav, Shiteng Chen, Radu Curticapean, and Prateek Dwivedi,
*Monotone Bounded-Depth Complexity of Homomorphism Polynomials*, *MFCS 2025*, LIPIcs Vol. 345,
Art. 19 (`https://doi.org/10.4230/LIPIcs.MFCS.2025.19`; full version
`https://doi.org/10.48550/arXiv.2505.22894`):

1. **`Q_max` Outer-Context Lower Bounds & Exact `Θ(n^{ptw_Δ+1})` / `Θ(n^{ppw_Δ+1})` (`Section 1`):**
   - Proves `nonIso_kway_card_le` (generalizing KPR multi-part boundary freezing to arbitrary
     pattern graphs with isolated degree-`0` vertices `[BCC25-E2]`), **Theorem 23**
     (`n ^ (ptw_Δ(H) + 1) ≤ C.mulGateCount ≤ C.gateCount ≤ C.totalSize`), **Theorem 24**
     (`n ^ (ppw_Δ(H) + 1) ≤ C.mulGateCount` for `IsSkewProd`, `≤ A.numEdges ≤ A.size` for
     `LinearMonoABP` of `len ≤ Δ`, and `≤ A.edges.length ≤ A.size` for `MonoABP` of walk length
     `≤ Δ`), and **Theorems 1 & 2** (exact two-sided characterizations).

2. **`[BCC25-E1]` Scaling Counterexample & Repaired Theorems 25 & 3 (`Section 2`):**
   - Formalizes the published `H_Δ := T_{Δ+2}` vertex-count blowup (`|V(T_{Δ+2})| > d^{Δ+1}`,
     witnesses `85, 121, 364` vs `53, 94, 283`, `∀ C, ∃ d ≥ 2, |V(T_{Δ+2})| > C * d^Δ`) and the
     `L899` `O(n |H_Δ|)` refutation (`ptw_{Δ+1} = 1 ⟹ C.totalSize ≥ n^2`).
   - Proves **Repaired Theorem 25** on `H'_Δ := pendant2Tree d Δ` (`2 d^Δ ≤ |V(H'_Δ)| ≤ 4 d^Δ`,
     `(H'_Δ)^† = T_{Δ+1}`): computable in `≤ 9 |V(H'_Δ)| n^2 = O(n^2 |H'_Δ|)` size at product-depth
     `Δ + 1` (with zero `Δ` factor!) while requiring `≥ n^d = n^{Ω(|H'_Δ|^{1/Δ})}` size at
     product-depth `Δ`, and derives **Repaired Theorem 3** (`|V(H_{Δ,n})| = Θ_Δ(n)`, `≤ 9 n^3` at
     depth `Δ + 1` vs `n^{Ω(n^{1/Δ})}` superpolynomial lower bound at depth `Δ`).

3. **Path Compression, Helly Clique Containment, & Monotone ABP / Skew Separations (`Section 3`):**
   - Establishes `pwDelta_eq_of_ge_numV`, `ppwDelta_eq_of_ge_edges`, Helly clique containment
     `clique_contained_in_some_bag`, the `disjointCliques (Δ + 1) d` skew-depth / length-`Δ` vs
     `Δ + 1` width separation (`O((Δ + 1) n^d)` vs `≥ n^{2d}`), and the `patternPath (Δ + 2)`
     degree-threshold monotone ABP separation (`O(Δ n^2)` at length `Δ + 1` vs impossible at `≤ Δ`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BCC25MonotoneDepthHierarchyTheorem

open scoped BigOperators
open PNP.MonotoneAlgebraicCore
open PNP.MonotoneHomomorphismHierarchyCore
open PNP.KPRHomomorphismSeparationsCore
open PNP.BCC25BoundedTreewidthAndPathwidthCore
open PNP.BCC25MonotoneBoundedDepthHomCore
open PNP.BCC25MonotoneParseTreeExtractionCore

/-! ## Section 1: `Q_max` Lower Bounds (`Theorems 23 & 24`) & Exact `Theorems 1 & 2` -/

section QMaxLowerBounds

private theorem lhomMonomial_exp_at {G : PatternGraph} {V : Nat} (hV : 0 < V)
    (φ : Fin G.numV → Fin V) (e : Fin G.edges.length) (a b : Fin V) :
    (lhomMonomial G V φ).exp (lhomVarIdx G V e a b) =
      if a = φ (edgeU G e) ∧ b = φ (edgeV G e) then 1 else 0 := by
  dsimp only [lhomMonomial]
  rw [ite_eq_left hV]
  have hed : lhomEdgeOfIdx G V (lhomVarIdx G V e a b) = e :=
    (lhomVarIdx_inj (lhomVarIdx_eta G V hV (lhomVarIdx G V e a b))).1
  rw [hed]
  by_cases h : a = φ (edgeU G e) ∧ b = φ (edgeV G e)
  · rcases h with ⟨rfl, rfl⟩; simp
  · have hne : lhomVarIdx G V e a b ≠ lhomVarIdx G V e (φ (edgeU G e)) (φ (edgeV G e)) :=
      fun h0 => h ⟨(lhomVarIdx_inj h0).2.1, (lhomVarIdx_inj h0).2.2⟩
    simp [h, hne]

private theorem exp_le_blockExp {G : PatternGraph} {V : Nat}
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

private theorem twoFactor_freeze_color {G : PatternGraph} {V : Nat} (hV : 0 < V)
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
      Nat.eq_zero_of_le_zero (hb_z ▸ exp_le_blockExp b e₁ _ _)
    have hexp_b0 : b₀.exp (lhomVarIdx G V e₁ (φ (edgeU G e₁)) (φ (edgeV G e₁))) = 0 :=
      Nat.eq_zero_of_le_zero (hb0_z ▸ exp_le_blockExp b₀ e₁ _ _)
    have hL : (lhomMonomial G V φ).exp (lhomVarIdx G V e₁ (φ (edgeU G e₁)) (φ (edgeV G e₁))) =
        (lhomMonomial G V φ_mid).exp (lhomVarIdx G V e₁ (φ (edgeU G e₁)) (φ (edgeV G e₁))) := by
      rw [h1, hφ_mid, Monomial.add_exp, Monomial.add_exp, hexp_b, hexp_b0]
    rw [lhomMonomial_exp_at hV φ e₁, lhomMonomial_exp_at hV φ_mid e₁] at hL
    simp only [and_self, ↓reduceIte] at hL
    by_contra hne
    simp [hne] at hL
  have hmid2 : φ_mid (edgeU G e₂) = φ₀ (edgeU G e₂) ∧ φ_mid (edgeV G e₂) = φ₀ (edgeV G e₂) := by
    have ha_z : lhomBlockExp G V a e₂ = 0 := by rw [hpart.1 a ha e₂, ite_eq_right he₂]
    have ha0_z : lhomBlockExp G V a₀ e₂ = 0 := by rw [hpart.1 a₀ ha₀ e₂, ite_eq_right he₂]
    have hexp_a : a.exp (lhomVarIdx G V e₂ (φ₀ (edgeU G e₂)) (φ₀ (edgeV G e₂))) = 0 :=
      Nat.eq_zero_of_le_zero (ha_z ▸ exp_le_blockExp a e₂ _ _)
    have hexp_a0 : a₀.exp (lhomVarIdx G V e₂ (φ₀ (edgeU G e₂)) (φ₀ (edgeV G e₂))) = 0 :=
      Nat.eq_zero_of_le_zero (ha0_z ▸ exp_le_blockExp a₀ e₂ _ _)
    have hL : (lhomMonomial G V φ_mid).exp (lhomVarIdx G V e₂ (φ₀ (edgeU G e₂)) (φ₀ (edgeV G e₂))) =
        (lhomMonomial G V φ₀).exp (lhomVarIdx G V e₂ (φ₀ (edgeU G e₂)) (φ₀ (edgeV G e₂))) := by
      rw [hφ_mid, h0, Monomial.add_exp, Monomial.add_exp, hexp_a, hexp_a0]
    rw [lhomMonomial_exp_at hV φ_mid e₂, lhomMonomial_exp_at hV φ₀ e₂] at hL
    simp only [and_self, ↓reduceIte] at hL
    by_contra hne
    have hne' : ¬ (φ₀ (edgeU G e₂) = φ_mid (edgeU G e₂) ∧
        φ₀ (edgeV G e₂) = φ_mid (edgeV G e₂)) :=
      fun ⟨hU, hV'⟩ => hne ⟨hU.symm, hV'.symm⟩
    simp [hne'] at hL
  have hv1 : φ v = φ_mid v := by
    rcases hinc1 with hvU | hvV
    · have : edgeU G e₁ = v := Fin.ext hvU.symm; rw [← this]; exact hmid1.1
    · have : edgeV G e₁ = v := Fin.ext hvV.symm; rw [← this]; exact hmid1.2
  have hv2 : φ_mid v = φ₀ v := by
    rcases hinc2 with hvU | hvV
    · have : edgeU G e₂ = v := Fin.ext hvU.symm; rw [← this]; exact hmid2.1
    · have : edgeV G e₂ = v := Fin.ext hvV.symm; rw [← this]; exact hmid2.2
  exact hv1.trans hv2

private theorem factorListSupp_ne {N : Nat} :
    ∀ {Ps : List (Finset (Monomial N))}, (∀ P ∈ Ps, P.Nonempty) →
      (factorListSupp Ps).Nonempty
  | [], _ => ⟨0, Finset.mem_singleton_self 0⟩
  | P :: _, h =>
      minkowskiSum_nonempty_iff.mpr
        ⟨h P List.mem_cons_self, factorListSupp_ne fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)⟩

private theorem factorListSupp_erase {N : Nat} :
    ∀ (Ps : List (Finset (Monomial N))) (i : Fin Ps.length),
      factorListSupp Ps = minkowskiSum (Ps[i]) (factorListSupp (Ps.eraseIdx i.val))
  | [], i => Fin.elim0 i
  | _ :: _, ⟨0, _⟩ => rfl
  | P :: Ps, ⟨k + 1, hk⟩ => by
      have hk_lt : k < Ps.length := Nat.lt_of_succ_lt_succ hk
      have ih := factorListSupp_erase Ps ⟨k, hk_lt⟩
      dsimp only [Fin.getElem_fin] at ih ⊢
      dsimp only [factorListSupp, List.eraseIdx_cons_succ, List.getElem_cons_succ]
      rw [ih, ← minkowskiSum_assoc, minkowskiSum_comm P (Ps[k]'hk_lt), minkowskiSum_assoc]

private theorem factorListSupp_two_sum {N : Nat} :
    ∀ (Ps : List (Finset (Monomial N))) (_h : ∀ P ∈ Ps, P.Nonempty)
      (i j : Fin Ps.length) (_hij : i ≠ j)
      (a b : Monomial N) (_ha : a ∈ Ps[i]) (_hb : b ∈ Ps[j]),
      ∃ rest : Monomial N, a + b + rest ∈ factorListSupp Ps
  | [], _, i, _, _, _, _, _, _ => Fin.elim0 i
  | _ :: _, _, ⟨0, _⟩, ⟨0, _⟩, hij, _, _, _, _ => absurd rfl hij
  | _ :: Ps, h, ⟨0, _⟩, ⟨k + 1, hk⟩, _, a, b, ha, hb => by
      have hk_lt : k < Ps.length := Nat.lt_of_succ_lt_succ hk
      dsimp only [factorListSupp]
      rw [factorListSupp_erase Ps ⟨k, hk_lt⟩]
      obtain ⟨r', hr'⟩ := factorListSupp_ne (Ps := Ps.eraseIdx k)
        (fun Q hQ => h Q (List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx hQ)))
      refine ⟨r', ?_⟩
      rw [add_assoc]
      exact mem_minkowskiSum.mpr ⟨a, ha, b + r', mem_minkowskiSum.mpr ⟨b, hb, r', hr', rfl⟩, rfl⟩
  | _ :: Ps, h, ⟨k + 1, hk⟩, ⟨0, _⟩, _, a, b, ha, hb => by
      have hk_lt : k < Ps.length := Nat.lt_of_succ_lt_succ hk
      dsimp only [factorListSupp]
      rw [factorListSupp_erase Ps ⟨k, hk_lt⟩]
      obtain ⟨r', hr'⟩ := factorListSupp_ne (Ps := Ps.eraseIdx k)
        (fun Q hQ => h Q (List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx hQ)))
      refine ⟨r', ?_⟩
      rw [add_comm a b, add_assoc]
      exact mem_minkowskiSum.mpr ⟨b, hb, a + r', mem_minkowskiSum.mpr ⟨a, ha, r', hr', rfl⟩, rfl⟩
  | P :: Ps, h, ⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩, hij, a, b, ha, hb => by
      have hij' : (⟨i', Nat.lt_of_succ_lt_succ hi⟩ : Fin Ps.length) ≠
          ⟨j', Nat.lt_of_succ_lt_succ hj⟩ := fun he =>
        hij (Fin.ext (by have := congrArg Fin.val he; dsimp at this ⊢; omega))
      obtain ⟨r', hr'⟩ := factorListSupp_two_sum Ps
        (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))
        ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩ hij' a b ha hb
      obtain ⟨p₀, hp₀⟩ := h P List.mem_cons_self
      refine ⟨p₀ + r', ?_⟩
      have hcomm : a + b + (p₀ + r') = p₀ + (a + b + r') := by ac_nf
      rw [hcomm]
      exact mem_minkowskiSum.mpr ⟨p₀, hp₀, a + b + r', hr', rfl⟩

private theorem factorEdgeSet_disj {G : PatternGraph} {V : Nat} (hV : 0 < V)
    {Ps : List (Finset (Monomial (lhomNumVars G V)))}
    (hne : ∀ P ∈ Ps, P.Nonempty)
    (hsub : factorListSupp Ps ⊆ (lhomFormalPoly G V).supp)
    {i j : Fin Ps.length} (hij : i ≠ j) {e : Fin G.edges.length}
    (hei : e ∈ factorEdgeSet G V (Ps[i])) :
    e ∉ factorEdgeSet G V (Ps[j]) := by
  intro hej
  obtain ⟨ai, hai, hai_pos⟩ := mem_factorEdgeSet_iff.mp hei
  obtain ⟨aj, haj, haj_pos⟩ := mem_factorEdgeSet_iff.mp hej
  obtain ⟨rest, hmem⟩ := factorListSupp_two_sum Ps hne i j hij ai aj hai haj
  have hm := hsub hmem
  simp only [lhomFormalPoly, Finset.mem_image, Finset.mem_univ, true_and] at hm
  obtain ⟨φ, hφ⟩ := hm
  have hblock := congrArg (fun m => lhomBlockExp G V m e) hφ.symm
  rw [lhomBlockExp_add, lhomBlockExp_add, lhomBlockExp_lhomMonomial hV φ e] at hblock
  omega

/-- Every vertex in `multiPartBoundary H n Ps` has degree `≥ 2` (`⊆ coreVertSet H ⊆ nonIsoVertSet H`). -/
theorem multiPartBoundary_subset_coreVertSet {H : PatternGraph} {n : Nat} (hn : 0 < n)
    {Ps : List (Finset (Monomial (lhomNumVars H n)))}
    (hne : ∀ P ∈ Ps, P.Nonempty)
    (hsub : factorListSupp Ps ⊆ (lhomFormalPoly H n).supp) :
    multiPartBoundary H n Ps ⊆ coreVertSet H := by
  intro v hv
  simp only [multiPartBoundary, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨i, j, hij, ⟨e₁, he₁, hinc1⟩, ⟨e₂, he₂, hinc2⟩⟩ := hv
  have hne_e : e₁ ≠ e₂ := fun heq =>
    factorEdgeSet_disj hn hne hsub hij (heq ▸ he₁) he₂
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
    (two_le_degree_iff H v).mpr ⟨e₁, e₂, hne_e, hinc1, hinc2⟩⟩

/-- **Isolated-Vertex-Safe Multi-Factor Boundary Bound (`nonIso_kway_card_le`, `[BCC25-E2]`):**
for arbitrary `H : PatternGraph` (even with isolated degree-`0` vertices) and `0 < n`, any
nonempty factor list `Ps` with `factorListSupp Ps ⊆ (colSubFormalPoly H n).supp` satisfies
`(factorListSupp Ps).card ≤ n ^ ((nonIsoVertSet H).card - (multiPartBoundary H n Ps).card)`. -/
theorem nonIso_kway_card_le {H : PatternGraph} {n : Nat} (hn : 0 < n)
    {Ps : List (Finset (Monomial (lhomNumVars H n)))}
    (hne : ∀ P ∈ Ps, P.Nonempty)
    (hsub : factorListSupp Ps ⊆ (lhomFormalPoly H n).supp) :
    (factorListSupp Ps).card ≤
      n ^ ((nonIsoVertSet H).card - (multiPartBoundary H n Ps).card) := by
  classical
  obtain ⟨m₀, hm₀⟩ := factorListSupp_ne hne
  have hm₀_supp := hsub hm₀
  simp only [lhomFormalPoly, Finset.mem_image, Finset.mem_univ, true_and] at hm₀_supp
  obtain ⟨φ₀, hφ₀⟩ := hm₀_supp
  let B := multiPartBoundary H n Ps
  have hB_sub_ni : B ⊆ nonIsoVertSet H :=
    Finset.Subset.trans (multiPartBoundary_subset_coreVertSet hn hne hsub)
      (coreVertSet_subset_nonIsoVertSet H)
  let freeSet := nonIsoVertSet H \ B
  have hcov : factorListSupp Ps ⊆
      (bagColorings hn freeSet).toFinset.image
        (fun ψ => lhomMonomial H n (mergeColoring B φ₀ ψ)) := by
    intro m hm
    have hm_supp := hsub hm
    simp only [lhomFormalPoly, Finset.mem_image, Finset.mem_univ, true_and] at hm_supp
    obtain ⟨φ, hφ⟩ := hm_supp
    have hfreeze : ∀ v ∈ B, φ v = φ₀ v := by
      intro v hv
      simp only [B, multiPartBoundary, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨i, j, hij, ⟨e₁, he₁, hinc1⟩, ⟨e₂, he₂, hinc2⟩⟩ := hv
      have he₂_nin : e₂ ∉ factorEdgeSet H n (Ps[i]) :=
        factorEdgeSet_disj hn hne hsub hij.symm he₂
      have hv_pb : v ∈ patternBoundaryVerts H (factorEdgeSet H n (Ps[i])) := by
        simp only [patternBoundaryVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨e₁, he₁, hinc1⟩, ⟨e₂, he₂_nin, hinc2⟩⟩
      have hm₀_er : m₀ ∈ minkowskiSum (Ps[i]) (factorListSupp (Ps.eraseIdx i.val)) :=
        (factorListSupp_erase Ps i) ▸ hm₀
      have hm_er : m ∈ minkowskiSum (Ps[i]) (factorListSupp (Ps.eraseIdx i.val)) :=
        (factorListSupp_erase Ps i) ▸ hm
      obtain ⟨a₀, ha₀, b₀, hb₀, h0i⟩ := mem_minkowskiSum.mp hm₀_er
      obtain ⟨a, ha, b, hb, hi⟩ := mem_minkowskiSum.mp hm_er
      have hQ_ne : (factorListSupp (Ps.eraseIdx i.val)).Nonempty :=
        factorListSupp_ne fun Q hQ => hne Q (List.mem_of_mem_eraseIdx hQ)
      have hsub_i : minkowskiSum (Ps[i]) (factorListSupp (Ps.eraseIdx i.val)) ⊆
          (lhomFormalPoly H n).supp := (factorListSupp_erase Ps i) ▸ hsub
      exact twoFactor_freeze_color hn hQ_ne hsub_i ha₀ ha hb₀ hb
        (hφ₀.trans h0i.symm) (hφ.trans hi.symm) hv_pb
    let ψ := restrictColoring hn freeSet φ
    refine Finset.mem_image.mpr ⟨ψ, List.mem_toFinset.mpr
      (restrictColoring_mem_bagColorings hn freeSet φ), ?_⟩
    rw [← hφ]
    refine (lhomMonomial_eq_iff_eq_on_nonIso hn _ φ).mpr fun v hv_ni => ?_
    dsimp only [mergeColoring, ψ, restrictColoring]
    by_cases hvB : v ∈ B
    · rw [ite_eq_left hvB]; exact (hfreeze v hvB).symm
    · have hvf : v ∈ freeSet := Finset.mem_sdiff.mpr ⟨hv_ni, hvB⟩
      rw [ite_eq_right hvB, ite_eq_left hvf]
  have hcard1 : (factorListSupp Ps).card ≤ (bagColorings hn freeSet).length := by
    calc (factorListSupp Ps).card
        ≤ ((bagColorings hn freeSet).toFinset.image
            (fun ψ => lhomMonomial H n (mergeColoring B φ₀ ψ))).card := Finset.card_le_card hcov
      _ ≤ (bagColorings hn freeSet).toFinset.card := Finset.card_image_le
      _ = (bagColorings hn freeSet).length :=
          List.toFinset_card_of_nodup (bagColorings_nodup_and_mem hn freeSet).1
  rw [bagColorings_length hn, Finset.card_sdiff_of_subset hB_sub_ni] at hcard1
  exact hcard1

private theorem listValidChildren_len {N : Nat} (C : BDMonoCirc N) :
    ∀ (ws : List (BDMonoWire N)) (cs : List (ReducedParseTree N)),
      ReducedParseTree.ListValidChildren C ws cs → cs.length = ws.length
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: ws, _ :: cs, ⟨_, _, _, h⟩ => congrArg Nat.succ (listValidChildren_len C ws cs h)

private theorem listValidChildren_props {N : Nat} (C : BDMonoCirc N) :
    ∀ (ws : List (BDMonoWire N)) (cs : List (ReducedParseTree N)),
      (hch : ReducedParseTree.ListValidChildren C ws cs) →
      cs.length = ws.length ∧
      (∀ w ∈ ws, (circWirePoly C w).supp.Nonempty) ∧
      ReducedParseTree.listMonomSum cs ∈ factorListSupp (ws.map fun w => (circWirePoly C w).supp) ∧
      ∀ (k : Nat) (hk : k < cs.length),
        let hk_w : k < ws.length := (listValidChildren_len C ws cs hch) ▸ hk
        (cs[k]'hk).monom ∈ (circWirePoly C (ws[k]'hk_w)).supp ∧
        (cs[k]'hk).ValidIn C (circWirePoly C (ws[k]'hk_w)).supp (circWireDepth C (ws[k]'hk_w)) ∧
        ∀ m_k ∈ (circWirePoly C (ws[k]'hk_w)).supp,
          m_k + ReducedParseTree.listMonomSum (cs.eraseIdx k) ∈
            factorListSupp (ws.map fun w => (circWirePoly C w).supp) := by
  intro ws cs hch
  induction ws generalizing cs with
  | nil =>
      cases cs with
      | nil =>
          exact ⟨rfl, (fun _ h => nomatch h), Finset.mem_singleton_self 0,
            fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
      | cons _ _ => nomatch hch
  | cons w ws ih =>
      cases cs with
      | nil => nomatch hch
      | cons c cs =>
          obtain ⟨hc_m, _, hc_val, hrest⟩ := hch
          obtain ⟨hr_len, hr_ne, hr_sum, hr_k⟩ := ih cs hrest
          refine ⟨congrArg Nat.succ hr_len, ?_, ?_, ?_⟩
          · intro w' hw'
            rcases List.mem_cons.mp hw' with rfl | htl
            · exact ⟨c.monom, hc_m⟩
            · exact hr_ne w' htl
          · dsimp only [ReducedParseTree.listMonomSum, List.map, factorListSupp]
            exact mem_minkowskiSum.mpr ⟨c.monom, hc_m, _, hr_sum, rfl⟩
          · intro k hk
            cases k with
            | zero =>
                refine ⟨hc_m, hc_val, fun m_0 hm_0 => ?_⟩
                dsimp only [List.eraseIdx, List.map, factorListSupp]
                exact mem_minkowskiSum.mpr ⟨m_0, hm_0, _, hr_sum, rfl⟩
            | succ k' =>
                have hk' : k' < cs.length := Nat.lt_of_succ_lt_succ hk
                obtain ⟨hkm, hkv, hksib⟩ := hr_k k' hk'
                refine ⟨hkm, hkv, fun m_k hm_k => ?_⟩
                dsimp only [List.eraseIdx_cons_succ, ReducedParseTree.listMonomSum,
                  List.map, factorListSupp]
                have hassoc : m_k + (c.monom + ReducedParseTree.listMonomSum (cs.eraseIdx k')) =
                    c.monom + (m_k + ReducedParseTree.listMonomSum (cs.eraseIdx k')) := by
                  ac_nf
                rw [hassoc]
                exact mem_minkowskiSum.mpr ⟨c.monom, hc_m, _, hksib m_k hm_k, rfl⟩

private theorem listMonomSum_split_at {N : Nat} :
    ∀ (cs : List (ReducedParseTree N)) (k : Nat) (hk : k < cs.length),
      ReducedParseTree.listMonomSum cs =
        (cs[k]'hk).monom + ReducedParseTree.listMonomSum (cs.eraseIdx k)
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | c :: cs, 0, _ => rfl
  | c :: cs, k + 1, hk => by
      have hk' : k < cs.length := Nat.lt_of_succ_lt_succ hk
      dsimp only [ReducedParseTree.listMonomSum, List.eraseIdx_cons_succ, List.getElem_cons_succ]
      rw [listMonomSum_split_at cs k hk']
      ac_nf

private theorem extract_maxBag_childIdx (H : PatternGraph) (n : Nat) :
    ∀ (cs : List (ReducedParseTree (lhomNumVars H n))),
      1 ≤ RootedBagTree.listMaxBagSize (listToCoreBagTrees H n cs) →
      ∃ (k : Nat) (hk : k < cs.length),
        (cs[k]'hk).isMul = true ∧
        RootedBagTree.listMaxBagSize (listToCoreBagTrees H n cs) ≤
          (toCoreBagTree H n (cs[k]'hk)).maxBagSize
  | [], h => by simp [listToCoreBagTrees, RootedBagTree.listMaxBagSize] at h
  | .leaf _ :: cs, h => by
      dsimp only [listToCoreBagTrees] at h
      obtain ⟨k, hk, hmul, hle⟩ := extract_maxBag_childIdx H n cs h
      exact ⟨k + 1, Nat.succ_lt_succ hk, hmul, hle⟩
  | .mul idx gcs :: cs, h => by
      dsimp only [listToCoreBagTrees, RootedBagTree.listMaxBagSize] at h ⊢
      by_cases hge : RootedBagTree.listMaxBagSize (listToCoreBagTrees H n cs) ≤
          (toCoreBagTree H n (.mul idx gcs)).maxBagSize
      · exact ⟨0, Nat.zero_lt_succ _, rfl, Nat.max_le.mpr ⟨le_rfl, hge⟩⟩
      · have hgt := Nat.lt_of_not_le hge
        obtain ⟨k, hk, hmul, hle⟩ := extract_maxBag_childIdx H n cs (by omega)
        exact ⟨k + 1, Nat.succ_lt_succ hk, hmul,
          Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_of_lt hgt) hle, hle⟩⟩

private theorem extract_maxBag_mulNode (H : PatternGraph) (n : Nat)
    {C : BDMonoCirc (lhomNumVars H n)} (hwf : C.WellFormed) :
    ∀ (τ : ReducedParseTree (lhomNumVars H n))
      {outerS : Finset (Monomial (lhomNumVars H n))} {maxD : Nat}
      (q_out : Monomial (lhomNumVars H n)),
      τ.isMul = true →
      τ.ValidIn C outerS maxD →
      (∀ m_sub ∈ outerS, q_out + m_sub ∈ (lhomFormalPoly H n).supp) →
      ∃ (idx : Nat) (hlt : idx < C.gates.length) (ws : List (BDMonoWire (lhomNumVars H n)))
        (cs : List (ReducedParseTree (lhomNumVars H n)))
        (q : Monomial (lhomNumVars H n)),
        C.gates[idx]'hlt = .mul ws ∧
        (toCoreBagTree H n τ).maxBagSize ≤ (parseNodeBag H n idx cs).card ∧
        q_out + τ.monom = q + (ReducedParseTree.mul idx cs).monom ∧
        ReducedParseTree.ListValidChildren C ws cs ∧
        ∀ m_in ∈ factorListSupp (ws.map fun w' => (circWirePoly C w').supp),
          q + m_in ∈ (lhomFormalPoly H n).supp
  | .leaf _, _, _, _, hmul, _, _ => nomatch hmul
  | .mul idx cs, _, _, q_out, _, hval, houter => by
      obtain ⟨hlt, ws, hg, hsub_out, _, hch⟩ := hval
      have hgsupp := circMulGate_supp_eq hwf hlt hg
      have hq_here : ∀ m_in ∈ factorListSupp (ws.map fun w' => (circWirePoly C w').supp),
          q_out + m_in ∈ (lhomFormalPoly H n).supp := by
        intro m_in hm_in
        exact houter m_in (hsub_out (hgsupp.symm ▸ hm_in))
      dsimp only [toCoreBagTree, RootedBagTree.maxBagSize]
      by_cases hge : RootedBagTree.listMaxBagSize (listToCoreBagTrees H n cs) ≤
          (parseNodeBag H n idx cs).card
      · refine ⟨idx, hlt, ws, cs, q_out, hg, Nat.max_le.mpr ⟨le_rfl, hge⟩, rfl, hch, hq_here⟩
      · have hgt : (parseNodeBag H n idx cs).card <
            RootedBagTree.listMaxBagSize (listToCoreBagTrees H n cs) := Nat.lt_of_not_le hge
        have hpos_list : 1 ≤ RootedBagTree.listMaxBagSize (listToCoreBagTrees H n cs) := by omega
        obtain ⟨k, hk, hmul_k, hbag_k⟩ :=
          extract_maxBag_childIdx H n cs hpos_list
        obtain ⟨hlen_cw, _, _, hk_props⟩ := listValidChildren_props C ws cs hch
        have hk_w : k < ws.length := hlen_cw ▸ hk
        obtain ⟨_, hval_k, hsib_k⟩ := hk_props k hk
        let q_child := q_out + ReducedParseTree.listMonomSum (cs.eraseIdx k)
        have houter_child : ∀ m_sub ∈ (circWirePoly C (ws[k]'hk_w)).supp,
            q_child + m_sub ∈ (lhomFormalPoly H n).supp := by
          intro m_sub hm_sub
          have hmem_f := hsib_k m_sub hm_sub
          have hcomm : q_child + m_sub =
              q_out + (m_sub + ReducedParseTree.listMonomSum (cs.eraseIdx k)) := by
            dsimp only [q_child]; ac_nf
          rw [hcomm]
          exact hq_here _ hmem_f
        obtain ⟨idx', hlt', ws', cs', q', hg', hbag', hmon', hch', hq'⟩ :=
          extract_maxBag_mulNode H n hwf (cs[k]'hk) q_child hmul_k hval_k houter_child
        have hle_b : RootedBagTree.listMaxBagSize (listToCoreBagTrees H n cs) ≤
            (parseNodeBag H n idx' cs').card := Nat.le_trans hbag_k hbag'
        refine ⟨idx', hlt', ws', cs', q', hg', ?_, ?_, hch', hq'⟩
        · exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_of_lt hgt) hle_b, hle_b⟩
        · dsimp only [ReducedParseTree.monom]
          rw [listMonomSum_split_at cs k hk]
          have hcomm : q_out + ((cs[k]'hk).monom +
                ReducedParseTree.listMonomSum (cs.eraseIdx k)) =
              q_child + (cs[k]'hk).monom := by
            dsimp only [q_child]; ac_nf
          rw [hcomm]
          exact hmon'
termination_by τ => sizeOf τ
decreasing_by
  have hmem_sz := List.sizeOf_lt_of_mem (List.getElem_mem hk)
  simp [ReducedParseTree.mul.sizeOf_spec]
  omega

/-- Maximal outer context monomial set `Q_max(idx)` for `.mul` gate `idx` inside
`(colSubFormalPoly H n).supp` (independent of parse tree `τ` and target monomial `m`). -/
noncomputable def gateMaxOuterSupp (H : PatternGraph) (n : Nat)
    (C : BDMonoCirc (lhomNumVars H n)) (idx : Nat) :
    Finset (Monomial (lhomNumVars H n)) := by
  classical
  exact if hidx : idx < C.gates.length then
    match C.gates[idx]'hidx with
    | .add _ => ∅
    | .mul ws =>
        let Ps := ws.map fun w' => (circWirePoly C w').supp
        if hne : (factorListSupp Ps).Nonempty then
          let m₀ := Classical.choose hne
          ((lhomFormalPoly H n).supp.image fun t =>
            (⟨fun i => t.exp i - m₀.exp i⟩ : Monomial (lhomNumVars H n))).filter fun q =>
              ∀ m_in ∈ factorListSupp Ps, q + m_in ∈ (lhomFormalPoly H n).supp
        else ∅
  else ∅

/-- Full monomial set covered by `.mul` gate `idx`: `factorListSupp (Q_max(idx) :: Ps)`. -/
noncomputable def gateCoveredMonomials (H : PatternGraph) (n : Nat)
    (C : BDMonoCirc (lhomNumVars H n)) (idx : Nat) :
    Finset (Monomial (lhomNumVars H n)) := by
  classical
  exact if hidx : idx < C.gates.length then
    match C.gates[idx]'hidx with
    | .add _ => ∅
    | .mul ws =>
        let Ps := ws.map fun w' => (circWirePoly C w').supp
        factorListSupp (gateMaxOuterSupp H n C idx :: Ps)
  else ∅

private theorem parseNodeBag_subset_multiPartBoundary (H : PatternGraph) {n : Nat} (_hn : 0 < n)
    {C : BDMonoCirc (lhomNumVars H n)} {ws : List (BDMonoWire (lhomNumVars H n))}
    {cs : List (ReducedParseTree (lhomNumVars H n))} {idx : Nat}
    {Q : Finset (Monomial (lhomNumVars H n))}
    {q : Monomial (lhomNumVars H n)} (hq : q ∈ Q)
    (hch : ReducedParseTree.ListValidChildren C ws cs)
    (hsum1 : ∀ e : Fin H.edges.length,
      lhomBlockExp H n (q + (ReducedParseTree.mul idx cs).monom) e = 1) :
    let Ps := ws.map fun w' => (circWirePoly C w').supp
    parseNodeBag H n idx cs ⊆ multiPartBoundary H n (Q :: Ps) := by
  intro Ps v hv
  obtain ⟨hlen_cw, _, _, hk_props⟩ := listValidChildren_props C ws cs hch
  rw [mem_parseNodeBag_iff] at hv
  simp only [multiPartBoundary, Finset.mem_filter, Finset.mem_univ, true_and]
  let L := Q :: Ps
  have hPs_len : Ps.length = ws.length := List.length_map _
  have hL_eq : (Q :: Ps).length = ws.length + 1 := by rw [List.length_cons, hPs_len]
  rcases hv with hself | ⟨ch, hch_mem, hch_b⟩
  · obtain ⟨_, hpb⟩ := Finset.mem_inter.mp hself
    simp only [patternBoundaryVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hpb
    obtain ⟨⟨e₁, he₁_in, hinc1⟩, ⟨e₂, he₂_out, hinc2⟩⟩ := hpb
    simp only [parseActiveEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he₁_in he₂_out
    have hex_k : ∃ (k : Nat) (hk : k < cs.length),
        0 < lhomBlockExp H n (cs[k]'hk).monom e₁ := by
      dsimp only [ReducedParseTree.monom] at he₁_in
      rw [lhomBlockExp_listMonomSum] at he₁_in
      by_contra hall
      simp only [not_exists] at hall
      have h0 : (cs.map fun c => lhomBlockExp H n c.monom e₁).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨c, hc_m, rfl⟩ := List.mem_map.mp hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc_m
        have := hall k hk; omega
      omega
    obtain ⟨k, hk, he₁_k⟩ := hex_k
    have hk_w : k < ws.length := hlen_cw ▸ hk
    have hck_mem : (cs[k]'hk).monom ∈ Ps[k]'(by omega) := by
      simpa [Ps, List.getElem_map] using (hk_props k hk).1
    have hk1_lt : k + 1 < (Q :: Ps).length := by omega
    have h0_lt : 0 < (Q :: Ps).length := by omega
    have he₁_fk : e₁ ∈ factorEdgeSet H n (L[k + 1]'hk1_lt) :=
      mem_factorEdgeSet_iff.mpr ⟨(cs[k]'hk).monom, hck_mem, he₁_k⟩
    have hq_pos : 0 < lhomBlockExp H n q e₂ := by
      have hs := hsum1 e₂
      rw [lhomBlockExp_add] at hs
      omega
    have he₂_f0 : e₂ ∈ factorEdgeSet H n (L[0]'h0_lt) :=
      mem_factorEdgeSet_iff.mpr ⟨q, hq, hq_pos⟩
    exact ⟨⟨k + 1, hk1_lt⟩, ⟨0, h0_lt⟩,
      fun h => Nat.succ_ne_zero k (congrArg Fin.val h),
      ⟨e₁, he₁_fk, hinc1⟩, ⟨e₂, he₂_f0, hinc2⟩⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hch_mem
    have hk_w : k < ws.length := hlen_cw ▸ hk
    have hk1_lt : k + 1 < (Q :: Ps).length := by omega
    have h0_lt : 0 < (Q :: Ps).length := by omega
    obtain ⟨_, hpb⟩ := Finset.mem_inter.mp hch_b
    simp only [patternBoundaryVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hpb
    obtain ⟨⟨e₁, he₁_in, hinc1⟩, ⟨e₂, he₂_out, hinc2⟩⟩ := hpb
    simp only [parseActiveEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he₁_in he₂_out
    have hck_mem : (cs[k]'hk).monom ∈ Ps[k]'(by omega) := by
      simpa [Ps, List.getElem_map] using (hk_props k hk).1
    have he₁_fk : e₁ ∈ factorEdgeSet H n (L[k + 1]'hk1_lt) :=
      mem_factorEdgeSet_iff.mpr ⟨(cs[k]'hk).monom, hck_mem, he₁_in⟩
    have hs2 := hsum1 e₂
    rw [lhomBlockExp_add] at hs2
    by_cases hq2 : 0 < lhomBlockExp H n q e₂
    · have he₂_f0 : e₂ ∈ factorEdgeSet H n (L[0]'h0_lt) :=
        mem_factorEdgeSet_iff.mpr ⟨q, hq, hq2⟩
      exact ⟨⟨k + 1, hk1_lt⟩, ⟨0, h0_lt⟩,
        fun h => Nat.succ_ne_zero k (congrArg Fin.val h),
        ⟨e₁, he₁_fk, hinc1⟩, ⟨e₂, he₂_f0, hinc2⟩⟩
    · have hm2_pos : 0 < lhomBlockExp H n (ReducedParseTree.mul idx cs).monom e₂ := by omega
      have hex_j : ∃ (j : Nat) (hj : j < cs.length),
          0 < lhomBlockExp H n (cs[j]'hj).monom e₂ := by
        dsimp only [ReducedParseTree.monom] at hm2_pos
        rw [lhomBlockExp_listMonomSum] at hm2_pos
        by_contra hall
        simp only [not_exists] at hall
        have h0 : (cs.map fun c => lhomBlockExp H n c.monom e₂).sum = 0 := by
          refine List.sum_eq_zero fun x hx => ?_
          obtain ⟨c, hc_m, rfl⟩ := List.mem_map.mp hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc_m
          have := hall j hj; omega
        omega
      obtain ⟨j, hj, he₂_j⟩ := hex_j
      have hkj : k ≠ j := fun h => by subst h; exact he₂_out he₂_j
      have hj_w : j < ws.length := hlen_cw ▸ hj
      have hj1_lt : j + 1 < (Q :: Ps).length := by omega
      have hcj_mem : (cs[j]'hj).monom ∈ Ps[j]'(by omega) := by
        simpa [Ps, List.getElem_map] using (hk_props j hj).1
      have he₂_fj : e₂ ∈ factorEdgeSet H n (L[j + 1]'hj1_lt) :=
        mem_factorEdgeSet_iff.mpr ⟨(cs[j]'hj).monom, hcj_mem, he₂_j⟩
      exact ⟨⟨k + 1, hk1_lt⟩, ⟨j + 1, hj1_lt⟩,
        fun h => hkj (Nat.succ.inj (congrArg Fin.val h)),
        ⟨e₁, he₁_fk, hinc1⟩, ⟨e₂, he₂_fj, hinc2⟩⟩

mutual
  private theorem bagTree_maxBagSize_le_cone_card {α : Type} [DecidableEq α] :
      ∀ T : RootedBagTree α, T.maxBagSize ≤ T.cone.card
    | .node _ cs =>
        Nat.max_le.mpr ⟨Finset.card_le_card Finset.subset_union_left,
          Nat.le_trans (list_maxBagSize_le_cone_card cs)
            (Finset.card_le_card Finset.subset_union_right)⟩

  private theorem list_maxBagSize_le_cone_card {α : Type} [DecidableEq α] :
      ∀ cs : List (RootedBagTree α),
        RootedBagTree.listMaxBagSize cs ≤ (RootedBagTree.listCone cs).card
    | [] => Nat.zero_le _
    | c :: cs =>
        Nat.max_le.mpr
          ⟨Nat.le_trans (bagTree_maxBagSize_le_cone_card c)
            (Finset.card_le_card Finset.subset_union_left),
           Nat.le_trans (list_maxBagSize_le_cone_card cs)
            (Finset.card_le_card Finset.subset_union_right)⟩
end

mutual
  private theorem bagTree_maxBagSize_pos_of_mem_cone {α : Type} [DecidableEq α] {v : α} :
      ∀ {T : RootedBagTree α}, v ∈ T.cone → 1 ≤ T.maxBagSize
    | .node b cs, hv => by
        rcases Finset.mem_union.mp hv with hb | hcs
        · exact Nat.le_trans (Finset.card_pos.mpr ⟨v, hb⟩) (Nat.le_max_left _ _)
        · exact Nat.le_trans (list_maxBagSize_pos_of_mem_cone hcs) (Nat.le_max_right _ _)

  private theorem list_maxBagSize_pos_of_mem_cone {α : Type} [DecidableEq α] {v : α} :
      ∀ {cs : List (RootedBagTree α)}, v ∈ RootedBagTree.listCone cs →
        1 ≤ RootedBagTree.listMaxBagSize cs
    | [], hv => by simp [RootedBagTree.listCone] at hv
    | _ :: _, hv => by
        rcases Finset.mem_union.mp hv with h1 | h2
        · exact Nat.le_trans (bagTree_maxBagSize_pos_of_mem_cone h1) (Nat.le_max_left _ _)
        · exact Nat.le_trans (list_maxBagSize_pos_of_mem_cone h2) (Nat.le_max_right _ _)
end

private theorem core_pigeonhole_mulGateCount_lb (H : PatternGraph) {n w : Nat} (hn : 0 < n)
    (hcore_ne : (coreVertSet H).Nonempty)
    {C : BDMonoCirc (lhomNumVars H n)} (hwf : C.WellFormed)
    (heval : ∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x)
    (hbag_lb : ∀ T : RootedBagTree (Fin H.numV),
      IsValidCoreTreeDecomp H T → T.height ≤ C.prodDepth →
      (C.IsSkewProd → T.IsPath) → w ≤ T.maxBagSize) :
    n ^ w ≤ C.mulGateCount := by
  classical
  have hsupp_eq : C.formalPoly.supp = (colSubFormalPoly H n).supp :=
    (C.supp_eq_of_eval_nat (colSubFormalPoly_valid H n)
      (fun x => (heval x).trans (colSubFormalPoly_eval hn x).symm)).2
  have hw_le_ni : w ≤ (nonIsoVertSet H).card := by
    obtain ⟨φ₀⟩ : Nonempty (Fin H.numV → Fin n) := ⟨fun _ => ⟨0, hn⟩⟩
    have hm₀_col : lhomMonomial H n φ₀ ∈ (colSubFormalPoly H n).supp :=
      Finset.mem_image_of_mem _ (Finset.mem_univ φ₀)
    obtain ⟨τ₀, _, _, _, hcore₀, hh₀, hp₀⟩ :=
      bcc25_claim22_parseTree_extraction H hn hcore_ne hwf (hsupp_eq.symm ▸ hm₀_col) hm₀_col
    have hw_bag := hbag_lb (toCoreBagTree H n τ₀) hcore₀ hh₀ hp₀
    calc w ≤ (toCoreBagTree H n τ₀).maxBagSize := hw_bag
      _ ≤ (toCoreBagTree H n τ₀).cone.card := bagTree_maxBagSize_le_cone_card _
      _ = (coreVertSet H).card := by rw [hcore₀.1]
      _ ≤ (nonIsoVertSet H).card := Finset.card_le_card (coreVertSet_subset_nonIsoVertSet H)
  let goodGates : Finset (Fin C.gates.length) :=
    Finset.univ.filter fun g =>
      (C.gates[g.val]'g.isLt).isMul = true ∧
      (gateCoveredMonomials H n C g.val).card ≤ n ^ ((nonIsoVertSet H).card - w)
  have hcover : (colSubFormalPoly H n).supp ⊆
      goodGates.biUnion (fun g => gateCoveredMonomials H n C g.val) := by
    intro m hm_col
    obtain ⟨τ, hτ_mul, hτ_m, hτ_val, hcore_τ, hh_τ, hp_τ⟩ :=
      bcc25_claim22_parseTree_extraction H hn hcore_ne hwf (hsupp_eq.symm ▸ hm_col) hm_col
    have hw_τ : w ≤ (toCoreBagTree H n τ).maxBagSize :=
      hbag_lb (toCoreBagTree H n τ) hcore_τ hh_τ hp_τ
    have houter0 : ∀ m_sub ∈ C.formalPoly.supp,
        0 + m_sub ∈ (lhomFormalPoly H n).supp := by
      intro m_sub hm_sub
      rw [zero_add]
      rwa [hsupp_eq] at hm_sub
    obtain ⟨idx, hlt, ws, cs, q, hg, hbag_card, hmon_eq, hch, hq_all⟩ :=
      extract_maxBag_mulNode H n hwf τ 0 hτ_mul hτ_val houter0
    rw [zero_add, hτ_m] at hmon_eq
    let Ps := ws.map fun w' => (circWirePoly C w').supp
    obtain ⟨_, hw_ne, hcs_in_Ps, _⟩ := listValidChildren_props C ws cs hch
    have hPs_ne : ∀ P ∈ Ps, P.Nonempty := by
      intro P hP
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hP
      exact hw_ne w' hw'
    have hfl_ne : (factorListSupp Ps).Nonempty := factorListSupp_ne hPs_ne
    let m₀ := Classical.choose hfl_ne
    have hm₀ : m₀ ∈ factorListSupp Ps := Classical.choose_spec hfl_ne
    have hQ_eq : gateMaxOuterSupp H n C idx =
        ((lhomFormalPoly H n).supp.image fun t =>
          (⟨fun i => t.exp i - m₀.exp i⟩ : Monomial (lhomNumVars H n))).filter fun q' =>
            ∀ m_in ∈ factorListSupp Ps, q' + m_in ∈ (lhomFormalPoly H n).supp := by
      unfold gateMaxOuterSupp
      rw [dite_eq_left hlt]
      simp [hg, Ps, hfl_ne, m₀]
    have hq_in_Q : q ∈ gateMaxOuterSupp H n C idx := by
      rw [hQ_eq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q + m₀, hq_all m₀ hm₀, ?_⟩, hq_all⟩
      ext i; dsimp only [Monomial.add_exp]; exact Nat.add_sub_cancel _ _
    have hcov_eq : gateCoveredMonomials H n C idx =
        factorListSupp (gateMaxOuterSupp H n C idx :: Ps) := by
      unfold gateCoveredMonomials
      rw [dite_eq_left hlt]
      simp [hg, Ps]
    have hm_in_cov : m ∈ gateCoveredMonomials H n C idx := by
      rw [hcov_eq, hmon_eq]
      exact mem_minkowskiSum.mpr ⟨q, hq_in_Q, _, hcs_in_Ps, rfl⟩
    have hcov_sub : factorListSupp (gateMaxOuterSupp H n C idx :: Ps) ⊆
        (lhomFormalPoly H n).supp := by
      intro x hx
      obtain ⟨q', hq', m_in, hm_in, rfl⟩ := mem_minkowskiSum.mp hx
      rw [hQ_eq] at hq'
      exact (Finset.mem_filter.mp hq').2 m_in hm_in
    have hL_ne : ∀ P ∈ (gateMaxOuterSupp H n C idx :: Ps), P.Nonempty := by
      intro P hP
      rcases List.mem_cons.mp hP with rfl | htl
      · exact ⟨q, hq_in_Q⟩
      · exact hPs_ne P htl
    have hsum1 : ∀ e : Fin H.edges.length,
        lhomBlockExp H n (q + (ReducedParseTree.mul idx cs).monom) e = 1 := by
      intro e
      rw [← hmon_eq]
      simp only [colSubFormalPoly, Finset.mem_image, Finset.mem_univ, true_and] at hm_col
      obtain ⟨φ, rfl⟩ := hm_col
      exact lhomBlockExp_lhomMonomial hn φ e
    have hbag_sub_mp : parseNodeBag H n idx cs ⊆
        multiPartBoundary H n (gateMaxOuterSupp H n C idx :: Ps) :=
      parseNodeBag_subset_multiPartBoundary H hn hq_in_Q hch hsum1
    have hw_le_mp : w ≤ (multiPartBoundary H n (gateMaxOuterSupp H n C idx :: Ps)).card :=
      Nat.le_trans hw_τ (Nat.le_trans hbag_card (Finset.card_le_card hbag_sub_mp))
    have hcard_cov : (gateCoveredMonomials H n C idx).card ≤
        n ^ ((nonIsoVertSet H).card - w) := by
      rw [hcov_eq]
      refine Nat.le_trans (nonIso_kway_card_le hn hL_ne hcov_sub) ?_
      exact Nat.pow_le_pow_right hn (Nat.sub_le_sub_left hw_le_mp _)
    refine Finset.mem_biUnion.mpr ⟨⟨idx, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      hm_in_cov⟩
    exact ⟨by simp [hg, BDMonoGate.isMul], hcard_cov⟩
  have hgood_le_mul : goodGates.card ≤ C.mulGateCount := by
    unfold BDMonoCirc.mulGateCount
    have hmul_idx : ∀ (gs : List (BDMonoGate (lhomNumVars H n))),
        ((Finset.univ : Finset (Fin gs.length)).filter fun g => (gs[g.val]'g.isLt).isMul = true).card =
          (gs.filter BDMonoGate.isMul).length := by
      intro gs
      induction gs with
      | nil => simp
      | cons g tl ih =>
          rw [List.filter_cons]
          let gs' := g :: tl
          have hcard_split :
              ((Finset.univ : Finset (Fin gs'.length)).filter fun i =>
                (gs'[i.val]'i.isLt).isMul = true).card =
              (if g.isMul = true then 1 else 0) +
                ((Finset.univ : Finset (Fin tl.length)).filter fun j =>
                  (tl[j.val]'j.isLt).isMul = true).card := by
            rw [Finset.card_filter, Finset.card_filter]
            change (∑ i : Fin (tl.length + 1), if (gs'[i.val]'i.isLt).isMul = true then 1 else 0) = _
            rw [Fin.sum_univ_succ]
            rfl
          rw [hcard_split, ih]
          by_cases hg : g.isMul = true
          · rw [ite_eq_left hg, ite_eq_left hg, List.length_cons, Nat.add_comm]
          · rw [ite_eq_right hg, ite_eq_right hg, Nat.zero_add]
    rw [← hmul_idx C.gates]
    exact Finset.card_le_card fun g hg =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ g, (Finset.mem_filter.mp hg).2.1⟩
  have htot_le : n ^ (nonIsoVertSet H).card ≤
      C.mulGateCount * n ^ ((nonIsoVertSet H).card - w) := by
    rw [← colSubFormalPoly_supp_card H hn]
    calc (colSubFormalPoly H n).supp.card
        ≤ (goodGates.biUnion (fun g => gateCoveredMonomials H n C g.val)).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ g ∈ goodGates, (gateCoveredMonomials H n C g.val).card := Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ goodGates, n ^ ((nonIsoVertSet H).card - w) :=
          Finset.sum_le_sum fun g hg => (Finset.mem_filter.mp hg).2.2
      _ = goodGates.card * n ^ ((nonIsoVertSet H).card - w) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ C.mulGateCount * n ^ ((nonIsoVertSet H).card - w) :=
          Nat.mul_le_mul_right _ hgood_le_mul
  have hpow_split : n ^ (nonIsoVertSet H).card =
      n ^ w * n ^ ((nonIsoVertSet H).card - w) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hw_le_ni]
  rw [hpow_split] at htot_le
  exact Nat.le_of_mul_le_mul_right htot_le (Nat.pow_pos hn)

end QMaxLowerBounds

/-- **BCC '25 Theorem 23 Product-Depth-`Δ` Monotone Circuit Lower Bound
(`bcc25_theorem23_lower_bound`):**
for every `H : PatternGraph` with `(coreVertSet H).Nonempty`, `1 ≤ Δ`, `0 < n`, and every
well-formed `C : BDMonoCirc (lhomNumVars H n)` of `C.prodDepth ≤ Δ` computing `ColSub_{H, n}`,
`n ^ (ptwDelta H Δ + 1) ≤ C.mulGateCount` (and hence `≤ C.gateCount ≤ C.totalSize`). -/
theorem bcc25_theorem23_lower_bound (H : PatternGraph) {Δ n : Nat}
    (hΔ : 1 ≤ Δ) (hn : 0 < n) (hcore_ne : (coreVertSet H).Nonempty)
    {C : BDMonoCirc (lhomNumVars H n)} (hwf : C.WellFormed) (hpd : C.prodDepth ≤ Δ)
    (heval : ∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x) :
    n ^ (ptwDelta H Δ + 1) ≤ C.mulGateCount ∧
    n ^ (ptwDelta H Δ + 1) ≤ C.gateCount ∧
    n ^ (ptwDelta H Δ + 1) ≤ C.totalSize := by
  have hmul : n ^ (ptwDelta H Δ + 1) ≤ C.mulGateCount := by
    refine core_pigeonhole_mulGateCount_lb H hn hcore_ne hwf heval fun T hcore hh _ => ?_
    have hptw : ptwDelta H Δ ≤ T.width :=
      (ptwDelta_le_of_coreTreeDecomp hΔ hcore (Nat.le_trans hh hpd)).1
    obtain ⟨v₀, hv₀⟩ := hcore_ne
    have hpos_bag : 1 ≤ T.maxBagSize := bagTree_maxBagSize_pos_of_mem_cone (hcore.1.symm ▸ hv₀)
    unfold RootedBagTree.width at hptw
    omega
  obtain ⟨h1, h2⟩ := C.mulGateCount_le_gateCount_le_totalSize
  exact ⟨hmul, Nat.le_trans hmul h1, Nat.le_trans hmul (Nat.le_trans h1 h2)⟩

/-- **BCC '25 Theorem 24 Skew-Circuit & Monotone ABP Lower Bounds
(`bcc25_theorem24_lower_bound`):**
for every `H : PatternGraph` with `(coreVertSet H).Nonempty`, `1 ≤ Δ`, and `0 < n`:
1. Every well-formed `IsSkewProd` `C : BDMonoCirc (lhomNumVars H n)` of `C.prodDepth ≤ Δ`
   computing `ColSub_{H, n}` satisfies `n ^ (ppwDelta H Δ + 1) ≤ C.mulGateCount ≤ C.totalSize`;
2. Every `A : LinearMonoABP (lhomNumVars H n)` of `A.len ≤ Δ` computing `ColSub_{H, n}` satisfies
   `n ^ (ppwDelta H Δ + 1) ≤ A.numEdges ≤ A.size`;
3. Every topological `A : MonoABP (lhomNumVars H n)` of `monoABPMaxWalkLen A ≤ Δ` computing
   `ColSub_{H, n}` satisfies `n ^ (ppwDelta H Δ + 1) ≤ A.edges.length ≤ A.size`. -/
theorem bcc25_theorem24_lower_bound (H : PatternGraph) {Δ n : Nat}
    (hΔ : 1 ≤ Δ) (hn : 0 < n) (hcore_ne : (coreVertSet H).Nonempty) :
    (∀ C : BDMonoCirc (lhomNumVars H n),
      C.WellFormed → C.IsSkewProd → C.prodDepth ≤ Δ →
      (∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x) →
      n ^ (ppwDelta H Δ + 1) ≤ C.mulGateCount ∧ n ^ (ppwDelta H Δ + 1) ≤ C.totalSize) ∧
    (∀ A : LinearMonoABP (lhomNumVars H n),
      A.len ≤ Δ →
      (∀ x : Fin (lhomNumVars H n) → Nat, A.eval x = colSubEval H n x) →
      n ^ (ppwDelta H Δ + 1) ≤ A.numEdges ∧ n ^ (ppwDelta H Δ + 1) ≤ A.size) ∧
    (∀ A : MonoABP (lhomNumVars H n),
      monoABPMaxWalkLen A ≤ Δ →
      (∀ x : Fin (lhomNumVars H n) → Nat, A.eval x = colSubEval H n x) →
      n ^ (ppwDelta H Δ + 1) ≤ A.edges.length ∧ n ^ (ppwDelta H Δ + 1) ≤ A.size) := by
  have hskew_lb : ∀ C : BDMonoCirc (lhomNumVars H n),
      C.WellFormed → C.IsSkewProd → C.prodDepth ≤ Δ →
      (∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x) →
      n ^ (ppwDelta H Δ + 1) ≤ C.mulGateCount ∧ n ^ (ppwDelta H Δ + 1) ≤ C.totalSize := by
    intro C hwf hsk hpd heval
    have hmul : n ^ (ppwDelta H Δ + 1) ≤ C.mulGateCount := by
      refine core_pigeonhole_mulGateCount_lb H hn hcore_ne hwf heval fun T hcore hh hp => ?_
      have hppw : ppwDelta H Δ ≤ T.width :=
        (ptwDelta_le_of_coreTreeDecomp hΔ hcore (Nat.le_trans hh hpd)).2 (hp hsk)
      obtain ⟨v₀, hv₀⟩ := hcore_ne
      have hpos_bag : 1 ≤ T.maxBagSize := bagTree_maxBagSize_pos_of_mem_cone (hcore.1.symm ▸ hv₀)
      unfold RootedBagTree.width at hppw
      omega
    obtain ⟨h1, h2⟩ := C.mulGateCount_le_gateCount_le_totalSize
    exact ⟨hmul, Nat.le_trans hmul (Nat.le_trans h1 h2)⟩
  refine ⟨hskew_lb, ?_, ?_⟩
  · intro A hlen heval
    obtain ⟨hwf, hsk, hpd, hmul_eq, hev_c⟩ := A.toSkewCirc_spec (S := Nat)
    have hlb := (hskew_lb A.toSkewCirc hwf hsk (Nat.le_trans hpd hlen)
      (fun x => (hev_c x).trans (heval x))).1
    rw [hmul_eq] at hlb
    exact ⟨hlb, Nat.le_trans hlb (by unfold LinearMonoABP.size; omega)⟩
  · intro A hwalk heval
    obtain ⟨hwf, hsk, hpd, hmul_le, hev_c⟩ := monoABPToSkewCirc_spec (S := Nat) A
    have hlb := (hskew_lb (monoABPToSkewCirc A) hwf hsk (Nat.le_trans hpd hwalk)
      (fun x => (hev_c x).trans (heval x))).1
    have hle_e := Nat.le_trans hlb hmul_le
    exact ⟨hle_e, Nat.le_trans hle_e (by unfold MonoABP.size; omega)⟩

/-- Whenever `1 ≤ ppwDelta H Δ`, `coreVertSet H` is automatically nonempty. -/
theorem coreVertSet_nonempty_of_one_le_ppwDelta {H : PatternGraph} {Δ : Nat}
    (h1 : 1 ≤ ppwDelta H Δ) : (coreVertSet H).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hnum0 : (pruneDegLeOne H).numV = 0 := by
    rw [pruneDegLeOne_numV_eq_coreVertSet_card, hemp, Finset.card_empty]
  by_cases hΔ : 1 ≤ Δ
  · have hle : ppwDelta H Δ ≤ (pruneDegLeOne H).numV - 1 :=
      (pwDelta_le_iff hΔ).mpr (hasPathDecompAtLength_numV_sub_one (pruneDegLeOne H) hΔ)
    rw [hnum0] at hle
    omega
  · unfold ppwDelta pwDelta at h1
    rw [dite_eq_right hΔ] at h1
    omega

/-- Whenever `1 ≤ ptwDelta H Δ`, `coreVertSet H` is automatically nonempty. -/
theorem coreVertSet_nonempty_of_one_le_ptwDelta {H : PatternGraph} {Δ : Nat}
    (h1 : 1 ≤ ptwDelta H Δ) : (coreVertSet H).Nonempty :=
  coreVertSet_nonempty_of_one_le_ppwDelta
    (Nat.le_trans h1 (twDelta_le_pwDelta (pruneDegLeOne H) Δ))

/-- **BCC '25 Theorem 1 Complete Two-Sided Product-Depth-`Δ` Monotone Circuit Characterization
(`bcc25_theorem1_exact_characterization`):**
for every `H : PatternGraph` with `1 ≤ ptwDelta H Δ`, `1 ≤ Δ`, and `0 < n`:
1. **Upper Bound (`ColSub_{H, n}` & `Hom_{H, n}`):** there exist well-formed `BDMonoCirc`s of
   `prodDepth ≤ Δ` computing `ColSub_{H, n}` and `Hom_{H, n}` with
   `totalSize ≤ (4 * (1 + (Δ - 1) * H.numV) + 4 * H.edges.length + 3) * n ^ (ptwDelta H Δ + 1)`;
2. **Matching Lower Bound (`ColSub_{H, n}`):** every well-formed `BDMonoCirc` of `prodDepth ≤ Δ`
   computing `ColSub_{H, n}` satisfies `n ^ (ptwDelta H Δ + 1) ≤ C.mulGateCount ≤ C.totalSize`. -/
theorem bcc25_theorem1_exact_characterization (H : PatternGraph) {Δ n : Nat}
    (hΔ : 1 ≤ Δ) (hn : 0 < n) (hptw : 1 ≤ ptwDelta H Δ) :
    (∃ C : BDMonoCirc (lhomNumVars H n),
      C.WellFormed ∧ C.prodDepth ≤ Δ ∧
      C.totalSize ≤
        (4 * (1 + (Δ - 1) * H.numV) + 4 * H.edges.length + 3) * n ^ (ptwDelta H Δ + 1) ∧
      ∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x) ∧
    (∃ C_hom : BDMonoCirc (homNumVars n),
      C_hom.WellFormed ∧ C_hom.prodDepth ≤ Δ ∧
      C_hom.totalSize ≤
        (4 * (1 + (Δ - 1) * H.numV) + 4 * H.edges.length + 3) * n ^ (ptwDelta H Δ + 1) ∧
      ∀ y : Fin (homNumVars n) → Nat, C_hom.eval y = homEval H n y) ∧
    (∀ C : BDMonoCirc (lhomNumVars H n),
      C.WellFormed → C.prodDepth ≤ Δ →
      (∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x) →
      n ^ (ptwDelta H Δ + 1) ≤ C.mulGateCount ∧ n ^ (ptwDelta H Δ + 1) ≤ C.totalSize) := by
  obtain ⟨⟨C, hwf, hpd, _, htot, hev⟩, ⟨Ch, hwfh, hpdh, _, htoth, hevh⟩⟩ :=
    bcc25_theorem1_upper_bound (S := Nat) H hΔ hn
  have hne := coreVertSet_nonempty_of_one_le_ptwDelta hptw
  refine ⟨⟨C, hwf, hpd, htot hptw, hev⟩, ⟨Ch, hwfh, hpdh, htoth hptw, hevh⟩, ?_⟩
  intro C' hwf' hpd' hev'
  obtain ⟨hm, _, ht⟩ := bcc25_theorem23_lower_bound H hΔ hn hne hwf' hpd' hev'
  exact ⟨hm, ht⟩

/-- **BCC '25 Theorem 2 Complete Two-Sided Length-`Δ` Monotone ABP Characterization
(`bcc25_theorem2_exact_characterization`):**
for every `H : PatternGraph` with `1 ≤ ppwDelta H Δ`, `1 ≤ Δ`, `H.edges.length ≤ Δ`, and `0 < n`:
1. **Upper Bound (`ColSub_{H, n}` & `Hom_{H, n}`):** there exist exact-length-`Δ` `LinearMonoABP`s
   computing `ColSub_{H, n}` and `Hom_{H, n}` with `numEdges ≤ Δ * n ^ (ppwDelta H Δ + 1)` and
   `size ≤ (2 * Δ + 1) * n ^ (ppwDelta H Δ + 1)`;
2. **Matching Lower Bound (`LinearMonoABP` & `MonoABP`):** every `LinearMonoABP` of `len ≤ Δ` and
   every `MonoABP` of `monoABPMaxWalkLen ≤ Δ` computing `ColSub_{H, n}` has size at least
   `n ^ (ppwDelta H Δ + 1)`. -/
theorem bcc25_theorem2_exact_characterization (H : PatternGraph) {Δ n : Nat}
    (hΔ : 1 ≤ Δ) (hE : H.edges.length ≤ Δ) (hn : 0 < n) (hppw : 1 ≤ ppwDelta H Δ) :
    (∃ A : LinearMonoABP (lhomNumVars H n),
      A.len = Δ ∧ A.numEdges ≤ Δ * n ^ (ppwDelta H Δ + 1) ∧
      A.size ≤ (2 * Δ + 1) * n ^ (ppwDelta H Δ + 1) ∧
      ∀ x : Fin (lhomNumVars H n) → Nat, A.eval x = colSubEval H n x) ∧
    (∃ A_hom : LinearMonoABP (homNumVars n),
      A_hom.len = Δ ∧ A_hom.numEdges ≤ Δ * n ^ (ppwDelta H Δ + 1) ∧
      A_hom.size ≤ (2 * Δ + 1) * n ^ (ppwDelta H Δ + 1) ∧
      ∀ y : Fin (homNumVars n) → Nat, A_hom.eval y = homEval H n y) ∧
    (∀ A : LinearMonoABP (lhomNumVars H n),
      A.len ≤ Δ →
      (∀ x : Fin (lhomNumVars H n) → Nat, A.eval x = colSubEval H n x) →
      n ^ (ppwDelta H Δ + 1) ≤ A.numEdges ∧ n ^ (ppwDelta H Δ + 1) ≤ A.size) ∧
    (∀ A : MonoABP (lhomNumVars H n),
      monoABPMaxWalkLen A ≤ Δ →
      (∀ x : Fin (lhomNumVars H n) → Nat, A.eval x = colSubEval H n x) →
      n ^ (ppwDelta H Δ + 1) ≤ A.edges.length ∧ n ^ (ppwDelta H Δ + 1) ≤ A.size) := by
  obtain ⟨hA, hAh⟩ := bcc25_theorem2_abp_upper_bound (S := Nat) H hΔ hE hn
  have hne := coreVertSet_nonempty_of_one_le_ppwDelta hppw
  obtain ⟨_, hlb_lin, hlb_mono⟩ := bcc25_theorem24_lower_bound H hΔ hn hne
  exact ⟨hA, hAh, hlb_lin, hlb_mono⟩

/-! ## Section 2: `[BCC25-E1]` Scaling Counterexample & Repaired Theorems 25 & 3 -/

/-- **`[BCC25-E1]` Published `T_{Δ+2}` Vertex-Count Scaling Blowup & `O(n |H_Δ|)` Refutation
(`bcc25_e1_published_scaling_refutation`):**
1. **Concrete Witnesses:** `(Δ=2, d=4) ⟹ |V(T_4)| = 85` vs `|V(H'_2)| = 53` (`d^Δ = 16`);
   `(Δ=3, d=3) ⟹ |V(T_5)| = 121` vs `|V(H'_3)| = 94` (`d^Δ = 27`);
   `(Δ=4, d=3) ⟹ |V(T_6)| = 364` vs `|V(H'_4)| = 283` (`d^Δ = 81`).
2. **Asymptotic Scaling Refutation of `H_Δ := T_{Δ+2}`:** for every `Δ ≥ 1` and constant `K`,
   there exists `d ≥ 2` with `K * d ^ Δ < (fullDaryTree d (Δ + 2)).numV` (proving `|V(T_{Δ+2})| ≠
   O(d^Δ)` and hence `d ≠ Θ(|V(T_{Δ+2})|^{1/Δ})`).
3. **Refutation of `L899` `O(n |H_Δ|)` Typo when `ptw_{Δ+1}(H) = 1`:** for every `H` with
   `ptwDelta H (Δ + 1) = 1`, every constant `K`, and `n = K * H.numV + 1`, every well-formed
   product-depth-`(Δ + 1)` monotone circuit computing `ColSub_{H, n}` satisfies
   `K * n * H.numV < n ^ 2 ≤ C.mulGateCount ≤ C.totalSize`. -/
theorem bcc25_e1_published_scaling_refutation :
    ((fullDaryTree 4 4).numV = 85 ∧ (pendant2Tree 4 2).numV = 53 ∧
     (fullDaryTree 3 5).numV = 121 ∧ (pendant2Tree 3 3).numV = 94 ∧
     (fullDaryTree 3 6).numV = 364 ∧ (pendant2Tree 3 4).numV = 283) ∧
    (∀ (Δ K : Nat), 1 ≤ Δ → ∃ d ≥ 2, K * d ^ Δ < (fullDaryTree d (Δ + 2)).numV) ∧
    (∀ (H : PatternGraph) (Δ K : Nat), 1 ≤ Δ → ptwDelta H (Δ + 1) = 1 →
      let n := K * H.numV + 1
      ∀ C : BDMonoCirc (lhomNumVars H n),
        C.WellFormed → C.prodDepth ≤ Δ + 1 →
        (∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x) →
        K * n * H.numV < n ^ 2 ∧ n ^ 2 ≤ C.mulGateCount ∧ n ^ 2 ≤ C.totalSize) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro Δ K hΔ
    let d := max 2 (K + 1)
    have hd2 : 2 ≤ d := Nat.le_max_left _ _
    have hKd : K + 1 ≤ d := Nat.le_max_right _ _
    have hT2 := (bcc25_e1_pendant2Tree_vertex_bounds (d := d) (Δ := Δ) hd2 hΔ).2.2.2.2
    have hd_pos : 0 < d ^ Δ := Nat.pow_pos (by omega)
    refine ⟨d, hd2, ?_⟩
    calc K * d ^ Δ < (K + 1) * d ^ Δ := by nlinarith
      _ ≤ d * d ^ Δ := Nat.mul_le_mul_right _ hKd
      _ = d ^ (Δ + 1) := by rw [pow_succ']
      _ < (fullDaryTree d (Δ + 2)).numV := hT2
  · intro H Δ K _ hptw1 n C hwf hpd heval
    have hn : 0 < n := by dsimp [n]; omega
    have h1 : 1 ≤ ptwDelta H (Δ + 1) := by omega
    have hne := coreVertSet_nonempty_of_one_le_ptwDelta h1
    obtain ⟨hmul, _, htot⟩ :=
      bcc25_theorem23_lower_bound H (by omega : 1 ≤ Δ + 1) hn hne hwf hpd heval
    rw [hptw1] at hmul htot
    have hlt_n2 : K * n * H.numV < n ^ 2 := by
      have hk : K * H.numV < n := by dsimp [n]; omega
      calc K * n * H.numV = n * (K * H.numV) := by ring
        _ < n * n := Nat.mul_lt_mul_of_pos_left hk hn
        _ = n ^ 2 := by ring
    exact ⟨hlt_n2, hmul, htot⟩

section RepairedHierarchy

private theorem coreTreeDecomp_of_prune_eq {H G : PatternGraph} (heq : pruneDegLeOne H = G)
    {T_G : RootedBagTree (Fin G.numV)} (hTG : IsValidTreeDecomp G T_G) :
    ∃ T : RootedBagTree (Fin H.numV),
      IsValidCoreTreeDecomp H T ∧
      T.height = T_G.height ∧
      T.numNodes = T_G.numNodes ∧
      T.maxBagSize ≤ T_G.maxBagSize := by
  subst heq
  obtain ⟨h1, h2, h3, h4, _⟩ := pushPrunedTreeDecomp_spec H hTG
  exact ⟨pushPrunedTreeDecomp H T_G, h1, h2, h3, h4⟩

mutual
  private def allTreeBags {α : Type} : RootedBagTree α → List (Finset α)
    | .node b cs => b :: listAllTreeBags cs

  private def listAllTreeBags {α : Type} : List (RootedBagTree α) → List (Finset α)
    | [] => []
    | c :: cs => allTreeBags c ++ listAllTreeBags cs
end

mutual
  private theorem allTreeBags_length {α : Type} :
      ∀ T : RootedBagTree α, (allTreeBags T).length = T.numNodes
    | .node _ cs => by
        dsimp only [allTreeBags, List.length_cons, RootedBagTree.numNodes]
        rw [listAllTreeBags_length cs, Nat.add_comm]

  private theorem listAllTreeBags_length {α : Type} :
      ∀ cs : List (RootedBagTree α), (listAllTreeBags cs).length = RootedBagTree.listNumNodes cs
    | [] => rfl
    | c :: cs => by
        dsimp only [listAllTreeBags, RootedBagTree.listNumNodes]
        rw [List.length_append, allTreeBags_length c, listAllTreeBags_length cs]
end

mutual
  private theorem allTreeBags_card_le {α : Type} :
      ∀ (T : RootedBagTree α) (b : Finset α), b ∈ allTreeBags T → b.card ≤ T.maxBagSize
    | .node rb cs, b, hm => by
        rcases List.mem_cons.mp hm with rfl | htl
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (listAllTreeBags_card_le cs b htl) (Nat.le_max_right _ _)

  private theorem listAllTreeBags_card_le {α : Type} :
      ∀ (cs : List (RootedBagTree α)) (b : Finset α),
        b ∈ listAllTreeBags cs → b.card ≤ RootedBagTree.listMaxBagSize cs
    | [], _, hm => nomatch hm
    | c :: cs, b, hm => by
        rcases List.mem_append.mp hm with h1 | h2
        · exact Nat.le_trans (allTreeBags_card_le c b h1) (Nat.le_max_left _ _)
        · exact Nat.le_trans (listAllTreeBags_card_le cs b h2) (Nat.le_max_right _ _)
end

mutual
  private theorem allTreeBags_of_coversPair {α : Type} [DecidableEq α] {u w : α} :
      ∀ {T : RootedBagTree α}, T.CoversPair u w → ∃ b ∈ allTreeBags T, u ∈ b ∧ w ∈ b
    | .node rb _, Or.inl ⟨hu, hw⟩ => ⟨rb, List.mem_cons_self, hu, hw⟩
    | .node rb cs, Or.inr hcs => by
        obtain ⟨b, hb, hu, hw⟩ := listAllTreeBags_of_coversPair hcs
        exact ⟨b, List.mem_cons_of_mem rb hb, hu, hw⟩

  private theorem listAllTreeBags_of_coversPair {α : Type} [DecidableEq α] {u w : α} :
      ∀ {cs : List (RootedBagTree α)},
        RootedBagTree.ListCoversPair u w cs → ∃ b ∈ listAllTreeBags cs, u ∈ b ∧ w ∈ b
    | [], h => nomatch h
    | _ :: _, Or.inl hc => by
        obtain ⟨b, hb, hu, hw⟩ := allTreeBags_of_coversPair hc
        exact ⟨b, List.mem_append_left _ hb, hu, hw⟩
    | _ :: _, Or.inr hcs => by
        obtain ⟨b, hb, hu, hw⟩ := listAllTreeBags_of_coversPair hcs
        exact ⟨b, List.mem_append_right _ hb, hu, hw⟩
end

private theorem edges_le_numV_of_width_one_coreDecomp {H : PatternGraph}
    {T : RootedBagTree (Fin H.numV)} (hT : IsValidCoreTreeDecomp H T)
    (hbag2 : T.maxBagSize ≤ 2) (hnn : T.numNodes = (coreVertSet H).card) :
    H.edges.length ≤ H.numV := by
  classical
  have hcore_e : (coreEdgeSet H).card ≤ (coreVertSet H).card := by
    have himg : (coreEdgeSet H).image
        (fun e => ({edgeU H e, edgeV H e} : Finset (Fin H.numV))) ⊆
        (allTreeBags T).toFinset := by
      intro S hS
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨b, hb_mem, hu, hv⟩ := allTreeBags_of_coversPair (hT.2.1 e he)
      have hsub : ({edgeU H e, edgeV H e} : Finset (Fin H.numV)) ⊆ b := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hu
        · exact (Finset.mem_singleton.mp hz') ▸ hv
      have hwf_e := H.wf (H.edges[e.val]'e.isLt) (List.getElem_mem e.isLt)
      have hne_uv : edgeU H e ≠ edgeV H e := fun h => by
        have := congrArg Fin.val h; dsimp [edgeU, edgeV] at this; omega
      have hcard2 : ({edgeU H e, edgeV H e} : Finset (Fin H.numV)).card = 2 :=
        Finset.card_pair hne_uv
      have hb_le2 : b.card ≤ 2 := Nat.le_trans (allTreeBags_card_le T b hb_mem) hbag2
      have heq_b : {edgeU H e, edgeV H e} = b :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [heq_b]
      exact List.mem_toFinset.mpr hb_mem
    have hinj : Function.Injective
        (fun e : Fin H.edges.length => ({edgeU H e, edgeV H e} : Finset (Fin H.numV))) := by
      intro e₁ e₂ heq
      dsimp only at heq
      have hw1 := H.wf (H.edges[e₁.val]'e₁.isLt) (List.getElem_mem e₁.isLt)
      have hw2 := H.wf (H.edges[e₂.val]'e₂.isLt) (List.getElem_mem e₂.isLt)
      have hlt1 := hw1.2.2
      have hlt2 := hw2.2.2
      have hu_in : edgeU H e₁ ∈ ({edgeU H e₂, edgeV H e₂} : Finset (Fin H.numV)) :=
        heq ▸ Finset.mem_insert_self _ _
      have hv_in : edgeV H e₁ ∈ ({edgeU H e₂, edgeV H e₂} : Finset (Fin H.numV)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
      have hpair_eq : H.edges[e₁.val]'e₁.isLt = H.edges[e₂.val]'e₂.isLt := by
        rcases hu_in with hu1 | hu2 <;> rcases hv_in with hv1 | hv2
        · have h1 := congrArg Fin.val hu1; have h2 := congrArg Fin.val hv1
          dsimp [edgeU, edgeV] at h1 h2; omega
        · exact Prod.ext (congrArg Fin.val hu1) (congrArg Fin.val hv2)
        · have h1 := congrArg Fin.val hu2; have h2 := congrArg Fin.val hv1
          dsimp [edgeU, edgeV] at h1 h2; omega
        · have h1 := congrArg Fin.val hu2; have h2 := congrArg Fin.val hv2
          dsimp [edgeU, edgeV] at h1 h2; omega
      exact Fin.ext ((List.Nodup.getElem_inj_iff H.nodup).mp hpair_eq)
    calc (coreEdgeSet H).card
        = ((coreEdgeSet H).image
            (fun e => ({edgeU H e, edgeV H e} : Finset (Fin H.numV)))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (allTreeBags T).toFinset.card := Finset.card_le_card himg
      _ ≤ (allTreeBags T).length := List.toFinset_card_le _
      _ = T.numNodes := allTreeBags_length T
      _ = (coreVertSet H).card := hnn
  let nonCoreE := (Finset.univ : Finset (Fin H.edges.length)) \ coreEdgeSet H
  let nonCoreV := (Finset.univ : Finset (Fin H.numV)) \ coreVertSet H
  have hnce : nonCoreE.card ≤ nonCoreV.card := by
    let pickEnd (e : Fin H.edges.length) : Fin H.numV :=
      if edgeU H e ∉ coreVertSet H then edgeU H e else edgeV H e
    have hmaps : nonCoreE.image pickEnd ⊆ nonCoreV := by
      intro v hv
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      have hnc : e ∉ coreEdgeSet H := (Finset.mem_sdiff.mp he).2
      dsimp only [pickEnd]
      by_cases hu : edgeU H e ∉ coreVertSet H
      · rw [ite_eq_left hu]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩
      · rw [ite_eq_right hu]
        have hu_c : edgeU H e ∈ coreVertSet H := Classical.not_not.mp hu
        have hv_nc : edgeV H e ∉ coreVertSet H := fun hv_c =>
          hnc (Finset.mem_filter.mpr ⟨Finset.mem_univ e,
            (Finset.mem_filter.mp hu_c).2, (Finset.mem_filter.mp hv_c).2⟩)
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_nc⟩
    have hinj_on : ∀ e₁ ∈ nonCoreE, ∀ e₂ ∈ nonCoreE, pickEnd e₁ = pickEnd e₂ → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ heq
      by_contra hne
      let v := pickEnd e₁
      have hv_nc : v ∈ nonCoreV := hmaps (Finset.mem_image_of_mem pickEnd he₁)
      have hdeg_lt2 : ¬ (2 ≤ patternDegree H v.val) := fun h2 =>
        (Finset.mem_sdiff.mp hv_nc).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩)
      have hinc_of : ∀ e ∈ nonCoreE, patternIncEdge H e (pickEnd e) := by
        intro e _
        dsimp only [pickEnd]
        by_cases hu : edgeU H e ∉ coreVertSet H
        · rw [ite_eq_left hu]; exact Or.inl rfl
        · rw [ite_eq_right hu]; exact Or.inr rfl
      have hinc1 : patternIncEdge H e₁ v := hinc_of e₁ he₁
      have hinc2 : patternIncEdge H e₂ v := by
        show patternIncEdge H e₂ (pickEnd e₁)
        rw [heq]
        exact hinc_of e₂ he₂
      exact hdeg_lt2 ((two_le_degree_iff H v).mpr ⟨e₁, e₂, hne, hinc1, hinc2⟩)
    calc nonCoreE.card = (nonCoreE.image pickEnd).card :=
          (Finset.card_image_of_injOn hinj_on).symm
      _ ≤ nonCoreV.card := Finset.card_le_card hmaps
  have hsumE : (coreEdgeSet H).card + nonCoreE.card = H.edges.length := by
    dsimp only [nonCoreE]
    rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hsumV : (coreVertSet H).card + nonCoreV.card = H.numV := by
    dsimp only [nonCoreV]
    rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  omega

end RepairedHierarchy

/-- **`[BCC25-E1]` Repaired Theorem 25 Product-Depth-`Δ` vs `Δ + 1` Separation
(`bcc25_repaired_theorem25_depth_hierarchy`):**
for all `2 ≤ d`, `1 ≤ Δ`, and `0 < n`, `H' := pendant2Tree d Δ` satisfies:
1. **Exact `Θ(d^Δ)` Vertex Scaling & Core Pruning:** `2 * d ^ Δ ≤ H'.numV ≤ 4 * d ^ Δ` and
   `pruneDegLeOne H' = fullDaryTree d (Δ + 1)` (`(H')^† = T_{Δ+1}`);
2. **Depth-`(Δ + 1)` `O(n^2 |H'|)` Upper Bound (Zero `Δ` Factor):** there exists a well-formed
   `C : BDMonoCirc (lhomNumVars H' n)` with `C.prodDepth ≤ Δ + 1`,
   `C.mulGateCount ≤ H'.numV * n ^ 2`, `C.totalSize ≤ 9 * H'.numV * n ^ 2`, and
   `C.eval x = colSubEval H' n x`;
3. **Depth-`Δ` `n^d = n^{Ω(|H'|^{1/Δ})}` Lower Bound:** every well-formed `BDMonoCirc` of
   `prodDepth ≤ Δ` computing `ColSub_{H', n}` requires `n ^ d ≤ C.mulGateCount ≤ C.totalSize`. -/
theorem bcc25_repaired_theorem25_depth_hierarchy {S : Type*} [CommSemiring S]
    {d Δ n : Nat} (hd : 2 ≤ d) (hΔ : 1 ≤ Δ) (hn : 0 < n) :
    let H' := pendant2Tree d Δ
    (2 * d ^ Δ ≤ H'.numV ∧ H'.numV ≤ 4 * d ^ Δ ∧
     pruneDegLeOne H' = fullDaryTree d (Δ + 1)) ∧
    (∃ C : BDMonoCirc (lhomNumVars H' n),
      C.WellFormed ∧
      C.prodDepth ≤ Δ + 1 ∧
      C.mulGateCount ≤ H'.numV * n ^ 2 ∧
      C.totalSize ≤ 9 * H'.numV * n ^ 2 ∧
      ∀ x : Fin (lhomNumVars H' n) → S, C.eval x = colSubEval H' n x) ∧
    (∀ C : BDMonoCirc (lhomNumVars H' n),
      C.WellFormed → C.prodDepth ≤ Δ →
      (∀ x : Fin (lhomNumVars H' n) → Nat, C.eval x = colSubEval H' n x) →
      n ^ d ≤ C.mulGateCount ∧ n ^ d ≤ C.totalSize) := by
  dsimp only
  obtain ⟨_, hV_lo, hV_hi, hV_ge3, _⟩ := bcc25_e1_pendant2Tree_vertex_bounds hd hΔ
  obtain ⟨hprune, _⟩ := bcc25_e1_pendant2Tree_prune_eq hd hΔ
  have hT_eq_aux : fullDaryTree d (Δ + 1) = fullDaryTreeAux d Δ := rfl
  obtain ⟨haux_val, _, haux_h, haux_bag, haux_nn⟩ := daryTreeDecompAux_spec d Δ
  obtain ⟨T, hT_core, hT_h, hT_nn, hT_bag⟩ :=
    coreTreeDecomp_of_prune_eq (hprune.trans hT_eq_aux) haux_val
  have hcore_card : (coreVertSet (pendant2Tree d Δ)).card = daryVerts d Δ := by
    rw [← pruneDegLeOne_numV_eq_coreVertSet_card, hprune, hT_eq_aux]; rfl
  have hT_nn_eq : T.numNodes = (coreVertSet (pendant2Tree d Δ)).card := by
    rw [hT_nn, haux_nn, hcore_card]
  have hT_nn_le : T.numNodes ≤ (pendant2Tree d Δ).numV := by
    rw [hT_nn_eq]
    calc (coreVertSet (pendant2Tree d Δ)).card
        ≤ (Finset.univ : Finset (Fin (pendant2Tree d Δ).numV)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = (pendant2Tree d Δ).numV := by simp
  have hE_le : (pendant2Tree d Δ).edges.length ≤ (pendant2Tree d Δ).numV :=
    edges_le_numV_of_width_one_coreDecomp hT_core (Nat.le_trans hT_bag haux_bag) hT_nn_eq
  obtain ⟨hwf, hpd, _, hmul, _, _, htot2, heval⟩ :=
    bcc25_lemma19_coreTreeDecomp_ub (S := S) (pendant2Tree d Δ) (w := 2) hn hT_core
      (Nat.le_trans hT_bag haux_bag)
  have h3_le : 3 ≤ (pendant2Tree d Δ).numV :=
    Nat.le_trans
      (by simpa using Nat.mul_le_mul_left 3 (Nat.one_le_pow Δ d (by omega))) hV_ge3
  have htot9 :
      (compileCoreTreeDecompCirc (pendant2Tree d Δ) hn T).totalSize ≤
        9 * (pendant2Tree d Δ).numV * n ^ 2 := by
    have hcoeff :
        4 * T.numNodes + 4 * (pendant2Tree d Δ).edges.length + 3 ≤
          9 * (pendant2Tree d Δ).numV := by
      calc 4 * T.numNodes + 4 * (pendant2Tree d Δ).edges.length + 3
          ≤ 4 * (pendant2Tree d Δ).numV + 4 * (pendant2Tree d Δ).numV + 3 :=
            Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hT_nn_le)
              (Nat.mul_le_mul_left 4 hE_le)) le_rfl
        _ ≤ 4 * (pendant2Tree d Δ).numV + 4 * (pendant2Tree d Δ).numV +
              (pendant2Tree d Δ).numV := Nat.add_le_add_left h3_le _
        _ = 9 * (pendant2Tree d Δ).numV := by ring
    exact Nat.le_trans (htot2 le_rfl) (Nat.mul_le_mul_right _ hcoeff)
  refine ⟨⟨hV_lo, hV_hi, hprune⟩,
    ⟨compileCoreTreeDecompCirc (pendant2Tree d Δ) hn T, hwf,
      Nat.le_trans hpd (hT_h.trans_le haux_h),
      Nat.le_trans hmul (Nat.mul_le_mul_right _ hT_nn_le), htot9, heval⟩, ?_⟩
  intro C hwfC hpdC hevalC
  obtain ⟨_, hptw_lo⟩ := bcc25_e1_pendant2Tree_ptw_phase_transition hd hΔ
  have hptw_pos : 1 ≤ ptwDelta (pendant2Tree d Δ) Δ := by omega
  have hne := coreVertSet_nonempty_of_one_le_ptwDelta hptw_pos
  obtain ⟨hmulC, _, htotC⟩ :=
    bcc25_theorem23_lower_bound (pendant2Tree d Δ) hΔ hn hne hwfC hpdC hevalC
  have hd_le : d ≤ ptwDelta (pendant2Tree d Δ) Δ + 1 := by omega
  have hnd : n ^ d ≤ n ^ (ptwDelta (pendant2Tree d Δ) Δ + 1) := Nat.pow_le_pow_right hn hd_le
  exact ⟨Nat.le_trans hnd hmulC, Nat.le_trans hnd htotC⟩

/-- Computable branching degree `d(Δ, n) ≥ 2` selecting the largest `d` with `4 * d ^ Δ ≤ n`
so that `pendant2Tree (hierBranchDeg Δ n) Δ` has size `Θ_Δ(n)` for all `n ≥ 4 * 2 ^ Δ`. -/
def hierBranchDeg (Δ n : Nat) : Nat :=
  ((List.range (n + 1)).filter fun d => decide (2 ≤ d ∧ 4 * d ^ Δ ≤ n)).getLastD 2

private theorem getLastD_mem_and_max (d0 : Nat) :
    ∀ {l : List Nat}, l ≠ [] → l.Pairwise (· < ·) →
      l.getLastD d0 ∈ l ∧ ∀ x ∈ l, x ≤ l.getLastD d0
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => by
      refine ⟨by simp [List.getLastD], fun x hx => ?_⟩
      rcases List.mem_singleton.mp hx with rfl
      exact le_rfl
  | a :: b :: tl, _, hpw => by
      obtain ⟨ha_lt, htl_pw⟩ := List.pairwise_cons.mp hpw
      obtain ⟨hmem, hmax⟩ := getLastD_mem_and_max d0 (List.cons_ne_nil b tl) htl_pw
      have heq : (a :: b :: tl).getLastD d0 = (b :: tl).getLastD d0 := rfl
      rw [heq]
      refine ⟨List.mem_cons_of_mem a hmem, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact Nat.le_of_lt (ha_lt _ hmem)
      · exact hmax x hxtl

/-- **`[BCC25-E1]` Repaired Theorem 3 (`|H| = Θ_Δ(n)` Optimal Bounded-Depth Monotone Hierarchy,
`bcc25_repaired_theorem3_optimal_hierarchy`):**
for every product-depth `Δ ≥ 1` and every `n ≥ 4 * 2 ^ Δ`, `d := hierBranchDeg Δ n` and
`H := pendant2Tree d Δ` satisfy:
1. **Linear Pattern Size `|V(H)| = Θ_Δ(n)`:** `H.numV ≤ n ∧ n ≤ 2 ^ (Δ + 1) * H.numV`;
2. **Polynomial `O(n^3)` Upper Bound at Product-Depth `Δ + 1`:** `ColSub_{H, n}` is computed by a
   well-formed `BDMonoCirc` of `prodDepth ≤ Δ + 1` and `totalSize ≤ 9 * n ^ 3`;
3. **Optimal `n^{Ω(n^{1/Δ})}` Superpolynomial Lower Bound at Product-Depth `Δ`:** `n < 2 ^ (Δ + 2) *
   d ^ Δ` (`d = Ω_Δ(n^{1/Δ})`), and every well-formed `BDMonoCirc` of `prodDepth ≤ Δ` computing
   `ColSub_{H, n}` requires `n ^ d ≤ C.mulGateCount ≤ C.totalSize` (strictly exceeding `n ^ k` for
   every polynomial degree `k` once `n ≥ 4 * (k + 1) ^ Δ`). -/
theorem bcc25_repaired_theorem3_optimal_hierarchy {Δ n : Nat}
    (hΔ : 1 ≤ Δ) (hn_ge : 4 * 2 ^ Δ ≤ n) :
    let d := hierBranchDeg Δ n
    let H := pendant2Tree d Δ
    2 ≤ d ∧
    H.numV ≤ n ∧
    n ≤ 2 ^ (Δ + 1) * H.numV ∧
    n < 2 ^ (Δ + 2) * d ^ Δ ∧
    (∃ C : BDMonoCirc (lhomNumVars H n),
      C.WellFormed ∧ C.prodDepth ≤ Δ + 1 ∧ C.totalSize ≤ 9 * n ^ 3 ∧
      ∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x) ∧
    (∀ C : BDMonoCirc (lhomNumVars H n),
      C.WellFormed → C.prodDepth ≤ Δ →
      (∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x) →
      n ^ d ≤ C.mulGateCount ∧ n ^ d ≤ C.totalSize) := by
  dsimp only
  let pred (x : Nat) : Bool := decide (2 ≤ x ∧ 4 * x ^ Δ ≤ n)
  let cands := (List.range (n + 1)).filter pred
  have h2pow : 1 ≤ 2 ^ Δ := Nat.one_le_pow Δ 2 (by decide)
  have hn_ge4 : 4 ≤ n := Nat.le_trans (by simpa using Nat.mul_le_mul_left 4 h2pow) hn_ge
  have hn_pos : 0 < n := by omega
  have h2_in : 2 ∈ cands :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨le_rfl, hn_ge⟩⟩
  have hc_ne : cands ≠ [] := List.ne_nil_of_mem h2_in
  have hpw_lt : cands.Pairwise (· < ·) := by
    have hrp : ∀ m : Nat, (List.range m).Pairwise (· < ·) := by
      intro m; induction m with
      | zero => exact List.Pairwise.nil
      | succ m ihm =>
          rw [List.range_succ, List.pairwise_append]
          refine ⟨ihm, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton.mp hb]; exact List.mem_range.mp ha
    exact (hrp (n + 1)).filter pred
  obtain ⟨hd_mem, hle_last⟩ := getLastD_mem_and_max 2 hc_ne hpw_lt
  have hget : cands.getLastD 2 = hierBranchDeg Δ n := rfl
  rw [hget] at hd_mem hle_last
  obtain ⟨hd2, hd_ub⟩ := of_decide_eq_true (List.mem_filter.mp hd_mem).2
  have hd1_gt : n < 4 * (hierBranchDeg Δ n + 1) ^ Δ := by
    by_contra hle
    have hle' : 4 * (hierBranchDeg Δ n + 1) ^ Δ ≤ n := Nat.le_of_not_lt hle
    have hd1_pos : 1 ≤ (hierBranchDeg Δ n + 1) ^ Δ :=
      Nat.one_le_pow Δ (hierBranchDeg Δ n + 1) (by omega)
    have hd1_le_n : hierBranchDeg Δ n + 1 < n + 1 := by
      have hp : hierBranchDeg Δ n + 1 ≤ (hierBranchDeg Δ n + 1) ^ Δ :=
        Nat.le_self_pow (by omega) (hierBranchDeg Δ n + 1)
      omega
    have hd1_in : hierBranchDeg Δ n + 1 ∈ cands :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hd1_le_n,
        decide_eq_true ⟨Nat.le_trans hd2 (Nat.le_succ _), hle'⟩⟩
    have hmax_d1 : hierBranchDeg Δ n + 1 ≤ hierBranchDeg Δ n :=
      hle_last (hierBranchDeg Δ n + 1) hd1_in
    omega
  have hd1_pow : (hierBranchDeg Δ n + 1) ^ Δ ≤ 2 ^ Δ * (hierBranchDeg Δ n) ^ Δ := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega : hierBranchDeg Δ n + 1 ≤ 2 * hierBranchDeg Δ n) Δ
  have hn_lt_pow : n < 2 ^ (Δ + 2) * (hierBranchDeg Δ n) ^ Δ := by
    calc n < 4 * (hierBranchDeg Δ n + 1) ^ Δ := hd1_gt
      _ ≤ 4 * (2 ^ Δ * (hierBranchDeg Δ n) ^ Δ) := Nat.mul_le_mul_left 4 hd1_pow
      _ = 2 ^ (Δ + 2) * (hierBranchDeg Δ n) ^ Δ := by rw [pow_add]; ring
  obtain ⟨⟨hV_lo, hV_hi, _⟩, ⟨C, hwf, hpd, _, htot, hev⟩, hlb⟩ :=
    bcc25_repaired_theorem25_depth_hierarchy (S := Nat) hd2 hΔ hn_pos
  have hH_le_n : (pendant2Tree (hierBranchDeg Δ n) Δ).numV ≤ n := Nat.le_trans hV_hi hd_ub
  have hn_le_H : n ≤ 2 ^ (Δ + 1) * (pendant2Tree (hierBranchDeg Δ n) Δ).numV := by
    have h2 : 2 ^ (Δ + 2) * (hierBranchDeg Δ n) ^ Δ =
        2 ^ (Δ + 1) * (2 * (hierBranchDeg Δ n) ^ Δ) := by rw [pow_succ]; ring
    calc n ≤ 2 ^ (Δ + 2) * (hierBranchDeg Δ n) ^ Δ := Nat.le_of_lt hn_lt_pow
      _ = 2 ^ (Δ + 1) * (2 * (hierBranchDeg Δ n) ^ Δ) := h2
      _ ≤ 2 ^ (Δ + 1) * (pendant2Tree (hierBranchDeg Δ n) Δ).numV :=
          Nat.mul_le_mul_left _ hV_lo
  have htot_n3 : C.totalSize ≤ 9 * n ^ 3 := by
    calc C.totalSize ≤ 9 * (pendant2Tree (hierBranchDeg Δ n) Δ).numV * n ^ 2 := htot
      _ ≤ 9 * n * n ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 hH_le_n)
      _ = 9 * n ^ 3 := by ring
  exact ⟨hd2, hH_le_n, hn_le_H, hn_lt_pow, ⟨C, hwf, hpd, htot_n3, hev⟩, hlb⟩

/-! ## Section 3: Path Decomposition Compression & `pw_Δ` / `ppw_Δ` Stabilization -/

end PNP.BCC25MonotoneDepthHierarchyTheorem

namespace PNP.BCC25BoundedTreewidthAndPathwidthCore.RootedBagTree

open scoped BigOperators
open PNP.BCC25BoundedTreewidthAndPathwidthCore

/-- Extract the top-down bag list of a linear path `RootedBagTree`. -/
def toBagList {α : Type} : RootedBagTree α → List (Finset α)
  | .node b [] => [b]
  | .node b (c :: _) => b :: toBagList c

/-- Build a linear path `RootedBagTree` from a list of bags (`.node ∅ []` on `[]`). -/
def ofBagList {α : Type} : List (Finset α) → RootedBagTree α
  | [] => .node ∅ []
  | [b] => .node b []
  | b :: b2 :: bs => .node b [ofBagList (b2 :: bs)]

private theorem ofBagList_isPath {α : Type} :
    ∀ l : List (Finset α), (ofBagList l).IsPath
  | [] => ⟨Nat.zero_le 1, trivial⟩
  | [_] => ⟨Nat.zero_le 1, trivial⟩
  | _ :: b2 :: bs => ⟨le_rfl, ofBagList_isPath (b2 :: bs), trivial⟩

private theorem ofBagList_height {α : Type} :
    ∀ {l : List (Finset α)}, l ≠ [] → (ofBagList l).height = l.length
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: b2 :: bs, _ => by
      dsimp only [ofBagList, height, listMaxHeight]
      rw [Nat.max_zero, ofBagList_height (List.cons_ne_nil b2 bs)]
      simp; omega

private theorem ofBagList_rootBag {α : Type} (b : Finset α) (bs : List (Finset α)) :
    (ofBagList (b :: bs)).rootBag = b := by
  cases bs <;> rfl

private theorem ofBagList_cone_mem_iff {α : Type} [DecidableEq α] (v : α) :
    ∀ {l : List (Finset α)}, l ≠ [] → (v ∈ (ofBagList l).cone ↔ ∃ b ∈ l, v ∈ b)
  | [], h => absurd rfl h
  | [b], _ => by simp [ofBagList, cone, listCone]
  | b :: b2 :: bs, _ => by
      dsimp only [ofBagList, cone, listCone]
      rw [Finset.union_empty, Finset.mem_union,
        ofBagList_cone_mem_iff v (List.cons_ne_nil b2 bs)]
      simp [List.mem_cons]

private theorem ofBagList_coversPair_iff {α : Type} [DecidableEq α] (u w : α) :
    ∀ {l : List (Finset α)}, l ≠ [] →
      ((ofBagList l).CoversPair u w ↔ ∃ b ∈ l, u ∈ b ∧ w ∈ b)
  | [], h => absurd rfl h
  | [b], _ => by simp [ofBagList, CoversPair, ListCoversPair]
  | b :: b2 :: bs, _ => by
      dsimp only [ofBagList, CoversPair, ListCoversPair]
      rw [or_false, ofBagList_coversPair_iff u w (List.cons_ne_nil b2 bs)]
      simp [List.mem_cons]

private theorem ofBagList_maxBagSize_le {α : Type} (M : Nat) :
    ∀ {l : List (Finset α)}, (∀ b ∈ l, b.card ≤ M) → (ofBagList l).maxBagSize ≤ M
  | [], _ => by simp [ofBagList, maxBagSize, listMaxBagSize]
  | [b], h => by
      simpa [ofBagList, maxBagSize, listMaxBagSize] using h b List.mem_cons_self
  | b :: b2 :: bs, h => by
      dsimp only [ofBagList, maxBagSize, listMaxBagSize]
      rw [Nat.max_zero, Nat.max_le]
      exact ⟨h b List.mem_cons_self,
        ofBagList_maxBagSize_le M fun x hx => h x (List.mem_cons_of_mem b hx)⟩

/-- Contiguous interval running-intersection predicate on a list of bags. -/
def BagListInterval {α : Type} [DecidableEq α] (v : α) (l : List (Finset α)) : Prop :=
  ∀ (i j k : Nat) (hi : i < l.length) (hj : j < l.length) (hk : k < l.length),
    i ≤ j → j ≤ k → v ∈ l[i]'hi → v ∈ l[k]'hk → v ∈ l[j]'hj

private theorem toBagList_ne_nil {α : Type} (T : RootedBagTree α) : T.toBagList ≠ [] := by
  cases T with
  | node b cs => cases cs <;> simp [toBagList]

private theorem toBagList_length_of_isPath {α : Type} :
    ∀ {T : RootedBagTree α}, T.IsPath → T.toBagList.length = T.height
  | .node b [], _ => rfl
  | .node b [c], ⟨_, hc, _⟩ => by
      dsimp only [toBagList, List.length_cons, height, listMaxHeight]
      rw [Nat.max_zero, toBagList_length_of_isPath hc, Nat.add_comm]
  | .node b (_ :: _ :: _), ⟨hlen, _⟩ => absurd hlen (by simp)

private theorem toBagList_cone_iff_of_isPath {α : Type} [DecidableEq α] (v : α) :
    ∀ {T : RootedBagTree α}, T.IsPath → (v ∈ T.cone ↔ ∃ b ∈ T.toBagList, v ∈ b)
  | .node b [], _ => by simp [toBagList, cone, listCone]
  | .node b [c], ⟨_, hc, _⟩ => by
      dsimp only [toBagList, cone, listCone]
      rw [Finset.union_empty, Finset.mem_union, toBagList_cone_iff_of_isPath v hc]
      simp [List.mem_cons]
  | .node b (_ :: _ :: _), ⟨hlen, _⟩ => absurd hlen (by simp)

private theorem toBagList_coversPair_iff_of_isPath {α : Type} [DecidableEq α] (u w : α) :
    ∀ {T : RootedBagTree α}, T.IsPath →
      (T.CoversPair u w ↔ ∃ b ∈ T.toBagList, u ∈ b ∧ w ∈ b)
  | .node b [], _ => by simp [toBagList, CoversPair, ListCoversPair]
  | .node b [c], ⟨_, hc, _⟩ => by
      dsimp only [toBagList, CoversPair, ListCoversPair]
      rw [or_false, toBagList_coversPair_iff_of_isPath u w hc]
      simp [List.mem_cons]
  | .node b (_ :: _ :: _), ⟨hlen, _⟩ => absurd hlen (by simp)

private theorem toBagList_card_le_of_isPath {α : Type} :
    ∀ {T : RootedBagTree α}, T.IsPath → ∀ b ∈ T.toBagList, b.card ≤ T.maxBagSize
  | .node b [], _, x, hx => by
      rcases List.mem_singleton.mp hx with rfl
      exact Nat.le_max_left _ _
  | .node b [c], ⟨_, hc, _⟩, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hxc
      · exact Nat.le_max_left _ _
      · refine Nat.le_trans (toBagList_card_le_of_isPath hc x hxc) ?_
        dsimp only [maxBagSize, listMaxBagSize]
        rw [Nat.max_zero]
        exact Nat.le_max_right _ _
  | .node b (_ :: _ :: _), ⟨hlen, _⟩, _, _ => absurd hlen (by simp)

private theorem toBagList_interval_of_isPath {α : Type} [DecidableEq α] (v : α) :
    ∀ {T : RootedBagTree α}, T.IsPath → T.IsConnectedFor v → BagListInterval v T.toBagList
  | .node b [], _, _, i, j, _, hi, hj, _, _, _, hvi, _ => by
      have hi0 : i = 0 := by dsimp [toBagList] at hi; omega
      have hj0 : j = 0 := by dsimp [toBagList] at hj; omega
      subst hi0; subst hj0; exact hvi
  | .node b [c], ⟨_, hc, _⟩, ⟨⟨hcconn, _⟩, hroot, _⟩, i, j, k, hi, hj, hk, hij, hjk, hvi, hvk => by
      have ih := toBagList_interval_of_isPath v hc hcconn
      cases i with
      | zero =>
          cases j with
          | zero => exact hvi
          | succ j' =>
              cases k with
              | zero => omega
              | succ k' =>
                  dsimp only [toBagList, List.getElem_cons_zero] at hvi
                  dsimp only [toBagList, List.getElem_cons_succ] at hvk ⊢
                  have hk' : k' < c.toBagList.length := Nat.lt_of_succ_lt_succ hk
                  have hj' : j' < c.toBagList.length := Nat.lt_of_succ_lt_succ hj
                  have hv_cone : v ∈ c.cone :=
                    (toBagList_cone_iff_of_isPath v hc).mpr
                      ⟨c.toBagList[k']'hk', List.getElem_mem hk', hvk⟩
                  have hv_rb : v ∈ c.rootBag := hroot c List.mem_cons_self hvi hv_cone
                  have h0lt : 0 < c.toBagList.length := Nat.zero_lt_of_lt hk'
                  have hv0 : v ∈ c.toBagList[0]'h0lt := by
                    cases c with
                    | node cb ccs =>
                        cases ccs <;> simpa [toBagList, rootBag] using hv_rb
                  exact ih 0 j' k' h0lt hj' hk' (Nat.zero_le _) (by omega) hv0 hvk
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
              cases k with
              | zero => omega
              | succ k' =>
                  dsimp only [toBagList, List.getElem_cons_succ] at hvi hvk ⊢
                  exact ih i' j' k' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                    (Nat.lt_of_succ_lt_succ hk) (by omega) (by omega) hvi hvk
  | .node b (_ :: _ :: _), ⟨hlen, _⟩, _, _, _, _, _, _, _, _, _, _, _ => absurd hlen (by simp)

private theorem ofBagList_isConnectedFor_of_interval {α : Type} [DecidableEq α] (v : α) :
    ∀ {l : List (Finset α)}, l ≠ [] → BagListInterval v l → (ofBagList l).IsConnectedFor v
  | [], h, _ => absurd rfl h
  | [_], _, _ => by
      refine ⟨trivial, ?_, ?_⟩
      · intro _ h; nomatch h
      · intro _ _ hi; exact absurd hi (Nat.not_lt_zero _)
  | b :: b2 :: bs, _, hint => by
      have htail : BagListInterval v (b2 :: bs) := fun i j k hi hj hk hij hjk hvi hvk =>
        hint (i + 1) (j + 1) (k + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
          (Nat.succ_lt_succ hk) (by omega) (by omega) hvi hvk
      have ih := ofBagList_isConnectedFor_of_interval v (List.cons_ne_nil b2 bs) htail
      dsimp only [ofBagList, IsConnectedFor, ListIsConnectedFor]
      refine ⟨⟨ih, trivial⟩, ?_, ?_⟩
      · intro c hc hvb hvc
        rcases List.mem_singleton.mp hc with rfl
        rw [ofBagList_rootBag]
        rw [ofBagList_cone_mem_iff v (List.cons_ne_nil b2 bs)] at hvc
        obtain ⟨x, hx, hvx⟩ := hvc
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        exact hint 0 1 (k + 1) (by simp) (by simp) (Nat.succ_lt_succ hk)
          (by omega) (by omega) hvb hvx
      · intro i j hi hj hij
        simp only [List.length_singleton] at hi hj
        omega

/-- Insert bag `b` at the front of an already-compressed bag list, absorbing adjacent subsets. -/
def insertCompressedBag {α : Type} [DecidableEq α] (b : Finset α) :
    List (Finset α) → List (Finset α)
  | [] => [b]
  | c :: cs =>
      if b ⊆ c then c :: cs
      else if c ⊆ b then insertCompressedBag b cs
      else b :: c :: cs

/-- Compress a bag list by greedily eliminating all adjacent comparable bags (`b₁ ⊆ b₂` or `b₂ ⊆ b₁`). -/
def compressBagList {α : Type} [DecidableEq α] : List (Finset α) → List (Finset α)
  | [] => []
  | b :: bs => insertCompressedBag b (compressBagList bs)

/-- True iff no two adjacent bags in `l` are subsets of one another. -/
def NoAdjSubset {α : Type} [DecidableEq α] : List (Finset α) → Prop
  | [] => True
  | [_] => True
  | b1 :: b2 :: bs => ¬ (b1 ⊆ b2) ∧ ¬ (b2 ⊆ b1) ∧ NoAdjSubset (b2 :: bs)

private theorem insertCompressedBag_ne_nil {α : Type} [DecidableEq α] (b : Finset α) :
    ∀ cs : List (Finset α), insertCompressedBag b cs ≠ []
  | [] => List.cons_ne_nil _ _
  | c :: cs => by
      dsimp only [insertCompressedBag]
      split_ifs
      · exact List.cons_ne_nil _ _
      · exact insertCompressedBag_ne_nil b cs
      · exact List.cons_ne_nil _ _

private theorem compressBagList_ne_nil {α : Type} [DecidableEq α] :
    ∀ {l : List (Finset α)}, l ≠ [] → compressBagList l ≠ []
  | [], h => absurd rfl h
  | b :: bs, _ => insertCompressedBag_ne_nil b (compressBagList bs)

private theorem insertCompressedBag_sublist {α : Type} [DecidableEq α] (b : Finset α) :
    ∀ cs : List (Finset α), List.Sublist (insertCompressedBag b cs) (b :: cs)
  | [] => List.Sublist.refl [b]
  | c :: cs => by
      dsimp only [insertCompressedBag]
      split_ifs
      · exact List.Sublist.cons b (List.Sublist.refl (c :: cs))
      · exact List.Sublist.trans (insertCompressedBag_sublist b cs)
          (List.Sublist.cons_cons b (List.Sublist.cons c (List.Sublist.refl cs)))
      · exact List.Sublist.refl (b :: c :: cs)

private theorem compressBagList_sublist {α : Type} [DecidableEq α] :
    ∀ l : List (Finset α), List.Sublist (compressBagList l) l
  | [] => List.Sublist.slnil
  | b :: bs =>
      List.Sublist.trans (insertCompressedBag_sublist b (compressBagList bs))
        (List.Sublist.cons_cons b (compressBagList_sublist bs))

private theorem insertCompressedBag_covers {α : Type} [DecidableEq α] (b : Finset α) :
    ∀ (cs : List (Finset α)) (s : Finset α),
      (s ⊆ b ∨ ∃ x ∈ cs, s ⊆ x) → ∃ y ∈ insertCompressedBag b cs, s ⊆ y
  | [], _, h => by
      rcases h with hb | ⟨_, hm, _⟩
      · exact ⟨b, List.mem_singleton_self b, hb⟩
      · nomatch hm
  | c :: cs, s, h => by
      dsimp only [insertCompressedBag]
      by_cases hbc : b ⊆ c
      · rw [ite_eq_left hbc]
        rcases h with hb | ⟨x, hx, hsx⟩
        · exact ⟨c, List.mem_cons_self, Finset.Subset.trans hb hbc⟩
        · exact ⟨x, hx, hsx⟩
      · rw [ite_eq_right hbc]
        by_cases hcb : c ⊆ b
        · rw [ite_eq_left hcb]
          refine insertCompressedBag_covers b cs s ?_
          rcases h with hb | ⟨x, hx, hsx⟩
          · exact Or.inl hb
          · rcases List.mem_cons.mp hx with rfl | hcs
            · exact Or.inl (Finset.Subset.trans hsx hcb)
            · exact Or.inr ⟨x, hcs, hsx⟩
        · rw [ite_eq_right hcb]
          rcases h with hb | ⟨x, hx, hsx⟩
          · exact ⟨b, List.mem_cons_self, hb⟩
          · exact ⟨x, List.mem_cons_of_mem b hx, hsx⟩

private theorem compressBagList_covers {α : Type} [DecidableEq α] :
    ∀ (l : List (Finset α)) (s : Finset α),
      (∃ x ∈ l, s ⊆ x) → ∃ y ∈ compressBagList l, s ⊆ y
  | [], _, ⟨_, hm, _⟩ => nomatch hm
  | b :: bs, s, ⟨x, hx, hsx⟩ => by
      dsimp only [compressBagList]
      refine insertCompressedBag_covers b (compressBagList bs) s ?_
      rcases List.mem_cons.mp hx with rfl | hbs
      · exact Or.inl hsx
      · exact Or.inr (compressBagList_covers bs s ⟨x, hbs, hsx⟩)

private theorem insertCompressedBag_noAdjSubset {α : Type} [DecidableEq α] (b : Finset α) :
    ∀ {cs : List (Finset α)}, NoAdjSubset cs → NoAdjSubset (insertCompressedBag b cs)
  | [], _ => trivial
  | [c], _ => by
      dsimp only [insertCompressedBag]
      split_ifs with h1 h2
      · trivial
      · trivial
      · exact ⟨h1, h2, trivial⟩
  | c :: c2 :: cs, ⟨h12, h21, hrest⟩ => by
      dsimp only [insertCompressedBag]
      by_cases hbc : b ⊆ c
      · rw [ite_eq_left hbc]; exact ⟨h12, h21, hrest⟩
      · rw [ite_eq_right hbc]
        by_cases hcb : c ⊆ b
        · rw [ite_eq_left hcb]
          exact insertCompressedBag_noAdjSubset b hrest
        · rw [ite_eq_right hcb]
          exact ⟨hbc, hcb, h12, h21, hrest⟩

private theorem compressBagList_noAdjSubset {α : Type} [DecidableEq α] :
    ∀ l : List (Finset α), NoAdjSubset (compressBagList l)
  | [] => trivial
  | b :: bs => insertCompressedBag_noAdjSubset b (compressBagList_noAdjSubset bs)

private theorem sublist_order_emb {β : Type} :
    ∀ {l₁ l₂ : List β}, List.Sublist l₁ l₂ →
      ∃ f : Fin l₁.length → Fin l₂.length,
        (∀ i j, i ≤ j → f i ≤ f j) ∧
        ∀ i : Fin l₁.length, l₁[i.val]'i.isLt = l₂[(f i).val]'(f i).isLt
  | _, _, .slnil => ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | _, _ :: _, .cons a hsub => by
      obtain ⟨f, hmono, hget⟩ := sublist_order_emb hsub
      refine ⟨fun i => (f i).succ, fun i j hij => Fin.succ_le_succ_iff.mpr (hmono i j hij),
        fun i => hget i⟩
  | _ :: l₁, _ :: l₂, .cons_cons a hsub => by
      obtain ⟨f, hmono, hget⟩ := sublist_order_emb hsub
      let g : Fin (l₁.length + 1) → Fin (l₂.length + 1) :=
        Fin.cases ⟨0, Nat.zero_lt_succ _⟩ (fun i => (f i).succ)
      refine ⟨g, ?_, ?_⟩
      · intro i j hij
        refine Fin.cases (motive := fun i => ∀ j, i ≤ j → g i ≤ g j) ?_ ?_ i j hij
        · intro _ _; exact Fin.zero_le _
        · intro i' j0 hle
          refine Fin.cases (fun h0 => absurd h0 (by simp [Fin.le_iff_val_le_val])) (fun j' hj' => ?_) j0 hle
          exact Fin.succ_le_succ_iff.mpr (hmono i' j' (Fin.succ_le_succ_iff.mp hj'))
      · intro i
        refine Fin.cases rfl (fun i' => hget i') i

private theorem bagListInterval_of_sublist {α : Type} [DecidableEq α] {v : α}
    {l₁ l₂ : List (Finset α)} (hsub : List.Sublist l₁ l₂) (hint : BagListInterval v l₂) :
    BagListInterval v l₁ := by
  obtain ⟨f, hmono, hget⟩ := sublist_order_emb hsub
  intro i j k hi hj hk hij hjk hvi hvk
  let fi := f ⟨i, hi⟩
  let fj := f ⟨j, hj⟩
  let fk := f ⟨k, hk⟩
  have h1 : l₁[i]'hi = l₂[fi.val]'fi.isLt := hget ⟨i, hi⟩
  have h2 : l₁[j]'hj = l₂[fj.val]'fj.isLt := hget ⟨j, hj⟩
  have h3 : l₁[k]'hk = l₂[fk.val]'fk.isLt := hget ⟨k, hk⟩
  rw [h1] at hvi
  rw [h3] at hvk
  rw [h2]
  have hij' : fi.val ≤ fj.val := hmono ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hjk' : fj.val ≤ fk.val := hmono ⟨j, hj⟩ ⟨k, hk⟩ hjk
  exact hint fi.val fj.val fk.val fi.isLt fj.isLt fk.isLt hij' hjk' hvi hvk

private theorem noAdjSubset_getElem_not_sub {α : Type} [DecidableEq α] :
    ∀ {l : List (Finset α)}, NoAdjSubset l →
      ∀ (i : Nat) (hi : i + 1 < l.length),
        ¬ (l[i]'(Nat.lt_of_succ_lt hi) ⊆ l[i + 1]'hi) ∧
        ¬ (l[i + 1]'hi ⊆ l[i]'(Nat.lt_of_succ_lt hi))
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | [_], _, _, hi => by simp at hi
  | b1 :: b2 :: bs, ⟨h12, h21, _⟩, 0, _ => ⟨h12, h21⟩
  | _ :: b2 :: bs, ⟨_, _, hrest⟩, i + 1, hi =>
      noAdjSubset_getElem_not_sub hrest i (Nat.lt_of_succ_lt_succ hi)

private theorem compressed_length_le_card {α : Type} [Fintype α] [DecidableEq α]
    (hne_α : 1 ≤ Fintype.card α) {l : List (Finset α)} (_hl : l ≠ [])
    (hnoadj : NoAdjSubset l) (hint : ∀ v : α, BagListInterval v l) :
    l.length ≤ Fintype.card α := by
  by_cases h1 : l.length ≤ 1
  · exact Nat.le_trans h1 hne_α
  · have h2 : 2 ≤ l.length := by omega
    let D (i : Fin l.length) : Finset α :=
      if hi0 : i.val = 0 then l[0]'(by omega)
      else (l[i.val]'i.isLt) \ (l[i.val - 1]'(by omega))
    have hD_pos : ∀ i : Fin l.length, 1 ≤ (D i).card := by
      intro i
      rw [Nat.succ_le_iff, Finset.card_pos]
      by_cases hi0 : i.val = 0
      · dsimp only [D]
        rw [dite_eq_left hi0]
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hns := (noAdjSubset_getElem_not_sub hnoadj 0 h2).1
        rw [hemp] at hns
        exact hns (Finset.empty_subset _)
      · dsimp only [D]
        rw [dite_eq_right hi0, Finset.sdiff_nonempty]
        have hm1 : i.val - 1 + 1 = i.val := by omega
        have hlt : i.val - 1 + 1 < l.length := hm1 ▸ i.isLt
        have hns := (noAdjSubset_getElem_not_sub hnoadj (i.val - 1) hlt).2
        intro hsub
        apply hns
        have heq_i : l[i.val - 1 + 1]'hlt = l[i.val]'i.isLt :=
          getElem_eq_of_idx_eq l hlt i.isLt hm1
        rw [heq_i]
        exact hsub
    have hD_disj : ((Finset.univ : Finset (Fin l.length)) : Set (Fin l.length)).PairwiseDisjoint D := by
      have helper : ∀ (a b : Fin l.length), a.val < b.val → Disjoint (D a) (D b) := by
        intro a b hab
        rw [Finset.disjoint_left]
        intro v hva hvb
        have hb0 : b.val ≠ 0 := by omega
        have hva_mem : v ∈ l[a.val]'a.isLt := by
          by_cases ha0 : a.val = 0
          · dsimp only [D] at hva
            rw [dite_eq_left ha0] at hva
            have hget : l[0]'(by omega) = l[a.val]'a.isLt :=
              getElem_eq_of_idx_eq l (by omega) a.isLt ha0.symm
            exact hget ▸ hva
          · dsimp only [D] at hva
            rw [dite_eq_right ha0, Finset.mem_sdiff] at hva
            exact hva.1
        dsimp only [D] at hvb
        rw [dite_eq_right hb0, Finset.mem_sdiff] at hvb
        have hprev := hint v a.val (b.val - 1) b.val a.isLt (by omega) b.isLt
          (by omega) (by omega) hva_mem hvb.1
        exact hvb.2 hprev
      intro a _ b _ hab
      rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hlt
      · exact helper a b hlt
      · exact (helper b a hlt).symm
    calc l.length
        = ∑ _i : Fin l.length, 1 := by simp
      _ ≤ ∑ i : Fin l.length, (D i).card := Finset.sum_le_sum fun i _ => hD_pos i
      _ = (Finset.univ.biUnion D).card := (Finset.card_biUnion hD_disj).symm
      _ ≤ Fintype.card α := Finset.card_le_univ _

end PNP.BCC25BoundedTreewidthAndPathwidthCore.RootedBagTree

namespace PNP.BCC25MonotoneDepthHierarchyTheorem

open scoped BigOperators
open PNP.MonotoneAlgebraicCore
open PNP.MonotoneHomomorphismHierarchyCore
open PNP.KPRHomomorphismSeparationsCore
open PNP.BCC25BoundedTreewidthAndPathwidthCore
open PNP.BCC25MonotoneBoundedDepthHomCore
open PNP.BCC25MonotoneParseTreeExtractionCore

/-- Constructively compress any valid path decomposition of nonempty `G` (`1 ≤ G.numV`) to
length `≤ min T.height G.numV` without increasing width. -/
theorem compress_validPathDecomp {G : PatternGraph} (hne : 1 ≤ G.numV)
    {T : RootedBagTree (Fin G.numV)} (hT : IsValidPathDecomp G T) :
    ∃ T' : RootedBagTree (Fin G.numV),
      IsValidPathDecomp G T' ∧
      T'.height ≤ T.height ∧
      T'.height ≤ G.numV ∧
      T'.width ≤ T.width := by
  let l := T.toBagList
  let l' := RootedBagTree.compressBagList l
  have hl_ne : l ≠ [] := T.toBagList_ne_nil
  have hl'_ne : l' ≠ [] := RootedBagTree.compressBagList_ne_nil hl_ne
  have hsub : List.Sublist l' l := RootedBagTree.compressBagList_sublist l
  let T' := RootedBagTree.ofBagList l'
  have hpath' : T'.IsPath := RootedBagTree.ofBagList_isPath l'
  have hcovV' : ∀ v : Fin G.numV, v ∈ T'.cone := by
    intro v
    obtain ⟨x, hx, hvx⟩ := (RootedBagTree.toBagList_cone_iff_of_isPath v hT.2).mp (hT.1.1 v)
    obtain ⟨y, hy, hvy⟩ := RootedBagTree.compressBagList_covers l {v}
      ⟨x, hx, Finset.singleton_subset_iff.mpr hvx⟩
    exact (RootedBagTree.ofBagList_cone_mem_iff v hl'_ne).mpr
      ⟨y, hy, Finset.singleton_subset_iff.mp hvy⟩
  have hcovE' : ∀ e : Fin G.edges.length,
      T'.CoversPair ⟨(G.edges[e]).1, (G.wf _ (List.getElem_mem e.isLt)).1⟩
        ⟨(G.edges[e]).2, (G.wf _ (List.getElem_mem e.isLt)).2.1⟩ := by
    intro e
    let u : Fin G.numV := ⟨(G.edges[e]).1, (G.wf _ (List.getElem_mem e.isLt)).1⟩
    let w : Fin G.numV := ⟨(G.edges[e]).2, (G.wf _ (List.getElem_mem e.isLt)).2.1⟩
    obtain ⟨x, hx, huw⟩ :=
      (RootedBagTree.toBagList_coversPair_iff_of_isPath u w hT.2).mp (hT.1.2.1 e)
    have hsub_x : ({u, w} : Finset (Fin G.numV)) ⊆ x := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact huw.1
      · exact huw.2
    obtain ⟨y, hy, hyuw⟩ := RootedBagTree.compressBagList_covers l {u, w} ⟨x, hx, hsub_x⟩
    exact (RootedBagTree.ofBagList_coversPair_iff u w hl'_ne).mpr
      ⟨y, hy, hyuw (Finset.mem_insert_self u {w}),
       hyuw (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))⟩
  have hint' : ∀ v : Fin G.numV, RootedBagTree.BagListInterval v l' :=
    fun v => RootedBagTree.bagListInterval_of_sublist hsub
      (RootedBagTree.toBagList_interval_of_isPath v hT.2 (hT.1.2.2 v))
  have hconn' : ∀ v : Fin G.numV, T'.IsConnectedFor v :=
    fun v => RootedBagTree.ofBagList_isConnectedFor_of_interval v hl'_ne (hint' v)
  have hh_eq : T'.height = l'.length := RootedBagTree.ofBagList_height hl'_ne
  have hh_T : l.length = T.height := RootedBagTree.toBagList_length_of_isPath hT.2
  have hh_le1 : T'.height ≤ T.height := by
    rw [hh_eq, ← hh_T]; exact hsub.length_le
  have hh_le2 : T'.height ≤ G.numV := by
    rw [hh_eq]
    have hc := RootedBagTree.compressed_length_le_card (α := Fin G.numV)
      (by simpa using hne) hl'_ne (RootedBagTree.compressBagList_noAdjSubset l) hint'
    simpa using hc
  have hbag_le : T'.maxBagSize ≤ T.maxBagSize :=
    RootedBagTree.ofBagList_maxBagSize_le T.maxBagSize fun b hb =>
      RootedBagTree.toBagList_card_le_of_isPath hT.2 b (hsub.subset hb)
  exact ⟨T', ⟨⟨hcovV', hcovE', hconn'⟩, hpath'⟩, hh_le1, hh_le2,
    Nat.sub_le_sub_right hbag_le 1⟩

/-- **Pathwidth Stabilization at `|V(G)|` (`pwDelta_eq_of_ge_numV`):**
for every nonempty `G : PatternGraph` (`1 ≤ G.numV`) and `G.numV ≤ Δ`,
`pw_Δ(G) = pw_{|V(G)|}(G)`. -/
theorem pwDelta_eq_of_ge_numV (G : PatternGraph) (hne : 1 ≤ G.numV) {Δ : Nat} (hΔ : G.numV ≤ Δ) :
    pwDelta G Δ = pwDelta G G.numV := by
  apply Nat.le_antisymm
  · exact pwDelta_anti G hne hΔ
  · obtain ⟨T, hT, _, hw⟩ := exists_optimal_pathDecomp G (Nat.le_trans hne hΔ)
    obtain ⟨T', hT', _, hh', hw'⟩ := compress_validPathDecomp hne hT
    exact (pwDelta_le_iff hne).mpr ⟨T', hT', hh', hw ▸ hw'⟩

/-- **Pruned Pathwidth Stabilization at `|E(G)|` (`ppwDelta_eq_of_ge_edges`):**
for every `G : PatternGraph` with `1 ≤ G.edges.length` and `G.edges.length ≤ Δ`,
`ppw_Δ(G) = ppw_{|E(G)|}(G)` (explaining why `ppw_Δ(G)` is independent of `Δ` once `Δ ≥ |E(G)|`). -/
theorem ppwDelta_eq_of_ge_edges (G : PatternGraph) (hE : 1 ≤ G.edges.length)
    {Δ : Nat} (hΔ : G.edges.length ≤ Δ) :
    ppwDelta G Δ = ppwDelta G G.edges.length := by
  unfold ppwDelta
  let P := pruneDegLeOne G
  have hP_le : P.numV ≤ G.edges.length := by
    rw [pruneDegLeOne_numV_eq_coreVertSet_card]
    exact coreVertSet_card_le_edges G
  by_cases hP_pos : 1 ≤ P.numV
  · rw [pwDelta_eq_of_ge_numV P hP_pos (Nat.le_trans hP_le hΔ),
      pwDelta_eq_of_ge_numV P hP_pos hP_le]
  · have hP0 : P.numV = 0 := by omega
    have h0 : ∀ k : Nat, 1 ≤ k → pwDelta P k = 0 := by
      intro k hk
      apply Nat.eq_zero_of_le_zero
      have := hasPathDecompAtLength_numV_sub_one P hk
      rw [hP0] at this
      exact (pwDelta_le_iff hk).mpr this
    rw [h0 Δ (Nat.le_trans hE hΔ), h0 G.edges.length hE]


mutual
  /-- Predicate stating that `S` is contained in at least one bag of `T`. -/
  def ContainsCliqueBag {α : Type} [DecidableEq α] (S : Finset α) : RootedBagTree α → Prop
    | .node b cs => S ⊆ b ∨ ListContainsCliqueBag S cs

  /-- Disjunction of `ContainsCliqueBag S` across a list of `RootedBagTree`s. -/
  def ListContainsCliqueBag {α : Type} [DecidableEq α] (S : Finset α) :
      List (RootedBagTree α) → Prop
    | [] => False
    | c :: cs => ContainsCliqueBag S c ∨ ListContainsCliqueBag S cs
end

private theorem listContainsCliqueBag_iff {α : Type} [DecidableEq α] {S : Finset α}
    {cs : List (RootedBagTree α)} :
    ListContainsCliqueBag S cs ↔ ∃ c ∈ cs, ContainsCliqueBag S c := by
  induction cs with
  | nil => simp [ListContainsCliqueBag]
  | cons c cs ih => simp only [ListContainsCliqueBag, ih, List.mem_cons, exists_eq_or_imp]

/-- **Helly Clique-Containment Lemma on `RootedBagTree` (`clique_contained_in_some_bag`):**
if every vertex of `S` lies in `T.cone`, every distinct pair `u ≠ w` in `S` satisfies
`T.CoversPair u w`, and `T.IsConnectedFor v` holds for all `v ∈ S`, then some bag of `T`
contains all of `S`. -/
theorem clique_contained_in_some_bag {α : Type} [DecidableEq α] (S : Finset α) :
    ∀ {T : RootedBagTree α},
      S ⊆ T.cone →
      (∀ u ∈ S, ∀ w ∈ S, u ≠ w → T.CoversPair u w) →
      (∀ v ∈ S, T.IsConnectedFor v) →
      ContainsCliqueBag S T
  | .node b cs, hcone, hcov, hconn => by
      by_cases hsub : S ⊆ b
      · exact Or.inl hsub
      · obtain ⟨u, huS, hub⟩ := Finset.not_subset.mp hsub
        have hu_cone : u ∈ (RootedBagTree.node b cs).cone := hcone huS
        simp only [RootedBagTree.cone, Finset.mem_union, hub, false_or,
          RootedBagTree.mem_listCone_iff] at hu_cone
        obtain ⟨c, hc_mem, hu_c⟩ := hu_cone
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc_mem
        let ck := cs[k]'hk
        have hS_ck : S ⊆ ck.cone := by
          intro w hwS
          by_cases hwu : w = u
          · subst hwu; exact hu_c
          · have hcp := hcov u huS w hwS (Ne.symm hwu)
            dsimp only [RootedBagTree.CoversPair] at hcp
            rcases hcp with ⟨hub', _⟩ | hcs
            · exact absurd hub' hub
            · obtain ⟨c', hc'_m, hcp'⟩ := RootedBagTree.listCoversPair_iff.mp hcs
              obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hc'_m
              have hm' := RootedBagTree.coversPair_mem_cone hcp'
              have hkeq : k = k' := by
                by_contra hne
                exact hub ((hconn u huS).2.2 k k' hk hk' hne hu_c hm'.1)
              subst hkeq
              exact hm'.2
        have hcov_ck : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ck.CoversPair x y := by
          intro x hxS y hyS hxy
          by_cases hxb : x ∈ b
          · by_cases hyb : y ∈ b
            · have hxr : x ∈ ck.rootBag :=
                (hconn x hxS).2.1 ck (List.getElem_mem hk) hxb (hS_ck hxS)
              have hyr : y ∈ ck.rootBag :=
                (hconn y hyS).2.1 ck (List.getElem_mem hk) hyb (hS_ck hyS)
              cases hck : ck with
              | node cb ccs =>
                  rw [hck] at hxr hyr
                  exact Or.inl ⟨hxr, hyr⟩
            · have hcp := hcov x hxS y hyS hxy
              dsimp only [RootedBagTree.CoversPair] at hcp
              rcases hcp with ⟨_, hyb'⟩ | hcs
              · exact absurd hyb' hyb
              · obtain ⟨c', hc'_m, hcp'⟩ := RootedBagTree.listCoversPair_iff.mp hcs
                obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hc'_m
                have hm' := RootedBagTree.coversPair_mem_cone hcp'
                have hkeq : k = k' := by
                  by_contra hne
                  exact hyb ((hconn y hyS).2.2 k k' hk hk' hne (hS_ck hyS) hm'.2)
                subst hkeq
                exact hcp'
          · have hcp := hcov x hxS y hyS hxy
            dsimp only [RootedBagTree.CoversPair] at hcp
            rcases hcp with ⟨hxb', _⟩ | hcs
            · exact absurd hxb' hxb
            · obtain ⟨c', hc'_m, hcp'⟩ := RootedBagTree.listCoversPair_iff.mp hcs
              obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hc'_m
              have hm' := RootedBagTree.coversPair_mem_cone hcp'
              have hkeq : k = k' := by
                by_contra hne
                exact hxb ((hconn x hxS).2.2 k k' hk hk' hne (hS_ck hxS) hm'.1)
              subst hkeq
              exact hcp'
        have hconn_ck : ∀ v ∈ S, ck.IsConnectedFor v := fun v hvS =>
          (RootedBagTree.listIsConnectedFor_iff.mp (hconn v hvS).1) ck (List.getElem_mem hk)
        exact Or.inr (listContainsCliqueBag_iff.mpr
          ⟨ck, List.getElem_mem hk, clique_contained_in_some_bag S hS_ck hcov_ck hconn_ck⟩)

/-! ## Section 4: Monotone ABP Length-`Δ` vs `Δ + 1` & Skew-Depth-`Δ` vs `Δ + 1` Separations -/

section ABPLengthHierarchy

private theorem colSubEval_const (H : PatternGraph) (n k : Nat) :
    colSubEval H n (fun _ => k) = n ^ H.numV * k ^ H.edges.length := by
  simp [colSubEval, Finset.prod_const, Finset.sum_const, Fintype.card_fun, Fintype.card_fin]

private theorem homEval_const (H : PatternGraph) (n k : Nat) :
    homEval H n (fun _ => k) = n ^ H.numV * k ^ H.edges.length := by
  simp [homEval, Finset.prod_const, Finset.sum_const, Fintype.card_fun, Fintype.card_fin]

private theorem list_sum_map_mul_two {α : Type} (f : α → Nat) :
    ∀ l : List α, (l.map fun a => f a * 2).sum = (l.map f).sum * 2
  | [] => rfl
  | a :: tl => by
      simp only [List.map_cons, List.sum_cons, list_sum_map_mul_two f tl]
      ring

private theorem linearForm_eval_const_two {N : Nat} (L : MonoLinearForm N) :
    L.eval (fun _ => (2 : Nat)) ≤ L.eval (fun _ => (1 : Nat)) * 2 := by
  dsimp only [MonoLinearForm.eval]
  simp only [Nat.cast_id]
  rw [list_sum_map_mul_two Prod.fst L.varTerms]
  have h1 : (L.varTerms.map fun p : Nat × Fin N => p.1 * 1) = L.varTerms.map Prod.fst := by
    induction L.varTerms with
    | nil => rfl
    | cons _ tl ih => simp [ih]
  rw [h1]
  omega

private theorem list_sum_le_sum_mul_mem {α : Type} (f g : α → Nat) (M : Nat) :
    ∀ (l : List α), (∀ a ∈ l, f a ≤ g a * M) → (l.map f).sum ≤ (l.map g).sum * M
  | [], _ => Nat.zero_le _
  | a :: tl, h => by
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add (h a List.mem_cons_self)
        (list_sum_le_sum_mul_mem f g M tl fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem linearMonoABP_evalLayer_const_two {N : Nat} (A : LinearMonoABP N) :
    ∀ (t : Nat) (ht : t ≤ A.len) (v : Nat),
      A.evalLayer (fun _ => (2 : Nat)) t ht v ≤
        A.evalLayer (fun _ => (1 : Nat)) t ht v * 2 ^ t
  | 0, _, v => by simp [LinearMonoABP.evalLayer]
  | t + 1, ht, v => by
      dsimp only [LinearMonoABP.evalLayer]
      refine list_sum_le_sum_mul_mem _ _ (2 ^ (t + 1)) (A.layerEdges ⟨t, ht⟩) fun e _ => ?_
      by_cases hev : e.v = v
      · rw [ite_eq_left hev, ite_eq_left hev]
        have ih := linearMonoABP_evalLayer_const_two A t (Nat.le_of_lt ht) e.u
        have hlbl := linearForm_eval_const_two e.label
        calc A.evalLayer (fun _ => 2) t (Nat.le_of_lt ht) e.u * e.label.eval (fun _ => 2)
            ≤ (A.evalLayer (fun _ => 1) t (Nat.le_of_lt ht) e.u * 2 ^ t) *
                (e.label.eval (fun _ => 1) * 2) := Nat.mul_le_mul ih hlbl
          _ = (A.evalLayer (fun _ => 1) t (Nat.le_of_lt ht) e.u *
                e.label.eval (fun _ => 1)) * 2 ^ (t + 1) := by rw [pow_succ]; ring
      · rw [ite_eq_right hev, ite_eq_right hev]
        exact Nat.zero_le _

private theorem linearMonoABP_eval_const_two {N : Nat} (A : LinearMonoABP N) :
    A.eval (fun _ => (2 : Nat)) ≤ A.eval (fun _ => (1 : Nat)) * 2 ^ A.len :=
  linearMonoABP_evalLayer_const_two A A.len le_rfl 0

private theorem monoABPLabel_eval_const_two {N : Nat} (lbl : MonoABPLabel N) :
    lbl.eval (fun _ => (2 : Nat)) ≤ lbl.eval (fun _ => (1 : Nat)) * 2 := by
  cases lbl with
  | constNat c => simp [MonoABPLabel.eval]; omega
  | var _ => simp [MonoABPLabel.eval]
  | scaleVar c _ => simp [MonoABPLabel.eval]

private theorem le_list_foldr_max :
    ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.foldr max 0
  | [], _, h => nomatch h
  | _ :: tl, _, h => by
      rcases List.mem_cons.mp h with rfl | htl
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_list_foldr_max htl) (Nat.le_max_right _ _)

private theorem monoABPEvalVert_const_two {N : Nat} (edges : List (MonoABPEdge N)) :
    ∀ v : Nat,
      monoABPEvalVert edges (fun _ => (2 : Nat)) v ≤
        monoABPEvalVert edges (fun _ => (1 : Nat)) v * 2 ^ (monoABPVertWalkLen edges v) := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
      cases v with
      | zero => simp [monoABPEvalVert, monoABPVertWalkLen]
      | succ v' =>
          unfold monoABPEvalVert
          refine list_sum_le_sum_mul_mem _ _ (2 ^ monoABPVertWalkLen edges (v' + 1)) edges
            fun e he => ?_
          by_cases hc : e.v = v' + 1 ∧ e.u < v' + 1
          · rw [ite_eq_left hc, ite_eq_left hc]
            have ihu := ih e.u hc.2
            have hlbl := monoABPLabel_eval_const_two e.label
            have hw_le : 1 + monoABPVertWalkLen edges e.u ≤ monoABPVertWalkLen edges (v' + 1) := by
              conv_rhs => unfold monoABPVertWalkLen
              refine le_list_foldr_max ?_
              have hmem := List.mem_map_of_mem
                (f := fun e' : MonoABPEdge N =>
                  if e'.v = v' + 1 ∧ e'.u < v' + 1 then
                    1 + monoABPVertWalkLen edges e'.u
                  else 0) he
              rwa [ite_eq_left hc] at hmem
            have hpow_le : 2 ^ (monoABPVertWalkLen edges e.u + 1) ≤
                2 ^ monoABPVertWalkLen edges (v' + 1) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            calc monoABPEvalVert edges (fun _ => 2) e.u * e.label.eval (fun _ => 2)
                ≤ (monoABPEvalVert edges (fun _ => 1) e.u *
                    2 ^ monoABPVertWalkLen edges e.u) *
                    (e.label.eval (fun _ => 1) * 2) := Nat.mul_le_mul ihu hlbl
              _ = (monoABPEvalVert edges (fun _ => 1) e.u * e.label.eval (fun _ => 1)) *
                    2 ^ (monoABPVertWalkLen edges e.u + 1) := by rw [pow_succ]; ring
              _ ≤ (monoABPEvalVert edges (fun _ => 1) e.u * e.label.eval (fun _ => 1)) *
                    2 ^ monoABPVertWalkLen edges (v' + 1) := Nat.mul_le_mul_left _ hpow_le
          · rw [ite_eq_right hc, ite_eq_right hc]
            exact Nat.zero_le _

private theorem monoABP_eval_const_two {N : Nat} (A : MonoABP N) :
    A.eval (fun _ => (2 : Nat)) ≤ A.eval (fun _ => (1 : Nat)) * 2 ^ (monoABPMaxWalkLen A) := by
  dsimp only [MonoABP.eval]
  have h1 := monoABPEvalVert_const_two A.edges (A.numVerts - 1)
  have hlt : A.numVerts - 1 < A.numVerts := by have := A.hV; omega
  have hw : monoABPVertWalkLen A.edges (A.numVerts - 1) ≤ monoABPMaxWalkLen A := by
    dsimp only [monoABPMaxWalkLen]
    exact le_list_foldr_max (List.mem_map_of_mem (List.mem_range.mpr hlt))
  exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hw))

/-- **Exact Monotone ABP Degree-Threshold Lower Bound (`abp_len_ge_edges_of_computes`):**
for every `H : PatternGraph` and `0 < n`, any `LinearMonoABP` computing `ColSub_{H, n}` or
`Hom_{H, n}` over `Nat` has `H.edges.length ≤ A.len`, and any `MonoABP` computing `ColSub_{H, n}`
or `Hom_{H, n}` over `Nat` has `H.edges.length ≤ monoABPMaxWalkLen A`. -/
theorem abp_len_ge_edges_of_computes (H : PatternGraph) {n : Nat} (hn : 0 < n) :
    (∀ A : LinearMonoABP (lhomNumVars H n),
      (∀ x : Fin (lhomNumVars H n) → Nat, A.eval x = colSubEval H n x) →
      H.edges.length ≤ A.len) ∧
    (∀ A : LinearMonoABP (homNumVars n),
      (∀ y : Fin (homNumVars n) → Nat, A.eval y = homEval H n y) →
      H.edges.length ≤ A.len) ∧
    (∀ A : MonoABP (lhomNumVars H n),
      (∀ x : Fin (lhomNumVars H n) → Nat, A.eval x = colSubEval H n x) →
      H.edges.length ≤ monoABPMaxWalkLen A) ∧
    (∀ A : MonoABP (homNumVars n),
      (∀ y : Fin (homNumVars n) → Nat, A.eval y = homEval H n y) →
      H.edges.length ≤ monoABPMaxWalkLen A) := by
  have hn_pow : 0 < n ^ H.numV := Nat.pow_pos hn
  have cancel_two : ∀ L : Nat,
      n ^ H.numV * 2 ^ H.edges.length ≤ n ^ H.numV * 2 ^ L → H.edges.length ≤ L := by
    intro L hle
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_mul_le_mul_left hle hn_pow)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hev
    have h2 := linearMonoABP_eval_const_two A
    rw [hev (fun _ => 2), hev (fun _ => 1), colSubEval_const, colSubEval_const, one_pow,
      mul_one] at h2
    exact cancel_two A.len h2
  · intro A hev
    have h2 := linearMonoABP_eval_const_two A
    rw [hev (fun _ => 2), hev (fun _ => 1), homEval_const, homEval_const, one_pow,
      mul_one] at h2
    exact cancel_two A.len h2
  · intro A hev
    have h2 := monoABP_eval_const_two A
    rw [hev (fun _ => 2), hev (fun _ => 1), colSubEval_const, colSubEval_const, one_pow,
      mul_one] at h2
    exact cancel_two (monoABPMaxWalkLen A) h2
  · intro A hev
    have h2 := monoABP_eval_const_two A
    rw [hev (fun _ => 2), hev (fun _ => 1), homEval_const, homEval_const, one_pow,
      mul_one] at h2
    exact cancel_two (monoABPMaxWalkLen A) h2

/-- Pruning never increases bounded-depth treewidth or bounded-length pathwidth (`1 ≤ Δ`). -/
theorem ptwDelta_and_ppwDelta_le (G : PatternGraph) {Δ : Nat} (hΔ : 1 ≤ Δ) :
    ptwDelta G Δ ≤ twDelta G Δ ∧ ppwDelta G Δ ≤ pwDelta G Δ := by
  let keep : Nat → Bool := fun v => decide (2 ≤ patternDegree G v)
  let eqv := inducedVertEquiv G keep
  let emb : Fin (pruneDegLeOne G).numV → Fin G.numV := fun i => (eqv i).1
  have hinj : Function.Injective emb := fun i j h => eqv.injective (Subtype.ext h)
  have restrict_valid : ∀ (T : RootedBagTree (Fin G.numV)), IsValidTreeDecomp G T →
      IsValidTreeDecomp (pruneDegLeOne G) (T.pullback emb) ∧
      (T.pullback emb).height = T.height ∧
      (T.pullback emb).width ≤ T.width ∧
      (T.IsPath → (T.pullback emb).IsPath) := by
    intro T hT
    refine pullback_validTreeDecomp emb hinj T (fun u => hT.1 (emb u)) ?_
      (fun u => hT.2.2 (emb u))
    intro e
    let P := pruneDegLeOne G
    let i : Fin P.numV := ⟨(P.edges[e]).1, (P.wf _ (List.getElem_mem e.isLt)).1⟩
    let j : Fin P.numV := ⟨(P.edges[e]).2, (P.wf _ (List.getElem_mem e.isLt)).2.1⟩
    have hadj_p : patternAdj P i j := Or.inl (List.getElem_mem e.isLt)
    have hadj_G : patternAdj G (emb i) (emb j) :=
      (inducedVertEquiv_adj_iff G keep i j).mp hadj_p
    rcases hadj_G with h1 | h2
    · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h1
      let ek : Fin G.edges.length := ⟨k, hk⟩
      have hcov := hT.2.1 ek
      have he1 : (⟨(G.edges[ek]).1, (G.wf _ (List.getElem_mem ek.isLt)).1⟩ : Fin G.numV) = emb i :=
        Fin.ext (congrArg Prod.fst heq)
      have he2 : (⟨(G.edges[ek]).2, (G.wf _ (List.getElem_mem ek.isLt)).2.1⟩ : Fin G.numV) = emb j :=
        Fin.ext (congrArg Prod.snd heq)
      rw [he1, he2] at hcov
      exact hcov
    · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h2
      let ek : Fin G.edges.length := ⟨k, hk⟩
      have hcov := hT.2.1 ek
      have he1 : (⟨(G.edges[ek]).1, (G.wf _ (List.getElem_mem ek.isLt)).1⟩ : Fin G.numV) = emb j :=
        Fin.ext (congrArg Prod.fst heq)
      have he2 : (⟨(G.edges[ek]).2, (G.wf _ (List.getElem_mem ek.isLt)).2.1⟩ : Fin G.numV) = emb i :=
        Fin.ext (congrArg Prod.snd heq)
      rw [he1, he2] at hcov
      exact coversPair_symm hcov
  constructor
  · obtain ⟨T, hT, hh, hw⟩ := exists_optimal_treeDecomp G hΔ
    obtain ⟨hv', hh', hw', _⟩ := restrict_valid T hT
    exact (twDelta_le_iff hΔ).mpr ⟨T.pullback emb, hv', hh'.symm ▸ hh, hw ▸ hw'⟩
  · obtain ⟨T, ⟨hT, hp⟩, hh, hw⟩ := exists_optimal_pathDecomp G hΔ
    obtain ⟨hv', hh', hw', hp'⟩ := restrict_valid T hT
    exact (pwDelta_le_iff hΔ).mpr ⟨T.pullback emb, ⟨hv', hp' hp⟩, hh'.symm ▸ hh, hw ▸ hw'⟩

private theorem patternPath_pwDelta_le_one (Δ : Nat) :
    pwDelta (patternPath (Δ + 2)) (Δ + 1) ≤ 1 ∧
    ppwDelta (patternPath (Δ + 2)) (Δ + 1) ≤ 1 := by
  let P := patternPath (Δ + 2)
  have hV : P.numV = Δ + 2 := rfl
  let mkBag (i : Fin (Δ + 1)) : Finset (Fin P.numV) :=
    {⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩}
  let bags : List (Finset (Fin P.numV)) := (List.finRange (Δ + 1)).map mkBag
  have hlen : bags.length = Δ + 1 := by simp [bags]
  have hne : bags ≠ [] := by intro h; have := congrArg List.length h; simp [hlen] at this
  have hmem_bag : ∀ (i : Nat) (hi : i < bags.length) (v : Fin P.numV),
      v ∈ bags[i]'hi ↔ v.val = i ∨ v.val = i + 1 := by
    intro i hi v
    have hi' : i < Δ + 1 := hlen ▸ hi
    have hget : bags[i]'hi = mkBag ⟨i, hi'⟩ := by
      simp [bags, List.getElem_map, List.getElem_finRange]
    rw [hget]
    simp only [mkBag, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  let T := RootedBagTree.ofBagList bags
  have hvalid : IsValidPathDecomp P T := by
    refine ⟨⟨?_, ?_, ?_⟩, RootedBagTree.ofBagList_isPath bags⟩
    · intro v
      rw [RootedBagTree.ofBagList_cone_mem_iff v hne]
      by_cases hv0 : v.val = 0
      · have h0 : 0 < bags.length := by omega
        refine ⟨bags[0]'h0, List.getElem_mem h0, (hmem_bag 0 h0 v).mpr (Or.inl hv0)⟩
      · have hk : v.val - 1 < bags.length := by have := v.isLt; omega
        refine ⟨bags[v.val - 1]'hk, List.getElem_mem hk,
          (hmem_bag (v.val - 1) hk v).mpr (Or.inr (by omega))⟩
    · intro e
      rw [RootedBagTree.ofBagList_coversPair_iff _ _ hne]
      have he_len : P.edges.length = Δ + 1 := by simp [P, patternPath]
      have he_lt : e.val < bags.length := by omega
      have hedge : P.edges[e.val]'e.isLt = (e.val, e.val + 1) := by
        simp [P, patternPath, List.getElem_map, List.getElem_range]
      refine ⟨bags[e.val]'he_lt, List.getElem_mem he_lt, ?_, ?_⟩
      · rw [hmem_bag e.val he_lt]; left; exact congrArg Prod.fst hedge
      · rw [hmem_bag e.val he_lt]; right; exact congrArg Prod.snd hedge
    · intro v
      refine RootedBagTree.ofBagList_isConnectedFor_of_interval v hne ?_
      intro i j k hi hj hk hij hjk hvi hvk
      rw [hmem_bag i hi v] at hvi
      rw [hmem_bag k hk v] at hvk
      rw [hmem_bag j hj v]
      omega
  have hh : T.height ≤ Δ + 1 := by
    rw [RootedBagTree.ofBagList_height hne, hlen]
  have hbag2 : T.maxBagSize ≤ 2 := by
    refine RootedBagTree.ofBagList_maxBagSize_le 2 fun b hb => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    exact Nat.le_trans (Finset.card_insert_le _ _) (by simp)
  have hpw : pwDelta P (Δ + 1) ≤ 1 :=
    (pwDelta_le_iff (Nat.succ_pos Δ)).mpr ⟨T, hvalid, hh, by dsimp [RootedBagTree.width]; omega⟩
  exact ⟨hpw, Nat.le_trans (ptwDelta_and_ppwDelta_le P (Nat.succ_pos Δ)).2 hpw⟩

/-- **Monotone ABP Length-`Δ` vs `Δ + 1` Hierarchy Separation on `patternPath (Δ + 2)`
(`bcc25_abp_length_hierarchy_separation`):**
for every `Δ : Nat` and `0 < n`, `P := patternPath (Δ + 2)` (`|V(P)| = Δ + 2`, `|E(P)| = Δ + 1`)
separates length-`(Δ + 1)` monotone ABPs from all length-`≤ Δ` `LinearMonoABP`s and all
walk-length-`≤ Δ` `MonoABP`s on both `ColSub_{P, n}` and `Hom_{P, n}`:
1. **Length-`(Δ + 1)` `O(Δ n^2)` Upper Bound:** both `ColSub_{P, n}` and `Hom_{P, n}` are computed
   by length-`(Δ + 1)` `LinearMonoABP`s of `numEdges ≤ (Δ + 1) * n ^ 2` and
   `size ≤ (2 * Δ + 3) * n ^ 2`;
2. **Length-`≤ Δ` Impossibility:** no `LinearMonoABP` of `len ≤ Δ` and no `MonoABP` of
   `monoABPMaxWalkLen ≤ Δ` computes either `ColSub_{P, n}` or `Hom_{P, n}` over `Nat`. -/
theorem bcc25_abp_length_hierarchy_separation {S : Type*} [CommSemiring S]
    (Δ : Nat) {n : Nat} (hn : 0 < n) :
    let P := patternPath (Δ + 2)
    (∃ Acol : LinearMonoABP (lhomNumVars P n),
      Acol.len = Δ + 1 ∧
      Acol.numEdges ≤ (Δ + 1) * n ^ 2 ∧
      Acol.size ≤ (2 * Δ + 3) * n ^ 2 ∧
      ∀ x : Fin (lhomNumVars P n) → S, Acol.eval x = colSubEval P n x) ∧
    (∃ Ahom : LinearMonoABP (homNumVars n),
      Ahom.len = Δ + 1 ∧
      Ahom.numEdges ≤ (Δ + 1) * n ^ 2 ∧
      Ahom.size ≤ (2 * Δ + 3) * n ^ 2 ∧
      ∀ y : Fin (homNumVars n) → S, Ahom.eval y = homEval P n y) ∧
    (∀ A : LinearMonoABP (lhomNumVars P n), A.len ≤ Δ →
      ¬ (∀ x : Fin (lhomNumVars P n) → Nat, A.eval x = colSubEval P n x)) ∧
    (∀ A : LinearMonoABP (homNumVars n), A.len ≤ Δ →
      ¬ (∀ y : Fin (homNumVars n) → Nat, A.eval y = homEval P n y)) ∧
    (∀ A : MonoABP (lhomNumVars P n), monoABPMaxWalkLen A ≤ Δ →
      ¬ (∀ x : Fin (lhomNumVars P n) → Nat, A.eval x = colSubEval P n x)) ∧
    (∀ A : MonoABP (homNumVars n), monoABPMaxWalkLen A ≤ Δ →
      ¬ (∀ y : Fin (homNumVars n) → Nat, A.eval y = homEval P n y)) := by
  dsimp only
  let P := patternPath (Δ + 2)
  have hE : P.edges.length = Δ + 1 := by simp [P, patternPath]
  have hppw : ppwDelta P (Δ + 1) ≤ 1 := (patternPath_pwDelta_le_one Δ).2
  have hpow : n ^ (ppwDelta P (Δ + 1) + 1) ≤ n ^ 2 :=
    Nat.pow_le_pow_right hn (by omega)
  obtain ⟨⟨Acol, hlen_c, hedg_c, hsz_c, hev_c⟩, ⟨Ahom, hlen_h, hedg_h, hsz_h, hev_h⟩⟩ :=
    bcc25_theorem2_abp_upper_bound (S := S) P (Nat.succ_pos Δ)
      (by omega : P.edges.length ≤ Δ + 1) hn
  obtain ⟨hlb1, hlb2, hlb3, hlb4⟩ := abp_len_ge_edges_of_computes P hn
  have h2d3 : 2 * (Δ + 1) + 1 = 2 * Δ + 3 := by omega
  refine ⟨⟨Acol, hlen_c, Nat.le_trans hedg_c (Nat.mul_le_mul_left _ hpow),
      by rw [← h2d3]; exact Nat.le_trans hsz_c (Nat.mul_le_mul_left _ hpow), hev_c⟩,
    ⟨Ahom, hlen_h, Nat.le_trans hedg_h (Nat.mul_le_mul_left _ hpow),
      by rw [← h2d3]; exact Nat.le_trans hsz_h (Nat.mul_le_mul_left _ hpow), hev_h⟩,
    ?_, ?_, ?_, ?_⟩
  · intro A hle hev; have := hlb1 A hev; omega
  · intro A hle hev; have := hlb2 A hev; omega
  · intro A hle hev; have := hlb3 A hev; omega
  · intro A hle hev; have := hlb4 A hev; omega

end ABPLengthHierarchy

section SkewDepthHierarchy

private theorem flatMap_pairs_nodup (N : Nat) :
    ∀ {l : List Nat}, l.Nodup →
      (l.flatMap fun u => (List.range N).map fun v => (u, v)).Nodup
  | [], _ => List.nodup_nil
  | u :: us, hnd => by
      obtain ⟨hu_notin, hus_nd⟩ := List.nodup_cons.mp hnd
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨?_, flatMap_pairs_nodup N hus_nd, ?_⟩
      · exact List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) List.nodup_range
      · intro p₁ hp₁ p₂ hp₂ heqp
        subst heqp
        obtain ⟨v₁, _, rfl⟩ := List.mem_map.mp hp₁
        obtain ⟨u₂, hu₂, hp₂'⟩ := List.mem_flatMap.mp hp₂
        obtain ⟨v₂, _, heq⟩ := List.mem_map.mp hp₂'
        have hu_eq : u₂ = u := (Prod.mk.inj heq).1
        exact hu_notin (hu_eq ▸ hu₂)

/-- Edge list of `numC` vertex-disjoint `d`-cliques on `{0, ..., numC * d - 1}`, where block
`c < numC` spans `{c * d, ..., c * d + d - 1}`. -/
def disjointCliquesEdges (numC d : Nat) : List (Nat × Nat) :=
  ((List.range (numC * d)).flatMap fun u =>
    (List.range (numC * d)).map fun v => (u, v)).filter fun p =>
    decide (p.1 < p.2 ∧ 0 < d ∧ p.1 / d = p.2 / d)

private theorem mem_disjointCliquesEdges_iff (numC d u v : Nat) :
    (u, v) ∈ disjointCliquesEdges numC d ↔
      u < numC * d ∧ v < numC * d ∧ u < v ∧ 0 < d ∧ u / d = v / d := by
  simp only [disjointCliquesEdges, List.mem_filter, List.mem_flatMap, List.mem_map,
    List.mem_range, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u', hu', v', hv', rfl, rfl⟩, hlt, hd, hdiv⟩
    exact ⟨hu', hv', hlt, hd, hdiv⟩
  · rintro ⟨hu, hv, hlt, hd, hdiv⟩
    exact ⟨⟨u, hu, v, hv, rfl, rfl⟩, hlt, hd, hdiv⟩

/-- Disjoint union `numC · K_d` of `numC` vertex-disjoint `d`-cliques on `numC * d` vertices. -/
def disjointCliques (numC d : Nat) : PatternGraph where
  numV := numC * d
  edges := disjointCliquesEdges numC d
  wf := by
    intro p hp
    rcases p with ⟨u, v⟩
    obtain ⟨hu, hv, hlt, _, _⟩ := (mem_disjointCliquesEdges_iff numC d u v).mp hp
    exact ⟨hu, hv, hlt⟩
  nodup := (flatMap_pairs_nodup (numC * d) List.nodup_range).filter _

/-- Vertex subset of the `c`-th `d`-clique `{c * d, ..., c * d + d - 1}` inside
`disjointCliques numC d`. -/
def cliqueBlock (numC d : Nat) (c : Fin numC) :
    Finset (Fin (disjointCliques numC d).numV) :=
  Finset.univ.filter fun v => v.val / d = c.val

private theorem cliqueBlock_disjoint {numC d : Nat} {c₁ c₂ : Fin numC} (hne : c₁ ≠ c₂) :
    Disjoint (cliqueBlock numC d c₁) (cliqueBlock numC d c₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  have h1 : v.val / d = c₁.val := (Finset.mem_filter.mp hv₁).2
  have h2 : v.val / d = c₂.val := (Finset.mem_filter.mp hv₂).2
  exact hne (Fin.ext (h1.symm.trans h2))

private theorem cliqueBlock_card (numC : Nat) {d : Nat} (hd : 0 < d) (c : Fin numC) :
    (cliqueBlock numC d c).card = d := by
  let emb (i : Fin d) : Fin (disjointCliques numC d).numV :=
    ⟨c.val * d + i.val, by
      change c.val * d + i.val < numC * d
      calc c.val * d + i.val < c.val * d + d := Nat.add_lt_add_left i.isLt _
        _ = (c.val + 1) * d := by ring
        _ ≤ numC * d := Nat.mul_le_mul_right d c.isLt⟩
  have hinj : Function.Injective emb := by
    intro i₁ i₂ h
    have hv := congrArg Fin.val h
    dsimp only [emb] at hv
    exact Fin.ext (by omega)
  have himg : (Finset.univ : Finset (Fin d)).image emb = cliqueBlock numC d c := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, cliqueBlock, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only [emb]
      have hdiv : (i.val + d * c.val) / d = i.val / d + c.val :=
        Nat.add_mul_div_left i.val c.val hd
      have hi0 : i.val / d = 0 := Nat.div_eq_of_lt i.isLt
      rw [show c.val * d + i.val = i.val + d * c.val by ring, hdiv, hi0, Nat.zero_add]
    · intro hdiv
      refine ⟨⟨v.val % d, Nat.mod_lt _ hd⟩, Fin.ext ?_⟩
      dsimp only [emb]
      have hdm := Nat.div_add_mod v.val d
      rw [hdiv] at hdm
      linarith
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private theorem cliqueBlock_adj {numC d : Nat} (hd : 0 < d) (c : Fin numC)
    {u w : Fin (disjointCliques numC d).numV}
    (hu : u ∈ cliqueBlock numC d c) (hw : w ∈ cliqueBlock numC d c) (hne : u ≠ w) :
    patternAdj (disjointCliques numC d) u w := by
  have hu_div : u.val / d = c.val := (Finset.mem_filter.mp hu).2
  have hw_div : w.val / d = c.val := (Finset.mem_filter.mp hw).2
  have hval_ne : u.val ≠ w.val := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
  · exact Or.inl ((mem_disjointCliquesEdges_iff numC d u.val w.val).mpr
      ⟨u.isLt, w.isLt, hlt, hd, hu_div.trans hw_div.symm⟩)
  · exact Or.inr ((mem_disjointCliquesEdges_iff numC d w.val u.val).mpr
      ⟨w.isLt, u.isLt, hgt, hd, hw_div.trans hu_div.symm⟩)

private theorem disjointCliques_coreVertSet_eq_univ (numC : Nat) {d : Nat} (hd3 : 3 ≤ d) :
    coreVertSet (disjointCliques numC d) = Finset.univ := by
  let G := disjointCliques numC d
  have hd : 0 < d := by omega
  ext v
  simp only [Finset.mem_univ, iff_true, coreVertSet, Finset.mem_filter, true_and]
  have hc_lt : v.val / d < numC :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact v.isLt)
  let c : Fin numC := ⟨v.val / d, hc_lt⟩
  have hv_mem : v ∈ cliqueBlock numC d c := Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
  have hcard_er : 1 < ((cliqueBlock numC d c).erase v).card := by
    rw [Finset.card_erase_of_mem hv_mem, cliqueBlock_card numC hd c]
    omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hu_ne⟩ := Finset.one_lt_card.mp hcard_er
  have hadj₁ : patternAdj G v u₁ :=
    cliqueBlock_adj hd c hv_mem (Finset.mem_of_mem_erase hu₁) (Ne.symm (Finset.ne_of_mem_erase hu₁))
  have hadj₂ : patternAdj G v u₂ :=
    cliqueBlock_adj hd c hv_mem (Finset.mem_of_mem_erase hu₂) (Ne.symm (Finset.ne_of_mem_erase hu₂))
  obtain ⟨_, e₁, hinc1v, hinc1u⟩ := patternAdj_iff_exists_edge.mp hadj₁
  obtain ⟨_, e₂, hinc2v, hinc2u⟩ := patternAdj_iff_exists_edge.mp hadj₂
  have he_ne : e₁ ≠ e₂ := by
    intro heq
    subst heq
    have hv_ne₁ : v.val ≠ u₁.val := fun h => (Finset.ne_of_mem_erase hu₁) (Fin.ext h.symm)
    have hv_ne₂ : v.val ≠ u₂.val := fun h => (Finset.ne_of_mem_erase hu₂) (Fin.ext h.symm)
    have h12 : u₁.val = u₂.val := by
      rcases hinc1v with h1v | h1v <;> rcases hinc1u with h1u | h1u <;>
        rcases hinc2u with h2u | h2u <;> omega
    exact hu_ne (Fin.ext h12)
  exact (two_le_degree_iff G v).mpr ⟨e₁, e₂, he_ne, hinc1v, hinc2v⟩

private theorem toBagList_of_containsCliqueBag {α : Type} [DecidableEq α] {S : Finset α} :
    ∀ {T : RootedBagTree α}, T.IsPath → ContainsCliqueBag S T → ∃ b ∈ T.toBagList, S ⊆ b
  | .node b [], _, h => by
      rcases h with hsub | hcs
      · exact ⟨b, List.mem_singleton_self b, hsub⟩
      · nomatch hcs
  | .node b [c], ⟨_, hc, _⟩, h => by
      rcases h with hsub | hcs
      · exact ⟨b, List.mem_cons_self, hsub⟩
      · rcases hcs with hsub_c | hnil
        · obtain ⟨x, hx, hsx⟩ := toBagList_of_containsCliqueBag hc hsub_c
          exact ⟨x, List.mem_cons_of_mem b hx, hsx⟩
        · nomatch hnil
  | .node _ (_ :: _ :: _), ⟨hlen, _⟩, _ => absurd hlen (by simp)

/-- **Exact `ppw_Δ` Phase Transition on `disjointCliques (Δ + 1) d`
(`disjointCliques_ppwDelta_phase_transition`):**
for all `3 ≤ d` and `1 ≤ Δ`, `G := disjointCliques (Δ + 1) d` satisfies
`ppwDelta G (Δ + 1) = d - 1` and `2 * d - 1 ≤ ppwDelta G Δ`. -/
theorem disjointCliques_ppwDelta_phase_transition {d Δ : Nat} (hd3 : 3 ≤ d) (hΔ : 1 ≤ Δ) :
    ppwDelta (disjointCliques (Δ + 1) d) (Δ + 1) = d - 1 ∧
    2 * d - 1 ≤ ppwDelta (disjointCliques (Δ + 1) d) Δ := by
  classical
  let G := disjointCliques (Δ + 1) d
  have hd : 0 < d := by omega
  have hcore_univ : coreVertSet G = Finset.univ := disjointCliques_coreVertSet_eq_univ (Δ + 1) hd3
  have hub : ppwDelta G (Δ + 1) ≤ d - 1 := by
    let bags : List (Finset (Fin G.numV)) :=
      (List.finRange (Δ + 1)).map (cliqueBlock (Δ + 1) d)
    have hlen : bags.length = Δ + 1 := by simp [bags]
    have hne : bags ≠ [] := by intro h; have := congrArg List.length h; simp [hlen] at this
    have hmem_bag : ∀ (i : Nat) (hi : i < bags.length) (v : Fin G.numV),
        v ∈ bags[i]'hi ↔ v.val / d = i := by
      intro i hi v
      have hi' : i < Δ + 1 := hlen ▸ hi
      have hget : bags[i]'hi = cliqueBlock (Δ + 1) d ⟨i, hi'⟩ := by
        simp [bags, List.getElem_map, List.getElem_finRange]
      rw [hget]
      simp [cliqueBlock]
    let T := RootedBagTree.ofBagList bags
    have hvalid : IsValidPathDecomp G T := by
      refine ⟨⟨?_, ?_, ?_⟩, RootedBagTree.ofBagList_isPath bags⟩
      · intro v
        rw [RootedBagTree.ofBagList_cone_mem_iff v hne]
        have hc : v.val / d < bags.length := by
          rw [hlen]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact v.isLt)
        exact ⟨bags[v.val / d]'hc, List.getElem_mem hc, (hmem_bag _ hc v).mpr rfl⟩
      · intro e
        rw [RootedBagTree.ofBagList_coversPair_iff _ _ hne]
        let p := G.edges[e.val]'e.isLt
        have hp : (p.1, p.2) ∈ disjointCliquesEdges (Δ + 1) d := List.getElem_mem e.isLt
        obtain ⟨hu_lt, _, _, _, hdiv⟩ := (mem_disjointCliquesEdges_iff (Δ + 1) d p.1 p.2).mp hp
        have hc : p.1 / d < bags.length := by
          rw [hlen]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hu_lt)
        refine ⟨bags[p.1 / d]'hc, List.getElem_mem hc, ?_, ?_⟩
        · rw [hmem_bag _ hc]; rfl
        · rw [hmem_bag _ hc]; exact hdiv.symm
      · intro v
        refine RootedBagTree.ofBagList_isConnectedFor_of_interval v hne ?_
        intro i j k hi hj hk hij hjk hvi hvk
        rw [hmem_bag i hi v] at hvi
        rw [hmem_bag k hk v] at hvk
        rw [hmem_bag j hj v]
        omega
    have hh : T.height ≤ Δ + 1 := by rw [RootedBagTree.ofBagList_height hne, hlen]
    have hbag_d : T.maxBagSize ≤ d := by
      refine RootedBagTree.ofBagList_maxBagSize_le d fun b hb => ?_
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
      exact (cliqueBlock_card (Δ + 1) hd c).le
    have hpw : pwDelta G (Δ + 1) ≤ d - 1 :=
      (pwDelta_le_iff (Nat.succ_pos Δ)).mpr
        ⟨T, hvalid, hh, by dsimp [RootedBagTree.width]; omega⟩
    exact Nat.le_trans (ptwDelta_and_ppwDelta_le G (Nat.succ_pos Δ)).2 hpw
  have clique_in_core_path : ∀ {L : Nat} (hL : 1 ≤ L),
      ∃ T : RootedBagTree (Fin G.numV),
        T.IsPath ∧ T.height ≤ L ∧ T.maxBagSize ≤ ppwDelta G L + 1 ∧
        ∀ c : Fin (Δ + 1), ∃ b ∈ T.toBagList, cliqueBlock (Δ + 1) d c ⊆ b := by
    intro L hL
    obtain ⟨T₀, ⟨hT₀, hp₀⟩, hh₀, hw₀⟩ := exists_optimal_pathDecomp (pruneDegLeOne G) hL
    obtain ⟨hcore, hheq, _, hbag_le, hp_map⟩ := pushPrunedTreeDecomp_spec G hT₀
    let T := pushPrunedTreeDecomp G T₀
    have hpath : T.IsPath := hp_map hp₀
    have hP_pos : 1 ≤ (pruneDegLeOne G).numV := by
      rw [pruneDegLeOne_numV_eq_coreVertSet_card, hcore_univ, Finset.card_univ, Fintype.card_fin]
      change 1 ≤ (Δ + 1) * d
      nlinarith
    have hT₀_bag : T₀.maxBagSize ≤ ppwDelta G L + 1 := by
      have hw1 := validTreeDecomp_width_add_one hP_pos hT₀
      change T₀.maxBagSize ≤ pwDelta (pruneDegLeOne G) L + 1
      omega
    refine ⟨T, hpath, hheq.trans_le hh₀, Nat.le_trans hbag_le hT₀_bag, fun c => ?_⟩
    have hcont : ContainsCliqueBag (cliqueBlock (Δ + 1) d c) T := by
      refine clique_contained_in_some_bag _ ?_ ?_ (fun v _ => hcore.2.2 v)
      · rw [hcore.1, hcore_univ]; exact Finset.subset_univ _
      · intro u hu w hw hne
        have hadj := cliqueBlock_adj hd c hu hw hne
        rcases hadj with h1 | h2
        · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h1
          let ek : Fin G.edges.length := ⟨k, hk⟩
          have hk_core : ek ∈ coreEdgeSet G := by
            have hu_c : u ∈ coreVertSet G := hcore_univ.symm ▸ Finset.mem_univ u
            have hw_c : w ∈ coreVertSet G := hcore_univ.symm ▸ Finset.mem_univ w
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ ek, ?_, ?_⟩
            · change 2 ≤ patternDegree G (G.edges[k]'hk).1
              rw [congrArg Prod.fst heq]; exact (Finset.mem_filter.mp hu_c).2
            · change 2 ≤ patternDegree G (G.edges[k]'hk).2
              rw [congrArg Prod.snd heq]; exact (Finset.mem_filter.mp hw_c).2
          have hcp := hcore.2.1 ek hk_core
          have he1 : (⟨(G.edges[ek]).1, (G.wf _ (List.getElem_mem ek.isLt)).1⟩ : Fin G.numV) = u :=
            Fin.ext (congrArg Prod.fst heq)
          have he2 : (⟨(G.edges[ek]).2, (G.wf _ (List.getElem_mem ek.isLt)).2.1⟩ : Fin G.numV) = w :=
            Fin.ext (congrArg Prod.snd heq)
          rw [he1, he2] at hcp
          exact hcp
        · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h2
          let ek : Fin G.edges.length := ⟨k, hk⟩
          have hk_core : ek ∈ coreEdgeSet G := by
            have hu_c : u ∈ coreVertSet G := hcore_univ.symm ▸ Finset.mem_univ u
            have hw_c : w ∈ coreVertSet G := hcore_univ.symm ▸ Finset.mem_univ w
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ ek, ?_, ?_⟩
            · change 2 ≤ patternDegree G (G.edges[k]'hk).1
              rw [congrArg Prod.fst heq]; exact (Finset.mem_filter.mp hw_c).2
            · change 2 ≤ patternDegree G (G.edges[k]'hk).2
              rw [congrArg Prod.snd heq]; exact (Finset.mem_filter.mp hu_c).2
          have hcp := hcore.2.1 ek hk_core
          have he1 : (⟨(G.edges[ek]).1, (G.wf _ (List.getElem_mem ek.isLt)).1⟩ : Fin G.numV) = w :=
            Fin.ext (congrArg Prod.fst heq)
          have he2 : (⟨(G.edges[ek]).2, (G.wf _ (List.getElem_mem ek.isLt)).2.1⟩ : Fin G.numV) = u :=
            Fin.ext (congrArg Prod.snd heq)
          rw [he1, he2] at hcp
          exact coversPair_symm hcp
    exact toBagList_of_containsCliqueBag hpath hcont
  constructor
  · apply Nat.le_antisymm hub
    obtain ⟨T, hp, _, hbag, hcl⟩ := clique_in_core_path (by omega : 1 ≤ Δ + 1)
    obtain ⟨b, hb_mem, hsub⟩ := hcl ⟨0, Nat.zero_lt_succ Δ⟩
    have hd_le : d ≤ T.maxBagSize := by
      calc d = (cliqueBlock (Δ + 1) d ⟨0, Nat.zero_lt_succ Δ⟩).card :=
            (cliqueBlock_card (Δ + 1) hd _).symm
        _ ≤ b.card := Finset.card_le_card hsub
        _ ≤ T.maxBagSize := RootedBagTree.toBagList_card_le_of_isPath hp b hb_mem
    change d - 1 ≤ ppwDelta G (Δ + 1)
    omega
  · obtain ⟨T, hp, hh, hbag, hcl⟩ := clique_in_core_path hΔ
    have hlen_le : T.toBagList.length ≤ Δ :=
      (RootedBagTree.toBagList_length_of_isPath hp).trans_le hh
    let pickIdx (c : Fin (Δ + 1)) : Fin T.toBagList.length :=
      let hget := List.getElem_of_mem (Classical.choose_spec (hcl c)).1
      ⟨Classical.choose hget, (Classical.choose_spec hget).1⟩
    have hpick_sub : ∀ c : Fin (Δ + 1),
        cliqueBlock (Δ + 1) d c ⊆ T.toBagList[(pickIdx c).val]'(pickIdx c).isLt := by
      intro c
      have hspec := Classical.choose_spec (hcl c)
      let hget := List.getElem_of_mem hspec.1
      have heq : T.toBagList[(pickIdx c).val]'(pickIdx c).isLt = Classical.choose (hcl c) :=
        (Classical.choose_spec hget).2
      rw [heq]
      exact hspec.2
    have hlt_card : Fintype.card (Fin T.toBagList.length) < Fintype.card (Fin (Δ + 1)) := by
      simp only [Fintype.card_fin]; omega
    obtain ⟨c₁, c₂, hne, hidx_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt pickIdx hlt_card
    let b := T.toBagList[(pickIdx c₁).val]'(pickIdx c₁).isLt
    have hb_mem : b ∈ T.toBagList := List.getElem_mem (pickIdx c₁).isLt
    have hsub₁ : cliqueBlock (Δ + 1) d c₁ ⊆ b := hpick_sub c₁
    have hsub₂ : cliqueBlock (Δ + 1) d c₂ ⊆ b := by
      have hs := hpick_sub c₂
      have hgb : T.toBagList[(pickIdx c₂).val]'(pickIdx c₂).isLt = b :=
        getElem_eq_of_idx_eq T.toBagList (pickIdx c₂).isLt (pickIdx c₁).isLt
          (congrArg Fin.val hidx_eq.symm)
      rwa [hgb] at hs
    have h2d : 2 * d ≤ T.maxBagSize := by
      calc 2 * d
          = (cliqueBlock (Δ + 1) d c₁).card + (cliqueBlock (Δ + 1) d c₂).card := by
            rw [cliqueBlock_card (Δ + 1) hd c₁, cliqueBlock_card (Δ + 1) hd c₂]; ring
        _ = (cliqueBlock (Δ + 1) d c₁ ∪ cliqueBlock (Δ + 1) d c₂).card :=
            (Finset.card_union_of_disjoint (cliqueBlock_disjoint hne)).symm
        _ ≤ b.card := Finset.card_le_card (Finset.union_subset hsub₁ hsub₂)
        _ ≤ T.maxBagSize := RootedBagTree.toBagList_card_le_of_isPath hp b hb_mem
    change 2 * d - 1 ≤ ppwDelta G Δ
    omega

/-- **Skew-Circuit Product-Depth-`Δ` vs `Δ + 1` Width Separation
(`bcc25_skew_depth_hierarchy_separation`):**
for all `3 ≤ d`, `1 ≤ Δ`, and `0 < n`, `G := disjointCliques (Δ + 1) d` separates product-depth
`Δ + 1` `IsSkewProd` circuits (`O_Δ(n^d)` multiplication gates) from all product-depth `≤ Δ`
`IsSkewProd` circuits, length-`≤ Δ` `LinearMonoABP`s, and walk-length-`≤ Δ` `MonoABP`s
(`Ω(n^{2d})` multiplication gates / edges / size):
1. **Depth-`(Δ + 1)` Skew Upper Bound:** `ColSub_{G, n}` is computed by a well-formed `IsSkewProd`
   circuit `C` of `prodDepth ≤ Δ + 1` and `mulGateCount ≤ (Δ + 1) * n ^ d`;
2. **Depth-`Δ` Skew & ABP `n^{2d}` Lower Bound:** every well-formed `IsSkewProd` circuit of
   `prodDepth ≤ Δ` computing `ColSub_{G, n}` requires `n ^ (2 * d) ≤ C.mulGateCount ≤ C.totalSize`
   (and every length-`≤ Δ` `LinearMonoABP` or walk-length-`≤ Δ` `MonoABP` requires `≥ n ^ (2 * d)`
   edges and size). -/
theorem bcc25_skew_depth_hierarchy_separation {S : Type*} [CommSemiring S]
    {d Δ n : Nat} (hd3 : 3 ≤ d) (hΔ : 1 ≤ Δ) (hn : 0 < n) :
    let G := disjointCliques (Δ + 1) d
    (ppwDelta G (Δ + 1) = d - 1 ∧ 2 * d - 1 ≤ ppwDelta G Δ) ∧
    (∃ C : BDMonoCirc (lhomNumVars G n),
      C.WellFormed ∧
      C.IsSkewProd ∧
      C.prodDepth ≤ Δ + 1 ∧
      C.mulGateCount ≤ (Δ + 1) * n ^ d ∧
      ∀ x : Fin (lhomNumVars G n) → S, C.eval x = colSubEval G n x) ∧
    (∀ C : BDMonoCirc (lhomNumVars G n),
      C.WellFormed → C.IsSkewProd → C.prodDepth ≤ Δ →
      (∀ x : Fin (lhomNumVars G n) → Nat, C.eval x = colSubEval G n x) →
      n ^ (2 * d) ≤ C.mulGateCount ∧ n ^ (2 * d) ≤ C.totalSize) := by
  dsimp only
  obtain ⟨hppw_eq, hppw_lo⟩ := disjointCliques_ppwDelta_phase_transition hd3 hΔ
  obtain ⟨C, hwf, hskew, hpd, hmul, _, hev⟩ :=
    bcc25_skewCirc_upper_bound (S := S) (disjointCliques (Δ + 1) d) (Nat.succ_pos Δ) hn
  have hmul_d : C.mulGateCount ≤ (Δ + 1) * n ^ d := by
    have hd1 : ppwDelta (disjointCliques (Δ + 1) d) (Δ + 1) + 1 = d := by omega
    rwa [hd1] at hmul
  refine ⟨⟨hppw_eq, hppw_lo⟩, ⟨C, hwf, hskew, hpd, hmul_d, hev⟩, ?_⟩
  intro C' hwf' hskew' hpd' hev'
  have hppw_pos : 1 ≤ ppwDelta (disjointCliques (Δ + 1) d) Δ := by omega
  have hne := coreVertSet_nonempty_of_one_le_ppwDelta hppw_pos
  obtain ⟨hskew_lb, _, _⟩ :=
    bcc25_theorem24_lower_bound (disjointCliques (Δ + 1) d) hΔ hn hne
  obtain ⟨hm1, ht1⟩ := hskew_lb C' hwf' hskew' hpd' hev'
  have hpow : n ^ (2 * d) ≤ n ^ (ppwDelta (disjointCliques (Δ + 1) d) Δ + 1) :=
    Nat.pow_le_pow_right hn (by omega)
  exact ⟨Nat.le_trans hpow hm1, Nat.le_trans hpow ht1⟩

end SkewDepthHierarchy

end PNP.BCC25MonotoneDepthHierarchyTheorem
