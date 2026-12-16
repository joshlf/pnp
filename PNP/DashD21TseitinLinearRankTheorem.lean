/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DashD21CroppedCubeAndTseitinCertCore
import PNP.Urquhart87ExpanderTseitinCore
import PNP.Urquhart87TseitinExpResLBTheorem

/-!
# Linear `t`-Lattice & `t`-Branch Split Rank on `O_t(n)`-Facet Tseitin Polytopes (Dash–Dubey, 2021)

This module completes the main linear-rank lower bounds of Sanjeeb Dash and Yatharth Dubey,
*"On Polytopes with Linear Rank with respect to Generalizations of the Split Closure"*
(`arXiv:2110.04344v2 [math.OC]`, *Discrete Optimization* **51**, 2024,
`doi:10.1016/j.disopt.2023.100821`), strictly with zero black boxes by replacing the paper's
random-regular-graph citation (`[Ell11]` Proposition 1) with an explicit deterministic
simple-graph blow-up over `PNP.Urquhart87TseitinExpResLBTheorem`:

1. **Lemma 5, Theorem 1 (Repaired Odd-`|V|` Floor Bound), & Corollary 1 (`Section 1`):**
   - Constructs the auxiliary `{0, 1/2}`-certificate tree `T_A` by strong induction on
     `|E(x)|`, tracking disjoint accumulated blue sets `sPrev`, blue cut edges `fBlue`
     (`≤ (t + 1) |sPrev|`), and red fixed edges `fRed` (`≤ t kRed`), and prunes blue leaves
     via `pruneBlueLeaves`.
   - Proves the exact repaired lower bound
     `rank ≥ ⌈(c - (t + 1)) ⌊|V| / 2⌋ / t⌉ + 1` for every `t`-rounding closure operator `C`
     (in particular `tLC` and `tSC`, and `SC` at `t = 1`), and proves recovery of the paper's
     un-floored formula `(c - (t + 1)) |V| / (2t)` whenever `c ≤ 3t + 1`.
2. **Complete Graph `K_{2m+1}` Witness & `K_9` Odd-`|V|` Boundary Analysis (`Section 2`):**
   - Formalizes `completeGraph N`, proves `|∂(S)| = |S| (N - |S|)` and edge expansion `m + 1`
     on `K_{2m+1}`, and witnesses the exact odd-`|V|` discrepancy at `K_9` (`|V| = 9`, `t = 1`,
     `c = 5`): the exact certificate bound yields `12 + 1 = 13 < 27 / 2 = (5 - 2) · 9 / 2`.
3. **Deterministic 3-Regime Simple-Graph Blow-Up `H = G_{simple}[K_r] \ {w_0}` (`Section 3`):**
   - Collapses parallel edges of
     `Urquhart87TseitinExpResLBTheorem.urquhart87_exists_linear_expander_family` (`2m` vertices,
     `8`-regular, `1/80`-expander) into a simple `1/640`-expander `G_{simple}` of maximum degree
     `≤ 8`, then blows up each vertex into a clique `K_r` (`r = 2 · 3841 (t + 2) + 1`) and deletes
     one vertex `w_0` to obtain an odd-vertex simple graph `H` on `N = 2mr - 1` vertices with
     `Δ(H) ≤ 9r - 1` and exact integer edge expansion `≥ t + 2 > t + 1` across all three
     cluster-density regimes (`|A| ≤ m`, `3 |A| ≥ 4m`, and `m < |A| < 4m / 3`).
4. **Zero-Coordinate Padding & Corollary 2 (`Section 4`):**
   - Proves `tLC`-rank preservation and linear facet overhead under zero-coordinate padding
     `P ↦ P × {0}^{n - k}`, establishing Corollary 2 unconditionally for every `t ≥ 1` and all
     `n ≥ n₀(t)`: `P ⊆ [0, 1]^n` with `P_I = ∅`, `O_t(n)` facets, and `Ω_t(n)` `tLC`/`tSC` rank
     (and `Ω(n)` split rank at `t = 1`).
-/

set_option autoImplicit false

open scoped Matrix BigOperators
open PNP.RationalPolyhedronBitSizeCore
open PNP.DashD21LatticeSplitClosuresCore
open PNP.DashD21CroppedCubeAndTseitinCertCore
open PNP.Urquhart87ExpanderTseitinCore (UrqGraph HasEdgeExpansion)
open PNP.Urquhart87TseitinExpResLBTheorem (urquhart87_exists_linear_expander_family)

namespace PNP.DashD21TseitinLinearRankTheorem

/-! ## Section 1: Lemma 5, Repaired Theorem 1, & Corollary 1 -/

/-- Repaired exact minimum red-step lower bound `⌈(c - (t + 1)) ⌊|V| / 2⌋ / t⌉` for the Tseitin
certificate tree on a graph with `V` vertices and rational edge expansion `c > t + 1`. -/
def exactCertRedBound (V t : ℕ) (c : ℚ) : ℕ :=
  Nat.ceil (((c - ((t + 1 : ℕ) : ℚ)) * ((V / 2 : ℕ) : ℚ)) / (t : ℚ))

/-- When `c = cN` is a natural number with `t + 1 ≤ cN` and `1 ≤ t`, `exactCertRedBound V t cN`
equals the exact integer ceiling division `ceilDiv ((cN - (t + 1)) * (V / 2)) t`. -/
theorem exactCertRedBound_natCast {V t cN : ℕ} (ht : 1 ≤ t) (hc : t + 1 ≤ cN) :
    exactCertRedBound V t (cN : ℚ) = ceilDiv ((cN - (t + 1)) * (V / 2)) t := by
  unfold exactCertRedBound
  have htpos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast (show 0 < t by omega)
  have hsub : ((cN : ℚ) - ((t + 1 : ℕ) : ℚ)) = ((cN - (t + 1) : ℕ) : ℚ) := by
    rw [Nat.cast_sub hc]
  rw [hsub]
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ htpos]
    have hle : (cN - (t + 1)) * (V / 2) ≤ ceilDiv ((cN - (t + 1)) * (V / 2)) t * t :=
      le_ceilDiv_mul (by omega)
    exact_mod_cast hle
  · rw [ceilDiv_le_iff (by omega)]
    have hle : (((cN - (t + 1) : ℕ) : ℚ) * ((V / 2 : ℕ) : ℚ)) / (t : ℚ) ≤
        ((Nat.ceil ((((cN - (t + 1) : ℕ) : ℚ) * ((V / 2 : ℕ) : ℚ)) / (t : ℚ)) : ℕ) : ℚ) :=
      Nat.le_ceil _
    rw [div_le_iff₀ htpos] at hle
    exact_mod_cast hle

/-- Whenever `Odd V`, `1 ≤ t`, and `c ≤ 3 * t + 1`, the repaired exact bound
`exactCertRedBound V t c + 1` recovers the paper's un-floored `(c - (t + 1)) * V / (2 * t)`. -/
theorem exactCertRedBound_succ_ge_paper_formula {V t : ℕ} {c : ℚ}
    (hodd : Odd V) (ht : 1 ≤ t) (hc : c ≤ (3 * t + 1 : ℚ)) :
    ((c - ((t + 1 : ℕ) : ℚ)) * (V : ℚ)) / (2 * (t : ℚ)) ≤
      ((exactCertRedBound V t c + 1 : ℕ) : ℚ) := by
  rcases hodd with ⟨k, rfl⟩
  have hhalf : (2 * k + 1) / 2 = k := by omega
  have htpos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast (show 0 < t by omega)
  have hceil : (((c - ((t + 1 : ℕ) : ℚ)) * ((k : ℕ) : ℚ)) / (t : ℚ)) ≤
      ((exactCertRedBound (2 * k + 1) t c : ℕ) : ℚ) := by
    unfold exactCertRedBound
    rw [hhalf]
    exact Nat.le_ceil _
  have hdiff : c - ((t + 1 : ℕ) : ℚ) ≤ 2 * (t : ℚ) := by push_cast; linarith
  have hfrac : (c - ((t + 1 : ℕ) : ℚ)) / (2 * (t : ℚ)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hdiff
  push_cast at hceil ⊢
  have hsplit : ((c - ((t : ℚ) + 1)) * (2 * (k : ℚ) + 1)) / (2 * (t : ℚ)) =
      ((c - ((t : ℚ) + 1)) * (k : ℚ)) / (t : ℚ) + (c - ((t : ℚ) + 1)) / (2 * (t : ℚ)) := by
    field_simp [ne_of_gt htpos]
  rw [hsplit]
  have hceil' : ((c - ((t : ℚ) + 1)) * (k : ℚ)) / (t : ℚ) ≤
      (exactCertRedBound (2 * k + 1) t c : ℚ) := by
    simpa [Nat.cast_add, Nat.cast_one] using hceil
  have hfrac' : (c - ((t : ℚ) + 1)) / (2 * (t : ℚ)) ≤ 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using hfrac
  linarith

/-- Accounting invariant maintained at every non-leaf node `(x, l)` of the Lemma 5 auxiliary tree. -/
structure TseitinNodeState (G : FinGraph) (t : ℕ) where
  -- Half-integral edge vector `x ∈ {0, 1/2, 1}^E`.
  x : Fin G.numE → ℚ
  -- Remaining subset-size budget `l ≥ 1`.
  l : ℕ
  -- Disjoint union of vertex sets `U` eliminated at prior blue steps.
  sPrev : Finset (Fin G.numV)
  -- Cut edges charged to prior blue steps (`≤ (t + 1) |sPrev|`).
  fBlue : Finset (Fin G.numE)
  -- Edges fixed at prior red steps (`≤ t * kRed`).
  fRed : Finset (Fin G.numE)
  -- Number of red steps taken from the root to this node.
  kRed : ℕ
  -- Half-integrality of `x`.
  hxH : IsHalfIntegral x
  -- Positive budget `1 ≤ l`.
  hlPos : 1 ≤ l
  -- Disjointness `sPrev ∩ V(x) = ∅`.
  hdisj : Disjoint sPrev (fracVerts G x)
  -- Conservation `|sPrev| + l = ⌊|V| / 2⌋`.
  hsumL : sPrev.card + l = G.numV / 2
  -- Condition (7): every vertex outside `V(x)` has odd incident `1`-edge count.
  hcond7 : ∀ v, v ∉ fracVerts G x → Odd ((G.incEdges v).filter fun e => x e = 1).card
  -- Condition (8): every nonempty `U ⊆ V(x)` with `|U| ≤ l` has `|e_x(U, V(x) \ U)| > |U|`.
  hcond8 : ∀ U : Finset (Fin G.numV), U.Nonempty → U ⊆ fracVerts G x → U.card ≤ l →
    U.card < (fracCut G x U).card
  -- Blue cut-edge charge bound.
  hblueCard : fBlue.card ≤ (t + 1) * sPrev.card
  -- Red fixed-edge charge bound.
  hredCard : fRed.card ≤ t * kRed
  -- Covering invariant: any fixed boundary edge of `sPrev ∪ sFut` (`sFut ⊆ V(x)`) lies in
  -- `fBlue ∪ fRed`.
  hcover : ∀ sFut : Finset (Fin G.numV), sFut ⊆ fracVerts G x →
    ∀ e ∈ G.edgeBoundary (sPrev ∪ sFut), e ∉ fracSupport x → e ∈ fBlue ∪ fRed

/-- Every valid `TseitinNodeState` has `x ∈ tseitinPolytope G`. -/
theorem TseitinNodeState.mem_tseitinPolytope {G : FinGraph} {t : ℕ}
    (st : TseitinNodeState G t) : st.x ∈ tseitinPolytope G := by
  refine mem_tseitinPolytope_of_halfIntegral_conds st.hxH ?_ st.hcond7
  intro v hv
  have h8 := st.hcond8 {v} (Finset.singleton_nonempty v) (Finset.singleton_subset_iff.mpr hv)
    (by simpa using st.hlPos)
  rw [Finset.card_singleton, fracCut_singleton] at h8
  omega

/-- Helper: parity of a `0/1` edge sum in `ZMod 2` equals the parity of the count of `1`-edges. -/
theorem odd_card_filter_one_iff_sum_zmod2 {α : Type*} [DecidableEq α]
    (I : Finset α) (y : α → ℚ) :
    Odd (I.filter fun e => y e = 1).card ↔
      (∑ e ∈ I, if y e = 1 then (1 : ZMod 2) else 0) = 1 := by
  have hsum : (∑ e ∈ I, if y e = 1 then (1 : ZMod 2) else 0) =
      ((I.filter fun e => y e = 1).card : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : y e = 1 <;> simp [h]
  rw [hsum]
  constructor
  · rintro ⟨k, hk⟩
    rw [hk]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  · intro h1
    rcases Nat.even_or_odd (I.filter fun e => y e = 1).card with ⟨k, hk⟩ | hodd
    · exfalso
      rw [hk] at h1
      have : ((k + k : ℕ) : ZMod 2) = 0 := by
        push_cast
        exact zmod2_add_self _
      rw [this] at h1
      exact zero_ne_one h1
    · exact hodd

/-- Helper constructing the child `TseitinNodeState` for a red rounding step `roundDown`/`roundUp`. -/
theorem TseitinNodeState.mkRedChild {G : FinGraph} {t : ℕ} (st : TseitinNodeState G t)
    (hred : ∀ U : Finset (Fin G.numV), U.Nonempty → U ⊆ fracVerts G st.x →
      U.card ≤ st.l → (t + 1) * U.card < (fracCut G st.x U).card)
    (J : Finset (Fin G.numE)) (up : Bool)
    (hJ : J ⊆ fracSupport st.x) (hJ1 : 1 ≤ J.card) (hJt : J.card ≤ t) :
    ∃ st' : TseitinNodeState G t,
      st'.x = (if up then roundUp st.x J else roundDown st.x J) ∧
      st'.kRed = st.kRed + 1 ∧
      (fracSupport st'.x).card < (fracSupport st.x).card := by
  let y : Fin G.numE → ℚ := if up then roundUp st.x J else roundDown st.x J
  have hyH : IsHalfIntegral y := by
    cases up <;> simp only [y, ↓reduceIte, Bool.false_eq_true]
    · exact roundDown_isHalfIntegral st.hxH J
    · exact roundUp_isHalfIntegral st.hxH J
  have hySupp : fracSupport y = fracSupport st.x \ J := by
    cases up <;> simp only [y, ↓reduceIte, Bool.false_eq_true]
    · exact fracSupport_roundDown st.x J
    · exact fracSupport_roundUp st.x J
  have hyVerts : fracVerts G y = fracVerts G st.x := by
    ext v
    simp only [mem_fracVerts, hySupp, Finset.mem_sdiff]
    constructor
    · rintro ⟨e, heI, heS, _⟩; exact ⟨e, heI, heS⟩
    · intro hv
      have hv' : v ∈ fracVerts G st.x := (mem_fracVerts G st.x v).mpr hv
      have hdeg := hred {v} (Finset.singleton_nonempty v)
        (Finset.singleton_subset_iff.mpr hv') (by simpa using st.hlPos)
      rw [Finset.card_singleton, fracCut_singleton] at hdeg
      have hdiff_pos : 0 < (fracIncEdges G st.x v \ J).card := by
        have hle : (fracIncEdges G st.x v).card - J.card ≤
            (fracIncEdges G st.x v \ J).card := Finset.le_card_sdiff J _
        omega
      rcases Finset.card_pos.mp hdiff_pos with ⟨e, he⟩
      have he1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1
      exact ⟨e, he1.1, he1.2, (Finset.mem_sdiff.mp he).2⟩
  have hyCond7 : ∀ v, v ∉ fracVerts G y →
      Odd ((G.incEdges v).filter fun e => y e = 1).card := by
    intro v hnv
    rw [hyVerts] at hnv
    have hfilt : ((G.incEdges v).filter fun e => y e = 1) =
        ((G.incEdges v).filter fun e => st.x e = 1) := by
      ext e
      simp only [Finset.mem_filter]
      refine and_congr_right fun heI => ?_
      have hneJ : e ∉ J := fun heJ =>
        hnv ((mem_fracVerts G st.x v).mpr ⟨e, heI, hJ heJ⟩)
      cases up <;> simp [y, roundDown, roundUp, hneJ]
    rw [hfilt]
    exact st.hcond7 v hnv
  have hyCond8 : ∀ U : Finset (Fin G.numV), U.Nonempty → U ⊆ fracVerts G y →
      U.card ≤ st.l → U.card < (fracCut G y U).card := by
    intro U hUne hUV hUl
    rw [hyVerts] at hUV
    have hcut_gt := hred U hUne hUV hUl
    have hcut_eq : fracCut G y U = fracCut G st.x U \ J := by
      ext e
      simp only [fracCut, hySupp, Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [hcut_eq]
    have hle : (fracCut G st.x U).card - J.card ≤ (fracCut G st.x U \ J).card :=
      Finset.le_card_sdiff J _
    have hUpos : 1 ≤ U.card := hUne.card_pos
    have hmul : (t + 1) * U.card = t * U.card + U.card := by ring
    have htU : t ≤ t * U.card := Nat.le_mul_of_pos_right t hUpos
    omega
  have hyRedCard : (st.fRed ∪ J).card ≤ t * (st.kRed + 1) := by
    have hu : (st.fRed ∪ J).card ≤ st.fRed.card + J.card := Finset.card_union_le _ _
    have hmul : t * (st.kRed + 1) = t * st.kRed + t := by ring
    have := st.hredCard
    omega
  have hyCover : ∀ sFut : Finset (Fin G.numV), sFut ⊆ fracVerts G y →
      ∀ e ∈ G.edgeBoundary (st.sPrev ∪ sFut), e ∉ fracSupport y →
        e ∈ st.fBlue ∪ (st.fRed ∪ J) := by
    intro sFut hsFut e heB heN
    rw [hyVerts] at hsFut
    rw [hySupp, Finset.mem_sdiff] at heN
    by_cases heS : e ∈ fracSupport st.x
    · have heJ : e ∈ J := by
        by_contra hneJ; exact heN ⟨heS, hneJ⟩
      exact Finset.mem_union_right _ (Finset.mem_union_right _ heJ)
    · have hmem := st.hcover sFut hsFut e heB heS
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h2)
  have hlt : (fracSupport y).card < (fracSupport st.x).card := by
    rw [hySupp, Finset.card_sdiff_of_subset hJ]
    have hJle : J.card ≤ (fracSupport st.x).card := Finset.card_le_card hJ
    omega
  refine ⟨⟨y, st.l, st.sPrev, st.fBlue, st.fRed ∪ J, st.kRed + 1,
    hyH, st.hlPos, hyVerts.symm ▸ st.hdisj, st.hsumL, hyCond7, hyCond8,
    st.hblueCard, hyRedCard, hyCover⟩, rfl, rfl, hlt⟩

/-- Helper constructing the child `TseitinNodeState` for a recursive blue step (`U.card < st.l`). -/
theorem TseitinNodeState.mkBlueChild {G : FinGraph} {t : ℕ} (st : TseitinNodeState G t)
    (U : Finset (Fin G.numV)) (hUsub : U ⊆ fracVerts G st.x) (hUlt : U.card < st.l)
    (hUcut : (fracCut G st.x U).card ≤ (t + 1) * U.card)
    (EU : Finset (Fin G.numE))
    (hEU_def : EU = (fracSupport st.x).filter fun e =>
      (G.endpoints e).1 ∈ U ∨ (G.endpoints e).2 ∈ U)
    (hEUne : EU.Nonempty)
    (hmax9 : ∀ W : Finset (Fin G.numV), W.Nonempty → W ⊆ fracVerts G st.x \ U →
      W.card ≤ st.l - U.card →
      (t + 1) * W.card <
        ((fracSupport st.x \ EU).filter fun e => e ∈ G.edgeBoundary W).card)
    (w : {e : Fin G.numE // e ∈ EU} → ZMod 2)
    (hwSol : ∀ u : {u : Fin G.numV // u ∈ U},
      (∑ e : {e : Fin G.numE // e ∈ EU},
        (if G.incident u.1 e.1 then (1 : ZMod 2) else 0) * w e) =
        1 + (((G.incEdges u.1).filter fun e => st.x e = 1).card : ZMod 2)) :
    let y : Fin G.numE → ℚ := fun e => if h : e ∈ EU then zmod2ToRat (w ⟨e, h⟩) else st.x e
    ∃ st' : TseitinNodeState G t,
      st'.x = y ∧ st'.kRed = st.kRed ∧ (fracSupport st'.x).card < (fracSupport st.x).card := by
  classical
  intro y
  have hEUsub : EU ⊆ fracSupport st.x := by rw [hEU_def]; exact Finset.filter_subset _ _
  have hyH : IsHalfIntegral y := by
    intro e
    by_cases he : e ∈ EU
    · simp only [y, he, ↓reduceDIte, zmod2ToRat]
      split_ifs
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
    · simp only [y, he, ↓reduceDIte]
      exact st.hxH e
  have hySupp : fracSupport y = fracSupport st.x \ EU := by
    ext e
    simp only [mem_fracSupport, Finset.mem_sdiff, y]
    by_cases he : e ∈ EU
    · simp only [he, ↓reduceDIte, zmod2ToRat, not_true_eq_false, and_false, iff_false]
      split_ifs <;> norm_num
    · simp [he]
  have hyVerts : fracVerts G y = fracVerts G st.x \ U := by
    ext v
    rw [mem_fracVerts, Finset.mem_sdiff, mem_fracVerts]
    constructor
    · rintro ⟨e, heI, heSy⟩
      rw [hySupp, Finset.mem_sdiff] at heSy
      refine ⟨⟨e, heI, heSy.1⟩, fun hvU => heSy.2 ?_⟩
      rw [hEU_def]
      refine Finset.mem_filter.mpr ⟨heSy.1, ?_⟩
      rcases (G.mem_incEdges v e).mp heI with h1 | h2
      · exact Or.inl (h1.symm ▸ hvU)
      · exact Or.inr (h2.symm ▸ hvU)
    · rintro ⟨hvV, hnvU⟩
      have hvV' : v ∈ fracVerts G st.x := (mem_fracVerts G st.x v).mpr hvV
      have hgt := hmax9 {v} (Finset.singleton_nonempty v)
        (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hvV', hnvU⟩)) (by simp; omega)
      rw [Finset.card_singleton] at hgt
      have hpos : 0 < ((fracSupport st.x \ EU).filter fun e => e ∈ G.edgeBoundary {v}).card :=
        by omega
      rcases Finset.card_pos.mp hpos with ⟨e, he⟩
      have he1 := Finset.mem_filter.mp he
      rw [G.edgeBoundary_singleton] at he1
      exact ⟨e, he1.2, by rw [hySupp]; exact he1.1⟩
  have hyCond7 : ∀ v, v ∉ fracVerts G y →
      Odd ((G.incEdges v).filter fun e => y e = 1).card := by
    intro v hnv
    rw [hyVerts, Finset.mem_sdiff] at hnv
    by_cases hvV : v ∈ fracVerts G st.x
    · have hvU : v ∈ U := by
        by_contra hnvU; exact hnv ⟨hvV, hnvU⟩
      rw [odd_card_filter_one_iff_sum_zmod2 (G.incEdges v) y]
      have hweq := hwSol ⟨v, hvU⟩
      have hdisj : Disjoint (G.incEdges v \ EU) (G.incEdges v ∩ EU) :=
        Finset.disjoint_left.mpr fun e h1 h2 =>
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      have hunion : (G.incEdges v \ EU) ∪ (G.incEdges v ∩ EU) = G.incEdges v := by
        ext e; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hsum_out :
          (∑ e ∈ G.incEdges v \ EU, if y e = 1 then (1 : ZMod 2) else 0) =
          (((G.incEdges v).filter fun e => st.x e = 1).card : ZMod 2) := by
        have hfilt_eq : (G.incEdges v \ EU).filter (fun e => y e = 1) =
            (G.incEdges v).filter (fun e => st.x e = 1) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨heI, hneEU⟩, h1⟩
            simp only [y, hneEU, ↓reduceDIte] at h1
            exact ⟨heI, h1⟩
          · rintro ⟨heI, h1⟩
            have hneEU : e ∉ EU := fun heEU => by
              have hhalf := mem_fracSupport.mp (hEUsub heEU)
              rw [h1] at hhalf; norm_num at hhalf
            refine ⟨⟨heI, hneEU⟩, ?_⟩
            simp only [y, hneEU, ↓reduceDIte]
            exact h1
        rw [← hfilt_eq, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h : y e = 1 <;> simp [h]
      have hsum_in :
          (∑ e ∈ G.incEdges v ∩ EU, if y e = 1 then (1 : ZMod 2) else 0) =
          ∑ e : {e : Fin G.numE // e ∈ EU},
            (if G.incident v e.1 then (1 : ZMod 2) else 0) * w e := by
        have h1 : (∑ e : {e : Fin G.numE // e ∈ EU},
              (if G.incident v e.1 then (1 : ZMod 2) else 0) * w e) =
            ∑ e ∈ EU, if h : e ∈ EU then
              (if G.incident v e then (1 : ZMod 2) else 0) * w ⟨e, h⟩ else 0 := by
          rw [← Finset.sum_coe_sort EU]
          refine Finset.sum_congr rfl fun e _ => by simp [e.2]
        rw [h1]
        have h2 : (∑ e ∈ G.incEdges v ∩ EU, if y e = 1 then (1 : ZMod 2) else 0) =
            ∑ e ∈ EU, if G.incident v e then
              (if y e = 1 then (1 : ZMod 2) else 0) else 0 := by
          have hfilt : G.incEdges v ∩ EU = EU.filter fun e => G.incident v e := by
            ext e; simp only [Finset.mem_inter, Finset.mem_filter, G.mem_incEdges]; tauto
          rw [hfilt, Finset.sum_filter]
        rw [h2]
        refine Finset.sum_congr rfl fun e heEU => ?_
        by_cases hi : G.incident v e
        · simp only [hi, ↓reduceIte, heEU, ↓reduceDIte, one_mul, y, zmod2ToRat]
          rcases zmod2_eq_zero_or_one (w ⟨e, heEU⟩) with h0 | h1
          · simp [h0]
          · simp [h1]
        · simp [hi, heEU]
      rw [← hunion, Finset.sum_union hdisj, hsum_out, hsum_in, hweq]
      calc
        (((G.incEdges v).filter fun e => st.x e = 1).card : ZMod 2) +
            (1 + (((G.incEdges v).filter fun e => st.x e = 1).card : ZMod 2))
            = 1 + ((((G.incEdges v).filter fun e => st.x e = 1).card : ZMod 2) +
                (((G.incEdges v).filter fun e => st.x e = 1).card : ZMod 2)) := by ring
        _ = 1 := by rw [zmod2_add_self, add_zero]
    · have hfilt : ((G.incEdges v).filter fun e => y e = 1) =
          ((G.incEdges v).filter fun e => st.x e = 1) := by
        ext e
        simp only [Finset.mem_filter]
        refine and_congr_right fun heI => ?_
        have hneEU : e ∉ EU := fun heEU =>
          hvV ((mem_fracVerts G st.x v).mpr ⟨e, heI, hEUsub heEU⟩)
        simp [y, hneEU]
      rw [hfilt]
      exact st.hcond7 v hvV
  have hyCond8 : ∀ W : Finset (Fin G.numV), W.Nonempty → W ⊆ fracVerts G y →
      W.card ≤ st.l - U.card → W.card < (fracCut G y W).card := by
    intro W hWne hWV hWl
    rw [hyVerts] at hWV
    have hgt := hmax9 W hWne hWV hWl
    have heq : fracCut G y W =
        (fracSupport st.x \ EU).filter fun e => e ∈ G.edgeBoundary W := by
      simp only [fracCut, hySupp]
    rw [heq]
    have hmul : W.card ≤ (t + 1) * W.card := Nat.le_mul_of_pos_left W.card (by omega)
    omega
  have hdisjSU : Disjoint st.sPrev U := Disjoint.mono_right hUsub st.hdisj
  have hyDisj : Disjoint (st.sPrev ∪ U) (fracVerts G y) := by
    rw [hyVerts, Finset.disjoint_union_left]
    exact ⟨Disjoint.mono_right Finset.sdiff_subset st.hdisj,
      Finset.disjoint_left.mpr fun v hvU hv => (Finset.mem_sdiff.mp hv).2 hvU⟩
  have hySumL : (st.sPrev ∪ U).card + (st.l - U.card) = G.numV / 2 := by
    rw [Finset.card_union_of_disjoint hdisjSU]
    have := st.hsumL
    omega
  have hyBlueCard : (st.fBlue ∪ fracCut G st.x U).card ≤ (t + 1) * (st.sPrev ∪ U).card := by
    rw [Finset.card_union_of_disjoint hdisjSU]
    have h1 := Finset.card_union_le st.fBlue (fracCut G st.x U)
    have h2 := st.hblueCard
    have hmul : (t + 1) * (st.sPrev.card + U.card) =
        (t + 1) * st.sPrev.card + (t + 1) * U.card := by ring
    omega
  have hyCover : ∀ sFut : Finset (Fin G.numV), sFut ⊆ fracVerts G y →
      ∀ e ∈ G.edgeBoundary ((st.sPrev ∪ U) ∪ sFut), e ∉ fracSupport y →
        e ∈ (st.fBlue ∪ fracCut G st.x U) ∪ st.fRed := by
    intro sFut hsFut e heB heN
    rw [hyVerts] at hsFut
    rw [hySupp, Finset.mem_sdiff] at heN
    have heB' : e ∈ G.edgeBoundary (st.sPrev ∪ (U ∪ sFut)) := by
      simpa only [Finset.union_assoc] using heB
    by_cases heS : e ∈ fracSupport st.x
    · have heEU : e ∈ EU := by
        by_contra hneEU; exact heN ⟨heS, hneEU⟩
      have hend : (G.endpoints e).1 ∈ U ∨ (G.endpoints e).2 ∈ U := by
        rw [hEU_def] at heEU; exact (Finset.mem_filter.mp heEU).2
      have heBU : e ∈ G.edgeBoundary U := by
        rw [G.mem_edgeBoundary]
        rcases (G.mem_edgeBoundary ((st.sPrev ∪ U) ∪ sFut) e).mp heB with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h2nU : (G.endpoints e).2 ∉ U := fun h =>
            h2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          exact Or.inl ⟨hend.resolve_right h2nU, h2nU⟩
        · have h1nU : (G.endpoints e).1 ∉ U := fun h =>
            h1 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          exact Or.inr ⟨h1nU, hend.resolve_left h1nU⟩
      exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heS, heBU⟩))
    · have hUsFut : U ∪ sFut ⊆ fracVerts G st.x :=
        Finset.union_subset hUsub (Finset.Subset.trans hsFut Finset.sdiff_subset)
      have hcov := st.hcover (U ∪ sFut) hUsFut e heB' heS
      rcases Finset.mem_union.mp hcov with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
      · exact Finset.mem_union_right _ h2
  have hlt : (fracSupport y).card < (fracSupport st.x).card := by
    rw [hySupp, Finset.card_sdiff_of_subset hEUsub]
    have hEUpos : 0 < EU.card := hEUne.card_pos
    have hEUle : EU.card ≤ (fracSupport st.x).card := Finset.card_le_card hEUsub
    omega
  refine ⟨⟨y, st.l - U.card, st.sPrev ∪ U, st.fBlue ∪ fracCut G st.x U,
    st.fRed, st.kRed, hyH, by omega, hyDisj, hySumL, hyCond7, hyCond8,
    hyBlueCard, st.hredCard, hyCover⟩, rfl, rfl, hlt⟩

/-- **Lemma 5 Core Induction:** From any valid `TseitinNodeState G t`, there exists an auxiliary
certificate tree `T_A` rooted at `st.x` with
`exactCertRedBound G.numV t c ≤ st.kRed + minRedCount T_A`. -/
theorem exists_tseitin_auxCertTree {G : FinGraph} {t : ℕ} {c : ℚ}
    (ht : 1 ≤ t) (hodd : Odd G.numV) (hexp : HasRatEdgeExpansion G c) :
    ∀ (m : ℕ) (st : TseitinNodeState G t), (fracSupport st.x).card = m →
      ∃ T : HalfIntTree G.numE,
        T.root = st.x ∧
        IsAuxCertTree (tseitinPolytope G) t T ∧
        exactCertRedBound G.numV t c ≤ st.kRed + minRedCount T := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro st hcard
      have hxP : st.x ∈ tseitinPolytope G := st.mem_tseitinPolytope
      have hVne : (fracVerts G st.x).Nonempty :=
        fracVerts_nonempty_of_odd_cond7 hodd st.hxH st.hcond7
      by_cases hred : ∀ U : Finset (Fin G.numV), U.Nonempty → U ⊆ fracVerts G st.x →
          U.card ≤ st.l → (t + 1) * U.card < (fracCut G st.x U).card
      · -- **Red Branching Case.**
        have hcard_ge_t : t ≤ (fracSupport st.x).card := by
          rcases hVne with ⟨v₀, hv₀⟩
          have hv_cut := hred {v₀} (Finset.singleton_nonempty v₀)
            (Finset.singleton_subset_iff.mpr hv₀) (by simpa using st.hlPos)
          rw [Finset.card_singleton] at hv_cut
          have hle : (fracCut G st.x {v₀}).card ≤ (fracSupport st.x).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          omega
        let validJs : Finset (Finset (Fin G.numE)) :=
          (fracSupport st.x).powerset.filter fun J => 1 ≤ J.card ∧ J.card ≤ t
        have hvalidJs_ne : validJs.Nonempty := by
          obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < (fracSupport st.x).card)
          refine ⟨{e₀}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.singleton_subset_iff.mpr he₀), by simp, by simpa using ht⟩⟩
        have hchildSpec : ∀ (p : {J // J ∈ validJs} × Bool),
            ∃ T : HalfIntTree G.numE,
              T.root = (if p.2 then roundUp st.x p.1.1 else roundDown st.x p.1.1) ∧
              IsAuxCertTree (tseitinPolytope G) t T ∧
              exactCertRedBound G.numV t c ≤ (st.kRed + 1) + minRedCount T := by
          rintro ⟨⟨J, hJmem⟩, up⟩
          have hJp := Finset.mem_filter.mp hJmem
          have hJsub : J ⊆ fracSupport st.x := Finset.mem_powerset.mp hJp.1
          obtain ⟨st', hst'x, hst'k, hst'lt⟩ := st.mkRedChild hred J up hJsub hJp.2.1 hJp.2.2
          rw [hcard] at hst'lt
          obtain ⟨T', hT'r, hT'aux, hT'bnd⟩ := ih (fracSupport st'.x).card hst'lt st' rfl
          rw [hst'x] at hT'r
          rw [hst'k] at hT'bnd
          exact ⟨T', hT'r, hT'aux, hT'bnd⟩
        choose childFn hchildRoot hchildAux hchildBnd using hchildSpec
        let pairs : List ({J // J ∈ validJs} × Bool) :=
          (validJs.attach.toList.map fun J => (J, false)) ++
          (validJs.attach.toList.map fun J => (J, true))
        let cs : List (HalfIntTree G.numE) := pairs.map childFn
        have hcs_ne : cs ≠ [] := by
          rcases hvalidJs_ne with ⟨J₀, hJ₀⟩
          have hmem : (⟨J₀, hJ₀⟩, false) ∈ pairs :=
            List.mem_append_left _
              (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_attach _ _)))
          intro hnil
          have := List.mem_map_of_mem (f := childFn) hmem
          rw [show pairs.map childFn = [] from hnil] at this
          exact List.not_mem_nil this
        refine ⟨.red st.x cs, rfl, ?_, ?_⟩
        · simp only [IsAuxCertTree]
          refine ⟨hxP, st.hxH, hcard_ge_t, ?_, ?_⟩
          · intro ch hch
            rcases List.mem_map.mp hch with ⟨p, _, rfl⟩
            exact hchildAux p
          · intro J hJ hJ1 hJt
            have hJmem : J ∈ validJs :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ, hJ1, hJt⟩
            have hm0 : (⟨J, hJmem⟩, false) ∈ pairs :=
              List.mem_append_left _
                (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_attach _ _)))
            have hm1 : (⟨J, hJmem⟩, true) ∈ pairs :=
              List.mem_append_right _
                (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_attach _ _)))
            exact ⟨⟨childFn (⟨J, hJmem⟩, false), List.mem_map_of_mem hm0,
                    by simpa using hchildRoot (⟨J, hJmem⟩, false)⟩,
                   ⟨childFn (⟨J, hJmem⟩, true), List.mem_map_of_mem hm1,
                    by simpa using hchildRoot (⟨J, hJmem⟩, true)⟩⟩
        · simp only [minRedCount]
          have hmin : exactCertRedBound G.numV t c - (st.kRed + 1) ≤
              minRedCount.minRedCountList cs := by
            refine le_minRedCountList cs hcs_ne fun ch hch => ?_
            rcases List.mem_map.mp hch with ⟨p, _, rfl⟩
            have hb := hchildBnd p
            omega
          omega
      · -- **Blue Branching Case.**
        push Not at hred
        rcases hred with ⟨U₀, hU₀ne, hU₀sub, hU₀l, hU₀cut⟩
        let badSets : Finset (Finset (Fin G.numV)) :=
          (fracVerts G st.x).powerset.filter fun U =>
            U.Nonempty ∧ U.card ≤ st.l ∧ (fracCut G st.x U).card ≤ (t + 1) * U.card
        have hbad_ne : badSets.Nonempty :=
          ⟨U₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU₀sub, hU₀ne, hU₀l, hU₀cut⟩⟩
        obtain ⟨U, hUmem, hUmax⟩ := Finset.exists_max_image badSets Finset.card hbad_ne
        have hUp := Finset.mem_filter.mp hUmem
        have hUsub : U ⊆ fracVerts G st.x := Finset.mem_powerset.mp hUp.1
        have hUne : U.Nonempty := hUp.2.1
        have hUl : U.card ≤ st.l := hUp.2.2.1
        have hUcut : (fracCut G st.x U).card ≤ (t + 1) * U.card := hUp.2.2.2
        let EU : Finset (Fin G.numE) :=
          (fracSupport st.x).filter fun e => (G.endpoints e).1 ∈ U ∨ (G.endpoints e).2 ∈ U
        have hEUsub : EU ⊆ fracSupport st.x := Finset.filter_subset _ _
        have hEUne : EU.Nonempty := by
          rcases hUne with ⟨u₀, hu₀⟩
          rcases (mem_fracVerts G st.x u₀).mp (hUsub hu₀) with ⟨e₀, he₀I, he₀S⟩
          refine ⟨e₀, Finset.mem_filter.mpr ⟨he₀S, ?_⟩⟩
          rcases (G.mem_incEdges u₀ e₀).mp he₀I with h1 | h2
          · exact Or.inl (h1.symm ▸ hu₀)
          · exact Or.inr (h2.symm ▸ hu₀)
        have hmax9 : ∀ W : Finset (Fin G.numV), W.Nonempty → W ⊆ fracVerts G st.x \ U →
            W.card ≤ st.l - U.card →
            (t + 1) * W.card <
              ((fracSupport st.x \ EU).filter fun e => e ∈ G.edgeBoundary W).card := by
          intro W hWne hWsub hWl
          by_contra hle
          push Not at hle
          have hdisjUW : Disjoint U W := by
            rw [Finset.disjoint_left]
            intro v hvU hvW
            exact (Finset.mem_sdiff.mp (hWsub hvW)).2 hvU
          have hUWsub : U ∪ W ⊆ fracVerts G st.x :=
            Finset.union_subset hUsub (Finset.Subset.trans hWsub Finset.sdiff_subset)
          have hUWcard : (U ∪ W).card = U.card + W.card := Finset.card_union_of_disjoint hdisjUW
          have hcut_sub : fracCut G st.x (U ∪ W) ⊆
              fracCut G st.x U ∪ ((fracSupport st.x \ EU).filter fun e => e ∈ G.edgeBoundary W) := by
            intro e he
            have heS : e ∈ fracSupport st.x := (Finset.mem_filter.mp he).1
            have heB : e ∈ G.edgeBoundary (U ∪ W) := (Finset.mem_filter.mp he).2
            rw [Finset.mem_union]
            by_cases heEU : e ∈ EU
            · left
              refine Finset.mem_filter.mpr ⟨heS, (G.mem_edgeBoundary U e).mpr ?_⟩
              have hend := (Finset.mem_filter.mp heEU).2
              rcases (G.mem_edgeBoundary (U ∪ W) e).mp heB with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have h2nU : (G.endpoints e).2 ∉ U := fun h => h2 (Finset.mem_union_left W h)
                exact Or.inl ⟨hend.resolve_right h2nU, h2nU⟩
              · have h1nU : (G.endpoints e).1 ∉ U := fun h => h1 (Finset.mem_union_left W h)
                exact Or.inr ⟨h1nU, hend.resolve_left h1nU⟩
            · right
              have hn1 : (G.endpoints e).1 ∉ U := fun h =>
                heEU (Finset.mem_filter.mpr ⟨heS, Or.inl h⟩)
              have hn2 : (G.endpoints e).2 ∉ U := fun h =>
                heEU (Finset.mem_filter.mpr ⟨heS, Or.inr h⟩)
              refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heS, heEU⟩,
                (G.mem_edgeBoundary W e).mpr ?_⟩
              rcases (G.mem_edgeBoundary (U ∪ W) e).mp heB with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨(Finset.mem_union.mp h1).resolve_left hn1,
                  fun h => h2 (Finset.mem_union_right U h)⟩
              · exact Or.inr ⟨fun h => h1 (Finset.mem_union_right U h),
                  (Finset.mem_union.mp h2).resolve_left hn2⟩
          have hcut_le : (fracCut G st.x (U ∪ W)).card ≤ (t + 1) * (U ∪ W).card := by
            have h1 := Finset.card_le_card hcut_sub
            have h2 := Finset.card_union_le (fracCut G st.x U)
              ((fracSupport st.x \ EU).filter fun e => e ∈ G.edgeBoundary W)
            have hmul : (t + 1) * (U ∪ W).card = (t + 1) * U.card + (t + 1) * W.card := by
              rw [hUWcard]; ring
            omega
          have hUWbad : U ∪ W ∈ badSets :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUWsub,
              hUne.mono Finset.subset_union_left, by omega, hcut_le⟩
          have hle_max := hUmax (U ∪ W) hUWbad
          have hWpos : 0 < W.card := hWne.card_pos
          omega
        -- Build blue children `Y` via Lemma 4 + Lemma 3.
        let A_U : {u : Fin G.numV // u ∈ U} → {e : Fin G.numE // e ∈ EU} → ZMod 2 :=
          fun u e => if G.incident u.1 e.1 then 1 else 0
        let b_U : {u : Fin G.numV // u ∈ U} → ZMod 2 :=
          fun u => 1 + (((G.incEdges u.1).filter fun e => st.x e = 1).card : ZMod 2)
        let S_U : Finset ({e : Fin G.numE // e ∈ EU} → ZMod 2) :=
          Finset.univ.filter fun w => ∀ u, ∑ e, A_U u e * w e = b_U u
        have hSU_mem : ∀ w, w ∈ S_U ↔ ∀ u, ∑ e, A_U u e * w e = b_U u := by
          intro w; simp [S_U]
        have hSU_val : ∀ (e₀ : {e : Fin G.numE // e ∈ EU}) (val : ZMod 2),
            ∃ w ∈ S_U, w e₀ = val := by
          intro e₀ val
          have hcut_erase : ∀ X : Finset (Fin G.numV), X.Nonempty → X ⊆ U →
              (EU.erase e₀.1 ∩ G.edgeBoundary X).Nonempty := by
            intro X hXne hXU
            have hgt := st.hcond8 X hXne (Finset.Subset.trans hXU hUsub)
              (le_trans (Finset.card_le_card hXU) hUl)
            have hsub : fracCut G st.x X ⊆ EU ∩ G.edgeBoundary X := by
              intro e he
              have heS : e ∈ fracSupport st.x := (Finset.mem_filter.mp he).1
              have heB : e ∈ G.edgeBoundary X := (Finset.mem_filter.mp he).2
              refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨heS, ?_⟩, heB⟩
              rcases (G.mem_edgeBoundary X e).mp heB with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Or.inl (hXU h1)
              · exact Or.inr (hXU h2)
            have hcard2 : 2 ≤ (EU ∩ G.edgeBoundary X).card := by
              have h1 := Finset.card_le_card hsub
              have hX1 : 1 ≤ X.card := hXne.card_pos
              omega
            have herase : EU.erase e₀.1 ∩ G.edgeBoundary X =
                (EU ∩ G.edgeBoundary X).erase e₀.1 := by
              ext e; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
            rw [herase, ← Finset.card_pos]
            have hge : (EU ∩ G.edgeBoundary X).card - 1 ≤
                ((EU ∩ G.edgeBoundary X).erase e₀.1).card := Finset.pred_card_le_card_erase
            omega
          let b_rhs : Fin G.numV → ZMod 2 := fun u =>
            if hu : u ∈ U then
              b_U ⟨u, hu⟩ + if G.incident u e₀.1 then val else 0
            else 0
          obtain ⟨w₀, hw₀supp, hw₀sol⟩ :=
            lemma4_edge_subset_parity_solvable G U (EU.erase e₀.1) hcut_erase b_rhs
          let w : {e : Fin G.numE // e ∈ EU} → ZMod 2 :=
            fun e => if e = e₀ then val else w₀ e.1
          refine ⟨w, (hSU_mem w).mpr fun u => ?_, by simp [w]⟩
          have hsol := hw₀sol u.1 u.2
          have hbrhs : b_rhs u.1 = b_U u + if G.incident u.1 e₀.1 then val else 0 := by
            simp [b_rhs, u.2]
          rw [hbrhs] at hsol
          have hsum_w : (∑ e : {e : Fin G.numE // e ∈ EU}, A_U u e * w e) =
              (∑ e ∈ G.incEdges u.1, w₀ e) + (if G.incident u.1 e₀.1 then val else 0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
            have hfirst : A_U u e₀ * w e₀ = if G.incident u.1 e₀.1 then val else 0 := by
              by_cases hi : G.incident u.1 e₀.1 <;> simp [A_U, w, hi]
            have hrest : (∑ e ∈ Finset.univ.erase e₀, A_U u e * w e) =
                ∑ e ∈ G.incEdges u.1, w₀ e := by
              have h1 : (∑ e ∈ Finset.univ.erase e₀, A_U u e * w e) =
                  ∑ e ∈ EU.erase e₀.1, if G.incident u.1 e then w₀ e else 0 := by
                refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
                · intro e he
                  exact Finset.mem_erase.mpr
                    ⟨fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h), e.2⟩
                · intro e₁ _ e₂ _ h; exact Subtype.ext h
                · intro e he
                  have hne := (Finset.mem_erase.mp he).1
                  have heEU := (Finset.mem_erase.mp he).2
                  refine ⟨⟨e, heEU⟩, Finset.mem_erase.mpr
                    ⟨fun h => hne (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
                · intro e he
                  have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
                  by_cases hi : G.incident u.1 e.1 <;> simp [A_U, w, hne, hi]
              rw [h1]
              have h2 : ∑ e ∈ G.incEdges u.1, w₀ e =
                  ∑ e : Fin G.numE, if G.incident u.1 e then w₀ e else 0 := by
                unfold FinGraph.incEdges; rw [Finset.sum_filter]
              rw [h2]
              refine Finset.sum_subset (Finset.subset_univ _) fun e _ hne => ?_
              by_cases hi : G.incident u.1 e <;> simp [hw₀supp e hne, hi]
            rw [hfirst, hrest, add_comm]
          rw [hsum_w, hsol, add_assoc, zmod2_add_self, add_zero]
        have hSU_ne : S_U.Nonempty := by
          rcases hEUne with ⟨e₀, he₀⟩
          obtain ⟨w, hw, _⟩ := hSU_val ⟨e₀, he₀⟩ 0
          exact ⟨w, hw⟩
        have hSU_both : ∀ j : {e : Fin G.numE // e ∈ EU},
            (∃ w ∈ S_U, w j = 0) ∧ (∃ w' ∈ S_U, w' j = 1) :=
          fun j => ⟨hSU_val j 0, hSU_val j 1⟩
        let extFn : ({e : Fin G.numE // e ∈ EU} → ZMod 2) → (Fin G.numE → ℚ) :=
          fun w e => if h : e ∈ EU then zmod2ToRat (w ⟨e, h⟩) else st.x e
        let Y : Finset (Fin G.numE → ℚ) := S_U.image extFn
        have hY_ne : Y.Nonempty := hSU_ne.image extFn
        have hconv_and_notmem :=
          lemma3_partial_extension_mem_convexHull st.x EU hEUsub A_U b_U S_U hSU_mem hSU_ne hSU_both
        have hxConvY : st.x ∈ convexHull ℚ (Y : Set (Fin G.numE → ℚ)) := hconv_and_notmem.1
        have hxNotY : st.x ∉ Y := hconv_and_notmem.2 hEUne
        by_cases hUeq : U.card = st.l
        · -- **Subcase 2a (`U.card = st.l`):** Blue leaf step.
          let sFin : Finset (Fin G.numV) := st.sPrev ∪ U
          have hdisjSU : Disjoint st.sPrev U := Disjoint.mono_right hUsub st.hdisj
          have hsFin_card : sFin.card = G.numV / 2 := by
            rw [Finset.card_union_of_disjoint hdisjSU, hUeq, st.hsumL]
          let fBlue' : Finset (Fin G.numE) := st.fBlue ∪ fracCut G st.x U
          have hfBlue'_card : fBlue'.card ≤ (t + 1) * (G.numV / 2) := by
            dsimp only [fBlue']
            have h1 := Finset.card_union_le st.fBlue (fracCut G st.x U)
            have h2 := st.hblueCard
            have h3 := st.hsumL
            have hmul : (t + 1) * (G.numV / 2) = (t + 1) * st.sPrev.card + (t + 1) * U.card := by
              rw [← h3, hUeq]; ring
            omega
          have hbound_sub : G.edgeBoundary sFin ⊆ fBlue' ∪ st.fRed := by
            intro e heB
            by_cases heS : e ∈ fracSupport st.x
            · have hv1 : (G.endpoints e).1 ∈ fracVerts G st.x :=
                (mem_fracVerts G st.x _).mpr ⟨e, (G.mem_incEdges _ e).mpr (Or.inl rfl), heS⟩
              have hv2 : (G.endpoints e).2 ∈ fracVerts G st.x :=
                (mem_fracVerts G st.x _).mpr ⟨e, (G.mem_incEdges _ e).mpr (Or.inr rfl), heS⟩
              have hn1 : (G.endpoints e).1 ∉ st.sPrev := Finset.disjoint_right.mp st.hdisj hv1
              have hn2 : (G.endpoints e).2 ∉ st.sPrev := Finset.disjoint_right.mp st.hdisj hv2
              have heBU : e ∈ G.edgeBoundary U := by
                rw [G.mem_edgeBoundary]
                rcases (G.mem_edgeBoundary sFin e).mp heB with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨(Finset.mem_union.mp h1).resolve_left hn1,
                    fun h => h2 (Finset.mem_union_right _ h)⟩
                · exact Or.inr ⟨fun h => h1 (Finset.mem_union_right _ h),
                    (Finset.mem_union.mp h2).resolve_left hn2⟩
              exact Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heS, heBU⟩))
            · have hcov := st.hcover U hUsub e heB heS
              rcases Finset.mem_union.mp hcov with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
              · exact Finset.mem_union_right _ h2
          have hcut_ub : (G.edgeBoundary sFin).card ≤ (t + 1) * (G.numV / 2) + t * st.kRed := by
            have h1 := Finset.card_le_card hbound_sub
            have h2 := Finset.card_union_le fBlue' st.fRed
            have h3 := st.hredCard
            omega
          have hcut_lb : c * ((G.numV / 2 : ℕ) : ℚ) ≤ ((G.edgeBoundary sFin).card : ℚ) := by
            rw [← hsFin_card]
            exact hexp sFin (by rw [hsFin_card]; omega)
          have hred_ge : exactCertRedBound G.numV t c ≤ st.kRed := by
            unfold exactCertRedBound
            have htpos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast (show 0 < t by omega)
            rw [Nat.ceil_le, div_le_iff₀ htpos]
            have hcut_ubQ : ((G.edgeBoundary sFin).card : ℚ) ≤
                ((t + 1 : ℕ) : ℚ) * ((G.numV / 2 : ℕ) : ℚ) + (t : ℚ) * (st.kRed : ℚ) := by
              exact_mod_cast hcut_ub
            linarith
          let cs : List (HalfIntTree G.numE) := Y.toList.map HalfIntTree.leaf
          have hcs_ne : cs ≠ [] := by
            rcases hY_ne with ⟨y₀, hy₀⟩
            intro hnil
            have hmem := List.mem_map_of_mem (f := HalfIntTree.leaf) (Finset.mem_toList.mpr hy₀)
            rw [show Y.toList.map HalfIntTree.leaf = [] from hnil] at hmem
            exact List.not_mem_nil hmem
          refine ⟨.blue st.x cs, rfl, ?_, ?_⟩
          · simp only [IsAuxCertTree]
            refine ⟨hxP, st.hxH, hcs_ne, Or.inl fun ch hch => ?_⟩
            rcases List.mem_map.mp hch with ⟨y, _, rfl⟩
            exact ⟨y, rfl⟩
          · omega
        · -- **Subcase 2b (`U.card < st.l`):** Recursive blue step.
          have hUlt : U.card < st.l := by omega
          have hchildSpec : ∀ y : {y // y ∈ Y},
              ∃ T : HalfIntTree G.numE,
                T.root = y.1 ∧
                IsAuxCertTree (tseitinPolytope G) t T ∧
                exactCertRedBound G.numV t c ≤ st.kRed + minRedCount T := by
            rintro ⟨y, hyY⟩
            rcases Finset.mem_image.mp hyY with ⟨w, hwS, rfl⟩
            obtain ⟨st', hst'x, hst'k, hst'lt⟩ :=
              st.mkBlueChild U hUsub hUlt hUcut EU rfl hEUne hmax9 w ((hSU_mem w).mp hwS)
            rw [hcard] at hst'lt
            obtain ⟨T', hT'r, hT'aux, hT'bnd⟩ := ih (fracSupport st'.x).card hst'lt st' rfl
            rw [hst'x] at hT'r
            rw [hst'k] at hT'bnd
            exact ⟨T', hT'r, hT'aux, hT'bnd⟩
          choose childFn hchildRoot hchildAux hchildBnd using hchildSpec
          let cs : List (HalfIntTree G.numE) := Y.attach.toList.map childFn
          have hcs_ne : cs ≠ [] := by
            rcases hY_ne with ⟨y₀, hy₀⟩
            intro hnil
            have hmem := List.mem_map_of_mem (f := childFn)
              (Finset.mem_toList.mpr (Finset.mem_attach Y ⟨y₀, hy₀⟩))
            rw [show Y.attach.toList.map childFn = [] from hnil] at hmem
            exact List.not_mem_nil hmem
          have hroots_eq : (cs.map HalfIntTree.root).toFinset = Y := by
            ext y
            simp only [cs, List.mem_toFinset, List.mem_map]
            constructor
            · rintro ⟨_, ⟨⟨y', hy'⟩, _, rfl⟩, hyEq⟩
              rw [← hyEq, hchildRoot ⟨y', hy'⟩]
              exact hy'
            · intro hy
              exact ⟨childFn ⟨y, hy⟩,
                ⟨⟨y, hy⟩, Finset.mem_toList.mpr (Finset.mem_attach Y ⟨y, hy⟩), rfl⟩,
                hchildRoot ⟨y, hy⟩⟩
          have hxNotRoots : st.x ∉ cs.map HalfIntTree.root := by
            intro hmem
            have : st.x ∈ Y := hroots_eq ▸ List.mem_toFinset.mpr hmem
            exact hxNotY this
          refine ⟨.blue st.x cs, rfl, ?_, ?_⟩
          · simp only [IsAuxCertTree]
            refine ⟨hxP, st.hxH, hcs_ne, Or.inr ⟨?_, ?_, hxNotRoots⟩⟩
            · intro ch hch
              rcases List.mem_map.mp hch with ⟨y, _, rfl⟩
              exact hchildAux y
            · rw [hroots_eq]
              exact hxConvY
          · simp only [minRedCount]
            have hmin : exactCertRedBound G.numV t c - st.kRed ≤
                minRedCount.minRedCountList cs := by
              refine le_minRedCountList cs hcs_ne fun ch hch => ?_
              rcases List.mem_map.mp hch with ⟨y, _, rfl⟩
              have hb := hchildBnd y
              omega
            omega

/-- **Lemma 5 (Certificate Tree Existence):** For any odd-vertex graph `G` (`|V| ≥ 3`) with
rational edge expansion `c > t + 1` (`t ≥ 1`), there exists a valid `{0, 1/2}`-certificate tree
for `P_{TS(G)}` rooted at `(1/2) · 1` whose universal minimum red-depth is at least
`exactCertRedBound |V| t c = ⌈(c - (t + 1)) ⌊|V| / 2⌋ / t⌉`. -/
theorem lemma5_exists_valid_certTree {G : FinGraph} {t : ℕ} {c : ℚ}
    (ht : 1 ≤ t) (hodd : Odd G.numV) (hV3 : 3 ≤ G.numV) (hc : ((t + 1 : ℕ) : ℚ) < c)
    (hexp : HasRatEdgeExpansion G c) :
    ∃ T : HalfIntTree G.numE,
      T.root = allHalf G.numE ∧
      IsValidCertTree (tseitinPolytope G) t T ∧
      exactCertRedBound G.numV t c ≤ minRedCount T := by
  have hhalf_pos : 1 ≤ G.numV / 2 := by omega
  have hfracV : fracVerts G (allHalf G.numE) = Finset.univ := by
    ext v
    simp only [mem_fracVerts, fracSupport_allHalf, Finset.mem_univ, and_true, iff_true]
    have hex := hexp {v} (by simp; omega)
    rw [Finset.card_singleton, Nat.cast_one, mul_one, G.edgeBoundary_singleton] at hex
    have hdeg_pos : 0 < (G.incEdges v).card := by
      have : (0 : ℚ) < ((G.incEdges v).card : ℚ) := by
        have ht0 : (0 : ℚ) < ((t + 1 : ℕ) : ℚ) := by positivity
        linarith
      exact_mod_cast this
    exact Finset.card_pos.mp hdeg_pos
  have hcond8_root : ∀ U : Finset (Fin G.numV), U.Nonempty → U ⊆ fracVerts G (allHalf G.numE) →
      U.card ≤ G.numV / 2 → U.card < (fracCut G (allHalf G.numE) U).card := by
    intro U hUne _ hUl
    have hcut_eq : fracCut G (allHalf G.numE) U = G.edgeBoundary U := by
      ext e; simp [fracCut, fracSupport_allHalf]
    rw [hcut_eq]
    have hUpos : (0 : ℚ) < (U.card : ℚ) := by exact_mod_cast hUne.card_pos
    have hex := hexp U (by omega)
    have hgt : (U.card : ℚ) < ((G.edgeBoundary U).card : ℚ) := by
      have h1 : (1 : ℚ) < c := by
        have : (1 : ℚ) ≤ ((t + 1 : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ t + 1 by omega)
        linarith
      nlinarith
    exact_mod_cast hgt
  let st₀ : TseitinNodeState G t :=
    { x := allHalf G.numE
      l := G.numV / 2
      sPrev := ∅
      fBlue := ∅
      fRed := ∅
      kRed := 0
      hxH := allHalf_isHalfIntegral G.numE
      hlPos := hhalf_pos
      hdisj := Finset.disjoint_empty_left _
      hsumL := by simp
      hcond7 := fun v hnv => False.elim (hnv (by rw [hfracV]; exact Finset.mem_univ v))
      hcond8 := hcond8_root
      hblueCard := by simp
      hredCard := by simp
      hcover := fun _ _ e _ hne => False.elim (hne (by simp [fracSupport_allHalf])) }
  obtain ⟨T_A, hrootA, hauxA, hbndA⟩ :=
    exists_tseitin_auxCertTree ht hodd hexp (fracSupport st₀.x).card st₀ rfl
  refine ⟨pruneBlueLeaves T_A, ?_, pruneBlueLeaves_valid T_A hauxA, ?_⟩
  · rw [pruneBlueLeaves_root, hrootA]
  · rw [pruneBlueLeaves_minRedCount]
    simpa [st₀] using hbndA

/-- **Lemma 5 (General `t`-Rounding Operator Lower Bound):** For any `t`-rounding closure operator
`C` (`t ≥ 1`) whose iterates on `P_{TS(G)}` remain convex inside `[0, 1]^E` and contract,
`(1/2) · 1 ∈ C^{exactCertRedBound |V| t c}(P_{TS(G)})`, so `C^r(P_{TS(G)}) ≠ ∅` for all
`r ≤ exactCertRedBound |V| t c`. -/
theorem lemma5_tseitin_rank_lower_bound {G : FinGraph} {t : ℕ} {c : ℚ}
    (ht : 1 ≤ t) (hodd : Odd G.numV) (hV3 : 3 ≤ G.numV) (hc : ((t + 1 : ℕ) : ℚ) < c)
    (hexp : HasRatEdgeExpansion G c)
    {C : Set (Fin G.numE → ℚ) → Set (Fin G.numE → ℚ)}
    (hround : HasTRounding t C)
    (hprops : ∀ k, iterClosure C k (tseitinPolytope G) ⊆ unitCube G.numE ∧
      Convex ℚ (iterClosure C k (tseitinPolytope G)))
    (hstep : ∀ k, iterClosure C (k + 1) (tseitinPolytope G) ⊆
      iterClosure C k (tseitinPolytope G)) :
    allHalf G.numE ∈ iterClosure C (exactCertRedBound G.numV t c) (tseitinPolytope G) ∧
    ∀ r ≤ exactCertRedBound G.numV t c,
      iterClosure C r (tseitinPolytope G) ≠ integerHull (tseitinPolytope G) := by
  obtain ⟨T, hroot, hvalid, hbnd⟩ := lemma5_exists_valid_certTree ht hodd hV3 hc hexp
  have hmemT : T.root ∈ iterClosure C (minRedCount T) (tseitinPolytope G) :=
    certTree_root_mem_iterClosure ht hround hprops hstep T hvalid
  rw [hroot] at hmemT
  have hmem : allHalf G.numE ∈ iterClosure C (exactCertRedBound G.numV t c) (tseitinPolytope G) :=
    iterClosure_antitone hstep hbnd hmemT
  refine ⟨hmem, fun r hr heq => ?_⟩
  have hmem_r : allHalf G.numE ∈ iterClosure C r (tseitinPolytope G) :=
    iterClosure_antitone hstep hr hmem
  rw [heq, tseitinPolytope_integerHull_empty_of_odd hodd] at hmem_r
  exact Set.notMem_empty _ hmem_r

/-- **Theorem 1 (Repaired Exact Odd-`|V|` Bound for `tLC` and `tSC`):** If `|V|` is odd
(`|V| ≥ 3`) and `G` has edge expansion `c > t + 1` (`t ≥ 1`), then both the `t`-dimensional
lattice rank and the `t`-branch split rank of `P_{TS(G)}` are at least
`exactCertRedBound |V| t c + 1 = ⌈(c - (t + 1)) ⌊|V| / 2⌋ / t⌉ + 1`. -/
theorem theorem1_tseitin_tLatticeRank_lb {G : FinGraph} {t : ℕ} {c : ℚ}
    (ht : 1 ≤ t) (hodd : Odd G.numV) (hV3 : 3 ≤ G.numV) (hc : ((t + 1 : ℕ) : ℚ) < c)
    (hexp : HasRatEdgeExpansion G c) :
    exactCertRedBound G.numV t c + 1 ≤ closureRank (tLatticeClosure t) (tseitinPolytope G) ∧
    exactCertRedBound G.numV t c + 1 ≤ closureRank (tSplitClosure t) (tseitinPolytope G) := by
  have hsub := tseitinPolytope_subset_unitCube G
  have hconv := tseitinPolytope_convex G
  have hmem := (lemma5_tseitin_rank_lower_bound ht hodd hV3 hc hexp
    (theorem3_tLatticeClosure_hasTRounding ht)
    (fun k =>
      let p := iterClosure_tLatticeClosure_props t hsub hconv k
      ⟨p.2.2.1, p.1⟩)
    (iterClosure_tLatticeClosure_step t hsub hconv)).1
  have hnotI : allHalf G.numE ∉ integerHull (tseitinPolytope G) := by
    rw [tseitinPolytope_integerHull_empty_of_odd hodd]
    exact Set.notMem_empty _
  have hL : exactCertRedBound G.numV t c + 1 ≤
      closureRank (tLatticeClosure t) (tseitinPolytope G) :=
    closureRank_ge_of_mem_iterClosure (iterClosure_tLatticeClosure_step t hsub hconv)
      hmem hnotI ⟨ceilDiv G.numE t, theorem2_tLatticeClosure_iter_eq_integerHull ht hsub hconv⟩
  have hLS : closureRank (tLatticeClosure t) (tseitinPolytope G) ≤
      closureRank (tSplitClosure t) (tseitinPolytope G) :=
    closureRank_tLatticeClosure_le_tSplitClosure t hsub hconv
      ⟨ceilDiv G.numE t, theorem2_tSplitClosure_iter_eq_integerHull ht hsub hconv⟩
  exact ⟨hL, le_trans hL hLS⟩

/-- **Theorem 1 (`d`-Regular Specialization when `c ≤ 3t + 1`):** Under `c ≤ 3t + 1`, the repaired
bound recovers the paper's exact `(c - (t + 1)) |V| / (2t)` and `(c - (t + 1)) |E| / (dt)` forms. -/
theorem theorem1_regular_paper_form {G : FinGraph} {t d : ℕ} {c : ℚ}
    (ht : 1 ≤ t) (hd : 1 ≤ d) (hodd : Odd G.numV) (hV3 : 3 ≤ G.numV)
    (hreg : G.IsRegular d) (hc : ((t + 1 : ℕ) : ℚ) < c) (hc_ub : c ≤ (3 * t + 1 : ℚ))
    (hexp : HasRatEdgeExpansion G c) :
    ((c - ((t + 1 : ℕ) : ℚ)) * (G.numV : ℚ)) / (2 * (t : ℚ)) ≤
      (closureRank (tLatticeClosure t) (tseitinPolytope G) : ℚ) ∧
    ((c - ((t + 1 : ℕ) : ℚ)) * (G.numE : ℚ)) / ((d * t : ℕ) : ℚ) ≤
      (closureRank (tLatticeClosure t) (tseitinPolytope G) : ℚ) := by
  have hlb := (theorem1_tseitin_tLatticeRank_lb ht hodd hV3 hc hexp).1
  have hrec := exactCertRedBound_succ_ge_paper_formula hodd ht hc_ub
  have hV_lb : ((c - ((t + 1 : ℕ) : ℚ)) * (G.numV : ℚ)) / (2 * (t : ℚ)) ≤
      (closureRank (tLatticeClosure t) (tseitinPolytope G) : ℚ) :=
    le_trans hrec (by exact_mod_cast hlb)
  refine ⟨hV_lb, ?_⟩
  have hhand : (2 * G.numE : ℚ) = (d : ℚ) * (G.numV : ℚ) := by
    exact_mod_cast G.two_mul_numE_eq_of_isRegular hreg
  have hdpos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have htpos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast (show 0 < t by omega)
  have heq : ((c - ((t + 1 : ℕ) : ℚ)) * (G.numE : ℚ)) / ((d * t : ℕ) : ℚ) =
      ((c - ((t + 1 : ℕ) : ℚ)) * (G.numV : ℚ)) / (2 * (t : ℚ)) := by
    push_cast
    field_simp [ne_of_gt hdpos, ne_of_gt htpos]
    nlinarith [hhand]
  rw [heq]
  exact hV_lb

/-- **Corollary 1 (Split Rank Lower Bound, `t = 1`):** If `|V|` is odd (`|V| ≥ 3`) and `G` has
edge expansion `c > 2`, then the split rank of `P_{TS(G)}` is at least
`exactCertRedBound |V| 1 c + 1 = ⌈(c - 2) ⌊|V| / 2⌋⌉ + 1`. -/
theorem corollary1_tseitin_splitRank_lb {G : FinGraph} {c : ℚ}
    (hodd : Odd G.numV) (hV3 : 3 ≤ G.numV) (hc : (2 : ℚ) < c)
    (hexp : HasRatEdgeExpansion G c) :
    exactCertRedBound G.numV 1 c + 1 ≤ closureRank splitClosure (tseitinPolytope G) :=
  (theorem1_tseitin_tLatticeRank_lb (t := 1) le_rfl hodd hV3 (by simpa using hc) hexp).2

/-! ## Section 2: Complete Graph `K_{2m+1}` Witness & `[DD21-E4]` `K_9` Counterexample -/

/-- Ordered edge pairs `{(u, v) ∈ Fin N × Fin N | u < v}` of `K_N`. -/
def completeEdgePairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- The finite complete simple graph `K_N` on `Fin N` (`(completeGraph N).numV = N` definitionally). -/
noncomputable def completeGraph (N : ℕ) : FinGraph :=
  let eqv : {p : Fin N × Fin N // p ∈ completeEdgePairs N} ≃ Fin (completeEdgePairs N).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (completeEdgePairs N))
  { numV := N
    numE := (completeEdgePairs N).card
    endpoints := fun e => (eqv.symm e).1
    no_loop := fun e => ne_of_lt (Finset.mem_filter.mp (eqv.symm e).2).2 }

/-- `completeGraph N` is simple. -/
theorem completeGraph_isSimple (N : ℕ) : (completeGraph N).IsSimple := by
  intro e₁ e₂ hpair
  let eqv : {p : Fin N × Fin N // p ∈ completeEdgePairs N} ≃ Fin (completeEdgePairs N).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (completeEdgePairs N))
  have hlt1 : (eqv.symm e₁).1.1 < (eqv.symm e₁).1.2 := (Finset.mem_filter.mp (eqv.symm e₁).2).2
  have hlt2 : (eqv.symm e₂).1.1 < (eqv.symm e₂).1.2 := (Finset.mem_filter.mp (eqv.symm e₂).2).2
  have hpair' : ({(eqv.symm e₁).1.1, (eqv.symm e₁).1.2} : Finset (Fin N)) =
      {(eqv.symm e₂).1.1, (eqv.symm e₂).1.2} := hpair
  have h1mem : (eqv.symm e₁).1.1 ∈ ({(eqv.symm e₂).1.1, (eqv.symm e₂).1.2} : Finset (Fin N)) := by
    rw [← hpair']; exact Finset.mem_insert_self _ _
  have h2mem : (eqv.symm e₁).1.2 ∈ ({(eqv.symm e₂).1.1, (eqv.symm e₂).1.2} : Finset (Fin N)) := by
    rw [← hpair']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem h2mem
  have hp_eq : (eqv.symm e₁).1 = (eqv.symm e₂).1 := by
    apply Prod.ext
    · rcases h1mem with h | h
      · exact h
      · rcases h2mem with h' | h'
        · have : (eqv.symm e₁).1.1 < (eqv.symm e₁).1.1 :=
            lt_trans hlt1 (h'.symm ▸ lt_of_lt_of_le hlt2 h.symm.le)
          exact absurd this (lt_irrefl _)
        · exact absurd (h.trans h'.symm) (ne_of_lt hlt1)
    · rcases h2mem with h | h
      · rcases h1mem with h' | h'
        · exact absurd (h'.trans h.symm) (ne_of_lt hlt1)
        · have : (eqv.symm e₂).1.1 < (eqv.symm e₂).1.1 :=
            calc
              (eqv.symm e₂).1.1 < (eqv.symm e₂).1.2 := hlt2
              _ = (eqv.symm e₁).1.1 := h'.symm
              _ < (eqv.symm e₁).1.2 := hlt1
              _ = (eqv.symm e₂).1.1 := h
          exact absurd this (lt_irrefl _)
      · exact h
  exact eqv.symm.injective (Subtype.ext hp_eq)

/-- Exact edge-boundary size of any subset `S` in `K_N`: `|∂(S)| = |S| * (N - |S|)`. -/
theorem completeGraph_edgeBoundary_card (N : ℕ) (S : Finset (Fin (completeGraph N).numV)) :
    ((completeGraph N).edgeBoundary S).card = S.card * (N - S.card) := by
  let eqv : {p : Fin N × Fin N // p ∈ completeEdgePairs N} ≃ Fin (completeEdgePairs N).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (completeEdgePairs N))
  have hbij : ((completeGraph N).edgeBoundary S).card = (S ×ˢ Sᶜ).card := by
    refine Finset.card_bij
      (fun e _ =>
        if ((completeGraph N).endpoints e).1 ∈ S then (completeGraph N).endpoints e
        else (((completeGraph N).endpoints e).2, ((completeGraph N).endpoints e).1))
      ?_ ?_ ?_
    · intro e he
      have hcond := ((completeGraph N).mem_edgeBoundary S e).mp he
      rw [Finset.mem_product, Finset.mem_compl]
      rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, ↓reduceIte, h2, not_false_eq_true, and_self]
      · simp only [h1, ↓reduceIte, h2, not_false_eq_true, and_self]
    · intro e₁ _ e₂ _ heq
      have hpair : ({((completeGraph N).endpoints e₁).1, ((completeGraph N).endpoints e₁).2} :
            Finset (Fin (completeGraph N).numV)) =
          {((completeGraph N).endpoints e₂).1, ((completeGraph N).endpoints e₂).2} := by
        split_ifs at heq with h1 h2 h2
        · rw [heq]
        · have hfst := congrArg Prod.fst heq
          have hsnd := congrArg Prod.snd heq
          dsimp only at hfst hsnd
          rw [hfst, hsnd, Finset.pair_comm]
        · have hfst := congrArg Prod.fst heq
          have hsnd := congrArg Prod.snd heq
          dsimp only at hfst hsnd
          rw [← hfst, ← hsnd, Finset.pair_comm]
        · have hfst := congrArg Prod.fst heq
          have hsnd := congrArg Prod.snd heq
          dsimp only at hfst hsnd
          rw [hfst, hsnd]
      exact completeGraph_isSimple N e₁ e₂ hpair
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1S, h2nS⟩
      rw [Finset.mem_compl] at h2nS
      let p' : Fin N × Fin N := p
      have hne : p'.1 ≠ p'.2 := fun h => h2nS (h ▸ h1S)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpMem : p' ∈ completeEdgePairs N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        let e : Fin (completeGraph N).numE := eqv ⟨p', hpMem⟩
        have hend : (completeGraph N).endpoints e = p :=
          congrArg Subtype.val (eqv.symm_apply_apply ⟨p', hpMem⟩)
        refine ⟨e, ((completeGraph N).mem_edgeBoundary S e).mpr (Or.inl ?_), ?_⟩
        · rw [hend]; exact ⟨h1S, h2nS⟩
        · rw [hend]; simp only [h1S, ↓reduceIte]
      · have hpMem : (p'.2, p'.1) ∈ completeEdgePairs N :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        let e : Fin (completeGraph N).numE := eqv ⟨(p'.2, p'.1), hpMem⟩
        have hend : (completeGraph N).endpoints e = (p.2, p.1) :=
          congrArg Subtype.val (eqv.symm_apply_apply ⟨(p'.2, p'.1), hpMem⟩)
        refine ⟨e, ((completeGraph N).mem_edgeBoundary S e).mpr (Or.inr ?_), ?_⟩
        · rw [hend]; exact ⟨h2nS, h1S⟩
        · rw [hend]; simp only [h2nS, ↓reduceIte]
  rw [hbij, Finset.card_product, Finset.card_compl, Fintype.card_fin]
  rfl

/-- Odd complete graph `K_{2m + 1}` has exact rational edge expansion `m + 1`. -/
theorem completeGraph_odd_edgeExpansion (m : ℕ) :
    HasRatEdgeExpansion (completeGraph (2 * m + 1)) ((m + 1 : ℕ) : ℚ) := by
  intro S hhalf
  rw [completeGraph_edgeBoundary_card]
  have hle : S.card ≤ m := by change 2 * S.card ≤ 2 * m + 1 at hhalf; omega
  have hnat : (m + 1) * S.card ≤ S.card * (2 * m + 1 - S.card) := by
    rw [mul_comm (m + 1) S.card]
    exact Nat.mul_le_mul_left S.card (by omega)
  exact_mod_cast hnat

/-- **`K_{2m + 1}` Witness Theorem:** For all `t ≥ 1` and `m ≥ t + 1`, the Tseitin polytope of
`K_{2m + 1}` has `tLC`-rank and `tSC`-rank at least `ceilDiv ((m - t) * m) t + 1`. -/
theorem completeGraph_odd_rank_lb {m t : ℕ} (ht : 1 ≤ t) (hm : t + 1 ≤ m) :
    ceilDiv ((m - t) * m) t + 1 ≤
      closureRank (tLatticeClosure t) (tseitinPolytope (completeGraph (2 * m + 1))) ∧
    ceilDiv ((m - t) * m) t + 1 ≤
      closureRank (tSplitClosure t) (tseitinPolytope (completeGraph (2 * m + 1))) := by
  have hodd : Odd (completeGraph (2 * m + 1)).numV := ⟨m, rfl⟩
  have hV3 : 3 ≤ (completeGraph (2 * m + 1)).numV := by change 3 ≤ 2 * m + 1; omega
  have hc : ((t + 1 : ℕ) : ℚ) < ((m + 1 : ℕ) : ℚ) := by exact_mod_cast (show t + 1 < m + 1 by omega)
  have hlb := theorem1_tseitin_tLatticeRank_lb ht hodd hV3 hc (completeGraph_odd_edgeExpansion m)
  have hbd : exactCertRedBound (2 * m + 1) t ((m + 1 : ℕ) : ℚ) = ceilDiv ((m - t) * m) t := by
    rw [exactCertRedBound_natCast ht (by omega)]
    have h1 : m + 1 - (t + 1) = m - t := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    rw [h1, h2]
  change exactCertRedBound (2 * m + 1) t ((m + 1 : ℕ) : ℚ) + 1 ≤ _ ∧
      exactCertRedBound (2 * m + 1) t ((m + 1 : ℕ) : ℚ) + 1 ≤ _ at hlb
  rw [hbd] at hlb
  exact hlb

/-- **`[DD21-E4]` `K_9` Odd-`|V|` Counterexample Witness:** On `K_9` (`|V| = 9`, `t = 1`, `c = 5`),
the graph has expansion `5` and the repaired exact Theorem 1 certificate bound is `12 + 1 = 13`,
strictly below the paper's un-floored `(5 - 2) * 9 / 2 = 27 / 2 = 13.5`. -/
theorem k9_odd_v_bound_witness :
    HasRatEdgeExpansion (completeGraph 9) (5 : ℚ) ∧
    exactCertRedBound 9 1 (5 : ℚ) = 12 ∧
    ((exactCertRedBound 9 1 (5 : ℚ) + 1 : ℕ) : ℚ) < (((5 : ℚ) - 2) * 9) / 2 ∧
    13 ≤ closureRank splitClosure (tseitinPolytope (completeGraph 9)) := by
  have hexp : HasRatEdgeExpansion (completeGraph 9) (5 : ℚ) :=
    completeGraph_odd_edgeExpansion 4
  have hbd : exactCertRedBound 9 1 (5 : ℚ) = 12 := by
    have := exactCertRedBound_natCast (V := 9) (t := 1) (cN := 5) le_rfl (by omega)
    simpa [ceilDiv] using this
  have hlt : ((exactCertRedBound 9 1 (5 : ℚ) + 1 : ℕ) : ℚ) < (((5 : ℚ) - 2) * 9) / 2 := by
    rw [hbd]; norm_num
  have hlb := (completeGraph_odd_rank_lb (m := 4) (t := 1) le_rfl (by omega)).2
  have h13 : ceilDiv ((4 - 1) * 4) 1 + 1 = 13 := by decide
  rw [h13] at hlb
  exact ⟨hexp, hbd, hlt, hlb⟩

/-! ## Section 3: Deterministic 3-Regime Simple-Graph Blow-Up `H = G_{simple}[K_r] \ {w_0}` -/

/-- Underlying simple-graph adjacency obtained by collapsing parallel edges of an `UrqGraph`. -/
def urqSimpleAdj (G₀ : UrqGraph) (u v : Fin G₀.numV) : Prop :=
  u ≠ v ∧ ∃ e : Fin G₀.numE, G₀.endpoints e = (u, v) ∨ G₀.endpoints e = (v, u)

/-- Symmetry of `urqSimpleAdj`. -/
theorem urqSimpleAdj_symm {G₀ : UrqGraph} {u v : Fin G₀.numV} (h : urqSimpleAdj G₀ u v) :
    urqSimpleAdj G₀ v u :=
  ⟨h.1.symm, h.2.imp fun _ he => he.symm⟩

/-- Number of neighbors of `u` in the collapsed simple graph is at most `G₀.degree u`. -/
theorem card_urqSimpleAdj_le_degree (G₀ : UrqGraph) (u : Fin G₀.numV) :
    letI := Classical.decPred (fun v : Fin G₀.numV => urqSimpleAdj G₀ u v)
    (Finset.univ.filter fun v : Fin G₀.numV => urqSimpleAdj G₀ u v).card ≤ G₀.degree u := by
  classical
  let nbrs := Finset.univ.filter fun v : Fin G₀.numV => urqSimpleAdj G₀ u v
  by_cases hemp : nbrs = ∅
  · change nbrs.card ≤ G₀.degree u
    rw [hemp]; simp
  · have hne : nbrs.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    rcases hne with ⟨v₀, hv₀⟩
    rcases (Finset.mem_filter.mp hv₀).2.2 with ⟨eDef, _⟩
    have hpick : ∀ v ∈ nbrs, ∃ e ∈ G₀.incEdges u,
        G₀.endpoints e = (u, v) ∨ G₀.endpoints e = (v, u) := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2.2 with ⟨e, he⟩
      refine ⟨e, (G₀.mem_incEdges u e).mpr ?_, he⟩
      rcases he with h | h <;> simp [h]
    choose f hfI hfEnd using hpick
    have hinj : ∀ v₁ (h₁ : v₁ ∈ nbrs) v₂ (h₂ : v₂ ∈ nbrs), f v₁ h₁ = f v₂ h₂ → v₁ = v₂ := by
      intro v₁ h₁ v₂ h₂ heq
      have hne1 : u ≠ v₁ := (Finset.mem_filter.mp h₁).2.1
      have hne2 : u ≠ v₂ := (Finset.mem_filter.mp h₂).2.1
      have he1 := hfEnd v₁ h₁
      have he2 := hfEnd v₂ h₂
      rw [heq] at he1
      rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
      · rw [h1] at h2; exact (Prod.mk.inj h2).2
      · rw [h1] at h2; exact False.elim (hne2 (Prod.mk.inj h2).1)
      · rw [h1] at h2; exact False.elim (hne1 (Prod.mk.inj h2).1.symm)
      · rw [h1] at h2; exact (Prod.mk.inj h2).1
    change nbrs.card ≤ (G₀.incEdges u).card
    exact Finset.card_le_card_of_injOn (fun v => if h : v ∈ nbrs then f v h else eDef)
      (fun v hv => by
        have hv' : v ∈ nbrs := Finset.mem_coe.mp hv
        simp only [hv', ↓reduceDIte]
        exact Finset.mem_coe.mpr (hfI v hv'))
      (fun v₁ h₁ v₂ h₂ heq => by
        simp only [Finset.mem_coe] at h₁ h₂
        simp only [h₁, h₂, ↓reduceDIte] at heq
        exact hinj v₁ h₁ v₂ h₂ heq)

/-- Simple-graph boundary of `A` in `G_{simple}`: ordered pairs `(u, v) ∈ A × Aᶜ` with
`urqSimpleAdj G₀ u v`. -/
noncomputable def urqSimpleCut (G₀ : UrqGraph) (A : Finset (Fin G₀.numV)) :
    Finset (Fin G₀.numV × Fin G₀.numV) :=
  letI := Classical.decPred (fun p : Fin G₀.numV × Fin G₀.numV => urqSimpleAdj G₀ p.1 p.2)
  (A ×ˢ Aᶜ).filter fun p => urqSimpleAdj G₀ p.1 p.2

/-- Complement symmetry of `urqSimpleCut`: `|urqSimpleCut G₀ Aᶜ| = |urqSimpleCut G₀ A|`. -/
theorem card_urqSimpleCut_compl (G₀ : UrqGraph) (A : Finset (Fin G₀.numV)) :
    (urqSimpleCut G₀ Aᶜ).card = (urqSimpleCut G₀ A).card := by
  classical
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    unfold urqSimpleCut at hp ⊢
    rcases Finset.mem_filter.mp hp with ⟨hprod, hadj⟩
    rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
    rw [Finset.mem_compl] at h1 h2
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
    exact ⟨⟨by simpa using h2, h1⟩, urqSimpleAdj_symm hadj⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro p hp
    unfold urqSimpleCut at hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, hadj⟩
    rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
    rw [Finset.mem_compl] at h2
    refine ⟨(p.2, p.1), ?_, rfl⟩
    unfold urqSimpleCut
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, not_not]
    exact ⟨⟨h2, h1⟩, urqSimpleAdj_symm hadj⟩

/-- Collapsing an `8`-regular multigraph divides every edge boundary by at most `8`:
`|(G₀.edgeBoundary A)| ≤ 8 * |(urqSimpleCut G₀ A)|`. -/
theorem urq_edgeBoundary_le_eight_mul_simpleCut {G₀ : UrqGraph} (hreg : G₀.IsRegular 8)
    (A : Finset (Fin G₀.numV)) :
    (G₀.edgeBoundary A).card ≤ 8 * (urqSimpleCut G₀ A).card := by
  classical
  let mapEdge : Fin G₀.numE → Fin G₀.numV × Fin G₀.numV := fun e =>
    if (G₀.endpoints e).1 ∈ A then G₀.endpoints e else ((G₀.endpoints e).2, (G₀.endpoints e).1)
  have hmaps : ∀ e ∈ G₀.edgeBoundary A, mapEdge e ∈ urqSimpleCut G₀ A := by
    intro e he
    have hcond := (Finset.mem_filter.mp he).2
    unfold urqSimpleCut
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
    rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hm : mapEdge e = ((G₀.endpoints e).1, (G₀.endpoints e).2) := by simp [mapEdge, h1]
      rw [hm]
      exact ⟨⟨h1, h2⟩, ⟨G₀.no_loop e, e, Or.inl rfl⟩⟩
    · have hm : mapEdge e = ((G₀.endpoints e).2, (G₀.endpoints e).1) := by simp [mapEdge, h1]
      rw [hm]
      exact ⟨⟨h2, h1⟩, ⟨(G₀.no_loop e).symm, e, Or.inr rfl⟩⟩
  have hfiber : ∀ p ∈ urqSimpleCut G₀ A,
      ((G₀.edgeBoundary A).filter fun e => mapEdge e = p).card ≤ 8 := by
    intro p _
    have hsub : ((G₀.edgeBoundary A).filter fun e => mapEdge e = p) ⊆ G₀.incEdges p.1 := by
      intro e he
      have heq : mapEdge e = p := (Finset.mem_filter.mp he).2
      rw [G₀.mem_incEdges]
      unfold mapEdge at heq
      split_ifs at heq
      · left; exact congrArg Prod.fst heq
      · right; exact congrArg Prod.fst heq
    calc
      ((G₀.edgeBoundary A).filter fun e => mapEdge e = p).card
          ≤ (G₀.incEdges p.1).card := Finset.card_le_card hsub
      _ = 8 := hreg p.1
  calc
    (G₀.edgeBoundary A).card
        = ∑ p ∈ urqSimpleCut G₀ A,
            ((G₀.edgeBoundary A).filter fun e => mapEdge e = p).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _p ∈ urqSimpleCut G₀ A, 8 := Finset.sum_le_sum hfiber
    _ = 8 * (urqSimpleCut G₀ A).card := by simp [mul_comm]

/-- Blow-up cluster index `v / r : Fin V` for `v : Fin (V * r - 1)`. -/
def blowupCluster {V r : ℕ} (hr : 1 ≤ r) (v : Fin (V * r - 1)) : Fin V :=
  ⟨v.val / r, by
    have hlt : v.val < V * r := by omega
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [mul_comm] using hlt)⟩

/-- Adjacency predicate in the deleted-vertex lexicographic blow-up `H = G_{simple}[K_r] \ {w_0}`. -/
def blowupAdj (G₀ : UrqGraph) (r : ℕ) (hr : 1 ≤ r) (x y : Fin (G₀.numV * r - 1)) : Prop :=
  x ≠ y ∧
    (blowupCluster hr x = blowupCluster hr y ∨
      urqSimpleAdj G₀ (blowupCluster hr x) (blowupCluster hr y))

/-- Ordered edge pairs `{(x, y) | x < y ∧ blowupAdj x y}` of `H = G_{simple}[K_r] \ {w_0}`. -/
noncomputable def blowupEdgePairs (G₀ : UrqGraph) (r : ℕ) (hr : 1 ≤ r) :
    Finset (Fin (G₀.numV * r - 1) × Fin (G₀.numV * r - 1)) :=
  letI := Classical.decPred
    (fun p : Fin (G₀.numV * r - 1) × Fin (G₀.numV * r - 1) =>
      p.1 < p.2 ∧ blowupAdj G₀ r hr p.1 p.2)
  Finset.univ.filter fun p => p.1 < p.2 ∧ blowupAdj G₀ r hr p.1 p.2

/-- Membership characterization of `blowupEdgePairs`. -/
theorem mem_blowupEdgePairs {G₀ : UrqGraph} {r : ℕ} {hr : 1 ≤ r}
    {p : Fin (G₀.numV * r - 1) × Fin (G₀.numV * r - 1)} :
    p ∈ blowupEdgePairs G₀ r hr ↔ p.1 < p.2 ∧ blowupAdj G₀ r hr p.1 p.2 := by
  dsimp only [blowupEdgePairs]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Deterministic Blow-Up Simple Graph `H = G_{simple}[K_r] \ {w_0}`** on `|V(G₀)| * r - 1`
vertices (with `numV = G₀.numV * r - 1` definitionally). -/
noncomputable def simpleBlowupGraph (G₀ : UrqGraph) (r : ℕ) (hr : 1 ≤ r) : FinGraph :=
  let eqv : {p // p ∈ blowupEdgePairs G₀ r hr} ≃ Fin (blowupEdgePairs G₀ r hr).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (blowupEdgePairs G₀ r hr))
  { numV := G₀.numV * r - 1
    numE := (blowupEdgePairs G₀ r hr).card
    endpoints := fun e => (eqv.symm e).1
    no_loop := fun e => ne_of_lt (mem_blowupEdgePairs.mp (eqv.symm e).2).1 }

/-- `simpleBlowupGraph G₀ r hr` is simple. -/
theorem simpleBlowupGraph_isSimple (G₀ : UrqGraph) (r : ℕ) (hr : 1 ≤ r) :
    (simpleBlowupGraph G₀ r hr).IsSimple := by
  intro e₁ e₂ hpair
  let eqv : {p // p ∈ blowupEdgePairs G₀ r hr} ≃ Fin (blowupEdgePairs G₀ r hr).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (blowupEdgePairs G₀ r hr))
  have hlt1 : (eqv.symm e₁).1.1 < (eqv.symm e₁).1.2 := (mem_blowupEdgePairs.mp (eqv.symm e₁).2).1
  have hlt2 : (eqv.symm e₂).1.1 < (eqv.symm e₂).1.2 := (mem_blowupEdgePairs.mp (eqv.symm e₂).2).1
  have hpair' : ({(eqv.symm e₁).1.1, (eqv.symm e₁).1.2} : Finset (Fin (G₀.numV * r - 1))) =
      {(eqv.symm e₂).1.1, (eqv.symm e₂).1.2} := hpair
  have h1mem : (eqv.symm e₁).1.1 ∈
      ({(eqv.symm e₂).1.1, (eqv.symm e₂).1.2} : Finset (Fin (G₀.numV * r - 1))) := by
    rw [← hpair']; exact Finset.mem_insert_self _ _
  have h2mem : (eqv.symm e₁).1.2 ∈
      ({(eqv.symm e₂).1.1, (eqv.symm e₂).1.2} : Finset (Fin (G₀.numV * r - 1))) := by
    rw [← hpair']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem h2mem
  have hp_eq : (eqv.symm e₁).1 = (eqv.symm e₂).1 := by
    apply Prod.ext
    · rcases h1mem with h | h
      · exact h
      · rcases h2mem with h' | h'
        · have : (eqv.symm e₁).1.1 < (eqv.symm e₁).1.1 :=
            lt_trans hlt1 (h'.symm ▸ lt_of_lt_of_le hlt2 h.symm.le)
          exact absurd this (lt_irrefl _)
        · exact absurd (h.trans h'.symm) (ne_of_lt hlt1)
    · rcases h2mem with h | h
      · rcases h1mem with h' | h'
        · exact absurd (h'.trans h.symm) (ne_of_lt hlt1)
        · have : (eqv.symm e₂).1.1 < (eqv.symm e₂).1.1 :=
            calc
              (eqv.symm e₂).1.1 < (eqv.symm e₂).1.2 := hlt2
              _ = (eqv.symm e₁).1.1 := h'.symm
              _ < (eqv.symm e₁).1.2 := hlt1
              _ = (eqv.symm e₂).1.1 := h
          exact absurd this (lt_irrefl _)
      · exact h
  exact eqv.symm.injective (Subtype.ext hp_eq)

/-- Each cluster `C_u = {x : Fin (V * r - 1) | x / r = u}` has cardinality `r` if `u.val + 1 < V`
and `r - 1` if `u.val + 1 = V`. -/
theorem card_blowupCluster {V r : ℕ} (hr : 1 ≤ r) (u : Fin V) :
    (Finset.univ.filter fun x : Fin (V * r - 1) => blowupCluster hr x = u).card =
      if u.val + 1 = V then r - 1 else r := by
  classical
  let Cu := Finset.univ.filter fun x : Fin (V * r - 1) => blowupCluster hr x = u
  by_cases hlast : u.val + 1 = V
  · simp only [hlast, ↓reduceIte]
    have hbij : Cu.card = (Finset.univ : Finset (Fin (r - 1))).card := by
      refine Finset.card_bij
        (fun x hx => ⟨x.val % r, by
          have hdiv : x.val / r = u.val := congrArg Fin.val (Finset.mem_filter.mp hx).2
          have hdm := Nat.div_add_mod x.val r
          have hlt : x.val < V * r - 1 := x.isLt
          have hVr : V * r = u.val * r + r := by
            calc
              V * r = (u.val + 1) * r := congrArg (· * r) hlast.symm
              _ = u.val * r + r := by ring
          have hmul : r * (x.val / r) = u.val * r := by rw [hdiv, mul_comm]
          omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ h₁ x₂ h₂ heq => by
          apply Fin.ext
          have hd1 : x₁.val / r = u.val := congrArg Fin.val (Finset.mem_filter.mp h₁).2
          have hd2 : x₂.val / r = u.val := congrArg Fin.val (Finset.mem_filter.mp h₂).2
          have hm : x₁.val % r = x₂.val % r := congrArg Fin.val heq
          have h1 := Nat.div_add_mod x₁.val r
          have h2 := Nat.div_add_mod x₂.val r
          have hmul1 : r * (x₁.val / r) = r * u.val := by rw [hd1]
          have hmul2 : r * (x₂.val / r) = r * u.val := by rw [hd2]
          omega)
        (fun j _ => by
          have hlt : r * u.val + j.val < V * r - 1 := by
            have hVr : V * r = r * u.val + r := by
              calc
                V * r = (u.val + 1) * r := congrArg (· * r) hlast.symm
                _ = r * u.val + r := by ring
            have hj := j.isLt
            omega
          let x : Fin (V * r - 1) := ⟨r * u.val + j.val, hlt⟩
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩, Fin.ext ?_⟩
          · change (r * u.val + j.val) / r = u.val
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
          · change (r * u.val + j.val) % r = j.val
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)])
    simpa using hbij
  · simp only [hlast, ↓reduceIte]
    have hbij : Cu.card = (Finset.univ : Finset (Fin r)).card := by
      refine Finset.card_bij
        (fun x _ => ⟨x.val % r, Nat.mod_lt _ (by omega)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ h₁ x₂ h₂ heq => by
          apply Fin.ext
          have hd1 : x₁.val / r = u.val := congrArg Fin.val (Finset.mem_filter.mp h₁).2
          have hd2 : x₂.val / r = u.val := congrArg Fin.val (Finset.mem_filter.mp h₂).2
          have hm : x₁.val % r = x₂.val % r := congrArg Fin.val heq
          have h1 := Nat.div_add_mod x₁.val r
          have h2 := Nat.div_add_mod x₂.val r
          have hmul1 : r * (x₁.val / r) = r * u.val := by rw [hd1]
          have hmul2 : r * (x₂.val / r) = r * u.val := by rw [hd2]
          omega)
        (fun j _ => by
          have hlt : r * u.val + j.val < V * r - 1 := by
            have hu2 : u.val + 2 ≤ V := by omega
            have hmul : (u.val + 2) * r ≤ V * r := Nat.mul_le_mul_right r hu2
            have hexp : (u.val + 2) * r = r * u.val + r + r := by ring
            have hj := j.isLt
            omega
          let x : Fin (V * r - 1) := ⟨r * u.val + j.val, hlt⟩
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩, Fin.ext ?_⟩
          · change (r * u.val + j.val) / r = u.val
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
          · change (r * u.val + j.val) % r = j.val
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt])
    simpa using hbij

/-- Ordered boundary pairs `(x, y) ∈ S × Sᶜ` adjacent in `simpleBlowupGraph G₀ r hr`. -/
noncomputable def blowupBoundaryPairs (G₀ : UrqGraph) (r : ℕ) (hr : 1 ≤ r)
    (S : Finset (Fin (G₀.numV * r - 1))) :
    Finset (Fin (G₀.numV * r - 1) × Fin (G₀.numV * r - 1)) :=
  letI := Classical.decPred
    (fun p : Fin (G₀.numV * r - 1) × Fin (G₀.numV * r - 1) => blowupAdj G₀ r hr p.1 p.2)
  (S ×ˢ Sᶜ).filter fun p => blowupAdj G₀ r hr p.1 p.2

/-- Membership characterization of `blowupBoundaryPairs`. -/
theorem mem_blowupBoundaryPairs {G₀ : UrqGraph} {r : ℕ} {hr : 1 ≤ r}
    {S : Finset (Fin (G₀.numV * r - 1))}
    {p : Fin (G₀.numV * r - 1) × Fin (G₀.numV * r - 1)} :
    p ∈ blowupBoundaryPairs G₀ r hr S ↔ p.1 ∈ S ∧ p.2 ∉ S ∧ blowupAdj G₀ r hr p.1 p.2 := by
  dsimp only [blowupBoundaryPairs]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, and_assoc]

/-- Bijection between `H.edgeBoundary S` and ordered boundary pairs `(x, y) ∈ S × Sᶜ` with
`blowupAdj G₀ r hr x y`. -/
theorem card_simpleBlowupGraph_edgeBoundary (G₀ : UrqGraph) (r : ℕ) (hr : 1 ≤ r)
    (S : Finset (Fin (G₀.numV * r - 1))) :
    ((simpleBlowupGraph G₀ r hr).edgeBoundary S).card =
      (blowupBoundaryPairs G₀ r hr S).card := by
  let eqv : {p // p ∈ blowupEdgePairs G₀ r hr} ≃ Fin (blowupEdgePairs G₀ r hr).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (blowupEdgePairs G₀ r hr))
  let hend : Fin (simpleBlowupGraph G₀ r hr).numE →
      Fin (G₀.numV * r - 1) × Fin (G₀.numV * r - 1) :=
    (simpleBlowupGraph G₀ r hr).endpoints
  have hadj_symm : ∀ {x y}, blowupAdj G₀ r hr x y → blowupAdj G₀ r hr y x := by
    rintro x y ⟨hne, hcl | hadj⟩
    · exact ⟨hne.symm, Or.inl hcl.symm⟩
    · exact ⟨hne.symm, Or.inr (urqSimpleAdj_symm hadj)⟩
  refine Finset.card_bij
    (fun e _ => if (hend e).1 ∈ S then hend e else ((hend e).2, (hend e).1))
    ?_ ?_ ?_
  · intro e he
    have hcond : ((hend e).1 ∈ S ∧ (hend e).2 ∉ S) ∨ ((hend e).1 ∉ S ∧ (hend e).2 ∈ S) :=
      ((simpleBlowupGraph G₀ r hr).mem_edgeBoundary S e).mp he
    have hadj : blowupAdj G₀ r hr (hend e).1 (hend e).2 :=
      (mem_blowupEdgePairs.mp (eqv.symm e).2).2
    rw [mem_blowupBoundaryPairs]
    rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, ↓reduceIte, h2, not_false_eq_true, true_and]
      exact hadj
    · simp only [h1, ↓reduceIte, h2, not_false_eq_true, true_and]
      exact hadj_symm hadj
  · intro e₁ _ e₂ _ heq
    have hpair : ({(hend e₁).1, (hend e₁).2} : Finset (Fin (G₀.numV * r - 1))) =
        {(hend e₂).1, (hend e₂).2} := by
      split_ifs at heq with h1 h2 h2
      · rw [heq]
      · have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        dsimp only at hfst hsnd
        rw [hfst, hsnd, Finset.pair_comm]
      · have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        dsimp only at hfst hsnd
        rw [← hfst, ← hsnd, Finset.pair_comm]
      · have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        dsimp only at hfst hsnd
        rw [hfst, hsnd]
    exact simpleBlowupGraph_isSimple G₀ r hr e₁ e₂ hpair
  · intro p hp
    rcases mem_blowupBoundaryPairs.mp hp with ⟨h1S, h2nS, hadj⟩
    rcases lt_or_gt_of_ne hadj.1 with hlt | hgt
    · have hpMem : p ∈ blowupEdgePairs G₀ r hr := mem_blowupEdgePairs.mpr ⟨hlt, hadj⟩
      let e : Fin (simpleBlowupGraph G₀ r hr).numE := eqv ⟨p, hpMem⟩
      have hsym : hend e = p := congrArg Subtype.val (eqv.symm_apply_apply ⟨p, hpMem⟩)
      refine ⟨e, ((simpleBlowupGraph G₀ r hr).mem_edgeBoundary S e).mpr (Or.inl ?_), ?_⟩
      · change (hend e).1 ∈ S ∧ (hend e).2 ∉ S
        rw [hsym]; exact ⟨h1S, h2nS⟩
      · rw [hsym]; simp only [h1S, ↓reduceIte]
    · have hpMem : (p.2, p.1) ∈ blowupEdgePairs G₀ r hr :=
        mem_blowupEdgePairs.mpr ⟨hgt, hadj_symm hadj⟩
      let e : Fin (simpleBlowupGraph G₀ r hr).numE := eqv ⟨(p.2, p.1), hpMem⟩
      have hsym : hend e = (p.2, p.1) :=
        congrArg Subtype.val (eqv.symm_apply_apply ⟨(p.2, p.1), hpMem⟩)
      refine ⟨e, ((simpleBlowupGraph G₀ r hr).mem_edgeBoundary S e).mpr (Or.inr ?_), ?_⟩
      · change (hend e).1 ∉ S ∧ (hend e).2 ∈ S
        rw [hsym]; exact ⟨h2nS, h1S⟩
      · rw [hsym]; simp only [h2nS, ↓reduceIte]

/-- Maximum degree bound for the blow-up of an `8`-regular graph: `Δ(H) ≤ 9 * r - 1`. -/
theorem simpleBlowupGraph_isBoundedDeg {G₀ : UrqGraph} (hreg : G₀.IsRegular 8)
    {r : ℕ} (hr : 1 ≤ r) :
    (simpleBlowupGraph G₀ r hr).IsBoundedDeg (9 * r - 1) := by
  classical
  intro xRaw
  let x : Fin (G₀.numV * r - 1) := xRaw
  have hdeg : (simpleBlowupGraph G₀ r hr).degree xRaw =
      (blowupBoundaryPairs G₀ r hr {x}).card := by
    calc
      (simpleBlowupGraph G₀ r hr).degree xRaw
          = ((simpleBlowupGraph G₀ r hr).edgeBoundary {xRaw}).card := by
            dsimp only [FinGraph.degree]
            rw [← FinGraph.edgeBoundary_singleton]
      _ = (blowupBoundaryPairs G₀ r hr {x}).card :=
            card_simpleBlowupGraph_edgeBoundary G₀ r hr {x}
  rw [hdeg]
  let u := blowupCluster hr x
  let intNbrs := (Finset.univ.filter fun y : Fin (G₀.numV * r - 1) =>
      blowupCluster hr y = u).erase x
  let extNbrs := Finset.univ.filter fun y : Fin (G₀.numV * r - 1) =>
      urqSimpleAdj G₀ u (blowupCluster hr y)
  have hsub : blowupBoundaryPairs G₀ r hr {x} ⊆ ({x} ×ˢ (intNbrs ∪ extNbrs)) := by
    intro p hp
    rcases mem_blowupBoundaryPairs.mp hp with ⟨hx, _, hne, hcl | hadj⟩
    · have hp1 : p.1 = x := Finset.mem_singleton.mp hx
      rw [hp1] at hne hcl
      refine Finset.mem_product.mpr ⟨hx, Finset.mem_union_left _ ?_⟩
      exact Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl.symm⟩⟩
    · have hp1 : p.1 = x := Finset.mem_singleton.mp hx
      rw [hp1] at hadj
      refine Finset.mem_product.mpr ⟨hx, Finset.mem_union_right _ ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
  have hint_le : intNbrs.card ≤ r - 1 := by
    have hcl := card_blowupCluster (V := G₀.numV) hr u
    have hxIn : x ∈ Finset.univ.filter fun y : Fin (G₀.numV * r - 1) => blowupCluster hr y = u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [Finset.card_erase_of_mem hxIn, hcl]
    split_ifs <;> omega
  have hext_le : extNbrs.card ≤ 8 * r := by
    let nbrU := Finset.univ.filter fun v : Fin G₀.numV => urqSimpleAdj G₀ u v
    have hmaps : ∀ y ∈ extNbrs, blowupCluster hr y ∈ nbrU := fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
    have hcard := Finset.card_eq_sum_card_fiberwise hmaps
    have hfib : ∀ v ∈ nbrU, (extNbrs.filter fun y => blowupCluster hr y = v).card ≤ r := by
      intro v _
      calc
        (extNbrs.filter fun y => blowupCluster hr y = v).card
            ≤ (Finset.univ.filter fun y : Fin (G₀.numV * r - 1) => blowupCluster hr y = v).card :=
              Finset.card_le_card fun y hy =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
        _ ≤ r := by rw [card_blowupCluster hr v]; split_ifs <;> omega
    have hnbr_le : nbrU.card ≤ 8 := by
      calc
        nbrU.card ≤ G₀.degree u := card_urqSimpleAdj_le_degree G₀ u
        _ = 8 := hreg u
    calc
      extNbrs.card = ∑ v ∈ nbrU, (extNbrs.filter fun y => blowupCluster hr y = v).card := hcard
      _ ≤ ∑ _v ∈ nbrU, r := Finset.sum_le_sum hfib
      _ = nbrU.card * r := by simp
      _ ≤ 8 * r := Nat.mul_le_mul_right r hnbr_le
  calc
    (blowupBoundaryPairs G₀ r hr {x}).card
        ≤ ({x} ×ˢ (intNbrs ∪ extNbrs)).card := Finset.card_le_card hsub
    _ = (intNbrs ∪ extNbrs).card := by rw [Finset.card_product, Finset.card_singleton, one_mul]
    _ ≤ intNbrs.card + extNbrs.card := Finset.card_union_le _ _
    _ ≤ (r - 1) + 8 * r := Nat.add_le_add hint_le hext_le
    _ = 9 * r - 1 := by omega

/-- **3-Regime Edge Expansion of `H = G_{simple}[K_r] \ {w_0}` (Replacing `[Ell11]`):**
For any `8`-regular `1/80`-expander `G₀` on `2 * m` vertices and odd `r = 2 * 3841 * (t + 2) + 1`,
every subset `S` with `2 * |S| ≤ 2 * m * r - 1` has `|∂_H(S)| ≥ (t + 2) * |S|`. -/
theorem simpleBlowupGraph_edgeExpansion_three_regimes {G₀ : UrqGraph} {m t : ℕ}
    (hV : G₀.numV = 2 * m) (hreg : G₀.IsRegular 8) (hexp : HasEdgeExpansion G₀ (1 / 80 : ℝ)) :
    let h := 3841 * (t + 2)
    let r := 2 * h + 1
    let hr : 1 ≤ r := by omega
    HasRatEdgeExpansion (simpleBlowupGraph G₀ r hr) ((t + 2 : ℕ) : ℚ) := by
  classical
  intro h r hr Sraw hhalfRaw
  let S : Finset (Fin (G₀.numV * r - 1)) := Sraw
  have hhalf : 2 * S.card ≤ G₀.numV * r - 1 := hhalfRaw
  have hS_ub : S.card ≤ m * r - 1 := by
    have hN : G₀.numV * r - 1 = 2 * (m * r) - 1 := by rw [hV]; ring_nf
    have hhalf' : 2 * S.card ≤ 2 * (m * r) - 1 := le_trans hhalf hN.le
    omega
  let C : Fin G₀.numV → Finset (Fin (G₀.numV * r - 1)) :=
    fun u => Finset.univ.filter fun x => blowupCluster hr x = u
  let s : Fin G₀.numV → ℕ := fun u => (S ∩ C u).card
  let A : Finset (Fin G₀.numV) := Finset.univ.filter fun u => (C u).card ≤ 2 * s u
  let B : Finset (Fin G₀.numV) := Aᶜ
  let SA : ℕ := ∑ u ∈ A, s u
  let SB : ℕ := ∑ u ∈ B, s u
  let OA : ℕ := ∑ u ∈ A, ((C u).card - s u)
  have hS_eq : S.card = SA + SB := by
    have hfib : S.card = ∑ u : Fin G₀.numV, s u := by
      rw [Finset.card_eq_sum_card_fiberwise (f := blowupCluster hr) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1; ext x; simp [C, Finset.mem_filter, Finset.mem_inter]
    rw [hfib]
    exact (Finset.sum_add_sum_compl A s).symm
  have hCu_ge : ∀ u : Fin G₀.numV, 2 * h ≤ (C u).card := by
    intro u
    have hc := card_blowupCluster (V := G₀.numV) hr u
    change (C u).card = _ at hc
    rw [hc]; split_ifs <;> omega
  have hCu_le : ∀ u : Fin G₀.numV, (C u).card ≤ r := by
    intro u
    have hc := card_blowupCluster (V := G₀.numV) hr u
    change (C u).card = _ at hc
    rw [hc]; split_ifs <;> omega
  have hsu_le : ∀ u : Fin G₀.numV, s u ≤ (C u).card :=
    fun u => Finset.card_le_card Finset.inter_subset_right
  have hsA_ge_h : ∀ u ∈ A, h ≤ s u := fun u hu =>
    Nat.le_of_mul_le_mul_left (le_trans (hCu_ge u) (Finset.mem_filter.mp hu).2) (by decide)
  have hoB_ge_h : ∀ u ∈ B, h ≤ (C u).card - s u := by
    intro u hu
    have h1 : 2 * s u < (C u).card := by
      by_contra hle
      push Not at hle
      exact (Finset.mem_compl.mp hu) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    have h2 : 2 * h ≤ (C u).card := hCu_ge u
    have h3 : (C u).card ≤ 2 * ((C u).card - s u) := by
      generalize (C u).card = a, s u = b at h1 ⊢
      omega
    exact Nat.le_of_mul_le_mul_left (le_trans h2 h3) (by decide)
  let P_all := blowupBoundaryPairs G₀ r hr S
  let P_int := P_all.filter fun p => blowupCluster hr p.1 = blowupCluster hr p.2
  let P_cross := P_all.filter fun p =>
    blowupCluster hr p.1 ∈ A ∧ blowupCluster hr p.2 ∈ B
  have hP_disj : Disjoint P_int P_cross := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have heq := (Finset.mem_filter.mp h1).2
    have hAB := (Finset.mem_filter.mp h2).2
    rw [heq] at hAB
    exact (Finset.mem_compl.mp hAB.2) hAB.1
  have hP_sub : P_int ∪ P_cross ⊆ P_all :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hE_ge : P_int.card + P_cross.card ≤ ((simpleBlowupGraph G₀ r hr).edgeBoundary S).card := by
    rw [card_simpleBlowupGraph_edgeBoundary, ← Finset.card_union_of_disjoint hP_disj]
    exact Finset.card_le_card hP_sub
  -- Bound 1: `h * (SB + OA) ≤ P_int.card`.
  have hPint_ge : h * (SB + OA) ≤ P_int.card := by
    have hfib : P_int.card = ∑ u : Fin G₀.numV, s u * ((C u).card - s u) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p => blowupCluster hr p.1) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hset : (P_int.filter fun p => blowupCluster hr p.1 = u) =
          (S ∩ C u) ×ˢ (C u \ S) := by
        ext p
        simp only [P_int, P_all, mem_blowupBoundaryPairs, Finset.mem_filter, Finset.mem_product,
          Finset.mem_inter, Finset.mem_sdiff, C, blowupAdj, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨⟨hp1S, hp2nS, _⟩, hcl⟩, hcl1⟩
          exact ⟨⟨hp1S, hcl1⟩, ⟨hcl.symm.trans hcl1, hp2nS⟩⟩
        · rintro ⟨⟨hp1S, hcl1⟩, ⟨hcl2, hp2nS⟩⟩
          have hne : p.1 ≠ p.2 := fun heq => hp2nS (heq ▸ hp1S)
          exact ⟨⟨⟨hp1S, hp2nS, hne, Or.inl (hcl1.trans hcl2.symm)⟩, hcl1.trans hcl2.symm⟩, hcl1⟩
      rw [hset, Finset.card_product]
      have hsdiff : (C u \ S).card = (C u).card - s u := by
        have h1 : C u \ S = C u \ (S ∩ C u) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        rw [h1, Finset.card_sdiff_of_subset Finset.inter_subset_right]
      rw [hsdiff]
    rw [hfib, ← Finset.sum_add_sum_compl A (fun u => s u * ((C u).card - s u))]
    have hA_part : h * OA ≤ ∑ u ∈ A, s u * ((C u).card - s u) := by
      dsimp only [OA]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun u hu => Nat.mul_le_mul_right _ (hsA_ge_h u hu)
    have hB_part : h * SB ≤ ∑ u ∈ B, s u * ((C u).card - s u) := by
      dsimp only [SB]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (hoB_ge_h u hu)
    have hadd : h * (SB + OA) = h * OA + h * SB := by ring
    change h * (SB + OA) ≤ (∑ u ∈ A, s u * ((C u).card - s u)) +
      ∑ u ∈ B, s u * ((C u).card - s u)
    omega
  -- Bound 2: `h ^ 2 * (urqSimpleCut G₀ A).card ≤ P_cross.card`.
  have hPcross_ge : h ^ 2 * (urqSimpleCut G₀ A).card ≤ P_cross.card := by
    have hfib : P_cross.card =
        ∑ uv ∈ urqSimpleCut G₀ A, s uv.1 * ((C uv.2).card - s uv.2) := by
      have hmaps : ∀ p ∈ P_cross,
          (blowupCluster hr p.1, blowupCluster hr p.2) ∈ urqSimpleCut G₀ A := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpAll, h1A, h2B⟩
        rcases mem_blowupBoundaryPairs.mp hpAll with ⟨_, _, _, hcl | hadj⟩
        · exfalso; rw [hcl] at h1A; exact (Finset.mem_compl.mp h2B) h1A
        · unfold urqSimpleCut
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1A, h2B⟩, hadj⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun uv huv => ?_
      have huv_p : uv ∈ A ×ˢ Aᶜ ∧ urqSimpleAdj G₀ uv.1 uv.2 := by
        unfold urqSimpleCut at huv; exact Finset.mem_filter.mp huv
      have huv_AB := Finset.mem_product.mp huv_p.1
      have huv_adj : urqSimpleAdj G₀ uv.1 uv.2 := huv_p.2
      have hset : (P_cross.filter fun p => (blowupCluster hr p.1, blowupCluster hr p.2) = uv) =
          (S ∩ C uv.1) ×ˢ (C uv.2 \ S) := by
        ext p
        simp only [P_cross, P_all, mem_blowupBoundaryPairs, Finset.mem_filter, Finset.mem_product,
          Finset.mem_inter, Finset.mem_sdiff, C, blowupAdj, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨⟨hp1S, hp2nS, _⟩, _⟩, hcl⟩
          have h1 := congrArg Prod.fst hcl
          have h2 := congrArg Prod.snd hcl
          exact ⟨⟨hp1S, h1⟩, ⟨h2, hp2nS⟩⟩
        · rintro ⟨⟨hp1S, hcl1⟩, ⟨hcl2, hp2nS⟩⟩
          have hne : p.1 ≠ p.2 := fun heq => hp2nS (heq ▸ hp1S)
          refine ⟨⟨⟨hp1S, hp2nS, hne, Or.inr (by rw [hcl1, hcl2]; exact huv_adj)⟩,
            hcl1.symm ▸ huv_AB.1, hcl2.symm ▸ huv_AB.2⟩, Prod.ext hcl1 hcl2⟩
      rw [hset, Finset.card_product]
      have hsdiff : (C uv.2 \ S).card = (C uv.2).card - s uv.2 := by
        have h1 : C uv.2 \ S = C uv.2 \ (S ∩ C uv.2) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        rw [h1, Finset.card_sdiff_of_subset Finset.inter_subset_right]
      rw [hsdiff]
    rw [hfib]
    calc
      h ^ 2 * (urqSimpleCut G₀ A).card
          = ∑ _uv ∈ urqSimpleCut G₀ A, h * h := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]; ring
      _ ≤ ∑ uv ∈ urqSimpleCut G₀ A, s uv.1 * ((C uv.2).card - s uv.2) := by
            refine Finset.sum_le_sum fun uv huv => ?_
            have huv_AB : uv.1 ∈ A ∧ uv.2 ∈ Aᶜ := by
              unfold urqSimpleCut at huv
              exact Finset.mem_product.mp (Finset.mem_filter.mp huv).1
            exact Nat.mul_le_mul (hsA_ge_h uv.1 huv_AB.1) (hoB_ge_h uv.2 huv_AB.2)
  -- Simple-graph `1/640`-expansion on `G₀`.
  have hsimple_exp : ∀ X : Finset (Fin G₀.numV), X.card ≤ m →
      X.card ≤ 640 * (urqSimpleCut G₀ X).card := by
    intro X hXm
    have hhalfX : 2 * X.card ≤ G₀.numV := by
      calc
        2 * X.card ≤ 2 * m := by omega
        _ = G₀.numV := hV.symm
    have hR := hexp X hhalfX
    have h80 : X.card ≤ 80 * (G₀.edgeBoundary X).card := by
      have hR' : (X.card : ℝ) ≤ ((80 * (G₀.edgeBoundary X).card : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hR'
    have h8 := urq_edgeBoundary_le_eight_mul_simpleCut hreg X
    omega
  -- Common `SA ≤ r * A.card` and `SA + OA ≥ r * A.card - 1` bounds.
  have hSA_le : SA ≤ r * A.card := by
    calc
      SA ≤ ∑ _u ∈ A, r := Finset.sum_le_sum fun u _ => le_trans (hsu_le u) (hCu_le u)
      _ = r * A.card := by simp [mul_comm]
  have hSA_OA_ge : r * A.card - 1 ≤ SA + OA := by
    have hsum : SA + OA = ∑ u ∈ A, (C u).card := by
      dsimp only [SA, OA]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Nat.add_sub_of_le (hsu_le u)
    rw [hsum]
    have hdiff : ∑ u ∈ A, (r - (C u).card) ≤ 1 := by
      have hle_last : ∑ u ∈ A, (r - (C u).card) ≤
          ∑ u : Fin G₀.numV, if u.val + 1 = G₀.numV then (1 : ℕ) else 0 := by
        refine le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ A)) ?_
        refine Finset.sum_le_sum fun u _ => ?_
        have hc := card_blowupCluster (V := G₀.numV) hr u
        change (C u).card = _ at hc
        rw [hc]
        split_ifs <;> omega
      have h1 : (∑ u : Fin G₀.numV, if u.val + 1 = G₀.numV then (1 : ℕ) else 0) ≤ 1 := by
        by_cases hV0 : G₀.numV = 0
        · have : Finset.univ = (∅ : Finset (Fin G₀.numV)) := by
            ext u; exact False.elim (by have := u.isLt; omega)
          simp [this]
        · let uLast : Fin G₀.numV := ⟨G₀.numV - 1, by omega⟩
          rw [Finset.sum_eq_single uLast]
          · change (if G₀.numV - 1 + 1 = G₀.numV then (1 : ℕ) else 0) ≤ 1
            split_ifs <;> omega
          · intro u _ hne
            have hneq : u.val + 1 ≠ G₀.numV := fun h =>
              hne (Fin.ext (by change u.val = G₀.numV - 1; omega))
            simp [hneq]
          · intro h; exact False.elim (h (Finset.mem_univ uLast))
      exact le_trans hle_last h1
    have hsum_add : (∑ u ∈ A, (C u).card) + ∑ u ∈ A, (r - (C u).card) = r * A.card := by
      rw [← Finset.sum_add_distrib]
      have hconst : ∑ u ∈ A, ((C u).card + (r - (C u).card)) = ∑ _u ∈ A, r :=
        Finset.sum_congr rfl fun u _ => Nat.add_sub_of_le (hCu_le u)
      rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  -- Prove pure-`ℕ` bound `(t + 2) * S.card ≤ |(H.edgeBoundary S)|` across the 3 regimes.
  have hnat_bound : (t + 2) * S.card ≤ ((simpleBlowupGraph G₀ r hr).edgeBoundary S).card := by
    have hKB : (t + 2) * SB ≤ P_int.card := by
      have h1 : (t + 2) * SB ≤ h * SB := Nat.mul_le_mul_right SB (by dsimp only [h]; omega)
      have h2 : h * SB ≤ h * (SB + OA) := Nat.mul_le_mul_left h (Nat.le_add_right SB OA)
      omega
    have hconst_quad : (t + 2) * r * 1280 ≤ h ^ 2 := by
      dsimp only [r, h]
      nlinarith
    by_cases hR1 : A.card ≤ m
    · -- Regime 1: `|A| ≤ m`.
      have hA_cut := hsimple_exp A hR1
      have hKA : (t + 2) * SA ≤ P_cross.card := by
        calc
          (t + 2) * SA ≤ (t + 2) * (r * A.card) := Nat.mul_le_mul_left _ hSA_le
          _ = (t + 2) * r * A.card := by ring
          _ ≤ (t + 2) * r * (640 * (urqSimpleCut G₀ A).card) := Nat.mul_le_mul_left _ hA_cut
          _ = ((t + 2) * r * 640) * (urqSimpleCut G₀ A).card := by ring
          _ ≤ ((t + 2) * r * 1280) * (urqSimpleCut G₀ A).card :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
          _ ≤ h ^ 2 * (urqSimpleCut G₀ A).card := Nat.mul_le_mul_right _ hconst_quad
          _ ≤ P_cross.card := hPcross_ge
      have hmul : (t + 2) * S.card = (t + 2) * SA + (t + 2) * SB := by rw [hS_eq]; ring
      omega
    · by_cases hR2 : 4 * m ≤ 3 * A.card
      · -- Regime 2: `3 |A| ≥ 4m`.
        have hOA_ge : r * (A.card - m) ≤ OA := by
          have hm_pos : 1 ≤ m := by
            have hA_le : A.card ≤ 2 * m := by
              simpa [Fintype.card_fin, hV] using Finset.card_le_univ A
            omega
          have hmr_pos : 1 ≤ m * r := Nat.mul_pos hm_pos (by omega)
          have hrA_pos : 1 ≤ r * A.card := Nat.mul_pos (by omega) (by omega)
          have hSA_le_mr : SA + 1 ≤ r * m := by
            have h1 : SA ≤ m * r - 1 := by omega
            have h2 : m * r = r * m := mul_comm m r
            omega
          have hrm_add : r * A.card ≤ r * m + OA := by
            calc
              r * A.card = (r * A.card - 1) + 1 := (Nat.sub_add_cancel hrA_pos).symm
              _ ≤ (SA + OA) + 1 := Nat.add_le_add_right hSA_OA_ge 1
              _ = (SA + 1) + OA := by ring
              _ ≤ r * m + OA := Nat.add_le_add_right hSA_le_mr OA
          rw [Nat.mul_sub_left_distrib]
          exact Nat.sub_le_of_le_add (by rwa [add_comm])
        have h3OA : S.card ≤ 3 * OA := by
          have h1 : m * r ≤ r * (3 * (A.card - m)) := by
            rw [mul_comm m r]
            exact Nat.mul_le_mul_left r (by omega)
          have h2 : 3 * (r * (A.card - m)) = r * (3 * (A.card - m)) := by ring
          have h3 : 3 * (r * (A.card - m)) ≤ 3 * OA := Nat.mul_le_mul_left 3 hOA_ge
          omega
        have h3E : 3 * ((t + 2) * S.card) ≤ 3 * P_int.card := by
          have h1 : h * S.card ≤ 3 * (h * OA) := by
            calc
              h * S.card ≤ h * (3 * OA) := Nat.mul_le_mul_left h h3OA
              _ = 3 * (h * OA) := by ring
          have h2 : h * OA ≤ P_int.card :=
            le_trans (Nat.mul_le_mul_left h (Nat.le_add_left OA SB)) hPint_ge
          have h3 : 3 * (t + 2) ≤ h := by dsimp only [h]; omega
          have h4 : 3 * ((t + 2) * S.card) = (3 * (t + 2)) * S.card := by ring
          have h5 : (3 * (t + 2)) * S.card ≤ h * S.card := Nat.mul_le_mul_right S.card h3
          omega
        omega
      · -- Regime 3: `m < |A| < 4m / 3`.
        have hBcard : B.card = 2 * m - A.card := by
          dsimp only [B]
          have hc : Aᶜ.card = G₀.numV - A.card := by rw [Finset.card_compl, Fintype.card_fin]
          omega
        have hBm : B.card ≤ m := by omega
        have hB_cut := hsimple_exp B hBm
        rw [card_urqSimpleCut_compl] at hB_cut
        have hA_cut : A.card ≤ 1280 * (urqSimpleCut G₀ A).card := by omega
        have hKA : (t + 2) * SA ≤ P_cross.card := by
          calc
            (t + 2) * SA ≤ (t + 2) * (r * A.card) := Nat.mul_le_mul_left _ hSA_le
            _ = (t + 2) * r * A.card := by ring
            _ ≤ (t + 2) * r * (1280 * (urqSimpleCut G₀ A).card) := Nat.mul_le_mul_left _ hA_cut
            _ = (t + 2) * r * 1280 * (urqSimpleCut G₀ A).card := by ring
            _ ≤ h ^ 2 * (urqSimpleCut G₀ A).card := Nat.mul_le_mul_right _ hconst_quad
            _ ≤ P_cross.card := hPcross_ge
        have hmul : (t + 2) * S.card = (t + 2) * SA + (t + 2) * SB := by rw [hS_eq]; ring
        omega
  exact_mod_cast hnat_bound

/-- **0-BB Deterministic Expander Family for Tseitin Polytopes:**
For every `t ≥ 1` and `m ≥ 80`, letting `r = 2 * 3841 * (t + 2) + 1`, there exists a simple
graph `H` on odd `N = 2mr - 1` vertices with `Δ(H) ≤ 9r - 1`, `|E(H)| ≤ (9r - 1) m r`,
edge expansion `≥ t + 2`, and `tLC`/`tSC` rank of `P_{TS(H)}` at least `ceilDiv (mr - 1) t + 1`. -/
theorem exists_zeroBB_tseitin_expander_rank {t m : ℕ} (ht : 1 ≤ t) (hm : 80 ≤ m) :
    let r := 2 * (3841 * (t + 2)) + 1
    ∃ H : FinGraph,
      H.IsSimple ∧
      H.numV = 2 * m * r - 1 ∧
      Odd H.numV ∧
      H.IsBoundedDeg (9 * r - 1) ∧
      H.numE ≤ (9 * r - 1) * m * r ∧
      HasRatEdgeExpansion H ((t + 2 : ℕ) : ℚ) ∧
      ceilDiv (m * r - 1) t + 1 ≤ closureRank (tLatticeClosure t) (tseitinPolytope H) ∧
      ceilDiv (m * r - 1) t + 1 ≤ closureRank (tSplitClosure t) (tseitinPolytope H) := by
  intro r
  have hr : 1 ≤ r := by dsimp only [r]; omega
  obtain ⟨G₀, hV, _, hreg, _, hexp⟩ := urquhart87_exists_linear_expander_family m hm
  let H := simpleBlowupGraph G₀ r hr
  have hHV : H.numV = 2 * m * r - 1 := by
    change G₀.numV * r - 1 = 2 * m * r - 1; rw [hV]
  have h2mr : 2 * m * r = 2 * (m * r) := by ring
  have hmr_pos : 1 ≤ m * r := Nat.mul_pos (by omega) (by omega)
  have hOdd : Odd H.numV := ⟨m * r - 1, by omega⟩
  have hDeg : H.IsBoundedDeg (9 * r - 1) := simpleBlowupGraph_isBoundedDeg hreg hr
  have hE_le : H.numE ≤ (9 * r - 1) * m * r := by
    have h2E := H.two_mul_numE_le_of_isBoundedDeg hDeg
    rw [hHV] at h2E
    have h1 : (9 * r - 1) * (2 * m * r - 1) ≤ 2 * ((9 * r - 1) * m * r) := by
      have : 2 * ((9 * r - 1) * m * r) = (9 * r - 1) * (2 * m * r) := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hExpH : HasRatEdgeExpansion H ((t + 2 : ℕ) : ℚ) :=
    simpleBlowupGraph_edgeExpansion_three_regimes hV hreg hexp
  have hV3 : 3 ≤ H.numV := by
    have h80r : 80 ≤ m * r := by nlinarith
    omega
  have hc : ((t + 1 : ℕ) : ℚ) < ((t + 2 : ℕ) : ℚ) := by exact_mod_cast (show t + 1 < t + 2 by omega)
  have hlb := theorem1_tseitin_tLatticeRank_lb ht hOdd hV3 hc hExpH
  have hbd : exactCertRedBound H.numV t ((t + 2 : ℕ) : ℚ) = ceilDiv (m * r - 1) t := by
    rw [exactCertRedBound_natCast ht (by omega), hHV]
    have hsub : t + 2 - (t + 1) = 1 := by omega
    have hdiv : (2 * m * r - 1) / 2 = m * r - 1 := by omega
    rw [hsub, one_mul, hdiv]
  rw [hbd] at hlb
  exact ⟨H, simpleBlowupGraph_isSimple G₀ r hr, hHV, hOdd, hDeg, hE_le, hExpH, hlb.1, hlb.2⟩

/-! ## Section 4: Zero-Coordinate Padding & Corollary 2 (`O_t(n)` Facets, `Ω_t(n)` Rank) -/

/-- Zero-padding map `ℚ^k → ℚ^n` (`k ≤ n`) appending `n - k` zeros. -/
def padZero {k n : ℕ} (_hk : k ≤ n) (x : Fin k → ℚ) : Fin n → ℚ :=
  fun i => if h : i.val < k then x ⟨i.val, h⟩ else 0

/-- Linear-map form of `padZero` over `ℚ`. -/
def padZeroLinearMap {k n : ℕ} (hk : k ≤ n) : (Fin k → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun := padZero hk
  map_add' x y := by
    funext i
    simp only [padZero, Pi.add_apply]
    split_ifs <;> simp
  map_smul' a x := by
    funext i
    simp only [padZero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- Prefix projection `ℚ^n → ℚ^k` (`k ≤ n`). -/
def projPrefix {k n : ℕ} (hk : k ≤ n) (x : Fin n → ℚ) : Fin k → ℚ :=
  fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

/-- Zero-padded polytope `P × {0}^{n - k} ⊆ ℚ^n`. -/
def padPolytope {k n : ℕ} (hk : k ≤ n) (P : Set (Fin k → ℚ)) : Set (Fin n → ℚ) :=
  {x | projPrefix hk x ∈ P ∧ ∀ j : Fin n, k ≤ j.val → x j = 0}

/-- `padPolytope hk P` equals the linear image `padZero hk '' P`. -/
theorem padPolytope_eq_image {k n : ℕ} (hk : k ≤ n) (P : Set (Fin k → ℚ)) :
    padPolytope hk P = padZero hk '' P := by
  ext x
  constructor
  · rintro ⟨hxP, hx0⟩
    refine ⟨projPrefix hk x, hxP, ?_⟩
    funext i
    unfold padZero projPrefix
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]
      exact (hx0 i (by omega)).symm
  · rintro ⟨y, hyP, rfl⟩
    refine ⟨?_, fun j hj => by
      have hnot : ¬ j.val < k := by omega
      simp [padZero, hnot]⟩
    have hproj : projPrefix hk (padZero hk y) = y := by
      funext i
      simp [projPrefix, padZero, i.isLt]
    rw [hproj]
    exact hyP

/-- `padPolytope` preserves containment in the unit cube. -/
theorem padPolytope_subset_unitCube {k n : ℕ} (hk : k ≤ n) {P : Set (Fin k → ℚ)}
    (hP : P ⊆ unitCube k) : padPolytope hk P ⊆ unitCube n := by
  intro x ⟨hxP, hx0⟩ i
  by_cases hi : i.val < k
  · exact hP hxP ⟨i.val, hi⟩
  · rw [hx0 i (by omega)]
    norm_num

/-- `padPolytope` preserves convexity. -/
theorem padPolytope_convex {k n : ℕ} (hk : k ≤ n) {P : Set (Fin k → ℚ)} (hP : Convex ℚ P) :
    Convex ℚ (padPolytope hk P) := by
  rw [padPolytope_eq_image]
  exact hP.linear_image (padZeroLinearMap hk)

/-- `padPolytope` preserves empty integer hull. -/
theorem padPolytope_integerHull_empty {k n : ℕ} (hk : k ≤ n) {P : Set (Fin k → ℚ)}
    (hemp : integerHull P = ∅) : integerHull (padPolytope hk P) = ∅ := by
  have h1 : padPolytope hk P ∩ integerPoints n = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hxP, _⟩ ⟨z, rfl⟩
    have hmem : projPrefix hk (fun i => (z i : ℚ)) ∈ integerHull P := by
      refine subset_convexHull ℚ _ ⟨hxP, ?_⟩
      refine ⟨fun i => z ⟨i.val, lt_of_lt_of_le i.isLt hk⟩, rfl⟩
    rw [hemp] at hmem
    exact Set.notMem_empty _ hmem
  unfold integerHull
  rw [h1, convexHull_empty]

/-- If `P = {x | A *ᵥ x ≤ b}` has `m` facets, then `padPolytope hk P` is defined by
`m + 2 * (n - k)` rational inequalities. -/
theorem padPolytope_has_facets {k n m : ℕ} (hk : k ≤ n) {P : Set (Fin k → ℚ)}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ) (hP : P = {x | A *ᵥ x ≤ b}) :
    ∃ (A' : Matrix (Fin (m + 2 * (n - k))) (Fin n) ℚ) (b' : Fin (m + 2 * (n - k)) → ℚ),
      padPolytope hk P = {x | A' *ᵥ x ≤ b'} := by
  let m' := m + 2 * (n - k)
  let A' : Matrix (Fin m') (Fin n) ℚ := fun r i =>
    if hr1 : r.val < m then
      if hi : i.val < k then A ⟨r.val, hr1⟩ ⟨i.val, hi⟩ else 0
    else if hr2 : r.val < m + (n - k) then
      if i.val = k + (r.val - m) then 1 else 0
    else
      if i.val = k + (r.val - (m + (n - k))) then -1 else 0
  let b' : Fin m' → ℚ := fun r =>
    if hr1 : r.val < m then b ⟨r.val, hr1⟩ else 0
  refine ⟨A', b', ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Pi.le_def, padPolytope, hP]
  constructor
  · rintro ⟨hxP, hx0⟩ r
    change (∑ i : Fin n, A' r i * x i) ≤ b' r
    by_cases hr1 : r.val < m
    · have hsum : ∑ i : Fin n, A' r i * x i = (A *ᵥ projPrefix hk x) ⟨r.val, hr1⟩ := by
        have hsub : (∑ i : Fin n, A' r i * x i) =
            ∑ i ∈ (Finset.univ.filter fun i : Fin n => i.val < k), A' r i * x i := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
          have hnot : ¬ i.val < k := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [A', hr1, hnot]
        rw [hsub]
        change _ = ∑ j : Fin k, A ⟨r.val, hr1⟩ j * projPrefix hk x j
        refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ _ i₂ _ h => Fin.ext (congrArg (fun z : Fin k => z.val) h))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          (fun i hi => by
            have hlt : i.val < k := (Finset.mem_filter.mp hi).2
            simp [A', hr1, hlt, projPrefix])
      rw [hsum]
      simp only [b', hr1, ↓reduceDIte]
      exact hxP ⟨r.val, hr1⟩
    · by_cases hr2 : r.val < m + (n - k)
      · let j : Fin n := ⟨k + (r.val - m), by omega⟩
        have hsum : ∑ i : Fin n, A' r i * x i = x j := by
          rw [Finset.sum_eq_single j]
          · simp [A', hr1, hr2, j]
          · intro i _ hne
            have hneV : i.val ≠ k + (r.val - m) := fun h => hne (Fin.ext h)
            simp [A', hr1, hr2, hneV]
          · intro h; exact False.elim (h (Finset.mem_univ j))
        rw [hsum, hx0 j (by change k ≤ k + (r.val - m); omega)]
        simp [b', hr1]
      · let j : Fin n := ⟨k + (r.val - (m + (n - k))), by omega⟩
        have hsum : ∑ i : Fin n, A' r i * x i = -x j := by
          rw [Finset.sum_eq_single j]
          · simp [A', hr1, hr2, j]
          · intro i _ hne
            have hneV : i.val ≠ k + (r.val - (m + (n - k))) := fun h => hne (Fin.ext h)
            simp [A', hr1, hr2, hneV]
          · intro h; exact False.elim (h (Finset.mem_univ j))
        rw [hsum, hx0 j (by change k ≤ k + (r.val - (m + (n - k))); omega)]
        simp [b', hr1]
  · intro hle
    refine ⟨fun row => ?_, fun j hj => ?_⟩
    · let r : Fin m' := ⟨row.val, by omega⟩
      have hr : (A' *ᵥ x) r ≤ b' r := hle r
      have hr1 : r.val < m := row.isLt
      have hsum : (A' *ᵥ x) r = (A *ᵥ projPrefix hk x) row := by
        change (∑ i : Fin n, A' r i * x i) = ∑ j : Fin k, A row j * projPrefix hk x j
        have hsub : (∑ i : Fin n, A' r i * x i) =
            ∑ i ∈ (Finset.univ.filter fun i : Fin n => i.val < k), A' r i * x i := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
          have hnot : ¬ i.val < k := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [A', hr1, hnot]
        rw [hsub]
        refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ _ i₂ _ h => Fin.ext (congrArg (fun z : Fin k => z.val) h))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          (fun i hi => by
            have hlt : i.val < k := (Finset.mem_filter.mp hi).2
            simp [A', hr1, hlt, projPrefix, r])
      rw [hsum] at hr
      simpa [b', hr1, r] using hr
    · let r1 : Fin m' := ⟨m + (j.val - k), by omega⟩
      let r2 : Fin m' := ⟨m + (n - k) + (j.val - k), by omega⟩
      have h1 : (A' *ᵥ x) r1 ≤ b' r1 := hle r1
      have h2 : (A' *ᵥ x) r2 ≤ b' r2 := hle r2
      have hsum1 : (A' *ᵥ x) r1 = x j := by
        change ∑ i : Fin n, A' r1 i * x i = x j
        have hn1 : ¬ r1.val < m := by change ¬ (m + (j.val - k) < m); omega
        have hn2 : r1.val < m + (n - k) := by change m + (j.val - k) < m + (n - k); omega
        have heqV : k + (r1.val - m) = j.val := by change k + (m + (j.val - k) - m) = j.val; omega
        rw [Finset.sum_eq_single j]
        · simp [A', hn1, hn2, heqV]
        · intro i _ hne
          have hneV : i.val ≠ k + (r1.val - m) := fun h => hne (Fin.ext (h.trans heqV))
          simp [A', hn1, hn2, hneV]
        · intro h; exact False.elim (h (Finset.mem_univ j))
      have hsum2 : (A' *ᵥ x) r2 = -x j := by
        change ∑ i : Fin n, A' r2 i * x i = -x j
        have hn1 : ¬ r2.val < m := by change ¬ (m + (n - k) + (j.val - k) < m); omega
        have hn2 : ¬ r2.val < m + (n - k) := by
          change ¬ (m + (n - k) + (j.val - k) < m + (n - k)); omega
        have heqV : k + (r2.val - (m + (n - k))) = j.val := by
          change k + (m + (n - k) + (j.val - k) - (m + (n - k))) = j.val; omega
        rw [Finset.sum_eq_single j]
        · simp [A', hn1, hn2, heqV]
        · intro i _ hne
          have hneV : i.val ≠ k + (r2.val - (m + (n - k))) := fun h => hne (Fin.ext (h.trans heqV))
          simp [A', hn1, hn2, hneV]
        · intro h; exact False.elim (h (Finset.mem_univ j))
      have hb1 : b' r1 = 0 := by
        have hn1 : ¬ r1.val < m := by change ¬ (m + (j.val - k) < m); omega
        simp [b', hn1]
      have hb2 : b' r2 = 0 := by
        have hn1 : ¬ r2.val < m := by change ¬ (m + (n - k) + (j.val - k) < m); omega
        simp [b', hn1]
      rw [hsum1, hb1] at h1
      rw [hsum2, hb2] at h2
      linarith

/-- Single-step `tLC` preservation under zero-padding:
`padZero hk '' tLC(Q) ⊆ tLC(padZero hk '' Q)`. -/
theorem image_padZero_tLatticeClosure_subset {k n t : ℕ} (hk : k ≤ n) (Q : Set (Fin k → ℚ)) :
    padZero hk '' tLatticeClosure t Q ⊆ tLatticeClosure t (padZero hk '' Q) := by
  rintro _ ⟨x, hx, rfl⟩
  simp only [tLatticeClosure, Set.mem_iInter]
  intro π
  let π' : Fin t → Fin k → ℤ := fun a i => π a ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  have hdot_eq : ∀ a (y : Fin k → ℚ), intDot (π a) (padZero hk y) = intDot (π' a) y := by
    intro a y
    unfold intDot
    have hsub : (∑ i : Fin n, (π a i : ℚ) * padZero hk y i) =
        ∑ i ∈ (Finset.univ.filter fun i : Fin n => i.val < k),
          (π a i : ℚ) * padZero hk y i := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
      have hnot : ¬ i.val < k := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [padZero, hnot]
    rw [hsub]
    refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ h => Fin.ext (congrArg (fun z : Fin k => z.val) h))
      (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun i hi => by
        have hlt : i.val < k := (Finset.mem_filter.mp hi).2
        simp [padZero, hlt, π'])
  have hx' : x ∈ latticeDisjunction t Q π' := (Set.mem_iInter.mp hx) π'
  have himg : padZero hk x ∈
      padZeroLinearMap hk '' convexHull ℚ {y ∈ Q | ∀ a : Fin t, IsIntVal (intDot (π' a) y)} :=
    ⟨x, hx', rfl⟩
  rw [(padZeroLinearMap hk).image_convexHull] at himg
  refine convexHull_mono ?_ himg
  rintro _ ⟨y, ⟨hyQ, hyInt⟩, rfl⟩
  refine ⟨⟨y, hyQ, rfl⟩, fun a => ?_⟩
  change IsIntVal (intDot (π a) (padZero hk y))
  rw [hdot_eq a y]
  exact hyInt a

/-- Iterated `tLC` preservation under zero-padding:
`padZero hk '' tLC^r(P) ⊆ tLC^r(padPolytope hk P)`. -/
theorem image_padZero_iterClosure_tLatticeClosure_subset {k n t : ℕ} (hk : k ≤ n)
    (P : Set (Fin k → ℚ)) (r : ℕ) :
    padZero hk '' iterClosure (tLatticeClosure t) r P ⊆
      iterClosure (tLatticeClosure t) r (padPolytope hk P) := by
  rw [padPolytope_eq_image]
  induction r with
  | zero => exact Set.Subset.rfl
  | succ r ih =>
      exact Set.Subset.trans
        (image_padZero_tLatticeClosure_subset hk (iterClosure (tLatticeClosure t) r P))
        (tLatticeClosure_mono t ih)

/-- **Zero-Padding Rank Preservation:** If `P ⊆ [0, 1]^k` is convex with empty integer hull, then
zero-padding `P` to `[0, 1]^n` (`k ≤ n`) never decreases its `tLC`-rank (`t ≥ 1`). -/
theorem padPolytope_tLatticeRank_ge {k n t : ℕ} (hk : k ≤ n) (ht : 1 ≤ t)
    {P : Set (Fin k → ℚ)} (hPsub : P ⊆ unitCube k) (hPconv : Convex ℚ P)
    (hemp : integerHull P = ∅) :
    closureRank (tLatticeClosure t) P ≤ closureRank (tLatticeClosure t) (padPolytope hk P) := by
  by_cases h0 : closureRank (tLatticeClosure t) P = 0
  · rw [h0]; exact Nat.zero_le _
  · have hpos : 1 ≤ closureRank (tLatticeClosure t) P := by omega
    let r := closureRank (tLatticeClosure t) P - 1
    have hne : iterClosure (tLatticeClosure t) r P ≠ ∅ := by
      intro hEq
      have hle : closureRank (tLatticeClosure t) P ≤ r :=
        closureRank_le_of_eq (by rw [hemp]; exact hEq)
      omega
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hmem : padZero hk x ∈ iterClosure (tLatticeClosure t) r (padPolytope hk P) :=
      image_padZero_iterClosure_tLatticeClosure_subset hk P r ⟨x, hx, rfl⟩
    have hnotI : padZero hk x ∉ integerHull (padPolytope hk P) := by
      rw [padPolytope_integerHull_empty hk hemp]
      exact Set.notMem_empty _
    have hge := closureRank_ge_of_mem_iterClosure
      (iterClosure_tLatticeClosure_step t (padPolytope_subset_unitCube hk hPsub)
        (padPolytope_convex hk hPconv))
      hmem hnotI
      ⟨ceilDiv n t, theorem2_tLatticeClosure_iter_eq_integerHull ht
        (padPolytope_subset_unitCube hk hPsub) (padPolytope_convex hk hPconv)⟩
    omega

/-- **Corollary 2 (`O_t(n)`-Facet, `Ω_t(n)`-Rank Family for Every `t ≥ 1` and All `n ≥ n₀(t)`):**
For every `t ≥ 1`, there exist explicit positive constants `n₀, C_facet, C_rank` such that for
EVERY dimension `n ≥ n₀`, there exists an integer-infeasible rational polytope `P ⊆ [0, 1]^n`
defined by at most `C_facet * n` inequalities whose `t`-dimensional lattice rank and `t`-branch
split rank are both at least `n / C_rank` (`n ≤ C_rank * rank`). -/
theorem corollary2_linear_rank_linear_facets {t : ℕ} (ht : 1 ≤ t) :
    ∃ (n₀ C_facet C_rank : ℕ), 0 < C_rank ∧
      ∀ n ≥ n₀, ∃ P : Set (Fin n → ℚ),
        P ⊆ unitCube n ∧
        integerHull P = ∅ ∧
        (∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
          m ≤ C_facet * n ∧ P = {x | A *ᵥ x ≤ b}) ∧
        n ≤ C_rank * closureRank (tLatticeClosure t) P ∧
        n ≤ C_rank * closureRank (tSplitClosure t) P := by
  let r := 2 * (3841 * (t + 2)) + 1
  let B := (9 * r - 1) * r
  let n₀ := 80 * B
  let C_facet := 4 + 2 ^ (9 * r - 1)
  let C_rank := 4 * t * (9 * r - 1)
  have hr_ge : 2 ≤ r := by dsimp only [r]; omega
  have h9r_ge : 2 ≤ 9 * r - 1 := by omega
  have hBpos : 0 < B := Nat.mul_pos (by omega) (by omega)
  have hCrank_pos : 0 < C_rank := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  refine ⟨n₀, C_facet, C_rank, hCrank_pos, fun n hn => ?_⟩
  let m := n / B
  have hm : 80 ≤ m := (Nat.le_div_iff_mul_le hBpos).mpr hn
  obtain ⟨H, _, hHV, hOdd, hDeg, hEle, _, hL_lb, _⟩ :=
    exists_zeroBB_tseitin_expander_rank ht hm
  have hEle' : H.numE ≤ (9 * r - 1) * m * r := hEle
  have hL_lb' : ceilDiv (m * r - 1) t + 1 ≤ closureRank (tLatticeClosure t) (tseitinPolytope H) :=
    hL_lb
  have hEn : H.numE ≤ n := by
    have hmul : m * B ≤ n := Nat.div_mul_le_self n B
    have hB_eq : (9 * r - 1) * m * r = m * B := by dsimp only [B]; ring
    omega
  let P := padPolytope hEn (tseitinPolytope H)
  have hPsub : P ⊆ unitCube n := padPolytope_subset_unitCube hEn (tseitinPolytope_subset_unitCube H)
  have hPconv : Convex ℚ P := padPolytope_convex hEn (tseitinPolytope_convex H)
  have hPemp : integerHull P = ∅ :=
    padPolytope_integerHull_empty hEn (tseitinPolytope_integerHull_empty_of_odd hOdd)
  obtain ⟨AH, bH, hHfac⟩ := tseitinPolytope_has_explicit_facets H
  obtain ⟨AP, bP, hPfac⟩ := padPolytope_has_facets hEn AH bH hHfac
  have hfac_le : tseitinFacetCount H + 2 * (n - H.numE) ≤ C_facet * n := by
    have h1 := tseitinFacetCount_le_of_isBoundedDeg (show 1 ≤ 9 * r - 1 by omega) hDeg
    have hNV : H.numV ≤ 2 * m * r := by
      have hHV' : H.numV = 2 * m * r - 1 := hHV
      omega
    have hmr_le : m * r ≤ n := by
      have hmul : m * B ≤ n := Nat.div_mul_le_self n B
      have hle : m * r ≤ m * B := by
        have hBeq : m * B = (9 * r - 1) * (m * r) := by dsimp only [B]; ring
        rw [hBeq]
        exact Nat.le_mul_of_pos_left (m * r) (by omega)
      exact le_trans hle hmul
    have h2pow : 2 * 2 ^ (9 * r - 1 - 1) = 2 ^ (9 * r - 1) := by
      have hs : 9 * r - 1 = (9 * r - 1 - 1) + 1 := by omega
      conv_rhs => rw [hs, pow_succ, mul_comm]
    have hVpow : H.numV * 2 ^ (9 * r - 1 - 1) ≤ 2 ^ (9 * r - 1) * n := by
      calc
        H.numV * 2 ^ (9 * r - 1 - 1)
            ≤ (2 * m * r) * 2 ^ (9 * r - 1 - 1) := Nat.mul_le_mul_right _ hNV
        _ = (2 * 2 ^ (9 * r - 1 - 1)) * (m * r) := by ring
        _ = 2 ^ (9 * r - 1) * (m * r) := by rw [h2pow]
        _ ≤ 2 ^ (9 * r - 1) * n := Nat.mul_le_mul_left _ hmr_le
    have hCmul : C_facet * n = 4 * n + 2 ^ (9 * r - 1) * n := by dsimp only [C_facet]; ring
    omega
  have hrank_pad : closureRank (tLatticeClosure t) (tseitinPolytope H) ≤
      closureRank (tLatticeClosure t) P :=
    padPolytope_tLatticeRank_ge hEn ht (tseitinPolytope_subset_unitCube H)
      (tseitinPolytope_convex H) (tseitinPolytope_integerHull_empty_of_odd hOdd)
  have hL_ge : ceilDiv (m * r - 1) t + 1 ≤ closureRank (tLatticeClosure t) P :=
    le_trans hL_lb' hrank_pad
  have hn_le_rank : n ≤ C_rank * closureRank (tLatticeClosure t) P := by
    have hdiv_lt : n < (m + 1) * B := by
      have h1 := Nat.lt_div_mul_add hBpos (a := n)
      have hmul : (m + 1) * B = m * B + B := by ring
      have h2 : n / B = m := rfl
      rw [h2] at h1
      omega
    have hn_le_2mB : n ≤ 2 * m * B := by
      have hm1 : m + 1 ≤ 2 * m := by omega
      have h1 : (m + 1) * B ≤ (2 * m) * B := Nat.mul_le_mul_right B hm1
      have h2 : (2 * m) * B = 2 * m * B := by ring
      omega
    have hmr_half : m * r ≤ 2 * (m * r - 1) := by
      have : 2 ≤ m * r := by nlinarith
      omega
    have hceil_mul : m * r - 1 ≤ t * closureRank (tLatticeClosure t) P := by
      have h1 : m * r - 1 ≤ ceilDiv (m * r - 1) t * t := le_ceilDiv_mul (by omega)
      have h2 : ceilDiv (m * r - 1) t ≤ closureRank (tLatticeClosure t) P := by omega
      have h3 : ceilDiv (m * r - 1) t * t ≤ closureRank (tLatticeClosure t) P * t :=
        Nat.mul_le_mul_right t h2
      have h4 : closureRank (tLatticeClosure t) P * t = t * closureRank (tLatticeClosure t) P :=
        mul_comm _ _
      omega
    calc
      n ≤ 2 * m * B := hn_le_2mB
      _ = 2 * (9 * r - 1) * (m * r) := by dsimp only [B]; ring
      _ ≤ 2 * (9 * r - 1) * (2 * (m * r - 1)) := Nat.mul_le_mul_left _ hmr_half
      _ = 4 * (9 * r - 1) * (m * r - 1) := by ring
      _ ≤ 4 * (9 * r - 1) * (t * closureRank (tLatticeClosure t) P) :=
          Nat.mul_le_mul_left _ hceil_mul
      _ = C_rank * closureRank (tLatticeClosure t) P := by dsimp only [C_rank]; ring
  have hLS : closureRank (tLatticeClosure t) P ≤ closureRank (tSplitClosure t) P :=
    closureRank_tLatticeClosure_le_tSplitClosure t hPsub hPconv
      ⟨ceilDiv n t, theorem2_tSplitClosure_iter_eq_integerHull ht hPsub hPconv⟩
  have hn_le_split : n ≤ C_rank * closureRank (tSplitClosure t) P :=
    le_trans hn_le_rank (Nat.mul_le_mul_left C_rank hLS)
  exact ⟨P, hPsub, hPemp, ⟨tseitinFacetCount H + 2 * (n - H.numE), AP, bP, hfac_le, hPfac⟩,
    hn_le_rank, hn_le_split⟩

/-- **Corollary 2 (`t = 1` Split-Rank Specialization):** There exist constants `n₀, C_facet, C_rank`
(`0 < C_rank`) such that for every `n ≥ n₀`, there exists a polytope `P ⊆ [0, 1]^n` with empty
integer hull, at most `C_facet * n` facets, and split rank at least `n / C_rank`. -/
theorem corollary2_splitRank_linear_facets :
    ∃ (n₀ C_facet C_rank : ℕ), 0 < C_rank ∧
      ∀ n ≥ n₀, ∃ P : Set (Fin n → ℚ),
        P ⊆ unitCube n ∧
        integerHull P = ∅ ∧
        (∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
          m ≤ C_facet * n ∧ P = {x | A *ᵥ x ≤ b}) ∧
        n ≤ C_rank * closureRank splitClosure P := by
  obtain ⟨n₀, Cf, Cr, hCr, h⟩ := corollary2_linear_rank_linear_facets (t := 1) le_rfl
  refine ⟨n₀, Cf, Cr, hCr, fun n hn => ?_⟩
  obtain ⟨P, hsub, hemp, hfac, _, hsplit⟩ := h n hn
  exact ⟨P, hsub, hemp, hfac, hsplit⟩

end PNP.DashD21TseitinLinearRankTheorem
