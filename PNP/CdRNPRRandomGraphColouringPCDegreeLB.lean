/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import PNP.GraphOrderingPrincipleCore
import PNP.GraphKColoringCNFCore
import PNP.BCMMSubcriticalColoringWidthLB
import PNP.AlgebraicProofCore
import PNP.AlgebraicGraphColoringEncodingCore
import PNP.CdRNPRSparseGraphClosureCore
import PNP.CdRNPRColouringSupportPseudoReduction

/-!
# Linear Average-Case Polynomial Calculus & Nullstellensatz Lower Bounds for Random 3-Colouring

Formalizes the Erdős–Rényi random-graph instantiation `G(n, d / n)` of the Conneryd–de Rezende–
Nordström–Pang–Risse (*FOCS '23*, `doi:10.1109/FOCS57990.2023.00007`) Polynomial Calculus (`PC`)
and Nullstellensatz (`NS`) degree lower bound for 3-colouring over every field (including
characteristic `3`), together with the Impagliazzo–Pudlák–Sgall (*Comput. Complex.* **8**(2):
127–144, 1999, `doi:10.1007/s000370050024`) exponential `2^{Ω(n)}` monomial-size lift:

1. **Exact Finite Erdős–Rényi Probability Space `G(n, p)`:**
   Constructs the finite product measure `erProb n p` over undirected simple graphs on `Fin n`
   (`EdgeConfig n`), proves normalization, complementation, finite union bounds, exact cylinder
   probabilities, and the binomial subset-edge upper-tail bound `Pr[r ≤ |E(G) ∩ F|] ≤ C(|F|, r) p^r`.
2. **Non-3-Colourability (`χ(G) ≥ 4`) for `d ≥ 7`:**
   Uses the Cauchy–Schwarz lower bound `6 * monoPairs(χ) ≥ n * (n - 3)` and the first-moment union
   bound over all `3^n` assignments to prove `erProb n (d / n) (IsKColorable · 3) → 0` for every
   `d ≥ 7` (with explicit finite non-3-colourability threshold `n ≥ 64`).
3. **Elementary `(4 * d)`-Degeneracy Colouring (`χ(G) ≤ 4 * d`):**
   Proves that `G(n, d / n)` is asymptotically almost surely `(4 * d)`-degenerate — hence properly
   `(4 * d)`-colourable via `isDegenerate_implies_kColorable` — avoiding both the naive greedy
   colouring `c = Δ + 1` (which would make `50 * Δ ^ (c - 1)` exceed `ℓ` when `Δ = (5 * d) ^ 5`)
   and external chromatic-number citations.
4. **Local Sparsity (Lemma B.1) & Small High-Degree Set `T_Δ` (Lemma 6.3):**
   With `Δ = (5 * d) ^ 5` and `B = 2 * (4 * d) ^ (3 * Δ + 1)`, proves that `G(n, d / n)` is
   asymptotically almost surely `(n / B, 1 / (3 * Δ))`-sparse and admits a vertex subset `T_Δ`
   whose removal reduces maximum degree to `≤ Δ` while satisfying
   `(n / B) / (50 * Δ ^ (c - 1)) - |T_Δ| ≥ n / K` (via a direct disjoint-edge-set union bound
   requiring no sequential-exposure independence lemma).
5. **Corollary 6.4 (`Ω(n)` All-Field `PC` / `NS` Degree & `2^{Ω(n)}` `PC` Size):**
   Combines all four events with `cdrnpr_thm6_1_all_encodings_and_size_lb` to prove that for every
   `d ≥ 7`, asymptotically almost surely `G ~ G(n, d / n)` is non-3-colourable and every `PC_F`
   or `AlgNS_F` refutation of `Col(G, 3)` over every field `F` (including `ZMod 3`), as well as
   `FuncCNF` and Bayer root-of-unity refutations, requires degree `> n / K` and `PC_F` monomial
   size `≥ 2 ^ (n / K_sz)` (also providing a parameterized `c`-colourable `G(n, d / n)` version
   and deterministic finite-`n` existence witnesses).

## Verification Notes
- Complete kernel-checked proofs with zero placeholders; relies only on `propext`,
  `Classical.choice`, and `Quot.sound`.
-/

set_option autoImplicit false

namespace PNP.CdRNPRRandomGraphColouringPCDegreeLB

open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.BCMMSubcriticalColoringWidthLB
open PNP.AlgebraicProofCore
open PNP.AlgebraicGraphColoringEncodingCore
open PNP.CdRNPRSparseGraphClosureCore
open PNP.CdRNPRColouringSupportPseudoReduction

/-! ## Section 1: Exact Finite Erdős–Rényi Probability Space `G(n, p)` -/

/-- Canonical index type of unordered vertex pairs `{u, v}` (`u < v`) on `Fin n`. -/
abbrev EdgePair (n : Nat) := { e : Fin n × Fin n // e.1.val < e.2.val }

/-- Boolean indicator of edge presence on all unordered vertex pairs of `Fin n`. -/
abbrev EdgeConfig (n : Nat) := EdgePair n → Bool

/-- Convert an `EdgeConfig n` into a symmetric loopless `SimpleGraphSpec n`. -/
def configToGraph {n : Nat} (g : EdgeConfig n) : SimpleGraphSpec n where
  adj u v :=
    if h1 : u.val < v.val then g ⟨(u, v), h1⟩
    else if h2 : v.val < u.val then g ⟨(v, u), h2⟩
    else false
  irrefl u := by
    simp
  symm u v := by
    by_cases h1 : u.val < v.val
    · have h2 : ¬ v.val < u.val := Nat.not_lt.mpr (Nat.le_of_lt h1)
      simp [h1, h2]
    · by_cases h2 : v.val < u.val
      · simp [h1, h2]
      · simp [h1, h2]

/-- Edge-presence characterization for `configToGraph g` on a canonical pair `e : EdgePair n`. -/
theorem configToGraph_adj_edgePair {n : Nat} (g : EdgeConfig n) (e : EdgePair n) :
    (configToGraph g).adj e.1.1 e.1.2 = g e := by
  dsimp only [configToGraph]
  simp only [e.2, ↓reduceDIte]

/-- Unordered pairs of vertices contained inside a vertex subset `U : Finset (Fin n)`. -/
noncomputable def pairsIn {n : Nat} (U : Finset (Fin n)) : Finset (EdgePair n) :=
  Finset.univ.filter fun e => e.1.1 ∈ U ∧ e.1.2 ∈ U

/-- Exact equality between `inducedEdgeCount (configToGraph g) U` and the count of active pairs
in `pairsIn U`. -/
theorem inducedEdgeCount_configToGraph {n : Nat} (g : EdgeConfig n) (U : Finset (Fin n)) :
    inducedEdgeCount (configToGraph g) U =
      ((pairsIn U).filter fun e => g e = true).card := by
  unfold inducedEdgeCount inducedEdges pairsIn
  refine Finset.card_bij
    (fun (p : Fin n × Fin n) (hp : p ∈ Finset.univ.filter
      (fun p : Fin n × Fin n =>
        p.1 ∈ U ∧ p.2 ∈ U ∧ p.1.val < p.2.val ∧ (configToGraph g).adj p.1 p.2 = true)) =>
      (⟨p, (Finset.mem_filter.mp hp).2.2.2.1⟩ : EdgePair n))
    (fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨_, h1, h2, hlt, hadj⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, ?_⟩
      simpa [configToGraph_adj_edgePair g ⟨p, hlt⟩] using hadj)
    (fun p₁ _ p₂ _ heq => congrArg Subtype.val heq)
    (fun e he => by
      rcases Finset.mem_filter.mp he with ⟨heU, hge⟩
      rcases Finset.mem_filter.mp heU with ⟨_, h1, h2⟩
      refine ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, e.2, ?_⟩, rfl⟩
      simpa [configToGraph_adj_edgePair g e] using hge)

/-- Exact cardinality bound `2 * (pairsIn U).card ≤ U.card * (U.card - 1)`. -/
theorem two_mul_pairsIn_card_le {n : Nat} (U : Finset (Fin n)) :
    2 * (pairsIn U).card ≤ U.card * (U.card - 1) := by
  have h1 : (pairsIn U).card =
      ((U ×ˢ U).filter fun p : Fin n × Fin n => p.1.val < p.2.val).card := by
    unfold pairsIn
    refine Finset.card_bij (fun e _ => e.1)
      (fun e he => by
        rcases Finset.mem_filter.mp he with ⟨_, h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, e.2⟩)
      (fun e₁ _ e₂ _ h => Subtype.ext h)
      (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
        exact ⟨⟨p, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩)
  have h2 : ((U ×ˢ U).filter fun p : Fin n × Fin n => p.1.val < p.2.val).card =
      ((U ×ˢ U).filter fun p : Fin n × Fin n => p.2.val < p.1.val).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩)
      (fun p₁ _ p₂ _ h => by
        cases p₁; cases p₂; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
      (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩)
  have hdisj : Disjoint
      ((U ×ˢ U).filter fun p : Fin n × Fin n => p.1.val < p.2.val)
      ((U ×ˢ U).filter fun p : Fin n × Fin n => p.2.val < p.1.val) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Nat.lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  have hsub : ((U ×ˢ U).filter fun p : Fin n × Fin n => p.1.val < p.2.val) ∪
      ((U ×ˢ U).filter fun p : Fin n × Fin n => p.2.val < p.1.val) ⊆
      U.offDiag := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · rcases Finset.mem_filter.mp hp1 with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      exact Finset.mem_offDiag.mpr ⟨h1, h2, fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)⟩
    · rcases Finset.mem_filter.mp hp2 with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      exact Finset.mem_offDiag.mpr ⟨h1, h2, fun h => Nat.ne_of_gt hlt (congrArg Fin.val h)⟩
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, ← h2, Finset.offDiag_card] at hcard_le
  have hoff : U.card * U.card - U.card = U.card * (U.card - 1) := by
    cases hU : U.card with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; rw [Nat.mul_succ, Nat.add_sub_cancel]
  rw [h1]
  omega

/-- Product weight `erWeight n p g = ∏ e, (if g e then p else 1 - p)` for `G(n, p)`. -/
noncomputable def erWeight (n : Nat) (p : ℝ) (g : EdgeConfig n) : ℝ :=
  ∏ e : EdgePair n, if g e then p else (1 - p)

/-- Probability of an event `A : EdgeConfig n → Prop` under the Erdős–Rényi distribution
`G(n, p)`. -/
noncomputable def erProb (n : Nat) (p : ℝ) (A : EdgeConfig n → Prop) : ℝ :=
  by classical exact ∑ g : EdgeConfig n, if A g then erWeight n p g else 0

/-- Every configuration weight is nonnegative when `0 ≤ p ≤ 1`. -/
theorem erWeight_nonneg {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : EdgeConfig n) :
    0 ≤ erWeight n p g := by
  unfold erWeight
  apply Finset.prod_nonneg
  intro e _
  split_ifs
  · exact hp0
  · linarith

/-- General finite Boolean-cube product sum identity:
`∑ g : ι → Bool, ∏ i, f i (g i) = ∏ i, (f i true + f i false)`. -/
private theorem sum_bool_fun_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Bool → ℝ) :
    (∑ g : ι → Bool, ∏ i : ι, f i (g i)) = ∏ i : ι, (f i true + f i false) := by
  classical
  have h := Fintype.prod_sum (fun (i : ι) (b : Bool) => f i b)
  rw [← h]
  apply Finset.prod_congr rfl
  intro i _
  simp

/-- Total probability mass of `erWeight n p` equals `1`. -/
theorem sum_erWeight_eq_one (n : Nat) (p : ℝ) :
    (∑ g : EdgeConfig n, erWeight n p g) = 1 := by
  classical
  unfold erWeight
  rw [sum_bool_fun_prod (fun (_ : EdgePair n) (b : Bool) => if b then p else (1 - p))]
  simp

/-- `0 ≤ erProb n p A` for any event `A` when `0 ≤ p ≤ 1`. -/
theorem erProb_nonneg {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : EdgeConfig n → Prop) :
    0 ≤ erProb n p A := by
  classical
  unfold erProb
  apply Finset.sum_nonneg
  intro g _
  split_ifs
  · exact erWeight_nonneg hp0 hp1 g
  · exact le_rfl

/-- `erProb n p A ≤ 1` for any event `A` when `0 ≤ p ≤ 1`. -/
theorem erProb_le_one {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : EdgeConfig n → Prop) :
    erProb n p A ≤ 1 := by
  classical
  unfold erProb
  rw [← sum_erWeight_eq_one n p]
  apply Finset.sum_le_sum
  intro g _
  split_ifs
  · exact le_rfl
  · exact erWeight_nonneg hp0 hp1 g

/-- Monotonicity of `erProb n p`: if `A → B` pointwise then `erProb n p A ≤ erProb n p B`. -/
theorem erProb_mono {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {A B : EdgeConfig n → Prop} (hAB : ∀ g, A g → B g) :
    erProb n p A ≤ erProb n p B := by
  classical
  unfold erProb
  apply Finset.sum_le_sum
  intro g _
  split_ifs with hA hB
  · exact le_rfl
  · exact absurd (hAB g hA) hB
  · exact erWeight_nonneg hp0 hp1 g
  · exact le_rfl

/-- Complementation law `erProb n p (fun g => ¬ A g) = 1 - erProb n p A`. -/
theorem erProb_not {n : Nat} {p : ℝ} (A : EdgeConfig n → Prop) :
    erProb n p (fun g => ¬ A g) = 1 - erProb n p A := by
  classical
  unfold erProb
  apply eq_sub_of_add_eq
  rw [← Finset.sum_add_distrib, ← sum_erWeight_eq_one n p]
  apply Finset.sum_congr rfl
  intro g _
  by_cases h : A g <;> simp [h]

/-- Finite union bound for `erProb n p` over any `Finset α`. -/
theorem erProb_exists_le_sum {α : Type*} {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset α) (E : α → EdgeConfig n → Prop) :
    erProb n p (fun g => ∃ a ∈ I, E a g) ≤ ∑ a ∈ I, erProb n p (E a) := by
  classical
  unfold erProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro g _
  split_ifs with hex
  · rcases hex with ⟨a, haI, hE⟩
    have hle := Finset.single_le_sum
      (f := fun a => if E a g then erWeight n p g else 0)
      (fun b _ => by split_ifs; exact erWeight_nonneg hp0 hp1 g; exact le_rfl) haI
    simpa [hE] using hle
  · apply Finset.sum_nonneg
    intro a _
    split_ifs
    · exact erWeight_nonneg hp0 hp1 g
    · exact le_rfl

/-- Binary union bound `erProb (A ∨ B) ≤ erProb A + erProb B`. -/
theorem erProb_or_le {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B : EdgeConfig n → Prop) :
    erProb n p (fun g => A g ∨ B g) ≤ erProb n p A + erProb n p B := by
  classical
  unfold erProb
  dsimp only
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g _
  have hw := erWeight_nonneg hp0 hp1 g
  by_cases hA : A g
  · by_cases hB : B g
    · simp only [hA, hB, or_self, ↓reduceIte]; linarith
    · simp only [hA, hB, or_false, ↓reduceIte]; linarith
  · by_cases hB : B g
    · simp only [hA, hB, false_or, ↓reduceIte]; linarith
    · simp only [hA, hB, or_self, ↓reduceIte]; linarith

/-- Exact cylinder probability for forcing all pairs in `S_in` present and all pairs in `S_out`
absent (when `Disjoint S_in S_out`). -/
theorem erProb_cylinder {n : Nat} {p : ℝ} {S_in S_out : Finset (EdgePair n)}
    (hdisj : Disjoint S_in S_out) :
    erProb n p (fun g => (∀ e ∈ S_in, g e = true) ∧ (∀ e ∈ S_out, g e = false)) =
      p ^ S_in.card * (1 - p) ^ S_out.card := by
  classical
  unfold erProb erWeight
  dsimp only
  let w : EdgePair n → Bool → ℝ := fun e b =>
    if e ∈ S_in then (if b then p else 0)
    else if e ∈ S_out then (if b then 0 else (1 - p))
    else (if b then p else (1 - p))
  have hterm : ∀ g : EdgeConfig n,
      (if (∀ e ∈ S_in, g e = true) ∧ (∀ e ∈ S_out, g e = false) then
        ∏ e : EdgePair n, if g e then p else (1 - p)
       else 0) = ∏ e : EdgePair n, w e (g e) := by
    intro g
    split_ifs with hc
    · apply Finset.prod_congr rfl
      intro e _
      dsimp only [w]
      by_cases h1 : e ∈ S_in
      · simp [h1, hc.1 e h1]
      · by_cases h2 : e ∈ S_out
        · simp [h1, h2, hc.2 e h2]
        · simp [h1, h2]
    · symm
      have hbad : ∃ e : EdgePair n, w e (g e) = 0 := by
        by_contra hno
        push Not at hno
        apply hc
        refine ⟨fun e he => ?_, fun e he => ?_⟩
        · have hne := hno e
          dsimp only [w] at hne
          simp only [he, ↓reduceIte] at hne
          cases hge : g e <;> simp [hge] at hne ⊢
        · have hne := hno e
          have hnot1 : e ∉ S_in := Finset.disjoint_right.mp hdisj he
          dsimp only [w] at hne
          simp only [hnot1, he, ↓reduceIte] at hne
          cases hge : g e <;> simp [hge] at hne ⊢
      rcases hbad with ⟨e, he0⟩
      exact Finset.prod_eq_zero (Finset.mem_univ e) he0
  trans (∑ g : EdgeConfig n, ∏ e : EdgePair n, w e (g e))
  · exact Finset.sum_congr rfl fun g _ => by convert hterm g
  rw [sum_bool_fun_prod w]
  have hfac : ∀ e : EdgePair n,
      w e true + w e false =
        (if e ∈ S_in then p else 1) * (if e ∈ S_out then (1 - p) else 1) := by
    intro e
    dsimp only [w]
    by_cases h1 : e ∈ S_in
    · have h2 : e ∉ S_out := Finset.disjoint_left.mp hdisj h1
      simp [h1, h2]
    · by_cases h2 : e ∈ S_out
      · simp [h1, h2]
      · simp [h1, h2]
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem]
  simp

/-- Exact lower-tail / upper-cylinder corollary: probability all edges in `S` are present is
`p ^ S.card`. -/
theorem erProb_all_present {n : Nat} {p : ℝ} (S : Finset (EdgePair n)) :
    erProb n p (fun g => ∀ e ∈ S, g e = true) = p ^ S.card := by
  have h := erProb_cylinder (n := n) (p := p) (S_in := S) (S_out := ∅) (Finset.disjoint_empty_right S)
  simpa using h

/-- Exact absence cylinder corollary: probability no edge in `S` is present is `(1 - p) ^ S.card`. -/
theorem erProb_none_present {n : Nat} {p : ℝ} (S : Finset (EdgePair n)) :
    erProb n p (fun g => ∀ e ∈ S, g e = false) = (1 - p) ^ S.card := by
  have h := erProb_cylinder (n := n) (p := p) (S_in := ∅) (S_out := S) (Finset.disjoint_empty_left S)
  simpa using h

/-- Binomial upper-tail bound for edge counts inside any fixed set `F` of candidate pairs:
`erProb n p (fun g => r ≤ (F.filter (fun e => g e = true)).card) ≤ (F.card.choose r : ℝ) * p ^ r`. -/
theorem erProb_edge_count_ge_le {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset (EdgePair n)) (r : Nat) :
    erProb n p (fun g => r ≤ (F.filter fun e => g e = true).card) ≤
      (F.card.choose r : ℝ) * p ^ r := by
  have hmono : erProb n p (fun g => r ≤ (F.filter fun e => g e = true).card) ≤
      erProb n p (fun g => ∃ S ∈ F.powersetCard r, ∀ e ∈ S, g e = true) := by
    apply erProb_mono hp0 hp1
    intro g hge
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨fun e he => (Finset.mem_filter.mp (hSsub he)).1,
      hScard⟩, fun e he => (Finset.mem_filter.mp (hSsub he)).2⟩
  refine le_trans hmono ?_
  have hub := erProb_exists_le_sum hp0 hp1 (F.powersetCard r) (fun S g => ∀ e ∈ S, g e = true)
  refine le_trans hub ?_
  have hsum : (∑ S ∈ F.powersetCard r, erProb n p (fun g => ∀ e ∈ S, g e = true)) =
      (F.card.choose r : ℝ) * p ^ r := by
    calc (∑ S ∈ F.powersetCard r, erProb n p (fun g => ∀ e ∈ S, g e = true))
        = ∑ S ∈ F.powersetCard r, p ^ r := by
            apply Finset.sum_congr rfl
            intro S hS
            rw [erProb_all_present, (Finset.mem_powersetCard.mp hS).2]
      _ = ((F.powersetCard r).card : ℝ) * p ^ r := by simp
      _ = (F.card.choose r : ℝ) * p ^ r := by rw [Finset.card_powersetCard]
  rw [hsum]

/-! ## Section 2: Elementary Exponential & Binomial Inequalities -/

/-- Standard binomial upper bound `(M.choose K : ℝ) ≤ (Real.exp 1 * M / K) ^ K` for `1 ≤ K`. -/
theorem nat_choose_le_exp_pow {M K : Nat} (hK : 1 ≤ K) :
    (M.choose K : ℝ) ≤ (Real.exp 1 * (M : ℝ) / (K : ℝ)) ^ K := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (Nat.factorial K : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
  have hdesc : (M.choose K : ℝ) * (Nat.factorial K : ℝ) ≤ (M : ℝ) ^ K := by
    have hnat : M.choose K * Nat.factorial K ≤ M ^ K := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow M K
    exact_mod_cast hnat
  have hexp : ((K : ℝ) ^ K) / (Nat.factorial K : ℝ) ≤ Real.exp (K : ℝ) :=
    Real.pow_div_factorial_le_exp (K : ℝ) (by positivity) K
  have hexp_eq : Real.exp (K : ℝ) = (Real.exp 1) ^ K := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_eq] at hexp
  have hKpow_pos : (0 : ℝ) < (K : ℝ) ^ K := pow_pos hKpos K
  have h1 : (M.choose K : ℝ) ≤ (M : ℝ) ^ K / (Nat.factorial K : ℝ) :=
    (le_div_iff₀ hfac_pos).mpr hdesc
  have h2 : (M : ℝ) ^ K / (Nat.factorial K : ℝ) =
      ((M : ℝ) / (K : ℝ)) ^ K * ((K : ℝ) ^ K / (Nat.factorial K : ℝ)) := by
    rw [div_pow]
    field_simp
  rw [h2] at h1
  have h3 : ((M : ℝ) / (K : ℝ)) ^ K * ((K : ℝ) ^ K / (Nat.factorial K : ℝ)) ≤
      ((M : ℝ) / (K : ℝ)) ^ K * (Real.exp 1) ^ K :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  have h4 : ((M : ℝ) / (K : ℝ)) ^ K * (Real.exp 1) ^ K =
      (Real.exp 1 * (M : ℝ) / (K : ℝ)) ^ K := by
    rw [← mul_pow]
    congr 1
    ring
  linarith

/-- Elementary inequality `1 - x ≤ Real.exp (-x)` for all `x : ℝ`. -/
theorem one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  have h := Real.add_one_le_exp (-x)
  linarith

/-- Numerical bound `3 ^ 9 ≤ (Real.exp 1) ^ 10` (avoiding logarithms in the `d ≥ 7` first-moment
argument). -/
theorem three_pow_nine_le_exp_ten : (3 : ℝ) ^ 9 ≤ (Real.exp 1) ^ 10 := by
  have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2.718 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 :=
    pow_le_pow_left₀ (by norm_num) he 10
  have hnum : (3 : ℝ) ^ 9 ≤ (2.718 : ℝ) ^ 10 := by norm_num
  exact le_trans hnum hpow

/-- Numerical bound `Real.exp 1 < 3` and `Real.exp 1 ^ 2 < 8`. -/
theorem exp_one_lt_three_and_sq_lt_eight :
    Real.exp 1 < 3 ∧ Real.exp 1 ^ 2 < 8 := by
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  refine ⟨by linarith, ?_⟩
  nlinarith

/-- Numerical bound `Real.exp 1 * (Real.exp 1 / 4) ^ 14 ≤ 1 / 2` for `(4 * d)`-degeneracy
(`d ≥ 7`). -/
theorem exp_mul_exp_div_four_pow_14_le_half :
    Real.exp 1 * (Real.exp 1 / 4) ^ 14 ≤ 1 / 2 := by
  have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hpow : (Real.exp 1 / 4) ^ 14 ≤ (2.72 / 4 : ℝ) ^ 14 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 14
  have hmul : Real.exp 1 * (Real.exp 1 / 4) ^ 14 ≤ 2.72 * (2.72 / 4 : ℝ) ^ 14 :=
    mul_le_mul he hpow (by positivity) (by norm_num)
  have hnum : (2.72 : ℝ) * (2.72 / 4 : ℝ) ^ 14 ≤ 1 / 2 := by norm_num
  exact le_trans hmul hnum

/-! ## Section 3: Event 1 — Non-3-Colourability (`χ(G) ≥ 4`) for `d ≥ 7` -/

/-- Set of monochromatic unordered pairs `{u, v}` (`u < v`) under a colouring `χ : Fin n → Fin 3`. -/
noncomputable def monoPairs {n : Nat} (χ : Fin n → Fin 3) : Finset (EdgePair n) :=
  Finset.univ.filter fun e => χ e.1.1 = χ e.1.2

/-- Cauchy–Schwarz lower bound: every 3-colouring `χ : Fin n → Fin 3` creates at least
`n * (n - 3) / 6` monochromatic pairs (stated as exact natural-number inequality
`n * (n - 3) ≤ 6 * (monoPairs χ).card`). -/
theorem six_mul_monoPairs_ge {n : Nat} (χ : Fin n → Fin 3) :
    n * (n - 3) ≤ 6 * (monoPairs χ).card := by
  let C : Fin 3 → Finset (Fin n) := fun c => Finset.univ.filter fun v => χ v = c
  have hpart : (C 0).card + (C 1).card + (C 2).card = n := by
    have hsum : ∑ c : Fin 3, (C c).card = n := by
      have hcard := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 3))) (t := C)
        (fun c₁ _ c₂ _ hne => by
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2))
      have hunion : Finset.univ.biUnion C = (Finset.univ : Finset (Fin n)) := by
        ext v; simp [C]
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard.symm
    simpa [Fin.sum_univ_three] using hsum
  have hmono_eq : (monoPairs χ).card =
      (pairsIn (C 0)).card + (pairsIn (C 1)).card + (pairsIn (C 2)).card := by
    have hdisj01 : Disjoint (pairsIn (C 0)) (pairsIn (C 1)) := by
      rw [Finset.disjoint_left]
      intro e he0 he1
      have h0 := (Finset.mem_filter.mp (Finset.mem_filter.mp he0).2.1).2
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he1).2.1).2
      exact absurd (h0.symm.trans h1) (by decide)
    have hdisj02 : Disjoint (pairsIn (C 0) ∪ pairsIn (C 1)) (pairsIn (C 2)) := by
      rw [Finset.disjoint_left]
      intro e he01 he2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he2).2.1).2
      rcases Finset.mem_union.mp he01 with he0 | he1
      · have h0 := (Finset.mem_filter.mp (Finset.mem_filter.mp he0).2.1).2
        exact absurd (h0.symm.trans h2) (by decide)
      · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he1).2.1).2
        exact absurd (h1.symm.trans h2) (by decide)
    have heq : monoPairs χ = pairsIn (C 0) ∪ pairsIn (C 1) ∪ pairsIn (C 2) := by
      ext e
      simp only [monoPairs, pairsIn, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro h
        have hcases : χ e.1.1 = 0 ∨ χ e.1.1 = 1 ∨ χ e.1.1 = 2 := by
          match χ e.1.1 with
          | ⟨0, _⟩ => exact Or.inl rfl
          | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
          | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
          | ⟨m + 3, hlt⟩ => omega
        rcases hcases with h0 | h0 | h0
        · exact Or.inl (Or.inl ⟨h0, h.symm.trans h0⟩)
        · exact Or.inl (Or.inr ⟨h0, h.symm.trans h0⟩)
        · exact Or.inr ⟨h0, h.symm.trans h0⟩
      · intro h
        rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> exact h1.trans h2.symm
    rw [heq, Finset.card_union_of_disjoint hdisj02, Finset.card_union_of_disjoint hdisj01]
  have hpairs_eq : ∀ U : Finset (Fin n), 2 * (pairsIn U).card = U.card * (U.card - 1) := by
    intro U
    have hle := two_mul_pairsIn_card_le U
    -- Also prove the reverse inequality `U.card * (U.card - 1) ≤ 2 * (pairsIn U).card` via offDiag.
    have h1 : (pairsIn U).card =
        ((U ×ˢ U).filter fun p : Fin n × Fin n => p.1.val < p.2.val).card := by
      unfold pairsIn
      refine Finset.card_bij (fun e _ => e.1)
        (fun e he => by
          rcases Finset.mem_filter.mp he with ⟨_, h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, e.2⟩)
        (fun e₁ _ e₂ _ h => Subtype.ext h)
        (fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
          rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
          exact ⟨⟨p, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩)
    have h2 : ((U ×ˢ U).filter fun p : Fin n × Fin n => p.1.val < p.2.val).card =
        ((U ×ˢ U).filter fun p : Fin n × Fin n => p.2.val < p.1.val).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1))
        (fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
          rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩)
        (fun p₁ _ p₂ _ h => by
          cases p₁; cases p₂; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
        (fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
          rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
          exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩)
    have hcov : U.offDiag ⊆
        ((U ×ˢ U).filter fun p : Fin n × Fin n => p.1.val < p.2.val) ∪
        ((U ×ˢ U).filter fun p : Fin n × Fin n => p.2.val < p.1.val) := by
      intro p hp
      rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
      have hne_val : p.1.val ≠ p.2.val := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hgt⟩)
    have hge := Finset.card_le_card hcov
    have hle_u := Finset.card_union_le
      ((U ×ˢ U).filter fun p : Fin n × Fin n => p.1.val < p.2.val)
      ((U ×ˢ U).filter fun p : Fin n × Fin n => p.2.val < p.1.val)
    rw [Finset.offDiag_card] at hge
    have hoff : U.card * U.card - U.card = U.card * (U.card - 1) := by
      cases hU : U.card with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; rw [Nat.mul_succ, Nat.add_sub_cancel]
    omega
  have hc0 := hpairs_eq (C 0)
  have hc1 := hpairs_eq (C 1)
  have hc2 := hpairs_eq (C 2)
  set a := (C 0).card
  set b := (C 1).card
  set c := (C 2).card
  -- `3 * (a*(a-1) + b*(b-1) + c*(c-1)) = 3*(a^2 + b^2 + c^2) - 3*n ≥ (a+b+c)^2 - 3*n = n*(n-3)`.
  have hcs : (a + b + c) * (a + b + c) ≤ 3 * (a * a + b * b + c * c) := by
    have hsq : (0 : ℤ) ≤ ((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2 := by positivity
    zify
    linarith
  have hsub_id : ∀ x : Nat, x * (x - 1) + x = x * x := fun x => by
    cases x with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have ha := hsub_id a
  have hb := hsub_id b
  have hc := hsub_id c
  have hmul_sub : n * (n - 3) + 3 * n ≤ n * n + 3 * 3 := by
    by_cases hn3 : 3 ≤ n
    · have : n * (n - 3) + 3 * n = n * n := by
        zify [hn3]; ring
      omega
    · have : n - 3 = 0 := by omega
      rw [this, mul_zero, zero_add]
      nlinarith
  by_cases hn3 : 3 ≤ n
  · have hn_eq : n * (n - 3) + 3 * n = n * n := by zify [hn3]; ring
    rw [hpart] at hcs
    rw [hmono_eq]
    omega
  · have : n - 3 = 0 := by omega
    rw [this, mul_zero]
    exact Nat.zero_le _

/-- **Event 1 (`erProb_threeColorable_le`):** For `d ≥ 7` and `n ≥ d`, the probability that
`G ~ G(n, d / n)` is 3-colourable satisfies
`(erProb n (d / n) (fun g => IsKColorable (configToGraph g) 3)) ^ 9 ≤ Real.exp (32 - (n : ℝ) / 2)`.
In particular, it is `< 1` for all `n ≥ 65` and converges to `0` as `n → ∞`. -/
theorem erProb_threeColorable_pow9_le {n d : Nat} (hd : 7 ≤ d) (hn : d ≤ n) :
    (erProb n ((d : ℝ) / (n : ℝ)) (fun g => IsKColorable (configToGraph g) 3)) ^ 9 ≤
      Real.exp ((32 : ℝ) - (n : ℝ) / 2) := by
  have hn_pos : 0 < n := by omega
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hp0 : 0 ≤ (d : ℝ) / (n : ℝ) := by positivity
  have hp1 : (d : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnr_pos).mpr (by exact_mod_cast hn)
  have hprob_nonneg : 0 ≤ erProb n ((d : ℝ) / (n : ℝ))
      (fun g => IsKColorable (configToGraph g) 3) := erProb_nonneg hp0 hp1 _
  have hmono : erProb n ((d : ℝ) / (n : ℝ)) (fun g => IsKColorable (configToGraph g) 3) ≤
      erProb n ((d : ℝ) / (n : ℝ))
        (fun g => ∃ χ ∈ (Finset.univ : Finset (Fin n → Fin 3)),
          ∀ e ∈ monoPairs χ, g e = false) := by
    apply erProb_mono hp0 hp1
    rintro g ⟨χ, hχ⟩
    refine ⟨χ, Finset.mem_univ χ, fun e he => ?_⟩
    have hceq : χ e.1.1 = χ e.1.2 := (Finset.mem_filter.mp he).2
    have hadj_f : (configToGraph g).adj e.1.1 e.1.2 = false := by
      by_cases h : (configToGraph g).adj e.1.1 e.1.2 = true
      · exact absurd hceq (hχ e.1.1 e.1.2 h)
      · exact Bool.eq_false_iff.mpr h
    rwa [configToGraph_adj_edgePair] at hadj_f
  have hub := le_trans hmono (erProb_exists_le_sum hp0 hp1
    (Finset.univ : Finset (Fin n → Fin 3))
    (fun χ g => ∀ e ∈ monoPairs χ, g e = false))
  have hterm : ∀ χ : Fin n → Fin 3,
      erProb n ((d : ℝ) / (n : ℝ)) (fun g => ∀ e ∈ monoPairs χ, g e = false) ≤
        Real.exp (-((d : ℝ) / (n : ℝ)) * ((monoPairs χ).card : ℝ)) := by
    intro χ
    rw [erProb_none_present]
    have h1 : 1 - (d : ℝ) / (n : ℝ) ≤ Real.exp (-((d : ℝ) / (n : ℝ))) :=
      one_sub_le_exp_neg _
    have h0 : 0 ≤ 1 - (d : ℝ) / (n : ℝ) := by linarith
    calc (1 - (d : ℝ) / (n : ℝ)) ^ (monoPairs χ).card
        ≤ (Real.exp (-((d : ℝ) / (n : ℝ)))) ^ (monoPairs χ).card :=
          pow_le_pow_left₀ h0 h1 _
      _ = Real.exp (-((d : ℝ) / (n : ℝ)) * ((monoPairs χ).card : ℝ)) := by
          rw [← Real.exp_nat_mul]; ring_nf
  -- Uniform upper bound via `6 * (monoPairs χ).card ≥ n * (n - 3)`.
  have hterm_unif : ∀ χ : Fin n → Fin 3,
      erProb n ((d : ℝ) / (n : ℝ)) (fun g => ∀ e ∈ monoPairs χ, g e = false) ≤
        Real.exp (-((d : ℝ) * ((n - 3 : Nat) : ℝ) / 6)) := by
    intro χ
    refine le_trans (hterm χ) (Real.exp_le_exp.mpr ?_)
    have h6 : ((n * (n - 3) : Nat) : ℝ) ≤ ((6 * (monoPairs χ).card : Nat) : ℝ) := by
      exact_mod_cast six_mul_monoPairs_ge χ
    push_cast at h6
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
    have hstep : (d : ℝ) * ((n - 3 : Nat) : ℝ) / 6 ≤
        ((d : ℝ) / (n : ℝ)) * ((monoPairs χ).card : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
      have : ((d : ℝ) / (n : ℝ)) * ((monoPairs χ).card : ℝ) * 6 =
          ((d : ℝ) / (n : ℝ)) * (6 * ((monoPairs χ).card : ℝ)) := by ring
      rw [this]
      calc (d : ℝ) * ((n - 3 : Nat) : ℝ)
          = ((d : ℝ) / (n : ℝ)) * ((n : ℝ) * ((n - 3 : Nat) : ℝ)) := by field_simp
        _ ≤ ((d : ℝ) / (n : ℝ)) * (6 * ((monoPairs χ).card : ℝ)) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
    linarith
  have hsum_le : erProb n ((d : ℝ) / (n : ℝ)) (fun g => IsKColorable (configToGraph g) 3) ≤
      (3 : ℝ) ^ n * Real.exp (-((d : ℝ) * ((n - 3 : Nat) : ℝ) / 6)) := by
    refine le_trans hub ?_
    calc (∑ χ : Fin n → Fin 3,
          erProb n ((d : ℝ) / (n : ℝ)) (fun g => ∀ e ∈ monoPairs χ, g e = false))
        ≤ ∑ _χ : Fin n → Fin 3, Real.exp (-((d : ℝ) * ((n - 3 : Nat) : ℝ) / 6)) :=
          Finset.sum_le_sum fun χ _ => hterm_unif χ
      _ = ((Fintype.card (Fin n → Fin 3) : Nat) : ℝ) *
            Real.exp (-((d : ℝ) * ((n - 3 : Nat) : ℝ) / 6)) := by simp
      _ = (3 : ℝ) ^ n * Real.exp (-((d : ℝ) * ((n - 3 : Nat) : ℝ) / 6)) := by
          simp [Fintype.card_fin]
  calc (erProb n ((d : ℝ) / (n : ℝ)) (fun g => IsKColorable (configToGraph g) 3)) ^ 9
      ≤ ((3 : ℝ) ^ n * Real.exp (-((d : ℝ) * ((n - 3 : Nat) : ℝ) / 6))) ^ 9 :=
        pow_le_pow_left₀ hprob_nonneg hsum_le 9
    _ = ((3 : ℝ) ^ 9) ^ n * Real.exp (9 * (-((d : ℝ) * ((n - 3 : Nat) : ℝ) / 6))) := by
        rw [mul_pow, ← pow_mul, mul_comm n 9, pow_mul, ← Real.exp_nat_mul]
        norm_num
    _ ≤ ((Real.exp 1) ^ 10) ^ n * Real.exp (9 * (-((d : ℝ) * ((n - 3 : Nat) : ℝ) / 6))) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact pow_le_pow_left₀ (by positivity) three_pow_nine_le_exp_ten n
    _ = Real.exp ((10 : ℝ) * (n : ℝ) - (3 / 2 : ℝ) * (d : ℝ) * ((n - 3 : Nat) : ℝ)) := by
        rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
    _ ≤ Real.exp ((32 : ℝ) - (n : ℝ) / 2) := by
        apply Real.exp_le_exp.mpr
        have hn3 : 3 ≤ n := by omega
        have hcast : ((n - 3 : Nat) : ℝ) = (n : ℝ) - 3 := by
          rw [Nat.cast_sub hn3]; norm_num
        have hd_r : (7 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hn3_nonneg : (0 : ℝ) ≤ (n : ℝ) - 3 := by
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
          linarith
        rw [hcast]
        nlinarith

/-- Concrete non-3-colourability bound: for `d ≥ 7` and `n ≥ 64`,
`erProb n (d / n) (IsKColorable · 3) ≤ Real.exp (((32 : ℝ) - (n : ℝ) / 2) / 9)`. -/
theorem erProb_threeColorable_le_exp {n d : Nat} (hd : 7 ≤ d) (hn : d ≤ n) :
    erProb n ((d : ℝ) / (n : ℝ)) (fun g => IsKColorable (configToGraph g) 3) ≤
      Real.exp (((32 : ℝ) - (n : ℝ) / 2) / 9) := by
  have hnn : 0 ≤ erProb n ((d : ℝ) / (n : ℝ)) (fun g => IsKColorable (configToGraph g) 3) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact erProb_nonneg (by positivity) ((div_le_one hn_pos).mpr (by exact_mod_cast hn)) _
  have hpow : (erProb n ((d : ℝ) / (n : ℝ)) (fun g => IsKColorable (configToGraph g) 3)) ^ 9 ≤
      (Real.exp (((32 : ℝ) - (n : ℝ) / 2) / 9)) ^ 9 := by
    rw [← Real.exp_nat_mul]
    have hmul : (9 : ℝ) * (((32 : ℝ) - (n : ℝ) / 2) / 9) = (32 : ℝ) - (n : ℝ) / 2 := by ring
    rw [show ((9 : Nat) : ℝ) * (((32 : ℝ) - (n : ℝ) / 2) / 9) = (32 : ℝ) - (n : ℝ) / 2 by
      norm_num; ring]
    exact erProb_threeColorable_pow9_le hd hn
  by_contra hgt
  push Not at hgt
  have hlt := pow_lt_pow_left₀ hgt (Real.exp_pos _).le (by decide : 9 ≠ 0)
  linarith

/-! ## Section 4: Event 2 — Elementary `(4 * d)`-Degeneracy Colouring (`χ(G) ≤ 4 * d`) -/

/-- If `G` is not properly `(4 * d)`-colourable, then `G` contains a vertex subset `U` of size
`4 * d + 1 ≤ |U|` with `2 * d * |U| ≤ inducedEdgeCount G U`. -/
theorem exists_dense_subset_of_not_fourD_colorable {n d : Nat} (hd : 1 ≤ d)
    (G : SimpleGraphSpec n) (hnot : ¬ IsKColorable G (4 * d)) :
    ∃ U : Finset (Fin n), 4 * d + 1 ≤ U.card ∧ 2 * d * U.card ≤ inducedEdgeCount G U := by
  by_contra hno
  push Not at hno
  apply hnot
  apply isDegenerate_implies_kColorable G (by omega : 0 < 4 * d)
  intro U hUne
  by_contra hall
  push Not at hall
  have hdeg_le : ∀ u ∈ U, inducedDeg G U u ≤ U.card - 1 := by
    intro u hu
    unfold inducedDeg
    have hsub : U.filter (fun v => G.adj u v = true) ⊆ U.erase u := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvU, hadj⟩
      refine Finset.mem_erase.mpr ⟨?_, hvU⟩
      intro heq; subst heq; rw [G.irrefl] at hadj; exact Bool.false_ne_true hadj
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem hu] at hle
  have hedge_ub : 2 * inducedEdgeCount G U ≤ U.card * (U.card - 1) := by
    rw [← sum_inducedDeg_eq_two_mul_inducedEdgeCount]
    calc ∑ u ∈ U, inducedDeg G U u
        ≤ ∑ _u ∈ U, (U.card - 1) := Finset.sum_le_sum hdeg_le
      _ = U.card * (U.card - 1) := by simp
  have hpos : 0 < U.card := Finset.card_pos.mpr hUne
  have hmul_le : U.card * (4 * d) ≤ U.card * (U.card - 1) := by
    rw [Nat.mul_comm]
    exact le_trans hall hedge_ub
  have h4d_le : 4 * d ≤ U.card - 1 := Nat.le_of_mul_le_mul_left hmul_le hpos
  have hcard_ge : 4 * d + 1 ≤ U.card := by omega
  have hedge := hno U hcard_ge
  have h42 : 4 * d * U.card = 2 * (2 * d * U.card) := by ring
  omega

/-- Geometric tail sum bound: `∑ k ∈ Finset.Ico a b, (1 / 2 : ℝ) ^ k ≤ 2 * (1 / 2 : ℝ) ^ a`. -/
theorem sum_half_pow_Ico_le (a b : Nat) :
    (∑ k ∈ Finset.Ico a b, (1 / 2 : ℝ) ^ k) ≤ 2 * (1 / 2 : ℝ) ^ a := by
  induction b with
  | zero =>
      simp only [Finset.Ico_eq_empty_of_le (Nat.zero_le a), Finset.sum_empty]
      positivity
  | succ b ih =>
      by_cases hab : a ≤ b
      · have hsum : (∑ k ∈ Finset.Ico a (b + 1), (1 / 2 : ℝ) ^ k) =
            2 * (1 / 2 : ℝ) ^ a - 2 * (1 / 2 : ℝ) ^ (b + 1) := by
          clear ih
          induction b, hab using Nat.le_induction with
          | base =>
              simp
              ring
          | succ m hm ihm =>
              rw [Finset.sum_Ico_succ_top (by omega), ihm]
              rw [pow_succ]
              ring
        rw [hsum]
        have hnn : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (b + 1) := by positivity
        linarith
      · have hle : b + 1 ≤ a := by omega
        rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty]
        positivity

/-- **Event 2 (`erProb_not_fourD_colorable_le`):** For `d ≥ 7` and `n ≥ d`, the probability that
`G ~ G(n, d / n)` fails to be properly `(4 * d)`-colourable is at most
`1 / n + 2 * (1 / 2) ^ (Nat.sqrt n + 1)`, which converges to `0` as `n → ∞`. -/
theorem erProb_not_fourD_colorable_le {n d : Nat} (hd : 7 ≤ d) (hn : d ≤ n) :
    erProb n ((d : ℝ) / (n : ℝ)) (fun g => ¬ IsKColorable (configToGraph g) (4 * d)) ≤
      1 / (n : ℝ) + 2 * (1 / 2 : ℝ) ^ (Nat.sqrt n + 1) := by
  have hn_pos : 0 < n := by omega
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hp0 : 0 ≤ (d : ℝ) / (n : ℝ) := by positivity
  have hp1 : (d : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnr_pos).mpr (by exact_mod_cast hn)
  -- Union bound over sizes `s ∈ [4*d + 1, n]`.
  have hmono : erProb n ((d : ℝ) / (n : ℝ)) (fun g => ¬ IsKColorable (configToGraph g) (4 * d)) ≤
      erProb n ((d : ℝ) / (n : ℝ))
        (fun g => ∃ s ∈ Finset.Icc (4 * d + 1) n,
          ∃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            2 * d * s ≤ ((pairsIn U).filter fun e => g e = true).card) := by
    apply erProb_mono hp0 hp1
    intro g hnot
    obtain ⟨U, hUge, hUedge⟩ :=
      exists_dense_subset_of_not_fourD_colorable (by omega) (configToGraph g) hnot
    refine ⟨U.card, Finset.mem_Icc.mpr ⟨hUge, by simpa using Finset.card_le_univ U⟩,
      U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, rfl⟩, ?_⟩
    rwa [← inducedEdgeCount_configToGraph]
  refine le_trans hmono ?_
  refine le_trans (erProb_exists_le_sum hp0 hp1 (Finset.Icc (4 * d + 1) n) _) ?_
  -- Bound each size-`s` slice by `((1 / 2) * (s / n) ^ 2) ^ s`.
  have hslice : ∀ s ∈ Finset.Icc (4 * d + 1) n,
      erProb n ((d : ℝ) / (n : ℝ))
        (fun g => ∃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          2 * d * s ≤ ((pairsIn U).filter fun e => g e = true).card) ≤
        ((1 / 2 : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s := by
    intro s hs
    rcases Finset.mem_Icc.mp hs with ⟨hs_ge, hs_le⟩
    have hs_pos : 1 ≤ s := by omega
    have hsr_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : 1 ≤ 2 * d * s := by nlinarith
    refine le_trans (erProb_exists_le_sum hp0 hp1
      ((Finset.univ : Finset (Fin n)).powersetCard s) _) ?_
    have hU_bound : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        erProb n ((d : ℝ) / (n : ℝ))
          (fun g => 2 * d * s ≤ ((pairsIn U).filter fun e => g e = true).card) ≤
          (Real.exp 1 * (s : ℝ) / (4 * (n : ℝ))) ^ (2 * d * s) := by
      intro U hU
      have hUcard : U.card = s := (Finset.mem_powersetCard.mp hU).2
      refine le_trans (erProb_edge_count_ge_le hp0 hp1 (pairsIn U) (2 * d * s)) ?_
      have hchoose := nat_choose_le_exp_pow (M := (pairsIn U).card) (K := 2 * d * s) hr_pos
      have hpairs_le : ((pairsIn U).card : ℝ) ≤ (s : ℝ) ^ 2 / 2 := by
        have h2 := two_mul_pairsIn_card_le U
        rw [hUcard] at h2
        have h2' : 2 * (pairsIn U).card ≤ s * s := le_trans h2 (Nat.mul_le_mul_left s (by omega))
        have h2r : (2 : ℝ) * ((pairsIn U).card : ℝ) ≤ (s : ℝ) * (s : ℝ) := by exact_mod_cast h2'
        nlinarith
      have hbase : Real.exp 1 * ((pairsIn U).card : ℝ) / ((2 * d * s : Nat) : ℝ) *
          ((d : ℝ) / (n : ℝ)) ≤ Real.exp 1 * (s : ℝ) / (4 * (n : ℝ)) := by
        have hdenom_pos : (0 : ℝ) < ((2 * d * s : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hdr_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have hleft : Real.exp 1 * ((pairsIn U).card : ℝ) / ((2 * d * s : Nat) : ℝ) ≤
            Real.exp 1 * ((s : ℝ) ^ 2 / 2) / ((2 * d * s : Nat) : ℝ) := by
          apply div_le_div_of_nonneg_right _ hdenom_pos.le
          exact mul_le_mul_of_nonneg_left hpairs_le (Real.exp_pos 1).le
        have hmul := mul_le_mul_of_nonneg_right hleft hp0
        have heq : Real.exp 1 * ((s : ℝ) ^ 2 / 2) / ((2 * d * s : Nat) : ℝ) *
            ((d : ℝ) / (n : ℝ)) = Real.exp 1 * (s : ℝ) / (4 * (n : ℝ)) := by
          push_cast
          field_simp
          ring
        linarith
      calc (((pairsIn U).card).choose (2 * d * s) : ℝ) * ((d : ℝ) / (n : ℝ)) ^ (2 * d * s)
          ≤ (Real.exp 1 * ((pairsIn U).card : ℝ) / ((2 * d * s : Nat) : ℝ)) ^ (2 * d * s) *
              ((d : ℝ) / (n : ℝ)) ^ (2 * d * s) :=
            mul_le_mul_of_nonneg_right hchoose (by positivity)
        _ = (Real.exp 1 * ((pairsIn U).card : ℝ) / ((2 * d * s : Nat) : ℝ) *
              ((d : ℝ) / (n : ℝ))) ^ (2 * d * s) := by rw [← mul_pow]
        _ ≤ (Real.exp 1 * (s : ℝ) / (4 * (n : ℝ))) ^ (2 * d * s) :=
            pow_le_pow_left₀ (by positivity) hbase _
    calc (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          erProb n ((d : ℝ) / (n : ℝ))
            (fun g => 2 * d * s ≤ ((pairsIn U).filter fun e => g e = true).card))
        ≤ ∑ _U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            (Real.exp 1 * (s : ℝ) / (4 * (n : ℝ))) ^ (2 * d * s) :=
          Finset.sum_le_sum hU_bound
      _ = ((n.choose s : Nat) : ℝ) * (Real.exp 1 * (s : ℝ) / (4 * (n : ℝ))) ^ (2 * d * s) := by
          simp [Finset.card_powersetCard]
      _ ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s *
            (Real.exp 1 * (s : ℝ) / (4 * (n : ℝ))) ^ (2 * d * s) := by
          apply mul_le_mul_of_nonneg_right (nat_choose_le_exp_pow hs_pos) (by positivity)
      _ = (Real.exp 1 * (Real.exp 1 / 4) ^ (2 * d) * ((s : ℝ) / (n : ℝ)) ^ (2 * d - 1)) ^ s := by
          have h2d : 2 * d = (2 * d - 1) + 1 := by omega
          rw [pow_mul, ← mul_pow]
          congr 1
          have hsep : (Real.exp 1 * (s : ℝ) / (4 * (n : ℝ))) ^ (2 * d) =
              (Real.exp 1 / 4) ^ (2 * d) * ((s : ℝ) / (n : ℝ)) ^ (2 * d) := by
            rw [← mul_pow]; congr 1; ring
          have hpow_sn : ((s : ℝ) / (n : ℝ)) ^ (2 * d) =
              ((s : ℝ) / (n : ℝ)) ^ (2 * d - 1) * ((s : ℝ) / (n : ℝ)) := by
            rw [← pow_succ, ← h2d]
          rw [hsep, hpow_sn]
          field_simp
      _ ≤ ((1 / 2 : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s := by
          apply pow_le_pow_left₀ (by positivity)
          have he4_le1 : Real.exp 1 / 4 ≤ 1 := by linarith [exp_one_lt_three_and_sq_lt_eight.1]
          have hpow14 : (Real.exp 1 / 4) ^ (2 * d) ≤ (Real.exp 1 / 4) ^ 14 :=
            pow_le_pow_of_le_one (by positivity) he4_le1 (by omega)
          have hcoeff : Real.exp 1 * (Real.exp 1 / 4) ^ (2 * d) ≤ 1 / 2 :=
            le_trans (mul_le_mul_of_nonneg_left hpow14 (Real.exp_pos 1).le)
              exp_mul_exp_div_four_pow_14_le_half
          have hsn_le1 : (s : ℝ) / (n : ℝ) ≤ 1 :=
            (div_le_one hnr_pos).mpr (by exact_mod_cast hs_le)
          have hpow2 : ((s : ℝ) / (n : ℝ)) ^ (2 * d - 1) ≤ ((s : ℝ) / (n : ℝ)) ^ 2 :=
            pow_le_pow_of_le_one (by positivity) hsn_le1 (by omega)
          exact mul_le_mul hcoeff hpow2 (by positivity) (by norm_num)
  refine le_trans (Finset.sum_le_sum hslice) ?_
  -- Split `Finset.Icc (4 * d + 1) n` into `s ≤ Nat.sqrt n` and `Nat.sqrt n < s`.
  let S_lo := (Finset.Icc (4 * d + 1) n).filter fun s => s ≤ Nat.sqrt n
  let S_hi := (Finset.Icc (4 * d + 1) n).filter fun s => Nat.sqrt n < s
  have hsplit : (∑ s ∈ Finset.Icc (4 * d + 1) n, ((1 / 2 : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s) =
      (∑ s ∈ S_lo, ((1 / 2 : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s) +
      (∑ s ∈ S_hi, ((1 / 2 : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s) := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.Icc (4 * d + 1) n)
      (fun s => s ≤ Nat.sqrt n) (fun s => ((1 / 2 : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s)
    rw [← h]
    congr 1
    apply Finset.sum_congr
    · ext s; simp [S_hi]
    · intro _ _; rfl
  rw [hsplit]
  have hlo : (∑ s ∈ S_lo, ((1 / 2 : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s) ≤ 1 / (n : ℝ) := by
    have hterm_lo : ∀ s ∈ S_lo, ((1 / 2 : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s ≤
        1 / ((n : ℝ) ^ 2) := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsI, hs_sq⟩
      rcases Finset.mem_Icc.mp hsI with ⟨hs_ge, _⟩
      have hs2_le : s * s ≤ n := le_trans (Nat.mul_le_mul hs_sq hs_sq) (Nat.sqrt_le n)
      have hs2_r : (s : ℝ) ^ 2 ≤ (n : ℝ) := by
        have : (s : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs2_le
        linarith [sq (s : ℝ)]
      have hbase_le : (1 / 2 : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2 ≤ 1 / (n : ℝ) := by
        rw [div_pow]
        have h1 : (s : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ (n : ℝ) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hs2_r (by positivity)
        have h2 : (n : ℝ) / (n : ℝ) ^ 2 = 1 / (n : ℝ) := by field_simp
        have hpos : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
        linarith
      have h1n_le1 : 1 / (n : ℝ) ≤ 1 := by
        rw [div_le_one hnr_pos]; exact_mod_cast (show 1 ≤ n by omega)
      calc ((1 / 2 : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s
          ≤ (1 / (n : ℝ)) ^ s := pow_le_pow_left₀ (by positivity) hbase_le s
        _ ≤ (1 / (n : ℝ)) ^ 2 := pow_le_pow_of_le_one (by positivity) h1n_le1 (by omega)
        _ = 1 / ((n : ℝ) ^ 2) := by rw [div_pow, one_pow]
    have hcard_lo : S_lo.card ≤ n := by
      have hsub : S_lo ⊆ Finset.Icc 1 n := fun s hs => by
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1 with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      exact le_trans (Finset.card_le_card hsub) (by simp)
    calc (∑ s ∈ S_lo, ((1 / 2 : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s)
        ≤ ∑ _s ∈ S_lo, (1 / ((n : ℝ) ^ 2)) := Finset.sum_le_sum hterm_lo
      _ = (S_lo.card : ℝ) * (1 / ((n : ℝ) ^ 2)) := by simp
      _ ≤ (n : ℝ) * (1 / ((n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lo) (by positivity)
      _ = 1 / (n : ℝ) := by field_simp
  have hhi : (∑ s ∈ S_hi, ((1 / 2 : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s) ≤
      2 * (1 / 2 : ℝ) ^ (Nat.sqrt n + 1) := by
    have hterm_hi : ∀ s ∈ S_hi, ((1 / 2 : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s ≤ (1 / 2 : ℝ) ^ s := by
      intro s hs
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1 with ⟨_, hs_le⟩
      have hsn : (s : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnr_pos).mpr (by exact_mod_cast hs_le)
      have hsq : ((s : ℝ) / (n : ℝ)) ^ 2 ≤ 1 := by nlinarith [div_nonneg (Nat.cast_nonneg s) hnr_pos.le]
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have hsub_hi : S_hi ⊆ Finset.Ico (Nat.sqrt n + 1) (n + 1) := fun s hs => by
      rcases Finset.mem_filter.mp hs with ⟨hsI, hs_gt⟩
      exact Finset.mem_Ico.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hsI).2; omega⟩
    calc (∑ s ∈ S_hi, ((1 / 2 : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s)
        ≤ ∑ s ∈ S_hi, (1 / 2 : ℝ) ^ s := Finset.sum_le_sum hterm_hi
      _ ≤ ∑ s ∈ Finset.Ico (Nat.sqrt n + 1) (n + 1), (1 / 2 : ℝ) ^ s :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_hi (fun _ _ _ => by positivity)
      _ ≤ 2 * (1 / 2 : ℝ) ^ (Nat.sqrt n + 1) := sum_half_pow_Ico_le _ _
  linarith

/-! ## Section 5: Event 3 — Local `(n / B, 1 / (3 * Δ))`-Sparsity (Lemma B.1) -/

/-- Maximum-degree threshold `Δ = (5 * d) ^ 5` for the Erdős–Rényi random graph `G(n, d / n)`. -/
def erDelta (d : Nat) : Nat := (5 * d) ^ 5

/-- Sparsity base `A = (4 * d) ^ (3 * Δ + 1)` governing the union-bound decay in Lemma B.1. -/
def erSparsityBase (d : Nat) : Nat := (4 * d) ^ (3 * erDelta d + 1)

/-- Sparsity divisor `B = 2 * (4 * d) ^ (3 * Δ + 1)` so that `ℓ = n / B` satisfies
`A * (ℓ / n) ≤ 1 / 2`. -/
def erSparsityConst (d : Nat) : Nat := 2 * erSparsityBase d

/-- Degree-bound denominator `M = 50 * Δ ^ (c - 1)` from Main Theorem 6.1. -/
def erDegMultiplier (d c : Nat) : Nat := 50 * (erDelta d) ^ (c - 1)

/-- Linear degree divisor `K = 2 * M * B` for `G(n, d / n)` so that `ℓ / M - |T_Δ| ≥ n / K`. -/
def erLinearDivisor (d c : Nat) : Nat := 2 * erDegMultiplier d c * erSparsityConst d

/-- Every `d ≥ 1` has `1 ≤ erDelta d`, `1 ≤ erSparsityBase d`, `1 ≤ erSparsityConst d`,
`1 ≤ erDegMultiplier d c`, and `1 ≤ erLinearDivisor d c`. -/
theorem erParams_pos {d : Nat} (hd : 1 ≤ d) (c : Nat) :
    1 ≤ erDelta d ∧ 1 ≤ erSparsityBase d ∧ 1 ≤ erSparsityConst d ∧
      1 ≤ erDegMultiplier d c ∧ 1 ≤ erLinearDivisor d c := by
  have hΔ : 1 ≤ erDelta d := Nat.pow_pos (by omega)
  have hA : 1 ≤ erSparsityBase d := Nat.pow_pos (by omega)
  have hB : 1 ≤ erSparsityConst d := by dsimp only [erSparsityConst]; omega
  have hM : 1 ≤ erDegMultiplier d c := by
    dsimp only [erDegMultiplier]; exact Nat.mul_pos (by omega) (Nat.pow_pos hΔ)
  have hK : 1 ≤ erLinearDivisor d c := by
    dsimp only [erLinearDivisor]; exact Nat.mul_pos (Nat.mul_pos (by omega) hM) hB
  exact ⟨hΔ, hA, hB, hM, hK⟩

/-- Failure of `IsEdgeSparse G ℓ 1 (3 * Δ)` produces a vertex subset `U` with `3 ≤ |U| ≤ ℓ`
and `|U| + |U| / (3 * Δ) + 1 ≤ inducedEdgeCount G U`. -/
theorem exists_dense_small_subset_of_not_edgeSparse {n ℓ Δ : Nat} (G : SimpleGraphSpec n)
    (hΔ : 1 ≤ Δ) (hnot : ¬ IsEdgeSparse G ℓ 1 (3 * Δ)) :
    ∃ U : Finset (Fin n), 3 ≤ U.card ∧ U.card ≤ ℓ ∧
      U.card + U.card / (3 * Δ) + 1 ≤ inducedEdgeCount G U := by
  unfold IsEdgeSparse at hnot
  push Not at hnot
  rcases hnot with ⟨U, hUℓ, hgt⟩
  have hedge_le : 2 * inducedEdgeCount G U ≤ U.card * (U.card - 1) := by
    have h1 := sum_inducedDeg_eq_two_mul_inducedEdgeCount G U
    have hdeg_le : ∀ u ∈ U, inducedDeg G U u ≤ U.card - 1 := by
      intro u hu
      unfold inducedDeg
      have hsub : U.filter (fun v => G.adj u v = true) ⊆ U.erase u := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvU, hadj⟩
        refine Finset.mem_erase.mpr ⟨?_, hvU⟩
        intro heq; subst heq; rw [G.irrefl] at hadj; exact Bool.false_ne_true hadj
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem hu] at hle
    have hsum : ∑ u ∈ U, inducedDeg G U u ≤ U.card * (U.card - 1) := by
      calc ∑ u ∈ U, inducedDeg G U u
          ≤ ∑ _u ∈ U, (U.card - 1) := Finset.sum_le_sum hdeg_le
        _ = U.card * (U.card - 1) := by simp
    omega
  have hcard3 : 3 ≤ U.card := by
    by_contra hlt3
    have hle2 : U.card ≤ 2 := by omega
    have hedge1 : inducedEdgeCount G U ≤ if U.card = 2 then 1 else 0 := by
      split_ifs with h2
      · rw [h2] at hedge_le; omega
      · have hle1 : U.card ≤ 1 := by omega
        have : U.card * (U.card - 1) = 0 := by
          cases hU : U.card with
          | zero => simp
          | succ k => have hk0 : k = 0 := by omega
                      simp [hk0]
        omega
    split_ifs at hedge1 with h2
    · rw [h2] at hgt
      have hmul := Nat.mul_le_mul_left (3 * Δ) hedge1
      omega
    · have h0 : inducedEdgeCount G U = 0 := by omega
      rw [h0, mul_zero] at hgt
      omega
  have hdiv : U.card + U.card / (3 * Δ) + 1 ≤ inducedEdgeCount G U := by
    have hmod := Nat.div_add_mod U.card (3 * Δ)
    have hrem : U.card % (3 * Δ) < 3 * Δ := Nat.mod_lt U.card (by omega)
    have hexpand : (3 * Δ + 1) * U.card =
        3 * Δ * (U.card + U.card / (3 * Δ)) + U.card % (3 * Δ) := by
      calc (3 * Δ + 1) * U.card
          = 3 * Δ * U.card + U.card := by ring
        _ = 3 * Δ * U.card + (3 * Δ * (U.card / (3 * Δ)) + U.card % (3 * Δ)) := by rw [hmod]
        _ = 3 * Δ * (U.card + U.card / (3 * Δ)) + U.card % (3 * Δ) := by ring
    have hgt' : 3 * Δ * (U.card + U.card / (3 * Δ)) < 3 * Δ * inducedEdgeCount G U := by omega
    have hlt_e : U.card + U.card / (3 * Δ) < inducedEdgeCount G U :=
      Nat.lt_of_mul_lt_mul_left hgt'
    omega
  exact ⟨U, hcard3, hUℓ, hdiv⟩

/-- **Event 3 (Lemma B.1 — `erProb_not_edgeSparse_le`):** For `d ≥ 7` and `n ≥ d`, with
`Δ = erDelta d`, `A = erSparsityBase d`, `B = erSparsityConst d`, and `ℓ = n / B`, the probability
that `G ~ G(n, d / n)` fails to be `(ℓ, 1 / (3 * Δ))`-sparse is at most
`(9 * Δ^2 * A) / n + A^2 / √n + 6 * Δ * (1 / 2) ^ (√n / (3 * Δ) + 1)`. -/
theorem erProb_not_edgeSparse_le {n d : Nat} (hd : 7 ≤ d) (hn : d ≤ n) :
    let Δ := erDelta d
    let A := erSparsityBase d
    let B := erSparsityConst d
    erProb n ((d : ℝ) / (n : ℝ))
        (fun g => ¬ IsEdgeSparse (configToGraph g) (n / B) 1 (3 * Δ)) ≤
      (9 * (Δ : ℝ) ^ 2 * (A : ℝ)) / (n : ℝ) +
        (A : ℝ) ^ 2 / (Nat.sqrt n : ℝ) +
        6 * (Δ : ℝ) * (1 / 2 : ℝ) ^ (Nat.sqrt n / (3 * Δ) + 1) := by
  intro Δ A B
  have hparams := erParams_pos (by omega : 1 ≤ d) 1
  have hΔ : 1 ≤ Δ := hparams.1
  have hA : 1 ≤ A := hparams.2.1
  have hB : 1 ≤ B := hparams.2.2.1
  have hn_pos : 0 < n := by omega
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsqrt_pos : 0 < Nat.sqrt n := Nat.sqrt_pos.mpr hn_pos
  have hsqrtr_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) := Nat.cast_pos.mpr hsqrt_pos
  have hp0 : 0 ≤ (d : ℝ) / (n : ℝ) := by positivity
  have hp1 : (d : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnr_pos).mpr (by exact_mod_cast hn)
  have hℓ_le_n : n / B ≤ n := Nat.div_le_self n B
  -- Union bound over subset sizes `s ∈ [3, n / B]`.
  have hmono : erProb n ((d : ℝ) / (n : ℝ))
        (fun g => ¬ IsEdgeSparse (configToGraph g) (n / B) 1 (3 * Δ)) ≤
      erProb n ((d : ℝ) / (n : ℝ))
        (fun g => ∃ s ∈ Finset.Icc 3 (n / B),
          ∃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            s + s / (3 * Δ) + 1 ≤ ((pairsIn U).filter fun e => g e = true).card) := by
    apply erProb_mono hp0 hp1
    intro g hnot
    obtain ⟨U, hU3, hUℓ, hUe⟩ := exists_dense_small_subset_of_not_edgeSparse (configToGraph g) hΔ hnot
    refine ⟨U.card, Finset.mem_Icc.mpr ⟨hU3, hUℓ⟩,
      U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, rfl⟩, ?_⟩
    rwa [← inducedEdgeCount_configToGraph]
  refine le_trans hmono ?_
  refine le_trans (erProb_exists_le_sum hp0 hp1 (Finset.Icc 3 (n / B)) _) ?_
  -- Bound each size-`s` slice by `((A : ℝ) * (s / n)) ^ (s / (3 * Δ) + 1)`.
  have hslice : ∀ s ∈ Finset.Icc 3 (n / B),
      erProb n ((d : ℝ) / (n : ℝ))
        (fun g => ∃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          s + s / (3 * Δ) + 1 ≤ ((pairsIn U).filter fun e => g e = true).card) ≤
        ((A : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (s / (3 * Δ) + 1) := by
    intro s hs
    rcases Finset.mem_Icc.mp hs with ⟨hs3, hsℓ⟩
    set r := s / (3 * Δ) + 1
    set m := s + r
    have hm_eq : s + s / (3 * Δ) + 1 = m := by dsimp only [m, r]; ring
    have hs_pos : 1 ≤ s := by omega
    have hm_pos : 1 ≤ m := le_trans hs_pos (Nat.le_add_right s r)
    have hsr_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmr_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hsm : s ≤ m := Nat.le_add_right s r
    have hm_le_r : m ≤ (3 * Δ + 1) * r := by
      have hdiv := Nat.div_add_mod s (3 * Δ)
      have hmod := Nat.mod_lt s (by omega : 0 < 3 * Δ)
      have hs_lt : s < (3 * Δ) * r := by
        dsimp only [r]; rw [Nat.mul_add, Nat.mul_one]; omega
      dsimp only [m]
      have : (3 * Δ + 1) * r = (3 * Δ) * r + r := by ring
      omega
    refine le_trans (erProb_exists_le_sum hp0 hp1
      ((Finset.univ : Finset (Fin n)).powersetCard s) _) ?_
    have hU_bound : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        erProb n ((d : ℝ) / (n : ℝ))
          (fun g => s + s / (3 * Δ) + 1 ≤ ((pairsIn U).filter fun e => g e = true).card) ≤
          (Real.exp 1 * (d : ℝ) * (s : ℝ) / (2 * (n : ℝ))) ^ m := by
      intro U hU
      rw [hm_eq]
      have hUcard : U.card = s := (Finset.mem_powersetCard.mp hU).2
      refine le_trans (erProb_edge_count_ge_le hp0 hp1 (pairsIn U) m) ?_
      have hchoose := nat_choose_le_exp_pow (M := (pairsIn U).card) (K := m) hm_pos
      have hpairs_le : ((pairsIn U).card : ℝ) ≤ (s : ℝ) ^ 2 / 2 := by
        have h2 := two_mul_pairsIn_card_le U
        rw [hUcard] at h2
        have h2' : 2 * (pairsIn U).card ≤ s * s := le_trans h2 (Nat.mul_le_mul_left s (by omega))
        have h2r : (2 : ℝ) * ((pairsIn U).card : ℝ) ≤ (s : ℝ) * (s : ℝ) := by exact_mod_cast h2'
        nlinarith
      have hs2_div_m : (s : ℝ) ^ 2 / (m : ℝ) ≤ (s : ℝ) := by
        rw [div_le_iff₀ hmr_pos]
        have hsmr : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsm
        nlinarith
      have hbase : Real.exp 1 * ((pairsIn U).card : ℝ) / (m : ℝ) * ((d : ℝ) / (n : ℝ)) ≤
          Real.exp 1 * (d : ℝ) * (s : ℝ) / (2 * (n : ℝ)) := by
        have h1 : Real.exp 1 * ((pairsIn U).card : ℝ) / (m : ℝ) ≤
            Real.exp 1 * ((s : ℝ) ^ 2 / 2) / (m : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpairs_le (Real.exp_pos 1).le) hmr_pos.le
        have h2 : Real.exp 1 * ((s : ℝ) ^ 2 / 2) / (m : ℝ) =
            (Real.exp 1 / 2) * ((s : ℝ) ^ 2 / (m : ℝ)) := by ring
        have h3 : (Real.exp 1 / 2) * ((s : ℝ) ^ 2 / (m : ℝ)) ≤ (Real.exp 1 / 2) * (s : ℝ) :=
          mul_le_mul_of_nonneg_left hs2_div_m (by positivity)
        have h4 : Real.exp 1 * ((pairsIn U).card : ℝ) / (m : ℝ) ≤ (Real.exp 1 / 2) * (s : ℝ) := by
          linarith
        have h5 := mul_le_mul_of_nonneg_right h4 hp0
        have heq : (Real.exp 1 / 2) * (s : ℝ) * ((d : ℝ) / (n : ℝ)) =
            Real.exp 1 * (d : ℝ) * (s : ℝ) / (2 * (n : ℝ)) := by ring
        linarith
      calc (((pairsIn U).card).choose m : ℝ) * ((d : ℝ) / (n : ℝ)) ^ m
          ≤ (Real.exp 1 * ((pairsIn U).card : ℝ) / (m : ℝ)) ^ m * ((d : ℝ) / (n : ℝ)) ^ m :=
            mul_le_mul_of_nonneg_right hchoose (by positivity)
        _ = (Real.exp 1 * ((pairsIn U).card : ℝ) / (m : ℝ) * ((d : ℝ) / (n : ℝ))) ^ m := by
            rw [← mul_pow]
        _ ≤ (Real.exp 1 * (d : ℝ) * (s : ℝ) / (2 * (n : ℝ))) ^ m :=
            pow_le_pow_left₀ (by positivity) hbase m
    have he2 : Real.exp 1 ^ 2 < 8 := exp_one_lt_three_and_sq_lt_eight.2
    have he3 : Real.exp 1 < 3 := exp_one_lt_three_and_sq_lt_eight.1
    have h4d_ge1 : (1 : ℝ) ≤ (4 * d : ℝ) := by
      have : 1 ≤ 4 * d := by omega
      exact_mod_cast this
    have hcoeff1 : Real.exp 1 * (Real.exp 1 * (d : ℝ) / 2) ≤ (4 * d : ℝ) := by
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
    have hcoeff2 : Real.exp 1 * (d : ℝ) / 2 ≤ (4 * d : ℝ) := by
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
    calc (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          erProb n ((d : ℝ) / (n : ℝ))
            (fun g => s + s / (3 * Δ) + 1 ≤ ((pairsIn U).filter fun e => g e = true).card))
        ≤ ∑ _U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            (Real.exp 1 * (d : ℝ) * (s : ℝ) / (2 * (n : ℝ))) ^ m := Finset.sum_le_sum hU_bound
      _ = ((n.choose s : Nat) : ℝ) * (Real.exp 1 * (d : ℝ) * (s : ℝ) / (2 * (n : ℝ))) ^ m := by
          simp [Finset.card_powersetCard]
      _ ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s *
            (Real.exp 1 * (d : ℝ) * (s : ℝ) / (2 * (n : ℝ))) ^ (s + r) := by
          apply mul_le_mul_of_nonneg_right (nat_choose_le_exp_pow hs_pos) (by positivity)
      _ = (Real.exp 1 * (Real.exp 1 * (d : ℝ) / 2)) ^ s *
            (Real.exp 1 * (d : ℝ) / 2) ^ r * ((s : ℝ) / (n : ℝ)) ^ r := by
          rw [pow_add, ← mul_assoc, ← mul_pow]
          have h1 : Real.exp 1 * (n : ℝ) / (s : ℝ) *
              (Real.exp 1 * (d : ℝ) * (s : ℝ) / (2 * (n : ℝ))) =
              Real.exp 1 * (Real.exp 1 * (d : ℝ) / 2) := by field_simp
          have h2 : (Real.exp 1 * (d : ℝ) * (s : ℝ) / (2 * (n : ℝ))) ^ r =
              (Real.exp 1 * (d : ℝ) / 2) ^ r * ((s : ℝ) / (n : ℝ)) ^ r := by
            rw [← mul_pow]; congr 1; ring
          rw [h1, h2, mul_assoc]
      _ ≤ (4 * (d : ℝ)) ^ s * (4 * (d : ℝ)) ^ r * ((s : ℝ) / (n : ℝ)) ^ r := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) hcoeff1 s)
            (pow_le_pow_left₀ (by positivity) hcoeff2 r) (by positivity) (by positivity)
      _ = (4 * (d : ℝ)) ^ m * ((s : ℝ) / (n : ℝ)) ^ r := by rw [← pow_add]
      _ ≤ (4 * (d : ℝ)) ^ ((3 * Δ + 1) * r) * ((s : ℝ) / (n : ℝ)) ^ r := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_right₀ h4d_ge1 hm_le_r
      _ = ((A : ℝ) * ((s : ℝ) / (n : ℝ))) ^ r := by
          rw [pow_mul, ← mul_pow]
          congr 2
          dsimp only [A, erSparsityBase]
          push_cast; ring
  refine le_trans (Finset.sum_le_sum hslice) ?_
  -- Every `s ≤ n / B` satisfies `A * (s / n) ≤ 1 / 2`.
  have hbase_half : ∀ s ∈ Finset.Icc 3 (n / B), (A : ℝ) * ((s : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
    intro s hs
    have hsℓ := (Finset.mem_Icc.mp hs).2
    have hmul : 2 * A * s ≤ n := by
      have h1 : B * (n / B) ≤ n := Nat.mul_div_le n B
      have h2 : B * s ≤ B * (n / B) := Nat.mul_le_mul_left B hsℓ
      dsimp only [B, A, erSparsityConst] at h1 h2 ⊢
      omega
    have hmul_r : (2 : ℝ) * (A : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmul
    rw [mul_div_assoc', div_le_iff₀ hnr_pos]
    linarith
  -- Partition `Icc 3 (n / B)` into `S_1` (`s < 3 * Δ`), `S_2` (`3 * Δ ≤ s ≤ √n`), `S_3` (`√n < s`).
  let I := Finset.Icc 3 (n / B)
  let S₁ := I.filter fun s => s < 3 * Δ
  let S₂ := I.filter fun s => 3 * Δ ≤ s ∧ s ≤ Nat.sqrt n
  let S₃ := I.filter fun s => 3 * Δ ≤ s ∧ Nat.sqrt n < s
  have hpart : (∑ s ∈ I, ((A : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (s / (3 * Δ) + 1)) ≤
      (∑ s ∈ S₁, ((A : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (s / (3 * Δ) + 1)) +
      (∑ s ∈ S₂, ((A : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (s / (3 * Δ) + 1)) +
      (∑ s ∈ S₃, ((A : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (s / (3 * Δ) + 1)) := by
    have hcov : I ⊆ S₁ ∪ (S₂ ∪ S₃) := by
      intro s hs
      by_cases h1 : s < 3 * Δ
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, h1⟩)
      · by_cases h2 : s ≤ Nat.sqrt n
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, Nat.le_of_not_lt h1, h2⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hs, Nat.le_of_not_lt h1, Nat.lt_of_not_le h2⟩))
    have hdisj23 : Disjoint S₂ S₃ := by
      rw [Finset.disjoint_left]
      intro s hs2 hs3
      have h2 := (Finset.mem_filter.mp hs2).2.2
      have h3 := (Finset.mem_filter.mp hs3).2.2
      omega
    have hdisj1 : Disjoint S₁ (S₂ ∪ S₃) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs23
      have h1 := (Finset.mem_filter.mp hs1).2
      rcases Finset.mem_union.mp hs23 with hs2 | hs3
      · have := (Finset.mem_filter.mp hs2).2.1; omega
      · have := (Finset.mem_filter.mp hs3).2.1; omega
    have h1 : (∑ s ∈ I, ((A : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (s / (3 * Δ) + 1)) ≤
        ∑ s ∈ S₁ ∪ (S₂ ∪ S₃), ((A : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (s / (3 * Δ) + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj23] at h1
    linarith
  -- Piece 1 (`S₁`: `s < 3 * Δ`, `r = 1`).
  have hS₁ : (∑ s ∈ S₁, ((A : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (s / (3 * Δ) + 1)) ≤
      (9 * (Δ : ℝ) ^ 2 * (A : ℝ)) / (n : ℝ) := by
    have hterm : ∀ s ∈ S₁,
        ((A : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (s / (3 * Δ) + 1) ≤
          (A : ℝ) * (3 * (Δ : ℝ)) / (n : ℝ) := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨_, hlt⟩
      have hdiv0 : s / (3 * Δ) = 0 := Nat.div_eq_of_lt hlt
      rw [hdiv0, zero_add, pow_one, mul_div_assoc']
      apply div_le_div_of_nonneg_right _ hnr_pos.le
      have hsr : (s : ℝ) ≤ 3 * (Δ : ℝ) := by exact_mod_cast hlt.le
      exact mul_le_mul_of_nonneg_left hsr (Nat.cast_nonneg A)
    have hcard : S₁.card ≤ 3 * Δ := by
      have hsub : S₁ ⊆ Finset.range (3 * Δ) := fun s hs =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
      exact le_trans (Finset.card_le_card hsub) (by simp)
    calc (∑ s ∈ S₁, ((A : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (s / (3 * Δ) + 1))
        ≤ ∑ _s ∈ S₁, ((A : ℝ) * (3 * (Δ : ℝ)) / (n : ℝ)) := Finset.sum_le_sum hterm
      _ = (S₁.card : ℝ) * ((A : ℝ) * (3 * (Δ : ℝ)) / (n : ℝ)) := by simp
      _ ≤ (3 * (Δ : ℝ)) * ((A : ℝ) * (3 * (Δ : ℝ)) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (9 * (Δ : ℝ) ^ 2 * (A : ℝ)) / (n : ℝ) := by ring
  -- Piece 2 (`S₂`: `3 * Δ ≤ s ≤ √n`, `r ≥ 2`).
  have hS₂ : (∑ s ∈ S₂, ((A : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (s / (3 * Δ) + 1)) ≤
      (A : ℝ) ^ 2 / (Nat.sqrt n : ℝ) := by
    have hterm : ∀ s ∈ S₂,
        ((A : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (s / (3 * Δ) + 1) ≤ (A : ℝ) ^ 2 / (n : ℝ) := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsI, hs_ge, hs_sq⟩
      have hr2 : 2 ≤ s / (3 * Δ) + 1 := by
        have : 1 ≤ s / (3 * Δ) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        omega
      have hb1 : (A : ℝ) * ((s : ℝ) / (n : ℝ)) ≤ 1 := by linarith [hbase_half s hsI]
      have hs2_le : s * s ≤ n := le_trans (Nat.mul_le_mul hs_sq hs_sq) (Nat.sqrt_le n)
      have hs2_r : (s : ℝ) ^ 2 ≤ (n : ℝ) := by
        have : (s : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs2_le
        linarith [sq (s : ℝ)]
      calc ((A : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (s / (3 * Δ) + 1)
          ≤ ((A : ℝ) * ((s : ℝ) / (n : ℝ))) ^ 2 :=
            pow_le_pow_of_le_one (by positivity) hb1 hr2
        _ = (A : ℝ) ^ 2 * ((s : ℝ) ^ 2 / (n : ℝ) ^ 2) := by rw [mul_pow, div_pow]
        _ ≤ (A : ℝ) ^ 2 * ((n : ℝ) / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hs2_r (by positivity)) (by positivity)
        _ = (A : ℝ) ^ 2 / (n : ℝ) := by field_simp
    have hcard : S₂.card ≤ Nat.sqrt n := by
      have hsub : S₂ ⊆ Finset.Icc 1 (Nat.sqrt n) := fun s hs => by
        rcases Finset.mem_filter.mp hs with ⟨hsI, _, hs_sq⟩
        exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hsI).1; omega, hs_sq⟩
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hsq_div : (Nat.sqrt n : ℝ) / (n : ℝ) ≤ 1 / (Nat.sqrt n : ℝ) := by
      rw [div_le_div_iff₀ hnr_pos hsqrtr_pos, one_mul]
      have hle : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      exact_mod_cast hle
    calc (∑ s ∈ S₂, ((A : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (s / (3 * Δ) + 1))
        ≤ ∑ _s ∈ S₂, ((A : ℝ) ^ 2 / (n : ℝ)) := Finset.sum_le_sum hterm
      _ = (S₂.card : ℝ) * ((A : ℝ) ^ 2 / (n : ℝ)) := by simp
      _ ≤ (Nat.sqrt n : ℝ) * ((A : ℝ) ^ 2 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (A : ℝ) ^ 2 * ((Nat.sqrt n : ℝ) / (n : ℝ)) := by ring
      _ ≤ (A : ℝ) ^ 2 * (1 / (Nat.sqrt n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq_div (by positivity)
      _ = (A : ℝ) ^ 2 / (Nat.sqrt n : ℝ) := by ring
  -- Piece 3 (`S₃`: `√n < s ≤ n / B`, grouped by `k = s / (3 * Δ) + 1`).
  have hS₃ : (∑ s ∈ S₃, ((A : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (s / (3 * Δ) + 1)) ≤
      6 * (Δ : ℝ) * (1 / 2 : ℝ) ^ (Nat.sqrt n / (3 * Δ) + 1) := by
    let K_range := Finset.Ico (Nat.sqrt n / (3 * Δ) + 1) (n + 2)
    have hterm_half : ∀ s ∈ S₃,
        ((A : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (s / (3 * Δ) + 1) ≤
          (1 / 2 : ℝ) ^ (s / (3 * Δ) + 1) := fun s hs =>
      pow_le_pow_left₀ (by positivity) (hbase_half s (Finset.mem_filter.mp hs).1) _
    have hgroup : (∑ s ∈ S₃, (1 / 2 : ℝ) ^ (s / (3 * Δ) + 1)) =
        ∑ k ∈ K_range, ∑ s ∈ S₃.filter (fun s => s / (3 * Δ) + 1 = k), (1 / 2 : ℝ) ^ k := by
      have hmaps : ∀ s ∈ S₃, s / (3 * Δ) + 1 ∈ K_range := by
        intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsI, _, hs_gt⟩
        have hs_le_n : s ≤ n := le_trans (Finset.mem_Icc.mp hsI).2 hℓ_le_n
        refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
        · exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.le_of_lt hs_gt)) 1
        · have : s / (3 * Δ) ≤ s := Nat.div_le_self s (3 * Δ)
          omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro s hs
      rw [(Finset.mem_filter.mp hs).2]
    have hfiber_card : ∀ k ∈ K_range,
        (S₃.filter (fun s => s / (3 * Δ) + 1 = k)).card ≤ 3 * Δ := by
      intro k hk
      have hk1 : 1 ≤ k := le_trans (Nat.le_add_left 1 _) (Finset.mem_Ico.mp hk).1
      have hsub : S₃.filter (fun s => s / (3 * Δ) + 1 = k) ⊆
          Finset.Ico ((k - 1) * (3 * Δ)) (k * (3 * Δ)) := by
        intro s hs
        have hdiv_eq : s / (3 * Δ) = k - 1 := by
          have := (Finset.mem_filter.mp hs).2; omega
        have h1 : (k - 1) * (3 * Δ) ≤ s := by
          rw [← hdiv_eq, Nat.mul_comm]; exact Nat.mul_div_le s (3 * Δ)
        have h2 : s < k * (3 * Δ) := by
          have hmod := Nat.div_add_mod s (3 * Δ)
          have hrem := Nat.mod_lt s (by omega : 0 < 3 * Δ)
          have hk_eq : k = (k - 1) + 1 := by omega
          rw [hk_eq, Nat.add_mul, Nat.one_mul, ← hdiv_eq, Nat.mul_comm (s / (3 * Δ)) (3 * Δ)]
          omega
        exact Finset.mem_Ico.mpr ⟨h1, h2⟩
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hle
      have hdiff : k * (3 * Δ) - (k - 1) * (3 * Δ) = 3 * Δ := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_lhs => arg 1; rw [hk_eq, Nat.add_mul, Nat.one_mul]
        exact Nat.add_sub_cancel_left _ _
      omega
    calc (∑ s ∈ S₃, ((A : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (s / (3 * Δ) + 1))
        ≤ ∑ s ∈ S₃, (1 / 2 : ℝ) ^ (s / (3 * Δ) + 1) := Finset.sum_le_sum hterm_half
      _ = ∑ k ∈ K_range, ∑ s ∈ S₃.filter (fun s => s / (3 * Δ) + 1 = k), (1 / 2 : ℝ) ^ k :=
          hgroup
      _ ≤ ∑ k ∈ K_range, (3 * (Δ : ℝ)) * (1 / 2 : ℝ) ^ k := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber_card k hk) (by positivity)
      _ = (3 * (Δ : ℝ)) * ∑ k ∈ K_range, (1 / 2 : ℝ) ^ k := by rw [← Finset.mul_sum]
      _ ≤ (3 * (Δ : ℝ)) * (2 * (1 / 2 : ℝ) ^ (Nat.sqrt n / (3 * Δ) + 1)) :=
          mul_le_mul_of_nonneg_left (sum_half_pow_Ico_le _ _) (by positivity)
      _ = 6 * (Δ : ℝ) * (1 / 2 : ℝ) ^ (Nat.sqrt n / (3 * Δ) + 1) := by ring
  linarith

/-! ## Section 6: Event 4 — Small High-Degree Vertex Set `T_Δ` (Lemma 6.3) -/

/-- Set of unordered vertex pairs touching a subset `S : Finset (Fin n)` (at least one endpoint
in `S`). -/
noncomputable def touchingPairs {n : Nat} (S : Finset (Fin n)) : Finset (EdgePair n) :=
  Finset.univ.filter fun e => e.1.1 ∈ S ∨ e.1.2 ∈ S

/-- Cardinality bound `(touchingPairs S).card ≤ S.card * n` via an explicit injection into
`S ×ˢ Finset.univ`. -/
theorem touchingPairs_card_le {n : Nat} (S : Finset (Fin n)) :
    (touchingPairs S).card ≤ S.card * n := by
  classical
  let f : EdgePair n → Fin n × Fin n := fun e =>
    if e.1.1 ∈ S then (e.1.1, e.1.2) else (e.1.2, e.1.1)
  have hmaps : ∀ e ∈ touchingPairs S, f e ∈ S ×ˢ (Finset.univ : Finset (Fin n)) := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with h1 | h2
    · dsimp only [f]; simp only [h1, ↓reduceIte]
      exact Finset.mem_product.mpr ⟨h1, Finset.mem_univ _⟩
    · dsimp only [f]
      split_ifs with h1
      · exact Finset.mem_product.mpr ⟨h1, Finset.mem_univ _⟩
      · exact Finset.mem_product.mpr ⟨h2, Finset.mem_univ _⟩
  have hinj : Set.InjOn f (touchingPairs S : Set (EdgePair n)) := by
    intro e₁ _ e₂ _ heq
    dsimp only [f] at heq
    split_ifs at heq with h1 h2 h2'
    · exact Subtype.ext heq
    · rcases Prod.mk.inj heq with ⟨ha, hb⟩
      have hlt1 : e₁.1.1.val < e₁.1.2.val := e₁.2
      have hlt2 : e₂.1.1.val < e₂.1.2.val := e₂.2
      rw [ha, hb] at hlt1
      omega
    · rcases Prod.mk.inj heq with ⟨ha, hb⟩
      have hlt1 : e₁.1.1.val < e₁.1.2.val := e₁.2
      have hlt2 : e₂.1.1.val < e₂.1.2.val := e₂.2
      rw [← ha, ← hb] at hlt2
      omega
    · rcases Prod.mk.inj heq with ⟨ha, hb⟩
      exact Subtype.ext (Prod.ext hb ha)
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  simpa [Finset.card_product] using hcard

/-- Canonical unordered edge pair from two distinct vertices `u ≠ v`. -/
def mkEdgePair {n : Nat} (u v : Fin n) (hne : u ≠ v) : EdgePair n :=
  if h : u.val < v.val then ⟨(u, v), h⟩
  else ⟨(v, u), Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (fun heq => hne (Fin.ext heq.symm))⟩

/-- Active-edge characterization of `mkEdgePair`. -/
theorem configToGraph_adj_mkEdgePair {n : Nat} (g : EdgeConfig n) {u v : Fin n} (hne : u ≠ v) :
    g (mkEdgePair u v hne) = (configToGraph g).adj u v := by
  unfold mkEdgePair
  split_ifs with h
  · exact (configToGraph_adj_edgePair g ⟨(u, v), h⟩).symm
  · rw [← configToGraph_adj_edgePair g ⟨(v, u), _⟩, (configToGraph g).symm]

/-- Deterministic greedy extraction: if no vertex subset `T` of size `< t` leaves maximum degree
`≤ Δ` on `V \ T`, then there exists `S` of size `t` with at least `t * Δ` active edges touching
`S`. -/
theorem exists_touching_edges_of_no_small_TDelta {n Δ t : Nat} (g : EdgeConfig n)
    (hno : ¬ ∃ T : Finset (Fin n), T.card < t ∧
      ∀ v : Fin n, v ∉ T → inducedDeg (configToGraph g) (Finset.univ \ T) v ≤ Δ) :
    ∃ S : Finset (Fin n), S.card = t ∧
      t * Δ ≤ ((touchingPairs S).filter fun e => g e = true).card := by
  have hbuild : ∀ m : Nat, m ≤ t →
      ∃ S : Finset (Fin n), S.card = m ∧
        m * Δ ≤ ((touchingPairs S).filter fun e => g e = true).card := by
    intro m
    induction m with
    | zero =>
        intro _
        exact ⟨∅, rfl, by simp⟩
    | succ m ih =>
        intro hmt
        obtain ⟨S, hScard, hSedges⟩ := ih (by omega)
        have hlt : S.card < t := by omega
        have hex_v : ∃ v : Fin n, v ∉ S ∧ Δ < inducedDeg (configToGraph g) (Finset.univ \ S) v := by
          by_contra hall
          push Not at hall
          exact hno ⟨S, hlt, hall⟩
        rcases hex_v with ⟨v, hvS, hvdeg⟩
        let nbrs := (Finset.univ \ S).filter fun u => (configToGraph g).adj v u = true
        have hnbrs_card : Δ ≤ nbrs.card := by
          dsimp only [nbrs]; unfold inducedDeg at hvdeg; omega
        have hv_ne : ∀ u ∈ nbrs, v ≠ u := by
          intro u hu heq
          subst heq
          have hadj := (Finset.mem_filter.mp hu).2
          rw [(configToGraph g).irrefl] at hadj
          exact Bool.false_ne_true hadj
        let newPairs : Finset (EdgePair n) :=
          nbrs.attach.image fun u => mkEdgePair v u.1 (hv_ne u.1 u.2)
        have hnew_card : newPairs.card = nbrs.card := by
          rw [Finset.card_image_of_injective]
          · exact Finset.card_attach
          · intro u₁ u₂ heq
            have h1 : (mkEdgePair v u₁.1 (hv_ne u₁.1 u₁.2)).1 =
                (mkEdgePair v u₂.1 (hv_ne u₂.1 u₂.2)).1 := congrArg Subtype.val heq
            unfold mkEdgePair at h1
            split_ifs at h1 with hlt1 hlt2 hlt2'
            · exact Subtype.ext (Prod.mk.inj h1).2
            · rcases Prod.mk.inj h1 with ⟨_, hb⟩
              exact absurd hb.symm (hv_ne u₁.1 u₁.2)
            · rcases Prod.mk.inj h1 with ⟨_, hb⟩
              exact absurd hb (hv_ne u₂.1 u₂.2)
            · exact Subtype.ext (Prod.mk.inj h1).1
        have hdisj : Disjoint ((touchingPairs S).filter fun e => g e = true) newPairs := by
          rw [Finset.disjoint_left]
          intro e heS heNew
          rcases Finset.mem_image.mp heNew with ⟨⟨u, hu⟩, _, rfl⟩
          have hu_not_S : u ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2
          have htch := (Finset.mem_filter.mp (Finset.mem_filter.mp heS).1).2
          unfold mkEdgePair at htch
          split_ifs at htch with hlt'
          · exact htch.elim hvS hu_not_S
          · exact htch.elim hu_not_S hvS
        have hsub : ((touchingPairs S).filter fun e => g e = true) ∪ newPairs ⊆
            (touchingPairs (insert v S)).filter fun e => g e = true := by
          intro e he
          rcases Finset.mem_union.mp he with heS | heNew
          · rcases Finset.mem_filter.mp heS with ⟨htch, hge⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hge⟩
            rcases (Finset.mem_filter.mp htch).2 with h1 | h2
            · exact Or.inl (Finset.mem_insert_of_mem h1)
            · exact Or.inr (Finset.mem_insert_of_mem h2)
          · rcases Finset.mem_image.mp heNew with ⟨⟨u, hu⟩, _, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · unfold mkEdgePair
              split_ifs
              · exact Or.inl (Finset.mem_insert_self v S)
              · exact Or.inr (Finset.mem_insert_self v S)
            · rw [configToGraph_adj_mkEdgePair g]
              exact (Finset.mem_filter.mp hu).2
        refine ⟨insert v S, by rw [Finset.card_insert_of_notMem hvS, hScard], ?_⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, hnew_card] at hle
        rw [Nat.succ_mul]
        omega
  exact hbuild t le_rfl

/-- Elementary algebraic inequality powering Lemma 6.3: for `d ≥ 7` and any `c` with
`1 ≤ c` and `6 * c ≤ erDelta d`, with `Δ = erDelta d` and `K = erLinearDivisor d c`,
`2 * K * Real.exp 1 * (Real.exp 1 * d / Δ) ^ Δ ≤ 1 / 2`. -/
theorem er_lemma6_3_decay_base_le_half {d c : Nat} (hd : 7 ≤ d) (hc1 : 1 ≤ c)
    (hcΔ : 6 * c ≤ erDelta d) :
    let Δ := erDelta d
    let K := erLinearDivisor d c
    2 * (K : ℝ) * Real.exp 1 * (Real.exp 1 * (d : ℝ) / (Δ : ℝ)) ^ Δ ≤ 1 / 2 := by
  intro Δ K
  have hparams := erParams_pos (by omega : 1 ≤ d) c
  have hΔ_pos : 1 ≤ Δ := hparams.1
  have hΔr_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos
  have he3 : Real.exp 1 < 3 := exp_one_lt_three_and_sq_lt_eight.1
  -- Step 1: `Real.exp 1 * d / Δ ≤ 1 / (4 * (4 * d) ^ 4)` since `3 * 4 * 256 = 3072 ≤ 3125 = 5^5`.
  have hstep1 : Real.exp 1 * (d : ℝ) / (Δ : ℝ) ≤ 1 / (4 * (4 * (d : ℝ)) ^ 4) := by
    have hden_pos : (0 : ℝ) < 4 * (4 * (d : ℝ)) ^ 4 := by positivity
    rw [div_le_div_iff₀ hΔr_pos hden_pos, one_mul]
    have hΔ_eq : (Δ : ℝ) = 3125 * (d : ℝ) ^ 5 := by
      dsimp only [Δ, erDelta]; push_cast; ring
    have hprod_eq : 3 * (d : ℝ) * (4 * (4 * (d : ℝ)) ^ 4) = 3072 * (d : ℝ) ^ 5 := by ring
    have hlt_mul : Real.exp 1 * (d : ℝ) * (4 * (4 * (d : ℝ)) ^ 4) ≤
        3 * (d : ℝ) * (4 * (4 * (d : ℝ)) ^ 4) := by
      have hfac_nn : (0 : ℝ) ≤ (d : ℝ) * (4 * (4 * (d : ℝ)) ^ 4) := by positivity
      nlinarith
    have hd5_nn : (0 : ℝ) ≤ (d : ℝ) ^ 5 := by positivity
    linarith
  -- Step 2: `6 * K ≤ (4 * d) ^ (4 * Δ)` via `Δ ≤ (4 * d) ^ 6` and `1200 ≤ (4 * d) ^ 3`.
  have h6K_nat : 6 * K ≤ (4 * d) ^ (4 * Δ) := by
    have h1200 : 1200 ≤ (4 * d) ^ 3 := by
      have h28 : 28 ≤ 4 * d := by omega
      calc 1200 ≤ 28 ^ 3 := by decide
        _ ≤ (4 * d) ^ 3 := Nat.pow_le_pow_left h28 3
    have hΔ_le : Δ ≤ (4 * d) ^ 6 := by
      dsimp only [Δ, erDelta]
      have hd1 : 1 ≤ d := by omega
      have h5 : (5 * d) ^ 5 = 3125 * d ^ 5 := by ring
      have h4 : (4 * d) ^ 6 = 4096 * d ^ 5 * d := by ring
      have hd5 : d ^ 5 ≤ d ^ 5 * d := Nat.le_mul_of_pos_right _ hd1
      rw [h5, h4]
      nlinarith
    have hK_eq : 6 * K = 1200 * Δ ^ (c - 1) * (4 * d) ^ (3 * Δ + 1) := by
      dsimp only [K, erLinearDivisor, erDegMultiplier, erSparsityConst, erSparsityBase, Δ]
      ring
    have hexp_le : 3 + 6 * (c - 1) + (3 * Δ + 1) ≤ 4 * Δ := by omega
    calc 6 * K
        = 1200 * Δ ^ (c - 1) * (4 * d) ^ (3 * Δ + 1) := hK_eq
      _ ≤ (4 * d) ^ 3 * ((4 * d) ^ 6) ^ (c - 1) * (4 * d) ^ (3 * Δ + 1) := by
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul h1200 (Nat.pow_le_pow_left hΔ_le (c - 1))
      _ = (4 * d) ^ (3 + 6 * (c - 1) + (3 * Δ + 1)) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ (4 * d) ^ (4 * Δ) := Nat.pow_le_pow_right (by omega) hexp_le
  have h6K_r : 2 * (K : ℝ) * Real.exp 1 ≤ (4 * (d : ℝ)) ^ (4 * Δ) := by
    have h1 : 2 * (K : ℝ) * Real.exp 1 ≤ 6 * (K : ℝ) := by
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith
    have h2 : ((6 * K : Nat) : ℝ) ≤ (((4 * d) ^ (4 * Δ) : Nat) : ℝ) := by exact_mod_cast h6K_nat
    push_cast at h2
    linarith
  have hpow_step1 : (Real.exp 1 * (d : ℝ) / (Δ : ℝ)) ^ Δ ≤
      1 / ((4 : ℝ) ^ Δ * (4 * (d : ℝ)) ^ (4 * Δ)) := by
    calc (Real.exp 1 * (d : ℝ) / (Δ : ℝ)) ^ Δ
        ≤ (1 / (4 * (4 * (d : ℝ)) ^ 4)) ^ Δ := pow_le_pow_left₀ (by positivity) hstep1 Δ
      _ = 1 / ((4 : ℝ) ^ Δ * (4 * (d : ℝ)) ^ (4 * Δ)) := by
          rw [div_pow, one_pow, mul_pow, ← pow_mul]
  have h4Δ_ge2 : (2 : ℝ) ≤ (4 : ℝ) ^ Δ := by
    have h1 : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ Δ := pow_le_pow_right₀ (by norm_num) hΔ_pos
    linarith
  have hden_pos : (0 : ℝ) < (4 : ℝ) ^ Δ * (4 * (d : ℝ)) ^ (4 * Δ) := by positivity
  calc 2 * (K : ℝ) * Real.exp 1 * (Real.exp 1 * (d : ℝ) / (Δ : ℝ)) ^ Δ
      ≤ (4 * (d : ℝ)) ^ (4 * Δ) * (1 / ((4 : ℝ) ^ Δ * (4 * (d : ℝ)) ^ (4 * Δ))) :=
        mul_le_mul h6K_r hpow_step1 (by positivity) (by positivity)
    _ = 1 / (4 : ℝ) ^ Δ := by field_simp
    _ ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4Δ_ge2

/-- **Event 4 (Lemma 6.3 — `erProb_no_small_TDelta_le`):** For `d ≥ 7`, `1 ≤ c`,
`6 * c ≤ erDelta d`, and `n ≥ d`, with `Δ = erDelta d`, `K = erLinearDivisor d c`, and
`t = n / (2 * K) + 1`, the probability that `G ~ G(n, d / n)` fails to possess a vertex subset
`T_Δ` of size `< t` whose removal leaves maximum degree `≤ Δ` is at most `(1 / 2) ^ t`. -/
theorem erProb_no_small_TDelta_le {n d c : Nat} (hd : 7 ≤ d) (hc1 : 1 ≤ c)
    (hcΔ : 6 * c ≤ erDelta d) (hn : d ≤ n) :
    let Δ := erDelta d
    let K := erLinearDivisor d c
    let t := n / (2 * K) + 1
    erProb n ((d : ℝ) / (n : ℝ))
        (fun g => ¬ ∃ T_Δ : Finset (Fin n), T_Δ.card < t ∧
          ∀ v : Fin n, v ∉ T_Δ → inducedDeg (configToGraph g) (Finset.univ \ T_Δ) v ≤ Δ) ≤
      (1 / 2 : ℝ) ^ t := by
  intro Δ K t
  have hparams := erParams_pos (by omega : 1 ≤ d) c
  have hΔ : 1 ≤ Δ := hparams.1
  have hK : 1 ≤ K := hparams.2.2.2.2
  have ht_pos : 1 ≤ t := Nat.le_add_left 1 _
  have htΔ_pos : 1 ≤ t * Δ := Nat.mul_pos ht_pos hΔ
  have hn_pos : 0 < n := by omega
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have htr_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hΔr_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  have hp0 : 0 ≤ (d : ℝ) / (n : ℝ) := by positivity
  have hp1 : (d : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnr_pos).mpr (by exact_mod_cast hn)
  have hmono : erProb n ((d : ℝ) / (n : ℝ))
        (fun g => ¬ ∃ T_Δ : Finset (Fin n), T_Δ.card < t ∧
          ∀ v : Fin n, v ∉ T_Δ → inducedDeg (configToGraph g) (Finset.univ \ T_Δ) v ≤ Δ) ≤
      erProb n ((d : ℝ) / (n : ℝ))
        (fun g => ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
          t * Δ ≤ ((touchingPairs S).filter fun e => g e = true).card) := by
    apply erProb_mono hp0 hp1
    intro g hno
    obtain ⟨S, hScard, hSedges⟩ := exists_touching_edges_of_no_small_TDelta g hno
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, hSedges⟩
  refine le_trans hmono ?_
  refine le_trans (erProb_exists_le_sum hp0 hp1
    ((Finset.univ : Finset (Fin n)).powersetCard t) _) ?_
  have hS_bound : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
      erProb n ((d : ℝ) / (n : ℝ))
        (fun g => t * Δ ≤ ((touchingPairs S).filter fun e => g e = true).card) ≤
        (Real.exp 1 * (d : ℝ) / (Δ : ℝ)) ^ (t * Δ) := by
    intro S hS
    have hScard : S.card = t := (Finset.mem_powersetCard.mp hS).2
    refine le_trans (erProb_edge_count_ge_le hp0 hp1 (touchingPairs S) (t * Δ)) ?_
    have hchoose := nat_choose_le_exp_pow (M := (touchingPairs S).card) (K := t * Δ) htΔ_pos
    have htch_le : ((touchingPairs S).card : ℝ) ≤ (t : ℝ) * (n : ℝ) := by
      have h := touchingPairs_card_le S
      rw [hScard] at h
      exact_mod_cast h
    have hbase : Real.exp 1 * ((touchingPairs S).card : ℝ) / ((t * Δ : Nat) : ℝ) *
        ((d : ℝ) / (n : ℝ)) ≤ Real.exp 1 * (d : ℝ) / (Δ : ℝ) := by
      have h1 : Real.exp 1 * ((touchingPairs S).card : ℝ) / ((t * Δ : Nat) : ℝ) ≤
          Real.exp 1 * ((t : ℝ) * (n : ℝ)) / ((t * Δ : Nat) : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left htch_le (Real.exp_pos 1).le) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 hp0
      have heq : Real.exp 1 * ((t : ℝ) * (n : ℝ)) / ((t * Δ : Nat) : ℝ) *
          ((d : ℝ) / (n : ℝ)) = Real.exp 1 * (d : ℝ) / (Δ : ℝ) := by
        push_cast; field_simp
      linarith
    calc (((touchingPairs S).card).choose (t * Δ) : ℝ) * ((d : ℝ) / (n : ℝ)) ^ (t * Δ)
        ≤ (Real.exp 1 * ((touchingPairs S).card : ℝ) / ((t * Δ : Nat) : ℝ)) ^ (t * Δ) *
            ((d : ℝ) / (n : ℝ)) ^ (t * Δ) :=
          mul_le_mul_of_nonneg_right hchoose (by positivity)
      _ = (Real.exp 1 * ((touchingPairs S).card : ℝ) / ((t * Δ : Nat) : ℝ) *
            ((d : ℝ) / (n : ℝ))) ^ (t * Δ) := by rw [← mul_pow]
      _ ≤ (Real.exp 1 * (d : ℝ) / (Δ : ℝ)) ^ (t * Δ) :=
          pow_le_pow_left₀ (by positivity) hbase _
  -- Note `n / t ≤ 2 * K` because `n < (n / (2 * K) + 1) * (2 * K) = t * (2 * K)`.
  have hnt_le : (n : ℝ) / (t : ℝ) ≤ 2 * (K : ℝ) := by
    rw [div_le_iff₀ htr_pos]
    have hnat : n ≤ 2 * K * t := by
      have hlt : n < (n / (2 * K) + 1) * (2 * K) := by
        have h := Nat.lt_div_mul_add (a := n) (b := 2 * K) (by omega)
        linarith
      dsimp only [t]
      nlinarith
    exact_mod_cast hnat
  calc (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
        erProb n ((d : ℝ) / (n : ℝ))
          (fun g => t * Δ ≤ ((touchingPairs S).filter fun e => g e = true).card))
      ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
          (Real.exp 1 * (d : ℝ) / (Δ : ℝ)) ^ (t * Δ) := Finset.sum_le_sum hS_bound
    _ = ((n.choose t : Nat) : ℝ) * (Real.exp 1 * (d : ℝ) / (Δ : ℝ)) ^ (t * Δ) := by
        simp [Finset.card_powersetCard]
    _ ≤ (Real.exp 1 * (n : ℝ) / (t : ℝ)) ^ t *
          ((Real.exp 1 * (d : ℝ) / (Δ : ℝ)) ^ Δ) ^ t := by
        rw [← pow_mul, mul_comm Δ t]
        exact mul_le_mul_of_nonneg_right (nat_choose_le_exp_pow ht_pos) (by positivity)
    _ = (Real.exp 1 * ((n : ℝ) / (t : ℝ)) * (Real.exp 1 * (d : ℝ) / (Δ : ℝ)) ^ Δ) ^ t := by
        rw [← mul_pow]; congr 1; ring
    _ ≤ (2 * (K : ℝ) * Real.exp 1 * (Real.exp 1 * (d : ℝ) / (Δ : ℝ)) ^ Δ) ^ t := by
        apply pow_le_pow_left₀ (by positivity)
        have h1 : Real.exp 1 * ((n : ℝ) / (t : ℝ)) ≤ 2 * (K : ℝ) * Real.exp 1 := by
          have := mul_le_mul_of_nonneg_left hnt_le (Real.exp_pos 1).le
          linarith
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ (1 / 2 : ℝ) ^ t :=
        pow_le_pow_left₀ (by positivity) (er_lemma6_3_decay_base_le_half hd hc1 hcΔ) t

/-! ## Section 7: Corollary 6.4 — Linear `Ω(n)` All-Field PC / NS Degree & `2^{Ω(n)}` Size -/

/-- Explicit upper bound on the total failure probability of Events 1–4 for `G(n, d / n)`
(`c = 4 * d`). Converges to `0` as `n → ∞` for every fixed `d ≥ 7`. -/
noncomputable def erBadProbBound (d n : Nat) : ℝ :=
  let Δ := erDelta d
  let A := erSparsityBase d
  let K := erLinearDivisor d (4 * d)
  Real.exp (((32 : ℝ) - (n : ℝ) / 2) / 9) +
    (1 / (n : ℝ) + 2 * (1 / 2 : ℝ) ^ (Nat.sqrt n + 1)) +
    ((9 * (Δ : ℝ) ^ 2 * (A : ℝ)) / (n : ℝ) +
      (A : ℝ) ^ 2 / (Nat.sqrt n : ℝ) +
      6 * (Δ : ℝ) * (1 / 2 : ℝ) ^ (Nat.sqrt n / (3 * Δ) + 1)) +
    (1 / 2 : ℝ) ^ (n / (2 * K) + 1)

/-- Elementary `Nat` arithmetic connecting `(n / B) / M - (n / (2 * K) + 1)` to `n / K` when
`K = 2 * M * B` and `2 * K ≤ n`. -/
theorem er_degree_margin_ge {n B M : Nat} (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hn : 2 * (2 * M * B) ≤ n) :
    let K := 2 * M * B
    n / K ≤ (n / B) / M - (n / (2 * K) + 1) := by
  intro K
  have hK : 1 ≤ K := by dsimp only [K]; exact Nat.mul_pos (Nat.mul_pos (by omega) hM) hB
  have hdiv_eq : (n / B) / M = n / (M * B) := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [hdiv_eq]
  have htwo_q : 2 * (n / K) ≤ n / (M * B) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos hM hB)]
    have : 2 * (n / K) * (M * B) = K * (n / K) := by dsimp only [K]; ring
    rw [this]
    exact Nat.mul_div_le n K
  have ht_le : n / (2 * K) + 1 ≤ n / K := by
    set q := n / (2 * K)
    have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h2q : 2 * q ≤ n / K := by
      rw [Nat.le_div_iff_mul_le hK]
      have : 2 * q * K = (2 * K) * q := by ring
      rw [this]
      exact Nat.mul_div_le n (2 * K)
    omega
  omega

/-- Elementary `Nat` arithmetic connecting the IPS size exponent `(D - 2) ^ 2 / (4 * (n * 3))`
to `n / (48 * K ^ 2)` whenever `n / K ≤ D` and `6 * K ≤ n`. -/
theorem er_ips_size_exponent_ge {n K D : Nat} (hK : 1 ≤ K) (hn : 6 * K ≤ n) (hD : n / K ≤ D) :
    n / (48 * K ^ 2) ≤ (D - 2) ^ 2 / (4 * (n * 3)) := by
  have hn_pos : 0 < n := by omega
  have hden_pos : 0 < 4 * (n * 3) := by omega
  rw [Nat.le_div_iff_mul_le hden_pos]
  set q := n / K
  have hq6 : 6 ≤ q := (Nat.le_div_iff_mul_le hK).mpr (by omega)
  have hq_upper : n < (q + 1) * K := by
    dsimp only [q]
    have h := Nat.lt_div_mul_add (a := n) (b := K) hK
    linarith
  have hq1_le : q + 1 ≤ 2 * (D - 2) := by omega
  have hn_le : n ≤ 2 * K * (D - 2) := by
    calc n ≤ (q + 1) * K := hq_upper.le
      _ ≤ (2 * (D - 2)) * K := Nat.mul_le_mul_right K hq1_le
      _ = 2 * K * (D - 2) := by ring
  have hmul_le : (n / (48 * K ^ 2)) * (48 * K ^ 2) ≤ n := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le n (48 * K ^ 2)
  have h4K2_pos : 0 < 4 * K ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos hK)
  have hscaled : (n / (48 * K ^ 2)) * (4 * (n * 3)) * (4 * K ^ 2) ≤
      (D - 2) ^ 2 * (4 * K ^ 2) := by
    calc (n / (48 * K ^ 2)) * (4 * (n * 3)) * (4 * K ^ 2)
        = ((n / (48 * K ^ 2)) * (48 * K ^ 2)) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hmul_le
      _ ≤ (2 * K * (D - 2)) * (2 * K * (D - 2)) := Nat.mul_le_mul hn_le hn_le
      _ = (D - 2) ^ 2 * (4 * K ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_right hscaled h4K2_pos

/-- Predicate asserting that a graph `G : SimpleGraphSpec n` is non-3-colourable AND forces
simultaneous linear `> n / K` degree and `≥ 2 ^ (n / (48 * K ^ 2))` `PC_F` monomial-size lower
bounds across EVERY field `F` (including `ZMod 3`), Nullstellensatz, `FuncCNF`, and Bayer
root-of-unity encodings. -/
def IsAllFieldLinearHard3Color {n : Nat} (G : SimpleGraphSpec n) (K : Nat) : Prop :=
  ¬ IsKColorable G 3 ∧
  ∀ (F : Type) [Field F],
    (∀ π : PCProof F (kColorBoolPoly F G 3),
      n / K < π.deg ∧ 2 ^ (n / (48 * K ^ 2)) ≤ π.size) ∧
    (∀ π : AlgNSRefutation F (kColorBoolPoly F G 3), n / K < π.deg) ∧
    (∀ π : PCProof F ((kColorFuncCNF G 3).map (clausePoly F)),
      n / K < max 3 (π.deg + 1)) ∧
    (∀ π : AlgNSRefutation F ((kColorFuncCNF G 3).map (clausePoly F)),
      n / K < π.deg + 3) ∧
    (∀ {ω : F}, IsPrimKthRoot ω 3 →
      (∀ π : PurePCProof F (kColorRootPoly F G 3 ω), n / K < max 3 (π.deg + 1)) ∧
      (∀ π : PureNSRefutation F (kColorRootPoly F G 3 ω), n / K < π.deg + 3))

/-- **Corollary 6.4 (Quantitative Finite-`n` Average-Case Bound):**
For every `d ≥ 7` and every `n ≥ 6 * erLinearDivisor d (4 * d)`, with `K = erLinearDivisor d (4 * d)`,
a random graph `G ~ G(n, d / n)` satisfies `IsAllFieldLinearHard3Color G K` (non-3-colourable,
degree `> n / K` over every field including `ZMod 3`, and `PC_F` monomial size
`≥ 2 ^ (n / (48 * K ^ 2))`) with probability at least `1 - erBadProbBound d n`. -/
theorem cdrnpr_cor6_4_random_3col_pc_ns_quantitative {n d : Nat} (hd : 7 ≤ d)
    (hn : 6 * erLinearDivisor d (4 * d) ≤ n) :
    let K := erLinearDivisor d (4 * d)
    1 - erBadProbBound d n ≤
      erProb n ((d : ℝ) / (n : ℝ)) (fun g => IsAllFieldLinearHard3Color (configToGraph g) K) := by
  intro K
  set Δ := erDelta d
  set B := erSparsityConst d
  set M := erDegMultiplier d (4 * d)
  set t := n / (2 * K) + 1
  have hparams := erParams_pos (by omega : 1 ≤ d) (4 * d)
  have hΔ : 1 ≤ Δ := hparams.1
  have hB : 1 ≤ B := hparams.2.2.1
  have hM : 1 ≤ M := hparams.2.2.2.1
  have hK : 1 ≤ K := hparams.2.2.2.2
  have hc_lt_Δ : 6 * (4 * d) ≤ Δ := by
    dsimp only [Δ, erDelta]
    have hd1 : 1 ≤ d := by omega
    have h1 : 24 * d ≤ 3125 * d := by omega
    have h2 : d ≤ d ^ 5 := le_self_pow₀ hd1 (by decide : 5 ≠ 0)
    have h3 : (5 * d) ^ 5 = 3125 * d ^ 5 := by ring
    nlinarith
  have hd_le_n : d ≤ n := by
    have hK_ge_d : d ≤ K := by
      have hB_ge : 4 * d ≤ B := by
        dsimp only [B, erSparsityConst, erSparsityBase]
        have h1 : 4 * d ≤ (4 * d) ^ (3 * erDelta d + 1) :=
          le_self_pow₀ (by omega) (by omega)
        omega
      dsimp only [K, erLinearDivisor]
      nlinarith
    omega
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ (d : ℝ) / (n : ℝ) := by positivity
  have hp1 : (d : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnr_pos).mpr (by exact_mod_cast hd_le_n)
  -- Define the four failure events.
  let E₁ : EdgeConfig n → Prop := fun g => IsKColorable (configToGraph g) 3
  let E₂ : EdgeConfig n → Prop := fun g => ¬ IsKColorable (configToGraph g) (4 * d)
  let E₃ : EdgeConfig n → Prop := fun g => ¬ IsEdgeSparse (configToGraph g) (n / B) 1 (3 * Δ)
  let E₄ : EdgeConfig n → Prop := fun g =>
    ¬ ∃ T_Δ : Finset (Fin n), T_Δ.card < t ∧
      ∀ v : Fin n, v ∉ T_Δ → inducedDeg (configToGraph g) (Finset.univ \ T_Δ) v ≤ Δ
  -- Good graphs (avoiding `E₁ ∨ E₂ ∨ E₃ ∨ E₄`) satisfy `IsAllFieldLinearHard3Color`.
  have hgood : ∀ g : EdgeConfig n, ¬ (E₁ g ∨ E₂ g ∨ E₃ g ∨ E₄ g) →
      IsAllFieldLinearHard3Color (configToGraph g) K := by
    intro g hok
    have h1 : ¬ IsKColorable (configToGraph g) 3 := fun h => hok (Or.inl h)
    have h2 : IsKColorable (configToGraph g) (4 * d) := by
      by_contra hc; exact hok (Or.inr (Or.inl hc))
    have h3 : IsEdgeSparse (configToGraph g) (n / B) 1 (3 * Δ) := by
      by_contra hs; exact hok (Or.inr (Or.inr (Or.inl hs)))
    have h4 : ∃ T_Δ : Finset (Fin n), T_Δ.card < t ∧
        ∀ v : Fin n, v ∉ T_Δ → inducedDeg (configToGraph g) (Finset.univ \ T_Δ) v ≤ Δ := by
      by_contra ht; exact hok (Or.inr (Or.inr (Or.inr ht)))
    rcases h4 with ⟨T_Δ, hT_lt, hmaxDeg⟩
    rcases h2 with ⟨χ, hχ⟩
    have hcol : ∃ χ_c : Fin n → Fin (4 * d),
        IsProperOn (configToGraph g) (Finset.univ \ T_Δ) χ_c :=
      ⟨χ, fun u _ v _ hadj => hχ u v hadj⟩
    have hD_ge : n / K ≤ (n / B) / (50 * Δ ^ (4 * d - 1)) - T_Δ.card := by
      have hmargin := er_degree_margin_ge (n := n) hB hM (by
        dsimp only [M, B, erLinearDivisor] at hn ⊢; omega)
      have hT_le : T_Δ.card ≤ t := Nat.le_of_lt hT_lt
      dsimp only [M, B, Δ, erDegMultiplier, K, erLinearDivisor, t] at hmargin hT_le ⊢
      omega
    have hsz_ge : n / (48 * K ^ 2) ≤
        (((n / B) / (50 * Δ ^ (4 * d - 1)) - T_Δ.card) - 2) ^ 2 / (4 * (n * 3)) :=
      er_ips_size_exponent_ge hK hn hD_ge
    refine ⟨h1, fun F _ => ?_⟩
    have hmain := cdrnpr_thm6_1_all_encodings_and_size_lb F (configToGraph g) T_Δ
      (k := 3) (c := 4 * d) (Δ := Δ) (ℓ := n / B)
      le_rfl (by omega) (by omega) h3 hcol hmaxDeg
    refine ⟨fun π => ⟨lt_of_le_of_lt hD_ge (hmain.1 π).1,
        le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hsz_ge) (hmain.1 π).2⟩,
      fun π => lt_of_le_of_lt hD_ge (hmain.2.1 π),
      fun π => lt_of_le_of_lt hD_ge (by simpa using hmain.2.2.1 π),
      fun π => lt_of_le_of_lt hD_ge (by simpa using hmain.2.2.2.1 π),
      fun hω => ⟨fun π => lt_of_le_of_lt hD_ge (by simpa using (hmain.2.2.2.2 hω).1 π),
        fun π => lt_of_le_of_lt hD_ge (by simpa using (hmain.2.2.2.2 hω).2 π)⟩⟩
  have hnot_bad : erProb n ((d : ℝ) / (n : ℝ)) (fun g => ¬ (E₁ g ∨ E₂ g ∨ E₃ g ∨ E₄ g)) ≤
      erProb n ((d : ℝ) / (n : ℝ)) (fun g => IsAllFieldLinearHard3Color (configToGraph g) K) :=
    erProb_mono hp0 hp1 hgood
  rw [erProb_not] at hnot_bad
  have hub12 := erProb_or_le hp0 hp1 E₁ (fun g => E₂ g ∨ E₃ g ∨ E₄ g)
  have hub23 := erProb_or_le hp0 hp1 E₂ (fun g => E₃ g ∨ E₄ g)
  have hub34 := erProb_or_le hp0 hp1 E₃ E₄
  have hb1 := erProb_threeColorable_le_exp hd hd_le_n
  have hb2 := erProb_not_fourD_colorable_le hd hd_le_n
  have hb3 := erProb_not_edgeSparse_le hd hd_le_n
  have hb4 := erProb_no_small_TDelta_le (c := 4 * d) hd (by omega) hc_lt_Δ hd_le_n
  have hbad_le : erProb n ((d : ℝ) / (n : ℝ)) (fun g => E₁ g ∨ E₂ g ∨ E₃ g ∨ E₄ g) ≤
      erBadProbBound d n := by
    unfold erBadProbBound
    linarith
  linarith

/-- Elementary convergence helper: for any `C ≥ 0` and `ε > 0`, `C / (m : ℝ) < ε` for all
sufficiently large `m : Nat`. -/
private theorem div_nat_lt_of_ge {C ε : ℝ} (hε : 0 < ε) :
    ∃ N : Nat, ∀ m : Nat, N ≤ m → C / (m : ℝ) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  refine ⟨max N 1, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNm : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans (le_max_left N 1) hm)
  rw [div_lt_iff₀ hm_pos]
  have h1 : C < ε * (N : ℝ) := by
    have := (div_lt_iff₀ hε).mp hN
    linarith
  have h2 : ε * (N : ℝ) ≤ ε * (m : ℝ) := mul_le_mul_of_nonneg_left hNm hε.le
  linarith

/-- Elementary convergence helper: `(1 / 2 : ℝ) ^ m < ε` for all sufficiently large `m : Nat`. -/
private theorem half_pow_lt_of_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Nat, ∀ m : Nat, N ≤ m → (1 / 2 : ℝ) ^ m < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨max N 1, fun m hm => ?_⟩
  have hm_gt : (1 : ℝ) / ε < (m : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast (le_trans (le_max_left N 1) hm))
  have h2pow : (m : ℝ) < (2 : ℝ) ^ m := by
    have hnat : m < 2 ^ m := Nat.lt_two_pow_self
    exact_mod_cast hnat
  have h1 : 1 / ε < (2 : ℝ) ^ m := lt_trans hm_gt h2pow
  rw [one_div, inv_pow]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [inv_lt_comm₀ h2pos hε]
  rwa [one_div] at h1

/-- `erBadProbBound d n → 0` as `n → ∞`: for every `d ≥ 7` and `ε > 0`, there exists `N₀` such
that `erBadProbBound d n < ε` for all `n ≥ N₀`. -/
theorem erBadProbBound_eventually_lt {d : Nat} (hd : 7 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → erBadProbBound d n < ε := by
  set Δ := erDelta d
  set A := erSparsityBase d
  set K := erLinearDivisor d (4 * d)
  have hparams := erParams_pos (by omega : 1 ≤ d) (4 * d)
  have hΔ : 1 ≤ Δ := hparams.1
  have hK : 1 ≤ K := hparams.2.2.2.2
  have hε7 : 0 < ε / 7 := by linarith
  -- Term 1: `exp ((32 - n/2) / 9) < ε / 7`.
  obtain ⟨M₁, hM₁⟩ := half_pow_lt_of_ge hε7
  -- Note `exp(-x) ≤ (1/2)^m` whenever `m ≤ x` since `2 < e`.
  have h1_ev : ∃ N₁ : Nat, ∀ n : Nat, N₁ ≤ n →
      Real.exp (((32 : ℝ) - (n : ℝ) / 2) / 9) < ε / 7 := by
    refine ⟨18 * M₁ + 64, fun n hn => ?_⟩
    have hx : (M₁ : ℝ) ≤ ((n : ℝ) / 2 - 32) / 9 := by
      have hnr : (18 * (M₁ : ℝ) + 64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (Real.exp 1) ^ M₁ ≥ (2 : ℝ) ^ M₁ := pow_le_pow_left₀ (by norm_num) h2e M₁
    have hexp_le : Real.exp (((32 : ℝ) - (n : ℝ) / 2) / 9) ≤ (1 / 2 : ℝ) ^ M₁ := by
      calc Real.exp (((32 : ℝ) - (n : ℝ) / 2) / 9)
          ≤ Real.exp (-(M₁ : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (M₁ : ℝ))⁻¹ := Real.exp_neg _
        _ = ((Real.exp 1) ^ M₁)⁻¹ := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ ((2 : ℝ) ^ M₁)⁻¹ := inv_anti₀ (by positivity) hpow
        _ = (1 / 2 : ℝ) ^ M₁ := by rw [one_div, inv_pow]
    exact lt_of_le_of_lt hexp_le (hM₁ M₁ le_rfl)
  -- Term 2a: `1 / n < ε / 7`.
  obtain ⟨N₂a, hN₂a⟩ := div_nat_lt_of_ge (C := 1) hε7
  -- Term 2b: `2 * (1 / 2) ^ (√n + 1) < ε / 7`.
  obtain ⟨M₂b, hM₂b⟩ := half_pow_lt_of_ge (ε := ε / 14) (by linarith)
  -- Term 3a: `(9 * Δ^2 * A) / n < ε / 7`.
  obtain ⟨N₃a, hN₃a⟩ := div_nat_lt_of_ge (C := 9 * (Δ : ℝ) ^ 2 * (A : ℝ)) hε7
  -- Term 3b: `A^2 / √n < ε / 7`.
  obtain ⟨M₃b, hM₃b⟩ := div_nat_lt_of_ge (C := (A : ℝ) ^ 2) hε7
  -- Term 3c: `6 * Δ * (1 / 2) ^ (√n / (3 * Δ) + 1) < ε / 7`.
  obtain ⟨M₃c, hM₃c⟩ := half_pow_lt_of_ge (ε := ε / (42 * (Δ : ℝ))) (by positivity)
  -- Term 4: `(1 / 2) ^ (n / (2 * K) + 1) < ε / 7`.
  obtain ⟨M₄, hM₄⟩ := half_pow_lt_of_ge hε7
  rcases h1_ev with ⟨N₁, hN₁⟩
  let N₀ := max (max (max N₁ N₂a) (max (M₂b * M₂b) N₃a))
    (max (max (M₃b * M₃b) ((3 * Δ * M₃c) * (3 * Δ * M₃c))) (2 * K * M₄))
  refine ⟨N₀, fun n hn => ?_⟩
  have h1 : Real.exp (((32 : ℝ) - (n : ℝ) / 2) / 9) < ε / 7 :=
    hN₁ n (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hn)
  have h2a : 1 / (n : ℝ) < ε / 7 :=
    hN₂a n (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hn)
  have h2b : 2 * (1 / 2 : ℝ) ^ (Nat.sqrt n + 1) < ε / 7 := by
    have hsq : M₂b ≤ Nat.sqrt n := Nat.le_sqrt.mpr
      (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hn)
    have hlt := hM₂b (Nat.sqrt n + 1) (by omega)
    linarith
  have h3a : (9 * (Δ : ℝ) ^ 2 * (A : ℝ)) / (n : ℝ) < ε / 7 :=
    hN₃a n (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hn)
  have h3b : (A : ℝ) ^ 2 / (Nat.sqrt n : ℝ) < ε / 7 := by
    have hsq : M₃b ≤ Nat.sqrt n := Nat.le_sqrt.mpr
      (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hn)
    exact hM₃b (Nat.sqrt n) hsq
  have h3c : 6 * (Δ : ℝ) * (1 / 2 : ℝ) ^ (Nat.sqrt n / (3 * Δ) + 1) < ε / 7 := by
    have hsq : 3 * Δ * M₃c ≤ Nat.sqrt n := Nat.le_sqrt.mpr
      (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hn)
    have hdiv : M₃c ≤ Nat.sqrt n / (3 * Δ) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hsq)
    have hlt := hM₃c (Nat.sqrt n / (3 * Δ) + 1) (by omega)
    have hΔr_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
    have hmul := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 6 * (Δ : ℝ) by positivity)
    have heq : 6 * (Δ : ℝ) * (ε / (42 * (Δ : ℝ))) = ε / 7 := by field_simp; ring
    linarith
  have h4 : (1 / 2 : ℝ) ^ (n / (2 * K) + 1) < ε / 7 := by
    have hdiv : M₄ ≤ n / (2 * K) := (Nat.le_div_iff_mul_le (by omega)).mpr
      (by rw [Nat.mul_comm]; exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    exact hM₄ (n / (2 * K) + 1) (by omega)
  unfold erBadProbBound
  linarith

/-- **Corollary 6.4 (Asymptotically Almost Sure All-Field Linear `PC` / `NS` Degree &
`2^{Ω(n)}` Size Lower Bound for Random 3-Colouring):**
For every constant average degree `d ≥ 7`, with `K = erLinearDivisor d (4 * d)`, for every
`ε > 0` there exists `N₀` such that for all `n ≥ N₀`, a sparse Erdős–Rényi random graph
`G ~ G(n, d / n)` is non-3-colourable and requires degree `> n / K` in `PC_F` and `AlgNS_F`
(across `Col(G, 3)`, `FuncCNF`, and Bayer root-of-unity encodings) as well as `PC_F` monomial
size `≥ 2 ^ (n / (48 * K ^ 2))` over EVERY field `F` (including `ZMod 3`), with probability
at least `1 - ε`. -/
theorem cdrnpr_cor6_4_random_3col_pc_ns_aas {d : Nat} (hd : 7 ≤ d) :
    let K := erLinearDivisor d (4 * d)
    1 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      1 - ε ≤ erProb n ((d : ℝ) / (n : ℝ))
        (fun g => IsAllFieldLinearHard3Color (configToGraph g) K) := by
  intro K
  refine ⟨(erParams_pos (by omega : 1 ≤ d) (4 * d)).2.2.2.2, fun ε hε => ?_⟩
  obtain ⟨N₁, hN₁⟩ := erBadProbBound_eventually_lt hd hε
  refine ⟨max N₁ (6 * K), fun n hn => ?_⟩
  have hq := cdrnpr_cor6_4_random_3col_pc_ns_quantitative hd (le_trans (le_max_right _ _) hn)
  have hb := hN₁ n (le_trans (le_max_left _ _) hn)
  linarith

/-- **Deterministic Existence Witness (`cdrnpr_cor6_4_random_3col_existence_witness`):**
Since `erProb n (d / n) (IsAllFieldLinearHard3Color · K) > 0` for all sufficiently large `n`,
there exists a non-3-colourable graph `G : SimpleGraphSpec n` forcing linear `Ω(n)` degree and
`2^{Ω(n)}` `PC_F` size over EVERY field `F` (including `ZMod 3`). -/
theorem cdrnpr_cor6_4_random_3col_existence_witness {d : Nat} (hd : 7 ≤ d) :
    let K := erLinearDivisor d (4 * d)
    1 ≤ K ∧ ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      ∃ G : SimpleGraphSpec n, IsAllFieldLinearHard3Color G K := by
  intro K
  obtain ⟨hK, haas⟩ := cdrnpr_cor6_4_random_3col_pc_ns_aas hd
  obtain ⟨N₀, hN₀⟩ := haas (1 / 2) (by norm_num)
  refine ⟨hK, N₀, fun n hn => ?_⟩
  have hpos : (0 : ℝ) < erProb n ((d : ℝ) / (n : ℝ))
      (fun g => IsAllFieldLinearHard3Color (configToGraph g) K) := by
    have hge := hN₀ n hn
    linarith
  by_contra hno
  push Not at hno
  have hzero : erProb n ((d : ℝ) / (n : ℝ))
      (fun g => IsAllFieldLinearHard3Color (configToGraph g) K) = 0 := by
    classical
    unfold erProb
    apply Finset.sum_eq_zero
    intro g _
    simp [hno (configToGraph g)]
  linarith

/-- **Parameterized `c`-Colourable `G(n, d / n)` Corollary (`cdrnpr_cor6_4_parameterized_c`):**
For any `d ≥ 7` and any target colour count `c` satisfying `3 < c` and `6 * c ≤ erDelta d`, with
`K_c = erLinearDivisor d c`, the failure probability that `G ~ G(n, d / n)` is `c`-colourable
yet fails `IsAllFieldLinearHard3Color G K_c` is bounded by `E₁ + E₃ + E₄ → 0` (independent of
the `(4 * d)`-degeneracy bound, recovering sharper constants whenever a stronger chromatic-number
upper bound `χ(G) ≤ c` holds a.a.s.). -/
theorem cdrnpr_cor6_4_parameterized_c {d c : Nat} (hd : 7 ≤ d) (hc3 : 3 < c)
    (hcΔ : 6 * c ≤ erDelta d) :
    let K := erLinearDivisor d c
    1 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      erProb n ((d : ℝ) / (n : ℝ))
        (fun g => IsKColorable (configToGraph g) c ∧
          ¬ IsAllFieldLinearHard3Color (configToGraph g) K) ≤ ε := by
  intro K
  set Δ := erDelta d
  set A := erSparsityBase d
  set B := erSparsityConst d
  set M := erDegMultiplier d c
  have hparams := erParams_pos (by omega : 1 ≤ d) c
  have hΔ : 1 ≤ Δ := hparams.1
  have hB : 1 ≤ B := hparams.2.2.1
  have hM : 1 ≤ M := hparams.2.2.2.1
  have hK : 1 ≤ K := hparams.2.2.2.2
  refine ⟨hK, fun ε hε => ?_⟩
  have hε5 : 0 < ε / 5 := by linarith
  obtain ⟨M₁, hM₁⟩ := half_pow_lt_of_ge hε5
  obtain ⟨N₃a, hN₃a⟩ := div_nat_lt_of_ge (C := 9 * (Δ : ℝ) ^ 2 * (A : ℝ)) hε5
  obtain ⟨M₃b, hM₃b⟩ := div_nat_lt_of_ge (C := (A : ℝ) ^ 2) hε5
  obtain ⟨M₃c, hM₃c⟩ := half_pow_lt_of_ge (ε := ε / (30 * (Δ : ℝ))) (by positivity)
  obtain ⟨M₄, hM₄⟩ := half_pow_lt_of_ge hε5
  let N₀ := max (max (max (6 * K) (18 * M₁ + 64)) (max N₃a (M₃b * M₃b)))
    (max ((3 * Δ * M₃c) * (3 * Δ * M₃c)) (2 * K * M₄))
  refine ⟨N₀, fun n hn => ?_⟩
  have hn6K : 6 * K ≤ n :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hn
  have hd_le_n : d ≤ n := by
    have hB_ge : 4 * d ≤ B := by
      dsimp only [B, erSparsityConst, erSparsityBase]
      have : 4 * d ≤ (4 * d) ^ (3 * erDelta d + 1) := le_self_pow₀ (by omega) (by omega)
      omega
    dsimp only [K, erLinearDivisor] at hn6K
    nlinarith
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ (d : ℝ) / (n : ℝ) := by positivity
  have hp1 : (d : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnr_pos).mpr (by exact_mod_cast hd_le_n)
  set t := n / (2 * K) + 1
  let E₁ : EdgeConfig n → Prop := fun g => IsKColorable (configToGraph g) 3
  let E₃ : EdgeConfig n → Prop := fun g => ¬ IsEdgeSparse (configToGraph g) (n / B) 1 (3 * Δ)
  let E₄ : EdgeConfig n → Prop := fun g =>
    ¬ ∃ T_Δ : Finset (Fin n), T_Δ.card < t ∧
      ∀ v : Fin n, v ∉ T_Δ → inducedDeg (configToGraph g) (Finset.univ \ T_Δ) v ≤ Δ
  have hmono : erProb n ((d : ℝ) / (n : ℝ))
        (fun g => IsKColorable (configToGraph g) c ∧
          ¬ IsAllFieldLinearHard3Color (configToGraph g) K) ≤
      erProb n ((d : ℝ) / (n : ℝ)) (fun g => E₁ g ∨ E₃ g ∨ E₄ g) := by
    apply erProb_mono hp0 hp1
    rintro g ⟨⟨χ, hχ⟩, hnot⟩
    by_contra hok
    apply hnot
    have h1 : ¬ IsKColorable (configToGraph g) 3 := fun h => hok (Or.inl h)
    have h3 : IsEdgeSparse (configToGraph g) (n / B) 1 (3 * Δ) := by
      by_contra hs; exact hok (Or.inr (Or.inl hs))
    have h4 : ∃ T_Δ : Finset (Fin n), T_Δ.card < t ∧
        ∀ v : Fin n, v ∉ T_Δ → inducedDeg (configToGraph g) (Finset.univ \ T_Δ) v ≤ Δ := by
      by_contra ht; exact hok (Or.inr (Or.inr ht))
    rcases h4 with ⟨T_Δ, hT_lt, hmaxDeg⟩
    have hcol : ∃ χ_c : Fin n → Fin c,
        IsProperOn (configToGraph g) (Finset.univ \ T_Δ) χ_c :=
      ⟨χ, fun u _ v _ hadj => hχ u v hadj⟩
    have hD_ge : n / K ≤ (n / B) / (50 * Δ ^ (c - 1)) - T_Δ.card := by
      have hmargin := er_degree_margin_ge (n := n) hB hM (by
        dsimp only [K, M, B, erLinearDivisor] at hn6K ⊢; omega)
      have hT_le : T_Δ.card ≤ t := Nat.le_of_lt hT_lt
      dsimp only [M, B, Δ, erDegMultiplier, K, erLinearDivisor, t] at hmargin hT_le ⊢
      omega
    have hsz_ge : n / (48 * K ^ 2) ≤
        (((n / B) / (50 * Δ ^ (c - 1)) - T_Δ.card) - 2) ^ 2 / (4 * (n * 3)) :=
      er_ips_size_exponent_ge hK hn6K hD_ge
    refine ⟨h1, fun F _ => ?_⟩
    have hmain := cdrnpr_thm6_1_all_encodings_and_size_lb F (configToGraph g) T_Δ
      (k := 3) (c := c) (Δ := Δ) (ℓ := n / B)
      le_rfl hc3 (by omega) h3 hcol hmaxDeg
    refine ⟨fun π => ⟨lt_of_le_of_lt hD_ge (hmain.1 π).1,
        le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hsz_ge) (hmain.1 π).2⟩,
      fun π => lt_of_le_of_lt hD_ge (hmain.2.1 π),
      fun π => lt_of_le_of_lt hD_ge (by simpa using hmain.2.2.1 π),
      fun π => lt_of_le_of_lt hD_ge (by simpa using hmain.2.2.2.1 π),
      fun hω => ⟨fun π => lt_of_le_of_lt hD_ge (by simpa using (hmain.2.2.2.2 hω).1 π),
        fun π => lt_of_le_of_lt hD_ge (by simpa using (hmain.2.2.2.2 hω).2 π)⟩⟩
  have hub1 := erProb_or_le hp0 hp1 E₁ (fun g => E₃ g ∨ E₄ g)
  have hub2 := erProb_or_le hp0 hp1 E₃ E₄
  have hb1 := erProb_threeColorable_le_exp hd hd_le_n
  have hb3 := erProb_not_edgeSparse_le hd hd_le_n
  have hb4 := erProb_no_small_TDelta_le (c := c) hd (by omega) hcΔ hd_le_n
  have h1_lt : Real.exp (((32 : ℝ) - (n : ℝ) / 2) / 9) < ε / 5 := by
    have hn1 : 18 * M₁ + 64 ≤ n :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hn
    have hx : (M₁ : ℝ) ≤ ((n : ℝ) / 2 - 32) / 9 := by
      have hnr : (18 * (M₁ : ℝ) + 64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (Real.exp 1) ^ M₁ ≥ (2 : ℝ) ^ M₁ := pow_le_pow_left₀ (by norm_num) h2e M₁
    have hexp_le : Real.exp (((32 : ℝ) - (n : ℝ) / 2) / 9) ≤ (1 / 2 : ℝ) ^ M₁ := by
      calc Real.exp (((32 : ℝ) - (n : ℝ) / 2) / 9)
          ≤ Real.exp (-(M₁ : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (M₁ : ℝ))⁻¹ := Real.exp_neg _
        _ = ((Real.exp 1) ^ M₁)⁻¹ := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ ((2 : ℝ) ^ M₁)⁻¹ := inv_anti₀ (by positivity) hpow
        _ = (1 / 2 : ℝ) ^ M₁ := by rw [one_div, inv_pow]
    exact lt_of_le_of_lt hexp_le (hM₁ M₁ le_rfl)
  have h3a : (9 * (Δ : ℝ) ^ 2 * (A : ℝ)) / (n : ℝ) < ε / 5 :=
    hN₃a n (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hn)
  have h3b : (A : ℝ) ^ 2 / (Nat.sqrt n : ℝ) < ε / 5 := by
    have hsq : M₃b ≤ Nat.sqrt n := Nat.le_sqrt.mpr
      (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hn)
    exact hM₃b (Nat.sqrt n) hsq
  have h3c : 6 * (Δ : ℝ) * (1 / 2 : ℝ) ^ (Nat.sqrt n / (3 * Δ) + 1) < ε / 5 := by
    have hsq : 3 * Δ * M₃c ≤ Nat.sqrt n := Nat.le_sqrt.mpr
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have hdiv : M₃c ≤ Nat.sqrt n / (3 * Δ) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hsq)
    have hlt := hM₃c (Nat.sqrt n / (3 * Δ) + 1) (by omega)
    have hΔr_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
    have hmul := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 6 * (Δ : ℝ) by positivity)
    have heq : 6 * (Δ : ℝ) * (ε / (30 * (Δ : ℝ))) = ε / 5 := by field_simp; ring
    linarith
  have h4 : (1 / 2 : ℝ) ^ t < ε / 5 := by
    have hdiv : M₄ ≤ n / (2 * K) := (Nat.le_div_iff_mul_le (by omega)).mpr
      (by rw [Nat.mul_comm]; exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    exact hM₄ (n / (2 * K) + 1) (by omega)
  linarith

end PNP.CdRNPRRandomGraphColouringPCDegreeLB
