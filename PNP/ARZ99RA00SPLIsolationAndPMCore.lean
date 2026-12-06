/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BDHM92ModpLAndABO99CeqLRankCore

/-!
# `SPL`, Isolation, and Nonuniform `PM ∈ SPL/poly` and `NL/poly ⊆ SPL/poly`

`SPL` is the class of languages whose characteristic function is itself a `GapL` function (gap
values exactly `0` and `1`). Allender, Reinhardt, and Zhou (1999) showed that perfect matching is in
nonuniform `SPL/poly`, and Reinhardt and Allender (2000) showed `NL/poly = UL/poly ⊆ SPL/poly`, both
via isolating weight assignments supplied as advice. As in `PNP.BDHM92ModpLAndABO99CeqLRankCore`,
`GapL` is abstracted by its ring-closure laws (`GapLClass`).

## Main results

* `InSPL` with `spl_compl`, `spl_inter`, `spl_union`, `GapL` squaring (`spl_of_signed_gap`:
  `{-1, 0, 1}`-valued gaps square to `{0, 1}`), and `SPL ⊆ C_=L ∩ coC_=L ∩ Mod_p L`.
* `multiIsoIndicator_signedGenPoly`: a unique minimum of sign `±1` in any one of finitely many
  signed weight-generating polynomials forces `1 - ∏_i ∏_{k<D} (1 - [t^k] P_i²) = 1`, while all-zero
  polynomials give `0`. Non-isolating weightings in the list cannot spoil the value.
* `det_edmondsMat`: the weighted Edmonds determinant is `∑_{σ ∈ PM(G)} sgn(σ) t^{w(σ)}`.
* `isolation_lemma_count`: the Mulmuley–Vazirani–Vazirani Isolation Lemma in counting form, and
  `exists_isolating_advice`: a union bound producing `r` weightings with values `< 2|U|` that
  isolate every instance of a family with `< 2^r` members.
* `arz99_pm_in_spl_poly`: for every `n ≥ 1`, `n² + 1` weightings bounded by `2n²` make the matching
  indicator equal `[G has a perfect matching]` on every bipartite graph on `n + n` vertices, so
  perfect matching is `SPL` relative to every `GapL`-closed class containing the Edmonds
  coefficients.
* `ra00_reach_in_spl_poly`: likewise for `s`–`t` reachability in ordered DAGs, the `NL`-complete
  core of `NL/poly ⊆ SPL/poly`; `reach_iff_pathFamily_nonempty` identifies reachability with
  nonempty path families and `signedGenPoly_one_coeff` shows the coefficients are path counts.
* `witness_k33_isolation_decide`, `witness_k33_gap_values`: a choice-free `decide` check that the
  off-diagonal weighting isolates `K_{3,3}`, with `gap_yes² = 1` on `K_{3,3}` and `gap_no² = 0` on
  the empty graph.

## Scope

These results are strictly nonuniform: the advice depends on `n`. Uniform `PM ∈ SPL` and
`PM ∈ NC` remain open. The `{0, 1}` combination used here (a product over every advised weighting
and every low coefficient) is a streamlined variant rather than the original construction of
Allender, Reinhardt, and Zhou; it relies only on closure of `GapL` under polynomially many sums and
products. The membership of the Edmonds and path-count coefficients in `GapL` is a hypothesis taken
from the literature, and the equality `NL/poly = UL/poly` is not formalized.

## References

* E. Allender, K. Reinhardt, S. Zhou, *Isolation, matching, and counting: uniform and nonuniform
  upper bounds*, J. Comput. Syst. Sci. 59 (1999), `doi:10.1006/jcss.1999.1646`.
* K. Reinhardt, E. Allender, *Making nondeterminism unambiguous*, SIAM J. Comput. 29 (2000),
  `doi:10.1137/S0097539798339041`.
* K. Mulmuley, U. Vazirani, V. Vazirani, *Matching is as easy as matrix inversion*,
  Combinatorica 7 (1987), `doi:10.1007/BF02579206`.
* Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`MinIsolation/Generator.lean`, `Complexity/Classes/{SPP,WPP}.lean`).
-/

set_option autoImplicit false

namespace PNP.ARZ99RA00SPLIsolationAndPM

open Matrix Polynomial
open PNP.BDHM92ModpLAndABO99CeqLRank

/-! ## Section 1: `SPL` and its Boolean closure -/

section SPL

variable {I : Type*}

/-- `SPL` relative to a `GapL`-closed class `G`: the characteristic function of `L` is itself a
`G`-function (gap values exactly `1` on `L` and `0` off `L`). -/
def InSPL (G : GapLClass I) (L : I → Prop) : Prop :=
  ∃ f : I → ℤ, G.mem f ∧ ∀ x, (L x → f x = 1) ∧ (¬ L x → f x = 0)

/-- `SPL` is closed under complement (`1 - f`). -/
theorem spl_compl (G : GapLClass I) {L : I → Prop} (h : InSPL G L) :
    InSPL G (fun x => ¬ L x) := by
  obtain ⟨f, hf, hL⟩ := h
  refine ⟨fun x => 1 - f x, G.sub (G.const 1) hf, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · simp [(hL x).2 hx]
  · push Not at hx; simp [(hL x).1 hx]

/-- `SPL` is closed under intersection (`f · g`). -/
theorem spl_inter (G : GapLClass I) {L₁ L₂ : I → Prop} (h₁ : InSPL G L₁) (h₂ : InSPL G L₂) :
    InSPL G (fun x => L₁ x ∧ L₂ x) := by
  obtain ⟨f, hf, hfL⟩ := h₁
  obtain ⟨g, hg, hgL⟩ := h₂
  refine ⟨fun x => f x * g x, G.mul hf hg, fun x => ⟨fun ⟨h1, h2⟩ => ?_, fun hx => ?_⟩⟩
  · simp [(hfL x).1 h1, (hgL x).1 h2]
  · by_cases h1 : L₁ x
    · simp [(hgL x).2 (fun h2 => hx ⟨h1, h2⟩)]
    · simp [(hfL x).2 h1]

/-- `SPL` is closed under union (`f + g - f g`). -/
theorem spl_union (G : GapLClass I) {L₁ L₂ : I → Prop} (h₁ : InSPL G L₁) (h₂ : InSPL G L₂) :
    InSPL G (fun x => L₁ x ∨ L₂ x) := by
  obtain ⟨f, hf, hfL⟩ := h₁
  obtain ⟨g, hg, hgL⟩ := h₂
  refine ⟨fun x => f x + g x - f x * g x, G.sub (G.add hf hg) (G.mul hf hg),
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · by_cases h1 : L₁ x
    · by_cases h2 : L₂ x
      · simp [(hfL x).1 h1, (hgL x).1 h2]
      · simp [(hfL x).1 h1, (hgL x).2 h2]
    · have h2 : L₂ x := hx.resolve_left h1
      simp [(hfL x).2 h1, (hgL x).1 h2]
  · push Not at hx
    simp [(hfL x).2 hx.1, (hgL x).2 hx.2]

/-- **`GapL` squaring.** A `G`-function with values in `{-1, 0, 1}` yields an `SPL` predicate
`f ≠ 0` via `f²` (`gap_yes² = 1`, `gap_no² = 0`). -/
theorem spl_of_signed_gap (G : GapLClass I) {f : I → ℤ} (hf : G.mem f)
    (hval : ∀ x, f x = 0 ∨ f x = 1 ∨ f x = -1) : InSPL G (fun x => f x ≠ 0) := by
  refine ⟨fun x => f x ^ 2, G.pow hf 2, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rcases hval x with h | h | h
    · exact absurd h hx
    · simp [h]
    · simp [h]
  · push Not at hx; simp [hx]

/-- `SPL ⊆ C_=L` (test `1 - f = 0`). -/
theorem spl_subset_ceqL (G : GapLClass I) {L : I → Prop} (h : InSPL G L) : InCeqL G L := by
  obtain ⟨f, hf, hL⟩ := h
  refine ⟨fun x => 1 - f x, G.sub (G.const 1) hf, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · simp [(hL x).1 hx]
  · by_contra hn
    simp [(hL x).2 hn] at hx

/-- `SPL ⊆ coC_=L` (test `f ≠ 0`). -/
theorem spl_subset_coCeqL (G : GapLClass I) {L : I → Prop} (h : InSPL G L) : InCoCeqL G L := by
  obtain ⟨f, hf, hL⟩ := h
  refine ⟨f, hf, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · simp [(hL x).1 hx]
  · by_contra hn
    exact hx ((hL x).2 hn)

/-- `SPL ⊆ Mod_p L` for every prime `p` (test `f ≢ 0 mod p`). -/
theorem spl_subset_modpL (G : GapLClass I) (p : ℕ) [Fact p.Prime] {L : I → Prop}
    (h : InSPL G L) : InModpL G p L := by
  obtain ⟨f, hf, hL⟩ := h
  refine ⟨f, hf, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · simp [(hL x).1 hx]
  · by_contra hn
    exact hx (by simp [(hL x).2 hn])

end SPL

/-! ## Section 2: From a unique minimum to a `{0, 1}`-valued gap -/

section Isolation

variable {α : Type*}

/-- The signed weight-generating polynomial `∑_{a ∈ 𝓕} ε(a) · t^{w(a)}`. -/
noncomputable def signedGenPoly (𝓕 : Finset α) (w : α → ℕ) (ε : α → ℤ) : ℤ[X] :=
  ∑ a ∈ 𝓕, C (ε a) * X ^ w a

/-- `a` is the unique minimum-weight member of `𝓕`. -/
def UniqueMin (𝓕 : Finset α) (w : α → ℕ) (a : α) : Prop :=
  a ∈ 𝓕 ∧ ∀ b ∈ 𝓕, b ≠ a → w a < w b

/-- The `{0, 1}`-valued combination `1 - ∏_{i} ∏_{k < D} (1 - (P_i)_k²)` of the coefficients of
finitely many integer polynomials. -/
def multiIsoIndicator {r : ℕ} (P : Fin r → ℤ[X]) (D : ℕ) : ℤ :=
  1 - ∏ i, ∏ k ∈ Finset.range D, (1 - (P i).coeff k ^ 2)

/-- If every polynomial vanishes, the indicator is `0`. -/
theorem multiIsoIndicator_eq_zero {r : ℕ} (P : Fin r → ℤ[X]) (D : ℕ) (h : ∀ i, P i = 0) :
    multiIsoIndicator P D = 0 := by
  simp [multiIsoIndicator, h]

/-- If some coefficient below `D` squares to `1`, the indicator is `1`. -/
theorem multiIsoIndicator_eq_one {r : ℕ} (P : Fin r → ℤ[X]) (D : ℕ) (i : Fin r) (k : ℕ)
    (hk : k < D) (h : (P i).coeff k ^ 2 = 1) : multiIsoIndicator P D = 1 := by
  unfold multiIsoIndicator
  rw [Finset.prod_eq_zero (Finset.mem_univ i)
    (Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by rw [h]; ring)), sub_zero]

/-- The lowest coefficient at a unique minimum is the sign of that minimum. -/
theorem signedGenPoly_coeff_uniqueMin (𝓕 : Finset α) (w : α → ℕ) (ε : α → ℤ) (a : α)
    (h : UniqueMin 𝓕 w a) : (signedGenPoly 𝓕 w ε).coeff (w a) = ε a := by
  classical
  unfold signedGenPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    simp [Nat.ne_of_lt (h.2 b hb hba)]
  · intro ha
    exact absurd h.1 ha

/-- The empty family has the zero generating polynomial. -/
theorem signedGenPoly_empty (w : α → ℕ) (ε : α → ℤ) :
    signedGenPoly (∅ : Finset α) w ε = 0 := by
  simp [signedGenPoly]

/-- **Isolation yields an exact `{0, 1}` gap.** For finitely many signed families, if every family
is empty the indicator is `0`; if some family has a unique minimum of sign `±1` and weight `< D`,
the indicator is `1`, whatever the other (possibly non-isolated) families contribute. -/
theorem multiIsoIndicator_signedGenPoly {r : ℕ} (𝓕 : Fin r → Finset α) (w : Fin r → α → ℕ)
    (ε : α → ℤ) (D : ℕ) (i : Fin r) (a : α) (h : UniqueMin (𝓕 i) (w i) a)
    (hε : ε a = 1 ∨ ε a = -1) (hD : w i a < D) :
    multiIsoIndicator (fun j => signedGenPoly (𝓕 j) (w j) ε) D = 1 := by
  apply multiIsoIndicator_eq_one _ D i (w i a) hD
  rw [signedGenPoly_coeff_uniqueMin _ _ _ a h]
  rcases hε with h1 | h1 <;> simp [h1]

end Isolation

/-! ## Section 3: Perfect matchings and the Edmonds determinant -/

section Matching

/-- Bipartite graphs on `Fin n ⊔ Fin n`: `G i j` says left vertex `i` is adjacent to right
vertex `j`. -/
abbrev BipAdj (n : ℕ) := Fin n → Fin n → Bool

/-- `σ` is a perfect matching of `G`: every right vertex `j` is matched to left vertex `σ j`. -/
def IsPM {n : ℕ} (G : BipAdj n) (σ : Equiv.Perm (Fin n)) : Prop := ∀ j, G (σ j) j = true

/-- Perfect-matching membership is decidable. -/
instance {n : ℕ} (G : BipAdj n) (σ : Equiv.Perm (Fin n)) : Decidable (IsPM G σ) := by
  unfold IsPM; infer_instance

/-- The finite set of perfect matchings of `G`. -/
def pmSet {n : ℕ} (G : BipAdj n) : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (IsPM G)

/-- The weight `∑_j w(σ j, j)` of a matching under edge weights `w`. -/
def pmWeight {n : ℕ} (w : Fin n → Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : ℕ := ∑ j, w (σ j) j

/-- The weighted Edmonds matrix `E_{ij} = [G i j] · t^{w i j}` over `ℤ[t]`. -/
noncomputable def edmondsMat {n : ℕ} (G : BipAdj n) (w : Fin n → Fin n → ℕ) :
    Matrix (Fin n) (Fin n) ℤ[X] :=
  Matrix.of fun i j => if G i j then X ^ w i j else 0

/-- A diagonal product of the Edmonds matrix is `t^{w(σ)}` on matchings and `0` otherwise. -/
theorem edmondsMat_prod {n : ℕ} (G : BipAdj n) (w : Fin n → Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    ∏ j, edmondsMat G w (σ j) j = if IsPM G σ then X ^ pmWeight w σ else 0 := by
  split_ifs with h
  · rw [pmWeight, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun j _ => by simp [edmondsMat, h j]
  · unfold IsPM at h
    push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [edmondsMat, hj])

/-- **The Edmonds determinant is the signed matching generating polynomial**
`det E = ∑_{σ ∈ PM(G)} sgn(σ) · t^{w(σ)}`. -/
theorem det_edmondsMat {n : ℕ} (G : BipAdj n) (w : Fin n → Fin n → ℕ) :
    (edmondsMat G w).det =
      signedGenPoly (pmSet G) (pmWeight w) (fun σ => (Equiv.Perm.sign σ : ℤ)) := by
  rw [Matrix.det_apply, signedGenPoly, pmSet, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [edmondsMat_prod]
  split_ifs with h
  · rw [Units.smul_def, zsmul_eq_mul, ← Polynomial.C_eq_intCast]
    simp
  · simp

/-- Matching weights are bounded by `n · W` when every edge weight is at most `W`. -/
theorem pmWeight_le {n : ℕ} (w : Fin n → Fin n → ℕ) (W : ℕ) (hw : ∀ a b, w a b ≤ W)
    (σ : Equiv.Perm (Fin n)) : pmWeight w σ ≤ n * W := by
  unfold pmWeight
  calc ∑ j, w (σ j) j ≤ ∑ _j : Fin n, W := Finset.sum_le_sum fun j _ => hw _ _
    _ = n * W := by simp

/-- The `ARZ '99` matching indicator for an advice list `ws` of weightings:
`1 - ∏_i ∏_{k < D} (1 - [t^k] det E_{G, ws i}²)`. -/
noncomputable def arzPMIndicator {n r : ℕ} (ws : Fin r → Fin n → Fin n → ℕ) (D : ℕ)
    (G : BipAdj n) : ℤ :=
  multiIsoIndicator (fun i => (edmondsMat G (ws i)).det) D

/-- An advice list isolates every bipartite graph on `n + n` vertices that has a perfect
matching: for each such graph, some weighting in the list has a unique minimum-weight matching. -/
def IsolatingPMAdvice {n r : ℕ} (ws : Fin r → Fin n → Fin n → ℕ) : Prop :=
  ∀ G : BipAdj n, (∃ σ, IsPM G σ) → ∃ i σ, UniqueMin (pmSet G) (pmWeight (ws i)) σ

/-- **The `ARZ '99` indicator is exactly `[G has a perfect matching]`** under isolating advice
with weights at most `W`. -/
theorem arzPMIndicator_correct {n r : ℕ} (ws : Fin r → Fin n → Fin n → ℕ) (W : ℕ)
    (hW : ∀ i a b, ws i a b ≤ W) (hadv : IsolatingPMAdvice ws) (G : BipAdj n) :
    arzPMIndicator ws (n * W + 1) G = if ∃ σ, IsPM G σ then 1 else 0 := by
  split_ifs with h
  · obtain ⟨i, σ, hu⟩ := hadv G h
    unfold arzPMIndicator
    simp only [det_edmondsMat]
    refine multiIsoIndicator_signedGenPoly (fun _ => pmSet G) (fun j => pmWeight (ws j)) _ _ i σ
      hu ?_ ?_
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    · have := pmWeight_le (ws i) W (hW i) σ
      omega
  · apply multiIsoIndicator_eq_zero
    intro i
    have hE : pmSet G = ∅ := by
      ext σ
      simp only [pmSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact fun hσ => h ⟨σ, hσ⟩
    rw [det_edmondsMat, hE, signedGenPoly_empty]

/-- **`PM ∈ SPL` relative to isolating advice (`ARZ '99`).** If a `GapL`-closed class contains
the Edmonds-determinant coefficients for each advised weighting, then perfect-matching existence
is an `SPL` predicate of that class. -/
theorem arz99_pm_in_spl_of_advice {n r : ℕ} (G : GapLClass (BipAdj n))
    (ws : Fin r → Fin n → Fin n → ℕ) (W : ℕ) (hW : ∀ i a b, ws i a b ≤ W)
    (hadv : IsolatingPMAdvice ws)
    (hcoeff : ∀ i k, G.mem (fun H => ((edmondsMat H (ws i)).det).coeff k)) :
    InSPL G (fun H => ∃ σ, IsPM H σ) := by
  refine ⟨arzPMIndicator ws (n * W + 1), ?_, fun H => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact G.sub (G.const 1) (G.prod Finset.univ _ fun i _ =>
      G.prod (Finset.range (n * W + 1)) _ fun k _ => G.sub (G.const 1) (G.pow (hcoeff i k) 2))
  · rw [arzPMIndicator_correct ws W hW hadv]; simp [h]
  · rw [arzPMIndicator_correct ws W hW hadv]; simp [h]

end Matching

/-! ## Section 4: The Isolation Lemma and existence of polynomial-weight advice -/

section IsolationLemma

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The weight `∑_{x ∈ S} w x` of a set. -/
def setW (w : U → ℕ) (S : Finset U) : ℕ := ∑ x ∈ S, w x

/-- The set family `𝓕` has a unique minimum-weight member under `w`. -/
def HasUniqueMinSet (𝓕 : Finset (Finset U)) (w : U → ℕ) : Prop :=
  ∃ S, UniqueMin 𝓕 (setW w) S

/-- Element `e` is *ambiguous* for `w`: some minimum-weight member contains `e` and another
minimum-weight member avoids `e`. -/
def AmbiguousAt (𝓕 : Finset (Finset U)) (w : U → ℕ) (e : U) : Prop :=
  ∃ S ∈ 𝓕, ∃ T ∈ 𝓕, e ∈ S ∧ e ∉ T ∧ (∀ V ∈ 𝓕, setW w S ≤ setW w V) ∧
    (∀ V ∈ 𝓕, setW w T ≤ setW w V)

/-- Unique-minimum membership is decidable. -/
instance (𝓕 : Finset (Finset U)) (w : U → ℕ) : Decidable (HasUniqueMinSet 𝓕 w) := by
  unfold HasUniqueMinSet UniqueMin; infer_instance

/-- Ambiguity is decidable. -/
instance (𝓕 : Finset (Finset U)) (w : U → ℕ) (e : U) : Decidable (AmbiguousAt 𝓕 w e) := by
  unfold AmbiguousAt; infer_instance

omit [Fintype U] in
/-- A non-unique minimum always has an ambiguous element. -/
theorem exists_ambiguous_of_not_unique (𝓕 : Finset (Finset U)) (h𝓕 : 𝓕.Nonempty)
    (w : U → ℕ) (h : ¬ HasUniqueMinSet 𝓕 w) : ∃ e, AmbiguousAt 𝓕 w e := by
  obtain ⟨S, hS, hmin⟩ := 𝓕.exists_min_image (setW w) h𝓕
  have hT : ∃ T ∈ 𝓕, T ≠ S ∧ setW w T ≤ setW w S := by
    by_contra hc
    push Not at hc
    exact h ⟨S, hS, fun T hT hTS => hc T hT hTS⟩
  obtain ⟨T, hT, hTS, hle⟩ := hT
  have hTmin : ∀ V ∈ 𝓕, setW w T ≤ setW w V := fun V hV => hle.trans (hmin V hV)
  by_cases hsub : S ⊆ T
  · have hns : ¬ T ⊆ S := fun h' => hTS (Finset.Subset.antisymm h' hsub)
    obtain ⟨e, heT, heS⟩ := Finset.not_subset.mp hns
    exact ⟨e, T, hT, S, hS, heT, heS, hTmin, hmin⟩
  · obtain ⟨e, heS, heT⟩ := Finset.not_subset.mp hsub
    exact ⟨e, S, hS, T, hT, heS, heT, hmin, hTmin⟩

omit [Fintype U] in
/-- **Ambiguity pins down the weight of `e`.** If `w` and `w'` agree off `e` and `e` is
ambiguous for both, then `w' e ≤ w e` (and hence, by symmetry, `w e = w' e`). -/
theorem ambiguous_val_le (𝓕 : Finset (Finset U)) (w w' : U → ℕ) (e : U)
    (hagree : ∀ x, x ≠ e → w x = w' x) (hw : AmbiguousAt 𝓕 w e) (hw' : AmbiguousAt 𝓕 w' e) :
    w' e ≤ w e := by
  obtain ⟨_, _, T, hT, _, heT, _, hTmin⟩ := hw
  obtain ⟨S', hS', _, _, heS', _, hS'min, _⟩ := hw'
  have hT' : setW w' T = setW w T :=
    Finset.sum_congr rfl fun x hx => (hagree x (fun h => heT (h ▸ hx))).symm
  have hS'eq : setW w' S' + w e = setW w S' + w' e := by
    unfold setW
    rw [← Finset.sum_erase_add _ _ heS', ← Finset.sum_erase_add _ _ heS']
    have : ∑ x ∈ S'.erase e, w' x = ∑ x ∈ S'.erase e, w x :=
      Finset.sum_congr rfl fun x hx => (hagree x (Finset.ne_of_mem_erase hx)).symm
    omega
  have h1 := hS'min T hT
  have h2 := hTmin S' hS'
  omega

/-- For each `e`, at most `K^{|U| - 1}` weightings `U → Fin K` make `e` ambiguous. -/
theorem card_ambiguous_le (𝓕 : Finset (Finset U)) (K : ℕ) (e : U) :
    (Finset.univ.filter (fun w : U → Fin K => AmbiguousAt 𝓕 (fun x => (w x : ℕ)) e)).card ≤
      K ^ (Fintype.card U - 1) := by
  have hinj : Set.InjOn (fun (w : U → Fin K) (x : {x // x ≠ e}) => w x)
      ((Finset.univ.filter (fun w : U → Fin K => AmbiguousAt 𝓕 (fun x => (w x : ℕ)) e) :
        Finset (U → Fin K)) : Set (U → Fin K)) := by
    intro w hw w' hw' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hw hw'
    have hag : ∀ x, x ≠ e → (w x : ℕ) = (w' x : ℕ) := fun x hx => by
      have := congrFun heq ⟨x, hx⟩
      simp only at this
      rw [this]
    funext x
    by_cases hx : x = e
    · subst hx
      have h1 := ambiguous_val_le 𝓕 _ _ x hag hw hw'
      have h2 := ambiguous_val_le 𝓕 _ _ x (fun y hy => (hag y hy).symm) hw' hw
      exact Fin.ext (le_antisymm h2 h1)
    · exact Fin.ext (hag x hx)
  have hcard : Fintype.card {x // x ≠ e} = Fintype.card U - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  calc _ ≤ (Finset.univ : Finset ({x // x ≠ e} → Fin K)).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = K ^ (Fintype.card U - 1) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard]

/-- **The Isolation Lemma (Mulmuley–Vazirani–Vazirani '87), counting form.** For every nonempty
family `𝓕` of subsets of `U`, at most `|U| · K^{|U| - 1}` of the `K^{|U|}` weightings
`U → {0, …, K - 1}` fail to have a unique minimum-weight member. -/
theorem isolation_lemma_count (𝓕 : Finset (Finset U)) (h𝓕 : 𝓕.Nonempty) (K : ℕ) :
    (Finset.univ.filter
        (fun w : U → Fin K => ¬ HasUniqueMinSet 𝓕 (fun x => (w x : ℕ)))).card ≤
      Fintype.card U * K ^ (Fintype.card U - 1) := by
  calc _ ≤ (Finset.univ.biUnion fun e => Finset.univ.filter
          (fun w : U → Fin K => AmbiguousAt 𝓕 (fun x => (w x : ℕ)) e)).card := by
        apply Finset.card_le_card
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨e, he⟩ := exists_ambiguous_of_not_unique 𝓕 h𝓕 _ hw
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨e, he⟩
    _ ≤ ∑ e, (Finset.univ.filter
          (fun w : U → Fin K => AmbiguousAt 𝓕 (fun x => (w x : ℕ)) e)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _e : U, K ^ (Fintype.card U - 1) :=
        Finset.sum_le_sum fun e _ => card_ambiguous_le 𝓕 K e
    _ = Fintype.card U * K ^ (Fintype.card U - 1) := by simp

/-- **Existence of polynomial-weight isolating advice (`ARZ '99` / `RA '00` union bound).** For a
finite instance space `J` with `|J| < 2^r`, there is a list of `r` weightings with values below
`2|U|` such that every instance with a nonempty family is isolated by some weighting. -/
theorem exists_isolating_advice {J : Type*} [Fintype J] (𝓕 : J → Finset (Finset U)) (r : ℕ)
    (hU : 0 < Fintype.card U) (hr : Fintype.card J < 2 ^ r) :
    ∃ ws : Fin r → U → Fin (2 * Fintype.card U), ∀ j, (𝓕 j).Nonempty →
      ∃ i, HasUniqueMinSet (𝓕 j) (fun x => (ws i x : ℕ)) := by
  classical
  set u := Fintype.card U with hu
  set K := 2 * u with hK
  let B : J → Finset (U → Fin K) := fun j =>
    Finset.univ.filter (fun w => ¬ HasUniqueMinSet (𝓕 j) (fun x => (w x : ℕ)))
  have hBj : ∀ j, (𝓕 j).Nonempty → (B j).card * 2 ≤ K ^ u := fun j hj => by
    have hiso := isolation_lemma_count (𝓕 j) hj K
    have hKu : K ^ u = K * K ^ (u - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    calc (B j).card * 2 ≤ u * K ^ (u - 1) * 2 := Nat.mul_le_mul_right 2 hiso
      _ = K ^ u := by rw [hKu, hK]; ring
  let Bad : Finset (Fin r → U → Fin K) :=
    Finset.univ.filter (fun ws => ∃ j, (𝓕 j).Nonempty ∧ ∀ i, ws i ∈ B j)
  have hsub : Bad ⊆ Finset.univ.biUnion (fun j =>
      if (𝓕 j).Nonempty then Fintype.piFinset (fun _ : Fin r => B j) else ∅) := by
    intro ws hws
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hws
    obtain ⟨j, hj, hall⟩ := hws
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨j, by simp [hj, Fintype.mem_piFinset, hall]⟩
  have hbound : Bad.card * 2 ^ r ≤ Fintype.card J * (K ^ u) ^ r := by
    calc Bad.card * 2 ^ r
        ≤ (∑ j, (if (𝓕 j).Nonempty then Fintype.piFinset (fun _ : Fin r => B j)
            else ∅).card) * 2 ^ r :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ j, (if (𝓕 j).Nonempty then Fintype.piFinset (fun _ : Fin r => B j)
            else ∅).card * 2 ^ r := Finset.sum_mul _ _ _
      _ ≤ ∑ _j : J, (K ^ u) ^ r := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hj
          · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← mul_pow]
            exact Nat.pow_le_pow_left (hBj j hj) r
          · simp
      _ = Fintype.card J * (K ^ u) ^ r := by simp
  have hpos : 0 < (K ^ u) ^ r := by positivity
  have hlt : Bad.card < (Finset.univ : Finset (Fin r → U → Fin K)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have : Bad.card * 2 ^ r < (K ^ u) ^ r * 2 ^ r := by
      calc Bad.card * 2 ^ r ≤ Fintype.card J * (K ^ u) ^ r := hbound
        _ < 2 ^ r * (K ^ u) ^ r := Nat.mul_lt_mul_of_pos_right hr hpos
        _ = (K ^ u) ^ r * 2 ^ r := by ring
    exact Nat.lt_of_mul_lt_mul_right this
  obtain ⟨ws, -, hws⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨ws, fun j hj => ?_⟩
  by_contra hc
  push Not at hc
  exact hws (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, fun i => by simp [B, hc i]⟩)

end IsolationLemma

/-! ## Section 5: `PM ∈ SPL/poly` (`ARZ '99`) -/

section PMAdvice

/-- The edge set `{(σ j, j)}` of a matching. -/
def edgeSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.image (fun j => (σ j, j))

/-- A matching is determined by its edge set. -/
theorem edgeSet_injective {n : ℕ} : Function.Injective (edgeSet (n := n)) := by
  intro σ τ h
  ext j
  have hmem : (σ j, j) ∈ edgeSet τ := h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
  simp only [Prod.mk.injEq] at hk
  rw [← hk.1, hk.2]

/-- Edge-set weights agree with matching weights. -/
theorem setW_edgeSet {n : ℕ} (w : Fin n × Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    setW w (edgeSet σ) = pmWeight (fun a b => w (a, b)) σ := by
  unfold setW edgeSet pmWeight
  rw [Finset.sum_image]
  intro a _ b _ hab
  simp only [Prod.mk.injEq] at hab
  exact hab.2

/-- The family of perfect-matching edge sets of `G`. -/
def pmFamily {n : ℕ} (G : BipAdj n) : Finset (Finset (Fin n × Fin n)) :=
  (pmSet G).image edgeSet

/-- A unique minimum among edge sets is a unique minimum among matchings. -/
theorem uniqueMin_of_hasUniqueMinSet {n : ℕ} (G : BipAdj n) (w : Fin n × Fin n → ℕ)
    (h : HasUniqueMinSet (pmFamily G) w) :
    ∃ σ, UniqueMin (pmSet G) (pmWeight (fun a b => w (a, b))) σ := by
  obtain ⟨S, hS, hmin⟩ := h
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hS
  refine ⟨σ, hσ, fun τ hτ hne => ?_⟩
  have := hmin (edgeSet τ) (Finset.mem_image_of_mem _ hτ) (fun h => hne (edgeSet_injective h))
  rwa [setW_edgeSet, setW_edgeSet] at this

/-- **`ARZ '99` advice exists**: for `n ≥ 1` there are `n² + 1` weightings with weights
`< 2n²` that isolate every bipartite graph on `n + n` vertices having a perfect matching. -/
theorem arz99_exists_isolating_pm_advice (n : ℕ) (hn : 1 ≤ n) :
    ∃ ws : Fin (n * n + 1) → Fin n → Fin n → ℕ,
      (∀ i a b, ws i a b < 2 * (n * n)) ∧ IsolatingPMAdvice ws := by
  have hcardU : Fintype.card (Fin n × Fin n) = n * n := by simp
  have hcardJ : Fintype.card (BipAdj n) = 2 ^ (n * n) := by
    simp [BipAdj, ← pow_mul]
  obtain ⟨ws, hws⟩ := exists_isolating_advice (U := Fin n × Fin n) (J := BipAdj n) pmFamily
    (n * n + 1) (by rw [hcardU]; positivity)
    (by rw [hcardJ]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
  refine ⟨fun i a b => ws i (a, b), fun i a b => ?_, fun G hG => ?_⟩
  · have h := (ws i (a, b)).isLt
    have h2 : 2 * Fintype.card (Fin n × Fin n) = 2 * (n * n) := by rw [hcardU]
    show ((ws i (a, b) : Fin _) : ℕ) < 2 * (n * n)
    omega
  · obtain ⟨σ, hσ⟩ := hG
    obtain ⟨i, hi⟩ := hws G ⟨edgeSet σ, Finset.mem_image_of_mem _ (by simp [pmSet, hσ])⟩
    exact ⟨i, uniqueMin_of_hasUniqueMinSet G _ hi⟩

/-- **`PM ∈ SPL/poly` (Allender–Reinhardt–Zhou '99).** For every `n ≥ 1` there is advice (a list of
`n² + 1` weightings bounded by `2n²`) whose `ARZ` indicator equals `[G has a perfect matching]` on
*every* bipartite graph on `n + n` vertices; consequently perfect matching is an `SPL` predicate of
every `GapL`-closed class containing the Edmonds-determinant coefficients. This is *nonuniform*
(`SPL/poly`); uniform `PM ∈ SPL` and `PM ∈ NC` remain open. -/
theorem arz99_pm_in_spl_poly (n : ℕ) (hn : 1 ≤ n) (G : GapLClass (BipAdj n))
    (hcoeff : ∀ (w : Fin n → Fin n → ℕ) (k : ℕ),
      G.mem (fun H => ((edmondsMat H w).det).coeff k)) :
    ∃ ws : Fin (n * n + 1) → Fin n → Fin n → ℕ,
      (∀ i a b, ws i a b < 2 * (n * n)) ∧
      (∀ H : BipAdj n, arzPMIndicator ws (n * (2 * (n * n)) + 1) H =
        if ∃ σ, IsPM H σ then 1 else 0) ∧
      InSPL G (fun H => ∃ σ, IsPM H σ) := by
  obtain ⟨ws, hbd, hadv⟩ := arz99_exists_isolating_pm_advice n hn
  have hW : ∀ i a b, ws i a b ≤ 2 * (n * n) := fun i a b => (hbd i a b).le
  exact ⟨ws, hbd, arzPMIndicator_correct ws _ hW hadv,
    arz99_pm_in_spl_of_advice G ws _ hW hadv fun i k => hcoeff (ws i) k⟩

end PMAdvice

/-! ## Section 6: `NL/poly ⊆ SPL/poly` via unique minimum-weight paths (`RA '00`) -/

section Paths

/-- Digraphs on `Fin n` used along increasing edges (topologically sorted DAGs, whose
`s`–`t` reachability problem is `NL`-complete). -/
abbrev OrdDAG (n : ℕ) := Fin n → Fin n → Bool

/-- Reachability along increasing edges `a → b` with `a < b`. -/
inductive Reach {n : ℕ} (E : OrdDAG n) : Fin n → Fin n → Prop
  | refl (a : Fin n) : Reach E a a
  | step {a b c : Fin n} : a < b → E a b = true → Reach E b c → Reach E a c

/-- `P` is the vertex set of an increasing `s`–`t` path: `s` and `t` are its least and greatest
elements and each non-final vertex has an edge to its successor in `P`. -/
def IsPathSet {n : ℕ} (E : OrdDAG n) (s t : Fin n) (P : Finset (Fin n)) : Prop :=
  s ∈ P ∧ t ∈ P ∧ (∀ a ∈ P, s ≤ a ∧ a ≤ t) ∧
    ∀ a ∈ P, a ≠ t → ∃ b ∈ P, a < b ∧ E a b = true ∧ ∀ c ∈ P, a < c → b ≤ c

/-- Path-set membership is decidable. -/
instance {n : ℕ} (E : OrdDAG n) (s t : Fin n) (P : Finset (Fin n)) :
    Decidable (IsPathSet E s t P) := by
  unfold IsPathSet; infer_instance

/-- The family of `s`–`t` path vertex sets. -/
def pathFamily {n : ℕ} (E : OrdDAG n) (s t : Fin n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (IsPathSet E s t)

/-- Every reachable pair has a path vertex set. -/
theorem isPathSet_of_reach {n : ℕ} {E : OrdDAG n} {s t : Fin n} (h : Reach E s t) :
    ∃ P, IsPathSet E s t P := by
  induction h with
  | refl a => exact ⟨{a}, by simp [IsPathSet]⟩
  | @step a b c hab hE _ ih =>
    obtain ⟨P, hb, hc, hrange, hsucc⟩ := ih
    refine ⟨insert a P, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hc, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨le_rfl, (hab.trans_le (hrange c hc).1).le⟩
      · exact ⟨(hab.trans_le (hrange x hx).1).le, (hrange x hx).2⟩
    · intro x hx hxc
      rcases Finset.mem_insert.mp hx with rfl | hx
      · refine ⟨b, Finset.mem_insert_of_mem hb, hab, hE, fun y hy hxy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact absurd hxy (lt_irrefl _)
        · exact (hrange y hy).1
      · have hxlo := (hrange x hx).1
        obtain ⟨b', hb', hxb', hE', hmin⟩ := hsucc x hx hxc
        refine ⟨b', Finset.mem_insert_of_mem hb', hxb', hE', fun y hy hxy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact absurd (hab.trans_le hxlo) (not_lt.mpr hxy.le)
        · exact hmin y hy hxy

/-- Every path vertex set witnesses reachability. -/
theorem reach_of_isPathSet {n : ℕ} {E : OrdDAG n} (k : ℕ) :
    ∀ {s t : Fin n} (P : Finset (Fin n)), P.card = k → IsPathSet E s t P → Reach E s t := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s t P hk hP
    obtain ⟨hs, ht, hrange, hsucc⟩ := hP
    by_cases hst : s = t
    · subst hst
      exact Reach.refl s
    · obtain ⟨b, hb, hsb, hE, hmin⟩ := hsucc s hs hst
      have hP' : IsPathSet E b t (P.erase s) := by
        refine ⟨Finset.mem_erase.mpr ⟨(ne_of_lt hsb).symm, hb⟩,
          Finset.mem_erase.mpr ⟨fun h => hst h.symm, ht⟩, ?_, ?_⟩
        · intro x hx
          obtain ⟨hxs, hxP⟩ := Finset.mem_erase.mp hx
          exact ⟨hmin x hxP (lt_of_le_of_ne (hrange x hxP).1 (Ne.symm hxs)), (hrange x hxP).2⟩
        · intro x hx hxt
          obtain ⟨hxs, hxP⟩ := Finset.mem_erase.mp hx
          obtain ⟨b', hb', hxb', hE', hmin'⟩ := hsucc x hxP hxt
          have hsx : s < x := lt_of_le_of_ne (hrange x hxP).1 (Ne.symm hxs)
          exact ⟨b', Finset.mem_erase.mpr ⟨(ne_of_lt (hsx.trans hxb')).symm, hb'⟩, hxb', hE',
            fun y hy hxy => hmin' y (Finset.mem_erase.mp hy).2 hxy⟩
      exact Reach.step hsb hE
        (ih _ (by rw [← hk]; exact Finset.card_erase_lt_of_mem hs) (P.erase s) rfl hP')

/-- Reachability is exactly nonemptiness of the path family. -/
theorem reach_iff_pathFamily_nonempty {n : ℕ} (E : OrdDAG n) (s t : Fin n) :
    Reach E s t ↔ (pathFamily E s t).Nonempty := by
  constructor
  · intro h
    obtain ⟨P, hP⟩ := isPathSet_of_reach h
    exact ⟨P, by simp [pathFamily, hP]⟩
  · rintro ⟨P, hP⟩
    exact reach_of_isPathSet P.card P rfl (by simpa [pathFamily] using hP)

/-- Reachability is decidable (via the finite path family). -/
instance {n : ℕ} (E : OrdDAG n) (s t : Fin n) : Decidable (Reach E s t) :=
  decidable_of_iff _ (reach_iff_pathFamily_nonempty E s t).symm

/-- With all signs `+1`, the generating-polynomial coefficients are plain counts:
`[t^k] = #{a ∈ 𝓕 : w a = k}` (a `#L`-type path count for path families). -/
theorem signedGenPoly_one_coeff {α : Type*} (𝓕 : Finset α) (w : α → ℕ) (k : ℕ) :
    (signedGenPoly 𝓕 w (fun _ => 1)).coeff k = ((𝓕.filter (fun a => w a = k)).card : ℤ) := by
  classical
  rw [signedGenPoly, Polynomial.finsetSum_coeff, Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun a _ => by
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases h : w a = k
    · simp [h]
    · simp [h, show k ≠ w a from fun h' => h h'.symm]

/-- The `RA '00` reachability indicator for an advice list `ws` of vertex weightings. -/
noncomputable def raReachIndicator {n r : ℕ} (ws : Fin r → Fin n → ℕ) (D : ℕ) (s t : Fin n)
    (E : OrdDAG n) : ℤ :=
  multiIsoIndicator (fun i => signedGenPoly (pathFamily E s t) (setW (ws i)) (fun _ => 1)) D

/-- An advice list isolates every reachable instance: some weighting has a unique minimum-weight
`s`–`t` path. -/
def IsolatingPathAdvice {n r : ℕ} (ws : Fin r → Fin n → ℕ) : Prop :=
  ∀ (E : OrdDAG n) (s t : Fin n), Reach E s t →
    ∃ i P, UniqueMin (pathFamily E s t) (setW (ws i)) P

/-- Vertex-set weights are bounded by `n · W`. -/
theorem setW_le_of_bound {n : ℕ} (w : Fin n → ℕ) (W : ℕ) (hw : ∀ x, w x ≤ W)
    (P : Finset (Fin n)) : setW w P ≤ n * W := by
  unfold setW
  calc ∑ x ∈ P, w x ≤ ∑ _x ∈ P, W := Finset.sum_le_sum fun x _ => hw x
    _ = P.card * W := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n * W := Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ P)

/-- **The `RA '00` indicator is exactly `[s ⇝ t]`** under isolating advice. -/
theorem raReachIndicator_correct {n r : ℕ} (ws : Fin r → Fin n → ℕ) (W : ℕ)
    (hW : ∀ i x, ws i x ≤ W) (hadv : IsolatingPathAdvice ws) (s t : Fin n) (E : OrdDAG n) :
    raReachIndicator ws (n * W + 1) s t E = if Reach E s t then 1 else 0 := by
  split_ifs with h
  · obtain ⟨i, P, hu⟩ := hadv E s t h
    refine multiIsoIndicator_signedGenPoly (fun _ => pathFamily E s t) (fun j => setW (ws j)) _ _
      i P hu (Or.inl rfl) ?_
    have := setW_le_of_bound (ws i) W (hW i) P
    omega
  · apply multiIsoIndicator_eq_zero
    intro i
    have hE : pathFamily E s t = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty, ← reach_iff_pathFamily_nonempty]
      exact h
    simp only [hE, signedGenPoly_empty]

/-- **`RA '00` advice exists**: for `n ≥ 1` there are `n² + 2n + 1` vertex weightings with weights
`< 2n` isolating every reachable instance `(E, s, t)` on `n` vertices. -/
theorem ra00_exists_isolating_path_advice (n : ℕ) (hn : 1 ≤ n) :
    ∃ ws : Fin (n * n + 2 * n + 1) → Fin n → ℕ,
      (∀ i x, ws i x < 2 * n) ∧ IsolatingPathAdvice ws := by
  have hcardJ : Fintype.card (OrdDAG n × Fin n × Fin n) = 2 ^ (n * n) * (n * n) := by
    simp [OrdDAG, ← pow_mul]
  have hnn : n * n < 2 ^ (2 * n + 1) := by
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : n * n < 2 ^ n * 2 ^ n := Nat.mul_lt_mul'' h1 h1
    calc n * n < 2 ^ n * 2 ^ n := h2
      _ = 2 ^ (2 * n) := by rw [← pow_add]; ring_nf
      _ < 2 ^ (2 * n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨ws, hws⟩ := exists_isolating_advice (U := Fin n) (J := OrdDAG n × Fin n × Fin n)
    (fun j => pathFamily j.1 j.2.1 j.2.2) (n * n + 2 * n + 1) (by simp; omega)
    (by
      rw [hcardJ, show n * n + 2 * n + 1 = n * n + (2 * n + 1) by ring, pow_add]
      exact Nat.mul_lt_mul_of_pos_left hnn (by positivity))
  refine ⟨fun i x => ws i x, fun i x => by simpa using (ws i x).isLt, fun E s t h => ?_⟩
  obtain ⟨i, P, hP⟩ := hws (E, s, t) ((reach_iff_pathFamily_nonempty E s t).mp h)
  exact ⟨i, P, hP⟩

/-- **`NL/poly ⊆ SPL/poly` core (Reinhardt–Allender '00).** For every `n ≥ 1` and endpoints
`s, t`, there is advice (`n² + 2n + 1` vertex weightings bounded by `2n`) whose indicator equals
`[s ⇝ t]` on every ordered DAG; hence `NL`-complete reachability is an `SPL` predicate of every
`GapL`-closed class containing the weighted path-count coefficients. -/
theorem ra00_reach_in_spl_poly (n : ℕ) (hn : 1 ≤ n) (s t : Fin n) (G : GapLClass (OrdDAG n))
    (hcoeff : ∀ (w : Fin n → ℕ) (k : ℕ),
      G.mem (fun E => (signedGenPoly (pathFamily E s t) (setW w) (fun _ => 1)).coeff k)) :
    ∃ ws : Fin (n * n + 2 * n + 1) → Fin n → ℕ,
      (∀ i x, ws i x < 2 * n) ∧
      (∀ E : OrdDAG n, raReachIndicator ws (n * (2 * n) + 1) s t E =
        if Reach E s t then 1 else 0) ∧
      InSPL G (fun E => Reach E s t) := by
  obtain ⟨ws, hbd, hadv⟩ := ra00_exists_isolating_path_advice n hn
  have hW : ∀ i x, ws i x ≤ 2 * n := fun i x => (hbd i x).le
  refine ⟨ws, hbd, fun E => raReachIndicator_correct ws _ hW hadv s t E, ?_⟩
  refine ⟨raReachIndicator ws (n * (2 * n) + 1) s t, ?_, fun E => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact G.sub (G.const 1) (G.prod Finset.univ _ fun i _ =>
      G.prod (Finset.range (n * (2 * n) + 1)) _ fun k _ =>
        G.sub (G.const 1) (G.pow (hcoeff (ws i) k) 2))
  · rw [raReachIndicator_correct ws _ hW hadv]; simp [h]
  · rw [raReachIndicator_correct ws _ hW hadv]; simp [h]

end Paths

/-! ## Section 7: Kernel-checked `K_{3,3}` isolation witness -/

/-- The complete bipartite graph `K_{3,3}`. -/
def k33 : BipAdj 3 := fun _ _ => true

/-- The empty bipartite graph on `3 + 3` vertices. -/
def emptyBip3 : BipAdj 3 := fun _ _ => false

/-- The weighting charging `1` for every non-diagonal edge. -/
def offDiagWeight : Fin 3 → Fin 3 → ℕ := fun a b => if a = b then 0 else 1

/-- **Choice-free `decide` witness.** Every permutation is a perfect matching of `K_{3,3}`; the
identity matching has weight `0` and every other matching has positive weight (so the off-diagonal
weighting isolates `K_{3,3}`); the empty graph has no perfect matching. -/
theorem witness_k33_isolation_decide :
    (∀ σ : Equiv.Perm (Fin 3), IsPM k33 σ) ∧ pmWeight offDiagWeight 1 = 0 ∧
      (∀ σ : Equiv.Perm (Fin 3), σ ≠ 1 → 0 < pmWeight offDiagWeight σ) ∧
      (∀ σ : Equiv.Perm (Fin 3), ¬ IsPM emptyBip3 σ) := by
  decide

/-- **`K_{3,3}` gap values: `gap_yes² = 1` and `gap_no² = 0`.** The lowest Edmonds coefficient of
`K_{3,3}` under the isolating weighting is `sgn(id) = 1`, while the empty graph has determinant
`0`; the `ARZ` indicator is therefore `1` on `K_{3,3}` and `0` on the empty graph. -/
theorem witness_k33_gap_values :
    ((edmondsMat k33 offDiagWeight).det.coeff 0) ^ 2 = 1 ∧
      ((edmondsMat emptyBip3 offDiagWeight).det.coeff 0) ^ 2 = 0 ∧
      arzPMIndicator (fun _ : Fin 1 => offDiagWeight) 4 k33 = 1 ∧
      arzPMIndicator (fun _ : Fin 1 => offDiagWeight) 4 emptyBip3 = 0 := by
  obtain ⟨hall, h1, hpos, hnone⟩ := witness_k33_isolation_decide
  have hu : UniqueMin (pmSet k33) (pmWeight offDiagWeight) 1 :=
    ⟨by simp [pmSet, hall], fun σ _ hσ => by rw [h1]; exact hpos σ hσ⟩
  have hc : (edmondsMat k33 offDiagWeight).det.coeff 0 = 1 := by
    rw [det_edmondsMat, ← h1, signedGenPoly_coeff_uniqueMin _ _ _ 1 hu]
    simp
  have hE : pmSet emptyBip3 = ∅ := by
    ext σ
    simp [pmSet, hnone σ]
  have hz : (edmondsMat emptyBip3 offDiagWeight).det = 0 := by
    rw [det_edmondsMat, hE, signedGenPoly_empty]
  refine ⟨by rw [hc]; norm_num, by rw [hz]; simp, ?_, ?_⟩
  · exact multiIsoIndicator_eq_one _ 4 0 0 (by norm_num) (by simp [hc])
  · exact multiIsoIndicator_eq_zero _ 4 fun _ => hz

end PNP.ARZ99RA00SPLIsolationAndPM
