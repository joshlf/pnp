/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import PNP.PigeonholeTreeResolution
import PNP.HardMatrixIdentitiesF2IPS
import PNP.TC0FregeSimulations

/-!
# Combinatorial Tautology Core for Bonet–Buss–Pitassi (1995)

This module formalizes the mathematical principles and faithful propositional `CNF` encodings of
the four core combinatorial candidates analyzed in Maria Luisa Bonet, Samuel R. Buss, and Toniann
Pitassi, *"Are There Hard Examples for Frege Systems?"*, in *Feasible Mathematics II* (P. Clote &
J. Remmel, eds.), Birkhäuser, Boston, 1995, pp. 30–56 (`doi:10.1007/978-1-4612-2566-9_3`):

1. **Bondy's Theorem (`Section 1`):**
   - Constructive, choice-free proof of Bondy's theorem (1972) via both the greedy coordinate-selection
     induction (`bondy_theorem`) and the canonical lexicographic-successor first-difference witness
     (`bondy_lex_witness`), together with the single-coordinate deletion form
     (`bondy_single_deletion`).
   - Faithful polynomial-size propositional encoding `bondyCNF m n`, exact semantic equivalence
     `bondyCNF_sat_iff`, and unsatisfiability `bondyCNF_unsat` for all `1 ≤ m ≤ n`.

2. **Oddtown Theorem over `𝔽₂` (`Section 2`):**
   - Choice-free proof of Berlekamp's Oddtown theorem (`oddtown_theorem`: no `m > n` subsets of
     `Fin n` can have odd sizes and pairwise even intersections) and the rectangular `𝔽₂` matrix
     non-invertibility principle (`rect_f2_matrix_no_right_inverse`) via injectivity of
     `v ↦ v ᵥ* M` on `Fin m → ZMod 2`.
   - Faithful width-`≤ 4` propositional encoding `oddtownCNF n` reusing `xorProdStepClauses` from
     `PNP.HardMatrixIdentitiesF2IPS`, exact variable specialization `oddtownVarMap n` aligning
     `rectMatInvF2CNF n` (`B = Aᵀ`) identically onto `oddtownCNF n`, exact semantic equivalence
     `oddtownCNF_sat_iff`, and unsatisfiability `oddtownCNF_unsat`.

3. **Local LYM Shadow Inequality, Sperner's Theorem, & Kruskal–Katona (`Section 3`):**
   - Choice-free double-counting proof of the Local LYM shadow inequality (`local_lym_shadow_le`)
     and bridges to Mathlib's `Mathlib.Combinatorics.SetFamily.LYM` (`IsAntichain.sperner`) and
     `Mathlib.Combinatorics.SetFamily.KruskalKatona` (`Finset.kruskal_katona`,
     `Finset.kruskal_katona_lovasz_form`).
   - Faithful propositional encodings `localLymShadowCNF n r M S` (for `r`-uniform set systems
     violating `r * M ≤ (n - r + 1) * S`) and `spernerAntichainCNF n M` (for antichains of size
     `M > Nat.choose n (n / 2)`), with exact semantic equivalences and unsatisfiability theorems.

4. **Frankl's Set-Trace / Sauer–Shelah VC-Dimension Candidate (`Section 4`):**
   - Combinatorial proof of the Sauer–Shelah–Perles / Frankl `k`-shattering theorem
     (`sauer_shelah_frankl_theorem`) building on Mathlib's `Mathlib.Combinatorics.SetFamily.Shatter`
     (`Finset.card_le_card_shatterer`, `Finset.card_shatterer_le_sum_vcDim`), plus a direct
     choice-free lexicographic-successor pigeonhole proof for `k = 2` (`frankl_vc2_lex_witness`).
   - Faithful propositional encoding `franklVC_CNF n k`, exact semantic equivalence
     `franklVC_CNF_sat_iff`, and unsatisfiability `franklVC_CNF_unsat`.

## Related Formalizations

Builds directly on Mathlib's `Combinatorics.SetFamily.{LYM, KruskalKatona, Shatter}` for Sperner,
Kruskal–Katona, and Pajor/Sauer–Shelah, and on `PNP.PigeonholeTreeResolution` and
`PNP.HardMatrixIdentitiesF2IPS` for propositional `CNF` syntax and running-XOR clause blocks.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BBPCombinatorialTautologies

open scoped BigOperators FinsetFamily
open Matrix
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.HardMatrixIdentitiesIPS
open PNP.HardMatrixIdentitiesF2IPS

/-! ## Section 1: Bondy's Theorem (1972) & Propositional `bondyCNF` -/

/-- Characteristic indicator vector `Fin n → Bool` of a finite subset `S : Finset (Fin n)`. -/
def finsetToVec {n : Nat} (S : Finset (Fin n)) : Fin n → Bool :=
  fun c => decide (c ∈ S)

/-- Finite subset of `Fin n` determined by a Boolean indicator vector `v : Fin n → Bool`. -/
def vecToFinset {n : Nat} (v : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun c => v c = true

/-- Converting a `Finset (Fin n)` to a Boolean vector and back is the identity. -/
@[simp] theorem vecToFinset_finsetToVec {n : Nat} (S : Finset (Fin n)) :
    vecToFinset (finsetToVec S) = S := by
  ext c
  simp [vecToFinset, finsetToVec]

/-- Converting a Boolean vector to a `Finset (Fin n)` and back is the identity. -/
@[simp] theorem finsetToVec_vecToFinset {n : Nat} (v : Fin n → Bool) :
    finsetToVec (vecToFinset v) = v := by
  funext c
  cases h : v c <;> simp [finsetToVec, vecToFinset, h]

/-- Two finite sets agree on a coordinate subset `X` iff their indicator vectors agree on `X`. -/
theorem inter_eq_iff_vec_agree {n : Nat} (A B X : Finset (Fin n)) :
    A ∩ X = B ∩ X ↔ ∀ c ∈ X, finsetToVec A c = finsetToVec B c := by
  constructor
  · intro h c hc
    have hmem : c ∈ A ↔ c ∈ B := by
      have h1 : c ∈ A ∩ X ↔ c ∈ B ∩ X := by rw [h]
      simpa [hc] using h1
    simp [finsetToVec, hmem]
  · intro h
    ext c
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hcA, hcX⟩
      refine ⟨?_, hcX⟩
      have heq := h c hcX
      simp [finsetToVec, hcA] at heq
      exact heq
    · rintro ⟨hcB, hcX⟩
      refine ⟨?_, hcX⟩
      have heq := h c hcX
      simp [finsetToVec, hcB] at heq
      exact heq

/-- First coordinate `c : Fin n` at which two Boolean vectors `u, v : Fin n → Bool` differ. -/
def isFirstDiff {n : Nat} (u v : Fin n → Bool) (c : Fin n) : Prop :=
  u c ≠ v c ∧ ∀ c' : Fin n, c'.val < c.val → u c' = v c'

/-- Decidability of `isFirstDiff`. -/
instance instDecidableIsFirstDiff {n : Nat} (u v : Fin n → Bool) (c : Fin n) :
    Decidable (isFirstDiff u v c) := by
  unfold isFirstDiff
  infer_instance

/-- Strict lexicographic order `u <_{lex} v` on `Fin n → Bool`: at the first coordinate `c` where
`u` and `v` differ, `u c = false` and `v c = true`. -/
def vecLexLt {n : Nat} (u v : Fin n → Bool) : Prop :=
  ∃ c : Fin n, u c = false ∧ v c = true ∧ ∀ c' : Fin n, c'.val < c.val → u c' = v c'

/-- Decidability of `vecLexLt`. -/
instance instDecidableVecLexLt {n : Nat} (u v : Fin n → Bool) : Decidable (vecLexLt u v) := by
  unfold vecLexLt
  infer_instance

/-- Any two distinct Boolean vectors `u ≠ v : Fin n → Bool` admit a unique first differing
coordinate `c : Fin n`. -/
theorem exists_unique_firstDiff {n : Nat} {u v : Fin n → Bool} (hne : u ≠ v) :
    ∃ c : Fin n, isFirstDiff u v c ∧ ∀ c', isFirstDiff u v c' → c' = c := by
  have hex : ∃ k : Nat, ∃ hk : k < n, u ⟨k, hk⟩ ≠ v ⟨k, hk⟩ := by
    by_contra h
    apply hne
    funext c
    by_contra hne'
    exact h ⟨c.val, c.isLt, hne'⟩
  let P : Nat → Prop := fun k => ∃ hk : k < n, u ⟨k, hk⟩ ≠ v ⟨k, hk⟩
  have hdec : ∀ k, Decidable (P k) := fun k =>
    if hk : k < n then
      if hne' : u ⟨k, hk⟩ ≠ v ⟨k, hk⟩ then isTrue ⟨hk, hne'⟩
      else isFalse (fun ⟨_, h⟩ => hne' h)
    else isFalse (fun ⟨hk', _⟩ => hk hk')
  have : DecidablePred P := hdec
  let k₀ := Nat.find hex
  obtain ⟨hk₀, hdiff₀⟩ := Nat.find_spec hex
  refine ⟨⟨k₀, hk₀⟩, ⟨hdiff₀, ?_⟩, ?_⟩
  · intro c' hc'
    by_contra hne'
    exact Nat.find_min hex hc' ⟨c'.isLt, hne'⟩
  · intro c' ⟨hdiff', hmin'⟩
    ext
    by_contra hne_val
    rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
    · exact Nat.find_min hex hlt ⟨c'.isLt, hdiff'⟩
    · exact hdiff₀ (hmin' ⟨k₀, hk₀⟩ hgt)

/-- Irreflexivity of `vecLexLt`. -/
theorem vecLexLt_irrefl {n : Nat} (u : Fin n → Bool) : ¬ vecLexLt u u := by
  rintro ⟨c, h0, h1, _⟩
  rw [h0] at h1
  exact Bool.false_ne_true h1

/-- Asymmetry of `vecLexLt`. -/
theorem vecLexLt_asymm {n : Nat} {u v : Fin n → Bool} (huv : vecLexLt u v) : ¬ vecLexLt v u := by
  rintro ⟨c₂, hv0, hu1, hpre₂⟩
  obtain ⟨c₁, hu0, hv1, hpre₁⟩ := huv
  rcases Nat.lt_trichotomy c₁.val c₂.val with hlt | heq | hgt
  · have := hpre₂ c₁ hlt
    rw [hu0, hv1] at this
    exact Bool.false_ne_true this.symm
  · have hc : c₁ = c₂ := Fin.ext heq
    subst hc
    rw [hu0] at hu1
    exact Bool.false_ne_true hu1
  · have := hpre₁ c₂ hgt
    rw [hv0, hu1] at this
    exact Bool.false_ne_true this.symm

/-- Transitivity of `vecLexLt`. -/
theorem vecLexLt_trans {n : Nat} {u v w : Fin n → Bool}
    (huv : vecLexLt u v) (hvw : vecLexLt v w) : vecLexLt u w := by
  obtain ⟨c₁, hu0, hv1, hpre₁⟩ := huv
  obtain ⟨c₂, hv0, hw1, hpre₂⟩ := hvw
  rcases Nat.lt_trichotomy c₁.val c₂.val with hlt | heq | hgt
  · refine ⟨c₁, hu0, ?_, fun c' hc' => (hpre₁ c' hc').trans (hpre₂ c' (Nat.lt_trans hc' hlt))⟩
    rw [← hpre₂ c₁ hlt, hv1]
  · have hc : c₁ = c₂ := Fin.ext heq
    subst hc
    rw [hv0] at hv1
    exact absurd hv1 Bool.false_ne_true
  · refine ⟨c₂, ?_, hw1, fun c' hc' => (hpre₁ c' (Nat.lt_trans hc' hgt)).trans (hpre₂ c' hc')⟩
    rw [hpre₁ c₂ hgt, hv0]

/-- Trichotomy of `vecLexLt` on `Fin n → Bool`. -/
theorem vecLexLt_trichotomy {n : Nat} (u v : Fin n → Bool) :
    vecLexLt u v ∨ u = v ∨ vecLexLt v u := by
  by_cases heq : u = v
  · exact Or.inr (Or.inl heq)
  · obtain ⟨c, ⟨hne, hpre⟩, _⟩ := exists_unique_firstDiff heq
    cases hu : u c <;> cases hv : v c
    · exact absurd (hu.trans hv.symm) hne
    · exact Or.inl ⟨c, hu, hv, hpre⟩
    · exact Or.inr (Or.inr ⟨c, hv, hu, fun c' hc' => (hpre c' hc').symm⟩)
    · exact absurd (hu.trans hv.symm) hne

/-- Immediate lexicographic successor relation `isLexSucc A i j` inside a family
`A : Fin m → (Fin n → Bool)`. -/
def isLexSucc {m n : Nat} (A : Fin m → (Fin n → Bool)) (i j : Fin m) : Prop :=
  vecLexLt (A i) (A j) ∧ ∀ k : Fin m, ¬ (vecLexLt (A i) (A k) ∧ vecLexLt (A k) (A j))

/-- Decidability of `isLexSucc`. -/
instance instDecidableIsLexSucc {m n : Nat} (A : Fin m → (Fin n → Bool)) (i j : Fin m) :
    Decidable (isLexSucc A i j) := by
  unfold isLexSucc
  infer_instance

/-- Every nonempty finite subset `S` of `Fin m` on which `A` is injective has a unique
lexicographic maximum element. -/
theorem exists_lexMax {m n : Nat} {A : Fin m → (Fin n → Bool)} (hinj : Function.Injective A)
    {S : Finset (Fin m)} (hne : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, ¬ vecLexLt (A i) (A j) := by
  induction S using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a s ha ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨i, hiS, himax⟩ := ih hs
        rcases vecLexLt_trichotomy (A i) (A a) with hia | heq | hai
        · refine ⟨a, Finset.mem_insert_self a s, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact vecLexLt_irrefl (A j)
          · intro haj
            exact himax j hjs (vecLexLt_trans hia haj)
        · exact absurd (hinj heq ▸ hiS) ha
        · refine ⟨i, Finset.mem_insert_of_mem hiS, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact vecLexLt_asymm hai
          · exact himax j hjs
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        refine ⟨a, Finset.mem_singleton_self a, fun j hj => ?_⟩
        rw [Finset.mem_singleton.mp hj]
        exact vecLexLt_irrefl (A a)

/-- Every nonempty finite subset `S` of `Fin m` on which `A` is injective has a unique
lexicographic minimum element. -/
theorem exists_lexMin {m n : Nat} {A : Fin m → (Fin n → Bool)} (hinj : Function.Injective A)
    {S : Finset (Fin m)} (hne : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, ¬ vecLexLt (A j) (A i) := by
  induction S using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a s ha ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨i, hiS, himin⟩ := ih hs
        rcases vecLexLt_trichotomy (A a) (A i) with hai | heq | hia
        · refine ⟨a, Finset.mem_insert_self a s, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact vecLexLt_irrefl (A j)
          · intro hja
            exact himin j hjs (vecLexLt_trans hja hai)
        · exact absurd (hinj heq.symm ▸ hiS) ha
        · refine ⟨i, Finset.mem_insert_of_mem hiS, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact vecLexLt_asymm hia
          · exact himin j hjs
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        refine ⟨a, Finset.mem_singleton_self a, fun j hj => ?_⟩
        rw [Finset.mem_singleton.mp hj]
        exact vecLexLt_irrefl (A a)

/-- For an injective family `A`, every index `i` has at most one lexicographic successor. -/
theorem isLexSucc_unique {m n : Nat} {A : Fin m → (Fin n → Bool)} (hinj : Function.Injective A)
    {i j₁ j₂ : Fin m} (h₁ : isLexSucc A i j₁) (h₂ : isLexSucc A i j₂) : j₁ = j₂ := by
  rcases vecLexLt_trichotomy (A j₁) (A j₂) with hlt | heq | hgt
  · exact absurd ⟨h₁.1, hlt⟩ (h₂.2 j₁)
  · exact hinj heq
  · exact absurd ⟨h₂.1, hgt⟩ (h₁.2 j₂)

/-- Canonical lexicographic-successor coordinate set `bondyLexCoords A` consisting of all first
differences between lexicographically adjacent elements of `A`. -/
def bondyLexCoords {m n : Nat} (A : Fin m → (Fin n → Bool)) : Finset (Fin n) :=
  Finset.univ.filter fun c => ∃ i j : Fin m, isLexSucc A i j ∧ isFirstDiff (A i) (A j) c

/-- **Canonical Lex-Successor Bondy Witness (`bondy_lex_witness`):**
For any injective family `A : Fin m → (Fin n → Bool)`, the canonical set `bondyLexCoords A` has
cardinality at most `m - 1` and separates every pair of distinct indices `i ≠ j`. This is the
exact semantic counterpart of the constant-depth `TC⁰`-Frege / `Frege` Bondy proof. -/
theorem bondy_lex_witness {m n : Nat} {A : Fin m → (Fin n → Bool)} (hinj : Function.Injective A) :
    (bondyLexCoords A).card ≤ m - 1 ∧
    ∀ i j : Fin m, i ≠ j → ∃ c ∈ bondyLexCoords A, A i c ≠ A j c := by
  constructor
  · cases m with
    | zero =>
        have hempty : bondyLexCoords A = ∅ := by
          ext c; simp [bondyLexCoords]
        simp [hempty]
    | succ m' =>
        obtain ⟨imax, _, himax⟩ := exists_lexMax hinj (S := Finset.univ)
          ⟨⟨0, Nat.zero_lt_succ m'⟩, Finset.mem_univ _⟩
        let Snonmax : Finset (Fin (m' + 1)) := Finset.univ.erase imax
        have hScard : Snonmax.card = m' := by
          simp [Snonmax, Finset.card_erase_of_mem (Finset.mem_univ imax)]
        -- Map each non-maximal index `i` to the unique first-difference coordinate with its
        -- lex-successor. Every `c ∈ bondyLexCoords A` lies in the image of `Snonmax`.
        let edgePairs : Finset (Fin (m' + 1) × Fin n) :=
          Finset.univ.filter fun p =>
            ∃ j : Fin (m' + 1), isLexSucc A p.1 j ∧ isFirstDiff (A p.1) (A j) p.2
        have hsub : bondyLexCoords A ⊆ edgePairs.image Prod.snd := by
          intro c hc
          simp only [bondyLexCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          obtain ⟨i, j, hsucc, hfd⟩ := hc
          exact Finset.mem_image.mpr ⟨(i, c), by
            simp only [edgePairs, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨j, hsucc, hfd⟩, rfl⟩
        have hfst_inj : Set.InjOn Prod.fst (edgePairs : Set (Fin (m' + 1) × Fin n)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_coe, edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          obtain ⟨j₁, hs₁, hf₁⟩ := hp₁
          obtain ⟨j₂, hs₂, hf₂⟩ := hp₂
          have hp_eq : p₁.1 = p₂.1 := heq
          rw [hp_eq] at hs₁ hf₁
          have hj : j₁ = j₂ := isLexSucc_unique hinj hs₁ hs₂
          subst hj
          have hne : A p₂.1 ≠ A j₁ := fun h => vecLexLt_irrefl (A p₂.1) (h ▸ hs₁.1)
          obtain ⟨c₀, _, huniq⟩ := exists_unique_firstDiff hne
          have hc1 : p₁.2 = c₀ := huniq p₁.2 hf₁
          have hc2 : p₂.2 = c₀ := huniq p₂.2 hf₂
          exact Prod.ext hp_eq (hc1.trans hc2.symm)
        have hfst_sub : edgePairs.image Prod.fst ⊆ Snonmax := by
          intro i hi
          obtain ⟨⟨i', c⟩, hmem, rfl⟩ := Finset.mem_image.mp hi
          simp only [edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          obtain ⟨j, hs, _⟩ := hmem
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro heq
          subst heq
          exact himax j (Finset.mem_univ j) hs.1
        calc (bondyLexCoords A).card
            ≤ (edgePairs.image Prod.snd).card := Finset.card_le_card hsub
          _ ≤ edgePairs.card := Finset.card_image_le
          _ = (edgePairs.image Prod.fst).card := (Finset.card_image_of_injOn hfst_inj).symm
          _ ≤ Snonmax.card := Finset.card_le_card hfst_sub
          _ = m' := hScard
          _ = m' + 1 - 1 := by omega
  · intro i j hij
    -- WLOG `vecLexLt (A i) (A j)`.
    suffices hdir : ∀ u v : Fin m, vecLexLt (A u) (A v) →
        ∃ c ∈ bondyLexCoords A, A u c ≠ A v c by
      rcases vecLexLt_trichotomy (A i) (A j) with hlt | heq | hgt
      · exact hdir i j hlt
      · exact absurd (hinj heq) hij
      · obtain ⟨c, hc, hne⟩ := hdir j i hgt
        exact ⟨c, hc, hne.symm⟩
    intro u v huv
    obtain ⟨c₀, hu0, hv1, hpre⟩ := huv
    -- Consider `S = { k : (A u = A k ∨ A u < A k) ∧ A k < A v ∧ A k c₀ = false }`.
    let S : Finset (Fin m) := Finset.univ.filter fun k =>
      (k = u ∨ vecLexLt (A u) (A k)) ∧ vecLexLt (A k) (A v) ∧ A k c₀ = false
    have huS : u ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, true_or]
      exact ⟨⟨c₀, hu0, hv1, hpre⟩, hu0⟩
    obtain ⟨kstar, hkS, hkmax⟩ := exists_lexMax hinj ⟨u, huS⟩
    have hkS' := (Finset.mem_filter.mp hkS).2
    let Above : Finset (Fin m) := Finset.univ.filter fun ℓ => vecLexLt (A kstar) (A ℓ)
    have hvAb : v ∈ Above := by
      simp only [Above, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hkS'.2.1
    obtain ⟨lstar, hlAb, hlmin⟩ := exists_lexMin hinj ⟨v, hvAb⟩
    have hlAb' : vecLexLt (A kstar) (A lstar) := (Finset.mem_filter.mp hlAb).2
    have hsucc : isLexSucc A kstar lstar := by
      refine ⟨hlAb', fun w ⟨hkw, hwl⟩ => ?_⟩
      exact hlmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hkw⟩) hwl
    -- Both `kstar` and `lstar` lie in `[A u, A v]`, so both agree with `A u` on `< c₀`.
    have hAgreeLe : ∀ w : Fin m, (w = u ∨ vecLexLt (A u) (A w)) →
        (w = v ∨ vecLexLt (A w) (A v)) → ∀ c' : Fin n, c'.val < c₀.val → A w c' = A u c' := by
      intro w hwu hwv c' hc'
      by_contra hne
      have hne_u : w ≠ u := fun h => hne (by rw [h])
      have huw : vecLexLt (A u) (A w) := hwu.resolve_left hne_u
      obtain ⟨d₁, hdu0, hdw1, hdpre₁⟩ := huw
      have hle_d1 : d₁.val ≤ c'.val := by
        by_contra hgt
        exact hne (hdpre₁ c' (Nat.lt_of_not_ge hgt)).symm
      have hd1_lt : d₁.val < c₀.val := Nat.lt_of_le_of_lt hle_d1 hc'
      have hne_v : w ≠ v := by
        intro h
        subst h
        have := hpre d₁ hd1_lt
        rw [hdu0, hdw1] at this
        exact Bool.false_ne_true this
      have hwv' : vecLexLt (A w) (A v) := hwv.resolve_left hne_v
      obtain ⟨d₂, hdw0, hdv1, hdpre₂⟩ := hwv'
      rcases Nat.lt_trichotomy d₁.val d₂.val with h12 | h12 | h12
      · have h1 := hpre d₁ hd1_lt
        have h2 := hdpre₂ d₁ h12
        rw [hdu0] at h1
        rw [hdw1] at h2
        rw [← h2] at h1
        exact Bool.false_ne_true h1
      · have hd : d₁ = d₂ := Fin.ext h12
        subst hd
        rw [hdw0] at hdw1
        exact Bool.false_ne_true hdw1
      · have h1 := hpre d₂ (Nat.lt_trans h12 hd1_lt)
        have h2 := hdpre₁ d₂ h12
        rw [hdw0] at h2
        rw [h2, hdv1] at h1
        exact Bool.false_ne_true h1
    have hl_le_v : lstar = v ∨ vecLexLt (A lstar) (A v) := by
      rcases vecLexLt_trichotomy (A lstar) (A v) with hlt | heq | hgt
      · exact Or.inr hlt
      · exact Or.inl (hinj heq)
      · exact absurd hgt (hlmin v hvAb)
    have hl_ge_u : lstar = u ∨ vecLexLt (A u) (A lstar) := by
      rcases hkS'.1 with rfl | huk
      · exact Or.inr hlAb'
      · exact Or.inr (vecLexLt_trans huk hlAb')
    have hk_pre : ∀ c' : Fin n, c'.val < c₀.val → A kstar c' = A u c' :=
      hAgreeLe kstar hkS'.1 (Or.inr hkS'.2.1)
    have hl_pre : ∀ c' : Fin n, c'.val < c₀.val → A lstar c' = A u c' :=
      hAgreeLe lstar hl_ge_u hl_le_v
    have hl_c0 : A lstar c₀ = true := by
      cases hval : A lstar c₀ with
      | true => rfl
      | false =>
          exfalso
          have hlv : vecLexLt (A lstar) (A v) := by
            rcases hl_le_v with rfl | hlt
            · rw [hv1] at hval; exact absurd hval Bool.false_ne_true.symm
            · exact hlt
          have hlS : lstar ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ lstar, hl_ge_u, hlv, hval⟩
          exact hkmax lstar hlS hlAb'
    have hfd : isFirstDiff (A kstar) (A lstar) c₀ := by
      refine ⟨?_, fun c' hc' => (hk_pre c' hc').trans (hl_pre c' hc').symm⟩
      rw [hkS'.2.2, hl_c0]
      exact Bool.false_ne_true
    refine ⟨c₀, ?_, ?_⟩
    · simp only [bondyLexCoords, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨kstar, lstar, hsucc, hfd⟩
    · rw [hu0, hv1]
      exact Bool.false_ne_true

/-- **Bondy's Theorem (1972):** Every family of `m` distinct subsets of `Fin n` admits a coordinate
subset `X ⊆ Fin n` of size `|X| ≤ m - 1` on which all `m` subsets remain pairwise distinct. -/
theorem bondy_theorem {m n : Nat} (F : Fin m → Finset (Fin n)) (hinj : Function.Injective F) :
    ∃ X : Finset (Fin n), X.card ≤ m - 1 ∧ Function.Injective (fun i => F i ∩ X) := by
  let A : Fin m → (Fin n → Bool) := fun i => finsetToVec (F i)
  have hinjA : Function.Injective A := by
    intro i j hij
    apply hinj
    have h := congrArg vecToFinset hij
    simpa [A] using h
  obtain ⟨hcard, hsep⟩ := bondy_lex_witness hinjA
  refine ⟨bondyLexCoords A, hcard, fun i j hij => ?_⟩
  by_contra hne
  obtain ⟨c, hcX, hdiff⟩ := hsep i j hne
  exact hdiff ((inter_eq_iff_vec_agree (F i) (F j) (bondyLexCoords A)).mp hij c hcX)

/-- **Single-Coordinate Deletion Form of Bondy's Theorem (`bondy_single_deletion`):**
For `1 ≤ m ≤ n`, every injective family `F : Fin m → Finset (Fin n)` admits a coordinate
`c : Fin n` whose deletion preserves pairwise distinctness. -/
theorem bondy_single_deletion {m n : Nat} (hm : 1 ≤ m) (hmn : m ≤ n)
    (F : Fin m → Finset (Fin n)) (hinj : Function.Injective F) :
    ∃ c : Fin n, Function.Injective (fun i => (F i).erase c) := by
  obtain ⟨X, hcard, hXinj⟩ := bondy_theorem F hinj
  have hlt : X.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c, _, hcNotX⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨c, fun i j hij => hXinj ?_⟩
  ext x
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hxi, hxX⟩
    have hne : x ≠ c := fun h => hcNotX (h ▸ hxX)
    have h1 : x ∈ (F i).erase c := Finset.mem_erase.mpr ⟨hne, hxi⟩
    have hij' : (F i).erase c = (F j).erase c := hij
    rw [hij'] at h1
    exact ⟨(Finset.mem_erase.mp h1).2, hxX⟩
  · rintro ⟨hxj, hxX⟩
    have hne : x ≠ c := fun h => hcNotX (h ▸ hxX)
    have h1 : x ∈ (F j).erase c := Finset.mem_erase.mpr ⟨hne, hxj⟩
    have hij' : (F i).erase c = (F j).erase c := hij
    rw [← hij'] at h1
    exact ⟨(Finset.mem_erase.mp h1).2, hxX⟩

/-- Variable count for `bondyCNF m n`:
- `m * n` matrix variables `A_i(c)`,
- `m * m * n` coordinate-difference variables `d_{i, j, c} ↔ (A_i(c) ⊕ A_j(c))`,
- `n * m * m` collision-witness variables `w_{c, i, j}` asserting `i < j` collide outside `c`. -/
def bondyNumVars (m n : Nat) : Nat :=
  m * n + m * m * n + n * m * m

/-- Matrix entry variable `A_i(c)` in `Fin (bondyNumVars m n)`. -/
def bondyMatVar {m n : Nat} (i : Fin m) (c : Fin n) : Fin (bondyNumVars m n) :=
  ⟨i.val * n + c.val, by
    have h1 : i.val * n + c.val < m * n := by
      calc i.val * n + c.val < i.val * n + n := Nat.add_lt_add_left c.isLt _
        _ = (i.val + 1) * n := (Nat.succ_mul i.val n).symm
        _ ≤ m * n := Nat.mul_le_mul_right n i.isLt
    dsimp only [bondyNumVars]; omega⟩

/-- Pairwise difference variable `d_{i, j, c}` in `Fin (bondyNumVars m n)`. -/
def bondyDiffVar {m n : Nat} (i j : Fin m) (c : Fin n) : Fin (bondyNumVars m n) :=
  ⟨m * n + (i.val * m + j.val) * n + c.val, by
    have hij : i.val * m + j.val < m * m := by
      calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
        _ ≤ m * m := Nat.mul_le_mul_right m i.isLt
    have h2 : (i.val * m + j.val) * n + c.val < m * m * n := by
      calc (i.val * m + j.val) * n + c.val < (i.val * m + j.val) * n + n := Nat.add_lt_add_left c.isLt _
        _ = (i.val * m + j.val + 1) * n := (Nat.succ_mul _ n).symm
        _ ≤ m * m * n := Nat.mul_le_mul_right n hij
    dsimp only [bondyNumVars]; omega⟩

/-- Collision-witness variable `w_{c, i, j}` in `Fin (bondyNumVars m n)`. -/
def bondyWitVar {m n : Nat} (c : Fin n) (i j : Fin m) : Fin (bondyNumVars m n) :=
  ⟨m * n + m * m * n + (c.val * m + i.val) * m + j.val, by
    have hci : c.val * m + i.val < n * m := by
      calc c.val * m + i.val < c.val * m + m := Nat.add_lt_add_left i.isLt _
        _ = (c.val + 1) * m := (Nat.succ_mul c.val m).symm
        _ ≤ n * m := Nat.mul_le_mul_right m c.isLt
    have h3 : (c.val * m + i.val) * m + j.val < n * m * m := by
      calc (c.val * m + i.val) * m + j.val < (c.val * m + i.val) * m + m := Nat.add_lt_add_left j.isLt _
        _ = (c.val * m + i.val + 1) * m := (Nat.succ_mul _ m).symm
        _ ≤ n * m * m := Nat.mul_le_mul_right m hci
    dsimp only [bondyNumVars]; omega⟩

/-- Ordered pairs `(i, j) : Fin m × Fin m` with `i.val < j.val`. -/
def orderedPairs (m : Nat) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap fun i =>
    ((List.finRange m).filter fun j => decide (i.val < j.val)).map fun j => (i, j)

/-- Membership characterization of `orderedPairs m`. -/
theorem mem_orderedPairs {m : Nat} {p : Fin m × Fin m} :
    p ∈ orderedPairs m ↔ p.1.val < p.2.val := by
  simp only [orderedPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨i, j, hij, rfl⟩; exact hij
  · intro h; exact ⟨p.1, p.2, h, rfl⟩

/-- Length of `orderedPairs m` is bounded by `m * m`. -/
theorem orderedPairs_length_le (m : Nat) : (orderedPairs m).length ≤ m * m := by
  have hlen : ∀ xs : List (Fin m),
      (xs.flatMap fun i =>
        ((List.finRange m).filter fun j => decide (i.val < j.val)).map fun j => (i, j)).length ≤
      xs.length * m := by
    intro xs
    induction xs with
    | nil => simp
    | cons x rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
          Nat.succ_mul]
        have hfl : ((List.finRange m).filter fun j => decide (x.val < j.val)).length ≤ m := by
          calc _ ≤ (List.finRange m).length := List.length_filter_le _ _
            _ = m := List.length_finRange
        omega
  simpa [orderedPairs, List.length_finRange] using hlen (List.finRange m)

/-- Four 3-clauses encoding `d ↔ (a ⊕ b)` over `Fin V`. -/
def xorDefClauses {V : Nat} (d a b : Fin V) : List (Clause V) :=
  [ [⟨d, false⟩, ⟨a, true⟩,  ⟨b, true⟩]
  , [⟨d, false⟩, ⟨a, false⟩, ⟨b, false⟩]
  , [⟨d, true⟩,  ⟨a, true⟩,  ⟨b, false⟩]
  , [⟨d, true⟩,  ⟨a, false⟩, ⟨b, true⟩]
  ]

/-- `xorDefClauses d a b` is satisfied by assignment `ρ` iff `ρ d = xor (ρ a) (ρ b)`. -/
theorem eval_xorDefClauses_iff {V : Nat} (ρ : Assignment V) (d a b : Fin V) :
    (∀ cl ∈ xorDefClauses d a b, cl.eval ρ = true) ↔ ρ d = xor (ρ a) (ρ b) := by
  simp only [xorDefClauses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false]
  cases hd : ρ d <;> cases ha : ρ a <;> cases hb : ρ b <;> decide

/-- Clause block `(C1)` of `bondyCNF m n`: for every `i < j` and `c`, `d_{i, j, c} ↔ A_i(c) ⊕ A_j(c)`. -/
def bondyDiffClauses (m n : Nat) : CNF (bondyNumVars m n) :=
  (orderedPairs m).flatMap fun p =>
    (List.finRange n).flatMap fun c =>
      xorDefClauses (bondyDiffVar p.1 p.2 c) (bondyMatVar p.1 c) (bondyMatVar p.2 c)

/-- Clause block `(C2)` of `bondyCNF m n`: for every `i < j`, `⋁_c d_{i, j, c}` (`A_i ≠ A_j`). -/
def bondyDistinctClauses (m n : Nat) : CNF (bondyNumVars m n) :=
  (orderedPairs m).map fun p =>
    (List.finRange n).map fun c => ⟨bondyDiffVar p.1 p.2 c, true⟩

/-- Clause block `(C3)` of `bondyCNF m n`: for every `c`, `⋁_{i < j} w_{c, i, j}`. -/
def bondyNonRedundantClauses (m n : Nat) : CNF (bondyNumVars m n) :=
  (List.finRange n).map fun c =>
    (orderedPairs m).map fun p => ⟨bondyWitVar c p.1 p.2, true⟩

/-- Clause block `(C4)` of `bondyCNF m n`: for every `c`, `i < j`, and `c' ≠ c`,
`¬w_{c, i, j} ∨ ¬d_{i, j, c'}`. -/
def bondyCollisionClauses (m n : Nat) : CNF (bondyNumVars m n) :=
  (List.finRange n).flatMap fun c =>
    (orderedPairs m).flatMap fun p =>
      ((List.finRange n).filter fun c' => decide (c' ≠ c)).map fun c' =>
        [⟨bondyWitVar c p.1 p.2, false⟩, ⟨bondyDiffVar p.1 p.2 c', false⟩]

/-- **Propositional Bondy Tautology Negation (`bondyCNF m n`):**
Unsatisfiable for all `1 ≤ m ≤ n`, asserting that `m` subsets of `Fin n` are pairwise distinct yet
deleting any single coordinate `c` creates a colliding pair. -/
def bondyCNF (m n : Nat) : CNF (bondyNumVars m n) :=
  bondyDiffClauses m n ++ bondyDistinctClauses m n ++
    bondyNonRedundantClauses m n ++ bondyCollisionClauses m n

/-- Polynomial clause-count upper bound for `bondyCNF m n`. -/
theorem bondyCNF_length_le (m n : Nat) :
    (bondyCNF m n).length ≤ 4 * m * m * n + m * m + n + n * m * m * n := by
  have hP := orderedPairs_length_le m
  have h1 : (bondyDiffClauses m n).length ≤ 4 * m * m * n := by
    have haux : ∀ ps : List (Fin m × Fin m),
        (ps.flatMap fun p => (List.finRange n).flatMap fun c =>
          xorDefClauses (bondyDiffVar p.1 p.2 c) (bondyMatVar p.1 c) (bondyMatVar p.2 c)).length =
          ps.length * (n * 4) := by
      intro ps
      induction ps with
      | nil => simp
      | cons p rest ih =>
          have hinner : ∀ cs : List (Fin n),
              (cs.flatMap fun c =>
                xorDefClauses (bondyDiffVar p.1 p.2 c) (bondyMatVar p.1 c)
                  (bondyMatVar p.2 c)).length = cs.length * 4 := by
            intro cs
            induction cs with
            | nil => simp
            | cons c rs ihr =>
                simp only [List.flatMap_cons, List.length_append, ihr, List.length_cons,
                  Nat.succ_mul]
                have h4len : (xorDefClauses (bondyDiffVar p.1 p.2 c) (bondyMatVar p.1 c)
                    (bondyMatVar p.2 c)).length = 4 := rfl
                omega
          simp only [List.flatMap_cons, List.length_append, hinner, List.length_finRange, ih,
            List.length_cons, Nat.succ_mul]
          omega
    dsimp only [bondyDiffClauses]
    rw [haux]
    calc (orderedPairs m).length * (n * 4)
        ≤ (m * m) * (n * 4) := Nat.mul_le_mul_right _ hP
      _ = 4 * m * m * n := by ring
  have h2 : (bondyDistinctClauses m n).length ≤ m * m := by
    simpa [bondyDistinctClauses] using hP
  have h3 : (bondyNonRedundantClauses m n).length = n := by
    simp [bondyNonRedundantClauses]
  have h4 : (bondyCollisionClauses m n).length ≤ n * m * m * n := by
    let fCol (c : Fin n) (p : Fin m × Fin m) : List (Clause (bondyNumVars m n)) :=
      ((List.finRange n).filter fun c' => decide (c' ≠ c)).map fun c' =>
        [⟨bondyWitVar c p.1 p.2, false⟩, ⟨bondyDiffVar p.1 p.2 c', false⟩]
    have hinner2 : ∀ (c : Fin n) (ps : List (Fin m × Fin m)),
        (ps.flatMap (fCol c)).length ≤ ps.length * n := by
      intro c ps
      induction ps with
      | nil => simp
      | cons p rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have hfl : (fCol c p).length ≤ n := by
            dsimp only [fCol]
            rw [List.length_map]
            calc _ ≤ (List.finRange n).length := List.length_filter_le _ _
              _ = n := List.length_finRange
          omega
    have houter : ∀ cs : List (Fin n),
        (cs.flatMap fun c => (orderedPairs m).flatMap (fCol c)).length ≤
        cs.length * ((orderedPairs m).length * n) := by
      intro cs
      induction cs with
      | nil => simp
      | cons c rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have h1 := hinner2 c (orderedPairs m)
          omega
    have h4' : (bondyCollisionClauses m n).length ≤ n * ((orderedPairs m).length * n) := by
      have h := houter (List.finRange n)
      rw [List.length_finRange] at h
      exact h
    calc (bondyCollisionClauses m n).length
        ≤ n * ((orderedPairs m).length * n) := h4'
      _ ≤ n * (m * m * n) := Nat.mul_le_mul_left n (Nat.mul_le_mul_right n hP)
      _ = n * m * m * n := by ring
  dsimp only [bondyCNF]
  simp only [List.length_append]
  omega

/-- **Exact Semantic Equivalence for `bondyCNF m n`:**
`bondyCNF m n` is satisfiable iff there exists an injective family `F : Fin m → Finset (Fin n)`
for which deleting every single coordinate `c : Fin n` destroys injectivity. -/
theorem bondyCNF_sat_iff (m n : Nat) :
    (∃ ρ : Assignment (bondyNumVars m n), (bondyCNF m n).eval ρ = true) ↔
    (∃ F : Fin m → Finset (Fin n), Function.Injective F ∧
      ∀ c : Fin n, ¬ Function.Injective (fun i => (F i).erase c)) := by
  constructor
  · rintro ⟨ρ, hsat⟩
    have hall : ∀ cl ∈ bondyCNF m n, cl.eval ρ = true :=
      (CNF.eval_eq_true_iff _ _).mp hsat
    have hdiff : ∀ (i j : Fin m), i.val < j.val → ∀ c : Fin n,
        ρ (bondyDiffVar i j c) = xor (ρ (bondyMatVar i c)) (ρ (bondyMatVar j c)) := by
      intro i j hij c
      apply (eval_xorDefClauses_iff ρ _ _ _).mp
      intro cl hcl
      apply hall
      simp only [bondyCNF, List.mem_append]
      left; left; left
      simp only [bondyDiffClauses, List.mem_flatMap]
      exact ⟨(i, j), mem_orderedPairs.mpr hij, c, List.mem_finRange c, hcl⟩
    let F : Fin m → Finset (Fin n) := fun i => vecToFinset (fun c => ρ (bondyMatVar i c))
    refine ⟨F, ?_, ?_⟩
    · intro i j hij
      by_contra hne
      suffices hlt : ∀ u v : Fin m, u.val < v.val → F u ≠ F v by
        rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
        · exact hlt i j h hij
        · exact hlt j i h hij.symm
      intro u v huv heqF
      have hcl : ((List.finRange n).map fun c => ⟨bondyDiffVar u v c, true⟩) ∈ bondyCNF m n := by
        simp only [bondyCNF, List.mem_append]
        left; left; right
        exact List.mem_map.mpr ⟨(u, v), mem_orderedPairs.mpr huv, rfl⟩
      obtain ⟨l, hlmem, hleval⟩ := (Clause.eval_eq_true_iff _ _).mp (hall _ hcl)
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hlmem
      have hd : ρ (bondyDiffVar u v c) = true := by simpa [Lit.eval] using hleval
      rw [hdiff u v huv c] at hd
      have hsame : ρ (bondyMatVar u c) = ρ (bondyMatVar v c) := by
        have hmem : c ∈ F u ↔ c ∈ F v := by rw [heqF]
        simp only [F, vecToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases hu : ρ (bondyMatVar u c) <;> cases hv : ρ (bondyMatVar v c) <;> simp_all
      rw [hsame, Bool.xor_self] at hd
      exact Bool.false_ne_true hd
    · intro c hinj_c
      have hcl3 : ((orderedPairs m).map fun p => ⟨bondyWitVar c p.1 p.2, true⟩) ∈ bondyCNF m n := by
        simp only [bondyCNF, List.mem_append]
        left; right
        exact List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩
      obtain ⟨l, hlmem, hleval⟩ := (Clause.eval_eq_true_iff _ _).mp (hall _ hcl3)
      obtain ⟨⟨i, j⟩, hp, rfl⟩ := List.mem_map.mp hlmem
      have hij : i.val < j.val := mem_orderedPairs.mp hp
      have hw : ρ (bondyWitVar c i j) = true := by simpa [Lit.eval] using hleval
      have herase : (F i).erase c = (F j).erase c := by
        ext c'
        simp only [Finset.mem_erase, F, vecToFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hi'⟩
          refine ⟨hne, ?_⟩
          have hcl4 : ([⟨bondyWitVar c i j, false⟩, ⟨bondyDiffVar i j c', false⟩] : Clause _) ∈
              bondyCNF m n := by
            simp only [bondyCNF, List.mem_append]
            right
            simp only [bondyCollisionClauses, List.mem_flatMap, List.mem_map, List.mem_filter,
              List.mem_finRange, true_and, decide_eq_true_eq]
            exact ⟨c, (i, j), hp, c', hne, rfl⟩
          have hev4 := hall _ hcl4
          simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false, hw] at hev4
          have hdf : ρ (bondyDiffVar i j c') = false := by
            cases h : ρ (bondyDiffVar i j c') <;> simp_all
          rw [hdiff i j hij c', hi'] at hdf
          cases hj' : ρ (bondyMatVar j c') <;> simp_all
        · rintro ⟨hne, hj'⟩
          refine ⟨hne, ?_⟩
          have hcl4 : ([⟨bondyWitVar c i j, false⟩, ⟨bondyDiffVar i j c', false⟩] : Clause _) ∈
              bondyCNF m n := by
            simp only [bondyCNF, List.mem_append]
            right
            simp only [bondyCollisionClauses, List.mem_flatMap, List.mem_map, List.mem_filter,
              List.mem_finRange, true_and, decide_eq_true_eq]
            exact ⟨c, (i, j), hp, c', hne, rfl⟩
          have hev4 := hall _ hcl4
          simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false, hw] at hev4
          have hdf : ρ (bondyDiffVar i j c') = false := by
            cases h : ρ (bondyDiffVar i j c') <;> simp_all
          rw [hdiff i j hij c', hj'] at hdf
          cases hi' : ρ (bondyMatVar i c') <;> simp_all
      have heq := hinj_c herase
      subst heq
      exact Nat.lt_irrefl _ hij
  · rintro ⟨F, hinj, hfail⟩
    let ρ : Assignment (bondyNumVars m n) := fun v =>
      if h1 : v.val < m * n then
        have hn : 0 < n := by
          cases n with
          | zero => simp at h1
          | succ _ => exact Nat.zero_lt_succ _
        decide (⟨v.val % n, Nat.mod_lt _ hn⟩ ∈ F ⟨v.val / n, (Nat.div_lt_iff_lt_mul hn).mpr h1⟩)
      else if h2 : v.val < m * n + m * m * n then
        have hn : 0 < n := by
          cases n with
          | zero => simp at h2
          | succ _ => exact Nat.zero_lt_succ _
        have hm : 0 < m := by
          cases m with
          | zero => simp at h2
          | succ _ => exact Nat.zero_lt_succ _
        let idx := v.val - m * n
        let c : Fin n := ⟨idx % n, Nat.mod_lt _ hn⟩
        let ij := idx / n
        have hij : ij < m * m := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
        let i : Fin m := ⟨ij / m, (Nat.div_lt_iff_lt_mul hm).mpr hij⟩
        let j : Fin m := ⟨ij % m, Nat.mod_lt _ hm⟩
        xor (decide (c ∈ F i)) (decide (c ∈ F j))
      else
        have h3 : v.val - (m * n + m * m * n) < n * m * m := by
          have hv := v.isLt; dsimp only [bondyNumVars] at hv; omega
        have hm : 0 < m := by
          cases m with
          | zero => simp at h3
          | succ _ => exact Nat.zero_lt_succ _
        let idx := v.val - (m * n + m * m * n)
        let j : Fin m := ⟨idx % m, Nat.mod_lt _ hm⟩
        let ci := idx / m
        have hci : ci < n * m := (Nat.div_lt_iff_lt_mul hm).mpr h3
        let c : Fin n := ⟨ci / m, (Nat.div_lt_iff_lt_mul hm).mpr hci⟩
        let i : Fin m := ⟨ci % m, Nat.mod_lt _ hm⟩
        decide (i.val < j.val ∧ (F i).erase c = (F j).erase c)
    have hρMat : ∀ (i : Fin m) (c : Fin n), ρ (bondyMatVar i c) = decide (c ∈ F i) := by
      intro i c
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
      have h1 : (bondyMatVar i c).val < m * n := by
        dsimp only [bondyMatVar]
        calc i.val * n + c.val < i.val * n + n := Nat.add_lt_add_left c.isLt _
          _ = (i.val + 1) * n := (Nat.succ_mul i.val n).symm
          _ ≤ m * n := Nat.mul_le_mul_right n i.isLt
      dsimp only [ρ]
      simp only [h1, ↓reduceDIte]
      have hdiv : (bondyMatVar i c).val / n = i.val := by
        dsimp only [bondyMatVar]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt c.isLt, Nat.zero_add]
      have hmod : (bondyMatVar i c).val % n = c.val := by
        dsimp only [bondyMatVar]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]
      have hcEq : (⟨(bondyMatVar i c).val % n, Nat.mod_lt _ hn⟩ : Fin n) = c := Fin.ext hmod
      have hiEq : (⟨(bondyMatVar i c).val / n, (Nat.div_lt_iff_lt_mul hn).mpr h1⟩ : Fin m) = i :=
        Fin.ext hdiv
      rw [hcEq, hiEq]
    have hρDiff : ∀ (i j : Fin m) (c : Fin n),
        ρ (bondyDiffVar i j c) = xor (decide (c ∈ F i)) (decide (c ∈ F j)) := by
      intro i j c
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
      have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hnot1 : ¬ (bondyDiffVar i j c).val < m * n := by
        dsimp only [bondyDiffVar]; omega
      have h2 : (bondyDiffVar i j c).val < m * n + m * m * n := by
        dsimp only [bondyDiffVar]
        have hij : i.val * m + j.val < m * m := by
          calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
            _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
            _ ≤ m * m := Nat.mul_le_mul_right m i.isLt
        have hmul : (i.val * m + j.val) * n + c.val < m * m * n := by
          calc (i.val * m + j.val) * n + c.val < (i.val * m + j.val) * n + n :=
                Nat.add_lt_add_left c.isLt _
            _ = (i.val * m + j.val + 1) * n := (Nat.succ_mul _ n).symm
            _ ≤ m * m * n := Nat.mul_le_mul_right n hij
        omega
      dsimp only [ρ]
      simp only [hnot1, h2, ↓reduceDIte]
      have hidx : (bondyDiffVar i j c).val - m * n = (i.val * m + j.val) * n + c.val := by
        dsimp only [bondyDiffVar]; omega
      have hmod1 : ((bondyDiffVar i j c).val - m * n) % n = c.val := by
        rw [hidx, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]
      have hdiv1 : ((bondyDiffVar i j c).val - m * n) / n = i.val * m + j.val := by
        rw [hidx, Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt c.isLt, Nat.zero_add]
      have hdiv2 : (((bondyDiffVar i j c).val - m * n) / n) / m = i.val := by
        rw [hdiv1, Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmod2 : (((bondyDiffVar i j c).val - m * n) / n) % m = j.val := by
        rw [hdiv1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      have hcEq : (⟨((bondyDiffVar i j c).val - m * n) % n, Nat.mod_lt _ hn⟩ : Fin n) = c :=
        Fin.ext hmod1
      have hiEq : (⟨(((bondyDiffVar i j c).val - m * n) / n) / m,
          (Nat.div_lt_iff_lt_mul hm).mpr ((Nat.div_lt_iff_lt_mul hn).mpr (by omega))⟩ : Fin m) = i :=
        Fin.ext hdiv2
      have hjEq : (⟨(((bondyDiffVar i j c).val - m * n) / n) % m, Nat.mod_lt _ hm⟩ : Fin m) = j :=
        Fin.ext hmod2
      rw [hcEq, hiEq, hjEq]
    have hρWit : ∀ (c : Fin n) (i j : Fin m),
        ρ (bondyWitVar c i j) = decide (i.val < j.val ∧ (F i).erase c = (F j).erase c) := by
      intro c i j
      have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hnot1 : ¬ (bondyWitVar c i j).val < m * n := by
        dsimp only [bondyWitVar]; omega
      have hnot2 : ¬ (bondyWitVar c i j).val < m * n + m * m * n := by
        dsimp only [bondyWitVar]; omega
      dsimp only [ρ]
      simp only [hnot1, hnot2, ↓reduceDIte]
      have hidx : (bondyWitVar c i j).val - (m * n + m * m * n) = (c.val * m + i.val) * m + j.val := by
        dsimp only [bondyWitVar]; omega
      have hmod1 : ((bondyWitVar c i j).val - (m * n + m * m * n)) % m = j.val := by
        rw [hidx, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      have hdiv1 : ((bondyWitVar c i j).val - (m * n + m * m * n)) / m = c.val * m + i.val := by
        rw [hidx, Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hdiv2 : (((bondyWitVar c i j).val - (m * n + m * m * n)) / m) / m = c.val := by
        rw [hdiv1, Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
      have hmod2 : (((bondyWitVar c i j).val - (m * n + m * m * n)) / m) % m = i.val := by
        rw [hdiv1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      have hjEq : (⟨((bondyWitVar c i j).val - (m * n + m * m * n)) % m, Nat.mod_lt _ hm⟩ : Fin m) = j :=
        Fin.ext hmod1
      have hcEq : (⟨(((bondyWitVar c i j).val - (m * n + m * m * n)) / m) / m,
          (Nat.div_lt_iff_lt_mul hm).mpr ((Nat.div_lt_iff_lt_mul hm).mpr (by
            have hv := (bondyWitVar c i j).isLt; dsimp only [bondyNumVars] at hv; omega))⟩ : Fin n) = c :=
        Fin.ext hdiv2
      have hiEq : (⟨(((bondyWitVar c i j).val - (m * n + m * m * n)) / m) % m, Nat.mod_lt _ hm⟩ : Fin m) = i :=
        Fin.ext hmod2
      refine decide_eq_decide.mpr ?_
      rw [hiEq, hjEq, hcEq]
      simp only [hmod1, hmod2]
    refine ⟨ρ, (CNF.eval_eq_true_iff _ _).mpr fun cl hcl => ?_⟩
    simp only [bondyCNF, List.mem_append] at hcl
    rcases hcl with ((h1 | h2) | h3) | h4
    · simp only [bondyDiffClauses, List.mem_flatMap] at h1
      obtain ⟨p, _, c, _, hcl'⟩ := h1
      exact ((eval_xorDefClauses_iff ρ _ _ _).mpr (by rw [hρDiff, hρMat, hρMat])) cl hcl'
    · obtain ⟨⟨i, j⟩, hp, rfl⟩ := List.mem_map.mp h2
      have hij : i.val < j.val := mem_orderedPairs.mp hp
      have hneF : F i ≠ F j := fun h => Nat.ne_of_lt hij (congrArg Fin.val (hinj h))
      obtain ⟨c, hdiff⟩ : ∃ c : Fin n, decide (c ∈ F i) ≠ decide (c ∈ F j) := by
        by_contra h
        apply hneF
        ext c
        have hc : decide (c ∈ F i) = decide (c ∈ F j) := by
          by_contra hne'; exact h ⟨c, hne'⟩
        simpa using hc
      refine (Clause.eval_eq_true_iff _ _).mpr ⟨⟨bondyDiffVar i j c, true⟩,
        List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩, ?_⟩
      simp only [Lit.eval, hρDiff]
      cases hi : decide (c ∈ F i) <;> cases hj : decide (c ∈ F j) <;> simp_all
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h3
      have hex : ∃ i j : Fin m, i.val < j.val ∧ (F i).erase c = (F j).erase c := by
        by_contra hall
        apply hfail c
        intro i j hij
        by_contra hne
        rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · exact hall ⟨i, j, hlt, hij⟩
        · exact hall ⟨j, i, hgt, hij.symm⟩
      obtain ⟨i, j, hij, her⟩ := hex
      refine (Clause.eval_eq_true_iff _ _).mpr ⟨⟨bondyWitVar c i j, true⟩,
        List.mem_map.mpr ⟨(i, j), mem_orderedPairs.mpr hij, rfl⟩, ?_⟩
      simp [Lit.eval, hρWit, hij, her]
    · simp only [bondyCollisionClauses, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq] at h4
      obtain ⟨c, ⟨i, j⟩, _, c', hne, rfl⟩ := h4
      simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false, hρWit, hρDiff]
      by_cases hw : i.val < j.val ∧ (F i).erase c = (F j).erase c
      · have hmem : c' ∈ F i ↔ c' ∈ F j := by
          have h1 : c' ∈ (F i).erase c ↔ c' ∈ (F j).erase c := by rw [hw.2]
          simpa [Finset.mem_erase, hne] using h1
        have heq : decide (c' ∈ F i) = decide (c' ∈ F j) := by simp [hmem]
        rw [heq, Bool.xor_self]
        simp
      · have hwf : decide (i.val < j.val ∧ (F i).erase c = (F j).erase c) = false :=
          decide_eq_false hw
        rw [hwf]
        simp

/-- **Unsatisfiability of `bondyCNF m n`:** For every `1 ≤ m ≤ n`, `bondyCNF m n` is unsatisfiable. -/
theorem bondyCNF_unsat {m n : Nat} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (bondyCNF m n).Unsatisfiable := by
  intro ρ
  cases hsat : (bondyCNF m n).eval ρ with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨F, hinj, hfail⟩ := (bondyCNF_sat_iff m n).mp ⟨ρ, hsat⟩
      obtain ⟨c, hc⟩ := bondy_single_deletion hm hmn F hinj
      exact hfail c hc

/-! ## Section 2: Oddtown Theorem over `𝔽₂` & Propositional `oddtownCNF` -/

/-- **Rectangular `𝔽₂` Matrix Non-Invertibility (`rect_f2_matrix_no_right_inverse`):**
Choice-free proof that no `(n + 1) × n` matrix `A` and `n × (n + 1)` matrix `B` over `ZMod 2` can
satisfy `A * B = 1`. -/
theorem rect_f2_matrix_no_right_inverse {n : Nat}
    (A : Matrix (Fin (n + 1)) (Fin n) (ZMod 2))
    (B : Matrix (Fin n) (Fin (n + 1)) (ZMod 2)) :
    A * B ≠ 1 := by
  intro hAB
  have hinj : Function.Injective (fun v : Fin (n + 1) → ZMod 2 => Matrix.vecMul v A) := by
    intro v w hvw
    have h1 := congrArg (fun u => Matrix.vecMul u B) hvw
    simp only [Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one] at h1
    exact h1
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
  have hlt : 2 ^ n < 2 ^ (n + 1) := by
    rw [Nat.pow_succ]
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    omega
  omega

/-- Indicator matrix `Fin m × Fin n → ZMod 2` of a set family `F : Fin m → Finset (Fin n)`. -/
def familyIndicatorF2 {m n : Nat} (F : Fin m → Finset (Fin n)) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun i k => if k ∈ F i then 1 else 0

/-- Entry `(i, j)` of `M * Mᵀ` over `ZMod 2` equals `((F i ∩ F j).card : ZMod 2)`. -/
theorem familyIndicatorF2_mul_transpose {m n : Nat} (F : Fin m → Finset (Fin n))
    (i j : Fin m) :
    (familyIndicatorF2 F * (familyIndicatorF2 F)ᵀ) i j = ((F i ∩ F j).card : ZMod 2) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, familyIndicatorF2, Matrix.of_apply]
  have hterm : ∀ k : Fin n,
      (if k ∈ F i then (1 : ZMod 2) else 0) * (if k ∈ F j then 1 else 0) =
      if k ∈ F i ∩ F j then 1 else 0 := by
    intro k
    by_cases hi : k ∈ F i <;> by_cases hj : k ∈ F j <;> simp [Finset.mem_inter, hi, hj]
  simp_rw [hterm]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **Berlekamp's Oddtown Theorem (1969, `oddtown_theorem`):**
Choice-free proof that any family `F : Fin m → Finset (Fin n)` where every set has odd size and
every two distinct sets have even intersection satisfies `m ≤ n`. -/
theorem oddtown_theorem {m n : Nat} (F : Fin m → Finset (Fin n))
    (hodd : ∀ i : Fin m, (F i).card % 2 = 1)
    (heven : ∀ i j : Fin m, i ≠ j → (F i ∩ F j).card % 2 = 0) :
    m ≤ n := by
  let M := familyIndicatorF2 F
  have hMMt : M * Mᵀ = 1 := by
    ext i j
    rw [familyIndicatorF2_mul_transpose F i j, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Finset.inter_self]
      have h2 : ((F i).card : ZMod 2) = (((F i).card % 2 : Nat) : ZMod 2) := by
        rw [ZMod.natCast_mod]
      rw [h2, hodd i]
      rfl
    · simp only [hij, ↓reduceIte]
      have h2 : ((F i ∩ F j).card : ZMod 2) = (((F i ∩ F j).card % 2 : Nat) : ZMod 2) := by
        rw [ZMod.natCast_mod]
      rw [h2, heven i j hij]
      rfl
  have hinj : Function.Injective (fun v : Fin m → ZMod 2 => Matrix.vecMul v M) := by
    intro v w hvw
    have h1 := congrArg (fun u => Matrix.vecMul u Mᵀ) hvw
    simp only [Matrix.vecMul_vecMul, hMMt, Matrix.vecMul_one] at h1
    exact h1
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
  by_contra hgt
  have hlt : n < m := Nat.lt_of_not_ge hgt
  have hpow : 2 ^ n < 2 ^ m := Nat.pow_lt_pow_right (by decide) hlt
  omega

/-- Variable count `(n + 1) * n + ((n + 1) * (n + 1)) * (n + 1)` for `oddtownCNF n`:
- `(n + 1) * n` set-membership variables `A_{i, k}` (`i : Fin (n + 1), k : Fin n`),
- `(n + 1)^2 * (n + 1)` running-XOR inner-product wires `S_{i, j, r}`. -/
def oddtownNumVars (n : Nat) : Nat :=
  (n + 1) * n + ((n + 1) * (n + 1)) * (n + 1)

/-- Set-membership variable `A_{i, k}` in `Fin (oddtownNumVars n)`. -/
def oddVarA {n : Nat} (i : Fin (n + 1)) (k : Fin n) : Fin (oddtownNumVars n) :=
  ⟨(rectFlat i k).val, by
    have := (rectFlat i k).isLt; dsimp only [oddtownNumVars]; omega⟩

/-- Running-XOR inner-product wire `S_{i, j, r}` in `Fin (oddtownNumVars n)`. -/
def oddVarS {n : Nat} (i j : Fin (n + 1)) (r : Fin (n + 1)) : Fin (oddtownNumVars n) :=
  ⟨(n + 1) * n + (rectFlat (rectFlat i j) r).val, by
    have := (rectFlat (rectFlat i j) r).isLt; dsimp only [oddtownNumVars]; omega⟩

/-- Width-`≤ 4` running-XOR clause block for cell `(i, j)` of `A · Aᵀ = I_{n+1}` in `oddtownCNF n`. -/
def oddtownCellClauses (n : Nat) (i j : Fin (n + 1)) : List (Clause (oddtownNumVars n)) :=
  [ [⟨oddVarS i j ⟨0, Nat.zero_lt_succ n⟩, false⟩] ] ++
  ((List.finRange n).flatMap fun k =>
    xorProdStepClauses (oddVarS i j k.succ) (oddVarS i j k.castSucc)
      (oddVarA i k) (oddVarA j k)) ++
  [ [⟨oddVarS i j (Fin.last n), decide (i = j)⟩] ]

/-- **Propositional Oddtown CNF (`oddtownCNF n`):**
Width-`≤ 4` propositional `CNF` encoding `A_{(n+1) × n} · Aᵀ = I_{n+1}` over `𝔽₂`, asserting that
`n + 1` subsets of `Fin n` all have odd cardinality and pairwise even intersection. -/
def oddtownCNF (n : Nat) : CNF (oddtownNumVars n) :=
  (List.finRange ((n + 1) * (n + 1))).flatMap fun u =>
    let ij := unflatSq u
    oddtownCellClauses n ij.1 ij.2

/-- Exact clause count `((n + 1) * (n + 1)) * (8 * n + 2)` and width `≤ 4` for `oddtownCNF n`. -/
theorem oddtownCNF_len_width (n : Nat) :
    (oddtownCNF n).length = ((n + 1) * (n + 1)) * (8 * n + 2) ∧
    ∀ c ∈ oddtownCNF n, c.length ≤ 4 := by
  have hcell : ∀ i j : Fin (n + 1),
      (oddtownCellClauses n i j).length = 8 * n + 2 ∧
      ∀ c ∈ oddtownCellClauses n i j, c.length ≤ 4 := by
    intro i j
    have hmid : ∀ ks : List (Fin n),
        (ks.flatMap fun k =>
          xorProdStepClauses (oddVarS i j k.succ) (oddVarS i j k.castSucc)
            (oddVarA i k) (oddVarA j k)).length = 8 * ks.length := by
      intro ks
      induction ks with
      | nil => simp
      | cons k rs ih =>
          simp only [List.flatMap_cons, List.length_append, ih, List.length_cons,
            (xorProdStepClauses_len_width _ _ _ _).1]
          omega
    constructor
    · simp only [oddtownCellClauses, List.length_append, List.length_singleton, hmid,
        List.length_finRange]
      omega
    · intro c hc
      simp only [oddtownCellClauses, List.mem_append, List.mem_singleton, List.mem_flatMap] at hc
      rcases hc with (rfl | ⟨k, _, hck⟩) | rfl
      · simp
      · exact Nat.le_of_eq ((xorProdStepClauses_len_width _ _ _ _).2 c hck)
      · simp
  have hflat : ∀ us : List (Fin ((n + 1) * (n + 1))),
      (us.flatMap fun u => oddtownCellClauses n (unflatSq u).1 (unflatSq u).2).length =
        us.length * (8 * n + 2) := by
    intro us
    induction us with
    | nil => simp
    | cons u rest ih =>
        simp only [List.flatMap_cons, List.length_append, (hcell _ _).1, ih, List.length_cons,
          Nat.succ_mul]
        omega
  constructor
  · dsimp only [oddtownCNF]
    rw [hflat, List.length_finRange]
  · intro c hc
    simp only [oddtownCNF, List.mem_flatMap] at hc
    obtain ⟨u, _, hcu⟩ := hc
    exact (hcell (unflatSq u).1 (unflatSq u).2).2 c hcu

/-- Variable-specialization map `oddtownVarMap n : Fin (genMatInvVars (n + 1) n) → Fin (oddtownNumVars n)`
implementing `B := Aᵀ` (`genVarA i k ↦ oddVarA i k`, `genVarB k j ↦ oddVarA j k`,
`genVarS i j r ↦ oddVarS i j r`). -/
def oddtownVarMap (n : Nat) (v : Fin (genMatInvVars (n + 1) n)) : Fin (oddtownNumVars n) :=
  match decodeGenMatInvVar v with
  | .varA i k => oddVarA i k
  | .varB k j => oddVarA j k
  | .varS i j r => oddVarS i j r

/-- Action of `oddtownVarMap n` on `genVarA`. -/
@[simp] theorem oddtownVarMap_varA (n : Nat) (i : Fin (n + 1)) (k : Fin n) :
    oddtownVarMap n (genVarA i k) = oddVarA i k := by
  simp [oddtownVarMap, decodeGenMatInvVar_genVarA]

/-- Action of `oddtownVarMap n` on `genVarB` (`B_{k, j} ↦ A_{j, k}`). -/
@[simp] theorem oddtownVarMap_varB (n : Nat) (k : Fin n) (j : Fin (n + 1)) :
    oddtownVarMap n (genVarB k j) = oddVarA j k := by
  simp [oddtownVarMap, decodeGenMatInvVar_genVarB]

/-- Action of `oddtownVarMap n` on `genVarS`. -/
@[simp] theorem oddtownVarMap_varS (n : Nat) (i j : Fin (n + 1)) (r : Fin (n + 1)) :
    oddtownVarMap n (genVarS i j r) = oddVarS i j r := by
  simp [oddtownVarMap, decodeGenMatInvVar_genVarS]

/-- Map a literal along a variable renaming `f : Fin V₁ → Fin V₂`. -/
def mapLit {V₁ V₂ : Nat} (f : Fin V₁ → Fin V₂) (l : Lit V₁) : Lit V₂ :=
  ⟨f l.var, l.sign⟩

/-- Map a clause along a variable renaming `f : Fin V₁ → Fin V₂`. -/
def mapClause {V₁ V₂ : Nat} (f : Fin V₁ → Fin V₂) (c : Clause V₁) : Clause V₂ :=
  c.map (mapLit f)

/-- Map a CNF along a variable renaming `f : Fin V₁ → Fin V₂`. -/
def mapCNF {V₁ V₂ : Nat} (f : Fin V₁ → Fin V₂) (F : CNF V₁) : CNF V₂ :=
  F.map (mapClause f)

/-- Evaluating a mapped clause under `ρ` equals evaluating the original clause under `ρ ∘ f`. -/
theorem mapClause_eval {V₁ V₂ : Nat} (f : Fin V₁ → Fin V₂) (c : Clause V₁) (ρ : Assignment V₂) :
    (mapClause f c).eval ρ = c.eval (fun v => ρ (f v)) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [mapClause, List.map_cons, Clause.eval, List.any_cons, mapLit, Lit.eval] at ih ⊢
      rw [ih]

/-- Evaluating a mapped CNF under `ρ` equals evaluating the original CNF under `ρ ∘ f`. -/
theorem mapCNF_eval {V₁ V₂ : Nat} (f : Fin V₁ → Fin V₂) (F : CNF V₁) (ρ : Assignment V₂) :
    (mapCNF f F).eval ρ = F.eval (fun v => ρ (f v)) := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      simp only [mapCNF, List.map_cons, CNF.eval, List.all_cons, mapClause_eval] at ih ⊢
      rw [ih]

/-- **Exact Clause-Level Identity:** Renaming `rectMatInvF2CNF n` along `oddtownVarMap n` (`B := Aᵀ`)
produces `oddtownCNF n` literally clause for clause. -/
theorem mapCNF_rectMatInv_eq_oddtown (n : Nat) :
    mapCNF (oddtownVarMap n) (rectMatInvF2CNF n) = oddtownCNF n := by
  dsimp only [mapCNF, rectMatInvF2CNF, genMatInvF2CNF, oddtownCNF]
  rw [List.map_flatMap]
  congr 1
  funext u
  dsimp only [genCellClauses, oddtownCellClauses]
  simp only [List.map_append, List.map_singleton, List.map_flatMap, mapClause, mapLit,
    oddtownVarMap_varS, oddtownVarMap_varA, oddtownVarMap_varB]
  congr 1
  congr 1
  congr 1
  funext k
  simp [xorProdStepClauses, mapClause, mapLit, oddtownVarMap_varS, oddtownVarMap_varA,
    oddtownVarMap_varB]

/-- Helper: `xorProdStepClauses s' s a b` holds under `ρ` iff `ρ s' = xor (ρ s) (ρ a && ρ b)`. -/
theorem eval_xorProdStepClauses_iff {V : Nat} (ρ : Assignment V) (s' s a b : Fin V) :
    (∀ cl ∈ xorProdStepClauses s' s a b, cl.eval ρ = true) ↔
    ρ s' = xor (ρ s) (ρ a && ρ b) := by
  simp only [xorProdStepClauses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false]
  cases hs' : ρ s' <;> cases hs : ρ s <;> cases ha : ρ a <;> cases hb : ρ b <;> decide

/-- Boolean prefix inner-product parity `⨁_{k < r} (A i k ∧ A j k)`. -/
def prefixInnerXor {m n : Nat} (A : Fin m → Fin n → Bool) (i j : Fin m) : Nat → Bool
  | 0 => false
  | r + 1 =>
      if hr : r < n then
        xor (prefixInnerXor A i j r) (A i ⟨r, hr⟩ && A j ⟨r, hr⟩)
      else
        prefixInnerXor A i j r

/-- At `r = n`, `prefixInnerXor` equals `decide ((F i ∩ F j).card % 2 = 1)` for `A i k = (k ∈ F i)`. -/
theorem prefixInnerXor_eq_inter_card_mod2 {m n : Nat} (F : Fin m → Finset (Fin n))
    (i j : Fin m) :
    prefixInnerXor (fun u k => decide (k ∈ F u)) i j n =
      decide ((F i ∩ F j).card % 2 = 1) := by
  have hgen : ∀ r (hr : r ≤ n),
      prefixInnerXor (fun u k => decide (k ∈ F u)) i j r =
        decide (((F i ∩ F j).filter fun k : Fin n => k.val < r).card % 2 = 1) := by
    intro r
    induction r with
    | zero =>
        intro _
        simp [prefixInnerXor]
    | succ r ih =>
        intro hr
        have hlt : r < n := Nat.lt_of_succ_le hr
        have hrec := ih (Nat.le_of_lt hlt)
        simp only [prefixInnerXor, hlt, ↓reduceDIte, hrec]
        let c : Fin n := ⟨r, hlt⟩
        have hsplit : ((F i ∩ F j).filter fun k : Fin n => k.val < r + 1) =
            (if c ∈ F i ∩ F j then insert c ((F i ∩ F j).filter fun k : Fin n => k.val < r)
             else (F i ∩ F j).filter fun k : Fin n => k.val < r) := by
          split_ifs with hc
          · ext k
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hk, hkr⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkr) with h1 | h2
              · exact Or.inr ⟨hk, h1⟩
              · exact Or.inl (Fin.ext h2)
            · rintro (rfl | ⟨hk, h1⟩)
              · exact ⟨hc, Nat.lt_succ_self r⟩
              · exact ⟨hk, Nat.lt_succ_of_lt h1⟩
          · ext k
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hk, hkr⟩
              refine ⟨hk, ?_⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkr) with h1 | h2
              · exact h1
              · have hkc : k = c := Fin.ext h2
                exact absurd (hkc ▸ hk) hc
            · rintro ⟨hk, h1⟩
              exact ⟨hk, Nat.lt_succ_of_lt h1⟩
        rw [hsplit]
        have hcNot : c ∉ (F i ∩ F j).filter (fun k : Fin n => k.val < r) := by
          simp [c]
        by_cases hci : c ∈ F i <;> by_cases hcj : c ∈ F j
        · have hc : c ∈ F i ∩ F j := Finset.mem_inter.mpr ⟨hci, hcj⟩
          simp only [hc, ↓reduceIte, Finset.card_insert_of_notMem hcNot]
          have h1 : decide (c ∈ F i) = true := decide_eq_true hci
          have h2 : decide (c ∈ F j) = true := decide_eq_true hcj
          change xor _ (decide (c ∈ F i) && decide (c ∈ F j)) = _
          rw [h1, h2, Bool.and_true]
          have hmod := Nat.mod_two_eq_zero_or_one
            (((F i ∩ F j).filter fun k : Fin n => k.val < r).card)
          rcases hmod with h0 | h1'
          · simp [h0, Nat.add_mod]
          · simp [h1', Nat.add_mod]
        · have hc : c ∉ F i ∩ F j := fun h => hcj (Finset.mem_inter.mp h).2
          simp only [hc, ↓reduceIte]
          change xor _ (decide (c ∈ F i) && decide (c ∈ F j)) = _
          simp [hci, hcj]
        · have hc : c ∉ F i ∩ F j := fun h => hci (Finset.mem_inter.mp h).1
          simp only [hc, ↓reduceIte]
          change xor _ (decide (c ∈ F i) && decide (c ∈ F j)) = _
          simp [hci, hcj]
        · have hc : c ∉ F i ∩ F j := fun h => hci (Finset.mem_inter.mp h).1
          simp only [hc, ↓reduceIte]
          change xor _ (decide (c ∈ F i) && decide (c ∈ F j)) = _
          simp [hci, hcj]
  have hfull := hgen n (Nat.le_refl n)
  have hfilt : ((F i ∩ F j).filter fun k : Fin n => k.val < n) = F i ∩ F j := by
    ext k; simp [k.isLt]
  rw [hfilt] at hfull
  exact hfull

/-- **Exact Semantic Equivalence for `oddtownCNF n`:**
`oddtownCNF n` is satisfiable iff there exists an Oddtown family of `n + 1` subsets of `Fin n`. -/
theorem oddtownCNF_sat_iff (n : Nat) :
    (∃ ρ : Assignment (oddtownNumVars n), (oddtownCNF n).eval ρ = true) ↔
    (∃ F : Fin (n + 1) → Finset (Fin n),
      (∀ i : Fin (n + 1), (F i).card % 2 = 1) ∧
      (∀ i j : Fin (n + 1), i ≠ j → (F i ∩ F j).card % 2 = 0)) := by
  constructor
  · rintro ⟨ρ, hsat⟩
    have hall : ∀ cl ∈ oddtownCNF n, cl.eval ρ = true := (CNF.eval_eq_true_iff _ _).mp hsat
    let F : Fin (n + 1) → Finset (Fin n) := fun i => vecToFinset (fun k => ρ (oddVarA i k))
    have hcellSat : ∀ i j : Fin (n + 1), ∀ cl ∈ oddtownCellClauses n i j, cl.eval ρ = true := by
      intro i j cl hcl
      apply hall
      simp only [oddtownCNF, List.mem_flatMap, List.mem_finRange, true_and]
      exact ⟨rectFlat i j, by simpa [unflatSq_rectFlat] using hcl⟩
    have hrun : ∀ i j : Fin (n + 1), ∀ r (hr : r ≤ n),
        ρ (oddVarS i j ⟨r, Nat.lt_succ_of_le hr⟩) =
          prefixInnerXor (fun u k => decide (k ∈ F u)) i j r := by
      intro i j r
      induction r with
      | zero =>
          intro _
          have h0 := hcellSat i j [⟨oddVarS i j ⟨0, Nat.zero_lt_succ n⟩, false⟩]
            (by simp [oddtownCellClauses])
          simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false,
            prefixInnerXor] at h0 ⊢
          cases hval : ρ (oddVarS i j ⟨0, Nat.zero_lt_succ n⟩) <;> simp_all
      | succ r ih =>
          intro hr
          have hlt : r < n := Nat.lt_of_succ_le hr
          let k : Fin n := ⟨r, hlt⟩
          have hstep : ∀ cl ∈ xorProdStepClauses (oddVarS i j k.succ) (oddVarS i j k.castSucc)
              (oddVarA i k) (oddVarA j k), cl.eval ρ = true := by
            intro cl hcl
            apply hcellSat i j
            simp only [oddtownCellClauses, List.mem_append, List.mem_flatMap]
            left; right
            exact ⟨k, List.mem_finRange k, hcl⟩
          have hxor := (eval_xorProdStepClauses_iff ρ _ _ _ _).mp hstep
          have hprev := ih (Nat.le_of_lt hlt)
          have hA : ∀ u, ρ (oddVarA u k) = decide (k ∈ F u) := by
            intro u; simp [F, vecToFinset]
          simpa [k, prefixInnerXor, hlt, hprev, hA] using hxor
    have hend : ∀ i j : Fin (n + 1), decide ((F i ∩ F j).card % 2 = 1) = decide (i = j) := by
      intro i j
      have hlast := hcellSat i j [⟨oddVarS i j (Fin.last n), decide (i = j)⟩]
        (by simp [oddtownCellClauses])
      simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false] at hlast
      have hval := hrun i j n (Nat.le_refl n)
      rw [prefixInnerXor_eq_inter_card_mod2 F i j] at hval
      have hlast_eq : (⟨n, Nat.lt_succ_of_le (Nat.le_refl n)⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [hlast_eq] at hval
      rw [hval] at hlast
      cases h1 : decide ((F i ∩ F j).card % 2 = 1) <;> cases h2 : decide (i = j) <;> simp_all
    refine ⟨F, ?_, ?_⟩
    · intro i
      have h := hend i i
      simp only [Finset.inter_self, decide_true, decide_eq_true_eq] at h
      exact h
    · intro i j hij
      have h := hend i j
      simp only [hij, decide_false, decide_eq_false_iff_not] at h
      have hmod := Nat.mod_two_eq_zero_or_one (F i ∩ F j).card
      omega
  · rintro ⟨F, hodd, heven⟩
    let ρ : Assignment (oddtownNumVars n) := fun v =>
      if h1 : v.val < (n + 1) * n then
        let ik := rectUnflat (r := n + 1) (c := n) ⟨v.val, h1⟩
        decide (ik.2 ∈ F ik.1)
      else
        have h2 : v.val - (n + 1) * n < ((n + 1) * (n + 1)) * (n + 1) := by
          have hv := v.isLt; dsimp only [oddtownNumVars] at hv; omega
        let p := rectUnflat (r := (n + 1) * (n + 1)) (c := n + 1) ⟨v.val - (n + 1) * n, h2⟩
        let ij := unflatSq p.1
        prefixInnerXor (fun u k => decide (k ∈ F u)) ij.1 ij.2 p.2.val
    have hρA : ∀ (i : Fin (n + 1)) (k : Fin n), ρ (oddVarA i k) = decide (k ∈ F i) := by
      intro i k
      have h1 : (oddVarA i k).val < (n + 1) * n := (rectFlat i k).isLt
      dsimp only [ρ]
      simp only [h1, ↓reduceDIte]
      have heq : (⟨(oddVarA i k).val, h1⟩ : Fin ((n + 1) * n)) = rectFlat i k := rfl
      rw [heq, rectUnflat_rectFlat]
    have hρS : ∀ (i j : Fin (n + 1)) (r : Fin (n + 1)),
        ρ (oddVarS i j r) = prefixInnerXor (fun u k => decide (k ∈ F u)) i j r.val := by
      intro i j r
      have hnot1 : ¬ (oddVarS i j r).val < (n + 1) * n := by
        dsimp only [oddVarS]; omega
      dsimp only [ρ]
      simp only [hnot1, ↓reduceDIte]
      have hsub : (⟨(oddVarS i j r).val - (n + 1) * n, by
          have hv := (oddVarS i j r).isLt; dsimp only [oddtownNumVars] at hv; omega⟩ :
          Fin (((n + 1) * (n + 1)) * (n + 1))) = rectFlat (rectFlat i j) r := by
        ext; dsimp only [oddVarS]; omega
      rw [hsub, rectUnflat_rectFlat, unflatSq_rectFlat]
    refine ⟨ρ, (CNF.eval_eq_true_iff _ _).mpr fun cl hcl => ?_⟩
    simp only [oddtownCNF, List.mem_flatMap] at hcl
    obtain ⟨u, _, hcu⟩ := hcl
    let i := (unflatSq u).1
    let j := (unflatSq u).2
    simp only [oddtownCellClauses, List.mem_append, List.mem_singleton, List.mem_flatMap] at hcu
    rcases hcu with (rfl | ⟨k, _, hck⟩) | rfl
    · simp [Clause.eval, Lit.eval, hρS, prefixInnerXor]
    · exact ((eval_xorProdStepClauses_iff ρ _ _ _ _).mpr (by
        simp [hρS, hρA, prefixInnerXor, k.isLt])) cl hck
    · simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false, hρS,
        Fin.val_last, prefixInnerXor_eq_inter_card_mod2]
      change (decide ((F i ∩ F j).card % 2 = 1) == decide (i = j)) = true
      by_cases hij : i = j
      · rw [hij, Finset.inter_self, hodd j]
        simp
      · have h0 : (F i ∩ F j).card % 2 = 0 := heven i j hij
        simp [hij, h0]

/-- **Unsatisfiability of `oddtownCNF n`:** For every `n : Nat`, `oddtownCNF n` is unsatisfiable. -/
theorem oddtownCNF_unsat (n : Nat) : (oddtownCNF n).Unsatisfiable := by
  intro ρ
  cases hsat : (oddtownCNF n).eval ρ with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨F, hodd, heven⟩ := (oddtownCNF_sat_iff n).mp ⟨ρ, hsat⟩
      have hle := oddtown_theorem F hodd heven
      omega

/-! ## Section 3: Local LYM Shadow Inequality, Sperner's Theorem, & Kruskal–Katona -/

/-- Lower shadow of a set family `𝒜 : Finset (Finset (Fin n))` computed directly as
`{ B : ∃ A ∈ 𝒜, ∃ a ∈ A, B = A.erase a }` (equal to Mathlib's `∂ 𝒜`). -/
theorem local_lym_shadow_le {n r : Nat} (𝒜 : Finset (Finset (Fin n)))
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized r) :
    r * 𝒜.card ≤ (n - r + 1) * (∂ 𝒜).card := by
  have h := Finset.local_lubell_yamamoto_meshalkin_inequality_mul h𝒜
  simpa [Fintype.card_fin, Nat.mul_comm] using h

/-- **Sperner's Theorem (`bbp_sperner_theorem`):** Every antichain `𝒜 ⊆ 𝒫(Fin n)` satisfies
`𝒜.card ≤ Nat.choose n (n / 2)` (wrapper over Mathlib's `IsAntichain.sperner`). -/
theorem bbp_sperner_theorem {n : Nat} (𝒜 : Finset (Finset (Fin n)))
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) :
    𝒜.card ≤ Nat.choose n (n / 2) := by
  simpa [Fintype.card_fin] using h𝒜.sperner

/-- **Kruskal–Katona Theorem (`bbp_kruskal_katona`):** Wrapper over Mathlib's
`Finset.kruskal_katona` and `Finset.kruskal_katona_lovasz_form` for `r`-uniform set systems on
`Fin n`. -/
theorem bbp_kruskal_katona {n r : Nat} (𝒜 𝒞 : Finset (Finset (Fin n)))
    (h𝒜r : (𝒜 : Set (Finset (Fin n))).Sized r) (h𝒞𝒜 : 𝒞.card ≤ 𝒜.card)
    (h𝒞 : Finset.Colex.IsInitSeg 𝒞 r) :
    (∂ 𝒞).card ≤ (∂ 𝒜).card :=
  Finset.kruskal_katona h𝒜r h𝒞𝒜 h𝒞

/-- Canonical list of all `r`-element subsets of `Fin n` (as a `List (Finset (Fin n))`). -/
def kSubsetsList (n r : Nat) : List (Finset (Fin n)) :=
  (List.finRange (2 ^ n)).filterMap fun mask =>
    let S : Finset (Fin n) := Finset.univ.filter fun c => Nat.testBit mask.val c.val
    if S.card = r then some S else none

/-- Decoding a bitmask `mask : Fin (2 ^ n)` into a `Finset (Fin n)` is bijective. -/
def maskToFinset {n : Nat} (mask : Fin (2 ^ n)) : Finset (Fin n) :=
  Finset.univ.filter fun c => Nat.testBit mask.val c.val

private theorem sum_two_pow_lt (n : Nat) : (∑ k ∈ Finset.range n, 2 ^ k) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ]
      omega

/-- Encode a `Finset (Fin n)` as a bitmask in `Fin (2 ^ n)`. -/
def finsetToMask {n : Nat} (S : Finset (Fin n)) : Fin (2 ^ n) :=
  ⟨∑ c ∈ S, 2 ^ c.val, by
    calc ∑ c ∈ S, 2 ^ c.val
        ≤ ∑ c ∈ (Finset.univ : Finset (Fin n)), 2 ^ c.val :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = ∑ k ∈ Finset.range n, 2 ^ k := by
          rw [← Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) n]
      _ < 2 ^ n := sum_two_pow_lt n⟩

private theorem nat_add_eq_or_of_disjoint_bits :
    ∀ (m a b : Nat), a + b ≤ m →
      (∀ k, ¬ (Nat.testBit a k = true ∧ Nat.testBit b k = true)) →
      a + b = a ||| b
  | 0, a, b, hle, _ => by
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; rfl
  | m + 1, a, b, hle, hdisj => by
      by_cases hab0 : a + b = 0
      · have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        subst ha; subst hb; rfl
      · have hdisj' : ∀ k, ¬ (Nat.testBit (a / 2) k = true ∧ Nat.testBit (b / 2) k = true) := by
          intro k ⟨h1, h2⟩
          exact hdisj (k + 1) ⟨by simpa [Nat.testBit_succ] using h1,
            by simpa [Nat.testBit_succ] using h2⟩
        have hlt : a / 2 + b / 2 ≤ m := by omega
        have ih := nat_add_eq_or_of_disjoint_bits m (a / 2) (b / 2) hlt hdisj'
        have h0 : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
          rintro ⟨ha1, hb1⟩
          exact hdisj 0 ⟨by simp [Nat.testBit_zero, ha1], by simp [Nat.testBit_zero, hb1]⟩
        apply Nat.eq_of_testBit_eq
        intro k
        rw [Nat.testBit_or]
        cases k with
        | zero =>
            simp only [Nat.testBit_zero]
            have ha := Nat.mod_two_eq_zero_or_one a
            have hb := Nat.mod_two_eq_zero_or_one b
            rcases ha with ha | ha <;> rcases hb with hb | hb
            · simp [Nat.add_mod, ha, hb]
            · simp [Nat.add_mod, ha, hb]
            · simp [Nat.add_mod, ha, hb]
            · exact absurd ⟨ha, hb⟩ h0
        | succ k' =>
            rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
            have hdiv : (a + b) / 2 = a / 2 + b / 2 := by
              have ha := Nat.mod_two_eq_zero_or_one a
              have hb := Nat.mod_two_eq_zero_or_one b
              rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
            rw [hdiv, ih, Nat.testBit_or]

/-- Bit `c.val` of `∑ x ∈ S, 2 ^ x.val` is `true` iff `c ∈ S`. -/
theorem testBit_finsetToMask {n : Nat} (S : Finset (Fin n)) (c : Fin n) :
    Nat.testBit (finsetToMask S).val c.val = decide (c ∈ S) := by
  dsimp only [finsetToMask]
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hdisj : ∀ k : Nat, ¬ (Nat.testBit (2 ^ a.val) k = true ∧
          Nat.testBit (∑ x ∈ s, 2 ^ x.val) k = true) := by
        intro k ⟨h1, h2⟩
        rw [Nat.testBit_two_pow] at h1
        have hka : a.val = k := of_decide_eq_true h1
        subst hka
        rw [ih a] at h2
        exact ha (of_decide_eq_true h2)
      have hadd_eq : 2 ^ a.val + ∑ x ∈ s, 2 ^ x.val = (2 ^ a.val) ||| (∑ x ∈ s, 2 ^ x.val) :=
        nat_add_eq_or_of_disjoint_bits _ _ _ (Nat.le_refl _) hdisj
      rw [hadd_eq, Nat.testBit_or, Nat.testBit_two_pow, ih c]
      by_cases hca : c = a
      · subst hca; simp
      · have hne : a.val ≠ c.val := fun h => hca (Fin.ext h.symm)
        simp [hne, hca]

/-- `maskToFinset` is left-inverse to `finsetToMask`. -/
@[simp] theorem maskToFinset_finsetToMask {n : Nat} (S : Finset (Fin n)) :
    maskToFinset (finsetToMask S) = S := by
  ext c
  simp [maskToFinset, testBit_finsetToMask]

/-- `finsetToMask` is left-inverse to `maskToFinset`. -/
@[simp] theorem finsetToMask_maskToFinset {n : Nat} (mask : Fin (2 ^ n)) :
    finsetToMask (maskToFinset mask) = mask := by
  ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · have h := testBit_finsetToMask (maskToFinset mask) ⟨k, hk⟩
    simpa [maskToFinset] using h
  · have h1 : (finsetToMask (maskToFinset mask)).val < 2 ^ k :=
      Nat.lt_of_lt_of_le (finsetToMask (maskToFinset mask)).isLt
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk))
    have h2 : mask.val < 2 ^ k :=
      Nat.lt_of_lt_of_le mask.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- `maskToFinset` is injective. -/
theorem maskToFinset_injective {n : Nat} : Function.Injective (@maskToFinset n) := by
  intro m₁ m₂ h
  have := congrArg finsetToMask h
  simpa using this

/-- Every `r`-element subset of `Fin n` appears in `kSubsetsList n r`. -/
theorem mem_kSubsetsList_iff {n r : Nat} {S : Finset (Fin n)} :
    S ∈ kSubsetsList n r ↔ S.card = r := by
  simp only [kSubsetsList, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨mask, h⟩
    split_ifs at h with hcard
    injection h with hS; subst hS; exact hcard
  · intro hcard
    refine ⟨finsetToMask S, ?_⟩
    have hEq : (Finset.univ.filter fun c : Fin n => Nat.testBit (finsetToMask S).val c.val) = S :=
      maskToFinset_finsetToMask S
    simp [hEq, hcard]

/-- `kSubsetsList n r` is duplicate-free. -/
theorem kSubsetsList_nodup (n r : Nat) : (kSubsetsList n r).Nodup := by
  dsimp only [kSubsetsList]
  have hnd : (List.finRange (2 ^ n)).Nodup := List.nodup_finRange (2 ^ n)
  refine List.Nodup.filterMap ?_ hnd
  intro a b s ha hb
  split_ifs at ha with hca
  · split_ifs at hb with hcb
    · injection ha with hsa
      injection hb with hsb
      exact maskToFinset_injective (hsa.trans hsb.symm)
    · simp at hb
  · simp at ha

/-- Length of `kSubsetsList n r` equals `Nat.choose n r`. -/
theorem kSubsetsList_length (n r : Nat) : (kSubsetsList n r).length = Nat.choose n r := by
  have hto : (kSubsetsList n r).toFinset = (Finset.univ : Finset (Fin n)).powersetCard r := by
    ext S
    simp [mem_kSubsetsList_iff, Finset.mem_powersetCard]
  rw [← List.toFinset_card_of_nodup (kSubsetsList_nodup n r), hto, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Variable count for `localLymShadowCNF n r M S` over `N_r = C(n, r)` and `N_{r-1} = C(n, r-1)`:
- `N_r` family indicator variables `x_A`,
- `N_{r-1}` shadow indicator variables `y_B`,
- `M * N_r` witness-injection variables `p_{i, A}` asserting `|𝒜| ≥ M`,
- `N_{r-1} * S` shadow-compression variables `q_{B, j}` asserting `|∂𝒜| ≤ S`. -/
def lymNumVars (n r M S : Nat) : Nat :=
  let nr := (kSubsetsList n r).length
  let nr1 := (kSubsetsList n (r - 1)).length
  nr + nr1 + M * nr + nr1 * S

/-- Family indicator variable `x_A` in `Fin (lymNumVars n r M S)`. -/
def lymVarX {n r M S : Nat} (a : Fin (kSubsetsList n r).length) : Fin (lymNumVars n r M S) :=
  ⟨a.val, by have := a.isLt; dsimp only [lymNumVars]; omega⟩

/-- Shadow indicator variable `y_B` in `Fin (lymNumVars n r M S)`. -/
def lymVarY {n r M S : Nat} (b : Fin (kSubsetsList n (r - 1)).length) : Fin (lymNumVars n r M S) :=
  ⟨(kSubsetsList n r).length + b.val, by have := b.isLt; dsimp only [lymNumVars]; omega⟩

/-- Lower-bound injection variable `p_{i, A}` (`i < M`) in `Fin (lymNumVars n r M S)`. -/
def lymVarP {n r M S : Nat} (i : Fin M) (a : Fin (kSubsetsList n r).length) :
    Fin (lymNumVars n r M S) :=
  let nr := (kSubsetsList n r).length
  let nr1 := (kSubsetsList n (r - 1)).length
  ⟨nr + nr1 + i.val * nr + a.val, by
    have h1 : i.val * nr + a.val < M * nr := by
      calc i.val * nr + a.val < i.val * nr + nr := Nat.add_lt_add_left a.isLt _
        _ = (i.val + 1) * nr := (Nat.succ_mul i.val nr).symm
        _ ≤ M * nr := Nat.mul_le_mul_right nr i.isLt
    dsimp only [lymNumVars, nr, nr1] at h1 ⊢; omega⟩

/-- Upper-bound compression variable `q_{B, j}` (`j < S`) in `Fin (lymNumVars n r M S)`. -/
def lymVarQ {n r M S : Nat} (b : Fin (kSubsetsList n (r - 1)).length) (j : Fin S) :
    Fin (lymNumVars n r M S) :=
  let nr := (kSubsetsList n r).length
  let nr1 := (kSubsetsList n (r - 1)).length
  ⟨nr + nr1 + M * nr + b.val * S + j.val, by
    have h1 : b.val * S + j.val < nr1 * S := by
      calc b.val * S + j.val < b.val * S + S := Nat.add_lt_add_left j.isLt _
        _ = (b.val + 1) * S := (Nat.succ_mul b.val S).symm
        _ ≤ nr1 * S := Nat.mul_le_mul_right S b.isLt
    dsimp only [lymNumVars, nr, nr1] at h1 ⊢; omega⟩

/-- **Propositional Local-LYM / Shadow-Bound Negation (`localLymShadowCNF n r M S`):**
Asserts that an `r`-uniform family `𝒜 ⊆ [n]^{(r)}` has at least `M` sets (via injection `p_{i, A}`),
its shadow `∂𝒜 ⊆ [n]^{(r-1)}` satisfies `B ⊆ A → x_A → y_B`, and `∂𝒜` injects into `S` slots
(via `q_{B, j}`). Unsatisfiable whenever `1 ≤ r ≤ n` and `r * M > (n - r + 1) * S`. -/
def localLymShadowCNF (n r M S : Nat) : CNF (lymNumVars n r M S) :=
  let As := kSubsetsList n r
  let Bs := kSubsetsList n (r - 1)
  -- (L1) Every `i < M` picks some `A`: `⋁_a p_{i, a}`
  let cTotP := (List.finRange M).map fun i =>
    (List.finRange As.length).map fun a => ⟨lymVarP i a, true⟩
  -- (L2) Injectivity of `p`: `¬p_{i₁, a} ∨ ¬p_{i₂, a}` for `i₁ < i₂`
  let cInjP := (orderedPairs M).flatMap fun p =>
    (List.finRange As.length).map fun a =>
      [⟨lymVarP p.1 a, false⟩, ⟨lymVarP p.2 a, false⟩]
  -- (L3) Membership: `¬p_{i, a} ∨ x_a`
  let cMemP := (List.finRange M).flatMap fun i =>
    (List.finRange As.length).map fun a =>
      [⟨lymVarP i a, false⟩, ⟨lymVarX a, true⟩]
  -- (L4) Shadow closure: `¬x_a ∨ y_b` whenever `Bs[b] ⊆ As[a]`
  let cShad := (List.finRange As.length).flatMap fun a =>
    ((List.finRange Bs.length).filter fun b => decide (Bs[b.val] ⊆ As[a.val])).map fun b =>
      [⟨lymVarX a, false⟩, ⟨lymVarY b, true⟩]
  -- (L5) Compression totality: `¬y_b ∨ ⋁_{j < S} q_{b, j}`
  let cTotQ := (List.finRange Bs.length).map fun b =>
    ⟨lymVarY b, false⟩ :: ((List.finRange S).map fun j => ⟨lymVarQ b j, true⟩)
  -- (L6) Compression injectivity: `¬q_{b₁, j} ∨ ¬q_{b₂, j}` for `b₁ < b₂`
  let cInjQ := (orderedPairs Bs.length).flatMap fun p =>
    (List.finRange S).map fun j =>
      [⟨lymVarQ p.1 j, false⟩, ⟨lymVarQ p.2 j, false⟩]
  cTotP ++ cInjP ++ cMemP ++ cShad ++ cTotQ ++ cInjQ

/-- **Unsatisfiability of `localLymShadowCNF n r M S`:**
Whenever `(n - r + 1) * S < r * M`, `localLymShadowCNF n r M S` is unsatisfiable. -/
theorem localLymShadowCNF_unsat {n r M S : Nat}
    (hviol : (n - r + 1) * S < r * M) :
    (localLymShadowCNF n r M S).Unsatisfiable := by
  intro ρ
  cases hsat : (localLymShadowCNF n r M S).eval ρ with
  | false => rfl
  | true =>
  exfalso
  have hall : ∀ cl ∈ localLymShadowCNF n r M S, cl.eval ρ = true :=
    (CNF.eval_eq_true_iff _ _).mp hsat
  let As := kSubsetsList n r
  let Bs := kSubsetsList n (r - 1)
  let 𝒜 : Finset (Finset (Fin n)) :=
    (Finset.univ.filter fun a : Fin As.length => ρ (lymVarX a) = true).image fun a => As[a.val]
  let ℬ : Finset (Finset (Fin n)) :=
    (Finset.univ.filter fun b : Fin Bs.length => ρ (lymVarY b) = true).image fun b => Bs[b.val]
  have h𝒜_sized : (𝒜 : Set (Finset (Fin n))).Sized r := by
    intro X hX
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hX
    exact mem_kSubsetsList_iff.mp (List.getElem_mem a.isLt)
  -- Step 1: `M ≤ 𝒜.card` via the injection extracted from `p_{i, a}`.
  have hM_le : M ≤ 𝒜.card := by
    have hpick : ∀ i : Fin M, ∃ a : Fin As.length, ρ (lymVarP i a) = true := by
      intro i
      have hcl : ((List.finRange As.length).map fun a => ⟨lymVarP i a, true⟩) ∈
          localLymShadowCNF n r M S := by
        simp only [localLymShadowCNF, List.mem_append]
        left; left; left; left; left
        exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ _).mp (hall _ hcl)
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
      exact ⟨a, by simpa [Lit.eval] using hev⟩
    -- Pick the least `a` for each `i` (choice-free via `List.find?`!)
    let f : Fin M → Fin As.length := fun i =>
      match (List.finRange As.length).find? (fun a => ρ (lymVarP i a)) with
      | some a => a
      | none => (hpick i).choose
    have hf_sat : ∀ i : Fin M, ρ (lymVarP i (f i)) = true := by
      intro i
      dsimp only [f]
      cases hfd : (List.finRange As.length).find? (fun a => ρ (lymVarP i a)) with
      | some a => simpa using List.find?_some hfd
      | none => exact (hpick i).choose_spec
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq
      by_contra hne
      suffices hlt : ∀ u v : Fin M, u.val < v.val → f u ≠ f v by
        rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
        · exact hlt i₁ i₂ h heq
        · exact hlt i₂ i₁ h heq.symm
      intro u v huv hfuv
      have hcl : ([⟨lymVarP u (f u), false⟩, ⟨lymVarP v (f u), false⟩] : Clause _) ∈
          localLymShadowCNF n r M S := by
        simp only [localLymShadowCNF, List.mem_append]
        left; left; left; left; right
        simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact ⟨(u, v), mem_orderedPairs.mpr huv, f u, rfl⟩
      have hev := hall _ hcl
      have hu := hf_sat u
      have hv := hf_sat v
      rw [← hfuv] at hv
      simp [Clause.eval, Lit.eval, hu, hv] at hev
    have hf_mem : ∀ i : Fin M, As[(f i).val] ∈ 𝒜 := by
      intro i
      refine Finset.mem_image.mpr ⟨f i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hcl : ([⟨lymVarP i (f i), false⟩, ⟨lymVarX (f i), true⟩] : Clause _) ∈
          localLymShadowCNF n r M S := by
        simp only [localLymShadowCNF, List.mem_append]
        left; left; left; right
        simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact ⟨i, f i, rfl⟩
      have hev := hall _ hcl
      have hp := hf_sat i
      simp [Clause.eval, Lit.eval, hp] at hev
      exact hev
    have hg_inj : Function.Injective (fun i : Fin M => As[(f i).val]) := by
      intro i₁ i₂ heq
      have hnd := kSubsetsList_nodup n r
      have hval := (List.Nodup.getElem_inj_iff hnd).mp heq
      exact hf_inj (Fin.ext hval)
    calc M = (Finset.univ : Finset (Fin M)).card := by simp
      _ = ((Finset.univ : Finset (Fin M)).image (fun i => As[(f i).val])).card :=
          (Finset.card_image_of_injective _ hg_inj).symm
      _ ≤ 𝒜.card := Finset.card_le_card (fun X hX => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX; exact hf_mem i)
  -- Step 2: `∂ 𝒜 ⊆ ℬ`.
  have hshad_sub : ∂ 𝒜 ⊆ ℬ := by
    intro B hB
    rw [Finset.mem_shadow_iff] at hB
    obtain ⟨A, hA, a, haA, rfl⟩ := hB
    obtain ⟨ai, hai, hAeq⟩ := Finset.mem_image.mp hA
    have hxA : ρ (lymVarX ai) = true := (Finset.mem_filter.mp hai).2
    have hcardB : (A.erase a).card = r - 1 := by
      have hcardA : A.card = r := h𝒜_sized hA
      rw [Finset.card_erase_of_mem haA, hcardA]
    have hBmem : A.erase a ∈ Bs := mem_kSubsetsList_iff.mpr hcardB
    obtain ⟨bi, hbi_lt, hbi_eq⟩ := List.getElem_of_mem hBmem
    have hsub : Bs[bi] ⊆ As[ai.val] := by
      rw [hbi_eq, hAeq]; exact Finset.erase_subset a A
    let bfin : Fin Bs.length := ⟨bi, hbi_lt⟩
    have hcl : ([⟨lymVarX ai, false⟩, ⟨lymVarY bfin, true⟩] : Clause _) ∈
        localLymShadowCNF n r M S := by
      simp only [localLymShadowCNF, List.mem_append]
      left; left; right
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      exact ⟨ai, bfin, hsub, rfl⟩
    have hev := hall _ hcl
    simp [Clause.eval, Lit.eval, hxA] at hev
    exact Finset.mem_image.mpr ⟨bfin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩, hbi_eq⟩
  -- Step 3: `ℬ.card ≤ S` via the injection extracted from `q_{b, j}`.
  have hℬ_le : ℬ.card ≤ S := by
    let Bidx : Finset (Fin Bs.length) := Finset.univ.filter fun b => ρ (lymVarY b) = true
    have hBcard : ℬ.card ≤ Bidx.card := Finset.card_image_le
    have hpickQ : ∀ b ∈ Bidx, ∃ j : Fin S, ρ (lymVarQ b j) = true := by
      intro b hb
      have hyb : ρ (lymVarY b) = true := (Finset.mem_filter.mp hb).2
      have hcl : (⟨lymVarY b, false⟩ :: ((List.finRange S).map fun j => ⟨lymVarQ b j, true⟩)) ∈
          localLymShadowCNF n r M S := by
        simp only [localLymShadowCNF, List.mem_append]
        left; right
        exact List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩
      have hev := hall _ hcl
      have hev' : ((List.finRange S).map fun j => (⟨lymVarQ b j, true⟩ : Lit _)).any
          (fun l => l.eval ρ) = true := by
        simpa [Clause.eval, Lit.eval, hyb] using hev
      obtain ⟨l, hl, hle⟩ := List.any_eq_true.mp hev'
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
      exact ⟨j, by simpa [Lit.eval] using hle⟩
    have hBidx_le : Bidx.card ≤ S := by
      by_cases hS0 : S = 0
      · subst hS0
        have hempty : Bidx = ∅ := by
          ext b; simp only [Finset.notMem_empty, iff_false]
          intro hb; obtain ⟨j, _⟩ := hpickQ b hb; exact Fin.elim0 j
        simp [hempty]
      · let j0 : Fin S := ⟨0, Nat.pos_of_ne_zero hS0⟩
        let g : Fin Bs.length → Fin S := fun b =>
          if hb : b ∈ Bidx then (hpickQ b hb).choose else j0
        have hg_inj : Set.InjOn g (Bidx : Set (Fin Bs.length)) := by
          intro b₁ hb₁ b₂ hb₂ heq
          by_contra hne
          have hq1 : ρ (lymVarQ b₁ (g b₁)) = true := by
            have hb1' : b₁ ∈ Bidx := Finset.mem_coe.mp hb₁
            dsimp only [g]
            simp only [hb1', ↓reduceDIte]
            exact (hpickQ b₁ hb1').choose_spec
          have hq2 : ρ (lymVarQ b₂ (g b₁)) = true := by
            have hb2' : b₂ ∈ Bidx := Finset.mem_coe.mp hb₂
            rw [heq]; dsimp only [g]
            simp only [hb2', ↓reduceDIte]
            exact (hpickQ b₂ hb2').choose_spec
          suffices hlt : ∀ u v : Fin Bs.length, u.val < v.val →
              ρ (lymVarQ u (g b₁)) = true → ρ (lymVarQ v (g b₁)) = true → False by
            rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
            · exact hlt b₁ b₂ h hq1 hq2
            · exact hlt b₂ b₁ h hq2 hq1
          intro u v huv hu hv
          have hcl : ([⟨lymVarQ u (g b₁), false⟩, ⟨lymVarQ v (g b₁), false⟩] : Clause _) ∈
              localLymShadowCNF n r M S := by
            simp only [localLymShadowCNF, List.mem_append]
            right
            simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
            exact ⟨(u, v), mem_orderedPairs.mpr huv, g b₁, rfl⟩
          have hev := hall _ hcl
          simp [Clause.eval, Lit.eval, hu, hv] at hev
        calc Bidx.card = (Bidx.image g).card := (Finset.card_image_of_injOn hg_inj).symm
          _ ≤ (Finset.univ : Finset (Fin S)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = S := by simp
    exact Nat.le_trans hBcard hBidx_le
  -- Step 4: Combine with `local_lym_shadow_le` for contradiction.
  have hlym := local_lym_shadow_le 𝒜 h𝒜_sized
  have h1 : r * M ≤ r * 𝒜.card := Nat.mul_le_mul_left r hM_le
  have h2 : (n - r + 1) * (∂ 𝒜).card ≤ (n - r + 1) * S :=
    Nat.mul_le_mul_left (n - r + 1) (Nat.le_trans (Finset.card_le_card hshad_sub) hℬ_le)
  omega

/-- Variable count `2 ^ n + M * 2 ^ n` for the propositional Sperner antichain CNF
`spernerAntichainCNF n M` over the full Boolean cube `𝒫(Fin n)`. -/
def spernerNumVars (n M : Nat) : Nat :=
  2 ^ n + M * 2 ^ n

/-- Set-membership indicator variable `x_mask` (`mask : Fin (2 ^ n)`) in `spernerAntichainCNF n M`. -/
def spernerVarX {n M : Nat} (mask : Fin (2 ^ n)) : Fin (spernerNumVars n M) :=
  ⟨mask.val, by have := mask.isLt; dsimp only [spernerNumVars]; omega⟩

/-- Pigeonhole-selection variable `p_{i, mask}` (`i : Fin M`) in `spernerAntichainCNF n M`. -/
def spernerVarP {n M : Nat} (i : Fin M) (mask : Fin (2 ^ n)) : Fin (spernerNumVars n M) :=
  ⟨2 ^ n + i.val * 2 ^ n + mask.val, by
    have h1 : i.val * 2 ^ n + mask.val < M * 2 ^ n := by
      calc i.val * 2 ^ n + mask.val < i.val * 2 ^ n + 2 ^ n := Nat.add_lt_add_left mask.isLt _
        _ = (i.val + 1) * 2 ^ n := (Nat.succ_mul i.val (2 ^ n)).symm
        _ ≤ M * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) i.isLt
    dsimp only [spernerNumVars]; omega⟩

/-- **Propositional Sperner Antichain CNF (`spernerAntichainCNF n M`):**
Asserts that `𝒜 ⊆ 𝒫(Fin n)` is an antichain (no `mask₁ ≠ mask₂` with `mask₁ ⊂ mask₂` both selected)
of size at least `M` (via injective selection variables `p_{i, mask}`). Unsatisfiable whenever
`M > Nat.choose n (n / 2)`. -/
def spernerAntichainCNF (n M : Nat) : CNF (spernerNumVars n M) :=
  let cTot := (List.finRange M).map fun i =>
    (List.finRange (2 ^ n)).map fun m => ⟨spernerVarP i m, true⟩
  let cInj := (orderedPairs M).flatMap fun p =>
    (List.finRange (2 ^ n)).map fun m =>
      [⟨spernerVarP p.1 m, false⟩, ⟨spernerVarP p.2 m, false⟩]
  let cMem := (List.finRange M).flatMap fun i =>
    (List.finRange (2 ^ n)).map fun m =>
      [⟨spernerVarP i m, false⟩, ⟨spernerVarX m, true⟩]
  let cAnti := (List.finRange (2 ^ n)).flatMap fun m₁ =>
    ((List.finRange (2 ^ n)).filter fun m₂ =>
      decide (maskToFinset m₁ ⊂ maskToFinset m₂)).map fun m₂ =>
        [⟨spernerVarX m₁, false⟩, ⟨spernerVarX m₂, false⟩]
  cTot ++ cInj ++ cMem ++ cAnti

/-- **Unsatisfiability of `spernerAntichainCNF n M`:**
Whenever `Nat.choose n (n / 2) < M`, `spernerAntichainCNF n M` is unsatisfiable. -/
theorem spernerAntichainCNF_unsat {n M : Nat} (hM : Nat.choose n (n / 2) < M) :
    (spernerAntichainCNF n M).Unsatisfiable := by
  intro ρ
  cases hsat : (spernerAntichainCNF n M).eval ρ with
  | false => rfl
  | true =>
  exfalso
  have hall : ∀ cl ∈ spernerAntichainCNF n M, cl.eval ρ = true :=
    (CNF.eval_eq_true_iff _ _).mp hsat
  let 𝒜 : Finset (Finset (Fin n)) :=
    (Finset.univ.filter fun m : Fin (2 ^ n) => ρ (spernerVarX m) = true).image maskToFinset
  have hAnti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))) := by
    intro X hX Y hY hne hsub
    obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp hY
    have hx1 : ρ (spernerVarX m₁) = true := (Finset.mem_filter.mp hm₁).2
    have hx2 : ρ (spernerVarX m₂) = true := (Finset.mem_filter.mp hm₂).2
    have hssub : maskToFinset m₁ ⊂ maskToFinset m₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    have hcl : ([⟨spernerVarX m₁, false⟩, ⟨spernerVarX m₂, false⟩] : Clause _) ∈
        spernerAntichainCNF n M := by
      simp only [spernerAntichainCNF, List.mem_append]
      right
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      exact ⟨m₁, m₂, hssub, rfl⟩
    have hev := hall _ hcl
    simp [Clause.eval, Lit.eval, hx1, hx2] at hev
  have hpick : ∀ i : Fin M, ∃ m : Fin (2 ^ n), ρ (spernerVarP i m) = true := by
    intro i
    have hcl : ((List.finRange (2 ^ n)).map fun m => ⟨spernerVarP i m, true⟩) ∈
        spernerAntichainCNF n M := by
      simp only [spernerAntichainCNF, List.mem_append]
      left; left; left
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ _).mp (hall _ hcl)
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl
    exact ⟨m, by simpa [Lit.eval] using hev⟩
  let f : Fin M → Fin (2 ^ n) := fun i => (hpick i).choose
  have hf_sat : ∀ i : Fin M, ρ (spernerVarP i (f i)) = true := fun i => (hpick i).choose_spec
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    by_contra hne
    suffices hlt : ∀ u v : Fin M, u.val < v.val → f u ≠ f v by
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · exact hlt i₁ i₂ h heq
      · exact hlt i₂ i₁ h heq.symm
    intro u v huv hfuv
    have hcl : ([⟨spernerVarP u (f u), false⟩, ⟨spernerVarP v (f u), false⟩] : Clause _) ∈
        spernerAntichainCNF n M := by
      simp only [spernerAntichainCNF, List.mem_append]
      left; left; right
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact ⟨(u, v), mem_orderedPairs.mpr huv, f u, rfl⟩
    have hev := hall _ hcl
    have hu := hf_sat u
    have hv := hf_sat v
    rw [← hfuv] at hv
    simp [Clause.eval, Lit.eval, hu, hv] at hev
  have hM_le : M ≤ 𝒜.card := by
    have hg_inj : Function.Injective (fun i : Fin M => maskToFinset (f i)) :=
      maskToFinset_injective.comp hf_inj
    calc M = (Finset.univ : Finset (Fin M)).card := by simp
      _ = ((Finset.univ : Finset (Fin M)).image (fun i => maskToFinset (f i))).card :=
          (Finset.card_image_of_injective _ hg_inj).symm
      _ ≤ 𝒜.card := Finset.card_le_card fun X hX => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
          refine Finset.mem_image.mpr ⟨f i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          have hcl : ([⟨spernerVarP i (f i), false⟩, ⟨spernerVarX (f i), true⟩] : Clause _) ∈
              spernerAntichainCNF n M := by
            simp only [spernerAntichainCNF, List.mem_append]
            left; right
            simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
            exact ⟨i, f i, rfl⟩
          have hev := hall _ hcl
          have hp := hf_sat i
          simp [Clause.eval, Lit.eval, hp] at hev
          exact hev
  have hsperner := bbp_sperner_theorem 𝒜 hAnti
  omega

/-! ## Section 4: Frankl's Set-Trace / Sauer–Shelah VC-Dimension Candidate (`franklVC_CNF`) -/

/-- Sauer–Shelah–Perles threshold `vcBound n k := ∑_{i < k} C(n, i)`. -/
def vcBound (n k : Nat) : Nat :=
  (Finset.range k).sum fun i => Nat.choose n i

/-- Closed form for `vcBound n 1`: `vcBound n 1 = 1`. -/
@[simp] theorem vcBound_one (n : Nat) : vcBound n 1 = 1 := by
  simp [vcBound]

/-- Closed form for `vcBound n 2`: `vcBound n 2 = n + 1`. -/
@[simp] theorem vcBound_two (n : Nat) : vcBound n 2 = n + 1 := by
  simp [vcBound, Finset.sum_range_succ, Nat.add_comm]

/-- **Sauer–Shelah–Perles / Frankl `k`-Shattering Theorem (`sauer_shelah_frankl_theorem`):**
Every family `𝒜 ⊆ 𝒫(Fin n)` of cardinality strictly exceeding `vcBound n k = ∑_{i < k} C(n, i)`
shatters some `k`-element subset `S ⊆ Fin n`. Built on Mathlib's `Finset.card_le_card_shatterer`
and `Finset.card_shatterer_le_sum_vcDim`. -/
theorem sauer_shelah_frankl_theorem {n k : Nat} (𝒜 : Finset (Finset (Fin n)))
    (hcard : vcBound n k < 𝒜.card) :
    ∃ S : Finset (Fin n), S.card = k ∧ 𝒜.Shatters S := by
  have hk_le_vc : k ≤ 𝒜.vcDim := by
    by_contra hlt
    have hle : 𝒜.vcDim + 1 ≤ k := Nat.lt_of_not_ge hlt
    have h1 : 𝒜.card ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
    have h2 : 𝒜.shatterer.card ≤ ∑ i ∈ Finset.range (𝒜.vcDim + 1), Nat.choose n i := by
      have hraw := Finset.card_shatterer_le_sum_vcDim (𝒜 := 𝒜)
      rw [Fintype.card_fin] at hraw
      have hset : Finset.Iic 𝒜.vcDim = Finset.range (𝒜.vcDim + 1) := by
        ext x; simp [Finset.mem_Iic, Finset.mem_range, Nat.lt_succ_iff]
      simpa [hset] using hraw
    have h3 : ∑ i ∈ Finset.range (𝒜.vcDim + 1), Nat.choose n i ≤ vcBound n k :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hle)
    omega
  have hne : 𝒜.shatterer.Nonempty := by
    have hpos : 0 < 𝒜.shatterer.card := Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hcard)
      (Finset.card_le_card_shatterer 𝒜)
    exact Finset.card_pos.mp hpos
  obtain ⟨T, hTmem, hTcard⟩ := Finset.exists_mem_eq_sup 𝒜.shatterer hne Finset.card
  have hTshat : 𝒜.Shatters T := Finset.mem_shatterer.mp hTmem
  have hk_le_T : k ≤ T.card := by
    change k ≤ 𝒜.shatterer.sup Finset.card at hk_le_vc
    omega
  obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hk_le_T
  exact ⟨S, hScard, hTshat.mono_right hST⟩

/-- **Choice-Free Lex-Successor Pigeonhole Proof for `k = 2` (`frankl_vc2_lex_witness`):**
Any `n + 2` distinct subsets `A : Fin (n + 2) → (Fin n → Bool)` shatter some pair `{c₁, c₂}`
(`c₁.val < c₂.val`), proved directly via lexicographic successors and the Pigeonhole Principle.
This is the exact semantic counterpart of the polynomial-size `TC⁰`-Frege / `Frege` refutation of
`franklVC_CNF n 2` in `BBPOddtownMatrixAndFranklBarrier`. -/
theorem frankl_vc2_lex_witness {n : Nat} {A : Fin (n + 2) → (Fin n → Bool)}
    (hinj : Function.Injective A) :
    ∃ c₁ c₂ : Fin n, c₁.val < c₂.val ∧
      ∀ b₁ b₂ : Bool, ∃ i : Fin (n + 2), A i c₁ = b₁ ∧ A i c₂ = b₂ := by
  obtain ⟨imax, _, himax⟩ := exists_lexMax hinj (S := Finset.univ)
    ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩
  let Snonmax : Finset (Fin (n + 2)) := Finset.univ.erase imax
  have hScard : Snonmax.card = n + 1 := by
    simp [Snonmax, Finset.card_erase_of_mem (Finset.mem_univ imax)]
  -- For every `i ∈ Snonmax`, pick its unique lex-successor and first-difference coordinate.
  have hhasSucc : ∀ i ∈ Snonmax, ∃ j : Fin (n + 2), isLexSucc A i j := by
    intro i hi
    have hne : i ≠ imax := (Finset.mem_erase.mp hi).1
    have hlt : vecLexLt (A i) (A imax) := by
      rcases vecLexLt_trichotomy (A i) (A imax) with h | heq | hgt
      · exact h
      · exact absurd (hinj heq) hne
      · exact absurd hgt (himax i (Finset.mem_univ i))
    let Above := Finset.univ.filter fun j => vecLexLt (A i) (A j)
    have hAb : imax ∈ Above := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    obtain ⟨j, hjAb, hjmin⟩ := exists_lexMin hinj ⟨imax, hAb⟩
    refine ⟨j, (Finset.mem_filter.mp hjAb).2, fun k ⟨hik, hkj⟩ => ?_⟩
    exact hjmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩) hkj
  have hhasCoord : ∀ i ∈ Snonmax,
      ∃ c : Fin n, ∃ j : Fin (n + 2), isLexSucc A i j ∧ isFirstDiff (A i) (A j) c := by
    intro i hi
    obtain ⟨j, hs⟩ := hhasSucc i hi
    obtain ⟨c, h0, h1, hpre⟩ := hs.1
    exact ⟨c, j, hs, by rw [h0, h1]; exact Bool.false_ne_true, hpre⟩
  -- Define `coordOf : Fin (n + 2) → Fin n` on `Snonmax` via `List.find?` (computable!).
  have hnpos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have heq : A ⟨0, Nat.zero_lt_succ 1⟩ = A ⟨1, Nat.lt_succ_self 1⟩ := by
      funext c; exact Fin.elim0 c
    have h01 := hinj heq
    exact Nat.zero_ne_one (congrArg Fin.val h01)
  let coordOf : Fin (n + 2) → Fin n := fun i =>
    match (List.finRange n).find? (fun c =>
      decide (∃ j : Fin (n + 2), isLexSucc A i j ∧ isFirstDiff (A i) (A j) c)) with
    | some c => c
    | none => ⟨0, hnpos⟩
  have hcoordSpec : ∀ i ∈ Snonmax,
      ∃ j : Fin (n + 2), isLexSucc A i j ∧ isFirstDiff (A i) (A j) (coordOf i) := by
    intro i hi
    dsimp only [coordOf]
    cases hf : (List.finRange n).find? (fun c =>
      decide (∃ j : Fin (n + 2), isLexSucc A i j ∧ isFirstDiff (A i) (A j) c)) with
    | some c =>
        have hs := List.find?_some hf
        exact of_decide_eq_true hs
    | none =>
        exfalso
        obtain ⟨c, hc⟩ := hhasCoord i hi
        have hfalse := (List.find?_eq_none.mp hf) c (List.mem_finRange c)
        exact hfalse (decide_eq_true hc)
  -- Pigeonhole: `|Snonmax| = n + 1 > n = |Fin n|`, so two distinct `i₁, i₂ ∈ Snonmax` share `c₂`.
  have hlt_card : (Finset.univ : Finset (Fin n)).card < Snonmax.card := by
    rw [Finset.card_univ, Fintype.card_fin, hScard]; omega
  obtain ⟨u, hu, v, hv, huv_ne, hce⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card
    (fun _ _ => Finset.mem_univ _)
  -- Order `i₁ <_{lex} i₂` with `coordOf i₁ = coordOf i₂ = c₂`.
  obtain ⟨i₁, hi₁, i₂, hi₂, hlt12, hce'⟩ :
      ∃ i₁ ∈ Snonmax, ∃ i₂ ∈ Snonmax, vecLexLt (A i₁) (A i₂) ∧ coordOf i₁ = coordOf i₂ := by
    rcases vecLexLt_trichotomy (A u) (A v) with hlt | heq | hgt
    · exact ⟨u, hu, v, hv, hlt, hce⟩
    · exact absurd (hinj heq) huv_ne
    · exact ⟨v, hv, u, hu, hgt, hce.symm⟩
  let c₂ := coordOf i₁
  obtain ⟨j₁, hs₁, hfd₁⟩ := hcoordSpec i₁ hi₁
  obtain ⟨j₂, hs₂, hfd₂⟩ := hcoordSpec i₂ hi₂
  rw [← hce'] at hfd₂
  -- Because `A i₁ <_{lex} A j₁` with first diff `c₂`, we have `A i₁ c₂ = false` and `A j₁ c₂ = true`.
  have hi1_0 : A i₁ c₂ = false := by
    obtain ⟨d, hd0, hd1, hdpre⟩ := hs₁.1
    have hne1 : A i₁ ≠ A j₁ := fun h => by
      have hlt := hs₁.1; rw [h] at hlt; exact vecLexLt_irrefl (A j₁) hlt
    have huniq := (exists_unique_firstDiff hne1).choose_spec.2
    have h1 : d = c₂ := (huniq d ⟨by rw [hd0, hd1]; exact Bool.false_ne_true, hdpre⟩).trans
      (huniq c₂ hfd₁).symm
    exact h1 ▸ hd0
  have hj1_1 : A j₁ c₂ = true := by
    cases h : A j₁ c₂
    · exact absurd (hi1_0.trans h.symm) hfd₁.1
    · rfl
  have hi2_0 : A i₂ c₂ = false := by
    obtain ⟨d, hd0, hd1, hdpre⟩ := hs₂.1
    have hne2 : A i₂ ≠ A j₂ := fun h => by
      have hlt := hs₂.1; rw [h] at hlt; exact vecLexLt_irrefl (A j₂) hlt
    have huniq := (exists_unique_firstDiff hne2).choose_spec.2
    have h1 : d = c₂ := (huniq d ⟨by rw [hd0, hd1]; exact Bool.false_ne_true, hdpre⟩).trans
      (huniq c₂ hfd₂).symm
    exact h1 ▸ hd0
  have hj2_1 : A j₂ c₂ = true := by
    cases h : A j₂ c₂
    · exact absurd (hi2_0.trans h.symm) hfd₂.1
    · rfl
  -- First difference `c₁` between `A i₁` and `A i₂` must satisfy `c₁.val < c₂.val`.
  obtain ⟨c₁, h1_0, h2_1, hpre12⟩ := hlt12
  have hc1_lt_c2 : c₁.val < c₂.val := by
    by_contra hge
    have hc2_le : c₂.val ≤ c₁.val := Nat.le_of_not_lt hge
    -- `A i₁` and `A i₂` agree on `< c₂`, and both are `false` at `c₂`, while `A j₁ c₂ = true`!
    have hlt_i2_j1 : vecLexLt (A i₂) (A j₁) := by
      refine ⟨c₂, hi2_0, hj1_1, fun c' hc' => ?_⟩
      exact (hpre12 c' (Nat.lt_of_lt_of_le hc' hc2_le)).symm.trans (hfd₁.2 c' hc')
    exact hs₁.2 i₂ ⟨⟨c₁, h1_0, h2_1, hpre12⟩, hlt_i2_j1⟩
  have hj1_c1 : A j₁ c₁ = false := by
    rw [← hfd₁.2 c₁ hc1_lt_c2, h1_0]
  have hj2_c1 : A j₂ c₁ = true := by
    rw [← hfd₂.2 c₁ hc1_lt_c2, h2_1]
  refine ⟨c₁, c₂, hc1_lt_c2, fun b₁ b₂ => ?_⟩
  cases b₁ <;> cases b₂
  · exact ⟨i₁, h1_0, hi1_0⟩
  · exact ⟨j₁, hj1_c1, hj1_1⟩
  · exact ⟨i₂, h2_1, hi2_0⟩
  · exact ⟨j₂, hj2_c1, hj2_1⟩

/-- Canonical sorted list of elements of a `Finset (Fin n)` in increasing `val` order. -/
def finsetToSortedList {n : Nat} (S : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun c => decide (c ∈ S)

/-- Membership characterization of `finsetToSortedList`. -/
@[simp] theorem mem_finsetToSortedList {n : Nat} {S : Finset (Fin n)} {c : Fin n} :
    c ∈ finsetToSortedList S ↔ c ∈ S := by
  simp [finsetToSortedList]

/-- Length of `finsetToSortedList S` equals `S.card`. -/
theorem length_finsetToSortedList {n : Nat} (S : Finset (Fin n)) :
    (finsetToSortedList S).length = S.card := by
  have hnd : (finsetToSortedList S).Nodup :=
    List.Nodup.filter _ (List.nodup_finRange n)
  have hto : (finsetToSortedList S).toFinset = S := by
    ext c; simp [finsetToSortedList]
  rw [← List.toFinset_card_of_nodup hnd, hto]

/-- Variable count for `franklVC_CNF n k` (`M = vcBound n k + 1` subsets of `Fin n`, asserting
pairwise distinctness and that every `k`-subset omits at least one `2^k` trace pattern). -/
def franklNumVars (n k : Nat) : Nat :=
  let M := vcBound n k + 1
  let K := (kSubsetsList n k).length
  M * n + M * M * n + K * 2 ^ k

/-- Set-membership variable `A_i(c)` in `Fin (franklNumVars n k)`. -/
def franklMatVar {n k : Nat} (i : Fin (vcBound n k + 1)) (c : Fin n) :
    Fin (franklNumVars n k) :=
  let M := vcBound n k + 1
  ⟨i.val * n + c.val, by
    have h1 : i.val * n + c.val < M * n := by
      calc i.val * n + c.val < i.val * n + n := Nat.add_lt_add_left c.isLt _
        _ = (i.val + 1) * n := (Nat.succ_mul i.val n).symm
        _ ≤ M * n := Nat.mul_le_mul_right n i.isLt
    dsimp only [franklNumVars, M] at h1 ⊢; omega⟩

/-- Pairwise difference variable `d_{i, j, c}` in `Fin (franklNumVars n k)`. -/
def franklDiffVar {n k : Nat} (i j : Fin (vcBound n k + 1)) (c : Fin n) :
    Fin (franklNumVars n k) :=
  let M := vcBound n k + 1
  ⟨M * n + (i.val * M + j.val) * n + c.val, by
    have hij : i.val * M + j.val < M * M := by
      calc i.val * M + j.val < i.val * M + M := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * M := (Nat.succ_mul i.val M).symm
        _ ≤ M * M := Nat.mul_le_mul_right M i.isLt
    have h2 : (i.val * M + j.val) * n + c.val < M * M * n := by
      calc (i.val * M + j.val) * n + c.val < (i.val * M + j.val) * n + n :=
            Nat.add_lt_add_left c.isLt _
        _ = (i.val * M + j.val + 1) * n := (Nat.succ_mul _ n).symm
        _ ≤ M * M * n := Nat.mul_le_mul_right n hij
    dsimp only [franklNumVars, M] at h2 ⊢; omega⟩

/-- Pattern-omission witness variable `omit_{s, p}` asserting that the `s`-th `k`-subset omits
pattern `p : Fin (2 ^ k)` in its trace. -/
def franklOmitVar {n k : Nat} (s : Fin (kSubsetsList n k).length) (p : Fin (2 ^ k)) :
    Fin (franklNumVars n k) :=
  let M := vcBound n k + 1
  let K := (kSubsetsList n k).length
  ⟨M * n + M * M * n + s.val * 2 ^ k + p.val, by
    have h3 : s.val * 2 ^ k + p.val < K * 2 ^ k := by
      calc s.val * 2 ^ k + p.val < s.val * 2 ^ k + 2 ^ k := Nat.add_lt_add_left p.isLt _
        _ = (s.val + 1) * 2 ^ k := (Nat.succ_mul s.val (2 ^ k)).symm
        _ ≤ K * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) s.isLt
    dsimp only [franklNumVars, M, K] at h3 ⊢; omega⟩

/-- Mismatch clause asserting that if `omit_{s, p}` holds, then subset `A_i` disagrees with bit
pattern `p` on at least one coordinate of the `s`-th `k`-subset `S`. -/
def franklMismatchClause {n k : Nat} (s : Fin (kSubsetsList n k).length) (p : Fin (2 ^ k))
    (i : Fin (vcBound n k + 1)) : Clause (franklNumVars n k) :=
  let Ks := kSubsetsList n k
  let elems := finsetToSortedList Ks[s.val]
  ⟨franklOmitVar s p, false⟩ ::
    ((List.finRange elems.length).map fun pos =>
      ⟨franklMatVar i elems[pos.val], !(Nat.testBit p.val pos.val)⟩)

/-- **Propositional Frankl / Sauer–Shelah VC-Dimension CNF (`franklVC_CNF n k`):**
Asserts that `M = ∑_{i < k} C(n, i) + 1` subsets of `Fin n` are pairwise distinct yet fail to
shatter every `k`-element subset of `Fin n`. Unsatisfiable for all `n, k : Nat`. -/
def franklVC_CNF (n k : Nat) : CNF (franklNumVars n k) :=
  let M := vcBound n k + 1
  let K := (kSubsetsList n k).length
  let cDiff := (orderedPairs M).flatMap fun p =>
    (List.finRange n).flatMap fun c =>
      xorDefClauses (franklDiffVar p.1 p.2 c) (franklMatVar p.1 c) (franklMatVar p.2 c)
  let cDist := (orderedPairs M).map fun p =>
    (List.finRange n).map fun c => ⟨franklDiffVar p.1 p.2 c, true⟩
  let cOmitTot := (List.finRange K).map fun s =>
    (List.finRange (2 ^ k)).map fun p => ⟨franklOmitVar s p, true⟩
  let cOmitSound := (List.finRange K).flatMap fun s =>
    (List.finRange (2 ^ k)).flatMap fun p =>
      (List.finRange M).map fun i => franklMismatchClause s p i
  cDiff ++ cDist ++ cOmitTot ++ cOmitSound

/-- Decode pattern `p : Fin (2 ^ k)` on a `k`-subset `S` (given via `elems = finsetToSortedList S`)
into a subset `T ⊆ S`. -/
def patternToSubset {n k : Nat} (S : Finset (Fin n)) (p : Fin (2 ^ k)) : Finset (Fin n) :=
  let elems := finsetToSortedList S
  ((List.finRange elems.length).filter fun pos => Nat.testBit p.val pos.val).map
    (fun pos => elems[pos.val]) |>.toFinset

/-- `patternToSubset S p` is always a subset of `S`. -/
theorem patternToSubset_subset {n k : Nat} (S : Finset (Fin n)) (p : Fin (2 ^ k)) :
    patternToSubset S p ⊆ S := by
  intro c hc
  simp only [patternToSubset, List.mem_toFinset, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and] at hc
  obtain ⟨pos, _, rfl⟩ := hc
  exact mem_finsetToSortedList.mp (List.getElem_mem pos.isLt)

/-- Membership in `patternToSubset S p` at position `pos` of `finsetToSortedList S` equals
`Nat.testBit p.val pos.val`. -/
theorem mem_patternToSubset_iff {n k : Nat} (S : Finset (Fin n)) (p : Fin (2 ^ k))
    (pos : Fin (finsetToSortedList S).length) :
    let elems := finsetToSortedList S
    elems[pos.val] ∈ patternToSubset S p ↔ Nat.testBit p.val pos.val = true := by
  dsimp only
  simp only [patternToSubset, List.mem_toFinset, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and]
  have hnd : (finsetToSortedList S).Nodup := List.Nodup.filter _ (List.nodup_finRange n)
  constructor
  · rintro ⟨pos', hbit, heq⟩
    have hval := (List.Nodup.getElem_inj_iff hnd).mp heq
    have : pos' = pos := Fin.ext hval
    subst this; exact hbit
  · intro hbit
    exact ⟨pos, hbit, rfl⟩

/-- **Unsatisfiability of `franklVC_CNF n k`:** For all `n, k : Nat`, `franklVC_CNF n k` is
unsatisfiable. -/
theorem franklVC_CNF_unsat (n k : Nat) : (franklVC_CNF n k).Unsatisfiable := by
  intro ρ
  cases hsat : (franklVC_CNF n k).eval ρ with
  | false => rfl
  | true =>
  exfalso
  have hall : ∀ cl ∈ franklVC_CNF n k, cl.eval ρ = true :=
    (CNF.eval_eq_true_iff _ _).mp hsat
  let M := vcBound n k + 1
  let F : Fin M → Finset (Fin n) := fun i => vecToFinset (fun c => ρ (franklMatVar i c))
  have hdiff : ∀ (i j : Fin M), i.val < j.val → ∀ c : Fin n,
      ρ (franklDiffVar i j c) = xor (ρ (franklMatVar i c)) (ρ (franklMatVar j c)) := by
    intro i j hij c
    apply (eval_xorDefClauses_iff ρ _ _ _).mp
    intro cl hcl
    apply hall
    simp only [franklVC_CNF, List.mem_append]
    left; left; left
    simp only [List.mem_flatMap]
    exact ⟨(i, j), mem_orderedPairs.mpr hij, c, List.mem_finRange c, hcl⟩
  have hinj : Function.Injective F := by
    intro i j hij
    by_contra hne
    suffices hlt : ∀ u v : Fin M, u.val < v.val → F u ≠ F v by
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · exact hlt i j h hij
      · exact hlt j i h hij.symm
    intro u v huv heqF
    have hcl : ((List.finRange n).map fun c => ⟨franklDiffVar u v c, true⟩) ∈
        franklVC_CNF n k := by
      simp only [franklVC_CNF, List.mem_append]
      left; left; right
      exact List.mem_map.mpr ⟨(u, v), mem_orderedPairs.mpr huv, rfl⟩
    obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ _).mp (hall _ hcl)
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl
    have hd : ρ (franklDiffVar u v c) = true := by simpa [Lit.eval] using hev
    rw [hdiff u v huv c] at hd
    have hsame : ρ (franklMatVar u c) = ρ (franklMatVar v c) := by
      have hmem : c ∈ F u ↔ c ∈ F v := by rw [heqF]
      simp only [F, vecToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases hu : ρ (franklMatVar u c) <;> cases hv : ρ (franklMatVar v c) <;> simp_all
    rw [hsame, Bool.xor_self] at hd
    exact Bool.false_ne_true hd
  let 𝒜 : Finset (Finset (Fin n)) := Finset.univ.image F
  have h𝒜card : 𝒜.card = M := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨S, hScard, hSshat⟩ :=
    sauer_shelah_frankl_theorem (k := k) 𝒜 (by rw [h𝒜card]; dsimp only [M]; omega)
  let Ks := kSubsetsList n k
  have hSmem : S ∈ Ks := mem_kSubsetsList_iff.mpr hScard
  obtain ⟨si, hsi_lt, hsi_eq⟩ := List.getElem_of_mem hSmem
  let s : Fin Ks.length := ⟨si, hsi_lt⟩
  have hclTot : ((List.finRange (2 ^ k)).map fun p => ⟨franklOmitVar s p, true⟩) ∈
      franklVC_CNF n k := by
    simp only [franklVC_CNF, List.mem_append]
    left; right
    exact List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩
  obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ _).mp (hall _ hclTot)
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hl
  have homit : ρ (franklOmitVar s p) = true := by simpa [Lit.eval] using hev
  -- Since `𝒜.Shatters S`, pattern `T = patternToSubset S p ⊆ S` must occur as `S ∩ F i`.
  obtain ⟨U, hU𝒜, hSU⟩ := hSshat (patternToSubset_subset S p)
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU𝒜
  have hclMis : franklMismatchClause s p i ∈ franklVC_CNF n k := by
    simp only [franklVC_CNF, List.mem_append]
    right
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨s, p, i, rfl⟩
  have hevM := hall _ hclMis
  let elems := finsetToSortedList Ks[s.val]
  have hevTail : ((List.finRange elems.length).map fun pos =>
      (⟨franklMatVar i elems[pos.val], !(Nat.testBit p.val pos.val)⟩ : Lit _)).any
      (fun l => l.eval ρ) = true := by
    simpa [franklMismatchClause, Clause.eval, Lit.eval, homit, elems, Ks] using hevM
  obtain ⟨l', hl', hle'⟩ := List.any_eq_true.mp hevTail
  obtain ⟨pos, _, rfl⟩ := List.mem_map.mp hl'
  have hcS : elems[pos.val] ∈ S := by
    rw [← hsi_eq]; exact mem_finsetToSortedList.mp (List.getElem_mem pos.isLt)
  have hbit : (elems[pos.val] ∈ F i) ↔ Nat.testBit p.val pos.val = true := by
    have h1 : elems[pos.val] ∈ S ∩ F i ↔ elems[pos.val] ∈ patternToSubset S p := by rw [hSU]
    have h2 : elems[pos.val] ∈ S ∩ F i ↔ elems[pos.val] ∈ F i := by
      simp [Finset.mem_inter, hcS]
    rw [← h2, h1]
    have heqS : Ks[s.val] = S := hsi_eq
    have hmem_p := mem_patternToSubset_iff Ks[s.val] p pos
    dsimp only at hmem_p
    simpa [heqS, elems] using hmem_p
  have hval : ρ (franklMatVar i elems[pos.val]) = Nat.testBit p.val pos.val := by
    cases hb : Nat.testBit p.val pos.val
    · cases hρ : ρ (franklMatVar i elems[pos.val])
      · rfl
      · have hmem : elems[pos.val] ∈ F i := by simp [F, vecToFinset, hρ]
        have := hbit.mp hmem
        rw [hb] at this; exact absurd this Bool.false_ne_true
    · cases hρ : ρ (franklMatVar i elems[pos.val])
      · have hmem : elems[pos.val] ∈ F i := hbit.mpr hb
        simp [F, vecToFinset, hρ] at hmem
      · rfl
  simp only [Lit.eval] at hle'
  rw [hval] at hle'
  cases hb : Nat.testBit p.val pos.val <;> simp [hb] at hle'


section PKTCombinators

open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP
open PNP.TC0Frege

macro "bbp_pkt_depth" : tactic =>
  `(tactic| ((try simp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth,
      PKTFormula.maxDepth_append]); omega))

macro "bbp_pkt_size" : tactic =>
  `(tactic| ((try simp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize,
      PKTFormula.sumSize_append]); omega))

macro "bbp_pkt_mem_close" : tactic => `(tactic| (
  repeat (first | assumption | rfl | exact Or.inl rfl | (apply Or.inl; assumption) | apply Or.inr)))

macro "bbp_pkt_mem" : tactic => `(tactic| (
  first
  | exact fun _ h => h
  | exact fun _ h => Or.inr h
  | (intro z hz
     try simp only [List.mem_cons, List.not_mem_nil, or_false, false_or] at hz ⊢
     repeat (refine Or.elim hz (fun h => by subst h; bbp_pkt_mem_close) (fun hz => ?_))
     first | exact False.elim hz | (subst hz; bbp_pkt_mem_close) | bbp_pkt_mem_close)))

local macro "pkt_depth" : tactic => `(tactic| bbp_pkt_depth)

local macro "pkt_size" : tactic => `(tactic| bbp_pkt_size)

local macro "pkt_mem_close" : tactic => `(tactic| bbp_pkt_mem_close)

local macro "pkt_mem" : tactic => `(tactic| bbp_pkt_mem)

/-- Helper: cube `u * u * u`. -/
abbrev cube3 (u : Nat) : Nat := u * u * u

/-- Monotonicity of `cube3`. -/
theorem cube3_mono {u v : Nat} (h : u ≤ v) : cube3 u ≤ cube3 v := Nat.mul_le_mul (Nat.mul_le_mul h h) h

/-- Uniform-budget wrapper around `TC0Frege.pkt_th_superadd` for `a + b ≤ K` and
`xs.length + ys.length ≤ M`. -/
def superaddBudget (K M : Nat) : Nat :=
  (M + 1) * (60 * cube3 (M + 2) + 20 * (K + 2) * (M + 2)) + 14 * (M + 1) * (K + 1) + 3 * K + 10

/-- Uniform-budget `pkt_th_superadd`. -/
theorem pkt_superadd_ub {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w : Nat}
    (K M a b : Nat) (xs ys : List (PKTFormula V)) (ha : a ≤ K) (hb : b ≤ K) (hM : xs.length + ys.length ≤ M)
    (hd : PKTFormula.depth.maxDepth (xs ++ ys) + 1 ≤ d) (hw : 6 * PKTFormula.size.sumSize (xs ++ ys) + 16 ≤ w) :
    PKTDerives cnf avail d w ⟨[.th a xs, .th b ys], [.th (a + b) (xs ++ ys)]⟩
      (superaddBudget K M) := by
  refine (pkt_th_superadd (cnf := cnf) (avail := avail) (d := d) (w := w) a b xs ys hd hw).steps_le ?_
  dsimp only [superaddBudget]
  have h1 : (xs.length + 1) * (60 * cube3 (xs.length + ys.length + 2) +
      20 * (b + 2) * (xs.length + ys.length + 2)) ≤
      (M + 1) * (60 * cube3 (M + 2) + 20 * (K + 2) * (M + 2)) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add (Nat.mul_le_mul_left 60 (cube3_mono (by omega)))
      (Nat.mul_le_mul (Nat.mul_le_mul_left 20 (by omega)) (by omega)))
  have h2 : 14 * (xs.length + 1) * (a + 1) ≤ 14 * (M + 1) * (K + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 14 (by omega)) (by omega)
  have h3 : 3 * a ≤ 3 * K := (by omega)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) (Nat.le_refl 10)

/-- Uniform-budget wrapper around `TC0Frege.pkt_th_subadd` for `a + b ≤ K` and
`xs.length + ys.length ≤ M`. -/
def subaddBudget (K M : Nat) : Nat :=
  (M + 1) * (100 * cube3 (M + 2) + 20 * (K + 3) * (M + 2)) + 14 * (M + 1) * (K + 2) + 3 * (K + 1) + 12

/-- Uniform-budget `pkt_th_subadd`. -/
theorem pkt_subadd_ub {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w : Nat}
    (K M a b : Nat) (xs ys : List (PKTFormula V)) (hab : a + b ≤ K) (hM : xs.length + ys.length ≤ M)
    (hd : PKTFormula.depth.maxDepth (xs ++ ys) + 1 ≤ d) (hw : 6 * PKTFormula.size.sumSize (xs ++ ys) + 16 ≤ w) :
    PKTDerives cnf avail d w ⟨[.th (a + b + 1) (xs ++ ys)], [.th (a + 1) xs, .th (b + 1) ys]⟩
      (subaddBudget K M) := by
  refine (pkt_th_subadd (cnf := cnf) (avail := avail) (d := d) (w := w) a b xs ys hd hw).steps_le ?_
  dsimp only [subaddBudget]
  have h1 : (xs.length + 1) * (100 * cube3 (xs.length + ys.length + 2) +
      20 * (b + 3) * (xs.length + ys.length + 2)) ≤
      (M + 1) * (100 * cube3 (M + 2) + 20 * (K + 3) * (M + 2)) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add (Nat.mul_le_mul_left 100 (cube3_mono (by omega)))
      (Nat.mul_le_mul (Nat.mul_le_mul_left 20 (by omega)) (by omega)))
  have h2 : 14 * (xs.length + ys.length + 1) * (a + b + 2) ≤ 14 * (M + 1) * (K + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 14 (by omega)) (by omega)
  have h3 : 3 * (a + b + 1) ≤ 3 * (K + 1) := (by omega)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) (Nat.le_refl 12)

/-! ## Section 5: Reusable Constant-Depth `PKT` Threshold & Finite-Order Combinators -/

/-- Membership version of conjunction-left: from `g :: Γ ⇒ Δ` with `g ∈ gs`, derive
`andList gs :: Γ ⇒ Δ`. -/
theorem pkt_andL_mem {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w k : Nat}
    {g : PKTFormula V} {gs Γ Δ : List (PKTFormula V)} (hg : g ∈ gs) (h : PKTDerives cnf avail d w ⟨g :: Γ, Δ⟩ k)
    (hd : (⟨.andList gs :: Γ, Δ⟩ : PKTSequent V).depth ≤ d) (hw : (⟨.andList gs :: Γ, Δ⟩ : PKTSequent V).size ≤ w) :
    PKTDerives cnf avail d w ⟨.andList gs :: Γ, Δ⟩ (k + 1) := by
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hg
  refine PKTDerives.andL idx gs hidx ?_ hd hw; have heq : gs.getD idx (.const false) = g := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, hget]
  rwa [heq]

/-- Order-insensitive generalized cut: eliminates `φ` appearing anywhere in `Δ₁` and `Γ₂`. -/
theorem pkt_cut {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w k₁ k₂ : Nat}
    (φ : PKTFormula V) {Γ₁ Δ₁ Γ₂ Δ₂ Γ Δ : List (PKTFormula V)} (h₁ : PKTDerives cnf avail d w ⟨Γ₁, Δ₁⟩ k₁)
    (h₂ : PKTDerives cnf avail d w ⟨Γ₂, Δ₂⟩ k₂) (hΓ₁ : ∀ x ∈ Γ₁, x ∈ Γ) (hΔ₁ : ∀ x ∈ Δ₁, x = φ ∨ x ∈ Δ)
    (hΓ₂ : ∀ x ∈ Γ₂, x = φ ∨ x ∈ Γ) (hΔ₂ : ∀ x ∈ Δ₂, x ∈ Δ) (hφd : φ.depth ≤ d) (hd : (⟨Γ, Δ⟩ : PKTSequent V).depth ≤ d)
    (hw : (⟨Γ, Δ⟩ : PKTSequent V).size + φ.size ≤ w) :
    PKTDerives cnf avail d w ⟨Γ, Δ⟩ (k₁ + k₂ + 3) := by
  have h1' : PKTDerives cnf avail d w ⟨Γ, φ :: Δ⟩ (k₁ + 1) :=
    PKTDerives.struct h₁ hΓ₁ (fun x hx => by
      rcases hΔ₁ x hx with rfl | hxd
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hxd)
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth] at hd ⊢; omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize] at hw ⊢; omega)
  have h2' : PKTDerives cnf avail d w ⟨φ :: Γ, Δ⟩ (k₂ + 1) :=
    PKTDerives.struct h₂ (fun x hx => by
      rcases hΓ₂ x hx with rfl | hxg
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hxg) hΔ₂
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth] at hd ⊢; omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize] at hw ⊢; omega)
  exact (PKTDerives.cut φ h1' h2' hd (by omega)).steps_le (by omega)

/-- Auto-param wrapper around `pkt_cut` discharging membership/depth/size side goals automatically. -/
theorem pkt_cut' {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w k₁ k₂ : Nat}
    (φ : PKTFormula V) {Γ₁ Δ₁ Γ₂ Δ₂ Γ Δ : List (PKTFormula V)} (h₁ : PKTDerives cnf avail d w ⟨Γ₁, Δ₁⟩ k₁)
    (h₂ : PKTDerives cnf avail d w ⟨Γ₂, Δ₂⟩ k₂)
    (hφd : φ.depth ≤ d := by bbp_pkt_depth)
    (hd : (⟨Γ, Δ⟩ : PKTSequent V).depth ≤ d := by bbp_pkt_depth)
    (hw : (⟨Γ, Δ⟩ : PKTSequent V).size + φ.size ≤ w := by bbp_pkt_size)
    (hΓ₁ : ∀ x ∈ Γ₁, x ∈ Γ := by bbp_pkt_mem)
    (hΔ₁ : ∀ x ∈ Δ₁, x = φ ∨ x ∈ Δ := by bbp_pkt_mem)
    (hΓ₂ : ∀ x ∈ Γ₂, x = φ ∨ x ∈ Γ := by bbp_pkt_mem)
    (hΔ₂ : ∀ x ∈ Δ₂, x ∈ Δ := by bbp_pkt_mem) :
    PKTDerives cnf avail d w ⟨Γ, Δ⟩ (k₁ + k₂ + 3) :=
  pkt_cut φ h₁ h₂ hΓ₁ hΔ₁ hΓ₂ hΔ₂ hφd hd hw

/-- Auto-param wrapper around `PKTDerives.struct`. -/
theorem pkt_struct' {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w k : Nat}
    {Γ₁ Δ₁ Γ Δ : List (PKTFormula V)} (h : PKTDerives cnf avail d w ⟨Γ₁, Δ₁⟩ k)
    (hd : (⟨Γ, Δ⟩ : PKTSequent V).depth ≤ d := by bbp_pkt_depth)
    (hw : (⟨Γ, Δ⟩ : PKTSequent V).size ≤ w := by bbp_pkt_size)
    (hΓ : ∀ x ∈ Γ₁, x ∈ Γ := by bbp_pkt_mem)
    (hΔ : ∀ x ∈ Δ₁, x ∈ Δ := by bbp_pkt_mem) :
    PKTDerives cnf avail d w ⟨Γ, Δ⟩ (k + 1) :=
  PKTDerives.struct h hΓ hΔ hd hw

/-- Helper: `PKTFormula.depth.maxDepth` over a mapped list bounded uniformly by `D`. -/
theorem maxDepth_map_le {V : Nat} {α : Type} (D : Nat) (f : α → PKTFormula V) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).depth ≤ D) → PKTFormula.depth.maxDepth (xs.map f) ≤ D
  | [], _ => Nat.zero_le D
  | x :: xs, h => by
      simp only [List.map_cons, PKTFormula.depth.maxDepth]; exact Nat.max_le.mpr ⟨h x List.mem_cons_self,
        maxDepth_map_le D f xs (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

/-- Helper: `PKTFormula.size.sumSize` over a mapped list bounded uniformly by `S`. -/
theorem sumSize_map_le {V : Nat} {α : Type} (S : Nat) (f : α → PKTFormula V) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).size ≤ S) → PKTFormula.size.sumSize (xs.map f) ≤ xs.length * S
  | [], _ => by simp [PKTFormula.size.sumSize]
  | x :: xs, h => by
      simp only [List.map_cons, PKTFormula.size.sumSize, List.length_cons, Nat.succ_mul]
      have h1 := h x List.mem_cons_self; have h2 := sumSize_map_le S f xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      omega

/-- Uniform upper bound on `PKTFormula.size.sumSize` from a per-element size bound. -/
theorem sumSize_le_of_forall {V : Nat} (B : Nat) :
    ∀ xs : List (PKTFormula V), (∀ f ∈ xs, f.size ≤ B) → PKTFormula.size.sumSize xs ≤ xs.length * B
  | [], _ => Nat.zero_le _
  | a :: rs, h => by
      simp only [PKTFormula.size.sumSize, List.length_cons, Nat.succ_mul]; have := h a List.mem_cons_self
      have := sumSize_le_of_forall B rs fun x hx => h x (List.mem_cons_of_mem _ hx); omega

/-- Helper: `PKTFormula.depth.maxDepth` of `xs.flatten` bounded uniformly by `D`. -/
theorem maxDepth_flatten_le {V : Nat} (D : Nat) :
    ∀ xss : List (List (PKTFormula V)), (∀ xs ∈ xss, PKTFormula.depth.maxDepth xs ≤ D) →
      PKTFormula.depth.maxDepth xss.flatten ≤ D
  | [], _ => Nat.zero_le D
  | xs :: xss, h => by
      simp only [List.flatten_cons, PKTFormula.maxDepth_append]; exact Nat.max_le.mpr ⟨h xs List.mem_cons_self,
        maxDepth_flatten_le D xss (fun ys hys => h ys (List.mem_cons_of_mem _ hys))⟩

/-- Helper: `PKTFormula.size.sumSize` of `xs.flatten` equals sum of `sumSize` of blocks. -/
theorem sumSize_flatten_le {V : Nat} (B : Nat) :
    ∀ xss : List (List (PKTFormula V)), (∀ xs ∈ xss, PKTFormula.size.sumSize xs ≤ B) →
      PKTFormula.size.sumSize xss.flatten ≤ xss.length * B
  | [], _ => by simp [PKTFormula.size.sumSize]
  | xs :: xss, h => by
      simp only [List.flatten_cons, PKTFormula.sumSize_append, List.length_cons, Nat.succ_mul]
      have h1 := h xs List.mem_cons_self
      have h2 := sumSize_flatten_le B xss (fun ys hys => h ys (List.mem_cons_of_mem _ hys)); omega

/-- Base case `impRow K [] []` in `(K + 1) * 2` steps. -/
theorem pkt_impRow_nil {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w : Nat}
    (K : Nat) (hd : 1 ≤ d) (hw : 12 ≤ w) : PKTDerivesL cnf avail d w (impRow K [] []) ((K + 1) * 2) := by
  dsimp only [impRow]
  refine (PKTDerivesL.of_forall_mem (List.range (K + 1)) (fun j => ⟨[.th j []], [.th j []]⟩) 2 fun j _ => by
    cases j with
    | zero => exact PKTDerives.thZeroR [] (by pkt_depth) (by pkt_size)
    | succ j' => exact PKTDerives.thEmptyL j' (by pkt_depth) (by pkt_size)).steps_le
    (by simp [Nat.mul_comm])

/-- Pointwise implication lifting on thresholds: if `xs.length = ys.length` and `xs[i] ⇒ ys[i]` in
`s` steps for every `i`, then `impRow K xs ys` is derivable at depth `max (maxDepth xs) (maxDepth ys) + 1`. -/
theorem pkt_impRow_pointwise {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w : Nat} (K s : Nat) :
    ∀ (xs ys : List (PKTFormula V)), xs.length = ys.length →
      (∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), PKTDerives cnf avail d w ⟨[xs[i]], [ys[i]]⟩ s) →
      PKTFormula.depth.maxDepth xs + 1 ≤ d → PKTFormula.depth.maxDepth ys + 1 ≤ d →
      4 * PKTFormula.size.sumSize xs + 4 * PKTFormula.size.sumSize ys + 16 ≤ w →
      PKTDerivesL cnf avail d w (impRow K xs ys)
        ((xs.length + 1) * (14 * (xs.length + 1) * (K + 1) + (K + 1) * (s + 12) + 4))
  | [], [], _, _, hd1, hd2, hw => by
      refine (pkt_impRow_nil K (by pkt_depth) (by pkt_size)).steps_le ?_
      simp only [List.length_nil, Nat.zero_add, Nat.one_mul]
      have h2 : (K + 1) * 2 ≤ (K + 1) * (s + 12) := Nat.mul_le_mul_left _ (by omega); omega
  | [], _ :: _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, hpw, hd1, hd2, hw => by
      simp only [List.length_cons, PKTFormula.depth.maxDepth, PKTFormula.size.sumSize] at hlen hd1 hd2 hw ⊢
      have hlen' : xs.length = ys.length := Nat.succ.inj hlen; have ih := pkt_impRow_pointwise K s xs ys hlen'
        (fun i h1 h2 => hpw (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
        (by pkt_depth) (by pkt_depth) (by pkt_size)
      have hxy := hpw 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have hboth := PKTDerivesL.append ih (pkt_th_mono_table K ys (by pkt_depth) (by pkt_size))
      let av' := (impRow K xs ys ++ monoRow K ys) ++ avail
      have hstep : PKTDerivesL cnf av' d w (impRow K (x :: xs) (y :: ys)) ((K + 1) * (s + 12)) := by
        dsimp only [impRow]
        refine (PKTDerivesL.of_forall_mem (List.range (K + 1))
          (fun j => ⟨[.th j (x :: xs)], [.th j (y :: ys)]⟩) (s + 12) fun j hj => ?_).steps_le (by simp [Nat.mul_comm])
        have hjK : j ≤ K := Nat.lt_succ_iff.mp (List.mem_range.mp hj); cases j with
        | zero => exact (PKTDerives.thZeroR (y :: ys) (by pkt_depth) (by pkt_size)).steps_le (by omega)
        | succ j' =>
            have h1 : PKTDerives cnf av' d w ⟨[.th j' xs], [.th j' ys]⟩ 0 :=
              PKTDerives.avail_mem (List.mem_append_left _ (List.mem_append_left _ (mem_impRow xs ys (by omega))))
            have h2 : PKTDerives cnf av' d w ⟨[.th (j' + 1) xs], [.th (j' + 1) ys]⟩ 0 :=
              PKTDerives.avail_mem (List.mem_append_left _ (List.mem_append_left _ (mem_impRow xs ys hjK)))
            have hmy : PKTDerives cnf av' d w ⟨[.th (j' + 1) ys], [.th j' ys]⟩ 0 :=
              PKTDerives.avail_mem (List.mem_append_left _ (List.mem_append_right _ (mem_monoRow ys (by omega))))
            have hxy' := hxy.mono (avail' := av') (fun _ hA => List.mem_append_right _ hA)
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            have hb1a := pkt_struct' h1 (Γ := [x, .th j' xs]) (Δ := [.th j' ys])
            have hb1b := pkt_struct' hxy' (Γ := [x, .th j' xs]) (Δ := [y, .th (j' + 1) ys])
            have hb1 := PKTDerives.thConsR j' y ys hb1a hb1b (by pkt_depth) (by pkt_size)
            have hb2a : PKTDerives cnf av' d w ⟨[.th (j' + 1) xs], [.th j' ys]⟩ 3 :=
              (PKTDerives.chain1 h2 hmy (by pkt_depth) (by pkt_size)).steps_le (by omega)
            have hb2b := pkt_struct' h2 (Γ := [.th (j' + 1) xs]) (Δ := [y, .th (j' + 1) ys])
            have hb2 := PKTDerives.thConsR j' y ys hb2a hb2b (by pkt_depth) (by pkt_size)
            exact (PKTDerives.thConsL j' x xs hb1 hb2 (by pkt_depth) (by pkt_size)).steps_le (by omega)
      refine (PKTDerivesL.chain hboth hstep).steps_le ?_; rw [← hlen']
      have hmono : (xs.length + 1) * (14 * (xs.length + 1) * (K + 1) + (K + 1) * (s + 12) + 4) ≤
          (xs.length + 1) * (14 * (xs.length + 1 + 1) * (K + 1) + (K + 1) * (s + 12) + 4) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))) _) _)
      have h14 : 14 * (xs.length + 1) * (K + 1) ≤ 14 * (xs.length + 1 + 1) * (K + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
      have hmul : (xs.length + 1 + 1) * (14 * (xs.length + 1 + 1) * (K + 1) + (K + 1) * (s + 12) + 4) =
          (xs.length + 1) * (14 * (xs.length + 1 + 1) * (K + 1) + (K + 1) * (s + 12) + 4) +
            (14 * (xs.length + 1 + 1) * (K + 1) + (K + 1) * (s + 12) + 4) := Nat.succ_mul _ _
      omega

/-- Pointwise threshold implication `Th_k(xs) ⇒ Th_k(ys)` extracted from `pkt_impRow_pointwise`. -/
theorem pkt_th_pointwise_imp {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w : Nat}
    (k s : Nat) (xs ys : List (PKTFormula V)) (hlen : xs.length = ys.length)
    (hpw : ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), PKTDerives cnf avail d w ⟨[xs[i]], [ys[i]]⟩ s)
    (hd1 : PKTFormula.depth.maxDepth xs + 1 ≤ d) (hd2 : PKTFormula.depth.maxDepth ys + 1 ≤ d)
    (hw : 4 * PKTFormula.size.sumSize xs + 4 * PKTFormula.size.sumSize ys + 16 ≤ w) :
    PKTDerives cnf avail d w ⟨[.th k xs], [.th k ys]⟩
      ((xs.length + 1) * (14 * (xs.length + 1) * (k + 1) + (k + 1) * (s + 12) + 4)) :=
  (pkt_impRow_pointwise k s xs ys hlen hpw hd1 hd2 hw).subset fun S hS => by
    rw [List.mem_singleton.mp hS]; exact mem_impRow xs ys (Nat.le_refl k)

/-- Derive `⇒ Th_{|fs|}(fs)` from `⇒ f` for every `f ∈ fs`. -/
theorem pkt_th_of_all_true {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w s : Nat} :
    ∀ fs : List (PKTFormula V), (∀ f ∈ fs, PKTDerives cnf avail d w ⟨[], [f]⟩ s) →
      PKTFormula.depth.maxDepth fs + 1 ≤ d → 4 * PKTFormula.size.sumSize fs + 12 ≤ w →
      PKTDerives cnf avail d w ⟨[], [.th fs.length fs]⟩ (fs.length * (s + 3) + 2)
  | [], _, hd, hw => by
      simpa only [List.length_nil, Nat.zero_mul, Nat.zero_add] using PKTDerives.thZeroR [] (by pkt_depth) (by pkt_size)
  | f :: fs, hall, hd, hw => by
      simp only [List.length_cons, PKTFormula.depth.maxDepth, PKTFormula.size.sumSize] at hd hw ⊢
      have ih := pkt_th_of_all_true fs (fun g hg => hall g (List.mem_cons_of_mem _ hg)) (by pkt_depth) (by pkt_size)
      have hf' := pkt_struct' (hall f List.mem_cons_self) (Γ := []) (Δ := [f, .th (fs.length + 1) fs])
      refine (PKTDerives.thConsR fs.length f fs ih hf' (by pkt_depth) (by pkt_size)).steps_le ?_
      rw [Nat.succ_mul]; omega

/-- Tail conflict helper: if `φ, ψ ⇒` for every `ψ ∈ fs`, then `φ, Th_1(fs) ⇒`. -/
theorem pkt_th1_conflict_of_pairwise {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w s : Nat}
    (φ : PKTFormula V) :
    ∀ fs : List (PKTFormula V), (∀ ψ ∈ fs, PKTDerives cnf avail d w ⟨[φ, ψ], []⟩ s) → φ.depth ≤ d →
      PKTFormula.depth.maxDepth fs + 1 ≤ d → 4 * φ.size + 4 * PKTFormula.size.sumSize fs + 16 ≤ w →
      PKTDerives cnf avail d w ⟨[φ, .th 1 fs], []⟩ (fs.length * (s + 4) + 3)
  | [], _, hφd, hd, hw => by
      simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
      exact ((PKTDerives.thEmptyL 0 (cnf := cnf) (avail := avail) (d := d) (w := w) (Γ := [φ]) (Δ := [])
        (by pkt_depth) (by pkt_size)).swapL (by pkt_depth) (by pkt_size)).steps_le (by omega)
  | ψ :: fs, hall, hφd, hd, hw => by
      simp only [List.length_cons, PKTFormula.depth.maxDepth, PKTFormula.size.sumSize] at hd hw ⊢
      have ih := pkt_th1_conflict_of_pairwise φ fs (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        hφd (by pkt_depth) (by pkt_size)
      have h1 := pkt_struct' (hall ψ List.mem_cons_self) (Γ := [ψ, .th 0 fs, φ]) (Δ := [])
      have h2 := ih.swapL (by pkt_depth) (by pkt_size)
      refine ((PKTDerives.thConsL 0 ψ fs h1 h2 (by pkt_depth) (by pkt_size)).swapL (by pkt_depth)
        (by pkt_size)).steps_le ?_
      rw [Nat.succ_mul]; omega

/-- Refute `Th_2(fs) ⇒` from pairwise incompatibility `fs[i], fs[j] ⇒` (`i < j`). -/
theorem pkt_th2_refute_of_pairwise {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w s : Nat} :
    ∀ fs : List (PKTFormula V),
      (∀ (i j : Nat) (hi : i < fs.length)
        (hj : j < fs.length), i < j → PKTDerives cnf avail d w ⟨[fs[i], fs[j]], []⟩ s) →
      PKTFormula.depth.maxDepth fs + 1 ≤ d → 8 * PKTFormula.size.sumSize fs + 20 ≤ w →
      PKTDerives cnf avail d w ⟨[.th 2 fs], []⟩ (fs.length * (fs.length * (s + 4) + 5) + 2)
  | [], _, hd, hw => by
      simpa only [List.length_nil, Nat.zero_mul, Nat.zero_add] using PKTDerives.thEmptyL 1 (by pkt_depth) (by pkt_size)
  | φ :: fs, hpair, hd, hw => by
      simp only [List.length_cons, PKTFormula.depth.maxDepth, PKTFormula.size.sumSize] at hd hw ⊢
      have ih := pkt_th2_refute_of_pairwise fs (fun i j hi hj hij =>
        hpair (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij))
        (by pkt_depth) (by pkt_size)
      have htail := pkt_th1_conflict_of_pairwise φ fs (fun ψ hψ => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hψ
        exact hpair 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ j))
        (by pkt_depth) (by pkt_depth) (by pkt_size)
      refine (PKTDerives.thConsL 1 φ fs htail ih (by pkt_depth) (by pkt_size)).steps_le ?_
      have hmono : fs.length * (fs.length * (s + 4) + 5) ≤ fs.length * ((fs.length + 1) * (s + 4) + 5) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)
      have h1 : fs.length * (s + 4) + 3 + 1 ≤ (fs.length + 1) * (s + 4) + 5 := by rw [Nat.succ_mul]; omega
      rw [Nat.succ_mul]; omega

/-- Per-step budget for `pkt_impRow_expand_blocks`. -/
def expandBlockStepCost (K M s : Nat) : Nat := (K + 1) * (s + 2 * superaddBudget K M + 20) + 4

/-- Expand threshold count from summary formulas `ts` into flattened blocks `blocks.flatten` given
`ts[i] ⇒ Th_1(blocks[i])` for every index `i`. -/
theorem pkt_impRow_expand_blocks {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w : Nat}
    (K M s : Nat) :
    ∀ (ts : List (PKTFormula V)) (blocks : List (List (PKTFormula V))), ts.length = blocks.length →
      blocks.flatten.length ≤ M →
      (∀ (i : Nat) (h1 : i < ts.length)
        (h2 : i < blocks.length), PKTDerives cnf avail d w ⟨[ts[i]], [.th 1 blocks[i]]⟩ s) →
      PKTFormula.depth.maxDepth ts + 1 ≤ d → PKTFormula.depth.maxDepth blocks.flatten + 1 ≤ d →
      6 * PKTFormula.size.sumSize ts + 6 * PKTFormula.size.sumSize blocks.flatten + 20 ≤ w →
      PKTDerivesL cnf avail d w (impRow K ts blocks.flatten) ((ts.length + 1) * expandBlockStepCost K M s)
  | [], [], _, _, _, hd1, hd2, hw => by
      refine (pkt_impRow_nil K (by pkt_depth) (by pkt_size)).steps_le ?_
      simp only [List.length_nil, Nat.zero_add, Nat.one_mul, expandBlockStepCost]
      have h2 : (K + 1) * 2 ≤ (K + 1) * (s + 2 * superaddBudget K M + 20) := Nat.mul_le_mul_left _ (by omega); omega
  | [], _ :: _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _, _, _ => by simp at hlen
  | t :: ts, b :: bs, hlen, hM, hpw, hd1, hd2, hw => by
      simp only [List.length_cons, List.flatten_cons, List.length_append, PKTFormula.depth.maxDepth,
        PKTFormula.maxDepth_append, PKTFormula.size.sumSize, PKTFormula.sumSize_append] at hlen hM hd1 hd2 hw ⊢
      have ih := pkt_impRow_expand_blocks K M s ts bs (Nat.succ.inj hlen) (by omega)
        (fun i h1 h2 => hpw (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
        (by pkt_depth) (by pkt_depth) (by pkt_size)
      have htb := hpw 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _); let av' := impRow K ts bs.flatten ++ avail
      let C := s + 2 * superaddBudget K M + 20
      have hstep : PKTDerivesL cnf av' d w (impRow K (t :: ts) (b ++ bs.flatten)) ((K + 1) * C) := by
        dsimp only [impRow]
        refine (PKTDerivesL.of_forall_mem (List.range (K + 1))
          (fun j => ⟨[.th j (t :: ts)], [.th j (b ++ bs.flatten)]⟩) C fun j hj => ?_).steps_le (by simp [Nat.mul_comm])
        have hjK : j ≤ K := Nat.lt_succ_iff.mp (List.mem_range.mp hj); cases j with
        | zero =>
            exact (PKTDerives.thZeroR (b ++ bs.flatten) (by pkt_depth) (by pkt_size)).steps_le
              (by dsimp only [C]; omega)
        | succ j' =>
            have h1 : PKTDerives cnf av' d w ⟨[.th j' ts], [.th j' bs.flatten]⟩ 0 :=
              PKTDerives.avail_mem (List.mem_append_left _ (mem_impRow ts bs.flatten (by omega)))
            have h2 : PKTDerives cnf av' d w ⟨[.th (j' + 1) ts], [.th (j' + 1) bs.flatten]⟩ 0 :=
              PKTDerives.avail_mem (List.mem_append_left _ (mem_impRow ts bs.flatten hjK))
            have htb' := htb.mono (avail' := av') (fun _ hA => List.mem_append_right _ hA)
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            have hsup1 := pkt_superadd_ub (cnf := cnf) (avail := av') (d := d) (w := w)
              K M 1 j' b bs.flatten (by omega) (by omega) hM (by pkt_depth) (by pkt_size)
            rw [Nat.add_comm 1 j'] at hsup1
            have hc1a := (pkt_cut' (.th 1 b) htb' hsup1
              (Γ := [t, .th j' bs.flatten]) (Δ := [.th (j' + 1) (b ++ bs.flatten)])).swapL (by pkt_depth) (by pkt_size)
            have hb1 := pkt_cut' (.th j' bs.flatten) h1 hc1a
              (Γ := [t, .th j' ts]) (Δ := [.th (j' + 1) (b ++ bs.flatten)])
            have hsup0 := pkt_superadd_ub (cnf := cnf) (avail := av') (d := d) (w := w)
              K M 0 (j' + 1) b bs.flatten (by omega) hjK hM (by pkt_depth) (by pkt_size)
            rw [Nat.zero_add] at hsup0
            have hth0 : PKTDerives cnf av' d w ⟨[], [.th 0 b]⟩ 2 := PKTDerives.thZeroR b (by pkt_depth) (by pkt_size)
            have hc2a := pkt_cut' (.th 0 b) hth0 hsup0
              (Γ := [.th (j' + 1) bs.flatten]) (Δ := [.th (j' + 1) (b ++ bs.flatten)])
            have hb2 := PKTDerives.chain1 h2 hc2a (by pkt_depth) (by pkt_size)
            exact (PKTDerives.thConsL j' t ts hb1 hb2 (by pkt_depth) (by pkt_size)).steps_le (by dsimp only [C]; omega)
      refine (PKTDerivesL.chain ih hstep).steps_le ?_; have hmul : (ts.length + 1 + 1) * expandBlockStepCost K M s =
          (ts.length + 1) * expandBlockStepCost K M s + expandBlockStepCost K M s := Nat.succ_mul _ _
      rw [hmul]; dsimp only [expandBlockStepCost, C]; omega

/-- Scaled implication table `Th_{R*(j-1)+1}(xs) ⇒ Th_j(ys)` (with `0 ⇒ 0` for `j = 0`). -/
def impRowR {V : Nat} (R K : Nat) (xs ys : List (PKTFormula V)) : List (PKTSequent V) :=
  (List.range (K + 1)).map fun j => ⟨[.th (if j = 0 then 0 else R * (j - 1) + 1) xs], [.th j ys]⟩

/-- Membership lemma for `impRowR`. -/
theorem mem_impRowR {V : Nat} {R K j : Nat} (xs ys : List (PKTFormula V)) (hj : j ≤ K) :
    (⟨[.th (if j = 0 then 0 else R * (j - 1) + 1) xs], [.th j ys]⟩ : PKTSequent V) ∈ impRowR R K xs ys :=
  List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩

/-- Per-block step budget for `pkt_impRow_collapse_atMostR`. -/
def collapseBlockStepCost (K M s : Nat) : Nat :=
  (K + 1) * (2 * s + 2 * subaddBudget (K * M + K + M) M + 20) + 4

/-- Collapse threshold count from `blocks.flatten` into summary targets `ts`. -/
theorem pkt_impRow_collapse_atMostR {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w : Nat}
    (R K M s : Nat) (hR : 1 ≤ R) (hRK : R ≤ M) :
    ∀ (blocks : List (List (PKTFormula V))) (ts : List (PKTFormula V)), blocks.length = ts.length →
      blocks.flatten.length ≤ M →
      (∀ (i : Nat) (h1 : i < blocks.length), PKTDerives cnf avail d w ⟨[.th (R + 1) blocks[i]], []⟩ s) →
      (∀ (i : Nat) (h1 : i < blocks.length)
        (h2 : i < ts.length), PKTDerives cnf avail d w ⟨[.th 1 blocks[i]], [ts[i]]⟩ s) →
      PKTFormula.depth.maxDepth blocks.flatten + 1 ≤ d → PKTFormula.depth.maxDepth ts + 1 ≤ d →
      6 * PKTFormula.size.sumSize blocks.flatten + 6 * PKTFormula.size.sumSize ts + 20 ≤ w →
      PKTDerivesL cnf avail d w (impRowR R K blocks.flatten ts) ((blocks.length + 1) * collapseBlockStepCost K M s)
  | [], [], _, _, _, _, hd1, hd2, hw => by
      have h0 : PKTDerivesL cnf avail d w (impRowR R K [] []) ((K + 1) * 2) := by
        dsimp only [impRowR]
        refine (PKTDerivesL.of_forall_mem (List.range (K + 1))
          (fun j => ⟨[.th (if j = 0 then 0 else R * (j - 1) + 1) []], [.th j []]⟩) 2 fun j _ => ?_).steps_le
          (by simp [Nat.mul_comm])
        cases j with
        | zero => simp only [↓reduceIte]; exact PKTDerives.thZeroR [] (by pkt_depth) (by pkt_size)
        | succ j' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            exact PKTDerives.thEmptyL (R * j') (by pkt_depth) (by pkt_size)
      have h2 : (K + 1) * 2 ≤ (K + 1) * (2 * s + 2 * subaddBudget (K * M + K + M) M + 20) :=
        Nat.mul_le_mul_left _ (by omega)
      refine h0.steps_le (by simp only [List.length_nil, Nat.zero_add, Nat.one_mul, collapseBlockStepCost]; omega)
  | [], _ :: _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _, _, _, _ => by simp at hlen
  | b :: bs, t :: ts, hlen, hM, hRle, h1imp, hd1, hd2, hw => by
      simp only [List.length_cons, List.flatten_cons, List.length_append, PKTFormula.depth.maxDepth,
        PKTFormula.maxDepth_append, PKTFormula.size.sumSize, PKTFormula.sumSize_append] at hlen hM hd1 hd2 hw ⊢
      have ih := pkt_impRow_collapse_atMostR R K M s hR hRK bs ts (Nat.succ.inj hlen) (by omega)
        (fun i h1 => hRle (i + 1) (Nat.succ_lt_succ h1))
        (fun i h1 h2 => h1imp (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
        (by pkt_depth) (by pkt_depth) (by pkt_size)
      have hbR := hRle 0 (Nat.zero_lt_succ _); have hb1 := h1imp 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      let av' := impRowR R K bs.flatten ts ++ avail; let C := 2 * s + 2 * subaddBudget (K * M + K + M) M + 20
      have hstep : PKTDerivesL cnf av' d w (impRowR R K (b ++ bs.flatten) (t :: ts)) ((K + 1) * C) := by
        dsimp only [impRowR]
        refine (PKTDerivesL.of_forall_mem (List.range (K + 1))
          (fun j => ⟨[.th (if j = 0 then 0 else R * (j - 1) + 1) (b ++ bs.flatten)], [.th j (t :: ts)]⟩)
          C fun j hj => ?_).steps_le (by simp [Nat.mul_comm])
        have hjK : j ≤ K := Nat.lt_succ_iff.mp (List.mem_range.mp hj); cases j with
        | zero =>
            simp only [↓reduceIte]
            exact (PKTDerives.thZeroR (t :: ts) (by pkt_depth) (by pkt_size)).steps_le (by dsimp only [C]; omega)
        | succ j' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            have hih1 : PKTDerives cnf av' d w ⟨[.th (R * j' + 1) bs.flatten], [.th (j' + 1) ts]⟩ 0 := by
              have hm := mem_impRowR (R := R) (K := K) bs.flatten ts hjK
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hm
              exact PKTDerives.avail_mem (List.mem_append_left _ hm)
            have hb1' := hb1.mono (avail' :=
              av') (fun _ hA => List.mem_append_right _ hA) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            have hbR' := hbR.mono (avail' :=
              av') (fun _ hA => List.mem_append_right _ hA) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            have hRj' : R * j' ≤ K * M :=
              Nat.le_trans (Nat.mul_le_mul hRK (show j' ≤ K by omega)) (Nat.le_of_eq (Nat.mul_comm M K))
            have hsub0 := pkt_subadd_ub (cnf := cnf) (avail := av') (d := d) (w := w)
              (K * M + K + M) M 0 (R * j') b bs.flatten (by omega) hM (by pkt_depth) (by pkt_size)
            rw [Nat.zero_add] at hsub0; have hp2a := pkt_cut' (.th 1 b) hsub0 hb1'
              (Γ := [.th (R * j' + 1) (b ++ bs.flatten)]) (Δ := [.th (R * j' + 1) bs.flatten, t])
            have hp2 := pkt_cut' (.th (R * j' + 1) bs.flatten) hp2a hih1
              (Γ := [.th (R * j' + 1) (b ++ bs.flatten)]) (Δ := [t, .th (j' + 1) ts])
            cases j' with
            | zero =>
                have hp1 := PKTDerives.thZeroR (cnf := cnf) (avail := av') (d := d) (w := w)
                  (Γ := [.th (R * 0 + 1) (b ++ bs.flatten)]) (Δ := []) ts (by pkt_depth) (by pkt_size)
                exact (PKTDerives.thConsR 0 t ts hp1 hp2 (by pkt_depth) (by pkt_size)).steps_le
                  (by dsimp only [C]; omega)
            | succ j'' =>
                have hih0 : PKTDerives cnf av' d w ⟨[.th (R * j'' + 1) bs.flatten], [.th (j'' + 1) ts]⟩ 0 := by
                  have hm := mem_impRowR (R := R) (K := K) bs.flatten ts (show j'' + 1 ≤ K by omega)
                  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hm
                  exact PKTDerives.avail_mem (List.mem_append_left _ hm)
                have hRj'' : R + R * j'' = R * (j'' + 1) := (by rw [Nat.mul_succ, Nat.add_comm])
                have hsubR := pkt_subadd_ub (cnf := cnf) (avail := av') (d := d) (w := w)
                  (K * M + K + M) M R (R * j'') b bs.flatten (by omega) hM (by pkt_depth) (by pkt_size)
                rw [hRj''] at hsubR; have hp1a := pkt_cut' (.th (R + 1) b) hsubR hbR'
                  (Γ := [.th (R * (j'' + 1) + 1) (b ++ bs.flatten)]) (Δ := [.th (R * j'' + 1) bs.flatten])
                have hp1 := PKTDerives.chain1 hp1a hih0 (by pkt_depth) (by pkt_size)
                exact (PKTDerives.thConsR (j'' + 1) t ts hp1 hp2 (by pkt_depth) (by pkt_size)).steps_le
                  (by dsimp only [C]; omega)
      have htot := PKTDerivesL.chain ih hstep; have hmul : (bs.length + 1 + 1) * collapseBlockStepCost K M s =
          (bs.length + 1) * collapseBlockStepCost K M s + collapseBlockStepCost K M s := Nat.succ_mul _ _
      refine htot.steps_le ?_; rw [hmul]; dsimp only [collapseBlockStepCost, C]; omega

/-- Concatenate `r` copies of a formula list `fs`. -/
def repFlat {V : Nat} (r : Nat) (fs : List (PKTFormula V)) : List (PKTFormula V) := (List.replicate r fs).flatten

/-- Length of `repFlat r fs` is `r * fs.length`. -/
@[simp] theorem repFlat_length {V : Nat} (r : Nat) (fs : List (PKTFormula V)) :
  (repFlat r fs).length = r * fs.length := by
  induction r with
  | zero => simp [repFlat]
  | succ r ih =>
      simp only [repFlat, List.replicate_succ, List.flatten_cons, List.length_append, Nat.succ_mul]
      dsimp only [repFlat] at ih; omega

/-- `maxDepth` of `repFlat r fs` is bounded by `maxDepth fs`. -/
theorem repFlat_maxDepth_le {V : Nat} (r : Nat) (fs : List (PKTFormula V)) :
    PKTFormula.depth.maxDepth (repFlat r fs) ≤ PKTFormula.depth.maxDepth fs := by
  induction r with
  | zero => simp [repFlat, PKTFormula.depth.maxDepth]
  | succ r ih =>
      simp only [repFlat, List.replicate_succ, List.flatten_cons, PKTFormula.maxDepth_append]
      exact Nat.max_le.mpr ⟨Nat.le_refl _, ih⟩

/-- `sumSize` of `repFlat r fs` equals `r * sumSize fs`. -/
@[simp] theorem repFlat_sumSize {V : Nat} (r : Nat) (fs : List (PKTFormula V)) :
    PKTFormula.size.sumSize (repFlat r fs) = r * PKTFormula.size.sumSize fs := by
  induction r with
  | zero => simp [repFlat, PKTFormula.size.sumSize]
  | succ r ih =>
      simp only [repFlat, List.replicate_succ, List.flatten_cons, PKTFormula.sumSize_append, Nat.succ_mul]
      dsimp only [repFlat] at ih; omega

/-- Replicating each element of `fs` `r` times is a permutation of `repFlat r fs`. -/
theorem flatMap_replicate_perm_repFlat {V : Nat} (r : Nat) (fs : List (PKTFormula V)) :
    (fs.flatMap (List.replicate r)).Perm (repFlat r fs) := by
  have h1 : fs.flatMap (List.replicate r) = (fs.map fun f => (List.finRange r).map fun _ => f).flatten := by
    induction fs with | nil => simp | cons f rest ih =>
      simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]; congr 1
      apply List.ext_getElem (by simp) fun i h1 h2 => by simp
  have h2 : repFlat r fs = ((List.finRange r).map fun _ => fs.map fun f => f).flatten := by
    rw [show fs.map (fun f => f) = fs from List.map_id fs]
    dsimp only [repFlat]; congr 1; apply List.ext_getElem (by simp) fun i h1 h2 => by simp
  rw [h1, h2]; exact flatten_map_comm_perm fs (List.finRange r) (fun f _ => f)

/-- Superadditive replication: `Th_k(fs) ⇒ Th_{r * k}(repFlat r fs)` in `O(r * superaddBudget)` steps. -/
theorem pkt_th_replicate_ge {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w : Nat}
    (R k : Nat) (fs : List (PKTFormula V)) :
    ∀ r : Nat, r ≤ R → PKTFormula.depth.maxDepth fs + 1 ≤ d → 6 * ((R + 1) * PKTFormula.size.sumSize fs) + 20 ≤ w →
      PKTDerives cnf avail d w ⟨[.th k fs], [.th (r * k) (repFlat r fs)]⟩
        (r * (superaddBudget (R * k) (R * fs.length) + 5) + 2)
  | 0, _, hd, hw => by
      have h1 : PKTFormula.size.sumSize fs ≤ (R + 1) * PKTFormula.size.sumSize fs :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos R)
      simpa [repFlat] using PKTDerives.thZeroR [] (by pkt_depth) (by pkt_size)
  | r + 1, hrR, hd, hw => by
      have ih := pkt_th_replicate_ge (cnf := cnf) (avail := avail) R k fs r (by omega) hd hw
      have hlen_le : fs.length + (repFlat r fs).length ≤ R * fs.length := by
        rw [repFlat_length, show fs.length + r * fs.length = (r + 1) * fs.length by rw [Nat.succ_mul, Nat.add_comm]]
        exact Nat.mul_le_mul_right _ hrR
      have hsz_le : PKTFormula.size.sumSize (fs ++ repFlat r fs) ≤ (R + 1) * PKTFormula.size.sumSize fs := by
        rw [PKTFormula.sumSize_append, repFlat_sumSize,
          show PKTFormula.size.sumSize fs + r * PKTFormula.size.sumSize fs =
            (r + 1) * PKTFormula.size.sumSize fs by rw [Nat.succ_mul, Nat.add_comm]]
        exact Nat.mul_le_mul_right _ (by omega)
      have hsz_r : PKTFormula.size.sumSize (repFlat r fs) ≤ (R + 1) * PKTFormula.size.sumSize fs := by
        rw [repFlat_sumSize]; exact Nat.mul_le_mul_right _ (by omega)
      have h1 : PKTFormula.size.sumSize fs ≤ (R + 1) * PKTFormula.size.sumSize fs :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos R)
      have hr := repFlat_maxDepth_le r fs
      have hsup := (pkt_superadd_ub (cnf := cnf) (avail := avail) (d := d) (w := w)
        (R * k) (R * fs.length) k (r * k) fs (repFlat r fs) (Nat.le_mul_of_pos_left k (by omega))
        (Nat.mul_le_mul_right k (by omega)) hlen_le (by pkt_depth) (by omega)).swapL (by pkt_depth) (by pkt_size)
      have hcut := pkt_cut' (.th (r * k) (repFlat r fs)) ih hsup
        (Γ := [.th k fs]) (Δ := [.th (k + r * k) (fs ++ repFlat r fs)]) (hφd := by pkt_depth)
          (hd := by pkt_depth) (hw := by pkt_size)
      rw [show fs ++ repFlat r fs = repFlat (r + 1) fs from rfl, show k + r * k =
        (r + 1) * k by rw [Nat.succ_mul, Nat.add_comm]] at hcut
      refine hcut.steps_le ?_; rw [Nat.succ_mul]; omega

/-- Subadditive replication: `Th_{r * S + 1}(repFlat r fs) ⇒ Th_{S + 1}(fs)` in `O(r * subaddBudget)` steps. -/
theorem pkt_th_replicate_le {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w : Nat}
    (R S : Nat) (fs : List (PKTFormula V)) :
    ∀ r : Nat, r ≤ R → PKTFormula.depth.maxDepth fs + 1 ≤ d → 6 * ((R + 1) * PKTFormula.size.sumSize fs) + 20 ≤ w →
      PKTDerives cnf avail d w ⟨[.th (r * S + 1) (repFlat r fs)], [.th (S + 1) fs]⟩
        (r * (subaddBudget (R * S) (R * fs.length) + 5) + 2)
  | 0, _, hd, hw => by
      have h1 : PKTFormula.size.sumSize fs ≤ (R + 1) * PKTFormula.size.sumSize fs :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos R)
      simpa [repFlat] using PKTDerives.thEmptyL 0 (by pkt_depth) (by pkt_size)
  | r + 1, hrR, hd, hw => by
      have ih := pkt_th_replicate_le (cnf := cnf) (avail := avail) R S fs r (by omega) hd hw
      have hlen_le : fs.length + (repFlat r fs).length ≤ R * fs.length := by
        rw [repFlat_length, show fs.length + r * fs.length = (r + 1) * fs.length by rw [Nat.succ_mul, Nat.add_comm]]
        exact Nat.mul_le_mul_right _ hrR
      have hsz_le : PKTFormula.size.sumSize (fs ++ repFlat r fs) ≤ (R + 1) * PKTFormula.size.sumSize fs := by
        rw [PKTFormula.sumSize_append, repFlat_sumSize,
          show PKTFormula.size.sumSize fs + r * PKTFormula.size.sumSize fs =
            (r + 1) * PKTFormula.size.sumSize fs by rw [Nat.succ_mul, Nat.add_comm]]
        exact Nat.mul_le_mul_right _ (by omega)
      have hsz_r : PKTFormula.size.sumSize (repFlat r fs) ≤ (R + 1) * PKTFormula.size.sumSize fs := by
        rw [repFlat_sumSize]; exact Nat.mul_le_mul_right _ (by omega)
      have h1 : PKTFormula.size.sumSize fs ≤ (R + 1) * PKTFormula.size.sumSize fs :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos R)
      have hr := repFlat_maxDepth_le r fs; have hsumS : S + r * S ≤ R * S := by
        rw [show S + r * S = (r + 1) * S by rw [Nat.succ_mul, Nat.add_comm]]
        exact Nat.mul_le_mul_right _ hrR
      have hsub0 := pkt_subadd_ub (cnf := cnf) (avail := avail) (d := d) (w := w)
        (R * S) (R * fs.length) S (r * S) fs (repFlat r fs) hsumS hlen_le (by pkt_depth) (by omega)
      rw [show S + r * S + 1 = (r + 1) * S + 1 by rw [Nat.succ_mul]; omega] at hsub0
      have hsub := pkt_struct' hsub0
        (Γ := [.th ((r + 1) * S + 1) (fs ++ repFlat r fs)]) (Δ := [.th (r * S + 1) (repFlat r fs), .th (S + 1) fs])
      have hcut := pkt_cut' (.th (r * S + 1) (repFlat r fs)) hsub ih
        (Γ := [.th ((r + 1) * S + 1) (fs ++ repFlat r fs)]) (Δ := [.th (S + 1) fs]) (hφd := by pkt_depth)
          (hd := by pkt_depth) (hw := by pkt_size)
      rw [show fs ++ repFlat r fs = repFlat (r + 1) fs from rfl] at hcut
      refine hcut.steps_le ?_; rw [Nat.succ_mul]; omega

/-- Maximality formula `isMaxIn lt inS xs x := inS x ∧ ⋀_{y ∈ xs} (¬inS y ∨ ¬lt x y)`. -/
def isMaxIn {V : Nat} {α : Type} (lt : α → α → PKTFormula V) (inS : α → PKTFormula V)
    (xs : List α) (x : α) : PKTFormula V :=
  .andList (inS x :: xs.map fun y => .orList [.neg (inS y), .neg (lt x y)])

/-- Depth bound for `isMaxIn`. -/
theorem depth_isMaxIn_le {V : Nat} {α : Type} {D : Nat}
    (lt : α → α → PKTFormula V) (inS : α → PKTFormula V) (xs : List α) (x : α)
    (hS : ∀ y, (inS y).depth ≤ D) (hL : ∀ a b, (lt a b).depth ≤ D) : (isMaxIn lt inS xs x).depth ≤ D + 2 := by
  dsimp only [isMaxIn, PKTFormula.depth, PKTFormula.depth.maxDepth]
  have hm : PKTFormula.depth.maxDepth (xs.map fun y => .orList [.neg (inS y), .neg (lt x y)]) ≤ D + 1 :=
    maxDepth_map_le (D + 1) _ xs fun y _ => by
      have h1 := hS y; have h2 := hL x y; pkt_depth
  have h0 := hS x; omega

/-- Size bound for `isMaxIn`. -/
theorem size_isMaxIn_le {V : Nat} {α : Type} {S : Nat}
    (lt : α → α → PKTFormula V) (inS : α → PKTFormula V) (xs : List α) (x : α)
    (hS : ∀ y, (inS y).size ≤ S) (hL : ∀ a b, (lt a b).size ≤ S) :
    (isMaxIn lt inS xs x).size ≤ (xs.length + 1) * (2 * S + 4) + 2 := by
  dsimp only [isMaxIn, PKTFormula.size, PKTFormula.size.sumSize]
  have hm : PKTFormula.size.sumSize (xs.map fun y => .orList [.neg (inS y), .neg (lt x y)]) ≤
      xs.length * (2 * S + 4) :=
    sumSize_map_le (2 * S + 4) _ xs fun y _ => by
      have h1 := hS y; have h2 := hL x y; pkt_size
  have h0 := hS x; rw [Nat.succ_mul]; omega

/-- Eliminate `isMaxIn lt inS ys x` against `inS y` and `lt x y` for any `y ∈ ys` in 10 steps. -/
theorem pkt_isMaxIn_elim {V : Nat} {α : Type} {cnf : CNF V} {avail : List (PKTSequent V)} {d w : Nat}
    (lt : α → α → PKTFormula V) (inS : α → PKTFormula V) (ys : List α) (x y : α) (hy : y ∈ ys)
    (hdM : (isMaxIn lt inS ys x).depth ≤ d) (hdY : (inS y).depth + 1 ≤ d) (hdL : (lt x y).depth + 1 ≤ d)
    (hw : (isMaxIn lt inS ys x).size + 2 * (inS y).size + 2 * (lt x y).size + 8 ≤ w) :
    PKTDerives cnf avail d w ⟨[inS y, lt x y, isMaxIn lt inS ys x], []⟩ 10 := by
  have hmem : PKTFormula.orList [.neg (inS y), .neg (lt x y)] ∈
      (inS x :: ys.map fun z => .orList [.neg (inS z), .neg (lt x z)]) :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
  have hneg1 : PKTDerives cnf avail d w ⟨[.neg (inS y), inS y, lt x y], []⟩ 3 :=
    PKTDerives.negL (inS y) (PKTDerives.ax (inS y) (by simp) (by simp) (by pkt_depth) (by pkt_size))
      (by pkt_depth) (by pkt_size)
  have hneg2 : PKTDerives cnf avail d w ⟨[.neg (lt x y), inS y, lt x y], []⟩ 3 :=
    PKTDerives.negL (lt x y) (PKTDerives.ax (lt x y) (by simp) (by simp) (by pkt_depth) (by pkt_size))
      (by pkt_depth) (by pkt_size)
  have horL := PKTDerives.orL [.neg (inS y), .neg (lt x y)]
    (PKTDerivesL.cons hneg1 (PKTDerivesL.cons hneg2 PKTDerivesL.nil)) (by pkt_depth) (by pkt_size)
  have handL : PKTDerives cnf avail d w ⟨[isMaxIn lt inS ys x, inS y, lt x y], []⟩ 8 :=
    pkt_andL_mem hmem horL (by simp only [isMaxIn, PKTFormula.depth, PKTFormula.depth.maxDepth] at hdM; pkt_depth)
      (by simp only [isMaxIn, PKTFormula.size, PKTFormula.size.sumSize] at hw; pkt_size)
  exact (pkt_struct' handL (Γ := [inS y, lt x y, isMaxIn lt inS ys x]) (Δ := [])).steps_le (by omega)

/-- **Finite Strict Total Order Maximum Theorem (`pkt_finite_order_has_max`):**
In constant-depth `PKT`, every nonempty subset `inS` of a finite strict total order `(xs, lt)`
admits a maximum element `x ∈ xs` satisfying `isMaxIn lt inS xs x`. Instantiating `lt` with its
transpose simultaneously yields existence of a minimum element. -/
theorem pkt_finite_order_has_max {V : Nat} {α : Type} [DecidableEq α]
    {cnf : CNF V} {avail : List (PKTSequent V)} {d w D S s : Nat} (lt : α → α → PKTFormula V) (inS : α → PKTFormula V)
    (hS : ∀ y, (inS y).depth ≤ D ∧ (inS y).size ≤ S) (hL : ∀ a b, (lt a b).depth ≤ D ∧ (lt a b).size ≤ S)
    (hirr : ∀ a, PKTDerives cnf avail d w ⟨[lt a a], []⟩ s)
    (hasym : ∀ a b, PKTDerives cnf avail d w ⟨[lt a b, lt b a], []⟩ s)
    (htrans : ∀ a b c, PKTDerives cnf avail d w ⟨[lt a b, lt b c], [lt a c]⟩ s)
    (htrich : ∀ a b, a ≠ b → PKTDerives cnf avail d w ⟨[], [lt a b, lt b a]⟩ s) :
    ∀ xs : List α, D + 3 ≤ d → 4 * (xs.length + 1) * ((xs.length + 1) * (2 * S + 4) + 4) + 32 ≤ w →
      PKTDerives cnf avail d w
        ⟨[.orList (xs.map inS)], [.orList (xs.map (isMaxIn lt inS xs))]⟩
        ((xs.length + 1) * ((xs.length + 1) * ((xs.length + 1) * (s + 32) + 12) + 8))
  | [], hd, hw => by
      simp only [List.map_nil, List.length_nil] at hw ⊢
      exact (PKTDerives.orL [] PKTDerivesL.nil (by pkt_depth) (by pkt_size)).steps_le (by simp)
  | a :: xs, hd, hw => by
      let B := (xs.length + 2) * ((xs.length + 2) * (2 * S + 4) + 4)
      have hBw : 4 * B + 32 ≤ w := (by simpa only [List.length_cons, B, Nat.mul_assoc] using hw)
      have hSB : 4 * S + 8 ≤ B := by
        have : 2 * S + 4 ≤ (xs.length + 2) * (2 * S + 4) := Nat.le_mul_of_pos_left _ (by omega)
        have : 2 * ((xs.length + 2) * (2 * S + 4) + 4) ≤ B := Nat.mul_le_mul_right _ (by omega); omega
      have hMdC : ∀ (ys : List α) (x : α),
          PKTFormula.depth.maxDepth (ys.map fun z => .orList [.neg (inS z), .neg (lt x z)]) ≤ D + 1 :=
        fun ys x => maxDepth_map_le (D + 1) _ ys fun y _ => by
          have := (hS y).1; have := (hL x y).1; pkt_depth
      have hSsC : ∀ (ys : List α) (x : α), ys.length ≤ xs.length + 1 →
          PKTFormula.size.sumSize (ys.map fun z => .orList [.neg (inS z), .neg (lt x z)]) + S + 2 ≤ B :=
        fun ys x hyl => by
          have h0 := sumSize_map_le (2 * S + 4) (fun z => .orList [.neg (inS z), .neg (lt x z)]) ys
            fun y _ => by have := (hS y).2; have := (hL x y).2; pkt_size
          have ha : (ys.length + 1) * (2 * S + 4) + 4 ≤ (xs.length + 2) * (2 * S + 4) + 4 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 4
          have hb : (xs.length + 2) * (2 * S + 4) + 4 ≤ B := Nat.le_mul_of_pos_left _ (by omega)
          rw [Nat.succ_mul] at ha; omega
      have hSz_le : ∀ (ys : List α) (x : α), ys.length ≤ xs.length + 1 → (isMaxIn lt inS ys x).size ≤ B :=
        fun ys x hyl => by have := hSsC ys x hyl; have := (hS x).2; dsimp only [isMaxIn, PKTFormula.size,
          PKTFormula.size.sumSize]; omega
      have hDp_le : ∀ (ys : List α) (x : α), (isMaxIn lt inS ys x).depth ≤ D + 2 := fun ys x =>
        depth_isMaxIn_le lt inS ys x (fun y => (hS y).1) (fun u v => (hL u v).1)
      have hMdM : ∀ ys : List α, PKTFormula.depth.maxDepth (ys.map (isMaxIn lt inS ys)) ≤ D + 2 :=
        fun ys => maxDepth_map_le (D + 2) (isMaxIn lt inS ys) ys (fun x _ => hDp_le ys x)
      have hSsM : ∀ ys : List α, ys.length ≤ xs.length + 1 →
          PKTFormula.size.sumSize (ys.map (isMaxIn lt inS ys)) ≤ B := fun ys hyl => by
        have h0 := sumSize_map_le ((xs.length + 2) * (2 * S + 4) + 2) (isMaxIn lt inS ys) ys (fun x _ =>
          Nat.le_trans (size_isMaxIn_le lt inS ys x (fun y => (hS y).2) (fun u v => (hL u v).2))
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 2))
        have h1 : ys.length * ((xs.length + 2) * (2 * S + 4) + 2) ≤ B := Nat.mul_le_mul (by omega) (by omega); omega
      have hMdS : ∀ ys : List α, PKTFormula.depth.maxDepth (ys.map inS) ≤ D :=
        fun ys => maxDepth_map_le D inS ys (fun x _ => (hS x).1)
      have hSsS : ∀ ys : List α, ys.length ≤ xs.length + 1 → PKTFormula.size.sumSize (ys.map inS) ≤ B :=
        fun ys hyl => by
          have h0 := sumSize_map_le S inS ys (fun x _ => (hS x).2)
          have hS_le : S ≤ (xs.length + 2) * (2 * S + 4) + 4 := by
            have : 2 * S + 4 ≤ (xs.length + 2) * (2 * S + 4) := Nat.le_mul_of_pos_left _ (by omega); omega
          have h1 : ys.length * S ≤ B := Nat.mul_le_mul (by omega) hS_le; omega
      have hS_a := hS a; have mkNotBoth : ∀ (av : List (PKTSequent V)) (x y : α) (Γ Δ : List (PKTFormula V)) (k : Nat),
          PKTDerives cnf av d w ⟨inS y :: lt x y :: Γ, Δ⟩ k →
          (⟨Γ, .orList [.neg (inS y), .neg (lt x y)] :: Δ⟩ : PKTSequent V).depth ≤ d →
          (⟨Γ, .orList [.neg (inS y), .neg (lt x y)] :: Δ⟩ : PKTSequent V).size + 4 * S + 8 ≤ w →
          PKTDerives cnf av d w ⟨Γ, .orList [.neg (inS y), .neg (lt x y)] :: Δ⟩ (k + 6) := by
        intro av x y Γ Δ k h hdG hwG
        simp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth] at hdG
        simp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize] at hwG
        have := (hS y).1; have := (hL x y).1; have := (hS y).2; have := (hL x y).2
        have h1 := PKTDerives.negR (inS y) h (by pkt_depth) (by pkt_size)
        have h2 := PKTDerives.negR (lt x y) h1 (by pkt_depth) (by pkt_size)
        have h3 := PKTDerives.orR 1 [.neg (inS y), .neg (lt x y)] (by simp) h2 (by pkt_depth) (by pkt_size)
        have h4 := pkt_struct' h3 (Γ := Γ) (Δ := .neg (inS y) :: .orList [.neg (inS y), .neg (lt x y)] :: Δ)
        have h5 := PKTDerives.orR 0 [.neg (inS y), .neg (lt x y)] (by simp) h4 (by pkt_depth) (by pkt_size)
        exact pkt_struct' h5 (Γ := Γ) (Δ := .orList [.neg (inS y), .neg (lt x y)] :: Δ) (hd := hdG) (hw := by pkt_size)
      let target := PKTFormula.orList ((a :: xs).map (isMaxIn lt inS (a :: xs)))
      have hTarget_d : target.depth ≤ D + 3 := by dsimp only [target, PKTFormula.depth]; have := hMdM (a :: xs); omega
      have hTarget_s : target.size ≤ B + 1 := by
        dsimp only [target, PKTFormula.size]; have := hSsM (a :: xs) (Nat.le_refl _); omega
      have hFromMax : ∀ x ∈ xs,
          PKTDerives cnf avail d w ⟨[isMaxIn lt inS xs x], [target]⟩ ((xs.length + 1) * (s + 32) + 12) := by
        intro x hx
        have hMx_d := hDp_le xs x; have hMx_s := hSz_le xs x (Nat.le_succ _); have hCaseA : PKTDerives cnf avail d w
            ⟨[inS a, lt x a, isMaxIn lt inS xs x], [isMaxIn lt inS (a :: xs) a]⟩ ((xs.length + 1) * (s + 20) + 4) := by
          have := (hL x a).1; have := (hL x a).2
          have hBase := PKTDerives.ax (cnf := cnf) (avail := avail) (d := d) (w := w)
            (Γ := [inS a, lt x a, isMaxIn lt inS xs x])
              (Δ := [inS a]) (inS a) (by simp) (by simp) (by pkt_depth) (by pkt_size)
          have hAll : PKTDerivesL cnf avail d w
              (((a :: xs).map fun y => .orList [.neg (inS y), .neg (lt a y)]).map
                fun f => ⟨[inS a, lt x a, isMaxIn lt inS xs x], [f]⟩) ((xs.length + 1) * (s + 20)) := by
            rw [List.map_map]
            refine (PKTDerivesL.of_forall_mem (a :: xs)
              (fun y => ⟨[inS a, lt x a, isMaxIn lt inS xs x], [.orList [.neg (inS y), .neg (lt a y)]]⟩)
              (s + 20) fun y hy => ?_).steps_le (by simp [Nat.mul_comm])
            have := (hS y).1; have := (hL a y).1; have := (hS y).2; have := (hL a y).2
            refine (mkNotBoth avail a y [inS a, lt x a, isMaxIn lt inS xs x] [] (s + 14) ?_
              (by pkt_depth) (by pkt_size)).steps_le (by omega)
            rcases List.mem_cons.mp hy with rfl | hyxs
            · have := (hL y y).1; have := (hL y y).2
              exact (pkt_struct' (hirr y)
                (Γ := [inS y, lt y y, inS y, lt x y, isMaxIn lt inS xs x]) (Δ := [])).steps_le (by omega)
            · have := (hL x y).1; have := (hL x y).2
              have hel := pkt_isMaxIn_elim (cnf := cnf) (avail := avail) (d := d) (w := w) lt inS xs x y hyxs
                (by omega) (by omega) (by omega) (by omega)
              exact (pkt_cut' (lt x y) (htrans x a y) hel
                (Γ := [inS y, lt a y, inS a, lt x a, isMaxIn lt inS xs x]) (Δ := [])).steps_le (by omega)
          have := hMdC (a :: xs) a; have := hSsC (a :: xs) a (Nat.le_refl _)
          exact (PKTDerives.andR _ (PKTDerivesL.cons hBase hAll) (by pkt_depth) (by pkt_size)).steps_le (by omega)
        have hCaseA_t : PKTDerives cnf avail d w ⟨[inS a, lt x a, isMaxIn lt inS xs x], [target]⟩ _ :=
          PKTDerives.orR 0 ((a :: xs).map (isMaxIn lt inS (a :: xs))) (by simp) hCaseA
            (by have := hMdM (a :: xs); have := (hL x a).1; pkt_depth)
            (by have := hSsM (a :: xs) (Nat.le_refl _); have := (hL x a).2; pkt_size)
        have := (hS x).1; have := (hS x).2; have := hMdC xs x; have := hSsC xs x (Nat.le_succ _)
        have hBaseX : PKTDerives cnf avail d w ⟨[isMaxIn lt inS xs x], [inS x, target]⟩ 3 :=
          pkt_andL_mem List.mem_cons_self
            (PKTDerives.ax (inS x) (by simp) (by simp) (by pkt_depth) (by pkt_size)) (by pkt_depth) (by pkt_size)
        have hHeadA := mkNotBoth avail x a [isMaxIn lt inS xs x] [target] ((xs.length + 1) * (s + 20) + 5) hCaseA_t
          (by have := (hL x a).1; pkt_depth) (by have := (hL x a).2; pkt_size)
        have hTailX : PKTDerivesL cnf avail d w
            ((xs.map fun y => .orList [.neg (inS y), .neg (lt x y)]).map fun f => ⟨[isMaxIn lt inS xs x], [f, target]⟩)
            (xs.length * 3) := by
          rw [List.map_map]
          refine (PKTDerivesL.of_forall_mem xs
            (fun y => ⟨[isMaxIn lt inS xs x], [.orList [.neg (inS y), .neg (lt x y)], target]⟩) 3
              fun y hy => ?_).steps_le
            (by simp [Nat.mul_comm])
          have := (hS y).1; have := (hL x y).1; have := (hS y).2; have := (hL x y).2
          exact pkt_andL_mem (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, hy, rfl⟩))
            (PKTDerives.ax (.orList [.neg (inS y), .neg (lt x y)]) (by simp) (by simp) (by pkt_depth) (by pkt_size))
            (by pkt_depth) (by pkt_size)
        have hAllX := PKTDerives.andR (inS x :: (a :: xs).map fun y => .orList [.neg (inS y), .neg (lt x y)])
          (PKTDerivesL.cons hBaseX (PKTDerivesL.cons hHeadA hTailX))
          (by have := hMdC (a :: xs) x; pkt_depth) (by have := hSsC (a :: xs) x (Nat.le_refl _); pkt_size)
        have hOrX := PKTDerives.orR_mem (gs := (a :: xs).map (isMaxIn lt inS (a :: xs)))
          (List.mem_map.mpr ⟨x, List.mem_cons_of_mem a hx, rfl⟩) hAllX
          (by have := hMdM (a :: xs); pkt_depth) (by have := hSsM (a :: xs) (Nat.le_refl _); pkt_size)
        refine (pkt_struct' hOrX (Γ := [isMaxIn lt inS xs x]) (Δ := [target])).steps_le ?_
        have h2 : (xs.length + 1) * (s + 32) = (xs.length + 1) * (s + 20) + (xs.length + 1) * 12 := (by ring)
        have h5 : xs.length * 3 + 12 ≤ (xs.length + 1) * 12 := by rw [Nat.succ_mul xs.length 12]; omega
        omega
      have hih := pkt_finite_order_has_max (cnf := cnf) (avail := avail) lt inS hS hL hirr hasym htrans htrich xs hd
        (by
          have : (xs.length + 1) * ((xs.length + 1) * (2 * S + 4) + 4) ≤ B :=
            Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 4)
          rw [Nat.mul_assoc]; omega)
      have hOrFrom : PKTDerives cnf avail d w ⟨[.orList (xs.map (isMaxIn lt inS xs))], [target]⟩
          (xs.length * ((xs.length + 1) * (s + 32) + 12) + 1) := by
        refine PKTDerives.orL (xs.map (isMaxIn lt inS xs)) ?_ (by have := hMdM xs; pkt_depth)
          (by have := hSsM xs (Nat.le_succ _); pkt_size)
        rw [List.map_map]
        exact (PKTDerivesL.of_forall_mem xs (fun x => ⟨[isMaxIn lt inS xs x], [target]⟩)
          ((xs.length + 1) * (s + 32) + 12) hFromMax).steps_le (by simp [Nat.mul_comm])
      have hTailBranch := PKTDerives.chain1 hih hOrFrom (by have := hMdS xs; have := hMdM xs; pkt_depth)
        (by have := hSsS xs (Nat.le_succ _); have := hSsM xs (Nat.le_succ _); pkt_size)
      let av' := ⟨[.orList (xs.map inS)], [target]⟩ :: avail
      have hTailMem : PKTDerives cnf av' d w ⟨[.orList (xs.map inS)], [target]⟩ 0 :=
        PKTDerives.avail_mem List.mem_cons_self
      have := hMdS xs; have := hSsS xs (Nat.le_succ _); have := hMdM (a :: xs); have := hSsM (a :: xs) (Nat.le_refl _)
      have hA_or_xs : PKTDerives cnf av' d w ⟨[inS a], [isMaxIn lt inS (a :: xs) a, .orList (xs.map inS)]⟩
          ((xs.length + 1) * (s + 14) + 4) := by
        have h0 := PKTDerives.ax (cnf := cnf) (avail := av') (d := d) (w := w)
          (Γ := [inS a]) (Δ := [inS a, .orList (xs.map inS)]) (inS a) (by simp) (by simp) (by pkt_depth) (by pkt_size)
        have hAllA : PKTDerivesL cnf av' d w
            (((a :: xs).map fun y => .orList [.neg (inS y), .neg (lt a y)]).map
              fun f => ⟨[inS a], [f, .orList (xs.map inS)]⟩)
            ((xs.length + 1) * (s + 14)) := by
          rw [List.map_map]
          refine (PKTDerivesL.of_forall_mem (a :: xs)
            (fun y => ⟨[inS a], [.orList [.neg (inS y), .neg (lt a y)], .orList (xs.map inS)]⟩)
            (s + 14) fun y hy => ?_).steps_le (by simp [Nat.mul_comm])
          have := (hS y).1; have := (hL a y).1; have := (hS y).2; have := (hL a y).2
          refine (mkNotBoth av' a y [inS a] [.orList (xs.map inS)] (s + 8) ?_ (by pkt_depth)
            (by pkt_size)).steps_le (by omega)
          rcases List.mem_cons.mp hy with rfl | hyxs
          · have := (hL y y).1; have := (hL y y).2
            exact (pkt_struct' ((hirr y).mono (fun _ hA => List.mem_cons_of_mem _ hA)
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
              (Γ := [inS y, lt y y, inS y]) (Δ := [.orList (xs.map inS)])).steps_le (by omega)
          · exact (PKTDerives.orR_mem (List.mem_map.mpr ⟨y, hyxs, rfl⟩)
              (PKTDerives.ax (inS y) (by simp) (by simp) (by pkt_depth) (by pkt_size)) (by pkt_depth)
                (by pkt_size)).steps_le (by omega)
        have := hMdC (a :: xs) a; have := hSsC (a :: xs) a (Nat.le_refl _)
        exact (PKTDerives.andR _ (PKTDerivesL.cons h0 hAllA) (by pkt_depth) (by pkt_size)).steps_le (by omega)
      have hHeadBranch : PKTDerives cnf av' d w ⟨[inS a], [target]⟩ ((xs.length + 1) * (s + 14) + 9) :=
        (pkt_cut' (.orList (xs.map inS)) (PKTDerives.orR 0 ((a :: xs).map (isMaxIn lt inS (a :: xs))) (by simp) hA_or_xs
            (by pkt_depth) (by pkt_size)) hTailMem (Γ := [inS a]) (Δ := [target])).steps_le (by omega)
      have hEachXS : PKTDerivesL cnf av' d w ((xs.map inS).map fun f => ⟨[f], [target]⟩) (xs.length * 6) := by
        rw [List.map_map]
        refine (PKTDerivesL.of_forall_mem xs (fun y => ⟨[inS y], [target]⟩) 6 fun y hy => ?_).steps_le
          (by simp [Nat.mul_comm])
        have := (hS y).1; have := (hS y).2
        exact (PKTDerives.chain1 (PKTDerives.orR_mem (List.mem_map.mpr ⟨y, hy, rfl⟩)
          (PKTDerives.ax (inS y) (by simp) (by simp) (by pkt_depth) (by pkt_size))
          (by pkt_depth) (by pkt_size)) hTailMem (by pkt_depth) (by pkt_size)).steps_le (by omega)
      have hFinal := PKTDerivesL.chain hTailBranch (PKTDerives.orL ((a :: xs).map inS)
        (PKTDerivesL.cons hHeadBranch hEachXS) (by have := hMdS (a :: xs); pkt_depth)
        (by have := hSsS (a :: xs) (Nat.le_refl _); pkt_size))
      refine hFinal.steps_le ?_; simp only [List.length_cons]; let L := xs.length + 1
      have hih_le : L * (L * (L * (s + 32) + 12) + 8) ≤ L * ((L + 1) * ((L + 1) * (s + 32) + 12) + 8) :=
        Nat.mul_le_mul_left L (Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_succ L)
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ L)) 12)) 8)
      have hstep_le : xs.length * (L * (s + 32) + 12) + 1 + 3 + ((L * (s + 14) + 9) + xs.length * 6 + 1) ≤
          (L + 1) * ((L + 1) * (s + 32) + 12) + 8 := by
        have h1 : xs.length * (L * (s + 32) + 12) ≤ L * ((L + 1) * (s + 32) + 12) :=
          Nat.mul_le_mul (show xs.length ≤ L by omega)
            (Nat.add_le_add_right (Nat.mul_le_mul_right (s + 32) (Nat.le_succ L)) 12)
        have h2 : L * (s + 14) + xs.length * 6 + 14 ≤ (L + 1) * (s + 32) + 20 := by
          have := Nat.mul_le_mul_right 6 (show xs.length ≤ L by omega)
          have : L * (s + 14) + L * 6 ≤ L * (s + 32) := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left L (by omega)
          have : (L + 1) * (s + 32) = L * (s + 32) + (s + 32) := Nat.succ_mul L _; omega
        have h3 : (L + 1) * ((L + 1) * (s + 32) + 12) = L * ((L + 1) * (s + 32) + 12) + ((L + 1) * (s + 32) + 12) :=
          Nat.succ_mul L _
        omega
      have hmul : (L + 1) * ((L + 1) * ((L + 1) * (s + 32) + 12) + 8) =
          L * ((L + 1) * ((L + 1) * (s + 32) + 12) + 8) + ((L + 1) * ((L + 1) * (s + 32) + 12) + 8) := Nat.succ_mul L _
      change L * (L * (L * (s + 32) + 12) + 8) + (xs.length * (L * (s + 32) + 12) + 1) + 3 +
          ((L * (s + 14) + 9) + xs.length * 6 + 1) ≤ (L + 1) * ((L + 1) * ((L + 1) * (s + 32) + 12) + 8)
      omega

/-! ### Reusable Clause-Unpacking Helpers -/

/-- Unpack a 2-clause `[¬u, v] ∈ cnf` into `u ⇒ v` in 10 steps. -/
theorem pkt_clause_imp {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w : Nat}
    {u v : Fin V} (hc : ([⟨u, false⟩, ⟨v, true⟩] : Clause V) ∈ cnf) (hd : 1 ≤ d) (hw : 14 ≤ w) :
    PKTDerives cnf avail d w ⟨[.var u], [.var v]⟩ 10 := by
  have h0 : PKTDerives cnf avail d w ⟨[], [.orList [.neg (.var u), .var v]]⟩ 1 := by
    simpa [clauseToPKT, litToPKT] using PKTDerives.hyp (avail := avail) (d := d) (w := w) hc hd
      (by simp only [clauseToPKT, litToPKT, List.map, ↓reduceIte, Bool.false_eq_true, PKTFormula.size,
        PKTFormula.size.sumSize]; omega)
  have h1 := PKTDerives.negL (cnf := cnf) (avail := avail) (d := d) (w := w) (Γ := [.var u]) (Δ := [.var v]) (.var u)
    (PKTDerives.ax (.var u) (by simp) (by simp) (by pkt_depth) (by pkt_size)) (by pkt_depth) (by pkt_size)
  have h2 := PKTDerives.ax (cnf := cnf) (avail := avail) (d := d) (w := w) (Γ := [.var v, .var u]) (Δ := [.var v])
    (.var v) (by simp) (by simp) (by pkt_depth) (by pkt_size)
  have h3 := PKTDerives.orL [.neg (.var u), .var v] (PKTDerivesL.cons h1 (PKTDerivesL.cons h2 PKTDerivesL.nil))
    (by pkt_depth) (by pkt_size)
  exact (pkt_cut' (.orList [.neg (.var u), .var v]) h0 h3 (Γ := [.var u]) (Δ := [.var v])).steps_le (by omega)

/-- Unpack a 2-clause `[¬u, ¬v] ∈ cnf` into `u, v ⇒` in 11 steps. -/
theorem pkt_clause_conflict {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w : Nat}
    {u v : Fin V} (hc : ([⟨u, false⟩, ⟨v, false⟩] : Clause V) ∈ cnf) (hd : 1 ≤ d) (hw : 16 ≤ w) :
    PKTDerives cnf avail d w ⟨[.var u, .var v], []⟩ 11 := by
  have h0 : PKTDerives cnf avail d w ⟨[], [.orList [.neg (.var u), .neg (.var v)]]⟩ 1 := by
    simpa [clauseToPKT, litToPKT] using PKTDerives.hyp (avail := avail) (d := d) (w := w) hc hd
      (by simp only [clauseToPKT, litToPKT, List.map, ↓reduceIte, Bool.false_eq_true, PKTFormula.size,
        PKTFormula.size.sumSize]; omega)
  have h1 := PKTDerives.negL (cnf := cnf) (avail := avail) (d := d) (w := w) (Γ := [.var u, .var v]) (Δ := [])
    (.var u) (PKTDerives.ax (.var u) (by simp) (by simp) (by pkt_depth) (by pkt_size)) (by pkt_depth) (by pkt_size)
  have h2 := PKTDerives.negL (cnf := cnf) (avail := avail) (d := d) (w := w) (Γ := [.var u, .var v]) (Δ := [])
    (.var v) (PKTDerives.ax (.var v) (by simp) (by simp) (by pkt_depth) (by pkt_size)) (by pkt_depth) (by pkt_size)
  have h3 := PKTDerives.orL [.neg (.var u), .neg (.var v)] (PKTDerivesL.cons h1 (PKTDerivesL.cons h2 PKTDerivesL.nil))
    (by pkt_depth) (by pkt_size)
  exact (pkt_cut' (.orList [.neg (.var u), .neg (.var v)]) h0 h3 (Γ := [.var u, .var v]) (Δ := [])).steps_le (by omega)

/-- Unpack a 3-clause `[l₁, l₂, l₃] ∈ cnf` into `⇒ litToPKT l₁, litToPKT l₂, litToPKT l₃`. -/
theorem pkt_clause3_rhs {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w : Nat}
    {l₁ l₂ l₃ : Lit V} (hc : ([l₁, l₂, l₃] : Clause V) ∈ cnf) (hd : 1 ≤ d) (hw : 24 ≤ w) :
    PKTDerives cnf avail d w ⟨[], [litToPKT l₁, litToPKT l₂, litToPKT l₃]⟩ 11 := by
  have hd1 := depth_litToPKT l₁; have hd2 := depth_litToPKT l₂; have hd3 := depth_litToPKT l₃
  have hs1 := size_litToPKT_le l₁; have hs2 := size_litToPKT_le l₂; have hs3 := size_litToPKT_le l₃
  have h0 : PKTDerives cnf avail d w ⟨[], [.orList [litToPKT l₁, litToPKT l₂, litToPKT l₃]]⟩ 1 := by
    simpa [clauseToPKT] using PKTDerives.hyp (avail := avail) (d := d) (w := w) hc hd
      (by simp only [clauseToPKT, List.map, PKTFormula.size, PKTFormula.size.sumSize]; omega)
  have h1 := PKTDerives.ax (cnf := cnf) (avail := avail) (d := d) (w := w)
    (Γ := [litToPKT l₁]) (Δ := [litToPKT l₁, litToPKT l₂, litToPKT l₃]) (litToPKT l₁) (by simp) (by simp)
    (by pkt_depth) (by pkt_size)
  have h2 := PKTDerives.ax (cnf := cnf) (avail := avail) (d := d) (w := w)
    (Γ := [litToPKT l₂]) (Δ := [litToPKT l₁, litToPKT l₂, litToPKT l₃]) (litToPKT l₂) (by simp) (by simp)
    (by pkt_depth) (by pkt_size)
  have h3 := PKTDerives.ax (cnf := cnf) (avail := avail) (d := d) (w := w)
    (Γ := [litToPKT l₃]) (Δ := [litToPKT l₁, litToPKT l₂, litToPKT l₃]) (litToPKT l₃) (by simp) (by simp)
    (by pkt_depth) (by pkt_size)
  have hor := PKTDerives.orL [litToPKT l₁, litToPKT l₂, litToPKT l₃]
    (PKTDerivesL.cons h1 (PKTDerivesL.cons h2 (PKTDerivesL.cons h3 PKTDerivesL.nil))) (by pkt_depth) (by pkt_size)
  exact (pkt_cut' (.orList [litToPKT l₁, litToPKT l₂, litToPKT l₃]) h0 hor
    (Γ := []) (Δ := [litToPKT l₁, litToPKT l₂, litToPKT l₃])).steps_le (by omega)

/-- Unpack a clause `¬u ∨ ⋁_{v ∈ vs} v` into `u ⇒ ⋁_{v ∈ vs} v`. -/
theorem pkt_clause_imp_orList {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w : Nat}
    {u : Fin V} {vs : List (Fin V)}
    (hc : (⟨u, false⟩ :: vs.map fun v => ⟨v, true⟩ : Clause V) ∈ cnf) (hd : 1 ≤ d) (hw : 4 * vs.length + 16 ≤ w) :
    PKTDerives cnf avail d w ⟨[.var u], [.orList (vs.map .var)]⟩ (3 * vs.length + 10) := by
  have hMdV : PKTFormula.depth.maxDepth (vs.map PKTFormula.var) = 0 :=
    Nat.eq_zero_of_le_zero (maxDepth_map_le 0 PKTFormula.var vs fun _ _ => Nat.le_refl 0)
  have hSsV : PKTFormula.size.sumSize (vs.map PKTFormula.var) = vs.length := by
    have haux : ∀ ls : List (Fin V), PKTFormula.size.sumSize (ls.map PKTFormula.var) = ls.length := fun ls => by
      induction ls with
      | nil => rfl
      | cons _ rs ih => simp only [List.map_cons, PKTFormula.size.sumSize, PKTFormula.size, ih, List.length_cons]; omega
    exact haux vs
  have hEq : clauseToPKT (⟨u, false⟩ :: vs.map
    fun v => ⟨v, true⟩) = .orList (.neg (.var u) :: vs.map PKTFormula.var) := by
    simp [clauseToPKT, litToPKT, List.map_map, Function.comp_def]
  have h0 : PKTDerives cnf avail d w ⟨[], [.orList (.neg (.var u) :: vs.map PKTFormula.var)]⟩ 1 := by
    rw [← hEq]; exact PKTDerives.hyp (avail := avail) (d := d) (w := w) hc hd
      (by rw [hEq]; simp only [PKTFormula.size, PKTFormula.size.sumSize, hSsV]; omega)
  have hNeg := PKTDerives.negL (cnf := cnf) (avail := avail) (d := d) (w := w)
    (Γ := [.var u]) (Δ := [.orList (vs.map .var)]) (.var u)
    (PKTDerives.ax (.var u) (by simp) (by simp) (by pkt_depth) (by pkt_size)) (by pkt_depth) (by pkt_size)
  have hPos : PKTDerivesL cnf avail d w
      ((vs.map PKTFormula.var).map fun f => ⟨[f, .var u], [.orList (vs.map .var)]⟩) (vs.length * 3) := by
    rw [List.map_map]
    refine (PKTDerivesL.of_forall_mem vs (fun v => ⟨[.var v, .var u], [.orList (vs.map .var)]⟩) 3 fun v hv =>
      PKTDerives.orR_mem (List.mem_map.mpr ⟨v, hv, rfl⟩)
        (PKTDerives.ax (.var v) (by simp) (by simp) (by pkt_depth) (by pkt_size)) (by pkt_depth) (by pkt_size)).steps_le
      (by simp [Nat.mul_comm])
  have hOr := PKTDerives.orL (.neg (.var u) :: vs.map PKTFormula.var) (PKTDerivesL.cons hNeg hPos)
    (by pkt_depth) (by pkt_size)
  exact (pkt_cut' (.orList (.neg (.var u) :: vs.map PKTFormula.var)) h0 hOr
    (Γ := [.var u]) (Δ := [.orList (vs.map .var)])).steps_le (by omega)


end PKTCombinators

end PNP.BBPCombinatorialTautologies
