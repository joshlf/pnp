/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import PNP.Buchi62OmegaAutomataCore
import PNP.YanFullAutomataReductionCore

/-!
# Tight Level Rankings, Asymptotic Bounds & FKV Complementation (`TightLevelRankingCombinatoricsCore`)

This module formalizes the exact combinatorics of tight level rankings and `Q(m)`-rankings,
elementary exponential-generating-function (EGF) positivity upper bounds, the elementary
multinomial `Ω((0.76 n)^n)` lower bound, and the Friedgut–Kupferman–Vardi (2006) tight
level-ranking complementation construction for nondeterministic Büchi automata (`NBW`):

- Ehud Friedgut, Orna Kupferman, and Moshe Y. Vardi (2006), *Büchi Complementation Made Tighter*,
  *International Journal of Foundations of Computer Science* **17**(4):821–834,
  `doi:10.1142/S0129054106004145`.
- Qiqi Yan (2008), *Lower Bounds for Complementation of `ω`-Automata Via the Full Automata
  Technique*, *Logical Methods in Computer Science* **4**(1:5), `doi:10.2168/LMCS-4(1:5)2008`.

## Main Contents

1. **`Q(m)`-Rankings & Exact Counting Formula (`QRanking`, `qRankingCount`, `yanLowerBound`):**
   - Exact bijection yielding
     `qRankingCount n m = ∑ t ∈ Finset.Icc m (n - 1), (n - 1).choose t * surjCount t m * m ^ (n - 1 - t)`
     (`qRankingCount_eq_sum`), exact recurrence `surjCount_succ_succ`, and concrete verified
     values at `n = 2, 3, 4, 5` (`yanLowerBound` = `1, 3, 18, 110`; total `Q`-rankings =
     `1, 5, 31, 257`).
2. **Elementary Factorial Bounds & `Θ((0.76 n)^n)` Lower Bound (`yanAsymptoticLB`):**
   - Five-line Stirling bracket `(k / e)^k ≤ k! ≤ e · k · (k / e)^k`.
   - Exact 3-block-size fiber-counting inequality (`qRankingCount_profile_mul_le`) evaluated at the
     rational profile `(14, 23, 5, 1) / 50` (asymptotic base `≈ 0.762248 > 0.761 > 0.76`), proving
     `∀ᶠ n, (0.76 * n)^n ≤ yanLowerBound n` (`eventually_yanLowerBound_ge`) and
     `(fun n => (yanAsymptoticLB n : ℝ)) =Θ[Filter.atTop] (fun n => (0.76 * n)^n)`
     (`yanAsymptoticLB_isTheta`).
3. **Elementary EGF Positivity Upper Bounds & Concrete Compression:**
   - Proves `egf_surj_positivity_bound`, yielding
     `∑_{m=1}^{n-1} qRankingCount n m ≤ C · n · (0.765 n)^n` and
     `fkvPhase2StateCount n ≤ C · n · (0.97 n)^n`, plus exact `n = 4, |F| = 1` compression
     (`349` FKV states vs. `19,773` naive rank-based states, `> 56×` reduction; `61` tight vs.
     `1,372` / `3,645` naive total level rankings, `> 22×` / `> 59×`).
4. **FKV (`2006`) Tight Level-Ranking Complement Automaton (`fkvComplement`):**
   - Constructs `fkvComplement A : NBW α` (Phase 1 subset construction with empty-set acceptance
     plus Phase 2 tight level rankings with Miyano–Hayashi breakpoint), proves
     `(fkvComplement A).lang = (A.lang)ᶜ` (`fkvComplement_lang`) via backward-closed König's
     lemma on the alternating elimination hierarchy `G_k`, and proves the exact state bound
     `(fkvComplement A).states ≤ 2^n + fkvPhase2StateCount n` (`fkvComplement_states_le`).
-/

set_option autoImplicit false

namespace PNP.TightLevelRankingCombinatoricsCore

open scoped BigOperators
open PNP.Buchi62OmegaAutomataCore
open PNP.YanFullAutomataReductionCore

/-! ## Section 1: Surjections, `Q(m)`-Rankings, and Exact Combinatorial Identities -/

/-- Number of surjective functions `Fin t → Fin m` (`m! · S(t, m)`). -/
noncomputable def surjCount (t m : ℕ) : ℕ :=
  Fintype.card { h : Fin t → Fin m // Function.Surjective h }

/-- Computable recurrence for the number of surjections `Fin t → Fin m`. -/
def surjRec : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | t + 1, m + 1 => (m + 1) * (surjRec t m + surjRec t (m + 1))

/-- Fiberwise cardinality sum helper for finite types. -/
private theorem card_eq_sum_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) :
    Fintype.card α = ∑ b : β, Fintype.card { a : α // f a = b } := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm

/-- Exact recurrence for `surjCount`:
`surjCount (t + 1) (m + 1) = (m + 1) * (surjCount t m + surjCount t (m + 1))`. -/
theorem surjCount_succ_succ (t m : ℕ) :
    surjCount (t + 1) (m + 1) = (m + 1) * (surjCount t m + surjCount t (m + 1)) := by
  classical
  unfold surjCount
  let dropVal (y x : Fin (m + 1)) (hne : x ≠ y) : Fin m :=
    if hlt : x.val < y.val then ⟨x.val, by have := y.isLt; omega⟩
    else ⟨x.val - 1, by
      have hx := x.isLt
      have hy := y.isLt
      have hnv : x.val ≠ y.val := fun hv => hne (Fin.ext hv)
      omega⟩
  have hdrop_succAbove : ∀ (y : Fin (m + 1)) (w : Fin m),
      dropVal y (y.succAbove w) (Fin.succAbove_ne y w) = w := by
    intro y w
    ext
    simp only [dropVal, Fin.succAbove]
    by_cases h : w.castSucc < y
    · simp only [h, ↓reduceIte, Fin.val_castSucc]
      have hlt : w.val < y.val := h
      simp [hlt]
    · simp only [h, ↓reduceIte, Fin.val_succ]
      have hge : ¬ w.val + 1 < y.val := by
        have : y.val ≤ w.val := Nat.le_of_not_lt h
        omega
      simp [hge]
  have hsuccAbove_drop : ∀ (y x : Fin (m + 1)) (hne : x ≠ y),
      y.succAbove (dropVal y x hne) = x := by
    intro y x hne
    ext
    simp only [dropVal, Fin.succAbove]
    by_cases hlt : x.val < y.val
    · simp only [hlt, ↓reduceDIte]
      have hlt' : (⟨x.val, by have := y.isLt; omega⟩ : Fin m).castSucc < y := hlt
      simp only [hlt', ↓reduceIte, Fin.val_castSucc]
    · simp only [hlt, ↓reduceDIte]
      have hnv : x.val ≠ y.val := fun hv => hne (Fin.ext hv)
      have hc : ¬ (⟨x.val - 1, by have := x.isLt; have := y.isLt; omega⟩ : Fin m).castSucc < y := by
        change ¬ (x.val - 1 < y.val); omega
      simp only [hc, ↓reduceIte, Fin.val_succ]; omega
  let B := Fin (m + 1) ×
    ({ g : Fin t → Fin m // Function.Surjective g } ⊕
     { g : Fin t → Fin (m + 1) // Function.Surjective g })
  have hcardB : Fintype.card B =
      (m + 1) * (Fintype.card { g : Fin t → Fin m // Function.Surjective g } +
        Fintype.card { g : Fin t → Fin (m + 1) // Function.Surjective g }) := by
    simp [B]
  rw [← hcardB]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨h, hh⟩ =>
        let y := h (Fin.last t)
        if hy : ∃ i : Fin t, h i.castSucc = y then
          (y, Sum.inr ⟨fun i => h i.castSucc, fun z => by
            obtain ⟨x, hx⟩ := hh z
            by_cases hlast : x = Fin.last t
            · obtain ⟨i, hi⟩ := hy
              have hyz : y = z := by subst hlast; exact hx
              exact ⟨i, hi.trans hyz⟩
            · have hlt : x.val < t := by
                have := x.isLt
                have hnv : x.val ≠ t := fun hv => hlast (Fin.ext hv)
                omega
              exact ⟨⟨x.val, hlt⟩, by simpa [Fin.castSucc] using hx⟩⟩)
        else
          (y, Sum.inl ⟨fun i => dropVal y (h i.castSucc) (fun heq => hy ⟨i, heq⟩), fun w => by
            obtain ⟨x, hx⟩ := hh (y.succAbove w)
            have hlast : x ≠ Fin.last t := fun heq =>
              Fin.succAbove_ne y w (hx.symm.trans (heq ▸ rfl))
            have hlt : x.val < t := by
              have := x.isLt
              have hnv : x.val ≠ t := fun hv => hlast (Fin.ext hv)
              omega
            refine ⟨⟨x.val, hlt⟩, ?_⟩
            have hcast : (⟨x.val, hlt⟩ : Fin t).castSucc = x := Fin.ext rfl
            simp only [hcast, hx, hdrop_succAbove]⟩)
      invFun := fun ⟨y, s⟩ =>
        match s with
        | Sum.inr ⟨g, hg⟩ =>
          ⟨Fin.snoc (α := fun _ => Fin (m + 1)) g y, fun z => by
            obtain ⟨i, hi⟩ := hg z
            exact ⟨i.castSucc, by simpa [Fin.snoc_castSucc] using hi⟩⟩
        | Sum.inl ⟨g, hg⟩ =>
          ⟨Fin.snoc (α := fun _ => Fin (m + 1)) (fun i => y.succAbove (g i)) y, fun z => by
            by_cases hzy : z = y
            · subst hzy; exact ⟨Fin.last t, by simp [Fin.snoc_last]⟩
            · obtain ⟨w, rfl⟩ := Fin.exists_succAbove_eq hzy
              obtain ⟨i, hi⟩ := hg w
              exact ⟨i.castSucc, by simp [Fin.snoc_castSucc, hi]⟩⟩
      left_inv := fun ⟨h, hh⟩ => by
        dsimp only
        split_ifs with hy
        · apply Subtype.ext
          funext x
          dsimp only
          by_cases hlast : x = Fin.last t
          · subst hlast; simp [Fin.snoc_last]
          · have hlt : x.val < t := by
              have := x.isLt; have hnv : x.val ≠ t := fun hv => hlast (Fin.ext hv); omega
            have hcast : (⟨x.val, hlt⟩ : Fin t).castSucc = x := Fin.ext rfl
            rw [← hcast, Fin.snoc_castSucc]
        · apply Subtype.ext
          funext x
          dsimp only
          by_cases hlast : x = Fin.last t
          · subst hlast; simp [Fin.snoc_last]
          · have hlt : x.val < t := by
              have := x.isLt; have hnv : x.val ≠ t := fun hv => hlast (Fin.ext hv); omega
            have hcast : (⟨x.val, hlt⟩ : Fin t).castSucc = x := Fin.ext rfl
            rw [← hcast, Fin.snoc_castSucc]
            exact hsuccAbove_drop _ _ (fun heq => hy ⟨⟨x.val, hlt⟩, by simpa [hcast] using heq⟩)
      right_inv := fun ⟨y, s⟩ => by
        cases s with
        | inr g =>
          dsimp only
          have hlast : Fin.snoc (α := fun _ => Fin (m + 1)) g.1 y (Fin.last t) = y := by
            simp [Fin.snoc_last]
          have hex : ∃ i : Fin t, Fin.snoc (α := fun _ => Fin (m + 1)) g.1 y i.castSucc =
              Fin.snoc (α := fun _ => Fin (m + 1)) g.1 y (Fin.last t) := by
            obtain ⟨i, hi⟩ := g.2 y
            exact ⟨i, by simp [Fin.snoc_castSucc, hlast, hi]⟩
          simp only [hex, ↓reduceDIte]
          refine Prod.ext hlast (congrArg Sum.inr (Subtype.ext (funext fun i => ?_)))
          simp [Fin.snoc_castSucc]
        | inl g =>
          dsimp only
          have hlast : Fin.snoc (α := fun _ => Fin (m + 1)) (fun i => y.succAbove (g.1 i)) y (Fin.last t) = y := by
            simp [Fin.snoc_last]
          have hno : ¬ ∃ i : Fin t, Fin.snoc (α := fun _ => Fin (m + 1)) (fun i => y.succAbove (g.1 i)) y i.castSucc =
              Fin.snoc (α := fun _ => Fin (m + 1)) (fun i => y.succAbove (g.1 i)) y (Fin.last t) := by
            rintro ⟨i, hi⟩
            simp only [Fin.snoc_castSucc, hlast] at hi
            exact Fin.succAbove_ne y (g.1 i) hi
          simp only [hno, ↓reduceDIte]
          refine Prod.ext hlast (congrArg Sum.inl (Subtype.ext (funext fun i => ?_)))
          simp only [Fin.snoc_castSucc, hlast, hdrop_succAbove] }

/-- `surjCount` agrees identically with the computable recurrence `surjRec`. -/
theorem surjCount_eq_surjRec (t m : ℕ) : surjCount t m = surjRec t m := by
  induction t generalizing m with
  | zero =>
    cases m with
    | zero =>
      unfold surjCount surjRec
      exact Fintype.card_eq_one_iff.mpr
        ⟨⟨Fin.elim0, fun y => Fin.elim0 y⟩, fun ⟨g, _⟩ => Subtype.ext (funext fun x => Fin.elim0 x)⟩
    | succ m =>
      unfold surjCount surjRec
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨h, hh⟩ => let ⟨x, _⟩ := hh ⟨0, Nat.succ_pos m⟩; Fin.elim0 x⟩
  | succ t ih =>
    cases m with
    | zero =>
      unfold surjCount surjRec
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨h, _⟩ => Fin.elim0 (h ⟨0, Nat.succ_pos t⟩)⟩
    | succ m =>
      rw [surjCount_succ_succ, surjRec, ih m, ih (m + 1)]

/-- `surjCount t m = 0` whenever `t < m`. -/
theorem surjCount_eq_zero_of_lt {t m : ℕ} (h : t < m) : surjCount t m = 0 := by
  rw [surjCount_eq_surjRec]
  induction t generalizing m with
  | zero =>
    cases m with
    | zero => omega
    | succ m => rfl
  | succ t ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [surjRec]
      rw [ih (by omega), ih (by omega)]
      ring

/-- A `Q(m)`-ranking for Yan's `n`-state full automaton (`n > 1`, `1 ≤ m < n`): a function
`f : Fin (n - 1) → Fin (2 * m)` that attains every odd rank `1, 3, ..., 2 * m - 1` (Yan 2008 §4.2). -/
abbrev QRanking (n m : ℕ) : Type :=
  { f : Fin (n - 1) → Fin (2 * m) // ∀ j : Fin m, ∃ q : Fin (n - 1), (f q).val = 2 * j.val + 1 }

/-- Number `L(n, m)` of distinct `Q(m)`-rankings on `n - 1` main states. -/
noncomputable def qRankingCount (n m : ℕ) : ℕ :=
  Fintype.card (QRanking n m)

/-- Yan's lower-bound function `L(n) = max_{1 ≤ m ≤ n - 1} L(n, m)` (Yan 2008, §4.2). -/
noncomputable def yanLowerBound (n : ℕ) : ℕ :=
  (Finset.Icc 1 (n - 1)).sup (fun m => qRankingCount n m)

/-- Computable formula for `qRankingCount n m`. -/
def qRankingRec (n m : ℕ) : ℕ :=
  ∑ t ∈ Finset.Icc m (n - 1), (n - 1).choose t * surjRec t m * m ^ (n - 1 - t)

/-- Computable formula for `yanLowerBound n`. -/
def yanLowerBoundRec (n : ℕ) : ℕ :=
  (Finset.Icc 1 (n - 1)).sup (fun m => qRankingRec n m)

/-- Total number `T(n) = ∑_{m=1}^{n-1} L(n, m)` of `Q`-rankings across all `1 ≤ m ≤ n - 1`. -/
noncomputable def totalQRankingCount (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 (n - 1), qRankingCount n m

/-- Helper: summing a cardinality-only function over all subsets of `Fin N`. -/
theorem sum_subsets_card {N : ℕ} (f : ℕ → ℕ) :
    ∑ S : Finset (Fin N), f S.card = ∑ t ∈ Finset.Iic N, N.choose t * f t := by
  classical
  have hpart : (Finset.univ : Finset (Finset (Fin N))) =
      (Finset.Iic N).biUnion (fun t => (Finset.univ : Finset (Fin N)).powersetCard t) := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    exact ⟨S.card, by simpa using S.card_le_univ, rfl⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun t _ => ?_
    have hconst : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard t, f S.card = f t := by
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro t₁ _ t₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

/-- **Exact `Q(m)`-Ranking Counting Formula (Yan 2008, Appendix Lemma):**
`qRankingCount n m = ∑_{t = m}^{n - 1} C(n - 1, t) · surjCount(t, m) · m^{n - 1 - t}`. -/
theorem qRankingCount_eq_sum (n m : ℕ) :
    qRankingCount n m =
      ∑ t ∈ Finset.Icc m (n - 1), (n - 1).choose t * surjCount t m * m ^ (n - 1 - t) := by
  classical
  unfold qRankingCount
  let oddSet : QRanking n m → Finset (Fin (n - 1)) :=
    fun f => Finset.univ.filter (fun q => (f.1 q).val % 2 = 1)
  have hfiber : ∀ S : Finset (Fin (n - 1)),
      Fintype.card { f : QRanking n m // oddSet f = S } =
        surjCount S.card m * m ^ (n - 1 - S.card) := by
    intro S
    let eS : { q : Fin (n - 1) // q ∈ S } ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
    let eSc : { q : Fin (n - 1) // q ∉ S } ≃ Fin (n - 1 - S.card) :=
      Fintype.equivFinOfCardEq (by
        have hc : (Sᶜ : Finset (Fin (n - 1))).card = n - 1 - S.card := by
          rw [Finset.card_compl, Fintype.card_fin]
        simp)
    let Target := { h : Fin S.card → Fin m // Function.Surjective h } ×
      (Fin (n - 1 - S.card) → Fin m)
    have hcardT : Fintype.card Target = surjCount S.card m * m ^ (n - 1 - S.card) := by
      simp [Target, surjCount]
    rw [← hcardT]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨⟨f, hf⟩, hodd⟩ =>
          (⟨fun i => ⟨(f (eS.symm i).1).val / 2, by have := (f (eS.symm i).1).isLt; omega⟩,
            fun j => by
              obtain ⟨q, hq⟩ := hf j
              have hqS : q ∈ S := by
                rw [← hodd]; simp [oddSet, hq]
              refine ⟨eS ⟨q, hqS⟩, ?_⟩
              ext; simp only [Equiv.symm_apply_apply, hq]; omega⟩,
           fun k => ⟨(f (eSc.symm k).1).val / 2, by have := (f (eSc.symm k).1).isLt; omega⟩)
        invFun := fun ⟨⟨h, hh⟩, ev⟩ =>
          ⟨⟨fun q => if hq : q ∈ S then
              ⟨2 * (h (eS ⟨q, hq⟩)).val + 1, by have := (h (eS ⟨q, hq⟩)).isLt; omega⟩
            else
              ⟨2 * (ev (eSc ⟨q, hq⟩)).val, by have := (ev (eSc ⟨q, hq⟩)).isLt; omega⟩,
            fun j => by
              obtain ⟨i, hi⟩ := hh j
              refine ⟨(eS.symm i).1, ?_⟩
              have hmem : (eS.symm i).1 ∈ S := (eS.symm i).2
              simp [hmem, hi]⟩,
           by
            ext q
            simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hq : q ∈ S <;> simp [hq]⟩
        left_inv := fun ⟨⟨f, hf⟩, hodd⟩ => by
          apply Subtype.ext; apply Subtype.ext; funext q
          by_cases hq : q ∈ S
          · have hmod : (f q).val % 2 = 1 := by
              have : q ∈ oddSet ⟨f, hf⟩ := hodd.symm ▸ hq
              simpa [oddSet] using this
            ext; simp only [hq, ↓reduceDIte, Equiv.symm_apply_apply]; omega
          · have hmod : (f q).val % 2 ≠ 1 := by
              intro hm
              have : q ∈ oddSet ⟨f, hf⟩ := by simp [oddSet, hm]
              exact hq (hodd ▸ this)
            ext; simp only [hq, ↓reduceDIte, Equiv.symm_apply_apply]; omega
        right_inv := fun ⟨⟨h, hh⟩, ev⟩ => by
          apply Prod.ext
          · apply Subtype.ext; funext i; ext
            have hmem : (eS.symm i).1 ∈ S := (eS.symm i).2
            have hsub : (⟨(eS.symm i).1, hmem⟩ : { q : Fin (n - 1) // q ∈ S }) = eS.symm i := rfl
            simp only [hmem, ↓reduceDIte, hsub, Equiv.apply_symm_apply]; omega
          · funext k; ext
            have hmem : (eSc.symm k).1 ∉ S := (eSc.symm k).2
            simp [hmem] }
  rw [card_eq_sum_fiber oddSet]
  simp_rw [hfiber]
  rw [sum_subsets_card (fun t => surjCount t m * m ^ (n - 1 - t))]
  rw [← Finset.sum_subset (s₁ := Finset.Icc m (n - 1)) (s₂ := Finset.Iic (n - 1))]
  · refine Finset.sum_congr rfl fun t _ => by ring
  · intro t ht
    simp only [Finset.mem_Icc, Finset.mem_Iic] at ht ⊢
    exact ht.2
  · intro t ht hnot
    simp only [Finset.mem_Iic, Finset.mem_Icc, not_and_or, not_le] at ht hnot
    have hlt : t < m := by omega
    rw [surjCount_eq_zero_of_lt hlt]
    simp

/-- `qRankingCount` agrees identically with the computable formula `qRankingRec`. -/
theorem qRankingCount_eq_rec (n m : ℕ) : qRankingCount n m = qRankingRec n m := by
  rw [qRankingCount_eq_sum]
  unfold qRankingRec
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [surjCount_eq_surjRec]

/-- `yanLowerBound` agrees identically with `yanLowerBoundRec`. -/
theorem yanLowerBound_eq_rec (n : ℕ) : yanLowerBound n = yanLowerBoundRec n := by
  unfold yanLowerBound yanLowerBoundRec
  refine Finset.sup_congr rfl fun m _ => qRankingCount_eq_rec n m

/-- Concrete verified exact values of `qRankingCount`, `yanLowerBound`, and `totalQRankingCount`
at `n = 2, 3, 4, 5` (exceeding `(n - 1)!` strictly from `n = 3` onward). -/
theorem qRankingCount_concrete_small :
    (yanLowerBound 2 = 1 ∧ totalQRankingCount 2 = 1) ∧
    (qRankingCount 3 1 = 3 ∧ qRankingCount 3 2 = 2 ∧
      yanLowerBound 3 = 3 ∧ totalQRankingCount 3 = 5) ∧
    (qRankingCount 4 1 = 7 ∧ qRankingCount 4 2 = 18 ∧ qRankingCount 4 3 = 6 ∧
      yanLowerBound 4 = 18 ∧ totalQRankingCount 4 = 31) ∧
    (qRankingCount 5 1 = 15 ∧ qRankingCount 5 2 = 110 ∧ qRankingCount 5 3 = 108 ∧
      qRankingCount 5 4 = 24 ∧ yanLowerBound 5 = 110 ∧ totalQRankingCount 5 = 257) := by
  simp only [qRankingCount_eq_rec, yanLowerBound_eq_rec, totalQRankingCount]
  decide

/-! ## Section 2: Elementary Stirling Bounds & Exact 3-Block-Size `Ω((0.76 n)^n)` Lower Bound -/

/-- Elementary Stirling lower bound: `(k / e)^k ≤ k!` for all `k : ℕ`, obtained directly from the
`k`-th term of the Taylor series of `exp k`. -/
theorem factorial_ge_div_exp_pow (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hsum := Real.sum_le_exp_of_nonneg (x := (k : ℝ)) (Nat.cast_nonneg k) (k + 1)
  have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) := by
    refine Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ)) ?_
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
    intro i _
    positivity
  have hle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := hterm.trans hsum
  have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp] at hle
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_pow, div_le_iff₀ (pow_pos hpos k)]
  rw [div_le_iff₀ hfac_pos] at hle
  linarith

/-- Elementary Stirling upper bound: `k! ≤ e · k · (k / e)^k` for all `k ≥ 1`, proved by induction
using `Real.add_one_le_exp (-1 / (k + 1))`. -/
theorem factorial_le_exp_mul_div_exp_pow (k : ℕ) (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change ((1 : ℕ).factorial : ℝ) ≤ Real.exp 1 * ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) / Real.exp 1) ^ 1
      simp only [Nat.factorial_one, Nat.cast_one, pow_one, mul_one]
      have hne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      rw [mul_div_cancel₀ _ hne]
    | succ k =>
      set m : ℕ := k + 1
      have hm1 : 1 ≤ m := Nat.succ_pos k
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have hih := ih hm1
      -- Key inequality: `exp 1 ≤ ((m + 1) / m)^(m + 1)` from `m / (m + 1) ≤ exp (-1 / (m + 1))`.
      have hstep_exp : Real.exp 1 ≤ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) := by
        have h1 : (-1 : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 ≤ Real.exp ((-1 : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
          Real.add_one_le_exp _
        have hfrac : (-1 : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        rw [hfrac] at h1
        have hpow : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤
            (Real.exp ((-1 : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) :=
          pow_le_pow_left₀ (by positivity) h1 (m + 1)
        have hexp_m : (Real.exp ((-1 : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) = (Real.exp 1)⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]
          congr 1
          have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := hm1_pos.ne'
          field_simp
        rw [hexp_m] at hpow
        have hinv := inv_anti₀ (by positivity) hpow
        rw [inv_inv, ← inv_pow, inv_div] at hinv
        exact hinv
      have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac]
      calc ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)
          ≤ ((m + 1 : ℕ) : ℝ) * (Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) :=
            mul_le_mul_of_nonneg_left hih (le_of_lt hm1_pos)
        _ = Real.exp 1 * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) ^ (m + 1) / (Real.exp 1) ^ m) := by
            rw [div_pow]; ring
        _ ≤ Real.exp 1 * ((m + 1 : ℕ) : ℝ) *
              (((m + 1 : ℕ) : ℝ) ^ (m + 1) / (Real.exp 1) ^ (m + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ (pow_pos he_pos m) (pow_pos he_pos (m + 1))]
            have hmul : (m : ℝ) ^ (m + 1) * Real.exp 1 ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
              rw [div_pow] at hstep_exp
              have := mul_le_mul_of_nonneg_left hstep_exp (pow_nonneg (le_of_lt hm_pos) (m + 1))
              rwa [mul_div_cancel₀ _ (pow_pos hm_pos (m + 1)).ne'] at this
            calc (m : ℝ) ^ (m + 1) * (Real.exp 1) ^ (m + 1)
                = ((m : ℝ) ^ (m + 1) * Real.exp 1) * (Real.exp 1) ^ m := by
                    rw [pow_succ]; ring
              _ ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) * (Real.exp 1) ^ m :=
                    mul_le_mul_of_nonneg_right hmul (pow_nonneg (le_of_lt he_pos) m)
        _ = Real.exp 1 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
            rw [div_pow]

/-- Canonical slot index type for the 3-block-size profile `(c0, c1, c2, c3)`. -/
abbrev ProfileDom (c0 c1 c2 c3 : ℕ) : Type :=
  Fin c0 ⊕ Fin c1 ⊕ (Fin c2 × Fin 2) ⊕ (Fin c3 × Fin 3)

/-- Canonical odd-rank slot index type for `(c1, c2, c3)`. -/
abbrev RankDom (c1 c2 c3 : ℕ) : Type :=
  Fin c1 ⊕ Fin c2 ⊕ Fin c3

/-- **Exact 3-Block-Size Multinomial Fiber-Counting Inequality (`qRankingCount_profile_mul_le`):**
For any `c0, c1, c2, c3` with `c0 + c1 + 2 * c2 + 3 * c3 = n - 1` and `m = c1 + c2 + c3`,
`(n - 1)! * m! * m^{c0} ≤ qRankingCount n m * (c0! * c1! * c2! * c3! * 2^{c2} * 6^{c3})`. -/
theorem qRankingCount_profile_mul_le {n m c0 c1 c2 c3 : ℕ}
    (hsum : c0 + c1 + 2 * c2 + 3 * c3 = n - 1) (hm : c1 + c2 + c3 = m) :
    (n - 1).factorial * m.factorial * m ^ c0 ≤
      qRankingCount n m *
        (c0.factorial * c1.factorial * c2.factorial * c3.factorial * 2 ^ c2 * 6 ^ c3) := by
  classical
  have hcardP : Fintype.card (ProfileDom c0 c1 c2 c3) = n - 1 := by
    simp only [ProfileDom, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hcardR : Fintype.card (RankDom c1 c2 c3) = m := by
    simp only [RankDom, Fintype.card_sum, Fintype.card_fin]
    omega
  let eP : ProfileDom c0 c1 c2 c3 ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hcardP
  let eR : RankDom c1 c2 c3 ≃ Fin m := Fintype.equivFinOfCardEq hcardR
  let Dom := Equiv.Perm (Fin (n - 1)) × Equiv.Perm (Fin m) × (Fin c0 → Fin m)
  let Sym := Equiv.Perm (Fin c0) × Equiv.Perm (Fin c1) × Equiv.Perm (Fin c2) ×
    Equiv.Perm (Fin c3) × (Fin c2 → Equiv.Perm (Fin 2)) × (Fin c3 → Equiv.Perm (Fin 3))
  have hcardDom : Fintype.card Dom = (n - 1).factorial * m.factorial * m ^ c0 := by
    simp only [Dom, Fintype.card_prod, Fintype.card_perm, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ]
    ring
  have hcardSym : Fintype.card Sym =
      c0.factorial * c1.factorial * c2.factorial * c3.factorial * 2 ^ c2 * 6 ^ c3 := by
    simp only [Sym, Fintype.card_prod, Fintype.card_perm, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ]
    have h2 : Nat.factorial 2 = 2 := by decide
    have h3 : Nat.factorial 3 = 6 := by decide
    rw [h2, h3]
    ring
  -- Define `Φ : Dom → QRanking n m`.
  let Φ : Dom → QRanking n m := fun ⟨σ, τ, ev⟩ =>
    ⟨fun q => match eP.symm (σ.symm q) with
      | Sum.inl i => ⟨2 * (ev i).val, by have := (ev i).isLt; omega⟩
      | Sum.inr (Sum.inl j) =>
          ⟨2 * (τ (eR (Sum.inl j))).val + 1, by have := (τ (eR (Sum.inl j))).isLt; omega⟩
      | Sum.inr (Sum.inr (Sum.inl (j, _))) =>
          ⟨2 * (τ (eR (Sum.inr (Sum.inl j)))).val + 1,
            by have := (τ (eR (Sum.inr (Sum.inl j)))).isLt; omega⟩
      | Sum.inr (Sum.inr (Sum.inr (j, _))) =>
          ⟨2 * (τ (eR (Sum.inr (Sum.inr j)))).val + 1,
            by have := (τ (eR (Sum.inr (Sum.inr j)))).isLt; omega⟩,
     fun r => by
      match hpre : eR.symm (τ.symm r) with
      | Sum.inl j =>
        refine ⟨σ (eP (Sum.inr (Sum.inl j))), ?_⟩
        simp only [Equiv.symm_apply_apply]
        have hτ : τ (eR (Sum.inl j)) = r := by
          rw [← hpre, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        simp [hτ]
      | Sum.inr (Sum.inl j) =>
        refine ⟨σ (eP (Sum.inr (Sum.inr (Sum.inl (j, ⟨0, by decide⟩))))), ?_⟩
        simp only [Equiv.symm_apply_apply]
        have hτ : τ (eR (Sum.inr (Sum.inl j))) = r := by
          rw [← hpre, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        simp [hτ]
      | Sum.inr (Sum.inr j) =>
        refine ⟨σ (eP (Sum.inr (Sum.inr (Sum.inr (j, ⟨0, by decide⟩))))), ?_⟩
        simp only [Equiv.symm_apply_apply]
        have hτ : τ (eR (Sum.inr (Sum.inr j))) = r := by
          rw [← hpre, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        simp [hτ]⟩
  -- For every `y : QRanking n m`, every fiber `{ x // Φ x = y }` injects into `Sym`.
  have hfiber_le : ∀ y : QRanking n m, Fintype.card { x : Dom // Φ x = y } ≤ Fintype.card Sym := by
    intro y
    by_cases hne : Nonempty { x : Dom // Φ x = y }
    · obtain ⟨⟨⟨σ₀, τ₀, ev₀⟩, hy₀⟩⟩ := hne
      -- Fiber cardinality of odd rank `2 * r + 1` under `Φ (σ, τ, ev)` determines which summand of
      -- `RankDom` `eR.symm (τ.symm r)` belongs to!
      have hodd_card : ∀ (σ : Equiv.Perm (Fin (n - 1))) (τ : Equiv.Perm (Fin m))
          (ev : Fin c0 → Fin m) (r : Fin m),
          (Finset.univ.filter fun q => ((Φ (σ, τ, ev)).1 q).val = 2 * r.val + 1).card =
            match eR.symm (τ.symm r) with
            | Sum.inl _ => 1
            | Sum.inr (Sum.inl _) => 2
            | Sum.inr (Sum.inr _) => 3 := by
        intro σ τ ev r
        let S := Finset.univ.filter fun q : Fin (n - 1) =>
          ((Φ (σ, τ, ev)).1 q).val = 2 * r.val + 1
        have hmem_iff : ∀ u : ProfileDom c0 c1 c2 c3,
            σ (eP u) ∈ S ↔
              match u with
              | Sum.inl _ => False
              | Sum.inr (Sum.inl j) => eR.symm (τ.symm r) = Sum.inl j
              | Sum.inr (Sum.inr (Sum.inl (j, _))) => eR.symm (τ.symm r) = Sum.inr (Sum.inl j)
              | Sum.inr (Sum.inr (Sum.inr (j, _))) => eR.symm (τ.symm r) = Sum.inr (Sum.inr j) := by
          intro u
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Φ, Equiv.symm_apply_apply]
          cases u with
          | inl i => simp only [iff_false]; omega
          | inr u =>
            cases u with
            | inl j =>
              simp only
              constructor
              · intro h
                have hτ : τ (eR (Sum.inl j)) = r := Fin.ext (by omega)
                rw [← hτ, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
              · intro h
                have hτ : τ (eR (Sum.inl j)) = r := by
                  rw [← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                simp [hτ]
            | inr u =>
              cases u with
              | inl p =>
                rcases p with ⟨j, b⟩
                simp only
                constructor
                · intro h
                  have hτ : τ (eR (Sum.inr (Sum.inl j))) = r := Fin.ext (by omega)
                  rw [← hτ, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
                · intro h
                  have hτ : τ (eR (Sum.inr (Sum.inl j))) = r := by
                    rw [← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                  simp [hτ]
              | inr p =>
                rcases p with ⟨j, b⟩
                simp only
                constructor
                · intro h
                  have hτ : τ (eR (Sum.inr (Sum.inr j))) = r := Fin.ext (by omega)
                  rw [← hτ, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
                · intro h
                  have hτ : τ (eR (Sum.inr (Sum.inr j))) = r := by
                    rw [← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                  simp [hτ]
        have hbij : S.card = (Finset.univ.filter fun u : ProfileDom c0 c1 c2 c3 =>
            σ (eP u) ∈ S).card := by
          refine Finset.card_bij (fun q _ => eP.symm (σ.symm q)) ?_ ?_ ?_
          · intro q hq; simp [hq]
          · intro q₁ _ q₂ _ h; exact σ.symm.injective (eP.symm.injective h)
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact ⟨σ (eP u), hu, by simp⟩
        rw [hbij]
        cases hr : eR.symm (τ.symm r) with
        | inl j =>
          have hset : (Finset.univ.filter fun u : ProfileDom c0 c1 c2 c3 => σ (eP u) ∈ S) =
              {Sum.inr (Sum.inl j)} := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              hmem_iff, hr]
            cases u with
            | inl _ => simp
            | inr u =>
              cases u with
              | inl j' => simp [eq_comm]
              | inr u => cases u with | inl _ => simp | inr _ => simp
          rw [hset]; simp
        | inr z =>
          cases z with
          | inl j =>
            have hset : (Finset.univ.filter fun u : ProfileDom c0 c1 c2 c3 => σ (eP u) ∈ S) =
                (Finset.univ : Finset (Fin 2)).image
                  (fun b => Sum.inr (Sum.inr (Sum.inl (j, b)))) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                hmem_iff, hr]
              cases u with
              | inl _ => simp
              | inr u =>
                cases u with
                | inl _ => simp
                | inr u =>
                  cases u with
                  | inl p => rcases p with ⟨j', b⟩; simp [eq_comm]
                  | inr _ => simp
            rw [hset, Finset.card_image_of_injective]
            · simp
            · intro b₁ b₂ h; injection h with h; injection h with h; injection h with h
              exact (Prod.mk.inj h).2
          | inr j =>
            have hset : (Finset.univ.filter fun u : ProfileDom c0 c1 c2 c3 => σ (eP u) ∈ S) =
                (Finset.univ : Finset (Fin 3)).image
                  (fun b => Sum.inr (Sum.inr (Sum.inr (j, b)))) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                hmem_iff, hr]
              cases u with
              | inl _ => simp
              | inr u =>
                cases u with
                | inl _ => simp
                | inr u =>
                  cases u with
                  | inl _ => simp
                  | inr p => rcases p with ⟨j', b⟩; simp [eq_comm]
            rw [hset, Finset.card_image_of_injective]
            · simp
            · intro b₁ b₂ h; injection h with h; injection h with h; injection h with h
              exact (Prod.mk.inj h).2
      -- Build the explicit symmetry action `act : Sym → Dom` sending `(σ₀, τ₀, ev₀)` through `Sym`
      -- and show EVERY `(σ, τ, ev)` in the fiber `Φ x = y` lies in the range of `act`!
      -- Even cleaner: build `act : Sym → Dom` and show `{ x // Φ x = y }` embeds into `Sym` by
      -- proving `∀ x, Φ x = y → ∃ g : Sym, act g = x`! Then `|fiber| ≤ |Sym|` immediately!
      let actSlot : Sym → Equiv.Perm (ProfileDom c0 c1 c2 c3) :=
        fun ⟨π0, π1, π2, π3, ρ2, ρ3⟩ =>
          { toFun := fun
              | Sum.inl i => Sum.inl (π0 i)
              | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl (π1 j))
              | Sum.inr (Sum.inr (Sum.inl (j, b))) => Sum.inr (Sum.inr (Sum.inl (π2 j, ρ2 j b)))
              | Sum.inr (Sum.inr (Sum.inr (j, b))) => Sum.inr (Sum.inr (Sum.inr (π3 j, ρ3 j b)))
            invFun := fun
              | Sum.inl i => Sum.inl (π0.symm i)
              | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl (π1.symm j))
              | Sum.inr (Sum.inr (Sum.inl (j, b))) =>
                  Sum.inr (Sum.inr (Sum.inl (π2.symm j, (ρ2 (π2.symm j)).symm b)))
              | Sum.inr (Sum.inr (Sum.inr (j, b))) =>
                  Sum.inr (Sum.inr (Sum.inr (π3.symm j, (ρ3 (π3.symm j)).symm b)))
            left_inv := fun u => by
              cases u with
              | inl i => simp
              | inr u => cases u with
                | inl j => simp
                | inr u => cases u with
                  | inl p => rcases p with ⟨j, b⟩; simp
                  | inr p => rcases p with ⟨j, b⟩; simp
            right_inv := fun u => by
              cases u with
              | inl i => simp
              | inr u => cases u with
                | inl j => simp
                | inr u => cases u with
                  | inl p => rcases p with ⟨j, b⟩; simp
                  | inr p => rcases p with ⟨j, b⟩; simp }
      let actRank : Sym → Equiv.Perm (RankDom c1 c2 c3) :=
        fun ⟨_, π1, π2, π3, _, _⟩ =>
          { toFun := fun
              | Sum.inl j => Sum.inl (π1 j)
              | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl (π2 j))
              | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr (π3 j))
            invFun := fun
              | Sum.inl j => Sum.inl (π1.symm j)
              | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl (π2.symm j))
              | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr (π3.symm j))
            left_inv := fun r => by cases r with | inl _ => simp | inr r => cases r <;> simp
            right_inv := fun r => by cases r with | inl _ => simp | inr r => cases r <;> simp }
      let act : Sym → Dom := fun g =>
        (σ₀ * eP.symm.trans ((actSlot g).trans eP),
         τ₀ * eR.symm.trans ((actRank g).trans eR),
         fun i => ev₀ (g.1 i))
      -- Show every `⟨x, hx⟩` in the fiber has a preimage `g : Sym` under `act`.
      have hsurj_fiber : ∀ x : { x : Dom // Φ x = y }, ∃ g : Sym, act g = x.1 := by
        rintro ⟨⟨σ, τ, ev⟩, hxy⟩
        have heq_fn : Φ (σ, τ, ev) = Φ (σ₀, τ₀, ev₀) := hxy.trans hy₀.symm
        let ψP : Equiv.Perm (ProfileDom c0 c1 c2 c3) :=
          eP.trans ((σ₀.symm * σ).trans eP.symm)
        let ψR : Equiv.Perm (RankDom c1 c2 c3) :=
          eR.trans ((τ₀.symm * τ).trans eR.symm)
        -- Key property of `ψR`: preserves the summand (`inl`, `inr inl`, `inr inr`) because
        -- `hodd_card` agrees on `Φ (σ, τ, ev) = Φ (σ₀, τ₀, ev₀)`!
        have hψR_tag : ∀ r : RankDom c1 c2 c3,
            (match r with | Sum.inl _ => 1 | Sum.inr (Sum.inl _) => 2 | Sum.inr (Sum.inr _) => 3) =
            (match ψR r with | Sum.inl _ => 1 | Sum.inr (Sum.inl _) => 2 | Sum.inr (Sum.inr _) => 3) := by
          intro r
          have hc1 := hodd_card σ τ ev (τ (eR r))
          have hc2 := hodd_card σ₀ τ₀ ev₀ (τ (eR r))
          rw [heq_fn] at hc1
          have h1 : eR.symm (τ.symm (τ (eR r))) = r := by simp
          have h2 : eR.symm (τ₀.symm (τ (eR r))) = ψR r := by simp [ψR]
          rw [h1] at hc1
          rw [h2] at hc2
          exact hc1.symm.trans hc2
        -- Key property of `ψP`: preserves evenness (`inl`) and matches `ψR` on odd blocks!
        have hψP_even : ∀ i : Fin c0, ∃ i' : Fin c0, ψP (Sum.inl i) = Sum.inl i' ∧ ev i = ev₀ i' := by
          intro i
          have hv := congrArg (fun f : QRanking n m => (f.1 (σ (eP (Sum.inl i)))).val) heq_fn
          have hL : ((Φ (σ, τ, ev)).1 (σ (eP (Sum.inl i)))).val = 2 * (ev i).val := by
            simp [Φ]
          have hR_arg : eP.symm (σ₀.symm (σ (eP (Sum.inl i)))) = ψP (Sum.inl i) := by
            simp [ψP]
          rw [hL] at hv
          simp only [Φ, hR_arg] at hv
          cases hpi : ψP (Sum.inl i) with
          | inl i' =>
            rw [hpi] at hv; dsimp only at hv
            exact ⟨i', rfl, Fin.ext (by omega)⟩
          | inr u =>
            rw [hpi] at hv
            cases u with
            | inl _ => dsimp only at hv; omega
            | inr u => cases u <;> (dsimp only at hv; omega)
        -- Extract `π1, π2, π3` from `ψR`!
        have hψR_1 : ∀ j : Fin c1, ∃ j' : Fin c1, ψR (Sum.inl j) = Sum.inl j' := by
          intro j; have ht := hψR_tag (Sum.inl j)
          cases h : ψR (Sum.inl j) with
          | inl j' => exact ⟨j', rfl⟩
          | inr z => rw [h] at ht; cases z <;> simp at ht
        have hψR_2 : ∀ j : Fin c2, ∃ j' : Fin c2, ψR (Sum.inr (Sum.inl j)) = Sum.inr (Sum.inl j') := by
          intro j; have ht := hψR_tag (Sum.inr (Sum.inl j))
          cases h : ψR (Sum.inr (Sum.inl j)) with
          | inl _ => rw [h] at ht; simp at ht
          | inr z => cases z with
            | inl j' => exact ⟨j', rfl⟩
            | inr _ => rw [h] at ht; simp at ht
        have hψR_3 : ∀ j : Fin c3, ∃ j' : Fin c3, ψR (Sum.inr (Sum.inr j)) = Sum.inr (Sum.inr j') := by
          intro j; have ht := hψR_tag (Sum.inr (Sum.inr j))
          cases h : ψR (Sum.inr (Sum.inr j)) with
          | inl _ => rw [h] at ht; simp at ht
          | inr z => cases z with
            | inl _ => rw [h] at ht; simp at ht
            | inr j' => exact ⟨j', rfl⟩
        choose f0 hf0_eq hf0_ev using hψP_even
        choose f1 hf1 using hψR_1
        choose f2 hf2 using hψR_2
        choose f3 hf3 using hψR_3
        -- Show `ψP` maps `inr (inl j) ↦ inr (inl (f1 j))`, `inr (inr (inl (j, b))) ↦ inr (inr (inl (f2 j, b')))`, etc.
        have hψP_1 : ∀ j : Fin c1, ψP (Sum.inr (Sum.inl j)) = Sum.inr (Sum.inl (f1 j)) := by
          intro j
          have hv := congrArg (fun f : QRanking n m => (f.1 (σ (eP (Sum.inr (Sum.inl j))))).val) heq_fn
          have hL : ((Φ (σ, τ, ev)).1 (σ (eP (Sum.inr (Sum.inl j))))).val =
              2 * (τ (eR (Sum.inl j))).val + 1 := by simp [Φ]
          have hR_arg : eP.symm (σ₀.symm (σ (eP (Sum.inr (Sum.inl j))))) = ψP (Sum.inr (Sum.inl j)) := by
            simp [ψP]
          have hτeq : τ (eR (Sum.inl j)) = τ₀ (eR (Sum.inl (f1 j))) := by
            have h := hf1 j
            simp only [ψR, Equiv.trans_apply, Equiv.Perm.mul_apply] at h
            have h' := congrArg (fun x => τ₀ (eR x)) h
            simpa using h'
          rw [hL, hτeq] at hv
          simp only [Φ, hR_arg] at hv
          cases hp : ψP (Sum.inr (Sum.inl j)) with
          | inl _ => rw [hp] at hv; dsimp only at hv; omega
          | inr u =>
            rw [hp] at hv
            cases u with
            | inl j' =>
              dsimp only at hv
              have hfin : τ₀ (eR (Sum.inl (f1 j))) = τ₀ (eR (Sum.inl j')) := Fin.ext (by omega)
              have hsum := eR.injective (τ₀.injective hfin)
              injection hsum with hj'
              rw [← hj']
            | inr u =>
              cases u with
              | inl p =>
                dsimp only at hv
                have hfin : τ₀ (eR (Sum.inl (f1 j))) = τ₀ (eR (Sum.inr (Sum.inl p.1))) :=
                  Fin.ext (by omega)
                have hsum := eR.injective (τ₀.injective hfin)
                cases hsum
              | inr p =>
                dsimp only at hv
                have hfin : τ₀ (eR (Sum.inl (f1 j))) = τ₀ (eR (Sum.inr (Sum.inr p.1))) :=
                  Fin.ext (by omega)
                have hsum := eR.injective (τ₀.injective hfin)
                cases hsum
        have hψP_2 : ∀ (j : Fin c2) (b : Fin 2), ∃ b' : Fin 2,
            ψP (Sum.inr (Sum.inr (Sum.inl (j, b)))) = Sum.inr (Sum.inr (Sum.inl (f2 j, b'))) := by
          intro j b
          have hv := congrArg (fun f : QRanking n m =>
            (f.1 (σ (eP (Sum.inr (Sum.inr (Sum.inl (j, b))))))).val) heq_fn
          have hL : ((Φ (σ, τ, ev)).1 (σ (eP (Sum.inr (Sum.inr (Sum.inl (j, b))))))).val =
              2 * (τ (eR (Sum.inr (Sum.inl j)))).val + 1 := by simp [Φ]
          have hR_arg : eP.symm (σ₀.symm (σ (eP (Sum.inr (Sum.inr (Sum.inl (j, b))))))) =
              ψP (Sum.inr (Sum.inr (Sum.inl (j, b)))) := by simp [ψP]
          have hτeq : τ (eR (Sum.inr (Sum.inl j))) = τ₀ (eR (Sum.inr (Sum.inl (f2 j)))) := by
            have h := hf2 j
            simp only [ψR, Equiv.trans_apply, Equiv.Perm.mul_apply] at h
            have h' := congrArg (fun x => τ₀ (eR x)) h
            simpa using h'
          rw [hL, hτeq] at hv
          simp only [Φ, hR_arg] at hv
          cases hp : ψP (Sum.inr (Sum.inr (Sum.inl (j, b)))) with
          | inl _ => rw [hp] at hv; dsimp only at hv; omega
          | inr u =>
            rw [hp] at hv
            cases u with
            | inl j' =>
              dsimp only at hv
              have hfin : τ₀ (eR (Sum.inr (Sum.inl (f2 j)))) = τ₀ (eR (Sum.inl j')) :=
                Fin.ext (by omega)
              cases (eR.injective (τ₀.injective hfin))
            | inr u =>
              cases u with
              | inl p =>
                dsimp only at hv
                have hfin : τ₀ (eR (Sum.inr (Sum.inl (f2 j)))) = τ₀ (eR (Sum.inr (Sum.inl p.1))) :=
                  Fin.ext (by omega)
                have hsum := eR.injective (τ₀.injective hfin)
                injection hsum with hsum'
                injection hsum' with hj'
                exact ⟨p.2, by rw [hj']⟩
              | inr p =>
                dsimp only at hv
                have hfin : τ₀ (eR (Sum.inr (Sum.inl (f2 j)))) = τ₀ (eR (Sum.inr (Sum.inr p.1))) :=
                  Fin.ext (by omega)
                have hsum := eR.injective (τ₀.injective hfin)
                injection hsum with hsum'
                cases hsum'
        have hψP_3 : ∀ (j : Fin c3) (b : Fin 3), ∃ b' : Fin 3,
            ψP (Sum.inr (Sum.inr (Sum.inr (j, b)))) = Sum.inr (Sum.inr (Sum.inr (f3 j, b'))) := by
          intro j b
          have hv := congrArg (fun f : QRanking n m =>
            (f.1 (σ (eP (Sum.inr (Sum.inr (Sum.inr (j, b))))))).val) heq_fn
          have hL : ((Φ (σ, τ, ev)).1 (σ (eP (Sum.inr (Sum.inr (Sum.inr (j, b))))))).val =
              2 * (τ (eR (Sum.inr (Sum.inr j)))).val + 1 := by simp [Φ]
          have hR_arg : eP.symm (σ₀.symm (σ (eP (Sum.inr (Sum.inr (Sum.inr (j, b))))))) =
              ψP (Sum.inr (Sum.inr (Sum.inr (j, b)))) := by simp [ψP]
          have hτeq : τ (eR (Sum.inr (Sum.inr j))) = τ₀ (eR (Sum.inr (Sum.inr (f3 j)))) := by
            have h := hf3 j
            simp only [ψR, Equiv.trans_apply, Equiv.Perm.mul_apply] at h
            have h' := congrArg (fun x => τ₀ (eR x)) h
            simpa using h'
          rw [hL, hτeq] at hv
          simp only [Φ, hR_arg] at hv
          cases hp : ψP (Sum.inr (Sum.inr (Sum.inr (j, b)))) with
          | inl _ => rw [hp] at hv; dsimp only at hv; omega
          | inr u =>
            rw [hp] at hv
            cases u with
            | inl j' =>
              dsimp only at hv
              have hfin : τ₀ (eR (Sum.inr (Sum.inr (f3 j)))) = τ₀ (eR (Sum.inl j')) :=
                Fin.ext (by omega)
              cases (eR.injective (τ₀.injective hfin))
            | inr u =>
              cases u with
              | inl p =>
                dsimp only at hv
                have hfin : τ₀ (eR (Sum.inr (Sum.inr (f3 j)))) = τ₀ (eR (Sum.inr (Sum.inl p.1))) :=
                  Fin.ext (by omega)
                have hsum := eR.injective (τ₀.injective hfin)
                injection hsum with hsum'
                cases hsum'
              | inr p =>
                dsimp only at hv
                have hfin : τ₀ (eR (Sum.inr (Sum.inr (f3 j)))) = τ₀ (eR (Sum.inr (Sum.inr p.1))) :=
                  Fin.ext (by omega)
                have hsum := eR.injective (τ₀.injective hfin)
                injection hsum with hsum'
                injection hsum' with hj'
                exact ⟨p.2, by rw [hj']⟩
        choose g2 hg2 using hψP_2
        choose g3 hg3 using hψP_3
        -- Every `f0, f1, f2, f3, g2 j, g3 j` is injective on a finite type, hence a permutation!
        have hf0_inj : Function.Injective f0 := fun a b hab => by
          have h := ψP.injective ((hf0_eq a).trans ((congrArg Sum.inl hab).trans (hf0_eq b).symm))
          injection h
        have hf1_inj : Function.Injective f1 := fun a b hab => by
          have h := ψR.injective ((hf1 a).trans ((congrArg Sum.inl hab).trans (hf1 b).symm))
          injection h
        have hf2_inj : Function.Injective f2 := fun a b hab => by
          have h := ψR.injective ((hf2 a).trans
            ((congrArg (fun x => Sum.inr (Sum.inl x)) hab).trans (hf2 b).symm))
          injection h with h; injection h
        have hf3_inj : Function.Injective f3 := fun a b hab => by
          have h := ψR.injective ((hf3 a).trans
            ((congrArg (fun x => Sum.inr (Sum.inr x)) hab).trans (hf3 b).symm))
          injection h with h; injection h
        have hg2_inj : ∀ j, Function.Injective (g2 j) := fun j a b hab => by
          have h := ψP.injective ((hg2 j a).trans
            ((congrArg (fun x => Sum.inr (Sum.inr (Sum.inl (f2 j, x)))) hab).trans (hg2 j b).symm))
          injection h with h; injection h with h; injection h with h; exact (Prod.mk.inj h).2
        have hg3_inj : ∀ j, Function.Injective (g3 j) := fun j a b hab => by
          have h := ψP.injective ((hg3 j a).trans
            ((congrArg (fun x => Sum.inr (Sum.inr (Sum.inr (f3 j, x)))) hab).trans (hg3 j b).symm))
          injection h with h; injection h with h; injection h with h; exact (Prod.mk.inj h).2
        let g : Sym :=
          (Equiv.ofBijective f0 (Finite.injective_iff_bijective.mp hf0_inj),
           Equiv.ofBijective f1 (Finite.injective_iff_bijective.mp hf1_inj),
           Equiv.ofBijective f2 (Finite.injective_iff_bijective.mp hf2_inj),
           Equiv.ofBijective f3 (Finite.injective_iff_bijective.mp hf3_inj),
           fun j => Equiv.ofBijective (g2 j) (Finite.injective_iff_bijective.mp (hg2_inj j)),
           fun j => Equiv.ofBijective (g3 j) (Finite.injective_iff_bijective.mp (hg3_inj j)))
        refine ⟨g, ?_⟩
        have hactSlot : actSlot g = ψP := by
          ext u
          cases u with
          | inl i => exact (hf0_eq i).symm
          | inr u => cases u with
            | inl j => exact (hψP_1 j).symm
            | inr u => cases u with
              | inl p => rcases p with ⟨j, b⟩; exact (hg2 j b).symm
              | inr p => rcases p with ⟨j, b⟩; exact (hg3 j b).symm
        have hactRank : actRank g = ψR := by
          ext r
          cases r with
          | inl j => exact (hf1 j).symm
          | inr r => cases r with
            | inl j => exact (hf2 j).symm
            | inr j => exact (hf3 j).symm
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext q
          simp only [act, hactSlot, ψP, Equiv.Perm.mul_apply, Equiv.trans_apply,
            Equiv.apply_symm_apply]
        · ext r
          simp only [act, hactRank, ψR, Equiv.Perm.mul_apply, Equiv.trans_apply,
            Equiv.apply_symm_apply]
        · funext i
          exact (hf0_ev i).symm
      choose inv hinv using hsurj_fiber
      refine Fintype.card_le_of_injective inv ?_
      intro x₁ x₂ heq
      apply Subtype.ext
      rw [← hinv x₁, ← hinv x₂, heq]
    · have hzero : Fintype.card { x : Dom // Φ x = y } = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun x => hne ⟨x⟩⟩
      omega
  calc (n - 1).factorial * m.factorial * m ^ c0
      = Fintype.card Dom := hcardDom.symm
    _ = ∑ y : QRanking n m, Fintype.card { x : Dom // Φ x = y } :=
        card_eq_sum_fiber Φ
    _ ≤ ∑ _y : QRanking n m, Fintype.card Sym :=
        Finset.sum_le_sum fun y _ => hfiber_le y
    _ = qRankingCount n m *
          (c0.factorial * c1.factorial * c2.factorial * c3.factorial * 2 ^ c2 * 6 ^ c3) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardSym]; rfl

/-- Exact verified rational inequality establishing that the `(14, 23, 5, 1) / 50` block-size
profile achieves exponential base strictly exceeding `0.761 > 0.76`. -/
private theorem profile50_base_gt :
    (Real.exp 1) ^ 36 * ((761 : ℝ) / 1000) ^ 50 <
      (29 : ℝ) ^ 43 / ((14 : ℝ) ^ 14 * (23 : ℝ) ^ 23 * (5 : ℝ) ^ 5 * 32 * 6) := by
  have he_lt : Real.exp 1 < (2718282 : ℝ) / 1000000 :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_pow : (Real.exp 1) ^ 36 < ((2718282 : ℝ) / 1000000) ^ 36 :=
    pow_lt_pow_left₀ he_lt (le_of_lt (Real.exp_pos 1)) (by decide)
  have hnum : ((2718282 : ℝ) / 1000000) ^ 36 * ((761 : ℝ) / 1000) ^ 50 <
      (29 : ℝ) ^ 43 / ((14 : ℝ) ^ 14 * (23 : ℝ) ^ 23 * (5 : ℝ) ^ 5 * 32 * 6) := by
    norm_num
  calc (Real.exp 1) ^ 36 * ((761 : ℝ) / 1000) ^ 50
      < ((2718282 : ℝ) / 1000000) ^ 36 * ((761 : ℝ) / 1000) ^ 50 :=
        mul_lt_mul_of_pos_right he_pow (by positivity)
    _ < (29 : ℝ) ^ 43 / ((14 : ℝ) ^ 14 * (23 : ℝ) ^ 23 * (5 : ℝ) ^ 5 * 32 * 6) := hnum

/-- **Asymptotic `Ω((0.76 n)^n)` Lower Bound on `yanLowerBound n` (`eventually_yanLowerBound_ge`):**
For all sufficiently large `n`, `((0.76 : ℝ) * n) ^ n ≤ (yanLowerBound n : ℝ)`. -/
theorem eventually_yanLowerBound_ge :
    ∀ᶠ n : ℕ in Filter.atTop, ((0.76 : ℝ) * (n : ℝ)) ^ n ≤ (yanLowerBound n : ℝ) := by
  -- Use `q = (n - 1) / 50`, `c1 = 23 * q`, `c2 = 5 * q`, `c3 = q`, `c0 = (n - 1) - 36 * q`,
  -- `m = 29 * q`. The ratio `((761/1000) / (760/1000))^q` grows exponentially and absorbs all
  -- polynomial prefactors (`O(n^5)`) and remainder terms `r < 50`.
  have hbase_pos : (0 : ℝ) < (29 : ℝ) ^ 43 /
      ((14 : ℝ) ^ 14 * (23 : ℝ) ^ 23 * (5 : ℝ) ^ 5 * 32 * 6) := by positivity
  have hratio_gt : (1 : ℝ) < ((761 : ℝ) / 760) := by norm_num
  -- Since `(761 / 760)^q / ((n)^6)` tends to `+∞`, pick an explicit threshold `N₀`.
  have htend : Filter.Tendsto
      (fun n : ℕ => ((761 : ℝ) / 760) ^ (50 * ((n - 1) / 50)) /
        ((Real.exp 1) ^ 5 * (n : ℝ) ^ 6 * ((20 : ℝ) ^ 51)))
      Filter.atTop Filter.atTop := by
    -- Lower bound `50 * ((n - 1) / 50) ≥ n - 50` and apply `tendsto_pow_const_div_const_pow_of_one_lt`.
    have hpow : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ 6) / ((761 : ℝ) / 760) ^ n)
        Filter.atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 6 hratio_gt
    have hinv : Filter.Tendsto (fun n : ℕ => ((761 : ℝ) / 760) ^ n / (n : ℝ) ^ 6)
        Filter.atTop Filter.atTop := by
      have hpos_ev : ∀ᶠ n : ℕ in Filter.atTop, 0 < ((n : ℝ) ^ 6) / ((761 : ℝ) / 760) ^ n := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        positivity
      have h := Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow hpos_ev)
      refine h.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n _
      simp [inv_div]
    set C : ℝ := ((761 : ℝ) / 760) ^ 50 * ((Real.exp 1) ^ 5 * (20 : ℝ) ^ 51)
    have hC_pos : 0 < C := by positivity
    have hscaled : Filter.Tendsto (fun n : ℕ => (((761 : ℝ) / 760) ^ n / (n : ℝ) ^ 6) / C)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const hC_pos hinv
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hscaled
    filter_upwards [Filter.eventually_ge_atTop 51] with n hn
    have hge : n ≤ 50 * ((n - 1) / 50) + 50 := by omega
    have hpow_le : ((761 : ℝ) / 760) ^ n ≤
        ((761 : ℝ) / 760) ^ (50 * ((n - 1) / 50)) * ((761 : ℝ) / 760) ^ 50 := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hge
    have hd_pos : 0 < (Real.exp 1) ^ 5 * (n : ℝ) ^ 6 * (20 : ℝ) ^ 51 := by positivity
    rw [div_div, div_le_div_iff₀ (by positivity) hd_pos]
    calc ((761 : ℝ) / 760) ^ n * ((Real.exp 1) ^ 5 * (n : ℝ) ^ 6 * (20 : ℝ) ^ 51)
        ≤ (((761 : ℝ) / 760) ^ (50 * ((n - 1) / 50)) * ((761 : ℝ) / 760) ^ 50) *
            ((Real.exp 1) ^ 5 * (n : ℝ) ^ 6 * (20 : ℝ) ^ 51) :=
          mul_le_mul_of_nonneg_right hpow_le (le_of_lt hd_pos)
      _ = ((761 : ℝ) / 760) ^ (50 * ((n - 1) / 50)) * ((n : ℝ) ^ 6 * C) := by
          simp only [C]; ring
  have hev_big := (Filter.tendsto_atTop.mp htend) 1
  -- Also require `n` large enough that `((14 * q + 49) / (14 * q)) ^ (14 * q) ≤ e^49` (automatic!).
  -- In fact `(1 + r / (14 * q))^(14 * q) ≤ exp r ≤ exp 49`, wait: let's absorb `r < 50` cleanly!
  -- Actually let's check `n ≥ 10000` so `r / (14 * q)` is tiny AND `(n / (n - 1))^n ≤ 3`!
  filter_upwards [hev_big, Filter.eventually_ge_atTop 200] with n hbig hn200
  set q : ℕ := (n - 1) / 50
  set r : ℕ := (n - 1) % 50
  have hq_pos : 1 ≤ q := by omega
  have hr_lt : r < 50 := Nat.mod_lt _ (by decide)
  have hn_eq : 50 * q + r = n - 1 := by
    have := Nat.div_add_mod (n - 1) 50; omega
  set c1 : ℕ := 23 * q
  set c2 : ℕ := 5 * q
  set c3 : ℕ := q
  set c0 : ℕ := 14 * q + r
  set m : ℕ := 29 * q
  have hsum : c0 + c1 + 2 * c2 + 3 * c3 = n - 1 := by omega
  have hm_eq : c1 + c2 + c3 = m := by omega
  have hm_mem : m ∈ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]; omega
  have hlb_ge : qRankingCount n m ≤ yanLowerBound n :=
    Finset.le_sup (f := fun k => qRankingCount n k) hm_mem
  have hcomb : ((n - 1).factorial : ℝ) * (m.factorial : ℝ) * (m : ℝ) ^ c0 ≤
      (qRankingCount n m : ℝ) *
        ((c0.factorial : ℝ) * (c1.factorial : ℝ) * (c2.factorial : ℝ) *
          (c3.factorial : ℝ) * (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3) := by
    exact_mod_cast qRankingCount_profile_mul_le hsum hm_eq
  have hden_pos : 0 < (c0.factorial : ℝ) * (c1.factorial : ℝ) * (c2.factorial : ℝ) *
      (c3.factorial : ℝ) * (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3 := by positivity
  -- Lower bound numerator via `factorial_ge_div_exp_pow`, upper bound denominator via
  -- `factorial_le_exp_mul_div_exp_pow`.
  have hnum_lb : (((n - 1 : ℕ) : ℝ) / Real.exp 1) ^ (n - 1) *
      ((m : ℝ) / Real.exp 1) ^ m * (m : ℝ) ^ c0 ≤
      ((n - 1).factorial : ℝ) * (m.factorial : ℝ) * (m : ℝ) ^ c0 := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul (factorial_ge_div_exp_pow (n - 1)) (factorial_ge_div_exp_pow m)
      (by positivity) (by positivity)
  have hden_ub : (c0.factorial : ℝ) * (c1.factorial : ℝ) * (c2.factorial : ℝ) *
      (c3.factorial : ℝ) * (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3 ≤
      (Real.exp 1) ^ 4 * (c0 : ℝ) * (c1 : ℝ) * (c2 : ℝ) * (c3 : ℝ) *
        ((c0 : ℝ) / Real.exp 1) ^ c0 * ((c1 : ℝ) / Real.exp 1) ^ c1 *
        ((c2 : ℝ) / Real.exp 1) ^ c2 * ((c3 : ℝ) / Real.exp 1) ^ c3 *
        (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3 := by
    have h0 := factorial_le_exp_mul_div_exp_pow c0 (by omega)
    have h1 := factorial_le_exp_mul_div_exp_pow c1 (by omega)
    have h2 := factorial_le_exp_mul_div_exp_pow c2 (by omega)
    have h3 := factorial_le_exp_mul_div_exp_pow c3 (by omega)
    have h01 := mul_le_mul h0 h1 (by positivity) (by positivity)
    have h012 := mul_le_mul h01 h2 (by positivity) (by positivity)
    have h0123 := mul_le_mul h012 h3 (by positivity) (by positivity)
    have h0123' := mul_le_mul_of_nonneg_right h0123 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3)
    linarith [show (Real.exp 1 * (c0 : ℝ) * ((c0 : ℝ) / Real.exp 1) ^ c0 *
        (Real.exp 1 * (c1 : ℝ) * ((c1 : ℝ) / Real.exp 1) ^ c1) *
        (Real.exp 1 * (c2 : ℝ) * ((c2 : ℝ) / Real.exp 1) ^ c2) *
        (Real.exp 1 * (c3 : ℝ) * ((c3 : ℝ) / Real.exp 1) ^ c3)) *
        ((2 : ℝ) ^ c2 * (6 : ℝ) ^ c3) =
      (Real.exp 1) ^ 4 * (c0 : ℝ) * (c1 : ℝ) * (c2 : ℝ) * (c3 : ℝ) *
        ((c0 : ℝ) / Real.exp 1) ^ c0 * ((c1 : ℝ) / Real.exp 1) ^ c1 *
        ((c2 : ℝ) / Real.exp 1) ^ c2 * ((c3 : ℝ) / Real.exp 1) ^ c3 *
        (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3 by ring]
  -- Bound the main factor ratio cleanly!
  -- Observe:
  --   `((n-1)/e)^(n-1) * (m/e)^m * m^c0`
  --   `/ ((c0/e)^c0 * (c1/e)^c1 * (c2/e)^c2 * (c3/e)^c3 * 2^c2 * 6^c3)`
  -- Since `m = c1 + c2 + c3` and `(n - 1) - c0 = 36 * q`, powers of `e` cancel to `e^{-(36 * q)}`!
  -- And `(n - 1)^(n - 1) ≥ (50 * q)^(50 * q) * (50 * q)^r` (since `n - 1 = 50 * q + r`),
  -- while `c0^c0 = (14 * q + r)^(14 * q + r) = (14 * q)^(14 * q) * (1 + r/(14*q))^(14*q) * (14*q + r)^r`
  -- `≤ (14 * q)^(14 * q) * exp r * (50 * q)^r` (since `14*q + r ≤ 50*q` for `q ≥ 2`, `r < 50`!).
  -- WAIT: `(1 + r/(14*q))^(14*q) ≤ exp r ≤ 3^r` and `m^r = (29 * q)^r ≥ (14 * q)^r`!
  -- Even simpler: `(c0 : ℝ) ≤ 14 * q + r` and `((14*q + r)/(14*q))^(14*q) ≤ exp r`,
  -- so `c0^c0 ≤ (14*q)^(14*q) * exp r * (50*q)^r`, and `(n-1)^(n-1) ≥ (50*q)^(50*q + r) = (50*q)^(50*q) * (50*q)^r`!
  -- Notice `(50*q)^r` CANCELS COMPLETELY!!
  have h50q_le : (50 * (q : ℝ)) ≤ ((n - 1 : ℕ) : ℝ) := by
    have : 50 * q ≤ n - 1 := by omega
    exact_mod_cast this
  have hc0_le_50q : (c0 : ℝ) ≤ 50 * (q : ℝ) := by
    have : c0 ≤ 50 * q := by omega
    exact_mod_cast this
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  have h14q_pos : (0 : ℝ) < 14 * (q : ℝ) := by positivity
  have hc0_pow : (c0 : ℝ) ^ c0 ≤ (14 * (q : ℝ)) ^ (14 * q) * Real.exp (r : ℝ) * (50 * (q : ℝ)) ^ r := by
    have hc0_split : (c0 : ℝ) ^ c0 = (c0 : ℝ) ^ (14 * q) * (c0 : ℝ) ^ r := by
      rw [← pow_add]
    rw [hc0_split]
    have h1 : (c0 : ℝ) ^ (14 * q) ≤ (14 * (q : ℝ)) ^ (14 * q) * Real.exp (r : ℝ) := by
      have hdiv : (c0 : ℝ) / (14 * (q : ℝ)) = 1 + (r : ℝ) / (14 * (q : ℝ)) := by
        have hc0r : (c0 : ℝ) = 14 * (q : ℝ) + (r : ℝ) := by
          simp only [c0]; push_cast; ring
        rw [hc0r]; field_simp [hq_ne]
      have hexp1 : 1 + (r : ℝ) / (14 * (q : ℝ)) ≤ Real.exp ((r : ℝ) / (14 * (q : ℝ))) := by
        linarith [Real.add_one_le_exp ((r : ℝ) / (14 * (q : ℝ)))]
      have hpow1 : ((c0 : ℝ) / (14 * (q : ℝ))) ^ (14 * q) ≤
          (Real.exp ((r : ℝ) / (14 * (q : ℝ)))) ^ (14 * q) := by
        rw [hdiv]
        exact pow_le_pow_left₀ (by positivity) hexp1 (14 * q)
      have hexp2 : (Real.exp ((r : ℝ) / (14 * (q : ℝ)))) ^ (14 * q) = Real.exp (r : ℝ) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        field_simp [hq_ne]
      rw [hexp2, div_pow, div_le_iff₀ (pow_pos h14q_pos (14 * q))] at hpow1
      linarith
    have h2 : (c0 : ℝ) ^ r ≤ (50 * (q : ℝ)) ^ r :=
      pow_le_pow_left₀ (by positivity) hc0_le_50q r
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have h076n_le_2m : (0.76 : ℝ) * (n : ℝ) ≤ 2 * (m : ℝ) := by
    have hq3 : 3 ≤ q := by omega
    have hn_le : (n : ℝ) ≤ 50 * (q : ℝ) + 50 := by
      have : n ≤ 50 * q + 50 := by omega
      exact_mod_cast this
    have hm_cast : (m : ℝ) = 29 * (q : ℝ) := by simp only [m]; push_cast; ring
    have hq_cast : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith
  have h076n_pow : ((0.76 : ℝ) * (n : ℝ)) ^ n ≤
      ((760 : ℝ) / 1000) ^ (50 * q) * (50 * (q : ℝ)) ^ (50 * q) *
        Real.exp ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r + 1) * (m : ℝ) * (m : ℝ) ^ r := by
    have hn_split : ((0.76 : ℝ) * (n : ℝ)) ^ n =
        ((0.76 : ℝ) * (n : ℝ)) ^ (50 * q) * ((0.76 : ℝ) * (n : ℝ)) ^ (r + 1) := by
      rw [← pow_add, show 50 * q + (r + 1) = n by omega]
    rw [hn_split]
    have hpart1 : ((0.76 : ℝ) * (n : ℝ)) ^ (50 * q) ≤
        ((760 : ℝ) / 1000) ^ (50 * q) * (50 * (q : ℝ)) ^ (50 * q) *
          Real.exp ((r + 1 : ℕ) : ℝ) := by
      rw [mul_pow]
      have h076 : (0.76 : ℝ) = (760 : ℝ) / 1000 := by norm_num
      rw [h076, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h50q_pos : (0 : ℝ) < 50 * (q : ℝ) := by positivity
      have hdiv : (n : ℝ) / (50 * (q : ℝ)) = 1 + ((r + 1 : ℕ) : ℝ) / (50 * (q : ℝ)) := by
        have hnc : (n : ℝ) = 50 * (q : ℝ) + ((r + 1 : ℕ) : ℝ) := by
          have : n = 50 * q + (r + 1) := by omega
          exact_mod_cast this
        rw [hnc]; field_simp [hq_ne]
      have hexp1 : 1 + ((r + 1 : ℕ) : ℝ) / (50 * (q : ℝ)) ≤
          Real.exp (((r + 1 : ℕ) : ℝ) / (50 * (q : ℝ))) := by
        linarith [Real.add_one_le_exp (((r + 1 : ℕ) : ℝ) / (50 * (q : ℝ)))]
      have hpow1 : ((n : ℝ) / (50 * (q : ℝ))) ^ (50 * q) ≤
          (Real.exp (((r + 1 : ℕ) : ℝ) / (50 * (q : ℝ)))) ^ (50 * q) := by
        rw [hdiv]
        exact pow_le_pow_left₀ (by positivity) hexp1 (50 * q)
      have hexp2 : (Real.exp (((r + 1 : ℕ) : ℝ) / (50 * (q : ℝ)))) ^ (50 * q) =
          Real.exp ((r + 1 : ℕ) : ℝ) := by
        rw [← Real.exp_nat_mul]
        congr 1; push_cast; field_simp [hq_ne]
      rw [hexp2, div_pow, div_le_iff₀ (pow_pos h50q_pos (50 * q))] at hpow1
      linarith
    have hpart2 : ((0.76 : ℝ) * (n : ℝ)) ^ (r + 1) ≤ (2 : ℝ) ^ (r + 1) * (m : ℝ) * (m : ℝ) ^ r := by
      calc ((0.76 : ℝ) * (n : ℝ)) ^ (r + 1)
          ≤ (2 * (m : ℝ)) ^ (r + 1) := pow_le_pow_left₀ (by positivity) h076n_le_2m (r + 1)
        _ = (2 : ℝ) ^ (r + 1) * (m : ℝ) * (m : ℝ) ^ r := by rw [mul_pow, pow_succ]; ring
    calc ((0.76 : ℝ) * (n : ℝ)) ^ (50 * q) * ((0.76 : ℝ) * (n : ℝ)) ^ (r + 1)
        ≤ (((760 : ℝ) / 1000) ^ (50 * q) * (50 * (q : ℝ)) ^ (50 * q) *
            Real.exp ((r + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ (r + 1) * (m : ℝ) * (m : ℝ) ^ r) :=
          mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
      _ = ((760 : ℝ) / 1000) ^ (50 * q) * (50 * (q : ℝ)) ^ (50 * q) *
            Real.exp ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r + 1) * (m : ℝ) * (m : ℝ) ^ r := by ring
  -- Now compare the profile lower bound against `((0.76 : ℝ) * n) ^ n`!
  -- From `hcomb`, `hnum_lb`, `hden_ub`, we want to show `((0.76 * n)^n) * den_ub ≤ num_lb`.
  suffices hgoal : ((0.76 : ℝ) * (n : ℝ)) ^ n *
      ((Real.exp 1) ^ 4 * (c0 : ℝ) * (c1 : ℝ) * (c2 : ℝ) * (c3 : ℝ) *
        ((c0 : ℝ) / Real.exp 1) ^ c0 * ((c1 : ℝ) / Real.exp 1) ^ c1 *
        ((c2 : ℝ) / Real.exp 1) ^ c2 * ((c3 : ℝ) / Real.exp 1) ^ c3 *
        (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3) ≤
      (((n - 1 : ℕ) : ℝ) / Real.exp 1) ^ (n - 1) * ((m : ℝ) / Real.exp 1) ^ m * (m : ℝ) ^ c0 by
    have hq_ge : ((0.76 : ℝ) * (n : ℝ)) ^ n ≤ (qRankingCount n m : ℝ) := by
      have h1 : ((0.76 : ℝ) * (n : ℝ)) ^ n *
          ((c0.factorial : ℝ) * (c1.factorial : ℝ) * (c2.factorial : ℝ) *
            (c3.factorial : ℝ) * (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3) ≤
          (qRankingCount n m : ℝ) *
          ((c0.factorial : ℝ) * (c1.factorial : ℝ) * (c2.factorial : ℝ) *
            (c3.factorial : ℝ) * (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3) :=
        calc ((0.76 : ℝ) * (n : ℝ)) ^ n * _
            ≤ ((0.76 : ℝ) * (n : ℝ)) ^ n * _ :=
              mul_le_mul_of_nonneg_left hden_ub (by positivity)
          _ ≤ _ := hgoal
          _ ≤ _ := hnum_lb
          _ ≤ _ := hcomb
      exact le_of_mul_le_mul_right h1 hden_pos
    exact hq_ge.trans (by exact_mod_cast hlb_ge)
  -- Algebraically simplify the `q`-powers on both sides!
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  -- Rewrite `div_pow` and clear `(Real.exp 1)^(n - 1 + m)` using
  -- `c0 + c1 + c2 + c3 = c0 + m` and `n - 1 - c0 = 36 * q`.
  have hexp_lhs : ((c0 : ℝ) / Real.exp 1) ^ c0 * ((c1 : ℝ) / Real.exp 1) ^ c1 *
      ((c2 : ℝ) / Real.exp 1) ^ c2 * ((c3 : ℝ) / Real.exp 1) ^ c3 =
      ((c0 : ℝ) ^ c0 * (c1 : ℝ) ^ c1 * (c2 : ℝ) ^ c2 * (c3 : ℝ) ^ c3) /
        (Real.exp 1) ^ (c0 + m) := by
    simp only [div_pow]
    have hpow_e : (Real.exp 1) ^ c0 * (Real.exp 1) ^ c1 * (Real.exp 1) ^ c2 * (Real.exp 1) ^ c3 =
        (Real.exp 1) ^ (c0 + m) := by
      rw [← pow_add, ← pow_add, ← pow_add, show c0 + c1 + c2 + c3 = c0 + m by omega]
    rw [← hpow_e]; ring
  have hexp_rhs : (((n - 1 : ℕ) : ℝ) / Real.exp 1) ^ (n - 1) * ((m : ℝ) / Real.exp 1) ^ m =
      (((n - 1 : ℕ) : ℝ) ^ (n - 1) * (m : ℝ) ^ m) /
        ((Real.exp 1) ^ (c0 + m) * (Real.exp 1) ^ (36 * q)) := by
    simp only [div_pow]
    have hpow_e : (Real.exp 1) ^ (n - 1) * (Real.exp 1) ^ m =
        (Real.exp 1) ^ (c0 + m) * (Real.exp 1) ^ (36 * q) := by
      rw [← pow_add, ← pow_add, show n - 1 + m = c0 + m + 36 * q by omega]
    rw [← hpow_e]; ring
  rw [show (Real.exp 1) ^ 4 * (c0 : ℝ) * (c1 : ℝ) * (c2 : ℝ) * (c3 : ℝ) *
      ((c0 : ℝ) / Real.exp 1) ^ c0 * ((c1 : ℝ) / Real.exp 1) ^ c1 *
      ((c2 : ℝ) / Real.exp 1) ^ c2 * ((c3 : ℝ) / Real.exp 1) ^ c3 *
      (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3 =
    (Real.exp 1) ^ 4 * (c0 : ℝ) * (c1 : ℝ) * (c2 : ℝ) * (c3 : ℝ) *
      (((c0 : ℝ) / Real.exp 1) ^ c0 * ((c1 : ℝ) / Real.exp 1) ^ c1 *
       ((c2 : ℝ) / Real.exp 1) ^ c2 * ((c3 : ℝ) / Real.exp 1) ^ c3) *
      (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3 by ring]
  rw [hexp_lhs, hexp_rhs]
  -- Clear positive denominators `(Real.exp 1)^(c0 + m)` and `(Real.exp 1)^(36 * q)`.
  have hclear : ∀ (A B : ℝ), A * (Real.exp 1) ^ (36 * q) ≤ B →
      A / (Real.exp 1) ^ (c0 + m) ≤ B / ((Real.exp 1) ^ (c0 + m) * (Real.exp 1) ^ (36 * q)) := by
    intro A B hAB
    rw [div_le_div_iff₀ (pow_pos he_pos (c0 + m)) (mul_pos (pow_pos he_pos (c0 + m)) (pow_pos he_pos (36 * q)))]
    nlinarith [pow_pos he_pos (c0 + m)]
  rw [show ((0.76 : ℝ) * (n : ℝ)) ^ n *
      ((Real.exp 1) ^ 4 * (c0 : ℝ) * (c1 : ℝ) * (c2 : ℝ) * (c3 : ℝ) *
        (((c0 : ℝ) ^ c0 * (c1 : ℝ) ^ c1 * (c2 : ℝ) ^ c2 * (c3 : ℝ) ^ c3) /
          (Real.exp 1) ^ (c0 + m)) * (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3) =
    (((0.76 : ℝ) * (n : ℝ)) ^ n * (Real.exp 1) ^ 4 * (c0 : ℝ) * (c1 : ℝ) * (c2 : ℝ) * (c3 : ℝ) *
      (c0 : ℝ) ^ c0 * (c1 : ℝ) ^ c1 * (c2 : ℝ) ^ c2 * (c3 : ℝ) ^ c3 *
      (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3) / (Real.exp 1) ^ (c0 + m) by ring]
  rw [show ((((n - 1 : ℕ) : ℝ) ^ (n - 1) * (m : ℝ) ^ m) /
        ((Real.exp 1) ^ (c0 + m) * (Real.exp 1) ^ (36 * q))) * (m : ℝ) ^ c0 =
    (((n - 1 : ℕ) : ℝ) ^ (n - 1) * (m : ℝ) ^ m * (m : ℝ) ^ c0) /
      ((Real.exp 1) ^ (c0 + m) * (Real.exp 1) ^ (36 * q)) by ring]
  apply hclear
  -- Now prove the denominator-free inequality!
  -- Bound `(n - 1)^(n - 1) ≥ (50 * q)^(50 * q) * (50 * q)^r`.
  have hn1_pow : (50 * (q : ℝ)) ^ (50 * q) * (50 * (q : ℝ)) ^ r ≤ ((n - 1 : ℕ) : ℝ) ^ (n - 1) := by
    rw [← pow_add, hn_eq]
    exact pow_le_pow_left₀ (by positivity) h50q_le (n - 1)
  -- Bound `c0 * c1 * c2 * c3 * m ≤ n^5` and `exp (r + 1) * exp r * 2^(r + 1) ≤ (e * 20^51)`!
  have hpoly : (c0 : ℝ) * (c1 : ℝ) * (c2 : ℝ) * (c3 : ℝ) * (m : ℝ) ≤ (n : ℝ) ^ 5 := by
    have hle0 : (c0 : ℝ) ≤ n := by exact_mod_cast (show c0 ≤ n by omega)
    have hle1 : (c1 : ℝ) ≤ n := by exact_mod_cast (show c1 ≤ n by omega)
    have hle2 : (c2 : ℝ) ≤ n := by exact_mod_cast (show c2 ≤ n by omega)
    have hle3 : (c3 : ℝ) ≤ n := by exact_mod_cast (show c3 ≤ n by omega)
    have hlem : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    have hp1 := mul_le_mul hle0 hle1 (by positivity) (by positivity)
    have hp2 := mul_le_mul hp1 hle2 (by positivity) (by positivity)
    have hp3 := mul_le_mul hp2 hle3 (by positivity) (by positivity)
    have hp4 := mul_le_mul hp3 hlem (by positivity) (by positivity)
    linarith [show (n : ℝ) * (n : ℝ) * (n : ℝ) * (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 5 by ring]
  have hrem_exp : Real.exp ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r + 1) * Real.exp (r : ℝ) ≤
      Real.exp 1 * (20 : ℝ) ^ 51 := by
    have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have he2r : Real.exp ((r + 1 : ℕ) : ℝ) * Real.exp (r : ℝ) = Real.exp 1 * (Real.exp 1) ^ (2 * r) := by
      rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    have h1 : (Real.exp 1) ^ (2 * r) ≤ (3 : ℝ) ^ (2 * r) := pow_le_pow_left₀ (le_of_lt he_pos) he3 _
    have h2 : (3 : ℝ) ^ (2 * r) * (2 : ℝ) ^ (r + 1) ≤ (20 : ℝ) ^ 51 := by
      have h18 : (3 : ℝ) ^ (2 * r) * (2 : ℝ) ^ (r + 1) = 2 * (18 : ℝ) ^ r := by
        have h9 : ((3 : ℝ) ^ 2) ^ r * (2 : ℝ) ^ r = (18 : ℝ) ^ r := by
          rw [← mul_pow]; norm_num
        calc (3 : ℝ) ^ (2 * r) * (2 : ℝ) ^ (r + 1)
            = ((3 : ℝ) ^ 2) ^ r * ((2 : ℝ) ^ r * 2) := by rw [pow_mul (3 : ℝ) 2 r, pow_succ (2 : ℝ) r]
          _ = 2 * (((3 : ℝ) ^ 2) ^ r * (2 : ℝ) ^ r) := by ring
          _ = 2 * (18 : ℝ) ^ r := by rw [h9]
      calc (3 : ℝ) ^ (2 * r) * (2 : ℝ) ^ (r + 1)
          = 2 * (18 : ℝ) ^ r := h18
        _ ≤ 2 * (18 : ℝ) ^ 50 := mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num) (le_of_lt hr_lt)) (by norm_num)
        _ ≤ (20 : ℝ) ^ 51 := by norm_num
    calc Real.exp ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r + 1) * Real.exp (r : ℝ)
        = (Real.exp ((r + 1 : ℕ) : ℝ) * Real.exp (r : ℝ)) * (2 : ℝ) ^ (r + 1) := by ring
      _ = Real.exp 1 * ((Real.exp 1) ^ (2 * r) * (2 : ℝ) ^ (r + 1)) := by rw [he2r]; ring
      _ ≤ Real.exp 1 * ((3 : ℝ) ^ (2 * r) * (2 : ℝ) ^ (r + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (le_of_lt he_pos)
      _ ≤ Real.exp 1 * (20 : ℝ) ^ 51 := mul_le_mul_of_nonneg_left h2 (le_of_lt he_pos)
  have hbig' : (Real.exp 1) ^ 5 * (n : ℝ) ^ 5 * (20 : ℝ) ^ 51 ≤
      ((761 : ℝ) / 760) ^ (50 * q) := by
    have h1 : (Real.exp 1) ^ 5 * (n : ℝ) ^ 6 * (20 : ℝ) ^ 51 ≤
        ((761 : ℝ) / 760) ^ (50 * q) := by
      have hd : 0 < (Real.exp 1) ^ 5 * (n : ℝ) ^ 6 * (20 : ℝ) ^ 51 := by positivity
      rwa [one_le_div hd] at hbig
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have h56 : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 6 := by
      calc (n : ℝ) ^ 5 = (n : ℝ) ^ 5 * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) ^ 5 * (n : ℝ) := mul_le_mul_of_nonneg_left hn1 (by positivity)
        _ = (n : ℝ) ^ 6 := by ring
    have hstep := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h56 (by positivity : (0 : ℝ) ≤ (Real.exp 1) ^ 5))
      (by positivity : (0 : ℝ) ≤ (20 : ℝ) ^ 51)
    exact hstep.trans h1
  -- From `profile50_base_gt` raised to `q`:
  have hprof_q : ((Real.exp 1) ^ (36 * q) * ((761 : ℝ) / 1000) ^ (50 * q)) *
      ((14 : ℝ) ^ (14 * q) * (23 : ℝ) ^ (23 * q) * (5 : ℝ) ^ (5 * q) *
        (2 : ℝ) ^ (5 * q) * (6 : ℝ) ^ q) ≤ (29 : ℝ) ^ (43 * q) := by
    have h1 := le_of_lt profile50_base_gt
    have hd : 0 < (14 : ℝ) ^ 14 * (23 : ℝ) ^ 23 * (5 : ℝ) ^ 5 * 32 * 6 := by positivity
    rw [le_div_iff₀ hd] at h1
    have hq := pow_le_pow_left₀ (by positivity) h1 q
    have hL : (((Real.exp 1) ^ 36 * ((761 : ℝ) / 1000) ^ 50) *
        ((14 : ℝ) ^ 14 * (23 : ℝ) ^ 23 * (5 : ℝ) ^ 5 * 32 * 6)) ^ q =
      ((Real.exp 1) ^ (36 * q) * ((761 : ℝ) / 1000) ^ (50 * q)) *
      ((14 : ℝ) ^ (14 * q) * (23 : ℝ) ^ (23 * q) * (5 : ℝ) ^ (5 * q) *
        (2 : ℝ) ^ (5 * q) * (6 : ℝ) ^ q) := by
      have h32 : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
      rw [h32]
      simp only [mul_pow, ← pow_mul]
    have hR : ((29 : ℝ) ^ 43) ^ q = (29 : ℝ) ^ (43 * q) := by rw [← pow_mul]
    rwa [hL, hR] at hq
  -- Combine `h076n_pow`, `hc0_pow`, `hpoly`, `hrem_exp`, `hbig'`, `hprof_q`, and `hn1_pow`!
  have hq_cancel : (14 * (q : ℝ)) ^ (14 * q) * (c1 : ℝ) ^ c1 * (c2 : ℝ) ^ c2 * (c3 : ℝ) ^ c3 *
      (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3 =
      ((14 : ℝ) ^ (14 * q) * (23 : ℝ) ^ (23 * q) * (5 : ℝ) ^ (5 * q) *
        (2 : ℝ) ^ (5 * q) * (6 : ℝ) ^ q) * (q : ℝ) ^ (43 * q) := by
    have hc1r : (c1 : ℝ) = 23 * (q : ℝ) := by simp only [c1]; push_cast; ring
    have hc2r : (c2 : ℝ) = 5 * (q : ℝ) := by simp only [c2]; push_cast; ring
    have hc3r : (c3 : ℝ) = (q : ℝ) := by simp only [c3]
    rw [hc1r, hc2r, hc3r]
    simp only [mul_pow]
    have hqpow : (q : ℝ) ^ (14 * q) * (q : ℝ) ^ (23 * q) * (q : ℝ) ^ (5 * q) * (q : ℝ) ^ q =
        (q : ℝ) ^ (43 * q) := by
      rw [← pow_add, ← pow_add, ← pow_add, show 14 * q + 23 * q + 5 * q + q = 43 * q by omega]
    calc (14 : ℝ) ^ (14 * q) * (q : ℝ) ^ (14 * q) * ((23 : ℝ) ^ c1 * (q : ℝ) ^ c1) *
          ((5 : ℝ) ^ c2 * (q : ℝ) ^ c2) * (q : ℝ) ^ c3 * (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3
        = ((14 : ℝ) ^ (14 * q) * (23 : ℝ) ^ (23 * q) * (5 : ℝ) ^ (5 * q) *
            (2 : ℝ) ^ (5 * q) * (6 : ℝ) ^ q) *
          ((q : ℝ) ^ (14 * q) * (q : ℝ) ^ (23 * q) * (q : ℝ) ^ (5 * q) * (q : ℝ) ^ q) := by
          simp only [c1, c2, c3]; ring
      _ = _ := by rw [hqpow]
  have hm_pow_eq : (m : ℝ) ^ m * (m : ℝ) ^ c0 = (29 : ℝ) ^ (43 * q) * (q : ℝ) ^ (43 * q) * (m : ℝ) ^ r := by
    have hmc : (m : ℝ) ^ m * (m : ℝ) ^ c0 = (m : ℝ) ^ (43 * q) * (m : ℝ) ^ r := by
      rw [← pow_add, ← pow_add, show m + c0 = 43 * q + r by omega]
    rw [hmc]
    have hmr : (m : ℝ) = 29 * (q : ℝ) := by simp only [m]; push_cast; ring
    rw [hmr, mul_pow]
  have h760_761 : ((760 : ℝ) / 1000) ^ (50 * q) * ((761 : ℝ) / 760) ^ (50 * q) =
      ((761 : ℝ) / 1000) ^ (50 * q) := by
    rw [← mul_pow]; congr 1; norm_num
  have hpref_bound : (Real.exp 1) ^ 4 * ((c0 : ℝ) * (c1 : ℝ) * (c2 : ℝ) * (c3 : ℝ) * (m : ℝ)) *
      (Real.exp ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r + 1) * Real.exp (r : ℝ)) ≤
      ((761 : ℝ) / 760) ^ (50 * q) := by
    calc (Real.exp 1) ^ 4 * ((c0 : ℝ) * (c1 : ℝ) * (c2 : ℝ) * (c3 : ℝ) * (m : ℝ)) *
          (Real.exp ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r + 1) * Real.exp (r : ℝ))
        ≤ (Real.exp 1) ^ 4 * (n : ℝ) ^ 5 * (Real.exp 1 * (20 : ℝ) ^ 51) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity)) hrem_exp
            (by positivity) (by positivity)
      _ = (Real.exp 1) ^ 5 * (n : ℝ) ^ 5 * (20 : ℝ) ^ 51 := by ring
      _ ≤ ((761 : ℝ) / 760) ^ (50 * q) := hbig'
  calc (((0.76 : ℝ) * (n : ℝ)) ^ n * (Real.exp 1) ^ 4 * (c0 : ℝ) * (c1 : ℝ) * (c2 : ℝ) *
        (c3 : ℝ) * (c0 : ℝ) ^ c0 * (c1 : ℝ) ^ c1 * (c2 : ℝ) ^ c2 * (c3 : ℝ) ^ c3 *
        (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3) * (Real.exp 1) ^ (36 * q)
      ≤ (((760 : ℝ) / 1000) ^ (50 * q) * (50 * (q : ℝ)) ^ (50 * q) *
          Real.exp ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r + 1) * (m : ℝ) * (m : ℝ) ^ r) *
        (Real.exp 1) ^ 4 * (c0 : ℝ) * (c1 : ℝ) * (c2 : ℝ) * (c3 : ℝ) *
        ((14 * (q : ℝ)) ^ (14 * q) * Real.exp (r : ℝ) * (50 * (q : ℝ)) ^ r) *
        (c1 : ℝ) ^ c1 * (c2 : ℝ) ^ c2 * (c3 : ℝ) ^ c3 * (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3 *
        (Real.exp 1) ^ (36 * q) := by
        have hstep1 := mul_le_mul_of_nonneg_right h076n_pow
          (show 0 ≤ (Real.exp 1) ^ 4 * (c0 : ℝ) * (c1 : ℝ) * (c2 : ℝ) * (c3 : ℝ) *
            (c0 : ℝ) ^ c0 * (c1 : ℝ) ^ c1 * (c2 : ℝ) ^ c2 * (c3 : ℝ) ^ c3 *
            (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3 * (Real.exp 1) ^ (36 * q) by positivity)
        have hstep2 := mul_le_mul_of_nonneg_left hc0_pow
          (show 0 ≤ (((760 : ℝ) / 1000) ^ (50 * q) * (50 * (q : ℝ)) ^ (50 * q) *
            Real.exp ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r + 1) * (m : ℝ) * (m : ℝ) ^ r) *
            (Real.exp 1) ^ 4 * (c0 : ℝ) * (c1 : ℝ) * (c2 : ℝ) * (c3 : ℝ) by positivity)
        have hstep3 := mul_le_mul_of_nonneg_right hstep2
          (show 0 ≤ (c1 : ℝ) ^ c1 * (c2 : ℝ) ^ c2 * (c3 : ℝ) ^ c3 *
            (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3 * (Real.exp 1) ^ (36 * q) by positivity)
        linarith
    _ = ((Real.exp 1) ^ 4 * ((c0 : ℝ) * (c1 : ℝ) * (c2 : ℝ) * (c3 : ℝ) * (m : ℝ)) *
          (Real.exp ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r + 1) * Real.exp (r : ℝ))) *
        (((760 : ℝ) / 1000) ^ (50 * q) * (Real.exp 1) ^ (36 * q) *
          ((14 * (q : ℝ)) ^ (14 * q) * (c1 : ℝ) ^ c1 * (c2 : ℝ) ^ c2 * (c3 : ℝ) ^ c3 *
            (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3) *
          ((50 * (q : ℝ)) ^ (50 * q) * (50 * (q : ℝ)) ^ r) * (m : ℝ) ^ r) := by ring
    _ ≤ ((761 : ℝ) / 760) ^ (50 * q) *
        (((760 : ℝ) / 1000) ^ (50 * q) * (Real.exp 1) ^ (36 * q) *
          ((14 * (q : ℝ)) ^ (14 * q) * (c1 : ℝ) ^ c1 * (c2 : ℝ) ^ c2 * (c3 : ℝ) ^ c3 *
            (2 : ℝ) ^ c2 * (6 : ℝ) ^ c3) *
          ((50 * (q : ℝ)) ^ (50 * q) * (50 * (q : ℝ)) ^ r) * (m : ℝ) ^ r) :=
        mul_le_mul_of_nonneg_right hpref_bound (by positivity)
    _ = (((Real.exp 1) ^ (36 * q) * (((760 : ℝ) / 1000) ^ (50 * q) * ((761 : ℝ) / 760) ^ (50 * q))) *
          ((14 : ℝ) ^ (14 * q) * (23 : ℝ) ^ (23 * q) * (5 : ℝ) ^ (5 * q) *
            (2 : ℝ) ^ (5 * q) * (6 : ℝ) ^ q)) *
        ((q : ℝ) ^ (43 * q) * ((50 * (q : ℝ)) ^ (50 * q) * (50 * (q : ℝ)) ^ r) * (m : ℝ) ^ r) := by
        rw [hq_cancel]; ring
    _ ≤ (29 : ℝ) ^ (43 * q) *
        ((q : ℝ) ^ (43 * q) * ((50 * (q : ℝ)) ^ (50 * q) * (50 * (q : ℝ)) ^ r) * (m : ℝ) ^ r) := by
        rw [h760_761]
        exact mul_le_mul_of_nonneg_right hprof_q (by positivity)
    _ = ((50 * (q : ℝ)) ^ (50 * q) * (50 * (q : ℝ)) ^ r) * ((m : ℝ) ^ m * (m : ℝ) ^ c0) := by
        rw [hm_pow_eq]; ring
    _ ≤ ((n - 1 : ℕ) : ℝ) ^ (n - 1) * ((m : ℝ) ^ m * (m : ℝ) ^ c0) :=
        mul_le_mul_of_nonneg_right hn1_pow (by positivity)
    _ = ((n - 1 : ℕ) : ℝ) ^ (n - 1) * (m : ℝ) ^ m * (m : ℝ) ^ c0 := by ring

/-- Calibrated lower-bound witness `L(n) = min(yanLowerBound n, ⌊(0.76 n)^n⌋)` matching both
`L(n) ≤ yanLowerBound n` for all `n` and `L(n) =Θ[atTop] (0.76 n)^n`. -/
noncomputable def yanAsymptoticLB (n : ℕ) : ℕ :=
  min (yanLowerBound n) (Nat.floor (((0.76 : ℝ) * (n : ℝ)) ^ n))

/-- `yanAsymptoticLB n ≤ yanLowerBound n` holds for every `n : ℕ`. -/
theorem yanAsymptoticLB_le (n : ℕ) : yanAsymptoticLB n ≤ yanLowerBound n :=
  min_le_left _ _

/-- **`Θ((0.76 n)^n)` Asymptotic Calibration (`yanAsymptoticLB_isTheta`):**
`(fun n => (yanAsymptoticLB n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ => (0.76 * (n : ℝ)) ^ n)`. -/
theorem yanAsymptoticLB_isTheta :
    (fun n : ℕ => (yanAsymptoticLB n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => ((0.76 : ℝ) * (n : ℝ)) ^ n) := by
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      yanAsymptoticLB n = Nat.floor (((0.76 : ℝ) * (n : ℝ)) ^ n) := by
    filter_upwards [eventually_yanLowerBound_ge] with n hn
    unfold yanAsymptoticLB
    exact min_eq_right (Nat.floor_le_of_le hn)
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [hev] with n hn
    rw [hn, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul]
    exact Nat.floor_le (by positivity)
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [hev, Filter.eventually_ge_atTop 4] with n hn h4
    rw [hn, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hge2 : (2 : ℝ) ≤ ((0.76 : ℝ) * (n : ℝ)) ^ n := by
      have h1 : (2 : ℝ) ≤ (0.76 : ℝ) * (n : ℝ) := by
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
        linarith
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ ((0.76 : ℝ) * (n : ℝ)) ^ n := pow_le_pow_left₀ (by norm_num) h1 n
    have hfl := Nat.lt_floor_add_one (((0.76 : ℝ) * (n : ℝ)) ^ n)
    linarith

/-! ## Section 3: Elementary EGF Positivity Upper Bounds & Concrete FKV Compression -/

/-- Exact finite-sum identity expanding `(∑_{k=1}^N r^k / k!)^m`: every surjection `Fin t → Fin m`
contributes `r^t / t!` via its fiber sizes `b_j = |h⁻¹(j)| ≥ 1`. -/
theorem surjCount_div_factorial_mul_pow_le {t m : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    (surjCount t m : ℝ) * r ^ t / (t.factorial : ℝ) ≤ (Real.exp r - 1) ^ m := by
  classical
  -- Induct on `m` using `∑_{k=1}^t C(t, k) * surjCount (t - k) m = surjCount t (m + 1)`?
  -- Even cleaner: prove the exact finite multinomial sum identity
  -- `∑_{h : Fin t → Fin m, Surjective h} 1 / t! = ∑_{b : Fin m → ℕ, (∀ j, 1 ≤ b j) ∧ ∑ b = t} ∏ j, 1 / (b j)!`!
  -- Let's prove the stronger induction on `m` directly:
  -- `∀ t, (surjCount t m : ℝ) * r^t / t! ≤ (Real.exp r - 1)^m`!
  -- Wait: for `m + 1`, partition surjections `h : Fin t → Fin (m + 1)` by the fiber `S = h⁻¹(last m)`
  -- (nonempty, size `k ∈ {1, ..., t}`): there are `C(t, k)` choices for `S` and `surjCount (t - k) m`
  -- surjections on `Sᶜ` onto `Fin m`!
  -- So `surjCount t (m + 1) / t! * r^t = ∑_{k=1}^t (r^k / k!) * (surjCount (t - k) m * r^(t - k) / (t - k)!)`!
  -- Wait: in that sum, each `surjCount (t - k) m * r^(t-k) / (t-k)! ≤ (Real.exp r - 1)^m`,
  -- AND `∑_{k=1}^t r^k / k! ≤ Real.exp r - 1`!!
  -- THAT'S A **10-LINE** INDUCTION ON `m`!!
  have hsplit : ∀ (t m : ℕ),
      surjCount t (m + 1) = ∑ k ∈ Finset.Icc 1 t, t.choose k * surjCount (t - k) m := by
    intro t' m'
    unfold surjCount
    let lastFiber : { h : Fin t' → Fin (m' + 1) // Function.Surjective h } → Finset (Fin t') :=
      fun ⟨h, _⟩ => Finset.univ.filter (fun i => h i = Fin.last m')
    have hfib : ∀ S : Finset (Fin t'),
        Fintype.card { h : { h : Fin t' → Fin (m' + 1) // Function.Surjective h } // lastFiber h = S } =
          if S.Nonempty then surjCount (t' - S.card) m' else 0 := by
      intro S
      by_cases hS : S.Nonempty
      · simp only [hS, ↓reduceIte]
        let eSc : { i : Fin t' // i ∉ S } ≃ Fin (t' - S.card) :=
          Fintype.equivFinOfCardEq (by
            have hc : (Sᶜ : Finset (Fin t')).card = t' - S.card := by
              rw [Finset.card_compl, Fintype.card_fin]
            simp)
        unfold surjCount
        refine Fintype.card_congr ?_
        refine
          { toFun := fun ⟨⟨h, hh⟩, hfib_eq⟩ =>
              ⟨fun x =>
                have hne : h (eSc.symm x).1 ≠ Fin.last m' := by
                  intro heq
                  have hmem : (eSc.symm x).1 ∈ lastFiber ⟨h, hh⟩ := by
                    simp [lastFiber, heq]
                  exact (eSc.symm x).2 (hfib_eq ▸ hmem)
                ⟨(h (eSc.symm x).1).val, by
                  have hlt := (h (eSc.symm x).1).isLt
                  have hne_val : (h (eSc.symm x).1).val ≠ m' := fun hv =>
                    hne (Fin.ext hv)
                  omega⟩,
               fun y => by
                obtain ⟨i, hi⟩ := hh y.castSucc
                have hiS : i ∉ S := by
                  intro hmem
                  have hmem' : i ∈ lastFiber ⟨h, hh⟩ := hfib_eq.symm ▸ hmem
                  simp only [lastFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hmem'
                  rw [hi] at hmem'
                  have := congrArg Fin.val hmem'
                  simp [Fin.castSucc, Fin.last] at this
                  omega
                refine ⟨eSc ⟨i, hiS⟩, ?_⟩
                ext; simp [hi]⟩
            invFun := fun ⟨g, hg⟩ =>
              ⟨⟨fun i => if hi : i ∈ S then Fin.last m' else (g (eSc ⟨i, hi⟩)).castSucc,
                fun z => by
                  refine Fin.lastCases ?_ (fun y => ?_) z
                  · obtain ⟨i₀, hi₀⟩ := hS
                    exact ⟨i₀, by simp [hi₀]⟩
                  · obtain ⟨x, hx⟩ := hg y
                    refine ⟨(eSc.symm x).1, ?_⟩
                    have hnot : (eSc.symm x).1 ∉ S := (eSc.symm x).2
                    simp [hnot, hx]⟩,
               by
                ext i
                simp only [lastFiber, Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hi : i ∈ S
                · simp [hi]
                · simp only [hi, ↓reduceDIte]
                  constructor
                  · intro heq
                    have := congrArg Fin.val heq
                    simp only [Fin.val_castSucc, Fin.val_last] at this
                    have := (g (eSc ⟨i, hi⟩)).isLt
                    omega
                  · intro hbad; exact False.elim hbad⟩
            left_inv := fun ⟨⟨h, hh⟩, hfib_eq⟩ => by
              apply Subtype.ext; apply Subtype.ext; funext i
              by_cases hi : i ∈ S
              · simp only [hi, ↓reduceDIte]
                have hmem : i ∈ lastFiber ⟨h, hh⟩ := hfib_eq.symm ▸ hi
                simp only [lastFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                exact hmem.symm
              · simp only [hi, ↓reduceDIte, Equiv.symm_apply_apply]
                ext; rfl
            right_inv := fun ⟨g, hg⟩ => by
              apply Subtype.ext; funext x; ext
              have hnot : (eSc.symm x).1 ∉ S := (eSc.symm x).2
              simp [hnot] }
      · simp only [hS, ↓reduceIte, Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨⟨h, hh⟩, hfib_eq⟩ => ?_⟩
        obtain ⟨i, hi⟩ := hh (Fin.last m')
        have hmem : i ∈ lastFiber ⟨h, hh⟩ := by simp [lastFiber, hi]
        exact hS ⟨i, hfib_eq ▸ hmem⟩
    rw [card_eq_sum_fiber lastFiber]
    simp_rw [hfib]
    have hcond : ∀ S : Finset (Fin t'),
        (if S.Nonempty then surjCount (t' - S.card) m' else 0) =
          (if 1 ≤ S.card then surjCount (t' - S.card) m' else 0) := by
      intro S
      by_cases hS : S.Nonempty
      · have h1 : 1 ≤ S.card := Finset.card_pos.mpr hS
        simp [hS, h1]
      · have h0 : ¬ 1 ≤ S.card := by
          have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
          simp [he]
        simp [hS, h0]
    simp_rw [hcond]
    rw [sum_subsets_card (fun k => if 1 ≤ k then surjCount (t' - k) m' else 0)]
    rw [← Finset.sum_subset (s₁ := Finset.Icc 1 t') (s₂ := Finset.Iic t')]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simp only [hk1, ↓reduceIte]
      rfl
    · intro k hk; exact Finset.mem_Iic.mpr (Finset.mem_Icc.mp hk).2
    · intro k hk hnot
      simp only [Finset.mem_Iic, Finset.mem_Icc, not_and_or, not_le] at hk hnot
      have hk0 : ¬ 1 ≤ k := by omega
      simp [hk0]
  induction m generalizing t with
  | zero =>
    cases t with
    | zero =>
      rw [surjCount_eq_surjRec]; simp [surjRec]
    | succ t =>
      rw [surjCount_eq_surjRec]; simp [surjRec]
  | succ m ih =>
    rw [hsplit t m, Nat.cast_sum, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
    simp_rw [← div_eq_mul_inv]
    have hterm_eq : ∀ k ∈ Finset.Icc 1 t,
        ((t.choose k * surjCount (t - k) m : ℕ) : ℝ) * r ^ t / (t.factorial : ℝ) =
          (r ^ k / (k.factorial : ℝ)) *
            ((surjCount (t - k) m : ℝ) * r ^ (t - k) / ((t - k).factorial : ℝ)) := by
      intro k hk
      have hkt : k ≤ t := (Finset.mem_Icc.mp hk).2
      have hch : (t.choose k : ℝ) * (k.factorial : ℝ) * ((t - k).factorial : ℝ) = (t.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkt
      have hch_ne : (t.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkt).ne'
      have hr_pow : r ^ t = r ^ k * r ^ (t - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkt]
      have htf_ne : (t.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos t)).ne'
      have hkf_ne : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
      have htkf_ne : ((t - k).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos (t - k))).ne'
      push_cast
      rw [hr_pow, ← hch]
      field_simp [hch_ne, hkf_ne, htkf_ne]
    rw [Finset.sum_congr rfl hterm_eq]
    have hstep : ∑ k ∈ Finset.Icc 1 t,
        (r ^ k / (k.factorial : ℝ)) *
          ((surjCount (t - k) m : ℝ) * r ^ (t - k) / ((t - k).factorial : ℝ)) ≤
        (∑ k ∈ Finset.Icc 1 t, r ^ k / (k.factorial : ℝ)) * (Real.exp r - 1) ^ m := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      exact mul_le_mul_of_nonneg_left (ih (t := t - k)) (by positivity)
    have hexp_tail : ∑ k ∈ Finset.Icc 1 t, r ^ k / (k.factorial : ℝ) ≤ Real.exp r - 1 := by
      have hsum := Real.sum_le_exp_of_nonneg hr (t + 1)
      have hsplit0 : ∑ i ∈ Finset.range (t + 1), r ^ i / (i.factorial : ℝ) =
          1 + ∑ k ∈ Finset.Icc 1 t, r ^ k / (k.factorial : ℝ) := by
        rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_comm]
        congr 1
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
        · intro i₁ _ i₂ _ h; omega
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _; rfl
      linarith
    have hge0 : 0 ≤ Real.exp r - 1 := sub_nonneg.mpr (Real.one_le_exp hr)
    calc ∑ k ∈ Finset.Icc 1 t,
          (r ^ k / (k.factorial : ℝ)) *
            ((surjCount (t - k) m : ℝ) * r ^ (t - k) / ((t - k).factorial : ℝ))
        ≤ (∑ k ∈ Finset.Icc 1 t, r ^ k / (k.factorial : ℝ)) * (Real.exp r - 1) ^ m := hstep
      _ ≤ (Real.exp r - 1) * (Real.exp r - 1) ^ m :=
          mul_le_mul_of_nonneg_right hexp_tail (pow_nonneg hge0 m)
      _ = (Real.exp r - 1) ^ (m + 1) := by rw [pow_succ']

/-- **Universal EGF Positivity Upper Bound (`egf_surj_positivity_bound`):**
For any `a, N, m : ℕ` and real `r ≥ 0`:
`∑_{t=m}^N C(N, t) * surjCount(t, m) * a^{N - t} * r^N / N! ≤ exp(a * r) * (exp r - 1)^m`. -/
theorem egf_surj_positivity_bound (a N m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ t ∈ Finset.Icc m N,
        ((N.choose t * surjCount t m * a ^ (N - t) : ℕ) : ℝ)) * r ^ N / (N.factorial : ℝ) ≤
      Real.exp ((a : ℝ) * r) * (Real.exp r - 1) ^ m := by
  rw [Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  have hterm : ∀ t ∈ Finset.Icc m N,
      ((N.choose t * surjCount t m * a ^ (N - t) : ℕ) : ℝ) * r ^ N / (N.factorial : ℝ) =
        (((a : ℝ) * r) ^ (N - t) / ((N - t).factorial : ℝ)) *
          ((surjCount t m : ℝ) * r ^ t / (t.factorial : ℝ)) := by
    intro t ht
    have htN : t ≤ N := (Finset.mem_Icc.mp ht).2
    have hch : (N.choose t : ℝ) * (t.factorial : ℝ) * ((N - t).factorial : ℝ) = (N.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial htN
    have hch_ne : (N.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos htN).ne'
    have hrN : r ^ N = r ^ (N - t) * r ^ t := by
      rw [← pow_add, Nat.sub_add_cancel htN]
    have hNf : (N.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos N)).ne'
    have htf : (t.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos t)).ne'
    have hNtf : ((N - t).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos (N - t))).ne'
    push_cast
    rw [hrN, mul_pow, ← hch]
    field_simp [hch_ne, htf, hNtf]
  rw [Finset.sum_congr rfl hterm]
  have hstep : ∑ t ∈ Finset.Icc m N,
      (((a : ℝ) * r) ^ (N - t) / ((N - t).factorial : ℝ)) *
        ((surjCount t m : ℝ) * r ^ t / (t.factorial : ℝ)) ≤
      (∑ t ∈ Finset.Icc m N, ((a : ℝ) * r) ^ (N - t) / ((N - t).factorial : ℝ)) *
        (Real.exp r - 1) ^ m := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (surjCount_div_factorial_mul_pow_le hr) (by positivity)
  have hexp_a : ∑ t ∈ Finset.Icc m N, ((a : ℝ) * r) ^ (N - t) / ((N - t).factorial : ℝ) ≤
      Real.exp ((a : ℝ) * r) := by
    have hreidx : ∑ t ∈ Finset.Icc m N, ((a : ℝ) * r) ^ (N - t) / ((N - t).factorial : ℝ) =
        ∑ s ∈ (Finset.Icc m N).image (fun t => N - t), ((a : ℝ) * r) ^ s / (s.factorial : ℝ) := by
      symm
      refine Finset.sum_image ?_
      intro t₁ ht₁ t₂ ht₂ heq
      dsimp only at heq
      have h1 : t₁ ≤ N := (Finset.mem_Icc.mp ht₁).2
      have h2 : t₂ ≤ N := (Finset.mem_Icc.mp ht₂).2
      omega
    have hsub : ∑ s ∈ (Finset.Icc m N).image (fun t => N - t),
          ((a : ℝ) * r) ^ s / (s.factorial : ℝ) ≤
        ∑ s ∈ Finset.range (N + 1), ((a : ℝ) * r) ^ s / (s.factorial : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨t, _, rfl⟩
      exact Finset.mem_range.mpr (by omega)
    exact (hreidx.le.trans hsub).trans (Real.sum_le_exp_of_nonneg (by positivity) (N + 1))
  have hge0 : 0 ≤ Real.exp r - 1 := sub_nonneg.mpr (Real.one_le_exp hr)
  exact hstep.trans (mul_le_mul_of_nonneg_right hexp_a (pow_nonneg hge0 m))

/-- Verified EGF saddle inequality at `r = 481 / 1000`: `exp r * (exp r - 1) ≤ 1`. -/
private theorem egf_yan_saddle_le_one :
    Real.exp ((481 : ℝ) / 1000) * (Real.exp ((481 : ℝ) / 1000) - 1) ≤ 1 := by
  have hub := Real.exp_bound' (x := (481 : ℝ) / 1000) (by norm_num) (by norm_num) (n := 7) (by decide)
  have hnum : Real.exp ((481 : ℝ) / 1000) ≤ (16178 : ℝ) / 10000 := by
    refine hub.trans ?_
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hpos : 0 ≤ Real.exp ((481 : ℝ) / 1000) := le_of_lt (Real.exp_pos _)
  nlinarith

/-- Verified EGF saddle inequality at `r = 38 / 100`: `exp (2 * r) * (exp r - 1) ≤ 1`. -/
private theorem egf_fkv_saddle_le_one :
    Real.exp (2 * ((38 : ℝ) / 100)) * (Real.exp ((38 : ℝ) / 100) - 1) ≤ 1 := by
  have hub1 := Real.exp_bound' (x := (38 : ℝ) / 100) (by norm_num) (by norm_num) (n := 7) (by decide)
  have hub2 := Real.exp_bound' (x := 2 * ((38 : ℝ) / 100)) (by norm_num) (by norm_num) (n := 7) (by decide)
  have hnum1 : Real.exp ((38 : ℝ) / 100) ≤ (14624 : ℝ) / 10000 := by
    refine hub1.trans ?_
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hnum2 : Real.exp (2 * ((38 : ℝ) / 100)) ≤ (21390 : ℝ) / 10000 := by
    refine hub2.trans ?_
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hpos1 : 0 ≤ Real.exp ((38 : ℝ) / 100) - 1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  have hpos2 : 0 ≤ Real.exp (2 * ((38 : ℝ) / 100)) := le_of_lt (Real.exp_pos _)
  nlinarith

/-- **Elementary EGF Upper Bound on `qRankingCount n m` (`qRankingCount_upper_bound`):**
For every `n ≥ 2` and `m : ℕ`, `qRankingCount n m ≤ 3 * n * (0.765 * n) ^ (n - 1)`. -/
theorem qRankingCount_upper_bound {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    (qRankingCount n m : ℝ) ≤ 3 * (n : ℝ) * ((0.765 : ℝ) * (n : ℝ)) ^ (n - 1) := by
  set r : ℝ := (481 : ℝ) / 1000
  have hr : 0 < r := by positivity
  have hbound := egf_surj_positivity_bound m (n - 1) m (le_of_lt hr)
  have hsum_q : (qRankingCount n m : ℝ) =
      ∑ t ∈ Finset.Icc m (n - 1),
        (((n - 1).choose t * surjCount t m * m ^ (n - 1 - t) : ℕ) : ℝ) := by
    rw [qRankingCount_eq_sum n m, Nat.cast_sum]
  rw [← hsum_q] at hbound
  have hexp_mul : Real.exp ((m : ℝ) * r) * (Real.exp r - 1) ^ m =
      (Real.exp r * (Real.exp r - 1)) ^ m := by
    rw [mul_pow, ← Real.exp_nat_mul]
  rw [hexp_mul] at hbound
  have hprod_nonneg : 0 ≤ Real.exp r * (Real.exp r - 1) :=
    mul_nonneg (le_of_lt (Real.exp_pos r)) (sub_nonneg.mpr (Real.one_le_exp (le_of_lt hr)))
  have hsaddle : (Real.exp r * (Real.exp r - 1)) ^ m ≤ 1 := by
    calc (Real.exp r * (Real.exp r - 1)) ^ m
        ≤ 1 ^ m := pow_le_pow_left₀ hprod_nonneg egf_yan_saddle_le_one m
      _ = 1 := one_pow m
  have hq_le : (qRankingCount n m : ℝ) ≤ ((n - 1).factorial : ℝ) / r ^ (n - 1) := by
    have h1 : (qRankingCount n m : ℝ) * r ^ (n - 1) / ((n - 1).factorial : ℝ) ≤ 1 :=
      hbound.trans hsaddle
    have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := by positivity
    rw [div_le_one hfac_pos] at h1
    rwa [le_div_iff₀ (pow_pos hr (n - 1))]
  have hstirl := factorial_le_exp_mul_div_exp_pow (n - 1) (by omega)
  have he_lo : (2718281828 : ℝ) / 1000000000 < Real.exp 1 :=
    lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hbase : ((n - 1 : ℕ) : ℝ) / (Real.exp 1 * r) ≤ (0.765 : ℝ) * (n : ℝ) := by
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hinv : (1 : ℝ) / (Real.exp 1 * r) ≤ (0.765 : ℝ) := by
      rw [div_le_iff₀ (mul_pos (Real.exp_pos 1) hr)]
      have : (0.765 : ℝ) * (((2718281828 : ℝ) / 1000000000) * r) ≥ 1 := by
        simp only [r]; norm_num
      nlinarith
    calc ((n - 1 : ℕ) : ℝ) / (Real.exp 1 * r)
        = ((n - 1 : ℕ) : ℝ) * (1 / (Real.exp 1 * r)) := by ring
      _ ≤ (n : ℝ) * (0.765 : ℝ) := mul_le_mul hn1_le hinv (by positivity) (by positivity)
      _ = (0.765 : ℝ) * (n : ℝ) := by ring
  have hdiv_eq : ((n - 1 : ℕ) : ℝ) / Real.exp 1 / r = ((n - 1 : ℕ) : ℝ) / (Real.exp 1 * r) := by
    rw [div_div]
  calc (qRankingCount n m : ℝ)
      ≤ ((n - 1).factorial : ℝ) / r ^ (n - 1) := hq_le
    _ ≤ (Real.exp 1 * ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) / Real.exp 1) ^ (n - 1)) /
          r ^ (n - 1) := div_le_div_of_nonneg_right hstirl (by positivity)
    _ = Real.exp 1 * ((n - 1 : ℕ) : ℝ) * ((((n - 1 : ℕ) : ℝ) / (Real.exp 1 * r)) ^ (n - 1)) := by
        rw [mul_div_assoc, ← div_pow, hdiv_eq]
    _ ≤ 3 * (n : ℝ) * ((0.765 : ℝ) * (n : ℝ)) ^ (n - 1) := by
        have h1 : Real.exp 1 * ((n - 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
          have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
          exact mul_le_mul (le_of_lt he_hi) hn1_le (by positivity) (by norm_num)
        have h2 : (((n - 1 : ℕ) : ℝ) / (Real.exp 1 * r)) ^ (n - 1) ≤
            ((0.765 : ℝ) * (n : ℝ)) ^ (n - 1) :=
          pow_le_pow_left₀ (by positivity) hbase (n - 1)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- **Upper Bound on Total `Q`-Rankings (`totalQRankingCount_upper_bound`):**
For every `n ≥ 2`, `totalQRankingCount n ≤ 4 * n * (0.765 * n) ^ n`, matching the
`Ω((0.76 n)^n)` lower bound up to the third decimal place (`0.76` vs `0.765`, Yan 2008 §4.2). -/
theorem totalQRankingCount_upper_bound {n : ℕ} (hn : 2 ≤ n) :
    (totalQRankingCount n : ℝ) ≤ 4 * (n : ℝ) * ((0.765 : ℝ) * (n : ℝ)) ^ n := by
  unfold totalQRankingCount
  rw [Nat.cast_sum]
  calc ∑ m ∈ Finset.Icc 1 (n - 1), (qRankingCount n m : ℝ)
      ≤ ∑ _m ∈ Finset.Icc 1 (n - 1), (3 * (n : ℝ) * ((0.765 : ℝ) * (n : ℝ)) ^ (n - 1)) :=
        Finset.sum_le_sum fun m _ => qRankingCount_upper_bound hn m
    _ = ((Finset.Icc 1 (n - 1)).card : ℝ) * (3 * (n : ℝ) * ((0.765 : ℝ) * (n : ℝ)) ^ (n - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (3 * (n : ℝ) * ((0.765 : ℝ) * (n : ℝ)) ^ (n - 1)) := by
        have hcard : ((Finset.Icc 1 (n - 1)).card : ℝ) ≤ (n : ℝ) := by
          rw [Nat.card_Icc]; exact_mod_cast (show n - 1 + 1 - 1 ≤ n by omega)
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ 4 * (n : ℝ) * ((0.765 : ℝ) * (n : ℝ)) ^ n := by
        have hpow : ((0.765 : ℝ) * (n : ℝ)) ^ n =
            ((0.765 : ℝ) * (n : ℝ)) * ((0.765 : ℝ) * (n : ℝ)) ^ (n - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
        rw [hpow]
        have hcoef : (3 : ℝ) ≤ 4 * (0.765 : ℝ) := by norm_num
        have hnn : 0 ≤ (n : ℝ) * (n : ℝ) * ((0.765 : ℝ) * (n : ℝ)) ^ (n - 1) := by positivity
        nlinarith

/-- Exact Phase-2 state count for fixed tight odd-rank parameter `m` in the FKV (2006)
construction on an `n`-state `NBW`: each of the `t ≥ m` odd-ranked states surjects onto
`Fin m`, while each remaining `n - t` state has `2 * m + 1` choices (`∉ S`, or even rank in
`Fin m` with breakpoint membership `Bool`). -/
noncomputable def fkvPhase2ForM (n m : ℕ) : ℕ :=
  ∑ t ∈ Finset.Icc m n, n.choose t * surjCount t m * (2 * m + 1) ^ (n - t)

/-- Total Phase-2 state budget of the FKV (2006) tight level-ranking complementation construction
across all tight odd-rank parameters `1 ≤ m ≤ n`. -/
noncomputable def fkvPhase2StateCount (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 n, fkvPhase2ForM n m

/-- **FKV (`2006`) Phase-2 `O((0.97 n)^n)` State-Space Upper Bound (`fkvPhase2ForM_upper_bound`):**
For every `n ≥ 1` and `m : ℕ`, `fkvPhase2ForM n m ≤ 5 * n * (0.969 * n) ^ n`. -/
theorem fkvPhase2ForM_upper_bound {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (fkvPhase2ForM n m : ℝ) ≤ 5 * (n : ℝ) * ((0.969 : ℝ) * (n : ℝ)) ^ n := by
  set r : ℝ := (38 : ℝ) / 100
  have hr : 0 < r := by positivity
  have hbound := egf_surj_positivity_bound (2 * m + 1) n m (le_of_lt hr)
  have hsum_eq : (fkvPhase2ForM n m : ℝ) =
      ∑ t ∈ Finset.Icc m n, ((n.choose t * surjCount t m * (2 * m + 1) ^ (n - t) : ℕ) : ℝ) := by
    unfold fkvPhase2ForM; rw [Nat.cast_sum]
  rw [← hsum_eq] at hbound
  have hexp_split : Real.exp (((2 * m + 1 : ℕ) : ℝ) * r) * (Real.exp r - 1) ^ m =
      Real.exp r * (Real.exp (2 * r) * (Real.exp r - 1)) ^ m := by
    rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring
  rw [hexp_split] at hbound
  have hprod_nonneg : 0 ≤ Real.exp (2 * r) * (Real.exp r - 1) :=
    mul_nonneg (le_of_lt (Real.exp_pos _)) (sub_nonneg.mpr (Real.one_le_exp (le_of_lt hr)))
  have hsaddle : (Real.exp (2 * r) * (Real.exp r - 1)) ^ m ≤ 1 := by
    calc (Real.exp (2 * r) * (Real.exp r - 1)) ^ m
        ≤ 1 ^ m := pow_le_pow_left₀ hprod_nonneg egf_fkv_saddle_le_one m
      _ = 1 := one_pow m
  have hexp_r_le : Real.exp r ≤ (15 : ℝ) / 10 := by
    have hub := Real.exp_bound' (x := r) (by positivity) (by norm_num [r]) (n := 5) (by decide)
    refine hub.trans ?_
    simp only [r, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hle : (fkvPhase2ForM n m : ℝ) ≤ ((15 : ℝ) / 10) * (n.factorial : ℝ) / r ^ n := by
    have hprod_le : Real.exp r * (Real.exp (2 * r) * (Real.exp r - 1)) ^ m ≤ (15 : ℝ) / 10 := by
      calc Real.exp r * (Real.exp (2 * r) * (Real.exp r - 1)) ^ m
          ≤ Real.exp r * 1 := mul_le_mul_of_nonneg_left hsaddle (le_of_lt (Real.exp_pos r))
        _ = Real.exp r := mul_one _
        _ ≤ (15 : ℝ) / 10 := hexp_r_le
    have h1 : (fkvPhase2ForM n m : ℝ) * r ^ n / (n.factorial : ℝ) ≤ (15 : ℝ) / 10 :=
      hbound.trans hprod_le
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    rw [div_le_iff₀ hfac_pos] at h1
    rw [le_div_iff₀ (pow_pos hr n)]
    linarith
  have hstirl := factorial_le_exp_mul_div_exp_pow n hn
  have he_lo : (2718281828 : ℝ) / 1000000000 < Real.exp 1 :=
    lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hbase : (n : ℝ) / (Real.exp 1 * r) ≤ (0.969 : ℝ) * (n : ℝ) := by
    have hinv : (1 : ℝ) / (Real.exp 1 * r) ≤ (0.969 : ℝ) := by
      rw [div_le_iff₀ (mul_pos (Real.exp_pos 1) hr)]
      have : (0.969 : ℝ) * (((2718281828 : ℝ) / 1000000000) * r) ≥ 1 := by
        simp only [r]; norm_num
      nlinarith
    calc (n : ℝ) / (Real.exp 1 * r) = (n : ℝ) * (1 / (Real.exp 1 * r)) := by ring
      _ ≤ (n : ℝ) * (0.969 : ℝ) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (0.969 : ℝ) * (n : ℝ) := by ring
  calc (fkvPhase2ForM n m : ℝ)
      ≤ ((15 : ℝ) / 10) * (n.factorial : ℝ) / r ^ n := hle
    _ ≤ ((15 : ℝ) / 10) * (Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) / r ^ n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstirl (by norm_num)) (by positivity)
    _ = (((15 : ℝ) / 10) * Real.exp 1) * (n : ℝ) * (((n : ℝ) / (Real.exp 1 * r)) ^ n) := by
        rw [show ((15 : ℝ) / 10) * (Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) / r ^ n =
            (((15 : ℝ) / 10) * Real.exp 1) * (n : ℝ) * (((n : ℝ) / Real.exp 1) ^ n / r ^ n) by ring,
          ← div_pow, div_div]
    _ ≤ 5 * (n : ℝ) * ((0.969 : ℝ) * (n : ℝ)) ^ n := by
        have h1 : (((15 : ℝ) / 10) * Real.exp 1) * (n : ℝ) ≤ 5 * (n : ℝ) := by
          have : ((15 : ℝ) / 10) * Real.exp 1 ≤ 5 := by linarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have h2 : ((n : ℝ) / (Real.exp 1 * r)) ^ n ≤ ((0.969 : ℝ) * (n : ℝ)) ^ n :=
          pow_le_pow_left₀ (by positivity) hbase n
        exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- **Uniform FKV (`2006`) Upper Bound (`fkvPhase2StateCount_upper_bound`):**
For every `n ≥ 1`, `fkvPhase2StateCount n ≤ 5 * n^2 * (0.969 * n)^n`. -/
theorem fkvPhase2StateCount_upper_bound {n : ℕ} (hn : 1 ≤ n) :
    (fkvPhase2StateCount n : ℝ) ≤ 5 * (n : ℝ) ^ 2 * ((0.969 : ℝ) * (n : ℝ)) ^ n := by
  unfold fkvPhase2StateCount
  rw [Nat.cast_sum]
  calc ∑ m ∈ Finset.Icc 1 n, (fkvPhase2ForM n m : ℝ)
      ≤ ∑ _m ∈ Finset.Icc 1 n, (5 * (n : ℝ) * ((0.969 : ℝ) * (n : ℝ)) ^ n) :=
        Finset.sum_le_sum fun m _ => fkvPhase2ForM_upper_bound hn m
    _ = ((Finset.Icc 1 n).card : ℝ) * (5 * (n : ℝ) * ((0.969 : ℝ) * (n : ℝ)) ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 5 * (n : ℝ) ^ 2 * ((0.969 : ℝ) * (n : ℝ)) ^ n := by
        rw [Nat.card_Icc, show n + 1 - 1 = n by omega]; ring

/-- **Pure Asymptotic `O((0.97 n)^n)` Bound (`eventually_fkv_total_states_le`):**
For all sufficiently large `n`, the total FKV state budget `2^n + fkvPhase2StateCount n`
is bounded strictly by `(0.97 * n)^n` (Friedgut–Kupferman–Vardi 2006, Theorem 3.3). -/
theorem eventually_fkv_total_states_le :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((2 ^ n + fkvPhase2StateCount n : ℕ) : ℝ) ≤ ((0.97 : ℝ) * (n : ℝ)) ^ n := by
  have hr : (1 : ℝ) < (970 : ℝ) / 969 := by norm_num
  have ht1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ 2) / ((970 : ℝ) / 969) ^ n)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 hr
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, ((n : ℝ) ^ 2) / ((970 : ℝ) / 969) ^ n < (1 : ℝ) / 10 :=
    ht1.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hev1, Filter.eventually_ge_atTop 5] with n hn1 hn5
  push_cast
  have h1 : (2 : ℝ) ^ n ≤ ((1 : ℝ) / 2) * ((0.97 : ℝ) * (n : ℝ)) ^ n := by
    have h4 : (4 : ℝ) ≤ (0.97 : ℝ) * (n : ℝ) := by
      have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
      linarith
    have hpow : (4 : ℝ) ^ n ≤ ((0.97 : ℝ) * (n : ℝ)) ^ n :=
      pow_le_pow_left₀ (by norm_num) h4 n
    have h24 : (2 : ℝ) * (2 : ℝ) ^ n ≤ (4 : ℝ) ^ n := by
      have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right h2ge (by positivity)
        _ = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    linarith
  have h2 : (fkvPhase2StateCount n : ℝ) ≤ ((1 : ℝ) / 2) * ((0.97 : ℝ) * (n : ℝ)) ^ n := by
    have hle := fkvPhase2StateCount_upper_bound (by omega : 1 ≤ n)
    have hratio : 5 * (n : ℝ) ^ 2 ≤ ((1 : ℝ) / 2) * ((970 : ℝ) / 969) ^ n := by
      rw [div_lt_iff₀ (by positivity)] at hn1
      linarith
    have hmul : ((970 : ℝ) / 969) ^ n * ((0.969 : ℝ) * (n : ℝ)) ^ n =
        ((0.97 : ℝ) * (n : ℝ)) ^ n := by
      rw [← mul_pow]; congr 1; ring
    calc (fkvPhase2StateCount n : ℝ)
        ≤ (5 * (n : ℝ) ^ 2) * ((0.969 : ℝ) * (n : ℝ)) ^ n := hle
      _ ≤ (((1 : ℝ) / 2) * ((970 : ℝ) / 969) ^ n) * ((0.969 : ℝ) * (n : ℝ)) ^ n :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = ((1 : ℝ) / 2) * (((970 : ℝ) / 969) ^ n * ((0.969 : ℝ) * (n : ℝ)) ^ n) := by ring
      _ = ((1 : ℝ) / 2) * ((0.97 : ℝ) * (n : ℝ)) ^ n := by rw [hmul]
  linarith

/-- Concrete FKV (`2006`) Phase-2 state count for an `n = 4` automaton with `|F| = 1`
(the single accepting state may take `∉ S` or any even rank `∈ Fin m` with breakpoint flag,
while the `3` non-accepting states supply the tight surjection onto `Fin m`). -/
def fkvConcreteN4F1States : ℕ :=
  2 ^ 4 + ∑ m ∈ Finset.Icc 1 3,
    (2 * m + 1) * ∑ t ∈ Finset.Icc m 3, Nat.choose 3 t * surjRec t m * (2 * m + 1) ^ (3 - t)

/-- Concrete tight total level-ranking count for `n = 4, |F| = 1`. -/
def fkvConcreteN4F1Rankings : ℕ :=
  ∑ m ∈ Finset.Icc 1 3,
    m * ∑ t ∈ Finset.Icc m 3, Nat.choose 3 t * surjRec t m * m ^ (3 - t)

/-- **Concrete `n = 4, |F| = 1` FKV vs. Naive KV (`2001`) Compression (`fkv_compression_n4_f1`):**
For `n = 4, |F| = 1`, the FKV tight level-ranking complement has exactly `349` total states
(`16` Phase-1 + `333` Phase-2) vs. `19,773 = 9 · 13³` naive KV `(S, O, g)` states over ranks
`{0, ..., 2n - 1}` (`> 56×` reduction), and `61` tight total level rankings vs. `1,372 = 4 · 7³`
(ranks `0..2n - 2`, `> 22×`) and `3,645 = 5 · 9³` (ranks `0..2n`, `> 59×`). -/
theorem fkv_compression_n4_f1 :
    fkvConcreteN4F1States = 349 ∧
    fkvConcreteN4F1States * 56 < 9 * 13 ^ 3 ∧
    fkvConcreteN4F1Rankings = 61 ∧
    fkvConcreteN4F1Rankings * 22 < 4 * 7 ^ 3 ∧
    fkvConcreteN4F1Rankings * 59 < 5 * 9 ^ 3 := by
  decide

/-! ## Section 4: FKV (`2006`) Tight Level-Ranking Complementation Construction -/

section FKVComplement

variable {α : Type}

/-- Phase-2 tight level-ranking state `(m, g, O)` for an `NBW` `A`:
- `m : Fin A.states` fixes the maximum odd rank `2 * (m.val + 1) - 1`;
- `g : Fin A.states → Option (Fin (2 * (m.val + 1)))` encodes both the reachable subset
  `S = {q | (g q).isSome}` and the tight level ranking on `S`;
- every odd rank `2 * j + 1` (`j : Fin (m.val + 1)`) is attained by some `q`;
- every odd-ranked state is non-accepting (`A.accept q = false`);
- the Miyano–Hayashi breakpoint `O` consists exclusively of even-ranked states in `S`. -/
abbrev FKVPhase2 (A : NBW α) : Type :=
  Σ m : Fin A.states,
    { p : (Fin A.states → Option (Fin (2 * (m.val + 1)))) × Finset (Fin A.states) //
      (∀ j : Fin (m.val + 1), ∃ q : Fin A.states, p.1 q = some ⟨2 * j.val + 1, by omega⟩) ∧
      (∀ q r, p.1 q = some r → r.val % 2 = 1 → A.accept q = false) ∧
      (∀ q ∈ p.2, ∃ r, p.1 q = some r ∧ r.val % 2 = 0) }

/-- Full state type of the FKV (`2006`) tight level-ranking complement automaton:
Phase 1 (`Sum.inl S`) tracks reachable subsets (`S = ∅` accepting);
Phase 2 (`Sum.inr ⟨m, (g, O)⟩`) tracks tight level rankings with breakpoint (`O = ∅` accepting). -/
abbrev FKVState (A : NBW α) : Type :=
  Finset (Fin A.states) ⊕ FKVPhase2 A

/-- Canonical `Fintype` instance on `FKVState A`, shared uniformly across `fkvComplement`,
`fkvComplement_lang`, and `fkvComplement_states_le` to avoid redundant instance unification. -/
@[instance_reducible]
noncomputable def fkvStateFintype (A : NBW α) : Fintype (FKVState A) := by
  classical exact inferInstance

/-- Canonical state-count enumeration `FKVState A ≃ Fin (fkvStateFintype A).card`. -/
noncomputable def fkvStateEquiv (A : NBW α) :
    FKVState A ≃ Fin (@Fintype.card (FKVState A) (fkvStateFintype A)) :=
  @Fintype.equivFin (FKVState A) (fkvStateFintype A)

/-- Predicate specifying the transition relation of `fkvComplement A` on `FKVState A`. -/
def fkvStepPred (A : NBW α) (s : FKVState A) (a : α) (s' : FKVState A) : Prop :=
  match s, s' with
  | Sum.inl S, Sum.inl S' =>
      ∀ q', q' ∈ S' ↔ ∃ q ∈ S, A.step q a q'
  | Sum.inl S, Sum.inr ⟨_, ⟨(g', O'), _⟩⟩ =>
      (∀ q', (g' q').isSome ↔ ∃ q ∈ S, A.step q a q') ∧ O' = ∅
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr ⟨m, ⟨(g, O), _⟩⟩, Sum.inr ⟨m', ⟨(g', O'), _⟩⟩ =>
      m' = m ∧
      (∀ q', (g' q').isSome ↔ ∃ q, (g q).isSome ∧ A.step q a q') ∧
      (∀ q q' r r', g q = some r → A.step q a q' → g' q' = some r' → r'.val ≤ r.val) ∧
      (if O = ∅ then
        ∀ q', q' ∈ O' ↔ ∃ r', g' q' = some r' ∧ r'.val % 2 = 0
      else
        ∀ q', q' ∈ O' ↔ (∃ q ∈ O, A.step q a q') ∧ ∃ r', g' q' = some r' ∧ r'.val % 2 = 0)

/-- The FKV (`2006`) tight level-ranking complement automaton `fkvComplement A : NBW α`. -/
noncomputable def fkvComplement (A : NBW α) : NBW α :=
  let e := fkvStateEquiv A
  { states := @Fintype.card (FKVState A) (fkvStateFintype A)
    start := fun i =>
      @decide (e.symm i = Sum.inl (Finset.univ.filter fun q => A.start q = true))
        (Classical.propDecidable _)
    step := fun i a j =>
      @decide (fkvStepPred A (e.symm i) a (e.symm j)) (Classical.propDecidable _)
    accept := fun i =>
      match e.symm i with
      | Sum.inl S => @decide (S = ∅) (Classical.propDecidable _)
      | Sum.inr ⟨_, ⟨(_, O), _⟩⟩ => @decide (O = ∅) (Classical.propDecidable _) }

private theorem fkvComplement_start_iff (A : NBW α) (i : Fin (fkvComplement A).states) :
    (fkvComplement A).start i = true ↔
      (fkvStateEquiv A).symm i = Sum.inl (Finset.univ.filter fun q => A.start q = true) := by
  dsimp only [fkvComplement]
  rw [@decide_eq_true_eq _ (Classical.propDecidable _)]

private theorem fkvComplement_step_iff (A : NBW α) (i : Fin (fkvComplement A).states) (a : α)
    (j : Fin (fkvComplement A).states) :
    (fkvComplement A).step i a j = true ↔
      fkvStepPred A ((fkvStateEquiv A).symm i) a ((fkvStateEquiv A).symm j) := by
  dsimp only [fkvComplement]
  rw [@decide_eq_true_eq _ (Classical.propDecidable _)]

private theorem fkvComplement_accept_iff (A : NBW α) (i : Fin (fkvComplement A).states) :
    (fkvComplement A).accept i = true ↔
      match (fkvStateEquiv A).symm i with
      | Sum.inl S => S = ∅
      | Sum.inr ⟨_, ⟨(_, O), _⟩⟩ => O = ∅ := by
  dsimp only [fkvComplement]
  cases (fkvStateEquiv A).symm i with
  | inl S => rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
  | inr p => rcases p with ⟨m, ⟨⟨g, O⟩, hp⟩⟩; rw [@decide_eq_true_eq _ (Classical.propDecidable _)]

-- Reachable state sets `S_t` of `A` along an infinite word `w`.
private noncomputable def fkvReach (A : NBW α) (w : ℕ → α) : ℕ → Finset (Fin A.states)
  | 0 => Finset.univ.filter fun q => A.start q = true
  | t + 1 =>
      letI := Classical.propDecidable
      Finset.univ.filter fun q' => ∃ q ∈ fkvReach A w t, A.step q (w t) q' = true

private theorem mem_fkvReach_succ (A : NBW α) (w : ℕ → α) (t : ℕ) (q' : Fin A.states) :
    q' ∈ fkvReach A w (t + 1) ↔ ∃ q ∈ fkvReach A w t, A.step q (w t) q' = true := by
  rw [fkvReach]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Infinite path witness inside a time-indexed family `H : ℕ → Finset (Fin A.states)`. -/
private def HasInfFrom (A : NBW α) (w : ℕ → α) (H : ℕ → Finset (Fin A.states))
    (t : ℕ) (q : Fin A.states) : Prop :=
  ∃ f : ℕ → Fin A.states, f 0 = q ∧
    ∀ d, f d ∈ H (t + d) ∧ A.step (f d) (w (t + d)) (f (d + 1)) = true

/-- Finite accepting-reachability witness inside a time-indexed family `H`. -/
private def CanReachAcc (A : NBW α) (w : ℕ → α) (H : ℕ → Finset (Fin A.states))
    (t : ℕ) (q : Fin A.states) : Prop :=
  ∃ d : ℕ, ∃ f : ℕ → Fin A.states, f 0 = q ∧
    (∀ s ≤ d, f s ∈ H (t + s)) ∧
    (∀ s < d, A.step (f s) (w (t + s)) (f (s + 1)) = true) ∧
    A.accept (f d) = true

-- Alternating elimination hierarchy `G_k` on the run DAG of `A` over `w`.
private noncomputable def fkvLayer (A : NBW α) (w : ℕ → α) : ℕ → ℕ → Finset (Fin A.states)
  | 0, t => fkvReach A w t
  | k + 1, t =>
      letI := Classical.propDecidable
      if k % 2 = 0 then
        (fkvLayer A w k t).filter fun q => HasInfFrom A w (fkvLayer A w k) t q
      else
        (fkvLayer A w k t).filter fun q => CanReachAcc A w (fkvLayer A w k) t q

-- Deterministic Miyano–Hayashi breakpoint sequence from offset `T₀` given an even-rank predicate.
private noncomputable def fkvBreakpoint (A : NBW α) (w : ℕ → α) (T₀ : ℕ)
    (isEven : ℕ → Fin A.states → Prop) : ℕ → Finset (Fin A.states)
  | 0 => ∅
  | d + 1 =>
      letI := Classical.propDecidable
      if fkvBreakpoint A w T₀ isEven d = ∅ then
        Finset.univ.filter fun q' => isEven (d + 1) q'
      else
        Finset.univ.filter fun q' =>
          (∃ q ∈ fkvBreakpoint A w T₀ isEven d, A.step q (w (T₀ + d)) q' = true) ∧ isEven (d + 1) q'

/-- Every descending sequence in `ℕ` eventually stabilizes to a constant value. -/
private theorem nat_antitone_eventually_const (f : ℕ → ℕ) (hf : ∀ t, f (t + 1) ≤ f t) :
    ∃ T, ∀ t ≥ T, f t = f T := by
  have hle : ∀ a b, a ≤ b → f b ≤ f a := by
    intro a b hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hf (a + k)).trans (ih (by omega))
  let S : Set ℕ := Set.range f
  have hne : S.Nonempty := ⟨f 0, 0, rfl⟩
  let m := WellFounded.min Nat.lt_wfRel.wf S hne
  have hm_mem : m ∈ S := WellFounded.min_mem Nat.lt_wfRel.wf S hne
  rcases hm_mem with ⟨T, hT⟩
  refine ⟨T, fun t ht => ?_⟩
  have h1 : f t ≤ f T := hle T t ht
  have h2 : ¬ f t < f T := by
    rw [hT]
    exact WellFounded.not_lt_min Nat.lt_wfRel.wf S (x := f t) ⟨t, rfl⟩
  omega

/-- **Backward-Closed König's Lemma (`exists_infPath_of_backward_closed`):**
If `H : ℕ → Finset (Fin n)` is backward-closed along `A.step` on `w` (`∀ t q' ∈ H (t + 1),
∃ q ∈ H t, A.step q (w t) q'`) and nonempty at every level `t`, then `H` contains an infinite
run starting at time `0`. -/
theorem exists_infPath_of_backward_closed (A : NBW α) (w : ℕ → α)
    (H : ℕ → Finset (Fin A.states))
    (hback : ∀ t q', q' ∈ H (t + 1) → ∃ q ∈ H t, A.step q (w t) q' = true)
    (hne : ∀ t, (H t).Nonempty) :
    ∃ f : ℕ → Fin A.states, ∀ t, f t ∈ H t ∧ A.step (f t) (w t) (f (t + 1)) = true := by
  classical
  let HasFinPath (t D : ℕ) (q : Fin A.states) : Prop :=
    ∃ p : ℕ → Fin A.states, p 0 = q ∧
      (∀ s ≤ D, p s ∈ H (t + s)) ∧ (∀ s < D, A.step (p s) (w (t + s)) (p (s + 1)) = true)
  let Good (t : ℕ) (q : Fin A.states) : Prop := ∀ D, HasFinPath t D q
  have hfin0 : ∀ D, ∃ q₀ : Fin A.states, HasFinPath 0 D q₀ := by
    intro D
    suffices hgen : ∀ k, k ≤ D → ∃ q : Fin A.states, HasFinPath (D - k) k q by
      simpa using hgen D le_rfl
    intro k hk
    induction k with
    | zero =>
      obtain ⟨q, hq⟩ := hne D
      refine ⟨q, fun _ => q, rfl, ?_, fun s hs => by omega⟩
      intro s hs
      have hs0 : s = 0 := by omega
      subst hs0; simpa using hq
    | succ k ih =>
      obtain ⟨q', p', hp'0, hp'H, hp'step⟩ := ih (by omega)
      have hq'H : q' ∈ H ((D - (k + 1)) + 1) := by
        have hidx : D - k = (D - (k + 1)) + 1 := by omega
        rw [← hidx]
        simpa [hp'0] using hp'H 0 (Nat.zero_le k)
      obtain ⟨q, hqH, hstep⟩ := hback (D - (k + 1)) q' hq'H
      refine ⟨q, fun s => match s with | 0 => q | s + 1 => p' s, rfl, ?_, ?_⟩
      · intro s hs
        cases s with
        | zero => simpa using hqH
        | succ s =>
          have hidx : D - (k + 1) + (s + 1) = D - k + s := by omega
          rw [hidx]; exact hp'H s (by omega)
      · intro s hs
        cases s with
        | zero => simpa [hp'0] using hstep
        | succ s =>
          have hidx : D - (k + 1) + (s + 1) = D - k + s := by omega
          rw [hidx]; exact hp'step s (by omega)
  choose root hroot using hfin0
  obtain ⟨q₀, hinf0⟩ := Finite.exists_infinite_fiber root
  have hinf0_set : Set.Infinite (root ⁻¹' {q₀}) := Set.infinite_coe_iff.mp hinf0
  have hgood0 : Good 0 q₀ := by
    intro D
    obtain ⟨D', hD'_mem, hD'_ge⟩ := (Set.infinite_iff_exists_gt.mp hinf0_set) D
    have hD'_eq : root D' = q₀ := hD'_mem
    obtain ⟨p, hp0, hpH, hpstep⟩ := hroot D'
    exact ⟨p, hp0.trans hD'_eq, fun s hs => hpH s (by omega), fun s hs => hpstep s (by omega)⟩
  have hstep_good : ∀ t q, Good t q →
      ∃ q', q' ∈ H (t + 1) ∧ A.step q (w t) q' = true ∧ Good (t + 1) q' := by
    intro t q hq
    have hchild : ∀ D, ∃ q', q' ∈ H (t + 1) ∧ A.step q (w t) q' = true ∧ HasFinPath (t + 1) D q' := by
      intro D
      obtain ⟨p, hp0, hpH, hpstep⟩ := hq (D + 1)
      refine ⟨p 1, hpH 1 (by omega), by simpa [hp0] using hpstep 0 (by omega),
        fun s => p (s + 1), rfl, ?_, ?_⟩
      · intro s hs
        have hidx : t + 1 + s = t + (s + 1) := by omega
        rw [hidx]; exact hpH (s + 1) (by omega)
      · intro s hs
        have hidx : t + 1 + s = t + (s + 1) := by omega
        rw [hidx]; exact hpstep (s + 1) (by omega)
    choose ch hchH hchStep hchPath using hchild
    obtain ⟨q', hinf'⟩ := Finite.exists_infinite_fiber ch
    have hinf'_set : Set.Infinite (ch ⁻¹' {q'}) := Set.infinite_coe_iff.mp hinf'
    obtain ⟨D₀, hD₀⟩ := hinf'_set.nonempty
    have hD₀_eq : ch D₀ = q' := hD₀
    refine ⟨q', hD₀_eq ▸ hchH D₀, hD₀_eq ▸ hchStep D₀, fun D => ?_⟩
    obtain ⟨D', hD'_mem, hD'_ge⟩ := (Set.infinite_iff_exists_gt.mp hinf'_set) D
    have hD'_eq : ch D' = q' := hD'_mem
    obtain ⟨p, hp0, hpH, hpstep⟩ := hchPath D'
    exact ⟨p, hp0.trans hD'_eq, fun s hs => hpH s (by omega), fun s hs => hpstep s (by omega)⟩
  let build : (t : ℕ) → { q : Fin A.states // Good t q } :=
    Nat.rec ⟨q₀, hgood0⟩ fun t prev =>
      let h := hstep_good t prev.1 prev.2
      ⟨Classical.choose h, (Classical.choose_spec h).2.2⟩
  refine ⟨fun t => (build t).1, fun t => ?_⟩
  have hnext := Classical.choose_spec (hstep_good t (build t).1 (build t).2)
  have hcur : (build t).1 ∈ H t := by
    obtain ⟨p, hp0, hpH, _⟩ := (build t).2 0
    simpa [hp0] using hpH 0 le_rfl
  exact ⟨hcur, hnext.2.1⟩

/-- **FKV (`2006`) Language Correctness (`fkvComplement_lang`):**
`(fkvComplement A).lang = (A.lang)ᶜ` for every `NBW` `A`. -/
theorem fkvComplement_lang (A : NBW α) :
    (fkvComplement A).lang = (A.lang)ᶜ := by
  classical
  ext w
  simp only [NBW.lang, Set.mem_compl_iff, Set.mem_ofPred_eq]
  let e := fkvStateEquiv A
  have hdec_iff : (fkvComplement A).Accepts w ↔
      ∃ σ : ℕ → FKVState A,
        σ 0 = Sum.inl (Finset.univ.filter fun q => A.start q = true) ∧
        (∀ t, fkvStepPred A (σ t) (w t) (σ (t + 1))) ∧
        InfOften (fun t => match σ t with | Sum.inl S => S = ∅ | Sum.inr ⟨_, ⟨(_, O), _⟩⟩ => O = ∅) := by
    constructor
    · rintro ⟨ρ, hrun, hacc⟩
      refine ⟨fun t => e.symm (ρ t), ?_, ?_, ?_⟩
      · exact (fkvComplement_start_iff A (ρ 0)).mp hrun.1
      · intro t; exact (fkvComplement_step_iff A (ρ t) (w t) (ρ (t + 1))).mp (hrun.2 t)
      · intro k
        obtain ⟨t, ht, ha⟩ := hacc k
        exact ⟨t, ht, (fkvComplement_accept_iff A (ρ t)).mp ha⟩
    · rintro ⟨σ, h0, hstep, hacc⟩
      refine ⟨fun t => e (σ t), ⟨?_, ?_⟩, ?_⟩
      · exact (fkvComplement_start_iff A (e (σ 0))).mpr (by simpa [e] using h0)
      · intro t
        exact (fkvComplement_step_iff A (e (σ t)) (w t) (e (σ (t + 1)))).mpr
          (by simpa [e] using hstep t)
      · intro k
        obtain ⟨t, ht, ha⟩ := hacc k
        exact ⟨t, ht, (fkvComplement_accept_iff A (e (σ t))).mpr (by simpa [e] using ha)⟩
  rw [hdec_iff]
  constructor
  · -- **Soundness:** if `fkvComplement A` accepts `w`, then `A` cannot accept `w`.
    rintro ⟨σ, hσ0, hσstep, hσacc⟩ ⟨π, hπrun, hπacc⟩
    have htrack : ∀ t, match σ t with
        | Sum.inl S => π t ∈ S
        | Sum.inr ⟨_, ⟨(g, _), _⟩⟩ => (g (π t)).isSome := by
      intro t
      induction t with
      | zero =>
        rw [hσ0]; simp [hπrun.1]
      | succ t ih =>
        have hs := hσstep t
        cases h1 : σ t with
        | inl S =>
          rw [h1] at ih hs
          cases h2 : σ (t + 1) with
          | inl S' =>
            rw [h2] at hs; exact (hs (π (t + 1))).mpr ⟨π t, ih, hπrun.2 t⟩
          | inr p' =>
            rcases p' with ⟨m', ⟨⟨g', O'⟩, hp'⟩⟩
            rw [h2] at hs; exact (hs.1 (π (t + 1))).mpr ⟨π t, ih, hπrun.2 t⟩
        | inr p =>
          rcases p with ⟨m, ⟨⟨g, O⟩, hp⟩⟩
          rw [h1] at ih hs
          cases h2 : σ (t + 1) with
          | inl S' => rw [h2] at hs; exact False.elim hs
          | inr p' =>
            rcases p' with ⟨m', ⟨⟨g', O'⟩, hp'⟩⟩
            rw [h2] at hs; exact (hs.2.1 (π (t + 1))).mpr ⟨π t, ih, hπrun.2 t⟩
    have hentry : ∃ t₀, ∃ p : FKVPhase2 A, σ t₀ = Sum.inr p := by
      obtain ⟨t, _, ha⟩ := hσacc 0
      cases h : σ t with
      | inl S =>
        rw [h] at ha
        have hmem := htrack t; rw [h, ha] at hmem; simp at hmem
      | inr p => exact ⟨t, p, h⟩
    obtain ⟨t₀, p₀, hp₀⟩ := hentry
    have hstay : ∀ d, ∃ p : FKVPhase2 A, σ (t₀ + d) = Sum.inr p := by
      intro d
      induction d with
      | zero => exact ⟨p₀, hp₀⟩
      | succ d ih =>
        obtain ⟨p, hp⟩ := ih
        have hs := hσstep (t₀ + d)
        rw [hp] at hs
        cases hnext : σ (t₀ + d + 1) with
        | inl _ => rw [hnext] at hs; exact False.elim hs
        | inr p' =>
          exact ⟨p', rfl⟩
    choose ph hph using hstay
    have hrank_ex : ∀ d, ∃ r : Fin (2 * ((ph d).1.val + 1)), (ph d).2.1.1 (π (t₀ + d)) = some r := by
      intro d
      have ht := htrack (t₀ + d)
      rw [hph d] at ht
      exact Option.isSome_iff_exists.mp ht
    choose rk hrk using hrank_ex
    have hrk_anti : ∀ d, (rk (d + 1)).val ≤ (rk d).val := by
      intro d
      have hs := hσstep (t₀ + d)
      rw [show t₀ + d + 1 = t₀ + (d + 1) by omega, hph d, hph (d + 1)] at hs
      rcases hs with ⟨_, _, hmono, _⟩
      exact hmono (π (t₀ + d)) (π (t₀ + (d + 1))) (rk d) (rk (d + 1)) (hrk d)
        (by simpa [show t₀ + (d + 1) = t₀ + d + 1 by omega] using hπrun.2 (t₀ + d)) (hrk (d + 1))
    obtain ⟨d₁, hd₁⟩ := nat_antitone_eventually_const (fun d => (rk d).val) hrk_anti
    have hR_even : (rk d₁).val % 2 = 0 := by
      by_contra hodd
      have hmod1 : (rk d₁).val % 2 = 1 := by omega
      obtain ⟨t, ht, hacc_t⟩ := hπacc (t₀ + d₁)
      have hd_ge : d₁ ≤ t - t₀ := by omega
      have ht_eq : t₀ + (t - t₀) = t := by omega
      have hrk_eq : (rk (t - t₀)).val = (rk d₁).val := hd₁ (t - t₀) hd_ge
      have hbad := (ph (t - t₀)).2.2.2.1 (π (t₀ + (t - t₀))) (rk (t - t₀)) (hrk (t - t₀)) (by omega)
      rw [ht_eq] at hbad
      rw [hbad] at hacc_t
      exact Bool.false_ne_true hacc_t
    obtain ⟨t₂, ht₂, ha₂⟩ := hσacc (t₀ + d₁)
    set d₂ := t₂ - t₀
    have hd₂_ge : d₁ ≤ d₂ := by omega
    have ht₂_eq : t₀ + d₂ = t₂ := by omega
    have hO₂ : (ph d₂).2.1.2 = ∅ := by
      have h := hph d₂
      rw [ht₂_eq] at h
      rw [h] at ha₂
      exact ha₂
    have htrap : ∀ s, π (t₀ + (d₂ + 1 + s)) ∈ (ph (d₂ + 1 + s)).2.1.2 := by
      intro s
      induction s with
      | zero =>
        have hs := hσstep (t₀ + d₂)
        rw [hph d₂, show t₀ + d₂ + 1 = t₀ + (d₂ + 1) by omega, hph (d₂ + 1)] at hs
        rcases hs with ⟨_, _, _, hbp⟩
        simp only [hO₂, ↓reduceIte] at hbp
        exact (hbp (π (t₀ + (d₂ + 1)))).mpr
          ⟨rk (d₂ + 1), hrk (d₂ + 1), by rw [hd₁ (d₂ + 1) (by omega)]; exact hR_even⟩
      | succ s ih =>
        have hne_prev : (ph (d₂ + 1 + s)).2.1.2 ≠ ∅ :=
          Finset.nonempty_iff_ne_empty.mp ⟨_, ih⟩
        have hs := hσstep (t₀ + (d₂ + 1 + s))
        rw [hph (d₂ + 1 + s),
          show t₀ + (d₂ + 1 + s) + 1 = t₀ + (d₂ + 1 + (s + 1)) by omega,
          hph (d₂ + 1 + (s + 1))] at hs
        rcases hs with ⟨_, _, _, hbp⟩
        simp only [hne_prev, ↓reduceIte] at hbp
        refine (hbp (π (t₀ + (d₂ + 1 + (s + 1))))).mpr ⟨⟨π (t₀ + (d₂ + 1 + s)), ih, ?_⟩,
          rk (d₂ + 1 + (s + 1)), hrk (d₂ + 1 + (s + 1)),
          by rw [hd₁ (d₂ + 1 + (s + 1)) (by omega)]; exact hR_even⟩
        simpa [show t₀ + (d₂ + 1 + (s + 1)) = t₀ + (d₂ + 1 + s) + 1 by omega] using
          hπrun.2 (t₀ + (d₂ + 1 + s))
    obtain ⟨t₃, ht₃, ha₃⟩ := hσacc (t₀ + (d₂ + 1))
    set s₃ := t₃ - (t₀ + (d₂ + 1))
    have ht₃_eq : t₀ + (d₂ + 1 + s₃) = t₃ := by omega
    have hO₃ : (ph (d₂ + 1 + s₃)).2.1.2 = ∅ := by
      have h := hph (d₂ + 1 + s₃)
      rw [ht₃_eq] at h
      rw [h] at ha₃
      exact ha₃
    have hmem₃ := htrap s₃
    rw [hO₃] at hmem₃
    simp at hmem₃
  · -- **Completeness:** if `¬ A.Accepts w`, build an accepting run of `fkvComplement A`.
    intro hnotacc
    let S := fkvReach A w
    have hS_step : ∀ t q', q' ∈ S (t + 1) ↔ ∃ q ∈ S t, A.step q (w t) q' = true :=
      mem_fkvReach_succ A w
    by_cases hempty : ∃ T, S T = ∅
    · obtain ⟨T, hT⟩ := hempty
      have hzero : ∀ d, S (T + d) = ∅ := by
        intro d
        induction d with
        | zero => exact hT
        | succ d ih =>
          ext q'
          rw [show T + (d + 1) = (T + d) + 1 by omega, hS_step]
          simp [ih]
      refine ⟨fun t => Sum.inl (S t), rfl, fun t => hS_step t, fun k => ?_⟩
      refine ⟨T + k, by omega, hzero k⟩
    · push Not at hempty
      have hSne : ∀ t, (S t).Nonempty := hempty
      let G := fkvLayer A w
      have hG_even_step : ∀ i t,
          G (2 * i + 1) t = (G (2 * i) t).filter fun q => HasInfFrom A w (G (2 * i)) t q := by
        intro i t
        dsimp only [G]
        rw [fkvLayer]
        have hpar : (2 * i) % 2 = 0 := by omega
        simp only [hpar, ↓reduceIte]
      have hG_odd_step : ∀ i t,
          G (2 * i + 2) t = (G (2 * i + 1) t).filter fun q => CanReachAcc A w (G (2 * i + 1)) t q := by
        intro i t
        dsimp only [G]
        rw [fkvLayer]
        have hne0 : (2 * i + 1) % 2 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
      have hG_sub : ∀ k t, G (k + 1) t ⊆ G k t := by
        intro k t q hq
        dsimp only [G] at hq ⊢
        rw [fkvLayer] at hq
        split_ifs at hq <;> exact (Finset.mem_filter.mp hq).1
      have hG_antitone : ∀ {a b}, a ≤ b → ∀ t, G b t ⊆ G a t := by
        intro a b hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction d with
        | zero => intro t; exact Finset.Subset.refl _
        | succ d ih => intro t; exact (hG_sub (a + d) t).trans (ih (by omega) t)
      have hG_back : ∀ k t q', q' ∈ G k (t + 1) → ∃ q ∈ G k t, A.step q (w t) q' = true := by
        intro k
        induction k with
        | zero =>
          intro t q' hq'
          exact (hS_step t q').mp hq'
        | succ k ih =>
          intro t q' hq'
          dsimp only [G] at hq'
          rw [fkvLayer] at hq'
          split_ifs at hq' with hpar
          · obtain ⟨hq'k, f, hf0, hf⟩ := Finset.mem_filter.mp hq'
            obtain ⟨q, hqk, hstep⟩ := ih t q' hq'k
            refine ⟨q, ?_, hstep⟩
            dsimp only [G]; rw [fkvLayer]
            simp only [hpar, ↓reduceIte, Finset.mem_filter]
            refine ⟨hqk, fun d => match d with | 0 => q | d + 1 => f d, rfl, fun d => ?_⟩
            cases d with
            | zero => exact ⟨hqk, by simpa [hf0] using hstep⟩
            | succ d =>
              have hidx : t + (d + 1) = t + 1 + d := by omega
              rw [hidx]; exact hf d
          · obtain ⟨hq'k, d, f, hf0, hfH, hfStep, hfAcc⟩ := Finset.mem_filter.mp hq'
            obtain ⟨q, hqk, hstep⟩ := ih t q' hq'k
            refine ⟨q, ?_, hstep⟩
            dsimp only [G]; rw [fkvLayer]
            simp only [hpar, ↓reduceIte, Finset.mem_filter]
            refine ⟨hqk, d + 1, fun s => match s with | 0 => q | s + 1 => f s, rfl, ?_, ?_, hfAcc⟩
            · intro s hs
              cases s with
              | zero => simpa using hqk
              | succ s =>
                have hidx : t + (s + 1) = t + 1 + s := by omega
                rw [hidx]; exact hfH s (by omega)
            · intro s hs
              cases s with
              | zero => simpa [hf0] using hstep
              | succ s =>
                have hidx : t + (s + 1) = t + 1 + s := by omega
                rw [hidx]; exact hfStep s (by omega)
      have hS_prefix : ∀ t q, q ∈ S t →
          ∃ p : ℕ → Fin A.states, A.start (p 0) = true ∧ p t = q ∧
            ∀ s < t, A.step (p s) (w s) (p (s + 1)) = true := by
        intro t
        induction t with
        | zero =>
          intro q hq
          exact ⟨fun _ => q, (Finset.mem_filter.mp hq).2, rfl, fun s hs => by omega⟩
        | succ t ih =>
          intro q' hq'
          obtain ⟨q, hq, hstep⟩ := (hS_step t q').mp hq'
          obtain ⟨p, hp0, hpt, hpstep⟩ := ih q hq
          refine ⟨fun s => if s ≤ t then p s else q', by simpa using hp0, by simp, fun s hs => ?_⟩
          by_cases hst : s < t
          · have hs1 : s + 1 ≤ t := by omega
            have hs0 : s ≤ t := by omega
            simp only [hs0, hs1, ↓reduceIte]
            exact hpstep s hst
          · have hseq : s = t := by omega
            subst hseq
            simp only [le_refl, ↓reduceIte, show ¬ s + 1 ≤ s by omega]
            simpa [hpt] using hstep
      have hG_odd_fwd : ∀ i t q, q ∈ G (2 * i + 1) t →
          ∃ q' ∈ G (2 * i + 1) (t + 1), A.step q (w t) q' = true := by
        intro i t q hq
        rw [hG_even_step] at hq
        obtain ⟨_, f, hf0, hf⟩ := Finset.mem_filter.mp hq
        refine ⟨f 1, ?_, by simpa [hf0] using (hf 0).2⟩
        rw [hG_even_step, Finset.mem_filter]
        refine ⟨(hf 1).1, fun d => f (d + 1), rfl, fun d => ?_⟩
        have hidx : t + 1 + d = t + (d + 1) := by omega
        rw [hidx]; exact hf (d + 1)
      have hL_odd_fwd : ∀ i t q, q ∈ G (2 * i + 1) t → q ∉ G (2 * i + 2) t →
          ∃ q' ∈ G (2 * i + 1) (t + 1), q' ∉ G (2 * i + 2) (t + 1) ∧ A.step q (w t) q' = true := by
        intro i t q hq hnot
        obtain ⟨q', hq', hstep⟩ := hG_odd_fwd i t q hq
        refine ⟨q', hq', fun hbad => hnot ?_, hstep⟩
        rw [hG_odd_step, Finset.mem_filter] at hbad ⊢
        obtain ⟨_, d, f, hf0, hfH, hfStep, hfAcc⟩ := hbad
        refine ⟨hq, d + 1, fun s => match s with | 0 => q | s + 1 => f s, rfl, ?_, ?_, hfAcc⟩
        · intro s hs
          cases s with
          | zero => simpa using hq
          | succ s =>
            have hidx : t + (s + 1) = t + 1 + s := by omega
            rw [hidx]; exact hfH s (by omega)
        · intro s hs
          cases s with
          | zero => simpa [hf0] using hstep
          | succ s =>
            have hidx : t + (s + 1) = t + 1 + s := by omega
            rw [hidx]; exact hfStep s (by omega)
      have hL_odd_nonempty : ∀ i t₀ q₀, q₀ ∈ G (2 * i + 1) t₀ →
          ∃ t₁ q₁, q₁ ∈ G (2 * i + 1) t₁ ∧ q₁ ∉ G (2 * i + 2) t₁ := by
        intro i t₀ q₀ hq₀
        by_contra hnone
        push Not at hnone
        have hreach : ∀ t q, q ∈ G (2 * i + 1) t →
            ∃ d ≥ 1, ∃ p : ℕ → Fin A.states, p 0 = q ∧
              (∀ s ≤ d, p s ∈ G (2 * i + 1) (t + s)) ∧
              (∀ s < d, A.step (p s) (w (t + s)) (p (s + 1)) = true) ∧
              A.accept (p d) = true := by
          intro t q hq
          obtain ⟨q₁, hq₁, hstep1⟩ := hG_odd_fwd i t q hq
          have hq₁2 := hnone (t + 1) q₁ hq₁
          rw [hG_odd_step, Finset.mem_filter] at hq₁2
          obtain ⟨_, d, f, hf0, hfH, hfStep, hfAcc⟩ := hq₁2
          refine ⟨d + 1, by omega, fun s => match s with | 0 => q | s + 1 => f s, rfl, ?_, ?_, hfAcc⟩
          · intro s hs
            cases s with
            | zero => simpa using hq
            | succ s =>
              have hidx : t + (s + 1) = t + 1 + s := by omega
              rw [hidx]; exact hfH s (by omega)
          · intro s hs
            cases s with
            | zero => simpa [hf0] using hstep1
            | succ s =>
              have hidx : t + (s + 1) = t + 1 + s := by omega
              rw [hidx]; exact hfStep s (by omega)
        let SegTy := Σ (t : ℕ) (q : Fin A.states), PLift (q ∈ G (2 * i + 1) t)
        let seg : ℕ → SegTy :=
          Nat.rec ⟨t₀, q₀, ⟨hq₀⟩⟩ fun _ cur =>
            let h := hreach cur.1 cur.2.1 cur.2.2.down
            let d := Classical.choose h
            let p := Classical.choose (Classical.choose_spec h).2
            have hp := Classical.choose_spec (Classical.choose_spec h).2
            ⟨cur.1 + d, p d, ⟨hp.2.1 d le_rfl⟩⟩
        let segT (k : ℕ) : ℕ := (seg k).1
        let segQ (k : ℕ) : Fin A.states := (seg k).2.1
        have hsegT0 : segT 0 = t₀ := rfl
        have hsegQ0 : segQ 0 = q₀ := rfl
        have hseg_strict : ∀ k, segT k < segT (k + 1) := by
          intro k
          have hd := (Classical.choose_spec (hreach (seg k).1 (seg k).2.1 (seg k).2.2.down)).1
          change (seg k).1 < (seg k).1 + Classical.choose (hreach (seg k).1 (seg k).2.1 (seg k).2.2.down)
          omega
        have hseg_acc : ∀ k, A.accept (segQ (k + 1)) = true := by
          intro k
          exact (Classical.choose_spec (Classical.choose_spec
            (hreach (seg k).1 (seg k).2.1 (seg k).2.2.down)).2).2.2.2
        have hseg_mono : ∀ {a b}, a < b → segT a < segT b := by
          intro a b hab
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
          induction d with
          | zero => exact hseg_strict a
          | succ d ih => exact (ih (by omega)).trans (hseg_strict (a + d + 1))
        have hseg_grow : ∀ k, t₀ + k ≤ segT k := by
          intro k
          induction k with
          | zero => simp [hsegT0]
          | succ k ih => have := hseg_strict k; omega
        have hq₀S : q₀ ∈ S t₀ := hG_antitone (Nat.zero_le _) t₀ hq₀
        obtain ⟨pref, hpref0, hpreft₀, hprefStep⟩ := hS_prefix t₀ q₀ hq₀S
        have hseg_le : ∀ t ≥ t₀, ∃ k, segT k ≤ t ∧ t < segT (k + 1) := by
          intro t ht
          have hfin : ∃ k, t < segT k := ⟨t - t₀ + 1, by have := hseg_grow (t - t₀ + 1); omega⟩
          let k₁ := Nat.find hfin
          have hk₁_gt : t < segT k₁ := Nat.find_spec hfin
          have hk₁_pos : 0 < k₁ := by
            by_contra h0
            have hk0 : k₁ = 0 := by omega
            rw [hk0, hsegT0] at hk₁_gt
            omega
          refine ⟨k₁ - 1, ?_, by simpa [Nat.sub_add_cancel hk₁_pos] using hk₁_gt⟩
          have hmin := Nat.find_min hfin (show k₁ - 1 < k₁ by omega)
          omega
        let runFn (t : ℕ) : Fin A.states :=
          if ht : t < t₀ then pref t
          else
            let hk := hseg_le t (by omega)
            let k := Classical.choose hk
            let h := hreach (seg k).1 (seg k).2.1 (seg k).2.2.down
            let p := Classical.choose (Classical.choose_spec h).2
            p (t - segT k)
        have hseg_uniq : ∀ t (ht : t ≥ t₀) k, segT k ≤ t → t < segT (k + 1) →
            Classical.choose (hseg_le t ht) = k := by
          intro t ht k hlo hhi
          set k' := Classical.choose (hseg_le t ht)
          have hk' : segT k' ≤ t ∧ t < segT (k' + 1) := Classical.choose_spec (hseg_le t ht)
          obtain ⟨hk'1, hk'2⟩ := hk'
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : segT (k' + 1) ≤ segT k := by
              by_cases he : k' + 1 = k
              · rw [he]
              · exact le_of_lt (hseg_mono (show k' + 1 < k by omega))
            omega
          · have hle : segT (k + 1) ≤ segT k' := by
              by_cases he : k + 1 = k'
              · rw [he]
              · exact le_of_lt (hseg_mono (show k + 1 < k' by omega))
            omega
        have hrun_at : ∀ t (ht : t ≥ t₀) k, segT k ≤ t → t < segT (k + 1) →
            runFn t = Classical.choose (Classical.choose_spec
              (hreach (seg k).1 (seg k).2.1 (seg k).2.2.down)).2 (t - segT k) := by
          intro t ht k hlo hhi
          simp only [runFn, show ¬ t < t₀ by omega, ↓reduceDIte]
          have hkeq : Classical.choose (hseg_le t ht) = k := hseg_uniq t ht k hlo hhi
          rw [hkeq]
        have hrun_segT : ∀ k, runFn (segT k) = segQ k := by
          intro k
          have hge : t₀ ≤ segT k := by have := hseg_grow k; omega
          rw [hrun_at (segT k) hge k le_rfl (hseg_strict k), Nat.sub_self]
          exact (Classical.choose_spec (Classical.choose_spec
            (hreach (seg k).1 (seg k).2.1 (seg k).2.2.down)).2).1
        have hrun_valid : A.IsRun w runFn := by
          constructor
          · by_cases ht₀ : t₀ = 0
            · subst ht₀
              rw [← hsegT0, hrun_segT 0, hsegQ0]
              simpa [hpreft₀] using hpref0
            · simp only [runFn, show 0 < t₀ by omega, ↓reduceDIte]
              exact hpref0
          · intro t
            by_cases ht : t + 1 < t₀
            · simp only [runFn, ht, show t < t₀ by omega, ↓reduceDIte]
              exact hprefStep t (by omega)
            · by_cases hteq : t + 1 = t₀
              · rw [hteq, ← hsegT0, hrun_segT 0, hsegQ0]
                simp only [runFn, show t < t₀ by omega, ↓reduceDIte]
                have h := hprefStep t (by omega)
                rw [hteq, hpreft₀] at h
                exact h
              · have hge : t₀ ≤ t := by omega
                have hge1 : t₀ ≤ t + 1 := by omega
                set k := Classical.choose (hseg_le t hge)
                have hk := Classical.choose_spec (hseg_le t hge)
                have hk_lo : segT k ≤ t := hk.1
                have hk_hi : t < segT (k + 1) := hk.2
                have hcur := hrun_at t hge k hk_lo hk_hi
                have hp := Classical.choose_spec (Classical.choose_spec
                  (hreach (seg k).1 (seg k).2.1 (seg k).2.2.down)).2
                have hd_eq : segT (k + 1) = segT k + Classical.choose
                    (hreach (seg k).1 (seg k).2.1 (seg k).2.2.down) := rfl
                have hstep_p := hp.2.2.1 (t - segT k) (by omega)
                have hidx_t : (seg k).1 + (t - segT k) = t := by change segT k + (t - segT k) = t; omega
                rw [hidx_t] at hstep_p
                rw [hcur]
                by_cases hlt1 : t + 1 < segT (k + 1)
                · rw [hrun_at (t + 1) hge1 k (by omega) hlt1,
                    show t + 1 - segT k = t - segT k + 1 by omega]
                  exact hstep_p
                · have hteq1 : t + 1 = segT (k + 1) := by omega
                  rw [hteq1, hrun_segT (k + 1)]
                  have hval : t - segT k + 1 =
                      Classical.choose (hreach (seg k).1 (seg k).2.1 (seg k).2.2.down) := by omega
                  rw [hval] at hstep_p
                  exact hstep_p
        have hrun_acc : InfOften (fun t => A.accept (runFn t) = true) := by
          intro N
          refine ⟨segT (N + 1), by have := hseg_grow (N + 1); omega, ?_⟩
          dsimp only
          rw [hrun_segT (N + 1)]
          exact hseg_acc N
        exact hnotacc ⟨runFn, hrun_valid, hrun_acc⟩
      have hL_odd_persists : ∀ i, (G (2 * i + 1) 0).Nonempty →
          ∃ t₁, ∀ t ≥ t₁, ∃ q, q ∈ G (2 * i + 1) t ∧ q ∉ G (2 * i + 2) t := by
        intro i ⟨q₀, hq₀⟩
        obtain ⟨t₁, q₁, hq₁, hnot₁⟩ := hL_odd_nonempty i 0 q₀ hq₀
        have hstep_d : ∀ d, ∃ q, q ∈ G (2 * i + 1) (t₁ + d) ∧ q ∉ G (2 * i + 2) (t₁ + d) := by
          intro d
          induction d with
          | zero => exact ⟨q₁, hq₁, hnot₁⟩
          | succ d ih =>
            obtain ⟨q, hq, hnot⟩ := ih
            obtain ⟨q', hq', hnot', _⟩ := hL_odd_fwd i (t₁ + d) q hq hnot
            exact ⟨q', hq', hnot'⟩
        refine ⟨t₁, fun t ht => ?_⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
        exact hstep_d d
      have hG_top_empty : G (2 * A.states + 1) 0 = ∅ := by
        by_contra hne_top
        have hne_i : ∀ i : Fin (A.states + 1), (G (2 * i.val + 1) 0).Nonempty := by
          intro i
          obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne_top
          exact ⟨q, hG_antitone (by omega) 0 hq⟩
        choose ti hti using fun i : Fin (A.states + 1) => hL_odd_persists i.val (hne_i i)
        let T := Finset.univ.sup ti
        choose qi hqi1 hqi2 using fun i : Fin (A.states + 1) =>
          hti i T (Finset.le_sup (Finset.mem_univ i))
        have hinj : Function.Injective qi := by
          intro i₁ i₂ heq
          by_contra hne_ij
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hgt
          · have hmem := hG_antitone (show 2 * i₁.val + 2 ≤ 2 * i₂.val + 1 by omega) T (hqi1 i₂)
            rw [← heq] at hmem
            exact hqi2 i₁ hmem
          · have hmem := hG_antitone (show 2 * i₂.val + 2 ≤ 2 * i₁.val + 1 by omega) T (hqi1 i₁)
            rw [heq] at hmem
            exact hqi2 i₂ hmem
        have hcard := Fintype.card_le_of_injective qi hinj
        simp only [Fintype.card_fin] at hcard
        omega
      have hG1_ne : (G 1 0).Nonempty := by
        obtain ⟨f, hf⟩ := exists_infPath_of_backward_closed A w (G 0) (hG_back 0) hSne
        refine ⟨f 0, ?_⟩
        rw [hG_even_step 0 0, Finset.mem_filter]
        exact ⟨(hf 0).1, f, rfl, fun d => by simpa using hf d⟩
      have hexM : ∃ k, G (2 * (k + 1) + 1) 0 = ∅ := by
        have hn_pos : 0 < A.states := by
          obtain ⟨q, _⟩ := hG1_ne; exact Nat.pos_of_ne_zero (fun h => by rw [h] at q; exact Fin.elim0 q)
        refine ⟨A.states - 1, ?_⟩
        simpa [Nat.sub_add_cancel hn_pos] using hG_top_empty
      let m0 := Nat.find hexM
      have hm0_empty : G (2 * (m0 + 1) + 1) 0 = ∅ := Nat.find_spec hexM
      have hm0_lt : m0 < A.states := by
        by_contra hge
        have hn_pos : 0 < A.states := by
          obtain ⟨q, _⟩ := hG1_ne; exact Nat.pos_of_ne_zero (fun h => by rw [h] at q; exact Fin.elim0 q)
        have hle := Nat.find_min' hexM (show G (2 * ((A.states - 1) + 1) + 1) 0 = ∅ by
          simpa [Nat.sub_add_cancel hn_pos] using hG_top_empty)
        omega
      let mFin : Fin A.states := ⟨m0, hm0_lt⟩
      have hG_top_ev : ∃ T_end, ∀ t ≥ T_end, G (2 * (m0 + 1)) t = ∅ := by
        by_contra hno
        push Not at hno
        have hback_d : ∀ d t, (G (2 * (m0 + 1)) (t + d)).Nonempty → (G (2 * (m0 + 1)) t).Nonempty := by
          intro d
          induction d with
          | zero => intro t h; simpa using h
          | succ d ih =>
            intro t ⟨q', hq'⟩
            obtain ⟨q, hq, _⟩ := hG_back (2 * (m0 + 1)) (t + d) q' hq'
            exact ih t ⟨q, hq⟩
        have hall : ∀ t, (G (2 * (m0 + 1)) t).Nonempty := by
          intro t
          obtain ⟨t', ht', hne'⟩ := hno t
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht'
          exact hback_d d t hne'
        obtain ⟨f, hf⟩ := exists_infPath_of_backward_closed A w (G (2 * (m0 + 1)))
          (hG_back (2 * (m0 + 1))) hall
        have hmem : f 0 ∈ G (2 * (m0 + 1) + 1) 0 := by
          rw [hG_even_step, Finset.mem_filter]
          exact ⟨(hf 0).1, f, rfl, fun d => by simpa using hf d⟩
        rw [hm0_empty] at hmem
        simp at hmem
      obtain ⟨T_end, hT_end⟩ := hG_top_ev
      have hG_j_ne : ∀ j : Fin (m0 + 1), (G (2 * j.val + 1) 0).Nonempty := by
        intro j
        cases hj : j.val with
        | zero => exact hG1_ne
        | succ k =>
          have hmin := Nat.find_min hexM (show k < m0 by omega)
          exact Finset.nonempty_iff_ne_empty.mpr hmin
      choose tj htj using fun j : Fin (m0 + 1) => hL_odd_persists j.val (hG_j_ne j)
      let T₀ : ℕ := max (max T_end 1) (Finset.univ.sup tj)
      have hrank_exists : ∀ t ≥ T₀, ∀ q ∈ S t, ∃ k, q ∉ G (k + 1) t := by
        intro t ht q _
        refine ⟨2 * m0 + 1, ?_⟩
        have he := hT_end t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht)
        rw [show 2 * m0 + 1 + 1 = 2 * (m0 + 1) by omega, he]; simp
      let rankVal (t : ℕ) (ht : t ≥ T₀) (q : Fin A.states) (hq : q ∈ S t) : ℕ :=
        Nat.find (hrank_exists t ht q hq)
      have hrank_lt : ∀ t ht q hq, rankVal t ht q hq < 2 * (m0 + 1) := by
        intro t ht q hq
        have hle : rankVal t ht q hq ≤ 2 * m0 + 1 := Nat.find_min' (hrank_exists t ht q hq) (m := 2 * m0 + 1) (by
          have he := hT_end t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht)
          rw [show 2 * m0 + 1 + 1 = 2 * (m0 + 1) by omega, he]; simp)
        omega
      have hrank_mem : ∀ t ht q hq, q ∈ G (rankVal t ht q hq) t := by
        intro t ht q hq
        cases hr : rankVal t ht q hq with
        | zero => exact hq
        | succ k =>
          have hklt : k < Nat.find (hrank_exists t ht q hq) := by
            change k < rankVal t ht q hq; omega
          have hmin := Nat.find_min (hrank_exists t ht q hq) hklt
          push Not at hmin; exact hmin
      have hrank_not_mem : ∀ t ht q hq, q ∉ G (rankVal t ht q hq + 1) t := fun t ht q hq =>
        Nat.find_spec (hrank_exists t ht q hq)
      have hrank_eq_of : ∀ t ht q hq k, q ∈ G k t → q ∉ G (k + 1) t → rankVal t ht q hq = k := by
        intro t ht q hq k hmem hnot
        have hle : rankVal t ht q hq ≤ k := Nat.find_min' (hrank_exists t ht q hq) hnot
        have hge : k ≤ rankVal t ht q hq := by
          by_contra hlt
          have h1 : rankVal t ht q hq + 1 ≤ k := by omega
          exact hrank_not_mem t ht q hq (hG_antitone h1 t hmem)
        omega
      have hrank_mono : ∀ t (ht : t ≥ T₀) q hq q' hq', A.step q (w t) q' = true →
          rankVal (t + 1) (by omega) q' hq' ≤ rankVal t ht q hq := by
        intro t ht q hq q' hq' hstep
        set k := rankVal t ht q hq
        have hnot : q ∉ G (k + 1) t := hrank_not_mem t ht q hq
        have hnot' : q' ∉ G (k + 1) (t + 1) := by
          intro hmem'
          apply hnot
          have hmem_k : q ∈ G k t := hrank_mem t ht q hq
          dsimp only [G] at hmem' ⊢
          rw [fkvLayer] at hmem' ⊢
          split_ifs at hmem' ⊢ with hpar
          · obtain ⟨_, f, hf0, hf⟩ := Finset.mem_filter.mp hmem'
            rw [Finset.mem_filter]
            refine ⟨hmem_k, fun d => match d with | 0 => q | d + 1 => f d, rfl, fun d => ?_⟩
            cases d with
            | zero => exact ⟨hmem_k, by simpa [hf0] using hstep⟩
            | succ d =>
              have hidx : t + (d + 1) = t + 1 + d := by omega
              rw [hidx]; exact hf d
          · obtain ⟨_, d, f, hf0, hfH, hfStep, hfAcc⟩ := Finset.mem_filter.mp hmem'
            rw [Finset.mem_filter]
            refine ⟨hmem_k, d + 1, fun s => match s with | 0 => q | s + 1 => f s, rfl, ?_, ?_, hfAcc⟩
            · intro s hs
              cases s with
              | zero => simpa using hmem_k
              | succ s =>
                have hidx : t + (s + 1) = t + 1 + s := by omega
                rw [hidx]; exact hfH s (by omega)
            · intro s hs
              cases s with
              | zero => simpa [hf0] using hstep
              | succ s =>
                have hidx : t + (s + 1) = t + 1 + s := by omega
                rw [hidx]; exact hfStep s (by omega)
        exact Nat.find_min' (hrank_exists (t + 1) (by omega) q' hq') hnot'
      let gFn (t : ℕ) (ht : t ≥ T₀) : Fin A.states → Option (Fin (2 * (m0 + 1))) :=
        fun q => if hq : q ∈ S t then some ⟨rankVal t ht q hq, hrank_lt t ht q hq⟩ else none
      let isEven (d : ℕ) (q' : Fin A.states) : Prop :=
        ∃ r', gFn (T₀ + d) (by omega) q' = some r' ∧ r'.val % 2 = 0
      let bp : ℕ → Finset (Fin A.states) := fkvBreakpoint A w T₀ isEven
      have hphase2_ok : ∀ d,
          (∀ j : Fin (m0 + 1), ∃ q : Fin A.states,
            gFn (T₀ + d) (by omega) q = some ⟨2 * j.val + 1, by omega⟩) ∧
          (∀ q r, gFn (T₀ + d) (by omega) q = some r → r.val % 2 = 1 → A.accept q = false) ∧
          (∀ q ∈ bp d, ∃ r, gFn (T₀ + d) (by omega) q = some r ∧ r.val % 2 = 0) := by
        intro d
        refine ⟨?_, ?_, ?_⟩
        · intro j
          have htge : tj j ≤ T₀ + d :=
            (Finset.le_sup (Finset.mem_univ j)).trans
              ((le_max_right (max T_end 1) (Finset.univ.sup tj)).trans (Nat.le_add_right T₀ d))
          obtain ⟨q, hq1, hq2⟩ := htj j (T₀ + d) htge
          have hqS : q ∈ S (T₀ + d) := hG_antitone (Nat.zero_le _) (T₀ + d) hq1
          refine ⟨q, ?_⟩
          simp only [gFn, hqS, ↓reduceDIte]
          congr 1; ext
          exact hrank_eq_of (T₀ + d) (by omega) q hqS (2 * j.val + 1) hq1 hq2
        · intro q r hgr hodd
          by_cases hqS : q ∈ S (T₀ + d)
          · simp only [gFn, hqS, ↓reduceDIte] at hgr
            injection hgr with hr
            have hmem := hrank_mem (T₀ + d) (by omega) q hqS
            have hnot := hrank_not_mem (T₀ + d) (by omega) q hqS
            have hrval : rankVal (T₀ + d) (by omega) q hqS = r.val := congrArg Fin.val hr
            have hval : rankVal (T₀ + d) (by omega) q hqS = 2 * (r.val / 2) + 1 := by omega
            rw [hval] at hmem hnot
            cases ha : A.accept q
            · rfl
            · exfalso; apply hnot
              rw [show 2 * (r.val / 2) + 1 + 1 = 2 * (r.val / 2) + 2 by omega, hG_odd_step, Finset.mem_filter]
              refine ⟨hmem, 0, fun _ => q, rfl, ?_, fun s hs => by omega, ha⟩
              intro s hs
              have hs0 : s = 0 := by omega
              subst hs0; simpa using hmem
          · simp only [gFn, hqS, ↓reduceDIte] at hgr; cases hgr
        · intro q hq
          cases d with
          | zero => simp [bp, fkvBreakpoint] at hq
          | succ d =>
            dsimp only [bp] at hq
            rw [fkvBreakpoint] at hq
            by_cases h0 : fkvBreakpoint A w T₀ isEven d = ∅
            · simp only [h0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hq
              exact hq
            · simp only [h0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hq
              exact hq.2
      have hbp_inf : InfOften (fun d => bp d = ∅) := by
        intro D
        by_contra hno
        push Not at hno
        have hbp_ne : ∀ s, (bp (D + s)).Nonempty := fun s => hno (D + s) (by omega)
        have hbp_back : ∀ s q', q' ∈ bp (D + (s + 1)) →
            ∃ q ∈ bp (D + s), A.step q (w (T₀ + D + s)) q' = true := by
          intro s q' hq'
          have hne_prev : bp (D + s) ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (hno (D + s) (by omega))
          rw [show D + (s + 1) = (D + s) + 1 by omega] at hq'
          dsimp only [bp] at hq' hne_prev ⊢
          rw [fkvBreakpoint] at hq'
          simp only [hne_prev, ↓reduceIte, Finset.mem_filter] at hq'
          simpa [show T₀ + (D + s) = T₀ + D + s by omega] using hq'.2.1
        obtain ⟨f, hf⟩ := exists_infPath_of_backward_closed A (fun s => w (T₀ + D + s))
          (fun s => bp (D + s)) hbp_back hbp_ne
        have hfrk : ∀ s, ∃ r : Fin (2 * (m0 + 1)),
            gFn (T₀ + (D + s)) (by omega) (f s) = some r ∧ r.val % 2 = 0 := fun s =>
          (hphase2_ok (D + s)).2.2 (f s) (hf s).1
        choose rk hrk hrk_ev using hfrk
        have hfS : ∀ s, f s ∈ S (T₀ + (D + s)) := by
          intro s
          have h := hrk s
          by_cases hs : f s ∈ S (T₀ + (D + s))
          · exact hs
          · simp only [gFn, hs, ↓reduceDIte] at h; cases h
        have hrk_val : ∀ s, (rk s).val = rankVal (T₀ + (D + s)) (by omega) (f s) (hfS s) := by
          intro s
          have h := hrk s
          simp only [gFn, hfS s, ↓reduceDIte] at h
          injection h with hr
          have := congrArg Fin.val hr; exact this.symm
        have hrk_anti : ∀ s, (rk (s + 1)).val ≤ (rk s).val := by
          intro s
          rw [hrk_val s, hrk_val (s + 1)]
          have hst : A.step (f s) (w (T₀ + (D + s))) (f (s + 1)) = true := by
            simpa [show T₀ + (D + s) = T₀ + D + s by omega] using (hf s).2
          simpa [show T₀ + (D + (s + 1)) = T₀ + (D + s) + 1 by omega] using
            hrank_mono (T₀ + (D + s)) (by omega) (f s) (hfS s) (f (s + 1))
              (by simpa [show T₀ + (D + s) + 1 = T₀ + (D + (s + 1)) by omega] using hfS (s + 1)) hst
        obtain ⟨s₀, hs₀⟩ := nat_antitone_eventually_const (fun s => (rk s).val) hrk_anti
        set R := (rk s₀).val
        have hR_ev : R % 2 = 0 := hrk_ev s₀
        have hinf_in_GR : HasInfFrom A w (G R) (T₀ + (D + s₀)) (f s₀) := by
          refine ⟨fun u => f (s₀ + u), rfl, fun u => ?_⟩
          have heq_r : rankVal (T₀ + (D + (s₀ + u))) (by omega) (f (s₀ + u)) (hfS (s₀ + u)) = R := by
            rw [← hrk_val (s₀ + u)]
            exact hs₀ (s₀ + u) (by omega)
          have hmem_u := hrank_mem (T₀ + (D + (s₀ + u))) (by omega) (f (s₀ + u)) (hfS (s₀ + u))
          rw [heq_r] at hmem_u
          refine ⟨by simpa [show T₀ + (D + s₀) + u = T₀ + (D + (s₀ + u)) by omega] using hmem_u, ?_⟩
          simpa [show T₀ + (D + s₀) + u = T₀ + D + (s₀ + u) by omega,
            show s₀ + (u + 1) = s₀ + u + 1 by omega] using (hf (s₀ + u)).2
        have hmem_next : f s₀ ∈ G (R + 1) (T₀ + (D + s₀)) := by
          dsimp only [G]; rw [fkvLayer]
          simp only [hR_ev, ↓reduceIte, Finset.mem_filter]
          have hmem0 := hrank_mem (T₀ + (D + s₀)) (by omega) (f s₀) (hfS s₀)
          rw [← hrk_val s₀] at hmem0
          exact ⟨hmem0, hinf_in_GR⟩
        have hnot_next := hrank_not_mem (T₀ + (D + s₀)) (by omega) (f s₀) (hfS s₀)
        rw [← hrk_val s₀] at hnot_next
        exact hnot_next hmem_next
      let σ (t : ℕ) : FKVState A :=
        if ht : t < T₀ then Sum.inl (S t)
        else Sum.inr ⟨mFin, ⟨(gFn t (by omega), bp (t - T₀)), by
          have h := hphase2_ok (t - T₀)
          simpa [show T₀ + (t - T₀) = t by omega] using h⟩⟩
      have hT₀_pos : 0 < T₀ := lt_of_lt_of_le (by omega) (le_trans (le_max_right T_end 1) (le_max_left _ _))
      refine ⟨σ, ?_, ?_, ?_⟩
      · simp [σ, hT₀_pos, S, fkvReach]
      · intro t
        by_cases ht1 : t + 1 < T₀
        · simp only [σ, ht1, show t < T₀ by omega, ↓reduceDIte, fkvStepPred]
          exact hS_step t
        · by_cases ht : t < T₀
          · have hteq : t + 1 = T₀ := by omega
            simp only [σ, ht, ht1, ↓reduceDIte, fkvStepPred]
            refine ⟨fun q' => ?_, by simp [hteq, bp, fkvBreakpoint]⟩
            simp only [gFn, Option.isSome_iff_exists]
            constructor
            · rintro ⟨r', hr'⟩
              by_cases hq' : q' ∈ S (t + 1)
              · exact (hS_step t q').mp hq'
              · simp only [hq', ↓reduceDIte] at hr'; cases hr'
            · intro h
              have hq' : q' ∈ S (t + 1) := (hS_step t q').mpr h
              simp [hq']
          · simp only [σ, ht, ht1, ↓reduceDIte, fkvStepPred]
            refine ⟨trivial, ?_, ?_, ?_⟩
            · intro q'
              simp only [gFn, Option.isSome_iff_exists]
              constructor
              · rintro ⟨r', hr'⟩
                by_cases hq' : q' ∈ S (t + 1)
                · obtain ⟨q, hq, hstep⟩ := (hS_step t q').mp hq'
                  exact ⟨q, ⟨⟨⟨rankVal t (by omega) q hq, hrank_lt t (by omega) q hq⟩,
                    by simp only [hq, ↓reduceDIte]⟩, hstep⟩⟩
                · simp only [hq', ↓reduceDIte] at hr'; cases hr'
              · rintro ⟨q, ⟨r, hr⟩, hstep⟩
                by_cases hq : q ∈ S t
                · have hq' : q' ∈ S (t + 1) := (hS_step t q').mpr ⟨q, hq, hstep⟩
                  simp [hq']
                · simp only [hq, ↓reduceDIte] at hr; cases hr
            · intro q q' r r' hr hstep hr'
              by_cases hq : q ∈ S t
              · by_cases hq' : q' ∈ S (t + 1)
                · simp only [gFn, hq, hq', ↓reduceDIte] at hr hr'
                  injection hr with h1; injection hr' with h2
                  rw [← h1, ← h2]
                  exact hrank_mono t (by omega) q hq q' hq' hstep
                · simp only [gFn, hq', ↓reduceDIte] at hr'; cases hr'
              · simp only [gFn, hq, ↓reduceDIte] at hr; cases hr
            · set d := t - T₀
              have hd1 : t + 1 - T₀ = d + 1 := by omega
              have htd : T₀ + d = t := by omega
              have htd1 : T₀ + (d + 1) = t + 1 := by omega
              have hgFn_congr : ∀ t₁ t₂ (heq : t₁ = t₂) (h1 : t₁ ≥ T₀) (h2 : t₂ ≥ T₀),
                  gFn t₁ h1 = gFn t₂ h2 := by
                rintro _ _ rfl _ _; rfl
              rw [hd1]
              by_cases hbp0 : bp d = ∅
              · simp only [hbp0, ↓reduceIte]
                intro q'
                dsimp only [bp] at hbp0 ⊢
                rw [fkvBreakpoint]
                simp only [hbp0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, isEven]
                rw [hgFn_congr (T₀ + (d + 1)) (t + 1) htd1 (by omega) (by omega)]
              · simp only [hbp0, ↓reduceIte]
                intro q'
                dsimp only [bp] at hbp0 ⊢
                rw [fkvBreakpoint]
                simp only [hbp0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, isEven, htd]
                rw [hgFn_congr (T₀ + (d + 1)) (t + 1) htd1 (by omega) (by omega)]
      · intro k
        obtain ⟨d, hd, hbp0⟩ := hbp_inf k
        refine ⟨T₀ + d, by omega, ?_⟩
        simp only [σ, show ¬ T₀ + d < T₀ by omega, ↓reduceDIte, show T₀ + d - T₀ = d by omega]
        exact hbp0

/-- **Exact State-Count Bound for `fkvComplement A` (`fkvComplement_states_le`):**
`(fkvComplement A).states ≤ 2 ^ A.states + fkvPhase2StateCount A.states`. -/
theorem fkvComplement_states_le (A : NBW α) :
    (fkvComplement A).states ≤ 2 ^ A.states + fkvPhase2StateCount A.states := by
  classical
  have hstates : (fkvComplement A).states = Fintype.card (FKVState A) := by
    change @Fintype.card (FKVState A) (fkvStateFintype A) = Fintype.card (FKVState A)
    exact @Fintype.card_congr _ _ (fkvStateFintype A) _ (Equiv.refl _)
  rw [hstates, Fintype.card_sum, Fintype.card_finset, Fintype.card_fin]
  refine Nat.add_le_add_left ?_ _
  rw [Fintype.card_sigma]
  have hterm : ∀ m : Fin A.states,
      Fintype.card
        { p : (Fin A.states → Option (Fin (2 * (m.val + 1)))) × Finset (Fin A.states) //
          (∀ j : Fin (m.val + 1), ∃ q : Fin A.states, p.1 q = some ⟨2 * j.val + 1, by omega⟩) ∧
          (∀ q r, p.1 q = some r → r.val % 2 = 1 → A.accept q = false) ∧
          (∀ q ∈ p.2, ∃ r, p.1 q = some r ∧ r.val % 2 = 0) } ≤
      fkvPhase2ForM A.states (m.val + 1) := by
    intro m
    let n := A.states
    let M := m.val + 1
    let Raw :=
      { p : (Fin n → Option (Fin (2 * M))) × Finset (Fin n) //
        (∀ j : Fin M, ∃ q : Fin n, p.1 q = some ⟨2 * j.val + 1, by omega⟩) ∧
        (∀ q ∈ p.2, ∃ r, p.1 q = some r ∧ r.val % 2 = 0) }
    have hinj : Fintype.card
        { p : (Fin n → Option (Fin (2 * M))) × Finset (Fin n) //
          (∀ j : Fin M, ∃ q : Fin n, p.1 q = some ⟨2 * j.val + 1, by omega⟩) ∧
          (∀ q r, p.1 q = some r → r.val % 2 = 1 → A.accept q = false) ∧
          (∀ q ∈ p.2, ∃ r, p.1 q = some r ∧ r.val % 2 = 0) } ≤ Fintype.card Raw :=
      Fintype.card_le_of_injective
        (fun x => (⟨x.1, x.2.1, x.2.2.2⟩ : Raw))
        (fun a b hab => Subtype.ext (congrArg (fun y : Raw => y.1) hab))
    refine hinj.trans (le_of_eq ?_)
    let oddSet : Raw → Finset (Fin n) :=
      fun ⟨(g, _), _⟩ => Finset.univ.filter fun q => ∃ r, g q = some r ∧ r.val % 2 = 1
    have hfib : ∀ T : Finset (Fin n),
        Fintype.card { x : Raw // oddSet x = T } =
          surjCount T.card M * (2 * M + 1) ^ (n - T.card) := by
      intro T
      let eT : { q : Fin n // q ∈ T } ≃ Fin T.card := Fintype.equivFinOfCardEq (by simp)
      let eTc : { q : Fin n // q ∉ T } ≃ Fin (n - T.card) :=
        Fintype.equivFinOfCardEq (by
          have hc : (Tᶜ : Finset (Fin n)).card = n - T.card := by
            rw [Finset.card_compl, Fintype.card_fin]
          simp)
      let NonOdd := Option (Fin M × Bool)
      have hcardNonOdd : Fintype.card NonOdd = 2 * M + 1 := by
        simp [NonOdd]; ring
      let Target := { h : Fin T.card → Fin M // Function.Surjective h } × (Fin (n - T.card) → NonOdd)
      have hcardTarget : Fintype.card Target = surjCount T.card M * (2 * M + 1) ^ (n - T.card) := by
        simp [Target, surjCount, hcardNonOdd]
      rw [← hcardTarget]
      refine Fintype.card_congr ?_
      refine
        { toFun := fun ⟨⟨(g, O), hsurj, hO⟩, hT⟩ =>
            (⟨fun i =>
                match g (eT.symm i).1 with
                | some r => ⟨r.val / 2, by have := r.isLt; omega⟩
                | none => ⟨0, by omega⟩,
              fun j => by
                obtain ⟨q, hq⟩ := hsurj j
                have hqT : q ∈ T := by
                  rw [← hT]; simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨⟨2 * j.val + 1, by omega⟩, hq, by dsimp only; omega⟩
                refine ⟨eT ⟨q, hqT⟩, ?_⟩
                ext
                have hq' : g (eT.symm (eT ⟨q, hqT⟩)).1 = some ⟨2 * j.val + 1, by omega⟩ := by
                  simpa using hq
                simp only [hq']; omega⟩,
             fun k =>
                match g (eTc.symm k).1 with
                | none => none
                | some r => some (⟨r.val / 2, by have := r.isLt; omega⟩, decide ((eTc.symm k).1 ∈ O)))
          invFun := fun ⟨⟨h, hh⟩, ev⟩ =>
            ⟨⟨(fun q =>
                if hq : q ∈ T then
                  some ⟨2 * (h (eT ⟨q, hq⟩)).val + 1, by have := (h (eT ⟨q, hq⟩)).isLt; omega⟩
                else
                  match ev (eTc ⟨q, hq⟩) with
                  | none => none
                  | some (j, _) => some ⟨2 * j.val, by have := j.isLt; omega⟩,
              Finset.univ.filter fun q =>
                if hq : q ∈ T then False
                else match ev (eTc ⟨q, hq⟩) with
                  | none => False
                  | some (_, b) => b = true),
             ⟨fun j => by
                obtain ⟨i, hi⟩ := hh j
                refine ⟨(eT.symm i).1, ?_⟩
                have hmem : (eT.symm i).1 ∈ T := (eT.symm i).2
                have hsub : (⟨(eT.symm i).1, hmem⟩ : { q : Fin n // q ∈ T }) = eT.symm i := rfl
                simp [hmem, hsub, hi],
              fun q hqO => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hqO
                by_cases hq : q ∈ T
                · simp [hq] at hqO
                · simp only [hq, ↓reduceDIte] at hqO ⊢
                  cases hev : ev (eTc ⟨q, hq⟩) with
                  | none => rw [hev] at hqO; exact False.elim hqO
                  | some jb =>
                    rcases jb with ⟨j, b⟩
                    exact ⟨⟨2 * j.val, by have := j.isLt; omega⟩, rfl, by simp⟩⟩⟩,
             by
              ext q
              simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hq : q ∈ T
              · simp only [hq, ↓reduceDIte, iff_true]
                exact ⟨_, rfl, by simp⟩
              · simp only [hq, ↓reduceDIte, iff_false]
                rintro ⟨r, hr, hodd⟩
                cases hev : ev (eTc ⟨q, hq⟩) with
                | none => rw [hev] at hr; cases hr
                | some jb =>
                  rcases jb with ⟨j, b⟩
                  rw [hev] at hr; injection hr with hr'
                  have := congrArg Fin.val hr'; dsimp at this; omega⟩
          left_inv := fun ⟨⟨(g, O), hsurj, hO⟩, hT⟩ => by
            apply Subtype.ext; apply Subtype.ext
            refine Prod.ext ?_ ?_
            · funext q
              by_cases hq : q ∈ T
              · have hmem : q ∈ oddSet ⟨(g, O), hsurj, hO⟩ := hT.symm ▸ hq
                simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                rcases hmem with ⟨r, hr, hodd⟩
                simp only [hq, ↓reduceDIte, Equiv.symm_apply_apply, hr]
                congr 1; ext; dsimp only; omega
              · have hnot : q ∉ oddSet ⟨(g, O), hsurj, hO⟩ := fun hm => hq (hT ▸ hm)
                simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
                simp only [hq, ↓reduceDIte, Equiv.symm_apply_apply]
                cases hg : g q with
                | none => rfl
                | some r =>
                  have hev : r.val % 2 ≠ 1 := fun h1 => hnot ⟨r, hg, h1⟩
                  dsimp only; congr 1; ext; dsimp only; omega
            · ext q
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hq : q ∈ T
              · simp only [hq, ↓reduceDIte, false_iff]
                intro hqO
                obtain ⟨r, hr, hev⟩ := hO q hqO
                dsimp only at hr
                have hmem : q ∈ oddSet ⟨(g, O), hsurj, hO⟩ := hT.symm ▸ hq
                simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                rcases hmem with ⟨r', hr', hodd⟩
                rw [hr] at hr'; injection hr' with hrr; rw [hrr] at hev; omega
              · simp only [hq, ↓reduceDIte, Equiv.symm_apply_apply]
                cases hg : g q with
                | none =>
                  simp only [false_iff]
                  intro hqO
                  obtain ⟨r, hr, _⟩ := hO q hqO
                  dsimp only at hr
                  rw [hg] at hr; cases hr
                | some r =>
                  simp [decide_eq_true_eq]
          right_inv := fun ⟨⟨h, hh⟩, ev⟩ => by
            apply Prod.ext
            · apply Subtype.ext; funext i; ext
              have hmem : (eT.symm i).1 ∈ T := (eT.symm i).2
              have hsub : (⟨(eT.symm i).1, hmem⟩ : { q : Fin n // q ∈ T }) = eT.symm i := rfl
              simp only [hmem, ↓reduceDIte, hsub, Equiv.apply_symm_apply]
              omega
            · funext k
              have hnot : (eTc.symm k).1 ∉ T := (eTc.symm k).2
              have hsub : (⟨(eTc.symm k).1, hnot⟩ : { q : Fin n // q ∉ T }) = eTc.symm k := rfl
              simp only [hnot, ↓reduceDIte, hsub, Equiv.apply_symm_apply]
              cases hev : ev k with
              | none => rfl
              | some jb =>
                rcases jb with ⟨j, b⟩
                dsimp only
                congr 1
                refine Prod.ext (by ext; simp) ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnot, ↓reduceDIte,
                  hsub, Equiv.apply_symm_apply, hev]
                cases b <;> simp }
    rw [card_eq_sum_fiber oddSet]
    simp_rw [hfib]
    rw [sum_subsets_card (fun t => surjCount t M * (2 * M + 1) ^ (n - t))]
    unfold fkvPhase2ForM
    rw [← Finset.sum_subset (s₁ := Finset.Icc M n) (s₂ := Finset.Iic n)]
    · refine Finset.sum_congr rfl fun t _ => by ring
    · intro t ht; exact Finset.mem_Iic.mpr (Finset.mem_Icc.mp ht).2
    · intro t ht hnot
      simp only [Finset.mem_Iic, Finset.mem_Icc, not_and_or, not_le] at ht hnot
      have hlt : t < M := by omega
      rw [surjCount_eq_zero_of_lt hlt]; simp
  calc ∑ m : Fin A.states, Fintype.card _
      ≤ ∑ m : Fin A.states, fkvPhase2ForM A.states (m.val + 1) :=
        Finset.sum_le_sum fun m _ => hterm m
    _ = fkvPhase2StateCount A.states := by
        unfold fkvPhase2StateCount
        refine Finset.sum_bij (fun m _ => m.val + 1) ?_ ?_ ?_ ?_
        · intro m _; simp only [Finset.mem_Icc]; omega
        · intro m₁ _ m₂ _ h; ext; omega
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
        · intro m _; rfl

/-- **Asymptotic `O((0.97 n)^n)` Complementation Bound (`eventually_fkvComplement_states_le`):**
For all sufficiently large `n`, every `n`-state `NBW` `A` has an `fkvComplement A` recognizing
`(A.lang)ᶜ` with at most `(0.97 * n) ^ n` states (Friedgut–Kupferman–Vardi 2006, Theorem 3.3). -/
theorem eventually_fkvComplement_states_le :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (A : NBW α), A.states = n → ((fkvComplement A).states : ℝ) ≤ ((0.97 : ℝ) * (n : ℝ)) ^ n := by
  filter_upwards [eventually_fkv_total_states_le] with n hn A hA
  have h1 : ((fkvComplement A).states : ℝ) ≤ ((2 ^ A.states + fkvPhase2StateCount A.states : ℕ) : ℝ) := by
    exact_mod_cast fkvComplement_states_le A
  rw [hA] at h1
  exact h1.trans hn

end FKVComplement

end PNP.TightLevelRankingCombinatoricsCore
