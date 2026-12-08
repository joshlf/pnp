/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import PNP.Buchi62OmegaAutomataCore
import PNP.YanFullAutomataReductionCore
import PNP.TightLevelRankingCombinatoricsCore

/-!
# Tight `NBW` & `NGBW` Complementation Bounds (`YanTightBuchiComplementLowerBoundTheorem`)

This module proves the tight lower and upper state-complexity bounds for complementing
nondeterministic Büchi automata (`NBW`) and nondeterministic generalized Büchi automata (`NGBW`):

- Qiqi Yan (2008), *Lower Bounds for Complementation of `ω`-Automata Via the Full Automata
  Technique*, *Logical Methods in Computer Science* **4**(1:5), `doi:10.2168/LMCS-4(1:5)2008`.
- Ehud Friedgut, Orna Kupferman, and Moshe Y. Vardi (2006), *Büchi Complementation Made Tighter*,
  *International Journal of Foundations of Computer Science* **17**(4):821–834,
  `doi:10.1142/S0129054106004145`.
- Sven Schewe and Thomas Varghese (2012), *Tight Bounds for the Determinisation and
  Complementation of Generalised Büchi Automata*, *ATVA 2012*, LNCS 7561, pp. 42–56,
  `doi:10.1007/978-3-642-33386-6_5`.

## Main Results

1. **Yan (`2008`) `Fin 7` Word Construction & `Ω((0.76 n)^n)` `NBW` Complementation Lower Bound:**
   - Constructs `wordDesc`, `wSeg7 f g`, and the hard infinite word `yanHardWord7 n hn` over the
     fixed seven-letter alphabet `Fin 7` for every `n > 1`, proves Yan's Lemmas 4.2–4.5
     (`wSeg7_finRun_iff`, `wSeg7_finRunHit_iff`, `yanHardWord7_not_mem_lang`,
     `yan_confusion_lemma`), and proves the exact lower bound
     `∀ B : NBW (Fin 7), B.lang = (yanSevenNBW n hn).langᶜ → yanLowerBound n ≤ B.states`
     (`yan_buchi_complement_lower_bound_exact`).
   - Directly discharges the external `facebookresearch/atlas-lean` specification
     `BuchiComplementLowerBoundWanted.lean#L51-L56` (`yan_buchi_complement_lower_bound_discharged`):
     `∃ L : ℕ → ℕ, (fun n => (L n : ℝ)) =Θ[Filter.atTop] (fun n => (0.76 * n)^n) ∧
     ∀ n > 1, ∃ A : NBW (Fin 7), A.states = n ∧ ∀ B : NBW (Fin 7), B.lang = A.langᶜ → L n ≤ B.states`.
2. **Generalized Büchi (`NGBW`) Conflict-Set Lower Bound `(n - 1)! · ⌊k / 2⌋^{n - 1}`:**
   - Proves existence of balanced `k`-element Sperner acceptance families (`exists_balancedAcceptFamily`)
     for all `1 < k ≤ C(n - 1, ⌊(n - 1) / 2⌋)` by quadratic-degree minimization.
   - Formalizes GC-segments, conflict sets (`IsConflictSet`), Yan's Lemma 5.3
     (`conflictSet_ngbw_complement_lower_bound`), and PGCL-ranking segments (`pgclSeg`), proving
     `∀ B : NBW (FullRel n), B.lang = (yanFullNGBW fam).langᶜ →
     (n - 1).factorial * (k / 2) ^ (n - 1) ≤ B.states` (`yan_ngbw_complement_lower_bound`).
3. **Matching Generalized Rank-Based `NGBW` Complementation Upper Bound:**
   - Constructs `ngbwRankComplement (A : NGBW α k) (hk : 0 < k) : NBW α`, proves
     `(ngbwRankComplement A hk).lang = (A.lang)ᶜ` (`ngbwRankComplement_lang`) via the alternating
     elimination hierarchy and backward-closed König's lemma, and proves the exact state bound
     `(ngbwRankComplement A hk).states ≤ 2 ^ A.states + ((k + 2) * A.states + 1) ^ A.states`
     (`ngbwRankComplement_states_le`), matching `(Θ(nk))^n` up to `c^n`.
-/

set_option autoImplicit false

namespace PNP.YanTightBuchiComplementLowerBoundTheorem

open scoped BigOperators
open PNP.Buchi62OmegaAutomataCore
open PNP.YanFullAutomataReductionCore
open PNP.TightLevelRankingCombinatoricsCore

/-! ## Section 1: Seven-Letter Descending & Segment Words (`wordDesc`, `wSeg7`) -/

section YanSevenSegments

/-- Recursive descending drop gadget `wordDescUpTo n h R` over `Fin 7`: drops any main state of
rank `r ≤ R` to any strictly lower-ranked main state while visiting `accState`, and preserves all
main states identically without visiting `accState`. -/
noncomputable def wordDescUpTo (n m : ℕ) (h : QRanking n m) : ℕ → List (Fin 7)
  | 0 => [⟨6, by decide⟩]
  | r + 1 =>
      wordDrop n
        (Finset.univ.filter fun i : Fin (n - 1) => (h.1 i).val = r + 1)
        (Finset.univ.filter fun j : Fin (n - 1) => (h.1 j).val ≤ r) ++
      wordDescUpTo n m h r

/-- Exact `FinRun` characterization of `wordDescUpTo n m h R`. -/
theorem yanSevenNBW_finRun_wordDescUpTo {n m : ℕ} (hn : 1 < n) (h : QRanking n m) (R : ℕ)
    (p q : Fin n) :
    (yanSevenNBW n hn).FinRun (wordDescUpTo n m h R) p q ↔
      ∃ i j : Fin (n - 1), p = mainState hn i ∧ q = mainState hn j ∧
        (i = j ∨ ((h.1 i).val ≤ R ∧ (h.1 j).val < (h.1 i).val)) := by
  induction R generalizing p with
  | zero =>
    unfold wordDescUpTo
    rw [yanSeven_finRun_singleton]
    simp only [yanLetter, decide_eq_true_eq]
    constructor
    · rintro ⟨rfl, hlt⟩
      exact ⟨⟨p.val, hlt⟩, ⟨p.val, hlt⟩, rfl, rfl, Or.inl rfl⟩
    · rintro ⟨i, j, rfl, rfl, rfl | ⟨hi, hlt⟩⟩
      · exact ⟨rfl, i.isLt⟩
      · omega
  | succ R ih =>
    unfold wordDescUpTo
    rw [yanSeven_finRun_append]
    simp only [yanSevenNBW_finRun_wordDrop, ih, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q₁, ⟨i, rfl, rfl⟩ | ⟨i, hi, k, hk, rfl, rfl⟩,
        ⟨i', j, hmi, rfl, rfl | ⟨hi', hji'⟩⟩⟩
      · have h1 := mainState_injective hn hmi; subst h1
        exact ⟨i, i, rfl, rfl, Or.inl rfl⟩
      · have h1 := mainState_injective hn hmi; subst h1
        exact ⟨i, j, rfl, rfl, Or.inr ⟨by omega, hji'⟩⟩
      · have h1 := mainState_injective hn hmi; subst h1
        exact ⟨i, k, rfl, rfl, Or.inr ⟨by omega, by omega⟩⟩
      · have h1 := mainState_injective hn hmi; subst h1
        exact ⟨i, j, rfl, rfl, Or.inr ⟨by omega, by omega⟩⟩
    · rintro ⟨i, j, rfl, rfl, rfl | ⟨hi, hji⟩⟩
      · exact ⟨mainState hn i, Or.inl ⟨i, rfl, rfl⟩, ⟨i, i, rfl, rfl, Or.inl rfl⟩⟩
      · by_cases hiR : (h.1 i).val ≤ R
        · exact ⟨mainState hn i, Or.inl ⟨i, rfl, rfl⟩, ⟨i, j, rfl, rfl, Or.inr ⟨hiR, hji⟩⟩⟩
        · have hieq : (h.1 i).val = R + 1 := by omega
          exact ⟨mainState hn j, Or.inr ⟨i, hieq, j, by omega, rfl, rfl⟩,
            ⟨j, j, rfl, rfl, Or.inl rfl⟩⟩

/-- Exact `FinRunHit` characterization of `wordDescUpTo n m h R`. -/
theorem yanSevenNBW_finRunHit_wordDescUpTo {n m : ℕ} (hn : 1 < n) (h : QRanking n m) (R : ℕ)
    (p q : Fin n) :
    (yanSevenNBW n hn).FinRunHit (wordDescUpTo n m h R) p q ↔
      ∃ i j : Fin (n - 1), p = mainState hn i ∧ q = mainState hn j ∧
        (h.1 i).val ≤ R ∧ (h.1 j).val < (h.1 i).val := by
  induction R generalizing p with
  | zero =>
    unfold wordDescUpTo
    rw [yanSeven_finRunHit_singleton]
    simp only [yanLetter, decide_eq_true_eq, accState, Fin.ext_iff]
    constructor
    · rintro ⟨⟨hpq, hlt⟩, hacc | hacc⟩ <;> omega
    · rintro ⟨i, j, _, _, hi, hlt⟩; omega
  | succ R ih =>
    unfold wordDescUpTo
    rw [yanSeven_finRunHit_append]
    simp only [yanSevenNBW_finRun_wordDrop, yanSevenNBW_finRunHit_wordDrop,
      yanSevenNBW_finRun_wordDescUpTo, ih, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q₁, ⟨⟨i, hi, k, hk, rfl, rfl⟩, ⟨k', j, hmk, rfl, rfl | ⟨_, hjk⟩⟩⟩ |
        ⟨⟨i, rfl, rfl⟩ | ⟨i, hi, k, hk, rfl, rfl⟩, ⟨k', j, hmk, rfl, hk', hjk⟩⟩⟩
      · have h1 := mainState_injective hn hmk; subst h1
        exact ⟨i, k, rfl, rfl, by omega, by omega⟩
      · have h1 := mainState_injective hn hmk; subst h1
        exact ⟨i, j, rfl, rfl, by omega, by omega⟩
      · have h1 := mainState_injective hn hmk; subst h1
        exact ⟨i, j, rfl, rfl, by omega, hjk⟩
      · have h1 := mainState_injective hn hmk; subst h1
        exact ⟨i, j, rfl, rfl, by omega, by omega⟩
    · rintro ⟨i, j, rfl, rfl, hi, hji⟩
      by_cases hiR : (h.1 i).val ≤ R
      · exact ⟨mainState hn i, Or.inr ⟨Or.inl ⟨i, rfl, rfl⟩, ⟨i, j, rfl, rfl, hiR, hji⟩⟩⟩
      · have hieq : (h.1 i).val = R + 1 := by omega
        exact ⟨mainState hn j,
          Or.inl ⟨⟨i, hieq, j, by omega, rfl, rfl⟩, ⟨j, j, rfl, rfl, Or.inl rfl⟩⟩⟩

/-- Descending gadget `wordDesc n m h` covering all ranks in `Fin (2 * m)`. -/
noncomputable def wordDesc (n m : ℕ) (h : QRanking n m) : List (Fin 7) :=
  wordDescUpTo n m h (2 * m)

/-- Exact `FinRun` characterization of `wordDesc n m h`. -/
theorem yanSevenNBW_finRun_wordDesc {n m : ℕ} (hn : 1 < n) (h : QRanking n m) (p q : Fin n) :
    (yanSevenNBW n hn).FinRun (wordDesc n m h) p q ↔
      ∃ i j : Fin (n - 1), p = mainState hn i ∧ q = mainState hn j ∧
        (i = j ∨ (h.1 j).val < (h.1 i).val) := by
  unfold wordDesc
  rw [yanSevenNBW_finRun_wordDescUpTo]
  refine exists_congr fun i => exists_congr fun j => ?_
  have hi : (h.1 i).val ≤ 2 * m := le_of_lt (h.1 i).isLt
  simp [hi]

/-- Exact `FinRunHit` characterization of `wordDesc n m h`. -/
theorem yanSevenNBW_finRunHit_wordDesc {n m : ℕ} (hn : 1 < n) (h : QRanking n m) (p q : Fin n) :
    (yanSevenNBW n hn).FinRunHit (wordDesc n m h) p q ↔
      ∃ i j : Fin (n - 1), p = mainState hn i ∧ q = mainState hn j ∧
        (h.1 j).val < (h.1 i).val := by
  unfold wordDesc
  rw [yanSevenNBW_finRunHit_wordDescUpTo]
  refine exists_congr fun i => exists_congr fun j => ?_
  have hi : (h.1 i).val ≤ 2 * m := le_of_lt (h.1 i).isLt
  simp [hi]

/-- Chosen nonempty `Fin 7` word realizing the odd-level block relation `c(f, g)`. -/
noncomputable def cWord7 {n m : ℕ} (hn : 1 < n) (f g : QRanking n m) : List (Fin 7) :=
  Classical.choose (exists_word_blockRel n hn m f.1 g.1 f.2 g.2)

private theorem cWord7_spec {n m : ℕ} (hn : 1 < n) (f g : QRanking n m) :
    cWord7 hn f g ≠ [] ∧
    (∀ p q : Fin n, (yanSevenNBW n hn).FinRun (cWord7 hn f g) p q ↔
      ∃ i j : Fin (n - 1), p = mainState hn i ∧ q = mainState hn j ∧
        (f.1 i).val = (g.1 j).val ∧ (f.1 i).val % 2 = 1) ∧
    (∀ p q : Fin n, ¬ (yanSevenNBW n hn).FinRunHit (cWord7 hn f g) p q) :=
  Classical.choose_spec (exists_word_blockRel n hn m f.1 g.1 f.2 g.2)

/-- Yan's segment word `w(f, g) = u_f · c(f, g) · u_g` over the fixed seven-letter alphabet
`Fin 7` (Yan 2008, §4.2 & Theorem 4.9). -/
noncomputable def wSeg7 {n m : ℕ} (hn : 1 < n) (f g : QRanking n m) : List (Fin 7) :=
  wordDesc n m f ++ cWord7 hn f g ++ wordDesc n m g

/-- Every segment `wSeg7 hn f g` is nonempty. -/
theorem wSeg7_ne_nil {n m : ℕ} (hn : 1 < n) (f g : QRanking n m) :
    wSeg7 hn f g ≠ [] := by
  intro heq
  unfold wSeg7 at heq
  have h1 := List.append_eq_nil_iff.mp heq
  have h2 := List.append_eq_nil_iff.mp h1.1
  exact (cWord7_spec hn f g).1 h2.2

/-- **Yan (`2008`) Lemma 4.2 (`wSeg7_finRun_iff`):**
A finite run of `yanSevenNBW n hn` over `wSeg7 hn f g` from `p` to `q` exists iff `p = mainState i`,
`q = mainState j`, and either `g j < f i` or (`f i = g j` and `f i` is odd). -/
theorem wSeg7_finRun_iff {n m : ℕ} (hn : 1 < n) (f g : QRanking n m) (p q : Fin n) :
    (yanSevenNBW n hn).FinRun (wSeg7 hn f g) p q ↔
      ∃ i j : Fin (n - 1), p = mainState hn i ∧ q = mainState hn j ∧
        ((g.1 j).val < (f.1 i).val ∨ ((f.1 i).val = (g.1 j).val ∧ (f.1 i).val % 2 = 1)) := by
  unfold wSeg7
  have hc := (cWord7_spec hn f g).2.1
  simp only [yanSeven_finRun_append, yanSevenNBW_finRun_wordDesc, hc]
  constructor
  · rintro ⟨q₂, ⟨q₁, ⟨i, i₁, rfl, rfl, hi1⟩, ⟨i₁', j₁, hmi1, rfl, hfg, hodd⟩⟩,
      ⟨j₁', j, hmj1, rfl, hj1⟩⟩
    have e1 := mainState_injective hn hmi1; subst e1
    have e2 := mainState_injective hn hmj1; subst e2
    refine ⟨i, j, rfl, rfl, ?_⟩
    rcases hi1 with rfl | hlt1 <;> rcases hj1 with rfl | hlt2
    · right; exact ⟨hfg, hodd⟩
    · left; omega
    · left; omega
    · left; omega
  · rintro ⟨i, j, rfl, rfl, hlt | ⟨heq, hodd⟩⟩
    · by_cases hodd_i : (f.1 i).val % 2 = 1
      · have hj_lt : (f.1 i).val / 2 < m := by have := (f.1 i).isLt; omega
        obtain ⟨j₁, hj₁⟩ := g.2 ⟨(f.1 i).val / 2, hj_lt⟩
        have hfg : (f.1 i).val = (g.1 j₁).val := by dsimp only at hj₁; omega
        refine ⟨mainState hn j₁,
          ⟨mainState hn i, ⟨i, i, rfl, rfl, Or.inl rfl⟩, ⟨i, j₁, rfl, rfl, hfg, hodd_i⟩⟩,
          ⟨j₁, j, rfl, rfl, Or.inr (by omega)⟩⟩
      · have hi_ge2 : 2 ≤ (f.1 i).val := by omega
        have hk_lt : ((f.1 i).val - 1) / 2 < m := by have := (f.1 i).isLt; omega
        obtain ⟨i₁, hi₁⟩ := f.2 ⟨((f.1 i).val - 1) / 2, hk_lt⟩
        have hfi1 : (f.1 i₁).val = (f.1 i).val - 1 := by dsimp only at hi₁; omega
        by_cases hgj : (g.1 j).val = (f.1 i).val - 1
        · refine ⟨mainState hn j,
            ⟨mainState hn i₁, ⟨i, i₁, rfl, rfl, Or.inr (by omega)⟩,
              ⟨i₁, j, rfl, rfl, by omega, by omega⟩⟩,
            ⟨j, j, rfl, rfl, Or.inl rfl⟩⟩
        · obtain ⟨j₁, hj₁⟩ := g.2 ⟨((f.1 i).val - 1) / 2, hk_lt⟩
          have hgj1 : (g.1 j₁).val = (f.1 i).val - 1 := by dsimp only at hj₁; omega
          refine ⟨mainState hn j₁,
            ⟨mainState hn i₁, ⟨i, i₁, rfl, rfl, Or.inr (by omega)⟩,
              ⟨i₁, j₁, rfl, rfl, by omega, by omega⟩⟩,
            ⟨j₁, j, rfl, rfl, Or.inr (by omega)⟩⟩
    · exact ⟨mainState hn j,
        ⟨mainState hn i, ⟨i, i, rfl, rfl, Or.inl rfl⟩, ⟨i, j, rfl, rfl, heq, hodd⟩⟩,
        ⟨j, j, rfl, rfl, Or.inl rfl⟩⟩

/-- **Yan (`2008`) Lemma 4.2 (`wSeg7_finRunHit_iff`):**
A finite accepting run of `yanSevenNBW n hn` over `wSeg7 hn f g` from `p` to `q` exists iff
`p = mainState i`, `q = mainState j`, and `g j < f i`. -/
theorem wSeg7_finRunHit_iff {n m : ℕ} (hn : 1 < n) (f g : QRanking n m) (p q : Fin n) :
    (yanSevenNBW n hn).FinRunHit (wSeg7 hn f g) p q ↔
      ∃ i j : Fin (n - 1), p = mainState hn i ∧ q = mainState hn j ∧
        (g.1 j).val < (f.1 i).val := by
  unfold wSeg7
  have hc := (cWord7_spec hn f g).2.1
  have hc_no := (cWord7_spec hn f g).2.2
  simp only [yanSeven_finRunHit_append, yanSeven_finRun_append, yanSevenNBW_finRun_wordDesc,
    yanSevenNBW_finRunHit_wordDesc, hc]
  constructor
  · rintro ⟨q₂, ⟨⟨q₁, ⟨⟨i, i₁, rfl, rfl, hlt1⟩, ⟨i₁', j₁, hmi1, rfl, hfg, _⟩⟩ |
        ⟨_, hbad⟩⟩, ⟨j₁', j, hmj1, rfl, hj1⟩⟩ |
      ⟨⟨q₁, ⟨i, i₁, rfl, rfl, hi1⟩, ⟨i₁', j₁, hmi1, rfl, hfg, _⟩⟩, ⟨j₁', j, hmj1, rfl, hlt2⟩⟩⟩
    · have e1 := mainState_injective hn hmi1; subst e1
      have e2 := mainState_injective hn hmj1; subst e2
      refine ⟨i, j, rfl, rfl, ?_⟩
      rcases hj1 with rfl | hlt2 <;> omega
    · exact False.elim (hc_no _ _ hbad)
    · have e1 := mainState_injective hn hmi1; subst e1
      have e2 := mainState_injective hn hmj1; subst e2
      refine ⟨i, j, rfl, rfl, ?_⟩
      rcases hi1 with rfl | hlt1 <;> omega
  · rintro ⟨i, j, rfl, rfl, hlt⟩
    by_cases hodd_i : (f.1 i).val % 2 = 1
    · have hj_lt : (f.1 i).val / 2 < m := by have := (f.1 i).isLt; omega
      obtain ⟨j₁, hj₁⟩ := g.2 ⟨(f.1 i).val / 2, hj_lt⟩
      have hfg : (f.1 i).val = (g.1 j₁).val := by dsimp only at hj₁; omega
      refine ⟨mainState hn j₁, Or.inr ⟨⟨mainState hn i, ⟨i, i, rfl, rfl, Or.inl rfl⟩,
        ⟨i, j₁, rfl, rfl, hfg, hodd_i⟩⟩, ⟨j₁, j, rfl, rfl, by omega⟩⟩⟩
    · have hi_ge2 : 2 ≤ (f.1 i).val := by omega
      have hk_lt : ((f.1 i).val - 1) / 2 < m := by have := (f.1 i).isLt; omega
      obtain ⟨i₁, hi₁⟩ := f.2 ⟨((f.1 i).val - 1) / 2, hk_lt⟩
      have hfi1 : (f.1 i₁).val = (f.1 i).val - 1 := by dsimp only at hi₁; omega
      by_cases hgj : (g.1 j).val = (f.1 i).val - 1
      · refine ⟨mainState hn j, Or.inl ⟨⟨mainState hn i₁, Or.inl ⟨⟨i, i₁, rfl, rfl, by omega⟩,
          ⟨i₁, j, rfl, rfl, by omega, by omega⟩⟩⟩, ⟨j, j, rfl, rfl, Or.inl rfl⟩⟩⟩
      · obtain ⟨j₁, hj₁⟩ := g.2 ⟨((f.1 i).val - 1) / 2, hk_lt⟩
        have hgj1 : (g.1 j₁).val = (f.1 i).val - 1 := by dsimp only at hj₁; omega
        refine ⟨mainState hn j₁, Or.inl ⟨⟨mainState hn i₁, Or.inl ⟨⟨i, i₁, rfl, rfl, by omega⟩,
          ⟨i₁, j₁, rfl, rfl, by omega, by omega⟩⟩⟩, ⟨j₁, j, rfl, rfl, Or.inr (by omega)⟩⟩⟩

/-- **Yan (`2008`) Lemma 4.3 (`wSeg7_concat_finRun`):**
Across any nonempty chain of `d ≥ 1` segments `w(h_0, h_1) · ... · w(h_{d-1}, h_d)`, a finite run
from `mainState i` to `mainState j` satisfies `h_d(j) ≤ h_0(i)` (and if `h_d(j) = h_0(i)` then it
cannot visit `accState`); conversely, whenever `h_d(j) < h_0(i)` there is an accepting finite run,
and whenever `h_d(j) = h_0(i)` is odd there is a finite run. -/
theorem wSeg7_concat_finRun {n m : ℕ} (hn : 1 < n) (seq : ℕ → QRanking n m) :
    ∀ d : ℕ, 1 ≤ d → ∀ (a : ℕ) (p q : Fin n),
      ((yanSevenNBW n hn).FinRun (concatSegs (fun k => wSeg7 hn (seq k) (seq (k + 1))) a d) p q ↔
        ∃ i j : Fin (n - 1), p = mainState hn i ∧ q = mainState hn j ∧
          (((seq (a + d)).1 j).val < ((seq a).1 i).val ∨
            (((seq a).1 i).val = ((seq (a + d)).1 j).val ∧ ((seq a).1 i).val % 2 = 1))) ∧
      ((yanSevenNBW n hn).FinRunHit (concatSegs (fun k => wSeg7 hn (seq k) (seq (k + 1))) a d) p q ↔
        ∃ i j : Fin (n - 1), p = mainState hn i ∧ q = mainState hn j ∧
          ((seq (a + d)).1 j).val < ((seq a).1 i).val) := by
  intro d hd
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction d' with
  | zero =>
    intro a p q
    simp only [Nat.zero_add, concatSegs, List.append_nil]
    exact ⟨wSeg7_finRun_iff hn (seq a) (seq (a + 1)) p q,
      wSeg7_finRunHit_iff hn (seq a) (seq (a + 1)) p q⟩
  | succ d' ih =>
    intro a p q
    have hsplit : concatSegs (fun k => wSeg7 hn (seq k) (seq (k + 1))) a (d' + 1 + 1) =
        wSeg7 hn (seq a) (seq (a + 1)) ++
          concatSegs (fun k => wSeg7 hn (seq k) (seq (k + 1))) (a + 1) (d' + 1) := rfl
    rw [hsplit]
    have hidx : a + 1 + (d' + 1) = a + (d' + 1 + 1) := by omega
    have ih1 : ∀ x y,
        (yanSevenNBW n hn).FinRun
          (concatSegs (fun k => wSeg7 hn (seq k) (seq (k + 1))) (a + 1) (d' + 1)) x y ↔
        ∃ i j : Fin (n - 1), x = mainState hn i ∧ y = mainState hn j ∧
          (((seq (a + (d' + 1 + 1))).1 j).val < ((seq (a + 1)).1 i).val ∨
            (((seq (a + 1)).1 i).val = ((seq (a + (d' + 1 + 1))).1 j).val ∧
              ((seq (a + 1)).1 i).val % 2 = 1)) := by
      intro x y; simpa only [hidx] using (ih (a + 1) x y).1
    have ih2 : ∀ x y,
        (yanSevenNBW n hn).FinRunHit
          (concatSegs (fun k => wSeg7 hn (seq k) (seq (k + 1))) (a + 1) (d' + 1)) x y ↔
        ∃ i j : Fin (n - 1), x = mainState hn i ∧ y = mainState hn j ∧
          ((seq (a + (d' + 1 + 1))).1 j).val < ((seq (a + 1)).1 i).val := by
      intro x y; simpa only [hidx] using (ih (a + 1) x y).2
    constructor
    · rw [yanSeven_finRun_append]
      simp only [wSeg7_finRun_iff, ih1]
      constructor
      · rintro ⟨q₁, ⟨i, k, rfl, rfl, h1⟩, ⟨k', j, hmk, rfl, h2⟩⟩
        have ek := mainState_injective hn hmk; subst ek
        refine ⟨i, j, rfl, rfl, ?_⟩
        rcases h1 with h1 | ⟨h1e, h1o⟩ <;> rcases h2 with h2 | ⟨h2e, _⟩
        · left; omega
        · left; omega
        · left; omega
        · right; exact ⟨h1e.trans h2e, h1o⟩
      · rintro ⟨i, j, rfl, rfl, hlt | ⟨heq, hodd⟩⟩
        · by_cases hodd_i : ((seq a).1 i).val % 2 = 1
          · have hk_lt : ((seq a).1 i).val / 2 < m := by have := ((seq a).1 i).isLt; omega
            obtain ⟨k, hk⟩ := (seq (a + 1)).2 ⟨((seq a).1 i).val / 2, hk_lt⟩
            have heqk : ((seq (a + 1)).1 k).val = ((seq a).1 i).val := by dsimp only at hk; omega
            exact ⟨mainState hn k, ⟨i, k, rfl, rfl, Or.inr ⟨heqk.symm, hodd_i⟩⟩,
              ⟨k, j, rfl, rfl, Or.inl (by omega)⟩⟩
          · have hi_ge2 : 2 ≤ ((seq a).1 i).val := by omega
            have hk_lt : (((seq a).1 i).val - 1) / 2 < m := by have := ((seq a).1 i).isLt; omega
            obtain ⟨k, hk⟩ := (seq (a + 1)).2 ⟨(((seq a).1 i).val - 1) / 2, hk_lt⟩
            have heqk : ((seq (a + 1)).1 k).val = ((seq a).1 i).val - 1 := by dsimp only at hk; omega
            refine ⟨mainState hn k, ⟨i, k, rfl, rfl, Or.inl (by omega)⟩, ⟨k, j, rfl, rfl, ?_⟩⟩
            by_cases hle : ((seq (a + (d' + 1 + 1))).1 j).val < ((seq (a + 1)).1 k).val
            · exact Or.inl hle
            · exact Or.inr ⟨by omega, by omega⟩
        · have hk_lt : ((seq a).1 i).val / 2 < m := by have := ((seq a).1 i).isLt; omega
          obtain ⟨k, hk⟩ := (seq (a + 1)).2 ⟨((seq a).1 i).val / 2, hk_lt⟩
          have heqk : ((seq (a + 1)).1 k).val = ((seq a).1 i).val := by dsimp only at hk; omega
          exact ⟨mainState hn k, ⟨i, k, rfl, rfl, Or.inr ⟨heqk.symm, hodd⟩⟩,
            ⟨k, j, rfl, rfl, Or.inr ⟨by omega, by omega⟩⟩⟩
    · rw [yanSeven_finRunHit_append]
      simp only [wSeg7_finRun_iff, wSeg7_finRunHit_iff, ih1, ih2]
      constructor
      · rintro ⟨q₁, ⟨⟨i, k, rfl, rfl, h1⟩, ⟨k', j, hmk, rfl, h2⟩⟩ |
          ⟨⟨i, k, rfl, rfl, h1⟩, ⟨k', j, hmk, rfl, h2⟩⟩⟩
        · have ek := mainState_injective hn hmk; subst ek
          refine ⟨i, j, rfl, rfl, ?_⟩
          rcases h2 with h2 | ⟨h2e, _⟩ <;> omega
        · have ek := mainState_injective hn hmk; subst ek
          refine ⟨i, j, rfl, rfl, ?_⟩
          rcases h1 with h1 | ⟨h1e, _⟩ <;> omega
      · rintro ⟨i, j, rfl, rfl, hlt⟩
        by_cases hodd_i : ((seq a).1 i).val % 2 = 1
        · have hk_lt : ((seq a).1 i).val / 2 < m := by have := ((seq a).1 i).isLt; omega
          obtain ⟨k, hk⟩ := (seq (a + 1)).2 ⟨((seq a).1 i).val / 2, hk_lt⟩
          have heqk : ((seq (a + 1)).1 k).val = ((seq a).1 i).val := by dsimp only at hk; omega
          exact ⟨mainState hn k, Or.inr ⟨⟨i, k, rfl, rfl, Or.inr ⟨heqk.symm, hodd_i⟩⟩,
            ⟨k, j, rfl, rfl, by omega⟩⟩⟩
        · have hi_ge2 : 2 ≤ ((seq a).1 i).val := by omega
          have hk_lt : (((seq a).1 i).val - 1) / 2 < m := by have := ((seq a).1 i).isLt; omega
          obtain ⟨k, hk⟩ := (seq (a + 1)).2 ⟨(((seq a).1 i).val - 1) / 2, hk_lt⟩
          have heqk : ((seq (a + 1)).1 k).val = ((seq a).1 i).val - 1 := by dsimp only at hk; omega
          refine ⟨mainState hn k, Or.inl ⟨⟨i, k, rfl, rfl, by omega⟩, ⟨k, j, rfl, rfl, ?_⟩⟩⟩
          by_cases hle : ((seq (a + (d' + 1 + 1))).1 j).val < ((seq (a + 1)).1 k).val
          · exact Or.inl hle
          · exact Or.inr ⟨by omega, by omega⟩

/-! ## Section 2: Yan (`2008`) Hard Word, Confusion Lemma & `atlas-lean` Discharge -/

/-- A maximizing odd-rank count `m ∈ [1, n - 1]` achieving `qRankingCount n m = yanLowerBound n`. -/
noncomputable def yanBestM (n : ℕ) (hn : 1 < n) : ℕ :=
  Classical.choose (Finset.exists_mem_eq_sup (Finset.Icc 1 (n - 1))
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun m => qRankingCount n m))

/-- Specification of `yanBestM n hn`: `1 ≤ m ≤ n - 1` and `qRankingCount n m = yanLowerBound n`. -/
theorem yanBestM_spec {n : ℕ} (hn : 1 < n) :
    1 ≤ yanBestM n hn ∧ yanBestM n hn ≤ n - 1 ∧
      qRankingCount n (yanBestM n hn) = yanLowerBound n := by
  have hs := Classical.choose_spec (Finset.exists_mem_eq_sup (Finset.Icc 1 (n - 1))
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun m => qRankingCount n m))
  have hm := Finset.mem_Icc.mp hs.1
  exact ⟨hm.1, hm.2, hs.2.symm⟩

/-- `yanLowerBound n` is strictly positive for all `n > 1`. -/
theorem yanLowerBound_pos {n : ℕ} (hn : 1 < n) : 0 < yanLowerBound n := by
  have h1 : 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hle : qRankingCount n 1 ≤ yanLowerBound n := Finset.le_sup (f := fun m => qRankingCount n m) h1
  have hne : Nonempty (QRanking n 1) :=
    ⟨⟨fun _ => ⟨1, by omega⟩, fun j => ⟨⟨0, by omega⟩, by have := j.isLt; dsimp only; omega⟩⟩⟩
  have hpos : 0 < qRankingCount n 1 := Fintype.card_pos
  omega

private noncomputable def yanRankEquiv (n : ℕ) (hn : 1 < n) :
    QRanking n (yanBestM n hn) ≃ Fin (yanLowerBound n) :=
  Fintype.equivFinOfCardEq (yanBestM_spec hn).2.2

/-- Periodic enumeration `yanRankSeq n hn : ℕ → QRanking n (yanBestM n hn)` cycling through all
`yanLowerBound n` distinct `Q(m)`-rankings. -/
noncomputable def yanRankSeq (n : ℕ) (hn : 1 < n) : ℕ → QRanking n (yanBestM n hn) :=
  fun k => (yanRankEquiv n hn).symm ⟨k % yanLowerBound n, Nat.mod_lt k (yanLowerBound_pos hn)⟩

/-- Within any period, distinct indices `i < j` (`j - i < yanLowerBound n` or `i % L ≠ j % L`)
produce distinct `Q`-rankings; in particular `yanRankSeq` is `yanLowerBound n`-periodic and
injective on `Fin (yanLowerBound n)`. -/
theorem yanRankSeq_period {n : ℕ} (hn : 1 < n) (k : ℕ) :
    yanRankSeq n hn (k + yanLowerBound n) = yanRankSeq n hn k := by
  unfold yanRankSeq
  simp only [Nat.add_mod_right]

/-- Distinct residue classes modulo `yanLowerBound n` yield distinct `Q`-rankings in `yanRankSeq`. -/
theorem yanRankSeq_injective_on_period {n : ℕ} (hn : 1 < n) {i j : ℕ}
    (hmod : i % yanLowerBound n ≠ j % yanLowerBound n) :
    yanRankSeq n hn i ≠ yanRankSeq n hn j := by
  intro heq
  exact hmod (congrArg Fin.val ((yanRankEquiv n hn).symm.injective heq))

private theorem yanSeg_ne_nil {n : ℕ} (hn : 1 < n) (k : ℕ) :
    wSeg7 hn (yanRankSeq n hn k) (yanRankSeq n hn (k + 1)) ≠ [] :=
  wSeg7_ne_nil hn _ _

/-- Yan's infinite hard word `α_n = w(f_0, f_1) · w(f_1, f_2) · ...` over `Fin 7` (Yan 2008 §4.2). -/
noncomputable def yanHardWord7 (n : ℕ) (hn : 1 < n) : OmegaWord (Fin 7) :=
  concatOmega (fun k => wSeg7 hn (yanRankSeq n hn k) (yanRankSeq n hn (k + 1))) (yanSeg_ne_nil hn)

/-- **Yan (`2008`) Lemma 4.4 (`yanHardWord7_not_mem_lang`):**
`yanHardWord7 n hn ∉ (yanSevenNBW n hn).lang`. -/
theorem yanHardWord7_not_mem_lang {n : ℕ} (hn : 1 < n) :
    yanHardWord7 n hn ∉ (yanSevenNBW n hn).lang := by
  rintro ⟨ρ, hrun, hacc⟩
  let seg := fun k => wSeg7 hn (yanRankSeq n hn k) (yanRankSeq n hn (k + 1))
  have hne : ∀ k, seg k ≠ [] := yanSeg_ne_nil hn
  -- Extract the rank `r(k)` of `ρ (blockOffset seg k)` along `yanRankSeq n hn k`.
  have hmain_and_step : ∀ k, ∃ i j : Fin (n - 1),
      ρ (blockOffset seg k) = mainState hn i ∧
      ρ (blockOffset seg (k + 1)) = mainState hn j ∧
      (((yanRankSeq n hn (k + 1)).1 j).val < ((yanRankSeq n hn k).1 i).val ∨
        (((yanRankSeq n hn k).1 i).val = ((yanRankSeq n hn (k + 1)).1 j).val ∧
          ((yanRankSeq n hn k).1 i).val % 2 = 1)) := by
    intro k
    have hfr : (yanSevenNBW n hn).FinRun (seg k)
        (ρ (blockOffset seg k)) (ρ (blockOffset seg (k + 1))) := by
      have hsl := sliceOmega_concatOmega seg hne k
      rw [← hsl]
      exact hrun.finRun_slice (le_of_lt (blockOffset_strictMono seg hne (Nat.lt_succ_self k)))
    exact (wSeg7_finRun_iff hn _ _ _ _).mp hfr
  choose stI stJ hstI hstJ hstep using hmain_and_step
  have hanti : ∀ k, ((yanRankSeq n hn (k + 1)).1 (stI (k + 1))).val ≤
      ((yanRankSeq n hn k).1 (stI k)).val := by
    intro k
    have ej := mainState_injective hn ((hstI (k + 1)).symm.trans (hstJ k))
    rw [ej]
    rcases hstep k with hlt | ⟨heq, _⟩ <;> omega
  -- Descending rank sequence stabilizes at some index `K`.
  have hstab : ∃ K, ∀ k ≥ K, ((yanRankSeq n hn k).1 (stI k)).val =
      ((yanRankSeq n hn K).1 (stI K)).val := by
    let f : ℕ → ℕ := fun k => ((yanRankSeq n hn k).1 (stI k)).val
    have hle : ∀ a b, a ≤ b → f b ≤ f a := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => exact le_rfl
      | succ d ih => exact (hanti (a + d)).trans (ih (by omega))
    let S : Set ℕ := Set.range f
    have hneS : S.Nonempty := ⟨f 0, 0, rfl⟩
    obtain ⟨K, hK⟩ := WellFounded.min_mem Nat.lt_wfRel.wf S hneS
    refine ⟨K, fun k hk => ?_⟩
    have h1 : f k ≤ f K := hle K k hk
    have h2 : ¬ f k < f K := by
      rw [hK]
      exact WellFounded.not_lt_min Nat.lt_wfRel.wf S (x := f k) ⟨k, rfl⟩
    change f k = f K
    omega
  obtain ⟨K, hK⟩ := hstab
  -- Find an accepting time `t ≥ blockOffset seg K`, and locate the segment `k ≥ K` containing `t`.
  obtain ⟨t, ht, hacc_t⟩ := hacc (blockOffset seg K)
  have hgrow : ∀ k, k ≤ blockOffset seg k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      change k + 1 ≤ blockOffset seg k + (seg k).length
      have hpos : 0 < (seg k).length := List.length_pos_of_ne_nil (hne k)
      omega
  have hex : ∃ k, t < blockOffset seg k := ⟨t + 1, by have := hgrow (t + 1); omega⟩
  let k₁ := Nat.find hex
  have hk₁_gt : t < blockOffset seg k₁ := Nat.find_spec hex
  have hk₁_pos : 0 < k₁ := by
    by_contra h0
    have hk0 : k₁ = 0 := by omega
    rw [hk0] at hk₁_gt
    have : blockOffset seg 0 = 0 := rfl
    omega
  set k := k₁ - 1
  have hk_eq : k + 1 = k₁ := Nat.sub_add_cancel hk₁_pos
  have hk_le : blockOffset seg k ≤ t := by
    have hmin := Nat.find_min hex (show k < k₁ by omega)
    omega
  have hk_lt : t < blockOffset seg (k + 1) := by rw [hk_eq]; exact hk₁_gt
  have hk_ge_K : K ≤ k := by
    by_contra hlt
    have hle1 : k + 1 ≤ K := by omega
    have hmono := (blockOffset_strictMono seg hne).monotone hle1
    omega
  -- Segment `k` witnesses a `FinRunHit` of `yanSevenNBW` over `seg k`, forcing a strict rank drop!
  have hhit : (yanSevenNBW n hn).FinRunHit (seg k)
      (ρ (blockOffset seg k)) (ρ (blockOffset seg (k + 1))) := by
    have hsl := sliceOmega_concatOmega seg hne k
    rw [← hsl]
    exact hrun.finRunHit_slice hk_le (le_of_lt hk_lt) hacc_t
  obtain ⟨i, j, hi, hj, hlt_rank⟩ := (wSeg7_finRunHit_iff hn _ _ _ _).mp hhit
  have ei := mainState_injective hn ((hstI k).symm.trans hi)
  have ej := mainState_injective hn ((hstI (k + 1)).symm.trans hj)
  subst ei; subst ej
  have heq1 := hK k hk_ge_K
  have heq2 := hK (k + 1) (by omega)
  omega

/-!
### Confusion Lemma Architecture (`yan_confusion_lemma`)

Given an accepting run `ρ` of a small complement automaton `B` (`B.states < L = yanLowerBound n`)
on `yanHardWord7`, pigeonhole inside each period `p` gives `r₁(p) < r₂(p) < L` with equal states
`ρ(pos(p, r₁(p))) = ρ(pos(p, r₂(p)))`. An infinite fiber `(a, b, s)` then yields two periods
`p₁ < p₂` straddling an accepting time `t_acc ∈ [pos(p₁, b), pos(p₂, a))`, giving two accepting
cycles at the same state `s`:
- Cycle 1 (`pos(p₁, a)` to `pos(p₂, b)`), traversing segments from `f_a` to `f_b`;
- Cycle 2 (`pos(p₁, b)` to `pos(p₂, a)`), traversing segments from `f_b` to `f_a`.
Because `f_a ≠ f_b`, some main state `i` satisfies either `f_b(i) < f_a(i)` (so Cycle 1 yields a
common accepted lasso) or `f_a(i) < f_b(i)` (so Cycle 2 yields a common accepted lasso).
-/

/-- Helper: any finite-prefix + periodic-loop word `prefix ++ω loop^ω` with `loop ≠ []`. -/
def lassoWord {α : Type} (pref loop : List α) (hloop : loop ≠ []) : OmegaWord α :=
  fun t =>
    if ht : t < pref.length then pref[t]
    else loop[(t - pref.length) % loop.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hloop))

private theorem concatOmega_blockOffset_add {α : Type} (segs : ℕ → List α)
    (hne : ∀ i, segs i ≠ []) (i r : ℕ) (hr : r < (segs i).length) :
    concatOmega segs hne (blockOffset segs i + r) = (segs i)[r] := by
  have hsl := sliceOmega_concatOmega segs hne i
  have hget := congrArg (fun l => l[r]?) hsl
  have hlt : r < blockOffset segs (i + 1) - blockOffset segs i := by
    change r < blockOffset segs i + (segs i).length - blockOffset segs i; omega
  simp only [sliceOmega, List.getElem?_ofFn, hlt, ↓reduceDIte] at hget
  rw [List.getElem?_eq_getElem hr] at hget
  exact Option.some.inj hget

private theorem lassoWord_eq_concatOmega {α : Type} (pref loop : List α) (hloop : loop ≠ [])
    (hne : ∀ k, (match k with | 0 => pref ++ loop | _ + 1 => loop) ≠ []) :
    lassoWord pref loop hloop =
      concatOmega (fun k => match k with | 0 => pref ++ loop | _ + 1 => loop) hne := by
  let segs : ℕ → List α := fun k => match k with | 0 => pref ++ loop | _ + 1 => loop
  have hbo : ∀ k, blockOffset segs (k + 1) = pref.length + (k + 1) * loop.length := by
    intro k
    induction k with
    | zero => simp [blockOffset, segs, List.length_append]
    | succ k ih =>
      change blockOffset segs (k + 1) + (segs (k + 1)).length = _
      rw [ih]; simp [segs]; ring
  funext t
  by_cases ht1 : t < pref.length + loop.length
  · have hlen0 : (segs 0).length = pref.length + loop.length := by simp [segs]
    have heq := concatOmega_blockOffset_add segs hne 0 t (by omega)
    simp only [blockOffset, Nat.zero_add] at heq
    change lassoWord pref loop hloop t = concatOmega segs hne t
    rw [heq]
    unfold lassoWord
    by_cases htp : t < pref.length
    · simp only [htp, ↓reduceDIte, segs]
      exact (List.getElem_append_left htp).symm
    · simp only [htp, ↓reduceDIte, segs]
      rw [List.getElem_append_right (by omega)]
      congr 1
      exact Nat.mod_eq_of_lt (by omega)
  · have hlp : 0 < loop.length := List.length_pos_of_ne_nil hloop
    set k := (t - pref.length) / loop.length
    have hk1 : 1 ≤ k := Nat.div_pos (by omega) hlp
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    have hbo_k : blockOffset segs k = pref.length + k * loop.length := by
      rw [hk_eq, hbo (k - 1)]
    have hdm : loop.length * k + (t - pref.length) % loop.length = t - pref.length :=
      Nat.div_add_mod (t - pref.length) loop.length
    have hmul : k * loop.length = loop.length * k := Nat.mul_comm _ _
    have hrem : t - blockOffset segs k = (t - pref.length) % loop.length := by omega
    have hrem_lt : t - blockOffset segs k < (segs k).length := by
      rw [hrem, hk_eq]; exact Nat.mod_lt _ hlp
    have heq := concatOmega_blockOffset_add segs hne k (t - blockOffset segs k) hrem_lt
    have hadd : blockOffset segs k + (t - blockOffset segs k) = t := by omega
    rw [hadd] at heq
    change lassoWord pref loop hloop t = concatOmega segs hne t
    rw [heq]
    unfold lassoWord
    simp only [show ¬ t < pref.length by omega, ↓reduceDIte]
    have hseg_eq : segs k = loop := by rw [hk_eq]
    simp [hseg_eq, hrem]

private theorem lassoWord_nil_eq_concatOmega {α : Type} (u : List α) (hu : u ≠ []) :
    lassoWord [] u hu = concatOmega (fun _ => u) (fun _ => hu) := by
  have hbo : ∀ j, blockOffset (fun _ => u) j = j * u.length := by
    intro j
    induction j with
    | zero => simp [blockOffset]
    | succ j ih => change blockOffset (fun _ => u) j + u.length = _; rw [ih]; ring
  funext t
  have hlp : 0 < u.length := List.length_pos_of_ne_nil hu
  set j := t / u.length
  have hdm : u.length * j + t % u.length = t := Nat.div_add_mod t u.length
  have hmul : j * u.length = u.length * j := Nat.mul_comm _ _
  have hboj : blockOffset (fun _ => u) j = j * u.length := hbo j
  have hrem : t - blockOffset (fun _ => u) j = t % u.length := by omega
  have hrem_lt : t - blockOffset (fun _ => u) j < u.length := by rw [hrem]; exact Nat.mod_lt _ hlp
  have heq := concatOmega_blockOffset_add (fun _ => u) (fun _ => hu) j
    (t - blockOffset (fun _ => u) j) hrem_lt
  have hadd : blockOffset (fun _ => u) j + (t - blockOffset (fun _ => u) j) = t := by omega
  rw [hadd] at heq
  rw [heq]
  simp [lassoWord, hrem]

/-- If `A` has a finite run from a start state over `pref` to `s` and an accepting finite run from
`s` to `s` over nonempty `loop`, then `A` accepts `lassoWord pref loop hloop`. -/
theorem nbw_accepts_lassoWord {α : Type} (A : NBW α) {pref loop : List α} (hloop : loop ≠ [])
    {q₀ s : Fin A.states} (hstart : A.start q₀ = true)
    (hpref : A.FinRun pref q₀ s) (hcyc : A.FinRunHit loop s s) :
    A.Accepts (lassoWord pref loop hloop) := by
  have hpl_ne : pref ++ loop ≠ [] := by
    intro h; exact hloop (List.append_eq_nil_iff.mp h).2
  have hpl_run : A.FinRun (pref ++ loop) q₀ s :=
    (NBW.finRun_append A pref loop q₀ s).mpr ⟨s, hpref, hcyc.toFinRun⟩
  let segs' : ℕ → List α := fun k => match k with | 0 => pref ++ loop | _ + 1 => loop
  have hne' : ∀ k, segs' k ≠ [] := by intro k; cases k with | zero => exact hpl_ne | succ _ => exact hloop
  rw [lassoWord_eq_concatOmega pref loop hloop hne']
  refine NBW.accepts_of_slice_runs (blockOffset segs') (blockOffset_strictMono segs' hne')
    (fun k => match k with | 0 => q₀ | _ + 1 => s) q₀ hstart rfl ?_ ?_
  · intro k
    dsimp only
    rw [sliceOmega_concatOmega segs' hne' k]
    cases k with
    | zero => exact hpl_run
    | succ _ => exact hcyc.toFinRun
  · intro N
    refine ⟨N + 1, by omega, ?_⟩
    dsimp only
    rw [sliceOmega_concatOmega segs' hne' (N + 1)]
    exact hcyc

/-- **Yan (`2008`) Confusion Lemma (`yan_confusion_lemma`, Lemma 4.5):**
If any `NBW (Fin 7)` `B` with `B.states < yanLowerBound n` accepts `yanHardWord7 n hn`, then `B`
also accepts some lasso word `w ∈ (yanSevenNBW n hn).lang`. -/
theorem yan_confusion_lemma {n : ℕ} (hn : 1 < n) (B : NBW (Fin 7))
    (hsmall : B.states < yanLowerBound n) (hacc : yanHardWord7 n hn ∈ B.lang) :
    ∃ w : OmegaWord (Fin 7), w ∈ (yanSevenNBW n hn).lang ∧ w ∈ B.lang := by
  classical
  rcases hacc with ⟨ρ, hrun, hinf⟩
  let L := yanLowerBound n
  have hL_pos : 0 < L := yanLowerBound_pos hn
  let seg := fun k => wSeg7 hn (yanRankSeq n hn k) (yanRankSeq n hn (k + 1))
  have hne : ∀ k, seg k ≠ [] := yanSeg_ne_nil hn
  have hrun' : B.IsRun (concatOmega seg hne) ρ := hrun
  -- In every period `p`, pigeonhole yields `r₁ < r₂ < L` with `ρ (pos(p, r₁)) = ρ (pos(p, r₂))`.
  have hpig : ∀ p : ℕ, ∃ r₁ r₂ : Fin L, r₁.val < r₂.val ∧
      ρ (blockOffset seg (p * L + r₁.val)) = ρ (blockOffset seg (p * L + r₂.val)) := by
    intro p
    have hlt : Fintype.card (Fin B.states) < Fintype.card (Fin L) := by simp [L, hsmall]
    obtain ⟨a, b, hne_ab, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin L => ρ (blockOffset seg (p * L + r.val))) hlt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ab) with hlt' | hgt'
    · exact ⟨a, b, hlt', heq⟩
    · exact ⟨b, a, hgt', heq.symm⟩
  choose r1 r2 hrlt hreq using hpig
  let tag : ℕ → Fin L × Fin L × Fin B.states :=
    fun p => (r1 p, r2 p, ρ (blockOffset seg (p * L + (r1 p).val)))
  obtain ⟨⟨a, b, s⟩, hinf_tag⟩ := Finite.exists_infinite_fiber tag
  have hinf_set : Set.Infinite (tag ⁻¹' {(a, b, s)}) := Set.infinite_coe_iff.mp hinf_tag
  obtain ⟨p₁, hp₁_mem⟩ := hinf_set.nonempty
  have hp₁_eq : tag p₁ = (a, b, s) := hp₁_mem
  have ha_lt_b : a.val < b.val := by
    have h1 := hrlt p₁
    have ha : r1 p₁ = a := congrArg Prod.fst hp₁_eq
    have hb : r2 p₁ = b := congrArg (fun x => x.2.1) hp₁_eq
    rw [ha, hb] at h1; exact h1
  -- Pick an accepting time `t_acc ≥ blockOffset seg (p₁ * L + b.val)` and then `p₂ > p₁` past `t_acc`.
  obtain ⟨t_acc, ht_acc_ge, ht_acc⟩ := hinf (blockOffset seg (p₁ * L + b.val))
  have hgrow : ∀ k, k ≤ blockOffset seg k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      change k + 1 ≤ blockOffset seg k + (seg k).length
      have hpos : 0 < (seg k).length := List.length_pos_of_ne_nil (hne k)
      omega
  obtain ⟨p₂, hp₂_mem, hp₂_gt⟩ := (Set.infinite_iff_exists_gt.mp hinf_set) (max p₁ (t_acc + 1))
  have hp₂_eq : tag p₂ = (a, b, s) := hp₂_mem
  have hp₁_r1 : ρ (blockOffset seg (p₁ * L + a.val)) = s := by
    have h1 : r1 p₁ = a := congrArg Prod.fst hp₁_eq
    have h3 : ρ (blockOffset seg (p₁ * L + (r1 p₁).val)) = s := congrArg (fun x => x.2.2) hp₁_eq
    rw [h1] at h3; exact h3
  have hp₁_r2 : ρ (blockOffset seg (p₁ * L + b.val)) = s := by
    have h1 : r1 p₁ = a := congrArg Prod.fst hp₁_eq
    have h2 : r2 p₁ = b := congrArg (fun x => x.2.1) hp₁_eq
    have h3 := hreq p₁
    rw [h1, h2] at h3; exact h3.symm.trans hp₁_r1
  have hp₂_r1 : ρ (blockOffset seg (p₂ * L + a.val)) = s := by
    have h1 : r1 p₂ = a := congrArg Prod.fst hp₂_eq
    have h3 : ρ (blockOffset seg (p₂ * L + (r1 p₂).val)) = s := congrArg (fun x => x.2.2) hp₂_eq
    rw [h1] at h3; exact h3
  have hp₂_r2 : ρ (blockOffset seg (p₂ * L + b.val)) = s := by
    have h1 : r1 p₂ = a := congrArg Prod.fst hp₂_eq
    have h2 : r2 p₂ = b := congrArg (fun x => x.2.1) hp₂_eq
    have h3 := hreq p₂
    rw [h1, h2] at h3; exact h3.symm.trans hp₂_r1
  have ht_acc_lt : t_acc < blockOffset seg (p₂ * L + a.val) := by
    have h1 : t_acc + 1 < p₂ := lt_of_le_of_lt (le_max_right p₁ (t_acc + 1)) hp₂_gt
    have h2 : p₂ ≤ p₂ * L + a.val := by
      have : p₂ * 1 ≤ p₂ * L := Nat.mul_le_mul_left p₂ hL_pos
      omega
    have h3 := hgrow (p₂ * L + a.val)
    omega
  -- Since `yanRankSeq (p₁ * L + a) = yanRankSeq a ≠ yanRankSeq b = yanRankSeq (p₁ * L + b)`,
  -- pick `i` where their rank values differ.
  have hmod_ne : a.val % L ≠ b.val % L := by
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]; omega
  have hrank_ne : yanRankSeq n hn a.val ≠ yanRankSeq n hn b.val :=
    yanRankSeq_injective_on_period hn hmod_ne
  have hex_diff : ∃ i : Fin (n - 1),
      ((yanRankSeq n hn a.val).1 i).val ≠ ((yanRankSeq n hn b.val).1 i).val := by
    by_contra hall
    push Not at hall
    apply hrank_ne
    apply Subtype.ext; funext i; exact Fin.ext (hall i)
  obtain ⟨i, hi_ne⟩ := hex_diff
  have hper_eq : ∀ p r, yanRankSeq n hn (p * L + r) = yanRankSeq n hn r := by
    intro p r
    induction p with
    | zero => simp
    | succ p ih =>
      rw [show (p + 1) * L + r = (p * L + r) + L by ring, yanRankSeq_period, ih]
  -- Helper: build a common accepted lasso from any boundary indices `idx₁ < idx₂` with
  -- `ρ (blockOffset seg idx₁) = s`, `ρ (blockOffset seg idx₂) = s`,
  -- `blockOffset seg idx₁ ≤ t_acc < blockOffset seg idx₂`, and a main state `j` with
  -- `yanRankSeq idx₂ j < yanRankSeq idx₁ j`.
  have hbuild_lasso' : ∀ idx₁ idx₂ : ℕ, idx₁ < idx₂ →
      ρ (blockOffset seg idx₁) = s → ρ (blockOffset seg idx₂) = s →
      blockOffset seg idx₁ ≤ t_acc → t_acc < blockOffset seg idx₂ →
      (∃ i : Fin (n - 1),
        ((yanRankSeq n hn idx₂).1 i).val < ((yanRankSeq n hn idx₁).1 i).val) →
      ∃ w : OmegaWord (Fin 7), w ∈ (yanSevenNBW n hn).lang ∧ w ∈ B.lang := by
    intro idx₁ idx₂ hlt12 hs1 hs2 hle_t hlt_t ⟨j, hdrop⟩
    by_cases h0 : idx₁ = 0
    · subst h0
      let loop := concatSegs seg 0 idx₂
      have hloop_ne : loop ≠ [] := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hlt12
        exact List.ne_nil_of_length_pos (by
          simp only [loop, concatSegs, List.length_append]
          have := List.length_pos_of_ne_nil (hne 0); omega)
      have hB_cyc : B.FinRunHit loop s s := by
        have hsl := sliceOmega_concatOmega_add seg hne 0 idx₂
        have hfr := hrun'.finRunHit_slice (i := blockOffset seg 0) (j := blockOffset seg idx₂)
          (t := t_acc) hle_t (le_of_lt hlt_t) ht_acc
        simp only [Nat.zero_add] at hsl
        rw [hsl, hs1, hs2] at hfr
        exact hfr
      have hB_acc : lassoWord [] loop hloop_ne ∈ B.lang :=
        nbw_accepts_lassoWord B hloop_ne (by have h0s : ρ 0 = s := hs1; rw [← h0s]; exact hrun.1) rfl hB_cyc
      have hY_cyc : (yanSevenNBW n hn).FinRunHit loop (mainState hn j) (mainState hn j) :=
        ((wSeg7_concat_finRun hn (yanRankSeq n hn) idx₂ hlt12 0 _ _).2).mpr
          ⟨j, j, rfl, rfl, by simpa using hdrop⟩
      have hY_acc : lassoWord [] loop hloop_ne ∈ (yanSevenNBW n hn).lang :=
        nbw_accepts_lassoWord (yanSevenNBW n hn) hloop_ne
          ((yanSevenNBW_start_iff n hn _).mpr (mainState_ne_accState hn j)) rfl hY_cyc
      exact ⟨lassoWord [] loop hloop_ne, hY_acc, hB_acc⟩
    · -- `idx₁ > 0`: walk from a maximum-rank state `p₀` over `pref` to `mainState j`, then loop.
      let pref := concatSegs seg 0 idx₁
      let loop := concatSegs seg idx₁ (idx₂ - idx₁)
      have hloop_ne : loop ≠ [] := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ idx₂ - idx₁ by omega)
        exact List.ne_nil_of_length_pos (by
          simp only [loop, hd, concatSegs, List.length_append]
          have := List.length_pos_of_ne_nil (hne idx₁); omega)
      have hB_pref : B.FinRun pref (ρ 0) s := by
        have hsl := sliceOmega_concatOmega_add seg hne 0 idx₁
        have hfr := hrun'.finRun_slice (i := blockOffset seg 0) (j := blockOffset seg idx₁)
          (Nat.zero_le _)
        simp only [Nat.zero_add] at hsl
        rw [hsl, show blockOffset seg 0 = 0 from rfl, hs1] at hfr
        exact hfr
      have hB_cyc : B.FinRunHit loop s s := by
        have hsl := sliceOmega_concatOmega_add seg hne idx₁ (idx₂ - idx₁)
        rw [Nat.add_sub_of_le (le_of_lt hlt12)] at hsl
        have hfr := hrun'.finRunHit_slice (i := blockOffset seg idx₁) (j := blockOffset seg idx₂)
          (t := t_acc) hle_t (le_of_lt hlt_t) ht_acc
        rw [hsl, hs1, hs2] at hfr
        exact hfr
      have hB_acc : lassoWord pref loop hloop_ne ∈ B.lang :=
        nbw_accepts_lassoWord B hloop_ne hrun.1 hB_pref hB_cyc
      have hm1 : 1 ≤ yanBestM n hn := (yanBestM_spec hn).1
      obtain ⟨p₀, hp₀⟩ := (yanRankSeq n hn 0).2 ⟨yanBestM n hn - 1, by omega⟩
      have hp₀_val : ((yanRankSeq n hn 0).1 p₀).val = 2 * yanBestM n hn - 1 := by
        dsimp only at hp₀; omega
      have hY_pref : (yanSevenNBW n hn).FinRun pref (mainState hn p₀) (mainState hn j) := by
        have hle_max : ((yanRankSeq n hn idx₁).1 j).val ≤ ((yanRankSeq n hn 0).1 p₀).val := by
          have := ((yanRankSeq n hn idx₁).1 j).isLt; omega
        refine ((wSeg7_concat_finRun hn (yanRankSeq n hn) idx₁ (by omega) 0 _ _).1).mpr
          ⟨p₀, j, rfl, rfl, ?_⟩
        by_cases hlt_max : ((yanRankSeq n hn idx₁).1 j).val < ((yanRankSeq n hn 0).1 p₀).val
        · exact Or.inl (by simpa using hlt_max)
        · exact Or.inr ⟨by simpa using (show ((yanRankSeq n hn 0).1 p₀).val =
            ((yanRankSeq n hn idx₁).1 j).val by omega), by omega⟩
      have hY_cyc : (yanSevenNBW n hn).FinRunHit loop (mainState hn j) (mainState hn j) := by
        refine ((wSeg7_concat_finRun hn (yanRankSeq n hn) (idx₂ - idx₁) (by omega) idx₁ _ _).2).mpr
          ⟨j, j, rfl, rfl, ?_⟩
        simpa [Nat.add_sub_of_le (le_of_lt hlt12)] using hdrop
      have hY_acc : lassoWord pref loop hloop_ne ∈ (yanSevenNBW n hn).lang :=
        nbw_accepts_lassoWord (yanSevenNBW n hn) hloop_ne
          ((yanSevenNBW_start_iff n hn _).mpr (mainState_ne_accState hn p₀)) hY_pref hY_cyc
      exact ⟨lassoWord pref loop hloop_ne, hY_acc, hB_acc⟩
  have hp1_lt_p2 : p₁ < p₂ := lt_of_le_of_lt (le_max_left p₁ (t_acc + 1)) hp₂_gt
  rcases lt_or_gt_of_ne hi_ne with hlt | hgt
  · -- Case 1: `f_a(i) < f_b(i)` -> use Cycle 2 from `p₁ * L + b` to `p₂ * L + a`!
    refine hbuild_lasso' (p₁ * L + b.val) (p₂ * L + a.val) ?_ hp₁_r2 hp₂_r1 ht_acc_ge ht_acc_lt ?_
    · have hmul : (p₁ + 1) * L ≤ p₂ * L := Nat.mul_le_mul_right L hp1_lt_p2
      have hblt : b.val < L := b.isLt
      nlinarith
    · refine ⟨i, ?_⟩
      rw [hper_eq p₁ b.val, hper_eq p₂ a.val]
      exact hlt
  · -- Case 2: `f_b(i) < f_a(i)` -> use Cycle 1 from `p₁ * L + a` to `p₂ * L + b`!
    refine hbuild_lasso' (p₁ * L + a.val) (p₂ * L + b.val) ?_ hp₁_r1 hp₂_r2 ?_ ?_ ?_
    · have hmul : p₁ * L ≤ p₂ * L := Nat.mul_le_mul_right L (le_of_lt hp1_lt_p2)
      omega
    · exact ((blockOffset_strictMono seg hne).monotone (by omega)).trans ht_acc_ge
    · exact lt_of_lt_of_le ht_acc_lt ((blockOffset_strictMono seg hne).monotone (by omega))
    · refine ⟨i, ?_⟩
      rw [hper_eq p₁ a.val, hper_eq p₂ b.val]
      exact hgt

/-- **Yan (`2008`) Exact `Fin 7` `NBW` Complementation Lower Bound
(`yan_buchi_complement_lower_bound_exact`, Theorem 4.9):**
For every `n > 1`, every `NBW` over `Fin 7` recognizing `(yanSevenNBW n hn).langᶜ` has at least
`yanLowerBound n` states. -/
theorem yan_buchi_complement_lower_bound_exact {n : ℕ} (hn : 1 < n) (B : NBW (Fin 7))
    (hcomp : B.lang = (yanSevenNBW n hn).langᶜ) :
    yanLowerBound n ≤ B.states := by
  by_contra hlt
  have hsmall : B.states < yanLowerBound n := Nat.lt_of_not_ge hlt
  have hmemB : yanHardWord7 n hn ∈ B.lang := by
    rw [hcomp]
    exact yanHardWord7_not_mem_lang hn
  obtain ⟨w, hwY, hwB⟩ := yan_confusion_lemma hn B hsmall hmemB
  rw [hcomp] at hwB
  exact hwB hwY

/-- **Discharge of `facebookresearch/atlas-lean` `BuchiComplementLowerBoundWanted.lean#L51-L56`
(`yan_buchi_complement_lower_bound_discharged`):**
There exists a function `L : ℕ → ℕ` with `(fun n => (L n : ℝ)) =Θ[atTop] (fun n => (0.76 * n)^n)`
such that for every `n > 1`, there exists an `n`-state `NBW` over the fixed 7-letter alphabet
`Fin 7` whose every complement `NBW` has at least `L n` states (Yan 2008, Theorem 4.9). -/
theorem yan_buchi_complement_lower_bound_discharged :
    ∃ L : ℕ → ℕ,
      (fun n : ℕ => (L n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ => ((0.76 : ℝ) * (n : ℝ)) ^ n) ∧
      ∀ n : ℕ, 1 < n →
        ∃ A : NBW (Fin 7), A.states = n ∧
          ∀ B : NBW (Fin 7), B.lang = A.langᶜ → L n ≤ B.states := by
  refine ⟨yanAsymptoticLB, yanAsymptoticLB_isTheta, fun n hn => ?_⟩
  refine ⟨yanSevenNBW n hn, rfl, fun B hB => ?_⟩
  exact (yanAsymptoticLB_le n).trans (yan_buchi_complement_lower_bound_exact hn B hB)

end YanSevenSegments

/-! ## Section 3: Generalized Büchi (`NGBW`) Balanced Families, Conflict Sets & Lower Bound -/

section NGBWLowerBound

private theorem ngbw_finRunHit_toFinRun {α : Type} {k : ℕ} {A : NGBW α k} {j : Fin k}
    {u : List α} {q q' : Fin A.states} (h : A.FinRunHit j u q q') : A.FinRun u q q' := by
  induction u generalizing q with
  | nil => exact h.1
  | cons a u ih =>
    rcases h with ⟨q₁, hst, ⟨_, hrest⟩ | hhit⟩
    · exact ⟨q₁, hst, hrest⟩
    · exact ⟨q₁, hst, ih hhit⟩

private theorem ngbw_finRun_append {α : Type} {k : ℕ} (A : NGBW α k) (u v : List α)
    (q q₂ : Fin A.states) :
    A.FinRun (u ++ v) q q₂ ↔ ∃ q₁, A.FinRun u q q₁ ∧ A.FinRun v q₁ q₂ := by
  induction u generalizing q with
  | nil =>
    simp only [List.nil_append, NGBW.FinRun]
    exact ⟨fun h => ⟨q, rfl, h⟩, fun ⟨_, h1, h2⟩ => h1 ▸ h2⟩
  | cons a u ih =>
    simp only [List.cons_append, NGBW.FinRun, ih]
    exact ⟨fun ⟨q₁, hst, qm, h1, h2⟩ => ⟨qm, ⟨q₁, hst, h1⟩, h2⟩,
      fun ⟨qm, ⟨q₁, hst, h1⟩, h2⟩ => ⟨q₁, hst, qm, h1, h2⟩⟩

private theorem ngbw_finRunHit_append {α : Type} {k : ℕ} (A : NGBW α k) (j : Fin k)
    (u v : List α) (q q₂ : Fin A.states) :
    A.FinRunHit j (u ++ v) q q₂ ↔
      ∃ q₁, (A.FinRunHit j u q q₁ ∧ A.FinRun v q₁ q₂) ∨
            (A.FinRun u q q₁ ∧ A.FinRunHit j v q₁ q₂) := by
  induction u generalizing q with
  | nil =>
    simp only [List.nil_append, NGBW.FinRun, NGBW.FinRunHit]
    refine ⟨fun h => ⟨q, Or.inr ⟨rfl, h⟩⟩, ?_⟩
    rintro ⟨q₁, ⟨⟨rfl, hacc⟩, hv⟩ | ⟨rfl, hhit⟩⟩
    · cases v with
      | nil => exact ⟨hv, hacc⟩
      | cons a v => rcases hv with ⟨q₂', hst, hrest⟩; exact ⟨q₂', hst, Or.inl ⟨hacc, hrest⟩⟩
    · exact hhit
  | cons a u ih =>
    simp only [List.cons_append, NGBW.FinRun, NGBW.FinRunHit, ngbw_finRun_append, ih]
    constructor
    · rintro ⟨q₁, hst, ⟨hacc, qm, h1, h2⟩ | ⟨qm, ⟨hh1, hr2⟩ | ⟨hr1, hh2⟩⟩⟩
      · exact ⟨qm, Or.inl ⟨⟨q₁, hst, Or.inl ⟨hacc, h1⟩⟩, h2⟩⟩
      · exact ⟨qm, Or.inl ⟨⟨q₁, hst, Or.inr hh1⟩, hr2⟩⟩
      · exact ⟨qm, Or.inr ⟨⟨q₁, hst, hr1⟩, hh2⟩⟩
    · rintro ⟨qm, ⟨⟨q₁, hst, ⟨hacc, h1⟩ | hh1⟩, h2⟩ | ⟨⟨q₁, hst, h1⟩, hh2⟩⟩
      · exact ⟨q₁, hst, Or.inl ⟨hacc, qm, h1, h2⟩⟩
      · exact ⟨q₁, hst, Or.inr ⟨qm, Or.inl ⟨hh1, h2⟩⟩⟩
      · exact ⟨q₁, hst, Or.inr ⟨qm, Or.inr ⟨h1, hh2⟩⟩⟩

private theorem sliceOmega_cons_add {α : Type} (w : OmegaWord α) (i d : ℕ) :
    sliceOmega i (i + (d + 1)) w = w i :: sliceOmega (i + 1) (i + 1 + d) w := by
  apply List.ext_getElem
  · simp [sliceOmega]
  · intro t h1 h2
    cases t with
    | zero => simp [sliceOmega]
    | succ t => simp only [sliceOmega, List.getElem_ofFn, List.getElem_cons_succ]; congr 1; omega

private theorem ngbw_finRun_slice {α : Type} {k : ℕ} {A : NGBW α k} {w : OmegaWord α}
    {r : ℕ → Fin A.states} (hr : A.IsRun w r) {i j : ℕ} (hij : i ≤ j) :
    A.FinRun (sliceOmega i j w) (r i) (r j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d generalizing i with
  | zero => simp [sliceOmega, NGBW.FinRun]
  | succ d ih =>
    rw [sliceOmega_cons_add, show i + (d + 1) = i + 1 + d by omega]
    exact ⟨r (i + 1), hr.2 i, ih (i := i + 1)⟩

private theorem ngbw_finRunHit_slice {α : Type} {k : ℕ} {A : NGBW α k} {w : OmegaWord α}
    {r : ℕ → Fin A.states} (hr : A.IsRun w r) (c : Fin k) {i j t : ℕ}
    (hit : i ≤ t) (htj : t ≤ j) (hacc : A.accept c (r t) = true) :
    A.FinRunHit c (sliceOmega i j w) (r i) (r j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (hit.trans htj)
  induction d generalizing i with
  | zero =>
    have hti : t = i := by omega
    subst hti; simpa [sliceOmega, NGBW.FinRunHit] using hacc
  | succ d ih =>
    rw [sliceOmega_cons_add, show i + (d + 1) = i + 1 + d by omega]
    by_cases hti : i = t
    · subst hti
      exact ⟨r (i + 1), hr.2 i, Or.inl ⟨hacc, ngbw_finRun_slice hr (Nat.le_add_right _ _)⟩⟩
    · exact ⟨r (i + 1), hr.2 i, Or.inr (ih (i := i + 1) (by omega) (by omega))⟩

/-- A balanced `k`-element Sperner family of `⌊(n - 1) / 2⌋`-element subsets of `Fin (n - 1)` in
which every element is omitted from at least `⌊k / 2⌋` sets (Yan 2008, §5.1). -/
structure BalancedAcceptFamily (n k : ℕ) where
  -- The `k` acceptance subsets of `Fin (n - 1)`.
  sets : Fin k → Finset (Fin (n - 1))
  -- All `k` sets are pairwise distinct.
  injective : Function.Injective sets
  -- Each set has cardinality `(n - 1) / 2`.
  card_eq : ∀ j : Fin k, (sets j).card = (n - 1) / 2
  -- Every state `q : Fin (n - 1)` is excluded from at least `k / 2` acceptance sets.
  balanced : ∀ q : Fin (n - 1), k / 2 ≤ (Finset.univ.filter fun j : Fin k => q ∉ sets j).card

/-- **Existence of Balanced Acceptance Families (`exists_balancedAcceptFamily`, Yan 2008 §5.1):**
For every `n > 1` and `1 < k ≤ (n - 1).choose ((n - 1) / 2)`, there exists a
`BalancedAcceptFamily n k`, proved by minimizing the sum of squared element degrees over all
`k`-element subfamilies of `powersetCard ((n - 1) / 2) univ`. -/
theorem exists_balancedAcceptFamily {n k : ℕ} (hn : 1 < n)
    (hk : k ≤ (n - 1).choose ((n - 1) / 2)) :
    Nonempty (BalancedAcceptFamily n k) := by
  classical
  let m := n - 1
  let h := m / 2
  let U : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard h
  have hU_card : U.card = m.choose h := by
    simp [U, Finset.card_powersetCard, Fintype.card_fin]
  let Cands : Finset (Finset (Finset (Fin m))) := U.powersetCard k
  have hCands_ne : Cands.Nonempty := by
    rw [Finset.powersetCard_nonempty, hU_card]
    exact hk
  let deg (A : Finset (Finset (Fin m))) (q : Fin m) : ℕ :=
    (A.filter fun S => q ∈ S).card
  let energy (A : Finset (Finset (Fin m))) : ℕ :=
    ∑ q : Fin m, deg A q * deg A q
  obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image Cands energy hCands_ne
  obtain ⟨hA_sub, hA_card⟩ := Finset.mem_powersetCard.mp hA_mem
  -- Show `deg A p ≤ deg A q + 1` for all `p, q : Fin m` by swap-decreasing energy!
  have hdeg_diff : ∀ p q : Fin m, deg A p ≤ deg A q + 1 := by
    intro p q
    by_contra hgt
    have hpq : p ≠ q := by rintro rfl; omega
    have hgt2 : deg A q + 2 ≤ deg A p := by omega
    let ApOnly := A.filter fun S => p ∈ S ∧ q ∉ S
    let AqOnly := A.filter fun S => q ∈ S ∧ p ∉ S
    let Aboth := A.filter fun S => p ∈ S ∧ q ∈ S
    have hdp : deg A p = ApOnly.card + Aboth.card := by
      have hdisj : Disjoint ApOnly Aboth := Finset.disjoint_filter.mpr fun S _ h1 h2 => h1.2 h2.2
      unfold deg
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext S; simp only [ApOnly, Aboth, Finset.mem_union, Finset.mem_filter]; tauto
    have hdq : deg A q = AqOnly.card + Aboth.card := by
      have hdisj : Disjoint AqOnly Aboth := Finset.disjoint_filter.mpr fun S _ h1 h2 => h1.2 h2.1
      unfold deg
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext S; simp only [AqOnly, Aboth, Finset.mem_union, Finset.mem_filter]; tauto
    have hcard_lt : AqOnly.card < ApOnly.card := by omega
    let swapS (S : Finset (Fin m)) : Finset (Fin m) := insert q (S.erase p)
    have hswap_inj : Set.InjOn swapS (ApOnly : Set (Finset (Fin m))) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      ext x
      by_cases hxp : x = p
      · subst hxp; simp [h1.1, h2.1]
      · by_cases hxq : x = q
        · subst hxq; simp [h1.2, h2.2]
        · have hm := congrArg (fun T => x ∈ T) heq
          simp only [swapS, Finset.mem_insert, Finset.mem_erase, hxq, hxp, false_or, ne_eq,
            not_false_eq_true, true_and] at hm
          exact eq_iff_iff.mp hm
    have hnot_sub : ¬ ApOnly.image swapS ⊆ AqOnly := by
      intro hsub
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hswap_inj] at h1
      omega
    obtain ⟨T, hT_img, hT_not⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨S, hS_mem, rfl⟩ := Finset.mem_image.mp hT_img
    have hS_A : S ∈ A := (Finset.mem_filter.mp hS_mem).1
    have hS_p : p ∈ S := (Finset.mem_filter.mp hS_mem).2.1
    have hS_nq : q ∉ S := (Finset.mem_filter.mp hS_mem).2.2
    have hT_notA : swapS S ∉ A := by
      intro hmem
      apply hT_not
      refine Finset.mem_filter.mpr ⟨hmem, ?_, ?_⟩
      · exact Finset.mem_insert_self q _
      · intro hp_in
        rcases Finset.mem_insert.mp hp_in with h | h
        · exact hpq h
        · exact (Finset.mem_erase.mp h).1 rfl
    have hT_U : swapS S ∈ U := by
      have hS_U : S ∈ U := hA_sub hS_A
      have hS_card : S.card = h := (Finset.mem_powersetCard.mp hS_U).2
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      have hq_not_er : q ∉ S.erase p := fun hm => hS_nq (Finset.mem_of_mem_erase hm)
      rw [Finset.card_insert_of_notMem hq_not_er, Finset.card_erase_of_mem hS_p]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨p, hS_p⟩
      omega
    let A' := insert (swapS S) (A.erase S)
    have hA'_Cands : A' ∈ Cands := by
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hX'
        · exact hT_U
        · exact hA_sub (Finset.mem_of_mem_erase hX')
      · have hnot_er : swapS S ∉ A.erase S := fun hm => hT_notA (Finset.mem_of_mem_erase hm)
        rw [Finset.card_insert_of_notMem hnot_er, Finset.card_erase_of_mem hS_A]
        have hpos : 0 < A.card := Finset.card_pos.mpr ⟨S, hS_A⟩
        omega
    -- Compute `deg A' r` for every `r : Fin m`.
    have hdeg_p : deg A' p + 1 = deg A p := by
      have h1 : A'.filter (fun X => p ∈ X) = (A.filter (fun X => p ∈ X)).erase S := by
        ext X
        simp only [A', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hne, hXA⟩, hpX⟩
          · rcases Finset.mem_insert.mp hpX with h | h
            · exact False.elim (hpq h)
            · exact False.elim ((Finset.mem_erase.mp h).1 rfl)
          · exact ⟨hne, hXA, hpX⟩
        · rintro ⟨hne, hXA, hpX⟩
          exact ⟨Or.inr ⟨hne, hXA⟩, hpX⟩
      unfold deg; rw [h1, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hS_A, hS_p⟩)]
      have hpos : 0 < (A.filter fun X => p ∈ X).card :=
        Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hS_A, hS_p⟩⟩
      omega
    have hdeg_q : deg A' q = deg A q + 1 := by
      have h1 : A'.filter (fun X => q ∈ X) = insert (swapS S) (A.filter (fun X => q ∈ X)) := by
        ext X
        simp only [A', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, hXA⟩, hqX⟩
          · left; rfl
          · right; exact ⟨hXA, hqX⟩
        · rintro (rfl | ⟨hXA, hqX⟩)
          · exact ⟨Or.inl rfl, Finset.mem_insert_self q _⟩
          · have hne : X ≠ S := fun heq => hS_nq (heq ▸ hqX)
            exact ⟨Or.inr ⟨hne, hXA⟩, hqX⟩
      unfold deg
      rw [h1, Finset.card_insert_of_notMem (fun hm => hT_notA (Finset.mem_filter.mp hm).1)]
    have hdeg_other : ∀ r : Fin m, r ≠ p → r ≠ q → deg A' r = deg A r := by
      intro r hrp hrq
      by_cases hrS : r ∈ S
      · have h1 : A'.filter (fun X => r ∈ X) =
            insert (swapS S) ((A.filter (fun X => r ∈ X)).erase S) := by
          ext X
          simp only [A', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hne, hXA⟩, hrX⟩
            · left; rfl
            · right; exact ⟨hne, hXA, hrX⟩
          · rintro (rfl | ⟨hne, hXA, hrX⟩)
            · exact ⟨Or.inl rfl, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hrp, hrS⟩)⟩
            · exact ⟨Or.inr ⟨hne, hXA⟩, hrX⟩
        unfold deg
        rw [h1, Finset.card_insert_of_notMem
          (fun hm => hT_notA (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).1),
          Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hS_A, hrS⟩)]
        have hpos : 0 < (A.filter fun X => r ∈ X).card :=
          Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hS_A, hrS⟩⟩
        omega
      · have h1 : A'.filter (fun X => r ∈ X) = A.filter (fun X => r ∈ X) := by
          ext X
          simp only [A', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨_, hXA⟩, hrX⟩
            · rcases Finset.mem_insert.mp hrX with h | h
              · exact False.elim (hrq h)
              · exact False.elim (hrS (Finset.mem_erase.mp h).2)
            · exact ⟨hXA, hrX⟩
          · rintro ⟨hXA, hrX⟩
            have hne : X ≠ S := fun heq => hrS (heq ▸ hrX)
            exact ⟨Or.inr ⟨hne, hXA⟩, hrX⟩
        unfold deg; rw [h1]
    -- Compare `energy A' < energy A`, contradicting minimality of `A`!
    have hsplit_e : ∀ B : Finset (Finset (Fin m)),
        energy B = deg B p * deg B p + deg B q * deg B q +
          ∑ r ∈ (Finset.univ.erase p).erase q, deg B r * deg B r := by
      intro B
      unfold energy
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      have hq_mem : q ∈ (Finset.univ : Finset (Fin m)).erase p :=
        Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
      rw [← Finset.add_sum_erase _ _ hq_mem]
      ring
    have hsum_eq : ∑ r ∈ (Finset.univ.erase p).erase q, deg A' r * deg A' r =
        ∑ r ∈ (Finset.univ.erase p).erase q, deg A r * deg A r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
      have hrp : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      rw [hdeg_other r hrp hrq]
    have hmin_le := hA_min A' hA'_Cands
    rw [hsplit_e A, hsplit_e A', hsum_eq] at hmin_le
    nlinarith
  -- Double-counting: `∑ q, deg A q = k * h`!
  have hdouble : ∑ q : Fin m, deg A q = k * h := by
    calc ∑ q : Fin m, (A.filter fun S => q ∈ S).card
        = ∑ q : Fin m, ∑ S ∈ A, if q ∈ S then 1 else 0 := by
          refine Finset.sum_congr rfl fun q _ => by rw [Finset.card_filter]
      _ = ∑ S ∈ A, ∑ q : Fin m, if q ∈ S then 1 else 0 := Finset.sum_comm
      _ = ∑ S ∈ A, S.card := by
          refine Finset.sum_congr rfl fun S _ => by rw [← Finset.card_filter]; simp
      _ = ∑ _S ∈ A, h := Finset.sum_congr rfl fun S hS => (Finset.mem_powersetCard.mp (hA_sub hS)).2
      _ = k * h := by rw [Finset.sum_const, smul_eq_mul, hA_card]
  -- Deduce `deg A q ≤ (k + 1) / 2` (equivalently `k / 2 ≤ k - deg A q`) for every `q`!
  have hdeg_le : ∀ q : Fin m, deg A q + k / 2 ≤ k := by
    intro q
    by_contra hgt
    have hge : k - k / 2 + 1 ≤ deg A q := by omega
    have hge_all : ∀ r : Fin m, k - k / 2 ≤ deg A r := fun r => by
      have := hdeg_diff q r; omega
    -- Sum `deg A r` over `r : Fin m`: strictly exceeds `m * (k - k / 2) ≥ k * h`!
    have hsum_gt : m * (k - k / 2) < ∑ r : Fin m, deg A r := by
      have h1 : ∑ r ∈ (Finset.univ : Finset (Fin m)).erase q, (k - k / 2) ≤
          ∑ r ∈ (Finset.univ : Finset (Fin m)).erase q, deg A r :=
        Finset.sum_le_sum fun r _ => hge_all r
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ q),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
      have hm_pos : 1 ≤ m := by omega
      have hmul_split : (m - 1) * (k - k / 2) + (k - k / 2) = m * (k - k / 2) := by
        calc (m - 1) * (k - k / 2) + (k - k / 2)
            = (m - 1 + 1) * (k - k / 2) := (Nat.succ_mul (m - 1) _).symm
          _ = m * (k - k / 2) := by rw [Nat.sub_add_cancel hm_pos]
      omega
    -- Meanwhile `k * h ≤ m * (k - k / 2)` because `2 * h ≤ m` and `k ≤ 2 * (k - k / 2)`!
    have hkh : k * h ≤ m * (k - k / 2) := by
      have h2h : 2 * h ≤ m := Nat.mul_div_le m 2
      have h2k : k ≤ 2 * (k - k / 2) := by omega
      nlinarith
    omega
  -- Package `A` as an indexed `Fin k → Finset (Fin m)` via `Fintype.equivFinOfCardEq`.
  let eA : Fin k ≃ { S : Finset (Fin m) // S ∈ A } :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hA_card)).symm
  refine ⟨⟨fun j => (eA j).1, fun j₁ j₂ heq => eA.injective (Subtype.ext heq),
    fun j => (Finset.mem_powersetCard.mp (hA_sub (eA j).2)).2, fun q => ?_⟩⟩
  have hfilt : (Finset.univ.filter fun j : Fin k => q ∉ (eA j).1).card + deg A q = k := by
    have hcompl : (Finset.univ.filter fun j : Fin k => q ∈ (eA j).1).card = deg A q := by
      unfold deg
      refine Finset.card_bij (fun j _ => (eA j).1) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨(eA j).2, (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ heq; exact eA.injective (Subtype.ext heq)
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSA, hqS⟩
        refine ⟨eA.symm ⟨S, hSA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa using hqS
        · simp
    rw [← hcompl]
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin k => q ∉ (eA j).1)
        (Finset.univ.filter fun j : Fin k => q ∈ (eA j).1) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (Finset.univ.filter fun j : Fin k => q ∉ (eA j).1) ∪
        (Finset.univ.filter fun j : Fin k => q ∈ (eA j).1) = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      tauto
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  have := hdeg_le q
  omega

/-- Yan's standard `n`-state, `k`-acceptance-set full `NGBW` `FB_{n,k}` constructed from a
`BalancedAcceptFamily n k` (Yan 2008, §5.1): initial states are the `n - 1` main states, and
`accState hn` (`s_nf`) belongs to no acceptance set `F_j`. -/
abbrev yanFullNGBW {n k : ℕ} (_hn : 1 < n) (fam : BalancedAcceptFamily n k) :
    NGBW (FullRel n) k :=
  fullNGBW n k
    (fun q => decide (q.val < n - 1))
    (fun j q => if h : q.val < n - 1 then decide (⟨q.val, h⟩ ∈ fam.sets j) else false)

/-- Repeat a finite word `u` exactly `c` times. -/
def repeatWord {α : Type} (u : List α) : ℕ → List α
  | 0 => []
  | c + 1 => u ++ repeatWord u c

/-- Any positive repetition of a nonempty word `u` is nonempty. -/
theorem repeatWord_ne_nil {α : Type} {u : List α} (hu : u ≠ []) {c : ℕ} (hc : 0 < c) :
    repeatWord u c ≠ [] := by
  cases c with
  | zero => omega
  | succ c =>
    intro h; exact hu (List.append_eq_nil_iff.mp h).1

/-- A finite nonempty word `u` is a *GC-segment* for an `NGBW` `A` if `u^ω ∉ A.lang`
(Yan 2008, §5.2). -/
def IsGCSegment {α : Type} {k : ℕ} (A : NGBW α k) (u : List α) : Prop :=
  ∃ hu : u ≠ [], lassoWord [] u hu ∉ A.lang

/-- Two nonempty words `u, v` *conflict* for an `NGBW` `A` if for all `k₀` and all `k₁, k₂ > 0`,
`u^{k₀} (u^{k₁} v^{k₂})^ω ∈ A.lang` (Yan 2008, §5.2). -/
def ConflictingSegments {α : Type} {k : ℕ} (A : NGBW α k) (u v : List α) : Prop :=
  ∀ (k₀ k₁ k₂ : ℕ) (_h1 : 0 < k₁) (_h2 : 0 < k₂)
    (hne : repeatWord u k₁ ++ repeatWord v k₂ ≠ []),
    lassoWord (repeatWord u k₀) (repeatWord u k₁ ++ repeatWord v k₂) hne ∈ A.lang

/-- A *conflict set* for `A : NGBW α k` is a finite set `W` of pairwise conflicting GC-segments
(Yan 2008, Definition 5.2). -/
def IsConflictSet {α : Type} {k : ℕ} (A : NGBW α k) (W : Finset (List α)) : Prop :=
  (∀ u ∈ W, IsGCSegment A u) ∧
  (∀ u ∈ W, ∀ v ∈ W, u ≠ v → ConflictingSegments A u v)

/-- Helper: `FinRun` over `repeatWord u c` from a self-loop `s →_u s`. -/
private theorem nbw_finRun_repeatWord {α : Type} (B : NBW α) (u : List α) (s : Fin B.states)
    (hloop : B.FinRun u s s) (c : ℕ) :
    B.FinRun (repeatWord u c) s s := by
  induction c with
  | zero => exact rfl
  | succ c ih => exact (NBW.finRun_append B u (repeatWord u c) s s).mpr ⟨s, hloop, ih⟩

/-- **Yan (`2008`) Conflict-Set Lower Bound (`conflictSet_ngbw_complement_lower_bound`, Lemma 5.3):**
Every `NBW` recognizing the complement of `A : NGBW α k` has at least `W.card` states for any
conflict set `W` of `A`. -/
theorem conflictSet_ngbw_complement_lower_bound {α : Type} {k : ℕ} (A : NGBW α k)
    (W : Finset (List α)) (hW : IsConflictSet A W) (B : NBW α) (hcomp : B.lang = (A.lang)ᶜ) :
    W.card ≤ B.states := by
  classical
  -- For every `u ∈ W`, `B` accepts `u^ω`, so extract a looping state `s_u`, prefix `k₀`, and
  -- accepting cycle `k₁ > 0` (`start →_{u^{k₀}} s_u` and `s_u →_{u^{k₁}}^{hit} s_u`)!
  have hloop_ex : ∀ u ∈ W, ∃ (q₀ s : Fin B.states) (k₀ k₁ : ℕ),
      0 < k₁ ∧ B.start q₀ = true ∧
      B.FinRun (repeatWord u k₀) q₀ s ∧ B.FinRunHit (repeatWord u k₁) s s := by
    intro u hu
    obtain ⟨hu_ne, hnotA⟩ := hW.1 u hu
    have haccB : lassoWord [] u hu_ne ∈ B.lang := by rw [hcomp]; exact hnotA
    rcases haccB with ⟨ρ, hrun, hinf⟩
    rw [lassoWord_nil_eq_concatOmega u hu_ne] at hrun
    have hbo : ∀ j, blockOffset (fun _ => u) j = j * u.length := by
      intro j
      induction j with
      | zero => simp [blockOffset]
      | succ j ih => change blockOffset (fun _ => u) j + u.length = _; rw [ih]; ring
    have hcs : ∀ a d, concatSegs (fun _ => u) a d = repeatWord u d := by
      intro a d
      induction d generalizing a with
      | zero => rfl
      | succ d ih => simp [concatSegs, repeatWord, ih]
    obtain ⟨s, hinf_s⟩ := Finite.exists_infinite_fiber (fun j : ℕ => ρ (blockOffset (fun _ => u) j))
    have hinf_set : Set.Infinite ((fun j : ℕ => ρ (blockOffset (fun _ => u) j)) ⁻¹' {s}) :=
      Set.infinite_coe_iff.mp hinf_s
    obtain ⟨j₁, hj₁_mem⟩ := hinf_set.nonempty
    have hj₁_eq : ρ (blockOffset (fun _ => u) j₁) = s := hj₁_mem
    obtain ⟨t_acc, ht_ge, ht_acc⟩ := hinf (blockOffset (fun _ => u) j₁)
    obtain ⟨j₂, hj₂_mem, hj₂_gt⟩ := (Set.infinite_iff_exists_gt.mp hinf_set) (max j₁ (t_acc + 1))
    have hj₂_eq : ρ (blockOffset (fun _ => u) j₂) = s := hj₂_mem
    have hj₁_lt_j₂ : j₁ < j₂ := lt_of_le_of_lt (le_max_left _ _) hj₂_gt
    have ht_lt : t_acc < blockOffset (fun _ => u) j₂ := by
      rw [hbo j₂]
      have h1 : t_acc + 1 < j₂ := lt_of_le_of_lt (le_max_right _ _) hj₂_gt
      have h2 : 1 ≤ u.length := List.length_pos_of_ne_nil hu_ne
      nlinarith
    have hpref : B.FinRun (repeatWord u j₁) (ρ 0) s := by
      have hsl := sliceOmega_concatOmega_add (fun _ => u) (fun _ => hu_ne) 0 j₁
      rw [hcs 0 j₁, Nat.zero_add] at hsl
      have hfr := hrun.finRun_slice (i := blockOffset (fun _ => u) 0)
        (j := blockOffset (fun _ => u) j₁) (Nat.zero_le _)
      rw [hsl, show blockOffset (fun _ => u) 0 = 0 from rfl, hj₁_eq] at hfr
      exact hfr
    have hcyc : B.FinRunHit (repeatWord u (j₂ - j₁)) s s := by
      have hsl := sliceOmega_concatOmega_add (fun _ => u) (fun _ => hu_ne) j₁ (j₂ - j₁)
      rw [hcs j₁ (j₂ - j₁), Nat.add_sub_of_le (le_of_lt hj₁_lt_j₂)] at hsl
      have hfr := hrun.finRunHit_slice (i := blockOffset (fun _ => u) j₁)
        (j := blockOffset (fun _ => u) j₂) (t := t_acc) ht_ge (le_of_lt ht_lt) ht_acc
      rw [hsl, hj₁_eq, hj₂_eq] at hfr
      exact hfr
    exact ⟨ρ 0, s, j₁, j₂ - j₁, by omega, hrun.1, hpref, hcyc⟩
  -- Pick the looping state `stateOf u : Fin B.states` for each `u ∈ W` and show it is injective!
  let stateOf (u : { x : List α // x ∈ W }) : Fin B.states :=
    Classical.choose (Classical.choose_spec (hloop_ex u.1 u.2))
  have hinj : Function.Injective stateOf := by
    intro u v heq
    by_contra hne_uv
    have hne_val : u.1 ≠ v.1 := fun h => hne_uv (Subtype.ext h)
    set q₀u := Classical.choose (hloop_ex u.1 u.2)
    set su := stateOf u
    have hspec_u := Classical.choose_spec (Classical.choose_spec (hloop_ex u.1 u.2))
    obtain ⟨k₀u, k₁u, hk₁u_pos, hstart_u, hpref_u, hcyc_u⟩ := hspec_u
    have hspec_v := Classical.choose_spec (Classical.choose_spec (hloop_ex v.1 v.2))
    obtain ⟨k₀v, k₁v, hk₁v_pos, _, _, hcyc_v⟩ := hspec_v
    have hsu_eq_sv : su = stateOf v := heq
    have hcyc_v' : B.FinRunHit (repeatWord v.1 k₁v) su su := by
      simpa [stateOf, hsu_eq_sv] using hcyc_v
    have hne_loop : repeatWord u.1 k₁u ++ repeatWord v.1 k₁v ≠ [] := by
      intro h
      exact repeatWord_ne_nil (hW.1 u.1 u.2).1 hk₁u_pos (List.append_eq_nil_iff.mp h).1
    have hB_cyc : B.FinRunHit (repeatWord u.1 k₁u ++ repeatWord v.1 k₁v) su su :=
      (NBW.finRunHit_append B _ _ su su).mpr ⟨su, Or.inl ⟨hcyc_u, hcyc_v'.toFinRun⟩⟩
    have hB_acc : lassoWord (repeatWord u.1 k₀u) (repeatWord u.1 k₁u ++ repeatWord v.1 k₁v) hne_loop ∈ B.lang :=
      nbw_accepts_lassoWord B hne_loop hstart_u hpref_u hB_cyc
    have hA_acc : lassoWord (repeatWord u.1 k₀u) (repeatWord u.1 k₁u ++ repeatWord v.1 k₁v) hne_loop ∈ A.lang :=
      hW.2 u.1 u.2 v.1 v.2 hne_val k₀u k₁u k₁v hk₁u_pos hk₁v_pos hne_loop
    rw [hcomp] at hB_acc
    exact hB_acc hA_acc
  have hcard := Fintype.card_le_of_injective stateOf hinj
  simpa [Fintype.card_coe, Fintype.card_fin] using hcard

/-- A *pseudo generalized co-Büchi level ranking* (`PGCLRanking`, Yan 2008 §5.3) for a balanced
acceptance family `fam`: a bijection `f : Perm (Fin (n - 1))` paired with a witness choice
`g q : { j : Fin k // q ∉ fam.sets j }` for every main state `q : Fin (n - 1)`. -/
abbrev PGCLRanking {n k : ℕ} (fam : BalancedAcceptFamily n k) : Type :=
  Equiv.Perm (Fin (n - 1)) × ((q : Fin (n - 1)) → { j : Fin k // q ∉ fam.sets j })

/-- Exact cardinality lower bound on `PGCLRanking fam`:
`(n - 1)! * (k / 2) ^ (n - 1) ≤ Fintype.card (PGCLRanking fam)` (Yan 2008, §5.3). -/
theorem pgclRanking_card_ge {n k : ℕ} (fam : BalancedAcceptFamily n k) :
    (n - 1).factorial * (k / 2) ^ (n - 1) ≤ Fintype.card (PGCLRanking fam) := by
  classical
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_pi]
  refine Nat.mul_le_mul_left _ ?_
  calc (k / 2) ^ (n - 1)
      = ∏ _q : Fin (n - 1), (k / 2) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ q : Fin (n - 1), Fintype.card { j : Fin k // q ∉ fam.sets j } := by
        refine Finset.prod_le_prod fun q _ => ?_
        have hcard : Fintype.card { j : Fin k // q ∉ fam.sets j } =
            (Finset.univ.filter fun j : Fin k => q ∉ fam.sets j).card := by
          rw [Fintype.card_subtype]
        rw [hcard]
        exact fam.balanced q

private theorem yanFullNGBW_accept_main {n k : ℕ} (hn : 1 < n) (fam : BalancedAcceptFamily n k)
    (j : Fin k) (r : Fin (n - 1)) :
    (yanFullNGBW hn fam).accept j (mainState hn r) = true ↔ r ∈ fam.sets j := by
  simp [yanFullNGBW, fullNGBW, mainState, r.isLt]

private theorem yanFullNGBW_accept_acc {n k : ℕ} (hn : 1 < n) (fam : BalancedAcceptFamily n k)
    (j : Fin k) :
    (yanFullNGBW hn fam).accept j (accState hn) = false := by
  simp [yanFullNGBW, fullNGBW, accState]

private theorem yanFullNGBW_finRun_append {n k : ℕ} (hn : 1 < n) (fam : BalancedAcceptFamily n k)
    (u v : List (FullRel n)) (x y : Fin n) :
    (yanFullNGBW hn fam).FinRun (u ++ v) x y ↔
      ∃ z : Fin n, (yanFullNGBW hn fam).FinRun u x z ∧ (yanFullNGBW hn fam).FinRun v z y :=
  ngbw_finRun_append (yanFullNGBW hn fam) u v x y

private theorem yanFullNGBW_finRun_two {n k : ℕ} (hn : 1 < n) (fam : BalancedAcceptFamily n k)
    (a b : FullRel n) (x y : Fin n) :
    (yanFullNGBW hn fam).FinRun [a, b] x y ↔
      ∃ z : Fin n, a x z = true ∧ b z y = true := by
  simp [NGBW.FinRun, yanFullNGBW, fullNGBW]

private theorem yanFullNGBW_finRunHit_two {n k : ℕ} (hn : 1 < n) (fam : BalancedAcceptFamily n k)
    (j : Fin k) (a b : FullRel n) (x y : Fin n) :
    (yanFullNGBW hn fam).FinRunHit j [a, b] x y ↔
      ∃ z : Fin n, a x z = true ∧ b z y = true ∧
        ((yanFullNGBW hn fam).accept j x = true ∨ (yanFullNGBW hn fam).accept j z = true ∨
          (yanFullNGBW hn fam).accept j y = true) := by
  simp only [NGBW.FinRunHit, NGBW.FinRun, yanFullNGBW, fullNGBW]
  exact ⟨fun ⟨z, hxz, h⟩ => by
      rcases h with ⟨hxj, z', hzy, rfl⟩ | ⟨z', hzy, ⟨hzj, rfl⟩ | ⟨rfl, hyj⟩⟩
      · exact ⟨z, hxz, hzy, Or.inl hxj⟩
      · exact ⟨z, hxz, hzy, Or.inr (Or.inl hzj)⟩
      · exact ⟨z, hxz, hzy, Or.inr (Or.inr hyj)⟩,
    fun ⟨z, hxz, hzy, h⟩ => by
      rcases h with hxj | hzj | hyj
      · exact ⟨z, hxz, Or.inl ⟨hxj, y, hzy, rfl⟩⟩
      · exact ⟨z, hxz, Or.inr ⟨y, hzy, Or.inl ⟨hzj, rfl⟩⟩⟩
      · exact ⟨z, hxz, Or.inr ⟨y, hzy, Or.inr ⟨rfl, hyj⟩⟩⟩⟩

private def pgclId {n : ℕ} (hn : 1 < n) : List (FullRel n) :=
  [fun x y => decide (∃ r : Fin (n - 1), x = mainState hn r ∧ y = mainState hn r)]

private theorem pgclId_finRun {n k : ℕ} (hn : 1 < n) (fam : BalancedAcceptFamily n k) (x y : Fin n) :
    ((yanFullNGBW hn fam).FinRun (pgclId hn) x y ↔
      ∃ r : Fin (n - 1), x = mainState hn r ∧ y = mainState hn r) ∧
    (∀ j : Fin k, (yanFullNGBW hn fam).FinRunHit j (pgclId hn) x y ↔
      ∃ r : Fin (n - 1), x = mainState hn r ∧ y = mainState hn r ∧ r ∈ fam.sets j) := by
  unfold pgclId
  constructor
  · simp [NGBW.FinRun, yanFullNGBW, fullNGBW]
  · intro j
    simp only [NGBW.FinRunHit, NGBW.FinRun]
    have hstep : ∀ a b : Fin n,
        (yanFullNGBW hn fam).step a
          (fun x y => decide (∃ r : Fin (n - 1), x = mainState hn r ∧ y = mainState hn r)) b = true ↔
        ∃ r : Fin (n - 1), a = mainState hn r ∧ b = mainState hn r := by
      intro a b; simp [yanFullNGBW, fullNGBW]
    constructor
    · rintro ⟨z, hxz, ⟨hxj, rfl⟩ | ⟨rfl, hzj⟩⟩
      · obtain ⟨r, rfl, rfl⟩ := (hstep _ _).mp hxz
        exact ⟨r, rfl, rfl, (yanFullNGBW_accept_main hn fam j r).mp hxj⟩
      · obtain ⟨r, rfl, rfl⟩ := (hstep _ _).mp hxz
        exact ⟨r, rfl, rfl, (yanFullNGBW_accept_main hn fam j r).mp hzj⟩
    · rintro ⟨r, rfl, rfl, hrj⟩
      exact ⟨mainState hn r, (hstep _ _).mpr ⟨r, rfl, rfl⟩,
        Or.inl ⟨(yanFullNGBW_accept_main hn fam j r).mpr hrj, rfl⟩⟩

private def pgclDetour1 {n : ℕ} (hn : 1 < n) (p s : Fin (n - 1)) : FullRel n :=
  fun x y =>
    decide ((∃ r : Fin (n - 1), r ≠ p ∧ r ≠ s ∧ x = mainState hn r ∧ y = mainState hn r) ∨
      (x = mainState hn p ∧ y = mainState hn s) ∨
      (x = mainState hn s ∧ y = accState hn))

private def pgclDetour2 {n : ℕ} (hn : 1 < n) (p s : Fin (n - 1)) : FullRel n :=
  fun x y =>
    decide ((∃ r : Fin (n - 1), r ≠ p ∧ r ≠ s ∧ x = mainState hn r ∧ y = mainState hn r) ∨
      (x = mainState hn s ∧ y = mainState hn p) ∨
      (x = accState hn ∧ y = mainState hn s))

/-- Two-letter `FullRel n` detour gadget sending main state `p ↦ s ↦ p` (with `s ↦ s_nf ↦ s`
and identity on all other main states, killing `s_nf` on letter 1). -/
private def pgclDetour {n : ℕ} (hn : 1 < n) (p s : Fin (n - 1)) : List (FullRel n) :=
  [pgclDetour1 hn p s, pgclDetour2 hn p s]

private def pgclDrop1 {n : ℕ} (hn : 1 < n) (p s : Fin (n - 1)) : FullRel n :=
  fun x y =>
    decide ((∃ r : Fin (n - 1), r ≠ s ∧ x = mainState hn r ∧ y = mainState hn r) ∨
      (x = mainState hn p ∧ y = mainState hn s) ∨
      (x = mainState hn s ∧ y = accState hn))

private def pgclDrop2 {n : ℕ} (hn : 1 < n) (q s : Fin (n - 1)) : FullRel n :=
  fun x y =>
    decide ((∃ r : Fin (n - 1), r ≠ s ∧ x = mainState hn r ∧ y = mainState hn r) ∨
      (x = mainState hn s ∧ y = mainState hn q) ∨
      (x = accState hn ∧ y = mainState hn s))

/-- Two-letter `FullRel n` drop gadget sending `p ↦ s ↦ q` while allowing every main state
`r` to stay at `r` via `s ↦ s_nf ↦ s` (Yan 2008, §5.3 `v_r`). -/
private def pgclDrop {n : ℕ} (hn : 1 < n) (p q s : Fin (n - 1)) : List (FullRel n) :=
  [pgclDrop1 hn p s, pgclDrop2 hn q s]

/-- Exact characterization of `pgclDetour` on `yanFullNGBW`: for `p ≠ s`, it is strictly the
identity on main states; `p` visits `{p, s}` (so hits `F_j` iff `p ∈ F_j ∨ s ∈ F_j`), and every
other main state `r ≠ p` visits only `{r, s_nf}` (so hits `F_j` iff `r ∈ F_j`). -/
private theorem pgclDetour_finRun {n k : ℕ} (hn : 1 < n) (fam : BalancedAcceptFamily n k)
    {p s : Fin (n - 1)} (hps : p ≠ s) (x y : Fin n) :
    ((yanFullNGBW hn fam).FinRun (pgclDetour hn p s) x y ↔
      ∃ r : Fin (n - 1), x = mainState hn r ∧ y = mainState hn r) ∧
    (∀ j : Fin k, (yanFullNGBW hn fam).FinRunHit j (pgclDetour hn p s) x y ↔
      ∃ r : Fin (n - 1), x = mainState hn r ∧ y = mainState hn r ∧
        (r ∈ fam.sets j ∨ (r = p ∧ s ∈ fam.sets j))) := by
  unfold pgclDetour
  have h1 : ∀ a b : Fin n, pgclDetour1 hn p s a b = true ↔
      (∃ r : Fin (n - 1), r ≠ p ∧ r ≠ s ∧ a = mainState hn r ∧ b = mainState hn r) ∨
      (a = mainState hn p ∧ b = mainState hn s) ∨
      (a = mainState hn s ∧ b = accState hn) := fun a b => by simp [pgclDetour1]
  have h2 : ∀ a b : Fin n, pgclDetour2 hn p s a b = true ↔
      (∃ r : Fin (n - 1), r ≠ p ∧ r ≠ s ∧ a = mainState hn r ∧ b = mainState hn r) ∨
      (a = mainState hn s ∧ b = mainState hn p) ∨
      (a = accState hn ∧ b = mainState hn s) := fun a b => by simp [pgclDetour2]
  constructor
  · rw [yanFullNGBW_finRun_two]
    simp only [h1, h2]
    constructor
    · rintro ⟨z, hxz, hzy⟩
      rcases hxz with ⟨r, hrp, hrs, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hzy with ⟨r', _, _, hmr, rfl⟩ | ⟨hms, _⟩ | ⟨hacc, _⟩
        · have e := mainState_injective hn hmr; subst e; exact ⟨r, rfl, rfl⟩
        · exact False.elim (hrs (mainState_injective hn hms))
        · exact False.elim (mainState_ne_accState hn r hacc)
      · rcases hzy with ⟨r', _, hrs, hmr, _⟩ | ⟨_, rfl⟩ | ⟨hacc, _⟩
        · exact False.elim (hrs (mainState_injective hn hmr).symm)
        · exact ⟨p, rfl, rfl⟩
        · exact False.elim (mainState_ne_accState hn s hacc)
      · rcases hzy with ⟨r', _, _, hmr, _⟩ | ⟨hms, _⟩ | ⟨_, rfl⟩
        · exact False.elim (mainState_ne_accState hn r' hmr.symm)
        · exact False.elim (mainState_ne_accState hn s hms.symm)
        · exact ⟨s, rfl, rfl⟩
    · rintro ⟨r, rfl, rfl⟩
      by_cases hrp : r = p
      · subst hrp
        exact ⟨mainState hn s, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · by_cases hrs : r = s
        · subst hrs
          exact ⟨accState hn, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
        · exact ⟨mainState hn r, Or.inl ⟨r, hrp, hrs, rfl, rfl⟩, Or.inl ⟨r, hrp, hrs, rfl, rfl⟩⟩
  · intro j
    rw [yanFullNGBW_finRunHit_two]
    simp only [h1, h2]
    constructor
    · rintro ⟨z, hxz, hzy, hhit⟩
      rcases hxz with ⟨r, hrp, hrs, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hzy with ⟨r', _, _, hmr, rfl⟩ | ⟨hms, _⟩ | ⟨hacc, _⟩
        · have e := mainState_injective hn hmr; subst e
          rcases hhit with h | h | h <;>
            exact ⟨r, rfl, rfl, Or.inl ((yanFullNGBW_accept_main hn fam j r).mp h)⟩
        · exact False.elim (hrs (mainState_injective hn hms))
        · exact False.elim (mainState_ne_accState hn r hacc)
      · rcases hzy with ⟨r', _, hrs, hmr, _⟩ | ⟨_, rfl⟩ | ⟨hacc, _⟩
        · exact False.elim (hrs (mainState_injective hn hmr).symm)
        · rcases hhit with h | h | h
          · exact ⟨p, rfl, rfl, Or.inl ((yanFullNGBW_accept_main hn fam j p).mp h)⟩
          · exact ⟨p, rfl, rfl, Or.inr ⟨rfl, (yanFullNGBW_accept_main hn fam j s).mp h⟩⟩
          · exact ⟨p, rfl, rfl, Or.inl ((yanFullNGBW_accept_main hn fam j p).mp h)⟩
        · exact False.elim (mainState_ne_accState hn s hacc)
      · rcases hzy with ⟨r', _, _, hmr, _⟩ | ⟨hms, _⟩ | ⟨_, rfl⟩
        · exact False.elim (mainState_ne_accState hn r' hmr.symm)
        · exact False.elim (mainState_ne_accState hn s hms.symm)
        · rcases hhit with h | h | h
          · exact ⟨s, rfl, rfl, Or.inl ((yanFullNGBW_accept_main hn fam j s).mp h)⟩
          · exact False.elim (Bool.false_ne_true ((yanFullNGBW_accept_acc hn fam j).symm.trans h))
          · exact ⟨s, rfl, rfl, Or.inl ((yanFullNGBW_accept_main hn fam j s).mp h)⟩
    · rintro ⟨r, rfl, rfl, hrj | ⟨rfl, hsj⟩⟩
      · by_cases hrp : r = p
        · subst hrp
          exact ⟨mainState hn s, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩),
            Or.inl ((yanFullNGBW_accept_main hn fam j r).mpr hrj)⟩
        · by_cases hrs : r = s
          · subst hrs
            exact ⟨accState hn, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩),
              Or.inl ((yanFullNGBW_accept_main hn fam j r).mpr hrj)⟩
          · exact ⟨mainState hn r, Or.inl ⟨r, hrp, hrs, rfl, rfl⟩, Or.inl ⟨r, hrp, hrs, rfl, rfl⟩,
              Or.inl ((yanFullNGBW_accept_main hn fam j r).mpr hrj)⟩
      · exact ⟨mainState hn s, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩),
          Or.inr (Or.inl ((yanFullNGBW_accept_main hn fam j s).mpr hsj))⟩

/-- Exact characterization of `pgclDrop` on `yanFullNGBW`: for `p ≠ s`, every main state stays at
itself (visiting only `{r, s_nf}`), and `p` additionally transitions to `q` while visiting `s`! -/
private theorem pgclDrop_finRun {n k : ℕ} (hn : 1 < n) (fam : BalancedAcceptFamily n k)
    {p q s : Fin (n - 1)} (_hps : p ≠ s) (x y : Fin n) :
    ((yanFullNGBW hn fam).FinRun (pgclDrop hn p q s) x y ↔
      (∃ r : Fin (n - 1), x = mainState hn r ∧ y = mainState hn r) ∨
      (x = mainState hn p ∧ y = mainState hn q)) ∧
    (∀ j : Fin k, (yanFullNGBW hn fam).FinRunHit j (pgclDrop hn p q s) x y ↔
      (∃ r : Fin (n - 1), x = mainState hn r ∧ y = mainState hn r ∧ r ∈ fam.sets j) ∨
      (x = mainState hn p ∧ y = mainState hn q ∧
        (p ∈ fam.sets j ∨ s ∈ fam.sets j ∨ q ∈ fam.sets j))) := by
  unfold pgclDrop
  have h1 : ∀ a b : Fin n, pgclDrop1 hn p s a b = true ↔
      (∃ r : Fin (n - 1), r ≠ s ∧ a = mainState hn r ∧ b = mainState hn r) ∨
      (a = mainState hn p ∧ b = mainState hn s) ∨
      (a = mainState hn s ∧ b = accState hn) := fun a b => by simp [pgclDrop1]
  have h2 : ∀ a b : Fin n, pgclDrop2 hn q s a b = true ↔
      (∃ r : Fin (n - 1), r ≠ s ∧ a = mainState hn r ∧ b = mainState hn r) ∨
      (a = mainState hn s ∧ b = mainState hn q) ∨
      (a = accState hn ∧ b = mainState hn s) := fun a b => by simp [pgclDrop2]
  constructor
  · rw [yanFullNGBW_finRun_two]
    simp only [h1, h2]
    constructor
    · rintro ⟨z, hxz, hzy⟩
      rcases hxz with ⟨r, hrs, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hzy with ⟨r', _, hmr, rfl⟩ | ⟨hms, _⟩ | ⟨hacc, _⟩
        · have e := mainState_injective hn hmr; subst e; exact Or.inl ⟨r, rfl, rfl⟩
        · exact False.elim (hrs (mainState_injective hn hms))
        · exact False.elim (mainState_ne_accState hn r hacc)
      · rcases hzy with ⟨r', hrs, hmr, _⟩ | ⟨_, rfl⟩ | ⟨hacc, _⟩
        · exact False.elim (hrs (mainState_injective hn hmr).symm)
        · exact Or.inr ⟨rfl, rfl⟩
        · exact False.elim (mainState_ne_accState hn s hacc)
      · rcases hzy with ⟨r', _, hmr, _⟩ | ⟨hms, _⟩ | ⟨_, rfl⟩
        · exact False.elim (mainState_ne_accState hn r' hmr.symm)
        · exact False.elim (mainState_ne_accState hn s hms.symm)
        · exact Or.inl ⟨s, rfl, rfl⟩
    · rintro (⟨r, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · by_cases hrs : r = s
        · subst hrs
          exact ⟨accState hn, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
        · exact ⟨mainState hn r, Or.inl ⟨r, hrs, rfl, rfl⟩, Or.inl ⟨r, hrs, rfl, rfl⟩⟩
      · exact ⟨mainState hn s, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · intro j
    rw [yanFullNGBW_finRunHit_two]
    simp only [h1, h2]
    constructor
    · rintro ⟨z, hxz, hzy, hhit⟩
      rcases hxz with ⟨r, hrs, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hzy with ⟨r', _, hmr, rfl⟩ | ⟨hms, _⟩ | ⟨hacc, _⟩
        · have e := mainState_injective hn hmr; subst e
          rcases hhit with h | h | h <;>
            exact Or.inl ⟨r, rfl, rfl, (yanFullNGBW_accept_main hn fam j r).mp h⟩
        · exact False.elim (hrs (mainState_injective hn hms))
        · exact False.elim (mainState_ne_accState hn r hacc)
      · rcases hzy with ⟨r', hrs, hmr, _⟩ | ⟨_, rfl⟩ | ⟨hacc, _⟩
        · exact False.elim (hrs (mainState_injective hn hmr).symm)
        · rcases hhit with h | h | h
          · exact Or.inr ⟨rfl, rfl, Or.inl ((yanFullNGBW_accept_main hn fam j p).mp h)⟩
          · exact Or.inr ⟨rfl, rfl, Or.inr (Or.inl ((yanFullNGBW_accept_main hn fam j s).mp h))⟩
          · exact Or.inr ⟨rfl, rfl, Or.inr (Or.inr ((yanFullNGBW_accept_main hn fam j q).mp h))⟩
        · exact False.elim (mainState_ne_accState hn s hacc)
      · rcases hzy with ⟨r', _, hmr, _⟩ | ⟨hms, _⟩ | ⟨_, rfl⟩
        · exact False.elim (mainState_ne_accState hn r' hmr.symm)
        · exact False.elim (mainState_ne_accState hn s hms.symm)
        · rcases hhit with h | h | h
          · exact Or.inl ⟨s, rfl, rfl, (yanFullNGBW_accept_main hn fam j s).mp h⟩
          · exact False.elim (Bool.false_ne_true ((yanFullNGBW_accept_acc hn fam j).symm.trans h))
          · exact Or.inl ⟨s, rfl, rfl, (yanFullNGBW_accept_main hn fam j s).mp h⟩
    · rintro (⟨r, rfl, rfl, hrj⟩ | ⟨rfl, rfl, hpj | hsj | hqj⟩)
      · by_cases hrs : r = s
        · subst hrs
          exact ⟨accState hn, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩),
            Or.inl ((yanFullNGBW_accept_main hn fam j r).mpr hrj)⟩
        · exact ⟨mainState hn r, Or.inl ⟨r, hrs, rfl, rfl⟩, Or.inl ⟨r, hrs, rfl, rfl⟩,
            Or.inl ((yanFullNGBW_accept_main hn fam j r).mpr hrj)⟩
      · exact ⟨mainState hn s, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩),
          Or.inl ((yanFullNGBW_accept_main hn fam j p).mpr hpj)⟩
      · exact ⟨mainState hn s, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩),
          Or.inr (Or.inl ((yanFullNGBW_accept_main hn fam j s).mpr hsj))⟩
      · exact ⟨mainState hn s, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩),
          Or.inr (Or.inr ((yanFullNGBW_accept_main hn fam j q).mpr hqj))⟩

/-- For any `fam : BalancedAcceptFamily n k` with `i ≠ j`, `fam.sets i \ fam.sets j` is nonempty
(since both have equal cardinality `(n - 1) / 2` and are distinct). -/
private theorem exists_mem_sdiff_of_ne {n k : ℕ} (fam : BalancedAcceptFamily n k)
    {i j : Fin k} (hij : i ≠ j) :
    ∃ s : Fin (n - 1), s ∈ fam.sets i ∧ s ∉ fam.sets j := by
  by_contra hnone
  push Not at hnone
  have hsub : fam.sets i ⊆ fam.sets j := hnone
  have hcard : (fam.sets i).card = (fam.sets j).card := by
    rw [fam.card_eq i, fam.card_eq j]
  exact hij (fam.injective (Finset.eq_of_subset_of_card_le hsub hcard.ge))

/-- For `1 < k ≤ C(n - 1, (n - 1)/2)`, every `fam.sets j` is nonempty (because `k > 1` forces
`(n - 1) / 2 ≥ 1`). -/
private theorem fam_sets_nonempty {n k : ℕ} (fam : BalancedAcceptFamily n k) (hk1 : 1 < k)
    (j : Fin k) : (fam.sets j).Nonempty := by
  have hpos : 0 < (n - 1) / 2 := by
    by_contra h0
    have hz : (n - 1) / 2 = 0 := by omega
    have h0' : fam.sets ⟨0, by omega⟩ = ∅ := Finset.card_eq_zero.mp (by rw [fam.card_eq, hz])
    have h1' : fam.sets ⟨1, by omega⟩ = ∅ := Finset.card_eq_zero.mp (by rw [fam.card_eq, hz])
    have heq := fam.injective (h0'.trans h1'.symm)
    have := congrArg Fin.val heq; dsimp only at this; omega
  exact Finset.card_pos.mp (by rw [fam.card_eq]; exact hpos)

/- Detour-product word `pgclVisitAll hn fam p g_p`: visits a state in `F_i \ F_{g(p)}` for every
`i ≠ g(p)` starting and ending at `p`, while keeping all other main states fixed without hitting
their avoided sets (Yan 2008, §5.3 `u_r`). -/
private noncomputable def pgclVisitAll {n k : ℕ} (hn : 1 < n) (fam : BalancedAcceptFamily n k)
    (p : Fin (n - 1)) (gp : { j : Fin k // p ∉ fam.sets j }) : List (FullRel n) :=
  (List.finRange k).flatMap fun i =>
    if hi : i = gp.1 then []
    else if p ∈ fam.sets i then pgclId hn
    else pgclDetour hn p (Classical.choose (exists_mem_sdiff_of_ne fam hi))

/-- Exact `FinRun` and `FinRunHit` behavior of `pgclVisitAll`. -/
private theorem pgclVisitAll_finRun {n k : ℕ} (hn : 1 < n) (fam : BalancedAcceptFamily n k)
    (p : Fin (n - 1)) (gp : { j : Fin k // p ∉ fam.sets j }) (hk1 : 1 < k) (x y : Fin n) :
    ((yanFullNGBW hn fam).FinRun (pgclVisitAll hn fam p gp) x y ↔
      ∃ r : Fin (n - 1), x = mainState hn r ∧ y = mainState hn r) ∧
    (∀ j : Fin k,
      (j ≠ gp.1 → (yanFullNGBW hn fam).FinRunHit j (pgclVisitAll hn fam p gp)
        (mainState hn p) (mainState hn p)) ∧
      (∀ r : Fin (n - 1), r ∉ fam.sets j → (r = p → j = gp.1) →
        ¬ (yanFullNGBW hn fam).FinRunHit j (pgclVisitAll hn fam p gp)
          (mainState hn r) (mainState hn r))) := by
  let segFor (i : Fin k) : List (FullRel n) :=
    if hi : i = gp.1 then []
    else if p ∈ fam.sets i then pgclId hn
    else pgclDetour hn p (Classical.choose (exists_mem_sdiff_of_ne fam hi))
  have hseg_spec : ∀ (i : Fin k) (_hi : i ≠ gp.1) (a b : Fin n),
      ((yanFullNGBW hn fam).FinRun (segFor i) a b ↔
        ∃ r : Fin (n - 1), a = mainState hn r ∧ b = mainState hn r) ∧
      ((yanFullNGBW hn fam).FinRunHit i (segFor i) (mainState hn p) (mainState hn p)) ∧
      (∀ (j : Fin k) (r : Fin (n - 1)), r ∉ fam.sets j → (r = p → j = gp.1) →
        ¬ (yanFullNGBW hn fam).FinRunHit j (segFor i) (mainState hn r) (mainState hn r)) := by
    intro i hi a b
    simp only [segFor, hi, ↓reduceDIte]
    by_cases hpi : p ∈ fam.sets i
    · simp only [hpi, ↓reduceIte]
      refine ⟨(pgclId_finRun hn fam a b).1,
        ((pgclId_finRun hn fam _ _).2 i).mpr ⟨p, rfl, rfl, hpi⟩, fun j r hr _ hhit => ?_⟩
      obtain ⟨r', hmr, _, hr'⟩ := ((pgclId_finRun hn fam _ _).2 j).mp hhit
      have e := mainState_injective hn hmr; subst e
      exact hr hr'
    · simp only [hpi, ↓reduceIte]
      have hs := Classical.choose_spec (exists_mem_sdiff_of_ne fam hi)
      have hps : p ≠ Classical.choose (exists_mem_sdiff_of_ne fam hi) :=
        fun h => hpi (h ▸ hs.1)
      have hdet := pgclDetour_finRun hn fam hps
      refine ⟨(hdet a b).1,
        ((hdet _ _).2 i).mpr ⟨p, rfl, rfl, Or.inr ⟨rfl, hs.1⟩⟩, fun j r hr hgp hhit => ?_⟩
      obtain ⟨r', hmr, _, hmem⟩ := ((hdet _ _).2 j).mp hhit
      have e := mainState_injective hn hmr; subst e
      rcases hmem with h | ⟨rfl, hsj⟩
      · exact hr h
      · have hjeq := hgp rfl; subst hjeq; exact hs.2 hsj
  have hL : ∀ L : List (Fin k), (∃ i ∈ L, i ≠ gp.1) →
      ∀ a b : Fin n,
        ((yanFullNGBW hn fam).FinRun (L.flatMap segFor) a b ↔
          ∃ r : Fin (n - 1), a = mainState hn r ∧ b = mainState hn r) ∧
        (∀ j : Fin k,
          (j ∈ L → j ≠ gp.1 → (yanFullNGBW hn fam).FinRunHit j (L.flatMap segFor)
            (mainState hn p) (mainState hn p)) ∧
          (∀ r : Fin (n - 1), r ∉ fam.sets j → (r = p → j = gp.1) →
            ¬ (yanFullNGBW hn fam).FinRunHit j (L.flatMap segFor)
              (mainState hn r) (mainState hn r))) := by
    intro L
    induction L with
    | nil => rintro ⟨_, h, _⟩; cases h
    | cons i L ih =>
      intro hex a b
      simp only [List.flatMap_cons]
      by_cases hi : i = gp.1
      · have hnil : segFor i = [] := by simp [segFor, hi]
        rw [hnil, List.nil_append]
        have hex' : ∃ i' ∈ L, i' ≠ gp.1 := by
          rcases hex with ⟨i', hmem, hne⟩
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact False.elim (hne hi)
          · exact ⟨i', hmem', hne⟩
        have hrec := ih hex' a b
        refine ⟨hrec.1, fun j => ⟨fun hj hne => ?_, (hrec.2 j).2⟩⟩
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact False.elim (hne hi)
        · exact (hrec.2 j).1 hj' hne
      · by_cases hexL : ∃ i' ∈ L, i' ≠ gp.1
        · have h1 := hseg_spec i hi
          have h2 := ih hexL
          constructor
          · rw [yanFullNGBW_finRun_append hn fam]
            constructor
            · rintro ⟨z, hxz, hzy⟩
              obtain ⟨r₁, rfl, rfl⟩ := (h1 a z).1.mp hxz
              obtain ⟨r₂, hmr, rfl⟩ := (h2 (mainState hn r₁) b).1.mp hzy
              have e := mainState_injective hn hmr; subst e
              exact ⟨r₁, rfl, rfl⟩
            · rintro ⟨r, rfl, rfl⟩
              exact ⟨mainState hn r, (h1 _ _).1.mpr ⟨r, rfl, rfl⟩, (h2 _ _).1.mpr ⟨r, rfl, rfl⟩⟩
          · intro j
            constructor
            · intro hj hjne
              rw [ngbw_finRunHit_append (yanFullNGBW hn fam)]
              rcases List.mem_cons.mp hj with rfl | hj'
              · exact ⟨mainState hn p, Or.inl ⟨(h1 (mainState hn p) (mainState hn p)).2.1,
                  (h2 _ _).1.mpr ⟨p, rfl, rfl⟩⟩⟩
              · exact ⟨mainState hn p, Or.inr ⟨(h1 _ _).1.mpr ⟨p, rfl, rfl⟩,
                  ((h2 (mainState hn p) (mainState hn p)).2 j).1 hj' hjne⟩⟩
            · intro r hr hgp hhit
              rw [ngbw_finRunHit_append (yanFullNGBW hn fam)] at hhit
              rcases hhit with ⟨z, ⟨hh1, hr2⟩ | ⟨hr1, hh2⟩⟩
              · obtain ⟨r₁, hmr, hmz⟩ := (h1 _ _).1.mp (ngbw_finRunHit_toFinRun hh1)
                have e := mainState_injective hn hmr; subst e
                subst hmz
                exact (h1 (mainState hn p) (mainState hn p)).2.2 j r hr hgp hh1
              · obtain ⟨r₁, hmr, hmz⟩ := (h1 _ _).1.mp hr1
                have e := mainState_injective hn hmr; subst e
                subst hmz
                exact ((h2 (mainState hn r) (mainState hn r)).2 j).2 r hr hgp hh2
        · have hLnil : L.flatMap segFor = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro i' hi'
            have hEq : i' = gp.1 := by
              by_contra hne; exact hexL ⟨i', hi', hne⟩
            simp [segFor, hEq]
          rw [hLnil, List.append_nil]
          have h1 := hseg_spec i hi
          refine ⟨(h1 a b).1, fun j => ⟨fun hj hjne => ?_, fun r hr hgp hhit => ?_⟩⟩
          · rcases List.mem_cons.mp hj with rfl | hj'
            · exact (h1 (mainState hn p) (mainState hn p)).2.1
            · exact False.elim (hexL ⟨j, hj', hjne⟩)
          · exact (h1 (mainState hn p) (mainState hn p)).2.2 j r hr hgp hhit
  have hex_all : ∃ i ∈ List.finRange k, i ≠ gp.1 := by
    by_cases h0 : (⟨0, by omega⟩ : Fin k) = gp.1
    · refine ⟨⟨1, by omega⟩, List.mem_finRange _, fun h => ?_⟩
      have := congrArg Fin.val (h.trans h0.symm); dsimp only at this; omega
    · exact ⟨⟨0, by omega⟩, List.mem_finRange _, h0⟩
  have hres := hL (List.finRange k) hex_all x y
  exact ⟨hres.1, fun j => ⟨(hres.2 j).1 (List.mem_finRange j), (hres.2 j).2⟩⟩

/- Recursive suffix `pgclSegUpTo hn fam hk1 f g R` (`u_R · v_R · u_{R-1} · ... · v_1 · u_0`) for a
`PGCLRanking fam` `(f, g)` (Yan 2008, §5.3 Lemma 5.4). -/
private noncomputable def pgclSegUpTo {n k : ℕ} (hn : 1 < n) (fam : BalancedAcceptFamily n k)
    (hk1 : 1 < k) (f : Equiv.Perm (Fin (n - 1)))
    (g : (q : Fin (n - 1)) → { j : Fin k // q ∉ fam.sets j }) :
    (R : ℕ) → R < n - 1 → List (FullRel n)
  | 0, hR =>
      let p := f.symm ⟨0, hR⟩
      pgclVisitAll hn fam p (g p)
  | r + 1, hR =>
      let p := f.symm ⟨r + 1, hR⟩
      let q := f.symm ⟨r, by omega⟩
      let s := Classical.choose (fam_sets_nonempty fam hk1 (g p).1)
      pgclVisitAll hn fam p (g p) ++ pgclDrop hn p q s ++ pgclSegUpTo hn fam hk1 f g r (by omega)

/-- Full PGCL-ranking segment `pgclSeg` for `(f, g) : PGCLRanking fam`. -/
noncomputable def pgclSeg {n k : ℕ} (hn : 1 < n) (fam : BalancedAcceptFamily n k) (hk1 : 1 < k)
    (fg : PGCLRanking fam) : List (FullRel n) :=
  pgclSegUpTo hn fam hk1 fg.1 fg.2 (n - 2) (by omega)

/-- Exact characterization of `pgclSegUpTo` on `yanFullNGBW` (Yan 2008, Lemma 5.4). -/
private theorem pgclSegUpTo_spec {n k : ℕ} (hn : 1 < n) (fam : BalancedAcceptFamily n k)
    (hk1 : 1 < k) (f : Equiv.Perm (Fin (n - 1)))
    (g : (q : Fin (n - 1)) → { j : Fin k // q ∉ fam.sets j }) :
    ∀ (R : ℕ) (hR : R < n - 1),
      pgclSegUpTo hn fam hk1 f g R hR ≠ [] ∧
      (∀ x y : Fin n, (yanFullNGBW hn fam).FinRun (pgclSegUpTo hn fam hk1 f g R hR) x y ↔
        ∃ a b : Fin (n - 1), x = mainState hn a ∧ y = mainState hn b ∧
          (a = b ∨ ((f a).val ≤ R ∧ (f b).val < (f a).val))) ∧
      (∀ a : Fin (n - 1),
        ¬ (yanFullNGBW hn fam).FinRunHit (g a).1 (pgclSegUpTo hn fam hk1 f g R hR)
            (mainState hn a) (mainState hn a)) ∧
      (∀ a : Fin (n - 1), (f a).val ≤ R → ∀ j : Fin k, j ≠ (g a).1 →
        (yanFullNGBW hn fam).FinRunHit j (pgclSegUpTo hn fam hk1 f g R hR)
          (mainState hn a) (mainState hn a)) ∧
      (∀ a b : Fin (n - 1), (f a).val ≤ R → (f b).val < (f a).val → ∀ j : Fin k,
        (yanFullNGBW hn fam).FinRunHit j (pgclSegUpTo hn fam hk1 f g R hR)
          (mainState hn a) (mainState hn b)) := by
  intro R
  induction R with
  | zero =>
    intro hR
    set p := f.symm ⟨0, hR⟩
    have hvis := pgclVisitAll_finRun hn fam p (g p) hk1
    have hdef0 : pgclSegUpTo hn fam hk1 f g 0 hR = pgclVisitAll hn fam p (g p) := rfl
    rw [hdef0]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hnil
      have hbad := (hvis (accState hn) (accState hn)).1
      rw [hnil] at hbad
      obtain ⟨r, hr, _⟩ := hbad.mp rfl
      exact mainState_ne_accState hn r hr.symm
    · intro x y
      rw [(hvis x y).1]
      constructor
      · rintro ⟨a, rfl, rfl⟩; exact ⟨a, a, rfl, rfl, Or.inl rfl⟩
      · rintro ⟨a, b, rfl, rfl, rfl | ⟨ha, hlt⟩⟩
        · exact ⟨a, rfl, rfl⟩
        · omega
    · intro a
      refine ((hvis (mainState hn a) (mainState hn a)).2 (g a).1).2 a (g a).2 ?_
      rintro rfl; rfl
    · intro a ha j hjne
      have hap : a = p := by
        apply f.injective; ext; simp [p]; omega
      subst hap
      exact ((hvis (mainState hn p) (mainState hn p)).2 j).1 hjne
    · intro a b ha hlt; omega
  | succ r ih =>
    intro hR
    obtain ⟨hne_rec, hrun_rec, hno_rec, hstay_rec, hdrop_rec⟩ := ih (by omega)
    set p := f.symm ⟨r + 1, hR⟩
    set q := f.symm ⟨r, by omega⟩
    set s := Classical.choose (fam_sets_nonempty fam hk1 (g p).1)
    have hs_mem : s ∈ fam.sets (g p).1 := Classical.choose_spec (fam_sets_nonempty fam hk1 (g p).1)
    have hps : p ≠ s := fun h => (g p).2 (h ▸ hs_mem)
    have hfp : (f p).val = r + 1 := by simp [p]
    have hfq : (f q).val = r := by simp [q]
    have hvis := pgclVisitAll_finRun hn fam p (g p) hk1
    have hdr := pgclDrop_finRun hn fam (q := q) hps
    have hdef : pgclSegUpTo hn fam hk1 f g (r + 1) hR =
        (pgclVisitAll hn fam p (g p) ++ pgclDrop hn p q s) ++ pgclSegUpTo hn fam hk1 f g r (by omega) := rfl
    rw [hdef]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hne_rec (List.append_eq_nil_iff.mp h).2
    · intro x y
      simp only [yanFullNGBW_finRun_append hn fam, (hvis _ _).1, (hdr _ _).1, hrun_rec]
      constructor
      · rintro ⟨z₂, ⟨z₁, ⟨a, rfl, rfl⟩, ⟨a', hma, rfl⟩ | ⟨hmp, rfl⟩⟩,
          ⟨c, b, hmc, rfl, rfl | ⟨hc, hbc⟩⟩⟩
        · have e1 := mainState_injective hn hma; subst e1
          have e2 := mainState_injective hn hmc; subst e2
          exact ⟨a, a, rfl, rfl, Or.inl rfl⟩
        · have e1 := mainState_injective hn hma; subst e1
          have e2 := mainState_injective hn hmc; subst e2
          exact ⟨a, b, rfl, rfl, Or.inr ⟨by omega, hbc⟩⟩
        · have e1 := mainState_injective hn hmp; subst e1
          have e2 := mainState_injective hn hmc; subst e2
          exact ⟨p, q, rfl, rfl, Or.inr ⟨by omega, by omega⟩⟩
        · have e1 := mainState_injective hn hmp; subst e1
          have e2 := mainState_injective hn hmc; subst e2
          exact ⟨p, b, rfl, rfl, Or.inr ⟨by omega, by omega⟩⟩
      · rintro ⟨a, b, rfl, rfl, rfl | ⟨ha, hba⟩⟩
        · exact ⟨mainState hn a, ⟨mainState hn a, ⟨a, rfl, rfl⟩, Or.inl ⟨a, rfl, rfl⟩⟩,
            ⟨a, a, rfl, rfl, Or.inl rfl⟩⟩
        · by_cases har : (f a).val ≤ r
          · exact ⟨mainState hn a, ⟨mainState hn a, ⟨a, rfl, rfl⟩, Or.inl ⟨a, rfl, rfl⟩⟩,
              ⟨a, b, rfl, rfl, Or.inr ⟨har, hba⟩⟩⟩
          · have hap : a = p := by apply f.injective; ext; rw [hfp]; omega
            subst hap
            by_cases hbq : b = q
            · subst hbq
              exact ⟨mainState hn q, ⟨mainState hn p, ⟨p, rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩,
                ⟨q, q, rfl, rfl, Or.inl rfl⟩⟩
            · have hfb : (f b).val < r := by
                have hne : (f b).val ≠ r := fun h => hbq (f.injective (Fin.ext (by omega)))
                omega
              exact ⟨mainState hn q, ⟨mainState hn p, ⟨p, rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩,
                ⟨q, b, rfl, rfl, Or.inr ⟨by omega, by omega⟩⟩⟩
    · -- No hit of `g a` on `mainState a → mainState a`!
      intro a hhit
      rw [ngbw_finRunHit_append (yanFullNGBW hn fam)] at hhit
      rcases hhit with ⟨z₂, ⟨hh12, hr3⟩ | ⟨hr12, hh3⟩⟩
      · rw [ngbw_finRunHit_append (yanFullNGBW hn fam)] at hh12
        have hr3' := (hrun_rec z₂ (mainState hn a)).mp hr3
        rcases hh12 with ⟨z₁, ⟨hh1, hr2⟩ | ⟨hr1, hh2⟩⟩
        · rcases (hdr z₁ z₂).1.mp hr2 with ⟨a', hma', rfl⟩ | ⟨hmp, rfl⟩
          · rcases hr3' with ⟨c, b, hmc, hmb, hrel⟩
            rw [(mainState_injective hn hmc).symm, (mainState_injective hn hmb).symm] at hrel
            rcases hrel with hca | ⟨_, hlt⟩
            · rw [hca] at hma'
              have hma'' : z₁ = (mainState hn a : Fin (yanFullNGBW hn fam).states) := hma'
              exact ((hvis (mainState hn a) (mainState hn a)).2 (g a).1).2 a (g a).2
                (fun hap => by rw [hap]) (hma'' ▸ hh1)
            · obtain ⟨a0, hma0, hma0'⟩ :=
                (hvis (mainState hn a) z₁).1.mp (ngbw_finRunHit_toFinRun hh1)
              have hae : a = a' :=
                (mainState_injective hn hma0).trans (mainState_injective hn (hma0'.symm.trans hma'))
              rw [hae] at hlt; omega
          · rcases hr3' with ⟨c, b, hmc, hmb, hrel⟩
            obtain ⟨a0, hma0, hma0'⟩ :=
              (hvis (mainState hn a) z₁).1.mp (ngbw_finRunHit_toFinRun hh1)
            have hap : a = p :=
              (mainState_injective hn hma0).trans (mainState_injective hn (hma0'.symm.trans hmp))
            rw [(mainState_injective hn hmc).symm, (mainState_injective hn hmb).symm, hap] at hrel
            rcases hrel with heq | ⟨_, hlt⟩
            · have := congrArg (fun x => (f x).val) heq; omega
            · omega
        · obtain ⟨a0, hma0, hmz1⟩ := (hvis (mainState hn a) z₁).1.mp hr1
          rw [(mainState_injective hn hma0).symm] at hmz1; rw [hmz1] at hh2
          rcases ((hdr (mainState hn a) z₂).2 (g a).1).mp hh2 with
              ⟨r', hmr', _, hmem⟩ | ⟨hmp, hmz2, _⟩
          · rw [(mainState_injective hn hmr').symm] at hmem; exact (g a).2 hmem
          · have ep : a = p := mainState_injective hn hmp
            rw [hmz2] at hr3'
            rcases hr3' with ⟨c, b, hmc, hmb, hrel⟩
            rw [(mainState_injective hn hmc).symm, (mainState_injective hn hmb).symm.trans ep] at hrel
            rcases hrel with heq | ⟨_, hlt⟩
            · have := congrArg (fun x => (f x).val) heq; omega
            · omega
      · rw [ngbw_finRun_append (yanFullNGBW hn fam)] at hr12
        rcases hr12 with ⟨z₁, hr1, hr2⟩
        obtain ⟨a0, hma0, hmz1⟩ := (hvis (mainState hn a) z₁).1.mp hr1
        rw [(mainState_injective hn hma0).symm] at hmz1; rw [hmz1] at hr2
        rcases (hdr (mainState hn a) z₂).1.mp hr2 with ⟨r', hmr', hmz2⟩ | ⟨hmp, hmz2⟩
        · rw [(mainState_injective hn hmr').symm] at hmz2; rw [hmz2] at hh3; exact hno_rec a hh3
        · have ep : a = p := mainState_injective hn hmp
          rw [hmz2, ep] at hh3
          obtain ⟨c, b, hmc, hmb, hrel⟩ :=
            (hrun_rec (mainState hn q) (mainState hn p)).mp (ngbw_finRunHit_toFinRun hh3)
          rw [(mainState_injective hn hmc).symm, (mainState_injective hn hmb).symm] at hrel
          rcases hrel with heq | ⟨_, hlt⟩
          · have := congrArg (fun x => (f x).val) heq; omega
          · omega
    · -- Staying hit for every `j ≠ g a` when `f a ≤ r + 1`!
      intro a ha j hjne
      rw [ngbw_finRunHit_append (yanFullNGBW hn fam)]
      by_cases har : (f a).val ≤ r
      · refine ⟨mainState hn a, Or.inr ⟨?_, hstay_rec a har j hjne⟩⟩
        rw [ngbw_finRun_append (yanFullNGBW hn fam)]
        exact ⟨mainState hn a, (hvis _ _).1.mpr ⟨a, rfl, rfl⟩, (hdr _ _).1.mpr (Or.inl ⟨a, rfl, rfl⟩)⟩
      · have hap : a = p := by apply f.injective; ext; rw [hfp]; omega
        subst hap
        refine ⟨mainState hn p, Or.inl ⟨?_, (hrun_rec _ _).mpr ⟨p, p, rfl, rfl, Or.inl rfl⟩⟩⟩
        rw [ngbw_finRunHit_append (yanFullNGBW hn fam)]
        exact ⟨mainState hn p, Or.inl ⟨((hvis (mainState hn p) (mainState hn p)).2 j).1 hjne,
          (hdr _ _).1.mpr (Or.inl ⟨p, rfl, rfl⟩)⟩⟩
    · -- Dropping hit for ALL `j : Fin k` when `f b < f a ≤ r + 1`!
      intro a b ha hba j
      rw [ngbw_finRunHit_append (yanFullNGBW hn fam)]
      by_cases har : (f a).val ≤ r
      · refine ⟨mainState hn a, Or.inr ⟨?_, hdrop_rec a b har hba j⟩⟩
        rw [ngbw_finRun_append (yanFullNGBW hn fam)]
        exact ⟨mainState hn a, (hvis _ _).1.mpr ⟨a, rfl, rfl⟩, (hdr _ _).1.mpr (Or.inl ⟨a, rfl, rfl⟩)⟩
      · have hap : a = p := by apply f.injective; ext; rw [hfp]; omega
        subst hap
        have htail : (yanFullNGBW hn fam).FinRun (pgclSegUpTo hn fam hk1 f g r (by omega))
            (mainState hn q) (mainState hn b) := by
          refine (hrun_rec (mainState hn q) (mainState hn b)).mpr ?_
          by_cases hbq : b = q
          · subst hbq; exact ⟨q, q, rfl, rfl, Or.inl rfl⟩
          · have hfb : (f b).val < r := by
              have hne : (f b).val ≠ r := fun h => hbq (f.injective (Fin.ext (by omega)))
              omega
            exact ⟨q, b, rfl, rfl, Or.inr ⟨by omega, by omega⟩⟩
        refine ⟨mainState hn q, Or.inl ⟨?_, htail⟩⟩
        rw [ngbw_finRunHit_append (yanFullNGBW hn fam)]
        by_cases hj : j = (g p).1
        · subst hj
          exact ⟨mainState hn p, Or.inr ⟨(hvis _ _).1.mpr ⟨p, rfl, rfl⟩,
            ((hdr _ _).2 (g p).1).mpr (Or.inr ⟨rfl, rfl, Or.inr (Or.inl hs_mem)⟩)⟩⟩
        · exact ⟨mainState hn p, Or.inl ⟨((hvis (mainState hn p) (mainState hn p)).2 j).1 hj,
            (hdr _ _).1.mpr (Or.inr ⟨rfl, rfl⟩)⟩⟩

/-- Helper: `NGBW` acceptance of `lassoWord pref loop hloop` when `0 < k`, `pref` reaches `s`,
and `loop` visits every `j : Fin k` from `s` to `s`. -/
private theorem ngbw_accepts_lassoWord {α : Type} {k : ℕ} (hk : 0 < k) (A : NGBW α k)
    {pref loop : List α} (hloop : loop ≠ []) {q₀ s : Fin A.states} (hstart : A.start q₀ = true)
    (hpref : A.FinRun pref q₀ s) (hcyc : ∀ j : Fin k, A.FinRunHit j loop s s) :
    A.Accepts (lassoWord pref loop hloop) := by
  -- Use `A.toNBW_lang`: build an accepting lasso of `A.toNBW` using the `k`-fold loop `repeatWord loop k`!
  -- Actually, even simpler: in `A.toNBW` (states `Fin A.states × Fin k`), cycling `j = 0 → 1 → ... → k-1 → 0`
  -- across `k` copies of `loop` visits `(s, 0)` infinitely often? Let's just construct a direct run of `A`
  -- by stitching finite runs for `j = 0, 1, ..., k - 1` periodically!
  have hpl_ne : pref ++ loop ≠ [] := by
    intro h; exact hloop (List.append_eq_nil_iff.mp h).2
  let segs : ℕ → List α := fun m => match m with | 0 => pref ++ loop | _ + 1 => loop
  have hne : ∀ m, segs m ≠ [] := by intro m; cases m with | zero => exact hpl_ne | succ _ => exact hloop
  rw [lassoWord_eq_concatOmega pref loop hloop hne]
  -- Extract explicit finite-path functions from `A.FinRun` and `A.FinRunHit`!
  have hfinRun_path : ∀ (u : List α) (p q : Fin A.states), A.FinRun u p q →
      ∃ f : ℕ → Fin A.states, f 0 = p ∧ f u.length = q ∧
        ∀ i (hi : i < u.length), A.step (f i) u[i] (f (i + 1)) = true := by
    intro u
    induction u with
    | nil =>
      intro p q h; cases h
      exact ⟨fun _ => p, rfl, rfl, fun _ hi => by simp at hi⟩
    | cons a u ih =>
      intro p q ⟨p₁, hst, hrest⟩
      obtain ⟨f, hf0, hfl, hfs⟩ := ih p₁ q hrest
      refine ⟨fun i => match i with | 0 => p | i + 1 => f i, rfl, hfl, fun i hi => ?_⟩
      cases i with
      | zero => simpa [hf0] using hst
      | succ i => exact hfs i (by simpa using hi)
  have hfinRunHit_path : ∀ (j : Fin k) (u : List α) (p q : Fin A.states), A.FinRunHit j u p q →
      ∃ f : ℕ → Fin A.states, f 0 = p ∧ f u.length = q ∧
        (∀ i (hi : i < u.length), A.step (f i) u[i] (f (i + 1)) = true) ∧
        (∃ i ≤ u.length, A.accept j (f i) = true) := by
    intro j u
    induction u with
    | nil =>
      intro p q ⟨heq, hacc⟩; subst heq
      exact ⟨fun _ => p, rfl, rfl, fun _ hi => by simp at hi, 0, le_rfl, hacc⟩
    | cons a u ih =>
      intro p q ⟨p₁, hst, hchoice⟩
      rcases hchoice with ⟨hacc, hrest⟩ | hhit
      · obtain ⟨f, hf0, hfl, hfs⟩ := hfinRun_path u p₁ q hrest
        refine ⟨fun i => match i with | 0 => p | i + 1 => f i, rfl, hfl, fun i hi => ?_,
          0, Nat.zero_le _, hacc⟩
        cases i with
        | zero => simpa [hf0] using hst
        | succ i => exact hfs i (by simpa using hi)
      · obtain ⟨f, hf0, hfl, hfs, i₀, hi₀, hacc⟩ := ih p₁ q hhit
        refine ⟨fun i => match i with | 0 => p | i + 1 => f i, rfl, hfl, fun i hi => ?_,
          i₀ + 1, Nat.succ_le_succ hi₀, hacc⟩
        cases i with
        | zero => simpa [hf0] using hst
        | succ i => exact hfs i (by simpa using hi)
  have hpl_run : A.FinRun (pref ++ loop) q₀ s :=
    (ngbw_finRun_append A pref loop q₀ s).mpr ⟨s, hpref, ngbw_finRunHit_toFinRun (hcyc ⟨0, hk⟩)⟩
  obtain ⟨f0, hf0_0, hf0_end, hf0_step⟩ := hfinRun_path (pref ++ loop) q₀ s hpl_run
  choose fcyc hfcyc_0 hfcyc_end hfcyc_step hfcyc_hit using
    fun j : Fin k => hfinRunHit_path j loop s s (hcyc j)
  -- Stitch `f0` on block `0` and `fcyc ⟨m % k, _⟩` on block `m + 1`!
  have hbo_mono := blockOffset_strictMono segs hne
  have hbo_grow : ∀ m, m ≤ blockOffset segs m := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      change m + 1 ≤ blockOffset segs m + (segs m).length
      have := List.length_pos_of_ne_nil (hne m); omega
  have hloc : ∀ t, ∃ m, blockOffset segs m ≤ t ∧ t < blockOffset segs (m + 1) := by
    intro t
    have hex : ∃ m, t < blockOffset segs m := ⟨t + 1, by have := hbo_grow (t + 1); omega⟩
    let m₁ := Nat.find hex
    have hm₁_gt : t < blockOffset segs m₁ := Nat.find_spec hex
    have hm₁_pos : 0 < m₁ := by
      by_contra h0; have hm₁0 : m₁ = 0 := by omega
      rw [hm₁0] at hm₁_gt; simp [blockOffset] at hm₁_gt
    refine ⟨m₁ - 1, ?_, by simpa [Nat.sub_add_cancel hm₁_pos] using hm₁_gt⟩
    have hmin := Nat.find_min hex (show m₁ - 1 < m₁ by omega)
    omega
  have hloc_uniq : ∀ t m, blockOffset segs m ≤ t → t < blockOffset segs (m + 1) →
      Classical.choose (hloc t) = m := by
    intro t m hlo hhi
    set m' := Classical.choose (hloc t)
    have hm' : blockOffset segs m' ≤ t ∧ t < blockOffset segs (m' + 1) := Classical.choose_spec (hloc t)
    by_contra hne_m
    rcases lt_or_gt_of_ne hne_m with hlt | hgt
    · have := hbo_mono.monotone (show m' + 1 ≤ m by omega); omega
    · have := hbo_mono.monotone (show m + 1 ≤ m' by omega); omega
  let runAt (m r : ℕ) : Fin A.states :=
    match m with
    | 0 => f0 r
    | m' + 1 => fcyc ⟨m' % k, Nat.mod_lt m' hk⟩ r
  let ρ (t : ℕ) : Fin A.states :=
    let m := Classical.choose (hloc t)
    runAt m (t - blockOffset segs m)
  have hρ_at : ∀ m r, r < (segs m).length → ρ (blockOffset segs m + r) = runAt m r := by
    intro m r hr
    have hhi : blockOffset segs m + r < blockOffset segs (m + 1) := by
      change blockOffset segs m + r < blockOffset segs m + (segs m).length; omega
    have hm := hloc_uniq (blockOffset segs m + r) m (Nat.le_add_right _ _) hhi
    simp only [ρ, hm, Nat.add_sub_cancel_left]
  have hρ_end : ∀ m, runAt m (segs m).length = s := by
    intro m
    cases m with
    | zero => exact hf0_end
    | succ m' => exact hfcyc_end ⟨m' % k, Nat.mod_lt m' hk⟩
  have hρ_start_succ : ∀ m, runAt (m + 1) 0 = s := fun m => hfcyc_0 ⟨m % k, Nat.mod_lt m hk⟩
  have hseg_char : ∀ m r (hr : r < (segs m).length),
      concatOmega segs hne (blockOffset segs m + r) = (segs m)[r] :=
    fun m r hr => concatOmega_blockOffset_add segs hne m r hr
  refine ⟨ρ, ⟨?_, ?_⟩, ?_⟩
  · have h0 := hρ_at 0 0 (List.length_pos_of_ne_nil (hne 0))
    simp only [blockOffset, Nat.zero_add, runAt, hf0_0] at h0
    rw [h0]; exact hstart
  · intro t
    set m := Classical.choose (hloc t)
    have hm : blockOffset segs m ≤ t ∧ t < blockOffset segs (m + 1) := Classical.choose_spec (hloc t)
    set r := t - blockOffset segs m
    have hr_lt : r < (segs m).length := by
      have : blockOffset segs (m + 1) = blockOffset segs m + (segs m).length := rfl; omega
    have ht_eq : blockOffset segs m + r = t := by omega
    have hcur : ρ t = runAt m r := by rw [← ht_eq, hρ_at m r hr_lt]
    have hchr : concatOmega segs hne t = (segs m)[r] := by rw [← ht_eq, hseg_char m r hr_lt]
    have hstep_r : A.step (runAt m r) (segs m)[r] (runAt m (r + 1)) = true := by
      clear hcur hchr ht_eq hm
      revert hr_lt
      cases m with
      | zero => intro hr_lt; exact hf0_step r hr_lt
      | succ m' => intro hr_lt; exact hfcyc_step ⟨m' % k, Nat.mod_lt m' hk⟩ r hr_lt
    rw [hcur, hchr]
    by_cases hr1 : r + 1 < (segs m).length
    · have hnext : ρ (t + 1) = runAt m (r + 1) := by
        rw [show t + 1 = blockOffset segs m + (r + 1) by omega, hρ_at m (r + 1) hr1]
      rw [hnext]; exact hstep_r
    · have hreq : r + 1 = (segs m).length := by omega
      have ht1 : t + 1 = blockOffset segs (m + 1) := by
        change t + 1 = blockOffset segs m + (segs m).length; omega
      have hnext : ρ (t + 1) = s := by
        rw [ht1, show blockOffset segs (m + 1) = blockOffset segs (m + 1) + 0 by omega,
          hρ_at (m + 1) 0 (List.length_pos_of_ne_nil (hne (m + 1))), hρ_start_succ m]
      rw [hnext]
      rw [hreq, hρ_end m] at hstep_r
      exact hstep_r
  · intro j N
    -- Pick `m' = N * k + j.val`, so `m' % k = j.val` and `blockOffset (m' + 1) ≥ N`.
    set m' := N * k + j.val
    have hmod : (⟨m' % k, Nat.mod_lt m' hk⟩ : Fin k) = j := by
      ext; simp [m', Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt j.isLt]
    obtain ⟨i₀, hi₀_le, hi₀_acc⟩ := hfcyc_hit j
    by_cases hi₀_lt : i₀ < loop.length
    · refine ⟨blockOffset segs (m' + 1) + i₀, ?_, ?_⟩
      · have h1 := hbo_grow (m' + 1)
        have h2 : N ≤ N * k := Nat.le_mul_of_pos_right N hk
        omega
      · dsimp only
        rw [hρ_at (m' + 1) i₀ hi₀_lt]
        simp only [runAt, hmod]; exact hi₀_acc
    · have hi₀_eq : i₀ = loop.length := by omega
      rw [hi₀_eq, hfcyc_end j] at hi₀_acc
      refine ⟨blockOffset segs (m' + 2), ?_, ?_⟩
      · have h1 := hbo_grow (m' + 2)
        have h2 : N ≤ N * k := Nat.le_mul_of_pos_right N hk
        omega
      · dsimp only
        rw [show blockOffset segs (m' + 2) = blockOffset segs (m' + 2) + 0 by omega,
          hρ_at (m' + 2) 0 (List.length_pos_of_ne_nil (hne (m' + 2))), hρ_start_succ (m' + 1)]
        exact hi₀_acc

/-- Helper: `pgclSeg` is a GC-segment for `yanFullNGBW hn fam` (Yan 2008, Lemma 5.5). -/
private theorem pgclSeg_isGCSegment {n k : ℕ} (hn : 1 < n) (fam : BalancedAcceptFamily n k)
    (hk1 : 1 < k) (fg : PGCLRanking fam) :
    IsGCSegment (yanFullNGBW hn fam) (pgclSeg hn fam hk1 fg) := by
  have hspec := pgclSegUpTo_spec hn fam hk1 fg.1 fg.2 (n - 2) (by omega)
  refine ⟨hspec.1, ?_⟩
  rintro ⟨ρ, hrun, hacc⟩
  let u := pgclSeg hn fam hk1 fg
  have hu_ne : u ≠ [] := hspec.1
  have hrun' : (yanFullNGBW hn fam).IsRun (concatOmega (fun _ => u) (fun _ => hu_ne)) ρ := by
    rw [← lassoWord_nil_eq_concatOmega u hu_ne]; exact hrun
  -- Extract `mainState (st m)` at each block boundary and show `fg.1 (st m)` is non-increasing!
  have hstep_m : ∀ m, ∃ a b : Fin (n - 1),
      ρ (blockOffset (fun _ => u) m) = mainState hn a ∧
      ρ (blockOffset (fun _ => u) (m + 1)) = mainState hn b ∧
      (a = b ∨ ((fg.1 a).val ≤ n - 2 ∧ (fg.1 b).val < (fg.1 a).val)) := by
    intro m
    have hfr : (yanFullNGBW hn fam).FinRun u (ρ (blockOffset (fun _ => u) m))
        (ρ (blockOffset (fun _ => u) (m + 1))) := by
      have h1 := ngbw_finRun_slice hrun'
        (le_of_lt (blockOffset_strictMono (fun _ => u) (fun _ => hu_ne) (Nat.lt_add_one m)))
      rw [sliceOmega_concatOmega (fun _ => u) (fun _ => hu_ne) m] at h1
      exact h1
    exact (hspec.2.1 _ _).mp hfr
  choose st st' hst hst' hrel_m using hstep_m
  have hanti : ∀ m, (fg.1 (st (m + 1))).val ≤ (fg.1 (st m)).val := by
    intro m
    have eb := mainState_injective hn ((hst (m + 1)).symm.trans (hst' m))
    rw [eb]
    rcases hrel_m m with heq | ⟨_, hlt⟩
    · rw [heq]
    · omega
  -- `fg.1 (st m)` stabilizes at some `M`, so `st m = st M` for all `m ≥ M`!
  have hstab : ∃ M, ∀ m ≥ M, st m = st M := by
    let valFn (m : ℕ) := (fg.1 (st m)).val
    have hle : ∀ a b, a ≤ b → valFn b ≤ valFn a := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => exact le_rfl
      | succ d ih => exact (hanti (a + d)).trans (ih (by omega))
    let S : Set ℕ := Set.range valFn
    obtain ⟨M, hM⟩ := WellFounded.min_mem Nat.lt_wfRel.wf S ⟨valFn 0, 0, rfl⟩
    refine ⟨M, fun m hm => ?_⟩
    have h1 : valFn m ≤ valFn M := hle M m hm
    have h2 : ¬ valFn m < valFn M := by
      rw [hM]; exact WellFounded.not_lt_min Nat.lt_wfRel.wf S (x := valFn m) ⟨m, rfl⟩
    exact fg.1.injective (Fin.ext (le_antisymm h1 (not_lt.mp h2)))
  obtain ⟨M, hM⟩ := hstab
  -- `ρ` must hit `fg.2 (st M)` after `blockOffset M`, contradicting `hspec.2.2.1`!
  obtain ⟨t, ht, hacc_t⟩ := hacc (fg.2 (st M)).1 (blockOffset (fun _ => u) M)
  have hbo : ∀ j, blockOffset (fun _ => u) j = j * u.length := by
    intro j
    induction j with
    | zero => simp [blockOffset]
    | succ j ih => change blockOffset (fun _ => u) j + u.length = _; rw [ih]; ring
  have hlp : 0 < u.length := List.length_pos_of_ne_nil hu_ne
  set m := t / u.length
  have hm_ge : M ≤ m := by
    rw [hbo M] at ht
    have h1 := Nat.div_le_div_right (c := u.length) ht
    rwa [Nat.mul_div_cancel M hlp] at h1
  have hdm : u.length * m + t % u.length = t := Nat.div_add_mod t u.length
  have hmul : m * u.length = u.length * m := Nat.mul_comm _ _
  have hm_lo : blockOffset (fun _ => u) m ≤ t := by rw [hbo m]; omega
  have hm_hi : t < blockOffset (fun _ => u) (m + 1) := by
    rw [hbo (m + 1)]
    have hmod_lt : t % u.length < u.length := Nat.mod_lt t hlp
    have hsucc : (m + 1) * u.length = m * u.length + u.length := by ring
    omega
  have hhit : (yanFullNGBW hn fam).FinRunHit (fg.2 (st M)).1 u
      (mainState hn (st M)) (mainState hn (st M)) := by
    have hfr := ngbw_finRunHit_slice hrun' (fg.2 (st M)).1 hm_lo (le_of_lt hm_hi) hacc_t
    have hsl := sliceOmega_concatOmega (fun _ => u) (fun _ => hu_ne) m
    rw [hsl, hst m, hst (m + 1), hM m hm_ge, hM (m + 1) (by omega)] at hfr
    exact hfr
  exact hspec.2.2.1 (st M) hhit

/-- Distinct `PGCLRanking`s produce conflicting segments for `yanFullNGBW` (Yan 2008, Lemma 5.6). -/
private theorem pgclSeg_conflicting {n k : ℕ} (hn : 1 < n) (fam : BalancedAcceptFamily n k)
    (hk1 : 1 < k) {fg₁ fg₂ : PGCLRanking fam} (hne : fg₁ ≠ fg₂) :
    ConflictingSegments (yanFullNGBW hn fam) (pgclSeg hn fam hk1 fg₁) (pgclSeg hn fam hk1 fg₂) := by
  intro k₀ k₁ k₂ hk₁ hk₂ hloop_ne
  let A := yanFullNGBW hn fam
  let u₁ := pgclSeg hn fam hk1 fg₁
  let u₂ := pgclSeg hn fam hk1 fg₂
  have hs1 := pgclSegUpTo_spec hn fam hk1 fg₁.1 fg₁.2 (n - 2) (by omega)
  have hs2 := pgclSegUpTo_spec hn fam hk1 fg₂.1 fg₂.2 (n - 2) (by omega)
  have hstay : ∀ (u : List (FullRel n)) (a : Fin (n - 1)),
      A.FinRun u (mainState hn a) (mainState hn a) →
      ∀ c, A.FinRun (repeatWord u c) (mainState hn a) (mainState hn a) := by
    intro u a hr c
    induction c with
    | zero => exact rfl
    | succ c ih => exact (ngbw_finRun_append A u (repeatWord u c) _ _).mpr ⟨mainState hn a, hr, ih⟩
  have hstay_hit : ∀ (u : List (FullRel n)) (a b : Fin (n - 1)) (j : Fin k),
      A.FinRun u (mainState hn a) (mainState hn a) →
      A.FinRunHit j u (mainState hn a) (mainState hn b) →
      ∀ c, 0 < c → A.FinRunHit j (repeatWord u c) (mainState hn a) (mainState hn b) := by
    intro u a b j hst hh c hc
    obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
    clear hc
    induction c' with
    | zero => simpa [repeatWord] using hh
    | succ c' ih =>
      change A.FinRunHit j (u ++ repeatWord u (c' + 1)) _ _
      exact (ngbw_finRunHit_append A j u _ _ _).mpr ⟨mainState hn a, Or.inr ⟨hst, ih⟩⟩
  by_cases hf_eq : fg₁.1 = fg₂.1
  · -- Case II: `f₁ = f₂`, `g₁ ≠ g₂`. Pick `p` with `g₁ p ≠ g₂ p`!
    have hex_p : ∃ p : Fin (n - 1), (fg₁.2 p).1 ≠ (fg₂.2 p).1 := by
      by_contra hall
      push Not at hall
      apply hne
      exact Prod.ext hf_eq (funext fun p => Subtype.ext (hall p))
    obtain ⟨p, hp_ne⟩ := hex_p
    have hp_le : (fg₁.1 p).val ≤ n - 2 := by have := (fg₁.1 p).isLt; omega
    have hp_le2 : (fg₂.1 p).val ≤ n - 2 := by have := (fg₂.1 p).isLt; omega
    have hst1 : A.FinRun u₁ (mainState hn p) (mainState hn p) :=
      (hs1.2.1 _ _).mpr ⟨p, p, rfl, rfl, Or.inl rfl⟩
    have hst2 : A.FinRun u₂ (mainState hn p) (mainState hn p) :=
      (hs2.2.1 _ _).mpr ⟨p, p, rfl, rfl, Or.inl rfl⟩
    refine ngbw_accepts_lassoWord (by omega) A hloop_ne
      (by simp [A, yanFullNGBW, fullNGBW, mainState, p.isLt])
      (hstay u₁ p hst1 k₀) fun j => ?_
    rw [ngbw_finRunHit_append]
    by_cases hj1 : j = (fg₁.2 p).1
    · have hj2 : j ≠ (fg₂.2 p).1 := hj1 ▸ hp_ne
      exact ⟨mainState hn p, Or.inr ⟨hstay u₁ p hst1 k₁,
        hstay_hit u₂ p p j hst2 (hs2.2.2.2.1 p hp_le2 j hj2) k₂ hk₂⟩⟩
    · exact ⟨mainState hn p, Or.inl ⟨hstay_hit u₁ p p j hst1 (hs1.2.2.2.1 p hp_le j hj1) k₁ hk₁,
        hstay u₂ p hst2 k₂⟩⟩
  · -- Case I: `f₁ ≠ f₂` (two distinct permutations of `Fin (n - 1)`), so there is an inversion!
    have hex_inv : ∃ p q : Fin (n - 1), (fg₁.1 q).val < (fg₁.1 p).val ∧ (fg₂.1 p).val < (fg₂.1 q).val := by
      -- Since `f₁ ≠ f₂`, let `v` be the least value where `f₁⁻¹(v) ≠ f₂⁻¹(v)`.
      have hex_v : ∃ v : Fin (n - 1), fg₁.1.symm v ≠ fg₂.1.symm v := by
        by_contra hall; push Not at hall
        apply hf_eq; apply Equiv.symm_bijective.injective; exact Equiv.ext hall
      let S := Finset.univ.filter fun v : Fin (n - 1) => fg₁.1.symm v ≠ fg₂.1.symm v
      have hSne : S.Nonempty := by obtain ⟨v, hv⟩ := hex_v; exact ⟨v, by simp [S, hv]⟩
      let v := S.min' hSne
      have hv_mem : v ∈ S := Finset.min'_mem S hSne
      have hv_ne : fg₁.1.symm v ≠ fg₂.1.symm v := (Finset.mem_filter.mp hv_mem).2
      let q := fg₁.1.symm v
      let p := fg₂.1.symm v
      have h1 : (fg₁.1 q).val < (fg₁.1 p).val := by
        have hq : fg₁.1 q = v := fg₁.1.apply_symm_apply v
        have hne_p : fg₁.1 p ≠ v := fun h => hv_ne (by rw [← hq] at h; exact (fg₁.1.injective h).symm)
        have hge : v ≤ fg₁.1 p := by
          by_contra hlt
          have hlt' : fg₁.1 p < v := lt_of_not_ge hlt
          have hnotS : fg₁.1 p ∉ S := fun hm => not_lt_of_ge (Finset.min'_le S _ hm) hlt'
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotS
          have hfp_eq : p = fg₂.1.symm (fg₁.1 p) := by simpa using hnotS
          have hv_eq : v = fg₁.1 p := fg₂.1.symm.injective hfp_eq
          exact hne_p hv_eq.symm
        rw [hq]; exact lt_of_le_of_ne hge (Fin.val_ne_of_ne hne_p.symm)
      have h2 : (fg₂.1 p).val < (fg₂.1 q).val := by
        have hp : fg₂.1 p = v := fg₂.1.apply_symm_apply v
        have hne_q : fg₂.1 q ≠ v := fun h => hv_ne (by rw [← hp] at h; exact fg₂.1.injective h)
        have hge : v ≤ fg₂.1 q := by
          by_contra hlt
          have hlt' : fg₂.1 q < v := lt_of_not_ge hlt
          have hnotS : fg₂.1 q ∉ S := fun hm => not_lt_of_ge (Finset.min'_le S _ hm) hlt'
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotS
          have hfq_eq : fg₁.1.symm (fg₂.1 q) = q := by simpa using hnotS
          have hv_eq : fg₂.1 q = v := fg₁.1.symm.injective hfq_eq
          exact hne_q hv_eq
        rw [hp]; exact lt_of_le_of_ne hge (Fin.val_ne_of_ne hne_q.symm)
      exact ⟨p, q, h1, h2⟩
    obtain ⟨p, q, h1, h2⟩ := hex_inv
    have hp_le1 : (fg₁.1 p).val ≤ n - 2 := by have := (fg₁.1 p).isLt; omega
    have hq_le2 : (fg₂.1 q).val ≤ n - 2 := by have := (fg₂.1 q).isLt; omega
    have hst1 : A.FinRun u₁ (mainState hn p) (mainState hn p) :=
      (hs1.2.1 _ _).mpr ⟨p, p, rfl, rfl, Or.inl rfl⟩
    have hst2 : A.FinRun u₂ (mainState hn q) (mainState hn q) :=
      (hs2.2.1 _ _).mpr ⟨q, q, rfl, rfl, Or.inl rfl⟩
    refine ngbw_accepts_lassoWord (by omega) A hloop_ne
      (by simp [A, yanFullNGBW, fullNGBW, mainState, p.isLt])
      (hstay u₁ p hst1 k₀) fun j => ?_
    rw [ngbw_finRunHit_append]
    exact ⟨mainState hn q, Or.inl ⟨hstay_hit u₁ p q j hst1 (hs1.2.2.2.2 p q hp_le1 h1 j) k₁ hk₁,
      ngbw_finRunHit_toFinRun (hstay_hit u₂ q p j hst2 (hs2.2.2.2.2 q p hq_le2 h2 j) k₂ hk₂)⟩⟩

/-- **Yan (`2008`) & Schewe–Varghese (`2012`) Exact `NGBW` Complementation Lower Bound
(`yan_ngbw_complement_lower_bound`, Yan Theorem 5.7):**
For any `n > 1`, `1 < k`, and balanced acceptance family `fam : BalancedAcceptFamily n k`, every
`NBW` recognizing `(yanFullNGBW hn fam).langᶜ` has at least `(n - 1)! * (k / 2) ^ (n - 1)` states. -/
theorem yan_ngbw_complement_lower_bound {n k : ℕ} (hn : 1 < n) (hk1 : 1 < k)
    (fam : BalancedAcceptFamily n k) (B : NBW (FullRel n))
    (hcomp : B.lang = (yanFullNGBW hn fam).langᶜ) :
    (n - 1).factorial * (k / 2) ^ (n - 1) ≤ B.states := by
  classical
  let W : Finset (List (FullRel n)) := Finset.univ.image (pgclSeg hn fam hk1)
  have hinj : Function.Injective (pgclSeg hn fam hk1) := by
    intro fg₁ fg₂ heq
    by_contra hne
    have hgc := pgclSeg_isGCSegment hn fam hk1 fg₁
    have hconf := pgclSeg_conflicting hn fam hk1 hne
    rw [← heq] at hconf
    -- Conflicting with itself contradicts `IsGCSegment`: `u^0 (u^1 u^1)^ω = u^ω`!
    obtain ⟨hu_ne, hnot⟩ := hgc
    have h2ne : repeatWord (pgclSeg hn fam hk1 fg₁) 1 ++ repeatWord (pgclSeg hn fam hk1 fg₁) 1 ≠ [] := by
      intro h; exact repeatWord_ne_nil hu_ne (by omega) (List.append_eq_nil_iff.mp h).1
    have hmem := hconf 0 1 1 (by omega) (by omega) h2ne
    have hword_same : lassoWord (repeatWord (pgclSeg hn fam hk1 fg₁) 0)
        (repeatWord (pgclSeg hn fam hk1 fg₁) 1 ++ repeatWord (pgclSeg hn fam hk1 fg₁) 1) h2ne =
        lassoWord [] (pgclSeg hn fam hk1 fg₁) hu_ne := by
      funext t
      let u := pgclSeg hn fam hk1 fg₁
      have hu2 : repeatWord u 1 ++ repeatWord u 1 = u ++ u := by simp [repeatWord]
      have hlp : 0 < u.length := List.length_pos_of_ne_nil hu_ne
      change lassoWord [] (repeatWord u 1 ++ repeatWord u 1) h2ne t = lassoWord [] u hu_ne t
      simp only [lassoWord, List.length_nil, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
      have hlen2 : (u ++ u).length = 2 * u.length := by rw [List.length_append]; omega
      have hmod2 : (t % (2 * u.length)) % u.length = t % u.length := Nat.mod_mul_left_mod t 2 u.length
      have hlt2 : t % (2 * u.length) < 2 * u.length := Nat.mod_lt t (by omega)
      have hEqList : ∀ (l₁ l₂ : List (FullRel n)) (_hl : l₁ = l₂) (i₁ i₂ : ℕ)
          (h₁ : i₁ < l₁.length) (h₂ : i₂ < l₂.length), i₁ = i₂ → l₁[i₁]'h₁ = l₂[i₂]'h₂ := by
        rintro l _ rfl i _ h₁ h₂ rfl; rfl
      have hstep1 := hEqList (repeatWord u 1 ++ repeatWord u 1) (u ++ u) hu2
        (t % (repeatWord u 1 ++ repeatWord u 1).length) (t % (2 * u.length))
        (Nat.mod_lt t (List.length_pos_of_ne_nil h2ne)) (by rw [hlen2]; exact hlt2)
        (by rw [hu2, hlen2])
      rw [hstep1]
      by_cases hlt : t % (2 * u.length) < u.length
      · rw [List.getElem_append_left hlt]
        exact hEqList u u rfl _ _ _ _ (by rw [← hmod2, Nat.mod_eq_of_lt hlt])
      · rw [List.getElem_append_right (by omega)]
        refine hEqList u u rfl _ _ _ _ ?_
        have hsub_lt : t % (2 * u.length) - u.length < u.length := by omega
        calc t % (2 * u.length) - u.length
            = (u.length + (t % (2 * u.length) - u.length)) % u.length := by
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub_lt]
          _ = (t % (2 * u.length)) % u.length := by congr 1; omega
          _ = t % u.length := hmod2
    rw [hword_same] at hmem
    exact hnot hmem
  have hW_card : W.card = Fintype.card (PGCLRanking fam) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hW_conf : IsConflictSet (yanFullNGBW hn fam) W := by
    refine ⟨?_, ?_⟩
    · intro u hu
      obtain ⟨fg, _, rfl⟩ := Finset.mem_image.mp hu
      exact pgclSeg_isGCSegment hn fam hk1 fg
    · intro u hu v hv huv
      obtain ⟨fg₁, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨fg₂, _, rfl⟩ := Finset.mem_image.mp hv
      exact pgclSeg_conflicting hn fam hk1 (fun h => huv (congrArg _ h))
  exact (pgclRanking_card_ge fam).trans (hW_card ▸ conflictSet_ngbw_complement_lower_bound _ W hW_conf B hcomp)

/-- Existential form of the `(n - 1)! * (k / 2)^(n - 1)` `NGBW` complementation lower bound for
all `1 < n` and `1 < k ≤ (n - 1).choose ((n - 1) / 2)`. -/
theorem exists_ngbw_complement_lower_bound {n k : ℕ} (hn : 1 < n) (hk1 : 1 < k)
    (hk : k ≤ (n - 1).choose ((n - 1) / 2)) :
    ∃ A : NGBW (FullRel n) k, A.states = n ∧
      ∀ B : NBW (FullRel n), B.lang = A.langᶜ →
        (n - 1).factorial * (k / 2) ^ (n - 1) ≤ B.states := by
  obtain ⟨fam⟩ := exists_balancedAcceptFamily hn hk
  exact ⟨yanFullNGBW hn fam, rfl, fun B hB => yan_ngbw_complement_lower_bound hn hk1 fam B hB⟩

end NGBWLowerBound

/-! ## Section 4: Matching Generalized Rank-Based `NGBW` Complementation Upper Bound -/

section NGBWUpperBound

variable {α : Type}

/-- Per-state label in the generalized rank-based `NGBW` complementation construction
(Schewe–Varghese ATVA 2012, `doi:10.1007/978-3-642-33386-6_5`):
- `none`: state is not currently reachable (`q ∉ S`),
- `some (Sum.inl (r, b))`: even rank `2 * r.val` with Miyano–Hayashi breakpoint bit `b : Bool`,
- `some (Sum.inr (r, j))`: odd rank `2 * r.val + 1` witnessing avoidance of acceptance set `j : Fin k`.
Total cardinality per state is `1 + 2 * n + k * n = (k + 2) * n + 1`. -/
abbrev NGBWRankLabel (n k : ℕ) : Type :=
  Option ((Fin n × Bool) ⊕ (Fin n × Fin k))

/-- Extract the numeric rank in `{0, ..., 2 * n - 1}` of an active `NGBWRankLabel`. -/
def ngbwLabelRank {n k : ℕ} : (Fin n × Bool) ⊕ (Fin n × Fin k) → ℕ
  | Sum.inl (r, _) => 2 * r.val
  | Sum.inr (r, _) => 2 * r.val + 1

/-- State space of `ngbwRankComplement A hk`:
Phase 1 (`Sum.inl S`) tracks reachable subsets (`S = ∅` accepting);
Phase 2 (`Sum.inr g`) assigns a generalized rank label to each state (`O(g) = ∅` accepting). -/
abbrev NGBWRankState {k : ℕ} (A : NGBW α k) : Type :=
  Finset (Fin A.states) ⊕ (Fin A.states → NGBWRankLabel A.states k)

/-- Canonical `Fintype` instance on `NGBWRankState A`. -/
@[instance_reducible]
noncomputable def ngbwRankStateFintype {k : ℕ} (A : NGBW α k) : Fintype (NGBWRankState A) := by
  classical exact inferInstance

/-- Canonical enumeration of `NGBWRankState A`. -/
noncomputable def ngbwRankStateEquiv {k : ℕ} (A : NGBW α k) :
    NGBWRankState A ≃ Fin (@Fintype.card (NGBWRankState A) (ngbwRankStateFintype A)) :=
  @Fintype.equivFin (NGBWRankState A) (ngbwRankStateFintype A)

private def ngbwRankBPBit {n k : ℕ} : NGBWRankLabel n k → Bool
  | some (Sum.inl (_, true)) => true
  | _ => false

/-- Breakpoint set `O(g)` of a Phase-2 generalized ranking `g`: states carrying `Sum.inl (_, true)`. -/
def ngbwRankBP {n k : ℕ} (g : Fin n → NGBWRankLabel n k) : Finset (Fin n) :=
  Finset.univ.filter fun q => ngbwRankBPBit (g q) = true

/-- Validity predicate for a Phase-2 labeling `g`: every odd-ranked state with witness `j` satisfies
`A.accept j q = false`. -/
def ngbwLabelValid {k : ℕ} (A : NGBW α k) (g : Fin A.states → NGBWRankLabel A.states k) : Prop :=
  ∀ q r j, g q = some (Sum.inr (r, j)) → A.accept j q = false

/-- Transition predicate for `ngbwRankComplement A hk`. -/
def ngbwRankStepPred {k : ℕ} (A : NGBW α k) (s : NGBWRankState A) (a : α)
    (s' : NGBWRankState A) : Prop :=
  match s, s' with
  | Sum.inl S, Sum.inl S' =>
      ∀ q', q' ∈ S' ↔ ∃ q ∈ S, A.step q a q' = true
  | Sum.inl S, Sum.inr g' =>
      ngbwLabelValid A g' ∧
      (∀ q', (g' q').isSome ↔ ∃ q ∈ S, A.step q a q' = true) ∧
      ngbwRankBP g' = ∅
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr g, Sum.inr g' =>
      ngbwLabelValid A g' ∧
      (∀ q', (g' q').isSome ↔ ∃ q, (g q).isSome ∧ A.step q a q' = true) ∧
      (∀ q q' l l', g q = some l → A.step q a q' = true → g' q' = some l' →
        ngbwLabelRank l' ≤ ngbwLabelRank l ∧
        (∀ r j r' j', l = Sum.inr (r, j) → l' = Sum.inr (r', j') → r' = r → j'.val ≤ j.val)) ∧
      (if ngbwRankBP g = ∅ then
        ∀ q', q' ∈ ngbwRankBP g' ↔ ∃ r' b', g' q' = some (Sum.inl (r', b'))
      else
        ∀ q', q' ∈ ngbwRankBP g' ↔
          (∃ q ∈ ngbwRankBP g, A.step q a q' = true) ∧ ∃ r' b', g' q' = some (Sum.inl (r', b')))

/-- **Generalized Rank-Based `NGBW` Complement Automaton (`ngbwRankComplement`):**
Constructs an `NBW α` recognizing `(A.lang)ᶜ` with at most `2^n + ((k + 2) * n + 1)^n` states
(Schewe–Varghese ATVA 2012, matching Yan's `(n - 1)! * (k / 2)^(n - 1)` lower bound up to `c^n`). -/
noncomputable def ngbwRankComplement {k : ℕ} (A : NGBW α k) (_hk : 0 < k) : NBW α :=
  let e := ngbwRankStateEquiv A
  { states := @Fintype.card (NGBWRankState A) (ngbwRankStateFintype A)
    start := fun i =>
      @decide (e.symm i = Sum.inl (Finset.univ.filter fun q => A.start q = true))
        (Classical.propDecidable _)
    step := fun i a j =>
      @decide (ngbwRankStepPred A (e.symm i) a (e.symm j)) (Classical.propDecidable _)
    accept := fun i =>
      match e.symm i with
      | Sum.inl S => @decide (S = ∅) (Classical.propDecidable _)
      | Sum.inr g => @decide (ngbwRankBP g = ∅) (Classical.propDecidable _) }

private theorem ngbwRankComplement_start_iff {k : ℕ} (A : NGBW α k) (hk : 0 < k)
    (i : Fin (ngbwRankComplement A hk).states) :
    (ngbwRankComplement A hk).start i = true ↔
      (ngbwRankStateEquiv A).symm i = Sum.inl (Finset.univ.filter fun q => A.start q = true) := by
  dsimp only [ngbwRankComplement]
  rw [@decide_eq_true_eq _ (Classical.propDecidable _)]

private theorem ngbwRankComplement_step_iff {k : ℕ} (A : NGBW α k) (hk : 0 < k)
    (i : Fin (ngbwRankComplement A hk).states) (a : α) (j : Fin (ngbwRankComplement A hk).states) :
    (ngbwRankComplement A hk).step i a j = true ↔
      ngbwRankStepPred A ((ngbwRankStateEquiv A).symm i) a ((ngbwRankStateEquiv A).symm j) := by
  dsimp only [ngbwRankComplement]
  rw [@decide_eq_true_eq _ (Classical.propDecidable _)]

private theorem ngbwRankComplement_accept_iff {k : ℕ} (A : NGBW α k) (hk : 0 < k)
    (i : Fin (ngbwRankComplement A hk).states) :
    (ngbwRankComplement A hk).accept i = true ↔
      match (ngbwRankStateEquiv A).symm i with
      | Sum.inl S => S = ∅
      | Sum.inr g => ngbwRankBP g = ∅ := by
  dsimp only [ngbwRankComplement]
  cases (ngbwRankStateEquiv A).symm i with
  | inl S => rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
  | inr g => rw [@decide_eq_true_eq _ (Classical.propDecidable _)]

-- Underlying `NBW` sharing `A`'s transition graph (for invoking `exists_infPath_of_backward_closed`).
private abbrev ngbwStepNBW {k : ℕ} (A : NGBW α k) : NBW α :=
  { states := A.states, start := A.start, step := A.step, accept := fun _ => true }

-- Reachable state sets of an `NGBW` along `w`.
private noncomputable def ngbwReach {k : ℕ} (A : NGBW α k) (w : ℕ → α) : ℕ → Finset (Fin A.states)
  | 0 => Finset.univ.filter fun q => A.start q = true
  | t + 1 =>
      letI := Classical.propDecidable
      Finset.univ.filter fun q' => ∃ q ∈ ngbwReach A w t, A.step q (w t) q' = true

private theorem mem_ngbwReach_succ {k : ℕ} (A : NGBW α k) (w : ℕ → α) (t : ℕ) (q' : Fin A.states) :
    q' ∈ ngbwReach A w (t + 1) ↔ ∃ q ∈ ngbwReach A w t, A.step q (w t) q' = true := by
  rw [ngbwReach]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private def NGBWHasInfFrom {k : ℕ} (A : NGBW α k) (w : ℕ → α) (H : ℕ → Finset (Fin A.states))
    (t : ℕ) (q : Fin A.states) : Prop :=
  ∃ f : ℕ → Fin A.states, f 0 = q ∧
    ∀ d, f d ∈ H (t + d) ∧ A.step (f d) (w (t + d)) (f (d + 1)) = true

private def NGBWCanReachSet {k : ℕ} (A : NGBW α k) (w : ℕ → α) (H : ℕ → Finset (Fin A.states))
    (j : Fin k) (t : ℕ) (q : Fin A.states) : Prop :=
  ∃ d : ℕ, ∃ f : ℕ → Fin A.states, f 0 = q ∧
    (∀ s ≤ d, f s ∈ H (t + s)) ∧
    (∀ s < d, A.step (f s) (w (t + s)) (f (s + 1)) = true) ∧
    A.accept j (f d) = true

/- Alternating elimination hierarchy on the run DAG of `A : NGBW α k`:
- `2 * i → 2 * i + 1`: keep vertices with an infinite path in `G_{2i}`;
- `2 * i + 1 → 2 * i + 2`: keep vertices that can reach EVERY `F_j` (`j : Fin k`) inside `G_{2i+1}`. -/
private noncomputable def ngbwLayer {k : ℕ} (A : NGBW α k) (w : ℕ → α) :
    ℕ → ℕ → Finset (Fin A.states)
  | 0, t => ngbwReach A w t
  | l + 1, t =>
      letI := Classical.propDecidable
      if l % 2 = 0 then
        (ngbwLayer A w l t).filter fun q => NGBWHasInfFrom A w (ngbwLayer A w l) t q
      else
        (ngbwLayer A w l t).filter fun q => ∀ j : Fin k, NGBWCanReachSet A w (ngbwLayer A w l) j t q

private theorem mem_ngbwLayer_even {k : ℕ} (A : NGBW α k) (w : ℕ → α) {l : ℕ} (hl : l % 2 = 0)
    (t : ℕ) (q : Fin A.states) :
    q ∈ ngbwLayer A w (l + 1) t ↔
      q ∈ ngbwLayer A w l t ∧ NGBWHasInfFrom A w (ngbwLayer A w l) t q := by
  rw [ngbwLayer]
  simp only [hl, ↓reduceIte, Finset.mem_filter]

private theorem mem_ngbwLayer_odd {k : ℕ} (A : NGBW α k) (w : ℕ → α) {l : ℕ} (hl : l % 2 ≠ 0)
    (t : ℕ) (q : Fin A.states) :
    q ∈ ngbwLayer A w (l + 1) t ↔
      q ∈ ngbwLayer A w l t ∧ ∀ j : Fin k, NGBWCanReachSet A w (ngbwLayer A w l) j t q := by
  rw [ngbwLayer]
  simp only [hl, ↓reduceIte, Finset.mem_filter]

-- Breakpoint sequence for `ngbwRankComplement` completeness.
private noncomputable def ngbwBPSeq {k : ℕ} (A : NGBW α k) (w : ℕ → α) (T₀ : ℕ)
    (isEven : ℕ → Fin A.states → Prop) : ℕ → Finset (Fin A.states)
  | 0 => ∅
  | d + 1 =>
      letI := Classical.propDecidable
      if ngbwBPSeq A w T₀ isEven d = ∅ then
        Finset.univ.filter fun q' => isEven (d + 1) q'
      else
        Finset.univ.filter fun q' =>
          (∃ q ∈ ngbwBPSeq A w T₀ isEven d, A.step q (w (T₀ + d)) q' = true) ∧ isEven (d + 1) q'

/-- Every descending sequence in `ℕ` eventually stabilizes. -/
private theorem nat_anti_const (f : ℕ → ℕ) (hf : ∀ t, f (t + 1) ≤ f t) :
    ∃ T, ∀ t ≥ T, f t = f T := by
  have hle : ∀ a b, a ≤ b → f b ≤ f a := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact (hf (a + d)).trans (ih (by omega))
  let S : Set ℕ := Set.range f
  obtain ⟨T, hT⟩ := WellFounded.min_mem Nat.lt_wfRel.wf S ⟨f 0, 0, rfl⟩
  refine ⟨T, fun t ht => ?_⟩
  have h1 : f t ≤ f T := hle T t ht
  have h2 : ¬ f t < f T := by rw [hT]; exact WellFounded.not_lt_min Nat.lt_wfRel.wf S (x := f t) ⟨t, rfl⟩
  omega

/-- **Language Correctness of `ngbwRankComplement` (`ngbwRankComplement_lang`):**
`(ngbwRankComplement A hk).lang = (A.lang)ᶜ` for every `NGBW` `A` with `0 < k`. -/
theorem ngbwRankComplement_lang {k : ℕ} (A : NGBW α k) (hk : 0 < k) :
    (ngbwRankComplement A hk).lang = (A.lang)ᶜ := by
  classical
  ext w
  simp only [NBW.lang, NGBW.lang, Set.mem_compl_iff, Set.mem_ofPred_eq]
  let e := ngbwRankStateEquiv A
  have hdec_iff : (ngbwRankComplement A hk).Accepts w ↔
      ∃ σ : ℕ → NGBWRankState A,
        σ 0 = Sum.inl (Finset.univ.filter fun q => A.start q = true) ∧
        (∀ t, ngbwRankStepPred A (σ t) (w t) (σ (t + 1))) ∧
        InfOften (fun t => match σ t with | Sum.inl S => S = ∅ | Sum.inr g => ngbwRankBP g = ∅) := by
    constructor
    · rintro ⟨ρ, hrun, hacc⟩
      refine ⟨fun t => e.symm (ρ t), (ngbwRankComplement_start_iff A hk (ρ 0)).mp hrun.1,
        fun t => (ngbwRankComplement_step_iff A hk (ρ t) (w t) (ρ (t + 1))).mp (hrun.2 t),
        fun m => let ⟨t, ht, ha⟩ := hacc m; ⟨t, ht, (ngbwRankComplement_accept_iff A hk (ρ t)).mp ha⟩⟩
    · rintro ⟨σ, h0, hstep, hacc⟩
      refine ⟨fun t => e (σ t),
        ⟨(ngbwRankComplement_start_iff A hk (e (σ 0))).mpr (by simpa [e] using h0),
         fun t => (ngbwRankComplement_step_iff A hk (e (σ t)) (w t) (e (σ (t + 1)))).mpr
           (by simpa [e] using hstep t)⟩,
        fun m => let ⟨t, ht, ha⟩ := hacc m;
          ⟨t, ht, (ngbwRankComplement_accept_iff A hk (e (σ t))).mpr (by simpa [e] using ha)⟩⟩
  rw [hdec_iff]
  constructor
  · -- **Soundness:** if `ngbwRankComplement A hk` accepts `w`, `A` cannot accept `w`.
    rintro ⟨σ, hσ0, hσstep, hσacc⟩ ⟨π, hπrun, hπacc⟩
    have htrack : ∀ t, match σ t with
        | Sum.inl S => π t ∈ S
        | Sum.inr g => (g (π t)).isSome := by
      intro t
      induction t with
      | zero => rw [hσ0]; simp [hπrun.1]
      | succ t ih =>
        have hs := hσstep t
        cases h1 : σ t with
        | inl S =>
          rw [h1] at ih hs
          cases h2 : σ (t + 1) with
          | inl S' => rw [h2] at hs; exact (hs (π (t + 1))).mpr ⟨π t, ih, hπrun.2 t⟩
          | inr g' => rw [h2] at hs; exact (hs.2.1 (π (t + 1))).mpr ⟨π t, ih, hπrun.2 t⟩
        | inr g =>
          rw [h1] at ih hs
          cases h2 : σ (t + 1) with
          | inl _ => rw [h2] at hs; exact False.elim hs
          | inr g' => rw [h2] at hs; exact (hs.2.1 (π (t + 1))).mpr ⟨π t, ih, hπrun.2 t⟩
    have hentry : ∃ t₀ g₀, σ t₀ = Sum.inr g₀ := by
      obtain ⟨t, _, ha⟩ := hσacc 0
      cases h : σ t with
      | inl S => rw [h] at ha; have hm := htrack t; rw [h, ha] at hm; simp at hm
      | inr g => exact ⟨t, g, h⟩
    obtain ⟨t₀, g₀, hg₀⟩ := hentry
    have hstay : ∀ d, ∃ g, σ (t₀ + d) = Sum.inr g := by
      intro d
      induction d with
      | zero => exact ⟨g₀, hg₀⟩
      | succ d ih =>
        obtain ⟨g, hg⟩ := ih
        have hs := hσstep (t₀ + d); rw [hg] at hs
        cases hnext : σ (t₀ + d + 1) with
        | inl _ => rw [hnext] at hs; exact False.elim hs
        | inr g' => exact ⟨g', rfl⟩
    choose gseq hgseq using hstay
    have hvalid : ∀ d ≥ 1, ngbwLabelValid A (gseq d) := by
      intro d hd
      have hs := hσstep (t₀ + (d - 1))
      have hidx : t₀ + (d - 1) + 1 = t₀ + d := by omega
      rw [hidx, hgseq d] at hs
      cases hprev : σ (t₀ + (d - 1)) with
      | inl _ => rw [hprev] at hs; exact hs.1
      | inr _ => rw [hprev] at hs; exact hs.1
    have hlbl_ex : ∀ d, ∃ l, gseq d (π (t₀ + d)) = some l := by
      intro d; have ht := htrack (t₀ + d); rw [hgseq d] at ht; exact Option.isSome_iff_exists.mp ht
    choose lbl hlbl using hlbl_ex
    have hrk_anti : ∀ d, ngbwLabelRank (lbl (d + 1)) ≤ ngbwLabelRank (lbl d) := by
      intro d
      have hs := hσstep (t₀ + d)
      rw [show t₀ + d + 1 = t₀ + (d + 1) by omega, hgseq d, hgseq (d + 1)] at hs
      exact (hs.2.2.1 (π (t₀ + d)) (π (t₀ + (d + 1))) (lbl d) (lbl (d + 1)) (hlbl d)
        (by simpa [show t₀ + (d + 1) = t₀ + d + 1 by omega] using hπrun.2 (t₀ + d)) (hlbl (d + 1))).1
    obtain ⟨d₁, hd₁⟩ := nat_anti_const (fun d => ngbwLabelRank (lbl d)) hrk_anti
    -- Shift `d₁` to `d₁' = max d₁ 1` so `ngbwLabelValid` holds for all `d ≥ d₁'`.
    set d₁' := max d₁ 1
    have hd₁' : ∀ d ≥ d₁', ngbwLabelRank (lbl d) = ngbwLabelRank (lbl d₁') := fun d hd =>
      (hd₁ d (le_trans (le_max_left _ _) hd)).trans (hd₁ d₁' (le_max_left _ _)).symm
    cases hld : lbl d₁' with
    | inr rj =>
      -- Odd rank stabilized! Then `j` is non-increasing in `ℕ`, so it stabilizes at `j₀`, contradicting `hπacc j₀`!
      rcases rj with ⟨r₀, j₀⟩
      have hodd_all : ∀ d ≥ d₁', ∃ j : Fin k, lbl d = Sum.inr (r₀, j) := by
        intro d hd
        have heq := hd₁' d hd
        rw [hld] at heq
        cases h : lbl d with
        | inl rb => rcases rb with ⟨r, b⟩; rw [h] at heq; simp [ngbwLabelRank] at heq; omega
        | inr rj' =>
          rcases rj' with ⟨r', j'⟩; rw [h] at heq; simp [ngbwLabelRank] at heq
          exact ⟨j', by congr 1; exact Prod.ext (Fin.ext (by omega)) rfl⟩
      let jVal (s : ℕ) : ℕ :=
        match lbl (d₁' + s) with
        | Sum.inr (_, j) => j.val
        | Sum.inl _ => 0
      have hj_anti : ∀ s, jVal (s + 1) ≤ jVal s := by
        intro s
        obtain ⟨j₁, hj₁⟩ := hodd_all (d₁' + s) (by omega)
        obtain ⟨j₂, hj₂⟩ := hodd_all (d₁' + (s + 1)) (by omega)
        have hs := hσstep (t₀ + (d₁' + s))
        rw [show t₀ + (d₁' + s) + 1 = t₀ + (d₁' + (s + 1)) by omega,
          hgseq (d₁' + s), hgseq (d₁' + (s + 1))] at hs
        have hmono := (hs.2.2.1 (π (t₀ + (d₁' + s))) (π (t₀ + (d₁' + (s + 1))))
          (lbl (d₁' + s)) (lbl (d₁' + (s + 1))) (hlbl (d₁' + s))
          (by simpa [show t₀ + (d₁' + (s + 1)) = t₀ + (d₁' + s) + 1 by omega] using hπrun.2 (t₀ + (d₁' + s)))
          (hlbl (d₁' + (s + 1)))).2 r₀ j₁ r₀ j₂ hj₁ hj₂ rfl
        simp only [jVal, hj₁, hj₂]; exact hmono
      obtain ⟨s₀, hs₀⟩ := nat_anti_const jVal hj_anti
      obtain ⟨j_stab, hj_stab⟩ := hodd_all (d₁' + s₀) (by omega)
      obtain ⟨t, ht, hacc_t⟩ := hπacc j_stab (t₀ + (d₁' + s₀))
      set s := t - (t₀ + d₁')
      have hs_ge : s₀ ≤ s := by omega
      have ht_eq : t₀ + (d₁' + s) = t := by omega
      obtain ⟨j_t, hj_t⟩ := hodd_all (d₁' + s) (by omega)
      have hj_eq : j_t = j_stab := by
        have h := hs₀ s hs_ge
        simp only [jVal, hj_t, hj_stab] at h
        exact Fin.ext h
      subst hj_eq
      have hbad := hvalid (d₁' + s) (by omega) (π (t₀ + (d₁' + s))) r₀ j_t
        (by rw [hlbl (d₁' + s), hj_t])
      rw [ht_eq] at hbad; rw [hbad] at hacc_t; exact Bool.false_ne_true hacc_t
    | inl rb =>
      -- Even rank stabilized! Once `ngbwRankBP = ∅`, `π` is trapped in `ngbwRankBP` forever!
      rcases rb with ⟨r₀, b₀⟩
      have hev_all : ∀ d ≥ d₁', ∃ r' b', gseq d (π (t₀ + d)) = some (Sum.inl (r', b')) := by
        intro d hd
        have heq := hd₁' d hd
        rw [hld] at heq
        cases h : lbl d with
        | inl rb' => rcases rb' with ⟨r', b'⟩; exact ⟨r', b', by rw [hlbl d, h]⟩
        | inr rj' => rcases rj' with ⟨r', j'⟩; rw [h] at heq; simp [ngbwLabelRank] at heq; omega
      obtain ⟨t₂, ht₂, ha₂⟩ := hσacc (t₀ + d₁')
      set d₂ := t₂ - t₀
      have ht₂_eq : t₀ + d₂ = t₂ := by omega
      have hBP₂ : ngbwRankBP (gseq d₂) = ∅ := by
        have h := hgseq d₂; rw [ht₂_eq] at h; rw [h] at ha₂; exact ha₂
      have htrap : ∀ s, π (t₀ + (d₂ + 1 + s)) ∈ ngbwRankBP (gseq (d₂ + 1 + s)) := by
        intro s
        induction s with
        | zero =>
          have hs := hσstep (t₀ + d₂)
          rw [hgseq d₂, show t₀ + d₂ + 1 = t₀ + (d₂ + 1) by omega, hgseq (d₂ + 1)] at hs
          rcases hs with ⟨_, _, _, hbp⟩
          simp only [hBP₂, ↓reduceIte] at hbp
          exact (hbp (π (t₀ + (d₂ + 1)))).mpr (hev_all (d₂ + 1) (by omega))
        | succ s ih =>
          have hne_prev : ngbwRankBP (gseq (d₂ + 1 + s)) ≠ ∅ :=
            Finset.nonempty_iff_ne_empty.mp ⟨_, ih⟩
          have hs := hσstep (t₀ + (d₂ + 1 + s))
          rw [hgseq (d₂ + 1 + s),
            show t₀ + (d₂ + 1 + s) + 1 = t₀ + (d₂ + 1 + (s + 1)) by omega,
            hgseq (d₂ + 1 + (s + 1))] at hs
          rcases hs with ⟨_, _, _, hbp⟩
          simp only [hne_prev, ↓reduceIte] at hbp
          refine (hbp (π (t₀ + (d₂ + 1 + (s + 1))))).mpr ⟨⟨π (t₀ + (d₂ + 1 + s)), ih, ?_⟩,
            hev_all (d₂ + 1 + (s + 1)) (by omega)⟩
          simpa [show t₀ + (d₂ + 1 + (s + 1)) = t₀ + (d₂ + 1 + s) + 1 by omega] using
            hπrun.2 (t₀ + (d₂ + 1 + s))
      obtain ⟨t₃, ht₃, ha₃⟩ := hσacc (t₀ + (d₂ + 1))
      set s₃ := t₃ - (t₀ + (d₂ + 1))
      have ht₃_eq : t₀ + (d₂ + 1 + s₃) = t₃ := by omega
      have hBP₃ : ngbwRankBP (gseq (d₂ + 1 + s₃)) = ∅ := by
        have h := hgseq (d₂ + 1 + s₃); rw [ht₃_eq] at h; rw [h] at ha₃; exact ha₃
      have hmem₃ := htrap s₃; rw [hBP₃] at hmem₃; simp at hmem₃
  · -- **Completeness:** if `¬ A.Accepts w`, build an accepting run of `ngbwRankComplement A hk`.
    intro hnotacc
    let S := ngbwReach A w
    have hS_step : ∀ t q', q' ∈ S (t + 1) ↔ ∃ q ∈ S t, A.step q (w t) q' = true :=
      mem_ngbwReach_succ A w
    by_cases hempty : ∃ T, S T = ∅
    · obtain ⟨T, hT⟩ := hempty
      have hzero : ∀ d, S (T + d) = ∅ := by
        intro d; induction d with
        | zero => exact hT
        | succ d ih => ext q'; rw [show T + (d + 1) = (T + d) + 1 by omega, hS_step]; simp [ih]
      refine ⟨fun t => Sum.inl (S t), rfl, fun t => hS_step t, fun m => ⟨T + m, by omega, hzero m⟩⟩
    · push Not at hempty
      have hSne : ∀ t, (S t).Nonempty := hempty
      let G := ngbwLayer A w
      have hG_even : ∀ i t,
          G (2 * i + 1) t = (G (2 * i) t).filter fun q => NGBWHasInfFrom A w (G (2 * i)) t q := by
        intro i t; ext q; dsimp only [G]; rw [ngbwLayer]
        have hpar : (2 * i) % 2 = 0 := by omega
        simp only [hpar, ↓reduceIte, Finset.mem_filter]
      have hG_odd : ∀ i t,
          G (2 * i + 2) t = (G (2 * i + 1) t).filter fun q =>
            ∀ j : Fin k, NGBWCanReachSet A w (G (2 * i + 1)) j t q := by
        intro i t; ext q; dsimp only [G]; rw [ngbwLayer]
        have hne0 : (2 * i + 1) % 2 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte, Finset.mem_filter]
      have hG_sub : ∀ l t, G (l + 1) t ⊆ G l t := by
        intro l t q hq
        by_cases hpar : l % 2 = 0
        · exact ((mem_ngbwLayer_even A w hpar t q).mp hq).1
        · exact ((mem_ngbwLayer_odd A w hpar t q).mp hq).1
      have hG_antitone : ∀ {a b}, a ≤ b → ∀ t, G b t ⊆ G a t := by
        intro a b hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction d with
        | zero => intro t; exact Finset.Subset.refl _
        | succ d ih => intro t; exact (hG_sub (a + d) t).trans (ih (by omega) t)
      have hG_back : ∀ l t q', q' ∈ G l (t + 1) → ∃ q ∈ G l t, A.step q (w t) q' = true := by
        intro l
        induction l with
        | zero => intro t q' hq'; exact (hS_step t q').mp hq'
        | succ l ih =>
          intro t q' hq'
          by_cases hpar : l % 2 = 0
          · obtain ⟨hq'l, f, hf0, hf⟩ := (mem_ngbwLayer_even A w hpar (t + 1) q').mp hq'
            obtain ⟨q, hql, hstep⟩ := ih t q' hq'l
            refine ⟨q, (mem_ngbwLayer_even A w hpar t q).mpr ⟨hql, ?_⟩, hstep⟩
            refine ⟨fun d => match d with | 0 => q | d + 1 => f d, rfl, fun d => ?_⟩
            cases d with
            | zero => exact ⟨hql, by simpa [hf0] using hstep⟩
            | succ d => rw [show t + (d + 1) = t + 1 + d by omega]; exact hf d
          · obtain ⟨hq'l, hallj⟩ := (mem_ngbwLayer_odd A w hpar (t + 1) q').mp hq'
            obtain ⟨q, hql, hstep⟩ := ih t q' hq'l
            refine ⟨q, (mem_ngbwLayer_odd A w hpar t q).mpr ⟨hql, fun j => ?_⟩, hstep⟩
            obtain ⟨d, f, hf0, hfH, hfStep, hfAcc⟩ := hallj j
            refine ⟨d + 1, fun s => match s with | 0 => q | s + 1 => f s, rfl, ?_, ?_, hfAcc⟩
            · intro s hs
              cases s with
              | zero => simpa using hql
              | succ s => rw [show t + (s + 1) = t + 1 + s by omega]; exact hfH s (by omega)
            · intro s hs
              cases s with
              | zero => simpa [hf0] using hstep
              | succ s => rw [show t + (s + 1) = t + 1 + s by omega]; exact hfStep s (by omega)
      have hS_prefix : ∀ t q, q ∈ S t →
          ∃ p : ℕ → Fin A.states, A.start (p 0) = true ∧ p t = q ∧
            ∀ s < t, A.step (p s) (w s) (p (s + 1)) = true := by
        intro t
        induction t with
        | zero => intro q hq; exact ⟨fun _ => q, (Finset.mem_filter.mp hq).2, rfl, fun s hs => by omega⟩
        | succ t ih =>
          intro q' hq'
          obtain ⟨q, hq, hstep⟩ := (hS_step t q').mp hq'
          obtain ⟨p, hp0, hpt, hpstep⟩ := ih q hq
          refine ⟨fun s => if s ≤ t then p s else q', by simpa using hp0, by simp, fun s hs => ?_⟩
          by_cases hst : s < t
          · simp only [show s ≤ t by omega, show s + 1 ≤ t by omega, ↓reduceIte]; exact hpstep s hst
          · have hseq : s = t := by omega
            subst hseq
            dsimp only
            simp only [le_refl, ↓reduceIte, show ¬ s + 1 ≤ s by omega, hpt]
            exact hstep
      have hG_odd_fwd : ∀ i t q, q ∈ G (2 * i + 1) t →
          ∃ q' ∈ G (2 * i + 1) (t + 1), A.step q (w t) q' = true := by
        intro i t q hq
        rw [hG_even] at hq
        obtain ⟨_, f, hf0, hf⟩ := Finset.mem_filter.mp hq
        refine ⟨f 1, ?_, by simpa [hf0] using (hf 0).2⟩
        rw [hG_even, Finset.mem_filter]
        exact ⟨(hf 1).1, fun d => f (d + 1), rfl,
          fun d => by rw [show t + 1 + d = t + (d + 1) by omega]; exact hf (d + 1)⟩
      have hL_odd_fwd : ∀ i t q, q ∈ G (2 * i + 1) t → q ∉ G (2 * i + 2) t →
          ∃ q' ∈ G (2 * i + 1) (t + 1), q' ∉ G (2 * i + 2) (t + 1) ∧ A.step q (w t) q' = true := by
        intro i t q hq hnot
        obtain ⟨q', hq', hstep⟩ := hG_odd_fwd i t q hq
        refine ⟨q', hq', fun hbad => hnot ?_, hstep⟩
        rw [hG_odd, Finset.mem_filter] at hbad ⊢
        refine ⟨hq, fun j => ?_⟩
        obtain ⟨d, f, hf0, hfH, hfStep, hfAcc⟩ := hbad.2 j
        refine ⟨d + 1, fun s => match s with | 0 => q | s + 1 => f s, rfl, ?_, ?_, hfAcc⟩
        · intro s hs
          cases s with
          | zero => simpa using hq
          | succ s => rw [show t + (s + 1) = t + 1 + s by omega]; exact hfH s (by omega)
        · intro s hs
          cases s with
          | zero => simpa [hf0] using hstep
          | succ s => rw [show t + (s + 1) = t + 1 + s by omega]; exact hfStep s (by omega)
      -- Key Claim: If `G (2 * i + 1)` is nonempty, then `L_{2i+1}` is nonempty (otherwise cycle through
      -- `j = 0, 1, ..., k - 1` infinitely often to construct an accepting run of `A` on `w`!).
      have hL_odd_nonempty : ∀ i t₀ q₀, q₀ ∈ G (2 * i + 1) t₀ →
          ∃ t₁ q₁, q₁ ∈ G (2 * i + 1) t₁ ∧ q₁ ∉ G (2 * i + 2) t₁ := by
        intro i t₀ q₀ hq₀
        by_contra hnone; push Not at hnone
        have hreach : ∀ (j : Fin k) t q, q ∈ G (2 * i + 1) t →
            ∃ d ≥ 1, ∃ p : ℕ → Fin A.states, p 0 = q ∧
              (∀ s ≤ d, p s ∈ G (2 * i + 1) (t + s)) ∧
              (∀ s < d, A.step (p s) (w (t + s)) (p (s + 1)) = true) ∧
              A.accept j (p d) = true := by
          intro j t q hq
          obtain ⟨q₁, hq₁, hstep1⟩ := hG_odd_fwd i t q hq
          have hq₁2 := hnone (t + 1) q₁ hq₁
          rw [hG_odd, Finset.mem_filter] at hq₁2
          obtain ⟨d, f, hf0, hfH, hfStep, hfAcc⟩ := hq₁2.2 j
          refine ⟨d + 1, by omega, fun s => match s with | 0 => q | s + 1 => f s, rfl, ?_, ?_, hfAcc⟩
          · intro s hs
            cases s with
            | zero => simpa using hq
            | succ s => rw [show t + (s + 1) = t + 1 + s by omega]; exact hfH s (by omega)
          · intro s hs
            cases s with
            | zero => simpa [hf0] using hstep1
            | succ s => rw [show t + (s + 1) = t + 1 + s by omega]; exact hfStep s (by omega)
        let SegTy := Σ (t : ℕ) (q : Fin A.states), PLift (q ∈ G (2 * i + 1) t)
        let seg : ℕ → SegTy :=
          Nat.rec ⟨t₀, q₀, ⟨hq₀⟩⟩ fun m cur =>
            let h := hreach ⟨m % k, Nat.mod_lt m hk⟩ cur.1 cur.2.1 cur.2.2.down
            let d := Classical.choose h
            let p := Classical.choose (Classical.choose_spec h).2
            have hp := Classical.choose_spec (Classical.choose_spec h).2
            ⟨cur.1 + d, p d, ⟨hp.2.1 d le_rfl⟩⟩
        let segT (m : ℕ) : ℕ := (seg m).1
        let segQ (m : ℕ) : Fin A.states := (seg m).2.1
        have hsegT0 : segT 0 = t₀ := rfl
        have hsegQ0 : segQ 0 = q₀ := rfl
        have hseg_strict : ∀ m, segT m < segT (m + 1) := by
          intro m
          have hd := (Classical.choose_spec (hreach ⟨m % k, Nat.mod_lt m hk⟩
            (seg m).1 (seg m).2.1 (seg m).2.2.down)).1
          change (seg m).1 < (seg m).1 + Classical.choose _
          omega
        have hseg_acc : ∀ m, A.accept ⟨m % k, Nat.mod_lt m hk⟩ (segQ (m + 1)) = true := fun m =>
          (Classical.choose_spec (Classical.choose_spec (hreach ⟨m % k, Nat.mod_lt m hk⟩
            (seg m).1 (seg m).2.1 (seg m).2.2.down)).2).2.2.2
        have hseg_mono : ∀ {a b}, a < b → segT a < segT b := by
          intro a b hab
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
          induction d with
          | zero => exact hseg_strict a
          | succ d ih => exact (ih (by omega)).trans (hseg_strict (a + d + 1))
        have hseg_grow : ∀ m, t₀ + m ≤ segT m := by
          intro m; induction m with | zero => simp [hsegT0] | succ m ih => have := hseg_strict m; omega
        obtain ⟨pref, hpref0, hpreft₀, hprefStep⟩ := hS_prefix t₀ q₀ (hG_antitone (Nat.zero_le _) t₀ hq₀)
        have hseg_le : ∀ t ≥ t₀, ∃ m, segT m ≤ t ∧ t < segT (m + 1) := by
          intro t ht
          have hfin : ∃ m, t < segT m := ⟨t - t₀ + 1, by have := hseg_grow (t - t₀ + 1); omega⟩
          let m₁ := Nat.find hfin
          have hm₁_gt : t < segT m₁ := Nat.find_spec hfin
          have hm₁_pos : 0 < m₁ := by
            by_contra h0; have hm₁0 : m₁ = 0 := by omega
            rw [hm₁0, hsegT0] at hm₁_gt; omega
          refine ⟨m₁ - 1, ?_, by simpa [Nat.sub_add_cancel hm₁_pos] using hm₁_gt⟩
          have hmin := Nat.find_min hfin (show m₁ - 1 < m₁ by omega); omega
        have hseg_uniq : ∀ t (ht : t ≥ t₀) m, segT m ≤ t → t < segT (m + 1) →
            Classical.choose (hseg_le t ht) = m := by
          intro t ht m hlo hhi
          set m' := Classical.choose (hseg_le t ht)
          have hm' : segT m' ≤ t ∧ t < segT (m' + 1) := Classical.choose_spec (hseg_le t ht)
          obtain ⟨hm'1, hm'2⟩ := hm'
          by_contra hne_m
          rcases lt_or_gt_of_ne hne_m with hlt | hgt
          · have : segT (m' + 1) ≤ segT m := by
              by_cases he : m' + 1 = m; · rw [he]
              · exact le_of_lt (hseg_mono (show m' + 1 < m by omega))
            omega
          · have : segT (m + 1) ≤ segT m' := by
              by_cases he : m + 1 = m'; · rw [he]
              · exact le_of_lt (hseg_mono (show m + 1 < m' by omega))
            omega
        let runFn (t : ℕ) : Fin A.states :=
          if ht : t < t₀ then pref t
          else
            let m := Classical.choose (hseg_le t (by omega))
            let h := hreach ⟨m % k, Nat.mod_lt m hk⟩ (seg m).1 (seg m).2.1 (seg m).2.2.down
            Classical.choose (Classical.choose_spec h).2 (t - segT m)
        have hrun_at : ∀ t (ht : t ≥ t₀) m, segT m ≤ t → t < segT (m + 1) →
            runFn t = Classical.choose (Classical.choose_spec
              (hreach ⟨m % k, Nat.mod_lt m hk⟩ (seg m).1 (seg m).2.1 (seg m).2.2.down)).2 (t - segT m) := by
          intro t ht m hlo hhi
          simp only [runFn, show ¬ t < t₀ by omega, ↓reduceDIte]
          rw [hseg_uniq t ht m hlo hhi]
        have hrun_segT : ∀ m, runFn (segT m) = segQ m := by
          intro m
          have hge : t₀ ≤ segT m := by have := hseg_grow m; omega
          rw [hrun_at (segT m) hge m le_rfl (hseg_strict m), Nat.sub_self]
          exact (Classical.choose_spec (Classical.choose_spec
            (hreach ⟨m % k, Nat.mod_lt m hk⟩ (seg m).1 (seg m).2.1 (seg m).2.2.down)).2).1
        have hrun_valid : A.IsRun w runFn := by
          constructor
          · by_cases ht₀ : t₀ = 0
            · subst ht₀; rw [← hsegT0, hrun_segT 0, hsegQ0]; simpa [hpreft₀] using hpref0
            · simp only [runFn, show 0 < t₀ by omega, ↓reduceDIte]; exact hpref0
          · intro t
            by_cases ht : t + 1 < t₀
            · simp only [runFn, ht, show t < t₀ by omega, ↓reduceDIte]; exact hprefStep t (by omega)
            · by_cases hteq : t + 1 = t₀
              · rw [hteq, ← hsegT0, hrun_segT 0, hsegQ0]
                simp only [runFn, show t < t₀ by omega, ↓reduceDIte]
                have h := hprefStep t (by omega); rw [hteq, hpreft₀] at h; exact h
              · have hge : t₀ ≤ t := by omega
                have hge1 : t₀ ≤ t + 1 := by omega
                set m := Classical.choose (hseg_le t hge)
                have hm : segT m ≤ t ∧ t < segT (m + 1) := Classical.choose_spec (hseg_le t hge)
                have hp := Classical.choose_spec (Classical.choose_spec
                  (hreach ⟨m % k, Nat.mod_lt m hk⟩ (seg m).1 (seg m).2.1 (seg m).2.2.down)).2
                have hd_eq : segT (m + 1) = segT m + Classical.choose
                    (hreach ⟨m % k, Nat.mod_lt m hk⟩ (seg m).1 (seg m).2.1 (seg m).2.2.down) := rfl
                have hstep_p := hp.2.2.1 (t - segT m) (by omega)
                have hidx_t : (seg m).1 + (t - segT m) = t := by change segT m + (t - segT m) = t; omega
                rw [hidx_t] at hstep_p
                rw [hrun_at t hge m hm.1 hm.2]
                by_cases hlt1 : t + 1 < segT (m + 1)
                · rw [hrun_at (t + 1) hge1 m (by omega) hlt1, show t + 1 - segT m = t - segT m + 1 by omega]
                  exact hstep_p
                · have hteq1 : t + 1 = segT (m + 1) := by omega
                  rw [hteq1, hrun_segT (m + 1)]
                  have hval : t - segT m + 1 = Classical.choose
                      (hreach ⟨m % k, Nat.mod_lt m hk⟩ (seg m).1 (seg m).2.1 (seg m).2.2.down) := by omega
                  rw [hval] at hstep_p; exact hstep_p
        refine hnotacc ⟨runFn, hrun_valid, fun j N => ?_⟩
        set m := N * k + j.val
        have hmod : (⟨m % k, Nat.mod_lt m hk⟩ : Fin k) = j := by
          ext; simp [m, Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt j.isLt]
        refine ⟨segT (m + 1), ?_, ?_⟩
        · have h1 := hseg_grow (m + 1)
          have h2 : N ≤ N * k := Nat.le_mul_of_pos_right N hk
          omega
        · dsimp only; rw [hrun_segT (m + 1), ← hmod]; exact hseg_acc m
      have hL_odd_persists : ∀ i, (G (2 * i + 1) 0).Nonempty →
          ∃ t₁, ∀ t ≥ t₁, ∃ q, q ∈ G (2 * i + 1) t ∧ q ∉ G (2 * i + 2) t := by
        intro i ⟨q₀, hq₀⟩
        obtain ⟨t₁, q₁, hq₁, hnot₁⟩ := hL_odd_nonempty i 0 q₀ hq₀
        have hstep_d : ∀ d, ∃ q, q ∈ G (2 * i + 1) (t₁ + d) ∧ q ∉ G (2 * i + 2) (t₁ + d) := by
          intro d; induction d with
          | zero => exact ⟨q₁, hq₁, hnot₁⟩
          | succ d ih =>
            obtain ⟨q, hq, hnot⟩ := ih
            obtain ⟨q', hq', hnot', _⟩ := hL_odd_fwd i (t₁ + d) q hq hnot
            exact ⟨q', hq', hnot'⟩
        refine ⟨t₁, fun t ht => ?_⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht; exact hstep_d d
      -- By pigeonhole, `G (2 * A.states + 1) 0 = ∅`, hence `G (2 * A.states) t = ∅` for all `t ≥ T_end`!
      have hG_top_empty : G (2 * A.states + 1) 0 = ∅ := by
        by_contra hne_top
        have hne_i : ∀ i : Fin (A.states + 1), (G (2 * i.val + 1) 0).Nonempty := by
          intro i; obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne_top
          exact ⟨q, hG_antitone (by omega) 0 hq⟩
        choose ti hti using fun i : Fin (A.states + 1) => hL_odd_persists i.val (hne_i i)
        let T := Finset.univ.sup ti
        choose qi hqi1 hqi2 using fun i : Fin (A.states + 1) =>
          hti i T (Finset.le_sup (Finset.mem_univ i))
        have hinj : Function.Injective qi := by
          intro i₁ i₂ heq; by_contra hne_ij
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hgt
          · have hm := hG_antitone (show 2 * i₁.val + 2 ≤ 2 * i₂.val + 1 by omega) T (hqi1 i₂)
            rw [← heq] at hm; exact hqi2 i₁ hm
          · have hm := hG_antitone (show 2 * i₂.val + 2 ≤ 2 * i₁.val + 1 by omega) T (hqi1 i₁)
            rw [heq] at hm; exact hqi2 i₂ hm
        have hcard := Fintype.card_le_of_injective qi hinj
        simp only [Fintype.card_fin] at hcard; omega
      have hG_top_ev : ∃ T_end, ∀ t ≥ T_end, G (2 * A.states) t = ∅ := by
        by_contra hno; push Not at hno
        have hback_d : ∀ d t, (G (2 * A.states) (t + d)).Nonempty → (G (2 * A.states) t).Nonempty := by
          intro d; induction d with
          | zero => intro t h; simpa using h
          | succ d ih =>
            intro t ⟨q', hq'⟩; obtain ⟨q, hq, _⟩ := hG_back (2 * A.states) (t + d) q' hq'
            exact ih t ⟨q, hq⟩
        have hall : ∀ t, (G (2 * A.states) t).Nonempty := by
          intro t; obtain ⟨t', ht', hne'⟩ := hno t; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht'
          exact hback_d d t hne'
        obtain ⟨f, hf⟩ := exists_infPath_of_backward_closed (ngbwStepNBW A) w (G (2 * A.states))
          (hG_back (2 * A.states)) hall
        let f' : ℕ → Fin A.states := f
        have hmem : f' 0 ∈ G (2 * A.states + 1) 0 :=
          (mem_ngbwLayer_even A w (by omega) 0 (f' 0)).mpr ⟨(hf 0).1, f', rfl, fun d => by simpa using hf d⟩
        rw [hG_top_empty] at hmem; simp at hmem
      obtain ⟨T_end, hT_end⟩ := hG_top_ev
      let T₀ := max T_end 1
      have hrank_exists : ∀ t ≥ T₀, ∀ q ∈ S t, ∃ l, q ∉ G (l + 1) t := by
        intro t ht q _
        have hne_S := hSne 0
        have hn_pos : 0 < A.states := by
          obtain ⟨q₀, _⟩ := hne_S; exact Nat.pos_of_ne_zero (fun h => by rw [h] at q₀; exact Fin.elim0 q₀)
        refine ⟨2 * A.states - 1, ?_⟩
        have he := hT_end t (le_trans (le_max_left _ _) ht)
        rw [show 2 * A.states - 1 + 1 = 2 * A.states by omega, he]; simp
      let rankVal (t : ℕ) (ht : t ≥ T₀) (q : Fin A.states) (hq : q ∈ S t) : ℕ :=
        Nat.find (hrank_exists t ht q hq)
      have hrank_lt : ∀ t ht q hq, rankVal t ht q hq < 2 * A.states := by
        intro t ht q hq
        have hn_pos : 0 < A.states := by
          obtain ⟨q₀, _⟩ := hSne 0; exact Nat.pos_of_ne_zero (fun h => by rw [h] at q₀; exact Fin.elim0 q₀)
        have hle : rankVal t ht q hq ≤ 2 * A.states - 1 := Nat.find_min' (hrank_exists t ht q hq) (by
          have he := hT_end t (le_trans (le_max_left _ _) ht)
          rw [show 2 * A.states - 1 + 1 = 2 * A.states by omega, he]; simp)
        omega
      have hrank_mem : ∀ t ht q hq, q ∈ G (rankVal t ht q hq) t := by
        intro t ht q hq
        cases hr : rankVal t ht q hq with
        | zero => exact hq
        | succ l =>
          have hlt : l < Nat.find (hrank_exists t ht q hq) := by change l < rankVal t ht q hq; omega
          have hmin := Nat.find_min (hrank_exists t ht q hq) hlt; push Not at hmin; exact hmin
      have hrank_not_mem : ∀ t ht q hq, q ∉ G (rankVal t ht q hq + 1) t := fun t ht q hq =>
        Nat.find_spec (hrank_exists t ht q hq)
      have hrank_mono : ∀ t (ht : t ≥ T₀) q hq q' hq', A.step q (w t) q' = true →
          rankVal (t + 1) (by omega) q' hq' ≤ rankVal t ht q hq := by
        intro t ht q hq q' hq' hstep
        set l := rankVal t ht q hq
        have hnot : q ∉ G (l + 1) t := hrank_not_mem t ht q hq
        have hnot' : q' ∉ G (l + 1) (t + 1) := by
          intro hmem'; apply hnot
          have hmem_l : q ∈ G l t := hrank_mem t ht q hq
          by_cases hpar : l % 2 = 0
          · obtain ⟨_, f, hf0, hf⟩ := (mem_ngbwLayer_even A w hpar (t + 1) q').mp hmem'
            refine (mem_ngbwLayer_even A w hpar t q).mpr ⟨hmem_l, ?_⟩
            refine ⟨fun d => match d with | 0 => q | d + 1 => f d, rfl, fun d => ?_⟩
            cases d with
            | zero => exact ⟨hmem_l, by simpa [hf0] using hstep⟩
            | succ d => rw [show t + (d + 1) = t + 1 + d by omega]; exact hf d
          · obtain ⟨_, hallj⟩ := (mem_ngbwLayer_odd A w hpar (t + 1) q').mp hmem'
            refine (mem_ngbwLayer_odd A w hpar t q).mpr ⟨hmem_l, fun j => ?_⟩
            obtain ⟨d, f, hf0, hfH, hfStep, hfAcc⟩ := hallj j
            refine ⟨d + 1, fun s => match s with | 0 => q | s + 1 => f s, rfl, ?_, ?_, hfAcc⟩
            · intro s hs
              cases s with
              | zero => simpa using hmem_l
              | succ s => rw [show t + (s + 1) = t + 1 + s by omega]; exact hfH s (by omega)
            · intro s hs
              cases s with
              | zero => simpa [hf0] using hstep
              | succ s => rw [show t + (s + 1) = t + 1 + s by omega]; exact hfStep s (by omega)
        exact Nat.find_min' (hrank_exists (t + 1) (by omega) q' hq') hnot'
      -- For every odd-ranked `(t, q)`, find the least `j < k` such that `(t, q)` cannot reach `F_j`!
      have hodd_avoid_ex : ∀ t (ht : t ≥ T₀) q (hq : q ∈ S t),
          rankVal t ht q hq % 2 = 1 →
          ∃ j : ℕ, ∃ hj : j < k, ¬ NGBWCanReachSet A w (G (rankVal t ht q hq)) ⟨j, hj⟩ t q := by
        intro t ht q hq hodd
        have hmem := hrank_mem t ht q hq
        have hnot := hrank_not_mem t ht q hq
        set i := rankVal t ht q hq / 2
        have hreq : rankVal t ht q hq = 2 * i + 1 := by omega
        rw [hreq] at hmem hnot
        rw [show 2 * i + 1 + 1 = 2 * i + 2 by omega, hG_odd, Finset.mem_filter] at hnot
        push Not at hnot
        obtain ⟨j, hj⟩ := hnot hmem
        exact ⟨j.val, j.isLt, by simpa [hreq] using hj⟩
      let avoidIdx (t : ℕ) (ht : t ≥ T₀) (q : Fin A.states) (hq : q ∈ S t)
          (hodd : rankVal t ht q hq % 2 = 1) : Fin k :=
        let h := hodd_avoid_ex t ht q hq hodd
        ⟨Nat.find h, (Nat.find_spec h).1⟩
      have havoid_spec : ∀ t ht q hq hodd,
          ¬ NGBWCanReachSet A w (G (rankVal t ht q hq)) (avoidIdx t ht q hq hodd) t q :=
        fun t ht q hq hodd => (Nat.find_spec (hodd_avoid_ex t ht q hq hodd)).2
      have havoid_accept_false : ∀ t ht q hq hodd, A.accept (avoidIdx t ht q hq hodd) q = false := by
        intro t ht q hq hodd
        cases ha : A.accept (avoidIdx t ht q hq hodd) q
        · rfl
        · exfalso; apply havoid_spec t ht q hq hodd
          refine ⟨0, fun _ => q, rfl,
            fun s hs => by rw [Nat.le_zero.mp hs, Nat.add_zero]; exact hrank_mem t ht q hq,
            fun s hs => by omega, ha⟩
      have havoid_mono : ∀ t (ht : t ≥ T₀) q (hq : q ∈ S t) q' (hq' : q' ∈ S (t + 1))
          (hodd : rankVal t ht q hq % 2 = 1) (hodd' : rankVal (t + 1) (by omega) q' hq' % 2 = 1),
          A.step q (w t) q' = true →
          rankVal (t + 1) (by omega) q' hq' = rankVal t ht q hq →
          (avoidIdx (t + 1) (by omega) q' hq' hodd').val ≤ (avoidIdx t ht q hq hodd).val := by
        intro t ht q hq q' hq' hodd hodd' hstep heq
        refine Nat.find_min' (hodd_avoid_ex (t + 1) (by omega) q' hq' hodd') ⟨(avoidIdx t ht q hq hodd).isLt, ?_⟩
        intro hreach'
        apply havoid_spec t ht q hq hodd
        rw [heq] at hreach'
        obtain ⟨d, f, hf0, hfH, hfStep, hfAcc⟩ := hreach'
        refine ⟨d + 1, fun s => match s with | 0 => q | s + 1 => f s, rfl, ?_, ?_, hfAcc⟩
        · intro s hs
          cases s with
          | zero => simpa using hrank_mem t ht q hq
          | succ s => rw [show t + (s + 1) = t + 1 + s by omega]; exact hfH s (by omega)
        · intro s hs
          cases s with
          | zero => simpa [hf0] using hstep
          | succ s => rw [show t + (s + 1) = t + 1 + s by omega]; exact hfStep s (by omega)
      -- Define breakpoint sequence `bp` on even-ranked states from `T₀`!
      let isEven (d : ℕ) (q : Fin A.states) : Prop :=
        ∃ hq : q ∈ S (T₀ + d), rankVal (T₀ + d) (by omega) q hq % 2 = 0
      let bp : ℕ → Finset (Fin A.states) := ngbwBPSeq A w T₀ isEven
      have hbp_even : ∀ d q, q ∈ bp d → isEven d q := by
        intro d q hq
        cases d with
        | zero => simp [bp, ngbwBPSeq] at hq
        | succ d =>
          dsimp only [bp] at hq; rw [ngbwBPSeq] at hq
          by_cases h0 : ngbwBPSeq A w T₀ isEven d = ∅
          · simp only [h0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hq; exact hq
          · simp only [h0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hq; exact hq.2
      have hbp_inf : InfOften (fun d => bp d = ∅) := by
        intro D; by_contra hno; push Not at hno
        have hbp_ne : ∀ s, (bp (D + s)).Nonempty := fun s => hno (D + s) (by omega)
        have hbp_back : ∀ s q', q' ∈ bp (D + (s + 1)) →
            ∃ q ∈ bp (D + s), (ngbwStepNBW A).step q (w (T₀ + D + s)) q' = true := by
          intro s q' hq'
          have hne_prev : bp (D + s) ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (hno (D + s) (by omega))
          rw [show D + (s + 1) = (D + s) + 1 by omega] at hq'
          dsimp only [bp] at hq' hne_prev ⊢; rw [ngbwBPSeq] at hq'
          simp only [hne_prev, ↓reduceIte, Finset.mem_filter] at hq'
          simpa [ngbwStepNBW, show T₀ + (D + s) = T₀ + D + s by omega] using hq'.2.1
        obtain ⟨f, hf⟩ := exists_infPath_of_backward_closed (ngbwStepNBW A) (fun s => w (T₀ + D + s))
          (fun s => bp (D + s)) hbp_back hbp_ne
        have hf_ev : ∀ s, isEven (D + s) (f s) := fun s => hbp_even (D + s) (f s) (hf s).1
        have hfS : ∀ s, f s ∈ S (T₀ + (D + s)) := fun s => (hf_ev s).1
        have hrk_anti : ∀ s, rankVal (T₀ + (D + (s + 1))) (by omega) (f (s + 1)) (hfS (s + 1)) ≤
            rankVal (T₀ + (D + s)) (by omega) (f s) (hfS s) := by
          intro s
          have hst : A.step (f s) (w (T₀ + (D + s))) (f (s + 1)) = true := by
            simpa [ngbwStepNBW, show T₀ + (D + s) = T₀ + D + s by omega] using (hf s).2
          simpa [show T₀ + (D + (s + 1)) = T₀ + (D + s) + 1 by omega] using
            hrank_mono (T₀ + (D + s)) (by omega) (f s) (hfS s) (f (s + 1))
              (by simpa [show T₀ + (D + s) + 1 = T₀ + (D + (s + 1)) by omega] using hfS (s + 1)) hst
        obtain ⟨s₀, hs₀⟩ := nat_anti_const
          (fun s => rankVal (T₀ + (D + s)) (by omega) (f s) (hfS s)) hrk_anti
        set R := rankVal (T₀ + (D + s₀)) (by omega) (f s₀) (hfS s₀)
        have hR_ev : R % 2 = 0 := (hf_ev s₀).2
        have hinf_GR : NGBWHasInfFrom A w (G R) (T₀ + (D + s₀)) (f s₀) := by
          refine ⟨fun u => f (s₀ + u), rfl, fun u => ?_⟩
          have hm := hrank_mem (T₀ + (D + (s₀ + u))) (by omega) (f (s₀ + u)) (hfS (s₀ + u))
          rw [hs₀ (s₀ + u) (by omega)] at hm
          refine ⟨by simpa [show T₀ + (D + s₀) + u = T₀ + (D + (s₀ + u)) by omega] using hm, ?_⟩
          simpa [ngbwStepNBW, show T₀ + (D + s₀) + u = T₀ + D + (s₀ + u) by omega,
            show s₀ + (u + 1) = s₀ + u + 1 by omega] using (hf (s₀ + u)).2
        have hmem_next : f s₀ ∈ G (R + 1) (T₀ + (D + s₀)) :=
          (mem_ngbwLayer_even A w hR_ev _ _).mpr
            ⟨hrank_mem (T₀ + (D + s₀)) (by omega) (f s₀) (hfS s₀), hinf_GR⟩
        exact hrank_not_mem (T₀ + (D + s₀)) (by omega) (f s₀) (hfS s₀) hmem_next
      -- Construct `gFn t ht : Fin A.states → NGBWRankLabel A.states k` for `t ≥ T₀`!
      let gFn (t : ℕ) (ht : t ≥ T₀) : Fin A.states → NGBWRankLabel A.states k :=
        fun q =>
          if hq : q ∈ S t then
            if hodd : rankVal t ht q hq % 2 = 1 then
              some (Sum.inr (⟨rankVal t ht q hq / 2, by have := hrank_lt t ht q hq; omega⟩,
                avoidIdx t ht q hq hodd))
            else
              some (Sum.inl (⟨rankVal t ht q hq / 2, by have := hrank_lt t ht q hq; omega⟩,
                decide (q ∈ bp (t - T₀))))
          else none
      have hrank_congr : ∀ t₁ t₂ (h1 : t₁ ≥ T₀) (h2 : t₂ ≥ T₀), t₁ = t₂ →
          ∀ q (hq1 : q ∈ S t₁) (hq2 : q ∈ S t₂), rankVal t₁ h1 q hq1 = rankVal t₂ h2 q hq2 := by
        rintro t₁ _ h1 h2 rfl q hq1 hq2; rfl
      have hgFn_bp : ∀ t (ht : t ≥ T₀), ngbwRankBP (gFn t ht) = bp (t - T₀) := by
        intro t ht
        ext q
        simp only [ngbwRankBP, Finset.mem_filter, Finset.mem_univ, true_and, gFn]
        by_cases hq : q ∈ S t
        · by_cases hodd : rankVal t ht q hq % 2 = 1
          · simp only [hq, hodd, ↓reduceDIte, ngbwRankBPBit, Bool.false_eq_true, false_iff]
            intro hmem
            have hev := hbp_even (t - T₀) q hmem
            have hr_eq := hrank_congr (T₀ + (t - T₀)) t (by omega) ht (by omega) q hev.1 hq
            have := hev.2; omega
          · simp only [hq, hodd, ↓reduceDIte]
            by_cases hmem : q ∈ bp (t - T₀) <;> simp [ngbwRankBPBit, hmem]
        · simp only [hq, ↓reduceDIte, ngbwRankBPBit, Bool.false_eq_true, false_iff]
          intro hmem
          have hev := (hbp_even (t - T₀) q hmem).1
          rw [show T₀ + (t - T₀) = t by omega] at hev
          exact hq hev
      have hgFn_rank : ∀ t (ht : t ≥ T₀) q (hq : q ∈ S t) l,
          gFn t ht q = some l → ngbwLabelRank l = rankVal t ht q hq := by
        intro t ht q hq l hl
        simp only [gFn, hq, ↓reduceDIte] at hl
        by_cases hodd : rankVal t ht q hq % 2 = 1
        · simp only [hodd, ↓reduceDIte, Option.some.injEq] at hl
          rw [← hl]; simp only [ngbwLabelRank]; omega
        · simp only [hodd, ↓reduceDIte, Option.some.injEq] at hl
          rw [← hl]; simp only [ngbwLabelRank]; omega
      let σ (t : ℕ) : NGBWRankState A :=
        if ht : t < T₀ then Sum.inl (S t) else Sum.inr (gFn t (by omega))
      have hT₀_pos : 0 < T₀ := lt_of_lt_of_le (by omega) (le_max_right T_end 1)
      refine ⟨σ, ?_, ?_, ?_⟩
      · simp [σ, hT₀_pos, S, ngbwReach]
      · intro t
        by_cases ht1 : t + 1 < T₀
        · simp only [σ, ht1, show t < T₀ by omega, ↓reduceDIte, ngbwRankStepPred]
          exact hS_step t
        · by_cases ht : t < T₀
          · have hteq : t + 1 = T₀ := by omega
            simp only [σ, ht, ht1, ↓reduceDIte, ngbwRankStepPred]
            refine ⟨?_, ?_, ?_⟩
            · intro q r j hg
              by_cases hq : q ∈ S (t + 1)
              · by_cases hodd : rankVal (t + 1) (by omega) q hq % 2 = 1
                · simp only [gFn, hq, hodd, ↓reduceDIte, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hg
                  rw [← hg.2]; exact havoid_accept_false (t + 1) (by omega) q hq hodd
                · simp only [gFn, hq, hodd, ↓reduceDIte] at hg; cases hg
              · simp only [gFn, hq, ↓reduceDIte] at hg; cases hg
            · intro q'
              simp only [gFn, Option.isSome_iff_exists]
              constructor
              · rintro ⟨l, hl⟩
                by_cases hq' : q' ∈ S (t + 1)
                · exact (hS_step t q').mp hq'
                · simp only [hq', ↓reduceDIte] at hl; cases hl
              · intro h
                have hq' : q' ∈ S (t + 1) := (hS_step t q').mpr h
                by_cases hodd : rankVal (t + 1) (by omega) q' hq' % 2 = 1 <;> simp [hq', hodd]
            · rw [hgFn_bp (t + 1) (by omega), hteq, Nat.sub_self]; rfl
          · simp only [σ, ht, ht1, ↓reduceDIte, ngbwRankStepPred]
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro q r j hg
              by_cases hq : q ∈ S (t + 1)
              · by_cases hodd : rankVal (t + 1) (by omega) q hq % 2 = 1
                · simp only [gFn, hq, hodd, ↓reduceDIte, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hg
                  rw [← hg.2]; exact havoid_accept_false (t + 1) (by omega) q hq hodd
                · simp only [gFn, hq, hodd, ↓reduceDIte] at hg; cases hg
              · simp only [gFn, hq, ↓reduceDIte] at hg; cases hg
            · intro q'
              simp only [Option.isSome_iff_exists]
              constructor
              · rintro ⟨l', hl'⟩
                by_cases hq' : q' ∈ S (t + 1)
                · obtain ⟨q, hq, hstep⟩ := (hS_step t q').mp hq'
                  refine ⟨q, ?_, hstep⟩
                  by_cases hodd : rankVal t (by omega) q hq % 2 = 1
                  · exact ⟨_, by simp only [gFn, hq, hodd, ↓reduceDIte]; rfl⟩
                  · exact ⟨_, by simp only [gFn, hq, hodd, ↓reduceDIte]; rfl⟩
                · simp only [gFn, hq', ↓reduceDIte] at hl'; cases hl'
              · rintro ⟨q, ⟨l, hl⟩, hstep⟩
                by_cases hq : q ∈ S t
                · have hq' : q' ∈ S (t + 1) := (hS_step t q').mpr ⟨q, hq, hstep⟩
                  by_cases hodd : rankVal (t + 1) (by omega) q' hq' % 2 = 1
                  · exact ⟨_, by simp only [gFn, hq', hodd, ↓reduceDIte]; rfl⟩
                  · exact ⟨_, by simp only [gFn, hq', hodd, ↓reduceDIte]; rfl⟩
                · simp only [gFn, hq, ↓reduceDIte] at hl; cases hl
            · intro q q' l l' hl hstep hl'
              have hq : q ∈ S t := by
                by_contra hnot; simp only [gFn, hnot, ↓reduceDIte] at hl; cases hl
              have hq' : q' ∈ S (t + 1) := by
                by_contra hnot; simp only [gFn, hnot, ↓reduceDIte] at hl'; cases hl'
              refine ⟨?_, ?_⟩
              · rw [hgFn_rank t (by omega) q hq l hl, hgFn_rank (t + 1) (by omega) q' hq' l' hl']
                exact hrank_mono t (by omega) q hq q' hq' hstep
              · intro r j r' j' hlr hlr' hr_eq
                subst hlr; subst hlr'; subst hr_eq
                have hodd : rankVal t (by omega) q hq % 2 = 1 := by
                  have := hgFn_rank t (by omega) q hq _ hl; simp [ngbwLabelRank] at this; omega
                have hodd' : rankVal (t + 1) (by omega) q' hq' % 2 = 1 := by
                  have := hgFn_rank (t + 1) (by omega) q' hq' _ hl'; simp [ngbwLabelRank] at this; omega
                have heq_rk : rankVal (t + 1) (by omega) q' hq' = rankVal t (by omega) q hq := by
                  rw [← hgFn_rank t (by omega) q hq _ hl, ← hgFn_rank (t + 1) (by omega) q' hq' _ hl']
                  rfl
                simp only [gFn, hq, hodd, ↓reduceDIte, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hl
                simp only [gFn, hq', hodd', ↓reduceDIte, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hl'
                rw [← hl.2, ← hl'.2]
                exact havoid_mono t (by omega) q hq q' hq' hodd hodd' hstep heq_rk
            · rw [hgFn_bp t (by omega), hgFn_bp (t + 1) (by omega)]
              set d := t - T₀
              have hd1 : t + 1 - T₀ = d + 1 := by omega
              have htd : T₀ + d = t := by omega
              have htd1 : T₀ + (d + 1) = t + 1 := by omega
              have hev_iff : ∀ q', isEven (d + 1) q' ↔
                  ∃ r' b', gFn (t + 1) (by omega) q' = some (Sum.inl (r', b')) := by
                intro q'
                constructor
                · rintro ⟨hq', hev'⟩
                  have hq'1 : q' ∈ S (t + 1) := htd1 ▸ hq'
                  have hev1 : rankVal (t + 1) (by omega) q' hq'1 % 2 = 0 := by
                    have := hrank_congr (T₀ + (d + 1)) (t + 1) (by omega) (by omega) htd1 q' hq' hq'1
                    omega
                  have hnotodd : ¬ rankVal (t + 1) (by omega) q' hq'1 % 2 = 1 := by omega
                  exact ⟨_, _, by simp only [gFn, hq'1, hnotodd, ↓reduceDIte]; rfl⟩
                · rintro ⟨r', b', hg'⟩
                  by_cases hq'1 : q' ∈ S (t + 1)
                  · by_cases hodd' : rankVal (t + 1) (by omega) q' hq'1 % 2 = 1
                    · simp only [gFn, hq'1, hodd', ↓reduceDIte] at hg'; cases hg'
                    · refine ⟨htd1.symm ▸ hq'1, ?_⟩
                      have := hrank_congr (T₀ + (d + 1)) (t + 1) (by omega) (by omega) htd1 q'
                        (htd1.symm ▸ hq'1) hq'1
                      omega
                  · simp only [gFn, hq'1, ↓reduceDIte] at hg'; cases hg'
              rw [hd1]
              by_cases hbp0 : bp d = ∅
              · simp only [hbp0, ↓reduceIte]
                intro q'
                dsimp only [bp] at hbp0 ⊢; rw [ngbwBPSeq]
                simp only [hbp0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, hev_iff]
              · simp only [hbp0, ↓reduceIte]
                intro q'
                dsimp only [bp] at hbp0 ⊢; rw [ngbwBPSeq]
                simp only [hbp0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, htd, hev_iff]
      · intro m
        obtain ⟨d, hd, hbp0⟩ := hbp_inf m
        refine ⟨T₀ + d, by omega, ?_⟩
        simp only [σ, show ¬ T₀ + d < T₀ by omega, ↓reduceDIte]
        rw [hgFn_bp (T₀ + d) (by omega), Nat.add_sub_cancel_left]
        exact hbp0

/-- **Exact State-Count Bound for `ngbwRankComplement` (`ngbwRankComplement_states_le`):**
`(ngbwRankComplement A hk).states ≤ 2 ^ A.states + ((k + 2) * A.states + 1) ^ A.states`, matching
Yan's `(n - 1)! * (k / 2) ^ (n - 1)` lower bound up to a singly-exponential factor `c^n`
(`(Θ(nk))^n`, Schewe–Varghese ATVA 2012). -/
theorem ngbwRankComplement_states_le {k : ℕ} (A : NGBW α k) (hk : 0 < k) :
    (ngbwRankComplement A hk).states ≤ 2 ^ A.states + ((k + 2) * A.states + 1) ^ A.states := by
  classical
  have hstates : (ngbwRankComplement A hk).states = Fintype.card (NGBWRankState A) := by
    change @Fintype.card (NGBWRankState A) (ngbwRankStateFintype A) = Fintype.card (NGBWRankState A)
    exact @Fintype.card_congr _ _ (ngbwRankStateFintype A) _ (Equiv.refl _)
  rw [hstates, Fintype.card_sum, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin]
  have hlbl : Fintype.card (NGBWRankLabel A.states k) = (k + 2) * A.states + 1 := by
    simp only [NGBWRankLabel, Fintype.card_option, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    ring
  rw [hlbl]

end NGBWUpperBound

end PNP.YanTightBuchiComplementLowerBoundTheorem