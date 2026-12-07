/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BijectivePebbleGameAndCountingLogicCore
import PNP.SheraliAdamsCore
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The Atserias–Maneva Sherali–Adams ↔ Counting Logic `C^k` Sandwich Theorem

This module mechanizes **Albert Atserias and Elitza Maneva**, *"Sherali–Adams Relaxations and
Indistinguishability in Counting Logics"*, *SIAM J. Comput.* **42**(1):112–137 (2013),
`doi:10.1137/120867834`, together with the propositional `SAProof` bridge to `PNP.SheraliAdamsCore`:

1. **Level-`k` Sherali–Adams LP Relaxations of Graph Isomorphism (`Section 1`):**
   - Formalizes `SALevelSolution G H k` over `ℚ`: non-negative pseudo-distribution weights
     `y : Finset (Fin n × Fin n) → ℚ` normalized at `y ∅ = 1`, satisfying row and column marginal
     consistency `∑_v y(I ∪ {(u, v)}) = y(I)` and `∑_u y(I ∪ {(u, v)}) = y(I)` for `|I| < k`,
     with positive support restricted to partial isomorphisms `IsFinsetPartialIso G H I`.
   - Formalizes Atserias–Maneva's linear matrix-commutation `AX = XB` relaxation
     `SALinearIsoSolution G H k` (`∑_{u'} A_{u,u'} y(I ∪ {(u', v)}) = ∑_{v'} B_{v,v'} y(I ∪ {(u, v')})`
     for `|I| < k` with partial-bijection support), proving the level-shift embeddings
     `SALinearIsoSolution G H (k + 1) → SALevelSolution G H k` and
     `SALevelSolution G H (k + 1) → SALinearIsoSolution G H k`.

2. **Direction 1 — Hall / Birkhoff–von Neumann Core & `SA_k ⇒ BijPebble_k` (`Section 2`):**
   - Proves `doubly_stochastic_has_pos_bijection`: every `n × n` doubly stochastic rational matrix
     admits a permutation `f : FinBij n` supported strictly on positive entries (via Hall's
     Marriage Theorem `Finset.all_card_le_biUnion_card_iff_existsInjective'`).
   - Proves `saLevel_implies_bijPebble`: any `SALevelSolution G H k` induces a winning Duplicator
     strategy in Hella's Bijective `k`-Pebble Game (`Win cfg := 0 < S.y (setOfCfg cfg)`), and
     therefore `CountingLogicEquiv G H k` and `KWLIndistinguishable G H k`.

3. **Direction 2 — Orbit-Averaging `BijPebble_k ⇒ SA_k` & Full Sandwich (`Section 3`):**
   - Given `DuplicatorWinsBijPebble G H k`, defines `y(I) := 1 / |Orb_G(a)|` on `C^k`-equivalent
     partial bijections `I` of size `≤ k` (and `0` otherwise), proving order independence, the
     fiber-product cardinality law `|Orb_G(a, u)| = |Orb_G(a)| · deg_G(a, u)`, and both row and
     column marginal consistency (`bijPebble_implies_saLevel`).
   - Packages both directions into `atserias_maneva_sandwich_theorem`: exact equivalence
     `Nonempty (SALevelSolution G H k) ↔ DuplicatorWinsBijPebble G H k ↔ CountingLogicEquiv G H k ↔
     KWLIndistinguishable G H k` and the exact linear-system sandwich
     `SALinearIsoSolution G H (k + 1) → CountingLogicEquiv G H k` and
     `CountingLogicEquiv G H (k + 1) → SALinearIsoSolution G H k`.

4. **Propositional CNF Encoding `graphIsoCNF` & `SAProof` Degree Lower-Bound Bridge (`Section 4`):**
   - Defines `graphIsoCNF G H : CNF (n * n)`, proves `graphIsoCNF_sat_iff_iso`, lifts any
     `SALevelSolution G H k` to a `BlockConsistentLocalDist` and degree-`(k - 1)`
     `SAPseudoExpectation` (`saLevel_gives_saPseudoExpectation`), and proves
     `bijPebble_blocks_saProof`: if `DuplicatorWinsBijPebble G H k` (`1 ≤ n, 1 ≤ k`), then every
     `SAProof (graphIsoCNF G H)` has `SA`-degree at least `k`.

## References

- Albert Atserias and Elitza Maneva (2013), *Sherali–Adams relaxations and indistinguishability
  in counting logics*, SIAM J. Comput. 42(1):112–137.
- Martin Grohe and Martin Otto (2015), *Pebble games and linear equations*, J. Symbolic Logic
  80(3):797–823.
- Hanif D. Sherali and Warren P. Adams (1990), *A hierarchy of relaxations between the continuous
  and convex hull representations for zero-one programming problems*, SIAM J. Discrete Math.
  3(3):411–430.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AtseriasManevaSAToCountingLogicSandwich

open Classical
open PNP.GraphOrderingPrincipleCore
open PNP.BijectivePebbleGameAndCountingLogicCore
open PNP.SheraliAdamsCore
open PNP.DAGResolutionWidthSize
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.FiniteSearch

/-! ## Section 1: Sherali–Adams LP Relaxations `SA_k(G, H)` & Linear `AX = XB` Relaxation -/

/-- Partial-bijection predicate on a finite set of vertex pairs `I : Finset (Fin n × Fin n)`. -/
def IsFinsetPartialBij {n : Nat} (I : Finset (Fin n × Fin n)) : Prop :=
  ∀ p₁ ∈ I, ∀ p₂ ∈ I, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2

/-- Partial-isomorphism predicate on a finite set of vertex pairs `I : Finset (Fin n × Fin n)`
between `G` and `H`. -/
def IsFinsetPartialIso {n : Nat} (G H : SimpleGraphSpec n)
    (I : Finset (Fin n × Fin n)) : Prop :=
  ∀ p₁ ∈ I, ∀ p₂ ∈ I, (p₁.1 = p₂.1 ↔ p₁.2 = p₂.2) ∧ G.adj p₁.1 p₂.1 = H.adj p₁.2 p₂.2

/-- Every partial isomorphism is a partial bijection. -/
theorem IsFinsetPartialIso.toPartialBij {n : Nat} {G H : SimpleGraphSpec n}
    {I : Finset (Fin n × Fin n)} (h : IsFinsetPartialIso G H I) :
    IsFinsetPartialBij I :=
  fun p₁ hp₁ p₂ hp₂ => (h p₁ hp₁ p₂ hp₂).1

/-- Level-`k` Sherali–Adams LP relaxation `SA_k(G, H)` of Graph Isomorphism over `ℚ`:
non-negative rational weights on vertex-pair sets of size `≤ k`, normalized at `∅`, satisfying
row and column marginal consistency for `|I| < k` and supported on partial isomorphisms. -/
structure SALevelSolution {n : Nat} (G H : SimpleGraphSpec n) (k : Nat) where
  y : Finset (Fin n × Fin n) → ℚ
  nonneg : ∀ I : Finset (Fin n × Fin n), I.card ≤ k → 0 ≤ y I
  norm_empty : y ∅ = 1
  row_marginal : ∀ I : Finset (Fin n × Fin n), I.card < k → ∀ u : Fin n,
    (∑ v : Fin n, y (insert (u, v) I)) = y I
  col_marginal : ∀ I : Finset (Fin n × Fin n), I.card < k → ∀ v : Fin n,
    (∑ u : Fin n, y (insert (u, v) I)) = y I
  partial_iso_support : ∀ I : Finset (Fin n × Fin n), I.card ≤ k → 0 < y I →
    IsFinsetPartialIso G H I

/-- Atserias–Maneva level-`k` Sherali–Adams relaxation of the linear matrix-commutation system
`AX = XB, X 1 = 1, X^T 1 = 1, X ≥ 0` over `ℚ`: partial-bijection support on size `≤ k` plus
lifted adjacency commutation `∑_{u'} A_{u, u'} y(I ∪ {(u', v)}) = ∑_{v'} B_{v, v'} y(I ∪ {(u, v')})`
for all `|I| < k`. -/
structure SALinearIsoSolution {n : Nat} (G H : SimpleGraphSpec n) (k : Nat) where
  y : Finset (Fin n × Fin n) → ℚ
  nonneg : ∀ I : Finset (Fin n × Fin n), I.card ≤ k → 0 ≤ y I
  norm_empty : y ∅ = 1
  row_marginal : ∀ I : Finset (Fin n × Fin n), I.card < k → ∀ u : Fin n,
    (∑ v : Fin n, y (insert (u, v) I)) = y I
  col_marginal : ∀ I : Finset (Fin n × Fin n), I.card < k → ∀ v : Fin n,
    (∑ u : Fin n, y (insert (u, v) I)) = y I
  partial_bij_support : ∀ I : Finset (Fin n × Fin n), I.card ≤ k → 0 < y I →
    IsFinsetPartialBij I
  adj_commute : ∀ I : Finset (Fin n × Fin n), I.card < k → ∀ u v : Fin n,
    (∑ u' : Fin n, if G.adj u u' = true then y (insert (u', v) I) else 0) =
    (∑ v' : Fin n, if H.adj v v' = true then y (insert (u, v') I) else 0)

/-- Restriction of a `SALevelSolution` to any lower level `k₁ ≤ k₂`. -/
def SALevelSolution.down {n k₁ k₂ : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k₂) (h : k₁ ≤ k₂) : SALevelSolution G H k₁ where
  y := S.y
  nonneg := fun I hI => S.nonneg I (Nat.le_trans hI h)
  norm_empty := S.norm_empty
  row_marginal := fun I hI => S.row_marginal I (Nat.lt_of_lt_of_le hI h)
  col_marginal := fun I hI => S.col_marginal I (Nat.lt_of_lt_of_le hI h)
  partial_iso_support := fun I hI => S.partial_iso_support I (Nat.le_trans hI h)

/-- Any level-`(k + 1)` linear-commutation Sherali–Adams solution `SALinearIsoSolution G H (k + 1)`
induces a level-`k` partial-isomorphism solution `SALevelSolution G H k`. -/
def SALinearIsoSolution.toSALevel {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALinearIsoSolution G H (k + 1)) : SALevelSolution G H k where
  y := S.y
  nonneg := fun I hI => S.nonneg I (Nat.le_trans hI (Nat.le_succ k))
  norm_empty := S.norm_empty
  row_marginal := fun I hI => S.row_marginal I (Nat.lt_trans hI (Nat.lt_succ_self k))
  col_marginal := fun I hI => S.col_marginal I (Nat.lt_trans hI (Nat.lt_succ_self k))
  partial_iso_support := fun I hI hpos => by
    have hbij := S.partial_bij_support I (Nat.le_trans hI (Nat.le_succ k)) hpos
    intro p₁ hp₁ p₂ hp₂
    refine ⟨hbij p₁ hp₁ p₂ hp₂, ?_⟩
    have hcomm := S.adj_commute I (Nat.lt_succ_of_le hI) p₂.1 p₁.2
    have hlhs : (∑ u' : Fin n, if G.adj p₂.1 u' = true then S.y (insert (u', p₁.2) I) else 0) =
        if G.adj p₂.1 p₁.1 = true then S.y I else 0 := by
      rw [Finset.sum_eq_single p₁.1]
      · rw [Finset.insert_eq_of_mem hp₁]
      · intro u' _ hne
        split_ifs with hadj
        · have hle : (insert (u', p₁.2) I).card ≤ k + 1 :=
            Nat.le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ hI)
          have hnn := S.nonneg (insert (u', p₁.2) I) hle
          rcases lt_or_eq_of_le hnn with hgt | heq
          · have hb := S.partial_bij_support _ hle hgt (u', p₁.2) (Finset.mem_insert_self _ _)
              p₁ (Finset.mem_insert_of_mem hp₁)
            exact False.elim (hne (hb.mpr rfl))
          · exact heq.symm
        · rfl
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    have hrhs : (∑ v' : Fin n, if H.adj p₁.2 v' = true then S.y (insert (p₂.1, v') I) else 0) =
        if H.adj p₁.2 p₂.2 = true then S.y I else 0 := by
      rw [Finset.sum_eq_single p₂.2]
      · rw [Finset.insert_eq_of_mem hp₂]
      · intro v' _ hne
        split_ifs with hadj
        · have hle : (insert (p₂.1, v') I).card ≤ k + 1 :=
            Nat.le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ hI)
          have hnn := S.nonneg (insert (p₂.1, v') I) hle
          rcases lt_or_eq_of_le hnn with hgt | heq
          · have hb := S.partial_bij_support _ hle hgt (p₂.1, v') (Finset.mem_insert_self _ _)
              p₂ (Finset.mem_insert_of_mem hp₂)
            exact False.elim (hne (hb.mp rfl))
          · exact heq.symm
        · rfl
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    rw [hlhs, hrhs] at hcomm
    rw [G.symm p₁.1 p₂.1]
    cases hg : G.adj p₂.1 p₁.1 <;> cases hh : H.adj p₁.2 p₂.2
    · rfl
    · simp only [hg, hh, Bool.false_eq_true, ↓reduceIte] at hcomm
      exact False.elim ((ne_of_lt hpos) hcomm)
    · simp only [hg, hh, Bool.false_eq_true, ↓reduceIte] at hcomm
      exact False.elim ((ne_of_gt hpos) hcomm)
    · rfl

/-- Any level-`(k + 1)` partial-isomorphism Sherali–Adams solution `SALevelSolution G H (k + 1)`
satisfies the level-`k` linear matrix-commutation system `SALinearIsoSolution G H k`. -/
def SALevelSolution.toSALinearIso {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H (k + 1)) : SALinearIsoSolution G H k where
  y := S.y
  nonneg := fun I hI => S.nonneg I (Nat.le_trans hI (Nat.le_succ k))
  norm_empty := S.norm_empty
  row_marginal := fun I hI => S.row_marginal I (Nat.lt_trans hI (Nat.lt_succ_self k))
  col_marginal := fun I hI => S.col_marginal I (Nat.lt_trans hI (Nat.lt_succ_self k))
  partial_bij_support := fun I hI hpos =>
    (S.partial_iso_support I (Nat.le_trans hI (Nat.le_succ k)) hpos).toPartialBij
  adj_commute := fun I hI u v => by
    have hstep1 : ∀ u' : Fin n,
        (if G.adj u u' = true then S.y (insert (u', v) I) else 0) =
        ∑ v' : Fin n, if G.adj u u' = true then S.y (insert (u, v') (insert (u', v) I)) else 0 := by
      intro u'
      have hcard : (insert (u', v) I).card < k + 1 :=
        Nat.lt_of_le_of_lt (Finset.card_insert_le _ _) (Nat.succ_lt_succ hI)
      by_cases hg : G.adj u u' = true
      · simp only [hg, ↓reduceIte]
        exact (S.row_marginal (insert (u', v) I) hcard u).symm
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
    have hstep2 : ∀ v' : Fin n,
        (if H.adj v v' = true then S.y (insert (u, v') I) else 0) =
        ∑ u' : Fin n, if H.adj v v' = true then S.y (insert (u', v) (insert (u, v') I)) else 0 := by
      intro v'
      have hcard : (insert (u, v') I).card < k + 1 :=
        Nat.lt_of_le_of_lt (Finset.card_insert_le _ _) (Nat.succ_lt_succ hI)
      by_cases hh : H.adj v v' = true
      · simp only [hh, ↓reduceIte]
        exact (S.col_marginal (insert (u, v') I) hcard v).symm
      · simp only [hh, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
    calc (∑ u' : Fin n, if G.adj u u' = true then S.y (insert (u', v) I) else 0)
        = ∑ u' : Fin n, ∑ v' : Fin n,
            if G.adj u u' = true then S.y (insert (u, v') (insert (u', v) I)) else 0 :=
          Finset.sum_congr rfl fun u' _ => hstep1 u'
      _ = ∑ u' : Fin n, ∑ v' : Fin n,
            if H.adj v v' = true then S.y (insert (u', v) (insert (u, v') I)) else 0 := by
          refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
          have hcomm_ins : insert (u, v') (insert (u', v) I) =
              insert (u', v) (insert (u, v') I) := Finset.insert_comm _ _ _
          rw [hcomm_ins]
          have hcard2 : (insert (u', v) (insert (u, v') I)).card ≤ k + 1 := by
            have h1 := Finset.card_insert_le (u', v) (insert (u, v') I)
            have h2 := Finset.card_insert_le (u, v') I
            omega
          have hnn := S.nonneg _ hcard2
          rcases lt_or_eq_of_le hnn with hpos | hzero
          · have hiso := S.partial_iso_support _ hcard2 hpos
            have hadj := (hiso (u, v') (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              (u', v) (Finset.mem_insert_self _ _)).2
            rw [H.symm v v', ← hadj]
          · rw [← hzero]; split_ifs <;> rfl
      _ = ∑ v' : Fin n, ∑ u' : Fin n,
            if H.adj v v' = true then S.y (insert (u', v) (insert (u, v') I)) else 0 :=
          Finset.sum_comm
      _ = ∑ v' : Fin n, if H.adj v v' = true then S.y (insert (u, v') I) else 0 :=
          Finset.sum_congr rfl fun v' _ => (hstep2 v').symm

/-! ## Section 2: Doubly-Stochastic Support Bijection & Direction 1 (`SA_k ⇒ BijPebble_k`) -/

/-- Turn an injective endomap `f : Fin n → Fin n` into a `FinBij n`. -/
noncomputable def finBijOfInjective {n : Nat} (f : Fin n → Fin n)
    (hinj : Function.Injective f) : FinBij n := by
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  let e : Fin n ≃ Fin n := Equiv.ofBijective f hbij
  exact ⟨e, e.symm, e.left_inv, e.right_inv⟩

/-- **Doubly-Stochastic Support Bijection (Hall / Birkhoff–von Neumann Core):**
Every `n × n` doubly stochastic rational matrix `M` (`M u v ≥ 0`, every row sum `= 1`, every
column sum `= 1`) admits a bijection `f : FinBij n` supported strictly on positive entries
`∀ u, 0 < M u (f.toFun u)`. -/
theorem doubly_stochastic_has_pos_bijection {n : Nat} (M : Fin n → Fin n → ℚ)
    (hnn : ∀ u v : Fin n, 0 ≤ M u v)
    (hrow : ∀ u : Fin n, (∑ v : Fin n, M u v) = 1)
    (hcol : ∀ v : Fin n, (∑ u : Fin n, M u v) = 1) :
    ∃ f : FinBij n, ∀ u : Fin n, 0 < M u (f.toFun u) := by
  let t : Fin n → Finset (Fin n) := fun u => Finset.univ.filter (fun v => 0 < M u v)
  have hhall : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion t).card := by
    intro s
    let T := s.biUnion t
    have hq : (s.card : ℚ) ≤ (T.card : ℚ) := by
      calc (s.card : ℚ)
          = ∑ _u ∈ s, (1 : ℚ) := by simp
        _ = ∑ u ∈ s, ∑ v : Fin n, M u v :=
            Finset.sum_congr rfl fun u _ => (hrow u).symm
        _ = ∑ u ∈ s, ∑ v ∈ T, M u v := by
            refine Finset.sum_congr rfl fun u hu => ?_
            refine (Finset.sum_subset (Finset.subset_univ T) fun v _ hvT => ?_).symm
            rcases lt_or_eq_of_le (hnn u v) with hpos | hzero
            · exfalso
              exact hvT (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpos⟩⟩)
            · exact hzero.symm
        _ = ∑ v ∈ T, ∑ u ∈ s, M u v := Finset.sum_comm
        _ ≤ ∑ v ∈ T, ∑ u : Fin n, M u v := by
            refine Finset.sum_le_sum fun v _ => ?_
            exact Finset.sum_le_univ_sum_of_nonneg fun u => hnn u v
        _ = ∑ _v ∈ T, (1 : ℚ) := Finset.sum_congr rfl fun v _ => hcol v
        _ = (T.card : ℚ) := by simp
    exact_mod_cast hq
  obtain ⟨f, hinj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  refine ⟨finBijOfInjective f hinj, fun u => ?_⟩
  have hm := hmem u
  dsimp only [t] at hm
  exact (Finset.mem_filter.mp hm).2

/-- Finite set of pebbled vertex pairs present in `cfg : PebbleConfig n k`. -/
def setOfCfg {n k : Nat} (cfg : PebbleConfig n k) : Finset (Fin n × Fin n) :=
  Finset.univ.biUnion fun i : Fin k =>
    match cfg i with
    | none => ∅
    | some p => {p}

/-- Membership characterization for `setOfCfg cfg`. -/
theorem mem_setOfCfg_iff {n k : Nat} (cfg : PebbleConfig n k) (p : Fin n × Fin n) :
    p ∈ setOfCfg cfg ↔ ∃ i : Fin k, cfg i = some p := by
  dsimp only [setOfCfg]
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i, _, hi⟩
    cases hci : cfg i with
    | none => rw [hci] at hi; exact False.elim (Finset.notMem_empty _ hi)
    | some q =>
        rw [hci] at hi
        obtain rfl := Finset.mem_singleton.mp hi
        exact ⟨i, hci⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ i, by rw [hi]; exact Finset.mem_singleton_self p⟩

/-- `setOfCfg (emptyConfig n k) = ∅`. -/
theorem setOfCfg_empty (n k : Nat) : setOfCfg (emptyConfig n k) = ∅ := by
  ext p
  rw [mem_setOfCfg_iff]
  simp only [emptyConfig, reduceCtorEq, exists_false, Finset.notMem_empty]

/-- Cardinality of `setOfCfg cfg` is at most `k`. -/
theorem setOfCfg_card_le {n k : Nat} (cfg : PebbleConfig n k) :
    (setOfCfg cfg).card ≤ k := by
  have h1 : (setOfCfg cfg).card ≤ ∑ i : Fin k, (match cfg i with | none => ∅ | some p => ({p} : Finset _)).card :=
    Finset.card_biUnion_le
  have h2 : (∑ i : Fin k, (match cfg i with | none => ∅ | some p => ({p} : Finset _)).card) ≤
      ∑ _i : Fin k, 1 := by
    refine Finset.sum_le_sum fun i _ => ?_
    cases cfg i <;> simp
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  exact Nat.le_trans h1 h2

/-- Removing pebble `i` leaves strictly fewer than `k` pebbled pairs in `setOfCfg`. -/
theorem setOfCfg_erase_card_lt {n k : Nat} (cfg : PebbleConfig n k) (i : Fin k) :
    (setOfCfg (setPebble cfg i none)).card < k := by
  have hsub : setOfCfg (setPebble cfg i none) ⊆
      (Finset.univ.erase i).biUnion fun j : Fin k =>
        match cfg j with | none => ∅ | some p => {p} := by
    intro p hp
    obtain ⟨j, hj⟩ := (mem_setOfCfg_iff _ p).mp hp
    dsimp only [setPebble] at hj
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte, reduceCtorEq] at hj
    · simp only [hji, ↓reduceIte] at hj
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, ?_⟩
      rw [hj]; exact Finset.mem_singleton_self p
  have h1 := Finset.card_le_card hsub
  have h2 : ((Finset.univ.erase i).biUnion fun j : Fin k =>
      match cfg j with | none => ∅ | some p => ({p} : Finset _)).card ≤
      ∑ j ∈ Finset.univ.erase i, (match cfg j with | none => ∅ | some p => ({p} : Finset _)).card :=
    Finset.card_biUnion_le
  have h3 : (∑ j ∈ Finset.univ.erase i,
      (match cfg j with | none => ∅ | some p => ({p} : Finset _)).card) ≤
      ∑ _j ∈ Finset.univ.erase i, 1 := by
    refine Finset.sum_le_sum fun j _ => ?_
    cases cfg j <;> simp
  simp only [Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h3
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  omega

/-- Placing pebble `i` on `some (u, v)` inserts `(u, v)` into `setOfCfg (setPebble cfg i none)`. -/
theorem setOfCfg_setPebble_some {n k : Nat} (cfg : PebbleConfig n k) (i : Fin k) (u v : Fin n) :
    setOfCfg (setPebble cfg i (some (u, v))) = insert (u, v) (setOfCfg (setPebble cfg i none)) := by
  ext p
  rw [mem_setOfCfg_iff, Finset.mem_insert, mem_setOfCfg_iff]
  constructor
  · rintro ⟨j, hj⟩
    dsimp only [setPebble] at hj
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte, Option.some.injEq] at hj
      exact Or.inl hj.symm
    · simp only [hji, ↓reduceIte] at hj
      exact Or.inr ⟨j, by dsimp only [setPebble]; simp only [hji, ↓reduceIte]; exact hj⟩
  · rintro (rfl | ⟨j, hj⟩)
    · exact ⟨i, by dsimp only [setPebble]; simp⟩
    · dsimp only [setPebble] at hj
      by_cases hji : j = i
      · simp only [hji, ↓reduceIte, reduceCtorEq] at hj
      · simp only [hji, ↓reduceIte] at hj
        exact ⟨j, by dsimp only [setPebble]; simp only [hji, ↓reduceIte]; exact hj⟩

/-- Positivity of `S.y (insert p I)` implies positivity of `S.y I` when `I.card < k`. -/
theorem SALevelSolution.pos_of_insert_pos {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) {I : Finset (Fin n × Fin n)} (hI : I.card < k)
    {p : Fin n × Fin n} (hpos : 0 < S.y (insert p I)) :
    0 < S.y I := by
  rw [← S.row_marginal I hI p.1]
  have hle : S.y (insert (p.1, p.2) I) ≤ ∑ v : Fin n, S.y (insert (p.1, v) I) :=
    Finset.single_le_sum (fun v _ => S.nonneg _ (Nat.le_trans (Finset.card_insert_le _ _) hI))
      (Finset.mem_univ p.2)
  exact lt_of_lt_of_le hpos hle

/-- If `setOfCfg cfg` is a `IsFinsetPartialIso`, then `isPartialIso G H cfg = true`. -/
theorem isPartialIso_of_finsetPartialIso {n k : Nat} {G H : SimpleGraphSpec n}
    {cfg : PebbleConfig n k} (h : IsFinsetPartialIso G H (setOfCfg cfg)) :
    isPartialIso G H cfg = true := by
  rw [isPartialIso_eq_true_iff]
  intro i j u₁ v₁ u₂ v₂ hi hj
  exact h (u₁, v₁) ((mem_setOfCfg_iff cfg _).mpr ⟨i, hi⟩)
    (u₂, v₂) ((mem_setOfCfg_iff cfg _).mpr ⟨j, hj⟩)

/-- **Atserias–Maneva Direction 1 (`saLevel_implies_bijPebble`):**
Any level-`k` Sherali–Adams solution `S : SALevelSolution G H k` induces an explicit winning
Duplicator strategy in Hella's Bijective `k`-Pebble Game (`DuplicatorWinsBijPebble G H k`). -/
theorem saLevel_implies_bijPebble {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) : DuplicatorWinsBijPebble G H k := by
  refine ⟨{
    Win := fun cfg => 0 < S.y (setOfCfg cfg)
    start_win := by rw [setOfCfg_empty, S.norm_empty]; norm_num
    win_partialIso := fun cfg hpos =>
      isPartialIso_of_finsetPartialIso (S.partial_iso_support (setOfCfg cfg) (setOfCfg_card_le cfg) hpos)
    win_step := fun cfg hpos i => by
      let I := setOfCfg (setPebble cfg i none)
      have hI_lt : I.card < k := setOfCfg_erase_card_lt cfg i
      have hI_pos : 0 < S.y I := by
        cases hci : cfg i with
        | none =>
            have heq : setPebble cfg i none = cfg := by
              funext j; dsimp only [setPebble]; by_cases h : j = i <;> simp [h, hci]
            simpa only [I, heq] using hpos
        | some p =>
            have heq : setOfCfg cfg = insert p I := by
              have h1 := setOfCfg_setPebble_some cfg i p.1 p.2
              have h2 : setPebble cfg i (some (p.1, p.2)) = cfg := by
                funext j; dsimp only [setPebble]; by_cases h : j = i <;> simp [h, hci]
              rwa [h2] at h1
            rw [heq] at hpos
            exact S.pos_of_insert_pos hI_lt hpos
      let M : Fin n → Fin n → ℚ := fun u v => S.y (insert (u, v) I) / S.y I
      have hM_nn : ∀ u v : Fin n, 0 ≤ M u v := fun u v =>
        div_nonneg (S.nonneg _ (Nat.le_trans (Finset.card_insert_le _ _) hI_lt)) (le_of_lt hI_pos)
      have hM_row : ∀ u : Fin n, (∑ v : Fin n, M u v) = 1 := fun u => by
        dsimp only [M]
        rw [← Finset.sum_div, S.row_marginal I hI_lt u, div_self (ne_of_gt hI_pos)]
      have hM_col : ∀ v : Fin n, (∑ u : Fin n, M u v) = 1 := fun v => by
        dsimp only [M]
        rw [← Finset.sum_div, S.col_marginal I hI_lt v, div_self (ne_of_gt hI_pos)]
      obtain ⟨f, hf⟩ := doubly_stochastic_has_pos_bijection M hM_nn hM_row hM_col
      refine ⟨f, fun u => ?_⟩
      rw [setOfCfg_setPebble_some]
      have hmu := hf u
      dsimp only [M] at hmu
      exact (div_pos_iff_of_pos_right hI_pos).mp hmu
  }⟩

/-- Corollary: `SALevelSolution G H k` implies `C^k`-indistinguishability. -/
theorem saLevel_implies_countingLogicEquiv {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) : CountingLogicEquiv G H k :=
  (duplicatorWinsBijPebble_iff_countingLogicEquiv G H k).mp (saLevel_implies_bijPebble S)

/-- Corollary: `SALevelSolution G H k` implies `k-OWL`-indistinguishability. -/
theorem saLevel_implies_kwlIndistinguishable {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) : KWLIndistinguishable G H k :=
  (duplicatorWinsBijPebble_iff_kwlIndistinguishable G H k).mp (saLevel_implies_bijPebble S)

/-- Corollary: Atserias–Maneva's level-`(k + 1)` linear `AX = XB` relaxation implies
`DuplicatorWinsBijPebble G H k` and `CountingLogicEquiv G H k`. -/
theorem saLinearIso_implies_countingLogicEquiv {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALinearIsoSolution G H (k + 1)) : CountingLogicEquiv G H k :=
  saLevel_implies_countingLogicEquiv S.toSALevel

/-! ## Section 3: Direction 2 — Orbit-Averaging `BijPebble_k ⇒ SA_k` & Full Sandwich -/

/-- Embed two `m`-tuples `a, b : Fin m → Fin n` (`m ≤ k`) into the first `m` pebble slots of
`PebbleConfig n k`. -/
def prefixCfg {n m k : Nat} (_hm : m ≤ k) (a b : Fin m → Fin n) : PebbleConfig n k :=
  fun i => if h : i.val < m then some (a ⟨i.val, h⟩, b ⟨i.val, h⟩) else none

/-- Extend an `m`-tuple `a : Fin m → Fin n` by appending `u : Fin n` at position `m`. -/
def snocTuple {n m : Nat} (a : Fin m → Fin n) (u : Fin n) : Fin (m + 1) → Fin n :=
  fun i => if h : i.val < m then a ⟨i.val, h⟩ else u

/-- Drop the last coordinate of an `(m + 1)`-tuple. -/
def initTuple {n m : Nat} (a : Fin (m + 1) → Fin n) : Fin m → Fin n :=
  fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

/-- `C^k` / Bijective-`k`-Pebble equivalence of `m`-tuples (`m ≤ k`) across graphs `G₁, G₂`. -/
def TupleEquiv {n m : Nat} (G₁ G₂ : SimpleGraphSpec n) (k : Nat) (hm : m ≤ k)
    (a b : Fin m → Fin n) : Prop :=
  DuplicatorWinsAllRounds G₁ G₂ k (prefixCfg hm a b)

/-- Extend a permutation `σ : FinBij m` (`m ≤ k`) to a pebble bijection `FinBij k` fixing `≥ m`. -/
def extendFinBij {m k : Nat} (hm : m ≤ k) (σ : FinBij m) : FinBij k where
  toFun := fun i =>
    if h : i.val < m then ⟨(σ.toFun ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (σ.toFun _).isLt hm⟩
    else i
  invFun := fun i =>
    if h : i.val < m then ⟨(σ.invFun ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (σ.invFun _).isLt hm⟩
    else i
  left_inv := fun i => by
    by_cases h : i.val < m
    · have h2 : (σ.toFun ⟨i.val, h⟩).val < m := (σ.toFun ⟨i.val, h⟩).isLt
      simp only [h, h2, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      have he : (⟨(σ.toFun ⟨i.val, h⟩).val, h2⟩ : Fin m) = σ.toFun ⟨i.val, h⟩ := Fin.ext rfl
      rw [he, σ.left_inv ⟨i.val, h⟩]
    · simp only [h, ↓reduceDIte]
  right_inv := fun i => by
    by_cases h : i.val < m
    · have h2 : (σ.invFun ⟨i.val, h⟩).val < m := (σ.invFun ⟨i.val, h⟩).isLt
      simp only [h, h2, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      have he : (⟨(σ.invFun ⟨i.val, h⟩).val, h2⟩ : Fin m) = σ.invFun ⟨i.val, h⟩ := Fin.ext rfl
      rw [he, σ.right_inv ⟨i.val, h⟩]
    · simp only [h, ↓reduceDIte]

/-- Reflexivity of `TupleEquiv`. -/
theorem TupleEquiv.refl {n m k : Nat} (G : SimpleGraphSpec n) (hm : m ≤ k) (a : Fin m → Fin n) :
    TupleEquiv G G k hm a a := by
  intro r
  have heq : prefixCfg hm a a = combineCfg (cfgFst (prefixCfg hm a a)) (cfgFst (prefixCfg hm a a)) := by
    funext i; dsimp only [prefixCfg, combineCfg, cfgFst]
    by_cases h : i.val < m <;> simp [h]
  rw [heq]
  exact DuplicatorWinsRounds.refl G r _

/-- Symmetry of `TupleEquiv`. -/
theorem TupleEquiv.symm {n m k : Nat} {G₁ G₂ : SimpleGraphSpec n} {hm : m ≤ k}
    {a b : Fin m → Fin n} (h : TupleEquiv G₁ G₂ k hm a b) :
    TupleEquiv G₂ G₁ k hm b a := by
  intro r
  have heq : swapCfg (prefixCfg hm a b) = prefixCfg hm b a := by
    funext i; dsimp only [swapCfg, prefixCfg]
    by_cases hlt : i.val < m <;> simp [hlt]
  rw [← heq]
  exact (h r).symm

/-- Transitivity of `TupleEquiv`. -/
theorem TupleEquiv.trans {n m k : Nat} {G₁ G₂ G₃ : SimpleGraphSpec n} {hm : m ≤ k}
    {a b c : Fin m → Fin n}
    (h1 : TupleEquiv G₁ G₂ k hm a b) (h2 : TupleEquiv G₂ G₃ k hm b c) :
    TupleEquiv G₁ G₃ k hm a c := by
  intro r
  let oa : OneCfg n k := fun i => if h : i.val < m then some (a ⟨i.val, h⟩) else none
  let ob : OneCfg n k := fun i => if h : i.val < m then some (b ⟨i.val, h⟩) else none
  let oc : OneCfg n k := fun i => if h : i.val < m then some (c ⟨i.val, h⟩) else none
  have hab : prefixCfg hm a b = combineCfg oa ob := by
    funext i; dsimp only [prefixCfg, combineCfg, oa, ob]
    by_cases h : i.val < m <;> simp [h]
  have hbc : prefixCfg hm b c = combineCfg ob oc := by
    funext i; dsimp only [prefixCfg, combineCfg, ob, oc]
    by_cases h : i.val < m <;> simp [h]
  have hac : prefixCfg hm a c = combineCfg oa oc := by
    funext i; dsimp only [prefixCfg, combineCfg, oa, oc]
    by_cases h : i.val < m <;> simp [h]
  have hd1 : SameDom oa ob := fun i => by
    dsimp only [oa, ob]; by_cases h : i.val < m <;> simp [h]
  have hd2 : SameDom ob oc := fun i => by
    dsimp only [ob, oc]; by_cases h : i.val < m <;> simp [h]
  rw [hac]
  have hw1 := h1 r; rw [hab] at hw1
  have hw2 := h2 r; rw [hbc] at hw2
  exact DuplicatorWinsRounds.trans hd1 hd2 hw1 hw2

/-- `TupleEquiv` is invariant under permuting tuple coordinates by `σ : FinBij m`. -/
theorem TupleEquiv.reindex {n m k : Nat} {G₁ G₂ : SimpleGraphSpec n} {hm : m ≤ k}
    (σ : FinBij m) {a b : Fin m → Fin n} (h : TupleEquiv G₁ G₂ k hm a b) :
    TupleEquiv G₁ G₂ k hm (fun j => a (σ.toFun j)) (fun j => b (σ.toFun j)) := by
  intro r
  have heq : reindexCfg (extendFinBij hm σ) (prefixCfg hm a b) =
      prefixCfg hm (fun j => a (σ.toFun j)) (fun j => b (σ.toFun j)) := by
    funext i
    dsimp only [reindexCfg, extendFinBij, prefixCfg]
    by_cases hlt : i.val < m
    · have h2 : (σ.toFun ⟨i.val, hlt⟩).val < m := (σ.toFun ⟨i.val, hlt⟩).isLt
      simp only [hlt, h2, ↓reduceDIte]
    · simp only [hlt, ↓reduceDIte]
  rw [← heq]
  exact DuplicatorWinsRounds.reindex (extendFinBij hm σ) (h r)

/-- Dropping the last coordinate preserves `TupleEquiv`. -/
theorem TupleEquiv.init {n m k : Nat} {G₁ G₂ : SimpleGraphSpec n} {hm : m < k}
    {a b : Fin (m + 1) → Fin n} (h : TupleEquiv G₁ G₂ k (Nat.succ_le_of_lt hm) a b) :
    TupleEquiv G₁ G₂ k (Nat.le_of_lt hm) (initTuple a) (initTuple b) := by
  intro r
  refine DuplicatorWinsRounds.mono ?_ (h r)
  intro i p hi
  dsimp only [prefixCfg, initTuple] at hi ⊢
  by_cases hlt : i.val < m
  · simp only [hlt, ↓reduceDIte] at hi
    have hlt' : i.val < m + 1 := Nat.lt_succ_of_lt hlt
    simp only [hlt', ↓reduceDIte]
    exact hi
  · simp only [hlt, ↓reduceDIte, reduceCtorEq] at hi

/-- Setting pebble `⟨m, hm⟩` in `prefixCfg (Nat.le_of_lt hm) a b` produces
`prefixCfg (Nat.succ_le_of_lt hm) (snocTuple a u) (snocTuple b v)`. -/
theorem setPebble_prefixCfg_snoc {n m k : Nat} (hm : m < k)
    (a b : Fin m → Fin n) (u v : Fin n) :
    setPebble (prefixCfg (Nat.le_of_lt hm) a b) ⟨m, hm⟩ (some (u, v)) =
      prefixCfg (Nat.succ_le_of_lt hm) (snocTuple a u) (snocTuple b v) := by
  funext i
  dsimp only [setPebble, prefixCfg, snocTuple]
  by_cases him : i = ⟨m, hm⟩
  · subst him
    simp only [↓reduceIte, Nat.lt_succ_self, ↓reduceDIte, Nat.lt_irrefl]
  · have hne : i.val ≠ m := fun he => him (Fin.ext he)
    simp only [him, ↓reduceIte]
    by_cases hlt : i.val < m
    · have hlt' : i.val < m + 1 := Nat.lt_succ_of_lt hlt
      simp only [hlt, hlt', ↓reduceDIte]
    · have hge : ¬ (i.val < m + 1) := by omega
      simp only [hlt, hge, ↓reduceDIte]

/-- One-step bijective extension property for `TupleEquiv`: if `a ~_k b` (`m < k`), then there
exists a bijection `f : FinBij n` such that `(a, u) ~_k (b, f u)` for all `u : Fin n`. -/
theorem TupleEquiv.exists_extend_bij {n m k : Nat} {G₁ G₂ : SimpleGraphSpec n} {hm : m < k}
    {a b : Fin m → Fin n} (h : TupleEquiv G₁ G₂ k (Nat.le_of_lt hm) a b) :
    ∃ f : FinBij n, ∀ u : Fin n,
      TupleEquiv G₁ G₂ k (Nat.succ_le_of_lt hm) (snocTuple a u) (snocTuple b (f.toFun u)) := by
  obtain ⟨S⟩ := (duplicatorWinsAllRounds_iff_strategyFrom G₁ G₂ _).mp h
  obtain ⟨f, hf⟩ := S.win_step (prefixCfg (Nat.le_of_lt hm) a b) S.start_win ⟨m, hm⟩
  refine ⟨f, fun u => ?_⟩
  have hS' : BijPebbleStrategyFrom G₁ G₂ k
      (setPebble (prefixCfg (Nat.le_of_lt hm) a b) ⟨m, hm⟩ (some (u, f.toFun u))) :=
    { Win := S.Win, start_win := hf u, win_partialIso := S.win_partialIso, win_step := S.win_step }
  have hall := hS'.wins_all_rounds
  rwa [setPebble_prefixCfg_snoc hm a b u (f.toFun u)] at hall

/-- The `C^k`-equivalence orbit of an `m`-tuple `a : Fin m → Fin n` inside `G`. -/
noncomputable def orbitG {n m : Nat} (G : SimpleGraphSpec n) (k : Nat) (hm : m ≤ k)
    (a : Fin m → Fin n) : Finset (Fin m → Fin n) :=
  Finset.univ.filter fun a' => TupleEquiv G G k hm a a'

/-- Extension multiplicity of `u` over `a` in `G`: the number of `u' : Fin n` with
`(a, u) ~_k (a, u')`. -/
noncomputable def extDegG {n m : Nat} (G : SimpleGraphSpec n) (k : Nat) (hm : m < k)
    (a : Fin m → Fin n) (u : Fin n) : Nat :=
  (Finset.univ.filter fun u' : Fin n =>
    TupleEquiv G G k (Nat.succ_le_of_lt hm) (snocTuple a u) (snocTuple a u')).card

/-- Every tuple `a` belongs to its own orbit `orbitG G k hm a`. -/
theorem mem_orbitG_self {n m k : Nat} (G : SimpleGraphSpec n) (hm : m ≤ k) (a : Fin m → Fin n) :
    a ∈ orbitG G k hm a :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ a, TupleEquiv.refl G hm a⟩

/-- Orbit cardinality is strictly positive. -/
theorem orbitG_card_pos {n m k : Nat} (G : SimpleGraphSpec n) (hm : m ≤ k) (a : Fin m → Fin n) :
    0 < (orbitG G k hm a).card :=
  Finset.card_pos.mpr ⟨a, mem_orbitG_self G hm a⟩

/-- Extension multiplicity is strictly positive. -/
theorem extDegG_pos {n m k : Nat} (G : SimpleGraphSpec n) (hm : m < k)
    (a : Fin m → Fin n) (u : Fin n) : 0 < extDegG G k hm a u :=
  Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u,
    TupleEquiv.refl G (Nat.succ_le_of_lt hm) (snocTuple a u)⟩⟩

/-- Equivalent tuples in `G` have identical orbits. -/
theorem orbitG_eq_of_equiv {n m k : Nat} {G : SimpleGraphSpec n} {hm : m ≤ k}
    {a₁ a₂ : Fin m → Fin n} (h : TupleEquiv G G k hm a₁ a₂) :
    orbitG G k hm a₁ = orbitG G k hm a₂ := by
  ext a'
  simp only [orbitG, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h1 => h.symm.trans h1, fun h2 => h.trans h2⟩

/-- Orbit cardinality is invariant under permuting tuple coordinates by `σ : FinBij m`. -/
theorem orbitG_card_reindex {n m k : Nat} (G : SimpleGraphSpec n) (hm : m ≤ k)
    (σ : FinBij m) (a : Fin m → Fin n) :
    (orbitG G k hm (fun j => a (σ.toFun j))).card = (orbitG G k hm a).card := by
  refine Finset.card_bij (fun a' _ => fun j => a' (σ.invFun j)) ?_ ?_ ?_
  · intro a' ha'
    have heq := (Finset.mem_filter.mp ha').2
    have hr := TupleEquiv.reindex σ.symm heq
    have h1 : (fun j => a (σ.toFun (σ.symm.toFun j))) = a := by
      funext j; dsimp only [FinBij.symm]; rw [σ.right_inv]
    rw [h1] at hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
  · intro a₁ _ a₂ _ heq
    funext j
    have h := congrFun heq (σ.toFun j)
    simpa only [σ.left_inv] using h
  · intro a' ha'
    refine ⟨fun j => a' (σ.toFun j), ?_, ?_⟩
    · have heq := (Finset.mem_filter.mp ha').2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, TupleEquiv.reindex σ heq⟩
    · funext j; dsimp only; rw [σ.right_inv]

/-- Row-extension count: if `(G, a) ~_k (H, b)` (`m < k`), then the number of `v : Fin n` such
that `(G, a, u) ~_k (H, b, v)` equals `extDegG G k hm a u`. -/
theorem row_ext_count_eq {n m k : Nat} {G H : SimpleGraphSpec n} {hm : m < k}
    {a b : Fin m → Fin n} (hab : TupleEquiv G H k (Nat.le_of_lt hm) a b) (u : Fin n) :
    (Finset.univ.filter fun v : Fin n =>
      TupleEquiv G H k (Nat.succ_le_of_lt hm) (snocTuple a u) (snocTuple b v)).card =
      extDegG G k hm a u := by
  obtain ⟨f, hf⟩ := hab.exists_extend_bij (hm := hm)
  refine Finset.card_bij (fun v _ => f.invFun v) ?_ ?_ ?_
  · intro v hv
    have heqv := (Finset.mem_filter.mp hv).2
    have hfu := hf (f.invFun v)
    rw [f.right_inv v] at hfu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heqv.trans hfu.symm⟩
  · intro v₁ _ v₂ _ heq
    exact f.symm.injective heq
  · intro u' hu'
    have hequ := (Finset.mem_filter.mp hu').2
    refine ⟨f.toFun u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hequ.trans (hf u')⟩, f.left_inv u'⟩

/-- **Orbit Fiber-Product Cardinality Law (`orbitG_snoc_card`):**
For `m < k`, `|orbitG G k (a, u)| = |orbitG G k a| * extDegG G k a u`. -/
theorem orbitG_snoc_card {n m k : Nat} (G : SimpleGraphSpec n) (hm : m < k)
    (a : Fin m → Fin n) (u : Fin n) :
    (orbitG G k (Nat.succ_le_of_lt hm) (snocTuple a u)).card =
      (orbitG G k (Nat.le_of_lt hm) a).card * extDegG G k hm a u := by
  have hpart : (orbitG G k (Nat.succ_le_of_lt hm) (snocTuple a u)).card =
      ∑ a₁ ∈ orbitG G k (Nat.le_of_lt hm) a,
        ((orbitG G k (Nat.succ_le_of_lt hm) (snocTuple a u)).filter
          (fun a' => initTuple a' = a₁)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a'
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro ha'
        have heq := (Finset.mem_filter.mp ha').2
        have hinit := heq.init (hm := hm)
        have hia : initTuple (snocTuple a u) = a := by
          funext j; dsimp only [initTuple, snocTuple]; simp [j.isLt]
        rw [hia] at hinit
        exact ⟨initTuple a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinit⟩, ha', rfl⟩
      · rintro ⟨_, _, ha', _⟩; exact ha'
    · intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a' hx hy
      exact hxy ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  rw [hpart]
  have hfiber : ∀ a₁ ∈ orbitG G k (Nat.le_of_lt hm) a,
      ((orbitG G k (Nat.succ_le_of_lt hm) (snocTuple a u)).filter
        (fun a' => initTuple a' = a₁)).card = extDegG G k hm a u := by
    intro a₁ ha₁
    have heq₁ : TupleEquiv G G k (Nat.le_of_lt hm) a a₁ := (Finset.mem_filter.mp ha₁).2
    rw [← row_ext_count_eq heq₁ u]
    refine Finset.card_bij (fun a' _ => a' ⟨m, Nat.lt_succ_self m⟩) ?_ ?_ ?_
    · intro a' ha'
      obtain ⟨ha'_orb, ha'_init⟩ := Finset.mem_filter.mp ha'
      have heq' := (Finset.mem_filter.mp ha'_orb).2
      have hsnoc : a' = snocTuple a₁ (a' ⟨m, Nat.lt_succ_self m⟩) := by
        funext i
        dsimp only [snocTuple]
        by_cases hlt : i.val < m
        · simp only [hlt, ↓reduceDIte]
          have h := congrFun ha'_init ⟨i.val, hlt⟩
          dsimp only [initTuple] at h
          exact h
        · simp only [hlt, ↓reduceDIte]
          have hilt : i.val < m + 1 := i.isLt
          have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
          rw [hi]
      rw [hsnoc] at heq'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq'⟩
    · intro a' ha' a'' ha'' hlast
      have hi1 := (Finset.mem_filter.mp ha').2
      have hi2 := (Finset.mem_filter.mp ha'').2
      funext i
      by_cases hlt : i.val < m
      · have h1 := congrFun hi1 ⟨i.val, hlt⟩
        have h2 := congrFun hi2 ⟨i.val, hlt⟩
        dsimp only [initTuple] at h1 h2
        exact h1.trans h2.symm
      · have hilt : i.val < m + 1 := i.isLt
        have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
        rw [hi]; exact hlast
    · intro v hv
      have heqv := (Finset.mem_filter.mp hv).2
      refine ⟨snocTuple a₁ v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heqv⟩, ?_⟩, ?_⟩
      · funext j; dsimp only [initTuple, snocTuple]; simp [j.isLt]
      · dsimp only [snocTuple]; simp
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

/-- Orbit-averaging weight `orbitSAWeight G H k I`: `1 / |orbitG G k a|` if `|I| ≤ k`, `I` is
a partial bijection, and the paired tuples of `I` satisfy `TupleEquiv G H k`; otherwise `0`. -/
noncomputable def orbitSAWeight {n : Nat} (G H : SimpleGraphSpec n) (k : Nat)
    (I : Finset (Fin n × Fin n)) : ℚ :=
  if h : I.card ≤ k ∧ IsFinsetPartialBij I then
    let e : I ≃ Fin I.card := I.equivFin
    let a : Fin I.card → Fin n := fun j => (e.symm j).1.1
    let b : Fin I.card → Fin n := fun j => (e.symm j).1.2
    if TupleEquiv G H k h.1 a b then
      (1 : ℚ) / ((orbitG G k h.1 a).card : ℚ)
    else 0
  else 0

/-- Order independence of `orbitSAWeight`: for any `m ≤ k`, any partial bijection `I`, and any
bijective enumeration `j ↦ (a j, b j)` of `I` over `Fin m`, `orbitSAWeight G H k I` equals
`if TupleEquiv G H k hm a b then 1 / |orbitG G k hm a| else 0`. -/
theorem orbitSAWeight_eq_of_enum {n m k : Nat} (G H : SimpleGraphSpec n)
    {I : Finset (Fin n × Fin n)} (hm : m ≤ k) (hbij : IsFinsetPartialBij I)
    (a b : Fin m → Fin n)
    (hmem : ∀ j : Fin m, (a j, b j) ∈ I)
    (hinj : ∀ j₁ j₂ : Fin m, (a j₁, b j₁) = (a j₂, b j₂) → j₁ = j₂)
    (hsurj : ∀ p ∈ I, ∃ j : Fin m, (a j, b j) = p) :
    orbitSAWeight G H k I =
      if TupleEquiv G H k hm a b then (1 : ℚ) / ((orbitG G k hm a).card : ℚ) else 0 := by
  have hcard : I.card = m := by
    have hbi : Function.Bijective (fun j : Fin m => (⟨(a j, b j), hmem j⟩ : I)) :=
      ⟨fun j₁ j₂ h => hinj j₁ j₂ (congrArg Subtype.val h),
       fun ⟨p, hp⟩ => by obtain ⟨j, hj⟩ := hsurj p hp; exact ⟨j, Subtype.ext hj⟩⟩
    have := Fintype.card_of_bijective hbi
    simpa only [Fintype.card_fin, Fintype.card_coe] using this.symm
  subst hcard
  dsimp only [orbitSAWeight]
  have hcond : I.card ≤ k ∧ IsFinsetPartialBij I := ⟨hm, hbij⟩
  simp only [hcond.1, hcond.2, and_self, ↓reduceDIte]
  let e : I ≃ Fin I.card := I.equivFin
  let gFun : Fin I.card → Fin I.card := fun j => e ⟨(a j, b j), hmem j⟩
  have hg_inj : Function.Injective gFun := fun j₁ j₂ heq =>
    hinj j₁ j₂ (congrArg Subtype.val (e.injective heq))
  let σ : FinBij I.card := finBijOfInjective gFun hg_inj
  have ha_eq : ∀ j : Fin I.card, ((e.symm (σ.toFun j)).1.1) = a j := by
    intro j
    have h1 : σ.toFun j = e ⟨(a j, b j), hmem j⟩ := rfl
    rw [h1, e.symm_apply_apply]
  have hb_eq : ∀ j : Fin I.card, ((e.symm (σ.toFun j)).1.2) = b j := by
    intro j
    have h1 : σ.toFun j = e ⟨(a j, b j), hmem j⟩ := rfl
    rw [h1, e.symm_apply_apply]
  let a₀ : Fin I.card → Fin n := fun j => (e.symm j).1.1
  let b₀ : Fin I.card → Fin n := fun j => (e.symm j).1.2
  have ha_fun : (fun j => a₀ (σ.toFun j)) = a := funext ha_eq
  have hb_fun : (fun j => b₀ (σ.toFun j)) = b := funext hb_eq
  have hequiv_iff : TupleEquiv G H k hm a₀ b₀ ↔ TupleEquiv G H k hm a b := by
    constructor
    · intro h; rw [← ha_fun, ← hb_fun]; exact TupleEquiv.reindex σ h
    · intro h
      have hr := TupleEquiv.reindex σ.symm h
      have h1 : (fun j => a (σ.symm.toFun j)) = a₀ := by
        funext j; dsimp only [FinBij.symm]; rw [← ha_eq (σ.invFun j), σ.right_inv]
      have h2 : (fun j => b (σ.symm.toFun j)) = b₀ := by
        funext j; dsimp only [FinBij.symm]; rw [← hb_eq (σ.invFun j), σ.right_inv]
      rwa [h1, h2] at hr
  have hcard_eq : (orbitG G k hm a₀).card = (orbitG G k hm a).card := by
    rw [← ha_fun]
    exact (orbitG_card_reindex G hm σ a₀).symm
  change (if TupleEquiv G H k hm a₀ b₀ then (1 : ℚ) / ((orbitG G k hm a₀).card : ℚ) else 0) = _
  by_cases ht : TupleEquiv G H k hm a₀ b₀
  · simp only [ht, hequiv_iff.mp ht, ↓reduceIte, hcard_eq]
  · have ht' : ¬ TupleEquiv G H k hm a b := fun h => ht (hequiv_iff.mpr h)
    simp only [ht, ht', ↓reduceIte]

/-- **Atserias–Maneva Direction 2 (`bijPebble_implies_saLevel`):**
If Duplicator wins Hella's Bijective `k`-Pebble Game on `(G, H)` (`DuplicatorWinsBijPebble G H k`),
then `orbitSAWeight G H k` defines a feasible level-`k` Sherali–Adams solution
`SALevelSolution G H k`. -/
theorem bijPebble_implies_saLevel {n k : Nat} {G H : SimpleGraphSpec n}
    (hwin : DuplicatorWinsBijPebble G H k) : Nonempty (SALevelSolution G H k) := by
  have hall_empty : DuplicatorWinsAllRounds G H k (emptyConfig n k) :=
    (duplicatorWinsAllRounds_iff_strategyFrom G H _).mpr hwin
  refine ⟨{
    y := orbitSAWeight G H k
    nonneg := fun I _ => by
      dsimp only [orbitSAWeight]
      split_ifs
      · positivity
      · exact le_refl 0
      · exact le_refl 0
    norm_empty := by
      have h0 := orbitSAWeight_eq_of_enum G H (I := ∅) (m := 0) (Nat.zero_le k)
        (fun p hp => False.elim (Finset.notMem_empty p hp))
        (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
        (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
        (fun p hp => False.elim (Finset.notMem_empty p hp))
      rw [h0]
      have hteq : TupleEquiv G H k (Nat.zero_le k) (fun j : Fin 0 => Fin.elim0 j)
          (fun j : Fin 0 => Fin.elim0 j) := by
        have hcfg : prefixCfg (Nat.zero_le k) (fun j : Fin 0 => Fin.elim0 j)
            (fun j : Fin 0 => Fin.elim0 j) = emptyConfig n k := by
          funext i; dsimp only [prefixCfg, emptyConfig]; simp
        dsimp only [TupleEquiv]; rw [hcfg]; exact hall_empty
      have horb : (orbitG G k (Nat.zero_le k) (fun j : Fin 0 => Fin.elim0 j)).card = 1 := by
        have hsub : orbitG G k (Nat.zero_le k) (fun j : Fin 0 => Fin.elim0 j) =
            {fun j : Fin 0 => Fin.elim0 j} := by
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro _; funext j; exact Fin.elim0 j
          · intro hx; subst hx; exact mem_orbitG_self G (Nat.zero_le k) _
        rw [hsub, Finset.card_singleton]
      simp only [hteq, ↓reduceIte, horb, Nat.cast_one, div_one]
    row_marginal := fun I hI u => by
      by_cases hbij : IsFinsetPartialBij I
      · by_cases hdom : ∃ v₀ : Fin n, (u, v₀) ∈ I
        · obtain ⟨v₀, hv₀⟩ := hdom
          rw [Finset.sum_eq_single v₀]
          · rw [Finset.insert_eq_of_mem hv₀]
          · intro v _ hne
            dsimp only [orbitSAWeight]
            split_ifs with hc
            · exfalso
              have h := hc.2 (u, v) (Finset.mem_insert_self _ _) (u, v₀)
                (Finset.mem_insert_of_mem hv₀)
              exact hne (h.mp rfl)
            · rfl
            · rfl
          · intro habs; exact False.elim (habs (Finset.mem_univ _))
        · push Not at hdom
          let e : I ≃ Fin I.card := I.equivFin
          let a : Fin I.card → Fin n := fun j => (e.symm j).1.1
          let b : Fin I.card → Fin n := fun j => (e.symm j).1.2
          have hI_val : orbitSAWeight G H k I =
              if TupleEquiv G H k (Nat.le_of_lt hI) a b then
                (1 : ℚ) / ((orbitG G k (Nat.le_of_lt hI) a).card : ℚ)
              else 0 := by
            dsimp only [orbitSAWeight, a, b, e]
            have hc : I.card ≤ k ∧ IsFinsetPartialBij I := ⟨Nat.le_of_lt hI, hbij⟩
            simp only [hc.1, hc.2, and_self, ↓reduceDIte]
          have hterm : ∀ v : Fin n,
              orbitSAWeight G H k (insert (u, v) I) =
              if TupleEquiv G H k (Nat.succ_le_of_lt hI) (snocTuple a u) (snocTuple b v) then
                (1 : ℚ) / ((orbitG G k (Nat.succ_le_of_lt hI) (snocTuple a u)).card : ℚ)
              else 0 := by
            intro v
            by_cases hran : ∃ u' : Fin n, (u', v) ∈ I
            · obtain ⟨u', hu'⟩ := hran
              have hnbij : ¬ IsFinsetPartialBij (insert (u, v) I) := by
                intro hb
                have h := (hb (u, v) (Finset.mem_insert_self _ _) (u', v)
                  (Finset.mem_insert_of_mem hu')).mpr rfl
                subst h; exact hdom v hu'
              have hnot_eq : ¬ TupleEquiv G H k (Nat.succ_le_of_lt hI)
                  (snocTuple a u) (snocTuple b v) := by
                intro hteq
                have hp := (isPartialIso_eq_true_iff G H _).mp (hteq 0)
                let j₀ : Fin I.card := e ⟨(u', v), hu'⟩
                have hj0_eq : (a j₀, b j₀) = (u', v) := by
                  dsimp only [a, b, j₀]; rw [e.symm_apply_apply]
                have h1 := hp ⟨j₀.val, Nat.lt_trans j₀.isLt hI⟩ ⟨I.card, hI⟩
                  (a j₀) (b j₀) u v
                  (by dsimp only [prefixCfg, snocTuple]; simp [Nat.lt_succ_of_lt j₀.isLt, j₀.isLt])
                  (by dsimp only [prefixCfg, snocTuple]; simp)
                have hv_eq : b j₀ = v := congrArg Prod.snd hj0_eq
                have hu_eq : a j₀ = u := h1.1.mpr hv_eq
                have ha_eq : a j₀ = u' := congrArg Prod.fst hj0_eq
                rw [ha_eq] at hu_eq
                subst hu_eq
                exact hdom v hu'
              dsimp only [orbitSAWeight]
              simp only [hnbij, and_false, ↓reduceDIte, hnot_eq, ↓reduceIte]
            · push Not at hran
              have hbij' : IsFinsetPartialBij (insert (u, v) I) := by
                intro p₁ hp₁ p₂ hp₂
                rcases Finset.mem_insert.mp hp₁ with rfl | h1 <;>
                rcases Finset.mem_insert.mp hp₂ with rfl | h2
                · exact ⟨fun _ => rfl, fun _ => rfl⟩
                · exact ⟨fun h => False.elim (hdom p₂.2 (by have h' : u = p₂.1 := h; rwa [h'])),
                    fun h => False.elim (hran p₂.1 (by have h' : v = p₂.2 := h; rwa [h']))⟩
                · exact ⟨fun h => False.elim (hdom p₁.2 (by have h' : p₁.1 = u := h; rwa [← h'])),
                    fun h => False.elim (hran p₁.1 (by have h' : p₁.2 = v := h; rwa [← h']))⟩
                · exact hbij p₁ h1 p₂ h2
              refine orbitSAWeight_eq_of_enum G H (Nat.succ_le_of_lt hI) hbij'
                (snocTuple a u) (snocTuple b v) ?_ ?_ ?_
              · intro j
                dsimp only [snocTuple]
                by_cases hlt : j.val < I.card
                · simp only [hlt, ↓reduceDIte]
                  exact Finset.mem_insert_of_mem (e.symm ⟨j.val, hlt⟩).2
                · simp only [hlt, ↓reduceDIte]; exact Finset.mem_insert_self _ _
              · intro j₁ j₂ heq
                dsimp only [snocTuple] at heq
                by_cases h1 : j₁.val < I.card <;> by_cases h2 : j₂.val < I.card
                · simp only [h1, h2, ↓reduceDIte] at heq
                  have hs : e.symm ⟨j₁.val, h1⟩ = e.symm ⟨j₂.val, h2⟩ := Subtype.ext heq
                  have hf : (⟨j₁.val, h1⟩ : Fin I.card) = ⟨j₂.val, h2⟩ := e.symm.injective hs
                  exact Fin.ext (Fin.mk.inj hf)
                · simp only [h1, h2, ↓reduceDIte] at heq
                  have hmem := (e.symm ⟨j₁.val, h1⟩).2
                  exact False.elim (hdom v (heq ▸ hmem))
                · simp only [h1, h2, ↓reduceDIte] at heq
                  have hmem := (e.symm ⟨j₂.val, h2⟩).2
                  exact False.elim (hdom v (heq.symm ▸ hmem))
                · exact Fin.ext (by omega)
              · intro p hp
                rcases Finset.mem_insert.mp hp with rfl | hp'
                · refine ⟨⟨I.card, Nat.lt_succ_self _⟩, ?_⟩
                  dsimp only [snocTuple]; simp
                · let j := e ⟨p, hp'⟩
                  refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
                  have hlt : j.val < I.card := j.isLt
                  dsimp only [snocTuple, a, b]
                  simp only [hlt, ↓reduceDIte]
                  exact congrArg Subtype.val (e.symm_apply_apply ⟨p, hp'⟩)
          rw [Finset.sum_congr rfl fun v _ => hterm v, hI_val]
          by_cases hab : TupleEquiv G H k (Nat.le_of_lt hI) a b
          · simp only [hab, ↓reduceIte]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            rw [row_ext_count_eq (hm := hI) hab u, orbitG_snoc_card G hI a u]
            have hdeg_ne : ((extDegG G k hI a u : Nat) : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.ne_of_gt (extDegG_pos G hI a u))
            have horb_ne : (((orbitG G k (Nat.le_of_lt hI) a).card : Nat) : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.ne_of_gt (orbitG_card_pos G (Nat.le_of_lt hI) a))
            push_cast
            field_simp [hdeg_ne, horb_ne]
          · simp only [hab, ↓reduceIte]
            refine Finset.sum_eq_zero fun v _ => ?_
            have hnot : ¬ TupleEquiv G H k (Nat.succ_le_of_lt hI)
                (snocTuple a u) (snocTuple b v) := by
              intro hteq
              have hinit := hteq.init (hm := hI)
              have ha' : initTuple (snocTuple a u) = a := by
                funext j; dsimp only [initTuple, snocTuple]; simp [j.isLt]
              have hb' : initTuple (snocTuple b v) = b := by
                funext j; dsimp only [initTuple, snocTuple]; simp [j.isLt]
              rw [ha', hb'] at hinit
              exact hab hinit
            simp only [hnot, ↓reduceIte]
      · have hzeroI : orbitSAWeight G H k I = 0 := by
          dsimp only [orbitSAWeight]; simp only [hbij, and_false, ↓reduceDIte]
        rw [hzeroI]
        refine Finset.sum_eq_zero fun v _ => ?_
        have hnbij : ¬ IsFinsetPartialBij (insert (u, v) I) := fun hb =>
          hbij fun p₁ h1 p₂ h2 => hb p₁ (Finset.mem_insert_of_mem h1) p₂ (Finset.mem_insert_of_mem h2)
        dsimp only [orbitSAWeight]; simp only [hnbij, and_false, ↓reduceDIte]
    col_marginal := fun I hI v => by
      by_cases hbij : IsFinsetPartialBij I
      · by_cases hran : ∃ u₀ : Fin n, (u₀, v) ∈ I
        · obtain ⟨u₀, hu₀⟩ := hran
          rw [Finset.sum_eq_single u₀]
          · rw [Finset.insert_eq_of_mem hu₀]
          · intro u _ hne
            dsimp only [orbitSAWeight]
            split_ifs with hc
            · exfalso
              have h := hc.2 (u, v) (Finset.mem_insert_self _ _) (u₀, v)
                (Finset.mem_insert_of_mem hu₀)
              exact hne (h.mpr rfl)
            · rfl
            · rfl
          · intro habs; exact False.elim (habs (Finset.mem_univ _))
        · push Not at hran
          let e : I ≃ Fin I.card := I.equivFin
          let a : Fin I.card → Fin n := fun j => (e.symm j).1.1
          let b : Fin I.card → Fin n := fun j => (e.symm j).1.2
          have hI_val : orbitSAWeight G H k I =
              if TupleEquiv G H k (Nat.le_of_lt hI) a b then
                (1 : ℚ) / ((orbitG G k (Nat.le_of_lt hI) a).card : ℚ)
              else 0 := by
            dsimp only [orbitSAWeight, a, b, e]
            have hc : I.card ≤ k ∧ IsFinsetPartialBij I := ⟨Nat.le_of_lt hI, hbij⟩
            simp only [hc.1, hc.2, and_self, ↓reduceDIte]
          have hterm : ∀ u : Fin n,
              orbitSAWeight G H k (insert (u, v) I) =
              if TupleEquiv G H k (Nat.succ_le_of_lt hI) (snocTuple a u) (snocTuple b v) then
                (1 : ℚ) / ((orbitG G k (Nat.succ_le_of_lt hI) (snocTuple a u)).card : ℚ)
              else 0 := by
            intro u
            by_cases hdom : ∃ v' : Fin n, (u, v') ∈ I
            · obtain ⟨v', hv'⟩ := hdom
              have hnbij : ¬ IsFinsetPartialBij (insert (u, v) I) := by
                intro hb
                have h := (hb (u, v) (Finset.mem_insert_self _ _) (u, v')
                  (Finset.mem_insert_of_mem hv')).mp rfl
                subst h; exact hran u hv'
              have hnot_eq : ¬ TupleEquiv G H k (Nat.succ_le_of_lt hI)
                  (snocTuple a u) (snocTuple b v) := by
                intro hteq
                have hp := (isPartialIso_eq_true_iff G H _).mp (hteq 0)
                let j₀ : Fin I.card := e ⟨(u, v'), hv'⟩
                have hj0_eq : (a j₀, b j₀) = (u, v') := by
                  dsimp only [a, b, j₀]; rw [e.symm_apply_apply]
                have h1 := hp ⟨j₀.val, Nat.lt_trans j₀.isLt hI⟩ ⟨I.card, hI⟩
                  (a j₀) (b j₀) u v
                  (by dsimp only [prefixCfg, snocTuple]; simp [Nat.lt_succ_of_lt j₀.isLt, j₀.isLt])
                  (by dsimp only [prefixCfg, snocTuple]; simp)
                have hu_eq : a j₀ = u := congrArg Prod.fst hj0_eq
                have hv_eq : b j₀ = v := h1.1.mp hu_eq
                have hb_eq : b j₀ = v' := congrArg Prod.snd hj0_eq
                rw [hb_eq] at hv_eq
                subst hv_eq
                exact hran u hv'
              dsimp only [orbitSAWeight]
              simp only [hnbij, and_false, ↓reduceDIte, hnot_eq, ↓reduceIte]
            · push Not at hdom
              have hbij' : IsFinsetPartialBij (insert (u, v) I) := by
                intro p₁ hp₁ p₂ hp₂
                rcases Finset.mem_insert.mp hp₁ with rfl | h1 <;>
                rcases Finset.mem_insert.mp hp₂ with rfl | h2
                · exact ⟨fun _ => rfl, fun _ => rfl⟩
                · exact ⟨fun h => False.elim (hdom p₂.2 (by have h' : u = p₂.1 := h; rwa [h'])),
                    fun h => False.elim (hran p₂.1 (by have h' : v = p₂.2 := h; rwa [h']))⟩
                · exact ⟨fun h => False.elim (hdom p₁.2 (by have h' : p₁.1 = u := h; rwa [← h'])),
                    fun h => False.elim (hran p₁.1 (by have h' : p₁.2 = v := h; rwa [← h']))⟩
                · exact hbij p₁ h1 p₂ h2
              refine orbitSAWeight_eq_of_enum G H (Nat.succ_le_of_lt hI) hbij'
                (snocTuple a u) (snocTuple b v) ?_ ?_ ?_
              · intro j
                dsimp only [snocTuple]
                by_cases hlt : j.val < I.card
                · simp only [hlt, ↓reduceDIte]
                  exact Finset.mem_insert_of_mem (e.symm ⟨j.val, hlt⟩).2
                · simp only [hlt, ↓reduceDIte]; exact Finset.mem_insert_self _ _
              · intro j₁ j₂ heq
                dsimp only [snocTuple] at heq
                by_cases h1 : j₁.val < I.card <;> by_cases h2 : j₂.val < I.card
                · simp only [h1, h2, ↓reduceDIte] at heq
                  have hs : e.symm ⟨j₁.val, h1⟩ = e.symm ⟨j₂.val, h2⟩ := Subtype.ext heq
                  have hf : (⟨j₁.val, h1⟩ : Fin I.card) = ⟨j₂.val, h2⟩ := e.symm.injective hs
                  exact Fin.ext (Fin.mk.inj hf)
                · simp only [h1, h2, ↓reduceDIte] at heq
                  have hmem := (e.symm ⟨j₁.val, h1⟩).2
                  exact False.elim (hran u (heq ▸ hmem))
                · simp only [h1, h2, ↓reduceDIte] at heq
                  have hmem := (e.symm ⟨j₂.val, h2⟩).2
                  exact False.elim (hran u (heq.symm ▸ hmem))
                · exact Fin.ext (by omega)
              · intro p hp
                rcases Finset.mem_insert.mp hp with rfl | hp'
                · refine ⟨⟨I.card, Nat.lt_succ_self _⟩, ?_⟩
                  dsimp only [snocTuple]; simp
                · let j := e ⟨p, hp'⟩
                  refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
                  have hlt : j.val < I.card := j.isLt
                  dsimp only [snocTuple, a, b]
                  simp only [hlt, ↓reduceDIte]
                  exact congrArg Subtype.val (e.symm_apply_apply ⟨p, hp'⟩)
          rw [Finset.sum_congr rfl fun u _ => hterm u, hI_val]
          by_cases hab : TupleEquiv G H k (Nat.le_of_lt hI) a b
          · simp only [hab, ↓reduceIte]
            obtain ⟨f, hf⟩ := hab.exists_extend_bij (hm := hI)
            let u₀ : Fin n := f.invFun v
            have hu₀ : TupleEquiv G H k (Nat.succ_le_of_lt hI)
                (snocTuple a u₀) (snocTuple b v) := by
              have h1 := hf u₀
              dsimp only [u₀] at h1 ⊢
              rwa [f.right_inv v] at h1
            have hconst : ∀ u : Fin n,
                (if TupleEquiv G H k (Nat.succ_le_of_lt hI) (snocTuple a u) (snocTuple b v) then
                  (1 : ℚ) / ((orbitG G k (Nat.succ_le_of_lt hI) (snocTuple a u)).card : ℚ)
                else 0) =
                if TupleEquiv G G k (Nat.succ_le_of_lt hI) (snocTuple a u₀) (snocTuple a u) then
                  (1 : ℚ) / ((orbitG G k (Nat.succ_le_of_lt hI) (snocTuple a u₀)).card : ℚ)
                else 0 := by
              intro u
              have hiff : TupleEquiv G H k (Nat.succ_le_of_lt hI) (snocTuple a u) (snocTuple b v) ↔
                  TupleEquiv G G k (Nat.succ_le_of_lt hI) (snocTuple a u₀) (snocTuple a u) :=
                ⟨fun h => hu₀.trans h.symm, fun h => h.symm.trans hu₀⟩
              by_cases hu : TupleEquiv G H k (Nat.succ_le_of_lt hI) (snocTuple a u) (snocTuple b v)
              · have hu' := hiff.mp hu
                simp only [hu, hu', ↓reduceIte]
                rw [orbitG_eq_of_equiv hu']
              · have hu' : ¬ TupleEquiv G G k (Nat.succ_le_of_lt hI)
                    (snocTuple a u₀) (snocTuple a u) := fun h => hu (hiff.mpr h)
                simp only [hu, hu', ↓reduceIte]
            rw [Finset.sum_congr rfl fun u _ => hconst u]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            change ((extDegG G k hI a u₀ : Nat) : ℚ) * _ = _
            rw [orbitG_snoc_card G hI a u₀]
            have hdeg_ne : ((extDegG G k hI a u₀ : Nat) : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.ne_of_gt (extDegG_pos G hI a u₀))
            have horb_ne : (((orbitG G k (Nat.le_of_lt hI) a).card : Nat) : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.ne_of_gt (orbitG_card_pos G (Nat.le_of_lt hI) a))
            push_cast
            field_simp [hdeg_ne, horb_ne]
          · simp only [hab, ↓reduceIte]
            refine Finset.sum_eq_zero fun u _ => ?_
            have hnot : ¬ TupleEquiv G H k (Nat.succ_le_of_lt hI)
                (snocTuple a u) (snocTuple b v) := by
              intro hteq
              have hinit := hteq.init (hm := hI)
              have ha' : initTuple (snocTuple a u) = a := by
                funext j; dsimp only [initTuple, snocTuple]; simp [j.isLt]
              have hb' : initTuple (snocTuple b v) = b := by
                funext j; dsimp only [initTuple, snocTuple]; simp [j.isLt]
              rw [ha', hb'] at hinit
              exact hab hinit
            simp only [hnot, ↓reduceIte]
      · have hzeroI : orbitSAWeight G H k I = 0 := by
          dsimp only [orbitSAWeight]; simp only [hbij, and_false, ↓reduceDIte]
        rw [hzeroI]
        refine Finset.sum_eq_zero fun u _ => ?_
        have hnbij : ¬ IsFinsetPartialBij (insert (u, v) I) := fun hb =>
          hbij fun p₁ h1 p₂ h2 => hb p₁ (Finset.mem_insert_of_mem h1) p₂ (Finset.mem_insert_of_mem h2)
        dsimp only [orbitSAWeight]; simp only [hnbij, and_false, ↓reduceDIte]
    partial_iso_support := fun I _ hpos => by
      dsimp only [orbitSAWeight] at hpos
      split_ifs at hpos with hc hteq
      · intro p₁ hp₁ p₂ hp₂
        let e : I ≃ Fin I.card := I.equivFin
        let j₁ := e ⟨p₁, hp₁⟩
        let j₂ := e ⟨p₂, hp₂⟩
        have hp := (isPartialIso_eq_true_iff G H _).mp (hteq 0)
        have h1 := hp ⟨j₁.val, Nat.lt_of_lt_of_le j₁.isLt hc.1⟩
          ⟨j₂.val, Nat.lt_of_lt_of_le j₂.isLt hc.1⟩
          (e.symm j₁).1.1 (e.symm j₁).1.2 (e.symm j₂).1.1 (e.symm j₂).1.2
          (by dsimp only [prefixCfg, e]; simp [j₁.isLt])
          (by dsimp only [prefixCfg, e]; simp [j₂.isLt])
        have he1 : (e.symm j₁).1 = p₁ := congrArg Subtype.val (e.symm_apply_apply ⟨p₁, hp₁⟩)
        have he2 : (e.symm j₂).1 = p₂ := congrArg Subtype.val (e.symm_apply_apply ⟨p₂, hp₂⟩)
        rwa [he1, he2] at h1
      · exact False.elim (lt_irrefl 0 hpos)
      · exact False.elim (lt_irrefl 0 hpos)
  }⟩

/-- Corollary: `CountingLogicEquiv G H (k + 1)` implies feasibility of the level-`k` linear
matrix-commutation Sherali–Adams relaxation `SALinearIsoSolution G H k`. -/
theorem countingLogicEquiv_implies_saLinearIso {n k : Nat} {G H : SimpleGraphSpec n}
    (hck : CountingLogicEquiv G H (k + 1)) : Nonempty (SALinearIsoSolution G H k) := by
  have hwin := (duplicatorWinsBijPebble_iff_countingLogicEquiv G H (k + 1)).mpr hck
  obtain ⟨S⟩ := bijPebble_implies_saLevel hwin
  exact ⟨S.toSALinearIso⟩

/-- **The Atserias–Maneva Sandwich Theorem (`atserias_maneva_sandwich_theorem`):**
For every `n, k : Nat` and simple graphs `G, H : SimpleGraphSpec n`:
1. `Nonempty (SALevelSolution G H k) ↔ DuplicatorWinsBijPebble G H k`,
2. `Nonempty (SALevelSolution G H k) ↔ CountingLogicEquiv G H k`,
3. `Nonempty (SALevelSolution G H k) ↔ KWLIndistinguishable G H k`,
4. `Nonempty (SALinearIsoSolution G H (k + 1)) → CountingLogicEquiv G H k`, and
5. `CountingLogicEquiv G H (k + 1) → Nonempty (SALinearIsoSolution G H k)`. -/
theorem atserias_maneva_sandwich_theorem {n : Nat} (G H : SimpleGraphSpec n) (k : Nat) :
    (Nonempty (SALevelSolution G H k) ↔ DuplicatorWinsBijPebble G H k) ∧
    (Nonempty (SALevelSolution G H k) ↔ CountingLogicEquiv G H k) ∧
    (Nonempty (SALevelSolution G H k) ↔ KWLIndistinguishable G H k) ∧
    (Nonempty (SALinearIsoSolution G H (k + 1)) → CountingLogicEquiv G H k) ∧
    (CountingLogicEquiv G H (k + 1) → Nonempty (SALinearIsoSolution G H k)) := by
  have h1 : Nonempty (SALevelSolution G H k) ↔ DuplicatorWinsBijPebble G H k :=
    ⟨fun ⟨S⟩ => saLevel_implies_bijPebble S, bijPebble_implies_saLevel⟩
  have h2 := duplicatorWinsBijPebble_iff_countingLogicEquiv G H k
  have h3 := duplicatorWinsBijPebble_iff_kwlIndistinguishable G H k
  exact ⟨h1, h1.trans h2, h1.trans h3,
    fun ⟨S⟩ => saLinearIso_implies_countingLogicEquiv S,
    countingLogicEquiv_implies_saLinearIso⟩

/-! ## Section 4: Propositional `graphIsoCNF` Encoding & `SAProof` Degree Lower-Bound Bridge -/

/-- Variable index `X_{u, v} ∈ Fin (n * n)` representing `π(u) = v`. -/
def isoVar (n : Nat) (u v : Fin n) : Fin (n * n) :=
  ⟨u.val * n + v.val, by
    have hu : u.val + 1 ≤ n := u.isLt
    have hv : v.val < n := v.isLt
    calc u.val * n + v.val < u.val * n + n := Nat.add_lt_add_left hv _
      _ = (u.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hu⟩

/-- Row block `u : Fin n` of variable `x : Fin (n * n)` (`n ≥ 1`). -/
def isoBlock (n : Nat) (hn : 0 < n) (x : Fin (n * n)) : Fin n :=
  ⟨x.val / n, (Nat.div_lt_iff_lt_mul hn).mpr x.isLt⟩

/-- Column coordinate `v : Fin n` of variable `x : Fin (n * n)` (`n ≥ 1`). -/
def isoCol (n : Nat) (hn : 0 < n) (x : Fin (n * n)) : Fin n :=
  ⟨x.val % n, Nat.mod_lt x.val hn⟩

/-- `isoBlock` recovers the row `u` of `isoVar n u v`. -/
@[simp] theorem isoBlock_isoVar {n : Nat} (hn : 0 < n) (u v : Fin n) :
    isoBlock n hn (isoVar n u v) = u := by
  apply Fin.ext
  dsimp only [isoBlock, isoVar]
  rw [Nat.mul_comm u.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]

/-- `isoCol` recovers the column `v` of `isoVar n u v`. -/
@[simp] theorem isoCol_isoVar {n : Nat} (hn : 0 < n) (u v : Fin n) :
    isoCol n hn (isoVar n u v) = v := by
  apply Fin.ext
  dsimp only [isoCol, isoVar]
  rw [Nat.mul_comm u.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]

/-- `isoVar` reconstructs any variable from its row block and column coordinate. -/
@[simp] theorem isoVar_block_col {n : Nat} (hn : 0 < n) (x : Fin (n * n)) :
    isoVar n (isoBlock n hn x) (isoCol n hn x) = x := by
  apply Fin.ext
  dsimp only [isoVar, isoBlock, isoCol]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod x.val n

/-- Row-existence clauses: for every `u : Fin n`, `⋁_{v : Fin n} X_{u, v}`. -/
def isoRowExClauses (n : Nat) : CNF (n * n) :=
  (List.finRange n).map fun u => (List.finRange n).map fun v => ⟨isoVar n u v, true⟩

/-- Row-uniqueness clauses: for every `u` and `v₁ ≠ v₂`, `¬X_{u, v₁} ∨ ¬X_{u, v₂}`. -/
def isoRowUniqClauses (n : Nat) : CNF (n * n) :=
  (List.finRange n).flatMap fun u =>
    (List.finRange n).flatMap fun v₁ =>
      ((List.finRange n).filter (fun v₂ => decide (v₁ ≠ v₂))).map fun v₂ =>
        [⟨isoVar n u v₁, false⟩, ⟨isoVar n u v₂, false⟩]

/-- Column-uniqueness clauses: for every `u₁ ≠ u₂` and `v`, `¬X_{u₁, v} ∨ ¬X_{u₂, v}`. -/
def isoColUniqClauses (n : Nat) : CNF (n * n) :=
  (List.finRange n).flatMap fun u₁ =>
    ((List.finRange n).filter (fun u₂ => decide (u₁ ≠ u₂))).flatMap fun u₂ =>
      (List.finRange n).map fun v =>
        [⟨isoVar n u₁ v, false⟩, ⟨isoVar n u₂ v, false⟩]

/-- Adjacency-preservation clauses: for every `(u₁, v₁), (u₂, v₂)` with
`G.adj u₁ u₂ ≠ H.adj v₁ v₂`, `¬X_{u₁, v₁} ∨ ¬X_{u₂, v₂}`. -/
def isoAdjClauses {n : Nat} (G H : SimpleGraphSpec n) : CNF (n * n) :=
  (List.finRange n).flatMap fun u₁ =>
    (List.finRange n).flatMap fun u₂ =>
      (List.finRange n).flatMap fun v₁ =>
        ((List.finRange n).filter (fun v₂ => decide (G.adj u₁ u₂ ≠ H.adj v₁ v₂))).map fun v₂ =>
          [⟨isoVar n u₁ v₁, false⟩, ⟨isoVar n u₂ v₂, false⟩]

/-- Propositional CNF encoding `graphIsoCNF G H : CNF (n * n)` of Graph Isomorphism `ISO(G, H)`. -/
def graphIsoCNF {n : Nat} (G H : SimpleGraphSpec n) : CNF (n * n) :=
  isoRowExClauses n ++ isoRowUniqClauses n ++ isoColUniqClauses n ++ isoAdjClauses G H

/-- `graphIsoCNF G H` is satisfiable if and only if `G` and `H` are isomorphic (`GraphIso G H`). -/
theorem graphIsoCNF_sat_iff_iso {n : Nat} (G H : SimpleGraphSpec n) :
    (∃ a : Assignment (n * n), (graphIsoCNF G H).eval a = true) ↔ Nonempty (GraphIso G H) := by
  constructor
  · rintro ⟨a, hsat⟩
    have hcl : ∀ c ∈ graphIsoCNF G H, c.eval a = true := by
      intro c hc
      exact List.all_eq_true.mp hsat c hc
    have hrow_ex : ∀ u : Fin n, ∃ v : Fin n, a (isoVar n u v) = true := by
      intro u
      have hc : (List.finRange n).map (fun v => Lit.mk (isoVar n u v) true) ∈ graphIsoCNF G H := by
        dsimp only [graphIsoCNF]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)))
      have hev := List.any_eq_true.mp (hcl _ hc)
      obtain ⟨l, hl, hlv⟩ := hev
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
      dsimp only [Lit.eval] at hlv
      exact ⟨v, by cases h : a (isoVar n u v) <;> simp [h] at hlv ⊢⟩
    let f : Fin n → Fin n := fun u => Classical.choose (hrow_ex u)
    have hf : ∀ u : Fin n, a (isoVar n u (f u)) = true := fun u => Classical.choose_spec (hrow_ex u)
    have hf_inj : Function.Injective f := by
      intro u₁ u₂ heq
      by_contra hne
      have hc : [⟨isoVar n u₁ (f u₁), false⟩, ⟨isoVar n u₂ (f u₁), false⟩] ∈ graphIsoCNF G H := by
        dsimp only [graphIsoCNF]
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        refine List.mem_flatMap.mpr ⟨u₁, List.mem_finRange u₁, ?_⟩
        refine List.mem_flatMap.mpr ⟨u₂, List.mem_filter.mpr ⟨List.mem_finRange u₂, decide_eq_true hne⟩, ?_⟩
        exact List.mem_map.mpr ⟨f u₁, List.mem_finRange _, rfl⟩
      have hev := hcl _ hc
      have h1 := hf u₁
      have h2 := hf u₂
      rw [← heq] at h2
      simp only [Clause.eval, List.any_cons, List.any_nil, Lit.eval, h1, h2] at hev
      cases hev
    refine ⟨⟨finBijOfInjective f hf_inj, fun u₁ u₂ => ?_⟩⟩
    by_contra hne
    have hc : [⟨isoVar n u₁ (f u₁), false⟩, ⟨isoVar n u₂ (f u₂), false⟩] ∈ graphIsoCNF G H := by
      dsimp only [graphIsoCNF]
      refine List.mem_append_right _ ?_
      refine List.mem_flatMap.mpr ⟨u₁, List.mem_finRange u₁, ?_⟩
      refine List.mem_flatMap.mpr ⟨u₂, List.mem_finRange u₂, ?_⟩
      refine List.mem_flatMap.mpr ⟨f u₁, List.mem_finRange _, ?_⟩
      exact List.mem_map.mpr ⟨f u₂, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hne⟩, rfl⟩
    have hev := hcl _ hc
    have h1 := hf u₁
    have h2 := hf u₂
    simp only [Clause.eval, List.any_cons, List.any_nil, Lit.eval, h1, h2] at hev
    cases hev
  · rintro ⟨e⟩
    let a : Assignment (n * n) := fun x =>
      if h : 0 < n then decide (e.bij.toFun (isoBlock n h x) = isoCol n h x) else false
    have ha_var : ∀ u v : Fin n, a (isoVar n u v) = decide (e.bij.toFun u = v) := by
      intro u v
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
      dsimp only [a]
      simp only [hn, ↓reduceDIte, isoBlock_isoVar, isoCol_isoVar]
    refine ⟨a, List.all_eq_true.mpr fun c hc => ?_⟩
    dsimp only [graphIsoCNF] at hc
    rcases List.mem_append.mp hc with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
          refine List.any_eq_true.mpr ⟨⟨isoVar n u (e.bij.toFun u), true⟩,
            List.mem_map.mpr ⟨e.bij.toFun u, List.mem_finRange _, rfl⟩, ?_⟩
          simp only [Lit.eval, ha_var, decide_true, beq_self_eq_true]
        · obtain ⟨u, _, hm1⟩ := List.mem_flatMap.mp h2
          obtain ⟨v₁, _, hm2⟩ := List.mem_flatMap.mp hm1
          obtain ⟨v₂, hv₂, rfl⟩ := List.mem_map.mp hm2
          have hne : v₁ ≠ v₂ := of_decide_eq_true (List.mem_filter.mp hv₂).2
          simp only [Clause.eval, List.any_cons, List.any_nil, Lit.eval, ha_var, Bool.or_false]
          by_cases h : e.bij.toFun u = v₁
          · have h2' : e.bij.toFun u ≠ v₂ := fun he => hne (h.symm.trans he)
            simp [h, h2', hne]
          · simp [h]
      · obtain ⟨u₁, _, hm1⟩ := List.mem_flatMap.mp h3
        obtain ⟨u₂, hu₂, hm2⟩ := List.mem_flatMap.mp hm1
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm2
        have hne : u₁ ≠ u₂ := of_decide_eq_true (List.mem_filter.mp hu₂).2
        simp only [Clause.eval, List.any_cons, List.any_nil, Lit.eval, ha_var, Bool.or_false]
        by_cases h : e.bij.toFun u₁ = v
        · have h2' : e.bij.toFun u₂ ≠ v := fun he => hne (e.bij.injective (h.trans he.symm))
          simp [h, h2']
        · simp [h]
    · obtain ⟨u₁, _, hm1⟩ := List.mem_flatMap.mp h4
      obtain ⟨u₂, _, hm2⟩ := List.mem_flatMap.mp hm1
      obtain ⟨v₁, _, hm3⟩ := List.mem_flatMap.mp hm2
      obtain ⟨v₂, hv₂, rfl⟩ := List.mem_map.mp hm3
      have hne : G.adj u₁ u₂ ≠ H.adj v₁ v₂ := of_decide_eq_true (List.mem_filter.mp hv₂).2
      simp only [Clause.eval, List.any_cons, List.any_nil, Lit.eval, ha_var, Bool.or_false]
      by_cases h1 : e.bij.toFun u₁ = v₁
      · have h2 : e.bij.toFun u₂ ≠ v₂ := fun he => hne (by rw [← h1, ← he]; exact e.map_adj u₁ u₂)
        simp [h1, h2]
      · simp [h1]

/-- Enumerate all partial assignments on a block list `P : List (Fin n)` assigning each `u ∈ P`
exactly one column `v : Fin n` (encoded as lists of pairs `List (Fin n × Fin n)`). -/
def allRowMaps (n : Nat) : List (Fin n) → List (List (Fin n × Fin n))
  | [] => [[]]
  | u :: rest =>
      (List.finRange n).flatMap fun v =>
        (allRowMaps n rest).map fun ps => (u, v) :: ps

/-- Convert a list of pairs `ps : List (Fin n × Fin n)` into a Boolean assignment on `Fin (n * n)`. -/
def pairsToAssign (n : Nat) (hn : 0 < n) (ps : List (Fin n × Fin n)) : Assignment (n * n) :=
  fun x => decide ((isoBlock n hn x, isoCol n hn x) ∈ ps)

/-- Convert a list of pairs into a `Finset (Fin n × Fin n)`. -/
def pairsToFinset {n : Nat} (ps : List (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  ps.toFinset

/-- Convert a monomial `m : Monomial (n * n)` into its set of `(row, col)` vertex pairs. -/
def monoToPairSet {n : Nat} (hn : 0 < n) (m : Monomial (n * n)) : Finset (Fin n × Fin n) :=
  (m.vars.map fun x => (isoBlock n hn x, isoCol n hn x)).toFinset

private theorem ratSum_map_local {α β : Type} (l : List α) (g : α → β) (f : β → ℚ) :
    ratSum (l.map g) f = ratSum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, ratSum_cons, ih]

private theorem ratSum_flatMap_local {α β : Type} (l : List α) (g : α → List β) (f : β → ℚ) :
    ratSum (l.flatMap g) f = ratSum l (fun x => ratSum (g x) f) := by
  induction l with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons, ratSum_append, ratSum_cons, ih]

private theorem ratSum_finRange_eq_finset_sum {n : Nat} (f : Fin n → ℚ) :
    ratSum (List.finRange n) f = ∑ x : Fin n, f x := by
  have hgen : ∀ (l : List (Fin n)), l.Nodup → ratSum l f = ∑ x ∈ l.toFinset, f x := by
    intro l hnd
    induction l with
    | nil => simp [ratSum_nil]
    | cons a xs ih =>
        obtain ⟨ha_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
        rw [ratSum_cons, List.toFinset_cons, Finset.sum_insert (by simpa using ha_nin), ih hxs_nd]
  rw [hgen (List.finRange n) (List.nodup_finRange n)]
  congr 1
  ext x
  simp [List.mem_finRange]

private theorem allRowMaps_sum_eq {n k : Nat} {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) :
    ∀ (P : List (Fin n)), P.Nodup →
      ∀ (base : Finset (Fin n × Fin n)), base.card + P.length ≤ k →
        ratSum (allRowMaps n P) (fun ps => S.y (ps.toFinset ∪ base)) = S.y base := by
  intro P
  induction P with
  | nil =>
      intro _ base _
      simp only [allRowMaps, ratSum_cons, ratSum_nil, List.toFinset_nil, Finset.empty_union, add_zero]
  | cons u rest ih =>
      intro hnd base hlen
      obtain ⟨hu_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [allRowMaps]
      rw [ratSum_flatMap_local]
      have hinner : ∀ v ∈ List.finRange n,
          ratSum ((allRowMaps n rest).map fun ps => (u, v) :: ps)
            (fun ps => S.y (ps.toFinset ∪ base)) = S.y (insert (u, v) base) := by
        intro v _
        rw [ratSum_map_local]
        have heq : ratSum (allRowMaps n rest) (fun ps => S.y (((u, v) :: ps).toFinset ∪ base)) =
            ratSum (allRowMaps n rest) (fun ps => S.y (ps.toFinset ∪ insert (u, v) base)) := by
          refine ratSum_congr fun ps _ => ?_
          congr 1
          ext p
          simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
          tauto
        rw [heq]
        have hlen' : (insert (u, v) base).card + rest.length ≤ k := by
          have hc := Finset.card_insert_le (u, v) base
          simp only [List.length_cons] at hlen
          omega
        exact ih hrest_nd (insert (u, v) base) hlen'
      rw [ratSum_congr hinner, ratSum_finRange_eq_finset_sum]
      have hlt : base.card < k := by simp only [List.length_cons] at hlen; omega
      exact S.row_marginal base hlt u

private theorem allRowMaps_mem_pairs {n : Nat} :
    ∀ {P : List (Fin n)} {ps : List (Fin n × Fin n)}, ps ∈ allRowMaps n P →
      ps.length = P.length ∧
      (∀ u ∈ P, ∃ v : Fin n, (u, v) ∈ ps) ∧
      (∀ p ∈ ps, p.1 ∈ P) ∧
      (P.Nodup → ∀ p₁ ∈ ps, ∀ p₂ ∈ ps, p₁.1 = p₂.1 → p₁.2 = p₂.2) := by
  intro P
  induction P with
  | nil =>
      intro ps hps
      obtain rfl := List.mem_singleton.mp hps
      exact ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | cons u rest ih =>
      intro ps hps
      obtain ⟨v, _, hmap⟩ := List.mem_flatMap.mp hps
      obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hmap
      obtain ⟨hlen, hex, hdom, huniq⟩ := ih hqs
      refine ⟨by simp [hlen], ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact ⟨v, List.mem_cons_self⟩
        · obtain ⟨v', hv'⟩ := hex w hw'
          exact ⟨v', List.mem_cons_of_mem _ hv'⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hdom p hp')
      · intro hnd p₁ h1 p₂ h2 heq
        obtain ⟨hu_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
        rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
        · rfl
        · have hpu : u = p₂.1 := heq
          exact False.elim (hu_nin (hpu ▸ hdom p₂ h2'))
        · have hpu : u = p₁.1 := heq.symm
          exact False.elim (hu_nin (hpu ▸ hdom p₁ h1'))
        · exact huniq hrest_nd p₁ h1' p₂ h2' heq

private theorem allRowMaps_marginal {n k : Nat} (_hn : 0 < n) {G H : SimpleGraphSpec n}
    (S : SALevelSolution G H k) :
    ∀ (P : List (Fin n)), P.Nodup →
      ∀ (base : Finset (Fin n × Fin n)) (req : Finset (Fin n × Fin n)),
        base.card + P.length ≤ k →
        (∀ p ∈ req, p.1 ∈ P) →
        (∀ p ∈ base, p.1 ∉ P) →
        ratSum (allRowMaps n P) (fun ps => if req ⊆ ps.toFinset then S.y (ps.toFinset ∪ base) else 0) =
          if (∀ p₁ ∈ req, ∀ p₂ ∈ req, p₁.1 = p₂.1 → p₁.2 = p₂.2) then S.y (req ∪ base) else 0 := by
  intro P
  induction P with
  | nil =>
      intro _ base req _ hreq _
      have hreq_empty : req = ∅ := by
        ext p
        simp only [Finset.notMem_empty, iff_false]
        intro hp; exact List.not_mem_nil (hreq p hp)
      subst hreq_empty
      simp only [allRowMaps, ratSum_cons, ratSum_nil, Finset.empty_subset, ↓reduceIte,
        List.toFinset_nil, Finset.empty_union, add_zero, Finset.notMem_empty, false_implies,
        implies_true]
  | cons u rest ih =>
      intro hnd base req hlen hreq hbase
      obtain ⟨hu_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      let reqU := req.filter (fun p => p.1 = u)
      let reqR := req.filter (fun p => p.1 ≠ u)
      have hreq_split : req = reqU ∪ reqR := by
        ext p; simp only [reqU, reqR, Finset.mem_union, Finset.mem_filter]
        by_cases h : p.1 = u <;> simp [h]
      have hreqR_sub : ∀ p ∈ reqR, p.1 ∈ rest := by
        intro p hp
        obtain ⟨hpr, hne⟩ := Finset.mem_filter.mp hp
        rcases List.mem_cons.mp (hreq p hpr) with h | h
        · exact False.elim (hne h)
        · exact h
      dsimp only [allRowMaps]
      rw [ratSum_flatMap_local]
      have hinner : ∀ v ∈ List.finRange n,
          ratSum ((allRowMaps n rest).map fun ps => (u, v) :: ps)
            (fun ps => if req ⊆ ps.toFinset then S.y (ps.toFinset ∪ base) else 0) =
          if reqU ⊆ {(u, v)} then
            (if (∀ p₁ ∈ reqR, ∀ p₂ ∈ reqR, p₁.1 = p₂.1 → p₁.2 = p₂.2) then
              S.y (reqR ∪ insert (u, v) base) else 0)
          else 0 := by
        intro v _
        rw [ratSum_map_local]
        have hsub_iff : ∀ ps ∈ allRowMaps n rest,
            (req ⊆ ((u, v) :: ps).toFinset) ↔ (reqU ⊆ {(u, v)} ∧ reqR ⊆ ps.toFinset) := by
          intro ps hps
          have hdom := (allRowMaps_mem_pairs hps).2.2.1
          constructor
          · intro hsub
            refine ⟨fun p hp => ?_, fun p hp => ?_⟩
            · obtain ⟨hpr, hpu⟩ := Finset.mem_filter.mp hp
              have hm := hsub hpr
              rw [List.toFinset_cons, Finset.mem_insert] at hm
              rcases hm with rfl | hps_m
              · exact Finset.mem_singleton_self _
              · exact False.elim (hu_nin (hpu ▸ hdom p (List.mem_toFinset.mp hps_m)))
            · obtain ⟨hpr, hne⟩ := Finset.mem_filter.mp hp
              have hm := hsub hpr
              rw [List.toFinset_cons, Finset.mem_insert] at hm
              rcases hm with rfl | hps_m
              · exact False.elim (hne rfl)
              · exact hps_m
          · rintro ⟨h1, h2⟩ p hp
            rw [hreq_split, Finset.mem_union] at hp
            rw [List.toFinset_cons, Finset.mem_insert]
            rcases hp with hU | hR
            · exact Or.inl (Finset.mem_singleton.mp (h1 hU))
            · exact Or.inr (h2 hR)
        by_cases hU : reqU ⊆ {(u, v)}
        · simp only [hU, ↓reduceIte]
          have hcongr : ∀ ps ∈ allRowMaps n rest,
              (if req ⊆ ((u, v) :: ps).toFinset then S.y (((u, v) :: ps).toFinset ∪ base) else 0) =
              if reqR ⊆ ps.toFinset then S.y (ps.toFinset ∪ insert (u, v) base) else 0 := by
            intro ps hps
            by_cases hR : reqR ⊆ ps.toFinset
            · have hreq_in : req ⊆ ((u, v) :: ps).toFinset := (hsub_iff ps hps).mpr ⟨hU, hR⟩
              rw [ite_eq_left_iff.mpr fun h => False.elim (h hreq_in),
                  ite_eq_left_iff.mpr fun h => False.elim (h hR)]
              congr 1; ext p; simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]; tauto
            · have hreq_nin : ¬ req ⊆ ((u, v) :: ps).toFinset := fun h => hR ((hsub_iff ps hps).mp h).2
              rw [ite_eq_right_iff.mpr fun h => False.elim (hreq_nin h),
                  ite_eq_right_iff.mpr fun h => False.elim (hR h)]
          rw [ratSum_congr hcongr]
          have hlen' : (insert (u, v) base).card + rest.length ≤ k := by
            have hc := Finset.card_insert_le (u, v) base
            simp only [List.length_cons] at hlen; omega
          have hbase' : ∀ p ∈ insert (u, v) base, p.1 ∉ rest := by
            intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hp'
            · exact hu_nin
            · exact fun hm => hbase p hp' (List.mem_cons_of_mem _ hm)
          exact ih hrest_nd (insert (u, v) base) reqR hlen' hreqR_sub hbase'
        · simp only [hU, ↓reduceIte]
          have hcongr : ∀ ps ∈ allRowMaps n rest,
              (if req ⊆ ((u, v) :: ps).toFinset then S.y (((u, v) :: ps).toFinset ∪ base) else 0) = 0 := by
            intro ps hps
            split_ifs with hs
            · exact False.elim (hU ((hsub_iff ps hps).mp hs).1)
            · rfl
          rw [ratSum_congr hcongr]
          have hz : ∀ l : List (List (Fin n × Fin n)), ratSum l (fun _ => (0 : ℚ)) = 0 := by
            intro l; induction l with | nil => rfl | cons _ _ ih0 => simp [ratSum_cons, ih0]
          exact hz _
      rw [ratSum_congr hinner, ratSum_finRange_eq_finset_sum]
      by_cases hfunc : ∀ p₁ ∈ req, ∀ p₂ ∈ req, p₁.1 = p₂.1 → p₁.2 = p₂.2
      · rw [ite_eq_left_iff.mpr fun h => False.elim (h hfunc)]
        have hfuncR : ∀ p₁ ∈ reqR, ∀ p₂ ∈ reqR, p₁.1 = p₂.1 → p₁.2 = p₂.2 := fun p₁ h1 p₂ h2 =>
          hfunc p₁ (Finset.mem_filter.mp h1).1 p₂ (Finset.mem_filter.mp h2).1
        by_cases hU_emp : reqU = ∅
        · have hreq_eq : req = reqR := by rw [hreq_split, hU_emp, Finset.empty_union]
          have hsub_all : ∀ v : Fin n, reqU ⊆ {(u, v)} := fun v => by rw [hU_emp]; exact Finset.empty_subset _
          have hsum_eq : (∑ v : Fin n,
              if reqU ⊆ {(u, v)} then
                (if (∀ p₁ ∈ reqR, ∀ p₂ ∈ reqR, p₁.1 = p₂.1 → p₁.2 = p₂.2) then
                  S.y (reqR ∪ insert (u, v) base) else 0)
              else 0) = ∑ v : Fin n, S.y (insert (u, v) (reqR ∪ base)) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            split_ifs with h1
            · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_insert]; tauto
            · exact False.elim (h1 (hsub_all v))
          rw [hsum_eq, hreq_eq]
          have hcard_lt : (reqR ∪ base).card < k := by
            have hdisj : Disjoint reqR base := by
              rw [Finset.disjoint_left]
              intro p hpR hpB
              exact hbase p hpB (List.mem_cons_of_mem _ (hreqR_sub p hpR))
            have hreqR_card : reqR.card ≤ rest.length := by
              have hsub_img : reqR.image Prod.fst ⊆ rest.toFinset := by
                intro x hx
                obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
                exact List.mem_toFinset.mpr (hreqR_sub p hp)
              have hinj_fst : Set.InjOn Prod.fst (reqR : Set (Fin n × Fin n)) := by
                intro p₁ h1 p₂ h2 heq
                exact Prod.ext heq (hfuncR p₁ h1 p₂ h2 heq)
              have h1 : reqR.card = (reqR.image Prod.fst).card :=
                (Finset.card_image_of_injOn hinj_fst).symm
              have h2 := Finset.card_le_card hsub_img
              have h3 : rest.toFinset.card ≤ rest.length := List.toFinset_card_le rest
              omega
            have hu_card := Finset.card_union_le reqR base
            simp only [List.length_cons] at hlen
            omega
          exact S.row_marginal (reqR ∪ base) hcard_lt u
        · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hU_emp
          obtain ⟨hp₀_req, hp₀_u⟩ := Finset.mem_filter.mp hp₀
          have hU_sing : reqU = {(u, p₀.2)} := by
            ext p
            simp only [Finset.mem_singleton]
            constructor
            · intro hp
              obtain ⟨hpr, hpu⟩ := Finset.mem_filter.mp hp
              have hv := hfunc p hpr p₀ hp₀_req (hpu.trans hp₀_u.symm)
              exact Prod.ext hpu hv
            · intro hp; subst hp
              have : (u, p₀.2) = p₀ := Prod.ext hp₀_u.symm rfl
              rw [this]; exact hp₀
          rw [Finset.sum_eq_single p₀.2]
          · split_ifs with h1
            · congr 1; rw [hreq_split, hU_sing]
              ext p; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto
            · exact False.elim (h1 (by rw [hU_sing]))
          · intro v _ hne
            have hns : ¬ reqU ⊆ {(u, v)} := by
              rw [hU_sing]
              intro hs
              have := Finset.mem_singleton.mp (hs (Finset.mem_singleton_self _))
              exact hne (congrArg Prod.snd this).symm
            simp only [hns, ↓reduceIte]
          · intro habs; exact False.elim (habs (Finset.mem_univ _))
      · rw [ite_eq_right_iff.mpr fun h => False.elim (hfunc h)]
        refine Finset.sum_eq_zero fun v _ => ?_
        split_ifs with hU hfuncR
        · exfalso
          apply hfunc
          intro p₁ h1 p₂ h2 heq
          rw [hreq_split, Finset.mem_union] at h1 h2
          rcases h1 with h1U | h1R <;> rcases h2 with h2U | h2R
          · have e1 := Finset.mem_singleton.mp (hU h1U)
            have e2 := Finset.mem_singleton.mp (hU h2U)
            rw [e1, e2]
          · exfalso
            exact (Finset.mem_filter.mp h2R).2 (heq.symm.trans (Finset.mem_filter.mp h1U).2)
          · exfalso
            exact (Finset.mem_filter.mp h1R).2 (heq.trans (Finset.mem_filter.mp h2U).2)
          · exact hfuncR p₁ h1R p₂ h2R heq
        · rfl
        · rfl

/-- Lift any level-`k` Sherali–Adams solution `S : SALevelSolution G H k` (`1 ≤ n`) into a
`BlockConsistentLocalDist (isoBlock n hn) k (graphIsoCNF G H)` for `PNP.SheraliAdamsCore`. -/
noncomputable def saLevel_gives_blockLocalDist {n k : Nat} (hn : 0 < n)
    {G H : SimpleGraphSpec n} (S : SALevelSolution G H k) :
    BlockConsistentLocalDist (isoBlock n hn) k (graphIsoCNF G H) where
  mono := fun m =>
    if (∀ p₁ ∈ monoToPairSet hn m, ∀ p₂ ∈ monoToPairSet hn m, p₁.1 = p₂.1 → p₁.2 = p₂.2) then
      S.y (monoToPairSet hn m)
    else 0
  support := fun P => (allRowMaps n P).map (pairsToAssign n hn)
  weight := fun P a =>
    ratSum ((allRowMaps n P).filter (fun ps => decide (pairsToAssign n hn ps = a)))
      (fun ps => S.y ps.toFinset)
  weight_nonneg := fun P _ hlen a _ => by
    refine ratSum_nonneg fun ps hps => ?_
    have hps_in := (List.mem_filter.mp hps).1
    have hcard : ps.toFinset.card ≤ k :=
      Nat.le_trans (List.toFinset_card_le ps) (by rw [(allRowMaps_mem_pairs hps_in).1]; exact hlen)
    exact S.nonneg _ hcard
  weight_sum_one := fun P hnd hlen => by
    have hpart : ∀ (xs : List (List (Fin n × Fin n))) (g : List (Fin n × Fin n) → Assignment (n * n))
        (w : List (Fin n × Fin n) → ℚ),
        (∀ x₁ ∈ xs, ∀ x₂ ∈ xs, g x₁ = g x₂ → x₁ = x₂) → xs.Nodup →
        ratSum (xs.map g) (fun a => ratSum (xs.filter (fun x => decide (g x = a))) w) =
          ratSum xs w := by
      intro xs g w hinj hxs_nd
      rw [ratSum_map_local]
      refine ratSum_congr fun x hx => ?_
      have hfilt : xs.filter (fun y => decide (g y = g x)) = [x] := by
        have h1 : ∀ l : List (List (Fin n × Fin n)), l.Nodup → x ∈ l →
            (∀ y ∈ l, g y = g x → y = x) → l.filter (fun y => decide (g y = g x)) = [x] := by
          intro l
          induction l with
          | nil => intro _ hm; cases hm
          | cons z zs ihz =>
              intro hl_nd hxm hl_inj
              obtain ⟨hz_nin, hzs_nd⟩ := List.nodup_cons.mp hl_nd
              rw [List.filter_cons]
              rcases List.mem_cons.mp hxm with rfl | hrest
              · simp only [decide_true, ↓reduceIte]
                congr 1
                refine List.filter_eq_nil_iff.mpr fun y hy => ?_
                rw [decide_eq_true_eq]
                intro hgy
                exact hz_nin ((hl_inj y (List.mem_cons_of_mem _ hy) hgy) ▸ hy)
              · have hne : g z ≠ g x := fun hgz =>
                  hz_nin ((hl_inj z List.mem_cons_self hgz) ▸ hrest)
                simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
                exact ihz hzs_nd hrest (fun y hy => hl_inj y (List.mem_cons_of_mem _ hy))
        exact h1 xs hxs_nd hx (fun y hy hgy => hinj y hy x hx hgy)
      rw [hfilt, ratSum_cons, ratSum_nil, add_zero]
    have hall_nd : ∀ (Q : List (Fin n)), (allRowMaps n Q).Nodup := by
      intro Q
      induction Q with
      | nil => exact List.nodup_singleton _
      | cons u rest ihr =>
          dsimp only [allRowMaps]
          rw [List.nodup_flatMap]
          refine ⟨fun v _ => ihr.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
          refine (List.nodup_finRange n).imp fun {v₁ v₂} hne x h1 h2 => ?_
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
          obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
          exact hne (congrArg Prod.snd (List.cons.inj heq).1).symm
    have hinj : ∀ ps₁ ∈ allRowMaps n P, ∀ ps₂ ∈ allRowMaps n P,
        pairsToAssign n hn ps₁ = pairsToAssign n hn ps₂ → ps₁ = ps₂ := by
      have hgen : ∀ (Q : List (Fin n)), Q.Nodup → ∀ ps₁ ∈ allRowMaps n Q, ∀ ps₂ ∈ allRowMaps n Q,
          pairsToAssign n hn ps₁ = pairsToAssign n hn ps₂ → ps₁ = ps₂ := by
        intro Q
        induction Q with
        | nil =>
            intro _ ps₁ h1 ps₂ h2 _
            rw [List.mem_singleton.mp h1, List.mem_singleton.mp h2]
        | cons u rest ihr =>
            intro hQ_nd ps₁ h1 ps₂ h2 heq
            obtain ⟨hu_nin, hrest_nd⟩ := List.nodup_cons.mp hQ_nd
            obtain ⟨v₁, _, hm1⟩ := List.mem_flatMap.mp h1
            obtain ⟨qs₁, hqs₁, rfl⟩ := List.mem_map.mp hm1
            obtain ⟨v₂, _, hm2⟩ := List.mem_flatMap.mp h2
            obtain ⟨qs₂, hqs₂, rfl⟩ := List.mem_map.mp hm2
            have hv12 : v₁ = v₂ := by
              have h := congrFun heq (isoVar n u v₁)
              dsimp only [pairsToAssign] at h
              rw [isoBlock_isoVar, isoCol_isoVar] at h
              have hL : (u, v₁) ∈ (u, v₁) :: qs₁ := List.mem_cons_self
              rw [decide_eq_true hL] at h
              have hR := of_decide_eq_true h.symm
              rcases List.mem_cons.mp hR with he | hq
              · exact (Prod.mk.inj he).2
              · exact False.elim (hu_nin ((allRowMaps_mem_pairs hqs₂).2.2.1 _ hq))
            subst hv12
            congr 1
            refine ihr hrest_nd qs₁ hqs₁ qs₂ hqs₂ ?_
            funext x
            have h := congrFun heq x
            dsimp only [pairsToAssign] at h ⊢
            by_cases hx : isoBlock n hn x = u
            · have h1n : (isoBlock n hn x, isoCol n hn x) ∉ qs₁ := fun hm =>
                hu_nin (hx ▸ (allRowMaps_mem_pairs hqs₁).2.2.1 _ hm)
              have h2n : (isoBlock n hn x, isoCol n hn x) ∉ qs₂ := fun hm =>
                hu_nin (hx ▸ (allRowMaps_mem_pairs hqs₂).2.2.1 _ hm)
              rw [decide_eq_false h1n, decide_eq_false h2n]
            · have hne : (isoBlock n hn x, isoCol n hn x) ≠ (u, v₁) := fun he =>
                hx (congrArg Prod.fst he)
              have hiff1 : (isoBlock n hn x, isoCol n hn x) ∈ (u, v₁) :: qs₁ ↔
                  (isoBlock n hn x, isoCol n hn x) ∈ qs₁ :=
                ⟨fun hm => (List.mem_cons.mp hm).resolve_left hne, List.mem_cons_of_mem _⟩
              have hiff2 : (isoBlock n hn x, isoCol n hn x) ∈ (u, v₁) :: qs₂ ↔
                  (isoBlock n hn x, isoCol n hn x) ∈ qs₂ :=
                ⟨fun hm => (List.mem_cons.mp hm).resolve_left hne, List.mem_cons_of_mem _⟩
              simpa only [decide_eq_decide.mpr hiff1, decide_eq_decide.mpr hiff2] using h
      exact hgen P hnd
    rw [hpart (allRowMaps n P) (pairsToAssign n hn) (fun ps => S.y ps.toFinset) hinj (hall_nd P)]
    have hsum := allRowMaps_sum_eq S P hnd ∅ (by simpa using hlen)
    simpa only [Finset.union_empty, S.norm_empty] using hsum
  marginal_consistent := fun P m hnd hlen hm_sub => by
    have hall_nd : ∀ (Q : List (Fin n)), (allRowMaps n Q).Nodup := by
      intro Q
      induction Q with
      | nil => exact List.nodup_singleton _
      | cons u rest ihr =>
          dsimp only [allRowMaps]
          rw [List.nodup_flatMap]
          refine ⟨fun v _ => ihr.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
          refine (List.nodup_finRange n).imp fun {v₁ v₂} hne x h1 h2 => ?_
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
          obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
          exact hne (congrArg Prod.snd (List.cons.inj heq).1).symm
    have hinj : ∀ ps₁ ∈ allRowMaps n P, ∀ ps₂ ∈ allRowMaps n P,
        pairsToAssign n hn ps₁ = pairsToAssign n hn ps₂ → ps₁ = ps₂ := by
      have hgen : ∀ (Q : List (Fin n)), Q.Nodup → ∀ ps₁ ∈ allRowMaps n Q, ∀ ps₂ ∈ allRowMaps n Q,
          pairsToAssign n hn ps₁ = pairsToAssign n hn ps₂ → ps₁ = ps₂ := by
        intro Q
        induction Q with
        | nil =>
            intro _ ps₁ h1 ps₂ h2 _
            rw [List.mem_singleton.mp h1, List.mem_singleton.mp h2]
        | cons u rest ihr =>
            intro hQ_nd ps₁ h1 ps₂ h2 heq
            obtain ⟨hu_nin, hrest_nd⟩ := List.nodup_cons.mp hQ_nd
            obtain ⟨v₁, _, hm1⟩ := List.mem_flatMap.mp h1
            obtain ⟨qs₁, hqs₁, rfl⟩ := List.mem_map.mp hm1
            obtain ⟨v₂, _, hm2⟩ := List.mem_flatMap.mp h2
            obtain ⟨qs₂, hqs₂, rfl⟩ := List.mem_map.mp hm2
            have hv12 : v₁ = v₂ := by
              have h := congrFun heq (isoVar n u v₁)
              dsimp only [pairsToAssign] at h
              rw [isoBlock_isoVar, isoCol_isoVar] at h
              have hL : (u, v₁) ∈ (u, v₁) :: qs₁ := List.mem_cons_self
              rw [decide_eq_true hL] at h
              have hR := of_decide_eq_true h.symm
              rcases List.mem_cons.mp hR with he | hq
              · exact (Prod.mk.inj he).2
              · exact False.elim (hu_nin ((allRowMaps_mem_pairs hqs₂).2.2.1 _ hq))
            subst hv12
            congr 1
            refine ihr hrest_nd qs₁ hqs₁ qs₂ hqs₂ ?_
            funext x
            have h := congrFun heq x
            dsimp only [pairsToAssign] at h ⊢
            by_cases hx : isoBlock n hn x = u
            · have h1n : (isoBlock n hn x, isoCol n hn x) ∉ qs₁ := fun hm =>
                hu_nin (hx ▸ (allRowMaps_mem_pairs hqs₁).2.2.1 _ hm)
              have h2n : (isoBlock n hn x, isoCol n hn x) ∉ qs₂ := fun hm =>
                hu_nin (hx ▸ (allRowMaps_mem_pairs hqs₂).2.2.1 _ hm)
              rw [decide_eq_false h1n, decide_eq_false h2n]
            · have hne : (isoBlock n hn x, isoCol n hn x) ≠ (u, v₁) := fun he =>
                hx (congrArg Prod.fst he)
              have hiff1 : (isoBlock n hn x, isoCol n hn x) ∈ (u, v₁) :: qs₁ ↔
                  (isoBlock n hn x, isoCol n hn x) ∈ qs₁ :=
                ⟨fun hm => (List.mem_cons.mp hm).resolve_left hne, List.mem_cons_of_mem _⟩
              have hiff2 : (isoBlock n hn x, isoCol n hn x) ∈ (u, v₁) :: qs₂ ↔
                  (isoBlock n hn x, isoCol n hn x) ∈ qs₂ :=
                ⟨fun hm => (List.mem_cons.mp hm).resolve_left hne, List.mem_cons_of_mem _⟩
              simpa only [decide_eq_decide.mpr hiff1, decide_eq_decide.mpr hiff2] using h
      exact hgen P hnd
    have hfilt_eq : ∀ ps ∈ allRowMaps n P,
        (allRowMaps n P).filter (fun qs => decide (pairsToAssign n hn qs = pairsToAssign n hn ps)) = [ps] := by
      intro ps hps
      have h1 : ∀ l : List (List (Fin n × Fin n)), l.Nodup → ps ∈ l →
          (∀ qs ∈ l, pairsToAssign n hn qs = pairsToAssign n hn ps → qs = ps) →
          l.filter (fun qs => decide (pairsToAssign n hn qs = pairsToAssign n hn ps)) = [ps] := by
        intro l
        induction l with
        | nil => intro _ hm; cases hm
        | cons z zs ihz =>
            intro hl_nd hxm hl_inj
            obtain ⟨hz_nin, hzs_nd⟩ := List.nodup_cons.mp hl_nd
            rw [List.filter_cons]
            rcases List.mem_cons.mp hxm with rfl | hrest
            · simp only [decide_true, ↓reduceIte]
              congr 1
              refine List.filter_eq_nil_iff.mpr fun y hy => ?_
              rw [decide_eq_true_eq]
              intro hgy
              exact hz_nin ((hl_inj y (List.mem_cons_of_mem _ hy) hgy) ▸ hy)
            · have hne : pairsToAssign n hn z ≠ pairsToAssign n hn ps := fun hgz =>
                hz_nin ((hl_inj z List.mem_cons_self hgz) ▸ hrest)
              simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
              exact ihz hzs_nd hrest (fun y hy => hl_inj y (List.mem_cons_of_mem _ hy))
      exact h1 (allRowMaps n P) (hall_nd P) hps (fun qs hqs heq => hinj qs hqs ps hps heq)
    rw [ratSum_map_local]
    have hcongr : ∀ ps ∈ allRowMaps n P,
        (if m.eval (pairsToAssign n hn ps) = true then
          ratSum ((allRowMaps n P).filter (fun qs => decide (pairsToAssign n hn qs = pairsToAssign n hn ps)))
            (fun qs => S.y qs.toFinset)
        else 0) =
        if monoToPairSet hn m ⊆ ps.toFinset then S.y (ps.toFinset ∪ ∅) else 0 := by
      intro ps hps
      rw [hfilt_eq ps hps, ratSum_cons, ratSum_nil, add_zero, Finset.union_empty]
      have heval_iff : m.eval (pairsToAssign n hn ps) = true ↔ monoToPairSet hn m ⊆ ps.toFinset := by
        dsimp only [Monomial.eval, monoToPairSet, pairsToAssign]
        rw [List.all_eq_true]
        constructor
        · intro h p hp
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
          exact List.mem_toFinset.mpr (of_decide_eq_true (h x hx))
        · intro hsub x hx
          have hp : (isoBlock n hn x, isoCol n hn x) ∈ (m.vars.map fun y =>
              (isoBlock n hn y, isoCol n hn y)).toFinset :=
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
          exact decide_eq_true (List.mem_toFinset.mp (hsub hp))
      by_cases he : m.eval (pairsToAssign n hn ps) = true
      · rw [ite_eq_left_iff.mpr fun h => False.elim (h he),
            ite_eq_left_iff.mpr fun h => False.elim (h (heval_iff.mp he))]
      · have he' : ¬ monoToPairSet hn m ⊆ ps.toFinset := fun h => he (heval_iff.mpr h)
        rw [ite_eq_right_iff.mpr fun h => False.elim (he h),
            ite_eq_right_iff.mpr fun h => False.elim (he' h)]
    rw [ratSum_congr hcongr]
    have hreq : ∀ p ∈ monoToPairSet hn m, p.1 ∈ P := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
      exact hm_sub x hx
    have hmarg := allRowMaps_marginal hn S P hnd ∅ (monoToPairSet hn m)
      (by simpa using hlen) hreq (fun _ h => False.elim (Finset.notMem_empty _ h))
    simpa only [Finset.union_empty] using hmarg.symm
  clause_satisfied := fun P c hnd hlen hc hc_in a ha hw_pos => by
    obtain ⟨ps, hps, rfl⟩ := List.mem_map.mp ha
    have hpos_ex : ∃ qs ∈ allRowMaps n P, pairsToAssign n hn qs = pairsToAssign n hn ps ∧
        0 < S.y qs.toFinset := by
      by_contra hnone
      push Not at hnone
      have hz : ratSum ((allRowMaps n P).filter
          (fun qs => decide (pairsToAssign n hn qs = pairsToAssign n hn ps)))
          (fun qs => S.y qs.toFinset) = 0 := by
        have hzero : ∀ qs ∈ (allRowMaps n P).filter
            (fun qs => decide (pairsToAssign n hn qs = pairsToAssign n hn ps)),
            S.y qs.toFinset = 0 := by
          intro qs hqs
          obtain ⟨hq_in, hq_eq⟩ := List.mem_filter.mp hqs
          have hcard : qs.toFinset.card ≤ k :=
            Nat.le_trans (List.toFinset_card_le qs)
              (by rw [(allRowMaps_mem_pairs hq_in).1]; exact hlen)
          exact le_antisymm (hnone qs hq_in (of_decide_eq_true hq_eq)) (S.nonneg _ hcard)
        have h0 : ∀ l : List (List (Fin n × Fin n)), (∀ x ∈ l, S.y x.toFinset = 0) →
            ratSum l (fun x => S.y x.toFinset) = 0 := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons z zs ih =>
              intro h; rw [ratSum_cons, h z List.mem_cons_self, zero_add]
              exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
        exact h0 _ hzero
      rw [hz] at hw_pos
      exact lt_irrefl 0 hw_pos
    obtain ⟨qs, hqs, hq_eq, hqs_pos⟩ := hpos_ex
    rw [← hq_eq]
    have hqs_card : qs.toFinset.card ≤ k :=
      Nat.le_trans (List.toFinset_card_le qs) (by rw [(allRowMaps_mem_pairs hqs).1]; exact hlen)
    have hiso : IsFinsetPartialIso G H qs.toFinset := S.partial_iso_support _ hqs_card hqs_pos
    have hmem_pair := allRowMaps_mem_pairs hqs
    dsimp only [graphIsoCNF] at hc
    rcases List.mem_append.mp hc with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
          have hu_in : u ∈ P := by
            have hl : ⟨isoVar n u ⟨0, hn⟩, true⟩ ∈
                (List.finRange n).map (fun v => Lit.mk (isoVar n u v) true) :=
              List.mem_map.mpr ⟨⟨0, hn⟩, List.mem_finRange _, rfl⟩
            have h := hc_in _ hl
            rwa [isoBlock_isoVar] at h
          obtain ⟨v, hv⟩ := hmem_pair.2.1 u hu_in
          refine List.any_eq_true.mpr ⟨⟨isoVar n u v, true⟩,
            List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩, ?_⟩
          simp only [Lit.eval, pairsToAssign, isoBlock_isoVar, isoCol_isoVar, decide_eq_true hv,
            beq_self_eq_true]
        · obtain ⟨u, _, hm1⟩ := List.mem_flatMap.mp h2
          obtain ⟨v₁, _, hm2⟩ := List.mem_flatMap.mp hm1
          obtain ⟨v₂, hv₂, rfl⟩ := List.mem_map.mp hm2
          have hne : v₁ ≠ v₂ := of_decide_eq_true (List.mem_filter.mp hv₂).2
          simp only [Clause.eval, List.any_cons, List.any_nil, Lit.eval, pairsToAssign,
            isoBlock_isoVar, isoCol_isoVar, Bool.or_false]
          by_cases h1m : (u, v₁) ∈ qs
          · have h2n : (u, v₂) ∉ qs := fun h2m =>
              hne (hmem_pair.2.2.2 hnd (u, v₁) h1m (u, v₂) h2m rfl)
            simp [h1m, h2n]
          · simp [h1m]
      · obtain ⟨u₁, _, hm1⟩ := List.mem_flatMap.mp h3
        obtain ⟨u₂, hu₂, hm2⟩ := List.mem_flatMap.mp hm1
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm2
        have hne : u₁ ≠ u₂ := of_decide_eq_true (List.mem_filter.mp hu₂).2
        simp only [Clause.eval, List.any_cons, List.any_nil, Lit.eval, pairsToAssign,
          isoBlock_isoVar, isoCol_isoVar, Bool.or_false]
        by_cases h1m : (u₁, v) ∈ qs
        · have h2n : (u₂, v) ∉ qs := fun h2m =>
            hne ((hiso (u₁, v) (List.mem_toFinset.mpr h1m) (u₂, v)
              (List.mem_toFinset.mpr h2m)).1.mpr rfl)
          simp [h1m, h2n]
        · simp [h1m]
    · obtain ⟨u₁, _, hm1⟩ := List.mem_flatMap.mp h4
      obtain ⟨u₂, _, hm2⟩ := List.mem_flatMap.mp hm1
      obtain ⟨v₁, _, hm3⟩ := List.mem_flatMap.mp hm2
      obtain ⟨v₂, hv₂, rfl⟩ := List.mem_map.mp hm3
      have hne : G.adj u₁ u₂ ≠ H.adj v₁ v₂ := of_decide_eq_true (List.mem_filter.mp hv₂).2
      simp only [Clause.eval, List.any_cons, List.any_nil, Lit.eval, pairsToAssign,
        isoBlock_isoVar, isoCol_isoVar, Bool.or_false]
      by_cases h1m : (u₁, v₁) ∈ qs
      · have h2n : (u₂, v₂) ∉ qs := fun h2m =>
          hne (hiso (u₁, v₁) (List.mem_toFinset.mpr h1m) (u₂, v₂) (List.mem_toFinset.mpr h2m)).2
        simp [h1m, h2n]
      · simp [h1m]

private theorem graphIsoCNF_clause_blocks_le_two {n : Nat} (hn : 0 < n)
    {G H : SimpleGraphSpec n} {c : Clause (n * n)} (hc : c ∈ graphIsoCNF G H) :
    (dedupLits (c.map (fun l => isoBlock n hn l.var))).length ≤ 2 := by
  dsimp only [graphIsoCNF] at hc
  rcases List.mem_append.mp hc with h123 | h4
  · rcases List.mem_append.mp h123 with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
        have hsub : ∀ x ∈ dedupLits (((List.finRange n).map fun v => Lit.mk (isoVar n u v) true).map
            (fun l => isoBlock n hn l.var)), x ∈ [u] := by
          intro x hx
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hx)
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
          rw [isoBlock_isoVar]; exact List.mem_singleton_self u
        have hle := mgt_nodup_length_le_of_subset _ [u] (nodup_dedupLits _) hsub
        exact Nat.le_trans hle (by simp)
      · obtain ⟨u, _, hm1⟩ := List.mem_flatMap.mp h2
        obtain ⟨v₁, _, hm2⟩ := List.mem_flatMap.mp hm1
        obtain ⟨v₂, _, rfl⟩ := List.mem_map.mp hm2
        exact Nat.le_trans (length_dedupLits_le _) (by simp)
    · obtain ⟨u₁, _, hm1⟩ := List.mem_flatMap.mp h3
      obtain ⟨u₂, _, hm2⟩ := List.mem_flatMap.mp hm1
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm2
      exact Nat.le_trans (length_dedupLits_le _) (by simp)
  · obtain ⟨u₁, _, hm1⟩ := List.mem_flatMap.mp h4
    obtain ⟨u₂, _, hm2⟩ := List.mem_flatMap.mp hm1
    obtain ⟨v₁, _, hm3⟩ := List.mem_flatMap.mp hm2
    obtain ⟨v₂, _, rfl⟩ := List.mem_map.mp hm3
    exact Nat.le_trans (length_dedupLits_le _) (by simp)

private theorem graphIsoCNF_clause_nonempty {n : Nat} (hn : 0 < n)
    {G H : SimpleGraphSpec n} {c : Clause (n * n)} (hc : c ∈ graphIsoCNF G H) :
    clauseAxDeg c = 1 := by
  dsimp only [graphIsoCNF] at hc
  rcases List.mem_append.mp hc with h123 | h4
  · rcases List.mem_append.mp h123 with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
        have hne : ((List.finRange n).map fun v => Lit.mk (isoVar n u v) true).isEmpty = false := by
          rw [List.isEmpty_eq_false_iff]
          intro hnil
          have hlen := congrArg List.length hnil
          simp only [List.length_map, List.length_finRange, List.length_nil] at hlen
          omega
        dsimp only [clauseAxDeg]; rw [hne]; rfl
      · obtain ⟨_, _, hm1⟩ := List.mem_flatMap.mp h2
        obtain ⟨_, _, hm2⟩ := List.mem_flatMap.mp hm1
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm2
        rfl
    · obtain ⟨_, _, hm1⟩ := List.mem_flatMap.mp h3
      obtain ⟨_, _, hm2⟩ := List.mem_flatMap.mp hm1
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm2
      rfl
  · obtain ⟨_, _, hm1⟩ := List.mem_flatMap.mp h4
    obtain ⟨_, _, hm2⟩ := List.mem_flatMap.mp hm1
    obtain ⟨_, _, hm3⟩ := List.mem_flatMap.mp hm2
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm3
    rfl

/-- Lift any `SALevelSolution G H k` (`1 ≤ n`, `1 ≤ k`) to a degree-`(k - 1)` propositional
`SAPseudoExpectation (k - 1) (graphIsoCNF G H)` in `PNP.SheraliAdamsCore`. -/
noncomputable def saLevel_gives_saPseudoExpectation {n k : Nat} (hn : 0 < n) (hk : 1 ≤ k)
    {G H : SimpleGraphSpec n} (S : SALevelSolution G H k) :
    SAPseudoExpectation (k - 1) (graphIsoCNF G H) := by
  refine blockLocalDist_gives_sa_pseudoExpectation (saLevel_gives_blockLocalDist hn S) (by omega) ?_
  intro c hc J hdeg
  have hcdeg : clauseAxDeg c = 1 := graphIsoCNF_clause_nonempty hn hc
  have hJlen : J.deg ≤ k - 2 := by omega
  have hsub : ∀ x ∈ dedupLits ((J.lits ++ c).map (fun l => isoBlock n hn l.var)),
      x ∈ dedupLits ((dedupLits J.lits).map (fun l => isoBlock n hn l.var)) ++
          dedupLits (c.map (fun l => isoBlock n hn l.var)) := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hx)
    rcases List.mem_append.mp hl with h1 | h2
    · exact List.mem_append_left _ (mem_dedupLits.mpr
        (List.mem_map.mpr ⟨l, mem_dedupLits.mpr h1, rfl⟩))
    · exact List.mem_append_right _ (mem_dedupLits.mpr (List.mem_map.mpr ⟨l, h2, rfl⟩))
  have hle := mgt_nodup_length_le_of_subset _ _ (nodup_dedupLits _) hsub
  rw [List.length_append] at hle
  have h1 : (dedupLits ((dedupLits J.lits).map (fun l => isoBlock n hn l.var))).length ≤ J.deg := by
    have := length_dedupLits_le ((dedupLits J.lits).map (fun l => isoBlock n hn l.var))
    rwa [List.length_map] at this
  have h2 := graphIsoCNF_clause_blocks_le_two hn hc
  omega

/-- **Sherali–Adams Propositional Degree Lower Bound from Bijective `k`-Pebble Game
(`bijPebble_blocks_saProof`):**
If `1 ≤ n`, `1 ≤ k`, and Duplicator wins the bijective `k`-pebble game on `(G, H)` (equivalently
`G` and `H` are `C^k`-indistinguishable), then EVERY propositional Sherali–Adams refutation
`π : SAProof (graphIsoCNF G H)` has `SA`-degree at least `k`. -/
theorem bijPebble_blocks_saProof {n k : Nat} (hn : 0 < n) (hk : 1 ≤ k)
    {G H : SimpleGraphSpec n} (hwin : DuplicatorWinsBijPebble G H k)
    (π : SAProof (graphIsoCNF G H)) : k ≤ π.degree := by
  obtain ⟨S⟩ := bijPebble_implies_saLevel hwin
  have hE := saLevel_gives_saPseudoExpectation hn hk S
  by_contra hlt
  have hle : π.degree ≤ k - 1 := by omega
  exact sa_pseudoExpectation_blocks_sa_refutation hE π hle

end PNP.AtseriasManevaSAToCountingLogicSandwich
