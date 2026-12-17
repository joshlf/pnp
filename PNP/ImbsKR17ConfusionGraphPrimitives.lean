/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import PNP.ImbsKR17ProgressSpaceCore

/-!
# Confusion-Graph Characterization and Hidden-Stepping Primitives (`Lemmas 6–8`)

Foundational confusion-graph and hidden-execution machinery supporting the space lower bound of:
- Damien Imbs, Petr Kuznetsov, and Thibault Rieutord,
  *Progress-Space Tradeoffs in Single-Writer Memory Implementations*,
  arXiv:1709.01879v2 (primary full-proof source) / *OPODIS 2017*, LIPIcs Vol. 95, pp. 9:1–9:16,
  `https://doi.org/10.4230/LIPIcs.OPODIS.2017.9`.

## Contents

1. **Confusion Predicates and Graph Characterization (`Lemmas 6–8`):**
   - `Confused`: indistinguishability of `P`, tight cardinality `|S| + |P| = n + 1`, two-register
     choice for `Π \ P`, and covering of all strict subsets of `S`.
   - `confused_cond4_iff_connected` (**Lemma 6**), `confused_shrink_proc` (**Lemma 7**), and
     `confused_grow_reg` (**Lemma 8**, `[ImbsKR17-E2]`).
2. **Solo and Hidden Execution Primitives:**
   - Fresh-value solo covering (`solo_until_cover_outside_fresh`) and `{p, p_c}` hidden stepping
     (`hidden_until_poised_outside`, `[ImbsKR17-P2-2]`).
-/

set_option autoImplicit false

namespace PNP.ImbsKR17ConfusionGraphPrimitives

open PNP.IRT22AnonElectionModelCore
open PNP.ChenWei16RegisterModelCore
open PNP.ImbsKR17ProgressSpaceCore

/-! ## Section 1: Confusion Predicates, Connectedness (`Lemma 6`), and Exchange (`Lemmas 7–8`) -/

/-- Confusion predicate `Confused(P, S, D)` (`Section 4.2`): `D` is a nonempty set of reachable
configurations indistinguishable to `P` with `|S| + |P| = n + 1`, where each process outside `P`
covers exactly two distinct registers in `S` across `D` independently of other processes, and
every strict subset of `S` is covered by `Π \ P` in some configuration of `D`. -/
def Confused {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (ids : Fin n → ℕ)
    (P : Finset (Fin n)) (S_reg : Finset (Fin m)) (D : Set (MWMRCfg n m S V)) : Prop :=
  D.Nonempty ∧
  (∀ C ∈ D, MWMRReach A ids C) ∧
  SetIndist D P ∧
  S_reg.card + P.card = n + 1 ∧
  (∀ p ∉ P, ∃ r₁ ∈ S_reg, ∃ r₂ ∈ S_reg, r₁ ≠ r₂ ∧
    ∀ C ∈ D,
      (PoisedWrite A p r₁ C ∧
        ∃ C' ∈ D, ConfigIndist (Finset.univ.erase p) C C' ∧ PoisedWrite A p r₂ C') ∨
      (PoisedWrite A p r₂ C ∧
        ∃ C' ∈ D, ConfigIndist (Finset.univ.erase p) C C' ∧ PoisedWrite A p r₁ C')) ∧
  (∀ R : Finset (Fin m), R ⊂ S_reg → ∃ C ∈ D, Cover A R (Finset.univ \ P) C)

/-- Equivalence between the two-branch Condition 3 formulation and the `Cover` over `{r₁, r₂}`
formulation from Section 4.2. -/
theorem confused_cond3_iff_cover {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (P : Finset (Fin n)) (S_reg : Finset (Fin m)) (D : Set (MWMRCfg n m S V)) :
    (∀ p ∉ P, ∃ r₁ ∈ S_reg, ∃ r₂ ∈ S_reg, r₁ ≠ r₂ ∧
      ∀ C ∈ D,
        (PoisedWrite A p r₁ C ∧
          ∃ C' ∈ D, ConfigIndist (Finset.univ.erase p) C C' ∧ PoisedWrite A p r₂ C') ∨
        (PoisedWrite A p r₂ C ∧
          ∃ C' ∈ D, ConfigIndist (Finset.univ.erase p) C C' ∧ PoisedWrite A p r₁ C')) ↔
    (∀ p ∉ P, ∃ r₁ ∈ S_reg, ∃ r₂ ∈ S_reg, r₁ ≠ r₂ ∧
      ∀ C ∈ D, ∃ r ∈ ({r₁, r₂} : Finset (Fin m)),
        Cover A {r} {p} C ∧
        ∃ C' ∈ D, ConfigIndist (Finset.univ.erase p) C C' ∧
          Cover A (({r₁, r₂} : Finset (Fin m)).erase r) {p} C') := by
  constructor
  · intro h p hp
    obtain ⟨r₁, hr₁, r₂, hr₂, hne, hD⟩ := h p hp
    refine ⟨r₁, hr₁, r₂, hr₂, hne, fun C hC => ?_⟩
    rcases hD C hC with ⟨hpw1, C', hC', hind, hpw2⟩ | ⟨hpw2, C', hC', hind, hpw1⟩
    · refine ⟨r₁, Finset.mem_insert_self _ _, ?_, C', hC', hind, ?_⟩
      · intro x hx; rw [Finset.mem_singleton.1 hx]; exact ⟨p, Finset.mem_singleton_self p, hpw1⟩
      · intro x hx
        have hx' : x = r₂ := by
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with ⟨hne1, rfl | rfl⟩
          · exact False.elim (hne1 rfl)
          · rfl
        subst hx'; exact ⟨p, Finset.mem_singleton_self p, hpw2⟩
    · refine ⟨r₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_, C', hC', hind, ?_⟩
      · intro x hx; rw [Finset.mem_singleton.1 hx]; exact ⟨p, Finset.mem_singleton_self p, hpw2⟩
      · intro x hx
        have hx' : x = r₁ := by
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with ⟨hne2, rfl | rfl⟩
          · rfl
          · exact False.elim (hne2 rfl)
        subst hx'; exact ⟨p, Finset.mem_singleton_self p, hpw1⟩
  · intro h p hp
    obtain ⟨r₁, hr₁, r₂, hr₂, hne, hD⟩ := h p hp
    refine ⟨r₁, hr₁, r₂, hr₂, hne, fun C hC => ?_⟩
    obtain ⟨r, hr, hcov1, C', hC', hind, hcov2⟩ := hD C hC
    obtain ⟨q₁, hq₁, hpw1⟩ := hcov1 r (Finset.mem_singleton_self r)
    rw [Finset.mem_singleton.1 hq₁] at hpw1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hr_eq | hr_eq
    · rw [hr_eq] at hpw1 hcov2
      refine Or.inl ⟨hpw1, C', hC', hind, ?_⟩
      have hr2_mem : r₂ ∈ ({r₁, r₂} : Finset (Fin m)).erase r₁ :=
        Finset.mem_erase.2 ⟨hne.symm, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      obtain ⟨q₂, hq₂, hpw2⟩ := hcov2 r₂ hr2_mem
      rwa [Finset.mem_singleton.1 hq₂] at hpw2
    · rw [hr_eq] at hpw1 hcov2
      refine Or.inr ⟨hpw1, C', hC', hind, ?_⟩
      have hr1_mem : r₁ ∈ ({r₁, r₂} : Finset (Fin m)).erase r₂ :=
        Finset.mem_erase.2 ⟨hne, Finset.mem_insert_self _ _⟩
      obtain ⟨q₂, hq₂, hpw2⟩ := hcov2 r₁ hr1_mem
      rwa [Finset.mem_singleton.1 hq₂] at hpw2

/-- Executing a valid `P`-only schedule `α` from `D` preserves `Confused A ids P S_reg`. -/
theorem Confused.of_onlyOn {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    {ids : Fin n → ℕ} {P : Finset (Fin n)} {S_reg : Finset (Fin m)}
    {D : Set (MWMRCfg n m S V)} (hconf : Confused A ids P S_reg D)
    {C₀ : MWMRCfg n m S V} (hC₀ : C₀ ∈ D) {α : List (SchedStep n Val)}
    (honly : ScheduleOnlyOn P α) (hval : ValidSchedFrom A C₀ α) :
    Confused A ids P S_reg (imageRun A D α) := by
  rcases hconf with ⟨hDne, hreach, hset, hcard, hcond3, hcond4⟩
  obtain ⟨hval_all, hset'⟩ := obs1_only_on_indist A hset hC₀ honly hval
  have hproc_out : ∀ X : MWMRCfg n m S V, ∀ p ∉ P, (runMWMR A X α).proc p = X.proc p := by
    intro X p hp
    exact runMWMR_proc_not_mem A X (fun act ha heq => hp (heq ▸ honly act ha))
  refine ⟨⟨runMWMR A C₀ α, C₀, hC₀, rfl⟩, ?_, hset', hcard, ?_, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    exact (hreach X hX).extend (hval_all X hX)
  · intro p hp
    obtain ⟨r₁, hr₁, r₂, hr₂, hne, hD⟩ := hcond3 p hp
    refine ⟨r₁, hr₁, r₂, hr₂, hne, ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    have hX_p : (runMWMR A X α).proc p = X.proc p := hproc_out X p hp
    rcases hD X hX with ⟨hpw, X', hX', hind, hpw'⟩ | ⟨hpw, X', hX', hind, hpw'⟩
    · refine Or.inl ⟨by simpa [PoisedWrite, hX_p] using hpw,
        runMWMR A X' α, ⟨X', hX', rfl⟩, ?_,
        by simpa [PoisedWrite, hproc_out X' p hp] using hpw'⟩
      have hind_P : ConfigIndist P X X' := hset X hX X' hX'
      have hind_img : ConfigIndist P (runMWMR A X α) (runMWMR A X' α) :=
        hset' _ ⟨X, hX, rfl⟩ _ ⟨X', hX', rfl⟩
      refine ⟨hind_img.1, fun q hq => ?_⟩
      by_cases hqP : q ∈ P
      · exact hind_img.2 q hqP
      · rw [hproc_out X q hqP, hproc_out X' q hqP]
        exact hind.2 q hq
    · refine Or.inr ⟨by simpa [PoisedWrite, hX_p] using hpw,
        runMWMR A X' α, ⟨X', hX', rfl⟩, ?_,
        by simpa [PoisedWrite, hproc_out X' p hp] using hpw'⟩
      have hind_img : ConfigIndist P (runMWMR A X α) (runMWMR A X' α) :=
        hset' _ ⟨X, hX, rfl⟩ _ ⟨X', hX', rfl⟩
      refine ⟨hind_img.1, fun q hq => ?_⟩
      by_cases hqP : q ∈ P
      · exact hind_img.2 q hqP
      · rw [hproc_out X q hqP, hproc_out X' q hqP]
        exact hind.2 q hq
  · intro R hR
    obtain ⟨X, hX, hcov⟩ := hcond4 R hR
    refine ⟨runMWMR A X α, ⟨X, hX, rfl⟩, hcov.of_proc_eq fun q hq => ?_⟩
    exact (hproc_out X q (Finset.mem_sdiff.1 hq).2).symm

/-- **Lemma 6 (`confused_cond4_iff_connected`):** Given `D.Nonempty` and Conditions 1–3 of
confusion for `(P, S_reg, D)`, Condition 4 holds if and only if for every partition `(S₁, S₂)` of
`S_reg` into two nonempty disjoint subsets, some `p ∉ P` may cover a register in `S₁` and a
register in `S₂` across `D`. -/
theorem confused_cond4_iff_connected {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    {P : Finset (Fin n)} {S_reg : Finset (Fin m)} {D : Set (MWMRCfg n m S V)}
    (hDne : D.Nonempty) (hcard : S_reg.card + P.card = n + 1)
    (hcond3 : ∀ p ∉ P, ∃ r₁ ∈ S_reg, ∃ r₂ ∈ S_reg, r₁ ≠ r₂ ∧
      ∀ C ∈ D,
        (PoisedWrite A p r₁ C ∧
          ∃ C' ∈ D, ConfigIndist (Finset.univ.erase p) C C' ∧ PoisedWrite A p r₂ C') ∨
        (PoisedWrite A p r₂ C ∧
          ∃ C' ∈ D, ConfigIndist (Finset.univ.erase p) C C' ∧ PoisedWrite A p r₁ C')) :
    (∀ R : Finset (Fin m), R ⊂ S_reg → ∃ C ∈ D, Cover A R (Finset.univ \ P) C) ↔
    (∀ S₁ S₂ : Finset (Fin m), S₁.Nonempty → S₂.Nonempty →
      S₁ ∪ S₂ = S_reg → Disjoint S₁ S₂ →
      ∃ r₁ ∈ S₁, ∃ r₂ ∈ S₂, ∃ p ∉ P, ∃ D₁ ∈ D, ∃ D₂ ∈ D,
        PoisedWrite A p r₁ D₁ ∧ PoisedWrite A p r₂ D₂) := by
  classical
  constructor
  · intro hcond4 S₁ S₂ hS1ne hS2ne hunion hdisj
    by_contra hnone
    let reg1 : Fin n → Prop := fun p => ∃ r₁ ∈ S₁, ∃ C ∈ D, PoisedWrite A p r₁ C
    let Q₁ : Finset (Fin n) := (Finset.univ \ P).filter reg1
    let Q₂ : Finset (Fin n) := (Finset.univ \ P).filter (fun p => ¬ reg1 p)
    have hQ_union : Q₁.card + Q₂.card = (Finset.univ \ P).card := by
      have hdisjQ : Disjoint Q₁ Q₂ := Finset.disjoint_filter.2 (fun _ _ h1 h2 => h2 h1)
      have hunionQ : Q₁ ∪ Q₂ = Finset.univ \ P := by
        ext p; simp only [Q₁, Q₂, Finset.mem_union, Finset.mem_filter]
        by_cases h : reg1 p <;> simp [h]
      rw [← Finset.card_union_of_disjoint hdisjQ, hunionQ]
    have hP_le : P.card ≤ n := by
      simpa using Finset.card_le_univ P
    have hS_sum : S₁.card + S₂.card = S_reg.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hQ_card : (Finset.univ \ P).card = n - P.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, Fintype.card_fin]
    have hlt_side : Q₁.card < S₁.card ∨ Q₂.card < S₂.card := by omega
    rcases hlt_side with hlt1 | hlt2
    · obtain ⟨r, hr⟩ := hS2ne
      have hrS : r ∈ S_reg := hunion ▸ Finset.mem_union_right S₁ hr
      have hss : S_reg.erase r ⊂ S_reg := Finset.erase_ssubset hrS
      obtain ⟨C, hC, hcov⟩ := hcond4 (S_reg.erase r) hss
      have hcov1 : Cover A S₁ Q₁ C := by
        intro x hx
        have hx_er : x ∈ S_reg.erase r := Finset.mem_erase.2
          ⟨fun heq => Finset.disjoint_left.1 hdisj hx (heq ▸ hr),
           hunion ▸ Finset.mem_union_left S₂ hx⟩
        obtain ⟨p, hp, hpw⟩ := hcov x hx_er
        have hp_notP : p ∉ P := (Finset.mem_sdiff.1 hp).2
        refine ⟨p, Finset.mem_filter.2 ⟨hp, x, hx, C, hC, hpw⟩, hpw⟩
      have hle := hcov1.card_le
      omega
    · obtain ⟨r, hr⟩ := hS1ne
      have hrS : r ∈ S_reg := hunion ▸ Finset.mem_union_left S₂ hr
      have hss : S_reg.erase r ⊂ S_reg := Finset.erase_ssubset hrS
      obtain ⟨C, hC, hcov⟩ := hcond4 (S_reg.erase r) hss
      have hcov2 : Cover A S₂ Q₂ C := by
        intro x hx
        have hx_er : x ∈ S_reg.erase r := Finset.mem_erase.2
          ⟨fun heq => Finset.disjoint_right.1 hdisj hx (heq ▸ hr),
           hunion ▸ Finset.mem_union_right S₁ hx⟩
        obtain ⟨p, hp, hpw⟩ := hcov x hx_er
        have hp_notP : p ∉ P := (Finset.mem_sdiff.1 hp).2
        refine ⟨p, Finset.mem_filter.2 ⟨hp, fun hreg1 => ?_⟩, hpw⟩
        obtain ⟨r₁, hr₁, D₁, hD₁, hpw1⟩ := hreg1
        exact hnone ⟨r₁, hr₁, x, hx, p, hp_notP, D₁, hD₁, C, hC, hpw1, hpw⟩
      have hle := hcov2.card_le
      omega
  · intro hconn R hR
    have hsub : R ⊆ S_reg := hR.subset
    have hdiff_ne : (S_reg \ R).Nonempty := Finset.sdiff_nonempty.2 (fun h => hR.not_subset h)
    obtain ⟨r_miss, hr_miss⟩ := hdiff_ne
    have hr_miss_S : r_miss ∈ S_reg := (Finset.mem_sdiff.1 hr_miss).1
    have hr_miss_nR : r_miss ∉ R := (Finset.mem_sdiff.1 hr_miss).2
    suffices hgrow : ∀ (k : ℕ) (U : Finset (Fin m)) (Q : Finset (Fin n)) (C : MWMRCfg n m S V),
        U ⊆ S_reg → r_miss ∈ U → Q ⊆ Finset.univ \ P → C ∈ D →
        Cover A (U.erase r_miss) Q C →
        (∀ q ∈ Q, ∃ r₁ r₂, r₁ ∈ U ∧ r₂ ∈ U ∧ r₁ ≠ r₂ ∧
          ∀ D₀ ∈ D, PoisedWrite A q r₁ D₀ ∨ PoisedWrite A q r₂ D₀) →
        (S_reg \ U).card ≤ k →
        ∃ C' ∈ D, Cover A (S_reg.erase r_miss) (Finset.univ \ P) C' by
      obtain ⟨C', hC', hcov⟩ := hgrow (S_reg \ {r_miss}).card {r_miss} ∅ hDne.some
        (Finset.singleton_subset_iff.2 hr_miss_S) (Finset.mem_singleton_self r_miss)
        (Finset.empty_subset _) hDne.some_mem
        (fun x hx => by simp at hx) (fun q hq => by simp at hq) le_rfl
      refine ⟨C', hC', fun r hr => hcov r (Finset.mem_erase.2 ⟨fun heq => hr_miss_nR (heq ▸ hr), hsub hr⟩)⟩
    intro k
    induction k with
    | zero =>
        intro U Q C hUS _ hQP hC hcov _ hk
        have hdiff_e : S_reg \ U = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hk)
        have hSU : S_reg ⊆ U := Finset.sdiff_eq_empty_iff_subset.1 hdiff_e
        have heq : U = S_reg := Finset.Subset.antisymm hUS hSU
        subst heq
        refine ⟨C, hC, fun r hr => ?_⟩
        obtain ⟨p, hp, hpw⟩ := hcov r hr
        exact ⟨p, hQP hp, hpw⟩
    | succ k ih =>
        intro U Q C hUS hrU hQP hC hcov hQregs hk
        by_cases hfull : S_reg \ U = ∅
        · have heq : U = S_reg := Finset.Subset.antisymm hUS (Finset.sdiff_eq_empty_iff_subset.1 hfull)
          subst heq
          refine ⟨C, hC, fun r hr => ?_⟩
          obtain ⟨p, hp, hpw⟩ := hcov r hr
          exact ⟨p, hQP hp, hpw⟩
        · have hS2ne : (S_reg \ U).Nonempty := Finset.nonempty_iff_ne_empty.2 hfull
          have hS1ne : U.Nonempty := ⟨r_miss, hrU⟩
          have hunion : U ∪ (S_reg \ U) = S_reg := Finset.union_sdiff_of_subset hUS
          have hdisj : Disjoint U (S_reg \ U) := disjoint_sdiff_self_right
          obtain ⟨r₁, hr₁, r₂, hr₂, q, hqP, D₁, hD₁, D₂, hD₂, hpw1, hpw2⟩ :=
            hconn U (S_reg \ U) hS1ne hS2ne hunion hdisj
          have hr2_S : r₂ ∈ S_reg := (Finset.mem_sdiff.1 hr₂).1
          have hr2_nU : r₂ ∉ U := (Finset.mem_sdiff.1 hr₂).2
          have hq_nQ : q ∉ Q := by
            intro hqQ
            obtain ⟨a, b, haU, hbU, _, hD_ab⟩ := hQregs q hqQ
            rcases hD_ab D₂ hD₂ with hpwa | hpwb
            · exact hr2_nU (poisedWrite_unique_reg hpw2 hpwa ▸ haU)
            · exact hr2_nU (poisedWrite_unique_reg hpw2 hpwb ▸ hbU)
          obtain ⟨a, _, b, _, hab, hD_q⟩ := hcond3 q hqP
          have hpair1 : r₁ = a ∨ r₁ = b := by
            rcases hD_q D₁ hD₁ with ⟨hpwa, _⟩ | ⟨hpwb, _⟩
            · exact Or.inl (poisedWrite_unique_reg hpw1 hpwa)
            · exact Or.inr (poisedWrite_unique_reg hpw1 hpwb)
          have hpair2 : r₂ = a ∨ r₂ = b := by
            rcases hD_q D₂ hD₂ with ⟨hpwa, _⟩ | ⟨hpwb, _⟩
            · exact Or.inl (poisedWrite_unique_reg hpw2 hpwa)
            · exact Or.inr (poisedWrite_unique_reg hpw2 hpwb)
          have hne_12 : r₁ ≠ r₂ := fun heq => hr2_nU (heq ▸ hr₁)
          have hex_C' : ∃ C' ∈ D, PoisedWrite A q r₂ C' ∧ ConfigIndist (Finset.univ.erase q) C C' := by
            rcases hD_q C hC with ⟨hpwa, C₂, hC₂, hind, hpwb⟩ | ⟨hpwb, C₂, hC₂, hind, hpwa⟩
            · rcases hpair2 with rfl | rfl
              · exact ⟨C, hC, hpwa, ConfigIndist.refl _ _⟩
              · exact ⟨C₂, hC₂, hpwb, hind⟩
            · rcases hpair2 with rfl | rfl
              · exact ⟨C₂, hC₂, hpwa, hind⟩
              · exact ⟨C, hC, hpwb, ConfigIndist.refl _ _⟩
          obtain ⟨C', hC', hpw_C', hind_C'⟩ := hex_C'
          have hcov_C' : Cover A ((insert r₂ U).erase r_miss) (insert q Q) C' := by
            intro r hr
            have hr_in : r = r₂ ∨ r ∈ U.erase r_miss := by
              simp only [Finset.mem_erase, Finset.mem_insert] at hr
              rcases hr with ⟨hne, rfl | hrU'⟩
              · exact Or.inl rfl
              · exact Or.inr (Finset.mem_erase.2 ⟨hne, hrU'⟩)
            rcases hr_in with rfl | hrU'
            · exact ⟨q, Finset.mem_insert_self _ _, hpw_C'⟩
            · obtain ⟨p, hpQ, hpw_p⟩ := hcov r hrU'
              have hpq : p ≠ q := fun heq => hq_nQ (heq ▸ hpQ)
              refine ⟨p, Finset.mem_insert_of_mem hpQ, ?_⟩
              have hpeq := hind_C'.2 p (Finset.mem_erase.2 ⟨hpq, Finset.mem_univ p⟩)
              simpa [PoisedWrite, hpeq] using hpw_p
          have hQregs' : ∀ p ∈ insert q Q, ∃ x y, x ∈ insert r₂ U ∧ y ∈ insert r₂ U ∧ x ≠ y ∧
              ∀ D₀ ∈ D, PoisedWrite A p x D₀ ∨ PoisedWrite A p y D₀ := by
            intro p hp
            rcases Finset.mem_insert.1 hp with rfl | hpQ
            · refine ⟨a, b, ?_, ?_, hab, fun D₀ hD₀ => ?_⟩
              · rcases hpair1 with ha1 | hb1
                · exact Finset.mem_insert_of_mem (ha1 ▸ hr₁)
                · rcases hpair2 with ha2 | hb2
                  · exact Finset.mem_insert_self _ _ |> fun h => ha2 ▸ h
                  · exact False.elim (hne_12 (hb1.trans hb2.symm))
              · rcases hpair1 with ha1 | hb1
                · rcases hpair2 with ha2 | hb2
                  · exact False.elim (hne_12 (ha1.trans ha2.symm))
                  · exact hb2 ▸ Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (hb1 ▸ hr₁)
              · rcases hD_q D₀ hD₀ with ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact Or.inl h1; exact Or.inr h2]
            · obtain ⟨x, y, hxU, hyU, hxy, hD_p⟩ := hQregs p hpQ
              exact ⟨x, y, Finset.mem_insert_of_mem hxU, Finset.mem_insert_of_mem hyU, hxy, hD_p⟩
          have hcard_lt : (S_reg \ insert r₂ U).card ≤ k := by
            have heq_sd : S_reg \ insert r₂ U = (S_reg \ U).erase r₂ := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
            rw [heq_sd, Finset.card_erase_of_mem hr₂]
            omega
          exact ih (insert r₂ U) (insert q Q) C' (Finset.insert_subset_iff.2 ⟨hr2_S, hUS⟩)
            (Finset.mem_insert_of_mem hrU)
            (Finset.insert_subset_iff.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ q, hqP⟩, hQP⟩)
            hC' hcov_C' hQregs' hcard_lt

/-- **Lemma 7 (`confused_shrink_proc`):** Whenever `P ⊂ Finset.univ`, there exist `p_c ∉ P` and
`r_c ∈ S_reg` such that for any `C ∈ D`, restricting to configurations indistinguishable to `p_c`
from `C` yields `Confused A ids (insert p_c P) (S_reg.erase r_c) D'`. -/
theorem confused_shrink_proc {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    {ids : Fin n → ℕ} {P : Finset (Fin n)} {S_reg : Finset (Fin m)}
    {D : Set (MWMRCfg n m S V)} (hconf : Confused A ids P S_reg D)
    (hP_ss : P ⊂ Finset.univ) :
    ∃ p_c ∈ Finset.univ \ P, ∃ r_c ∈ S_reg, ∀ C ∈ D, ∃ D' ⊆ D,
      C ∈ D' ∧ Confused A ids (insert p_c P) (S_reg.erase r_c) D' := by
  classical
  rcases hconf with ⟨hDne, hreach, hset, hcard, hcond3, hcond4⟩
  have hP_card_lt : P.card < n := by
    simpa using Finset.card_lt_card hP_ss
  have hS_ge2 : 2 ≤ S_reg.card := by omega
  let covProcs : Fin m → Finset (Fin n) := fun r =>
    (Finset.univ \ P).filter (fun p => ∃ C ∈ D, PoisedWrite A p r C)
  have hsum_eq : ∑ r ∈ S_reg, (covProcs r).card = 2 * (Finset.univ \ P).card := by
    have hsum1 : ∑ r ∈ S_reg, (covProcs r).card =
        ∑ p ∈ Finset.univ \ P, (S_reg.filter (fun r => p ∈ covProcs r)).card := by
      simp only [covProcs, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun r hr => ?_
      simp [Finset.mem_filter, hp]
    rw [hsum1]
    have htwo : ∀ p ∈ Finset.univ \ P, (S_reg.filter (fun r => p ∈ covProcs r)).card = 2 := by
      intro p hp
      have hpP : p ∉ P := (Finset.mem_sdiff.1 hp).2
      obtain ⟨r₁, hr₁, r₂, hr₂, hne, hDp⟩ := hcond3 p hpP
      have hfilt : S_reg.filter (fun r => p ∈ covProcs r) = {r₁, r₂} := by
        ext r
        simp only [covProcs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, _, C, hC, hpw⟩
          rcases hDp C hC with ⟨hpw1, _⟩ | ⟨hpw2, _⟩
          · exact Or.inl (poisedWrite_unique_reg hpw hpw1)
          · exact Or.inr (poisedWrite_unique_reg hpw hpw2)
        · rintro (rfl | rfl)
          · refine ⟨hr₁, hp, ?_⟩
            rcases hDp hDne.some hDne.some_mem with ⟨h1, _⟩ | ⟨_, C', hC', _, h1⟩
            · exact ⟨hDne.some, hDne.some_mem, h1⟩
            · exact ⟨C', hC', h1⟩
          · refine ⟨hr₂, hp, ?_⟩
            rcases hDp hDne.some hDne.some_mem with ⟨_, C', hC', _, h2⟩ | ⟨h2, _⟩
            · exact ⟨C', hC', h2⟩
            · exact ⟨hDne.some, hDne.some_mem, h2⟩
      rw [hfilt, Finset.card_pair hne]
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcov_ge1 : ∀ r ∈ S_reg, 1 ≤ (covProcs r).card := by
    intro r hr
    have hss : ({r} : Finset (Fin m)) ⊂ S_reg :=
      Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hr,
        fun h => by have := congrArg Finset.card h; simp at this; omega⟩
    obtain ⟨C, hC, hcov⟩ := hcond4 {r} hss
    obtain ⟨p, hp, hpw⟩ := hcov r (Finset.mem_singleton_self r)
    exact Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, C, hC, hpw⟩⟩
  have hrc_ex : ∃ r_c ∈ S_reg, (covProcs r_c).card < 2 := by
    by_contra hge2
    push Not at hge2
    have hle : 2 * S_reg.card ≤ ∑ r ∈ S_reg, (covProcs r).card := by
      have h1 : ∑ _r ∈ S_reg, 2 ≤ ∑ r ∈ S_reg, (covProcs r).card := Finset.sum_le_sum hge2
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using h1
    rw [hsum_eq, Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ,
      Fintype.card_fin] at hle
    omega
  obtain ⟨r_c, hr_c, hlt2⟩ := hrc_ex
  have hcard_one : (covProcs r_c).card = 1 := by
    have := hcov_ge1 r_c hr_c
    omega
  obtain ⟨p_c, hp_c_eq⟩ := Finset.card_eq_one.1 hcard_one
  have hp_c_mem : p_c ∈ covProcs r_c := by rw [hp_c_eq]; exact Finset.mem_singleton_self _
  have hp_c_diff : p_c ∈ Finset.univ \ P := (Finset.mem_filter.1 hp_c_mem).1
  have hp_c_nP : p_c ∉ P := (Finset.mem_sdiff.1 hp_c_diff).2
  have hpc_unique : ∀ p ∉ P, p ≠ p_c → ∀ C ∈ D, ¬ PoisedWrite A p r_c C := by
    intro p hpP hpne C hC hpw
    have hmem : p ∈ covProcs r_c :=
      Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ p, hpP⟩, C, hC, hpw⟩
    rw [hp_c_eq, Finset.mem_singleton] at hmem
    exact hpne hmem
  refine ⟨p_c, hp_c_diff, r_c, hr_c, fun C hC => ?_⟩
  let D_c : Set (MWMRCfg n m S V) := {X ∈ D | ConfigIndist (insert p_c P) C X}
  have hD_c_sub : D_c ⊆ D := fun _ h => h.1
  have hC_mem : C ∈ D_c := ⟨hC, ConfigIndist.refl _ _⟩
  have hset' : SetIndist D_c (insert p_c P) := by
    rintro X ⟨_, hX⟩ Y ⟨_, hY⟩
    exact hX.symm.trans hY
  have hcard' : (S_reg.erase r_c).card + (insert p_c P).card = n + 1 := by
    rw [Finset.card_erase_of_mem hr_c, Finset.card_insert_of_notMem hp_c_nP]
    omega
  have hcond3' : ∀ p ∉ insert p_c P, ∃ r₁ ∈ S_reg.erase r_c, ∃ r₂ ∈ S_reg.erase r_c, r₁ ≠ r₂ ∧
      ∀ D₁ ∈ D_c,
        (PoisedWrite A p r₁ D₁ ∧
          ∃ D₂ ∈ D_c, ConfigIndist (Finset.univ.erase p) D₁ D₂ ∧ PoisedWrite A p r₂ D₂) ∨
        (PoisedWrite A p r₂ D₁ ∧
          ∃ D₂ ∈ D_c, ConfigIndist (Finset.univ.erase p) D₁ D₂ ∧ PoisedWrite A p r₁ D₂) := by
    intro p hp
    have hp_ne : p ≠ p_c := fun h => hp (Finset.mem_insert.2 (Or.inl h))
    have hp_nP : p ∉ P := fun h => hp (Finset.mem_insert_of_mem h)
    obtain ⟨r₁, hr₁, r₂, hr₂, hne, hDp⟩ := hcond3 p hp_nP
    have hr1_ne : r₁ ≠ r_c := by
      rintro rfl
      rcases hDp C hC with ⟨h1, _⟩ | ⟨_, D₂, hD₂, _, h1⟩
      · exact hpc_unique p hp_nP hp_ne C hC h1
      · exact hpc_unique p hp_nP hp_ne D₂ hD₂ h1
    have hr2_ne : r₂ ≠ r_c := by
      rintro rfl
      rcases hDp C hC with ⟨_, D₂, hD₂, _, h2⟩ | ⟨h2, _⟩
      · exact hpc_unique p hp_nP hp_ne D₂ hD₂ h2
      · exact hpc_unique p hp_nP hp_ne C hC h2
    refine ⟨r₁, Finset.mem_erase.2 ⟨hr1_ne, hr₁⟩, r₂, Finset.mem_erase.2 ⟨hr2_ne, hr₂⟩, hne, ?_⟩
    rintro D₁ ⟨hD₁, hind₁⟩
    have lift_D2 : ∀ (D₂ : MWMRCfg n m S V), D₂ ∈ D →
        ConfigIndist (Finset.univ.erase p) D₁ D₂ → D₂ ∈ D_c := fun D₂ hD₂ hind12 => by
      refine ⟨hD₂, hind₁.1.trans hind12.1, fun q hq => ?_⟩
      rcases Finset.mem_insert.1 hq with hq_eq | hqP
      · rw [hq_eq]
        exact (hind₁.2 p_c (Finset.mem_insert_self _ _)).trans
          (hind12.2 p_c (Finset.mem_erase.2 ⟨hp_ne.symm, Finset.mem_univ _⟩))
      · exact (hset C hC D₂ hD₂).2 q hqP
    rcases hDp D₁ hD₁ with ⟨h1, D₂, hD₂, hind12, h2⟩ | ⟨h2, D₂, hD₂, hind12, h1⟩
    · exact Or.inl ⟨h1, D₂, lift_D2 D₂ hD₂ hind12, hind12, h2⟩
    · exact Or.inr ⟨h2, D₂, lift_D2 D₂ hD₂ hind12, hind12, h1⟩
  have hcond4' : ∀ R : Finset (Fin m), R ⊂ S_reg.erase r_c →
      ∃ X ∈ D_c, Cover A R (Finset.univ \ insert p_c P) X := by
    rw [confused_cond4_iff_connected A ⟨C, hC_mem⟩ hcard' hcond3']
    intro S₁ S₂ hS1ne hS2ne hunion hdisj
    have hconn := (confused_cond4_iff_connected A hDne hcard hcond3).1 hcond4
    have hr_nS1 : r_c ∉ S₁ := fun h =>
      (Finset.mem_erase.1 (hunion ▸ Finset.mem_union_left S₂ h)).1 rfl
    have hr_nS2 : r_c ∉ S₂ := fun h =>
      (Finset.mem_erase.1 (hunion ▸ Finset.mem_union_right S₁ h)).1 rfl
    have hunion1 : insert r_c S₁ ∪ S₂ = S_reg := by
      rw [Finset.insert_union, hunion, Finset.insert_erase hr_c]
    have hdisj1 : Disjoint (insert r_c S₁) S₂ :=
      Finset.disjoint_insert_left.2 ⟨hr_nS2, hdisj⟩
    have hunion2 : S₁ ∪ insert r_c S₂ = S_reg := by
      rw [Finset.union_insert, hunion, Finset.insert_erase hr_c]
    have hdisj2 : Disjoint S₁ (insert r_c S₂) :=
      Finset.disjoint_insert_right.2 ⟨hr_nS1, hdisj⟩
    obtain ⟨a₁, ha₁, b₁, hb₁, p₁, hp1P, D₁, hD₁, D₁', hD₁', hpw_a1, hpw_b1⟩ :=
      hconn (insert r_c S₁) S₂ (Finset.insert_nonempty _ _) hS2ne hunion1 hdisj1
    obtain ⟨a₂, ha₂, b₂, hb₂, p₂, hp2P, D₂, hD₂, D₂', hD₂', hpw_a2, hpw_b2⟩ :=
      hconn S₁ (insert r_c S₂) hS1ne (Finset.insert_nonempty _ _) hunion2 hdisj2
    have lift_pair : ∀ (p : Fin n) (a b : Fin m), p ∉ insert p_c P → a ∈ S₁ → b ∈ S₂ →
        (∃ E₁ ∈ D, PoisedWrite A p a E₁) → (∃ E₂ ∈ D, PoisedWrite A p b E₂) →
        ∃ r₁ ∈ S₁, ∃ r₂ ∈ S₂, ∃ q ∉ insert p_c P, ∃ X₁ ∈ D_c, ∃ X₂ ∈ D_c,
          PoisedWrite A q r₁ X₁ ∧ PoisedWrite A q r₂ X₂ := by
      intro p a b hp ha hb ⟨E₁, hE₁, hpwE₁⟩ ⟨E₂, hE₂, hpwE₂⟩
      obtain ⟨r₁, _, r₂, _, hne12, hD_dc⟩ := hcond3' p hp
      have hp_nP : p ∉ P := fun h => hp (Finset.mem_insert_of_mem h)
      obtain ⟨u₁, _, u₂, _, _, hD_d⟩ := hcond3 p hp_nP
      have ha_eq : a = u₁ ∨ a = u₂ := by
        rcases hD_d E₁ hE₁ with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inl (poisedWrite_unique_reg hpwE₁ h1)
        · exact Or.inr (poisedWrite_unique_reg hpwE₁ h2)
      have hb_eq : b = u₁ ∨ b = u₂ := by
        rcases hD_d E₂ hE₂ with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inl (poisedWrite_unique_reg hpwE₂ h1)
        · exact Or.inr (poisedWrite_unique_reg hpwE₂ h2)
      have hab_ne : a ≠ b := fun heq => Finset.disjoint_left.1 hdisj ha (heq ▸ hb)
      have mem_u : ∀ {r : Fin m} {E : MWMRCfg n m S V}, E ∈ D → PoisedWrite A p r E →
          r = u₁ ∨ r = u₂ := fun {r} {E} hE hpw => by
        rcases hD_d E hE with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inl (poisedWrite_unique_reg hpw h1)
        · exact Or.inr (poisedWrite_unique_reg hpw h2)
      have hr1_u : r₁ = u₁ ∨ r₁ = u₂ := by
        rcases hD_dc C hC_mem with ⟨hc1, _⟩ | ⟨_, X', hX', _, hc1⟩
        · exact mem_u hC hc1
        · exact mem_u (hD_c_sub hX') hc1
      have hr2_u : r₂ = u₁ ∨ r₂ = u₂ := by
        rcases hD_dc C hC_mem with ⟨_, X', hX', _, hc2⟩ | ⟨hc2, _⟩
        · exact mem_u (hD_c_sub hX') hc2
        · exact mem_u hC hc2
      have lift_r : ∀ {x : Fin m}, x = r₁ ∨ x = r₂ → ∃ X ∈ D_c, PoisedWrite A p x X := by
        intro x hx
        rcases hD_dc C hC_mem with ⟨hc1, X', hX', _, hc2⟩ | ⟨hc2, X', hX', _, hc1⟩
        · rcases hx with rfl | rfl
          · exact ⟨C, hC_mem, hc1⟩
          · exact ⟨X', hX', hc2⟩
        · rcases hx with rfl | rfl
          · exact ⟨X', hX', hc1⟩
          · exact ⟨C, hC_mem, hc2⟩
      have lift_side : ∀ {x : Fin m}, x = u₁ ∨ x = u₂ → ∃ X ∈ D_c, PoisedWrite A p x X := by
        intro x hx
        apply lift_r
        rcases hx with hxu | hxu <;> rcases hr1_u with hr1u | hr1u <;> rcases hr2_u with hr2u | hr2u <;>
          first
          | exact False.elim (hne12 (hr1u.trans hr2u.symm))
          | exact Or.inl (hxu.trans hr1u.symm)
          | exact Or.inr (hxu.trans hr2u.symm)
      obtain ⟨X₁, hX₁, hpwX₁⟩ := lift_side ha_eq
      obtain ⟨X₂, hX₂, hpwX₂⟩ := lift_side hb_eq
      exact ⟨a, ha, b, hb, p, hp, X₁, hX₁, X₂, hX₂, hpwX₁, hpwX₂⟩
    by_cases hp1 : p₁ = p_c
    · by_cases hp2 : p₂ = p_c
      · exfalso
        rw [hp1] at hpw_b1
        rw [hp2] at hpw_a2
        obtain ⟨u₁, _, u₂, _, _, hD_pc⟩ := hcond3 p_c hp_c_nP
        have hmem_pc : ∀ {r : Fin m} {E : MWMRCfg n m S V}, E ∈ D → PoisedWrite A p_c r E →
            r = u₁ ∨ r = u₂ := fun {r} {E} hE hpw => by
          rcases hD_pc E hE with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact Or.inl (poisedWrite_unique_reg hpw h1)
          · exact Or.inr (poisedWrite_unique_reg hpw h2)
        have hm_rc : r_c ∈ ({u₁, u₂} : Finset (Fin m)) := by
          obtain ⟨E0, hE0, hpw0⟩ := (Finset.mem_filter.1 hp_c_mem).2
          rcases hmem_pc hE0 hpw0 with h | h <;> simp [h]
        have hm_b1 : b₁ ∈ ({u₁, u₂} : Finset (Fin m)) := by
          rcases hmem_pc hD₁' hpw_b1 with h | h <;> simp [h]
        have hm_a2 : a₂ ∈ ({u₁, u₂} : Finset (Fin m)) := by
          rcases hmem_pc hD₂ hpw_a2 with h | h <;> simp [h]
        have hne_rc_b1 : r_c ≠ b₁ := fun h => hr_nS2 (h ▸ hb₁)
        have hne_rc_a2 : r_c ≠ a₂ := fun h => hr_nS1 (h ▸ ha₂)
        have hne_b1_a2 : b₁ ≠ a₂ := fun h => Finset.disjoint_right.1 hdisj hb₁ (h ▸ ha₂)
        have hsub3 : ({r_c, b₁, a₂} : Finset (Fin m)) ⊆ {u₁, u₂} := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hcard3 : 3 ≤ ({r_c, b₁, a₂} : Finset (Fin m)).card := by
          rw [Finset.card_insert_of_notMem (by simp [hne_rc_b1, hne_rc_a2]),
              Finset.card_pair hne_b1_a2]
        have hle2 : ({u₁, u₂} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
        have := Finset.card_le_card hsub3
        omega
      · have hp2' : p₂ ∉ insert p_c P := fun h =>
          (Finset.mem_insert.1 h).elim hp2 hp2P
        have hb2_ne : b₂ ≠ r_c := fun h => hpc_unique p₂ hp2P hp2 D₂' hD₂' (h ▸ hpw_b2)
        have hb2' : b₂ ∈ S₂ := (Finset.mem_insert.1 hb₂).elim (fun h => absurd h hb2_ne) id
        exact lift_pair p₂ a₂ b₂ hp2' ha₂ hb2' ⟨D₂, hD₂, hpw_a2⟩ ⟨D₂', hD₂', hpw_b2⟩
    · have hp1' : p₁ ∉ insert p_c P := fun h =>
        (Finset.mem_insert.1 h).elim hp1 hp1P
      have ha1_ne : a₁ ≠ r_c := fun h => hpc_unique p₁ hp1P hp1 D₁ hD₁ (h ▸ hpw_a1)
      have ha1' : a₁ ∈ S₁ := (Finset.mem_insert.1 ha₁).elim (fun h => absurd h ha1_ne) id
      exact lift_pair p₁ a₁ b₁ hp1' ha1' hb₁ ⟨D₁, hD₁, hpw_a1⟩ ⟨D₁', hD₁', hpw_b1⟩
  exact ⟨D_c, hD_c_sub, hC_mem, ⟨C, hC_mem⟩, fun X hX => hreach X (hD_c_sub hX),
    hset', hcard', hcond3', hcond4'⟩

/-- **Lemma 8 (`confused_grow_reg`, `[ImbsKR17-E2]`):** For any `P ⊆ Finset.univ` (non-strict),
`p ∈ P`, `r₁ ∈ S_reg`, `r₂ ∉ S_reg`, and `P`-only valid schedules `α₁, α₂` from `C ∈ D` yielding
`(Finset.univ.erase p)`-indistinguishable configurations where `p` covers `r₁` and `r₂`, we have
`Confused A ids (P.erase p) (insert r₂ S_reg) (imageRun A D α₁ ∪ imageRun A D α₂)`. -/
theorem confused_grow_reg {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    {ids : Fin n → ℕ} {P : Finset (Fin n)} {S_reg : Finset (Fin m)}
    {D : Set (MWMRCfg n m S V)} (hconf : Confused A ids P S_reg D)
    {C : MWMRCfg n m S V} (hC : C ∈ D) {p : Fin n} (hpP : p ∈ P)
    {r₁ r₂ : Fin m} (hr₁ : r₁ ∈ S_reg) (hr₂ : r₂ ∉ S_reg)
    {α₁ α₂ : List (SchedStep n Val)}
    (honly1 : ScheduleOnlyOn P α₁) (honly2 : ScheduleOnlyOn P α₂)
    (hval1 : ValidSchedFrom A C α₁) (hval2 : ValidSchedFrom A C α₂)
    (hind12 : ConfigIndist (Finset.univ.erase p) (runMWMR A C α₁) (runMWMR A C α₂))
    (hpw1 : PoisedWrite A p r₁ (runMWMR A C α₁))
    (hpw2 : PoisedWrite A p r₂ (runMWMR A C α₂)) :
    Confused A ids (P.erase p) (insert r₂ S_reg) (imageRun A D α₁ ∪ imageRun A D α₂) := by
  classical
  rcases hconf with ⟨hDne, hreach, hset, hcard, hcond3, hcond4⟩
  obtain ⟨hval_all1, hset1⟩ := obs1_only_on_indist A hset hC honly1 hval1
  obtain ⟨hval_all2, hset2⟩ := obs1_only_on_indist A hset hC honly2 hval2
  let D' : Set (MWMRCfg n m S V) := imageRun A D α₁ ∪ imageRun A D α₂
  have hD'ne : D'.Nonempty := ⟨runMWMR A C α₁, Or.inl ⟨C, hC, rfl⟩⟩
  have hreach' : ∀ X ∈ D', MWMRReach A ids X := by
    rintro _ (⟨X, hX, rfl⟩ | ⟨X, hX, rfl⟩)
    · exact (hreach X hX).extend (hval_all1 X hX)
    · exact (hreach X hX).extend (hval_all2 X hX)
  have hset' : SetIndist D' (P.erase p) := by
    have hind_er : ConfigIndist (P.erase p) (runMWMR A C α₁) (runMWMR A C α₂) :=
      hind12.mono (fun q hq => Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hq).1, Finset.mem_univ q⟩)
    rintro X (⟨X₀, hX₀, rfl⟩ | ⟨X₀, hX₀, rfl⟩) Y (⟨Y₀, hY₀, rfl⟩ | ⟨Y₀, hY₀, rfl⟩)
    · exact (hset1 _ ⟨X₀, hX₀, rfl⟩ _ ⟨Y₀, hY₀, rfl⟩).mono (Finset.erase_subset p P)
    · exact ((hset1 _ ⟨X₀, hX₀, rfl⟩ _ ⟨C, hC, rfl⟩).mono (Finset.erase_subset p P)).trans
        (hind_er.trans ((hset2 _ ⟨C, hC, rfl⟩ _ ⟨Y₀, hY₀, rfl⟩).mono (Finset.erase_subset p P)))
    · exact ((hset2 _ ⟨X₀, hX₀, rfl⟩ _ ⟨C, hC, rfl⟩).mono (Finset.erase_subset p P)).trans
        (hind_er.symm.trans ((hset1 _ ⟨C, hC, rfl⟩ _ ⟨Y₀, hY₀, rfl⟩).mono (Finset.erase_subset p P)))
    · exact (hset2 _ ⟨X₀, hX₀, rfl⟩ _ ⟨Y₀, hY₀, rfl⟩).mono (Finset.erase_subset p P)
  have hcard' : (insert r₂ S_reg).card + (P.erase p).card = n + 1 := by
    rw [Finset.card_insert_of_notMem hr₂, Finset.card_erase_of_mem hpP]
    have hpos : 1 ≤ P.card := Finset.card_pos.2 ⟨p, hpP⟩
    omega
  have hproc_out : ∀ {X : MWMRCfg n m S V} {q : Fin n} {α : List (SchedStep n Val)},
      ScheduleOnlyOn P α → q ∉ P → (runMWMR A X α).proc q = X.proc q := by
    intro X q α honly hq
    exact runMWMR_proc_not_mem A X (fun act ha heq => hq (heq ▸ honly act ha))
  have hcond3' : ∀ q ∉ P.erase p, ∃ a ∈ insert r₂ S_reg, ∃ b ∈ insert r₂ S_reg, a ≠ b ∧
      ∀ X ∈ D',
        (PoisedWrite A q a X ∧
          ∃ Y ∈ D', ConfigIndist (Finset.univ.erase q) X Y ∧ PoisedWrite A q b Y) ∨
        (PoisedWrite A q b X ∧
          ∃ Y ∈ D', ConfigIndist (Finset.univ.erase q) X Y ∧ PoisedWrite A q a Y) := by
    intro q hq
    by_cases hqp : q = p
    · subst hqp
      have hr12_ne : r₁ ≠ r₂ := fun heq => hr₂ (heq ▸ hr₁)
      refine ⟨r₁, Finset.mem_insert_of_mem hr₁, r₂, Finset.mem_insert_self _ _, hr12_ne, ?_⟩
      have hind_pair : ∀ X₀ ∈ D,
          ConfigIndist (Finset.univ.erase q) (runMWMR A X₀ α₁) (runMWMR A X₀ α₂) := by
        intro X₀ hX₀
        have h1C := hset1 _ ⟨X₀, hX₀, rfl⟩ _ ⟨C, hC, rfl⟩
        have h2C := hset2 _ ⟨X₀, hX₀, rfl⟩ _ ⟨C, hC, rfl⟩
        refine ⟨h1C.1.trans (hind12.1.trans h2C.1.symm), fun s hs => ?_⟩
        by_cases hsP : s ∈ P
        · exact (h1C.2 s hsP).trans
            ((hind12.2 s (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hs).1, Finset.mem_univ s⟩)).trans
              (h2C.2 s hsP).symm)
        · rw [hproc_out honly1 hsP, hproc_out honly2 hsP]
      rintro _ (⟨X₀, hX₀, rfl⟩ | ⟨X₀, hX₀, rfl⟩)
      · have h1C := (hset1 _ ⟨X₀, hX₀, rfl⟩ _ ⟨C, hC, rfl⟩).2 q hpP
        have h2C := (hset2 _ ⟨X₀, hX₀, rfl⟩ _ ⟨C, hC, rfl⟩).2 q hpP
        refine Or.inl ⟨by simpa [PoisedWrite, h1C] using hpw1,
          runMWMR A X₀ α₂, Or.inr ⟨X₀, hX₀, rfl⟩, hind_pair X₀ hX₀,
          by simpa [PoisedWrite, h2C] using hpw2⟩
      · have h1C := (hset1 _ ⟨X₀, hX₀, rfl⟩ _ ⟨C, hC, rfl⟩).2 q hpP
        have h2C := (hset2 _ ⟨X₀, hX₀, rfl⟩ _ ⟨C, hC, rfl⟩).2 q hpP
        refine Or.inr ⟨by simpa [PoisedWrite, h2C] using hpw2,
          runMWMR A X₀ α₁, Or.inl ⟨X₀, hX₀, rfl⟩, (hind_pair X₀ hX₀).symm,
          by simpa [PoisedWrite, h1C] using hpw1⟩
    · have hqP : q ∉ P := fun h => hq (Finset.mem_erase.2 ⟨hqp, h⟩)
      obtain ⟨a, ha, b, hb, hab, hDq⟩ := hcond3 q hqP
      refine ⟨a, Finset.mem_insert_of_mem ha, b, Finset.mem_insert_of_mem hb, hab, ?_⟩
      have lift_same : ∀ {α : List (SchedStep n Val)} (honly : ScheduleOnlyOn P α)
          (hsetα : SetIndist (imageRun A D α) P) {X₀ Y₀ : MWMRCfg n m S V},
          X₀ ∈ D → Y₀ ∈ D → ConfigIndist (Finset.univ.erase q) X₀ Y₀ →
          ConfigIndist (Finset.univ.erase q) (runMWMR A X₀ α) (runMWMR A Y₀ α) := by
        intro α honly hsetα X₀ Y₀ hX₀ hY₀ hind
        have hXY := hsetα _ ⟨X₀, hX₀, rfl⟩ _ ⟨Y₀, hY₀, rfl⟩
        refine ⟨hXY.1, fun s hs => ?_⟩
        by_cases hsP : s ∈ P
        · exact hXY.2 s hsP
        · rw [hproc_out honly hsP, hproc_out honly hsP]
          exact hind.2 s hs
      rintro _ (⟨X₀, hX₀, rfl⟩ | ⟨X₀, hX₀, rfl⟩)
      · have hqeq := hproc_out (X := X₀) honly1 hqP
        rcases hDq X₀ hX₀ with ⟨h1, Y₀, hY₀, hind, h2⟩ | ⟨h2, Y₀, hY₀, hind, h1⟩
        · exact Or.inl ⟨by simpa [PoisedWrite, hqeq] using h1,
            runMWMR A Y₀ α₁, Or.inl ⟨Y₀, hY₀, rfl⟩,
            lift_same honly1 hset1 hX₀ hY₀ hind,
            by simpa [PoisedWrite, hproc_out honly1 hqP] using h2⟩
        · exact Or.inr ⟨by simpa [PoisedWrite, hqeq] using h2,
            runMWMR A Y₀ α₁, Or.inl ⟨Y₀, hY₀, rfl⟩,
            lift_same honly1 hset1 hX₀ hY₀ hind,
            by simpa [PoisedWrite, hproc_out honly1 hqP] using h1⟩
      · have hqeq := hproc_out (X := X₀) honly2 hqP
        rcases hDq X₀ hX₀ with ⟨h1, Y₀, hY₀, hind, h2⟩ | ⟨h2, Y₀, hY₀, hind, h1⟩
        · exact Or.inl ⟨by simpa [PoisedWrite, hqeq] using h1,
            runMWMR A Y₀ α₂, Or.inr ⟨Y₀, hY₀, rfl⟩,
            lift_same honly2 hset2 hX₀ hY₀ hind,
            by simpa [PoisedWrite, hproc_out honly2 hqP] using h2⟩
        · exact Or.inr ⟨by simpa [PoisedWrite, hqeq] using h2,
            runMWMR A Y₀ α₂, Or.inr ⟨Y₀, hY₀, rfl⟩,
            lift_same honly2 hset2 hX₀ hY₀ hind,
            by simpa [PoisedWrite, hproc_out honly2 hqP] using h1⟩
  have hcond4' : ∀ R : Finset (Fin m), R ⊂ insert r₂ S_reg →
      ∃ X ∈ D', Cover A R (Finset.univ \ P.erase p) X := by
    rw [confused_cond4_iff_connected A hD'ne hcard' hcond3']
    intro S₁ S₂ hS1ne hS2ne hunion hdisj
    have hconn := (confused_cond4_iff_connected A hDne hcard hcond3).1 hcond4
    have hr2_mem : r₂ ∈ S₁ ∪ S₂ := hunion ▸ Finset.mem_insert_self _ _
    have handle_side : ∀ {A₁ A₂ : Finset (Fin m)}, A₁.Nonempty → A₂.Nonempty →
        A₁ ∪ A₂ = insert r₂ S_reg → Disjoint A₁ A₂ → r₂ ∈ A₂ →
        ∃ a ∈ A₁, ∃ b ∈ A₂, ∃ q ∉ P.erase p, ∃ D₁ ∈ D', ∃ D₂ ∈ D',
          PoisedWrite A q a D₁ ∧ PoisedWrite A q b D₂ := by
      intro A₁ A₂ hA1ne _ hAu hAd hr2A2
      have hr2_nA1 : r₂ ∉ A₁ := fun h => Finset.disjoint_left.1 hAd h hr2A2
      by_cases hA2_er : (A₂.erase r₂).Nonempty
      · have hAu' : A₁ ∪ (A₂.erase r₂) = S_reg := by
          ext x
          simp only [Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro (hx | ⟨hne, hx⟩)
            · have hx' : x ∈ insert r₂ S_reg := hAu ▸ Finset.mem_union_left _ hx
              exact (Finset.mem_insert.1 hx').resolve_left (fun h => hr2_nA1 (h ▸ hx))
            · have hx' : x ∈ insert r₂ S_reg := hAu ▸ Finset.mem_union_right _ hx
              exact (Finset.mem_insert.1 hx').resolve_left hne
          · intro hx
            have hne2 : x ≠ r₂ := fun h => hr₂ (h ▸ hx)
            have hx' : x ∈ A₁ ∪ A₂ := hAu ▸ Finset.mem_insert_of_mem hx
            rcases Finset.mem_union.1 hx' with h1 | h2
            · exact Or.inl h1
            · exact Or.inr ⟨hne2, h2⟩
        have hAd' : Disjoint A₁ (A₂.erase r₂) :=
          Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hAd
        obtain ⟨a, ha, b, hb, q, hqP, D₁, hD₁, D₂, hD₂, hpw1', hpw2'⟩ :=
          hconn A₁ (A₂.erase r₂) hA1ne hA2_er hAu' hAd'
        have hq_nPep : q ∉ P.erase p := fun h => hqP (Finset.erase_subset p P h)
        refine ⟨a, ha, b, Finset.erase_subset _ _ hb, q, hq_nPep,
          runMWMR A D₁ α₁, Or.inl ⟨D₁, hD₁, rfl⟩,
          runMWMR A D₂ α₁, Or.inl ⟨D₂, hD₂, rfl⟩,
          by simpa [PoisedWrite, hproc_out honly1 hqP] using hpw1',
          by simpa [PoisedWrite, hproc_out honly1 hqP] using hpw2'⟩
      · have hA2_eq : A₂ = {r₂} := by
          rw [Finset.not_nonempty_iff_eq_empty] at hA2_er
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            by_contra hne
            have : x ∈ A₂.erase r₂ := Finset.mem_erase.2 ⟨hne, hx⟩
            rw [hA2_er] at this; cases this
          · rintro rfl; exact hr2A2
        have hA1_eq : A₁ = S_reg := by
          ext x
          constructor
          · intro hx
            have hne : x ≠ r₂ := fun h => hr2_nA1 (h ▸ hx)
            have : x ∈ insert r₂ S_reg := hAu ▸ Finset.mem_union_left _ hx
            exact (Finset.mem_insert.1 this).resolve_left hne
          · intro hx
            have hne : x ≠ r₂ := fun h => hr₂ (h ▸ hx)
            have : x ∈ A₁ ∪ A₂ := hAu ▸ Finset.mem_insert_of_mem hx
            rcases Finset.mem_union.1 this with h1 | h2
            · exact h1
            · rw [hA2_eq, Finset.mem_singleton] at h2; exact False.elim (hne h2)
        have hp_nPep : p ∉ P.erase p := Finset.notMem_erase p P
        exact ⟨r₁, hA1_eq ▸ hr₁, r₂, hr2A2, p, hp_nPep,
          runMWMR A C α₁, Or.inl ⟨C, hC, rfl⟩,
          runMWMR A C α₂, Or.inr ⟨C, hC, rfl⟩, hpw1, hpw2⟩
    rcases Finset.mem_union.1 hr2_mem with hr2S1 | hr2S2
    · obtain ⟨b, hb, a, ha, q, hq, D₁, hD₁, D₂, hD₂, h1, h2⟩ :=
        handle_side hS2ne hS1ne (Finset.union_comm S₁ S₂ ▸ hunion) hdisj.symm hr2S1
      exact ⟨a, ha, b, hb, q, hq, D₂, hD₂, D₁, hD₁, h2, h1⟩
    · exact handle_side hS1ne hS2ne hunion hdisj hr2S2
  exact ⟨hD'ne, hreach', hset', hcard', hcond3', hcond4'⟩

/-! ## Section 2: Deterministic Solo Covering and Hidden Execution Helpers -/

/-- Next deterministic solo step of process `p` using write value `v_fresh` when idle. -/
def soloNext {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V) (p : Fin n) (v_fresh : ℕ)
    (C : MWMRCfg n m S V) : SchedStep n ℕ :=
  if A.isIdle (C.proc p) then ⟨p, some (.write v_fresh)⟩ else ⟨p, none⟩

/-- Finite `k`-step deterministic solo schedule generated by iterating `soloNext`. -/
def soloNextList {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V) (p : Fin n) (v_fresh : ℕ)
    (C : MWMRCfg n m S V) : ℕ → List (SchedStep n ℕ)
  | 0 => []
  | k + 1 =>
      let prev := soloNextList A p v_fresh C k
      prev ++ [soloNext A p v_fresh (runMWMR A C prev)]

/-- `soloNextList` has exact length `k`, is `{p}`-only, is always valid from `C`, and only ever
invokes `.write v_fresh`. -/
theorem soloNextList_props {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V) (p : Fin n)
    (v_fresh : ℕ) (C : MWMRCfg n m S V) (k : ℕ) :
    (soloNextList A p v_fresh C k).length = k ∧
    ScheduleOnlyOn {p} (soloNextList A p v_fresh C k) ∧
    ValidSchedFrom A C (soloNextList A p v_fresh C k) ∧
    (∀ act ∈ soloNextList A p v_fresh C k, act.op? = none ∨ act.op? = some (.write v_fresh)) := by
  induction k with
  | zero => exact ⟨rfl, fun _ h => (by cases h), trivial, fun _ h => (by cases h)⟩
  | succ k ih =>
      obtain ⟨hlen, honly, hval, hop⟩ := ih
      let prev := soloNextList A p v_fresh C k
      let act := soloNext A p v_fresh (runMWMR A C prev)
      have hact_p : act.proc = p := by
        dsimp only [act, soloNext]; split_ifs <;> rfl
      have hact_en : stepEnabled A (runMWMR A C prev) act = true := by
        dsimp only [act, soloNext, stepEnabled]
        cases h : A.isIdle ((runMWMR A C prev).proc p) <;> simp [h]
      have hact_op : act.op? = none ∨ act.op? = some (.write v_fresh) := by
        dsimp only [act, soloNext]; split_ifs <;> simp
      refine ⟨by simp [soloNextList, hlen], fun a ha => ?_, ?_, fun a ha => ?_⟩
      · rcases List.mem_append.1 ha with h1 | h2
        · exact honly a h1
        · rw [List.mem_singleton.1 h2, hact_p]; exact Finset.mem_singleton_self p
      · rw [soloNextList, validSchedFrom_append]
        exact ⟨hval, hact_en, trivial⟩
      · rcases List.mem_append.1 ha with h1 | h2
        · exact hop a h1
        · rw [List.mem_singleton.1 h2]; exact hact_op

/-- Taking a prefix `j ≤ k` of `soloNextList ... k` yields `soloNextList ... j`. -/
theorem soloNextList_take {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V) (p : Fin n)
    (v_fresh : ℕ) (C : MWMRCfg n m S V) {j k : ℕ} (hjk : j ≤ k) :
    (soloNextList A p v_fresh C k).take j = soloNextList A p v_fresh C j := by
  induction k with
  | zero => have hj : j = 0 := Nat.eq_zero_of_le_zero hjk; subst hj; rfl
  | succ k ih =>
      rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
      · have hle : j ≤ k := Nat.lt_succ_iff.1 hlt
        have hlen : j ≤ (soloNextList A p v_fresh C k).length := by
          rw [(soloNextList_props A p v_fresh C k).1]; exact hle
        rw [soloNextList, List.take_append_of_le_length hlen, ih hle]
      · exact List.take_of_length_le (by rw [(soloNextList_props A p v_fresh C (k + 1)).1])

/-- `soloNextList` depends only on `C.proc p` (when `p` runs solo). -/
theorem soloNextList_indist {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V) (p : Fin n)
    (v_fresh : ℕ) {C₁ C₂ : MWMRCfg n m S V} (hind : ConfigIndist {p} C₁ C₂) (k : ℕ) :
    soloNextList A p v_fresh C₁ k = soloNextList A p v_fresh C₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [soloNextList, ih]
      have h12 : ConfigIndist {p} (runMWMR A C₁ (soloNextList A p v_fresh C₂ k))
          (runMWMR A C₂ (soloNextList A p v_fresh C₂ k)) := by
        have honly := (soloNextList_props A p v_fresh C₂ k).2.1
        have hval := (soloNextList_props A p v_fresh C₂ k).2.2.1
        have h_obs := obs1_only_on_indist A (D := {C₁, C₂})
          (fun X hX Y hY => by
            rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
            · exact ConfigIndist.refl {p} _
            · exact hind
            · exact hind.symm
            · exact ConfigIndist.refl {p} _)
          (Set.mem_insert_of_mem C₁ (Set.mem_singleton C₂)) honly hval
        exact h_obs.2 _ ⟨C₁, Set.mem_insert C₁ _, rfl⟩ _
          ⟨C₂, Set.mem_insert_of_mem C₁ (Set.mem_singleton C₂), rfl⟩
      have hpeq : (runMWMR A C₁ (soloNextList A p v_fresh C₂ k)).proc p =
          (runMWMR A C₂ (soloNextList A p v_fresh C₂ k)).proc p :=
        h12.2 p (Finset.mem_singleton_self p)
      simp [soloNext, hpeq]

-- Subset of `Q` poised to write inside `R₀`.
open Classical in
private noncomputable def coverProcsLB {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (R₀ : Finset (Fin m)) (Q : Finset (Fin n)) (C : MWMRCfg n m S V) : Finset (Fin n) :=
  Q.filter (fun q => ∃ r ∈ R₀, PoisedWrite A q r C)

-- Block-write schedule of `coverProcsLB`.
private noncomputable def coverBlockStepsLB {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (R₀ : Finset (Fin m)) (Q : Finset (Fin n)) (C : MWMRCfg n m S V) :
    List (SchedStep n Val) :=
  (coverProcsLB A R₀ Q C).toList.map (fun q => ⟨q, none⟩)

open Classical in
private theorem coverBlockStepsLB_props {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    {R₀ : Finset (Fin m)} {Q : Finset (Fin n)} {C : MWMRCfg n m S V}
    (hcov : Cover A R₀ Q C) :
    ScheduleOnlyOn Q (coverBlockStepsLB A R₀ Q C) ∧
    ValidSchedFrom A C (coverBlockStepsLB A R₀ Q C) ∧
    (∀ C', (∀ q ∈ Q, C.proc q = C'.proc q) →
      ValidSchedFrom A C' (coverBlockStepsLB A R₀ Q C) ∧
      (∀ r ∈ R₀, (runMWMR A C (coverBlockStepsLB A R₀ Q C)).mem r =
        (runMWMR A C' (coverBlockStepsLB A R₀ Q C)).mem r) ∧
      (∀ r ∉ R₀, (runMWMR A C (coverBlockStepsLB A R₀ Q C)).mem r = C.mem r ∧
        (runMWMR A C' (coverBlockStepsLB A R₀ Q C)).mem r = C'.mem r) ∧
      (∀ q ∈ Q, (runMWMR A C (coverBlockStepsLB A R₀ Q C)).proc q =
        (runMWMR A C' (coverBlockStepsLB A R₀ Q C)).proc q)) := by
  let qs : Finset (Fin n) := coverProcsLB A R₀ Q C
  have hcov_eq : coverBlockStepsLB A R₀ Q C = qs.toList.map (fun q => ⟨q, none⟩) := rfl
  have hnodup : qs.toList.Nodup := Finset.nodup_toList qs
  have hsub : ∀ q ∈ qs.toList, q ∈ Q ∧ ∃ r ∈ R₀, PoisedWrite A q r C := by
    intro q hq
    exact Finset.mem_filter.1 ((Finset.mem_toList).1 hq)
  have honly : ScheduleOnlyOn Q (coverBlockStepsLB A R₀ Q C) := by
    intro act hact
    simp only [hcov_eq, List.mem_map] at hact
    rcases hact with ⟨q, hq, rfl⟩
    exact (hsub q hq).1
  have hrun_inv : ∀ (l : List (Fin n)), l.Nodup →
      (∀ q ∈ l, q ∈ Q ∧ ∃ r ∈ R₀, PoisedWrite A q r C) →
      ∀ (D₁ D₂ : MWMRCfg n m S V), (∀ q ∈ Q, D₁.proc q = D₂.proc q) →
      (∀ q ∈ l, D₁.proc q = C.proc q) →
      ValidSchedFrom A D₁ (l.map (fun q => ⟨q, none⟩)) ∧
      ValidSchedFrom A D₂ (l.map (fun q => ⟨q, none⟩)) ∧
      (∀ q ∈ Q, (runMWMR A D₁ (l.map (fun q => ⟨q, none⟩))).proc q =
        (runMWMR A D₂ (l.map (fun q => ⟨q, none⟩))).proc q) ∧
      (∀ r, (∃ q ∈ l, PoisedWrite A q r C) →
        (runMWMR A D₁ (l.map (fun q => ⟨q, none⟩))).mem r =
        (runMWMR A D₂ (l.map (fun q => ⟨q, none⟩))).mem r) ∧
      (∀ r, (∀ q ∈ l, ¬ PoisedWrite A q r C) →
        (runMWMR A D₁ (l.map (fun q => ⟨q, none⟩))).mem r = D₁.mem r ∧
        (runMWMR A D₂ (l.map (fun q => ⟨q, none⟩))).mem r = D₂.mem r) := by
    intro l
    induction l with
    | nil =>
        intro _ _ D₁ D₂ hDq _
        refine ⟨trivial, trivial, hDq, fun _ h => ?_, fun _ _ => ⟨rfl, rfl⟩⟩
        rcases h with ⟨_, hm, _⟩; cases hm
    | cons q₀ l ih =>
        intro hl_nd hl_sub D₁ D₂ hDq hDl
        obtain ⟨hq₀_nd, hl_nd'⟩ := List.nodup_cons.1 hl_nd
        have hq₀ := hl_sub q₀ (List.mem_cons_self ..)
        obtain ⟨r₀, _, hid₀, w₀, cont₀, hst₀⟩ := hq₀.2
        have hq₀_eq₁ : D₁.proc q₀ = C.proc q₀ := hDl q₀ (List.mem_cons_self ..)
        have hq₀_eq₂ : D₂.proc q₀ = C.proc q₀ := (hDq q₀ hq₀.1).symm.trans hq₀_eq₁
        have hen₁ : stepEnabled A D₁ ⟨q₀, none⟩ = true := by simp [stepEnabled, hq₀_eq₁, hid₀]
        have hen₂ : stepEnabled A D₂ ⟨q₀, none⟩ = true := by simp [stepEnabled, hq₀_eq₂, hid₀]
        have hD'_proc : ∀ q ∈ Q, (stepMWMR A D₁ ⟨q₀, none⟩).proc q =
            (stepMWMR A D₂ ⟨q₀, none⟩).proc q := by
          intro q hq
          by_cases hqq : q = q₀
          · subst hqq; unfold stepMWMR
            simp [hq₀_eq₁, hq₀_eq₂, hid₀, hst₀, baseAtomicStep, applyRW, Function.update_self]
          · rw [stepMWMR_proc_ne A D₁ ⟨q₀, none⟩ hqq, stepMWMR_proc_ne A D₂ ⟨q₀, none⟩ hqq]
            exact hDq q hq
        have hD'_l : ∀ q ∈ l, (stepMWMR A D₁ ⟨q₀, none⟩).proc q = C.proc q := by
          intro q hq
          rw [stepMWMR_proc_ne A D₁ ⟨q₀, none⟩ (by intro heq; subst heq; exact hq₀_nd hq)]
          exact hDl q (List.mem_cons_of_mem _ hq)
        obtain ⟨hv1, hv2, hfp, hwm, hnm⟩ := ih hl_nd'
          (fun q hq => hl_sub q (List.mem_cons_of_mem _ hq))
          (stepMWMR A D₁ ⟨q₀, none⟩) (stepMWMR A D₂ ⟨q₀, none⟩) hD'_proc hD'_l
        refine ⟨⟨hen₁, hv1⟩, ⟨hen₂, hv2⟩, hfp, ?_, ?_⟩
        · intro r ⟨q, hqm, hpw⟩
          rcases List.mem_cons.1 hqm with rfl | hql
          · have hr_eq : r = r₀ := poisedWrite_unique_reg hpw ⟨hid₀, w₀, cont₀, hst₀⟩
            subst hr_eq
            by_cases hex : ∃ q' ∈ l, PoisedWrite A q' r C
            · exact hwm r hex
            · obtain ⟨hm1, hm2⟩ := hnm r (fun q' hq' hpq' => hex ⟨q', hq', hpq'⟩)
              simp only [List.map_cons, runMWMR]; rw [hm1, hm2]; unfold stepMWMR
              simp [hq₀_eq₁, hq₀_eq₂, hid₀, hst₀, baseAtomicStep, applyRW, Function.update_self]
          · exact hwm r ⟨q, hql, hpw⟩
        · intro r hno
          have hne_r : r ≠ r₀ := fun heq =>
            hno q₀ (List.mem_cons_self ..) (heq ▸ ⟨hid₀, w₀, cont₀, hst₀⟩)
          obtain ⟨hm1, hm2⟩ := hnm r (fun q' hq' => hno q' (List.mem_cons_of_mem _ hq'))
          simp only [List.map_cons, runMWMR]; rw [hm1, hm2]; unfold stepMWMR
          simp [hq₀_eq₁, hq₀_eq₂, hid₀, hst₀, baseAtomicStep, applyRW, Function.update_of_ne hne_r]
  rw [hcov_eq]
  obtain ⟨hvC, _, _, _, _⟩ := hrun_inv qs.toList hnodup hsub C C (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨honly, hvC, fun C' hproc => ?_⟩
  obtain ⟨_, hvC', hfp, hwm, hnm⟩ := hrun_inv qs.toList hnodup hsub C C' hproc (fun _ _ => rfl)
  refine ⟨hvC', fun r hr => ?_, fun r hr => ?_, hfp⟩
  · obtain ⟨p, hp, hpw⟩ := hcov r hr
    exact hwm r ⟨p, (Finset.mem_toList).2 (Finset.mem_filter.2 ⟨hp, r, hr, hpw⟩), hpw⟩
  · apply hnm r
    intro q hq hpw
    rcases (hsub q hq).2 with ⟨r0, hr0, hpw0⟩
    exact hr ((poisedWrite_unique_reg hpw hpw0) ▸ hr0)

-- Simple trace invariant tracking inflight-idle correspondence and step index bounds.
private def SimpleTraceInv {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (st : TraceState n m Val S V) : Prop :=
  (∀ p rec, st.inflight p = some rec →
    rec.proc = p ∧ rec.startStep < st.stepIdx ∧ A.isIdle (st.cfg.proc p) = false) ∧
  (∀ rec ∈ st.completed,
    rec.startStep < st.stepIdx ∧ ∃ ew, rec.endStep = some ew ∧ ew < st.stepIdx)

private theorem initTrace_simpleInv {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (ids : Fin n → ℕ) : SimpleTraceInv A (initTraceState A ids) :=
  ⟨fun _ _ h => by simp [initTraceState] at h, fun _ h => by simp [initTraceState] at h⟩

private theorem stepTrace_cfg {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (st : TraceState n m Val S V) (act : SchedStep n Val) :
    (stepTrace A st act).cfg = stepMWMR A st.cfg act := by
  unfold stepTrace
  cases act.op? <;> cases A.isIdle (st.cfg.proc act.proc) <;> try rfl
  · cases A.step (st.cfg.proc act.proc) <;> rfl

private theorem stepTrace_simpleInv {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    {st : TraceState n m Val S V} (hinv : SimpleTraceInv A st) (act : SchedStep n Val) :
    SimpleTraceInv A (stepTrace A st act) := by
  rcases hinv with ⟨hinf, hcomp⟩
  have hcfg_eq : (stepTrace A st act).cfg = stepMWMR A st.cfg act := stepTrace_cfg A st act
  cases hop : act.op? with
  | none =>
      cases hid : A.isIdle (st.cfg.proc act.proc) with
      | true =>
          have hcfg' : (stepTrace A st act).cfg = st.cfg := by
            rw [hcfg_eq]; unfold stepMWMR; rw [hop, hid]
          have hinf' : (stepTrace A st act).inflight = st.inflight := by
            unfold stepTrace; simp [hop, hid]
          have hcomp' : (stepTrace A st act).completed = st.completed := by
            unfold stepTrace; simp [hop, hid]
          have hidx' : (stepTrace A st act).stepIdx = st.stepIdx + 1 := by
            unfold stepTrace; simp [hop, hid]
          unfold SimpleTraceInv
          rw [hcfg', hinf', hcomp', hidx']
          exact ⟨fun p rec h => by
              obtain ⟨hp, hs, hi⟩ := hinf p rec h
              exact ⟨hp, Nat.lt_succ_of_lt hs, hi⟩,
            fun rec hr => by
              obtain ⟨hs, ew, hew, he⟩ := hcomp rec hr
              exact ⟨Nat.lt_succ_of_lt hs, ew, hew, Nat.lt_succ_of_lt he⟩⟩
      | false =>
          have hsome : (A.opKind (st.cfg.proc act.proc)).isSome := by
            simpa [SWMRAlgo.isIdle] using hid
          cases hst : A.step (st.cfg.proc act.proc) with
          | memOp r bop cont =>
              have hk := A.memOp_kind _ r bop cont (baseAtomicStep (st.cfg.mem r) bop).2 hsome hst
              have hcfg_p : (stepTrace A st act).cfg.proc =
                  Function.update st.cfg.proc act.proc (cont (baseAtomicStep (st.cfg.mem r) bop).2) := by
                rw [hcfg_eq]; unfold stepMWMR; rw [hop, hid]; dsimp only; rw [hst]
              have hinf' : (stepTrace A st act).inflight = st.inflight := by
                unfold stepTrace; simp [hop, hid, hst]
              have hcomp' : (stepTrace A st act).completed = st.completed := by
                unfold stepTrace; simp [hop, hid, hst]
              have hidx' : (stepTrace A st act).stepIdx = st.stepIdx + 1 := by
                unfold stepTrace; simp [hop, hid, hst]
              unfold SimpleTraceInv
              rw [hinf', hcomp', hidx']
              refine ⟨fun p rec h => ?_, fun rec hr => ?_⟩
              · obtain ⟨hp, hs, hi⟩ := hinf p rec h
                refine ⟨hp, Nat.lt_succ_of_lt hs, ?_⟩
                rw [hcfg_p]
                by_cases hpa : p = act.proc
                · subst hpa; simpa [Function.update_self, SWMRAlgo.isIdle, hk] using hi
                · simpa [Function.update_of_ne hpa] using hi
              · obtain ⟨hs, ew, hew, he⟩ := hcomp rec hr
                exact ⟨Nat.lt_succ_of_lt hs, ew, hew, Nat.lt_succ_of_lt he⟩
          | localStep next =>
              have hk := A.localStep_kind _ next hsome hst
              have hcfg_p : (stepTrace A st act).cfg.proc =
                  Function.update st.cfg.proc act.proc next := by
                rw [hcfg_eq]; unfold stepMWMR; rw [hop, hid]; dsimp only; rw [hst]
              have hinf' : (stepTrace A st act).inflight = st.inflight := by
                unfold stepTrace; simp [hop, hid, hst]
              have hcomp' : (stepTrace A st act).completed = st.completed := by
                unfold stepTrace; simp [hop, hid, hst]
              have hidx' : (stepTrace A st act).stepIdx = st.stepIdx + 1 := by
                unfold stepTrace; simp [hop, hid, hst]
              unfold SimpleTraceInv
              rw [hinf', hcomp', hidx']
              refine ⟨fun p rec h => ?_, fun rec hr => ?_⟩
              · obtain ⟨hp, hs, hi⟩ := hinf p rec h
                refine ⟨hp, Nat.lt_succ_of_lt hs, ?_⟩
                rw [hcfg_p]
                by_cases hpa : p = act.proc
                · subst hpa; simpa [Function.update_self, SWMRAlgo.isIdle, hk] using hi
                · simpa [Function.update_of_ne hpa] using hi
              · obtain ⟨hs, ew, hew, he⟩ := hcomp rec hr
                exact ⟨Nat.lt_succ_of_lt hs, ew, hew, Nat.lt_succ_of_lt he⟩
          | returnOp resp ni =>
              have hcfg_p : (stepTrace A st act).cfg.proc =
                  Function.update st.cfg.proc act.proc ni := by
                rw [hcfg_eq]; unfold stepMWMR; rw [hop, hid]; dsimp only; rw [hst]
              have hinf' : (stepTrace A st act).inflight = Function.update st.inflight act.proc none := by
                unfold stepTrace; simp [hop, hid, hst]
              have hidx' : (stepTrace A st act).stepIdx = st.stepIdx + 1 := by
                unfold stepTrace; simp [hop, hid, hst]
              have hinf_ok : ∀ p rec,
                  (stepTrace A st act).inflight p = some rec →
                  rec.proc = p ∧ rec.startStep < (stepTrace A st act).stepIdx ∧
                  A.isIdle ((stepTrace A st act).cfg.proc p) = false := by
                intro p rec h
                rw [hinf'] at h
                by_cases hpa : p = act.proc
                · subst hpa; simp [Function.update_self] at h
                · rw [Function.update_of_ne hpa] at h
                  rw [hcfg_p, Function.update_of_ne hpa, hidx']
                  obtain ⟨hp, hs, hi⟩ := hinf p rec h
                  exact ⟨hp, Nat.lt_succ_of_lt hs, hi⟩
              refine ⟨hinf_ok, ?_⟩
              unfold stepTrace; simp only [hop, hid, hst]
              cases hcur : st.inflight act.proc with
              | none =>
                  intro rec hr
                  obtain ⟨hs, ew, hew, he⟩ := hcomp rec hr
                  exact ⟨Nat.lt_succ_of_lt hs, ew, hew, Nat.lt_succ_of_lt he⟩
              | some r0 =>
                  intro rec hr
                  rcases List.mem_append.1 hr with h1 | h2
                  · obtain ⟨hs, ew, hew, he⟩ := hcomp rec h1
                    exact ⟨Nat.lt_succ_of_lt hs, ew, hew, Nat.lt_succ_of_lt he⟩
                  · rw [List.mem_singleton.1 h2]
                    obtain ⟨_, hs, _⟩ := hinf act.proc r0 hcur
                    exact ⟨Nat.lt_succ_of_lt hs, st.stepIdx, rfl, Nat.lt_succ_self _⟩
  | some op =>
      cases hid : A.isIdle (st.cfg.proc act.proc) with
      | false =>
          have hcfg' : (stepTrace A st act).cfg = st.cfg := by
            rw [hcfg_eq]; unfold stepMWMR; rw [hop, hid]
          have hinf' : (stepTrace A st act).inflight = st.inflight := by
            unfold stepTrace; simp [hop, hid]
          have hcomp' : (stepTrace A st act).completed = st.completed := by
            unfold stepTrace; simp [hop, hid]
          have hidx' : (stepTrace A st act).stepIdx = st.stepIdx + 1 := by
            unfold stepTrace; simp [hop, hid]
          unfold SimpleTraceInv
          rw [hcfg', hinf', hcomp', hidx']
          exact ⟨fun p rec h => by
              obtain ⟨hp, hs, hi⟩ := hinf p rec h
              exact ⟨hp, Nat.lt_succ_of_lt hs, hi⟩,
            fun rec hr => by
              obtain ⟨hs, ew, hew, he⟩ := hcomp rec hr
              exact ⟨Nat.lt_succ_of_lt hs, ew, hew, Nat.lt_succ_of_lt he⟩⟩
      | true =>
          have hni : A.isIdle (A.invoke (st.cfg.proc act.proc) op) = false :=
            A.invoke_not_idle _ op hid
          have hcfg_p : (stepTrace A st act).cfg.proc =
              Function.update st.cfg.proc act.proc (A.invoke (st.cfg.proc act.proc) op) := by
            rw [hcfg_eq]; unfold stepMWMR; rw [hop, hid]
          have hinf' : (stepTrace A st act).inflight =
              Function.update st.inflight act.proc
                (some ⟨act.proc, op, st.stepIdx, none, none⟩) := by
            unfold stepTrace; simp [hop, hid]
          have hcomp' : (stepTrace A st act).completed = st.completed := by
            unfold stepTrace; simp [hop, hid]
          have hidx' : (stepTrace A st act).stepIdx = st.stepIdx + 1 := by
            unfold stepTrace; simp [hop, hid]
          unfold SimpleTraceInv
          rw [hinf', hcomp', hidx', hcfg_p]
          refine ⟨fun p rec h => ?_, fun rec hr => ?_⟩
          · by_cases hpa : p = act.proc
            · subst hpa
              simp only [Function.update_self, Option.some.injEq] at h
              subst h
              exact ⟨rfl, Nat.lt_succ_self _, by simpa [Function.update_self] using hni⟩
            · rw [Function.update_of_ne hpa] at h ⊢
              obtain ⟨hp, hs, hi⟩ := hinf p rec h
              exact ⟨hp, Nat.lt_succ_of_lt hs, hi⟩
          · obtain ⟨hs, ew, hew, he⟩ := hcomp rec hr
            exact ⟨Nat.lt_succ_of_lt hs, ew, hew, Nat.lt_succ_of_lt he⟩

private theorem runTrace_simpleInv {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    {st : TraceState n m Val S V} (hinv : SimpleTraceInv A st) (α : List (SchedStep n Val)) :
    SimpleTraceInv A (runTrace A st α) := by
  induction α generalizing st with
  | nil => exact hinv
  | cons act α ih => exact ih (stepTrace_simpleInv A hinv act)

private theorem runTrace_completed_mono_lb {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (st : TraceState n m Val S V) (α : List (SchedStep n Val))
    {r : HighOpRecord n Val} (hr : r ∈ st.completed) :
    r ∈ (runTrace A st α).completed := by
  induction α generalizing st with
  | nil => exact hr
  | cons act α ih =>
      apply ih
      unfold stepTrace
      cases act.op? <;> cases A.isIdle (st.cfg.proc act.proc)
      · cases A.step (st.cfg.proc act.proc)
        · exact hr
        · exact hr
        · cases st.inflight act.proc
          · exact hr
          · exact List.mem_append_left _ hr
      · exact hr
      · exact hr
      · exact hr

private theorem runTrace_proc_not_mem_ops_lb {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (st : TraceState n m Val S V) (hinv : SimpleTraceInv A st) {α : List (SchedStep n Val)}
    {p : Fin n} (hnot : ∀ act ∈ α, act.proc ≠ p) :
    (runTrace A st α).inflight p = st.inflight p ∧
    (∀ r ∈ (runTrace A st α).completed, r.proc = p → r ∈ st.completed) := by
  induction α generalizing st with
  | nil => exact ⟨rfl, fun _ hr _ => hr⟩
  | cons act α ih =>
      have hne : p ≠ act.proc := (hnot act (List.mem_cons_self ..)).symm
      have htail : ∀ a ∈ α, a.proc ≠ p := fun a ha => hnot a (List.mem_cons_of_mem _ ha)
      obtain ⟨hinf, hcomp⟩ := ih (stepTrace A st act) (stepTrace_simpleInv A hinv act) htail
      have hinf0 : (stepTrace A st act).inflight p = st.inflight p := by
        unfold stepTrace
        cases act.op? <;> cases A.isIdle (st.cfg.proc act.proc) <;> try rfl
        · cases A.step (st.cfg.proc act.proc) <;> try rfl
          simp [Function.update_of_ne hne]
        · simp [Function.update_of_ne hne]
      refine ⟨hinf.trans hinf0, fun r hr hp => ?_⟩
      have hr1 := hcomp r hr hp
      unfold stepTrace at hr1
      cases hop : act.op? <;> cases hid : A.isIdle (st.cfg.proc act.proc) <;> rw [hop, hid] at hr1
      · cases hst : A.step (st.cfg.proc act.proc) <;> rw [hst] at hr1
        · exact hr1
        · exact hr1
        · cases hcur : st.inflight act.proc with
          | none => rw [hcur] at hr1; exact hr1
          | some rec =>
              rw [hcur] at hr1
              rcases List.mem_append.1 hr1 with h1 | h2
              · exact h1
              · rw [List.mem_singleton.1 h2] at hp
                exfalso; exact hne (hp.symm.trans (hinv.1 act.proc rec hcur).1)
      · exact hr1
      · exact hr1
      · exact hr1

-- When `η` never invokes a new operation on `p_c`, every record of `p_c` added comes from `st.inflight p_c`.
private theorem runTrace_no_invoke_p {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (p_c : Fin n) (st : TraceState n m Val S V) (hinv : SimpleTraceInv A st)
    (η : List (SchedStep n Val)) (hno : ∀ act ∈ η, act.proc = p_c → act.op? = none) :
    (∀ rec ∈ (runTrace A st η).completed, rec.proc = p_c →
      rec ∈ st.completed ∨
      ∃ r0, st.inflight p_c = some r0 ∧ rec.proc = r0.proc ∧
        rec.startStep = r0.startStep ∧ rec.op = r0.op) ∧
    (∀ r', (runTrace A st η).inflight p_c = some r' →
      ∃ r0, st.inflight p_c = some r0 ∧ r'.proc = r0.proc ∧
        r'.startStep = r0.startStep ∧ r'.op = r0.op) := by
  induction η generalizing st with
  | nil => exact ⟨fun _ hr _ => Or.inl hr, fun r' hr' => ⟨r', hr', rfl, rfl, rfl⟩⟩
  | cons act η ih =>
      have hno_tail : ∀ a ∈ η, a.proc = p_c → a.op? = none :=
        fun a ha => hno a (List.mem_cons_of_mem _ ha)
      obtain ⟨ihc, ihi⟩ := ih (stepTrace A st act) (stepTrace_simpleInv A hinv act) hno_tail
      have hstep_comp : ∀ rec ∈ (stepTrace A st act).completed, rec.proc = p_c →
          rec ∈ st.completed ∨
          ∃ r0, st.inflight p_c = some r0 ∧ rec.proc = r0.proc ∧
            rec.startStep = r0.startStep ∧ rec.op = r0.op := by
        intro rec hrec hp
        unfold stepTrace at hrec
        cases hop : act.op? <;> cases hid : A.isIdle (st.cfg.proc act.proc) <;>
          rw [hop, hid] at hrec
        · cases hst : A.step (st.cfg.proc act.proc) <;> rw [hst] at hrec
          · exact Or.inl hrec
          · exact Or.inl hrec
          · cases hcur : st.inflight act.proc with
            | none => rw [hcur] at hrec; exact Or.inl hrec
            | some r0 =>
                rw [hcur] at hrec
                rcases List.mem_append.1 hrec with h1 | h2
                · exact Or.inl h1
                · rw [List.mem_singleton.1 h2] at hp ⊢
                  by_cases hpa : act.proc = p_c
                  · subst hpa; exact Or.inr ⟨r0, hcur, rfl, rfl, rfl⟩
                  · exfalso; exact hpa ((hinv.1 act.proc r0 hcur).1.symm.trans hp)
        · exact Or.inl hrec
        · exact Or.inl hrec
        · exact Or.inl hrec
      have hstep_inf : ∀ r0', (stepTrace A st act).inflight p_c = some r0' →
          ∃ r0, st.inflight p_c = some r0 ∧ r0'.proc = r0.proc ∧
            r0'.startStep = r0.startStep ∧ r0'.op = r0.op := by
        intro r0' hr0'
        unfold stepTrace at hr0'
        cases hop : act.op? <;> cases hid : A.isIdle (st.cfg.proc act.proc) <;>
          rw [hop, hid] at hr0'
        · cases hst : A.step (st.cfg.proc act.proc) <;> rw [hst] at hr0'
          · exact ⟨r0', hr0', rfl, rfl, rfl⟩
          · exact ⟨r0', hr0', rfl, rfl, rfl⟩
          · by_cases hpa : act.proc = p_c
            · subst hpa; simp [Function.update_self] at hr0'
            · dsimp only at hr0'
              rw [Function.update_of_ne (Ne.symm hpa)] at hr0'
              exact ⟨r0', hr0', rfl, rfl, rfl⟩
        · exact ⟨r0', hr0', rfl, rfl, rfl⟩
        · exact ⟨r0', hr0', rfl, rfl, rfl⟩
        · have hne : act.proc ≠ p_c := fun hpa => by
            have := hno act (List.mem_cons_self ..) hpa
            rw [hop] at this; cases this
          dsimp only at hr0'
          rw [Function.update_of_ne (Ne.symm hne)] at hr0'
          exact ⟨r0', hr0', rfl, rfl, rfl⟩
      refine ⟨fun rec hrec hp => ?_, fun r' hr' => ?_⟩
      · rcases ihc rec hrec hp with h1 | ⟨r1, hr1, hp1, hs1, ho1⟩
        · exact hstep_comp rec h1 hp
        · obtain ⟨r0, hr0, hp0, hs0, ho0⟩ := hstep_inf r1 hr1
          exact Or.inr ⟨r0, hr0, hp1.trans hp0, hs1.trans hs0, ho1.trans ho0⟩
      · obtain ⟨r1, hr1, hp1, hs1, ho1⟩ := ihi r' hr'
        obtain ⟨r0, hr0, hp0, hs0, ho0⟩ := hstep_inf r1 hr1
        exact ⟨r0, hr0, hp1.trans hp0, hs1.trans hs0, ho1.trans ho0⟩

/-- Indexed element of `soloNextList A p v_fresh C k` when `i < k`. -/
private theorem soloNextList_getElem {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V) (p : Fin n)
    (v_fresh : ℕ) (C : MWMRCfg n m S V) {i k : ℕ} (hik : i < k)
    (hi_len : i < (soloNextList A p v_fresh C k).length) :
    (soloNextList A p v_fresh C k)[i]'hi_len =
      soloNext A p v_fresh (runMWMR A C (soloNextList A p v_fresh C i)) := by
  induction k with
  | zero => cases hik
  | succ k ih =>
      simp only [soloNextList]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hik) with hlt | rfl
      · have hli : i < (soloNextList A p v_fresh C k).length :=
          (soloNextList_props A p v_fresh C k).1.symm ▸ hlt
        rw [List.getElem_append_left hli]; exact ih hlt hli
      · have hle : (soloNextList A p v_fresh C i).length ≤ i :=
          (soloNextList_props A p v_fresh C i).1.symm ▸ le_rfl
        rw [List.getElem_append_right hle]
        simp [(soloNextList_props A p v_fresh C i).1]

/-- Any single active non-write or `R₀`-targeted write step satisfies `WritesOnlyIn A R₀`. -/
theorem writesOnlyIn_singleton_none {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (R₀ : Finset (Fin m)) (C : MWMRCfg n m S V) (p : Fin n)
    (hni : A.isIdle (C.proc p) = false)
    (hwr : ∀ r w cont, A.step (C.proc p) = .memOp r (.write w) cont → r ∈ R₀) :
    WritesOnlyIn A R₀ C [⟨p, none⟩] := by
  unfold WritesOnlyIn; dsimp only; rw [hni]; dsimp only
  cases hst : A.step (C.proc p) with
  | memOp r op cont =>
      cases op with
      | read => exact ⟨trivial, trivial⟩
      | write w => exact ⟨hwr r w cont hst, trivial⟩
  | localStep _ => exact ⟨trivial, trivial⟩
  | returnOp _ _ => exact ⟨trivial, trivial⟩

/-- Fresh-value solo covering lemma (`solo_until_cover_outside_fresh`): if `v_fresh` has not yet
appeared as a `.write` argument in `α₀`, then iterating `soloNext A p v_fresh` from `C₀` hits a
minimal step `k` at which `p` covers some `r' ∉ R₀`, with `WritesOnlyIn A R₀ C₀` up to `k` and
no writes outside `R₀` strictly before `k`. -/
theorem solo_until_cover_outside_fresh {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V)
    (ids : Fin n → ℕ) (hinj : Function.Injective ids)
    (hsafe : HasReadingMapFor n A) (h1of : KObstructionFree 1 n m A)
    (hn2 : 2 ≤ n) (p : Fin n) {α₀ : List (SchedStep n ℕ)}
    (hα₀ : ValidSchedFrom A (initMWMRCfg A ids) α₀) (v_fresh : ℕ)
    (hv_fresh : ∀ act ∈ α₀, act.op? ≠ some (.write v_fresh))
    {R₀ : Finset (Fin m)} {Q : Finset (Fin n)} (hpQ : p ∉ Q)
    (hcov : Cover A R₀ Q (runMWMR A (initMWMRCfg A ids) α₀)) :
    ∃ k : ℕ,
      let β := soloNextList A p v_fresh (runMWMR A (initMWMRCfg A ids) α₀) k
      WritesOnlyIn A R₀ (runMWMR A (initMWMRCfg A ids) α₀) β ∧
      (∀ j < k, ∀ r' ∉ R₀,
        ¬ PoisedWrite A p r' (runMWMR A (initMWMRCfg A ids)
          (α₀ ++ soloNextList A p v_fresh (runMWMR A (initMWMRCfg A ids) α₀) j))) ∧
      ∃ r' ∉ R₀, PoisedWrite A p r' (runMWMR A (initMWMRCfg A ids) (α₀ ++ β)) := by
  classical
  let C₀ := runMWMR A (initMWMRCfg A ids) α₀
  have hwo_upto : ∀ m : ℕ,
      (∀ j < m, ∀ r' ∉ R₀,
        ¬ PoisedWrite A p r' (runMWMR A C₀ (soloNextList A p v_fresh C₀ j))) →
      WritesOnlyIn A R₀ C₀ (soloNextList A p v_fresh C₀ m) := by
    intro m hno
    induction m with
    | zero => trivial
    | succ k ih =>
        rw [soloNextList, writesOnlyIn_append]
        refine ⟨ih (fun j hj => hno j (Nat.lt_succ_of_lt hj)), ?_⟩
        set Ck := runMWMR A C₀ (soloNextList A p v_fresh C₀ k)
        by_cases hid : A.isIdle (Ck.proc p) = true
        · have hact : soloNext A p v_fresh Ck = ⟨p, some (.write v_fresh)⟩ := by
            simp [soloNext, hid]
          rw [hact]; exact ⟨trivial, trivial⟩
        · have hnil : A.isIdle (Ck.proc p) = false := Bool.eq_false_iff.2 hid
          have hact : soloNext A p v_fresh Ck = ⟨p, none⟩ := by
            simp [soloNext, hnil]
          rw [hact]
          apply writesOnlyIn_singleton_none A R₀ Ck p hnil
          intro r w cont hst
          by_contra hnr
          exact hno k (Nat.lt_succ_self k) r hnr ⟨hnil, w, cont, hst⟩
  have hex : ∃ k : ℕ, ∃ r' ∉ R₀,
      PoisedWrite A p r' (runMWMR A C₀ (soloNextList A p v_fresh C₀ k)) := by
    by_contra hnone
    push Not at hnone
    have hwo_all : ∀ k : ℕ, WritesOnlyIn A R₀ C₀ (soloNextList A p v_fresh C₀ k) :=
      fun k => hwo_upto k (fun j _ => hnone j)
    obtain ⟨β_fin, honly_fin, hval_fin, hidle_fin, hnone_fin⟩ :=
      solo_finish_active A ids hinj h1of hα₀ p
    have hβ_fin_rep : β_fin = List.replicate β_fin.length ⟨p, none⟩ := by
      apply List.eq_replicate_iff.2
      refine ⟨rfl, fun a ha => ?_⟩
      ext <;> simp [(by simpa using honly_fin a ha : a.proc = p), hnone_fin a ha]
    have hfin_k : ∃ k : ℕ,
        A.isIdle ((runMWMR A C₀ (soloNextList A p v_fresh C₀ k)).proc p) = true := by
      by_cases hid0 : A.isIdle (C₀.proc p) = true
      · exact ⟨0, hid0⟩
      · have hex_rep : ∃ m : ℕ,
            A.isIdle ((runMWMR A C₀ (List.replicate m ⟨p, none⟩)).proc p) = true :=
          ⟨β_fin.length, by simpa [C₀, runMWMR_append, ← hβ_fin_rep] using hidle_fin⟩
        let m0 := Nat.find hex_rep
        have hsolo_eq : ∀ j ≤ m0,
            soloNextList A p v_fresh C₀ j = List.replicate j ⟨p, none⟩ := by
          intro j hj
          induction j with
          | zero => rfl
          | succ j ih =>
              rw [soloNextList, ih (by omega), List.replicate_succ']
              have hnot : A.isIdle ((runMWMR A C₀ (List.replicate j ⟨p, none⟩)).proc p) ≠ true :=
                Nat.find_min hex_rep (by omega)
              have hf : A.isIdle ((runMWMR A C₀ (List.replicate j ⟨p, none⟩)).proc p) = false :=
                Bool.eq_false_iff.2 hnot
              simp [soloNext, hf]
        exact ⟨m0, by rw [hsolo_eq m0 le_rfl]; exact Nat.find_spec hex_rep⟩
    let k0 := Nat.find hfin_k
    let β_0 := soloNextList A p v_fresh C₀ k0
    have hidle_k0 : A.isIdle ((runMWMR A C₀ β_0).proc p) = true := Nat.find_spec hfin_k
    let α₁ := α₀ ++ β_0
    have hα₁ : ValidSchedFrom A (initMWMRCfg A ids) α₁ :=
      (validSchedFrom_append A _ α₀ β_0).2 ⟨hα₀, (soloNextList_props A p v_fresh C₀ k0).2.2.1⟩
    let C_idle := runMWMR A (initMWMRCfg A ids) α₁
    have hidle_p : A.isIdle (C_idle.proc p) = true := by
      simpa [C_idle, α₁, runMWMR_append] using hidle_k0
    have hproc_Q : ∀ q ∈ Q, C₀.proc q = C_idle.proc q := by
      intro q hq
      symm
      have hnot : ∀ act ∈ β_0, act.proc ≠ q := fun act ha heq =>
        hpQ ((by simpa using (soloNextList_props A p v_fresh C₀ k0).2.1 act ha) ▸ heq ▸ hq)
      simpa [C_idle, α₁, C₀, runMWMR_append] using runMWMR_proc_not_mem A C₀ hnot
    have hcov_idle : Cover A R₀ Q C_idle := hcov.of_proc_eq hproc_Q
    obtain ⟨kw, honly_w, hval_w, hloop_w, hidle_w⟩ :=
      solo_complete_op A ids hinj h1of hα₁ p hidle_p (.write v_fresh)
    let β_w : List (SchedStep n ℕ) :=
      ⟨p, some (.write v_fresh)⟩ :: List.replicate (kw + 1) ⟨p, none⟩
    have hβ_w_solo : β_0 ++ β_w = soloNextList A p v_fresh C₀ (k0 + (kw + 2)) := by
      have hstep0 : soloNextList A p v_fresh C₀ (k0 + 1) = β_0 ++ [⟨p, some (.write v_fresh)⟩] := by
        rw [soloNextList]; simp [β_0, soloNext, hidle_k0]
      suffices h : ∀ j ≤ kw + 1,
          soloNextList A p v_fresh C₀ (k0 + 1 + j) =
            β_0 ++ (⟨p, some (.write v_fresh)⟩ :: List.replicate j ⟨p, none⟩) by
        rw [show k0 + (kw + 2) = k0 + 1 + (kw + 1) from by omega, h (kw + 1) le_rfl]
      intro j hj
      induction j with
      | zero => simpa using hstep0
      | succ j ih =>
          have hj' : j ≤ kw := Nat.lt_succ_iff.1 hj
          rw [show k0 + 1 + (j + 1) = (k0 + 1 + j) + 1 from rfl, soloNextList, ih (by omega)]
          have hrun_j : runMWMR A C₀
              (β_0 ++ (⟨p, some (.write v_fresh)⟩ :: List.replicate j ⟨p, none⟩)) =
              runMWMR A (stepMWMR A C_idle ⟨p, some (.write v_fresh)⟩)
                (List.replicate j ⟨p, none⟩) := by
            simp [C_idle, α₁, C₀, runMWMR_append, runMWMR]
          have hni_j : A.isIdle ((runMWMR A C₀
              (β_0 ++ (⟨p, some (.write v_fresh)⟩ :: List.replicate j ⟨p, none⟩))).proc p) =
              false := by
            rw [hrun_j]; exact hloop_w j hj'
          simp [soloNext, hni_j, List.replicate_succ', List.append_assoc]
    have hwo_w : WritesOnlyIn A R₀ C_idle β_w := by
      have hfull := hwo_all (k0 + (kw + 2))
      rw [← hβ_w_solo, writesOnlyIn_append] at hfull
      simpa [C_idle, α₁, C₀, runMWMR_append] using hfull.2
    let γ_blk := coverBlockStepsLB A R₀ Q C_idle
    obtain ⟨honly_blk, hval_blk, hblk_props⟩ := coverBlockStepsLB_props A hcov_idle
    let C_w := runMWMR A C_idle β_w
    have hproc_Qw : ∀ q ∈ Q, C_idle.proc q = C_w.proc q := by
      intro q hq
      symm
      exact runMWMR_proc_not_mem A C_idle fun act ha heq =>
        hpQ ((by simpa using honly_w act ha) ▸ heq ▸ hq)
    obtain ⟨hval_blk_w, hmem_in, hmem_out, hproc_blk_Q⟩ := hblk_props C_w hproc_Qw
    let C_1 := runMWMR A C_w γ_blk
    let C_2 := runMWMR A C_idle γ_blk
    have hmem_12 : C_1.mem = C_2.mem := by
      ext r
      by_cases hr : r ∈ R₀
      · exact (hmem_in r hr).symm
      · obtain ⟨h2_out, h1_out⟩ := hmem_out r hr
        exact h1_out.trans ((writesOnlyIn_mem_outside A R₀ C_idle β_w hwo_w hr).trans h2_out.symm)
    let q : Fin n := if _h : p.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hqp : q ≠ p := by
      intro heq
      by_cases h0 : p.1 = 0
      · simp only [q, h0, ↓reduceDIte] at heq
        have : (1 : ℕ) = 0 := by simpa using congrArg Fin.val heq |>.trans h0
        omega
      · simp only [q, h0, ↓reduceDIte] at heq
        exact h0 (congrArg Fin.val heq).symm
    have hproc_12 : C_1.proc q = C_2.proc q := by
      by_cases hqQ : q ∈ Q
      · exact (hproc_blk_Q q hqQ).symm
      · have hnot_blk : ∀ act ∈ γ_blk, act.proc ≠ q := fun act hact heq =>
          hqQ (heq ▸ honly_blk act hact)
        have hnot_w : ∀ act ∈ β_w, act.proc ≠ q := fun act hact heq =>
          hqp (heq ▸ by simpa using honly_w act hact)
        rw [runMWMR_proc_not_mem A C_w hnot_blk, runMWMR_proc_not_mem A C_idle hnot_blk,
          runMWMR_proc_not_mem A C_idle hnot_w]
    have hind_q : ConfigIndist {q} C_1 C_2 :=
      ⟨hmem_12, fun x hx => (Finset.mem_singleton.1 hx) ▸ hproc_12⟩
    let α_w_blk := α₁ ++ β_w ++ γ_blk
    let α_2_blk := α₁ ++ γ_blk
    have hval_1_blk : ValidSchedFrom A (initMWMRCfg A ids) α_w_blk := by
      rw [show α_w_blk = α₁ ++ (β_w ++ γ_blk) from List.append_assoc _ _ _,
        validSchedFrom_append]
      exact ⟨hα₁, (validSchedFrom_append A C_idle β_w γ_blk).2 ⟨hval_w, hval_blk_w⟩⟩
    have hval_2_blk : ValidSchedFrom A (initMWMRCfg A ids) α_2_blk :=
      (validSchedFrom_append A _ α₁ γ_blk).2 ⟨hα₁, hval_blk⟩
    have hrun_1_blk : runMWMR A (initMWMRCfg A ids) α_w_blk = C_1 := by
      simp [α_w_blk, C_1, C_w, C_idle, runMWMR_append]
    have hrun_2_blk : runMWMR A (initMWMRCfg A ids) α_2_blk = C_2 := by
      simp [α_2_blk, C_2, C_idle, runMWMR_append]
    obtain ⟨β_qfin, honly_qfin, hval_qfin, hidle_qfin, hnone_qfin⟩ :=
      solo_finish_active A ids hinj h1of hval_1_blk q
    have hqfin_2 : ValidSchedFrom A C_2 β_qfin ∧
        ConfigIndist {q} (runMWMR A C_1 β_qfin) (runMWMR A C_2 β_qfin) := by
      have h_obs := obs1_only_on_indist A (D := {C_1, C_2})
        (fun X hX Y hY => by
          rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
          · exact ConfigIndist.refl {q} _
          · exact hind_q
          · exact hind_q.symm
          · exact ConfigIndist.refl {q} _)
        (Set.mem_insert C_1 _) honly_qfin (by rwa [← hrun_1_blk])
      exact ⟨h_obs.1 C_2 (Set.mem_insert_of_mem _ rfl),
        h_obs.2 _ ⟨C_1, Set.mem_insert C_1 _, rfl⟩ _ ⟨C_2, Set.mem_insert_of_mem _ rfl, rfl⟩⟩
    let α_1_pre := α_w_blk ++ β_qfin
    let α_2_pre := α_2_blk ++ β_qfin
    have hval_1_pre : ValidSchedFrom A (initMWMRCfg A ids) α_1_pre :=
      (validSchedFrom_append A _ α_w_blk β_qfin).2 ⟨hval_1_blk, hval_qfin⟩
    have hval_2_pre : ValidSchedFrom A (initMWMRCfg A ids) α_2_pre :=
      (validSchedFrom_append A _ α_2_blk β_qfin).2 ⟨hval_2_blk, by rw [hrun_2_blk]; exact hqfin_2.1⟩
    have hidle_q1 : A.isIdle ((runMWMR A (initMWMRCfg A ids) α_1_pre).proc q) = true := hidle_qfin
    have hidle_q2 : A.isIdle ((runMWMR A (initMWMRCfg A ids) α_2_pre).proc q) = true := by
      have hqeq := hqfin_2.2.2 q (Finset.mem_singleton_self q)
      simpa [α_1_pre, α_2_pre, runMWMR_append, hrun_1_blk, hrun_2_blk, ← hqeq] using hidle_q1
    obtain ⟨kc, honly_col, hval_col, hloop_col, hidle_col⟩ :=
      solo_complete_op A ids hinj h1of hval_1_pre q hidle_q1 .collect
    let β_col : List (SchedStep n ℕ) := ⟨q, some .collect⟩ :: List.replicate (kc + 1) ⟨q, none⟩
    have hind_pre : ConfigIndist {q} (runMWMR A (initMWMRCfg A ids) α_1_pre)
        (runMWMR A (initMWMRCfg A ids) α_2_pre) := by
      simpa [α_1_pre, α_2_pre, runMWMR_append, hrun_1_blk, hrun_2_blk] using hqfin_2.2
    have hcol_2 : ValidSchedFrom A (runMWMR A (initMWMRCfg A ids) α_2_pre) β_col := by
      have h_obs := obs1_only_on_indist A
        (D := {runMWMR A (initMWMRCfg A ids) α_1_pre, runMWMR A (initMWMRCfg A ids) α_2_pre})
        (fun X hX Y hY => by
          rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
          · exact ConfigIndist.refl {q} _
          · exact hind_pre
          · exact hind_pre.symm
          · exact ConfigIndist.refl {q} _)
        (Set.mem_insert _ _) honly_col hval_col
      exact h_obs.1 _ (Set.mem_insert_of_mem _ rfl)
    let α_1_full := α_1_pre ++ β_col
    let α_2_full := α_2_pre ++ β_col
    have hval_1_full : ValidSchedFrom A (initMWMRCfg A ids) α_1_full :=
      (validSchedFrom_append A _ α_1_pre β_col).2 ⟨hval_1_pre, hval_col⟩
    have hval_2_full : ValidSchedFrom A (initMWMRCfg A ids) α_2_full :=
      (validSchedFrom_append A _ α_2_pre β_col).2 ⟨hval_2_pre, hcol_2⟩
    have htr1 := runTrace_solo_op A (runTrace A (initTraceState A ids) α_1_pre) q .collect kc
      (by simpa [runTrace_cfg, initTraceState] using hidle_q1)
      (by intro j hj; simpa [runTrace_cfg, initTraceState, runMWMR] using hloop_col j hj)
      (by simpa [runTrace_cfg, initTraceState, runMWMR_append, runMWMR] using hidle_col)
    obtain ⟨resp1, next1, hret1, hcomp1, hcol1⟩ := htr1
    obtain ⟨vals, rfl⟩ := hcol1 rfl
    have hc1_mem :
        ⟨q, .collect, α_1_pre.length, some (α_1_pre.length + kc + 1), some (.collectRes vals)⟩ ∈
          extractOps A ids α_1_full := by
      unfold extractOps α_1_full; dsimp only [β_col]; rw [runTrace_append, hcomp1]
      have hstep : (runTrace A (initTraceState A ids) α_1_pre).stepIdx = α_1_pre.length := by
        simpa [initTraceState] using runTrace_stepIdx A (initTraceState A ids) α_1_pre
      rw [hstep]
      exact List.mem_append_left _ (List.mem_append_right _ (by simp))
    have hq_step : ∀ (C_a C_b : MWMRCfg n m S V) (j : ℕ), ConfigIndist {q} C_a C_b →
        ConfigIndist {q}
          (runMWMR A (stepMWMR A C_a ⟨q, some .collect⟩) (List.replicate j ⟨q, none⟩))
          (runMWMR A (stepMWMR A C_b ⟨q, some .collect⟩) (List.replicate j ⟨q, none⟩)) := by
      intro C_a C_b j hab
      induction j with
      | zero => exact (stepMWMR_indist A hab ⟨q, some .collect⟩ (Finset.mem_singleton_self q)).1
      | succ j ih =>
          simp only [List.replicate_succ', runMWMR_append]
          exact (stepMWMR_indist A ih ⟨q, none⟩ (Finset.mem_singleton_self q)).1
    have hloop_2 : ∀ j ≤ kc, A.isIdle ((runMWMR A
        (stepMWMR A (runMWMR A (initMWMRCfg A ids) α_2_pre) ⟨q, some .collect⟩)
        (List.replicate j ⟨q, none⟩)).proc q) = false := by
      intro j hj
      rw [← (hq_step _ _ j hind_pre).2 q (Finset.mem_singleton_self q)]
      simpa [runMWMR] using hloop_col j hj
    have hlast_2 : A.isIdle ((runMWMR A
        (stepMWMR A (runMWMR A (initMWMRCfg A ids) α_2_pre) ⟨q, some .collect⟩)
        (List.replicate (kc + 1) ⟨q, none⟩)).proc q) = true := by
      rw [← (hq_step _ _ (kc + 1) hind_pre).2 q (Finset.mem_singleton_self q)]
      simpa [runMWMR_append, runMWMR] using hidle_col
    have htr2 := runTrace_solo_op A (runTrace A (initTraceState A ids) α_2_pre) q .collect kc
      (by simpa [runTrace_cfg, initTraceState] using hidle_q2)
      (by intro j hj; simpa [runTrace_cfg, initTraceState] using hloop_2 j hj)
      (by simpa [runTrace_cfg, initTraceState] using hlast_2)
    obtain ⟨resp2, next2, hret2, hcomp2, _⟩ := htr2
    have hCk_proc :
        (runMWMR A (stepMWMR A (runMWMR A (initMWMRCfg A ids) α_1_pre) ⟨q, some .collect⟩)
          (List.replicate kc ⟨q, none⟩)).proc q =
        (runMWMR A (stepMWMR A (runMWMR A (initMWMRCfg A ids) α_2_pre) ⟨q, some .collect⟩)
          (List.replicate kc ⟨q, none⟩)).proc q :=
      (hq_step _ _ kc hind_pre).2 q (Finset.mem_singleton_self q)
    have hresp_eq : resp2 = .collectRes vals := by
      have h1 : A.step ((runMWMR A (stepMWMR A (runMWMR A (initMWMRCfg A ids) α_1_pre)
          ⟨q, some .collect⟩) (List.replicate kc ⟨q, none⟩)).proc q) =
          .returnOp (.collectRes vals) next1 := by
        simpa [runTrace_cfg, initTraceState] using hret1
      have h2 : A.step ((runMWMR A (stepMWMR A (runMWMR A (initMWMRCfg A ids) α_2_pre)
          ⟨q, some .collect⟩) (List.replicate kc ⟨q, none⟩)).proc q) =
          .returnOp resp2 next2 := by
        simpa [runTrace_cfg, initTraceState] using hret2
      rw [← hCk_proc, h1] at h2; cases h2; rfl
    have hc2_mem :
        ⟨q, .collect, α_2_pre.length, some (α_2_pre.length + kc + 1), some (.collectRes vals)⟩ ∈
          extractOps A ids α_2_full := by
      unfold extractOps α_2_full; dsimp only [β_col]; rw [runTrace_append, hcomp2, hresp_eq]
      have hstep : (runTrace A (initTraceState A ids) α_2_pre).stepIdx = α_2_pre.length := by
        simpa [initTraceState] using runTrace_stepIdx A (initTraceState A ids) α_2_pre
      rw [hstep]
      exact List.mem_append_left _ (List.mem_append_right _ (by simp))
    have htr_w := runTrace_solo_op A (runTrace A (initTraceState A ids) α₁) p (.write v_fresh) kw
      (by simpa [runTrace_cfg, initTraceState] using hidle_p)
      (by intro j hj; simpa [runTrace_cfg, initTraceState, runMWMR] using hloop_w j hj)
      (by simpa [runTrace_cfg, initTraceState, runMWMR_append, runMWMR] using hidle_w)
    obtain ⟨respw, _, _, hcomp_w, _⟩ := htr_w
    let w_star : HighOpRecord n ℕ :=
      ⟨p, .write v_fresh, α₁.length, some (α₁.length + kw + 1), some respw⟩
    have hw_star_st : w_star ∈ (runTrace A (initTraceState A ids) (α₁ ++ β_w)).completed := by
      rw [runTrace_append, hcomp_w]
      have hstep : (runTrace A (initTraceState A ids) α₁).stepIdx = α₁.length := by
        simpa [initTraceState] using runTrace_stepIdx A (initTraceState A ids) α₁
      rw [hstep]; exact List.mem_append_right _ (by simp [w_star])
    have hw_star_ops : w_star ∈ extractOps A ids α_1_full := by
      unfold extractOps
      rw [show α_1_full = (α₁ ++ β_w) ++ (γ_blk ++ β_qfin ++ β_col) by
        simp [α_1_full, α_1_pre, α_w_blk, List.append_assoc], runTrace_append]
      exact List.mem_append_left _ (runTrace_completed_mono_lb A _ _ hw_star_st)
    obtain ⟨ws1, hws1_len, hws1_mem, _, hws1_op, hws1_cov, hws1_prop⟩ :=
      hsafe ids α_1_full hinj hval_1_full _ hc1_mem rfl _ _ rfl rfl
    have hw_star_lt : α₁.length + kw + 1 < α_1_pre.length := by
      have hlen_w : β_w.length = kw + 2 := by simp [β_w]
      have hlen_pre : α_1_pre.length =
          α₁.length + β_w.length + γ_blk.length + β_qfin.length := by
        dsimp only [α_1_pre, α_w_blk]; simp [List.length_append, Nat.add_assoc]
      omega
    obtain ⟨w, hw_mem, hw_proc⟩ := List.mem_map.1
      (hws1_cov p ⟨w_star, hw_star_ops, rfl, rfl, α₁.length + kw + 1, rfl, hw_star_lt⟩)
    have hnot_p : ∀ act ∈ (γ_blk ++ β_qfin ++ β_col), act.proc ≠ p := by
      intro act hact heq
      rcases List.mem_append.1 hact with h12 | h3
      · rcases List.mem_append.1 h12 with h1 | h2
        · exact hpQ (heq ▸ honly_blk act h1)
        · exact hqp ((by simpa using honly_qfin act h2 : act.proc = q).symm.trans heq)
      · exact hqp ((by simpa using honly_col act h3 : act.proc = q).symm.trans heq)
    have hst_w_inv := runTrace_simpleInv A (initTrace_simpleInv A ids) (α₁ ++ β_w)
    obtain ⟨hinf_p_after, hcomp_p_after⟩ := runTrace_proc_not_mem_ops_lb A _ hst_w_inv hnot_p
    have hinf_p_w : (runTrace A (initTraceState A ids) (α₁ ++ β_w)).inflight p = none := by
      cases hcur : (runTrace A (initTraceState A ids) (α₁ ++ β_w)).inflight p with
      | none => rfl
      | some r0 =>
          have hni := (hst_w_inv.1 p r0 hcur).2.2
          rw [runTrace_cfg] at hni
          have hid_rw : A.isIdle ((runMWMR A (initMWMRCfg A ids) (α₁ ++ β_w)).proc p) = true := by
            simpa [β_w, initTraceState] using hidle_w
          change A.isIdle ((runMWMR A (initMWMRCfg A ids) (α₁ ++ β_w)).proc p) = false at hni
          rw [hid_rw] at hni; cases hni
    have hinf_p_end : (runTrace A (initTraceState A ids) α_1_full).inflight p = none := by
      rw [show α_1_full = (α₁ ++ β_w) ++ (γ_blk ++ β_qfin ++ β_col) by
        simp [α_1_full, α_1_pre, α_w_blk, List.append_assoc], runTrace_append, hinf_p_after, hinf_p_w]
    have hw_in_stw : w ∈ (runTrace A (initTraceState A ids) (α₁ ++ β_w)).completed := by
      have hw_ops := hws1_mem w hw_mem
      unfold extractOps at hw_ops
      rw [show α_1_full = (α₁ ++ β_w) ++ (γ_blk ++ β_qfin ++ β_col) by
        simp [α_1_full, α_1_pre, α_w_blk, List.append_assoc], runTrace_append] at hw_ops
      rcases List.mem_append.1 hw_ops with h1 | h2
      · exact hcomp_p_after w h1 hw_proc
      · rw [List.mem_filterMap] at h2; rcases h2 with ⟨x, hx, hsome⟩
        rw [List.mem_ofFn] at hx; rcases hx with ⟨r_p, hr_p⟩
        dsimp only [id] at hsome; rw [← hr_p] at hsome
        have hinv_end := runTrace_simpleInv A (initTrace_simpleInv A ids) α_1_full
        have hrp_eq : w.proc = r_p :=
          (hinv_end.1 r_p w (by
            rw [show α_1_full = (α₁ ++ β_w) ++ (γ_blk ++ β_qfin ++ β_col) by
              simp [α_1_full, α_1_pre, α_w_blk, List.append_assoc], runTrace_append]
            exact hsome)).1
        rw [← hrp_eq, hw_proc, ← runTrace_append,
          show (α₁ ++ β_w) ++ (γ_blk ++ β_qfin ++ β_col) = α_1_full by
            simp [α_1_full, α_1_pre, α_w_blk, List.append_assoc], hinf_p_end] at hsome
        cases hsome
    have hw_le_star : w.startStep ≤ α₁.length := by
      have hstep : (runTrace A (initTraceState A ids) α₁).stepIdx = α₁.length := by
        simpa [initTraceState] using runTrace_stepIdx A (initTraceState A ids) α₁
      rw [runTrace_append, hcomp_w] at hw_in_stw
      rcases List.mem_append.1 hw_in_stw with h_old | h_new
      · obtain ⟨hs, _⟩ := (runTrace_simpleInv A (initTrace_simpleInv A ids) α₁).2 w h_old; omega
      · simp only [List.mem_singleton] at h_new; subst h_new; simp [hstep]
    have hw_ge_star : α₁.length ≤ w.startStep := by
      rcases (hws1_prop w hw_mem).2 with ⟨_, _, _, hmax⟩ | ⟨_, hconc⟩
      · exact hmax w_star hw_star_ops hw_proc.symm rfl (α₁.length + kw + 1) rfl hw_star_lt
      · obtain ⟨_, ew, hew, _⟩ := hst_w_inv.2 w hw_in_stw
        have hstep : (runTrace A (initTraceState A ids) (α₁ ++ β_w)).stepIdx =
            α₁.length + β_w.length := by
          simpa [initTraceState, List.length_append] using
            runTrace_stepIdx A (initTraceState A ids) (α₁ ++ β_w)
        have hlen_pre : α_1_pre.length =
            α₁.length + β_w.length + γ_blk.length + β_qfin.length := by
          dsimp only [α_1_pre, α_w_blk]; simp [List.length_append, Nat.add_assoc]
        have := hconc ew hew; dsimp only at this; omega
    have hw_eq_star : w = w_star :=
      extractOps_unique_startStep A ids α_1_full (hws1_mem w hw_mem) hw_star_ops
        hw_proc (by dsimp only [w_star]; omega)
    have hv_in_vals : v_fresh ∈ vals := by
      obtain ⟨i_idx, hi_len, hi_eq⟩ := List.getElem_of_mem hw_mem
      have hi_lt_vals : i_idx < vals.length := by omega
      have hop := hws1_op ⟨i_idx, hi_lt_vals⟩ (by omega)
      rw [hi_eq, hw_eq_star] at hop; dsimp only [w_star] at hop
      injection hop with hv_eq; rw [hv_eq]; exact List.getElem_mem hi_lt_vals
    obtain ⟨ws2, hws2_len, hws2_mem, _, hws2_op, _, _⟩ :=
      hsafe ids α_2_full hinj hval_2_full _ hc2_mem rfl _ _ rfl rfl
    obtain ⟨iv, hiv_lt, hiv_eq⟩ := List.mem_iff_getElem.1 hv_in_vals
    have hws2_w : (ws2[iv]'(by omega)).op = .write v_fresh := by
      have := hws2_op ⟨iv, hiv_lt⟩ (by omega); rwa [hiv_eq] at this
    obtain ⟨act, hact_mem, hact_op⟩ :=
      extractOps_write_mem_sched A ids α_2_full (hws2_mem _ (List.getElem_mem _)) hws2_w
    rcases List.mem_append.1 hact_mem with h123 | hcol_m
    · rcases List.mem_append.1 h123 with h12 | hqf_m
      · rcases List.mem_append.1 h12 with hα1_m | hblk_m
        · rcases List.mem_append.1 hα1_m with hα0_m | hβ0_m
          · exact hv_fresh act hα0_m hact_op
          · rcases (soloNextList_props A p v_fresh C₀ k0).2.2.2 act hβ0_m with h_n | h_w
            · rw [h_n] at hact_op; cases hact_op
            · exfalso
              have hidx := List.mem_iff_getElem.1 hβ0_m
              rcases hidx with ⟨i0, hi0_lt, hi0_eq⟩
              have hi0_lt' : i0 < k0 := (soloNextList_props A p v_fresh C₀ k0).1 ▸ hi0_lt
              have hi0_act : act = soloNext A p v_fresh
                  (runMWMR A C₀ (soloNextList A p v_fresh C₀ i0)) := by
                rw [← hi0_eq, soloNextList_getElem A p v_fresh C₀ hi0_lt' hi0_lt]
              rw [hi0_act] at h_w
              dsimp only [soloNext] at h_w
              split_ifs at h_w with hid_i0
              exact Nat.find_min hfin_k hi0_lt' hid_i0
        · simp only [γ_blk, coverBlockStepsLB, List.mem_map] at hblk_m
          rcases hblk_m with ⟨_, _, rfl⟩; cases hact_op
      · rw [hnone_qfin act hqf_m] at hact_op; cases hact_op
    · simp only [β_col, List.mem_cons] at hcol_m
      rcases hcol_m with rfl | hrep_m
      · cases hact_op
      · rw [(List.mem_replicate.1 hrep_m).2] at hact_op; cases hact_op
  let k := Nat.find hex
  have hspec := Nat.find_spec hex
  refine ⟨k, hwo_upto k (fun j hj r' hr' hpw => Nat.find_min hex hj ⟨r', hr', hpw⟩),
    fun j hj r' hr' hpw =>
      Nat.find_min hex hj ⟨r', hr', by simpa [C₀, runMWMR_append] using hpw⟩, ?_⟩
  simpa [C₀, runMWMR_append] using hspec

-- Helper: any non-empty `β_tail` starting from `⟨p_c, some (.write v)⟩` where `p_c` stays
-- non-idle at all proper prefixes and returns to idle at the end appends `Write(v)` to `completed`.
private theorem runTrace_active_write_completes {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V)
    (st : TraceState n m ℕ S V) (p_c : Fin n) (v : ℕ) (β_tail : List (SchedStep n ℕ))
    (hidle : A.isIdle (st.cfg.proc p_c) = true) (hne : β_tail ≠ [])
    (hnone : ∀ act ∈ β_tail, act.proc = p_c → act.op? = none)
    (hloop : ∀ j < β_tail.length,
      A.isIdle ((runMWMR A (stepMWMR A st.cfg ⟨p_c, some (.write v)⟩) (β_tail.take j)).proc p_c) =
        false)
    (hlast :
      A.isIdle ((runMWMR A (stepMWMR A st.cfg ⟨p_c, some (.write v)⟩) β_tail).proc p_c) = true) :
    ⟨p_c, .write v, st.stepIdx, some (st.stepIdx + β_tail.length), some .writeDone⟩ ∈
      (runTrace A st (⟨p_c, some (.write v)⟩ :: β_tail)).completed := by
  let st₁ := stepTrace A st ⟨p_c, some (.write v)⟩
  have hst₁_cfg : st₁.cfg = stepMWMR A st.cfg ⟨p_c, some (.write v)⟩ := by
    simp [st₁, stepTrace, hidle]
  have hst₁_step : st₁.stepIdx = st.stepIdx + 1 := by simp [st₁, stepTrace, hidle]
  have hst₁_inf : st₁.inflight =
      Function.update st.inflight p_c (some ⟨p_c, .write v, st.stepIdx, none, none⟩) := by
    simp [st₁, stepTrace, hidle]
  have hst₁_comp : st₁.completed = st.completed := by simp [st₁, stepTrace, hidle]
  have hst₁_kind : A.opKind (st₁.cfg.proc p_c) = some true := by
    rw [hst₁_cfg]; unfold stepMWMR; rw [hidle]
    simp [Function.update_self, A.invoke_kind _ (.write v) (Option.isNone_iff_eq_none.1 hidle)]
  have hprefix : ∀ j < β_tail.length,
      let st_j := runTrace A st₁ (β_tail.take j)
      st_j.inflight p_c = some ⟨p_c, .write v, st.stepIdx, none, none⟩ ∧
      A.opKind (st_j.cfg.proc p_c) = some true := by
    intro j hj
    induction j with
    | zero => simp [runTrace, hst₁_inf, Function.update_self, hst₁_kind]
    | succ j ih =>
        obtain ⟨hinf_j, hkind_j⟩ := ih (by omega)
        have hlt_j : j < β_tail.length := by omega
        rw [List.take_add_one, List.getElem?_eq_getElem hlt_j, Option.toList_some, runTrace_append]
        set st_j := runTrace A st₁ (β_tail.take j)
        set act := β_tail[j]'hlt_j
        have hni_j : A.isIdle (st_j.cfg.proc p_c) = false := by
          rw [runTrace_cfg, hst₁_cfg]; exact hloop j hlt_j
        have hni_next : A.isIdle ((stepMWMR A st_j.cfg act).proc p_c) = false := by
          have := hloop (j + 1) hj
          rw [List.take_add_one, List.getElem?_eq_getElem hlt_j, Option.toList_some,
            runMWMR_append, ← hst₁_cfg, ← runTrace_cfg] at this
          exact this
        simp only [runTrace]
        by_cases hp : act.proc = p_c
        · have hop : act.op? = none := hnone act (List.getElem_mem hlt_j) hp
          have hsome_j : (A.opKind (st_j.cfg.proc p_c)).isSome := by
            simp only [SWMRAlgo.isIdle, Option.isNone_eq_false_iff] at hni_j; exact hni_j
          unfold stepTrace; rw [hop, hp, hni_j]; dsimp only
          cases hst_j : A.step (st_j.cfg.proc p_c) with
          | memOp reg bop cont =>
              refine ⟨hinf_j, ?_⟩
              simp only [stepMWMR, hop, hp, hni_j, hst_j, Function.update_self]
              rw [A.memOp_kind _ reg bop cont _ hsome_j hst_j, hkind_j]
          | localStep next =>
              refine ⟨hinf_j, ?_⟩
              simp only [stepMWMR, hop, hp, hni_j, hst_j, Function.update_self]
              rw [A.localStep_kind _ next hsome_j hst_j, hkind_j]
          | returnOp resp ni =>
              exfalso
              have hri := (A.return_kind _ resp ni hsome_j hst_j).1
              have hbad : A.isIdle ((stepMWMR A st_j.cfg act).proc p_c) = true := by
                unfold stepMWMR; rw [hop, hp, hni_j]; dsimp only; rw [hst_j]
                simp [Function.update_self, SWMRAlgo.isIdle, hri]
              rw [hbad] at hni_next; cases hni_next
        · have hne' : p_c ≠ act.proc := Ne.symm hp
          have hcfg_p : (stepTrace A st_j act).cfg.proc p_c = st_j.cfg.proc p_c := by
            rw [stepTrace_cfg]
            exact stepMWMR_proc_ne A st_j.cfg act hne'
          have hinf_p : (stepTrace A st_j act).inflight p_c = st_j.inflight p_c := by
            unfold stepTrace
            cases act.op? <;> cases A.isIdle (st_j.cfg.proc act.proc)
            · cases A.step (st_j.cfg.proc act.proc) <;> simp [Function.update_of_ne hne']
            · rfl
            · rfl
            · simp [Function.update_of_ne hne']
          exact ⟨hinf_p.trans hinf_j, hcfg_p ▸ hkind_j⟩
  have hpos : 0 < β_tail.length := List.length_pos_of_ne_nil hne
  let m0 := β_tail.length - 1
  have hm0_lt : m0 < β_tail.length := by omega
  have hsplit : β_tail = β_tail.take m0 ++ [β_tail[m0]'hm0_lt] := by
    have h1 : β_tail.take (m0 + 1) = β_tail := by
      rw [show m0 + 1 = β_tail.length from by omega, List.take_length]
    rw [List.take_add_one, List.getElem?_eq_getElem hm0_lt, Option.toList_some] at h1
    exact h1.symm
  obtain ⟨hinf_m0, hkind_m0⟩ := hprefix m0 hm0_lt
  set st_m0 := runTrace A st₁ (β_tail.take m0)
  set act_last := β_tail[m0]'hm0_lt
  have hni_m0 : A.isIdle (st_m0.cfg.proc p_c) = false := by
    rw [runTrace_cfg, hst₁_cfg]; exact hloop m0 hm0_lt
  have hid_last : A.isIdle ((stepMWMR A st_m0.cfg act_last).proc p_c) = true := by
    rw [hsplit, runMWMR_append, ← hst₁_cfg, ← runTrace_cfg] at hlast; exact hlast
  have hp_last : act_last.proc = p_c := by
    by_contra hne_p
    have hcfg_p := stepMWMR_proc_ne A st_m0.cfg act_last (Ne.symm hne_p)
    rw [hcfg_p, hni_m0] at hid_last; cases hid_last
  have hop_last : act_last.op? = none := hnone act_last (List.getElem_mem hm0_lt) hp_last
  have hsome_m0 : (A.opKind (st_m0.cfg.proc p_c)).isSome := by
    simp only [SWMRAlgo.isIdle, Option.isNone_eq_false_iff] at hni_m0; exact hni_m0
  have hidx_m0 : st_m0.stepIdx = st.stepIdx + β_tail.length := by
    rw [runTrace_stepIdx, hst₁_step, List.length_take, Nat.min_eq_left (by omega : m0 ≤ β_tail.length)]
    omega
  change ⟨p_c, .write v, st.stepIdx, some (st.stepIdx + β_tail.length), some .writeDone⟩ ∈
    (runTrace A st₁ β_tail).completed
  rw [hsplit, runTrace_append]
  change _ ∈ (stepTrace A st_m0 act_last).completed
  unfold stepTrace; rw [hop_last, hp_last, hni_m0]; dsimp only
  cases hst_last : A.step (st_m0.cfg.proc p_c) with
  | memOp reg bop cont =>
      exfalso
      have hk := A.memOp_kind _ reg bop cont
        (baseAtomicStep (st_m0.cfg.mem reg) bop).2 hsome_m0 hst_last
      have hbad : A.isIdle ((stepMWMR A st_m0.cfg act_last).proc p_c) = false := by
        unfold stepMWMR; rw [hop_last, hp_last, hni_m0]; dsimp only; rw [hst_last]
        simp [Function.update_self, SWMRAlgo.isIdle, hk, hkind_m0]
      rw [hbad] at hid_last; cases hid_last
  | localStep next =>
      exfalso
      have hk := A.localStep_kind _ next hsome_m0 hst_last
      have hbad : A.isIdle ((stepMWMR A st_m0.cfg act_last).proc p_c) = false := by
        unfold stepMWMR; rw [hop_last, hp_last, hni_m0]; dsimp only; rw [hst_last]
        simp [Function.update_self, SWMRAlgo.isIdle, hk, hkind_m0]
      rw [hbad] at hid_last; cases hid_last
  | returnOp resp ni =>
      have hresp : resp = .writeDone := (A.return_kind _ resp ni hsome_m0 hst_last).2.1 hkind_m0
      rw [← hsplit]
      dsimp only
      rw [hinf_m0]
      dsimp only
      rw [hidx_m0, hresp]
      exact List.mem_append_right _ (List.mem_singleton.2 rfl)

-- Single-step continuation matching `isHiddenAux` for bounded-length `IsHiddenIn` proofs.
private def hiddenStep1 {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (P : Finset (Fin n)) (C : MWMRCfg n m S V) (dirty : Fin m → Bool) (act : SchedStep n Val)
    (k : MWMRCfg n m S V → (Fin m → Bool) → Prop) : Prop :=
  let C' := stepMWMR A C act
  if act.proc ∈ P then
    match act.op?, A.isIdle (C.proc act.proc) with
    | none, false =>
        match A.step (C.proc act.proc) with
        | .memOp reg .read _ => dirty reg = false ∧ k C' dirty
        | .memOp reg (.write _) _ => k C' (Function.update dirty reg false)
        | _ => k C' dirty
    | _, _ => k C' dirty
  else
    match act.op?, A.isIdle (C.proc act.proc) with
    | none, false =>
        match A.step (C.proc act.proc) with
        | .memOp reg (.write _) _ => k C' (Function.update dirty reg true)
        | _ => k C' dirty
    | _, _ => k C' dirty

private theorem isHiddenIn_singleton_invoke {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (P : Finset (Fin n)) (C : MWMRCfg n m S V) (act : SchedStep n Val)
    (hp : act.proc ∉ P) {op : SWMROp Val} (hop : act.op? = some op) :
    IsHiddenIn A P C [act] := by
  change hiddenStep1 A P C (fun _ => false) act (fun _ d => ∀ r : Fin m, d r = false)
  unfold hiddenStep1; simp only [hp, ↓reduceIte]; rw [hop]
  cases hid : A.isIdle (C.proc act.proc)
  · simp
  · simp

private theorem isHiddenIn_singleton_nonwrite {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (P : Finset (Fin n)) (C : MWMRCfg n m S V) (p : Fin n) (hp : p ∉ P)
    (hni : A.isIdle (C.proc p) = false)
    (hno : ∀ reg w cont, A.step (C.proc p) ≠ .memOp reg (.write w) cont) :
    IsHiddenIn A P C [⟨p, none⟩] := by
  change hiddenStep1 A P C (fun _ => false) ⟨p, none⟩ (fun _ d => ∀ r : Fin m, d r = false)
  unfold hiddenStep1; simp only [hp, ↓reduceIte, hni]
  cases hst : A.step (C.proc p) with
  | memOp reg op cont =>
      cases op with
      | read => simp
      | write w => exact False.elim (hno reg w cont hst)
  | localStep _ => simp
  | returnOp _ _ => simp

private theorem isHiddenIn_pair_overwrite {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (P : Finset (Fin n)) (C : MWMRCfg n m S V) (p_c p : Fin n) (r₀ : Fin m)
    (hp_c : p_c ∉ P) (hp : p ∈ P)
    (hpw_c : PoisedWrite A p_c r₀ C)
    (hpw_p : PoisedWrite A p r₀ (stepMWMR A C ⟨p_c, none⟩)) :
    IsHiddenIn A P C [⟨p_c, none⟩, ⟨p, none⟩] := by
  change hiddenStep1 A P C (fun _ => false) ⟨p_c, none⟩
    (fun C₁ d₁ => hiddenStep1 A P C₁ d₁ ⟨p, none⟩ (fun _ d₂ => ∀ r : Fin m, d₂ r = false))
  obtain ⟨hid_c, w_c, cont_c, hst_c⟩ := hpw_c
  obtain ⟨hid_p, w_p, cont_p, hst_p⟩ := hpw_p
  unfold hiddenStep1
  simp only [hp_c, hp, ↓reduceIte, hid_c, hst_c, hid_p, hst_p]
  intro r
  by_cases hrr : r = r₀
  · subst hrr; simp [Function.update_self]
  · simp [Function.update_of_ne hrr]

private theorem validSchedFrom_getElem_lb {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (C : MWMRCfg n m S V) (α : List (SchedStep n Val)) (hval : ValidSchedFrom A C α)
    (t : ℕ) (ht : t < α.length) :
    stepEnabled A (runMWMR A C (α.take t)) (α[t]'ht) = true := by
  induction α generalizing C t with
  | nil => simp at ht
  | cons act α ih =>
      rcases hval with ⟨hen, hval'⟩
      cases t with
      | zero => exact hen
      | succ t => exact ih (stepMWMR A C act) hval' t (Nat.lt_of_succ_lt_succ ht)

-- Bundled context for constructing `{p, p_c}`-only hidden extensions reaching idle for `p_c`.
private structure HiddenCtx (n m : ℕ) (S V : Type) where
  A : SWMRAlgo m ℕ S V
  ids : Fin n → ℕ
  hinj : Function.Injective ids
  hsafe : HasReadingMapFor n A
  h2of : KObstructionFree 2 n m A
  hn2 : 2 ≤ n
  α₀ : List (SchedStep n ℕ)
  hα₀ : ValidSchedFrom A (initMWMRCfg A ids) α₀
  S_reg : Finset (Fin m)
  p : Fin n
  p_c : Fin n
  hpne : p ≠ p_c
  hp_cover_S : ∀ (β₀ : List (SchedStep n ℕ)),
    ScheduleOnlyOn {p, p_c} β₀ → ValidSchedFrom A (runMWMR A (initMWMRCfg A ids) α₀) β₀ →
    IsHiddenIn A (Finset.univ.erase p_c) (runMWMR A (initMWMRCfg A ids) α₀) β₀ →
    ∀ (r₀ : Fin m), r₀ ∈ S_reg → ∀ (v_avoid : ℕ),
    ∃ σ : List (SchedStep n ℕ),
      ScheduleOnlyOn {p} σ ∧
      ValidSchedFrom A (runMWMR A (runMWMR A (initMWMRCfg A ids) α₀) β₀) σ ∧
      (∀ act ∈ σ, act.op? ≠ some (.write v_avoid)) ∧
      PoisedWrite A p r₀ (runMWMR A (runMWMR A (runMWMR A (initMWMRCfg A ids) α₀) β₀) σ)
  hnone : ∀ (β : List (SchedStep n ℕ)),
    ScheduleOnlyOn {p, p_c} β →
    ValidSchedFrom A (runMWMR A (initMWMRCfg A ids) α₀) β →
    IsHiddenIn A (Finset.univ.erase p_c) (runMWMR A (initMWMRCfg A ids) α₀) β →
    ∀ r' ∉ S_reg, ¬ PoisedWrite A p_c r' (runMWMR A (initMWMRCfg A ids) (α₀ ++ β))
  γ_start : List (SchedStep n ℕ)
  hγ_only : ScheduleOnlyOn {p, p_c} γ_start
  hγ_val : ValidSchedFrom A (runMWMR A (initMWMRCfg A ids) α₀) γ_start
  hγ_hid : IsHiddenIn A (Finset.univ.erase p_c) (runMWMR A (initMWMRCfg A ids) α₀) γ_start
  v_avoid : ℕ

private def HiddenSegInfo {n m : ℕ} {S V : Type} (ctx : HiddenCtx n m S V)
    (β_ext : List (SchedStep n ℕ)) : Prop :=
  ScheduleOnlyOn {ctx.p, ctx.p_c} β_ext ∧
  ValidSchedFrom ctx.A
    (runMWMR ctx.A (runMWMR ctx.A (initMWMRCfg ctx.A ctx.ids) ctx.α₀) ctx.γ_start)
    β_ext ∧
  IsHiddenIn ctx.A (Finset.univ.erase ctx.p_c)
    (runMWMR ctx.A (initMWMRCfg ctx.A ctx.ids) ctx.α₀) (ctx.γ_start ++ β_ext) ∧
  (∀ act ∈ projSched (Finset.univ.erase ctx.p_c) β_ext, act.op? ≠ some (.write ctx.v_avoid)) ∧
  (∀ act ∈ β_ext, act.proc = ctx.p_c → act.op? = none)

private structure HiddenSegWrap {n m : ℕ} {S V : Type} (ctx : HiddenCtx n m S V) where
  β : List (SchedStep n ℕ)
  info : HiddenSegInfo ctx β
  prefix_ni : ∀ j < β.length,
    ctx.A.isIdle ((runMWMR ctx.A
      (runMWMR ctx.A (runMWMR ctx.A (initMWMRCfg ctx.A ctx.ids) ctx.α₀) ctx.γ_start)
      (β.take j)).proc ctx.p_c) = false

private noncomputable def hiddenNextSeg {n m : ℕ} {S V : Type} (ctx : HiddenCtx n m S V)
    (β_ext : List (SchedStep n ℕ)) (hinfo : HiddenSegInfo ctx β_ext)
    (hni : ctx.A.isIdle ((runMWMR ctx.A (runMWMR ctx.A (initMWMRCfg ctx.A ctx.ids) ctx.α₀)
      (ctx.γ_start ++ β_ext)).proc ctx.p_c) = false) :
    { seg : List (SchedStep n ℕ) //
      0 < seg.length ∧
      HiddenSegInfo ctx (β_ext ++ seg) ∧
      ValidSchedFrom ctx.A
        (runMWMR ctx.A (runMWMR ctx.A (initMWMRCfg ctx.A ctx.ids) ctx.α₀) (ctx.γ_start ++ β_ext))
        seg ∧
      (∃ act ∈ seg, act.proc = ctx.p_c) ∧
      (∀ j < seg.length,
        ctx.A.isIdle ((runMWMR ctx.A (runMWMR ctx.A (initMWMRCfg ctx.A ctx.ids) ctx.α₀)
          (ctx.γ_start ++ β_ext ++ seg.take j)).proc ctx.p_c) = false) } := by
  classical
  let C₀ := runMWMR ctx.A (initMWMRCfg ctx.A ctx.ids) ctx.α₀
  rcases hinfo with ⟨hβ_only, hβ_val, hβ_hid, hβ_av, hβ_none⟩
  let β := ctx.γ_start ++ β_ext
  have hβ_only' : ScheduleOnlyOn {ctx.p, ctx.p_c} β := fun act ha =>
    (List.mem_append.1 ha).elim (ctx.hγ_only act) (hβ_only act)
  have hβ_val' : ValidSchedFrom ctx.A C₀ β :=
    (validSchedFrom_append ctx.A C₀ ctx.γ_start β_ext).2 ⟨ctx.hγ_val, hβ_val⟩
  let X := runMWMR ctx.A C₀ β
  by_cases hwr : ∃ r₀ : Fin m, PoisedWrite ctx.A ctx.p_c r₀ X
  · let r₀ := Classical.choose hwr
    have hpw : PoisedWrite ctx.A ctx.p_c r₀ X := Classical.choose_spec hwr
    have hr₀_S : r₀ ∈ ctx.S_reg := by
      by_contra hnr
      exact ctx.hnone β hβ_only' hβ_val' hβ_hid r₀ hnr (by simpa [X, C₀, runMWMR_append] using hpw)
    let σ_ex := ctx.hp_cover_S β hβ_only' hβ_val' hβ_hid r₀ hr₀_S ctx.v_avoid
    let σ := Classical.choose σ_ex
    obtain ⟨hσ_only, hσ_val, hσ_av, hσ_pw⟩ := Classical.choose_spec σ_ex
    let X₁ := runMWMR ctx.A X σ
    have hpc_X₁ : X₁.proc ctx.p_c = X.proc ctx.p_c :=
      runMWMR_proc_not_mem ctx.A X fun act ha heq =>
        ctx.hpne ((Finset.mem_singleton.1 (hσ_only act ha)).symm.trans heq)
    let seg := σ ++ [⟨ctx.p_c, none⟩, ⟨ctx.p, none⟩]
    refine ⟨seg, ?_⟩
    have hpw_pc₁ : PoisedWrite ctx.A ctx.p_c r₀ X₁ := by simpa [PoisedWrite, hpc_X₁] using hpw
    obtain ⟨hpc₁_ni, w_c, cont_c, hst_c⟩ := hpw_pc₁
    have hσ_hid : IsHiddenIn ctx.A (Finset.univ.erase ctx.p_c) X σ :=
      isHiddenIn_of_onlyOn ctx.A (Finset.univ.erase ctx.p_c) X σ fun act ha =>
        (by simpa using hσ_only act ha : act.proc = ctx.p) ▸
          Finset.mem_erase.2 ⟨ctx.hpne, Finset.mem_univ ctx.p⟩
    let X₂ := stepMWMR ctx.A X₁ ⟨ctx.p_c, none⟩
    have hp_X₂ : X₂.proc ctx.p = X₁.proc ctx.p := stepMWMR_proc_ne ctx.A X₁ ⟨ctx.p_c, none⟩ ctx.hpne
    have hpw_p₁ : PoisedWrite ctx.A ctx.p r₀ X₁ := by dsimp only [X₁, σ]; exact hσ_pw
    have hpw_p₂ : PoisedWrite ctx.A ctx.p r₀ X₂ := by simpa [PoisedWrite, hp_X₂] using hpw_p₁
    obtain ⟨hid_p₁, w_p, cont_p, hst_p⟩ := hpw_p₂
    have htail_val : ValidSchedFrom ctx.A X₁ [⟨ctx.p_c, none⟩, ⟨ctx.p, none⟩] :=
      ⟨by simp [stepEnabled, hpc₁_ni], by simp [stepEnabled, X₂, hid_p₁], trivial⟩
    have htail_hid : IsHiddenIn ctx.A (Finset.univ.erase ctx.p_c) X₁ [⟨ctx.p_c, none⟩, ⟨ctx.p, none⟩] :=
      isHiddenIn_pair_overwrite ctx.A (Finset.univ.erase ctx.p_c) X₁ ctx.p_c ctx.p r₀
        (Finset.notMem_erase ctx.p_c Finset.univ)
        (Finset.mem_erase.2 ⟨ctx.hpne, Finset.mem_univ ctx.p⟩)
        ⟨hpc₁_ni, w_c, cont_c, hst_c⟩ ⟨hid_p₁, w_p, cont_p, hst_p⟩
    have hseg_val : ValidSchedFrom ctx.A X seg :=
      (validSchedFrom_append ctx.A X σ _).2 ⟨hσ_val, htail_val⟩
    have hX₂_ni : ctx.A.isIdle (X₂.proc ctx.p_c) = false := by
      have hsome : (ctx.A.opKind (X₁.proc ctx.p_c)).isSome := by
        simpa [SWMRAlgo.isIdle] using hpc₁_ni
      have hk := ctx.A.memOp_kind _ r₀ (.write w_c) cont_c
        (baseAtomicStep (X₁.mem r₀) (.write w_c)).2 hsome hst_c
      dsimp only [X₂, stepMWMR]; rw [hpc₁_ni]; dsimp only; rw [hst_c]
      simp only [Function.update_self, SWMRAlgo.isIdle, hk]
      exact hpc₁_ni
    refine ⟨by simp [seg], ⟨?_, ?_, ?_, ?_, ?_⟩, hseg_val,
      ⟨⟨ctx.p_c, none⟩, List.mem_append_right _ (by simp), rfl⟩, ?_⟩
    · intro act ha
      rcases List.mem_append.1 ha with h1 | h2
      · exact hβ_only act h1
      · rcases List.mem_append.1 h2 with h21 | h22
        · exact Finset.mem_insert.2 (Or.inl (Finset.mem_singleton.1 (hσ_only act h21)))
        · rcases List.mem_cons.1 h22 with rfl | h23
          · simp
          · rw [List.mem_singleton.1 h23]; simp
    · exact (validSchedFrom_append ctx.A _ β_ext seg).2
        ⟨hβ_val, by simpa [X, β, runMWMR_append] using hseg_val⟩
    · rw [← List.append_assoc]
      exact isHiddenIn_append ctx.A (Finset.univ.erase ctx.p_c) C₀ β seg hβ_hid
        (isHiddenIn_append ctx.A (Finset.univ.erase ctx.p_c) X σ _ hσ_hid htail_hid)
    · intro act ha
      rw [projSched_append] at ha
      rcases List.mem_append.1 ha with h1 | h2
      · exact hβ_av act h1
      · rw [projSched_append] at h2
        rcases List.mem_append.1 h2 with h21 | h22
        · exact hσ_av act (List.mem_filter.1 h21).1
        · have h22' := (List.mem_filter.1 h22).1
          rcases List.mem_cons.1 h22' with rfl | h23
          · simp
          · rw [List.mem_singleton.1 h23]; simp
    · intro act ha hp_act
      rcases List.mem_append.1 ha with h1 | h2
      · exact hβ_none act h1 hp_act
      · rcases List.mem_append.1 h2 with h21 | h22
        · exfalso; exact ctx.hpne ((Finset.mem_singleton.1 (hσ_only act h21)).symm.trans hp_act)
        · rcases List.mem_cons.1 h22 with rfl | h23
          · rfl
          · rw [List.mem_singleton.1 h23]
    · intro j hj
      have hlen_seg : seg.length = σ.length + 2 := by simp [seg]
      rw [runMWMR_append]
      change ctx.A.isIdle ((runMWMR ctx.A X (seg.take j)).proc ctx.p_c) = false
      rcases le_or_gt j σ.length with hle | hgt
      · have htake_sub : ∀ act ∈ seg.take j, act.proc ≠ ctx.p_c := by
          intro act ha heq
          have ha' : act ∈ σ := List.mem_of_mem_take (by
            simpa [seg, List.take_append_of_le_length hle] using ha)
          exact ctx.hpne ((Finset.mem_singleton.1 (hσ_only act ha')).symm.trans heq)
        rw [runMWMR_proc_not_mem ctx.A X htake_sub]; exact hni
      · have hj_eq : j = σ.length + 1 := by omega
        subst hj_eq
        have htake : seg.take (σ.length + 1) = σ ++ [⟨ctx.p_c, none⟩] := by
          simp [seg, List.take_append, List.take_of_length_le]
        rw [htake, runMWMR_append]
        exact hX₂_ni
  · let seg : List (SchedStep n ℕ) := [⟨ctx.p_c, none⟩]
    have hseg_val : ValidSchedFrom ctx.A X seg := by
      refine ⟨?_, trivial⟩
      have hni' : ctx.A.isIdle (X.proc ctx.p_c) = false := hni
      simp [stepEnabled, hni']
    have hseg_hid : IsHiddenIn ctx.A (Finset.univ.erase ctx.p_c) X seg :=
      isHiddenIn_singleton_nonwrite ctx.A (Finset.univ.erase ctx.p_c) X ctx.p_c
        (Finset.notMem_erase ctx.p_c Finset.univ) hni (fun reg w cont hst => hwr ⟨reg, hni, w, cont, hst⟩)
    refine ⟨seg, by simp [seg], ⟨?_, ?_, ?_, ?_, ?_⟩, hseg_val,
      ⟨⟨ctx.p_c, none⟩, by simp [seg], rfl⟩, ?_⟩
    · intro act ha
      rcases List.mem_append.1 ha with h1 | h2
      · exact hβ_only act h1
      · rw [List.mem_singleton.1 h2]; simp
    · exact (validSchedFrom_append ctx.A _ β_ext seg).2
        ⟨hβ_val, by simpa [X, β, runMWMR_append] using hseg_val⟩
    · rw [← List.append_assoc]
      exact isHiddenIn_append ctx.A (Finset.univ.erase ctx.p_c) C₀ β seg hβ_hid hseg_hid
    · intro act ha
      rw [projSched_append] at ha
      rcases List.mem_append.1 ha with h1 | h2
      · exact hβ_av act h1
      · have hpc_n : ctx.p_c ∉ Finset.univ.erase ctx.p_c := Finset.notMem_erase ctx.p_c Finset.univ
        simp only [seg, projSched, List.filter_cons, List.filter_nil, decide_eq_false hpc_n,
          Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at h2
    · intro act ha hp_act
      rcases List.mem_append.1 ha with h1 | h2
      · exact hβ_none act h1 hp_act
      · rw [List.mem_singleton.1 h2]
    · intro j hj
      have hj0 : j = 0 := by simp [seg] at hj; omega
      subst hj0; simpa [seg] using hni

private noncomputable def hiddenSegAccum {n m : ℕ} {S V : Type} (ctx : HiddenCtx n m S V) :
    ℕ → HiddenSegWrap ctx
  | 0 =>
      ⟨[], ⟨fun _ h => (by cases h), trivial, by simpa using ctx.hγ_hid,
          fun act ha => (by simp [projSched] at ha), fun _ h => (by cases h)⟩,
        fun _ hj => (by simp at hj)⟩
  | k + 1 =>
      let prev := hiddenSegAccum ctx k
      if hid : ctx.A.isIdle ((runMWMR ctx.A
          (runMWMR ctx.A (initMWMRCfg ctx.A ctx.ids) ctx.α₀)
          (ctx.γ_start ++ prev.β)).proc ctx.p_c) = true then
        prev
      else
        let hni : ctx.A.isIdle ((runMWMR ctx.A
            (runMWMR ctx.A (initMWMRCfg ctx.A ctx.ids) ctx.α₀)
            (ctx.γ_start ++ prev.β)).proc ctx.p_c) = false :=
          Bool.eq_false_iff.2 hid
        let s := hiddenNextSeg ctx prev.β prev.info hni
        ⟨prev.β ++ s.1, s.2.2.1, fun j hj => by
          rcases lt_trichotomy j prev.β.length with hlt | rfl | hgt
          · rw [List.take_append_of_le_length (le_of_lt hlt)]
            exact prev.prefix_ni j hlt
          · rw [List.take_append_of_le_length le_rfl, List.take_length, ← runMWMR_append]
            exact hni
          · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
            have hd_lt : d + 1 < s.1.length := by
              rw [List.length_append] at hj; omega
            have hsub : prev.β.length + d + 1 - prev.β.length = d + 1 := by omega
            have htake : (prev.β ++ s.1).take j = prev.β ++ s.1.take (d + 1) := by
              rw [hd, List.take_append, List.take_of_length_le (by omega), hsub]
            rw [htake, ← runMWMR_append, ← List.append_assoc]
            exact s.2.2.2.2.2 (d + 1) hd_lt⟩

private theorem hidden_reach_idle {n m : ℕ} {S V : Type} (ctx : HiddenCtx n m S V)
    (hγ_active : ctx.A.isIdle ((runMWMR ctx.A
      (runMWMR ctx.A (initMWMRCfg ctx.A ctx.ids) ctx.α₀) ctx.γ_start).proc ctx.p_c) = false) :
    ∃ (β_ext : List (SchedStep n ℕ)),
      β_ext ≠ [] ∧
      HiddenSegInfo ctx β_ext ∧
      (∀ j < β_ext.length,
        ctx.A.isIdle ((runMWMR ctx.A
          (runMWMR ctx.A (runMWMR ctx.A (initMWMRCfg ctx.A ctx.ids) ctx.α₀) ctx.γ_start)
          (β_ext.take j)).proc ctx.p_c) = false) ∧
      ctx.A.isIdle ((runMWMR ctx.A
        (runMWMR ctx.A (initMWMRCfg ctx.A ctx.ids) ctx.α₀) (ctx.γ_start ++ β_ext)).proc ctx.p_c) =
          true := by
  classical
  let C₀ := runMWMR ctx.A (initMWMRCfg ctx.A ctx.ids) ctx.α₀
  by_cases hdone : ∃ k : ℕ,
      ctx.A.isIdle ((runMWMR ctx.A C₀ (ctx.γ_start ++ (hiddenSegAccum ctx k).β)).proc ctx.p_c) = true
  · obtain ⟨k, hk⟩ := hdone
    have hne : (hiddenSegAccum ctx k).β ≠ [] := by
      intro hemp
      rw [hemp, List.append_nil] at hk
      rw [hk] at hγ_active; cases hγ_active
    exact ⟨(hiddenSegAccum ctx k).β, hne, (hiddenSegAccum ctx k).info,
      (hiddenSegAccum ctx k).prefix_ni, hk⟩
  · exfalso
    push Not at hdone
    have hnever : ∀ k : ℕ,
        ctx.A.isIdle ((runMWMR ctx.A C₀ (ctx.γ_start ++ (hiddenSegAccum ctx k).β)).proc ctx.p_c) =
          false :=
      fun k => Bool.eq_false_iff.2 (hdone k)
    have hstep_eq : ∀ k : ℕ,
        ∃ s_len > 0, (hiddenSegAccum ctx (k + 1)).β.length = (hiddenSegAccum ctx k).β.length + s_len ∧
          (∃ act ∈ (hiddenSegAccum ctx (k + 1)).β.drop (hiddenSegAccum ctx k).β.length,
            act.proc = ctx.p_c) ∧
          ∃ prefix_s : List (SchedStep n ℕ),
            (hiddenSegAccum ctx (k + 1)).β = (hiddenSegAccum ctx k).β ++ prefix_s ∧
            prefix_s.length = s_len := by
      intro k
      have hfalse : ¬ ctx.A.isIdle ((runMWMR ctx.A C₀
          (ctx.γ_start ++ (hiddenSegAccum ctx k).β)).proc ctx.p_c) = true := hdone k
      let s := hiddenNextSeg ctx (hiddenSegAccum ctx k).β (hiddenSegAccum ctx k).info (hnever k)
      have hfalse' : ¬ ctx.A.isIdle ((runMWMR ctx.A
          (runMWMR ctx.A (initMWMRCfg ctx.A ctx.ids) ctx.α₀)
          (ctx.γ_start ++ (hiddenSegAccum ctx k).β)).proc ctx.p_c) = true := hdone k
      have hacc : (hiddenSegAccum ctx (k + 1)).β = (hiddenSegAccum ctx k).β ++ s.1 := by
        simp only [hiddenSegAccum, eq_false hfalse', ↓reduceDIte]
        dsimp only [s]
      refine ⟨s.1.length, s.2.1, ?_, ?_, s.1, hacc, rfl⟩
      · rw [hacc, List.length_append]
      · rw [hacc, List.drop_left]; exact s.2.2.2.2.1
    have hlen_ge : ∀ k : ℕ, k ≤ (hiddenSegAccum ctx k).β.length := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
          obtain ⟨sl, hsl, hle, _⟩ := hstep_eq k
          omega
    have hprefix_le : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
        ∃ tail, (hiddenSegAccum ctx k₂).β = (hiddenSegAccum ctx k₁).β ++ tail := by
      intro k₁ k₂ hle
      induction hle with
      | refl => exact ⟨[], by simp⟩
      | @step k₂ hle ih =>
          obtain ⟨t₁, ht₁⟩ := ih
          obtain ⟨_, _, _, _, t₂, ht₂, _⟩ := hstep_eq k₂
          exact ⟨t₁ ++ t₂, by rw [ht₂, ht₁, List.append_assoc]⟩
    have hget_eq : ∀ k₁ k₂ u : ℕ,
        (h1 : u < (hiddenSegAccum ctx k₁).β.length) →
        (h2 : u < (hiddenSegAccum ctx k₂).β.length) →
        (hiddenSegAccum ctx k₁).β[u]'h1 = (hiddenSegAccum ctx k₂).β[u]'h2 := by
      intro k₁ k₂ u h1 h2
      rcases le_or_gt k₁ k₂ with hle | hlt
      · obtain ⟨t, ht⟩ := hprefix_le k₁ k₂ hle
        simp only [ht, List.getElem_append_left h1]
      · obtain ⟨t, ht⟩ := hprefix_le k₂ k₁ (le_of_lt hlt)
        simp only [ht, List.getElem_append_left h2]
    let N := (ctx.α₀ ++ ctx.γ_start).length
    let sched : ℕ → SchedStep n ℕ := fun t =>
      if ht : t < N then (ctx.α₀ ++ ctx.γ_start)[t]'ht
      else (hiddenSegAccum ctx (t - N + 1)).β[t - N]'(by have := hlen_ge (t - N + 1); omega)
    have hpre : ∀ j ≤ N, infPrefix sched j = (ctx.α₀ ++ ctx.γ_start).take j := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
          have hjN : j < N := by omega
          rw [infPrefix, ih (by omega), List.take_add_one, List.getElem?_eq_getElem hjN,
            Option.toList_some]
          simp [sched, hjN]
    have hpost : ∀ u k : ℕ, u ≤ (hiddenSegAccum ctx k).β.length →
        infPrefix sched (N + u) = (ctx.α₀ ++ ctx.γ_start) ++ (hiddenSegAccum ctx k).β.take u := by
      intro u
      induction u with
      | zero =>
          intro k _
          simpa [N] using (hpre N le_rfl).trans List.take_length
      | succ u ih =>
          intro k huk
          have hle_u : u ≤ (hiddenSegAccum ctx k).β.length := by omega
          have hlt_u : u < (hiddenSegAccum ctx k).β.length := by omega
          have hlt_u1 : u < (hiddenSegAccum ctx (u + 1)).β.length := by
            have := hlen_ge (u + 1); omega
          have heq_step : sched (N + u) = (hiddenSegAccum ctx k).β[u]'hlt_u := by
            have hnot : ¬ (N + u < N) := by omega
            simp only [sched, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
            exact hget_eq (u + 1) k u hlt_u1 hlt_u
          rw [Nat.add_succ, infPrefix, ih k hle_u, heq_step, List.append_assoc,
            List.take_add_one, List.getElem?_eq_getElem hlt_u, Option.toList_some]
    have hv_α₀γ : ValidSchedFrom ctx.A (initMWMRCfg ctx.A ctx.ids) (ctx.α₀ ++ ctx.γ_start) :=
      (validSchedFrom_append ctx.A (initMWMRCfg ctx.A ctx.ids) ctx.α₀ ctx.γ_start).2
        ⟨ctx.hα₀, ctx.hγ_val⟩
    have hv_sched : ValidInfSched ctx.A ctx.ids sched := by
      intro t
      by_cases ht : t < N
      · rw [execInf_eq_runMWMR, hpre t (le_of_lt ht)]
        have hst : sched t = (ctx.α₀ ++ ctx.γ_start)[t]'ht := by simp [sched, ht]
        rw [hst]
        exact validSchedFrom_getElem_lb ctx.A (initMWMRCfg ctx.A ctx.ids)
          (ctx.α₀ ++ ctx.γ_start) hv_α₀γ t ht
      · let u := t - N
        have ht_eq : t = N + u := by omega
        have hlt_u : u < (hiddenSegAccum ctx (u + 1)).β.length := by
          have := hlen_ge (u + 1); omega
        rw [ht_eq, execInf_eq_runMWMR, hpost u (u + 1) (le_of_lt hlt_u)]
        have hst : sched (N + u) = (hiddenSegAccum ctx (u + 1)).β[u]'hlt_u := by
          have hnot : ¬ (N + u < N) := by omega
          simp [sched, hnot]
        rw [hst, runMWMR_append, runMWMR_append]
        exact validSchedFrom_getElem_lb ctx.A (runMWMR ctx.A C₀ ctx.γ_start)
          (hiddenSegAccum ctx (u + 1)).β (hiddenSegAccum ctx (u + 1)).info.2.1 u hlt_u
    let corr : Finset (Fin n) := Finset.univ.filter (fun q => IsCorrectProc sched q)
    have hcorr : ∀ q, q ∈ corr ↔ IsCorrectProc sched q := fun q => by simp [corr]
    have hsub_corr : corr ⊆ {ctx.p, ctx.p_c} := by
      intro q hq
      obtain ⟨t, ht, hqt⟩ := (hcorr q).1 hq N
      have hnt : ¬ (t < N) := by omega
      have hmem : sched t ∈ (hiddenSegAccum ctx (t - N + 1)).β := by
        simp only [sched, hnt, ↓reduceDIte]
        exact List.getElem_mem _
      rw [← hqt]
      exact (hiddenSegAccum ctx (t - N + 1)).info.1 (sched t) hmem
    have hcard_corr : corr.card ≤ 2 :=
      (Finset.card_le_card hsub_corr).trans Finset.card_le_two
    have hpc_corr : ctx.p_c ∈ corr := by
      rw [hcorr]
      intro t0
      obtain ⟨_, _, _, ⟨act, hact_m, hact_p⟩, _⟩ := hstep_eq t0
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 hact_m
      have hlen_t0 : t0 ≤ (hiddenSegAccum ctx t0).β.length := hlen_ge t0
      have hlen_drop : idx < (hiddenSegAccum ctx (t0 + 1)).β.length -
          (hiddenSegAccum ctx t0).β.length := by
        simpa [List.length_drop] using hidx_lt
      let u := (hiddenSegAccum ctx t0).β.length + idx
      have hu_lt : u < (hiddenSegAccum ctx (t0 + 1)).β.length := by omega
      refine ⟨N + u, by omega, ?_⟩
      have hnot : ¬ (N + u < N) := by omega
      simp only [sched, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [hget_eq (u + 1) (t0 + 1) u (by have := hlen_ge (u + 1); omega) hu_lt]
      have hdrop_get : ((hiddenSegAccum ctx (t0 + 1)).β.drop
          (hiddenSegAccum ctx t0).β.length)[idx]'hidx_lt =
          (hiddenSegAccum ctx (t0 + 1)).β[u]'hu_lt := List.getElem_drop
      rw [← hdrop_get, hidx_eq, hact_p]
    have hprog := ctx.h2of ctx.ids ctx.hinj sched hv_sched corr hcorr hcard_corr ctx.p_c hpc_corr
    obtain ⟨t, ht, hpt, hop_t, hni_t, resp, ni, hret_t⟩ := hprog N
    let u := t - N
    have hni_next : ctx.A.isIdle ((execInf ctx.A ctx.ids sched (t + 1)).proc ctx.p_c) = true := by
      have hsome : (ctx.A.opKind ((execInf ctx.A ctx.ids sched t).proc ctx.p_c)).isSome := by
        simpa [SWMRAlgo.isIdle] using hni_t
      have hri := (ctx.A.return_kind _ resp ni hsome hret_t).1
      unfold execInf stepMWMR
      rw [hop_t, hpt, hni_t]; dsimp only; rw [hret_t]
      simp [Function.update_self, SWMRAlgo.isIdle, hri]
    have hle_k : u + 1 ≤ (hiddenSegAccum ctx (u + 2)).β.length := by
      have := hlen_ge (u + 2); omega
    have hexec_eq : execInf ctx.A ctx.ids sched (t + 1) =
        runMWMR ctx.A (runMWMR ctx.A C₀ ctx.γ_start)
          ((hiddenSegAccum ctx (u + 2)).β.take (u + 1)) := by
      rw [show t + 1 = N + (u + 1) from by omega, execInf_eq_runMWMR,
        hpost (u + 1) (u + 2) hle_k, runMWMR_append, runMWMR_append]
    rw [hexec_eq] at hni_next
    rcases Nat.lt_or_eq_of_le hle_k with hlt_k | heq_k
    · rw [(hiddenSegAccum ctx (u + 2)).prefix_ni (u + 1) hlt_k] at hni_next; cases hni_next
    · rw [heq_k, List.take_length, ← runMWMR_append, hnever (u + 2)] at hni_next; cases hni_next

/-- **`[ImbsKR17-P2-2]` Hidden Stepping Lemma (`hidden_until_poised_outside`):**
Given `C₀ = runMWMR A (initMWMRCfg A ids) α₀`, `p ≠ p_c`, and a `{p}`-only hiding oracle taking
any hidden `{p, p_c}`-extension and any `r₀ ∈ S_reg` (plus any `v_avoid` to exclude from `.write`
invocations) to a `{p}`-only schedule reaching `PoisedWrite A p r₀`, `2`-obstruction-freedom and
`HasReadingMapFor n` imply there exists a `{p, p_c}`-only valid schedule `β` from `C₀` in which
`Finset.univ.erase p_c` hides `p_c` and `p_c` becomes poised to write outside `S_reg`. -/
theorem hidden_until_poised_outside {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V)
    (ids : Fin n → ℕ) (hinj : Function.Injective ids)
    (hsafe : HasReadingMapFor n A) (h2of : KObstructionFree 2 n m A)
    (hn2 : 2 ≤ n) {α₀ : List (SchedStep n ℕ)}
    (hα₀ : ValidSchedFrom A (initMWMRCfg A ids) α₀)
    (S_reg : Finset (Fin m)) (p p_c : Fin n) (hpne : p ≠ p_c)
    (hp_cover_S : ∀ (β₀ : List (SchedStep n ℕ)),
      ScheduleOnlyOn {p, p_c} β₀ → ValidSchedFrom A (runMWMR A (initMWMRCfg A ids) α₀) β₀ →
      IsHiddenIn A (Finset.univ.erase p_c) (runMWMR A (initMWMRCfg A ids) α₀) β₀ →
      ∀ (r₀ : Fin m), r₀ ∈ S_reg → ∀ (v_avoid : ℕ),
      ∃ σ : List (SchedStep n ℕ),
        ScheduleOnlyOn {p} σ ∧
        ValidSchedFrom A (runMWMR A (runMWMR A (initMWMRCfg A ids) α₀) β₀) σ ∧
        (∀ act ∈ σ, act.op? ≠ some (.write v_avoid)) ∧
        PoisedWrite A p r₀ (runMWMR A (runMWMR A (runMWMR A (initMWMRCfg A ids) α₀) β₀) σ)) :
    ∃ β : List (SchedStep n ℕ),
      ScheduleOnlyOn {p, p_c} β ∧
      ValidSchedFrom A (runMWMR A (initMWMRCfg A ids) α₀) β ∧
      IsHiddenIn A (Finset.univ.erase p_c) (runMWMR A (initMWMRCfg A ids) α₀) β ∧
      ∃ r' ∉ S_reg, PoisedWrite A p_c r' (runMWMR A (initMWMRCfg A ids) (α₀ ++ β)) := by
  classical
  let C₀ := runMWMR A (initMWMRCfg A ids) α₀
  have h1of : KObstructionFree 1 n m A := kObstructionFree_mono (by decide : 1 ≤ 2) h2of
  by_contra hnone
  push Not at hnone
  let mkCtx : ∀ (γ_start : List (SchedStep n ℕ)),
      ScheduleOnlyOn {p, p_c} γ_start →
      ValidSchedFrom A C₀ γ_start →
      IsHiddenIn A (Finset.univ.erase p_c) C₀ γ_start →
      ℕ → HiddenCtx n m S V :=
    fun γ_start h1 h2 h3 va =>
      ⟨A, ids, hinj, hsafe, h2of, hn2, α₀, hα₀, S_reg, p, p_c, hpne, hp_cover_S, hnone,
        γ_start, h1, h2, h3, va⟩
  have hphase1 : ∃ γ₁ : List (SchedStep n ℕ),
      ScheduleOnlyOn {p, p_c} γ₁ ∧
      ValidSchedFrom A C₀ γ₁ ∧
      IsHiddenIn A (Finset.univ.erase p_c) C₀ γ₁ ∧
      A.isIdle ((runMWMR A C₀ γ₁).proc p_c) = true := by
    by_cases hid0 : A.isIdle (C₀.proc p_c) = true
    · exact ⟨[], fun _ h => (by cases h), trivial, fun _ => rfl, hid0⟩
    · obtain ⟨β₁, _, ⟨honly1, hval1, hhid1, _, _⟩, _, hid1⟩ :=
        hidden_reach_idle (mkCtx [] (fun _ h => (by cases h)) trivial (fun _ => rfl) 0)
          (Bool.eq_false_iff.2 hid0)
      exact ⟨β₁, honly1, by simpa [mkCtx, C₀, runMWMR] using hval1, by simpa [mkCtx, C₀] using hhid1,
        by simpa [mkCtx, C₀, runMWMR] using hid1⟩
  obtain ⟨γ₁, hγ1_only, hγ1_val, hγ1_hid, hγ1_idle⟩ := hphase1
  let v_fresh := maxWriteVal (α₀ ++ γ₁) + 1
  let γ₂ := γ₁ ++ [⟨p_c, some (.write v_fresh)⟩]
  have hγ2_only : ScheduleOnlyOn {p, p_c} γ₂ := fun act ha => by
    rcases List.mem_append.1 ha with h1 | h2
    · exact hγ1_only act h1
    · rw [List.mem_singleton.1 h2]; simp
  have hγ2_val : ValidSchedFrom A C₀ γ₂ := by
    rw [validSchedFrom_append]
    exact ⟨hγ1_val, by simp [stepEnabled, hγ1_idle], trivial⟩
  have hγ2_hid : IsHiddenIn A (Finset.univ.erase p_c) C₀ γ₂ :=
    isHiddenIn_append A (Finset.univ.erase p_c) C₀ γ₁ _ hγ1_hid
      (isHiddenIn_singleton_invoke A (Finset.univ.erase p_c) _ ⟨p_c, some (.write v_fresh)⟩
        (Finset.notMem_erase p_c Finset.univ) rfl)
  have hγ2_active : A.isIdle ((runMWMR A C₀ γ₂).proc p_c) = false := by
    dsimp only [γ₂]
    rw [runMWMR_append]
    simp only [runMWMR, stepMWMR, hγ1_idle, Function.update_self]
    exact A.invoke_not_idle _ (.write v_fresh) hγ1_idle
  obtain ⟨β_ext, hβ_ne, ⟨hβ_only, hβ_val, hβ_hid, hβ_av, hβ_none⟩, hβ_loop, hβ_last⟩ :=
    hidden_reach_idle (mkCtx γ₂ hγ2_only hγ2_val hγ2_hid v_fresh) hγ2_active
  let β_full := γ₂ ++ β_ext
  let γ_full := α₀ ++ β_full
  let α_p_only := α₀ ++ projSched (Finset.univ.erase p_c) β_full
  have hβ_full_val : ValidSchedFrom A C₀ β_full :=
    (validSchedFrom_append A C₀ γ₂ β_ext).2 ⟨hγ2_val, hβ_val⟩
  have hγ_full_val : ValidSchedFrom A (initMWMRCfg A ids) γ_full :=
    (validSchedFrom_append A (initMWMRCfg A ids) α₀ β_full).2 ⟨hα₀, hβ_full_val⟩
  have hobs2 := obs2_hidden_indist A (D := {C₀}) (P := Finset.univ.erase p_c)
    (fun X hX Y hY => by
      rcases Set.mem_singleton_iff.1 hX; rcases Set.mem_singleton_iff.1 hY
      exact ConfigIndist.refl _ _)
    (Set.mem_singleton C₀) hβ_full_val hβ_hid
  let C_B := runMWMR A (initMWMRCfg A ids) γ_full
  let C_A := runMWMR A (initMWMRCfg A ids) α_p_only
  have hαp_val : ValidSchedFrom A (initMWMRCfg A ids) α_p_only :=
    (validSchedFrom_append A (initMWMRCfg A ids) α₀ _).2 ⟨hα₀, hobs2.1 C₀ (Set.mem_singleton C₀)⟩
  have hind_erase : ConfigIndist (Finset.univ.erase p_c) C_A C_B := by
    have hC_A : C_A = runMWMR A C₀ (projSched (Finset.univ.erase p_c) β_full) := by
      simp [C_A, α_p_only, C₀, runMWMR_append]
    have hC_B : C_B = runMWMR A C₀ β_full := by
      simp [C_B, γ_full, C₀, runMWMR_append]
    rw [hC_A, hC_B]
    exact hobs2.2 _ (Set.mem_union_left _ ⟨C₀, Set.mem_singleton C₀, rfl⟩) _
      (Set.mem_union_right _ (Set.mem_singleton _))
  have hp_in_erase : p ∈ Finset.univ.erase p_c := Finset.mem_erase.2 ⟨hpne, Finset.mem_univ p⟩
  have hind_AB : ConfigIndist {p} C_A C_B :=
    hind_erase.mono (Finset.singleton_subset_iff.2 hp_in_erase)
  obtain ⟨δ_fin, hδ_only, hδ_val, hδ_idle, hδ_none⟩ :=
    solo_finish_active A ids hinj h1of hγ_full_val p
  have hδ_A : ValidSchedFrom A C_A δ_fin ∧
      ConfigIndist {p} (runMWMR A C_A δ_fin) (runMWMR A C_B δ_fin) := by
    have h_obs := obs1_only_on_indist A (D := {C_A, C_B})
      (fun X hX Y hY => by
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact ConfigIndist.refl {p} _
        · exact hind_AB
        · exact hind_AB.symm
        · exact ConfigIndist.refl {p} _)
      (Set.mem_insert_of_mem C_A (Set.mem_singleton C_B)) hδ_only hδ_val
    exact ⟨h_obs.1 C_A (Set.mem_insert C_A _),
      h_obs.2 _ ⟨C_A, Set.mem_insert C_A _, rfl⟩ _
        ⟨C_B, Set.mem_insert_of_mem C_A (Set.mem_singleton C_B), rfl⟩⟩
  let γ_pre := γ_full ++ δ_fin
  let αp_pre := α_p_only ++ δ_fin
  have hγ_pre_val : ValidSchedFrom A (initMWMRCfg A ids) γ_pre :=
    (validSchedFrom_append A _ γ_full δ_fin).2 ⟨hγ_full_val, hδ_val⟩
  have hαp_pre_val : ValidSchedFrom A (initMWMRCfg A ids) αp_pre :=
    (validSchedFrom_append A _ α_p_only δ_fin).2 ⟨hαp_val, hδ_A.1⟩
  have hidle_B : A.isIdle ((runMWMR A (initMWMRCfg A ids) γ_pre).proc p) = true := hδ_idle
  have hidle_A : A.isIdle ((runMWMR A (initMWMRCfg A ids) αp_pre).proc p) = true := by
    have hpeq := hδ_A.2.2 p (Finset.mem_singleton_self p)
    simpa [γ_pre, αp_pre, C_A, C_B, runMWMR_append, ← hpeq] using hidle_B
  obtain ⟨kc, honly_col, hval_col, hloop_col, hidle_col⟩ :=
    solo_complete_op A ids hinj h1of hγ_pre_val p hidle_B .collect
  let δ_col : List (SchedStep n ℕ) := ⟨p, some .collect⟩ :: List.replicate (kc + 1) ⟨p, none⟩
  have hind_pre : ConfigIndist {p} (runMWMR A (initMWMRCfg A ids) αp_pre)
      (runMWMR A (initMWMRCfg A ids) γ_pre) := by
    simpa [γ_pre, αp_pre, C_A, C_B, runMWMR_append] using hδ_A.2
  have hcol_A : ValidSchedFrom A (runMWMR A (initMWMRCfg A ids) αp_pre) δ_col := by
    have h_obs := obs1_only_on_indist A
      (D := {runMWMR A (initMWMRCfg A ids) αp_pre, runMWMR A (initMWMRCfg A ids) γ_pre})
      (fun X hX Y hY => by
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact ConfigIndist.refl {p} _
        · exact hind_pre
        · exact hind_pre.symm
        · exact ConfigIndist.refl {p} _)
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)) honly_col hval_col
    exact h_obs.1 _ (Set.mem_insert _ _)
  let γ_all := γ_pre ++ δ_col
  let αp_all := αp_pre ++ δ_col
  have hγ_all_val : ValidSchedFrom A (initMWMRCfg A ids) γ_all :=
    (validSchedFrom_append A _ γ_pre δ_col).2 ⟨hγ_pre_val, hval_col⟩
  have hαp_all_val : ValidSchedFrom A (initMWMRCfg A ids) αp_all :=
    (validSchedFrom_append A _ αp_pre δ_col).2 ⟨hαp_pre_val, hcol_A⟩
  have htr_B := runTrace_solo_op A (runTrace A (initTraceState A ids) γ_pre) p .collect kc
    (by simpa [runTrace_cfg, initTraceState] using hidle_B)
    (by intro j hj; simpa [runTrace_cfg, initTraceState, runMWMR] using hloop_col j hj)
    (by simpa [runTrace_cfg, initTraceState, runMWMR_append, runMWMR] using hidle_col)
  obtain ⟨resp_B, next_B, hret_B, hcomp_B, hcol_B⟩ := htr_B
  obtain ⟨vals, rfl⟩ := hcol_B rfl
  have hcB_mem :
      ⟨p, .collect, γ_pre.length, some (γ_pre.length + kc + 1), some (.collectRes vals)⟩ ∈
        extractOps A ids γ_all := by
    unfold extractOps γ_all; dsimp only [δ_col]; rw [runTrace_append, hcomp_B]
    have hstep : (runTrace A (initTraceState A ids) γ_pre).stepIdx = γ_pre.length := by
      simpa [initTraceState] using runTrace_stepIdx A (initTraceState A ids) γ_pre
    rw [hstep]; exact List.mem_append_left _ (List.mem_append_right _ (by simp))
  have hp_step : ∀ (X₁ X₂ : MWMRCfg n m S V) (j : ℕ), ConfigIndist {p} X₁ X₂ →
      ConfigIndist {p}
        (runMWMR A (stepMWMR A X₁ ⟨p, some .collect⟩) (List.replicate j ⟨p, none⟩))
        (runMWMR A (stepMWMR A X₂ ⟨p, some .collect⟩) (List.replicate j ⟨p, none⟩)) := by
    intro X₁ X₂ j hX
    induction j with
    | zero => exact (stepMWMR_indist A hX ⟨p, some .collect⟩ (Finset.mem_singleton_self p)).1
    | succ j ih =>
        simp only [List.replicate_succ', runMWMR_append]
        exact (stepMWMR_indist A ih ⟨p, none⟩ (Finset.mem_singleton_self p)).1
  have hloop_A : ∀ j ≤ kc, A.isIdle ((runMWMR A
      (stepMWMR A (runMWMR A (initMWMRCfg A ids) αp_pre) ⟨p, some .collect⟩)
      (List.replicate j ⟨p, none⟩)).proc p) = false := by
    intro j hj
    rw [(hp_step _ _ j hind_pre).2 p (Finset.mem_singleton_self p)]
    simpa [runMWMR] using hloop_col j hj
  have hlast_A : A.isIdle ((runMWMR A
      (stepMWMR A (runMWMR A (initMWMRCfg A ids) αp_pre) ⟨p, some .collect⟩)
      (List.replicate (kc + 1) ⟨p, none⟩)).proc p) = true := by
    rw [(hp_step _ _ (kc + 1) hind_pre).2 p (Finset.mem_singleton_self p)]
    simpa [runMWMR_append, runMWMR] using hidle_col
  have htr_A := runTrace_solo_op A (runTrace A (initTraceState A ids) αp_pre) p .collect kc
    (by simpa [runTrace_cfg, initTraceState] using hidle_A)
    (by intro j hj; simpa [runTrace_cfg, initTraceState] using hloop_A j hj)
    (by simpa [runTrace_cfg, initTraceState] using hlast_A)
  obtain ⟨resp_A, next_A, hret_A, hcomp_A, _⟩ := htr_A
  have hCk_proc :
      (runMWMR A (stepMWMR A (runMWMR A (initMWMRCfg A ids) αp_pre) ⟨p, some .collect⟩)
        (List.replicate kc ⟨p, none⟩)).proc p =
      (runMWMR A (stepMWMR A (runMWMR A (initMWMRCfg A ids) γ_pre) ⟨p, some .collect⟩)
        (List.replicate kc ⟨p, none⟩)).proc p :=
    (hp_step _ _ kc hind_pre).2 p (Finset.mem_singleton_self p)
  have hresp_eq : resp_A = .collectRes vals := by
    have h1 : A.step ((runMWMR A (stepMWMR A (runMWMR A (initMWMRCfg A ids) γ_pre)
        ⟨p, some .collect⟩) (List.replicate kc ⟨p, none⟩)).proc p) =
        .returnOp (.collectRes vals) next_B := by
      simpa [runTrace_cfg, initTraceState] using hret_B
    have h2 : A.step ((runMWMR A (stepMWMR A (runMWMR A (initMWMRCfg A ids) αp_pre)
        ⟨p, some .collect⟩) (List.replicate kc ⟨p, none⟩)).proc p) =
        .returnOp resp_A next_A := by
      simpa [runTrace_cfg, initTraceState] using hret_A
    rw [hCk_proc, h1] at h2; cases h2; rfl
  have hcA_mem :
      ⟨p, .collect, αp_pre.length, some (αp_pre.length + kc + 1), some (.collectRes vals)⟩ ∈
        extractOps A ids αp_all := by
    unfold extractOps αp_all; dsimp only [δ_col]; rw [runTrace_append, hcomp_A, hresp_eq]
    have hstep : (runTrace A (initTraceState A ids) αp_pre).stepIdx = αp_pre.length := by
      simpa [initTraceState] using runTrace_stepIdx A (initTraceState A ids) αp_pre
    rw [hstep]; exact List.mem_append_left _ (List.mem_append_right _ (by simp))
  let st₁ := runTrace A (initTraceState A ids) (α₀ ++ γ₁)
  have hst₁_idle : A.isIdle (st₁.cfg.proc p_c) = true := by
    simpa [st₁, runTrace_cfg, initTraceState, C₀, runMWMR_append] using hγ1_idle
  have hst₁_step : st₁.stepIdx = (α₀ ++ γ₁).length := by
    simpa [st₁, initTraceState] using runTrace_stepIdx A (initTraceState A ids) (α₀ ++ γ₁)
  have htr_fresh := runTrace_active_write_completes A st₁ p_c v_fresh β_ext hst₁_idle hβ_ne
    hβ_none
    (fun j hj => by
      simpa [mkCtx, st₁, runTrace_cfg, initTraceState, C₀, γ₂, runMWMR_append, runMWMR] using
        hβ_loop j hj)
    (by
      simpa [mkCtx, st₁, runTrace_cfg, initTraceState, C₀, γ₂, runMWMR_append, List.append_assoc,
        runMWMR] using hβ_last)
  let w_fresh : HighOpRecord n ℕ :=
    ⟨p_c, .write v_fresh, (α₀ ++ γ₁).length,
      some ((α₀ ++ γ₁).length + β_ext.length), some .writeDone⟩
  have hw_fresh_st : w_fresh ∈
      (runTrace A st₁ (⟨p_c, some (.write v_fresh)⟩ :: β_ext)).completed := by
    simpa [w_fresh, hst₁_step] using htr_fresh
  have hγ_all_split : γ_all =
      ((α₀ ++ γ₁) ++ (⟨p_c, some (.write v_fresh)⟩ :: β_ext)) ++ (δ_fin ++ δ_col) := by
    simp [γ_all, γ_pre, γ_full, β_full, γ₂, List.append_assoc]
  have hw_fresh_ops : w_fresh ∈ extractOps A ids γ_all := by
    unfold extractOps; rw [hγ_all_split, runTrace_append]
    refine List.mem_append_left _ (runTrace_completed_mono_lb A _ _ ?_)
    rw [runTrace_append]; exact hw_fresh_st
  have hw_fresh_lt : (α₀ ++ γ₁).length + β_ext.length < γ_pre.length := by
    have hne_pos : 0 < β_ext.length := List.length_pos_of_ne_nil hβ_ne
    have hlen_pre : γ_pre.length =
        (α₀ ++ γ₁).length + 1 + β_ext.length + δ_fin.length := by
      simp only [γ_pre, γ_full, β_full, γ₂, List.length_append, List.length_cons, List.length_nil]
      omega
    omega
  obtain ⟨ws1, hws1_len, hws1_mem, _, hws1_op, hws1_cov, hws1_prop⟩ :=
    hsafe ids γ_all hinj hγ_all_val _ hcB_mem rfl _ _ rfl rfl
  obtain ⟨w, hw_mem, hw_proc⟩ := List.mem_map.1
    (hws1_cov p_c ⟨w_fresh, hw_fresh_ops, rfl, rfl, (α₀ ++ γ₁).length + β_ext.length, rfl,
      hw_fresh_lt⟩)
  let st₂ := stepTrace A st₁ ⟨p_c, some (.write v_fresh)⟩
  have hst₁_inv : SimpleTraceInv A st₁ :=
    runTrace_simpleInv A (initTrace_simpleInv A ids) (α₀ ++ γ₁)
  have hst₂_inv : SimpleTraceInv A st₂ := stepTrace_simpleInv A hst₁_inv ⟨p_c, some (.write v_fresh)⟩
  have hno_pc : ∀ act ∈ β_ext ++ (δ_fin ++ δ_col), act.proc = p_c → act.op? = none := by
    intro act hact hp_act
    rcases List.mem_append.1 hact with h1 | h2
    · exact hβ_none act h1 hp_act
    · rcases List.mem_append.1 h2 with h21 | h22
      · exfalso; exact hpne ((by simpa using hδ_only act h21 : act.proc = p).symm.trans hp_act)
      · exfalso; exact hpne ((by simpa using honly_col act h22 : act.proc = p).symm.trans hp_act)
  have hno_res := runTrace_no_invoke_p A p_c st₂ hst₂_inv (β_ext ++ (δ_fin ++ δ_col)) hno_pc
  have hst₂_inf : st₂.inflight p_c =
      some ⟨p_c, .write v_fresh, (α₀ ++ γ₁).length, none, none⟩ := by
    simp [st₂, stepTrace, hst₁_idle, hst₁_step, Function.update_self]
  have hw_cases : w ∈ st₁.completed ∨ w.op = .write v_fresh := by
    have hw_ops := hws1_mem w hw_mem
    unfold extractOps at hw_ops
    have hsplit2 : γ_all = ((α₀ ++ γ₁) ++ [⟨p_c, some (.write v_fresh)⟩]) ++
        (β_ext ++ (δ_fin ++ δ_col)) := by
      simp [γ_all, γ_pre, γ_full, β_full, γ₂, List.append_assoc]
    have hst₂_eq : runTrace A (initTraceState A ids) ((α₀ ++ γ₁) ++ [⟨p_c, some (.write v_fresh)⟩]) =
        st₂ := runTrace_append A _ (α₀ ++ γ₁) _
    rw [hsplit2, runTrace_append, hst₂_eq] at hw_ops
    rcases List.mem_append.1 hw_ops with h1 | h2
    · rcases hno_res.1 w h1 hw_proc with h1a | ⟨r0, hr0, _, _, ho0⟩
      · exact Or.inl (by simpa [st₂, stepTrace, hst₁_idle] using h1a)
      · rw [hst₂_inf] at hr0; cases hr0; exact Or.inr ho0
    · rw [List.mem_filterMap] at h2; rcases h2 with ⟨x, hx, hsome⟩
      rw [List.mem_ofFn] at hx; rcases hx with ⟨r_p, hr_p⟩
      dsimp only [id] at hsome; rw [← hr_p] at hsome
      have hinv_all := runTrace_simpleInv A hst₂_inv (β_ext ++ (δ_fin ++ δ_col))
      have hrp_eq : w.proc = r_p := (hinv_all.1 r_p w hsome).1
      rw [← hrp_eq, hw_proc] at hsome
      obtain ⟨r0, hr0, _, _, ho0⟩ := hno_res.2 w hsome
      rw [hst₂_inf] at hr0; cases hr0; exact Or.inr ho0
  have hw_op : w.op = .write v_fresh := by
    rcases hw_cases with hw_old | hw_new
    · exfalso
      obtain ⟨hs_lt, ew, hew, hew_lt⟩ := hst₁_inv.2 w hw_old
      rw [hst₁_step] at hs_lt hew_lt
      rcases (hws1_prop w hw_mem).2 with ⟨_, _, _, hmax⟩ | ⟨_, hconc⟩
      · have := hmax w_fresh hw_fresh_ops hw_proc.symm rfl ((α₀ ++ γ₁).length + β_ext.length) rfl
          hw_fresh_lt
        dsimp only [w_fresh] at this; omega
      · have := hconc ew hew; dsimp only at this; omega
    · exact hw_new
  have hv_in_vals : v_fresh ∈ vals := by
    obtain ⟨i_idx, hi_len, hi_eq⟩ := List.getElem_of_mem hw_mem
    have hi_lt_vals : i_idx < vals.length := by omega
    have hop := hws1_op ⟨i_idx, hi_lt_vals⟩ (by omega)
    rw [hi_eq, hw_op] at hop; injection hop with hv_eq; rw [hv_eq]
    exact List.getElem_mem hi_lt_vals
  obtain ⟨ws2, hws2_len, hws2_mem, _, hws2_op, _, _⟩ :=
    hsafe ids αp_all hinj hαp_all_val _ hcA_mem rfl _ _ rfl rfl
  obtain ⟨iv, hiv_lt, hiv_eq⟩ := List.mem_iff_getElem.1 hv_in_vals
  have hws2_w : (ws2[iv]'(by omega)).op = .write v_fresh := by
    have := hws2_op ⟨iv, hiv_lt⟩ (by omega); rwa [hiv_eq] at this
  obtain ⟨act, hact_mem, hact_op⟩ :=
    extractOps_write_mem_sched A ids αp_all (hws2_mem _ (List.getElem_mem _)) hws2_w
  rcases List.mem_append.1 hact_mem with h12 | hcol_m
  · rcases List.mem_append.1 h12 with hαp_m | hδ_m
    · rcases List.mem_append.1 hαp_m with hα0_m | hproj_m
      · have hle := write_val_le_maxWriteVal (α₀ ++ γ₁) (List.mem_append_left _ hα0_m) hact_op
        omega
      · rw [show β_full = γ₁ ++ ([⟨p_c, some (.write v_fresh)⟩] ++ β_ext) by
          simp [β_full, γ₂, List.append_assoc], projSched_append, projSched_append] at hproj_m
        rcases List.mem_append.1 hproj_m with hγ1_m | h23
        · have hγ1_sub : act ∈ γ₁ := (List.mem_filter.1 hγ1_m).1
          have hle := write_val_le_maxWriteVal (α₀ ++ γ₁) (List.mem_append_right _ hγ1_sub) hact_op
          omega
        · rcases List.mem_append.1 h23 with hsing_m | hβext_m
          · have hpc_n : p_c ∉ Finset.univ.erase p_c := Finset.notMem_erase p_c Finset.univ
            simp only [projSched, List.filter_cons, List.filter_nil, hpc_n, decide_false,
              Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hsing_m
          · exact hβ_av act hβext_m hact_op
    · rw [hδ_none act hδ_m] at hact_op; cases hact_op
  · simp only [δ_col, List.mem_cons] at hcol_m
    rcases hcol_m with rfl | hrep_m
    · cases hact_op
    · rw [(List.mem_replicate.1 hrep_m).2] at hact_op; cases hact_op

end PNP.ImbsKR17ConfusionGraphPrimitives
