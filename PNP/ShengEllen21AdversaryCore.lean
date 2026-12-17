/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.ShengEllen21SyncMPCore
import PNP.ShengEllen21BinaryExtTheorem
import PNP.ShengEllen21BadAlgoTheorem

/-!
# Adaptive Adversary Core for Extension-Based Synchronous Proofs (Sheng & Ellen 2021, Section 5)

This module formalizes the adaptive adversary `A` and its Phase `0` through Phase `t - 1`
invariants from Section 5 of Yilun Sheng and Faith Ellen, *"Extension-Based Proofs for
Synchronous Message Passing"*, *35th International Symposium on Distributed Computing (DISC 2021)*,
LIPIcs Vol. 209, Article No. 36, pp. 36:1–36:17, `doi:10.4230/LIPIcs.DISC.2021.36`.

## Main Components

1. **Counting, Minimal Adopter Selection, and `2k + 1` Active-Process Bound (`Section 1`):**
   - `adoptersOf`, `adopterCount`, `seenCountOf_le_adopterCount`: Exact active adopter sets and
     multiplicity bounds linking round-`t` seen counts to penultimate adopter counts.
   - `argMinLex`, `pickMinAdopter`, `pickMinAdopterNe`: Deterministic minimal-count value
     selection on `Fin (k + 1)` with tie-breaking by smallest index.
   - `activeSet_card_eq_sub_of_full_adoptSet` and `adopterCount_pickMinAdopter_le_one`:
     Every `(t - 1)`-round `k`-crash execution retaining all `k + 1` adopted values loses exactly
     `k` processes per round, leaving `2k + 1` active processes (`adopterCount C m* ≤ 1`).
2. **Adaptive Adversary `A` and Phases `0 .. t - 1` Properties (`Section 2`):**
   - `adversaryA`: Full `ExtResponder (k * (t + 1) + 1) t k (Fin (k + 1))` across Phases
     `0`, `1 .. t - 2`, `t - 1`, and `t`.
   - `adversaryA_obs8` (**Observation 8**), `adversaryA_obs9` (**Observation 9**),
     `adversaryA_obs10` (**Observation 10**), `adversaryA_obs11` (**Observation 11**),
     `adversaryA_lemma12` (**Lemma 12**), and `adversaryA_lemma13` (**Lemma 13**).
-/

set_option autoImplicit false

namespace PNP.ShengEllen21AdversaryCore

open PNP.ShengEllen21SyncMPCore
open PNP.ShengEllen21BinaryExtTheorem
open PNP.ShengEllen21BadAlgoTheorem

/-! ## Section 1: Adopter Counting, Minimal Selection, and Reachability Bounds -/

/-- Lower bound on the cardinality of a pairwise disjoint `Finset.biUnion` from uniform lower
bounds on each fiber. -/
theorem card_mul_le_card_biUnion {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {f : α → Finset β} {d : ℕ}
    (hDisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (f a) (f b))
    (hGe : ∀ a ∈ S, d ≤ (f a).card) :
    d * S.card ≤ (S.biUnion f).card := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.biUnion_insert, Finset.card_union_of_disjoint]
    · have ih' := ih
        (fun x hx y hy hxy =>
          hDisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
        (fun x hx => hGe x (Finset.mem_insert_of_mem hx))
      have haGe := hGe a (Finset.mem_insert_self a S)
      nlinarith
    · rw [Finset.disjoint_biUnion_right]
      intro x hx
      exact hDisj a (Finset.mem_insert_self a S) x (Finset.mem_insert_of_mem hx)
        (fun h => ha (h ▸ hx))

/-- Sender-witness helper for `FullView.adopt` over a single round. -/
theorem adopt_stepConfig_mem_src {n k : ℕ}
    {C : SyncConfig n (Fin (k + 1))} {σ : OneRoundSched n} {i : Fin n}
    {vi vi' : FullView n (Fin (k + 1))}
    (hCi : C i = some vi) (hStep : stepConfig C σ i = some vi') :
    vi'.adopt = vi.adopt ∨
      ∃ j vj, C j = some vj ∧ i ∈ σ j ∧ vj.adopt = vi'.adopt := by
  have adoptList_mem_aux : ∀ (b : Fin (k + 1)) (xs : List (Option (FullView n (Fin (k + 1))))),
      adoptList b xs = b ∨ ∃ v, some v ∈ xs ∧ adoptList b xs = v.adopt := by
    intro b xs
    induction xs generalizing b with
    | nil => exact .inl rfl
    | cons x xs ih =>
      cases x with
      | none =>
        rcases ih b with h | ⟨v, hv, heq⟩
        · exact .inl h
        · exact .inr ⟨v, by simp [hv], heq⟩
      | some w =>
        rcases ih (min b w.adopt) with h | ⟨v, hv, heq⟩
        · rw [adoptList, h]
          rcases le_total b w.adopt with hbw | hwb
          · exact .inl (min_eq_left hbw)
          · exact .inr ⟨w, by simp, min_eq_right hwb⟩
        · exact .inr ⟨v, by simp [hv], heq⟩
  by_cases hσ : σ i = Finset.univ
  · simp only [stepConfig, hCi, hσ, ↓reduceIte, Option.some.injEq] at hStep
    subst hStep
    rcases adoptList_mem_aux vi.adopt (buildRecv C σ i) with hbase | ⟨w, hw, heq⟩
    · exact .inl hbase
    · simp only [buildRecv, List.mem_map, List.mem_finRange] at hw
      rcases hw with ⟨j, _, hj⟩
      by_cases hrecv : j ≠ i ∧ i ∈ σ j
      · simp only [hrecv.1, hrecv.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hj
        exact .inr ⟨j, w, hj, hrecv.2, heq.symm⟩
      · simp only [hrecv, ↓reduceIte] at hj
        cases hj
  · simp [stepConfig, hCi, hσ] at hStep

/-- Set of active processes in configuration `C` whose adopted value is `m`. -/
def adoptersOf {n k : ℕ} (C : SyncConfig n (Fin (k + 1))) (m : Fin (k + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun j => (C j).map FullView.adopt = some m

/-- Number of active processes in configuration `C` whose adopted value is `m`. -/
def adopterCount {n k : ℕ} (C : SyncConfig n (Fin (k + 1))) (m : Fin (k + 1)) : ℕ :=
  (adoptersOf C m).card

/-- Membership characterization for `adoptersOf C m`. -/
theorem mem_adoptersOf_iff {n k : ℕ} {C : SyncConfig n (Fin (k + 1))} {m : Fin (k + 1)}
    {j : Fin n} :
    j ∈ adoptersOf C m ↔ ∃ v, C j = some v ∧ v.adopt = m := by
  simp only [adoptersOf, Finset.mem_filter, Finset.mem_univ, true_and, Option.map_eq_some_iff]

/-- Every process in `adoptersOf C m` is active in `C`. -/
theorem adoptersOf_subset_activeSet {n k : ℕ} (C : SyncConfig n (Fin (k + 1)))
    (m : Fin (k + 1)) :
    adoptersOf C m ⊆ activeSet C := fun j hj => by
  rcases mem_adoptersOf_iff.mp hj with ⟨v, hv, _⟩
  simp [activeSet, hv]

/-- Adopter sets for distinct values are disjoint. -/
theorem adoptersOf_disjoint {n k : ℕ} (C : SyncConfig n (Fin (k + 1)))
    {m₁ m₂ : Fin (k + 1)} (hne : m₁ ≠ m₂) :
    Disjoint (adoptersOf C m₁) (adoptersOf C m₂) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rcases mem_adoptersOf_iff.mp hj1 with ⟨v1, h1, ha1⟩
  rcases mem_adoptersOf_iff.mp hj2 with ⟨v2, h2, ha2⟩
  rw [h1] at h2
  injection h2 with hEq
  exact hne (ha1.symm.trans (hEq ▸ ha2))

/-- Union of `adoptersOf C` over all values equals `activeSet C`. -/
theorem biUnion_adoptersOf {n k : ℕ} (C : SyncConfig n (Fin (k + 1))) :
    (Finset.univ : Finset (Fin (k + 1))).biUnion (adoptersOf C) = activeSet C := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_adoptersOf_iff, activeSet,
    Finset.mem_filter, Option.isSome_iff_exists]
  exact ⟨fun ⟨_, v, hv, _⟩ => ⟨v, hv⟩, fun ⟨v, hv⟩ => ⟨v.adopt, v, hv, rfl⟩⟩

/-- Union of `adoptersOf C` over values different from `m` equals `activeSet C \ adoptersOf C m`. -/
theorem erase_biUnion_adoptersOf {n k : ℕ} (C : SyncConfig n (Fin (k + 1)))
    (m : Fin (k + 1)) :
    (Finset.univ.erase m : Finset (Fin (k + 1))).biUnion (adoptersOf C) =
      activeSet C \ adoptersOf C m := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
    Finset.mem_sdiff, mem_adoptersOf_iff, activeSet, Finset.mem_filter, Option.isSome_iff_exists]
  constructor
  · rintro ⟨m', hm', v, hv, hAd⟩
    refine ⟨⟨v, hv⟩, ?_⟩
    rintro ⟨v', hv', hAd'⟩
    rw [hv] at hv'; injection hv' with heq
    exact hm' (hAd.symm.trans (heq ▸ hAd'))
  · rintro ⟨⟨v, hv⟩, hNot⟩
    refine ⟨v.adopt, fun hEq => hNot ⟨v, hv, hEq⟩, v, hv, rfl⟩

/-- `adoptersOf C m` is nonempty (equivalently `1 ≤ adopterCount C m`) iff `m ∈ adoptSet C`. -/
theorem adoptersOf_nonempty_iff_mem_adoptSet {n k : ℕ}
    (C : SyncConfig n (Fin (k + 1))) (m : Fin (k + 1)) :
    (adoptersOf C m).Nonempty ↔ m ∈ adoptSet C := by
  simp only [Finset.Nonempty, mem_adoptersOf_iff, adoptSet, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, v, hv, rfl⟩
    exact ⟨j, by simp [hv]⟩
  · rintro ⟨j, hj⟩
    cases hCj : C j with
    | none => simp [hCj] at hj
    | some v =>
      rw [hCj, Finset.mem_singleton] at hj
      exact ⟨j, v, hCj, hj.symm⟩

/-- Equivalently `1 ≤ adopterCount C m ↔ m ∈ adoptSet C`. -/
theorem one_le_adopterCount_iff_mem_adoptSet {n k : ℕ}
    (C : SyncConfig n (Fin (k + 1))) (m : Fin (k + 1)) :
    1 ≤ adopterCount C m ↔ m ∈ adoptSet C :=
  Iff.trans ⟨fun h => Finset.card_pos.mp h, fun h => Finset.card_pos.mpr h⟩
    (adoptersOf_nonempty_iff_mem_adoptSet C m)

/-- Set of active processes in `C` adopting a value strictly below `m`. -/
def adoptedBelow {n k : ℕ} (C : SyncConfig n (Fin (k + 1))) (m : Fin (k + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun j => (C j).map (fun v => decide (v.adopt < m)) = some true

/-- Membership characterization for `adoptedBelow C m`. -/
theorem mem_adoptedBelow_iff {n k : ℕ} {C : SyncConfig n (Fin (k + 1))} {m : Fin (k + 1)}
    {j : Fin n} :
    j ∈ adoptedBelow C m ↔ ∃ v, C j = some v ∧ v.adopt < m := by
  simp only [adoptedBelow, Finset.mem_filter, Finset.mem_univ, true_and, Option.map_eq_some_iff,
    decide_eq_true_eq]

/-- Every value `m` is seen by process `i` in `buildRecv C σ i` at most `adopterCount C m` times. -/
theorem seenCountOf_le_adopterCount {n k : ℕ}
    {C : SyncConfig n (Fin (k + 1))} {σ : OneRoundSched n} {i : Fin n}
    {si : FullView n (Fin (k + 1))} (hCi : C i = some si) (m : Fin (k + 1)) :
    seenCountOf si i (buildRecv C σ i) m ≤ adopterCount C m := by
  let S : Finset (Fin n) :=
    (Finset.univ.erase i).filter fun j =>
      (getRecv (buildRecv C σ i) j).map FullView.adopt = some m
  have hSub : S ⊆ (adoptersOf C m).erase i := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjEr, hjMap⟩
    rw [getRecv_buildRecv] at hjMap
    split_ifs at hjMap
    · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hjEr).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjMap⟩⟩
    · simp at hjMap
  have hRecvLe : recvValCount i (buildRecv C σ i) m ≤ ((adoptersOf C m).erase i).card :=
    Finset.card_le_card hSub
  dsimp only [seenCountOf]
  by_cases hEq : si.adopt = m
  · have hiMem : i ∈ adoptersOf C m := mem_adoptersOf_iff.mpr ⟨si, hCi, hEq⟩
    have hErCard : ((adoptersOf C m).erase i).card + 1 = adopterCount C m :=
      Finset.card_erase_add_one hiMem
    simp only [hEq, ↓reduceIte]
    omega
  · have hErLe : ((adoptersOf C m).erase i).card ≤ adopterCount C m := Finset.card_erase_le
    simp only [hEq, ↓reduceIte, Nat.add_zero]
    omega

/-- Deterministic minimal-score selector on a nonempty `Finset (Fin (k + 1))`, breaking ties by
smallest value. -/
def argMinLex {k : ℕ} (S : Finset (Fin (k + 1))) (hS : S.Nonempty)
    (score : Fin (k + 1) → ℕ) : Fin (k + 1) :=
  let minScore := (S.image score).min' (hS.image score)
  let ties := S.filter fun v => score v = minScore
  have hTies : ties.Nonempty := by
    obtain ⟨w, hwS, hwMin⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hS.image score))
    exact ⟨w, Finset.mem_filter.mpr ⟨hwS, hwMin⟩⟩
  ties.min' hTies

/-- `argMinLex S hS score` always belongs to `S`. -/
theorem argMinLex_mem {k : ℕ} (S : Finset (Fin (k + 1))) (hS : S.Nonempty)
    (score : Fin (k + 1) → ℕ) :
    argMinLex S hS score ∈ S := by
  dsimp only [argMinLex]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

/-- `argMinLex S hS score` attains the minimum of `score` over `S`. -/
theorem argMinLex_le {k : ℕ} (S : Finset (Fin (k + 1))) (hS : S.Nonempty)
    (score : Fin (k + 1) → ℕ) {x : Fin (k + 1)} (hx : x ∈ S) :
    score (argMinLex S hS score) ≤ score x := by
  dsimp only [argMinLex]
  have hMinEq := (Finset.mem_filter.mp (Finset.min'_mem _ (by
    obtain ⟨w, hwS, hwMin⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hS.image score))
    exact ⟨w, Finset.mem_filter.mpr ⟨hwS, hwMin⟩⟩))).2
  rw [hMinEq]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem score hx)

/-- Smallest value in `Fin (k + 1)` adopted by the fewest active processes in `C` (`m*`). -/
def pickMinAdopter {n k : ℕ} (C : SyncConfig n (Fin (k + 1))) : Fin (k + 1) :=
  argMinLex Finset.univ Finset.univ_nonempty (adopterCount C)

/-- Minimality of `pickMinAdopter C` over all values in `Fin (k + 1)`. -/
theorem pickMinAdopter_le {n k : ℕ} (C : SyncConfig n (Fin (k + 1))) (v : Fin (k + 1)) :
    adopterCount C (pickMinAdopter C) ≤ adopterCount C v :=
  argMinLex_le Finset.univ Finset.univ_nonempty (adopterCount C) (Finset.mem_univ v)

/-- Smallest value in `Fin (k + 1) \ {m}` adopted by the fewest active processes in `C` (`m'`). -/
def pickMinAdopterNe {n k : ℕ} (C : SyncConfig n (Fin (k + 1))) (hk : 1 ≤ k)
    (m : Fin (k + 1)) : Fin (k + 1) :=
  argMinLex (Finset.univ.erase m)
    (Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega))
    (adopterCount C)

/-- `pickMinAdopterNe C hk m` is always distinct from `m`. -/
theorem pickMinAdopterNe_ne {n k : ℕ} (C : SyncConfig n (Fin (k + 1))) (hk : 1 ≤ k)
    (m : Fin (k + 1)) :
    pickMinAdopterNe C hk m ≠ m := by
  have hMem := argMinLex_mem (Finset.univ.erase m)
    (Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega))
    (adopterCount C)
  exact (Finset.mem_erase.mp hMem).1

/-- Minimality of `pickMinAdopterNe C hk m` among all values distinct from `m`. -/
theorem pickMinAdopterNe_le {n k : ℕ} (C : SyncConfig n (Fin (k + 1))) (hk : 1 ≤ k)
    {m m'' : Fin (k + 1)} (hm'' : m'' ≠ m) :
    adopterCount C (pickMinAdopterNe C hk m) ≤ adopterCount C m'' :=
  argMinLex_le (Finset.univ.erase m) _ (adopterCount C)
    (Finset.mem_erase.mpr ⟨hm'', Finset.mem_univ m''⟩)

/-- If a `k`-crash schedule `σs` from `C` preserves all `k + 1` adopted values, then every round
crashes exactly `k` processes. -/
theorem activeSet_card_eq_sub_of_full_adoptSet {n k : ℕ}
    (C : SyncConfig n (Fin (k + 1))) (σs : List (OneRoundSched n))
    (hv : ValidSched C k σs)
    (hFull : (adoptSet (runSched C σs)).card = k + 1) :
    (activeSet (runSched C σs)).card + k * σs.length = (activeSet C).card := by
  induction σs generalizing C with
  | nil => simp
  | cons σ rest ih =>
    rcases hv with ⟨_, hCrashLe, hRest⟩
    rw [runSched_cons] at hFull
    have hFullStep : (adoptSet (stepConfig C σ)).card = k + 1 := by
      have hLe1 : (adoptSet (runSched (stepConfig C σ) rest)).card ≤
          (adoptSet (stepConfig C σ)).card :=
        Finset.card_le_card (adoptSet_runSched_subset (stepConfig C σ) rest)
      have hLe2 : (adoptSet (stepConfig C σ)).card ≤ k + 1 := by
        calc (adoptSet (stepConfig C σ)).card
            ≤ (Finset.univ : Finset (Fin (k + 1))).card := Finset.card_le_univ _
          _ = k + 1 := Fintype.card_fin (k + 1)
      omega
    have hCrashGe : k ≤ (σ.crashesIn C).card := by
      by_contra hlt
      have hLe := lemma2_adoptSet_card_le C σ (not_le.mp hlt)
      omega
    have hCrashEq : (σ.crashesIn C).card = k := by omega
    have hCons := activeSet_card_add_crashesIn C σ
    have ih' := ih (stepConfig C σ) hRest hFull
    simp only [runSched_cons, List.length_cons] at ih' ⊢
    nlinarith

/-- Any configuration reachable in `t - 1` valid `k`-crash rounds with all `k + 1` adopted values
has exactly `2k + 1` active processes. -/
theorem activeSet_card_eq_two_k_add_one {t k : ℕ} (ht : 1 ≤ t)
    (x : InitCfg (k * (t + 1) + 1) (Fin (k + 1)))
    {σs : List (OneRoundSched (k * (t + 1) + 1))}
    (hlen : σs.length = t - 1) (hv : ValidSched (initSyncCfg x) k σs)
    (hFull : (adoptSet (runSched (initSyncCfg x) σs)).card = k + 1) :
    (activeSet (runSched (initSyncCfg x) σs)).card = 2 * k + 1 := by
  have hSub := activeSet_card_eq_sub_of_full_adoptSet (initSyncCfg x) σs hv hFull
  rw [activeSet_card_initSyncCfg, hlen] at hSub
  have ht1 : t + 1 = (t - 1) + 2 := by omega
  have hMul : k * (t + 1) = k * (t - 1) + 2 * k := by rw [ht1, mul_add]; ring
  omega

/-- For any configuration reachable from `initSyncCfg x` in `t - 1` valid `k`-crash rounds, the
least-adopted value `m* = pickMinAdopter C` is adopted by at most `1` active process. -/
theorem adopterCount_pickMinAdopter_le_one {t k : ℕ} (ht : 1 ≤ t)
    (x : InitCfg (k * (t + 1) + 1) (Fin (k + 1)))
    {σs : List (OneRoundSched (k * (t + 1) + 1))}
    (hlen : σs.length = t - 1) (hv : ValidSched (initSyncCfg x) k σs) :
    let C := runSched (initSyncCfg x) σs
    adopterCount C (pickMinAdopter C) ≤ 1 := by
  dsimp only
  set C := runSched (initSyncCfg x) σs
  by_cases hFull : (adoptSet C).card = k + 1
  · have hAct := activeSet_card_eq_two_k_add_one ht x hlen hv hFull
    by_contra hGt
    have hGe2 : ∀ v : Fin (k + 1), 2 ≤ (adoptersOf C v).card := fun v =>
      le_trans (not_le.mp hGt) (pickMinAdopter_le C v)
    have hMul := card_mul_le_card_biUnion (S := (Finset.univ : Finset (Fin (k + 1))))
      (fun a _ b _ hab => adoptersOf_disjoint C hab)
      (fun a _ => hGe2 a)
    rw [biUnion_adoptersOf, hAct, Finset.card_univ, Fintype.card_fin] at hMul
    omega
  · have hNeUniv : adoptSet C ≠ Finset.univ := fun hEq => by
      have hc := congrArg Finset.card hEq
      rw [Finset.card_univ, Fintype.card_fin] at hc
      exact hFull hc
    have hExists : ∃ v : Fin (k + 1), v ∉ adoptSet C := by
      by_contra hAll
      apply hNeUniv
      ext v
      simp only [Finset.mem_univ, iff_true]
      by_contra hv
      exact hAll ⟨v, hv⟩
    rcases hExists with ⟨v, hvNot⟩
    have hvZero : adopterCount C v = 0 := by
      by_contra hPos
      have hMem := (one_le_adopterCount_iff_mem_adoptSet C v).mp (by omega)
      exact hvNot hMem
    have hLe := pickMinAdopter_le C v
    omega

/-! ## Section 2: Adaptive Adversary `A` and Phases `0 .. t - 1` Properties -/

/-- Phase-0 query responder of the adaptive adversary `A`. -/
def resp0A (t k : ℕ) (q : Phase0Query (k * (t + 1) + 1) (Fin (k + 1))) :
    Phase0Answer (k * (t + 1) + 1) :=
  let n := k * (t + 1) + 1
  let targetSet : Finset (Fin n) := q.participants.filter fun j => q.initCfg j = q.targetVal
  let dropSet : Finset (Fin n) :=
    Finset.univ.filter fun j => j ∉ q.participants ∨ q.initCfg j < q.targetVal
  if hTarget : targetSet.Nonempty ∧ dropSet.card ≤ q.crashBound then
    let pi := targetSet.min' hTarget.1
    let C0 := initSyncCfg q.initCfg
    let γ := schedBetaLt C0 q.participants q.targetVal
    some (extendFailFree C0 γ t, pi)
  else
    none

/-- Phase-`r` (`1 ≤ r ≤ t - 1`) query responder of the adaptive adversary `A`. -/
def respRBodyA (t k : ℕ) (hk : 2 ≤ k) (r : ℕ)
    (C : SyncConfig (k * (t + 1) + 1) (Fin (k + 1)))
    (q : PhaseRQuery (k * (t + 1) + 1) (Fin (k + 1))) :
    PhaseRAnswer (k * (t + 1) + 1) :=
  let C' := stepConfig C q.stepSched
  let Q' := activeSet C'
  let targetSet := adoptersOf C' q.targetVal
  if r < t - 1 then
    let dropSet := adoptedBelow C' q.targetVal
    if h : targetSet.Nonempty ∧ dropSet.card ≤ q.crashBound then
      let pi := targetSet.min' h.1
      let γ := schedBetaLt C' Q' q.targetVal
      some (extendFailFree C' γ (t - r), pi)
    else
      none
  else
    if h : targetSet.Nonempty then
      let pi := targetSet.min' h
      let m' := pickMinAdopterNe C' (by omega : 1 ≤ k) q.targetVal
      if adopterCount C' m' ≤ q.crashBound then
        some ([schedBetaEq C' Q' m'], pi)
      else if 2 ≤ adopterCount C' q.targetVal then
        some ([schedAlpha C' Q'], pi)
      else
        none
    else
      none

/-- Phase-`t` query responder of the adaptive adversary `A`. -/
def respTA (t k : ℕ)
    (C : SyncConfig (k * (t + 1) + 1) (Fin (k + 1)))
    (q : PhaseTQuery (k * (t + 1) + 1)) : Fin (k + 1) :=
  let mStar := pickMinAdopter C
  match stepConfig C q.stepSched q.proc with
  | some v => (badAlgo (k * (t + 1) + 1) t k mStar).decide q.proc v
  | none => ⟨0, Nat.succ_pos k⟩

/-- Complete `(t + 1)`-phase adaptive adversary `A` (`2 ≤ t`, `2 ≤ k`, `n = k * (t + 1) + 1`). -/
def adversaryA {t k : ℕ} (_ht : 2 ≤ t) (hk : 2 ≤ k) :
    ExtResponder (k * (t + 1) + 1) t k (Fin (k + 1)) where
  resp0 := resp0A t k
  respR r _ _ C q := respRBodyA t k hk r C q
  respT := respTA t k

private theorem schedBetaLt_step_props {n k : ℕ} (hn : 2 ≤ n)
    {C : SyncConfig n (Fin (k + 1))} {Q : Finset (Fin n)} {m : Fin (k + 1)}
    {pi : Fin n} {vpi : FullView n (Fin (k + 1))}
    (hpiQ : pi ∈ Q)
    (hCpi : C pi = some vpi) (hAdpi : vpi.adopt = m) :
    let γ := schedBetaLt C Q m
    let C1 := stepConfig C γ
    γ.Applicable C ∧
    γ.crashesIn C ⊆ (activeSet C \ Q) ∪ adoptedBelow C m ∧
    activeSet C1 ⊆ Q ∧
    pi ∈ activeSet C1 ∧
    ∀ j w, C1 j = some w → w.adopt = m := by
  intro γ C1
  have hApp := schedBetaLt_applicable C Q m
  have hCrashSub : γ.crashesIn C ⊆ (activeSet C \ Q) ∪ adoptedBelow C m := by
    intro j hj
    simp only [OneRoundSched.crashesIn, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨vj, hCj⟩ := Option.isSome_iff_exists.mp hj.1
    by_cases hjQ : j ∈ Q
    · apply Finset.mem_union_right
      rw [mem_adoptedBelow_iff]
      refine ⟨vj, hCj, ?_⟩
      by_contra hGe
      have hCond : j ∈ Q ∧ m ≤ vj.adopt := ⟨hjQ, not_lt.mp hGe⟩
      exact hj.2 (by simp [γ, schedBetaLt, hCj, hCond])
    · apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr ⟨mem_activeSet_iff.mpr hj.1, hjQ⟩
  have hActiveSub : activeSet C1 ⊆ Q := by
    intro j hj
    have hjStep : (stepConfig C γ j).isSome := mem_activeSet_iff.mp hj
    rcases stepConfig_isSome_iff.mp hjStep with ⟨hjSome, hjUniv⟩
    obtain ⟨vj, hCj⟩ := Option.isSome_iff_exists.mp hjSome
    by_contra hjNotQ
    have hSing : γ j = {j} := by simp [γ, schedBetaLt, hCj, hjNotQ]
    have hCard := congrArg Finset.card (hSing.symm.trans hjUniv)
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hCard
    omega
  have hγpi : γ pi = Finset.univ := by
    simp [γ, schedBetaLt, hCpi, hpiQ, hAdpi]
  have hpiAct : pi ∈ activeSet C1 := by
    rw [mem_activeSet_iff, stepConfig_isSome_iff]
    exact ⟨by simp [hCpi], hγpi⟩
  have hAllM : ∀ j w, C1 j = some w → w.adopt = m := by
    intro j w hC1j
    have hjStep : (C1 j).isSome := by simp [hC1j]
    rcases stepConfig_isSome_iff.mp hjStep with ⟨hjSome, hjUniv⟩
    obtain ⟨vj, hCj⟩ := Option.isSome_iff_exists.mp hjSome
    have hjCond : j ∈ Q ∧ m ≤ vj.adopt := by
      by_contra hNot
      have hSing : γ j = {j} := by simp [γ, schedBetaLt, hCj, hNot]
      have hCard := congrArg Finset.card (hSing.symm.trans hjUniv)
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hCard
      omega
    have hLeM : w.adopt ≤ m := by
      have h1 := adopt_stepConfig_le_sender hCj hCpi hC1j (by rw [hγpi]; exact Finset.mem_univ j)
      exact le_trans h1 (le_of_eq hAdpi)
    have hGeM : m ≤ w.adopt := by
      rcases adopt_stepConfig_mem_src hCj hC1j with hSelf | ⟨s, vs, hCs, hjSend, hsAd⟩
      · rw [hSelf]; exact hjCond.2
      · by_cases hsCond : s ∈ Q ∧ m ≤ vs.adopt
        · rw [← hsAd]; exact hsCond.2
        · have hSing : γ s = {s} := by simp [γ, schedBetaLt, hCs, hsCond]
          rw [hSing, Finset.mem_singleton] at hjSend
          subst hjSend
          rw [hCj] at hCs; injection hCs with hEq; subst hEq
          rw [← hsAd]; exact hjCond.2
    exact le_antisymm hLeM hGeM
  exact ⟨hApp, hCrashSub, hActiveSub, hpiAct, hAllM⟩

private theorem extendFailFree_betaLt_witness {n k d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    {C : SyncConfig n (Fin (k + 1))} {Q : Finset (Fin n)} {m : Fin (k + 1)}
    {pi : Fin n} {vpi : FullView n (Fin (k + 1))} {u : ℕ}
    (hpiQ : pi ∈ Q)
    (hCpi : C pi = some vpi) (hAdpi : vpi.adopt = m)
    (hCrash : ((schedBetaLt C Q m).crashesIn C).card ≤ u) :
    let γ := schedBetaLt C Q m
    let σs := extendFailFree C γ d
    σs.length = d ∧
    ValidSched C u σs ∧
    QOnlySched Q σs ∧
    ∃ (Cpen : SyncConfig n (Fin (k + 1))) (σlast : OneRoundSched n)
      (sipi vip : FullView n (Fin (k + 1))),
      σs.dropLast.length = d - 1 ∧
      Cpen = runSched C σs.dropLast ∧
      runSched C σs = stepConfig Cpen σlast ∧
      Cpen pi = some sipi ∧
      sipi.adopt = m ∧
      stepConfig Cpen σlast pi = some vip ∧
      seenValuesSet sipi pi (buildRecv Cpen σlast pi) = {m} := by
  intro γ σs
  have hStep := schedBetaLt_step_props hn hpiQ hCpi hAdpi
  dsimp only at hStep
  rcases hStep with ⟨hApp, _, hAct1Sub, hpiAct1, hAllM⟩
  have hLen : σs.length = d := extendFailFree_length C γ d
  have hVal : ValidSched C u σs := by
    have hd' : d = (d - 1) + 1 := by omega
    rw [show σs = extendFailFree C γ ((d - 1) + 1) by simp [σs, ← hd']]
    exact extendFailFree_valid hApp hCrash
  have hQOnly : QOnlySched Q σs := by
    have hd' : d = (d - 1) + 1 := by omega
    rw [show σs = extendFailFree C γ ((d - 1) + 1) by simp [σs, ← hd']]
    intro s hs
    simp only [extendFailFree, List.mem_cons, List.mem_replicate] at hs
    rcases hs with rfl | ⟨_, rfl⟩
    · exact schedBetaLt_qOnly C Q m
    · exact schedFailFree_qOnly_of_sub hAct1Sub
  let C1 := stepConfig C γ
  let σff := schedFailFree C1
  let prefTail := List.replicate (d - 2) σff
  have hd2 : d - 1 = (d - 2) + 1 := by omega
  have hσsEq : σs = (γ :: prefTail) ++ [σff] := by
    have h1 : d = (d - 1) + 1 := by omega
    dsimp only [σs, extendFailFree]
    cases d with
    | zero => omega
    | succ d' =>
      cases d' with
      | zero => omega
      | succ d'' =>
        simp [σff, prefTail, C1, List.replicate_succ']
  have hDrop : σs.dropLast = γ :: prefTail := by
    rw [hσsEq, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
      List.append_nil]
  let Cpen := runSched C (γ :: prefTail)
  have hPenEq : Cpen = runSched C1 prefTail := rfl
  have hActRep := runSched_replicate_failFree_valid C1 u (d - 2)
  have hActPen : activeSet Cpen = activeSet C1 := hActRep.2
  have hpiPen : pi ∈ activeSet Cpen := hActPen ▸ hpiAct1
  obtain ⟨sipi, hCpenPi⟩ := Option.isSome_iff_exists.mp (mem_activeSet_iff.mp hpiPen)
  have hSubAdopt : adoptSet Cpen ⊆ adoptSet C1 := adoptSet_runSched_subset C1 prefTail
  have hAdoptPenM : ∀ j w, Cpen j = some w → w.adopt = m := by
    intro j w hCw
    have hwMem : w.adopt ∈ adoptSet Cpen := by
      simp only [adoptSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨j, by simp [hCw]⟩
    have hw1 := hSubAdopt hwMem
    simp only [adoptSet, Finset.mem_biUnion, Finset.mem_univ, true_and] at hw1
    rcases hw1 with ⟨s, hs⟩
    cases hC1s : C1 s with
    | none => simp [hC1s] at hs
    | some vs =>
      rw [hC1s, Finset.mem_singleton] at hs
      rw [hs]
      exact hAllM s vs hC1s
  have hSipiAd : sipi.adopt = m := hAdoptPenM pi sipi hCpenPi
  have hσffPi : σff pi = Finset.univ := by
    have hpiAct1' : pi ∈ activeSet C1 := hpiAct1
    rw [mem_activeSet_iff] at hpiAct1'
    simp [σff, schedFailFree, schedAlpha, activeSet, hpiAct1']
  have hLastStep : stepConfig Cpen σff pi = some (.step sipi (buildRecv Cpen σff pi)) := by
    simp [stepConfig, hCpenPi, hσffPi]
  have hSeen : seenValuesSet sipi pi (buildRecv Cpen σff pi) = {m} := by
    ext v
    simp only [seenValuesSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hv
      by_contra hNe
      have hZero : seenCountOf sipi pi (buildRecv Cpen σff pi) v = 0 := by
        dsimp only [seenCountOf]
        have hCardZero : recvValCount pi (buildRecv Cpen σff pi) v = 0 := by
          rw [recvValCount, Finset.card_eq_zero]
          ext j
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.notMem_empty, iff_false, getRecv_buildRecv]
          rintro ⟨hji, hMap⟩
          split_ifs at hMap
          · cases hCj : Cpen j with
            | none => simp [hCj] at hMap
            | some wj =>
              rw [hCj, Option.map_some, Option.some.injEq] at hMap
              exact hNe ((hAdoptPenM j wj hCj).symm.trans hMap).symm
          · simp at hMap
        simp [hSipiAd, hCardZero, Ne.symm hNe]
      omega
    · intro hv; subst hv
      simp [seenCountOf, hSipiAd]
  refine ⟨hLen, hVal, hQOnly, Cpen, σff, sipi, .step sipi (buildRecv Cpen σff pi),
    by simp [hDrop, prefTail]; omega, hDrop ▸ rfl, ?_, hCpenPi, hSipiAd, hLastStep, hSeen⟩
  rw [hσsEq, runSched_append, runSched_cons, runSched_nil]

/-- **Observation 8:** If `A` responds positively in Phase `0` to `(C, Q, u, m)` with `σ` and
`p_i`, then `σ` is a valid `Q`-only `t`-round `u`-crash schedule and `m` is the unique value
seen by `p_i` in the last round of `σ`. -/
theorem adversaryA_obs8 {t k : ℕ} (ht : 2 ≤ t) (hk : 2 ≤ k)
    (q : Phase0Query (k * (t + 1) + 1) (Fin (k + 1)))
    {σ : List (OneRoundSched (k * (t + 1) + 1))}
    {pi : Fin (k * (t + 1) + 1)}
    (hAns : (adversaryA ht hk).resp0 q = some (σ, pi)) :
    σ.length = t ∧
    ValidSched (initSyncCfg q.initCfg) q.crashBound σ ∧
    QOnlySched q.participants σ ∧
    pi ∈ q.participants ∧
    ∃ (Cpen : SyncConfig (k * (t + 1) + 1) (Fin (k + 1)))
      (σlast : OneRoundSched (k * (t + 1) + 1))
      (sipi vip : FullView (k * (t + 1) + 1) (Fin (k + 1))),
      σ.dropLast.length = t - 1 ∧
      Cpen = runSched (initSyncCfg q.initCfg) σ.dropLast ∧
      runSched (initSyncCfg q.initCfg) σ = stepConfig Cpen σlast ∧
      Cpen pi = some sipi ∧
      sipi.adopt = q.targetVal ∧
      stepConfig Cpen σlast pi = some vip ∧
      seenValuesSet sipi pi (buildRecv Cpen σlast pi) = {q.targetVal} := by
  dsimp only [adversaryA, resp0A] at hAns
  split_ifs at hAns with hTarget
  simp only [Option.some.injEq, Prod.mk.injEq] at hAns
  rcases hAns with ⟨rfl, rfl⟩
  let n := k * (t + 1) + 1
  let targetSet : Finset (Fin n) := q.participants.filter fun j => q.initCfg j = q.targetVal
  let dropSet : Finset (Fin n) :=
    Finset.univ.filter fun j => j ∉ q.participants ∨ q.initCfg j < q.targetVal
  let pi0 := targetSet.min' hTarget.1
  have hpiMem := Finset.mem_filter.mp (Finset.min'_mem targetSet hTarget.1)
  have hn : 2 ≤ n := by
    have := Nat.mul_le_mul_left k (show 3 ≤ t + 1 by omega)
    dsimp [n]; omega
  let C0 := initSyncCfg q.initCfg
  have hStep := schedBetaLt_step_props hn hpiMem.1
    (show C0 pi0 = some (.init (q.initCfg pi0)) from rfl) hpiMem.2
  have hCrashSub : (schedBetaLt C0 q.participants q.targetVal).crashesIn C0 ⊆ dropSet := by
    intro j hj
    have hjU := hStep.2.1 hj
    rcases Finset.mem_union.mp hjU with hjOut | hjBel
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl (Finset.mem_sdiff.mp hjOut).2⟩
    · rcases mem_adoptedBelow_iff.mp hjBel with ⟨v, hv, hlt⟩
      simp only [C0, initSyncCfg, Option.some.injEq] at hv
      subst hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr hlt⟩
  have hCrash : ((schedBetaLt C0 q.participants q.targetVal).crashesIn C0).card ≤
      q.crashBound :=
    le_trans (Finset.card_le_card hCrashSub) hTarget.2
  have hWit := extendFailFree_betaLt_witness hn ht hpiMem.1
    (show C0 pi0 = some (.init (q.initCfg pi0)) from rfl) hpiMem.2 hCrash
  exact ⟨hWit.1, hWit.2.1, hWit.2.2.1, hpiMem.1, hWit.2.2.2⟩

/-- **Observation 9:** If `A` responds `none` in Phase `0` to `(C, Q, u, m)`, then `m` is not
adopted by any active process in any `(t - 1)`-round `Q`-only `u`-crash execution from `C`. -/
theorem adversaryA_obs9 {t k : ℕ} (ht : 2 ≤ t) (hk : 2 ≤ k)
    (q : Phase0Query (k * (t + 1) + 1) (Fin (k + 1)))
    (hAns : (adversaryA ht hk).resp0 q = none)
    {σs : List (OneRoundSched (k * (t + 1) + 1))}
    (hlen : σs.length = t - 1)
    (hv : ValidSched (initSyncCfg q.initCfg) q.crashBound σs)
    (hQ : QOnlySched q.participants σs) :
    q.targetVal ∉ adoptSet (runSched (initSyncCfg q.initCfg) σs) := by
  dsimp only [adversaryA, resp0A] at hAns
  split_ifs at hAns with hTarget
  let n := k * (t + 1) + 1
  have hn : 2 ≤ n := by
    have := Nat.mul_le_mul_left k (show 3 ≤ t + 1 by omega)
    dsimp [n]; omega
  cases σs with
  | nil => simp at hlen; omega
  | cons σ1 rest =>
    rcases hv with ⟨hApp1, hCr1, _⟩
    have hQ1 : σ1.QOnly q.participants := hQ σ1 (by simp)
    have hOutCrash : ∀ j : Fin n, j ∉ q.participants →
        stepConfig (initSyncCfg q.initCfg) σ1 j = none := by
      intro j hjQ
      have hSing := hQ1 j hjQ
      have hNeUniv : σ1 j ≠ Finset.univ := fun hUniv => by
        have hSub : (Finset.univ : Finset (Fin n)) ⊆ {j} := hUniv ▸ hSing
        have hc := Finset.card_le_card hSub
        rw [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hc
        omega
      simp [stepConfig, initSyncCfg, hNeUniv]
    by_cases hNonempty : (q.participants.filter fun j => q.initCfg j = q.targetVal).Nonempty
    · have hDropGt : q.crashBound <
          (Finset.univ.filter fun j => j ∉ q.participants ∨ q.initCfg j < q.targetVal).card :=
        Nat.lt_of_not_le fun hLe => hTarget ⟨hNonempty, hLe⟩
      have hExists : ∃ j0 ∈ Finset.univ.filter
          (fun j => j ∉ q.participants ∨ q.initCfg j < q.targetVal),
          j0 ∉ σ1.crashesIn (initSyncCfg q.initCfg) := by
        by_contra hAll
        have hSub : (Finset.univ.filter
            (fun j => j ∉ q.participants ∨ q.initCfg j < q.targetVal)) ⊆
            σ1.crashesIn (initSyncCfg q.initCfg) := fun j hj => by
          by_contra hjNot
          exact hAll ⟨j, hj, hjNot⟩
        have hc := le_trans (Finset.card_le_card hSub) hCr1
        omega
      rcases hExists with ⟨j0, hj0Mem, hj0NotCrash⟩
      have hj0Cond := (Finset.mem_filter.mp hj0Mem).2
      have hj0Univ : σ1 j0 = Finset.univ := by
        by_contra hNe
        exact hj0NotCrash (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [initSyncCfg], hNe⟩)
      have hj0InQ : j0 ∈ q.participants := by
        by_contra hj0NotQ
        have hNone := hOutCrash j0 hj0NotQ
        simp [stepConfig, initSyncCfg, hj0Univ] at hNone
      have hj0Lt : q.initCfg j0 < q.targetVal := hj0Cond.resolve_left (fun h => h hj0InQ)
      have hStepNot : q.targetVal ∉ adoptSet (stepConfig (initSyncCfg q.initCfg) σ1) := by
        intro hMem
        simp only [adoptSet, Finset.mem_biUnion, Finset.mem_univ, true_and] at hMem
        rcases hMem with ⟨p, hp⟩
        cases hStepP : stepConfig (initSyncCfg q.initCfg) σ1 p with
        | none => simp [hStepP] at hp
        | some vp =>
          rw [hStepP, Finset.mem_singleton] at hp
          have hLe := adopt_stepConfig_le_sender (C := initSyncCfg q.initCfg) (σ := σ1)
            (i := p) (j := j0) rfl rfl hStepP (by rw [hj0Univ]; exact Finset.mem_univ p)
          simp only [FullView.adopt] at hLe
          rw [← hp] at hLe
          exact absurd (lt_of_le_of_lt hLe hj0Lt) (lt_irrefl _)
      intro hMem
      exact hStepNot (adoptSet_runSched_subset (stepConfig (initSyncCfg q.initCfg) σ1) rest hMem)
    · have hNoTarget : ∀ j ∈ q.participants, q.initCfg j ≠ q.targetVal := fun j hj hEq =>
        hNonempty ⟨j, Finset.mem_filter.mpr ⟨hj, hEq⟩⟩
      have hStepNot : q.targetVal ∉ adoptSet (stepConfig (initSyncCfg q.initCfg) σ1) := by
        intro hMem
        simp only [adoptSet, Finset.mem_biUnion, Finset.mem_univ, true_and] at hMem
        rcases hMem with ⟨p, hp⟩
        cases hStepP : stepConfig (initSyncCfg q.initCfg) σ1 p with
        | none => simp [hStepP] at hp
        | some vp =>
          rw [hStepP, Finset.mem_singleton] at hp
          have hpQ : p ∈ q.participants := by
            by_contra hpNotQ
            rw [hOutCrash p hpNotQ] at hStepP; simp at hStepP
          rcases adopt_stepConfig_mem_src (C := initSyncCfg q.initCfg) (σ := σ1)
              (i := p) rfl hStepP with hSelf | ⟨j, vj, hCj, hpSend, hjAd⟩
          · exact hNoTarget p hpQ (by simpa [initSyncCfg, FullView.adopt, hp] using hSelf.symm)
          · have hjQ : j ∈ q.participants := by
              by_contra hjNotQ
              have hpj := Finset.mem_singleton.mp (hQ1 j hjNotQ hpSend)
              exact hjNotQ (hpj ▸ hpQ)
            simp only [initSyncCfg, Option.some.injEq] at hCj
            subst hCj
            exact hNoTarget j hjQ (by simpa [FullView.adopt, hp] using hjAd)
      intro hMem
      exact hStepNot (adoptSet_runSched_subset (stepConfig (initSyncCfg q.initCfg) σ1) rest hMem)

/-- **Observation 10:** If `A` responds positively in Phase `r` (`1 ≤ r ≤ t - 2`) to
`(C_{r-1}, σ'_r, u, m)` with `σ` and `p_i`, then `σ` is a valid `(t - r)`-round `u`-crash
schedule from `C'_r = stepConfig C_{r-1} σ'_r` and `m` is the unique value seen by `p_i` in the
last round of `σ`. -/
theorem adversaryA_obs10 {t k r : ℕ} (ht : 2 ≤ t) (hk : 2 ≤ k)
    (hr : 1 ≤ r) (hrt : r < t - 1)
    (C : SyncConfig (k * (t + 1) + 1) (Fin (k + 1)))
    (q : PhaseRQuery (k * (t + 1) + 1) (Fin (k + 1)))
    {σ : List (OneRoundSched (k * (t + 1) + 1))}
    {pi : Fin (k * (t + 1) + 1)}
    (hAns : (adversaryA ht hk).respR r hr (by omega) C q = some (σ, pi)) :
    let C' := stepConfig C q.stepSched
    σ.length = t - r ∧
    ValidSched C' q.crashBound σ ∧
    ∃ (Cpen : SyncConfig (k * (t + 1) + 1) (Fin (k + 1)))
      (σlast : OneRoundSched (k * (t + 1) + 1))
      (sipi vip : FullView (k * (t + 1) + 1) (Fin (k + 1))),
      σ.dropLast.length = t - r - 1 ∧
      Cpen = runSched C' σ.dropLast ∧
      runSched C' σ = stepConfig Cpen σlast ∧
      Cpen pi = some sipi ∧
      sipi.adopt = q.targetVal ∧
      stepConfig Cpen σlast pi = some vip ∧
      seenValuesSet sipi pi (buildRecv Cpen σlast pi) = {q.targetVal} := by
  dsimp only [adversaryA, respRBodyA] at hAns
  simp only [hrt, ↓reduceIte] at hAns
  split_ifs at hAns with hCond
  simp only [Option.some.injEq, Prod.mk.injEq] at hAns
  rcases hAns with ⟨rfl, rfl⟩
  let n := k * (t + 1) + 1
  let C' := stepConfig C q.stepSched
  let Q' := activeSet C'
  let targetSet := adoptersOf C' q.targetVal
  let pi0 := targetSet.min' hCond.1
  have hpiMem := mem_adoptersOf_iff.mp (Finset.min'_mem targetSet hCond.1)
  rcases hpiMem with ⟨vpi, hCpi, hAdpi⟩
  have hpiQ : pi0 ∈ Q' := mem_activeSet_iff.mpr (by rw [hCpi]; rfl)
  have hn : 2 ≤ n := by
    have := Nat.mul_le_mul_left k (show 3 ≤ t + 1 by omega)
    dsimp [n]; omega
  have hStep := schedBetaLt_step_props hn hpiQ hCpi hAdpi
  have hCrashSub : (schedBetaLt C' Q' q.targetVal).crashesIn C' ⊆ adoptedBelow C' q.targetVal := by
    intro j hj
    have hjU := hStep.2.1 hj
    rcases Finset.mem_union.mp hjU with hjOut | hjBel
    · exact absurd (Finset.mem_sdiff.mp hjOut).1 (Finset.mem_sdiff.mp hjOut).2
    · exact hjBel
  have hCrash : ((schedBetaLt C' Q' q.targetVal).crashesIn C').card ≤ q.crashBound :=
    le_trans (Finset.card_le_card hCrashSub) hCond.2
  have hWit := extendFailFree_betaLt_witness hn (by omega : 2 ≤ t - r)
    hpiQ hCpi hAdpi hCrash
  exact ⟨hWit.1, hWit.2.1, hWit.2.2.2⟩

/-- **Observation 11:** If `A` responds `none` in Phase `r` (`1 ≤ r ≤ t - 2`) to
`(C_{r-1}, σ'_r, u, m)`, then `m` is not adopted by any active process in any `(t - 1 - r)`-round
`u`-crash execution from `C'_r = stepConfig C_{r-1} σ'_r`. -/
theorem adversaryA_obs11 {t k r : ℕ} (ht : 2 ≤ t) (hk : 2 ≤ k)
    (hr : 1 ≤ r) (hrt : r < t - 1)
    (C : SyncConfig (k * (t + 1) + 1) (Fin (k + 1)))
    (q : PhaseRQuery (k * (t + 1) + 1) (Fin (k + 1)))
    (hAns : (adversaryA ht hk).respR r hr (by omega) C q = none)
    {σs : List (OneRoundSched (k * (t + 1) + 1))}
    (hlen : σs.length = t - 1 - r)
    (hv : ValidSched (stepConfig C q.stepSched) q.crashBound σs) :
    q.targetVal ∉ adoptSet (runSched (stepConfig C q.stepSched) σs) := by
  dsimp only [adversaryA, respRBodyA] at hAns
  simp only [hrt, ↓reduceIte] at hAns
  split_ifs at hAns with hCond
  let C' := stepConfig C q.stepSched
  by_cases hNonempty : (adoptersOf C' q.targetVal).Nonempty
  · have hDropGt : q.crashBound < (adoptedBelow C' q.targetVal).card :=
      Nat.lt_of_not_le fun hLe => hCond ⟨hNonempty, hLe⟩
    cases σs with
    | nil => simp at hlen; omega
    | cons σnext rest =>
      rcases hv with ⟨_, hCrNext, _⟩
      have hExists : ∃ j0 ∈ adoptedBelow C' q.targetVal, j0 ∉ σnext.crashesIn C' := by
        by_contra hAll
        have hSub : adoptedBelow C' q.targetVal ⊆ σnext.crashesIn C' := fun j hj => by
          by_contra hjNot
          exact hAll ⟨j, hj, hjNot⟩
        have hc := le_trans (Finset.card_le_card hSub) hCrNext
        omega
      rcases hExists with ⟨j0, hj0Mem, hj0NotCrash⟩
      rcases mem_adoptedBelow_iff.mp hj0Mem with ⟨vj0, hCj0, hLt⟩
      have hj0Univ : σnext j0 = Finset.univ := by
        by_contra hNe
        exact hj0NotCrash (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hCj0], hNe⟩)
      have hStepNot : q.targetVal ∉ adoptSet (stepConfig C' σnext) := by
        intro hMem
        simp only [adoptSet, Finset.mem_biUnion, Finset.mem_univ, true_and] at hMem
        rcases hMem with ⟨p, hp⟩
        cases hStepP : stepConfig C' σnext p with
        | none => simp [hStepP] at hp
        | some vp =>
          rw [hStepP, Finset.mem_singleton] at hp
          have hpSome : (C' p).isSome := (stepConfig_isSome_iff.mp (by rw [hStepP]; rfl)).1
          obtain ⟨vp0, hCp⟩ := Option.isSome_iff_exists.mp hpSome
          have hLe := adopt_stepConfig_le_sender (C := C') (σ := σnext) (i := p) (j := j0)
            hCp hCj0 hStepP (by rw [hj0Univ]; exact Finset.mem_univ p)
          rw [← hp] at hLe
          exact absurd (lt_of_le_of_lt hLe hLt) (lt_irrefl _)
      intro hMem
      exact hStepNot (adoptSet_runSched_subset (stepConfig C' σnext) rest hMem)
  · have hNotMem : q.targetVal ∉ adoptSet C' := fun h =>
      hNonempty ((adoptersOf_nonempty_iff_mem_adoptSet C' q.targetVal).mpr h)
    intro hMem
    exact hNotMem (adoptSet_runSched_subset C' σs hMem)

/-- **Lemma 12:** If `A` responds positively in Phase `t - 1` to `(C_{t-2}, σ'_{t-1}, u, m)`
with `[σ]` and `p_i`, then `[σ]` is a valid `1`-round `u`-crash schedule from
`C'_{t-1} = stepConfig C_{t-2} σ'_{t-1}`, `p_i` had adopted `m` in `C'_{t-1}`, `p_i` survives
`σ`, and either `p_i` saw at most `k` distinct values during `σ` or `p_i` saw `m` at least
twice during `σ`. -/
theorem adversaryA_lemma12 {t k : ℕ} (ht : 2 ≤ t) (hk : 2 ≤ k)
    (C : SyncConfig (k * (t + 1) + 1) (Fin (k + 1)))
    (q : PhaseRQuery (k * (t + 1) + 1) (Fin (k + 1)))
    {σs : List (OneRoundSched (k * (t + 1) + 1))}
    {pi : Fin (k * (t + 1) + 1)}
    (hAns : (adversaryA ht hk).respR (t - 1) (by omega) (le_refl _) C q = some (σs, pi)) :
    let C' := stepConfig C q.stepSched
    ∃ (σ : OneRoundSched (k * (t + 1) + 1)) (si vi' : FullView (k * (t + 1) + 1) (Fin (k + 1))),
      σs = [σ] ∧
      ValidSched C' q.crashBound [σ] ∧
      C' pi = some si ∧
      si.adopt = q.targetVal ∧
      stepConfig C' σ pi = some vi' ∧
      ((seenValuesSet si pi (buildRecv C' σ pi)).card ≤ k ∨
        2 ≤ seenCountOf si pi (buildRecv C' σ pi) q.targetVal) := by
  dsimp only [adversaryA, respRBodyA] at hAns
  simp only [lt_irrefl, ↓reduceIte] at hAns
  let C' := stepConfig C q.stepSched
  let Q' := activeSet C'
  let targetSet := adoptersOf C' q.targetVal
  by_cases hTarget : (adoptersOf (stepConfig C q.stepSched) q.targetVal).Nonempty
  · simp only [hTarget, ↓reduceDIte] at hAns
    by_cases hBeta :
        adopterCount (stepConfig C q.stepSched)
          (pickMinAdopterNe (stepConfig C q.stepSched) (by omega : 1 ≤ k) q.targetVal) ≤
          q.crashBound
    · simp only [hBeta, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAns
      rcases hAns with ⟨rfl, rfl⟩
      let pi0 := targetSet.min' hTarget
      let m' := pickMinAdopterNe C' (by omega : 1 ≤ k) q.targetVal
      let σ := schedBetaEq C' Q' m'
      rcases mem_adoptersOf_iff.mp (Finset.min'_mem targetSet hTarget) with ⟨si, hCpi, hAdpi⟩
      have hm'Ne : m' ≠ q.targetVal := pickMinAdopterNe_ne C' (by omega : 1 ≤ k) q.targetVal
      have hApp : σ.Applicable C' := schedBetaEq_applicable C' Q' m'
      have hCrashSub : σ.crashesIn C' ⊆ adoptersOf C' m' := by
        intro j hj
        simp only [OneRoundSched.crashesIn, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨vj, hCj⟩ := Option.isSome_iff_exists.mp hj.1
        have hjQ' : j ∈ Q' := mem_activeSet_iff.mpr hj.1
        by_contra hjNot
        have hvjNe : vj.adopt ≠ m' := fun h => hjNot (mem_adoptersOf_iff.mpr ⟨vj, hCj, h⟩)
        exact hj.2 (by simp [σ, schedBetaEq, hCj, hjQ', hvjNe])
      have hCrashLe : (σ.crashesIn C').card ≤ q.crashBound := by
        have hBeta' : adopterCount C' m' ≤ q.crashBound := hBeta
        exact le_trans (Finset.card_le_card hCrashSub) hBeta'
      have hσpi : σ pi0 = Finset.univ := by
        have hpiQ : pi0 ∈ Q' := mem_activeSet_iff.mpr (by rw [hCpi]; rfl)
        dsimp only [σ, schedBetaEq]
        rw [hCpi]
        simp [hpiQ, hAdpi, hm'Ne.symm]
      have hStepPi : stepConfig C' σ pi0 = some (.step si (buildRecv C' σ pi0)) := by
        dsimp only [stepConfig]
        rw [hCpi]
        simp [hσpi]
      have hm'NotSeen : m' ∉ seenValuesSet si pi0 (buildRecv C' σ pi0) := by
        intro hMem
        simp only [seenValuesSet, Finset.mem_filter, Finset.mem_univ, true_and] at hMem
        have hZero : seenCountOf si pi0 (buildRecv C' σ pi0) m' = 0 := by
          dsimp only [seenCountOf]
          have hCardZero : recvValCount pi0 (buildRecv C' σ pi0) m' = 0 := by
            rw [recvValCount, Finset.card_eq_zero]
            ext j
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
              Finset.notMem_empty, iff_false, getRecv_buildRecv]
            rintro ⟨hji, hMap⟩
            split_ifs at hMap with hSend
            · cases hCj : C' j with
              | none => simp [hCj] at hMap
              | some wj =>
                rw [hCj, Option.map_some, Option.some.injEq] at hMap
                have hIn := hSend.2
                simp only [σ, schedBetaEq, hCj] at hIn
                by_cases hc : j ∈ Q' ∧ wj.adopt ≠ m'
                · exact hc.2 hMap
                · simp only [hc, ↓reduceIte, Finset.mem_singleton] at hIn
                  exact hji hIn.symm
            · simp at hMap
          simp [hAdpi, hm'Ne.symm, hCardZero]
        omega
      have hSeenSub : seenValuesSet si pi0 (buildRecv C' σ pi0) ⊆ Finset.univ.erase m' :=
        Finset.subset_erase.mpr ⟨Finset.subset_univ _, hm'NotSeen⟩
      have hSeenLe : (seenValuesSet si pi0 (buildRecv C' σ pi0)).card ≤ k := by
        calc (seenValuesSet si pi0 (buildRecv C' σ pi0)).card
            ≤ (Finset.univ.erase m' : Finset (Fin (k + 1))).card := Finset.card_le_card hSeenSub
          _ = k := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin]; omega
      exact ⟨σ, si, .step si (buildRecv C' σ pi0), rfl, ⟨hApp, hCrashLe, trivial⟩,
        hCpi, hAdpi, hStepPi, .inl hSeenLe⟩
    · simp only [hBeta, ↓reduceIte] at hAns
      by_cases hAlpha : 2 ≤ adopterCount (stepConfig C q.stepSched) q.targetVal
      · simp only [hAlpha, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAns
        rcases hAns with ⟨rfl, rfl⟩
        let pi0 := targetSet.min' hTarget
        let σ := schedAlpha C' Q'
        rcases mem_adoptersOf_iff.mp (Finset.min'_mem targetSet hTarget) with ⟨si, hCpi, hAdpi⟩
        have hApp : σ.Applicable C' := schedAlpha_applicable C' Q'
        have hCrashZero : (σ.crashesIn C').card = 0 := by
          rw [Finset.card_eq_zero]
          ext j
          simp only [OneRoundSched.crashesIn, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_and]
          intro hj
          have hjQ : j ∈ Q' := mem_activeSet_iff.mpr hj
          simp [σ, schedAlpha, hj, hjQ]
        have hσpi : σ pi0 = Finset.univ := by
          have hpiSome : (C' pi0).isSome := by rw [hCpi]; rfl
          have hpiQ : pi0 ∈ Q' := mem_activeSet_iff.mpr hpiSome
          dsimp only [σ, schedAlpha]
          simp [hpiSome, hpiQ]
        have hStepPi : stepConfig C' σ pi0 = some (.step si (buildRecv C' σ pi0)) := by
          dsimp only [stepConfig]
          rw [hCpi]
          simp [hσpi]
        have hErPos : ((adoptersOf C' q.targetVal).erase pi0).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.min'_mem targetSet hTarget)]
          have hAlpha' : 2 ≤ adopterCount C' q.targetVal := hAlpha
          change 0 < adopterCount C' q.targetVal - 1
          omega
        rcases hErPos with ⟨j, hjEr⟩
        rcases Finset.mem_erase.mp hjEr with ⟨hjNe, hjMem⟩
        rcases mem_adoptersOf_iff.mp hjMem with ⟨vj, hCj, hAdj⟩
        have hjSome : (C' j).isSome := by rw [hCj]; rfl
        have hjQ : j ∈ Q' := mem_activeSet_iff.mpr hjSome
        have hσj : σ j = Finset.univ := by simp [σ, schedAlpha, hjSome, hjQ]
        have hjInRecv : j ∈ (Finset.univ.erase pi0).filter fun j' =>
            (getRecv (buildRecv C' σ pi0) j').map FullView.adopt = some q.targetVal := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hjNe, Finset.mem_univ _⟩, ?_⟩
          rw [getRecv_buildRecv]
          simp only [hjNe, ne_eq, not_false_eq_true, hσj, Finset.mem_univ, and_self, ↓reduceIte,
            hCj, Option.map_some, Option.some.injEq]
          exact hAdj
        have hRecvPos : 1 ≤ recvValCount pi0 (buildRecv C' σ pi0) q.targetVal :=
          Finset.card_pos.mpr ⟨j, hjInRecv⟩
        have hTwice : 2 ≤ seenCountOf si pi0 (buildRecv C' σ pi0) q.targetVal := by
          simp only [seenCountOf, hAdpi, ↓reduceIte]
          omega
        exact ⟨σ, si, .step si (buildRecv C' σ pi0), rfl,
          ⟨hApp, by rw [hCrashZero]; exact Nat.zero_le _, trivial⟩,
          hCpi, hAdpi, hStepPi, .inr hTwice⟩
      · simp [hAlpha] at hAns
  · simp [hTarget] at hAns

/-- **Lemma 13:** If `A` responds `none` in Phase `t - 1` to `(C_{t-2}, σ'_{t-1}, u, m)`, where
`C_{t-2}` is reachable from an initial configuration by `(t - 2)` valid `k`-crash rounds and `σ'_{t-1}`
is a valid `k`-crash step, then either `m ∉ adoptSet C'_{t-1}` or `C'_{t-1}` has `2k + 1` active
processes with exactly `1` adopting `m` and `m' = pickMinAdopterNe C'_{t-1} _ m` adopted by more
than `u` and at most `2` active processes. -/
theorem adversaryA_lemma13 {t k : ℕ} (ht : 2 ≤ t) (hk : 2 ≤ k)
    (x : InitCfg (k * (t + 1) + 1) (Fin (k + 1)))
    {pref : List (OneRoundSched (k * (t + 1) + 1))}
    (hPrefLen : pref.length = t - 2)
    (hPrefValid : ValidSched (initSyncCfg x) k pref)
    (q : PhaseRQuery (k * (t + 1) + 1) (Fin (k + 1)))
    (hqApp : q.stepSched.Applicable (runSched (initSyncCfg x) pref))
    (hqCrash : (q.stepSched.crashesIn (runSched (initSyncCfg x) pref)).card ≤ k)
    (hAns : (adversaryA ht hk).respR (t - 1) (by omega) (le_refl _)
      (runSched (initSyncCfg x) pref) q = none) :
    let C' := stepConfig (runSched (initSyncCfg x) pref) q.stepSched
    let m' := pickMinAdopterNe C' (by omega : 1 ≤ k) q.targetVal
    q.targetVal ∉ adoptSet C' ∨
      (adopterCount C' q.targetVal = 1 ∧
       (activeSet C').card = 2 * k + 1 ∧
       q.crashBound < adopterCount C' m' ∧
       adopterCount C' m' ≤ 2) := by
  dsimp only [adversaryA, respRBodyA] at hAns
  simp only [lt_irrefl, ↓reduceIte] at hAns
  let C := runSched (initSyncCfg x) pref
  let C' := stepConfig C q.stepSched
  let m' := pickMinAdopterNe C' (by omega : 1 ≤ k) q.targetVal
  by_cases hTarget :
      (adoptersOf (stepConfig (runSched (initSyncCfg x) pref) q.stepSched) q.targetVal).Nonempty
  · simp only [hTarget, ↓reduceDIte] at hAns
    by_cases hBeta :
        adopterCount (stepConfig (runSched (initSyncCfg x) pref) q.stepSched)
          (pickMinAdopterNe (stepConfig (runSched (initSyncCfg x) pref) q.stepSched)
            (by omega : 1 ≤ k) q.targetVal) ≤ q.crashBound
    · simp [hBeta] at hAns
    · simp only [hBeta, ↓reduceIte] at hAns
      by_cases hAlpha :
          2 ≤ adopterCount (stepConfig (runSched (initSyncCfg x) pref) q.stepSched) q.targetVal
      · simp [hAlpha] at hAns
      · right
        have hPosM : 1 ≤ adopterCount C' q.targetVal := Finset.card_pos.mpr hTarget
        have hAlpha' : ¬ 2 ≤ adopterCount C' q.targetVal := hAlpha
        have hEq1 : adopterCount C' q.targetVal = 1 := by omega
        have hm'Gt : q.crashBound < adopterCount C' m' := Nat.lt_of_not_le hBeta
        have hAllPos : ∀ m'' : Fin (k + 1), m'' ≠ q.targetVal → m'' ∈ adoptSet C' :=
            fun m'' hm'' => by
          have hm''Ge := le_trans hm'Gt (pickMinAdopterNe_le C' (by omega : 1 ≤ k) hm'')
          exact (one_le_adopterCount_iff_mem_adoptSet C' m'').mp (by omega)
        have hEqUniv : adoptSet C' = Finset.univ := by
          ext m''
          simp only [Finset.mem_univ, iff_true]
          by_cases heq : m'' = q.targetVal
          · rw [heq]; exact (adoptersOf_nonempty_iff_mem_adoptSet C' q.targetVal).mp hTarget
          · exact hAllPos m'' heq
        have hFullCard : (adoptSet C').card = k + 1 := by
          rw [hEqUniv, Finset.card_univ, Fintype.card_fin]
        have hSchedLen : (pref ++ [q.stepSched]).length = t - 1 := by
          simp [hPrefLen]; omega
        have hSchedValid : ValidSched (initSyncCfg x) k (pref ++ [q.stepSched]) := by
          rw [validSched_append]
          exact ⟨hPrefValid, hqApp, hqCrash, trivial⟩
        have hC'Eq : C' = runSched (initSyncCfg x) (pref ++ [q.stepSched]) := by
          rw [runSched_append, runSched_cons, runSched_nil]
        have hActCard : (activeSet C').card = 2 * k + 1 := by
          rw [hC'Eq]
          exact activeSet_card_eq_two_k_add_one (by omega : 1 ≤ t) x hSchedLen hSchedValid
            (by rw [← hC'Eq]; exact hFullCard)
        have hm'Le2 : adopterCount C' m' ≤ 2 := by
          by_contra hGt2
          have hGe3 : ∀ m'' ∈ (Finset.univ.erase q.targetVal : Finset (Fin (k + 1))),
              3 ≤ (adoptersOf C' m'').card := fun m'' hm'' =>
            le_trans (not_le.mp hGt2)
              (pickMinAdopterNe_le C' (by omega : 1 ≤ k) (Finset.mem_erase.mp hm'').1)
          have hMul := card_mul_le_card_biUnion
            (S := (Finset.univ.erase q.targetVal : Finset (Fin (k + 1))))
            (fun a _ b _ hab => adoptersOf_disjoint C' hab) hGe3
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
            erase_biUnion_adoptersOf] at hMul
          have hSubCard : (activeSet C' \ adoptersOf C' q.targetVal).card +
              (adoptersOf C' q.targetVal).card = (activeSet C').card :=
            Finset.card_sdiff_add_card_eq_card (adoptersOf_subset_activeSet C' q.targetVal)
          change (activeSet C' \ adoptersOf C' q.targetVal).card + adopterCount C' q.targetVal =
            (activeSet C').card at hSubCard
          rw [hActCard, hEq1] at hSubCard
          have hK3 : 3 * k ≤ 2 * k := by omega
          omega
        exact ⟨hEq1, hActCard, hm'Gt, hm'Le2⟩
  · left
    exact fun hMem => hTarget ((adoptersOf_nonempty_iff_mem_adoptSet C' q.targetVal).mpr hMem)

end PNP.ShengEllen21AdversaryCore
