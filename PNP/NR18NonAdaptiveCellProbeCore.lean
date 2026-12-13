/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Max
import PNP.GM07SuccinctCellProbeCore
import PNP.LPPPYZ24NonAdaptiveCellProbeLBCore
import PNP.LPPPYZ24NonAdaptiveDictAndHashCore
import PNP.MNSW98AsymmetricCommCore
import PNP.NR18AlonBoppanaFlowerCore
import PNP.PD06InformationTransferTreeCore

/-!
# Dynamic Non-Adaptive Cell-Probe Model, Live Embeddings, and Section 3 Bounds (`NR18`)

This module formalizes the dynamic set-maintenance cell-probe framework, live cross-module
embeddings into existing `PNP` static and dynamic models, and the three Section 3 lower bounds
when all relevant operations are non-adaptive from Natarajan Ramamoorthy and Rao (*CCC 2018*,
`doi:10.4230/LIPIcs.CCC.2018.27`; *ECCC TR17-040*, Section 3):

1. **Dynamic Set-Maintenance Semantics (`Section 1`):**
   - `SetOp n` (`insert`, `delete`, `min`, `median`, `pred`), reference state transitions
     `evalSetOp`, `runSetOps`, and `CorrectSetDS` over `PD06InformationTransferTreeCore.CellProbeDS`.
   - Computable order-statistic characterization `rankIn`, `setKth`, `setMin`, `setMedian`, and
     `setPred` with rank-shifting lemmas under disjoint low/high padding.
2. **Non-Adaptivity, Partial Simulation, and Live `PNP` Embeddings (`Section 2`):**
   - `TreeAccessesOnly S tree`, `treeTouches bad tree m`, and `NonAdaptOp` compiler into
     `PD06InformationTransferTreeCore.ProbeTree`.
   - Embeddings connecting non-adaptive cell-probe queries to
     `GM07SuccinctCellProbeCore.SuccinctDS`, `LPPPYZ24NonAdaptiveDictAndHashCore.NonAdaptCellProbeDS`,
     `MNSW98AsymmetricCommCore.CellProbeDS`, `MNSW98AsymmetricCommCore.AsymDetProto`, and
     `LPPPYZ24NonAdaptiveCellProbeLBCore`.
3. **Section 3 Non-Adaptive Lower Bounds (`Section 3`):**
   - **Theorem 1 & Claim 10 (`Min + Del`):** `nr18_claim10_min_del_flower_bound` and
     `nr18_theorem1_nonadapt_min_del_lb` proving `max t_del t_min = Ω(log n / (log log n + log w))`.
   - **Theorem 11 & Claim 12 (`Ins + Med`):** `nr18_claim12_ins_med_flower_bound` and
     `nr18_theorem11_nonadapt_ins_med_lb` proving `max t_ins t_med = Ω(log n / (log log n + log w))`.
   - **Theorem 13 & Claim 14 (`Ins + Pred`):** `nr18_claim14_ins_pred_flower_bound` and
     `nr18_theorem13_nonadapt_ins_pred_lb` proving `max t_ins t_pred = Ω(log n / (log log n + log w))`.
-/

set_option autoImplicit false

namespace PNP.NR18NonAdaptiveCellProbeCore

open scoped BigOperators
open Real
open PNP.NR18AlonBoppanaFlowerCore
open PNP.PD06InformationTransferTreeCore
open PNP.LRT22EntropyAndInfoTheoryCore

/-! ## Section 1: Dynamic Set-Maintenance Operations & Reference Semantics -/

section SetSemantics

/-- Dynamic set-maintenance operations over the universe `Fin n`. -/
inductive SetOp (n : ℕ) : Type where
  -- Insert element `x : Fin n` into the maintained subset.
  | insert (x : Fin n) : SetOp n
  -- Delete element `x : Fin n` from the maintained subset.
  | delete (x : Fin n) : SetOp n
  -- Query the minimum element currently in the subset (`none` if empty).
  | min : SetOp n
  -- Query the lower median element currently in the subset (`none` if empty).
  | median : SetOp n
  -- Query the largest element in the subset at most `x` (`none` if none exists).
  | pred (x : Fin n) : SetOp n
  deriving DecidableEq

/-- Number of elements in `S` strictly smaller than `e`. -/
def rankIn {n : ℕ} (S : Finset (Fin n)) (e : Fin n) : ℕ :=
  (S.filter (· < e)).card

/-- Strict monotonicity of `rankIn S` on elements of `S`. -/
theorem rankIn_strictMono_on {n : ℕ} (S : Finset (Fin n)) {a b : Fin n}
    (ha : a ∈ S) (hlt : a < b) : rankIn S a < rankIn S b := by
  unfold rankIn
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨a, Finset.mem_filter.mpr ⟨ha, hlt⟩, ?_⟩
    simp
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxS, hxa⟩
    exact Finset.mem_filter.mpr ⟨hxS, lt_trans hxa hlt⟩

/-- `rankIn S` is injective on `S`. -/
theorem rankIn_injOn {n : ℕ} (S : Finset (Fin n)) {a b : Fin n}
    (ha : a ∈ S) (hb : b ∈ S) (heq : rankIn S a = rankIn S b) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact False.elim ((Nat.ne_of_lt (rankIn_strictMono_on S ha hlt)) heq)
  · rfl
  · exact False.elim ((Nat.ne_of_gt (rankIn_strictMono_on S hb hgt)) heq)

/-- Every `e ∈ S` satisfies `rankIn S e < S.card`. -/
theorem rankIn_lt_card {n : ℕ} (S : Finset (Fin n)) {e : Fin n} (he : e ∈ S) :
    rankIn S e < S.card := by
  unfold rankIn
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨e, he, ?_⟩
    simp
  · intro x hx
    exact (Finset.mem_filter.mp hx).1

/-- Every element of `S` belongs to the image of `S.orderEmbOfFin rfl`. -/
theorem mem_range_orderEmbOfFin {n : ℕ} (S : Finset (Fin n)) {y : Fin n} (hy : y ∈ S) :
    ∃ j : Fin S.card, S.orderEmbOfFin rfl j = y := by
  have hmem : y ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hy
  exact Set.mem_range.mp hmem

/-- The unique `0`-indexed `k`-th smallest element of `S` (or `none` if `S.card ≤ k`). -/
noncomputable def setKth {n : ℕ} (S : Finset (Fin n)) (k : ℕ) : Option (Fin n) :=
  if hk : k < S.card then some (S.orderEmbOfFin rfl ⟨k, hk⟩) else none

/-- Membership and exact rank of `S.orderEmbOfFin rfl idx`. -/
theorem orderEmbOfFin_rankIn {n : ℕ} (S : Finset (Fin n)) (idx : Fin S.card) :
    S.orderEmbOfFin rfl idx ∈ S ∧ rankIn S (S.orderEmbOfFin rfl idx) = idx.val := by
  let emb := S.orderEmbOfFin rfl
  have hmem : emb idx ∈ S := Finset.orderEmbOfFin_mem S rfl idx
  refine ⟨hmem, ?_⟩
  unfold rankIn
  have hbij : (S.filter (· < emb idx)).card = (Finset.range idx.val).card := by
    symm
    refine Finset.card_bij
      (fun i hi => emb ⟨i, lt_trans (Finset.mem_range.mp hi) idx.isLt⟩)
      ?_ ?_ ?_
    · intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S rfl _, ?_⟩
      exact emb.strictMono (by simpa [Fin.lt_def] using Finset.mem_range.mp hi)
    · intro i₁ _ i₂ _ heq
      have hfin := emb.injective heq
      exact congrArg Fin.val hfin
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyS, hylt⟩
      obtain ⟨j, hj⟩ := mem_range_orderEmbOfFin S hyS
      have hj_lt : j < idx := by
        rw [← hj] at hylt
        exact emb.strictMono.lt_iff_lt.mp hylt
      refine ⟨j.val, Finset.mem_range.mpr hj_lt, ?_⟩
      simpa using hj
  rw [hbij, Finset.card_range]

/-- Characterization of `setKth S k = some e` via membership and `rankIn S e = k`. -/
theorem setKth_eq_some_iff {n : ℕ} (S : Finset (Fin n)) (k : ℕ) (e : Fin n) :
    setKth S k = some e ↔ e ∈ S ∧ rankIn S e = k := by
  unfold setKth
  constructor
  · intro h
    split_ifs at h with hk
    · have he : S.orderEmbOfFin rfl ⟨k, hk⟩ = e := Option.some.inj h
      subst he
      exact orderEmbOfFin_rankIn S ⟨k, hk⟩
  · rintro ⟨heS, hrank⟩
    have hk : k < S.card := by
      rw [← hrank]
      exact rankIn_lt_card S heS
    simp only [hk, ↓reduceDIte]
    congr 1
    have hspec := orderEmbOfFin_rankIn S ⟨k, hk⟩
    exact rankIn_injOn S hspec.1 heS (hspec.2.trans hrank.symm)

/-- Lower median of a finite subset `S` (`(S.card - 1) / 2`-th smallest element, `none` if empty). -/
noncomputable def setMedian {n : ℕ} (S : Finset (Fin n)) : Option (Fin n) :=
  setKth S ((S.card - 1) / 2)

/-- Characterization of `setMedian S = some e`. -/
theorem setMedian_eq_some_iff {n : ℕ} (S : Finset (Fin n)) (e : Fin n) :
    setMedian S = some e ↔ e ∈ S ∧ rankIn S e = (S.card - 1) / 2 :=
  setKth_eq_some_iff S ((S.card - 1) / 2) e

/-- Adding a disjoint lower block `L` and upper block `R` around `S` shifts `rankIn e` by `L.card`. -/
theorem rankIn_union_sandwich {n : ℕ} (L S R : Finset (Fin n))
    (hLS : ∀ x ∈ L, ∀ y ∈ S, x < y) (hSR : ∀ y ∈ S, ∀ z ∈ R, y < z)
    {e : Fin n} (he : e ∈ S) :
    rankIn (L ∪ S ∪ R) e = L.card + rankIn S e ∧
      (L ∪ S ∪ R).card = L.card + S.card + R.card := by
  have hdisj_LS : Disjoint L S := Finset.disjoint_left.mpr fun x hxL hxS =>
    lt_irrefl x (hLS x hxL x hxS)
  have hdisj_LR : Disjoint L R := Finset.disjoint_left.mpr fun x hxL hxR =>
    lt_irrefl x (lt_trans (hLS x hxL e he) (hSR e he x hxR))
  have hdisj_SR : Disjoint S R := Finset.disjoint_left.mpr fun x hxS hxR =>
    lt_irrefl x (hSR x hxS x hxR)
  have hdisj_LSR : Disjoint (L ∪ S) R := Finset.disjoint_union_left.mpr ⟨hdisj_LR, hdisj_SR⟩
  have hcard : (L ∪ S ∪ R).card = L.card + S.card + R.card := by
    rw [Finset.card_union_of_disjoint hdisj_LSR, Finset.card_union_of_disjoint hdisj_LS]
  have hfilter : (L ∪ S ∪ R).filter (· < e) = L ∪ S.filter (· < e) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨(hxL | hxS) | hxR, hxe⟩
      · exact Or.inl hxL
      · exact Or.inr ⟨hxS, hxe⟩
      · exact False.elim (lt_asymm (hSR e he x hxR) hxe)
    · rintro (hxL | ⟨hxS, hxe⟩)
      · exact ⟨Or.inl (Or.inl hxL), hLS x hxL e he⟩
      · exact ⟨Or.inl (Or.inr hxS), hxe⟩
  have hdisj_filt : Disjoint L (S.filter (· < e)) :=
    Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj_LS
  unfold rankIn
  rw [hfilter, Finset.card_union_of_disjoint hdisj_filt]
  exact ⟨rfl, hcard⟩

/-- Sandwich lemma used in `Theorem 2` (`Claim 16`): padding `U` with `ℓ` smaller elements `L` and
`r` larger elements `R` puts `setKth U k` at `setMedian (L ∪ U ∪ R)`. -/
theorem setMedian_sandwich_kth {n : ℕ} (U L R : Finset (Fin n)) (k : ℕ)
    (hk : k < U.card)
    (hLU : ∀ x ∈ L, ∀ y ∈ U, x < y) (hUR : ∀ y ∈ U, ∀ z ∈ R, y < z)
    (hL : L.card = if 2 * k < U.card then U.card - 1 - 2 * k else 0)
    (hR : R.card = if 2 * k < U.card then 0 else 2 * k + 1 - U.card) :
    setMedian (L ∪ U ∪ R) = setKth U k := by
  have hk_ne : ∃ e, setKth U k = some e :=
    ⟨U.orderEmbOfFin rfl ⟨k, hk⟩, by simp [setKth, hk]⟩
  rcases hk_ne with ⟨e, he⟩
  obtain ⟨heU, hrank⟩ := (setKth_eq_some_iff U k e).mp he
  obtain ⟨hrank', hcard'⟩ := rankIn_union_sandwich L U R hLU hUR heU
  rw [he, setMedian_eq_some_iff]
  refine ⟨Finset.mem_union_left R (Finset.mem_union_right L heU), ?_⟩
  rw [hrank', hcard', hrank]
  by_cases h2k : 2 * k < U.card
  · simp only [h2k, ↓reduceIte] at hL hR
    rw [hL, hR]
    omega
  · simp only [h2k, ↓reduceIte] at hL hR
    rw [hL, hR]
    omega

/-- Low-padding recovery used in `Claim 12` (`Theorem 11`): inserting `r = S.card - 1 - 2 * rankIn S e`
elements strictly below `S` recovers any lower-half element `e ∈ S` as `setMedian (L ∪ S)`. -/
theorem setMedian_insert_low_recovers {n : ℕ} (L S : Finset (Fin n)) {e : Fin n}
    (he : e ∈ S) (hLS : ∀ x ∈ L, ∀ y ∈ S, x < y)
    (hlow : 2 * rankIn S e < S.card) (hL : L.card = S.card - 1 - 2 * rankIn S e) :
    setMedian (L ∪ S) = some e := by
  have hk : rankIn S e < S.card := rankIn_lt_card S he
  have hsand := setMedian_sandwich_kth S L ∅ (rankIn S e) hk hLS
    (fun _ _ z hz => False.elim (Finset.notMem_empty z hz))
    (by simp [hlow, hL]) (by simp [hlow])
  have hkth : setKth S (rankIn S e) = some e := (setKth_eq_some_iff S (rankIn S e) e).mpr ⟨he, rfl⟩
  simpa [Finset.union_empty, hkth] using hsand

/-- High-padding recovery used in `Claim 12` (`Theorem 11`): inserting `r = 2 * rankIn S e + 1 - S.card`
elements strictly above `S` recovers any upper-half element `e ∈ S` as `setMedian (S ∪ R)`. -/
theorem setMedian_insert_high_recovers {n : ℕ} (S R : Finset (Fin n)) {e : Fin n}
    (he : e ∈ S) (hSR : ∀ y ∈ S, ∀ z ∈ R, y < z)
    (hhigh : ¬ 2 * rankIn S e < S.card) (hR : R.card = 2 * rankIn S e + 1 - S.card) :
    setMedian (S ∪ R) = some e := by
  have hk : rankIn S e < S.card := rankIn_lt_card S he
  have hsand := setMedian_sandwich_kth S ∅ R (rankIn S e) hk
    (fun x hx _ _ => False.elim (Finset.notMem_empty x hx)) hSR
    (by simp [hhigh]) (by simp [hhigh, hR])
  have hkth : setKth S (rankIn S e) = some e := (setKth_eq_some_iff S (rankIn S e) e).mpr ⟨he, rfl⟩
  simpa [Finset.empty_union, hkth] using hsand

/-- Minimum element of a finite subset `S` (`none` if empty). -/
def setMin {n : ℕ} (S : Finset (Fin n)) : Option (Fin n) :=
  if h : S.Nonempty then some (S.min' h) else none

/-- Characterization of `setMin S = some e`. -/
theorem setMin_eq_some_iff {n : ℕ} (S : Finset (Fin n)) (e : Fin n) :
    setMin S = some e ↔ e ∈ S ∧ ∀ y ∈ S, e ≤ y := by
  unfold setMin
  constructor
  · intro h
    split_ifs at h with hne
    have he : S.min' hne = e := Option.some.inj h
    subst he
    exact ⟨Finset.min'_mem S hne, fun y hy => Finset.min'_le S y hy⟩
  · rintro ⟨he, hle⟩
    have hne : S.Nonempty := ⟨e, he⟩
    simp only [hne, ↓reduceDIte]
    congr 1
    exact le_antisymm (Finset.min'_le S e he) (hle (S.min' hne) (Finset.min'_mem S hne))

/-- Characterization of `setMin S = none`. -/
theorem setMin_eq_none_iff {n : ℕ} (S : Finset (Fin n)) :
    setMin S = none ↔ S = ∅ := by
  unfold setMin
  by_cases hne : S.Nonempty
  · simp [hne, hne.ne_empty]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- Weak predecessor of `x` in `S`: largest element of `S` at most `x`, or `none`. -/
def setPred {n : ℕ} (S : Finset (Fin n)) (x : Fin n) : Option (Fin n) :=
  let leS := S.filter (· ≤ x)
  if h : leS.Nonempty then some (leS.max' h) else none

/-- Characterization of `setPred S x = some e`. -/
theorem setPred_eq_some_iff {n : ℕ} (S : Finset (Fin n)) (x e : Fin n) :
    setPred S x = some e ↔ e ∈ S ∧ e ≤ x ∧ ∀ y ∈ S, y ≤ x → y ≤ e := by
  unfold setPred
  dsimp only
  set leS := S.filter (· ≤ x)
  constructor
  · intro h
    split_ifs at h with hne
    have he : leS.max' hne = e := Option.some.inj h
    subst he
    have hmem := Finset.mem_filter.mp (Finset.max'_mem leS hne)
    exact ⟨hmem.1, hmem.2, fun y hy hyx => Finset.le_max' leS y (Finset.mem_filter.mpr ⟨hy, hyx⟩)⟩
  · rintro ⟨he, hex, hmax⟩
    have he_leS : e ∈ leS := Finset.mem_filter.mpr ⟨he, hex⟩
    have hne : leS.Nonempty := ⟨e, he_leS⟩
    simp only [hne, ↓reduceDIte]
    congr 1
    refine le_antisymm ?_ (Finset.le_max' leS e he_leS)
    have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem leS hne)
    exact hmax (leS.max' hne) hmax_mem.1 hmax_mem.2

/-- Characterization of `setPred S x = none`. -/
theorem setPred_eq_none_iff {n : ℕ} (S : Finset (Fin n)) (x : Fin n) :
    setPred S x = none ↔ ∀ y ∈ S, x < y := by
  unfold setPred
  dsimp only
  set leS := S.filter (· ≤ x)
  constructor
  · intro h
    split_ifs at h with hne
    intro y hy
    by_contra hle
    exact hne ⟨y, Finset.mem_filter.mpr ⟨hy, not_lt.mp hle⟩⟩
  · intro hgt
    have hempty : ¬ leS.Nonempty := by
      rintro ⟨y, hy⟩
      rcases Finset.mem_filter.mp hy with ⟨hyS, hyx⟩
      exact absurd hyx (not_le_of_gt (hgt y hyS))
    simp [hempty]

/-- Reference single-step transition of `SetOp n` on a finite subset `S`. -/
noncomputable def evalSetOp {n : ℕ} (S : Finset (Fin n)) :
    SetOp n → Finset (Fin n) × Option (Fin n)
  | .insert x => (insert x S, none)
  | .delete x => (S.erase x, none)
  | .min => (S, setMin S)
  | .median => (S, setMedian S)
  | .pred x => (S, setPred S x)

/-- Reference execution of a list of `SetOp n` operations from initial subset `S`. -/
noncomputable def runSetOps {n : ℕ} (S : Finset (Fin n)) :
    List (SetOp n) → Finset (Fin n) × List (Option (Fin n))
  | [] => (S, [])
  | op :: rest =>
      let r := evalSetOp S op
      let r' := runSetOps r.1 rest
      (r'.1, r.2 :: r'.2)

/-- Append decomposition for `runSetOps`. -/
theorem runSetOps_append {n : ℕ} (S : Finset (Fin n)) (ops₁ ops₂ : List (SetOp n)) :
    runSetOps S (ops₁ ++ ops₂) =
      let r₁ := runSetOps S ops₁
      let r₂ := runSetOps r₁.1 ops₂
      (r₂.1, r₁.2 ++ r₂.2) := by
  induction ops₁ generalizing S with
  | nil => simp [runSetOps]
  | cons op rest ih =>
      simp only [List.cons_append, runSetOps]
      rw [ih (evalSetOp S op).1]

/-- Batch insert operations for a list of elements. -/
def insertListOps {n : ℕ} (xs : List (Fin n)) : List (SetOp n) :=
  xs.map SetOp.insert

/-- Batch delete operations for a list of elements. -/
def deleteListOps {n : ℕ} (xs : List (Fin n)) : List (SetOp n) :=
  xs.map SetOp.delete

/-- Executing `insertListOps xs` adds `xs.toFinset` to `S`. -/
theorem runSetOps_insertListOps {n : ℕ} (S : Finset (Fin n)) (xs : List (Fin n)) :
    (runSetOps S (insertListOps xs)).1 = S ∪ xs.toFinset := by
  induction xs generalizing S with
  | nil => simp [insertListOps, runSetOps]
  | cons x rest ih =>
      simp only [insertListOps, List.map_cons, runSetOps, evalSetOp]
      change (runSetOps (insert x S) (insertListOps rest)).1 = _
      rw [ih (insert x S)]
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
      tauto

/-- Executing `deleteListOps xs` removes `xs.toFinset` from `S`. -/
theorem runSetOps_deleteListOps {n : ℕ} (S : Finset (Fin n)) (xs : List (Fin n)) :
    (runSetOps S (deleteListOps xs)).1 = S \ xs.toFinset := by
  induction xs generalizing S with
  | nil => simp [deleteListOps, runSetOps]
  | cons x rest ih =>
      simp only [deleteListOps, List.map_cons, runSetOps, evalSetOp]
      change (runSetOps (S.erase x) (deleteListOps rest)).1 = _
      rw [ih (S.erase x)]
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert, not_or]
      tauto

end SetSemantics

/-! ## Section 2: Non-Adaptivity, Partial Simulation, and Live `PNP` Embeddings -/

section NonAdaptModelAndEmbeddings

/-- Append decomposition for `PD06InformationTransferTreeCore.runOps`. -/
theorem runOps_append {Op Ans : Type} {w : ℕ} (ds : CellProbeDS Op Ans w)
    (ops₁ ops₂ : List Op) (m : Mem w) :
    runOps ds (ops₁ ++ ops₂) m =
      let r₁ := runOps ds ops₁ m
      let r₂ := runOps ds ops₂ r₁.2
      (r₁.1 ++ r₂.1, r₂.2) := by
  induction ops₁ generalizing m with
  | nil => simp [runOps]
  | cons op rest ih =>
      simp only [List.cons_append, runOps]
      rw [ih (evalTree (ds.prog op) m).2]

/-- Predicate asserting that `tree : ProbeTree w Ans` only reads and writes cell addresses in `S`. -/
inductive TreeAccessesOnly {w : ℕ} {Ans : Type} (S : Finset ℕ) :
    ProbeTree w Ans → Prop where
  -- Leaf node accesses no cells.
  | done (ans : Ans) : TreeAccessesOnly S (.done ans)
  -- Read node whose address lies in `S` and whose continuations also stay in `S`.
  | read (addr : ℕ) (haddr : addr ∈ S) (next : Fin (2 ^ w) → ProbeTree w Ans)
      (hnext : ∀ v, TreeAccessesOnly S (next v)) :
      TreeAccessesOnly S (.read addr next)
  -- Write node whose address lies in `S` and whose continuation stays in `S`.
  | write (addr : ℕ) (haddr : addr ∈ S) (val : Fin (2 ^ w)) (next : ProbeTree w Ans)
      (hnext : TreeAccessesOnly S next) :
      TreeAccessesOnly S (.write addr val next)

/-- Monotonicity of `TreeAccessesOnly` under superset expansion. -/
theorem TreeAccessesOnly.mono {w : ℕ} {Ans : Type} {S₁ S₂ : Finset ℕ}
    {tree : ProbeTree w Ans} (h : TreeAccessesOnly S₁ tree) (hsub : S₁ ⊆ S₂) :
    TreeAccessesOnly S₂ tree := by
  induction h with
  | done ans => exact .done ans
  | read addr haddr next _ ih => exact .read addr (hsub haddr) next ih
  | write addr haddr val next _ ih => exact .write addr (hsub haddr) val next ih

/-- Every cell read during execution of `tree` lies in `S` when `TreeAccessesOnly S tree`. -/
theorem treeReadSet_subset_of_accessesOnly {w : ℕ} {Ans : Type} {S : Finset ℕ}
    {tree : ProbeTree w Ans} (h : TreeAccessesOnly S tree) (m : Mem w) :
    treeReadSet tree m ⊆ S := by
  induction h generalizing m with
  | done _ => simp [treeReadSet, treeTrace, traceReadSet]
  | read addr haddr next _ ih =>
      intro a ha
      simp only [treeReadSet, treeTrace, traceReadSet, List.filterMap_cons, List.toFinset_cons,
        Finset.mem_insert] at ha
      rcases ha with rfl | ha'
      · exact haddr
      · exact ih (m addr) m ha'
  | write addr _ val next _ ih =>
      intro a ha
      simp only [treeReadSet, treeTrace, traceReadSet, List.filterMap_cons] at ha
      exact ih (memUpdate m addr val) ha

/-- Every cell written during execution of `tree` lies in `S` when `TreeAccessesOnly S tree`. -/
theorem treeWriteSet_subset_of_accessesOnly {w : ℕ} {Ans : Type} {S : Finset ℕ}
    {tree : ProbeTree w Ans} (h : TreeAccessesOnly S tree) (m : Mem w) :
    treeWriteSet tree m ⊆ S := by
  induction h generalizing m with
  | done _ => simp [treeWriteSet, treeTrace, traceWriteSet]
  | read addr _ next _ ih =>
      intro a ha
      simp only [treeWriteSet, treeTrace, traceWriteSet, List.filterMap_cons] at ha
      exact ih (m addr) m ha
  | write addr haddr val next _ ih =>
      intro a ha
      simp only [treeWriteSet, treeTrace, traceWriteSet, List.filterMap_cons, List.toFinset_cons,
        Finset.mem_insert] at ha
      rcases ha with rfl | ha'
      · exact haddr
      · exact ih (memUpdate m addr val) ha'

/-- Set of all cell addresses touched (read or written) by a probe trace. -/
def traceTouchSet {w : ℕ} (tr : List (ProbeEvent w)) : Finset ℕ :=
  traceReadSet tr ∪ traceWriteSet tr

/-- The number of distinct touched cells in `tr` is at most `tr.length`. -/
theorem traceTouchSet_card_le {w : ℕ} (tr : List (ProbeEvent w)) :
    (traceTouchSet tr).card ≤ tr.length := by
  have hsub : traceTouchSet tr ⊆ (tr.map ProbeEvent.addr).toFinset := by
    intro a ha
    simp only [traceTouchSet, Finset.mem_union] at ha
    rw [List.mem_toFinset, List.mem_map]
    rcases ha with hR | hW
    · have hex : ∃ v, ProbeEvent.read a v ∈ tr := by
        induction tr with
        | nil => simp [traceReadSet] at hR
        | cons e rest ih =>
            cases e with
            | read b v =>
                simp only [traceReadSet, List.filterMap_cons, List.toFinset_cons,
                  Finset.mem_insert] at hR
                rcases hR with rfl | hR'
                · exact ⟨v, List.mem_cons_self⟩
                · obtain ⟨u, hu⟩ := ih hR'; exact ⟨u, List.mem_cons_of_mem _ hu⟩
            | write b v =>
                simp only [traceReadSet, List.filterMap_cons] at hR
                obtain ⟨u, hu⟩ := ih hR; exact ⟨u, List.mem_cons_of_mem _ hu⟩
      obtain ⟨v, hv⟩ := hex
      exact ⟨ProbeEvent.read a v, hv, rfl⟩
    · obtain ⟨v, hv⟩ := mem_traceWriteSet_iff.mp hW
      exact ⟨ProbeEvent.write a v, hv, rfl⟩
  calc
    (traceTouchSet tr).card ≤ ((tr.map ProbeEvent.addr).toFinset).card := Finset.card_le_card hsub
    _ ≤ (tr.map ProbeEvent.addr).length := List.toFinset_card_le _
    _ = tr.length := List.length_map _

/-- Both `treeReadSet` and `treeWriteSet` have cardinality at most `treeProbes`. -/
theorem treeTouch_card_le_treeProbes {w : ℕ} {Ans : Type} (tree : ProbeTree w Ans) (m : Mem w) :
    (treeReadSet tree m ∪ treeWriteSet tree m).card ≤ treeProbes tree m :=
  traceTouchSet_card_le (treeTrace tree m)

/-- Executing a tree `TreeAccessesOnly S tree` preserves agreement on `M ⊇ S` and leaves cells
outside `S` unchanged. -/
theorem evalTree_agree_of_subset {w : ℕ} {Ans : Type} {S M : Finset ℕ}
    {tree : ProbeTree w Ans} (hacc : TreeAccessesOnly S tree) (hSM : S ⊆ M)
    {m₁ m₂ : Mem w} (hagree : ∀ a ∈ M, m₁ a = m₂ a) :
    (evalTree tree m₁).1 = (evalTree tree m₂).1 ∧
    (∀ a ∈ M, (evalTree tree m₁).2 a = (evalTree tree m₂).2 a) ∧
    (∀ a, a ∉ S → (evalTree tree m₁).2 a = m₁ a) ∧
    (∀ a, a ∉ S → (evalTree tree m₂).2 a = m₂ a) := by
  induction hacc generalizing m₁ m₂ with
  | done ans =>
      exact ⟨rfl, hagree, fun _ _ => rfl, fun _ _ => rfl⟩
  | read addr haddr next _ ih =>
      have hval : m₁ addr = m₂ addr := hagree addr (hSM haddr)
      simp only [evalTree, ← hval]
      exact ih (m₁ addr) hagree
  | write addr haddr val next _ ih =>
      have hagree' : ∀ a ∈ M, memUpdate m₁ addr val a = memUpdate m₂ addr val a := by
        intro a haM
        by_cases ha : a = addr
        · subst ha; simp [memUpdate]
        · rw [memUpdate_other _ _ _ _ ha, memUpdate_other _ _ _ _ ha]
          exact hagree a haM
      obtain ⟨h1, h2, h3, h4⟩ := ih hagree'
      refine ⟨h1, h2, ?_, ?_⟩
      · intro a haS
        have hne : a ≠ addr := fun heq => haS (heq ▸ haddr)
        rw [evalTree, h3 a haS, memUpdate_other _ _ _ _ hne]
      · intro a haS
        have hne : a ≠ addr := fun heq => haS (heq ▸ haddr)
        rw [evalTree, h4 a haS, memUpdate_other _ _ _ _ hne]

/-- Sequential execution of operations accessing subsets of `S ⊆ M` preserves agreement on `M`
and leaves all cells outside `S` unchanged. -/
theorem runOps_agree_of_subset {Op Ans : Type} {w : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : List Op) (S M : Finset ℕ) (hSM : S ⊆ M)
    (hops : ∀ op ∈ ops, TreeAccessesOnly S (ds.prog op))
    {m₁ m₂ : Mem w} (hagree : ∀ a ∈ M, m₁ a = m₂ a) :
    (runOps ds ops m₁).1 = (runOps ds ops m₂).1 ∧
    (∀ a ∈ M, (runOps ds ops m₁).2 a = (runOps ds ops m₂).2 a) ∧
    (∀ a, a ∉ S → (runOps ds ops m₁).2 a = m₁ a) ∧
    (∀ a, a ∉ S → (runOps ds ops m₂).2 a = m₂ a) := by
  induction ops generalizing m₁ m₂ with
  | nil => exact ⟨rfl, hagree, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons op rest ih =>
      have hop : TreeAccessesOnly S (ds.prog op) := hops op List.mem_cons_self
      have hrest : ∀ op' ∈ rest, TreeAccessesOnly S (ds.prog op') :=
        fun op' h' => hops op' (List.mem_cons_of_mem _ h')
      obtain ⟨ha1, hm1, hu1, hu2⟩ := evalTree_agree_of_subset hop hSM hagree
      obtain ⟨ha_r, hm_r, hu_r1, hu_r2⟩ := ih hrest hm1
      refine ⟨?_, hm_r, ?_, ?_⟩
      · simp only [runOps, ha1, ha_r]
      · intro a haS
        simp only [runOps]
        rw [hu_r1 a haS, hu1 a haS]
      · intro a haS
        simp only [runOps]
        rw [hu_r2 a haS, hu2 a haS]

/-- Whether executing `tree` on memory `m` reads or writes any address inside `bad : Finset ℕ`. -/
def treeTouches {w : ℕ} {Ans : Type} (bad : Finset ℕ) :
    ProbeTree w Ans → Mem w → Bool
  | .done _, _ => false
  | .read addr next, m =>
      if addr ∈ bad then true else treeTouches bad (next (m addr)) m
  | .write addr val next, m =>
      if addr ∈ bad then true else treeTouches bad next (memUpdate m addr val)

/-- If two memories agree outside `bad`, `treeTouches bad` returns the exact same Boolean. -/
theorem treeTouches_eq_of_agree_outside {w : ℕ} {Ans : Type} (bad : Finset ℕ)
    (tree : ProbeTree w Ans) {m₁ m₂ : Mem w} (hagree : ∀ a, a ∉ bad → m₁ a = m₂ a) :
    treeTouches bad tree m₁ = treeTouches bad tree m₂ := by
  induction tree generalizing m₁ m₂ with
  | done _ => rfl
  | read addr next ih =>
      simp only [treeTouches]
      by_cases hbad : addr ∈ bad
      · simp [hbad]
      · simp only [hbad, ↓reduceIte]
        rw [hagree addr hbad]
        exact ih (m₂ addr) hagree
  | write addr val next ih =>
      simp only [treeTouches]
      by_cases hbad : addr ∈ bad
      · simp [hbad]
      · simp only [hbad, ↓reduceIte]
        refine ih ?_
        intro a ha
        by_cases ha_eq : a = addr
        · subst ha_eq; simp [memUpdate]
        · rw [memUpdate_other _ _ _ _ ha_eq, memUpdate_other _ _ _ _ ha_eq]
          exact hagree a ha

/-- If `treeTouches bad tree m₁ = false` and `m₁, m₂` agree outside `bad`, `evalTree` returns
the exact same answer and resulting memories agree outside `bad`. -/
theorem evalTree_eq_of_not_touches {w : ℕ} {Ans : Type} (bad : Finset ℕ)
    (tree : ProbeTree w Ans) {m₁ m₂ : Mem w}
    (hagree : ∀ a, a ∉ bad → m₁ a = m₂ a) (hnt : treeTouches bad tree m₁ = false) :
    (evalTree tree m₁).1 = (evalTree tree m₂).1 ∧
    (∀ a, a ∉ bad → (evalTree tree m₁).2 a = (evalTree tree m₂).2 a) := by
  induction tree generalizing m₁ m₂ with
  | done _ => exact ⟨rfl, hagree⟩
  | read addr next ih =>
      simp only [treeTouches] at hnt
      by_cases hbad : addr ∈ bad
      · simp [hbad] at hnt
      · simp only [hbad, ↓reduceIte] at hnt
        simp only [evalTree, ← hagree addr hbad]
        exact ih (m₁ addr) hagree hnt
  | write addr val next ih =>
      simp only [treeTouches] at hnt
      by_cases hbad : addr ∈ bad
      · simp [hbad] at hnt
      · simp only [hbad, ↓reduceIte] at hnt
        simp only [evalTree]
        refine ih ?_ hnt
        intro a ha
        by_cases ha_eq : a = addr
        · subst ha_eq; simp [memUpdate]
        · rw [memUpdate_other _ _ _ _ ha_eq, memUpdate_other _ _ _ _ ha_eq]
          exact hagree a ha

/-- Whenever `treeTouches bad tree m = true`, at least one cell in `bad` is touched by `tree` on `m`. -/
theorem treeTouches_true_imp_exists_mem {w : ℕ} {Ans : Type} (bad : Finset ℕ)
    (tree : ProbeTree w Ans) (m : Mem w) (ht : treeTouches bad tree m = true) :
    ∃ a ∈ bad, a ∈ treeReadSet tree m ∨ a ∈ treeWriteSet tree m := by
  induction tree generalizing m with
  | done _ => simp [treeTouches] at ht
  | read addr next ih =>
      simp only [treeTouches] at ht
      by_cases hbad : addr ∈ bad
      · refine ⟨addr, hbad, Or.inl ?_⟩
        simp [treeReadSet, treeTrace, traceReadSet]
      · simp only [hbad, ↓reduceIte] at ht
        obtain ⟨a, ha_bad, ha_rw⟩ := ih (m addr) m ht
        refine ⟨a, ha_bad, ?_⟩
        rcases ha_rw with haR | haW
        · left
          simp only [treeReadSet, treeTrace, traceReadSet, List.filterMap_cons,
            List.toFinset_cons, Finset.mem_insert]
          exact Or.inr haR
        · right
          simp only [treeWriteSet, treeTrace, traceWriteSet, List.filterMap_cons]
          exact haW
  | write addr val next ih =>
      simp only [treeTouches] at ht
      by_cases hbad : addr ∈ bad
      · refine ⟨addr, hbad, Or.inr ?_⟩
        simp [treeWriteSet, treeTrace, traceWriteSet]
      · simp only [hbad, ↓reduceIte] at ht
        obtain ⟨a, ha_bad, ha_rw⟩ := ih (memUpdate m addr val) ht
        refine ⟨a, ha_bad, ?_⟩
        rcases ha_rw with haR | haW
        · left
          simp only [treeReadSet, treeTrace, traceReadSet, List.filterMap_cons]
          exact haR
        · right
          simp only [treeWriteSet, treeTrace, traceWriteSet, List.filterMap_cons,
            List.toFinset_cons, Finset.mem_insert]
          exact Or.inr haW

/-- For pairwise disjoint cell buckets `B_i`, the number of buckets touched by `tree` on `m`
is at most `treeProbes tree m`. -/
theorem sum_treeTouches_disjoint_le_probes {w a : ℕ} {Ans : Type}
    (B : Fin a → Finset ℕ) (hdisj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (B i₁) (B i₂))
    (tree : ProbeTree w Ans) (m : Mem w) :
    (∑ i : Fin a, if treeTouches (B i) tree m = true then 1 else 0) ≤ treeProbes tree m := by
  let T := treeReadSet tree m ∪ treeWriteSet tree m
  have hpick : ∀ i : Fin a, treeTouches (B i) tree m = true → ∃ x ∈ B i ∩ T, True := by
    intro i hi
    obtain ⟨x, hxB, hxT⟩ := treeTouches_true_imp_exists_mem (B i) tree m hi
    exact ⟨x, Finset.mem_inter.mpr ⟨hxB, Finset.mem_union.mpr hxT⟩, trivial⟩
  have hsum_le : (∑ i : Fin a, if treeTouches (B i) tree m = true then 1 else 0) ≤
      ∑ i : Fin a, (B i ∩ T).card := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : treeTouches (B i) tree m = true
    · simp only [hi, ↓reduceIte]
      obtain ⟨x, hx, _⟩ := hpick i hi
      exact Finset.card_pos.mpr ⟨x, hx⟩
    · simp [hi]
  have hbi_union : (Finset.univ.biUnion fun i : Fin a => B i ∩ T).card =
      ∑ i : Fin a, (B i ∩ T).card := by
    refine Finset.card_biUnion fun i₁ _ i₂ _ hne => ?_
    exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hdisj i₁ i₂ hne)
  have hsubT : (Finset.univ.biUnion fun i : Fin a => B i ∩ T) ⊆ T := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
    exact (Finset.mem_inter.mp hxi).2
  calc
    (∑ i : Fin a, if treeTouches (B i) tree m = true then 1 else 0)
        ≤ ∑ i : Fin a, (B i ∩ T).card := hsum_le
    _ = (Finset.univ.biUnion fun i : Fin a => B i ∩ T).card := hbi_union.symm
    _ ≤ T.card := Finset.card_le_card hsubT
    _ ≤ treeProbes tree m := treeTouch_card_le_treeProbes tree m

/-- Correctness predicate for a dynamic cell-probe set-maintenance data structure over `Fin n`. -/
def CorrectSetDS {n w : ℕ} (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) : Prop :=
  ∀ ops : List (SetOp n), (runOps ds ops ds.initMem).1 = (runSetOps ∅ ops).2

/-- Sequential preservation lemma: if `CorrectSetDS ds` holds and `ops` produces set `S`, then
executing any extra operation `op` from the resulting memory returns `(evalSetOp S op).2`. -/
theorem CorrectSetDS.eval_after {n w : ℕ} {ds : CellProbeDS (SetOp n) (Option (Fin n)) w}
    (hcorr : CorrectSetDS ds) (ops : List (SetOp n)) (op : SetOp n) :
    (evalTree (ds.prog op) (runOps ds ops ds.initMem).2).1 =
      (evalSetOp (runSetOps ∅ ops).1 op).2 := by
  have hrun := hcorr (ops ++ [op])
  rw [runOps_append, runSetOps_append] at hrun
  dsimp only [runOps, runSetOps] at hrun
  rw [hcorr ops] at hrun
  exact (List.cons.inj (List.append_cancel_left hrun)).1

/-- Any correct set-maintenance data structure over `Fin n` with `n ≥ 2` needs word size `w ≥ 1`. -/
theorem CorrectSetDS.one_le_word_of_two_le {n w : ℕ}
    {ds : CellProbeDS (SetOp n) (Option (Fin n)) w} (hcorr : CorrectSetDS ds) (hn : 2 ≤ n) :
    1 ≤ w := by
  by_contra hw0
  have hw_eq : w = 0 := by omega
  subst hw_eq
  have h0_lt : 0 < n := by omega
  have h1_lt : 1 < n := by omega
  have hfin0 : ∀ x y : Fin (2 ^ 0), x = y := fun x y => by
    apply Fin.ext
    have hx := x.isLt
    have hy := y.isLt
    simp only [Nat.pow_zero] at hx hy
    omega
  have hmem_const : ∀ m₁ m₂ : Mem 0, m₁ = m₂ := fun m₁ m₂ => funext fun a => hfin0 (m₁ a) (m₂ a)
  have hrun0 := hcorr [.insert ⟨0, h0_lt⟩, .min]
  have hrun1 := hcorr [.insert ⟨1, h1_lt⟩, .min]
  have heq_mem : (evalTree (ds.prog (.insert ⟨0, h0_lt⟩)) ds.initMem).2 =
      (evalTree (ds.prog (.insert ⟨1, h1_lt⟩)) ds.initMem).2 := hmem_const _ _
  have hans0 : (runOps ds [.insert ⟨0, h0_lt⟩, .min] ds.initMem).1 =
      [(evalTree (ds.prog (.insert ⟨0, h0_lt⟩)) ds.initMem).1,
       (evalTree (ds.prog .min) (evalTree (ds.prog (.insert ⟨0, h0_lt⟩)) ds.initMem).2).1] := rfl
  have hans1 : (runOps ds [.insert ⟨1, h1_lt⟩, .min] ds.initMem).1 =
      [(evalTree (ds.prog (.insert ⟨1, h1_lt⟩)) ds.initMem).1,
       (evalTree (ds.prog .min) (evalTree (ds.prog (.insert ⟨1, h1_lt⟩)) ds.initMem).2).1] := rfl
  rw [heq_mem] at hans0
  have hmin0 : (runSetOps (∅ : Finset (Fin n)) [.insert ⟨0, h0_lt⟩, .min]).2 =
      [none, some ⟨0, h0_lt⟩] := by
    have hset : setMin ({⟨0, h0_lt⟩} : Finset (Fin n)) = some ⟨0, h0_lt⟩ :=
      (setMin_eq_some_iff _ _).mpr ⟨Finset.mem_singleton_self _, fun y hy => by
        rw [Finset.mem_singleton.mp hy]⟩
    simpa [runSetOps, evalSetOp] using hset
  have hmin1 : (runSetOps (∅ : Finset (Fin n)) [.insert ⟨1, h1_lt⟩, .min]).2 =
      [none, some ⟨1, h1_lt⟩] := by
    have hset : setMin ({⟨1, h1_lt⟩} : Finset (Fin n)) = some ⟨1, h1_lt⟩ :=
      (setMin_eq_some_iff _ _).mpr ⟨Finset.mem_singleton_self _, fun y hy => by
        rw [Finset.mem_singleton.mp hy]⟩
    simpa [runSetOps, evalSetOp] using hset
  rw [hmin0] at hrun0
  rw [hmin1] at hrun1
  have h0eq : (evalTree (ds.prog .min) (evalTree (ds.prog (.insert ⟨1, h1_lt⟩)) ds.initMem).2).1 =
      some ⟨0, h0_lt⟩ := by
    have hget := congrArg (fun l : List (Option (Fin n)) => l[1]?) hrun0
    simpa [hans0] using hget
  have h1eq : (evalTree (ds.prog .min) (evalTree (ds.prog (.insert ⟨1, h1_lt⟩)) ds.initMem).2).1 =
      some ⟨1, h1_lt⟩ := by
    have hget := congrArg (fun l : List (Option (Fin n)) => l[1]?) hrun1
    simpa [hans1] using hget
  have h01 : (⟨0, h0_lt⟩ : Fin n) = ⟨1, h1_lt⟩ := Option.some.inj (h0eq.symm.trans h1eq)
  have hval : (0 : ℕ) = 1 := congrArg Fin.val h01
  exact absurd hval (by decide)

/-- Witness of non-adaptive deletion operations with at most `t_del` accessed cells per delete. -/
def NonAdaptDeletes {n w : ℕ} (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (t_del : ℕ) : Prop :=
  ∃ X_del : Fin n → Finset ℕ, ∀ i : Fin n,
    (X_del i).card ≤ t_del ∧ TreeAccessesOnly (X_del i) (ds.prog (.delete i))

/-- Witness of a non-adaptive minimum query accessing at most `t_min` fixed cells. -/
def NonAdaptMin {n w : ℕ} (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (t_min : ℕ) : Prop :=
  ∃ X_min : Finset ℕ, X_min.card ≤ t_min ∧ TreeAccessesOnly X_min (ds.prog .min)

/-- Witness of non-adaptive insertions with at most `t_ins` accessed cells per insert. -/
def NonAdaptInserts {n w : ℕ} (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (t_ins : ℕ) : Prop :=
  ∃ X_ins : Fin n → Finset ℕ, ∀ i : Fin n,
    (X_ins i).card ≤ t_ins ∧ TreeAccessesOnly (X_ins i) (ds.prog (.insert i))

/-- Witness of a non-adaptive median query accessing at most `t_med` fixed cells. -/
def NonAdaptMedian {n w : ℕ} (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (t_med : ℕ) : Prop :=
  ∃ X_med : Finset ℕ, X_med.card ≤ t_med ∧ TreeAccessesOnly X_med (ds.prog .median)

/-- Witness of non-adaptive predecessor queries with at most `t_pred` accessed cells per query. -/
def NonAdaptPreds {n w : ℕ} (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (t_pred : ℕ) : Prop :=
  ∃ X_pred : Fin n → Finset ℕ, ∀ i : Fin n,
    (X_pred i).card ≤ t_pred ∧ TreeAccessesOnly (X_pred i) (ds.prog (.pred i))

/-- Worst-case adaptive probe bound on `insert` operations. -/
def InsertTimeLe {n w : ℕ} (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (t_ins : ℕ) : Prop :=
  ∀ (i : Fin n) (m : Mem w), treeProbes (ds.prog (.insert i)) m ≤ t_ins

/-- Worst-case adaptive probe bound on `median` queries. -/
def MedianTimeLe {n w : ℕ} (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (t_med : ℕ) : Prop :=
  ∀ m : Mem w, treeProbes (ds.prog .median) m ≤ t_med

/-- Write a sequence of `(addr, val)` pairs sequentially after a base leaf answer. -/
def writeVecToTree {w : ℕ} {Ans : Type} (ans : Ans) :
    List (ℕ × Fin (2 ^ w)) → ProbeTree w Ans
  | [] => .done ans
  | (a, v) :: rest => .write a v (writeVecToTree ans rest)

/-- `writeVecToTree` preserves `TreeAccessesOnly S` whenever every written address lies in `S`. -/
theorem writeVecToTree_accessesOnly {w : ℕ} {Ans : Type} (S : Finset ℕ) (ans : Ans)
    (writes : List (ℕ × Fin (2 ^ w))) (hsub : ∀ p ∈ writes, p.1 ∈ S) :
    TreeAccessesOnly S (writeVecToTree ans writes) := by
  induction writes with
  | nil => exact .done ans
  | cons p rest ih =>
      rcases p with ⟨a, v⟩
      exact .write a (hsub (a, v) List.mem_cons_self) v (writeVecToTree ans rest)
        (ih fun q hq => hsub q (List.mem_cons_of_mem _ hq))

/-- Probe count of `writeVecToTree` equals `writes.length`. -/
theorem writeVecToTree_probes {w : ℕ} {Ans : Type} (ans : Ans)
    (writes : List (ℕ × Fin (2 ^ w))) (m : Mem w) :
    treeProbes (writeVecToTree ans writes) m = writes.length := by
  induction writes generalizing m with
  | nil => simp [writeVecToTree, treeProbes, treeTrace]
  | cons p rest ih =>
      rcases p with ⟨a, v⟩
      unfold treeProbes at ih ⊢
      simp only [writeVecToTree, treeTrace, List.length_cons]
      exact congrArg Nat.succ (ih (memUpdate m a v))

/-- Straight-line non-adaptive cell-probe operation reading a fixed tuple of `t` cells and
optionally updating cells in that tuple. -/
structure NonAdaptOp (w : ℕ) (Ans : Type) (t : ℕ) : Type where
  -- Fixed tuple of `t` memory cell addresses accessed by the operation.
  addrs : Fin t → ℕ
  -- Pure transition mapping the `t` read words to `(answer, new words)`.
  eval : (Fin t → Fin (2 ^ w)) → Ans × (Fin t → Fin (2 ^ w))

/-- Accumulator-based compiler from a `NonAdaptOp` into a `PD06.ProbeTree`. -/
def compileNonAdaptAux {w : ℕ} {Ans : Type} :
    (k : ℕ) → (Fin k → ℕ) → ((Fin k → Fin (2 ^ w)) → Ans × List (ℕ × Fin (2 ^ w))) →
      ProbeTree w Ans
  | 0, _, f =>
      let res := f Fin.elim0
      writeVecToTree res.1 res.2
  | k + 1, addrs, f =>
      .read (addrs 0) fun v =>
        compileNonAdaptAux k (fun j => addrs j.succ) (fun vs => f (Fin.cons v vs))

/-- Compile a `NonAdaptOp` into `PD06.ProbeTree w Ans`. -/
def NonAdaptOp.toProbeTree {w : ℕ} {Ans : Type} {t : ℕ} (op : NonAdaptOp w Ans t) :
    ProbeTree w Ans :=
  compileNonAdaptAux t op.addrs fun vals =>
    let res := op.eval vals
    (res.1, List.ofFn fun j => (op.addrs j, res.2 j))

/-- Every `NonAdaptOp.toProbeTree` accesses only the fixed set of cells `Finset.univ.image op.addrs`. -/
theorem NonAdaptOp.toProbeTree_accessesOnly {w : ℕ} {Ans : Type} {t : ℕ}
    (op : NonAdaptOp w Ans t) :
    TreeAccessesOnly (Finset.univ.image op.addrs) op.toProbeTree := by
  unfold NonAdaptOp.toProbeTree
  have hgen : ∀ (k : ℕ) (S : Finset ℕ) (p : Fin k → ℕ)
      (f : (Fin k → Fin (2 ^ w)) → Ans × List (ℕ × Fin (2 ^ w))),
      (∀ j, p j ∈ S) →
      (∀ vals pair, pair ∈ (f vals).2 → pair.1 ∈ S) →
      TreeAccessesOnly S (compileNonAdaptAux k p f) := by
    intro k
    induction k with
    | zero =>
        intro S p f _ hfw
        exact writeVecToTree_accessesOnly S _ _ (fun pair hp => hfw Fin.elim0 pair hp)
    | succ k ih =>
        intro S p f hp hfw
        refine .read (p 0) (hp 0) _ ?_
        intro v
        refine ih S (fun j => p j.succ) (fun vs => f (Fin.cons v vs))
          (fun j => hp j.succ) (fun vs pair hpair => hfw (Fin.cons v vs) pair hpair)
  refine hgen t (Finset.univ.image op.addrs) op.addrs _
    (fun j => Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) ?_
  intro vals pair hp
  rcases List.mem_ofFn.mp hp with ⟨j, hjeq⟩
  rw [← hjeq]
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

/-- Read-only non-adaptive `LPPPYZ24` query embedded directly into `PD06.ProbeTree w Ans`. -/
def lpppyzQueryToProbeTree {s w : ℕ} {Ans : Type} :
    (t : ℕ) → (Fin t → Fin s) → ((Fin t → Fin (2 ^ w)) → Ans) → ProbeTree w Ans
  | 0, _, f => .done (f Fin.elim0)
  | t + 1, p, f =>
      .read (p 0).val fun v =>
        lpppyzQueryToProbeTree t (fun j => p j.succ) (fun vs => f (Fin.cons v vs))

/-- Embed any `LPPPYZ24NonAdaptiveDictAndHashCore.NonAdaptQuery` into `PD06.ProbeTree w Ans`. -/
def lpppyzQueryToPD06ProbeTree {s w : ℕ} {Ans : Type} {t : ℕ}
    (q : PNP.LPPPYZ24NonAdaptiveDictAndHashCore.NonAdaptQuery s (Fin (2 ^ w)) Ans t) :
    ProbeTree w Ans :=
  lpppyzQueryToProbeTree t q.probes q.evalFn

/-- `lpppyzQueryToPD06ProbeTree` accesses only the image of `q.probes` (size `≤ t`). -/
theorem lpppyzQueryToPD06ProbeTree_accessesOnly {s w : ℕ} {Ans : Type} {t : ℕ}
    (q : PNP.LPPPYZ24NonAdaptiveDictAndHashCore.NonAdaptQuery s (Fin (2 ^ w)) Ans t) :
    TreeAccessesOnly (Finset.univ.image fun j : Fin t => (q.probes j).val)
      (lpppyzQueryToPD06ProbeTree q) := by
  unfold lpppyzQueryToPD06ProbeTree
  have hgen : ∀ (k : ℕ) (p : Fin k → Fin s) (f : (Fin k → Fin (2 ^ w)) → Ans),
      TreeAccessesOnly (Finset.univ.image fun j : Fin k => (p j).val)
        (lpppyzQueryToProbeTree k p f) := by
    intro k
    induction k with
    | zero =>
        intro p f
        exact .done _
    | succ k ih =>
        intro p f
        refine .read (p 0).val (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩) _ ?_
        intro v
        refine (ih (fun j => p j.succ) (fun vs => f (Fin.cons v vs))).mono ?_
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
        exact Finset.mem_image.mpr ⟨j.succ, Finset.mem_univ _, rfl⟩
  exact hgen t q.probes q.evalFn

/-- Exact evaluation preservation between `LPPPYZ24.NonAdaptQuery.eval` and `PD06.evalTree`. -/
theorem lpppyzQueryToPD06ProbeTree_eval {s w : ℕ} {Ans : Type} {t : ℕ}
    (q : PNP.LPPPYZ24NonAdaptiveDictAndHashCore.NonAdaptQuery s (Fin (2 ^ w)) Ans t)
    (mem : Mem w) :
    evalTree (lpppyzQueryToPD06ProbeTree q) mem =
      (q.eval (fun j : Fin s => mem j.val), mem) := by
  unfold lpppyzQueryToPD06ProbeTree
    PNP.LPPPYZ24NonAdaptiveDictAndHashCore.NonAdaptQuery.eval
  have hgen : ∀ (k : ℕ) (p : Fin k → Fin s) (f : (Fin k → Fin (2 ^ w)) → Ans),
      evalTree (lpppyzQueryToProbeTree k p f) mem = (f (fun j => mem (p j).val), mem) := by
    intro k
    induction k with
    | zero =>
        intro p f
        simp only [lpppyzQueryToProbeTree, evalTree]
        congr 2
        funext j
        exact Fin.elim0 j
    | succ k ih =>
        intro p f
        simp only [lpppyzQueryToProbeTree, evalTree, ih]
        congr 2
        funext j
        refine Fin.cases rfl (fun j' => rfl) j
  exact hgen t q.probes q.evalFn

/-- **Live Bridge (`Dynamic -> LPPPYZ24.NonAdaptCellProbeDS`):**
Any snapshot family `D` realized as dynamic setup lists `setupOps : D → List (SetOp n)` on `ds`
whose queries `Q` compile to `t`-probe non-adaptive `NonAdaptQuery` instances induces a static
`LPPPYZ24NonAdaptiveDictAndHashCore.NonAdaptCellProbeDS`. -/
def setSnapshotToLPPPYZ24 {n w s t : ℕ} {D Q : Type}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w)
    (setupOps : D → List (SetOp n))
    (queryMap : Q → PNP.LPPPYZ24NonAdaptiveDictAndHashCore.NonAdaptQuery s (Fin (2 ^ w)) (Option (Fin n)) t)
    (target : D → Q → Option (Fin n))
    (hmatch : ∀ d q,
      (queryMap q).eval (fun j : Fin s => (runOps ds (setupOps d) ds.initMem).2 j.val) =
        target d q) :
    PNP.LPPPYZ24NonAdaptiveDictAndHashCore.NonAdaptCellProbeDS D Q (Option (Fin n)) s
      (Fin (2 ^ w)) t target where
  encode d j := (runOps ds (setupOps d) ds.initMem).2 j.val
  query := queryMap
  correct := hmatch

/-- **Live Bridge (`Dynamic -> GM07SuccinctCellProbeCore.SuccinctDS`):**
Static snapshot projection of `ds` into `GM07SuccinctCellProbeCore.SuccinctDS`. -/
def setSnapshotToGM07 {n w s t : ℕ} {D Q : Type}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w)
    (setupOps : D → List (SetOp n))
    (queryMap : Q → PNP.LPPPYZ24NonAdaptiveDictAndHashCore.NonAdaptQuery s (Fin (2 ^ w)) (Option (Fin n)) t)
    (target : D → Q → Option (Fin n))
    (hmatch : ∀ d q,
      (queryMap q).eval (fun j : Fin s => (runOps ds (setupOps d) ds.initMem).2 j.val) =
        target d q) :
    PNP.GM07SuccinctCellProbeCore.SuccinctDS D Q (Option (Fin n)) s (Fin (2 ^ w)) t target :=
  (setSnapshotToLPPPYZ24 ds setupOps queryMap target hmatch).toSuccinctDS

/-- **Live Bridge (`Dynamic -> MNSW98AsymmetricCommCore.AsymDetProto`):**
Static snapshot projection of `ds` into a `2 * t`-round `MNSW98AsymmetricCommCore.AsymDetProto`. -/
theorem setSnapshotToMNSW98 {n w s t a : ℕ} {D Q : Type} (hs : s ≤ 2 ^ a)
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w)
    (setupOps : D → List (SetOp n))
    (queryMap : Q → PNP.LPPPYZ24NonAdaptiveDictAndHashCore.NonAdaptQuery s (Fin (2 ^ w)) (Option (Fin n)) t)
    (target : D → Q → Option (Fin n))
    (hmatch : ∀ d q,
      (queryMap q).eval (fun j : Fin s => (runOps ds (setupOps d) ds.initMem).2 j.val) =
        target d q) :
    ∃ P : PNP.MNSW98AsymmetricCommCore.AsymDetProto Q D (Option (Fin n)) a w (2 * t) .alice,
      P.ComputesFn (fun q d => target d q) :=
  (setSnapshotToLPPPYZ24 ds setupOps queryMap target hmatch).to_asymComm_det hs

/-- **Live Bridge (`Dynamic -> LPPPYZ24NonAdaptiveCellProbeLB` `BMRS02`):**
A `1`-bit dynamic set-maintenance snapshot whose non-adaptive predecessor queries distinguish
membership `x ∈ S` on `BoundedSubset u m` inherits the unconditional `BMRS02` support bound
`u * (m - t) ^ t ≤ (m - 1) * s ^ t` (`nonAdaptMem_bmrs_support_lb`). -/
theorem setSnapshot_bmrs_support_lb {u m s t : ℕ}
    (ds : CellProbeDS (SetOp u) (Option (Fin u)) 1)
    (setupOps : PNP.BMRS02BitprobeMembershipCore.BoundedSubset u m → List (SetOp u))
    (queryMap : Fin u →
      PNP.LPPPYZ24NonAdaptiveDictAndHashCore.NonAdaptQuery s (Fin 2) (Option (Fin u)) t)
    (hmatch : ∀ (S : PNP.BMRS02BitprobeMembershipCore.BoundedSubset u m) (x : Fin u),
      ((queryMap x).eval (fun j : Fin s => (runOps ds (setupOps S) ds.initMem).2 j.val) =
        some x) ↔ x ∈ S.val)
    (htm : t < m) (hmu : m ≤ u) :
    u * (m - t) ^ t ≤ (m - 1) * s ^ t := by
  let bds : PNP.LPPPYZ24NonAdaptiveDictAndHashCore.NonAdaptCellProbeDS
      (PNP.BMRS02BitprobeMembershipCore.BoundedSubset u m) (Fin u) Bool s Bool t
      (fun S x => decide (x ∈ S.val)) :=
    { encode S j := ((runOps ds (setupOps S) ds.initMem).2 j.val).val == 1
      query x :=
        { probes := (queryMap x).probes
          evalFn := fun vals =>
            decide ((queryMap x).evalFn (fun i => if vals i then ⟨1, by decide⟩ else ⟨0, by decide⟩) =
              some x) }
      correct S x := by
        have hvec : (fun i : Fin t =>
            if ((runOps ds (setupOps S) ds.initMem).2 ((queryMap x).probes i).val).val == 1
            then (⟨1, by decide⟩ : Fin 2) else ⟨0, by decide⟩) =
            (fun i => (runOps ds (setupOps S) ds.initMem).2 ((queryMap x).probes i).val) := by
          funext i
          rcases ((runOps ds (setupOps S) ds.initMem).2 ((queryMap x).probes i).val) with ⟨v, hv⟩
          have hv01 : v = 0 ∨ v = 1 := by omega
          rcases hv01 with rfl | rfl <;> rfl
        have hm := hmatch S x
        simp only [PNP.LPPPYZ24NonAdaptiveDictAndHashCore.NonAdaptQuery.eval] at hm
        change decide ((queryMap x).evalFn (fun i =>
          if ((runOps ds (setupOps S) ds.initMem).2 ((queryMap x).probes i).val).val == 1
          then ⟨1, by decide⟩ else ⟨0, by decide⟩) = some x) = decide (x ∈ S.val)
        rw [hvec]
        exact decide_eq_decide.mpr hm }
  exact PNP.LPPPYZ24NonAdaptiveCellProbeLB.nonAdaptMem_bmrs_support_lb bds htm hmu

end NonAdaptModelAndEmbeddings

/-! ## Section 3: NR18 Section 3 Non-Adaptive Lower Bounds -/

section Section3NonAdaptLBs

/-- **Information-Theoretic Encoding Bound:**
If there is an injective map from `Finset (Fin m)` into core snapshots `C → Fin (2 ^ w)`, then
`m ≤ w * C.card`. -/
theorem card_subset_inj_encode {m w : ℕ} (C : Finset ℕ)
    (enc : Finset (Fin m) → (↥C → Fin (2 ^ w))) (henc : Function.Injective enc) :
    m ≤ w * C.card := by
  have hcard_le : Fintype.card (Finset (Fin m)) ≤ Fintype.card (↥C → Fin (2 ^ w)) :=
    Fintype.card_le_of_injective enc henc
  have hlhs : Fintype.card (Finset (Fin m)) = 2 ^ m := by
    rw [Fintype.card_finset, Fintype.card_fin]
  have hrhs : Fintype.card (↥C → Fin (2 ^ w)) = 2 ^ (w * C.card) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul]
  rw [hlhs, hrhs] at hcard_le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard_le

/-- Helper extracting an injective map from `Finset (Fin m)` to core snapshots given a decoder
recovering `S : Finset (Fin m)` from `C → Fin (2 ^ w)`. -/
theorem card_subset_of_decoder {m w : ℕ} (C : Finset ℕ)
    (enc : Finset (Fin m) → (↥C → Fin (2 ^ w)))
    (dec : (↥C → Fin (2 ^ w)) → Finset (Fin m))
    (hdec : ∀ S, dec (enc S) = S) :
    m ≤ w * C.card := by
  refine card_subset_inj_encode C enc ?_
  intro S₁ S₂ heq
  have h := congrArg dec heq
  rwa [hdec S₁, hdec S₂] at h

/-- **Helper (`runOps_deleteListOps_preserves_outside`):**
Executing deletions on elements whose accessed cells do not intersect `T \ C` preserves memory on `T \ C`. -/
theorem runOps_deleteListOps_preserves_outside {n w : ℕ}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w)
    (X_del : Fin n → Finset ℕ) (hdel : ∀ y, TreeAccessesOnly (X_del y) (ds.prog (.delete y)))
    (ys : List (Fin n)) (T C : Finset ℕ)
    (hdisj : ∀ y ∈ ys, ∀ a ∈ T, a ∉ C → a ∉ X_del y) (m : Mem w) :
    ∀ a ∈ T, a ∉ C → (runOps ds (deleteListOps ys) m).2 a = m a := by
  induction ys generalizing m with
  | nil =>
      intro a _ _
      rfl
  | cons y rest ih =>
      intro a haT haC
      simp only [deleteListOps, List.map_cons, runOps]
      have hrest : ∀ y' ∈ rest, ∀ b ∈ T, b ∉ C → b ∉ X_del y' :=
        fun y' hy' b hbT hbC => hdisj y' (List.mem_cons_of_mem _ hy') b hbT hbC
      change (runOps ds (deleteListOps rest) (evalTree (ds.prog (.delete y)) m).2).2 a = m a
      rw [ih hrest _ a haT haC]
      exact (evalTree_agree_of_subset (hdel y) Finset.Subset.rfl (fun _ _ => rfl)).2.2.1 a
        (hdisj y List.mem_cons_self a haT haC)

/-- **Helper (`findIndexOfPetal`):** Given injective `petals : Fin p → Fin n`, recovering `r` from
`petals r`. -/
def findPetalIndex {n p : ℕ} (petals : Fin p → Fin n) (x : Fin n) : Option (Fin p) :=
  (List.finRange p).find? fun r => decide (petals r = x)

/-- Helper: `findPetalIndex` returns `some r` on `petals r` cleanly via `List.find?_some`. -/
theorem findPetalIndex_eq_some_iff {n p : ℕ} {petals : Fin p → Fin n}
    (hinj : Function.Injective petals) (r : Fin p) :
    findPetalIndex petals (petals r) = some r := by
  unfold findPetalIndex
  cases h : (List.finRange p).find? fun r' => decide (petals r' = petals r) with
  | none =>
      exfalso
      have hmem : r ∈ List.finRange p := List.mem_finRange r
      have hff := List.find?_eq_none.mp h r hmem
      simp at hff
  | some r' =>
      congr 1
      have hsat : decide (petals r' = petals r) = true :=
        List.find?_some (p := fun r' => decide (petals r' = petals r)) h
      exact hinj (of_decide_eq_true hsat)

/-- Recursive minimum-then-delete decoding loop used in `Claim 10` (`Theorem 1`). -/
def minDelDecodeLoop {n w p : ℕ} (ds : CellProbeDS (SetOp n) (Option (Fin n)) w)
    (petals : Fin p → Fin n) : ℕ → Mem w → Finset (Fin p) → Finset (Fin p)
  | 0, _, acc => acc
  | k + 1, m, acc =>
      let res := evalTree (ds.prog .min) m
      match res.1 with
      | none => acc
      | some x =>
          match findPetalIndex petals x with
          | none => acc
          | some r =>
              let m' := (evalTree (ds.prog (.delete (petals r))) res.2).2
              minDelDecodeLoop ds petals k m' (insert r acc)

/-- **NR18 Claim 10 (Min + Delete Flower Bound):**
Let `ds` be a correct set-maintenance data structure with non-adaptive deletions (`X_del i`, size
`≤ t_del`) and non-adaptive minimum query (`X_min`, size `≤ t_min`). If `X i := X_del i ∪ X_min`
contains a `(t_del + t_min)`-flower with `p ≥ 2` petals, then `p ≤ w * (t_del + t_min)`. -/
theorem nr18_claim10_min_del_flower_bound {n w t_del t_min p : ℕ}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (hcorr : CorrectSetDS ds)
    (X_del : Fin n → Finset ℕ)
    (hdel : ∀ i, (X_del i).card ≤ t_del ∧ TreeAccessesOnly (X_del i) (ds.prog (.delete i)))
    (X_min : Finset ℕ) (hmin : X_min.card ≤ t_min ∧ TreeAccessesOnly X_min (ds.prog .min))
    (hp : 2 ≤ p)
    (hflower : IsFlower (fun i => X_del i ∪ X_min) (t_del + t_min) p) :
    p ≤ w * (t_del + t_min) := by
  rcases hflower with ⟨idx, C, hmono, hcore_card, _, hinter⟩
  let petals : Fin p → Fin n := idx
  have hinj : Function.Injective petals := hmono.injective
  let allOps : List (SetOp n) := insertListOps (List.ofFn petals)
  let m_ins : Mem w := (runOps ds allOps ds.initMem).2
  have hmin_sub_C : X_min ⊆ C := by
    have hne : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, by omega⟩ := by
      intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
    have h01 := hinter ⟨0, by omega⟩ ⟨1, by omega⟩ hne
    intro a ha
    exact h01 (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ha, Finset.mem_union_right _ ha⟩)
  let opsFor : Finset (Fin p) → List (SetOp n) := fun S =>
    allOps ++ deleteListOps ((Finset.univ \ S).toList.map petals)
  let memAfter : Finset (Fin p) → Mem w := fun S =>
    (runOps ds (opsFor S) ds.initMem).2
  have hsetAfter : ∀ S : Finset (Fin p),
      (runSetOps ∅ (opsFor S)).1 = S.image petals := by
    intro S
    dsimp only [opsFor]
    rw [runSetOps_append]
    dsimp only [allOps]
    rw [runSetOps_insertListOps, Finset.empty_union, runSetOps_deleteListOps]
    ext x
    simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_map, List.mem_ofFn,
      Finset.mem_toList, Finset.mem_image]
    constructor
    · rintro ⟨⟨r, rfl⟩, hnot⟩
      refine ⟨r, ?_, rfl⟩
      by_contra hrS
      exact hnot ⟨r, ⟨Finset.mem_univ _, hrS⟩, rfl⟩
    · rintro ⟨r, hrS, rfl⟩
      refine ⟨⟨r, rfl⟩, ?_⟩
      rintro ⟨r', hr', heq⟩
      rw [hinj heq] at hr'
      exact hr'.2 hrS
  have hmem_pres : ∀ (S : Finset (Fin p)) (r : Fin p), r ∈ S →
      ∀ a ∈ X_del (petals r) ∪ X_min, a ∉ C → memAfter S a = m_ins a := by
    intro S r hrS a haT haC
    change (runOps ds (allOps ++ deleteListOps ((Finset.univ \ S).toList.map petals)) ds.initMem).2 a =
      m_ins a
    rw [runOps_append]
    dsimp only
    refine runOps_deleteListOps_preserves_outside ds X_del (fun y => (hdel y).2)
      ((Finset.univ \ S).toList.map petals) (X_del (petals r) ∪ X_min) C ?_ m_ins a haT haC
    intro y hy b hbT hbC
    rcases List.mem_map.mp hy with ⟨r', hr'mem, rfl⟩
    have hr'S : r' ∈ Finset.univ \ S := by simpa using hr'mem
    have hne : r' ≠ r := fun heq => (Finset.mem_sdiff.mp hr'S).2 (heq ▸ hrS)
    have hinter_rr' := hinter r' r hne
    intro hbX
    exact hbC (hinter_rr' (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hbX, hbT⟩))
  have hloop_inv : ∀ (k : ℕ) (S_rem acc : Finset (Fin p)) (ops_real : List (SetOp n))
      (m_sim : Mem w),
      S_rem.card ≤ k →
      (runSetOps ∅ ops_real).1 = S_rem.image petals →
      (∀ a ∈ C, m_sim a = (runOps ds ops_real ds.initMem).2 a) →
      (∀ r ∈ S_rem, ∀ a ∈ X_del (petals r) ∪ X_min, a ∉ C →
        m_sim a = (runOps ds ops_real ds.initMem).2 a) →
      minDelDecodeLoop ds petals k m_sim acc = acc ∪ S_rem := by
    intro k
    induction k with
    | zero =>
        intro S_rem acc ops_real m_sim hle _ _ _
        have hS0 : S_rem = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
        subst hS0
        simp [minDelDecodeLoop]
    | succ k ih =>
        intro S_rem acc ops_real m_sim hle hset hC hPet
        let m_real := (runOps ds ops_real ds.initMem).2
        have hagree_min : ∀ a ∈ C, m_sim a = m_real a := hC
        obtain ⟨hmin_ans, hmin_C, hmin_out_sim, hmin_out_real⟩ :=
          evalTree_agree_of_subset hmin.2 hmin_sub_C hagree_min
        have hmin_eval := hcorr.eval_after ops_real .min
        rw [hset] at hmin_eval
        change (evalTree (ds.prog .min) m_real).1 = setMin (S_rem.image petals) at hmin_eval
        by_cases hSne : S_rem.Nonempty
        · have him_ne : (S_rem.image petals).Nonempty := hSne.image petals
          have hmin_some : ∃ x, setMin (S_rem.image petals) = some x ∧ x ∈ S_rem.image petals := by
            refine ⟨(S_rem.image petals).min' him_ne, ?_, Finset.min'_mem _ him_ne⟩
            simp [setMin, him_ne]
          rcases hmin_some with ⟨x, hx_eq, hx_mem⟩
          rcases Finset.mem_image.mp hx_mem with ⟨r, hrS, rfl⟩
          have hsim_res : (evalTree (ds.prog .min) m_sim).1 = some (petals r) :=
            hmin_ans.trans (hmin_eval.trans hx_eq)
          have hfind : findPetalIndex petals (petals r) = some r :=
            findPetalIndex_eq_some_iff hinj r
          let m1_sim := (evalTree (ds.prog .min) m_sim).2
          let m1_real := (evalTree (ds.prog .min) m_real).2
          let ops1_real := ops_real ++ [.min, .delete (petals r)]
          have hm1_real_eq : (runOps ds (ops_real ++ [.min]) ds.initMem).2 = m1_real := by
            rw [runOps_append]; rfl
          have hm2_real_eq : (runOps ds ops1_real ds.initMem).2 =
              (evalTree (ds.prog (.delete (petals r))) m1_real).2 := by
            dsimp only [ops1_real]
            rw [runOps_append]
            rfl
          let Mr : Finset ℕ := C ∪ (X_del (petals r) ∪ X_min)
          have hagree_Mr : ∀ a ∈ Mr, m1_sim a = m1_real a := by
            intro a haMr
            rcases Finset.mem_union.mp haMr with haC | haT
            · exact hmin_C a haC
            · by_cases hC_mem : a ∈ C
              · exact hmin_C a hC_mem
              · have ha_not_min : a ∉ X_min := fun h => hC_mem (hmin_sub_C h)
                dsimp only [m1_sim, m1_real]
                rw [hmin_out_sim a ha_not_min, hmin_out_real a ha_not_min]
                exact hPet r hrS a haT hC_mem
          have hdel_sub_Mr : X_del (petals r) ⊆ Mr :=
            Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
          obtain ⟨_, hdel_Mr, hdel_out_sim, hdel_out_real⟩ :=
            evalTree_agree_of_subset (hdel (petals r)).2 hdel_sub_Mr hagree_Mr
          have hset_next : (runSetOps ∅ ops1_real).1 = (S_rem.erase r).image petals := by
            change (runSetOps ∅ (ops_real ++ [.min, .delete (petals r)])).1 = _
            rw [runSetOps_append]
            dsimp only [runSetOps, evalSetOp]
            rw [hset]
            ext z
            simp only [Finset.mem_erase, Finset.mem_image]
            constructor
            · rintro ⟨hzne, r', hr'S, rfl⟩
              refine ⟨r', ⟨fun heq => hzne (congrArg petals heq), hr'S⟩, rfl⟩
            · rintro ⟨r', ⟨hr'ne, hr'S⟩, rfl⟩
              exact ⟨fun heq => hr'ne (hinj heq), r', hr'S, rfl⟩
          have hC_next : ∀ a ∈ C,
              (evalTree (ds.prog (.delete (petals r))) m1_sim).2 a =
                (runOps ds ops1_real ds.initMem).2 a := by
            intro a haC
            rw [hm2_real_eq]
            exact hdel_Mr a (Finset.mem_union_left _ haC)
          have hPet_next : ∀ r' ∈ S_rem.erase r, ∀ a ∈ X_del (petals r') ∪ X_min, a ∉ C →
              (evalTree (ds.prog (.delete (petals r))) m1_sim).2 a =
                (runOps ds ops1_real ds.initMem).2 a := by
            intro r' hr' a haT haC
            have hr'_ne : r' ≠ r := (Finset.mem_erase.mp hr').1
            have ha_not_del : a ∉ X_del (petals r) := by
              intro haX
              exact haC ((hinter r' r hr'_ne) (Finset.mem_inter.mpr ⟨haT, Finset.mem_union_left _ haX⟩))
            have ha_not_min : a ∉ X_min := fun h => haC (hmin_sub_C h)
            dsimp only [m1_sim, m1_real] at hdel_out_sim hdel_out_real
            rw [hm2_real_eq]
            dsimp only [m1_real]
            rw [hdel_out_sim a ha_not_del, hdel_out_real a ha_not_del,
              hmin_out_sim a ha_not_min, hmin_out_real a ha_not_min]
            exact hPet r' (Finset.mem_erase.mp hr').2 a haT haC
          have hcard_next : (S_rem.erase r).card ≤ k := by
            rw [Finset.card_erase_of_mem hrS]
            omega
          have hstep : minDelDecodeLoop ds petals (k + 1) m_sim acc =
              minDelDecodeLoop ds petals k (evalTree (ds.prog (.delete (petals r))) m1_sim).2
                (insert r acc) := by
            simp only [minDelDecodeLoop, hsim_res, hfind]
            rfl
          rw [hstep, ih (S_rem.erase r) (insert r acc) ops1_real
            (evalTree (ds.prog (.delete (petals r))) m1_sim).2 hcard_next hset_next hC_next hPet_next]
          ext u
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hur : u = r
          · subst hur; simp [hrS]
          · simp [hur]
        · have hS0 : S_rem = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
          subst hS0
          have hmin_none : (evalTree (ds.prog .min) m_sim).1 = none := by
            have h0 : setMin ((∅ : Finset (Fin p)).image petals) = none := by
              simp [setMin_eq_none_iff]
            exact hmin_ans.trans (hmin_eval.trans h0)
          dsimp only [minDelDecodeLoop]
          rw [hmin_none]
          simp
  let enc : Finset (Fin p) → (↥C → Fin (2 ^ w)) := fun S c => memAfter S c.1
  let dec : (↥C → Fin (2 ^ w)) → Finset (Fin p) := fun core =>
    let m0 : Mem w := fun a => if h : a ∈ C then core ⟨a, h⟩ else m_ins a
    minDelDecodeLoop ds petals p m0 ∅
  have hdec : ∀ S, dec (enc S) = S := by
    intro S
    let m0 : Mem w := fun a => if h : a ∈ C then enc S ⟨a, h⟩ else m_ins a
    have hcardS : S.card ≤ p := by simpa using Finset.card_le_univ S
    have hC0 : ∀ a ∈ C, m0 a = memAfter S a := by
      intro a ha
      simp [m0, ha, enc]
    have hPet0 : ∀ r ∈ S, ∀ a ∈ X_del (petals r) ∪ X_min, a ∉ C → m0 a = memAfter S a := by
      intro r hrS a haT haC
      have hm0a : m0 a = m_ins a := by simp [m0, haC]
      rw [hm0a, (hmem_pres S r hrS a haT haC)]
    have hres := hloop_inv p S ∅ (opsFor S) m0 hcardS (hsetAfter S) hC0 hPet0
    simpa [dec, Finset.empty_union] using hres
  have hm_le := card_subset_of_decoder C enc dec hdec
  exact le_trans hm_le (Nat.mul_le_mul_left w hcore_card)

/-- **NR18 Theorem 1 (Polynomial Core Form, Non-Adaptive Min + Delete):**
If `CorrectSetDS ds` holds with non-adaptive deletions (`≤ t_del`) and minimum (`≤ t_min`), and
`2 ≤ n`, then `1 ≤ w`, `1 ≤ max t_del t_min`, and `n ≤ (2 * w * max t_del t_min) ^ (2 * max t_del t_min + 1)`. -/
theorem nr18_theorem1_nonadapt_min_del_poly_lb {n w t_del t_min : ℕ}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (hcorr : CorrectSetDS ds)
    (hdel : NonAdaptDeletes ds t_del) (hmin : NonAdaptMin ds t_min) (hn : 2 ≤ n) :
    1 ≤ w ∧ 1 ≤ max t_del t_min ∧
      n ≤ (2 * w * max t_del t_min) ^ (2 * max t_del t_min + 1) := by
  have hw1 : 1 ≤ w := hcorr.one_le_word_of_two_le hn
  rcases hdel with ⟨X_del, hX_del⟩
  rcases hmin with ⟨X_min, hX_min⟩
  let X : Fin n → Finset ℕ := fun i => X_del i ∪ X_min
  have hX_card : ∀ i, (X i).card ≤ t_del + t_min := fun i =>
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add (hX_del i).1 hX_min.1)
  have hwt_pos : 1 ≤ w * (t_del + t_min) := by
    by_contra h0
    have hwt0 : w * (t_del + t_min) = 0 := by omega
    have hn_gt : (2 - 1) ^ (t_del + t_min + 1) < n := by
      simpa using (by omega : 1 < n)
    have hfl := nr18_lemma9_flower_lemma (t_del + t_min) 2 n X hX_card hn_gt
    have hbound := nr18_claim10_min_del_flower_bound ds hcorr X_del hX_del X_min hX_min
      le_rfl hfl
    omega
  have ht_sum_pos : 1 ≤ t_del + t_min := by
    by_contra h0
    have : t_del + t_min = 0 := by omega
    rw [this, mul_zero] at hwt_pos
    omega
  have htmax_pos : 1 ≤ max t_del t_min := by omega
  have hn_le_sum : n ≤ (w * (t_del + t_min)) ^ (t_del + t_min + 1) := by
    by_contra hgt
    have hn_gt : ((w * (t_del + t_min) + 1) - 1) ^ (t_del + t_min + 1) < n := by
      simpa using Nat.lt_of_not_ge hgt
    have hp2 : 2 ≤ w * (t_del + t_min) + 1 := by omega
    have hfl := nr18_lemma9_flower_lemma (t_del + t_min) (w * (t_del + t_min) + 1) n X hX_card hn_gt
    have hbound := nr18_claim10_min_del_flower_bound ds hcorr X_del hX_del X_min hX_min hp2 hfl
    omega
  have hbase_le : w * (t_del + t_min) ≤ 2 * w * max t_del t_min := by
    have : t_del + t_min ≤ 2 * max t_del t_min := by omega
    nlinarith
  have hexp_le : t_del + t_min + 1 ≤ 2 * max t_del t_min + 1 := by omega
  have hn_le_max : n ≤ (2 * w * max t_del t_min) ^ (2 * max t_del t_min + 1) := by
    calc
      n ≤ (w * (t_del + t_min)) ^ (t_del + t_min + 1) := hn_le_sum
      _ ≤ (2 * w * max t_del t_min) ^ (t_del + t_min + 1) :=
          Nat.pow_le_pow_left hbase_le _
      _ ≤ (2 * w * max t_del t_min) ^ (2 * max t_del t_min + 1) :=
          Nat.pow_le_pow_right (by nlinarith) hexp_le
  exact ⟨hw1, htmax_pos, hn_le_max⟩

/-- Shared `Proposition 6` conversion helper for `Theorems 1, 11, 13`:
if `n ≤ ((2 * t + 1) * (K * w)) ^ (2 * t + 1)` with `K ≥ 2`, `w ≥ 1`, `t ≥ 1`, `n ≥ 4`, then
`log2 n / (3 * (log2 (log2 n) + log2 (K * w))) ≤ t`. -/
theorem nr18_flower_poly_to_log_lb {n w t K : ℕ}
    (hn : 4 ≤ n) (hw : 1 ≤ w) (ht : 1 ≤ t) (hK : 2 ≤ K)
    (hpoly : n ≤ ((2 * t + 1) * (K * w)) ^ (2 * t + 1)) :
    log2 (n : ℝ) / (3 * (log2 (log2 (n : ℝ)) + log2 ((K * w : ℕ) : ℝ))) ≤ (t : ℝ) := by
  have ha1 : (1 : ℝ) < (2 * t + 1 : ℕ) := by
    exact_mod_cast (by omega : 1 < 2 * t + 1)
  have hb1 : (1 : ℝ) < ((K * w : ℕ) : ℝ) := by
    have hkw : 1 < K * w := by nlinarith
    exact_mod_cast hkw
  have hc1 : (1 : ℝ) < log2 (n : ℝ) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog4 : log2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, log2_two_zpow]
      norm_num
    have := log2_le_log2 (by norm_num) h4
    linarith
  have hbc2 : (2 : ℝ) ≤ ((K * w : ℕ) : ℝ) * log2 (n : ℝ) := by
    have hkw : (2 : ℝ) ≤ ((K * w : ℕ) : ℝ) := by
      have : 2 ≤ K * w := by nlinarith
      exact_mod_cast this
    nlinarith
  have hineq : log2 (n : ℝ) ≤ ((2 * t + 1 : ℕ) : ℝ) * log2 (((2 * t + 1 : ℕ) : ℝ) * ((K * w : ℕ) : ℝ)) := by
    have hreal : (n : ℝ) ≤ (((2 * t + 1 : ℕ) : ℝ) * ((K * w : ℕ) : ℝ)) ^ (2 * t + 1) := by
      exact_mod_cast hpoly
    have hpos_n : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hlog := log2_le_log2 hpos_n hreal
    rwa [log2_pow] at hlog
  have hprop := nr18_prop6_log_inversion ha1 hb1 hc1 hbc2 hineq
  have h3t : ((2 * t + 1 : ℕ) : ℝ) ≤ 3 * (t : ℝ) := by
    have hnat : 2 * t + 1 ≤ 3 * t := by omega
    exact_mod_cast hnat
  have hden_pos : 0 < log2 (log2 (n : ℝ)) + log2 ((K * w : ℕ) : ℝ) := by
    have hlog_kw : 0 ≤ log2 ((K * w : ℕ) : ℝ) := by
      have h1kw : (1 : ℝ) ≤ ((K * w : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith : 1 ≤ K * w)
      exact log2_nonneg h1kw
    have hlog_c : 0 < log2 (log2 (n : ℝ)) := by
      unfold log2; exact div_pos (Real.log_pos hc1) log_two_pos
    linarith
  calc
    log2 (n : ℝ) / (3 * (log2 (log2 (n : ℝ)) + log2 ((K * w : ℕ) : ℝ)))
        = (log2 (n : ℝ) / (log2 (log2 (n : ℝ)) + log2 ((K * w : ℕ) : ℝ))) / 3 := by
            field_simp [ne_of_gt hden_pos]
    _ ≤ ((2 * t + 1 : ℕ) : ℝ) / 3 := div_le_div_of_nonneg_right hprop (by norm_num)
    _ ≤ (3 * (t : ℝ)) / 3 := div_le_div_of_nonneg_right h3t (by norm_num)
    _ = (t : ℝ) := by ring

/-- **NR18 Theorem 1 (Non-Adaptive Min + Delete Lower Bound):**
For every correct dynamic set data structure over `Fin n` (`n ≥ 4`) with non-adaptive deletions
in time `t_del` and non-adaptive minimum queries in time `t_min`,
`max t_del t_min ≥ (1/3) * log₂ n / (log₂ (log₂ n) + log₂ (2 * w))`. -/
theorem nr18_theorem1_nonadapt_min_del_lb {n w t_del t_min : ℕ}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (hcorr : CorrectSetDS ds)
    (hdel : NonAdaptDeletes ds t_del) (hmin : NonAdaptMin ds t_min) (hn : 4 ≤ n) :
    log2 (n : ℝ) / (3 * (log2 (log2 (n : ℝ)) + log2 ((2 * w : ℕ) : ℝ))) ≤
      ((max t_del t_min : ℕ) : ℝ) := by
  obtain ⟨hw1, ht1, hpoly⟩ := nr18_theorem1_nonadapt_min_del_poly_lb ds hcorr hdel hmin (by omega)
  have hpoly' : n ≤ ((2 * max t_del t_min + 1) * (2 * w)) ^ (2 * max t_del t_min + 1) := by
    have hbase : 2 * w * max t_del t_min ≤ (2 * max t_del t_min + 1) * (2 * w) := by
      calc
        2 * w * max t_del t_min = (2 * max t_del t_min) * w := by ring
        _ ≤ (2 * max t_del t_min + 1) * (2 * w) := Nat.mul_le_mul (by omega) (by omega)
    exact le_trans hpoly (Nat.pow_le_pow_left hbase _)
  exact nr18_flower_poly_to_log_lb hn hw1 ht1 le_rfl hpoly'

/-- Recursive median-sweep decoding helper for `Claim 12` (`Theorem 11`). -/
def sweepMedianOps {n : ℕ} (elts : List (Fin n)) : List (SetOp n) :=
  .median :: (elts.flatMap fun x => [.insert x, .median])

/-- Every `2 * k`-th answer returned by `runSetOps U (sweepMedianOps elts)` (`k ≤ elts.length`) is
`setMedian (U ∪ (elts.take k).toFinset)`. -/
theorem runSetOps_sweepMedianOps_get_even {n : ℕ} (elts : List (Fin n)) :
    ∀ (U : Finset (Fin n)) (k : ℕ), k ≤ elts.length →
      (runSetOps U (sweepMedianOps elts)).2[2 * k]? =
        some (setMedian (U ∪ (elts.take k).toFinset)) := by
  induction elts with
  | nil =>
      intro U k hk
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      simp [sweepMedianOps, runSetOps, evalSetOp]
  | cons b rest ih =>
      intro U k hk
      cases k with
      | zero =>
          simp [sweepMedianOps, runSetOps, evalSetOp]
      | succ k' =>
          have hk' : k' ≤ rest.length := by simpa using Nat.le_of_succ_le_succ hk
          have ih_rest := ih (insert b U) k' hk'
          have hstep : (runSetOps U (sweepMedianOps (b :: rest))).2 =
              setMedian U :: none :: (runSetOps (insert b U) (sweepMedianOps rest)).2 := by
            simp only [sweepMedianOps, List.flatMap_cons, List.cons_append, runSetOps, evalSetOp]
            rfl
          rw [hstep, show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega]
          simp only [List.getElem?_cons_succ, ih_rest, List.take_succ_cons, List.toFinset_cons]
          congr 2
          ext x
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto

/-- Any `some e` answer appearing anywhere in `runSetOps U (sweepMedianOps elts).2` comes from
`setMedian (U ∪ (elts.take k).toFinset) = some e` for some `k ≤ elts.length`. -/
theorem runSetOps_sweepMedianOps_mem_some {n : ℕ} (elts : List (Fin n)) :
    ∀ (U : Finset (Fin n)) (e : Fin n),
      some e ∈ (runSetOps U (sweepMedianOps elts)).2 →
        ∃ k ≤ elts.length, setMedian (U ∪ (elts.take k).toFinset) = some e := by
  induction elts with
  | nil =>
      intro U e he
      simp only [sweepMedianOps, List.flatMap_nil, runSetOps, evalSetOp, List.mem_cons,
        List.not_mem_nil, or_false] at he
      exact ⟨0, le_rfl, by simpa using he.symm⟩
  | cons b rest ih =>
      intro U e he
      have hstep : (runSetOps U (sweepMedianOps (b :: rest))).2 =
          setMedian U :: none :: (runSetOps (insert b U) (sweepMedianOps rest)).2 := by
        simp only [sweepMedianOps, List.flatMap_cons, List.cons_append, runSetOps, evalSetOp]
        rfl
      rw [hstep] at he
      rcases List.mem_cons.mp he with h0 | h1
      · exact ⟨0, Nat.zero_le _, by simpa using h0.symm⟩
      · rcases List.mem_cons.mp h1 with hnone | htail
        · exact absurd hnone (by simp)
        · obtain ⟨k', hk', heq⟩ := ih (insert b U) e htail
          refine ⟨k' + 1, Nat.succ_le_succ hk', ?_⟩
          have hset : insert b U ∪ (List.take k' rest).toFinset =
              U ∪ (List.take (k' + 1) (b :: rest)).toFinset := by
            ext x
            simp only [List.take_succ_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
            tauto
          rwa [← hset]

/-- **NR18 Claim 12 (Insert + Median Flower Bound):**
Let `ds` be a correct set-maintenance data structure with non-adaptive insertions (`X_ins i`, size
`≤ t_ins`) and non-adaptive median query (`X_med`, size `≤ t_med`). If `X i := X_ins i ∪ X_med`
contains a `(t_ins + t_med)`-flower with `p` petals and `3 * m ≤ p` with `m ≥ 1` (hence `p ≥ 3 ≥ 2`),
then `m ≤ w * (t_ins + t_med)`. -/
theorem nr18_claim12_ins_med_flower_bound {n w t_ins t_med p m : ℕ}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (hcorr : CorrectSetDS ds)
    (X_ins : Fin n → Finset ℕ)
    (hins : ∀ i, (X_ins i).card ≤ t_ins ∧ TreeAccessesOnly (X_ins i) (ds.prog (.insert i)))
    (X_med : Finset ℕ) (hmed : X_med.card ≤ t_med ∧ TreeAccessesOnly X_med (ds.prog .median))
    (hm : 1 ≤ m) (h3mp : 3 * m ≤ p)
    (hflower : IsFlower (fun i => X_ins i ∪ X_med) (t_ins + t_med) p) :
    m ≤ w * (t_ins + t_med) := by
  rcases hflower with ⟨idx, C, hmono, hcore_card, _, hinter⟩
  let petals : Fin p → Fin n := idx
  have hp2 : 2 ≤ p := by omega
  have hmed_sub_C : X_med ⊆ C := by
    have hne : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, by omega⟩ := by
      intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
    intro a ha
    exact (hinter ⟨0, by omega⟩ ⟨1, by omega⟩ hne)
      (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ha, Finset.mem_union_right _ ha⟩)
  let L : Fin m → Fin n := fun r => petals ⟨r.val, by have := r.isLt; omega⟩
  let M : Fin m → Fin n := fun r => petals ⟨m + r.val, by have := r.isLt; omega⟩
  let H : Fin m → Fin n := fun r => petals ⟨2 * m + r.val, by have := r.isLt; omega⟩
  have hLM_lt : ∀ r₁ r₂ : Fin m, L r₁ < M r₂ := fun r₁ r₂ =>
    hmono (by have := r₁.isLt; simp [Fin.lt_def]; omega)
  have hMH_lt : ∀ r₁ r₂ : Fin m, M r₁ < H r₂ := fun r₁ r₂ =>
    hmono (by have := r₁.isLt; simp [Fin.lt_def]; omega)
  have hM_inj : Function.Injective M := fun r₁ r₂ heq => by
    have hval : m + r₁.val = m + r₂.val := congrArg Fin.val (hmono.injective heq)
    exact Fin.ext (by omega)
  let lowOps : List (SetOp n) := sweepMedianOps (List.ofFn L)
  let highOps : List (SetOp n) := sweepMedianOps (List.ofFn H)
  let dec : (↥C → Fin (2 ^ w)) → Finset (Fin m) := fun core =>
    let m0 : Mem w := fun a => if h : a ∈ C then core ⟨a, h⟩ else ds.initMem a
    let ansL := (runOps ds lowOps m0).1
    let ansH := (runOps ds highOps m0).1
    Finset.univ.filter fun r : Fin m => some (M r) ∈ ansL ∨ some (M r) ∈ ansH
  let opsFor : Finset (Fin m) → List (SetOp n) := fun S => insertListOps (S.toList.map M)
  let enc : Finset (Fin m) → (↥C → Fin (2 ^ w)) := fun S c =>
    (runOps ds (opsFor S) ds.initMem).2 c.1
  have hdec : ∀ S : Finset (Fin m), dec (enc S) = S := by
    intro S
    let m_real := (runOps ds (opsFor S) ds.initMem).2
    let m0 : Mem w := fun a => if h : a ∈ C then enc S ⟨a, h⟩ else ds.initMem a
    have hset_S : (runSetOps (∅ : Finset (Fin n)) (opsFor S)).1 = S.image M := by
      dsimp only [opsFor]
      rw [runSetOps_insertListOps, Finset.empty_union]
      ext x
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_toList, Finset.mem_image]
    have hmem_pres : ∀ (q : Fin p) (hq : ∀ r : Fin m, (⟨m + r.val, by have := r.isLt; omega⟩ : Fin p) ≠ q),
        ∀ a ∈ X_ins (petals q) ∪ X_med, a ∉ C → m_real a = ds.initMem a := by
      intro q hq a haT haC
      have hins_disj : ∀ y ∈ S.toList.map M, a ∉ X_ins y := by
        intro y hy haX
        rcases List.mem_map.mp hy with ⟨r, _, rfl⟩
        have hne : (⟨m + r.val, by have := r.isLt; omega⟩ : Fin p) ≠ q := hq r
        exact haC ((hinter ⟨m + r.val, by have := r.isLt; omega⟩ q hne)
          (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ haX, haT⟩))
      have hpres : ∀ (ys : List (Fin n)) (mem : Mem w),
          (∀ y ∈ ys, a ∉ X_ins y) → (runOps ds (insertListOps ys) mem).2 a = mem a := by
        intro ys mem hny
        induction ys generalizing mem with
        | nil => rfl
        | cons y rest ih =>
            simp only [insertListOps, List.map_cons, runOps]
            change (runOps ds (insertListOps rest) (evalTree (ds.prog (.insert y)) mem).2).2 a = mem a
            rw [ih _ fun z hz => hny z (List.mem_cons_of_mem _ hz)]
            exact (evalTree_agree_of_subset (hins y).2 Finset.Subset.rfl (fun _ _ => rfl)).2.2.1 a
              (hny y List.mem_cons_self)
      exact hpres (S.toList.map M) ds.initMem hins_disj
    let U_L : Finset ℕ := C ∪ Finset.univ.biUnion fun r : Fin m => X_ins (L r) ∪ X_med
    let U_H : Finset ℕ := C ∪ Finset.univ.biUnion fun r : Fin m => X_ins (H r) ∪ X_med
    have hL_agree : ∀ a ∈ U_L, m0 a = m_real a := by
      intro a ha
      rcases Finset.mem_union.mp ha with haC | haB
      · simp [m0, haC, enc, m_real]
      · by_cases haC : a ∈ C
        · simp [m0, haC, enc, m_real]
        · rcases Finset.mem_biUnion.mp haB with ⟨r, _, har⟩
          have hne : ∀ r' : Fin m,
              (⟨m + r'.val, by have := r'.isLt; omega⟩ : Fin p) ≠
                ⟨r.val, by have := r.isLt; omega⟩ := by
            intro r' h
            have hval : (m + r'.val : ℕ) = r.val := congrArg Fin.val h
            have := r.isLt
            omega
          have hm0a : m0 a = ds.initMem a := by simp [m0, haC]
          rw [hm0a, (hmem_pres ⟨r.val, by have := r.isLt; omega⟩ hne a har haC).symm]
    have hH_agree : ∀ a ∈ U_H, m0 a = m_real a := by
      intro a ha
      rcases Finset.mem_union.mp ha with haC | haB
      · simp [m0, haC, enc, m_real]
      · by_cases haC : a ∈ C
        · simp [m0, haC, enc, m_real]
        · rcases Finset.mem_biUnion.mp haB with ⟨r, _, har⟩
          have hne : ∀ r' : Fin m,
              (⟨m + r'.val, by have := r'.isLt; omega⟩ : Fin p) ≠
                ⟨2 * m + r.val, by have := r.isLt; omega⟩ := by
            intro r' h
            have hval : (m + r'.val : ℕ) = 2 * m + r.val := congrArg Fin.val h
            have := r'.isLt
            omega
          have hm0a : m0 a = ds.initMem a := by simp [m0, haC]
          rw [hm0a, (hmem_pres ⟨2 * m + r.val, by have := r.isLt; omega⟩ hne a har haC).symm]
    have hlow_ops : ∀ op ∈ lowOps, TreeAccessesOnly U_L (ds.prog op) := by
      intro op hop
      rcases List.mem_cons.mp hop with rfl | hop'
      · exact hmed.2.mono (Finset.Subset.trans hmed_sub_C Finset.subset_union_left)
      · rcases List.mem_flatMap.mp hop' with ⟨x, hx, hop''⟩
        rcases List.mem_ofFn.mp hx with ⟨r, rfl⟩
        rcases List.mem_cons.mp hop'' with rfl | hop'''
        · refine (hins (L r)).2.mono ?_
          intro a ha
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_union_left _ ha⟩)
        · have : op = .median := by simpa using hop'''
          subst this
          exact hmed.2.mono (Finset.Subset.trans hmed_sub_C Finset.subset_union_left)
    have hhigh_ops : ∀ op ∈ highOps, TreeAccessesOnly U_H (ds.prog op) := by
      intro op hop
      rcases List.mem_cons.mp hop with rfl | hop'
      · exact hmed.2.mono (Finset.Subset.trans hmed_sub_C Finset.subset_union_left)
      · rcases List.mem_flatMap.mp hop' with ⟨x, hx, hop''⟩
        rcases List.mem_ofFn.mp hx with ⟨r, rfl⟩
        rcases List.mem_cons.mp hop'' with rfl | hop'''
        · refine (hins (H r)).2.mono ?_
          intro a ha
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_union_left _ ha⟩)
        · have : op = .median := by simpa using hop'''
          subst this
          exact hmed.2.mono (Finset.Subset.trans hmed_sub_C Finset.subset_union_left)
    have hansL_eq : (runOps ds lowOps m0).1 = (runSetOps (S.image M) lowOps).2 := by
      have h1 := (runOps_agree_of_subset ds lowOps U_L U_L Finset.Subset.rfl hlow_ops hL_agree).1
      have hcorr_L := hcorr (opsFor S ++ lowOps)
      rw [runOps_append, runSetOps_append] at hcorr_L
      dsimp only at hcorr_L
      rw [hcorr (opsFor S), hset_S] at hcorr_L
      exact h1.trans (List.append_cancel_left hcorr_L)
    have hansH_eq : (runOps ds highOps m0).1 = (runSetOps (S.image M) highOps).2 := by
      have h1 := (runOps_agree_of_subset ds highOps U_H U_H Finset.Subset.rfl hhigh_ops hH_agree).1
      have hcorr_H := hcorr (opsFor S ++ highOps)
      rw [runOps_append, runSetOps_append] at hcorr_H
      dsimp only at hcorr_H
      rw [hcorr (opsFor S), hset_S] at hcorr_H
      exact h1.trans (List.append_cancel_left hcorr_H)
    ext r
    simp only [dec, Finset.mem_filter, Finset.mem_univ, true_and]
    change (some (M r) ∈ (runOps ds lowOps m0).1 ∨ some (M r) ∈ (runOps ds highOps m0).1) ↔ r ∈ S
    rw [hansL_eq, hansH_eq]
    constructor
    · rintro (hmemL | hmemH)
      · obtain ⟨k, _, hmed_eq⟩ := runSetOps_sweepMedianOps_mem_some (List.ofFn L) (S.image M) (M r) hmemL
        obtain ⟨hmem_u, _⟩ := (setMedian_eq_some_iff _ _).mp hmed_eq
        rcases Finset.mem_union.mp hmem_u with hS | hL
        · rcases Finset.mem_image.mp hS with ⟨r', hr'S, heq⟩
          rwa [← hM_inj heq]
        · exfalso
          have hL_in : M r ∈ List.ofFn L := List.mem_of_mem_take (List.mem_toFinset.mp hL)
          rcases List.mem_ofFn.mp hL_in with ⟨r', hr'eq⟩
          exact lt_irrefl (M r) (lt_of_eq_of_lt hr'eq.symm (hLM_lt r' r))
      · obtain ⟨k, _, hmed_eq⟩ := runSetOps_sweepMedianOps_mem_some (List.ofFn H) (S.image M) (M r) hmemH
        obtain ⟨hmem_u, _⟩ := (setMedian_eq_some_iff _ _).mp hmed_eq
        rcases Finset.mem_union.mp hmem_u with hS | hH
        · rcases Finset.mem_image.mp hS with ⟨r', hr'S, heq⟩
          rwa [← hM_inj heq]
        · exfalso
          have hH_in : M r ∈ List.ofFn H := List.mem_of_mem_take (List.mem_toFinset.mp hH)
          rcases List.mem_ofFn.mp hH_in with ⟨r', hr'eq⟩
          exact lt_irrefl (M r) (lt_of_lt_of_eq (hMH_lt r r') hr'eq)
    · intro hrS
      have hMr : M r ∈ S.image M := Finset.mem_image.mpr ⟨r, hrS, rfl⟩
      have hrank : rankIn (S.image M) (M r) < (S.image M).card := rankIn_lt_card _ hMr
      have hcard_le_m : (S.image M).card ≤ m := by
        calc
          (S.image M).card ≤ S.card := Finset.card_image_le
          _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ S
          _ = m := by simp
      by_cases hlow : 2 * rankIn (S.image M) (M r) < (S.image M).card
      · left
        let k := (S.image M).card - 1 - 2 * rankIn (S.image M) (M r)
        have hk_le : k ≤ (List.ofFn L).length := by
          rw [List.length_ofFn]; omega
        let Lk := ((List.ofFn L).take k).toFinset
        have hLk_card : Lk.card = k := by
          have hnd : ((List.ofFn L).take k).Nodup := by
            refine List.Nodup.sublist (List.take_sublist _ _) ?_
            rw [List.ofFn_eq_map]
            exact (List.nodup_finRange m).map (fun r₁ r₂ heq => by
              have hval : r₁.val = r₂.val := congrArg (Fin.val : Fin p → ℕ) (hmono.injective heq)
              exact Fin.ext hval)
          rw [List.toFinset_card_of_nodup hnd, List.length_take, List.length_ofFn]
          omega
        have hLS : ∀ x ∈ Lk, ∀ y ∈ S.image M, x < y := by
          intro x hx y hy
          have hxL : x ∈ List.ofFn L := List.mem_of_mem_take (List.mem_toFinset.mp hx)
          rcases List.mem_ofFn.mp hxL with ⟨r₁, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨r₂, _, rfl⟩
          exact hLM_lt r₁ r₂
        have hmed := setMedian_insert_low_recovers Lk (S.image M) hMr hLS hlow hLk_card
        have hget := runSetOps_sweepMedianOps_get_even (List.ofFn L) (S.image M) k hk_le
        rw [Finset.union_comm, hmed] at hget
        exact List.mem_of_getElem? hget
      · right
        let k := 2 * rankIn (S.image M) (M r) + 1 - (S.image M).card
        have hk_le : k ≤ (List.ofFn H).length := by
          rw [List.length_ofFn]; omega
        let Hk := ((List.ofFn H).take k).toFinset
        have hHk_card : Hk.card = k := by
          have hnd : ((List.ofFn H).take k).Nodup := by
            refine List.Nodup.sublist (List.take_sublist _ _) ?_
            rw [List.ofFn_eq_map]
            exact (List.nodup_finRange m).map (fun r₁ r₂ heq => by
              have hval : 2 * m + r₁.val = 2 * m + r₂.val := congrArg Fin.val (hmono.injective heq)
              exact Fin.ext (by omega))
          rw [List.toFinset_card_of_nodup hnd, List.length_take, List.length_ofFn]
          omega
        have hSH : ∀ y ∈ S.image M, ∀ z ∈ Hk, y < z := by
          intro y hy z hz
          have hzH : z ∈ List.ofFn H := List.mem_of_mem_take (List.mem_toFinset.mp hz)
          rcases Finset.mem_image.mp hy with ⟨r₁, _, rfl⟩
          rcases List.mem_ofFn.mp hzH with ⟨r₂, rfl⟩
          exact hMH_lt r₁ r₂
        have hmed := setMedian_insert_high_recovers (S.image M) Hk hMr hSH hlow hHk_card
        have hget := runSetOps_sweepMedianOps_get_even (List.ofFn H) (S.image M) k hk_le
        rw [hmed] at hget
        exact List.mem_of_getElem? hget
  have hm_le := card_subset_of_decoder C enc dec hdec
  exact le_trans hm_le (Nat.mul_le_mul_left w hcore_card)

/-- **NR18 Theorem 11 (Polynomial Core Form, Non-Adaptive Insert + Median):**
If `CorrectSetDS ds` holds with non-adaptive insertions (`≤ t_ins`) and median (`≤ t_med`), and
`4 ≤ n`, then `1 ≤ w`, `1 ≤ max t_ins t_med`, and
`n ≤ (3 * w * (2 * max t_ins t_med) + 2) ^ (2 * max t_ins t_med + 1)`. -/
theorem nr18_theorem11_nonadapt_ins_med_poly_lb {n w t_ins t_med : ℕ}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (hcorr : CorrectSetDS ds)
    (hins : NonAdaptInserts ds t_ins) (hmed : NonAdaptMedian ds t_med) (hn : 4 ≤ n) :
    1 ≤ w ∧ 1 ≤ max t_ins t_med ∧
      n ≤ (3 * w * (2 * max t_ins t_med) + 2) ^ (2 * max t_ins t_med + 1) := by
  have hw1 : 1 ≤ w := hcorr.one_le_word_of_two_le (by omega)
  rcases hins with ⟨X_ins, hX_ins⟩
  rcases hmed with ⟨X_med, hX_med⟩
  let X : Fin n → Finset ℕ := fun i => X_ins i ∪ X_med
  have hX_card : ∀ i, (X i).card ≤ t_ins + t_med := fun i =>
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add (hX_ins i).1 hX_med.1)
  have hwt_pos : 1 ≤ w * (t_ins + t_med) := by
    by_contra h0
    have hwt0 : w * (t_ins + t_med) = 0 := by omega
    have hn_gt : (3 - 1) ^ (t_ins + t_med + 1) < n := by
      have : t_ins + t_med = 0 := by
        by_contra ht
        have hpos : 1 ≤ w * (t_ins + t_med) := Nat.mul_pos hw1 (Nat.pos_of_ne_zero ht)
        omega
      rw [this]; simpa using (by omega : 2 < n)
    have hfl := nr18_lemma9_flower_lemma (t_ins + t_med) 3 n X hX_card hn_gt
    have hbound := nr18_claim12_ins_med_flower_bound ds hcorr X_ins hX_ins X_med hX_med
      le_rfl le_rfl hfl
    omega
  have htmax_pos : 1 ≤ max t_ins t_med := by
    by_contra h0
    have : t_ins + t_med = 0 := by omega
    rw [this, mul_zero] at hwt_pos
    omega
  let m := w * (t_ins + t_med) + 1
  have hm_pos : 1 ≤ m := by omega
  have hn_le_p : n ≤ (3 * m - 1) ^ (t_ins + t_med + 1) := by
    by_contra hgt
    have hn_gt : (3 * m - 1) ^ (t_ins + t_med + 1) < n := Nat.lt_of_not_ge hgt
    have hfl := nr18_lemma9_flower_lemma (t_ins + t_med) (3 * m) n X hX_card hn_gt
    have hbound := nr18_claim12_ins_med_flower_bound ds hcorr X_ins hX_ins X_med hX_med
      hm_pos le_rfl hfl
    dsimp only [m] at hbound
    omega
  have hbase_le : 3 * m - 1 ≤ 3 * w * (2 * max t_ins t_med) + 2 := by
    have hsum : t_ins + t_med ≤ 2 * max t_ins t_med := by omega
    have hmeq : 3 * m - 1 = 3 * (w * (t_ins + t_med)) + 2 := by dsimp only [m]; omega
    rw [hmeq]
    have : w * (t_ins + t_med) ≤ w * (2 * max t_ins t_med) := Nat.mul_le_mul_left w hsum
    linarith
  have hexp_le : t_ins + t_med + 1 ≤ 2 * max t_ins t_med + 1 := by omega
  have hn_le_max : n ≤ (3 * w * (2 * max t_ins t_med) + 2) ^ (2 * max t_ins t_med + 1) := by
    calc
      n ≤ (3 * m - 1) ^ (t_ins + t_med + 1) := hn_le_p
      _ ≤ (3 * w * (2 * max t_ins t_med) + 2) ^ (t_ins + t_med + 1) :=
          Nat.pow_le_pow_left hbase_le _
      _ ≤ (3 * w * (2 * max t_ins t_med) + 2) ^ (2 * max t_ins t_med + 1) :=
          Nat.pow_le_pow_right (by omega) hexp_le
  exact ⟨hw1, htmax_pos, hn_le_max⟩

/-- **NR18 Theorem 11 (Non-Adaptive Insert + Median Lower Bound):**
For every correct dynamic set data structure over `Fin n` (`n ≥ 4`) with non-adaptive insertions
in time `t_ins` and non-adaptive median queries in time `t_med`,
`max t_ins t_med ≥ (1/3) * log₂ n / (log₂ (log₂ n) + log₂ (4 * w))`. -/
theorem nr18_theorem11_nonadapt_ins_med_lb {n w t_ins t_med : ℕ}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (hcorr : CorrectSetDS ds)
    (hins : NonAdaptInserts ds t_ins) (hmed : NonAdaptMedian ds t_med) (hn : 4 ≤ n) :
    log2 (n : ℝ) / (3 * (log2 (log2 (n : ℝ)) + log2 ((4 * w : ℕ) : ℝ))) ≤
      ((max t_ins t_med : ℕ) : ℝ) := by
  obtain ⟨hw1, ht1, hpoly⟩ := nr18_theorem11_nonadapt_ins_med_poly_lb ds hcorr hins hmed hn
  have hpoly' : n ≤ ((2 * max t_ins t_med + 1) * (4 * w)) ^ (2 * max t_ins t_med + 1) := by
    have hbase : 3 * w * (2 * max t_ins t_med) + 2 ≤ (2 * max t_ins t_med + 1) * (4 * w) := by
      have : 2 ≤ 2 * w := by omega
      nlinarith
    exact le_trans hpoly (Nat.pow_le_pow_left hbase _)
  exact nr18_flower_poly_to_log_lb hn hw1 ht1 (by omega) hpoly'

/-- **NR18 Claim 14 (Insert + Predecessor Flower Bound):**
Let `ds` be a correct set-maintenance data structure with non-adaptive insertions (`X_ins i`, size
`≤ t_ins`) and non-adaptive predecessor queries (`X_pred i`, size `≤ t_pred`). If
`X i := X_ins i ∪ X_pred i` contains a `(t_ins + t_pred)`-flower with `p ≥ 2 * m` petals, then
`m ≤ w * (t_ins + t_pred)`. -/
theorem nr18_claim14_ins_pred_flower_bound {n w t_ins t_pred p m : ℕ}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (hcorr : CorrectSetDS ds)
    (X_ins : Fin n → Finset ℕ)
    (hins : ∀ i, (X_ins i).card ≤ t_ins ∧ TreeAccessesOnly (X_ins i) (ds.prog (.insert i)))
    (X_pred : Fin n → Finset ℕ)
    (hpred : ∀ i, (X_pred i).card ≤ t_pred ∧ TreeAccessesOnly (X_pred i) (ds.prog (.pred i)))
    (h2mp : 2 * m ≤ p)
    (hflower : IsFlower (fun i => X_ins i ∪ X_pred i) (t_ins + t_pred) p) :
    m ≤ w * (t_ins + t_pred) := by
  by_cases hm0 : m = 0
  · subst hm0; exact Nat.zero_le _
  rcases hflower with ⟨idx, C, hmono, hcore_card, _, hinter⟩
  let petals : Fin p → Fin n := idx
  let E : Fin m → Fin n := fun r => petals ⟨2 * r.val, by have := r.isLt; omega⟩
  let Q : Fin m → Fin n := fun r => petals ⟨2 * r.val + 1, by have := r.isLt; omega⟩
  have hE_inj : Function.Injective E := fun r₁ r₂ heq => by
    have hval : 2 * r₁.val = 2 * r₂.val := congrArg Fin.val (hmono.injective heq)
    exact Fin.ext (by omega)
  let opsFor : Finset (Fin m) → List (SetOp n) := fun S => insertListOps (S.toList.map E)
  let enc : Finset (Fin m) → (↥C → Fin (2 ^ w)) := fun S c =>
    (runOps ds (opsFor S) ds.initMem).2 c.1
  let dec : (↥C → Fin (2 ^ w)) → Finset (Fin m) := fun core =>
    let m0 : Mem w := fun a => if h : a ∈ C then core ⟨a, h⟩ else ds.initMem a
    Finset.univ.filter fun r : Fin m => (evalTree (ds.prog (.pred (Q r))) m0).1 = some (E r)
  have hdec : ∀ S : Finset (Fin m), dec (enc S) = S := by
    intro S
    let m_real := (runOps ds (opsFor S) ds.initMem).2
    let m0 : Mem w := fun a => if h : a ∈ C then enc S ⟨a, h⟩ else ds.initMem a
    have hset_S : (runSetOps (∅ : Finset (Fin n)) (opsFor S)).1 = S.image E := by
      dsimp only [opsFor]
      rw [runSetOps_insertListOps, Finset.empty_union]
      ext x
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_toList, Finset.mem_image]
    have hpred_agree : ∀ r : Fin m,
        (evalTree (ds.prog (.pred (Q r))) m0).1 =
          (evalTree (ds.prog (.pred (Q r))) m_real).1 := by
      intro r
      refine (evalTree_agree_of_subset (hpred (Q r)).2 Finset.Subset.rfl ?_).1
      intro a haQ
      by_cases haC : a ∈ C
      · simp [m0, haC, enc, m_real]
      · have hm0a : m0 a = ds.initMem a := by simp [m0, haC]
        have hins_disj : ∀ y ∈ S.toList.map E, a ∉ X_ins y := by
          intro y hy haX
          rcases List.mem_map.mp hy with ⟨r', _, rfl⟩
          have hne : (⟨2 * r'.val, by have := r'.isLt; omega⟩ : Fin p) ≠
              ⟨2 * r.val + 1, by have := r.isLt; omega⟩ := by
            intro h
            have hval : 2 * r'.val = 2 * r.val + 1 := congrArg Fin.val h
            omega
          exact haC ((hinter ⟨2 * r'.val, by have := r'.isLt; omega⟩
            ⟨2 * r.val + 1, by have := r.isLt; omega⟩ hne)
            (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ haX, Finset.mem_union_right _ haQ⟩))
        have hpres : ∀ (ys : List (Fin n)) (mem : Mem w),
            (∀ y ∈ ys, a ∉ X_ins y) → (runOps ds (insertListOps ys) mem).2 a = mem a := by
          intro ys mem hny
          induction ys generalizing mem with
          | nil => rfl
          | cons y rest ih =>
              simp only [insertListOps, List.map_cons, runOps]
              change (runOps ds (insertListOps rest) (evalTree (ds.prog (.insert y)) mem).2).2 a = mem a
              rw [ih _ fun z hz => hny z (List.mem_cons_of_mem _ hz)]
              exact (evalTree_agree_of_subset (hins y).2 Finset.Subset.rfl (fun _ _ => rfl)).2.2.1 a
                (hny y List.mem_cons_self)
        rw [hm0a, (hpres (S.toList.map E) ds.initMem hins_disj).symm]
    ext r
    simp only [dec, Finset.mem_filter, Finset.mem_univ, true_and]
    change (evalTree (ds.prog (.pred (Q r))) m0).1 = some (E r) ↔ r ∈ S
    rw [hpred_agree r]
    have hev := hcorr.eval_after (opsFor S) (.pred (Q r))
    rw [hset_S] at hev
    change (evalTree (ds.prog (.pred (Q r))) m_real).1 = setPred (S.image E) (Q r) at hev
    rw [hev, setPred_eq_some_iff]
    constructor
    · rintro ⟨hmem, _, _⟩
      rcases Finset.mem_image.mp hmem with ⟨r', hr'S, heq⟩
      rwa [← hE_inj heq]
    · intro hrS
      refine ⟨Finset.mem_image.mpr ⟨r, hrS, rfl⟩, ?_, ?_⟩
      · exact le_of_lt (hmono (show (⟨2 * r.val, by have := r.isLt; omega⟩ : Fin p) <
          ⟨2 * r.val + 1, by have := r.isLt; omega⟩ from Nat.lt_succ_self _))
      · intro y hy hyQ
        rcases Finset.mem_image.mp hy with ⟨r', _, rfl⟩
        by_contra hlt
        have hEr_lt : E r < E r' := lt_of_not_ge hlt
        have hid_lt : (⟨2 * r.val, by have := r.isLt; omega⟩ : Fin p) <
            ⟨2 * r'.val, by have := r'.isLt; omega⟩ := hmono.lt_iff_lt.mp hEr_lt
        have hval_lt : 2 * r.val < 2 * r'.val := hid_lt
        have hgt : Q r < E r' := hmono (show (⟨2 * r.val + 1, by have := r.isLt; omega⟩ : Fin p) <
          ⟨2 * r'.val, by have := r'.isLt; omega⟩ from by change 2 * r.val + 1 < 2 * r'.val; omega)
        exact lt_irrefl (Q r) (lt_of_lt_of_le hgt hyQ)
  have hm_le := card_subset_of_decoder C enc dec hdec
  exact le_trans hm_le (Nat.mul_le_mul_left w hcore_card)

/-- **NR18 Theorem 13 (Polynomial Core Form, Non-Adaptive Insert + Predecessor):**
If `CorrectSetDS ds` holds with non-adaptive insertions (`≤ t_ins`) and predecessors (`≤ t_pred`),
and `4 ≤ n`, then `1 ≤ w`, `1 ≤ max t_ins t_pred`, and
`n ≤ (2 * w * (2 * max t_ins t_pred) + 1) ^ (2 * max t_ins t_pred + 1)`. -/
theorem nr18_theorem13_nonadapt_ins_pred_poly_lb {n w t_ins t_pred : ℕ}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (hcorr : CorrectSetDS ds)
    (hins : NonAdaptInserts ds t_ins) (hpred : NonAdaptPreds ds t_pred) (hn : 4 ≤ n) :
    1 ≤ w ∧ 1 ≤ max t_ins t_pred ∧
      n ≤ (2 * w * (2 * max t_ins t_pred) + 1) ^ (2 * max t_ins t_pred + 1) := by
  have hw1 : 1 ≤ w := hcorr.one_le_word_of_two_le (by omega)
  rcases hins with ⟨X_ins, hX_ins⟩
  rcases hpred with ⟨X_pred, hX_pred⟩
  let X : Fin n → Finset ℕ := fun i => X_ins i ∪ X_pred i
  have hX_card : ∀ i, (X i).card ≤ t_ins + t_pred := fun i =>
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add (hX_ins i).1 (hX_pred i).1)
  have hwt_pos : 1 ≤ w * (t_ins + t_pred) := by
    by_contra h0
    have hwt0 : w * (t_ins + t_pred) = 0 := by omega
    have hn_gt : (2 - 1) ^ (t_ins + t_pred + 1) < n := by
      have : t_ins + t_pred = 0 := by
        by_contra ht
        have hpos : 1 ≤ w * (t_ins + t_pred) := Nat.mul_pos hw1 (Nat.pos_of_ne_zero ht)
        omega
      rw [this]; simpa using (by omega : 1 < n)
    have hfl := nr18_lemma9_flower_lemma (t_ins + t_pred) 2 n X hX_card hn_gt
    have hbound := nr18_claim14_ins_pred_flower_bound (m := 1) ds hcorr X_ins hX_ins X_pred hX_pred
      le_rfl hfl
    omega
  have htmax_pos : 1 ≤ max t_ins t_pred := by
    by_contra h0
    have : t_ins + t_pred = 0 := by omega
    rw [this, mul_zero] at hwt_pos
    omega
  let m := w * (t_ins + t_pred) + 1
  have hn_le_p : n ≤ (2 * m - 1) ^ (t_ins + t_pred + 1) := by
    by_contra hgt
    have hn_gt : (2 * m - 1) ^ (t_ins + t_pred + 1) < n := Nat.lt_of_not_ge hgt
    have hfl := nr18_lemma9_flower_lemma (t_ins + t_pred) (2 * m) n X hX_card hn_gt
    have hbound := nr18_claim14_ins_pred_flower_bound (m := m) ds hcorr X_ins hX_ins X_pred hX_pred
      le_rfl hfl
    dsimp only [m] at hbound
    omega
  have hbase_le : 2 * m - 1 ≤ 2 * w * (2 * max t_ins t_pred) + 1 := by
    have hts : t_ins + t_pred ≤ 2 * max t_ins t_pred := by omega
    have hmeq : 2 * m - 1 = 2 * (w * (t_ins + t_pred)) + 1 := by dsimp only [m]; omega
    rw [hmeq]
    have : w * (t_ins + t_pred) ≤ w * (2 * max t_ins t_pred) := Nat.mul_le_mul_left w hts
    linarith
  have hexp_le : t_ins + t_pred + 1 ≤ 2 * max t_ins t_pred + 1 := by omega
  have hn_le_max : n ≤ (2 * w * (2 * max t_ins t_pred) + 1) ^ (2 * max t_ins t_pred + 1) := by
    calc
      n ≤ (2 * m - 1) ^ (t_ins + t_pred + 1) := hn_le_p
      _ ≤ (2 * w * (2 * max t_ins t_pred) + 1) ^ (t_ins + t_pred + 1) :=
          Nat.pow_le_pow_left hbase_le _
      _ ≤ (2 * w * (2 * max t_ins t_pred) + 1) ^ (2 * max t_ins t_pred + 1) :=
          Nat.pow_le_pow_right (by omega) hexp_le
  exact ⟨hw1, htmax_pos, hn_le_max⟩

/-- **NR18 Theorem 13 (Non-Adaptive Insert + Predecessor Lower Bound):**
For every correct dynamic set data structure over `Fin n` (`n ≥ 4`) with non-adaptive insertions
in time `t_ins` and non-adaptive predecessor queries in time `t_pred`,
`max t_ins t_pred ≥ (1/3) * log₂ n / (log₂ (log₂ n) + log₂ (3 * w))`. -/
theorem nr18_theorem13_nonadapt_ins_pred_lb {n w t_ins t_pred : ℕ}
    (ds : CellProbeDS (SetOp n) (Option (Fin n)) w) (hcorr : CorrectSetDS ds)
    (hins : NonAdaptInserts ds t_ins) (hpred : NonAdaptPreds ds t_pred) (hn : 4 ≤ n) :
    log2 (n : ℝ) / (3 * (log2 (log2 (n : ℝ)) + log2 ((3 * w : ℕ) : ℝ))) ≤
      ((max t_ins t_pred : ℕ) : ℝ) := by
  obtain ⟨hw1, ht1, hpoly⟩ := nr18_theorem13_nonadapt_ins_pred_poly_lb ds hcorr hins hpred hn
  have hpoly' : n ≤ ((2 * max t_ins t_pred + 1) * (3 * w)) ^ (2 * max t_ins t_pred + 1) := by
    have hbase : 2 * w * (2 * max t_ins t_pred) + 1 ≤ (2 * max t_ins t_pred + 1) * (3 * w) := by
      have : 1 ≤ w := hw1
      nlinarith
    exact le_trans hpoly (Nat.pow_le_pow_left hbase _)
  exact nr18_flower_poly_to_log_lb hn hw1 ht1 (by omega) hpoly'

end Section3NonAdaptLBs

/-! ## Section 4: Generic Probe-Tree Write Sets, Simulation & Order-Statistic Splitting -/

section ProbeTreeWriteHelpers

/-- Helper linking `setKth S 0` to `setMin S`. -/
theorem setKth_zero_eq_setMin {n : ℕ} (S : Finset (Fin n)) :
    setKth S 0 = setMin S := by
  by_cases hS : S.Nonempty
  · have h0 : 0 < S.card := Finset.card_pos.mpr hS
    let e := S.orderEmbOfFin rfl ⟨0, h0⟩
    have he_spec := orderEmbOfFin_rankIn S ⟨0, h0⟩
    have hrank0 : rankIn S e = 0 := he_spec.2
    have hk0 : setKth S 0 = some e := (setKth_eq_some_iff S 0 e).mpr he_spec
    have hmin : setMin S = some e := by
      rw [setMin_eq_some_iff]
      refine ⟨he_spec.1, fun y hy => ?_⟩
      by_contra hlt
      have hy_lt : y < e := lt_of_not_ge hlt
      have hpos : 0 < rankIn S e := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hy_lt⟩⟩
      omega
    rw [hk0, hmin]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp [setKth, setMin]

/-- Exact `setKth` split helper for ordered disjoint union `SL ∪ SR`. -/
theorem setKth_disj_union {n : ℕ} (SL SR : Finset (Fin n))
    (hLR : ∀ y ∈ SL, ∀ z ∈ SR, y < z) (k : ℕ) (_hk : k < (SL ∪ SR).card) :
    (k < SL.card → setKth (SL ∪ SR) k = setKth SL k) ∧
    (SL.card ≤ k → setKth (SL ∪ SR) k = setKth SR (k - SL.card)) := by
  have hdisj : Disjoint SL SR :=
    Finset.disjoint_left.mpr fun x hxL hxR => lt_irrefl x (hLR x hxL x hxR)
  have hcard : (SL ∪ SR).card = SL.card + SR.card := Finset.card_union_of_disjoint hdisj
  constructor
  · intro hkl
    let e := SL.orderEmbOfFin rfl ⟨k, hkl⟩
    have he := orderEmbOfFin_rankIn SL ⟨k, hkl⟩
    have hs := rankIn_union_sandwich (∅ : Finset (Fin n)) SL SR
      (fun _ ha => False.elim (Finset.notMem_empty _ ha)) hLR he.1
    rw [Finset.empty_union, Finset.card_empty, Nat.zero_add] at hs
    rw [(setKth_eq_some_iff SL k e).mpr he,
      (setKth_eq_some_iff (SL ∪ SR) k e).mpr ⟨Finset.mem_union_left _ he.1, hs.1.trans he.2⟩]
  · intro hge
    have hkr : k - SL.card < SR.card := by omega
    let e := SR.orderEmbOfFin rfl ⟨k - SL.card, hkr⟩
    have he := orderEmbOfFin_rankIn SR ⟨k - SL.card, hkr⟩
    have hs := rankIn_union_sandwich SL SR (∅ : Finset (Fin n)) hLR
      (fun _ _ _ hz => False.elim (Finset.notMem_empty _ hz)) he.1
    rw [Finset.union_empty] at hs
    rw [(setKth_eq_some_iff SR (k - SL.card) e).mpr he,
      (setKth_eq_some_iff (SL ∪ SR) k e).mpr
        ⟨Finset.mem_union_right _ he.1, by rw [hs.1, he.2]; exact Nat.add_sub_cancel' hge⟩]

/-- Exact list of cell addresses written along the execution of `ProbeTree` on memory `m`. -/
def treeWriteList {w : ℕ} {Ans : Type} : ProbeTree w Ans → Mem w → List ℕ
  | .done _, _ => []
  | .read addr next, m => treeWriteList (next (m addr)) m
  | .write addr val next, m => addr :: treeWriteList next (memUpdate m addr val)

/-- Length of `treeWriteList t m` is at most `treeProbes t m`. -/
theorem treeWriteList_length_le_probes {w : ℕ} {Ans : Type} (t : ProbeTree w Ans) (m : Mem w) :
    (treeWriteList t m).length ≤ treeProbes t m := by
  induction t generalizing m with
  | done ans => simp [treeWriteList, treeProbes, treeTrace]
  | read addr next ih =>
      unfold treeWriteList treeProbes
      simp only [treeTrace, List.length_cons]
      exact Nat.le_succ_of_le (ih (m addr) m)
  | write addr val next ih =>
      unfold treeWriteList treeProbes
      simp only [treeTrace, List.length_cons, List.length_cons]
      exact Nat.succ_le_succ (ih (memUpdate m addr val))

/-- Every address outside `treeWriteList t m` retains its initial value after `evalTree t m`. -/
theorem evalTree_eq_of_notMem_writeList {w : ℕ} {Ans : Type} (t : ProbeTree w Ans) (m : Mem w)
    {a : ℕ} (ha : a ∉ treeWriteList t m) : (evalTree t m).2 a = m a := by
  induction t generalizing m with
  | done _ => rfl
  | read addr next ih => exact ih (m addr) m ha
  | write addr val next ih =>
      simp only [treeWriteList, List.mem_cons, not_or] at ha
      rw [evalTree, ih (memUpdate m addr val) ha.2]
      exact memUpdate_other m addr a val ha.1

/-- Finite set of all cell addresses written during execution of `ops` on `ds` from `m`. -/
def opsWriteSet {Op Ans : Type} {w : ℕ} (ds : CellProbeDS Op Ans w) :
    List Op → Mem w → Finset ℕ
  | [], _ => ∅
  | op :: rest, m =>
      (treeWriteList (ds.prog op) m).toFinset ∪
        opsWriteSet ds rest (evalTree (ds.prog op) m).2

/-- If each op in `ops` probes at most `t` cells worst-case, `(opsWriteSet ds ops m).card ≤ ops.length * t`. -/
theorem opsWriteSet_card_le {Op Ans : Type} {w : ℕ} (ds : CellProbeDS Op Ans w) (t : ℕ)
    (ops : List Op) (hbd : ∀ op ∈ ops, ∀ m', treeProbes (ds.prog op) m' ≤ t) (m : Mem w) :
    (opsWriteSet ds ops m).card ≤ ops.length * t := by
  induction ops generalizing m with
  | nil => simp [opsWriteSet]
  | cons op rest ih =>
      simp only [opsWriteSet, List.length_cons]
      have hcard1 : (treeWriteList (ds.prog op) m).toFinset.card ≤ t := by
        calc
          (treeWriteList (ds.prog op) m).toFinset.card ≤ (treeWriteList (ds.prog op) m).length :=
              List.toFinset_card_le _
          _ ≤ treeProbes (ds.prog op) m := treeWriteList_length_le_probes _ _
          _ ≤ t := hbd op List.mem_cons_self m
      have hcard2 : (opsWriteSet ds rest (evalTree (ds.prog op) m).2).card ≤ rest.length * t :=
        ih (fun op' hop' => hbd op' (List.mem_cons_of_mem _ hop')) _
      calc
        ((treeWriteList (ds.prog op) m).toFinset ∪
            opsWriteSet ds rest (evalTree (ds.prog op) m).2).card
            ≤ (treeWriteList (ds.prog op) m).toFinset.card +
              (opsWriteSet ds rest (evalTree (ds.prog op) m).2).card := Finset.card_union_le _ _
        _ ≤ t + rest.length * t := Nat.add_le_add hcard1 hcard2
        _ = (rest.length + 1) * t := by ring

/-- Every address outside `opsWriteSet ds ops m` retains its value after `runOps ds ops m`. -/
theorem runOps_mem_eq_of_notMem_opsWriteSet {Op Ans : Type} {w : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : List Op) (m : Mem w) {a : ℕ} (ha : a ∉ opsWriteSet ds ops m) :
    (runOps ds ops m).2 a = m a := by
  induction ops generalizing m with
  | nil => rfl
  | cons op rest ih =>
      simp only [opsWriteSet, Finset.mem_union, List.mem_toFinset, not_or] at ha
      simp only [runOps]
      rw [ih (evalTree (ds.prog op) m).2 ha.2]
      exact evalTree_eq_of_notMem_writeList (ds.prog op) m ha.1

/-- Exact answer and untouched-cell preservation of `writeVecToTree`. -/
theorem evalTree_writeVecToTree {w : ℕ} {Ans : Type} (ans : Ans)
    (writes : List (ℕ × Fin (2 ^ w))) (m : Mem w) :
    (evalTree (writeVecToTree ans writes) m).1 = ans ∧
    (∀ a, a ∉ writes.map Prod.fst → (evalTree (writeVecToTree ans writes) m).2 a = m a) ∧
    ((writes.map Prod.fst).Nodup →
      ∀ pair ∈ writes, (evalTree (writeVecToTree ans writes) m).2 pair.1 = pair.2) := by
  induction writes generalizing m with
  | nil => simp [writeVecToTree, evalTree]
  | cons p rest ih =>
      rcases p with ⟨a0, v0⟩
      simp only [writeVecToTree, evalTree, List.map_cons, List.mem_cons]
      have ihr := ih (memUpdate m a0 v0)
      refine ⟨ihr.1, ?_, ?_⟩
      · intro a ha
        simp only [not_or] at ha
        rw [ihr.2.1 a ha.2]
        exact memUpdate_other m a0 a v0 ha.1
      · intro hnd pair hmem
        rcases List.nodup_cons.mp hnd with ⟨ha0_not, hnd_rest⟩
        rcases hmem with rfl | hrest
        · rw [ihr.2.1 a0 ha0_not]
          exact memUpdate_same m a0 v0
        · exact ihr.2.2 hnd_rest pair hrest

/-- Reduction of `compileNonAdaptAux` to `writeVecToTree`. -/
theorem evalTree_compileNonAdaptAux {w : ℕ} {Ans : Type} :
    ∀ (k : ℕ) (p : Fin k → ℕ)
      (f : (Fin k → Fin (2 ^ w)) → Ans × List (ℕ × Fin (2 ^ w))) (m : Mem w),
      evalTree (compileNonAdaptAux k p f) m =
        evalTree (writeVecToTree (f (fun j => m (p j))).1 (f (fun j => m (p j))).2) m := by
  intro k
  induction k with
  | zero =>
      intro p f m
      dsimp only [compileNonAdaptAux]
      rw [Subsingleton.elim (fun j : Fin 0 => m (p j)) Fin.elim0]
  | succ k ih =>
      intro p f m
      dsimp only [compileNonAdaptAux, evalTree]
      rw [ih (fun j => p j.succ) (fun vs => f (Fin.cons (m (p 0)) vs)) m]
      have hvec : Fin.cons (m (p 0)) (fun j => m (p j.succ)) = fun j => m (p j) := by
        funext j; refine Fin.cases rfl (fun _ => rfl) j
      rw [hvec]

/-- Exact evaluation semantics of `NonAdaptOp.toProbeTree` when `op.addrs` is injective. -/
theorem NonAdaptOp.toProbeTree_eval_of_inj {w : ℕ} {Ans : Type} {t : ℕ}
    (op : NonAdaptOp w Ans t) (hinj : Function.Injective op.addrs) (m : Mem w) :
    let res := op.eval (fun j => m (op.addrs j))
    (evalTree op.toProbeTree m).1 = res.1 ∧
    (∀ j : Fin t, (evalTree op.toProbeTree m).2 (op.addrs j) = res.2 j) ∧
    (∀ a, a ∉ Finset.univ.image op.addrs → (evalTree op.toProbeTree m).2 a = m a) := by
  unfold NonAdaptOp.toProbeTree
  rw [evalTree_compileNonAdaptAux]
  dsimp only
  let res := op.eval (fun j => m (op.addrs j))
  let writes := List.ofFn fun j : Fin t => (op.addrs j, res.2 j)
  have hev := evalTree_writeVecToTree res.1 writes m
  have hmap : writes.map Prod.fst = List.ofFn op.addrs := by
    dsimp only [writes]; simp [List.map_ofFn, Function.comp_def]
  have hnd : (writes.map Prod.fst).Nodup := by
    rw [hmap, List.nodup_ofFn]
    exact hinj
  refine ⟨hev.1, ?_, ?_⟩
  · intro j
    exact hev.2.2 hnd (op.addrs j, res.2 j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
  · intro a ha
    refine hev.2.1 a ?_
    rw [hmap, List.mem_ofFn]
    rintro ⟨j, rfl⟩
    exact ha (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)

end ProbeTreeWriteHelpers

end PNP.NR18NonAdaptiveCellProbeCore
