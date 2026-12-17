/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DelporteFRR22BorowskyGafniTheorem

/-!
# From `k`-Immediate Snapshot to `x`-Set Agreement (Delporte et al. 2022, Section 4)

Theorem 4 and Corollary 1 of
- Carole Delporte, Hugues Fauconnier, Sergio Rajsbaum, and Michel Raynal,
  *"$t$-Resilient $k$-Immediate Snapshot and its Relation with Agreement Problems"*
  (`arXiv:2010.00096v1`), *Information and Computation* **285**, Art. 104815, 2022,
  `doi:10.1016/j.ic.2021.104815`.

## Main Contents

1. **Combinatorial core of Theorem 4** (`ChosenView`, `theorem4_core`): in a valid `k`-IS run,
   views that are minimal within some collect of at least `n - t` returned views take at most
   `max(1, k + t - (n - 2))` distinct values. The published case analysis assumes the at most
   `k` non-minimal views are pairwise distinct and that every process writes its view; the
   counting proof here handles duplicate views and processes that crash between the two lines.
2. **Algorithm 1, repaired** (`alg1`): invoke the `k`-IS object, publish the view in `VIEW[i]`,
   collect `VIEW[0..n-1]` until at least `n - t` entries are non-`⊥` (the published
   `= n - t` test can livelock), and decide a value of the smallest collected view. Registers
   hold `Option` views, so the empty view is distinct from `⊥`.
3. **Theorem 4** (`theorem4_alg1_solvesXSetAgree`): Algorithm 1 solves `t`-resilient
   `x`-set agreement in `CARW_{n,t}[1 ≤ t ≤ k < n - 1, k-IS]` for `x = max(1, k + t - (n - 2))`.
4. **Corollary 1** (`corollary1_alg1_solvesConsensus`): for `1 ≤ t < n / 2` and
   `t ≤ k ≤ n - 1 - t`, Algorithm 1 solves consensus.
-/

set_option autoImplicit false

namespace PNP.DelporteFRR22AgreementEquivTheorem

open PNP.DelporteFRR22KISModelCore PNP.DelporteFRR22BorowskyGafniIS PNP.DelporteFRR22BGSimulation
  PNP.DelporteFRR22BorowskyGafniTheorem

/-! ## Section 1: Combinatorial Core of Theorem 4 -/

section Core

variable {n : ℕ} {V : Type}

/-- A non-empty finite set has an element maximizing a natural-number measure. -/
theorem exists_max_measure {β : Type} [DecidableEq β] (f : β → ℕ) :
    ∀ (s : Finset β), s.Nonempty → ∃ x ∈ s, ∀ y ∈ s, f y ≤ f x := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro h; exact absurd h (by simp)
  | insert a s ha ih =>
      intro _
      by_cases hs : s.Nonempty
      · obtain ⟨x, hx, hmax⟩ := ih hs
        by_cases hle : f a ≤ f x
        · refine ⟨x, Finset.mem_insert_of_mem hx, fun y hy => ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hle
          · exact hmax y hy
        · refine ⟨a, Finset.mem_insert_self _ _, fun y hy => ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact le_rfl
          · exact le_trans (hmax y hy) (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        exact ⟨a, Finset.mem_insert_self _ _, fun y hy => by simp at hy; rw [hy]⟩

/-- A non-empty finite subset of a linear order has a least element. -/
theorem exists_least {β : Type} [LinearOrder β] :
    ∀ (s : Finset β), s.Nonempty → ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro h; exact absurd h (by simp)
  | insert a s ha ih =>
      intro _
      by_cases hs : s.Nonempty
      · obtain ⟨x, hx, hmin⟩ := ih hs
        by_cases hle : x ≤ a
        · refine ⟨x, Finset.mem_insert_of_mem hx, fun y hy => ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hle
          · exact hmin y hy
        · refine ⟨a, Finset.mem_insert_self _ _, fun y hy => ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact le_rfl
          · exact le_trans (le_of_lt (lt_of_not_ge hle)) (hmin y hy)
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        exact ⟨a, Finset.mem_insert_self _ _, fun y hy => by simp at hy; rw [hy]⟩

/-- `w` is a view chosen from a collect of at least `n - t` returned views: `w` is a returned
view and it is contained in every view of some set `C` of at least `n - t` processes that
returned a view. -/
def ChosenView (t : ℕ) (r : KISRun n V) (w : Finset (Fin n × V)) : Prop :=
  ∃ C : Finset (Fin n), n - t ≤ C.card ∧ (∃ j, r.view j = some w) ∧
    ∀ j ∈ C, ∃ S, r.view j = some S ∧ w ⊆ S

/-- Returned views of a valid run are ordered by size as by inclusion. -/
theorem subset_of_card_le {k : ℕ} {r : KISRun n V} (hValid : IsValidKIS k r) {i j : Fin n}
    {Si Sj : Finset (Fin n × V)} (hi : r.view i = some Si) (hj : r.view j = some Sj)
    (hcard : Si.card ≤ Sj.card) : Si ⊆ Sj := by
  rcases hValid.1.2.2.2.1 i j Si Sj hi hj with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h hcard).symm.subset

/-- Chosen views only depend on returned views, which only grow along a run. -/
theorem chosenView_mono {t : ℕ} {r r' : KISRun n V}
    (hle : ∀ j S, r.view j = some S → r'.view j = some S) {w : Finset (Fin n × V)}
    (h : ChosenView t r w) : ChosenView t r' w := by
  obtain ⟨C, hC, ⟨j0, hj0⟩, hsub⟩ := h
  refine ⟨C, hC, ⟨j0, hle j0 w hj0⟩, fun j hj => ?_⟩
  obtain ⟨S, hS, hwS⟩ := hsub j hj
  exact ⟨S, hle j S hS, hwS⟩

/-- **Theorem 4, combinatorial core (repaired counting proof).** In a valid `k`-IS run with
`n ≥ 2`, any family `W` of chosen views has at most `max(1, k + t - (n - 2))` elements.

Proof: let `w_max` be the largest chosen view and `C` its collect. Every process of the
Theorem 1 set `S₀` (`|S₀| ≥ n - k`, each returning the minimum view `M` or crashing) and every
process returning a chosen view other than `w_max` and `M` lies outside `C`, so
`(n - t) + (n - k) + (|W| - 2) ≤ n`. -/
theorem theorem4_core [DecidableEq V] {t k : ℕ} (h2 : 2 ≤ n) {r : KISRun n V}
    (hValid : IsValidKIS k r) (W : Finset (Finset (Fin n × V)))
    (hW : ∀ w ∈ W, ChosenView t r w) : W.card ≤ max 1 (k + t - (n - 2)) := by
  classical
  by_cases hW1 : W.card ≤ 1
  · exact le_trans hW1 (le_max_left _ _)
  have hne : W.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨wmax, hwmaxW, hmax⟩ := exists_max_measure Finset.card W hne
  obtain ⟨C, hC, ⟨jmax, hjmax⟩, hCsub⟩ := hW wmax hwmaxW
  obtain ⟨M, S0, -, hMcard, hS0card, hS0, hMsub⟩ :=
    theorem1_minView_property hValid ⟨jmax, wmax, hjmax⟩
  have hsubmax : ∀ w ∈ W, w ⊆ wmax := by
    intro w hw
    obtain ⟨-, -, ⟨j, hj⟩, -⟩ := hW w hw
    exact subset_of_card_le hValid hj hjmax (hmax w hw)
  have hMne : M ≠ wmax := by
    intro hEq
    obtain ⟨w, hw, hwne⟩ : ∃ w ∈ W, w ≠ wmax := by
      by_contra hcon
      simp only [not_exists, not_and, not_not] at hcon
      have : W ⊆ {wmax} := fun w hw => Finset.mem_singleton.mpr (hcon w hw)
      have := Finset.card_le_card this
      simp at this
      omega
    obtain ⟨-, -, ⟨j, hj⟩, -⟩ := hW w hw
    exact hwne (Finset.Subset.antisymm (hsubmax w hw) (hEq ▸ hMsub j w hj))
  let W' := (W.erase wmax).erase M
  let P : Finset (Fin n) := Finset.univ.filter fun j => ∃ w ∈ W', r.view j = some w
  have hW'P : W'.card ≤ P.card := by
    have hsub : W' ⊆ P.image fun j => (r.view j).getD ∅ := by
      intro w hw
      have hwW : w ∈ W := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
      obtain ⟨-, -, ⟨j, hj⟩, -⟩ := hW w hwW
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, hj⟩,
        by rw [hj]; rfl⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hdisj1 : Disjoint S0 P := by
    rw [Finset.disjoint_left]
    intro j hj0 hjP
    obtain ⟨w, hw, hjw⟩ := (Finset.mem_filter.mp hjP).2
    have hwM : w ≠ M := Finset.ne_of_mem_erase hw
    rcases (hS0 j hj0).2 with h | h <;> rw [h] at hjw <;> cases hjw
    exact hwM rfl
  have hdisj2 : Disjoint C (S0 ∪ P) := by
    rw [Finset.disjoint_left]
    intro j hjC hj
    obtain ⟨S, hS, hwS⟩ := hCsub j hjC
    rcases Finset.mem_union.mp hj with hj0 | hjP
    · rcases (hS0 j hj0).2 with h | h <;> rw [h] at hS <;> cases hS
      exact hMne (Finset.Subset.antisymm (hMsub jmax wmax hjmax) hwS)
    · obtain ⟨w, hw, hjw⟩ := (Finset.mem_filter.mp hjP).2
      rw [hjw] at hS
      have hwS' : w = S := Option.some.inj hS
      subst hwS'
      have hwW : w ∈ (W.erase wmax) := Finset.mem_of_mem_erase hw
      exact Finset.ne_of_mem_erase hwW
        (Finset.Subset.antisymm (hsubmax w (Finset.mem_of_mem_erase hwW)) hwS)
  have hsum : C.card + (S0.card + P.card) ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
    exact le_trans (Finset.card_le_univ _) (by simp)
  have hW' : W.card ≤ W'.card + 2 := by
    have h1 := Finset.card_erase_add_one hwmaxW
    have h2 : (W.erase wmax).card ≤ W'.card + 1 := by
      by_cases hM : M ∈ W.erase wmax
      · have := Finset.card_erase_add_one hM
        simp only [W']
        omega
      · simp only [W', Finset.erase_eq_of_notMem hM]
        omega
    omega
  have hS0' : n - k ≤ S0.card := by omega
  refine le_trans ?_ (le_max_right _ _)
  omega

end Core

/-! ## Section 2: Algorithm 1 (Repaired) -/

/-- Rule for deciding a value from a view: the selected value must be proposed in every
non-empty view. -/
structure ViewSelector (n : ℕ) (V : Type) where
  -- Value decided from a view.
  sel : Finset (Fin n × V) → V
  -- The selected value of a non-empty view appears in it.
  sel_mem : ∀ S : Finset (Fin n × V), S.Nonempty → ∃ j, (j, sel S) ∈ S

/-- The paper's rule: decide the smallest proposed value in the view (an arbitrary value for the
empty view, which never occurs as a returned view). -/
noncomputable def smallestValue (n : ℕ) (V : Type) [LinearOrder V] [Inhabited V] :
    ViewSelector n V where
  sel S := open Classical in
    if h : ∃ x ∈ S.image Prod.snd, ∀ y ∈ S.image Prod.snd, x ≤ y then Classical.choose h
    else default
  sel_mem S hS := by
    classical
    have h : ∃ x ∈ S.image Prod.snd, ∀ y ∈ S.image Prod.snd, x ≤ y :=
      exists_least _ (hS.image _)
    obtain ⟨⟨j, v⟩, hjv, hv⟩ := Finset.mem_image.mp (Classical.choose_spec h).1
    refine ⟨j, ?_⟩
    simp only [h, ↓reduceDIte]
    rw [← hv]
    exact hjv

section Best

variable {α : Type}

/-- Keep the smaller of two optional views (by cardinality, preferring the first). -/
def pickMin : Option (Finset α) → Option (Finset α) → Option (Finset α)
  | none, b => b
  | some a, none => some a
  | some a, some b => if b.card < a.card then some b else some a

/-- Smallest collected view among the entries `0..i-1` of a collect. -/
def bestUpTo {n : ℕ} (acc : Fin n → Option (Finset α)) : ℕ → Option (Finset α)
  | 0 => none
  | i + 1 => if h : i < n then pickMin (bestUpTo acc i) (acc ⟨i, h⟩) else bestUpTo acc i

/-- `pickMin` returns `none` only on two `none`s. -/
theorem pickMin_eq_none {a b : Option (Finset α)} (h : pickMin a b = none) : a = none ∧ b = none := by
  rcases a with _ | a <;> rcases b with _ | b
  · exact ⟨rfl, rfl⟩
  · simp [pickMin] at h
  · simp [pickMin] at h
  · simp only [pickMin] at h; split_ifs at h

/-- If no entry is collected among `0..i-1`, the best entry is `none`, and conversely. -/
theorem bestUpTo_eq_none {n : ℕ} (acc : Fin n → Option (Finset α)) :
    ∀ i, bestUpTo acc i = none → ∀ j : Fin n, j.val < i → acc j = none
  | 0, _, j, hj => by omega
  | i + 1, h, j, hj => by
      by_cases hi : i < n
      · simp only [bestUpTo, hi, ↓reduceDIte] at h
        obtain ⟨h1, h2⟩ := pickMin_eq_none h
        by_cases hji : j.val = i
        · have : j = ⟨i, hi⟩ := Fin.ext hji
          rw [this]; exact h2
        · exact bestUpTo_eq_none acc i h1 j (by omega)
      · simp only [bestUpTo, hi, ↓reduceDIte] at h
        exact bestUpTo_eq_none acc i h j (by have := j.isLt; omega)

/-- The best entry is a collected view of minimum size. -/
theorem bestUpTo_spec {n : ℕ} (acc : Fin n → Option (Finset α)) :
    ∀ i w, bestUpTo acc i = some w →
      (∃ j : Fin n, acc j = some w) ∧ ∀ j : Fin n, j.val < i → ∀ S, acc j = some S → w.card ≤ S.card
  | 0, w, h => by simp [bestUpTo] at h
  | i + 1, w, h => by
      by_cases hi : i < n
      · simp only [bestUpTo, hi, ↓reduceDIte] at h
        have ih := bestUpTo_spec acc i
        have hlast : ∀ j : Fin n, j.val < i + 1 → j.val ≠ i → j.val < i := fun j h1 h2 => by omega
        cases hb : bestUpTo acc i with
        | none =>
            rw [hb] at h
            simp only [pickMin] at h
            refine ⟨⟨⟨i, hi⟩, h⟩, fun j hj S hS => ?_⟩
            by_cases hji : j.val = i
            · have : j = ⟨i, hi⟩ := Fin.ext hji
              rw [this, h] at hS; cases hS; exact le_rfl
            · rw [bestUpTo_eq_none acc i hb j (hlast j hj hji)] at hS; cases hS
        | some a =>
            rw [hb] at h
            obtain ⟨⟨ja, hja⟩, hamin⟩ := ih a hb
            cases hc : acc ⟨i, hi⟩ with
            | none =>
                rw [hc] at h; simp only [pickMin, Option.some.injEq] at h; subst h
                refine ⟨⟨ja, hja⟩, fun j hj S hS => ?_⟩
                by_cases hji : j.val = i
                · have : j = ⟨i, hi⟩ := Fin.ext hji
                  rw [this, hc] at hS; cases hS
                · exact hamin j (hlast j hj hji) S hS
            | some b =>
                rw [hc] at h; simp only [pickMin] at h
                by_cases hlt : b.card < a.card
                · simp only [hlt, ↓reduceIte, Option.some.injEq] at h; subst h
                  refine ⟨⟨⟨i, hi⟩, hc⟩, fun j hj S hS => ?_⟩
                  by_cases hji : j.val = i
                  · have : j = ⟨i, hi⟩ := Fin.ext hji
                    rw [this, hc] at hS; cases hS; exact le_rfl
                  · exact le_trans (le_of_lt hlt) (hamin j (hlast j hj hji) S hS)
                · simp only [hlt, ↓reduceIte, Option.some.injEq] at h; subst h
                  refine ⟨⟨ja, hja⟩, fun j hj S hS => ?_⟩
                  by_cases hji : j.val = i
                  · have : j = ⟨i, hi⟩ := Fin.ext hji
                    rw [this, hc] at hS; cases hS; omega
                  · exact hamin j (hlast j hj hji) S hS
      · simp only [bestUpTo, hi, ↓reduceDIte] at h
        obtain ⟨hex, hmin⟩ := bestUpTo_spec acc i w h
        exact ⟨hex, fun j hj S hS => hmin j (by have := j.isLt; omega) S hS⟩

end Best

/-! ## Section 3: Algorithm 1 and Its Invariant -/

/-- Local state of Algorithm 1: about to invoke the `k`-IS object, holding its view (about to
publish it), collecting `VIEW[0..n-1]` (`idx` is the next index, `acc` the entries read), or
decided. -/
inductive Alg1State (n : ℕ) (V : Type) where
  -- Line 1: about to invoke the `k`-IS object with input `v`.
  | start (v : V)
  -- Line 2: about to write the returned view `S` to `VIEW[i]`.
  | got (S : Finset (Fin n × V))
  -- Line 3: collecting the `VIEW` array.
  | coll (idx : ℕ) (acc : Fin n → Option (Finset (Fin n × V)))
  -- Lines 4–5 done; the next step halts.
  | fin

/-- Number of non-`⊥` entries of a collect. -/
def collCount {n : ℕ} {α : Type} (acc : Fin n → Option α) : ℕ :=
  (Finset.univ.filter fun j => (acc j).isSome).card

/-- **Algorithm 1 (repaired):** one `k`-IS object, one SWMR register `VIEW[i]` per process
(`none` is `⊥`). After a full collect with at least `n - t` non-`⊥` entries the process
decides `σ.sel` of the smallest collected view; otherwise it collects again. -/
def alg1 (n t : ℕ) (V : Type) (σ : ViewSelector n V) :
    CARWAlgo n Unit (Option (Finset (Fin n × V))) Unit (fun _ => V) (fun _ => Finset (Fin n × V))
      (Alg1State n V) V V where
  initMem _ _ := none
  init _ v := .start v
  step _
    | .start v => .invokeOracle () v fun S => .got S
    | .got S => .writeSWMR () (some S) (.coll 0 fun _ => none)
    | .coll idx acc =>
        if h : idx < n then
          .readSWMR () ⟨idx, h⟩ fun rv => .coll (idx + 1) (Function.update acc ⟨idx, h⟩ rv)
        else if n - t ≤ collCount acc then
          match bestUpTo acc n with
          | some w => .decide (σ.sel w) .fin
          | none => .localStep (.coll 0 fun _ => none)
        else .localStep (.coll 0 fun _ => none)
    | .fin => .done

/-- Configurations of Algorithm 1. -/
abbrev Alg1Config (n : ℕ) (V : Type) : Type :=
  CARWConfig n Unit (Option (Finset (Fin n × V))) Unit (fun _ => V) (fun _ => Finset (Fin n × V))
    (Alg1State n V) V

section Alg1

variable {n t : ℕ} {V : Type} {σ : ViewSelector n V}

/-- A collect step reads the next `VIEW` entry. -/
theorem alg1_step_coll_lt (p : Fin n) {idx : ℕ} (acc : Fin n → Option (Finset (Fin n × V)))
    (h : idx < n) :
    (alg1 n t V σ).step p (.coll idx acc) =
      .readSWMR () ⟨idx, h⟩ fun rv => .coll (idx + 1) (Function.update acc ⟨idx, h⟩ rv) := by
  simp [alg1, h]

/-- A complete collect with enough entries decides from the smallest view. -/
theorem alg1_step_coll_dec (p : Fin n) {idx : ℕ} {acc : Fin n → Option (Finset (Fin n × V))}
    {w : Finset (Fin n × V)} (h : ¬ idx < n) (hc : n - t ≤ collCount acc)
    (hb : bestUpTo acc n = some w) :
    (alg1 n t V σ).step p (.coll idx acc) = .decide (σ.sel w) .fin := by
  simp only [alg1, h, ↓reduceDIte, hc, ↓reduceIte, hb]

/-- Any other complete collect restarts. -/
theorem alg1_step_coll_restart (p : Fin n) {idx : ℕ} {acc : Fin n → Option (Finset (Fin n × V))}
    (h : ¬ idx < n) (hc : ∀ w, ¬ (n - t ≤ collCount acc ∧ bestUpTo acc n = some w)) :
    (alg1 n t V σ).step p (.coll idx acc) = .localStep (.coll 0 fun _ => none) := by
  by_cases hc' : n - t ≤ collCount acc
  · cases hb : bestUpTo acc n with
    | none => simp only [alg1, h, ↓reduceDIte, hc', ↓reduceIte, hb]
    | some w => exact absurd ⟨hc', hb⟩ (hc w)
  · simp only [alg1, h, ↓reduceDIte, hc', ↓reduceIte]

/-- Collect entries are views returned by the `k`-IS object. -/
def AccOK (os : OracleState n V (Finset (Fin n × V))) (acc : Fin n → Option (Finset (Fin n × V))) :
    Prop :=
  ∀ j S, acc j = some S → os.resp j = some S

/-- Per-process invariant of Algorithm 1 on the local components of process `i` (status `st`,
register `mv = VIEW[i]`, decision `dec`, and the `k`-IS invocation `iv` and response `rs`),
relative to the `k`-IS object state `os` and the "has taken a step" flag `tk`. -/
def A1Local (t : ℕ) (σ : ViewSelector n V) (os : OracleState n V (Finset (Fin n × V))) (v : V)
    (tk : Bool) (st : ProcStatus Unit (fun _ => V) (fun _ => Finset (Fin n × V)) (Alg1State n V))
    (mv : Option (Finset (Fin n × V))) (dec : Option V) (iv : Option V)
    (rs : Option (Finset (Fin n × V))) : Prop :=
  (tk = false ∧ st = .running (.start v) ∧ iv = none ∧ rs = none ∧ mv = none ∧ dec = none) ∨
  (tk = true ∧ st = .waiting () v (fun S => .got S) ∧ iv = some v ∧ rs = none ∧ mv = none ∧
    dec = none) ∨
  (tk = true ∧ ∃ S, st = .running (.got S) ∧ iv = some v ∧ rs = some S ∧ mv = none ∧
    dec = none) ∨
  (tk = true ∧ ∃ idx acc, st = .running (.coll idx acc) ∧ iv = some v ∧ rs.isSome ∧ mv = rs ∧
    dec = none ∧ AccOK os acc) ∨
  (tk = true ∧ (st = .running .fin ∨ st = .halted) ∧ iv = some v ∧ rs.isSome ∧ mv = rs ∧
    ∃ w, dec = some (σ.sel w) ∧ ChosenView t os.toKISRun w)

/-- Configuration-level invariant of Algorithm 1. -/
def A1Inv (t : ℕ) (σ : ViewSelector n V) (inp : Fin n → V) (C : Alg1Config n V)
    (tk : Fin n → Bool) : Prop :=
  ∀ p, A1Local t σ (C.oracle ()) (inp p) (tk p) (C.proc p) (C.mem () p) (C.decided p)
    ((C.oracle ()).invoked p) ((C.oracle ()).resp p)

/-- The per-process invariant is monotone in the returned views of the `k`-IS object. -/
theorem a1Local_mono {os os' : OracleState n V (Finset (Fin n × V))}
    (hle : ∀ j S, os.resp j = some S → os'.resp j = some S) {v : V} {tk : Bool}
    {st : ProcStatus Unit (fun _ => V) (fun _ => Finset (Fin n × V)) (Alg1State n V)}
    {mv : Option (Finset (Fin n × V))} {dec : Option V} {iv : Option V}
    {rs : Option (Finset (Fin n × V))} (h : A1Local t σ os v tk st mv dec iv rs) :
    A1Local t σ os' v tk st mv dec iv rs := by
  rcases h with h | h | h | ⟨h1, idx, acc, h2, h3, h4, h5, h6, hacc⟩ |
      ⟨h1, h2, h3, h4, h5, w, h6, hw⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, idx, acc, h2, h3, h4, h5, h6,
      fun j S hj => hle j S (hacc j S hj)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, h5, w, h6, chosenView_mono hle hw⟩)))

/-- A published `VIEW` entry is the publisher's returned view. -/
theorem a1_mem_resp {inp : Fin n → V} {C : Alg1Config n V} {tk : Fin n → Bool}
    (hC : A1Inv t σ inp C tk) {j : Fin n} {S : Finset (Fin n × V)} (h : C.mem () j = some S) :
    (C.oracle ()).resp j = some S := by
  rcases hC j with ⟨-, -, -, -, hm, -⟩ | ⟨-, -, -, -, hm, -⟩ | ⟨-, -, -, -, -, hm, -⟩ |
      ⟨-, -, -, -, -, -, hm, -⟩ | ⟨-, -, -, -, hm, -⟩
  · rw [hm] at h; cases h
  · rw [hm] at h; cases h
  · rw [hm] at h; cases h
  · rw [← hm]; exact h
  · rw [← hm]; exact h

/-- The `k`-IS contract only responds to processes without a response. -/
theorem kis_allowed_resp_none {k : ℕ} :
    ∀ o os p out, (kisOracleSpec n k Unit V).Allowed o os p out → os.resp p = none :=
  fun _ _ _ _ h => h.2.1

/-- The decision taken by a complete collect is a chosen view. -/
theorem a1_chosen_of_collect {k : ℕ} {os : OracleState n V (Finset (Fin n × V))}
    (hCI : IsValidKIS k os.toKISRun) {acc : Fin n → Option (Finset (Fin n × V))}
    (hacc : AccOK os acc) (hc : n - t ≤ collCount acc) {w : Finset (Fin n × V)}
    (hb : bestUpTo acc n = some w) : ChosenView t os.toKISRun w := by
  obtain ⟨⟨j0, hj0⟩, hmin⟩ := bestUpTo_spec acc n w hb
  refine ⟨Finset.univ.filter fun j => (acc j).isSome, hc, ⟨j0, hacc j0 w hj0⟩, fun j hj => ?_⟩
  obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj).2
  exact ⟨S, hacc j S hS, subset_of_card_le hCI (hacc j0 w hj0) (hacc j S hS)
    (hmin j j.isLt S hS)⟩

/-- One valid step preserves the per-process invariant of the actor. -/
theorem a1Local_step_self {k : ℕ} (inp : Fin n → V) (C : Alg1Config n V) (tk : Fin n → Bool)
    (hC : A1Inv t σ inp C tk) (hCI : IsValidKIS k (C.oracle ()).toKISRun)
    (e : StepEvent n Unit (fun _ => Finset (Fin n × V)))
    (hV : StepValid (kisOracleSpec n k Unit V) C e) (p : Fin n) (hact : e.actor = p) :
    A1Local t σ ((stepConfig (alg1 n t V σ) C e).oracle ()) (inp p) true
      ((stepConfig (alg1 n t V σ) C e).proc p) ((stepConfig (alg1 n t V σ) C e).mem () p)
      ((stepConfig (alg1 n t V σ) C e).decided p)
      (((stepConfig (alg1 n t V σ) C e).oracle ()).invoked p)
      (((stepConfig (alg1 n t V σ) C e).oracle ()).resp p) := by
  have hle := resp_mono_of_allowed (alg1 n t V σ) _ kis_allowed_resp_none C e hV ()
  cases e with
  | oracleStep o a out =>
      dsimp only [StepEvent.actor] at hact; subst hact
      obtain ⟨arg, k', hk, hA⟩ := hV
      rcases hC a with ⟨-, hP, -⟩ | ⟨-, hP, hI, hR, hM, hD⟩ | ⟨-, S, hP, -⟩ |
          ⟨-, idx, acc, hP, -⟩ | ⟨-, hP | hP, -⟩ <;> rw [hP] at hk <;> try cases hk
      rw [stepConfig_oracleStep_waiting _ _ hP]
      refine Or.inr (Or.inr (Or.inl ⟨rfl, out, ?_, ?_, ?_, hM, hD⟩)) <;>
        simp [OracleState.withResp, hI]
  | procStep a =>
      dsimp only [StepEvent.actor] at hact; subst hact
      rcases hC a with ⟨-, hP, hI, hR, hM, hD⟩ | ⟨-, hP, hI, hR, hM, hD⟩ |
          ⟨-, S, hP, hI, hR, hM, hD⟩ | ⟨-, idx, acc, hP, hI, hR, hM, hD, hacc⟩ |
          ⟨-, hP | hP, hI, hR, hM, w, hD, hw⟩
      · rw [stepConfig_procStep_running _ _ hP]
        refine Or.inr (Or.inl ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩) <;>
          simp [execAction, alg1, hI, hR, hM, hD, OracleState.withInvoked]
      · rw [stepConfig_procStep_of_not_running _ _ (fun s h => by rw [hP] at h; cases h)]
        exact Or.inr (Or.inl ⟨rfl, hP, hI, hR, hM, hD⟩)
      · rw [stepConfig_procStep_running _ _ hP]
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 0, fun _ => none, ?_, ?_, ?_, ?_, ?_,
          fun j S hj => by simp at hj⟩))) <;> simp [execAction, alg1, hI, hR, hD]
      · rw [stepConfig_procStep_running _ _ hP]
        by_cases hidx : idx < n
        · rw [alg1_step_coll_lt a acc hidx]
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, idx + 1,
            Function.update acc ⟨idx, hidx⟩ (C.mem () ⟨idx, hidx⟩), ?_, ?_, ?_, ?_, ?_,
            fun j (S : Finset (Fin n × V)) hj => ?_⟩))) <;>
            simp only [execAction, ↓reduceIte, hI, hR, hM, hD]
          by_cases hjx : j = ⟨idx, hidx⟩
          · subst hjx
            simp only [Function.update_self] at hj
            exact a1_mem_resp hC hj
          · rw [Function.update_of_ne hjx] at hj
            exact hacc j S hj
        · by_cases hdec : ∃ w, n - t ≤ collCount acc ∧ bestUpTo acc n = some w
          · obtain ⟨w, hc, hb⟩ := hdec
            rw [alg1_step_coll_dec a hidx hc hb]
            refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ?_, ?_, ?_, ?_, w, ?_,
              a1_chosen_of_collect hCI hacc hc hb⟩))) <;>
              simp [execAction, hI, hR, hM, hD]
          · rw [alg1_step_coll_restart a hidx (fun w h => hdec ⟨w, h⟩)]
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 0, fun _ => none, ?_, ?_, ?_, ?_, ?_,
              fun j S hj => by simp at hj⟩))) <;> simp [execAction, hI, hR, hM, hD]
      · rw [stepConfig_procStep_running _ _ hP]
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ?_, ?_, ?_, ?_, w, ?_, hw⟩))) <;>
          simp [execAction, alg1, hI, hR, hM, hD]
      · rw [stepConfig_procStep_of_not_running _ _ (fun s h => by rw [hP] at h; cases h)]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr hP, hI, hR, hM, w, hD, hw⟩)))

/-- The invariant of Algorithm 1 holds along every valid run. -/
theorem a1Inv_cfgAt {k : ℕ} (inp : Fin n → V)
    (sched : ℕ → StepEvent n Unit (fun _ => Finset (Fin n × V)))
    (hV : ValidInfRun (alg1 n t V σ) (kisOracleSpec n k Unit V)
      (initCARWConfig (alg1 n t V σ) inp) sched) :
    ∀ m, A1Inv t σ inp (cfgAt (alg1 n t V σ) (initCARWConfig (alg1 n t V σ) inp) sched m)
      (hasTakenStepBefore sched m)
  | 0 => fun p => by
      rw [hasTakenStepBefore_zero]
      exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | m + 1 => fun p => by
      have ih := a1Inv_cfgAt inp sched hV m
      have hCI := configInv_cfgAt (alg1 n t V σ) (kisOracleSpec n k Unit V)
        (init_configInv _ _ inp) hV m ()
      by_cases hact : (sched m).actor = p
      · have htk : hasTakenStepBefore sched (m + 1) p = true := by
          rw [hasTakenStepBefore_succ]
          generalize hsm : sched m = e at hact
          cases e with
          | procStep a => exact Or.inr (by dsimp only [StepEvent.actor] at hact; rw [hact])
          | oracleStep o a out =>
              dsimp only [StepEvent.actor] at hact; subst hact
              left
              obtain ⟨arg, k', hk, -⟩ := hsm ▸ hV m
              rcases ih a with ⟨-, hP, -⟩ | ⟨htk, -⟩ | ⟨-, S, hP, -⟩ | ⟨-, idx, acc, hP, -⟩ |
                  ⟨-, hP | hP, -⟩ <;> first | exact htk | (rw [hP] at hk; cases hk)
        rw [htk]
        exact a1Local_step_self inp _ _ ih hCI (sched m) (hV m) p hact
      · have hne : ¬ sched m = .procStep p := fun he => hact (by rw [he]; rfl)
        have htk : hasTakenStepBefore sched (m + 1) p = hasTakenStepBefore sched m p :=
          Bool.eq_iff_iff.mpr ((hasTakenStepBefore_succ sched m p).trans (or_iff_left hne))
        rw [htk]
        obtain ⟨hdec, hmem, hinv, hresp⟩ := stepConfig_local_of_ne (alg1 n t V σ) _ (sched m) hact
        have hle := resp_mono_of_allowed (alg1 n t V σ) _ kis_allowed_resp_none _ (sched m)
          (hV m) ()
        show A1Local t σ ((stepConfig (alg1 n t V σ) _ (sched m)).oracle ()) (inp p) _
          ((stepConfig (alg1 n t V σ) _ (sched m)).proc p)
          ((stepConfig (alg1 n t V σ) _ (sched m)).mem () p)
          ((stepConfig (alg1 n t V σ) _ (sched m)).decided p)
          (((stepConfig (alg1 n t V σ) _ (sched m)).oracle ()).invoked p)
          (((stepConfig (alg1 n t V σ) _ (sched m)).oracle ()).resp p)
        rw [stepConfig_proc_of_ne _ _ _ hact, hdec, hmem, hinv, hresp]
        exact a1Local_mono hle (ih p)

/-- A collect step never writes a register. -/
theorem alg1_step_coll_not_write (p : Fin n) (idx : ℕ) (acc : Fin n → Option (Finset (Fin n × V)))
    (r : Unit) (v : Option (Finset (Fin n × V))) (next : Alg1State n V) :
    (alg1 n t V σ).step p (.coll idx acc) ≠ .writeSWMR r v next := by
  by_cases hidx : idx < n
  · rw [alg1_step_coll_lt p acc hidx]; simp
  · by_cases hdec : ∃ w, n - t ≤ collCount acc ∧ bestUpTo acc n = some w
    · obtain ⟨w, hc, hb⟩ := hdec
      rw [alg1_step_coll_dec p hidx hc hb]; simp
    · rw [alg1_step_coll_restart p hidx (fun w h => hdec ⟨w, h⟩)]; simp

end Alg1

/-! ## Section 4: Theorem 4 and Corollary 1 -/

section Theorem4

variable {n t : ℕ} {V : Type}

/-- **Termination of Algorithm 1.** Every correct process invokes the `k`-IS object; once at
least `n - t ≥ n - k` processes have invoked it, every correct process gets its view and
publishes it; after all correct processes have published, the next full collect of a correct
process sees at least `n - t` views and decides. -/
theorem theorem4_termination [DecidableEq V] {k : ℕ} (σ : ViewSelector n V) (htk : t ≤ k)
    (inp : Fin n → V) (correct : Finset (Fin n))
    (sched : ℕ → StepEvent n Unit (fun _ => Finset (Fin n × V))) (hcard : n - t ≤ correct.card)
    (hF : FairOn (alg1 n t V σ) (kisOracleSpec n k Unit V) (initCARWConfig (alg1 n t V σ) inp)
      correct sched)
    (hL : ∀ m, A1Inv t σ inp (cfgAt (alg1 n t V σ) (initCARWConfig (alg1 n t V σ) inp) sched m)
      (hasTakenStepBefore sched m))
    (p : Fin n) (hp : p ∈ correct) :
    ∃ m v, (cfgAt (alg1 n t V σ) (initCARWConfig (alg1 n t V σ) inp) sched m).decided p =
      some v := by
  classical
  -- Every correct process eventually takes a step.
  obtain ⟨M, hM⟩ := exists_common_bound (fun q m => hasTakenStepBefore sched m q = true)
    (fun q m m' h hq => hasTakenStepBefore_mono sched q h hq) correct fun q hq => by
      obtain ⟨m1, -, hs⟩ := hF.1 q hq 0
      exact ⟨m1 + 1, (hasTakenStepBefore_succ sched m1 q).mpr (Or.inr hs)⟩
  -- Every correct process eventually receives its view.
  have hRespEv : ∀ q ∈ correct, ∃ m, (((cfgAt (alg1 n t V σ) (initCARWConfig (alg1 n t V σ) inp)
      sched m).oracle ()).resp q).isSome := by
    intro q hq
    obtain ⟨m3, hm3, hcond⟩ := hF.2.1 q hq M
    have htk3 : ∀ r ∈ correct, hasTakenStepBefore sched m3 r = true := fun r hr =>
      hasTakenStepBefore_mono sched r hm3 (hM r hr)
    have hcount : n - k ≤ (Finset.univ.filter fun j => (((cfgAt (alg1 n t V σ)
        (initCARWConfig (alg1 n t V σ) inp) sched m3).oracle ()).invoked j).isSome).card := by
      refine le_trans (by omega) (le_trans hcard (Finset.card_le_card fun r hr => ?_))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hL m3 r with ⟨hf, -⟩ | ⟨-, -, hIv, -⟩ | ⟨-, -, -, hIv, -⟩ | ⟨-, -, -, -, hIv, -⟩ |
          ⟨-, -, hIv, -⟩
      · rw [htk3 r hr] at hf; cases hf
      all_goals (rw [hIv]; rfl)
    rcases hL m3 q with ⟨hf, -⟩ | ⟨-, hP, hIv, hR, -⟩ | ⟨-, S, -, -, hR, -⟩ |
        ⟨-, -, -, -, -, hR, -⟩ | ⟨-, -, -, hR, -⟩
    · rw [htk3 q hq] at hf; cases hf
    · simp only [hP] at hcond
      exact absurd ⟨by rw [hIv]; rfl, hR, hcount⟩ hcond
    · exact ⟨m3, by rw [hR]; rfl⟩
    · exact ⟨m3, hR⟩
    · exact ⟨m3, hR⟩
  -- Every correct process eventually publishes its view, and published views persist.
  have hMemEv : ∀ q ∈ correct, ∃ m, ((cfgAt (alg1 n t V σ) (initCARWConfig (alg1 n t V σ) inp)
      sched m).mem () q).isSome := by
    intro q hq
    obtain ⟨m, hm⟩ := hRespEv q hq
    rcases hL m q with ⟨-, -, -, hR, -⟩ | ⟨-, -, -, hR, -⟩ | ⟨-, S, hP, -⟩ |
        ⟨-, -, -, -, -, -, hMv, -⟩ | ⟨-, -, -, -, hMv, -⟩
    · rw [hR] at hm; cases hm
    · rw [hR] at hm; cases hm
    · obtain ⟨m4, hm4, hs4, hno⟩ := exists_first_procStep sched q m (hF.1 q hq m)
      have hP4 := proc_stable (alg1 n t V σ) _ sched q hP m4 hm4 hno
      refine ⟨m4 + 1, ?_⟩
      rw [cfgAt_succ, hs4, stepConfig_procStep_running _ _ hP4]
      simp [execAction, alg1]
    · exact ⟨m, by rw [hMv]; exact hm⟩
    · exact ⟨m, by rw [hMv]; exact hm⟩
  have hMemStable : ∀ q m m', m ≤ m' → ((cfgAt (alg1 n t V σ) (initCARWConfig (alg1 n t V σ) inp)
      sched m).mem () q).isSome → ((cfgAt (alg1 n t V σ) (initCARWConfig (alg1 n t V σ) inp)
      sched m').mem () q).isSome := by
    intro q m m' hmm' h
    induction m' with
    | zero => rw [show m = 0 by omega] at h; exact h
    | succ m' ih =>
        rcases Nat.eq_or_lt_of_le hmm' with heq | hlt
        · rw [← heq]; exact h
        have h' := ih (by omega)
        rw [cfgAt_succ, stepConfig_mem_of_not_write]
        · exact h'
        intro s hs r v next
        rcases hL m' q with ⟨-, -, -, -, hMv, -⟩ | ⟨-, -, -, -, hMv, -⟩ | ⟨-, -, -, -, -, hMv, -⟩ |
            ⟨-, idx, acc, hP, -⟩ | ⟨-, hP | hP, -⟩
        · rw [hMv] at h'; cases h'
        · rw [hMv] at h'; cases h'
        · rw [hMv] at h'; cases h'
        · rw [hP] at hs; cases hs; exact alg1_step_coll_not_write q idx acc r v next
        · rw [hP] at hs; cases hs; simp [alg1]
        · rw [hP] at hs; cases hs
  obtain ⟨M3, hM3⟩ := exists_common_bound (fun q m => ((cfgAt (alg1 n t V σ)
    (initCARWConfig (alg1 n t V σ) inp) sched m).mem () q).isSome)
    (fun q m m' h hq => hMemStable q m m' h hq) correct hMemEv
  have hfinal : ∀ m ≥ M3, ∀ q ∈ correct, ((cfgAt (alg1 n t V σ) (initCARWConfig (alg1 n t V σ) inp)
      sched m).mem () q).isSome := fun m hm q hq => hMemStable q M3 m hm (hM3 q hq)
  -- Phase B: a collect started after `M3` decides.
  have hB : ∀ m0, M3 ≤ m0 → (cfgAt (alg1 n t V σ) (initCARWConfig (alg1 n t V σ) inp) sched
      m0).proc p = .running (.coll 0 fun _ => none) → ∃ m v, (cfgAt (alg1 n t V σ)
      (initCARWConfig (alg1 n t V σ) inp) sched m).decided p = some v := by
    intro m0 hm0 hP0
    obtain ⟨m', -, hG⟩ := eventually_of_measure (alg1 n t V σ) _ sched p (hF.1 p hp)
      (fun m => ∃ v, (cfgAt (alg1 n t V σ) (initCARWConfig (alg1 n t V σ) inp) sched m).decided p =
        some v)
      (fun m s => M3 ≤ m ∧ ∃ idx acc, s = .coll idx acc ∧
        ∀ j : Fin n, j.val < idx → j ∈ correct → (acc j).isSome)
      (fun s => match s with | .coll idx _ => n - idx | _ => 0)
      (fun m m' s h ⟨hm, hq⟩ => ⟨le_trans hm h, hq⟩)
      (by
        rintro m s hs ⟨hm, idx, acc, rfl, hacc⟩ hsm
        rw [cfgAt_succ, hsm, stepConfig_procStep_running _ _ hs]
        by_cases hidx : idx < n
        · right
          refine ⟨.coll (idx + 1) (Function.update acc ⟨idx, hidx⟩ ((cfgAt (alg1 n t V σ)
            (initCARWConfig (alg1 n t V σ) inp) sched m).mem () ⟨idx, hidx⟩)), ?_,
            ⟨by omega, _, _, rfl, fun j hj hjc => ?_⟩, by dsimp only; omega⟩
          · rw [alg1_step_coll_lt p acc hidx]; simp [execAction]
          · by_cases hjx : j = ⟨idx, hidx⟩
            · subst hjx; simp only [Function.update_self]; exact hfinal m hm _ hjc
            · rw [Function.update_of_ne hjx]
              exact hacc j (by
                have : j.val ≠ idx := fun h => hjx (Fin.ext h)
                omega) hjc
        · left
          have hc : n - t ≤ collCount acc := le_trans hcard (Finset.card_le_card fun j hj =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hacc j (by have := j.isLt; omega) hj⟩)
          obtain ⟨w, hb⟩ : ∃ w, bestUpTo acc n = some w := by
            cases hb : bestUpTo acc n with
            | some w => exact ⟨w, rfl⟩
            | none =>
                have h1 := bestUpTo_eq_none acc n hb p p.isLt
                have h2 := hacc p (by have := p.isLt; omega) hp
                rw [h1] at h2
                cases h2
          rw [alg1_step_coll_dec p hidx hc hb]
          exact Option.isSome_iff_exists.mp (by simp [execAction, writeOnce_isSome]))
      _ m0 _ hP0 ⟨hm0, 0, _, rfl, fun j hj => absurd hj (by omega)⟩ rfl
    exact ⟨m', hG⟩
  -- Phase A: from any collect after `M3`, either decide or restart a collect.
  rcases hL M3 p with ⟨-, -, -, -, hMv, -⟩ | ⟨-, -, -, -, hMv, -⟩ | ⟨-, -, -, -, -, hMv, -⟩ |
      ⟨-, idx, acc, hP, -⟩ | ⟨-, -, -, -, -, w, hD, -⟩
  · have := hM3 p hp; rw [hMv] at this; cases this
  · have := hM3 p hp; rw [hMv] at this; cases this
  · have := hM3 p hp; rw [hMv] at this; cases this
  · obtain ⟨m', -, hG⟩ := eventually_of_measure (alg1 n t V σ) _ sched p (hF.1 p hp)
      (fun m => (∃ v, (cfgAt (alg1 n t V σ) (initCARWConfig (alg1 n t V σ) inp) sched m).decided p =
        some v) ∨ (M3 ≤ m ∧ (cfgAt (alg1 n t V σ) (initCARWConfig (alg1 n t V σ) inp) sched
        m).proc p = .running (.coll 0 fun _ => none)))
      (fun m s => M3 ≤ m ∧ ∃ idx acc, s = .coll idx acc)
      (fun s => match s with | .coll idx _ => n - idx | _ => 0)
      (fun m m' s h ⟨hm, hq⟩ => ⟨le_trans hm h, hq⟩)
      (by
        rintro m s hs ⟨hm, idx, acc, rfl⟩ hsm
        rw [cfgAt_succ, hsm, stepConfig_procStep_running _ _ hs]
        by_cases hidx : idx < n
        · right
          refine ⟨.coll (idx + 1) (Function.update acc ⟨idx, hidx⟩ ((cfgAt (alg1 n t V σ)
            (initCARWConfig (alg1 n t V σ) inp) sched m).mem () ⟨idx, hidx⟩)), ?_,
            ⟨by omega, _, _, rfl⟩, by dsimp only; omega⟩
          rw [alg1_step_coll_lt p acc hidx]; simp [execAction]
        · left
          by_cases hdec : ∃ w, n - t ≤ collCount acc ∧ bestUpTo acc n = some w
          · obtain ⟨w, hc, hb⟩ := hdec
            rw [alg1_step_coll_dec p hidx hc hb]
            exact Or.inl (Option.isSome_iff_exists.mp (by simp [execAction, writeOnce_isSome]))
          · rw [alg1_step_coll_restart p hidx (fun w h => hdec ⟨w, h⟩)]
            exact Or.inr ⟨by omega, by simp [execAction]⟩)
      _ M3 _ hP ⟨le_rfl, idx, acc, rfl⟩ rfl
    rcases hG with hG | ⟨hm', hP'⟩
    · exact ⟨m', hG⟩
    · exact hB m' hm' hP'
  · exact ⟨M3, _, hD⟩

/-- **Theorem 4 (`Section 4`, repaired):** Algorithm 1 solves `t`-resilient `x`-set agreement
in `CARW_{n,t}[1 ≤ t ≤ k < n - 1, k-IS]` for `x = max(1, k + t - (n - 2))`, for any decision
rule that picks a value proposed in the view (in particular the paper's smallest value,
`smallestValue`). -/
theorem theorem4_alg1_solvesXSetAgree [DecidableEq V] {k : ℕ} (σ : ViewSelector n V)
    (htk : t ≤ k) (hk : k < n - 1) :
    SolvesXSetAgree (alg1 n t V σ) (kisOracleSpec n k Unit V) t (max 1 (k + t - (n - 2))) := by
  classical
  intro inp correct sched hcard hV hF
  have hL := a1Inv_cfgAt (k := k) inp sched hV
  have hI : ∀ m, IsValidKIS k ((cfgAt (alg1 n t V σ) (initCARWConfig (alg1 n t V σ) inp) sched
      m).oracle ()).toKISRun := fun m =>
    configInv_cfgAt (alg1 n t V σ) _ (init_configInv _ _ inp) hV m ()
  refine ⟨fun p hp => ?_, fun m => ⟨?_, ?_⟩⟩
  · exact theorem4_termination σ htk inp correct sched hcard hF hL p hp
  · -- Validity.
    intro i v hv
    rcases hL m i with ⟨-, -, -, -, -, hD⟩ | ⟨-, -, -, -, -, hD⟩ | ⟨-, -, -, -, -, -, hD⟩ |
        ⟨-, -, -, -, -, -, -, hD, -⟩ | ⟨-, -, -, -, -, w, hD, hw⟩ <;>
      (change (cfgAt (alg1 n t V σ) (initCARWConfig (alg1 n t V σ) inp) sched m).decided i =
        some v at hv) <;> rw [hD] at hv <;> try cases hv
    obtain ⟨-, -, ⟨j0, hj0⟩, -⟩ := hw
    have hIm := hI m
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hIm.1.1 j0 w hj0)
    obtain ⟨j, hj⟩ := σ.sel_mem w ⟨_, hIm.1.2.1 j0 u w hu hj0⟩
    have hval := hIm.1.2.2.1 j0 w j _ hj0 hj
    refine ⟨j, ?_⟩
    rcases hL m j with ⟨-, -, hIv, -⟩ | ⟨-, -, hIv, -⟩ | ⟨-, -, -, hIv, -⟩ |
        ⟨-, -, -, -, hIv, -⟩ | ⟨-, -, hIv, -⟩ <;>
      (change ((cfgAt (alg1 n t V σ) (initCARWConfig (alg1 n t V σ) inp) sched m).oracle
        ()).invoked j = _ at hval) <;> rw [hIv] at hval <;> first | cases hval | exact hval
  · -- `x`-Agreement via the combinatorial core.
    let os := (cfgAt (alg1 n t V σ) (initCARWConfig (alg1 n t V σ) inp) sched m).oracle ()
    let W := (Finset.univ.image fun j => (os.resp j).getD ∅).filter
      fun w => ChosenView t os.toKISRun w
    refine ⟨W.image σ.sel, le_trans Finset.card_image_le
      (theorem4_core (by omega) (hI m) W fun w hw => (Finset.mem_filter.mp hw).2), ?_⟩
    intro i v hv
    rcases hL m i with ⟨-, -, -, -, -, hD⟩ | ⟨-, -, -, -, -, hD⟩ | ⟨-, -, -, -, -, -, hD⟩ |
        ⟨-, -, -, -, -, -, -, hD, -⟩ | ⟨-, -, -, -, -, w, hD, hw⟩ <;>
      (change (cfgAt (alg1 n t V σ) (initCARWConfig (alg1 n t V σ) inp) sched m).decided i =
        some v at hv) <;> rw [hD] at hv <;> try cases hv
    obtain ⟨-, -, ⟨j0, hj0⟩, -⟩ := id hw
    refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j0,
      Finset.mem_univ _, ?_⟩, hw⟩, rfl⟩
    rw [show os.resp j0 = some w from hj0]
    rfl

/-- **Corollary 1 (`Section 4`):** Algorithm 1 solves consensus in
`CARW_{n,t}[1 ≤ t < n / 2, t ≤ k ≤ (n - 1) - t, k-IS]` (the case `x = 1` of Theorem 4). -/
theorem corollary1_alg1_solvesConsensus [DecidableEq V] {k : ℕ} (σ : ViewSelector n V)
    (ht1 : 1 ≤ t) (ht : 2 * t < n) (htk : t ≤ k) (hk : k ≤ n - 1 - t) :
    SolvesConsensus (alg1 n t V σ) (kisOracleSpec n k Unit V) t := by
  have h := theorem4_alg1_solvesXSetAgree (k := k) σ htk (by omega)
  have hx : max 1 (k + t - (n - 2)) = 1 := Nat.max_eq_left (by omega)
  rw [hx] at h
  exact h

end Theorem4

/-! ## Section 5: Algorithm 2 (Consensus plus `IS` to `k`-IS) -/

/-- Local state of Algorithm 2 for a process with input `v`. -/
inductive Alg2State (n : ℕ) (V : Type) where
  -- Line 1: about to write `REG[i] := v`.
  | start (v : V)
  -- Lines 2–3: collecting `REG[0..n-1]`.
  | coll (v : V) (idx : ℕ) (acc : Fin n → Option V)
  -- Line 5: holding the consensus decision `d`.
  | gotCons (v : V) (d : Finset (Fin n × V))
  -- Line 8: holding the consensus decision `d` and the `IS` view `aux`.
  | gotIS (d aux : Finset (Fin n × V))
  -- Returned; the next step halts.
  | fin

/-- Pairs `(j, acc j)` of the non-`⊥` entries of a collect. -/
def pairsOf {n : ℕ} {V : Type} [DecidableEq V] (acc : Fin n → Option V) (dflt : V) :
    Finset (Fin n × V) :=
  (Finset.univ.filter fun j => (acc j).isSome).image fun j => (j, (acc j).getD dflt)

/-- **Algorithm 2:** `REG[i] := v`; collect `REG` until at least `n - k` entries are
non-`⊥`; propose the collected pairs to `CONS`; return the decision `d` if it contains
`(i, v)`, and otherwise return `d ∪ IS.write_snapshot(v)`. The `IS` object is wait-free. -/
def alg2 (n k : ℕ) (V : Type) [DecidableEq V] :
    HostAlgo n Unit (Option V) Unit Unit (fun _ => Finset (Fin n × V))
      (fun _ => Finset (Fin n × V)) (Alg2State n V) V (Finset (Fin n × V)) V where
  initMem _ _ := none
  init _ v := .start v
  step p
    | .start v => .writeSWMR () (some v) (.coll v 0 fun _ => none)
    | .coll v idx acc =>
        if h : idx < n then
          .readSWMR () ⟨idx, h⟩ fun rv => .coll v (idx + 1) (Function.update acc ⟨idx, h⟩ rv)
        else if n - k ≤ collCount acc then
          .invokeOracle (.inl ()) (pairsOf acc v) fun d => .gotCons v d
        else .localStep (.coll v 0 fun _ => none)
    | .gotCons v d =>
        if (p, v) ∈ d then .decide d .fin
        else .invokeOracle (.inr ()) v fun aux => .gotIS d aux
    | .gotIS d aux => .decide (d ∪ aux) .fin
    | .fin => .done

/-- Oracle contract of Algorithm 2: one consensus object and one wait-free `IS` object. -/
noncomputable abbrev alg2Spec (n : ℕ) (V : Type) :
    OracleSpec n (Unit ⊕ Unit) (Sum.elim (fun _ => Finset (Fin n × V)) (fun _ => V))
      (Sum.elim (fun _ => Finset (Fin n × V)) (fun _ => Finset (Fin n × V))) :=
  sumOracleSpec (consOracleSpec n Unit (Finset (Fin n × V))) (isOracleSpec n Unit V)

/-- Configurations of Algorithm 2. -/
abbrev Alg2Config (n : ℕ) (V : Type) : Type :=
  HostConfig n Unit (Option V) Unit Unit (fun _ => Finset (Fin n × V))
    (fun _ => Finset (Fin n × V)) (Alg2State n V) (Finset (Fin n × V)) V

section Alg2

variable {n k : ℕ} {V : Type} [DecidableEq V]

/-- Membership in the collected pairs. -/
theorem mem_pairsOf {acc : Fin n → Option V} {dflt : V} {j : Fin n} {u : V} :
    (j, u) ∈ pairsOf acc dflt ↔ acc j = some u := by
  constructor
  · intro h
    obtain ⟨q, hq, hEq⟩ := Finset.mem_image.mp h
    obtain ⟨uq, huq⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hq).2
    simp only [huq, Option.getD_some, Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact huq
  · intro h
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; rfl⟩,
      by rw [h]; rfl⟩

/-- The collected pairs have one pair per non-`⊥` entry. -/
theorem card_pairsOf (acc : Fin n → Option V) (dflt : V) :
    (pairsOf acc dflt).card = collCount acc := by
  apply Finset.card_image_of_injOn
  intro a _ b _ hEq
  exact congrArg Prod.fst hEq

/-- Collect-step characterizations of Algorithm 2. -/
theorem alg2_step_coll_lt (p : Fin n) (v : V) {idx : ℕ} (acc : Fin n → Option V) (h : idx < n) :
    (alg2 n k V).step p (.coll v idx acc) =
      .readSWMR () ⟨idx, h⟩ fun rv => .coll v (idx + 1) (Function.update acc ⟨idx, h⟩ rv) := by
  simp [alg2, h]

/-- A complete collect with at least `n - k` entries proposes to consensus. -/
theorem alg2_step_coll_prop (p : Fin n) (v : V) {idx : ℕ} {acc : Fin n → Option V}
    (h : ¬ idx < n) (hc : n - k ≤ collCount acc) :
    (alg2 n k V).step p (.coll v idx acc) =
      .invokeOracle (.inl ()) (pairsOf acc v) fun d => .gotCons v d := by
  simp only [alg2, h, ↓reduceDIte, hc, ↓reduceIte]

/-- Any other complete collect restarts. -/
theorem alg2_step_coll_restart (p : Fin n) (v : V) {idx : ℕ} {acc : Fin n → Option V}
    (h : ¬ idx < n) (hc : ¬ n - k ≤ collCount acc) :
    (alg2 n k V).step p (.coll v idx acc) = .localStep (.coll v 0 fun _ => none) := by
  simp only [alg2, h, ↓reduceDIte, hc, ↓reduceIte]

/-- Pairs that are inputs of processes that have taken a step. -/
def PairsOK (inp : Fin n → V) (tkf : Fin n → Bool) (D : Finset (Fin n × V)) : Prop :=
  ∀ j u, (j, u) ∈ D → u = inp j ∧ tkf j = true

/-- Collect entries are inputs of processes that have taken a step. -/
def Acc2OK (inp : Fin n → V) (tkf : Fin n → Bool) (acc : Fin n → Option V) : Prop :=
  ∀ j u, acc j = some u → u = inp j ∧ tkf j = true

/-- Per-process invariant of Algorithm 2 on the local components of process `p`: status `st`,
register `mv = REG[p]`, decision `dec`, consensus invocation `ci` and response `cr`, and `IS`
invocation `ii` and response `ir`. The flags `tkf` record which processes have taken a step. -/
def A2Local (k : ℕ) (inp : Fin n → V) (tkf : Fin n → Bool) (p : Fin n) (tk : Bool)
    (st : ProcStatus (Unit ⊕ Unit) (Sum.elim (fun _ => Finset (Fin n × V)) (fun _ => V))
      (Sum.elim (fun _ => Finset (Fin n × V)) (fun _ => Finset (Fin n × V))) (Alg2State n V))
    (mv : Option V) (dec : Option (Finset (Fin n × V))) (ci cr : Option (Finset (Fin n × V)))
    (ii : Option V) (ir : Option (Finset (Fin n × V))) : Prop :=
  (tk = false ∧ st = .running (.start (inp p)) ∧ mv = none ∧ dec = none ∧ ci = none ∧
    cr = none ∧ ii = none ∧ ir = none) ∨
  (tk = true ∧ (∃ idx acc, st = .running (.coll (inp p) idx acc) ∧ Acc2OK inp tkf acc) ∧
    mv = some (inp p) ∧ dec = none ∧ ci = none ∧ cr = none ∧ ii = none ∧ ir = none) ∨
  (tk = true ∧ mv = some (inp p) ∧ (∃ aux, ci = some aux ∧ n - k ≤ aux.card ∧ PairsOK inp tkf aux) ∧
    ((st = .waiting (.inl ()) (ci.getD ∅) (fun d => .gotCons (inp p) d) ∧ dec = none ∧
      cr = none ∧ ii = none ∧ ir = none) ∨
    ∃ d, cr = some d ∧
      ((st = .running (.gotCons (inp p) d) ∧ dec = none ∧ ii = none ∧ ir = none) ∨
      ((p, inp p) ∉ d ∧ st = .waiting (.inr ()) (inp p) (fun aux => .gotIS d aux) ∧
        dec = none ∧ ii = some (inp p) ∧ ir = none) ∨
      ((p, inp p) ∉ d ∧ ∃ aux, st = .running (.gotIS d aux) ∧ dec = none ∧
        ii = some (inp p) ∧ ir = some aux) ∨
      ((st = .running .fin ∨ st = .halted) ∧
        (((p, inp p) ∈ d ∧ dec = some d ∧ ii = none) ∨
        ((p, inp p) ∉ d ∧ ii = some (inp p) ∧ ∃ aux, ir = some aux ∧ dec = some (d ∪ aux)))))))

/-- Configuration-level invariant of Algorithm 2. -/
def A2Inv (k : ℕ) (inp : Fin n → V) (C : Alg2Config n V) (tk : Fin n → Bool) : Prop :=
  ∀ p, A2Local k inp tk p (tk p) (C.proc p) (C.mem () p) (C.decided p)
    ((C.oracle (.inl ())).invoked p) ((C.oracle (.inl ())).resp p)
    ((C.oracle (.inr ())).invoked p) ((C.oracle (.inr ())).resp p)

/-- The per-process invariant is monotone in the "has taken a step" flags of the others. -/
theorem a2Local_mono {inp : Fin n → V} {tkf tkf' : Fin n → Bool}
    (hle : ∀ j, tkf j = true → tkf' j = true) {p : Fin n} {tk : Bool}
    {st : ProcStatus (Unit ⊕ Unit) (Sum.elim (fun _ => Finset (Fin n × V)) (fun _ => V))
      (Sum.elim (fun _ => Finset (Fin n × V)) (fun _ => Finset (Fin n × V))) (Alg2State n V)}
    {mv : Option V} {dec ci cr : Option (Finset (Fin n × V))} {ii : Option V}
    {ir : Option (Finset (Fin n × V))} (h : A2Local k inp tkf p tk st mv dec ci cr ii ir) :
    A2Local k inp tkf' p tk st mv dec ci cr ii ir := by
  rcases h with h | ⟨h1, ⟨idx, acc, hst, hacc⟩, h2⟩ | ⟨h1, h2, ⟨aux, h3, h4, h5⟩, h6⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h1, ⟨idx, acc, hst, fun j u hj => ⟨(hacc j u hj).1,
      hle j (hacc j u hj).2⟩⟩, h2⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, ⟨aux, h3, h4, fun j u hj => ⟨(h5 j u hj).1,
      hle j (h5 j u hj).2⟩⟩, h6⟩)

/-- A written `REG` entry is the writer's input, and the writer has taken a step. -/
theorem a2_mem {inp : Fin n → V} {C : Alg2Config n V} {tk : Fin n → Bool} (hC : A2Inv k inp C tk)
    {j : Fin n} {u : V} (h : C.mem () j = some u) : u = inp j ∧ tk j = true := by
  rcases hC j with ⟨-, -, hm, -⟩ | ⟨htk, -, hm, -⟩ | ⟨htk, hm, -⟩ <;> rw [hm] at h
  · cases h
  · exact ⟨(Option.some.inj h).symm, htk⟩
  · exact ⟨(Option.some.inj h).symm, htk⟩

omit [DecidableEq V] in
/-- Both contracts of Algorithm 2 only respond to processes without a response. -/
theorem alg2_allowed_resp_none :
    ∀ o os p out, (alg2Spec n V).Allowed o os p out → os.resp p = none
  | .inl _, _, _, _, h => h.2.1
  | .inr _, _, _, _, h => h.2.1

/-- One valid step preserves the per-process invariant of the actor. -/
theorem a2Local_step_self (inp : Fin n → V) (C : Alg2Config n V) (tk : Fin n → Bool)
    (hC : A2Inv k inp C tk)
    (e : StepEvent n (Unit ⊕ Unit) (Sum.elim (fun _ => Finset (Fin n × V))
      (fun _ => Finset (Fin n × V))))
    (hV : StepValid (alg2Spec n V) C e) (p : Fin n) (hact : e.actor = p) :
    A2Local k inp tk p true ((stepConfig (alg2 n k V) C e).proc p)
      ((stepConfig (alg2 n k V) C e).mem () p) ((stepConfig (alg2 n k V) C e).decided p)
      (((stepConfig (alg2 n k V) C e).oracle (.inl ())).invoked p)
      (((stepConfig (alg2 n k V) C e).oracle (.inl ())).resp p)
      (((stepConfig (alg2 n k V) C e).oracle (.inr ())).invoked p)
      (((stepConfig (alg2 n k V) C e).oracle (.inr ())).resp p) := by
  cases e with
  | oracleStep o a out =>
      dsimp only [StepEvent.actor] at hact; subst hact
      obtain ⟨arg, k', hk, -⟩ := hV
      rcases hC a with ⟨-, hst, -⟩ | ⟨-, ⟨idx, acc, hst, -⟩, -⟩ |
          ⟨-, hm, hci, ⟨hst, hd, hcr, hii, hir⟩ | ⟨d, hcr, ⟨hst, -⟩ | ⟨hnot, hst, hd, hii, hir⟩ |
            ⟨-, aux', hst, -⟩ | ⟨hst | hst, -⟩⟩⟩ <;>
        rw [hst] at hk <;> try cases hk
      · rw [stepConfig_oracleStep_waiting _ _ hst]
        obtain ⟨aux, h1, h2, h3⟩ := hci
        refine Or.inr (Or.inr ⟨rfl, ?_, ⟨aux, ?_, h2, h3⟩, Or.inr ⟨out, ?_, Or.inl
          ⟨?_, ?_, ?_, ?_⟩⟩⟩)
        all_goals simp [OracleState.withResp, hm, hd, hii, hir, h1]
      · rw [stepConfig_oracleStep_waiting _ _ hst]
        obtain ⟨aux, h1, h2, h3⟩ := hci
        refine Or.inr (Or.inr ⟨rfl, ?_, ⟨aux, ?_, h2, h3⟩, Or.inr ⟨d, ?_, Or.inr (Or.inr (Or.inl
          ⟨hnot, out, ?_, ?_, ?_, ?_⟩))⟩⟩)
        all_goals simp [OracleState.withResp, hm, hd, hii, h1, hcr]
  | procStep a =>
      dsimp only [StepEvent.actor] at hact; subst hact
      rcases hC a with ⟨-, hst, hm, hd, hci, hcr, hii, hir⟩ |
          ⟨-, ⟨idx, acc, hst, hacc⟩, hm, hd, hci, hcr, hii, hir⟩ |
          ⟨-, hm, ⟨aux, hci, haux, hpok⟩, ⟨hst, hd, hcr, hii, hir⟩ | ⟨d, hcr, ⟨hst, hd, hii, hir⟩ |
            ⟨hnot, hst, hd, hii, hir⟩ | ⟨hnot, aux', hst, hd, hii, hir⟩ | ⟨hst | hst, hfin⟩⟩⟩
      · rw [stepConfig_procStep_running _ _ hst]
        refine Or.inr (Or.inl ⟨rfl, ⟨0, fun _ => none, ?_, fun j u hj => by simp at hj⟩,
          ?_, ?_, ?_, ?_, ?_, ?_⟩) <;> simp [execAction, alg2, hd, hci, hcr, hii, hir]
      · rw [stepConfig_procStep_running _ _ hst]
        by_cases hidx : idx < n
        · rw [alg2_step_coll_lt a _ acc hidx]
          have hacc' : Acc2OK inp tk (Function.update acc ⟨idx, hidx⟩ (C.mem () ⟨idx, hidx⟩)) := by
            intro j u hj
            by_cases hjx : j = ⟨idx, hidx⟩
            · subst hjx
              simp only [Function.update_self] at hj
              exact a2_mem hC hj
            · rw [Function.update_of_ne hjx] at hj
              exact hacc j u hj
          refine Or.inr (Or.inl ⟨rfl, ⟨idx + 1, _, ?_, hacc'⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩) <;>
            simp only [execAction, ↓reduceIte, hm, hd, hci, hcr, hii, hir]
        · by_cases hc : n - k ≤ collCount acc
          · rw [alg2_step_coll_prop a _ hidx hc]
            have hcard : n - k ≤ (pairsOf acc (inp a)).card := by rw [card_pairsOf]; exact hc
            have hpok : PairsOK inp tk (pairsOf acc (inp a)) := fun j u hj =>
              hacc j u (mem_pairsOf.mp hj)
            refine Or.inr (Or.inr ⟨rfl, ?_, ⟨pairsOf acc (inp a), ?_, hcard, hpok⟩,
              Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩⟩)
            all_goals simp [execAction, hm, hd, hci, hcr, hii, hir, OracleState.withInvoked]
          · rw [alg2_step_coll_restart a _ hidx hc]
            refine Or.inr (Or.inl ⟨rfl, ⟨0, fun _ => none, ?_, fun j u hj => by simp at hj⟩,
              ?_, ?_, ?_, ?_, ?_, ?_⟩) <;> simp [execAction, hm, hd, hci, hcr, hii, hir]
      · rw [stepConfig_procStep_of_not_running _ _ (fun s h => by rw [hst] at h; cases h)]
        exact Or.inr (Or.inr ⟨rfl, hm, ⟨aux, hci, haux, hpok⟩, Or.inl ⟨hst, hd, hcr, hii, hir⟩⟩)
      · rw [stepConfig_procStep_running _ _ hst]
        by_cases hin : (a, inp a) ∈ d
        · refine Or.inr (Or.inr ⟨rfl, ?_, ⟨aux, ?_, haux, hpok⟩, Or.inr ⟨d, ?_, Or.inr (Or.inr
            (Or.inr ⟨Or.inl ?_, Or.inl ⟨hin, ?_, ?_⟩⟩))⟩⟩) <;>
            simp [execAction, alg2, hin, hm, hd, hci, hcr, hii]
        · refine Or.inr (Or.inr ⟨rfl, ?_, ⟨aux, ?_, haux, hpok⟩, Or.inr ⟨d, ?_, Or.inr (Or.inl
            ⟨hin, ?_, ?_, ?_, ?_⟩)⟩⟩) <;>
            simp [execAction, alg2, hin, hm, hd, hci, hcr, hii, hir, OracleState.withInvoked]
      · rw [stepConfig_procStep_of_not_running _ _ (fun s h => by rw [hst] at h; cases h)]
        exact Or.inr (Or.inr ⟨rfl, hm, ⟨aux, hci, haux, hpok⟩, Or.inr ⟨d, hcr, Or.inr (Or.inl
          ⟨hnot, hst, hd, hii, hir⟩)⟩⟩)
      · rw [stepConfig_procStep_running _ _ hst]
        refine Or.inr (Or.inr ⟨rfl, ?_, ⟨aux, ?_, haux, hpok⟩, Or.inr ⟨d, ?_, Or.inr (Or.inr
          (Or.inr ⟨Or.inl ?_, Or.inr ⟨hnot, ?_, aux', ?_, ?_⟩⟩))⟩⟩) <;>
          simp [execAction, alg2, hm, hd, hci, hcr, hii, hir]
      · rw [stepConfig_procStep_running _ _ hst]
        refine Or.inr (Or.inr ⟨rfl, ?_, ⟨aux, ?_, haux, hpok⟩, Or.inr ⟨d, ?_, Or.inr (Or.inr
          (Or.inr ⟨Or.inr ?_, ?_⟩))⟩⟩)
        all_goals simp only [execAction, alg2, ↓reduceIte, hm, hci, hcr]
        rcases hfin with ⟨h1, h2, h3⟩ | ⟨h1, h2, aux2, h3, h4⟩
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr ⟨h1, h2, aux2, h3, h4⟩
      · rw [stepConfig_procStep_of_not_running _ _ (fun s h => by rw [hst] at h; cases h)]
        exact Or.inr (Or.inr ⟨rfl, hm, ⟨aux, hci, haux, hpok⟩, Or.inr ⟨d, hcr, Or.inr (Or.inr
          (Or.inr ⟨Or.inr hst, hfin⟩))⟩⟩)

/-- The invariant of Algorithm 2 holds along every valid run. -/
theorem a2Inv_cfgAt (inp : Fin n → V)
    (sched : ℕ → StepEvent n (Unit ⊕ Unit) (Sum.elim (fun _ => Finset (Fin n × V))
      (fun _ => Finset (Fin n × V))))
    (hV : ValidInfRun (alg2 n k V) (alg2Spec n V) (initCARWConfig (alg2 n k V) inp) sched) :
    ∀ m, A2Inv k inp (cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp) sched m)
      (hasTakenStepBefore sched m)
  | 0 => fun p => by
      rw [hasTakenStepBefore_zero]
      exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | m + 1 => fun p => by
      have ih := a2Inv_cfgAt inp sched hV m
      have hle : ∀ j, hasTakenStepBefore sched m j = true →
          hasTakenStepBefore sched (m + 1) j = true :=
        fun j h => hasTakenStepBefore_mono sched j (Nat.le_succ m) h
      by_cases hact : (sched m).actor = p
      · have htk : hasTakenStepBefore sched (m + 1) p = true := by
          rw [hasTakenStepBefore_succ]
          generalize hsm : sched m = e at hact
          cases e with
          | procStep a => exact Or.inr (by dsimp only [StepEvent.actor] at hact; rw [hact])
          | oracleStep o a out =>
              dsimp only [StepEvent.actor] at hact; subst hact
              left
              obtain ⟨arg, k', hk, -⟩ := hsm ▸ hV m
              rcases ih a with ⟨-, hst, -⟩ | ⟨htk, -⟩ | ⟨htk, -⟩
              · rw [hst] at hk; cases hk
              · exact htk
              · exact htk
        rw [htk]
        exact a2Local_mono hle (a2Local_step_self inp _ _ ih (sched m) (hV m) p hact)
      · have hne : ¬ sched m = .procStep p := fun he => hact (by rw [he]; rfl)
        have htk : hasTakenStepBefore sched (m + 1) p = hasTakenStepBefore sched m p :=
          Bool.eq_iff_iff.mpr ((hasTakenStepBefore_succ sched m p).trans (or_iff_left hne))
        obtain ⟨hdec, hmem, hinv, hresp⟩ := stepConfig_local_of_ne (alg2 n k V) _ (sched m) hact
        show A2Local k inp _ p _ ((stepConfig (alg2 n k V) _ (sched m)).proc p)
          ((stepConfig (alg2 n k V) _ (sched m)).mem () p)
          ((stepConfig (alg2 n k V) _ (sched m)).decided p)
          (((stepConfig (alg2 n k V) _ (sched m)).oracle (.inl ())).invoked p)
          (((stepConfig (alg2 n k V) _ (sched m)).oracle (.inl ())).resp p)
          (((stepConfig (alg2 n k V) _ (sched m)).oracle (.inr ())).invoked p)
          (((stepConfig (alg2 n k V) _ (sched m)).oracle (.inr ())).resp p)
        rw [htk, stepConfig_proc_of_ne _ _ _ hact, hdec, hmem, hinv, hresp, hinv, hresp]
        exact a2Local_mono hle (ih p)

/-- Shape of a returned view of Algorithm 2: the consensus decision `d` (when it contains the
caller's pair, lines 5–6), or `d` joined with the caller's `IS` view (lines 7–9). -/
theorem a2_decided {inp : Fin n → V} {C : Alg2Config n V} {tk : Fin n → Bool}
    (hC : A2Inv k inp C tk) {p : Fin n} {S : Finset (Fin n × V)} (h : C.decided p = some S) :
    tk p = true ∧ ∃ d : Finset (Fin n × V), (C.oracle (.inl ())).resp p = some d ∧
      (((p, inp p) ∈ d ∧ d = S) ∨ ((p, inp p) ∉ d ∧ (C.oracle (.inr ())).invoked p = some (inp p) ∧
        ∃ aux : Finset (Fin n × V), (C.oracle (.inr ())).resp p = some aux ∧ S = d ∪ aux)) := by
  rcases hC p with ⟨-, -, -, hd, -⟩ | ⟨-, -, -, hd, -⟩ |
      ⟨htk, -, -, ⟨-, hd, -⟩ | ⟨d, hcr, ⟨-, hd, -⟩ | ⟨-, -, hd, -⟩ | ⟨-, -, -, hd, -⟩ |
        ⟨-, ⟨hin, hd, -⟩ | ⟨hnot, hii, aux, hir, hd⟩⟩⟩⟩ <;> rw [hd] at h <;> try (cases h; done)
  · exact ⟨htk, d, hcr, Or.inl ⟨hin, Option.some.inj h⟩⟩
  · exact ⟨htk, d, hcr, Or.inr ⟨hnot, hii, aux, hir, (Option.some.inj h).symm⟩⟩

/-- **`k`-IS safety of Algorithm 2** at every reachable configuration. -/
theorem a2_safety {inp : Fin n → V} {C : Alg2Config n V} {tk : Fin n → Bool}
    (hC : A2Inv k inp C tk) (hCI : ConfigInv (alg2Spec n V) C) :
    IsValidKIS k { invoked := fun p => if tk p = true then some (inp p) else none
                   view := C.decided } := by
  have hCons := hCI (.inl ())
  have hIS : IsValidIS (C.oracle (.inr ())).toKISRun := hCI (.inr ())
  -- Consensus decisions are proposed sets: large and made of inputs of stepped processes.
  have hF1 : ∀ q d, (C.oracle (.inl ())).resp q = some d → n - k ≤ d.card ∧ PairsOK inp tk d := by
    intro q d hd
    obtain ⟨j, hj⟩ := hCons.1 q d hd
    rcases hC j with ⟨-, -, -, -, hci, -⟩ | ⟨-, -, -, -, hci, -⟩ | ⟨-, -, ⟨aux, hci, h1, h2⟩, -⟩ <;>
      rw [hci] at hj <;> try cases hj
    exact ⟨h1, h2⟩
  have hF2 : ∀ q q' d d', (C.oracle (.inl ())).resp q = some d →
      (C.oracle (.inl ())).resp q' = some d' → d = d' := fun q q' d d' h h' => hCons.2 q q' d d' h h'
  have hF3 : ∀ j u, (C.oracle (.inr ())).invoked j = some u → u = inp j ∧ tk j = true := by
    intro j u hj
    rcases hC j with ⟨-, -, -, -, -, -, hii, -⟩ | ⟨-, -, -, -, -, -, hii, -⟩ |
        ⟨htk, -, -, ⟨-, -, -, hii, -⟩ | ⟨d, -, ⟨-, -, hii, -⟩ | ⟨-, -, -, hii, -⟩ |
          ⟨-, -, -, -, hii, -⟩ | ⟨-, ⟨-, -, hii⟩ | ⟨-, hii, -⟩⟩⟩⟩ <;>
      rw [hii] at hj <;> first | exact ⟨(Option.some.inj hj).symm, htk⟩ | cases hj
  have hvalid : ∀ i S j u, C.decided i = some S → (j, u) ∈ S → u = inp j ∧ tk j = true := by
    intro i S j u hS hju
    obtain ⟨-, d, hcr, ⟨-, rfl⟩ | ⟨-, -, aux, hir, rfl⟩⟩ := a2_decided hC hS
    · exact (hF1 i d hcr).2 j u hju
    · rcases Finset.mem_union.mp hju with h | h
      · exact (hF1 i d hcr).2 j u h
      · exact hF3 j u (hIS.2.2.1 i aux j u hir h)
  refine ⟨⟨fun i S hS => ?_, fun i v S hi hS => ?_, fun i S j u hS hju => ?_,
    fun i j Si Sj hSi hSj => ?_, fun i j Si Sj u hSi hSj hiu => ?_⟩, fun i S hS => ?_⟩
  · dsimp only at hS ⊢
    rw [(a2_decided hC hS).1]; rfl
  · dsimp only at hi hS
    have htk := (a2_decided hC hS).1
    rw [htk] at hi
    simp only [↓reduceIte, Option.some.injEq] at hi
    subst hi
    obtain ⟨-, d, hcr, ⟨hin, rfl⟩ | ⟨-, hii, aux, hir, rfl⟩⟩ := a2_decided hC hS
    · exact hin
    · exact Finset.mem_union_right _ (hIS.2.1 i (inp i) aux hii hir)
  · dsimp only at hS ⊢
    obtain ⟨rfl, htk⟩ := hvalid i S j u hS hju
    rw [htk]; rfl
  · dsimp only at hSi hSj
    obtain ⟨-, di, hci, ⟨-, rfl⟩ | ⟨-, -, auxi, hiri, rfl⟩⟩ := a2_decided hC hSi <;>
    obtain ⟨-, dj, hcj, ⟨-, rfl⟩ | ⟨-, -, auxj, hirj, rfl⟩⟩ := a2_decided hC hSj <;>
    obtain rfl := hF2 i j di dj hci hcj
    · exact Or.inl Finset.Subset.rfl
    · exact Or.inl Finset.subset_union_left
    · exact Or.inr Finset.subset_union_left
    · rcases hIS.2.2.2.1 i j auxi auxj hiri hirj with h | h
      · exact Or.inl (Finset.union_subset_union Finset.Subset.rfl h)
      · exact Or.inr (Finset.union_subset_union Finset.Subset.rfl h)
  · dsimp only at hSi hSj
    have hu := (hvalid j Sj i u hSj hiu).1
    subst hu
    obtain ⟨-, di, hci, ⟨-, rfl⟩ | ⟨hnoti, -, auxi, hiri, rfl⟩⟩ := a2_decided hC hSi <;>
    obtain ⟨-, dj, hcj, ⟨-, rfl⟩ | ⟨-, -, auxj, hirj, rfl⟩⟩ := a2_decided hC hSj <;>
    obtain rfl := hF2 i j di dj hci hcj
    · exact Finset.Subset.rfl
    · exact Finset.subset_union_left
    · exact absurd hiu hnoti
    · rcases Finset.mem_union.mp hiu with h | h
      · exact absurd h hnoti
      · exact Finset.union_subset_union Finset.Subset.rfl (hIS.2.2.2.2 i j auxi auxj _ hiri hirj h)
  · dsimp only at hS
    obtain ⟨-, d, hcr, ⟨-, rfl⟩ | ⟨-, -, aux, -, rfl⟩⟩ := a2_decided hC hS
    · exact (hF1 i d hcr).1
    · exact le_trans (hF1 i d hcr).1 (Finset.card_le_card Finset.subset_union_left)

/-- Invocation records persist along every step (a one-shot invocation is never undone). -/
theorem stepConfig_invoked_mono {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
    {OIn OOut : OId → Type} {State In Out : Type} (B : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C : CARWConfig n RId RVal OId OIn OOut State Out) (e : StepEvent n OId OOut) :
    ∀ o j x, (C.oracle o).invoked j = some x → ((stepConfig B C e).oracle o).invoked j = some x := by
  intro o j x h
  cases e with
  | procStep p =>
      by_cases hr : ∃ s, C.proc p = .running s
      · obtain ⟨s, hs⟩ := hr
        rw [stepConfig_procStep_running B C hs]
        generalize B.step p s = act
        cases act with
        | invokeOracle oid arg cont =>
            dsimp only [execAction]
            split_ifs with h0
            · by_cases ho : o = oid
              · subst ho
                by_cases hj : j = p
                · subst hj; rw [h0] at h; cases h
                · simpa [OracleState.withInvoked, hj] using h
              · simpa [ho] using h
            · exact h
        | _ => exact h
      · simp only [not_exists] at hr
        rw [stepConfig_procStep_of_not_running B C hr]
        exact h
  | oracleStep oid p out =>
      by_cases hw : ∃ arg k, C.proc p = .waiting oid arg k
      · obtain ⟨arg, k', hk⟩ := hw
        rw [stepConfig_oracleStep_waiting B C hk]
        by_cases ho : o = oid
        · subst ho; simpa [OracleState.withResp] using h
        · simpa [ho] using h
      · simp only [not_exists] at hw
        rw [stepConfig_oracleStep_of_not_waiting B C out hw]
        exact h

/-- After an invocation step, the invoker has an invocation record for that object. -/
theorem execAction_invoke_isSome {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
    {OIn OOut : OId → Type} {State Out : Type} (C : CARWConfig n RId RVal OId OIn OOut State Out)
    (p : Fin n) (o : OId) (arg : OIn o) (cont : OOut o → State) :
    ((execAction C p (.invokeOracle o arg cont : Action n RId RVal OId OIn OOut State Out)).oracle
      o).invoked p |>.isSome := by
  dsimp only [execAction]
  split_ifs with h0
  · simp [OracleState.withInvoked]
  · exact Option.ne_none_iff_isSome.mp h0

/-- **Termination of Algorithm 2.** Every correct process writes `REG`; after all have written,
a collect of a correct process sees at least `n - t ≥ n - k` entries and proposes to `CONS`;
the consensus and wait-free `IS` objects then respond, and the process returns. -/
theorem a2_termination {t : ℕ} (htk : t ≤ k) (inp : Fin n → V) (correct : Finset (Fin n))
    (sched : ℕ → StepEvent n (Unit ⊕ Unit) (Sum.elim (fun _ => Finset (Fin n × V))
      (fun _ => Finset (Fin n × V))))
    (hcard : n - t ≤ correct.card)
    (hV : ValidInfRun (alg2 n k V) (alg2Spec n V) (initCARWConfig (alg2 n k V) inp) sched)
    (hF : FairOn (alg2 n k V) (alg2Spec n V) (initCARWConfig (alg2 n k V) inp) correct sched)
    (p : Fin n) (hp : p ∈ correct) :
    ∃ m S, (cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp) sched m).decided p = some S := by
  classical
  have hL := a2Inv_cfgAt inp sched hV
  -- Time-stability of responses and invocation records.
  have hRespT : ∀ o j S m d, ((cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp) sched m).oracle
      o).resp j = some S → ((cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp) sched
      (m + d)).oracle o).resp j = some S := by
    intro o j S m d h
    induction d with
    | zero => exact h
    | succ d ih =>
        exact resp_mono_of_allowed (alg2 n k V) _ alg2_allowed_resp_none _ _ (hV (m + d)) o j S ih
  have hInvT : ∀ o j x m d, ((cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp) sched m).oracle
      o).invoked j = some x → ((cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp) sched
      (m + d)).oracle o).invoked j = some x := by
    intro o j x m d h
    induction d with
    | zero => exact h
    | succ d ih => exact stepConfig_invoked_mono (alg2 n k V) _ _ o j x ih
  -- The next own step of `p` from a running state.
  have own : ∀ m s, (cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp) sched m).proc p =
      .running s → ∃ m4 ≥ m, (cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp) sched m4).proc p =
      .running s ∧ sched m4 = .procStep p := by
    intro m s hs
    obtain ⟨m4, hm4, hs4, hno⟩ := exists_first_procStep sched p m (hF.1 p hp m)
    exact ⟨m4, hm4, proc_stable (alg2 n k V) _ sched p hs m4 hm4 hno, hs4⟩
  -- Every correct process eventually takes a step, hence has written `REG`.
  obtain ⟨M, hM⟩ := exists_common_bound (fun q m => hasTakenStepBefore sched m q = true)
    (fun q m m' h hq => hasTakenStepBefore_mono sched q h hq) correct fun q hq => by
      obtain ⟨m1, -, hs⟩ := hF.1 q hq 0
      exact ⟨m1 + 1, (hasTakenStepBefore_succ sched m1 q).mpr (Or.inr hs)⟩
  have hREG : ∀ m ≥ M, ∀ q ∈ correct,
      ((cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp) sched m).mem () q).isSome := by
    intro m hm q hq
    have htk := hasTakenStepBefore_mono sched q hm (hM q hq)
    rcases hL m q with ⟨hf, -⟩ | ⟨-, -, hmv, -⟩ | ⟨-, hmv, -⟩
    · rw [htk] at hf; cases hf
    · rw [hmv]; rfl
    · rw [hmv]; rfl
  -- Post-consensus phase: from a consensus response, `p` returns.
  have hPost : ∀ m d, ((cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp) sched m).oracle
      (.inl ())).resp p = some d → (((cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp) sched
      m).oracle (.inl ())).invoked p).isSome → ∃ m' S, (cfgAt (alg2 n k V)
      (initCARWConfig (alg2 n k V) inp) sched m').decided p = some S := by
    -- From the `IS`-waiting branch, `p` gets its `IS` view and returns.
    have hIS : ∀ m d, ((cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp) sched m).oracle
        (.inl ())).resp p = some d → (((cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp) sched
        m).oracle (.inl ())).invoked p).isSome → ((cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V)
        inp) sched m).oracle (.inr ())).invoked p = some (inp p) → ∃ m' S, (cfgAt (alg2 n k V)
        (initCARWConfig (alg2 n k V) inp) sched m').decided p = some S := by
      intro m d hcr hci hii
      obtain ⟨m5, hm5, hcond⟩ := hF.2.1 p hp m
      obtain ⟨d5, hd5⟩ : ∃ d5, m5 = m + d5 := ⟨m5 - m, by omega⟩
      subst hd5
      have hcr5 := hRespT (.inl ()) p d m d5 hcr
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hci
      have hci5 := hInvT (.inl ()) p x m d5 hx
      have hii5 := hInvT (.inr ()) p (inp p) m d5 hii
      rcases hL (m + d5) p with ⟨-, -, -, -, hci', -⟩ | ⟨-, -, -, -, hci', -⟩ |
          ⟨-, -, -, ⟨-, -, hcr', -⟩ | ⟨d', hcr', ⟨-, -, hii', -⟩ | ⟨-, hst, -, -, hir⟩ |
            ⟨-, aux, hst, -⟩ | ⟨-, ⟨-, hd, -⟩ | ⟨-, -, aux2, -, hd⟩⟩⟩⟩
      · rw [hci'] at hci5; cases hci5
      · rw [hci'] at hci5; cases hci5
      · rw [hcr'] at hcr5; cases hcr5
      · rw [hii'] at hii5; cases hii5
      · simp only [hst] at hcond
        exact absurd ⟨by rw [hii5]; rfl, hir⟩ hcond
      · obtain ⟨m4, -, hP4, hs4⟩ := own _ _ hst
        refine ⟨m4 + 1, Option.isSome_iff_exists.mp ?_⟩
        rw [cfgAt_succ, hs4, stepConfig_procStep_running _ _ hP4]
        simp [execAction, alg2, writeOnce_isSome]
      · exact ⟨_, _, hd⟩
      · exact ⟨_, _, hd⟩
    intro m d hcr hci
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hci
    rcases hL m p with ⟨-, -, -, -, hci', -⟩ | ⟨-, -, -, -, hci', -⟩ |
        ⟨-, -, -, ⟨-, -, hcr', -⟩ | ⟨d', hcr', ⟨hst, -, -, -⟩ | ⟨-, -, -, hii, -⟩ |
          ⟨-, aux, hst, -⟩ | ⟨-, ⟨-, hd, -⟩ | ⟨-, -, aux2, -, hd⟩⟩⟩⟩
    · rw [hci'] at hx; cases hx
    · rw [hci'] at hx; cases hx
    · rw [hcr'] at hcr; cases hcr
    · obtain ⟨m4, hm4, hP4, hs4⟩ := own _ _ hst
      obtain ⟨d4, rfl⟩ : ∃ d4, m4 = m + d4 := ⟨m4 - m, by omega⟩
      by_cases hin : (p, inp p) ∈ d'
      · refine ⟨m + d4 + 1, Option.isSome_iff_exists.mp ?_⟩
        rw [cfgAt_succ, hs4, stepConfig_procStep_running _ _ hP4]
        simp [execAction, alg2, hin, writeOnce_isSome]
      · have hstep : cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp) sched (m + d4 + 1) =
            execAction (cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp) sched (m + d4)) p
              (.invokeOracle (.inr ()) (inp p) fun aux => .gotIS d' aux) := by
          rw [cfgAt_succ, hs4, stepConfig_procStep_running _ _ hP4]
          simp [alg2, hin]
        have hcr1 := hRespT (.inl ()) p d' m (d4 + 1) hcr'
        have hci1 := hInvT (.inl ()) p x m (d4 + 1) hx
        refine hIS (m + (d4 + 1)) d' hcr1 (by rw [hci1]; rfl) ?_
        rcases hL (m + (d4 + 1)) p with ⟨-, -, -, -, hci', -⟩ | ⟨-, -, -, -, hci', -⟩ |
            ⟨-, -, -, ⟨-, -, hcr'', -⟩ | ⟨d'', hcr'', ⟨-, -, hii', -⟩ | ⟨-, -, -, hii', -⟩ |
              ⟨-, -, -, -, hii', -⟩ | ⟨-, ⟨-, -, hii'⟩ | ⟨-, hii', -⟩⟩⟩⟩
        · rw [hci'] at hci1; cases hci1
        · rw [hci'] at hci1; cases hci1
        · rw [hcr''] at hcr1; cases hcr1
        · have := execAction_invoke_isSome (cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp)
            sched (m + d4)) p (.inr ()) (inp p) (fun aux => .gotIS d' aux)
          rw [← hstep, show m + d4 + 1 = m + (d4 + 1) by omega, hii'] at this
          cases this
        · exact hii'
        · exact hii'
        · have := execAction_invoke_isSome (cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp)
            sched (m + d4)) p (.inr ()) (inp p) (fun aux => .gotIS d' aux)
          rw [← hstep, show m + d4 + 1 = m + (d4 + 1) by omega, hii'] at this
          cases this
        · exact hii'
    · exact hIS m d' hcr' (by rw [hx]; rfl) hii
    · obtain ⟨m4, -, hP4, hs4⟩ := own _ _ hst
      refine ⟨m4 + 1, Option.isSome_iff_exists.mp ?_⟩
      rw [cfgAt_succ, hs4, stepConfig_procStep_running _ _ hP4]
      simp [execAction, alg2, writeOnce_isSome]
    · exact ⟨_, _, hd⟩
    · exact ⟨_, _, hd⟩
  -- Consensus phase: from an invocation of `CONS`, `p` gets a response.
  have hCons : ∀ m, (((cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp) sched m).oracle
      (.inl ())).invoked p).isSome → ∃ m' S, (cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp)
      sched m').decided p = some S := by
    intro m hci
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hci
    obtain ⟨m3, hm3, hcond⟩ := hF.2.1 p hp m
    obtain ⟨d3, rfl⟩ : ∃ d3, m3 = m + d3 := ⟨m3 - m, by omega⟩
    have hci3 := hInvT (.inl ()) p x m d3 hx
    rcases hL (m + d3) p with ⟨-, -, -, -, hci', -⟩ | ⟨-, -, -, -, hci', -⟩ |
        ⟨-, -, -, ⟨hst, -, hcr, -⟩ | ⟨d, hcr, -⟩⟩
    · rw [hci'] at hci3; cases hci3
    · rw [hci'] at hci3; cases hci3
    · simp only [hst] at hcond
      exact absurd ⟨by rw [hci3]; rfl, hcr⟩ hcond
    · exact hPost _ d hcr (by rw [hci3]; rfl)
  -- Collect phases (as for Algorithm 1, with threshold `n - k`).
  have hB : ∀ m0, M ≤ m0 → (cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp) sched m0).proc p =
      .running (.coll (inp p) 0 fun _ => none) → ∃ m, (((cfgAt (alg2 n k V)
      (initCARWConfig (alg2 n k V) inp) sched m).oracle (.inl ())).invoked p).isSome := by
    intro m0 hm0 hP0
    obtain ⟨m', -, hG⟩ := eventually_of_measure (alg2 n k V) _ sched p (hF.1 p hp)
      (fun m => (((cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp) sched m).oracle
        (.inl ())).invoked p).isSome)
      (fun m s => M ≤ m ∧ ∃ idx acc, s = .coll (inp p) idx acc ∧
        ∀ j : Fin n, j.val < idx → j ∈ correct → (acc j).isSome)
      (fun s => match s with | .coll _ idx _ => n - idx | _ => 0)
      (fun m m' s h ⟨hm, hq⟩ => ⟨le_trans hm h, hq⟩)
      (by
        rintro m s hs ⟨hm, idx, acc, rfl, hacc⟩ hsm
        rw [cfgAt_succ, hsm, stepConfig_procStep_running _ _ hs]
        by_cases hidx : idx < n
        · right
          refine ⟨.coll (inp p) (idx + 1) (Function.update acc ⟨idx, hidx⟩ ((cfgAt (alg2 n k V)
            (initCARWConfig (alg2 n k V) inp) sched m).mem () ⟨idx, hidx⟩)), ?_,
            ⟨by omega, _, _, rfl, fun j hj hjc => ?_⟩, by dsimp only; omega⟩
          · rw [alg2_step_coll_lt p _ acc hidx]; simp [execAction]
          · by_cases hjx : j = ⟨idx, hidx⟩
            · subst hjx; simp only [Function.update_self]; exact hREG m hm _ hjc
            · rw [Function.update_of_ne hjx]
              exact hacc j (by
                have : j.val ≠ idx := fun h => hjx (Fin.ext h)
                omega) hjc
        · left
          have hc : n - k ≤ collCount acc := le_trans (by omega) (le_trans hcard
            (Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hacc j (by have := j.isLt; omega) hj⟩))
          rw [alg2_step_coll_prop p _ hidx hc]
          exact execAction_invoke_isSome _ _ _ _ _)
      _ m0 _ hP0 ⟨hm0, 0, _, rfl, fun j hj => absurd hj (by omega)⟩ rfl
    exact ⟨m', hG⟩
  have htkM := hM p hp
  rcases hL M p with ⟨hf, -⟩ | ⟨-, ⟨idx, acc, hP, -⟩, -⟩ | ⟨-, -, ⟨aux, hci, -⟩, -⟩
  · rw [htkM] at hf; cases hf
  · obtain ⟨m', -, hG⟩ := eventually_of_measure (alg2 n k V) _ sched p (hF.1 p hp)
      (fun m => (((cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V) inp) sched m).oracle
        (.inl ())).invoked p).isSome ∨ (M ≤ m ∧ (cfgAt (alg2 n k V) (initCARWConfig (alg2 n k V)
        inp) sched m).proc p = .running (.coll (inp p) 0 fun _ => none)))
      (fun m s => M ≤ m ∧ ∃ idx acc, s = .coll (inp p) idx acc)
      (fun s => match s with | .coll _ idx _ => n - idx | _ => 0)
      (fun m m' s h ⟨hm, hq⟩ => ⟨le_trans hm h, hq⟩)
      (by
        rintro m s hs ⟨hm, idx, acc, rfl⟩ hsm
        rw [cfgAt_succ, hsm, stepConfig_procStep_running _ _ hs]
        by_cases hidx : idx < n
        · right
          refine ⟨.coll (inp p) (idx + 1) (Function.update acc ⟨idx, hidx⟩ ((cfgAt (alg2 n k V)
            (initCARWConfig (alg2 n k V) inp) sched m).mem () ⟨idx, hidx⟩)), ?_,
            ⟨by omega, _, _, rfl⟩, by dsimp only; omega⟩
          rw [alg2_step_coll_lt p _ acc hidx]; simp [execAction]
        · left
          by_cases hc : n - k ≤ collCount acc
          · rw [alg2_step_coll_prop p _ hidx hc]
            exact Or.inl (execAction_invoke_isSome _ _ _ _ _)
          · rw [alg2_step_coll_restart p _ hidx hc]
            exact Or.inr ⟨by omega, by simp [execAction]⟩)
      _ M _ hP ⟨le_rfl, idx, acc, rfl⟩ rfl
    rcases hG with hG | ⟨hm', hP'⟩
    · exact hCons m' hG
    · obtain ⟨m'', hG'⟩ := hB m' hm' hP'
      exact hCons m'' hG'
  · exact hCons M (by rw [hci]; rfl)

end Alg2

/-! ## Section 6: Theorems 5 and 6 -/

section Theorem5

variable {n t k : ℕ} {V : Type} [DecidableEq V]

/-- **Algorithm 2 implements `k`-IS from consensus plus a wait-free `IS` object**, for
`t ≤ k` (published Output-size proof repaired to `≥ n - k`; all four Immediacy cases, including
the vacuous case of a caller returning at line 9 that appears in a view returned at line 6). -/
theorem alg2_implementsKIS (htk : t ≤ k) : ImplementsKIS (alg2 n k V) (alg2Spec n V) t k := by
  intro inp correct sched hcard hV hF
  refine ⟨fun p hp => a2_termination htk inp correct sched hcard hV hF p hp, fun m => ?_⟩
  exact a2_safety (a2Inv_cfgAt inp sched hV m)
    (configInv_cfgAt (alg2 n k V) _ (init_configInv _ _ inp) hV m)

/-- **Theorem 5 (`Section 5.1`):** `k`-IS can be implemented in `CARW_{n,t}[t ≤ k ≤ n - 1, CONS]`
from consensus objects and SWMR registers only: Algorithm 2 with its `IS` object replaced by
the Borowsky–Gafni algorithm (`compileIS`). -/
theorem theorem5_kIS_from_consensus (htk : t ≤ k) :
    ImplementsKIS (compileIS (alg2 n k V)) (consOracleSpec n Unit (Finset (Fin n × V))) t k :=
  compileIS_implementsKIS (alg2 n k V) _ t k (alg2_implementsKIS htk)

/-- **Theorem 6 (`Section 5.2`):** consensus and `k`-IS are equivalent in
`CARW_{n,t}[1 ≤ t < n / 2, t ≤ k ≤ (n - 1) - t]`: Algorithm 1 solves consensus from a `k`-IS
object, and the compiled Algorithm 2 implements `k`-IS from consensus objects. -/
theorem theorem6_consensus_kIS_equiv (σ : ViewSelector n V) (ht1 : 1 ≤ t) (ht : 2 * t < n)
    (htk : t ≤ k) (hk : k ≤ n - 1 - t) :
    SolvesConsensus (alg1 n t V σ) (kisOracleSpec n k Unit V) t ∧
      ImplementsKIS (compileIS (alg2 n k V)) (consOracleSpec n Unit (Finset (Fin n × V))) t k :=
  ⟨corollary1_alg1_solvesConsensus σ ht1 ht htk hk, theorem5_kIS_from_consensus htk⟩

end Theorem5

end PNP.DelporteFRR22AgreementEquivTheorem
