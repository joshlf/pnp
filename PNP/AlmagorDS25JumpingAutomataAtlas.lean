/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlmagorDS25JumpingAutomataCore
import PNP.AlmagorDS25NFACompilationCore
import PNP.AlmagorDS25SemanticHierarchyTheorem
import PNP.RS59DecisionAndSeparationTheorem
import PNP.Ang87DFAMyhillNerodeCore

/-!
# Jumping Finite Automata Quantitative Semantics Atlas (`PNP.AlmagorDS25JumpingAutomataAtlas`)

Zero-direct-`Mathlib` synthesis module aggregating the complete formalization of:

- Shaull Almagor, Neta Dafni, and Ishai Salgado, *"Quantitative Semantics for Jumping Automata"*,
  *Logical Methods in Computer Science* (**LMCS**) 21(4:31):1–35, December 2025,
  `https://doi.org/10.46298/lmcs-21(4:31)2025` (`arXiv:2405.11849`).

## Contents

1. **Section 8 Separation Witnesses (`Table 2`, `Examples 8.6–8.12`):**
   - Constructive `RS59NFA` witnesses realizing all `6` combinations of `(Bounded, Unbounded)`
     across `(ABS, HAM, REV, MAX)`: `(a + b)^*`, `c^* a c^* b c^*` (with repaired exact
     `2n + 2` lower bound), `(a + b)^* a`,
     `((a(aa)^* b(bb)^*)^* + (b(bb)^* a(aa)^*)^*)(a^* + b^*)` (with repaired greedy
     adjacent-swap construction), `a^* b^*`, and `(ab)^*`, summarized by
     `table2_all_six_separations`.
2. **Unified `RS59` + `Ang87` Determinization, Myhill–Nerode & Equivalence Bridge:**
   - Bridges compiled quantitative NFAs (`absWindowNFA`, `revTurnNFA`, `hamParikhNFA`,
     `maxFrontierNFA`) through `RS59NFA.subsetDFA` (`RecognizedByNFA` / `RecognizedBy1DFA`) to
     `AngDFA` (`rs59DFAToAngDFA`, `jfaSubsetAngDFA`), yielding explicit `2^|Q|` Myhill–Nerode
     index bounds (`dfa_card_ge_nerodeIndex`) and a sound `dfaEquivCheck` equivalence oracle.
3. **End-to-End Atlas Package & Ground Verification (`AlmagorDS25JumpingAutomataPackage`):**
   - Packages all four `AlmagorDS25` modules (`AlmagorDS25JumpingAutomataCore`,
     `AlmagorDS25NFACompilationCore`, `AlmagorDS25SemanticHierarchyTheorem`, and this atlas)
     in `almagor_dafni_salgado_2025_atlas`, plus kernel-checked `decide` / `rfl` sanity checks.
-/

set_option autoImplicit false

namespace PNP.AlmagorDS25JumpingAutomataAtlas

open Classical
open PNP.RS59FiniteAutomataCore
open PNP.RS59DecisionAndSeparationTheorem
open PNP.Ang87DFAMyhillNerodeCore
open PNP.AlmagorDS25JumpingAutomataCore
open PNP.AlmagorDS25NFACompilationCore
open PNP.AlmagorDS25SemanticHierarchyTheorem

/-! ## Section 1: Section 8 Separation Witnesses (`Table 2`, `Examples 8.6–8.12`) -/

-- Transparent two-position swap `JumpSeq` exposing `.pos` without private helpers.
private def swapPosSeq {n : ℕ} (u v : Fin n) : JumpSeq n where
  pos := fun i => if i = u then v else if i = v then u else i
  inj := by
    let f : Fin n → Fin n := fun i => if i = u then v else if i = v then u else i
    have hinvol : ∀ i, f (f i) = i := fun i => by
      by_cases h1 : i = u <;> by_cases h2 : i = v <;> by_cases h3 : u = v <;> simp [f, h1, h2, h3]
    intro i j hij
    change f i = f j at hij
    have h := congrArg f hij
    rwa [hinvol, hinvol] at h

private theorem swapPosSeq_left {n : ℕ} (u v : Fin n) :
    (swapPosSeq u v).pos u = v := by
  change (if u = u then v else if u = v then u else u) = v
  simp

private theorem swapPosSeq_right {n : ℕ} (u v : Fin n) :
    (swapPosSeq u v).pos v = u := by
  change (if v = u then v else if v = v then u else v) = u
  by_cases h : v = u <;> simp [h]

private theorem swapPosSeq_other {n : ℕ} (u v t : Fin n) (hu : t ≠ u) (hv : t ≠ v) :
    (swapPosSeq u v).pos t = t := by
  change (if t = u then v else if t = v then u else t) = t
  simp [hu, hv]

-- Shared `HAM` upper bound of `2` for any two-position swap `swapPosSeq u v`.
private theorem jumpCostHAM_swapPosSeq_le_two {α : Type} [DecidableEq α]
    (w : List α) (u v : Fin w.length) :
    jumpCostHAM w (swapPosSeq u v) ≤ 2 := by
  unfold jumpCostHAM
  rw [hammingDist_eq_card (permWord_length w (swapPosSeq u v))]
  have hsub : Finset.univ.filter (fun i : Fin (permWord w (swapPosSeq u v)).length =>
      (permWord w (swapPosSeq u v))[i.val]'i.isLt ≠
        w[i.val]'(by simpa [permWord_length] using i.isLt)) ⊆
      {⟨u.val, by simp [permWord_length]⟩, ⟨v.val, by simp [permWord_length]⟩} := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hi ⊢
    by_contra hnot
    have h1 : (⟨i.val, by simpa [permWord_length] using i.isLt⟩ : Fin w.length) ≠ u :=
      fun h => hnot (Or.inl (Fin.ext (by simpa using congrArg Fin.val h)))
    have h2 : (⟨i.val, by simpa [permWord_length] using i.isLt⟩ : Fin w.length) ≠ v :=
      fun h => hnot (Or.inr (Fin.ext (by simpa using congrArg Fin.val h)))
    apply hi; simp [permWord, swapPosSeq, h1, h2]
  exact le_trans (Finset.card_le_card hsub) Finset.card_le_two

-- Shared Hamming lower bound when two equal-length words differ at every position.
private theorem hammingDist_eq_length_of_forall_ne {α : Type} [DecidableEq α]
    {u w : List α} (hlen : u.length = w.length)
    (hne : ∀ i : Fin u.length, u[i.val]'i.isLt ≠ w[i.val]'(hlen ▸ i.isLt)) :
    hammingDist u w = u.length := by
  rw [hammingDist_eq_card hlen]
  have huniv : Finset.univ.filter (fun i : Fin u.length =>
      u[i.val]'i.isLt ≠ w[i.val]'(hlen ▸ i.isLt)) = Finset.univ := by
    ext i; simp [hne i]
  rw [huniv, Finset.card_fin]

-- Shared `MAX` lower bound when the last position jumps back to index `0`.
private theorem max_ge_of_pos_last_zero {n : ℕ} (hn : 2 ≤ n) (a : JumpSeq n)
    (hlast : a.pos ⟨n - 1, by omega⟩ = ⟨0, by omega⟩) :
    n - 1 ≤ jumpCostMAX a := by
  have hstep := (jumpCostMAX_le_iff a (jumpCostMAX a)).mp (le_refl _) ⟨n, Nat.lt_succ_self n⟩
  have hidx_n : a.idx n = 1 := by
    simpa [show (n - 1) + 1 = n by omega, hlast] using a.idx_succ_fin ⟨n - 1, by omega⟩
  rw [a.idx_succ_n, hidx_n] at hstep
  unfold stepJumpCost at hstep
  split_ifs at hstep <;> omega

/-! ### `Example 8.6`: `(a + b)^*` (`BBBB`) -/

/-- Universal 1-state NFA recognizing `(a + b)^*` over `Bool` (`Example 8.6`). -/
def ex86NFA : RS59NFA Unit Bool where
  start := fun _ => true
  step := fun _ _ _ => true
  accept := fun _ => true

/-- `ex86NFA` accepts every word over `Bool`. -/
theorem ex86NFA_accepts (w : List Bool) : ex86NFA.accepts w := by
  refine ⟨(), (), rfl, ?_, rfl⟩
  induction w with
  | nil => simp [RS59NFA.reaches_nil]
  | cons _ _ ih => simp [RS59NFA.reaches_cons]; exact ⟨(), rfl, ih⟩

/-- **Example 8.6 (`BBBB`):** `(a + b)^*` is `0`-bounded in `ABS`, `HAM`, `REV`, and `MAX`. -/
theorem ex86_bbbb :
    jfaBoundedABS ex86NFA 0 ∧ jfaBoundedHAM ex86NFA 0 ∧
      jfaBoundedREV ex86NFA 0 ∧ jfaBoundedMAX ex86NFA 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro w _ <;>
    exact ⟨JumpSeq.id w.length, by simpa [permWord_id] using ex86NFA_accepts w, by simp⟩

/-! ### `Example 8.7`: `c^* a c^* b c^*` (`UBBB`) -/

/-- 3-state NFA recognizing `c^* a c^* b c^*` over `Fin 3` (`0 = a`, `1 = b`, `2 = c`,
`Example 8.7`). -/
def ex87NFA : RS59NFA (Fin 3) (Fin 3) where
  start := fun q => decide (q.val = 0)
  step := fun q σ q' =>
    match q.val, σ.val with
    | 0, 0 => decide (q'.val = 1)
    | 0, 2 => decide (q'.val = 0)
    | 1, 1 => decide (q'.val = 2)
    | 1, 2 => decide (q'.val = 1)
    | 2, 2 => decide (q'.val = 2)
    | _, _ => false
  accept := fun q => decide (q.val = 2)

private theorem ex87NFA_reaches_two (u : List (Fin 3)) :
    ex87NFA.reaches ⟨2, by omega⟩ u ⟨2, by omega⟩ → ∀ σ ∈ u, σ = (2 : Fin 3) := by
  induction u with
  | nil => intro _ σ hs; cases hs
  | cons x xs ih =>
      intro hr σ hs
      simp only [RS59NFA.reaches_cons] at hr
      obtain ⟨qm, hstep, hrest⟩ := hr
      rcases x with ⟨_ | _ | _ | _, hxv⟩
      · simp [ex87NFA] at hstep
      · simp [ex87NFA] at hstep
      · have hqm : qm = ⟨2, by omega⟩ := Fin.ext (by simpa [ex87NFA] using hstep)
        subst hqm
        rcases List.mem_cons.mp hs with rfl | hmem
        · rfl
        · exact ih hrest σ hmem
      · omega

private theorem ex87NFA_reaches_zero (u : List (Fin 3)) :
    ex87NFA.reaches ⟨0, by omega⟩ u ⟨2, by omega⟩ →
      ∃ (i j : ℕ) (hi : i < u.length) (hj : j < u.length),
        i < j ∧ u[i]'hi = 0 ∧ u[j]'hj = 1 ∧
        (∀ t : ℕ, (ht : t < u.length) → t ≠ i → t ≠ j → u[t]'ht = 2) := by
  induction u with
  | nil => intro hr; simp [RS59NFA.reaches_nil] at hr
  | cons x xs ih =>
      intro hr
      simp only [RS59NFA.reaches_cons] at hr
      obtain ⟨qm, hstep, hrest⟩ := hr
      rcases x with ⟨_ | _ | _ | _, hxv⟩
      · have hqm : qm = ⟨1, by omega⟩ := Fin.ext (by simpa [ex87NFA] using hstep)
        subst hqm
        -- Reachability from state `1` tracks unique `1` and forbids `0` while keeping `2` elsewhere.
        have h1_full : ∀ v : List (Fin 3), ex87NFA.reaches ⟨1, by omega⟩ v ⟨2, by omega⟩ →
            ∃ (j : ℕ) (hj : j < v.length), v[j]'hj = 1 ∧
              ∀ t : ℕ, (ht : t < v.length) → t ≠ j → v[t]'ht = 2 := by
          intro v
          induction v with
          | nil => intro hr'; simp [RS59NFA.reaches_nil] at hr'
          | cons y ys ihy =>
              intro hr'
              simp only [RS59NFA.reaches_cons] at hr'
              obtain ⟨q', hs', hr''⟩ := hr'
              rcases y with ⟨_ | _ | _ | _, hy⟩
              · simp [ex87NFA] at hs'
              · have hq' : q' = ⟨2, by omega⟩ := Fin.ext (by simpa [ex87NFA] using hs')
                subst hq'
                have h2 := ex87NFA_reaches_two ys hr''
                refine ⟨0, by simp, rfl, fun t ht hne => ?_⟩
                cases t with | zero => exact absurd rfl hne | succ t' => exact h2 _ (List.getElem_mem _)
              · have hq' : q' = ⟨1, by omega⟩ := Fin.ext (by simpa [ex87NFA] using hs')
                subst hq'
                obtain ⟨j, hj, hju, hall⟩ := ihy hr''
                refine ⟨j + 1, by simp; exact hj, by simpa using hju, fun t ht hne => ?_⟩
                cases t with | zero => rfl | succ t' => exact hall t' (by simpa using ht) (by omega)
              · omega
        obtain ⟨j, hj, hju, hall⟩ := h1_full xs hrest
        refine ⟨0, j + 1, by simp, by simp; exact hj, by omega, rfl, by simpa using hju,
          fun t ht h0 h1 => ?_⟩
        cases t with
        | zero => exact absurd rfl h0
        | succ t' => exact hall t' (by simpa using ht) (by omega)
      · simp [ex87NFA] at hstep
      · have hqm : qm = ⟨0, by omega⟩ := Fin.ext (by simpa [ex87NFA] using hstep)
        subst hqm
        obtain ⟨i, j, hi, hj, hij, h0, h1, hall⟩ := ih hrest
        refine ⟨i + 1, j + 1, by simp; exact hi, by simp; exact hj, by omega,
          by simpa using h0, by simpa using h1, fun t ht hti htj => ?_⟩
        cases t with
        | zero => rfl
        | succ t' => exact hall t' (by simpa using ht) (by omega) (by omega)
      · omega

/-- Exact acceptance characterization of `ex87NFA`. -/
theorem ex87NFA_accepts_iff (w : List (Fin 3)) :
    ex87NFA.accepts w ↔
      ∃ p q : Fin w.length, p.val < q.val ∧ w[p.val]'p.isLt = 0 ∧ w[q.val]'q.isLt = 1 ∧
        (∀ t : Fin w.length, t ≠ p → t ≠ q → w[t.val]'t.isLt = 2) := by
  constructor
  · rintro ⟨q0, q1, h0, hreach, hacc⟩
    have hq0 : q0 = ⟨0, by omega⟩ := Fin.ext (by simpa [ex87NFA] using h0)
    have hq1 : q1 = ⟨2, by omega⟩ := Fin.ext (by simpa [ex87NFA] using hacc)
    subst hq0; subst hq1
    obtain ⟨i, j, hi, hj, hij, h0', h1', hall⟩ := ex87NFA_reaches_zero w hreach
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, h0', h1', fun t htp htq =>
      hall t.val t.isLt (fun h => htp (Fin.ext h)) (fun h => htq (Fin.ext h))⟩
  · rintro ⟨p, q, hpq, hp0, hq1, hall⟩
    have htwo : ∀ (s : Fin 3) (k : ℕ), ex87NFA.reaches s (List.replicate k 2) s := by
      intro s k
      induction k with
      | zero => rfl
      | succ k ih =>
          rcases s with ⟨_ | _ | _ | _, hsv⟩
          · exact ⟨⟨0, by omega⟩, rfl, ih⟩
          · exact ⟨⟨1, by omega⟩, rfl, ih⟩
          · exact ⟨⟨2, by omega⟩, rfl, ih⟩
          · omega
    let L1 : List (Fin 3) := List.replicate p.val 2
    let L2 : List (Fin 3) := List.replicate (q.val - p.val - 1) 2
    let L3 : List (Fin 3) := List.replicate (w.length - q.val - 1) 2
    have hsplit : L1 ++ [0] ++ L2 ++ [1] ++ L3 = w := by
      have hp_lt := p.isLt; have hq_lt := q.isLt
      have hne : ∀ i : ℕ, (hi : i < w.length) → i ≠ p.val → i ≠ q.val → w[i]'hi = 2 :=
        fun i hi hnp hnq => hall ⟨i, hi⟩
          (fun h => hnp (by simpa using congrArg Fin.val h))
          (fun h => hnq (by simpa using congrArg Fin.val h))
      apply List.ext_getElem (by simp [L1, L2, L3]; omega)
      intro i h1 h2
      by_cases hip : i < p.val
      · rw [hne i h2 (by omega) (by omega),
          List.getElem_append_left (by simp [L1, L2]; omega),
          List.getElem_append_left (by simp [L1, L2]; omega),
          List.getElem_append_left (by simp [L1]; omega),
          List.getElem_append_left (by simp [L1]; exact hip)]
        simp [L1]
      · by_cases hieq : i = p.val
        · subst hieq
          rw [hp0,
            List.getElem_append_left (by simp [L1, L2]),
            List.getElem_append_left (by simp [L1, L2]),
            List.getElem_append_left (by simp [L1]),
            List.getElem_append_right (by simp [L1])]
          simp [L1]
        · by_cases hiq : i < q.val
          · rw [hne i h2 (by omega) (by omega),
              List.getElem_append_left (by simp [L1, L2]; omega),
              List.getElem_append_left (by simp [L1, L2]; omega),
              List.getElem_append_right (by simp [L1]; omega)]
            simp [L2]
          · by_cases hqeq : i = q.val
            · subst hqeq
              rw [hq1,
                List.getElem_append_left (by simp [L1, L2]; omega),
                List.getElem_append_right (by simp [L1, L2]; omega)]
              simp [L1, L2]
            · rw [hne i h2 (by omega) (by omega),
                List.getElem_append_right (by simp [L1, L2]; omega)]
              simp [L3]
    refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, rfl, ?_, rfl⟩
    have r1 : ex87NFA.reaches ⟨0, by omega⟩ (L1 ++ [0]) ⟨1, by omega⟩ :=
      (ex87NFA.reaches_append _ _ _ _).mpr ⟨⟨0, by omega⟩, htwo ⟨0, by omega⟩ p.val,
        ⟨⟨1, by omega⟩, by simp [ex87NFA], rfl⟩⟩
    have r2 : ex87NFA.reaches ⟨0, by omega⟩ (L1 ++ [0] ++ L2) ⟨1, by omega⟩ :=
      (ex87NFA.reaches_append _ _ _ _).mpr ⟨⟨1, by omega⟩, r1, htwo ⟨1, by omega⟩ (q.val - p.val - 1)⟩
    have r3 : ex87NFA.reaches ⟨0, by omega⟩ (L1 ++ [0] ++ L2 ++ [1]) ⟨2, by omega⟩ :=
      (ex87NFA.reaches_append _ _ _ _).mpr ⟨⟨1, by omega⟩, r2,
        ⟨⟨2, by omega⟩, by simp [ex87NFA], rfl⟩⟩
    have r4 : ex87NFA.reaches ⟨0, by omega⟩ (L1 ++ [0] ++ L2 ++ [1] ++ L3) ⟨2, by omega⟩ :=
      (ex87NFA.reaches_append _ _ _ _).mpr ⟨⟨2, by omega⟩, r3, htwo ⟨2, by omega⟩ (w.length - q.val - 1)⟩
    exact (congrArg (fun v => ex87NFA.reaches ⟨0, by omega⟩ v ⟨2, by omega⟩) hsplit).mp r4

-- Gap-3 property for mod-3 buckets in `Example 8.7`.
private theorem mod3_bucket_max_rev_le_two (n : ℕ) (f : Fin 3 → Fin 3) (hf : Function.Injective f) :
    let j : Fin n → Fin 3 := fun t => f ⟨t.val % 3, Nat.mod_lt _ (by omega)⟩
    jumpCostMAX (bucketOrderJumpSeq n 3 j) ≤ 2 ∧ jumpCostREV (bucketOrderJumpSeq n 3 j) ≤ 2 := by
  intro j
  refine ⟨?_, bucketOrderJumpSeq_rev_le n 1 j⟩
  rw [jumpCostMAX_le_iff]
  intro s
  by_cases hn3 : n < 3
  · have h1 : (bucketOrderJumpSeq n 3 j).idx s.val ≤ 3 := by
      have := (bucketOrderJumpSeq n 3 j).idx_le_succ (t := s.val) (by omega)
      omega
    have h2 : (bucketOrderJumpSeq n 3 j).idx (s.val + 1) ≤ 3 := by
      have := (bucketOrderJumpSeq n 3 j).idx_le_succ (t := s.val + 1) (by omega)
      omega
    unfold stepJumpCost; split_ifs <;> omega
  · have hn : 3 ≤ n := by omega
    let a := bucketOrderJumpSeq n 3 j
    let ord := bucketOrder n 3 j
    have hord_len : ord.length = n := bucketOrder_length n 3 j
    have hfilt_step : ∀ (r : ℕ) (hr : r < 3),
        let xs := (List.finRange n).filter (fun p : Fin n => decide (p.val % 3 = r))
        xs.Pairwise (fun u v : Fin n => u.val < v.val) ∧
          (∀ t, (ht : t + 1 < xs.length) →
            (xs[t + 1]'ht).val ≤ (xs[t]'(by omega)).val + 3) ∧
          (∃ hne : xs ≠ [], (xs[0]'(List.length_pos_of_ne_nil hne)).val ≤ 2 ∧
            n - 3 ≤ (xs.getLast hne).val) := by
      intro r hr xs
      have hpw : xs.Pairwise (fun u v : Fin n => u.val < v.val) := by
        refine List.Pairwise.filter _ (List.pairwise_iff_getElem.mpr fun i1 i2 _ _ h => by simp [h])
      refine ⟨hpw, fun t ht => ?_, ?_⟩
      · by_contra hgt
        have hx : (xs[t]'(by omega)).val % 3 = r := by
          have hm : xs[t]'(by omega) ∈
              (List.finRange n).filter (fun p : Fin n => decide (p.val % 3 = r)) :=
            List.getElem_mem (l := xs) (n := t) (by omega)
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
          exact hm
        let z : Fin n := ⟨(xs[t]'(by omega)).val + 3, by have := (xs[t + 1]'ht).isLt; omega⟩
        have hz_mem : z ∈ xs :=
          List.mem_filter.mpr ⟨List.mem_finRange z, decide_eq_true (by dsimp only [z]; omega)⟩
        obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp hz_mem
        have hpw_ge := List.pairwise_iff_getElem.mp hpw
        by_cases htk : t < k
        · have hle : (xs[t + 1]'ht).val ≤ z.val := by
            rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt htk) with hlt | rfl
            · exact Nat.le_of_lt (by simpa [hkz] using hpw_ge (t + 1) k ht hk hlt)
            · simp [hkz]
          dsimp only [z] at hle; omega
        · have hle : z.val ≤ (xs[t]'(by omega)).val := by
            rcases Nat.lt_or_eq_of_le (show k ≤ t by omega) with hlt | rfl
            · exact Nat.le_of_lt (by simpa [hkz] using hpw_ge k t hk (by omega) hlt)
            · simp [hkz]
          dsimp only [z] at hle; omega
      · have hr_mem : (⟨r, by omega⟩ : Fin n) ∈ xs := by
          simp [xs, Nat.mod_eq_of_lt hr]
        have hne : xs ≠ [] := List.ne_nil_of_mem hr_mem
        refine ⟨hne, ?_, ?_⟩
        · obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.mp hr_mem
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · simp [hkr]; omega
          · have := (List.pairwise_iff_getElem.mp hpw) 0 k (List.length_pos_of_ne_nil hne) hk hk0
            rw [hkr] at this; dsimp only at this; omega
        · have hex_hi : ∃ p : ℕ, n - 3 ≤ p ∧ p < n ∧ p % 3 = r := by
            let rem := (n - 3) % 3
            let d := (r + 3 - rem) % 3
            refine ⟨n - 3 + d, by omega, by omega, by omega⟩
          obtain ⟨p, hp1, hp2, hp3⟩ := hex_hi
          have hp_mem : (⟨p, hp2⟩ : Fin n) ∈ xs := by simp [xs, hp3]
          obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.mp hp_mem
          have hlast_eq : xs.getLast hne = xs[xs.length - 1]'(by omega) := List.getLast_eq_getElem hne
          rw [hlast_eq]
          by_cases hkl : k = xs.length - 1
          · have hlast : xs[xs.length - 1]'(by omega) = ⟨p, hp2⟩ := by
              simpa [hkl] using hkp
            rw [hlast]; exact hp1
          · have := (List.pairwise_iff_getElem.mp hpw) k (xs.length - 1) hk (by omega) (by omega)
            rw [hkp] at this; dsimp only at this; omega
    -- Uniformly bound every consecutive step inside `ord` using bucket structure.
    have hbij : ∃ g : Fin 3 → Fin 3, ∀ b : Fin 3, ∀ t : Fin n, (j t = b ↔ (t.val % 3 = (g b).val)) := by
      have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hf
      choose g hg using hsurj
      refine ⟨g, fun b t => ⟨fun h => ?_, fun h => ?_⟩⟩
      · have heq := hf (show f ⟨t.val % 3, Nat.mod_lt _ (by omega)⟩ = f (g b) from by
          change j t = f (g b); rw [h, hg b])
        exact congrArg Fin.val heq
      · change f ⟨t.val % 3, Nat.mod_lt _ (by omega)⟩ = b
        rw [← hg b]; congr 1; exact Fin.ext h
    obtain ⟨g, hg⟩ := hbij
    have hord_eq : ∀ b : Fin 3,
        bucketList n j b.val =
          (let xs := (List.finRange n).filter (fun p : Fin n => decide (p.val % 3 = (g b).val))
           if b.val % 2 = 0 then xs else xs.reverse) := by
      intro b
      unfold bucketList
      have hfilt : (List.finRange n).filter (fun p : Fin n => decide ((j p).val = b.val)) =
          (List.finRange n).filter (fun p : Fin n => decide (p.val % 3 = (g b).val)) := by
        refine List.filter_congr fun p _ => ?_
        exact decide_eq_decide.mpr (Iff.trans Fin.ext_iff.symm (hg b p))
      simp [hfilt]
    let B0 := bucketList n j 0
    let B1 := bucketList n j 1
    let B2 := bucketList n j 2
    have hord_app : ord = B0 ++ B1 ++ B2 := by
      simp [ord, bucketOrder, List.range_succ, B0, B1, B2]
    have hb0 := hfilt_step (g ⟨0, by omega⟩).val (g ⟨0, by omega⟩).isLt
    have hb1 := hfilt_step (g ⟨1, by omega⟩).val (g ⟨1, by omega⟩).isLt
    have hb2 := hfilt_step (g ⟨2, by omega⟩).val (g ⟨2, by omega⟩).isLt
    have hB0_eq : B0 = (List.finRange n).filter (fun p : Fin n => decide (p.val % 3 = (g ⟨0, by omega⟩).val)) := by
      simpa [B0] using hord_eq ⟨0, by omega⟩
    have hB1_eq :
        B1 = ((List.finRange n).filter
          (fun p : Fin n => decide (p.val % 3 = (g ⟨1, by omega⟩).val))).reverse := by
      simpa [B1] using hord_eq ⟨1, by omega⟩
    have hB2_eq : B2 = (List.finRange n).filter (fun p : Fin n => decide (p.val % 3 = (g ⟨2, by omega⟩).val)) := by
      simpa [B2] using hord_eq ⟨2, by omega⟩
    let F0 := (List.finRange n).filter (fun p : Fin n => decide (p.val % 3 = (g ⟨0, by omega⟩).val))
    let F1 := (List.finRange n).filter (fun p : Fin n => decide (p.val % 3 = (g ⟨1, by omega⟩).val))
    let F2 := (List.finRange n).filter (fun p : Fin n => decide (p.val % 3 = (g ⟨2, by omega⟩).val))
    have hord_f : ord = F0 ++ F1.reverse ++ F2 := by
      rw [hord_app, hB0_eq, hB1_eq, hB2_eq]
    obtain ⟨hF0_pw, hF0_step, hF0_ne, hF0_first, hF0_last⟩ :=
      hfilt_step (g ⟨0, by omega⟩).val (g ⟨0, by omega⟩).isLt
    change (F0[0]'(List.length_pos_of_ne_nil hF0_ne)).val ≤ 2 at hF0_first
    change n - 3 ≤ (F0.getLast hF0_ne).val at hF0_last
    obtain ⟨hF1_pw, hF1_step, hF1_ne, hF1_first, hF1_last⟩ :=
      hfilt_step (g ⟨1, by omega⟩).val (g ⟨1, by omega⟩).isLt
    obtain ⟨hF2_pw, hF2_step, hF2_ne, hF2_first, hF2_last⟩ :=
      hfilt_step (g ⟨2, by omega⟩).val (g ⟨2, by omega⟩).isLt
    change (F2[0]'(List.length_pos_of_ne_nil hF2_ne)).val ≤ 2 at hF2_first
    change n - 3 ≤ (F2.getLast hF2_ne).val at hF2_last
    let gap3 : Fin n → Fin n → Prop := fun u v => u.val ≤ v.val + 3 ∧ v.val ≤ u.val + 3
    have mk_adj : ∀ {F : List (Fin n)}, F.Pairwise (fun u v : Fin n => u.val < v.val) →
        (∀ t, (ht : t + 1 < F.length) → (F[t + 1]'ht).val ≤ (F[t]'(by omega)).val + 3) →
        (∀ t, (ht : t + 1 < F.length) → gap3 (F[t]'(by omega)) (F[t + 1]'ht)) := by
      intro F hpw hs t ht
      have hlt := (List.pairwise_iff_getElem.mp hpw) t (t + 1) (Nat.lt_of_succ_lt ht) ht (Nat.lt_succ_self t)
      exact ⟨Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_add_right _ 3), hs t ht⟩
    have hF0_adj := mk_adj hF0_pw hF0_step
    have hF1_adj := mk_adj hF1_pw hF1_step
    have hF2_adj := mk_adj hF2_pw hF2_step
    have hR1_ne : F1.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hF1_ne
    have hR1_adj : ∀ t, (ht : t + 1 < F1.reverse.length) →
        gap3 (F1.reverse[t]'(by omega)) (F1.reverse[t + 1]'ht) := by
      intro t ht
      have ht' : t + 1 < F1.length := by simpa using ht
      let m := F1.length
      have h1 : F1.reverse[t]'(by omega) = F1[m - 1 - t]'(by omega) := by
        simp [List.getElem_reverse, m]
      have h2 : F1.reverse[t + 1]'ht = F1[m - 1 - (t + 1)]'(by omega) := by
        simp [List.getElem_reverse, m]
      have hm_len : m = ((List.finRange n).filter
          (fun p : Fin n => decide (p.val % 3 = (g ⟨1, by omega⟩).val))).length := rfl
      have hg := hF1_adj (m - 1 - (t + 1)) (by omega)
      have hidx : m - 1 - (t + 1) + 1 = m - 1 - t := by omega
      have hF1_eq' : ((List.finRange n).filter
          (fun p : Fin n => decide (p.val % 3 = (g ⟨1, by omega⟩).val)))[m - 1 - (t + 1) + 1]'(by omega) =
          F1[m - 1 - t]'(by omega) := by
        dsimp only [F1]; congr 1
      have hF1_eq2 : ((List.finRange n).filter
          (fun p : Fin n => decide (p.val % 3 = (g ⟨1, by omega⟩).val)))[m - 1 - (t + 1)]'(by omega) =
          F1[m - 1 - (t + 1)]'(by omega) := rfl
      rw [hF1_eq', hF1_eq2] at hg
      simpa [h1, h2, gap3] using hg.symm
    have hR1_first : n - 3 ≤ (F1.reverse[0]'(List.length_pos_of_ne_nil hR1_ne)).val := by
      have hlen : 0 < F1.length := List.length_pos_of_ne_nil hF1_ne
      simpa [F1, List.getElem_reverse, List.getLast_eq_getElem] using hF1_last
    have hR1_last : (F1.reverse.getLast hR1_ne).val ≤ 2 := by
      have hlen : 0 < F1.length := List.length_pos_of_ne_nil hF1_ne
      simpa [F1, List.getLast_eq_getElem, List.getElem_reverse] using hF1_first
    have hcat : ∀ {L₁ L₂ : List (Fin n)} (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []),
        (∀ t, (ht : t + 1 < L₁.length) → gap3 (L₁[t]'(by omega)) (L₁[t + 1]'ht)) →
        (∀ t, (ht : t + 1 < L₂.length) → gap3 (L₂[t]'(by omega)) (L₂[t + 1]'ht)) →
        gap3 (L₁.getLast h₁) (L₂[0]'(List.length_pos_of_ne_nil h₂)) →
        (∀ t, (ht : t + 1 < (L₁ ++ L₂).length) →
          gap3 ((L₁ ++ L₂)[t]'(by omega)) ((L₁ ++ L₂)[t + 1]'ht)) := by
      intro L₁ L₂ h₁ h₂ ha1 ha2 hbd t ht
      by_cases hlt : t + 1 < L₁.length
      · simpa [List.getElem_append_left (by omega : t < L₁.length),
          List.getElem_append_left hlt] using ha1 t hlt
      · by_cases heq : t + 1 = L₁.length
        · have ht1 : t = L₁.length - 1 := by omega
          have hL := List.getElem_append_left (bs := L₂) (by omega : t < L₁.length)
            (h' := Nat.lt_of_succ_lt ht)
          have hR := List.getElem_append_right (as := L₁) (bs := L₂) (by omega : L₁.length ≤ t + 1)
            (h₂ := ht)
          have hlast_eq : L₁[t]'(by omega) = L₁.getLast h₁ := by
            simp [ht1, List.getLast_eq_getElem]
          have hfst_eq : L₂[t + 1 - L₁.length]'(by simp at ht; omega) =
              L₂[0]'(List.length_pos_of_ne_nil h₂) := by simp [heq]
          simpa [hL, hR, hlast_eq, hfst_eq] using hbd
        · have hR1 := List.getElem_append_right (as := L₁) (bs := L₂) (by omega : L₁.length ≤ t)
            (h₂ := Nat.lt_of_succ_lt ht)
          have hR2 := List.getElem_append_right (as := L₁) (bs := L₂) (by omega : L₁.length ≤ t + 1)
            (h₂ := ht)
          have hg := ha2 (t - L₁.length) (by simp at ht; omega)
          have hidx_eq : L₂[t - L₁.length + 1]'(by simp at ht; omega) =
              L₂[t + 1 - L₁.length]'(by simp at ht; omega) := by
            congr 1; omega
          rw [hR1, hR2, ← hidx_eq]; exact hg
    have h01_ne : F0 ++ F1.reverse ≠ [] := List.append_ne_nil_of_left_ne_nil hF0_ne _
    have h01_bd : gap3 (F0.getLast hF0_ne) (F1.reverse[0]'(List.length_pos_of_ne_nil hR1_ne)) := by
      have hm1 := (F0.getLast hF0_ne).isLt
      have hm2 := (F1.reverse[0]'(List.length_pos_of_ne_nil hR1_ne)).isLt
      exact ⟨by omega, by omega⟩
    have h01_adj := hcat hF0_ne hR1_ne hF0_adj hR1_adj h01_bd
    have h01_last : ((F0 ++ F1.reverse).getLast h01_ne).val ≤ 2 := by
      simpa [List.getLast_append_of_ne_nil _ hR1_ne] using hR1_last
    have h012_bd : gap3 ((F0 ++ F1.reverse).getLast h01_ne)
        (F2[0]'(List.length_pos_of_ne_nil hF2_ne)) := ⟨by omega, by omega⟩
    have hadj : ∀ t, (ht : t + 1 < ord.length) →
        (ord[t]'(by omega)).val ≤ (ord[t + 1]'ht).val + 3 ∧
          (ord[t + 1]'ht).val ≤ (ord[t]'(by omega)).val + 3 := by
      intro t ht
      rw [List.getElem_of_eq hord_f _, List.getElem_of_eq hord_f _]
      exact hcat h01_ne hF2_ne h01_adj hF2_adj h012_bd t (by rwa [← hord_f])
    have hends : (ord[0]'(by omega)).val ≤ 2 ∧ n - 3 ≤ (ord[n - 1]'(by omega)).val := by
      have h0eq : ord[0]'(by omega) = F0[0]'(List.length_pos_of_ne_nil hF0_ne) := by
        rw [List.getElem_of_eq hord_f _]
        rw [List.getElem_append_left (by
          rw [List.length_append]
          exact Nat.lt_of_lt_of_le (List.length_pos_of_ne_nil hF0_ne) (Nat.le_add_right _ _))]
        exact List.getElem_append_left (List.length_pos_of_ne_nil hF0_ne)
      have hn1_eq : ord[n - 1]'(by omega) = F2.getLast hF2_ne := by
        have hlen12 : (F0 ++ F1.reverse ++ F2).length = n := by rw [← hord_f, hord_len]
        have hlt_ord : n - 1 < (F0 ++ F1.reverse ++ F2).length := by omega
        have hget : (F0 ++ F1.reverse ++ F2)[n - 1]'hlt_ord =
            (F0 ++ F1.reverse ++ F2).getLast (List.append_ne_nil_of_right_ne_nil _ hF2_ne) := by
          simp only [List.getLast_eq_getElem]; congr 1; exact congrArg (· - 1) hlen12.symm
        rw [List.getElem_of_eq hord_f _, hget]
        exact List.getLast_append_of_ne_nil _ hF2_ne
      exact ⟨by rw [h0eq]; exact hF0_first, by rw [hn1_eq]; exact hF2_last⟩
    rcases s with ⟨sv, hsv⟩
    dsimp only
    by_cases hs0 : sv = 0
    · rw [hs0, a.idx_zero]
      have h1 := a.idx_succ_fin ⟨0, by omega⟩
      have h0_le := hends.1
      have hord0 : a.pos ⟨0, by omega⟩ = ord[0]'(by omega) := rfl
      unfold stepJumpCost; rw [h1, hord0]; split_ifs <;> omega
    · by_cases hsn : sv = n
      · rw [hsn, a.idx_succ_n]
        have hn1 := a.idx_succ_fin ⟨n - 1, by omega⟩
        dsimp only at hn1
        have hn1' : a.idx n = (a.pos ⟨n - 1, by omega⟩).val + 1 := by
          rwa [show (n - 1) + 1 = n by omega] at hn1
        have hlast_ge := hends.2
        have hordn : a.pos ⟨n - 1, by omega⟩ = ord[n - 1]'(by omega) := rfl
        unfold stepJumpCost; rw [hn1', hordn]; split_ifs <;> omega
      · have ht1 : sv - 1 < n := by omega
        have ht2 : sv < n := by omega
        have h1 := a.idx_succ_fin ⟨sv - 1, ht1⟩
        have h2 := a.idx_succ_fin ⟨sv, ht2⟩
        dsimp only at h1 h2
        have h1' : a.idx sv = (a.pos ⟨sv - 1, ht1⟩).val + 1 := by
          rwa [show sv - 1 + 1 = sv by omega] at h1
        have h2' : a.idx (sv + 1) = (a.pos ⟨sv, ht2⟩).val + 1 := h2
        have hord1 : a.pos ⟨sv - 1, ht1⟩ = ord[sv - 1]'(by omega) := rfl
        have hord2 : a.pos ⟨sv, ht2⟩ = ord[sv]'(by omega) := rfl
        have hadj' := hadj (sv - 1) (by omega)
        rw [show (ord[sv - 1 + 1]'(by omega)).val = (ord[sv]'(by omega)).val by congr 2; omega] at hadj'
        unfold stepJumpCost; rw [h1', h2', hord1, hord2]; split_ifs <;> omega

/-- **Example 8.7 (`UBBB`, repaired `2n + 2` `ABS` lower bound):**
`c^* a c^* b c^*` is unbounded in `ABS` (`≥ 2 * n + 2` on `b c^n a`) and `2`-bounded in
`HAM`, `REV`, and `MAX`. -/
theorem ex87_ubbb :
    (∀ k : ℕ, ¬ jfaBoundedABS ex87NFA k) ∧
      (∀ n : ℕ, ∀ a : JumpSeq (n + 2),
        ex87NFA.accepts (permWord ((1 : Fin 3) :: List.replicate n 2 ++ [0])
          (JumpSeq.castLen (by simp) a)) →
          2 * n + 2 ≤ jumpCostABS a) ∧
      jfaBoundedHAM ex87NFA 2 ∧ jfaBoundedREV ex87NFA 2 ∧ jfaBoundedMAX ex87NFA 2 := by
  have hsum_range : ∀ (m s : ℕ) (f : ℕ → ℕ), (∀ i < m, f (s + i) ≠ f (s + i + 1)) →
      Int.natAbs ((f (s + m) : ℤ) - f s) ≤
        natRangeSum (fun i => stepJumpCost (f (s + i)) (f (s + i + 1))) m + m := by
    intro m s f hne
    induction m with
    | zero => simp [natRangeSum]
    | succ m ih =>
        have ih' := ih (fun i hi => hne i (by omega))
        have hstep_ne := hne m (Nat.lt_succ_self m)
        have hd : Int.natAbs ((f (s + (m + 1)) : ℤ) - f (s + m)) ≤
            stepJumpCost (f (s + m)) (f (s + m + 1)) + 1 := by
          rw [stepJumpCost_eq_natAbs]
          have hpos : 0 < Int.natAbs ((f (s + m + 1) : ℤ) - f (s + m)) := by omega
          rw [show s + (m + 1) = s + m + 1 by omega]; omega
        have htri : Int.natAbs ((f (s + (m + 1)) : ℤ) - f s) ≤
            Int.natAbs ((f (s + (m + 1)) : ℤ) - f (s + m)) + Int.natAbs ((f (s + m) : ℤ) - f s) := by
          have := Int.natAbs_add_le ((f (s + (m + 1)) : ℤ) - f (s + m)) ((f (s + m) : ℤ) - f s)
          simpa [sub_add_sub_cancel] using this
        simp only [natRangeSum]; omega
  have hsplit_sum : ∀ (f : ℕ → ℕ) (k m : ℕ), k ≤ m →
      natRangeSum f m = natRangeSum f k + natRangeSum (fun i => f (k + i)) (m - k) := by
    intro f k m hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp [natRangeSum]
    | succ d ih =>
        rw [Nat.add_succ]
        simp only [natRangeSum]
        rw [ih (by omega)]; omega
  have h_abs_lb : ∀ (n : ℕ) (a : JumpSeq (n + 2)),
      ex87NFA.accepts (permWord ((1 : Fin 3) :: List.replicate n 2 ++ [0])
        (JumpSeq.castLen (by simp) a)) →
        2 * n + 2 ≤ jumpCostABS a := by
    intro n a ha
    let w : List (Fin 3) := (1 : Fin 3) :: List.replicate n 2 ++ [0]
    have hw_len : w.length = n + 2 := by simp [w]
    let a' : JumpSeq w.length := JumpSeq.castLen hw_len.symm a
    have ha' : ex87NFA.accepts (permWord w a') := ha
    obtain ⟨p, q, hpq, hp0, hq1, _⟩ := (ex87NFA_accepts_iff (permWord w a')).mp ha'
    have hw_mid : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < n + 1), w[i]'(by simp [w]; omega) = 2 := by
      intro i hi1 hi2
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      dsimp only [w]
      rw [List.getElem_append_left (by simp; omega)]
      simp
    have hw_at : ∀ t : Fin w.length, (w[t.val]'t.isLt = 0 → t.val = n + 1) ∧
        (w[t.val]'t.isLt = 1 → t.val = 0) := by
      intro t; refine ⟨fun h0 => ?_, fun h1 => ?_⟩
      · rcases Nat.eq_zero_or_pos t.val with h | h
        · simp [w, h] at h0
        · by_cases hlt : t.val < n + 1
          · have h2 := hw_mid t.val h hlt
            exact absurd (h2.symm.trans h0) (by decide)
          · omega
      · by_cases h0 : t.val = 0
        · exact h0
        · by_cases hlt : t.val < n + 1
          · have h2 := hw_mid t.val (by omega) hlt
            exact absurd (h2.symm.trans h1) (by decide)
          · have hlast : t.val = n + 1 := by omega
            have h0' : w[t.val]'t.isLt = 0 := by simp [w, hlast]
            exact absurd (h0'.symm.trans h1) (by decide)
    have hp_len : p.val < n + 2 := by have h := p.isLt; simp [permWord_length, w] at h; omega
    have hq_len : q.val < n + 2 := by have h := q.isLt; simp [permWord_length, w] at h; omega
    let p' : Fin w.length := ⟨p.val, by omega⟩
    let q' : Fin w.length := ⟨q.val, by omega⟩
    have hp_val : (permWord w a')[p.val]'p.isLt = w[(a'.pos p').val]'(a'.pos p').isLt := by
      unfold permWord; rw [List.getElem_ofFn]; rfl
    have hq_val : (permWord w a')[q.val]'q.isLt = w[(a'.pos q').val]'(a'.pos q').isLt := by
      unfold permWord; rw [List.getElem_ofFn]; rfl
    have hap : (a.pos ⟨p.val, hp_len⟩).val = n + 1 := by
      have := (hw_at (a'.pos p')).1 (hp_val.symm.trans hp0)
      simpa [a', JumpSeq.castLen_pos_val] using this
    have haq : (a.pos ⟨q.val, hq_len⟩).val = 0 := by
      have := (hw_at (a'.pos q')).2 (hq_val.symm.trans hq1)
      simpa [a', JumpSeq.castLen_pos_val] using this
    have hidx_p : a.idx (p.val + 1) = n + 2 := by
      rw [a.idx_succ_fin ⟨p.val, hp_len⟩, hap]
    have hidx_q : a.idx (q.val + 1) = 1 := by
      rw [a.idx_succ_fin ⟨q.val, hq_len⟩, haq]
    let g : ℕ → ℕ := fun i => stepJumpCost (a.idx i) (a.idx (i + 1))
    have hne : ∀ s m : ℕ, s + m ≤ n + 3 → ∀ i < m, a.idx (s + i) ≠ a.idx (s + i + 1) :=
      fun s m hsm i hi => a.idx_ne_of_lt (Nat.lt_succ_self _) (by omega)
    have h1 := hsum_range (p.val + 1) 0 a.idx (hne 0 (p.val + 1) (by omega))
    have h2 := hsum_range (q.val - p.val) (p.val + 1) a.idx (hne (p.val + 1) (q.val - p.val) (by omega))
    have h3 := hsum_range (n + 2 - q.val) (q.val + 1) a.idx (hne (q.val + 1) (n + 2 - q.val) (by omega))
    simp only [Nat.zero_add, JumpSeq.idx_zero, hidx_p] at h1
    rw [show p.val + 1 + (q.val - p.val) = q.val + 1 by omega, hidx_p, hidx_q] at h2
    rw [show q.val + 1 + (n + 2 - q.val) = n + 3 by omega, hidx_q, a.idx_succ_n] at h3
    have hd1 : Int.natAbs (((n + 2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = n + 2 := by omega
    have hd2 : Int.natAbs (((1 : ℕ) : ℤ) - ((n + 2 : ℕ) : ℤ)) = n + 1 := by omega
    have hd3 : Int.natAbs (((n + 3 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = n + 2 := by omega
    rw [hd1] at h1; rw [hd2] at h2; rw [hd3] at h3
    have hsA := hsplit_sum g (p.val + 1) (n + 3) (by omega)
    have hsB := hsplit_sum (fun i => g (p.val + 1 + i)) (q.val - p.val) (n + 3 - (p.val + 1)) (by omega)
    have hcong : natRangeSum (fun i => g (p.val + 1 + (q.val - p.val + i))) (n + 3 - (p.val + 1) - (q.val - p.val)) =
        natRangeSum (fun i => g (q.val + 1 + i)) (n + 2 - q.val) := by
      rw [show n + 3 - (p.val + 1) - (q.val - p.val) = n + 2 - q.val by omega]
      congr 1; ext i; simp [Nat.add_assoc, show p.val + 1 + (q.val - p.val + i) = q.val + 1 + i by omega]
    have hjc : jumpCostABS a = natRangeSum g (p.val + 1) +
        natRangeSum (fun i => g (p.val + 1 + i)) (q.val - p.val) +
        natRangeSum (fun i => g (q.val + 1 + i)) (n + 2 - q.val) := by
      change natRangeSum g (n + 2 + 1) = _
      rw [show n + 2 + 1 = n + 3 by omega, hsA, hsB, hcong]; omega
    dsimp only [g] at hjc
    omega
  refine ⟨?_, h_abs_lb, ?_⟩
  · intro k hbdd
    let w : List (Fin 3) := (1 : Fin 3) :: List.replicate k 2 ++ [0]
    have hw_len : w.length = k + 2 := by simp [w]
    let sw := swapPosSeq (n := w.length) ⟨0, by rw [hw_len]; omega⟩ ⟨k + 1, by rw [hw_len]; omega⟩
    have hw_acc : jfaAccepts ex87NFA w := by
      refine ⟨sw, (ex87NFA_accepts_iff (permWord w sw)).mpr ?_⟩
      refine ⟨⟨0, by simp [permWord_length, hw_len]⟩, ⟨k + 1, by simp [permWord_length, hw_len]⟩,
        by dsimp only; omega, ?_, ?_, fun t ht0 htk => ?_⟩
      · have hp : (sw.pos ⟨0, by rw [hw_len]; omega⟩).val = k + 1 :=
          congrArg Fin.val (swapPosSeq_left _ _)
        have hperm0 : (permWord w sw)[0]'(by simp [permWord_length, hw_len]) =
            w[(sw.pos ⟨0, by rw [hw_len]; omega⟩).val]'((sw.pos ⟨0, by rw [hw_len]; omega⟩).isLt) := by
          unfold permWord; rw [List.getElem_ofFn]; rfl
        have hget : w[(sw.pos ⟨0, by rw [hw_len]; omega⟩).val]'((sw.pos ⟨0, by rw [hw_len]; omega⟩).isLt) =
            w[k + 1]'(by simp [w]) := by
          have : ∀ {i j : ℕ} (hi : i < w.length) (hj : j < w.length), i = j → w[i]'hi = w[j]'hj := by
            rintro i _ hi _ rfl; rfl
          exact this _ _ hp
        exact hperm0.trans (hget.trans (by simp [w]))
      · have hp : (sw.pos ⟨k + 1, by rw [hw_len]; omega⟩).val = 0 :=
          congrArg Fin.val (swapPosSeq_right _ _)
        have hpermk : (permWord w sw)[k + 1]'(by simp [permWord_length, hw_len]) =
            w[(sw.pos ⟨k + 1, by rw [hw_len]; omega⟩).val]'((sw.pos ⟨k + 1, by rw [hw_len]; omega⟩).isLt) := by
          unfold permWord; rw [List.getElem_ofFn]; rfl
        have hget : w[(sw.pos ⟨k + 1, by rw [hw_len]; omega⟩).val]'((sw.pos ⟨k + 1, by rw [hw_len]; omega⟩).isLt) =
            w[0]'(by simp [w]) := by
          have : ∀ {i j : ℕ} (hi : i < w.length) (hj : j < w.length), i = j → w[i]'hi = w[j]'hj := by
            rintro i _ hi _ rfl; rfl
          exact this _ _ hp
        exact hpermk.trans (hget.trans (by simp [w]))
      · have hne0 : t.val ≠ 0 := fun h => ht0 (Fin.ext h)
        have hnek : t.val ≠ k + 1 := fun h => htk (Fin.ext h)
        have ht_lt : t.val < w.length := by rw [← permWord_length w sw]; exact t.isLt
        have hpos : ((sw.pos ⟨t.val, ht_lt⟩) : Fin w.length).val = t.val := by
          have h1 : (⟨t.val, ht_lt⟩ : Fin w.length) ≠ ⟨0, by rw [hw_len]; omega⟩ := fun h =>
            hne0 (by simpa using congrArg Fin.val h)
          have h2 : (⟨t.val, ht_lt⟩ : Fin w.length) ≠ ⟨k + 1, by rw [hw_len]; omega⟩ := fun h =>
            hnek (by simpa using congrArg Fin.val h)
          rw [swapPosSeq_other _ _ _ h1 h2]
        have hget_congr : ∀ {l : List (Fin 3)} {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
            i = j → l[i]'hi = l[j]'hj := by rintro l i _ hi _ rfl; rfl
        have hperm_t : (permWord w sw)[t.val]'t.isLt =
            w[(sw.pos ⟨t.val, ht_lt⟩).val]'((sw.pos ⟨t.val, ht_lt⟩).isLt) := by
          unfold permWord; rw [List.getElem_ofFn]; rfl
        rw [hperm_t, hget_congr _ ht_lt hpos]
        obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hne0
        have hm : m < k := by rw [hw_len] at ht_lt; omega
        have hget2 : w[m.succ]'(by omega) = 2 := by
          dsimp only [w]
          rw [List.getElem_append_left (by simp; omega)]
          simp
        rw [hget_congr ht_lt (by omega : m.succ < w.length) hm_eq, hget2]
    obtain ⟨a, ha, hca⟩ := hbdd w hw_acc
    have hpeq : permWord ((1 : Fin 3) :: List.replicate k 2 ++ [0])
        (JumpSeq.castLen (by simp) (JumpSeq.castLen hw_len a)) = permWord w a := by
      have hget_congr : ∀ {l : List (Fin 3)} {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
          i = j → l[i]'hi = l[j]'hj := by rintro l i _ hi _ rfl; rfl
      apply List.ext_getElem (by simp [permWord_length, hw_len])
      intro i hi1 hi2
      unfold permWord at hi1 hi2 ⊢
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact hget_congr _ _ (by simp [JumpSeq.castLen_pos_val])
    have hlb := h_abs_lb k (JumpSeq.castLen hw_len a) (by rw [hpeq]; exact ha)
    have hcast_abs : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (b : JumpSeq m₁),
        jumpCostABS (JumpSeq.castLen h b) = jumpCostABS b := by
      rintro m₁ _ rfl b; rfl
    have hce := hcast_abs hw_len a
    omega
  · have h_upper : ∀ w : List (Fin 3), jfaAccepts ex87NFA w →
        (∃ a : JumpSeq w.length, ex87NFA.accepts (permWord w a) ∧ jumpCostHAM w a ≤ 2) ∧
        (∃ a : JumpSeq w.length, ex87NFA.accepts (permWord w a) ∧
          jumpCostREV a ≤ 2 ∧ jumpCostMAX a ≤ 2) := by
      intro w ⟨a0, ha0⟩
      obtain ⟨p0, q0, _, hp0, hq0, hall0⟩ := (ex87NFA_accepts_iff (permWord w a0)).mp ha0
      let p : Fin w.length := a0.pos ⟨p0.val, by simpa [permWord_length] using p0.isLt⟩
      let q : Fin w.length := a0.pos ⟨q0.val, by simpa [permWord_length] using q0.isLt⟩
      have hwp : w[p.val]'p.isLt = 0 := by simpa [permWord, p] using hp0
      have hwq : w[q.val]'q.isLt = 1 := by simpa [permWord, q] using hq0
      have hne_pq : p ≠ q := fun h => by
        have heq : (0 : Fin 3) = 1 := by
          calc (0 : Fin 3) = w[p.val]'p.isLt := hwp.symm
            _ = w[q.val]'q.isLt := by congr 1; simp [h]
            _ = 1 := hwq
        exact absurd heq (by decide)
      have hwall : ∀ t : Fin w.length, t ≠ p → t ≠ q → w[t.val]'t.isLt = 2 := by
        intro t htp htq
        obtain ⟨s, hs⟩ := a0.surj t
        let s' : Fin (permWord w a0).length := ⟨s.val, by simp [permWord_length]⟩
        have hs0 : s' ≠ p0 := fun h => htp (by
          rw [← hs]
          exact congrArg a0.pos (Fin.ext (by simpa [s'] using congrArg Fin.val h)))
        have hs1 : s' ≠ q0 := fun h => htq (by
          rw [← hs]
          exact congrArg a0.pos (Fin.ext (by simpa [s'] using congrArg Fin.val h)))
        have hws := hall0 s' hs0 hs1
        simpa [permWord, hs, s'] using hws
      by_cases hpq : p.val < q.val
      · have hw_acc : ex87NFA.accepts w :=
          (ex87NFA_accepts_iff w).mpr ⟨p, q, hpq, hwp, hwq, hwall⟩
        exact ⟨⟨JumpSeq.id w.length, by simpa [permWord_id] using hw_acc,
            by simp [jumpCostHAM, hammingDist_eq_card rfl]⟩,
          ⟨JumpSeq.id w.length, by simpa [permWord_id] using hw_acc,
            le_trans (jumpCostREV_le_jumpCostABS _) (by simp), by simp⟩⟩
      · have hqp : q.val < p.val := by omega
        have hham : ∃ a : JumpSeq w.length, ex87NFA.accepts (permWord w a) ∧ jumpCostHAM w a ≤ 2 := by
          let a := swapPosSeq p q
          refine ⟨a, (ex87NFA_accepts_iff (permWord w a)).mpr ?_,
            jumpCostHAM_swapPosSeq_le_two w p q⟩
          refine ⟨⟨q.val, by simp [permWord_length]⟩, ⟨p.val, by simp [permWord_length]⟩, hqp,
            ?_, ?_, fun t htq htp => ?_⟩
          · simp [permWord, a, swapPosSeq, hne_pq.symm, hwp]
          · simp [permWord, a, swapPosSeq, hwq]
          · have ht1 : (⟨t.val, by simpa [permWord_length] using t.isLt⟩ : Fin w.length) ≠ q :=
              fun h => htq (Fin.ext (by simpa using congrArg Fin.val h))
            have ht2 : (⟨t.val, by simpa [permWord_length] using t.isLt⟩ : Fin w.length) ≠ p :=
              fun h => htp (Fin.ext (by simpa using congrArg Fin.val h))
            simpa [permWord, a, swapPosSeq, ht1, ht2] using
              hwall ⟨t.val, by simpa [permWord_length] using t.isLt⟩ ht2 ht1
        have hrm : ∃ a : JumpSeq w.length, ex87NFA.accepts (permWord w a) ∧
            jumpCostREV a ≤ 2 ∧ jumpCostMAX a ≤ 2 := by
          let rp : Fin 3 := ⟨p.val % 3, Nat.mod_lt _ (by omega)⟩
          let rq : Fin 3 := ⟨q.val % 3, Nat.mod_lt _ (by omega)⟩
          let f : Fin 3 → Fin 3 :=
            if rp = rq then fun x => if x = rp then 1 else if x = 1 then rp else x
            else fun x => if x = rp then 0 else if x = rq then 2 else 1
          have hf_inj : Function.Injective f := by
            have hall : ∀ (a b x y : Fin 3),
                (if a = b then (if x = a then (1 : Fin 3) else if x = 1 then a else x)
                  else (if x = a then 0 else if x = b then 2 else 1)) =
                (if a = b then (if y = a then (1 : Fin 3) else if y = 1 then a else y)
                  else (if y = a then 0 else if y = b then 2 else 1)) →
                x = y := by decide
            intro x y hxy
            by_cases hrpq : rp = rq
            · exact hall rp rq x y (by simpa [f, hrpq] using hxy)
            · exact hall rp rq x y (by simpa [f, hrpq] using hxy)
          let j : Fin w.length → Fin 3 := fun t => f ⟨t.val % 3, Nat.mod_lt _ (by omega)⟩
          let a := bucketOrderJumpSeq w.length 3 j
          let ord := bucketOrder w.length 3 j
          have hnod : ord.Nodup := (bucketOrder_perm w.length 3 j).nodup_iff.mpr (List.nodup_finRange w.length)
          have hipq : ∃ ip iq, ∃ (hip : ip < ord.length) (hiq : iq < ord.length),
              ip < iq ∧ ord[ip]'hip = p ∧ ord[iq]'hiq = q := by
            let B0 := bucketList w.length j 0
            let B1 := bucketList w.length j 1
            let B2 := bucketList w.length j 2
            have hord_app : ord = B0 ++ B1 ++ B2 := by
              simp [ord, bucketOrder, List.range_succ, B0, B1, B2]
            by_cases hrpq : rp = rq
            · have hp1 : p ∈ B1 := by
                simp [B1, bucketList, j, f, hrpq, rp]
              have hq1 : q ∈ B1 := by
                simp [B1, bucketList, j, f, hrpq, rq, rp]
              obtain ⟨ip', hip', hbp⟩ := List.mem_iff_getElem.mp hp1
              obtain ⟨iq', hiq', hbq⟩ := List.mem_iff_getElem.mp hq1
              have hrev : B1.Pairwise (fun u v : Fin w.length => v.val < u.val) := by
                dsimp only [B1, bucketList]; simp only [show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte]
                rw [List.pairwise_reverse]
                exact List.Pairwise.filter _ (List.pairwise_iff_getElem.mpr fun a1 a2 _ _ h => by simp [h])
              have hipq' : ip' < iq' := by
                by_contra hle
                have hne_i : ip' ≠ iq' := fun h => hne_pq (by
                  subst h; exact hbp.symm.trans hbq)
                have hlt := (List.pairwise_iff_getElem.mp hrev) iq' ip' hiq' hip' (by omega)
                rw [hbq, hbp] at hlt; omega
              refine ⟨B0.length + ip', B0.length + iq', by simp [hord_app]; omega,
                by simp [hord_app]; omega, by omega, ?_, ?_⟩
              · simp only [hord_app]
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
                simpa using hbp
              · simp only [hord_app]
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
                simpa using hbq
            · have hp0 : p ∈ B0 := by simp [B0, bucketList, j, f, hrpq, rp]
              have hq2 : q ∈ B2 := by simp [B2, bucketList, j, f, hrpq, rq, Ne.symm hrpq]
              obtain ⟨ip', hip', hbp⟩ := List.mem_iff_getElem.mp hp0
              obtain ⟨iq', hiq', hbq⟩ := List.mem_iff_getElem.mp hq2
              refine ⟨ip', B0.length + B1.length + iq', by simp [hord_app]; omega,
                by simp [hord_app]; omega, by omega, ?_, ?_⟩
              · simp only [hord_app]
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hip']
                exact hbp
              · simp only [hord_app]
                rw [List.getElem_append_right (by simp)]
                simpa using hbq
          obtain ⟨ip, iq, hip, hiq, hipq, hord_p, hord_q⟩ := hipq
          have hord_len : ord.length = w.length := bucketOrder_length w.length 3 j
          refine ⟨a, (ex87NFA_accepts_iff (permWord w a)).mpr ?_,
            (mod3_bucket_max_rev_le_two w.length f hf_inj).2,
            (mod3_bucket_max_rev_le_two w.length f hf_inj).1⟩
          refine ⟨⟨ip, by simp [permWord_length, hord_len] at hip ⊢; exact hip⟩,
            ⟨iq, by simp [permWord_length, hord_len] at hiq ⊢; exact hiq⟩, hipq,
            ?_, ?_, fun t htp htq => ?_⟩
          · have hord_p' : (bucketOrder w.length 3 j)[ip]'(by omega) = p := hord_p
            simp [permWord, a, bucketOrderJumpSeq, hord_p', hwp]
          · have hord_q' : (bucketOrder w.length 3 j)[iq]'(by omega) = q := hord_q
            simp [permWord, a, bucketOrderJumpSeq, hord_q', hwq]
          · have ht_len : t.val < ord.length := by simpa [permWord_length, hord_len] using t.isLt
            have htp' : t.val ≠ ip := fun h => htp (Fin.ext (by simpa using h))
            have htq' : t.val ≠ iq := fun h => htq (Fin.ext (by simpa using h))
            have hord_ne_p : ord[t.val]'ht_len ≠ p := fun h =>
              htp' ((List.Nodup.getElem_inj_iff hnod).mp (h.trans hord_p.symm))
            have hord_ne_q : ord[t.val]'ht_len ≠ q := fun h =>
              htq' ((List.Nodup.getElem_inj_iff hnod).mp (h.trans hord_q.symm))
            simpa [permWord, a, bucketOrderJumpSeq] using hwall (ord[t.val]'ht_len) hord_ne_p hord_ne_q
        exact ⟨hham, hrm⟩
    exact ⟨fun w hw => (h_upper w hw).1,
      fun w hw => let ⟨a, ha, hr, _⟩ := (h_upper w hw).2; ⟨a, ha, hr⟩,
      fun w hw => let ⟨a, ha, _, hm⟩ := (h_upper w hw).2; ⟨a, ha, hm⟩⟩

/-! ### `Example 8.9`: `(a + b)^* a` (`UBBU`) -/

/-- 2-state NFA recognizing `(a + b)^* a` over `Bool` (`true = a`, `false = b`, `Example 8.9`). -/
def ex89NFA : RS59NFA Bool Bool where
  start := fun b => !b
  step := fun _ σ b' => decide (b' = σ)
  accept := fun b => b

/-- `ex89NFA` accepts `w` iff `w` is nonempty and ends with `true`. -/
theorem ex89NFA_accepts_iff (w : List Bool) :
    ex89NFA.accepts w ↔ ∃ u : List Bool, w = u ++ [true] := by
  constructor
  · rintro ⟨q0, q1, h0, hr, h1⟩
    cases w with
    | nil =>
        simp [RS59NFA.reaches_nil] at hr; rw [hr] at h0
        have hq1 : q1 = false := by simpa [ex89NFA] using h0
        simp [hq1, ex89NFA] at h1
    | cons x xs =>
        have hlast : ∀ (q q' : Bool) (v : List Bool), v ≠ [] →
            ex89NFA.reaches q v q' → ∃ u, v = u ++ [q'] := by
          intro q q' v hv hr'
          induction v generalizing q with
          | nil => exact absurd rfl hv
          | cons y ys ih =>
              simp only [RS59NFA.reaches_cons] at hr'
              obtain ⟨qm, hs, hr''⟩ := hr'
              have hqm : qm = y := by simpa [ex89NFA] using hs
              rw [hqm] at hr''
              cases ys with
              | nil => simp [RS59NFA.reaches_nil] at hr''; exact ⟨[], by simp [hr'']⟩
              | cons z zs =>
                  obtain ⟨u', hu'⟩ := ih y (List.cons_ne_nil z zs) hr''
                  exact ⟨y :: u', by simp [hu']⟩
        obtain ⟨u, hu⟩ := hlast q0 q1 (x :: xs) (List.cons_ne_nil x xs) hr
        have hq1 : q1 = true := by simpa [ex89NFA] using h1
        exact ⟨u, by rwa [hq1] at hu⟩
  · rintro ⟨u, rfl⟩
    refine ⟨false, true, rfl, ?_, rfl⟩
    have hstep : ∀ (q : Bool) (v : List Bool) (a : Bool),
        ex89NFA.reaches q (v ++ [a]) a := by
      intro q v a
      induction v generalizing q with
      | nil => exact ⟨a, by simp [ex89NFA], rfl⟩
      | cons y ys ih => exact ⟨y, by simp [ex89NFA], ih y⟩
    exact hstep false u true

-- Helper rewriting `l[i] = l[j]` from an index equality without proof-dependency mismatches.
private theorem list_getElem_eq_of_idx {α : Type} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

-- If a nonempty list ends with `c`, it splits as `u ++ [c]`.
private theorem list_eq_dropLast_concat_of_last {α : Type} {u : List α} (hne : u ≠ []) {c : α}
    (hc : u[u.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) = c) :
    ∃ v : List α, u = v ++ [c] :=
  ⟨u.dropLast, by
    rw [← hc, ← List.getLast_eq_getElem hne]
    exact (List.dropLast_append_getLast hne).symm⟩

-- `permWord w (bucketOrderJumpSeq w.length B j)` maps `bucketOrder` via `w`.
private theorem permWord_bucketOrderJumpSeq {α : Type} (w : List α) (B : ℕ)
    (j : Fin w.length → Fin B) :
    permWord w (bucketOrderJumpSeq w.length B j) =
      (bucketOrder w.length B j).map (fun p : Fin w.length => w[p.val]'p.isLt) := by
  apply List.ext_getElem
  · simp [permWord_length, bucketOrder_length]
  · intro i h1 h2
    rw [permWord_getElem]
    simp [bucketOrderJumpSeq]

/-- **Example 8.9 (`UBBU`):** `(a + b)^* a` is `2`-bounded in `HAM` and `REV`, and unbounded in
`ABS` and `MAX`. -/
theorem ex89_ubbu :
    (∀ k : ℕ, ¬ jfaBoundedABS ex89NFA k) ∧
      jfaBoundedHAM ex89NFA 2 ∧ jfaBoundedREV ex89NFA 2 ∧
      (∀ k : ℕ, ¬ jfaBoundedMAX ex89NFA k) := by
  have hmax_unb : ∀ k : ℕ, ¬ jfaBoundedMAX ex89NFA k := by
    intro k hbdd
    let w : List Bool := true :: List.replicate (k + 2) false
    have hw_len : w.length = k + 3 := by simp [w]
    let sw := swapPosSeq (n := w.length) ⟨0, by rw [hw_len]; omega⟩
      ⟨k + 2, by rw [hw_len]; omega⟩
    have hperm_ne : permWord w sw ≠ [] :=
      List.ne_nil_of_length_pos (by simp [permWord_length, hw_len])
    have hw_last : (permWord w sw)[(permWord w sw).length - 1]'
        (Nat.sub_lt (List.length_pos_of_ne_nil hperm_ne) Nat.one_pos) = true := by
      rw [permWord_getElem]
      have hpos : (sw.pos ⟨(permWord w sw).length - 1,
          by simp [permWord_length, hw_len]⟩).val = 0 := by
        have hid : (⟨(permWord w sw).length - 1, by simp [permWord_length, hw_len]⟩ :
            Fin w.length) = ⟨k + 2, by rw [hw_len]; omega⟩ :=
          Fin.ext (by simp [permWord_length, hw_len])
        rw [hid, swapPosSeq_right]
      rw [list_getElem_eq_of_idx _ (by rw [hw_len]; omega) hpos]
      simp [w]
    have hw_acc : jfaAccepts ex89NFA w :=
      ⟨sw, (ex89NFA_accepts_iff (permWord w sw)).mpr
        (list_eq_dropLast_concat_of_last hperm_ne hw_last)⟩
    obtain ⟨a, ha, hcm⟩ := hbdd w hw_acc
    obtain ⟨u, hu⟩ := (ex89NFA_accepts_iff (permWord w a)).mp ha
    have ha_last : (permWord w a)[w.length - 1]'(by simp [permWord_length, hw_len]) = true := by
      have hlen_u : u.length = w.length - 1 := by
        have := congrArg List.length hu
        simp only [permWord_length, List.length_append, List.length_singleton] at this
        omega
      have heq : (permWord w a)[w.length - 1]'(by simp [permWord_length, hw_len]) =
          (u ++ [true])[u.length]'(by simp) := by
        rw [List.getElem_of_eq hu _, list_getElem_eq_of_idx _ _ hlen_u.symm]
      rw [heq]; simp
    rw [permWord_getElem] at ha_last
    have hpos_zero :
        a.pos ⟨w.length - 1, by rw [hw_len]; omega⟩ = ⟨0, by rw [hw_len]; omega⟩ := by
      let p := a.pos ⟨w.length - 1, by rw [hw_len]; omega⟩
      by_contra hne
      have hp_pos : 0 < p.val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp_pos)
      have hplt : p.val < k + 3 := Nat.lt_of_lt_of_le p.isLt (le_of_eq hw_len)
      have hfalse : w[p.val]'p.isLt = false := by
        rw [list_getElem_eq_of_idx _ (by rw [hw_len]; omega) hm]
        simp [w]
      exact absurd (hfalse.symm.trans ha_last) (by decide)
    have hge := max_ge_of_pos_last_zero (by rw [hw_len]; omega) a hpos_zero
    omega
  have habs_unb : ∀ k : ℕ, ¬ jfaBoundedABS ex89NFA k := fun k h =>
    hmax_unb k (lemma8_1_abs_implies_max ex89NFA k h)
  have hex_true : ∀ w : List Bool, jfaAccepts ex89NFA w →
      ∃ p : Fin w.length, w[p.val]'p.isLt = true := by
    intro w ⟨a0, ha0⟩
    obtain ⟨u, hu⟩ := (ex89NFA_accepts_iff (permWord w a0)).mp ha0
    have hw_pos : 0 < w.length := by
      have := congrArg List.length hu; simp [permWord_length] at this; omega
    refine ⟨a0.pos ⟨w.length - 1, by omega⟩, ?_⟩
    have hlast : (permWord w a0)[w.length - 1]'(by simp [permWord_length]; omega) = true := by
      have hlen_u : u.length = w.length - 1 := by
        have := congrArg List.length hu; simp [permWord_length] at this; omega
      have heq : (permWord w a0)[w.length - 1]'(by simp [permWord_length]; omega) =
          (u ++ [true])[u.length]'(by simp) := by
        rw [List.getElem_of_eq hu _, list_getElem_eq_of_idx _ _ hlen_u.symm]
      rw [heq]; simp
    simpa [permWord_getElem] using hlast
  have hham : jfaBoundedHAM ex89NFA 2 := by
    intro w hw
    obtain ⟨p, hwp⟩ := hex_true w hw
    let last : Fin w.length := ⟨w.length - 1, Nat.sub_lt p.pos Nat.one_pos⟩
    let a := swapPosSeq p last
    have hperm_ne : permWord w a ≠ [] :=
      List.ne_nil_of_length_pos (by simp [permWord_length]; exact p.pos)
    have ha_last : (permWord w a)[(permWord w a).length - 1]'
        (Nat.sub_lt (List.length_pos_of_ne_nil hperm_ne) Nat.one_pos) = true := by
      rw [permWord_getElem]
      have hpos : (a.pos ⟨(permWord w a).length - 1,
          by simp [permWord_length]; exact p.pos⟩).val = p.val := by
        have heq : (⟨(permWord w a).length - 1, by simp [permWord_length]; exact p.pos⟩ :
            Fin w.length) = last := Fin.ext (by simp [permWord_length, last])
        rw [heq, swapPosSeq_right]
      rw [list_getElem_eq_of_idx _ p.isLt hpos]
      exact hwp
    have ha_acc : ex89NFA.accepts (permWord w a) := (ex89NFA_accepts_iff (permWord w a)).mpr
      (list_eq_dropLast_concat_of_last hperm_ne ha_last)
    exact ⟨a, ha_acc, jumpCostHAM_swapPosSeq_le_two w p last⟩
  have hrev : jfaBoundedREV ex89NFA 2 := by
    intro w hw
    obtain ⟨p, hwp⟩ := hex_true w hw
    let j : Fin w.length → Fin 3 := fun t => if t = p then ⟨2, by omega⟩ else ⟨0, by omega⟩
    let a := bucketOrderJumpSeq w.length 3 j
    let ord := bucketOrder w.length 3 j
    have hord_app : ord =
        bucketList w.length j 0 ++ bucketList w.length j 1 ++ bucketList w.length j 2 := by
      simp [ord, bucketOrder, List.range_succ]
    have hp2 : p ∈ bucketList w.length j 2 := by simp [bucketList, j]
    have hb2_ne : bucketList w.length j 2 ≠ [] := List.ne_nil_of_mem hp2
    have hord_ne : ord ≠ [] := by
      rw [hord_app]; exact List.append_ne_nil_of_right_ne_nil _ hb2_ne
    have hlast_ord : ord.getLast hord_ne = p := by
      have hmem : ord.getLast hord_ne ∈ bucketList w.length j 2 := by
        have hcon : ord.getLast hord_ne = (bucketList w.length j 2).getLast hb2_ne := by
          have : ord.getLast hord_ne =
              (bucketList w.length j 0 ++ bucketList w.length j 1 ++
                bucketList w.length j 2).getLast
                (List.append_ne_nil_of_right_ne_nil _ hb2_ne) :=
            List.getLast_congr _ _ hord_app
          rw [this]; exact List.getLast_append_of_ne_nil _ hb2_ne
        rw [hcon]; exact List.getLast_mem hb2_ne
      simp only [bucketList, show (2 : ℕ) % 2 = 0 by decide, ↓reduceIte, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq] at hmem
      by_contra hne
      dsimp only [j] at hmem
      split_ifs at hmem with heq
      · exact absurd heq hne
    have hord_len : ord.length = w.length := bucketOrder_length w.length 3 j
    have hperm_ne : permWord w a ≠ [] :=
      List.ne_nil_of_length_pos (by simp [permWord_length]; exact p.pos)
    have ha_last : (permWord w a)[(permWord w a).length - 1]'
        (Nat.sub_lt (List.length_pos_of_ne_nil hperm_ne) Nat.one_pos) = true := by
      rw [permWord_getElem]
      have hpos_last : (a.pos ⟨(permWord w a).length - 1,
          by simp [permWord_length]; exact p.pos⟩).val = p.val := by
        have heq1 : a.pos ⟨(permWord w a).length - 1, by simp [permWord_length]; exact p.pos⟩ =
            ord[ord.length - 1]'(by rw [hord_len]; exact Nat.sub_lt p.pos Nat.one_pos) := by
          change ord[(permWord w a).length - 1]'_ = ord[ord.length - 1]'_
          exact list_getElem_eq_of_idx _ _ (by simp [permWord_length, hord_len])
        rw [heq1, ← List.getLast_eq_getElem hord_ne, hlast_ord]
      rw [list_getElem_eq_of_idx _ p.isLt hpos_last]
      exact hwp
    have ha_acc : ex89NFA.accepts (permWord w a) := (ex89NFA_accepts_iff (permWord w a)).mpr
      (list_eq_dropLast_concat_of_last hperm_ne ha_last)
    exact ⟨a, ha_acc, bucketOrderJumpSeq_rev_le w.length 1 j⟩
  exact ⟨habs_unb, hham, hrev, hmax_unb⟩

/-! ### `Example 8.10`: Odd-Run Alternating Language (`UUBB`) -/

/-- 5-state NFA accepting `((a(aa)^* b(bb)^*)^* + (b(bb)^* a(aa)^*)^*)(a^* + b^*)`
(`Example 8.10`). -/
def ex810NFA : RS59NFA (Option (Bool × Bool)) Bool where
  start := fun s => decide (s = none)
  step := fun s σ s' =>
    match s with
    | none => decide (s' = some (σ, true))
    | some (c, odd) =>
        if σ = c then decide (s' = some (c, !odd))
        else odd && decide (s' = some (σ, true))
  accept := fun _ => true

/-- `ex810NFA` rejects `[true, true, false, true, false]` (`aabab`, checking literal witness
failure). -/
theorem ex810NFA_rejects_aabab : ¬ ex810NFA.accepts [true, true, false, true, false] := by
  rintro ⟨s0, _, h0, hr, _⟩
  have hs0 : s0 = none := by simpa [ex810NFA] using h0
  subst hs0
  rcases hr with ⟨s1, h1, s2, h2, s3, h3, _⟩
  have hs1 : s1 = some (true, true) := by simpa [ex810NFA] using h1
  subst hs1
  have hs2 : s2 = some (true, false) := by simpa [ex810NFA] using h2
  subst hs2
  simp [ex810NFA] at h3

-- Forbidden 4-factor `[true, false, false, true]` in any accepting run of `ex810NFA`.
private theorem ex810_no_TFBT (s s' : Option (Bool × Bool)) :
    ¬ ex810NFA.reaches s [true, false, false, true] s' := by
  rintro ⟨s1, h1, s2, h2, s3, h3, s4, h4, _⟩
  rcases s with _ | ⟨_ | _, _ | _⟩
  · simp [ex810NFA] at h1; subst h1
    simp [ex810NFA] at h2; subst h2
    simp [ex810NFA] at h3; subst h3
    simp [ex810NFA] at h4
  · simp [ex810NFA] at h1
  · simp [ex810NFA] at h1; subst h1
    simp [ex810NFA] at h2; subst h2
    simp [ex810NFA] at h3; subst h3
    simp [ex810NFA] at h4
  · simp [ex810NFA] at h1; subst h1
    simp [ex810NFA] at h2; subst h2
    simp [ex810NFA] at h3; subst h3
    simp [ex810NFA] at h4
  · simp [ex810NFA] at h1; subst h1
    simp [ex810NFA] at h2

-- Greedy local swap ordering guaranteeing odd non-final runs and `MAX ≤ 2` (`Example 8.10`).
private def greedyOddAux (w : List Bool) (c : Bool) (i : ℕ) : List (Fin w.length) :=
  if hi : i < w.length then
    if hwi : w[i]'hi ≠ c then
      ⟨i, hi⟩ :: greedyOddAux w (w[i]'hi) (i + 1)
    else if hi1 : i + 1 < w.length then
      if w[i + 1]'hi1 = c then
        ⟨i, hi⟩ :: ⟨i + 1, hi1⟩ :: greedyOddAux w c (i + 2)
      else
        ⟨i + 1, hi1⟩ :: ⟨i, hi⟩ :: greedyOddAux w c (i + 2)
    else
      [⟨i, hi⟩]
  else
    []
termination_by w.length - i
decreasing_by all_goals omega

private theorem greedyOddAux_perm (w : List Bool) (c : Bool) (i : ℕ) :
    (greedyOddAux w c i).Perm ((List.finRange w.length).drop i) := by
  have hdrop : ∀ (k : ℕ) (hk : k < w.length),
      (List.finRange w.length).drop k = ⟨k, hk⟩ :: (List.finRange w.length).drop (k + 1) := by
    intro k hk
    apply List.ext_getElem (by simp; omega)
    intro r h1 h2
    cases r with
    | zero => simp [List.getElem_drop]
    | succ r' => simp [List.getElem_drop]; omega
  have hgen : ∀ (d : ℕ) (c : Bool) (i : ℕ), w.length - i = d →
      (greedyOddAux w c i).Perm ((List.finRange w.length).drop i) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro c i hd
        unfold greedyOddAux
        split_ifs with hi hwi hi1 hw1
        · rw [hdrop i hi]
          exact List.Perm.cons _ (ih (w.length - (i + 1)) (by omega) _ (i + 1) rfl)
        · rw [hdrop i hi, hdrop (i + 1) hi1]
          exact List.Perm.cons _ (List.Perm.cons _
            (ih (w.length - (i + 2)) (by omega) c (i + 2) rfl))
        · rw [hdrop i hi, hdrop (i + 1) hi1]
          exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.cons _
            (ih (w.length - (i + 2)) (by omega) c (i + 2) rfl)))
        · rw [hdrop i hi, List.drop_of_length_le (by simp; omega)]
        · rw [List.drop_of_length_le (by simp; omega)]
  exact hgen (w.length - i) c i rfl

private theorem greedyOddAux_reaches (w : List Bool) (c : Bool) (i : ℕ) :
    ∃ q', ex810NFA.reaches (some (c, true))
      ((greedyOddAux w c i).map (fun p : Fin w.length => w[p.val]'p.isLt)) q' := by
  have hgen : ∀ (d : ℕ) (c : Bool) (i : ℕ), w.length - i = d →
      ∃ q', ex810NFA.reaches (some (c, true))
        ((greedyOddAux w c i).map (fun p : Fin w.length => w[p.val]'p.isLt)) q' := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro c i hd
        unfold greedyOddAux
        split_ifs with hi hwi hi1 hw1
        · obtain ⟨q', hq'⟩ := ih (w.length - (i + 1)) (by omega) (w[i]'hi) (i + 1) rfl
          exact ⟨q', ⟨some (w[i]'hi, true), by simp [ex810NFA, hwi], hq'⟩⟩
        · obtain ⟨q', hq'⟩ := ih (w.length - (i + 2)) (by omega) c (i + 2) rfl
          have hwi' : w[i]'hi = c := of_not_not hwi
          exact ⟨q', ⟨some (c, false), by simp [ex810NFA, hwi'],
            ⟨some (c, true), by simp [ex810NFA, hw1], hq'⟩⟩⟩
        · obtain ⟨q', hq'⟩ := ih (w.length - (i + 2)) (by omega) c (i + 2) rfl
          have hwi' : w[i]'hi = c := of_not_not hwi
          have hc_ne : c ≠ w[i + 1]'hi1 := Ne.symm hw1
          exact ⟨q', ⟨some (w[i + 1]'hi1, true), by simp [ex810NFA, hw1],
            ⟨some (c, true), by simp [ex810NFA, hwi', hc_ne], hq'⟩⟩⟩
        · have hwi' : w[i]'hi = c := of_not_not hwi
          exact ⟨some (c, false), ⟨some (c, false), by simp [ex810NFA, hwi'], rfl⟩⟩
        · exact ⟨some (c, true), rfl⟩
  exact hgen (w.length - i) c i rfl

private theorem greedyOddAux_bounds (w : List Bool) (c : Bool) (i : ℕ) (hi : i < w.length) :
    let L := greedyOddAux w c i
    ∃ hne : L ≠ [],
      (i ≤ (L[0]'(List.length_pos_of_ne_nil hne)).val ∧
        (L[0]'(List.length_pos_of_ne_nil hne)).val ≤ i + 1) ∧
      w.length ≤ (L.getLast hne).val + 2 ∧
      ∀ t, (ht : t + 1 < L.length) →
        (L[t]'(by omega)).val ≤ (L[t + 1]'ht).val + 3 ∧
          (L[t + 1]'ht).val ≤ (L[t]'(by omega)).val + 3 := by
  have hgen : ∀ (d : ℕ) (c : Bool) (i : ℕ), w.length - i = d → i < w.length →
      let L := greedyOddAux w c i
      ∃ hne : L ≠ [],
        (i ≤ (L[0]'(List.length_pos_of_ne_nil hne)).val ∧
          (L[0]'(List.length_pos_of_ne_nil hne)).val ≤ i + 1) ∧
        w.length ≤ (L.getLast hne).val + 2 ∧
        ∀ t, (ht : t + 1 < L.length) →
          (L[t]'(by omega)).val ≤ (L[t + 1]'ht).val + 3 ∧
            (L[t + 1]'ht).val ≤ (L[t]'(by omega)).val + 3 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro c i hd hi L
        have hL_eq : L = if hi' : i < w.length then
            if hwi : w[i]'hi' ≠ c then ⟨i, hi'⟩ :: greedyOddAux w (w[i]'hi') (i + 1)
            else if hi1 : i + 1 < w.length then
              if w[i + 1]'hi1 = c then ⟨i, hi'⟩ :: ⟨i + 1, hi1⟩ :: greedyOddAux w c (i + 2)
              else ⟨i + 1, hi1⟩ :: ⟨i, hi'⟩ :: greedyOddAux w c (i + 2)
            else [⟨i, hi'⟩]
          else [] := by dsimp only [L]; conv_lhs => rw [greedyOddAux]
        simp only [hi, ↓reduceDIte] at hL_eq
        split_ifs at hL_eq with hwi hi1 hw1
        · let T := greedyOddAux w (w[i]'hi) (i + 1)
          by_cases hi1' : i + 1 < w.length
          · obtain ⟨hneT, ⟨hT0a, hT0b⟩, hTlast, hTadj⟩ :=
              ih (w.length - (i + 1)) (by omega) (w[i]'hi) (i + 1) rfl hi1'
            have hneL : L ≠ [] := by rw [hL_eq]; simp
            refine ⟨hneL, ⟨by simp [hL_eq], by simp [hL_eq]⟩, ?_, fun t ht => ?_⟩
            · have hgl : L.getLast hneL = T.getLast hneT := by
                have : L = ⟨i, hi⟩ :: T := hL_eq
                rw [List.getLast_congr _ _ this]; exact List.getLast_cons hneT
              rw [hgl]; exact hTlast
            · cases t with
              | zero =>
                  have h0 : (L[0]'(by omega)).val = i := by simp [hL_eq]
                  have h1 : L[1]'ht = T[0]'(List.length_pos_of_ne_nil hneT) := by
                    simp [hL_eq, T]
                  dsimp only [T] at h1
                  rw [h0, h1]; omega
              | succ t' =>
                  have ht' : t' + 1 < T.length := by rw [hL_eq] at ht; simp at ht; exact ht
                  have h1 : L[t' + 1]'(by omega) = T[t']'(by omega) := by simp [hL_eq, T]
                  have h2 : L[t' + 2]'ht = T[t' + 1]'ht' := by simp [hL_eq, T]
                  rw [h1, h2]; exact hTadj t' ht'
          · have hTnil : T = [] := by
              dsimp only [T]; simp only [greedyOddAux, hi1', ↓reduceDIte]
            have hL_sing : L = [⟨i, hi⟩] := by
              rw [hL_eq, show greedyOddAux w (w[i]'hi) (i + 1) = [] from hTnil]
            have hneL : L ≠ [] := by rw [hL_sing]; simp
            refine ⟨hneL, ⟨by simp [hL_sing], by simp [hL_sing]⟩, ?_, fun t ht => by simp [hL_sing] at ht⟩
            simp [hL_sing]; omega
        · let T := greedyOddAux w c (i + 2)
          by_cases hi2 : i + 2 < w.length
          · obtain ⟨hneT, ⟨hT0a, hT0b⟩, hTlast, hTadj⟩ :=
              ih (w.length - (i + 2)) (by omega) c (i + 2) rfl hi2
            have hneL : L ≠ [] := by rw [hL_eq]; simp
            refine ⟨hneL, ⟨by simp [hL_eq], by simp [hL_eq]⟩, ?_, fun t ht => ?_⟩
            · have hgl : L.getLast hneL = T.getLast hneT := by
                have hne1 : ⟨i + 1, hi1⟩ :: T ≠ [] := by simp
                have : L = ⟨i, hi⟩ :: (⟨i + 1, hi1⟩ :: T) := hL_eq
                have hne2 : ⟨i, hi⟩ :: (⟨i + 1, hi1⟩ :: T) ≠ [] := by simp
                rw [List.getLast_congr hneL hne2 this, List.getLast_cons hne1]
                exact List.getLast_cons hneT
              rw [hgl]; exact hTlast
            · rcases t with _ | _ | t'
              · have h0 : (L[0]'(by omega)).val = i := by simp [hL_eq]
                have h1 : (L[1]'ht).val = i + 1 := by simp [hL_eq]
                rw [h0, h1]; omega
              · have h0 : (L[1]'(by omega)).val = i + 1 := by simp [hL_eq]
                have h1 : L[2]'ht = T[0]'(List.length_pos_of_ne_nil hneT) := by simp [hL_eq, T]
                dsimp only [T] at h1
                rw [h0, h1]; omega
              · have ht' : t' + 1 < T.length := by rw [hL_eq] at ht; simp at ht; exact ht
                have h1 : L[t' + 2]'(by omega) = T[t']'(by omega) := by simp [hL_eq, T]
                have h2 : L[t' + 3]'ht = T[t' + 1]'ht' := by simp [hL_eq, T]
                rw [h1, h2]; exact hTadj t' ht'
          · have hTnil : T = [] := by
              dsimp only [T]; simp only [greedyOddAux, hi2, ↓reduceDIte]
            have hL_pair : L = [⟨i, hi⟩, ⟨i + 1, hi1⟩] := by
              rw [hL_eq, show greedyOddAux w c (i + 2) = [] from hTnil]
            have hneL : L ≠ [] := by rw [hL_pair]; simp
            refine ⟨hneL, ⟨by simp [hL_pair], by simp [hL_pair]⟩, ?_, fun t ht => ?_⟩
            · simp [hL_pair]; omega
            · rcases t with _ | t'
              · simp [hL_pair]; omega
              · simp [hL_pair] at ht
        · let T := greedyOddAux w c (i + 2)
          by_cases hi2 : i + 2 < w.length
          · obtain ⟨hneT, ⟨hT0a, hT0b⟩, hTlast, hTadj⟩ :=
              ih (w.length - (i + 2)) (by omega) c (i + 2) rfl hi2
            have hneL : L ≠ [] := by rw [hL_eq]; simp
            refine ⟨hneL, ⟨by simp [hL_eq], by simp [hL_eq]⟩, ?_, fun t ht => ?_⟩
            · have hgl : L.getLast hneL = T.getLast hneT := by
                have hne1 : ⟨i, hi⟩ :: T ≠ [] := by simp
                have : L = ⟨i + 1, hi1⟩ :: (⟨i, hi⟩ :: T) := hL_eq
                have hne2 : ⟨i + 1, hi1⟩ :: (⟨i, hi⟩ :: T) ≠ [] := by simp
                rw [List.getLast_congr hneL hne2 this, List.getLast_cons hne1]
                exact List.getLast_cons hneT
              rw [hgl]; exact hTlast
            · rcases t with _ | _ | t'
              · have h0 : (L[0]'(by omega)).val = i + 1 := by simp [hL_eq]
                have h1 : (L[1]'ht).val = i := by simp [hL_eq]
                rw [h0, h1]; omega
              · have h0 : (L[1]'(by omega)).val = i := by simp [hL_eq]
                have h1 : L[2]'ht = T[0]'(List.length_pos_of_ne_nil hneT) := by simp [hL_eq, T]
                dsimp only [T] at h1
                rw [h0, h1]; omega
              · have ht' : t' + 1 < T.length := by rw [hL_eq] at ht; simp at ht; exact ht
                have h1 : L[t' + 2]'(by omega) = T[t']'(by omega) := by simp [hL_eq, T]
                have h2 : L[t' + 3]'ht = T[t' + 1]'ht' := by simp [hL_eq, T]
                rw [h1, h2]; exact hTadj t' ht'
          · have hTnil : T = [] := by
              dsimp only [T]; simp only [greedyOddAux, hi2, ↓reduceDIte]
            have hL_pair : L = [⟨i + 1, hi1⟩, ⟨i, hi⟩] := by
              rw [hL_eq, show greedyOddAux w c (i + 2) = [] from hTnil]
            have hneL : L ≠ [] := by rw [hL_pair]; simp
            refine ⟨hneL, ⟨by simp [hL_pair], by simp [hL_pair]⟩, ?_, fun t ht => ?_⟩
            · simp [hL_pair]; omega
            · rcases t with _ | t'
              · simp [hL_pair]; omega
              · simp [hL_pair] at ht
        · have hneL : L ≠ [] := by rw [hL_eq]; simp
          refine ⟨hneL, ⟨by simp [hL_eq], by simp [hL_eq]⟩, ?_, fun t ht => by simp [hL_eq] at ht⟩
          simp [hL_eq]; omega
  exact hgen (w.length - i) c i rfl hi

/-- **Example 8.10 (`UUBB`):** `ex810NFA` is unbounded in `ABS` and `HAM`, `2`-bounded in
`MAX`, and `6`-bounded in `REV` (`via Lemma 8.5`). -/
theorem ex810_uubb :
    (∀ k : ℕ, ¬ jfaBoundedABS ex810NFA k) ∧
      (∀ k : ℕ, ¬ jfaBoundedHAM ex810NFA k) ∧
      jfaBoundedREV ex810NFA 6 ∧ jfaBoundedMAX ex810NFA 2 := by
  have hall_max : ∀ w : List Bool,
      ∃ a : JumpSeq w.length, ex810NFA.accepts (permWord w a) ∧ jumpCostMAX a ≤ 2 := by
    intro w
    cases w with
    | nil =>
        refine ⟨JumpSeq.id 0, ⟨none, none, rfl, rfl, rfl⟩, by simp⟩
    | cons x xs =>
        let w : List Bool := x :: xs
        have hlen : w.length = xs.length + 1 := by simp [w]
        let ord : List (Fin w.length) := ⟨0, by simp [w]⟩ :: greedyOddAux w x 1
        have hperm : ord.Perm (List.finRange w.length) := by
          have hfin : List.finRange w.length =
              ⟨0, by simp [w]⟩ :: (List.finRange w.length).drop 1 := by
            apply List.ext_getElem (by simp [w])
            intro r h1 h2
            cases r with
            | zero => simp
            | succ r' => simp
          rw [hfin]
          exact List.Perm.cons _ (greedyOddAux_perm w x 1)
        have hord_len : ord.length = w.length := by rw [hperm.length_eq, List.length_finRange]
        let a : JumpSeq w.length :=
          { pos := fun i => ord[i.val]'(by rw [hord_len]; exact i.isLt)
            inj := fun i₁ i₂ heq => Fin.ext ((List.Nodup.getElem_inj_iff
              (hperm.nodup_iff.mpr (List.nodup_finRange w.length))).mp heq) }
        have hperm_eq : permWord w a = ord.map (fun p : Fin w.length => w[p.val]'p.isLt) := by
          apply List.ext_getElem (by simp [permWord_length, hord_len])
          intro r h1 h2
          rw [permWord_getElem]; simp [a]
        have hacc : ex810NFA.accepts (permWord w a) := by
          rw [hperm_eq]
          obtain ⟨q', hq'⟩ := greedyOddAux_reaches w x 1
          refine ⟨none, q', rfl, ?_, rfl⟩
          have hx : w[0]'(by simp [w]) = x := by simp [w]
          exact ⟨some (x, true), by simp [ex810NFA, hx], hq'⟩
        have hmax : jumpCostMAX a ≤ 2 := by
          rw [jumpCostMAX_le_iff]
          intro s
          by_cases hw2 : w.length < 2
          · have h1 := a.idx_le_succ (t := s.val) (by omega)
            have h2 := a.idx_le_succ (t := s.val + 1) (by omega)
            unfold stepJumpCost; split_ifs <;> omega
          · have h1lt : 1 < w.length := by omega
            obtain ⟨hneT, ⟨hT0a, hT0b⟩, hTlast, hTadj⟩ := greedyOddAux_bounds w x 1 h1lt
            have hT_len : (greedyOddAux w x 1).length = w.length - 1 := by
              have hlen1 : ord.length = (greedyOddAux w x 1).length + 1 := rfl
              omega
            have hord_pos : ∀ (k : ℕ) (hk : k + 1 < w.length),
                a.pos ⟨k + 1, hk⟩ = (greedyOddAux w x 1)[k]'(by rw [hT_len]; omega) := by
              intro k hk; change ord[k + 1]'_ = (greedyOddAux w x 1)[k]'_; rfl
            rcases s with ⟨sv, hsv⟩
            dsimp only
            by_cases hs0 : sv = 0
            · rw [hs0, a.idx_zero, a.idx_succ_fin ⟨0, by omega⟩]
              have h0 : (a.pos ⟨0, by omega⟩).val = 0 := by simp [a, ord]
              rw [h0]; unfold stepJumpCost; split_ifs <;> omega
            · by_cases hs1 : sv = 1
              · rw [hs1, a.idx_succ_fin ⟨0, by omega⟩, a.idx_succ_fin ⟨1, by omega⟩]
                have h0 : (a.pos ⟨0, by omega⟩).val = 0 := by simp [a, ord]
                have h1 : (a.pos ⟨1, by omega⟩).val =
                    ((greedyOddAux w x 1)[0]'(List.length_pos_of_ne_nil hneT)).val :=
                  congrArg Fin.val (hord_pos 0 (by omega))
                rw [h0, h1]; unfold stepJumpCost; split_ifs <;> omega
              · by_cases hsn : sv = w.length
                · rw [hsn, a.idx_succ_n]
                  have hn1 := a.idx_succ_fin ⟨w.length - 1, by omega⟩
                  dsimp only at hn1
                  have hn1' : a.idx w.length = (a.pos ⟨w.length - 1, by omega⟩).val + 1 := by
                    rwa [show w.length - 1 + 1 = w.length by omega] at hn1
                  have hlast_eq : (a.pos ⟨w.length - 1, by omega⟩).val =
                      ((greedyOddAux w x 1).getLast hneT).val := by
                    have hsub : w.length - 1 = (w.length - 2) + 1 := by omega
                    have heq0 : a.pos ⟨w.length - 1, by omega⟩ =
                        a.pos ⟨(w.length - 2) + 1, by omega⟩ := by congr 1; exact Fin.ext hsub
                    have heq1 : (greedyOddAux w x 1)[w.length - 2]'(by rw [hT_len]; omega) =
                        (greedyOddAux w x 1).getLast hneT := by
                      rw [List.getLast_eq_getElem hneT]
                      exact list_getElem_eq_of_idx (by rw [hT_len]; omega)
                        (by rw [hT_len]; omega) (by rw [hT_len]; omega)
                    rw [heq0, hord_pos (w.length - 2) (by omega), heq1]
                  rw [hn1', hlast_eq]; unfold stepJumpCost; split_ifs <;> omega
                · have h1 := a.idx_succ_fin ⟨sv - 1, by omega⟩
                  have h2 := a.idx_succ_fin ⟨sv, by omega⟩
                  dsimp only at h1 h2
                  have h1' : a.idx sv = (a.pos ⟨sv - 1, by omega⟩).val + 1 := by
                    rwa [show sv - 1 + 1 = sv by omega] at h1
                  have h2' : a.idx (sv + 1) = (a.pos ⟨sv, by omega⟩).val + 1 := h2
                  have hp1 : (a.pos ⟨sv - 1, by omega⟩).val =
                      ((greedyOddAux w x 1)[sv - 2]'(by rw [hT_len]; omega)).val := by
                    have hsub : sv - 1 = (sv - 2) + 1 := by omega
                    have heq0 : a.pos ⟨sv - 1, by omega⟩ = a.pos ⟨(sv - 2) + 1, by omega⟩ := by
                      congr 1; exact Fin.ext hsub
                    rw [heq0, hord_pos (sv - 2) (by omega)]
                  have hp2 : (a.pos ⟨sv, by omega⟩).val =
                      ((greedyOddAux w x 1)[sv - 1]'(by rw [hT_len]; omega)).val := by
                    have hsub : sv = (sv - 1) + 1 := by omega
                    have heq0 : a.pos ⟨sv, by omega⟩ = a.pos ⟨(sv - 1) + 1, by omega⟩ := by
                      congr 1; exact Fin.ext hsub
                    rw [heq0, hord_pos (sv - 1) (by omega)]
                  have hadj := hTadj (sv - 2) (by rw [hT_len]; omega)
                  have hidx_eq : ((greedyOddAux w x 1)[sv - 2 + 1]'(by rw [hT_len]; omega)).val =
                      ((greedyOddAux w x 1)[sv - 1]'(by rw [hT_len]; omega)).val := by
                    congr 2; omega
                  rw [hidx_eq] at hadj
                  rw [h1', h2', hp1, hp2]
                  unfold stepJumpCost; split_ifs <;> omega
        exact ⟨a, hacc, hmax⟩
  have hmax : jfaBoundedMAX ex810NFA 2 := fun w _ => hall_max w
  have hrev : jfaBoundedREV ex810NFA 6 := by
    have hr := lemma8_5_max_implies_rev ex810NFA 2 hmax
    have hcard : Fintype.card Bool = 2 := Fintype.card_bool
    rwa [hcard] at hr
  have hham_unb : ∀ k : ℕ, ¬ jfaBoundedHAM ex810NFA k := by
    intro k hbdd
    let blk : List Bool := [true, false, false, true]
    let w : List Bool := (List.replicate (k + 1) blk).flatten
    have hw_len : w.length = 4 * (k + 1) := by simp [w, blk]; omega
    have hw_at : ∀ (j r : ℕ) (hj : j < k + 1) (hr : r < 4),
        w[4 * j + r]'(by rw [hw_len]; omega) = blk[r]'(by simp [blk]; exact hr) := by
      intro j r hj hr
      have hflat : (List.replicate (k + 1) blk).flatten =
          (List.replicate j blk).flatten ++ blk ++ (List.replicate (k - j) blk).flatten := by
        have hk : k + 1 = j + (1 + (k - j)) := by omega
        rw [hk, List.replicate_add, List.replicate_add, List.flatten_append, List.flatten_append,
          List.replicate_one, List.flatten_singleton, List.append_assoc]
      rw [List.getElem_of_eq hflat _]
      have hlen1 : (List.replicate j blk).flatten.length = 4 * j := by simp [blk]; omega
      rw [List.getElem_append_left (by simp [hlen1, blk]; omega),
        List.getElem_append_right (by simp [hlen1])]
      have hdiff : 4 * j + r - (List.replicate j blk).flatten.length = r := by rw [hlen1]; omega
      exact list_getElem_eq_of_idx _ _ hdiff
    obtain ⟨a0, ha0, _⟩ := hall_max w
    obtain ⟨a, ha, hch⟩ := hbdd w ⟨a0, ha0⟩
    have hno4 : ∀ j : Fin (k + 1), ∃ r : Fin 4,
        (permWord w a)[4 * j.val + r.val]'(by rw [permWord_length, hw_len]; omega) ≠
          w[4 * j.val + r.val]'(by rw [hw_len]; omega) := by
      intro j
      by_contra hmatch
      have hm : ∀ r : Fin 4,
          (permWord w a)[4 * j.val + r.val]'(by rw [permWord_length, hw_len]; omega) =
            blk[r.val]'(by simp [blk]) := by
        intro r
        have heq : (permWord w a)[4 * j.val + r.val]'(by rw [permWord_length, hw_len]; omega) =
            w[4 * j.val + r.val]'(by rw [hw_len]; omega) :=
          Classical.not_not.mp fun h => hmatch ⟨r, h⟩
        exact heq.trans (hw_at j.val r.val j.isLt r.isLt)
      let u := permWord w a
      have hu_len : u.length = 4 * (k + 1) := by simp [u, permWord_length, hw_len]
      let p1 := u.take (4 * j.val)
      let p2 := (u.drop (4 * j.val)).take 4
      let p3 := u.drop (4 * j.val + 4)
      have hu_split : u = p1 ++ p2 ++ p3 := by
        dsimp only [p1, p2, p3]
        conv_lhs => rw [← List.take_append_drop (4 * j.val) u]
        rw [List.append_assoc]; congr 1
        conv_lhs => rw [← List.take_append_drop 4 (u.drop (4 * j.val))]
        rw [List.drop_drop]
      have hp2 : p2 = blk := by
        apply List.ext_getElem (by simp [p2, hu_len, blk]; omega)
        intro r h1 h2
        dsimp only [p2]
        rw [List.getElem_take, List.getElem_drop]
        exact hm ⟨r, by simp [blk] at h2; exact h2⟩
      obtain ⟨q0, q1, _, hreach, _⟩ := ha
      dsimp only [u] at hu_split
      rw [hu_split, hp2, RS59NFA.reaches_append] at hreach
      obtain ⟨qm1, hpref, _⟩ := hreach
      rw [RS59NFA.reaches_append] at hpref
      obtain ⟨qm2, _, hmid⟩ := hpref
      exact ex810_no_TFBT qm2 qm1 hmid
    let S := Finset.univ.filter (fun t : Fin (permWord w a).length =>
      (permWord w a)[t.val]'t.isLt ≠ w[t.val]'(by simpa [permWord_length] using t.isLt))
    let f : Fin (k + 1) → Fin (permWord w a).length := fun j =>
      ⟨4 * j.val + (hno4 j).choose.val, Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (show 4 * j.val + (hno4 j).choose.val < 4 * (k + 1) by
          have hr := (hno4 j).choose.isLt; omega) (le_of_eq hw_len.symm))
        (le_of_eq (permWord_length w a).symm)⟩
    have hf_inj : Function.Injective f := fun j₁ j₂ h => Fin.ext (by
      have hv := congrArg Fin.val h
      dsimp [f] at hv
      have hr1 := (hno4 j₁).choose.isLt
      have hr2 := (hno4 j₂).choose.isLt
      omega)
    have hf_mem : ∀ j : Fin (k + 1), f j ∈ S := fun j => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, f]
      exact (hno4 j).choose_spec
    unfold jumpCostHAM at hch
    rw [hammingDist_eq_card (permWord_length w a)] at hch
    have hcard : k + 1 ≤ S.card := by
      calc k + 1 = (Finset.univ : Finset (Fin (k + 1))).card := (Finset.card_fin _).symm
        _ ≤ S.card := Finset.card_le_card_of_injOn f (fun j _ => hf_mem j) (fun i _ j _ h => hf_inj h)
    exact absurd (le_trans hcard hch) (by omega)
  have habs_unb : ∀ k : ℕ, ¬ jfaBoundedABS ex810NFA k := fun k h =>
    hham_unb _ (lemma8_2_abs_implies_ham ex810NFA k h)
  exact ⟨habs_unb, hham_unb, hrev, hmax⟩

/-! ### `Example 8.11`: `a^* b^*` (`UUBU`) -/

/-- 2-state NFA recognizing `a^* b^*` over `Bool` (`false = a`, `true = b`, `Example 8.11`). -/
def ex811NFA : RS59NFA Bool Bool where
  start := fun b => !b
  step := fun b σ b' =>
    match b, σ with
    | false, false => decide (b' = false)
    | false, true => decide (b' = true)
    | true, true => decide (b' = true)
    | true, false => false
  accept := fun _ => true

-- Exact acceptance characterization of `ex811NFA` (`a^* b^*`).
private theorem ex811NFA_accepts_iff (w : List Bool) :
    ex811NFA.accepts w ↔
      ∀ i j : Fin w.length, i.val ≤ j.val → w[i.val]'i.isLt = true → w[j.val]'j.isLt = true := by
  have htrue : ∀ (u : List Bool) (q' : Bool), ex811NFA.reaches true u q' →
      q' = true ∧ ∀ x ∈ u, x = true := by
    intro u
    induction u with
    | nil => intro q' h; simp [RS59NFA.reaches_nil] at h; exact ⟨h, fun _ hm => by cases hm⟩
    | cons x xs ih =>
        intro q' h
        simp only [RS59NFA.reaches_cons] at h
        obtain ⟨qm, hs, hr⟩ := h
        rcases x with _ | _
        · simp [ex811NFA] at hs
        · have hqm : qm = true := by simpa [ex811NFA] using hs
          subst hqm
          obtain ⟨hq', hall⟩ := ih q' hr
          exact ⟨hq', fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hm <;> [rfl; exact hall y hm]⟩
  have hfalse : ∀ (u : List Bool) (q' : Bool), ex811NFA.reaches false u q' →
      ∀ i j : Fin u.length, i.val ≤ j.val → u[i.val]'i.isLt = true → u[j.val]'j.isLt = true := by
    intro u
    induction u with
    | nil => intro q' _ i; exact Fin.elim0 i
    | cons x xs ih =>
        intro q' h i j hij hi
        simp only [RS59NFA.reaches_cons] at h
        obtain ⟨qm, hs, hr⟩ := h
        rcases x with _ | _
        · have hqm : qm = false := by simpa [ex811NFA] using hs
          subst hqm
          cases iv : i.val with
          | zero =>
              have h0 : (false :: xs)[i.val]'i.isLt = false := by
                rw [list_getElem_eq_of_idx _ (by simp) iv]; rfl
              exact absurd (h0.symm.trans hi) (by decide)
          | succ i' =>
              have hilt : i.val < xs.length + 1 := i.isLt
              have hjlt : j.val < xs.length + 1 := j.isLt
              have hjpos : 0 < j.val := by omega
              obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjpos)
              have hi' : xs[i']'(by omega) = true := by
                rw [← list_getElem_eq_of_idx (by simp; omega) i.isLt iv.symm] at hi
                simpa using hi
              have hj'm := ih q' hr ⟨i', by omega⟩ ⟨j', by omega⟩ (by dsimp; omega) hi'
              rw [list_getElem_eq_of_idx j.isLt (by simp; omega) hj']
              simpa using hj'm
        · have hqm : qm = true := by simpa [ex811NFA] using hs
          subst hqm
          obtain ⟨_, hall⟩ := htrue xs q' hr
          by_cases hj0 : j.val = 0
          · rw [list_getElem_eq_of_idx j.isLt (by simp) hj0]; rfl
          · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
            have hjlt : j' < xs.length := by have := j.isLt; simp at this; omega
            rw [list_getElem_eq_of_idx j.isLt (by simp; exact hjlt) hj']
            exact hall xs[j'] (List.getElem_mem _)
  constructor
  · rintro ⟨q0, q1, h0, hr, _⟩
    have hq0 : q0 = false := by simpa [ex811NFA] using h0
    subst hq0
    exact hfalse w q1 hr
  · intro hmono
    have hex : ∀ u : List Bool,
        (∀ i j : Fin u.length, i.val ≤ j.val →
          u[i.val]'i.isLt = true → u[j.val]'j.isLt = true) →
        ∃ q', ex811NFA.reaches false u q' := by
      intro u hu
      induction u with
      | nil => exact ⟨false, rfl⟩
      | cons x xs ih =>
          rcases x with _ | _
          · have ih' := ih fun i j hij hi => by
              have h := hu ⟨i.val + 1, by simp⟩ ⟨j.val + 1, by simp⟩ (by dsimp; omega)
                (by simpa using hi)
              simpa using h
            obtain ⟨q', hq'⟩ := ih'
            exact ⟨q', ⟨false, rfl, hq'⟩⟩
          · have hxs_all : ∀ y ∈ xs, y = true := fun y hy => by
              obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hy
              rw [← hky]
              exact hu ⟨0, by simp⟩ ⟨k + 1, by simp; exact hk⟩ (by dsimp; omega) rfl
            have htr : ∀ v : List Bool, (∀ y ∈ v, y = true) → ex811NFA.reaches true v true := by
              intro v hv
              induction v with
              | nil => rfl
              | cons z zs ihz =>
                  have hz : z = true := hv z (by simp)
                  subst hz
                  exact ⟨true, rfl, ihz fun y hy => hv y (by simp [hy])⟩
            exact ⟨true, ⟨true, rfl, htr xs hxs_all⟩⟩
    exact ⟨false, (hex w hmono).choose, rfl, (hex w hmono).choose_spec, rfl⟩

/-- **Example 8.11 (`UUBU`):** `a^* b^*` is unbounded in `ABS`, `HAM`, and `MAX`, and
`2`-bounded in `REV`. -/
theorem ex811_uubu :
    (∀ k : ℕ, ¬ jfaBoundedABS ex811NFA k) ∧
      (∀ k : ℕ, ¬ jfaBoundedHAM ex811NFA k) ∧
      jfaBoundedREV ex811NFA 2 ∧
      (∀ k : ℕ, ¬ jfaBoundedMAX ex811NFA k) := by
  have hrev : jfaBoundedREV ex811NFA 2 := by
    intro w _
    let j : Fin w.length → Fin 3 := fun t => if w[t.val]'t.isLt then ⟨2, by omega⟩ else ⟨0, by omega⟩
    let a := bucketOrderJumpSeq w.length 3 j
    let ord := bucketOrder w.length 3 j
    let B0 := bucketList w.length j 0
    let B1 := bucketList w.length j 1
    let B2 := bucketList w.length j 2
    have hord_app : ord = B0 ++ B1 ++ B2 := by
      simp [ord, bucketOrder, List.range_succ, B0, B1, B2]
    have hB1_nil : B1 = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro t ht
      simp only [B1, bucketList, show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte, List.mem_reverse,
        List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ht
      dsimp only [j] at ht
      split_ifs at ht; exact absurd ht (by decide)
    have hord_len : ord.length = w.length := bucketOrder_length w.length 3 j
    have hB02 : ord = B0 ++ B2 := by rw [hord_app, hB1_nil, List.append_nil]
    have hacc : ex811NFA.accepts (permWord w a) := by
      rw [ex811NFA_accepts_iff]
      intro i₀ j₀ hij hi
      have hi' : (permWord w a)[i₀.val]'i₀.isLt = true := hi
      rw [permWord_getElem] at hi'
      let pi := a.pos ⟨i₀.val, by simpa [permWord_length] using i₀.isLt⟩
      let pj := a.pos ⟨j₀.val, by simpa [permWord_length] using j₀.isLt⟩
      have hpi_ord : pi = ord[i₀.val]'(by rw [hord_len]; simpa [permWord_length] using i₀.isLt) := rfl
      have hpj_ord : pj = ord[j₀.val]'(by rw [hord_len]; simpa [permWord_length] using j₀.isLt) := rfl
      have hge_B0 : B0.length ≤ i₀.val := by
        by_contra hlt
        have hlt' : i₀.val < B0.length := by omega
        have hmem0 : pi ∈ B0 := by
          change ord[i₀.val]'(by rw [hord_len]; simpa [permWord_length] using i₀.isLt) ∈ B0
          rw [List.getElem_of_eq hB02 _, List.getElem_append_left hlt']
          exact List.getElem_mem hlt'
        simp only [B0, bucketList, show (0 : ℕ) % 2 = 0 by decide, ↓reduceIte, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq] at hmem0
        dsimp only [j] at hmem0
        have hwpi : w[pi.val]'pi.isLt = true := hi'
        simp [hwpi] at hmem0
      have hmem2 : pj ∈ B2 := by
        have hi_lt : j₀.val < (B0 ++ B2).length := by
          rw [← hB02, hord_len]; simpa [permWord_length] using j₀.isLt
        rw [hpj_ord, List.getElem_of_eq hB02 _]
        rw [List.getElem_append_right (by omega)]
        exact List.getElem_mem _
      simp only [B2, bucketList, show (2 : ℕ) % 2 = 0 by decide, ↓reduceIte, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq] at hmem2
      dsimp only [j] at hmem2
      split_ifs at hmem2 with hwt
      · simpa [permWord_getElem, pj] using hwt
    exact ⟨a, hacc, bucketOrderJumpSeq_rev_le w.length 1 j⟩
  have hmax_unb : ∀ k : ℕ, ¬ jfaBoundedMAX ex811NFA k := by
    intro k hbdd
    let w : List Bool := true :: List.replicate (k + 2) false
    have hw_len : w.length = k + 3 := by simp [w]
    let sw := swapPosSeq (n := w.length) ⟨0, by rw [hw_len]; omega⟩
      ⟨k + 2, by rw [hw_len]; omega⟩
    have hw_acc : jfaAccepts ex811NFA w := by
      refine ⟨sw, (ex811NFA_accepts_iff (permWord w sw)).mpr ?_⟩
      intro i j hij hi
      have hpos_last : i.val = k + 2 := by
        rw [permWord_getElem] at hi
        have hilt : i.val < k + 3 := Nat.lt_of_lt_of_le (by simpa [permWord_length] using i.isLt) (le_of_eq hw_len)
        have hiw : i.val < w.length := by rw [hw_len]; exact hilt
        by_contra hne
        have h1' : (⟨i.val, hiw⟩ : Fin w.length) ≠ ⟨k + 2, by rw [hw_len]; omega⟩ := fun h =>
          hne (by simpa using congrArg Fin.val h)
        by_cases h0 : i.val = 0
        · have h0' : (⟨i.val, hiw⟩ : Fin w.length) = ⟨0, by rw [hw_len]; omega⟩ := Fin.ext h0
          have hp : (sw.pos ⟨i.val, hiw⟩).val = k + 2 := by rw [h0', swapPosSeq_left]
          have hfalse : w[(sw.pos ⟨i.val, hiw⟩).val]'((sw.pos ⟨i.val, hiw⟩).isLt) = false := by
            rw [list_getElem_eq_of_idx _ (by rw [hw_len]; omega) hp]; simp [w]
          exact absurd (hfalse.symm.trans hi) (by decide)
        · have h0' : (⟨i.val, hiw⟩ : Fin w.length) ≠ ⟨0, by rw [hw_len]; omega⟩ := fun h =>
            h0 (by simpa using congrArg Fin.val h)
          have hp := congrArg Fin.val (swapPosSeq_other _ _ _ h0' h1')
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
          have hlt : m < k + 2 := by omega
          have hfalse : w[(sw.pos ⟨i.val, hiw⟩).val]'((sw.pos ⟨i.val, hiw⟩).isLt) = false := by
            rw [list_getElem_eq_of_idx _ (by rw [hw_len]; omega) (hp.trans hm)]; simp [w]
          exact absurd (hfalse.symm.trans hi) (by decide)
      have hjlt : j.val < k + 3 := Nat.lt_of_lt_of_le (by simpa [permWord_length] using j.isLt) (le_of_eq hw_len)
      have hj_eq : j.val = k + 2 := by omega
      rw [permWord_getElem]
      have hj' : (⟨j.val, by simpa [permWord_length] using j.isLt⟩ : Fin w.length) =
          ⟨k + 2, by rw [hw_len]; omega⟩ := Fin.ext hj_eq
      have hp : (sw.pos ⟨j.val, by simpa [permWord_length] using j.isLt⟩).val = 0 := by
        rw [hj', swapPosSeq_right]
      rw [list_getElem_eq_of_idx _ (by rw [hw_len]; omega) hp]; simp [w]
    obtain ⟨a, ha, hcm⟩ := hbdd w hw_acc
    have hmono := (ex811NFA_accepts_iff (permWord w a)).mp ha
    let s : Fin w.length := a.invPos ⟨0, by rw [hw_len]; omega⟩
    have hs_true : (permWord w a)[s.val]'(by rw [permWord_length]; exact s.isLt) = true := by
      rw [permWord_getElem]
      have hps : (a.pos ⟨s.val, s.isLt⟩).val = 0 := by
        simp [s]
      rw [list_getElem_eq_of_idx _ (by rw [hw_len]; omega) hps]; simp [w]
    have hslt : s.val < k + 3 := Nat.lt_of_lt_of_le s.isLt (le_of_eq hw_len)
    have hlast_true := hmono ⟨s.val, by rw [permWord_length]; exact s.isLt⟩
      ⟨w.length - 1, by simp [permWord_length, hw_len]⟩ (by dsimp only; omega) hs_true
    rw [permWord_getElem] at hlast_true
    have hpos_zero : a.pos ⟨w.length - 1, by rw [hw_len]; omega⟩ = ⟨0, by rw [hw_len]; omega⟩ := by
      let p := a.pos ⟨w.length - 1, by rw [hw_len]; omega⟩
      by_contra hne
      have hp_pos : 0 < p.val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp_pos)
      have hplt : p.val < k + 3 := Nat.lt_of_lt_of_le p.isLt (le_of_eq hw_len)
      have hfalse : w[p.val]'p.isLt = false := by
        rw [list_getElem_eq_of_idx _ (by rw [hw_len]; omega) hm]; simp [w]
      exact absurd (hfalse.symm.trans hlast_true) (by decide)
    have hge := max_ge_of_pos_last_zero (by rw [hw_len]; omega) a hpos_zero
    omega
  have hham_unb : ∀ k : ℕ, ¬ jfaBoundedHAM ex811NFA k := by
    intro k hbdd
    let w : List Bool := List.replicate (k + 1) true ++ List.replicate (k + 1) false
    have hw_len : w.length = 2 * k + 2 := by simp [w]; omega
    let u0 : List Bool := List.replicate (k + 1) false ++ List.replicate (k + 1) true
    have hu0_acc : ex811NFA.accepts u0 := by
      rw [ex811NFA_accepts_iff]
      intro i j hij hi
      have hik : k + 1 ≤ i.val := by
        by_contra hlt
        have hf : u0[i.val]'i.isLt = false := by
          dsimp only [u0]; rw [List.getElem_append_left (by simp; omega)]; simp
        exact absurd (hf.symm.trans hi) (by decide)
      have hj_lt : j.val < 2 * k + 2 := by have := j.isLt; simp [u0] at this; omega
      dsimp only [u0]; rw [List.getElem_append_right (by simp; omega)]; simp
    obtain ⟨a0, ha0⟩ := exists_jumpSeq_of_perm (List.perm_append_comm (l₁ := List.replicate (k + 1) false))
    have hw_acc : jfaAccepts ex811NFA w := ⟨a0, by rwa [ha0]⟩
    obtain ⟨a, ha, hch⟩ := hbdd w hw_acc
    have hmono := (ex811NFA_accepts_iff (permWord w a)).mp ha
    have hcnt_false : (permWord w a).count false = k + 1 := by
      rw [permWord_count]; simp [w, List.count_replicate]
    have hpref_false : ∀ i : ℕ, (hi : i < k + 1) →
        (permWord w a)[i]'(by rw [permWord_length, hw_len]; omega) = false := by
      intro i hi
      by_contra hne
      have hi_true : (permWord w a)[i]'(by rw [permWord_length, hw_len]; omega) = true := by
        cases hval : (permWord w a)[i]'(by rw [permWord_length, hw_len]; omega) with
        | true => rfl
        | false => exact absurd hval hne
      have hdrop_true : ∀ x ∈ (permWord w a).drop i, x = true := by
        intro x hx
        obtain ⟨m, hm, hmx⟩ := List.mem_iff_getElem.mp hx
        rw [← hmx, List.getElem_drop]
        have hm' : i + m < (permWord w a).length := by
          simp only [List.length_drop] at hm; rw [permWord_length, hw_len] at hm ⊢; omega
        exact hmono ⟨i, by rw [permWord_length, hw_len]; omega⟩ ⟨i + m, hm'⟩ (by dsimp; omega) hi_true
      have hdrop_cnt : ((permWord w a).drop i).count false = 0 := by
        rw [List.count_eq_zero]
        intro hc
        exact absurd (hdrop_true false hc) (by decide)
      have hsplit_cnt : (permWord w a).count false =
          ((permWord w a).take i).count false + ((permWord w a).drop i).count false := by
        conv_lhs => rw [← List.take_append_drop i (permWord w a)]
        exact List.count_append
      have htake_le : ((permWord w a).take i).count false ≤ i :=
        le_trans List.count_le_length (by simp [List.length_take])
      omega
    unfold jumpCostHAM at hch
    rw [hammingDist_eq_card (permWord_length w a)] at hch
    let S := Finset.univ.filter (fun t : Fin (permWord w a).length =>
      (permWord w a)[t.val]'t.isLt ≠ w[t.val]'(by simpa [permWord_length] using t.isLt))
    have hcard : k + 1 ≤ S.card := by
      let f : Fin (k + 1) → Fin (permWord w a).length :=
        fun i => ⟨i.val, by rw [permWord_length, hw_len]; omega⟩
      have hf_inj : Function.Injective f := fun i j h => Fin.ext (by simpa [f] using congrArg Fin.val h)
      have hf_mem : ∀ i : Fin (k + 1), f i ∈ S := by
        intro i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, f]
        have h1 := hpref_false i.val i.isLt
        have h2 : w[i.val]'(by rw [hw_len]; omega) = true := by
          dsimp only [w]
          rw [List.getElem_append_left (by simp only [List.length_replicate]; exact i.isLt)]
          simp
        rw [h1, h2]; decide
      calc k + 1 = (Finset.univ : Finset (Fin (k + 1))).card := (Finset.card_fin _).symm
        _ ≤ S.card := Finset.card_le_card_of_injOn f (fun i _ => hf_mem i) (fun i _ j _ h => hf_inj h)
    exact absurd (le_trans hcard hch) (by omega)
  have habs_unb : ∀ k : ℕ, ¬ jfaBoundedABS ex811NFA k := fun k h =>
    hham_unb _ (lemma8_2_abs_implies_ham ex811NFA k h)
  exact ⟨habs_unb, hham_unb, hrev, hmax_unb⟩

/-! ### `Example 8.12`: `(ab)^*` (`UUUU`) -/

/-- 2-state NFA recognizing `(ab)^*` over `Bool` (`false = a`, `true = b`, `Example 8.12`). -/
def ex812NFA : RS59NFA Bool Bool where
  start := fun b => !b
  step := fun b σ b' =>
    match b, σ with
    | false, false => decide (b' = true)
    | true, true => decide (b' = false)
    | _, _ => false
  accept := fun b => !b

/-- **Example 8.12 (`UUUU`):** `(ab)^*` is unbounded in `ABS`, `HAM`, `REV`, and `MAX`. -/
theorem ex812_uuuu :
    (∀ k : ℕ, ¬ jfaBoundedABS ex812NFA k) ∧
      (∀ k : ℕ, ¬ jfaBoundedHAM ex812NFA k) ∧
      (∀ k : ℕ, ¬ jfaBoundedREV ex812NFA k) ∧
      (∀ k : ℕ, ¬ jfaBoundedMAX ex812NFA k) := by
  have hchar : ∀ (b : Bool) (u : List Bool) (q' : Bool), ex812NFA.reaches b u q' →
      ∀ i : ℕ, (hi : i < u.length) → u[i]'hi = xor b (decide (i % 2 = 1)) := by
    intro b u
    induction u generalizing b with
    | nil => intro _ _ i hi; simp at hi
    | cons x xs ih =>
        intro q' hr i hi
        simp only [RS59NFA.reaches_cons] at hr
        obtain ⟨qm, hs, hr'⟩ := hr
        have hxqm : x = b ∧ qm = !b := by
          rcases b with _ | _ <;> rcases x with _ | _ <;> rcases qm with _ | _ <;>
            simp [ex812NFA] at hs <;> exact ⟨rfl, rfl⟩
        rcases hxqm with ⟨rfl, rfl⟩
        cases i with
        | zero => rcases x <;> rfl
        | succ m =>
            have ihm := ih (!x) q' hr' m (by simp at hi; exact hi)
            simp only [List.getElem_cons_succ, ihm]
            rcases x with _ | _ <;> rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
              simp [Nat.add_mod, hm]
  have hrev_lb : ∀ m : ℕ, ∃ w : List Bool, jfaAccepts ex812NFA w ∧
      ∀ a : JumpSeq w.length, ex812NFA.accepts (permWord w a) → 4 * m + 2 ≤ jumpCostREV a := by
    intro m
    let M := 2 * (m + 1)
    let w : List Bool := List.replicate M true ++ List.replicate M false
    have hw_len : w.length = 4 * m + 4 := by simp [w, M]; omega
    let u0 : List Bool := (List.replicate M [false, true]).flatten
    have hu0_acc : ex812NFA.accepts u0 := by
      refine ⟨false, false, rfl, ?_, rfl⟩
      have hrep : ∀ r : ℕ, ex812NFA.reaches false (List.replicate r [false, true]).flatten false := by
        intro r
        induction r with
        | zero => rfl
        | succ r ih => exact ⟨true, rfl, ⟨false, rfl, ih⟩⟩
      exact hrep M
    have hu0_cnt : ∀ x : Bool, u0.count x = M := by
      intro x
      have hrep : ∀ r : ℕ, ((List.replicate r [false, true]).flatten).count x = r := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
            simp only [List.replicate_succ, List.flatten_cons, List.count_append, ih]
            have hcf : List.count false [false, true] = 1 := rfl
            have hct : List.count true [false, true] = 1 := rfl
            rcases x with _ | _
            · rw [hcf]; omega
            · rw [hct]; omega
      exact hrep M
    have hperm : u0.Perm w := by
      rw [List.perm_iff_count]
      intro x
      rw [hu0_cnt x]
      rcases x <;> simp [w, List.count_replicate]
    obtain ⟨a0, ha0⟩ := exists_jumpSeq_of_perm hperm
    refine ⟨w, ⟨a0, by rwa [ha0]⟩, fun a ha => ?_⟩
    obtain ⟨q0, q1, h0, hr, _⟩ := ha
    have hq0 : q0 = false := by simpa [ex812NFA] using h0
    subst hq0
    have halt : ∀ t : ℕ, (ht : t < 4 * m + 4) →
        w[(a.pos ⟨t, by rw [hw_len]; exact ht⟩).val]'(a.pos _).isLt = decide (t % 2 = 1) := by
      intro t ht
      have hc := hchar false (permWord w a) q1 hr t (by rw [permWord_length, hw_len]; exact ht)
      rw [permWord_getElem] at hc
      simpa only [Bool.false_xor] using hc
    have heven : ∀ t : ℕ, (ht : t < 4 * m + 4) → t % 2 = 0 → M + 1 ≤ a.idx (t + 1) := by
      intro t ht hev
      have hval := halt t ht
      simp only [hev] at hval
      have hp_ge : M ≤ (a.pos ⟨t, by rw [hw_len]; exact ht⟩).val := by
        by_contra hlt
        have hlt' : (a.pos ⟨t, by rw [hw_len]; exact ht⟩).val < M := by omega
        have ht1 : w[(a.pos ⟨t, by rw [hw_len]; exact ht⟩).val]'(a.pos _).isLt = true := by
          dsimp only [w]; rw [List.getElem_append_left (by simp; exact hlt')]; simp
        exact absurd (ht1.symm.trans hval) (by decide)
      rw [a.idx_succ_fin ⟨t, by rw [hw_len]; exact ht⟩]; omega
    have hodd : ∀ t : ℕ, (ht : t < 4 * m + 4) → t % 2 = 1 → a.idx (t + 1) ≤ M := by
      intro t ht hodd'
      have hval := halt t ht
      simp only [hodd', decide_true] at hval
      have hp_lt : (a.pos ⟨t, by rw [hw_len]; exact ht⟩).val < M := by
        by_contra hge
        have hge' : M ≤ (a.pos ⟨t, by rw [hw_len]; exact ht⟩).val := by omega
        have hf1 : w[(a.pos ⟨t, by rw [hw_len]; exact ht⟩).val]'(a.pos _).isLt = false := by
          dsimp only [w]; rw [List.getElem_append_right (by simp; exact hge')]; simp
        exact absurd (hf1.symm.trans hval) (by decide)
      rw [a.idx_succ_fin ⟨t, by rw [hw_len]; exact ht⟩]; omega
    let S := Finset.univ.filter (fun i : Fin w.length => isTurnIdx a i = true)
    let f : Fin (4 * m + 2) → Fin w.length := fun j => ⟨j.val + 1, by rw [hw_len]; omega⟩
    have hf_inj : Function.Injective f := fun i j h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [f] at this; omega)
    have hf_mem : ∀ j : Fin (4 * m + 2), f j ∈ S := by
      intro j
      dsimp only [S, f]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [isTurnIdx]
      rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj
      · have h0 := heven j.val (by omega) hj
        have h1 := hodd (j.val + 1) (by omega) (by omega)
        have h2 := heven (j.val + 2) (by omega) (by omega)
        have h1' : a.idx (j.val + 1 + 1) ≤ M := by rwa [show j.val + 1 + 1 = j.val + 2 by omega]
        have h2' : M + 1 ≤ a.idx (j.val + 1 + 2) := by rwa [show j.val + 1 + 2 = j.val + 3 by omega]
        have hlt1 : a.idx (j.val + 1 + 1) < a.idx (j.val + 1) := by omega
        have hlt2 : a.idx (j.val + 1 + 1) < a.idx (j.val + 1 + 2) := by omega
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨hlt1, hlt2⟩
      · have h0 := hodd j.val (by omega) hj
        have h1 := heven (j.val + 1) (by omega) (by omega)
        have h2 := hodd (j.val + 2) (by omega) (by omega)
        have h1' : M + 1 ≤ a.idx (j.val + 1 + 1) := by rwa [show j.val + 1 + 1 = j.val + 2 by omega]
        have h2' : a.idx (j.val + 1 + 2) ≤ M := by rwa [show j.val + 1 + 2 = j.val + 3 by omega]
        have hlt1 : a.idx (j.val + 1) < a.idx (j.val + 1 + 1) := by omega
        have hlt2 : a.idx (j.val + 1 + 2) < a.idx (j.val + 1 + 1) := by omega
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact Or.inl ⟨hlt1, hlt2⟩
    calc 4 * m + 2 = (Finset.univ : Finset (Fin (4 * m + 2))).card := (Finset.card_fin _).symm
      _ ≤ S.card := Finset.card_le_card_of_injOn f (fun j _ => hf_mem j) (fun i _ j _ h => hf_inj h)
  have hrev_unb : ∀ k : ℕ, ¬ jfaBoundedREV ex812NFA k := fun k hk => by
    obtain ⟨w, hw, hlb⟩ := hrev_lb k
    obtain ⟨a, ha, hcr⟩ := hk w hw
    exact absurd (le_trans (hlb a ha) hcr) (by omega)
  have habs_unb : ∀ k : ℕ, ¬ jfaBoundedABS ex812NFA k := fun k h =>
    hrev_unb k ((cor8_4_abs_implies_rev ex812NFA k).1 h)
  have hham_unb : ∀ k : ℕ, ¬ jfaBoundedHAM ex812NFA k := fun k h => by
    obtain ⟨w, hw, hlb⟩ := hrev_lb k
    obtain ⟨a, ha, hcr⟩ := lemma8_3_ham_implies_rev ex812NFA k h w hw
    exact absurd (le_trans (hlb a ha) hcr) (by omega)
  have hmax_unb : ∀ k : ℕ, ¬ jfaBoundedMAX ex812NFA k := fun k h => by
    obtain ⟨w, hw, hlb⟩ := hrev_lb (k + 1)
    have hr := lemma8_5_max_implies_rev ex812NFA k h w hw
    obtain ⟨a, ha, hcr⟩ := hr
    have hcard : Fintype.card Bool = 2 := Fintype.card_bool
    rw [hcard] at hcr
    exact absurd (le_trans (hlb a ha) hcr) (by omega)
  exact ⟨habs_unb, hham_unb, hrev_unb, hmax_unb⟩

/-- **Table 2 Summary:** All six `(Bounded, Unbounded)` semantic hierarchy combinations across
`(ABS, HAM, REV, MAX)` are inhabited by explicit `RS59NFA` witnesses. -/
theorem table2_all_six_separations :
    (∃ k, jfaBoundedABS ex86NFA k ∧ jfaBoundedHAM ex86NFA k ∧
        jfaBoundedREV ex86NFA k ∧ jfaBoundedMAX ex86NFA k) ∧
      ((∀ k, ¬ jfaBoundedABS ex87NFA k) ∧
        ∃ k, jfaBoundedHAM ex87NFA k ∧ jfaBoundedREV ex87NFA k ∧ jfaBoundedMAX ex87NFA k) ∧
      ((∀ k, ¬ jfaBoundedABS ex89NFA k) ∧
        (∃ k, jfaBoundedHAM ex89NFA k ∧ jfaBoundedREV ex89NFA k) ∧
        (∀ k, ¬ jfaBoundedMAX ex89NFA k)) ∧
      ((∀ k, ¬ jfaBoundedABS ex810NFA k) ∧ (∀ k, ¬ jfaBoundedHAM ex810NFA k) ∧
        ∃ k, jfaBoundedREV ex810NFA k ∧ jfaBoundedMAX ex810NFA k) ∧
      ((∀ k, ¬ jfaBoundedABS ex811NFA k) ∧ (∀ k, ¬ jfaBoundedHAM ex811NFA k) ∧
        (∃ k, jfaBoundedREV ex811NFA k) ∧ (∀ k, ¬ jfaBoundedMAX ex811NFA k)) ∧
      ((∀ k, ¬ jfaBoundedABS ex812NFA k) ∧ (∀ k, ¬ jfaBoundedHAM ex812NFA k) ∧
        (∀ k, ¬ jfaBoundedREV ex812NFA k) ∧ (∀ k, ¬ jfaBoundedMAX ex812NFA k)) :=
  ⟨⟨0, ex86_bbbb⟩,
    ⟨ex87_ubbb.1, ⟨2, ex87_ubbb.2.2⟩⟩,
    ⟨ex89_ubbu.1, ⟨2, ex89_ubbu.2.1, ex89_ubbu.2.2.1⟩, ex89_ubbu.2.2.2⟩,
    ⟨ex810_uubb.1, ex810_uubb.2.1, ⟨6, ex810_uubb.2.2.1,
      fun w hw => by
        obtain ⟨a, ha, hc⟩ := ex810_uubb.2.2.2 w hw
        exact ⟨a, ha, le_trans hc (by omega)⟩⟩⟩,
    ⟨ex811_uubu.1, ex811_uubu.2.1, ⟨2, ex811_uubu.2.2.1⟩, ex811_uubu.2.2.2⟩,
    ex812_uuuu⟩

/-! ## Section 2: `RS59` Subset Determinization & `Ang87` Myhill–Nerode / Equivalence Bridges -/

/-- Converts any `RS59DFA` into an `AngDFA` with identical states, start, transitions, and acceptors. -/
def rs59DFAToAngDFA {α Q : Type} (A : RS59DFA Q α) : AngDFA α Q where
  start := A.start
  step := A.step
  accept := A.accept

/-- Extended transition agreement between `rs59DFAToAngDFA A` and `A.evalFrom`. -/
theorem rs59DFAToAngDFA_runFrom {α Q : Type} (A : RS59DFA Q α) (q : Q) (w : List α) :
    (rs59DFAToAngDFA A).runFrom q w = A.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (A.step q a)

/-- Boolean evaluation agreement between `rs59DFAToAngDFA A` and `A.acceptsBool`. -/
theorem rs59DFAToAngDFA_eval {α Q : Type} (A : RS59DFA Q α) (w : List α) :
    (rs59DFAToAngDFA A).eval w = A.acceptsBool w := by
  change (rs59DFAToAngDFA A).accept ((rs59DFAToAngDFA A).runFrom A.start w) =
    A.accept (A.evalFrom A.start w)
  rw [rs59DFAToAngDFA_runFrom]
  rfl

/-- Propositional acceptance equivalence: `(rs59DFAToAngDFA A).lang w = true ↔ A.accepts w`. -/
theorem rs59DFAToAngDFA_lang_eq_true_iff {α Q : Type} (A : RS59DFA Q α) (w : List α) :
    (rs59DFAToAngDFA A).lang w = true ↔ A.accepts w := by
  change (rs59DFAToAngDFA A).eval w = true ↔ A.accepts w
  rw [rs59DFAToAngDFA_eval]
  exact (RS59DFA.accepts_iff_acceptsBool A w).symm

/-- Every finite-state `RS59DFA` induces a regular Boolean language for `AngDFA.IsRegularLang`. -/
theorem rs59DFAToAngDFA_isRegularLang {α Q : Type} [Fintype Q] (A : RS59DFA Q α) :
    AngDFA.IsRegularLang (rs59DFAToAngDFA A).lang :=
  ⟨Q, inferInstance, rs59DFAToAngDFA A, rfl⟩

/-- Determinizes any finite `RS59NFA` via Rabin–Scott powerset construction into an `AngDFA`. -/
def jfaSubsetAngDFA {S α : Type} [Fintype S] [DecidableEq S] (N : RS59NFA S α) :
    AngDFA α (Finset S) :=
  rs59DFAToAngDFA (RS59NFA.subsetDFA N)

/-- Powerset `AngDFA` acceptance agrees iff-for-iff with the underlying `RS59NFA`. -/
theorem jfaSubsetAngDFA_lang_eq_true_iff {S α : Type} [Fintype S] [DecidableEq S]
    (N : RS59NFA S α) (w : List α) :
    (jfaSubsetAngDFA N).lang w = true ↔ N.accepts w :=
  (rs59DFAToAngDFA_lang_eq_true_iff (RS59NFA.subsetDFA N) w).trans (RS59NFA.subsetDFA_accepts N w)

/-- Myhill–Nerode finiteness and `2^|S|` state-complexity bound for `jfaSubsetAngDFA N`. -/
theorem jfaSubsetAngDFA_nerode_bounds {S α : Type} [Fintype S] [DecidableEq S]
    (N : RS59NFA S α) :
    AngDFA.IsRegularLang (jfaSubsetAngDFA N).lang ∧
      Finite (NerodeState (jfaSubsetAngDFA N).lang) ∧
      1 ≤ nerodeIndex (jfaSubsetAngDFA N).lang ∧
      nerodeIndex (jfaSubsetAngDFA N).lang ≤ 2 ^ Fintype.card S := by
  have hmn := dfa_card_ge_nerodeIndex (jfaSubsetAngDFA N) (L := (jfaSubsetAngDFA N).lang) rfl
  refine ⟨rs59DFAToAngDFA_isRegularLang (RS59NFA.subsetDFA N), hmn.1, hmn.2.1, ?_⟩
  rw [← RS59NFA.subsetDFA_card (Q := S)]
  exact hmn.2.2

/-- Determinized `AngDFA` regularity and explicit Myhill–Nerode index bounds for all four
compiled JFA semantics (`ABS`, `REV`, `HAM`, `MAX`). -/
theorem jfaSem_angDFA_nerode_bounds {Q α : Type} [Fintype Q] [DecidableEq Q]
    [Fintype α] [DecidableEq α] (A : RS59NFA Q α) (k : ℕ) :
    ((∀ w, (jfaSubsetAngDFA (absWindowNFA A k)).lang w = true ↔ jfaAcceptsABS A k w) ∧
      nerodeIndex (jfaSubsetAngDFA (absWindowNFA A k)).lang ≤ 2 ^ Fintype.card (AbsState Q α k)) ∧
    ((∀ w, (jfaSubsetAngDFA (revTurnNFA A k)).lang w = true ↔ jfaAcceptsREV A k w) ∧
      nerodeIndex (jfaSubsetAngDFA (revTurnNFA A k)).lang ≤ 2 ^ Fintype.card (RevState Q k)) ∧
    ((∀ w, (jfaSubsetAngDFA (hamParikhNFA A k)).lang w = true ↔ jfaAcceptsHAM A k w) ∧
      nerodeIndex (jfaSubsetAngDFA (hamParikhNFA A k)).lang ≤ 2 ^ Fintype.card (HamState Q α k)) ∧
    ((∀ w, (jfaSubsetAngDFA (maxFrontierNFA A k)).lang w = true ↔ jfaAcceptsMAX A k w) ∧
      nerodeIndex (jfaSubsetAngDFA (maxFrontierNFA A k)).lang ≤ 2 ^ Fintype.card (MaxState Q k)) :=
  ⟨⟨fun w => (jfaSubsetAngDFA_lang_eq_true_iff _ w).trans (absWindowNFA_accepts_iff A k w),
      (jfaSubsetAngDFA_nerode_bounds (absWindowNFA A k)).2.2.2⟩,
   ⟨fun w => (jfaSubsetAngDFA_lang_eq_true_iff _ w).trans (revTurnNFA_accepts_iff A k w),
      (jfaSubsetAngDFA_nerode_bounds (revTurnNFA A k)).2.2.2⟩,
   ⟨fun w => (jfaSubsetAngDFA_lang_eq_true_iff _ w).trans (hamParikhNFA_accepts_iff A k w),
      (jfaSubsetAngDFA_nerode_bounds (hamParikhNFA A k)).2.2.2⟩,
   ⟨fun w => (jfaSubsetAngDFA_lang_eq_true_iff _ w).trans (maxFrontierNFA_accepts_iff A k w),
      (jfaSubsetAngDFA_nerode_bounds (maxFrontierNFA A k)).2.2.2⟩⟩

/-- Normalizes any finite `RS59DFA` onto `Fin (Fintype.card Q)` for `dfaEquivCheck`. -/
noncomputable def rs59EquivFinAngDFA {α Q : Type} [Fintype Q] (A : RS59DFA Q α) :
    AngDFA α (Fin (Fintype.card Q)) :=
  (rs59DFAToAngDFA A).equivFinDFA

/-- `rs59EquivFinAngDFA A` preserves acceptance of `A`. -/
theorem rs59EquivFinAngDFA_lang_eq_true_iff {α Q : Type} [Fintype Q]
    (A : RS59DFA Q α) (w : List α) :
    (rs59EquivFinAngDFA A).lang w = true ↔ A.accepts w := by
  unfold rs59EquivFinAngDFA
  rw [AngDFA.equivFinDFA_lang]
  exact rs59DFAToAngDFA_lang_eq_true_iff A w

/-- `Ang87` product-automaton equivalence check agrees with `RS59DFA` language equality. -/
theorem rs59_dfaEquivCheck_none_iff {α Q₁ Q₂ : Type} [Fintype Q₁] [Fintype Q₂]
    (alpha : List α) (halpha : ∀ a : α, a ∈ alpha)
    (A₁ : RS59DFA Q₁ α) (A₂ : RS59DFA Q₂ α) :
    dfaEquivCheck alpha (rs59EquivFinAngDFA A₁) (rs59EquivFinAngDFA A₂) = none ↔
      ∀ w : List α, A₁.accepts w ↔ A₂.accepts w := by
  rw [dfaEquivCheck_none_iff alpha halpha]
  constructor
  · intro hlang w
    have heq := congrFun hlang w
    rw [← rs59EquivFinAngDFA_lang_eq_true_iff A₁ w,
      ← rs59EquivFinAngDFA_lang_eq_true_iff A₂ w, heq]
  · intro hacc
    funext w
    apply Bool.eq_iff_iff.mpr
    rw [rs59EquivFinAngDFA_lang_eq_true_iff A₁ w, rs59EquivFinAngDFA_lang_eq_true_iff A₂ w]
    exact hacc w

/-- Whenever `dfaEquivCheck` returns `some γ` on normalized `RS59DFA`s, `γ` separates them. -/
theorem rs59_dfaEquivCheck_some_witness {α Q₁ Q₂ : Type} [Fintype Q₁] [Fintype Q₂]
    (alpha : List α) (A₁ : RS59DFA Q₁ α) (A₂ : RS59DFA Q₂ α) {γ : List α}
    (h : dfaEquivCheck alpha (rs59EquivFinAngDFA A₁) (rs59EquivFinAngDFA A₂) = some γ) :
    ¬ (A₁.accepts γ ↔ A₂.accepts γ) := by
  have hne := dfaEquivCheck_some_spec alpha (rs59EquivFinAngDFA A₁) (rs59EquivFinAngDFA A₂) h
  change (rs59EquivFinAngDFA A₁).lang γ ≠ (rs59EquivFinAngDFA A₂).lang γ at hne
  intro hiff
  apply hne
  apply Bool.eq_iff_iff.mpr
  rw [rs59EquivFinAngDFA_lang_eq_true_iff A₁ γ, rs59EquivFinAngDFA_lang_eq_true_iff A₂ γ]
  exact hiff

/-! ## Section 3: Master Package, Atlas Synthesis, and Ground Checks -/

/-- Master formalization bundle aggregating all four `AlmagorDS25` modules:
jump-sequence foundations, quantitative NFA compilers and erratum witnesses,
decidability/`PSPACE` reductions, Section 8 implication lattice, `Table 2` separations,
and `RS59` + `Ang87` automata bridges. -/
structure AlmagorDS25JumpingAutomataPackage where
  -- Lemma 4.7: every jump sequence has even `ABS` cost.
  costABS_even : ∀ {n : ℕ} (a : JumpSeq n), ∃ b : ℕ, jumpCostABS a = 2 * b
  -- Lemma 4.1: `jumpCostABS a ≤ n^2`, strictly `< n^2` when `n > 0`.
  costABS_le_sq : ∀ {n : ℕ} (a : JumpSeq n), jumpCostABS a ≤ n ^ 2 ∧ (0 < n → jumpCostABS a < n ^ 2)
  -- Remark 5.2 and monotonicity: `jumpCostREV a` is even and bounded by `jumpCostABS a`.
  costREV_props : ∀ {n : ℕ} (a : JumpSeq n),
    (∃ b : ℕ, jumpCostREV a = 2 * b) ∧ jumpCostREV a ≤ jumpCostABS a ∧ jumpCostMAX a ≤ jumpCostABS a
  -- Lemma 4.3 (sharp): `2 * |a_j - j| ≤ jumpCostABS a`.
  headLag_sharp : ∀ {n : ℕ} (a : JumpSeq n) (j : Fin n),
    2 * Int.natAbs (((a.pos j).val : ℤ) - (j.val : ℤ)) ≤ jumpCostABS a
  -- Universal `0`-boundedness equivalence across all four semantics.
  univBounded_zero : ∀ {Q α : Type} [DecidableEq α] (A : RS59NFA Q α),
    (jfaUnivBoundedABS A 0 ↔ ∀ w, A.accepts w) ∧
    (jfaUnivBoundedREV A 0 ↔ ∀ w, A.accepts w) ∧
    (jfaUnivBoundedHAM A 0 ↔ ∀ w, A.accepts w) ∧
    (jfaUnivBoundedMAX A 0 ↔ ∀ w, A.accepts w)
  -- Theorems 4.2, 5.1, 6.2: polynomial-size NP certificate verifiers for membership.
  np_verifiers : ∀ {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
    (A : RS59NFA Q α) (k : ℕ) (w : List α),
    (jfaAcceptsABS A k w ↔ ∃ a : JumpSeq w.length, absCertBool A (min k (w.length ^ 2)) w a = true) ∧
    (jfaAcceptsREV A k w ↔ ∃ a : JumpSeq w.length, revCertBool A (min k w.length) w a = true) ∧
    (jfaAcceptsHAM A k w ↔ ∃ a : JumpSeq w.length, hamCertBool A (min k w.length) w a = true) ∧
    (jfaAcceptsMAX A k w ↔ ∃ a : JumpSeq w.length, maxCertBool A k w a = true)
  -- Soundness of the four compiled NFAs (`absWindow`, `revTurn`, `hamParikh`, `maxFrontier`).
  compiled_nfas :
    (∀ {Q α : Type} (A : RS59NFA Q α) (k : ℕ) (w : List α),
      (absWindowNFA A k).accepts w ↔ jfaAcceptsABS A k w) ∧
    (∀ {Q α : Type} (A : RS59NFA Q α) (k : ℕ) (w : List α),
      (revTurnNFA A k).accepts w ↔ jfaAcceptsREV A k w) ∧
    (∀ {Q α : Type} [DecidableEq α] (A : RS59NFA Q α) (k : ℕ) (w : List α),
      (hamParikhNFA A k).accepts w ↔ jfaAcceptsHAM A k w) ∧
    (∀ {Q α : Type} (A : RS59NFA Q α) (k : ℕ) (w : List α),
      (maxFrontierNFA A k).accepts w ↔ jfaAcceptsMAX A k w)
  -- Lemma 7.3 crossing count bound `≤ 2 * k + 1` under `jumpCostMAX a ≤ k`.
  max_crossings : ∀ {n k : ℕ} (a : JumpSeq n), jumpCostMAX a ≤ k → ∀ {m : ℕ}, m ≤ n →
    (lrCrossings a m).card ≤ k + 1 ∧ (rlCrossings a m).card ≤ k ∧
    (lrCrossings a m).card + (rlCrossings a m).card ≤ 2 * k + 1
  -- Erratum refutations for raw literal `ABS` Lemma 4.5 initial/update conditions.
  ads25_abs_erratum : (∀ k : ℕ, ¬ absRawPaperStartCond k) ∧
    (∀ {α : Type} (f : Fin 5 → Option α × Bool), (f ⟨3, by omega⟩).2 = false →
      ¬ ∃ f' : Fin 5 → Option α × Bool,
        (f' ⟨2, by omega⟩).2 = true ∧ f' ⟨2, by omega⟩ = f ⟨3, by omega⟩)
  -- Erratum refutations for raw literal `REV` Lemma 5.4 at `k = 1` and `k = 3`.
  ads25_rev_erratum :
    ((revRawPaperNFA oddKTrapNFA 1).accepts [false, true] ∧
      ¬ jfaAcceptsREV oddKTrapNFA 1 [false, true]) ∧
    ((revRawPaperNFA oddKTrapNFA 3).accepts [false, true] ∧
      ¬ jfaAcceptsREV oddKTrapNFA 3 [false, true])
  -- Erratum refutations for literal `MAX` Observation 7.23 and Definition 7.19 deactivation.
  ads25_max_erratum :
    ((∃ a : JumpSeq 1, jumpCostMAX a ≤ 0 ∧ ∃ (i : Fin 2) (m : ℕ),
        a.idx i.val ≤ m ∧ m < a.idx (i.val + 1) ∧ (m : ℤ) - (a.idx i.val : ℤ) > (0 : ℤ) - 1) ∧
      ∃ a : JumpSeq 2, jumpCostMAX a ≤ 1 ∧ ∃ (i : Fin 3) (m : ℕ),
        a.idx i.val ≤ m ∧ m < a.idx (i.val + 1) ∧ (m : ℤ) - (a.idx i.val : ℤ) > (1 : ℤ) - 1) ∧
    (let init : Fin 4 → Finset (Fin 4) := fun x => {x}
     let afterAct : Fin 4 → Finset (Fin 4) := fun x => if x = 2 ∨ x = 3 then {2, 3} else init x
     let afterDeact := rawDef719NoRemove 1 2 afterAct
     afterDeact 3 = {1, 2, 3} ∧ afterDeact 3 ≠ {3})
  -- Regularity (`RecognizedByNFA` and `RecognizedBy1DFA`) for all four quantitative semantics.
  regularity :
    (∀ {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]
      (A : RS59NFA Q α) (k : ℕ),
      RecognizedByNFA (jfaAcceptsABS A k) ∧ RecognizedBy1DFA (jfaAcceptsABS A k)) ∧
    (∀ {Q α : Type} [Fintype Q] [DecidableEq Q] (A : RS59NFA Q α) (k : ℕ),
      RecognizedByNFA (jfaAcceptsREV A k) ∧ RecognizedBy1DFA (jfaAcceptsREV A k)) ∧
    (∀ {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]
      (A : RS59NFA Q α) (k : ℕ),
      RecognizedByNFA (jfaAcceptsHAM A k) ∧ RecognizedBy1DFA (jfaAcceptsHAM A k)) ∧
    (∀ {Q α : Type} [Fintype Q] [DecidableEq Q] (A : RS59NFA Q α) (k : ℕ),
      RecognizedByNFA (jfaAcceptsMAX A k) ∧ RecognizedBy1DFA (jfaAcceptsMAX A k))
  -- Correctness of computable `Univ-k-Bnd` deciders for all four semantics.
  univ_deciders :
    (∀ {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]
      (A : RS59NFA Q α) (k : ℕ), decideUnivBndABS A k = true ↔ jfaUnivBoundedABS A k) ∧
    (∀ {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α]
      (A : RS59NFA Q α) (k : ℕ), decideUnivBndREV A k = true ↔ jfaUnivBoundedREV A k) ∧
    (∀ {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]
      (A : RS59NFA Q α) (k : ℕ), decideUnivBndHAM A k = true ↔ jfaUnivBoundedHAM A k) ∧
    (∀ {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α]
      (A : RS59NFA Q α) (k : ℕ), decideUnivBndMAX A k = true ↔ jfaUnivBoundedMAX A k)
  -- `NFA`-universality `PSPACE`-hardness reductions (`Lemma 4.8`, `Theorems 5.5, 6.5, 7.24`).
  pspace_reductions :
    (∀ {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α] (A : RS59NFA Q α) (k : ℕ),
      (∀ x : List α, A.accepts x) ↔ jfaUnivBoundedABS (absReduceNFA A k) k) ∧
    (∀ {Q α : Type} [Fintype Q] [DecidableEq Q] (A : RS59NFA Q α) (k : ℕ),
      (∀ x : List α, A.accepts x) ↔ jfaUnivBoundedREV (revReduceNFA A k) k) ∧
    (∀ {Q α : Type} [DecidableEq α] (A : RS59NFA Q α),
      jfaUnivBoundedHAM A 1 ↔ ∀ w : List α, A.accepts w) ∧
    (∀ {Q α : Type} (A : RS59NFA Q α),
      jfaUnivBoundedMAX A 0 ↔ ∀ w : List α, A.accepts w)
  -- Section 8 implication lattice (`Lemmas 8.1–8.5`, `Corollary 8.4`).
  implication_lattice :
    (∀ {Q α : Type} (A : RS59NFA Q α) (k : ℕ), jfaBoundedABS A k → jfaBoundedMAX A k) ∧
    (∀ {Q α : Type} [DecidableEq α] (A : RS59NFA Q α) (k : ℕ),
      jfaBoundedABS A k → jfaBoundedHAM A ((2 * k + 1) * (k + 1))) ∧
    (∀ {Q α : Type} [DecidableEq α] (A : RS59NFA Q α) (k : ℕ),
      jfaBoundedHAM A k → jfaBoundedREV A (3 * k)) ∧
    (∀ {Q α : Type} [DecidableEq α] (A : RS59NFA Q α) (k : ℕ),
      jfaBoundedABS A k → jfaBoundedREV A k) ∧
    (∀ {Q α : Type} [Fintype α] [DecidableEq α] (A : RS59NFA Q α) (k : ℕ),
      jfaBoundedMAX A k → jfaBoundedREV A ((Fintype.card α - 1) * (2 * k + 1) + 1))
  -- Complete Table 2 six-region separation witnesses (`Examples 8.6–8.12`), plus repaired bounds.
  table2_separations :
    (∃ k, jfaBoundedABS ex86NFA k ∧ jfaBoundedHAM ex86NFA k ∧
        jfaBoundedREV ex86NFA k ∧ jfaBoundedMAX ex86NFA k) ∧
      ((∀ k, ¬ jfaBoundedABS ex87NFA k) ∧
        ∃ k, jfaBoundedHAM ex87NFA k ∧ jfaBoundedREV ex87NFA k ∧ jfaBoundedMAX ex87NFA k) ∧
      ((∀ k, ¬ jfaBoundedABS ex89NFA k) ∧
        (∃ k, jfaBoundedHAM ex89NFA k ∧ jfaBoundedREV ex89NFA k) ∧
        (∀ k, ¬ jfaBoundedMAX ex89NFA k)) ∧
      ((∀ k, ¬ jfaBoundedABS ex810NFA k) ∧ (∀ k, ¬ jfaBoundedHAM ex810NFA k) ∧
        ∃ k, jfaBoundedREV ex810NFA k ∧ jfaBoundedMAX ex810NFA k) ∧
      ((∀ k, ¬ jfaBoundedABS ex811NFA k) ∧ (∀ k, ¬ jfaBoundedHAM ex811NFA k) ∧
        (∃ k, jfaBoundedREV ex811NFA k) ∧ (∀ k, ¬ jfaBoundedMAX ex811NFA k)) ∧
      ((∀ k, ¬ jfaBoundedABS ex812NFA k) ∧ (∀ k, ¬ jfaBoundedHAM ex812NFA k) ∧
        (∀ k, ¬ jfaBoundedREV ex812NFA k) ∧ (∀ k, ¬ jfaBoundedMAX ex812NFA k))
  -- Exact repaired `2n + 2` `ABS` lower bound for `Example 8.7` (`c^* a c^* b c^*`).
  ex87_exact_abs_lower : ∀ n : ℕ, ∀ a : JumpSeq (n + 2),
    ex87NFA.accepts (permWord ((1 : Fin 3) :: List.replicate n 2 ++ [0])
      (JumpSeq.castLen (by simp) a)) →
      2 * n + 2 ≤ jumpCostABS a
  -- Repaired `MAX ≤ 2` greedy bound for `Example 8.10` (`(a(aa)^* b(bb)^*)^* ...`).
  ex810_repaired_max2 : jfaBoundedMAX ex810NFA 2
  -- `RS59` + `Ang87` Myhill–Nerode bounds and `dfaEquivCheck` equivalence oracle.
  ang87_bridge :
    (∀ {S α : Type} [Fintype S] [DecidableEq S] (N : RS59NFA S α),
      AngDFA.IsRegularLang (jfaSubsetAngDFA N).lang ∧
      Finite (NerodeState (jfaSubsetAngDFA N).lang) ∧
      1 ≤ nerodeIndex (jfaSubsetAngDFA N).lang ∧
      nerodeIndex (jfaSubsetAngDFA N).lang ≤ 2 ^ Fintype.card S) ∧
    (∀ {α Q₁ Q₂ : Type} [Fintype Q₁] [Fintype Q₂] (alpha : List α), (∀ a : α, a ∈ alpha) →
      ∀ (A₁ : RS59DFA Q₁ α) (A₂ : RS59DFA Q₂ α),
        dfaEquivCheck alpha (rs59EquivFinAngDFA A₁) (rs59EquivFinAngDFA A₂) = none ↔
          ∀ w : List α, A₁.accepts w ↔ A₂.accepts w)

/-- Canonical `0`-direct-`Mathlib` realization of `AlmagorDS25JumpingAutomataPackage`
aggregating all four `AlmagorDS25` formalization modules. -/
theorem almagor_dafni_salgado_2025_atlas : AlmagorDS25JumpingAutomataPackage where
  costABS_even := @lemma4_7_jumpCostABS_even
  costABS_le_sq := @lemma4_1_jumpCostABS_le_sq
  costREV_props := fun a =>
    ⟨remark5_2_jumpCostREV_even a, jumpCostREV_le_jumpCostABS a, jumpCostMAX_le_jumpCostABS a⟩
  headLag_sharp := @lemma4_3_head_lag_sharp
  univBounded_zero := @jfaUnivBounded_zero_iff
  np_verifiers := @jfa_membership_np_verifiers
  compiled_nfas :=
    ⟨@absWindowNFA_accepts_iff, @revTurnNFA_accepts_iff,
      @hamParikhNFA_accepts_iff, @maxFrontierNFA_accepts_iff⟩
  max_crossings := @lemma7_3_crossings_le_2k_add_1
  ads25_abs_erratum := ⟨absRawPaperStart_empty, @absRawPaperUpdateContradiction⟩
  ads25_rev_erratum :=
    ⟨⟨rev_raw_paper_false_k1.1, rev_raw_paper_false_k1.2.2.1⟩, rev_raw_paper_false_k3⟩
  ads25_max_erratum := ⟨obs7_23_false_at_k0_and_k1, rawDef719NoRemove_false⟩
  regularity :=
    ⟨@jfaAcceptsABS_regular, @jfaAcceptsREV_regular,
      @jfaAcceptsHAM_regular, @jfaAcceptsMAX_regular⟩
  univ_deciders :=
    ⟨@decideUnivBndABS_iff, @decideUnivBndREV_iff,
      @decideUnivBndHAM_iff, @decideUnivBndMAX_iff⟩
  pspace_reductions :=
    ⟨@absReduceNFA_pspace_reduction, @revReduceNFA_pspace_reduction,
      @jfaUnivBoundedHAM_one_iff, @jfaUnivBoundedMAX_zero_iff⟩
  implication_lattice :=
    ⟨@lemma8_1_abs_implies_max, @lemma8_2_abs_implies_ham,
      @lemma8_3_ham_implies_rev, fun A k => (cor8_4_abs_implies_rev A k).1,
      @lemma8_5_max_implies_rev⟩
  table2_separations := table2_all_six_separations
  ex87_exact_abs_lower := ex87_ubbb.2.1
  ex810_repaired_max2 := ex810_uubb.2.2.2
  ang87_bridge :=
    ⟨@jfaSubsetAngDFA_nerode_bounds, @rs59_dfaEquivCheck_none_iff⟩

/-- Concrete kernel-checked ground sanity tests (`decide` / `rfl`) validating:
`NP` certificate verifiers (`absCertBool`, `revCertBool`, `hamCertBool`, `maxCertBool`) on
`ex89NFA` (`[true, false]`) and `ex812NFA` (`[false, false, true, true]`), negative checks on
`ex810NFA` (`[true, true, false, true, false]`), `[ADS25-E3]` `Definition 7.19` witness, and
`Ang87` `dfaEquivCheck` equivalence/separation on small finite DFAs. -/
theorem almagorDS25_ground_sanity_checks :
    absCertBool ex89NFA 2 [true, false] (JumpSeq.swapZeroOne 0) = true ∧
    hamCertBool ex812NFA 2 [false, false, true, true]
      (swapPosSeq ⟨1, by decide⟩ ⟨2, by decide⟩) = true ∧
    revCertBool ex811NFA 2 [true, false] (JumpSeq.swapZeroOne 0) = true ∧
    maxCertBool ex812NFA 2 [false, false, true, true]
      (swapPosSeq ⟨1, by decide⟩ ⟨2, by decide⟩) = true ∧
    nfaAcceptsBool ex810NFA [true, true, false, true, false] = false ∧
    (let init : Fin 4 → Finset (Fin 4) := fun x => {x}
     let afterAct : Fin 4 → Finset (Fin 4) := fun x => if x = 2 ∨ x = 3 then {2, 3} else init x
     rawDef719NoRemove 1 2 afterAct 3 = {1, 2, 3}) ∧
    dfaEquivCheck [false, true]
      (rs59DFAToAngDFA (RS59DFA.mk (Q := Fin 1) (α := Bool) 0 (fun _ _ => 0) (fun _ => false)))
      (rs59DFAToAngDFA (RS59DFA.mk (Q := Fin 2) (α := Bool) 0 (fun q _ => 1 - q) (fun _ => false))) =
      none ∧
    (dfaEquivCheck [false, true]
      (rs59DFAToAngDFA (RS59DFA.mk (Q := Fin 1) (α := Bool) 0 (fun _ _ => 0) (fun _ => true)))
      (rs59DFAToAngDFA (RS59DFA.mk (Q := Fin 1) (α := Bool) 0 (fun _ _ => 0) (fun _ => false)))).isSome =
      true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · decide
  · decide

end PNP.AlmagorDS25JumpingAutomataAtlas
