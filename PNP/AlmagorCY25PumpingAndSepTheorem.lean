/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PNP.AlmagorCY25TwoWayOneCounterNetsCore
import PNP.Almagor24CounterNetDimensionCore

/-!
# Almagor–Cadilhac–Yeshurun (2025): `2-DOCN` Pumping, `1-OCN \ 2-DOCN`, and Nonsemilinear Sweeping `2-DOCN`

This module formalizes the expressiveness, separation, and pumping results from:

- S. Almagor, M. Cadilhac, and A. Yeshurun, *"Two-Way One-Counter Nets Revisited"*,
  in *33rd EACSL Annual Conference on Computer Science Logic (CSL 2025)*,
  *LIPIcs* Vol. 326, Article 19, pp. 19:1–19:25 (`doi:10.4230/LIPIcs.CSL.2025.19`,
  `arXiv:2410.22845v2`, including Appendix C).

## Main Results

1. **Appendix C & `Lemma 15` (`thm_lemma15_2DOCN_pumping`, `[ACY25-E1]`):**
   - For every deterministic two-way one-counter net `A` (`2-DOCN`) with `M = |Q|` states and
     alphabet letter `a`, setting `K = 2 * M + (M + 1) ^ (2 * (M + 1)) + 1` ensures that for any
     `x, y`, if `A` does not accept `x a^K y`, then there exists `K' ≠ K` such that `A` does not
     accept `x a^{K'} y`.
   - Proved via the paper's full Appendix C excursion analysis (`Def 19`, `Lemma 20`, `Def 21`,
     `Lemma 22`, `Lemma 23`) over integer-counter spliced traces (`IntReachN`) and inner-`a` crossing
     matching by Pigeonhole.
2. **`Corollary 16` Separation (`cor16Lang_not_in_2DOCN`, `cor16_1OCN_not_subset_2DOCN`, `[ACY25-E2]`):**
   - Explicit `6`-state `0`-`ε` `1`-OCN `cor16Net : CounterNet (Fin 3) (Fin 6) 1` recognizing
     `cor16Lang = { a^ℓ b^m c^n | ℓ > m ∨ m > n }`.
   - General embedding `in1OCN_subset_inSweeping2OCN` (`1-OCN ⊆ Sweeping 2-OCN`).
   - Strict separation `1-OCN \ 2-DOCN` (and `Sweeping 2-OCN \ 2-DOCN`) via `Lemma 15` on `a^K b^K c^K`.
3. **`Proposition 12` Sweeping `2-DOCN` Nonsemilinearity:**
   - Explicit `0`-`ε`, sweeping `2-DOCN` `prop12DOCN` recognizing
     `L_prop12 = { c^n # w | n ≥ 1 ∧ w ∈ P ∩ a^* P' ∧ w ∈ a^n (b^+ a^+)^{n-1} b^n }` (`P`, `P'` Dyck
     prefixes).
   - Pure `ℕ` proof that `|w| ≤ 2 * n^2` (tight at `(a^n b^n)^n`) and that `parikhImage prop12Lang` is
     not semilinear (`thm_prop12_parikh_not_semilinear`).
-/

set_option autoImplicit false

namespace PNP.AlmagorCY25PumpingAndSepTheorem

open PNP.RS59FiniteAutomataCore
open PNP.RS59FiniteAutomataCore.TwoWayDFA
open PNP.AlmagorCY25TwoWayOneCounterNetsCore
open PNP.Almagor24CounterNetDimensionCore

/-! ## Section 1: Appendix C Excursion Analysis and `Lemma 15` (`2-DOCN` Non-Acceptance Pumping) -/

section AppendixCPumping

/-- Pumping threshold `K = 2 * |Q| + (|Q| + 1)^(2 * (|Q| + 1)) + 1` of `Lemma 15` / Appendix C. -/
def pumpingThreshold (Q : Type) [Fintype Q] : ℕ :=
  let M := Fintype.card Q; 2 * M + (M + 1) ^ (2 * (M + 1)) + 1
private theorem pumpingThreshold_pos (Q : Type) [Fintype Q] : 0 < pumpingThreshold Q := by simp [pumpingThreshold]
private theorem innerTape_length {α : Type} (x y : List α) (a : α) (k : ℕ) :
    (fullTape (x ++ List.replicate k a ++ y)).length = x.length + k + y.length + 2 := by
  simp [fullTape, prefixTape, List.length_append]; omega
private theorem innerTape_getElem_left {α : Type} (x y₁ y₂ : List α) (a : α) (k₁ k₂ p : ℕ) (hp : p ≤ x.length)
    (h₁ : p < (fullTape (x ++ List.replicate k₁ a ++ y₁)).length)
    (h₂ : p < (fullTape (x ++ List.replicate k₂ a ++ y₂)).length) :
    (fullTape (x ++ List.replicate k₁ a ++ y₁))[p]'h₁ = (fullTape (x ++ List.replicate k₂ a ++ y₂))[p]'h₂ := by
  cases p with | zero => simp [fullTape, prefixTape] | succ i =>
    have hi : i < x.length := by omega
    simp only [fullTape, prefixTape]
    rw [List.getElem_append_left (by simp [List.length_append]; omega),
      List.getElem_append_left (by simp [List.length_append]; omega)]
    simp only [List.getElem_cons_succ, List.getElem_map]; congr 1
    rw [List.getElem_append_left (by simp [List.length_append]; omega), List.getElem_append_left hi,
      List.getElem_append_left (by simp [List.length_append]; omega), List.getElem_append_left hi]
private theorem myFullTape_getElem_succ {α : Type} (w : List α) {i : ℕ} (hi : i < w.length)
    (hi' : i + 1 < (fullTape w).length) : (fullTape w)[i + 1]'hi' = .sym (w[i]'hi) := by
  simp only [fullTape, prefixTape]; rw [List.getElem_append_left (by simp; omega)]; simp
private theorem myFullTape_getElem_rightEnd {α : Type} (w : List α) (p : ℕ)
    (hp : p < (fullTape w).length) (hpe : p = w.length + 1) : (fullTape w)[p]'hp = .rightEnd := by
  subst hpe; simp [fullTape, prefixTape]
private theorem innerTape_getElem_mid {α : Type} (x y : List α) (a : α) (k p : ℕ)
    (hlo : x.length < p) (hhi : p < x.length + k + 1) (hp : p < (fullTape (x ++ List.replicate k a ++ y)).length) :
    (fullTape (x ++ List.replicate k a ++ y))[p]'hp = .sym a := by
  have hi : p - 1 < (x ++ List.replicate k a ++ y).length := by simp [List.length_append]; omega
  rw [show (fullTape (x ++ List.replicate k a ++ y))[p]'hp =
      (fullTape (x ++ List.replicate k a ++ y))[p - 1 + 1]'(by omega) by congr 1; omega,
    myFullTape_getElem_succ _ hi]; congr 1
  rw [List.getElem_append_left (by simp [List.length_append]; omega), List.getElem_append_right (by omega)]; simp
private theorem innerTape_getElem_right {α : Type} (x y : List α) (a : α) (k₁ k₂ p : ℕ) (hp : x.length + k₁ + 1 ≤ p)
    (h₁ : p < (fullTape (x ++ List.replicate k₁ a ++ y)).length)
    (h₂ : p - k₁ + k₂ < (fullTape (x ++ List.replicate k₂ a ++ y)).length) :
    (fullTape (x ++ List.replicate k₁ a ++ y))[p]'h₁ =
      (fullTape (x ++ List.replicate k₂ a ++ y))[p - k₁ + k₂]'h₂ := by
  have hl₁ := innerTape_length x y a k₁; have hl₂ := innerTape_length x y a k₂
  rcases eq_or_lt_of_le (by omega : p ≤ x.length + k₁ + y.length + 1) with heq | hlt
  · rw [myFullTape_getElem_rightEnd _ p h₁ (by simp [List.length_append]; omega),
      myFullTape_getElem_rightEnd _ (p - k₁ + k₂) h₂ (by simp [List.length_append]; omega)]
  · have hl₁' : p - 1 < (x ++ List.replicate k₁ a ++ y).length := by simp [List.length_append]; omega
    have hl₂' : (p - k₁ + k₂) - 1 < (x ++ List.replicate k₂ a ++ y).length := by simp [List.length_append]; omega
    rw [show (fullTape (x ++ List.replicate k₁ a ++ y))[p]'h₁ =
        (fullTape (x ++ List.replicate k₁ a ++ y))[p - 1 + 1]'(by omega) by congr 1; omega,
      show (fullTape (x ++ List.replicate k₂ a ++ y))[p - k₁ + k₂]'h₂ =
        (fullTape (x ++ List.replicate k₂ a ++ y))[(p - k₁ + k₂) - 1 + 1]'(by omega) by congr 1; omega,
      myFullTape_getElem_succ _ hl₁', myFullTape_getElem_succ _ hl₂']; congr 1
    rw [List.getElem_append_right (by simp [List.length_append]; omega),
      List.getElem_append_right (by simp [List.length_append]; omega)]; congr 1; simp [List.length_append]; omega

private noncomputable def nextDetCfg {Q α : Type} (A : TwoWayOCN Q α)
    (tape : List (TapeSym α)) (c : OCNCfg Q) : Option (OCNCfg Q) := by
  classical exact if h : ∃ c', A.Step tape c c' then some (Classical.choose h) else none
private theorem nextDetCfg_spec {Q α : Type} (A : TwoWayOCN Q α) (tape : List (TapeSym α))
    {c c' : OCNCfg Q} (h : nextDetCfg A tape c = some c') : A.Step tape c c' := by
  classical unfold nextDetCfg at h; split_ifs at h with hex; cases h; exact Classical.choose_spec hex
private theorem nextDetCfg_none {Q α : Type} (A : TwoWayOCN Q α) (tape : List (TapeSym α))
    {c : OCNCfg Q} (h : nextDetCfg A tape c = none) : ∀ c', ¬ A.Step tape c c' := by
  classical unfold nextDetCfg at h; split_ifs at h with hex; exact fun c' hst => hex ⟨c', hst⟩
private noncomputable def detTrace {Q α : Type} (A : TwoWayOCN Q α)
    (tape : List (TapeSym α)) : ℕ → Option (OCNCfg Q)
  | 0 => some ⟨A.qinit, 0, 0⟩ | n + 1 => (detTrace A tape n).bind (nextDetCfg A tape)
private theorem detTrace_some_mono {Q α : Type} (A : TwoWayOCN Q α) (tape : List (TapeSym α)) :
    ∀ {n : ℕ} {c : OCNCfg Q}, detTrace A tape n = some c → ∀ k ≤ n, ∃ ck, detTrace A tape k = some ck
  | 0, c, h, k, hk => by obtain rfl : k = 0 := (by omega); exact ⟨c, h⟩
  | n + 1, c, h, k, hk => by
      cases hp : detTrace A tape n with | none => simp [detTrace, hp] at h | some cprev =>
        exact (eq_or_lt_of_le hk).elim (fun e => e ▸ ⟨c, h⟩) (fun hlt => detTrace_some_mono A tape hp k (by omega))
private theorem detTrace_step {Q α : Type} (A : TwoWayOCN Q α) (tape : List (TapeSym α)) {t : ℕ} {c₁ c₂ : OCNCfg Q}
    (h₁ : detTrace A tape t = some c₁) (h₂ : detTrace A tape (t + 1) = some c₂) : A.Step tape c₁ c₂ := by
  simp only [detTrace, h₁, Option.bind_some] at h₂; exact nextDetCfg_spec A tape h₂
private theorem detTrace_steps {Q α : Type} (A : TwoWayOCN Q α) (tape : List (TapeSym α)) :
    ∀ {n : ℕ} {c : OCNCfg Q}, detTrace A tape n = some c → A.Steps tape n ⟨A.qinit, 0, 0⟩ c
  | 0, c, h => by simp [detTrace] at h; subst h; exact TwoWayOCN.Steps.refl _
  | n + 1, c, h => by
      cases hp : detTrace A tape n with | none => simp [detTrace, hp] at h | some cprev =>
        exact TwoWayOCN.steps_snoc (detTrace_steps A tape hp)
          (detTrace_step A tape hp (by simpa [detTrace, hp] using h))
private theorem detTrace_dichotomy {Q α : Type} (A : TwoWayOCN Q α) {w : List α} (hnot : ¬ A.accepts w) :
    (∃ (T : ℕ) (seq : ℕ → OCNCfg Q), seq 0 = ⟨A.qinit, 0, 0⟩ ∧ (∀ t ≤ T, (seq t).q ≠ A.qacc) ∧
      (∀ t < T, A.Step (fullTape w) (seq t) (seq (t + 1))) ∧ (∀ c', ¬ A.Step (fullTape w) (seq T) c')) ∨
    (∃ (seq : ℕ → OCNCfg Q), seq 0 = ⟨A.qinit, 0, 0⟩ ∧ (∀ t : ℕ, (seq t).q ≠ A.qacc) ∧
      (∀ t : ℕ, A.Step (fullTape w) (seq t) (seq (t + 1)))) := by
  classical
  let tape := fullTape w; by_cases hall : ∀ t : ℕ, (detTrace A tape t).isSome
  · refine Or.inr ⟨fun t => (detTrace A tape t).getD ⟨A.qinit, 0, 0⟩, by simp [detTrace], fun t hq => ?_, fun t => ?_⟩
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hall t)
      exact hnot ⟨t, c, detTrace_steps A tape hc, by simpa [hc] using hq⟩
    · obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp (hall t)
      obtain ⟨c₂, hc₂⟩ := Option.isSome_iff_exists.mp (hall (t + 1))
      simpa [hc₁, hc₂] using detTrace_step A tape hc₁ hc₂
  · push Not at hall
    have hnone : ∃ n : ℕ, detTrace A tape n = none := by
      obtain ⟨t, ht⟩ := hall; exact ⟨t, by cases h : detTrace A tape t <;> simp_all⟩
    let n₀ := Nat.find hnone; have hn₀_spec : detTrace A tape n₀ = none := Nat.find_spec hnone
    have hn₀_pos : 0 < n₀ := by by_contra h0; have h0' : n₀ = 0 := (by omega); simp [h0', detTrace] at hn₀_spec
    let T := n₀ - 1; have hT_succ : T + 1 = n₀ := by omega
    have hT_some : (detTrace A tape T).isSome = true := by
      by_contra hns; exact Nat.find_min hnone (by omega : T < n₀) (by cases h : detTrace A tape T <;> simp_all)
    obtain ⟨c_end, hc_end⟩ := Option.isSome_iff_exists.mp hT_some
    have hnone_next : nextDetCfg A tape c_end = none := by
      have h1 := hn₀_spec; rw [← hT_succ, detTrace, hc_end, Option.bind_some] at h1; exact h1
    refine Or.inl ⟨T, fun t => (detTrace A tape t).getD ⟨A.qinit, 0, 0⟩, by simp [detTrace],
      fun t ht hq => ?_, fun t ht => ?_, by simpa [hc_end] using nextDetCfg_none A tape hnone_next⟩
    · obtain ⟨c, hc⟩ := detTrace_some_mono A tape hc_end t ht
      exact hnot ⟨t, c, detTrace_steps A tape hc, by simpa [hc] using hq⟩
    · obtain ⟨c₁, hc₁⟩ := detTrace_some_mono A tape hc_end t (by omega)
      obtain ⟨c₂, hc₂⟩ := detTrace_some_mono A tape hc_end (t + 1) (by omega)
      simpa [hc₁, hc₂] using detTrace_step A tape hc₁ hc₂
private theorem exists_eq_of_step_adj_aux (f : ℕ → ℕ) (a : ℕ) : ∀ (d z : ℕ),
      (∀ t, a ≤ t → t < a + d → f (t + 1) = f t + 1 ∨ f t = f (t + 1) + 1) →
      f a ≤ z → z ≤ f (a + d) → ∃ t, a ≤ t ∧ t ≤ a + d ∧ f t = z
  | 0, z, _, hlo, hhi => by rw [Nat.add_zero] at hhi; exact ⟨a, le_rfl, le_rfl, by omega⟩
  | d + 1, z, hadj, hlo, hhi => by
      have hlast := hadj (a + d) (by omega) (by omega); rw [show a + d + 1 = a + (d + 1) by omega] at hlast
      by_cases hprev : z ≤ f (a + d)
      · obtain ⟨t, ht1, ht2, hft⟩ := exists_eq_of_step_adj_aux f a d z (fun t h1 h2 => hadj t h1 (by omega)) hlo hprev
        exact ⟨t, ht1, by omega, hft⟩
      · exact ⟨a + (d + 1), by omega, le_rfl, by rcases hlast with h1 | h2 <;> omega⟩
private theorem exists_eq_of_step_adj (f : ℕ → ℕ) (a b : ℕ) (hab : a ≤ b)
    (hadj : ∀ t, a ≤ t → t < b → f (t + 1) = f t + 1 ∨ f t = f (t + 1) + 1) (z : ℕ) (hlo : f a ≤ z) (hhi : z ≤ f b) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ f t = z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; exact exists_eq_of_step_adj_aux f a d z hadj hlo hhi
private theorem exists_eq_of_step_adj_down (f : ℕ → ℕ) (a b : ℕ) (hab : a ≤ b)
    (hadj : ∀ t, a ≤ t → t < b → f (t + 1) = f t + 1 ∨ f t = f (t + 1) + 1) (z : ℕ) (hhi : z ≤ f a) (hlo : f b ≤ z) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ f t = z := by
  have hstep_le : ∀ d, a + d ≤ b → f (a + d) ≤ f a + d := fun d hd => by
    induction d with | zero => rw [Nat.add_zero]; exact le_rfl | succ d ih =>
      have ha := hadj (a + d) (by omega) (by omega); have := ih (by omega)
      rw [show a + d + 1 = a + (d + 1) by omega] at ha; omega
  let M_bd := f a + b + z; let g : ℕ → ℕ := fun t => M_bd - f t
  have hle : ∀ t, a ≤ t → t ≤ b → f t ≤ M_bd := fun t ht1 ht2 => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht1; have := hstep_le d ht2; dsimp [M_bd]; omega
  have hadj_g : ∀ t, a ≤ t → t < b → g (t + 1) = g t + 1 ∨ g t = g (t + 1) + 1 := fun t ht1 ht2 => by
    have := hle t ht1 (by omega); have := hle (t + 1) (by omega) (by omega); have := hadj t ht1 ht2; dsimp [g]; omega
  obtain ⟨t, ht1, ht2, hgt⟩ := exists_eq_of_step_adj g a b hab hadj_g (M_bd - z)
    (by dsimp [g, M_bd]; omega) (by dsimp [g, M_bd]; omega)
  have := hle t ht1 ht2; exact ⟨t, ht1, ht2, by dsimp [g, M_bd] at hgt ⊢; omega⟩
private theorem inner_entry_coord_period {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} (hdet : A.IsDeterministic) {tape : List (TapeSym α)}
    (a : α) (L_bd R_bd : ℕ) (hR : R_bd < tape.length)
    (hsym : ∀ p, L_bd < p → ∀ hp : p < R_bd, tape[p]'(Nat.lt_trans hp hR) = .sym a)
    (rev : Bool) (seq : ℕ → OCNCfg Q) (t_enter t_end : ℕ) (_hte : t_enter ≤ t_end)
    (hstep : ∀ t, t_enter ≤ t → t < t_end → A.Step tape (seq t) (seq (t + 1)))
    (hin : ∀ t, t_enter ≤ t → t ≤ t_end → L_bd < (seq t).pos ∧ (seq t).pos < R_bd)
    (hstart : (if rev then R_bd - (seq t_enter).pos else (seq t_enter).pos) = (if rev then 0 else L_bd) + 1)
    {fp : ℕ} (hfp1 : t_enter ≤ fp) (hfp2 : fp ≤ t_end) (hreach : (if rev then 0 else L_bd) + Fintype.card Q + 1 ≤
      (if rev then R_bd - (seq fp).pos else (seq fp).pos)) :
    (∀ t, fp ≤ t → t ≤ t_end → (if rev then R_bd - (seq fp).pos else (seq fp).pos) ≤
      (if rev then R_bd - (seq t).pos else (seq t).pos) + (Fintype.card Q - 1)) ∧
    (∃ t_a t_b, t_enter ≤ t_a ∧ t_a < t_b ∧ t_b ≤ fp ∧ (if rev then R_bd - (seq t_a).pos else (seq t_a).pos) <
      (if rev then R_bd - (seq t_b).pos else (seq t_b).pos) ∧ ∀ (m : ℕ), t_a + m ≤ t_end →
        let P := t_b - t_a
        let Δc := (if rev then R_bd - (seq t_b).pos else (seq t_b).pos) -
                  (if rev then R_bd - (seq t_a).pos else (seq t_a).pos)
        ((seq (t_a + m)).q = (seq (t_a + m % P)).q ∧ (if rev then R_bd - (seq (t_a + m)).pos else (seq (t_a + m)).pos) =
          (if rev then R_bd - (seq (t_a + m % P)).pos else (seq (t_a + m % P)).pos) + (m / P) * Δc)) := by
  classical
  let M := Fintype.card Q; let coord : ℕ → ℕ := fun t => if rev then R_bd - (seq t).pos else (seq t).pos
  let base : ℕ := if rev then 0 else L_bd; have hMpos : 0 < M := Fintype.card_pos_iff.mpr ⟨A.qinit⟩
  have hadj : ∀ t, t_enter ≤ t → t < t_end → coord (t + 1) = coord t + 1 ∨ coord t = coord (t + 1) + 1 :=
    fun t ht1 ht2 => by
      have := TwoWayOCN.step_pos_adj (hstep t ht1 ht2); have := hin t ht1 (by omega)
      have := hin (t + 1) (by omega) (by omega); cases rev <;> dsimp [coord] <;> omega
  have hex_j : ∀ j : Fin (M + 1), ∃ t, t_enter ≤ t ∧ t ≤ fp ∧ coord t = base + 1 + j.1 := fun j =>
    exists_eq_of_step_adj coord t_enter fp hfp1 (fun t ht1 ht2 => hadj t ht1 (by omega)) (base + 1 + j.1)
      (by dsimp [coord, base] at hstart ⊢; omega)
      (by have := Nat.le_of_lt_succ j.2; dsimp [coord, base] at hreach ⊢; omega)
  let g : Fin (M + 1) → ℕ := fun j => Nat.find (hex_j j)
  have hg_spec : ∀ j : Fin (M + 1), t_enter ≤ g j ∧ g j ≤ fp ∧ coord (g j) = base + 1 + j.1 :=
    fun j => Nat.find_spec (hex_j j)
  have hg_mono : ∀ {j₁ j₂ : Fin (M + 1)}, j₁ < j₂ → g j₁ < g j₂ := fun {j₁ j₂} hj => by
    have hgj₂ := hg_spec j₂
    obtain ⟨t, ht1, ht2, hct⟩ := exists_eq_of_step_adj coord t_enter (g j₂) hgj₂.1
      (fun t ht1 ht2 => hadj t ht1 (by omega)) (base + 1 + j₁.1) (by dsimp [coord, base] at hstart ⊢; omega)
      (by rw [hgj₂.2.2]; exact Nat.add_le_add_left (Nat.le_of_lt hj) _)
    have hlt : t < g j₂ := (eq_or_lt_of_le ht2).elim (fun h => by rw [h, hgj₂.2.2] at hct; omega) id
    have hle : g j₁ ≤ t := Nat.find_min' (hex_j j₁) ⟨ht1, by omega, hct⟩; omega
  obtain ⟨j₁, j₂, hjne, hqeq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin (M + 1) => (seq (g j)).q)
    (by simp [M] : Fintype.card Q < Fintype.card (Fin (M + 1)))
  obtain ⟨j_lo, j_hi, hjlt, hq_lo_hi⟩ : ∃ j_lo j_hi : Fin (M + 1), j_lo < j_hi ∧ (seq (g j_lo)).q = (seq (g j_hi)).q :=
    (lt_or_gt_of_ne hjne).elim (fun h => ⟨j₁, j₂, h, hqeq⟩) (fun h => ⟨j₂, j₁, h, hqeq.symm⟩)
  let t_a := g j_lo; let t_b := g j_hi; have hta_spec := hg_spec j_lo; have htb_spec := hg_spec j_hi
  have hta_tb : t_a < t_b := hg_mono hjlt; let P := t_b - t_a; let Δc := coord t_b - coord t_a
  have hP_pos : 0 < P := by dsimp [P]; omega
  have hΔc_pos : 0 < Δc := by
    dsimp [Δc]; rw [hta_spec.2.2, htb_spec.2.2]; exact Nat.sub_pos_of_lt (Nat.add_lt_add_left hjlt _)
  have hbelow_jhi : ∀ t, t_enter ≤ t → t < t_b → coord t < base + 1 + j_hi.1 := fun t ht1 ht2 => by
    by_contra hge
    obtain ⟨t', ht'1, ht'2, hct'⟩ := exists_eq_of_step_adj coord t_enter t ht1
      (fun s hs1 hs2 => hadj s hs1 (by omega)) (base + 1 + j_hi.1)
      (by dsimp [coord, base] at hstart ⊢; omega) (by omega)
    have htb_le : t_b ≤ t' := Nat.find_min' (hex_j j_hi) ⟨ht'1, by omega, hct'⟩; omega
  have hperiod : ∀ m : ℕ, t_a + m ≤ t_end → (seq (t_a + m)).q = (seq (t_a + m % P)).q ∧
      coord (t_a + m) = coord (t_a + m % P) + (m / P) * Δc := fun m hm => by
    induction m with
    | zero => simp [P]
    | succ m ih =>
        obtain ⟨ihq, ihc⟩ := ih (by omega); have hmod_lt : m % P < t_b - t_a := Nat.mod_lt m hP_pos
        have hstep_am := hstep (t_a + m) (by omega) (by omega)
        have hstep_au := hstep (t_a + m % P) (by omega) (by omega)
        have hin_am := hin (t_a + m) (by omega) (by omega); have hin_au := hin (t_a + m % P) (by omega) (by omega)
        have hnf_am : A.TwoNFAStep tape ((seq (t_a + m)).q, (seq (t_a + m)).pos)
            ((seq (t_a + m + 1)).q, (seq (t_a + m + 1)).pos) := by
          rcases hstep_am with ⟨hq, hp, e, d, htr, _, hmv⟩; exact ⟨hq, hp, e, d, htr, hmv⟩
        let qΔ := (m / P) * Δc
        have hpos_rel : (seq (t_a + m)).pos =
            if rev then (seq (t_a + m % P)).pos - qΔ else (seq (t_a + m % P)).pos + qΔ := by
          cases rev <;> dsimp [coord, qΔ] at ihc ⊢ <;> omega
        have hqΔ_lt : rev = true → qΔ < (seq (t_a + m % P)).pos := fun hr => by
          subst hr; dsimp [coord, qΔ] at ihc; omega
        have hnf_shift : A.TwoNFAStep tape ((seq (t_a + m)).q, (seq (t_a + m)).pos) ((seq (t_a + m % P + 1)).q,
              if rev then (seq (t_a + m % P + 1)).pos - qΔ else (seq (t_a + m % P + 1)).pos + qΔ) := by
          rcases hstep_au with ⟨hq, hp, e, d, htr, _, hmv⟩; have hp_am : (seq (t_a + m)).pos < tape.length := by omega
          have hsym_eq : tape[(seq (t_a + m)).pos]'hp_am = tape[(seq (t_a + m % P)).pos]'hp := by
            rw [hsym _ hin_am.1 hin_am.2, hsym _ hin_au.1 hin_au.2]
          refine ⟨by rw [ihq]; exact hq, hp_am, e, d, by rw [ihq, hsym_eq]; exact htr, ?_⟩
          cases d with
          | L =>
              rw [movePos_L_of_pos (by omega) (by omega), Option.some.injEq] at hmv
              rw [movePos_L_of_pos (by omega) (by omega)]; congr 1
              cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpos_rel ⊢ <;>
                [omega; (have := hqΔ_lt rfl; omega)]
          | R =>
              rw [movePos_R_of_lt (by omega), Option.some.injEq] at hmv; rw [movePos_R_of_lt (by omega)]; congr 1
              cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpos_rel ⊢ <;>
                [omega; (have := hqΔ_lt rfl; omega)]
        have huniq := twoNFAStep_unique_of_isDeterministic hdet hnf_am hnf_shift
        have hq_step : (seq (t_a + m + 1)).q = (seq (t_a + m % P + 1)).q := congrArg Prod.fst huniq
        have hpos_step : (seq (t_a + m + 1)).pos = if rev then (seq (t_a + m % P + 1)).pos - qΔ
            else (seq (t_a + m % P + 1)).pos + qΔ := congrArg Prod.snd huniq
        have hcoord_step : coord (t_a + (m + 1)) = coord (t_a + m % P + 1) + qΔ := by
          have := hin (t_a + m + 1) (by omega) (by omega); have := hin (t_a + m % P + 1) (by omega) (by omega)
          have := TwoWayOCN.step_pos_adj hstep_au; rw [show t_a + (m + 1) = t_a + m + 1 by omega]
          cases rev <;> (dsimp [coord]; rw [hpos_step]; simp only [Bool.false_eq_true, ↓reduceIte])
          have := hqΔ_lt rfl; omega
        have hm_eq : m + 1 = P * (m / P) + (m % P + 1) := by have := Nat.div_add_mod m P; omega
        by_cases hwrap : m % P + 1 < P
        · have hdiv : (m + 1) / P = m / P := by rw [hm_eq, Nat.mul_add_div hP_pos, Nat.div_eq_of_lt hwrap, Nat.add_zero]
          have hmod : (m + 1) % P = m % P + 1 := by rw [hm_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
          rw [hdiv, hmod]; exact ⟨by simpa [Nat.add_assoc] using hq_step, by simpa [Nat.add_assoc] using hcoord_step⟩
        · have hmod_eq : m % P + 1 = P := by omega
          have hdiv : (m + 1) / P = m / P + 1 := by rw [hm_eq, hmod_eq, Nat.mul_add_div hP_pos, Nat.div_self hP_pos]
          have hmod : (m + 1) % P = 0 := by rw [hm_eq, hmod_eq, Nat.mul_add_mod, Nat.mod_self]
          have htb_eq : t_a + m % P + 1 = t_b := by dsimp [P] at hmod_eq; omega
          rw [hdiv, hmod, Nat.add_zero]; refine ⟨?_, ?_⟩
          · rw [show t_a + (m + 1) = t_a + m + 1 by omega, hq_step, htb_eq]; exact hq_lo_hi.symm
          · have hle_tb : coord t_a ≤ coord t_b :=
              Nat.le_of_lt (by rw [hta_spec.2.2, htb_spec.2.2]; exact Nat.add_lt_add_left hjlt _)
            rw [hcoord_step, htb_eq, show coord t_b = coord t_a + Δc by dsimp [Δc]; omega,
              show coord (t_a + 0) = coord t_a from rfl]; dsimp [qΔ]; ring
  refine ⟨fun t ht1 ht2 => ?_, t_a, t_b, hta_spec.1, hta_tb, htb_spec.2.1,
    by show coord t_a < coord t_b; rw [hta_spec.2.2, htb_spec.2.2]; exact Nat.add_lt_add_left hjlt _, hperiod⟩
  have htb_le_fp : t_b ≤ fp := htb_spec.2.1; let m₀ := fp - t_a; let m := t - t_a
  have hp_fp := hperiod m₀ (by omega); have hp_t := hperiod m (by omega)
  rw [show t_a + m₀ = fp by omega] at hp_fp; rw [show t_a + m = t by omega] at hp_t
  have hk_le : m₀ / P ≤ m / P := Nat.div_le_div_right (by dsimp [m₀, m]; omega)
  have hmod₀ : m₀ % P < t_b - t_a := Nat.mod_lt m₀ hP_pos; have hmodm : m % P < t_b - t_a := Nat.mod_lt m hP_pos
  have hcoord_u₀ : coord (t_a + m₀ % P) < base + 1 + M := by
    have := hbelow_jhi (t_a + m₀ % P) (by omega) (by omega); have hjhi : j_hi.1 ≤ M := by omega
    omega
  have hcoord_t : base + 1 ≤ coord (t_a + m % P) := by
    have := hin (t_a + m % P) (by omega) (by omega); cases rev <;> dsimp [coord, base] at this ⊢ <;> omega
  dsimp [coord] at hp_fp hp_t hcoord_u₀ hcoord_t ⊢; rw [hp_fp.2, hp_t.2]
  have := Nat.mul_le_mul_right Δc hk_le; omega
private theorem inner_entry_period {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} (hdet : A.IsDeterministic) {tape : List (TapeSym α)}
    (a : α) (L_bd R_bd : ℕ) (hR : R_bd < tape.length)
    (hsym : ∀ p, L_bd < p → ∀ hp : p < R_bd, tape[p]'(Nat.lt_trans hp hR) = .sym a)
    (rev : Bool) (seq : ℕ → OCNCfg Q) (t_enter t_end : ℕ) (hte : t_enter ≤ t_end)
    (hstep : ∀ t, t_enter ≤ t → t < t_end → A.Step tape (seq t) (seq (t + 1)))
    (hin : ∀ t, t_enter ≤ t → t ≤ t_end → L_bd < (seq t).pos ∧ (seq t).pos < R_bd)
    (hstart : (seq t_enter).pos = if rev then R_bd - 1 else L_bd + 1)
    {fp : ℕ} (hfp1 : t_enter ≤ fp) (hfp2 : fp ≤ t_end)
    (hreach : if rev then (seq fp).pos + Fintype.card Q + 1 ≤ R_bd else L_bd + Fintype.card Q + 1 ≤ (seq fp).pos) :
    (∀ t, fp ≤ t → t ≤ t_end → if rev then (seq t).pos ≤ (seq fp).pos + (Fintype.card Q - 1)
      else (seq fp).pos ≤ (seq t).pos + (Fintype.card Q - 1)) ∧
    ((seq t_end).pos ≠ if rev then R_bd - 1 else L_bd + 1) := by
  have hMpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨A.qinit⟩; have hfp_in := hin fp hfp1 hfp2
  have hmain := inner_entry_coord_period hdet a L_bd R_bd hR hsym rev seq t_enter t_end hte hstep hin
    (by cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hstart ⊢ <;> omega)
    hfp1 hfp2 (by cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hreach ⊢ <;> omega)
  refine ⟨fun t ht1 ht2 => ?_, fun hback => ?_⟩
  · have hbd := hmain.1 t ht1 ht2; have ht_in := hin t (by omega) ht2
    cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbd ⊢ <;> omega
  · have hbd := hmain.1 t_end hfp2 le_rfl
    cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hback hreach hbd <;> omega
private theorem inner_inf_bounded {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} (hdet : A.IsDeterministic) {tape : List (TapeSym α)}
    (a : α) (L_bd R_bd : ℕ) (hR : R_bd < tape.length)
    (hsym : ∀ p, L_bd < p → ∀ hp : p < R_bd, tape[p]'(Nat.lt_trans hp hR) = .sym a)
    (rev : Bool) (seq : ℕ → OCNCfg Q) (t_enter : ℕ) (hstep : ∀ t, t_enter ≤ t → A.Step tape (seq t) (seq (t + 1)))
    (hin : ∀ t, t_enter ≤ t → L_bd < (seq t).pos ∧ (seq t).pos < R_bd)
    (hstart : (seq t_enter).pos = if rev then R_bd - 1 else L_bd + 1) : ∀ t, t_enter ≤ t →
      if rev then R_bd - Fintype.card Q ≤ (seq t).pos else (seq t).pos ≤ L_bd + Fintype.card Q := by
  intro t ht; by_contra hbig; have h_in_t := hin t ht; let t_end := t + (R_bd + 1) * (t + 1)
  have hmain := inner_entry_coord_period hdet a L_bd R_bd hR hsym rev seq t_enter t_end (by omega)
    (fun s hs1 _ => hstep s hs1) (fun s hs1 _ => hin s hs1)
    (by cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hstart ⊢ <;> omega)
    ht (by omega) (by cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbig ⊢ <;> omega)
  obtain ⟨t_a, t_b, hta, htab, htb, hΔpos, hper⟩ := hmain.2; let P := t_b - t_a
  have hP_pos : 0 < P := by dsimp [P]; omega
  have hmul_le : R_bd * P ≤ (R_bd + 1) * (t + 1) := Nat.mul_le_mul (by omega) (by dsimp [P]; omega)
  have hm := (hper (R_bd * P) (by dsimp [t_end]; omega)).2; dsimp only [P] at hm
  rw [Nat.mul_mod_left R_bd (t_b - t_a), Nat.mul_div_left R_bd hP_pos, Nat.add_zero] at hm
  have hin_ta := hin t_a hta; have hin_big := hin (t_a + R_bd * P) (by omega); dsimp only [P] at hin_big
  have h1 := Nat.le_mul_of_pos_right R_bd (Nat.sub_pos_of_lt hΔpos)
  cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm h1 <;> omega
private inductive Seg | stay (side : Bool) (t₀ t₁ : ℕ) | cross (dir isSink : Bool) (t₀ t₁ : ℕ) deriving DecidableEq
private def Seg.t₀ : Seg → ℕ | .stay _ t₀ _ => t₀ | .cross _ _ t₀ _ => t₀
private def Seg.t₁ : Seg → ℕ | .stay _ _ t₁ => t₁ | .cross _ _ _ t₁ => t₁
private def Seg.isCross : Seg → Bool | .stay _ _ _ => false | .cross _ _ _ _ => true
private def Seg.isFullLR : Seg → Bool | .cross false false _ _ => true | _ => false
private def SegValid {Q : Type} (seq : ℕ → OCNCfg Q) (L_bd R_bd M T : ℕ) : Seg → Prop
  | .stay false t₀ t₁ => t₀ ≤ t₁ ∧ t₁ ≤ T ∧ (seq t₀).pos ≤ L_bd ∧ (t₁ = T ∨ (seq t₁).pos = L_bd) ∧
      (∀ t, t₀ ≤ t → t ≤ t₁ → (seq t).pos ≤ L_bd + M)
  | .stay true t₀ t₁ => t₀ ≤ t₁ ∧ t₁ ≤ T ∧ R_bd ≤ (seq t₀).pos ∧ (t₁ = T ∨ (seq t₁).pos = R_bd) ∧
      (∀ t, t₀ ≤ t → t ≤ t₁ → R_bd - M ≤ (seq t).pos)
  | .cross false false t₀ t₁ => t₀ + 1 < t₁ ∧ t₁ ≤ T ∧ (seq t₀).pos = L_bd ∧ (seq (t₀ + 1)).pos = L_bd + 1 ∧
      (seq t₁).pos = R_bd ∧
      (∀ t, t₀ < t → t < t₁ → L_bd < (seq t).pos ∧ (seq t).pos < R_bd) ∧
      (∀ p t, L_bd < p → p < R_bd → t₀ < t → t < t₁ → (seq t).pos = p →
        ∀ t', t ≤ t' → t' ≤ t₁ → p ≤ (seq t').pos + (M - 1))
  | .cross true false t₀ t₁ => t₀ + 1 < t₁ ∧ t₁ ≤ T ∧ (seq t₀).pos = R_bd ∧ (seq (t₀ + 1)).pos = R_bd - 1 ∧
      (seq t₁).pos = L_bd ∧
      (∀ t, t₀ < t → t < t₁ → L_bd < (seq t).pos ∧ (seq t).pos < R_bd) ∧
      (∀ p t, L_bd < p → p < R_bd → t₀ < t → t < t₁ → (seq t).pos = p →
        ∀ t', t ≤ t' → t' ≤ t₁ → (seq t').pos ≤ p + (M - 1))
  | .cross false true t₀ t₁ => t₀ + 1 ≤ t₁ ∧ t₁ = T ∧ (seq t₀).pos = L_bd ∧ (seq (t₀ + 1)).pos = L_bd + 1 ∧
      (∀ t, t₀ < t → t ≤ t₁ → L_bd < (seq t).pos ∧ (seq t).pos < R_bd) ∧
      (∃ t_hi, t₀ < t_hi ∧ t_hi ≤ t₁ ∧ L_bd + M + 1 ≤ (seq t_hi).pos) ∧
      (∀ p t, L_bd < p → p < R_bd → t₀ < t → t ≤ t₁ → (seq t).pos = p →
        ∀ t', t ≤ t' → t' ≤ t₁ → p ≤ (seq t').pos + (M - 1))
  | .cross true true t₀ t₁ => t₀ + 1 ≤ t₁ ∧ t₁ = T ∧ (seq t₀).pos = R_bd ∧ (seq (t₀ + 1)).pos = R_bd - 1 ∧
      (∀ t, t₀ < t → t ≤ t₁ → L_bd < (seq t).pos ∧ (seq t).pos < R_bd) ∧
      (∃ t_lo, t₀ < t_lo ∧ t_lo ≤ t₁ ∧ (seq t_lo).pos + M + 1 ≤ R_bd) ∧
      (∀ p t, L_bd < p → p < R_bd → t₀ < t → t ≤ t₁ → (seq t).pos = p →
        ∀ t', t ≤ t' → t' ≤ t₁ → (seq t').pos ≤ p + (M - 1))
private def SegChain {Q : Type} (seq : ℕ → OCNCfg Q) (L_bd R_bd M T : ℕ) : ℕ → ℕ → List Seg → Prop
  | t_start, t_end, [] => t_start = t_end
  | t_start, t_end, s :: rest =>
      s.t₀ = t_start ∧ SegValid seq L_bd R_bd M T s ∧ SegChain seq L_bd R_bd M T s.t₁ t_end rest
private theorem segChain_append {Q : Type} {seq : ℕ → OCNCfg Q} {L_bd R_bd M T t₀ t₁ t₂ : ℕ} {xs ys : List Seg}
    (hx : SegChain seq L_bd R_bd M T t₀ t₁ xs) (hy : SegChain seq L_bd R_bd M T t₁ t₂ ys) :
    SegChain seq L_bd R_bd M T t₀ t₂ (xs ++ ys) := by
  induction xs generalizing t₀ with | nil => cases hx; exact hy | cons _ _ ih => exact ⟨hx.1, hx.2.1, ih hx.2.2⟩
private def Seg.isFullCross : Seg → Bool | .cross _ false _ _ => true | _ => false
private def Seg.isSink : Seg → Bool | .cross _ true _ _ => true | _ => false
private theorem segChain_eq_T_no_cross {Q : Type} {seq : ℕ → OCNCfg Q} {L_bd R_bd M T : ℕ} :
    ∀ {xs : List Seg}, SegChain seq L_bd R_bd M T T T xs → xs.countP Seg.isCross = 0
  | [], _ => by simp
  | s :: rest, ⟨h0, hv, hrest⟩ => by
      have hnc : s.isCross = false := by
        cases s with | stay => rfl | cross dir sink _ _ =>
          cases dir <;> cases sink <;> dsimp [SegValid] at hv <;> dsimp [Seg.t₀] at h0 <;> omega
      have hst1 : s.t₁ = T := by
        cases s with
        | stay side _ _ => cases side <;> dsimp [SegValid] at hv <;> dsimp [Seg.t₀, Seg.t₁] at h0 ⊢ <;> omega
        | cross dir sink _ _ => cases dir <;> cases sink <;> simp [Seg.isCross] at hnc
      rw [List.countP_cons_of_neg (by simp [hnc])]; exact segChain_eq_T_no_cross (hst1 ▸ hrest)
private theorem seg_chain_bound_aux {Q : Type} {seq : ℕ → OCNCfg Q} {L_bd R_bd M T : ℕ}
    (hK : L_bd + 2 * M + 2 ≤ R_bd) : ∀ (xs : List Seg) (t₀ : ℕ) (onRight : Bool), SegChain seq L_bd R_bd M T t₀ T xs →
      (if onRight then R_bd ≤ (seq t₀).pos else (seq t₀).pos ≤ L_bd) →
      xs.countP Seg.isCross ≤ 2 * xs.countP Seg.isFullLR + (if onRight then 2 else 1)
  | [], _, onRight, _, _ => by cases onRight <;> simp
  | s :: rest, t₀, onRight, ⟨h0, hv, hrest⟩, hside => by
      cases s with
      | stay side a b =>
          cases side <;> dsimp [SegValid] at hv <;> dsimp [Seg.t₀, Seg.t₁] at h0 hrest <;> subst h0 <;>
            simp only [List.countP_cons, Seg.isCross, Seg.isFullLR, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;>
            cases onRight <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside ⊢ <;>
            first | omega | (rcases hv.2.2.2.1 with rfl | hpos <;>
              [(have := segChain_eq_T_no_cross hrest; omega);
               first | exact seg_chain_bound_aux hK rest b false hrest (by simp [hpos])
                     | exact seg_chain_bound_aux hK rest b true hrest (by simp [hpos])])
      | cross dir sink a b =>
          cases dir <;> cases sink <;> dsimp [SegValid] at hv <;> dsimp [Seg.t₀, Seg.t₁] at h0 hrest <;>
            subst h0 <;> cases onRight <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside ⊢
          · have ih := seg_chain_bound_aux hK rest b true hrest (by simp [hv.2.2.2.2.1.symm.le])
            simp only [↓reduceIte] at ih; simp only [List.countP_cons, Seg.isCross, Seg.isFullLR, ↓reduceIte]; omega
          · omega
          · rw [hv.2.1] at hrest; have h0' := segChain_eq_T_no_cross hrest
            simp only [List.countP_cons, Seg.isCross, Seg.isFullLR, Bool.false_eq_true, ↓reduceIte, h0']; omega
          · omega
          · omega
          · have ih := seg_chain_bound_aux hK rest b false hrest (by simp [hv.2.2.2.2.1.le])
            simp only [Bool.false_eq_true, ↓reduceIte] at ih
            simp only [List.countP_cons, Seg.isCross, Seg.isFullLR, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
          · omega
          · rw [hv.2.1] at hrest; have h0' := segChain_eq_T_no_cross hrest
            simp only [List.countP_cons, Seg.isCross, Seg.isFullLR, Bool.false_eq_true, ↓reduceIte, h0']; omega
private theorem seg_chain_LR_RL_bound {Q : Type} {seq : ℕ → OCNCfg Q} {L_bd R_bd M T : ℕ}
    (hK : L_bd + 2 * M + 2 ≤ R_bd) (xs : List Seg) (hch : SegChain seq L_bd R_bd M T 0 T xs)
    (h0 : (seq 0).pos ≤ L_bd) : xs.countP Seg.isCross ≤ 2 * xs.countP Seg.isFullLR + 1 :=
  seg_chain_bound_aux hK xs 0 false hch h0
private theorem inner_no_return_after_reach {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} (hdet : A.IsDeterministic) {tape : List (TapeSym α)}
    (a : α) (L_bd R_bd : ℕ) (hR : R_bd < tape.length)
    (hsym : ∀ p, L_bd < p → ∀ hp : p < R_bd, tape[p]'(Nat.lt_trans hp hR) = .sym a)
    (rev : Bool) (seq : ℕ → OCNCfg Q) (t₀ t_mid t_bound : ℕ)
    (hstep : ∀ t, t₀ < t → t < t_bound → A.Step tape (seq t) (seq (t + 1)))
    (h1 : t₀ < t_mid) (_htmid : t_mid ≤ t_bound) (hstart : (seq (t₀ + 1)).pos = if rev then R_bd - 1 else L_bd + 1)
    (h_init : ∀ u, t₀ < u → u ≤ t_mid → if rev then (seq u).pos < R_bd else L_bd < (seq u).pos)
    (hopp : ∀ u, t₀ < u → u ≤ t_bound → if rev then L_bd < (seq u).pos else (seq u).pos < R_bd)
    (hreach : if rev then (seq t_mid).pos + Fintype.card Q + 1 ≤ R_bd
      else L_bd + Fintype.card Q + 1 ≤ (seq t_mid).pos) :
    ∀ u, t₀ < u → u ≤ t_bound → if rev then (seq u).pos < R_bd else L_bd < (seq u).pos := by
  classical
  intro u hu1 hu2; by_contra hbad
  have hback : ∃ s, t_mid ≤ s ∧ s ≤ t_bound ∧ if rev then R_bd ≤ (seq s).pos else (seq s).pos ≤ L_bd := by
    by_cases hus : t_mid ≤ u
    · exact ⟨u, hus, hu2, by cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbad ⊢ <;> omega⟩
    · have := h_init u hu1 (by omega); cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbad this <;> omega
  set t_back := Nat.find hback with htb_def; have htb_spec := Nat.find_spec hback; rw [← htb_def] at htb_spec
  have htmid_lt_tb : t_mid < t_back := (eq_or_lt_of_le htb_spec.1).elim (fun heq => by
    rw [← heq] at htb_spec; cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at htb_spec hreach <;> omega) id
  have h_in_same : ∀ x, t₀ < x → x < t_back → if rev then (seq x).pos < R_bd else L_bd < (seq x).pos := fun x hx1 hx2 =>
    if hxi : x ≤ t_mid then h_init x hx1 hxi else by
      by_contra hxbad; exact Nat.find_min hback hx2 ⟨by omega, by omega, by
        cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxbad ⊢ <;> omega⟩
  have hprev : (seq (t_back - 1)).pos = if rev then R_bd - 1 else L_bd + 1 := by
    have hs1 := h_in_same (t_back - 1) (by omega) (by omega)
    have ha := TwoWayOCN.step_pos_adj (hstep (t_back - 1) (by omega) (by omega))
    rw [show t_back - 1 + 1 = t_back by omega] at ha
    cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs1 htb_spec ⊢ <;> omega
  have hin : ∀ x, t₀ + 1 ≤ x → x ≤ t_back - 1 → L_bd < (seq x).pos ∧ (seq x).pos < R_bd := fun x hx1 hx2 => by
    have a1 := h_in_same x (by omega) (by omega); have a2 := hopp x (by omega) (by omega)
    cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at a1 a2 <;> exact ⟨by omega, by omega⟩
  exact (inner_entry_period hdet a L_bd R_bd hR hsym rev seq (t₀ + 1) (t_back - 1) (by omega)
    (fun x hx1 hx2 => hstep x (by omega) (by omega)) hin hstart
    (by omega : t₀ + 1 ≤ t_mid) (by omega : t_mid ≤ t_back - 1) hreach).2 hprev
private theorem find_last_boundary_before {Q : Type} (seq : ℕ → OCNCfg Q)
    (L_bd R_bd M : ℕ) (_hK : L_bd + 2 * M + 2 ≤ R_bd) (side : Bool) (t tfar : ℕ) (ht_le : t ≤ tfar)
    (hadj : ∀ u, t ≤ u → u < tfar → (seq (u + 1)).pos = (seq u).pos + 1 ∨ (seq u).pos = (seq (u + 1)).pos + 1)
    (hside : if side then R_bd ≤ (seq t).pos else (seq t).pos ≤ L_bd)
    (hfar : if side then (seq tfar).pos + M + 1 ≤ R_bd else L_bd + M + 1 ≤ (seq tfar).pos)
    (hstay : ∀ u, t ≤ u → u < tfar → if side then R_bd - M ≤ (seq u).pos else (seq u).pos ≤ L_bd + M) :
    ∃ t₀, t ≤ t₀ ∧ t₀ < tfar ∧ (seq t₀).pos = (if side then R_bd else L_bd) ∧
      (seq (t₀ + 1)).pos = (if side then R_bd - 1 else L_bd + 1) ∧
      (∀ u, t₀ < u → u ≤ tfar → if side then (seq u).pos < R_bd else L_bd < (seq u).pos) := by
  classical
  let bd := if side then R_bd else L_bd; let S := (Finset.Ico t tfar).filter (fun u => (seq u).pos = bd)
  have hhit : ∀ s, t ≤ s → s ≤ tfar → (if side then R_bd ≤ (seq s).pos else (seq s).pos ≤ L_bd) →
      ∃ u, s ≤ u ∧ u < tfar ∧ (seq u).pos = bd := fun s hs1 hs2 hps => by
    obtain ⟨u, hu1, hu2, hpu⟩ : ∃ u, s ≤ u ∧ u ≤ tfar ∧ (seq u).pos = bd := by
      cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hps hfar bd
      · simpa [bd] using exists_eq_of_step_adj (fun x => (seq x).pos) s tfar hs2
          (fun x hx1 hx2 => hadj x (by omega) hx2) L_bd hps (by omega)
      · simpa [bd] using exists_eq_of_step_adj_down (fun x => (seq x).pos) s tfar hs2
          (fun x hx1 hx2 => hadj x (by omega) hx2) R_bd hps (by omega)
    exact ⟨u, hu1, (eq_or_lt_of_le hu2).elim (fun h => by
      subst h; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, bd] at hfar hpu <;> omega) id, hpu⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨u, hu1, hu2, hpu⟩ := hhit t le_rfl ht_le hside
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hu1, hu2⟩, hpu⟩⟩
  let t₀ := S.max' hS_ne; have ht₀_mem := Finset.mem_filter.mp (S.max'_mem hS_ne)
  have ht₀_bds := Finset.mem_Ico.mp ht₀_mem.1; have ht₀_pos : (seq t₀).pos = bd := ht₀_mem.2
  have h_past : ∀ u, t₀ < u → u ≤ tfar → if side then (seq u).pos < R_bd else L_bd < (seq u).pos := by
    intro u hu1 hu2; by_contra hbad
    obtain ⟨u', hu'1, hu'_lt, hpu'⟩ := hhit u (by omega) hu2 (by
      cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbad ⊢ <;> omega)
    have hle_max := S.le_max' u' (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hu'_lt⟩, hpu'⟩); omega
  have ht₀1 : (seq (t₀ + 1)).pos = if side then R_bd - 1 else L_bd + 1 := by
    have ha := hadj t₀ ht₀_bds.1 ht₀_bds.2; have hin := h_past (t₀ + 1) (by omega) ht₀_bds.2
    dsimp only [bd] at ht₀_pos; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht₀_pos hin ⊢ <;> omega
  exact ⟨t₀, ht₀_bds.1, ht₀_bds.2, ht₀_pos, ht₀1, h_past⟩
private theorem inner_entry_bound_of_inLR {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} (hdet : A.IsDeterministic) {tape : List (TapeSym α)}
    (a : α) (L_bd R_bd : ℕ) (hR : R_bd < tape.length)
    (hsym : ∀ p, L_bd < p → ∀ hp : p < R_bd, tape[p]'(Nat.lt_trans hp hR) = .sym a)
    (side : Bool) (seq : ℕ → OCNCfg Q) (t₀ t_end : ℕ) (hte : t₀ < t_end)
    (hstep : ∀ t, t₀ < t → t < t_end → A.Step tape (seq t) (seq (t + 1)))
    (hstart : (seq (t₀ + 1)).pos = if side then R_bd - 1 else L_bd + 1)
    (hin : ∀ t, t₀ < t → t ≤ t_end → L_bd < (seq t).pos ∧ (seq t).pos < R_bd) :
    ∀ p x, L_bd < p → p < R_bd → t₀ < x → x ≤ t_end → (seq x).pos = p → ∀ x', x ≤ x' → x' ≤ t_end →
        if side then (seq x').pos ≤ p + (Fintype.card Q - 1) else p ≤ (seq x').pos + (Fintype.card Q - 1) := by
  intro p x hpL hpR hx1 hx2 hpx x' hx'1 hx'2
  by_cases hsm : if side then R_bd - Fintype.card Q ≤ p else p ≤ L_bd + Fintype.card Q
  · have := hin x' (by omega) hx'2; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsm ⊢ <;> omega
  · have hper := inner_entry_period hdet a L_bd R_bd hR hsym side seq (t₀ + 1) t_end (by omega)
      (fun u hu1 hu2 => hstep u (by omega) hu2) (fun u hu1 hu2 => hin u (by omega) hu2) hstart
      (by omega : t₀ + 1 ≤ x) hx2 (by cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsm ⊢ <;> omega)
    simpa [hpx] using hper.1 x' hx'1 hx'2
private theorem cross_seg_of_exit {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} (hdet : A.IsDeterministic) {tape : List (TapeSym α)}
    (a : α) (L_bd R_bd T : ℕ) (hR : R_bd < tape.length)
    (hsym : ∀ p, L_bd < p → ∀ hp : p < R_bd, tape[p]'(Nat.lt_trans hp hR) = .sym a)
    (_hK : L_bd + 2 * Fintype.card Q + 2 ≤ R_bd) (seq : ℕ → OCNCfg Q) (side : Bool) (t_far t₀ t_exit : ℕ)
    (hstep : ∀ t, t₀ < t → t < t_exit → A.Step tape (seq t) (seq (t + 1)))
    (ht₀_far : t₀ < t_far) (hfar_lt_exit : t_far < t_exit) (ht_ex_T : t_exit ≤ T)
    (ht₀_pos : (seq t₀).pos = if side then R_bd else L_bd)
    (ht₀1_pos : (seq (t₀ + 1)).pos = if side then R_bd - 1 else L_bd + 1)
    (h_past : ∀ u, t₀ < u → u ≤ t_far → if side then (seq u).pos < R_bd else L_bd < (seq u).pos)
    (hfar_bd : if side then (seq t_far).pos + Fintype.card Q + 1 ≤ R_bd
      else L_bd + Fintype.card Q + 1 ≤ (seq t_far).pos)
    (hopp_lt : ∀ u, t₀ < u → u < t_exit → if side then L_bd < (seq u).pos else (seq u).pos < R_bd)
    (hexit_opp : if side then (seq t_exit).pos ≤ L_bd else R_bd ≤ (seq t_exit).pos) :
    SegValid seq L_bd R_bd (Fintype.card Q) T (.cross side false t₀ t_exit) := by
  have hs_in := inner_no_return_after_reach hdet a L_bd R_bd hR hsym side seq t₀ t_far (t_exit - 1)
    (fun u hu1 hu2 => hstep u hu1 (by omega)) ht₀_far (by omega) ht₀1_pos
    h_past (fun u hu1 hu2 => hopp_lt u hu1 (by omega)) hfar_bd
  have h_in_LR : ∀ u, t₀ < u → u < t_exit → L_bd < (seq u).pos ∧ (seq u).pos < R_bd := fun u hu1 hu2 => by
    have a1 := hs_in u hu1 (by omega); have a2 := hopp_lt u hu1 hu2
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at a1 a2 <;> exact ⟨by omega, by omega⟩
  have hexit_pos : (seq t_exit).pos = if side then L_bd else R_bd := by
    have hprev := h_in_LR (t_exit - 1) (by omega) (by omega)
    have ha := TwoWayOCN.step_pos_adj (hstep (t_exit - 1) (by omega) (by omega))
    rw [show t_exit - 1 + 1 = t_exit by omega] at ha
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hexit_opp ⊢ <;> omega
  have hp_raw := inner_entry_bound_of_inLR hdet a L_bd R_bd hR hsym side seq t₀ (t_exit - 1) (by omega)
    (fun u hu1 hu2 => hstep u hu1 (by omega)) ht₀1_pos (fun u hu1 hu2 => h_in_LR u hu1 (by omega))
  cases side <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at hexit_pos
     exact ⟨by omega, ht_ex_T, ht₀_pos, ht₀1_pos, hexit_pos, h_in_LR, fun p x hpL hpR hx1 hx2 hpx x' hx'1 hx'2 =>
       (eq_or_lt_of_le hx'2).elim (fun h => by rw [h, hexit_pos]; omega) (fun hlt => by
         simpa [Bool.false_eq_true, ↓reduceIte] using hp_raw p x hpL hpR hx1 (by omega) hpx x' hx'1 (by omega))⟩)
private theorem decompose_tail {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} (hdet : A.IsDeterministic) {tape : List (TapeSym α)}
    (a : α) (L_bd R_bd T : ℕ) (hR : R_bd < tape.length)
    (hsym : ∀ p, L_bd < p → ∀ hp : p < R_bd, tape[p]'(Nat.lt_trans hp hR) = .sym a)
    (hK : L_bd + 2 * Fintype.card Q + 2 ≤ R_bd)
    (seq : ℕ → OCNCfg Q) (hstep : ∀ t < T, A.Step tape (seq t) (seq (t + 1))) :
    ∀ (d t : ℕ), T - t ≤ d → t ≤ T → ((seq t).pos ≤ L_bd ∨ R_bd ≤ (seq t).pos) →
      ∃ xs : List Seg, SegChain seq L_bd R_bd (Fintype.card Q) T t T xs
  | 0, t, hd, ht, _ => ⟨[], by dsimp [SegChain]; omega⟩
  | d + 1, t, hd, ht, hside => by
      classical
      let M := Fintype.card Q; by_cases ht_eq : t = T
      · subst ht_eq; exact ⟨[], rfl⟩
      let side : Bool := decide (R_bd ≤ (seq t).pos)
      have h_start_side : if side then R_bd ≤ (seq t).pos else (seq t).pos ≤ L_bd := hside.elim
        (fun hL => by simp [side, decide_eq_false (by omega : ¬ R_bd ≤ (seq t).pos), hL])
        (fun hR' => by simp [side, decide_eq_true hR', hR'])
      have hadj : ∀ u < T, (seq (u + 1)).pos = (seq u).pos + 1 ∨ (seq u).pos = (seq (u + 1)).pos + 1 :=
        fun u hu => TwoWayOCN.step_pos_adj (hstep u hu)
      by_cases hbreak : ∃ s, t ≤ s ∧ s ≤ T ∧ if side then (seq s).pos + M + 1 ≤ R_bd else L_bd + M + 1 ≤ (seq s).pos
      · set t_far := Nat.find hbreak with htf_def; have hfar_s := Nat.find_spec hbreak; rw [← htf_def] at hfar_s
        have hstay_s : ∀ u, t ≤ u → u < t_far →
            if side then R_bd - M ≤ (seq u).pos else (seq u).pos ≤ L_bd + M := fun u hu1 hu2 => by
          by_contra hbad; exact Nat.find_min hbreak hu2 ⟨hu1, by omega, by
            cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at hbad ⊢ <;> omega⟩
        obtain ⟨t₀, ht₀1, ht₀_far, ht₀_pos, ht₀1_pos, h_past⟩ :=
          find_last_boundary_before seq L_bd R_bd M hK side t t_far hfar_s.1
            (fun u _ hu2 => hadj u (by omega)) h_start_side hfar_s.2.2 hstay_s
        have hstay_val : SegValid seq L_bd R_bd M T (.stay side t t₀) := by
          cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at h_start_side ht₀_pos hstay_s ⊢ <;>
            exact ⟨ht₀1, by omega, h_start_side, Or.inr ht₀_pos, fun u hu1 hu2 => hstay_s u hu1 (by omega)⟩
        by_cases hreachOpp : ∃ s, t₀ < s ∧ s ≤ T ∧ if side then (seq s).pos ≤ L_bd else R_bd ≤ (seq s).pos
        · set t_exit := Nat.find hreachOpp with hte_def; have hex_s := Nat.find_spec hreachOpp; rw [← hte_def] at hex_s
          have hopp_lt : ∀ u, t₀ < u → u < t_exit →
              if side then L_bd < (seq u).pos else (seq u).pos < R_bd := fun u hu1 hu2 => by
            by_contra hbad; exact Nat.find_min hreachOpp hu2 ⟨hu1, by omega, by
              cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at hbad ⊢ <;> omega⟩
          have hfar_bd : if side then L_bd < (seq t_far).pos else (seq t_far).pos < R_bd := by
            by_cases heq : t = t_far
            · rw [← heq] at hfar_s; cases hs_b : side <;>
                simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at hfar_s h_start_side ⊢ <;> omega
            · have hp := hstay_s (t_far - 1) (by omega) (by omega); have ha := hadj (t_far - 1) (by omega)
              rw [show t_far - 1 + 1 = t_far by omega] at ha
              cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at hp ⊢ <;> omega
          have hfar_lt_exit : t_far < t_exit := by
            by_contra hle; rcases eq_or_lt_of_le (by omega : t_exit ≤ t_far) with heq | hlt
            · rw [← heq] at hfar_bd
              cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at hfar_bd hex_s <;> omega
            · have := hstay_s t_exit (by omega) hlt
              cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at this hex_s <;> omega
          have hcross_val := cross_seg_of_exit hdet a L_bd R_bd T hR hsym hK seq side t_far t₀ t_exit
            (fun u _ hu2 => hstep u (by omega)) ht₀_far hfar_lt_exit hex_s.2.1
            ht₀_pos ht₀1_pos h_past hfar_s.2.2 hopp_lt hex_s.2.2
          obtain ⟨rest, hrest⟩ := decompose_tail hdet a L_bd R_bd T hR hsym hK seq hstep d t_exit (by omega) hex_s.2.1
            (by have he := hex_s.2.2; cases hs_b : side <;>
              simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at he; exact Or.inr he; exact Or.inl he)
          exact ⟨.stay side t t₀ :: .cross side false t₀ t_exit :: rest, ⟨rfl, hstay_val, ⟨rfl, hcross_val, hrest⟩⟩⟩
        · have hopp_lt : ∀ u, t₀ < u → u ≤ T →
              if side then L_bd < (seq u).pos else (seq u).pos < R_bd := fun u hu1 hu2 => by
            by_contra hbad; exact hreachOpp ⟨u, hu1, hu2, by
              cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at hbad ⊢ <;> omega⟩
          have hs_in := inner_no_return_after_reach hdet a L_bd R_bd hR hsym side seq t₀ t_far T
            (fun u _ hu2 => hstep u hu2) ht₀_far hfar_s.2.1 ht₀1_pos h_past hopp_lt hfar_s.2.2
          have h_in_LR : ∀ u, t₀ < u → u ≤ T → L_bd < (seq u).pos ∧ (seq u).pos < R_bd := fun u hu1 hu2 => by
            have a1 := hs_in u hu1 hu2; have a2 := hopp_lt u hu1 hu2
            cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at a1 a2 <;>
              exact ⟨by omega, by omega⟩
          have hp_bd := inner_entry_bound_of_inLR hdet a L_bd R_bd hR hsym side seq t₀ T
            (by omega) (fun u _ hu2 => hstep u hu2) ht₀1_pos h_in_LR
          have hsink_val : SegValid seq L_bd R_bd M T (.cross side true t₀ T) := by
            cases hs_b : side <;>
              simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at ht₀_pos ht₀1_pos hfar_s hp_bd ⊢ <;>
              exact ⟨by omega, rfl, ht₀_pos, ht₀1_pos, h_in_LR, ⟨t_far, ht₀_far, hfar_s.2.1, hfar_s.2.2⟩, hp_bd⟩
          exact ⟨[.stay side t t₀, .cross side true t₀ T], ⟨rfl, hstay_val, ⟨rfl, hsink_val, rfl⟩⟩⟩
      · refine ⟨[.stay side t T], ⟨rfl, ?_, rfl⟩⟩
        have hnb : ∀ u, t ≤ u → u ≤ T → if side then R_bd - M ≤ (seq u).pos else (seq u).pos ≤ L_bd + M :=
          fun u hu1 hu2 => by by_contra hbad; exact hbreak ⟨u, hu1, hu2, by
            cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at hbad ⊢ <;> omega⟩
        cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at h_start_side hnb ⊢ <;>
          exact ⟨ht, le_rfl, h_start_side, Or.inl rfl, hnb⟩
private theorem segValid_tight_T {Q : Type} {seq : ℕ → OCNCfg Q} {L_bd R_bd M T T' : ℕ} :
    ∀ {s : Seg}, SegValid seq L_bd R_bd M T s → s.isSink = false → (s.t₁ < T ∨ s.t₁ = T') → s.t₁ ≤ T' →
      SegValid seq L_bd R_bd M T' s
  | .stay side _ _, hv, _, hlt, hb => by
      cases side <;> dsimp [SegValid] at hv ⊢ <;> dsimp [Seg.t₁] at hlt hb <;>
        exact ⟨hv.1, hb, hv.2.2.1,
          hv.2.2.2.1.elim (fun h => hlt.elim (fun h' => absurd (h ▸ h') (Nat.lt_irrefl _)) Or.inl) Or.inr, hv.2.2.2.2⟩
  | .cross dir sink _ _, hv, hs, _, hb => by
      cases dir <;> cases sink <;> dsimp [Seg.isSink] at hs <;>
        first | exact absurd hs (by decide) | exact ⟨hv.1, hb, hv.2.2⟩
private theorem segChain_t₀_le_t₁ {Q : Type} {seq : ℕ → OCNCfg Q} {L_bd R_bd M T : ℕ}
    {s : Seg} (hv : SegValid seq L_bd R_bd M T s) : s.t₀ ≤ s.t₁ := by
  cases s with | stay side _ _ => cases side <;> exact hv.1 | cross dir sink _ _ =>
    cases dir <;> cases sink <;> dsimp [SegValid] at hv <;> dsimp [Seg.t₀, Seg.t₁] <;> omega
private theorem segChain_t₀_le_end {Q : Type} {seq : ℕ → OCNCfg Q} {L_bd R_bd M T : ℕ} :
    ∀ {t₀ t₁ : ℕ} {xs : List Seg}, SegChain seq L_bd R_bd M T t₀ t₁ xs → t₀ ≤ t₁
  | _, _, [], h => by cases h; exact le_rfl
  | _, _, _ :: _, ⟨h0, hv, hrest⟩ => by have := segChain_t₀_le_t₁ hv; have := segChain_t₀_le_end hrest; omega
private theorem segChain_tight_T {Q : Type} {seq : ℕ → OCNCfg Q} {L_bd R_bd M T T' : ℕ} (hTT' : T' ≤ T) :
    ∀ {t₀ : ℕ} {xs : List Seg}, (∀ s ∈ xs, s.isSink = false) → SegChain seq L_bd R_bd M T t₀ T' xs →
      SegChain seq L_bd R_bd M T' t₀ T' xs
  | _, [], _, h => h
  | _, s :: _, hns, ⟨h0, hv, hrest⟩ => by
      have hle_end := segChain_t₀_le_end hrest
      exact ⟨h0, segValid_tight_T hv (hns s (by simp)) (by omega) hle_end,
        segChain_tight_T hTT' (fun x hx => hns x (by simp [hx])) hrest⟩
private theorem segChain_no_sink_before_strict {Q : Type} {seq : ℕ → OCNCfg Q}
    {L_bd R_bd M T t₀ t₁ : ℕ} {xs : List Seg} (hch : SegChain seq L_bd R_bd M T t₀ t₁ xs) (ht1 : t₁ < T) :
    ∀ s ∈ xs, s.isSink = false := by
  induction xs generalizing t₀ with | nil => intro _ hs; cases hs | cons s rest ih =>
    rcases hch with ⟨_, hv, hrest⟩; intro x hx; have hle := segChain_t₀_le_end hrest
    rcases List.mem_cons.mp hx with rfl | hmem
    · cases x with | stay => rfl | cross dir sink _ _ =>
        cases sink with | false => rfl | true =>
          have hle' : (Seg.cross dir true _ _).t₁ ≤ t₁ := hle
          cases dir <;> dsimp [SegValid] at hv <;> dsimp [Seg.t₁] at hle' <;> omega
    · exact ih hrest x hmem
private theorem segChain_split_at_nth_LR {Q : Type} {seq : ℕ → OCNCfg Q} {L_bd R_bd M T : ℕ} :
    ∀ {t₀ t_end : ℕ} {xs : List Seg} (k : ℕ), SegChain seq L_bd R_bd M T t₀ t_end xs → k < xs.countP Seg.isFullLR →
      ∃ (xs₁ xs₂ : List Seg) (s : Seg), xs = xs₁ ++ s :: xs₂ ∧ s.isFullLR = true ∧ xs₁.countP Seg.isFullLR = k ∧
        SegChain seq L_bd R_bd M T t₀ s.t₀ xs₁ ∧ SegChain seq L_bd R_bd M T s.t₀ t_end (s :: xs₂)
  | _, _, [], _, _, hk => by simp at hk
  | t₀, _, s :: rest, k, ⟨h0, hv, hrest⟩, hk => by
      by_cases hslr : s.isFullLR = true
      · rw [List.countP_cons_of_pos (by simp [hslr])] at hk
        cases k with
        | zero =>
            exact ⟨[], rest, s, rfl, hslr, by simp, show SegChain seq L_bd R_bd M T t₀ s.t₀ [] from h0.symm,
              ⟨rfl, hv, hrest⟩⟩
        | succ k' =>
            obtain ⟨xs₁, xs₂, s', heq, hlr', hcnt, hch1, hch2⟩ := segChain_split_at_nth_LR k' hrest (by omega)
            exact ⟨s :: xs₁, xs₂, s', by rw [heq]; rfl, hlr', by simp [hslr, hcnt], ⟨h0, hv, hch1⟩, hch2⟩
      · rw [List.countP_cons_of_neg (by simpa using hslr)] at hk
        obtain ⟨xs₁, xs₂, s', heq, hlr', hcnt, hch1, hch2⟩ := segChain_split_at_nth_LR k hrest hk
        exact ⟨s :: xs₁, xs₂, s', by rw [heq]; rfl, hlr', by simp [hslr, hcnt], ⟨h0, hv, hch1⟩, hch2⟩
private theorem segChain_has_fullCross_t₀_lt_end {Q : Type} {seq : ℕ → OCNCfg Q} {L_bd R_bd M T : ℕ} :
    ∀ {t₀ t₁ : ℕ} {xs : List Seg}, SegChain seq L_bd R_bd M T t₀ t₁ xs → 0 < xs.countP Seg.isFullCross → t₀ < t₁
  | _, _, [], _, hc => by simp at hc
  | _, _, s :: rest, ⟨h0, hv, hrest⟩, hc => by
      have h1 := segChain_t₀_le_t₁ hv; have h2 := segChain_t₀_le_end hrest; by_cases hs : s.isFullCross = true
      · cases s with | stay => cases hs | cross dir sink _ _ =>
          cases sink with | true => cases hs | false =>
            cases dir <;> dsimp [SegValid] at hv <;> dsimp [Seg.t₀, Seg.t₁] at * <;> omega
      · have hlt := segChain_has_fullCross_t₀_lt_end hrest (by simp only [List.countP_cons, hs] at hc; exact hc); omega
private theorem segValid_widen_T {Q : Type} {seq : ℕ → OCNCfg Q} {L_bd R_bd M T T' : ℕ} : ∀ {s : Seg},
    SegValid seq L_bd R_bd M T s → s.isSink = false → (s.isCross = false → s.t₁ < T) → T ≤ T' →
      SegValid seq L_bd R_bd M T' s
  | .stay side _ _, hv, _, hlt, hb => by
      have hlt' : _ < T := hlt rfl
      cases side <;> dsimp [SegValid] at hv ⊢ <;>
        exact ⟨hv.1, by omega, hv.2.2.1,
          hv.2.2.2.1.elim (fun h => absurd (h ▸ hlt') (Nat.lt_irrefl _)) Or.inr, hv.2.2.2.2⟩
  | .cross dir sink _ _, hv, hs, _, hb => by
      cases dir <;> cases sink <;> dsimp [Seg.isSink] at hs <;>
        first | exact absurd hs (by decide) | exact ⟨hv.1, Nat.le_trans hv.2.1 hb, hv.2.2⟩
private theorem segChain_widen_T {Q : Type} {seq : ℕ → OCNCfg Q} {L_bd R_bd M T T' : ℕ} (hTT' : T ≤ T') :
    ∀ {t₀ t_end : ℕ} {xs : List Seg}, (∀ s ∈ xs, s.isSink = false) → (∀ s ∈ xs, s.isCross = false → s.t₁ < T) →
      SegChain seq L_bd R_bd M T t₀ t_end xs → SegChain seq L_bd R_bd M T' t₀ t_end xs
  | _, _, [], _, _, h => h
  | _, _, s :: _, hns, hlt, ⟨h0, hv, hrest⟩ => ⟨h0, segValid_widen_T hv (hns s (by simp)) (hlt s (by simp)) hTT',
        segChain_widen_T hTT' (fun x hx => hns x (by simp [hx])) (fun x hx => hlt x (by simp [hx])) hrest⟩
private theorem segChain_split_last_fullCross {Q : Type} {seq : ℕ → OCNCfg Q} {L_bd R_bd M T : ℕ} :
    ∀ {t₀ : ℕ} {xs : List Seg}, SegChain seq L_bd R_bd M T t₀ T xs → ∃ (t_last : ℕ) (xs_pref : List Seg),
        SegChain seq L_bd R_bd M t_last t₀ t_last xs_pref ∧
        xs_pref.countP Seg.isFullCross = xs.countP Seg.isFullCross ∧
        xs_pref.countP Seg.isCross = xs.countP Seg.isFullCross ∧
        (t_last = t₀ ∨ ∃ a b d, Seg.cross d false a b ∈ xs_pref ∧ t_last = b) ∧
        (∀ s ∈ xs_pref, s.isCross = false → s.t₁ < t_last) ∧ t_last ≤ T
  | t₀, [], h => by
      subst h; exact ⟨t₀, [], rfl, by simp, by simp, Or.inl rfl, (fun _ h => nomatch h), le_rfl⟩
  | t₀, s :: rest, ⟨h0, hv, hrest⟩ => by
      have hfc_le : ∀ ys : List Seg, ys.countP Seg.isFullCross ≤ ys.countP Seg.isCross := fun ys =>
        List.countP_mono_left fun x _ => by cases x <;> simp [Seg.isFullCross, Seg.isCross]
      by_cases hrc : rest.countP Seg.isFullCross = 0
      · by_cases hsfc : s.isFullCross = true
        · cases s with | stay => cases hsfc | cross dir sink a b =>
            cases sink with | true => cases hsfc | false =>
            exact ⟨b, [.cross dir false a b], ⟨h0, by cases dir <;> exact ⟨hv.1, le_rfl, hv.2.2⟩, rfl⟩,
              by simp only [List.countP_cons, List.countP_nil, hrc],
              by simp only [List.countP_cons, List.countP_nil, Seg.isCross, Seg.isFullCross, hrc],
              Or.inr ⟨a, b, dir, by simp, rfl⟩,
              (fun y hy hnc => by rcases List.mem_cons.mp hy with rfl | hm; simp [Seg.isCross] at hnc; cases hm),
              by cases dir <;> exact hv.2.1⟩
        · have hsf : s.isFullCross = false := by cases h : s.isFullCross <;> simp_all
          exact ⟨t₀, [], rfl, by simp [hsf, hrc], by simp [hsf, hrc], Or.inl rfl,
            (fun _ hm => nomatch hm), segChain_t₀_le_end (xs := s :: rest) ⟨h0, hv, hrest⟩⟩
      · obtain ⟨t_last, xs_p, hch_p, hfc_p, hc_p, hlast_p, hlt_p, hle_p⟩ := segChain_split_last_fullCross hrest
        have ht1_le := segChain_t₀_le_end hch_p
        have hs_lt_last := segChain_has_fullCross_t₀_lt_end hch_p (by omega : 0 < xs_p.countP Seg.isFullCross)
        have hs_ns : s.isSink = false := by
          cases s with | stay => rfl | cross dir sink a b =>
            cases sink with | false => rfl | true =>
              have hbt : b = T := by cases dir <;> exact hv.2.1
              rw [hbt] at hrest; have := segChain_eq_T_no_cross hrest; have := hfc_le rest; omega
        have hlt_or : s.t₁ < T ∨ s.t₁ = t_last := by
          rcases hlast_p with htl | ⟨_, _, _, _, _⟩
          · subst htl; have := segChain_eq_T_no_cross hch_p; have := hfc_le xs_p; omega
          · by_cases hstT : s.t₁ = T
            · rw [hstT] at hrest; have := segChain_eq_T_no_cross hrest; have := hfc_le rest; omega
            · exact Or.inl (by have := segChain_t₀_le_end hrest; omega)
        refine ⟨t_last, s :: xs_p, ⟨h0, segValid_tight_T hv hs_ns hlt_or ht1_le, hch_p⟩,
          by simp [List.countP_cons, hfc_p], ?_, ?_, ?_, hle_p⟩
        · have hsc : s.isCross = s.isFullCross := by
            cases s with | stay => rfl | cross dir sink _ _ =>
              cases sink <;> simp_all [Seg.isCross, Seg.isFullCross, Seg.isSink]
          simp [List.countP_cons, hsc, hc_p]
        · rcases hlast_p with htl | ⟨a', b', dir', hmem', hb_eq⟩
          · exfalso; subst htl; have := segChain_eq_T_no_cross hch_p; have := hfc_le xs_p; omega
          · exact Or.inr ⟨a', b', dir', List.mem_cons_of_mem s hmem', hb_eq⟩
        · intro y hy hnc; rcases List.mem_cons.mp hy with rfl | hm; exact hs_lt_last; exact hlt_p y hm hnc
private theorem segChain_prefix_take {Q : Type} {seq : ℕ → OCNCfg Q} {L_bd R_bd M T : ℕ} :
    ∀ {t₀ : ℕ} {xs : List Seg} (m : ℕ), m ≤ xs.length → SegChain seq L_bd R_bd M T t₀ T xs →
      ∃ t_m : ℕ, t₀ ≤ t_m ∧ t_m ≤ T ∧ SegChain seq L_bd R_bd M T t₀ t_m (xs.take m)
  | t₀, _, 0, _, hch => ⟨t₀, le_rfl, segChain_t₀_le_end hch, by simp; exact rfl⟩
  | t₀, [], m + 1, hm, _ => by simp at hm
  | t₀, s :: rest, m + 1, hm, ⟨h0, hv, hrest⟩ => by
      obtain ⟨t_m, hle1, hle2, hch_m⟩ := segChain_prefix_take m (by simp at hm; omega) hrest
      have hst1 := segChain_t₀_le_t₁ hv
      exact ⟨t_m, by omega, hle2, by simp [List.take_succ_cons]; exact ⟨h0, hv, hch_m⟩⟩
private noncomputable def visitFirst {Q : Type} (seq : ℕ → OCNCfg Q) (t₀ t₁ p : ℕ) : Option Q := by
  classical exact if h : ∃ t, t₀ < t ∧ t ≤ t₁ ∧ (seq t).pos = p then some (seq (Nat.find h)).q else none
private theorem visitFirst_some_spec {Q : Type} {seq : ℕ → OCNCfg Q} {t₀ t₁ p : ℕ} {q : Q}
    (h : visitFirst seq t₀ t₁ p = some q) :
    ∃ t, t₀ < t ∧ t ≤ t₁ ∧ (seq t).pos = p ∧ (seq t).q = q ∧ (∀ u, t₀ < u → u < t → (seq u).pos ≠ p) := by
  classical unfold visitFirst at h; split_ifs at h with hex; cases h; have ht := Nat.find_spec hex
  exact ⟨Nat.find hex, ht.1, ht.2.1, ht.2.2, rfl, fun u hu1 hu2 hpu => Nat.find_min hex hu2 ⟨hu1, by omega, hpu⟩⟩
private theorem visitFirst_none_spec {Q : Type} {seq : ℕ → OCNCfg Q} {t₀ t₁ p : ℕ}
    (h : visitFirst seq t₀ t₁ p = none) : ∀ t, t₀ < t → t ≤ t₁ → (seq t).pos ≠ p := by
  classical intro t ht1 ht2 hpt; unfold visitFirst at h
  have hex : ∃ u, t₀ < u ∧ u ≤ t₁ ∧ (seq u).pos = p := ⟨t, ht1, ht2, hpt⟩; simp [hex] at h
private theorem cross_visitFirst_isSome {Q : Type} {seq : ℕ → OCNCfg Q} {L_bd R_bd M T a b p : ℕ} {dir : Bool}
    (hstep : ∀ t < T, (seq (t + 1)).pos = (seq t).pos + 1 ∨ (seq t).pos = (seq (t + 1)).pos + 1)
    (hv : SegValid seq L_bd R_bd M T (.cross dir false a b)) (hpL : L_bd < p) (hpR : p < R_bd) :
    (visitFirst seq a b p).isSome = true := by
  classical
  unfold visitFirst
  have h_ex : ∃ t, a < t ∧ t ≤ b ∧ (seq t).pos = p := by
    cases dir with
    | false =>
        dsimp [SegValid] at hv
        obtain ⟨t, ht1, ht2, hpt⟩ := exists_eq_of_step_adj (fun x => (seq x).pos) a b (by omega)
          (fun x _ hx2 => hstep x (by omega)) p (by omega) (by omega)
        exact ⟨t, by rcases eq_or_lt_of_le ht1 with rfl | hlt; omega; exact hlt, ht2, hpt⟩
    | true =>
        dsimp [SegValid] at hv
        obtain ⟨t, ht1, ht2, hpt⟩ := exists_eq_of_step_adj (fun x => R_bd - (seq x).pos) a b (by omega)
          (fun x _ hx2 => by
            have ha := hstep x (by omega)
            have hle1 : (seq x).pos ≤ R_bd := by
              rcases eq_or_lt_of_le (by omega : a ≤ x) with rfl | hlt; omega
              exact Nat.le_of_lt (hv.2.2.2.2.2.1 x hlt hx2).2
            have hle2 : (seq (x + 1)).pos ≤ R_bd := by
              rcases eq_or_lt_of_le (by omega : x + 1 ≤ b) with heq | hlt; rw [heq]; omega
              exact Nat.le_of_lt (hv.2.2.2.2.2.1 (x + 1) (by omega) hlt).2
            omega) (R_bd - p) (by omega) (by omega)
        have hgt : a < t := by rcases eq_or_lt_of_le ht1 with rfl | hlt; omega; exact hlt
        have hle_R : (seq t).pos ≤ R_bd := by
          cases eq_or_lt_of_le ht2 with | inl heq => rw [heq]; omega | inr hlt =>
            exact Nat.le_of_lt (hv.2.2.2.2.2.1 t hgt hlt).2
        exact ⟨t, hgt, ht2, by omega⟩
  simp [h_ex]
private noncomputable def crossTime {Q : Type} (seq : ℕ → OCNCfg Q) (a b p : ℕ) : ℕ := by
  classical exact if h : ∃ t, a < t ∧ t ≤ b ∧ (seq t).pos = p then Nat.find h else a
private theorem crossTime_spec {Q : Type} {seq : ℕ → OCNCfg Q} {a b p : ℕ}
    (h : (visitFirst seq a b p).isSome = true) : a < crossTime seq a b p ∧ crossTime seq a b p ≤ b ∧
    (seq (crossTime seq a b p)).pos = p ∧ visitFirst seq a b p = some (seq (crossTime seq a b p)).q ∧
    (∀ u, a < u → u < crossTime seq a b p → (seq u).pos ≠ p) := by
  classical obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h; unfold visitFirst at hq
  split_ifs at hq with hex; cases hq; unfold crossTime; simp only [hex, ↓reduceDIte]; have hf := Nat.find_spec hex
  exact ⟨hf.1, hf.2.1, hf.2.2, by unfold visitFirst; simp [hex],
    fun u hu1 hu2 hpu => Nat.find_min hex hu2 ⟨hu1, by omega, hpu⟩⟩
private noncomputable def segDelta {Q : Type} (seq : ℕ → OCNCfg Q) (p₁ p₂ : ℕ) : Seg → ℤ
  | .stay _ _ _ => 0
  | .cross dir _ a b => if (visitFirst seq a b p₁).isSome then
        let f₁ := crossTime seq a b p₁; let f₂ := crossTime seq a b p₂
        if dir then ((seq f₁).cnt : ℤ) - ((seq f₂).cnt : ℤ) else ((seq f₂).cnt : ℤ) - ((seq f₁).cnt : ℤ)
      else 0
private theorem intStep_transfer_gen {Q α : Type} {A : TwoWayOCN Q α}
    (x y : List α) (a : α) (K K' : ℕ) (c₁ c₂ : OCNCfg Q)
    (hstep : A.Step (fullTape (x ++ List.replicate K a ++ y)) c₁ c₂) (p₁' p₂' : ℕ)
    (hl' : p₁' < (fullTape (x ++ List.replicate K' a ++ y)).length)
    (hsym : (fullTape (x ++ List.replicate K' a ++ y))[p₁']'hl' =
      (fullTape (x ++ List.replicate K a ++ y))[c₁.pos]'(TwoWayOCN.step_src_pos_lt hstep))
    (hadj' : (p₂' : ℤ) - (p₁' : ℤ) = (c₂.pos : ℤ) - (c₁.pos : ℤ)) (hp_lo : c₂.pos < c₁.pos → 0 < p₁')
    (hp_hi : c₁.pos < c₂.pos → p₁' + 1 < (fullTape (x ++ List.replicate K' a ++ y)).length) (δ_c : ℤ) :
    IntStep A (fullTape (x ++ List.replicate K' a ++ y))
      (c₁.q, (c₁.cnt : ℤ) + δ_c, p₁') (c₂.q, (c₂.cnt : ℤ) + δ_c, p₂') := by
  rcases hstep with ⟨hq, hp, e, d, htr, he, hmv⟩
  have hmv' : movePos (fullTape (x ++ List.replicate K' a ++ y)).length p₁' d = some p₂' := by
    cases d with
    | L =>
        have hp0 : 0 < c₁.pos := by cases hz : c₁.pos with | zero => simp [hz, movePos] at hmv | succ => omega
        rw [movePos_L_of_pos hp0 (by omega), Option.some.injEq] at hmv; have hp1' : 0 < p₁' := hp_lo (by omega)
        rw [movePos_L_of_pos hp1' (by omega), show p₁' - 1 = p₂' by omega]
    | R =>
        have hlt1 : c₁.pos + 1 < (fullTape (x ++ List.replicate K a ++ y)).length := by
          by_cases h : c₁.pos + 1 < (fullTape (x ++ List.replicate K a ++ y)).length; exact h
          simp only [movePos, h, ↓reduceIte] at hmv; cases hmv
        rw [movePos_R_of_lt hlt1, Option.some.injEq] at hmv
        rw [movePos_R_of_lt (hp_hi (by omega)), show p₁' + 1 = p₂' by omega]
  exact ⟨hq, hl', e, d, by rw [hsym]; exact htr, by dsimp only; omega, hmv'⟩
private theorem intReachN_range_transfer_gen {Q α : Type} {A : TwoWayOCN Q α} (x y : List α) (a : α) (K K' : ℕ)
    (seq : ℕ → OCNCfg Q) (t_a t_b : ℕ) (hab : t_a ≤ t_b) (hstep : ∀ t, t_a ≤ t → t < t_b →
      A.Step (fullTape (x ++ List.replicate K a ++ y)) (seq t) (seq (t + 1)))
    (p_fn : ℕ → ℕ) (hl : ∀ t, t_a ≤ t → t < t_b → p_fn t < (fullTape (x ++ List.replicate K' a ++ y)).length)
    (hsym : ∀ t ht1 ht2, (fullTape (x ++ List.replicate K' a ++ y))[p_fn t]'(hl t ht1 ht2) =
      (fullTape (x ++ List.replicate K a ++ y))[(seq t).pos]'(TwoWayOCN.step_src_pos_lt (hstep t ht1 ht2)))
    (hadj : ∀ t, t_a ≤ t → t < t_b →
      ((p_fn (t + 1) : ℤ) - (p_fn t : ℤ) = ((seq (t + 1)).pos : ℤ) - ((seq t).pos : ℤ)) ∧
      ((seq (t + 1)).pos < (seq t).pos → 0 < p_fn t) ∧
      ((seq t).pos < (seq (t + 1)).pos → p_fn t + 1 < (fullTape (x ++ List.replicate K' a ++ y)).length))
    (δ_c : ℤ) : IntReachN A (fullTape (x ++ List.replicate K' a ++ y)) (t_b - t_a)
      ((seq t_a).q, ((seq t_a).cnt : ℤ) + δ_c, p_fn t_a)
      ((seq t_b).q, ((seq t_b).cnt : ℤ) + δ_c, p_fn t_b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab; rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => exact IntReachN.refl _
  | succ d ih =>
      have ha := hadj (t_a + d) (by omega) (by omega)
      simpa [Nat.add_assoc] using IntReachN.snoc
        (ih (fun t h1 h2 => hstep t h1 (by omega)) (fun t h1 h2 => hl t h1 (by omega))
          (fun t h1 h2 => hsym t h1 (by omega)) (fun t h1 h2 => hadj t h1 (by omega)))
        (intStep_transfer_gen x y a K K' _ _ (hstep (t_a + d) (by omega) (by omega)) _ _
          (hl (t_a + d) (by omega) (by omega)) (hsym (t_a + d) (by omega) (by omega)) ha.1 ha.2.1 ha.2.2 δ_c)
private theorem intReachN_range_transfer_inner {Q α : Type} {A : TwoWayOCN Q α} (x y : List α) (a : α) (K K' : ℕ)
    (seq : ℕ → OCNCfg Q) (t_a t_b : ℕ) (hab : t_a ≤ t_b) (hstep : ∀ t, t_a ≤ t → t < t_b →
      A.Step (fullTape (x ++ List.replicate K a ++ y)) (seq t) (seq (t + 1)))
    (s : ℤ) (horig : ∀ t, t_a ≤ t → t ≤ t_b → x.length < (seq t).pos ∧ (seq t).pos < x.length + K + 1)
    (hnew : ∀ t, t_a ≤ t → t ≤ t_b → 0 ≤ ((seq t).pos : ℤ) + s ∧ x.length < (((seq t).pos : ℤ) + s).toNat ∧
      (((seq t).pos : ℤ) + s).toNat < x.length + K' + 1)
    (δ_c : ℤ) : IntReachN A (fullTape (x ++ List.replicate K' a ++ y)) (t_b - t_a)
      ((seq t_a).q, ((seq t_a).cnt : ℤ) + δ_c, (((seq t_a).pos : ℤ) + s).toNat)
      ((seq t_b).q, ((seq t_b).cnt : ℤ) + δ_c, (((seq t_b).pos : ℤ) + s).toNat) :=
  have h1 := innerTape_length x y a K; have h2 := innerTape_length x y a K'
  intReachN_range_transfer_gen x y a K K' seq t_a t_b hab hstep (fun t => (((seq t).pos : ℤ) + s).toNat)
    (fun t ht1 ht2 => by have := hnew t ht1 ht2.le; omega) (fun t ht1 ht2 => by
      have ho := horig t ht1 (by omega); have hn := hnew t ht1 (by omega)
      rw [innerTape_getElem_mid x y a K' _ hn.2.1 hn.2.2 _, innerTape_getElem_mid x y a K _ ho.1 ho.2 _])
    (fun t ht1 ht2 => by
      have ha := TwoWayOCN.step_pos_adj (hstep t ht1 ht2)
      have hn1 := hnew t ht1 (by omega); have hn2 := hnew (t + 1) (by omega) (by omega)
      exact ⟨by omega, fun _ => by omega, fun _ => by omega⟩) δ_c
private theorem intReachN_range_transfer_side {Q α : Type} {A : TwoWayOCN Q α}
    (x y : List α) (a : α) (K K' : ℕ) (_hKpos : 0 < K') (seq : ℕ → OCNCfg Q) (t_a t_b : ℕ) (hab : t_a ≤ t_b)
    (hstep : ∀ t, t_a ≤ t → t < t_b → A.Step (fullTape (x ++ List.replicate K a ++ y)) (seq t) (seq (t + 1)))
    (onRight : Bool) (δ_tape : ℤ) (hδ : δ_tape = (K' : ℤ) - (K : ℤ))
    (hbd : ∀ t, t_a ≤ t → t ≤ t_b → if onRight then
        x.length < (seq t).pos ∧ 0 ≤ ((seq t).pos : ℤ) + δ_tape ∧ x.length < (((seq t).pos : ℤ) + δ_tape).toNat
      else (seq t).pos < x.length + K' + 1 ∧ (seq t).pos < x.length + K + 1)
    (δ_c : ℤ) : IntReachN A (fullTape (x ++ List.replicate K' a ++ y)) (t_b - t_a)
      ((seq t_a).q, ((seq t_a).cnt : ℤ) + δ_c,
        if onRight then (((seq t_a).pos : ℤ) + δ_tape).toNat else (seq t_a).pos)
      ((seq t_b).q, ((seq t_b).cnt : ℤ) + δ_c,
        if onRight then (((seq t_b).pos : ℤ) + δ_tape).toNat else (seq t_b).pos) := by
  have h1 := innerTape_length x y a K; have h2 := innerTape_length x y a K'
  refine intReachN_range_transfer_gen x y a K K' seq t_a t_b hab hstep
    (fun t => if onRight then (((seq t).pos : ℤ) + δ_tape).toNat else (seq t).pos)
    (fun t ht1 ht2 => by
      have hp := TwoWayOCN.step_src_pos_lt (hstep t ht1 (by omega)); have hb := hbd t ht1 (by omega)
      cases onRight <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;> omega)
    (fun t ht1 ht2 => by
      have hp := TwoWayOCN.step_src_pos_lt (hstep t ht1 ht2); have hb := hbd t ht1 (by omega)
      cases onRight with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
          by_cases hxl : (seq t).pos ≤ x.length
          · exact (innerTape_getElem_left x y y a K K' (seq t).pos hxl hp _).symm
          · rw [innerTape_getElem_mid x y a K' _ (by omega) hb.1 _,
              innerTape_getElem_mid x y a K _ (by omega) hb.2 hp]
      | true =>
          simp only [↓reduceIte] at hb ⊢
          by_cases hrbd : x.length + K + 1 ≤ (seq t).pos
          · have hp_eq : (seq t).pos - K + K' = (((seq t).pos : ℤ) + δ_tape).toNat := by omega
            have h' : (seq t).pos - K + K' < (fullTape (x ++ List.replicate K' a ++ y)).length := by omega
            simpa [hp_eq] using (innerTape_getElem_right x y a K K' (seq t).pos hrbd hp h').symm
          · have hrbd' : (((seq t).pos : ℤ) + δ_tape).toNat < x.length + K' + 1 := by omega
            rw [innerTape_getElem_mid x y a K' _ hb.2.2 hrbd' _,
              innerTape_getElem_mid x y a K _ hb.1 (by omega) hp])
    (fun t ht1 ht2 => by
      have ha := TwoWayOCN.step_pos_adj (hstep t ht1 ht2)
      have hb1 := hbd t ht1 (by omega); have hb2 := hbd (t + 1) (by omega) (by omega)
      cases onRight with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hb1 hb2 ⊢; exact ⟨trivial, fun _ => by omega, fun _ => by omega⟩
      | true =>
          simp only [↓reduceIte] at hb1 hb2 ⊢; have hp := TwoWayOCN.step_src_pos_lt (hstep t ht1 ht2)
          refine ⟨by omega, fun _ => by omega, fun hlt_step => ?_⟩
          rcases hstep t ht1 ht2 with ⟨_, _, _, d, _, _, hmv⟩
          cases d with
          | L =>
              have hp0 : 0 < (seq t).pos := by
                cases hz : (seq t).pos with | zero => simp [hz, movePos] at hmv | succ => omega
              rw [movePos_L_of_pos hp0 (by omega), Option.some.injEq] at hmv; omega
          | R => simp only [movePos] at hmv; split_ifs at hmv with h; omega) δ_c
private theorem iterCycle_inner_copies {Q α : Type} {A : TwoWayOCN Q α} (x y : List α) (a : α) (K K' : ℕ)
    (seq : ℕ → OCNCfg Q) (f_start f_end : ℕ) (hfe : f_start ≤ f_end) (hstep : ∀ t, f_start ≤ t → t < f_end →
      A.Step (fullTape (x ++ List.replicate K a ++ y)) (seq t) (seq (t + 1)))
    (hq : (seq f_start).q = (seq f_end).q) (q0 : Q) (hq0 : (seq f_start).q = q0) (p₀ : ℕ) (Δ : ℕ) (dir : Bool)
    (hs_start : (seq f_start).pos = if dir then p₀ + Δ else p₀)
    (hs_end : (seq f_end).pos = if dir then p₀ else p₀ + Δ)
    (horig : ∀ t, f_start ≤ t → t ≤ f_end → x.length < (seq t).pos ∧ (seq t).pos < x.length + K + 1) (B : ℕ)
    (hnew : ∀ (j : ℕ), j ≤ B → ∀ t, f_start ≤ t → t ≤ f_end → 0 ≤ ((seq t).pos : ℤ) + (j : ℤ) * (Δ : ℤ) ∧
      x.length < (((seq t).pos : ℤ) + (j : ℤ) * (Δ : ℤ)).toNat ∧
      (((seq t).pos : ℤ) + (j : ℤ) * (Δ : ℤ)).toNat < x.length + K' + 1) :
    ∀ (m : ℕ), m ≤ B + 1 → ∀ (c₀ : ℤ), let δ_cyc : ℤ := ((seq f_end).cnt : ℤ) - ((seq f_start).cnt : ℤ)
      IntReachN A (fullTape (x ++ List.replicate K' a ++ y)) (m * (f_end - f_start))
        (q0, c₀, if dir then p₀ + (B + 1) * Δ else p₀)
        (q0, c₀ + (m : ℤ) * δ_cyc, if dir then p₀ + (B + 1 - m) * Δ else p₀ + m * Δ)
  | 0, _, c₀ => by simp only [zero_mul, Nat.cast_zero, add_zero, Nat.sub_zero]; exact IntReachN.refl _
  | m + 1, hm, c₀ => by
      have ih := iterCycle_inner_copies x y a K K' seq f_start f_end hfe hstep hq q0 hq0 p₀ Δ dir
        hs_start hs_end horig B hnew m (by omega) c₀
      let j : ℕ := if dir then B - m else m; have hjB : j ≤ B := by cases dir <;> dsimp [j] <;> omega
      let δ_cyc : ℤ := ((seq f_end).cnt : ℤ) - ((seq f_start).cnt : ℤ); let c_mid : ℤ := c₀ + (m : ℤ) * δ_cyc
      have hseg := intReachN_range_transfer_inner x y a K K' seq f_start f_end hfe hstep
        ((j : ℤ) * (Δ : ℤ)) horig (hnew j hjB) (c_mid - (seq f_start).cnt)
      have h_toNat : ∀ (u v w : ℕ), ((u : ℤ) + (v : ℤ) * (w : ℤ)).toNat = u + v * w := fun u v w => by
        rw [show (u : ℤ) + (v : ℤ) * (w : ℤ) = ((u + v * w : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
      have h_start_eq : ((seq f_start).q, ((seq f_start).cnt : ℤ) + (c_mid - (seq f_start).cnt),
            (((seq f_start).pos : ℤ) + (j : ℤ) * (Δ : ℤ)).toNat) =
          (q0, c_mid, if dir then p₀ + (B + 1 - m) * Δ else p₀ + m * Δ) := by
        refine Prod.ext hq0 (Prod.ext (by ring) ?_); cases dir
        · simp only [j, hs_start, Bool.false_eq_true, ↓reduceIte, h_toNat]
        · simp only [j, hs_start, ↓reduceIte, h_toNat]; rw [show p₀ + Δ + (B - m) * Δ = p₀ + (1 + (B - m)) * Δ by ring,
            show 1 + (B - m) = B + 1 - m by omega]
      have h_end_eq : ((seq f_end).q, ((seq f_end).cnt : ℤ) + (c_mid - (seq f_start).cnt),
            (((seq f_end).pos : ℤ) + (j : ℤ) * (Δ : ℤ)).toNat) =
          (q0, c₀ + ((m + 1 : ℕ) : ℤ) * δ_cyc, if dir then p₀ + (B + 1 - (m + 1)) * Δ else p₀ + (m + 1) * Δ) := by
        refine Prod.ext (by rw [← hq, hq0]) (Prod.ext (by dsimp [c_mid, δ_cyc]; ring) ?_); cases dir
        · simp only [j, hs_end, Bool.false_eq_true, ↓reduceIte, h_toNat]; ring
        · simp only [j, hs_end, ↓reduceIte, h_toNat]; rw [show B - m = B + 1 - (m + 1) by omega]
      rw [h_start_eq, h_end_eq] at hseg; rw [Nat.succ_mul]; exact intReachN_trans ih hseg
private theorem segChain_end_le_T {Q : Type} {seq : ℕ → OCNCfg Q} {L_bd R_bd M T : ℕ} :
    ∀ {t₀ t₁ : ℕ} {xs : List Seg}, SegChain seq L_bd R_bd M T t₀ t₁ xs → t₀ ≤ T → t₁ ≤ T
  | t₀, t₁, [], h, ht => by cases h; exact ht
  | _, t₁, s :: rest, ⟨_, hv, hrest⟩, _ => segChain_end_le_T hrest (by
      cases s with
      | stay side _ _ => cases side <;> exact hv.2.1
      | cross dir sink _ _ => dsimp [Seg.t₁]; cases dir <;> cases sink <;> dsimp [SegValid] at hv <;> omega)
private theorem length_filter_eq_countP {α : Type} (p : α → Bool) : ∀ xs : List α, (xs.filter p).length = xs.countP p
  | [] => rfl | x :: xs => by cases h : p x <;> simp [h, length_filter_eq_countP]
private theorem pigeonhole_crossings {Q : Type} [Fintype Q] (L_bd R_bd : ℕ)
    (hk_bd : R_bd = L_bd + 2 * Fintype.card Q + (Fintype.card Q + 1) ^ (2 * (Fintype.card Q + 1)) + 2)
    (seq : ℕ → OCNCfg Q) (xs : List Seg) (hcnt : xs.countP Seg.isCross < 2 * (Fintype.card Q + 1)) :
    ∃ p₁ p₂ : ℕ, L_bd + Fintype.card Q + 1 ≤ p₁ ∧ p₁ < p₂ ∧ p₂ + Fintype.card Q + 1 ≤ R_bd ∧
      (∀ s ∈ xs, s.isCross = true → visitFirst seq s.t₀ s.t₁ p₁ = visitFirst seq s.t₀ s.t₁ p₂) := by
  classical
  let M := Fintype.card Q; let N := 2 * (M + 1); let cs := xs.filter Seg.isCross
  have hclen : cs.length < N := by rw [length_filter_eq_countP]; exact hcnt
  let fn : Fin ((M + 1) ^ N + 1) → (Fin N → Option Q) := fun p i => if hi : i.1 < cs.length then
      let s := cs[i.1]'hi; visitFirst seq s.t₀ s.t₁ (L_bd + M + 1 + p.1) else none
  have hcard : Fintype.card (Fin N → Option Q) < Fintype.card (Fin ((M + 1) ^ N + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option]; dsimp [M, N]; exact Nat.lt_succ_self _
  obtain ⟨j₁, j₂, hjne, hjeq⟩ := Fintype.exists_ne_map_eq_of_card_lt fn hcard
  obtain ⟨j_lo, j_hi, hjlt, hfeq⟩ : ∃ j_lo j_hi : Fin ((M + 1) ^ N + 1), j_lo < j_hi ∧ fn j_lo = fn j_hi :=
    (lt_or_gt_of_ne hjne).elim (fun h => ⟨j₁, j₂, h, hjeq⟩) (fun h => ⟨j₂, j₁, h, hjeq.symm⟩)
  have hM_eq : M = Fintype.card Q := rfl
  refine ⟨L_bd + M + 1 + j_lo.1, L_bd + M + 1 + j_hi.1, by omega, by omega, ?_, fun s hs hcs => ?_⟩
  · have hhi_le : j_hi.1 ≤ (M + 1) ^ (2 * (M + 1)) := Nat.le_of_lt_succ j_hi.2; rw [hk_bd, ← hM_eq]; omega
  · obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp (List.mem_filter.mpr ⟨hs, hcs⟩)
    have hfk := congrFun hfeq ⟨k, Nat.lt_trans hk_lt hclen⟩
    dsimp [fn, cs] at hfk; simp only [hk_lt, ↓reduceDIte, hk_eq] at hfk; exact hfk
private theorem firstVisit_bound {Q : Type} {seq : ℕ → OCNCfg Q} {t_a t_b p : ℕ}
    (hadj : ∀ t, t_a ≤ t → t < t_b → (seq (t + 1)).pos = (seq t).pos + 1 ∨ (seq t).pos = (seq (t + 1)).pos + 1)
    (hvis : (visitFirst seq t_a t_b p).isSome = true) :
    (∀ (up : Bool), (if up then (seq t_a).pos < p else p < (seq t_a).pos) →
      ∀ t, t_a ≤ t → t ≤ crossTime seq t_a t_b p → if up then (seq t).pos ≤ p else p ≤ (seq t).pos) := by
  intro up hstart t ht1 ht2; have hf := crossTime_spec hvis
  cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at hstart ⊢ <;> by_contra hbad
  · obtain ⟨u, hu1, hu2, hpu⟩ := exists_eq_of_step_adj_down (fun z => (seq z).pos) t_a t ht1
      (fun z hz1 hz2 => hadj z hz1 (by omega)) p (by omega) (by omega)
    exact hf.2.2.2.2 u ((eq_or_lt_of_le hu1).elim (fun h => by rw [← h] at hpu; omega) id)
      ((eq_or_lt_of_le hu2).elim (fun h => by rw [h] at hpu; omega) (fun h => lt_of_lt_of_le h ht2)) hpu
  · obtain ⟨u, hu1, hu2, hpu⟩ := exists_eq_of_step_adj (fun z => (seq z).pos) t_a t ht1
      (fun z hz1 hz2 => hadj z hz1 (by omega)) p (by omega) (by omega)
    exact hf.2.2.2.2 u ((eq_or_lt_of_le hu1).elim (fun h => by rw [← h] at hpu; omega) id)
      ((eq_or_lt_of_le hu2).elim (fun h => by rw [h] at hpu; omega) (fun h => lt_of_lt_of_le h ht2)) hpu
private theorem cross_bounds_of_isSome {Q : Type} {seq : ℕ → OCNCfg Q}
    {L_bd R_bd M T t_a t_b p₁ p₂ : ℕ} {dir sink : Bool}
    (hadj : ∀ t, t_a ≤ t → t < t_b → (seq (t + 1)).pos = (seq t).pos + 1 ∨ (seq t).pos = (seq (t + 1)).pos + 1)
    (hv : SegValid seq L_bd R_bd M T (.cross dir sink t_a t_b))
    (hp₁ : L_bd + M + 1 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ + M + 1 ≤ R_bd)
    (hm : visitFirst seq t_a t_b p₁ = visitFirst seq t_a t_b p₂) (hvis₁ : (visitFirst seq t_a t_b p₁).isSome = true) :
    let f₁ := crossTime seq t_a t_b p₁; let f₂ := crossTime seq t_a t_b p₂
    t_a < f₁ ∧ f₁ ≤ t_b ∧ (seq f₁).pos = p₁ ∧ t_a < f₂ ∧ f₂ ≤ t_b ∧ (seq f₂).pos = p₂ ∧ (seq f₁).q = (seq f₂).q ∧
    (if dir then f₂ < f₁ ∧ (∀ t, t_a ≤ t → t ≤ f₂ → p₂ ≤ (seq t).pos) ∧
      (∀ t, f₂ ≤ t → t ≤ f₁ → p₁ ≤ (seq t).pos ∧ (seq t).pos ≤ p₂ + (M - 1)) ∧
      (∀ t, f₁ ≤ t → t ≤ t_b → (seq t).pos ≤ p₁ + (M - 1))
    else f₁ < f₂ ∧ (∀ t, t_a ≤ t → t ≤ f₁ → (seq t).pos ≤ p₁) ∧
      (∀ t, f₁ ≤ t → t ≤ f₂ → p₁ ≤ (seq t).pos + (M - 1) ∧ (seq t).pos ≤ p₂) ∧
      (∀ t, f₂ ≤ t → t ≤ t_b → p₂ ≤ (seq t).pos + (M - 1))) := by
  have hvis₂ : (visitFirst seq t_a t_b p₂).isSome = true := by simpa [hm] using hvis₁
  have hf₁ := crossTime_spec hvis₁; have hf₂ := crossTime_spec hvis₂
  let f₁ := crossTime seq t_a t_b p₁; let f₂ := crossTime seq t_a t_b p₂
  have hq : (seq f₁).q = (seq f₂).q := by
    have h1 := hf₁.2.2.2.1; rw [hm, hf₂.2.2.2.1] at h1; exact (Option.some.inj h1).symm
  refine ⟨hf₁.1, hf₁.2.1, hf₁.2.2.1, hf₂.1, hf₂.2.1, hf₂.2.2.1, hq, ?_⟩
  have hm_bd : ∀ p x, L_bd < p → p < R_bd → t_a < x → (if sink then x ≤ t_b else x < t_b) →
      (seq x).pos = p → ∀ x', x ≤ x' → x' ≤ t_b →
        if dir then (seq x').pos ≤ p + (M - 1) else p ≤ (seq x').pos + (M - 1) := fun p x hpL hpR hx1 hx2 hpx x' => by
    cases dir <;> cases sink <;> dsimp [SegValid] at hv <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx2 ⊢ <;>
      exact hv.2.2.2.2.2.2 p x hpL hpR hx1 hx2 hpx x'
  have hf₁_lt : if sink then f₁ ≤ t_b else f₁ < t_b := by
    cases dir <;> cases sink <;> dsimp [SegValid] at hv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | exact hf₁.2.1 | (rcases eq_or_lt_of_le hf₁.2.1 with h | h; rw [h, hv.2.2.2.2.1] at hf₁; omega; exact h)
  have hf₂_lt : if sink then f₂ ≤ t_b else f₂ < t_b := by
    cases dir <;> cases sink <;> dsimp [SegValid] at hv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | exact hf₂.2.1 | (rcases eq_or_lt_of_le hf₂.2.1 with h | h; rw [h, hv.2.2.2.2.1] at hf₂; omega; exact h)
  cases dir with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hm_bd ⊢
      have hta_pos : (seq t_a).pos = L_bd := by cases sink <;> exact hv.2.2.1
      have hb₁ := firstVisit_bound hadj hvis₁ true (by simp only [↓reduceIte, hta_pos]; omega)
      have hb₂ := firstVisit_bound hadj hvis₂ true (by simp only [↓reduceIte, hta_pos]; omega)
      simp only [↓reduceIte] at hb₁ hb₂
      have hf12 : f₁ < f₂ := by by_contra hle; have := hb₁ f₂ (by omega) (by omega); rw [hf₂.2.2.1] at this; omega
      exact ⟨hf12, hb₁, fun t ht1 ht2 => ⟨hm_bd p₁ f₁ (by omega) (by omega) hf₁.1 hf₁_lt hf₁.2.2.1 t ht1 (by omega),
        hb₂ t (by omega) ht2⟩, fun t ht1 ht2 => hm_bd p₂ f₂ (by omega) (by omega) hf₂.1 hf₂_lt hf₂.2.2.1 t ht1 ht2⟩
  | true =>
      simp only [↓reduceIte] at hm_bd ⊢
      have hta_pos : (seq t_a).pos = R_bd := by cases sink <;> exact hv.2.2.1
      have hb₁ := firstVisit_bound hadj hvis₁ false (by simp only [Bool.false_eq_true, ↓reduceIte, hta_pos]; omega)
      have hb₂ := firstVisit_bound hadj hvis₂ false (by simp only [Bool.false_eq_true, ↓reduceIte, hta_pos]; omega)
      simp only [Bool.false_eq_true, ↓reduceIte] at hb₁ hb₂
      have hf21 : f₂ < f₁ := by by_contra hle; have := hb₂ f₁ (by omega) (by omega); rw [hf₁.2.2.1] at this; omega
      exact ⟨hf21, hb₂, fun t ht1 ht2 => ⟨hb₁ t (by omega) ht2,
        hm_bd p₂ f₂ (by omega) (by omega) hf₂.1 hf₂_lt hf₂.2.2.1 t ht1 (by omega)⟩,
        fun t ht1 ht2 => hm_bd p₁ f₁ (by omega) (by omega) hf₁.1 hf₁_lt hf₁.2.2.1 t ht1 ht2⟩
private theorem simOneCross {Q α : Type} [Fintype Q] {A : TwoWayOCN Q α} (x y : List α) (a : α) (K : ℕ)
    (seq : ℕ → OCNCfg Q) (T_max : ℕ)
    (hstep : ∀ t < T_max, A.Step (fullTape (x ++ List.replicate K a ++ y)) (seq t) (seq (t + 1)))
    (p₁ p₂ : ℕ) (hp₁ : x.length + Fintype.card Q + 1 ≤ p₁) (hp₁₂ : p₁ < p₂)
    (hp₂ : p₂ + Fintype.card Q + 1 ≤ x.length + K + 1) (isCut : Bool) (B K' : ℕ)
    (hK'_def : K' = if isCut then K - (p₂ - p₁) else K + B * (p₂ - p₁)) (hKpos : 0 < K')
    (hR'_big : p₁ + Fintype.card Q + 1 ≤ x.length + K' + 1) (dir sink : Bool) (t_a t_b : ℕ) (side₀ : Bool) (c_off : ℤ)
    (hv : SegValid seq x.length (x.length + K + 1) (Fintype.card Q) T_max (.cross dir sink t_a t_b))
    (hside : if side₀ then x.length + K + 1 ≤ (seq t_a).pos else (seq t_a).pos ≤ x.length)
    (hm : visitFirst seq t_a t_b p₁ = visitFirst seq t_a t_b p₂) :
    let M := Fintype.card Q; let L_bd := x.length; let R_bd := x.length + K + 1; let δ_tape : ℤ := (K' : ℤ) - (K : ℤ)
    ∃ (N : ℕ) (side_end : Bool), (t_a < t_b → 0 < N) ∧
      (t_b < T_max → if side_end then R_bd ≤ (seq t_b).pos else (seq t_b).pos ≤ L_bd) ∧
      (if sink then let p_end := if side_end then (((seq t_b).pos : ℤ) + δ_tape).toNat else (seq t_b).pos
        t_b = T_max ∧ L_bd < p_end ∧ p_end < x.length + K' + 1 ∧
        (side_end = true → 0 ≤ ((seq t_b).pos : ℤ) + δ_tape) ∧ L_bd < (seq t_b).pos ∧ (seq t_b).pos < R_bd
      else side_end = !dir ∧ (seq t_b).pos = (if !dir then R_bd else L_bd) ∧
        (if side_end then R_bd - M ≤ (seq t_b).pos else (seq t_b).pos ≤ L_bd + M)) ∧
      IntReachN A (fullTape (x ++ List.replicate K' a ++ y)) N
        ((seq t_a).q, ((seq t_a).cnt : ℤ) + c_off,
          if side₀ then (((seq t_a).pos : ℤ) + δ_tape).toNat else (seq t_a).pos)
        ((seq t_b).q, ((seq t_b).cnt : ℤ) + c_off + (if isCut then -segDelta seq p₁ p₂ (.cross dir sink t_a t_b)
             else (B : ℤ) * segDelta seq p₁ p₂ (.cross dir sink t_a t_b)),
          if side_end then (((seq t_b).pos : ℤ) + δ_tape).toNat else (seq t_b).pos) := by
  let M := Fintype.card Q; let L_bd := x.length; let R_bd := x.length + K + 1; let δ_tape : ℤ := (K' : ℤ) - (K : ℤ)
  have hK_lin : if isCut then K' = K - (p₂ - p₁) ∧ δ_tape = -((p₂ - p₁ : ℕ) : ℤ) else K ≤ K' ∧ 0 ≤ δ_tape := by
    cases isCut <;> simp only [Bool.false_eq_true, ↓reduceIte] at hK'_def ⊢ <;>
      [exact ⟨by rw [hK'_def]; exact Nat.le_add_right _ _, by dsimp [δ_tape]; rw [hK'_def]; omega⟩;
       exact ⟨hK'_def, by dsimp [δ_tape]; rw [hK'_def]; omega⟩]
  have hadj : ∀ t, t_a ≤ t → t < t_b → (seq (t + 1)).pos = (seq t).pos + 1 ∨
      (seq t).pos = (seq (t + 1)).pos + 1 := fun t _ ht2 => by
    have hbt : t_b ≤ T_max := by cases dir <;> cases sink <;> dsimp [SegValid] at hv <;> omega
    exact TwoWayOCN.step_pos_adj (hstep t (by omega))
  have hta : (seq t_a).pos = if dir then R_bd else L_bd := by
    cases dir <;> cases sink <;> dsimp [SegValid] at hv <;> exact hv.2.2.1
  have hside_eq : side₀ = dir := by
    cases side₀ <;> cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside hta <;> first | rfl | omega
  rcases hside_eq.symm with rfl
  have h_in_int : ∀ t, t_a < t → (if sink then t ≤ t_b else t < t_b) → L_bd < (seq t).pos ∧ (seq t).pos < R_bd := by
    intro t ht1 ht2; cases dir <;> cases sink <;> dsimp [SegValid] at hv <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at ht2 <;>
      first | exact hv.2.2.2.2.2.1 t ht1 ht2 | exact hv.2.2.2.2.1 t ht1 ht2
  have htb_pos : sink = false → (seq t_b).pos = if !dir then R_bd else L_bd := fun h => by
    subst h; cases dir <;> exact hv.2.2.2.2.1
  have htb_T : sink = true → t_b = T_max := fun h => by subst h; cases dir <;> exact hv.2.1
  have hta_lt_tb : t_a < t_b := by cases dir <;> cases sink <;> dsimp [SegValid] at hv <;> omega
  by_cases hvis : (visitFirst seq t_a t_b p₁).isSome = true
  · have hcb := cross_bounds_of_isSome hadj hv hp₁ hp₁₂ hp₂ hm hvis
    let f₁ := crossTime seq t_a t_b p₁; let f₂ := crossTime seq t_a t_b p₂
    rcases hcb with ⟨hf₁1, hf₁2, hf₁_pos, hf₂1, hf₂2, hf₂_pos, hq_eq, hdir⟩
    have hsd : segDelta seq p₁ p₂ (.cross dir sink t_a t_b) = if dir then ((seq f₁).cnt : ℤ) - ((seq f₂).cnt : ℤ)
        else ((seq f₂).cnt : ℤ) - ((seq f₁).cnt : ℤ) := by cases dir <;> simp [segDelta, hvis] <;> rfl
    let f_in := if dir then f₂ else f₁; let f_out := if dir then f₁ else f₂
    have h_io : f_in < f_out ∧ t_a ≤ f_in ∧ f_out ≤ t_b ∧
        (seq f_in).pos = (if dir then p₂ else p₁) ∧ (seq f_out).pos = (if dir then p₁ else p₂) ∧
        (∀ t, t_a ≤ t → t ≤ f_in → if dir then p₂ ≤ (seq t).pos else (seq t).pos ≤ p₁) ∧
        (∀ t, f_in ≤ t → t ≤ f_out → (if dir then p₁ ≤ (seq t).pos else p₁ ≤ (seq t).pos + (Fintype.card Q - 1)) ∧
          (if dir then (seq t).pos ≤ p₂ + (Fintype.card Q - 1) else (seq t).pos ≤ p₂)) ∧
        (∀ t, f_out ≤ t → t ≤ t_b → if dir then (seq t).pos ≤ p₁ + (Fintype.card Q - 1)
          else p₂ ≤ (seq t).pos + (Fintype.card Q - 1)) := by
      cases dir <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hdir ⊢; rcases hdir with ⟨a1, a2, a3, a4⟩)
      · exact ⟨a1, hf₁1.le, hf₂2, hf₁_pos, hf₂_pos, a2, a3, a4⟩
      · exact ⟨a1, hf₂1.le, hf₁2, hf₂_pos, hf₁_pos, a2, a3, a4⟩
    obtain ⟨hio_lt, hio_1, hio_2, hio_p1, hio_p2, hio_b1, hio_bm, hio_b2⟩ := h_io
    have hta_pos : (seq t_a).pos = if dir then R_bd else L_bd := by cases dir <;> cases sink <;> exact hv.2.2.1
    have hta_lt_fin : t_a < f_in := lt_of_le_of_ne hio_1 fun h => by
      rw [← h, hta_pos] at hio_p1; cases dir <;> dsimp [L_bd, R_bd] at hio_p1 <;> omega
    have hsd_io : segDelta seq p₁ p₂ (.cross dir sink t_a t_b) = ((seq f_out).cnt : ℤ) - ((seq f_in).cnt : ℤ) := by
      rw [hsd]; cases dir <;> simp [f_in, f_out]
    have hfo_in : if sink then f_out ≤ t_b else f_out < t_b := by
      cases sink with | true => simpa using hio_2 | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]; exact lt_of_le_of_ne hio_2 fun heq => by
          have hp := htb_pos rfl; rw [← heq, hio_p2] at hp; cases dir <;> dsimp [L_bd, R_bd] at hp <;> omega
    have hbt : t_b ≤ T_max := by cases dir <;> cases sink <;> dsimp [SegValid] at hv <;> omega
    have hδ_pos_or : ∀ p', (if dir then p₂ else p₂ - (Fintype.card Q - 1)) ≤ p' →
        0 ≤ (p' : ℤ) + δ_tape ∧ L_bd < ((p' : ℤ) + δ_tape).toNat ∧
        (p' < R_bd → ((p' : ℤ) + δ_tape).toNat < x.length + K' + 1) := fun p' hp'1 => by
      dsimp only [L_bd, R_bd, δ_tape] at *
      cases dir <;> cases isCut <;> simp only [Bool.false_eq_true, ↓reduceIte] at hK_lin hp'1 ⊢ <;>
        exact ⟨by omega, by omega, fun _ => by omega⟩
    have h_bd_side : ∀ (b : Bool) (u₀ u₁ : ℕ), u₀ ≤ u₁ →
        (b = false → u₀ = t_a ∧ u₁ = f_in ∧ dir = false ∨ u₀ = f_out ∧ u₁ = t_b ∧ dir = true) →
        (b = true → u₀ = t_a ∧ u₁ = f_in ∧ dir = true ∨ u₀ = f_out ∧ u₁ = t_b ∧ dir = false) →
        ∀ t, u₀ ≤ t → t ≤ u₁ → if b then x.length < (seq t).pos ∧ 0 ≤ ((seq t).pos : ℤ) + δ_tape ∧
              x.length < (((seq t).pos : ℤ) + δ_tape).toNat
          else (seq t).pos < x.length + K' + 1 ∧ (seq t).pos < x.length + K + 1 := fun b u₀ u₁ _ hf ht t ht1 ht2 => by
      cases b with
      | false =>
          rcases hf rfl with ⟨rfl, rfl, hdl⟩ | ⟨rfl, rfl, hdl⟩ <;>
            [have hle := hio_b1 t ht1 ht2; have hle := hio_b2 t ht1 ht2] <;>
            simp only [hdl, Bool.false_eq_true, ↓reduceIte] at hle <;>
            (cases isCut <;> simp only [Bool.false_eq_true, ↓reduceIte] at hK_lin <;> exact ⟨by omega, by omega⟩)
      | true =>
          have hi : L_bd < (seq t).pos ∧ (seq t).pos ≤ R_bd := by
            rcases eq_or_lt_of_le ht1 with rfl | hgt
            · rcases ht rfl with ⟨hu0, _, hdl⟩ | ⟨hu0, _, hdl⟩
              · rw [hu0, hta_pos, hdl]; dsimp [L_bd, R_bd]; exact ⟨by omega, le_rfl⟩
              · rw [hu0]; have := h_in_int f_out (lt_trans hta_lt_fin hio_lt) hfo_in; exact ⟨this.1, this.2.le⟩
            · rcases eq_or_lt_of_le ht2 with rfl | hlt
              · rcases ht rfl with ⟨_, hu1, hdl⟩ | ⟨_, hu1, hdl⟩
                · rw [hu1]; have h1 := h_in_int f_in hta_lt_fin (by cases sink <;> simp <;> omega)
                  exact ⟨h1.1, h1.2.le⟩
                · rw [hu1]; cases sink with
                  | false => have := htb_pos rfl; rw [this, hdl]; dsimp [L_bd, R_bd]; exact ⟨by omega, le_rfl⟩
                  | true => have := h_in_int t_b hta_lt_tb (by simp); exact ⟨this.1, this.2.le⟩
              · rcases ht rfl with ⟨hu0, hu1, _⟩ | ⟨hu0, hu1, _⟩ <;>
                  (have := h_in_int t (by omega) (by rw [hu1] at hlt; cases sink <;> simp <;> omega)
                   exact ⟨this.1, this.2.le⟩)
          have hp'_bd : (if dir then p₂ else p₂ - (Fintype.card Q - 1)) ≤ (seq t).pos := by
            rcases ht rfl with ⟨hu0, hu1, hdl⟩ | ⟨hu0, hu1, hdl⟩ <;> (rw [hu0] at ht1; rw [hu1] at ht2)
            · have := hio_b1 t ht1 ht2; simp [hdl] at this; simp [hdl, this]
            · have := hio_b2 t ht1 ht2; simp [hdl] at this; simp [hdl]; omega
          have hd := hδ_pos_or (seq t).pos hp'_bd; exact ⟨hi.1, hd.1, hd.2.1⟩
    have hr1 := intReachN_range_transfer_side x y a K K' hKpos seq t_a f_in hio_1
      (fun t _ ht2 => hstep t (by omega)) dir δ_tape rfl (h_bd_side dir t_a f_in hio_1
        (fun h => Or.inl ⟨rfl, rfl, h⟩) (fun h => Or.inl ⟨rfl, rfl, h⟩)) c_off
    let c_next := c_off + (if isCut then -(((seq f_out).cnt : ℤ) - ((seq f_in).cnt : ℤ))
      else (B : ℤ) * (((seq f_out).cnt : ℤ) - ((seq f_in).cnt : ℤ)))
    have hr3 := intReachN_range_transfer_side x y a K K' hKpos seq f_out t_b hio_2
      (fun t _ ht2 => hstep t (by omega)) (!dir) δ_tape rfl (h_bd_side (!dir) f_out t_b hio_2
        (fun h => Or.inr ⟨rfl, rfl, by cases dir <;> simp_all⟩)
        (fun h => Or.inr ⟨rfl, rfl, by cases dir <;> simp_all⟩)) c_next
    have h_end_prop : (t_b < T_max → if !dir then R_bd ≤ (seq t_b).pos else (seq t_b).pos ≤ L_bd) ∧ (if sink then
          let p_end := if !dir then (((seq t_b).pos : ℤ) + δ_tape).toNat else (seq t_b).pos
          t_b = T_max ∧ L_bd < p_end ∧ p_end < x.length + K' + 1 ∧
          (!dir = true → 0 ≤ ((seq t_b).pos : ℤ) + δ_tape) ∧ L_bd < (seq t_b).pos ∧ (seq t_b).pos < R_bd
        else !dir = !dir ∧ (seq t_b).pos = (if !dir then R_bd else L_bd) ∧
          (if !dir then R_bd - M ≤ (seq t_b).pos else (seq t_b).pos ≤ L_bd + M)) := by
      cases sink with
      | false =>
          have hpb := htb_pos rfl
          cases dir <;> dsimp only [L_bd, R_bd, M] at hpb ⊢ <;>
            simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpb ⊢ <;>
            exact ⟨fun _ => by omega, rfl, hpb, by omega⟩
      | true =>
          have hT := htb_T rfl; have hin := h_in_int t_b hta_lt_tb (by simp); have h_tb_bd := hio_b2 t_b hio_2 le_rfl
          cases hd_b : dir <;>
            simp only [hd_b, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h_tb_bd ⊢
          · have hd := hδ_pos_or (seq t_b).pos (by simp [hd_b]; omega)
            exact ⟨fun h => absurd h (by omega), hT, hd.2.1, hd.2.2 hin.2, fun _ => hd.1, hin.1, hin.2⟩
          · cases isCut <;> simp only [Bool.false_eq_true, ↓reduceIte] at hK_lin <;>
              exact ⟨fun h => absurd h (by omega), hT, hin.1, by omega, fun h => absurd h (by decide), hin.1, hin.2⟩
    have hq_io : (seq f_in).q = (seq f_out).q := by cases dir <;> [exact hq_eq; exact hq_eq.symm]
    cases hs_cut : isCut with
    | true =>
        rw [hs_cut] at hK_lin; simp only [↓reduceIte] at hK_lin
        have h_eq12 : ((seq f_in).q, ((seq f_in).cnt : ℤ) + c_off,
              if dir then (((seq f_in).pos : ℤ) + δ_tape).toNat else (seq f_in).pos) =
            ((seq f_out).q, ((seq f_out).cnt : ℤ) + c_next,
              if !dir then (((seq f_out).pos : ℤ) + δ_tape).toNat else (seq f_out).pos) :=
          Prod.ext hq_io (Prod.ext (by dsimp [c_next]; simp only [hs_cut, ↓reduceIte]; omega)
            (by rw [hio_p1, hio_p2]; cases dir <;> dsimp only [δ_tape] at * <;>
                simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte] <;> omega))
        rw [h_eq12] at hr1; have htot := intReachN_trans hr1 hr3
        rw [show ((seq t_b).cnt : ℤ) + c_next = ((seq t_b).cnt : ℤ) + c_off +
            -(((seq f_out).cnt : ℤ) - ((seq f_in).cnt : ℤ)) by dsimp [c_next]; simp [hs_cut]; ring] at htot
        exact ⟨(f_in - t_a) + (t_b - f_out), !dir, fun _ => by omega, h_end_prop.1,
          by cases sink <;> simpa using h_end_prop.2, by simpa [hsd_io, hs_cut, δ_tape] using htot⟩
    | false =>
        have hK'_eq : K' = K + B * (p₂ - p₁) := by rw [hs_cut] at hK'_def; exact hK'_def
        rw [hs_cut] at hK_lin; simp only [Bool.false_eq_true, ↓reduceIte] at hK_lin
        have h_iter := iterCycle_inner_copies x y a K K' seq f_in f_out hio_lt.le
          (fun t _ ht2 => hstep t (by omega)) hq_io (seq f_in).q rfl p₁ (p₂ - p₁) dir
          (by rw [hio_p1]; cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte]; omega)
          (by rw [hio_p2]; cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte]; omega)
          (fun t ht1 ht2 => by
            have := hio_bm t ht1 ht2; cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at this <;> omega)
          B (fun j hj t ht1 ht2 => by
            have := hio_bm t ht1 ht2; have h_mul := Nat.mul_le_mul_right (p₂ - p₁) hj
            have hcast : ((seq t).pos : ℤ) + (j : ℤ) * ((p₂ - p₁ : ℕ) : ℤ) =
                (((seq t).pos + j * (p₂ - p₁) : ℕ) : ℤ) := by push_cast; rfl
            rw [hcast, Int.toNat_natCast, hK'_eq]
            cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at this <;> exact ⟨by omega, by omega, by omega⟩)
          (B + 1) le_rfl (((seq f_in).cnt : ℤ) + c_off)
        have h_cast_pos : (p₂ : ℤ) + (((K + B * (p₂ - p₁) : ℕ) : ℤ) - (K : ℤ)) =
            ((p₁ + (B + 1) * (p₂ - p₁) : ℕ) : ℤ) := by push_cast; rw [Nat.cast_sub hp₁₂.le]; ring
        have h_start_p : ((seq f_in).q, ((seq f_in).cnt : ℤ) + c_off,
              if dir then (((seq f_in).pos : ℤ) + δ_tape).toNat else (seq f_in).pos) =
            ((seq f_in).q, ((seq f_in).cnt : ℤ) + c_off, if dir then p₁ + (B + 1) * (p₂ - p₁) else p₁) := by
          refine Prod.ext rfl (Prod.ext rfl ?_); rw [hio_p1]; cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp [δ_tape]; rw [hK'_eq, h_cast_pos, Int.toNat_natCast]
        rw [h_start_p] at hr1; have hmid := intReachN_trans hr1 h_iter
        have h_end_p : ((seq f_out).q, ((seq f_out).cnt : ℤ) + c_next,
              if !dir then (((seq f_out).pos : ℤ) + δ_tape).toNat else (seq f_out).pos) =
            ((seq f_in).q, ((seq f_in).cnt : ℤ) + c_off +
              ((B + 1 : ℕ) : ℤ) * (((seq f_out).cnt : ℤ) - ((seq f_in).cnt : ℤ)),
              if dir then p₁ + (B + 1 - (B + 1)) * (p₂ - p₁) else p₁ + (B + 1) * (p₂ - p₁)) := by
          refine Prod.ext hq_io.symm (Prod.ext (by dsimp [c_next]; simp [hs_cut]; ring) ?_)
          rw [hio_p2]; cases dir <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
            Nat.sub_self, Nat.zero_mul, Nat.add_zero]
          dsimp [δ_tape]; rw [hK'_eq, h_cast_pos, Int.toNat_natCast]
        rw [← h_end_p] at hmid; have htot := intReachN_trans hmid hr3
        rw [show ((seq t_b).cnt : ℤ) + c_next = ((seq t_b).cnt : ℤ) + c_off +
            (B : ℤ) * (((seq f_out).cnt : ℤ) - ((seq f_in).cnt : ℤ)) by dsimp [c_next]; simp [hs_cut]; ring] at htot
        exact ⟨(f_in - t_a) + (B + 1) * (f_out - f_in) + (t_b - f_out), !dir, fun _ => by omega, h_end_prop.1,
          by cases sink <;> simpa using h_end_prop.2, by simpa [hsd_io, hs_cut, δ_tape, Nat.add_assoc] using htot⟩
  · have hs_true : sink = true := by
      cases sink with | true => rfl | false =>
        exact absurd (cross_visitFirst_isSome (fun t ht => TwoWayOCN.step_pos_adj (hstep t ht))
          hv (by omega) (by omega)) hvis
    subst hs_true; have hT := htb_T rfl
    have hnone1 : visitFirst seq t_a t_b p₁ = none := by cases h : visitFirst seq t_a t_b p₁ <;> simp_all
    have hns1 := visitFirst_none_spec hnone1; have hns2 := visitFirst_none_spec (by simpa [hm] using hnone1)
    have hsd0 : segDelta seq p₁ p₂ (.cross dir true t_a t_b) = 0 := by simp [segDelta, hvis]
    have h_side_bd : ∀ t, t_a ≤ t → t ≤ t_b → if dir then x.length < (seq t).pos ∧
        0 ≤ ((seq t).pos : ℤ) + δ_tape ∧ x.length < (((seq t).pos : ℤ) + δ_tape).toNat
      else (seq t).pos < x.length + K' + 1 ∧ (seq t).pos < x.length + K + 1 := by
      cases dir with
      | false =>
          have hta_p : (seq t_a).pos = L_bd := by simpa [Bool.false_eq_true, ↓reduceIte] using hta
          intro t ht1 ht2
          have : (seq t).pos < p₁ := by
            by_contra hge
            obtain ⟨u, hu1, hu2, hpu⟩ := exists_eq_of_step_adj (fun z => (seq z).pos) t_a t ht1
              (fun z hz1 hz2 => hadj z hz1 (by omega)) p₁ (by dsimp [L_bd] at hta_p; omega) (by omega)
            exact hns1 u ((eq_or_lt_of_le hu1).elim (fun h => by rw [← h] at hpu; omega) id) (by omega) hpu
          cases isCut <;> simp only [Bool.false_eq_true, ↓reduceIte] at hK_lin <;> exact ⟨by omega, by omega⟩
      | true =>
          have hta_p : (seq t_a).pos = R_bd := by simpa [↓reduceIte] using hta
          intro t ht1 ht2
          have hg : p₂ < (seq t).pos := by
            by_contra hle
            obtain ⟨u, hu1, hu2, hpu⟩ := exists_eq_of_step_adj_down (fun z => (seq z).pos) t_a t ht1
              (fun z hz1 hz2 => hadj z hz1 (by omega)) p₂ (by dsimp [R_bd] at hta_p; omega) (by omega)
            exact hns2 u ((eq_or_lt_of_le hu1).elim (fun h => by rw [← h] at hpu; omega) id) (by omega) hpu
          have hrb : (seq t).pos ≤ R_bd := (eq_or_lt_of_le ht1).elim (fun h => h ▸ hv.2.2.1.le)
            (fun hgt => (h_in_int t hgt (by simp; omega)).2.le)
          cases isCut <;> simp only [Bool.false_eq_true, ↓reduceIte] at hK_lin <;> exact ⟨by omega, by omega, by omega⟩
    have hr := intReachN_range_transfer_side x y a K K' hKpos seq t_a t_b hta_lt_tb.le
      (fun t ht1 ht2 => hstep t (by omega)) dir δ_tape rfl h_side_bd c_off
    have hin_tb := h_in_int t_b hta_lt_tb (by simp); have hbd_tb := h_side_bd t_b hta_lt_tb.le le_rfl
    refine ⟨t_b - t_a, dir, fun _ => by omega, fun h => absurd h (by omega), ?_, by simpa [hsd0] using hr⟩
    cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbd_tb ⊢
    · exact ⟨hT, hin_tb.1, by omega, fun h => absurd h (by decide), hin_tb.1, hin_tb.2⟩
    · refine ⟨hT, hbd_tb.2.2, ?_, fun _ => hbd_tb.2.1, hin_tb.1, hin_tb.2⟩
      cases isCut <;> simp only [Bool.false_eq_true, ↓reduceIte] at hK_lin <;> dsimp only [R_bd, δ_tape] at * <;> omega
private theorem simNonSinkChain {Q α : Type} [Fintype Q] {A : TwoWayOCN Q α} (x y : List α) (a : α) (K : ℕ)
    (hM : 1 ≤ Fintype.card Q) (seq : ℕ → OCNCfg Q) (T_max : ℕ)
    (hstep : ∀ t < T_max, A.Step (fullTape (x ++ List.replicate K a ++ y)) (seq t) (seq (t + 1)))
    (p₁ p₂ : ℕ) (hp₁ : x.length + Fintype.card Q + 1 ≤ p₁) (hp₁₂ : p₁ < p₂)
    (hp₂ : p₂ + Fintype.card Q + 1 ≤ x.length + K + 1) (isCut : Bool) (B K' : ℕ)
    (hK'_def : K' = if isCut then K - (p₂ - p₁) else K + B * (p₂ - p₁)) (hKpos : 0 < K')
    (hR'_big : p₁ + Fintype.card Q + 1 ≤ x.length + K' + 1)
    (_h_orig_inner : ∀ p, x.length < p → ∀ hp : p < x.length + K + 1,
      (fullTape (x ++ List.replicate K a ++ y))[p]'(by rw [innerTape_length]; omega) = .sym a) :
    ∀ (ys : List Seg) {t₀ t₁ : ℕ} (side₀ : Bool) (c_off : ℤ),
      SegChain seq x.length (x.length + K + 1) (Fintype.card Q) T_max t₀ t₁ ys →
      (∀ s ∈ ys, s.isSink = false) →
      (∀ s ∈ ys, s.isCross = true → visitFirst seq s.t₀ s.t₁ p₁ = visitFirst seq s.t₀ s.t₁ p₂) →
      (if side₀ then x.length + K + 1 ≤ (seq t₀).pos else (seq t₀).pos ≤ x.length) →
      let M := Fintype.card Q; let L_bd := x.length; let R_bd := x.length + K + 1; let δ_tape : ℤ := (K' : ℤ) - (K : ℤ)
      ∃ (N : ℕ) (side_end : Bool), (t₀ < t₁ → 0 < N) ∧
        (t₁ < T_max → if side_end then R_bd ≤ (seq t₁).pos else (seq t₁).pos ≤ L_bd) ∧
        (if side_end then R_bd - M ≤ (seq t₁).pos else (seq t₁).pos ≤ L_bd + M) ∧
        IntReachN A (fullTape (x ++ List.replicate K' a ++ y)) N
          ((seq t₀).q, ((seq t₀).cnt : ℤ) + c_off,
            if side₀ then (((seq t₀).pos : ℤ) + δ_tape).toNat else (seq t₀).pos)
          ((seq t₁).q, ((seq t₁).cnt : ℤ) + c_off + (if isCut then -((ys.map (segDelta seq p₁ p₂)).sum)
               else (B : ℤ) * (ys.map (segDelta seq p₁ p₂)).sum),
            if side_end then (((seq t₁).pos : ℤ) + δ_tape).toNat else (seq t₁).pos)
  | [], t₀, t₁, side₀, c_off, hch, _, _, hside => by
      cases hch; exact ⟨0, side₀, fun h => absurd h (Nat.lt_irrefl _), fun _ => hside,
        by cases side₀ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside ⊢ <;> omega,
        by simp only [List.map_nil, List.sum_nil, neg_zero, mul_zero, ite_self, add_zero]; exact IntReachN.refl _⟩
  | s :: rest, t₀, t₁, side₀, c_off, ⟨h0, hv, hrest⟩, hns, hmatch, hside => by
    let M := Fintype.card Q; let L_bd := x.length; let R_bd := x.length + K + 1; let δ_tape : ℤ := (K' : ℤ) - (K : ℤ)
    have hK_lin : if isCut then K' = K - (p₂ - p₁) ∧ δ_tape = -((p₂ - p₁ : ℕ) : ℤ) else K ≤ K' ∧ 0 ≤ δ_tape := by
      cases isCut <;> simp only [Bool.false_eq_true, ↓reduceIte] at hK'_def ⊢ <;>
        [exact ⟨by rw [hK'_def]; exact Nat.le_add_right _ _, by dsimp [δ_tape]; rw [hK'_def]; omega⟩;
         exact ⟨hK'_def, by dsimp [δ_tape]; rw [hK'_def]; omega⟩]
    have h_step_s : ∃ (N_s : ℕ) (side_s : Bool), (s.t₀ < s.t₁ → 0 < N_s) ∧
        (s.t₁ < T_max → if side_s then R_bd ≤ (seq s.t₁).pos else (seq s.t₁).pos ≤ L_bd) ∧
        (if side_s then R_bd - M ≤ (seq s.t₁).pos else (seq s.t₁).pos ≤ L_bd + M) ∧
        IntReachN A (fullTape (x ++ List.replicate K' a ++ y)) N_s
          ((seq s.t₀).q, ((seq s.t₀).cnt : ℤ) + c_off,
            if side₀ then (((seq s.t₀).pos : ℤ) + δ_tape).toNat else (seq s.t₀).pos)
          ((seq s.t₁).q, ((seq s.t₁).cnt : ℤ) + c_off +
              (if isCut then -(segDelta seq p₁ p₂ s) else (B : ℤ) * segDelta seq p₁ p₂ s),
            if side_s then (((seq s.t₁).pos : ℤ) + δ_tape).toNat else (seq s.t₁).pos) := by
      have hns_s := hns s (by simp); have hm_s := hmatch s (by simp); subst h0; cases s with
      | stay side t_a t_b =>
          have h_side_eq : side₀ = side := by
            dsimp [Seg.t₀] at hside; cases side₀ <;> cases side <;> dsimp [SegValid] at hv <;>
              simp only [Bool.false_eq_true, ↓reduceIte] at hside <;> first | rfl | omega
          subst side₀
          have h_le : t_a ≤ t_b := by cases side <;> exact hv.1
          have h_end_t : t_b ≤ T_max := by cases side <;> exact hv.2.1
          have h_bd : ∀ t, t_a ≤ t → t ≤ t_b → if side then R_bd - M ≤ (seq t).pos else (seq t).pos ≤ L_bd + M := by
            cases side <;> exact hv.2.2.2.2
          have hr := intReachN_range_transfer_side x y a K K' hKpos seq t_a t_b h_le
            (fun t ht1 ht2 => hstep t (by omega)) side δ_tape rfl (fun t ht1 ht2 => by
              have hb := h_bd t ht1 ht2; cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at hb ⊢
              · exact ⟨by omega, by omega⟩
              · cases isCut <;> simp only [Bool.false_eq_true, ↓reduceIte] at hK_lin <;>
                  exact ⟨by omega, by omega, by omega⟩) c_off
          refine ⟨t_b - t_a, side, fun h => by dsimp [Seg.t₀, Seg.t₁] at h; omega, fun hlt => ?_,
            by dsimp only [L_bd, R_bd, M]; cases side <;> exact h_bd t_b h_le le_rfl,
            by dsimp only [Seg.t₀, Seg.t₁]; cases isCut <;> simpa [segDelta] using hr⟩
          rcases (by cases side <;> exact hv.2.2.2.1 : t_b = T_max ∨ (seq t_b).pos = if side then R_bd else L_bd) with
            hT | hpos
          · dsimp [Seg.t₁] at hlt; omega
          · dsimp only [Seg.t₁, L_bd, R_bd] at hpos ⊢
            cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpos ⊢ <;> omega
      | cross dir sink t_a t_b =>
          cases sink with | true => cases hns_s | false =>
            obtain ⟨N_s, side_s, hpos_s, hlt_s, hprop_s, hr_s⟩ :=
              simOneCross x y a K seq T_max hstep p₁ p₂ hp₁ hp₁₂ hp₂ isCut B K' hK'_def
                hKpos hR'_big dir false t_a t_b side₀ c_off hv hside (hm_s rfl)
            exact ⟨N_s, side_s, hpos_s, hlt_s, hprop_s.2.2, hr_s⟩
    obtain ⟨N₁, side_s, hpos₁, hlt₁, hbd₁, hr₁⟩ := h_step_s; by_cases hs_end_T : s.t₁ = T_max
    · have hle_end := segChain_t₀_le_end hrest; have hle_T := segChain_end_le_T hrest (by omega)
      have heq_t1 : s.t₁ = t₁ := by omega
      have h_all_eq : (rest.map (segDelta seq p₁ p₂)).sum = 0 := by
        have h0_c := segChain_eq_T_no_cross (by rwa [hs_end_T, heq_t1.symm.trans hs_end_T] at hrest :
          SegChain seq L_bd R_bd M T_max T_max T_max rest)
        refine List.sum_eq_zero fun z hz => ?_; obtain ⟨seg', hmem', rfl⟩ := List.mem_map.mp hz
        have hyn : seg'.isCross = false := by
          by_contra hyc
          have := (List.countP_pos_iff (p := Seg.isCross)).mpr ⟨seg', hmem', by cases h : seg'.isCross <;> simp_all⟩
          omega
        cases seg' <;> simp_all [segDelta, Seg.isCross]
      exact ⟨N₁, side_s, fun ht => hpos₁ (by omega), fun ht => by omega, heq_t1 ▸ hbd₁,
        by rw [← h0, ← heq_t1, show ((s :: rest).map (segDelta seq p₁ p₂)).sum = segDelta seq p₁ p₂ s by
          simp [h_all_eq]]; exact hr₁⟩
    · have hlt_T : s.t₁ < T_max := by
        have : s.t₁ ≤ T_max := by
          cases s with
          | stay side _ _ => cases side <;> exact hv.2.1
          | cross dir sink _ _ => dsimp [Seg.t₁]; cases dir <;> cases sink <;> dsimp [SegValid] at hv <;> omega
        omega
      let c_next : ℤ := c_off + (if isCut then -(segDelta seq p₁ p₂ s) else (B : ℤ) * segDelta seq p₁ p₂ s)
      obtain ⟨N₂, side_end, hpos₂, hlt₂, hbd₂, hr₂⟩ := simNonSinkChain x y a K hM seq T_max hstep p₁ p₂ hp₁ hp₁₂ hp₂
        isCut B K' hK'_def hKpos hR'_big _h_orig_inner rest side_s c_next hrest
        (fun y' hy' => hns y' (List.mem_cons_of_mem s hy'))
        (fun y' hy' => hmatch y' (List.mem_cons_of_mem s hy')) (hlt₁ hlt_T)
      refine ⟨N₁ + N₂, side_end, fun ht => (eq_or_lt_of_le (segChain_t₀_le_t₁ hv)).elim
        (fun he1 => by have := hpos₂ (by rw [← h0, he1] at ht; exact ht); omega)
        (fun hlt1 => by have := hpos₁ hlt1; omega), hlt₂, hbd₂, ?_⟩
      rw [h0] at hr₁
      have htot := intReachN_trans (by cases isCut <;> simpa [c_next, add_assoc] using hr₁ :
        IntReachN A (fullTape (x ++ List.replicate K' a ++ y)) N₁
          ((seq t₀).q, ((seq t₀).cnt : ℤ) + c_off,
            if side₀ then (((seq t₀).pos : ℤ) + δ_tape).toNat else (seq t₀).pos)
          ((seq s.t₁).q, ((seq s.t₁).cnt : ℤ) + c_next,
            if side_s then (((seq s.t₁).pos : ℤ) + δ_tape).toNat else (seq s.t₁).pos)) hr₂
      rwa [show ((seq t₁).cnt : ℤ) + c_next + (if isCut then -(rest.map (segDelta seq p₁ p₂)).sum
             else (B : ℤ) * (rest.map (segDelta seq p₁ p₂)).sum) =
          ((seq t₁).cnt : ℤ) + c_off + (if isCut then -((s :: rest).map (segDelta seq p₁ p₂)).sum
             else (B : ℤ) * ((s :: rest).map (segDelta seq p₁ p₂)).sum) by
        dsimp [c_next]; cases isCut <;> simp [List.map_cons, List.sum_cons] <;> ring] at htot
private theorem contradict_accepts_of_le_c_end {Q α : Type} [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} (hdet : A.IsDeterministic) (x y : List α) (a : α) (K K' : ℕ)
    {cT : OCNCfg Q} (hmax : ∀ c', ¬ A.Step (fullTape (x ++ List.replicate K a ++ y)) cT c')
    (hq_ne : cT.q ≠ A.qacc) (c'_cnt : ℤ) {p' : ℕ} (hle : c'_cnt ≤ (cT.cnt : ℤ))
    (hreach : ∃ N, IntReachN A (fullTape (x ++ List.replicate K' a ++ y)) N
      (A.qinit, 0, 0) (cT.q, c'_cnt, p'))
    (hs_sym_mv : ∃ (hp : cT.pos < (fullTape (x ++ List.replicate K a ++ y)).length)
        (hp' : p' < (fullTape (x ++ List.replicate K' a ++ y)).length),
        (fullTape (x ++ List.replicate K' a ++ y))[p']'hp' = (fullTape (x ++ List.replicate K a ++ y))[cT.pos]'hp ∧
        (∀ d : Dir, ∀ q', movePos (fullTape (x ++ List.replicate K' a ++ y)).length p' d = some q' →
          (movePos (fullTape (x ++ List.replicate K a ++ y)).length cT.pos d).isSome)) :
    ¬ A.accepts (x ++ List.replicate K' a ++ y) := by
  intro ⟨T', c_acc, hrun', hc_acc⟩; obtain ⟨seq', h0', hT', hstep'⟩ := TwoWayOCN.steps_to_seq hrun'
  obtain ⟨N, hr⟩ := hreach
  obtain ⟨hNT, hnonneg, hseqN⟩ := intReachN_prefix_of_accepts hdet hc_acc seq' h0' hT' hstep' hr
  have hqN : (seq' N).q = cT.q := by rw [hseqN]
  have hlt : N < T' := (eq_or_lt_of_le hNT).elim (fun h => absurd (by rw [← hqN, h, hT']; exact hc_acc) hq_ne) id
  rcases hstep' N hlt with ⟨_, _, e, d, htr, he, hmv⟩; rcases hs_sym_mv with ⟨hp, hp', hsym, hmv_ok⟩
  obtain ⟨pos_next, hmv_orig⟩ := Option.isSome_iff_exists.mp (hmv_ok d (seq' (N + 1)).pos (by simpa [hseqN] using hmv))
  have h_cnt_eq : ((seq' N).cnt : ℤ) = c'_cnt := by rw [hseqN]; exact Int.toNat_of_nonneg hnonneg
  have h_toNat : (((cT.cnt : ℤ) + e).toNat : ℤ) = (cT.cnt : ℤ) + e := Int.toNat_of_nonneg (by omega)
  have htr_orig : (cT.q, (fullTape (x ++ List.replicate K a ++ y))[cT.pos]'hp, e, d, (seq' (N + 1)).q) ∈ A.trans := by
    rw [← hsym]; simpa [show (seq' N).q = cT.q by rw [hseqN], show (seq' N).pos = p' by rw [hseqN]] using htr
  exact hmax ⟨(seq' (N + 1)).q, ((cT.cnt : ℤ) + e).toNat, pos_next⟩ ⟨hq_ne, hp, e, d, htr_orig, h_toNat.symm, hmv_orig⟩
private theorem side_sym_mv {Q α : Type} (x y : List α) (a : α) (K K' : ℕ) (_hKpos : 0 < K')
    (cT : OCNCfg Q) (side_end : Bool) (δ_tape : ℤ) (hδ : δ_tape = (K' : ℤ) - (K : ℤ))
    (hcT_pos : cT.pos < (fullTape (x ++ List.replicate K a ++ y)).length) (h_cond : if side_end then
        x.length < cT.pos ∧ 0 ≤ (cT.pos : ℤ) + δ_tape ∧ x.length < ((cT.pos : ℤ) + δ_tape).toNat
      else cT.pos < x.length + K' + 1 ∧ cT.pos < x.length + K + 1) :
    let p_end := if side_end then ((cT.pos : ℤ) + δ_tape).toNat else cT.pos
    ∃ (hp : cT.pos < (fullTape (x ++ List.replicate K a ++ y)).length)
      (hp' : p_end < (fullTape (x ++ List.replicate K' a ++ y)).length),
      (fullTape (x ++ List.replicate K' a ++ y))[p_end]'hp' = (fullTape (x ++ List.replicate K a ++ y))[cT.pos]'hp ∧
      (∀ d : Dir, ∀ q', movePos (fullTape (x ++ List.replicate K' a ++ y)).length p_end d = some q' →
        (movePos (fullTape (x ++ List.replicate K a ++ y)).length cT.pos d).isSome) := by
  have hl := innerTape_length x y a K; have hl'' := innerTape_length x y a K'
  cases side_end with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h_cond ⊢
      have hl' : cT.pos < (fullTape (x ++ List.replicate K' a ++ y)).length := by omega
      refine ⟨hcT_pos, hl', ?_, fun d q' hmv => ?_⟩
      · by_cases hxl : cT.pos ≤ x.length
        · exact (innerTape_getElem_left x y y a K K' cT.pos hxl hcT_pos hl').symm
        · rw [innerTape_getElem_mid x y a K' cT.pos (by omega) h_cond.1 hl',
            innerTape_getElem_mid x y a K cT.pos (by omega) h_cond.2 hcT_pos]
      · cases d with
        | L => rw [movePos_L_of_pos (by cases hz : cT.pos with | zero => simp [hz, movePos] at hmv | succ => omega)
            (by omega)]; simp
        | R => rw [movePos_R_of_lt (by omega : cT.pos + 1 < _)]; simp
  | true =>
      simp only [↓reduceIte] at h_cond ⊢; let p' := ((cT.pos : ℤ) + δ_tape).toNat
      have hl' : p' < (fullTape (x ++ List.replicate K' a ++ y)).length := by dsimp [p']; omega
      refine ⟨hcT_pos, hl', ?_, fun d q' hmv => ?_⟩
      · by_cases hrbd : x.length + K + 1 ≤ cT.pos
        · have hp_eq : cT.pos - K + K' = p' := by dsimp [p']; omega
          simpa [hp_eq] using (innerTape_getElem_right x y a K K' cT.pos hrbd hcT_pos (by rw [hp_eq]; exact hl')).symm
        · rw [innerTape_getElem_mid x y a K' p' h_cond.2.2 (by dsimp [p']; omega) hl',
            innerTape_getElem_mid x y a K cT.pos h_cond.1 (by omega) hcT_pos]
      · cases d with
        | L => rw [movePos_L_of_pos (by omega) (by omega)]; simp
        | R =>
            have hlt'' : p' + 1 < (fullTape (x ++ List.replicate K' a ++ y)).length := by
              simp [movePos] at hmv; dsimp only [p']; omega
            rw [movePos_R_of_lt (by dsimp [p'] at hlt''; omega : cT.pos + 1 < _)]; simp
private theorem all_no_sink_of_countP_eq : ∀ {xs : List Seg}, xs.countP Seg.isCross = xs.countP Seg.isFullCross →
      ∀ s ∈ xs, s.isSink = false
  | [], _, _, hs => by cases hs
  | x :: rest, heq, s, hs => by
      have htl : rest.countP Seg.isFullCross ≤ rest.countP Seg.isCross :=
        List.countP_mono_left (fun y _ => by cases y <;> simp [Seg.isFullCross, Seg.isCross])
      have hx_eq : x.isCross = x.isFullCross := by
        cases x with | stay => rfl | cross _ sink _ _ =>
          cases sink with | false => rfl | true =>
            simp only [List.countP_cons, Seg.isCross, Seg.isFullCross, Bool.false_eq_true, ↓reduceIte] at heq; omega
      have htl_eq : rest.countP Seg.isCross = rest.countP Seg.isFullCross := by
        simp only [List.countP_cons, hx_eq] at heq; omega
      rcases List.mem_cons.mp hs with rfl | hmem
      · cases s with | stay => rfl | cross _ sink _ _ =>
          cases sink <;> simp_all [Seg.isCross, Seg.isFullCross, Seg.isSink]
      · exact all_no_sink_of_countP_eq htl_eq s hmem
private theorem segChain_has_sink_split {Q : Type} {seq : ℕ → OCNCfg Q} {L_bd R_bd M T : ℕ} :
    ∀ {t₀ t₁ : ℕ} {xs : List Seg}, SegChain seq L_bd R_bd M T t₀ t₁ xs → (∀ s ∈ xs, s.isSink = false) ∨
      ∃ (xs_pref : List Seg) (dir : Bool) (a : ℕ) (xs_tail : List Seg), t₁ = T ∧
        xs = xs_pref ++ .cross dir true a T :: xs_tail ∧ (∀ s ∈ xs_pref, s.isSink = false) ∧
        SegChain seq L_bd R_bd M T t₀ a xs_pref ∧ SegValid seq L_bd R_bd M T (.cross dir true a T) ∧
        (∀ s ∈ xs_tail, s.isCross = false ∧ s.t₀ = T ∧ s.t₁ = T)
  | _, _, [], _ => Or.inl (fun _ hs => by cases hs)
  | t₀, t₁, s :: rest, ⟨h0, hv, hrest⟩ => by
      by_cases hs : s.isSink = true
      · cases s with | stay => cases hs | cross dir sink a b =>
          cases sink with | false => cases hs | true =>
            have hbt : b = T := by cases dir <;> exact hv.2.1
            subst b; dsimp [Seg.t₀] at h0; have hle1 := segChain_t₀_le_end hrest
            have hle2 := segChain_end_le_T hrest le_rfl; have ht1 : t₁ = T := by dsimp [Seg.t₁] at hle1; omega
            refine Or.inr ⟨[], dir, a, rest, ht1, rfl, (fun _ hm => nomatch hm), h0.symm, hv, fun y hy => ?_⟩
            have hrest' : SegChain seq L_bd R_bd M T T T rest := by dsimp [Seg.t₁] at hrest; rwa [ht1] at hrest
            have h0' := segChain_eq_T_no_cross hrest'
            have hyn : y.isCross = false := by
              by_contra hyc
              have := (List.countP_pos_iff (p := Seg.isCross)).mpr ⟨y, hy, by cases h : y.isCross <;> simp_all⟩; omega
            have hbounds : ∀ (t₀' : ℕ) (ys : List Seg), SegChain seq L_bd R_bd M T t₀' T ys → t₀' = T →
                ∀ r ∈ ys, r.t₀ = T ∧ r.t₁ = T := fun t₀' ys hcy ht0 r hr => by
              induction ys generalizing t₀' with | nil => cases hr | cons hd tl ih =>
                rcases hcy with ⟨hd0, hdv, htl⟩
                have hdt1 : hd.t₁ = T := by have := segChain_t₀_le_t₁ hdv; have := segChain_t₀_le_end htl; omega
                exact (List.mem_cons.mp hr).elim (fun h => h ▸ ⟨ht0 ▸ hd0, hdt1⟩) (ih hd.t₁ htl hdt1)
            exact ⟨hyn, hbounds T rest hrest' rfl y hy⟩
      · have hsf : s.isSink = false := by cases h : s.isSink <;> simp_all
        rcases segChain_has_sink_split hrest with hns | ⟨xs_p, dir, a, xs_t, ht1, heq, hnp, hcp, hvp, htp⟩
        · exact Or.inl (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ hsf) (hns y))
        · exact Or.inr ⟨s :: xs_p, dir, a, xs_t, ht1, by rw [heq]; rfl,
            fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ hsf) (hnp y), ⟨h0, hv, hcp⟩, hvp, htp⟩
private noncomputable def nthLRStart (xs : List Seg) (i : ℕ) : ℕ :=
  ((xs.filter Seg.isFullLR).getD i (.stay false 0 0)).t₀
private theorem filter_isFullLR_nth {k : ℕ} {xs₁ xs₂ : List Seg} {s : Seg} (hs : s.isFullLR = true)
    (hcnt : xs₁.countP Seg.isFullLR = k) : nthLRStart (xs₁ ++ s :: xs₂) k = s.t₀ := by
  have hf : (xs₁ ++ s :: xs₂).filter Seg.isFullLR = xs₁.filter Seg.isFullLR ++ s :: xs₂.filter Seg.isFullLR := by
    simp [List.filter_append, hs]
  have hl : (xs₁.filter Seg.isFullLR).length = k := by rw [length_filter_eq_countP, hcnt]
  simp only [nthLRStart, hf, List.getD_eq_getElem?_getD, List.getElem?_append_right hl.le,
    hl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
private theorem pumping_of_many_LR {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} (hdet : A.IsDeterministic) (x y : List α) (a : α) (K : ℕ) (hK : K = pumpingThreshold Q)
    (seq : ℕ → OCNCfg Q) (T : ℕ) (h0 : seq 0 = ⟨A.qinit, 0, 0⟩)
    (hstep : ∀ t < T, A.Step (fullTape (x ++ List.replicate K a ++ y)) (seq t) (seq (t + 1))) (xs : List Seg)
    (hch : SegChain seq x.length (x.length + K + 1) (Fintype.card Q) T 0 T xs)
    (hmany : Fintype.card Q + 1 ≤ xs.countP Seg.isFullLR) :
    ∃ K' ≠ K, ¬ A.accepts (x ++ List.replicate K' a ++ y) := by
  let M := Fintype.card Q; let L_bd := x.length; let R_bd := x.length + K + 1
  have hM : 1 ≤ M := Fintype.card_pos_iff.mpr ⟨A.qinit⟩
  have hk_bd : R_bd = L_bd + 2 * M + (M + 1) ^ (2 * (M + 1)) + 2 := by
    dsimp [R_bd, L_bd, M]; rw [hK]; simp [pumpingThreshold]; ring
  obtain ⟨i₁, i₂, hine, hqeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (M + 1) => (seq (nthLRStart xs i.1)).q) (by simp [M] : Fintype.card Q < Fintype.card (Fin (M + 1)))
  obtain ⟨i_lo, i_hi, hilt, hq_eq⟩ : ∃ i_lo i_hi : Fin (M + 1),
      i_lo < i_hi ∧ (seq (nthLRStart xs i_lo.1)).q = (seq (nthLRStart xs i_hi.1)).q :=
    (lt_or_gt_of_ne hine).elim (fun h => ⟨i₁, i₂, h, hqeq⟩) (fun h => ⟨i₂, i₁, h, hqeq.symm⟩)
  obtain ⟨xs_cut, xs_after, s₂, heq_xs, hs₂_lr, hcnt_cut, hch_cut, hch_after⟩ :=
    segChain_split_at_nth_LR i_hi.1 hch (by omega)
  have ht₂_eq : nthLRStart xs i_hi.1 = s₂.t₀ := by rw [heq_xs]; exact filter_isFullLR_nth hs₂_lr hcnt_cut
  have lr_t0_lt_t1 : ∀ {T'} (s : Seg), SegValid seq L_bd R_bd M T' s → s.isFullLR = true →
      s.t₀ < s.t₁ ∧ (seq s.t₀).pos = L_bd := fun s hv hs => by
    cases s with | stay => cases hs | cross dir sink _ _ =>
      cases dir <;> cases sink <;> dsimp [Seg.isFullLR] at hs <;> first | exact absurd hs (by decide) |
        (dsimp [SegValid] at hv; dsimp [Seg.t₀, Seg.t₁]; omega)
  have ht₂_lt_T : s₂.t₀ < T := by
    have := lr_t0_lt_t1 s₂ hch_after.2.1 hs₂_lr; have := segChain_t₀_le_end hch_after.2.2; omega
  have hns_cut := segChain_no_sink_before_strict hch_cut ht₂_lt_T
  have hch_cut_t := segChain_tight_T (by omega : s₂.t₀ ≤ T) hns_cut hch_cut
  have hcnt_cross := seg_chain_LR_RL_bound (by omega) xs_cut hch_cut_t (by rw [h0]; exact Nat.zero_le _)
  have hcnt_lt : xs_cut.countP Seg.isCross < 2 * (M + 1) := by have : i_hi.1 ≤ M := Nat.le_of_lt_succ i_hi.2; omega
  obtain ⟨p₁, p₂, hp₁, hp₁₂, hp₂, hmatch⟩ := pigeonhole_crossings L_bd R_bd hk_bd seq xs_cut hcnt_lt
  obtain ⟨xs₁, xs₂, s₁, heq_cut, hs₁_lr, hcnt_1, hch_1, hch_2⟩ := segChain_split_at_nth_LR i_lo.1 hch_cut_t (by omega)
  have ht₁_eq : nthLRStart xs i_lo.1 = s₁.t₀ := by
    have hflt : xs.filter Seg.isFullLR = xs_cut.filter Seg.isFullLR ++ (s₂ :: xs_after).filter Seg.isFullLR := by
      rw [heq_xs, List.filter_append]
    simp only [nthLRStart, hflt, List.getD_eq_getElem?_getD] at *
    rw [List.getElem?_append_left (by rw [length_filter_eq_countP, hcnt_cut]; omega), heq_cut]
    exact filter_isFullLR_nth hs₁_lr hcnt_1
  have hs₁_pos : (seq s₁.t₀).pos = L_bd := (lr_t0_lt_t1 s₁ hch_2.2.1 hs₁_lr).2
  have hs₂_pos : (seq s₂.t₀).pos = L_bd := (lr_t0_lt_t1 s₂ hch_after.2.1 hs₂_lr).2
  have ht₁_lt_t₂ : s₁.t₀ < s₂.t₀ := by
    have := (lr_t0_lt_t1 s₁ hch_2.2.1 hs₁_lr).1; have := segChain_t₀_le_end hch_2.2.2; omega
  let Δ := p₂ - p₁; let K' := K + 1 * Δ; refine ⟨K', by dsimp [K', Δ]; omega, ?_⟩
  intro ⟨T', c_acc, haccRun, hc_acc⟩; obtain ⟨seq', h0', hT', hstep'⟩ := TwoWayOCN.steps_to_seq haccRun
  have h_orig_inner : ∀ p, L_bd < p → ∀ hp : p < R_bd,
      (fullTape (x ++ List.replicate K a ++ y))[p]'(by rw [innerTape_length]; dsimp [R_bd] at hp; omega) = .sym a :=
    fun p hp1 hp2 => innerTape_getElem_mid x y a K p hp1 hp2 _
  obtain ⟨N₁, side₁, _, hlt₁, _, hr₁⟩ := simNonSinkChain x y a K hM seq s₂.t₀ (fun t ht => hstep t (by omega))
    p₁ p₂ hp₁ hp₁₂ (by omega) false 1 K' rfl (by dsimp [K']; omega) (by dsimp [K', Δ]; omega)
    h_orig_inner xs₁ false 0 hch_1 (fun y' hy' => hns_cut y' (by rw [heq_cut]; exact List.mem_append_left _ hy'))
    (fun y' hy' => hmatch y' (by rw [heq_cut]; exact List.mem_append_left _ hy'))
    (by dsimp [L_bd]; rw [h0]; exact Nat.zero_le _)
  have h_side1_f : side₁ = false := by
    have hs1 := hlt₁ ht₁_lt_t₂
    cases side₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs1 <;> first | rfl | omega
  subst h_side1_f; let c₁_off : ℤ := (1 : ℤ) * (xs₁.map (segDelta seq p₁ p₂)).sum
  obtain ⟨N₂, side₂, hpos₂, _, hbd₂, hr₂⟩ := simNonSinkChain x y a K hM seq s₂.t₀ (fun t ht => hstep t (by omega))
    p₁ p₂ hp₁ hp₁₂ (by omega) false 1 K' rfl (by dsimp [K']; omega) (by dsimp [K', Δ]; omega)
    h_orig_inner (s₁ :: xs₂) false c₁_off hch_2
    (fun y' hy' => hns_cut y' (by rw [heq_cut]; exact List.mem_append_right _ hy'))
    (fun y' hy' => hmatch y' (by rw [heq_cut]; exact List.mem_append_right _ hy'))
    (by dsimp [L_bd] at hs₁_pos; simp [hs₁_pos])
  have hN₂_pos : 0 < N₂ := hpos₂ ht₁_lt_t₂
  have h_side2_f : side₂ = false := by
    cases side₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbd₂ <;> first | rfl | omega
  subst h_side2_f
  have hr₁' : IntReachN A (fullTape (x ++ List.replicate K' a ++ y)) N₁
      (A.qinit, 0, 0) ((seq s₁.t₀).q, ((seq s₁.t₀).cnt : ℤ) + c₁_off, L_bd) := by simpa [h0, hs₁_pos, c₁_off] using hr₁
  have hr₂' : IntReachN A (fullTape (x ++ List.replicate K' a ++ y)) N₂
      ((seq s₁.t₀).q, ((seq s₁.t₀).cnt : ℤ) + c₁_off, L_bd)
      ((seq s₂.t₀).q, ((seq s₂.t₀).cnt : ℤ) + c₁_off +
        (1 : ℤ) * ((s₁ :: xs₂).map (segDelta seq p₁ p₂)).sum, L_bd) := by simpa [hs₁_pos, hs₂_pos] using hr₂
  have htot := intReachN_trans hr₁' hr₂'
  obtain ⟨_, _, hseq1⟩ := intReachN_prefix_of_accepts hdet hc_acc seq' h0' hT' hstep' hr₁'
  obtain ⟨hle2, _, hseq2⟩ := intReachN_prefix_of_accepts hdet hc_acc seq' h0' hT' hstep' htot
  exact no_accepting_repeat_q_pos hdet _ haccRun hc_acc seq' h0' hT' hstep' (by omega : N₁ < N₁ + N₂) hle2
    (by rw [hseq1, hseq2]; simp [← ht₁_eq, ← ht₂_eq, hq_eq]) (by rw [hseq1, hseq2])
private theorem lemma15_finite_case {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} (hdet : A.IsDeterministic) (x y : List α) (a : α) (T : ℕ) (seq : ℕ → OCNCfg Q)
    (h0 : seq 0 = ⟨A.qinit, 0, 0⟩) (hq_ne : ∀ t ≤ T, (seq t).q ≠ A.qacc)
    (hstep : ∀ t < T, A.Step (fullTape (x ++ List.replicate (pumpingThreshold Q) a ++ y)) (seq t) (seq (t + 1)))
    (hmax : ∀ c', ¬ A.Step (fullTape (x ++ List.replicate (pumpingThreshold Q) a ++ y)) (seq T) c') :
    ∃ K' ≠ pumpingThreshold Q, ¬ A.accepts (x ++ List.replicate K' a ++ y) := by
  let K := pumpingThreshold Q; let M := Fintype.card Q; have hM : 1 ≤ M := Fintype.card_pos_iff.mpr ⟨A.qinit⟩
  let L_bd := x.length; let R_bd := x.length + K + 1
  have hk_bd : R_bd = L_bd + 2 * M + (M + 1) ^ (2 * (M + 1)) + 2 := by
    dsimp [R_bd, L_bd, K, M, pumpingThreshold]; ring
  have hR_len : R_bd < (fullTape (x ++ List.replicate K a ++ y)).length := by rw [innerTape_length]; omega
  have h_orig_inner : ∀ p, L_bd < p → ∀ hp : p < R_bd,
      (fullTape (x ++ List.replicate K a ++ y))[p]'(Nat.lt_trans hp hR_len) = .sym a :=
    fun p hp1 hp2 => innerTape_getElem_mid x y a K p hp1 hp2 _
  obtain ⟨xs, hch⟩ := decompose_tail hdet a L_bd R_bd T hR_len h_orig_inner (by omega) seq hstep T 0 (by omega)
    (Nat.zero_le T) (Or.inl (by dsimp [L_bd]; rw [h0]; exact Nat.zero_le _))
  by_cases hmany : M + 1 ≤ xs.countP Seg.isFullLR
  · exact pumping_of_many_LR hdet x y a K rfl seq T h0 hstep xs hch hmany
  · have hcnt_cross : xs.countP Seg.isCross ≤ 2 * M + 1 := by
      have := seg_chain_LR_RL_bound (by omega) xs hch (by dsimp [L_bd]; rw [h0]; exact Nat.zero_le _); omega
    obtain ⟨p₁, p₂, hp₁, hp₁₂, hp₂, hmatch⟩ := pigeonhole_crossings L_bd R_bd hk_bd seq xs (by omega)
    let Δ := p₂ - p₁; let prefSum : ℕ → ℤ := fun m => ((xs.take m).map (segDelta seq p₁ p₂)).sum
    have hsum_zero : ∀ xs_t : List Seg, (∀ s ∈ xs_t, s.isCross = false ∧ s.t₀ = T ∧ s.t₁ = T) →
        (xs_t.map (segDelta seq p₁ p₂)).sum = 0 := fun xs_t htp => List.sum_eq_zero fun z hz => by
      obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hz; have := (htp r hr_mem).1
      cases r <;> simp_all [segDelta, Seg.isCross]
    by_cases hneg : ∃ m, m ≤ xs.length ∧ prefSum m < 0
    · obtain ⟨m, hm, hmneg⟩ := hneg
      have hm_pos : 0 < m := by cases m with | zero => simp [prefSum] at hmneg | succ => exact Nat.succ_pos _
      obtain ⟨t_m, _, ht_m_T, hch_m⟩ := segChain_prefix_take m hm hch; let B := (seq t_m).cnt + 1
      let K' := K + B * Δ; have hK_le : K ≤ K' := by dsimp [K']; exact Nat.le_add_right _ _
      have hK'_pos : 0 < K' := by omega
      have hR'_big' : p₁ + M + 1 ≤ x.length + K' + 1 := by omega
      refine ⟨K', by have : 0 < B * Δ := Nat.mul_pos (by dsimp [B]; omega) (by dsimp [Δ]; omega); dsimp [K']; omega, ?_⟩
      intro ⟨T', c_acc, haccRun, hc_acc⟩; obtain ⟨seq', h0', hT', hstep'⟩ := TwoWayOCN.steps_to_seq haccRun
      have hr_reach : ∃ (N : ℕ) (p_m : ℕ), IntReachN A (fullTape (x ++ List.replicate K' a ++ y)) N (A.qinit, 0, 0)
            ((seq t_m).q, ((seq t_m).cnt : ℤ) + (B : ℤ) * prefSum m, p_m) := by
        rcases segChain_has_sink_split hch_m with hns | ⟨xs_p, dir, a_s, xs_t, hm_eq_T, heq_m, hnp, hcp, hvp, htp⟩
        · obtain ⟨N, _, _, _, _, hr⟩ :=
            simNonSinkChain x y a K hM seq T hstep p₁ p₂ hp₁ hp₁₂ (by omega) false B K' rfl hK'_pos hR'_big'
              h_orig_inner (xs.take m) false 0 hch_m hns
              (fun s hs => hmatch s (List.mem_of_mem_take hs)) (by dsimp [L_bd]; rw [h0]; exact Nat.zero_le _)
          exact ⟨N, _, by simpa [h0, prefSum] using hr⟩
        · subst t_m
          obtain ⟨N₁, side₁, _, hlt₁, _, hr₁⟩ :=
            simNonSinkChain x y a K hM seq T hstep p₁ p₂ hp₁ hp₁₂ (by omega) false B K' rfl hK'_pos hR'_big'
              h_orig_inner xs_p false 0 hcp hnp
              (fun s hs => hmatch s (List.mem_of_mem_take (by rw [heq_m]; exact List.mem_append_left _ hs)))
              (by dsimp [L_bd]; rw [h0]; exact Nat.zero_le _)
          have hside₁ : side₁ = dir := by
            have hs := hlt₁ (by cases dir <;> dsimp [SegValid] at hvp <;> omega)
            have hposa : (seq a_s).pos = if dir then R_bd else L_bd := by cases dir <;> exact hvp.2.2.1
            cases side₁ <;> cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs hposa <;> first | rfl | omega
          subst side₁; let c_off : ℤ := (B : ℤ) * (xs_p.map (segDelta seq p₁ p₂)).sum
          obtain ⟨N₂, end_shift, _, _, _, hr₂⟩ :=
            simOneCross x y a K seq T hstep p₁ p₂ hp₁ hp₁₂ (by omega) false B K' rfl hK'_pos hR'_big'
              dir true a_s T dir c_off hvp (by cases dir <;> [exact hvp.2.2.1.le; exact hvp.2.2.1.symm.le])
              (hmatch (.cross dir true a_s T) (List.mem_of_mem_take (by rw [heq_m]; simp)) rfl)
          have htot := intReachN_trans (by simpa [h0, c_off] using hr₁) hr₂
          have hsum_m : prefSum m =
              (xs_p.map (segDelta seq p₁ p₂)).sum + segDelta seq p₁ p₂ (.cross dir true a_s T) := by
            dsimp [prefSum]; rw [heq_m]; simp [hsum_zero xs_t htp]
          refine ⟨N₁ + N₂, if end_shift then (((seq T).pos : ℤ) + ((K' : ℤ) - (K : ℤ))).toNat else (seq T).pos, ?_⟩
          simpa [show ((seq T).cnt : ℤ) + c_off + (B : ℤ) * segDelta seq p₁ p₂ (.cross dir true a_s T) =
            ((seq T).cnt : ℤ) + (B : ℤ) * prefSum m by dsimp [c_off]; rw [hsum_m]; ring] using htot
      obtain ⟨N, p_m, hr⟩ := hr_reach
      obtain ⟨_, hnonneg, _⟩ := intReachN_prefix_of_accepts hdet hc_acc seq' h0' hT' hstep' hr
      dsimp only at hnonneg
      have h2 := Int.mul_le_mul_of_nonneg_left (by omega : prefSum m ≤ -1) (by omega : (0 : ℤ) ≤ B)
      rw [show (B : ℤ) * (-1) = -(B : ℤ) by ring] at h2; dsimp only [B] at *; omega
    · push Not at hneg; have hsum_nonneg : 0 ≤ prefSum xs.length := hneg xs.length le_rfl
      have hsum_eq : prefSum xs.length = (xs.map (segDelta seq p₁ p₂)).sum := by
        dsimp [prefSum]; rw [List.take_of_length_le le_rfl]
      let K' := K - Δ; let δ_tape : ℤ := (K' : ℤ) - (K : ℤ)
      have hK'_big : 2 * M + 1 ≤ K' := by dsimp [K', Δ]; omega
      have hKpos : 0 < K' := by omega
      refine ⟨K', by dsimp [K', Δ]; omega, ?_⟩
      have h_pos_T : (seq T).pos < (fullTape (x ++ List.replicate K a ++ y)).length :=
        TwoWayOCN.steps_pos_lt (by rw [h0, innerTape_length]; simp)
          (TwoWayOCN.steps_of_seq seq hstep (Nat.zero_le T) le_rfl)
      rcases segChain_has_sink_split hch with hns | ⟨xs_p, dir, a_s, xs_t, _, heq_xs, hnp, hcp, hvp, htp⟩
      · obtain ⟨N, side_end, _, _, hbd_end, hr⟩ :=
          simNonSinkChain x y a K hM seq T hstep p₁ p₂ hp₁ hp₁₂ (by omega) true 0 K' rfl hKpos
            (by dsimp [K', Δ]; omega) h_orig_inner xs false 0 hch hns hmatch
            (by dsimp [L_bd]; rw [h0]; exact Nat.zero_le _)
        have hs_sym := side_sym_mv x y a K K' hKpos (seq T) side_end δ_tape rfl h_pos_T (by
          cases side_end <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbd_end ⊢ <;>
            dsimp only [δ_tape, K', Δ, L_bd, R_bd] at * <;> omega)
        exact contradict_accepts_of_le_c_end hdet x y a K K' hmax (hq_ne T le_rfl)
          (((seq T).cnt : ℤ) + -(xs.map (segDelta seq p₁ p₂)).sum) (by omega)
          ⟨N, by dsimp only [δ_tape]; simpa [h0] using hr⟩ hs_sym
      · obtain ⟨N₁, side₁, _, hlt₁, _, hr₁⟩ :=
          simNonSinkChain x y a K hM seq T hstep p₁ p₂ hp₁ hp₁₂ (by omega) true 0 K' rfl hKpos
            (by dsimp [K', Δ]; omega) h_orig_inner xs_p false 0 hcp hnp
            (fun s hs => hmatch s (by rw [heq_xs]; exact List.mem_append_left _ hs))
            (by dsimp [L_bd]; rw [h0]; exact Nat.zero_le _)
        have hside₁ : side₁ = dir := by
          have hs := hlt₁ (by cases dir <;> dsimp [SegValid] at hvp <;> omega)
          have hposa : (seq a_s).pos = if dir then R_bd else L_bd := by cases dir <;> exact hvp.2.2.1
          cases side₁ <;> cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs hposa <;> first | rfl | omega
        subst side₁; let c_off : ℤ := -((xs_p.map (segDelta seq p₁ p₂)).sum)
        obtain ⟨N₂, end_shift, _, _, hprop₂, hr₂⟩ :=
          simOneCross x y a K seq T hstep p₁ p₂ hp₁ hp₁₂ (by omega) true 0 K' rfl hKpos (by dsimp [K', Δ]; omega)
            dir true a_s T dir c_off hvp (by cases dir <;> [exact hvp.2.2.1.le; exact hvp.2.2.1.symm.le])
            (hmatch (.cross dir true a_s T) (by rw [heq_xs]; simp) rfl)
        have htot := intReachN_trans (by simpa [h0, c_off] using hr₁) hr₂
        have hsum_xs : (xs.map (segDelta seq p₁ p₂)).sum =
            (xs_p.map (segDelta seq p₁ p₂)).sum + segDelta seq p₁ p₂ (.cross dir true a_s T) := by
          simp [heq_xs, hsum_zero xs_t htp]
        simp only [↓reduceIte] at hprop₂
        have hs_sym := side_sym_mv x y a K K' hKpos (seq T) end_shift δ_tape rfl h_pos_T (by
          cases end_shift <;> simp only [Bool.false_eq_true, ↓reduceIte] at hprop₂ ⊢
          · exact ⟨hprop₂.2.2.1, by omega⟩
          · exact ⟨hprop₂.2.2.2.2.1, hprop₂.2.2.2.1 trivial, hprop₂.2.1⟩)
        exact contradict_accepts_of_le_c_end hdet x y a K K' hmax (hq_ne T le_rfl)
          (((seq T).cnt : ℤ) + c_off + -segDelta seq p₁ p₂ (.cross dir true a_s T))
          (by dsimp only [c_off]; linarith [hsum_xs, hsum_nonneg, hsum_eq]) ⟨N₁ + N₂, by simpa using htot⟩ hs_sym
private theorem exists_max_of_bdd (S : Set ℕ) (B : ℕ) (hne : S.Nonempty) (hbdd : ∀ k ∈ S, k ≤ B) :
    ∃ m ∈ S, ∀ k ∈ S, k ≤ m := by
  classical
  let F : Finset ℕ := (Finset.range (B + 1)).filter (· ∈ S)
  have hF_ne : F.Nonempty := by
    obtain ⟨k, hk⟩ := hne; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd k hk)), hk⟩⟩
  exact ⟨F.max' hF_ne, (Finset.mem_filter.mp (F.max'_mem hF_ne)).2,
    fun k hk => F.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd k hk)), hk⟩)⟩

/-- **`Lemma 15` (Almagor–Cadilhac–Yeshurun 2025, `[ACY25-E1]`):**
For every deterministic two-way one-counter net `A` (`2-DOCN`) with `M = Fintype.card Q` states,
threshold `K = 2 * M + (M + 1)^(2 * (M + 1)) + 1`, letter `a : α`, and strings `x y : List α`,
if `A` does not accept `x ++ List.replicate K a ++ y`, then there exists `K' ≠ K` such that `A`
does not accept `x ++ List.replicate K' a ++ y`. -/
theorem thm_lemma15_2DOCN_pumping {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
    (A : TwoWayOCN Q α) (hdet : A.IsDeterministic) (a : α) (x y : List α)
    (hnot : ¬ A.accepts (x ++ List.replicate (pumpingThreshold Q) a ++ y)) :
    ∃ K' : ℕ, K' ≠ pumpingThreshold Q ∧ ¬ A.accepts (x ++ List.replicate K' a ++ y) := by
  classical
  rcases detTrace_dichotomy A hnot with ⟨T, seq, h0, hq_ne, hstep, hmax⟩ | ⟨seq, h0, hq_ne, hstep⟩
  · exact lemma15_finite_case hdet x y a T seq h0 hq_ne hstep hmax
  · let K := pumpingThreshold Q; let M := Fintype.card Q; have hM : 1 ≤ M := Fintype.card_pos_iff.mpr ⟨A.qinit⟩
    let L_bd := x.length; let R_bd := x.length + K + 1
    have hk_bd : R_bd = L_bd + 2 * M + (M + 1) ^ (2 * (M + 1)) + 2 := by
      dsimp [R_bd, L_bd, K, M, pumpingThreshold]; ring
    have h_gap : L_bd + 2 * M + 2 ≤ R_bd := by
      have : 1 ≤ (M + 1) ^ (2 * (M + 1)) := Nat.one_le_pow _ _ (by omega); omega
    have hR_len : R_bd < (fullTape (x ++ List.replicate K a ++ y)).length := by rw [innerTape_length]; omega
    have h_orig_inner : ∀ p, L_bd < p → ∀ hp : p < R_bd,
        (fullTape (x ++ List.replicate K a ++ y))[p]'(Nat.lt_trans hp hR_len) = .sym a :=
      fun p hp1 hp2 => innerTape_getElem_mid x y a K p hp1 hp2 _
    by_cases hmany : ∃ T : ℕ, ∃ xs : List Seg, SegChain seq L_bd R_bd M T 0 T xs ∧ M + 1 ≤ xs.countP Seg.isFullLR
    · rcases hmany with ⟨T, xs, hch, hmlr⟩
      exact pumping_of_many_LR hdet x y a K rfl seq T h0 (fun t _ => hstep t) xs hch hmlr
    · push Not at hmany
      let S_fc : Set ℕ := {k : ℕ | ∃ (T : ℕ) (xs : List Seg),
        SegChain seq L_bd R_bd M T 0 T xs ∧ xs.countP Seg.isFullCross = k}
      have hS_ne : S_fc.Nonempty := ⟨0, 0, [], rfl, rfl⟩
      have hS_bdd : ∀ k ∈ S_fc, k ≤ 2 * M + 1 := by
        rintro k ⟨T, xs, hch, rfl⟩
        have h1 : xs.countP Seg.isFullCross ≤ xs.countP Seg.isCross :=
          List.countP_mono_left (fun s _ => by cases s <;> simp [Seg.isFullCross, Seg.isCross])
        have h2 := seg_chain_LR_RL_bound (by omega) xs hch (by dsimp [L_bd]; rw [h0]; exact Nat.zero_le _)
        have h3 := hmany T xs hch; omega
      obtain ⟨k_max, ⟨T₀, xs₀, hch₀, hk_eq⟩, hk_max⟩ := exists_max_of_bdd S_fc (2 * M + 1) hS_ne hS_bdd
      obtain ⟨T_last, xs_pref, hch_pref, hfc_pref, hc_pref, hlast_prop, h_pref_stay_lt, _⟩ :=
        segChain_split_last_fullCross hch₀
      have h_pref_ns : ∀ s ∈ xs_pref, s.isSink = false := all_no_sink_of_countP_eq (by rw [hc_pref, hfc_pref])
      have hpos_l : ∀ {t₀' T'} {ys : List Seg}, SegChain seq L_bd R_bd M T' t₀' T' ys →
          ∀ a' b' d', Seg.cross d' false a' b' ∈ ys → (seq b').pos = L_bd ∨ (seq b').pos = R_bd := by
        intro t₀' T' ys hcy a' b' d' hmem; induction ys generalizing t₀' with
        | nil => cases hmem
        | cons hd tl ih =>
            rcases hcy with ⟨_, hdv, htl⟩
            exact (List.mem_cons.mp hmem).elim
              (fun h => by subst h; cases d' <;> dsimp [SegValid] at hdv <;> simp [hdv.2.2.2.2.1]) (ih htl)
      have h_side_last : (seq T_last).pos ≤ L_bd ∨ R_bd ≤ (seq T_last).pos := hlast_prop.elim
        (fun h => h ▸ Or.inl (by rw [h0]; exact Nat.zero_le _))
        (fun ⟨a_l, b_l, dir_l, hmem_l, hb_eq⟩ => (hpos_l hch_pref a_l b_l dir_l hmem_l).elim
          (fun hl => Or.inl (hb_eq ▸ hl.le)) (fun hr => Or.inr (hb_eq ▸ hr.symm.le)))
      let side : Bool := decide (R_bd ≤ (seq T_last).pos)
      have hadj : ∀ u, (seq (u + 1)).pos = (seq u).pos + 1 ∨ (seq u).pos = (seq (u + 1)).pos + 1 :=
        fun u => TwoWayOCN.step_pos_adj (hstep u)
      have h_tail_bd : ∀ t ≥ T_last, if side then R_bd - M ≤ (seq t).pos else (seq t).pos ≤ L_bd + M := fun t ht => by
        have h_start_side : if side then R_bd ≤ (seq T_last).pos else (seq T_last).pos ≤ L_bd := h_side_last.elim
          (fun hL => by simp [show side = false from decide_eq_false (by omega), hL])
          (fun hR => by simp [show side = true from decide_eq_true hR, hR])
        by_contra h_bad
        have hex_far : ∃ u, T_last ≤ u ∧ if side then (seq u).pos + M + 1 ≤ R_bd else L_bd + M + 1 ≤ (seq u).pos :=
          ⟨t, ht, by dsimp only [M, L_bd, R_bd] at *; cases hs_b : side <;>
            simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at h_bad ⊢ <;> omega⟩
        set t_far := Nat.find hex_far with htf_def; have hfar_s := Nat.find_spec hex_far; rw [← htf_def] at hfar_s
        have hstay_s : ∀ u, T_last ≤ u → u < t_far →
            if side then R_bd - M ≤ (seq u).pos else (seq u).pos ≤ L_bd + M := fun u hu1 hu2 => by
          by_contra hsm; exact Nat.find_min hex_far hu2 ⟨hu1, by
            dsimp only [M, L_bd, R_bd] at *
            cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at hsm ⊢ <;> omega⟩
        obtain ⟨t₀, ht₀1, ht₀_far, ht₀_pos, ht₀1_pos, h_past⟩ :=
          find_last_boundary_before seq L_bd R_bd M (by omega) side T_last t_far hfar_s.1
            (fun u _ _ => hadj u) h_start_side hfar_s.2 hstay_s
        have htfar_in : if side then L_bd < (seq t_far).pos else (seq t_far).pos < R_bd := by
          by_cases h_eq : T_last = t_far
          · rw [← h_eq] at hfar_s; cases hs_b : side <;>
              simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at hfar_s h_start_side ⊢ <;> omega
          · have hprev := hstay_s (t_far - 1) (by omega) (by omega); have ha := hadj (t_far - 1)
            rw [show t_far - 1 + 1 = t_far by omega] at ha
            cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at hprev ⊢ <;> omega
        by_cases hreachOpp : ∃ s, t₀ < s ∧ if side then (seq s).pos ≤ L_bd else R_bd ≤ (seq s).pos
        · set t_exit := Nat.find hreachOpp with hte_def; have hex_s := Nat.find_spec hreachOpp; rw [← hte_def] at hex_s
          have hopp_lt : ∀ u, t₀ < u → u < t_exit →
              if side then L_bd < (seq u).pos else (seq u).pos < R_bd := fun u hu1 hu2 => by
            by_contra hbad; exact Nat.find_min hreachOpp hu2 ⟨hu1, by
              cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at hbad ⊢ <;> omega⟩
          have hfar_lt_exit : t_far < t_exit := by
            by_contra hle; rcases eq_or_lt_of_le (by omega : t_exit ≤ t_far) with heq | hlt
            · rw [← heq] at htfar_in
              cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at htfar_in hex_s <;> omega
            · have := hstay_s t_exit (by omega) hlt
              cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at this hex_s <;> omega
          have hstay_v : SegValid seq L_bd R_bd M t_exit (.stay side T_last t₀) := by
            cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at h_start_side ht₀_pos hstay_s ⊢ <;>
              exact ⟨ht₀1, by omega, h_start_side, Or.inr ht₀_pos, fun u hu1 hu2 => hstay_s u hu1 (by omega)⟩
          have hcross_v := cross_seg_of_exit hdet a L_bd R_bd t_exit hR_len h_orig_inner h_gap seq side
            t_far t₀ t_exit (fun u _ _ => hstep u) ht₀_far hfar_lt_exit le_rfl
            ht₀_pos ht₀1_pos h_past hfar_s.2 hopp_lt hex_s.2
          have h_big_ch : SegChain seq L_bd R_bd M t_exit 0 t_exit
              (xs_pref ++ [.stay side T_last t₀, .cross side false t₀ t_exit]) :=
            segChain_append (segChain_widen_T (by omega : T_last ≤ t_exit) h_pref_ns h_pref_stay_lt hch_pref)
              ⟨rfl, hstay_v, ⟨rfl, hcross_v, rfl⟩⟩
          exact absurd (hk_max (k_max + 1) ⟨t_exit, _, h_big_ch,
            by simp [List.countP_append, hfc_pref, hk_eq, Seg.isFullCross]⟩) (by omega)
        · have hopp_lt : ∀ u, t₀ < u → if side then L_bd < (seq u).pos else (seq u).pos < R_bd := fun u hu1 => by
            by_contra hbad; exact hreachOpp ⟨u, hu1, by
              cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at hbad ⊢ <;> omega⟩
          have hs_in : ∀ u, t₀ < u → if side then (seq u).pos < R_bd else L_bd < (seq u).pos := fun u hu1 =>
            inner_no_return_after_reach hdet a L_bd R_bd hR_len h_orig_inner side seq t₀ t_far (max u t_far)
              (fun z _ _ => hstep z) ht₀_far (le_max_right _ _) ht₀1_pos h_past
              (fun z hz1 _ => hopp_lt z hz1) hfar_s.2 u hu1 (le_max_left _ _)
          have hbd_inf := inner_inf_bounded hdet a L_bd R_bd hR_len h_orig_inner side seq (t₀ + 1)
            (fun z _ => hstep z) (fun z hz1 => by
              have a1 := hs_in z hz1; have a2 := hopp_lt z hz1
              cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at a1 a2 <;>
                exact ⟨by omega, by omega⟩) ht₀1_pos t_far (by omega)
          cases hs_b : side <;> simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at hbd_inf hfar_s <;> omega
      let L_len := (fullTape (x ++ List.replicate K a ++ y)).length
      have h_pos_bnd : ∀ t, (seq t).pos < L_len := fun t => TwoWayOCN.steps_pos_lt
        (by rw [h0, innerTape_length]; simp) (TwoWayOCN.steps_of_seq seq (fun z _ => hstep z) (Nat.zero_le t) le_rfl)
      let pairFn : Fin (M * L_len + 1) → Q × Fin L_len := fun i =>
        ((seq (T_last + i.1)).q, ⟨(seq (T_last + i.1)).pos, h_pos_bnd _⟩)
      obtain ⟨j₁, j₂, hjne, hpeq⟩ := Fintype.exists_ne_map_eq_of_card_lt pairFn (by simp [M] : _ < Fintype.card (Fin _))
      obtain ⟨j_lo, j_hi, hjlt, hpair⟩ : ∃ j_lo j_hi : Fin (M * L_len + 1), j_lo < j_hi ∧ pairFn j_lo = pairFn j_hi :=
        (lt_or_gt_of_ne hjne).elim (fun h => ⟨j₁, j₂, h, hpeq⟩) (fun h => ⟨j₂, j₁, h, hpeq.symm⟩)
      let t₁ := T_last + j_lo.1; let t₂ := T_last + j_hi.1
      have hq₁₂ : (seq t₁).q = (seq t₂).q := congrArg Prod.fst hpair
      have hp₁₂' : (seq t₁).pos = (seq t₂).pos := congrArg Fin.val (congrArg Prod.snd hpair)
      have h_pref_cnt : xs_pref.countP Seg.isCross < 2 * (M + 1) := by
        rw [hc_pref, hk_eq]; have := hS_bdd k_max ⟨T₀, xs₀, hch₀, hk_eq⟩; omega
      obtain ⟨p₁, p₂, hp₁, hp₁₂, hp₂, hmatch⟩ := pigeonhole_crossings L_bd R_bd hk_bd seq xs_pref h_pref_cnt
      let Δ := p₂ - p₁; let K' := K + 1 * Δ; refine ⟨K', by dsimp [K', Δ]; omega, ?_⟩
      intro ⟨T', c_acc, haccRun, hc_acc⟩; obtain ⟨seq', h0', hT', hstep'⟩ := TwoWayOCN.steps_to_seq haccRun
      obtain ⟨N₀, side₀, _, _, hbd₀, hr₀⟩ := simNonSinkChain x y a K hM seq T_last (fun t _ => hstep t)
        p₁ p₂ hp₁ hp₁₂ (by omega) false 1 K' rfl (by dsimp [K']; omega) (by dsimp [K', Δ]; omega) h_orig_inner
        xs_pref false 0 hch_pref h_pref_ns hmatch (by dsimp [L_bd]; rw [h0]; exact Nat.zero_le _)
      have h_side_eq : side₀ = side := by
        cases side₀ <;> cases h_side_last with
        | inl hL => have hs' : side = false := decide_eq_false (by omega)
                    simp only [hs', Bool.false_eq_true, ↓reduceIte] at hbd₀ ⊢ <;> first | rfl | omega
        | inr hR => have hs' : side = true := decide_eq_true hR
                    simp only [hs', Bool.false_eq_true, ↓reduceIte] at hbd₀ ⊢ <;> first | rfl | omega
      subst h_side_eq; let c_off : ℤ := (1 : ℤ) * (xs_pref.map (segDelta seq p₁ p₂)).sum
      have mk_bd : ∀ u v, T_last ≤ u → u ≤ v → ∀ t, u ≤ t → t ≤ v → if side then
          x.length < (seq t).pos ∧ 0 ≤ ((seq t).pos : ℤ) + ((K' : ℤ) - (K : ℤ)) ∧
            x.length < (((seq t).pos : ℤ) + ((K' : ℤ) - (K : ℤ))).toNat
          else (seq t).pos < x.length + K' + 1 ∧ (seq t).pos < x.length + K + 1 := fun _ _ _ _ t ht1 _ => by
        have htb := h_tail_bd t (by omega)
        cases hs : side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at htb ⊢ <;>
          [refine ⟨by dsimp [K', Δ]; omega, by omega⟩; refine ⟨by omega, by omega, by omega⟩]
      have hr1' := intReachN_trans (by simpa [h0, c_off] using hr₀) (intReachN_range_transfer_side x y a K K'
        (by dsimp [K']; omega) seq T_last t₁ (by dsimp [t₁]; omega) (fun t _ _ => hstep t) side
        ((K' : ℤ) - (K : ℤ)) rfl (mk_bd T_last t₁ le_rfl (by dsimp [t₁]; omega)) c_off)
      have hr2' : IntReachN A (fullTape (x ++ List.replicate K' a ++ y)) (N₀ + (t₁ - T_last) + (t₂ - t₁))
          (A.qinit, 0, 0) ((seq t₂).q, ((seq t₂).cnt : ℤ) + c_off,
            if side then (((seq t₁).pos : ℤ) + ((K' : ℤ) - (K : ℤ))).toNat else (seq t₁).pos) := by
        simpa [hp₁₂'] using intReachN_trans hr1' (intReachN_range_transfer_side x y a K K'
          (by dsimp [K']; omega) seq t₁ t₂ (by dsimp [t₁, t₂]; omega) (fun t _ _ => hstep t) side
          ((K' : ℤ) - (K : ℤ)) rfl (mk_bd t₁ t₂ (by dsimp [t₁]; omega) (by dsimp [t₁, t₂]; omega)) c_off)
      obtain ⟨_, _, hseq1⟩ := intReachN_prefix_of_accepts hdet hc_acc seq' h0' hT' hstep' hr1'
      obtain ⟨hle2, _, hseq2⟩ := intReachN_prefix_of_accepts hdet hc_acc seq' h0' hT' hstep' hr2'
      exact no_accepting_repeat_q_pos hdet _ haccRun hc_acc seq' h0' hT' hstep'
        (by dsimp [t₁, t₂]; omega : N₀ + (t₁ - T_last) < N₀ + (t₁ - T_last) + (t₂ - t₁))
        hle2 (by rw [hseq1, hseq2]; exact hq₁₂) (by rw [hseq1, hseq2])

/-- Language-level version of `Lemma 15`: every `L ∈ 2-DOCN` has some state count `M` such that
with `K = 2 * M + (M + 1)^(2 * (M + 1)) + 1`, for all `x, y`, `x a^K y ∉ L` implies `x a^{K'} y ∉ L`
for some `K' ≠ K`. -/
theorem lemma15_in2DOCN {α : Type} [DecidableEq α] {L : Set (List α)} (hL : In2DOCN L) : ∃ (M : ℕ), 0 < M ∧
      let K := 2 * M + (M + 1) ^ (2 * (M + 1)) + 1
      ∀ (a : α) (x y : List α), x ++ List.replicate K a ++ y ∉ L → ∃ K' ≠ K, x ++ List.replicate K' a ++ y ∉ L := by
  rcases hL with ⟨Q, hFin, A, _, hdet, rfl⟩; let _ : Fintype Q := hFin; classical
  refine ⟨Fintype.card Q, Fintype.card_pos_iff.mpr ⟨A.qinit⟩, ?_⟩
  intro K a x y hnot; dsimp only [K, TwoWayOCN.language, Set.mem_ofPred_eq] at hnot ⊢
  simpa [pumpingThreshold] using thm_lemma15_2DOCN_pumping A hdet a x y hnot

end AppendixCPumping
/-! ## Section 2: `Corollary 16` Separation (`1-OCN \ 2-DOCN`, `[ACY25-E2]`) -/
section Corollary16

/-- The `Corollary 16` witness language over `Fin 3` (`0 = a`, `1 = b`, `2 = c`):
`L = { a^ℓ b^m c^n | ℓ > m ∨ m > n }`. -/
def cor16Lang : Language (Fin 3) :=
  {w | ∃ l m n : ℕ, w = List.replicate l 0 ++ List.replicate m 1 ++ List.replicate n 2 ∧ (m < l ∨ n < m)}
private theorem cor16_counts (l m n : ℕ) :
    let w := List.replicate l (0 : Fin 3) ++ List.replicate m 1 ++ List.replicate n 2
    w.count 0 = l ∧ w.count 1 = m ∧ w.count 2 = n := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [List.count_append, List.count_replicate]
private def u0 : Fin 1 → ℤ := fun _ => 0
private def u1 : Fin 1 → ℤ := fun _ => 1
private def um1 : Fin 1 → ℤ := fun _ => -1

/-- Explicit `6`-state `0`-`ε` `1-OCN` (`[ACY25-E2]`) recognizing `cor16Lang`:
state `0` reads `a^*` at counter `0` and nondeterministically enters Branch 1 (`ℓ > m`, states `1–3`)
on an initial `a` or Branch 2 (`m > n`, states `4–5`) on an initial `b`. -/
noncomputable def cor16Net : CounterNet (Fin 3) (Fin 6) 1 where
  init := {0}; final := {1, 2, 3, 4, 5}
  trans := {(0, 0, u0, 1), (1, 0, u1, 1), (1, 1, um1, 2), (2, 1, um1, 2), (1, 2, u0, 3), (2, 2, u0, 3),
    (3, 2, u0, 3), (0, 0, u0, 0), (0, 1, u0, 4), (4, 1, u1, 4), (4, 2, um1, 5), (5, 2, um1, 5)}
private def Cor16Inv : Fin 6 → ℕ → List (Fin 3) → Prop
  | 0, c, w => c = 0 → ∃ l m n, w = List.replicate l 0 ++ List.replicate m 1 ++ List.replicate n 2 ∧ (m < l ∨ n < m)
  | 1, c, w => ∃ l m n, w = List.replicate l 0 ++ List.replicate m 1 ++ List.replicate n 2 ∧ m ≤ l + c
  | 2, c, w => ∃ m n, w = List.replicate m 1 ++ List.replicate n 2 ∧ m ≤ c
  | 3, _, w => ∃ n, w = List.replicate n 2
  | 4, c, w => ∃ m n, w = List.replicate m 1 ++ List.replicate n 2 ∧ n ≤ m + c
  | 5, c, w => ∃ n, w = List.replicate n 2 ∧ n ≤ c
private theorem cor16_inv_of_isRun {w : List (Fin 3)} {cfgs : List (Fin 6 × (Fin 1 → ℕ))}
    (hrun : cor16Net.IsRun w cfgs) : ∀ p u qf vf, cfgs.head? = some (p, u) → cfgs.getLast? = some (qf, vf) →
      qf ∈ cor16Net.final → Cor16Inv p (u 0) w := by
  induction hrun with
  | single c =>
      intro p u qf vf hh hl hfin; simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
      rcases c with ⟨c_q, _⟩; rcases Prod.mk.inj hh with ⟨rfl, rfl⟩; rcases Prod.mk.inj hl with ⟨rfl, rfl⟩
      fin_cases c_q <;> [exact absurd hfin (by decide); exact ⟨0, 0, 0, rfl, Nat.zero_le _⟩;
        exact ⟨0, 0, rfl, Nat.zero_le _⟩; exact ⟨0, rfl⟩;
        exact ⟨0, 0, rfl, Nat.zero_le _⟩; exact ⟨0, rfl, Nat.zero_le _⟩]
  | @step w' cfgs' p q u v σ hδ hsub ih =>
      intro p₀ u₀ qf vf hh hl hfin; simp only [List.head?_cons, Option.some.injEq] at hh
      rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
      have hsubInv := ih q v qf vf rfl (by simpa [List.getLast?_cons_cons] using hl) hfin; have hmem := hδ
      simp only [cor16Net, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      have mkV : ∀ e : ℤ, CounterNet.vecDiff v u = (fun _ => e) → (v 0 : ℤ) = (u 0 : ℤ) + e := fun e h => by
        have h0 := congrFun h 0; dsimp [CounterNet.vecDiff] at h0; omega
      rcases hmem with ⟨rfl, rfl, he, rfl⟩ | ⟨rfl, rfl, he, rfl⟩ | ⟨rfl, rfl, he, rfl⟩ | ⟨rfl, rfl, he, rfl⟩ |
        ⟨rfl, rfl, he, rfl⟩ | ⟨rfl, rfl, he, rfl⟩ | ⟨rfl, rfl, he, rfl⟩ | ⟨rfl, rfl, he, rfl⟩ |
        ⟨rfl, rfl, he, rfl⟩ | ⟨rfl, rfl, he, rfl⟩ | ⟨rfl, rfl, he, rfl⟩ | ⟨rfl, rfl, he, rfl⟩
      · have hv := mkV 0 he; intro hu0; rw [show v 0 = 0 by omega] at hsubInv
        obtain ⟨l, m, n, rfl, _⟩ := hsubInv; exact ⟨l + 1, m, n, by simp [List.replicate_succ], Or.inl (by omega)⟩
      · have hv := mkV 1 he; obtain ⟨l, m, n, rfl, _⟩ := hsubInv
        exact ⟨l + 1, m, n, by simp [List.replicate_succ], by omega⟩
      · have hv := mkV (-1) he; obtain ⟨m, n, rfl, _⟩ := hsubInv
        exact ⟨0, m + 1, n, by simp [List.replicate_succ], by omega⟩
      · have hv := mkV (-1) he; obtain ⟨m, n, rfl, _⟩ := hsubInv
        exact ⟨m + 1, n, by simp [List.replicate_succ], by omega⟩
      · have hv := mkV 0 he; obtain ⟨n, rfl⟩ := hsubInv
        exact ⟨0, 0, n + 1, by simp [List.replicate_succ], Nat.zero_le _⟩
      · have hv := mkV 0 he; obtain ⟨n, rfl⟩ := hsubInv; exact ⟨0, n + 1, by simp [List.replicate_succ], Nat.zero_le _⟩
      · have hv := mkV 0 he; obtain ⟨n, rfl⟩ := hsubInv; exact ⟨n + 1, by simp [List.replicate_succ]⟩
      · have hv := mkV 0 he; intro hu0; obtain ⟨l, m, n, rfl, h⟩ := hsubInv (by omega)
        exact ⟨l + 1, m, n, by simp [List.replicate_succ], h.elim (fun _ => Or.inl (by omega)) Or.inr⟩
      · have hv := mkV 0 he; intro hu0; rw [show v 0 = 0 by omega] at hsubInv
        obtain ⟨m, n, rfl, _⟩ := hsubInv; exact ⟨0, m + 1, n, by simp [List.replicate_succ], Or.inr (by omega)⟩
      · have hv := mkV 1 he; obtain ⟨m, n, rfl, _⟩ := hsubInv; exact ⟨m + 1, n, by simp [List.replicate_succ], by omega⟩
      · have hv := mkV (-1) he; obtain ⟨n, rfl, _⟩ := hsubInv; exact ⟨0, n + 1, by simp [List.replicate_succ], by omega⟩
      · have hv := mkV (-1) he; obtain ⟨n, rfl, _⟩ := hsubInv; exact ⟨n + 1, by simp [List.replicate_succ], by omega⟩
private abbrev Cor16Tail (w : List (Fin 3)) (q : Fin 6) (c : ℕ) : Prop :=
  ∃ cfgs, cor16Net.IsRun w ((q, fun _ => c) :: cfgs) ∧
    ∃ qf vf, ((q, fun _ => c) :: cfgs).getLast? = some (qf, vf) ∧ qf ∈ cor16Net.final
private theorem cor16_end (q : Fin 6) (c : ℕ) (hq : q ∈ cor16Net.final) : Cor16Tail [] q c :=
  ⟨[], .single _, q, _, rfl, hq⟩
private theorem cor16_step_run {p q : Fin 6} {σ : Fin 3} (δ : ℤ) {c c' : ℕ}
    (hmem : (p, σ, fun _ => δ, q) ∈ cor16Net.trans) (hδ : (c' : ℤ) = (c : ℤ) + δ)
    {w : List (Fin 3)} (ht : Cor16Tail w q c') : Cor16Tail (σ :: w) p c := by
  obtain ⟨cfgs, hrun, qf, vf, hl, hfin⟩ := ht
  have hdiff : CounterNet.vecDiff (k := 1) (fun _ => c') (fun _ => c) = fun _ => δ :=
    funext fun _ => by simp only [CounterNet.vecDiff]; omega
  exact ⟨(q, fun _ => c') :: cfgs, .step (hdiff ▸ hmem) hrun, qf, vf, by simpa [List.getLast?_cons_cons] using hl, hfin⟩
private theorem cor16_loop {q : Fin 6} {σ : Fin 3} {δ : ℤ} (hmem : (q, σ, fun _ => δ, q) ∈ cor16Net.trans) :
    ∀ k c : ℕ, (0 : ℤ) ≤ (c : ℤ) + (k : ℤ) * δ → ∀ {w},
      Cor16Tail w q ((c : ℤ) + (k : ℤ) * δ).toNat → Cor16Tail (List.replicate k σ ++ w) q c
  | 0, c, _, w, ht => by simpa using ht
  | k + 1, c, hk, w, ht => by
      have hmul : ((k + 1 : ℕ) : ℤ) * δ = δ + (k : ℤ) * δ := by push_cast; ring
      have hc1 : (0 : ℤ) ≤ (c : ℤ) + δ := (le_or_gt δ 0).elim
        (fun hle => by rw [hmul] at hk; have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hle; omega)
        (fun _ => by omega)
      let c1 := ((c : ℤ) + δ).toNat
      have hc_eq : ((c1 : ℤ) + (k : ℤ) * δ).toNat = ((c : ℤ) + ((k + 1 : ℕ) : ℤ) * δ).toNat := by
        dsimp [c1]; rw [Int.toNat_of_nonneg hc1]; congr 1; ring
      have hk1 : (0 : ℤ) ≤ (c1 : ℤ) + (k : ℤ) * δ := by dsimp [c1]; rw [Int.toNat_of_nonneg hc1]; rw [hmul] at hk; omega
      rw [List.replicate_succ, List.cons_append]
      exact cor16_step_run δ hmem (by dsimp [c1]; omega) (cor16_loop hmem k c1 hk1 (hc_eq ▸ ht))
private theorem cor16_run_branch1 (l' m n : ℕ) (hml : m ≤ l') :
    Cor16Tail (List.replicate (l' + 1) 0 ++ List.replicate m 1 ++ List.replicate n 2) 0 0 := by
  have h2tail : ∀ (q : Fin 6) (c : ℕ), q ∈ cor16Net.final → (q, 2, fun _ => (0 : ℤ), 3) ∈ cor16Net.trans →
      Cor16Tail (List.replicate n 2) q c := fun q c hqf htr => by
    cases n with | zero => exact cor16_end q c hqf | succ n' =>
      exact cor16_step_run (q := 3) 0 htr rfl (by simpa [List.append_nil] using
        (cor16_loop (q := 3) (σ := 2) (δ := 0) (by decide) n' c (by omega) (w := []) (cor16_end 3 c (by decide))))
  have h1 : Cor16Tail (List.replicate m 1 ++ List.replicate n 2) 1 l' := by
    cases m with | zero => exact h2tail 1 l' (by decide) (by decide) | succ m' =>
      rw [List.replicate_succ, List.cons_append]
      exact cor16_step_run (q := 2) (c' := l' - 1) (-1) (by decide) (by omega) (by simpa [List.append_nil] using
        (cor16_loop (q := 2) (σ := 1) (δ := -1) (by decide) m' (l' - 1)
          (by rw [mul_neg_one]; omega) (h2tail 2 _ (by decide) (by decide))))
  rw [List.replicate_succ, List.cons_append]
  exact cor16_step_run (q := 1) (c' := 0) 0 (by decide) rfl (by simpa [List.append_assoc] using
    (cor16_loop (q := 1) (σ := 0) (δ := 1) (by decide) l' 0 (by rw [mul_one]; omega)
      (by rw [Nat.cast_zero, show ((0 : ℤ) + (l' : ℤ) * 1).toNat = l' by rw [mul_one]; omega]; exact h1)))
private theorem cor16_run_branch2 (l m' n : ℕ) (hnm : n ≤ m') :
    Cor16Tail (List.replicate l 0 ++ List.replicate (m' + 1) 1 ++ List.replicate n 2) 0 0 := by
  have h4 : Cor16Tail (List.replicate n 2) 4 m' := by
    cases n with | zero => exact cor16_end 4 m' (by decide) | succ n' =>
      exact cor16_step_run (q := 5) (c' := m' - 1) (-1) (by decide) (by omega) (by simpa [List.append_nil] using
        (cor16_loop (q := 5) (σ := 2) (δ := -1) (by decide) n' (m' - 1)
          (by rw [mul_neg_one]; omega) (w := []) (cor16_end 5 _ (by decide))))
  have h04 : Cor16Tail (List.replicate (m' + 1) 1 ++ List.replicate n 2) 0 0 := by
    rw [List.replicate_succ, List.cons_append]
    exact cor16_step_run (q := 4) (c' := 0) 0 (by decide) rfl
      (cor16_loop (q := 4) (σ := 1) (δ := 1) (by decide) m' 0 (by rw [mul_one]; omega)
        (by rw [Nat.cast_zero, show ((0 : ℤ) + (m' : ℤ) * 1).toNat = m' by rw [mul_one]; omega]; exact h4))
  simpa [List.append_assoc] using cor16_loop (q := 0) (σ := 0) (δ := 0) (by decide) l 0 (by omega) (by simpa using h04)

/-- Exact language characterization for `cor16Net`: `cor16Net.language = cor16Lang`. -/
theorem cor16Net_language : cor16Net.language = cor16Lang := by
  ext w; constructor
  · rintro ⟨cfgs, hrun, ⟨q₀, v₀, hh, hinit, rfl⟩, ⟨qf, vf, hl, hfin⟩⟩
    obtain rfl : q₀ = 0 := by simpa [cor16Net] using hinit
    exact cor16_inv_of_isRun hrun 0 0 qf vf hh hl hfin rfl
  · rintro ⟨l, m, n, rfl, hm | hn⟩
    · cases l with | zero => omega | succ l' =>
      obtain ⟨_, hr, qf, vf, hl, hfin⟩ := cor16_run_branch1 l' m n (by omega)
      exact ⟨_, hr, ⟨0, fun _ => 0, rfl, by decide, rfl⟩, ⟨qf, vf, hl, hfin⟩⟩
    · cases m with | zero => omega | succ m' =>
      obtain ⟨_, hr, qf, vf, hl, hfin⟩ := cor16_run_branch2 l m' n (by omega)
      exact ⟨_, hr, ⟨0, fun _ => 0, rfl, by decide, rfl⟩, ⟨qf, vf, hl, hfin⟩⟩
private noncomputable def simNet {α Q : Type} [Finite α] [Fintype Q] (A : CounterNet α Q 1) :
    TwoWayOCN (Q ⊕ Bool) α where
  qinit := .inr false; qacc := .inr true
  trans := (A.init.toList.map fun q₀ => (.inr false, .leftEnd, 0, .R, .inl q₀)) ++
    (A.trans.toList.map fun t => (.inl t.1, .sym t.2.1, t.2.2.1 0, .R, .inl t.2.2.2)) ++
    (A.final.toList.map fun qf => (.inl qf, .rightEnd, 0, .L, .inr true))
private theorem simNet_isWellFormed {α Q : Type} [Finite α] [Fintype Q] (A : CounterNet α Q 1) :
    (simNet A).IsWellFormed := by
  intro q σ e d q' hmem; simp only [simNet, List.mem_append, List.mem_map] at hmem
  rcases hmem with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> simp only [Prod.mk.injEq] at h <;>
    rcases h with ⟨_, rfl, _, rfl, _⟩ <;> simp
private theorem simNet_isSweeping {α Q : Type} [Finite α] [Fintype Q] (A : CounterNet α Q 1) :
    (simNet A).IsSweeping := by
  apply TwoWayOCN.isSweeping_of_no_interior_turn
  intro q₁ σ₁ e₁ d₁ q₂ σ₂ e₂ d₂ q₃ h₁ h₂ hd; simp only [simNet, List.mem_append, List.mem_map] at h₁ h₂
  rcases h₂ with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> simp only [Prod.mk.injEq] at h
  · rcases h with ⟨_, rfl, _, _, _⟩; exact Or.inl rfl
  · rcases h with ⟨hq₂, _, _, hd₂, _⟩; subst hd₂
    rcases h₁ with (⟨_, _, h'⟩ | ⟨_, _, h'⟩) | ⟨_, _, h'⟩ <;> simp only [Prod.mk.injEq] at h' <;>
      rcases h' with ⟨_, _, _, h1, h2⟩ <;>
      first | (subst h1; exact absurd rfl hd) | exact absurd (hq₂.trans h2.symm) (by simp)
  · rcases h with ⟨_, rfl, _, _, _⟩; exact Or.inr rfl
private theorem simNet_steps_of_isRun {α Q : Type} [Finite α] [Fintype Q] (A : CounterNet α Q 1) (w₀ : List α) :
    ∀ {w' : List α} {cfgs : List (Q × (Fin 1 → ℕ))}, A.IsRun w' cfgs →
      ∀ (p : Q) (v : Fin 1 → ℕ) (rest : List (Q × (Fin 1 → ℕ))), cfgs = (p, v) :: rest →
      ∀ (i : ℕ), i ≤ w₀.length → w' = w₀.drop i → ∀ qf vf, cfgs.getLast? = some (qf, vf) → qf ∈ A.final →
        ∃ m, (simNet A).Steps (fullTape w₀) m ⟨.inl p, v 0, i + 1⟩ ⟨.inr true, vf 0, w₀.length⟩ := by
  intro w' cfgs hrun; induction hrun with
  | single c =>
      intro p v rest hc i hi hw qf vf hl hfin; simp only [List.cons.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      have hlen : i = w₀.length := by have := congrArg List.length hw; simp [List.length_drop] at this; omega
      subst hlen; simp only [List.getLast?_singleton, Option.some.injEq] at hl; rcases Prod.mk.inj hl with ⟨rfl, rfl⟩
      refine ⟨1, .step ⟨by simp [simNet], by simp, 0, .L, ?_, by simp, by simp [movePos]⟩ (.refl _)⟩
      rw [myFullTape_getElem_rightEnd w₀ _ (by simp) rfl]; simp only [simNet, List.mem_append, List.mem_map]
      exact Or.inr ⟨p, Finset.mem_toList.mpr hfin, rfl⟩
  | @step w'' cfgs' p₀ q₀ u₀ v₀ σ hδ hsub ih =>
      intro p v rest hc i hi hw qf vf hl hfin; simp only [List.cons.injEq] at hc
      rcases hc with ⟨hc1, rfl⟩; rcases Prod.mk.inj hc1 with ⟨rfl, rfl⟩
      have hlen : i < w₀.length := by
        by_contra hge; have : w₀.drop i = [] := List.drop_eq_nil_iff.mpr (by omega); rw [this] at hw; cases hw
      rw [List.drop_eq_getElem_cons hlen, List.cons.injEq] at hw; rcases hw with ⟨rfl, hw''⟩
      obtain ⟨m, hm⟩ := ih q₀ v₀ cfgs' rfl (i + 1) hlen hw'' qf vf (by simpa [List.getLast?_cons_cons] using hl) hfin
      have htr : ((.inl p₀ : Q ⊕ Bool), (fullTape w₀)[i + 1]'(by simp; omega), CounterNet.vecDiff v₀ u₀ 0, .R,
          .inl q₀) ∈ (simNet A).trans := by
        rw [myFullTape_getElem_succ w₀ hlen (by simp; omega)]; simp only [simNet, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨(p₀, w₀[i]'hlen, CounterNet.vecDiff v₀ u₀, q₀), Finset.mem_toList.mpr hδ, rfl⟩)
      exact ⟨m + 1, .step ⟨by simp [simNet], by simp; omega, CounterNet.vecDiff v₀ u₀ 0, .R, htr,
        by dsimp [CounterNet.vecDiff]; omega, by simp [movePos]; omega⟩ hm⟩
private theorem simNet_isRun_of_steps {α Q : Type} [Finite α] [Fintype Q] (A : CounterNet α Q 1) (w : List α) :
    ∀ (m : ℕ) (p : Q) (c c_acc : OCNCfg (Q ⊕ Bool)), c.q = .inl p → 1 ≤ c.pos → c.pos ≤ w.length + 1 →
      (simNet A).Steps (fullTape w) m c c_acc → c_acc.q = .inr true →
      ∃ cfgs, A.IsRun (w.drop (c.pos - 1)) ((p, fun _ => c.cnt) :: cfgs) ∧
        ∃ qf vf, ((p, fun _ => c.cnt) :: cfgs).getLast? = some (qf, vf) ∧ qf ∈ A.final := by
  intro m; induction m with
  | zero => intro p c c_acc hq _ _ hs hacc; cases hs; exact absurd (hq.symm.trans hacc) (by simp)
  | succ m ih =>
      intro p c c_acc hq hpos1 hpos2 hs hacc; cases hs with
      | @step _ _ c₂ _ hst hrest =>
          rcases hst with ⟨_, hp, e, d, htr, he, hmv⟩; simp only [simNet, List.mem_append, List.mem_map] at htr
          rcases htr with (⟨q₀, _, ht⟩ | ⟨t, htmem, ht⟩) | ⟨qf, hqfin, ht⟩ <;> simp only [Prod.mk.injEq] at ht
          · exact absurd (hq.symm.trans ht.1.symm) (by simp)
          · rcases ht with ⟨hq1, hsym, he_eq, hd, hq2⟩
            have hp0 : c.pos ≠ 0 := fun h0 => by
              have hz := (fullTape_getElem_leftEnd_iff w hp).mpr h0; rw [hz] at hsym; cases hsym
            have hpn : c.pos ≠ w.length + 1 := fun hn => by
              rw [myFullTape_getElem_rightEnd w c.pos hp hn] at hsym; cases hsym
            have hi : c.pos - 1 < w.length := by omega
            have hsym_eq := myFullTape_getElem_succ w hi (by omega); have hpos_eq : c.pos - 1 + 1 = c.pos := by omega
            simp only [hpos_eq] at hsym_eq; rw [hsym_eq, TapeSym.sym.injEq] at hsym
            have hpos2_eq : c₂.pos = c.pos + 1 := by
              rw [← hd] at hmv
              simp only [movePos, show c.pos + 1 < (fullTape w).length by simp; omega, ↓reduceIte] at hmv
              exact (Option.some.inj hmv).symm
            have htmem' : (p, w[c.pos - 1]'hi, t.2.2.1, t.2.2.2) ∈ A.trans := by
              rw [Sum.inl.inj (hq.symm.trans hq1.symm), hsym.symm]; exact Finset.mem_toList.mp htmem
            obtain ⟨cfgs, hrun, qf, vf, hl, hfin⟩ := ih t.2.2.2 c₂ c_acc hq2.symm (by omega) (by omega) hrest hacc
            rw [show c₂.pos - 1 = c.pos - 1 + 1 by omega] at hrun
            have hdiff : CounterNet.vecDiff (fun _ => c₂.cnt) (fun _ => c.cnt) = t.2.2.1 := by
              funext j; fin_cases j; change (c₂.cnt : ℤ) - (c.cnt : ℤ) = t.2.2.1 0; rw [he_eq]; omega
            refine ⟨(t.2.2.2, fun _ => c₂.cnt) :: cfgs, ?_, qf, vf, by simpa [List.getLast?_cons_cons] using hl, hfin⟩
            rw [List.drop_eq_getElem_cons hi]; exact .step (hdiff ▸ htmem') hrun
          · rcases ht with ⟨hq1, hsym, _, _, _⟩; have hpf : p = qf := Sum.inl.inj (hq.symm.trans hq1.symm)
            have hlast := (fullTape_getElem_rightEnd_iff w hp).mp hsym.symm
            rw [List.drop_eq_nil_iff.mpr (by simp at hlast; omega)]
            exact ⟨[], .single _, p, fun _ => c.cnt, rfl, hpf ▸ Finset.mem_toList.mp hqfin⟩

/-- Every `1-OCN` language is recognized by a sweeping `2-OCN` (`1-OCN ⊆ Sweeping 2-OCN`). -/
theorem in1OCN_subset_inSweeping2OCN {α : Type} [Finite α] {L : Language α} (h : InKCN 1 L) : InSweeping2OCN L := by
  rcases h with ⟨Q, hFin, A, rfl⟩; let _ : Fintype Q := hFin
  refine ⟨Q ⊕ Bool, inferInstance, simNet A, simNet_isWellFormed A, simNet_isSweeping A, ?_⟩
  ext w; constructor
  · rintro ⟨m, c_acc, hsteps, hacc⟩; cases hsteps with
    | refl => exact absurd hacc (by simp [simNet])
    | @step _ _ c₂ _ hst hrest =>
        rcases hst with ⟨_, hp, e, d, htr, he, hmv⟩; simp only [simNet, List.mem_append, List.mem_map] at htr
        rcases htr with (⟨q₀, hq0, ht⟩ | ⟨_, _, ht⟩) | ⟨_, _, ht⟩ <;> simp only [Prod.mk.injEq] at ht
        · rcases ht with ⟨_, _, he0, hd, hq2⟩
          have hcnt : c₂.cnt = 0 := by rw [← he0] at he; dsimp only at he; omega
          have hpos2 : c₂.pos = 1 := by
            rw [← hd] at hmv; simp only [movePos, show 0 + 1 < (fullTape w).length by simp, ↓reduceIte] at hmv
            exact (Option.some.inj hmv).symm
          obtain ⟨cfgs, hrun, qf, vf, hl, hfin⟩ :=
            simNet_isRun_of_steps A w _ q₀ c₂ c_acc hq2.symm (by omega) (by omega) hrest hacc
          rw [show c₂.pos - 1 = 0 by omega, List.drop_zero] at hrun
          exact ⟨(q₀, fun _ => c₂.cnt) :: cfgs, hrun,
            ⟨q₀, fun _ => c₂.cnt, rfl, Finset.mem_toList.mp hq0, by funext j; simp [hcnt]⟩, ⟨qf, vf, hl, hfin⟩⟩
        · exact absurd ht.1 (by simp)
        · exact absurd ht.1 (by simp)
  · rintro ⟨cfgs, hrun, ⟨q₀, v₀, hh, hinit, rfl⟩, ⟨qf, vf, hl, hfin⟩⟩
    cases cfgs with | nil => cases hh | cons hd tl =>
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      obtain ⟨m, hm⟩ := simNet_steps_of_isRun A w hrun q₀ 0 tl rfl 0 (Nat.zero_le _) rfl qf vf hl hfin
      have hst0 : (simNet A).Step (fullTape w) ⟨.inr false, 0, 0⟩ ⟨.inl q₀, 0, 1⟩ :=
        ⟨by simp [simNet], by simp, 0, .R, by
          rw [show (fullTape w)[0]'(by simp) = .leftEnd by simp [fullTape, prefixTape]]
          simp only [simNet, List.mem_append, List.mem_map]
          exact Or.inl (Or.inl ⟨q₀, Finset.mem_toList.mpr hinit, rfl⟩),
          by simp, by simp [movePos]⟩
      exact ⟨m + 1, ⟨.inr true, vf 0, w.length⟩, .step hst0 hm, rfl⟩

/-- **`Corollary 16` (`[ACY25-E2]`):** `cor16Lang ∉ 2-DOCN`, proved via `Lemma 15` on `a^K b^K c^K`
pumped at the middle block `b`. -/
theorem cor16Lang_not_in_2DOCN : ¬ In2DOCN cor16Lang := by
  intro h2d; obtain ⟨M, _, hK⟩ := lemma15_in2DOCN h2d; let K := 2 * M + (M + 1) ^ (2 * (M + 1)) + 1
  obtain ⟨K', hne, hnot'⟩ := hK (1 : Fin 3) (List.replicate K 0) (List.replicate K 2) fun ⟨l, m, n, heq, hlt⟩ => by
    have hc1 := cor16_counts K K K; have hc2 := cor16_counts l m n; rw [heq] at hc1; omega
  exact hnot' ⟨K, K', K, rfl, by omega⟩

/-- Strict separation (`Corollary 16`): `1-OCN \ 2-DOCN` (and hence `Sweeping 2-OCN \ 2-DOCN`) is
nonempty, witnessed by `cor16Lang`. -/
theorem cor16_1OCN_not_subset_2DOCN : ∃ (L : Language (Fin 3)), InKCN 1 L ∧ InSweeping2OCN L ∧ ¬ In2DOCN L :=
  ⟨cor16Lang, ⟨Fin 6, inferInstance, cor16Net, cor16Net_language⟩,
    in1OCN_subset_inSweeping2OCN ⟨Fin 6, inferInstance, cor16Net, cor16Net_language⟩, cor16Lang_not_in_2DOCN⟩

end Corollary16
/-! ## Section 3: `Proposition 12` Sweeping `2-DOCN` Nonsemilinearity -/
section Proposition12

/-- Four-letter alphabet `{c, #, a, b}` for `Proposition 12`. -/
inductive Prop12Sym | c | hash | a | b deriving DecidableEq
private def prop12ToFin : Prop12Sym → Fin 4 | .c => 0 | .hash => 1 | .a => 2 | .b => 3
private def finToProp12 : Fin 4 → Prop12Sym | ⟨0, _⟩ => .c | ⟨1, _⟩ => .hash | ⟨2, _⟩ => .a | ⟨3, _⟩ => .b
/-- Equivalence between `Prop12Sym` and `Fin 4`. -/
def prop12SymEquivFin4 : Prop12Sym ≃ Fin 4 :=
  ⟨prop12ToFin, finToProp12, fun s => by cases s <;> rfl, fun i => by fin_cases i <;> rfl⟩
instance : Fintype Prop12Sym := Fintype.ofEquiv (Fin 4) prop12SymEquivFin4.symm
/-- Dyck prefix balance `bal + #a - #b ≥ 0` over `{a, b}` (`P`). -/
def dyckPref : ℕ → List Prop12Sym → Prop
  | _, [] => True | k, .a :: xs => dyckPref (k + 1) xs
  | k, .b :: xs => 0 < k ∧ dyckPref (k - 1) xs | _, _ :: _ => False
/-- Dyck co-prefix balance `bal + #b - #a ≥ 0` over `{a, b}` (`P'`). -/
def dyckCoPref : ℕ → List Prop12Sym → Prop
  | _, [] => True | k, .b :: xs => dyckCoPref (k + 1) xs
  | k, .a :: xs => 0 < k ∧ dyckCoPref (k - 1) xs | _, _ :: _ => False
/-- Encodes block lengths `[(r₁, s₁), ..., (rₖ, sₖ)]` as `a^{r₁} b^{s₁} ... a^{rₖ} b^{sₖ}`. -/
def prop12BlockWord : List (ℕ × ℕ) → List Prop12Sym
  | [] => [] | (r, s) :: rest => List.replicate r .a ++ List.replicate s .b ++ prop12BlockWord rest
/-- Body predicate for `Proposition 12` (`w ∈ P ∩ a^* P' ∩ a^n (b^+ a^+)^{n-1} b^n`, `n ≥ 1`). -/
def Prop12Body (n : ℕ) (w : List Prop12Sym) : Prop :=
  0 < n ∧ dyckPref 0 w ∧ (∃ u v, w = u ++ v ∧ (∀ s ∈ u, s = .a) ∧ dyckCoPref 0 v) ∧
    ∃ bs : List (ℕ × ℕ), bs.length = n ∧ (∀ p ∈ bs, 0 < p.1 ∧ 0 < p.2) ∧
      (∃ b₀ ∈ bs.head?, b₀.1 = n) ∧ (∃ bₙ ∈ bs.getLast?, bₙ.2 = n) ∧ w = prop12BlockWord bs
/-- **`Proposition 12` language:** `L = { c^n # w | n ≥ 1, Prop12Body n w }`. -/
def prop12Lang : Language Prop12Sym :=
  {x | ∃ n w, 0 < n ∧ x = List.replicate n .c ++ [.hash] ++ w ∧ Prop12Body n w}

private def abPref (cPos cNeg : Prop12Sym) : ℕ → List Prop12Sym → Prop
  | _, [] => True
  | k, x :: xs => if x = cPos then abPref cPos cNeg (k + 1) xs
      else if x = cNeg then 0 < k ∧ abPref cPos cNeg (k - 1) xs else False
private theorem dyckPref_eq_abPref : ∀ u k, dyckPref k u ↔ abPref .a .b k u
  | [], _ => Iff.rfl | x :: xs, k => by cases x <;> simp [dyckPref, abPref, dyckPref_eq_abPref xs]
private theorem dyckCoPref_eq_abPref : ∀ u k, dyckCoPref k u ↔ abPref .b .a k u
  | [], _ => Iff.rfl | x :: xs, k => by cases x <;> simp [dyckCoPref, abPref, dyckCoPref_eq_abPref xs]

private theorem abPref_iff (cPos cNeg : Prop12Sym) (hne : cPos ≠ cNeg) :
    ∀ u k, abPref cPos cNeg k u ↔ (∀ s ∈ u, s = cPos ∨ s = cNeg) ∧ ∀ p s, u = p ++ s → p.count cNeg ≤ k + p.count cPos
  | [], _ => ⟨fun _ => ⟨by simp, fun p _ h => by cases p with | nil => simp | cons => cases h⟩, fun _ => trivial⟩
  | x :: xs, k => by
      have ih := abPref_iff cPos cNeg hne xs; have _ := hne.symm
      by_cases hx1 : x = cPos
      · subst x; simp only [abPref, ↓reduceIte, ih (k + 1)]
        refine ⟨fun ⟨ha, hb⟩ => ⟨fun s hs => (List.mem_cons.mp hs).elim Or.inl (ha s), fun p s hp => by
            cases p with | nil => simp | cons y p' =>
              simp only [List.cons_append, List.cons.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
              have := hb p' s rfl; simp only [List.count_cons, beq_iff_eq] at this ⊢
              split_ifs at * <;> first | contradiction | omega⟩,
          fun ⟨ha, hb⟩ => ⟨fun s hs => ha s (List.mem_cons_of_mem _ hs), fun p s hp => by
            have := hb (cPos :: p) s (by rw [hp]; rfl); simp only [List.count_cons, beq_iff_eq] at this
            split_ifs at * <;> first | contradiction | omega⟩⟩
      · by_cases hx2 : x = cNeg
        · subst x; simp only [abPref, hx1, ↓reduceIte, ih (k - 1)]
          refine ⟨fun ⟨hk, ha, hb⟩ => ⟨fun s hs => (List.mem_cons.mp hs).elim Or.inr (ha s), fun p s hp => by
              cases p with | nil => simp | cons y p' =>
                simp only [List.cons_append, List.cons.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
                have := hb p' s rfl; simp only [List.count_cons, beq_iff_eq] at this ⊢
                split_ifs at * <;> first | contradiction | omega⟩,
            fun ⟨ha, hb⟩ => ⟨by
              have := hb [cNeg] xs rfl; simp only [List.count_cons, List.count_nil, beq_iff_eq] at this
              split_ifs at * <;> first | contradiction | omega,
              fun s hs => ha s (List.mem_cons_of_mem _ hs), fun p s hp => by
              have := hb (cNeg :: p) s (by rw [hp]; rfl); simp only [List.count_cons, beq_iff_eq] at this
              split_ifs at * <;> first | contradiction | omega⟩⟩
        · simp only [abPref, hx1, hx2, ↓reduceIte, false_iff]
          rintro ⟨ha, _⟩; rcases ha x List.mem_cons_self with h | h <;> contradiction
private theorem abPref_rep_pos (cPos cNeg : Prop12Sym) : ∀ m k xs,
    abPref cPos cNeg k (List.replicate m cPos ++ xs) ↔ abPref cPos cNeg (k + m) xs
  | 0, k, xs => by simp
  | m + 1, k, xs => by
      simp only [List.replicate_succ, List.cons_append, abPref, ↓reduceIte, abPref_rep_pos cPos cNeg m (k + 1) xs,
        show k + 1 + m = k + (m + 1) by omega]
private theorem abPref_rep_neg (cPos cNeg : Prop12Sym) (hne : cPos ≠ cNeg) : ∀ m k xs,
    abPref cPos cNeg (k + m) (List.replicate m cNeg ++ xs) ↔ abPref cPos cNeg k xs
  | 0, k, xs => by simp
  | m + 1, k, xs => by
      simp only [List.replicate_succ, List.cons_append, abPref, hne.symm, ↓reduceIte,
        show k + (m + 1) - 1 = k + m by omega, abPref_rep_neg cPos cNeg hne m k xs]
      exact ⟨(·.2), fun h => ⟨by omega, h⟩⟩
private theorem prop12BlockWord_append (bs₁ bs₂ : List (ℕ × ℕ)) :
    prop12BlockWord (bs₁ ++ bs₂) = prop12BlockWord bs₁ ++ prop12BlockWord bs₂ := by
  induction bs₁ with | nil => rfl | cons p _ ih => simp [prop12BlockWord, ih, List.append_assoc]
private def sumR (bs : List (ℕ × ℕ)) : ℕ := (bs.map Prod.fst).sum
private def sumS (bs : List (ℕ × ℕ)) : ℕ := (bs.map Prod.snd).sum
private theorem prop12BlockWord_counts : ∀ bs : List (ℕ × ℕ),
    (prop12BlockWord bs).count .a = sumR bs ∧ (prop12BlockWord bs).count .b = sumS bs ∧
      (prop12BlockWord bs).length = sumR bs + sumS bs ∧ (∀ s ∈ prop12BlockWord bs, s = .a ∨ s = .b)
  | [] => ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
  | (r, s) :: rest => by
      have ih := prop12BlockWord_counts rest
      simp only [prop12BlockWord, sumR, sumS, List.map_cons, List.sum_cons, List.count_append, List.count_replicate,
        List.length_append, List.length_replicate, List.mem_append, List.mem_replicate,
        show (Prop12Sym.a == .a) = true from rfl, show (Prop12Sym.b == .a) = false from rfl,
        show (Prop12Sym.a == .b) = false from rfl, show (Prop12Sym.b == .b) = true from rfl,
        Bool.false_eq_true, ↓reduceIte] at ih ⊢
      refine ⟨by omega, by omega, by omega, fun x hx => ?_⟩
      rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | h; exact Or.inl rfl; exact Or.inr rfl; exact ih.2.2.2 x h
private theorem prop12_u_eq_head {r₀ s₀ : ℕ} (_hr₀ : 0 < r₀) (hs₀ : 0 < s₀) (rest : List (ℕ × ℕ))
    {u v : List Prop12Sym} (huv : List.replicate r₀ .a ++ List.replicate s₀ .b ++ prop12BlockWord rest = u ++ v)
    (hu : ∀ s ∈ u, s = .a) (hv : dyckCoPref 0 v) :
    u = List.replicate r₀ .a ∧ v = List.replicate s₀ .b ++ prop12BlockWord rest := by
  have hle : u.length ≤ r₀ := by
    by_contra hlt; have hi1 : r₀ < u.length := by omega
    have hg := congrArg (fun l : List Prop12Sym => l[r₀]?) huv
    have h1 : (u ++ v)[r₀]? = some .a := by
      rw [List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1]; exact congrArg some (hu _ (List.getElem_mem _))
    have h2 : (List.replicate r₀ .a ++ List.replicate s₀ .b ++ prop12BlockWord rest)[r₀]? = some .b := by
      rw [List.append_assoc, List.getElem?_append_right (by simp), List.getElem?_append_left (by simp [hs₀])]
      cases hs : s₀ with | zero => omega | succ => simp [List.length_replicate]
    rw [h1, h2] at hg; cases hg
  have heq : u.length = r₀ := by
    by_contra hne; have hlt : u.length < r₀ := by omega
    have hvn : v ≠ [] := fun h => by
      rw [h, List.append_nil] at huv; have := congrArg List.length huv; simp at this; omega
    obtain ⟨v₀, vs, hveq⟩ := List.exists_cons_of_ne_nil hvn
    have hv0 : v₀ = .a := by
      have hg := congrArg (fun l : List Prop12Sym => l[u.length]?) huv
      rw [show (u ++ v)[u.length]? = some v₀ by rw [hveq, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl,
        show (List.replicate r₀ .a ++ List.replicate s₀ .b ++ prop12BlockWord rest)[u.length]? = some .a by
          rw [List.append_assoc, List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate]; simp [hlt]] at hg
      cases hg; rfl
    rw [hveq, hv0, dyckCoPref] at hv; exact hv.1.ne rfl
  have hu_eq : u = List.replicate r₀ .a := by
    have := congrArg (List.take r₀) huv
    rw [List.append_assoc, List.take_left' (by simp), List.take_left' heq] at this; exact this.symm
  rw [hu_eq, List.append_assoc, List.append_cancel_left_eq] at huv; exact ⟨hu_eq, huv.symm⟩

/-- Word-length upper bound for `Proposition 12`: `|w| ≤ 2 * n^2` (tight at `(a^n b^n)^n`). -/
theorem prop12_word_length_le {n : ℕ} {w : List Prop12Sym} (hb : Prop12Body n w) : w.length ≤ 2 * (n * n) := by
  rcases hb with ⟨hn, hp, ⟨u, v, huv, hua, hvp⟩, bs, hlen, hpos, ⟨b₀, hb₀, hr₀⟩, _, hw⟩
  cases bs with | nil => simp at hlen; omega | cons p₀ rest =>
  simp only [List.head?_cons] at hb₀; have hr₀' : p₀.1 = n := (Option.some.inj hb₀) ▸ hr₀
  have hp₀ := hpos p₀ List.mem_cons_self; have hwb := prop12BlockWord_counts (p₀ :: rest)
  have huv' := huv; rw [hw, prop12BlockWord] at huv'
  have ⟨_, hv_eq⟩ := prop12_u_eq_head (hr₀' ▸ hn) hp₀.2 rest huv' hua hvp
  have hpref : ∀ (bs₁ bs₂ : List (ℕ × ℕ)), p₀ :: rest = bs₁ ++ bs₂ →
      sumS bs₁ ≤ sumR bs₁ ∧ sumR bs₁ ≤ bs₁.length * n := by
    intro bs₁; refine List.reverseRecOn bs₁ (fun _ _ => by simp [sumS, sumR]) ?_
    rintro pref ⟨r, s⟩ ih bs₂ heq; obtain ⟨hsp, hrp⟩ := ih ((r, s) :: bs₂) (by simpa [List.append_assoc] using heq)
    have hsr : sumR pref + r ≤ (pref.length + 1) * n := by
      cases pref with
      | nil => simp only [List.nil_append, List.singleton_append, List.cons.injEq] at heq
               have hf : r = p₀.1 := congrArg Prod.fst heq.1.symm; simp [sumR]; omega
      | cons p₁ pref' =>
          simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
          let pv := List.replicate p₀.2 .b ++ prop12BlockWord pref' ++ List.replicate r .a
          have hv_split : v = pv ++ (List.replicate s .b ++ prop12BlockWord bs₂) := by
            rw [hv_eq, heq', prop12BlockWord_append, prop12BlockWord_append]
            simp [pv, prop12BlockWord, List.append_assoc]
          have hco := ((abPref_iff .b .a (by decide) v 0).mp ((dyckCoPref_eq_abPref v 0).mp hvp)).2 pv _ hv_split
          have hc1 := prop12BlockWord_counts pref'
          have hc2 : pv.count .a = sumR pref' + r ∧ pv.count .b = p₀.2 + sumS pref' := by
            simp [pv, List.count_append, List.count_replicate, hc1.1, hc1.2.1]
          have hmul : (pref'.length + 1 + 1) * n = (pref'.length + 1) * n + n := by ring
          rw [hc2.1, hc2.2] at hco
          simp only [sumR, sumS, List.map_cons, List.sum_cons, List.length_cons] at hsp hrp hco ⊢; omega
    have hdp := ((abPref_iff .a .b (by decide) w 0).mp ((dyckPref_eq_abPref w 0).mp hp)).2
      (prop12BlockWord (pref ++ [(r, s)])) _ (by rw [hw, heq, prop12BlockWord_append])
    have hcb := prop12BlockWord_counts (pref ++ [(r, s)])
    rw [hcb.1, hcb.2.1] at hdp; simp only [sumS, sumR, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_append, List.length_singleton] at hdp hsr ⊢
    exact ⟨by omega, hsr⟩
  obtain ⟨h1, h2⟩ := hpref (p₀ :: rest) [] (by simp); rw [hw, hwb.2.2.1, hlen] at *; omega

/-- Witness word `(a^n b^n)^n` for `Proposition 12` (`length = 2 * n^2`). -/
def prop12Witness (n : ℕ) : List Prop12Sym := prop12BlockWord (List.replicate n (n, n))

/-- For `n ≥ 1`, `c^n # (a^n b^n)^n ∈ prop12Lang` and `|(a^n b^n)^n| = 2 * n^2`. -/
theorem prop12_witness_mem {n : ℕ} (hn : 0 < n) :
    (List.replicate n .c ++ [.hash] ++ prop12Witness n) ∈ prop12Lang ∧ (prop12Witness n).length = 2 * (n * n) := by
  have hda : ∀ m k xs, dyckPref k (List.replicate m .a ++ xs) ↔ dyckPref (k + m) xs := fun m k xs => by
    simpa [dyckPref_eq_abPref] using abPref_rep_pos .a .b m k xs
  have hdb : ∀ m k xs, dyckPref (k + m) (List.replicate m .b ++ xs) ↔ dyckPref k xs := fun m k xs => by
    simpa [dyckPref_eq_abPref] using abPref_rep_neg .a .b (by decide) m k xs
  have hdp_rep : ∀ r k, dyckPref k (prop12BlockWord (List.replicate r (n, n))) ↔ dyckPref k [] := fun r => by
    induction r with | zero => intro _; rfl | succ _ ih =>
      intro _; simp only [List.replicate_succ, prop12BlockWord, List.append_assoc, hda, hdb, ih]
  have hca : ∀ m k xs, dyckCoPref (k + m) (List.replicate m .a ++ xs) ↔ dyckCoPref k xs := fun m k xs => by
    simpa [dyckCoPref_eq_abPref] using abPref_rep_neg .b .a (by decide) m k xs
  have hcb : ∀ m k xs, dyckCoPref k (List.replicate m .b ++ xs) ↔ dyckCoPref (k + m) xs := fun m k xs => by
    simpa [dyckCoPref_eq_abPref] using abPref_rep_pos .b .a m k xs
  have hdc_rep : ∀ r, dyckCoPref 0 (List.replicate n .b ++ prop12BlockWord (List.replicate r (n, n))) := fun r => by
    induction r with | zero => simpa [prop12BlockWord] using (hcb n 0 []).mpr trivial | succ _ ih =>
      simp only [List.replicate_succ, prop12BlockWord, List.append_assoc, hcb]; rw [hca]; exact ih
  have hlen_rep : ∀ r, (prop12BlockWord (List.replicate r (n, n))).length = r * (n + n) := fun r => by
    induction r with
    | zero => simp [prop12BlockWord]
    | succ _ ih => simp [List.replicate_succ, prop12BlockWord, ih]; ring
  have hrep := List.replicate_succ (n := n - 1) (a := (n, n)); rw [Nat.sub_add_cancel hn] at hrep
  have hrep2 := List.replicate_add (m := n - 1) (n := 1) (a := (n, n)); rw [Nat.sub_add_cancel hn] at hrep2
  refine ⟨⟨n, prop12Witness n, hn, rfl, hn, (hdp_rep n 0).mpr trivial,
      ⟨List.replicate n .a, List.replicate n .b ++ prop12BlockWord (List.replicate (n - 1) (n, n)),
        by rw [prop12Witness, hrep, prop12BlockWord, List.append_assoc],
        fun s hs => (List.mem_replicate.mp hs).2, hdc_rep (n - 1)⟩,
      List.replicate n (n, n), List.length_replicate,
      fun p hp => by rcases List.mem_replicate.mp hp with ⟨_, rfl⟩; exact ⟨hn, hn⟩,
      ⟨(n, n), by rw [hrep]; rfl, rfl⟩, ⟨(n, n), by rw [hrep2]; simp, rfl⟩, rfl⟩,
    by simp [prop12Witness, hlen_rep]; ring⟩

private def prop12TransFn (q : Fin 31) (σ : TapeSym Prop12Sym) : Option (ℤ × Dir × Fin 31) :=
  match q.1, σ with
  | 0, .leftEnd => some (0, .R, 1) | 1, .sym .c => some (0, .R, 2)
  | 2, .sym .c => some (0, .R, 2) | 2, .sym .hash => some (0, .R, 3) | 3, .sym .a => some (1, .R, 4)
  | 4, .sym .a => some (1, .R, 4) | 4, .sym .b => some (-1, .R, 5)
  | 5, .sym .b => some (-1, .R, 5) | 5, .sym .a => some (1, .R, 4) | 5, .rightEnd => some (0, .L, 6)
  | 6, .sym .b => some (1, .L, 6) | 6, .sym .a => some (-1, .L, 6) | 6, .sym .hash => some (0, .L, 7)
  | 7, .sym .c => some (0, .L, 7) | 7, .leftEnd => some (0, .R, 8)
  | 8, .sym .c => some (0, .R, 8) | 8, .sym .hash => some (0, .R, 9) | 9, .sym .a => some (0, .R, 9)
  | 9, .sym .b => some (1, .R, 10) | 10, .sym .b => some (1, .R, 10) | 10, .sym .a => some (-1, .R, 10)
  | 10, .rightEnd => some (0, .L, 11) | 11, .sym .b => some (-1, .L, 11) | 11, .sym .a => some (1, .L, 11)
  | 11, .sym .hash => some (0, .L, 12) | 12, .sym .c => some (-1, .L, 12) | 12, .leftEnd => some (0, .R, 13)
  | 13, .sym .c => some (2, .R, 13) | 13, .sym .hash => some (0, .R, 14) | 14, .sym .a => some (-2, .R, 14)
  | 14, .sym .b => some (0, .R, 15) | 15, .sym .a => some (0, .R, 15) | 15, .sym .b => some (0, .R, 15)
  | 15, .rightEnd => some (0, .L, 16) | 16, .sym .b => some (1, .L, 16) | 16, .sym .a => some (0, .L, 17)
  | 17, .sym .a => some (0, .L, 17) | 17, .sym .b => some (0, .L, 17) | 17, .sym .hash => some (0, .L, 18)
  | 18, .sym .c => some (-1, .L, 18) | 18, .leftEnd => some (0, .R, 19) | 19, .sym .c => some (2, .R, 19)
  | 19, .sym .hash => some (0, .R, 20) | 20, .sym .a => some (0, .R, 20) | 20, .sym .b => some (0, .R, 20)
  | 20, .rightEnd => some (0, .L, 21) | 21, .sym .b => some (-2, .L, 21) | 21, .sym .a => some (0, .L, 22)
  | 22, .sym .a => some (0, .L, 22) | 22, .sym .b => some (0, .L, 22) | 22, .sym .hash => some (0, .L, 22)
  | 22, .sym .c => some (0, .L, 22) | 22, .leftEnd => some (0, .R, 23) | 23, .sym .c => some (1, .R, 23)
  | 23, .sym .hash => some (0, .R, 24) | 24, .sym .a => some (0, .R, 24) | 24, .sym .b => some (-1, .R, 25)
  | 25, .sym .b => some (0, .R, 25) | 25, .sym .a => some (0, .R, 24) | 25, .rightEnd => some (0, .L, 26)
  | 26, .sym .b => some (2, .L, 27) | 27, .sym .b => some (0, .L, 27) | 27, .sym .a => some (0, .L, 28)
  | 28, .sym .a => some (0, .L, 28) | 28, .sym .b => some (2, .L, 27) | 28, .sym .hash => some (0, .L, 29)
  | 29, .sym .c => some (-2, .L, 29) | 29, .leftEnd => some (0, .R, 30) | _, _ => none

private def prop12AllSyms : List (TapeSym Prop12Sym) := [.leftEnd, .rightEnd, .sym .c, .sym .hash, .sym .a, .sym .b]

/-- Explicit `0`-`ε` deterministic sweeping `2-OCN` (`31` states) recognizing `prop12Lang`. -/
def prop12DOCN : TwoWayOCN (Fin 31) Prop12Sym where
  qinit := 0; qacc := 30
  trans := (List.finRange 31).flatMap fun q =>
    prop12AllSyms.filterMap fun σ => (prop12TransFn q σ).map fun (e, d, q') => (q, σ, e, d, q')

private theorem mem_prop12Trans {q q' : Fin 31} {σ : TapeSym Prop12Sym} {e : ℤ} {d : Dir} :
    (q, σ, e, d, q') ∈ prop12DOCN.trans ↔ prop12TransFn q σ = some (e, d, q') := by
  simp only [prop12DOCN, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff]
  refine ⟨fun ⟨_, _, _, _, ⟨⟨_, _, _⟩, hf, hmk⟩⟩ => by cases hmk; exact hf, fun h =>
    ⟨q, List.mem_finRange q, σ, by
      rcases σ with _ | s | _ <;> [simp [prop12AllSyms]; cases s <;> simp [prop12AllSyms]; simp [prop12AllSyms]],
      ⟨e, d, q'⟩, h, rfl⟩⟩

/-- `prop12DOCN` is endmarker well-formed. -/
theorem prop12DOCN_isWellFormed : prop12DOCN.IsWellFormed := by
  have hb : (List.finRange 31).all (fun q => ((prop12TransFn q .leftEnd).all fun t => t.2.1 == .R) &&
      ((prop12TransFn q .rightEnd).all fun t => t.2.1 == .L)) = true := by decide
  intro q σ e d q' hm; rw [mem_prop12Trans] at hm
  have hq := List.all_eq_true.mp hb q (List.mem_finRange q); simp only [Bool.and_eq_true, Option.all_eq_true] at hq
  exact ⟨fun hs => by subst hs; simpa using hq.1 (e, d, q') hm, fun hs => by subst hs; simpa using hq.2 (e, d, q') hm⟩

/-- `prop12DOCN` is deterministic (`2-DOCN`). -/
theorem prop12DOCN_isDeterministic : prop12DOCN.IsDeterministic := by
  intro q σ e₁ d₁ q₁ e₂ d₂ q₂ h1 h2; rw [mem_prop12Trans] at h1 h2; rw [h1, Option.some.injEq] at h2; exact h2

private def prop12Dir (q : Fin 31) : Dir :=
  if q.1 ∈ [6, 7, 11, 12, 16, 17, 18, 21, 22, 26, 27, 28, 29] then .L else .R

/-- `prop12DOCN` is sweeping: all reversals occur exclusively on `.leftEnd` or `.rightEnd`. -/
theorem prop12DOCN_isSweeping : prop12DOCN.IsSweeping := by
  apply TwoWayOCN.isSweeping_of_no_interior_turn
  have hOut : (List.finRange 31).all (fun q => prop12AllSyms.all fun σ =>
      (prop12TransFn q σ).all fun t => t.2.1 == prop12Dir t.2.2) = true := by decide
  have hIn : (List.finRange 31).all (fun q => [Prop12Sym.c, .hash, .a, .b].all fun s =>
      (prop12TransFn q (.sym s)).all fun t => t.2.1 == prop12Dir q) = true := by decide
  intro q₁ σ₁ e₁ d₁ q₂ σ₂ e₂ d₂ q₃ h1 h2 hd; rw [mem_prop12Trans] at h1 h2
  rcases σ₂ with _ | s | _
  · exact Or.inl rfl
  · have hm1 : σ₁ ∈ prop12AllSyms := by
      rcases σ₁ with _ | s' | _ <;> [simp [prop12AllSyms]; cases s' <;> simp [prop12AllSyms]; simp [prop12AllSyms]]
    have ha1 := List.all_eq_true.mp (List.all_eq_true.mp hOut q₁ (List.mem_finRange q₁)) σ₁ hm1
    have ha2 := List.all_eq_true.mp (List.all_eq_true.mp hIn q₂ (List.mem_finRange q₂)) s (by cases s <;> simp)
    simp only [Option.all_eq_true, beq_iff_eq] at ha1 ha2; exact absurd ((ha1 _ h1).trans (ha2 _ h2).symm) hd
  · exact Or.inr rfl

private def p12Step (q : Fin 31) (c : ℕ) (σ : TapeSym Prop12Sym) : Option (Fin 31 × ℕ) :=
  match prop12TransFn q σ with
  | some (e, _, q') => if 0 ≤ (c : ℤ) + e then some (q', ((c : ℤ) + e).toNat) else none | none => none
private def scanList : Fin 31 × ℕ → List Prop12Sym → Option (Fin 31 × ℕ)
  | st, [] => some st | (q, c), s :: xs => (p12Step q c (.sym s)).bind (scanList · xs)
private def p12Fwd (x : List Prop12Sym) (st : Fin 31 × ℕ) : Option (Fin 31 × ℕ) :=
  scanList st x >>= fun s => p12Step s.1 s.2 .rightEnd
private def p12Bwd (x : List Prop12Sym) (st : Fin 31 × ℕ) : Option (Fin 31 × ℕ) :=
  scanList st x.reverse >>= fun s => p12Step s.1 s.2 .leftEnd
private def p12RunPasses (x : List Prop12Sym) : Option (Fin 31 × ℕ) :=
  p12Step 0 0 .leftEnd >>= p12Fwd x >>= p12Bwd x >>= p12Fwd x >>= p12Bwd x >>=
    p12Fwd x >>= p12Bwd x >>= p12Fwd x >>= p12Bwd x >>= p12Fwd x >>= p12Bwd x
private def prop12Pass (q : Fin 31) : ℕ :=
  if q.1 = 0 then 0 else if q.1 ≤ 7 then 1 else if q.1 ≤ 12 then 2
  else if q.1 ≤ 18 then 3 else if q.1 ≤ 22 then 4 else if q.1 ≤ 29 then 5 else 6
private theorem p12_sym_prop : (List.finRange 31).all (fun q => [Prop12Sym.c, .hash, .a, .b].all fun s =>
    (prop12TransFn q (.sym s)).all fun t => t.2.1 == prop12Dir q && (prop12Dir t.2.2 == prop12Dir q) &&
      (prop12Pass t.2.2 == prop12Pass q) && (t.2.2 != 30)) = true := by decide
private theorem p12_end_prop : (List.finRange 31).all (fun q =>
    ((prop12TransFn q .leftEnd).all fun t => t.2.1 == .R && (prop12Dir t.2.2 == .R) &&
      (prop12Pass t.2.2 == prop12Pass q + 1) && ((t.2.2 == 30) == (prop12Pass q == 5))) &&
    ((prop12TransFn q .rightEnd).all fun t => t.2.1 == .L && (prop12Dir t.2.2 == .L) &&
      (prop12Pass t.2.2 == prop12Pass q) && (t.2.2 != 30))) = true := by decide
private theorem fullTape_sym (a b : List Prop12Sym) (s : Prop12Sym) :
    (fullTape (a ++ [s] ++ b))[a.length + 1]'(by simp [fullTape, prefixTape]) = .sym s := by
  simpa [List.append_assoc] using innerTape_getElem_mid a b s 1 (a.length + 1) (by omega) (by omega)
    (by simp [fullTape, prefixTape])
private theorem detRun_peel {β : Type} {f : β → Option β} {Q : β → Prop} {T₀ : ℕ} {c₀ c₁ : β}
    (hr : TwoWayOCN.detRun f T₀ c₀ = some c₁) (hno : ∀ j ≤ T₀, ∀ c, TwoWayOCN.detRun f j c₀ = some c → ¬ Q c) :
    (∃ T c', TwoWayOCN.detRun f T c₀ = some c' ∧ Q c') ↔ ∃ T' c', TwoWayOCN.detRun f T' c₁ = some c' ∧ Q c' :=
  ⟨fun ⟨T, c', hT, hnp⟩ => if hle : T ≤ T₀ then absurd hnp (hno T hle c' hT) else
    ⟨T - T₀, c', by rw [← Nat.add_sub_cancel' (by omega : T₀ ≤ T), TwoWayOCN.detRun_add, hr] at hT; exact hT, hnp⟩,
   fun ⟨T', c', hT', hnp⟩ => ⟨T₀ + T', c', by rw [TwoWayOCN.detRun_add, hr]; exact hT', hnp⟩⟩
private theorem detRun_peel_none {β : Type} {f : β → Option β} {Q : β → Prop} {T₀ : ℕ} {c₀ : β}
    (hr : TwoWayOCN.detRun f T₀ c₀ = none) (hno : ∀ j < T₀, ∀ c, TwoWayOCN.detRun f j c₀ = some c → ¬ Q c) :
    ¬ ∃ T c', TwoWayOCN.detRun f T c₀ = some c' ∧ Q c' := fun ⟨T, c', hT, hnp⟩ =>
  if hlt : T < T₀ then absurd hnp (hno T hlt c' hT) else by
    rw [← Nat.add_sub_cancel' (by omega : T₀ ≤ T), TwoWayOCN.detRun_add, hr] at hT; cases hT
private theorem p12_detStep_eq (tape : List Prop12Sym) (q : Fin 31) (c pos : ℕ) (hq : q ≠ 30)
    (hp : pos < (fullTape tape).length) (d_step : Dir) (pos' : ℕ)
    (hdir : ∀ e d q', prop12TransFn q (fullTape tape)[pos] = some (e, d, q') → d = d_step)
    (hmv : movePos (fullTape tape).length pos d_step = some pos') :
    (∀ st', p12Step q c (fullTape tape)[pos] = some st' →
      prop12DOCN.detStep (fullTape tape) ⟨q, c, pos⟩ = some ⟨st'.1, st'.2, pos'⟩) ∧
    (p12Step q c (fullTape tape)[pos] = none → prop12DOCN.detStep (fullTape tape) ⟨q, c, pos⟩ = none) := by
  refine ⟨fun st' hst => (TwoWayOCN.step_iff_detStep prop12DOCN_isDeterministic _ _ _).mp ?_, fun hn => ?_⟩
  · simp only [p12Step] at hst; cases hf : prop12TransFn q (fullTape tape)[pos] with
    | none => simp [hf] at hst
    | some t => rcases t with ⟨e, d, q'⟩; simp only [hf] at hst; split_ifs at hst with h0; cases hst
                exact ⟨hq, hp, e, d, mem_prop12Trans.mpr hf, by dsimp; omega, hdir e d q' hf ▸ hmv⟩
  · cases hd : prop12DOCN.detStep (fullTape tape) ⟨q, c, pos⟩ with | none => rfl | some c' =>
      rcases (TwoWayOCN.step_iff_detStep prop12DOCN_isDeterministic _ _ _).mpr hd with ⟨_, _, e, d, hm, hc, _⟩
      rw [mem_prop12Trans] at hm; simp only [p12Step, hm] at hn
      by_cases h0 : 0 ≤ (c : ℤ) + e
      · simp only [h0, ↓reduceIte] at hn; cases hn
      · exact absurd (by dsimp at hc; omega : 0 ≤ (c : ℤ) + e) h0
private theorem p12_sym_step_det (tape : List Prop12Sym) (q : Fin 31) (c pos : ℕ) (d_step : Dir) (pos' : ℕ)
    (s : Prop12Sym) (hd : prop12Dir q = d_step) (hq : q ≠ 30) (hp : pos < (fullTape tape).length)
    (hsym : (fullTape tape)[pos]'hp = .sym s) (hmv : movePos (fullTape tape).length pos d_step = some pos') :
    (∀ {st'}, p12Step q c (.sym s) = some st' →
      prop12DOCN.detStep (fullTape tape) ⟨q, c, pos⟩ = some ⟨st'.1, st'.2, pos'⟩) ∧
    (p12Step q c (.sym s) = none → prop12DOCN.detStep (fullTape tape) ⟨q, c, pos⟩ = none) ∧
    (∀ {q₁ c₁}, p12Step q c (.sym s) = some (q₁, c₁) → prop12Dir q₁ = d_step ∧ q₁ ≠ 30) := by
  have hsP := List.all_eq_true.mp (List.all_eq_true.mp p12_sym_prop q (List.mem_finRange q)) s (by cases s <;> simp)
  simp only [Option.all_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hsP
  obtain ⟨hs, hn⟩ := p12_detStep_eq tape q c pos hq hp d_step pos'
    (fun e d q' hf => by rw [hsym] at hf; exact (hsP (e, d, q') hf).1.1.1.trans hd) hmv
  refine ⟨fun h => hs _ (hsym ▸ h), fun h => hn (hsym ▸ h), fun {q₁ c₁} h1 => ?_⟩
  simp only [p12Step] at h1; cases hf : prop12TransFn q (.sym s) with | none => simp [hf] at h1 | some t =>
    rcases t with ⟨e, d, q'⟩; simp only [hf] at h1; split_ifs at h1; cases h1
    exact ⟨(hsP _ hf).1.1.2.trans hd, (hsP _ hf).2⟩
private theorem detRun_step_ne {f : OCNCfg (Fin 31) → Option (OCNCfg (Fin 31))} {k : ℕ} {c₀ c₁ : OCNCfg (Fin 31)}
    (hs : f c₀ = some c₁) (hq : c₀.q ≠ 30) (hno : ∀ j < k, ∀ cm, TwoWayOCN.detRun f j c₁ = some cm → cm.q ≠ 30) :
    ∀ j < k + 1, ∀ cm, TwoWayOCN.detRun f j c₀ = some cm → cm.q ≠ 30
  | 0, _, _, hm => by cases hm; exact hq
  | j' + 1, hj, cm, hm => by simp only [TwoWayOCN.detRun, hs, Option.bind_some] at hm; exact hno j' (by omega) cm hm
private theorem scanList_fwd_det (u xs : List Prop12Sym) (q : Fin 31) (c : ℕ)
    (hd : prop12Dir q = .R) (hq : q ≠ 30) :
    let f := prop12DOCN.detStep (fullTape (u ++ xs))
    match scanList (q, c) xs with
    | some (q', c') => TwoWayOCN.detRun f xs.length ⟨q, c, u.length + 1⟩ = some ⟨q', c', u.length + xs.length + 1⟩ ∧
        prop12Dir q' = .R ∧ q' ≠ 30 ∧
        ∀ j ≤ xs.length, ∀ cm, TwoWayOCN.detRun f j ⟨q, c, u.length + 1⟩ = some cm → cm.q ≠ 30
    | none => ∃ k ≤ xs.length, TwoWayOCN.detRun f k ⟨q, c, u.length + 1⟩ = none ∧
        ∀ j < k, ∀ cm, TwoWayOCN.detRun f j ⟨q, c, u.length + 1⟩ = some cm → cm.q ≠ 30 := by
  induction xs generalizing u q c with
  | nil => exact ⟨rfl, hd, hq, fun j hj cm hm => by cases j with | zero => cases hm; exact hq | succ => simp at hj⟩
  | cons s xs' ih =>
      obtain ⟨hds, hdn, hnx⟩ := p12_sym_step_det (u ++ s :: xs') q c (u.length + 1) .R (u.length + 2) s hd hq
        (by simp [fullTape, prefixTape]) (by simpa [List.append_assoc] using fullTape_sym u xs' s)
        (by simp [movePos, fullTape, prefixTape])
      simp only [scanList]; cases h1 : p12Step q c (.sym s) with
      | none => exact ⟨1, by simp, by simp [TwoWayOCN.detRun, hdn h1],
          fun j hj cm hm => by obtain rfl : j = 0 := (by omega); cases hm; exact hq⟩
      | some st₁ =>
          rcases st₁ with ⟨q₁, c₁⟩; simp only [Option.bind_some]; obtain ⟨hd₁, hq₁⟩ := hnx h1
          have hih := ih (u ++ [s]) q₁ c₁ hd₁ hq₁; cases h2 : scanList (q₁, c₁) xs' with
          | none =>
              rw [h2] at hih; obtain ⟨k, hk, hkn, hno⟩ := hih
              exact ⟨k + 1, by simp [List.length_cons]; omega,
                by simpa [TwoWayOCN.detRun, hds h1, Option.bind_eq_bind, Option.bind_some, List.append_assoc] using hkn,
                detRun_step_ne (k := k) (hds h1) hq
                  (fun j hj cm hm => hno j hj cm (by simpa [List.append_assoc] using hm))⟩
          | some st' =>
              rcases st' with ⟨q', c'⟩; rw [h2] at hih; obtain ⟨hr, hd', hq', hno⟩ := hih
              exact ⟨by simpa [TwoWayOCN.detRun, hds h1, Option.bind_eq_bind, Option.bind_some,
                  List.append_assoc, Nat.add_assoc, Nat.add_left_comm] using hr, hd', hq',
                fun j hj => detRun_step_ne (k := xs'.length + 1) (hds h1) hq (fun j' hj' cm hm =>
                  hno j' (Nat.lt_succ_iff.mp hj') cm (by simpa [List.append_assoc] using hm)) j (Nat.lt_succ_of_le hj)⟩
private theorem scanList_bwd_det (xs v : List Prop12Sym) (q : Fin 31) (c : ℕ) (hd : prop12Dir q = .L) (hq : q ≠ 30) :
    let f := prop12DOCN.detStep (fullTape (xs ++ v))
    match scanList (q, c) xs.reverse with
    | some (q', c') => TwoWayOCN.detRun f xs.length ⟨q, c, xs.length⟩ = some ⟨q', c', 0⟩ ∧ prop12Dir q' = .L ∧
        q' ≠ 30 ∧ ∀ j ≤ xs.length, ∀ cm, TwoWayOCN.detRun f j ⟨q, c, xs.length⟩ = some cm → cm.q ≠ 30
    | none => ∃ k ≤ xs.length, TwoWayOCN.detRun f k ⟨q, c, xs.length⟩ = none ∧
        ∀ j < k, ∀ cm, TwoWayOCN.detRun f j ⟨q, c, xs.length⟩ = some cm → cm.q ≠ 30 := by
  induction xs using List.reverseRecOn generalizing v q c with
  | nil => exact ⟨rfl, hd, hq, fun j hj cm hm => by cases j with | zero => cases hm; exact hq | succ => simp at hj⟩
  | append_singleton xs' s ih =>
      obtain ⟨hds, hdn, hnx⟩ := p12_sym_step_det ((xs' ++ [s]) ++ v) q c (xs'.length + 1) .L xs'.length s hd hq
        (by simp [fullTape, prefixTape]) (by simpa [List.append_assoc] using fullTape_sym xs' v s)
        (by simp [movePos, fullTape, prefixTape]; omega)
      simp only [List.append_assoc, List.singleton_append] at hds hdn ⊢
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        scanList, List.length_append, List.length_singleton]
      cases h1 : p12Step q c (.sym s) with
      | none => exact ⟨1, by simp, by simp [TwoWayOCN.detRun, hdn h1],
          fun j hj cm hm => by obtain rfl : j = 0 := (by omega); cases hm; exact hq⟩
      | some st₁ =>
          rcases st₁ with ⟨q₁, c₁⟩; simp only [Option.bind_some]; obtain ⟨hd₁, hq₁⟩ := hnx h1
          have hih := ih ([s] ++ v) q₁ c₁ hd₁ hq₁; cases h2 : scanList (q₁, c₁) xs'.reverse with
          | none =>
              rw [h2] at hih; obtain ⟨k, hk, hkn, hno⟩ := hih
              exact ⟨k + 1, by omega,
                by simpa [TwoWayOCN.detRun, hds h1, Option.bind_eq_bind, Option.bind_some, List.append_assoc] using hkn,
                detRun_step_ne (k := k) (hds h1) hq
                  (fun j hj cm hm => hno j hj cm (by simpa [List.append_assoc] using hm))⟩
          | some st' =>
              rcases st' with ⟨q', c'⟩; rw [h2] at hih; obtain ⟨hr, hd', hq', hno⟩ := hih
              exact ⟨by simpa [TwoWayOCN.detRun, hds h1, Option.bind_eq_bind, Option.bind_some,
                  List.append_assoc] using hr,
                hd', hq', fun j hj => detRun_step_ne (k := xs'.length + 1) (hds h1) hq (fun j' hj' cm hm =>
                  hno j' (Nat.lt_succ_iff.mp hj') cm (by simpa [List.append_assoc] using hm)) j (Nat.lt_succ_of_le hj)⟩
private theorem scanList_pass {st st' : Fin 31 × ℕ} :
    ∀ xs, scanList st xs = some st' → prop12Pass st'.1 = prop12Pass st.1 := fun xs => by
  induction xs generalizing st with | nil => intro h; cases h; rfl | cons s xs ih =>
    intro h; simp only [scanList] at h; cases h1 : p12Step st.1 st.2 (.sym s) with
    | none => simp [h1] at h | some st₁ =>
      rw [h1] at h; rw [ih h]
      have hp := List.all_eq_true.mp (List.all_eq_true.mp p12_sym_prop st.1 (List.mem_finRange _)) s
        (by cases s <;> simp)
      simp only [Option.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hp; simp only [p12Step] at h1
      cases hf : prop12TransFn st.1 (.sym s) with | none => simp [hf] at h1 | some t =>
        rcases t with ⟨e, d, q'⟩; simp only [hf] at h1; split_ifs at h1; cases h1; exact (hp _ hf).1.2
private def ReachProp (x : List Prop12Sym) (pos : ℕ) : Option (Fin 31 × ℕ) → Prop
  | some (q, c) => q ≠ 30 ∧ ((∃ T ce, TwoWayOCN.detRun (prop12DOCN.detStep (fullTape x)) T ⟨0, 0, 0⟩ = some ce ∧
      ce.q = 30) ↔ ∃ T ce, TwoWayOCN.detRun (prop12DOCN.detStep (fullTape x)) T ⟨q, c, pos⟩ = some ce ∧ ce.q = 30)
  | none => ¬ ∃ T ce, TwoWayOCN.detRun (prop12DOCN.detStep (fullTape x)) T ⟨0, 0, 0⟩ = some ce ∧ ce.q = 30
private theorem detRun_peel_one (x : List Prop12Sym) {q q' : Fin 31} {c c' p p' : ℕ}
    (hd : prop12DOCN.detStep (fullTape x) ⟨q, c, p⟩ = some ⟨q', c', p'⟩) (hq : q ≠ 30) (hq' : q' ≠ 30) :
    (∃ T ce, TwoWayOCN.detRun (prop12DOCN.detStep (fullTape x)) T ⟨q, c, p⟩ = some ce ∧ ce.q = 30) ↔
      ∃ T ce, TwoWayOCN.detRun (prop12DOCN.detStep (fullTape x)) T ⟨q', c', p'⟩ = some ce ∧ ce.q = 30 :=
  detRun_peel (T₀ := 1) (by simp [TwoWayOCN.detRun, hd]) fun j hj cm hm => by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · cases hm; exact hq
    · simp [TwoWayOCN.detRun, hd] at hm; subst hm; exact hq'
private theorem detRun_peel_none_one (x : List Prop12Sym) {q : Fin 31} {c p : ℕ}
    (hd : prop12DOCN.detStep (fullTape x) ⟨q, c, p⟩ = none) (hq : q ≠ 30) :
    ¬ ∃ T ce, TwoWayOCN.detRun (prop12DOCN.detStep (fullTape x)) T ⟨q, c, p⟩ = some ce ∧ ce.q = 30 :=
  detRun_peel_none (T₀ := 1) (by simp [TwoWayOCN.detRun, hd]) fun j hj cm hm => by
    obtain rfl : j = 0 := (by omega); cases hm; exact hq
private theorem chain_fwd {x : List Prop12Sym} {st : Option (Fin 31 × ℕ)} {k : ℕ} (hs : ReachProp x 1 st)
    (hd : st.elim True (fun s => prop12Dir s.1 = .R ∧ prop12Pass s.1 = k)) :
    let res := st >>= p12Fwd x
    ReachProp x x.length res ∧ res.elim True (fun s => prop12Dir s.1 = .L ∧ prop12Pass s.1 = k) := by
  rcases st with _ | ⟨q, c⟩
  · exact ⟨hs, trivial⟩
  · obtain ⟨hq, hiff⟩ := hs; have hsf := scanList_fwd_det [] x q c hd.1 hq
    simp only [List.nil_append, List.length_nil, zero_add] at hsf; cases h1 : scanList (q, c) x with
    | none => simp only [p12Fwd, Option.bind_eq_bind, Option.bind_some, h1]; rw [h1] at hsf
              obtain ⟨m, _, hmn, hno⟩ := hsf
              exact ⟨fun h => detRun_peel_none (Q := (·.q = 30)) hmn hno (hiff.mp h), trivial⟩
    | some st₁ =>
        rcases st₁ with ⟨q₁, c₁⟩; rw [h1] at hsf; obtain ⟨hr1, _, hq1, hno1⟩ := hsf
        have hp1 := (scanList_pass x h1).trans hd.2; have hpR : x.length + 1 < (fullTape x).length := by simp [fullTape]
        have hsym : (fullTape x)[x.length + 1]'hpR = .rightEnd := by simp [fullTape, List.getElem_append_right]
        have heP := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp p12_end_prop q₁ (List.mem_finRange _))).2
        simp only [Option.all_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at heP
        obtain ⟨hds, hdn⟩ := p12_detStep_eq x q₁ c₁ (x.length + 1) hq1 hpR .L x.length
          (fun e d q' hf => by rw [hsym] at hf; exact (heP (e, d, q') hf).1.1.1) (by simp [movePos])
        have hiff1 := hiff.trans (detRun_peel (Q := (·.q = 30)) hr1 hno1)
        simp only [p12Fwd, Option.bind_eq_bind, Option.bind_some, h1]; cases h2 : p12Step q₁ c₁ .rightEnd with
        | none => exact ⟨fun h => detRun_peel_none_one x (hdn (hsym ▸ h2)) hq1 (hiff1.mp h), trivial⟩
        | some st₂ =>
            rcases st₂ with ⟨q₂, c₂⟩
            have hq2p : prop12Dir q₂ = .L ∧ prop12Pass q₂ = k ∧ q₂ ≠ 30 := by
              simp only [p12Step] at h2; cases hf : prop12TransFn q₁ .rightEnd with
              | none => simp [hf] at h2
              | some t => rcases t with ⟨e, d, q'⟩; simp only [hf] at h2; split_ifs at h2; cases h2
                          have h := heP _ hf; exact ⟨h.1.1.2, h.1.2.trans hp1, h.2⟩
            exact ⟨⟨hq2p.2.2, hiff1.trans (detRun_peel_one x (hds _ (hsym ▸ h2)) hq1 hq2p.2.2)⟩, hq2p.1, hq2p.2.1⟩
private theorem chain_bwd {x : List Prop12Sym} {st : Option (Fin 31 × ℕ)} {k : ℕ} (hs : ReachProp x x.length st)
    (hd : st.elim True (fun s => prop12Dir s.1 = .L ∧ prop12Pass s.1 = k)) :
    let res := st >>= p12Bwd x
    (k ≠ 5 → ReachProp x 1 res ∧ res.elim True (fun s => prop12Dir s.1 = .R ∧ prop12Pass s.1 = k + 1)) ∧
    (k = 5 → ((∃ T ce, TwoWayOCN.detRun (prop12DOCN.detStep (fullTape x)) T ⟨0, 0, 0⟩ = some ce ∧
      ce.q = 30) ↔ res.elim False (fun s => s.1 = 30))) := by
  rcases st with _ | ⟨q, c⟩
  · exact ⟨fun _ => ⟨hs, trivial⟩, fun _ => ⟨fun h => absurd h hs, False.elim⟩⟩
  · obtain ⟨hq, hiff⟩ := hs; have hsb := scanList_bwd_det x [] q c hd.1 hq
    simp only [List.append_nil] at hsb; cases h1 : scanList (q, c) x.reverse with
    | none =>
        simp only [p12Bwd, Option.bind_eq_bind, Option.bind_some, h1]; rw [h1] at hsb; obtain ⟨m, _, hmn, hno⟩ := hsb
        have hna := fun h => detRun_peel_none (Q := (·.q = 30)) hmn hno (hiff.mp h)
        exact ⟨fun _ => ⟨hna, trivial⟩, fun _ => ⟨fun h => absurd h hna, False.elim⟩⟩
    | some st₁ =>
        rcases st₁ with ⟨q₁, c₁⟩; rw [h1] at hsb; obtain ⟨hr1, _, hq1, hno1⟩ := hsb
        have hp1 := (scanList_pass x.reverse h1).trans hd.2; have hpL : 0 < (fullTape x).length := by simp [fullTape]
        have heP := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp p12_end_prop q₁ (List.mem_finRange _))).1
        simp only [Option.all_eq_true, Bool.and_eq_true, beq_iff_eq] at heP
        obtain ⟨hds, hdn⟩ := p12_detStep_eq x q₁ c₁ 0 hq1 hpL .R 1
          (fun e d q' hf => (heP (e, d, q') hf).1.1.1) (by simp [movePos, fullTape])
        have hiff1 := hiff.trans (detRun_peel (Q := (·.q = 30)) hr1 hno1)
        simp only [p12Bwd, Option.bind_eq_bind, Option.bind_some, h1]; cases h2 : p12Step q₁ c₁ .leftEnd with
        | none =>
            have hna := fun h => detRun_peel_none_one x (hdn h2) hq1 (hiff1.mp h)
            exact ⟨fun _ => ⟨hna, trivial⟩, fun _ => ⟨fun h => absurd h hna, False.elim⟩⟩
        | some st₂ =>
            rcases st₂ with ⟨q₂, c₂⟩
            have hq2p : prop12Dir q₂ = .R ∧ prop12Pass q₂ = k + 1 ∧ ((q₂ = 30) ↔ (k = 5)) := by
              simp only [p12Step] at h2; cases hf' : prop12TransFn q₁ .leftEnd with
              | none => simp [hf'] at h2
              | some t => rcases t with ⟨e, d, q'⟩; simp only [hf'] at h2; split_ifs at h2; cases h2
                          have h := heP _ hf'; simp only [hp1] at h; exact ⟨h.1.1.2, h.1.2, by simpa using h.2⟩
            refine ⟨fun hne => ⟨⟨mt hq2p.2.2.mp hne, hiff1.trans (detRun_peel_one x (hds _ h2) hq1
              (mt hq2p.2.2.mp hne))⟩, hq2p.1, hq2p.2.1⟩, fun hk5 => ?_⟩
            have hq30 : q₂ = 30 := hq2p.2.2.mpr hk5; subst hq30; rw [hiff1]; simp only [Option.elim_some, iff_true]
            exact ⟨1, ⟨30, c₂, 1⟩, by simp [TwoWayOCN.detRun, hds _ h2], rfl⟩
private theorem p12_passes_bridge (x : List Prop12Sym) :
    prop12DOCN.accepts x ↔ (p12RunPasses x).elim False (fun s => s.1 = 30) := by
  simp only [TwoWayOCN.accepts, TwoWayOCN.steps_iff_detRun prop12DOCN_isDeterministic]; dsimp only [prop12DOCN]
  have hs0 : p12Step 0 0 .leftEnd = some (1, 0) := by
    simp [p12Step, show prop12TransFn 0 .leftEnd = some (0, .R, 1) from rfl]
  have hfx0 : (fullTape x)[0]'(by simp [fullTape]) = .leftEnd := by simp [fullTape, prefixTape]
  have hp0 : prop12DOCN.detStep (fullTape x) ⟨0, 0, 0⟩ = some ⟨1, 0, 1⟩ :=
    (p12_detStep_eq x 0 0 0 (by decide) (by simp [fullTape]) .R 1
      (fun e d q' hf => by rw [hfx0, show prop12TransFn 0 .leftEnd = some (0, .R, 1) from rfl] at hf; cases hf; rfl)
      (by simp [movePos, fullTape])).1 (1, 0) (by simpa [hfx0] using hs0)
  have r0 : ReachProp x 1 (p12Step 0 0 .leftEnd) := by
    rw [hs0]; exact ⟨by decide, detRun_peel_one x hp0 (by decide) (by decide)⟩
  have d0 : (p12Step 0 0 .leftEnd).elim True (fun s => prop12Dir s.1 = .R ∧ prop12Pass s.1 = 1) := by
    rw [hs0]; exact ⟨rfl, rfl⟩
  obtain ⟨f1, df1⟩ := chain_fwd r0 d0; obtain ⟨b1, db1⟩ := (chain_bwd f1 df1).1 (by decide)
  obtain ⟨f2, df2⟩ := chain_fwd b1 db1; obtain ⟨b2, db2⟩ := (chain_bwd f2 df2).1 (by decide)
  obtain ⟨f3, df3⟩ := chain_fwd b2 db2; obtain ⟨b3, db3⟩ := (chain_bwd f3 df3).1 (by decide)
  obtain ⟨f4, df4⟩ := chain_fwd b3 db3; obtain ⟨b4, db4⟩ := (chain_bwd f4 df4).1 (by decide)
  obtain ⟨f5, df5⟩ := chain_fwd b4 db4; exact (chain_bwd f5 df5).2 rfl

private theorem p12Step_ok {q q' : Fin 31} {σ : TapeSym Prop12Sym} {e : ℤ} {d : Dir}
    (ht : prop12TransFn q σ = some (e, d, q')) {c c' : ℕ} (hc : (c : ℤ) + e = c') :
    p12Step q c σ = some (q', c') := by
  have h0 : (0 : ℤ) ≤ (c : ℤ) + e := by omega
  simp only [p12Step, ht, h0, ↓reduceIte]; congr 2; omega
private theorem p12Step_ok0 {q q' : Fin 31} {σ : TapeSym Prop12Sym} {d : Dir}
    (ht : prop12TransFn q σ = some (0, d, q')) (c : ℕ) : p12Step q c σ = some (q', c) := by
  have h0 : (0 : ℤ) ≤ (c : ℤ) := by omega
  simp only [p12Step, ht, add_zero, h0, ↓reduceIte, Int.toNat_natCast]
private theorem p12Step_none {q : Fin 31} {σ : TapeSym Prop12Sym} (ht : prop12TransFn q σ = none) (c : ℕ) :
    p12Step q c σ = none := by simp [p12Step, ht]
private theorem scanList_append : ∀ (st : Fin 31 × ℕ) (xs ys : List Prop12Sym),
    scanList st (xs ++ ys) = (scanList st xs).bind (scanList · ys)
  | _, [], _ => rfl
  | (q, c), s :: xs, ys => by
      simp only [List.cons_append, scanList]; cases p12Step q c (.sym s) <;> simp [scanList_append]
private theorem scanList_rep_add (q : Fin 31) (s : Prop12Sym) (d : Dir) (k : ℕ)
    (ht : prop12TransFn q (.sym s) = some ((k : ℤ), d, q)) :
    ∀ m c, scanList (q, c) (List.replicate m s) = some (q, c + m * k) := fun m => by
  induction m with | zero => intro c; simp [scanList] | succ m ih =>
    intro c; have hc0 : (0 : ℤ) ≤ (c : ℤ) + (k : ℤ) := by omega
    simp only [List.replicate_succ, scanList, p12Step, ht, hc0, ↓reduceIte, Option.bind_some,
      show ((c : ℤ) + (k : ℤ)).toNat = c + k by omega, ih]
    congr 2; ring
private theorem scanList_rep_sub (q : Fin 31) (s : Prop12Sym) (d : Dir) (k : ℕ)
    (ht : prop12TransFn q (.sym s) = some (-(k : ℤ), d, q)) :
    ∀ m c, scanList (q, c) (List.replicate m s) = if m * k ≤ c then some (q, c - m * k) else none := fun m => by
  induction m with | zero => intro c; simp [scanList] | succ m ih =>
    intro c; simp only [List.replicate_succ, scanList, p12Step, ht]
    by_cases hkc : k ≤ c
    · have h0 : (0 : ℤ) ≤ (c : ℤ) + -(k : ℤ) := by omega
      simp only [h0, ↓reduceIte, Option.bind_some, show ((c : ℤ) + -(k : ℤ)).toNat = c - k by omega, ih]
      by_cases hm : m * k + k ≤ c <;>
        simp only [show (m * k ≤ c - k) ↔ (m * k + k ≤ c) by omega,
          show ((m + 1) * k ≤ c) ↔ (m * k + k ≤ c) by rw [Nat.succ_mul], hm, ↓reduceIte]
      congr 2; rw [Nat.succ_mul]; omega
    · simp only [show ¬ (0 : ℤ) ≤ (c : ℤ) + -(k : ℤ) by omega,
        show ¬ (m + 1) * k ≤ c from fun h => hkc (by rw [Nat.succ_mul] at h; omega), ↓reduceIte, Option.bind_none]
private theorem scanList_loop_of (q : Fin 31) (P : Prop12Sym → Prop)
    (ht : ∀ s, P s → ∃ d, prop12TransFn q (.sym s) = some (0, d, q)) :
    ∀ xs c, (∀ s ∈ xs, P s) → scanList (q, c) xs = some (q, c) := fun xs => by
  induction xs with | nil => intro _ _; rfl | cons s xs ih =>
    intro c hP; obtain ⟨d, hd⟩ := ht s (hP s List.mem_cons_self)
    simp only [scanList, p12Step_ok0 hd c, Option.bind_some]
    exact ih c fun y hy => hP y (List.mem_cons_of_mem _ hy)
private theorem p12Step_q45 {q : Fin 31} (hq : q = 4 ∨ q = 5) (k : ℕ) (s : Prop12Sym) :
    p12Step q k (.sym s) = match s with
      | .a => some (4, k + 1) | .b => if 0 < k then some (5, k - 1) else none | _ => none := by
  have hb : prop12TransFn q (.sym .b) = some (-1, .R, 5) := by rcases hq with rfl | rfl <;> rfl
  rcases hq with rfl | rfl <;> cases s <;> first
    | exact p12Step_none rfl k | exact p12Step_ok (d := .R) rfl (by omega)
    | (by_cases hk : 0 < k
       · simpa [hk] using p12Step_ok (d := .R) hb (by omega : (k : ℤ) + -1 = ((k - 1 : ℕ) : ℤ))
       · simp [p12Step, hb, show ¬ (0 : ℤ) ≤ (k : ℤ) + -1 by omega, hk])
private theorem scan45_states : ∀ {xs : List Prop12Sym} {q q' : Fin 31} {k c' : ℕ},
    (q = 4 ∨ q = 5) → scanList (q, k) xs = some (q', c') → q' = 4 ∨ q' = 5
  | [], _, _, _, _, hq, h => by cases h; exact hq
  | s :: xs, q, q', k, c', hq, h => by
      simp only [scanList, p12Step_q45 hq] at h; cases s <;> simp at h
      · exact scan45_states (Or.inl rfl) h
      · by_cases hk : 0 < k <;> simp [hk] at h; exact scan45_states (Or.inr rfl) h
private theorem scan45_iff : ∀ (xs : List Prop12Sym) (q : Fin 31) (k c' : ℕ), q = 4 ∨ q = 5 →
    (scanList (q, k) xs = some (5, c') ↔ abPref .a .b k xs ∧
      (xs.getLast? = some .b ∨ (xs = [] ∧ q = 5)) ∧ c' + xs.count .b = k + xs.count .a)
  | [], q, k, c', hq => by rcases hq with rfl | rfl <;> simp [scanList, abPref]; exact eq_comm
  | s :: xs, q, k, c', hq => by
      simp only [scanList, p12Step_q45 hq]
      cases s with
      | c | hash => simp [abPref]
      | a =>
          simp only [Option.bind_some, scan45_iff xs 4 (k + 1) c' (Or.inl rfl), abPref, ↓reduceIte, List.count_cons,
            show (Prop12Sym.a :: xs).getLast? = some .b ↔ xs.getLast? = some .b by cases xs <;> simp,
            List.cons_ne_nil, show (4 : Fin 31) ≠ 5 by decide, and_false, false_and, or_false,
            show (Prop12Sym.a == .a) = true from rfl, show (Prop12Sym.a == .b) = false from rfl]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by simp at h3 ⊢; omega⟩,
            fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by simp at h3 ⊢; omega⟩⟩
      | b =>
          by_cases hk : 0 < k
          · simp only [hk, ↓reduceIte, Option.bind_some, scan45_iff xs 5 (k - 1) c' (Or.inr rfl), abPref,
              List.count_cons, show (Prop12Sym.b :: xs).getLast? = some .b ↔ xs.getLast? = some .b ∨ xs = [] by
                cases xs <;> simp, List.cons_ne_nil, false_and, or_false, and_true, true_and,
              show (Prop12Sym.b == .a) = false from rfl, show (Prop12Sym.b == .b) = true from rfl]
            exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by simp at h3 ⊢; omega⟩,
              fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by simp at h3 ⊢; omega⟩⟩
          · simp [hk, abPref]
private theorem scan2_fwd : ∀ (xs : List Prop12Sym) (st : Fin 31 × ℕ),
    (scanList (2, 0) xs >>= fun s => p12Step s.1 s.2 .rightEnd) = some st ↔
      st.1 = 6 ∧ ∃ m w, xs = List.replicate m .c ++ [.hash] ++ w ∧ dyckPref 0 w ∧
        w.head? = some .a ∧ w.getLast? = some .b ∧ st.2 + w.count .b = w.count .a
  | [], st => ⟨fun h => by simp [scanList, p12Step_none (rfl : prop12TransFn 2 .rightEnd = none)] at h,
      fun ⟨_, m, w, h, _⟩ => by cases m <;> cases h⟩
  | s :: xs, st => by
      cases s with
      | a => simp [scanList, p12Step_none (rfl : prop12TransFn 2 (.sym .a) = none)]
             rintro _ m w hm; cases m <;> cases hm
      | b => simp [scanList, p12Step_none (rfl : prop12TransFn 2 (.sym .b) = none)]
             rintro _ m w hm; cases m <;> cases hm
      | c =>
          simp only [scanList, p12Step_ok0 (show prop12TransFn 2 (.sym .c) = some (0, .R, 2) from rfl) 0,
            Option.bind_some, scan2_fwd xs st]
          exact ⟨fun ⟨hq, m, w, hm, h⟩ => ⟨hq, m + 1, w, by simp [hm, List.replicate_succ], h⟩,
            fun ⟨hq, m, w, hm, h⟩ => by
              cases m with | zero => cases hm | succ m' => cases hm; exact ⟨hq, m', w, rfl, h⟩⟩
      | hash =>
          simp only [scanList, p12Step_ok0 (show prop12TransFn 2 (.sym .hash) = some (0, .R, 3) from rfl) 0,
            Option.bind_some]
          cases xs with
          | nil => simp [scanList, p12Step_none (rfl : prop12TransFn 3 .rightEnd = none)]
                   rintro _ m w h _ hh; cases m with | zero => cases h; cases hh | succ => cases h
          | cons y v =>
              cases y with
              | c => simp [scanList, p12Step_none (rfl : prop12TransFn 3 (.sym .c) = none)]
                     rintro _ m w hm _ hh; cases m with | zero => cases hm; cases hh | succ => cases hm
              | hash => simp [scanList, p12Step_none (rfl : prop12TransFn 3 (.sym .hash) = none)]
                        rintro _ m w hm _ hh; cases m with | zero => cases hm; cases hh | succ => cases hm
              | b => simp [scanList, p12Step_none (rfl : prop12TransFn 3 (.sym .b) = none)]
                     rintro _ m w hm _ hh; cases m with | zero => cases hm; cases hh | succ => cases hm
              | a =>
                  simp only [scanList, p12Step_ok (show prop12TransFn 3 (.sym .a) = some (1, .R, 4) from rfl) rfl,
                    Option.bind_some]
                  have hbind : (scanList (4, 1) v >>= fun s => p12Step s.1 s.2 .rightEnd) = some st ↔
                      st.1 = 6 ∧ scanList (4, 1) v = some (5, st.2) := by
                    cases hv : scanList (4, 1) v with | none => simp | some st₁ =>
                      rcases st₁ with ⟨q₁, c₁⟩; rcases scan45_states (Or.inl rfl) hv with rfl | rfl <;>
                        simp [p12Step_none (rfl : prop12TransFn 4 .rightEnd = none),
                          p12Step_ok0 (rfl : prop12TransFn 5 .rightEnd = some (0, .L, 6)), Prod.ext_iff]; omega
                  rw [hbind, scan45_iff v 4 1 st.2 (Or.inl rfl)]
                  refine ⟨fun ⟨hq, h1, h2, h3⟩ => ⟨hq, 0, .a :: v, rfl,
                      by simpa [dyckPref_eq_abPref, abPref] using h1, rfl,
                      h2.elim (fun h2 => by cases v with | nil => cases h2 | cons => exact h2) (fun h => nomatch h.2),
                      by simp; omega⟩,
                    fun ⟨hq, m, w, hm, hd, _, hl, hc⟩ => by cases m with | succ => cases hm | zero =>
                      cases hm; exact ⟨hq, by simpa [dyckPref_eq_abPref, abPref] using hd,
                        Or.inl (by cases v with | nil => cases hl | cons => exact hl), by simp at hc; omega⟩⟩
private theorem pass1_fwd_iff (x : List Prop12Sym) (st : Fin 31 × ℕ) :
    p12Fwd x (1, 0) = some st ↔ st.1 = 6 ∧ ∃ n w, 0 < n ∧
      x = List.replicate n .c ++ [.hash] ++ w ∧ dyckPref 0 w ∧ w.head? = some .a ∧ w.getLast? = some .b ∧
        st.2 + w.count .b = w.count .a := by
  dsimp only [p12Fwd]; cases x with
  | nil => simp [scanList, p12Step_none (rfl : prop12TransFn 1 .rightEnd = none)]
  | cons s xs =>
      cases s with
      | hash => simp [scanList, p12Step_none (rfl : prop12TransFn 1 (.sym .hash) = none)]
                rintro _ n _ hn hm; cases n with | zero => omega | succ => cases hm
      | a => simp [scanList, p12Step_none (rfl : prop12TransFn 1 (.sym .a) = none)]
             rintro _ n _ hn hm; cases n with | zero => omega | succ => cases hm
      | b => simp [scanList, p12Step_none (rfl : prop12TransFn 1 (.sym .b) = none)]
             rintro _ n _ hn hm; cases n with | zero => omega | succ => cases hm
      | c =>
          simp only [scanList, p12Step_ok0 (show prop12TransFn 1 (.sym .c) = some (0, .R, 2) from rfl) 0,
            Option.bind_some, scan2_fwd xs st]
          exact ⟨fun ⟨hq, m, w, hm, h⟩ => ⟨hq, m + 1, w, Nat.succ_pos _, by simp [hm, List.replicate_succ], h⟩,
            fun ⟨hq, n, w, hn, hm, h⟩ => by cases n with | zero => omega | succ m => cases hm; exact ⟨hq, m, w, rfl, h⟩⟩
private theorem scan_dyck_bwd (q : Fin 31) (cPos cNeg : Prop12Sym) (hne : cPos ≠ cNeg)
    (hp : prop12TransFn q (.sym cPos) = some (-1, .L, q))
    (hn : prop12TransFn q (.sym cNeg) = some (1, .L, q)) :
    ∀ u k, abPref cPos cNeg k u → scanList (q, k + u.count cPos - u.count cNeg) u.reverse = some (q, k) := by
  intro u; induction u using List.reverseRecOn with | nil => intro k _; simp [scanList] | append_singleton u s ih =>
    intro k hab; have hiff := (abPref_iff cPos cNeg hne _ _).mp hab
    have hpre : u.count cNeg ≤ k + u.count cPos := hiff.2 u [s] rfl
    have hab' : abPref cPos cNeg k u := (abPref_iff cPos cNeg hne _ _).mpr
      ⟨fun z hz => hiff.1 z (List.mem_append_left _ hz),
       fun p s' hp' => hiff.2 p (s' ++ [s]) (by rw [← List.append_assoc, hp'])⟩
    have hc1 : [cPos].count cNeg = 0 := List.count_eq_zero.mpr (by simp [hne.symm])
    have hc2 : [cNeg].count cPos = 0 := List.count_eq_zero.mpr (by simp [hne])
    rcases (hiff.1 s (by simp)).imp Eq.symm Eq.symm with rfl | rfl
    · simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        scanList, List.count_append, List.count_singleton_self, hc1, add_zero]
      rw [p12Step_ok hp (by omega : ((k + (u.count cPos + 1) - u.count cNeg : ℕ) : ℤ) + -1 =
        ((k + u.count cPos - u.count cNeg : ℕ) : ℤ)), Option.bind_some]; exact ih k hab'
    · have hle1 : u.count cNeg + 1 ≤ k + u.count cPos :=
        by simpa [List.count_append, hc2] using hiff.2 (u ++ [cNeg]) [] (by simp)
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        scanList, List.count_append, List.count_singleton_self, hc2, add_zero]
      rw [p12Step_ok hn (by omega : ((k + u.count cPos - (u.count cNeg + 1) : ℕ) : ℤ) + 1 =
        ((k + u.count cPos - u.count cNeg : ℕ) : ℤ)), Option.bind_some]; exact ih k hab'
private theorem scan10_iff : ∀ u k q' c',
    scanList (10, k) u = some (q', c') ↔ q' = 10 ∧ abPref .b .a k u ∧ c' + u.count .a = k + u.count .b
  | [], k, q', c' => ⟨fun h => by cases h; exact ⟨rfl, trivial, rfl⟩,
      fun ⟨hq, _, hc⟩ => by subst hq; simp at hc; subst hc; rfl⟩
  | s :: xs, k, q', c' => by
      cases s with
      | c => simp [scanList, p12Step_none (rfl : prop12TransFn 10 (.sym .c) = none), abPref]
      | hash => simp [scanList, p12Step_none (rfl : prop12TransFn 10 (.sym .hash) = none), abPref]
      | a =>
          simp only [scanList]; by_cases hk : 0 < k
          · rw [p12Step_ok (show prop12TransFn 10 (.sym .a) = some (-1, .R, 10) from rfl)
              (by omega : (k : ℤ) + -1 = ((k - 1 : ℕ) : ℤ)), Option.bind_some, scan10_iff xs (k - 1) q' c']
            simp [abPref]; intro _; exact ⟨fun ⟨hb, hc⟩ => ⟨⟨hk, hb⟩, by omega⟩, fun ⟨⟨_, hb⟩, hc⟩ => ⟨hb, by omega⟩⟩
          · simp [p12Step, show prop12TransFn 10 (.sym .a) = some (-1, .R, 10) from rfl,
              show ¬ (0 : ℤ) ≤ (k : ℤ) + -1 by omega, abPref, hk]
      | b =>
          simp only [scanList, p12Step_ok (show prop12TransFn 10 (.sym .b) = some (1, .R, 10) from rfl)
            (by omega : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ)), Option.bind_some, scan10_iff xs (k + 1) q' c']
          simp [abPref]; intro _ _; exact ⟨fun _ => by omega, fun _ => by omega⟩
private def splitSym (sym : Prop12Sym) : List Prop12Sym → ℕ × List Prop12Sym
  | x :: xs => if x = sym then let r := splitSym sym xs; (r.1 + 1, r.2) else (0, x :: xs)
  | [] => (0, [])
private theorem splitSym_spec (sym : Prop12Sym) : ∀ xs,
    xs = List.replicate (splitSym sym xs).1 sym ++ (splitSym sym xs).2 ∧
    ((splitSym sym xs).2 = [] ∨ ∃ y ys, (splitSym sym xs).2 = y :: ys ∧ y ≠ sym)
  | [] => ⟨rfl, Or.inl rfl⟩
  | x :: xs => by
      by_cases h : x = sym
      · subst x; obtain ⟨h1, h2⟩ := splitSym_spec sym xs
        exact ⟨by simp [splitSym, List.replicate_succ]; exact h1, by simp only [splitSym, ↓reduceIte]; exact h2⟩
      · exact ⟨by simp [splitSym, h], Or.inr ⟨x, xs, by simp [splitSym, h], h⟩⟩
private theorem getLast?_rep (sym : Prop12Sym) : ∀ m, 0 < m → (List.replicate m sym).getLast? = some sym
  | 1, _ => rfl | m + 2, _ => by simpa [List.replicate_succ] using getLast?_rep sym (m + 1) (Nat.succ_pos _)
private theorem toProp12BlockWord : ∀ n (w : List Prop12Sym), w.length ≤ n → (∀ z ∈ w, z = .a ∨ z = .b) →
    w.head? = some .a → w.getLast? = some .b →
    ∃ bs : List (ℕ × ℕ), bs ≠ [] ∧ (∀ p ∈ bs, 0 < p.1 ∧ 0 < p.2) ∧ w = prop12BlockWord bs
  | 0, w, hl, _, hh, _ => by cases w with | nil => cases hh | cons => simp at hl
  | n + 1, w, hl, hab, hh, hg => by
      obtain ⟨hwuv, htail⟩ := splitSym_spec .a w
      set r := (splitSym .a w).1 with hr_def; set v := (splitSym .a w).2 with hv_def
      have hu_pos : 0 < r := by cases w with | nil => cases hh | cons _ _ => cases hh; simp [hr_def, splitSym]
      have hv_ne : v ≠ [] := fun h => by
        rw [h, List.append_nil] at hwuv; rw [hwuv, getLast?_rep .a r hu_pos] at hg; cases hg
      rcases htail with hnil | ⟨s, v', hveq, hs_ne⟩
      · exact absurd hnil hv_ne
      · have hs_b : s = .b := (hab s (by rw [hwuv, hveq]; simp)).elim (fun h => absurd h hs_ne) id
        subst s; obtain ⟨hv_eq, htail2⟩ := splitSym_spec .b v
        set s₁ := (splitSym .b v).1 with hs1_def; set w' := (splitSym .b v).2 with hw'_def
        have hv1_pos : 0 < s₁ := by simp [hs1_def, hveq, splitSym]
        rcases htail2 with hw' | ⟨y, w'', hw', hy_ne⟩
        · exact ⟨[(r, s₁)], by simp, by simp [hu_pos, hv1_pos],
            by rw [hwuv, hv_eq, hw', List.append_nil, prop12BlockWord, prop12BlockWord, List.append_nil]⟩
        · have hy_a : y = .a := (hab y (by rw [hwuv, hv_eq, hw']; simp)).elim id (fun h => absurd h hy_ne)
          have hw'_len : w'.length ≤ n := by
            have := congrArg List.length (by rw [hwuv, hv_eq] : w = List.replicate r .a ++ (List.replicate s₁ .b ++ w'))
            simp at this; omega
          have hw'_gl : w'.getLast? = some .b := by
            rwa [hwuv, List.getLast?_append_of_ne_nil _ hv_ne, hv_eq,
              List.getLast?_append_of_ne_nil _ (by simp [hw'])] at hg
          obtain ⟨bs', _, hpos', hbw⟩ := toProp12BlockWord n w' hw'_len
            (fun z hz => hab z (by rw [hwuv, hv_eq]; simp [hz])) (by simp [hw', hy_a]) hw'_gl
          exact ⟨(r, s₁) :: bs', by simp,
            fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨hu_pos, hv1_pos⟩) (hpos' p),
            by rw [hwuv, hv_eq, hbw, prop12BlockWord, List.append_assoc]⟩
private theorem scan24_fwd : ∀ (bs : List (ℕ × ℕ)) (p : ℕ × ℕ), 0 < p.2 → (∀ q ∈ bs, 0 < q.1 ∧ 0 < q.2) →
    ∀ c, scanList (24, c) (prop12BlockWord (p :: bs)) =
      if (p :: bs).length ≤ c then some (25, c - (p :: bs).length) else none
  | [], (r, s), hs, _, c => by
      simp only [prop12BlockWord, List.append_nil, scanList_append,
        scanList_rep_add 24 .a .R 0 rfl, mul_zero, add_zero, Option.bind_some]
      cases hs' : s with | zero => omega | succ s' =>
      simp only [List.replicate_succ, scanList]; by_cases hc : 1 ≤ c
      · rw [p12Step_ok (show prop12TransFn 24 (.sym .b) = some (-1, .R, 25) from rfl)
          (by omega : (c : ℤ) + -1 = ((c - 1 : ℕ) : ℤ)), Option.bind_some,
          scanList_rep_add 25 .b .R 0 rfl, mul_zero, add_zero]; simp [hc]
      · simp [p12Step, show prop12TransFn 24 (.sym .b) = some (-1, .R, 25) from rfl,
          show ¬ (0 : ℤ) ≤ (c : ℤ) + -1 by omega, hc]
  | (r', s') :: bs, (r, s), hs, hbs, c => by
      have h1 := scan24_fwd [] (r, s) hs (by simp) c; have hq := hbs (r', s') List.mem_cons_self
      simp only [prop12BlockWord, List.append_nil, List.length_singleton] at h1
      change scanList (24, c) ((List.replicate r .a ++ List.replicate s .b) ++ prop12BlockWord ((r', s') :: bs)) = _
      rw [scanList_append, h1]; cases hr' : r' with | zero => omega | succ r'' =>
      by_cases hc : 1 ≤ c
      · simp only [hc, ↓reduceIte, Option.bind_some, prop12BlockWord, List.replicate_succ, List.cons_append, scanList,
          p12Step_ok0 (show prop12TransFn 25 (.sym .a) = some (0, .R, 24) from rfl) (c - 1)]
        have h2 := scan24_fwd bs (r'', s') hq.2 (fun z hz => hbs z (List.mem_cons_of_mem _ hz)) (c - 1)
        simp only [prop12BlockWord] at h2; rw [h2]; simp only [List.length_cons]
        split_ifs <;> first | rfl | omega | (congr 2; omega)
      · simp [hc]; omega
private theorem scan27_bwd (s r c : ℕ) (hr : 0 < r) :
    scanList (27, c) (List.replicate s .b ++ List.replicate r .a) = some (28, c) := by
  rw [scanList_append, scanList_rep_add 27 .b .L 0 rfl]; simp only [mul_zero, add_zero, Option.bind_some]
  cases hr' : r with | zero => omega | succ r' =>
  simp only [List.replicate_succ, scanList, p12Step_ok0 (show prop12TransFn 27 (.sym .a) = some (0, .L, 28) from rfl) c,
    Option.bind_some, scanList_rep_add 28 .a .L 0 rfl, mul_zero, add_zero]
private theorem scan28_bwd : ∀ (bs : List (ℕ × ℕ)), (∀ p ∈ bs, 0 < p.1 ∧ 0 < p.2) →
    ∀ c, scanList (28, c) (prop12BlockWord bs).reverse = some (28, c + 2 * bs.length)
  | bs, hbs, c => by
      induction bs using List.reverseRecOn generalizing c with
      | nil => simp [prop12BlockWord, scanList]
      | append_singleton ps p ih =>
          rcases p with ⟨r, s⟩; have hp := hbs (r, s) (by simp)
          rw [prop12BlockWord_append, List.reverse_append]
          simp only [prop12BlockWord, List.append_nil, List.reverse_append, List.reverse_replicate]
          rw [scanList_append]; cases hs' : s with | zero => omega | succ s' =>
          simp only [List.replicate_succ, List.cons_append, scanList,
            p12Step_ok (show prop12TransFn 28 (.sym .b) = some (2, .L, 27) from rfl)
              (by omega : (c : ℤ) + 2 = ((c + 2 : ℕ) : ℤ)), Option.bind_some]
          rw [scan27_bwd s' r (c + 2) hp.1, Option.bind_some,
            ih (fun z hz => hbs z (List.mem_append_left _ hz)) (c + 2)]; simp; ring
private theorem scan26_bwd (ps : List (ℕ × ℕ)) (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hps : ∀ p ∈ ps, 0 < p.1 ∧ 0 < p.2) (c : ℕ) :
    scanList (26, c) (prop12BlockWord (ps ++ [(r, s)])).reverse = some (28, c + 2 * (ps ++ [(r, s)]).length) := by
  rw [prop12BlockWord_append, List.reverse_append]
  simp only [prop12BlockWord, List.append_nil, List.reverse_append, List.reverse_replicate]
  rw [scanList_append]; cases hs' : s with | zero => omega | succ s' =>
  simp only [List.replicate_succ, List.cons_append, scanList,
    p12Step_ok (show prop12TransFn 26 (.sym .b) = some (2, .L, 27) from rfl)
      (by omega : (c : ℤ) + 2 = ((c + 2 : ℕ) : ℤ)), Option.bind_some]
  rw [scan27_bwd s' r (c + 2) hr, Option.bind_some, scan28_bwd ps hps (c + 2)]; simp; ring
private theorem p12_abLoop (q : Fin 31) (d : Dir) (h0 : prop12TransFn q (.sym .a) = some (0, d, q) ∧
    prop12TransFn q (.sym .b) = some (0, d, q)) (xs : List Prop12Sym) (c : ℕ)
    (hxs : ∀ s ∈ xs, s = .a ∨ s = .b) : scanList (q, c) xs = some (q, c) :=
  scanList_loop_of q (fun s => s = .a ∨ s = .b)
    (fun _ hs => hs.elim (fun h => h ▸ ⟨d, h0.1⟩) (fun h => h ▸ ⟨d, h0.2⟩)) xs c hxs
private theorem p12_pass12 {n r₀ s₀ : ℕ} {rest : List (ℕ × ℕ)} (hs₀ : 0 < s₀)
    (hdp : dyckPref 0 (prop12BlockWord ((r₀, s₀) :: rest))) :
    let w := prop12BlockWord ((r₀, s₀) :: rest); let x := List.replicate n .c ++ [.hash] ++ w
    let v := List.replicate s₀ .b ++ prop12BlockWord rest
    p12Bwd x (6, w.count .a - w.count .b) = some (8, 0) ∧
    (∀ st, p12Fwd x (8, 0) = some st ↔ dyckCoPref 0 v ∧ st = (11, v.count .b - v.count .a)) ∧
    (dyckCoPref 0 v → p12Bwd x (11, v.count .b - v.count .a) = if n ≤ r₀ then some (13, r₀ - n) else none) := by
  intro w x v
  have hxrev : x.reverse = w.reverse ++ [.hash] ++ List.replicate n .c := by
    simp [x, List.append_assoc, List.reverse_replicate]
  refine ⟨?_, ?_, ?_⟩
  · simp only [p12Bwd, hxrev, scanList_append, Option.bind_eq_bind,
      show scanList (6, w.count .a - w.count .b) w.reverse = some (6, 0) from
        by simpa using scan_dyck_bwd 6 .a .b (by decide) rfl rfl w 0 ((dyckPref_eq_abPref w 0).mp hdp),
      Option.bind_some, scanList, p12Step_ok0 (show prop12TransFn 6 (.sym .hash) = some (0, .L, 7) from rfl) 0,
      scanList_rep_add 7 .c .L 0 rfl, mul_zero, add_zero,
      p12Step_ok0 (show prop12TransFn 7 .leftEnd = some (0, .R, 8) from rfl) 0]
  · cases hs' : s₀ with | zero => omega | succ s' =>
    let u := List.replicate s' .b ++ prop12BlockWord rest
    have hwv : w = List.replicate r₀ .a ++ .b :: u := by
      simp [w, u, prop12BlockWord, hs', List.replicate_succ, List.append_assoc]
    have hv_eq : v = .b :: u := by simp [v, u, hs', List.replicate_succ]
    simp only [p12Fwd, x, hwv, scanList_append, Option.bind_eq_bind, scanList_rep_add 8 .c .R 0 rfl, mul_zero,
      add_zero, Option.bind_some, scanList,
      p12Step_ok0 (show prop12TransFn 8 (.sym .hash) = some (0, .R, 9) from rfl) 0, scanList_rep_add 9 .a .R 0 rfl,
      p12Step_ok (show prop12TransFn 9 (.sym .b) = some (1, .R, 10) from rfl) (by decide : (0 : ℤ) + 1 = ((1 : ℕ) : ℤ))]
    rintro ⟨q, c⟩; cases h10 : scanList (10, 1) u with
    | none =>
        simp only [Option.bind_none, reduceCtorEq, false_iff]; rintro ⟨hdc, _⟩
        have hle := ((abPref_iff .b .a (by decide) v 0).mp ((dyckCoPref_eq_abPref v 0).mp hdc)).2 v [] (by simp)
        have hab := (scan10_iff u 1 10 (v.count .b - v.count .a)).mpr
          ⟨rfl, by simpa [dyckCoPref_eq_abPref, hv_eq, abPref] using hdc, by simp [hv_eq] at hle ⊢; omega⟩
        rw [h10] at hab; cases hab
    | some st₁ =>
        rcases st₁ with ⟨q₁, c₁⟩; obtain ⟨rfl, hab, hc1⟩ := (scan10_iff u 1 q₁ c₁).mp h10
        simp only [Option.bind_some, p12Step_ok0 (show prop12TransFn 10 .rightEnd = some (0, .L, 11) from rfl) c₁,
          Option.some.injEq, Prod.mk.injEq, dyckCoPref_eq_abPref, hv_eq, abPref]
        rw [show (Prop12Sym.b :: u).count .a = u.count .a by simp,
          show (Prop12Sym.b :: u).count .b = u.count .b + 1 by simp]
        exact ⟨fun ⟨hq, hc⟩ => ⟨hab, hq.symm, by omega⟩, fun ⟨_, hq, hc⟩ => ⟨hq.symm, by omega⟩⟩
  · intro hdc; have hwv : x.reverse = v.reverse ++ List.replicate r₀ .a ++ [.hash] ++ List.replicate n .c := by
      simp [x, w, prop12BlockWord, v, List.append_assoc, List.reverse_replicate]
    simp only [p12Bwd, hwv, scanList_append, Option.bind_eq_bind,
      show scanList (11, v.count .b - v.count .a) v.reverse = some (11, 0) from
        by simpa using scan_dyck_bwd 11 .b .a (by decide) rfl rfl v 0 ((dyckCoPref_eq_abPref v 0).mp hdc),
      Option.bind_some, scanList_rep_add 11 .a .L 1 rfl, mul_one, zero_add,
      scanList, p12Step_ok0 (show prop12TransFn 11 (.sym .hash) = some (0, .L, 12) from rfl) r₀,
      scanList_rep_sub 12 .c .L 1 rfl, mul_one]
    by_cases hnr : n ≤ r₀ <;>
      simp [hnr, p12Step_ok0 (show prop12TransFn 12 .leftEnd = some (0, .R, 13) from rfl) (r₀ - n)]
private theorem p12_pass345 {n r₀ s₀ : ℕ} {rest ps : List (ℕ × ℕ)} {rₙ sₙ : ℕ}
    (hs₀ : 0 < s₀) (hrₙ : 0 < rₙ) (hsₙ : 0 < sₙ)
    (hpos_all : ∀ p ∈ (r₀, s₀) :: rest, 0 < p.1 ∧ 0 < p.2) (hl : (r₀, s₀) :: rest = ps ++ [(rₙ, sₙ)]) :
    let bs := (r₀, s₀) :: rest; let w := prop12BlockWord bs; let x := List.replicate n .c ++ [.hash] ++ w
    (n ≤ r₀ → p12Fwd x (13, r₀ - n) = if r₀ ≤ n then some (16, 0) else none) ∧
    p12Bwd x (16, 0) = (if n ≤ sₙ then some (19, sₙ - n) else none) ∧
    (n ≤ sₙ → p12Fwd x (19, sₙ - n) = some (21, sₙ + n)) ∧
    (n ≤ sₙ → p12Bwd x (21, sₙ + n) = if sₙ ≤ n then some (23, 0) else none) ∧
    p12Fwd x (23, 0) = (if bs.length ≤ n then some (26, n - bs.length) else none) ∧
    (bs.length ≤ n → p12Bwd x (26, n - bs.length) = if n ≤ bs.length then some (30, 0) else none) := by
  intro bs w x
  have hps : ∀ p ∈ ps, 0 < p.1 ∧ 0 < p.2 := fun p hp => hpos_all p (by rw [hl]; exact List.mem_append_left _ hp)
  have hab_rest := (prop12BlockWord_counts rest).2.2.2; have hab_w := (prop12BlockWord_counts bs).2.2.2
  have hrev : x.reverse = List.replicate sₙ .b ++ [.a] ++
      (List.replicate (rₙ - 1) .a ++ (prop12BlockWord ps).reverse) ++ [.hash] ++ List.replicate n .c := by
    have hwb : w = prop12BlockWord ps ++ List.replicate rₙ .a ++ List.replicate sₙ .b := by
      rw [show w = prop12BlockWord (ps ++ [(rₙ, sₙ)]) from congrArg prop12BlockWord hl, prop12BlockWord_append]
      simp only [prop12BlockWord, List.append_nil, List.append_assoc]
    cases hrₙ' : rₙ with | zero => omega | succ rₙ' =>
    rw [show x = List.replicate n .c ++ [.hash] ++ w from rfl, hwb, hrₙ']
    simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil, List.nil_append]
    simp [List.replicate_succ, List.append_assoc]
  have hab_ps_rev : ∀ s ∈ (prop12BlockWord ps).reverse, s = .a ∨ s = .b :=
    fun s hs => (prop12BlockWord_counts ps).2.2.2 s (List.mem_reverse.mp hs)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hnr; cases hs' : s₀ with | zero => omega | succ s' =>
    have hxw : x = List.replicate n .c ++ [.hash] ++ List.replicate r₀ .a ++
        [.b] ++ (List.replicate s' .b ++ prop12BlockWord rest) := by
      simp [x, w, bs, prop12BlockWord, hs', List.replicate_succ, List.append_assoc]
    simp only [p12Fwd, hxw, scanList_append, Option.bind_eq_bind, scanList_rep_add 13 .c .R 2 rfl, Option.bind_some,
      scanList, p12Step_ok (show prop12TransFn 13 (.sym .hash) = some (0, .R, 14) from rfl)
        (by omega : ((r₀ - n + n * 2 : ℕ) : ℤ) + 0 = ((r₀ + n : ℕ) : ℤ)), scanList_rep_sub 14 .a .R 2 rfl]
    by_cases hrn : r₀ ≤ n
    · simp only [show r₀ * 2 ≤ r₀ + n by omega, ↓reduceIte, Option.bind_some,
        p12Step_ok (show prop12TransFn 14 (.sym .b) = some (0, .R, 15) from rfl)
          (by omega : ((r₀ + n - r₀ * 2 : ℕ) : ℤ) + 0 = 0), scanList_rep_add 15 .b .R 0 rfl, mul_zero, add_zero,
        p12_abLoop 15 .R ⟨rfl, rfl⟩ (prop12BlockWord rest) 0 hab_rest,
        p12Step_ok0 (show prop12TransFn 15 .rightEnd = some (0, .L, 16) from rfl) 0, hrn]
    · simp [show ¬ r₀ * 2 ≤ r₀ + n by omega, hrn]
  · simp only [p12Bwd, hrev, scanList_append, Option.bind_eq_bind, scanList_rep_add 16 .b .L 1 rfl, zero_add,
      mul_one, Option.bind_some, scanList, p12Step_ok0 (show prop12TransFn 16 (.sym .a) = some (0, .L, 17) from rfl) sₙ,
      scanList_rep_add 17 .a .L 0 rfl, mul_zero, add_zero,
      p12_abLoop 17 .L ⟨rfl, rfl⟩ (prop12BlockWord ps).reverse sₙ hab_ps_rev,
      p12Step_ok0 (show prop12TransFn 17 (.sym .hash) = some (0, .L, 18) from rfl) sₙ,
      scanList_rep_sub 18 .c .L 1 rfl, mul_one]
    by_cases hns : n ≤ sₙ <;>
      simp [hns, p12Step_ok0 (show prop12TransFn 18 .leftEnd = some (0, .R, 19) from rfl) (sₙ - n)]
  · intro hns; simp only [p12Fwd, x, scanList_append, Option.bind_eq_bind, scanList_rep_add 19 .c .R 2 rfl,
      Option.bind_some, scanList, p12Step_ok (show prop12TransFn 19 (.sym .hash) = some (0, .R, 20) from rfl)
        (by omega : ((sₙ - n + n * 2 : ℕ) : ℤ) + 0 = ((sₙ + n : ℕ) : ℤ)),
      p12_abLoop 20 .R ⟨rfl, rfl⟩ w (sₙ + n) hab_w,
      p12Step_ok0 (show prop12TransFn 20 .rightEnd = some (0, .L, 21) from rfl) (sₙ + n)]
  · intro hns
    have h22 : ∀ xs, scanList (22, 0) xs = some (22, 0) := fun xs =>
      scanList_loop_of 22 (fun _ => True) (fun s _ => by cases s <;> exact ⟨.L, rfl⟩) xs 0 (fun _ _ => trivial)
    simp only [p12Bwd, hrev, scanList_append, Option.bind_eq_bind, scanList_rep_sub 21 .b .L 2 rfl]
    by_cases hsn : sₙ ≤ n
    · simp only [show sₙ * 2 ≤ sₙ + n by omega, ↓reduceIte, Option.bind_some, scanList,
        p12Step_ok (show prop12TransFn 21 (.sym .a) = some (0, .L, 22) from rfl)
          (by omega : ((sₙ + n - sₙ * 2 : ℕ) : ℤ) + 0 = 0),
        p12Step_ok0 (show prop12TransFn 22 (.sym .hash) = some (0, .L, 22) from rfl) 0,
        h22, p12Step_ok0 (show prop12TransFn 22 .leftEnd = some (0, .R, 23) from rfl) 0, hsn]
    · simp [show ¬ sₙ * 2 ≤ sₙ + n by omega, hsn]
  · simp only [p12Fwd, x, w, bs, scanList_append, Option.bind_eq_bind, scanList_rep_add 23 .c .R 1 rfl, zero_add,
      mul_one, Option.bind_some, scanList,
      p12Step_ok0 (show prop12TransFn 23 (.sym .hash) = some (0, .R, 24) from rfl) n,
      scan24_fwd rest (r₀, s₀) hs₀ (fun z hz => hpos_all z (List.mem_cons_of_mem _ hz)) n]
    by_cases hbn : ((r₀, s₀) :: rest).length ≤ n
    · simp only [hbn, ↓reduceIte, Option.bind_some,
        p12Step_ok0 (show prop12TransFn 25 .rightEnd = some (0, .L, 26) from rfl) (n - ((r₀, s₀) :: rest).length)]
    · simp only [hbn, ↓reduceIte, Option.bind_none]
  · intro hbn
    have hxrev : x.reverse = (prop12BlockWord bs).reverse ++ [.hash] ++ List.replicate n .c := by
      simp [x, w, List.append_assoc, List.reverse_replicate]
    have hbs_hl : bs = ps ++ [(rₙ, sₙ)] := hl; simp only [p12Bwd, hxrev, scanList_append, Option.bind_eq_bind]
    rw [hbs_hl, scan26_bwd ps rₙ sₙ hrₙ hsₙ hps (n - (ps ++ [(rₙ, sₙ)]).length), ← hbs_hl]
    simp only [Option.bind_some, scanList,
      p12Step_ok (show prop12TransFn 28 (.sym .hash) = some (0, .L, 29) from rfl)
        (by omega : ((n - bs.length + 2 * bs.length : ℕ) : ℤ) + 0 = ((n + bs.length : ℕ) : ℤ)),
      scanList_rep_sub 29 .c .L 2 rfl]
    by_cases hnb : n ≤ bs.length
    · simp [show n * 2 ≤ n + bs.length by omega, hnb,
        p12Step_ok (show prop12TransFn 29 .leftEnd = some (0, .R, 30) from rfl)
          (by omega : ((n + bs.length - n * 2 : ℕ) : ℤ) + 0 = 0)]
    · simp [show ¬ n * 2 ≤ n + bs.length by omega, hnb]
private theorem p12RunPasses_iff_prop12Lang (x : List Prop12Sym) :
    (p12RunPasses x).elim False (fun s => s.1 = 30) ↔ x ∈ prop12Lang := by
  have hs0 : p12Step 0 0 .leftEnd = some (1, 0) :=
    p12Step_ok0 (show prop12TransFn 0 .leftEnd = some (0, .R, 1) from rfl) 0
  constructor
  · intro hp; cases hrun : p12RunPasses x with | none => simp [hrun] at hp | some s30 =>
    simp only [p12RunPasses, hs0, Option.bind_eq_bind, Option.bind_some] at hrun
    cases hf1 : p12Fwd x (1, 0) with | none => simp only [hf1, Option.bind_none, reduceCtorEq] at hrun | some s₁ =>
    simp only [hf1, Option.bind_some] at hrun
    rcases (pass1_fwd_iff x s₁).mp hf1 with ⟨hs1, n, w, hn, rfl, hdp, hhd, hgl, hcnt1⟩
    obtain rfl : s₁ = (6, w.count .a - w.count .b) := Prod.ext hs1 (by omega)
    have hab := ((abPref_iff .a .b (by decide) w 0).mp ((dyckPref_eq_abPref w 0).mp hdp)).1
    obtain ⟨bs, hbs, hpos, rfl⟩ := toProp12BlockWord w.length w le_rfl hab hhd hgl
    obtain ⟨⟨r₀, s₀⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil hbs
    obtain ⟨⟨rₙ, sₙ⟩, ps', hrev_eq⟩ := List.exists_cons_of_ne_nil (by simp : ((r₀, s₀) :: rest).reverse ≠ [])
    let ps := ps'.reverse
    have hl : (r₀, s₀) :: rest = ps ++ [(rₙ, sₙ)] := by simpa [ps] using congrArg List.reverse hrev_eq
    have h0p := hpos (r₀, s₀) (by simp); have hnp := hpos (rₙ, sₙ) (by rw [hl]; simp)
    obtain ⟨hb1, hf2, hb2⟩ := p12_pass12 (n := n) h0p.2 hdp
    obtain ⟨hf3, hb3, hf4, hb4, hf5, hb5⟩ := p12_pass345 (n := n) h0p.2 hnp.1 hnp.2 hpos hl
    rw [hb1, Option.bind_some] at hrun
    cases hf2h : p12Fwd (List.replicate n .c ++ [.hash] ++ prop12BlockWord ((r₀, s₀) :: rest)) (8, 0) with
    | none => simp only [hf2h, Option.bind_none, reduceCtorEq] at hrun | some s₂ =>
    simp only [hf2h, Option.bind_some] at hrun; obtain ⟨hdc, rfl⟩ := (hf2 s₂).mp hf2h; rw [hb2 hdc] at hrun
    have hnr : n ≤ r₀ := by by_contra h; simp only [h, ↓reduceIte, Option.bind_none, reduceCtorEq] at hrun
    simp only [hnr, ↓reduceIte, Option.bind_some, hf3 hnr] at hrun
    have hrn : r₀ ≤ n := by by_contra h; simp only [h, ↓reduceIte, Option.bind_none, reduceCtorEq] at hrun
    simp only [hrn, ↓reduceIte, Option.bind_some, hb3] at hrun
    have hns : n ≤ sₙ := by by_contra h; simp only [h, ↓reduceIte, Option.bind_none, reduceCtorEq] at hrun
    simp only [hns, ↓reduceIte, Option.bind_some, hf4 hns, hb4 hns] at hrun
    have hsn : sₙ ≤ n := by by_contra h; simp only [h, ↓reduceIte, Option.bind_none, reduceCtorEq] at hrun
    simp only [hsn, ↓reduceIte, Option.bind_some, hf5] at hrun
    have hbn : ((r₀, s₀) :: rest).length ≤ n := by
      by_contra h; simp only [h, ↓reduceIte, Option.bind_none, reduceCtorEq] at hrun
    simp only [hbn, ↓reduceIte, Option.bind_some, hb5 hbn] at hrun
    have hnb : n ≤ ((r₀, s₀) :: rest).length := by by_contra h; simp only [h, ↓reduceIte, reduceCtorEq] at hrun
    exact ⟨n, _, hn, rfl, hn, hdp, ⟨List.replicate r₀ .a, _, by simp [prop12BlockWord, List.append_assoc],
      fun s hs => (List.mem_replicate.mp hs).2, hdc⟩, (r₀, s₀) :: rest, by omega, hpos,
      ⟨(r₀, s₀), rfl, by omega⟩, ⟨(rₙ, sₙ), by rw [hl]; simp, by omega⟩, rfl⟩
  · rintro ⟨n, w, hn, rfl, _, hdp, ⟨u, v, huv, hu, hdc⟩, bs, hbl, hpos, ⟨b₀, hb0, hb01⟩, ⟨bₙ, hbn, hbn2⟩, rfl⟩
    obtain ⟨⟨r₀, s₀⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil (by intro h; rw [h] at hbl; simp at hbl; omega : bs ≠ [])
    obtain ⟨⟨rₙ, sₙ⟩, ps', hrev_eq⟩ := List.exists_cons_of_ne_nil (by simp : ((r₀, s₀) :: rest).reverse ≠ [])
    let ps := ps'.reverse
    have hl : (r₀, s₀) :: rest = ps ++ [(rₙ, sₙ)] := by simpa [ps] using congrArg List.reverse hrev_eq
    have h0p := hpos (r₀, s₀) (by simp); have hnp := hpos (rₙ, sₙ) (by rw [hl]; simp)
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb0; subst hb0
    obtain rfl : (rₙ, sₙ) = bₙ := by rw [hl] at hbn; simpa using hbn
    dsimp only at hb01 hbn2; subst r₀; subst sₙ
    have hdc' : dyckCoPref 0 (List.replicate s₀ .b ++ prop12BlockWord rest) :=
      (prop12_u_eq_head h0p.1 h0p.2 rest (by simpa [prop12BlockWord, List.append_assoc] using huv) hu hdc).2 ▸ hdc
    have h1f : p12Fwd (List.replicate n .c ++ [.hash] ++ prop12BlockWord ((n, s₀) :: rest)) (1, 0) =
        some (6, (prop12BlockWord ((n, s₀) :: rest)).count .a - (prop12BlockWord ((n, s₀) :: rest)).count .b) := by
      let w := prop12BlockWord ((n, s₀) :: rest)
      have hhd : w.head? = some .a := by
        cases hr' : n with | zero => omega | succ => simp [w, prop12BlockWord, hr', List.replicate_succ]
      have hgl : w.getLast? = some .b := by
        dsimp only [w]; rw [hl, prop12BlockWord_append]; simp only [prop12BlockWord, List.append_nil]
        rw [← List.append_assoc,
          List.getLast?_append_of_ne_nil _ (by intro h; simp [List.replicate_eq_nil_iff] at h; omega)]
        exact getLast?_rep .b n hnp.2
      exact (pass1_fwd_iff _ (6, _)).mpr ⟨rfl, n, w, hn, rfl, hdp, hhd, hgl, by
        have hle := ((abPref_iff .a .b (by decide) w 0).mp ((dyckPref_eq_abPref w 0).mp hdp)).2 w [] (by simp)
        dsimp only [w] at hle ⊢; omega⟩
    obtain ⟨hb1, hf2, hb2⟩ := p12_pass12 (n := n) h0p.2 hdp
    obtain ⟨hf3, hb3, hf4, hb4, hf5, hb5⟩ := p12_pass345 (n := n) h0p.2 hnp.1 hn hpos hl
    simp only [p12RunPasses, hs0, Option.bind_eq_bind, Option.bind_some, h1f, hb1, (hf2 _).mpr ⟨hdc', rfl⟩,
      hb2 hdc', le_rfl, ↓reduceIte, hf3 le_rfl, hb3, hf4 le_rfl, hb4 le_rfl, hf5, hbl.le, hb5 hbl.le]; simp [hbl]

/-- **`prop12DOCN` language equality:** `prop12DOCN.language = prop12Lang`. -/
theorem prop12DOCN_language_eq : prop12DOCN.language = prop12Lang := by
  ext x; exact (p12_passes_bridge x).trans (p12RunPasses_iff_prop12Lang x)

/-- Parikh vector over `{c, #, a, b}` (`Fin 4 → ℕ`). -/
def prop12Parikh (x : List Prop12Sym) : Fin 4 → ℕ
  | 0 => x.count .c | 1 => x.count .hash | 2 => x.count .a | 3 => x.count .b

/-- Parikh image of a language over `Prop12Sym`. -/
def parikhImage (L : Language Prop12Sym) : Set (Fin 4 → ℕ) := {v | ∃ x ∈ L, prop12Parikh x = v}

/-- Pure-`ℕ` linear set generated by `base` and period list `periods`. -/
def LinearSet (base : Fin 4 → ℕ) (periods : List (Fin 4 → ℕ)) : Set (Fin 4 → ℕ) :=
  {v | ∃ coeffs : List ℕ, coeffs.length = periods.length ∧
    ∀ j : Fin 4, v j = base j + (List.zipWith (fun k p => k * p j) coeffs periods).sum}

/-- Pure-`ℕ` semilinear set (finite union of linear sets). -/
def SemilinearSet (sets : List ((Fin 4 → ℕ) × List (Fin 4 → ℕ))) : Set (Fin 4 → ℕ) :=
  {v | ∃ s ∈ sets, v ∈ LinearSet s.1 s.2}

private theorem parikh_prop12Lang_bound {x : List Prop12Sym} (hx : x ∈ prop12Lang) :
    prop12Parikh x 2 + prop12Parikh x 3 ≤ 2 * (prop12Parikh x 0 * prop12Parikh x 0) := by
  rcases hx with ⟨n, w, _, rfl, hb⟩
  have hab : ∀ s ∈ w, s = .a ∨ s = .b :=
    ((abPref_iff .a .b (by decide) w 0).mp ((dyckPref_eq_abPref w 0).mp hb.2.1)).1
  have hwc : w.count .c = 0 := List.count_eq_zero.mpr fun h => by rcases hab .c h with h1 | h1 <;> cases h1
  have hcnt_le : ∀ u : List Prop12Sym, u.count .a + u.count .b ≤ u.length := fun u => by
    induction u with | nil => simp | cons y _ ih => cases y <;> simp <;> omega
  dsimp only [prop12Parikh]
  simp only [List.count_append, List.count_replicate, hwc, List.count_cons, List.count_nil,
    show (Prop12Sym.c == .a) = false from rfl, show (Prop12Sym.hash == .a) = false from rfl,
    show (Prop12Sym.c == .b) = false from rfl, show (Prop12Sym.hash == .b) = false from rfl,
    show (Prop12Sym.c == .c) = true from rfl, show (Prop12Sym.hash == .c) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
  exact le_trans (hcnt_le w) (prop12_word_length_le hb)

/-- Non-semilinearity of `prop12Lang`'s Parikh image (`Proposition 12`). -/
theorem thm_prop12_parikh_not_semilinear :
    ¬ ∃ sets : List ((Fin 4 → ℕ) × List (Fin 4 → ℕ)), parikhImage prop12Lang = SemilinearSet sets := by
  rintro ⟨sets, heq⟩
  have hlin : ∀ {base periods} (_ : LinearSet base periods ⊆ parikhImage prop12Lang) {v}, v ∈ LinearSet base periods →
      v 2 + v 3 ≤ (base 2 + base 3 + (periods.map fun p => p 2 + p 3).sum) * (v 0 + 1) := by
    intro base periods hs v ⟨cs, hlen, hv⟩
    let k := 2 * (base 0 * base 0) + 1; let cs₀ := periods.map fun q => if q 0 == 0 then k else 0
    have hz0 : (List.zipWith (fun c q => c * q 0) cs₀ periods).sum = 0 := by
      dsimp [cs₀]; clear hv hs hlen cs
      induction periods with | nil => rfl | cons q _ ih =>
        simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih, add_zero]
        by_cases h0 : q 0 = 0 <;> simp [h0]
    have hle₀ : ∀ p ∈ periods, p 0 = 0 → k * (p 2 + p 3) ≤ (List.zipWith (fun c q => c * q 2) cs₀ periods).sum +
        (List.zipWith (fun c q => c * q 3) cs₀ periods).sum := fun p hp h0 => by
      dsimp [cs₀]; clear hv hs hlen cs hz0
      induction periods with | nil => cases hp | cons q _ ih =>
        simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
        rcases List.mem_cons.mp hp with rfl | hp'
        · simp [h0, Nat.mul_add]; omega
        · have := ih hp'; omega
    have hp0 : ∀ p ∈ periods, p 0 = 0 → p 2 + p 3 = 0 := fun p hp h0 => by
      obtain ⟨x, hx, hpx⟩ := hs ⟨cs₀, by simp [cs₀], fun _ => rfl⟩
      have hbd := hpx ▸ parikh_prop12Lang_bound hx; simp only [hz0, add_zero] at hbd; have := hle₀ p hp h0
      by_contra hnz; have hk1 := Nat.le_mul_of_pos_right k (by omega : 0 < p 2 + p 3); dsimp only [k] at hk1 this; omega
    have hsum0_aux : ∀ (cs' : List ℕ) (ps' : List (Fin 4 → ℕ)),
        (List.zipWith (fun c q => if 0 < q 0 then c else 0) cs' ps').sum ≤
          (List.zipWith (fun c q => c * q 0) cs' ps').sum := fun cs' => by
      induction cs' with | nil => intro _; simp | cons c _ ih =>
        intro ps'; cases ps' with | nil => simp | cons p ps' =>
        have := ih ps'; simp only [List.zipWith_cons_cons, List.sum_cons]
        by_cases h0 : 0 < p 0 <;> simp only [h0, ↓reduceIte]
        · have := Nat.le_mul_of_pos_right c h0; omega
        · omega
    have hsum0 := hv 0 ▸ le_trans (hsum0_aux cs periods) (Nat.le_add_left _ (base 0))
    have h23 : ∀ (cs' : List ℕ) (ps' : List (Fin 4 → ℕ)), cs'.length = ps'.length →
        (∀ p ∈ ps', p 0 = 0 → p 2 + p 3 = 0) →
        (List.zipWith (fun c q => c * q 2) cs' ps').sum + (List.zipWith (fun c q => c * q 3) cs' ps').sum ≤
        (List.zipWith (fun c q => if 0 < q 0 then c else 0) cs' ps').sum *
          (ps'.map fun p => p 2 + p 3).sum := fun cs' => by
      induction cs' with | nil => intro _ _ _; simp | cons c cs' ih =>
        intro ps' hl' hp'; cases ps' with | nil => simp at hl' | cons p ps' =>
        simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons]
        have ih' := ih ps' (Nat.succ.inj hl') (fun q hq => hp' q (List.mem_cons_of_mem _ hq))
        by_cases h0 : 0 < p 0
        · simp only [h0, ↓reduceIte]; have := (Nat.mul_add c (p 2) (p 3)).symm
          have : (c + (List.zipWith (fun c q => if 0 < q 0 then c else 0) cs' ps').sum) *
              (p 2 + p 3 + (ps'.map fun p => p 2 + p 3).sum) = c * (p 2 + p 3) +
              c * (ps'.map fun p => p 2 + p 3).sum + ((List.zipWith (fun c q => if 0 < q 0 then c else 0) cs' ps').sum *
              (p 2 + p 3) + (List.zipWith (fun c q => if 0 < q 0 then c else 0) cs' ps').sum *
              (ps'.map fun p => p 2 + p 3).sum) := by ring
          omega
        · have hz := hp' p List.mem_cons_self (by omega)
          simp only [h0, ↓reduceIte, show p 2 = 0 by omega, show p 3 = 0 by omega, Nat.mul_zero, Nat.zero_add]
          exact ih'
    rw [hv 2, hv 3]; have h1 := Nat.le_mul_of_pos_right (base 2 + base 3) (by omega : 0 < v 0 + 1)
    have h2 : (List.zipWith (fun c q => c * q 2) cs periods).sum + (List.zipWith (fun c q => c * q 3) cs periods).sum ≤
        (periods.map fun p => p 2 + p 3).sum * (v 0 + 1) := by
      rw [Nat.mul_comm _ (v 0 + 1)]
      exact le_trans (h23 cs periods hlen hp0) (Nat.mul_le_mul_right _ (le_trans hsum0 (Nat.le_succ _)))
    have := (Nat.add_mul (base 2 + base 3) (periods.map fun p => p 2 + p 3).sum (v 0 + 1)).symm; omega
  let M := (sets.map fun s => s.1 2 + s.1 3 + (s.2.map fun p => p 2 + p 3).sum).sum
  let n := M + 2; obtain ⟨hwm, hlen_w⟩ := prop12_witness_mem (by omega : 0 < n)
  rcases (by rw [← heq]; exact ⟨_, hwm, rfl⟩ :
      prop12Parikh (List.replicate n .c ++ [.hash] ++ prop12Witness n) ∈ SemilinearSet sets) with ⟨s, hs, hv⟩
  have hbd := le_trans (hlin (fun w hw => by rw [heq]; exact ⟨s, hs, hw⟩) hv)
    (Nat.mul_le_mul_right _ (List.le_sum_of_mem (List.mem_map.mpr ⟨s, hs, rfl⟩) : _ ≤ M))
  have hc := prop12BlockWord_counts (List.replicate n (n, n))
  have hwc : (prop12Witness n).count .c = 0 :=
    List.count_eq_zero.mpr fun h => by rcases hc.2.2.2 .c h with h1 | h1 <;> cases h1
  have hwab : (prop12Witness n).count .a + (prop12Witness n).count .b = (prop12Witness n).length := by
    change (prop12BlockWord _).count .a + (prop12BlockWord _).count .b = (prop12BlockWord _).length; omega
  have hv0 : prop12Parikh (List.replicate n .c ++ [.hash] ++ prop12Witness n) 0 = n := by
    dsimp only [prop12Parikh]; rw [List.count_append, List.count_append, hwc, List.count_replicate]; simp
  have hv23 : prop12Parikh (List.replicate n .c ++ [.hash] ++ prop12Witness n) 2 +
      prop12Parikh (List.replicate n .c ++ [.hash] ++ prop12Witness n) 3 = 2 * (n * n) := by
    dsimp only [prop12Parikh]; simp [List.count_append, List.count_replicate]; omega
  rw [hv0, hv23] at hbd; exact absurd hbd (Nat.not_le_of_lt (by
    rw [Nat.mul_left_comm 2 n n]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by dsimp [n]; omega) (by omega))
      (Nat.mul_le_mul_left _ (by dsimp [n]; omega))))

/-- Strict separation / nonsemilinearity (`Proposition 12`): there exists a language over `Prop12Sym`
recognized by a `0`-`ε` deterministic sweeping `2-OCN` (`InSweeping2DOCN`) whose Parikh image is not
semilinear. -/
theorem prop12_sweeping2DOCN_nonsemilinear :
    ∃ (L : Language Prop12Sym), InSweeping2DOCN L ∧ ¬ ∃ sets, parikhImage L = SemilinearSet sets :=
  ⟨prop12Lang, ⟨Fin 31, inferInstance, prop12DOCN, prop12DOCN_isWellFormed, prop12DOCN_isDeterministic,
    prop12DOCN_isSweeping, prop12DOCN_language_eq⟩, thm_prop12_parikh_not_semilinear⟩

end Proposition12

