/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PNP.Boppana97AverageSensitivityCore
import PNP.Boppana97DNFInfluenceBoundCore
import PNP.Boppana97AC0AvgSensTheorem
import PNP.Rossman19CriticalityCore
import PNP.KRWBlockCompositionCore
import PNP.UniversalRelationKRWLowerBound
import PNP.Ross15PartitionRestrictionCore
import PNP.Ross15BoundedDepthSwitchingCore

/-!
# Rossman Bounded-Depth Formula Parity Lower Bound, Average Sensitivity & Correlation (`§4.1`)

This module formalizes Sections 5–7 and the quantitative average-sensitivity, parity-correlation,
Khrapchenko, and formula-vs-circuit separation theorems of Benjamin Rossman, *The Average
Sensitivity of Bounded-Depth Formulas*, ECCC TR15-143 (2015), *FOCS* 2015
(`doi:10.1109/focs.2015.33`), *Computational Complexity* 27(2):209–223 (2018)
(`doi:10.1007/s00037-017-0156-0`).

## Main Results

1. **Universal Gate-Literal Deduplication & Truncation (`Section 1`):**
   - `ubVars`, `UBFormula.restrict`, and `ubTruncate w`: at every gate
     (`andList` / `orList`), annihilating constants and complementary direct literal pairs collapse,
     non-annihilating constants drop, direct literals are deduplicated on `(l.var, l.pos)`, and
     gates with `> w` distinct non-complementary literals collapse to their annihilator.
   - Proves `(ubTruncate w Φ).vars.card ≤ Φ.size * w` (`1 ≤ Φ.depth`),
     `disagreeProb ≤ Φ.size * 2^{-(w+1)}`, and non-layered `E_out` induction
     `eOut w Φ ≤ (2 * Φ.size^2 * w + Φ.size) * 2^{-w}`, yielding
     `avgSens Φ.eval ≤ avgSens (ubTruncate w Φ).eval + 4 * Φ.size^2 * w * 2^{-w}` (`[Ross15-Fix]`).
   - Explicit finite witnesses `ross15_e1_duplicate_literal_witness` (`[Ross15-E1]`) and
     `ross15_e2_nonlayered_mixed_depth_witness` (`[Ross15-E2]`).
2. **Average Sensitivity & Circuit-to-Formula Unfolding (`Section 2`):**
   - `ross15_theorem4_avgSens_bound` (Rossman Theorem 4): depth-`d+1` `UBFormula`s of size `s`
     satisfy `avgSens Φ.eval ≤ (210000 * (Real.log (max 1 s) / d + 1)) ^ d`.
   - `DeMorganAC0.toUBFormula` and `ross15_fact5_ac0_to_ubformula` (Fact 5): DAG unfolding with
     gate-wire deduplication producing equivalent depth-`C.depth` formulas of size
     `≤ (max 1 C.gates.length) ^ (C.depth - 1)`.
3. **Khrapchenko Deduplication, Parity Size LB & Correlation (`Section 3`):**
   - `UBFormula.toDedupDeMorganFormula` (`[Ross15-E4]`): converts `Φ` into binary `DeMorganFormula`
     with deduplicated gate literals (`leafSize ≤ max 1 (n * Φ.size)`), bridging to
     `UniversalRelationKRWLowerBound.parity_leafSize_lb` to deduce `n ≤ Φ.size` (`1 ≤ Φ.depth`).
   - `ross15_theorem3_parity_formula_lb` (Theorem 3): depth-`d+1` formulas computing `parityVec n`
     require `Real.exp ((1 / 200000 : ℝ) * d * (n^{1/d} - 1)) ≤ Φ.size` for all `d ≥ 1, n ≥ 1`.
   - `ross15_parity_correlation_general` and `ross15_parity_correlation_exp`: unqueried-star
     involution cancellation (`dtDepth (Φ|_{ρ}) < (stars ρ).card`) + Chernoff lower-tail bound
     on `|Stars(R_p)|` yielding sub-exponential parity correlation against depth-`d+1` formulas.
4. **Formulas vs. Circuits Separation (`Section 4`, Corollary 11):**
   - `ross15_corollary11_finite_separation`, `ross15_corollary11_superpoly_separation`, and
     `ross15_corollary11_strong_loglog_separation`.
-/

set_option autoImplicit false

namespace PNP.Ross15ParityCorrelationTheorem

open scoped BigOperators
open PNP.FiniteSearch
open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.Boppana97AC0AvgSensTheorem
open PNP.Rossman19CriticalityCore
open PNP.KRWBlockCompositionCore
open PNP.UniversalRelationKRWLowerBound
open PNP.MonotoneKWAndRazborovBarrier (parityFn parityFn_update_not)
open PNP.Ross15PartitionRestrictionCore
open PNP.Ross15BoundedDepthSwitchingCore

/-! ## Section 1: Universal Gate Deduplication, Truncation `[Ross15-Fix]`, and `E_out` Induction -/

private theorem varsList_append {n : ℕ} (as bs : List (UBFormula n)) :
    ubVarsList (as ++ bs) = ubVarsList as ∪ ubVarsList bs := by
  induction as with
  | nil => simp [ubVarsList]
  | cons a as ih => simp [ubVarsList, ih, Finset.union_assoc]

private theorem varsList_lits_card_le {n : ℕ} (lits : List (Lit n)) :
    (ubVarsList (lits.map UBFormula.lit)).card ≤ lits.length := by
  induction lits with
  | nil => simp [ubVarsList]
  | cons l ls ih =>
      simp only [List.map_cons, ubVarsList, ubVars, List.length_cons]
      have hle := Finset.card_union_le ({l.var} : Finset (Fin n)) (ubVarsList (ls.map UBFormula.lit))
      simp only [Finset.card_singleton] at hle
      omega

private theorem varsList_nonLit_card_le {n : ℕ} {w : ℕ} (_hw : 1 ≤ w) (cs : List (UBFormula n))
    (hchild : ∀ c ∈ cs, 1 ≤ c.depth → (ubVars (ubTruncate w c)).card ≤ c.size * w) :
    ∀ (nonLit : List (UBFormula n)),
      nonLit.Sublist (cs.map (ubTruncate w)) →
      (∀ c ∈ nonLit, 1 ≤ c.depth) →
      (ubVarsList nonLit).card ≤ (UBFormula.sizeSum cs) * w := by
  induction cs with
  | nil =>
      intro nonLit hsub _
      obtain rfl := List.sublist_nil.mp hsub
      simp [ubVarsList, UBFormula.sizeSum]
  | cons a as ih =>
      intro nonLit hsub hdep
      rw [List.map_cons] at hsub
      simp only [UBFormula.sizeSum, Nat.add_mul]
      have hsub_ih := ih (fun c hc => hchild c (List.mem_cons_of_mem _ hc))
      cases hsub with
      | cons _ hrest =>
          exact (hsub_ih nonLit hrest hdep).trans (Nat.le_add_left _ _)
      | cons_cons _ hrest =>
          rename_i nl_tail
          simp only [ubVarsList]
          have hda : 1 ≤ a.depth :=
            Nat.le_trans (hdep _ List.mem_cons_self) (depth_ubTruncate_le w a)
          have ha := hchild a List.mem_cons_self hda
          have ht := hsub_ih nl_tail hrest (fun c hc => hdep c (List.mem_cons_of_mem _ hc))
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add ha ht)

/-- Truncated variable support bound: for `1 ≤ w` and `1 ≤ Φ.depth` (`1 ≤ Φ.size`),
`(ubVars (ubTruncate w Φ)).card ≤ Φ.size * w`, and always `≤ (max 1 Φ.size) * w`. -/
theorem ubVars_truncate_card_le {n w : ℕ} (hw : 1 ≤ w) (Φ : UBFormula n) :
    (ubVars (ubTruncate w Φ)).card ≤ (max 1 Φ.size) * w ∧
    (1 ≤ Φ.depth → (ubVars (ubTruncate w Φ)).card ≤ Φ.size * w) := by
  have hind : ∀ Ψ : UBFormula n,
      (1 ≤ Ψ.depth → (ubVars (ubTruncate w Ψ)).card ≤ Ψ.size * w) := by
    intro Ψ
    induction Ψ using UBFormula.ind with
    | hconst _ | hlit _ => intro h; simp [UBFormula.depth] at h
    | hand cs ih =>
        intro _
        simp only [ubTruncate, truncateGate, Bool.not_true, ubTruncateList_eq_map]
        cases hclean : cleanGateChildren false (cs.map (ubTruncate w)) with
        | none => simp [ubVars]
        | some p =>
            rcases p with ⟨lits, nonLit⟩
            dsimp only
            by_cases hlen : w < lits.length
            · simp [hlen, ubVars]
            · simp only [hlen, ↓reduceIte, ubVars, varsList_append]
              obtain ⟨_, hsub, hdep, _, _, _⟩ := cleanGateChildren_some_spec false _ hclean
              have hnl := varsList_nonLit_card_le hw cs ih nonLit hsub hdep
              have hl := varsList_lits_card_le lits
              simp only [UBFormula.size, Nat.add_mul, one_mul]
              exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hl.trans (by omega)) hnl)
    | hor cs ih =>
        intro _
        simp only [ubTruncate, truncateGate, Bool.not_false, ubTruncateList_eq_map]
        cases hclean : cleanGateChildren true (cs.map (ubTruncate w)) with
        | none => simp [ubVars]
        | some p =>
            rcases p with ⟨lits, nonLit⟩
            dsimp only
            by_cases hlen : w < lits.length
            · simp [hlen, ubVars]
            · simp only [hlen, ↓reduceIte, Bool.false_eq_true, ubVars, varsList_append]
              obtain ⟨_, hsub, hdep, _, _, _⟩ := cleanGateChildren_some_spec true _ hclean
              have hnl := varsList_nonLit_card_le hw cs ih nonLit hsub hdep
              have hl := varsList_lits_card_le lits
              simp only [UBFormula.size, Nat.add_mul, one_mul]
              exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hl.trans (by omega)) hnl)
  refine ⟨?_, hind Φ⟩
  by_cases hd : 1 ≤ Φ.depth
  · have hsz : 1 ≤ Φ.size := Φ.one_le_depth_iff_one_le_size.mp hd
    rw [max_eq_right hsz]
    exact hind Φ hd
  · have hd0 : Φ.depth = 0 := by omega
    cases Φ
    · simp [ubTruncate, ubVars]
    · simpa [ubTruncate, ubVars, UBFormula.size] using hw
    · simp [UBFormula.depth] at hd0
    · simp [UBFormula.depth] at hd0

/-- Exact count of assignments `x : Fin n → Bool` matching every literal `l ∈ lits` to `want`
when `(lits.map Lit.var).Nodup`: `#{x | ∀ l ∈ lits, l.eval x = want} = 2 ^ (n - lits.length)`. -/
private theorem card_assign_lits_eq {n : ℕ} (lits : List (Lit n))
    (hnod : (lits.map Lit.var).Nodup) (want : Bool) :
    (Finset.univ.filter (fun x : Fin n → Bool => ∀ l ∈ lits, l.eval x = want)).card =
      2 ^ (n - lits.length) := by
  classical
  have hfind_spec : ∀ {ls : List (Lit n)}, (ls.map Lit.var).Nodup →
      ∀ {i : Fin n} {l : Lit n},
        l ∈ ls → l.var = i → ls.find? (fun m => m.var == i) = some l := by
    intro ls hls i l hl hlv
    induction ls with
    | nil => cases hl
    | cons a as ih =>
        have ha_not : a.var ∉ as.map Lit.var := (List.nodup_cons.mp hls).1
        have hnod_as : (as.map Lit.var).Nodup := (List.nodup_cons.mp hls).2
        simp only [List.find?]
        rcases List.mem_cons.mp hl with rfl | has
        · simp [hlv]
        · have hne : a.var ≠ i := fun he =>
            ha_not (List.mem_map.mpr ⟨l, has, hlv.trans he.symm⟩)
          simp only [beq_iff_eq.not.mpr hne]
          exact ih hnod_as has
  let S : Finset (Fin n) := (lits.map Lit.var).toFinset
  have hScard : S.card = lits.length := by
    rw [List.toFinset_card_of_nodup hnod, List.length_map]
  have hle_n : lits.length ≤ n := by
    rw [← hScard]
    exact (Finset.card_le_univ S).trans (by simp)
  let A := {x : Fin n → Bool // ∀ l ∈ lits, l.eval x = want}
  let B := {i : Fin n // i ∉ S} → Bool
  have hfind_none : ∀ {i : Fin n}, i ∉ S → lits.find? (fun m => m.var == i) = none := by
    intro i hi
    apply List.find?_eq_none.mpr
    intro m hm hbeq
    have heq : m.var = i := beq_iff_eq.mp hbeq
    exact hi (List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, hm, heq⟩))
  let e : A ≃ B :=
    { toFun := fun x i => x.1 i.1
      invFun := fun y =>
        ⟨fun i =>
          match lits.find? (fun m => m.var == i) with
          | some l => (l.pos == want)
          | none => if hi : i ∉ S then y ⟨i, hi⟩ else false,
         fun l hl => by
           have hf := hfind_spec hnod hl rfl
           simp only [Lit.eval]
           cases hpos : l.pos <;> cases want <;> simp [hf, hpos]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        funext i
        dsimp only
        cases hf : lits.find? (fun m => m.var == i) with
        | none =>
            have hi : i ∉ S := fun hm => by
              obtain ⟨l, hl, hlv⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
              rw [hfind_spec hnod hl hlv] at hf
              cases hf
            simp [hi]
        | some l =>
            have hl : l ∈ lits := List.mem_of_find?_eq_some hf
            have hs_eq := List.find?_some hf
            have hlv : l.var = i := beq_iff_eq.mp hs_eq
            have hev := hx l hl
            simp only [Lit.eval] at hev
            rw [← hlv]
            cases hpos : l.pos <;> cases want <;> simp_all
      right_inv := fun y => by
        funext ⟨i, hi⟩
        dsimp only
        rw [hfind_none hi]
        simp [hi] }
  have hcardA : Fintype.card A =
      (Finset.univ.filter (fun x : Fin n → Bool => ∀ l ∈ lits, l.eval x = want)).card := by
    rw [Fintype.card_subtype]
  have hcardB : Fintype.card B = 2 ^ (n - lits.length) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_coe, hScard]
  rw [← hcardA, Fintype.card_congr e, hcardB]

/-- Clean list disagreement union bound for `gateEval`. -/
private theorem disagreeProb_gateList_ind {n : ℕ} (isAnd : Bool) (c_err : ℝ) :
    ∀ (cs cs' : List (UBFormula n)), cs.length = cs'.length →
      (∀ (a b : UBFormula n), (a, b) ∈ cs.zip cs' →
        disagreeProb a.eval b.eval ≤ (a.size : ℝ) * c_err) →
      disagreeProb (gateEval isAnd cs) (gateEval isAnd cs') ≤
        ((UBFormula.sizeSum cs : ℕ) : ℝ) * c_err
  | [], [], _, _ => by simp [disagreeProb, UBFormula.sizeSum]
  | a :: as, b :: bs, hlen, hpair => by
      have hlen' : as.length = bs.length := Nat.succ.inj hlen
      have ih := disagreeProb_gateList_ind isAnd c_err as bs hlen'
        (fun x y hxy => hpair x y (List.mem_cons_of_mem _ hxy))
      have hab := hpair a b List.mem_cons_self
      have hsub :
          disagreeProb (gateEval isAnd (a :: as)) (gateEval isAnd (b :: bs)) ≤
            disagreeProb a.eval b.eval + disagreeProb (gateEval isAnd as) (gateEval isAnd bs) := by
        unfold disagreeProb
        have hfilt :
            Finset.univ.filter (fun x : Fin n → Bool =>
                gateEval isAnd (a :: as) x ≠ gateEval isAnd (b :: bs) x) ⊆
              Finset.univ.filter (fun x => a.eval x ≠ b.eval x) ∪
              Finset.univ.filter (fun x => gateEval isAnd as x ≠ gateEval isAnd bs x) := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨h1, h2⟩
          apply hx
          rw [gateEval_cons, gateEval_cons, h1, h2]
        have hcard :
            ((Finset.univ.filter (fun x : Fin n → Bool =>
                gateEval isAnd (a :: as) x ≠ gateEval isAnd (b :: bs) x)).card : ℝ) ≤
              ((Finset.univ.filter (fun x => a.eval x ≠ b.eval x)).card : ℝ) +
              ((Finset.univ.filter (fun x =>
                  gateEval isAnd as x ≠ gateEval isAnd bs x)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hfilt).trans (Finset.card_union_le _ _)
        calc
          (2 : ℝ)⁻¹ ^ n * ((Finset.univ.filter (fun x : Fin n → Bool =>
              gateEval isAnd (a :: as) x ≠ gateEval isAnd (b :: bs) x)).card : ℝ)
              ≤ (2 : ℝ)⁻¹ ^ n * (((Finset.univ.filter (fun x => a.eval x ≠ b.eval x)).card : ℝ) +
                  ((Finset.univ.filter (fun x =>
                    gateEval isAnd as x ≠ gateEval isAnd bs x)).card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hcard (by positivity)
          _ = (2 : ℝ)⁻¹ ^ n * ((Finset.univ.filter (fun x => a.eval x ≠ b.eval x)).card : ℝ) +
                (2 : ℝ)⁻¹ ^ n * ((Finset.univ.filter (fun x =>
                  gateEval isAnd as x ≠ gateEval isAnd bs x)).card : ℝ) := by
                  ring
      simp only [UBFormula.sizeSum, Nat.cast_add]
      linarith

/-- Disagreement probability under truncation:
`disagreeProb Φ.eval (ubTruncate w Φ).eval ≤ Φ.size * (2 : ℝ)⁻¹ ^ (w + 1)` for all `w : ℕ`. -/
theorem disagreeProb_ubTruncate_le {n : ℕ} (w : ℕ) (Φ : UBFormula n) :
    disagreeProb Φ.eval (ubTruncate w Φ).eval ≤ (Φ.size : ℝ) * (2 : ℝ)⁻¹ ^ (w + 1) := by
  have hdis_trans : ∀ f g h : (Fin n → Bool) → Bool,
      disagreeProb f h ≤ disagreeProb f g + disagreeProb g h := by
    intro f g h
    unfold disagreeProb
    have hsub : Finset.univ.filter (fun x => f x ≠ h x) ⊆
        Finset.univ.filter (fun x => f x ≠ g x) ∪ Finset.univ.filter (fun x => g x ≠ h x) := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      by_contra hnot
      push Not at hnot
      exact hx (hnot.1.trans hnot.2)
    have hc : ((Finset.univ.filter (fun x => f x ≠ h x)).card : ℝ) ≤
        ((Finset.univ.filter (fun x => f x ≠ g x)).card : ℝ) +
          ((Finset.univ.filter (fun x => g x ≠ h x)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hmul := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity)
    rw [mul_add] at hmul
    exact hmul
  have hgate : ∀ (isAnd : Bool) (cs : List (UBFormula n)),
      (∀ c ∈ cs, disagreeProb c.eval ((ubTruncate w c)).eval ≤ (c.size : ℝ) * (2 : ℝ)⁻¹ ^ (w + 1)) →
      disagreeProb (gateEval isAnd cs) (truncateGate isAnd w (cs.map (ubTruncate w))).eval ≤
        ((1 + UBFormula.sizeSum cs : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (w + 1) := by
    intro isAnd cs ih
    have hcs : disagreeProb (gateEval isAnd cs) (gateEval isAnd (cs.map (ubTruncate w))) ≤
        ((UBFormula.sizeSum cs : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (w + 1) := by
      refine disagreeProb_gateList_ind isAnd ((2 : ℝ)⁻¹ ^ (w + 1)) cs
        (cs.map (ubTruncate w)) (by simp) ?_
      intro a b hab
      have hzip : ∀ {ls : List (UBFormula n)},
          (a, b) ∈ ls.zip (ls.map (ubTruncate w)) →
          a ∈ ls ∧ b = (ubTruncate w a) := by
        intro ls h
        induction ls with
        | nil => cases h
        | cons x xs ihx =>
            rcases List.mem_cons.mp h with h0 | h1
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
              exact ⟨List.mem_cons_self, rfl⟩
            · obtain ⟨ha, hb⟩ := ihx h1
              exact ⟨List.mem_cons_of_mem _ ha, hb⟩
      obtain ⟨ha, rfl⟩ := hzip hab
      exact ih a ha
    have hroot :
        disagreeProb (gateEval isAnd (cs.map (ubTruncate w)))
          (truncateGate isAnd w (cs.map (ubTruncate w))).eval ≤ (2 : ℝ)⁻¹ ^ (w + 1) := by
      unfold truncateGate
      cases hclean : cleanGateChildren (!isAnd) (cs.map (ubTruncate w)) with
      | none =>
          have heq : ∀ x, gateEval isAnd (cs.map (ubTruncate w)) x =
              (UBFormula.const (!isAnd) : UBFormula n).eval x := fun x =>
            cleanGateChildren_none_eval isAnd _ hclean x
          unfold disagreeProb
          have hemp : Finset.univ.filter (fun x =>
              gateEval isAnd (cs.map (ubTruncate w)) x ≠
              (UBFormula.const (!isAnd) : UBFormula n).eval x) = ∅ := by
            ext x; simp [heq x]
          rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
          positivity
      | some p =>
          rcases p with ⟨lits, nonLit⟩
          obtain ⟨hnod, _, _, _, _, hev⟩ := cleanGateChildren_some_spec (!isAnd) _ hclean
          simp only [Bool.not_not] at hev
          dsimp only
          by_cases hlen : w < lits.length
          · simp only [hlen, ↓reduceIte]
            have hsub : Finset.univ.filter (fun x : Fin n → Bool =>
                gateEval isAnd (cs.map (ubTruncate w)) x ≠
                  (UBFormula.const (!isAnd) : UBFormula n).eval x) ⊆
                Finset.univ.filter (fun x : Fin n → Bool => ∀ l ∈ lits, l.eval x = isAnd) := by
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              rw [hev x, gateEval_append] at hx
              intro l hl
              have hl_mem : UBFormula.lit l ∈ lits.map UBFormula.lit := List.mem_map_of_mem hl
              by_contra hnot
              have hne_ann : l.eval x = !isAnd := by cases isAnd <;> cases h : l.eval x <;> simp_all
              have hl_eq := @gateEval_eq_of_mem_ann _ isAnd _ _
                (List.mem_append_left nonLit hl_mem) x hne_ann
              rw [gateEval_append] at hl_eq
              exact hx (by cases isAnd <;> simp_all [UBFormula.eval])
            have hcard_le := Finset.card_le_card hsub
            rw [card_assign_lits_eq lits hnod isAnd] at hcard_le
            have hScard : (lits.map Lit.var).toFinset.card = lits.length := by
              rw [List.toFinset_card_of_nodup hnod, List.length_map]
            have hle_n : lits.length ≤ n := by
              rw [← hScard]; exact (Finset.card_le_univ _).trans (by simp)
            unfold disagreeProb
            calc
              (2 : ℝ)⁻¹ ^ n * ((Finset.univ.filter (fun x =>
                  gateEval isAnd (cs.map (ubTruncate w)) x ≠
                    (UBFormula.const (!isAnd) : UBFormula n).eval x)).card : ℝ)
                  ≤ (2 : ℝ)⁻¹ ^ n * (2 ^ (n - lits.length) : ℝ) := by
                      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                      exact_mod_cast hcard_le
              _ = ((2 : ℝ)⁻¹ ^ (n - lits.length) * (2 : ℝ) ^ (n - lits.length)) *
                    (2 : ℝ)⁻¹ ^ lits.length := by
                    have hn_split : n = (n - lits.length) + lits.length :=
                      (Nat.sub_add_cancel hle_n).symm
                    conv_lhs => lhs; rw [hn_split, pow_add]
                    ring
              _ = (2 : ℝ)⁻¹ ^ lits.length := by
                    rw [← mul_pow]; norm_num
              _ ≤ (2 : ℝ)⁻¹ ^ (w + 1) :=
                    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          · simp only [hlen, ↓reduceIte]
            have heq : ∀ x : Fin n → Bool,
                gateEval isAnd (cs.map (ubTruncate w)) x =
                  (if isAnd then UBFormula.andList (lits.map .lit ++ nonLit)
                   else UBFormula.orList (lits.map .lit ++ nonLit)).eval x := by
              intro x; rw [hev x]
              cases isAnd <;> simp [gateEval, UBFormula.eval]
            unfold disagreeProb
            have hemp : Finset.univ.filter (fun x =>
                gateEval isAnd (cs.map (ubTruncate w)) x ≠
                (if isAnd then UBFormula.andList (lits.map .lit ++ nonLit)
                 else UBFormula.orList (lits.map .lit ++ nonLit)).eval x) = ∅ := by
              ext x; simp [heq x]
            rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
            positivity
    have hcomb := (hdis_trans _ _ _).trans (add_le_add hcs hroot)
    simpa [Nat.cast_add, add_mul, one_mul, add_comm] using hcomb
  induction Φ using UBFormula.ind with
  | hconst _ | hlit _ => simp [ubTruncate, disagreeProb, UBFormula.size]
  | hand cs ih =>
      change disagreeProb (gateEval true cs)
          (truncateGate true w (ubTruncateList w cs)).eval ≤
        ((1 + UBFormula.sizeSum cs : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (w + 1)
      rw [ubTruncateList_eq_map]
      exact hgate true cs ih
  | hor cs ih =>
      change disagreeProb (gateEval false cs)
          (truncateGate false w (ubTruncateList w cs)).eval ≤
        ((1 + UBFormula.sizeSum cs : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (w + 1)
      rw [ubTruncateList_eq_map]
      exact hgate false cs ih

/-! ## Section 1b: Non-Layered `E_out` Induction, Average-Sensitivity Perturbation & Witnesses -/

/-- Sum of coordinate influences outside the variable support of `ubTruncate w Φ`. -/
noncomputable def eOut {n : ℕ} (w : ℕ) (Φ : UBFormula n) : ℝ :=
  ∑ i ∈ (ubVars (ubTruncate w Φ))ᶜ, coordInf Φ.eval i

private theorem sizeSum_eq_sum_fin {n : ℕ} (cs : List (UBFormula n)) :
    UBFormula.sizeSum cs = ∑ idx : Fin cs.length, (cs[idx]).size := by
  induction cs with
  | nil => simp [UBFormula.sizeSum]
  | cons a as ih => simp [UBFormula.sizeSum, Fin.sum_univ_succ, ih]

private theorem coordInf_gateEval_le {n : ℕ} (isAnd : Bool) (cs : List (UBFormula n)) (i : Fin n) :
    coordInf (gateEval isAnd cs) i ≤ ∑ idx : Fin cs.length, coordInf (cs[idx]).eval i := by
  induction cs with
  | nil => simp [gateEval, UBFormula.evalAll, UBFormula.evalAny, coordInf]
  | cons a as ih =>
      dsimp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      have hhead :
          coordInf (gateEval isAnd (a :: as)) i ≤
            coordInf a.eval i + coordInf (gateEval isAnd as) i := by
        unfold coordInf
        have hsub :
            Finset.univ.filter (fun x : Fin n → Bool =>
                gateEval isAnd (a :: as) (flipBit x i) ≠ gateEval isAnd (a :: as) x) ⊆
              Finset.univ.filter (fun x => a.eval (flipBit x i) ≠ a.eval x) ∪
              Finset.univ.filter (fun x =>
                gateEval isAnd as (flipBit x i) ≠ gateEval isAnd as x) := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          by_contra hnot
          push Not at hnot
          apply hx
          rw [gateEval_cons, gateEval_cons, hnot.1, hnot.2]
        have hc :
            ((Finset.univ.filter (fun x : Fin n → Bool =>
                gateEval isAnd (a :: as) (flipBit x i) ≠
                  gateEval isAnd (a :: as) x)).card : ℝ) ≤
              ((Finset.univ.filter (fun x => a.eval (flipBit x i) ≠ a.eval x)).card : ℝ) +
              ((Finset.univ.filter (fun x =>
                gateEval isAnd as (flipBit x i) ≠ gateEval isAnd as x)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hmul := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity)
        rw [mul_add] at hmul
        exact hmul
      exact hhead.trans (add_le_add le_rfl ih)

private theorem sum_sq_add_card_mul_sum_le {ι : Type*} (I : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ I, 1 ≤ f i) :
    I.card * (∑ i ∈ I, f i) + ∑ i ∈ I, f i ^ 2 ≤
      (∑ i ∈ I, f i) ^ 2 + ∑ i ∈ I, f i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hfa : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, 1 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have ih' := ih hfs
      have hs_card : s.card ≤ ∑ i ∈ s, f i := by
        calc
          s.card = ∑ _i ∈ s, 1 := by simp
          _ ≤ ∑ i ∈ s, f i := Finset.sum_le_sum (fun i hi => hfs i hi)
      rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Finset.sum_insert ha]
      nlinarith [hs_card, hfa, ih']

private theorem nat_k_add_one_mul_pow_le {k w : ℕ} (hk : w + 1 ≤ k) :
    (k : ℝ) * (2 : ℝ)⁻¹ ^ (k - 1) ≤ ((w : ℝ) + 1) * (2 : ℝ)⁻¹ ^ w := by
  have hind : ∀ m : ℕ, w ≤ m → ((m : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m ≤ ((w : ℝ) + 1) * (2 : ℝ)⁻¹ ^ w := by
    intro m hm
    induction m with
    | zero =>
        have hw0 : w = 0 := by omega
        subst hw0; simp
    | succ m' ih =>
        by_cases hmw : w = m' + 1
        · subst hmw; exact le_rfl
        · have hm' : w ≤ m' := by omega
          have hstep : ((m' + 1 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (m' + 1) ≤
              ((m' : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m' := by
            rw [pow_succ']
            have hlin : ((m' + 1 : ℝ) + 1) * (2 : ℝ)⁻¹ ≤ (m' : ℝ) + 1 := by linarith
            have heq : ((m' + 1 : ℝ) + 1) * ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ m') =
                (((m' + 1 : ℝ) + 1) * (2 : ℝ)⁻¹) * (2 : ℝ)⁻¹ ^ m' := by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right hlin (by positivity)
          simpa [Nat.cast_add] using hstep.trans (ih hm')
  have hwk : w ≤ k - 1 := by omega
  have h1 := hind (k - 1) hwk
  have hk_eq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    have : 1 ≤ k := by omega
    exact_mod_cast Nat.sub_add_cancel this
  rwa [hk_eq] at h1

private theorem nodup_erase_not_mem_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) : ∀ (ls : List α) {l_i : α}, (ls.map f).Nodup → l_i ∈ ls →
      f l_i ∉ (ls.erase l_i).map f
  | [], _, _, h => by cases h
  | z :: zs, l_i, hnod, hl => by
      obtain ⟨hz, hzs⟩ := List.nodup_cons.mp hnod
      rcases List.mem_cons.mp hl with rfl | hmem
      · simpa using hz
      · by_cases hzl : z = l_i
        · exact absurd (List.mem_map.mpr ⟨l_i, hmem, congrArg f hzl.symm⟩) hz
        · have hb : (z == l_i) = false := beq_false_of_ne hzl
          simp only [List.erase_cons, hb, Bool.false_eq_true, ↓reduceIte, List.map_cons,
            List.mem_cons]
          rintro (heq | hm)
          · exact hz (List.mem_map.mpr ⟨l_i, hmem, heq⟩)
          · exact nodup_erase_not_mem_map f zs hzs hmem hm

private theorem bool_ne_eq_not {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

private theorem collapse_coeff_alg_le
    {b_head k s_bad s_rest q_bad q_rest w : ℝ}
    (_hb0 : 0 ≤ b_head) (hb1 : b_head ≤ 1) (hk0 : 0 ≤ k) (hks : k ≤ s_bad)
    (hsb : 0 ≤ s_bad) (hsr : 0 ≤ s_rest) (hw1 : 1 ≤ w)
    (hsq_bad : k * s_bad + q_bad ≤ s_bad ^ 2 + s_bad)
    (hqb : q_bad ≤ s_bad ^ 2) (hqr : q_rest ≤ s_rest ^ 2) :
    (b_head + s_bad) * (k + s_rest * w) + ((b_head + s_bad) * w + (w + 1)) +
        (2 * (q_bad + q_rest) * w + (s_bad + s_rest)) ≤
      2 * (1 + (s_bad + s_rest)) ^ 2 * w + (1 + (s_bad + s_rest)) := by
  have hw0 : (0 : ℝ) ≤ w := by linarith
  have hw2 : 0 ≤ 2 * w - 1 := by linarith
  have hquad1 : k * s_bad + 2 * q_bad * w ≤ 2 * s_bad ^ 2 * w + s_bad := by
    nlinarith [hsq_bad, hqb, mul_le_mul_of_nonneg_left hqb hw2]
  have hquad2 : (b_head + s_bad) * s_rest * w + 2 * q_rest * w ≤
      2 * s_rest ^ 2 * w + 2 * s_bad * s_rest * w + s_rest * w := by
    have hbw_s : b_head * s_rest * w ≤ s_rest * w := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb1 hsr) hw0
    have hqr_w : q_rest * w ≤ s_rest ^ 2 * w := mul_le_mul_of_nonneg_right hqr hw0
    have hsb_w : 0 ≤ s_bad * s_rest * w := by positivity
    calc
      (b_head + s_bad) * s_rest * w + 2 * q_rest * w
          = b_head * s_rest * w + s_bad * s_rest * w + 2 * (q_rest * w) := by ring
      _ ≤ s_rest * w + 2 * s_bad * s_rest * w + 2 * (s_rest ^ 2 * w) := by linarith
      _ = 2 * s_rest ^ 2 * w + 2 * s_bad * s_rest * w + s_rest * w := by ring
  have hlin : b_head * k ≤ s_bad := by nlinarith [hb1, hks, hk0]
  have hsw : s_bad ≤ s_bad * w := by nlinarith [hsb, hw1]
  have hbw : b_head * w ≤ w := by nlinarith [hb1, hw0]
  have hsr_nn : 0 ≤ s_bad * s_rest * w := by positivity
  have hsrest_w : 0 ≤ s_rest * w := by positivity
  linarith

private theorem eOut_pure_lits_bound {n w : ℕ} (isAnd : Bool) (cs : List (UBFormula n))
    (V_trunc : Finset (Fin n)) (b_head s_bad : ℕ)
    (hno_comp : ¬ ∃ l : Lit n, UBFormula.lit l ∈ cs ∧ UBFormula.lit l.neg ∈ cs)
    (h_pt : ∀ i : Fin n, coordInf (gateEval isAnd cs) i ≤ ((b_head : ℝ) + s_bad) * (2 : ℝ)⁻¹ ^ w) :
    ∃ (lits_pure : List (Lit n)) (L_pure : Finset (Fin n)),
      Disjoint V_trunc L_pure ∧
      L_pure = (lits_pure.map Lit.var).toFinset \ V_trunc ∧
      (∀ l : Lit n, UBFormula.lit l ∈ cs → l ∈ lits_pure) ∧
      (∀ l ∈ lits_pure, UBFormula.lit l ∈ cs) ∧
      ∑ i ∈ L_pure, coordInf (gateEval isAnd cs) i ≤
        (((b_head : ℝ) + s_bad) * w + (w + 1)) * (2 : ℝ)⁻¹ ^ w := by
  classical
  let pureCs := cs.filter (fun c => match c with | .lit _ => true | _ => false)
  have hpure_clean : ∃ lits_pure : List (Lit n),
      cleanGateChildren (!isAnd) pureCs = some (lits_pure, []) ∧
      (lits_pure.map Lit.var).Nodup ∧
      (∀ l : Lit n, UBFormula.lit l ∈ cs → l ∈ lits_pure) ∧
      (∀ l ∈ lits_pure, UBFormula.lit l ∈ cs) := by
    cases hpc : cleanGateChildren (!isAnd) pureCs with
    | none =>
        rcases cleanGateChildren_none_spec (!isAnd) pureCs hpc with ⟨hc, _⟩ | ⟨l, h1, h2⟩
        · have hc' := (List.mem_filter.mp hc).2; simp at hc'
        · exact absurd ⟨l, (List.mem_filter.mp h1).1, (List.mem_filter.mp h2).1⟩ hno_comp
    | some p =>
        rcases p with ⟨lits_p, nl_p⟩
        obtain ⟨hnod_p, hsub_p, hdep_p, hmemL_p, hpart_p, _⟩ :=
          cleanGateChildren_some_spec (!isAnd) pureCs hpc
        have hnl_empty : nl_p = [] := by
          cases nl_p with
          | nil => rfl
          | cons g gs =>
              have hg1 := hdep_p g List.mem_cons_self
              have hg2 := (List.mem_filter.mp (hsub_p.subset List.mem_cons_self)).2
              cases g <;> simp [UBFormula.depth] at hg1 hg2
        subst hnl_empty
        refine ⟨lits_p, rfl, hnod_p, ?_, fun l hl => (List.mem_filter.mp (hmemL_p l hl)).1⟩
        intro l hl
        have hmem_p : UBFormula.lit l ∈ pureCs := List.mem_filter.mpr ⟨hl, rfl⟩
        rcases hpart_p _ hmem_p with ⟨b, hb1, _⟩ | ⟨l', hl', heq⟩ | hnl
        · cases hb1
        · cases heq; exact hl'
        · cases hnl
  obtain ⟨lits_pure, _, hnod_pure, hl_in_pure, hl_in_cs⟩ := hpure_clean
  let L_pure : Finset (Fin n) := (lits_pure.map Lit.var).toFinset \ V_trunc
  refine ⟨lits_pure, L_pure, disjoint_sdiff_self_right, rfl, hl_in_pure, hl_in_cs, ?_⟩
  have hL_card : L_pure.card ≤ lits_pure.length := by
    calc
      L_pure.card ≤ ((lits_pure.map Lit.var).toFinset).card := Finset.card_le_card Finset.sdiff_subset
      _ = lits_pure.length := by rw [List.toFinset_card_of_nodup hnod_pure, List.length_map]
  by_cases hK : lits_pure.length ≤ w
  · calc
      ∑ i ∈ L_pure, coordInf (gateEval isAnd cs) i
          ≤ ∑ _i ∈ L_pure, ((b_head : ℝ) + s_bad) * (2 : ℝ)⁻¹ ^ w :=
            Finset.sum_le_sum (fun i _ => h_pt i)
      _ = (L_pure.card : ℝ) * (((b_head : ℝ) + s_bad) * (2 : ℝ)⁻¹ ^ w) := by simp
      _ ≤ (w : ℝ) * (((b_head : ℝ) + s_bad) * (2 : ℝ)⁻¹ ^ w) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hL_card.trans hK
      _ ≤ (((b_head : ℝ) + s_bad) * w + (w + 1)) * (2 : ℝ)⁻¹ ^ w := by
          have : (0 : ℝ) ≤ (w + 1 : ℝ) := by positivity
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ w by positivity]
  · have hKw : w + 1 ≤ lits_pure.length := by omega
    have hcoordL : ∀ i ∈ L_pure,
        coordInf (gateEval isAnd cs) i ≤ (2 : ℝ)⁻¹ ^ (lits_pure.length - 1) := by
      intro i hi
      have hi_mem : i ∈ (lits_pure.map Lit.var).toFinset := Finset.sdiff_subset hi
      obtain ⟨l_i, hl_i, hvar_i⟩ := List.mem_map.mp (List.mem_toFinset.mp hi_mem)
      let lits_other := lits_pure.erase l_i
      have hlen_other : lits_other.length = lits_pure.length - 1 :=
        List.length_erase_of_mem hl_i
      have hsub_other : lits_other.Sublist lits_pure := List.erase_sublist
      have hnod_other : (lits_other.map Lit.var).Nodup :=
        (hsub_other.map Lit.var).nodup hnod_pure
      have hnot_i : i ∉ lits_other.map Lit.var := by
        rw [← hvar_i]
        exact nodup_erase_not_mem_map Lit.var lits_pure hnod_pure hl_i
      have hfilt_sub :
          Finset.univ.filter (fun x : Fin n → Bool =>
              gateEval isAnd cs (flipBit x i) ≠ gateEval isAnd cs x) ⊆
            Finset.univ.filter (fun x : Fin n → Bool => ∀ m ∈ lits_other, m.eval x = isAnd) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        intro m hm
        have hmv : m.var ≠ i := fun he => hnot_i (List.mem_map.mpr ⟨m, hm, he⟩)
        by_contra hbad
        have hm_ann : m.eval x = !isAnd := bool_ne_eq_not hbad
        have hm_cs : UBFormula.lit m ∈ cs := hl_in_cs m (hsub_other.subset hm)
        have h1 := @gateEval_eq_of_mem_ann _ isAnd _ _ hm_cs x hm_ann
        have hm_flip : (UBFormula.lit m).eval (flipBit x i) = !isAnd := by
          simp only [UBFormula.eval, Lit.eval, flipBit_ne x hmv]
          exact hm_ann
        have h2 := @gateEval_eq_of_mem_ann _ isAnd _ _ hm_cs (flipBit x i) hm_flip
        exact hx (h2.trans h1.symm)
      have hcard_le := Finset.card_le_card hfilt_sub
      rw [card_assign_lits_eq lits_other hnod_other isAnd, hlen_other] at hcard_le
      have hle_n : lits_pure.length - 1 ≤ n := by
        calc
          lits_pure.length - 1 ≤ lits_pure.length := Nat.sub_le _ _
          _ = (lits_pure.map Lit.var).toFinset.card := by
              rw [List.toFinset_card_of_nodup hnod_pure, List.length_map]
          _ ≤ n := (Finset.card_le_univ _).trans (by simp)
      unfold coordInf
      calc
        (2 : ℝ)⁻¹ ^ n * ((Finset.univ.filter (fun x =>
            gateEval isAnd cs (flipBit x i) ≠ gateEval isAnd cs x)).card : ℝ)
            ≤ (2 : ℝ)⁻¹ ^ n * (2 ^ (n - (lits_pure.length - 1)) : ℝ) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact_mod_cast hcard_le
        _ = ((2 : ℝ)⁻¹ ^ (n - (lits_pure.length - 1)) * (2 : ℝ) ^ (n - (lits_pure.length - 1))) *
              (2 : ℝ)⁻¹ ^ (lits_pure.length - 1) := by
              have hsplit : n = (n - (lits_pure.length - 1)) + (lits_pure.length - 1) :=
                (Nat.sub_add_cancel hle_n).symm
              conv_lhs => lhs; rw [hsplit, pow_add]
              ring
        _ = (2 : ℝ)⁻¹ ^ (lits_pure.length - 1) := by rw [← mul_pow]; norm_num
    calc
      ∑ i ∈ L_pure, coordInf (gateEval isAnd cs) i
          ≤ ∑ _i ∈ L_pure, (2 : ℝ)⁻¹ ^ (lits_pure.length - 1) :=
            Finset.sum_le_sum hcoordL
      _ = (L_pure.card : ℝ) * (2 : ℝ)⁻¹ ^ (lits_pure.length - 1) := by simp
      _ ≤ (lits_pure.length : ℝ) * (2 : ℝ)⁻¹ ^ (lits_pure.length - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hL_card
      _ ≤ ((w : ℝ) + 1) * (2 : ℝ)⁻¹ ^ w := nat_k_add_one_mul_pow_le hKw
      _ ≤ (((b_head : ℝ) + s_bad) * w + (w + 1)) * (2 : ℝ)⁻¹ ^ w := by
          have : (0 : ℝ) ≤ ((b_head : ℝ) + s_bad) * w := by positivity
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ w by positivity]

private theorem eOut_gate_collapse_aux {n w : ℕ} (hw : 1 ≤ w) (isAnd : Bool)
    (cs : List (UBFormula n))
    (ih : ∀ idx : Fin cs.length,
      eOut w cs[idx] ≤ (2 * (cs[idx].size : ℝ) ^ 2 * w + cs[idx].size) * (2 : ℝ)⁻¹ ^ w)
    (hno_const : UBFormula.const (!isAnd) ∉ cs)
    (hno_comp : ¬ ∃ l : Lit n, UBFormula.lit l ∈ cs ∧ UBFormula.lit l.neg ∈ cs)
    (I_bad : Finset (Fin cs.length)) (b_head : ℕ) (hb : b_head ≤ 1)
    (hbad_pos : ∀ idx ∈ I_bad, 1 ≤ cs[idx].size)
    (hV_bad :
      (I_bad.biUnion (fun idx => ubVars (ubTruncate w cs[idx]))).card ≤ I_bad.card)
    (hdis : disagreeProb (gateEval isAnd cs) (fun _ => !isAnd) ≤
      ((b_head : ℝ) + ∑ idx ∈ I_bad, (cs[idx].size : ℝ)) * (2 : ℝ)⁻¹ ^ (w + 1)) :
    avgSens (gateEval isAnd cs) ≤
      (2 * ((1 + UBFormula.sizeSum cs : ℕ) : ℝ) ^ 2 * w + (1 + UBFormula.sizeSum cs : ℕ)) *
        (2 : ℝ)⁻¹ ^ w := by
  classical
  let s_bad : ℕ := ∑ idx ∈ I_bad, cs[idx].size
  let s_rest : ℕ := ∑ idx ∈ I_badᶜ, cs[idx].size
  have hs_sum : s_bad + s_rest = UBFormula.sizeSum cs := by
    rw [sizeSum_eq_sum_fin]
    exact Finset.sum_add_sum_compl I_bad (fun idx => cs[idx].size)
  let V_trunc : Finset (Fin n) :=
    I_bad.biUnion (fun idx => ubVars (ubTruncate w cs[idx])) ∪
    I_badᶜ.biUnion (fun idx => if 1 ≤ cs[idx].size then ubVars (ubTruncate w cs[idx]) else ∅)
  have hV_card : V_trunc.card ≤ I_bad.card + s_rest * w := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add hV_bad ?_)
    refine (Finset.card_biUnion_le).trans ?_
    calc
      ∑ idx ∈ I_badᶜ, (if 1 ≤ cs[idx].size then ubVars (ubTruncate w cs[idx]) else ∅).card
          ≤ ∑ idx ∈ I_badᶜ, cs[idx].size * w := by
            refine Finset.sum_le_sum (fun idx _ => ?_)
            split_ifs with hs
            · have hdep : 1 ≤ cs[idx].depth := cs[idx].one_le_depth_iff_one_le_size.mpr hs
              exact (ubVars_truncate_card_le hw cs[idx]).2 hdep
            · simp
      _ = s_rest * w := by rw [← Finset.sum_mul]
  have h_pt : ∀ i : Fin n,
      coordInf (gateEval isAnd cs) i ≤ ((b_head : ℝ) + s_bad) * (2 : ℝ)⁻¹ ^ w := by
    intro i
    have h0 := abs_coordInf_sub_le (gateEval isAnd cs) (fun _ : Fin n → Bool => !isAnd) i
    have hcz : coordInf (fun _ : Fin n → Bool => !isAnd) i = 0 := by simp [coordInf]
    rw [hcz, sub_zero] at h0
    calc
      coordInf (gateEval isAnd cs) i ≤ 2 * disagreeProb (gateEval isAnd cs) (fun _ => !isAnd) :=
          (le_abs_self _).trans h0
      _ ≤ 2 * (((b_head : ℝ) + s_bad) * (2 : ℝ)⁻¹ ^ (w + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [s_bad] using hdis
      _ = ((b_head : ℝ) + s_bad) * (2 : ℝ)⁻¹ ^ w := by
          rw [pow_succ']; ring
  obtain ⟨lits_pure, L_pure, hdisj_VL, hL_eq, hl_in_pure, _, hL_bound⟩ :=
    eOut_pure_lits_bound isAnd cs V_trunc b_head s_bad hno_comp h_pt
  have hsum_all :
      avgSens (gateEval isAnd cs) =
        ∑ i ∈ V_trunc, coordInf (gateEval isAnd cs) i +
        ∑ i ∈ L_pure, coordInf (gateEval isAnd cs) i +
        ∑ i ∈ (V_trunc ∪ L_pure)ᶜ, coordInf (gateEval isAnd cs) i := by
    rw [avgSens_eq_sum_inf]
    rw [← Finset.sum_union hdisj_VL, Finset.sum_add_sum_compl (V_trunc ∪ L_pure)]
  have hV_bound :
      ∑ i ∈ V_trunc, coordInf (gateEval isAnd cs) i ≤
        ((b_head : ℝ) + s_bad) * ((I_bad.card : ℝ) + s_rest * w) * (2 : ℝ)⁻¹ ^ w := by
    calc
      ∑ i ∈ V_trunc, coordInf (gateEval isAnd cs) i
          ≤ ∑ _i ∈ V_trunc, ((b_head : ℝ) + s_bad) * (2 : ℝ)⁻¹ ^ w :=
            Finset.sum_le_sum (fun i _ => h_pt i)
      _ = (V_trunc.card : ℝ) * (((b_head : ℝ) + s_bad) * (2 : ℝ)⁻¹ ^ w) := by simp
      _ ≤ ((I_bad.card : ℝ) + s_rest * w) * (((b_head : ℝ) + s_bad) * (2 : ℝ)⁻¹ ^ w) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hV_card
      _ = ((b_head : ℝ) + s_bad) * ((I_bad.card : ℝ) + s_rest * w) * (2 : ℝ)⁻¹ ^ w := by ring
  have hOut_bound :
      ∑ i ∈ (V_trunc ∪ L_pure)ᶜ, coordInf (gateEval isAnd cs) i ≤
        (2 * (∑ idx : Fin cs.length, (cs[idx].size : ℝ) ^ 2) * w + (UBFormula.sizeSum cs : ℝ)) *
          (2 : ℝ)⁻¹ ^ w := by
    have hchild_sub : ∀ idx : Fin cs.length,
        ∑ i ∈ (V_trunc ∪ L_pure)ᶜ, coordInf cs[idx].eval i ≤ eOut w cs[idx] := by
      intro idx
      by_cases hsz : 1 ≤ cs[idx].size
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => coordInf_nonneg _ _)
        intro i hi
        simp only [Finset.mem_compl, Finset.mem_union] at hi ⊢
        intro hmem
        apply hi; left
        by_cases hbad : idx ∈ I_bad
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨idx, hbad, hmem⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_compl.mpr hbad,
              by simp only [hsz, ↓reduceIte]; exact hmem⟩)
      · have hsz0 : cs[idx].size = 0 := by omega
        have hzero : ∀ i ∈ (V_trunc ∪ L_pure)ᶜ, coordInf cs[idx].eval i = 0 := by
          intro i hi
          have hcs0 : cs[idx] = .const isAnd ∨ ∃ l, cs[idx] = .lit l := by
            cases hcase : cs[idx]
            · next b =>
                by_cases hba : b = !isAnd
                · subst hba; exact absurd (hcase ▸ List.getElem_mem idx.isLt) hno_const
                · left; exact congrArg UBFormula.const (by rw [bool_ne_eq_not hba, Bool.not_not])
            · next l => right; exact ⟨l, rfl⟩
            · next _ => rw [hcase] at hsz0; simp [UBFormula.size] at hsz0
            · next _ => rw [hcase] at hsz0; simp [UBFormula.size] at hsz0
          rcases hcs0 with hc | ⟨l, hl⟩
          · simp [hc, UBFormula.eval, coordInf]
          · rw [hl]
            apply ubCoordInf_eq_zero_of_not_mem_vars (.lit l)
            simp only [ubVars, Finset.mem_singleton]
            intro rfl
            apply Finset.mem_compl.mp hi
            by_cases hv : l.var ∈ V_trunc
            · exact Finset.mem_union_left _ hv
            · exact Finset.mem_union_right _ (hL_eq ▸ Finset.mem_sdiff.mpr
                ⟨List.mem_toFinset.mpr (List.mem_map.mpr
                  ⟨l, hl_in_pure l (hl ▸ List.getElem_mem idx.isLt), rfl⟩), hv⟩)
        rw [Finset.sum_eq_zero hzero]
        unfold eOut
        exact Finset.sum_nonneg (fun _ _ => coordInf_nonneg _ _)
    calc
      ∑ i ∈ (V_trunc ∪ L_pure)ᶜ, coordInf (gateEval isAnd cs) i
          ≤ ∑ i ∈ (V_trunc ∪ L_pure)ᶜ, ∑ idx : Fin cs.length, coordInf cs[idx].eval i :=
            Finset.sum_le_sum (fun i _ => coordInf_gateEval_le isAnd cs i)
      _ = ∑ idx : Fin cs.length, ∑ i ∈ (V_trunc ∪ L_pure)ᶜ, coordInf cs[idx].eval i :=
            Finset.sum_comm
      _ ≤ ∑ idx : Fin cs.length, eOut w cs[idx] :=
            Finset.sum_le_sum (fun idx _ => hchild_sub idx)
      _ ≤ ∑ idx : Fin cs.length,
            (2 * (cs[idx].size : ℝ) ^ 2 * w + cs[idx].size) * (2 : ℝ)⁻¹ ^ w :=
            Finset.sum_le_sum (fun idx _ => ih idx)
      _ = (2 * (∑ idx : Fin cs.length, (cs[idx].size : ℝ) ^ 2) * w +
            (UBFormula.sizeSum cs : ℝ)) * (2 : ℝ)⁻¹ ^ w := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
              sizeSum_eq_sum_fin]
            push_cast; rfl
  have hsq_bad_nat := sum_sq_add_card_mul_sum_le I_bad (fun idx => cs[idx].size) hbad_pos
  have hsq_bad : (I_bad.card : ℝ) * s_bad + ∑ idx ∈ I_bad, (cs[idx].size : ℝ) ^ 2 ≤
      (s_bad : ℝ) ^ 2 + s_bad := by exact_mod_cast hsq_bad_nat
  have hk_le_sbad : (I_bad.card : ℝ) ≤ s_bad := by
    exact_mod_cast (calc
      I_bad.card = ∑ _i ∈ I_bad, 1 := by simp
      _ ≤ ∑ idx ∈ I_bad, cs[idx].size := Finset.sum_le_sum (fun idx h => hbad_pos idx h))
  have hsq_bad_le : ∑ idx ∈ I_bad, (cs[idx].size : ℝ) ^ 2 ≤ (s_bad : ℝ) ^ 2 := by
    have : ∑ idx ∈ I_bad, cs[idx].size ^ 2 ≤ s_bad ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.zero_le _)
    exact_mod_cast this
  have hsq_rest_le : ∑ idx ∈ I_badᶜ, (cs[idx].size : ℝ) ^ 2 ≤ (s_rest : ℝ) ^ 2 := by
    have : ∑ idx ∈ I_badᶜ, cs[idx].size ^ 2 ≤ s_rest ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.zero_le _)
    exact_mod_cast this
  have hsq_split :
      ∑ idx : Fin cs.length, (cs[idx].size : ℝ) ^ 2 =
        ∑ idx ∈ I_bad, (cs[idx].size : ℝ) ^ 2 + ∑ idx ∈ I_badᶜ, (cs[idx].size : ℝ) ^ 2 :=
    (Finset.sum_add_sum_compl I_bad (fun idx => (cs[idx].size : ℝ) ^ 2)).symm
  have hw_r : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hb_r : (b_head : ℝ) ≤ 1 := by exact_mod_cast hb
  have hs_bad_nn : (0 : ℝ) ≤ s_bad := Nat.cast_nonneg _
  have hs_rest_nn : (0 : ℝ) ≤ s_rest := Nat.cast_nonneg _
  have hI_card_nn : (0 : ℝ) ≤ I_bad.card := Nat.cast_nonneg _
  have hs_sum_r : (s_bad : ℝ) + s_rest = (UBFormula.sizeSum cs : ℝ) := by exact_mod_cast hs_sum
  have hcoeff :
      ((b_head : ℝ) + s_bad) * ((I_bad.card : ℝ) + s_rest * w) +
        (((b_head : ℝ) + s_bad) * w + (w + 1)) +
        (2 * (∑ idx : Fin cs.length, (cs[idx].size : ℝ) ^ 2) * w + (UBFormula.sizeSum cs : ℝ)) ≤
      2 * ((1 + UBFormula.sizeSum cs : ℕ) : ℝ) ^ 2 * w + (1 + UBFormula.sizeSum cs : ℕ) := by
    rw [hsq_split]
    have hs_eq : ((1 + UBFormula.sizeSum cs : ℕ) : ℝ) = 1 + (s_bad + s_rest) := by
      push_cast; rw [hs_sum_r]
    rw [← hs_sum_r, hs_eq]
    exact collapse_coeff_alg_le (Nat.cast_nonneg _) hb_r hI_card_nn hk_le_sbad
      hs_bad_nn hs_rest_nn hw_r hsq_bad hsq_bad_le hsq_rest_le
  rw [hsum_all]
  calc
    ∑ i ∈ V_trunc, coordInf (gateEval isAnd cs) i +
        ∑ i ∈ L_pure, coordInf (gateEval isAnd cs) i +
        ∑ i ∈ (V_trunc ∪ L_pure)ᶜ, coordInf (gateEval isAnd cs) i
        ≤ ((b_head : ℝ) + s_bad) * ((I_bad.card : ℝ) + s_rest * w) * (2 : ℝ)⁻¹ ^ w +
          (((b_head : ℝ) + s_bad) * w + (w + 1)) * (2 : ℝ)⁻¹ ^ w +
          (2 * (∑ idx : Fin cs.length, (cs[idx].size : ℝ) ^ 2) * w +
            (UBFormula.sizeSum cs : ℝ)) * (2 : ℝ)⁻¹ ^ w :=
          add_le_add (add_le_add hV_bound hL_bound) hOut_bound
    _ = (((b_head : ℝ) + s_bad) * ((I_bad.card : ℝ) + s_rest * w) +
          (((b_head : ℝ) + s_bad) * w + (w + 1)) +
          (2 * (∑ idx : Fin cs.length, (cs[idx].size : ℝ) ^ 2) * w +
            (UBFormula.sizeSum cs : ℝ))) * (2 : ℝ)⁻¹ ^ w := by ring
    _ ≤ (2 * ((1 + UBFormula.sizeSum cs : ℕ) : ℝ) ^ 2 * w + (1 + UBFormula.sizeSum cs : ℕ)) *
          (2 : ℝ)⁻¹ ^ w :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)

private theorem ubEOut_subcase_comp {n w : ℕ} (hw : 1 ≤ w) (isAnd : Bool) (cs : List (UBFormula n))
    (ih : ∀ idx : Fin cs.length,
      eOut w cs[idx] ≤ (2 * (cs[idx].size : ℝ) ^ 2 * w + cs[idx].size) * (2 : ℝ)⁻¹ ^ w)
    (hno_const : UBFormula.const (!isAnd) ∉ cs)
    (hno_comp : ¬ ∃ l : Lit n, UBFormula.lit l ∈ cs ∧ UBFormula.lit l.neg ∈ cs)
    (l : Lit n) (idx1 idx2 : Fin cs.length)
    (hgt1' : ubTruncate w cs[idx1] = .lit l)
    (hgt2' : ubTruncate w cs[idx2] = .lit l.neg) :
    avgSens (gateEval isAnd cs) ≤
      (2 * ((1 + UBFormula.sizeSum cs : ℕ) : ℝ) ^ 2 * w + (1 + UBFormula.sizeSum cs : ℕ)) *
        (2 : ℝ)⁻¹ ^ w := by
  classical
  let I_pair : Finset (Fin cs.length) :=
    ({idx1, idx2} : Finset (Fin cs.length)).filter (fun idx => 1 ≤ cs[idx].size)
  have hzero_lit : ∀ (idx : Fin cs.length) (m : Lit n),
      cs[idx].size = 0 → ubTruncate w cs[idx] = .lit m → cs[idx] = .lit m := by
    intro idx m hsz hgt
    cases hc : cs[idx]
    · next _ => rw [hc] at hgt; simp [ubTruncate] at hgt
    · next l' => rw [hc] at hgt; exact hgt
    · next _ => rw [hc] at hsz; simp [UBFormula.size] at hsz
    · next _ => rw [hc] at hsz; simp [UBFormula.size] at hsz
  have hI_nonempty : I_pair.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hs1 : cs[idx1].size = 0 := by
      by_contra hnz
      have hm : idx1 ∈ I_pair := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, by omega⟩
      rw [hemp] at hm; cases hm
    have hs2 : cs[idx2].size = 0 := by
      by_contra hnz
      have hm : idx2 ∈ I_pair := Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by omega⟩
      rw [hemp] at hm; cases hm
    exact hno_comp ⟨l, hzero_lit idx1 l hs1 hgt1' ▸ List.getElem_mem idx1.isLt,
      hzero_lit idx2 l.neg hs2 hgt2' ▸ List.getElem_mem idx2.isLt⟩
  have hV_pair :
      (I_pair.biUnion (fun idx => ubVars (ubTruncate w cs[idx]))).card ≤ I_pair.card := by
    have hsub_var : I_pair.biUnion (fun idx => ubVars (ubTruncate w cs[idx])) ⊆ {l.var} := by
      intro v hv
      obtain ⟨idx, hidx, hv'⟩ := Finset.mem_biUnion.mp hv
      have hmem := (Finset.mem_filter.mp hidx).1
      rcases Finset.mem_insert.mp hmem with rfl | h2m
      · rw [hgt1', ubVars] at hv'; exact hv'
      · rw [Finset.mem_singleton.mp h2m, hgt2', ubVars, Lit.neg] at hv'; exact hv'
    calc
      (I_pair.biUnion (fun idx => ubVars (ubTruncate w cs[idx]))).card ≤ ({l.var} : Finset _).card :=
          Finset.card_le_card hsub_var
      _ = 1 := Finset.card_singleton _
      _ ≤ I_pair.card := hI_nonempty.card_pos
  have hdis_pair : disagreeProb (gateEval isAnd cs) (fun _ => !isAnd) ≤
      ((0 : ℕ) + ∑ idx ∈ I_pair, (cs[idx].size : ℝ)) * (2 : ℝ)⁻¹ ^ (w + 1) := by
    have hsub : Finset.univ.filter (fun x => gateEval isAnd cs x ≠ !isAnd) ⊆
        Finset.univ.filter (fun x => cs[idx1].eval x ≠ (ubTruncate w cs[idx1]).eval x) ∪
        Finset.univ.filter (fun x => cs[idx2].eval x ≠ (ubTruncate w cs[idx2]).eval x) := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      by_contra hnot
      push Not at hnot
      have h1e : cs[idx1].eval x = isAnd := by
        by_contra hne
        exact hx (@gateEval_eq_of_mem_ann _ isAnd cs _ (List.getElem_mem idx1.isLt) x
          (bool_ne_eq_not hne))
      have h2e : cs[idx2].eval x = isAnd := by
        by_contra hne
        exact hx (@gateEval_eq_of_mem_ann _ isAnd cs _ (List.getElem_mem idx2.isLt) x
          (bool_ne_eq_not hne))
      have hl1 : l.eval x = isAnd := by
        have := hnot.1.symm.trans h1e; rwa [hgt1', UBFormula.eval] at this
      have hl2 : l.neg.eval x = isAnd := by
        have := hnot.2.symm.trans h2e; rwa [hgt2', UBFormula.eval] at this
      rw [← hl1] at hl2
      cases hx : x l.var <;> cases hp : l.pos <;> simp [Lit.eval, Lit.neg, hx, hp] at hl2
    have hdp_le : disagreeProb (gateEval isAnd cs) (fun _ => !isAnd) ≤
        disagreeProb cs[idx1].eval (ubTruncate w cs[idx1]).eval +
        disagreeProb cs[idx2].eval (ubTruncate w cs[idx2]).eval := by
      unfold disagreeProb
      have hc : ((Finset.univ.filter (fun x => gateEval isAnd cs x ≠ !isAnd)).card : ℝ) ≤
          ((Finset.univ.filter (fun x =>
            cs[idx1].eval x ≠ (ubTruncate w cs[idx1]).eval x)).card : ℝ) +
          ((Finset.univ.filter (fun x =>
            cs[idx2].eval x ≠ (ubTruncate w cs[idx2]).eval x)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hmul := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity)
      rw [mul_add] at hmul
      exact hmul
    have hsum_sz : (cs[idx1].size : ℝ) + cs[idx2].size ≤ ∑ idx ∈ I_pair, (cs[idx].size : ℝ) := by
      by_cases hsame : idx1 = idx2
      · subst hsame
        have hne_lit : l ≠ l.neg := by
          intro h; have hp := congrArg Lit.pos h; cases hlp : l.pos <;> simp [Lit.neg, hlp] at hp
        exact absurd (UBFormula.lit.inj (hgt1'.symm.trans hgt2')) hne_lit
      · have hle1 : (cs[idx1].size : ℝ) ≤ if idx1 ∈ I_pair then (cs[idx1].size : ℝ) else 0 := by
          split_ifs with h1
          · exact le_rfl
          · have : cs[idx1].size = 0 := by
              by_contra hnz
              exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, Nat.pos_of_ne_zero hnz⟩)
            rw [this, Nat.cast_zero]
        have hle2 : (cs[idx2].size : ℝ) ≤ if idx2 ∈ I_pair then (cs[idx2].size : ℝ) else 0 := by
          split_ifs with h2
          · exact le_rfl
          · have : cs[idx2].size = 0 := by
              by_contra hnz
              exact h2 (Finset.mem_filter.mpr
                ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Nat.pos_of_ne_zero hnz⟩)
            rw [this, Nat.cast_zero]
        have hpair_le :
            (if idx1 ∈ I_pair then (cs[idx1].size : ℝ) else 0) +
            (if idx2 ∈ I_pair then (cs[idx2].size : ℝ) else 0) ≤
            ∑ idx ∈ I_pair, (cs[idx].size : ℝ) := by
          by_cases h1 : idx1 ∈ I_pair <;> by_cases h2 : idx2 ∈ I_pair
          · simp only [h1, h2, ↓reduceIte]
            have hsub2 : ({idx1, idx2} : Finset _) ⊆ I_pair := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact h1
              · rw [Finset.mem_singleton.mp hz']; exact h2
            calc
              (cs[idx1].size : ℝ) + cs[idx2].size
                  = ∑ idx ∈ ({idx1, idx2} : Finset _), (cs[idx].size : ℝ) :=
                    (Finset.sum_pair (f := fun idx : Fin cs.length => (cs[idx].size : ℝ))
                      hsame).symm
              _ ≤ ∑ idx ∈ I_pair, (cs[idx].size : ℝ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => Nat.cast_nonneg _)
          · simp only [h1, h2, ↓reduceIte, add_zero]
            exact Finset.single_le_sum
              (f := fun idx : Fin cs.length => (cs[idx].size : ℝ))
              (fun _ _ => Nat.cast_nonneg _) h1
          · simp only [h1, h2, ↓reduceIte, zero_add]
            exact Finset.single_le_sum
              (f := fun idx : Fin cs.length => (cs[idx].size : ℝ))
              (fun _ _ => Nat.cast_nonneg _) h2
          · simp only [h1, h2, ↓reduceIte, add_zero]
            exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
        exact (add_le_add hle1 hle2).trans hpair_le
    calc
      disagreeProb (gateEval isAnd cs) (fun _ => !isAnd)
          ≤ (cs[idx1].size : ℝ) * (2 : ℝ)⁻¹ ^ (w + 1) +
              (cs[idx2].size : ℝ) * (2 : ℝ)⁻¹ ^ (w + 1) :=
              hdp_le.trans (add_le_add (disagreeProb_ubTruncate_le w _)
                (disagreeProb_ubTruncate_le w _))
      _ = ((cs[idx1].size : ℝ) + cs[idx2].size) * (2 : ℝ)⁻¹ ^ (w + 1) := by ring
      _ ≤ ((0 : ℕ) + ∑ idx ∈ I_pair, (cs[idx].size : ℝ)) * (2 : ℝ)⁻¹ ^ (w + 1) := by
            simp only [Nat.cast_zero, zero_add]
            exact mul_le_mul_of_nonneg_right hsum_sz (by positivity)
  exact eOut_gate_collapse_aux hw isAnd cs ih hno_const hno_comp
    I_pair 0 (Nat.zero_le 1) (fun idx h => (Finset.mem_filter.mp h).2) hV_pair hdis_pair

private theorem ubEOut_subcase_many_lits {n w : ℕ} (hw : 1 ≤ w) (isAnd : Bool)
    (cs : List (UBFormula n))
    (ih : ∀ idx : Fin cs.length,
      eOut w cs[idx] ≤ (2 * (cs[idx].size : ℝ) ^ 2 * w + cs[idx].size) * (2 : ℝ)⁻¹ ^ w)
    (hno_const : UBFormula.const (!isAnd) ∉ cs)
    (hno_comp : ¬ ∃ l : Lit n, UBFormula.lit l ∈ cs ∧ UBFormula.lit l.neg ∈ cs)
    (lits : List (Lit n)) (hnod : (lits.map Lit.var).Nodup)
    (hmemL : ∀ l ∈ lits, UBFormula.lit l ∈ cs.map (ubTruncate w)) (hlen : w < lits.length) :
    avgSens (gateEval isAnd cs) ≤
      (2 * ((1 + UBFormula.sizeSum cs : ℕ) : ℝ) ^ 2 * w + (1 + UBFormula.sizeSum cs : ℕ)) *
        (2 : ℝ)⁻¹ ^ w := by
  classical
  let I_lit : Finset (Fin cs.length) :=
    Finset.univ.filter (fun idx => ∃ l ∈ lits, ubTruncate w cs[idx] = .lit l ∧ 1 ≤ cs[idx].size)
  have hV_lit : (I_lit.biUnion (fun idx => ubVars (ubTruncate w cs[idx]))).card ≤ I_lit.card := by
    calc
      (I_lit.biUnion (fun idx => ubVars (ubTruncate w cs[idx]))).card
          ≤ ∑ idx ∈ I_lit, (ubVars (ubTruncate w cs[idx])).card := Finset.card_biUnion_le
      _ ≤ ∑ _idx ∈ I_lit, 1 := by
            refine Finset.sum_le_sum (fun idx hidx => ?_)
            obtain ⟨l, _, hgt, _⟩ := (Finset.mem_filter.mp hidx).2
            rw [hgt, ubVars, Finset.card_singleton]
      _ = I_lit.card := by simp
  have hdis_lit : disagreeProb (gateEval isAnd cs) (fun _ => !isAnd) ≤
      ((1 : ℕ) + ∑ idx ∈ I_lit, (cs[idx].size : ℝ)) * (2 : ℝ)⁻¹ ^ (w + 1) := by
    have hzero_lit : ∀ (idx : Fin cs.length) (m : Lit n),
        cs[idx].size = 0 → ubTruncate w cs[idx] = .lit m → cs[idx] = .lit m := by
      intro idx m hsz hgt
      cases hc : cs[idx]
      · next _ => rw [hc] at hgt; simp [ubTruncate] at hgt
      · next l' => rw [hc] at hgt; exact hgt
      · next _ => rw [hc] at hsz; simp [UBFormula.size] at hsz
      · next _ => rw [hc] at hsz; simp [UBFormula.size] at hsz
    have hsub_e : Finset.univ.filter (fun x => gateEval isAnd cs x ≠ !isAnd) ⊆
        Finset.univ.filter (fun x : Fin n → Bool => ∀ l ∈ lits, l.eval x = isAnd) ∪
        I_lit.biUnion (fun idx =>
          Finset.univ.filter (fun x => cs[idx].eval x ≠ (ubTruncate w cs[idx]).eval x)) := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      by_cases hbad : ∃ idx ∈ I_lit, cs[idx].eval x ≠ (ubTruncate w cs[idx]).eval x
      · right; obtain ⟨idx, hidx, hne⟩ := hbad
        exact Finset.mem_biUnion.mpr ⟨idx, hidx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      · push Not at hbad; left
        intro l hl
        obtain ⟨g, hg, hgt⟩ := List.mem_map.mp (hmemL l hl)
        obtain ⟨idx_n, h_eq⟩ := List.mem_iff_getElem.mp hg
        let idx : Fin cs.length := ⟨idx_n, h_eq.1⟩
        have hgt' : ubTruncate w cs[idx] = .lit l := by simpa [idx, h_eq.2] using hgt
        have hc_eval : cs[idx].eval x = isAnd := by
          by_contra hne
          exact hx (@gateEval_eq_of_mem_ann _ isAnd cs _ (List.getElem_mem idx.isLt) x
            (bool_ne_eq_not hne))
        by_cases hsz : 1 ≤ cs[idx].size
        · have heq_t := hbad idx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl, hgt', hsz⟩)
          rw [hgt', UBFormula.eval] at heq_t
          exact heq_t.symm.trans hc_eval
        · have hc0 := hzero_lit idx l (by omega) hgt'
          rw [hc0, UBFormula.eval] at hc_eval; exact hc_eval
    have hcard_lits := card_assign_lits_eq lits hnod isAnd
    have hScard : (lits.map Lit.var).toFinset.card = lits.length := by
      rw [List.toFinset_card_of_nodup hnod, List.length_map]
    have hle_n : lits.length ≤ n := by
      rw [← hScard]; exact (Finset.card_le_univ _).trans (by simp)
    have hp1 : (2 : ℝ)⁻¹ ^ n * (2 ^ (n - lits.length) : ℝ) ≤ (2 : ℝ)⁻¹ ^ (w + 1) := by
      calc
        (2 : ℝ)⁻¹ ^ n * (2 ^ (n - lits.length) : ℝ)
            = ((2 : ℝ)⁻¹ ^ (n - lits.length) * (2 : ℝ) ^ (n - lits.length)) *
                (2 : ℝ)⁻¹ ^ lits.length := by
              have hsp : n = (n - lits.length) + lits.length := (Nat.sub_add_cancel hle_n).symm
              conv_lhs => lhs; rw [hsp, pow_add]
              ring
        _ = (2 : ℝ)⁻¹ ^ lits.length := by rw [← mul_pow]; norm_num
        _ ≤ (2 : ℝ)⁻¹ ^ (w + 1) :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have hcard_r :
        ((Finset.univ.filter (fun x => gateEval isAnd cs x ≠ !isAnd)).card : ℝ) ≤
          (2 ^ (n - lits.length) : ℝ) +
          ∑ idx ∈ I_lit, ((Finset.univ.filter (fun x =>
            cs[idx].eval x ≠ (ubTruncate w cs[idx]).eval x)).card : ℝ) := by
      have h1 := (Finset.card_le_card hsub_e).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_biUnion_le (s := I_lit) (t := fun idx =>
        Finset.univ.filter (fun x => cs[idx].eval x ≠ (ubTruncate w cs[idx]).eval x))
      rw [hcard_lits] at h1
      exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
    have hmul := mul_le_mul_of_nonneg_left hcard_r (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity)
    rw [mul_add, Finset.mul_sum] at hmul
    have hdp_sum :
        ∑ idx ∈ I_lit, (2 : ℝ)⁻¹ ^ n * ((Finset.univ.filter (fun x =>
            cs[idx].eval x ≠ (ubTruncate w cs[idx]).eval x)).card : ℝ) ≤
          (∑ idx ∈ I_lit, (cs[idx].size : ℝ)) * (2 : ℝ)⁻¹ ^ (w + 1) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun idx _ => disagreeProb_ubTruncate_le w cs[idx])
    have hdis_all : disagreeProb (gateEval isAnd cs) (fun _ => !isAnd) ≤
        (2 : ℝ)⁻¹ ^ (w + 1) + (∑ idx ∈ I_lit, (cs[idx].size : ℝ)) * (2 : ℝ)⁻¹ ^ (w + 1) := by
      unfold disagreeProb; exact hmul.trans (add_le_add hp1 hdp_sum)
    simpa [Nat.cast_one, add_mul, one_mul] using hdis_all
  exact eOut_gate_collapse_aux hw isAnd cs ih hno_const hno_comp
    I_lit 1 le_rfl (fun idx h => let ⟨_, _, _, hs⟩ := (Finset.mem_filter.mp h).2; hs) hV_lit hdis_lit

private theorem ubEOut_subcase_keep_gate {n w : ℕ} (isAnd : Bool) (cs : List (UBFormula n))
    (ih : ∀ idx : Fin cs.length,
      eOut w cs[idx] ≤ (2 * (cs[idx].size : ℝ) ^ 2 * w + cs[idx].size) * (2 : ℝ)⁻¹ ^ w)
    (lits : List (Lit n)) (nonLit : List (UBFormula n))
    (hpart : ∀ g ∈ cs.map (ubTruncate w),
      (∃ b, g = .const b ∧ b = isAnd) ∨ (∃ l ∈ lits, g = .lit l) ∨ g ∈ nonLit) :
    ∑ i ∈ (ubVars (if isAnd then UBFormula.andList (lits.map .lit ++ nonLit)
                    else UBFormula.orList (lits.map .lit ++ nonLit)))ᶜ,
        coordInf (gateEval isAnd cs) i ≤
      (2 * ((1 + UBFormula.sizeSum cs : ℕ) : ℝ) ^ 2 * w + (1 + UBFormula.sizeSum cs : ℕ)) *
        (2 : ℝ)⁻¹ ^ w := by
  let gate : UBFormula n :=
    if isAnd then UBFormula.andList (lits.map .lit ++ nonLit)
    else UBFormula.orList (lits.map .lit ++ nonLit)
  have htrunc_vars : ∀ c ∈ cs, ubVars (ubTruncate w c) ⊆ ubVars gate := by
    intro c hc
    have hc_map : ubTruncate w c ∈ cs.map (ubTruncate w) := List.mem_map_of_mem hc
    rcases hpart _ hc_map with ⟨b, hb1, _⟩ | ⟨l, hl, hl_eq⟩ | hnl
    · rw [hb1]; simp [ubVars]
    · rw [hl_eq]
      have hmem : UBFormula.lit l ∈ lits.map UBFormula.lit ++ nonLit :=
        List.mem_append_left nonLit (List.mem_map_of_mem hl)
      intro v hv
      have hgate_mem : v ∈ ubVarsList (lits.map UBFormula.lit ++ nonLit) :=
        mem_ubVarsList_iff.mpr ⟨.lit l, hmem, hv⟩
      dsimp only [gate]; cases isAnd <;> simpa [ubVars] using hgate_mem
    · intro v hv
      have hgate_mem : v ∈ ubVarsList (lits.map UBFormula.lit ++ nonLit) :=
        mem_ubVarsList_iff.mpr ⟨ubTruncate w c, List.mem_append_right _ hnl, hv⟩
      dsimp only [gate]; cases isAnd <;> simpa [ubVars] using hgate_mem
  have hsub_compl : ∀ idx : Fin cs.length,
      ∑ i ∈ (ubVars gate)ᶜ, coordInf cs[idx].eval i ≤ eOut w cs[idx] := by
    intro idx
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => coordInf_nonneg _ _)
    exact Finset.compl_subset_compl.mpr (htrunc_vars cs[idx] (List.getElem_mem idx.isLt))
  calc
    ∑ i ∈ (ubVars gate)ᶜ, coordInf (gateEval isAnd cs) i
        ≤ ∑ i ∈ (ubVars gate)ᶜ, ∑ idx : Fin cs.length, coordInf cs[idx].eval i :=
          Finset.sum_le_sum (fun i _ => coordInf_gateEval_le isAnd cs i)
    _ = ∑ idx : Fin cs.length, ∑ i ∈ (ubVars gate)ᶜ, coordInf cs[idx].eval i := Finset.sum_comm
    _ ≤ ∑ idx : Fin cs.length, eOut w cs[idx] :=
          Finset.sum_le_sum (fun idx _ => hsub_compl idx)
    _ ≤ ∑ idx : Fin cs.length,
          (2 * (cs[idx].size : ℝ) ^ 2 * w + cs[idx].size) * (2 : ℝ)⁻¹ ^ w :=
          Finset.sum_le_sum (fun idx _ => ih idx)
    _ = (2 * (∑ idx : Fin cs.length, (cs[idx].size : ℝ) ^ 2) * w +
          (UBFormula.sizeSum cs : ℝ)) * (2 : ℝ)⁻¹ ^ w := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum, sizeSum_eq_sum_fin]
          push_cast; rfl
    _ ≤ (2 * ((1 + UBFormula.sizeSum cs : ℕ) : ℝ) ^ 2 * w +
          (1 + UBFormula.sizeSum cs : ℕ)) * (2 : ℝ)⁻¹ ^ w := by
          have hsq_all : ∑ idx : Fin cs.length, (cs[idx].size : ℝ) ^ 2 ≤
              (UBFormula.sizeSum cs : ℝ) ^ 2 := by
            have hnat : ∑ idx : Fin cs.length, cs[idx].size ^ 2 ≤ (UBFormula.sizeSum cs) ^ 2 := by
              rw [sizeSum_eq_sum_fin]
              exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.zero_le _)
            exact_mod_cast hnat
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          push_cast
          have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
          have hs0 : (0 : ℝ) ≤ UBFormula.sizeSum cs := Nat.cast_nonneg _
          nlinarith [hsq_all, hw0, hs0]

/-- Non-layered `E_out` induction (`[Ross15-Fix]`):
`eOut w Φ ≤ (2 * Φ.size^2 * w + Φ.size) * 2^{-w}` for all `1 ≤ w` and arbitrary `Φ`. -/
theorem ubEOut_truncate_le {n w : ℕ} (hw : 1 ≤ w) (Φ : UBFormula n) :
    eOut w Φ ≤ (2 * (Φ.size : ℝ) ^ 2 * w + (Φ.size : ℝ)) * (2 : ℝ)⁻¹ ^ w := by
  have hgate : ∀ (isAnd : Bool) (cs : List (UBFormula n)),
      (∀ c ∈ cs, eOut w c ≤ (2 * (c.size : ℝ) ^ 2 * w + (c.size : ℝ)) * (2 : ℝ)⁻¹ ^ w) →
      eOut w (if isAnd then .andList cs else .orList cs) ≤
        (2 * ((1 + UBFormula.sizeSum cs : ℕ) : ℝ) ^ 2 * w +
          (1 + UBFormula.sizeSum cs : ℕ)) * (2 : ℝ)⁻¹ ^ w := by
    intro isAnd cs ih
    have heval : (if isAnd then UBFormula.andList cs else UBFormula.orList cs).eval =
        gateEval isAnd cs := by
      funext x; cases isAnd <;> simp [gateEval, UBFormula.eval]
    have hih_fin : ∀ idx : Fin cs.length,
        eOut w cs[idx] ≤ (2 * (cs[idx].size : ℝ) ^ 2 * w + cs[idx].size) * (2 : ℝ)⁻¹ ^ w :=
      fun idx => ih cs[idx] (List.getElem_mem idx.isLt)
    by_cases hconst_ann : UBFormula.const (!isAnd) ∈ cs
    · have hzero : (if isAnd then UBFormula.andList cs else UBFormula.orList cs).eval =
          fun _ => !isAnd := by
        funext x; rw [heval]
        exact @gateEval_eq_of_mem_ann _ isAnd cs _ hconst_ann x rfl
      have havg0 : avgSens (if isAnd then UBFormula.andList cs else UBFormula.orList cs).eval = 0 := by
        rw [hzero, avgSens_const]
      have hle_avg : eOut w (if isAnd then UBFormula.andList cs else UBFormula.orList cs) ≤
          avgSens (if isAnd then UBFormula.andList cs else UBFormula.orList cs).eval := by
        unfold eOut
        rw [avgSens_eq_sum_inf]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => coordInf_nonneg _ _)
      have : (0 : ℝ) ≤ (2 * ((1 + UBFormula.sizeSum cs : ℕ) : ℝ) ^ 2 * w +
          (1 + UBFormula.sizeSum cs : ℕ)) * (2 : ℝ)⁻¹ ^ w := by positivity
      linarith
    by_cases hcomp_pure : ∃ l : Lit n, UBFormula.lit l ∈ cs ∧ UBFormula.lit l.neg ∈ cs
    · obtain ⟨l, h1, h2⟩ := hcomp_pure
      have hzero : (if isAnd then UBFormula.andList cs else UBFormula.orList cs).eval =
          fun _ => !isAnd := by
        funext x; rw [heval]
        have hor : l.eval x = !isAnd ∨ l.neg.eval x = !isAnd := by
          cases isAnd <;> cases hx : x l.var <;> cases l.pos <;> simp [Lit.eval, Lit.neg, hx]
        rcases hor with hl1 | hl2
        · exact @gateEval_eq_of_mem_ann _ isAnd cs _ h1 x hl1
        · exact @gateEval_eq_of_mem_ann _ isAnd cs _ h2 x hl2
      have havg0 : avgSens (if isAnd then UBFormula.andList cs else UBFormula.orList cs).eval = 0 := by
        rw [hzero, avgSens_const]
      have hle_avg : eOut w (if isAnd then UBFormula.andList cs else UBFormula.orList cs) ≤
          avgSens (if isAnd then UBFormula.andList cs else UBFormula.orList cs).eval := by
        unfold eOut
        rw [avgSens_eq_sum_inf]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => coordInf_nonneg _ _)
      have : (0 : ℝ) ≤ (2 * ((1 + UBFormula.sizeSum cs : ℕ) : ℝ) ^ 2 * w +
          (1 + UBFormula.sizeSum cs : ℕ)) * (2 : ℝ)⁻¹ ^ w := by positivity
      linarith
    have htrunc_eq : ubTruncate w (if isAnd then .andList cs else .orList cs) =
        truncateGate isAnd w (cs.map (ubTruncate w)) := by
      cases isAnd <;> simp [ubTruncate, ubTruncateList_eq_map]
    have heOut_eq : eOut w (if isAnd then .andList cs else .orList cs) =
        ∑ i ∈ (ubVars (truncateGate isAnd w (cs.map (ubTruncate w))))ᶜ, coordInf (gateEval isAnd cs) i := by
      unfold eOut; rw [htrunc_eq, heval]
    rw [heOut_eq]
    unfold truncateGate
    cases hclean : cleanGateChildren (!isAnd) (cs.map (ubTruncate w)) with
    | none =>
        have havg_eq : ∑ i ∈ (ubVars (UBFormula.const (!isAnd) : UBFormula n))ᶜ,
            coordInf (gateEval isAnd cs) i = avgSens (gateEval isAnd cs) := by
          simp [ubVars, avgSens_eq_sum_inf]
        rw [havg_eq]
        rcases cleanGateChildren_none_spec (!isAnd) (cs.map (ubTruncate w)) hclean with
          ⟨hc, _⟩ | ⟨l, h1, h2⟩
        · obtain ⟨g, hg, hgt⟩ := List.mem_map.mp hc
          obtain ⟨idx, hidx⟩ := List.mem_iff_getElem.mp hg
          let idx₀ : Fin cs.length := ⟨idx, hidx.1⟩
          have hgt₀ : ubTruncate w cs[idx₀] = .const (!isAnd) := by
            simpa [idx₀, hidx.2] using hgt
          have hpos₀ : 1 ≤ cs[idx₀].size := by
            cases hcs0 : cs[idx₀]
            · next b =>
                rw [hcs0] at hgt₀
                dsimp only [ubTruncate] at hgt₀
                cases hgt₀
                exact absurd (hcs0 ▸ List.getElem_mem idx₀.isLt) hconst_ann
            · next _ => rw [hcs0] at hgt₀; simp [ubTruncate] at hgt₀
            · next _ => simp [UBFormula.size]
            · next _ => simp [UBFormula.size]
          have hdis0 : disagreeProb (gateEval isAnd cs) (fun _ => !isAnd) ≤
              ((0 : ℕ) + ∑ idx ∈ ({idx₀} : Finset (Fin cs.length)), (cs[idx].size : ℝ)) *
                (2 : ℝ)⁻¹ ^ (w + 1) := by
            simp only [Nat.cast_zero, Finset.sum_singleton, zero_add]
            unfold disagreeProb
            have hsub : Finset.univ.filter (fun x => gateEval isAnd cs x ≠ !isAnd) ⊆
                Finset.univ.filter (fun x =>
                  cs[idx₀].eval x ≠ (ubTruncate w cs[idx₀]).eval x) := by
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              rw [hgt₀, UBFormula.eval]
              intro hceq
              exact hx (@gateEval_eq_of_mem_ann _ isAnd cs _ (List.getElem_mem idx₀.isLt) x hceq)
            calc
              (2 : ℝ)⁻¹ ^ n * ((Finset.univ.filter _).card : ℝ)
                  ≤ (2 : ℝ)⁻¹ ^ n * ((Finset.univ.filter (fun x =>
                      cs[idx₀].eval x ≠ (ubTruncate w cs[idx₀]).eval x)).card : ℝ) := by
                      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                      exact_mod_cast Finset.card_le_card hsub
              _ = disagreeProb cs[idx₀].eval (ubTruncate w cs[idx₀]).eval := rfl
              _ ≤ (cs[idx₀].size : ℝ) * (2 : ℝ)⁻¹ ^ (w + 1) := disagreeProb_ubTruncate_le w cs[idx₀]
          refine eOut_gate_collapse_aux hw isAnd cs hih_fin hconst_ann hcomp_pure
            {idx₀} 0 (Nat.zero_le 1) (by simpa using hpos₀) ?_ hdis0
          rw [Finset.singleton_biUnion, hgt₀, ubVars, Finset.card_empty]
          exact Nat.zero_le _
        · obtain ⟨g1, hg1, hgt1⟩ := List.mem_map.mp h1
          obtain ⟨idx1_n, h1_eq⟩ := List.mem_iff_getElem.mp hg1
          obtain ⟨g2, hg2, hgt2⟩ := List.mem_map.mp h2
          obtain ⟨idx2_n, h2_eq⟩ := List.mem_iff_getElem.mp hg2
          exact ubEOut_subcase_comp hw isAnd cs hih_fin hconst_ann hcomp_pure l
            ⟨idx1_n, h1_eq.1⟩ ⟨idx2_n, h2_eq.1⟩
            (by simpa [h1_eq.2] using hgt1) (by simpa [h2_eq.2] using hgt2)
    | some p =>
        rcases p with ⟨lits, nonLit⟩
        obtain ⟨hnod, _, _, hmemL, hpart, _⟩ := cleanGateChildren_some_spec (!isAnd) _ hclean
        dsimp only
        by_cases hlen : w < lits.length
        · simp only [hlen, ↓reduceIte]
          have havg_eq : ∑ i ∈ (ubVars (UBFormula.const (!isAnd) : UBFormula n))ᶜ,
              coordInf (gateEval isAnd cs) i = avgSens (gateEval isAnd cs) := by
            simp [ubVars, avgSens_eq_sum_inf]
          rw [havg_eq]
          exact ubEOut_subcase_many_lits hw isAnd cs hih_fin hconst_ann hcomp_pure
            lits hnod hmemL hlen
        · simp only [hlen, ↓reduceIte]
          exact ubEOut_subcase_keep_gate isAnd cs hih_fin lits nonLit (by simpa using hpart)
  induction Φ using UBFormula.ind with
  | hconst b =>
      have he0 : eOut w (.const b : UBFormula n) = 0 := by
        unfold eOut
        have hzero : ∀ i, coordInf (UBFormula.const b : UBFormula n).eval i = 0 := by
          intro i; simp [UBFormula.eval, coordInf]
        simp [hzero]
      simp [he0, UBFormula.size]
  | hlit l =>
      have he0 : eOut w (.lit l) = 0 := by
        unfold eOut
        apply Finset.sum_eq_zero
        intro i hi
        exact ubCoordInf_eq_zero_of_not_mem_vars (.lit l) (by simpa [ubTruncate] using hi)
      simp [he0, UBFormula.size]
  | hand cs ih => exact hgate true cs ih
  | hor cs ih => exact hgate false cs ih

/-- Average-sensitivity truncation perturbation bound (`[Ross15-Fix]`):
`avgSens Φ.eval ≤ avgSens (ubTruncate w Φ).eval + 4 * Φ.size^2 * w * 2^{-w}` for all `1 ≤ w`. -/
theorem avgSens_le_avgSens_ubTruncate {n w : ℕ} (hw : 1 ≤ w) (Φ : UBFormula n) :
    avgSens Φ.eval ≤
      avgSens (ubTruncate w Φ).eval + 4 * (Φ.size : ℝ) ^ 2 * w * (2 : ℝ)⁻¹ ^ w := by
  by_cases hsz : Φ.size = 0
  · have htr : ubTruncate w Φ = Φ := by
      cases Φ <;> simp [UBFormula.size, ubTruncate] at hsz ⊢
    rw [htr, hsz]; norm_num
  · have hsz1 : 1 ≤ Φ.size := by omega
    have hV_card : (ubVars (ubTruncate w Φ)).card ≤ Φ.size * w :=
      (ubVars_truncate_card_le hw Φ).2 (Φ.one_le_depth_iff_one_le_size.mpr hsz1)
    let V := ubVars (ubTruncate w Φ)
    have hsplit : avgSens Φ.eval = ∑ i ∈ V, coordInf Φ.eval i + eOut w Φ := by
      rw [avgSens_eq_sum_inf]
      exact (Finset.sum_add_sum_compl V (fun i => coordInf Φ.eval i)).symm
    have hV_le :
        ∑ i ∈ V, coordInf Φ.eval i ≤
          avgSens (ubTruncate w Φ).eval + (Φ.size : ℝ) ^ 2 * w * (2 : ℝ)⁻¹ ^ w := by
      have hdis := disagreeProb_ubTruncate_le w Φ
      calc
        ∑ i ∈ V, coordInf Φ.eval i
            ≤ ∑ i ∈ V, (coordInf (ubTruncate w Φ).eval i +
                2 * disagreeProb Φ.eval (ubTruncate w Φ).eval) := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              have ha := abs_coordInf_sub_le Φ.eval (ubTruncate w Φ).eval i
              linarith [(le_abs_self _).trans ha]
        _ = ∑ i ∈ V, coordInf (ubTruncate w Φ).eval i +
              (V.card : ℝ) * (2 * disagreeProb Φ.eval (ubTruncate w Φ).eval) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ avgSens (ubTruncate w Φ).eval +
              ((Φ.size * w : ℕ) : ℝ) * (2 * ((Φ.size : ℝ) * (2 : ℝ)⁻¹ ^ (w + 1))) := by
              refine add_le_add ?_ (mul_le_mul ?_ (mul_le_mul_of_nonneg_left hdis (by positivity))
                (by unfold disagreeProb; positivity) (by positivity))
              · rw [avgSens_eq_sum_inf]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun _ _ _ => coordInf_nonneg _ _)
              · exact_mod_cast hV_card
        _ = avgSens (ubTruncate w Φ).eval + (Φ.size : ℝ) ^ 2 * w * (2 : ℝ)⁻¹ ^ w := by
              push_cast; rw [pow_succ']; ring
    have he_le := ubEOut_truncate_le hw Φ
    have hs1_r : (1 : ℝ) ≤ Φ.size := by exact_mod_cast hsz1
    have hw_r : (1 : ℝ) ≤ w := by exact_mod_cast hw
    have hs_le_sqw : (Φ.size : ℝ) ≤ (Φ.size : ℝ) ^ 2 * w := by nlinarith [hs1_r, hw_r]
    have hcoeff :
        (Φ.size : ℝ) ^ 2 * w + (2 * (Φ.size : ℝ) ^ 2 * w + (Φ.size : ℝ)) ≤
          4 * (Φ.size : ℝ) ^ 2 * w := by linarith
    rw [hsplit]
    calc
      ∑ i ∈ V, coordInf Φ.eval i + eOut w Φ
          ≤ avgSens (ubTruncate w Φ).eval + (Φ.size : ℝ) ^ 2 * w * (2 : ℝ)⁻¹ ^ w +
              (2 * (Φ.size : ℝ) ^ 2 * w + (Φ.size : ℝ)) * (2 : ℝ)⁻¹ ^ w :=
            add_le_add hV_le he_le
      _ = avgSens (ubTruncate w Φ).eval +
            ((Φ.size : ℝ) ^ 2 * w + (2 * (Φ.size : ℝ) ^ 2 * w + (Φ.size : ℝ))) * (2 : ℝ)⁻¹ ^ w := by
            ring
      _ ≤ avgSens (ubTruncate w Φ).eval + 4 * (Φ.size : ℝ) ^ 2 * w * (2 : ℝ)⁻¹ ^ w := by
            gcongr

/-- Explicit `[Ross15-E1]` finite witness: `AND(x_0, x_0, x_0, x_0, x_0, x_0)` (`size = 1`,
`avgSens = 1`) at `w = 5`. Naive truncation without literal deduplication (`6 > 5`) would collapse
to `.const false` with error `1 > 4 * 1^2 * 5 * 2^{-5} = 5/8`, whereas `ubTruncate 5` deduplicates
direct literals to `.andList [.lit ⟨0, true⟩]` with zero error. -/
theorem ross15_e1_duplicate_literal_witness :
    let Φ : UBFormula 2 := UBFormula.andList (List.replicate 6 (UBFormula.lit ⟨0, true⟩))
    Φ.size = 1 ∧
      avgSens Φ.eval = 1 ∧
      ubTruncate 5 Φ = UBFormula.andList [UBFormula.lit ⟨0, true⟩] ∧
      (∀ x : Fin 2 → Bool, (ubTruncate 5 Φ).eval x = Φ.eval x) ∧
      (1 : ℝ) > 4 * (Φ.size : ℝ) ^ 2 * (5 : ℕ) * (2 : ℝ)⁻¹ ^ 5 := by
  intro Φ
  have hev : ∀ x : Fin 2 → Bool, Φ.eval x = x 0 := by
    intro x
    simp [Φ, UBFormula.eval, UBFormula.evalAll_eq_all, Lit.eval]
  have htr : ubTruncate 5 Φ = UBFormula.andList [UBFormula.lit ⟨0, true⟩] := rfl
  have havg : avgSens Φ.eval = 1 := by
    have hcon : avgSens Φ.eval = avgSens (fun x : Fin 2 → Bool => x 0) := avgSens_congr hev
    have h0 : coordInf (fun x : Fin 2 → Bool => x 0) 0 = 1 := by
      unfold coordInf
      have hall : Finset.univ.filter (fun x : Fin 2 → Bool => flipBit x 0 0 ≠ x 0) =
          Finset.univ := by
        ext x; simp [flipBit]
      rw [hall, Finset.card_univ, card_boolFun]
      push_cast; norm_num
    have h1 : coordInf (fun x : Fin 2 → Bool => x 0) 1 = 0 := by
      unfold coordInf
      have hemp : Finset.univ.filter (fun x : Fin 2 → Bool => flipBit x 1 0 ≠ x 0) = ∅ := by
        ext x; simp [flipBit]
      rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
    rw [hcon, avgSens_eq_sum_inf, Fin.sum_univ_two, h0, h1, add_zero]
  refine ⟨by decide, havg, htr, ?_, ?_⟩
  · intro x; rw [htr, hev x]; simp [UBFormula.eval, UBFormula.evalAll, Lit.eval]
  · have hs1 : Φ.size = 1 := rfl
    rw [hs1]; norm_num

/-- Explicit `[Ross15-E2]` non-layered mixed-depth witness:
`Φ = AND(x_0, OR(x_1))` (`depth = 2`, child depths `0` and `1`, `size = 2`) has `avgSens = 1`
and obeys both `ubVars_truncate_card_le` and `ubEOut_truncate_le`. -/
theorem ross15_e2_nonlayered_mixed_depth_witness :
    let Φ : UBFormula 2 := UBFormula.andList [.lit ⟨0, true⟩, .orList [.lit ⟨1, true⟩]]
    Φ.depth = 2 ∧
      Φ.size = 2 ∧
      (UBFormula.lit (⟨0, true⟩ : Lit 2)).depth = 0 ∧
      (UBFormula.orList [UBFormula.lit ⟨1, true⟩] : UBFormula 2).depth = 1 ∧
      (ubVars (ubTruncate 1 Φ)).card ≤ Φ.size * 1 ∧
      eOut 1 Φ ≤ (2 * (Φ.size : ℝ) ^ 2 * 1 + (Φ.size : ℝ)) * (2 : ℝ)⁻¹ ^ 1 := by
  intro Φ
  exact ⟨by decide, by decide, by decide, by decide,
    (ubVars_truncate_card_le (n := 2) (w := 1) le_rfl Φ).2 (by dsimp only [Φ]; decide),
    by simpa using ubEOut_truncate_le (n := 2) (w := 1) le_rfl Φ⟩

/-! ## Section 2: Theorem 4 (`O((log(s)/d + 1)^d)` Average Sensitivity) & Fact 5 (`AC⁰ → UBFormula`) -/

private theorem avgSens_restrictBool_le_dtDepth {n : ℕ} (f : (Fin n → Bool) → Bool)
    (ρ : Restriction n) :
    avgSens (restrictBool f ρ) ≤ (dtDepth (restrictBool f ρ) : ℝ) := by
  obtain ⟨t, _ht_nd, ht_eval, ht_dep⟩ := exists_dtree_of_dtDepth (restrictBool f ρ)
  rw [avgSens_congr (fun x => (congrFun ht_eval x).symm)]
  exact (avgSens_le_depth t).trans (by exact_mod_cast ht_dep)

private theorem card_ubVars_le_one_of_size_eq_zero {n : ℕ} (Φ : UBFormula n)
    (h : Φ.size = 0) : (ubVars Φ).card ≤ 1 := by
  cases Φ
  · simp [ubVars]
  · simp [ubVars]
  · simp [UBFormula.size] at h
  · simp [UBFormula.size] at h

private theorem ross15_theorem4_core {n d : ℕ} (hd : 1 ≤ d) (Φ : UBFormula n)
    (hdep_le : Φ.depth ≤ d + 1) (hs : 1 ≤ Φ.size) :
    avgSens Φ.eval ≤ (210000 * (Real.log (Φ.size : ℝ) / (d : ℝ) + 1)) ^ d := by
  let s := Φ.size
  let w := 3 * Nat.log 2 s + 8
  have hw1 : 1 ≤ w := by omega
  let Φ' := ubTruncate w Φ
  have hbase_le : avgSens Φ.eval ≤ avgSens Φ'.eval + 1 / 2 := by
    linarith [avgSens_le_avgSens_ubTruncate hw1 Φ, theorem4_trunc_err_le_half s]
  have hd_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog_nn : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg (by exact_mod_cast hs)
  have hbase_ge1 : (1 : ℝ) ≤ Real.log (s : ℝ) / (d : ℝ) + 1 := by
    have : 0 ≤ Real.log (s : ℝ) / (d : ℝ) := div_nonneg hlog_nn hd_real.le
    linarith
  have htriv : (2.5 : ℝ) ≤ (210000 * (Real.log (s : ℝ) / (d : ℝ) + 1)) ^ d := by
    have h1 : (210000 : ℝ) ≤ 210000 * (Real.log (s : ℝ) / (d : ℝ) + 1) := by nlinarith
    have h2 : (210000 : ℝ) ^ (1 : ℕ) ≤ (210000 * (Real.log (s : ℝ) / (d : ℝ) + 1)) ^ d :=
      (pow_le_pow_right₀ (by norm_num) hd).trans (pow_le_pow_left₀ (by norm_num) h1 d)
    linarith [show (2.5 : ℝ) ≤ (210000 : ℝ) ^ (1 : ℕ) by norm_num]
  by_cases hA : avgSens Φ'.eval < 2
  · linarith
  · push Not at hA
    have hdep1_Φ' : 1 ≤ Φ'.depth := by
      rw [UBFormula.one_le_depth_iff_one_le_size]
      by_contra h0
      have havg1 : avgSens Φ'.eval ≤ 1 :=
        (ubAvgSens_le_vars_card Φ').trans
          (by exact_mod_cast card_ubVars_le_one_of_size_eq_zero Φ' (by omega))
      linarith
    have hdep_Φ' : Φ'.depth ≤ d + 1 := (depth_ubTruncate_le w Φ).trans hdep_le
    let N := s * w
    have hN1 : 1 ≤ N := Nat.mul_pos hs hw1
    have hN_vars : (ubVars Φ').card ≤ N := by
      have h1 := (ubVars_truncate_card_le (n := n) hw1 Φ).1
      rwa [Nat.max_eq_right hs] at h1
    let M := Nat.floor (avgSens Φ'.eval)
    have hM2 : 2 ≤ M := Nat.le_floor (by exact_mod_cast hA)
    have hMA : (M : ℝ) ≤ avgSens Φ'.eval := Nat.floor_le (avgSens_nonneg _)
    have hAM : avgSens Φ'.eval < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    let q' : ℚ := 1 / (M : ℚ)
    have hq'_pos : (0 : ℝ) < (q' : ℝ) := by simp [q']; positivity
    have hq'_le1 : (q' : ℝ) ≤ 1 := by
      simp only [q', Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      exact div_le_self (by norm_num) (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast (by omega : 1 ≤ M))
    let S_add : Finset ℝ := {(q' : ℝ)}
    have hS_add : ∀ x ∈ S_add, 0 ≤ x ∧ x ≤ 1 := by
      intro x hx; rw [Finset.mem_singleton.mp hx]; exact ⟨hq'_pos.le, hq'_le1⟩
    let G := (rationalPartitionGrid n Φ'.depth).refine S_add hS_add
    have hQ : ∀ q ∈ rationalThresholds n Φ'.depth, (q : ℝ) ∈ Set.range G.pts :=
      fun q hq => PartitionGrid.subset_refine _ S_add hS_add (mem_range_rationalPartitionGrid _ _ hq)
    have hq'_mem : (q' : ℝ) ∈ Set.range G.pts :=
      PartitionGrid.mem_refine _ S_add hS_add (Finset.mem_singleton_self _)
    have hsum_restrict :
        (1 : ℝ) ≤ ∑ t ∈ Finset.Icc 1 N,
          restrictProb (q' : ℝ) (fun ρ => t ≤ dtDepth (restrictBool Φ'.eval ρ)) := by
      have h1_le : (1 : ℝ) ≤ (q' : ℝ) * avgSens Φ'.eval := by
        simp [q']; rw [inv_mul_eq_div, le_div_iff₀ hM_pos, one_mul]; exact hMA
      have havg_eq : (q' : ℝ) * avgSens Φ'.eval =
          ∑ ρ : Restriction n, restrictPMF (q' : ℝ) ρ * avgSens (restrictBool Φ'.eval ρ) :=
        (avgSens_random_restriction (q' : ℝ) Φ'.eval).symm
      have hle_min :
          ∑ ρ : Restriction n, restrictPMF (q' : ℝ) ρ * avgSens (restrictBool Φ'.eval ρ) ≤
            ∑ ρ : Restriction n, restrictPMF (q' : ℝ) ρ *
              ∑ t ∈ Finset.Icc 1 N,
                (if t ≤ dtDepth (restrictBool Φ'.eval ρ) then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum (fun ρ _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (restrictPMF_nonneg hq'_pos.le hq'_le1 ρ)
        have hmin : avgSens (restrictBool Φ'.eval ρ) ≤
            ((min (dtDepth (restrictBool Φ'.eval ρ)) N : ℕ) : ℝ) := by
          push_cast
          exact le_min (avgSens_restrictBool_le_dtDepth Φ'.eval ρ)
            ((ubAvgSens_restrictBool_le_vars_card Φ' ρ).trans (by exact_mod_cast hN_vars))
        exact hmin.trans (theorem4_nat_min_le_sum_Icc _ N)
      have hswap :
          ∑ ρ : Restriction n, restrictPMF (q' : ℝ) ρ *
              ∑ t ∈ Finset.Icc 1 N,
                (if t ≤ dtDepth (restrictBool Φ'.eval ρ) then (1 : ℝ) else 0) =
            ∑ t ∈ Finset.Icc 1 N,
              restrictProb (q' : ℝ) (fun ρ => t ≤ dtDepth (restrictBool Φ'.eval ρ)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _; unfold restrictProb
        apply Finset.sum_congr rfl; intro ρ _
        by_cases ht : t ≤ dtDepth (restrictBool Φ'.eval ρ) <;> simp [ht]
      linarith [h1_le, havg_eq, hle_min, hswap]
    have hterm_le : ∀ t ∈ Finset.Icc 1 N,
        restrictProb (q' : ℝ) (fun ρ => t ≤ dtDepth (restrictBool Φ'.eval ρ)) ≤
          (16 / 45 : ℝ) ^ t + gridProb G (fun ω => (stopTime G ω Φ' : ℝ) ≤ (q' : ℝ)) := by
      intro t _
      rw [← gridProb_gridRestrict G hq'_mem]
      have hsplit :
          gridProb G (fun ω => t ≤ dtDepth (restrictBool Φ'.eval (gridRestrict G ω (q' : ℝ)))) ≤
            gridProb G (fun ω => (q' : ℝ) ≤ (stopTime G ω Φ' : ℝ) ∧
                t ≤ dtDepth (restrictBool Φ'.eval (gridRestrict G ω (q' : ℝ)))) +
              gridProb G (fun ω => (stopTime G ω Φ' : ℝ) ≤ (q' : ℝ)) := by
        unfold gridProb; rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun ω _ => ?_)
        have hg0 : 0 ≤ gridPMF G ω := gridPMF_nonneg G ω
        by_cases h1 : (q' : ℝ) ≤ (stopTime G ω Φ' : ℝ) <;>
          by_cases h2 : t ≤ dtDepth (restrictBool Φ'.eval (gridRestrict G ω (q' : ℝ)))
        · simp only [h1, h2, and_self, ↓reduceIte, le_add_iff_nonneg_right]
          split_ifs <;> positivity
        · simp only [h1, h2, and_false, ↓reduceIte, zero_add]; split_ifs <;> positivity
        · have hle : (stopTime G ω Φ' : ℝ) ≤ (q' : ℝ) := by linarith
          simp only [h1, h2, false_and, ↓reduceIte, hle, zero_add, le_rfl]
        · simp only [h1, h2, and_false, ↓reduceIte, zero_add]; split_ifs <;> positivity
      linarith [(lemma9_switching_fixed_ge G Φ' hdep1_Φ' hQ hq'_pos.le hq'_mem t).1]
    have hsum_split :
        ∑ t ∈ Finset.Icc 1 N,
          restrictProb (q' : ℝ) (fun ρ => t ≤ dtDepth (restrictBool Φ'.eval ρ)) ≤
            (16 / 29 : ℝ) +
              (N : ℝ) * gridProb G (fun ω => (stopTime G ω Φ' : ℝ) ≤ (q' : ℝ)) := by
      calc
        ∑ t ∈ Finset.Icc 1 N,
            restrictProb (q' : ℝ) (fun ρ => t ≤ dtDepth (restrictBool Φ'.eval ρ))
            ≤ ∑ t ∈ Finset.Icc 1 N, ((16 / 45 : ℝ) ^ t +
                gridProb G (fun ω => (stopTime G ω Φ' : ℝ) ≤ (q' : ℝ))) :=
              Finset.sum_le_sum (fun t ht => hterm_le t ht)
        _ = (∑ t ∈ Finset.Icc 1 N, (16 / 45 : ℝ) ^ t) +
              (N : ℝ) * gridProb G (fun ω => (stopTime G ω Φ' : ℝ) ≤ (q' : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
              have hcard : N + 1 - 1 = N := by omega
              rw [hcard, nsmul_eq_mul]
        _ ≤ (16 / 29 : ℝ) +
              (N : ℝ) * gridProb G (fun ω => (stopTime G ω Φ' : ℝ) ≤ (q' : ℝ)) := by
              rw [theorem4_geom_sum_Icc_sixteen_div_45 N]
              have hpow : 0 ≤ (16 / 29 : ℝ) * (16 / 45 : ℝ) ^ N := by positivity
              linarith
    have hprob_lb : (13 / 29 : ℝ) ≤
        (N : ℝ) * gridProb G (fun ω => (stopTime G ω Φ' : ℝ) ≤ (q' : ℝ)) := by linarith
    have hℓ_pos : 0 < (M : ℝ) / ((cSw : ℝ) ^ (d + 1)) := by simp [cSw]; positivity
    have hq'_eq_inv : (q' : ℝ) = 1 / (((cSw : ℝ) ^ (d + 1)) * ((M : ℝ) / ((cSw : ℝ) ^ (d + 1)))) := by
      simp [q', cSw]; field_simp [hM_pos.ne']
    have hthm10 := ross15_theorem10_tail_bound d hd Φ' hdep1_Φ' hdep_Φ' G hQ hℓ_pos
    rw [← hq'_eq_inv] at hthm10
    have hw_bound : (w : ℝ) ≤ 8 * (s : ℝ) := by
      have hlog_le_sub : Real.log (s : ℝ) ≤ (s : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hnat_log := theorem4_nat_log_two_le_two_mul_log hs
      have hw_eq : (w : ℝ) = 3 * (Nat.log 2 s : ℝ) + 8 := by simp [w]
      linarith
    have hN_le : (N : ℝ) ≤ 8 * (s : ℝ) ^ 2 := by
      calc
        (N : ℝ) = (s : ℝ) * (w : ℝ) := by simp [N]
        _ ≤ (s : ℝ) * (8 * (s : ℝ)) := mul_le_mul_of_nonneg_left hw_bound (by positivity)
        _ = 8 * (s : ℝ) ^ 2 := by ring
    have hprob' : (13 / 29 : ℝ) ≤ (N : ℝ) * ((Φ'.size : ℝ) * C_ross15 ^ d /
        Real.exp (Real.exp (-2) * (d : ℝ) * ((M : ℝ) / (cSw : ℝ) ^ (d + 1)) ^ ((1 : ℝ) / d))) :=
      hprob_lb.trans (mul_le_mul_of_nonneg_left hthm10 (Nat.cast_nonneg _))
    have h2M := theorem4_final_algebra hd hs hM2 hN1 hN_le (Nat.cast_nonneg _)
      (by exact_mod_cast size_ubTruncate_le w Φ) hprob'
    have h2M_ge : (M : ℝ) + 3 / 2 ≤ 2 * (M : ℝ) := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      linarith
    linarith

/-- **Theorem 4 (Rossman 2015, exact constant `C₄ = 210000`):**
Every depth-`(d+1)` unbounded fan-in formula `Φ : UBFormula n` (`1 ≤ d`) satisfies
`avgSens Φ.eval ≤ (210000 * (Real.log (max 1 Φ.size) / d + 1)) ^ d`. -/
theorem ross15_theorem4_avgSens_bound {n d : ℕ} (hd : 1 ≤ d) (Φ : UBFormula n)
    (hdep : Φ.depth ≤ d + 1) :
    avgSens Φ.eval ≤ (210000 * (Real.log ((max 1 Φ.size : ℕ) : ℝ) / (d : ℝ) + 1)) ^ d := by
  by_cases hs : Φ.size = 0
  · have hvars1 : (ubVars Φ).card ≤ 1 := by
      cases Φ
      · simp [ubVars]
      · simp [ubVars]
      · simp [UBFormula.size] at hs
      · simp [UBFormula.size] at hs
    have havg1 : avgSens Φ.eval ≤ 1 := (ubAvgSens_le_vars_card Φ).trans (by exact_mod_cast hvars1)
    have hmax1 : max 1 Φ.size = 1 := by omega
    rw [hmax1, Nat.cast_one, Real.log_one, zero_div, zero_add, mul_one]
    have hpow : (1 : ℝ) ≤ (210000 : ℝ) ^ d :=
      (by norm_num : (1 : ℝ) ≤ 210000 ^ (1 : ℕ)).trans (pow_le_pow_right₀ (by norm_num) hd)
    exact havg1.trans hpow
  · have hs1 : 1 ≤ Φ.size := Nat.pos_of_ne_zero hs
    rw [Nat.max_eq_right hs1]
    exact ross15_theorem4_core hd Φ hdep hs1

/-- **Theorem 4, depth-`d` form (`2 ≤ d`):**
Every formula `Φ : UBFormula n` of depth at most `d` (`2 ≤ d`) satisfies
`avgSens Φ.eval ≤ (210000 * (Real.log (max 1 Φ.size) / (d - 1) + 1)) ^ (d - 1)`. -/
theorem ross15_theorem4_avgSens_bound_depth_d {n d : ℕ} (hd : 2 ≤ d) (Φ : UBFormula n)
    (hdep : Φ.depth ≤ d) :
    avgSens Φ.eval ≤
      (210000 * (Real.log ((max 1 Φ.size : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) + 1)) ^ (d - 1) :=
  ross15_theorem4_avgSens_bound (by omega : 1 ≤ d - 1) Φ (by omega : Φ.depth ≤ (d - 1) + 1)

/-- Deduplicating and unfolding step for converting `DeMorganAC0 n` gates to `UBFormula n`. -/
def dmGateToUB {n : ℕ} (acc : List (UBFormula n)) : DMGate n → UBFormula n
  | .lit l => .lit l
  | .const b => .const b
  | .andGate cs =>
      .andList (((cs.filter (· < acc.length)).dedup).map (fun j => acc.getD j (.const false)))
  | .orGate cs =>
      .orList (((cs.filter (· < acc.length)).dedup).map (fun j => acc.getD j (.const false)))

/-- Bottom-up list of deduplicated unfolded `UBFormula n` formulas for `gs : List (DMGate n)`. -/
def dmListToUB {n : ℕ} (gs : List (DMGate n)) : List (UBFormula n) :=
  gs.foldl (fun acc g => acc ++ [dmGateToUB acc g]) []

/-- Unfold an `AC⁰` DAG `C : DeMorganAC0 n` into an unbounded fan-in formula `UBFormula n`
with deduplicated child wires (`Fact 5`). -/
def ac0ToUBFormula {n : ℕ} (C : DeMorganAC0 n) : UBFormula n :=
  (dmListToUB C.gates).getD C.output (.const false)

private theorem dmGateToUB_gate_eq {n : ℕ} (acc : List (UBFormula n)) (isAnd : Bool)
    (cs : List ℕ) (h : ∀ j ∈ cs, j < acc.length) :
    dmGateToUB acc (if isAnd then .andGate cs else .orGate cs) =
      if isAnd then .andList (cs.dedup.map fun j => acc.getD j (.const false))
      else .orList (cs.dedup.map fun j => acc.getD j (.const false)) := by
  have hflt : cs.filter (· < acc.length) = cs := by
    rw [List.filter_eq_self]; intro j hj; simp [h j hj]
  cases isAnd <;> simp [dmGateToUB, hflt]

private theorem foldl_step_len {α β : Type*} (step : List β → α → β) :
    ∀ (xs : List α) (acc : List β),
      (xs.foldl (fun a x => a ++ [step a x]) acc).length = acc.length + xs.length
  | [], acc => by simp
  | x :: xs, acc => by
      simp only [List.foldl_cons, List.length_cons]
      rw [foldl_step_len step xs (acc ++ [step acc x]), List.length_append, List.length_singleton]
      omega

private theorem foldl_step_getD_prev {α β : Type*} (dflt : β) (step : List β → α → β) :
    ∀ (xs : List α) (acc : List β) {i : ℕ}, i < acc.length →
      (xs.foldl (fun a x => a ++ [step a x]) acc).getD i dflt = acc.getD i dflt
  | [], acc, _, _ => rfl
  | x :: xs, acc, i, hi => by
      simp only [List.foldl_cons]
      have h1 : i < (acc ++ [step acc x]).length := by simp; omega
      rw [foldl_step_getD_prev dflt step xs (acc ++ [step acc x]) h1]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem foldl_step_getD_eq {α β : Type*} (dflt : β) (step : List β → α → β)
    (xs : List α) {k : ℕ} (hk : k < xs.length) :
    (xs.foldl (fun a x => a ++ [step a x]) []).getD k dflt =
      step ((xs.take k).foldl (fun a x => a ++ [step a x]) []) (xs[k]'hk) := by
  have htake : xs = xs.take k ++ [xs[k]'hk] ++ xs.drop (k + 1) := by
    rw [List.append_assoc]
    have h1 : xs.take (k + 1) = xs.take k ++ [xs[k]'hk] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]; simp
    rw [← List.append_assoc, ← h1, List.take_append_drop]
  have hlen : ((xs.take k).foldl (fun a x => a ++ [step a x]) []).length = k := by
    rw [foldl_step_len, List.length_nil, zero_add, List.length_take, Nat.min_eq_left hk.le]
  have hlt : k < ((xs.take k).foldl (fun a x => a ++ [step a x]) [] ++
      [step ((xs.take k).foldl (fun a x => a ++ [step a x]) []) (xs[k]'hk)]).length := by
    rw [List.length_append, List.length_singleton, hlen]; omega
  calc
    (xs.foldl (fun a x => a ++ [step a x]) []).getD k dflt
        = ((xs.take k ++ [xs[k]'hk] ++ xs.drop (k + 1)).foldl
            (fun a x => a ++ [step a x]) []).getD k dflt := by rw [← htake]
    _ = ((xs.drop (k + 1)).foldl (fun a x => a ++ [step a x])
          ((xs.take k).foldl (fun a x => a ++ [step a x]) [] ++
            [step ((xs.take k).foldl (fun a x => a ++ [step a x]) []) (xs[k]'hk)])).getD k dflt := by
          rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    _ = ((xs.take k).foldl (fun a x => a ++ [step a x]) [] ++
          [step ((xs.take k).foldl (fun a x => a ++ [step a x]) []) (xs[k]'hk)]).getD k dflt :=
          foldl_step_getD_prev dflt step (xs.drop (k + 1)) _ hlt
    _ = step ((xs.take k).foldl (fun a x => a ++ [step a x]) []) (xs[k]'hk) := by
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]

private theorem foldl_step_take_getD {α β : Type*} (dflt : β) (step : List β → α → β)
    (xs : List α) {k i : ℕ} (hik : i < k) (hk : k ≤ xs.length) :
    ((xs.take k).foldl (fun a x => a ++ [step a x]) []).getD i dflt =
      (xs.foldl (fun a x => a ++ [step a x]) []).getD i dflt := by
  have hsplit : xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
  have hlen : ((xs.take k).foldl (fun a x => a ++ [step a x]) []).length = k := by
    rw [foldl_step_len, List.length_nil, zero_add, List.length_take, Nat.min_eq_left hk]
  conv_rhs => rw [hsplit, List.foldl_append]
  exact (foldl_step_getD_prev dflt step (xs.drop k) _ (by omega)).symm

private theorem list_foldl_max_le_init (f : ℕ → ℕ) :
    ∀ (cs : List ℕ) (init : ℕ), init ≤ cs.foldl (fun acc j => max acc (f j)) init
  | [], _ => le_rfl
  | a :: as, init => by
      simp only [List.foldl_cons]
      exact (le_max_left _ _).trans (list_foldl_max_le_init f as _)

private theorem list_mem_le_foldl_max (f : ℕ → ℕ) :
    ∀ (cs : List ℕ) (init : ℕ) {j : ℕ}, j ∈ cs → f j ≤ cs.foldl (fun acc i => max acc (f i)) init
  | [], _, _, h => by cases h
  | a :: as, init, j, h => by
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact (le_max_right _ _).trans (list_foldl_max_le_init f as _)
      · exact list_mem_le_foldl_max f as _ hmem

private theorem list_dedup_length_lt_bound (L : List ℕ) (k : ℕ) (hL : ∀ j ∈ L, j < k) :
    L.dedup.length ≤ k := by
  have hsub : L.dedup.toFinset ⊆ Finset.range k := fun j hj =>
    Finset.mem_range.mpr (hL j (List.mem_dedup.mp (List.mem_toFinset.mp hj)))
  calc
    L.dedup.length = L.dedup.toFinset.card := (List.toFinset_card_of_nodup (List.nodup_dedup L)).symm
    _ ≤ (Finset.range k).card := Finset.card_le_card hsub
    _ = k := Finset.card_range k

private theorem ubSizeSum_map_le {α : Type*} {n : ℕ} (L : List α) (f : α → UBFormula n)
    (B : ℕ) (hB : ∀ a ∈ L, (f a).size ≤ B) :
    UBFormula.sizeSum (L.map f) ≤ L.length * B := by
  induction L with
  | nil => simp [UBFormula.sizeSum]
  | cons a as ih =>
      simp only [List.map_cons, UBFormula.sizeSum, List.length_cons, Nat.succ_mul]
      have h1 : (f a).size ≤ B := hB a List.mem_cons_self
      have h2 := ih (fun a' ha' => hB a' (List.mem_cons_of_mem a ha'))
      omega

private theorem ubDepthMax_map_le {α : Type*} {n : ℕ} (L : List α) (f : α → UBFormula n)
    (B : ℕ) (hB : ∀ a ∈ L, (f a).depth ≤ B) :
    UBFormula.depthMax (L.map f) ≤ B := by
  induction L with
  | nil => simp [UBFormula.depthMax]
  | cons a as ih =>
      simp only [List.map_cons, UBFormula.depthMax]
      exact max_le (hB a List.mem_cons_self)
        (ih (fun a' ha' => hB a' (List.mem_cons_of_mem a ha')))

private theorem dmListToUB_take_getD {n : ℕ} (gs : List (DMGate n)) {k j : ℕ}
    (hjk : j < k) (hk : k ≤ gs.length) :
    (dmListToUB (gs.take k)).getD j (.const false) = (dmListToUB gs).getD j (.const false) := by
  unfold dmListToUB; exact foldl_step_take_getD _ _ gs hjk hk

private theorem dmEvalGates_take_getD {n : ℕ} (x : Fin n → Bool) (gs : List (DMGate n)) {k j : ℕ}
    (hjk : j < k) (hk : k ≤ gs.length) :
    (dmEvalGates x (gs.take k) []).getD j false = (dmEvalGates x gs []).getD j false := by
  unfold dmEvalGates; exact foldl_step_take_getD false (fun acc g => g.eval x acc) gs hjk hk

private theorem dmGate_step_spec {n : ℕ} (C : DeMorganAC0 n) (k : ℕ) (hk : k < C.gates.length)
    (ih : ∀ j < k,
      (∀ x : Fin n → Bool,
        ((dmListToUB C.gates).getD j (.const false)).eval x =
          (dmEvalGates x C.gates []).getD j false) ∧
      ((dmListToUB C.gates).getD j (.const false)).depth ≤ (dmDepths C.gates).getD j 0 ∧
      ((dmListToUB C.gates).getD j (.const false)).size ≤
        (if (dmDepths C.gates).getD j 0 = 0 then 0
         else (max 1 C.gates.length) ^ ((dmDepths C.gates).getD j 0 - 1)))
    (isAnd : Bool) (cs : List ℕ)
    (hg : C.gates[k]'hk = if isAnd then .andGate cs else .orGate cs)
    (hvalid : ∀ j ∈ cs, j < k) :
    (∀ x : Fin n → Bool,
      ((dmListToUB C.gates).getD k (.const false)).eval x =
        (dmEvalGates x C.gates []).getD k false) ∧
    ((dmListToUB C.gates).getD k (.const false)).depth ≤ (dmDepths C.gates).getD k 0 ∧
    ((dmListToUB C.gates).getD k (.const false)).size ≤
      (if (dmDepths C.gates).getD k 0 = 0 then 0
       else (max 1 C.gates.length) ^ ((dmDepths C.gates).getD k 0 - 1)) := by
  have hlen_ub : ((C.gates.take k).foldl (fun a g => a ++ [dmGateToUB a g]) []).length = k := by
    rw [foldl_step_len, List.length_nil, zero_add, List.length_take, Nat.min_eq_left hk.le]
  have hvalid' : ∀ j ∈ cs,
      j < ((C.gates.take k).foldl (fun a g => a ++ [dmGateToUB a g]) []).length := by
    rw [hlen_ub]; exact hvalid
  have hgate_ub := foldl_step_getD_eq (.const false) dmGateToUB C.gates hk
  have hgate_dep := foldl_step_getD_eq 0 dmGateDepth C.gates hk
  have hdep_form : (dmDepths C.gates).getD k 0 =
      1 + cs.foldl (fun acc j => max acc ((dmDepths (C.gates.take k)).getD j 0)) 0 := by
    change (C.gates.foldl (fun a g => a ++ [dmGateDepth a g]) []).getD k 0 = _
    rw [hgate_dep, hg]; cases isAnd <;> rfl
  have hchild_dep : ∀ j ∈ cs.dedup,
      ((dmListToUB C.gates).getD j (.const false)).depth ≤ (dmDepths C.gates).getD k 0 - 1 := by
    intro j hj
    have hjc : j ∈ cs := List.mem_dedup.mp hj
    have hjk : j < k := hvalid j hjc
    have h1 := (ih j hjk).2.1
    have h2 : (dmDepths C.gates).getD j 0 = (dmDepths (C.gates.take k)).getD j 0 :=
      (foldl_step_take_getD 0 dmGateDepth C.gates hjk hk.le).symm
    have h3 : (dmDepths (C.gates.take k)).getD j 0 ≤
        cs.foldl (fun acc i => max acc ((dmDepths (C.gates.take k)).getD i 0)) 0 :=
      list_mem_le_foldl_max (fun i => (dmDepths (C.gates.take k)).getD i 0) cs 0 hjc
    rw [hdep_form]; omega
  refine ⟨fun x => ?_, ?_, ?_⟩
  · have hwire_eq : ∀ j ∈ cs,
        ((dmListToUB (C.gates.take k)).getD j (.const false)).eval x =
          (dmEvalGates x (C.gates.take k) []).getD j false := by
      intro j hj
      have hjk : j < k := hvalid j hj
      rw [dmListToUB_take_getD C.gates hjk hk.le, dmEvalGates_take_getD x C.gates hjk hk.le]
      exact (ih j hjk).1 x
    have hgate_ev := foldl_step_getD_eq false (fun acc g => g.eval x acc) C.gates hk
    unfold dmListToUB dmEvalGates
    rw [hgate_ub, hgate_ev, hg, dmGateToUB_gate_eq _ isAnd cs hvalid']
    cases isAnd
    · have hdm : ∀ prev, DMGate.eval x prev (.orGate cs) = cs.any (fun i => prev.getD i false) :=
        fun _ => rfl
      simp only [Bool.false_eq_true, ↓reduceIte, UBFormula.eval,
        UBFormula.evalAny_eq_any, List.any_map]
      rw [hdm, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      simp only [Function.comp_apply]
      constructor
      · rintro ⟨j, hj, he⟩
        have hjc : j ∈ cs := List.mem_dedup.mp hj
        have hwe := hwire_eq j hjc
        simp only [dmListToUB, dmEvalGates] at hwe
        exact ⟨j, hjc, hwe ▸ he⟩
      · rintro ⟨j, hjc, he⟩
        have hwe := hwire_eq j hjc
        simp only [dmListToUB, dmEvalGates] at hwe
        exact ⟨j, List.mem_dedup.mpr hjc, hwe.symm ▸ he⟩
    · have hdm : ∀ prev, DMGate.eval x prev (.andGate cs) = cs.all (fun i => prev.getD i false) :=
        fun _ => rfl
      simp only [↓reduceIte, UBFormula.eval, UBFormula.evalAll_eq_all, List.all_map]
      rw [hdm, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      simp only [Function.comp_apply]
      constructor
      · intro h j hjc
        have hwe := hwire_eq j hjc
        simp only [dmListToUB, dmEvalGates] at hwe
        exact hwe ▸ h j (List.mem_dedup.mpr hjc)
      · intro h j hj
        have hjc : j ∈ cs := List.mem_dedup.mp hj
        have hwe := hwire_eq j hjc
        simp only [dmListToUB, dmEvalGates] at hwe
        exact hwe.symm ▸ h j hjc
  · have hmax : UBFormula.depthMax (cs.dedup.map fun j => (dmListToUB (C.gates.take k)).getD j
        (.const false)) ≤ (dmDepths C.gates).getD k 0 - 1 := by
      refine ubDepthMax_map_le _ _ _ (fun j hj => ?_)
      have hjk : j < k := hvalid j (List.mem_dedup.mp hj)
      unfold dmListToUB
      rw [foldl_step_take_getD (.const false) dmGateToUB C.gates hjk hk.le]
      exact hchild_dep j hj
    have hd1 : 1 ≤ (dmDepths C.gates).getD k 0 := by rw [hdep_form]; omega
    change ((dmListToUB C.gates).getD k (.const false)).depth ≤ _
    unfold dmListToUB at hgate_ub hmax ⊢
    rw [hgate_ub, hg, dmGateToUB_gate_eq _ isAnd cs hvalid']
    cases isAnd
    · simp only [Bool.false_eq_true, ↓reduceIte, UBFormula.depth]; omega
    · simp only [↓reduceIte, UBFormula.depth]; omega
  · have hne0 : (dmDepths C.gates).getD k 0 ≠ 0 := by rw [hdep_form]; omega
    rw [ite_eq_right hne0]
    let M := max 1 C.gates.length
    have hM_pos : 0 < M := by omega
    let D := (dmDepths C.gates).getD k 0 - 1
    have hD_form : D = cs.foldl (fun acc i => max acc ((dmDepths (C.gates.take k)).getD i 0)) 0 := by
      dsimp only [D]; rw [hdep_form]; omega
    have hsz_ub : ((dmListToUB C.gates).getD k (.const false)).size =
        1 + UBFormula.sizeSum (cs.dedup.map fun j =>
          (dmListToUB (C.gates.take k)).getD j (.const false)) := by
      unfold dmListToUB at hgate_ub ⊢
      rw [hgate_ub, hg, dmGateToUB_gate_eq _ isAnd cs hvalid']
      cases isAnd <;> simp [UBFormula.size]
    rw [hsz_ub]
    by_cases hD0 : D = 0
    · have hsum0 : UBFormula.sizeSum (cs.dedup.map fun j =>
          (dmListToUB (C.gates.take k)).getD j (.const false)) = 0 := by
        have hle := ubSizeSum_map_le cs.dedup (fun j =>
            (dmListToUB (C.gates.take k)).getD j (.const false)) 0 (fun j hj => by
          have hjc : j ∈ cs := List.mem_dedup.mp hj
          have hjk : j < k := hvalid j hjc
          change ((dmListToUB (C.gates.take k)).getD j (.const false)).size ≤ 0
          unfold dmListToUB
          rw [foldl_step_take_getD (.const false) dmGateToUB C.gates hjk hk.le]
          have hdj0 : (dmDepths C.gates).getD j 0 = 0 := by
            have h2 : (dmDepths C.gates).getD j 0 = (dmDepths (C.gates.take k)).getD j 0 :=
              (foldl_step_take_getD 0 dmGateDepth C.gates hjk hk.le).symm
            have h3 := list_mem_le_foldl_max (fun i => (dmDepths (C.gates.take k)).getD i 0) cs 0 hjc
            omega
          have hszj := (ih j hjk).2.2
          unfold dmListToUB at hszj
          rw [ite_eq_left hdj0] at hszj; exact hszj)
        omega
      dsimp only [D] at hD0
      rw [hD0, hsum0, add_zero, pow_zero]
    · have hD1 : 1 ≤ D := Nat.pos_of_ne_zero hD0
      have hchild_sz : ∀ j ∈ cs.dedup,
          ((dmListToUB (C.gates.take k)).getD j (.const false)).size ≤ M ^ (D - 1) := by
        intro j hj
        have hjc : j ∈ cs := List.mem_dedup.mp hj
        have hjk : j < k := hvalid j hjc
        change ((dmListToUB (C.gates.take k)).getD j (.const false)).size ≤ _
        unfold dmListToUB
        rw [foldl_step_take_getD (.const false) dmGateToUB C.gates hjk hk.le]
        have h2 : (dmDepths C.gates).getD j 0 = (dmDepths (C.gates.take k)).getD j 0 :=
          (foldl_step_take_getD 0 dmGateDepth C.gates hjk hk.le).symm
        have h3 := list_mem_le_foldl_max (fun i => (dmDepths (C.gates.take k)).getD i 0) cs 0 hjc
        have hdj_le : (dmDepths C.gates).getD j 0 ≤ D := by omega
        have hszj := (ih j hjk).2.2
        unfold dmListToUB at hszj
        by_cases hd0 : (dmDepths C.gates).getD j 0 = 0
        · rw [ite_eq_left hd0] at hszj; omega
        · rw [ite_eq_right hd0] at hszj
          exact hszj.trans (Nat.pow_le_pow_right hM_pos (by omega))
      have hlen_cs : cs.dedup.length ≤ k := list_dedup_length_lt_bound cs k hvalid
      have hsum_le := ubSizeSum_map_le _ _ _ hchild_sz
      have h1pow : 1 ≤ M ^ (D - 1) := Nat.one_le_pow _ _ hM_pos
      have hkM : cs.dedup.length ≤ M - 1 := by omega
      calc
        1 + UBFormula.sizeSum (cs.dedup.map fun j =>
            (dmListToUB (C.gates.take k)).getD j (.const false))
            ≤ 1 + cs.dedup.length * M ^ (D - 1) := Nat.add_le_add_left hsum_le 1
        _ ≤ M ^ (D - 1) + (M - 1) * M ^ (D - 1) :=
            Nat.add_le_add h1pow (Nat.mul_le_mul_right _ hkM)
        _ = M * M ^ (D - 1) := by
            have hM1 : 1 ≤ M := by omega
            calc
              M ^ (D - 1) + (M - 1) * M ^ (D - 1)
                  = 1 * M ^ (D - 1) + (M - 1) * M ^ (D - 1) := by simp
              _ = (1 + (M - 1)) * M ^ (D - 1) := by rw [← add_mul]
              _ = M * M ^ (D - 1) := by rw [Nat.add_sub_of_le hM1]
        _ = M ^ D := by rw [← pow_succ', Nat.sub_add_cancel hD1]

private theorem dmListToUB_wire_spec {n : ℕ} (C : DeMorganAC0 n) (hwf : C.WellFormed) :
    ∀ k : ℕ, k < C.gates.length →
      (∀ x : Fin n → Bool,
        ((dmListToUB C.gates).getD k (.const false)).eval x =
          (dmEvalGates x C.gates []).getD k false) ∧
      ((dmListToUB C.gates).getD k (.const false)).depth ≤ (dmDepths C.gates).getD k 0 ∧
      ((dmListToUB C.gates).getD k (.const false)).size ≤
        (if (dmDepths C.gates).getD k 0 = 0 then 0
         else (max 1 C.gates.length) ^ ((dmDepths C.gates).getD k 0 - 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      intro hk
      have ih' : ∀ j < k, _ := fun j hj => ih j hj (hj.trans hk)
      have hv := hwf.2 ⟨k, hk⟩
      cases hg : C.gates[k]'hk
      · next l =>
          have h1 := foldl_step_getD_eq (.const false) dmGateToUB C.gates hk
          have h2 := foldl_step_getD_eq 0 dmGateDepth C.gates hk
          refine ⟨fun x => ?_, ?_, ?_⟩
          · have h3 := foldl_step_getD_eq false (DMGate.eval x) C.gates hk
            unfold dmListToUB dmEvalGates
            rw [h1, h3, hg]; rfl
          · unfold dmListToUB dmDepths
            rw [h1, h2, hg]; simp [dmGateToUB, UBFormula.depth, dmGateDepth]
          · unfold dmListToUB dmDepths
            rw [h1, h2, hg]; simp [dmGateToUB, UBFormula.size, dmGateDepth]
      · next b =>
          have h1 := foldl_step_getD_eq (.const false) dmGateToUB C.gates hk
          have h2 := foldl_step_getD_eq 0 dmGateDepth C.gates hk
          refine ⟨fun x => ?_, ?_, ?_⟩
          · have h3 := foldl_step_getD_eq false (DMGate.eval x) C.gates hk
            unfold dmListToUB dmEvalGates
            rw [h1, h3, hg]; rfl
          · unfold dmListToUB dmDepths
            rw [h1, h2, hg]; simp [dmGateToUB, UBFormula.depth, dmGateDepth]
          · unfold dmListToUB dmDepths
            rw [h1, h2, hg]; simp [dmGateToUB, UBFormula.size, dmGateDepth]
      · next cs =>
          have hvalid : ∀ j ∈ cs, j < k := by simpa [hg, DMGate.valid] using hv
          exact dmGate_step_spec C k hk ih' true cs (by simp [hg]) hvalid
      · next cs =>
          have hvalid : ∀ j ∈ cs, j < k := by simpa [hg, DMGate.valid] using hv
          exact dmGate_step_spec C k hk ih' false cs (by simp [hg]) hvalid

/-- **Fact 5 (Rossman 2015, exact deduplicated translation):**
Every well-formed `DeMorganAC0 n` circuit of depth `d` and `s = C.gates.length` gates is
computed by `ac0ToUBFormula C : UBFormula n` with `depth ≤ d` and `size ≤ (max 1 s) ^ (d - 1)`. -/
theorem ross15_fact5_ac0_to_ubformula {n : ℕ} (C : DeMorganAC0 n) (hwf : C.WellFormed) :
    (∀ x : Fin n → Bool, (ac0ToUBFormula C).eval x = C.eval x) ∧
      (ac0ToUBFormula C).depth ≤ C.depth ∧
      (ac0ToUBFormula C).size ≤ (max 1 C.gates.length) ^ (C.depth - 1) := by
  obtain ⟨hev, hdep, hsz⟩ := dmListToUB_wire_spec C hwf C.output hwf.1
  have hlen_dep : (dmDepths C.gates).length = C.gates.length := by
    change (C.gates.foldl (fun a g => a ++ [dmGateDepth a g]) []).length = _
    rw [foldl_step_len, List.length_nil, zero_add]
  have hout_mem : (dmDepths C.gates).getD C.output 0 ∈ dmDepths C.gates := by
    have hlt : C.output < (dmDepths C.gates).length := hlen_dep.symm ▸ hwf.1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hout_le_depth : (dmDepths C.gates).getD C.output 0 ≤ C.depth := by
    change _ ≤ (dmDepths C.gates).foldl max 0
    have hinit : ∀ (ds : List ℕ) (init : ℕ), init ≤ ds.foldl max init := by
      intro ds; induction ds with
      | nil => intro _; exact le_rfl
      | cons a ds ihd => intro init; exact (le_max_left _ _).trans (ihd _)
    have hmem : ∀ (ds : List ℕ) (init x : ℕ), x ∈ ds → x ≤ ds.foldl max init := by
      intro ds; induction ds with
      | nil => intro _ _ hx; cases hx
      | cons a ds ihd =>
          intro init x hx; rcases List.mem_cons.mp hx with rfl | hmem
          · exact (le_max_right _ _).trans (hinit ds _)
          · exact ihd _ _ hmem
    exact hmem _ 0 _ hout_mem
  refine ⟨hev, hdep.trans hout_le_depth, ?_⟩
  dsimp only [ac0ToUBFormula]
  by_cases hd0 : (dmDepths C.gates).getD C.output 0 = 0
  · rw [ite_eq_left hd0] at hsz; omega
  · rw [ite_eq_right hd0] at hsz
    exact hsz.trans (Nat.pow_le_pow_right (by omega : 0 < max 1 C.gates.length)
      (by omega : (dmDepths C.gates).getD C.output 0 - 1 ≤ C.depth - 1))

/-! ## Section 3: Theorem 3 (Parity Formula Size Lower Bound) & Sub-Exponential Parity Correlation -/

mutual
  /-- Compile an unbounded fan-in `UBFormula n` into a binary `DeMorganFormula n`. -/
  def ubToDM {n : ℕ} : UBFormula n → DeMorganFormula n
    | .const b => .const b
    | .lit l => .atom l.var l.pos
    | .andList cs => ubListToDM true cs
    | .orList cs => ubListToDM false cs

  /-- Compile a child list of `UBFormula n` into a balanced/linear `DeMorganFormula n` fold. -/
  def ubListToDM {n : ℕ} (isAnd : Bool) : List (UBFormula n) → DeMorganFormula n
    | [] => .const isAnd
    | [c] => ubToDM c
    | c :: cs =>
        if isAnd then .and (ubToDM c) (ubListToDM isAnd cs)
        else .or (ubToDM c) (ubListToDM isAnd cs)
end

private theorem ubListToDM_cons_cons {n : ℕ} (isAnd : Bool) (c a : UBFormula n)
    (as : List (UBFormula n)) :
    ubListToDM isAnd (c :: a :: as) =
      if isAnd then .and (ubToDM c) (ubListToDM isAnd (a :: as))
      else .or (ubToDM c) (ubListToDM isAnd (a :: as)) := rfl

/-- `ubToDM Φ` preserves Boolean evaluation identically on all inputs. -/
theorem ubToDM_eval {n : ℕ} (Φ : UBFormula n) (x : Fin n → Bool) :
    (ubToDM Φ).eval x = Φ.eval x := by
  induction Φ using UBFormula.ind with
  | hconst _ => rfl
  | hlit l =>
      simp only [ubToDM, DeMorganFormula.eval, UBFormula.eval, Lit.eval]
      cases hx : x l.var <;> cases hp : l.pos <;> rfl
  | hand cs ih =>
      simp only [ubToDM, UBFormula.eval, UBFormula.evalAll_eq_all]
      induction cs with
      | nil => rfl
      | cons c cs ihs =>
          cases cs with
          | nil =>
              simp only [ubListToDM, List.all_cons, List.all_nil, Bool.and_true]
              exact ih c List.mem_cons_self
          | cons a as =>
              rw [ubListToDM_cons_cons]
              simp only [↓reduceIte, DeMorganFormula.eval]
              rw [ih c List.mem_cons_self, ihs (fun c' hc' => ih c' (List.mem_cons_of_mem c hc'))]
              exact (List.all_cons).symm
  | hor cs ih =>
      simp only [ubToDM, UBFormula.eval, UBFormula.evalAny_eq_any]
      induction cs with
      | nil => rfl
      | cons c cs ihs =>
          cases cs with
          | nil =>
              simp only [ubListToDM, List.any_cons, List.any_nil, Bool.or_false]
              exact ih c List.mem_cons_self
          | cons a as =>
              rw [ubListToDM_cons_cons]
              simp only [Bool.false_eq_true, ↓reduceIte, DeMorganFormula.eval]
              rw [ih c List.mem_cons_self, ihs (fun c' hc' => ih c' (List.mem_cons_of_mem c hc'))]
              exact (List.any_cons).symm

private theorem ubListToDM_leafSize_le {n : ℕ} (isAnd : Bool) (cs : List (UBFormula n)) :
    (ubListToDM isAnd cs).leafSize ≤ max 1 (cs.map (fun c => (ubToDM c).leafSize)).sum := by
  induction cs with
  | nil => simp [ubListToDM, DeMorganFormula.leafSize]
  | cons c cs ih =>
      cases cs with
      | nil => simp [ubListToDM]
      | cons a as =>
          have ha : 1 ≤ (ubToDM a).leafSize := DeMorganFormula.leafSize_pos _
          have hc : 1 ≤ (ubToDM c).leafSize := DeMorganFormula.leafSize_pos _
          have hs_pos : 1 ≤ ((a :: as).map (fun c => (ubToDM c).leafSize)).sum := by
            simp only [List.map_cons, List.sum_cons]; omega
          have hih : (ubListToDM isAnd (a :: as)).leafSize ≤
              ((a :: as).map (fun c => (ubToDM c).leafSize)).sum := by
            rwa [Nat.max_eq_right hs_pos] at ih
          have hmap_cons : ((a :: as).map (fun c => (ubToDM c).leafSize)).sum =
              (ubToDM a).leafSize + (as.map (fun c => (ubToDM c).leafSize)).sum := rfl
          rw [hmap_cons] at hih
          have htot_pos : 1 ≤ ((c :: a :: as).map (fun c => (ubToDM c).leafSize)).sum := by
            simp only [List.map_cons, List.sum_cons]; omega
          rw [ubListToDM_cons_cons, Nat.max_eq_right htot_pos]
          cases isAnd <;> simp only [Bool.false_eq_true, ↓reduceIte,
            DeMorganFormula.leafSize, List.map_cons, List.sum_cons] <;> omega

private theorem list_sum_map_le_of_sublist {α : Type*} {L₁ L₂ : List α} (h : L₁.Sublist L₂)
    (f : α → ℕ) : (L₁.map f).sum ≤ (L₂.map f).sum := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem ubTruncate_wt_sum_le {n : ℕ} (hn : 1 ≤ n) (cs : List (UBFormula n))
    (ih : ∀ c ∈ cs, (ubToDM (ubTruncate n c)).leafSize ≤ max 1 (n * c.size)) :
    ((cs.map (ubTruncate n)).map
      (fun g : UBFormula n => if 1 ≤ g.size then (ubToDM g).leafSize else 0)).sum ≤
      n * UBFormula.sizeSum cs := by
  induction cs with
  | nil => simp [UBFormula.sizeSum]
  | cons c cs ihs =>
      simp only [List.map_cons, List.sum_cons, UBFormula.sizeSum, Nat.mul_add]
      have h1 : (if 1 ≤ (ubTruncate n c).size then (ubToDM (ubTruncate n c)).leafSize else 0) ≤
          n * c.size := by
        by_cases hsz : 1 ≤ (ubTruncate n c).size
        · rw [ite_eq_left hsz]
          have hc1 : 1 ≤ c.size := hsz.trans (size_ubTruncate_le n c)
          have hnc : 1 ≤ n * c.size := Nat.mul_pos hn hc1
          have ihc := ih c List.mem_cons_self
          rwa [Nat.max_eq_right hnc] at ihc
        · rw [ite_eq_right hsz]; exact Nat.zero_le _
      exact Nat.add_le_add h1 (ihs (fun c' hc' => ih c' (List.mem_cons_of_mem c hc')))

private theorem ubToDM_map_lit_sum_leafSize {n : ℕ} (ls : List (Lit n)) :
    ((ls.map UBFormula.lit).map (fun c => (ubToDM c).leafSize)).sum = ls.length := by
  induction ls with
  | nil => rfl
  | cons l ls ihL =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, ihL]
      change (DeMorganFormula.atom l.var l.pos).leafSize + ls.length = ls.length + 1
      simp only [DeMorganFormula.leafSize]
      omega

private theorem leafSize_ubTruncate_gate_le {n : ℕ} (hn : 1 ≤ n) (isAnd : Bool)
    (cs : List (UBFormula n))
    (ih : ∀ c ∈ cs, (ubToDM (ubTruncate n c)).leafSize ≤ max 1 (n * c.size)) :
    (ubToDM (truncateGate isAnd n (cs.map (ubTruncate n)))).leafSize ≤
      max 1 (n * (1 + UBFormula.sizeSum cs)) := by
  unfold truncateGate
  cases hclean : cleanGateChildren (!isAnd) (cs.map (ubTruncate n)) with
  | none =>
      dsimp only; simp [ubToDM, DeMorganFormula.leafSize]
  | some p =>
      rcases p with ⟨lits, nonLit⟩
      obtain ⟨hnod, hsub, hdep, _, _, _⟩ := cleanGateChildren_some_spec (!isAnd) _ hclean
      have hlen : lits.length ≤ n := by
        calc lits.length = (lits.map Lit.var).length := (List.length_map _).symm
        _ = (lits.map Lit.var).toFinset.card := (List.toFinset_card_of_nodup hnod).symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := Finset.card_fin n
      have hnot : ¬ n < lits.length := by omega
      dsimp only; rw [ite_eq_right hnot]
      have hgate_le : (ubToDM (if isAnd then UBFormula.andList (lits.map UBFormula.lit ++ nonLit)
            else UBFormula.orList (lits.map UBFormula.lit ++ nonLit))).leafSize ≤
          max 1 (lits.length + (nonLit.map (fun g => (ubToDM g).leafSize)).sum) := by
        have hsum_lit : ((lits.map UBFormula.lit).map (fun c => (ubToDM c).leafSize)).sum =
            lits.length := ubToDM_map_lit_sum_leafSize lits
        cases isAnd
        · simp only [Bool.false_eq_true, ↓reduceIte, ubToDM]
          have h1 := ubListToDM_leafSize_le false (lits.map UBFormula.lit ++ nonLit)
          rwa [List.map_append, List.sum_append, hsum_lit] at h1
        · simp only [↓reduceIte, ubToDM]
          have h1 := ubListToDM_leafSize_le true (lits.map UBFormula.lit ++ nonLit)
          rwa [List.map_append, List.sum_append, hsum_lit] at h1
      let wt : UBFormula n → ℕ := fun g => if 1 ≤ g.size then (ubToDM g).leafSize else 0
      have hnl_sum : (nonLit.map (fun g => (ubToDM g).leafSize)).sum ≤ (nonLit.map wt).sum := by
        have heq : nonLit.map (fun g => (ubToDM g).leafSize) = nonLit.map wt := by
          refine List.map_congr_left (fun g hg => ?_)
          have hgs : 1 ≤ g.size := (UBFormula.one_le_depth_iff_one_le_size g).mp (hdep g hg)
          simp [wt, hgs]
        rw [heq]
      have hsub_sum : (nonLit.map wt).sum ≤ ((cs.map (ubTruncate n)).map wt).sum :=
        list_sum_map_le_of_sublist hsub wt
      have hcs_sum : ((cs.map (ubTruncate n)).map wt).sum ≤ n * UBFormula.sizeSum cs :=
        ubTruncate_wt_sum_le hn cs ih
      have htot : lits.length + (nonLit.map (fun g => (ubToDM g).leafSize)).sum ≤
          n * (1 + UBFormula.sizeSum cs) := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add hlen (hnl_sum.trans (hsub_sum.trans hcs_sum))
      exact hgate_le.trans (max_le_max le_rfl htot)

/-- **Khrapchenko's Deduplicated-Literal Leaf-Size Bound (`[E4]`):**
For `1 ≤ n`, `(ubToDM (ubTruncate n Φ)).leafSize ≤ max 1 (n * Φ.size)`. -/
theorem ubToDM_ubTruncate_leafSize_le {n : ℕ} (hn : 1 ≤ n) (Φ : UBFormula n) :
    (ubToDM (ubTruncate n Φ)).leafSize ≤ max 1 (n * Φ.size) := by
  induction Φ using UBFormula.ind with
  | hconst _ => simp [ubTruncate, ubToDM, DeMorganFormula.leafSize]
  | hlit _ => simp [ubTruncate, ubToDM, DeMorganFormula.leafSize]
  | hand cs ih =>
      simpa [ubTruncate, ubTruncateList_eq_map, UBFormula.size] using
        leafSize_ubTruncate_gate_le hn true cs ih
  | hor cs ih =>
      simpa [ubTruncate, ubTruncateList_eq_map, UBFormula.size] using
        leafSize_ubTruncate_gate_le hn false cs ih

/-- `parityVec` equals `parityFn` pointwise for all `n`. -/
theorem parityVec_eq_parityFn (n : ℕ) : @parityVec n = parityFn n := by
  funext x
  have haux : ∀ (k : ℕ) (y : Fin n → Bool),
      (Finset.univ.filter (fun i : Fin n => y i = true)).card = k → parityVec y = parityFn n y := by
    intro k
    induction k with
    | zero =>
        intro y hy
        have hy0 : y = fun _ => false := by
          funext i
          by_contra hne
          have hmem : i ∈ Finset.univ.filter (fun j : Fin n => y j = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hne⟩
          have hpos : 0 < (Finset.univ.filter (fun j : Fin n => y j = true)).card :=
            Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        subst hy0
        have hp1 : parityVec (fun _ : Fin n => false) = false := by simp [parityVec]
        have hp2 : parityFn n (fun _ : Fin n => false) = false := by
          unfold parityFn
          have hfold : ∀ (L : List (Fin n)) (b : Bool),
              L.foldl (fun acc _ => acc ^^ false) b = b := by
            intro L; induction L with
            | nil => intro b; rfl
            | cons a as ihL => intro b; rw [List.foldl_cons, Bool.xor_false]; exact ihL b
          exact hfold _ false
        rw [hp1, hp2]
    | succ k ih =>
        intro y hy
        have hpos : 0 < (Finset.univ.filter (fun i : Fin n => y i = true)).card := by omega
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
        have hyi : y i₀ = true := (Finset.mem_filter.mp hi₀).2
        let y' := flipBit y i₀
        have hy'_eq : y' = Function.update y i₀ (!y i₀) := by
          funext j; by_cases hj : j = i₀
          · subst hj; simp [y', flipBit]
          · simp [y', flipBit_ne _ hj, Function.update_of_ne hj]
        have hcard' : (Finset.univ.filter (fun i : Fin n => y' i = true)).card = k := by
          have hs_eq : Finset.univ.filter (fun i : Fin n => y' i = true) =
              (Finset.univ.filter (fun i : Fin n => y i = true)).erase i₀ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            by_cases hj : i = i₀
            · subst hj; simp [y', flipBit, hyi]
            · simp [y', flipBit_ne _ hj, hj]
          rw [hs_eq, Finset.card_erase_of_mem hi₀, hy]; omega
        have hprev := ih y' hcard'
        have hv1 : parityVec y' = !parityVec y := parityVec_flipBit y i₀
        have hv2 : parityFn n y' = !parityFn n y := by
          rw [hy'_eq]; exact parityFn_update_not y i₀
        rw [hv1, hv2] at hprev
        cases hp1 : parityVec y <;> cases hp2 : parityFn n y <;> simp_all
  exact haux _ x rfl

/-- **`[E4]` Khrapchenko Parity Formula Lower Bound (`2 ≤ n`):**
For `2 ≤ n`, every `UBFormula n` computing `parityVec` has `n ≤ Φ.size` (`0` exceptions). -/
theorem ross15_khrapchenko_parity_size_lb {n : ℕ} (hn : 2 ≤ n) (Φ : UBFormula n)
    (hev : Φ.eval = @parityVec n) : n ≤ Φ.size := by
  let φ := ubToDM (ubTruncate n Φ)
  have hev_φ : ∀ x : Assignment n, φ.eval x = parityFn n x := by
    intro x; rw [ubToDM_eval, eval_ubTruncate_ge_n le_rfl, hev, parityVec_eq_parityFn]
  have hlb := (parity_leafSize_lb n).trans (minDeMorganLeafSize_le_leafSize (parityFn n) hev_φ)
  have hub := ubToDM_ubTruncate_leafSize_le (by omega : 1 ≤ n) Φ
  have hle : n ^ 2 ≤ max 1 (n * Φ.size) := hlb.trans hub
  by_cases h0 : Φ.size = 0
  · rw [h0, Nat.mul_zero, max_eq_left (Nat.zero_le 1)] at hle
    nlinarith
  · have hns : 1 ≤ n * Φ.size := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero h0)
    rw [Nat.max_eq_right hns] at hle
    nlinarith

/-- **`[E4]` Khrapchenko Parity Formula Lower Bound (`1 ≤ n`, `max 1 Φ.size` form):**
Valid for all `1 ≤ n`. -/
theorem ross15_khrapchenko_parity_size_lb_max1 {n : ℕ} (hn : 1 ≤ n) (Φ : UBFormula n)
    (hev : Φ.eval = @parityVec n) : n ≤ max 1 Φ.size := by
  by_cases hn2 : 2 ≤ n
  · exact (ross15_khrapchenko_parity_size_lb hn2 Φ hev).trans (le_max_right 1 Φ.size)
  · have hn1 : n = 1 := by omega
    subst hn1; exact le_max_left 1 Φ.size

/-- **Theorem 3 (Rossman 2015, exact constant `c₀ = 1 / 200000`):**
For every `1 ≤ d`, `2 ≤ n`, and depth-`(d+1)` formula `Φ : UBFormula n` computing `parityVec`,
`Real.exp ((1 / 200000) * d * (n^{1/d} - 1)) ≤ Φ.size`. -/
theorem ross15_theorem3_parity_formula_lb {n d : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    (Φ : UBFormula n) (hdep : Φ.depth ≤ d + 1) (hev : Φ.eval = @parityVec n) :
    Real.exp ((1 / 200000 : ℝ) * (d : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / d) - 1)) ≤ (Φ.size : ℝ) := by
  have hkr := ross15_khrapchenko_parity_size_lb hn Φ hev
  by_cases hd_reg : (d : ℝ) ≤ (1 / 12 : ℝ) * Real.log (n : ℝ)
  · have hn1 : 1 ≤ n := by omega
    have hdep1 : 1 ≤ Φ.depth := by
      rw [UBFormula.one_le_depth_iff_one_le_size]; omega
    let q' : ℚ := 1 / (n : ℚ)
    have hq'_pos : (0 : ℝ) < (q' : ℝ) := by simp [q']; positivity
    have hq'_le1 : (q' : ℝ) ≤ 1 := by
      simp only [q', Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      exact div_le_self (by norm_num) (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1)
    let S_add : Finset ℝ := {(q' : ℝ)}
    have hS_add : ∀ x ∈ S_add, 0 ≤ x ∧ x ≤ 1 := by
      intro x hx; rw [Finset.mem_singleton.mp hx]; exact ⟨hq'_pos.le, hq'_le1⟩
    let G := (rationalPartitionGrid n Φ.depth).refine S_add hS_add
    have hQ : ∀ q ∈ rationalThresholds n Φ.depth, (q : ℝ) ∈ Set.range G.pts :=
      fun q hq => PartitionGrid.subset_refine _ S_add hS_add (mem_range_rationalPartitionGrid _ _ hq)
    have hq'_mem : (q' : ℝ) ∈ Set.range G.pts :=
      PartitionGrid.mem_refine _ S_add hS_add (Finset.mem_singleton_self _)
    have hsw1 := (lemma9_switching_fixed_ge G Φ hdep1 hQ hq'_pos.le hq'_mem 1).2
    have hstars0 : gridProb G (fun ω : GridSample G n =>
        (stars (gridRestrict G ω (q' : ℝ))).card = 0) ≤ (Real.exp 1)⁻¹ := by
      have hgr := gridProb_gridRestrict (E := fun ρ : Restriction n => (stars ρ).card = 0) G hq'_mem
      rw [hgr]
      have h1 := restrictProb_stars_eq_zero_le (n := n) hq'_pos.le hq'_le1
      have hqn : -(q' : ℝ) * (n : ℝ) = -1 := by
        simp [q']; field_simp [show (n : ℝ) ≠ 0 by positivity]
      rwa [hqn, Real.exp_neg] at h1
    have hcover : (1 : ℝ) ≤
        gridProb G (fun ω => (stopTime G ω Φ : ℝ) ≤ (q' : ℝ)) +
          gridProb G (fun ω => (q' : ℝ) ≤ (stopTime G ω Φ : ℝ) ∧
            1 ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω (q' : ℝ)))) +
          gridProb G (fun ω : GridSample G n =>
            (stars (gridRestrict G ω (q' : ℝ))).card = 0) := by
      have hsum1 : gridProb G (fun _ : GridSample G n => True) = 1 := by
        simp [gridProb, gridPMF_sum_eq_one]
      rw [← hsum1]; unfold gridProb; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun ω _ => ?_)
      have hg0 : 0 ≤ gridPMF G ω := gridPMF_nonneg G ω
      have hdt : dtDepth (restrictBool Φ.eval (gridRestrict G ω (q' : ℝ))) =
          (stars (gridRestrict G ω (q' : ℝ))).card := by
        rw [hev]; exact dtDepth_restrictBool_parityVec _
      by_cases h1 : (stopTime G ω Φ : ℝ) ≤ (q' : ℝ)
      · simp [h1]; split_ifs <;> linarith
      · have h1ge : (q' : ℝ) ≤ (stopTime G ω Φ : ℝ) := by linarith
        by_cases h2 : (stars (gridRestrict G ω (q' : ℝ))).card = 0
        · simp [h1, h2]; split_ifs <;> linarith
        · have h2ge : 1 ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω (q' : ℝ))) := by
            rw [hdt]; omega
          simp [h1, h1ge, h2ge]; split_ifs <;> linarith
    have hprob_lb : (1 / 4 : ℝ) ≤ gridProb G (fun ω => (stopTime G ω Φ : ℝ) ≤ (q' : ℝ)) := by
      have hqtr := one_sub_two_inv_exp_gt_quarter
      simp only [pow_one, one_div] at hsw1
      linarith
    have hℓ_pos : 0 < (n : ℝ) / ((cSw : ℝ) ^ (d + 1)) := by simp [cSw]; positivity
    have hq'_eq : (q' : ℝ) = 1 / (((cSw : ℝ) ^ (d + 1)) * ((n : ℝ) / ((cSw : ℝ) ^ (d + 1)))) := by
      simp [q', cSw]; field_simp [show (n : ℝ) ≠ 0 by positivity]
    have hthm10 := ross15_theorem10_tail_bound d hd Φ hdep1 hdep G hQ hℓ_pos
    rw [← hq'_eq] at hthm10
    exact ross15_theorem3_regime1_alg hd hd_reg (Nat.cast_nonneg _) (hprob_lb.trans hthm10)
  · push Not at hd_reg
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let x : ℝ := Real.log (n : ℝ) / (d : ℝ)
    have hx_nn : 0 ≤ x := div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) hd_pos.le
    have hx_lt : x < 12 := by
      dsimp only [x]; rw [div_lt_iff₀ hd_pos]; linarith
    have hexp_sub : Real.exp x - 1 ≤ x * Real.exp x := by
      have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
      rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'] at h2
      linarith
    have he12_lt : Real.exp 12 ≤ 200000 := by
      have h1 : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpow : Real.exp 12 < (272 / 100 : ℝ) ^ 12 := by
        calc Real.exp 12 = Real.exp ((12 : ℕ) * (1 : ℝ)) := by norm_num
        _ = (Real.exp 1) ^ 12 := Real.exp_nat_mul 1 12
        _ < (272 / 100 : ℝ) ^ 12 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)
      linarith [show (272 / 100 : ℝ) ^ 12 ≤ 200000 by norm_num]
    have hrpow_eq : (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) = Real.exp x := by
      rw [Real.rpow_def_of_pos hn_pos]; congr 1; dsimp only [x]; ring
    have hexp_le : (1 / 200000 : ℝ) * (d : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / d) - 1) ≤ Real.log (n : ℝ) := by
      rw [hrpow_eq]
      have h1 : (d : ℝ) * (Real.exp x - 1) ≤ (d : ℝ) * (x * Real.exp x) :=
        mul_le_mul_of_nonneg_left hexp_sub hd_pos.le
      have h2 : (d : ℝ) * x = Real.log (n : ℝ) := by
        dsimp only [x]; field_simp [hd_pos.ne']
      have h3 : Real.exp x ≤ Real.exp 12 := Real.exp_le_exp.mpr hx_lt.le
      have h4 : (d : ℝ) * (x * Real.exp x) ≤ Real.log (n : ℝ) * 200000 := by
        calc (d : ℝ) * (x * Real.exp x) = Real.log (n : ℝ) * Real.exp x := by rw [← h2]; ring
        _ ≤ Real.log (n : ℝ) * 200000 :=
              mul_le_mul_of_nonneg_left (h3.trans he12_lt) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
      linarith
    calc Real.exp ((1 / 200000 : ℝ) * (d : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / d) - 1))
        ≤ Real.exp (Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_le
      _ = (n : ℝ) := Real.exp_log hn_pos
      _ ≤ (Φ.size : ℝ) := by exact_mod_cast hkr

/-- **Theorem 3 (`1 ≤ n`, `max 1 Φ.size` form):** valid for all `1 ≤ n, 1 ≤ d`. -/
theorem ross15_theorem3_parity_formula_lb_max1 {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (Φ : UBFormula n) (hdep : Φ.depth ≤ d + 1) (hev : Φ.eval = @parityVec n) :
    Real.exp ((1 / 200000 : ℝ) * (d : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / d) - 1)) ≤
      ((max 1 Φ.size : ℕ) : ℝ) := by
  by_cases hn2 : 2 ≤ n
  · exact (ross15_theorem3_parity_formula_lb hd hn2 Φ hdep hev).trans
      (by exact_mod_cast le_max_right 1 Φ.size)
  · have hn1 : n = 1 := by omega
    subst hn1
    simp only [Nat.cast_one, Real.one_rpow, sub_self, mul_zero, Real.exp_zero]
    exact_mod_cast le_max_left 1 Φ.size

/-- **General Parity Correlation Bound (Rossman 2015):**
For any rational restriction parameter `0 < p ≤ 1` and threshold `k : ℕ`, any depth-`(d+1)`
formula `Φ : UBFormula n` (`1 ≤ d`, `1 ≤ Φ.depth`) satisfies:
`|agreeProb Φ.eval (@parityVec n) - 1 / 2| ≤ (16 / 45)^k + 2^k * exp(-p*n/2) + Φ.size * C_ross15^d / exp(...)`. -/
theorem ross15_parity_correlation_general {n d k : ℕ} (hd : 1 ≤ d) (Φ : UBFormula n)
    (hdep1 : 1 ≤ Φ.depth) (hdep : Φ.depth ≤ d + 1) {p : ℚ} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1) :
    let ℓ : ℝ := 1 / (((cSw : ℝ) ^ (d + 1)) * (p : ℝ))
    |agreeProb Φ.eval (@parityVec n) - 1 / 2| ≤
      (16 / 45 : ℝ) ^ k +
        (2 : ℝ) ^ k * Real.exp (-(p : ℝ) * (n : ℝ) / 2) +
        (Φ.size : ℝ) * C_ross15 ^ d / Real.exp (Real.exp (-2) * (d : ℝ) * ℓ ^ ((1 : ℝ) / d)) := by
  intro ℓ
  let S_add : Finset ℝ := {(p : ℝ)}
  have hS_add : ∀ x ∈ S_add, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx; rw [Finset.mem_singleton.mp hx]; exact ⟨hp0.le, hp1⟩
  let G := (rationalPartitionGrid n Φ.depth).refine S_add hS_add
  have hQ : ∀ q ∈ rationalThresholds n Φ.depth, (q : ℝ) ∈ Set.range G.pts :=
    fun q hq => PartitionGrid.subset_refine _ S_add hS_add (mem_range_rationalPartitionGrid _ _ hq)
  have hp_mem : (p : ℝ) ∈ Set.range G.pts :=
    PartitionGrid.mem_refine _ S_add hS_add (Finset.mem_singleton_self _)
  have hrr := agreeProb_random_restriction (p : ℝ) Φ.eval (@parityVec n)
  have hsub1 : agreeProb Φ.eval (@parityVec n) - 1 / 2 =
      ∑ ρ : Restriction n,
        restrictPMF (p : ℝ) ρ * (agreeProb (restrictBool Φ.eval ρ) (restrictBool (@parityVec n) ρ) - 1 / 2) := by
    rw [← hrr]
    have hsum1 : ∑ ρ : Restriction n, restrictPMF (p : ℝ) ρ * (1 / 2 : ℝ) = 1 / 2 := by
      rw [← Finset.sum_mul, restrictPMF_sum_eq_one, one_mul]
    conv_lhs => rhs; rw [← hsum1]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun ρ _ => by ring)
  have habs : |agreeProb Φ.eval (@parityVec n) - 1 / 2| ≤
      ∑ ρ : Restriction n, restrictPMF (p : ℝ) ρ *
        |agreeProb (restrictBool Φ.eval ρ) (restrictBool (@parityVec n) ρ) - 1 / 2| := by
    rw [hsub1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun ρ _ => ?_))
    rw [abs_mul, abs_of_nonneg (restrictPMF_nonneg hp0.le hp1 ρ)]
  have hbad : ∑ ρ : Restriction n, restrictPMF (p : ℝ) ρ *
        |agreeProb (restrictBool Φ.eval ρ) (restrictBool (@parityVec n) ρ) - 1 / 2| ≤
      restrictProb (p : ℝ) (fun ρ : Restriction n => (stars ρ).card ≤ k) +
        restrictProb (p : ℝ) (fun ρ : Restriction n => k ≤ dtDepth (restrictBool Φ.eval ρ)) := by
    unfold restrictProb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun ρ _ => ?_)
    have hr0 : 0 ≤ restrictPMF (p : ℝ) ρ := restrictPMF_nonneg hp0.le hp1 ρ
    by_cases hlt : dtDepth (restrictBool Φ.eval ρ) < (stars ρ).card
    · have hhalf : agreeProb (restrictBool Φ.eval ρ) (restrictBool (@parityVec n) ρ) = 1 / 2 := by
        unfold agreeProb
        have hcnt := agreeCount_eq_of_dtDepth_lt_stars (n := n) (g := Φ.eval) (f := @parityVec n)
          parityVec_flipBit ρ hlt
        have hc : ((Finset.univ.filter (fun y : Fin n → Bool =>
            restrictBool Φ.eval ρ y = restrictBool (@parityVec n) ρ y)).card : ℝ) = (2 : ℝ) ^ n / 2 := by
          have h2c : (2 : ℝ) * ((Finset.univ.filter (fun y : Fin n → Bool =>
              restrictBool Φ.eval ρ y = restrictBool (@parityVec n) ρ y)).card : ℝ) = (2 : ℝ) ^ n := by
            exact_mod_cast hcnt
          linarith
        rw [hc]
        calc (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n / 2) = ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n) / 2 := by ring
        _ = 1 / 2 := by rw [← mul_pow]; norm_num
      rw [hhalf, sub_self, abs_zero, mul_zero]
      split_ifs <;> positivity
    · have hle_half : |agreeProb (restrictBool Φ.eval ρ) (restrictBool (@parityVec n) ρ) - 1 / 2| ≤ 1 := by
        have hb := agreeProb_bounds (restrictBool Φ.eval ρ) (restrictBool (@parityVec n) ρ)
        rw [abs_le]; constructor <;> linarith
      have hor : (stars ρ).card ≤ k ∨ k ≤ dtDepth (restrictBool Φ.eval ρ) := by omega
      rcases hor with hs | hd'
      · have h1 : restrictPMF (p : ℝ) ρ *
            |agreeProb (restrictBool Φ.eval ρ) (restrictBool (@parityVec n) ρ) - 1 / 2| ≤
            restrictPMF (p : ℝ) ρ := mul_le_of_le_one_right hr0 hle_half
        simp [hs]; split_ifs <;> linarith
      · have h1 : restrictPMF (p : ℝ) ρ *
            |agreeProb (restrictBool Φ.eval ρ) (restrictBool (@parityVec n) ρ) - 1 / 2| ≤
            restrictPMF (p : ℝ) ρ := mul_le_of_le_one_right hr0 hle_half
        simp [hd']; split_ifs <;> linarith
  have hcher := stars_lower_tail_chernoff (n := n) (k := k) hp0.le hp1
  have hdt_prob : restrictProb (p : ℝ) (fun ρ : Restriction n => k ≤ dtDepth (restrictBool Φ.eval ρ)) ≤
      (16 / 45 : ℝ) ^ k +
        (Φ.size : ℝ) * C_ross15 ^ d / Real.exp (Real.exp (-2) * (d : ℝ) * ℓ ^ ((1 : ℝ) / d)) := by
    rw [← gridProb_gridRestrict G hp_mem]
    have hsplit :
        gridProb G (fun ω => k ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω (p : ℝ)))) ≤
          gridProb G (fun ω => (p : ℝ) ≤ (stopTime G ω Φ : ℝ) ∧
              k ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω (p : ℝ)))) +
            gridProb G (fun ω => (stopTime G ω Φ : ℝ) ≤ (p : ℝ)) := by
      unfold gridProb; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun ω _ => ?_)
      have hg0 : 0 ≤ gridPMF G ω := gridPMF_nonneg G ω
      by_cases h1 : (p : ℝ) ≤ (stopTime G ω Φ : ℝ) <;>
        by_cases h2 : k ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω (p : ℝ)))
      · simp only [h1, h2, and_self, ↓reduceIte, le_add_iff_nonneg_right]; split_ifs <;> positivity
      · simp only [h1, h2, and_false, ↓reduceIte, zero_add]; split_ifs <;> positivity
      · have hle : (stopTime G ω Φ : ℝ) ≤ (p : ℝ) := by linarith
        simp only [h1, h2, false_and, ↓reduceIte, hle, zero_add, le_rfl]
      · simp only [h1, h2, and_false, ↓reduceIte, zero_add]; split_ifs <;> positivity
    have hsw := (lemma9_switching_fixed_ge G Φ hdep1 hQ hp0.le hp_mem k).1
    have hcSw_pos : (0 : ℝ) < (cSw : ℝ) := by simp [cSw]
    have hℓ_pos : 0 < ℓ := by
      dsimp only [ℓ]
      exact div_pos one_pos (mul_pos (pow_pos hcSw_pos _) hp0)
    have hp_eq : (p : ℝ) = 1 / (((cSw : ℝ) ^ (d + 1)) * ℓ) := by
      dsimp only [ℓ]; field_simp [hp0.ne', hcSw_pos.ne']
    have hthm10 := ross15_theorem10_tail_bound d hd Φ hdep1 hdep G hQ hℓ_pos
    rw [← hp_eq] at hthm10
    linarith
  linarith

/-- **Sub-Exponential Parity Correlation (`ross15_parity_correlation_exp`):**
Every depth-`(d+1)` formula `Φ : UBFormula n` (`1 ≤ d`, `1 ≤ n`) obeys the sub-exponential
correlation bound `|agreeProb Φ.eval (@parityVec n) - 1 / 2| ≤ (4 + Φ.size * 8^d) * exp(-n^{1/(d+1)} / 360)`. -/
theorem ross15_parity_correlation_exp {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (Φ : UBFormula n) (hdep : Φ.depth ≤ d + 1) :
    |agreeProb Φ.eval (@parityVec n) - 1 / 2| ≤
      (4 + (Φ.size : ℝ) * (8 : ℝ) ^ d) *
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) / 360)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let E : ℝ := (n : ℝ) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))
  have hE_ge1 : 1 ≤ E := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  by_cases hE_sm : E < 180
  · have hexp_ge : Real.exp (-1 / 2) ≤ Real.exp (-(E / 360)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h12 : (1 / 2 : ℝ) ≤ 4 * Real.exp (-(E / 360)) := by
      have he05 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.exp_neg]
        have hlt : Real.exp (1 / 2) < 2 := by
          have : (Real.exp (1 / 2)) ^ 2 < 2 ^ 2 := by
            rw [← Real.exp_nat_mul]; simp; exact lt_trans Real.exp_one_lt_d9 (by norm_num)
          nlinarith [Real.exp_pos (1 / 2)]
        calc (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
          _ < (Real.exp (1 / 2))⁻¹ := (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr hlt
      linarith
    have hbd : |agreeProb Φ.eval (@parityVec n) - 1 / 2| ≤ 1 / 2 := by
      have hb := agreeProb_bounds Φ.eval (@parityVec n)
      rw [abs_le]; constructor <;> linarith
    have hnn : 0 ≤ (Φ.size : ℝ) * (8 : ℝ) ^ d * Real.exp (-(E / 360)) := by positivity
    linarith
  · push Not at hE_sm
    by_cases hdep0 : Φ.depth = 0
    · have hn2 : 2 ≤ n := by
        have hE_le : E ≤ (n : ℝ) := by
          dsimp only [E]
          have h1 : (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ 1 := by
            rw [div_le_one hd1_pos]; exact_mod_cast (by omega : 1 ≤ d + 1)
          have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ)) h1
          simpa using this
        have : (2 : ℝ) ≤ (n : ℝ) := by linarith
        exact_mod_cast this
      have hvars1 : (ubVars Φ).card ≤ 1 := by
        cases Φ
        · simp [ubVars]
        · simp [ubVars]
        · simp [UBFormula.depth] at hdep0
        · simp [UBFormula.depth] at hdep0
      have hex_var : ∃ j : Fin n, j ∉ ubVars Φ := by
        by_contra hall
        push Not at hall
        have hc : (Finset.univ : Finset (Fin n)).card ≤ (ubVars Φ).card :=
          Finset.card_le_card (fun j _ => hall j)
        rw [Finset.card_fin] at hc
        omega
      obtain ⟨j, hj⟩ := hex_var
      have hagree_half : agreeProb Φ.eval (@parityVec n) = 1 / 2 := by
        let A := Finset.univ.filter (fun x : Fin n → Bool => Φ.eval x = parityVec x)
        let B := Finset.univ.filter (fun x : Fin n → Bool => Φ.eval x ≠ parityVec x)
        have hAB : A.card = B.card := by
          refine Finset.card_bij (fun x _ => flipBit x j) ?_ ?_ ?_
          · intro x hx
            have hfx := (Finset.mem_filter.mp hx).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [ubEval_flipBit_of_not_mem_vars Φ x hj, parityVec_flipBit, hfx]
            cases parityVec x <;> decide
          · intro x₁ _ x₂ _ heq; simpa [flipBit_invol] using congrArg (flipBit · j) heq
          · intro y hy
            have hfy := (Finset.mem_filter.mp hy).2
            refine ⟨flipBit y j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, flipBit_invol y j⟩
            rw [ubEval_flipBit_of_not_mem_vars Φ y hj, parityVec_flipBit]
            cases hf : Φ.eval y <;> cases hp : parityVec y <;> simp_all
        have hsp := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n → Bool))) (fun x => Φ.eval x = parityVec x)
        have htot : A.card + B.card = 2 ^ n := by
          simpa [A, B, Finset.card_univ, card_boolFun] using hsp
        have hc : (A.card : ℝ) = (2 : ℝ) ^ n / 2 := by
          have : 2 * A.card = 2 ^ n := by omega
          have : (2 : ℝ) * (A.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast this
          linarith
        unfold agreeProb; change (2 : ℝ)⁻¹ ^ n * (A.card : ℝ) = 1 / 2; rw [hc]
        calc (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n / 2) = ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n) / 2 := by ring
        _ = 1 / 2 := by rw [← mul_pow]; norm_num
      rw [hagree_half, sub_self, abs_zero]
      positivity
    · have hdep1 : 1 ≤ Φ.depth := Nat.pos_of_ne_zero hdep0
      let B_real : ℝ := 45 * (n : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ))
      let B : ℕ := Nat.ceil B_real
      have hB_ge45 : (45 : ℝ) ≤ B_real := by
        have : 1 ≤ (n : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) :=
          Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
        linarith
      have hB45 : 45 ≤ B := by exact_mod_cast hB_ge45.trans (Nat.le_ceil B_real)
      have hB_le : (B : ℝ) ≤ (46 / 45 : ℝ) * B_real := by
        have h1 : (B : ℝ) < B_real + 1 := Nat.ceil_lt_add_one (by linarith)
        linarith
      let p : ℚ := 1 / (B : ℚ)
      have hp0 : (0 : ℝ) < (p : ℝ) := by simp [p]; exact_mod_cast (by omega : 0 < B)
      have hp1 : (p : ℝ) ≤ 1 := by
        simp only [p, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
        exact div_le_self (by norm_num) (by exact_mod_cast (by omega : 1 ≤ B))
      let k : ℕ := Nat.floor ((p : ℝ) * (n : ℝ) / 3)
      have hgen := ross15_parity_correlation_general (k := k) hd Φ hdep1 hdep hp0 hp1
      have hEn : E * (n : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) = (n : ℝ) := by
        dsimp only [E]; rw [← Real.rpow_add hn_pos]
        have h1 : (1 : ℝ) / ((d + 1 : ℕ) : ℝ) + (d : ℝ) / ((d + 1 : ℕ) : ℝ) = 1 := by
          field_simp [hd1_pos.ne']; push_cast; ring
        rw [h1, Real.rpow_one]
      have hpn_ge : E / 46 ≤ (p : ℝ) * (n : ℝ) := by
        have hp_eq : (p : ℝ) = 1 / (B : ℝ) := by simp [p]
        rw [hp_eq, one_div_mul_eq_div, le_div_iff₀ (by exact_mod_cast (by omega : 0 < B))]
        calc E / 46 * (B : ℝ) ≤ E / 46 * ((46 / 45 : ℝ) * B_real) :=
              mul_le_mul_of_nonneg_left hB_le (by positivity)
          _ = E * (n : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) := by dsimp only [B_real]; ring
          _ = (n : ℝ) := hEn
      have hk_ge : E / 138 - 1 ≤ (k : ℝ) := by
        have : (p : ℝ) * (n : ℝ) / 3 - 1 < (k : ℝ) :=
          sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one ((p : ℝ) * (n : ℝ) / 3))
        linarith
      have hk_le : (k : ℝ) ≤ (p : ℝ) * (n : ℝ) / 3 := Nat.floor_le (by positivity)
      have ht1 : (16 / 45 : ℝ) ^ k ≤ 3 * Real.exp (-(E / 360)) := by
        have h16e : (16 / 45 : ℝ) ≤ Real.exp (-1) := by
          rw [Real.exp_neg]
          have he : Real.exp 1 < 45 / 16 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have h1 : (45 / 16 : ℝ)⁻¹ ≤ (Real.exp 1)⁻¹ := by
            exact inv_anti₀ (Real.exp_pos 1) he.le
          norm_num at h1; exact h1
        calc (16 / 45 : ℝ) ^ k ≤ (Real.exp (-1)) ^ k := pow_le_pow_left₀ (by norm_num) h16e k
          _ = Real.exp (-(k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (1 - E / 138) := Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp 1 * Real.exp (-(E / 138)) := by rw [sub_eq_add_neg, Real.exp_add]
          _ ≤ 3 * Real.exp (-(E / 360)) := by
              refine mul_le_mul (le_trans Real.exp_one_lt_d9.le (by norm_num))
                (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by norm_num)
      have ht2 : (2 : ℝ) ^ k * Real.exp (-(p : ℝ) * (n : ℝ) / 2) ≤ Real.exp (-(E / 360)) := by
        have hlog2 : Real.log 2 ≤ 1 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]; exact le_trans (by norm_num) Real.exp_one_gt_d9.le
        have h2k : (2 : ℝ) ^ k ≤ Real.exp ((p : ℝ) * (n : ℝ) / 3) := by
          calc (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
                rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
            _ ≤ Real.exp ((p : ℝ) * (n : ℝ) / 3) := by
                refine Real.exp_le_exp.mpr ?_
                have h1 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
                linarith
        calc (2 : ℝ) ^ k * Real.exp (-(p : ℝ) * (n : ℝ) / 2)
            ≤ Real.exp ((p : ℝ) * (n : ℝ) / 3) * Real.exp (-(p : ℝ) * (n : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right h2k (Real.exp_pos _).le
          _ = Real.exp (-((p : ℝ) * (n : ℝ) / 6)) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(E / 360)) := Real.exp_le_exp.mpr (by linarith)
      have ht3 : (Φ.size : ℝ) * C_ross15 ^ d /
          Real.exp (Real.exp (-2) * (d : ℝ) * (1 / (((cSw : ℝ) ^ (d + 1)) * (p : ℝ))) ^ ((1 : ℝ) / d)) ≤
          (Φ.size : ℝ) * (8 : ℝ) ^ d * Real.exp (-(E / 360)) := by
        have hp_le_real : B_real ≤ (B : ℝ) := Nat.le_ceil B_real
        have hℓ_lb : (n : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) / (45 : ℝ) ^ d ≤
            1 / (((cSw : ℝ) ^ (d + 1)) * (p : ℝ)) := by
          have hp_eq : (p : ℝ) = 1 / (B : ℝ) := by simp [p]
          have hc45 : (cSw : ℝ) = 45 := by simp [cSw]
          rw [hp_eq, hc45]
          calc (n : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) / (45 : ℝ) ^ d
              = B_real / (45 : ℝ) ^ (d + 1) := by dsimp only [B_real]; rw [pow_succ']; ring
            _ ≤ (B : ℝ) / (45 : ℝ) ^ (d + 1) := div_le_div_of_nonneg_right hp_le_real (by positivity)
            _ = 1 / ((45 : ℝ) ^ (d + 1) * (1 / (B : ℝ))) := by field_simp
        have hrpow_lb : E / 45 ≤ (1 / (((cSw : ℝ) ^ (d + 1)) * (p : ℝ))) ^ ((1 : ℝ) / (d : ℝ)) := by
          have h1 : (1 : ℝ) / ((d + 1 : ℕ) : ℝ) = ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by
            field_simp [hd_pos.ne']
          have hn_rw : E = ((n : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / (d : ℝ)) := by
            dsimp only [E]; rw [← Real.rpow_mul hn_pos.le, ← h1]
          have h45_rw : (45 : ℝ) = ((45 : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) := by
            have h2 : (d : ℝ) * ((1 : ℝ) / (d : ℝ)) = 1 := mul_one_div_cancel hd_pos.ne'
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), h2, Real.rpow_one]
          calc E / 45 = ((n : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) / (45 : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) := by
                rw [Real.div_rpow (by positivity) (by positivity), ← hn_rw, ← h45_rw]
            _ ≤ (1 / (((cSw : ℝ) ^ (d + 1)) * (p : ℝ))) ^ ((1 : ℝ) / (d : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hℓ_lb (by positivity)
        have hexp2_lt : Real.exp 2 < (74 / 10 : ℝ) := theorem4_real_exp_two_lt_7_4
        have harg_lb : E / 360 ≤ Real.exp (-2) * (d : ℝ) *
            (1 / (((cSw : ℝ) ^ (d + 1)) * (p : ℝ))) ^ ((1 : ℝ) / (d : ℝ)) := by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have hinv : (1 / 360 : ℝ) ≤ Real.exp (-2) / 45 := by
            rw [Real.exp_neg]
            have h1 : (360 : ℝ)⁻¹ ≤ (Real.exp 2 * 45)⁻¹ := inv_anti₀ (by positivity) (by linarith)
            simpa [div_eq_mul_inv, mul_comm] using h1
          have hd_step : Real.exp (-2) * 1 * (E / 45) ≤ Real.exp (-2) * (d : ℝ) * (E / 45) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd1 (Real.exp_pos _).le) (by positivity)
          calc E / 360 = (1 / 360 : ℝ) * E := by ring
            _ ≤ (Real.exp (-2) / 45) * E := mul_le_mul_of_nonneg_right hinv (by positivity)
            _ = Real.exp (-2) * 1 * (E / 45) := by ring
            _ ≤ Real.exp (-2) * (d : ℝ) * (E / 45) := hd_step
            _ ≤ Real.exp (-2) * (d : ℝ) *
                  (1 / (((cSw : ℝ) ^ (d + 1)) * (p : ℝ))) ^ ((1 : ℝ) / (d : ℝ)) :=
                mul_le_mul_of_nonneg_left hrpow_lb (by positivity)
        have hC8 : C_ross15 < 8 := lt_trans C_ross15_bounds.2 (by norm_num)
        have hC0 : 0 ≤ C_ross15 := by linarith [C_ross15_bounds.1]
        have hsz : (Φ.size : ℝ) * C_ross15 ^ d ≤ (Φ.size : ℝ) * (8 : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC0 hC8.le d) (Nat.cast_nonneg _)
        rw [div_eq_mul_inv, ← Real.exp_neg]
        exact mul_le_mul hsz (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
      linarith

/-! ## Section 4: `Corollary 11` (`AC⁰` Circuit vs. Bounded-Depth Formula Size Separation) -/

/-- Parity evaluated on the `m`-bit prefix (`m ≤ n`) of an `n`-bit input. -/
def parityPrefix (m n : ℕ) (hm : m ≤ n) (x : Fin n → Bool) : Bool :=
  @parityVec m (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩)

/-- Embed a `DMGate m` into `DMGate n` (`m ≤ n`) on the `m`-bit prefix. -/
def dmGateEmbedPrefix {m n : ℕ} (hm : m ≤ n) : DMGate m → DMGate n
  | .lit l => .lit ⟨⟨l.var.1, Nat.lt_of_lt_of_le l.var.2 hm⟩, l.pos⟩
  | .const b => .const b
  | .andGate cs => .andGate cs
  | .orGate cs => .orGate cs

/-- Embed a `DeMorganAC0 m` circuit into `DeMorganAC0 n` (`m ≤ n`) on the `m`-bit prefix. -/
def ac0EmbedPrefix {m n : ℕ} (hm : m ≤ n) (C : DeMorganAC0 m) : DeMorganAC0 n where
  gates := C.gates.map (dmGateEmbedPrefix hm)
  output := C.output

/-- Prefix embedding preserves well-formedness, depth, gate count, and computes `C` on the prefix. -/
theorem ac0EmbedPrefix_spec {m n : ℕ} (hm : m ≤ n) (C : DeMorganAC0 m)
    (hwf : C.WellFormed) :
    (ac0EmbedPrefix hm C).WellFormed ∧
    (ac0EmbedPrefix hm C).depth = C.depth ∧
    (ac0EmbedPrefix hm C).gates.length = C.gates.length ∧
    (∀ x : Fin n → Bool,
      (ac0EmbedPrefix hm C).eval x = C.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩)) := by
  have hlen : (ac0EmbedPrefix hm C).gates.length = C.gates.length := List.length_map _
  have hval : ∀ (pos : ℕ) (g : DMGate m), (dmGateEmbedPrefix hm g).valid pos = g.valid pos :=
    fun _ g => by cases g <;> rfl
  have hwf' : (ac0EmbedPrefix hm C).WellFormed := by
    refine ⟨hlen ▸ hwf.1, fun ⟨i, hi⟩ => ?_⟩
    have him : i < C.gates.length := by simpa [hlen] using hi
    show (ac0EmbedPrefix hm C).gates[i].valid i = true
    simp only [ac0EmbedPrefix, List.getElem_map, hval]
    exact hwf.2 ⟨i, him⟩
  have hdep_gate : ∀ (ds : List ℕ) (g : DMGate m),
      dmGateDepth ds (dmGateEmbedPrefix hm g) = dmGateDepth ds g := fun _ g => by
    cases g <;> rfl
  have hdep_eq : (ac0EmbedPrefix hm C).depth = C.depth := by
    unfold DeMorganAC0.depth dmDepths ac0EmbedPrefix
    dsimp only
    rw [List.foldl_map]
    have hfn : (fun ds g => ds ++ [dmGateDepth ds (dmGateEmbedPrefix hm g)]) =
        (fun ds g => ds ++ [dmGateDepth ds g]) := by
      funext ds g; rw [hdep_gate]
    rw [hfn]
  have heval_eq : ∀ x : Fin n → Bool,
      (ac0EmbedPrefix hm C).eval x = C.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) := by
    intro x
    have hev_gate : ∀ (prev : List Bool) (g : DMGate m),
        (dmGateEmbedPrefix hm g).eval x prev =
          g.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) prev := fun _ g => by
      cases g <;> rfl
    unfold DeMorganAC0.eval dmEvalGates ac0EmbedPrefix
    dsimp only
    rw [List.foldl_map]
    have hfn : (fun acc g => acc ++ [(dmGateEmbedPrefix hm g).eval x acc]) =
        (fun acc g => acc ++ [g.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) acc]) := by
      funext acc g; rw [hev_gate]
    rw [hfn]
  exact ⟨hwf', hdep_eq, hlen, heval_eq⟩

mutual
  /-- Fix all tail variables `m ≤ i` of `Φ : UBFormula n` to `false`, yielding `UBFormula m`. -/
  def ubRestrictTailFalse {m n : ℕ} (hm : m ≤ n) : UBFormula n → UBFormula m
    | .const b => .const b
    | .lit l => if h : l.var.1 < m then .lit ⟨⟨l.var.1, h⟩, l.pos⟩ else .const (!l.pos)
    | .andList cs => .andList (ubRestrictTailFalseList hm cs)
    | .orList cs => .orList (ubRestrictTailFalseList hm cs)

  /-- Map `ubRestrictTailFalse hm` across a child list. -/
  def ubRestrictTailFalseList {m n : ℕ} (hm : m ≤ n) : List (UBFormula n) → List (UBFormula m)
    | [] => []
    | c :: cs => ubRestrictTailFalse hm c :: ubRestrictTailFalseList hm cs
end

private theorem ubRestrictTailFalseList_eq_map {m n : ℕ} (hm : m ≤ n) (cs : List (UBFormula n)) :
    ubRestrictTailFalseList hm cs = cs.map (ubRestrictTailFalse hm) := by
  induction cs with
  | nil => rfl
  | cons a as ih => simp [ubRestrictTailFalseList, ih]

/-- Tail restriction evaluates identically to padding `y : Fin m → Bool` with `false` on tail bits. -/
theorem eval_ubRestrictTailFalse {m n : ℕ} (hm : m ≤ n) (Φ : UBFormula n) (y : Fin m → Bool) :
    (ubRestrictTailFalse hm Φ).eval y =
      Φ.eval (fun i : Fin n => if h : i.1 < m then y ⟨i.1, h⟩ else false) := by
  induction Φ using UBFormula.ind with
  | hconst _ => rfl
  | hlit l =>
      by_cases h : l.var.1 < m
      · simp only [ubRestrictTailFalse, h, ↓reduceDIte, UBFormula.eval, Lit.eval]
      · simp only [ubRestrictTailFalse, h, ↓reduceDIte, UBFormula.eval, Lit.eval]
        cases l.pos <;> rfl
  | hand cs ih =>
      simp only [ubRestrictTailFalse, ubRestrictTailFalseList_eq_map, UBFormula.eval,
        UBFormula.evalAll_eq_all]
      induction cs with
      | nil => rfl
      | cons a as ihs =>
          rw [List.map_cons, List.all_cons, List.all_cons, ih a List.mem_cons_self,
            ihs (fun c hc => ih c (List.mem_cons_of_mem a hc))]
  | hor cs ih =>
      simp only [ubRestrictTailFalse, ubRestrictTailFalseList_eq_map, UBFormula.eval,
        UBFormula.evalAny_eq_any]
      induction cs with
      | nil => rfl
      | cons a as ihs =>
          rw [List.map_cons, List.any_cons, List.any_cons, ih a List.mem_cons_self,
            ihs (fun c hc => ih c (List.mem_cons_of_mem a hc))]

/-- Tail restriction never increases formula depth. -/
theorem depth_ubRestrictTailFalse_le {m n : ℕ} (hm : m ≤ n) (Φ : UBFormula n) :
    (ubRestrictTailFalse hm Φ).depth ≤ Φ.depth := by
  induction Φ using UBFormula.ind with
  | hconst _ => simp [ubRestrictTailFalse, UBFormula.depth]
  | hlit l => by_cases h : l.var.1 < m <;> simp [ubRestrictTailFalse, h, UBFormula.depth]
  | hand cs ih =>
      simp only [ubRestrictTailFalse, ubRestrictTailFalseList_eq_map, UBFormula.depth]
      refine Nat.add_le_add_left ?_ 1
      induction cs with
      | nil => exact le_rfl
      | cons a as ihs =>
          simp only [List.map_cons, UBFormula.depthMax]
          exact max_le_max (ih a List.mem_cons_self)
            (ihs (fun c hc => ih c (List.mem_cons_of_mem a hc)))
  | hor cs ih =>
      simp only [ubRestrictTailFalse, ubRestrictTailFalseList_eq_map, UBFormula.depth]
      refine Nat.add_le_add_left ?_ 1
      induction cs with
      | nil => exact le_rfl
      | cons a as ihs =>
          simp only [List.map_cons, UBFormula.depthMax]
          exact max_le_max (ih a List.mem_cons_self)
            (ihs (fun c hc => ih c (List.mem_cons_of_mem a hc)))

/-- Tail restriction never increases formula size (`UBFormula.size`). -/
theorem size_ubRestrictTailFalse_le {m n : ℕ} (hm : m ≤ n) (Φ : UBFormula n) :
    (ubRestrictTailFalse hm Φ).size ≤ Φ.size := by
  induction Φ using UBFormula.ind with
  | hconst _ => simp [ubRestrictTailFalse, UBFormula.size]
  | hlit l => by_cases h : l.var.1 < m <;> simp [ubRestrictTailFalse, h, UBFormula.size]
  | hand cs ih =>
      simp only [ubRestrictTailFalse, ubRestrictTailFalseList_eq_map, UBFormula.size]
      refine Nat.add_le_add_left ?_ 1
      induction cs with
      | nil => exact le_rfl
      | cons a as ihs =>
          simp only [List.map_cons, UBFormula.sizeSum]
          exact Nat.add_le_add (ih a List.mem_cons_self)
            (ihs (fun c hc => ih c (List.mem_cons_of_mem a hc)))
  | hor cs ih =>
      simp only [ubRestrictTailFalse, ubRestrictTailFalseList_eq_map, UBFormula.size]
      refine Nat.add_le_add_left ?_ 1
      induction cs with
      | nil => exact le_rfl
      | cons a as ihs =>
          simp only [List.map_cons, UBFormula.sizeSum]
          exact Nat.add_le_add (ih a List.mem_cons_self)
            (ihs (fun c hc => ih c (List.mem_cons_of_mem a hc)))

/-- Optimal block parameter `b(n, d) = min (Nat.log 2 n) ⌊n^{1/d}⌋` for `Corollary 11`. -/
noncomputable def cor11Block (n d : ℕ) : ℕ :=
  min (Nat.log 2 n) (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))))

private theorem cor11Block_pow_le_n {n d : ℕ} (hd : 1 ≤ d) (hb : 2 ≤ cor11Block n d) :
    (cor11Block n d) ^ d ≤ n := by
  have hlog2 : 2 ≤ Nat.log 2 n := hb.trans (min_le_left _ _)
  have hn_ne0 : n ≠ 0 := by intro h0; subst h0; simp at hlog2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_ne0)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb_fl : cor11Block n d ≤ Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) := min_le_right _ _
  have hb_real : ((cor11Block n d : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    (show ((cor11Block n d : ℕ) : ℝ) ≤
        ((Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) : ℕ) : ℝ) by exact_mod_cast hb_fl).trans
      (Nat.floor_le (by positivity))
  have hpow : (((cor11Block n d) ^ d : ℕ) : ℝ) ≤ (n : ℝ) := by
    calc (((cor11Block n d) ^ d : ℕ) : ℝ)
        = ((cor11Block n d : ℝ) ^ (d : ℝ)) := by rw [Nat.cast_pow, ← Real.rpow_natCast]
      _ ≤ ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ (d : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hb_real hd_pos.le
      _ = (n : ℝ) ^ (((1 : ℝ) / (d : ℝ)) * (d : ℝ)) := (Real.rpow_mul hn_pos.le _ _).symm
      _ = (n : ℝ) := by rw [one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  exact_mod_cast hpow

private theorem two_pow_cor11Block_le_n {n d : ℕ} (hb : 2 ≤ cor11Block n d) :
    2 ^ cor11Block n d ≤ n := by
  have hlog2 : 2 ≤ Nat.log 2 n := hb.trans (min_le_left _ _)
  have hn_ne0 : n ≠ 0 := by intro h0; subst h0; simp at hlog2
  exact (Nat.pow_le_pow_right (by norm_num) (min_le_left _ _)).trans
    (Nat.pow_log_le_self 2 hn_ne0)

/-- Explicit depth-`(d+1)` polynomial-size `AC⁰` circuit witnessing Rossman `Corollary 11`. -/
noncomputable def cor11Circuit (n d : ℕ) : DeMorganAC0 n :=
  if h : 1 ≤ d ∧ 2 ≤ cor11Block n d then
    let b := cor11Block n d
    have hm : b ^ ((d + 1) - 1) ≤ n := by
      simpa [Nat.add_sub_cancel] using cor11Block_pow_le_n h.1 h.2
    ac0EmbedPrefix hm (parityAC0Circuit (d + 1) b (by omega))
  else
    { gates := [.const false], output := 0 }

/-- **Corollary 11 (Finite Quantitative Separation, Rossman 2015):**
For `1 ≤ d` and `2 ≤ b = cor11Block n d`, `cor11Circuit n d` is a well-formed depth-`≤ d + 1`
`DeMorganAC0 n` circuit of size `≤ 6 * n ^ 2` computing `parityPrefix (b ^ d) n`, yet every
depth-`≤ d + 1` `UBFormula n` computing `(cor11Circuit n d).eval` requires size
`≥ exp((1 / 200000) * d * (b - 1))`. -/
theorem ross15_corollary11_finite_separation {n d : ℕ} (hd : 1 ≤ d) (hb : 2 ≤ cor11Block n d) :
    let b := cor11Block n d
    have hm : b ^ d ≤ n := cor11Block_pow_le_n hd hb
    (cor11Circuit n d).WellFormed ∧
    (cor11Circuit n d).depth ≤ d + 1 ∧
    (cor11Circuit n d).gates.length ≤ 6 * n ^ 2 ∧
    (cor11Circuit n d).eval = parityPrefix (b ^ d) n hm ∧
    ∀ Φ : UBFormula n, Φ.depth ≤ d + 1 → Φ.eval = (cor11Circuit n d).eval →
      Real.exp ((1 / 200000 : ℝ) * (d : ℝ) * ((b : ℝ) - 1)) ≤ (Φ.size : ℝ) := by
  intro b hm
  have hm' : b ^ ((d + 1) - 1) ≤ n := by simpa [Nat.add_sub_cancel] using hm
  have hc_eq : cor11Circuit n d = ac0EmbedPrefix hm' (parityAC0Circuit (d + 1) b (by omega)) := by
    dsimp only [b]
    unfold cor11Circuit
    simp only [hd, hb, and_self, ↓reduceDIte]
  have hspec := parityAC0Circuit_spec (by omega : 2 ≤ d + 1) hb
  have hemb := ac0EmbedPrefix_spec hm' (parityAC0Circuit (d + 1) b (by omega)) hspec.1
  rw [hc_eq]
  have heval_eq : (ac0EmbedPrefix hm' (parityAC0Circuit (d + 1) b (by omega))).eval =
      parityPrefix (b ^ d) n hm := by
    funext x
    rw [hemb.2.2.2 x, hspec.2.2.2]
    rfl
  have hdep_le : (ac0EmbedPrefix hm' (parityAC0Circuit (d + 1) b (by omega))).depth ≤ d + 1 :=
    (hemb.2.1).trans_le hspec.2.1
  have hlen_le : (ac0EmbedPrefix hm' (parityAC0Circuit (d + 1) b (by omega))).gates.length ≤
      6 * n ^ 2 := by
    rw [hemb.2.2.1]
    have hs1 : (parityAC0Circuit (d + 1) b (by omega)).gates.length ≤ 6 * b ^ (d - 1) * 2 ^ b := by
      simpa [Nat.add_sub_cancel] using hspec.2.2.1
    have hbd1 : b ^ (d - 1) ≤ n :=
      (Nat.pow_le_pow_right (by omega : 0 < b) (Nat.sub_le d 1)).trans hm
    have h2bn : 2 ^ b ≤ n := two_pow_cor11Block_le_n hb
    calc (parityAC0Circuit (d + 1) b (by omega)).gates.length
        ≤ 6 * b ^ (d - 1) * 2 ^ b := hs1
      _ ≤ 6 * n * n := Nat.mul_le_mul (Nat.mul_le_mul_left 6 hbd1) h2bn
      _ = 6 * n ^ 2 := by ring
  refine ⟨hemb.1, hdep_le, hlen_le, heval_eq, fun Φ hdep hΦ => ?_⟩
  have hm2 : 2 ≤ b ^ d := by
    have h1 : b ^ 1 ≤ b ^ d := Nat.pow_le_pow_right (by omega : 0 < b) hd
    rw [pow_one] at h1
    exact hb.trans h1
  let Ψ : UBFormula (b ^ d) := ubRestrictTailFalse hm Φ
  have hΨ_eval : Ψ.eval = @parityVec (b ^ d) := by
    funext y
    rw [eval_ubRestrictTailFalse hm Φ y, hΦ, heval_eq]
    unfold parityPrefix
    congr 1; funext i; simp [i.2]
  have hΨ_dep : Ψ.depth ≤ d + 1 := (depth_ubRestrictTailFalse_le hm Φ).trans hdep
  have hthm3 := ross15_theorem3_parity_formula_lb hd hm2 Ψ hΨ_dep hΨ_eval
  have hrpow_b : ((b ^ d : ℕ) : ℝ) ^ ((1 : ℝ) / d) = (b : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  rw [hrpow_b] at hthm3
  exact hthm3.trans (by exact_mod_cast size_ubRestrictTailFalse_le hm Φ)

private theorem nat_log2_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 1 ≤ (Nat.log 2 n : ℝ) ∧ (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlt : (n : ℝ) < Real.exp ((Nat.log 2 n : ℝ) + 1) := by
    have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have h2_le : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    calc (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hn_lt
      _ ≤ (Real.exp 1) ^ (Nat.log 2 n + 1) := pow_le_pow_left₀ (by norm_num) h2_le _
      _ = Real.exp (((Nat.log 2 n + 1 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
      _ = Real.exp ((Nat.log 2 n : ℝ) + 1) := by push_cast; ring_nf
  have hlo : Real.log (n : ℝ) - 1 ≤ (Nat.log 2 n : ℝ) := by
    have hlog := Real.log_lt_log hn_pos hlt
    rw [Real.log_exp] at hlog
    linarith
  have hle : Real.exp (Nat.log 2 n : ℝ) ≤ Real.exp (2 * Real.log (n : ℝ)) := by
    have h2L : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h1 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    calc Real.exp (Nat.log 2 n : ℝ)
        = Real.exp ((Nat.log 2 n : ℕ) * (1 : ℝ)) := by ring_nf
      _ = (Real.exp 1) ^ Nat.log 2 n := Real.exp_nat_mul 1 _
      _ ≤ (4 : ℝ) ^ Nat.log 2 n := pow_le_pow_left₀ (Real.exp_pos 1).le h1 _
      _ = ((2 : ℝ) ^ Nat.log 2 n) ^ 2 := by
          calc (4 : ℝ) ^ Nat.log 2 n = ((2 : ℝ) ^ 2) ^ Nat.log 2 n := by norm_num
            _ = (2 : ℝ) ^ (2 * Nat.log 2 n) := by rw [← pow_mul]
            _ = (2 : ℝ) ^ (Nat.log 2 n * 2) := by rw [Nat.mul_comm]
            _ = ((2 : ℝ) ^ Nat.log 2 n) ^ 2 := by rw [pow_mul]
      _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2L) 2
      _ = Real.exp (2 * Real.log (n : ℝ)) := by
          rw [mul_comm 2 (Real.log (n : ℝ)), Real.exp_mul, Real.exp_log hn_pos, Real.rpow_two]
  exact ⟨hlo, Real.exp_le_exp.mp hle⟩

private theorem real_log_gt_five_of_ge_256 {n : ℕ} (hn : 256 ≤ n) : 5 < Real.log (n : ℝ) := by
  have he5 : Real.exp 5 < (n : ℝ) := by
    have he1 : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp 5 < (272 / 100 : ℝ) ^ 5 := by
      calc Real.exp 5 = Real.exp ((5 : ℕ) * (1 : ℝ)) := by norm_num
      _ = (Real.exp 1) ^ 5 := Real.exp_nat_mul 1 5
      _ < (272 / 100 : ℝ) ^ 5 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)
    have hn_ge : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [show (272 / 100 : ℝ) ^ 5 < 256 by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos 5) he5
  rwa [Real.log_exp] at hlog

/-- **Corollary 11 (Super-Polynomial Depth-`ω(1) ∩ o(log n)` Separation, Rossman 2015):**
For every depth schedule `d : ℕ → ℕ` with `ω(1) ≤ d(n) ≤ o(log n)`, `cor11Circuit n (d n)` is a
well-formed polynomial-size (`≤ 6 * max 1 (n ^ 2)`) depth-`≤ d n + 1` `DeMorganAC0 n` family that
no polynomial-size depth-`≤ d n + 1` `UBFormula n` family can compute. -/
theorem ross15_corollary11_superpoly_separation (d : ℕ → ℕ)
    (h_omega : ∀ M : ℕ, ∃ N₁ : ℕ, ∀ n ≥ N₁, M ≤ d n)
    (h_littleo : ∀ eps : ℝ, 0 < eps → ∃ N₂ : ℕ, ∀ n ≥ N₂, (d n : ℝ) ≤ eps * Real.log (n : ℝ)) :
    (∀ n : ℕ, (cor11Circuit n (d n)).WellFormed ∧
      (cor11Circuit n (d n)).depth ≤ d n + 1 ∧
      (cor11Circuit n (d n)).gates.length ≤ 6 * max 1 (n ^ 2)) ∧
    (∀ (A k : ℕ), ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ Φ : UBFormula n,
      Φ.depth ≤ d n + 1 → Φ.eval = (cor11Circuit n (d n)).eval → A * n ^ k < Φ.size) := by
  refine ⟨fun n => ?_, fun A k => ?_⟩
  · by_cases h : 1 ≤ d n ∧ 2 ≤ cor11Block n (d n)
    · have hf := ross15_corollary11_finite_separation h.1 h.2
      exact ⟨hf.1, hf.2.1, hf.2.2.1.trans (Nat.mul_le_mul_left 6 (le_max_right 1 (n ^ 2)))⟩
    · simp only [cor11Circuit, h, ↓reduceDIte]
      refine ⟨⟨by simp, fun ⟨i, hi⟩ => by simp at hi; subst hi; rfl⟩, ?_, ?_⟩
      · have hd0 : ({ gates := [.const false], output := 0 } : DeMorganAC0 n).depth = 0 := by
          simp [DeMorganAC0.depth, dmDepths, dmGateDepth]
        rw [hd0]; exact Nat.zero_le _
      · simp only [List.length_singleton]
        exact le_trans (by decide : 1 ≤ 6 * 1) (Nat.mul_le_mul_left 6 (le_max_left 1 _))
  · let M : ℕ := 800000 * (A + k + 10) + 100
    obtain ⟨N₁, hN₁⟩ := h_omega M
    let eps : ℝ := 1 / (800000 * ((A + k + 10 : ℕ) : ℝ) + 100)
    have heps : 0 < eps := by positivity
    obtain ⟨N₂, hN₂⟩ := h_littleo eps heps
    refine ⟨max 256 (max N₁ N₂), fun n hn Φ hdep hev => ?_⟩
    have hn256 : 256 ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hdM : M ≤ d n := hN₁ n hn1
    have hd1 : 1 ≤ d n := by omega
    have hd_pos : (0 : ℝ) < (d n : ℝ) := by exact_mod_cast hd1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog5 : 5 < Real.log (n : ℝ) := real_log_gt_five_of_ge_256 hn256
    have hd_eps : (d n : ℝ) ≤ eps * Real.log (n : ℝ) := hN₂ n hn2
    let x : ℝ := Real.log (n : ℝ) / (d n : ℝ)
    have hx_ge : (800000 * ((A + k + 10 : ℕ) : ℝ) + 100) ≤ x := by
      dsimp only [x]
      rw [le_div_iff₀ hd_pos]
      have h1 := mul_le_mul_of_nonneg_left hd_eps (by positivity : (0 : ℝ) ≤ 800000 * ((A + k + 10 : ℕ) : ℝ) + 100)
      calc (800000 * ((A + k + 10 : ℕ) : ℝ) + 100) * (d n : ℝ)
          ≤ (800000 * ((A + k + 10 : ℕ) : ℝ) + 100) * (eps * Real.log (n : ℝ)) := h1
        _ = Real.log (n : ℝ) := by dsimp only [eps]; field_simp
    have hquad : 1 + x + x ^ 2 / 4 ≤ (n : ℝ) ^ ((1 : ℝ) / (d n : ℝ)) := by
      have h1 : 1 + x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
      have h2 : (1 + x / 2) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) h1 2
      have hexp_eq : (Real.exp (x / 2)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / (d n : ℝ)) := by
        rw [← Real.exp_nat_mul]
        have hmul : ((2 : ℕ) : ℝ) * (x / 2) = x := by norm_num; ring
        rw [hmul, Real.rpow_def_of_pos hn_pos]
        congr 1; dsimp only [x]; ring
      rw [hexp_eq] at h2
      linarith
    have hfl_ge : 4 ≤ Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (d n : ℝ))) := by
      apply Nat.le_floor
      have hx100 : (100 : ℝ) ≤ x := by linarith
      nlinarith
    have hlog2_ge : 4 ≤ Nat.log 2 n := by
      have h1 : Real.log (n : ℝ) - 1 ≤ (Nat.log 2 n : ℝ) := (nat_log2_bounds (by omega)).1
      have : (4 : ℝ) ≤ (Nat.log 2 n : ℝ) := by linarith
      exact_mod_cast this
    have hb2 : 2 ≤ cor11Block n (d n) := by
      exact le_trans (by decide : 2 ≤ 4) (le_min hlog2_ge hfl_ge)
    have hfin := (ross15_corollary11_finite_separation hd1 hb2).2.2.2.2 Φ hdep hev
    have hbm1_lb : (200000 : ℝ) * ((A + k + 10 : ℕ) : ℝ) * Real.log (n : ℝ) ≤
        (d n : ℝ) * ((cor11Block n (d n) : ℝ) - 1) := by
      by_cases hbranch : cor11Block n (d n) = Nat.log 2 n
      · rw [hbranch]
        have h1 : Real.log (n : ℝ) - 1 ≤ (Nat.log 2 n : ℝ) := (nat_log2_bounds (by omega)).1
        have h2 : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ (Nat.log 2 n : ℝ) - 1 := by linarith
        have hM_real : (800000 * ((A + k + 10 : ℕ) : ℝ) + 100) ≤ (d n : ℝ) := by
          exact_mod_cast hdM
        calc (200000 : ℝ) * ((A + k + 10 : ℕ) : ℝ) * Real.log (n : ℝ)
            ≤ ((d n : ℝ) / 2) * ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by nlinarith
          _ ≤ (d n : ℝ) * ((Nat.log 2 n : ℝ) - 1) := by nlinarith
      · have hb_fl : cor11Block n (d n) = Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (d n : ℝ))) := by
          unfold cor11Block at hbranch ⊢
          rcases min_cases (Nat.log 2 n) (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (d n : ℝ)))) with h1 | h2
          · exact absurd h1.1 hbranch
          · exact h2.1
        rw [hb_fl]
        have hlt_fl : (n : ℝ) ^ ((1 : ℝ) / (d n : ℝ)) - 1 <
            (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (d n : ℝ))) : ℝ) :=
          sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
        have hx100 : (100 : ℝ) ≤ x := by linarith
        have hsub : x ^ 2 / 4 ≤ (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (d n : ℝ))) : ℝ) - 1 := by
          linarith
        have hdx : (d n : ℝ) * x = Real.log (n : ℝ) := by
          dsimp only [x]; field_simp [hd_pos.ne']
        calc (200000 : ℝ) * ((A + k + 10 : ℕ) : ℝ) * Real.log (n : ℝ)
            ≤ (x / 4) * Real.log (n : ℝ) := by
              exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          _ = (d n : ℝ) * (x ^ 2 / 4) := by rw [← hdx]; ring
          _ ≤ (d n : ℝ) * ((Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (d n : ℝ))) : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left hsub hd_pos.le
    have hexp_ge : ((A * n ^ k : ℕ) : ℝ) <
        Real.exp ((1 / 200000 : ℝ) * (d n : ℝ) * ((cor11Block n (d n) : ℝ) - 1)) := by
      have harg : ((A + k + 10 : ℕ) : ℝ) * Real.log (n : ℝ) ≤
          (1 / 200000 : ℝ) * (d n : ℝ) * ((cor11Block n (d n) : ℝ) - 1) := by linarith
      have hpow_n : ((A * n ^ k : ℕ) : ℝ) < (n : ℝ) ^ (A + k + 10) := by
        have h2pow : ∀ t : ℕ, t < 2 ^ (t + 1) := by
          intro t
          induction t with
          | zero => decide
          | succ m ih =>
              have h1m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
              rw [pow_succ (2 : ℕ) (m + 1), pow_succ (2 : ℕ) m]
              rw [pow_succ (2 : ℕ) m] at ih
              omega
        have h2A : (A : ℝ) < (2 : ℝ) ^ (A + 1) := by exact_mod_cast h2pow A
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        have hA_lt : (A : ℝ) < (n : ℝ) ^ (A + 10) := by
          calc (A : ℝ) < (2 : ℝ) ^ (A + 1) := h2A
            _ ≤ (2 : ℝ) ^ (A + 10) := pow_le_pow_right₀ (by norm_num) (by omega)
            _ ≤ (n : ℝ) ^ (A + 10) := pow_le_pow_left₀ (by norm_num) hn2 _
        have hnk : 0 < (n : ℝ) ^ k := by positivity
        calc ((A * n ^ k : ℕ) : ℝ) = (A : ℝ) * (n : ℝ) ^ k := by push_cast; rfl
          _ < (n : ℝ) ^ (A + 10) * (n : ℝ) ^ k := mul_lt_mul_of_pos_right hA_lt hnk
          _ = (n : ℝ) ^ (A + k + 10) := by rw [← pow_add]; congr 1; omega
      have hpow_exp : (n : ℝ) ^ (A + k + 10) =
          Real.exp (((A + k + 10 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos]; congr 1; ring
      calc ((A * n ^ k : ℕ) : ℝ) < (n : ℝ) ^ (A + k + 10) := hpow_n
        _ = Real.exp (((A + k + 10 : ℕ) : ℝ) * Real.log (n : ℝ)) := hpow_exp
        _ ≤ Real.exp ((1 / 200000 : ℝ) * (d n : ℝ) * ((cor11Block n (d n) : ℝ) - 1)) :=
            Real.exp_le_exp.mpr harg
    exact_mod_cast hexp_ge.trans_le hfin

/-- **Corollary 11 (`d ≤ (1/2) log n / log log n` Optimal `n^{Ω(d)}` Separation, Rossman 2015):**
For every `n ≥ 256` and `1 ≤ d ≤ (1/2) log n / log log n`, `cor11Circuit n d` is a well-formed
depth-`≤ d + 1` circuit of size `≤ 6 * n ^ 2` whose `UBFormula` size lower bound reaches
`n ^ ((1 / 400000) * d)`. -/
theorem ross15_corollary11_strong_loglog_separation {n d : ℕ} (hn : 256 ≤ n) (hd : 1 ≤ d)
    (hd_log : (d : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) :
    (cor11Circuit n d).WellFormed ∧
    (cor11Circuit n d).depth ≤ d + 1 ∧
    (cor11Circuit n d).gates.length ≤ 6 * n ^ 2 ∧
    ∀ Φ : UBFormula n, Φ.depth ≤ d + 1 → Φ.eval = (cor11Circuit n d).eval →
      (n : ℝ) ^ ((1 / 400000 : ℝ) * (d : ℝ)) ≤ (Φ.size : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog5 : 5 < Real.log (n : ℝ) := real_log_gt_five_of_ge_256 hn
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith)
  have hdiv_ge : 2 * Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) / (d : ℝ) := by
    have h1 : (d : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
      calc (d : ℝ) * Real.log (Real.log (n : ℝ))
          ≤ ((1 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) *
              Real.log (Real.log (n : ℝ)) := mul_le_mul_of_nonneg_right hd_log hll_pos.le
        _ = (1 / 2 : ℝ) * Real.log (n : ℝ) := by field_simp [hll_pos.ne']
    rw [le_div_iff₀ hd_pos]; linarith
  have hrpow_sq : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    calc (Real.log (n : ℝ)) ^ 2
        = Real.exp (2 * Real.log (Real.log (n : ℝ))) := by
          rw [mul_comm 2 (Real.log (Real.log (n : ℝ))), Real.exp_mul,
            Real.exp_log (by linarith), Real.rpow_two]
      _ ≤ Real.exp (Real.log (n : ℝ) / (d : ℝ)) := Real.exp_le_exp.mpr hdiv_ge
      _ = (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
          rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  have hlog2_bd := nat_log2_bounds (by omega : 1 ≤ n)
  have hlog2_le_fl : Nat.log 2 n ≤ Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) := by
    apply Nat.le_floor
    have hsq : 2 * Real.log (n : ℝ) + 1 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    linarith [hlog2_bd.2]
  have hb_eq : cor11Block n d = Nat.log 2 n := min_eq_left hlog2_le_fl
  have hb2 : 2 ≤ cor11Block n d := by
    rw [hb_eq]
    have : (4 : ℝ) ≤ (Nat.log 2 n : ℝ) := by linarith [hlog2_bd.1]
    exact_mod_cast (le_trans (by norm_num : (2 : ℝ) ≤ 4) this)
  have hfin := ross15_corollary11_finite_separation hd hb2
  refine ⟨hfin.1, hfin.2.1, hfin.2.2.1, fun Φ hdep hev => ?_⟩
  have hlb := hfin.2.2.2.2 Φ hdep hev
  have hbm1 : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ (cor11Block n d : ℝ) - 1 := by
    rw [hb_eq]; linarith [hlog2_bd.1]
  have harg : (1 / 400000 : ℝ) * (d : ℝ) * Real.log (n : ℝ) ≤
      (1 / 200000 : ℝ) * (d : ℝ) * ((cor11Block n d : ℝ) - 1) := by nlinarith
  have hrpow_eq : (n : ℝ) ^ ((1 / 400000 : ℝ) * (d : ℝ)) =
      Real.exp ((1 / 400000 : ℝ) * (d : ℝ) * Real.log (n : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  rw [hrpow_eq]
  exact (Real.exp_le_exp.mpr harg).trans hlb

end PNP.Ross15ParityCorrelationTheorem
