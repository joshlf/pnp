/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Hastad14CircuitCollapseCore

/-!
# Håstad (2014) Optimal `AC⁰` Parity-Correlation Theorem & Matching Tightness Witnesses

This module proves the main theorem of Johan Håstad's paper
*"On the Correlation of Parity and Small-Depth Circuits"* (*SIAM Journal on Computing*
43(1):1–15, January 2014, `doi:10.1137/120897432`), together with its depth-`2` `DNF`/`CNF`
specialization, `AC⁰` circuit size lower-bound corollaries, and asymptotically matching
depth-`d` upper bounds:

1. **Håstad (2014) Main Theorem (`Section 1`):**
   - `hastad14_ac0_parity_correlation_bound`: for EVERY `d ≥ 2`, `S ≥ 2`, `n`, and well-formed
     depth-`d` `AC⁰` DAG `C : AC0Dag n` of size `≤ S`,
     `|corr C.eval parityFn| ≤ (d + 1) · (1 / 2) ^ (n / (768 · (1536 · (Nat.log 2 S + 1)) ^ (d - 1)))`.
   - `hastad14_ac0_parity_correlation_exp_bound`: non-prefactor pure exponential form
     `|corr C.eval parityFn| ≤ (1 / 2) ^ (n / (1536 · (1536 · (Nat.log 2 S + 1)) ^ (d - 1)))`
     for all `n ≥ 1536 · (d + 2) · (1536 · (Nat.log 2 S + 1)) ^ (d - 1)`.
   - `hastad14_ac0_parity_corrSumInt_bound`: exact integer correlation-sum form.
2. **Depth-`2` `DNF`/`CNF` Specialization & `AC⁰` Size Lower Bounds (`Section 2`):**
   - `hastad14_depth2_dnf_parity_corr` and `hastad14_depth2_cnf_parity_corr`: exact depth-`2`
     bound `|corr| ≤ 3 · (1 / 2) ^ (n / (1179648 · (Nat.log 2 (S + 1) + 1)))`.
   - `hastad14_ac0_parity_advantage_size_lb` and `hastad14_ac0_parity_size_lb`: achieving parity
     advantage `≥ 2^{-k}` requires depth-`d` size `S ≥ 2^{Ω((n / (k + d))^{1 / (d - 1)})}`, and
     exact computation requires `S ≥ 2^{Ω(n^{1 / (d - 1)})}`.
3. **Matching Depth-`d` Upper Bounds & Tightness Witnesses (`Section 3`):**
   - `parity_ac0_exact_upper_bound`: explicit depth-`d` (`d ≥ 2`) `AC0Dag n` computing `PARITY_n`
     EXACTLY on any `n ≤ b ^ (d - 1)` with size `≤ 2 · b ^ (d - 2) · 2 ^ b + 1` (by alternating
     DNF/CNF parity blocks and merging adjacent `AND`/`OR` layers).
   - `parity_ac0_matching_correlation_upper_bound` and `parity_ac0_matching_upper_bound`: for any
     `n ≥ 1`, `d ≥ 2`, `b ≥ 2`, partitioning `n` bits into `r = (n + b ^ (d - 1) - 1) / b ^ (d - 1)`
     blocks and merging the top `AND` layer yields a depth-`d` `AC0Dag n` of size
     `≤ 2 · r · b ^ (d - 2) · 2 ^ b + 1` achieving **EXACT correlation**
     `|corr C.eval parityFn| = (1 / 2) ^ (r - 1) = 2^{-Θ(n / (log S)^{d - 1})}`, proving Håstad's
     `1 / (d - 1)` exponent is asymptotically tight!
-/

set_option maxHeartbeats 1600000

namespace PNP.Hastad14OptimalParityCorrelationTheorem

open scoped BigOperators
open PNP.Hastad14CommonDecisionTreeCore
open PNP.Hastad14CircuitCollapseCore

/-! ## Section 1: Håstad (2014) Main Theorem (`1 / (d - 1)` Optimal Parity Correlation Bound) -/

/-- Exact exponent helper for Håstad (2014):
`hastad14Exp n d S := n / (768 * (1536 * (Nat.log 2 S + 1)) ^ (d - 1))`. -/
def hastad14Exp (n d S : Nat) : Nat :=
  n / (768 * (1536 * (Nat.log 2 S + 1)) ^ (d - 1))

/-- If `f` collapses under restriction `ρ` to a Boolean decision tree of depth `< stars ρ`, then
`f|_ρ` has exact zero correlation with `PARITY_n|_ρ`. -/
theorem corr_zero_of_hasDTDepth_lt_stars {n t : Nat} {f : (Fin n → Bool) → Bool} {ρ : Restr n}
    (hdt : HasDTDepth f ρ t) (hstars : t < stars ρ) :
    corr (fun x => f (applyRestr ρ x)) (fun x => parityFn (applyRestr ρ x)) = 0 := by
  rcases hdt with ⟨T, hTdep, hTev⟩
  rcases parityOn_applyRestr (Finset.univ : Finset (Fin n)) ρ with ⟨c, hc⟩
  have hfun_f : (fun x => f (applyRestr ρ x)) = T.eval := by
    funext x; exact (hTev x).symm
  have hfun_p : (fun x => parityFn (applyRestr ρ x)) =
      (fun x => xor c (parityOn (liveVars ρ) x)) := by
    funext x; exact hc x
  have habs :
      |corr (fun x => f (applyRestr ρ x)) (fun x => parityFn (applyRestr ρ x))| = 0 := by
    rw [hfun_f, hfun_p, abs_corr_xor_const]
    have hz := dt_parityOn_corr_zero (liveVars ρ) T (lt_of_le_of_lt hTdep hstars)
    rw [hz, abs_zero]
  exact abs_eq_zero.mp habs

/-- **Håstad (2014) Main Theorem (`hastad14_ac0_parity_correlation_bound`)**:
For every `d ≥ 2`, `S ≥ 2`, `n : Nat`, and every well-formed depth-`d` `AC⁰` DAG `C : AC0Dag n`
of size `C.size ≤ S`:
`|corr C.eval parityFn| ≤ (d + 1) * (1 / 2) ^ (n / (768 * (1536 * (Nat.log 2 S + 1)) ^ (d - 1)))`. -/
theorem hastad14_ac0_parity_correlation_bound {n d S : Nat} (hd : 2 ≤ d) (_hS_ge : 2 ≤ S)
    (C : AC0Dag n) (hwf : C.WellFormed) (hS : C.size ≤ S) (hdep : C.depth ≤ d) :
    |corr C.eval parityFn| ≤ ((d + 1 : Nat) : ℚ) * (1 / 2 : ℚ) ^ hastad14Exp n d S := by
  classical
  let s : Nat := Nat.log 2 S + 1
  let q : Nat := 192 * (192 * s) ^ (d - 1)
  let p : ℚ := 1 / (q : ℚ)
  let t : Nat := n / (4 * q)
  have hs_pos : 1 ≤ s := Nat.succ_pos _
  have hq_pos : 1 ≤ q := by
    dsimp only [q]
    have h1 : 1 ≤ (192 * s) ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    have hq_q : (0 : ℚ) < q := Nat.cast_pos.mpr (by omega)
    rw [div_le_one hq_q]
    exact_mod_cast hq_pos
  have hp_eq : p = 1 / (192 * (192 * (s : ℚ)) ^ (d - 1)) := by
    dsimp only [p, q]
    push_cast
    rfl
  have hexp_eq : t / 8 ^ (d - 1) = hastad14Exp n d S := by
    dsimp only [t, q, hastad14Exp, s]
    rw [Nat.div_div_eq_div_mul]
    congr 1
    calc
      4 * (192 * (192 * (Nat.log 2 S + 1)) ^ (d - 1)) * 8 ^ (d - 1)
          = 768 * ((192 * (Nat.log 2 S + 1)) ^ (d - 1) * 8 ^ (d - 1)) := by ring
      _ = 768 * ((192 * (Nat.log 2 S + 1)) * 8) ^ (d - 1) := by rw [← Nat.mul_pow]
      _ = 768 * (1536 * (Nat.log 2 S + 1)) ^ (d - 1) := by
            have h1536 : (192 * (Nat.log 2 S + 1)) * 8 = 1536 * (Nat.log 2 S + 1) := by ring
            rw [h1536]
  have hbad_stars : restrProb p (fun ρ : Restr n => stars ρ ≤ t) ≤ (1 / 2 : ℚ) ^ t := by
    apply binomial_stars_lower_tail hq_pos
    have hmul : 4 * t * q = t * (4 * q) := by ring
    rw [hmul]
    exact Nat.div_mul_le_self n (4 * q)
  have hbad_dt :
      @restrProb n p (fun ρ => ¬ HasDTDepth C.eval ρ t) (fun _ => Classical.propDecidable _) ≤
        (d : ℚ) * (1 / 2 : ℚ) ^ (t / 8 ^ (d - 1)) := by
    rw [hp_eq]
    exact hastad14_depth_d_collapse hd C hwf hS hdep
  have hstars_le_exp : (1 / 2 : ℚ) ^ t ≤ (1 / 2 : ℚ) ^ hastad14Exp n d S := by
    rw [← hexp_eq]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_self t (8 ^ (d - 1)))
  -- Combine via Law of Total Expectation over `R_p`
  have htri : |corr C.eval parityFn| ≤
      restrProb p (fun ρ : Restr n => stars ρ ≤ t) +
      @restrProb n p (fun ρ => ¬ HasDTDepth C.eval ρ t) (fun _ => Classical.propDecidable _) := by
    rw [corr_eq_sum_restrWeight p C.eval parityFn]
    have h1 := Finset.abs_sum_le_sum_abs
      (fun ρ : Restr n => restrWeight p ρ *
        corr (fun x => C.eval (applyRestr ρ x)) (fun x => parityFn (applyRestr ρ x)))
      Finset.univ
    have h2 :
        ∑ ρ : Restr n,
          |restrWeight p ρ *
            corr (fun x => C.eval (applyRestr ρ x)) (fun x => parityFn (applyRestr ρ x))| ≤
        restrProb p (fun ρ : Restr n => stars ρ ≤ t) +
        @restrProb n p (fun ρ => ¬ HasDTDepth C.eval ρ t) (fun _ => Classical.propDecidable _) := by
      unfold restrProb
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro ρ _
      have hw := restrWeight_nonneg hp0 hp1 ρ
      rw [abs_mul, abs_of_nonneg hw]
      by_cases hst : stars ρ ≤ t
      · simp only [hst, ↓reduceIte]
        have hle1 := abs_corr_le_one (fun x => C.eval (applyRestr ρ x))
          (fun x => parityFn (applyRestr ρ x))
        have hnn2 : 0 ≤ @ite ℚ (¬ HasDTDepth C.eval ρ t) (Classical.propDecidable _)
            (restrWeight p ρ) 0 := by
          by_cases h : ¬ HasDTDepth C.eval ρ t <;> simp [h, hw]
        nlinarith
      · by_cases hdt : HasDTDepth C.eval ρ t
        · have hz := corr_zero_of_hasDTDepth_lt_stars hdt (by omega)
          rw [hz, abs_zero, mul_zero]
          have hnn1 : 0 ≤ if stars ρ ≤ t then restrWeight p ρ else 0 := by
            simp [hst]
          have hnn2 : 0 ≤ @ite ℚ (¬ HasDTDepth C.eval ρ t) (Classical.propDecidable _)
              (restrWeight p ρ) 0 := by
            by_cases h : ¬ HasDTDepth C.eval ρ t <;> simp [h, hw]
          linarith
        · have hnot : ¬ HasDTDepth C.eval ρ t := hdt
          have hite2 : @ite ℚ (¬ HasDTDepth C.eval ρ t) (Classical.propDecidable _)
              (restrWeight p ρ) 0 = restrWeight p ρ := by simp [hnot]
          simp only [hst, ↓reduceIte, zero_add]
          rw [hite2]
          have hle1 := abs_corr_le_one (fun x => C.eval (applyRestr ρ x))
            (fun x => parityFn (applyRestr ρ x))
          nlinarith
    exact le_trans h1 h2
  rw [hexp_eq] at hbad_dt
  have hsum : (1 / 2 : ℚ) ^ hastad14Exp n d S + (d : ℚ) * (1 / 2 : ℚ) ^ hastad14Exp n d S =
      ((d + 1 : Nat) : ℚ) * (1 / 2 : ℚ) ^ hastad14Exp n d S := by
    push_cast; ring
  linarith

/-- Helper: `d + 1 ≤ 2 ^ (d + 1)` for every natural number `d`. -/
private theorem succ_le_two_pow_succ (d : Nat) : d + 1 ≤ 2 ^ (d + 1) := by
  induction d with
  | zero => decide
  | succ m ih =>
      rw [Nat.pow_succ]
      omega

/-- **Håstad (2014) Non-Prefactor Pure Exponential Correlation Bound
(`hastad14_ac0_parity_correlation_exp_bound`)**:
For all `d ≥ 2`, `S ≥ 2`, and `n ≥ 1536 * (d + 1) * (1536 * (Nat.log 2 S + 1)) ^ (d - 1)`:
`|corr C.eval parityFn| ≤ (1 / 2) ^ (n / (1536 * (1536 * (Nat.log 2 S + 1)) ^ (d - 1)))`. -/
theorem hastad14_ac0_parity_correlation_exp_bound {n d S : Nat} (hd : 2 ≤ d) (hS_ge : 2 ≤ S)
    (hn : 1536 * (d + 1) * (1536 * (Nat.log 2 S + 1)) ^ (d - 1) ≤ n)
    (C : AC0Dag n) (hwf : C.WellFormed) (hS : C.size ≤ S) (hdep : C.depth ≤ d) :
    |corr C.eval parityFn| ≤
      (1 / 2 : ℚ) ^ (n / (1536 * (1536 * (Nat.log 2 S + 1)) ^ (d - 1))) := by
  have hmain := hastad14_ac0_parity_correlation_bound hd hS_ge C hwf hS hdep
  let D : Nat := 768 * (1536 * (Nat.log 2 S + 1)) ^ (d - 1)
  have hD_pos : 0 < D := by
    dsimp only [D]
    have h1 : 1 ≤ (1536 * (Nat.log 2 S + 1)) ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  let K : Nat := hastad14Exp n d S
  have hK_half : n / (1536 * (1536 * (Nat.log 2 S + 1)) ^ (d - 1)) = K / 2 := by
    dsimp only [K, hastad14Exp]
    rw [show 1536 * (1536 * (Nat.log 2 S + 1)) ^ (d - 1) =
        (768 * (1536 * (Nat.log 2 S + 1)) ^ (d - 1)) * 2 by ring]
    rw [← Nat.div_div_eq_div_mul]
  have hK_ge : 2 * (d + 1) ≤ K := by
    dsimp only [K, hastad14Exp]
    rw [Nat.le_div_iff_mul_le hD_pos]
    calc
      2 * (d + 1) * (768 * (1536 * (Nat.log 2 S + 1)) ^ (d - 1))
          = 1536 * (d + 1) * (1536 * (Nat.log 2 S + 1)) ^ (d - 1) := by ring
      _ ≤ n := hn
  have hd_le_pow : ((d + 1 : Nat) : ℚ) ≤ (2 : ℚ) ^ (d + 1) := by
    exact_mod_cast succ_le_two_pow_succ d
  have hK_split : (d + 1) + K / 2 ≤ K := by omega
  have hpow_le : (1 / 2 : ℚ) ^ K ≤ (1 / 2 : ℚ) ^ ((d + 1) + K / 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hK_split
  have hcancel : (2 : ℚ) ^ (d + 1) * (1 / 2 : ℚ) ^ ((d + 1) + K / 2) = (1 / 2 : ℚ) ^ (K / 2) := by
    rw [pow_add (1 / 2 : ℚ) (d + 1) (K / 2), ← mul_assoc, ← mul_pow]; norm_num
  rw [hK_half]
  calc
    |corr C.eval parityFn| ≤ ((d + 1 : Nat) : ℚ) * (1 / 2 : ℚ) ^ K := hmain
    _ ≤ (2 : ℚ) ^ (d + 1) * (1 / 2 : ℚ) ^ K :=
          mul_le_mul_of_nonneg_right hd_le_pow (pow_nonneg (by norm_num) _)
    _ ≤ (2 : ℚ) ^ (d + 1) * (1 / 2 : ℚ) ^ ((d + 1) + K / 2) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = (1 / 2 : ℚ) ^ (K / 2) := hcancel

/-- Integer correlation-sum version of Håstad (2014):
`|(corrSumInt C.eval parityFn : ℚ)| ≤ (d + 1) * 2 ^ n * (1 / 2) ^ hastad14Exp n d S`. -/
theorem hastad14_ac0_parity_corrSumInt_bound {n d S : Nat} (hd : 2 ≤ d) (hS_ge : 2 ≤ S)
    (C : AC0Dag n) (hwf : C.WellFormed) (hS : C.size ≤ S) (hdep : C.depth ≤ d) :
    |(corrSumInt C.eval parityFn : ℚ)| ≤
      ((d + 1 : Nat) : ℚ) * (2 : ℚ) ^ n * (1 / 2 : ℚ) ^ hastad14Exp n d S := by
  have h := hastad14_ac0_parity_correlation_bound hd hS_ge C hwf hS hdep
  rw [corr_eq_corrSumInt, abs_div, abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ n),
    div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ n)] at h
  linarith

/-! ## Section 2: Depth-`2` `DNF`/`CNF` Specialization & `AC⁰` Size Lower Bound Corollaries -/

/-- Converts a DNF `F` into an explicit depth-`≤ 2` `AC0Dag n` of size `F.length + 1`. -/
def dnfToAC0Dag {n : Nat} (F : DNF n) : AC0Dag n :=
  let termGates : List (DagGate n) := F.map (fun t => ⟨.and, t.map Wire.lit⟩)
  let topGate : DagGate n := ⟨.or, (List.range F.length).map Wire.gate⟩
  { gates := termGates ++ [topGate]
    output := Wire.gate F.length }

private theorem dag_foldl_depth_all_one {n : Nat} :
    ∀ (gs : List (DagGate n)) (ds : List Nat),
      (∀ g ∈ gs, ∀ w ∈ g.inputs, ∀ idx, w ≠ .gate idx) →
      gs.foldl (fun a g => a ++ [g.depth a]) ds = ds ++ List.replicate gs.length 1
  | [], ds, _ => by simp
  | g :: gs, ds, h => by
      simp only [List.foldl_cons, List.length_cons, List.replicate_succ]
      have hg1 : g.depth ds = 1 := by
        have hzero : g.inputs.foldl (fun acc w => max acc (w.depth ds)) 0 = 0 := by
          have haux : ∀ (ws : List (Wire n)), (∀ w ∈ ws, ∀ idx, w ≠ .gate idx) →
              ws.foldl (fun acc w => max acc (w.depth ds)) 0 = 0 := by
            intro ws
            induction ws with
            | nil => intro _; rfl
            | cons w ws' ihw =>
                intro hws
                have hw0 : w.depth ds = 0 := by
                  cases w with
                  | const _ | lit _ => rfl
                  | gate idx => exact absurd rfl (hws (.gate idx) List.mem_cons_self idx)
                simp only [List.foldl_cons, hw0, Nat.max_self]
                exact ihw (fun w' hw' => hws w' (List.mem_cons_of_mem _ hw'))
          exact haux g.inputs (h g List.mem_cons_self)
        simp [DagGate.depth, hzero]
      rw [hg1, dag_foldl_depth_all_one gs (ds ++ [1])
        (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
      simp [List.append_assoc]

private theorem dag_evalGates_terms {n : Nat} (x : Fin n → Bool) :
    ∀ (F : DNF n) (vals : List Bool),
      AC0Dag.evalGates x (F.map (fun t => DagGate.mk .and (t.map Wire.lit))) vals =
      vals ++ F.map (fun t => Term.eval t x)
  | [], vals => by simp [AC0Dag.evalGates]
  | t :: ts, vals => by
      simp only [List.map_cons, AC0Dag.evalGates, List.foldl_cons]
      have hte : (DagGate.mk .and (t.map Wire.lit)).eval x vals = Term.eval t x := by
        simp [DagGate.eval, Term.eval, List.all_map, Wire.eval, Function.comp_def]
      rw [hte]
      have ih := dag_evalGates_terms x ts (vals ++ [Term.eval t x])
      simp only [AC0Dag.evalGates] at ih
      rw [ih, List.append_assoc, List.singleton_append]

private theorem dag_evalGates_clauses {n : Nat} (x : Fin n → Bool) :
    ∀ (F : CNF n) (vals : List Bool),
      AC0Dag.evalGates x (F.map (fun c => DagGate.mk .or (c.map Wire.lit))) vals =
      vals ++ F.map (fun c => Clause.eval c x)
  | [], vals => by simp [AC0Dag.evalGates]
  | c :: cs, vals => by
      simp only [List.map_cons, AC0Dag.evalGates, List.foldl_cons]
      have hce : (DagGate.mk .or (c.map Wire.lit)).eval x vals = Clause.eval c x := by
        simp [DagGate.eval, Clause.eval, List.any_map, Wire.eval, Function.comp_def]
      rw [hce]
      have ih := dag_evalGates_clauses x cs (vals ++ [Clause.eval c x])
      simp only [AC0Dag.evalGates] at ih
      rw [ih, List.append_assoc, List.singleton_append]

/-- `dnfToAC0Dag F` is well-formed, has size `F.length + 1`, depth `≤ 2`, and computes `F.eval`. -/
theorem dnfToAC0Dag_spec {n : Nat} (F : DNF n) :
    (dnfToAC0Dag F).WellFormed ∧
    (dnfToAC0Dag F).size = F.length + 1 ∧
    (dnfToAC0Dag F).depth ≤ 2 ∧
    ∀ x, (dnfToAC0Dag F).eval x = DNF.eval F x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [dnfToAC0Dag, Wire.valid], fun i w hw => ?_⟩
    have hi_lt : i.val < F.length + 1 := by simpa [dnfToAC0Dag] using i.isLt
    by_cases hilt : i.val < F.length
    · simp only [dnfToAC0Dag] at hw
      rw [List.getElem_append_left (by simp [hilt]), List.getElem_map] at hw
      rcases List.mem_map.mp hw with ⟨l, _, rfl⟩
      rfl
    · have hieq : i.val = F.length := by omega
      simp only [dnfToAC0Dag] at hw
      rw [List.getElem_append_right (by simp; omega)] at hw
      simp only [List.length_map, hieq, Nat.sub_self, List.getElem_cons_zero] at hw
      rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
      simp only [List.mem_range] at hj
      simp [Wire.valid, hieq, hj]
  · simp [AC0Dag.size, dnfToAC0Dag]
  · unfold AC0Dag.depth AC0Dag.depths dnfToAC0Dag
    dsimp only
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hrep := dag_foldl_depth_all_one (F.map (fun t => DagGate.mk .and (t.map Wire.lit))) []
      (fun g hg w hw idx heq => by
        rcases List.mem_map.mp hg with ⟨t, _, rfl⟩
        rcases List.mem_map.mp hw with ⟨l, _, hlw⟩
        rw [heq] at hlw; cases hlw)
    rw [hrep, List.nil_append, List.length_map]
    have htop_le : (DagGate.mk .or ((List.range F.length).map (@Wire.gate n))).depth
        (List.replicate F.length 1) ≤ 2 := by
      have haux : ∀ (ws : List (Wire n)) (init : Nat), init ≤ 1 →
          (∀ w ∈ ws, w.depth (List.replicate F.length 1) ≤ 1) →
          ws.foldl (fun acc w => max acc (w.depth (List.replicate F.length 1))) init ≤ 1 := by
        intro ws
        induction ws with
        | nil => intro init hi _; exact hi
        | cons w ws ih =>
            intro init hi hall
            simp only [List.foldl_cons]
            exact ih _ (max_le hi (hall w List.mem_cons_self))
              (fun w' hw' => hall w' (List.mem_cons_of_mem _ hw'))
      have hm := haux ((List.range F.length).map Wire.gate) 0 (Nat.zero_le 1) (fun w hw => by
        rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
        simp only [List.mem_range] at hj
        simp [Wire.depth, List.getD_eq_getElem?_getD, hj])
      simp only [DagGate.depth]; omega
    have hfold_le : ∀ (l : List Nat) (init : Nat), init ≤ 2 → (∀ a ∈ l, a ≤ 2) →
        l.foldl max init ≤ 2 := by
      intro l
      induction l with
      | nil => intro init hi _; exact hi
      | cons a ls ih =>
          intro init hi hall
          simp only [List.foldl_cons]
          exact ih _ (max_le hi (hall a List.mem_cons_self))
            (fun b hb => hall b (List.mem_cons_of_mem _ hb))
    apply hfold_le _ 0 (Nat.zero_le 2)
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · have := List.eq_of_mem_replicate h1; omega
    · simp only [List.mem_singleton] at h2; subst h2; exact htop_le
  · intro x
    unfold AC0Dag.eval AC0Dag.evalGates dnfToAC0Dag
    dsimp only
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hts := dag_evalGates_terms x F []
    simp only [AC0Dag.evalGates, List.nil_append] at hts
    rw [hts]
    simp only [Wire.eval, List.getD_eq_getElem?_getD]
    have hlen : (F.map (fun t => Term.eval t x)).length = F.length := List.length_map _
    rw [List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
    simp only [DagGate.eval, List.any_map, DNF.eval]
    have hrange : ∀ (l : List Bool),
        (List.range l.length).any (fun i => l.getD i false) = l.any id := by
      intro l
      induction l with
      | nil => rfl
      | cons b bs ih =>
          rw [List.length_cons, List.range_succ_eq_map, List.any_cons, List.any_map]
          have htail : (List.range bs.length).any (fun i => (b :: bs).getD (i + 1) false) =
              (List.range bs.length).any (fun i => bs.getD i false) := by rfl
          change (b || (List.range bs.length).any (fun i => (b :: bs).getD (i + 1) false)) =
            (b || bs.any id)
          rw [htail, ih]
    have hstep := hrange (F.map (fun t => Term.eval t x))
    rw [List.length_map] at hstep
    simpa [Function.comp_def, Wire.eval, List.any_map] using hstep

/-- Converts a CNF `F` into an explicit depth-`≤ 2` `AC0Dag n` of size `F.length + 1`. -/
def cnfToAC0Dag {n : Nat} (F : CNF n) : AC0Dag n :=
  let clauseGates : List (DagGate n) := F.map (fun c => ⟨.or, c.map Wire.lit⟩)
  let topGate : DagGate n := ⟨.and, (List.range F.length).map Wire.gate⟩
  { gates := clauseGates ++ [topGate]
    output := Wire.gate F.length }

/-- `cnfToAC0Dag F` is well-formed, has size `F.length + 1`, depth `≤ 2`, and computes `F.eval`. -/
theorem cnfToAC0Dag_spec {n : Nat} (F : CNF n) :
    (cnfToAC0Dag F).WellFormed ∧
    (cnfToAC0Dag F).size = F.length + 1 ∧
    (cnfToAC0Dag F).depth ≤ 2 ∧
    ∀ x, (cnfToAC0Dag F).eval x = CNF.eval F x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [cnfToAC0Dag, Wire.valid], fun i w hw => ?_⟩
    have hi_lt : i.val < F.length + 1 := by simpa [cnfToAC0Dag] using i.isLt
    by_cases hilt : i.val < F.length
    · simp only [cnfToAC0Dag] at hw
      rw [List.getElem_append_left (by simp [hilt]), List.getElem_map] at hw
      rcases List.mem_map.mp hw with ⟨l, _, rfl⟩
      rfl
    · have hieq : i.val = F.length := by omega
      simp only [cnfToAC0Dag] at hw
      rw [List.getElem_append_right (by simp; omega)] at hw
      simp only [List.length_map, hieq, Nat.sub_self, List.getElem_cons_zero] at hw
      rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
      simp only [List.mem_range] at hj
      simp [Wire.valid, hieq, hj]
  · simp [AC0Dag.size, cnfToAC0Dag]
  · unfold AC0Dag.depth AC0Dag.depths cnfToAC0Dag
    dsimp only
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hrep := dag_foldl_depth_all_one (F.map (fun c => DagGate.mk .or (c.map Wire.lit))) []
      (fun g hg w hw idx heq => by
        rcases List.mem_map.mp hg with ⟨c, _, rfl⟩
        rcases List.mem_map.mp hw with ⟨l, _, hlw⟩
        rw [heq] at hlw; cases hlw)
    rw [hrep, List.nil_append, List.length_map]
    have htop_le : (DagGate.mk .and ((List.range F.length).map (@Wire.gate n))).depth
        (List.replicate F.length 1) ≤ 2 := by
      have haux : ∀ (ws : List (Wire n)) (init : Nat), init ≤ 1 →
          (∀ w ∈ ws, w.depth (List.replicate F.length 1) ≤ 1) →
          ws.foldl (fun acc w => max acc (w.depth (List.replicate F.length 1))) init ≤ 1 := by
        intro ws
        induction ws with
        | nil => intro init hi _; exact hi
        | cons w ws ih =>
            intro init hi hall
            simp only [List.foldl_cons]
            exact ih _ (max_le hi (hall w List.mem_cons_self))
              (fun w' hw' => hall w' (List.mem_cons_of_mem _ hw'))
      have hm := haux ((List.range F.length).map Wire.gate) 0 (Nat.zero_le 1) (fun w hw => by
        rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
        simp only [List.mem_range] at hj
        simp [Wire.depth, List.getD_eq_getElem?_getD, hj])
      simp only [DagGate.depth]; omega
    have hfold_le : ∀ (l : List Nat) (init : Nat), init ≤ 2 → (∀ a ∈ l, a ≤ 2) →
        l.foldl max init ≤ 2 := by
      intro l
      induction l with
      | nil => intro init hi _; exact hi
      | cons a ls ih =>
          intro init hi hall
          simp only [List.foldl_cons]
          exact ih _ (max_le hi (hall a List.mem_cons_self))
            (fun b hb => hall b (List.mem_cons_of_mem _ hb))
    apply hfold_le _ 0 (Nat.zero_le 2)
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · have := List.eq_of_mem_replicate h1; omega
    · simp only [List.mem_singleton] at h2; subst h2; exact htop_le
  · intro x
    unfold AC0Dag.eval AC0Dag.evalGates cnfToAC0Dag
    dsimp only
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hcs := dag_evalGates_clauses x F []
    simp only [AC0Dag.evalGates, List.nil_append] at hcs
    rw [hcs]
    simp only [Wire.eval, List.getD_eq_getElem?_getD]
    have hlen : (F.map (fun c => Clause.eval c x)).length = F.length := List.length_map _
    rw [List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
    simp only [DagGate.eval, List.all_map, CNF.eval]
    have hrange : ∀ (l : List Bool),
        (List.range l.length).all (fun i => l.getD i false) = l.all id := by
      intro l
      induction l with
      | nil => rfl
      | cons b bs ih =>
          rw [List.length_cons, List.range_succ_eq_map, List.all_cons, List.all_map]
          have htail : (List.range bs.length).all (fun i => (b :: bs).getD (i + 1) false) =
              (List.range bs.length).all (fun i => bs.getD i false) := by rfl
          change (b && (List.range bs.length).all (fun i => (b :: bs).getD (i + 1) false)) =
            (b && bs.all id)
          rw [htail, ih]
    have hstep := hrange (F.map (fun c => Clause.eval c x))
    rw [List.length_map] at hstep
    simpa [Function.comp_def, Wire.eval, List.all_map] using hstep

/-- **Depth-`2` Exact DNF Parity Correlation Specialization (`hastad14_depth2_dnf_parity_corr`)**:
Any DNF `F` with at most `S` terms (`S ≥ 1`) satisfies
`|corr F.eval parityFn| ≤ 3 * (1 / 2) ^ (n / (1179648 * (Nat.log 2 (S + 1) + 1)))`. -/
theorem hastad14_depth2_dnf_parity_corr {n S : Nat} (hS_ge : 1 ≤ S) (F : DNF n)
    (hF : F.length ≤ S) :
    |corr (DNF.eval F) parityFn| ≤
      3 * (1 / 2 : ℚ) ^ (n / (1179648 * (Nat.log 2 (S + 1) + 1))) := by
  have hspec := dnfToAC0Dag_spec F
  have hmain := hastad14_ac0_parity_correlation_bound (d := 2) (S := S + 1)
    (le_refl 2) (by omega) (dnfToAC0Dag F) hspec.1 (by omega) hspec.2.2.1
  have hev : (dnfToAC0Dag F).eval = DNF.eval F := by funext x; exact hspec.2.2.2 x
  rw [hev] at hmain
  have hconst : hastad14Exp n 2 (S + 1) = n / (1179648 * (Nat.log 2 (S + 1) + 1)) := by
    unfold hastad14Exp; rw [show (2 : Nat) - 1 = 1 from rfl, pow_one, ← mul_assoc]; rfl
  have h3 : ((2 + 1 : Nat) : ℚ) = 3 := by norm_num
  simpa only [hconst, h3] using hmain

/-- **Depth-`2` Exact CNF Parity Correlation Specialization (`hastad14_depth2_cnf_parity_corr`)**:
Any CNF `F` with at most `S` clauses (`S ≥ 1`) satisfies
`|corr F.eval parityFn| ≤ 3 * (1 / 2) ^ (n / (1179648 * (Nat.log 2 (S + 1) + 1)))`. -/
theorem hastad14_depth2_cnf_parity_corr {n S : Nat} (hS_ge : 1 ≤ S) (F : CNF n)
    (hF : F.length ≤ S) :
    |corr (CNF.eval F) parityFn| ≤
      3 * (1 / 2 : ℚ) ^ (n / (1179648 * (Nat.log 2 (S + 1) + 1))) := by
  have hspec := cnfToAC0Dag_spec F
  have hmain := hastad14_ac0_parity_correlation_bound (d := 2) (S := S + 1)
    (le_refl 2) (by omega) (cnfToAC0Dag F) hspec.1 (by omega) hspec.2.2.1
  have hev : (cnfToAC0Dag F).eval = CNF.eval F := by funext x; exact hspec.2.2.2 x
  rw [hev] at hmain
  have hconst : hastad14Exp n 2 (S + 1) = n / (1179648 * (Nat.log 2 (S + 1) + 1)) := by
    unfold hastad14Exp; rw [show (2 : Nat) - 1 = 1 from rfl, pow_one, ← mul_assoc]; rfl
  have h3 : ((2 + 1 : Nat) : ℚ) = 3 := by norm_num
  simpa only [hconst, h3] using hmain

/-- **`AC⁰` Advantage Size Lower Bound (`hastad14_ac0_parity_advantage_size_lb`)**:
If a well-formed depth-`d` (`d ≥ 2`) `AC⁰` DAG `C : AC0Dag n` of size `S ≥ 2` achieves correlation
`|corr C.eval parityFn| ≥ (1 / 2) ^ k`, then
`n < 768 * (k + d + 2) * (1536 * (Nat.log 2 S + 1)) ^ (d - 1)`,
and consequently whenever `768 * (k + d + 2) * (1536 * (L + 1)) ^ (d - 1) ≤ n`, we MUST have
`2 ^ (L + 1) ≤ S` (proving `S ≥ 2^{Ω((n / (k + d))^{1 / (d - 1)})}`). -/
theorem hastad14_ac0_parity_advantage_size_lb {n d S k : Nat} (hd : 2 ≤ d) (hS_ge : 2 ≤ S)
    (C : AC0Dag n) (hwf : C.WellFormed) (hS : C.size ≤ S) (hdep : C.depth ≤ d)
    (hadv : (1 / 2 : ℚ) ^ k ≤ |corr C.eval parityFn|) :
    n < 768 * (k + d + 2) * (1536 * (Nat.log 2 S + 1)) ^ (d - 1) ∧
    (∀ L : Nat, 768 * (k + d + 2) * (1536 * (L + 1)) ^ (d - 1) ≤ n → 2 ^ (L + 1) ≤ S) := by
  have hmain := hastad14_ac0_parity_correlation_bound hd hS_ge C hwf hS hdep
  have hK_lt : hastad14Exp n d S < k + d + 2 := by
    by_contra hge
    have hK : k + d + 2 ≤ hastad14Exp n d S := by omega
    have hpow : (1 / 2 : ℚ) ^ hastad14Exp n d S ≤ (1 / 2 : ℚ) ^ (k + d + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
    have hd_lt : ((d + 1 : Nat) : ℚ) < (2 : ℚ) ^ (d + 2) := by
      have h1 : d + 1 < 2 ^ (d + 2) := by
        have := succ_le_two_pow_succ d
        have : 2 ^ (d + 1) < 2 ^ (d + 2) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
        omega
      exact_mod_cast h1
    have hcancel : (2 : ℚ) ^ (d + 2) * (1 / 2 : ℚ) ^ (k + d + 2) = (1 / 2 : ℚ) ^ k := by
      rw [show k + d + 2 = (d + 2) + k by omega, pow_add (1 / 2 : ℚ), ← mul_assoc, ← mul_pow]
      norm_num
    have hstrict : ((d + 1 : Nat) : ℚ) * (1 / 2 : ℚ) ^ hastad14Exp n d S < (1 / 2 : ℚ) ^ k := by
      calc
        ((d + 1 : Nat) : ℚ) * (1 / 2 : ℚ) ^ hastad14Exp n d S
            ≤ ((d + 1 : Nat) : ℚ) * (1 / 2 : ℚ) ^ (k + d + 2) :=
              mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
        _ < (2 : ℚ) ^ (d + 2) * (1 / 2 : ℚ) ^ (k + d + 2) :=
              mul_lt_mul_of_pos_right hd_lt (by positivity)
        _ = (1 / 2 : ℚ) ^ k := hcancel
    linarith
  have hD_pos : 0 < 768 * (1536 * (Nat.log 2 S + 1)) ^ (d - 1) := by
    have : 1 ≤ (1536 * (Nat.log 2 S + 1)) ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hn_lt : n < 768 * (k + d + 2) * (1536 * (Nat.log 2 S + 1)) ^ (d - 1) := by
    have h1 : n < (k + d + 2) * (768 * (1536 * (Nat.log 2 S + 1)) ^ (d - 1)) := by
      unfold hastad14Exp at hK_lt
      exact (Nat.div_lt_iff_lt_mul hD_pos).mp hK_lt
    calc
      n < (k + d + 2) * (768 * (1536 * (Nat.log 2 S + 1)) ^ (d - 1)) := h1
      _ = 768 * (k + d + 2) * (1536 * (Nat.log 2 S + 1)) ^ (d - 1) := by ring
  refine ⟨hn_lt, fun L hL => ?_⟩
  have hlog : L + 1 ≤ Nat.log 2 S := by
    by_contra hlt
    have hle : Nat.log 2 S + 1 ≤ L + 1 := by omega
    have hpow_le : (1536 * (Nat.log 2 S + 1)) ^ (d - 1) ≤ (1536 * (L + 1)) ^ (d - 1) :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left 1536 hle) (d - 1)
    have hmul_le : 768 * (k + d + 2) * (1536 * (Nat.log 2 S + 1)) ^ (d - 1) ≤
        768 * (k + d + 2) * (1536 * (L + 1)) ^ (d - 1) :=
      Nat.mul_le_mul_left _ hpow_le
    omega
  exact le_trans (Nat.pow_le_pow_right (by omega) hlog) (Nat.pow_log_le_self 2 (by omega))

/-- **Exact-Computation `AC⁰` Size Lower Bound (`hastad14_ac0_parity_size_lb`)**:
Computing `PARITY_n` exactly with a depth-`d` (`d ≥ 2`) `AC⁰` DAG `C` of size `S ≥ 2` requires
`n < 768 * (d + 2) * (1536 * (Nat.log 2 S + 1)) ^ (d - 1)` and `2 ^ (L + 1) ≤ S` whenever
`768 * (d + 2) * (1536 * (L + 1)) ^ (d - 1) ≤ n` (i.e., `S ≥ 2^{Ω(n^{1 / (d - 1)})}`). -/
theorem hastad14_ac0_parity_size_lb {n d S : Nat} (hd : 2 ≤ d) (hS_ge : 2 ≤ S)
    (C : AC0Dag n) (hwf : C.WellFormed) (hS : C.size ≤ S) (hdep : C.depth ≤ d)
    (hexact : ∀ x, C.eval x = parityFn x) :
    n < 768 * (d + 2) * (1536 * (Nat.log 2 S + 1)) ^ (d - 1) ∧
    (∀ L : Nat, 768 * (d + 2) * (1536 * (L + 1)) ^ (d - 1) ≤ n → 2 ^ (L + 1) ≤ S) := by
  have hcorr1 : corr C.eval parityFn = 1 := by
    unfold corr
    have hsum : ∑ x : Fin n → Bool, chi (xor (C.eval x) (parityFn x)) = (2 : ℚ) ^ n := by
      have heq : ∀ x : Fin n → Bool, chi (xor (C.eval x) (parityFn x)) = 1 := by
        intro x; rw [hexact x, Bool.xor_self]; rfl
      simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; rfl
    rw [hsum, div_self (by positivity : (2 : ℚ) ^ n ≠ 0)]
  have hadv : (1 / 2 : ℚ) ^ 0 ≤ |corr C.eval parityFn| := by rw [hcorr1]; norm_num
  simpa only [Nat.zero_add] using
    hastad14_ac0_parity_advantage_size_lb hd hS_ge C hwf hS hdep hadv

/-! ## Section 3: Matching Depth-`d` Upper Bounds & Tightness Witnesses -/

/-- Dual gate kind: swaps `and` and `or`. -/
def flipKind : GateKind → GateKind
  | .and => .or
  | .or => .and

/-- Evaluates a `GateKind` directly on a list of Booleans. -/
def evalListKind : GateKind → List Bool → Bool
  | .and, bs => bs.all id
  | .or, bs => bs.any id

/-- Evaluates a `GateKind` on a list of wires given input `x` and gate values `vals`. -/
def evalWiresKind {n : Nat} (k : GateKind) (x : Fin n → Bool) (vals : List Bool)
    (ws : List (Wire n)) : Bool :=
  match k with
  | .and => ws.all (fun w => w.eval x vals)
  | .or => ws.any (fun w => w.eval x vals)

/-- Parity of a list of variables `vs : List (Fin n)` on input `x`. -/
def listParity {n : Nat} (vs : List (Fin n)) (x : Fin n → Bool) : Bool :=
  vs.foldl (fun acc v => xor acc (x v)) false

private theorem listParity_nil {n : Nat} (x : Fin n → Bool) : listParity [] x = false := rfl

private theorem listParity_cons {n : Nat} (v : Fin n) (vs : List (Fin n)) (x : Fin n → Bool) :
    listParity (v :: vs) x = xor (x v) (listParity vs x) := by
  have hshift : ∀ (l : List (Fin n)) (init : Bool),
      l.foldl (fun acc i => xor acc (x i)) init = xor init (listParity l x) := by
    intro l
    induction l with
    | nil => intro init; simp [listParity]
    | cons a ls ih =>
        intro init
        simp only [listParity, List.foldl_cons, Bool.false_xor] at ih ⊢
        rw [ih (xor init (x a)), ih (x a), Bool.xor_assoc]
  simp only [listParity, List.foldl_cons, Bool.false_xor]
  exact hshift vs (x v)

private theorem listParity_append {n : Nat} (xs ys : List (Fin n)) (x : Fin n → Bool) :
    listParity (xs ++ ys) x = xor (listParity xs x) (listParity ys x) := by
  induction xs with
  | nil => simp [listParity_nil]
  | cons a xs ih =>
      rw [List.cons_append, listParity_cons, listParity_cons, ih, Bool.xor_assoc]

/-- `listParity (List.finRange n) x = parityFn x`. -/
theorem listParity_finRange {n : Nat} (x : Fin n → Bool) :
    listParity (List.finRange n) x = parityFn x := by
  unfold listParity parityFn parityOn
  congr 1; funext acc i; simp

/-- Shifts all gate indices inside a wire by `off`. -/
def shiftWire {n : Nat} (off : Nat) : Wire n → Wire n
  | .const b => .const b
  | .lit l => .lit l
  | .gate idx => .gate (idx + off)

/-- Shifts all input wires of a `DagGate` by `off`. -/
def shiftGate {n : Nat} (off : Nat) (g : DagGate n) : DagGate n :=
  ⟨g.kind, g.inputs.map (shiftWire off)⟩

/-- Parity of a Boolean list `a : List Bool`. -/
def boolListParity : List Bool → Bool
  | [] => false
  | b :: bs => xor b (boolListParity bs)

/-- Enumerates all `2 ^ m` Boolean lists of length `m`. -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 =>
      (allBoolLists m).map (false :: ·) ++ (allBoolLists m).map (true :: ·)

/-- `(allBoolLists m).length = 2 ^ m`. -/
theorem allBoolLists_length (m : Nat) : (allBoolLists m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [allBoolLists, List.length_append, List.length_map, ih, Nat.pow_succ]
      omega

/-- Every `a ∈ allBoolLists m` has length `m`, and every `a` of length `m` lies in
`allBoolLists m`. -/
theorem mem_allBoolLists_iff : ∀ (m : Nat) (a : List Bool), a ∈ allBoolLists m ↔ a.length = m
  | 0, a => by
      cases a <;> simp [allBoolLists]
  | m + 1, a => by
      cases a with
      | nil => simp [allBoolLists]
      | cons b bs =>
          simp only [allBoolLists, List.mem_append, List.mem_map, List.cons.injEq,
            List.length_cons, Nat.succ.injEq]
          cases b <;> simp [mem_allBoolLists_iff m bs]

/-- Splits a list `vs` into chunks of size at most `chunkSize` (for `chunkSize ≥ 1`). -/
def splitChunks {α : Type} (chunkSize : Nat) (hpos : 1 ≤ chunkSize) :
    List α → List (List α)
  | [] => []
  | a :: rest =>
      let taken := (a :: rest).take chunkSize
      let dropped := (a :: rest).drop chunkSize
      have hlt : dropped.length < (a :: rest).length := by
        dsimp only [dropped]
        simp only [List.length_drop, List.length_cons]
        omega
      taken :: splitChunks chunkSize hpos dropped
termination_by xs => xs.length

/-- Properties of `splitChunks`: flattens back to `xs`, every chunk is nonempty and has length
`≤ chunkSize`, and the number of chunks is `≤ (xs.length + chunkSize - 1) / chunkSize`. -/
theorem splitChunks_spec {α : Type} (chunkSize : Nat) (hpos : 1 ≤ chunkSize) :
    ∀ xs : List α,
      (splitChunks chunkSize hpos xs).flatten = xs ∧
      (∀ c ∈ splitChunks chunkSize hpos xs, 1 ≤ c.length ∧ c.length ≤ chunkSize) ∧
      (splitChunks chunkSize hpos xs).length * chunkSize < xs.length + chunkSize := by
  intro xs
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | h m ih =>
      cases xs with
      | nil =>
          simp [splitChunks]; omega
      | cons a rest =>
          rw [splitChunks]
          let taken := (a :: rest).take chunkSize
          let dropped := (a :: rest).drop chunkSize
          have hlt : dropped.length < m := by
            dsimp only [dropped]; simp only [List.length_drop, ← hlen, List.length_cons]; omega
          rcases ih dropped.length hlt dropped rfl with ⟨hflat, hchunks, hcnt⟩
          refine ⟨?_, ?_, ?_⟩
          · simp only [List.flatten_cons]
            change taken ++ (splitChunks chunkSize hpos dropped).flatten = a :: rest
            rw [hflat]
            exact List.take_append_drop chunkSize (a :: rest)
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hrest
            · simp only [List.length_take, List.length_cons]
              omega
            · exact hchunks c hrest
          · simp only [List.length_cons, Nat.succ_mul]
            by_cases hge : chunkSize ≤ (a :: rest).length
            · have hdrop : dropped.length = (a :: rest).length - chunkSize := List.length_drop
              dsimp only [dropped] at hcnt hdrop
              omega
            · have hdrop0 : dropped = [] := List.drop_eq_nil_of_le (by omega)
              have hsp0 : splitChunks chunkSize hpos dropped = [] := by
                rw [hdrop0]; simp [splitChunks]
              rw [hsp0]; simp; omega

/-- Open-top parity pair circuit: holds a pool of gates of depth `≤ h` together with two wire
lists `evenInputs` and `oddInputs` whose `topKind`-combination computes `!(listParity vs x)` and
`listParity vs x` respectively (allowing the top `topKind` layer to be merged with a parent layer
at zero extra depth!). -/
structure ParityPairBuilder (n : Nat) where
  -- Topologically ordered gate pool (all gates have depth `≤ h`).
  gates : List (DagGate n)
  -- Wire inputs whose `topKind` gate computes `!(listParity vs x)`.
  evenInputs : List (Wire n)
  -- Wire inputs whose `topKind` gate computes `listParity vs x`.
  oddInputs : List (Wire n)
  deriving DecidableEq, Repr

/-- Shifts all gate indices in a `ParityPairBuilder` by `off`. -/
def ParityPairBuilder.shift {n : Nat} (off : Nat) (B : ParityPairBuilder n) :
    ParityPairBuilder n :=
  { gates := B.gates.map (shiftGate off)
    evenInputs := B.evenInputs.map (shiftWire off)
    oddInputs := B.oddInputs.map (shiftWire off) }

/-- Base depth-`1` gate pool for a single block `vs` of `m` variables (computing both `¬PARITY(vs)`
and `PARITY(vs)` when combined with a top `topKind` gate at depth `2`). -/
def buildParityPairBase {n : Nat} (topKind : GateKind) (vs : List (Fin n)) :
    ParityPairBuilder n :=
  let assigns := allBoolLists vs.length
  let gateFor (a : List Bool) : DagGate n :=
    match topKind with
    | .or => ⟨.and, (vs.zip a).map (fun p => Wire.lit ⟨p.1, !p.2⟩)⟩
    | .and => ⟨.or, (vs.zip a).map (fun p => Wire.lit ⟨p.1, p.2⟩)⟩
  let gs := assigns.map gateFor
  let idxAssigns := assigns.zipIdx
  let oddIdxs := idxAssigns.filterMap (fun p =>
    match topKind with
    | .or => if boolListParity p.1 then some (Wire.gate p.2) else none
    | .and => if !boolListParity p.1 then some (Wire.gate p.2) else none)
  let evenIdxs := idxAssigns.filterMap (fun p =>
    match topKind with
    | .or => if !boolListParity p.1 then some (Wire.gate p.2) else none
    | .and => if boolListParity p.1 then some (Wire.gate p.2) else none)
  { gates := gs, evenInputs := evenIdxs, oddInputs := oddIdxs }

/-- Merges a list of `oppKind`-open child builders (each of depth `≤ h`) into a single
`topKind`-open builder of depth `≤ h + 1`, merging adjacent `oppKind` layers! -/
def mergeParityPairBuilders {n : Nat} (topKind : GateKind) (children : List (ParityPairBuilder n)) :
    ParityPairBuilder n :=
  -- Concatenate child gate pools with shifted wire indices
  let rec collect : List (ParityPairBuilder n) → List (DagGate n) →
      List (List (Wire n) × List (Wire n)) →
      List (DagGate n) × List (List (Wire n) × List (Wire n))
    | [], accG, accW => (accG, accW.reverse)
    | c :: cs, accG, accW =>
        let off := accG.length
        let c' := c.shift off
        collect cs (accG ++ c'.gates) ((c'.evenInputs, c'.oddInputs) :: accW)
  let (baseGates, childWires) := collect children [] []
  let baseLen := baseGates.length
  let assigns := allBoolLists childWires.length
  let oppKind := (flipKind topKind)
  let mergedGateFor (a : List Bool) : DagGate n :=
    let ws := (childWires.zip a).flatMap (fun p =>
      match topKind with
      | .or => if p.2 then p.1.2 else p.1.1
      | .and => if p.2 then p.1.1 else p.1.2)
    ⟨oppKind, ws⟩
  let newGates := assigns.map mergedGateFor
  let idxAssigns := assigns.zipIdx
  let oddIdxs := idxAssigns.filterMap (fun p =>
    match topKind with
    | .or => if boolListParity p.1 then some (Wire.gate (baseLen + p.2)) else none
    | .and => if !boolListParity p.1 then some (Wire.gate (baseLen + p.2)) else none)
  let evenIdxs := idxAssigns.filterMap (fun p =>
    match topKind with
    | .or => if !boolListParity p.1 then some (Wire.gate (baseLen + p.2)) else none
    | .and => if boolListParity p.1 then some (Wire.gate (baseLen + p.2)) else none)
  { gates := baseGates ++ newGates, evenInputs := evenIdxs, oddInputs := oddIdxs }

/-- Recursive depth-`h` open-top parity pair builder for `vs` with branching factor `b ≥ 2`:
every gate in the returned pool has depth `≤ h`, so adding one top `topKind` gate gives depth
`≤ h + 1`. -/
def buildParityPair {n : Nat} (b : Nat) (hb : 2 ≤ b) :
    (h : Nat) → GateKind → List (Fin n) → ParityPairBuilder n
  | 0, topKind, vs => buildParityPairBase topKind vs
  | 1, topKind, vs => buildParityPairBase topKind vs
  | h + 2, topKind, vs =>
      let chunkSize := b ^ (h + 1)
      have hpos : 1 ≤ chunkSize := Nat.one_le_pow (h + 1) b (by omega)
      let chunks := splitChunks chunkSize hpos vs
      let children := chunks.map (buildParityPair b hb (h + 1) (flipKind topKind))
      mergeParityPairBuilders topKind children

/-- Validity, depth `≤ h`, and exact parity-pair semantics for a `ParityPairBuilder`. -/
def ParityPairBuilder.ValidFor {n : Nat} (topKind : GateKind) (h : Nat) (vs : List (Fin n))
    (B : ParityPairBuilder n) : Prop :=
  (∀ i : Fin B.gates.length, ∀ w ∈ B.gates[i.val].inputs, w.valid i.val = true) ∧
  (∀ w ∈ B.evenInputs, w.valid B.gates.length = true) ∧
  (∀ w ∈ B.oddInputs, w.valid B.gates.length = true) ∧
  (∀ d ∈ AC0Dag.depths B.gates, d ≤ h) ∧
  (∀ x : Fin n → Bool,
    let vals := AC0Dag.evalGates x B.gates []
    evalWiresKind topKind x vals B.oddInputs = listParity vs x ∧
    evalWiresKind topKind x vals B.evenInputs = !(listParity vs x))

private theorem wire_eval_shift {n : Nat} (x : Fin n → Bool) (pre suf : List Bool) (w : Wire n) :
    (shiftWire pre.length w).eval x (pre ++ suf) = w.eval x suf := by
  cases w with
  | const _ | lit _ => rfl
  | gate idx =>
      simp only [shiftWire, Wire.eval, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_left pre.length idx),
        Nat.add_sub_cancel_right]

private theorem evalGates_append_shift {n : Nat} (x : Fin n → Bool) :
    ∀ (gs : List (DagGate n)) (pre acc : List Bool),
      AC0Dag.evalGates x (gs.map (shiftGate pre.length)) (pre ++ acc) =
      pre ++ AC0Dag.evalGates x gs acc
  | [], _, _ => rfl
  | g :: gs, pre, acc => by
      simp only [List.map_cons, AC0Dag.evalGates, List.foldl_cons]
      have hge : (shiftGate pre.length g).eval x (pre ++ acc) = g.eval x acc := by
        cases hk : g.kind with
        | and =>
            simp only [shiftGate, DagGate.eval, hk, List.all_map]
            have hcongr : ∀ (ws : List (Wire n)),
                ws.all (fun w => (shiftWire pre.length w).eval x (pre ++ acc)) =
                ws.all (fun w => w.eval x acc) := by
              intro ws; induction ws with
              | nil => rfl
              | cons w ws ih => simp [wire_eval_shift]
            simpa [Function.comp_def] using hcongr g.inputs
        | or =>
            simp only [shiftGate, DagGate.eval, hk, List.any_map]
            have hcongr : ∀ (ws : List (Wire n)),
                ws.any (fun w => (shiftWire pre.length w).eval x (pre ++ acc)) =
                ws.any (fun w => w.eval x acc) := by
              intro ws; induction ws with
              | nil => rfl
              | cons w ws ih => simp [wire_eval_shift]
            simpa [Function.comp_def] using hcongr g.inputs
      rw [hge, List.append_assoc]
      exact evalGates_append_shift x gs pre (acc ++ [g.eval x acc])

private theorem wire_depth_shift {n : Nat} (pre suf : List Nat) (w : Wire n) :
    (shiftWire pre.length w).depth (pre ++ suf) = w.depth suf := by
  cases w with
  | const _ | lit _ => rfl
  | gate idx =>
      simp only [shiftWire, Wire.depth, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_left pre.length idx),
        Nat.add_sub_cancel_right]

private theorem depths_append_shift {n : Nat} :
    ∀ (gs : List (DagGate n)) (pre acc : List Nat),
      (gs.map (shiftGate pre.length)).foldl (fun ds g => ds ++ [g.depth ds]) (pre ++ acc) =
      pre ++ gs.foldl (fun ds g => ds ++ [g.depth ds]) acc
  | [], _, _ => rfl
  | g :: gs, pre, acc => by
      simp only [List.map_cons, List.foldl_cons]
      have hgd : (shiftGate pre.length g).depth (pre ++ acc) = g.depth acc := by
        simp only [shiftGate, DagGate.depth]
        congr 1
        have hcongr : ∀ (ws : List (Wire n)) (init : Nat),
            (ws.map (shiftWire pre.length)).foldl (fun a w => max a (w.depth (pre ++ acc))) init =
            ws.foldl (fun a w => max a (w.depth acc)) init := by
          intro ws; induction ws with
          | nil => intro _; rfl
          | cons w ws ih => intro init; simp only [List.map_cons, List.foldl_cons, wire_depth_shift]; exact ih _
        exact hcongr g.inputs 0
      rw [hgd, List.append_assoc]
      exact depths_append_shift gs pre (acc ++ [g.depth acc])

private theorem evalGates_length {n : Nat} (x : Fin n → Bool) (gs : List (DagGate n))
    (vals : List Bool) :
    (AC0Dag.evalGates x gs vals).length = vals.length + gs.length := by
  unfold AC0Dag.evalGates
  induction gs generalizing vals with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, List.length_cons]; rw [ih]; simp; omega

private theorem depths_length {n : Nat} (gs : List (DagGate n)) (ds : List Nat) :
    (gs.foldl (fun a g => a ++ [g.depth a]) ds).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, List.length_cons]; rw [ih]; simp; omega

private theorem wire_eval_append_left {n : Nat} (x : Fin n → Bool) (pre suf : List Bool)
    (w : Wire n) (hw : w.valid pre.length = true) :
    w.eval x (pre ++ suf) = w.eval x pre := by
  cases w with
  | const _ | lit _ => rfl
  | gate idx =>
      have hidx : idx < pre.length := of_decide_eq_true hw
      simp only [Wire.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]

private theorem gateKind_evalWires_append_left {n : Nat} (k : GateKind) (x : Fin n → Bool)
    (pre suf : List Bool) (ws : List (Wire n)) (hws : ∀ w ∈ ws, w.valid pre.length = true) :
    evalWiresKind k x (pre ++ suf) ws = evalWiresKind k x pre ws := by
  cases k with
  | and =>
      simp only [evalWiresKind]
      induction ws with
      | nil => rfl
      | cons w ws ih =>
          simp only [List.all_cons, wire_eval_append_left x pre suf w (hws w List.mem_cons_self)]
          exact congrArg (_ && ·) (ih (fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')))
  | or =>
      simp only [evalWiresKind]
      induction ws with
      | nil => rfl
      | cons w ws ih =>
          simp only [List.any_cons, wire_eval_append_left x pre suf w (hws w List.mem_cons_self)]
          exact congrArg (_ || ·) (ih (fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')))

private theorem boolListParity_map {n : Nat} (vs : List (Fin n)) (x : Fin n → Bool) :
    boolListParity (vs.map x) = listParity vs x := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.map_cons, boolListParity, listParity_cons, ih]

private theorem zip_lit_eval_all {n : Nat} (x : Fin n → Bool) :
    ∀ (vs : List (Fin n)) (a : List Bool), vs.length = a.length →
      ((vs.zip a).map (fun p => Wire.lit ⟨p.1, !p.2⟩)).all (fun w => w.eval x []) =
      decide (vs.map x = a)
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | v :: vs, b :: bs, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zip_cons_cons, List.map_cons, List.all_cons, List.cons.injEq]
      rw [zip_lit_eval_all x vs bs h]
      simp only [Wire.eval, Lit.eval]
      cases x v <;> cases b <;> simp

private theorem zip_lit_eval_any {n : Nat} (x : Fin n → Bool) :
    ∀ (vs : List (Fin n)) (a : List Bool), vs.length = a.length →
      ((vs.zip a).map (fun p => Wire.lit ⟨p.1, p.2⟩)).any (fun w => w.eval x []) =
      !(decide (vs.map x = a))
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | v :: vs, b :: bs, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zip_cons_cons, List.map_cons, List.any_cons, List.cons.injEq]
      rw [zip_lit_eval_any x vs bs h]
      simp only [Wire.eval, Lit.eval]
      cases x v <;> cases b <;> simp

private theorem mem_zipIdx_spec {α : Type} {l : List α} {a : α} {idx : Nat}
    (h : (a, idx) ∈ l.zipIdx) : idx < l.length ∧ l[idx]? = some a := by
  rw [List.mem_zipIdx_iff_getElem?] at h
  simp at h
  refine ⟨?_, h⟩
  by_contra hge
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

/-- Correctness, depth `≤ 1`, and size `2 ^ vs.length` of `buildParityPairBase`. -/
theorem buildParityPairBase_spec {n : Nat} (topKind : GateKind) (vs : List (Fin n)) :
    (buildParityPairBase topKind vs).gates.length = 2 ^ vs.length ∧
    (buildParityPairBase topKind vs).ValidFor topKind 1 vs := by
  let assigns := allBoolLists vs.length
  let gateFor (a : List Bool) : DagGate n :=
    match topKind with
    | .or => ⟨.and, (vs.zip a).map (fun p => Wire.lit ⟨p.1, !p.2⟩)⟩
    | .and => ⟨.or, (vs.zip a).map (fun p => Wire.lit ⟨p.1, p.2⟩)⟩
  have hlen : (buildParityPairBase topKind vs).gates.length = 2 ^ vs.length := by
    simp [buildParityPairBase, allBoolLists_length]
  refine ⟨hlen, ?_, ?_, ?_, ?_, ?_⟩
  · intro i w hw
    simp only [buildParityPairBase, List.getElem_map] at hw
    cases topKind <;>
    · rcases List.mem_map.mp hw with ⟨p, _, rfl⟩; rfl
  · intro w hw
    simp only [buildParityPairBase, List.mem_filterMap, List.length_map] at hw ⊢
    rcases hw with ⟨⟨a, idx⟩, hmem, hfilt⟩
    have hlt := (mem_zipIdx_spec hmem).1
    cases topKind <;>
    · dsimp only at hfilt
      split_ifs at hfilt
      cases hfilt; simp only [Wire.valid, decide_eq_true_eq]; exact hlt
  · intro w hw
    simp only [buildParityPairBase, List.mem_filterMap, List.length_map] at hw ⊢
    rcases hw with ⟨⟨a, idx⟩, hmem, hfilt⟩
    have hlt := (mem_zipIdx_spec hmem).1
    cases topKind <;>
    · dsimp only at hfilt
      split_ifs at hfilt
      cases hfilt; simp only [Wire.valid, decide_eq_true_eq]; exact hlt
  · intro d hd
    unfold AC0Dag.depths buildParityPairBase at hd
    dsimp only at hd
    have hrep := dag_foldl_depth_all_one (assigns.map gateFor) [] (fun g hg w hw idx heq => by
      rcases List.mem_map.mp hg with ⟨a, _, rfl⟩
      cases topKind <;>
      · rcases List.mem_map.mp hw with ⟨p, _, hpw⟩
        rw [heq] at hpw; cases hpw)
    rw [hrep, List.nil_append] at hd
    exact le_of_eq (List.eq_of_mem_replicate hd)
  · intro x
    let vals := AC0Dag.evalGates x (buildParityPairBase topKind vs).gates []
    have hvals_eq : vals = assigns.map (fun a => (gateFor a).eval x []) := by
      have haux : ∀ (as : List (List Bool)) (acc : List Bool),
          AC0Dag.evalGates x (as.map gateFor) acc = acc ++ as.map (fun a => (gateFor a).eval x []) := by
        intro as
        induction as with
        | nil => intro acc; simp [AC0Dag.evalGates]
        | cons a as ih =>
            intro acc
            simp only [List.map_cons, AC0Dag.evalGates, List.foldl_cons]
            have hge : (gateFor a).eval x acc = (gateFor a).eval x [] := by
              cases topKind <;>
              · simp only [gateFor, DagGate.eval, List.all_map, List.any_map]
                congr 1
            rw [hge]
            have := ih (acc ++ [(gateFor a).eval x []])
            simp only [AC0Dag.evalGates] at this
            rw [this, List.append_assoc, List.singleton_append]
      simpa [vals, buildParityPairBase] using haux assigns []
    have hget_val : ∀ (a : List Bool) (idx : Nat), (a, idx) ∈ assigns.zipIdx →
        vals.getD idx false = (gateFor a).eval x [] := by
      intro a idx hmem
      rcases mem_zipIdx_spec hmem with ⟨hlt, hget?⟩
      have ha_eq : assigns[idx] = a := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt, hget?])
      rw [hvals_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some, List.getElem_map, ha_eq]
    have hmem_assigns : ∀ {a : List Bool} {idx : Nat}, (a, idx) ∈ assigns.zipIdx → a ∈ assigns := by
      intro a idx hzm
      rcases mem_zipIdx_spec hzm with ⟨hlt, hget?⟩
      have ha_eq : assigns[idx] = a := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt, hget?])
      exact ha_eq ▸ List.getElem_mem hlt
    have hxv_mem : vs.map x ∈ assigns := (mem_allBoolLists_iff vs.length (vs.map x)).mpr (List.length_map _)
    cases htk : topKind with
    | or =>
        have hev_a : ∀ a ∈ assigns, (gateFor a).eval x [] = decide (vs.map x = a) := by
          intro a ha
          have hal : a.length = vs.length := (mem_allBoolLists_iff vs.length a).mp ha
          simpa [gateFor, htk, DagGate.eval] using zip_lit_eval_all x vs a hal.symm
        have hodd_w : (buildParityPairBase .or vs).oddInputs =
            assigns.zipIdx.filterMap (fun p => if boolListParity p.1 then some (Wire.gate p.2) else none) := rfl
        have heven_w : (buildParityPairBase .or vs).evenInputs =
            assigns.zipIdx.filterMap (fun p => if !boolListParity p.1 then some (Wire.gate p.2) else none) := rfl
        have hvals_def : AC0Dag.evalGates x (buildParityPairBase .or vs).gates [] = vals := by
          simp [vals, htk]
        rw [hvals_def]
        constructor
        · rw [evalWiresKind, hodd_w]
          cases hpar : listParity vs x with
          | true =>
              apply List.any_eq_true.mpr
              rcases List.mem_iff_getElem.mp hxv_mem with ⟨idx, hidx, hget⟩
              have hzm : (vs.map x, idx) ∈ assigns.zipIdx := by
                rw [List.mem_zipIdx_iff_getElem?]; simp [hidx, hget]
              have hbp : boolListParity (vs.map x) = true := by rw [boolListParity_map, hpar]
              refine ⟨Wire.gate idx, List.mem_filterMap.mpr ⟨(vs.map x, idx), hzm, by simp [hbp]⟩, ?_⟩
              simp only [Wire.eval]
              rw [hget_val (vs.map x) idx hzm, hev_a (vs.map x) hxv_mem]
              simp
          | false =>
              cases h : ((assigns.zipIdx.filterMap fun p =>
                  if boolListParity p.1 = true then some (Wire.gate p.2) else none).any
                  fun w => w.eval x vals) with
              | false => rfl
              | true =>
                  rcases List.any_eq_true.mp h with ⟨w, hw, hwtr⟩
                  rcases List.mem_filterMap.mp hw with ⟨⟨a, idx⟩, hzm, hfilt⟩
                  split_ifs at hfilt with hbp
                  cases hfilt
                  have ha_mem := hmem_assigns hzm
                  simp only [Wire.eval] at hwtr
                  rw [hget_val a idx hzm, hev_a a ha_mem] at hwtr
                  have heq := of_decide_eq_true hwtr
                  rw [← heq, boolListParity_map, hpar] at hbp; cases hbp
        · rw [evalWiresKind, heven_w]
          cases hpar : listParity vs x with
          | false =>
              apply List.any_eq_true.mpr
              rcases List.mem_iff_getElem.mp hxv_mem with ⟨idx, hidx, hget⟩
              have hzm : (vs.map x, idx) ∈ assigns.zipIdx := by
                rw [List.mem_zipIdx_iff_getElem?]; simp [hidx, hget]
              have hbp : boolListParity (vs.map x) = false := by rw [boolListParity_map, hpar]
              refine ⟨Wire.gate idx, List.mem_filterMap.mpr ⟨(vs.map x, idx), hzm, by simp [hbp]⟩, ?_⟩
              simp only [Wire.eval]
              rw [hget_val (vs.map x) idx hzm, hev_a (vs.map x) hxv_mem]
              simp
          | true =>
              cases h : ((assigns.zipIdx.filterMap fun p =>
                  if (!boolListParity p.1) = true then some (Wire.gate p.2) else none).any
                  fun w => w.eval x vals) with
              | false => rfl
              | true =>
                  rcases List.any_eq_true.mp h with ⟨w, hw, hwtr⟩
                  rcases List.mem_filterMap.mp hw with ⟨⟨a, idx⟩, hzm, hfilt⟩
                  split_ifs at hfilt with hbp
                  cases hfilt
                  have ha_mem := hmem_assigns hzm
                  simp only [Wire.eval] at hwtr
                  rw [hget_val a idx hzm, hev_a a ha_mem] at hwtr
                  have heq := of_decide_eq_true hwtr
                  rw [← heq, boolListParity_map, hpar] at hbp; cases hbp
    | and =>
        have hev_a : ∀ a ∈ assigns, (gateFor a).eval x [] = !(decide (vs.map x = a)) := by
          intro a ha
          have hal : a.length = vs.length := (mem_allBoolLists_iff vs.length a).mp ha
          simpa [gateFor, htk, DagGate.eval] using zip_lit_eval_any x vs a hal.symm
        have hodd_w : (buildParityPairBase .and vs).oddInputs =
            assigns.zipIdx.filterMap (fun p => if !boolListParity p.1 then some (Wire.gate p.2) else none) := rfl
        have heven_w : (buildParityPairBase .and vs).evenInputs =
            assigns.zipIdx.filterMap (fun p => if boolListParity p.1 then some (Wire.gate p.2) else none) := rfl
        have hvals_def : AC0Dag.evalGates x (buildParityPairBase .and vs).gates [] = vals := by
          simp [vals, htk]
        rw [hvals_def]
        constructor
        · rw [evalWiresKind, hodd_w]
          cases hpar : listParity vs x with
          | true =>
              apply List.all_eq_true.mpr
              intro w hw
              rcases List.mem_filterMap.mp hw with ⟨⟨a, idx⟩, hzm, hfilt⟩
              split_ifs at hfilt with hbp
              cases hfilt
              have ha_mem := hmem_assigns hzm
              simp only [Wire.eval]
              rw [hget_val a idx hzm, hev_a a ha_mem]
              have hne : vs.map x ≠ a := by
                intro heq; rw [← heq, boolListParity_map, hpar] at hbp; cases hbp
              simp [hne]
          | false =>
              apply List.all_eq_false.mpr
              rcases List.mem_iff_getElem.mp hxv_mem with ⟨idx, hidx, hget⟩
              have hzm : (vs.map x, idx) ∈ assigns.zipIdx := by
                rw [List.mem_zipIdx_iff_getElem?]; simp [hidx, hget]
              have hbp : (!boolListParity (vs.map x)) = true := by
                rw [boolListParity_map, hpar]; rfl
              refine ⟨Wire.gate idx, List.mem_filterMap.mpr ⟨(vs.map x, idx), hzm, by simp [hbp]⟩, ?_⟩
              simp only [Wire.eval]
              rw [hget_val (vs.map x) idx hzm, hev_a (vs.map x) hxv_mem]
              simp
        · rw [evalWiresKind, heven_w]
          cases hpar : listParity vs x with
          | false =>
              apply List.all_eq_true.mpr
              intro w hw
              rcases List.mem_filterMap.mp hw with ⟨⟨a, idx⟩, hzm, hfilt⟩
              split_ifs at hfilt with hbp
              cases hfilt
              have ha_mem := hmem_assigns hzm
              simp only [Wire.eval]
              rw [hget_val a idx hzm, hev_a a ha_mem]
              have hne : vs.map x ≠ a := by
                intro heq; rw [← heq, boolListParity_map, hpar] at hbp; cases hbp
              simp [hne]
          | true =>
              apply List.all_eq_false.mpr
              rcases List.mem_iff_getElem.mp hxv_mem with ⟨idx, hidx, hget⟩
              have hzm : (vs.map x, idx) ∈ assigns.zipIdx := by
                rw [List.mem_zipIdx_iff_getElem?]; simp [hidx, hget]
              have hbp : boolListParity (vs.map x) = true := by rw [boolListParity_map, hpar]
              refine ⟨Wire.gate idx, List.mem_filterMap.mpr ⟨(vs.map x, idx), hzm, by simp [hbp]⟩, ?_⟩
              simp only [Wire.eval]
              rw [hget_val (vs.map x) idx hzm, hev_a (vs.map x) hxv_mem]
              simp

private theorem mergeParityPairBuilders_collect_len {n : Nat} :
    ∀ (cs : List (ParityPairBuilder n)) (accG : List (DagGate n))
      (accW : List (List (Wire n) × List (Wire n))),
      (mergeParityPairBuilders.collect cs accG accW).2.length = accW.length + cs.length
  | [], _, accW => by simp [mergeParityPairBuilders.collect]
  | c :: cs, accG, accW => by
      simp only [mergeParityPairBuilders.collect, List.length_cons]
      rw [mergeParityPairBuilders_collect_len cs _ _]
      simp only [List.length_cons]; omega

/-- Specification of `mergeParityPairBuilders`: merges `r` child builders of depth `≤ h` (open at
`(flipKind topKind)`) into one `topKind`-open builder of depth `≤ h + 1` and gate count
`∑ c.gates.length + 2 ^ r` computing the parity of `chunks.flatten`. -/
theorem mergeParityPairBuilders_spec {n h : Nat} (topKind : GateKind)
    (chunks : List (List (Fin n))) (children : List (ParityPairBuilder n))
    (hlen_eq : children.length = chunks.length)
    (hvalid : ∀ i : Nat, ∀ hi : i < children.length,
      children[i].ValidFor (flipKind topKind) h (chunks[i]'(hlen_eq ▸ hi))) :
    (mergeParityPairBuilders topKind children).gates.length =
      (children.map (fun c => c.gates.length)).sum + 2 ^ children.length ∧
    (mergeParityPairBuilders topKind children).ValidFor topKind (h + 1) chunks.flatten := by
  -- Invariant for `mergeParityPairBuilders.collect`
  have hcollect : ∀ (cs : List (ParityPairBuilder n)) (chs : List (List (Fin n)))
      (accG : List (DagGate n)) (accW : List (List (Wire n) × List (Wire n)))
      (accChs : List (List (Fin n))),
      ∀ (hlen : cs.length = chs.length)
        (hacc_len : accW.length = accChs.length),
      (∀ i : Fin accG.length, ∀ w ∈ accG[i.val].inputs, w.valid i.val = true) →
      (∀ d ∈ AC0Dag.depths accG, d ≤ h) →
      (∀ j : Nat, ∀ hj : j < accW.length,
        (∀ w ∈ accW[j].1, w.valid accG.length = true) ∧
        (∀ w ∈ accW[j].2, w.valid accG.length = true) ∧
        (∀ x, evalWiresKind (flipKind topKind) x (AC0Dag.evalGates x accG []) accW[j].2 =
                listParity (accChs[j]'(by omega)) x ∧
              evalWiresKind (flipKind topKind) x (AC0Dag.evalGates x accG []) accW[j].1 =
                !(listParity (accChs[j]'(by omega)) x))) →
      (∀ i : Nat, ∀ hi : i < cs.length,
        cs[i].ValidFor (flipKind topKind) h (chs[i]'(by omega))) →
      let res := mergeParityPairBuilders.collect cs accG accW
      res.1.length = accG.length + (cs.map (fun c => c.gates.length)).sum ∧
      res.2.length = accW.length + cs.length ∧
      (∀ i : Fin res.1.length, ∀ w ∈ res.1[i.val].inputs, w.valid i.val = true) ∧
      (∀ d ∈ AC0Dag.depths res.1, d ≤ h) ∧
      (∀ j : Nat, ∀ hj : j < res.2.length,
        (∀ w ∈ res.2[j].1, w.valid res.1.length = true) ∧
        (∀ w ∈ res.2[j].2, w.valid res.1.length = true) ∧
        (∀ x, evalWiresKind (flipKind topKind) x (AC0Dag.evalGates x res.1 []) res.2[j].2 =
                listParity ((accChs.reverse ++ chs)[j]'(by
                  have hrl : res.2.length = accW.length + cs.length :=
                    mergeParityPairBuilders_collect_len cs accG accW
                  simp; omega)) x ∧
              evalWiresKind (flipKind topKind) x (AC0Dag.evalGates x res.1 []) res.2[j].1 =
                !(listParity ((accChs.reverse ++ chs)[j]'(by
                  have hrl : res.2.length = accW.length + cs.length :=
                    mergeParityPairBuilders_collect_len cs accG accW
                  simp; omega)) x))) := by
    intro cs
    induction cs with
    | nil =>
        intro chs accG accW accChs hlen hacc_len hwfG hdepG haccW _
        cases chs with
        | cons _ _ => simp at hlen
        | nil =>
            simp only [mergeParityPairBuilders.collect, List.map_nil, List.sum_nil, Nat.add_zero,
              List.length_nil, List.length_reverse, List.append_nil]
            refine ⟨trivial, trivial, hwfG, hdepG, fun j hj => ?_⟩
            have hj' : accW.length - 1 - j < accW.length := by omega
            have hrev1 : accW.reverse[j]'(by simp [hj]) = accW[accW.length - 1 - j] := by
              rw [List.getElem_reverse]
            have hrev2 : accChs.reverse[j]'(by simp; omega) = accChs[accChs.length - 1 - j]'(by omega) := by
              rw [List.getElem_reverse]
            have := haccW (accW.length - 1 - j) hj'
            simpa only [hrev1, hrev2, hacc_len] using this
    | cons c cs ih =>
        intro chs accG accW accChs hlen hacc_len hwfG hdepG haccW hcs_val
        cases chs with
        | nil => simp at hlen
        | cons ch chs' =>
            simp only [List.length_cons, Nat.succ.injEq] at hlen
            have hc_val := hcs_val 0 (Nat.zero_lt_succ _)
            simp only [List.getElem_cons_zero] at hc_val
            let off := accG.length
            let c' := c.shift off
            have hwf_next : ∀ i : Fin (accG ++ c'.gates).length,
                ∀ w ∈ (accG ++ c'.gates)[i.val].inputs, w.valid i.val = true := by
              intro i w hw
              by_cases hilt : i.val < accG.length
              · rw [List.getElem_append_left hilt] at hw
                exact hwfG ⟨i.val, hilt⟩ w hw
              · have hge : accG.length ≤ i.val := by omega
                have hlt_c : i.val - accG.length < c.gates.length := by
                  have := i.isLt; simp [c', ParityPairBuilder.shift] at this; omega
                rw [List.getElem_append_right hge] at hw
                simp only [c', ParityPairBuilder.shift, List.getElem_map, shiftGate] at hw
                rcases List.mem_map.mp hw with ⟨w₀, hw₀, rfl⟩
                have hv₀ := hc_val.1 ⟨i.val - accG.length, hlt_c⟩ w₀ hw₀
                cases w₀ with
                | const _ | lit _ => rfl
                | gate idx =>
                    have hlt_idx : idx < i.val - accG.length := of_decide_eq_true hv₀
                    simp [shiftWire, Wire.valid, off]; omega
            have hdep_next : ∀ d ∈ AC0Dag.depths (accG ++ c'.gates), d ≤ h := by
              intro d hd
              unfold AC0Dag.depths at hd
              rw [List.foldl_append] at hd
              have hlen_ds : (AC0Dag.depths accG).length = off := by
                unfold AC0Dag.depths; rw [depths_length]; simp [off]
              have hsh := depths_append_shift c.gates (AC0Dag.depths accG) []
              rw [List.append_nil, hlen_ds] at hsh
              change d ∈ (c.gates.map (shiftGate off)).foldl
                (fun ds g => ds ++ [g.depth ds]) (AC0Dag.depths accG) at hd
              rw [hsh] at hd
              rcases List.mem_append.mp hd with h1 | h2
              · exact hdepG d h1
              · exact hc_val.2.2.2.1 d h2
            have heval_next : ∀ x : Fin n → Bool,
                AC0Dag.evalGates x (accG ++ c'.gates) [] =
                AC0Dag.evalGates x accG [] ++ AC0Dag.evalGates x c.gates [] := by
              intro x
              unfold AC0Dag.evalGates
              rw [List.foldl_append]
              have hlen_v : (AC0Dag.evalGates x accG []).length = off := by
                rw [evalGates_length]; simp [off]
              have hsh := evalGates_append_shift x c.gates (AC0Dag.evalGates x accG []) []
              rw [List.append_nil, hlen_v] at hsh
              exact hsh
            have haccW_next : ∀ j : Nat, ∀ hj : j < ((c'.evenInputs, c'.oddInputs) :: accW).length,
                (∀ w ∈ ((c'.evenInputs, c'.oddInputs) :: accW)[j].1,
                  w.valid (accG ++ c'.gates).length = true) ∧
                (∀ w ∈ ((c'.evenInputs, c'.oddInputs) :: accW)[j].2,
                  w.valid (accG ++ c'.gates).length = true) ∧
                (∀ x, evalWiresKind (flipKind topKind) x (AC0Dag.evalGates x (accG ++ c'.gates) [])
                        ((c'.evenInputs, c'.oddInputs) :: accW)[j].2 =
                        listParity ((ch :: accChs)[j]'(by simp at hj ⊢; omega)) x ∧
                      evalWiresKind (flipKind topKind) x (AC0Dag.evalGates x (accG ++ c'.gates) [])
                        ((c'.evenInputs, c'.oddInputs) :: accW)[j].1 =
                        !(listParity ((ch :: accChs)[j]'(by simp at hj ⊢; omega)) x)) := by
              intro j hj
              cases j with
              | zero =>
                  simp only [List.getElem_cons_zero]
                  refine ⟨?_, ?_, ?_⟩
                  · intro w hw
                    rcases List.mem_map.mp hw with ⟨w₀, hw₀, rfl⟩
                    have hv := hc_val.2.1 w₀ hw₀
                    cases w₀ with
                    | const _ | lit _ => rfl
                    | gate idx =>
                        have hlt : idx < c.gates.length := of_decide_eq_true hv
                        simp [shiftWire, Wire.valid, c', ParityPairBuilder.shift, off]; omega
                  · intro w hw
                    rcases List.mem_map.mp hw with ⟨w₀, hw₀, rfl⟩
                    have hv := hc_val.2.2.1 w₀ hw₀
                    cases w₀ with
                    | const _ | lit _ => rfl
                    | gate idx =>
                        have hlt : idx < c.gates.length := of_decide_eq_true hv
                        simp [shiftWire, Wire.valid, c', ParityPairBuilder.shift, off]; omega
                  · intro x
                    rw [heval_next x]
                    have hlen_v : (AC0Dag.evalGates x accG []).length = off := by
                      rw [evalGates_length]; simp [off]
                    have hshift_eval : ∀ ws : List (Wire n),
                        evalWiresKind (flipKind topKind) x
                          (AC0Dag.evalGates x accG [] ++ AC0Dag.evalGates x c.gates [])
                          (ws.map (shiftWire off)) =
                        evalWiresKind (flipKind topKind) x (AC0Dag.evalGates x c.gates []) ws := by
                      intro ws
                      cases (flipKind topKind) with
                      | and =>
                          simp only [evalWiresKind, List.all_map]
                          induction ws with
                          | nil => rfl
                          | cons w ws ihw =>
                              simp only [List.all_cons, Function.comp_apply]
                              rw [← hlen_v, wire_eval_shift, hlen_v, ihw]
                      | or =>
                          simp only [evalWiresKind, List.any_map]
                          induction ws with
                          | nil => rfl
                          | cons w ws ihw =>
                              simp only [List.any_cons, Function.comp_apply]
                              rw [← hlen_v, wire_eval_shift, hlen_v, ihw]
                    simp only [c', ParityPairBuilder.shift, hshift_eval]
                    exact hc_val.2.2.2.2 x
              | succ j' =>
                  simp only [List.getElem_cons_succ]
                  have hj' : j' < accW.length := by simp at hj; omega
                  rcases haccW j' hj' with ⟨hv1, hv2, hev⟩
                  refine ⟨?_, ?_, ?_⟩
                  · intro w hw
                    have hv := hv1 w hw
                    cases w with
                    | const _ | lit _ => rfl
                    | gate idx =>
                        have hlt : idx < accG.length := of_decide_eq_true hv
                        simp [Wire.valid]; omega
                  · intro w hw
                    have hv := hv2 w hw
                    cases w with
                    | const _ | lit _ => rfl
                    | gate idx =>
                        have hlt : idx < accG.length := of_decide_eq_true hv
                        simp [Wire.valid]; omega
                  · intro x
                    rw [heval_next x]
                    have hlen_v : (AC0Dag.evalGates x accG []).length = accG.length := by
                      rw [evalGates_length]; simp
                    rw [gateKind_evalWires_append_left (flipKind topKind) x _ _ _
                        (fun w hw => hlen_v.symm ▸ hv2 w hw),
                      gateKind_evalWires_append_left (flipKind topKind) x _ _ _
                        (fun w hw => hlen_v.symm ▸ hv1 w hw)]
                    exact hev x
            have hrec := ih chs' (accG ++ c'.gates) ((c'.evenInputs, c'.oddInputs) :: accW)
              (ch :: accChs) hlen (by simp [hacc_len]) hwf_next hdep_next haccW_next
              (fun i hi => hcs_val (i + 1) (Nat.succ_lt_succ hi))
            have hrev_eq : (ch :: accChs).reverse ++ chs' = accChs.reverse ++ (ch :: chs') := by
              simp [List.reverse_cons, List.append_assoc]
            simp only [mergeParityPairBuilders.collect, List.map_cons, List.sum_cons,
              List.length_cons]
            refine ⟨?_, ?_, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
            · rw [hrec.1]; simp [c', ParityPairBuilder.shift]; omega
            · rw [hrec.2.1]; simp; omega
            · intro j hj
              simpa only [hrev_eq] using hrec.2.2.2.2 j hj
  have hres := hcollect children chunks [] [] [] hlen_eq rfl
    (fun i => absurd i.isLt (Nat.not_lt_zero _))
    (fun _ h => by cases h)
    (fun _ hj => absurd hj (Nat.not_lt_zero _)) hvalid
  simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.nil_append] at hres
  let col := mergeParityPairBuilders.collect children [] []
  let baseGates := col.1
  let childWires := col.2
  let baseLen := baseGates.length
  let assigns := allBoolLists childWires.length
  let oppKind := (flipKind topKind)
  let mergedGateFor (a : List Bool) : DagGate n :=
    let ws := (childWires.zip a).flatMap (fun p =>
      match topKind with
      | .or => if p.2 then p.1.2 else p.1.1
      | .and => if p.2 then p.1.1 else p.1.2)
    ⟨oppKind, ws⟩
  have hcw_len : childWires.length = children.length := hres.2.1
  have hlen_total : (mergeParityPairBuilders topKind children).gates.length =
      (children.map (fun c => c.gates.length)).sum + 2 ^ children.length := by
    simp only [mergeParityPairBuilders, List.length_append, List.length_map, allBoolLists_length]
    change baseGates.length + 2 ^ childWires.length = _
    rw [hres.1, hcw_len]
  have hcw_mem_valid : ∀ (a : List Bool) (w : Wire n), w ∈ (mergedGateFor a).inputs →
      w.valid baseLen = true := by
    intro a w hw
    rcases List.mem_flatMap.mp hw with ⟨⟨cw, b⟩, hzip, hw_in⟩
    have hcw_mem : cw ∈ childWires := (List.of_mem_zip hzip).1
    rcases List.mem_iff_getElem.mp hcw_mem with ⟨j, hj, rfl⟩
    have hj_spec := hres.2.2.2.2 j hj
    cases topKind <;> cases b <;> simp at hw_in
    · exact hj_spec.2.1 w hw_in
    · exact hj_spec.1 w hw_in
    · exact hj_spec.1 w hw_in
    · exact hj_spec.2.1 w hw_in
  refine ⟨hlen_total, ?_, ?_, ?_, ?_, ?_⟩
  · intro i w hw
    change w ∈ (baseGates ++ assigns.map mergedGateFor)[i.val].inputs at hw
    by_cases hilt : i.val < baseLen
    · rw [List.getElem_append_left hilt] at hw
      exact hres.2.2.1 ⟨i.val, hilt⟩ w hw
    · have hge : baseLen ≤ i.val := by omega
      rw [List.getElem_append_right hge, List.getElem_map] at hw
      have hv := hcw_mem_valid _ w hw
      cases w with
      | const _ | lit _ => rfl
      | gate idx =>
          have hlt : idx < baseLen := of_decide_eq_true hv
          simp [Wire.valid]; omega
  · intro w hw
    change w ∈ assigns.zipIdx.filterMap _ at hw
    rcases List.mem_filterMap.mp hw with ⟨⟨a, idx⟩, hzm, hfilt⟩
    have hlt := (mem_zipIdx_spec hzm).1
    have hlen_g : (mergeParityPairBuilders topKind children).gates.length =
        baseLen + assigns.length := by
      simp [mergeParityPairBuilders, baseLen, baseGates, assigns, childWires, col]
    rw [hlen_g]
    cases topKind <;>
    · dsimp only at hfilt
      split_ifs at hfilt
      cases hfilt; simp only [Wire.valid, decide_eq_true_eq]
      exact Nat.add_lt_add_left hlt baseLen
  · intro w hw
    change w ∈ assigns.zipIdx.filterMap _ at hw
    rcases List.mem_filterMap.mp hw with ⟨⟨a, idx⟩, hzm, hfilt⟩
    have hlt := (mem_zipIdx_spec hzm).1
    have hlen_g : (mergeParityPairBuilders topKind children).gates.length =
        baseLen + assigns.length := by
      simp [mergeParityPairBuilders, baseLen, baseGates, assigns, childWires, col]
    rw [hlen_g]
    cases topKind <;>
    · dsimp only at hfilt
      split_ifs at hfilt
      cases hfilt; simp only [Wire.valid, decide_eq_true_eq]
      exact Nat.add_lt_add_left hlt baseLen
  · intro d hd
    change d ∈ AC0Dag.depths (baseGates ++ assigns.map mergedGateFor) at hd
    unfold AC0Dag.depths at hd
    rw [List.foldl_append] at hd
    have haux_dep : ∀ (as : List (List Bool)) (ds : List Nat),
        baseLen ≤ ds.length →
        (∀ j, j < baseLen → ds.getD j 0 ≤ h) →
        (∀ d' ∈ ds, d' ≤ h + 1) →
        ∀ d' ∈ (as.map mergedGateFor).foldl (fun a g => a ++ [g.depth a]) ds, d' ≤ h + 1 := by
      intro as
      induction as with
      | nil => intro ds _ _ hall d' hd'; exact hall d' hd'
      | cons a as ih =>
          intro ds hbl hbase hall d' hd'
          simp only [List.map_cons, List.foldl_cons] at hd'
          have hgd_le : (mergedGateFor a).depth ds ≤ h + 1 := by
            have hm : ((mergedGateFor a).inputs).foldl (fun acc w => max acc (w.depth ds)) 0 ≤ h := by
              have haux2 : ∀ (ws : List (Wire n)) (init : Nat), init ≤ h →
                  (∀ w ∈ ws, w.depth ds ≤ h) →
                  ws.foldl (fun acc w => max acc (w.depth ds)) init ≤ h := by
                intro ws; induction ws with
                | nil => intro init hi _; exact hi
                | cons w ws ihw =>
                    intro init hi hws
                    simp only [List.foldl_cons]
                    exact ihw _ (max_le hi (hws w List.mem_cons_self))
                      (fun w' hw' => hws w' (List.mem_cons_of_mem _ hw'))
              apply haux2 _ 0 (Nat.zero_le h)
              intro w hw
              have hv := hcw_mem_valid a w hw
              cases w with
              | const _ | lit _ => exact Nat.zero_le h
              | gate idx => exact hbase idx (of_decide_eq_true hv)
            simp only [DagGate.depth]; omega
          apply ih (ds ++ [(mergedGateFor a).depth ds]) (by simp; omega) _ _ d' hd'
          · intro j hj
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (lt_of_lt_of_le hj hbl)]
            simpa [List.getD_eq_getElem?_getD] using hbase j hj
          · intro x hx
            rcases List.mem_append.mp hx with h1 | h2
            · exact hall x h1
            · simp only [List.mem_singleton] at h2; subst h2; exact hgd_le
    apply haux_dep assigns (AC0Dag.depths baseGates)
      (by unfold AC0Dag.depths; rw [depths_length]; simp [baseLen])
      (fun j hj => by
        have hj' : j < (AC0Dag.depths baseGates).length := by
          unfold AC0Dag.depths; rw [depths_length]; simpa [baseLen] using hj
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
        exact hres.2.2.2.1 _ (List.getElem_mem hj'))
      (fun d' hd' => Nat.le_trans (hres.2.2.2.1 d' hd') (Nat.le_succ h)) d hd
  · intro x
    let baseVals := AC0Dag.evalGates x baseGates []
    have hbv_len : baseVals.length = baseLen := by
      dsimp only [baseVals, baseLen]; rw [evalGates_length]; simp
    have hvals_eq : AC0Dag.evalGates x (baseGates ++ assigns.map mergedGateFor) [] =
        baseVals ++ assigns.map (fun a => (mergedGateFor a).eval x baseVals) := by
      unfold AC0Dag.evalGates
      rw [List.foldl_append]
      have haux_ev : ∀ (as : List (List Bool)) (acc : List Bool),
          (∀ j, j < baseLen → acc.getD j false = baseVals.getD j false) →
          baseLen ≤ acc.length →
          (as.map mergedGateFor).foldl (fun a g => a ++ [g.eval x a]) acc =
          acc ++ as.map (fun a => (mergedGateFor a).eval x baseVals) := by
        intro as
        induction as with
        | nil => intro acc _ _; simp
        | cons a as ih =>
            intro acc hagree hlen_a
            simp only [List.map_cons, List.foldl_cons]
            have hge : (mergedGateFor a).eval x acc = (mergedGateFor a).eval x baseVals := by
              have hwire_eq : ∀ w ∈ (mergedGateFor a).inputs, w.eval x acc = w.eval x baseVals := by
                intro w hw
                have hv := hcw_mem_valid a w hw
                cases w with
                | const _ | lit _ => rfl
                | gate idx => exact hagree idx (of_decide_eq_true hv)
              cases hopp : oppKind with
              | and =>
                  simp only [mergedGateFor, DagGate.eval, hopp]
                  have hcongr : ∀ (ws : List (Wire n)),
                      (∀ w ∈ ws, w.eval x acc = w.eval x baseVals) →
                      ws.all (fun w => w.eval x acc) = ws.all (fun w => w.eval x baseVals) := by
                    intro ws; induction ws with
                    | nil => intro _; rfl
                    | cons w ws ihw =>
                        intro hws; simp only [List.all_cons, hws w List.mem_cons_self]
                        exact congrArg (_ && ·) (ihw (fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')))
                  exact hcongr _ hwire_eq
              | or =>
                  simp only [mergedGateFor, DagGate.eval, hopp]
                  have hcongr : ∀ (ws : List (Wire n)),
                      (∀ w ∈ ws, w.eval x acc = w.eval x baseVals) →
                      ws.any (fun w => w.eval x acc) = ws.any (fun w => w.eval x baseVals) := by
                    intro ws; induction ws with
                    | nil => intro _; rfl
                    | cons w ws ihw =>
                        intro hws; simp only [List.any_cons, hws w List.mem_cons_self]
                        exact congrArg (_ || ·) (ihw (fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')))
                  exact hcongr _ hwire_eq
            rw [hge]
            have hrec := ih (acc ++ [(mergedGateFor a).eval x baseVals]) (fun j hj => by
              simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (lt_of_lt_of_le hj hlen_a)]
              simpa [List.getD_eq_getElem?_getD] using hagree j hj) (by simp; omega)
            rw [hrec, List.append_assoc, List.singleton_append]
      exact haux_ev assigns baseVals (fun _ _ => rfl) (le_of_eq hbv_len.symm)
    let chunkPars : List Bool := chunks.map (fun ch => listParity ch x)
    have hcp_len : chunkPars.length = childWires.length := by
      simp [chunkPars, hcw_len, hlen_eq]
    have hcp_par : boolListParity chunkPars = listParity chunks.flatten x := by
      clear hcollect hres hcw_mem_valid hvals_eq hcp_len hlen_total hcw_len hvalid hlen_eq
      induction chunks with
      | nil => rfl
      | cons ch chs ih =>
          simp only [chunkPars, List.map_cons, boolListParity, List.flatten_cons,
            listParity_append, ih]
    have hcp_mem : chunkPars ∈ assigns :=
      (mem_allBoolLists_iff childWires.length chunkPars).mpr hcp_len
    have hget_val : ∀ (a : List Bool) (idx : Nat), (a, idx) ∈ assigns.zipIdx →
        (AC0Dag.evalGates x (baseGates ++ assigns.map mergedGateFor) []).getD (baseLen + idx) false =
        (mergedGateFor a).eval x baseVals := by
      intro a idx hmem
      rcases mem_zipIdx_spec hmem with ⟨hlt, hget?⟩
      have ha_eq : assigns[idx] = a := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt, hget?])
      rw [hvals_eq, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (hbv_len ▸ Nat.le_add_right baseLen idx),
        hbv_len, Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some, List.getElem_map, ha_eq]
    have hmem_assigns : ∀ {a : List Bool} {idx : Nat}, (a, idx) ∈ assigns.zipIdx → a ∈ assigns := by
      intro a idx hzm
      rcases mem_zipIdx_spec hzm with ⟨hlt, hget?⟩
      have ha_eq : assigns[idx] = a := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt, hget?])
      exact ha_eq ▸ List.getElem_mem hlt
    -- Evaluate `mergedGateFor a` against `chunkPars`
    have hmerged_eval : ∀ a ∈ assigns,
        (mergedGateFor a).eval x baseVals =
          match topKind with
          | .or => decide (chunkPars = a)
          | .and => !(decide (chunkPars = a)) := by
      intro a ha
      have hal : a.length = childWires.length := (mem_allBoolLists_iff childWires.length a).mp ha
      have hcw_eq : ∀ j : Nat, ∀ hj : j < childWires.length,
          (evalWiresKind (flipKind topKind) x baseVals childWires[j].2 = chunkPars[j]'(by omega) ∧
           evalWiresKind (flipKind topKind) x baseVals childWires[j].1 = !(chunkPars[j]'(by omega))) := by
        intro j hj
        have := (hres.2.2.2.2 j hj).2.2 x
        simpa [chunkPars, baseVals] using this
      cases htk : topKind with
      | or =>
          have hopp : oppKind = .and := by simp [oppKind, flipKind, htk]
          simp only [mergedGateFor, DagGate.eval, hopp, htk, List.all_flatMap]
          have hpair : ∀ j : Nat, ∀ hj : j < (childWires.zip a).length,
              let p := (childWires.zip a)[j]
              (if p.2 = true then p.1.2 else p.1.1).all (fun w => w.eval x baseVals) =
              decide (chunkPars[j]'(by simp at hj; omega) = a[j]'(by simp at hj; omega)) := by
            intro j hj
            simp only [List.length_zip, Nat.min_eq_left (le_of_eq hal.symm)] at hj
            simp only [List.getElem_zip]
            have hcw := hcw_eq j hj
            have hflip : (flipKind topKind) = .and := by simp [htk, flipKind]
            rw [hflip] at hcw
            simp only [evalWiresKind] at hcw
            cases hab : a[j]'(by omega) with
            | true => simp [hcw.1]
            | false => simp [hcw.2]
          by_cases heq : chunkPars = a
          · rw [decide_eq_true heq]
            apply List.all_eq_true.mpr
            intro p hp
            rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
            have h := hpair j hj
            have hget_eq : chunkPars[j]'(by simp at hj; omega) = a[j]'(by simp at hj; omega) := by
              simp [heq]
            simpa [hget_eq] using h
          · rw [decide_eq_false heq]
            have hdiff : ∃ j : Nat, ∃ hj : j < childWires.length,
                chunkPars[j]'(by omega) ≠ a[j]'(by omega) := by
              by_contra hall
              push Not at hall
              apply heq
              apply List.ext_getElem (by omega)
              intro j h1 h2; exact hall j (by omega)
            rcases hdiff with ⟨j, hj, hne⟩
            apply List.all_eq_false.mpr
            have hjz : j < (childWires.zip a).length := by simp [hal, hj]
            refine ⟨(childWires.zip a)[j], List.getElem_mem hjz, ?_⟩
            have h := hpair j hjz
            simpa [hne] using h
      | and =>
          have hopp : oppKind = .or := by simp [oppKind, flipKind, htk]
          simp only [mergedGateFor, DagGate.eval, hopp, htk, List.any_flatMap]
          have hpair : ∀ j : Nat, ∀ hj : j < (childWires.zip a).length,
              let p := (childWires.zip a)[j]
              (if p.2 = true then p.1.1 else p.1.2).any (fun w => w.eval x baseVals) =
              !(decide (chunkPars[j]'(by simp at hj; omega) = a[j]'(by simp at hj; omega))) := by
            intro j hj
            simp only [List.length_zip, Nat.min_eq_left (le_of_eq hal.symm)] at hj
            simp only [List.getElem_zip]
            have hcw := hcw_eq j hj
            have hflip : (flipKind topKind) = .or := by simp [htk, flipKind]
            rw [hflip] at hcw
            simp only [evalWiresKind] at hcw
            cases hab : a[j]'(by omega) with
            | true => simp [hcw.2]
            | false => simp [hcw.1]
          by_cases heq : chunkPars = a
          · rw [decide_eq_true heq, Bool.not_true]
            cases h : ((childWires.zip a).any fun p =>
                (if p.2 = true then p.1.1 else p.1.2).any fun w => w.eval x baseVals) with
            | false => rfl
            | true =>
                rcases List.any_eq_true.mp h with ⟨p, hp, hptr⟩
                rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
                have h1 := hpair j hj
                dsimp only at h1
                have hget_eq : chunkPars[j]'(by simp at hj; omega) = a[j]'(by simp at hj; omega) := by
                  simp [heq]
                rw [hget_eq, decide_eq_true rfl, Bool.not_true] at h1
                rw [h1] at hptr
                cases hptr
          · rw [decide_eq_false heq, Bool.not_false]
            have hdiff : ∃ j : Nat, ∃ hj : j < childWires.length,
                chunkPars[j]'(by omega) ≠ a[j]'(by omega) := by
              by_contra hall
              push Not at hall
              apply heq
              apply List.ext_getElem (by omega)
              intro j h1 h2; exact hall j (by omega)
            rcases hdiff with ⟨j, hj, hne⟩
            apply List.any_eq_true.mpr
            have hjz : j < (childWires.zip a).length := by simp [hal, hj]
            refine ⟨(childWires.zip a)[j], List.getElem_mem hjz, ?_⟩
            have h := hpair j hjz
            simpa [hne] using h
    -- Finish matching odd/even outputs exactly as in `buildParityPairBase_spec`
    let mVals := AC0Dag.evalGates x (baseGates ++ assigns.map mergedGateFor) []
    cases htk : topKind with
    | or =>
        have hodd_w : (mergeParityPairBuilders .or children).oddInputs =
            assigns.zipIdx.filterMap (fun p =>
              if boolListParity p.1 then some (Wire.gate (baseLen + p.2)) else none) := rfl
        have heven_w : (mergeParityPairBuilders .or children).evenInputs =
            assigns.zipIdx.filterMap (fun p =>
              if !boolListParity p.1 then some (Wire.gate (baseLen + p.2)) else none) := rfl
        have hmvals_def : AC0Dag.evalGates x (mergeParityPairBuilders .or children).gates [] = mVals := by
          simp [mVals, mergeParityPairBuilders, htk, baseGates, assigns, mergedGateFor, oppKind, col,
            childWires]
        rw [hmvals_def]
        constructor
        · rw [evalWiresKind, hodd_w]
          cases hpar : listParity chunks.flatten x with
          | true =>
              apply List.any_eq_true.mpr
              rcases List.mem_iff_getElem.mp hcp_mem with ⟨idx, hidx, hget⟩
              have hzm : (chunkPars, idx) ∈ assigns.zipIdx := by
                rw [List.mem_zipIdx_iff_getElem?]; simp [hidx, hget]
              have hbp : boolListParity chunkPars = true := by rw [hcp_par, hpar]
              refine ⟨Wire.gate (baseLen + idx),
                List.mem_filterMap.mpr ⟨(chunkPars, idx), hzm, by simp [hbp]⟩, ?_⟩
              simp only [Wire.eval, mVals]
              rw [hget_val chunkPars idx hzm, hmerged_eval chunkPars hcp_mem]
              simp [htk]
          | false =>
              cases h : ((assigns.zipIdx.filterMap fun p =>
                  if boolListParity p.1 = true then some (Wire.gate (baseLen + p.2)) else none).any
                  fun w => w.eval x mVals) with
              | false => rfl
              | true =>
                  rcases List.any_eq_true.mp h with ⟨w, hw, hwtr⟩
                  rcases List.mem_filterMap.mp hw with ⟨⟨a, idx⟩, hzm, hfilt⟩
                  split_ifs at hfilt with hbp
                  cases hfilt
                  have ha_mem := hmem_assigns hzm
                  simp only [Wire.eval, mVals] at hwtr
                  rw [hget_val a idx hzm, hmerged_eval a ha_mem] at hwtr
                  simp only [htk] at hwtr
                  have heq := of_decide_eq_true hwtr
                  rw [← heq, hcp_par, hpar] at hbp; cases hbp
        · rw [evalWiresKind, heven_w]
          cases hpar : listParity chunks.flatten x with
          | false =>
              apply List.any_eq_true.mpr
              rcases List.mem_iff_getElem.mp hcp_mem with ⟨idx, hidx, hget⟩
              have hzm : (chunkPars, idx) ∈ assigns.zipIdx := by
                rw [List.mem_zipIdx_iff_getElem?]; simp [hidx, hget]
              have hbp : boolListParity chunkPars = false := by rw [hcp_par, hpar]
              refine ⟨Wire.gate (baseLen + idx),
                List.mem_filterMap.mpr ⟨(chunkPars, idx), hzm, by simp [hbp]⟩, ?_⟩
              simp only [Wire.eval, mVals]
              rw [hget_val chunkPars idx hzm, hmerged_eval chunkPars hcp_mem]
              simp [htk]
          | true =>
              cases h : ((assigns.zipIdx.filterMap fun p =>
                  if (!boolListParity p.1) = true then some (Wire.gate (baseLen + p.2)) else none).any
                  fun w => w.eval x mVals) with
              | false => rfl
              | true =>
                  rcases List.any_eq_true.mp h with ⟨w, hw, hwtr⟩
                  rcases List.mem_filterMap.mp hw with ⟨⟨a, idx⟩, hzm, hfilt⟩
                  split_ifs at hfilt with hbp
                  cases hfilt
                  have ha_mem := hmem_assigns hzm
                  simp only [Wire.eval, mVals] at hwtr
                  rw [hget_val a idx hzm, hmerged_eval a ha_mem] at hwtr
                  simp only [htk] at hwtr
                  have heq := of_decide_eq_true hwtr
                  rw [← heq, hcp_par, hpar] at hbp; cases hbp
    | and =>
        have hodd_w : (mergeParityPairBuilders .and children).oddInputs =
            assigns.zipIdx.filterMap (fun p =>
              if !boolListParity p.1 then some (Wire.gate (baseLen + p.2)) else none) := rfl
        have heven_w : (mergeParityPairBuilders .and children).evenInputs =
            assigns.zipIdx.filterMap (fun p =>
              if boolListParity p.1 then some (Wire.gate (baseLen + p.2)) else none) := rfl
        have hmvals_def : AC0Dag.evalGates x (mergeParityPairBuilders .and children).gates [] = mVals := by
          simp [mVals, mergeParityPairBuilders, htk, baseGates, assigns, mergedGateFor, oppKind, col,
            childWires]
        rw [hmvals_def]
        constructor
        · rw [evalWiresKind, hodd_w]
          cases hpar : listParity chunks.flatten x with
          | true =>
              apply List.all_eq_true.mpr
              intro w hw
              rcases List.mem_filterMap.mp hw with ⟨⟨a, idx⟩, hzm, hfilt⟩
              split_ifs at hfilt with hbp
              cases hfilt
              have ha_mem := hmem_assigns hzm
              simp only [Wire.eval, mVals]
              rw [hget_val a idx hzm, hmerged_eval a ha_mem]
              simp only [htk]
              have hne : chunkPars ≠ a := by
                intro heq; rw [← heq, hcp_par, hpar] at hbp; cases hbp
              simp [hne]
          | false =>
              apply List.all_eq_false.mpr
              rcases List.mem_iff_getElem.mp hcp_mem with ⟨idx, hidx, hget⟩
              have hzm : (chunkPars, idx) ∈ assigns.zipIdx := by
                rw [List.mem_zipIdx_iff_getElem?]; simp [hidx, hget]
              have hbp : (!boolListParity chunkPars) = true := by rw [hcp_par, hpar]; rfl
              refine ⟨Wire.gate (baseLen + idx),
                List.mem_filterMap.mpr ⟨(chunkPars, idx), hzm, by simp [hbp]⟩, ?_⟩
              simp only [Wire.eval, mVals]
              rw [hget_val chunkPars idx hzm, hmerged_eval chunkPars hcp_mem]
              simp [htk]
        · rw [evalWiresKind, heven_w]
          cases hpar : listParity chunks.flatten x with
          | false =>
              apply List.all_eq_true.mpr
              intro w hw
              rcases List.mem_filterMap.mp hw with ⟨⟨a, idx⟩, hzm, hfilt⟩
              split_ifs at hfilt with hbp
              cases hfilt
              have ha_mem := hmem_assigns hzm
              simp only [Wire.eval, mVals]
              rw [hget_val a idx hzm, hmerged_eval a ha_mem]
              simp only [htk]
              have hne : chunkPars ≠ a := by
                intro heq; rw [← heq, hcp_par, hpar] at hbp; cases hbp
              simp [hne]
          | true =>
              apply List.all_eq_false.mpr
              rcases List.mem_iff_getElem.mp hcp_mem with ⟨idx, hidx, hget⟩
              have hzm : (chunkPars, idx) ∈ assigns.zipIdx := by
                rw [List.mem_zipIdx_iff_getElem?]; simp [hidx, hget]
              have hbp : boolListParity chunkPars = true := by rw [hcp_par, hpar]
              refine ⟨Wire.gate (baseLen + idx),
                List.mem_filterMap.mpr ⟨(chunkPars, idx), hzm, by simp [hbp]⟩, ?_⟩
              simp only [Wire.eval, mVals]
              rw [hget_val chunkPars idx hzm, hmerged_eval chunkPars hcp_mem]
              simp [htk]

/-- Inductive size and validity specification for `buildParityPair`: for `b ≥ 2`, `h ≥ 1`, and
`vs.length ≤ b ^ h`, `buildParityPair b hb h topKind vs` satisfies
`gates.length + 2 ^ b ≤ 2 * b ^ (h - 1) * 2 ^ b` and is valid at depth `h` for `vs`. -/
theorem buildParityPair_spec {n : Nat} (b : Nat) (hb : 2 ≤ b) :
    ∀ (h : Nat) (_hh : 1 ≤ h) (topKind : GateKind) (vs : List (Fin n)),
      vs.length ≤ b ^ h →
      (buildParityPair b hb h topKind vs).gates.length + 2 ^ b ≤ 2 * b ^ (h - 1) * 2 ^ b ∧
      (buildParityPair b hb h topKind vs).ValidFor topKind h vs
  | 0, hh, _, _, _ => absurd hh (by omega)
  | 1, _, topKind, vs, hlen => by
      have hspec := buildParityPairBase_spec topKind vs
      refine ⟨?_, hspec.2⟩
      simp only [buildParityPair, Nat.sub_self, pow_zero, mul_one]
      rw [hspec.1]
      have hpow : 2 ^ vs.length ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by simpa using hlen)
      omega
  | h + 2, _, topKind, vs, hlen => by
      let chunkSize := b ^ (h + 1)
      have hpos : 1 ≤ chunkSize := Nat.one_le_pow (h + 1) b (by omega)
      let chunks := splitChunks chunkSize hpos vs
      rcases splitChunks_spec chunkSize hpos vs with ⟨hflat, hchunk_len, hchunk_cnt⟩
      have hcnt_le_b : chunks.length ≤ b := by
        have hlt : chunks.length * chunkSize < (b + 1) * chunkSize := by
          have hpow : b ^ (h + 2) = b * chunkSize := by
            dsimp only [chunkSize]; rw [Nat.pow_succ']
          have hcc : chunks.length * chunkSize < vs.length + chunkSize := hchunk_cnt
          have : (b + 1) * chunkSize = b * chunkSize + chunkSize := by ring
          omega
        have : chunks.length < b + 1 := Nat.lt_of_mul_lt_mul_right hlt
        omega
      let children := chunks.map (buildParityPair b hb (h + 1) (flipKind topKind))
      have hch_spec : ∀ i : Nat, ∀ hi : i < children.length,
          children[i].gates.length + 2 ^ b ≤ 2 * b ^ h * 2 ^ b ∧
          children[i].ValidFor (flipKind topKind) (h + 1) (chunks[i]'(by simpa [children] using hi)) := by
        intro i hi
        have hi' : i < chunks.length := by simpa [children] using hi
        have hcl := (hchunk_len chunks[i] (List.getElem_mem hi')).2
        have hih := buildParityPair_spec b hb (h + 1) (Nat.succ_pos h) (flipKind topKind) chunks[i] hcl
        simpa [children, Nat.add_sub_cancel] using hih
      have hm := mergeParityPairBuilders_spec topKind chunks children (List.length_map _)
        (fun i hi => (hch_spec i hi).2)
      refine ⟨?_, ?_⟩
      · change (mergeParityPairBuilders topKind children).gates.length + 2 ^ b ≤
          2 * b ^ (h + 1) * 2 ^ b
        rw [hm.1]
        have hsum_le : (children.map (fun c => c.gates.length)).sum + children.length * 2 ^ b ≤
            children.length * (2 * b ^ h * 2 ^ b) := by
          have haux : ∀ (l : List (ParityPairBuilder n)) (M A : Nat),
              (∀ i : Nat, ∀ hi : i < l.length, l[i].gates.length + A ≤ M) →
              (l.map (fun c => c.gates.length)).sum + l.length * A ≤ l.length * M := by
            intro l
            induction l with
            | nil => intro _ _ _; simp
            | cons a ls ih =>
                intro M A hall
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
                have h0 := hall 0 (Nat.zero_lt_succ _)
                simp only [List.getElem_cons_zero] at h0
                have hr := ih M A (fun i hi => by
                  have := hall (i + 1) (Nat.succ_lt_succ hi)
                  simpa only [List.getElem_cons_succ] using this)
                omega
          exact haux children (2 * b ^ h * 2 ^ b) (2 ^ b) (fun i hi => (hch_spec i hi).1)
        have hcl_le : children.length ≤ b := by simpa [children] using hcnt_le_b
        have hpow_c : 2 ^ children.length ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hcl_le
        have hbh_pos : 1 ≤ b ^ h := Nat.one_le_pow h b (by omega)
        have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
        have hpow_b_eq : 2 * b ^ (h + 1) * 2 ^ b = b * (2 * b ^ h * 2 ^ b) := by
          rw [Nat.pow_succ']; ring
        rw [hpow_b_eq]
        by_cases hcl0 : children.length = 0
        · have hnil : children = [] := List.eq_nil_of_length_eq_zero hcl0
          rw [hnil]; simp only [List.map_nil, List.sum_nil, List.length_nil, pow_zero]
          have h3 : 2 ≤ b * (2 * b ^ h) := by nlinarith
          have h4 : 2 * 2 ^ b ≤ b * (2 * b ^ h) * 2 ^ b := Nat.mul_le_mul_right (2 ^ b) h3
          have h5 : b * (2 * b ^ h) * 2 ^ b = b * (2 * b ^ h * 2 ^ b) := by ring
          omega
        · have hc_ge1 : 1 ≤ children.length := by omega
          have hcl_diff : (b - children.length) * (2 * b ^ h * 2 ^ b) +
              children.length * (2 * b ^ h * 2 ^ b) = b * (2 * b ^ h * 2 ^ b) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hcl_le]
          have hrem : 2 * 2 ^ b ≤
              (b - children.length) * (2 * b ^ h * 2 ^ b) + children.length * 2 ^ b := by
            by_cases hcb : children.length = b
            · rw [hcb]
              have h2b : 2 * 2 ^ b ≤ b * 2 ^ b := Nat.mul_le_mul_right (2 ^ b) hb
              omega
            · have hpos_diff : 1 ≤ b - children.length := by omega
              have h1 : 2 * 2 ^ b ≤ 1 * (2 * b ^ h * 2 ^ b) := by nlinarith
              have h2 : 1 * (2 * b ^ h * 2 ^ b) ≤ (b - children.length) * (2 * b ^ h * 2 ^ b) :=
                Nat.mul_le_mul_right _ hpos_diff
              omega
          omega
      · change (mergeParityPairBuilders topKind children).ValidFor topKind (h + 2) vs
        exact hflat ▸ hm.2

/-- Closes an open-top gate pool by appending one top `topKind` gate over `wires`. -/
def closeParityBuilder {n : Nat} (topKind : GateKind) (gates : List (DagGate n))
    (wires : List (Wire n)) : AC0Dag n :=
  { gates := gates ++ [⟨topKind, wires⟩], output := Wire.gate gates.length }

/-- Correctness, well-formedness, size, and depth of `closeParityBuilder`. -/
theorem closeParityBuilder_spec {n h : Nat} (topKind : GateKind) (gates : List (DagGate n))
    (wires : List (Wire n))
    (hwfG : ∀ i : Fin gates.length, ∀ w ∈ gates[i.val].inputs, w.valid i.val = true)
    (hwfW : ∀ w ∈ wires, w.valid gates.length = true)
    (hdepG : ∀ d ∈ AC0Dag.depths gates, d ≤ h) :
    (closeParityBuilder topKind gates wires).WellFormed ∧
    (closeParityBuilder topKind gates wires).size = gates.length + 1 ∧
    (closeParityBuilder topKind gates wires).depth ≤ h + 1 ∧
    ∀ x, (closeParityBuilder topKind gates wires).eval x =
      evalWiresKind topKind x (AC0Dag.evalGates x gates []) wires := by
  refine ⟨?_, by simp [AC0Dag.size, closeParityBuilder], ?_, ?_⟩
  · refine ⟨by simp [closeParityBuilder, Wire.valid], fun i w hw => ?_⟩
    simp only [closeParityBuilder] at hw
    by_cases hilt : i.val < gates.length
    · rw [List.getElem_append_left hilt] at hw
      exact hwfG ⟨i.val, hilt⟩ w hw
    · have hieq : i.val = gates.length := by
        have := i.isLt; simp [closeParityBuilder] at this; omega
      rw [List.getElem_append_right (by omega)] at hw
      simp only [hieq, Nat.sub_self, List.getElem_cons_zero] at hw
      rw [hieq]
      exact hwfW w hw
  · unfold AC0Dag.depth AC0Dag.depths closeParityBuilder
    dsimp only
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have htop_le : (DagGate.mk topKind wires).depth (AC0Dag.depths gates) ≤ h + 1 := by
      have haux : ∀ (ws : List (Wire n)) (init : Nat), init ≤ h →
          (∀ w ∈ ws, w.depth (AC0Dag.depths gates) ≤ h) →
          ws.foldl (fun acc w => max acc (w.depth (AC0Dag.depths gates))) init ≤ h := by
        intro ws; induction ws with
        | nil => intro init hi _; exact hi
        | cons w ws ih =>
            intro init hi hall
            simp only [List.foldl_cons]
            exact ih _ (max_le hi (hall w List.mem_cons_self))
              (fun w' hw' => hall w' (List.mem_cons_of_mem _ hw'))
      have hm := haux wires 0 (Nat.zero_le h) (fun w hw => by
        have hv := hwfW w hw
        cases w with
        | const _ | lit _ => exact Nat.zero_le h
        | gate idx =>
            have hidx : idx < (AC0Dag.depths gates).length := by
              unfold AC0Dag.depths; rw [depths_length]; simp [of_decide_eq_true hv]
            simp only [Wire.depth, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hidx, Option.getD_some]
            exact hdepG _ (List.getElem_mem hidx))
      simp only [DagGate.depth]; omega
    have hfold_le : ∀ (l : List Nat) (init : Nat), init ≤ h + 1 → (∀ a ∈ l, a ≤ h + 1) →
        l.foldl max init ≤ h + 1 := by
      intro l; induction l with
      | nil => intro init hi _; exact hi
      | cons a ls ih =>
          intro init hi hall
          simp only [List.foldl_cons]
          exact ih _ (max_le hi (hall a List.mem_cons_self))
            (fun b hb => hall b (List.mem_cons_of_mem _ hb))
    apply hfold_le _ 0 (Nat.zero_le _)
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · exact Nat.le_trans (hdepG d h1) (Nat.le_succ h)
    · simp only [List.mem_singleton] at h2; subst h2; exact htop_le
  · intro x
    unfold AC0Dag.eval AC0Dag.evalGates closeParityBuilder
    dsimp only
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlen : (AC0Dag.evalGates x gates []).length = gates.length := by
      rw [evalGates_length]; simp
    simp only [Wire.eval, List.getD_eq_getElem?_getD]
    change (AC0Dag.evalGates x gates [] ++
      [(DagGate.mk topKind wires).eval x (AC0Dag.evalGates x gates [])])[gates.length]?.getD false = _
    rw [List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
    cases topKind <;> rfl

/-- **Exact Depth-`d` `AC⁰` Upper Bound for `PARITY_n` (`parity_ac0_exact_upper_bound`)**:
For every `d ≥ 2`, `b ≥ 2`, and `n ≤ b ^ (d - 1)`, there exists an explicit well-formed depth-`d`
`AC⁰` DAG `C : AC0Dag n` computing `PARITY_n` EXACTLY with size
`C.size ≤ 2 * b ^ (d - 2) * 2 ^ b + 1` (setting `b = ⌈n^{1 / (d - 1)}⌉` gives
`O(n · 2^{n^{1 / (d - 1)}})`). -/
theorem parity_ac0_exact_upper_bound {n d b : Nat} (hd : 2 ≤ d) (hb : 2 ≤ b)
    (hn : n ≤ b ^ (d - 1)) :
    ∃ C : AC0Dag n,
      C.WellFormed ∧
      C.depth ≤ d ∧
      C.size ≤ 2 * b ^ (d - 2) * 2 ^ b + 1 ∧
      ∀ x : Fin n → Bool, C.eval x = parityFn x := by
  let B := buildParityPair b hb (d - 1) .or (List.finRange n)
  have hB := buildParityPair_spec b hb (d - 1) (by omega) .or (List.finRange n)
    (by simpa using hn)
  let C := closeParityBuilder .or B.gates B.oddInputs
  have hC := closeParityBuilder_spec .or B.gates B.oddInputs hB.2.1 hB.2.2.2.1 hB.2.2.2.2.1
  refine ⟨C, hC.1, ?_, ?_, fun x => ?_⟩
  · have : d - 1 + 1 = d := by omega
    rw [← this]; exact hC.2.2.1
  · have hsub : d - 1 - 1 = d - 2 := by omega
    have h1 : B.gates.length + 2 ^ b ≤ 2 * b ^ (d - 2) * 2 ^ b := by
      have := hB.1; rw [hsub] at this; exact this
    calc
      C.size = B.gates.length + 1 := hC.2.1
      _ ≤ 2 * b ^ (d - 2) * 2 ^ b + 1 :=
          Nat.add_le_add_right (le_trans (Nat.le_add_right _ _) h1) 1
  · rw [hC.2.2.2 x, (hB.2.2.2.2.2 x).1, listParity_finRange]

/-- Exact correlation calculation for the block-AND-of-even-parities circuit: if `chunks` partitions
`List.finRange n` into `r ≥ 1` nonempty blocks, then `f(x) = ∀ ch ∈ chunks, ¬listParity ch x`
satisfies `corr f parityFn = -(1 / 2) ^ (r - 1)`. -/
private theorem block_and_even_parity_corr {n : Nat} (chunks : List (List (Fin n)))
    (hr : 1 ≤ chunks.length)
    (hflat : chunks.flatten = List.finRange n)
    (hnonempty : ∀ ch ∈ chunks, 1 ≤ ch.length) :
    corr (fun x => chunks.all (fun ch => !(listParity ch x))) parityFn =
      -((1 / 2 : ℚ) ^ (chunks.length - 1)) := by
  let r := chunks.length
  -- Extract the first element (pivot) of each nonempty chunk
  let pivot : Fin r → Fin n := fun j =>
    chunks[j.val][0]'(hnonempty chunks[j.val] (List.getElem_mem j.isLt))
  have hnd_flat : chunks.flatten.Nodup := hflat ▸ List.nodup_finRange n
  -- Pairwise disjointness and individual nodup of chunks
  have hchunks_nd : ∀ (l : List (List (Fin n))), l.flatten.Nodup →
      (∀ i : Nat, ∀ hi : i < l.length, l[i].Nodup) ∧
      (∀ i j : Nat, ∀ hi : i < l.length, ∀ hj : j < l.length, i ≠ j →
        ∀ v ∈ l[i], v ∉ l[j]) := by
    intro l
    induction l with
    | nil =>
        intro _
        exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _),
          fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | cons a ls ih =>
        intro hnd
        rw [List.flatten_cons, List.nodup_append] at hnd
        rcases ih hnd.2.1 with ⟨ih1, ih2⟩
        refine ⟨fun i hi => ?_, fun i j hi hj hne v hvi hvj => ?_⟩
        · cases i with
          | zero => exact hnd.1
          | succ i' => exact ih1 i' (Nat.lt_of_succ_lt_succ hi)
        · cases i with
          | zero =>
              cases j with
              | zero => exact absurd rfl hne
              | succ j' =>
                  have hvflat : v ∈ ls.flatten :=
                    List.mem_flatten.mpr ⟨ls[j']'(Nat.lt_of_succ_lt_succ hj),
                      List.getElem_mem _, hvj⟩
                  exact hnd.2.2 v hvi v hvflat rfl
          | succ i' =>
              cases j with
              | zero =>
                  have hvflat : v ∈ ls.flatten :=
                    List.mem_flatten.mpr ⟨ls[i']'(Nat.lt_of_succ_lt_succ hi),
                      List.getElem_mem _, hvi⟩
                  exact hnd.2.2 v hvj v hvflat rfl
              | succ j' =>
                  exact ih2 i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                    (by omega) v hvi hvj
  rcases hchunks_nd chunks hnd_flat with ⟨hch_nd, hch_disj⟩
  have hpivot_inj : Function.Injective pivot := by
    intro j₁ j₂ heq
    by_contra hne
    have hne_val : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
    have hm1 : pivot j₁ ∈ chunks[j₁.val] := List.getElem_mem _
    have hm2 : pivot j₂ ∈ chunks[j₂.val] := List.getElem_mem _
    exact hch_disj j₁.val j₂.val j₁.isLt j₂.isLt hne_val (pivot j₁) hm1 (heq ▸ hm2)
  have hpivot_not_tail : ∀ (j k : Fin r), pivot k ∉ chunks[j.val].tail := by
    intro j k hm
    by_cases hjk : j = k
    · subst hjk
      have hnd := hch_nd j.val j.isLt
      cases hch : chunks[j.val] with
      | nil =>
          have := hnonempty chunks[j.val] (List.getElem_mem j.isLt)
          rw [hch] at this; simp at this
      | cons a tl =>
          rw [hch, List.nodup_cons] at hnd
          rw [hch] at hm
          have hp_eq : pivot j = a := by simp [pivot, hch]
          rw [hp_eq] at hm
          exact hnd.1 hm
    · have hne : k.val ≠ j.val := fun h => hjk (Fin.ext h.symm)
      exact hch_disj k.val j.val k.isLt j.isLt hne (pivot k) (List.getElem_mem _)
        (List.mem_of_mem_tail hm)
  -- Define pivot set `P : Finset (Fin n)` of cardinality `r`
  let P : Finset (Fin n) := Finset.univ.image pivot
  have hP_card : P.card = r := by
    rw [Finset.card_image_of_injective _ hpivot_inj, Finset.card_univ, Fintype.card_fin]
  have hr_le_n : r ≤ n := by
    rw [← hP_card]
    simpa [Fintype.card_fin] using Finset.card_le_univ P
  -- Define involution `ψ : (Fin n → Bool) → (Fin n → Bool)` shifting each pivot by its chunk tail
  let tailPar (j : Fin r) (x : Fin n → Bool) : Bool := listParity chunks[j.val].tail x
  let ψ (x : Fin n → Bool) : Fin n → Bool := fun v =>
    if hv : ∃ j : Fin r, pivot j = v then
      xor (x v) (tailPar (Classical.choose hv) x)
    else
      x v
  have hψ_nonpivot : ∀ (x : Fin n → Bool) (v : Fin n), (∀ j : Fin r, pivot j ≠ v) → ψ x v = x v := by
    intro x v hne
    dsimp only [ψ]
    have hnot : ¬ ∃ j : Fin r, pivot j = v := by rintro ⟨j, hj⟩; exact hne j hj
    simp only [hnot, ↓reduceDIte]
  have hψ_pivot : ∀ (x : Fin n → Bool) (j : Fin r),
      ψ x (pivot j) = xor (x (pivot j)) (tailPar j x) := by
    intro x j
    dsimp only [ψ]
    have hex : ∃ k : Fin r, pivot k = pivot j := ⟨j, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hch : Classical.choose hex = j := hpivot_inj (Classical.choose_spec hex)
    rw [hch]
  have hψ_tailPar : ∀ (x : Fin n → Bool) (j : Fin r), tailPar j (ψ x) = tailPar j x := by
    intro x j
    dsimp only [tailPar]
    have haux : ∀ (l : List (Fin n)), (∀ v ∈ l, ∀ k : Fin r, pivot k ≠ v) →
        listParity l (ψ x) = listParity l x := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons v vs ih =>
          intro hall
          rw [listParity_cons, listParity_cons,
            hψ_nonpivot x v (hall v List.mem_cons_self),
            ih (fun w hw => hall w (List.mem_cons_of_mem _ hw))]
    exact haux chunks[j.val].tail (fun v hv k heq => hpivot_not_tail j k (heq ▸ hv))
  have hψ_invol : ∀ x : Fin n → Bool, ψ (ψ x) = x := by
    intro x
    funext v
    by_cases hv : ∃ j : Fin r, pivot j = v
    · rcases hv with ⟨j, rfl⟩
      rw [hψ_pivot, hψ_pivot, hψ_tailPar, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · push Not at hv
      rw [hψ_nonpivot (ψ x) v hv, hψ_nonpivot x v hv]
  have hψ_chunkPar : ∀ (x : Fin n → Bool) (j : Fin r),
      listParity chunks[j.val] (ψ x) = x (pivot j) := by
    intro x j
    cases hch : chunks[j.val] with
    | nil =>
        have := hnonempty chunks[j.val] (List.getElem_mem j.isLt)
        rw [hch] at this; simp at this
    | cons a tl =>
        have hp_eq : pivot j = a := by simp [pivot, hch]
        have htp_eq : tailPar j x = listParity tl x := by simp [tailPar, hch]
        have htp_ψ : listParity tl (ψ x) = listParity tl x := by
          have := hψ_tailPar x j; simpa [tailPar, hch] using this
        rw [listParity_cons, ← hp_eq, hψ_pivot, htp_ψ, htp_eq, Bool.xor_assoc, Bool.xor_self,
          Bool.xor_false]
  -- Under `ψ`, `f(ψ x)` is `∀ v ∈ P, x v = false` and `parityFn (ψ x)` is `parityOn P x`
  have hψ_f : ∀ x : Fin n → Bool,
      chunks.all (fun ch => !(listParity ch (ψ x))) =
      decide (∀ v ∈ P, x v = false) := by
    intro x
    by_cases hall : ∀ v ∈ P, x v = false
    · rw [decide_eq_true hall]
      apply List.all_eq_true.mpr
      intro ch hch
      rcases List.mem_iff_getElem.mp hch with ⟨j, hj, rfl⟩
      rw [hψ_chunkPar x ⟨j, hj⟩]
      have h0 : x (pivot ⟨j, hj⟩) = false := hall _ (Finset.mem_image_of_mem pivot (Finset.mem_univ _))
      simp [h0]
    · rw [decide_eq_false hall]
      push Not at hall
      rcases hall with ⟨v, hvP, hxv⟩
      rcases Finset.mem_image.mp hvP with ⟨j, _, rfl⟩
      apply List.all_eq_false.mpr
      refine ⟨chunks[j.val], List.getElem_mem j.isLt, ?_⟩
      rw [hψ_chunkPar x j]
      cases h : x (pivot j) <;> simp_all
  have hψ_par : ∀ x : Fin n → Bool, parityFn (ψ x) = parityOn P x := by
    intro x
    rw [← listParity_finRange, ← hflat]
    have hfl_par : ∀ (l : List (List (Fin n))),
        listParity l.flatten (ψ x) = (l.map (fun ch => listParity ch (ψ x))).foldl xor false := by
      intro l
      induction l with
      | nil => rfl
      | cons ch rest ih =>
          simp only [List.flatten_cons, listParity_append, List.map_cons, List.foldl_cons,
            Bool.false_xor]
          have hsh : ∀ (bs : List Bool) (init : Bool),
              bs.foldl xor init = xor init (bs.foldl xor false) := by
            intro bs; induction bs with
            | nil => intro init; simp
            | cons b bs ihb =>
                intro init
                simp only [List.foldl_cons, Bool.false_xor]
                rw [ihb (xor init b), ihb b, Bool.xor_assoc]
          rw [hsh, ih]
    rw [hfl_par chunks]
    -- Compare `(chunks.map (fun ch => listParity ch (ψ x))).foldl xor false` with `parityOn P x`
    -- Both are the XOR of `x v` over all `v ∈ P` (since `chunks[j]` evaluates to `x (pivot j)`)!
    have hmap_eq : chunks.map (fun ch => listParity ch (ψ x)) =
        (List.finRange r).map (fun j => x (pivot j)) := by
      apply List.ext_getElem
      · simp [r]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_finRange]
        exact hψ_chunkPar x ⟨i, by simpa [r] using h1⟩
    rw [hmap_eq]
    have hfold_finset : ∀ (l : List (Fin n)), l.Nodup →
        (l.map x).foldl xor false =
        (List.finRange n).foldl (fun acc i => if i ∈ l then xor acc (x i) else acc) false := by
      intro l
      induction l with
      | nil =>
          intro _
          have hzero : ∀ (ks : List (Fin n)) (init : Bool),
              ks.foldl (fun acc i => if i ∈ ([] : List (Fin n)) then xor acc (x i) else acc) init =
              init := by
            intro ks; induction ks with
            | nil => intro _; rfl
            | cons _ ks ihk => intro init; simp only [List.foldl_cons, List.not_mem_nil, ↓reduceIte]; exact ihk init
          exact (hzero (List.finRange n) false).symm
      | cons v vs ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.foldl_cons, Bool.false_xor]
          have hsh : ∀ (bs : List Bool) (init : Bool),
              bs.foldl xor init = xor init (bs.foldl xor false) := by
            intro bs; induction bs with
            | nil => intro init; simp
            | cons b bs ihb =>
                intro init; simp only [List.foldl_cons, Bool.false_xor]
                rw [ihb (xor init b), ihb b, Bool.xor_assoc]
          rw [hsh, ih hnd.2]
          -- Show adding `v ∉ vs` to the filter XORs `x v` into the `List.finRange n` fold
          have hadd : ∀ (ks : List (Fin n)) (init : Bool), ks.Nodup →
              ks.foldl (fun acc i => if i ∈ v :: vs then xor acc (x i) else acc) init =
              if v ∈ ks then
                xor (x v) (ks.foldl (fun acc i => if i ∈ vs then xor acc (x i) else acc) init)
              else
                ks.foldl (fun acc i => if i ∈ vs then xor acc (x i) else acc) init := by
            intro ks
            induction ks with
            | nil => intro init _; simp
            | cons a ks ihk =>
                intro init hnd_k
                rw [List.nodup_cons] at hnd_k
                simp only [List.foldl_cons]
                by_cases hva : v = a
                · subst hva
                  have hm1 : v ∈ v :: vs := List.mem_cons_self
                  have hm2 : v ∈ v :: ks := List.mem_cons_self
                  simp only [hm1, hm2, hnd.1, ↓reduceIte]
                  rw [ihk _ hnd_k.2]
                  simp only [hnd_k.1, ↓reduceIte]
                  have hsh2 : ∀ (ls : List (Fin n)) (b₀ : Bool),
                      ls.foldl (fun acc i => if i ∈ vs then xor acc (x i) else acc) b₀ =
                      xor b₀ (ls.foldl (fun acc i => if i ∈ vs then xor acc (x i) else acc) false) := by
                    intro ls; induction ls with
                    | nil => intro _; simp
                    | cons u us ihu =>
                        intro b₀; simp only [List.foldl_cons]
                        split_ifs
                        · rw [ihu (xor b₀ (x u)), ihu (xor false (x u)), Bool.false_xor, Bool.xor_assoc]
                        · exact ihu b₀
                  rw [hsh2 ks (xor init (x v)), hsh2 ks init]
                  cases init <;> cases x v <;>
                    cases ks.foldl (fun acc i => if i ∈ vs then xor acc (x i) else acc) false <;> rfl
                · have hav : a ≠ v := fun h => hva h.symm
                  have hiff1 : (a ∈ v :: vs) ↔ (a ∈ vs) := by simp [hav]
                  have hiff2 : (v ∈ a :: ks) ↔ (v ∈ ks) := by simp [hva]
                  simp only [hiff1, hiff2]
                  exact ihk _ hnd_k.2
          have := hadd (List.finRange n) false (List.nodup_finRange n)
          simp only [List.mem_finRange, ↓reduceIte] at this
          exact this.symm
    let pList := (List.finRange r).map pivot
    have hpList_nd : pList.Nodup :=
      List.Nodup.map hpivot_inj (List.nodup_finRange r)
    have hmap2 : (List.finRange r).map (fun j => x (pivot j)) = pList.map x := by
      simp [pList, List.map_map, Function.comp_def]
    rw [hmap2, hfold_finset pList hpList_nd]
    unfold parityOn
    congr 1; funext acc i
    have hiff : i ∈ pList ↔ i ∈ P := by
      simp [pList, P]
    by_cases hi : i ∈ P
    · simp [hi, hiff.mpr hi]
    · simp [hi, mt hiff.mp hi]
  -- Now re-index the correlation sum via the involution `ψ`!
  unfold corr
  have hreidx :
      ∑ x : Fin n → Bool, chi (xor (chunks.all (fun ch => !(listParity ch x))) (parityFn x)) =
      ∑ x : Fin n → Bool, chi (xor (decide (∀ v ∈ P, x v = false)) (parityOn P x)) := by
    have hbij :
        ∑ x : Fin n → Bool, chi (xor (chunks.all (fun ch => !(listParity ch x))) (parityFn x)) =
        ∑ x : Fin n → Bool,
          chi (xor (chunks.all (fun ch => !(listParity ch (ψ x)))) (parityFn (ψ x))) := by
      symm
      apply Finset.sum_bij (fun x _ => ψ x)
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ h
        have := congrArg ψ h; rwa [hψ_invol, hψ_invol] at this
      · intro y _; exact ⟨ψ y, Finset.mem_univ _, hψ_invol y⟩
      · intro _ _; rfl
    rw [hbij]
    apply Finset.sum_congr rfl; intro x _
    rw [hψ_f x, hψ_par x]
  rw [hreidx]
  -- Compare with `∑ x, chi (parityOn P x) = 0`: every `x` with `∀ v ∈ P, x v = false` flips `+1` to `-1`!
  have hpar0 : ∑ x : Fin n → Bool, chi (parityOn P x) = 0 := by
    have hz := dt_parityOn_corr_zero P (DT.leaf false) (by simp [DT.depth, hP_card]; omega)
    unfold corr at hz
    have h2 : (2 : ℚ) ^ n ≠ 0 := by positivity
    have hq := (div_eq_zero_iff.mp hz).resolve_right h2
    simpa [DT.eval] using hq
  have hdiff :
      ∑ x : Fin n → Bool, chi (xor (decide (∀ v ∈ P, x v = false)) (parityOn P x)) =
      (∑ x : Fin n → Bool, chi (parityOn P x)) -
        2 * ((Finset.univ.filter (fun x : Fin n → Bool => ∀ v ∈ P, x v = false)).card : ℚ) := by
    have hpt : ∀ x : Fin n → Bool,
        chi (xor (decide (∀ v ∈ P, x v = false)) (parityOn P x)) =
        chi (parityOn P x) - (if ∀ v ∈ P, x v = false then (2 : ℚ) else 0) := by
      intro x
      by_cases h0 : ∀ v ∈ P, x v = false
      · have hp0 : parityOn P x = false := by
          unfold parityOn
          have haux : ∀ (l : List (Fin n)) (init : Bool),
              l.foldl (fun acc i => if i ∈ P then xor acc (x i) else acc) init = init := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a ls ih =>
                intro init; simp only [List.foldl_cons]
                split_ifs with ha
                · rw [h0 a ha, Bool.xor_false]; exact ih init
                · exact ih init
          exact haux (List.finRange n) false
        rw [show decide (∀ v ∈ P, x v = false) = true from decide_eq_true h0, hp0]
        split_ifs
        simp [chi]; norm_num
      · rw [show decide (∀ v ∈ P, x v = false) = false from decide_eq_false h0]
        split_ifs
        simp
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const,
      Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    ring
  -- Count `|{x : Fin n → Bool | ∀ v ∈ P, x v = false}| = 2 ^ (n - r)`
  have hcard_zero :
      (Finset.univ.filter (fun x : Fin n → Bool => ∀ v ∈ P, x v = false)).card = 2 ^ (n - r) := by
    let S := Finset.univ.filter (fun x : Fin n → Bool => ∀ v ∈ P, x v = false)
    let Q := Finset.univ \ P
    have hQ_card : Q.card = n - r := by
      dsimp only [Q]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hP_card]
    let e : {x : Fin n → Bool // x ∈ S} ≃ (Q → Bool) :=
      { toFun := fun x i => x.1 i.1
        invFun := fun f =>
          ⟨fun v => if hv : v ∈ Q then f ⟨v, hv⟩ else false, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            intro v hvP
            have hvQ : v ∉ Q := by simp [Q, hvP]
            simp [hvQ]⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext; funext v
          by_cases hvQ : v ∈ Q
          · simp [hvQ]
          · have hvP : v ∈ P := by
              by_contra hnot; exact hvQ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
            have hx0 : x v = false := (Finset.mem_filter.mp hx).2 v hvP
            simp [hvQ, hx0]
        right_inv := fun f => by
          funext ⟨v, hvQ⟩; simp [hvQ] }
    have hc := Fintype.card_congr e
    simp only [Fintype.card_coe, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, Fintype.card_coe, hQ_card] at hc
    exact hc
  rw [hdiff, hpar0, hcard_zero, zero_sub]
  push_cast
  have hpow_split : (2 : ℚ) ^ n = (2 : ℚ) ^ (n - r) * (2 : ℚ) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hr_le_n]
  have hpow_r : (2 : ℚ) ^ r = 2 * (2 : ℚ) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  rw [hpow_split, hpow_r]
  have h2nr : (2 : ℚ) ^ (n - r) ≠ 0 := by positivity
  have h2r1 : (2 : ℚ) ^ (r - 1) ≠ 0 := by positivity
  rw [one_div_pow]
  field_simp
  rfl

/-- **Matching Correlation Upper Bound (`parity_ac0_matching_correlation_upper_bound`)**:
For every `n ≥ 1`, `d ≥ 2`, and `b ≥ 2`, partitioning the `n` inputs into `r` blocks of size
`≤ b ^ (d - 1)` (so `r * b ^ (d - 1) < n + b ^ (d - 1)`) and merging the top `AND` layer of
depth-`d` even-parity circuits produces an explicit well-formed depth-`d` `AC⁰` DAG `C : AC0Dag n`
with size `C.size ≤ 2 * r * b ^ (d - 2) * 2 ^ b + 1` achieving **exact correlation magnitude**
`|corr C.eval parityFn| = (1 / 2) ^ (r - 1) = 2^{-Θ(n / b^{d - 1})}`. -/
theorem parity_ac0_matching_correlation_upper_bound {n d b : Nat} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hb : 2 ≤ b) :
    let m := b ^ (d - 1)
    let r := (n + m - 1) / m
    ∃ C : AC0Dag n,
      C.WellFormed ∧
      C.depth ≤ d ∧
      C.size ≤ 2 * r * b ^ (d - 2) * 2 ^ b + 1 ∧
      |corr C.eval parityFn| = (1 / 2 : ℚ) ^ (r - 1) := by
  intro m r
  have hm_pos : 1 ≤ m := Nat.one_le_pow (d - 1) b (by omega)
  let chunks := splitChunks m hm_pos (List.finRange n)
  rcases splitChunks_spec m hm_pos (List.finRange n) with ⟨hflat, hch_len, hch_cnt⟩
  simp only [List.length_finRange] at hch_cnt
  -- Prove `chunks.length = r` (Wait: `chunks.length ≤ r` and `r ≤ chunks.length`!)
  have hr_eq : chunks.length = r := by
    have hlb : n ≤ chunks.length * m := by
      have hlen_flat : (chunks.flatten).length = n := by rw [hflat, List.length_finRange]
      have haux : ∀ (l : List (List (Fin n))), (∀ c ∈ l, c.length ≤ m) →
          l.flatten.length ≤ l.length * m := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons c cs ih =>
            intro hall
            simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
            have h0 := hall c List.mem_cons_self
            have hr' := ih (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc'))
            omega
      calc
        n = chunks.flatten.length := hlen_flat.symm
        _ ≤ chunks.length * m := haux chunks (fun c hc => (hch_len c hc).2)
    have hch_cnt' : chunks.length * m < n + m := hch_cnt
    have hlt1 : chunks.length * m ≤ n + m - 1 := by omega
    have hlt2 : n + m - 1 < (chunks.length + 1) * m := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    dsimp only [r]
    have hge : chunks.length ≤ (n + m - 1) / m := (Nat.le_div_iff_mul_le hm_pos).mpr hlt1
    have hlt : (n + m - 1) / m < chunks.length + 1 := (Nat.div_lt_iff_lt_mul hm_pos).mpr hlt2
    omega
  have hr_pos : 1 ≤ chunks.length := by
    have hflat' : chunks.flatten = List.finRange n := hflat
    cases h : chunks with
    | nil => rw [h] at hflat'; have := congrArg List.length hflat'; simp at this; omega
    | cons _ _ => simp
  -- Build open-top `.and` parity pair builders for each chunk (all gates of depth `≤ d - 1`)
  let children := chunks.map (buildParityPair b hb (d - 1) .and)
  have hch_spec : ∀ i : Nat, ∀ hi : i < children.length,
      children[i].gates.length + 2 ^ b ≤ 2 * b ^ (d - 2) * 2 ^ b ∧
      children[i].ValidFor .and (d - 1) (chunks[i]'(by simpa [children] using hi)) := by
    intro i hi
    have hi' : i < chunks.length := by simpa [children] using hi
    have hcl := (hch_len chunks[i] (List.getElem_mem hi')).2
    have hspec := buildParityPair_spec b hb (d - 1) (by omega) .and chunks[i] hcl
    have hsub : d - 1 - 1 = d - 2 := by omega
    simpa [children, hsub] using hspec
  -- Collect child gate pools and merge all `.evenInputs` into a SINGLE top `.and` gate!
  let col := mergeParityPairBuilders.collect children [] []
  let baseGates := col.1
  let childWires := col.2
  let mergedEvenWires := childWires.flatMap Prod.fst
  let C := closeParityBuilder .and baseGates mergedEvenWires
  -- Reuse the collector invariant by invoking `mergeParityPairBuilders_spec`? Even cleaner: prove
  -- the 30-line collector lemma for `.or` (`(flipKind topKind) = .and`)!
  have hcol_spec :
      baseGates.length = (children.map (fun c => c.gates.length)).sum ∧
      childWires.length = children.length ∧
      (∀ i : Fin baseGates.length, ∀ w ∈ baseGates[i.val].inputs, w.valid i.val = true) ∧
      (∀ d' ∈ AC0Dag.depths baseGates, d' ≤ d - 1) ∧
      (∀ j : Nat, ∀ hj : j < childWires.length,
        (∀ w ∈ childWires[j].1, w.valid baseGates.length = true) ∧
        (∀ x, evalWiresKind .and x (AC0Dag.evalGates x baseGates []) childWires[j].1 =
              !(listParity (chunks[j]'(by
                have hcl : childWires.length = chunks.length := by
                  have h1 := mergeParityPairBuilders_collect_len children [] []
                  simpa [childWires, col, children] using h1
                omega)) x))) := by
    have hrec : ∀ (cs : List (ParityPairBuilder n)) (chs : List (List (Fin n)))
        (accG : List (DagGate n)) (accW : List (List (Wire n) × List (Wire n)))
        (accChs : List (List (Fin n))),
        ∀ (hlen : cs.length = chs.length) (hacc_len : accW.length = accChs.length),
        (∀ i : Fin accG.length, ∀ w ∈ accG[i.val].inputs, w.valid i.val = true) →
        (∀ d' ∈ AC0Dag.depths accG, d' ≤ d - 1) →
        (∀ j : Nat, ∀ hj : j < accW.length,
          (∀ w ∈ accW[j].1, w.valid accG.length = true) ∧
          (∀ x, evalWiresKind .and x (AC0Dag.evalGates x accG []) accW[j].1 =
                !(listParity (accChs[j]'(by omega)) x))) →
        (∀ i : Nat, ∀ hi : i < cs.length,
          cs[i].ValidFor .and (d - 1) (chs[i]'(by omega))) →
        let res := mergeParityPairBuilders.collect cs accG accW
        res.1.length = accG.length + (cs.map (fun c => c.gates.length)).sum ∧
        res.2.length = accW.length + cs.length ∧
        (∀ i : Fin res.1.length, ∀ w ∈ res.1[i.val].inputs, w.valid i.val = true) ∧
        (∀ d' ∈ AC0Dag.depths res.1, d' ≤ d - 1) ∧
        (∀ j : Nat, ∀ hj : j < res.2.length,
          (∀ w ∈ res.2[j].1, w.valid res.1.length = true) ∧
          (∀ x, evalWiresKind .and x (AC0Dag.evalGates x res.1 []) res.2[j].1 =
                !(listParity ((accChs.reverse ++ chs)[j]'(by
                  have hrl : res.2.length = accW.length + cs.length :=
                    mergeParityPairBuilders_collect_len cs accG accW
                  simp; omega)) x))) := by
      intro cs
      induction cs with
      | nil =>
          intro chs accG accW accChs hlen hacc_len hwfG hdepG haccW _
          cases chs with
          | cons _ _ => simp at hlen
          | nil =>
              simp only [mergeParityPairBuilders.collect, List.map_nil, List.sum_nil, Nat.add_zero,
                List.length_nil, List.length_reverse, List.append_nil]
              refine ⟨trivial, trivial, hwfG, hdepG, fun j hj => ?_⟩
              have hj' : accW.length - 1 - j < accW.length := by omega
              have hrev1 : accW.reverse[j]'(by simp [hj]) = accW[accW.length - 1 - j] := by
                rw [List.getElem_reverse]
              have hrev2 : accChs.reverse[j]'(by simp; omega) = accChs[accChs.length - 1 - j]'(by omega) := by
                rw [List.getElem_reverse]
              have := haccW (accW.length - 1 - j) hj'
              simpa only [hrev1, hrev2, hacc_len] using this
      | cons c cs ih =>
          intro chs accG accW accChs hlen hacc_len hwfG hdepG haccW hcs_val
          cases chs with
          | nil => simp at hlen
          | cons ch chs' =>
              simp only [List.length_cons, Nat.succ.injEq] at hlen
              have hc_val := hcs_val 0 (Nat.zero_lt_succ _)
              simp only [List.getElem_cons_zero] at hc_val
              let off := accG.length
              let c' := c.shift off
              have hwf_next : ∀ i : Fin (accG ++ c'.gates).length,
                  ∀ w ∈ (accG ++ c'.gates)[i.val].inputs, w.valid i.val = true := by
                intro i w hw
                by_cases hilt : i.val < accG.length
                · rw [List.getElem_append_left hilt] at hw; exact hwfG ⟨i.val, hilt⟩ w hw
                · have hge : accG.length ≤ i.val := by omega
                  have hlt_c : i.val - accG.length < c.gates.length := by
                    have := i.isLt; simp [c', ParityPairBuilder.shift] at this; omega
                  rw [List.getElem_append_right hge] at hw
                  simp only [c', ParityPairBuilder.shift, List.getElem_map, shiftGate] at hw
                  rcases List.mem_map.mp hw with ⟨w₀, hw₀, rfl⟩
                  have hv₀ := hc_val.1 ⟨i.val - accG.length, hlt_c⟩ w₀ hw₀
                  cases w₀ with
                  | const _ | lit _ => rfl
                  | gate idx =>
                      have hlt_idx : idx < i.val - accG.length := of_decide_eq_true hv₀
                      simp [shiftWire, Wire.valid, off]; omega
              have hdep_next : ∀ d' ∈ AC0Dag.depths (accG ++ c'.gates), d' ≤ d - 1 := by
                intro d' hd'
                unfold AC0Dag.depths at hd'
                rw [List.foldl_append] at hd'
                have hlen_ds : (AC0Dag.depths accG).length = off := by
                  unfold AC0Dag.depths; rw [depths_length]; simp [off]
                have hsh := depths_append_shift c.gates (AC0Dag.depths accG) []
                rw [List.append_nil, hlen_ds] at hsh
                change d' ∈ (c.gates.map (shiftGate off)).foldl
                  (fun ds g => ds ++ [g.depth ds]) (AC0Dag.depths accG) at hd'
                rw [hsh] at hd'
                rcases List.mem_append.mp hd' with h1 | h2
                · exact hdepG d' h1
                · exact hc_val.2.2.2.1 d' h2
              have heval_next : ∀ x : Fin n → Bool,
                  AC0Dag.evalGates x (accG ++ c'.gates) [] =
                  AC0Dag.evalGates x accG [] ++ AC0Dag.evalGates x c.gates [] := by
                intro x
                unfold AC0Dag.evalGates; rw [List.foldl_append]
                have hlen_v : (AC0Dag.evalGates x accG []).length = off := by
                  rw [evalGates_length]; simp [off]
                have hsh := evalGates_append_shift x c.gates (AC0Dag.evalGates x accG []) []
                rw [List.append_nil, hlen_v] at hsh; exact hsh
              have haccW_next : ∀ j : Nat, ∀ hj : j < ((c'.evenInputs, c'.oddInputs) :: accW).length,
                  (∀ w ∈ ((c'.evenInputs, c'.oddInputs) :: accW)[j].1,
                    w.valid (accG ++ c'.gates).length = true) ∧
                  (∀ x, evalWiresKind .and x (AC0Dag.evalGates x (accG ++ c'.gates) [])
                          ((c'.evenInputs, c'.oddInputs) :: accW)[j].1 =
                        !(listParity ((ch :: accChs)[j]'(by simp at hj ⊢; omega)) x)) := by
                intro j hj
                cases j with
                | zero =>
                    simp only [List.getElem_cons_zero]
                    refine ⟨?_, ?_⟩
                    · intro w hw
                      rcases List.mem_map.mp hw with ⟨w₀, hw₀, rfl⟩
                      have hv := hc_val.2.1 w₀ hw₀
                      cases w₀ with
                      | const _ | lit _ => rfl
                      | gate idx =>
                          have hlt : idx < c.gates.length := of_decide_eq_true hv
                          simp [shiftWire, Wire.valid, c', ParityPairBuilder.shift, off]; omega
                    · intro x
                      rw [heval_next x]
                      have hlen_v : (AC0Dag.evalGates x accG []).length = off := by
                        rw [evalGates_length]; simp [off]
                      have hshift_eval : ∀ ws : List (Wire n),
                          evalWiresKind .and x
                            (AC0Dag.evalGates x accG [] ++ AC0Dag.evalGates x c.gates [])
                            (ws.map (shiftWire off)) =
                          evalWiresKind .and x (AC0Dag.evalGates x c.gates []) ws := by
                        intro ws
                        simp only [evalWiresKind, List.all_map]
                        induction ws with
                        | nil => rfl
                        | cons w ws ihw =>
                            simp only [List.all_cons, Function.comp_apply]
                            rw [← hlen_v, wire_eval_shift, hlen_v, ihw]
                      simp only [c', ParityPairBuilder.shift, hshift_eval]
                      exact (hc_val.2.2.2.2 x).2
                | succ j' =>
                    simp only [List.getElem_cons_succ]
                    have hj' : j' < accW.length := by simp at hj; omega
                    rcases haccW j' hj' with ⟨hv1, hev⟩
                    refine ⟨?_, ?_⟩
                    · intro w hw
                      have hv := hv1 w hw
                      cases w with
                      | const _ | lit _ => rfl
                      | gate idx =>
                          have hlt : idx < accG.length := of_decide_eq_true hv
                          simp [Wire.valid]; omega
                    · intro x
                      rw [heval_next x]
                      have hlen_v : (AC0Dag.evalGates x accG []).length = accG.length := by
                        rw [evalGates_length]; simp
                      rw [gateKind_evalWires_append_left .and x _ _ _
                          (fun w hw => hlen_v.symm ▸ hv1 w hw)]
                      exact hev x
              have hrec' := ih chs' (accG ++ c'.gates) ((c'.evenInputs, c'.oddInputs) :: accW)
                (ch :: accChs) hlen (by simp [hacc_len]) hwf_next hdep_next haccW_next
                (fun i hi => hcs_val (i + 1) (Nat.succ_lt_succ hi))
              have hrev_eq : (ch :: accChs).reverse ++ chs' = accChs.reverse ++ (ch :: chs') := by
                simp [List.reverse_cons, List.append_assoc]
              simp only [mergeParityPairBuilders.collect, List.map_cons, List.sum_cons,
                List.length_cons]
              refine ⟨?_, ?_, hrec'.2.2.1, hrec'.2.2.2.1, ?_⟩
              · rw [hrec'.1]; simp [c', ParityPairBuilder.shift]; omega
              · rw [hrec'.2.1]; simp; omega
              · intro j hj
                simpa only [hrev_eq] using hrec'.2.2.2.2 j hj
    have h0 := hrec children chunks [] [] [] (List.length_map _) rfl
      (fun i => absurd i.isLt (Nat.not_lt_zero _))
      (fun _ h => by cases h)
      (fun _ hj => absurd hj (Nat.not_lt_zero _))
      (fun i hi => (hch_spec i hi).2)
    simpa [col, baseGates, childWires] using h0
  have hwfW : ∀ w ∈ mergedEvenWires, w.valid baseGates.length = true := by
    intro w hw
    rcases List.mem_flatMap.mp hw with ⟨cw, hcw, hwcw⟩
    rcases List.mem_iff_getElem.mp hcw with ⟨j, hj, rfl⟩
    exact (hcol_spec.2.2.2.2 j hj).1 w hwcw
  have hC := closeParityBuilder_spec .and baseGates mergedEvenWires
    hcol_spec.2.2.1 hwfW hcol_spec.2.2.2.1
  have hsum_le : baseGates.length ≤ r * (2 * b ^ (d - 2) * 2 ^ b) := by
    rw [hcol_spec.1]
    have haux : ∀ (l : List (ParityPairBuilder n)) (M : Nat),
        (∀ i : Nat, ∀ hi : i < l.length, l[i].gates.length ≤ M) →
        (l.map (fun c => c.gates.length)).sum ≤ l.length * M := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons a ls ih =>
          intro M hall
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have h0 := hall 0 (Nat.zero_lt_succ _)
          simp only [List.getElem_cons_zero] at h0
          have hr' := ih M (fun i hi => by
            have := hall (i + 1) (Nat.succ_lt_succ hi)
            simpa only [List.getElem_cons_succ] using this)
          omega
    have h1 := haux children (2 * b ^ (d - 2) * 2 ^ b) (fun i hi =>
      le_trans (Nat.le_add_right _ _) (hch_spec i hi).1)
    have hlen_c : children.length = r := by simpa [children] using hr_eq
    simpa only [hlen_c] using h1
  have hC_eval : ∀ x : Fin n → Bool,
      C.eval x = chunks.all (fun ch => !(listParity ch x)) := by
    intro x
    rw [hC.2.2.2 x]
    simp only [evalWiresKind, mergedEvenWires, List.all_flatMap]
    have hlen_eq : childWires.length = chunks.length := by
      rw [hcol_spec.2.1, List.length_map]
    have haux : ∀ (l₁ : List (List (Wire n) × List (Wire n))) (l₂ : List (List (Fin n)))
        (p₁ : List (Wire n) × List (Wire n) → Bool) (p₂ : List (Fin n) → Bool)
        (h : l₁.length = l₂.length),
        (∀ j : Nat, ∀ hj : j < l₁.length, p₁ l₁[j] = p₂ (l₂[j]'(by omega))) →
        l₁.all p₁ = l₂.all p₂ := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ _ _ h _; cases l₂ with | nil => rfl | cons _ _ => simp at h
      | cons a l₁ ih =>
          intro l₂ p₁ p₂ h hpt
          cases l₂ with
          | nil => simp at h
          | cons b l₂ =>
              have h0 := hpt 0 (Nat.zero_lt_succ _)
              simp only [List.getElem_cons_zero] at h0
              simp only [List.all_cons, h0]
              rw [ih l₂ p₁ p₂ (by simp at h; omega) (fun j hj => by
                have := hpt (j + 1) (Nat.succ_lt_succ hj)
                simpa only [List.getElem_cons_succ] using this)]
    exact haux childWires chunks
      (fun cw => cw.1.all (fun w => w.eval x (AC0Dag.evalGates x baseGates [])))
      (fun ch => !(listParity ch x)) hlen_eq (fun j hj => (hcol_spec.2.2.2.2 j hj).2 x)
  have hcorr_eq : corr C.eval parityFn = -((1 / 2 : ℚ) ^ (r - 1)) := by
    have hfeq : C.eval = fun x => chunks.all (fun ch => !(listParity ch x)) := by
      funext x; exact hC_eval x
    rw [hfeq, block_and_even_parity_corr chunks hr_pos hflat (fun c hc => (hch_len c hc).1), hr_eq]
  refine ⟨C, hC.1, ?_, ?_, ?_⟩
  · have : d - 1 + 1 = d := by omega
    rw [← this]; exact hC.2.2.1
  · rw [hC.2.1]
    have : r * (2 * b ^ (d - 2) * 2 ^ b) = 2 * r * b ^ (d - 2) * 2 ^ b := by ring
    omega
  · rw [hcorr_eq, abs_neg, abs_of_nonneg (pow_nonneg (by norm_num) _)]

/-- **Combined Matching Tightness Witness (`parity_ac0_matching_upper_bound`)**:
Packages BOTH the exact depth-`d` `PARITY_n` circuit construction (`n ≤ b ^ (d - 1)`, size
`≤ 2 * b ^ (d - 2) * 2 ^ b + 1`) AND the matching depth-`d` correlation witness
(`|corr| = (1 / 2) ^ (r - 1)` for `r = (n + b ^ (d - 1) - 1) / b ^ (d - 1)`), proving that
Håstad's (2014) `n / (log S) ^ (d - 1)` exponent is asymptotically tight! -/
theorem parity_ac0_matching_upper_bound {n d b : Nat} (hn : 1 ≤ n) (hd : 2 ≤ d) (hb : 2 ≤ b) :
    (n ≤ b ^ (d - 1) →
      ∃ C : AC0Dag n, C.WellFormed ∧ C.depth ≤ d ∧
        C.size ≤ 2 * b ^ (d - 2) * 2 ^ b + 1 ∧ ∀ x, C.eval x = parityFn x) ∧
    (let m := b ^ (d - 1)
     let r := (n + m - 1) / m
     ∃ C : AC0Dag n, C.WellFormed ∧ C.depth ≤ d ∧
       C.size ≤ 2 * r * b ^ (d - 2) * 2 ^ b + 1 ∧
       |corr C.eval parityFn| = (1 / 2 : ℚ) ^ (r - 1)) :=
  ⟨fun hle => parity_ac0_exact_upper_bound hd hb hle,
   parity_ac0_matching_correlation_upper_bound hn hd hb⟩

end PNP.Hastad14OptimalParityCorrelationTheorem

