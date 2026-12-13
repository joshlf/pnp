/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PT06CellProbeDirectSumModelCore
import PNP.BassilySmithShuffleSeparationCore
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pătraşcu–Thorup '06 Cell-Probe Elimination Core (`Lemma 1`, `Lemmas 7–11`)

This module formalizes Sections 3, 3.1, and 3.2 of Mihai Pătraşcu and Mikkel Thorup
(*"Time-Space Trade-Offs for Predecessor Search"*, *STOC '06*,
`doi:10.1145/1132516.1132551`; `doi:10.48550/arXiv.cs/0603043`):

1. **Hitting-Set Lemma (`pt06_lemma8_hitting_set`) & Explicit Counterexamples (`Section 1`):**
   - Formalizes `Lemma 8` cleanly with the exact integer bound `|T| ≤ ⌊B * ln |ℱ|⌋ + 1` via
     a discrete probabilistic-method counting argument over `U^m` (`1 - 1/B < exp(-1/B)`),
     together with explicit refutations `lemma8_no_floor_refutation_card1` (`|ℱ| = 1`) and
     `lemma8_no_floor_refutation_card2` (`|ℱ| = 2`) showing why `⌊B ln |ℱ|⌋` alone fails.

2. **First-Action Sets `Γ`, Conditional Success/Goodness, & `Lemma 9` (`Section 2`):**
   - Defines `firstAction : CellProbeQuery X α S w (T + 1) → X → Option (Fin S)` so zero-probe
     `.answer` leaves count cleanly as `{none}` of cardinality `1`, ensuring `φ(h) = 1`
     unconditionally!
   - Proves the exact `h`-factor pigeonhole telescope `pt06_lemma9_telescope` (`ε_i(p) ≥ δ_i(p)/h`)
     together with the explicit `(h = 2, σ = 4)` counterexample
     `lemma9_wrong_hm1_telescope_counterexample` refuting the `(h - 1)`-factor telescope.

3. **Hoeffding Concentration `Lemmas 10–11` & Fixed-Prefix `Lemma 7` (`Section 3`):**
   - Applies `BassilySmithShuffleSeparationCore.hoeffding_prodSeq_le` with `p` fixed BEFORE
     conditioning and union bounding over `2^P` published bit strings, proving the exact
     `C = 128` exponential-Taylor certificate (`pt06_chernoff_union_bound_le` via
     `2 < exp(7/10)` and `16 < exp(33/10)`).
   - Handles both `P = 0` (direct `Lemma 9`) and `1 ≤ P ≤ (δ/h)^3 * k / 128`, establishing
     `pt06_lemma10_eps_hoeffding`, `pt06_lemma11_delta_hoeffding`, and `pt06_lemma7_exists_prefix`
     (`∃ r Q, E_d[ε*(p(r, Q, d) | r, Q, d)] ≥ δ / (4 * h)`).

4. **Cell-Probe Elimination Theorem (`pt06_lemma1_cell_probe_elim`, `Section 4`):**
   - Uses `muxQuery` plus explicit base-2 cell packing (`encodePub` / `decodePub`) and the
     local (`|Γ_i| < σ`) + global (`|Γ_i| ≥ σ`) `Lemma 8` hitting sets to skip the first probe,
     reducing probes from `T + 1` to `T` with success probability `≥ δ / (4 * h)` and total
     published bits `P_out ≤ 16 * k * σ^{1/h} * w^2`.
-/

set_option autoImplicit false

namespace PNP.PT06CellProbeEliminationCore

open scoped BigOperators
open PNP.MNSW98AsymmetricCommCore
open PNP.MNSW98RoundEliminationCore
open PNP.PT06CellProbeDirectSumModelCore

/-! ## Section 1: Hitting-Set Lemma (`Lemma 8`) & Explicit `|ℱ| ∈ {1, 2}` Refutations -/

/-- Exact discrete probabilistic-method proof of **`Lemma 8`** (`PT06 §3.1`):
for any nonempty finite universe `U ⊆ Finset α`, nonempty family `ℱ` of subsets `S ⊆ U` each of
cardinality `|S| ≥ |U| / B` (`0 < B`), there exists `T ⊆ U` of cardinality
`T.card ≤ ⌊B * Real.log ℱ.card⌋ + 1` hitting every `S ∈ ℱ`. -/
theorem pt06_lemma8_hitting_set {α : Type*} [Fintype α] [DecidableEq α]
    {U : Finset α} (hU : U.Nonempty) {ℱ : Finset (Finset α)} (hℱ : ℱ.Nonempty) {B : ℝ}
    (hB : 0 < B) (hsub : ∀ S ∈ ℱ, S ⊆ U ∧ (U.card : ℝ) / B ≤ (S.card : ℝ)) :
    ∃ T : Finset α, T ⊆ U ∧ T.card ≤ Nat.floor (B * Real.log (ℱ.card : ℝ)) + 1 ∧
      ∀ S ∈ ℱ, (S ∩ T).Nonempty := by
  let m : Nat := Nat.floor (B * Real.log (ℱ.card : ℝ)) + 1
  have hℱpos : (0 : ℝ) < (ℱ.card : ℝ) := Nat.cast_pos.mpr hℱ.card_pos
  have hℱge1 : (1 : ℝ) ≤ (ℱ.card : ℝ) := by exact_mod_cast hℱ.card_pos
  have hlog_nonneg : 0 ≤ Real.log (ℱ.card : ℝ) := Real.log_nonneg hℱge1
  have hBlog_nonneg : 0 ≤ B * Real.log (ℱ.card : ℝ) := mul_nonneg hB.le hlog_nonneg
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_gt : B * Real.log (ℱ.card : ℝ) < (m : ℝ) := by
    simpa [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (B * Real.log (ℱ.card : ℝ))
  have hm_div_gt : Real.log (ℱ.card : ℝ) < (m : ℝ) / B := by
    rw [mul_comm] at hm_gt
    exact (lt_div_iff₀ hB).mpr hm_gt
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  -- Count `f : Fin m → U` missing at least one `S ∈ ℱ` via union bound over `S ∈ ℱ`.
  let Usub : Type _ := {u : α // u ∈ U}
  have hmiss_card : ∀ S ∈ ℱ,
      (Finset.univ.filter fun f : Fin m → Usub => ∀ j : Fin m, (f j).1 ∉ S).card =
        (U.card - S.card) ^ m := by
    intro S hS
    have hSsub : S ⊆ U := (hsub S hS).1
    let complSub : Finset Usub := Finset.univ.filter fun u : Usub => u.1 ∉ S
    have hcompl_card : complSub.card = U.card - S.card := by
      have hinj : Finset.image (fun u : Usub => u.1) complSub = U \ S := by
        ext x
        simp only [complSub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨x, hxU⟩, hxS, rfl⟩; exact ⟨hxU, hxS⟩
        · rintro ⟨hxU, hxS⟩; exact ⟨⟨x, hxU⟩, hxS, rfl⟩
      rw [← Finset.card_image_of_injective complSub Subtype.coe_injective, hinj,
        Finset.card_sdiff_of_subset hSsub]
    have hpi : (Finset.univ.filter fun f : Fin m → Usub => ∀ j : Fin m, (f j).1 ∉ S) =
        Fintype.piFinset (fun _ : Fin m => complSub) := by
      ext f
      simp [complSub, Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hcompl_card]
  -- Bound `((U.card - S.card : ℝ) / U.card)^m < 1 / ℱ.card`.
  have hmiss_lt : ∀ S ∈ ℱ,
      (((U.card - S.card : Nat) : ℝ) ^ m) < ((U.card : ℝ) ^ m) / (ℱ.card : ℝ) := by
    intro S hS
    rcases hsub S hS with ⟨hSsub, hSsize⟩
    have hSle : S.card ≤ U.card := Finset.card_le_card hSsub
    have hdiff_cast : ((U.card - S.card : Nat) : ℝ) = (U.card : ℝ) - (S.card : ℝ) := by
      rw [Nat.cast_sub hSle]
    have hfrac_le : ((U.card - S.card : Nat) : ℝ) / (U.card : ℝ) ≤ 1 - 1 / B := by
      rw [hdiff_cast, sub_div, div_self hUpos.ne']
      have hdiv : 1 / B ≤ (S.card : ℝ) / (U.card : ℝ) := by
        rw [div_le_div_iff₀ hB hUpos, one_mul]
        exact (div_le_iff₀ hB).mp hSsize
      linarith
    have hfrac_nonneg : 0 ≤ ((U.card - S.card : Nat) : ℝ) / (U.card : ℝ) := by positivity
    have h1mB_le_exp : 1 - 1 / B ≤ Real.exp (-1 / B) := by
      have h := Real.add_one_le_exp (-1 / B)
      rw [show 1 - 1 / B = -1 / B + 1 by ring]
      exact h
    have hpow_le : (((U.card - S.card : Nat) : ℝ) / (U.card : ℝ)) ^ m ≤
        (Real.exp (-1 / B)) ^ m := by
      have hle_exp : ((U.card - S.card : Nat) : ℝ) / (U.card : ℝ) ≤ Real.exp (-1 / B) :=
        le_trans hfrac_le h1mB_le_exp
      exact pow_le_pow_left₀ hfrac_nonneg hle_exp m
    have hexp_eq : (Real.exp (-1 / B)) ^ m = Real.exp (-(m : ℝ) / B) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hexp_lt : Real.exp (-(m : ℝ) / B) < 1 / (ℱ.card : ℝ) := by
      have hneg : -(m : ℝ) / B < -Real.log (ℱ.card : ℝ) := by
        rw [neg_div]
        exact neg_lt_neg hm_div_gt
      have h := Real.exp_lt_exp.mpr hneg
      rw [Real.exp_neg, Real.exp_log hℱpos] at h
      simpa [one_div] using h
    have hratio_lt : (((U.card - S.card : Nat) : ℝ) / (U.card : ℝ)) ^ m < 1 / (ℱ.card : ℝ) :=
      lt_of_le_of_lt (hpow_le.trans_eq hexp_eq) hexp_lt
    rw [div_pow] at hratio_lt
    have hUpow_pos : 0 < (U.card : ℝ) ^ m := pow_pos hUpos m
    rw [div_lt_iff₀ hUpow_pos] at hratio_lt
    calc
      ((U.card - S.card : Nat) : ℝ) ^ m < (1 / (ℱ.card : ℝ)) * (U.card : ℝ) ^ m := hratio_lt
      _ = ((U.card : ℝ) ^ m) / (ℱ.card : ℝ) := by ring
  let bad : Finset (Fin m → Usub) :=
    Finset.univ.filter fun f : Fin m → Usub => ∃ S ∈ ℱ, ∀ j : Fin m, (f j).1 ∉ S
  have hbad_eq : bad = ℱ.biUnion fun S =>
      Finset.univ.filter fun f : Fin m → Usub => ∀ j : Fin m, (f j).1 ∉ S := by
    ext f
    simp [bad]
  have hbad_card : (bad.card : ℝ) < (U.card : ℝ) ^ m := by
    have hcard_le : bad.card ≤ ∑ S ∈ ℱ,
        (Finset.univ.filter fun f : Fin m → Usub => ∀ j : Fin m, (f j).1 ∉ S).card := by
      rw [hbad_eq]
      exact Finset.card_biUnion_le
    have hcard_cast : (bad.card : ℝ) ≤ ∑ S ∈ ℱ, ((U.card - S.card : Nat) : ℝ) ^ m := by
      have h1 : (bad.card : ℝ) ≤ (∑ S ∈ ℱ,
          (Finset.univ.filter fun f : Fin m → Usub => ∀ j : Fin m, (f j).1 ∉ S).card : Nat) := by
        exact_mod_cast hcard_le
      rw [Nat.cast_sum] at h1
      refine le_trans h1 (le_of_eq ?_)
      apply Finset.sum_congr rfl; intro S hS
      rw [hmiss_card S hS]
      push_cast
      rfl
    have hsum_lt : ∑ S ∈ ℱ, ((U.card - S.card : Nat) : ℝ) ^ m <
        ∑ _S ∈ ℱ, ((U.card : ℝ) ^ m) / (ℱ.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hℱ (fun S hS => hmiss_lt S hS)
    have hsum_rhs : (∑ _S ∈ ℱ, ((U.card : ℝ) ^ m) / (ℱ.card : ℝ)) = (U.card : ℝ) ^ m := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp [hℱpos.ne']
    exact lt_of_le_of_lt hcard_cast (hsum_lt.trans_eq hsum_rhs)
  have hgood_exists : ∃ f : Fin m → Usub, f ∉ bad := by
    have huniv : (Finset.univ : Finset (Fin m → Usub)).card = U.card ^ m := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      congr 1
      exact Fintype.card_coe U
    have hbad_lt_nat : bad.card < (Finset.univ : Finset (Fin m → Usub)).card := by
      rw [huniv]
      exact_mod_cast hbad_card
    by_contra hnone
    push Not at hnone
    have hge : (Finset.univ : Finset (Fin m → Usub)).card ≤ bad.card :=
      Finset.card_le_card fun f _ => hnone f
    exact Nat.lt_irrefl _ (lt_of_lt_of_le hbad_lt_nat hge)
  obtain ⟨f, hf⟩ := hgood_exists
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hf
  let T : Finset α := Finset.univ.image fun j : Fin m => (f j).1
  refine ⟨T, ?_, ?_, fun S hS => ?_⟩
  · intro x hx
    simp only [T, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨j, rfl⟩ := hx
    exact (f j).2
  · calc
      T.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
  · have hfa : ¬ ∀ j : Fin m, (f j).1 ∉ S := fun hall => hf S ⟨hS, hall⟩
    push Not at hfa
    obtain ⟨j, hjS⟩ := hfa
    exact ⟨(f j).1, Finset.mem_inter.mpr ⟨hjS, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩⟩

/-- Explicit `|ℱ| = 1` floor-bug refutation (`[PT06-E4]`): when `U = {0}`, `ℱ = {{0}}`, `B = 1`,
the unadjusted floor `⌊1 * ln 1⌋ = 0` admits NO hitting set, whereas `⌊1 * ln 1⌋ + 1 = 1` holds. -/
theorem lemma8_no_floor_refutation_card1 :
    let U : Finset Nat := {0}
    let ℱ : Finset (Finset Nat) := {{0}}
    (∀ S ∈ ℱ, S ⊆ U ∧ (U.card : ℝ) / 1 ≤ (S.card : ℝ)) ∧
    (¬ ∃ T : Finset Nat, T ⊆ U ∧ (T.card : ℝ) ≤ (1 : ℝ) * Real.log (ℱ.card : ℝ) ∧
      ∀ S ∈ ℱ, (S ∩ T).Nonempty) := by
  refine ⟨fun S hS => ?_, ?_⟩
  · simp only [Finset.mem_singleton] at hS
    subst hS
    norm_num
  · rintro ⟨T, _, hcard, hhit⟩
    have hℱ1 : ({({0} : Finset Nat)} : Finset (Finset Nat)).card = 1 := by decide
    rw [hℱ1] at hcard
    simp only [Nat.cast_one, Real.log_one, mul_zero] at hcard
    have hT0 : T.card = 0 := by
      by_contra hne
      have hpos : (1 : ℝ) ≤ (T.card : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne)
      linarith
    have hTe : T = ∅ := Finset.card_eq_zero.mp hT0
    obtain ⟨x, hx⟩ := hhit {0} (Finset.mem_singleton_self _)
    simp [hTe] at hx

/-- Explicit `|ℱ| = 2` floor-bug refutation (`[PT06-E4]`): when `U = {0, 1}`, `ℱ = {{0}, {1}}`,
`B = 2`, we have `2 * ln 2 < 2` so `⌊2 * ln 2⌋ = 1`, yet every hitting set of `ℱ` has size `2`. -/
theorem lemma8_no_floor_refutation_card2 :
    let U : Finset Nat := {0, 1}
    let ℱ : Finset (Finset Nat) := {{0}, {1}}
    (∀ S ∈ ℱ, S ⊆ U ∧ (U.card : ℝ) / 2 ≤ (S.card : ℝ)) ∧
    (¬ ∃ T : Finset Nat, T ⊆ U ∧ (T.card : ℝ) ≤ (2 : ℝ) * Real.log (ℱ.card : ℝ) ∧
      ∀ S ∈ ℱ, (S ∩ T).Nonempty) := by
  have hlog2_lt : (2 : ℝ) * Real.log 2 < 2 := by
    have h2lt : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hlog := Real.log_lt_log (by norm_num) h2lt
    rw [Real.log_exp] at hlog
    linarith
  refine ⟨fun S hS => ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl <;> norm_num [show ({0} : Finset Nat) ⊆ {0, 1} by decide,
      show ({1} : Finset Nat) ⊆ {0, 1} by decide]
  · rintro ⟨T, _, hcard, hhit⟩
    have hℱcard : (({{0}, {1}} : Finset (Finset Nat)).card : ℝ) = 2 := by
      have hn : ({0} : Finset Nat) ≠ {1} := by decide
      simp [Finset.card_pair hn]
    rw [hℱcard] at hcard
    have h0 : 0 ∈ T := by
      obtain ⟨x, hx⟩ := hhit {0} (by simp)
      simp only [Finset.mem_inter, Finset.mem_singleton] at hx
      rcases hx with ⟨rfl, hxT⟩; exact hxT
    have h1 : 1 ∈ T := by
      obtain ⟨x, hx⟩ := hhit {1} (by simp)
      simp only [Finset.mem_inter, Finset.mem_singleton] at hx
      rcases hx with ⟨rfl, hxT⟩; exact hxT
    have hpair : ({0, 1} : Finset Nat) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hTge2 : (2 : ℝ) ≤ (T.card : ℝ) := by
      have h2 : 2 ≤ T.card := by
        simpa [show ({0, 1} : Finset Nat).card = 2 by decide] using Finset.card_le_card hpair
      exact_mod_cast h2
    linarith

/-! ## Section 2: First-Action Sets `Γ`, Good Prefixes, & `Lemma 9` -/

/-- First observable action of a `(T + 1)`-probe query tree on query `x`: `none` when terminating
immediately with `.answer`, or `some (addr x)` on the initial `.probe`. -/
def firstAction {X α : Type} {S w T : Nat} :
    CellProbeQuery X α S w (T + 1) → X → Option (Fin S)
  | .answer _, _ => none
  | .probe addr _, x => some (addr x)

section EliminationSetup

variable {D Q : Type} [Fintype D] [Fintype Q] [DecidableEq Q]
variable {h k S w T P : Nat}

/-- Candidate first-action set `Γ_i(p; q_0, ..., q_{j-1})` (`PT06 §3`, `Option (Fin S)`):
the image of `firstAction (A.query p) (i, qs)` over all accepted queries `qs` matching `qPref`
on coordinates `< j`. -/
def gammaSet
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    (p : Fin (2 ^ P)) (i : Fin k) (j : Nat) (qPref : Fin h → Q) : Finset (Option (Fin S)) :=
  (Finset.univ.filter fun qs : Fin h → Q =>
    (∀ m : Fin h, m.val < j → qs m = qPref m) ∧ A.accept p (i, qs) = true).image
    (fun qs => firstAction (A.query p) (i, qs))

-- `gammaSet` depends only on coordinates `< j` of `qPref`.
omit [Fintype D] in
private theorem gammaSet_congr
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    (p : Fin (2 ^ P)) (i : Fin k) (j : Nat) {q1 q2 : Fin h → Q}
    (heq : ∀ m : Fin h, m.val < j → q1 m = q2 m) :
    gammaSet A p i j q1 = gammaSet A p i j q2 := by
  unfold gammaSet
  congr 1
  ext qs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hm, ha⟩ <;> exact ⟨fun m hlt => by rw [hm m hlt]; simp [heq m hlt], ha⟩

/-- Extend a `(Fin h → Option Q)` prefix to a total vector `Fin h → Q` using fallback `q0`. -/
def extendPref (pref : Fin h → Option Q) (q0 : Q) : Fin h → Q :=
  fun j => (pref j).getD q0

/-- Success condition `(5)` (`PT06 §§3–3.1`) at round `r` and prefix `pref`:
`Γ_i(p; Q_i)` is nonempty and `|Γ_i(p; Q_i, q_r)| ≥ min(σ, |Γ_i(p; Q_i)|) / σ^(1/h)`. -/
def isGoodAt
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    (σ : Nat) (p : Fin (2 ^ P)) (i : Fin k) (r : Fin h) (pref : Fin h → Option Q) (q_r : Q) :
    Prop :=
  let prefQ := extendPref pref q_r
  (gammaSet A p i r.val prefQ).Nonempty ∧
  min (σ : ℝ) ((gammaSet A p i r.val prefQ).card : ℝ) / (σ : ℝ) ^ (1 / (h : ℝ)) ≤
    ((gammaSet A p i (r.val + 1) (Function.update prefQ r q_r)).card : ℝ)

noncomputable instance isGoodAt_decidable
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    (σ : Nat) (p : Fin (2 ^ P)) (i : Fin k) (r : Fin h) (pref : Fin h → Option Q) (q_r : Q) :
    Decidable (isGoodAt A σ p i r pref q_r) :=
  Classical.propDecidable _

/-- Conditional acceptance probability `δ_i(p | drp)` on subproblem `i` given `ds_i = drp`. -/
noncomputable def deltaICond (𝒟 : D × Q → ℝ)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    (p : Fin (2 ^ P)) (i : Fin k) (drp : LiftHDB D Q h) : ℝ :=
  ∑ qs : Fin h → Q, condY (liftHDist h 𝒟) drp qs * (if A.accept p (i, qs) then 1 else 0)

/-- Conditional good-prefix probability `ε_i(p | drp)` on subproblem `i` given `ds_i = drp`. -/
noncomputable def epsICond (𝒟 : D × Q → ℝ)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    (σ : Nat) (p : Fin (2 ^ P)) (i : Fin k) (drp : LiftHDB D Q h) : ℝ :=
  ∑ qs : Fin h → Q, condY (liftHDist h 𝒟) drp qs *
    (if isGoodAt A σ p i drp.2.1 drp.2.2 (qs drp.2.1) then 1 else 0)

/-- Average conditional acceptance probability `δ*(p | ds) = (1/k) ∑_i δ_i(p | ds_i)`. -/
noncomputable def deltaStarCond (𝒟 : D × Q → ℝ)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    (p : Fin (2 ^ P)) (ds : Fin k → LiftHDB D Q h) : ℝ :=
  ((1 : ℝ) / k) * ∑ i : Fin k, deltaICond 𝒟 A p i (ds i)

/-- Average conditional good-prefix probability `ε*(p | ds) = (1/k) ∑_i ε_i(p | ds_i)`. -/
noncomputable def epsStarCond (𝒟 : D × Q → ℝ)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    (σ : Nat) (p : Fin (2 ^ P)) (ds : Fin k → LiftHDB D Q h) : ℝ :=
  ((1 : ℝ) / k) * ∑ i : Fin k, epsICond 𝒟 A σ p i (ds i)

/-- Unconditional acceptance probability `δ_i(p)` of subproblem `i` for fixed `p`. -/
noncomputable def deltaI (𝒟 : D × Q → ℝ)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    (p : Fin (2 ^ P)) (i : Fin k) : ℝ :=
  ∑ drp : LiftHDB D Q h, margX (liftHDist h 𝒟) drp * deltaICond 𝒟 A p i drp

/-- Unconditional good-prefix probability `ε_i(p)` of subproblem `i` for fixed `p`. -/
noncomputable def epsI (𝒟 : D × Q → ℝ)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    (σ : Nat) (p : Fin (2 ^ P)) (i : Fin k) : ℝ :=
  ∑ drp : LiftHDB D Q h, margX (liftHDist h 𝒟) drp * epsICond 𝒟 A σ p i drp

/-- Average unconditional acceptance probability `δ*(p) = (1/k) ∑_i δ_i(p)`. -/
noncomputable def deltaStar (𝒟 : D × Q → ℝ)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    (p : Fin (2 ^ P)) : ℝ :=
  ((1 : ℝ) / k) * ∑ i : Fin k, deltaI 𝒟 A p i

/-- Average unconditional good-prefix probability `ε*(p) = (1/k) ∑_i ε_i(p)`. -/
noncomputable def epsStar (𝒟 : D × Q → ℝ)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    (σ : Nat) (p : Fin (2 ^ P)) : ℝ :=
  ((1 : ℝ) / k) * ∑ i : Fin k, epsI 𝒟 A σ p i

-- Both `deltaICond` and `epsICond` lie in `[0, 1]`.
private theorem deltaICond_mem_unit (hh : 0 < h) {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    (p : Fin (2 ^ P)) (i : Fin k) (drp : LiftHDB D Q h) :
    0 ≤ deltaICond 𝒟 A p i drp ∧ deltaICond 𝒟 A p i drp ≤ 1 := by
  have hL : IsDist (liftHDist h 𝒟) := isDist_liftHDist hh h𝒟
  unfold deltaICond
  constructor
  · exact Finset.sum_nonneg fun qs _ => mul_nonneg (condY_nonneg hL drp qs)
      (by split_ifs <;> norm_num)
  · by_cases hm : margX (liftHDist h 𝒟) drp = 0
    · have h0 : ∀ qs, condY (liftHDist h 𝒟) drp qs = 0 := fun qs => by
        unfold condY; simp [hm]
      simp_rw [h0, zero_mul, Finset.sum_const_zero]
      exact zero_le_one
    · have hsum : ∑ qs : Fin h → Q, condY (liftHDist h 𝒟) drp qs = 1 := by
        unfold condY
        simp only [hm, ↓reduceIte, ← Finset.sum_div]
        have hmx : ∑ qs, liftHDist h 𝒟 (drp, qs) = margX (liftHDist h 𝒟) drp := rfl
        rw [hmx, div_self hm]
      calc
        ∑ qs : Fin h → Q, condY (liftHDist h 𝒟) drp qs * (if A.accept p (i, qs) then 1 else 0)
            ≤ ∑ qs : Fin h → Q, condY (liftHDist h 𝒟) drp qs := by
              apply Finset.sum_le_sum; intro qs _
              exact mul_le_of_le_one_right (condY_nonneg hL drp qs) (by split_ifs <;> norm_num)
        _ = 1 := hsum

-- `epsICond` lies in `[0, 1]`.
private theorem epsICond_mem_unit (hh : 0 < h) {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    (σ : Nat) (p : Fin (2 ^ P)) (i : Fin k) (drp : LiftHDB D Q h) :
    0 ≤ epsICond 𝒟 A σ p i drp ∧ epsICond 𝒟 A σ p i drp ≤ 1 := by
  have hL : IsDist (liftHDist h 𝒟) := isDist_liftHDist hh h𝒟
  unfold epsICond
  constructor
  · exact Finset.sum_nonneg fun qs _ => mul_nonneg (condY_nonneg hL drp qs)
      (by split_ifs <;> norm_num)
  · by_cases hm : margX (liftHDist h 𝒟) drp = 0
    · have h0 : ∀ qs, condY (liftHDist h 𝒟) drp qs = 0 := fun qs => by
        unfold condY; simp [hm]
      simp_rw [h0, zero_mul, Finset.sum_const_zero]
      exact zero_le_one
    · have hsum : ∑ qs : Fin h → Q, condY (liftHDist h 𝒟) drp qs = 1 := by
        unfold condY
        simp only [hm, ↓reduceIte, ← Finset.sum_div]
        have hmx : ∑ qs, liftHDist h 𝒟 (drp, qs) = margX (liftHDist h 𝒟) drp := rfl
        rw [hmx, div_self hm]
      calc
        ∑ qs : Fin h → Q, condY (liftHDist h 𝒟) drp qs *
            (if isGoodAt A σ p i drp.2.1 drp.2.2 (qs drp.2.1) then 1 else 0)
            ≤ ∑ qs : Fin h → Q, condY (liftHDist h 𝒟) drp qs := by
              apply Finset.sum_le_sum; intro qs _
              exact mul_le_of_le_one_right (condY_nonneg hL drp qs) (by split_ifs <;> norm_num)
        _ = 1 := hsum

-- Marginal of `liftHDist h 𝒟` on `(r, qs)` sums `d` and `pref` into `(1 / h) * prodDist (margY 𝒟) h qs`.
private theorem sum_liftHDist_d_pref {𝒟 : D × Q → ℝ} (_h𝒟 : IsDist 𝒟) (r : Fin h) (qs : Fin h → Q) :
    ∑ d : D, ∑ pref : Fin h → Option Q, liftHDist h 𝒟 ((d, r, pref), qs) =
      ((1 : ℝ) / h) * prodDist (margY 𝒟) h qs := by
  have hpref : ∀ d : D, ∑ pref : Fin h → Option Q, liftHDist h 𝒟 ((d, r, pref), qs) =
      ((1 : ℝ) / h) * (∏ j : Fin h, if j = r then 1 else margY 𝒟 (qs j)) * 𝒟 (d, qs r) := by
    intro d
    unfold liftHDist
    dsimp only
    simp
  simp_rw [hpref, ← Finset.mul_sum]
  have hm : ∑ d : D, 𝒟 (d, qs r) = margY 𝒟 (qs r) := rfl
  rw [hm, mul_assoc]
  congr 1
  unfold prodDist
  rw [← Finset.mul_prod_erase Finset.univ (fun j => margY 𝒟 (qs j)) (Finset.mem_univ r),
    mul_comm (margY 𝒟 (qs r))]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ (fun j => if j = r then (1 : ℝ) else margY 𝒟 (qs j))
    (Finset.mem_univ r)]
  simp only [↓reduceIte, one_mul]
  apply Finset.prod_congr rfl; intro j hj
  simp [Finset.ne_of_mem_erase hj]

-- Exact expression for `deltaI` over `prodDist (margY 𝒟) h`.
private theorem deltaI_eq_sum_qs (hh : 0 < h) {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    (p : Fin (2 ^ P)) (i : Fin k) :
    deltaI 𝒟 A p i =
      ∑ qs : Fin h → Q, prodDist (margY 𝒟) h qs * (if A.accept p (i, qs) then 1 else 0) := by
  have hL : IsDist (liftHDist h 𝒟) := isDist_liftHDist hh h𝒟
  unfold deltaI deltaICond
  simp_rw [Finset.mul_sum]
  have hmul : ∀ drp qs, margX (liftHDist h 𝒟) drp *
      (condY (liftHDist h 𝒟) drp qs * (if A.accept p (i, qs) then 1 else 0)) =
      liftHDist h 𝒟 (drp, qs) * (if A.accept p (i, qs) then 1 else 0) := by
    intro drp qs
    rw [← mul_assoc, margX_mul_condY hL drp qs]
  simp_rw [hmul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro qs _
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hr : ∀ r : Fin h, ∑ d : D, ∑ pref : Fin h → Option Q, liftHDist h 𝒟 ((d, r, pref), qs) =
      ((1 : ℝ) / h) * prodDist (margY 𝒟) h qs := fun r => sum_liftHDist_d_pref h𝒟 r qs
  simp_rw [hr, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh
  field_simp [hhpos.ne']

-- Exact expression for `epsI` over `prodDist (margY 𝒟) h` averaged over `r : Fin h`.
private theorem epsI_eq_sum_qs (hh : 0 < h) {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    (σ : Nat) (p : Fin (2 ^ P)) (i : Fin k) :
    epsI 𝒟 A σ p i =
      ∑ qs : Fin h → Q, prodDist (margY 𝒟) h qs *
        (((1 : ℝ) / h) * ∑ r : Fin h, if isGoodAt A σ p i r (prefixOf r qs) (qs r) then 1 else 0) := by
  have hL : IsDist (liftHDist h 𝒟) := isDist_liftHDist hh h𝒟
  unfold epsI epsICond
  simp_rw [Finset.mul_sum]
  have hmul : ∀ drp qs, margX (liftHDist h 𝒟) drp *
      (condY (liftHDist h 𝒟) drp qs *
        (if isGoodAt A σ p i drp.2.1 drp.2.2 (qs drp.2.1) then 1 else 0)) =
      liftHDist h 𝒟 (drp, qs) *
        (if isGoodAt A σ p i drp.2.1 drp.2.2 (qs drp.2.1) then 1 else 0) := by
    intro drp qs
    rw [← mul_assoc, margX_mul_condY hL drp qs]
  simp_rw [hmul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro qs _
  simp_rw [Fintype.sum_prod_type]
  have hr : ∀ r : Fin h, (∑ d : D, ∑ pref : Fin h → Option Q,
      liftHDist h 𝒟 ((d, r, pref), qs) * (if isGoodAt A σ p i r pref (qs r) then 1 else 0)) =
      prodDist (margY 𝒟) h qs * (((1 : ℝ) / h) *
        (if isGoodAt A σ p i r (prefixOf r qs) (qs r) then 1 else 0)) := by
    intro r
    have hzero_pref : ∀ pref : Fin h → Option Q, pref ≠ prefixOf r qs →
        ∀ d : D, liftHDist h 𝒟 ((d, r, pref), qs) = 0 := by
      intro pref hne d
      unfold liftHDist
      simp [hne]
    have hinner : ∀ d : D, ∑ pref : Fin h → Option Q,
        liftHDist h 𝒟 ((d, r, pref), qs) * (if isGoodAt A σ p i r pref (qs r) then 1 else 0) =
        liftHDist h 𝒟 ((d, r, prefixOf r qs), qs) *
          (if isGoodAt A σ p i r (prefixOf r qs) (qs r) then 1 else 0) := by
      intro d
      rw [Finset.sum_eq_single (prefixOf r qs)]
      · intro pref _ hne
        rw [hzero_pref pref hne d, zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    simp_rw [hinner, ← Finset.sum_mul]
    have hsum1 : ∑ d : D, liftHDist h 𝒟 ((d, r, prefixOf r qs), qs) =
        ∑ d : D, ∑ pref : Fin h → Option Q, liftHDist h 𝒟 ((d, r, pref), qs) := by
      apply Finset.sum_congr rfl; intro d _
      symm
      rw [Finset.sum_eq_single (prefixOf r qs)]
      · intro pref _ hne; exact hzero_pref pref hne d
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum1, sum_liftHDist_d_pref h𝒟 r qs, mul_assoc, mul_left_comm]
  rw [Finset.sum_comm]
  simp_rw [hr]

-- Strict monotonicity of finite positive products over `Fin k` for `0 < k`.
private theorem prod_fin_lt_prod_pos : ∀ {k : Nat} (_hk : 0 < k) {f g : Fin k → ℝ},
    (∀ i, 0 < f i) → (∀ i, f i < g i) → ∏ i : Fin k, f i < ∏ i : Fin k, g i
  | 0, hk, _, _, _, _ => absurd hk (Nat.lt_irrefl 0)
  | k + 1, _, f, g, hf, hlt => by
      cases k with
      | zero => simpa [Fin.prod_univ_one] using hlt 0
      | succ m =>
          rw [Fin.prod_univ_succ (f := f), Fin.prod_univ_succ (f := g)]
          have hf0 := hf 0
          have htail_pos : 0 < ∏ i : Fin (m + 1), f i.succ :=
            Finset.prod_pos fun i _ => hf i.succ
          have htail := prod_fin_lt_prod_pos (Nat.succ_pos m) (fun i => hf i.succ)
            (fun i => hlt i.succ)
          exact mul_lt_mul'' (hlt 0) htail hf0.le htail_pos.le

-- Pure finite-sequence pigeonhole telescope (`[PT06-E1]`): for any sequence `φ : Fin (h + 1) → Nat`
-- with `1 ≤ φ j`, `φ 0 ≤ σ`, and `φ h = 1`, there exists `r : Fin h` with
-- `min σ (φ r.castSucc) / σ^(1/h) ≤ φ r.succ`.
private theorem pt06_telescope_factor_exists {h σ : Nat} (hh : 1 ≤ h) (hσ : 1 ≤ σ)
    (φ : Fin (h + 1) → Nat) (hge1 : ∀ j : Fin (h + 1), 1 ≤ φ j)
    (hle0 : φ 0 ≤ σ) (hend : φ ⟨h, Nat.lt_succ_self h⟩ = 1) :
    ∃ r : Fin h,
      min (σ : ℝ) (φ r.castSucc : ℝ) / (σ : ℝ) ^ (1 / (h : ℝ)) ≤ (φ r.succ : ℝ) := by
  have hσpos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast hσ
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hpow_pos : (0 : ℝ) < (σ : ℝ) ^ (1 / (h : ℝ)) := Real.rpow_pos_of_pos hσpos _
  by_contra hnone
  push Not at hnone
  have hstep : ∀ r : Fin h, (σ : ℝ) ^ (1 / (h : ℝ)) * (φ r.succ : ℝ) < (φ r.castSucc : ℝ) := by
    intro r
    have hr := hnone r
    have hmul : (φ r.succ : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) < min (σ : ℝ) (φ r.castSucc : ℝ) :=
      (lt_div_iff₀ hpow_pos).mp hr
    calc
      (σ : ℝ) ^ (1 / (h : ℝ)) * (φ r.succ : ℝ) = (φ r.succ : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) :=
        mul_comm _ _
      _ < min (σ : ℝ) (φ r.castSucc : ℝ) := hmul
      _ ≤ (φ r.castSucc : ℝ) := min_le_right _ _
  have hpos_all : ∀ j : Fin (h + 1), (0 : ℝ) < (φ j : ℝ) := fun j => by
    exact_mod_cast hge1 j
  have hratio : ∀ r : Fin h, (σ : ℝ) ^ (1 / (h : ℝ)) < (φ r.castSucc : ℝ) / (φ r.succ : ℝ) :=
    fun r => (lt_div_iff₀ (hpos_all r.succ)).mpr (hstep r)
  have hprod_lt : ((σ : ℝ) ^ (1 / (h : ℝ))) ^ h <
      ∏ r : Fin h, ((φ r.castSucc : ℝ) / (φ r.succ : ℝ)) := by
    have hpow : ((σ : ℝ) ^ (1 / (h : ℝ))) ^ h =
        ∏ _r : Fin h, (σ : ℝ) ^ (1 / (h : ℝ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow]
    exact prod_fin_lt_prod_pos hh (fun _ => hpow_pos) hratio
  have hlhs : ((σ : ℝ) ^ (1 / (h : ℝ))) ^ h = (σ : ℝ) := by
    rw [← Real.rpow_natCast ((σ : ℝ) ^ (1 / (h : ℝ))) h, ← Real.rpow_mul hσpos.le]
    have hmul : (1 / (h : ℝ)) * (h : ℝ) = 1 := by field_simp [hhpos.ne']
    rw [hmul, Real.rpow_one]
  have hrhs : (∏ r : Fin h, ((φ r.castSucc : ℝ) / (φ r.succ : ℝ))) =
      (φ 0 : ℝ) / (φ ⟨h, Nat.lt_succ_self h⟩ : ℝ) := by
    let g : Fin (h + 1) → ℝ := fun j => (φ j : ℝ)
    have hne : ∀ j : Fin (h + 1), g j ≠ 0 := fun j => (hpos_all j).ne'
    have hprod_split : (∏ r : Fin h, (g r.castSucc / g r.succ)) =
        (∏ r : Fin h, g r.castSucc) / (∏ r : Fin h, g r.succ) := by
      simp only [Finset.prod_div_distrib]
    have hcast_prod : (∏ r : Fin h, g r.castSucc) * g ⟨h, Nat.lt_succ_self h⟩ =
        ∏ j : Fin (h + 1), g j :=
      (Fin.prod_univ_castSucc g).symm
    have hsucc_prod : g 0 * (∏ r : Fin h, g r.succ) = ∏ j : Fin (h + 1), g j :=
      (Fin.prod_univ_succ g).symm
    have heq : (∏ r : Fin h, g r.castSucc) * g ⟨h, Nat.lt_succ_self h⟩ =
        g 0 * (∏ r : Fin h, g r.succ) := hcast_prod.trans hsucc_prod.symm
    have hden : (∏ r : Fin h, g r.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ => hne r.succ
    have hlast : g ⟨h, Nat.lt_succ_self h⟩ ≠ 0 := hne _
    rw [hprod_split, div_eq_div_iff hden hlast]
    linarith
  have hle0R : (φ 0 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hle0
  have hendR : (φ ⟨h, Nat.lt_succ_self h⟩ : ℝ) = 1 := by exact_mod_cast hend
  rw [hlhs, hrhs, hendR, div_one] at hprod_lt
  linarith

/-- **`Lemma 9` (`PT06 §3.2`, repaired `h`-factor telescope `[PT06-E1]`):**
For any `h ≥ 1`, `σ ≥ 1`, distribution `𝒟`, `p : Fin (2 ^ P)`, and coordinate `i : Fin k`,
`δ_i(p) / h ≤ ε_i(p)`. -/
theorem pt06_lemma9_telescope {σ : Nat} (hh : 1 ≤ h) (hσ : 1 ≤ σ) {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    (p : Fin (2 ^ P)) (i : Fin k) :
    deltaI 𝒟 A p i / (h : ℝ) ≤ epsI 𝒟 A σ p i := by
  have hh0 : 0 < h := hh
  rw [deltaI_eq_sum_qs hh0 h𝒟 A p i, epsI_eq_sum_qs hh0 h𝒟 A σ p i, Finset.sum_div]
  apply Finset.sum_le_sum; intro qs _
  have hprod_nonneg : 0 ≤ prodDist (margY 𝒟) h qs :=
    Finset.prod_nonneg fun j _ => (isDist_margY h𝒟).nonneg _
  by_cases hacc : A.accept p (i, qs) = true
  · simp only [hacc, ↓reduceIte, mul_one]
    let φ : Fin (h + 1) → Nat := fun j => min σ (gammaSet A p i j.val qs).card
    have hmem_all : ∀ j : Fin (h + 1),
        firstAction (A.query p) (i, qs) ∈ gammaSet A p i j.val qs := fun j =>
      Finset.mem_image.mpr ⟨qs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl, hacc⟩, rfl⟩
    have hge1 : ∀ j : Fin (h + 1), 1 ≤ φ j := fun j =>
      le_min hσ (Finset.card_pos.mpr ⟨_, hmem_all j⟩)
    have hle0 : φ 0 ≤ σ := min_le_left _ _
    have hend : φ ⟨h, Nat.lt_succ_self h⟩ = 1 := by
      have hcard1 : (gammaSet A p i h qs).card = 1 := by
        have hsub : gammaSet A p i h qs = {firstAction (A.query p) (i, qs)} := by
          ext act
          simp only [gammaSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · rintro ⟨qs', ⟨hm, _⟩, rfl⟩
            have hqseq : qs' = qs := funext fun m => hm m m.isLt
            rw [hqseq]
          · rintro rfl
            exact ⟨qs, ⟨fun _ _ => rfl, hacc⟩, rfl⟩
        rw [hsub, Finset.card_singleton]
      dsimp only [φ]
      rw [hcard1]
      exact min_eq_right hσ
    obtain ⟨r, hr⟩ := pt06_telescope_factor_exists hh hσ φ hge1 hle0 hend
    have hgood : isGoodAt A σ p i r (prefixOf r qs) (qs r) := by
      dsimp only [isGoodAt]
      have hg0 : gammaSet A p i r.val (extendPref (prefixOf r qs) (qs r)) =
          gammaSet A p i r.val qs := by
        apply gammaSet_congr
        intro m hm
        simp [extendPref, prefixOf, hm]
      have hg1 : gammaSet A p i (r.val + 1)
          (Function.update (extendPref (prefixOf r qs) (qs r)) r (qs r)) =
          gammaSet A p i (r.val + 1) qs := by
        apply gammaSet_congr
        intro m hm
        by_cases hmr : m = r
        · subst hmr; simp
        · have hlt : m.val < r.val := by
            have hne : m.val ≠ r.val := fun h => hmr (Fin.ext h)
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) hne
          simp [hmr, extendPref, prefixOf, hlt]
      rw [hg0, hg1]
      refine ⟨⟨_, hmem_all r.castSucc⟩, ?_⟩
      have hφr : min (σ : ℝ) ((gammaSet A p i r.val qs).card : ℝ) =
          min (σ : ℝ) (φ r.castSucc : ℝ) := by
        change min (σ : ℝ) ((gammaSet A p i r.val qs).card : ℝ) =
          min (σ : ℝ) ((min σ (gammaSet A p i r.val qs).card : Nat) : ℝ)
        rw [Nat.cast_min, ← min_assoc, min_self]
      have hle_succ : (φ r.succ : ℝ) ≤ ((gammaSet A p i (r.val + 1) qs).card : ℝ) := by
        exact_mod_cast min_le_right σ (gammaSet A p i r.succ.val qs).card
      rw [hφr]
      exact le_trans hr hle_succ
    have hsum_ge : 1 ≤ ∑ r' : Fin h, if isGoodAt A σ p i r' (prefixOf r' qs) (qs r') then (1 : ℝ) else 0 := by
      have hterm : (if isGoodAt A σ p i r (prefixOf r qs) (qs r) then (1 : ℝ) else 0) = 1 := by
        simp [hgood]
      calc
        (1 : ℝ) = if isGoodAt A σ p i r (prefixOf r qs) (qs r) then 1 else 0 := hterm.symm
        _ ≤ ∑ r' : Fin h, if isGoodAt A σ p i r' (prefixOf r' qs) (qs r') then 1 else 0 :=
            Finset.single_le_sum
              (f := fun r' : Fin h =>
                if isGoodAt A σ p i r' (prefixOf r' qs) (qs r') then (1 : ℝ) else 0)
              (fun r' _ => by split_ifs <;> norm_num) (Finset.mem_univ r)
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have hmul_lhs : prodDist (margY 𝒟) h qs / (h : ℝ) = prodDist (margY 𝒟) h qs * ((1 : ℝ) / h * 1) := by
      ring
    rw [hmul_lhs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum_ge (by positivity)) hprod_nonneg
  · simp only [hacc, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_div]
    refine mul_nonneg hprod_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ?_))
    split_ifs <;> norm_num

/-- Explicit `(h = 2, σ = 4)` counterexample refuting PT06's unadjusted `(h - 1)`-factor
telescope `φ_1 / φ_h ≤ σ` (`[PT06-E1]`): with `(φ_1, φ_2, φ_3) = (4, 1, 1)`, the `(h - 1) = 1`
prefix satisfies `φ_1 / φ_2 = 4 > 4^{1/2} = 2` while `φ_1 / φ_2 ≤ 4` holds (`(h = 2)` requires
including `φ_2 / φ_3 = 1 ≤ 2`). -/
theorem lemma9_wrong_hm1_telescope_counterexample :
    let h : Nat := 2
    let σ : ℝ := 4
    let φ : Fin (h + 1) → ℝ := ![4, 1, 1]
    (φ 0 / φ 1 ≤ σ) ∧ ¬ (φ 0 / φ 1 ≤ σ ^ (1 / (h : ℝ))) ∧
      ∃ r : Fin h, φ r.castSucc / φ r.succ ≤ σ ^ (1 / (h : ℝ)) := by
  have hsqrt : (4 : ℝ) ^ (1 / ((2 : Nat) : ℝ)) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  refine ⟨by norm_num, by rw [hsqrt]; norm_num, ⟨1, by rw [hsqrt]; norm_num⟩⟩

end EliminationSetup

/-! ## Section 3: Hoeffding Concentration (`Lemmas 10–11`) & Fixed-Prefix `Lemma 7` -/

-- `2 < exp (7 / 10)` via 4-term Taylor partial sum (`Real.sum_le_exp_of_nonneg`).
private theorem two_lt_exp_seven_tenths : (2 : ℝ) < Real.exp (7 / 10) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
  have hsum : (2 : ℝ) < ∑ i ∈ Finset.range 4, (7 / 10 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  exact lt_of_lt_of_le hsum h

-- `16 < exp (33 / 10)` via 5-term Taylor partial sum (`Real.sum_le_exp_of_nonneg`).
private theorem sixteen_lt_exp_thirtythree_tenths : (16 : ℝ) < Real.exp (33 / 10) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 33 / 10) 5
  have hsum : (16 : ℝ) < ∑ i ∈ Finset.range 5, (33 / 10 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  exact lt_of_lt_of_le hsum h

/-- **`C = 128` Chernoff Union-Bound Certificate (`[PT06-E3]`):**
Whenever `1 ≤ P`, `1 ≤ h`, `0 < δ ≤ 1`, and `(P : ℝ) ≤ (δ / h)^3 * k / 128`, the union bound over
all `2^P` published strings satisfies `2^P * (2 * exp(-δ^2 * k / (32 * h^2))) ≤ δ / (8 * h)`. -/
theorem pt06_chernoff_union_bound_le {P h k : Nat} (hP_pos : 1 ≤ P) (hh : 1 ≤ h)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hP : (P : ℝ) ≤ (δ / (h : ℝ)) ^ 3 * (k : ℝ) / 128) :
    ((2 ^ P : Nat) : ℝ) * (2 * Real.exp (-δ ^ 2 * (k : ℝ) / (32 * (h : ℝ) ^ 2))) ≤
      δ / (8 * (h : ℝ)) := by
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  let u : ℝ := (h : ℝ) / δ
  have hu_ge1 : 1 ≤ u := (one_le_div hδ_pos).mpr (le_trans hδ_le (by exact_mod_cast hh))
  have hu_pos : 0 < u := by linarith
  have hk_ge : 128 * (P : ℝ) * u ^ 3 ≤ (k : ℝ) := by
    have hdiv : δ / (h : ℝ) = u⁻¹ := by simp [u]
    rw [hdiv, inv_pow] at hP
    have hu3_pos : 0 < u ^ 3 := pow_pos hu_pos 3
    have hmul : (P : ℝ) * (128 * u ^ 3) ≤ (k : ℝ) := by
      have h1 : (P : ℝ) ≤ (k : ℝ) / (128 * u ^ 3) := by
        calc
          (P : ℝ) ≤ (u ^ 3)⁻¹ * (k : ℝ) / 128 := hP
          _ = (k : ℝ) / (128 * u ^ 3) := by field_simp [hu_pos.ne']
      exact (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hk_ge_u3 : 128 * u ^ 3 ≤ (k : ℝ) := by
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_pos
    nlinarith [pow_pos hu_pos 3]
  -- Bound `2^P ≤ exp((7/10) * P)`.
  have h2P_le : ((2 ^ P : Nat) : ℝ) ≤ Real.exp ((7 / 10 : ℝ) * (P : ℝ)) := by
    have hpow : (2 : ℝ) ^ P ≤ (Real.exp (7 / 10)) ^ P :=
      pow_le_pow_left₀ (by norm_num) two_lt_exp_seven_tenths.le P
    rw [← Real.exp_nat_mul] at hpow
    have hmul : (P : ℝ) * (7 / 10 : ℝ) = (7 / 10 : ℝ) * (P : ℝ) := mul_comm _ _
    rw [hmul] at hpow
    simpa using hpow
  -- Combine exponents cleanly: `(7/10) * P - δ^2 * k / (32 * h^2) ≤ -(33/10) * u`.
  have hexp_arg : (7 / 10 : ℝ) * (P : ℝ) - δ ^ 2 * (k : ℝ) / (32 * (h : ℝ) ^ 2) ≤
      -(33 / 10 : ℝ) * u := by
    have hratio : δ ^ 2 * (k : ℝ) / (32 * (h : ℝ) ^ 2) = (k : ℝ) / (32 * u ^ 2) := by
      dsimp only [u]; field_simp [hδ_pos.ne', hhpos.ne']
    have hP_bound : (P : ℝ) ≤ (k : ℝ) / (128 * u ^ 2) := by
      have h1 : (P : ℝ) ≤ (k : ℝ) / (128 * u ^ 3) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h2 : (k : ℝ) / (128 * u ^ 3) ≤ (k : ℝ) / (128 * u ^ 2) := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        apply div_le_div_of_nonneg_left hk_nn (by positivity)
        have hu3 : u ^ 2 ≤ u ^ 3 := by
          have : u ^ 2 * 1 ≤ u ^ 2 * u := mul_le_mul_of_nonneg_left hu_ge1 (sq_nonneg u)
          simpa [pow_succ] using this
        linarith
      exact le_trans h1 h2
    have hku : 128 * u ≤ (k : ℝ) / u ^ 2 := by
      rw [le_div_iff₀ (pow_pos hu_pos 2)]
      have hpow : 128 * u * u ^ 2 = 128 * u ^ 3 := by ring
      linarith
    rw [hratio]
    have hstep1 : (7 / 10 : ℝ) * (P : ℝ) - (k : ℝ) / (32 * u ^ 2) ≤
        -((33 / 1280 : ℝ) * ((k : ℝ) / u ^ 2)) := by
      have h7 : (7 / 10 : ℝ) * (P : ℝ) ≤ (7 / 1280 : ℝ) * ((k : ℝ) / u ^ 2) := by
        calc
          (7 / 10 : ℝ) * (P : ℝ) ≤ (7 / 10 : ℝ) * ((k : ℝ) / (128 * u ^ 2)) :=
            mul_le_mul_of_nonneg_left hP_bound (by norm_num)
          _ = (7 / 1280 : ℝ) * ((k : ℝ) / u ^ 2) := by ring
      have h32 : (k : ℝ) / (32 * u ^ 2) = (40 / 1280 : ℝ) * ((k : ℝ) / u ^ 2) := by ring
      linarith
    have hstep2 : -((33 / 1280 : ℝ) * ((k : ℝ) / u ^ 2)) ≤ -(33 / 10 : ℝ) * u := by
      linarith
    exact le_trans hstep1 hstep2
  -- Show `16 * u ≤ exp((33/10) * u)`.
  have h16u_le : 16 * u ≤ Real.exp ((33 / 10 : ℝ) * u) := by
    have hsplit : (33 / 10 : ℝ) * u = (33 / 10 : ℝ) + (33 / 10 : ℝ) * (u - 1) := by ring
    rw [hsplit, Real.exp_add]
    have h1 : (1 : ℝ) + (33 / 10 : ℝ) * (u - 1) ≤ Real.exp ((33 / 10 : ℝ) * (u - 1)) := by
      have h := Real.add_one_le_exp ((33 / 10 : ℝ) * (u - 1))
      linarith
    have h2 : u ≤ Real.exp ((33 / 10 : ℝ) * (u - 1)) := by
      have hlin : u ≤ 1 + (33 / 10 : ℝ) * (u - 1) := by linarith
      exact le_trans hlin h1
    have h0 : 0 ≤ u := hu_pos.le
    calc
      16 * u ≤ Real.exp (33 / 10) * u :=
        mul_le_mul_of_nonneg_right sixteen_lt_exp_thirtythree_tenths.le h0
      _ ≤ Real.exp (33 / 10) * Real.exp ((33 / 10 : ℝ) * (u - 1)) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have h8u : 2 * Real.exp (-(33 / 10 : ℝ) * u) ≤ 1 / (8 * u) := by
    rw [show (-(33 / 10 : ℝ) * u) = -((33 / 10 : ℝ) * u) by ring, Real.exp_neg]
    rw [le_div_iff₀ (by positivity)]
    have hexp_pos : 0 < Real.exp ((33 / 10 : ℝ) * u) := Real.exp_pos _
    calc
      2 * (Real.exp ((33 / 10 : ℝ) * u))⁻¹ * (8 * u)
          = (16 * u) * (Real.exp ((33 / 10 : ℝ) * u))⁻¹ := by ring
      _ ≤ Real.exp ((33 / 10 : ℝ) * u) * (Real.exp ((33 / 10 : ℝ) * u))⁻¹ :=
          mul_le_mul_of_nonneg_right h16u_le (inv_nonneg.mpr hexp_pos.le)
      _ = 1 := mul_inv_cancel₀ hexp_pos.ne'
  have h1u : 1 / (8 * u) = δ / (8 * (h : ℝ)) := by
    dsimp only [u]; field_simp [hδ_pos.ne', hhpos.ne']
  calc
    ((2 ^ P : Nat) : ℝ) * (2 * Real.exp (-δ ^ 2 * (k : ℝ) / (32 * (h : ℝ) ^ 2)))
        ≤ Real.exp ((7 / 10 : ℝ) * (P : ℝ)) *
            (2 * Real.exp (-δ ^ 2 * (k : ℝ) / (32 * (h : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_right h2P_le (by positivity)
    _ = 2 * Real.exp ((7 / 10 : ℝ) * (P : ℝ) - δ ^ 2 * (k : ℝ) / (32 * (h : ℝ) ^ 2)) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ 2 * Real.exp (-(33 / 10 : ℝ) * u) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by norm_num)
    _ ≤ 1 / (8 * u) := h8u
    _ = δ / (8 * (h : ℝ)) := h1u

section ProbSpace

variable {D Q : Type} [Fintype D] [Fintype Q] [DecidableEq Q]

/-- `ProbDist` wrapper around `margX (liftHDist h 𝒟)`. -/
noncomputable def drpProbDist (h : Nat) (hh : 0 < h) (𝒟 : D × Q → ℝ) (h𝒟 : IsDist 𝒟) :
    PNP.IK10MomentMethodChernoffCore.ProbDist (LiftHDB D Q h) where
  p := margX (liftHDist h 𝒟)
  nonneg := (isDist_margX (isDist_liftHDist hh h𝒟)).nonneg
  sum_one := (isDist_margX (isDist_liftHDist hh h𝒟)).sum_eq_one

/-- Product `ProbDist` on `Fin k → LiftHDB D Q h` matching `prodDist (margX (liftHDist h 𝒟)) k`. -/
noncomputable def dsProdProbDist (h k : Nat) (hh : 0 < h) (𝒟 : D × Q → ℝ) (h𝒟 : IsDist 𝒟) :
    PNP.IK10MomentMethodChernoffCore.ProbDist (Fin k → LiftHDB D Q h) :=
  PNP.BassilySmithShuffleSeparationCore.prodSeqProbDist (LiftHDB D Q h) k
    (fun _ => drpProbDist h hh 𝒟 h𝒟)

-- Pointwise identity between `(dsProdProbDist ...).p` and `prodDist (margX (liftHDist h 𝒟)) k`.
private theorem dsProdProbDist_p_eq (h : Nat) (hh : 0 < h) (𝒟 : D × Q → ℝ) (h𝒟 : IsDist 𝒟) :
    ∀ (k : Nat) (ds : Fin k → LiftHDB D Q h),
      (dsProdProbDist h k hh 𝒟 h𝒟).p ds = prodDist (margX (liftHDist h 𝒟)) k ds
  | 0, ds => by
      have huniq : ∀ g : Fin 0 → LiftHDB D Q h, g = ds := fun g => funext fun i => Fin.elim0 i
      have hsum : ∑ g : Fin 0 → LiftHDB D Q h, (dsProdProbDist h 0 hh 𝒟 h𝒟).p g = 1 :=
        (dsProdProbDist h 0 hh 𝒟 h𝒟).sum_one
      have h1 : ∑ g : Fin 0 → LiftHDB D Q h, (dsProdProbDist h 0 hh 𝒟 h𝒟).p g =
          (dsProdProbDist h 0 hh 𝒟 h𝒟).p ds := by
        rw [Finset.sum_eq_single ds (fun g _ hne => absurd (huniq g) hne)
          (fun hm => absurd (Finset.mem_univ ds) hm)]
      rw [← h1, hsum]
      unfold prodDist
      simp
  | k + 1, ds => by
      have ih := dsProdProbDist_p_eq h hh 𝒟 h𝒟 k (fun i => ds i.succ)
      change (drpProbDist h hh 𝒟 h𝒟).p (ds 0) *
        (dsProdProbDist h k hh 𝒟 h𝒟).p (fun i => ds i.succ) = _
      rw [ih]
      unfold drpProbDist prodDist
      rw [Fin.prod_univ_succ]

-- Expectation of a single-coordinate function under `drpProbDist`.
private theorem expect_epsICond_eq {h k S w T P : Nat} (hh : 0 < h) {𝒟 : D × Q → ℝ}
    (h𝒟 : IsDist 𝒟)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    (σ : Nat) (p : Fin (2 ^ P)) (i : Fin k) :
    PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (epsICond 𝒟 A σ p i) =
      epsI 𝒟 A σ p i := rfl

-- Expectation of `deltaICond` under `drpProbDist`.
private theorem expect_deltaICond_eq {h k S w T P : Nat} (hh : 0 < h) {𝒟 : D × Q → ℝ}
    (h𝒟 : IsDist 𝒟)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    (p : Fin (2 ^ P)) (i : Fin k) :
    PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (deltaICond 𝒟 A p i) =
      deltaI 𝒟 A p i := rfl

-- Union bound over a finite family of events under `ProbDist`.
private theorem probEvent_exists_le_sum {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (D : PNP.IK10MomentMethodChernoffCore.ProbDist Ω) (E : ι → Ω → Prop)
    [∀ a, DecidablePred (E a)] [DecidablePred (fun ω => ∃ a, E a ω)] :
    PNP.IK10MomentMethodChernoffCore.probEvent D (fun ω => ∃ a, E a ω) ≤
      ∑ a : ι, PNP.IK10MomentMethodChernoffCore.probEvent D (E a) := by
  unfold PNP.IK10MomentMethodChernoffCore.probEvent
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro ω _
  by_cases hex : ∃ a, E a ω
  · obtain ⟨a0, ha0⟩ := hex
    have hex' : ∃ a, E a ω := ⟨a0, ha0⟩
    simp only [hex', ↓reduceIte]
    calc
      D.p ω = (if E a0 ω then D.p ω else 0) := by simp [ha0]
      _ ≤ ∑ a : ι, (if E a ω then D.p ω else 0) :=
          Finset.single_le_sum (f := fun a : ι => if E a ω then D.p ω else 0)
            (fun a _ => by split_ifs; exact D.nonneg ω; exact le_rfl)
            (Finset.mem_univ a0)
  · simp only [hex, ↓reduceIte]
    exact Finset.sum_nonneg fun a _ => by split_ifs; exact D.nonneg ω; exact le_rfl

/-- **`Lemma 10` (`PT06 §3.2`, uniform over `p` via `C = 128` `[PT06-E3]`):**
Whenever `1 ≤ P`, `1 ≤ h, k, σ`, `0 < δ ≤ 1`, and `(P : ℝ) ≤ (δ / h)^3 * k / 128`,
under `dsProdProbDist` the probability that ANY `p : Fin (2 ^ P)` violates
`ε*(p | ds) ≥ δ*(p) / h - δ / (4 * h)` is at most `δ / (8 * h)`. -/
theorem pt06_lemma10_eps_hoeffding {h k S w T P σ : Nat} (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hσ : 1 ≤ σ) (hP_pos : 1 ≤ P) {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hP : (P : ℝ) ≤ (δ / (h : ℝ)) ^ 3 * (k : ℝ) / 128) :
    PNP.IK10MomentMethodChernoffCore.probEvent (dsProdProbDist h k hh 𝒟 h𝒟)
      (fun ds => ∃ p : Fin (2 ^ P),
        epsStarCond 𝒟 A σ p ds < deltaStar 𝒟 A p / (h : ℝ) - δ / (4 * (h : ℝ))) ≤
      δ / (8 * (h : ℝ)) := by
  classical
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let η : ℝ := (δ / (4 * (h : ℝ))) * (k : ℝ)
  have hη_nonneg : 0 ≤ η := by positivity
  have hperP : ∀ p : Fin (2 ^ P),
      PNP.IK10MomentMethodChernoffCore.probEvent (dsProdProbDist h k hh 𝒟 h𝒟)
        (fun ds => epsStarCond 𝒟 A σ p ds < deltaStar 𝒟 A p / (h : ℝ) - δ / (4 * (h : ℝ))) ≤
      2 * Real.exp (-δ ^ 2 * (k : ℝ) / (32 * (h : ℝ) ^ 2)) := by
    intro p
    let X : Fin k → LiftHDB D Q h → ℝ := fun i drp => epsICond 𝒟 A σ p i drp
    have hbd : ∀ i drp, |X i drp -
        PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (X i)| ≤ 1 := by
      intro i drp
      have hx := epsICond_mem_unit hh h𝒟 A σ p i drp
      have he : 0 ≤ PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (X i) ∧
          PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (X i) ≤ 1 := by
        constructor
        · unfold PNP.IK10MomentMethodChernoffCore.expect
          exact Finset.sum_nonneg fun a _ =>
            mul_nonneg ((drpProbDist h hh 𝒟 h𝒟).nonneg a) (epsICond_mem_unit hh h𝒟 A σ p i a).1
        · calc
            PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (X i)
                ≤ PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (fun _ => 1) :=
                  PNP.IK10MomentMethodChernoffCore.expect_le_expect _
                    (fun a => (epsICond_mem_unit hh h𝒟 A σ p i a).2)
            _ = 1 := PNP.IK10MomentMethodChernoffCore.expect_const _ 1
      rw [abs_le]
      constructor <;> linarith
    have hhoeff := PNP.BassilySmithShuffleSeparationCore.hoeffding_prodSeq_le
      hk (fun _ => drpProbDist h hh 𝒟 h𝒟) X zero_lt_one hη_nonneg hbd
    have hmono : PNP.IK10MomentMethodChernoffCore.probEvent (dsProdProbDist h k hh 𝒟 h𝒟)
        (fun ds => epsStarCond 𝒟 A σ p ds < deltaStar 𝒟 A p / (h : ℝ) - δ / (4 * (h : ℝ))) ≤
        PNP.IK10MomentMethodChernoffCore.probEvent (dsProdProbDist h k hh 𝒟 h𝒟)
          (fun ds => η ≤ |∑ i : Fin k, (X i (ds i) -
            PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (X i))|) := by
      apply PNP.IK10MomentMethodChernoffCore.probEvent_mono
      intro ds hlt
      have h9 : deltaStar 𝒟 A p / (h : ℝ) ≤ epsStar 𝒟 A σ p := by
        unfold deltaStar epsStar
        rw [mul_div_assoc, Finset.sum_div]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => pt06_lemma9_telescope hh hσ h𝒟 A p i) (by positivity)
      have hlt2 : epsStarCond 𝒟 A σ p ds < epsStar 𝒟 A σ p - δ / (4 * (h : ℝ)) := by linarith
      have hexp_eq : ∑ i : Fin k,
          PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (X i) =
          (k : ℝ) * epsStar 𝒟 A σ p := by
        unfold epsStar
        have hsum : ∑ i : Fin k,
            PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (X i) =
            ∑ i : Fin k, epsI 𝒟 A σ p i := by
          apply Finset.sum_congr rfl; intro i _; exact expect_epsICond_eq hh h𝒟 A σ p i
        rw [hsum]
        field_simp [hkpos.ne']
      have hcond_eq : ∑ i : Fin k, X i (ds i) = (k : ℝ) * epsStarCond 𝒟 A σ p ds := by
        unfold epsStarCond X
        field_simp [hkpos.ne']
      have hsum_diff : ∑ i : Fin k,
          (X i (ds i) - PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (X i)) =
          (k : ℝ) * (epsStarCond 𝒟 A σ p ds - epsStar 𝒟 A σ p) := by
        rw [Finset.sum_sub_distrib, hcond_eq, hexp_eq]
        ring
      rw [hsum_diff, abs_mul, abs_of_pos hkpos]
      have hneg : δ / (4 * (h : ℝ)) < |epsStarCond 𝒟 A σ p ds - epsStar 𝒟 A σ p| := by
        have : δ / (4 * (h : ℝ)) < -(epsStarCond 𝒟 A σ p ds - epsStar 𝒟 A σ p) := by linarith
        exact lt_of_lt_of_le this (neg_le_abs _)
      dsimp only [η]
      nlinarith
    have hexp_eq : -η ^ 2 / (2 * (k : ℝ) * (1 : ℝ) ^ 2) =
        -δ ^ 2 * (k : ℝ) / (32 * (h : ℝ) ^ 2) := by
      dsimp only [η]; field_simp [hkpos.ne', hhpos.ne']; ring
    rw [hexp_eq] at hhoeff
    exact le_trans hmono hhoeff
  calc
    PNP.IK10MomentMethodChernoffCore.probEvent (dsProdProbDist h k hh 𝒟 h𝒟)
        (fun ds => ∃ p : Fin (2 ^ P),
          epsStarCond 𝒟 A σ p ds < deltaStar 𝒟 A p / (h : ℝ) - δ / (4 * (h : ℝ)))
        ≤ ∑ p : Fin (2 ^ P),
            PNP.IK10MomentMethodChernoffCore.probEvent (dsProdProbDist h k hh 𝒟 h𝒟)
              (fun ds => epsStarCond 𝒟 A σ p ds < deltaStar 𝒟 A p / (h : ℝ) - δ / (4 * (h : ℝ))) :=
          probEvent_exists_le_sum (dsProdProbDist h k hh 𝒟 h𝒟) _
    _ ≤ ∑ _p : Fin (2 ^ P), 2 * Real.exp (-δ ^ 2 * (k : ℝ) / (32 * (h : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun p _ => hperP p
    _ = ((2 ^ P : Nat) : ℝ) * (2 * Real.exp (-δ ^ 2 * (k : ℝ) / (32 * (h : ℝ) ^ 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    _ ≤ δ / (8 * (h : ℝ)) := pt06_chernoff_union_bound_le hP_pos hh hδ_pos hδ_le hP

/-- **`Lemma 11` (`PT06 §3.2`, uniform over `p` via `C = 128` `[PT06-E3]`):**
Under the same hypotheses as `pt06_lemma10_eps_hoeffding`, the probability that ANY
`p : Fin (2 ^ P)` violates `δ*(p | ds) ≤ δ*(p) + δ / 4` is at most `δ / 8`. -/
theorem pt06_lemma11_delta_hoeffding {h k S w T P : Nat} (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hP_pos : 1 ≤ P) {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hP : (P : ℝ) ≤ (δ / (h : ℝ)) ^ 3 * (k : ℝ) / 128) :
    PNP.IK10MomentMethodChernoffCore.probEvent (dsProdProbDist h k hh 𝒟 h𝒟)
      (fun ds => ∃ p : Fin (2 ^ P), deltaStar 𝒟 A p + δ / 4 < deltaStarCond 𝒟 A p ds) ≤
      δ / 8 := by
  classical
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let η : ℝ := (δ / 4) * (k : ℝ)
  have hη_nonneg : 0 ≤ η := by positivity
  have hperP : ∀ p : Fin (2 ^ P),
      PNP.IK10MomentMethodChernoffCore.probEvent (dsProdProbDist h k hh 𝒟 h𝒟)
        (fun ds => deltaStar 𝒟 A p + δ / 4 < deltaStarCond 𝒟 A p ds) ≤
      2 * Real.exp (-δ ^ 2 * (k : ℝ) / (32 * (h : ℝ) ^ 2)) := by
    intro p
    let X : Fin k → LiftHDB D Q h → ℝ := fun i drp => deltaICond 𝒟 A p i drp
    have hbd : ∀ i drp, |X i drp -
        PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (X i)| ≤ 1 := by
      intro i drp
      have he : 0 ≤ PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (X i) ∧
          PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (X i) ≤ 1 := by
        constructor
        · unfold PNP.IK10MomentMethodChernoffCore.expect
          exact Finset.sum_nonneg fun a _ =>
            mul_nonneg ((drpProbDist h hh 𝒟 h𝒟).nonneg a) (deltaICond_mem_unit hh h𝒟 A p i a).1
        · calc
            PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (X i)
                ≤ PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (fun _ => 1) :=
                  PNP.IK10MomentMethodChernoffCore.expect_le_expect _
                    (fun a => (deltaICond_mem_unit hh h𝒟 A p i a).2)
            _ = 1 := PNP.IK10MomentMethodChernoffCore.expect_const _ 1
      have hx := deltaICond_mem_unit hh h𝒟 A p i drp
      rw [abs_le]
      constructor <;> linarith
    have hhoeff := PNP.BassilySmithShuffleSeparationCore.hoeffding_prodSeq_le
      hk (fun _ => drpProbDist h hh 𝒟 h𝒟) X zero_lt_one hη_nonneg hbd
    have hmono : PNP.IK10MomentMethodChernoffCore.probEvent (dsProdProbDist h k hh 𝒟 h𝒟)
        (fun ds => deltaStar 𝒟 A p + δ / 4 < deltaStarCond 𝒟 A p ds) ≤
        PNP.IK10MomentMethodChernoffCore.probEvent (dsProdProbDist h k hh 𝒟 h𝒟)
          (fun ds => η ≤ |∑ i : Fin k, (X i (ds i) -
            PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (X i))|) := by
      apply PNP.IK10MomentMethodChernoffCore.probEvent_mono
      intro ds hlt
      have hexp_eq : ∑ i : Fin k,
          PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (X i) =
          (k : ℝ) * deltaStar 𝒟 A p := by
        unfold deltaStar
        have hsum : ∑ i : Fin k,
            PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (X i) =
            ∑ i : Fin k, deltaI 𝒟 A p i := by
          apply Finset.sum_congr rfl; intro i _; exact expect_deltaICond_eq hh h𝒟 A p i
        rw [hsum]
        field_simp [hkpos.ne']
      have hcond_eq : ∑ i : Fin k, X i (ds i) = (k : ℝ) * deltaStarCond 𝒟 A p ds := by
        unfold deltaStarCond X
        field_simp [hkpos.ne']
      have hsum_diff : ∑ i : Fin k,
          (X i (ds i) - PNP.IK10MomentMethodChernoffCore.expect (drpProbDist h hh 𝒟 h𝒟) (X i)) =
          (k : ℝ) * (deltaStarCond 𝒟 A p ds - deltaStar 𝒟 A p) := by
        rw [Finset.sum_sub_distrib, hcond_eq, hexp_eq]
        ring
      rw [hsum_diff, abs_mul, abs_of_pos hkpos]
      have hpos : δ / 4 < |deltaStarCond 𝒟 A p ds - deltaStar 𝒟 A p| := by
        have : δ / 4 < deltaStarCond 𝒟 A p ds - deltaStar 𝒟 A p := by linarith
        exact lt_of_lt_of_le this (le_abs_self _)
      dsimp only [η]
      nlinarith
    have hexp_le : 2 * Real.exp (-η ^ 2 / (2 * (k : ℝ) * (1 : ℝ) ^ 2)) ≤
        2 * Real.exp (-δ ^ 2 * (k : ℝ) / (32 * (h : ℝ) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Real.exp_le_exp]
      have hl : -η ^ 2 / (2 * (k : ℝ) * (1 : ℝ) ^ 2) = -δ ^ 2 * (k : ℝ) / 32 := by
        dsimp only [η]; field_simp [hkpos.ne']; ring
      rw [hl]
      have hh2 : (1 : ℝ) ≤ (h : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        nlinarith
      have hnum : 0 ≤ δ ^ 2 * (k : ℝ) := by positivity
      have hdiv : δ ^ 2 * (k : ℝ) / (32 * (h : ℝ) ^ 2) ≤ δ ^ 2 * (k : ℝ) / 32 := by
        apply div_le_div_of_nonneg_left hnum (by positivity)
        linarith
      have hneg := neg_le_neg hdiv
      have hL : -δ ^ 2 * (k : ℝ) / 32 = -(δ ^ 2 * (k : ℝ) / 32) := by ring
      have hR : -δ ^ 2 * (k : ℝ) / (32 * (h : ℝ) ^ 2) =
          -(δ ^ 2 * (k : ℝ) / (32 * (h : ℝ) ^ 2)) := by ring
      rw [hL, hR]
      exact hneg
    exact le_trans (le_trans hmono hhoeff) hexp_le
  have h1 : PNP.IK10MomentMethodChernoffCore.probEvent (dsProdProbDist h k hh 𝒟 h𝒟)
      (fun ds => ∃ p : Fin (2 ^ P), deltaStar 𝒟 A p + δ / 4 < deltaStarCond 𝒟 A p ds) ≤
      δ / (8 * (h : ℝ)) := by
    calc
      PNP.IK10MomentMethodChernoffCore.probEvent (dsProdProbDist h k hh 𝒟 h𝒟)
          (fun ds => ∃ p : Fin (2 ^ P), deltaStar 𝒟 A p + δ / 4 < deltaStarCond 𝒟 A p ds)
          ≤ ∑ p : Fin (2 ^ P),
              PNP.IK10MomentMethodChernoffCore.probEvent (dsProdProbDist h k hh 𝒟 h𝒟)
                (fun ds => deltaStar 𝒟 A p + δ / 4 < deltaStarCond 𝒟 A p ds) :=
            probEvent_exists_le_sum (dsProdProbDist h k hh 𝒟 h𝒟) _
      _ ≤ ∑ _p : Fin (2 ^ P), 2 * Real.exp (-δ ^ 2 * (k : ℝ) / (32 * (h : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun p _ => hperP p
      _ = ((2 ^ P : Nat) : ℝ) * (2 * Real.exp (-δ ^ 2 * (k : ℝ) / (32 * (h : ℝ) ^ 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      _ ≤ δ / (8 * (h : ℝ)) := pt06_chernoff_union_bound_le hP_pos hh hδ_pos hδ_le hP
  have hdiv_le : δ / (8 * (h : ℝ)) ≤ δ / 8 := by
    apply div_le_div_of_nonneg_left hδ_pos.le (by norm_num)
    have h1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    linarith
  exact le_trans h1 hdiv_le

-- `deltaStarCond (A.pub ds) ds` averages to `A.acceptProb (directSumDist k (liftHDist h 𝒟))`.
private theorem expect_deltaStarCond_eq {h k S w T P : Nat} (hh : 1 ≤ h) (_hk : 1 ≤ k)
    {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P) :
    PNP.IK10MomentMethodChernoffCore.expect (dsProdProbDist h k hh 𝒟 h𝒟)
      (fun ds => deltaStarCond 𝒟 A (A.pub ds) ds) =
      A.acceptProb (directSumDist k (liftHDist h 𝒟)) := by
  unfold PNP.IK10MomentMethodChernoffCore.expect deltaStarCond deltaICond
    PubCellProbeDS.acceptProb directSumDist
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro ds _
  rw [dsProdProbDist_p_eq h hh 𝒟 h𝒟 k ds]
  dsimp only
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro qs _
  ring

-- Distribution of `(r_i, pref_i)` induced by `liftHDist h 𝒟`.
private noncomputable def rpWeight (h : Nat) (𝒟 : D × Q → ℝ) :
    Fin h × (Fin h → Option Q) → ℝ :=
  fun rp => ((1 : ℝ) / h) * prefixWeight 𝒟 rp.1 rp.2

-- `rpWeight` is a probability distribution on `Fin h × (Fin h → Option Q)`.
private theorem isDist_rpWeight {h : Nat} (hh : 1 ≤ h) {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟) :
    IsDist (rpWeight h 𝒟) := by
  refine ⟨fun rp => mul_nonneg (by positivity) (prefixWeight_nonneg h𝒟 rp.1 rp.2), ?_⟩
  have hsum : ∑ d : D, margX 𝒟 d = 1 := (isDist_margX h𝒟).sum_eq_one
  have hmarg_lift : ∑ rp : Fin h × (Fin h → Option Q), ∑ d : D,
      margX (liftHDist h 𝒟) (d, rp.1, rp.2) = 1 := by
    have h1 := (isDist_margX (isDist_liftHDist hh h𝒟)).sum_eq_one
    rw [Fintype.sum_prod_type] at h1
    rw [Finset.sum_comm] at h1
    exact h1
  have hfac : ∑ rp : Fin h × (Fin h → Option Q), ∑ d : D,
      margX (liftHDist h 𝒟) (d, rp.1, rp.2) =
      ∑ rp : Fin h × (Fin h → Option Q), rpWeight h 𝒟 rp := by
    apply Finset.sum_congr rfl; intro rp _
    have hd : ∀ d : D, margX (liftHDist h 𝒟) (d, rp.1, rp.2) =
        rpWeight h 𝒟 rp * margX 𝒟 d := fun d => margX_liftHDist h𝒟 d rp.1 rp.2
    simp_rw [hd, ← Finset.mul_sum, hsum, mul_one]
  rw [← hfac, hmarg_lift]

-- `prodDist (margX (liftHDist h 𝒟)) k (dsOf d rp) = prodDist (margX 𝒟) k d * prodDist (rpWeight h 𝒟) k rp`.
private theorem prodDist_liftH_split {h k : Nat} {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟)
    (d : Fin k → D) (rp : Fin k → Fin h × (Fin h → Option Q)) :
    prodDist (margX (liftHDist h 𝒟)) k (fun i => (d i, (rp i).1, (rp i).2)) =
      prodDist (margX 𝒟) k d * prodDist (rpWeight h 𝒟) k rp := by
  unfold prodDist
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  rw [margX_liftHDist h𝒟 (d i) (rp i).1 (rp i).2]
  unfold rpWeight
  ring

-- Single-coordinate marginal expectation under `prodDist μ k`.
private theorem sum_prodDist_coord_local {α : Type} [Fintype α] {μ : α → ℝ}
    (hμ : IsDist μ) (k : Nat) (i : Fin k) (f : α → ℝ) :
    ∑ ds : Fin k → α, prodDist μ k ds * f (ds i) = ∑ a : α, μ a * f a := by
  classical
  let rest := {j : Fin k // j ≠ i}
  let e : (Fin k → α) ≃ α × (rest → α) :=
    { toFun := fun ds => (ds i, fun j => ds j.1)
      invFun := fun p j => if hj : j = i then p.1 else p.2 ⟨j, hj⟩
      left_inv := fun ds => funext fun j => by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      right_inv := fun ⟨a, g⟩ => by
        refine Prod.ext (by simp) (funext fun j => ?_)
        dsimp only
        split_ifs with hj
        · exact absurd hj j.2
        · rfl }
  have hprod : ∀ ds : Fin k → α, prodDist μ k ds =
      μ (ds i) * ∏ j : rest, μ (ds j.1) := by
    intro ds
    unfold prodDist
    rw [← Finset.mul_prod_erase Finset.univ (fun j => μ (ds j)) (Finset.mem_univ i)]
    congr 1
    rw [← Finset.prod_subtype (Finset.univ.erase i)
      (fun j => Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j)))
      (fun j => μ (ds j))]
  rw [Fintype.sum_equiv e
    (fun ds => prodDist μ k ds * f (ds i))
    (fun ag => (μ ag.1 * f ag.1) * ∏ j : rest, μ (ag.2 j))
    (fun ds => by dsimp only [e, Equiv.coe_fn_mk]; rw [hprod ds]; ring)]
  rw [Fintype.sum_prod_type]
  have hrest : ∑ g : rest → α, ∏ j : rest, μ (g j) = 1 := by
    have hps := (Fintype.prod_sum (fun (_ : rest) (a : α) => μ a)).symm
    rw [hps]
    simp_rw [hμ.sum_eq_one, Finset.prod_const_one]
  calc
    ∑ a : α, ∑ g : rest → α, (μ a * f a) * ∏ j : rest, μ (g j)
        = ∑ a : α, (μ a * f a) * ∑ g : rest → α, ∏ j : rest, μ (g j) := by
          apply Finset.sum_congr rfl; intro a _; exact (Finset.mul_sum _ _ _).symm
    _ = ∑ a : α, μ a * f a := by rw [hrest]; simp

-- Weighted-sum upper bound witnesses existence of a positive-weight point attaining `≥ t`.
private theorem exists_ge_of_weighted_sum_ge {α : Type} [Fintype α] {w f : α → ℝ}
    (hw : IsDist w) {t : ℝ} (hsum : t ≤ ∑ a : α, w a * f a) :
    ∃ a : α, 0 < w a ∧ t ≤ f a := by
  by_contra hnone
  push Not at hnone
  have hlt : ∑ a : α, w a * f a < ∑ a : α, w a * t := by
    have hex : ∃ a0 : α, 0 < w a0 := by
      by_contra hn
      push Not at hn
      have h0 : ∑ a : α, w a = 0 := Finset.sum_eq_zero fun a _ =>
        le_antisymm (hn a) (hw.nonneg a)
      linarith [hw.sum_eq_one]
    obtain ⟨a0, ha0⟩ := hex
    apply Finset.sum_lt_sum
    · intro a _
      rcases (hw.nonneg a).eq_or_lt with hz | hpos
      · rw [← hz]; simp
      · exact mul_le_mul_of_nonneg_left (hnone a hpos).le hpos.le
    · exact ⟨a0, Finset.mem_univ a0, mul_lt_mul_of_pos_left (hnone a0 ha0) ha0⟩
  have hrhs : ∑ a : α, w a * t = t := by rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]
  linarith

/-- **`Lemma 7` (`PT06 §3.2`, repaired `δ / (4 * h)` `[PT06-E2]`):**
Whenever `1 ≤ h, k, σ`, `0 < δ ≤ 1`, `(P : ℝ) ≤ (δ / h)^3 * k / 128`, and
`δ ≤ A.acceptProb (directSumDist k (liftHDist h 𝒟))`, there exists `(rStar, prefStar)` with
`∀ i, ValidPrefix (rStar i) (prefStar i)` and `0 < prefixWeight 𝒟 (rStar i) (prefStar i)` such
that `E_{d ~ 𝒟_X^k}[ε*(p(d, rStar, prefStar) | d, rStar, prefStar)] ≥ δ / (4 * h)`.
Covers both the explicit `P = 0` branch (directly via `Lemma 9`) and `P ≥ 1` (`C = 128`). -/
theorem pt06_lemma7_exists_prefix {h k S w T P σ : Nat} (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hσ : 1 ≤ σ) {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hP : (P : ℝ) ≤ (δ / (h : ℝ)) ^ 3 * (k : ℝ) / 128)
    (hacc : δ ≤ A.acceptProb (directSumDist k (liftHDist h 𝒟))) :
    ∃ (rStar : Fin k → Fin h) (prefStar : Fin k → Fin h → Option Q),
      (∀ i : Fin k, ValidPrefix (rStar i) (prefStar i) ∧
        0 < prefixWeight 𝒟 (rStar i) (prefStar i)) ∧
      δ / (4 * (h : ℝ)) ≤ ∑ d : Fin k → D, prodDist (margX 𝒟) k d *
        epsStarCond 𝒟 A σ (A.pub fun i => (d i, (rStar i, prefStar i)))
          (fun i => (d i, (rStar i, prefStar i))) := by
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  let dsProb := dsProdProbDist h k hh 𝒟 h𝒟
  have hexpect_total : δ / (4 * (h : ℝ)) ≤
      PNP.IK10MomentMethodChernoffCore.expect dsProb
        (fun ds => epsStarCond 𝒟 A σ (A.pub ds) ds) := by
    by_cases hP0 : P = 0
    · subst hP0
      let p0 : Fin (2 ^ 0) := ⟨0, by decide⟩
      have hp_eq : ∀ ds : Fin k → LiftHDB D Q h, A.pub ds = p0 := fun ds =>
        Fin.ext (Nat.lt_one_iff.mp (A.pub ds).isLt)
      have hE_eps : PNP.IK10MomentMethodChernoffCore.expect dsProb
          (fun ds => epsStarCond 𝒟 A σ (A.pub ds) ds) = epsStar 𝒟 A σ p0 := by
        dsimp only [dsProb]
        simp_rw [hp_eq]
        unfold PNP.IK10MomentMethodChernoffCore.expect epsStarCond epsStar
        simp_rw [dsProdProbDist_p_eq h hh 𝒟 h𝒟 k, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        have hproj : ∑ ds : Fin k → LiftHDB D Q h,
            prodDist (margX (liftHDist h 𝒟)) k ds *
              (((1 : ℝ) / k) * epsICond 𝒟 A σ p0 i (ds i)) =
            ((1 : ℝ) / k) * epsI 𝒟 A σ p0 i := by
          have hstep : ∑ ds : Fin k → LiftHDB D Q h,
              prodDist (margX (liftHDist h 𝒟)) k ds *
                (((1 : ℝ) / k) * epsICond 𝒟 A σ p0 i (ds i)) =
              ((1 : ℝ) / k) * ∑ ds : Fin k → LiftHDB D Q h,
                prodDist (margX (liftHDist h 𝒟)) k ds * epsICond 𝒟 A σ p0 i (ds i) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ds _; ring
          rw [hstep]
          congr 1
          exact sum_prodDist_coord_local (isDist_margX (isDist_liftHDist hh h𝒟)) k i
            (epsICond 𝒟 A σ p0 i)
        rw [hproj]
      have hE_del : A.acceptProb (directSumDist k (liftHDist h 𝒟)) = deltaStar 𝒟 A p0 := by
        rw [← expect_deltaStarCond_eq hh hk h𝒟 A]
        simp_rw [hp_eq]
        unfold PNP.IK10MomentMethodChernoffCore.expect deltaStarCond deltaStar
        simp_rw [dsProdProbDist_p_eq h hh 𝒟 h𝒟 k, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        have hproj : ∑ ds : Fin k → LiftHDB D Q h,
            prodDist (margX (liftHDist h 𝒟)) k ds *
              (((1 : ℝ) / k) * deltaICond 𝒟 A p0 i (ds i)) =
            ((1 : ℝ) / k) * deltaI 𝒟 A p0 i := by
          have hstep : ∑ ds : Fin k → LiftHDB D Q h,
              prodDist (margX (liftHDist h 𝒟)) k ds *
                (((1 : ℝ) / k) * deltaICond 𝒟 A p0 i (ds i)) =
              ((1 : ℝ) / k) * ∑ ds : Fin k → LiftHDB D Q h,
                prodDist (margX (liftHDist h 𝒟)) k ds * deltaICond 𝒟 A p0 i (ds i) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ds _; ring
          rw [hstep]
          congr 1
          exact sum_prodDist_coord_local (isDist_margX (isDist_liftHDist hh h𝒟)) k i
            (deltaICond 𝒟 A p0 i)
        rw [hproj]
      have h9 : deltaStar 𝒟 A p0 / (h : ℝ) ≤ epsStar 𝒟 A σ p0 := by
        unfold deltaStar epsStar
        rw [mul_div_assoc, Finset.sum_div]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => pt06_lemma9_telescope hh hσ h𝒟 A p0 i) (by positivity)
      rw [hE_eps]
      have h1 : δ / (h : ℝ) ≤ deltaStar 𝒟 A p0 / (h : ℝ) :=
        div_le_div_of_nonneg_right (hacc.trans_eq hE_del) hhpos.le
      have h2 : δ / (4 * (h : ℝ)) ≤ δ / (h : ℝ) :=
        div_le_div_of_nonneg_left hδ_pos.le hhpos (by linarith)
      exact le_trans (le_trans h2 h1) h9
    · have hP_pos : 1 ≤ P := Nat.pos_of_ne_zero hP0
      classical
      let Ebad1 : (Fin k → LiftHDB D Q h) → Prop := fun ds => ∃ p : Fin (2 ^ P),
        epsStarCond 𝒟 A σ p ds < deltaStar 𝒟 A p / (h : ℝ) - δ / (4 * (h : ℝ))
      let Ebad2 : (Fin k → LiftHDB D Q h) → Prop := fun ds => ∃ p : Fin (2 ^ P),
        deltaStar 𝒟 A p + δ / 4 < deltaStarCond 𝒟 A p ds
      let Ebad : (Fin k → LiftHDB D Q h) → Prop := fun ds => Ebad1 ds ∨ Ebad2 ds
      have hbad1 := pt06_lemma10_eps_hoeffding hh hk hσ hP_pos h𝒟 A hδ_pos hδ_le hP
      have hbad2 := pt06_lemma11_delta_hoeffding hh hk hP_pos h𝒟 A hδ_pos hδ_le hP
      have hbad : PNP.IK10MomentMethodChernoffCore.probEvent dsProb Ebad ≤ δ / 4 := by
        calc
          PNP.IK10MomentMethodChernoffCore.probEvent dsProb Ebad
              ≤ PNP.IK10MomentMethodChernoffCore.probEvent dsProb Ebad1 +
                PNP.IK10MomentMethodChernoffCore.probEvent dsProb Ebad2 :=
              PNP.IK10MomentMethodChernoffCore.probEvent_or_le dsProb Ebad1 Ebad2
          _ ≤ δ / (8 * (h : ℝ)) + δ / 8 := add_le_add hbad1 hbad2
          _ ≤ δ / 8 + δ / 8 := by
              have : δ / (8 * (h : ℝ)) ≤ δ / 8 :=
                div_le_div_of_nonneg_left hδ_pos.le (by norm_num) (by
                  have h1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
                  linarith)
              linarith
          _ = δ / 4 := by ring
      have hbound_ds : ∀ ds : Fin k → LiftHDB D Q h,
          -δ / (2 * (h : ℝ)) - (if Ebad ds then (1 : ℝ) / (h : ℝ) else 0) ≤
            epsStarCond 𝒟 A σ (A.pub ds) ds - deltaStarCond 𝒟 A (A.pub ds) ds / (h : ℝ) := by
        intro ds
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have he_ge0 : 0 ≤ epsStarCond 𝒟 A σ (A.pub ds) ds := by
          unfold epsStarCond
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
            (epsICond_mem_unit hh h𝒟 A σ (A.pub ds) i (ds i)).1)
        have hd_le1 : deltaStarCond 𝒟 A (A.pub ds) ds ≤ 1 := by
          unfold deltaStarCond
          calc
            ((1 : ℝ) / k) * ∑ i : Fin k, deltaICond 𝒟 A (A.pub ds) i (ds i)
                ≤ ((1 : ℝ) / k) * ∑ _i : Fin k, (1 : ℝ) :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun i _ => (deltaICond_mem_unit hh h𝒟 A (A.pub ds) i (ds i)).2)
                    (by positivity)
            _ = 1 := by simp [hkpos.ne']
        by_cases hb : Ebad ds
        · simp only [hb, ↓reduceIte]
          have hd_div : deltaStarCond 𝒟 A (A.pub ds) ds / (h : ℝ) ≤ (1 : ℝ) / (h : ℝ) :=
            div_le_div_of_nonneg_right hd_le1 hhpos.le
          have hneg : -δ / (2 * (h : ℝ)) ≤ 0 := by
            rw [neg_div]; exact neg_nonpos.mpr (by positivity)
          linarith
        · simp only [hb, ↓reduceIte, sub_zero]
          have h1 : ¬ Ebad1 ds := fun h => hb (Or.inl h)
          have h2 : ¬ Ebad2 ds := fun h => hb (Or.inr h)
          dsimp only [Ebad1, Ebad2] at h1 h2
          push Not at h1 h2
          have he1 := h1 (A.pub ds)
          have hd2 := h2 (A.pub ds)
          have hd_div : deltaStarCond 𝒟 A (A.pub ds) ds / (h : ℝ) ≤
              deltaStar 𝒟 A (A.pub ds) / (h : ℝ) + δ / (4 * (h : ℝ)) := by
            have h3 := div_le_div_of_nonneg_right hd2 hhpos.le
            have h4 : (deltaStar 𝒟 A (A.pub ds) + δ / 4) / (h : ℝ) =
                deltaStar 𝒟 A (A.pub ds) / (h : ℝ) + δ / (4 * (h : ℝ)) := by ring
            linarith
          have hhalf : -δ / (2 * (h : ℝ)) = -(δ / (4 * (h : ℝ))) - δ / (4 * (h : ℝ)) := by ring
          linarith
      have hE_diff : -δ / (2 * (h : ℝ)) - ((1 : ℝ) / (h : ℝ)) * (δ / 4) ≤
          PNP.IK10MomentMethodChernoffCore.expect dsProb
            (fun ds => epsStarCond 𝒟 A σ (A.pub ds) ds) -
          PNP.IK10MomentMethodChernoffCore.expect dsProb
            (fun ds => deltaStarCond 𝒟 A (A.pub ds) ds / (h : ℝ)) := by
        have h1 := PNP.IK10MomentMethodChernoffCore.expect_le_expect dsProb hbound_ds
        have hlhs : PNP.IK10MomentMethodChernoffCore.expect dsProb
            (fun ds => -δ / (2 * (h : ℝ)) - (if Ebad ds then (1 : ℝ) / (h : ℝ) else 0)) =
            -δ / (2 * (h : ℝ)) - ((1 : ℝ) / (h : ℝ)) *
              PNP.IK10MomentMethodChernoffCore.probEvent dsProb Ebad := by
          unfold PNP.IK10MomentMethodChernoffCore.expect PNP.IK10MomentMethodChernoffCore.probEvent
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          rw [dsProb.sum_one]
          congr 1
          · ring
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro ds _
            split_ifs <;> ring
        have hrhs : PNP.IK10MomentMethodChernoffCore.expect dsProb
            (fun ds => epsStarCond 𝒟 A σ (A.pub ds) ds - deltaStarCond 𝒟 A (A.pub ds) ds / (h : ℝ)) =
            PNP.IK10MomentMethodChernoffCore.expect dsProb
              (fun ds => epsStarCond 𝒟 A σ (A.pub ds) ds) -
            PNP.IK10MomentMethodChernoffCore.expect dsProb
              (fun ds => deltaStarCond 𝒟 A (A.pub ds) ds / (h : ℝ)) := by
          unfold PNP.IK10MomentMethodChernoffCore.expect
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hbad_mul : ((1 : ℝ) / (h : ℝ)) *
            PNP.IK10MomentMethodChernoffCore.probEvent dsProb Ebad ≤
            ((1 : ℝ) / (h : ℝ)) * (δ / 4) :=
          mul_le_mul_of_nonneg_left hbad (by positivity)
        linarith
      have hE_del_div : δ / (h : ℝ) ≤
          PNP.IK10MomentMethodChernoffCore.expect dsProb
            (fun ds => deltaStarCond 𝒟 A (A.pub ds) ds / (h : ℝ)) := by
        have hE_del := expect_deltaStarCond_eq hh hk h𝒟 A
        unfold PNP.IK10MomentMethodChernoffCore.expect at hE_del ⊢
        simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
        rw [← div_eq_mul_inv, hE_del]
        exact div_le_div_of_nonneg_right hacc hhpos.le
      have hcomb : -δ / (2 * (h : ℝ)) - 1 / (h : ℝ) * (δ / 4) + δ / (h : ℝ) =
          δ / (4 * (h : ℝ)) := by ring
      linarith
  -- Factor `expect dsProb` over `(rp, d)` via `Fintype.prod_sum` / `prodDist_liftH_split`.
  let g : (Fin k → Fin h × (Fin h → Option Q)) → ℝ := fun rp =>
    ∑ d : Fin k → D, prodDist (margX 𝒟) k d *
      epsStarCond 𝒟 A σ (A.pub fun i => (d i, (rp i).1, (rp i).2))
        (fun i => (d i, (rp i).1, (rp i).2))
  let eSplit : ((Fin k → D) × (Fin k → Fin h × (Fin h → Option Q))) ≃ (Fin k → LiftHDB D Q h) :=
    { toFun := fun d_rp i => (d_rp.1 i, (d_rp.2 i).1, (d_rp.2 i).2)
      invFun := fun ds => (fun i => (ds i).1, fun i => (ds i).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hsum_split : PNP.IK10MomentMethodChernoffCore.expect dsProb
      (fun ds => epsStarCond 𝒟 A σ (A.pub ds) ds) =
      ∑ rp : Fin k → Fin h × (Fin h → Option Q), prodDist (rpWeight h 𝒟) k rp * g rp := by
    unfold PNP.IK10MomentMethodChernoffCore.expect
    dsimp only [dsProb]
    simp_rw [dsProdProbDist_p_eq h hh 𝒟 h𝒟 k]
    rw [← Fintype.sum_equiv eSplit
      (fun d_rp => prodDist (margX (liftHDist h 𝒟)) k (eSplit d_rp) *
        epsStarCond 𝒟 A σ (A.pub (eSplit d_rp)) (eSplit d_rp))
      (fun ds => prodDist (margX (liftHDist h 𝒟)) k ds * epsStarCond 𝒟 A σ (A.pub ds) ds)
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro rp _
    dsimp only [g]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    dsimp only [eSplit, Equiv.coe_fn_mk]
    rw [prodDist_liftH_split h𝒟 d rp]
    ring
  have hprod_rp : IsDist (prodDist (rpWeight h 𝒟) k) := isDist_prodDist (isDist_rpWeight hh h𝒟) k
  rw [hsum_split] at hexpect_total
  obtain ⟨rpStar, hrp_pos, hrp_ge⟩ := exists_ge_of_weighted_sum_ge hprod_rp hexpect_total
  refine ⟨fun i => (rpStar i).1, fun i => (rpStar i).2, fun i => ?_, hrp_ge⟩
  have hwi : 0 < rpWeight h 𝒟 (rpStar i) := by
    by_contra hle
    have hz : rpWeight h 𝒟 (rpStar i) = 0 :=
      le_antisymm (not_lt.mp hle) ((isDist_rpWeight hh h𝒟).nonneg _)
    have hp0 : prodDist (rpWeight h 𝒟) k rpStar = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    linarith
  have hpw_pos : 0 < prefixWeight 𝒟 (rpStar i).1 (rpStar i).2 := by
    unfold rpWeight at hwi
    by_contra hle
    have hle' : prefixWeight 𝒟 (rpStar i).1 (rpStar i).2 ≤ 0 := not_lt.mp hle
    have hmul : ((1 : ℝ) / h) * prefixWeight 𝒟 (rpStar i).1 (rpStar i).2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle'
    linarith
  have hvp : ValidPrefix (rpStar i).1 (rpStar i).2 := by
    by_contra hnv
    unfold prefixWeight at hpw_pos
    simp [hnv] at hpw_pos
  exact ⟨hvp, hpw_pos⟩

end ProbSpace

/-! ## Section 4: Query Multiplexing, Explicit Bit Packing, & `Lemma 1` -/

/-- Multiplex a family `F : X → CellProbeQuery X α S w T` of `T`-probe decision trees into a
single `CellProbeQuery X α S w T` preserving exact behavior on every query `x : X` (`0` extra
probes when `0 < S`). -/
def muxQuery {X α : Type} {S w : Nat} (hS : 0 < S) :
    ∀ {T : Nat}, (X → CellProbeQuery X α S w T) → CellProbeQuery X α S w T
  | 0, F => .answer (fun x => match F x with | .answer out => out x)
  | _ + 1, F =>
      .probe
        (fun x => match F x with
          | .answer _ => ⟨0, hS⟩
          | .probe addr _ => addr x)
        (fun v => muxQuery hS fun x => match F x with
          | .answer out => .answer out
          | .probe _ next => next v)

/-- Evaluation semantics of `muxQuery`: `(muxQuery hS F).eval x mem = (F x).eval x mem`. -/
theorem muxQuery_eval {X α : Type} {S w : Nat} (hS : 0 < S) :
    ∀ {T : Nat} (F : X → CellProbeQuery X α S w T) (x : X) (mem : Fin S → Fin (2 ^ w)),
      (muxQuery hS F).eval x mem = (F x).eval x mem
  | 0, F, x, mem => by
      dsimp only [muxQuery, CellProbeQuery.eval]
      cases hFx : F x with
      | answer out => rfl
  | T + 1, F, x, mem => by
      dsimp only [muxQuery, CellProbeQuery.eval]
      rw [muxQuery_eval hS _ x mem]
      cases hFx : F x with
      | answer out => rfl
      | probe addr next => rfl

/-- Transform a `CellProbeQuery X α S w T` along a query-projection map `f : X' → X` without
increasing probe count. -/
def composeQuery {X X' α : Type} {S w : Nat} (f : X' → X) :
    ∀ {T : Nat}, CellProbeQuery X α S w T → CellProbeQuery X' α S w T
  | _, .answer out => .answer (fun x' => out (f x'))
  | _, .probe addr next => .probe (fun x' => addr (f x')) (fun v => composeQuery f (next v))

/-- Evaluation identity for `composeQuery`. -/
theorem composeQuery_eval {X X' α : Type} {S w : Nat} (f : X' → X) :
    ∀ {T : Nat} (q : CellProbeQuery X α S w T) (x' : X') (mem : Fin S → Fin (2 ^ w)),
      (composeQuery f q).eval x' mem = q.eval (f x') mem
  | _, .answer _, _, _ => rfl
  | _, .probe addr next, x', mem => composeQuery_eval f (next (mem (addr (f x')))) x' mem

-- Explicit bijective packing of `Fin M → Fin B` into `Fin (B ^ M)` (no `Classical.choose` needed).
private def packFinVec (B : Nat) (hB : 0 < B) : ∀ (M : Nat), (Fin M → Fin B) → Fin (B ^ M)
  | 0, _ => ⟨0, by simp⟩
  | M + 1, f =>
      let rest := packFinVec B hB M (fun j => f j.succ)
      ⟨(f 0).val * B ^ M + rest.val, by
        have h0 : (f 0).val < B := (f 0).isLt
        have hr : rest.val < B ^ M := rest.isLt
        rw [Nat.pow_succ']
        have h1 : ((f 0).val + 1) * B ^ M ≤ B * B ^ M := Nat.mul_le_mul_right _ h0
        have h2 : (f 0).val * B ^ M + B ^ M = ((f 0).val + 1) * B ^ M := by ring
        linarith⟩

-- Inverse unpacking of `Fin (B ^ M)` into `Fin M → Fin B`.
private def unpackFinVec (B : Nat) (hB : 0 < B) : ∀ (M : Nat), Fin (B ^ M) → (Fin M → Fin B)
  | 0, _ => Fin.elim0
  | M + 1, n =>
      let hi : Nat := n.val / B ^ M
      let lo : Nat := n.val % B ^ M
      have hpow_pos : 0 < B ^ M := pow_pos hB M
      have hhi : hi < B := by
        rw [Nat.div_lt_iff_lt_mul hpow_pos]
        simpa [Nat.pow_succ'] using n.isLt
      have hlo : lo < B ^ M := Nat.mod_lt n.val hpow_pos
      Fin.cases ⟨hi, hhi⟩ (unpackFinVec B hB M ⟨lo, hlo⟩)

-- Exact left-inverse identity `unpackFinVec (packFinVec f) = f`.
private theorem unpackFinVec_packFinVec (B : Nat) (hB : 0 < B) :
    ∀ (M : Nat) (f : Fin M → Fin B), unpackFinVec B hB M (packFinVec B hB M f) = f
  | 0, f => funext fun i => Fin.elim0 i
  | M + 1, f => by
      funext i
      let rest := packFinVec B hB M (fun j => f j.succ)
      have hpow_pos : 0 < B ^ M := pow_pos hB M
      have hr : rest.val < B ^ M := rest.isLt
      have hval : (packFinVec B hB (M + 1) f).val = rest.val + B ^ M * (f 0).val := by
        dsimp only [packFinVec]
        ring
      have hdiv : (packFinVec B hB (M + 1) f).val / B ^ M = (f 0).val := by
        rw [hval, Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hr, Nat.zero_add]
      have hmod : (packFinVec B hB (M + 1) f).val % B ^ M = rest.val := by
        rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      cases i using Fin.cases with
      | zero =>
          unfold unpackFinVec
          simp only [Fin.cases_zero]
          exact Fin.ext hdiv
      | succ j =>
          unfold unpackFinVec
          simp only [Fin.cases_succ]
          have hsub : (⟨(packFinVec B hB (M + 1) f).val % B ^ M,
              Nat.mod_lt _ hpow_pos⟩ : Fin (B ^ M)) = rest := Fin.ext hmod
          rw [hsub, unpackFinVec_packFinVec B hB M (fun j => f j.succ)]

-- Pack `(Fin (2 ^ P), Fin M → Fin S × Fin (2 ^ w))` injectively into `Fin (2 ^ (P + 2 * w * M))`
-- whenever `S ≤ 2 ^ w`.
private def encodePub {P w S M : Nat} (hS : S ≤ 2 ^ w)
    (p : Fin (2 ^ P)) (cells : Fin M → Fin S × Fin (2 ^ w)) : Fin (2 ^ (P + 2 * w * M)) :=
  let v : Fin M → Fin (2 ^ (2 * w)) := fun j =>
    ⟨(cells j).1.val * 2 ^ w + (cells j).2.val, by
      have hc1 : (cells j).1.val < 2 ^ w := lt_of_lt_of_le (cells j).1.isLt hS
      have hc2 : (cells j).2.val < 2 ^ w := (cells j).2.isLt
      rw [show 2 * w = w + w by ring, Nat.pow_add]
      have h1 : ((cells j).1.val + 1) * 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ hc1
      have h2 : (cells j).1.val * 2 ^ w + 2 ^ w = ((cells j).1.val + 1) * 2 ^ w := by ring
      linarith⟩
  let pv := packFinVec (2 ^ (2 * w)) (Nat.two_pow_pos _) M v
  ⟨p.val * (2 ^ (2 * w)) ^ M + pv.val, by
    have hp : p.val < 2 ^ P := p.isLt
    have hpv : pv.val < (2 ^ (2 * w)) ^ M := pv.isLt
    have hpow : 2 ^ (P + 2 * w * M) = 2 ^ P * (2 ^ (2 * w)) ^ M := by
      rw [Nat.pow_add, Nat.pow_mul]
    rw [hpow]
    have h1 : (p.val + 1) * (2 ^ (2 * w)) ^ M ≤ 2 ^ P * (2 ^ (2 * w)) ^ M :=
      Nat.mul_le_mul_right _ hp
    have h2 : p.val * (2 ^ (2 * w)) ^ M + (2 ^ (2 * w)) ^ M = (p.val + 1) * (2 ^ (2 * w)) ^ M := by
      ring
    linarith⟩

-- Decode `Fin (2 ^ (P + 2 * w * M))` back into `Fin (2 ^ P) × (Fin M → Option (Fin S × Fin (2 ^ w)))`.
private def decodePub {P w S M : Nat} (pOut : Fin (2 ^ (P + 2 * w * M))) :
    Fin (2 ^ P) × (Fin M → Option (Fin S × Fin (2 ^ w))) :=
  let base := 2 ^ (2 * w)
  let B := base ^ M
  have hB : 0 < B := pow_pos (Nat.two_pow_pos _) M
  have hp : pOut.val / B < 2 ^ P := by
    rw [Nat.div_lt_iff_lt_mul hB]
    have hpow : 2 ^ (P + 2 * w * M) = 2 ^ P * B := by
      simp only [B, base, Nat.pow_add, Nat.pow_mul]
    simpa [hpow] using pOut.isLt
  have hlo : pOut.val % B < (2 ^ (2 * w)) ^ M := Nat.mod_lt _ hB
  let v := unpackFinVec (2 ^ (2 * w)) (Nat.two_pow_pos _) M ⟨pOut.val % B, hlo⟩
  (⟨pOut.val / B, hp⟩, fun j =>
    let a := (v j).val / 2 ^ w
    let b := (v j).val % 2 ^ w
    have hb : b < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    if ha : a < S then some (⟨a, ha⟩, ⟨b, hb⟩) else none)

-- Round-trip correctness of `decodePub (encodePub hS p cells)`.
private theorem decodePub_encodePub {P w S M : Nat} (hS : S ≤ 2 ^ w)
    (p : Fin (2 ^ P)) (cells : Fin M → Fin S × Fin (2 ^ w)) :
    decodePub (encodePub hS p cells) = (p, fun j => some (cells j)) := by
  let B := (2 ^ (2 * w)) ^ M
  have hB : 0 < B := pow_pos (Nat.two_pow_pos _) M
  let v : Fin M → Fin (2 ^ (2 * w)) := fun j =>
    ⟨(cells j).1.val * 2 ^ w + (cells j).2.val, by
      have hc1 : (cells j).1.val < 2 ^ w := lt_of_lt_of_le (cells j).1.isLt hS
      have hc2 : (cells j).2.val < 2 ^ w := (cells j).2.isLt
      rw [show 2 * w = w + w by ring, Nat.pow_add]
      have h1 : ((cells j).1.val + 1) * 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ hc1
      have h2 : (cells j).1.val * 2 ^ w + 2 ^ w = ((cells j).1.val + 1) * 2 ^ w := by ring
      linarith⟩
  let pv := packFinVec (2 ^ (2 * w)) (Nat.two_pow_pos _) M v
  have hpv : pv.val < B := pv.isLt
  have hval : (encodePub hS p cells).val = pv.val + B * p.val := by
    dsimp only [encodePub, B, pv]
    ring
  have hdiv : (encodePub hS p cells).val / B = p.val := by
    rw [hval, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hpv, Nat.zero_add]
  have hmod : (encodePub hS p cells).val % B = pv.val := by
    rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpv]
  refine Prod.ext (Fin.ext hdiv) (funext fun j => ?_)
  dsimp only [decodePub]
  have hpack : unpackFinVec (2 ^ (2 * w)) (Nat.two_pow_pos _) M
      ⟨(encodePub hS p cells).val % B, Nat.mod_lt _ hB⟩ = v := by
    have hsub : (⟨(encodePub hS p cells).val % B, Nat.mod_lt _ hB⟩ : Fin ((2 ^ (2 * w)) ^ M)) =
        pv := Fin.ext hmod
    rw [hsub]
    exact unpackFinVec_packFinVec (2 ^ (2 * w)) (Nat.two_pow_pos _) M v
  have hvj : (unpackFinVec (2 ^ (2 * w)) (Nat.two_pow_pos _) M
      ⟨(encodePub hS p cells).val % B, Nat.mod_lt _ hB⟩ j).val =
      (cells j).2.val + 2 ^ w * (cells j).1.val := by
    rw [hpack]
    dsimp only [v]
    ring
  have h2w : 0 < 2 ^ w := Nat.two_pow_pos w
  have hdivj : (unpackFinVec (2 ^ (2 * w)) (Nat.two_pow_pos _) M
      ⟨(encodePub hS p cells).val % B, Nat.mod_lt _ hB⟩ j).val / 2 ^ w = (cells j).1.val := by
    rw [hvj, Nat.add_mul_div_left _ _ h2w, Nat.div_eq_of_lt (cells j).2.isLt, Nat.zero_add]
  have hmodj : (unpackFinVec (2 ^ (2 * w)) (Nat.two_pow_pos _) M
      ⟨(encodePub hS p cells).val % B, Nat.mod_lt _ hB⟩ j).val % 2 ^ w = (cells j).2.val := by
    rw [hvj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (cells j).2.isLt]
  simp only [B, hdivj, hmodj, (cells j).1.isLt, ↓reduceDIte]

-- Helper: `Real.log 2 < 1` since `2 < exp 1`.
private theorem real_log_two_lt_one : Real.log 2 < 1 := by
  have h2lt : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  simpa [Real.log_exp] using Real.log_lt_log (by norm_num) h2lt

/-- **`Lemma 1` (`PT06 §2.1`, full constructive Section 3.1 elimination):**
Suppose `1 ≤ h, k, S, σ, w`, `S ≤ k * σ`, `S ≤ 2 ^ w`, `k ≤ 2 ^ w`, `Fintype.card Q ≤ 2 ^ w`,
`0 < δ ≤ 1`, and `P ≤ (δ / h)^3 * k / 128`. Then any `(T + 1)`-probe `PubCellProbeDS` solving
`⊕^k f^{(h)}` with probability `δ` over `⊕^k 𝒟^{(h)}` (`S` cells of `w` bits, `P` published bits)
yields a `T`-probe `PubCellProbeDS` solving `⊕^k f` with probability `δ / (4 * h)` over
`⊕^k 𝒟`, using the SAME `S` cells of `w` bits and `P_out ≤ 16 * k * σ^{1/h} * w^2` published bits! -/
theorem pt06_lemma1_cell_probe_elim {D Q : Type} [Fintype D] [Fintype Q] [DecidableEq Q]
    {f : D → Q → Bool} {VDB : D → Prop} {VQ : D → Q → Prop}
    {h k S σ w T P : Nat} (hh : 1 ≤ h) (hk : 1 ≤ k) (hS_pos : 1 ≤ S) (hσ : 1 ≤ σ) (hw : 1 ≤ w)
    (hS_le : S ≤ k * σ) (hS_w : S ≤ 2 ^ w) (hk_w : k ≤ 2 ^ w) (hQ_w : Fintype.card Q ≤ 2 ^ w)
    {𝒟 : D × Q → ℝ} (h𝒟 : IsDist 𝒟)
    (A : PubCellProbeDS (Fin k × (Fin h → Q)) (Fin k → LiftHDB D Q h) Bool S w (T + 1) P)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hP : (P : ℝ) ≤ (δ / (h : ℝ)) ^ 3 * (k : ℝ) / 128)
    (hA : A.SolvesWithProb (directSumFn (liftHFn f h) k)
      (directSumValid (liftHDBValid VDB h) (liftHValid VQ h) k)
      (directSumDist k (liftHDist h 𝒟)) δ) :
    ∃ (P_out : Nat) (B : PubCellProbeDS (Fin k × Q) (Fin k → D) Bool S w T P_out),
      (P_out : ℝ) ≤ 16 * (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) ^ 2 ∧
      B.SolvesWithProb (directSumFn f k) (directSumValid VDB VQ k) (directSumDist k 𝒟)
        (δ / (4 * (h : ℝ))) := by
  classical
  obtain ⟨rStar, prefStar, hrStar_valid, hrStar_exp⟩ :=
    pt06_lemma7_exists_prefix hh hk hσ h𝒟 A hδ_pos hδ_le hP hA.2
  -- Define `M = ⌊5 * k * σ^(1/h) * w⌋` cell slots and `P_out = P + 2 * w * M`.
  let M : Nat := Nat.floor (5 * (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ))
  let P_out : Nat := P + 2 * w * M
  have hσpos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast hσ
  have hσpow_ge1 : (1 : ℝ) ≤ (σ : ℝ) ^ (1 / (h : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hσ) (by positivity)
  have hP_out_bd : (P_out : ℝ) ≤ 16 * (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) ^ 2 := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    have hw2_ge1 : (1 : ℝ) ≤ (w : ℝ) ^ 2 := by nlinarith
    have hP_le_k : (P : ℝ) ≤ (k : ℝ) := by
      have hdh : δ / (h : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hh)]
        exact le_trans hδ_le (by exact_mod_cast hh)
      have hpow : (δ / (h : ℝ)) ^ 3 ≤ 1 := by
        have hnn : 0 ≤ δ / (h : ℝ) := by positivity
        nlinarith [sq_nonneg (δ / (h : ℝ))]
      have : (δ / (h : ℝ)) ^ 3 * (k : ℝ) / 128 ≤ 1 * (k : ℝ) / 1 := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hpow (by positivity))
          (by norm_num) (by norm_num)
      linarith
    have hP_le_term : (P : ℝ) ≤ (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) ^ 2 := by
      have hprod : 1 ≤ (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) ^ 2 :=
        one_le_mul_of_one_le_of_one_le hσpow_ge1 hw2_ge1
      nlinarith
    have hM_le : (M : ℝ) ≤ 5 * (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) :=
      Nat.floor_le (by positivity)
    calc
      (P_out : ℝ) = (P : ℝ) + 2 * (w : ℝ) * (M : ℝ) := by
        dsimp only [P_out]; push_cast; ring
      _ ≤ (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) ^ 2 +
          2 * (w : ℝ) * (5 * (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ)) :=
          add_le_add hP_le_term (mul_le_mul_of_nonneg_left hM_le (by positivity))
      _ = 11 * (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) ^ 2 := by ring
      _ ≤ 16 * (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) ^ 2 := by
          have : 0 ≤ (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) ^ 2 := by positivity
          linarith
  have hQ_ne : Nonempty Q := by
    by_contra hne
    have hempty : (Finset.univ : Finset (D × Q)) = ∅ := by
      rw [Finset.univ_eq_empty_iff]; exact ⟨fun dq => hne ⟨dq.2⟩⟩
    have h0 : ∑ dq : D × Q, 𝒟 dq = 0 := by rw [hempty, Finset.sum_empty]
    linarith [h𝒟.sum_eq_one]
  let q0 : Q := Classical.choice hQ_ne
  have hpref_agree : ∀ (i : Fin k) (q1 q2 : Q) (m : Fin h), m.val < (rStar i).val →
      extendPref (prefStar i) q1 m = extendPref (prefStar i) q2 m := by
    intro i q1 q2 m hm
    have hv := (hrStar_valid i).1 m
    simp only [hm, ↓reduceIte] at hv
    cases ho : prefStar i m with
    | none => simp [ho] at hv
    | some qm => simp [extendPref, ho]
  -- Construct the hitting cell-subset `T_cells p : Finset (Fin S)` of size `≤ M` for any `p`.
  have hT_exists : ∀ p : Fin (2 ^ P), ∃ Tcells : Finset (Fin S), Tcells.card ≤ M ∧
      ∀ (i : Fin k) (q_r : Q), isGoodAt A σ p i (rStar i) (prefStar i) q_r →
        ∀ addr next, A.query p = .probe addr next →
          ∃ c ∈ Tcells, some c ∈ gammaSet A p i ((rStar i).val + 1)
            (Function.update (extendPref (prefStar i) q_r) (rStar i) q_r) := by
    intro p
    cases hqp : A.query p with
    | answer out =>
        exact ⟨∅, by simp, fun _ _ _ _ _ heq => by cases heq⟩
    | probe addr next =>
        have hfirst : ∀ x, firstAction (A.query p) x = some (addr x) := fun x => by
          rw [hqp]; rfl
        have his_some : ∀ i j qPref x, x ∈ gammaSet A p i j qPref → ∃ c : Fin S, x = some c := by
          intro i j qPref x hx
          simp only [gammaSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and] at hx
          obtain ⟨qs, _, rfl⟩ := hx
          rw [hfirst]; exact ⟨addr (i, qs), rfl⟩
        let toFinS (Uopt : Finset (Option (Fin S))) : Finset (Fin S) :=
          Finset.univ.filter fun c : Fin S => some c ∈ Uopt
        have htoFinS_card : ∀ Uopt : Finset (Option (Fin S)),
            (∀ x ∈ Uopt, ∃ c : Fin S, x = some c) → (toFinS Uopt).card = Uopt.card := by
          intro Uopt hUopt
          have himg : (toFinS Uopt).image some = Uopt := by
            ext x
            simp only [toFinS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨c, hc, rfl⟩; exact hc
            · intro hx; obtain ⟨c, rfl⟩ := hUopt x hx; exact ⟨c, hx, rfl⟩
          nth_rw 2 [← himg]
          rw [Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)]
        -- Local strategy for subproblems `i` with `|Γ_i(p; Q_i)| < σ`.
        have hlocal : ∀ i : Fin k,
            ∃ Ti : Finset (Fin S),
              ((gammaSet A p i (rStar i).val (extendPref (prefStar i) q0)).card < σ →
                Ti.card ≤ Nat.floor ((σ : ℝ) ^ (1 / (h : ℝ)) * Real.log (2 ^ w : ℝ)) + 1 ∧
                ∀ q_r : Q, isGoodAt A σ p i (rStar i) (prefStar i) q_r →
                  ∃ c ∈ Ti, some c ∈ gammaSet A p i ((rStar i).val + 1)
                    (Function.update (extendPref (prefStar i) q_r) (rStar i) q_r)) ∧
              (σ ≤ (gammaSet A p i (rStar i).val (extendPref (prefStar i) q0)).card → Ti = ∅) := by
          intro i
          let UiOpt := gammaSet A p i (rStar i).val (extendPref (prefStar i) q0)
          by_cases hlt : UiOpt.card < σ
          · let ℱi : Finset (Finset (Fin S)) :=
              (Finset.univ.filter fun q_r : Q => isGoodAt A σ p i (rStar i) (prefStar i) q_r).image
                (fun q_r => toFinS (gammaSet A p i ((rStar i).val + 1)
                  (Function.update (extendPref (prefStar i) q_r) (rStar i) q_r)))
            by_cases hℱne : ℱi.Nonempty
            · let Ui := toFinS UiOpt
              have hUicard : Ui.card = UiOpt.card :=
                htoFinS_card UiOpt (his_some i (rStar i).val (extendPref (prefStar i) q0))
              have hUi_ne : Ui.Nonempty := by
                obtain ⟨S', hS'⟩ := hℱne
                simp only [ℱi, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                  true_and] at hS'
                obtain ⟨q_r, hqgood, _⟩ := hS'
                have hneOpt : (gammaSet A p i (rStar i).val (extendPref (prefStar i) q_r)).Nonempty :=
                  hqgood.1
                have heq : gammaSet A p i (rStar i).val (extendPref (prefStar i) q_r) = UiOpt :=
                  gammaSet_congr A p i (rStar i).val fun m hm => hpref_agree i q_r q0 m hm
                rw [heq] at hneOpt
                rw [Finset.nonempty_iff_ne_empty]
                intro hemp
                have hc0 : Ui.card = 0 := by rw [hemp, Finset.card_empty]
                rw [hUicard] at hc0
                exact Finset.Nonempty.ne_empty hneOpt (Finset.card_eq_zero.mp hc0)
              have hsub : ∀ S' ∈ ℱi, S' ⊆ Ui ∧ (Ui.card : ℝ) / ((σ : ℝ) ^ (1 / (h : ℝ))) ≤
                  (S'.card : ℝ) := by
                intro S' hS'
                simp only [ℱi, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                  true_and] at hS'
                obtain ⟨q_r, hqgood, rfl⟩ := hS'
                have hsubset_opt :
                    gammaSet A p i ((rStar i).val + 1)
                      (Function.update (extendPref (prefStar i) q_r) (rStar i) q_r) ⊆ UiOpt := by
                  intro x hx
                  have heq : gammaSet A p i (rStar i).val (extendPref (prefStar i) q_r) = UiOpt :=
                    gammaSet_congr A p i (rStar i).val fun m hm => hpref_agree i q_r q0 m hm
                  rw [← heq]
                  simp only [gammaSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                    true_and] at hx ⊢
                  obtain ⟨qs, ⟨hm, ha⟩, rfl⟩ := hx
                  refine ⟨qs, ⟨fun m hm' => ?_, ha⟩, rfl⟩
                  have hm1 : m.val < (rStar i).val + 1 := Nat.lt_succ_of_lt hm'
                  have hne : m ≠ rStar i := fun h => by subst h; exact Nat.lt_irrefl _ hm'
                  simpa [hne] using hm m hm1
                refine ⟨fun c hc => ?_, ?_⟩
                · simp only [Ui, toFinS, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
                  exact hsubset_opt hc
                · have hS'card : (toFinS (gammaSet A p i ((rStar i).val + 1)
                      (Function.update (extendPref (prefStar i) q_r) (rStar i) q_r))).card =
                      (gammaSet A p i ((rStar i).val + 1)
                        (Function.update (extendPref (prefStar i) q_r) (rStar i) q_r)).card :=
                    htoFinS_card _ (his_some _ _ _)
                  have heq : gammaSet A p i (rStar i).val (extendPref (prefStar i) q_r) = UiOpt :=
                    gammaSet_congr A p i (rStar i).val fun m hm => hpref_agree i q_r q0 m hm
                  have hbd := hqgood.2
                  rw [heq] at hbd
                  rw [hS'card, hUicard]
                  have hmin : (UiOpt.card : ℝ) = min (σ : ℝ) (UiOpt.card : ℝ) := by
                    symm; apply min_eq_right; exact_mod_cast hlt.le
                  rw [← hmin] at hbd
                  exact hbd
              obtain ⟨Ti, _, hTicard, hTihit⟩ :=
                pt06_lemma8_hitting_set hUi_ne hℱne (Real.rpow_pos_of_pos hσpos _) hsub
              have hℱle : ℱi.card ≤ 2 ^ w := by
                have h1 : ℱi.card ≤ (Finset.univ.filter fun q_r : Q =>
                    isGoodAt A σ p i (rStar i) (prefStar i) q_r).card := Finset.card_image_le
                have h2 : (Finset.univ.filter fun q_r : Q =>
                    isGoodAt A σ p i (rStar i) (prefStar i) q_r).card ≤ Fintype.card Q := by
                  simpa using Finset.card_le_univ _
                exact le_trans h1 (le_trans h2 hQ_w)
              have hlog_le : Real.log (ℱi.card : ℝ) ≤ Real.log (2 ^ w : ℝ) :=
                Real.log_le_log (Nat.cast_pos.mpr hℱne.card_pos) (by exact_mod_cast hℱle)
              have hfl_le : Nat.floor ((σ : ℝ) ^ (1 / (h : ℝ)) * Real.log (ℱi.card : ℝ)) ≤
                  Nat.floor ((σ : ℝ) ^ (1 / (h : ℝ)) * Real.log (2 ^ w : ℝ)) :=
                Nat.floor_mono (mul_le_mul_of_nonneg_left hlog_le (by positivity))
              refine ⟨Ti, fun _ => ⟨Nat.le_trans hTicard (Nat.add_le_add_right hfl_le 1), ?_⟩,
                fun hge => absurd hlt (not_lt_of_ge hge)⟩
              intro q_r hqgood
              let S' := toFinS (gammaSet A p i ((rStar i).val + 1)
                (Function.update (extendPref (prefStar i) q_r) (rStar i) q_r))
              have hS'mem : S' ∈ ℱi := Finset.mem_image.mpr
                ⟨q_r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqgood⟩, rfl⟩
              obtain ⟨c, hc⟩ := hTihit S' hS'mem
              simp only [Finset.mem_inter, S', toFinS, Finset.mem_filter, Finset.mem_univ,
                true_and] at hc
              exact ⟨c, hc.2, hc.1⟩
            · refine ⟨∅, fun _ => ⟨by simp, fun q_r hqgood => ?_⟩,
                fun hge => absurd hlt (not_lt_of_ge hge)⟩
              exfalso
              apply hℱne
              exact ⟨_, Finset.mem_image.mpr ⟨q_r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqgood⟩,
                rfl⟩⟩
          · exact ⟨∅, fun hlt' => absurd hlt' hlt, fun _ => rfl⟩
        choose Ti hTi using hlocal
        -- Global strategy for subproblems `i` with `σ ≤ |Γ_i(p; Q_i)|`.
        let Uglob : Finset (Fin S) := Finset.univ
        let ℱglob : Finset (Finset (Fin S)) :=
          (Finset.univ.filter fun iq : Fin k × Q =>
            σ ≤ (gammaSet A p iq.1 (rStar iq.1).val (extendPref (prefStar iq.1) q0)).card ∧
            isGoodAt A σ p iq.1 (rStar iq.1) (prefStar iq.1) iq.2).image
            (fun iq => toFinS (gammaSet A p iq.1 ((rStar iq.1).val + 1)
              (Function.update (extendPref (prefStar iq.1) q0) (rStar iq.1) iq.2)))
        have hglob : ∃ Tglob : Finset (Fin S),
            Tglob.card ≤ Nat.floor ((k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) *
              Real.log (2 ^ (2 * w) : ℝ)) + 1 ∧
            ∀ (i : Fin k) (q_r : Q),
              σ ≤ (gammaSet A p i (rStar i).val (extendPref (prefStar i) q0)).card →
              isGoodAt A σ p i (rStar i) (prefStar i) q_r →
              ∃ c ∈ Tglob, some c ∈ gammaSet A p i ((rStar i).val + 1)
                (Function.update (extendPref (prefStar i) q_r) (rStar i) q_r) := by
          by_cases hℱne : ℱglob.Nonempty
          · have hU_ne : Uglob.Nonempty := ⟨⟨0, hS_pos⟩, Finset.mem_univ _⟩
            have hkσpos : 0 < (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) := by
              have : 0 < (k : ℝ) := by exact_mod_cast hk
              exact mul_pos this (Real.rpow_pos_of_pos hσpos _)
            have hsub : ∀ S' ∈ ℱglob, S' ⊆ Uglob ∧
                (Uglob.card : ℝ) / ((k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ))) ≤ (S'.card : ℝ) := by
              intro S' hS'
              simp only [ℱglob, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                true_and] at hS'
              obtain ⟨⟨i, q_r⟩, ⟨hgeσ, hqgood⟩, rfl⟩ := hS'
              refine ⟨Finset.subset_univ _, ?_⟩
              have heq0 : gammaSet A p i (rStar i).val (extendPref (prefStar i) q_r) =
                  gammaSet A p i (rStar i).val (extendPref (prefStar i) q0) :=
                gammaSet_congr A p i (rStar i).val fun m hm => hpref_agree i q_r q0 m hm
              have heq1 : gammaSet A p i ((rStar i).val + 1)
                    (Function.update (extendPref (prefStar i) q0) (rStar i) q_r) =
                  gammaSet A p i ((rStar i).val + 1)
                    (Function.update (extendPref (prefStar i) q_r) (rStar i) q_r) := by
                apply gammaSet_congr
                intro m hm
                by_cases hmr : m = rStar i
                · subst hmr; simp
                · have hlt : m.val < (rStar i).val := by
                    have hne : m.val ≠ (rStar i).val := fun h => hmr (Fin.ext h)
                    exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) hne
                  simpa [hmr] using hpref_agree i q0 q_r m hlt
              have hS'card : (toFinS (gammaSet A p i ((rStar i).val + 1)
                  (Function.update (extendPref (prefStar i) q0) (rStar i) q_r))).card =
                  (gammaSet A p i ((rStar i).val + 1)
                    (Function.update (extendPref (prefStar i) q_r) (rStar i) q_r)).card := by
                rw [heq1]
                exact htoFinS_card _ (his_some _ _ _)
              have hbd := hqgood.2
              rw [heq0] at hbd
              have hmin : (σ : ℝ) = min (σ : ℝ)
                  ((gammaSet A p i (rStar i).val (extendPref (prefStar i) q0)).card : ℝ) := by
                symm; apply min_eq_left; exact_mod_cast hgeσ
              rw [← hmin] at hbd
              have hUbd : (Uglob.card : ℝ) / ((k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ))) ≤
                  (σ : ℝ) / (σ : ℝ) ^ (1 / (h : ℝ)) := by
                have hUeq : Uglob.card = S := by simp [Uglob]
                rw [hUeq, div_le_div_iff₀ hkσpos (Real.rpow_pos_of_pos hσpos _)]
                have hSR : (S : ℝ) ≤ (k : ℝ) * (σ : ℝ) := by exact_mod_cast hS_le
                calc
                  (S : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ))
                      ≤ ((k : ℝ) * (σ : ℝ)) * (σ : ℝ) ^ (1 / (h : ℝ)) :=
                        mul_le_mul_of_nonneg_right hSR (by positivity)
                  _ = (σ : ℝ) * ((k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ))) := by ring
              rw [hS'card]
              exact le_trans hUbd hbd
            obtain ⟨Tglob, _, hTcard, hThit⟩ := pt06_lemma8_hitting_set hU_ne hℱne hkσpos hsub
            have hℱle : ℱglob.card ≤ 2 ^ (2 * w) := by
              have h1 : ℱglob.card ≤ (Finset.univ : Finset (Fin k × Q)).card :=
                le_trans Finset.card_image_le (Finset.card_le_univ _)
              have h2 : (Finset.univ : Finset (Fin k × Q)).card = k * Fintype.card Q := by
                simp
              have h3 : k * Fintype.card Q ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul hk_w hQ_w
              have h4 : 2 ^ w * 2 ^ w = 2 ^ (2 * w) := by
                rw [← Nat.pow_add, show w + w = 2 * w by ring]
              omega
            have hlog_le : Real.log (ℱglob.card : ℝ) ≤ Real.log (2 ^ (2 * w) : ℝ) :=
              Real.log_le_log (Nat.cast_pos.mpr hℱne.card_pos) (by exact_mod_cast hℱle)
            have hfl_le : Nat.floor ((k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * Real.log (ℱglob.card : ℝ)) ≤
                Nat.floor ((k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * Real.log (2 ^ (2 * w) : ℝ)) :=
              Nat.floor_mono (mul_le_mul_of_nonneg_left hlog_le hkσpos.le)
            refine ⟨Tglob, Nat.le_trans hTcard (Nat.add_le_add_right hfl_le 1),
              fun i q_r hgeσ hqgood => ?_⟩
            have heq1 : gammaSet A p i ((rStar i).val + 1)
                  (Function.update (extendPref (prefStar i) q0) (rStar i) q_r) =
                gammaSet A p i ((rStar i).val + 1)
                  (Function.update (extendPref (prefStar i) q_r) (rStar i) q_r) := by
              apply gammaSet_congr
              intro m hm
              by_cases hmr : m = rStar i
              · subst hmr; simp
              · have hlt : m.val < (rStar i).val := by
                  have hne : m.val ≠ (rStar i).val := fun h => hmr (Fin.ext h)
                  exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) hne
                simpa [hmr] using hpref_agree i q0 q_r m hlt
            let S' := toFinS (gammaSet A p i ((rStar i).val + 1)
              (Function.update (extendPref (prefStar i) q0) (rStar i) q_r))
            have hS'mem : S' ∈ ℱglob := Finset.mem_image.mpr
              ⟨(i, q_r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgeσ, hqgood⟩, rfl⟩
            obtain ⟨c, hc⟩ := hThit S' hS'mem
            simp only [Finset.mem_inter, S', toFinS, Finset.mem_filter, Finset.mem_univ,
              true_and] at hc
            rw [heq1] at hc
            exact ⟨c, hc.2, hc.1⟩
          · refine ⟨∅, by simp, fun i q_r hgeσ hqgood => ?_⟩
            exfalso
            apply hℱne
            exact ⟨_, Finset.mem_image.mpr
              ⟨(i, q_r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgeσ, hqgood⟩, rfl⟩⟩
        obtain ⟨Tglob, hTglob_card, hTglob_hit⟩ := hglob
        let Tcells : Finset (Fin S) := (Finset.univ.biUnion Ti) ∪ Tglob
        have hTi_le : ∀ i : Fin k, (Ti i).card ≤ Nat.floor (2 * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ)) := by
          intro i
          by_cases hlt : (gammaSet A p i (rStar i).val (extendPref (prefStar i) q0)).card < σ
          · have h1 := (hTi i).1 hlt |>.1
            have hlog2w : Real.log (2 ^ w : ℝ) ≤ (w : ℝ) := by
              rw [show (2 ^ w : ℝ) = (2 : ℝ) ^ w by norm_cast, Real.log_pow]
              exact mul_le_of_le_one_right (Nat.cast_nonneg w) real_log_two_lt_one.le
            have hfl : ((Nat.floor ((σ : ℝ) ^ (1 / (h : ℝ)) * Real.log (2 ^ w : ℝ)) + 1 : Nat) : ℝ) ≤
                2 * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) := by
              have hfl0 : (Nat.floor ((σ : ℝ) ^ (1 / (h : ℝ)) * Real.log (2 ^ w : ℝ)) : ℝ) ≤
                  (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) := by
                refine le_trans (Nat.floor_le ?_) (mul_le_mul_of_nonneg_left hlog2w
                  (le_trans zero_le_one hσpow_ge1))
                exact mul_nonneg (le_trans zero_le_one hσpow_ge1) (Real.log_nonneg (by
                  have : (1 : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast Nat.one_le_two_pow
                  exact_mod_cast this))
              have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
              have h1le : 1 ≤ (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) :=
                one_le_mul_of_one_le_of_one_le hσpow_ge1 hw1
              push_cast
              linarith
            exact Nat.le_trans h1 (Nat.le_floor hfl)
          · rw [(hTi i).2 (not_lt.mp hlt), Finset.card_empty]
            exact Nat.zero_le _
        have hTglob_le : Tglob.card ≤ Nat.floor (3 * (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ)) := by
          have hlog2w : Real.log (2 ^ (2 * w) : ℝ) ≤ 2 * (w : ℝ) := by
            rw [show (2 ^ (2 * w) : ℝ) = (2 : ℝ) ^ (2 * w) by norm_cast, Real.log_pow]
            push_cast
            have : (w : ℝ) * 2 * Real.log 2 ≤ (w : ℝ) * 2 * 1 :=
              mul_le_mul_of_nonneg_left real_log_two_lt_one.le (by positivity)
            linarith
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
          have h1le : 1 ≤ (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) :=
            one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk1 hσpow_ge1) hw1
          have hfl0 : (Nat.floor ((k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) *
              Real.log (2 ^ (2 * w) : ℝ)) : ℝ) ≤
              2 * (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) := by
            have h0 : 0 ≤ (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * Real.log (2 ^ (2 * w) : ℝ) :=
              mul_nonneg (by positivity) (Real.log_nonneg (by
                exact_mod_cast Nat.one_le_two_pow))
            have h1 := le_trans (Nat.floor_le h0)
              (mul_le_mul_of_nonneg_left hlog2w (by positivity))
            linarith
          have htot : ((Nat.floor ((k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) *
              Real.log (2 ^ (2 * w) : ℝ)) + 1 : Nat) : ℝ) ≤
              3 * (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) := by push_cast; linarith
          exact Nat.le_trans hTglob_card (Nat.le_floor htot)
        have hTcells_card : Tcells.card ≤ M := by
          have h1 : Tcells.card ≤ (Finset.univ.biUnion Ti).card + Tglob.card := Finset.card_union_le _ _
          have h2 : (Finset.univ.biUnion Ti).card ≤ ∑ i : Fin k, (Ti i).card := Finset.card_biUnion_le
          have h3 : (Tcells.card : ℝ) ≤ 5 * (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) := by
            have hsum_R : ((∑ i : Fin k, (Ti i).card : Nat) : ℝ) ≤
                2 * (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) := by
              have hfl_each : ∀ i : Fin k, ((Ti i).card : ℝ) ≤
                  2 * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) := fun i =>
                le_trans (by exact_mod_cast hTi_le i) (Nat.floor_le (by positivity))
              calc
                ((∑ i : Fin k, (Ti i).card : Nat) : ℝ) = ∑ i : Fin k, ((Ti i).card : ℝ) := by
                  push_cast; rfl
                _ ≤ ∑ _i : Fin k, 2 * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) :=
                  Finset.sum_le_sum fun i _ => hfl_each i
                _ = 2 * (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; ring
            have hglob_R : (Tglob.card : ℝ) ≤
                3 * (k : ℝ) * (σ : ℝ) ^ (1 / (h : ℝ)) * (w : ℝ) :=
              le_trans (by exact_mod_cast hTglob_le) (Nat.floor_le (by positivity))
            have hnat : Tcells.card ≤ (∑ i : Fin k, (Ti i).card) + Tglob.card :=
              le_trans h1 (Nat.add_le_add_right h2 _)
            have hcast : (Tcells.card : ℝ) ≤
                ((∑ i : Fin k, (Ti i).card : Nat) : ℝ) + (Tglob.card : ℝ) := by
              exact_mod_cast hnat
            linarith
          exact Nat.le_floor h3
        refine ⟨Tcells, hTcells_card, fun i q_r hqgood addr' next' heq => ?_⟩
        cases heq
        by_cases hlt : (gammaSet A p i (rStar i).val (extendPref (prefStar i) q0)).card < σ
        · obtain ⟨c, hcTi, hcmem⟩ := (hTi i).1 hlt |>.2 q_r hqgood
          exact ⟨c, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hcTi⟩),
            hcmem⟩
        · obtain ⟨c, hcglob, hcmem⟩ := hTglob_hit i q_r (not_lt.mp hlt) hqgood
          exact ⟨c, Finset.mem_union_right _ hcglob, hcmem⟩
  choose Tcells hTcells_card hTcells_hit using hT_exists
  -- Map each `p : Fin (2 ^ P)` to a padded vector `Fin M → Fin S` enumerating `Tcells p`.
  let cellList : Fin (2 ^ P) → Fin M → Fin S := fun p m =>
    if hm : m.val < (Tcells p).card then
      ((Tcells p).sort (· ≤ ·)).get ⟨m.val, by rw [(Tcells p).length_sort]; exact hm⟩
    else ⟨0, hS_pos⟩
  have hcellList_hit : ∀ p c, c ∈ Tcells p → ∃ m : Fin M, cellList p m = c := by
    intro p c hc
    have hmem_sort : c ∈ (Tcells p).sort (· ≤ ·) := (Tcells p).mem_sort (· ≤ ·) |>.mpr hc
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem_sort
    have hlt_card : idx.val < (Tcells p).card := by
      simpa [(Tcells p).length_sort] using idx.isLt
    have hlt_M : idx.val < M := lt_of_lt_of_le hlt_card (hTcells_card p)
    refine ⟨⟨idx.val, hlt_M⟩, ?_⟩
    dsimp only [cellList]
    simp only [hlt_card, ↓reduceDIte]
    exact hidx
  -- Define published-bit encoder and query decoder.
  let dsOf : (Fin k → D) → (Fin k → LiftHDB D Q h) := fun d i => (d i, (rStar i, prefStar i))
  let pubFn : (Fin k → D) → Fin (2 ^ P_out) := fun d =>
    let ds := dsOf d
    let p := A.pub ds
    encodePub hS_w p (fun m => (cellList p m, A.table ds (cellList p m)))
  let goodSuffixes (p : Fin (2 ^ P)) (i : Fin k) (q_r : Q) : Finset (Fin h → Q) :=
    Finset.univ.filter fun qs =>
      prefStar i = prefixOf (rStar i) qs ∧ qs (rStar i) = q_r ∧ A.accept p (i, qs) = true
  let goodPubSuffixes (pOut : Fin (2 ^ P_out)) (i : Fin k) (q_r : Q) : Finset (Fin h → Q) :=
    let dec := decodePub pOut
    let p := dec.1
    let cells := dec.2
    match A.query p with
    | .answer _ => goodSuffixes p i q_r
    | .probe addr _ =>
        (goodSuffixes p i q_r).filter fun qs =>
          ∃ m : Fin M, ∃ cv, cells m = some cv ∧ cv.1 = addr (i, qs)
  -- Helper picking a deterministic suffix & matching published value when `goodPubSuffixes` is nonempty.
  let chooseBranch (pOut : Fin (2 ^ P_out)) (iq : Fin k × Q) : CellProbeQuery (Fin k × Q) Bool S w T :=
    let dec := decodePub pOut
    let p := dec.1
    let cells := dec.2
    if hne : (goodPubSuffixes pOut iq.1 iq.2).Nonempty then
      let qsStar : Fin h → Q := hne.choose
      match hqp : A.query p with
      | .answer out => .answer (fun _ => out (iq.1, qsStar))
      | .probe addr next =>
          let hpub : ∃ m : Fin M, ∃ cv, cells m = some cv ∧ cv.1 = addr (iq.1, qsStar) := by
            have hmem : qsStar ∈ goodPubSuffixes pOut iq.1 iq.2 := hne.choose_spec
            dsimp only [goodPubSuffixes] at hmem
            rw [hqp] at hmem
            exact (Finset.mem_filter.mp hmem).2
          let val : Fin (2 ^ w) := (Classical.choose (Classical.choose_spec hpub)).2
          composeQuery (fun _ => (iq.1, qsStar)) (next val)
    else .answer (fun _ => false)
  let B : PubCellProbeDS (Fin k × Q) (Fin k → D) Bool S w T P_out :=
    { table := fun d => A.table (dsOf d)
      pub := pubFn
      accept := fun pOut iq => decide (goodPubSuffixes pOut iq.1 iq.2).Nonempty
      query := fun pOut => muxQuery hS_pos (chooseBranch pOut) }
  refine ⟨P_out, B, hP_out_bd, fun d iq hvalid hacc => ?_, ?_⟩
  · -- Soundness when `B.accept (B.pub d) iq = true`.
    let p := A.pub (dsOf d)
    have hdec : @decodePub P w S M (pubFn d) =
        (p, fun m => some (cellList p m, A.table (dsOf d) (cellList p m))) := by
      dsimp only [pubFn]
      exact decodePub_encodePub hS_w p _
    have hne : (goodPubSuffixes (pubFn d) iq.1 iq.2).Nonempty := by
      dsimp only [B] at hacc
      exact of_decide_eq_true hacc
    let qsStar : Fin h → Q := hne.choose
    have hmem : qsStar ∈ goodPubSuffixes (pubFn d) iq.1 iq.2 := hne.choose_spec
    have hqs_mem : qsStar ∈ goodSuffixes p iq.1 iq.2 := by
      dsimp only [goodPubSuffixes] at hmem
      rw [hdec] at hmem
      dsimp only at hmem
      cases hqp : A.query p <;> simp only [hqp] at hmem
      · exact hmem
      · exact (Finset.mem_filter.mp hmem).1
    simp only [goodSuffixes, Finset.mem_filter, Finset.mem_univ, true_and] at hqs_mem
    rcases hqs_mem with ⟨hprefEq, hqrEq, hAacc⟩
    have hvalA : directSumValid (liftHDBValid VDB h) (liftHValid VQ h) k
        (dsOf d) (iq.1, qsStar) := by
      refine ⟨fun j => ⟨hvalid.1 j, (hrStar_valid j).1⟩, ?_⟩
      dsimp only [liftHValid, dsOf]
      refine ⟨hprefEq, ?_⟩
      rw [hqrEq]
      exact hvalid.2
    have heval_eq : B.eval d iq = A.eval (dsOf d) (iq.1, qsStar) := by
      unfold PubCellProbeDS.eval PubCellProbeDS.toCellProbeDS CellProbeDS.eval
      dsimp only [B]
      rw [muxQuery_eval hS_pos]
      dsimp only [chooseBranch]
      split_ifs
      dsimp only [qsStar]
      have hp1 : (@decodePub P w S M (pubFn d)).1 = p := by
        rw [hdec]
      -- Split on `A.query (@decodePub P w S M (pubFn d)).1`.
      split
      · next out hqp =>
          have hqp' : A.query p = .answer out := by rw [← hp1]; exact hqp
          dsimp only [CellProbeQuery.eval]
          rw [hqp']; rfl
      · next addr next hqp =>
          have hqp' : A.query p = .probe addr next := by rw [← hp1]; exact hqp
          have hpub : ∃ m : Fin M, ∃ cv, (@decodePub P w S M (pubFn d)).2 m = some cv ∧
              cv.1 = addr (iq.1, hne.choose) := by
            have hstep : ∀ x : Fin h → Q, x ∈ goodPubSuffixes (pubFn d) iq.1 iq.2 →
                ∃ m : Fin M, ∃ cv, (@decodePub P w S M (pubFn d)).2 m = some cv ∧
                  cv.1 = addr (iq.1, x) := by
              intro x hx
              dsimp only [goodPubSuffixes] at hx
              rw [hqp] at hx
              exact (Finset.mem_filter.mp hx).2
            exact hstep hne.choose hne.choose_spec
          let m0 := Classical.choose hpub
          let cv0 := Classical.choose (Classical.choose_spec hpub)
          have hmatch := Classical.choose_spec (Classical.choose_spec hpub)
          have hm_some : (@decodePub P w S M (pubFn d)).2 m0 =
              some (cellList p m0, A.table (dsOf d) (cellList p m0)) := by
            rw [hdec]
          have hcv : cv0 = (cellList p m0, A.table (dsOf d) (cellList p m0)) :=
            Option.some.inj (hmatch.1.symm.trans hm_some)
          have hval_eq : cv0.2 = A.table (dsOf d) (addr (iq.1, hne.choose)) := by
            rw [hcv]
            dsimp only
            have hc_addr : cellList p m0 = addr (iq.1, hne.choose) := by
              have h1 : cv0.1 = addr (iq.1, hne.choose) := hmatch.2
              rw [hcv] at h1
              exact h1
            rw [hc_addr]
          rw [composeQuery_eval, hval_eq]
          conv_rhs => rw [hqp']
          rfl
    rw [heval_eq, hA.1 (dsOf d) (iq.1, qsStar) hvalA hAacc]
    dsimp only [directSumFn, liftHFn, dsOf]
    rw [hqrEq]
  · -- Coverage lower bound `δ / (4 * h) ≤ B.acceptProb (directSumDist k 𝒟)`.
    have hcov : ∀ d i q_r, isGoodAt A σ (A.pub (dsOf d)) i (rStar i) (prefStar i) q_r →
        B.accept (B.pub d) (i, q_r) = true := by
      intro d i q_r hgood
      let p := A.pub (dsOf d)
      have hdec : decodePub (B.pub d) =
          (p, fun m => some (cellList p m, A.table (dsOf d) (cellList p m))) := by
        dsimp only [B, pubFn]
        exact decodePub_encodePub hS_w p _
      dsimp only [B]
      rw [decide_eq_true_iff]
      have hS1_ne : (gammaSet A p i ((rStar i).val + 1)
          (Function.update (extendPref (prefStar i) q_r) (rStar i) q_r)).Nonempty := by
        by_cases hzero : (gammaSet A p i ((rStar i).val + 1)
            (Function.update (extendPref (prefStar i) q_r) (rStar i) q_r)).card = 0
        · have hbd := hgood.2
          rw [hzero] at hbd
          simp only [Nat.cast_zero] at hbd
          have hne0 := hgood.1
          have hmin_pos : 0 < min (σ : ℝ)
              ((gammaSet A p i (rStar i).val (extendPref (prefStar i) q_r)).card : ℝ) :=
            lt_min hσpos (Nat.cast_pos.mpr hne0.card_pos)
          have hdiv_pos : 0 < min (σ : ℝ)
              ((gammaSet A p i (rStar i).val (extendPref (prefStar i) q_r)).card : ℝ) /
              (σ : ℝ) ^ (1 / (h : ℝ)) :=
            div_pos hmin_pos (Real.rpow_pos_of_pos hσpos _)
          linarith
        · exact Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
      obtain ⟨act, hact⟩ := hS1_ne
      simp only [gammaSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hact
      obtain ⟨qs0, ⟨hm0, ha0⟩, rfl⟩ := hact
      have hpref0 : prefStar i = prefixOf (rStar i) qs0 := by
        funext m
        dsimp only [prefixOf]
        by_cases hlt : m.val < (rStar i).val
        · have hne : m ≠ rStar i := fun h => by subst h; exact Nat.lt_irrefl _ hlt
          have hm1 := hm0 m (Nat.lt_succ_of_lt hlt)
          simp only [hlt, ↓reduceIte]
          have hv := (hrStar_valid i).1 m
          simp only [hlt, ↓reduceIte] at hv
          cases ho : prefStar i m with
          | none => simp [ho] at hv
          | some qm =>
              simp only [Function.update_of_ne hne, extendPref, ho, Option.getD_some] at hm1
              rw [hm1]
        · have hv := (hrStar_valid i).1 m
          simp only [hlt, ↓reduceIte] at hv ⊢
          exact hv
      have hqr0 : qs0 (rStar i) = q_r := by
        have hm1 := hm0 (rStar i) (Nat.lt_succ_self (rStar i).val)
        simpa using hm1
      cases hqp : A.query p with
      | answer out =>
          refine ⟨qs0, ?_⟩
          dsimp only [goodPubSuffixes]
          rw [hdec]
          dsimp only
          rw [hqp]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpref0, hqr0, ha0⟩
      | probe addr next =>
          obtain ⟨c, hcT, hcmem⟩ := hTcells_hit p i q_r hgood addr next hqp
          obtain ⟨m, hm⟩ := hcellList_hit p c hcT
          simp only [gammaSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and] at hcmem
          obtain ⟨qs1, ⟨hm1, ha1⟩, hact1⟩ := hcmem
          have hpref1 : prefStar i = prefixOf (rStar i) qs1 := by
            funext m'
            dsimp only [prefixOf]
            by_cases hlt : m'.val < (rStar i).val
            · have hne : m' ≠ rStar i := fun h => by subst h; exact Nat.lt_irrefl _ hlt
              have hm1' := hm1 m' (Nat.lt_succ_of_lt hlt)
              simp only [hlt, ↓reduceIte]
              have hv := (hrStar_valid i).1 m'
              simp only [hlt, ↓reduceIte] at hv
              cases ho : prefStar i m' with
              | none => simp [ho] at hv
              | some qm =>
                  simp only [Function.update_of_ne hne, extendPref, ho, Option.getD_some] at hm1'
                  rw [hm1']
            · have hv := (hrStar_valid i).1 m'
              simp only [hlt, ↓reduceIte] at hv ⊢
              exact hv
          have hqr1 : qs1 (rStar i) = q_r := by
            have hm1' := hm1 (rStar i) (Nat.lt_succ_self (rStar i).val)
            simpa using hm1'
          have hfirst1 : firstAction (A.query p) (i, qs1) = some (addr (i, qs1)) := by
            rw [hqp]; rfl
          rw [hfirst1] at hact1
          have haddr1 : addr (i, qs1) = c := Option.some.inj hact1
          refine ⟨qs1, ?_⟩
          dsimp only [goodPubSuffixes]
          rw [hdec]
          dsimp only
          rw [hqp]
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpref1, hqr1, ha1⟩,
            m, (cellList p m, A.table (dsOf d) (cellList p m)), rfl, ?_⟩
          rw [hm, haddr1]
    -- Compare `B.acceptProb (directSumDist k 𝒟)` against `hrStar_exp`.
    have heps_le : ∀ d : Fin k → D,
        epsStarCond 𝒟 A σ (A.pub (dsOf d)) (dsOf d) ≤
          ((1 : ℝ) / k) * ∑ i : Fin k, ∑ q_r : Q, condY 𝒟 (d i) q_r *
            (if B.accept (B.pub d) (i, q_r) then 1 else 0) := by
      intro d
      unfold epsStarCond
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum; intro i _
      unfold epsICond
      dsimp only [dsOf]
      have hcoord : ∑ qs : Fin h → Q, condY (liftHDist h 𝒟) (d i, rStar i, prefStar i) qs *
          (if isGoodAt A σ (A.pub (dsOf d)) i (rStar i) (prefStar i) (qs (rStar i)) then 1 else 0) =
          ∑ q_r : Q, condY 𝒟 (d i) q_r *
            (if isGoodAt A σ (A.pub (dsOf d)) i (rStar i) (prefStar i) q_r then 1 else 0) := by
        by_cases hmd : margX 𝒟 (d i) = 0
        · have hcond0 : ∀ q_r, condY 𝒟 (d i) q_r = 0 := fun q_r => by unfold condY; simp [hmd]
          have hmL0 : margX (liftHDist h 𝒟) (d i, rStar i, prefStar i) = 0 := by
            rw [margX_liftHDist h𝒟, hmd, mul_zero]
          have hcondL0 : ∀ qs, condY (liftHDist h 𝒟) (d i, rStar i, prefStar i) qs = 0 :=
            fun qs => by unfold condY; simp [hmL0]
          simp [hcond0, hcondL0]
        · have hmd_pos : 0 < margX 𝒟 (d i) :=
            lt_of_le_of_ne ((isDist_margX h𝒟).nonneg _) (Ne.symm hmd)
          have hcond_sub : ∀ qs : Fin h → Q,
              condY (liftHDist h 𝒟) (d i, rStar i, prefStar i) qs =
                if prefStar i = prefixOf (rStar i) qs then
                  condY 𝒟 (d i) (qs (rStar i)) *
                    ∏ j : Fin h, if (rStar i).val < j.val then margY 𝒟 (qs j) else 1
                else 0 := fun qs => by
            convert condY_liftHDist hh h𝒟 (hrStar_valid i).2 hmd_pos qs
          simp_rw [hcond_sub]
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun qs : Fin h → Q => qs (rStar i))
            (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          apply Finset.sum_congr rfl; intro q_r _
          have hfib : ∑ qs ∈ Finset.univ.filter (fun qs : Fin h → Q => qs (rStar i) = q_r),
              (if prefStar i = prefixOf (rStar i) qs then
                condY 𝒟 (d i) (qs (rStar i)) *
                  ∏ j : Fin h, if (rStar i).val < j.val then margY 𝒟 (qs j) else 1
              else 0) * (if isGoodAt A σ (A.pub (dsOf d)) i (rStar i) (prefStar i) (qs (rStar i))
                then 1 else 0) =
              condY 𝒟 (d i) q_r *
                (if isGoodAt A σ (A.pub (dsOf d)) i (rStar i) (prefStar i) q_r then 1 else 0) := by
            have hterm : ∀ qs : Fin h → Q,
                (if qs (rStar i) = q_r then
                  (if prefStar i = prefixOf (rStar i) qs then
                    condY 𝒟 (d i) (qs (rStar i)) *
                      ∏ j : Fin h, if (rStar i).val < j.val then margY 𝒟 (qs j) else 1
                  else 0) * (if isGoodAt A σ (A.pub (dsOf d)) i (rStar i) (prefStar i)
                    (qs (rStar i)) then 1 else 0)
                else 0) =
                (condY 𝒟 (d i) q_r *
                  (if isGoodAt A σ (A.pub (dsOf d)) i (rStar i) (prefStar i) q_r then 1 else 0)) *
                  ∏ j : Fin h,
                    if j.val < (rStar i).val then
                      if prefStar i j = some (qs j) then 1 else 0
                    else if j = rStar i then
                      if qs j = q_r then 1 else 0
                    else margY 𝒟 (qs j) := by
              intro qs
              by_cases hqr : qs (rStar i) = q_r
              · by_cases hpeq : prefStar i = prefixOf (rStar i) qs
                · have hqr_ite : ∀ (a b : ℝ), (if qs (rStar i) = q_r then a else b) = a :=
                    fun _ _ => by simp [hqr]
                  have hpeq_ite : (if prefStar i = prefixOf (rStar i) qs then
                      condY 𝒟 (d i) (qs (rStar i)) *
                        ∏ j : Fin h, if (rStar i).val < j.val then margY 𝒟 (qs j) else 1
                      else 0) =
                      condY 𝒟 (d i) (qs (rStar i)) *
                        ∏ j : Fin h, if (rStar i).val < j.val then margY 𝒟 (qs j) else 1 := by
                    simp [hpeq]
                  rw [hqr_ite, hpeq_ite, hqr]
                  have hjlt : ∀ j : Fin h, j.val < (rStar i).val → prefStar i j = some (qs j) :=
                    fun j hj => by rw [hpeq]; simp [prefixOf, hj]
                  have hprod_eq : (∏ j : Fin h, if (rStar i).val < j.val then margY 𝒟 (qs j) else 1) =
                      ∏ j : Fin h,
                        if j.val < (rStar i).val then
                          if prefStar i j = some (qs j) then 1 else 0
                        else if j = rStar i then
                          if qs j = q_r then 1 else 0
                        else margY 𝒟 (qs j) := by
                    apply Finset.prod_congr rfl; intro j _
                    rcases lt_trichotomy j.val (rStar i).val with hlt | heq | hgt
                    · have hngt : ¬ ((rStar i).val < j.val) := by omega
                      simp [hlt, hngt, hjlt j hlt]
                    · have hjr : j = rStar i := Fin.ext heq
                      subst hjr
                      simp [hqr]
                    · have hnlt : ¬ (j.val < (rStar i).val) := by omega
                      have hne : j ≠ rStar i := fun h => by subst h; omega
                      simp [hnlt, hne, hgt]
                  rw [hprod_eq]
                  ring
                · simp only [hqr, hpeq, ↓reduceIte, zero_mul]
                  have hnot : ∃ j : Fin h, j.val < (rStar i).val ∧ prefStar i j ≠ some (qs j) := by
                    by_contra hall
                    push Not at hall
                    apply hpeq
                    funext j
                    dsimp only [prefixOf]
                    by_cases hlt : j.val < (rStar i).val
                    · simp only [hlt, ↓reduceIte]
                      exact hall j hlt
                    · have hv := (hrStar_valid i).1 j
                      simp only [hlt, ↓reduceIte] at hv ⊢
                      exact hv
                  obtain ⟨j0, hj0_lt, hj0_ne⟩ := hnot
                  symm
                  rw [mul_eq_zero]
                  right
                  exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0_lt, hj0_ne])
              · simp only [hqr, ↓reduceIte]
                symm
                rw [mul_eq_zero]
                right
                exact Finset.prod_eq_zero (Finset.mem_univ (rStar i)) (by simp [hqr])
            rw [Finset.sum_filter]
            simp_rw [hterm, ← Finset.mul_sum]
            let fProd : Fin h → Q → ℝ := fun j q =>
              if j.val < (rStar i).val then (if prefStar i j = some q then 1 else 0)
              else if j = rStar i then (if q = q_r then 1 else 0)
              else margY 𝒟 q
            have hps : (∑ qs : Fin h → Q, ∏ j : Fin h,
                if j.val < (rStar i).val then
                  if prefStar i j = some (qs j) then 1 else 0
                else if j = rStar i then
                  if qs j = q_r then 1 else 0
                else margY 𝒟 (qs j)) =
                ∏ j : Fin h, ∑ q : Q, fProd j q := (Fintype.prod_sum fProd).symm
            rw [hps]
            have h1_all : ∀ j : Fin h, ∑ q : Q, fProd j q = 1 := by
              intro j
              dsimp only [fProd]
              by_cases hlt : j.val < (rStar i).val
              · simp only [hlt, ↓reduceIte]
                have hv := (hrStar_valid i).1 j
                simp only [hlt, ↓reduceIte] at hv
                cases ho : prefStar i j with
                | none => simp [ho] at hv
                | some q0 =>
                    have hite : ∀ q : Q, (if some q0 = some q then (1 : ℝ) else 0) =
                        if q = q0 then 1 else 0 := fun q => by
                      by_cases hq : q = q0
                      · subst hq; simp
                      · have hne : some q0 ≠ some q := fun h => hq (Option.some.inj h).symm
                        simp [hq, hne]
                    simp_rw [hite]
                    simp
              · by_cases heq : j = rStar i
                · subst heq
                  simp only [hlt, ↓reduceIte]
                  simp
                · simp only [hlt, heq, ↓reduceIte]
                  exact (isDist_margY h𝒟).sum_eq_one
            simp_rw [h1_all, Finset.prod_const_one, mul_one]
          exact hfib
      rw [hcoord]
      apply Finset.sum_le_sum; intro q_r _
      apply mul_le_mul_of_nonneg_left _ (condY_nonneg h𝒟 (d i) q_r)
      by_cases hg : isGoodAt A σ (A.pub (dsOf d)) i (rStar i) (prefStar i) q_r
      · simp [hg, hcov d i q_r hg]
      · simp only [hg, ↓reduceIte]
        split_ifs <;> norm_num
    have haccB : ∑ d : Fin k → D, prodDist (margX 𝒟) k d *
        (((1 : ℝ) / k) * ∑ i : Fin k, ∑ q_r : Q, condY 𝒟 (d i) q_r *
          (if B.accept (B.pub d) (i, q_r) then 1 else 0)) =
        B.acceptProb (directSumDist k 𝒟) := by
      unfold PubCellProbeDS.acceptProb directSumDist
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d _
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro q_r _
      ring
    calc
      δ / (4 * (h : ℝ)) ≤ ∑ d : Fin k → D, prodDist (margX 𝒟) k d *
          epsStarCond 𝒟 A σ (A.pub (dsOf d)) (dsOf d) := hrStar_exp
      _ ≤ ∑ d : Fin k → D, prodDist (margX 𝒟) k d *
          (((1 : ℝ) / k) * ∑ i : Fin k, ∑ q_r : Q, condY 𝒟 (d i) q_r *
            (if B.accept (B.pub d) (i, q_r) then 1 else 0)) :=
          Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (heps_le d)
            (Finset.prod_nonneg fun i _ => (isDist_margX h𝒟).nonneg _)
      _ = B.acceptProb (directSumDist k 𝒟) := haccB

end PNP.PT06CellProbeEliminationCore
