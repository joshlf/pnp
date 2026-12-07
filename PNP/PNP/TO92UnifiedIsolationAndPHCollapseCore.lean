/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.TO92CountingOperatorsAndAmplificationCore

/-!
# Toda–Ogiwara (1992) Core: Unified Valiant–Vazirani Isolation and `PH` Absorption

This module proves the core randomized isolation and Polynomial-Time Hierarchy absorption theorems
of Seinosuke Toda and Mitsunori Ogiwara, *"Counting Classes Are at Least as Hard as the
Polynomial-Time Hierarchy"*, *SIAM Journal on Computing* **21**(2):316–328 (1992,
`doi:10.1137/0221023`; preliminary version in *6th IEEE Structure in Complexity Theory
Conference*, 1991, pp. 2–12, `doi:10.1109/sct.1991.160238`).

## Contents

1. **Unified `BP` Swapping, Idempotence, One-Sided `C=P` Amplification, and Commutation (`Section 1`):**
   - `overwhelming_exists_swap` (`∃·∃⁺·C ⊆ ∃⁺·∃·C`), `overwhelming_forall_swap`
     (`∀·∃⁺·C ⊆ ∃⁺·∀·C`), `overwhelming_idempotent` (`∃⁺·∃⁺·C ⊆ ∃⁺·C`),
     `bp_closedUnderPolyOddMaj`, and `bp_idempotent_of_majority_closed` (`BP·BP·C = BP·C`).
   - Exact one-sided amplification `r_ceqP_amplification` (`R·C=P = R⁺·C=P` via polynomial
     disjunction `∏ f_i = 0`) and `coR_ceqP_amplification` (`co-R·C=P = co-R⁺·C=P` via polynomial
     conjunction `∑ f_i^2 = 0`).
   - Unified `BP` commutation (`bp_exists_in_bp_of_isolation`, `bp_forall_in_bp_of_isolation`,
     `ph_subset_bp_of_isolation`).
2. **Pure-`Nat` Pairwise-Independent `GF(2)` Dyadic-Scale Valiant–Vazirani Isolation (`Section 2`):**
   - Affine `GF(2)` hash evaluator `innerProdGF2`, `affineBit`, and `affineHashZero`, certified
     in `CorePolyTimeFn`.
   - Elementary involution proofs of exact uniform marginals (`2 ^ (k * m)`) and exact pairwise
     independence (`2 ^ (k * (m - 1))`) over `Fin (2 ^ (k * (m + 1)))`.
   - Exact dyadic-scale Valiant–Vazirani isolation (`vv_dyadic_isolation_ge_eighth`: probability
     `≥ 1 / (8 * (m + 1))` across the `m + 1` scales `0, 2, 3, ..., m + 1`, and `0` when `S = ∅`),
     amplified over `(m + 1) * (6 * q)` independent hashes to error `≤ 2^{-q}` via
     `2 * 7 ^ 6 ≤ 8 ^ 6` (`vv_multi_trial_isolation_exp`).
3. **Engine 1 — `∀ prime p, PH ⊆ BP·Mod_p P` (`Section 3`):**
   - `to92_exists_modP_in_bp_modP` (`∃·Mod_p P ⊆ BP·Mod_p P`) via Fermat's Little Theorem
     indicator and multi-trial `GF(2)` isolation (`1 - ∏ (1 - ∑_{h_j = 0} f)`).
   - `to92_ph_subset_bp_modP`: for every prime `p`, every `Σ_k^P` and `Π_k^P` language lies in
     `BP·Mod_p P` (instantiating `p = 2` for `PH ⊆ BP·⊕P`).
4. **Engine 2 — Pure-`Int` `{0, 1}`-`GapP` Indicators, `PH ⊆ BP·C=P ⊆ BP·PP`, & One-Sided Isolation (`Section 4`):**
   - `OverwhelmingZeroOneGapP` closed under `InP`, `ComplOp` (`1 - f`), `ExistsOp`
     (`1 - ∏ (1 - ∑_{h_j = 0} f)`), and `ForallOp`, proving
     `to92_ph_subset_overwhelmingZeroOneGapP`.
   - Direct corollaries `to92_ph_subset_bp_ceqP`, `to92_ph_subset_bp_PP`, and
     `to92_ph_subset_bp_modP_all_ge_two`.
   - One-sided counting inclusions: `to92_np_subset_r_ceqP` (`NP ⊆ R·C=P`),
     `to92_pi2_subset_r_ceqP` (`Π_2^P ⊆ R·C=P` via `∑_y f^2 = 0`), and the pure-`Int` isolated-sum
     theorem `to92_exists_coCeqP_in_r_coCeqP` (`∃·co-C=P ⊆ R·co-C=P` via `∑_{h=0} f = f(y*) ≠ 0`
     aggregated by `∑_j G_j^2 ≠ 0`).
-/

set_option autoImplicit false

namespace PNP.TO92UnifiedIsolationAndPHCollapseCore

open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord pairWord_length
  fstWord_pairWord sndWord_pairWord fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_id core_const core_consBit core_headBit
  core_tailW core_isNil core_fst core_snd core_comp core_consBit_of core_tailW_of core_isNil_of
  core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool
  core_loopBits_bounded core_unaryLenMul)
open PNP.OgiwaraWatanabePeqNPTheorem (unaryWord unaryWord_length unaryWord_inj core_loopN_bounded
  dropUnaryW dropUnaryW_eq core_dropUnaryW takeUnaryW takeUnaryW_eq core_takeUnaryW
  unaryLeW unaryLeW_eq core_unaryLeW)
open PNP.TO92CountingOperatorsAndAmplificationCore

/-! ## Section 1: `BP` Swapping, Idempotence, One-Sided `C=P` Amplification, and Commutation -/

/-- Casts the cardinality of a `Fin (2 ^ a)` filter on `wordOfFin` across an equality `a = b`. -/
theorem card_filter_wordOfFin_cast {a b : Nat} (h : a = b) (P : Word → Prop)
    [DecidablePred P] :
    (Finset.univ.filter (fun ρ : Fin (2 ^ a) => P (wordOfFin a ρ))).card =
    (Finset.univ.filter (fun ρ : Fin (2 ^ b) => P (wordOfFin b ρ))).card := by
  subst h; rfl

/-- Swapping `∃ · OverwhelmingOp C ⊆ OverwhelmingOp (ExistsOp C)` via union bound over `2 ^ m`. -/
theorem overwhelming_exists_swap {C : CompClass} (hP : ClosedUnderPolyPullback C)
    {L : Lang} (hL : ExistsOp (OverwhelmingOp C) L) : OverwhelmingOp (ExistsOp C) L := by
  rcases hL with ⟨m, L', hL', hspec⟩
  intro q
  rcases hL' (.add m q) with ⟨r₁, A, hA, hAerr⟩
  let r : PolyExpr := r₁.comp (PolyExpr.pairLen m)
  let B : Lang := fun z =>
    decide (∃ y : Fin (2 ^ m.eval (fstWord z).length),
      A (pairWord (pairWord (fstWord z) (wordOfFin (m.eval (fstWord z).length) y)) (sndWord z)) = true)
  have hB : ExistsOp C B := by
    let tr : Word → Word := fun w =>
      let z := fstWord w
      let y := takeUnaryW (unaryWord (m.eval (fstWord z).length)) (sndWord w)
      pairWord (pairWord (fstWord z) y) (sndWord z)
    have htr : CorePolyTimeFn tr :=
      core_pair (core_pair (core_fst_of core_fst)
        (core_takeUnaryW (core_comp (core_polyExpr_unary m) (core_fst_of core_fst)) core_snd))
        (core_snd_of core_fst)
    refine ⟨m, fun w => A (tr w), hP hA htr, fun z => ?_⟩
    simp only [B, decide_eq_true_eq]
    have hmle : m.eval (fstWord z).length ≤ m.eval z.length := m.eval_mono (fstWord_length_le z)
    constructor
    · rintro ⟨y, hy⟩
      let w := wordOfFin (m.eval (fstWord z).length) y ++
        List.replicate (m.eval z.length - m.eval (fstWord z).length) false
      have hwlen : w.length = m.eval z.length := by simp [w]; omega
      refine ⟨finOfWord (m.eval z.length) w hwlen, ?_⟩
      simpa [tr, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, unaryWord_length,
        wordOfFin_finOfWord, w, List.take_left' (wordOfFin_length _ _)] using hy
    · rintro ⟨w, hw⟩
      have htlen : ((wordOfFin (m.eval z.length) w).take (m.eval (fstWord z).length)).length =
          m.eval (fstWord z).length := by simp [Nat.min_eq_left hmle]
      refine ⟨finOfWord (m.eval (fstWord z).length) _ htlen, ?_⟩
      rw [wordOfFin_finOfWord]
      simpa [tr, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, unaryWord_length] using hw
  refine ⟨r, B, hB, fun x => ?_⟩
  have hsub : errCount B r L x ≤
      ∑ y : Fin (2 ^ m.eval x.length),
        (Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
          A (pairWord (pairWord x (wordOfFin (m.eval x.length) y)) (wordOfFin (r.eval x.length) ρ)) ≠
            L' (pairWord x (wordOfFin (m.eval x.length) y)))).card := by
    unfold errCount
    have hinc : Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
        B (pairWord x (wordOfFin (r.eval x.length) ρ)) ≠ L x) ⊆
      Finset.univ.biUnion (fun y : Fin (2 ^ m.eval x.length) =>
        Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
          A (pairWord (pairWord x (wordOfFin (m.eval x.length) y)) (wordOfFin (r.eval x.length) ρ)) ≠
            L' (pairWord x (wordOfFin (m.eval x.length) y)))) := by
      intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hρ ⊢
      by_contra hall
      apply hρ
      have hagree : ∀ y : Fin (2 ^ m.eval x.length),
          A (pairWord (pairWord x (wordOfFin (m.eval x.length) y)) (wordOfFin (r.eval x.length) ρ)) =
            L' (pairWord x (wordOfFin (m.eval x.length) y)) := by
        intro y; by_contra hne; exact hall ⟨y, hne⟩
      have hiffB : B (pairWord x (wordOfFin (r.eval x.length) ρ)) = true ↔ L x = true := by
        rw [hspec x]
        dsimp only [B]
        rw [decide_eq_true_eq, sndWord_pairWord]
        generalize hz : fstWord (pairWord x (wordOfFin (r.eval x.length) ρ)) = z'
        have hz' : z' = x := by rw [← hz, fstWord_pairWord]
        subst hz'
        exact exists_congr fun y => by rw [hagree y]
      cases hB1 : B (pairWord x (wordOfFin (r.eval x.length) ρ)) <;>
        cases hL1 : L x <;> simp [hB1, hL1] at hiffB ⊢
    exact le_trans (Finset.card_le_card hinc) Finset.card_biUnion_le
  have hterm : ∀ y : Fin (2 ^ m.eval x.length),
      2 ^ (m.eval x.length + q.eval x.length) *
        (Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
          A (pairWord (pairWord x (wordOfFin (m.eval x.length) y)) (wordOfFin (r.eval x.length) ρ)) ≠
            L' (pairWord x (wordOfFin (m.eval x.length) y)))).card ≤ 2 ^ r.eval x.length := by
    intro y
    let xy := pairWord x (wordOfFin (m.eval x.length) y)
    have hlen : r₁.eval xy.length = r.eval x.length := by simp [xy, r, pairWord_length]
    have hxy_ge : x.length ≤ xy.length := by simp [xy, pairWord_length]; omega
    have hqle : m.eval x.length + q.eval x.length ≤ (PolyExpr.add m q).eval xy.length := by
      simp only [PolyExpr.eval]; exact Nat.add_le_add (m.eval_mono hxy_ge) (q.eval_mono hxy_ge)
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hqle
    have herr_y := hAerr xy
    unfold errCount at herr_y
    rw [card_filter_wordOfFin_cast hlen (fun w => A (pairWord xy w) ≠ L' xy), hlen] at herr_y
    exact le_trans (Nat.mul_le_mul_right _ hpow) herr_y
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2 ^ m.eval x.length))))
    fun y _ => hterm y
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.pow_add] at hsum
  have h1 : 2 ^ m.eval x.length * (2 ^ q.eval x.length * errCount B r L x) ≤
      2 ^ m.eval x.length * 2 ^ r.eval x.length := by
    calc
      _ = (2 ^ m.eval x.length * 2 ^ q.eval x.length) * errCount B r L x := by ring
      _ ≤ (2 ^ m.eval x.length * 2 ^ q.eval x.length) * ∑ y, _ := Nat.mul_le_mul_left _ hsub
      _ ≤ 2 ^ m.eval x.length * 2 ^ r.eval x.length := hsum
  exact Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos _)

/-- Swapping `∀ · OverwhelmingOp C ⊆ OverwhelmingOp (ForallOp C)`. -/
theorem overwhelming_forall_swap {C : CompClass} (hP : ClosedUnderPolyPullback C)
    {L : Lang} (hL : ForallOp (OverwhelmingOp C) L) : OverwhelmingOp (ForallOp C) L := by
  have hP' : ClosedUnderPolyPullback (ComplOp C) := fun h hg => hP h hg
  have hex : ExistsOp (OverwhelmingOp (ComplOp C)) (fun x => !L x) := by
    have h1 : ComplOp (ForallOp (OverwhelmingOp C)) (fun x => !L x) := by
      simpa [ComplOp] using hL
    have h2 := (complOp_forallOp_iff (OverwhelmingOp C) (fun x => !L x)).mp h1
    rcases h2 with ⟨m, L', hL', hs⟩
    exact ⟨m, L', (overwhelming_compl C L').mpr hL', hs⟩
  have hsw := overwhelming_exists_swap hP' hex
  have hco : OverwhelmingOp (ComplOp (ForallOp C)) (fun x => !L x) :=
    overwhelming_mono (fun _ h => (complOp_forallOp_iff C _).mpr h) hsw
  have hfin := (overwhelming_compl (ForallOp C) (fun x => !L x)).mp hco
  simpa [ComplOp] using hfin

/-- Idempotence `OverwhelmingOp (OverwhelmingOp C) ⊆ OverwhelmingOp C` under pullback closure. -/
theorem overwhelming_idempotent {C : CompClass} (hP : ClosedUnderPolyPullback C)
    {L : Lang} (hL : OverwhelmingOp (OverwhelmingOp C) L) : OverwhelmingOp C L := by
  intro q
  rcases hL (.add q (.const 1)) with ⟨r₁, A, hA, hAerr⟩
  rcases hA (.add q (.const 1)) with ⟨r₂, B, hB, hBerr⟩
  let r₂' : PolyExpr := r₂.comp (PolyExpr.pairLen r₁)
  let R : PolyExpr := .add r₁ r₂'
  let tr : Word → Word := fun z =>
    let x := fstWord z
    let w := sndWord z
    let r₁U := unaryWord (r₁.eval x.length)
    pairWord (pairWord x (takeUnaryW r₁U w)) (dropUnaryW r₁U w)
  have htr : CorePolyTimeFn tr :=
    core_pair (core_pair core_fst
      (core_takeUnaryW (core_comp (core_polyExpr_unary r₁) core_fst) core_snd))
      (core_dropUnaryW (core_comp (core_polyExpr_unary r₁) core_fst) core_snd)
  refine ⟨R, fun z => B (tr z), hP hB htr, fun x => ?_⟩
  let e := joinFinEquiv (r₁.eval x.length) (r₂'.eval x.length)
  have hcard : errCount (fun z => B (tr z)) R L x ≤
      errCount A r₁ L x * 2 ^ r₂'.eval x.length +
      ∑ ρ₁ : Fin (2 ^ r₁.eval x.length),
        (Finset.univ.filter (fun ρ₂ : Fin (2 ^ r₂'.eval x.length) =>
          B (pairWord (pairWord x (wordOfFin (r₁.eval x.length) ρ₁))
            (wordOfFin (r₂'.eval x.length) ρ₂)) ≠
          A (pairWord x (wordOfFin (r₁.eval x.length) ρ₁)))).card := by
    unfold errCount
    have hbij : (Finset.univ.filter (fun w : Fin (2 ^ R.eval x.length) =>
        B (tr (pairWord x (wordOfFin (R.eval x.length) w))) ≠ L x)).card =
      (Finset.univ.filter (fun p : Fin (2 ^ r₁.eval x.length) × Fin (2 ^ r₂'.eval x.length) =>
        B (pairWord (pairWord x (wordOfFin (r₁.eval x.length) p.1))
          (wordOfFin (r₂'.eval x.length) p.2)) ≠ L x)).card := by
      refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        have hew : wordOfFin (R.eval x.length) w =
            wordOfFin (r₁.eval x.length) (e.symm w).1 ++ wordOfFin (r₂'.eval x.length) (e.symm w).2 := by
          have h := wordOfFin_joinFin (r₁.eval x.length) (r₂'.eval x.length) (e.symm w).1 (e.symm w).2
          have hinv : joinFin (r₁.eval x.length) (r₂'.eval x.length) (e.symm w) = w := e.apply_symm_apply w
          simpa [R, PolyExpr.eval, hinv] using h
        simpa [tr, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, dropUnaryW_eq, unaryWord_length,
          hew, List.take_left' (wordOfFin_length _ _), List.drop_left' (wordOfFin_length _ _)] using hw
      · intro _ _ _ _ h; exact e.symm.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply p⟩
        have hew : wordOfFin (R.eval x.length) (e p) =
            wordOfFin (r₁.eval x.length) p.1 ++ wordOfFin (r₂'.eval x.length) p.2 := by
          simpa [R, PolyExpr.eval, e, joinFinEquiv] using
            wordOfFin_joinFin (r₁.eval x.length) (r₂'.eval x.length) p.1 p.2
        simpa [tr, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, dropUnaryW_eq, unaryWord_length,
          hew, List.take_left' (wordOfFin_length _ _), List.drop_left' (wordOfFin_length _ _)] using hp
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
    have hpt : ∀ ρ₁ : Fin (2 ^ r₁.eval x.length),
        (∑ ρ₂ : Fin (2 ^ r₂'.eval x.length),
          if B (pairWord (pairWord x (wordOfFin (r₁.eval x.length) ρ₁))
            (wordOfFin (r₂'.eval x.length) ρ₂)) ≠ L x then 1 else 0) ≤
        (if A (pairWord x (wordOfFin (r₁.eval x.length) ρ₁)) ≠ L x then 2 ^ r₂'.eval x.length else 0) +
        (Finset.univ.filter (fun ρ₂ : Fin (2 ^ r₂'.eval x.length) =>
          B (pairWord (pairWord x (wordOfFin (r₁.eval x.length) ρ₁))
            (wordOfFin (r₂'.eval x.length) ρ₂)) ≠
          A (pairWord x (wordOfFin (r₁.eval x.length) ρ₁)))).card := by
      intro ρ₁
      by_cases hAeq : A (pairWord x (wordOfFin (r₁.eval x.length) ρ₁)) = L x
      · simp only [hAeq, ne_eq, not_true_eq_false, ↓reduceIte, zero_add, Finset.card_filter]
        exact le_refl _
      · simp only [hAeq, ne_eq, not_false_eq_true, ↓reduceIte]
        have hle : (∑ ρ₂ : Fin (2 ^ r₂'.eval x.length),
            if B (pairWord (pairWord x (wordOfFin (r₁.eval x.length) ρ₁))
              (wordOfFin (r₂'.eval x.length) ρ₂)) ≠ L x then 1 else 0) ≤ 2 ^ r₂'.eval x.length := by
          calc
            _ ≤ ∑ _ρ₂ : Fin (2 ^ r₂'.eval x.length), 1 :=
              Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
            _ = _ := by simp
        exact le_trans hle (Nat.le_add_right _ _)
    calc
      _ ≤ ∑ ρ₁, ((if A (pairWord x (wordOfFin (r₁.eval x.length) ρ₁)) ≠ L x
            then 2 ^ r₂'.eval x.length else 0) + _) := Finset.sum_le_sum fun ρ₁ _ => hpt ρ₁
      _ = _ := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.card_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ₁ _ => by split_ifs <;> simp
  have h1 : 2 ^ (q.eval x.length + 1) * (errCount A r₁ L x * 2 ^ r₂'.eval x.length) ≤
      2 ^ R.eval x.length := by
    have hA1 := hAerr x
    simp only [PolyExpr.eval] at hA1
    calc
      _ = (2 ^ (q.eval x.length + 1) * errCount A r₁ L x) * 2 ^ r₂'.eval x.length := by ring
      _ ≤ 2 ^ r₁.eval x.length * 2 ^ r₂'.eval x.length := Nat.mul_le_mul_right _ hA1
      _ = 2 ^ R.eval x.length := by simp [R, PolyExpr.eval, Nat.pow_add]
  have h2 : 2 ^ (q.eval x.length + 1) *
      (∑ ρ₁ : Fin (2 ^ r₁.eval x.length),
        (Finset.univ.filter (fun ρ₂ : Fin (2 ^ r₂'.eval x.length) =>
          B (pairWord (pairWord x (wordOfFin (r₁.eval x.length) ρ₁))
            (wordOfFin (r₂'.eval x.length) ρ₂)) ≠
          A (pairWord x (wordOfFin (r₁.eval x.length) ρ₁)))).card) ≤ 2 ^ R.eval x.length := by
    rw [Finset.mul_sum]
    have hterm : ∀ ρ₁ : Fin (2 ^ r₁.eval x.length),
        2 ^ (q.eval x.length + 1) *
          (Finset.univ.filter (fun ρ₂ : Fin (2 ^ r₂'.eval x.length) =>
            B (pairWord (pairWord x (wordOfFin (r₁.eval x.length) ρ₁))
              (wordOfFin (r₂'.eval x.length) ρ₂)) ≠
            A (pairWord x (wordOfFin (r₁.eval x.length) ρ₁)))).card ≤ 2 ^ r₂'.eval x.length := by
      intro ρ₁
      let xρ := pairWord x (wordOfFin (r₁.eval x.length) ρ₁)
      have hlen : r₂.eval xρ.length = r₂'.eval x.length := by simp [xρ, r₂', pairWord_length]
      have hge : x.length ≤ xρ.length := by simp [xρ, pairWord_length]; omega
      have hqle : q.eval x.length + 1 ≤ (PolyExpr.add q (.const 1)).eval xρ.length := by
        simp only [PolyExpr.eval]; exact Nat.add_le_add_right (q.eval_mono hge) 1
      have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hqle
      have herr_ρ := hBerr xρ
      unfold errCount at herr_ρ
      rw [card_filter_wordOfFin_cast hlen (fun w => B (pairWord xρ w) ≠ A xρ), hlen] at herr_ρ
      exact le_trans (Nat.mul_le_mul_right _ hpow) herr_ρ
    calc
      _ ≤ ∑ _ρ₁ : Fin (2 ^ r₁.eval x.length), 2 ^ r₂'.eval x.length :=
        Finset.sum_le_sum fun ρ₁ _ => hterm ρ₁
      _ = 2 ^ R.eval x.length := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        simp [R, PolyExpr.eval, Nat.pow_add]
  have htot : 2 ^ (q.eval x.length + 1) * errCount (fun z => B (tr z)) R L x ≤
      2 * 2 ^ R.eval x.length := by
    calc
      _ ≤ 2 ^ (q.eval x.length + 1) * _ := Nat.mul_le_mul_left _ hcard
      _ = 2 ^ (q.eval x.length + 1) * (errCount A r₁ L x * 2 ^ r₂'.eval x.length) +
          2 ^ (q.eval x.length + 1) * _ := Nat.mul_add _ _ _
      _ ≤ 2 ^ R.eval x.length + 2 ^ R.eval x.length := Nat.add_le_add h1 h2
      _ = 2 * 2 ^ R.eval x.length := by ring
  rw [Nat.pow_succ] at htot
  have htot' : 2 * (2 ^ q.eval x.length * errCount (fun z => B (tr z)) R L x) ≤
      2 * 2 ^ R.eval x.length := by linarith
  exact Nat.le_of_mul_le_mul_left htot' (by decide)

/-- Builds a concatenation of `n` index chunks of width `n`, where chunk `j` is
`unaryWord j ++ replicate (n - j) false`. -/
def indexChunkTable (n : Nat) : Word :=
  (List.finRange n).flatMap (fun j => unaryWord j.val ++ List.replicate (n - j.val) false)

/-- Slicing chunk `j : Fin n` of `indexChunkTable n` yields `unaryWord j ++ false^(n - j)`. -/
theorem sliceChunk_indexChunkTable (n : Nat) (j : Fin n) :
    sliceChunk (unaryWord j.val) (unaryWord n) (indexChunkTable n) =
      unaryWord j.val ++ List.replicate (n - j.val) false := by
  rw [sliceChunk_eq, unaryWord_length, unaryWord_length]
  unfold indexChunkTable
  have hgen : ∀ (k base : Nat), base + k ≤ n → ∀ (i : Fin k),
      (((List.finRange k).flatMap (fun m =>
        unaryWord (base + m.val) ++ List.replicate (n - (base + m.val)) false)).drop (i.val * n)).take n =
      unaryWord (base + i.val) ++ List.replicate (n - (base + i.val)) false := by
    intro k
    induction k with
    | zero => intro _ _ i; exact Fin.elim0 i
    | succ k ih =>
        intro base hbk i
        rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
        have h0len : (unaryWord (base + 0) ++ List.replicate (n - (base + 0)) false).length = n := by
          simp [unaryWord_length]; omega
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero]
          exact List.take_left' h0len
        · intro m
          have hdrop :
              ((unaryWord (base + 0) ++ List.replicate (n - (base + 0)) false) ++
                (List.finRange k).flatMap (fun r =>
                  unaryWord (base + r.succ.val) ++ List.replicate (n - (base + r.succ.val)) false)).drop
                ((m.val + 1) * n) =
              ((List.finRange k).flatMap (fun r =>
                unaryWord (base + 1 + r.val) ++ List.replicate (n - (base + 1 + r.val)) false)).drop
                (m.val * n) := by
            rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' h0len]
            congr 1
            refine List.flatMap_congr fun r _ => ?_
            have hadd : base + r.succ.val = base + 1 + r.val := by simp [Fin.val_succ]; omega
            rw [hadd]
          rw [Fin.val_succ]
          change (((unaryWord (base + 0) ++ List.replicate (n - (base + 0)) false) ++
              (List.finRange k).flatMap (fun r =>
                unaryWord (base + r.succ.val) ++ List.replicate (n - (base + r.succ.val)) false)).drop
              ((m.val + 1) * n)).take n = _
          rw [hdrop]
          have hres := ih (base + 1) (by omega) m
          have hadd : base + (m.val + 1) = base + 1 + m.val := by omega
          simpa [hadd] using hres
  simpa using hgen n 0 (by omega) j

private theorem repeat_succ_left_local {α : Type _} (f : α → α) : ∀ (n : Nat) (x : α),
    Nat.repeat f (n + 1) x = Nat.repeat f n (f x)
  | 0, _ => rfl
  | n + 1, x => congrArg f (repeat_succ_left_local f n x)

private theorem core_indexChunkTable (t : PolyExpr) :
    CorePolyTimeFn (fun x => indexChunkTable (t.eval x.length)) := by
  -- Build chunks in reverse `j = t-1, ..., 0`, prepending `unaryWord j ++ replicate (t - j) false`.
  let step : Word → Word → Word := fun st u =>
    let rem := fstWord st
    let rest := sndWord st
    let fz := fstWord rest
    let acc := sndWord rest
    if rem.isEmpty then st
    else
      let rem' := rem.tail
      let fz' := false :: fz
      pairWord rem' (pairWord fz' ((rem' ++ fz') ++ acc))
  have hst := core_fst_of core_snd
  have hrem := core_fst_of hst
  have hrest := core_snd_of hst
  have hfz := core_fst_of hrest
  have hacc := core_snd_of hrest
  have hrem' := core_tailW_of hrem
  have hfz' := core_consBit_of hfz false
  have hstep : CorePolyTimeFn (fun p => step (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_pair hrem' (core_pair hfz' (core_append (core_append hrem' hfz') hacc)))).of_eq fun _ => rfl
  rcases (polyBound_iff_std t.eval).mp t.polyBound with ⟨ct, dt, hct⟩
  have hbdFn := core_polyExpr_unary t
  have hrep : ∀ (k n : Nat) (acc u : Word), k ≤ n →
      sndWord (sndWord (Nat.repeat (fun st => step st u) k
        (pairWord (unaryWord k) (pairWord (List.replicate (n - k) false) acc)))) =
      (List.finRange k).flatMap (fun j => unaryWord j.val ++ List.replicate (n - j.val) false) ++ acc := by
    intro k
    induction k with
    | zero => intro n acc u _; simp [Nat.repeat, sndWord_pairWord]
    | succ k ih =>
        intro n acc u hkn
        rw [repeat_succ_left_local]
        have hsub : n - (k + 1) + 1 = n - k := by omega
        have hstep_eq : step (pairWord (unaryWord (k + 1))
            (pairWord (List.replicate (n - (k + 1)) false) acc)) u =
            pairWord (unaryWord k) (pairWord (List.replicate (n - k) false)
              ((unaryWord k ++ List.replicate (n - k) false) ++ acc)) := by
          have hrf : false :: List.replicate (n - (k + 1)) false = List.replicate (n - k) false := by
            rw [← List.replicate_succ, hsub]
          dsimp only [step]
          rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
          simp only [unaryWord, List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, List.tail_cons, hrf]
        rw [hstep_eq, ih n _ u (by omega)]
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton]
        have hcast : ((List.finRange k).map Fin.castSucc).flatMap
            (fun j => unaryWord j.val ++ List.replicate (n - j.val) false) =
            (List.finRange k).flatMap
              (fun j => unaryWord j.val ++ List.replicate (n - j.val) false) := by
          rw [List.flatMap_map]; rfl
        rw [hcast, List.append_assoc, List.append_assoc]
        simp [Fin.val_last]
  have hloop := @core_loopN_bounded (fun u => unaryWord (t.eval u.length))
    (fun u => pairWord (unaryWord (t.eval u.length)) (pairWord [] [])) step
    hbdFn (core_pair hbdFn (core_const (pairWord [] []))) hstep
    (fun u st => ∃ k : Nat, ∃ acc : Word, k ≤ t.eval u.length ∧
      st = pairWord (unaryWord k) (pairWord (List.replicate (t.eval u.length - k) false) acc) ∧
      acc.length = (t.eval u.length - k) * t.eval u.length)
    (ct * ct + 4 * ct + 3) (dt + dt)
    (fun u => ⟨t.eval u.length, [], le_refl _, by simp, by simp⟩)
    (fun u st hinv => by
      rcases hinv with ⟨k, acc, hkt, rfl, hacclen⟩
      have h1 : 1 ≤ (u.length + 1) ^ dt := Nat.pow_pos (Nat.succ_pos u.length)
      have ht := hct u.length
      have hbd : (pairWord (unaryWord k)
          (pairWord (List.replicate (t.eval u.length - k) false) acc)).length ≤
          (ct * ct + 4 * ct + 3) * (u.length + 1) ^ (dt + dt) := by
        rw [pairWord_length, pairWord_length, unaryWord_length, List.length_replicate, hacclen]
        have hsq : (t.eval u.length - k) * t.eval u.length ≤
            (ct * (u.length + 1) ^ dt) * (ct * (u.length + 1) ^ dt) :=
          Nat.mul_le_mul (le_trans (Nat.sub_le _ _) ht) ht
        have hsq' : (ct * (u.length + 1) ^ dt) * (ct * (u.length + 1) ^ dt) =
            ct * ct * (u.length + 1) ^ (dt + dt) := by rw [Nat.pow_add]; ring
        have hlin : (u.length + 1) ^ dt ≤ (u.length + 1) ^ (dt + dt) :=
          Nat.pow_le_pow_right (Nat.succ_pos u.length) (Nat.le_add_right dt dt)
        have h1' : 1 ≤ (u.length + 1) ^ (dt + dt) := Nat.pow_pos (Nat.succ_pos u.length)
        have h2k : 2 * k + 2 * (t.eval u.length - k) = 2 * t.eval u.length := by omega
        have h2t : 2 * t.eval u.length ≤ 4 * ct * (u.length + 1) ^ (dt + dt) := by
          have : ct * (u.length + 1) ^ dt ≤ ct * (u.length + 1) ^ (dt + dt) :=
            Nat.mul_le_mul_left ct hlin
          nlinarith
        nlinarith
      refine ⟨hbd, ?_⟩
      cases k with
      | zero =>
          exact ⟨0, acc, Nat.zero_le _, by simp [step, fstWord_pairWord, unaryWord], hacclen⟩
      | succ k' =>
          have hsub : t.eval u.length - (k' + 1) + 1 = t.eval u.length - k' := by omega
          have hrf : false :: List.replicate (t.eval u.length - (k' + 1)) false =
              List.replicate (t.eval u.length - k') false := by
            rw [← List.replicate_succ, hsub]
          refine ⟨k', (unaryWord k' ++ List.replicate (t.eval u.length - k') false) ++ acc,
            by omega, ?_, ?_⟩
          · dsimp only [step]
            rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
            simp only [unaryWord, List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true,
              ↓reduceIte, List.tail_cons, hrf]
          · simp only [List.length_append, unaryWord_length, List.length_replicate, hacclen]
            have hadd : k' + (t.eval u.length - k') = t.eval u.length := by omega
            rw [hadd, ← hsub, Nat.add_mul, Nat.one_mul, Nat.add_comm])
  exact (core_snd_of (core_snd_of hloop)).of_eq fun x => by
    rw [unaryWord_length]
    have h0 : (pairWord [] [] : Word) = pairWord (List.replicate (t.eval x.length - t.eval x.length) false) [] := by
      simp
    have h := hrep (t.eval x.length) (t.eval x.length) [] x (le_refl _)
    rw [← h0] at h
    simpa [indexChunkTable] using h

/-- `InBP C` inherits `ClosedUnderPolyOddMaj` whenever `C` is closed under pullbacks and odd
majority, using balanced `true`/`false` padding up to `u(|pairWord z ρ|)`. -/
theorem bp_closedUnderPolyOddMaj {C : CompClass}
    (hP : ClosedUnderPolyPullback C) (hMaj : ClosedUnderPolyOddMaj C) :
    ClosedUnderPolyOddMaj (InBP C) := by
  intro A r u hA
  have hAOv : OverwhelmingOp C A := (bp_amplification hMaj A).mp hA
  let t : PolyExpr := .add (.mul (.const 2) u) (.const 1)
  rcases hAOv (.add t (.const 2)) with ⟨r₂, B, hB, hBerr⟩
  let R₂ : PolyExpr := r₂.comp (PolyExpr.pairLen r)
  have hgood_bound : ∀ z : Word,
      4 * (Finset.univ.filter (fun ρ : Fin (2 ^ R₂.eval z.length) =>
        ∃ j : Fin (2 * u.eval (fstWord z).length + 1),
          let wj := pairWord (fstWord z)
            (sliceChunk (unaryWord j.val) (unaryWord (r.eval (fstWord z).length)) (sndWord z))
          B (pairWord wj ((wordOfFin (R₂.eval z.length) ρ).take (r₂.eval wj.length))) ≠ A wj)).card ≤
      2 ^ R₂.eval z.length := by
    intro z
    let x := fstWord z
    have hsub : (Finset.univ.filter (fun ρ : Fin (2 ^ R₂.eval z.length) =>
        ∃ j : Fin (2 * u.eval x.length + 1),
          let wj := pairWord x (sliceChunk (unaryWord j.val) (unaryWord (r.eval x.length)) (sndWord z))
          B (pairWord wj ((wordOfFin (R₂.eval z.length) ρ).take (r₂.eval wj.length))) ≠ A wj)).card ≤
      ∑ j : Fin (2 * u.eval x.length + 1),
        (Finset.univ.filter (fun ρ : Fin (2 ^ R₂.eval z.length) =>
          let wj := pairWord x (sliceChunk (unaryWord j.val) (unaryWord (r.eval x.length)) (sndWord z))
          B (pairWord wj ((wordOfFin (R₂.eval z.length) ρ).take (r₂.eval wj.length))) ≠ A wj)).card := by
      refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
      intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hρ ⊢
      exact hρ
    have hterm : ∀ j : Fin (2 * u.eval x.length + 1),
        2 ^ (t.eval x.length + 2) *
          (Finset.univ.filter (fun ρ : Fin (2 ^ R₂.eval z.length) =>
            let wj := pairWord x (sliceChunk (unaryWord j.val) (unaryWord (r.eval x.length)) (sndWord z))
            B (pairWord wj ((wordOfFin (R₂.eval z.length) ρ).take (r₂.eval wj.length))) ≠ A wj)).card ≤
        2 ^ R₂.eval z.length := by
      intro j
      let wj := pairWord x (sliceChunk (unaryWord j.val) (unaryWord (r.eval x.length)) (sndWord z))
      have hwj_le : wj.length ≤ (PolyExpr.pairLen r).eval z.length := by
        simp only [wj, pairWord_length, sliceChunk_eq, unaryWord_length, PolyExpr.eval_pairLen]
        have hxle : x.length ≤ z.length := fstWord_length_le z
        have htake_le : ((sndWord z).drop (j.val * r.eval x.length) |>.take (r.eval x.length)).length ≤
            r.eval x.length := List.length_take_le _ _
        have hrle : r.eval x.length ≤ r.eval z.length := r.eval_mono hxle
        omega
      have hr2_le : r₂.eval wj.length ≤ R₂.eval z.length := by
        simpa [R₂, PolyExpr.eval_comp] using r₂.eval_mono hwj_le
      have hQ : r₂.eval wj.length + (R₂.eval z.length - r₂.eval wj.length) = R₂.eval z.length :=
        Nat.add_sub_of_le hr2_le
      let e := (joinFinEquiv (r₂.eval wj.length) (R₂.eval z.length - r₂.eval wj.length)).trans
        (finCongr (congrArg (2 ^ ·) hQ))
      have hword : ∀ p, wordOfFin (R₂.eval z.length) (e p) =
          wordOfFin (r₂.eval wj.length) p.1 ++ wordOfFin (R₂.eval z.length - r₂.eval wj.length) p.2 := by
        intro ⟨a, b⟩
        simp only [e, Equiv.trans_apply, joinFinEquiv, Equiv.coe_fn_mk]
        rw [wordOfFin_finCongr hQ, wordOfFin_joinFin]
      have hcard_eq : (Finset.univ.filter (fun ρ : Fin (2 ^ R₂.eval z.length) =>
          B (pairWord wj ((wordOfFin (R₂.eval z.length) ρ).take (r₂.eval wj.length))) ≠ A wj)).card =
        errCount B r₂ A wj * 2 ^ (R₂.eval z.length - r₂.eval wj.length) := by
        unfold errCount
        have hbij : (Finset.univ.filter (fun ρ : Fin (2 ^ R₂.eval z.length) =>
            B (pairWord wj ((wordOfFin (R₂.eval z.length) ρ).take (r₂.eval wj.length))) ≠ A wj)).card =
          (Finset.univ.filter (fun p : Fin (2 ^ r₂.eval wj.length) ×
              Fin (2 ^ (R₂.eval z.length - r₂.eval wj.length)) =>
            B (pairWord wj (wordOfFin (r₂.eval wj.length) p.1)) ≠ A wj)).card := by
          refine Finset.card_bij (fun ρ _ => e.symm ρ) ?_ ?_ ?_
          · intro ρ hρ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
            have hew : wordOfFin (R₂.eval z.length) ρ =
                wordOfFin (r₂.eval wj.length) (e.symm ρ).1 ++
                  wordOfFin (R₂.eval z.length - r₂.eval wj.length) (e.symm ρ).2 := by
              simpa using hword (e.symm ρ)
            simpa [hew, List.take_left' (wordOfFin_length _ _)] using hρ
          · intro _ _ _ _ h; exact e.symm.injective h
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply p⟩
            simpa [hword p, List.take_left' (wordOfFin_length _ _)] using hp
        rw [hbij, Finset.card_filter, Fintype.sum_prod_type, Finset.card_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => by
          by_cases hu : B (pairWord wj (wordOfFin (r₂.eval wj.length) u)) ≠ A wj <;> simp [hu]
      have hx_le_wj : x.length ≤ wj.length := by simp [wj, pairWord_length]; omega
      have htle : t.eval x.length + 2 ≤ (PolyExpr.add t (.const 2)).eval wj.length := by
        simp only [PolyExpr.eval]; exact Nat.add_le_add_right (t.eval_mono hx_le_wj) 2
      have hB1 := le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 1 ≤ 2) htle))
        (hBerr wj)
      rw [hcard_eq]
      have hpow : 2 ^ R₂.eval z.length =
          2 ^ r₂.eval wj.length * 2 ^ (R₂.eval z.length - r₂.eval wj.length) := by
        rw [← Nat.pow_add, hQ]
      rw [hpow, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hB1
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2 * u.eval x.length + 1))))
      fun j _ => hterm j
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have htle2 : 2 * u.eval x.length + 1 ≤ 2 ^ t.eval x.length := by
      have ht_eq : t.eval x.length = 2 * u.eval x.length + 1 := by simp [t, PolyExpr.eval]
      rw [ht_eq]
      exact le_of_lt Nat.lt_two_pow_self
    have hcomb : 2 ^ t.eval x.length * (4 * (Finset.univ.filter (fun ρ : Fin (2 ^ R₂.eval z.length) =>
        ∃ j : Fin (2 * u.eval x.length + 1),
          let wj := pairWord x (sliceChunk (unaryWord j.val) (unaryWord (r.eval x.length)) (sndWord z))
          B (pairWord wj ((wordOfFin (R₂.eval z.length) ρ).take (r₂.eval wj.length))) ≠ A wj)).card) ≤
        2 ^ t.eval x.length * 2 ^ R₂.eval z.length := by
      calc
        _ = 2 ^ (t.eval x.length + 2) * _ := by rw [Nat.pow_add]; ring
        _ ≤ 2 ^ (t.eval x.length + 2) * ∑ j, _ := Nat.mul_le_mul_left _ hsub
        _ ≤ (2 * u.eval x.length + 1) * 2 ^ R₂.eval z.length := hsum
        _ ≤ 2 ^ t.eval x.length * 2 ^ R₂.eval z.length := Nat.mul_le_mul_right _ htle2
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.two_pow_pos _)
  rw [inBP_iff_errCount]
  by_cases hT : ∃ wT : Word, B wT = true
  · by_cases hF : ∃ wF : Word, B wF = false
    · rcases hT with ⟨wT, hwT⟩
      rcases hF with ⟨wF, hwF⟩
      -- Balanced padding inside `oddMajLang B' t u`:
      let selArg : Word → Word := fun p =>
        let x' := fstWord p
        let chunk := sndWord p
        let idx := leadingTrues chunk
        let z := fstWord x'
        let ρ := sndWord x'
        let x := fstWord z
        let C := sndWord z
        let t0U := unaryWord (t.eval x.length)
        let midU := unaryWord (u.eval x.length + u.eval x'.length + 1)
        if !unaryLeW t0U idx then
          let wj := pairWord x (sliceChunk idx (unaryWord (r.eval x.length)) C)
          pairWord wj (takeUnaryW (unaryWord (r₂.eval wj.length)) ρ)
        else if !unaryLeW midU idx then wT else wF
      have hselArg : CorePolyTimeFn selArg := by
        have hx' := core_fst
        have hidx := core_leadingTrues core_snd
        have hz := core_fst_of hx'
        have hρ := core_snd_of hx'
        have hx := core_fst_of hz
        have hC := core_snd_of hz
        have ht0 := core_comp (core_polyExpr_unary t) hx
        have hmid := core_append (core_append (core_comp (core_polyExpr_unary u) hx)
          (core_comp (core_polyExpr_unary u) hx')) (core_const [true])
        have hmid' : CorePolyTimeFn (fun p =>
            unaryWord (u.eval (fstWord (fstWord (fstWord p))).length +
              u.eval (fstWord p).length + 1)) :=
          hmid.of_eq fun p => by
            simp only [unaryWord, List.replicate_add, List.replicate_one]
        have hwj := core_pair hx (core_sliceChunk hidx (core_comp (core_polyExpr_unary r) hx) hC)
        have hreal := core_pair hwj (core_takeUnaryW (core_comp (core_polyExpr_unary r₂) hwj) hρ)
        exact core_iteBool (core_notBool (core_unaryLeW ht0 hidx)) hreal
          (core_iteBool (core_notBool (core_unaryLeW hmid' hidx)) (core_const wT) (core_const wF))
      let B' : Lang := fun p => B (selArg p)
      have hB' : C B' := hP hB hselArg
      have hMajB' : C (oddMajLang B' t u) := hMaj t u hB'
      let wrap : Word → Word := fun x' => pairWord x' (indexChunkTable (t.eval x'.length))
      have hwrap : CorePolyTimeFn wrap := core_pair core_id (core_indexChunkTable t)
      refine ⟨R₂, fun x' => oddMajLang B' t u (wrap x'), hP hMajB' hwrap, fun z => ?_⟩
      let x := fstWord z
      have hsub : errCount (fun x' => oddMajLang B' t u (wrap x')) R₂ (oddMajLang A r u) z ≤
          (Finset.univ.filter (fun ρ : Fin (2 ^ R₂.eval z.length) =>
            ∃ j : Fin (2 * u.eval x.length + 1),
              let wj := pairWord x (sliceChunk (unaryWord j.val) (unaryWord (r.eval x.length)) (sndWord z))
              B (pairWord wj ((wordOfFin (R₂.eval z.length) ρ).take (r₂.eval wj.length))) ≠ A wj)).card := by
        unfold errCount
        refine Finset.card_le_card fun ρ hρ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
        by_contra hno
        apply hρ
        have hagree : ∀ j : Fin (2 * u.eval x.length + 1),
            let wj := pairWord x (sliceChunk (unaryWord j.val) (unaryWord (r.eval x.length)) (sndWord z))
            B (pairWord wj ((wordOfFin (R₂.eval z.length) ρ).take (r₂.eval wj.length))) = A wj := by
          intro j; by_contra hne; exact hno ⟨j, hne⟩
        let x' := pairWord z (wordOfFin (R₂.eval z.length) ρ)
        have hule : u.eval x.length ≤ u.eval x'.length := by
          refine u.eval_mono (le_trans (fstWord_length_le z) ?_)
          simp [x', pairWord_length]; omega
        have ht_eq : t.eval x'.length = 2 * u.eval x'.length + 1 := by simp [t, PolyExpr.eval]
        have hbit : ∀ j : Fin (2 * u.eval x'.length + 1),
            B' (pairWord x' (sliceChunk (unaryWord j.val) (unaryWord (t.eval x'.length))
              (indexChunkTable (t.eval x'.length)))) =
            if h1 : j.val < 2 * u.eval x.length + 1 then
              A (pairWord x (sliceChunk (unaryWord j.val) (unaryWord (r.eval x.length)) (sndWord z)))
            else if j.val < u.eval x.length + u.eval x'.length + 1 then true else false := by
          intro j
          have hjlt : j.val < t.eval x'.length := by rw [ht_eq]; exact j.isLt
          have hsc := sliceChunk_indexChunkTable (t.eval x'.length) ⟨j.val, hjlt⟩
          have hlt := leadingTrues_unaryPrefix hjlt
          dsimp only [B', selArg, x']
          rw [fstWord_pairWord, sndWord_pairWord, hsc, hlt, fstWord_pairWord, sndWord_pairWord]
          have hxeq : fstWord z = x := rfl
          rw [hxeq]
          simp only [unaryLeW_eq, unaryWord_length, t, PolyExpr.eval]
          by_cases h1 : j.val < 2 * u.eval x.length + 1
          · have hnot : ¬(2 * u.eval x.length + 1 ≤ j.val) := by omega
            simp only [h1, hnot, ↓reduceIte, decide_false, Bool.not_false, takeUnaryW_eq,
              unaryWord_length]
            exact hagree ⟨j.val, h1⟩
          · have hge : 2 * u.eval x.length + 1 ≤ j.val := by omega
            simp only [h1, hge, ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
            by_cases h2 : j.val < u.eval x.length + u.eval x'.length + 1
            · have hnot2 : ¬(u.eval x.length + u.eval x'.length + 1 ≤ j.val) := by omega
              dsimp only [x'] at h2 hnot2 ⊢
              simp only [h2, hnot2, ↓reduceDIte, ↓reduceIte, decide_false, Bool.not_false, hwT]
            · have hge2 : u.eval x.length + u.eval x'.length + 1 ≤ j.val := by omega
              dsimp only [x'] at h2 hge2 ⊢
              simp only [h2, hge2, ↓reduceDIte, ↓reduceIte, decide_true, Bool.not_true,
                Bool.false_eq_true, hwF]
        have hcard_pad :
            (Finset.univ.filter (fun j : Fin (2 * u.eval x'.length + 1) =>
              B' (pairWord x' (sliceChunk (unaryWord j.val) (unaryWord (t.eval x'.length))
                (indexChunkTable (t.eval x'.length)))) = true)).card =
            (Finset.univ.filter (fun j : Fin (2 * u.eval x.length + 1) =>
              A (pairWord x (sliceChunk (unaryWord j.val) (unaryWord (r.eval x.length)) (sndWord z))) =
                true)).card + (u.eval x'.length - u.eval x.length) := by
          rw [Finset.card_filter, Finset.card_filter]
          simp_rw [hbit]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin (2 * u.eval x'.length + 1) => j.val < 2 * u.eval x.length + 1)]
          congr 1
          · refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
            · intro j _
              exact ⟨⟨j.val, by have := j.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
            · intro j hj
              have hlt : j.val < 2 * u.eval x.length + 1 := (Finset.mem_filter.mp hj).2
              simp [hlt]
          · have hcard_ico : (Finset.univ.filter (fun j : Fin (2 * u.eval x'.length + 1) =>
                2 * u.eval x.length + 1 ≤ j.val ∧ j.val < u.eval x.length + u.eval x'.length + 1)).card =
                u.eval x'.length - u.eval x.length := by
              refine Finset.card_bij (fun j hj => (⟨j.val - (2 * u.eval x.length + 1), by
                  have h := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (u.eval x'.length - u.eval x.length)))
                (fun _ _ => Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
              · intro a ha b hb heq
                have ha' := (Finset.mem_filter.mp ha).2
                have hb' := (Finset.mem_filter.mp hb).2
                have hv := Fin.mk.inj heq
                exact Fin.ext (by omega)
              · intro k _
                refine ⟨⟨2 * u.eval x.length + 1 + k.val, by have := k.isLt; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    have := k.isLt; dsimp only; omega⟩, ?_⟩
                ext; dsimp only; omega
            rw [← hcard_ico, Finset.card_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> first | rfl | omega | contradiction
        change oddMajLang B' t u (pairWord x' (indexChunkTable (t.eval x'.length))) = oddMajLang A r u z
        unfold oddMajLang
        dsimp only
        rw [fstWord_pairWord, sndWord_pairWord, hcard_pad]
        let c := (Finset.univ.filter (fun j : Fin (2 * u.eval x.length + 1) =>
          A (pairWord x (sliceChunk (unaryWord j.val) (unaryWord (r.eval x.length)) (sndWord z))) =
            true)).card
        change decide (u.eval x'.length < c + (u.eval x'.length - u.eval x.length)) =
          decide (u.eval x.length < c)
        by_cases hgt : u.eval x.length < c
        · have hgt' : u.eval x'.length < c + (u.eval x'.length - u.eval x.length) := by omega
          simp [hgt, hgt']
        · have hle' : ¬(u.eval x'.length < c + (u.eval x'.length - u.eval x.length)) := by omega
          simp [hgt, hle']
      exact le_trans (Nat.mul_le_mul_left 4 hsub) (hgood_bound z)
    · -- `B` is identically `true`.
      have hBtrue : ∀ w : Word, B w = true := by
        intro w; cases h : B w with | true => rfl | false => exact (hF ⟨w, h⟩).elim
      refine ⟨R₂, fun _ => B [], hP hB (core_const []), fun z => ?_⟩
      have hsub : errCount (fun _ => B []) R₂ (oddMajLang A r u) z ≤
          (Finset.univ.filter (fun ρ : Fin (2 ^ R₂.eval z.length) =>
            ∃ j : Fin (2 * u.eval (fstWord z).length + 1),
              let wj := pairWord (fstWord z)
                (sliceChunk (unaryWord j.val) (unaryWord (r.eval (fstWord z).length)) (sndWord z))
              B (pairWord wj ((wordOfFin (R₂.eval z.length) ρ).take (r₂.eval wj.length))) ≠ A wj)).card := by
        unfold errCount
        refine Finset.card_le_card fun ρ hρ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
        by_contra hno
        apply hρ
        have hall : ∀ j : Fin (2 * u.eval (fstWord z).length + 1),
            A (pairWord (fstWord z) (sliceChunk (unaryWord j.val) (unaryWord (r.eval (fstWord z).length))
              (sndWord z))) = true := by
          intro j
          let wj := pairWord (fstWord z)
            (sliceChunk (unaryWord j.val) (unaryWord (r.eval (fstWord z).length)) (sndWord z))
          have h1 : B (pairWord wj ((wordOfFin (R₂.eval z.length) ρ).take (r₂.eval wj.length))) = A wj := by
            by_contra hne; exact hno ⟨j, hne⟩
          rw [← h1, hBtrue]
        rw [hBtrue]
        unfold oddMajLang
        simp only [hall, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
        have hlt : u.eval (fstWord z).length < 2 * u.eval (fstWord z).length + 1 := by omega
        simp [hlt]
      exact le_trans (Nat.mul_le_mul_left 4 hsub) (hgood_bound z)
  · -- `B` is identically `false`.
    have hBfalse : ∀ w : Word, B w = false := by
      intro w; cases h : B w with | false => rfl | true => exact (hT ⟨w, h⟩).elim
    refine ⟨R₂, fun _ => B [], hP hB (core_const []), fun z => ?_⟩
    have hsub : errCount (fun _ => B []) R₂ (oddMajLang A r u) z ≤
        (Finset.univ.filter (fun ρ : Fin (2 ^ R₂.eval z.length) =>
          ∃ j : Fin (2 * u.eval (fstWord z).length + 1),
            let wj := pairWord (fstWord z)
              (sliceChunk (unaryWord j.val) (unaryWord (r.eval (fstWord z).length)) (sndWord z))
            B (pairWord wj ((wordOfFin (R₂.eval z.length) ρ).take (r₂.eval wj.length))) ≠ A wj)).card := by
      unfold errCount
      refine Finset.card_le_card fun ρ hρ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      by_contra hno
      apply hρ
      have hall : ∀ j : Fin (2 * u.eval (fstWord z).length + 1),
          A (pairWord (fstWord z) (sliceChunk (unaryWord j.val) (unaryWord (r.eval (fstWord z).length))
            (sndWord z))) = false := by
        intro j
        let wj := pairWord (fstWord z)
          (sliceChunk (unaryWord j.val) (unaryWord (r.eval (fstWord z).length)) (sndWord z))
        have h1 : B (pairWord wj ((wordOfFin (R₂.eval z.length) ρ).take (r₂.eval wj.length))) = A wj := by
          by_contra hne; exact hno ⟨j, hne⟩
        rw [← h1, hBfalse]
      rw [hBfalse]
      unfold oddMajLang
      simp [hall]
    exact le_trans (Nat.mul_le_mul_left 4 hsub) (hgood_bound z)

/-- **Idempotence `BP·(BP·C) = BP·C` (`bp_idempotent_of_majority_closed`):**
Any class `C` closed under polynomial-time pullbacks and odd majority satisfies `BP·BP·C = BP·C`. -/
theorem bp_idempotent_of_majority_closed {C : CompClass}
    (hP : ClosedUnderPolyPullback C) (hMaj : ClosedUnderPolyOddMaj C) (L : Lang) :
    InBP (InBP C) L ↔ InBP C L := by
  constructor
  · intro h
    have h1 : OverwhelmingOp (InBP C) L :=
      (bp_amplification (bp_closedUnderPolyOddMaj hP hMaj) L).mp h
    have h2 : OverwhelmingOp (OverwhelmingOp C) L :=
      overwhelming_mono (fun _ hA => (bp_amplification hMaj _).mp hA) h1
    exact overwhelming_subset_bp (overwhelming_idempotent hP h2)
  · intro h
    exact overwhelming_subset_bp (class_subset_overwhelming (bp_pullback hP) h)

/-- One-sided error amplification for `R·C=P`: `InR InCeqP L ↔ OverwhelmingR InCeqP L`
via `q`-fold polynomial disjunction `∏_{i < q} f(x, ρ_i) = 0`. -/
theorem r_ceqP_amplification (L : Lang) : InR InCeqP L ↔ OverwhelmingR InCeqP L := by
  constructor
  · rintro ⟨r, A, hA, hspec⟩ q
    let R : PolyExpr := .mul q r
    let A' : Lang := fun z =>
      decide (∃ j : Fin (q.eval (fstWord z).length),
        A (pairWord (fstWord z)
          (sliceChunk (unaryWord j.val) (unaryWord (r.eval (fstWord z).length)) (sndWord z))) = true)
    have hA' : InCeqP A' := by
      let inner : Lang := fun p =>
        let z := fstWord p
        let idx := sndWord p
        if unaryLeW (unaryWord (q.eval (fstWord z).length)) idx then false
        else A (pairWord (fstWord z)
          (sliceChunk idx (unaryWord (r.eval (fstWord z).length)) (sndWord z)))
      have hinner : InCeqP inner := by
        rcases hA with ⟨g, hg, hgs⟩
        let tr : Word → Word := fun p =>
          pairWord (fstWord (fstWord p))
            (sliceChunk (sndWord p) (unaryWord (r.eval (fstWord (fstWord p)).length)) (sndWord (fstWord p)))
        have htr : CorePolyTimeFn tr :=
          core_pair (core_fst_of core_fst)
            (core_sliceChunk core_snd (core_comp (core_polyExpr_unary r) (core_fst_of core_fst))
              (core_snd_of core_fst))
        let pGe : Lang := fun p => unaryLeW (unaryWord (q.eval (fstWord (fstWord p)).length)) (sndWord p)
        have hpGe : InP pGe :=
          core_unaryLeW (core_comp (core_polyExpr_unary q) (core_fst_of core_fst)) core_snd
        let g' : Word → Int := fun p =>
          (if pGe p = true then 1 else 0) + (if (!pGe p) = true then g (tr p) else 0)
        have hg' : InGapP g' :=
          gapP_add (gapP_mul_inP (gapP_const 1) hpGe)
            (gapP_mul_inP (gapP_pullback hg htr) (inP_compl hpGe))
        refine ⟨g', hg', fun p => ?_⟩
        rcases Bool.eq_false_or_eq_true (pGe p) with hgt | hgf
        · have hgt' : unaryLeW (unaryWord (q.eval (fstWord (fstWord p)).length)) (sndWord p) = true := hgt
          change (if unaryLeW (unaryWord (q.eval (fstWord (fstWord p)).length)) (sndWord p) = true
              then false else A (tr p)) = true ↔
            ((if pGe p = true then (1 : Int) else 0) + (if (!pGe p) = true then g (tr p) else 0)) = 0
          rw [hgt, hgt']
          simp
        · have hgf' : unaryLeW (unaryWord (q.eval (fstWord (fstWord p)).length)) (sndWord p) = false := hgf
          change (if unaryLeW (unaryWord (q.eval (fstWord (fstWord p)).length)) (sndWord p) = true
              then false else A (tr p)) = true ↔
            ((if pGe p = true then (1 : Int) else 0) + (if (!pGe p) = true then g (tr p) else 0)) = 0
          rw [hgf, hgf']
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, zero_add]
          exact hgs _
      rcases ceqP_poly_or hinner q with ⟨G, hG, hGs⟩
      refine ⟨G, hG, fun z => ?_⟩
      rw [← hGs z]
      have hqle : q.eval (fstWord z).length ≤ q.eval z.length := q.eval_mono (fstWord_length_le z)
      simp only [A', decide_eq_true_eq]
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hqle⟩, ?_⟩
        have hnot : ¬(q.eval (fstWord z).length ≤ j.val) := Nat.not_le.mpr j.isLt
        simpa [inner, fstWord_pairWord, sndWord_pairWord, unaryLeW_eq, unaryWord_length, hnot] using hj
      · rintro ⟨j, hj⟩
        by_cases hlt : j.val < q.eval (fstWord z).length
        · have hnot : ¬(q.eval (fstWord z).length ≤ j.val) := Nat.not_le.mpr hlt
          exact ⟨⟨j.val, hlt⟩, by
            simpa [inner, fstWord_pairWord, sndWord_pairWord, unaryLeW_eq, unaryWord_length, hnot] using hj⟩
        · have hge : q.eval (fstWord z).length ≤ j.val := Nat.le_of_not_lt hlt
          simp [inner, fstWord_pairWord, sndWord_pairWord, unaryLeW_eq, unaryWord_length, hge] at hj
    refine ⟨R, A', hA', fun x => ?_⟩
    let e := tupleFinEquiv (q.eval x.length) (r.eval x.length)
    have hA'_iff : ∀ W : Fin (2 ^ R.eval x.length),
        A' (pairWord x (wordOfFin (R.eval x.length) W)) = true ↔
        ∃ j : Fin (q.eval x.length),
          A (pairWord x (wordOfFin (r.eval x.length) (e.symm W j))) = true := by
      intro W
      have hgen : ∀ z : Word, fstWord z = x → sndWord z = wordOfFin (R.eval x.length) W →
          (A' z = true ↔ ∃ j : Fin (q.eval x.length),
            A (pairWord x (wordOfFin (r.eval x.length) (e.symm W j))) = true) := by
        intro z hfz hsz
        dsimp only [A']
        rw [decide_eq_true_eq, hsz]
        constructor
        · rintro ⟨j, hj⟩
          have hjlt : j.val < q.eval x.length := by simpa [hfz] using j.isLt
          refine ⟨⟨j.val, hjlt⟩, ?_⟩
          have hj' : A (pairWord x (sliceChunk (unaryWord j.val) (unaryWord (r.eval x.length))
              (wordOfFin (R.eval x.length) W))) = true := by simpa [hfz] using hj
          have hinv : e (e.symm W) = W := e.apply_symm_apply W
          have hsc : sliceChunk (unaryWord j.val) (unaryWord (r.eval x.length))
              (wordOfFin (R.eval x.length) W) = wordOfFin (r.eval x.length) (e.symm W ⟨j.val, hjlt⟩) := by
            have h := sliceChunk_tupleFinEquiv (q.eval x.length) (r.eval x.length) (e.symm W) ⟨j.val, hjlt⟩
            change sliceChunk (unaryWord j.val) (unaryWord (r.eval x.length))
              (wordOfFin (q.eval x.length * r.eval x.length) W) = _
            rw [← h]; congr 2; exact hinv.symm
          rwa [hsc] at hj'
        · rintro ⟨j, hj⟩
          refine ⟨⟨j.val, by rw [hfz]; exact j.isLt⟩, ?_⟩
          have hinv : e (e.symm W) = W := e.apply_symm_apply W
          have hsc : sliceChunk (unaryWord j.val) (unaryWord (r.eval x.length))
              (wordOfFin (R.eval x.length) W) = wordOfFin (r.eval x.length) (e.symm W j) := by
            have h := sliceChunk_tupleFinEquiv (q.eval x.length) (r.eval x.length) (e.symm W) j
            change sliceChunk (unaryWord j.val) (unaryWord (r.eval x.length))
              (wordOfFin (q.eval x.length * r.eval x.length) W) = _
            rw [← h]; congr 2; exact hinv.symm
          simpa [hfz, hsc] using hj
      exact hgen (pairWord x (wordOfFin (R.eval x.length) W)) (fstWord_pairWord _ _) (sndWord_pairWord _ _)
    constructor
    · intro hLx
      have hbad1 : 4 * (Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
          A (pairWord x (wordOfFin (r.eval x.length) ρ)) = false)).card ≤ 2 ^ r.eval x.length := by
        have hacc := (hspec x).1 hLx
        have hpart : acceptCount A r x +
            (Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
              A (pairWord x (wordOfFin (r.eval x.length) ρ)) = false)).card =
            2 ^ r.eval x.length := by
          unfold acceptCount
          rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
          have h1 : ∀ ρ : Fin (2 ^ r.eval x.length),
              (if A (pairWord x (wordOfFin (r.eval x.length) ρ)) = true then 1 else 0) +
              (if A (pairWord x (wordOfFin (r.eval x.length) ρ)) = false then 1 else 0) = 1 := by
            intro ρ; cases A _ <;> rfl
          simp_rw [h1]; simp
        omega
      have herr_eq : errCount A' R L x =
          ((Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
            A (pairWord x (wordOfFin (r.eval x.length) ρ)) = false)).card) ^ q.eval x.length := by
        unfold errCount
        have hbij : (Finset.univ.filter (fun W : Fin (2 ^ R.eval x.length) =>
            A' (pairWord x (wordOfFin (R.eval x.length) W)) ≠ L x)).card =
          (Finset.univ.filter (fun tup : Fin (q.eval x.length) → Fin (2 ^ r.eval x.length) =>
            ∀ j : Fin (q.eval x.length),
              A (pairWord x (wordOfFin (r.eval x.length) (tup j))) = false)).card := by
          refine Finset.card_bij (fun W _ => e.symm W) ?_ ?_ ?_
          · intro W hW
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hLx] at hW ⊢
            intro j
            cases hAj : A (pairWord x (wordOfFin (r.eval x.length) (e.symm W j))) with
            | false => rfl
            | true => exact (hW ((hA'_iff W).mpr ⟨j, hAj⟩)).elim
          · intro _ _ _ _ h; exact e.symm.injective h
          · intro tup htup
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htup
            refine ⟨e tup, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply tup⟩
            rw [hLx]
            intro htr
            rcases (hA'_iff (e tup)).mp htr with ⟨j, hj⟩
            rw [e.symm_apply_apply tup, htup j] at hj
            cases hj
        rw [hbij, Finset.card_filter]
        have hprod : (∑ tup : Fin (q.eval x.length) → Fin (2 ^ r.eval x.length),
            if ∀ j, A (pairWord x (wordOfFin (r.eval x.length) (tup j))) = false then 1 else 0) =
          ∏ _j : Fin (q.eval x.length),
            ∑ ρ : Fin (2 ^ r.eval x.length),
              if A (pairWord x (wordOfFin (r.eval x.length) ρ)) = false then 1 else 0 := by
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun tup _ => ?_
          by_cases hall : ∀ j, A (pairWord x (wordOfFin (r.eval x.length) (tup j))) = false
          · rw [ite_eq_left_iff.mpr (fun h => (h hall).elim)]
            symm; exact Finset.prod_eq_one fun j _ => ite_eq_left_iff.mpr (fun h => (h (hall j)).elim)
          · rw [ite_eq_right_iff.mpr (fun h => (hall h).elim)]
            rcases Classical.not_forall.mp hall with ⟨j₀, hj₀⟩
            symm; exact Finset.prod_eq_zero (Finset.mem_univ j₀)
              (ite_eq_right_iff.mpr (fun h => (hj₀ h).elim))
        rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.card_filter]
      rw [herr_eq]
      have h24 : 2 * (Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
          A (pairWord x (wordOfFin (r.eval x.length) ρ)) = false)).card ≤ 2 ^ r.eval x.length := by
        omega
      calc
        2 ^ q.eval x.length * _ = (2 * _) ^ q.eval x.length := (Nat.mul_pow _ _ _).symm
        _ ≤ (2 ^ r.eval x.length) ^ q.eval x.length := Nat.pow_le_pow_left h24 _
        _ = 2 ^ R.eval x.length := by rw [← Nat.pow_mul, Nat.mul_comm]; rfl
    · intro hLx W
      by_contra hne
      have ht : A' (pairWord x (wordOfFin (R.eval x.length) W)) = true := by
        cases hA'v : A' (pairWord x (wordOfFin (R.eval x.length) W)) <;> simp [hA'v] at hne ⊢
      rcases (hA'_iff W).mp ht with ⟨j, hj⟩
      rw [(hspec x).2 hLx (e.symm W j)] at hj
      cases hj
  · intro hOv
    rcases hOv (.const 2) with ⟨r, A, hA, hs⟩
    refine ⟨r, A, hA, fun x => ⟨fun hLx => ?_, (hs x).2⟩⟩
    have herr := (hs x).1 hLx
    simp only [PolyExpr.eval] at herr
    have hpart := agreeCount_add_errCount A r L x
    have hag : agreeCount A r L x = acceptCount A r x := by
      unfold agreeCount acceptCount; simp [hLx]
    omega

/-- **Unified `BP`-Exists Commutation (`bp_exists_in_bp_of_isolation`):**
If `C` is closed under pullbacks and odd majority and absorbs `∃·C ⊆ BP·C`, then
`∃·BP·C ⊆ BP·C`. -/
theorem bp_exists_in_bp_of_isolation {C : CompClass}
    (hP : ClosedUnderPolyPullback C) (hMaj : ClosedUnderPolyOddMaj C)
    (hIso : ∀ L : Lang, ExistsOp C L → InBP C L) {L : Lang} (hL : ExistsOp (InBP C) L) :
    InBP C L := by
  have h1 : ExistsOp (OverwhelmingOp C) L := by
    rcases hL with ⟨m, L', hL', hs⟩
    exact ⟨m, L', (bp_amplification hMaj L').mp hL', hs⟩
  have h2 : OverwhelmingOp (ExistsOp C) L := overwhelming_exists_swap hP h1
  have h3 : InBP (InBP C) L := bp_mono hIso (overwhelming_subset_bp h2)
  exact (bp_idempotent_of_majority_closed hP hMaj L).mp h3

/-- **Unified `BP`-Forall Commutation (`bp_forall_in_bp_of_isolation`):**
If `C` is closed under pullbacks, odd majority, and complement, and absorbs `∃·C ⊆ BP·C`,
then `∀·BP·C ⊆ BP·C`. -/
theorem bp_forall_in_bp_of_isolation {C : CompClass}
    (hP : ClosedUnderPolyPullback C) (hMaj : ClosedUnderPolyOddMaj C)
    (hCompl : ∀ L : Lang, C L → C (fun x => !L x))
    (hIso : ∀ L : Lang, ExistsOp C L → InBP C L) {L : Lang} (hL : ForallOp (InBP C) L) :
    InBP C L := by
  have hBPCompl : ∀ M : Lang, InBP C M → InBP C (fun x => !M x) := fun M hM => by
    have h1 : InBP (ComplOp C) (fun x => !M x) := (bp_compl C (fun x => !M x)).mpr (by
      simpa [ComplOp] using hM)
    exact bp_mono (fun A hA => by simpa using hCompl _ hA) h1
  have h1 : ComplOp (ForallOp (InBP C)) (fun x => !L x) := by simpa [ComplOp] using hL
  have h2 : ExistsOp (ComplOp (InBP C)) (fun x => !L x) := (complOp_forallOp_iff _ _).mp h1
  have h3 : ExistsOp (InBP C) (fun x => !L x) := by
    rcases h2 with ⟨m, L', hL', hs⟩
    exact ⟨m, L', by simpa using hBPCompl _ hL', hs⟩
  have h4 : InBP C (fun x => !L x) := bp_exists_in_bp_of_isolation hP hMaj hIso h3
  simpa using hBPCompl _ h4

/-- **Unified `PH` Absorption (`ph_subset_bp_of_isolation`):**
Any class `C` containing `P` and closed under pullbacks, odd majority, complement, and
`∃·C ⊆ BP·C` absorbs the entire Polynomial-Time Hierarchy (`∀ k, Σ_k^P ∪ Π_k^P ⊆ BP·C`). -/
theorem ph_subset_bp_of_isolation {C : CompClass}
    (hBase : ∀ L : Lang, InP L → C L)
    (hP : ClosedUnderPolyPullback C) (hMaj : ClosedUnderPolyOddMaj C)
    (hCompl : ∀ L : Lang, C L → C (fun x => !L x))
    (hIso : ∀ L : Lang, ExistsOp C L → InBP C L) :
    ∀ k : Nat, (∀ L : Lang, InSigmaP k L → InBP C L) ∧ (∀ L : Lang, InPiP k L → InBP C L)
  | 0 =>
      ⟨fun _ h => overwhelming_subset_bp (class_subset_overwhelming hP (hBase _ h)),
       fun _ h => overwhelming_subset_bp (class_subset_overwhelming hP (hBase _ h))⟩
  | k + 1 => by
      rcases ph_subset_bp_of_isolation hBase hP hMaj hCompl hIso k with ⟨ihS, ihP⟩
      constructor
      · intro L ⟨m, L', hL', hs⟩
        exact bp_exists_in_bp_of_isolation hP hMaj hIso ⟨m, L', ihP L' hL', hs⟩
      · intro L ⟨m, L', hL', hs⟩
        exact bp_forall_in_bp_of_isolation hP hMaj hCompl hIso ⟨m, L', ihS L' hL', hs⟩

/-! ## Section 2: Pure-`Nat` Pairwise-Independent `GF(2)` Valiant–Vazirani Isolation -/

/-- `GF(2)` inner product of two binary words `⨁_i (a_i ∧ y_i)`. -/
def innerProdGF2 : Word → Word → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, y :: ys => xor (a && y) (innerProdGF2 as ys)

/-- Single affine `GF(2)` hash bit: `row.headD false ⊕ ⟨row.tail, y⟩`. -/
def affineBit (row y : Word) : Bool :=
  xor (row.headD false) (innerProdGF2 row.tail y)

/-- `k`-equation affine `GF(2)` zero test: `true` iff all `k` rows of width `m + 1` in `H`
evaluate to `false` on `y`. -/
def affineHashZero (m k : Nat) (H y : Word) : Bool :=
  decide (∀ j : Fin k, affineBit (sliceChunk (unaryWord j.val) (unaryWord (m + 1)) H) y = false)

/-- Dyadic Valiant–Vazirani scale schedule `0 ↦ 0` and `j + 1 ↦ j + 2` across `m + 1` indices. -/
def vvScale (idx : Nat) : Nat :=
  if idx = 0 then 0 else idx + 1

/-- Every dyadic scale index `idx < m + 1` uses at most `m + 1` hash equations. -/
theorem vvScale_le {m idx : Nat} (h : idx < m + 1) : vvScale idx ≤ m + 1 := by
  unfold vvScale; split_ifs <;> omega

private def ipStep (st : Word) : Word :=
  let remA := fstWord st
  let rest := sndWord st
  let remY := fstWord rest
  let acc := (sndWord rest).headD false
  if remA.isEmpty || remY.isEmpty then st
  else pairWord remA.tail (pairWord remY.tail [xor acc (remA.headD false && remY.headD false)])

private theorem repeat_ipStep : ∀ (n : Nat) (a y : Word) (acc : Bool),
    a.length ≤ n →
    sndWord (sndWord (Nat.repeat ipStep n (pairWord a (pairWord y [acc])))) =
      [xor acc (innerProdGF2 a y)]
  | 0, [], _, acc, _ => by simp [Nat.repeat, sndWord_pairWord, innerProdGF2]
  | 0, _ :: _, _, _, h => by simp at h
  | n + 1, [], y, acc, _ => by
      have hs : ipStep (pairWord [] (pairWord y [acc])) = pairWord [] (pairWord y [acc]) := by
        simp [ipStep, fstWord_pairWord]
      rw [repeat_succ_left_local, hs]
      exact repeat_ipStep n [] y acc (Nat.zero_le _)
  | n + 1, a :: as, [], acc, _ => by
      have hs : ipStep (pairWord (a :: as) (pairWord [] [acc])) =
          pairWord (a :: as) (pairWord [] [acc]) := by
        simp [ipStep, fstWord_pairWord, sndWord_pairWord]
      rw [repeat_succ_left_local, hs]
      have hfixed : ∀ k : Nat, Nat.repeat ipStep k (pairWord (a :: as) (pairWord [] [acc])) =
          pairWord (a :: as) (pairWord [] [acc]) := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => change ipStep _ = _; rw [ihk, hs]
      rw [hfixed n]; simp [sndWord_pairWord, innerProdGF2]
  | n + 1, a :: as, y :: ys, acc, h => by
      have hs : ipStep (pairWord (a :: as) (pairWord (y :: ys) [acc])) =
          pairWord as (pairWord ys [xor acc (a && y)]) := by
        simp [ipStep, fstWord_pairWord, sndWord_pairWord]
      rw [repeat_succ_left_local, hs, repeat_ipStep n as ys (xor acc (a && y)) (by simp at h; omega)]
      simp only [innerProdGF2, Bool.xor_assoc]

/-- Computing `[innerProdGF2 (f x) (g x)]` lies in `CorePolyTimeFn`. -/
theorem core_innerProdGF2 {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => [innerProdGF2 (f x) (g x)]) := by
  rcases exists_wordProg_of_corePolyTimeFn hf with ⟨Pf, hPf⟩
  rcases exists_wordProg_of_corePolyTimeFn hg with ⟨Pg, hPg⟩
  have hst := core_fst_of core_snd
  have hremA := core_fst_of hst
  have hrest := core_snd_of hst
  have hremY := core_fst_of hrest
  have hacc := core_headDefFalse (core_snd_of hrest)
  have hcond := core_orBool (core_isNil_of hremA) (core_isNil_of hremY)
  have hbit := core_xorBool hacc (core_andBool (core_headDefFalse hremA) (core_headDefFalse hremY))
  have hstep : CorePolyTimeFn (fun p => ipStep (fstWord (sndWord p))) :=
    (core_iteBool hcond hst
      (core_pair (core_tailW_of hremA) (core_pair (core_tailW_of hremY) hbit))).of_eq fun _ => rfl
  have hloop := @core_loopN_bounded f
    (fun u => pairWord (f u) (pairWord (g u) [false]))
    (fun st _ => ipStep st)
    hf (core_pair hf (core_pair hg (core_const [false]))) hstep
    (fun u st => ∃ ra ry : Word, ∃ acc : Bool,
      st = pairWord ra (pairWord ry [acc]) ∧ ra.length ≤ (f u).length ∧ ry.length ≤ (g u).length)
    (2 * Pf.coeff + 2 * Pg.coeff + 4) (max Pf.deg Pg.deg)
    (fun u => ⟨f u, g u, false, rfl, le_refl _, le_refl _⟩)
    (fun u st hinv => by
      rcases hinv with ⟨ra, ry, acc, rfl, hra, hry⟩
      have hfl : (f u).length ≤ Pf.coeff * (u.length + 1) ^ max Pf.deg Pg.deg :=
        le_trans (hPf ▸ Pf.length_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos u.length) (le_max_left _ _)))
      have hgl : (g u).length ≤ Pg.coeff * (u.length + 1) ^ max Pf.deg Pg.deg :=
        le_trans (hPg ▸ Pg.length_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos u.length) (le_max_right _ _)))
      have h1 : 1 ≤ (u.length + 1) ^ max Pf.deg Pg.deg := Nat.pow_pos (Nat.succ_pos u.length)
      have hbd : (pairWord ra (pairWord ry [acc])).length ≤
          (2 * Pf.coeff + 2 * Pg.coeff + 4) * (u.length + 1) ^ max Pf.deg Pg.deg := by
        rw [pairWord_length, pairWord_length, List.length_singleton]
        nlinarith
      refine ⟨hbd, ?_⟩
      cases ra with
      | nil => exact ⟨[], ry, acc, by simp [ipStep, fstWord_pairWord], hra, hry⟩
      | cons a as =>
          cases ry with
          | nil => exact ⟨a :: as, [], acc, by simp [ipStep, fstWord_pairWord, sndWord_pairWord], hra, hry⟩
          | cons y ys =>
              refine ⟨as, ys, xor acc (a && y),
                by simp [ipStep, fstWord_pairWord, sndWord_pairWord],
                by simp at hra; omega, by simp at hry; omega⟩)
  exact (core_snd_of (core_snd_of hloop)).of_eq fun x => by
    simpa using repeat_ipStep (f x).length (f x) (g x) false (le_refl _)

/-- Computing `[affineBit (rowFn x) (yFn x)]` lies in `CorePolyTimeFn`. -/
theorem core_affineBit {rowFn yFn : Word → Word}
    (hrow : CorePolyTimeFn rowFn) (hy : CorePolyTimeFn yFn) :
    CorePolyTimeFn (fun x => [affineBit (rowFn x) (yFn x)]) :=
  core_xorBool (core_headDefFalse hrow) (core_innerProdGF2 (core_tailW_of hrow) hy)

/-- Computing `[affineHashZero m (kFn x).length (HFn x) (yFn x)]` with polynomial bound `kMax`
lies in `CorePolyTimeFn`. -/
theorem core_affineHashZero (mExpr kMax : PolyExpr)
    {kFn HFn yFn : Word → Word}
    (hk : CorePolyTimeFn kFn) (hH : CorePolyTimeFn HFn) (hy : CorePolyTimeFn yFn)
    (hkLe : ∀ x : Word, (kFn x).length ≤ kMax.eval x.length) :
    CorePolyTimeFn (fun x => [affineHashZero (mExpr.eval x.length) (kFn x).length (HFn x) (yFn x)]) := by
  let check : Word → Word → Bool := fun x idx =>
    if unaryLeW (kFn x) idx then true
    else !affineBit (sliceChunk idx (true :: unaryWord (mExpr.eval x.length)) (HFn x)) (yFn x)
  have hcheck : CorePolyTimeFn (fun p => [check (fstWord p) (sndWord p)]) := by
    have hx := core_fst
    have hidx := core_snd
    have hm1 := core_consBit_of (core_comp (core_polyExpr_unary mExpr) hx) true
    have hrow := core_sliceChunk hidx hm1 (core_comp hH hx)
    exact (core_iteBool (core_unaryLeW (core_comp hk hx) hidx) (core_const [true])
      (core_notBool (core_affineBit hrow (core_comp hy hx)))).of_eq fun p => by
        dsimp only [check]; split_ifs <;> rfl
  exact (core_forall_fin_poly kMax hcheck).of_eq fun x => by
    congr 1
    simp only [affineHashZero]
    have hle := hkLe x
    have hm1 : true :: unaryWord (mExpr.eval x.length) = unaryWord (mExpr.eval x.length + 1) := by
      simp [unaryWord, List.replicate_succ]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [decide_eq_true_eq]
    constructor
    · intro hall j
      have hj := hall ⟨j.val, lt_of_lt_of_le j.isLt hle⟩
      have hnot : ¬((kFn x).length ≤ j.val) := Nat.not_le.mpr j.isLt
      simp only [check, unaryLeW_eq, unaryWord_length, hnot, decide_false, Bool.false_eq_true,
        ↓reduceIte, hm1, Bool.not_eq_true'] at hj
      exact hj
    · intro hall j
      by_cases hlt : j.val < (kFn x).length
      · have hnot : ¬((kFn x).length ≤ j.val) := Nat.not_le.mpr hlt
        simp only [check, unaryLeW_eq, unaryWord_length, hnot, decide_false, Bool.false_eq_true,
          ↓reduceIte, hm1, Bool.not_eq_true']
        exact hall ⟨j.val, hlt⟩
      · have hge : (kFn x).length ≤ j.val := Nat.le_of_not_lt hlt
        simp [check, unaryLeW_eq, unaryWord_length, hge]

/-- Linearity of `innerProdGF2` in its second argument. -/
theorem innerProdGF2_xor_right : ∀ a y₁ y₂ : Word, y₁.length = y₂.length →
    xor (innerProdGF2 a y₁) (innerProdGF2 a y₂) = innerProdGF2 a (List.zipWith xor y₁ y₂)
  | [], _, _, _ => by simp [innerProdGF2]
  | _ :: _, [], [], _ => by simp [innerProdGF2]
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | a :: as, y₁ :: ys₁, y₂ :: ys₂, h => by
      have ih := innerProdGF2_xor_right as ys₁ ys₂ (Nat.succ.inj h)
      simp only [innerProdGF2, List.zipWith_cons_cons, ← ih]
      cases a <;> cases y₁ <;> cases y₂ <;> cases innerProdGF2 as ys₁ <;> cases innerProdGF2 as ys₂ <;> rfl

/-- Toggles bit `i` of a binary word (preserving length). -/
def flipBit (i : Nat) (w : Word) : Word :=
  w.set i !(w.getD i false)

/-- `flipBit i` preserves word length. -/
theorem flipBit_length (i : Nat) (w : Word) : (flipBit i w).length = w.length := by
  simp [flipBit]

/-- `flipBit i` is an involution on binary words. -/
theorem flipBit_involutive (i : Nat) (w : Word) : flipBit i (flipBit i w) = w := by
  unfold flipBit
  by_cases hi : i < w.length
  · refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
    by_cases hji : j = i
    · subst hji
      have h1 : (w.set j !w.getD j false).getD j false = !w.getD j false := by
        rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set_self]
      rw [List.getElem_set_self, h1, Bool.not_not, List.getD_eq_getElem _ _ hi]
    · rw [List.getElem_set_ne (Ne.symm hji), List.getElem_set_ne (Ne.symm hji)]
  · have hge : w.length ≤ i := Nat.le_of_not_lt hi
    have hset : ∀ (u : Word) (b : Bool), u.length ≤ i → u.set i b = u := fun u b hu =>
      List.ext_getElem (by simp) fun j hj₁ hj₂ =>
        List.getElem_set_ne (by omega) hj₁
    rw [hset w _ hge, hset w _ hge]

/-- Flipping bit `i` of `a` flips `innerProdGF2 a d` whenever `d.getD i false = true` and `i < a.length`. -/
theorem innerProdGF2_flipBit : ∀ (i : Nat) (a d : Word),
    i < a.length → d.getD i false = true →
    innerProdGF2 (flipBit i a) d = !(innerProdGF2 a d)
  | _, [], _, h, _ => by simp at h
  | _, _ :: _, [], _, hd => by simp at hd
  | 0, a :: as, d :: ds, _, hd => by
      have hd' : d = true := by simpa using hd
      subst hd'
      simp only [flipBit, List.getD_cons_zero, List.set_cons_zero, innerProdGF2]
      cases a <;> cases innerProdGF2 as ds <;> rfl
  | i + 1, a :: as, d :: ds, hi, hd => by
      have hi' : i < as.length := by simp at hi; omega
      have hd' : ds.getD i false = true := by simpa using hd
      have ih := innerProdGF2_flipBit i as ds hi' hd'
      simp only [flipBit, List.getD_cons_succ, List.set_cons_succ, innerProdGF2] at ih ⊢
      rw [ih]
      cases a <;> cases d <;> cases innerProdGF2 as ds <;> rfl

/-- Exact single-row uniform marginal: `|{row : Fin (2^(m+1)) | affineBit row y = u}| = 2^m`. -/
theorem affineBit_uniform_card (m : Nat) (y : Fin (2 ^ m)) (u : Bool) :
    (Finset.univ.filter (fun row : Fin (2 ^ (m + 1)) =>
      affineBit (wordOfFin (m + 1) row) (wordOfFin m y) = u)).card = 2 ^ m := by
  let e : Fin (2 ^ 1) × Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
    (joinFinEquiv 1 m).trans (finCongr (congrArg (2 ^ ·) (Nat.add_comm 1 m)))
  have hword : ∀ p : Fin (2 ^ 1) × Fin (2 ^ m),
      wordOfFin (m + 1) (e p) = decide (p.1.val = 1) :: wordOfFin m p.2 := by
    intro ⟨b, a⟩
    simp only [e, Equiv.trans_apply, joinFinEquiv, Equiv.coe_fn_mk]
    rw [wordOfFin_finCongr (Nat.add_comm 1 m), wordOfFin_joinFin]
    have hb : b.val < 2 := by simpa using b.isLt
    simp only [wordOfFin, Nat.mod_eq_of_lt hb, List.cons_append, List.nil_append]
  have hbij : (Finset.univ.filter (fun row : Fin (2 ^ (m + 1)) =>
      affineBit (wordOfFin (m + 1) row) (wordOfFin m y) = u)).card =
      (Finset.univ : Finset (Fin (2 ^ m))).card := by
    refine Finset.card_bij (fun row _ => (e.symm row).2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      have h1 : wordOfFin (m + 1) r₁ = decide ((e.symm r₁).1.val = 1) :: wordOfFin m (e.symm r₁).2 := by
        simpa using hword (e.symm r₁)
      have h2 : wordOfFin (m + 1) r₂ = decide ((e.symm r₂).1.val = 1) :: wordOfFin m (e.symm r₂).2 := by
        simpa using hword (e.symm r₂)
      rw [h1] at hr₁; rw [h2, ← heq] at hr₂
      simp only [affineBit, List.headD_cons, List.tail_cons] at hr₁ hr₂
      have hb_eq : (e.symm r₁).1 = (e.symm r₂).1 := by
        have hb1 : (e.symm r₁).1.val < 2 := by simpa using (e.symm r₁).1.isLt
        have hb2 : (e.symm r₂).1.val < 2 := by simpa using (e.symm r₂).1.isLt
        ext
        by_cases h11 : (e.symm r₁).1.val = 1 <;> by_cases h21 : (e.symm r₂).1.val = 1
        · omega
        · simp [h11, h21] at hr₁ hr₂
          cases u <;> cases innerProdGF2 (wordOfFin m (e.symm r₁).2) (wordOfFin m y) <;> simp_all
        · simp [h11, h21] at hr₁ hr₂
          cases u <;> cases innerProdGF2 (wordOfFin m (e.symm r₁).2) (wordOfFin m y) <;> simp_all
        · omega
      exact e.symm.injective (Prod.ext hb_eq heq)
    · intro a _
      let bBit : Bool := xor u (innerProdGF2 (wordOfFin m a) (wordOfFin m y))
      let bFin : Fin (2 ^ 1) := if bBit then ⟨1, by decide⟩ else ⟨0, by decide⟩
      refine ⟨e (bFin, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [hword (bFin, a)]
      simp only [affineBit, List.headD_cons, List.tail_cons, bFin, bBit]
      have hdec : ∀ b : Bool, decide ((if b then (⟨1, by decide⟩ : Fin (2 ^ 1)) else ⟨0, by decide⟩).val = 1) = b := by
        intro b; cases b <;> rfl
      rw [hdec]
      cases u <;> cases innerProdGF2 (wordOfFin m a) (wordOfFin m y) <;> rfl
  simpa using hbij

/-- Exact single-row pairwise independence: for `y₁ ≠ y₂`,
`2 * |{row : Fin (2^(m+1)) | affineBit row y₁ = u₁ ∧ affineBit row y₂ = u₂}| = 2^m`. -/
theorem affineBit_pairwise_two_mul_card {m : Nat} {y₁ y₂ : Fin (2 ^ m)} (hne : y₁ ≠ y₂)
    (u₁ u₂ : Bool) :
    2 * (Finset.univ.filter (fun row : Fin (2 ^ (m + 1)) =>
      affineBit (wordOfFin (m + 1) row) (wordOfFin m y₁) = u₁ ∧
      affineBit (wordOfFin (m + 1) row) (wordOfFin m y₂) = u₂)).card = 2 ^ m := by
  let e : Fin (2 ^ 1) × Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
    (joinFinEquiv 1 m).trans (finCongr (congrArg (2 ^ ·) (Nat.add_comm 1 m)))
  have hword : ∀ p : Fin (2 ^ 1) × Fin (2 ^ m),
      wordOfFin (m + 1) (e p) = decide (p.1.val = 1) :: wordOfFin m p.2 := by
    intro ⟨b, a⟩
    simp only [e, Equiv.trans_apply, joinFinEquiv, Equiv.coe_fn_mk]
    rw [wordOfFin_finCongr (Nat.add_comm 1 m), wordOfFin_joinFin]
    have hb : b.val < 2 := by simpa using b.isLt
    simp [wordOfFin, Nat.mod_eq_of_lt hb]
  let d : Word := List.zipWith xor (wordOfFin m y₁) (wordOfFin m y₂)
  have hd_eq : ∀ a : Fin (2 ^ m),
      xor (innerProdGF2 (wordOfFin m a) (wordOfFin m y₁))
        (innerProdGF2 (wordOfFin m a) (wordOfFin m y₂)) = innerProdGF2 (wordOfFin m a) d :=
    fun a => innerProdGF2_xor_right (wordOfFin m a) _ _ (by simp)
  have hcard_a : (Finset.univ.filter (fun row : Fin (2 ^ (m + 1)) =>
      affineBit (wordOfFin (m + 1) row) (wordOfFin m y₁) = u₁ ∧
      affineBit (wordOfFin (m + 1) row) (wordOfFin m y₂) = u₂)).card =
    (Finset.univ.filter (fun a : Fin (2 ^ m) =>
      innerProdGF2 (wordOfFin m a) d = xor u₁ u₂)).card := by
    refine Finset.card_bij (fun row _ => (e.symm row).2) ?_ ?_ ?_
    · intro row hrow
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrow ⊢
      have hr : wordOfFin (m + 1) row =
          decide ((e.symm row).1.val = 1) :: wordOfFin m (e.symm row).2 := by
        simpa using hword (e.symm row)
      rw [hr] at hrow
      simp only [affineBit, List.headD_cons, List.tail_cons] at hrow
      rw [← hd_eq, ← hrow.1, ← hrow.2]
      cases decide ((e.symm row).1.val = 1) <;>
        cases innerProdGF2 (wordOfFin m (e.symm row).2) (wordOfFin m y₁) <;>
        cases innerProdGF2 (wordOfFin m (e.symm row).2) (wordOfFin m y₂) <;> rfl
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      have h1 : wordOfFin (m + 1) r₁ = decide ((e.symm r₁).1.val = 1) :: wordOfFin m (e.symm r₁).2 := by
        simpa using hword (e.symm r₁)
      have h2 : wordOfFin (m + 1) r₂ = decide ((e.symm r₂).1.val = 1) :: wordOfFin m (e.symm r₂).2 := by
        simpa using hword (e.symm r₂)
      rw [h1] at hr₁; rw [h2, ← heq] at hr₂
      simp only [affineBit, List.headD_cons, List.tail_cons] at hr₁ hr₂
      have hb_eq : (e.symm r₁).1 = (e.symm r₂).1 := by
        have hb1 : (e.symm r₁).1.val < 2 := by simpa using (e.symm r₁).1.isLt
        have hb2 : (e.symm r₂).1.val < 2 := by simpa using (e.symm r₂).1.isLt
        ext
        by_cases h11 : (e.symm r₁).1.val = 1 <;> by_cases h21 : (e.symm r₂).1.val = 1
        · omega
        · simp [h11, h21] at hr₁ hr₂
          have h1' := hr₁.1; have h2' := hr₂.1
          cases u₁ <;> cases innerProdGF2 (wordOfFin m (e.symm r₁).2) (wordOfFin m y₁) <;> simp_all
        · simp [h11, h21] at hr₁ hr₂
          have h1' := hr₁.1; have h2' := hr₂.1
          cases u₁ <;> cases innerProdGF2 (wordOfFin m (e.symm r₁).2) (wordOfFin m y₁) <;> simp_all
        · omega
      exact e.symm.injective (Prod.ext hb_eq heq)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      let bBit : Bool := xor u₁ (innerProdGF2 (wordOfFin m a) (wordOfFin m y₁))
      let bFin : Fin (2 ^ 1) := if bBit then ⟨1, by decide⟩ else ⟨0, by decide⟩
      refine ⟨e (bFin, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [hword (bFin, a)]
      simp only [affineBit, List.headD_cons, List.tail_cons, bFin, bBit]
      rw [← hd_eq] at ha
      have hdec : ∀ b : Bool, decide ((if b then (⟨1, by decide⟩ : Fin (2 ^ 1)) else ⟨0, by decide⟩).val = 1) = b := by
        intro b; cases b <;> rfl
      rw [hdec]
      generalize hx1 : innerProdGF2 (wordOfFin m a) (wordOfFin m y₁) = x1 at ha ⊢
      generalize hx2 : innerProdGF2 (wordOfFin m a) (wordOfFin m y₂) = x2 at ha ⊢
      cases u₁ <;> cases u₂ <;> cases x1 <;> cases x2 <;> simp at ha ⊢
  rw [hcard_a]
  -- Find a coordinate `i₀ < m` where `y₁` and `y₂` differ, so `d.getD i₀ false = true`.
  have hdiff : ∃ i₀ : Nat, i₀ < m ∧ d.getD i₀ false = true := by
    let w1 := wordOfFin m y₁
    let w2 := wordOfFin m y₂
    have hneW : w1 ≠ w2 := fun h => hne (wordOfFin_injective m h)
    by_contra hall
    apply hneW
    refine List.ext_getElem (by simp [w1, w2]) fun i hi₁ hi₂ => ?_
    have hi : i < m := by simpa [w1] using hi₁
    have hnd : d.getD i false = false := by
      cases hd : d.getD i false with
      | false => rfl
      | true => exact (hall ⟨i, hi, hd⟩).elim
    have hgetd : d.getD i false = xor w1[i] w2[i] := by
      have hdlen : i < d.length := by simp [d, hi]
      rw [List.getD_eq_getElem _ _ hdlen]
      simp [d, w1, w2]
    rw [hgetd] at hnd
    cases h1 : w1[i] <;> cases h2 : w2[i] <;> simp [h1, h2] at hnd ⊢
  rcases hdiff with ⟨i₀, hi₀, hd_i₀⟩
  let flipFin : Fin (2 ^ m) → Fin (2 ^ m) := fun a =>
    finOfWord m (flipBit i₀ (wordOfFin m a)) (by rw [flipBit_length, wordOfFin_length])
  have hflip_inv : ∀ a : Fin (2 ^ m), flipFin (flipFin a) = a := by
    intro a; apply wordOfFin_injective m
    simp only [flipFin, wordOfFin_finOfWord, flipBit_involutive]
  have hflip_ip : ∀ a : Fin (2 ^ m),
      innerProdGF2 (wordOfFin m (flipFin a)) d = !(innerProdGF2 (wordOfFin m a) d) := by
    intro a
    simp only [flipFin, wordOfFin_finOfWord]
    exact innerProdGF2_flipBit i₀ (wordOfFin m a) d (by simp [hi₀]) hd_i₀
  have hcard_eq : (Finset.univ.filter (fun a : Fin (2 ^ m) =>
      innerProdGF2 (wordOfFin m a) d = xor u₁ u₂)).card =
    (Finset.univ.filter (fun a : Fin (2 ^ m) =>
      innerProdGF2 (wordOfFin m a) d ≠ xor u₁ u₂)).card := by
    refine Finset.card_bij (fun a _ => flipFin a) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [hflip_ip, ha]; cases xor u₁ u₂ <;> decide
    · intro a₁ _ a₂ _ h
      have := congrArg flipFin h; simpa [hflip_inv] using this
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨flipFin a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hflip_inv a⟩
      rw [hflip_ip]
      cases h1 : innerProdGF2 (wordOfFin m a) d <;> cases h2 : xor u₁ u₂ <;> simp [h1, h2] at ha ⊢
  have hsum_all : (Finset.univ.filter (fun a : Fin (2 ^ m) =>
      innerProdGF2 (wordOfFin m a) d = xor u₁ u₂)).card +
    (Finset.univ.filter (fun a : Fin (2 ^ m) =>
      innerProdGF2 (wordOfFin m a) d ≠ xor u₁ u₂)).card = 2 ^ m := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ a : Fin (2 ^ m),
        (if innerProdGF2 (wordOfFin m a) d = xor u₁ u₂ then 1 else 0) +
        (if innerProdGF2 (wordOfFin m a) d ≠ xor u₁ u₂ then 1 else 0) = 1 := by
      intro a; by_cases h : innerProdGF2 (wordOfFin m a) d = xor u₁ u₂ <;> simp [h]
    simp_rw [h1]; simp
  omega

/-- Exact `k`-row uniform marginal: `|{H : Fin (2^(k*(m+1))) | affineHashZero m k H y}| = 2^(k*m)`. -/
theorem affineHashZero_uniform_card (m k : Nat) (y : Fin (2 ^ m)) :
    (Finset.univ.filter (fun H : Fin (2 ^ (k * (m + 1))) =>
      affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y) = true)).card =
    2 ^ (k * m) := by
  let e := tupleFinEquiv k (m + 1)
  have hbij : (Finset.univ.filter (fun H : Fin (2 ^ (k * (m + 1))) =>
      affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y) = true)).card =
    (Finset.univ.filter (fun rows : Fin k → Fin (2 ^ (m + 1)) =>
      ∀ j : Fin k, affineBit (wordOfFin (m + 1) (rows j)) (wordOfFin m y) = false)).card := by
    refine Finset.card_bij (fun H _ => e.symm H) ?_ ?_ ?_
    · intro H hH
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, affineHashZero,
        decide_eq_true_eq] at hH ⊢
      intro j
      have hsc : sliceChunk (unaryWord j.val) (unaryWord (m + 1)) (wordOfFin (k * (m + 1)) H) =
          wordOfFin (m + 1) (e.symm H j) := by
        have hinv : e (e.symm H) = H := e.apply_symm_apply H
        conv_lhs => rw [← hinv]
        exact sliceChunk_tupleFinEquiv k (m + 1) (e.symm H) j
      rw [← hsc]; exact hH j
    · intro _ _ _ _ h; exact e.symm.injective h
    · intro rows hrows
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrows
      refine ⟨e rows, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply rows⟩
      simp only [affineHashZero, decide_eq_true_eq]
      intro j
      rw [sliceChunk_tupleFinEquiv k (m + 1) rows j]
      exact hrows j
  rw [hbij, Finset.card_filter]
  have hprod : (∑ rows : Fin k → Fin (2 ^ (m + 1)),
      if ∀ j : Fin k, affineBit (wordOfFin (m + 1) (rows j)) (wordOfFin m y) = false then 1 else 0) =
    ∏ _j : Fin k, ∑ row : Fin (2 ^ (m + 1)),
      if affineBit (wordOfFin (m + 1) row) (wordOfFin m y) = false then 1 else 0 := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun rows _ => ?_
    by_cases hall : ∀ j : Fin k, affineBit (wordOfFin (m + 1) (rows j)) (wordOfFin m y) = false
    · rw [ite_eq_left_iff.mpr (fun h => (h hall).elim)]
      symm; exact Finset.prod_eq_one fun j _ => ite_eq_left_iff.mpr (fun h => (h (hall j)).elim)
    · rw [ite_eq_right_iff.mpr (fun h => (hall h).elim)]
      rcases Classical.not_forall.mp hall with ⟨j₀, hj₀⟩
      symm; exact Finset.prod_eq_zero (Finset.mem_univ j₀)
        (ite_eq_right_iff.mpr (fun h => (hj₀ h).elim))
  rw [hprod]
  have hrow : (∑ row : Fin (2 ^ (m + 1)),
      if affineBit (wordOfFin (m + 1) row) (wordOfFin m y) = false then 1 else 0) = 2 ^ m := by
    rw [← Finset.card_filter]; exact affineBit_uniform_card m y false
  simp only [hrow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.pow_mul, Nat.mul_comm]

/-- Exact `k`-row pairwise independence: for `y₁ ≠ y₂`,
`2 ^ k * |{H | affineHashZero m k H y₁ ∧ affineHashZero m k H y₂}| = 2 ^ (k * m)`. -/
theorem affineHashZero_pairwise_card {m : Nat} (k : Nat) {y₁ y₂ : Fin (2 ^ m)} (hne : y₁ ≠ y₂) :
    2 ^ k * (Finset.univ.filter (fun H : Fin (2 ^ (k * (m + 1))) =>
      affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y₁) = true ∧
      affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y₂) = true)).card =
    2 ^ (k * m) := by
  let e := tupleFinEquiv k (m + 1)
  have hbij : (Finset.univ.filter (fun H : Fin (2 ^ (k * (m + 1))) =>
      affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y₁) = true ∧
      affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y₂) = true)).card =
    (Finset.univ.filter (fun rows : Fin k → Fin (2 ^ (m + 1)) =>
      ∀ j : Fin k,
        affineBit (wordOfFin (m + 1) (rows j)) (wordOfFin m y₁) = false ∧
        affineBit (wordOfFin (m + 1) (rows j)) (wordOfFin m y₂) = false)).card := by
    refine Finset.card_bij (fun H _ => e.symm H) ?_ ?_ ?_
    · intro H hH
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, affineHashZero,
        decide_eq_true_eq] at hH ⊢
      intro j
      have hsc : sliceChunk (unaryWord j.val) (unaryWord (m + 1)) (wordOfFin (k * (m + 1)) H) =
          wordOfFin (m + 1) (e.symm H j) := by
        have hinv : e (e.symm H) = H := e.apply_symm_apply H
        conv_lhs => rw [← hinv]
        exact sliceChunk_tupleFinEquiv k (m + 1) (e.symm H) j
      rw [← hsc]; exact ⟨hH.1 j, hH.2 j⟩
    · intro _ _ _ _ h; exact e.symm.injective h
    · intro rows hrows
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrows
      refine ⟨e rows, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply rows⟩
      simp only [affineHashZero, decide_eq_true_eq]
      exact ⟨fun j => by rw [sliceChunk_tupleFinEquiv]; exact (hrows j).1,
             fun j => by rw [sliceChunk_tupleFinEquiv]; exact (hrows j).2⟩
  rw [hbij, Finset.card_filter]
  have hprod : (∑ rows : Fin k → Fin (2 ^ (m + 1)),
      if ∀ j : Fin k,
        affineBit (wordOfFin (m + 1) (rows j)) (wordOfFin m y₁) = false ∧
        affineBit (wordOfFin (m + 1) (rows j)) (wordOfFin m y₂) = false then 1 else 0) =
    ∏ _j : Fin k, ∑ row : Fin (2 ^ (m + 1)),
      if affineBit (wordOfFin (m + 1) row) (wordOfFin m y₁) = false ∧
         affineBit (wordOfFin (m + 1) row) (wordOfFin m y₂) = false then 1 else 0 := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun rows _ => ?_
    by_cases hall : ∀ j : Fin k,
        affineBit (wordOfFin (m + 1) (rows j)) (wordOfFin m y₁) = false ∧
        affineBit (wordOfFin (m + 1) (rows j)) (wordOfFin m y₂) = false
    · rw [ite_eq_left_iff.mpr (fun h => (h hall).elim)]
      symm; exact Finset.prod_eq_one fun j _ => ite_eq_left_iff.mpr (fun h => (h (hall j)).elim)
    · rw [ite_eq_right_iff.mpr (fun h => (hall h).elim)]
      rcases Classical.not_forall.mp hall with ⟨j₀, hj₀⟩
      symm; exact Finset.prod_eq_zero (Finset.mem_univ j₀)
        (ite_eq_right_iff.mpr (fun h => (hj₀ h).elim))
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.card_filter,
    ← Nat.mul_pow, affineBit_pairwise_two_mul_card hne false false, ← Nat.pow_mul, Nat.mul_comm]

/-- Fixed-scale pure-`Nat` Valiant–Vazirani isolation bound:
for any `S : Finset (Fin (2 ^ m))` and `k : Nat`,
`2 ^ (2 * k) * |{H | |S ∩ h^{-1}(0)| = 1}| + S.card * (S.card - 1) * 2 ^ (k * (m + 1)) ≥
  S.card * 2 ^ k * 2 ^ (k * (m + 1))`. -/
theorem vv_fixed_scale_inclusion_exclusion (m k : Nat) (S : Finset (Fin (2 ^ m))) :
    S.card * 2 ^ k * 2 ^ (k * (m + 1)) ≤
      2 ^ (2 * k) * (Finset.univ.filter (fun H : Fin (2 ^ (k * (m + 1))) =>
        (S.filter (fun y =>
          affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y) = true)).card = 1)).card +
      S.card * (S.card - 1) * 2 ^ (k * (m + 1)) := by
  let Good : Fin (2 ^ m) → Finset (Fin (2 ^ (k * (m + 1)))) := fun y =>
    Finset.univ.filter (fun H =>
      affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y) = true ∧
      ∀ y' ∈ S.erase y,
        affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y') = false)
  let Iso : Finset (Fin (2 ^ (k * (m + 1)))) :=
    Finset.univ.filter (fun H =>
      (S.filter (fun y =>
        affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y) = true)).card = 1)
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin (2 ^ m))) Good := by
    intro y₁ _ y₂ _ hne
    refine Finset.disjoint_left.mpr fun H h1 h2 => ?_
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    have hmem : y₂ ∈ S.erase y₁ := Finset.mem_erase.mpr ⟨hne.symm, by assumption⟩
    have hf := h1'.2 y₂ hmem
    rw [h2'.1] at hf; cases hf
  have hsub_iso : S.biUnion Good ⊆ Iso := by
    intro H hH
    rcases Finset.mem_biUnion.mp hH with ⟨y, hyS, hGood⟩
    have hg := (Finset.mem_filter.mp hGood).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsing : S.filter (fun z =>
        affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m z) = true) = {y} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hzS, hz0⟩
        by_contra hne
        have hf := hg.2 z (Finset.mem_erase.mpr ⟨hne, hzS⟩)
        rw [hz0] at hf; cases hf
      · rintro rfl; exact ⟨hyS, hg.1⟩
    rw [hsing, Finset.card_singleton]
  have hsum_good_le : ∑ y ∈ S, (Good y).card ≤ Iso.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub_iso
  have hy_bound : ∀ y ∈ S,
      2 ^ k * 2 ^ (k * (m + 1)) ≤
        2 ^ (2 * k) * (Good y).card + (S.card - 1) * 2 ^ (k * (m + 1)) := by
    intro y hyS
    have hcover : Finset.univ.filter (fun H : Fin (2 ^ (k * (m + 1))) =>
        affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y) = true) ⊆
      Good y ∪ (S.erase y).biUnion (fun y' =>
        Finset.univ.filter (fun H : Fin (2 ^ (k * (m + 1))) =>
          affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y) = true ∧
          affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y') = true)) := by
      intro H hH
      have hHy := (Finset.mem_filter.mp hH).2
      by_cases hall : ∀ y' ∈ S.erase y,
          affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y') = false
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHy, hall⟩)
      · refine Finset.mem_union_right _ ?_
        have hex : ∃ y' ∈ S.erase y,
            affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y') = true := by
          by_contra hno
          apply hall; intro y' hy'
          cases hz : affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y') with
          | false => rfl
          | true => exact (hno ⟨y', hy', hz⟩).elim
        rcases hex with ⟨y', hy', hHy'⟩
        exact Finset.mem_biUnion.mpr ⟨y', hy', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHy, hHy'⟩⟩
    have hcard_cov : 2 ^ (k * m) ≤ (Good y).card +
        ∑ y' ∈ S.erase y, (Finset.univ.filter (fun H : Fin (2 ^ (k * (m + 1))) =>
          affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y) = true ∧
          affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y') = true)).card := by
      rw [← affineHashZero_uniform_card m k y]
      exact le_trans (Finset.card_le_card hcover)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hmul_cov := Nat.mul_le_mul_left (2 ^ (2 * k)) hcard_cov
    rw [Nat.mul_add, Finset.mul_sum] at hmul_cov
    have hlhs_eq : 2 ^ (2 * k) * 2 ^ (k * m) = 2 ^ k * 2 ^ (k * (m + 1)) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; ring
    have hpair_eq : ∀ y' ∈ S.erase y,
        2 ^ (2 * k) * (Finset.univ.filter (fun H : Fin (2 ^ (k * (m + 1))) =>
          affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y) = true ∧
          affineHashZero m k (wordOfFin (k * (m + 1)) H) (wordOfFin m y') = true)).card =
        2 ^ (k * (m + 1)) := by
      intro y' hy'
      have hne : y ≠ y' := (Finset.mem_erase.mp hy').1.symm
      have h2k : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [← Nat.pow_add]; congr 1; ring
      rw [h2k, Nat.mul_assoc, affineHashZero_pairwise_card k hne, ← Nat.pow_add]
      congr 1; ring
    rw [hlhs_eq, Finset.sum_congr rfl hpair_eq, Finset.sum_const, Finset.card_erase_of_mem hyS,
      smul_eq_mul] at hmul_cov
    exact hmul_cov
  have hsum := Finset.sum_le_sum hy_bound
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, smul_eq_mul] at hsum
  calc
    S.card * 2 ^ k * 2 ^ (k * (m + 1))
        = S.card * (2 ^ k * 2 ^ (k * (m + 1))) := by ring
    _ ≤ 2 ^ (2 * k) * ∑ y ∈ S, (Good y).card + S.card * ((S.card - 1) * 2 ^ (k * (m + 1))) := hsum
    _ ≤ 2 ^ (2 * k) * Iso.card + S.card * (S.card - 1) * 2 ^ (k * (m + 1)) := by
        rw [Nat.mul_assoc]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hsum_good_le) _

/-- **Pure-`Nat` Dyadic-Scale Valiant–Vazirani Isolation (`vv_exists_good_scale_ge_eighth`):**
For every nonempty `S ⊆ Fin (2 ^ m)`, there exists an index `idx : Fin (m + 1)` such that the
affine `GF(2)` hash at scale `k = vvScale idx` isolates `S` with probability `≥ 1 / 8`. -/
theorem vv_exists_good_scale_ge_eighth (m : Nat) (S : Finset (Fin (2 ^ m))) (hS : S.Nonempty) :
    ∃ idx : Fin (m + 1),
      2 ^ (vvScale idx.val * (m + 1)) ≤
        8 * (Finset.univ.filter (fun H : Fin (2 ^ (vvScale idx.val * (m + 1))) =>
          (S.filter (fun y =>
            affineHashZero m (vvScale idx.val) (wordOfFin _ H) (wordOfFin m y) = true)).card = 1)).card := by
  have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hcard_le : S.card ≤ 2 ^ m := by
    calc S.card ≤ (Finset.univ : Finset (Fin (2 ^ m))).card := Finset.card_le_univ S
      _ = 2 ^ m := by simp
  by_cases h1 : S.card = 1
  · refine ⟨⟨0, Nat.succ_pos m⟩, ?_⟩
    have hgen : ∀ k : Nat, k = 0 →
        2 ^ (k * (m + 1)) ≤
          8 * (Finset.univ.filter (fun H : Fin (2 ^ (k * (m + 1))) =>
            (S.filter (fun y => affineHashZero m k (wordOfFin _ H) (wordOfFin m y) = true)).card = 1)).card := by
      rintro k rfl
      have hall : ∀ H : Fin (2 ^ (0 * (m + 1))),
          (S.filter (fun y => affineHashZero m 0 (wordOfFin _ H) (wordOfFin m y) = true)).card = 1 := by
        intro H
        have htrue : ∀ y, affineHashZero m 0 (wordOfFin _ H) (wordOfFin m y) = true := by
          intro y; simp [affineHashZero]
        simp_rw [htrue]; simp [h1]
      simp [hall]
    exact hgen (vvScale 0) rfl
  · have hge2 : 2 ≤ S.card := by omega
    let j : Nat := Nat.log 2 (S.card - 1)
    have hj_low : 2 ^ j ≤ S.card - 1 := Nat.pow_log_le_self 2 (by omega)
    have hj_high : S.card - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) (S.card - 1)
    have hj_lt_m : j < m := by
      by_contra hge
      have hpow : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)
      omega
    refine ⟨⟨j + 1, by omega⟩, ?_⟩
    have hk : vvScale (j + 1) = j + 2 := by simp [vvScale]
    have hgen : ∀ k : Nat, k = j + 2 →
        2 ^ (k * (m + 1)) ≤
          8 * (Finset.univ.filter (fun H : Fin (2 ^ (k * (m + 1))) =>
            (S.filter (fun y => affineHashZero m k (wordOfFin _ H) (wordOfFin m y) = true)).card = 1)).card := by
      rintro k rfl
      have hie := vv_fixed_scale_inclusion_exclusion m (j + 2) S
      set M := 2 ^ (j + 2)
      set T := 2 ^ ((j + 2) * (m + 1))
      set C := (Finset.univ.filter (fun H : Fin T =>
        (S.filter (fun y => affineHashZero m (j + 2) (wordOfFin _ H) (wordOfFin m y) = true)).card = 1)).card
      have hM_eq : M = 4 * 2 ^ j := by
        simp only [M, Nat.pow_succ]; ring
      have h4S : M < 4 * S.card := by omega
      have h2S : 2 * S.card ≤ M := by
        have : M = 2 * 2 ^ (j + 1) := by simp only [M, Nat.pow_succ]; ring
        omega
      have hdiff : M * M ≤ 8 * S.card * (M - (S.card - 1)) := by
        have h1' : M ≤ 4 * S.card := by omega
        have h2' : M ≤ 2 * (M - (S.card - 1)) := by omega
        calc
          M * M ≤ (4 * S.card) * (2 * (M - (S.card - 1))) := Nat.mul_le_mul h1' h2'
          _ = 8 * S.card * (M - (S.card - 1)) := by ring
      have hM2 : 2 ^ (2 * (j + 2)) = M * M := by
        simp only [M, ← Nat.pow_add]; congr 1; ring
      have hmul_ie : S.card * (M - (S.card - 1)) * T ≤ M * M * C := by
        have hie' : S.card * M * T ≤ M * M * C + S.card * (S.card - 1) * T := by
          simpa only [M, T, C, hM2] using hie
        have hsub_mul : S.card * (M - (S.card - 1)) * T + S.card * (S.card - 1) * T =
            S.card * M * T := by
          have hle : S.card - 1 ≤ M := by omega
          have h := Nat.sub_add_cancel hle
          calc
            S.card * (M - (S.card - 1)) * T + S.card * (S.card - 1) * T
                = S.card * ((M - (S.card - 1)) + (S.card - 1)) * T := by ring
            _ = S.card * M * T := by rw [h]
        omega
      have hfinal : M * M * T ≤ M * M * (8 * C) := by
        calc
          M * M * T ≤ 8 * S.card * (M - (S.card - 1)) * T := Nat.mul_le_mul_right T hdiff
          _ = 8 * (S.card * (M - (S.card - 1)) * T) := by ring
          _ ≤ 8 * (M * M * C) := Nat.mul_le_mul_left 8 hmul_ie
          _ = M * M * (8 * C) := by ring
      exact Nat.le_of_mul_le_mul_left hfinal (by positivity)
    exact hgen (vvScale (j + 1)) hk

/-- Uniform-width Valiant–Vazirani isolation probability: packing any `k ≤ m + 1` hash inside a
fixed `(m + 1) * (m + 1)`-bit matrix preserves the exact `≥ 1 / 8` isolation ratio. -/
theorem vv_uniform_matrix_isolation_ge_eighth (m : Nat) (S : Finset (Fin (2 ^ m))) (hS : S.Nonempty) :
    ∃ idx : Fin (m + 1),
      2 ^ ((m + 1) * (m + 1)) ≤
        8 * (Finset.univ.filter (fun H : Fin (2 ^ ((m + 1) * (m + 1))) =>
          (S.filter (fun y =>
            affineHashZero m (vvScale idx.val) (wordOfFin _ H) (wordOfFin m y) = true)).card = 1)).card := by
  rcases vv_exists_good_scale_ge_eighth m S hS with ⟨idx, hidx⟩
  refine ⟨idx, ?_⟩
  let k := vvScale idx.val
  have hk_le : k ≤ m + 1 := vvScale_le idx.isLt
  have hbits_le : k * (m + 1) ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right _ hk_le
  have hQ : k * (m + 1) + ((m + 1) * (m + 1) - k * (m + 1)) = (m + 1) * (m + 1) :=
    Nat.add_sub_of_le hbits_le
  let e := (joinFinEquiv (k * (m + 1)) ((m + 1) * (m + 1) - k * (m + 1))).trans
    (finCongr (congrArg (2 ^ ·) hQ))
  have hword : ∀ p, wordOfFin ((m + 1) * (m + 1)) (e p) =
      wordOfFin (k * (m + 1)) p.1 ++ wordOfFin ((m + 1) * (m + 1) - k * (m + 1)) p.2 := by
    intro ⟨a, b⟩
    simp only [e, Equiv.trans_apply, joinFinEquiv, Equiv.coe_fn_mk]
    rw [wordOfFin_finCongr hQ, wordOfFin_joinFin]
  have hhash_pref : ∀ (a : Fin (2 ^ (k * (m + 1)))) (b : Fin (2 ^ ((m + 1) * (m + 1) - k * (m + 1))))
      (y : Word),
      affineHashZero m k (wordOfFin ((m + 1) * (m + 1)) (e (a, b))) y =
        affineHashZero m k (wordOfFin (k * (m + 1)) a) y := by
    intro a b y
    simp only [affineHashZero, hword (a, b)]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [decide_eq_true_eq]
    refine forall_congr' fun j => ?_
    have hsc : sliceChunk (unaryWord j.val) (unaryWord (m + 1))
        (wordOfFin (k * (m + 1)) a ++ wordOfFin ((m + 1) * (m + 1) - k * (m + 1)) b) =
        sliceChunk (unaryWord j.val) (unaryWord (m + 1)) (wordOfFin (k * (m + 1)) a) := by
      simp only [sliceChunk_eq, unaryWord_length]
      have hlen_a : (wordOfFin (k * (m + 1)) a).length = k * (m + 1) := wordOfFin_length _ _
      have hdrop_le : j.val * (m + 1) ≤ (wordOfFin (k * (m + 1)) a).length := by
        rw [hlen_a]; exact Nat.mul_le_mul_right _ (le_of_lt j.isLt)
      have htake_le : m + 1 ≤ ((wordOfFin (k * (m + 1)) a).drop (j.val * (m + 1))).length := by
        rw [List.length_drop, hlen_a]
        have h1 : (j.val + 1) * (m + 1) ≤ k * (m + 1) := Nat.mul_le_mul_right _ j.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      rw [List.drop_append_of_le_length hdrop_le, List.take_append_of_le_length htake_le]
    rw [hsc]
  have hcard_eq : (Finset.univ.filter (fun H : Fin (2 ^ ((m + 1) * (m + 1))) =>
      (S.filter (fun y =>
        affineHashZero m k (wordOfFin ((m + 1) * (m + 1)) H) (wordOfFin m y) = true)).card = 1)).card =
    (Finset.univ.filter (fun a : Fin (2 ^ (k * (m + 1))) =>
      (S.filter (fun y =>
        affineHashZero m k (wordOfFin (k * (m + 1)) a) (wordOfFin m y) = true)).card = 1)).card *
      2 ^ ((m + 1) * (m + 1) - k * (m + 1)) := by
    have hbij : (Finset.univ.filter (fun H : Fin (2 ^ ((m + 1) * (m + 1))) =>
        (S.filter (fun y =>
          affineHashZero m k (wordOfFin ((m + 1) * (m + 1)) H) (wordOfFin m y) = true)).card = 1)).card =
      (Finset.univ.filter (fun p : Fin (2 ^ (k * (m + 1))) ×
          Fin (2 ^ ((m + 1) * (m + 1) - k * (m + 1))) =>
        (S.filter (fun y =>
          affineHashZero m k (wordOfFin (k * (m + 1)) p.1) (wordOfFin m y) = true)).card = 1)).card := by
      refine Finset.card_bij (fun H _ => e.symm H) ?_ ?_ ?_
      · intro H hH
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
        have hinv : e (e.symm H) = H := e.apply_symm_apply H
        rw [← hinv] at hH
        simpa only [hhash_pref] using hH
      · intro _ _ _ _ h; exact e.symm.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply p⟩
        simpa only [hhash_pref] using hp
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by
      by_cases ha : (S.filter (fun y =>
        affineHashZero m k (wordOfFin (k * (m + 1)) a) (wordOfFin m y) = true)).card = 1 <;>
        simp [ha]
  have hpow : 2 ^ ((m + 1) * (m + 1)) = 2 ^ (k * (m + 1)) * 2 ^ ((m + 1) * (m + 1) - k * (m + 1)) := by
    rw [← Nat.pow_add, hQ]
  rw [hcard_eq, hpow, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hidx

/-- **Dyadic-Scale Valiant–Vazirani Isolation (`vv_dyadic_isolation_ge_eighth`):**
Averaging over all `m + 1` dyadic scales `idx : Fin (m + 1)` and uniform `(m + 1) × (m + 1)`
affine `GF(2)` matrices yields exact isolation probability `≥ 1 / (8 * (m + 1))` for every
nonempty `S ⊆ Fin (2 ^ m)` (and `= 0` whenever `S = ∅`). -/
theorem vv_dyadic_isolation_ge_eighth (m : Nat) (S : Finset (Fin (2 ^ m))) :
    (S.Nonempty →
      2 ^ ((m + 1) * (m + 1)) ≤
        8 * ∑ idx : Fin (m + 1),
          (Finset.univ.filter (fun H : Fin (2 ^ ((m + 1) * (m + 1))) =>
            (S.filter (fun y =>
              affineHashZero m (vvScale idx.val) (wordOfFin _ H) (wordOfFin m y) = true)).card = 1)).card) ∧
    (S = ∅ →
      ∀ (idx : Fin (m + 1)) (H : Fin (2 ^ ((m + 1) * (m + 1)))),
        (S.filter (fun y =>
          affineHashZero m (vvScale idx.val) (wordOfFin _ H) (wordOfFin m y) = true)).card = 0) := by
  constructor
  · intro hS
    rcases vv_uniform_matrix_isolation_ge_eighth m S hS with ⟨idx₀, hidx₀⟩
    refine le_trans hidx₀ (Nat.mul_le_mul_left 8 ?_)
    exact Finset.single_le_sum (f := fun idx : Fin (m + 1) =>
      (Finset.univ.filter (fun H : Fin (2 ^ ((m + 1) * (m + 1))) =>
        (S.filter (fun y =>
          affineHashZero m (vvScale idx.val) (wordOfFin _ H) (wordOfFin m y) = true)).card = 1)).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx₀)
  · rintro rfl _ _; simp

/-- **Amplified Multi-Trial Valiant–Vazirani Isolation (`vv_multi_trial_isolation_exp`):**
Running `6 * q` independent uniform `(m + 1) × (m + 1)` affine `GF(2)` hashes at every scale
`idx ∈ Fin (m + 1)` (total `N = (m + 1) * (6 * q)` hashes) isolates every nonempty `S ⊆ Fin (2 ^ m)`
in at least one trial with failure probability `≤ 2 ^ (-q)` in pure `Nat` (`2 ^ q * |fail| ≤ 2 ^ R`). -/
theorem vv_multi_trial_isolation_exp (m q : Nat) (S : Finset (Fin (2 ^ m))) (hS : S.Nonempty) :
    let wBits := (m + 1) * (m + 1)
    let N := (m + 1) * (6 * q)
    2 ^ q * (Finset.univ.filter (fun tup : Fin N → Fin (2 ^ wBits) =>
      ∀ j : Fin N,
        (S.filter (fun y =>
          affineHashZero m (vvScale (j.val / (6 * q))) (wordOfFin wBits (tup j))
            (wordOfFin m y) = true)).card ≠ 1)).card ≤ (2 ^ wBits) ^ N := by
  intro wBits N
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · simp only [N, Nat.mul_zero, pow_zero, one_mul, pow_zero]
    exact le_trans (Finset.card_le_univ _) (by simp)
  · rcases vv_uniform_matrix_isolation_ge_eighth m S hS with ⟨idx₀, hidx₀⟩
    let failCount : Nat := (Finset.univ.filter (fun H : Fin (2 ^ wBits) =>
      (S.filter (fun y =>
        affineHashZero m (vvScale idx₀.val) (wordOfFin wBits H) (wordOfFin m y) = true)).card ≠ 1)).card
    have hfail8 : 8 * failCount ≤ 7 * 2 ^ wBits := by
      have hpart : (Finset.univ.filter (fun H : Fin (2 ^ wBits) =>
          (S.filter (fun y =>
            affineHashZero m (vvScale idx₀.val) (wordOfFin wBits H) (wordOfFin m y) = true)).card = 1)).card +
        failCount = 2 ^ wBits := by
        dsimp only [failCount]
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        have h1 : ∀ H : Fin (2 ^ wBits),
            (if (S.filter (fun y =>
              affineHashZero m (vvScale idx₀.val) (wordOfFin wBits H) (wordOfFin m y) = true)).card = 1
              then 1 else 0) +
            (if (S.filter (fun y =>
              affineHashZero m (vvScale idx₀.val) (wordOfFin wBits H) (wordOfFin m y) = true)).card ≠ 1
              then 1 else 0) = 1 := by
          intro H; by_cases h : (S.filter (fun y =>
              affineHashZero m (vvScale idx₀.val) (wordOfFin wBits H) (wordOfFin m y) = true)).card = 1 <;>
            simp [h]
        simp_rw [h1]; simp
      have hidx' : 2 ^ wBits ≤ 8 * (Finset.univ.filter (fun H : Fin (2 ^ wBits) =>
          (S.filter (fun y =>
            affineHashZero m (vvScale idx₀.val) (wordOfFin wBits H) (wordOfFin m y) = true)).card = 1)).card :=
        hidx₀
      omega
    -- Keep only the `6 * q` trials belonging to the good scale `idx₀`.
    let goodJ : Fin (6 * q) → Fin N := fun r =>
      ⟨idx₀.val * (6 * q) + r.val, by
        have h1 : idx₀.val + 1 ≤ m + 1 := idx₀.isLt
        have h2 : (idx₀.val + 1) * (6 * q) ≤ (m + 1) * (6 * q) := Nat.mul_le_mul_right _ h1
        rw [Nat.add_mul, Nat.one_mul] at h2
        have hr := r.isLt
        omega⟩
    have hgoodJ_div : ∀ r : Fin (6 * q), (goodJ r).val / (6 * q) = idx₀.val := by
      intro r
      simp only [goodJ]
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    have hsub : (Finset.univ.filter (fun tup : Fin N → Fin (2 ^ wBits) =>
        ∀ j : Fin N,
          (S.filter (fun y =>
            affineHashZero m (vvScale (j.val / (6 * q))) (wordOfFin wBits (tup j))
              (wordOfFin m y) = true)).card ≠ 1)).card ≤
      (Finset.univ.filter (fun tup : Fin N → Fin (2 ^ wBits) =>
        ∀ j : Fin N, j.val / (6 * q) = idx₀.val →
          (S.filter (fun y =>
            affineHashZero m (vvScale idx₀.val) (wordOfFin wBits (tup j))
              (wordOfFin m y) = true)).card ≠ 1)).card := by
      refine Finset.card_le_card fun tup htup => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htup ⊢
      intro j hj
      simpa [hj] using htup j
    have hprod_card : (Finset.univ.filter (fun tup : Fin N → Fin (2 ^ wBits) =>
        ∀ j : Fin N, j.val / (6 * q) = idx₀.val →
          (S.filter (fun y =>
            affineHashZero m (vvScale idx₀.val) (wordOfFin wBits (tup j))
              (wordOfFin m y) = true)).card ≠ 1)).card =
      ∏ j : Fin N,
        if j.val / (6 * q) = idx₀.val then failCount else 2 ^ wBits := by
      rw [Finset.card_filter]
      have hfactor : ∀ j : Fin N,
          (if j.val / (6 * q) = idx₀.val then failCount else 2 ^ wBits) =
          ∑ H : Fin (2 ^ wBits),
            if (j.val / (6 * q) = idx₀.val →
              (S.filter (fun y =>
                affineHashZero m (vvScale idx₀.val) (wordOfFin wBits H) (wordOfFin m y) = true)).card ≠ 1)
            then 1 else 0 := by
        intro j
        by_cases hj : j.val / (6 * q) = idx₀.val
        · simp only [hj, ↓reduceIte, true_implies, failCount, Finset.card_filter]
        · simp [hj]
      simp_rw [hfactor]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun tup _ => ?_
      by_cases hall : ∀ j : Fin N, j.val / (6 * q) = idx₀.val →
          (S.filter (fun y =>
            affineHashZero m (vvScale idx₀.val) (wordOfFin wBits (tup j))
              (wordOfFin m y) = true)).card ≠ 1
      · rw [ite_eq_left_iff.mpr (fun h => (h hall).elim)]
        symm; exact Finset.prod_eq_one fun j _ => ite_eq_left_iff.mpr (fun h => (h (hall j)).elim)
      · rw [ite_eq_right_iff.mpr (fun h => (hall h).elim)]
        rcases Classical.not_forall.mp hall with ⟨j₀, hj₀⟩
        symm; exact Finset.prod_eq_zero (Finset.mem_univ j₀)
          (ite_eq_right_iff.mpr (fun h => (hj₀ h).elim))
    have hcount_idx : (Finset.univ.filter (fun j : Fin N => j.val / (6 * q) = idx₀.val)).card = 6 * q := by
      refine Finset.card_bij (fun j hj => (⟨j.val % (6 * q), Nat.mod_lt _ (by omega)⟩ : Fin (6 * q)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
      · intro a ha b hb heq
        have ha' : a.val / (6 * q) = idx₀.val := (Finset.mem_filter.mp ha).2
        have hb' : b.val / (6 * q) = idx₀.val := (Finset.mem_filter.mp hb).2
        have hmod : a.val % (6 * q) = b.val % (6 * q) := Fin.mk.inj heq
        have hda := Nat.div_add_mod a.val (6 * q)
        have hdb := Nat.div_add_mod b.val (6 * q)
        rw [ha'] at hda; rw [hb'] at hdb
        exact Fin.ext (by omega)
      · intro r _
        refine ⟨goodJ r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgoodJ_div r⟩, ?_⟩
        ext; dsimp only [goodJ]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hprod_eval : (∏ j : Fin N, if j.val / (6 * q) = idx₀.val then failCount else 2 ^ wBits) =
        failCount ^ (6 * q) * (2 ^ wBits) ^ (N - 6 * q) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun j : Fin N => j.val / (6 * q) = idx₀.val)]
      have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin N => j.val / (6 * q) = idx₀.val),
          if j.val / (6 * q) = idx₀.val then failCount else 2 ^ wBits) = failCount ^ (6 * q) := by
        calc
          _ = ∏ _j ∈ Finset.univ.filter (fun j : Fin N => j.val / (6 * q) = idx₀.val), failCount :=
            Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
          _ = failCount ^ (6 * q) := by rw [Finset.prod_const, hcount_idx]
      have hnot_card : (Finset.univ.filter (fun j : Fin N => ¬j.val / (6 * q) = idx₀.val)).card =
          N - 6 * q := by
        have hpart : (Finset.univ.filter (fun j : Fin N => j.val / (6 * q) = idx₀.val)).card +
            (Finset.univ.filter (fun j : Fin N => ¬j.val / (6 * q) = idx₀.val)).card = N := by
          rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
          have h1' : ∀ j : Fin N, (if j.val / (6 * q) = idx₀.val then 1 else 0) +
              (if ¬j.val / (6 * q) = idx₀.val then 1 else 0) = 1 := by
            intro j; by_cases h : j.val / (6 * q) = idx₀.val <;> simp [h]
          simp_rw [h1']; simp
        omega
      have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin N => ¬j.val / (6 * q) = idx₀.val),
          if j.val / (6 * q) = idx₀.val then failCount else 2 ^ wBits) = (2 ^ wBits) ^ (N - 6 * q) := by
        calc
          _ = ∏ _j ∈ Finset.univ.filter (fun j : Fin N => ¬j.val / (6 * q) = idx₀.val), 2 ^ wBits :=
            Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
          _ = (2 ^ wBits) ^ (N - 6 * q) := by rw [Finset.prod_const, hnot_card]
      rw [h1, h2]
    have h78 : 2 ^ q * 7 ^ (6 * q) ≤ 8 ^ (6 * q) := by
      have hbase : 2 * 7 ^ 6 ≤ 8 ^ 6 := by decide
      have hpow := Nat.pow_le_pow_left hbase q
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
      exact hpow
    have h6q_le : 6 * q ≤ N := by
      simp only [N]; nlinarith
    have h8_step : 8 ^ (6 * q) * (2 ^ q * (failCount ^ (6 * q) * (2 ^ wBits) ^ (N - 6 * q))) ≤
        8 ^ (6 * q) * (2 ^ wBits) ^ N := by
      have hpowN : (2 ^ wBits) ^ N = (2 ^ wBits) ^ (6 * q) * (2 ^ wBits) ^ (N - 6 * q) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le h6q_le]
      rw [hpowN]
      calc
        8 ^ (6 * q) * (2 ^ q * (failCount ^ (6 * q) * (2 ^ wBits) ^ (N - 6 * q)))
            = 2 ^ q * ((8 * failCount) ^ (6 * q) * (2 ^ wBits) ^ (N - 6 * q)) := by
                rw [Nat.mul_pow]; ring
        _ ≤ 2 ^ q * ((7 * 2 ^ wBits) ^ (6 * q) * (2 ^ wBits) ^ (N - 6 * q)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hfail8 _))
        _ = (2 ^ q * 7 ^ (6 * q)) * ((2 ^ wBits) ^ (6 * q) * (2 ^ wBits) ^ (N - 6 * q)) := by
            rw [Nat.mul_pow]; ring
        _ ≤ 8 ^ (6 * q) * ((2 ^ wBits) ^ (6 * q) * (2 ^ wBits) ^ (N - 6 * q)) :=
            Nat.mul_le_mul_right _ h78
    have hbound := Nat.le_of_mul_le_mul_left h8_step (by positivity)
    calc
      2 ^ q * _ ≤ 2 ^ q * (failCount ^ (6 * q) * (2 ^ wBits) ^ (N - 6 * q)) := by
        rw [← hprod_eval, ← hprod_card]; exact Nat.mul_le_mul_left _ hsub
      _ ≤ (2 ^ wBits) ^ N := hbound

/-! ## Section 3: Engine 1 — Unified `PH ⊆ BP·Mod_p P` for Every Prime `p` -/

private theorem int_modEq_finset_sum {ι : Type _} (s : Finset ι) (f g : ι → Int) (m : Int)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact (h a (Finset.mem_cons_self _ _)).add
        (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

private theorem int_modEq_finset_prod {ι : Type _} (s : Finset ι) (f g : ι → Int) (m : Int)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    ∏ i ∈ s, f i ≡ ∏ i ∈ s, g i [ZMOD m] := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact (h a (Finset.mem_cons_self _ _)).mul
        (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

/-- Pure-`Nat` nested-grid Valiant–Vazirani isolation over `Fin (m + 1) × Fin (6 * q)` trials,
derived directly from `vv_multi_trial_isolation_exp` via the grid bijection `(idx, r) ↦ idx * (6 * q) + r`. -/
theorem vv_grid_isolation_exp (m q : Nat) (S : Finset (Fin (2 ^ m))) (hS : S.Nonempty) :
    let wBits := (m + 1) * (m + 1)
    let N := (m + 1) * (6 * q)
    2 ^ q * (Finset.univ.filter (fun H : Fin (2 ^ (N * wBits)) =>
      ∀ (idx : Fin (m + 1)) (r : Fin (6 * q)),
        let j := idx.val * (6 * q) + r.val
        (S.filter (fun y =>
          affineHashZero m (vvScale idx.val)
            (sliceChunk (unaryWord j) (unaryWord wBits) (wordOfFin (N * wBits) H))
            (wordOfFin m y) = true)).card ≠ 1)).card ≤ 2 ^ (N * wBits) := by
  intro wBits N
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · simp only [N, Nat.mul_zero, Nat.zero_mul, pow_zero, one_mul]
    exact le_trans (Finset.card_le_univ _) (by simp)
  · let e := tupleFinEquiv N wBits
    have hbij : (Finset.univ.filter (fun H : Fin (2 ^ (N * wBits)) =>
        ∀ (idx : Fin (m + 1)) (r : Fin (6 * q)),
          let j := idx.val * (6 * q) + r.val
          (S.filter (fun y =>
            affineHashZero m (vvScale idx.val)
              (sliceChunk (unaryWord j) (unaryWord wBits) (wordOfFin (N * wBits) H))
              (wordOfFin m y) = true)).card ≠ 1)).card =
      (Finset.univ.filter (fun tup : Fin N → Fin (2 ^ wBits) =>
        ∀ j : Fin N,
          (S.filter (fun y =>
            affineHashZero m (vvScale (j.val / (6 * q))) (wordOfFin wBits (tup j))
              (wordOfFin m y) = true)).card ≠ 1)).card := by
      refine Finset.card_bij (fun H _ => e.symm H) ?_ ?_ ?_
      · intro H hH
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
        intro j
        have hidx_lt : j.val / (6 * q) < m + 1 := Nat.div_lt_of_lt_mul (by
          have hj := j.isLt; simp only [N] at hj; rw [Nat.mul_comm]; exact hj)
        let idx : Fin (m + 1) := ⟨j.val / (6 * q), hidx_lt⟩
        let r : Fin (6 * q) := ⟨j.val % (6 * q), Nat.mod_lt _ (by omega)⟩
        have hj_eq : idx.val * (6 * q) + r.val = j.val := by
          dsimp only [idx, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod j.val (6 * q)
        have hsc : sliceChunk (unaryWord j.val) (unaryWord wBits) (wordOfFin (N * wBits) H) =
            wordOfFin wBits (e.symm H j) := by
          have hinv : e (e.symm H) = H := e.apply_symm_apply H
          have h := sliceChunk_tupleFinEquiv N wBits (e.symm H) j
          rw [← h]; congr 2; exact hinv.symm
        simpa [hj_eq, hsc] using hH idx r
      · intro _ _ _ _ h; exact e.symm.injective h
      · intro tup htup
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htup
        refine ⟨e tup, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply tup⟩
        intro idx r
        have hj_lt : idx.val * (6 * q) + r.val < N := by
          have h1 : (idx.val + 1) * (6 * q) ≤ (m + 1) * (6 * q) := Nat.mul_le_mul_right _ idx.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1
          have hr := r.isLt
          simp only [N]; omega
        let j : Fin N := ⟨idx.val * (6 * q) + r.val, hj_lt⟩
        have hdiv : j.val / (6 * q) = idx.val := by
          dsimp only [j]
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.isLt, Nat.add_zero]
        have hsc : sliceChunk (unaryWord j.val) (unaryWord wBits) (wordOfFin (N * wBits) (e tup)) =
            wordOfFin wBits (tup j) := sliceChunk_tupleFinEquiv N wBits tup j
        simpa [j, hdiv, hsc] using htup j
    rw [hbij]
    have hmain := vv_multi_trial_isolation_exp m q S hS
    have hpow : (2 ^ wBits) ^ N = 2 ^ (N * wBits) := by rw [← Nat.pow_mul, Nat.mul_comm]
    dsimp only at hmain
    exact le_trans hmain (le_of_eq hpow)

/-- Polynomial bit-width `(m + 1) * (6 * q) * ((m + 1) * (m + 1))` for `(m + 1) * (6 * q)`
uniform `(m + 1) × (m + 1)` affine `GF(2)` hash matrices. -/
def vvGridBitsExpr (m q : PolyExpr) : PolyExpr :=
  let m1 : PolyExpr := .add m (.const 1)
  .mul (.mul m1 (.mul (.const 6) q)) (.mul m1 m1)

/-- Evaluation of `vvGridBitsExpr`. -/
@[simp]
theorem vvGridBitsExpr_eval (m q : PolyExpr) (n : Nat) :
    (vvGridBitsExpr m q).eval n =
      ((m.eval n + 1) * (6 * q.eval n)) * ((m.eval n + 1) * (m.eval n + 1)) := by
  simp [vvGridBitsExpr, PolyExpr.eval]

private theorem gapP_poly_sum_proj {f : Word → Int} (hf : InGapP f)
    {proj : Word → Word} (hproj : CorePolyTimeFn proj) (hle : ∀ z : Word, (proj z).length ≤ z.length)
    (t : PolyExpr) :
    InGapP (fun z => ∑ i : Fin (t.eval (proj z).length), f (pairWord z (unaryWord i.val))) := by
  let pLt : Lang := fun p => !unaryLeW (unaryWord (t.eval (proj (fstWord p)).length)) (sndWord p)
  have hpLt : InP pLt :=
    core_notBool (core_unaryLeW (core_comp (core_polyExpr_unary t) (core_comp hproj core_fst)) core_snd)
  have hfPad : InGapP (fun p => if pLt p = true then f p else 0) := gapP_mul_inP hf hpLt
  rcases gapP_poly_sum hfPad t with ⟨a, b, ha, hb, hs⟩
  refine ⟨a, b, ha, hb, fun z => ?_⟩
  rw [← hs z]
  dsimp only
  have htl : t.eval (proj z).length ≤ t.eval z.length := t.eval_mono (hle z)
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (t.eval z.length) => i.val < t.eval (proj z).length)]
  have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin (t.eval z.length) => ¬i.val < t.eval (proj z).length),
      if pLt (pairWord z (unaryWord i.val)) = true then f (pairWord z (unaryWord i.val)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hge : t.eval (proj z).length ≤ i.val := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
    simp [pLt, fstWord_pairWord, sndWord_pairWord, unaryLeW_eq, unaryWord_length, hge]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
  · intro i _
    exact ⟨⟨i.val, lt_of_lt_of_le i.isLt htl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
  · intro i hi
    have hnot : ¬(t.eval (proj z).length ≤ i.val) := Nat.not_le.mpr (Finset.mem_filter.mp hi).2
    simp [pLt, fstWord_pairWord, sndWord_pairWord, unaryLeW_eq, unaryWord_length, hnot]

private theorem gapP_poly_prod_proj {f : Word → Int} (hf : InGapP f)
    {proj : Word → Word} (hproj : CorePolyTimeFn proj) (hle : ∀ z : Word, (proj z).length ≤ z.length)
    (t : PolyExpr) :
    InGapP (fun z => ∏ i : Fin (t.eval (proj z).length), f (pairWord z (unaryWord i.val))) := by
  let pGe : Lang := fun p => unaryLeW (unaryWord (t.eval (proj (fstWord p)).length)) (sndWord p)
  have hpGe : InP pGe :=
    core_unaryLeW (core_comp (core_polyExpr_unary t) (core_comp hproj core_fst)) core_snd
  let fPad : Word → Int := fun p =>
    (if pGe p = true then 1 else 0) + (if (!pGe p) = true then f p else 0)
  have hfPad : InGapP fPad :=
    gapP_add (gapP_mul_inP (gapP_const 1) hpGe) (gapP_mul_inP hf (inP_compl hpGe))
  rcases gapP_poly_prod hfPad t with ⟨a, b, ha, hb, hs⟩
  refine ⟨a, b, ha, hb, fun z => ?_⟩
  rw [← hs z]
  dsimp only
  have htl : t.eval (proj z).length ≤ t.eval z.length := t.eval_mono (hle z)
  symm
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i : Fin (t.eval z.length) => i.val < t.eval (proj z).length)]
  have hone : (∏ i ∈ Finset.univ.filter (fun i : Fin (t.eval z.length) => ¬i.val < t.eval (proj z).length),
      fPad (pairWord z (unaryWord i.val))) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hge : t.eval (proj z).length ≤ i.val := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
    simp [fPad, pGe, fstWord_pairWord, sndWord_pairWord, unaryLeW_eq, unaryWord_length, hge]
  rw [hone, mul_one]
  refine Finset.prod_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
  · intro i _
    exact ⟨⟨i.val, lt_of_lt_of_le i.isLt htl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
  · intro i hi
    have hnot : ¬(t.eval (proj z).length ≤ i.val) := Nat.not_le.mpr (Finset.mem_filter.mp hi).2
    simp [fPad, pGe, fstWord_pairWord, sndWord_pairWord, unaryLeW_eq, unaryWord_length, hnot]

private theorem gapP_exp_sum_proj {f : Word → Int} (hf : InGapP f)
    {proj : Word → Word} (hproj : CorePolyTimeFn proj) (hle : ∀ z : Word, (proj z).length ≤ z.length)
    (m : PolyExpr) :
    InGapP (fun z => ∑ y : Fin (2 ^ m.eval (proj z).length),
      f (pairWord z (wordOfFin (m.eval (proj z).length) y))) := by
  let pPad : Lang := fun p =>
    allFalse (dropUnaryW (unaryWord (m.eval (proj (fstWord p)).length)) (sndWord p))
  have hpPad : InP pPad :=
    core_allFalse (core_dropUnaryW (core_comp (core_polyExpr_unary m) (core_comp hproj core_fst)) core_snd)
  let tr : Word → Word := fun p =>
    pairWord (fstWord p) (takeUnaryW (unaryWord (m.eval (proj (fstWord p)).length)) (sndWord p))
  have htr : CorePolyTimeFn tr :=
    core_pair core_fst (core_takeUnaryW (core_comp (core_polyExpr_unary m) (core_comp hproj core_fst)) core_snd)
  have hfPad : InGapP (fun p => if pPad p = true then f (tr p) else 0) :=
    gapP_mul_inP (gapP_pullback hf htr) hpPad
  rcases gapP_exp_sum hfPad m with ⟨a, b, ha, hb, hs⟩
  refine ⟨a, b, ha, hb, fun z => ?_⟩
  rw [← hs z]
  dsimp only
  have hml : m.eval (proj z).length ≤ m.eval z.length := m.eval_mono (hle z)
  have hQ : m.eval (proj z).length + (m.eval z.length - m.eval (proj z).length) = m.eval z.length :=
    Nat.add_sub_of_le hml
  let e := (joinFinEquiv (m.eval (proj z).length) (m.eval z.length - m.eval (proj z).length)).trans
    (finCongr (congrArg (2 ^ ·) hQ))
  have hword : ∀ p, wordOfFin (m.eval z.length) (e p) =
      wordOfFin (m.eval (proj z).length) p.1 ++
        wordOfFin (m.eval z.length - m.eval (proj z).length) p.2 := by
    intro ⟨u, v⟩
    simp only [e, Equiv.trans_apply, joinFinEquiv, Equiv.coe_fn_mk]
    rw [wordOfFin_finCongr hQ, wordOfFin_joinFin]
  symm
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hall0 : ∀ v : Fin (2 ^ (m.eval z.length - m.eval (proj z).length)),
      allFalse (wordOfFin (m.eval z.length - m.eval (proj z).length) v) = true ↔ v.val = 0 := by
    intro v
    have h0 : wordOfFin (m.eval z.length - m.eval (proj z).length) ⟨0, Nat.two_pow_pos _⟩ =
        List.replicate (m.eval z.length - m.eval (proj z).length) false := by
      have hl : ∀ k : Nat, wordOfFin k ⟨0, Nat.two_pow_pos k⟩ = List.replicate k false := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
            simp only [wordOfFin, Nat.zero_mod, zero_ne_one, decide_false, Nat.zero_div,
              List.replicate_succ]
            exact congrArg (false :: ·) ih
      exact hl _
    constructor
    · intro haf
      let wv := wordOfFin (m.eval z.length - m.eval (proj z).length) v
      have hrep : wv = List.replicate (m.eval z.length - m.eval (proj z).length) false := by
        have hlen : wv.length = m.eval z.length - m.eval (proj z).length := wordOfFin_length _ _
        rw [← hlen]
        exact (allFalse_eq_true_iff wv).mp haf
      have hv0 : v = ⟨0, Nat.two_pow_pos _⟩ := wordOfFin_injective _ (hrep.trans h0.symm)
      exact congrArg Fin.val hv0
    · intro hv0
      have hv : v = ⟨0, Nat.two_pow_pos _⟩ := Fin.ext hv0
      rw [hv, h0, allFalse_eq_true_iff]
      simp
  have hterm : ∀ v : Fin (2 ^ (m.eval z.length - m.eval (proj z).length)),
      (if pPad (pairWord z (wordOfFin (m.eval z.length) (e (y, v)))) = true then
          f (tr (pairWord z (wordOfFin (m.eval z.length) (e (y, v))))) else 0) =
      if v = ⟨0, Nat.two_pow_pos _⟩ then
        f (pairWord z (wordOfFin (m.eval (proj z).length) y)) else 0 := by
    intro v
    have hdrop : dropUnaryW (unaryWord (m.eval (proj z).length)) (wordOfFin (m.eval z.length) (e (y, v))) =
        wordOfFin (m.eval z.length - m.eval (proj z).length) v := by
      rw [dropUnaryW_eq, unaryWord_length, hword (y, v), List.drop_left' (wordOfFin_length _ _)]
    have htake : takeUnaryW (unaryWord (m.eval (proj z).length)) (wordOfFin (m.eval z.length) (e (y, v))) =
        wordOfFin (m.eval (proj z).length) y := by
      rw [takeUnaryW_eq, unaryWord_length, hword (y, v), List.take_left' (wordOfFin_length _ _)]
    have hpEq : pPad (pairWord z (wordOfFin (m.eval z.length) (e (y, v)))) =
        allFalse (wordOfFin (m.eval z.length - m.eval (proj z).length) v) := by
      dsimp only [pPad]; rw [fstWord_pairWord, sndWord_pairWord, hdrop]
    have htrEq : tr (pairWord z (wordOfFin (m.eval z.length) (e (y, v)))) =
        pairWord z (wordOfFin (m.eval (proj z).length) y) := by
      dsimp only [tr]; rw [fstWord_pairWord, sndWord_pairWord, htake]
    rw [hpEq, htrEq]
    by_cases hv : v = ⟨0, Nat.two_pow_pos _⟩
    · have haf : allFalse (wordOfFin (m.eval z.length - m.eval (proj z).length) v) = true :=
        (hall0 v).mpr (congrArg Fin.val hv)
      simp only [haf, ↓reduceIte]
      simp only [hv, ↓reduceIte]
    · have haf : allFalse (wordOfFin (m.eval z.length - m.eval (proj z).length) v) = false :=
        Bool.eq_false_iff.mpr fun h => hv (Fin.ext ((hall0 v).mp h))
      simp only [haf, Bool.false_eq_true, ↓reduceIte]
      simp only [hv, ↓reduceIte]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ (⟨0, Nat.two_pow_pos _⟩ :
    Fin (2 ^ (m.eval z.length - m.eval (proj z).length)))]
  simp

private theorem gapP_vv_trial_sum
    (m q : PolyExpr) {f : Word → Int} (hf : InGapP f)
    {xOf HOf : Word → Word} (hxOf : CorePolyTimeFn xOf) (hHOf : CorePolyTimeFn HOf)
    (hxLe : ∀ z : Word, (xOf z).length ≤ z.length) :
    InGapP (fun zIR =>
      let zI := fstWord zIR
      let rU := sndWord zIR
      let z := fstWord zI
      let idxU := sndWord zI
      let n := (xOf z).length
      let mVal := m.eval n
      let qVal := q.eval n
      let wBits := (mVal + 1) * (mVal + 1)
      let kW := if idxU.isEmpty then [] else true :: idxU
      let jU := unaryWord (idxU.length * (6 * qVal) + rU.length)
      ∑ y : Fin (2 ^ mVal),
        if unaryLeW kW (unaryWord (mVal + 1)) = true ∧
            affineHashZero mVal kW.length (sliceChunk jU (unaryWord wBits) (HOf z))
              (wordOfFin mVal y) = true
        then f (pairWord z (wordOfFin mVal y)) else 0) := by
  let m1 : PolyExpr := .add m (.const 1)
  let q6 : PolyExpr := .mul (.const 6) q
  let wExpr : PolyExpr := .mul m1 m1
  let hashPred : Lang := fun u =>
    let zIR := fstWord u
    let yW := sndWord u
    let zI := fstWord zIR
    let rU := sndWord zIR
    let z := fstWord zI
    let idxU := sndWord zI
    let n := (xOf z).length
    let mVal := m.eval n
    let qVal := q.eval n
    let wBits := (mVal + 1) * (mVal + 1)
    let kW := if idxU.isEmpty then [] else true :: idxU
    let jU := unaryWord (idxU.length * (6 * qVal) + rU.length)
    unaryLeW kW (unaryWord (mVal + 1)) &&
      affineHashZero mVal kW.length (sliceChunk jU (unaryWord wBits) (HOf z)) yW
  have hhashPred : InP hashPred := by
    have hzIR := core_fst
    have hyW := core_snd
    have hzI := core_fst_of hzIR
    have hrU := core_snd_of hzIR
    have hz := core_fst_of hzI
    have hidxU := core_snd_of hzI
    have hx := core_comp hxOf hz
    have hmU := core_comp (core_polyExpr_unary m) hx
    have hm1U : CorePolyTimeFn (fun u => unaryWord (m.eval (xOf (fstWord (fstWord (fstWord u)))).length + 1)) :=
      (core_consBit_of hmU true).of_eq fun _ => by simp [unaryWord, List.replicate_succ]
    have hq6U := core_comp (core_polyExpr_unary q6) hx
    have hwU := core_comp (core_polyExpr_unary wExpr) hx
    have hkW : CorePolyTimeFn (fun u =>
        let idxU := sndWord (fstWord (fstWord u))
        if idxU.isEmpty then [] else true :: idxU) :=
      core_iteBool (core_isNil_of hidxU) (core_const []) (core_consBit_of hidxU true)
    have hrUnary : CorePolyTimeFn (fun u => unaryWord (sndWord (fstWord u)).length) :=
      (core_unaryLenMul hrU (core_const [true])).of_eq fun _ => by simp [unaryWord]
    have hjU : CorePolyTimeFn (fun u =>
        unaryWord ((sndWord (fstWord (fstWord u))).length *
          (6 * q.eval (xOf (fstWord (fstWord (fstWord u)))).length) +
          (sndWord (fstWord u)).length)) :=
      (core_append (core_unaryLenMul hidxU hq6U) hrUnary).of_eq fun u => by
        simp only [unaryWord, List.length_replicate, q6, PolyExpr.eval, List.replicate_add]
    have hchunk := core_sliceChunk hjU hwU (core_comp hHOf hz)
    let rowOk : Word → Word → Bool := fun u rowIdx =>
      let zIR := fstWord u
      let yW := sndWord u
      let zI := fstWord zIR
      let rU := sndWord zIR
      let z := fstWord zI
      let idxU := sndWord zI
      let n := (xOf z).length
      let mVal := m.eval n
      let qVal := q.eval n
      let wBits := (mVal + 1) * (mVal + 1)
      let kW := if idxU.isEmpty then [] else true :: idxU
      let jU := unaryWord (idxU.length * (6 * qVal) + rU.length)
      if unaryLeW kW rowIdx then true
      else !affineBit (sliceChunk rowIdx (unaryWord (mVal + 1))
        (sliceChunk jU (unaryWord wBits) (HOf z))) yW
    have hrowOk : CorePolyTimeFn (fun p => [rowOk (fstWord p) (sndWord p)]) := by
      have hu := core_fst
      have hrowIdx := core_snd
      have hkW' := core_comp hkW hu
      have hm1U' := core_comp hm1U hu
      have hchunk' := core_comp hchunk hu
      have hyW' := core_comp hyW hu
      exact (core_iteBool (core_unaryLeW hkW' hrowIdx) (core_const [true])
        (core_notBool (core_affineBit (core_sliceChunk hrowIdx hm1U' hchunk') hyW'))).of_eq fun p => by
          dsimp only [rowOk]; split_ifs <;> rfl
    have hAllRows := core_forall_fin_poly m1 hrowOk
    have hGuard := core_unaryLeW hkW hm1U
    exact (core_andBool hGuard hAllRows).of_eq fun u => by
      congr 1
      dsimp only [hashPred]
      let z := fstWord (fstWord (fstWord u))
      let idxU := sndWord (fstWord (fstWord u))
      let kW := if idxU.isEmpty then [] else true :: idxU
      have hleM : m.eval (xOf z).length + 1 ≤ m1.eval u.length := by
        have h1 : (xOf z).length ≤ u.length :=
          le_trans (hxLe _) (le_trans (fstWord_length_le _) (le_trans (fstWord_length_le _) (fstWord_length_le _)))
        have h2 := m.eval_mono h1
        simp only [m1, PolyExpr.eval]; omega
      by_cases hle : kW.length ≤ m.eval (xOf z).length + 1
      · have hg1 : unaryLeW kW (unaryWord (m.eval (xOf z).length + 1)) = true := by
          simp [unaryLeW_eq, unaryWord_length, hle]
        change (unaryLeW kW (unaryWord (m.eval (xOf z).length + 1)) && _) =
          (unaryLeW kW (unaryWord (m.eval (xOf z).length + 1)) && _)
        rw [hg1, Bool.true_and, Bool.true_and]
        refine Bool.eq_iff_iff.mpr ?_
        simp only [affineHashZero, decide_eq_true_eq]
        constructor
        · intro hall j
          have hj := hall ⟨j.val, lt_of_lt_of_le j.isLt (le_trans hle hleM)⟩
          have hnot : ¬(kW.length ≤ j.val) := Nat.not_le.mpr j.isLt
          dsimp only [rowOk] at hj
          change (if unaryLeW kW (unaryWord j.val) = true then true else _) = true at hj
          simp only [unaryLeW_eq, unaryWord_length, hnot, decide_false, Bool.false_eq_true,
            ↓reduceIte, Bool.not_eq_true'] at hj
          exact hj
        · intro hall j
          dsimp only [rowOk]
          change (if unaryLeW kW (unaryWord j.val) = true then true else _) = true
          by_cases hlt : j.val < kW.length
          · have hnot : ¬(kW.length ≤ j.val) := Nat.not_le.mpr hlt
            simp only [unaryLeW_eq, unaryWord_length, hnot, decide_false, Bool.false_eq_true,
              ↓reduceIte, Bool.not_eq_true']
            exact hall ⟨j.val, hlt⟩
          · have hge : kW.length ≤ j.val := Nat.le_of_not_lt hlt
            simp [unaryLeW_eq, unaryWord_length, hge]
      · have hg0 : unaryLeW kW (unaryWord (m.eval (xOf z).length + 1)) = false := by
          simp [unaryLeW_eq, unaryWord_length, hle]
        change (unaryLeW kW (unaryWord (m.eval (xOf z).length + 1)) && _) =
          (unaryLeW kW (unaryWord (m.eval (xOf z).length + 1)) && _)
        rw [hg0, Bool.false_and, Bool.false_and]
  have hfPull : InGapP (fun u => f (pairWord (fstWord (fstWord (fstWord u))) (sndWord u))) :=
    gapP_pullback hf (core_pair (core_fst_of (core_fst_of core_fst)) core_snd)
  have hfMasked := gapP_mul_inP hfPull hhashPred
  let projX : Word → Word := fun zIR => xOf (fstWord (fstWord zIR))
  have hprojX : CorePolyTimeFn projX := core_comp hxOf (core_fst_of core_fst)
  have hprojLe : ∀ zIR : Word, (projX zIR).length ≤ zIR.length := fun zIR =>
    le_trans (hxLe _) (le_trans (fstWord_length_le _) (fstWord_length_le _))
  rcases gapP_exp_sum_proj hfMasked hprojX hprojLe m with ⟨a, b, ha, hb, hs⟩
  refine ⟨a, b, ha, hb, fun zIR => ?_⟩
  rw [← hs zIR]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [hashPred, projX, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true]

private theorem vvScale_eq_cond_len (idx : Nat) :
    (if (unaryWord idx).isEmpty then ([] : Word) else true :: unaryWord idx).length = vvScale idx := by
  cases idx with
  | zero => simp [unaryWord, vvScale]
  | succ k => simp [unaryWord, List.replicate_succ, vvScale]

/-- `GapP` closure for the nested Valiant–Vazirani isolated product polynomial
`1 - ∏_{idx < m + 1} ∏_{r < 6 * q} (1 - ∑_{h = 0} f)`. -/
theorem gapP_vv_isolated_product
    (m q : PolyExpr) {f : Word → Int} (hf : InGapP f)
    {xOf HOf : Word → Word} (hxOf : CorePolyTimeFn xOf) (hHOf : CorePolyTimeFn HOf)
    (hxLe : ∀ z : Word, (xOf z).length ≤ z.length) :
    InGapP (fun z =>
      let n := (xOf z).length
      let mVal := m.eval n
      let qVal := q.eval n
      let wBits := (mVal + 1) * (mVal + 1)
      1 - ∏ idx : Fin (mVal + 1), ∏ r : Fin (6 * qVal),
        (1 - ∑ y : Fin (2 ^ mVal),
          if affineHashZero mVal (vvScale idx.val)
              (sliceChunk (unaryWord (idx.val * (6 * qVal) + r.val)) (unaryWord wBits) (HOf z))
              (wordOfFin mVal y) = true
          then f (pairWord z (wordOfFin mVal y)) else 0)) := by
  have hTrial := gapP_vv_trial_sum m q hf hxOf hHOf hxLe
  have hOneMinus := gapP_sub (gapP_const 1) hTrial
  have hInner := gapP_poly_prod_proj hOneMinus (core_comp hxOf core_fst)
    (fun zI => le_trans (hxLe _) (fstWord_length_le _)) (.mul (.const 6) q)
  have hOuter := gapP_poly_prod_proj hInner hxOf hxLe (.add m (.const 1))
  rcases gapP_sub (gapP_const 1) hOuter with ⟨a, b, ha, hb, hs⟩
  refine ⟨a, b, ha, hb, fun z => ?_⟩
  rw [← hs z]
  dsimp only [PolyExpr.eval]
  congr 1
  refine Finset.prod_congr rfl fun idx _ => ?_
  have hfz : fstWord (pairWord z (unaryWord idx.val)) = z := fstWord_pairWord _ _
  have hgen : ∀ zI : Word, fstWord zI = z → sndWord zI = unaryWord idx.val →
      (∏ r : Fin (6 * q.eval (xOf z).length),
        (1 - ∑ y : Fin (2 ^ m.eval (xOf z).length),
          if affineHashZero (m.eval (xOf z).length) (vvScale idx.val)
              (sliceChunk (unaryWord (idx.val * (6 * q.eval (xOf z).length) + r.val))
                (unaryWord ((m.eval (xOf z).length + 1) * (m.eval (xOf z).length + 1))) (HOf z))
              (wordOfFin (m.eval (xOf z).length) y) = true
          then f (pairWord z (wordOfFin (m.eval (xOf z).length) y)) else 0)) =
      ∏ r : Fin (6 * q.eval (xOf (fstWord zI)).length),
        (1 - ∑ y : Fin (2 ^ m.eval (xOf (fstWord (fstWord (pairWord zI (unaryWord r.val))))).length),
          if unaryLeW (if (sndWord (fstWord (pairWord zI (unaryWord r.val)))).isEmpty then []
                else true :: sndWord (fstWord (pairWord zI (unaryWord r.val))))
                (unaryWord (m.eval (xOf (fstWord (fstWord (pairWord zI (unaryWord r.val))))).length + 1)) = true ∧
              affineHashZero (m.eval (xOf (fstWord (fstWord (pairWord zI (unaryWord r.val))))).length)
                (if (sndWord (fstWord (pairWord zI (unaryWord r.val)))).isEmpty then []
                  else true :: sndWord (fstWord (pairWord zI (unaryWord r.val)))).length
                (sliceChunk (unaryWord ((sndWord (fstWord (pairWord zI (unaryWord r.val)))).length *
                  (6 * q.eval (xOf (fstWord (fstWord (pairWord zI (unaryWord r.val))))).length) +
                  (sndWord (pairWord zI (unaryWord r.val))).length))
                  (unaryWord ((m.eval (xOf (fstWord (fstWord (pairWord zI (unaryWord r.val))))).length + 1) *
                    (m.eval (xOf (fstWord (fstWord (pairWord zI (unaryWord r.val))))).length + 1)))
                  (HOf (fstWord (fstWord (pairWord zI (unaryWord r.val))))))
                (wordOfFin (m.eval (xOf (fstWord (fstWord (pairWord zI (unaryWord r.val))))).length) y) = true
          then f (pairWord (fstWord (fstWord (pairWord zI (unaryWord r.val))))
            (wordOfFin (m.eval (xOf (fstWord (fstWord (pairWord zI (unaryWord r.val))))).length) y)) else 0) := by
    intro zI h1 h2
    have hqeq : 6 * q.eval (xOf z).length = 6 * q.eval (xOf (fstWord zI)).length := by rw [h1]
    have hprod_eq : ∀ (n1 n2 : Nat) (hn : n1 = n2) (F1 : Fin n1 → Int) (F2 : Fin n2 → Int),
        (∀ r : Fin n1, F1 r = F2 (finCongr hn r)) → ∏ r : Fin n1, F1 r = ∏ r : Fin n2, F2 r := by
      rintro n1 _ rfl F1 F2 hF; exact Finset.prod_congr rfl fun r _ => hF r
    refine hprod_eq _ _ hqeq _ _ fun r => ?_
    have hsum_eq : ∀ (n1 n2 : Nat) (hn : n1 = n2) (G1 : Fin (2 ^ n1) → Int) (G2 : Fin (2 ^ n2) → Int),
        (∀ y : Fin (2 ^ n1), G1 y = G2 (finCongr (congrArg (2 ^ ·) hn) y)) →
        ∑ y : Fin (2 ^ n1), G1 y = ∑ y : Fin (2 ^ n2), G2 y := by
      rintro n1 _ rfl G1 G2 hG; exact Finset.sum_congr rfl fun y _ => hG y
    have hmeq : m.eval (xOf z).length =
        m.eval (xOf (fstWord (fstWord (pairWord zI (unaryWord (finCongr hqeq r).val))))).length := by
      rw [fstWord_pairWord, h1]
    congr 1
    refine hsum_eq _ _ hmeq _ _ fun y => ?_
    rw [wordOfFin_finCongr hmeq]
    have hle : vvScale idx.val ≤ m.eval (xOf z).length + 1 := vvScale_le idx.isLt
    have hgu : unaryLeW (if (unaryWord idx.val).isEmpty then [] else true :: unaryWord idx.val)
        (unaryWord (m.eval (xOf z).length + 1)) = true := by
      rw [unaryLeW_eq, unaryWord_length, vvScale_eq_cond_len]; exact decide_eq_true hle
    simp only [finCongr_apply, Fin.val_cast, fstWord_pairWord, sndWord_pairWord, h1, h2,
      unaryWord_length, vvScale_eq_cond_len, hgu, true_and]
  exact hgen (pairWord z (unaryWord idx.val)) hfz (sndWord_pairWord _ _)

private theorem gapP_vv_isolated_sum_sq
    (m q : PolyExpr) {f : Word → Int} (hf : InGapP f)
    {xOf HOf : Word → Word} (hxOf : CorePolyTimeFn xOf) (hHOf : CorePolyTimeFn HOf)
    (hxLe : ∀ z : Word, (xOf z).length ≤ z.length) :
    InGapP (fun z =>
      let n := (xOf z).length
      let mVal := m.eval n
      let qVal := q.eval n
      let wBits := (mVal + 1) * (mVal + 1)
      ∑ idx : Fin (mVal + 1), ∑ r : Fin (6 * qVal),
        (∑ y : Fin (2 ^ mVal),
          if affineHashZero mVal (vvScale idx.val)
              (sliceChunk (unaryWord (idx.val * (6 * qVal) + r.val)) (unaryWord wBits) (HOf z))
              (wordOfFin mVal y) = true
          then f (pairWord z (wordOfFin mVal y)) else 0) ^ 2) := by
  have hTrial := gapP_vv_trial_sum m q hf hxOf hHOf hxLe
  have hSq := gapP_sq hTrial
  have hInner := gapP_poly_sum_proj hSq (core_comp hxOf core_fst)
    (fun zI => le_trans (hxLe _) (fstWord_length_le _)) (.mul (.const 6) q)
  rcases gapP_poly_sum_proj hInner hxOf hxLe (.add m (.const 1)) with ⟨a, b, ha, hb, hs⟩
  refine ⟨a, b, ha, hb, fun z => ?_⟩
  rw [← hs z]
  dsimp only [PolyExpr.eval]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have hfz : fstWord (pairWord z (unaryWord idx.val)) = z := fstWord_pairWord _ _
  have hgen : ∀ zI : Word, fstWord zI = z → sndWord zI = unaryWord idx.val →
      (∑ r : Fin (6 * q.eval (xOf z).length),
        (∑ y : Fin (2 ^ m.eval (xOf z).length),
          if affineHashZero (m.eval (xOf z).length) (vvScale idx.val)
              (sliceChunk (unaryWord (idx.val * (6 * q.eval (xOf z).length) + r.val))
                (unaryWord ((m.eval (xOf z).length + 1) * (m.eval (xOf z).length + 1))) (HOf z))
              (wordOfFin (m.eval (xOf z).length) y) = true
          then f (pairWord z (wordOfFin (m.eval (xOf z).length) y)) else 0) ^ 2) =
      ∑ r : Fin (6 * q.eval (xOf (fstWord zI)).length),
        (∑ y : Fin (2 ^ m.eval (xOf (fstWord (fstWord (pairWord zI (unaryWord r.val))))).length),
          if unaryLeW (if (sndWord (fstWord (pairWord zI (unaryWord r.val)))).isEmpty then []
                else true :: sndWord (fstWord (pairWord zI (unaryWord r.val))))
                (unaryWord (m.eval (xOf (fstWord (fstWord (pairWord zI (unaryWord r.val))))).length + 1)) = true ∧
              affineHashZero (m.eval (xOf (fstWord (fstWord (pairWord zI (unaryWord r.val))))).length)
                (if (sndWord (fstWord (pairWord zI (unaryWord r.val)))).isEmpty then []
                  else true :: sndWord (fstWord (pairWord zI (unaryWord r.val)))).length
                (sliceChunk (unaryWord ((sndWord (fstWord (pairWord zI (unaryWord r.val)))).length *
                  (6 * q.eval (xOf (fstWord (fstWord (pairWord zI (unaryWord r.val))))).length) +
                  (sndWord (pairWord zI (unaryWord r.val))).length))
                  (unaryWord ((m.eval (xOf (fstWord (fstWord (pairWord zI (unaryWord r.val))))).length + 1) *
                    (m.eval (xOf (fstWord (fstWord (pairWord zI (unaryWord r.val))))).length + 1)))
                  (HOf (fstWord (fstWord (pairWord zI (unaryWord r.val))))))
                (wordOfFin (m.eval (xOf (fstWord (fstWord (pairWord zI (unaryWord r.val))))).length) y) = true
          then f (pairWord (fstWord (fstWord (pairWord zI (unaryWord r.val))))
            (wordOfFin (m.eval (xOf (fstWord (fstWord (pairWord zI (unaryWord r.val))))).length) y)) else 0) ^ 2 := by
    intro zI h1 h2
    have hqeq : 6 * q.eval (xOf z).length = 6 * q.eval (xOf (fstWord zI)).length := by rw [h1]
    have hsum_eq : ∀ (n1 n2 : Nat) (hn : n1 = n2) (F1 : Fin n1 → Int) (F2 : Fin n2 → Int),
        (∀ r : Fin n1, F1 r = F2 (finCongr hn r)) → ∑ r : Fin n1, F1 r = ∑ r : Fin n2, F2 r := by
      rintro n1 _ rfl F1 F2 hF; exact Finset.sum_congr rfl fun r _ => hF r
    refine hsum_eq _ _ hqeq _ _ fun r => ?_
    have hsum_y : ∀ (n1 n2 : Nat) (hn : n1 = n2) (G1 : Fin (2 ^ n1) → Int) (G2 : Fin (2 ^ n2) → Int),
        (∀ y : Fin (2 ^ n1), G1 y = G2 (finCongr (congrArg (2 ^ ·) hn) y)) →
        ∑ y : Fin (2 ^ n1), G1 y = ∑ y : Fin (2 ^ n2), G2 y := by
      rintro n1 _ rfl G1 G2 hG; exact Finset.sum_congr rfl fun y _ => hG y
    have hmeq : m.eval (xOf z).length =
        m.eval (xOf (fstWord (fstWord (pairWord zI (unaryWord (finCongr hqeq r).val))))).length := by
      rw [fstWord_pairWord, h1]
    congr 1
    refine hsum_y _ _ hmeq _ _ fun y => ?_
    rw [wordOfFin_finCongr hmeq]
    have hle : vvScale idx.val ≤ m.eval (xOf z).length + 1 := vvScale_le idx.isLt
    have hgu : unaryLeW (if (unaryWord idx.val).isEmpty then [] else true :: unaryWord idx.val)
        (unaryWord (m.eval (xOf z).length + 1)) = true := by
      rw [unaryLeW_eq, unaryWord_length, vvScale_eq_cond_len]; exact decide_eq_true hle
    simp only [finCongr_apply, Fin.val_cast, fstWord_pairWord, sndWord_pairWord, h1, h2,
      unaryWord_length, vvScale_eq_cond_len, hgu, true_and]
  exact hgen (pairWord z (unaryWord idx.val)) hfz (sndWord_pairWord _ _)

/-- **One-Sided Prime-Modulus Isolation (`to92_exists_modP_in_r_modP`):**
For every prime `p`, `∃ · Mod_p P ⊆ R · Mod_p P` via Valiant–Vazirani `GF(2)` isolation and the
Fermat `{0, 1}`-indicator `f(x, y)^{p - 1} (mod p)`. -/
theorem to92_exists_modP_in_r_modP {p : Nat} (hp : Nat.Prime p) {L : Lang}
    (hL : ExistsOp (InModP p) L) : InR (InModP p) L := by
  rcases hL with ⟨m, L', hL', hspec⟩
  rcases modP_fermat_indicator hp hL' with ⟨f, hf, hfSpec⟩
  let q : PolyExpr := .const 2
  let R : PolyExpr := vvGridBitsExpr m q
  let F : Word → Int := fun u => (f (pairWord (fstWord (fstWord u)) (sndWord u)) : Int)
  have hF : InGapP F :=
    gapP_pullback (gapP_of_sharpP hf) (core_pair (core_fst_of core_fst) core_snd)
  have hG := gapP_vv_isolated_product m q hF core_fst core_snd fstWord_length_le
  let G : Word → Int := fun z =>
    let n := (fstWord z).length
    let mVal := m.eval n
    let wBits := (mVal + 1) * (mVal + 1)
    1 - ∏ idx : Fin (mVal + 1), ∏ r : Fin (6 * 2),
      (1 - ∑ y : Fin (2 ^ mVal),
        if affineHashZero mVal (vvScale idx.val)
            (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val)) (unaryWord wBits) (sndWord z))
            (wordOfFin mVal y) = true
        then F (pairWord z (wordOfFin mVal y)) else 0)
  have hG' : InGapP G := hG
  let A : Lang := fun z => decide (G z % (p : Int) ≠ 0)
  have hA : InModP p A :=
    (inModP_iff_gapP hp.two_le A).mpr ⟨G, hG', fun z => by simp [A]⟩
  refine ⟨R, A, hA, fun x => ?_⟩
  have hFmod : ∀ (H : Word) (y : Fin (2 ^ m.eval x.length)),
      F (pairWord (pairWord x H) (wordOfFin (m.eval x.length) y)) ≡
        (if L' (pairWord x (wordOfFin (m.eval x.length) y)) = true then (1 : Int) else 0) [ZMOD (p : Int)] := by
    intro H y
    dsimp only [F]
    rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord]
    change ((f (pairWord x (wordOfFin (m.eval x.length) y)) : Int) % (p : Int)) = _
    rw [← Int.natCast_mod, hfSpec]
    cases L' (pairWord x (wordOfFin (m.eval x.length) y)) with
    | false => simp
    | true =>
        have h1p : (1 : Int) < (p : Int) := Int.ofNat_lt.mpr hp.one_lt
        simp only [↓reduceIte, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) h1p]
        rfl
  constructor
  · intro hLx
    let S : Finset (Fin (2 ^ m.eval x.length)) :=
      Finset.univ.filter (fun y => L' (pairWord x (wordOfFin (m.eval x.length) y)) = true)
    have hS : S.Nonempty := by
      rcases (hspec x).mp hLx with ⟨y, hy⟩
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
    have hvv := vv_grid_isolation_exp (m.eval x.length) 2 S hS
    have hfail_sub : (Finset.univ.filter (fun H : Fin (2 ^ R.eval x.length) =>
        A (pairWord x (wordOfFin (R.eval x.length) H)) = false)).card ≤
      (Finset.univ.filter (fun H : Fin (2 ^ R.eval x.length) =>
        ∀ (idx : Fin (m.eval x.length + 1)) (r : Fin (6 * 2)),
          let j := idx.val * (6 * 2) + r.val
          (S.filter (fun y =>
            affineHashZero (m.eval x.length) (vvScale idx.val)
              (sliceChunk (unaryWord j) (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                (wordOfFin (R.eval x.length) H))
              (wordOfFin (m.eval x.length) y) = true)).card ≠ 1)).card := by
      refine Finset.card_le_card fun H hH => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
      intro idx r hcard1
      rcases Finset.card_eq_one.mp hcard1 with ⟨yStar, hyStar⟩
      have hyStar_mem : yStar ∈ S.filter (fun y =>
          affineHashZero (m.eval x.length) (vvScale idx.val)
            (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
              (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
              (wordOfFin (R.eval x.length) H))
            (wordOfFin (m.eval x.length) y) = true) := by rw [hyStar]; exact Finset.mem_singleton_self yStar
      have hyStarS : L' (pairWord x (wordOfFin (m.eval x.length) yStar)) = true :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hyStar_mem).1).2
      have hyStarH : affineHashZero (m.eval x.length) (vvScale idx.val)
          (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
            (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
            (wordOfFin (R.eval x.length) H))
          (wordOfFin (m.eval x.length) yStar) = true := (Finset.mem_filter.mp hyStar_mem).2
      have hsum_mod : (∑ y : Fin (2 ^ m.eval x.length),
          if affineHashZero (m.eval x.length) (vvScale idx.val)
              (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
                (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                (wordOfFin (R.eval x.length) H))
              (wordOfFin (m.eval x.length) y) = true
          then F (pairWord (pairWord x (wordOfFin (R.eval x.length) H)) (wordOfFin (m.eval x.length) y))
          else 0) ≡ 1 [ZMOD (p : Int)] := by
        have hstep1 := int_modEq_finset_sum Finset.univ
          (fun y : Fin (2 ^ m.eval x.length) =>
            if affineHashZero (m.eval x.length) (vvScale idx.val)
                (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
                  (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                  (wordOfFin (R.eval x.length) H))
                (wordOfFin (m.eval x.length) y) = true
            then F (pairWord (pairWord x (wordOfFin (R.eval x.length) H)) (wordOfFin (m.eval x.length) y))
            else 0)
          (fun y : Fin (2 ^ m.eval x.length) => if y = yStar then (1 : Int) else 0) (p : Int) (by
            intro y _
            by_cases hy : y = yStar
            · subst hy; simp only [hyStarH, ↓reduceIte]; simpa [hyStarS] using hFmod _ y
            · simp only [hy, ↓reduceIte]
              split_ifs with hzh
              · have hnotS : L' (pairWord x (wordOfFin (m.eval x.length) y)) = false := by
                  cases hLy : L' (pairWord x (wordOfFin (m.eval x.length) y)) with
                  | false => rfl
                  | true =>
                      have hmem : y ∈ S.filter (fun y' =>
                          affineHashZero (m.eval x.length) (vvScale idx.val)
                            (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
                              (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                              (wordOfFin (R.eval x.length) H))
                            (wordOfFin (m.eval x.length) y') = true) :=
                        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hLy⟩, hzh⟩
                      rw [hyStar, Finset.mem_singleton] at hmem
                      exact (hy hmem).elim
                simpa [hnotS] using hFmod _ y
              · exact Int.ModEq.rfl)
        simpa using hstep1
      have hfac0 : (1 - ∑ y : Fin (2 ^ m.eval x.length),
          if affineHashZero (m.eval x.length) (vvScale idx.val)
              (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
                (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                (wordOfFin (R.eval x.length) H))
              (wordOfFin (m.eval x.length) y) = true
          then F (pairWord (pairWord x (wordOfFin (R.eval x.length) H)) (wordOfFin (m.eval x.length) y))
          else 0) ≡ 0 [ZMOD (p : Int)] := by
        simpa using Int.ModEq.sub (Int.ModEq.refl (1 : Int)) hsum_mod
      have hinner0 : (∏ r' : Fin (6 * 2),
          (1 - ∑ y : Fin (2 ^ m.eval x.length),
            if affineHashZero (m.eval x.length) (vvScale idx.val)
                (sliceChunk (unaryWord (idx.val * (6 * 2) + r'.val))
                  (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                  (wordOfFin (R.eval x.length) H))
                (wordOfFin (m.eval x.length) y) = true
            then F (pairWord (pairWord x (wordOfFin (R.eval x.length) H)) (wordOfFin (m.eval x.length) y))
            else 0)) ≡ 0 [ZMOD (p : Int)] := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
        simpa using hfac0.mul (Int.ModEq.refl _)
      have houter0 : (∏ idx' : Fin (m.eval x.length + 1), ∏ r' : Fin (6 * 2),
          (1 - ∑ y : Fin (2 ^ m.eval x.length),
            if affineHashZero (m.eval x.length) (vvScale idx'.val)
                (sliceChunk (unaryWord (idx'.val * (6 * 2) + r'.val))
                  (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                  (wordOfFin (R.eval x.length) H))
                (wordOfFin (m.eval x.length) y) = true
            then F (pairWord (pairWord x (wordOfFin (R.eval x.length) H)) (wordOfFin (m.eval x.length) y))
            else 0)) ≡ 0 [ZMOD (p : Int)] := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
        simpa using hinner0.mul (Int.ModEq.refl _)
      have hG1 : G (pairWord x (wordOfFin (R.eval x.length) H)) ≡ 1 [ZMOD (p : Int)] := by
        dsimp only [G]
        rw [fstWord_pairWord, sndWord_pairWord]
        simpa using Int.ModEq.sub (Int.ModEq.refl (1 : Int)) houter0
      have hGne : G (pairWord x (wordOfFin (R.eval x.length) H)) % (p : Int) ≠ 0 := by
        change G (pairWord x (wordOfFin (R.eval x.length) H)) % (p : Int) = 1 % (p : Int) at hG1
        rw [hG1, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) (by exact_mod_cast hp.one_lt)]
        omega
      have hAt : A (pairWord x (wordOfFin (R.eval x.length) H)) = true := by
        dsimp only [A]; exact decide_eq_true hGne
      rw [hAt] at hH; cases hH
    have hpart : acceptCount A R x +
        (Finset.univ.filter (fun H : Fin (2 ^ R.eval x.length) =>
          A (pairWord x (wordOfFin (R.eval x.length) H)) = false)).card = 2 ^ R.eval x.length := by
      unfold acceptCount
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      have h1 : ∀ H : Fin (2 ^ R.eval x.length),
          (if A (pairWord x (wordOfFin (R.eval x.length) H)) = true then 1 else 0) +
          (if A (pairWord x (wordOfFin (R.eval x.length) H)) = false then 1 else 0) = 1 := by
        intro H; cases A _ <;> rfl
      simp_rw [h1]; simp
    have h4fail : 4 * (Finset.univ.filter (fun H : Fin (2 ^ R.eval x.length) =>
        A (pairWord x (wordOfFin (R.eval x.length) H)) = false)).card ≤ 2 ^ R.eval x.length := by
      have hvv' : 4 * (Finset.univ.filter (fun H : Fin (2 ^ R.eval x.length) =>
          ∀ (idx : Fin (m.eval x.length + 1)) (r : Fin (6 * 2)),
            let j := idx.val * (6 * 2) + r.val
            (S.filter (fun y =>
              affineHashZero (m.eval x.length) (vvScale idx.val)
                (sliceChunk (unaryWord j) (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                  (wordOfFin (R.eval x.length) H))
                (wordOfFin (m.eval x.length) y) = true)).card ≠ 1)).card ≤ 2 ^ R.eval x.length := hvv
      exact le_trans (Nat.mul_le_mul_left 4 hfail_sub) hvv'
    omega
  · intro hLx H
    have hallF : ∀ y : Fin (2 ^ m.eval x.length), L' (pairWord x (wordOfFin (m.eval x.length) y)) = false := by
      intro y
      cases hLy : L' (pairWord x (wordOfFin (m.eval x.length) y)) with
      | false => rfl
      | true =>
          have ht := (hspec x).mpr ⟨y, hLy⟩
          rw [hLx] at ht; cases ht
    have hG0 : G (pairWord x (wordOfFin (R.eval x.length) H)) ≡ 0 [ZMOD (p : Int)] := by
      dsimp only [G]
      rw [fstWord_pairWord, sndWord_pairWord]
      have hprod1 : (∏ idx : Fin (m.eval x.length + 1), ∏ r : Fin (6 * 2),
          (1 - ∑ y : Fin (2 ^ m.eval x.length),
            if affineHashZero (m.eval x.length) (vvScale idx.val)
                (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
                  (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                  (wordOfFin (R.eval x.length) H))
                (wordOfFin (m.eval x.length) y) = true
            then F (pairWord (pairWord x (wordOfFin (R.eval x.length) H)) (wordOfFin (m.eval x.length) y))
            else 0)) ≡ 1 [ZMOD (p : Int)] := by
        have hstep := int_modEq_finset_prod Finset.univ
          (fun idx : Fin (m.eval x.length + 1) => ∏ r : Fin (6 * 2),
            (1 - ∑ y : Fin (2 ^ m.eval x.length),
              if affineHashZero (m.eval x.length) (vvScale idx.val)
                  (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
                    (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                    (wordOfFin (R.eval x.length) H))
                  (wordOfFin (m.eval x.length) y) = true
              then F (pairWord (pairWord x (wordOfFin (R.eval x.length) H)) (wordOfFin (m.eval x.length) y))
              else 0))
          (fun _ => (1 : Int)) (p : Int) (by
            intro idx _
            have hstep2 := int_modEq_finset_prod Finset.univ
              (fun r : Fin (6 * 2) =>
                1 - ∑ y : Fin (2 ^ m.eval x.length),
                  if affineHashZero (m.eval x.length) (vvScale idx.val)
                      (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
                        (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                        (wordOfFin (R.eval x.length) H))
                      (wordOfFin (m.eval x.length) y) = true
                  then F (pairWord (pairWord x (wordOfFin (R.eval x.length) H)) (wordOfFin (m.eval x.length) y))
                  else 0)
              (fun _ => (1 : Int)) (p : Int) (by
                intro r _
                have hsum0 := int_modEq_finset_sum Finset.univ
                  (fun y : Fin (2 ^ m.eval x.length) =>
                    if affineHashZero (m.eval x.length) (vvScale idx.val)
                        (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
                          (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                          (wordOfFin (R.eval x.length) H))
                        (wordOfFin (m.eval x.length) y) = true
                    then F (pairWord (pairWord x (wordOfFin (R.eval x.length) H)) (wordOfFin (m.eval x.length) y))
                    else 0)
                  (fun _ => (0 : Int)) (p : Int) (by
                    intro y _
                    split_ifs
                    · simpa [hallF y] using hFmod _ y
                    · exact Int.ModEq.rfl)
                simpa using Int.ModEq.sub (Int.ModEq.refl (1 : Int)) hsum0)
            simpa using hstep2)
        simpa using hstep
      simpa using Int.ModEq.sub (Int.ModEq.refl (1 : Int)) hprod1
    change G (pairWord x (wordOfFin (R.eval x.length) H)) % (p : Int) = 0 % (p : Int) at hG0
    rw [Int.zero_emod] at hG0
    dsimp only [A]; exact decide_eq_false (not_not.mpr hG0)

/-- For every prime `p`, `∃ · Mod_p P ⊆ BP · Mod_p P`. -/
theorem to92_exists_modP_in_bp_modP {p : Nat} (hp : Nat.Prime p) {L : Lang}
    (hL : ExistsOp (InModP p) L) : InBP (InModP p) L :=
  inR_subset_bp (to92_exists_modP_in_r_modP hp hL)

/-- **Engine 1 — Unified Prime-Modulus Collapse (`to92_ph_subset_bp_modP`):**
For every prime `p` and every level `k : Nat`, `Σ_k^P ∪ Π_k^P ⊆ BP · Mod_p P`. -/
theorem to92_ph_subset_bp_modP {p : Nat} (hp : Nat.Prime p) :
    ∀ k : Nat, (∀ L : Lang, InSigmaP k L → InBP (InModP p) L) ∧
      (∀ L : Lang, InPiP k L → InBP (InModP p) L) :=
  ph_subset_bp_of_isolation
    (fun _ h => inP_subset_modP hp.two_le h)
    (modP_pullback p)
    (modP_closedUnderPolyOddMaj hp)
    (fun _ h => modP_compl hp h)
    (fun _ h => to92_exists_modP_in_bp_modP hp h)

/-- Specializing `to92_ph_subset_bp_modP` to `p = 2`: `∀ k, Σ_k^P ∪ Π_k^P ⊆ BP · ⊕P`. -/
theorem to92_ph_subset_bp_parityP :
    ∀ k : Nat, (∀ L : Lang, InSigmaP k L → InBP InParityP L) ∧
      (∀ L : Lang, InPiP k L → InBP InParityP L) :=
  to92_ph_subset_bp_modP Nat.prime_two

/-! ## Section 4: Engine 2 — Pure-`Int` `PH ⊆ BP·C=P ⊆ BP·PP` & One-Sided `R·co-C=P` / `R·C=P` -/

/-- Exact `{0, 1}`-valued randomized `GapP` representation with exponentially small two-sided error:
for every polynomial error exponent `q`, there exist randomness width `r` and `g ∈ GapP` such that
`g(x, ρ) = [L x] ∈ {0, 1}` for all but a `≤ 2^{-q(|x|)}` fraction of `ρ ∈ {0, 1}^{r(|x|)}`. -/
def OverwhelmingZeroOneGapP (L : Lang) : Prop :=
  ∀ q : PolyExpr, ∃ r : PolyExpr, ∃ g : Word → Int, InGapP g ∧
    ∀ x : Word,
      2 ^ q.eval x.length *
        (Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
          g (pairWord x (wordOfFin (r.eval x.length) ρ)) ≠
            if L x = true then (1 : Int) else 0)).card ≤
      2 ^ r.eval x.length

/-- Every `L ∈ P` admits a zero-error `OverwhelmingZeroOneGapP` witness. -/
theorem inP_subset_overwhelmingZeroOneGapP {L : Lang} (hL : InP L) :
    OverwhelmingZeroOneGapP L := by
  intro _
  refine ⟨.const 0, fun z => if L (fstWord z) = true then 1 else 0,
    gapP_mul_inP (gapP_const 1) (inP_closedUnderPolyPullback hL core_fst), fun x => ?_⟩
  have h0 : (Finset.univ.filter (fun ρ : Fin (2 ^ (PolyExpr.const 0).eval x.length) =>
      (if L (fstWord (pairWord x (wordOfFin _ ρ))) = true then (1 : Int) else 0) ≠
        if L x = true then 1 else 0)).card = 0 := by
    simp [fstWord_pairWord]
  rw [h0, Nat.mul_zero]; exact Nat.zero_le _

/-- `OverwhelmingZeroOneGapP` is closed under complement via `g ↦ 1 - g`. -/
theorem overwhelmingZeroOneGapP_compl {L : Lang} (hL : OverwhelmingZeroOneGapP L) :
    OverwhelmingZeroOneGapP (fun x => !L x) := by
  intro q
  rcases hL q with ⟨r, g, hg, herr⟩
  refine ⟨r, fun z => 1 - g z, gapP_sub (gapP_const 1) hg, fun x => ?_⟩
  have hcard : (Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
      1 - g (pairWord x (wordOfFin (r.eval x.length) ρ)) ≠
        if (!L x) = true then (1 : Int) else 0)).card =
    (Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
      g (pairWord x (wordOfFin (r.eval x.length) ρ)) ≠
        if L x = true then (1 : Int) else 0)).card := by
    congr 1; ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases L x with
    | true => simp; omega
    | false => simp
  rw [hcard]; exact herr x

/-- Pure-`Int` Valiant–Vazirani `∃`-absorption for `OverwhelmingZeroOneGapP`:
without any modulus boosting, if `g(x, y, ρ₁) ∈ {0, 1}` matches `L'(x, y)` with error `≤ 2^{-(m+q+1)}`
and `H` isolates a unique `y* ∈ S` at some trial `(idx₀, r₀)` with error `≤ 2^{-(q+1)}`, then
`G = 1 - ∏_{idx, r} (1 - ∑_{h=0} g)` evaluates to **exact `1`** on `true` and **exact `0`** on `false`. -/
theorem overwhelmingZeroOneGapP_exists {L : Lang} (hL : ExistsOp OverwhelmingZeroOneGapP L) :
    OverwhelmingZeroOneGapP L := by
  rcases hL with ⟨m, L', hL', hspec⟩
  intro q
  rcases hL' (.add m (.add q (.const 1))) with ⟨r₁, g, hg, herr₁⟩
  let r₁' : PolyExpr := r₁.comp (PolyExpr.pairLen m)
  let qIso : PolyExpr := .add q (.const 1)
  let hBits : PolyExpr := vvGridBitsExpr m qIso
  let R : PolyExpr := .add r₁' hBits
  let extractH : Word → Word := fun z =>
    dropUnaryW (unaryWord (r₁'.eval (fstWord z).length)) (sndWord z)
  have hextractH : CorePolyTimeFn extractH :=
    core_dropUnaryW (core_comp (core_polyExpr_unary r₁') core_fst) core_snd
  let F : Word → Int := fun u =>
    let z := fstWord u
    let yW := sndWord u
    let x := fstWord z
    let ρ₁ := takeUnaryW (unaryWord (r₁'.eval x.length)) (sndWord z)
    g (pairWord (pairWord x yW) ρ₁)
  have hF : InGapP F :=
    gapP_pullback hg (core_pair (core_pair (core_fst_of core_fst) core_snd)
      (core_takeUnaryW (core_comp (core_polyExpr_unary r₁') (core_fst_of core_fst)) (core_snd_of core_fst)))
  have hG := gapP_vv_isolated_product m qIso hF core_fst hextractH fstWord_length_le
  let G : Word → Int := fun z =>
    let n := (fstWord z).length
    let mVal := m.eval n
    let qVal := qIso.eval n
    let wBits := (mVal + 1) * (mVal + 1)
    1 - ∏ idx : Fin (mVal + 1), ∏ r : Fin (6 * qVal),
      (1 - ∑ y : Fin (2 ^ mVal),
        if affineHashZero mVal (vvScale idx.val)
            (sliceChunk (unaryWord (idx.val * (6 * qVal) + r.val)) (unaryWord wBits) (extractH z))
            (wordOfFin mVal y) = true
        then F (pairWord z (wordOfFin mVal y)) else 0)
  refine ⟨R, G, hG, fun x => ?_⟩
  let e := joinFinEquiv (r₁'.eval x.length) (hBits.eval x.length)
  let Bad1 : Finset (Fin (2 ^ r₁'.eval x.length)) :=
    Finset.univ.filter (fun ρ₁ =>
      ∃ y : Fin (2 ^ m.eval x.length),
        g (pairWord (pairWord x (wordOfFin (m.eval x.length) y)) (wordOfFin (r₁'.eval x.length) ρ₁)) ≠
          if L' (pairWord x (wordOfFin (m.eval x.length) y)) = true then (1 : Int) else 0)
  let S : Finset (Fin (2 ^ m.eval x.length)) :=
    Finset.univ.filter (fun y => L' (pairWord x (wordOfFin (m.eval x.length) y)) = true)
  let BadH : Finset (Fin (2 ^ hBits.eval x.length)) :=
    if L x = true then
      Finset.univ.filter (fun H =>
        ∀ (idx : Fin (m.eval x.length + 1)) (r : Fin (6 * qIso.eval x.length)),
          let j := idx.val * (6 * qIso.eval x.length) + r.val
          (S.filter (fun y =>
            affineHashZero (m.eval x.length) (vvScale idx.val)
              (sliceChunk (unaryWord j) (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                (wordOfFin (hBits.eval x.length) H))
              (wordOfFin (m.eval x.length) y) = true)).card ≠ 1)
    else ∅
  have hBad1_bound : 2 ^ (q.eval x.length + 1) * Bad1.card ≤ 2 ^ r₁'.eval x.length := by
    have hsub : Bad1.card ≤ ∑ y : Fin (2 ^ m.eval x.length),
        (Finset.univ.filter (fun ρ₁ : Fin (2 ^ r₁'.eval x.length) =>
          g (pairWord (pairWord x (wordOfFin (m.eval x.length) y)) (wordOfFin (r₁'.eval x.length) ρ₁)) ≠
            if L' (pairWord x (wordOfFin (m.eval x.length) y)) = true then (1 : Int) else 0)).card := by
      have hinc : Bad1 ⊆ Finset.univ.biUnion (fun y : Fin (2 ^ m.eval x.length) =>
          Finset.univ.filter (fun ρ₁ : Fin (2 ^ r₁'.eval x.length) =>
            g (pairWord (pairWord x (wordOfFin (m.eval x.length) y)) (wordOfFin (r₁'.eval x.length) ρ₁)) ≠
              if L' (pairWord x (wordOfFin (m.eval x.length) y)) = true then (1 : Int) else 0)) := by
        intro ρ₁ hρ₁
        rcases (Finset.mem_filter.mp hρ₁).2 with ⟨y, hy⟩
        exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y, Finset.mem_filter.mpr ⟨Finset.mem_univ ρ₁, hy⟩⟩
      exact le_trans (Finset.card_le_card hinc) Finset.card_biUnion_le
    have hterm : ∀ y : Fin (2 ^ m.eval x.length),
        2 ^ (m.eval x.length + (q.eval x.length + 1)) *
          (Finset.univ.filter (fun ρ₁ : Fin (2 ^ r₁'.eval x.length) =>
            g (pairWord (pairWord x (wordOfFin (m.eval x.length) y)) (wordOfFin (r₁'.eval x.length) ρ₁)) ≠
              if L' (pairWord x (wordOfFin (m.eval x.length) y)) = true then (1 : Int) else 0)).card ≤
          2 ^ r₁'.eval x.length := by
      intro y
      let xy := pairWord x (wordOfFin (m.eval x.length) y)
      have hlen : r₁.eval xy.length = r₁'.eval x.length := by simp [xy, r₁', pairWord_length]
      have hxy_ge : x.length ≤ xy.length := by simp [xy, pairWord_length]; omega
      have hqle : m.eval x.length + (q.eval x.length + 1) ≤
          (PolyExpr.add m (.add q (.const 1))).eval xy.length := by
        simp only [PolyExpr.eval]
        exact Nat.add_le_add (m.eval_mono hxy_ge) (Nat.add_le_add_right (q.eval_mono hxy_ge) 1)
      have herr_y := herr₁ xy
      rw [card_filter_wordOfFin_cast hlen
        (fun w => g (pairWord xy w) ≠ if L' xy = true then (1 : Int) else 0), hlen] at herr_y
      exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hqle)) herr_y
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2 ^ m.eval x.length))))
      fun y _ => hterm y
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.pow_add] at hsum
    have h1 : 2 ^ m.eval x.length * (2 ^ (q.eval x.length + 1) * Bad1.card) ≤
        2 ^ m.eval x.length * 2 ^ r₁'.eval x.length := by
      calc
        _ = (2 ^ m.eval x.length * 2 ^ (q.eval x.length + 1)) * Bad1.card := by ring
        _ ≤ (2 ^ m.eval x.length * 2 ^ (q.eval x.length + 1)) * ∑ y, _ := Nat.mul_le_mul_left _ hsub
        _ ≤ 2 ^ m.eval x.length * 2 ^ r₁'.eval x.length := hsum
    exact Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos _)
  have hBadH_bound : 2 ^ (q.eval x.length + 1) * BadH.card ≤ 2 ^ hBits.eval x.length := by
    by_cases hLx : L x = true
    · simp only [BadH, hLx, ↓reduceIte]
      have hS : S.Nonempty := by
        rcases (hspec x).mp hLx with ⟨y, hy⟩
        exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
      exact vv_grid_isolation_exp (m.eval x.length) (qIso.eval x.length) S hS
    · simp [BadH, hLx]
  have hcard_le : (Finset.univ.filter (fun W : Fin (2 ^ R.eval x.length) =>
      G (pairWord x (wordOfFin (R.eval x.length) W)) ≠ if L x = true then (1 : Int) else 0)).card ≤
      Bad1.card * 2 ^ hBits.eval x.length + 2 ^ r₁'.eval x.length * BadH.card := by
    have hbij : (Finset.univ.filter (fun W : Fin (2 ^ R.eval x.length) =>
        G (pairWord x (wordOfFin (R.eval x.length) W)) ≠ if L x = true then (1 : Int) else 0)).card =
      (Finset.univ.filter (fun p : Fin (2 ^ r₁'.eval x.length) × Fin (2 ^ hBits.eval x.length) =>
        G (pairWord x (wordOfFin (r₁'.eval x.length) p.1 ++ wordOfFin (hBits.eval x.length) p.2)) ≠
          if L x = true then (1 : Int) else 0)).card := by
      refine Finset.card_bij (fun W _ => e.symm W) ?_ ?_ ?_
      · intro W hW
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
        have hew : wordOfFin (R.eval x.length) W =
            wordOfFin (r₁'.eval x.length) (e.symm W).1 ++ wordOfFin (hBits.eval x.length) (e.symm W).2 := by
          have h := wordOfFin_joinFin (r₁'.eval x.length) (hBits.eval x.length) (e.symm W).1 (e.symm W).2
          have hinv : joinFin (r₁'.eval x.length) (hBits.eval x.length) (e.symm W) = W := e.apply_symm_apply W
          simpa [R, PolyExpr.eval, hinv] using h
        rwa [← hew]
      · intro _ _ _ _ h; exact e.symm.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply p⟩
        have hew : wordOfFin (R.eval x.length) (e p) =
            wordOfFin (r₁'.eval x.length) p.1 ++ wordOfFin (hBits.eval x.length) p.2 := by
          simpa [R, PolyExpr.eval, e, joinFinEquiv] using
            wordOfFin_joinFin (r₁'.eval x.length) (hBits.eval x.length) p.1 p.2
        rwa [hew]
    rw [hbij]
    have hinc : Finset.univ.filter (fun p : Fin (2 ^ r₁'.eval x.length) × Fin (2 ^ hBits.eval x.length) =>
        G (pairWord x (wordOfFin (r₁'.eval x.length) p.1 ++ wordOfFin (hBits.eval x.length) p.2)) ≠
          if L x = true then (1 : Int) else 0) ⊆
      (Bad1 ×ˢ (Finset.univ : Finset (Fin (2 ^ hBits.eval x.length)))) ∪
        ((Finset.univ : Finset (Fin (2 ^ r₁'.eval x.length))) ×ˢ BadH) := by
      intro ⟨ρ₁, H⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      by_cases h1 : ρ₁ ∈ Bad1
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h1, Finset.mem_univ H⟩)
      · refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ ρ₁, ?_⟩)
        have hgood1 : ∀ y : Fin (2 ^ m.eval x.length),
            g (pairWord (pairWord x (wordOfFin (m.eval x.length) y)) (wordOfFin (r₁'.eval x.length) ρ₁)) =
              if L' (pairWord x (wordOfFin (m.eval x.length) y)) = true then (1 : Int) else 0 := by
          intro y; by_contra hne
          exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ ρ₁, ⟨y, hne⟩⟩)
        have hExtH : extractH (pairWord x (wordOfFin (r₁'.eval x.length) ρ₁ ++ wordOfFin (hBits.eval x.length) H)) =
            wordOfFin (hBits.eval x.length) H := by
          simp only [extractH, fstWord_pairWord, sndWord_pairWord, dropUnaryW_eq, unaryWord_length,
            List.drop_left' (wordOfFin_length _ _)]
        have hFeval : ∀ y : Fin (2 ^ m.eval x.length),
            F (pairWord (pairWord x (wordOfFin (r₁'.eval x.length) ρ₁ ++ wordOfFin (hBits.eval x.length) H))
              (wordOfFin (m.eval x.length) y)) =
            if L' (pairWord x (wordOfFin (m.eval x.length) y)) = true then (1 : Int) else 0 := by
          intro y
          dsimp only [F]
          simp only [fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, unaryWord_length,
            List.take_left' (wordOfFin_length _ _)]
          exact hgood1 y
        cases hLx : L x with
        | false =>
            exfalso; apply hp
            have hallF : ∀ y : Fin (2 ^ m.eval x.length),
                L' (pairWord x (wordOfFin (m.eval x.length) y)) = false := by
              intro y
              cases hLy : L' (pairWord x (wordOfFin (m.eval x.length) y)) with
              | false => rfl
              | true =>
                  have ht := (hspec x).mpr ⟨y, hLy⟩
                  rw [hLx] at ht; cases ht
            dsimp only [G]
            rw [fstWord_pairWord, hExtH]
            have hprod1 : (∏ idx : Fin (m.eval x.length + 1), ∏ r : Fin (6 * qIso.eval x.length),
                (1 - ∑ y : Fin (2 ^ m.eval x.length),
                  if affineHashZero (m.eval x.length) (vvScale idx.val)
                      (sliceChunk (unaryWord (idx.val * (6 * qIso.eval x.length) + r.val))
                        (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                        (wordOfFin (hBits.eval x.length) H))
                      (wordOfFin (m.eval x.length) y) = true
                  then F (pairWord (pairWord x (wordOfFin (r₁'.eval x.length) ρ₁ ++
                    wordOfFin (hBits.eval x.length) H)) (wordOfFin (m.eval x.length) y)) else 0)) = 1 := by
              refine Finset.prod_eq_one fun idx _ => Finset.prod_eq_one fun r _ => ?_
              have hsum0 : (∑ y : Fin (2 ^ m.eval x.length),
                  if affineHashZero (m.eval x.length) (vvScale idx.val)
                      (sliceChunk (unaryWord (idx.val * (6 * qIso.eval x.length) + r.val))
                        (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                        (wordOfFin (hBits.eval x.length) H))
                      (wordOfFin (m.eval x.length) y) = true
                  then F (pairWord (pairWord x (wordOfFin (r₁'.eval x.length) ρ₁ ++
                    wordOfFin (hBits.eval x.length) H)) (wordOfFin (m.eval x.length) y)) else 0) = 0 := by
                refine Finset.sum_eq_zero fun y _ => ?_
                rw [hFeval y, hallF y]; simp
              rw [hsum0, sub_zero]
            rw [hprod1, sub_self]; simp [hLx]
        | true =>
            simp only [BadH, hLx, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
            intro idx r hcard1
            apply hp
            rcases Finset.card_eq_one.mp hcard1 with ⟨yStar, hyStar⟩
            have hyStar_mem : yStar ∈ S.filter (fun y =>
                affineHashZero (m.eval x.length) (vvScale idx.val)
                  (sliceChunk (unaryWord (idx.val * (6 * qIso.eval x.length) + r.val))
                    (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                    (wordOfFin (hBits.eval x.length) H))
                  (wordOfFin (m.eval x.length) y) = true) := by
              rw [hyStar]; exact Finset.mem_singleton_self yStar
            have hyStarS : L' (pairWord x (wordOfFin (m.eval x.length) yStar)) = true :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hyStar_mem).1).2
            have hyStarH : affineHashZero (m.eval x.length) (vvScale idx.val)
                (sliceChunk (unaryWord (idx.val * (6 * qIso.eval x.length) + r.val))
                  (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                  (wordOfFin (hBits.eval x.length) H))
                (wordOfFin (m.eval x.length) yStar) = true := (Finset.mem_filter.mp hyStar_mem).2
            dsimp only [G]
            rw [fstWord_pairWord, hExtH]
            have hsum1 : (∑ y : Fin (2 ^ m.eval x.length),
                if affineHashZero (m.eval x.length) (vvScale idx.val)
                    (sliceChunk (unaryWord (idx.val * (6 * qIso.eval x.length) + r.val))
                      (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                      (wordOfFin (hBits.eval x.length) H))
                    (wordOfFin (m.eval x.length) y) = true
                then F (pairWord (pairWord x (wordOfFin (r₁'.eval x.length) ρ₁ ++
                  wordOfFin (hBits.eval x.length) H)) (wordOfFin (m.eval x.length) y)) else 0) = 1 := by
              have hpt : ∀ y : Fin (2 ^ m.eval x.length),
                  (if affineHashZero (m.eval x.length) (vvScale idx.val)
                      (sliceChunk (unaryWord (idx.val * (6 * qIso.eval x.length) + r.val))
                        (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                        (wordOfFin (hBits.eval x.length) H))
                      (wordOfFin (m.eval x.length) y) = true
                  then F (pairWord (pairWord x (wordOfFin (r₁'.eval x.length) ρ₁ ++
                    wordOfFin (hBits.eval x.length) H)) (wordOfFin (m.eval x.length) y)) else 0) =
                  if y = yStar then (1 : Int) else 0 := by
                intro y
                rw [hFeval y]
                by_cases hy : y = yStar
                · subst hy; simp [hyStarH, hyStarS]
                · simp only [hy, ↓reduceIte]
                  split_ifs with hzh hLy
                  · have hmem : y ∈ S.filter (fun y' =>
                        affineHashZero (m.eval x.length) (vvScale idx.val)
                          (sliceChunk (unaryWord (idx.val * (6 * qIso.eval x.length) + r.val))
                            (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                            (wordOfFin (hBits.eval x.length) H))
                          (wordOfFin (m.eval x.length) y') = true) :=
                      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hLy⟩, hzh⟩
                    rw [hyStar, Finset.mem_singleton] at hmem
                    exact (hy hmem).elim
                  · rfl
                  · rfl
              simp_rw [hpt]; simp
            have hprod0 : (∏ idx' : Fin (m.eval x.length + 1), ∏ r' : Fin (6 * qIso.eval x.length),
                (1 - ∑ y : Fin (2 ^ m.eval x.length),
                  if affineHashZero (m.eval x.length) (vvScale idx'.val)
                      (sliceChunk (unaryWord (idx'.val * (6 * qIso.eval x.length) + r'.val))
                        (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                        (wordOfFin (hBits.eval x.length) H))
                      (wordOfFin (m.eval x.length) y) = true
                  then F (pairWord (pairWord x (wordOfFin (r₁'.eval x.length) ρ₁ ++
                    wordOfFin (hBits.eval x.length) H)) (wordOfFin (m.eval x.length) y)) else 0)) = 0 := by
              refine Finset.prod_eq_zero (Finset.mem_univ idx) ?_
              refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
              rw [hsum1, sub_self]
            rw [hprod0, sub_zero]; simp [hLx]
    calc
      _ ≤ ((Bad1 ×ˢ (Finset.univ : Finset (Fin (2 ^ hBits.eval x.length)))) ∪
            ((Finset.univ : Finset (Fin (2 ^ r₁'.eval x.length))) ×ˢ BadH)).card := Finset.card_le_card hinc
      _ ≤ (Bad1 ×ˢ (Finset.univ : Finset (Fin (2 ^ hBits.eval x.length)))).card +
            ((Finset.univ : Finset (Fin (2 ^ r₁'.eval x.length))) ×ˢ BadH).card := Finset.card_union_le _ _
      _ = Bad1.card * 2 ^ hBits.eval x.length + 2 ^ r₁'.eval x.length * BadH.card := by
            simp [Finset.card_product]
  have htot : 2 ^ (q.eval x.length + 1) *
      (Finset.univ.filter (fun W : Fin (2 ^ R.eval x.length) =>
        G (pairWord x (wordOfFin (R.eval x.length) W)) ≠ if L x = true then (1 : Int) else 0)).card ≤
      2 * 2 ^ R.eval x.length := by
    have hpow : 2 ^ R.eval x.length = 2 ^ r₁'.eval x.length * 2 ^ hBits.eval x.length := by
      simp [R, PolyExpr.eval, Nat.pow_add]
    calc
      _ ≤ 2 ^ (q.eval x.length + 1) *
            (Bad1.card * 2 ^ hBits.eval x.length + 2 ^ r₁'.eval x.length * BadH.card) :=
          Nat.mul_le_mul_left _ hcard_le
      _ = (2 ^ (q.eval x.length + 1) * Bad1.card) * 2 ^ hBits.eval x.length +
            2 ^ r₁'.eval x.length * (2 ^ (q.eval x.length + 1) * BadH.card) := by ring
      _ ≤ 2 ^ r₁'.eval x.length * 2 ^ hBits.eval x.length +
            2 ^ r₁'.eval x.length * 2 ^ hBits.eval x.length :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hBad1_bound) (Nat.mul_le_mul_left _ hBadH_bound)
      _ = 2 * 2 ^ R.eval x.length := by rw [hpow]; ring
  rw [Nat.pow_succ] at htot
  have htot' : 2 * (2 ^ q.eval x.length *
      (Finset.univ.filter (fun W : Fin (2 ^ R.eval x.length) =>
        G (pairWord x (wordOfFin (R.eval x.length) W)) ≠ if L x = true then (1 : Int) else 0)).card) ≤
      2 * 2 ^ R.eval x.length := by linarith
  exact Nat.le_of_mul_le_mul_left htot' (by decide)

/-- `OverwhelmingZeroOneGapP` is closed under bounded polynomial-length universal quantification. -/
theorem overwhelmingZeroOneGapP_forall {L : Lang} (hL : ForallOp OverwhelmingZeroOneGapP L) :
    OverwhelmingZeroOneGapP L := by
  have hex : ExistsOp OverwhelmingZeroOneGapP (fun x => !L x) := by
    have h1 : ComplOp (ForallOp OverwhelmingZeroOneGapP) (fun x => !L x) := by
      simpa [ComplOp] using hL
    rcases (complOp_forallOp_iff OverwhelmingZeroOneGapP (fun x => !L x)).mp h1 with ⟨m, L', hL', hs⟩
    exact ⟨m, L', by simpa [ComplOp] using overwhelmingZeroOneGapP_compl hL', hs⟩
  simpa using overwhelmingZeroOneGapP_compl (overwhelmingZeroOneGapP_exists hex)

/-- Every level of the Polynomial-Time Hierarchy lies in `OverwhelmingZeroOneGapP`. -/
theorem to92_ph_subset_overwhelmingZeroOneGapP :
    ∀ k : Nat, (∀ L : Lang, InSigmaP k L → OverwhelmingZeroOneGapP L) ∧
      (∀ L : Lang, InPiP k L → OverwhelmingZeroOneGapP L)
  | 0 => ⟨fun _ h => inP_subset_overwhelmingZeroOneGapP h,
          fun _ h => inP_subset_overwhelmingZeroOneGapP h⟩
  | k + 1 => by
      rcases to92_ph_subset_overwhelmingZeroOneGapP k with ⟨ihS, ihP⟩
      constructor
      · intro L ⟨m, L', hL', hs⟩
        exact overwhelmingZeroOneGapP_exists ⟨m, L', ihP L' hL', hs⟩
      · intro L ⟨m, L', hL', hs⟩
        exact overwhelmingZeroOneGapP_forall ⟨m, L', ihS L' hL', hs⟩

/-- Every `OverwhelmingZeroOneGapP` language lies in `OverwhelmingOp InCeqP` via `1 - g = 0`. -/
theorem overwhelmingZeroOneGapP_subset_overwhelming_ceqP {L : Lang} (hL : OverwhelmingZeroOneGapP L) :
    OverwhelmingOp InCeqP L := by
  intro q
  rcases hL q with ⟨r, g, hg, herr⟩
  let A : Lang := fun z => decide (1 - g z = 0)
  have hA : InCeqP A := ⟨fun z => 1 - g z, gapP_sub (gapP_const 1) hg, fun z => by simp [A]⟩
  refine ⟨r, A, hA, fun x => ?_⟩
  have hsub : errCount A r L x ≤
      (Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
        g (pairWord x (wordOfFin (r.eval x.length) ρ)) ≠
          if L x = true then (1 : Int) else 0)).card := by
    unfold errCount
    refine Finset.card_le_card fun ρ hρ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    intro heq
    apply hρ
    dsimp only [A]
    rw [heq]
    cases L x <;> decide
  exact le_trans (Nat.mul_le_mul_left _ hsub) (herr x)

/-- **Engine 2 — `PH ⊆ BP·C=P` (`to92_ph_subset_bp_ceqP`):**
Every level of `PH` lies in `BP·C=P` via pure-`Int` `{0, 1}`-valued Valiant–Vazirani isolation. -/
theorem to92_ph_subset_bp_ceqP :
    ∀ k : Nat, (∀ L : Lang, InSigmaP k L → InBP InCeqP L) ∧
      (∀ L : Lang, InPiP k L → InBP InCeqP L) := fun k =>
  ⟨fun _ h => overwhelming_subset_bp (overwhelmingZeroOneGapP_subset_overwhelming_ceqP
      ((to92_ph_subset_overwhelmingZeroOneGapP k).1 _ h)),
   fun _ h => overwhelming_subset_bp (overwhelmingZeroOneGapP_subset_overwhelming_ceqP
      ((to92_ph_subset_overwhelmingZeroOneGapP k).2 _ h))⟩

/-- **Engine 2 Corollary — `PH ⊆ BP·PP` (`to92_ph_subset_bp_PP`):**
Since `C=P ⊆ PP`, every level of `PH` lies in `BP·PP`. -/
theorem to92_ph_subset_bp_PP :
    ∀ k : Nat, (∀ L : Lang, InSigmaP k L → InBP InPP L) ∧
      (∀ L : Lang, InPiP k L → InBP InPP L) := fun k =>
  ⟨fun _ h => bp_mono (fun _ hC => ceqP_subset_pp hC) ((to92_ph_subset_bp_ceqP k).1 _ h),
   fun _ h => bp_mono (fun _ hC => ceqP_subset_pp hC) ((to92_ph_subset_bp_ceqP k).2 _ h)⟩

/-- **Direct Pure-`Int` Isolated-Sum Theorem (`to92_exists_coCeqP_in_r_coCeqP`):**
`∃ · co-C=P ⊆ R · co-C=P`. When a hash isolates a unique `y* ∈ {y | g(x, y) ≠ 0}`, the isolated sum
`∑_{h(y)=0} g(x, y) = g(x, y*) ≠ 0` regardless of the magnitude of `g(x, y*)`; squaring and summing
over all `(m + 1) * 12` trials preserves zero false positives and accepts with probability `≥ 3 / 4`. -/
theorem to92_exists_coCeqP_in_r_coCeqP {L : Lang} (hL : ExistsOp InCoCeqP L) :
    InR InCoCeqP L := by
  rcases hL with ⟨m, L', ⟨g, hg, hgSpec⟩, hspec⟩
  let q : PolyExpr := .const 2
  let R : PolyExpr := vvGridBitsExpr m q
  let F : Word → Int := fun u => g (pairWord (fstWord (fstWord u)) (sndWord u))
  have hF : InGapP F := gapP_pullback hg (core_pair (core_fst_of core_fst) core_snd)
  have hG := gapP_vv_isolated_sum_sq m q hF core_fst core_snd fstWord_length_le
  let G : Word → Int := fun z =>
    let n := (fstWord z).length
    let mVal := m.eval n
    let wBits := (mVal + 1) * (mVal + 1)
    ∑ idx : Fin (mVal + 1), ∑ r : Fin (6 * 2),
      (∑ y : Fin (2 ^ mVal),
        if affineHashZero mVal (vvScale idx.val)
            (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val)) (unaryWord wBits) (sndWord z))
            (wordOfFin mVal y) = true
        then F (pairWord z (wordOfFin mVal y)) else 0) ^ 2
  let A : Lang := fun z => decide (G z ≠ 0)
  have hA : InCoCeqP A := ⟨G, hG, fun z => by simp [A]⟩
  refine ⟨R, A, hA, fun x => ?_⟩
  constructor
  · intro hLx
    let S : Finset (Fin (2 ^ m.eval x.length)) :=
      Finset.univ.filter (fun y => L' (pairWord x (wordOfFin (m.eval x.length) y)) = true)
    have hS : S.Nonempty := by
      rcases (hspec x).mp hLx with ⟨y, hy⟩
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
    have hvv := vv_grid_isolation_exp (m.eval x.length) 2 S hS
    have hfail_sub : (Finset.univ.filter (fun H : Fin (2 ^ R.eval x.length) =>
        A (pairWord x (wordOfFin (R.eval x.length) H)) = false)).card ≤
      (Finset.univ.filter (fun H : Fin (2 ^ R.eval x.length) =>
        ∀ (idx : Fin (m.eval x.length + 1)) (r : Fin (6 * 2)),
          let j := idx.val * (6 * 2) + r.val
          (S.filter (fun y =>
            affineHashZero (m.eval x.length) (vvScale idx.val)
              (sliceChunk (unaryWord j) (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                (wordOfFin (R.eval x.length) H))
              (wordOfFin (m.eval x.length) y) = true)).card ≠ 1)).card := by
      refine Finset.card_le_card fun H hH => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
      intro idx r hcard1
      rcases Finset.card_eq_one.mp hcard1 with ⟨yStar, hyStar⟩
      have hyStar_mem : yStar ∈ S.filter (fun y =>
          affineHashZero (m.eval x.length) (vvScale idx.val)
            (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
              (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
              (wordOfFin (R.eval x.length) H))
            (wordOfFin (m.eval x.length) y) = true) := by
        rw [hyStar]; exact Finset.mem_singleton_self yStar
      have hyStarS : L' (pairWord x (wordOfFin (m.eval x.length) yStar)) = true :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hyStar_mem).1).2
      have hyStarH : affineHashZero (m.eval x.length) (vvScale idx.val)
          (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
            (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
            (wordOfFin (R.eval x.length) H))
          (wordOfFin (m.eval x.length) yStar) = true := (Finset.mem_filter.mp hyStar_mem).2
      have hgStar : g (pairWord x (wordOfFin (m.eval x.length) yStar)) ≠ 0 :=
        (hgSpec _).mp hyStarS
      have hsum_eq : (∑ y : Fin (2 ^ m.eval x.length),
          if affineHashZero (m.eval x.length) (vvScale idx.val)
              (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
                (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                (wordOfFin (R.eval x.length) H))
              (wordOfFin (m.eval x.length) y) = true
          then F (pairWord (pairWord x (wordOfFin (R.eval x.length) H)) (wordOfFin (m.eval x.length) y))
          else 0) = g (pairWord x (wordOfFin (m.eval x.length) yStar)) := by
        have hpt : ∀ y : Fin (2 ^ m.eval x.length),
            (if affineHashZero (m.eval x.length) (vvScale idx.val)
                (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
                  (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                  (wordOfFin (R.eval x.length) H))
                (wordOfFin (m.eval x.length) y) = true
            then F (pairWord (pairWord x (wordOfFin (R.eval x.length) H)) (wordOfFin (m.eval x.length) y))
            else 0) =
            if y = yStar then g (pairWord x (wordOfFin (m.eval x.length) yStar)) else 0 := by
          intro y
          dsimp only [F]; rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord]
          by_cases hy : y = yStar
          · subst hy; simp [hyStarH]
          · simp only [hy, ↓reduceIte]
            split_ifs with hzh
            · by_contra hne
              have hLy : L' (pairWord x (wordOfFin (m.eval x.length) y)) = true := (hgSpec _).mpr hne
              have hmem : y ∈ S.filter (fun y' =>
                  affineHashZero (m.eval x.length) (vvScale idx.val)
                    (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
                      (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                      (wordOfFin (R.eval x.length) H))
                    (wordOfFin (m.eval x.length) y') = true) :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hLy⟩, hzh⟩
              rw [hyStar, Finset.mem_singleton] at hmem
              exact hy hmem
            · rfl
        simp_rw [hpt]; simp
      have hG0 : G (pairWord x (wordOfFin (R.eval x.length) H)) = 0 := by
        simpa [A] using hH
      dsimp only [G] at hG0
      rw [fstWord_pairWord, sndWord_pairWord] at hG0
      have hinner0 : (∑ r' : Fin (6 * 2),
          (∑ y : Fin (2 ^ m.eval x.length),
            if affineHashZero (m.eval x.length) (vvScale idx.val)
                (sliceChunk (unaryWord (idx.val * (6 * 2) + r'.val))
                  (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                  (wordOfFin (R.eval x.length) H))
                (wordOfFin (m.eval x.length) y) = true
            then F (pairWord (pairWord x (wordOfFin (R.eval x.length) H)) (wordOfFin (m.eval x.length) y))
            else 0) ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp
          hG0 idx (Finset.mem_univ idx)
      have hterm0 := (finset_sum_sq_eq_zero_iff Finset.univ _).mp hinner0 r (Finset.mem_univ r)
      rw [hsum_eq] at hterm0
      exact hgStar hterm0
    have hpart : acceptCount A R x +
        (Finset.univ.filter (fun H : Fin (2 ^ R.eval x.length) =>
          A (pairWord x (wordOfFin (R.eval x.length) H)) = false)).card = 2 ^ R.eval x.length := by
      unfold acceptCount
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      have h1 : ∀ H : Fin (2 ^ R.eval x.length),
          (if A (pairWord x (wordOfFin (R.eval x.length) H)) = true then 1 else 0) +
          (if A (pairWord x (wordOfFin (R.eval x.length) H)) = false then 1 else 0) = 1 := by
        intro H; cases A _ <;> rfl
      simp_rw [h1]; simp
    have h4fail : 4 * (Finset.univ.filter (fun H : Fin (2 ^ R.eval x.length) =>
        A (pairWord x (wordOfFin (R.eval x.length) H)) = false)).card ≤ 2 ^ R.eval x.length :=
      le_trans (Nat.mul_le_mul_left 4 hfail_sub) hvv
    omega
  · intro hLx H
    have hall0 : ∀ y : Fin (2 ^ m.eval x.length), g (pairWord x (wordOfFin (m.eval x.length) y)) = 0 := by
      intro y; by_contra hne
      have hLy := (hgSpec _).mpr hne
      have ht := (hspec x).mpr ⟨y, hLy⟩
      rw [hLx] at ht; cases ht
    have hG0 : G (pairWord x (wordOfFin (R.eval x.length) H)) = 0 := by
      dsimp only [G]; rw [fstWord_pairWord, sndWord_pairWord]
      refine Finset.sum_eq_zero fun idx _ => Finset.sum_eq_zero fun r _ => ?_
      have hsum0 : (∑ y : Fin (2 ^ m.eval x.length),
          if affineHashZero (m.eval x.length) (vvScale idx.val)
              (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
                (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                (wordOfFin (R.eval x.length) H))
              (wordOfFin (m.eval x.length) y) = true
          then F (pairWord (pairWord x (wordOfFin (R.eval x.length) H)) (wordOfFin (m.eval x.length) y))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        dsimp only [F]; rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, hall0 y]
        split_ifs <;> rfl
      rw [hsum0]; ring
    simp [A, hG0]

end PNP.TO92UnifiedIsolationAndPHCollapseCore
