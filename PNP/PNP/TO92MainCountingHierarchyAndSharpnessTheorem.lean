/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license.
See LICENSE for details.

Seinosuke Toda & Mitsunori Ogiwara (1992),
"Counting Classes Are at Least as Hard as the Polynomial-Time Hierarchy",
SIAM Journal on Computing 21(2):316–328 (doi:10.1137/0221023);
conference version in 6th IEEE Structure in Complexity Theory Conference (SCT '91),
pp. 2–12 (doi:10.1109/sct.1991.160238).

Main flagship theorems, one-sided C=P hierarchy inclusions (`NP ⊆ R·C=P`, `Π_2^P ⊆ R·C=P`),
sharpness counterexamples (composite-modulus failure of Fermat's indicator and cancellation
without isolation), and executable `decide` witnesses.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.TO92CountingOperatorsAndAmplificationCore
import PNP.TO92UnifiedIsolationAndPHCollapseCore

/-!
# Toda–Ogiwara (1992): Main Counting-Class Hardness Theorems & Sharpness

This module assembles the flagship theorems of Toda and Ogiwara (1992, `doi:10.1137/0221023`;
SCT '91, `doi:10.1109/sct.1991.160238`) from the unified `BP`-operator calculus and pure-`Nat`
Valiant–Vazirani isolation core in `PNP.TO92UnifiedIsolationAndPHCollapseCore`:

1. **One-Sided `C=P` Inclusions:** `NP ⊆ R·C=P`, `∀ · R · C=P ⊆ R · C=P`, and `Π_2^P ⊆ R·C=P`.
2. **Flagship Theorem 1 (`to92_ph_subset_bp_modP_all_primes`):** For every prime `p`,
   `PH ⊆ BP·Mod_p P` (explicitly instantiated at `p = 2` for `BP·⊕P` and `p = 3` for `BP·Mod_3 P`).
3. **Flagship Theorem 2 (`to92_ph_subset_bp_ceqP_and_bp_PP`):** Every level of `PH` lies in
   `BP·C=P ∩ BP·PP` via pure-`Int` `{0, 1}`-valued Valiant–Vazirani isolation without modulus
   boosting.
4. **Flagship Theorem 3 (`to92_bp_ceqP_subset_bp_PP_and_one_sided_coCeqP`):** Exact containment
   chain `C=P ∪ co-C=P ⊆ PP`, `BP·C=P ⊆ BP·PP`, `BP·co-C=P ⊆ BP·PP`, `∃ · co-C=P ⊆ R · co-C=P`,
   `∀ · C=P ⊆ C=P`, `NP ⊆ R·C=P`, `Π_2^P ⊆ R·C=P`, and `BP · (BP · Mod_p P) = BP · Mod_p P`.
5. **Sharpness & Executable `decide` Witnesses:** Composite modulus failure at `p = 4`
   (`2 ^ (4 - 1) % 4 = 0` despite `2 % 4 ≠ 0`), sum cancellation without isolation
   (`f = [1, -1]` has `∑ f = 0` yet `∑ f^2 = 2 ≠ 0`), and concrete `decide`-verified isolation
   and Fermat-indicator tables.
-/

namespace PNP.TO92MainCountingHierarchyAndSharpnessTheorem

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord fstWord_pairWord sndWord_pairWord
  pairWord_length fstWord_length_le)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_fst core_snd core_fst_of core_snd_of
  core_pair core_comp)
open PNP.OgiwaraWatanabePeqNPTheorem (unaryWord unaryWord_length dropUnaryW dropUnaryW_eq
  core_dropUnaryW takeUnaryW takeUnaryW_eq core_takeUnaryW)
open PNP.TO92CountingOperatorsAndAmplificationCore
open PNP.TO92UnifiedIsolationAndPHCollapseCore

/-! ## Section 1: One-Sided `C=P` Hierarchy Inclusions (`NP ⊆ R·C=P` and `Π_2^P ⊆ R·C=P`) -/

/-- **One-Sided `NP ⊆ R·C=P` (`to92_np_subset_r_ceqP`):**
Valiant–Vazirani isolation over `{0, 1}` witness indicators reduces every `NP` language to `R·C=P`
with zero false positives (`1 - G = ∏ (1 - ∑ [V]) = 0` iff some trial isolates a unique witness). -/
theorem to92_np_subset_r_ceqP {L : Lang} (hL : InNP L) : InR InCeqP L := by
  rcases hL with ⟨m, V, hV, hspec⟩
  let q : PolyExpr := .const 2
  let R : PolyExpr := vvGridBitsExpr m q
  let F : Word → Int := fun u =>
    if V (pairWord (fstWord (fstWord u)) (sndWord u)) = true then 1 else 0
  have hF : InGapP F :=
    gapP_mul_inP (gapP_const 1)
      (inP_closedUnderPolyPullback hV (core_pair (core_fst_of core_fst) core_snd))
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
  let A : Lang := fun z => decide (1 - G z = 0)
  have hA : InCeqP A := ⟨fun z => 1 - G z, gapP_sub (gapP_const 1) hG, fun z => by simp [A]⟩
  refine ⟨R, A, hA, fun x => ?_⟩
  constructor
  · intro hLx
    let S : Finset (Fin (2 ^ m.eval x.length)) :=
      Finset.univ.filter (fun y => V (pairWord x (wordOfFin (m.eval x.length) y)) = true)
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
      have hyStarS : V (pairWord x (wordOfFin (m.eval x.length) yStar)) = true :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hyStar_mem).1).2
      have hyStarH : affineHashZero (m.eval x.length) (vvScale idx.val)
          (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
            (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
            (wordOfFin (R.eval x.length) H))
          (wordOfFin (m.eval x.length) yStar) = true := (Finset.mem_filter.mp hyStar_mem).2
      have hsum1 : (∑ y : Fin (2 ^ m.eval x.length),
          if affineHashZero (m.eval x.length) (vvScale idx.val)
              (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
                (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                (wordOfFin (R.eval x.length) H))
              (wordOfFin (m.eval x.length) y) = true
          then F (pairWord (pairWord x (wordOfFin (R.eval x.length) H)) (wordOfFin (m.eval x.length) y))
          else 0) = 1 := by
        have hpt : ∀ y : Fin (2 ^ m.eval x.length),
            (if affineHashZero (m.eval x.length) (vvScale idx.val)
                (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
                  (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                  (wordOfFin (R.eval x.length) H))
                (wordOfFin (m.eval x.length) y) = true
            then F (pairWord (pairWord x (wordOfFin (R.eval x.length) H)) (wordOfFin (m.eval x.length) y))
            else 0) = if y = yStar then (1 : Int) else 0 := by
          intro y
          dsimp only [F]; rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord]
          by_cases hy : y = yStar
          · subst hy; simp [hyStarH, hyStarS]
          · simp only [hy, ↓reduceIte]
            split_ifs with hzh hVy
            · have hmem : y ∈ S.filter (fun y' =>
                  affineHashZero (m.eval x.length) (vvScale idx.val)
                    (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
                      (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                      (wordOfFin (R.eval x.length) H))
                    (wordOfFin (m.eval x.length) y') = true) :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hVy⟩, hzh⟩
              rw [hyStar, Finset.mem_singleton] at hmem
              exact (hy hmem).elim
            · rfl
            · rfl
        simp_rw [hpt]; simp
      have hG1 : G (pairWord x (wordOfFin (R.eval x.length) H)) = 1 := by
        dsimp only [G]; rw [fstWord_pairWord, sndWord_pairWord]
        have hprod0 : (∏ idx' : Fin (m.eval x.length + 1), ∏ r' : Fin (6 * 2),
            (1 - ∑ y : Fin (2 ^ m.eval x.length),
              if affineHashZero (m.eval x.length) (vvScale idx'.val)
                  (sliceChunk (unaryWord (idx'.val * (6 * 2) + r'.val))
                    (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                    (wordOfFin (R.eval x.length) H))
                  (wordOfFin (m.eval x.length) y) = true
              then F (pairWord (pairWord x (wordOfFin (R.eval x.length) H)) (wordOfFin (m.eval x.length) y))
              else 0)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ idx) ?_
          refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
          rw [hsum1, sub_self]
        rw [hprod0, sub_zero]
      have hAt : A (pairWord x (wordOfFin (R.eval x.length) H)) = true := by simp [A, hG1]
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
        A (pairWord x (wordOfFin (R.eval x.length) H)) = false)).card ≤ 2 ^ R.eval x.length :=
      le_trans (Nat.mul_le_mul_left 4 hfail_sub) hvv
    omega
  · intro hLx H
    have hallF : ∀ y : Fin (2 ^ m.eval x.length),
        V (pairWord x (wordOfFin (m.eval x.length) y)) = false := by
      intro y
      cases hVy : V (pairWord x (wordOfFin (m.eval x.length) y)) with
      | false => rfl
      | true =>
          have ht := (hspec x).mpr ⟨y, hVy⟩
          rw [hLx] at ht; cases ht
    have hG0 : G (pairWord x (wordOfFin (R.eval x.length) H)) = 0 := by
      dsimp only [G]; rw [fstWord_pairWord, sndWord_pairWord]
      have hprod1 : (∏ idx : Fin (m.eval x.length + 1), ∏ r : Fin (6 * 2),
          (1 - ∑ y : Fin (2 ^ m.eval x.length),
            if affineHashZero (m.eval x.length) (vvScale idx.val)
                (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
                  (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                  (wordOfFin (R.eval x.length) H))
                (wordOfFin (m.eval x.length) y) = true
            then F (pairWord (pairWord x (wordOfFin (R.eval x.length) H)) (wordOfFin (m.eval x.length) y))
            else 0)) = 1 := by
        refine Finset.prod_eq_one fun idx _ => Finset.prod_eq_one fun r _ => ?_
        have hsum0 : (∑ y : Fin (2 ^ m.eval x.length),
            if affineHashZero (m.eval x.length) (vvScale idx.val)
                (sliceChunk (unaryWord (idx.val * (6 * 2) + r.val))
                  (unaryWord ((m.eval x.length + 1) * (m.eval x.length + 1)))
                  (wordOfFin (R.eval x.length) H))
                (wordOfFin (m.eval x.length) y) = true
            then F (pairWord (pairWord x (wordOfFin (R.eval x.length) H)) (wordOfFin (m.eval x.length) y))
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_
          dsimp only [F]; rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, hallF y]
          simp
        rw [hsum0, sub_zero]
      rw [hprod1, sub_self]
    simp [A, hG0]

/-- **One-Sided Universal Closure (`to92_forall_r_ceqP_in_r_ceqP`):**
`∀ · R · C=P ⊆ R · C=P` via `r_ceqP_amplification`, union bound across `2^m` branches, and
deterministic `∀ · C=P ⊆ C=P` (`ceqP_closed_under_exp_forall`). -/
theorem to92_forall_r_ceqP_in_r_ceqP {L : Lang} (hL : ForallOp (InR InCeqP) L) :
    InR InCeqP L := by
  rcases hL with ⟨m, L', hL', hspec⟩
  rcases (r_ceqP_amplification L').mp hL' (.add m (.const 2)) with ⟨r₁, A, hA, hAspec⟩
  let r : PolyExpr := r₁.comp (PolyExpr.pairLen m)
  let B : Lang := fun z =>
    decide (∀ y : Fin (2 ^ m.eval (fstWord z).length),
      A (pairWord (pairWord (fstWord z) (wordOfFin (m.eval (fstWord z).length) y)) (sndWord z)) = true)
  have hB : InCeqP B := by
    apply ceqP_closed_under_exp_forall
    let inner : Lang := fun p =>
      let z := fstWord p
      let yW := sndWord p
      if allFalse (dropUnaryW (unaryWord (m.eval (fstWord z).length)) yW) then
        A (pairWord (pairWord (fstWord z) (takeUnaryW (unaryWord (m.eval (fstWord z).length)) yW)) (sndWord z))
      else true
    have hinner : InCeqP inner := by
      let pPad : Lang := fun p =>
        allFalse (dropUnaryW (unaryWord (m.eval (fstWord (fstWord p)).length)) (sndWord p))
      have hpPad : InP pPad :=
        core_allFalse (core_dropUnaryW (core_comp (core_polyExpr_unary m) (core_fst_of core_fst)) core_snd)
      let tr : Word → Word := fun p =>
        pairWord (pairWord (fstWord (fstWord p))
          (takeUnaryW (unaryWord (m.eval (fstWord (fstWord p)).length)) (sndWord p))) (sndWord (fstWord p))
      have htr : CorePolyTimeFn tr :=
        core_pair (core_pair (core_fst_of core_fst)
          (core_takeUnaryW (core_comp (core_polyExpr_unary m) (core_fst_of core_fst)) core_snd))
          (core_snd_of core_fst)
      rcases hA with ⟨g, hg, hgs⟩
      refine ⟨fun p => if pPad p = true then g (tr p) else 0,
        gapP_mul_inP (gapP_pullback hg htr) hpPad, fun p => ?_⟩
      dsimp only [inner, pPad, tr]
      split_ifs <;> simp [hgs]
    refine ⟨m, inner, hinner, fun z => ?_⟩
    have hml : m.eval (fstWord z).length ≤ m.eval z.length := m.eval_mono (fstWord_length_le z)
    have hQ : m.eval (fstWord z).length + (m.eval z.length - m.eval (fstWord z).length) = m.eval z.length :=
      Nat.add_sub_of_le hml
    let e := (joinFinEquiv (m.eval (fstWord z).length) (m.eval z.length - m.eval (fstWord z).length)).trans
      (finCongr (congrArg (2 ^ ·) hQ))
    have hword : ∀ p, wordOfFin (m.eval z.length) (e p) =
        wordOfFin (m.eval (fstWord z).length) p.1 ++
          wordOfFin (m.eval z.length - m.eval (fstWord z).length) p.2 := by
      intro ⟨u, v⟩
      simp only [e, Equiv.trans_apply, joinFinEquiv, Equiv.coe_fn_mk]
      rw [wordOfFin_finCongr hQ, wordOfFin_joinFin]
    simp only [B, decide_eq_true_eq]
    constructor
    · intro hall yFull
      let p := e.symm yFull
      have hew : wordOfFin (m.eval z.length) yFull =
          wordOfFin (m.eval (fstWord z).length) p.1 ++
            wordOfFin (m.eval z.length - m.eval (fstWord z).length) p.2 := by
        simpa [p] using hword (e.symm yFull)
      dsimp only [inner]
      rw [fstWord_pairWord, sndWord_pairWord, dropUnaryW_eq, takeUnaryW_eq, unaryWord_length, hew,
        List.drop_left' (wordOfFin_length _ _), List.take_left' (wordOfFin_length _ _)]
      split_ifs
      · exact hall p.1
      · rfl
    · intro hall y
      have hy0 := hall (e (y, ⟨0, Nat.two_pow_pos _⟩))
      have h0 : wordOfFin (m.eval z.length - m.eval (fstWord z).length) ⟨0, Nat.two_pow_pos _⟩ =
          List.replicate (m.eval z.length - m.eval (fstWord z).length) false := by
        have hl : ∀ k : Nat, wordOfFin k ⟨0, Nat.two_pow_pos k⟩ = List.replicate k false := by
          intro k; induction k with
          | zero => rfl
          | succ k ih =>
              simp only [wordOfFin, Nat.zero_mod, zero_ne_one, decide_false, Nat.zero_div,
                List.replicate_succ]
              exact congrArg (false :: ·) ih
        exact hl _
      have haf : allFalse (List.replicate (m.eval z.length - m.eval (fstWord z).length) false) = true := by
        rw [allFalse_eq_true_iff]; simp
      dsimp only [inner] at hy0
      rw [fstWord_pairWord, sndWord_pairWord, dropUnaryW_eq, takeUnaryW_eq, unaryWord_length,
        hword (y, ⟨0, Nat.two_pow_pos _⟩), List.drop_left' (wordOfFin_length _ _),
        List.take_left' (wordOfFin_length _ _), h0, haf] at hy0
      simpa only [↓reduceIte] using hy0
  refine ⟨r, B, hB, fun x => ?_⟩
  have hB_iff : ∀ ρ : Fin (2 ^ r.eval x.length),
      B (pairWord x (wordOfFin (r.eval x.length) ρ)) = true ↔
      ∀ y : Fin (2 ^ m.eval x.length),
        A (pairWord (pairWord x (wordOfFin (m.eval x.length) y)) (wordOfFin (r.eval x.length) ρ)) = true := by
    intro ρ
    have hgen : ∀ z : Word, fstWord z = x → sndWord z = wordOfFin (r.eval x.length) ρ →
        (B z = true ↔ ∀ y : Fin (2 ^ m.eval x.length),
          A (pairWord (pairWord x (wordOfFin (m.eval x.length) y)) (wordOfFin (r.eval x.length) ρ)) = true) := by
      intro z hfz hsz
      dsimp only [B]
      rw [decide_eq_true_eq, hsz]
      have hlen_eq : m.eval (fstWord z).length = m.eval x.length := by rw [hfz]
      constructor
      · intro hall y
        have hy := hall (finCongr (congrArg (2 ^ ·) hlen_eq.symm) y)
        rw [wordOfFin_finCongr hlen_eq.symm] at hy
        simpa only [hfz] using hy
      · intro hall y
        have hy := hall (finCongr (congrArg (2 ^ ·) hlen_eq) y)
        rw [wordOfFin_finCongr hlen_eq] at hy
        simpa only [hfz] using hy
    exact hgen (pairWord x (wordOfFin (r.eval x.length) ρ)) (fstWord_pairWord _ _) (sndWord_pairWord _ _)
  constructor
  · intro hLx
    have hallT : ∀ y : Fin (2 ^ m.eval x.length),
        L' (pairWord x (wordOfFin (m.eval x.length) y)) = true := (hspec x).mp hLx
    have hfail_sub : (Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
        B (pairWord x (wordOfFin (r.eval x.length) ρ)) = false)).card ≤
      ∑ y : Fin (2 ^ m.eval x.length),
        (Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
          A (pairWord (pairWord x (wordOfFin (m.eval x.length) y)) (wordOfFin (r.eval x.length) ρ)) ≠
            L' (pairWord x (wordOfFin (m.eval x.length) y)))).card := by
      have hinc : Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
          B (pairWord x (wordOfFin (r.eval x.length) ρ)) = false) ⊆
        Finset.univ.biUnion (fun y : Fin (2 ^ m.eval x.length) =>
          Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
            A (pairWord (pairWord x (wordOfFin (m.eval x.length) y)) (wordOfFin (r.eval x.length) ρ)) ≠
              L' (pairWord x (wordOfFin (m.eval x.length) y)))) := by
        intro ρ hρ
        have hBf : B (pairWord x (wordOfFin (r.eval x.length) ρ)) = false := (Finset.mem_filter.mp hρ).2
        have hnot : ¬(∀ y : Fin (2 ^ m.eval x.length),
            A (pairWord (pairWord x (wordOfFin (m.eval x.length) y)) (wordOfFin (r.eval x.length) ρ)) = true) :=
          fun hall => by rw [(hB_iff ρ).mpr hall] at hBf; cases hBf
        rcases Classical.not_forall.mp hnot with ⟨y, hy⟩
        exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y,
          Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, by rw [hallT y]; exact hy⟩⟩
      exact le_trans (Finset.card_le_card hinc) Finset.card_biUnion_le
    have hterm : ∀ y : Fin (2 ^ m.eval x.length),
        2 ^ (m.eval x.length + 2) *
          (Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
            A (pairWord (pairWord x (wordOfFin (m.eval x.length) y)) (wordOfFin (r.eval x.length) ρ)) ≠
              L' (pairWord x (wordOfFin (m.eval x.length) y)))).card ≤ 2 ^ r.eval x.length := by
      intro y
      let xy := pairWord x (wordOfFin (m.eval x.length) y)
      have hlen : r₁.eval xy.length = r.eval x.length := by simp [xy, r, pairWord_length]
      have hxy_ge : x.length ≤ xy.length := by simp [xy, pairWord_length]; omega
      have hqle : m.eval x.length + 2 ≤ (PolyExpr.add m (.const 2)).eval xy.length := by
        simp only [PolyExpr.eval]; exact Nat.add_le_add_right (m.eval_mono hxy_ge) 2
      have herr_y := (hAspec xy).1 (hallT y)
      unfold errCount at herr_y
      rw [card_filter_wordOfFin_cast hlen (fun w => A (pairWord xy w) ≠ L' xy), hlen] at herr_y
      exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hqle)) herr_y
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2 ^ m.eval x.length))))
      fun y _ => hterm y
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.pow_add] at hsum
    have h4fail : 4 * (Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
        B (pairWord x (wordOfFin (r.eval x.length) ρ)) = false)).card ≤ 2 ^ r.eval x.length := by
      have h1 : 2 ^ m.eval x.length * (4 * (Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
          B (pairWord x (wordOfFin (r.eval x.length) ρ)) = false)).card) ≤
          2 ^ m.eval x.length * 2 ^ r.eval x.length := by
        calc
          _ = (2 ^ m.eval x.length * 2 ^ 2) * _ := by ring
          _ ≤ (2 ^ m.eval x.length * 2 ^ 2) * ∑ y, _ := Nat.mul_le_mul_left _ hfail_sub
          _ ≤ 2 ^ m.eval x.length * 2 ^ r.eval x.length := hsum
      exact Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos _)
    have hpart : acceptCount B r x +
        (Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
          B (pairWord x (wordOfFin (r.eval x.length) ρ)) = false)).card = 2 ^ r.eval x.length := by
      unfold acceptCount
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      have h1 : ∀ ρ : Fin (2 ^ r.eval x.length),
          (if B (pairWord x (wordOfFin (r.eval x.length) ρ)) = true then 1 else 0) +
          (if B (pairWord x (wordOfFin (r.eval x.length) ρ)) = false then 1 else 0) = 1 := by
        intro ρ; cases B _ <;> rfl
      simp_rw [h1]; simp
    omega
  · intro hLx ρ
    have hexF : ∃ y : Fin (2 ^ m.eval x.length),
        L' (pairWord x (wordOfFin (m.eval x.length) y)) = false := by
      have hnot : ¬(∀ y : Fin (2 ^ m.eval x.length),
          L' (pairWord x (wordOfFin (m.eval x.length) y)) = true) := fun hall => by
        have ht := (hspec x).mpr hall
        rw [hLx] at ht; cases ht
      rcases Classical.not_forall.mp hnot with ⟨y, hy⟩
      exact ⟨y, Bool.eq_false_iff.mpr hy⟩
    rcases hexF with ⟨y₀, hy₀⟩
    let xy₀ := pairWord x (wordOfFin (m.eval x.length) y₀)
    have hlen : r₁.eval xy₀.length = r.eval x.length := by simp [xy₀, r, pairWord_length]
    let ρ' : Fin (2 ^ r₁.eval xy₀.length) := finCongr (congrArg (2 ^ ·) hlen.symm) ρ
    have hAf : A (pairWord xy₀ (wordOfFin (r.eval x.length) ρ)) = false := by
      have hw : wordOfFin (r₁.eval xy₀.length) ρ' = wordOfFin (r.eval x.length) ρ :=
        wordOfFin_finCongr hlen.symm ρ
      rw [← hw]
      exact (hAspec xy₀).2 hy₀ ρ'
    cases hBv : B (pairWord x (wordOfFin (r.eval x.length) ρ)) with
    | false => rfl
    | true =>
        have hAt := (hB_iff ρ).mp hBv y₀
        rw [hAf] at hAt; cases hAt

/-- **One-Sided `Π_2^P ⊆ R·C=P` (`to92_pi2_subset_r_ceqP`):**
Combining `NP ⊆ R·C=P` with `∀ · R · C=P ⊆ R · C=P` yields `Π_2^P ⊆ R·C=P`. -/
theorem to92_pi2_subset_r_ceqP {L : Lang} (hL : InPiP 2 L) : InR InCeqP L := by
  rcases hL with ⟨m, L', hL', hs⟩
  exact to92_forall_r_ceqP_in_r_ceqP ⟨m, L', to92_np_subset_r_ceqP hL', hs⟩

/-! ## Section 2: Flagship Toda–Ogiwara (1992) Counting-Class Hardness Theorems -/

/-- **Flagship Theorem 1 (`to92_ph_subset_bp_modP_all_primes`):**
For every prime `p`, every level of the Polynomial-Time Hierarchy (`Σ_k^P` and `Π_k^P`) and the
full union `PH` lie inside `BP·Mod_p P` (Toda–Ogiwara 1992, `doi:10.1137/0221023`). -/
theorem to92_ph_subset_bp_modP_all_primes :
    (∀ p : Nat, Nat.Prime p →
      ∀ k : Nat, ∀ L : Lang,
        (InSigmaP k L → InBP (InModP p) L) ∧ (InPiP k L → InBP (InModP p) L)) ∧
    (∀ p : Nat, Nat.Prime p → ∀ L : Lang, InPH L → InBP (InModP p) L) := by
  refine ⟨fun p hp k L => ⟨(to92_ph_subset_bp_modP hp k).1 L, (to92_ph_subset_bp_modP hp k).2 L⟩,
    fun p hp L ⟨k, hk⟩ => (to92_ph_subset_bp_modP hp k).1 L hk⟩

/-- Explicit instantiation of Flagship Theorem 1 at `p = 2` (`PH ⊆ BP·⊕P`) and `p = 3`
(`PH ⊆ BP·Mod_3 P`). -/
theorem to92_ph_subset_bp_parity_and_mod3 :
    (∀ k : Nat, ∀ L : Lang,
      (InSigmaP k L → InBP InParityP L) ∧ (InPiP k L → InBP InParityP L)) ∧
    (∀ k : Nat, ∀ L : Lang,
      (InSigmaP k L → InBP (InModP 3) L) ∧ (InPiP k L → InBP (InModP 3) L)) := by
  exact ⟨fun k L => to92_ph_subset_bp_modP_all_primes.1 2 Nat.prime_two k L,
         fun k L => to92_ph_subset_bp_modP_all_primes.1 3 Nat.prime_three k L⟩

/-- **Flagship Theorem 2 (`to92_ph_subset_bp_ceqP_and_bp_PP`):**
Every level `Σ_k^P`, `Π_k^P`, and the full Polynomial-Time Hierarchy `PH` lie in both `BP·C=P`
and `BP·PP` via pure-`Int` `{0, 1}`-valued Valiant–Vazirani isolation
(Toda–Ogiwara 1992, `doi:10.1137/0221023`). -/
theorem to92_ph_subset_bp_ceqP_and_bp_PP :
    (∀ k : Nat, ∀ L : Lang,
      (InSigmaP k L → InBP InCeqP L ∧ InBP InPP L) ∧
      (InPiP k L → InBP InCeqP L ∧ InBP InPP L)) ∧
    (∀ L : Lang, InPH L → InBP InCeqP L ∧ InBP InPP L) := by
  refine ⟨fun k L =>
      ⟨fun h => ⟨(to92_ph_subset_bp_ceqP k).1 L h, (to92_ph_subset_bp_PP k).1 L h⟩,
       fun h => ⟨(to92_ph_subset_bp_ceqP k).2 L h, (to92_ph_subset_bp_PP k).2 L h⟩⟩,
    fun L ⟨k, hk⟩ => ⟨(to92_ph_subset_bp_ceqP k).1 L hk, (to92_ph_subset_bp_PP k).1 L hk⟩⟩

/-- **Flagship Theorem 3 (`to92_bp_ceqP_subset_bp_PP_and_one_sided_coCeqP`):**
Unites the exact counting-class containment chain, deterministic universal closure of `C=P`,
one-sided randomized isolation for `co-C=P`, `NP`, and `Π_2^P`, and `BP`-idempotence for every
prime modulus `p`. -/
theorem to92_bp_ceqP_subset_bp_PP_and_one_sided_coCeqP :
    (∀ L : Lang, (InCeqP L ∨ InCoCeqP L) → InPP L) ∧
    (∀ L : Lang, InBP InCeqP L → InBP InPP L) ∧
    (∀ L : Lang, InBP InCoCeqP L → InBP InPP L) ∧
    (∀ L : Lang, ExistsOp InCoCeqP L → InR InCoCeqP L) ∧
    (∀ L : Lang, ForallOp InCeqP L → InCeqP L) ∧
    (∀ L : Lang, InNP L → InR InCeqP L) ∧
    (∀ L : Lang, InPiP 2 L → InR InCeqP L) ∧
    (∀ p : Nat, Nat.Prime p → ∀ L : Lang, InBP (InBP (InModP p)) L ↔ InBP (InModP p) L) := by
  refine ⟨fun L h => h.elim ceqP_subset_pp coCeqP_subset_pp,
    fun _ h => bp_mono (fun _ hC => ceqP_subset_pp hC) h,
    fun _ h => bp_mono (fun _ hC => coCeqP_subset_pp hC) h,
    fun _ h => to92_exists_coCeqP_in_r_coCeqP h,
    fun _ h => ceqP_closed_under_exp_forall h,
    fun _ h => to92_np_subset_r_ceqP h,
    fun _ h => to92_pi2_subset_r_ceqP h,
    fun p hp L => bp_idempotent_of_majority_closed (modP_pullback p) (modP_closedUnderPolyOddMaj hp) L⟩

/-- Unified headline package combining all three Toda–Ogiwara (1992) flagship theorems. -/
theorem toda_ogiwara_1992_unified_counting_hardness :
    (∀ p : Nat, Nat.Prime p → ∀ L : Lang, InPH L → InBP (InModP p) L) ∧
    (∀ L : Lang, InPH L → InBP InCeqP L ∧ InBP InPP L) ∧
    (∀ L : Lang, ExistsOp InCoCeqP L → InR InCoCeqP L) ∧
    (∀ L : Lang, InPiP 2 L → InR InCeqP L) :=
  ⟨to92_ph_subset_bp_modP_all_primes.2,
   to92_ph_subset_bp_ceqP_and_bp_PP.2,
   fun _ h => to92_exists_coCeqP_in_r_coCeqP h,
   fun _ h => to92_pi2_subset_r_ceqP h⟩

/-! ## Section 3: Sharpness Counterexamples & Executable `decide` Witnesses -/

/-- **Composite-Modulus Sharpness (`composite_modulus_four_fermat_failure`):**
At composite modulus `p = 4`, `2 % 4 ≠ 0` yet `2 ^ (4 - 1) % 4 = 0` (and `2 * 2 % 4 = 0`),
demonstrating that primality in `fermat_indicator_nat` and `modP_fermat_indicator` is sharp. -/
theorem composite_modulus_four_fermat_failure :
    ¬Nat.Prime 4 ∧ 2 % 4 ≠ 0 ∧ (2 ^ (4 - 1)) % 4 = 0 ∧ (2 * 2) % 4 = 0 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **Isolation-Necessity Sharpness (`unisolated_sum_cancellation_witness`):**
Without isolation, two nonzero `Int` witnesses `f 0 = 1` and `f 1 = -1` cancel in the bare sum
(`∑ y, f y = 0`) even though `∃ y, f y ≠ 0`, whereas the sum of squares `∑ y, (f y) ^ 2 = 2 ≠ 0`
and every isolated singleton sum equals `f y* ≠ 0`. -/
theorem unisolated_sum_cancellation_witness :
    ∃ f : Fin 2 → Int,
      (∃ y : Fin 2, f y ≠ 0) ∧
      (∑ y : Fin 2, f y = 0) ∧
      (∑ y : Fin 2, (f y) ^ 2 ≠ 0) ∧
      (∀ y : Fin 2, (∑ z : Fin 2, if z = y then f z else 0) ≠ 0) := by
  refine ⟨fun i => if i.val = 0 then 1 else -1, ⟨0, by decide⟩, by decide, by decide, fun y => ?_⟩
  fin_cases y <;> decide

/-- Executable `decide` check of Fermat's `{0, 1}`-indicator `a ^ (p - 1) % p` on all residues for
primes `p ∈ {2, 3, 5}`. -/
theorem fermat_indicator_small_primes_decide :
    (∀ a : Fin 2, a.val ^ (2 - 1) % 2 = if a.val % 2 = 0 then 0 else 1) ∧
    (∀ a : Fin 3, a.val ^ (3 - 1) % 3 = if a.val % 3 = 0 then 0 else 1) ∧
    (∀ a : Fin 5, a.val ^ (5 - 1) % 5 = if a.val % 5 = 0 then 0 else 1) := by
  decide

/-- Executable `decide` witness that `∑ y : Fin 3, (f y)^2 = 0 ↔ ∀ y, f y = 0` on small `Int`
vectors in `{-2, -1, 0, 1, 2}^3`. -/
theorem sum_sq_zero_small_grid_decide :
    ∀ a b c : Fin 5,
      let fa : Int := (a.val : Int) - 2
      let fb : Int := (b.val : Int) - 2
      let fc : Int := (c.val : Int) - 2
      (fa ^ 2 + fb ^ 2 + fc ^ 2 = 0 ↔ fa = 0 ∧ fb = 0 ∧ fc = 0) := by
  decide

/-- Concrete `decide`-verified Valiant–Vazirani `GF(2)` isolation count at `m = 2`, `k = 2` for
the 2-element witness set `S = {0, 3} ⊆ Fin 4`: out of `2 ^ (2 * 3) = 64` affine `2 × 3` matrices,
strictly more than `64 / 8 = 8` isolate `S` (`8 * |Iso| ≥ 64`, in fact `|Iso| = 24`). -/
theorem vv_concrete_m2_k2_isolation_decide :
    let S : Finset (Fin (2 ^ 2)) := {⟨0, by decide⟩, ⟨3, by decide⟩}
    let isoCard := (Finset.univ.filter (fun H : Fin (2 ^ (2 * 3)) =>
      (S.filter (fun y =>
        affineHashZero 2 2 (wordOfFin (2 * 3) H) (wordOfFin 2 y) = true)).card = 1)).card
    isoCard = 24 ∧ 2 ^ (2 * 3) ≤ 8 * isoCard := by
  decide

/-- Concrete `decide`-verified Valiant–Vazirani `GF(2)` isolation count at `m = 3`, `k = 1` for
a 2-element witness set `S = {1, 6} ⊆ Fin 8`: out of `2 ^ (1 * 4) = 16` affine `1 × 4`
matrices, `|Iso| = 8` isolate `S`, matching exact uniform pairwise independence (`8 * 8 ≥ 16`). -/
theorem vv_concrete_m3_k1_isolation_decide :
    let S : Finset (Fin (2 ^ 3)) := {⟨1, by decide⟩, ⟨6, by decide⟩}
    let isoCard := (Finset.univ.filter (fun H : Fin (2 ^ (1 * 4)) =>
      (S.filter (fun y =>
        affineHashZero 3 1 (wordOfFin (1 * 4) H) (wordOfFin 3 y) = true)).card = 1)).card
    isoCard = 8 ∧ 2 ^ (1 * 4) ≤ 8 * isoCard := by
  decide

end PNP.TO92MainCountingHierarchyAndSharpnessTheorem
