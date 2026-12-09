/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.PZ24NullstellensatzCoeffLPAndDualCore

/-!
# Potechin–Zhang ('24) Recursive Unary Nullstellensatz Upper Bound for `PHP_n` (`Theorem 2 / 29`)

Formalizes the constructive divide-and-conquer unary (`±1` integer-coefficient) Nullstellensatz
proof of the pigeonhole principle `PHP_n` (`Theorem 2` and `Appendix B` `Theorem 29`) from
Potechin–Zhang (*ICALP '24*, `doi:10.4230/LIPIcs.ICALP.2024.117`), repairing all published
errata `[PZ24-E1]`:

1. **Published `Appendix B` Errata `[PZ24-E1]` (`Section 1`):**
   - Refutes the published recurrence `S(n) = 2^{2(n+1)} S(⌈(n+2)/2⌉)` (`pz24_erratum_e1_published_recurrence_loops`),
     which self-loops at `n = 2` and `n = 3` (`⌈(2+2)/2⌉ = 2`, `⌈(3+2)/2⌉ = 3`), alongside the
     odd-`k` floor-vs-ceiling mismatch at `k = 3` (`⌊3/2⌋ = 1 ≠ 2 = ⌊(3+1)/2⌋`), the missing `k = 2`
     case (`"If k = 1 ... If k > 2"`), `a ∈ [k]` vs `[k+1]`, and `2^{k+2}` vs `2^{k+1}` subsets.
   - Replaces the split at `k ≥ 2` with `k_L = ⌈k/2⌉ = (k + 1) / 2 < k` and `k_R = ⌊k/2⌋ = k / 2 < k`,
     proving the terminating recurrence `repairedPHPSizeRec k ≤ 2^{5k - 4}` (`k ≥ 1`) and
     `repairedPHPSizeRec n + (2^{n+1} - 1) ≤ 2^{5(n+1)}`.

2. **Constructive Divide-and-Conquer Unary `PHP_n` Refutation (`Sections 2–3`):**
   - `buildPHPHoleTerms` constructs the `±1`-coefficient weakening identity
     `∏_{p ∈ S} (1 - ∏_{h ∈ H} \bar{x}_{p,h}) = ∑_W c_W W` for arbitrary duplicate-free pigeon
     lists `S` (`|S| = k + 1`) and hole lists `H` (`|H| = k ≥ 1`).
   - `pigeonTelescopeTerms` adds the `2^{n+1} - 1` pigeon-axiom telescope terms
     `∑_j \bar{u}_j ∏_{i < j} (1 - \bar{u}_i)`.
   - `phpUnaryNSProof` (`Theorem 2` / `Theorem 29`) yields a certified `NSWeakeningProof R (phpTwinAxioms n)`
     over `ℤ`, `ℚ`, and `ℝ` whose coefficients all lie in `{-1, 1}` and whose `totalCoeffSize`
     satisfies `≤ 2^{5(n+1)}` (matching the `2^{\Theta(n)}` lower bound of `Theorem 1`).

3. **Concrete Finite-`n` Verification (`Section 4`):**
   - Exact term counts (`4, 23, 219` for `n = 1, 2, 3`), exhaustive Boolean `decide` checks
     across all assignments for `PHP_1` (`4` assignments), concrete witness `decide` checks and
     certified `eval_eq_one` verification for `PHP_2` (`64` assignments).
-/

namespace PNP.PZ24PHPUnaryNullstellensatzUBCore

open PNP.PZ24NullstellensatzCoeffLPAndDualCore

open PNP.PigeonholeTreeResolution
open PNP.PZ24NullstellensatzCoeffLPAndDualCore

/-! ## Section 1: `[PZ24-E1]` Refutation & Repaired Terminating Recurrence -/

/-- Published recursive index step `⌈(k + 2) / 2⌉` from `Appendix B` of PZ '24. -/
def publishedAppBRecStep (k : Nat) : Nat := (k + 2 + 1) / 2

/-- **`[PZ24-E1]` Refutation:** the published `Appendix B` recurrence `S(n) = 2^{2(n+1)} S(⌈(n+2)/2⌉)`
self-loops at `n = 2` and `n = 3`, and `⌊k/2⌋` differs from `⌊(k+1)/2⌋` at `k = 3`. -/
theorem pz24_erratum_e1_published_recurrence_loops :
    publishedAppBRecStep 2 = 2 ∧
    publishedAppBRecStep 3 = 3 ∧
    3 / 2 ≠ (3 + 1) / 2 := by
  decide

/-- Structural-fuel helper for `repairedPHPSizeRec` (`100%` kernel-reducible by `decide`). -/
def repairedPHPSizeRecAux : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, k =>
      if k ≤ 1 then 1
      else
        let kL := (k + 1) / 2
        let kR := k / 2
        2 ^ (k + 1) *
          max (2 ^ kR * repairedPHPSizeRecAux fuel kL)
            (2 ^ kL * repairedPHPSizeRecAux fuel kR)

/-- Repaired exact size recurrence bounding the divide-and-conquer hole-conflict proof on `k`
holes (`k_L = ⌈k/2⌉ = (k + 1) / 2 < k`, `k_R = ⌊k/2⌋ = k / 2 < k` for `k ≥ 2`). -/
def repairedPHPSizeRec (k : Nat) : Nat :=
  repairedPHPSizeRecAux k k

/-- Structural-fuel helper for `repairedPHPSizeUpperRec` (`100%` kernel-reducible by `decide`). -/
def repairedPHPSizeUpperRecAux : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, k =>
      if k ≤ 1 then 1
      else 2 ^ (k + 1 + (k + 1) / 2) * repairedPHPSizeUpperRecAux fuel ((k + 1) / 2)

/-- Simplified upper recurrence `S(k) = 2^{k + 1 + ⌈k/2⌉} S(⌈k/2⌉)` (`S(1) = 1`). -/
def repairedPHPSizeUpperRec (k : Nat) : Nat :=
  repairedPHPSizeUpperRecAux k k

private theorem repairedPHPSizeRecAux_stable :
    ∀ k f₁ f₂, k ≤ f₁ → k ≤ f₂ →
      repairedPHPSizeRecAux f₁ k = repairedPHPSizeRecAux f₂ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro f₁ f₂ hf₁ hf₂
      by_cases hk : k ≤ 1
      · rcases f₁ with _ | f₁'
        · have hk0 : k = 0 := by omega
          subst hk0
          rcases f₂ with _ | f₂' <;> simp [repairedPHPSizeRecAux]
        · rcases f₂ with _ | f₂'
          · have hk0 : k = 0 := by omega
            subst hk0
            simp [repairedPHPSizeRecAux]
          · simp [repairedPHPSizeRecAux, hk]
      · rcases f₁ with _ | f₁'
        · omega
        · rcases f₂ with _ | f₂'
          · omega
          · have hkL_lt : (k + 1) / 2 < k := by omega
            have hkR_lt : k / 2 < k := by omega
            have hkL_le1 : (k + 1) / 2 ≤ f₁' := by omega
            have hkL_le2 : (k + 1) / 2 ≤ f₂' := by omega
            have hkR_le1 : k / 2 ≤ f₁' := by omega
            have hkR_le2 : k / 2 ≤ f₂' := by omega
            simp only [repairedPHPSizeRecAux, hk, ↓reduceIte]
            rw [ih _ hkL_lt f₁' f₂' hkL_le1 hkL_le2,
              ih _ hkR_lt f₁' f₂' hkR_le1 hkR_le2]

private theorem repairedPHPSizeUpperRecAux_stable :
    ∀ k f₁ f₂, k ≤ f₁ → k ≤ f₂ →
      repairedPHPSizeUpperRecAux f₁ k = repairedPHPSizeUpperRecAux f₂ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro f₁ f₂ hf₁ hf₂
      by_cases hk : k ≤ 1
      · rcases f₁ with _ | f₁'
        · have hk0 : k = 0 := by omega
          subst hk0
          rcases f₂ with _ | f₂' <;> simp [repairedPHPSizeUpperRecAux]
        · rcases f₂ with _ | f₂'
          · have hk0 : k = 0 := by omega
            subst hk0
            simp [repairedPHPSizeUpperRecAux]
          · simp [repairedPHPSizeUpperRecAux, hk]
      · rcases f₁ with _ | f₁'
        · omega
        · rcases f₂ with _ | f₂'
          · omega
          · have hkL_lt : (k + 1) / 2 < k := by omega
            have hkL_le1 : (k + 1) / 2 ≤ f₁' := by omega
            have hkL_le2 : (k + 1) / 2 ≤ f₂' := by omega
            simp only [repairedPHPSizeUpperRecAux, hk, ↓reduceIte]
            rw [ih _ hkL_lt f₁' f₂' hkL_le1 hkL_le2]

/-- `repairedPHPSizeRec` unfolds cleanly at `k ≤ 1`. -/
theorem repairedPHPSizeRec_le_one {k : Nat} (hk : k ≤ 1) :
    repairedPHPSizeRec k = 1 := by
  unfold repairedPHPSizeRec
  rcases k with _ | k'
  · simp [repairedPHPSizeRecAux]
  · simp [repairedPHPSizeRecAux, hk]

/-- `repairedPHPSizeRec` unfolds cleanly at `k ≥ 2`. -/
theorem repairedPHPSizeRec_gt_one {k : Nat} (hk : 2 ≤ k) :
    repairedPHPSizeRec k =
      2 ^ (k + 1) *
        max (2 ^ (k / 2) * repairedPHPSizeRec ((k + 1) / 2))
          (2 ^ ((k + 1) / 2) * repairedPHPSizeRec (k / 2)) := by
  have hnot : ¬ k ≤ 1 := by omega
  rcases k with _ | k'
  · omega
  · unfold repairedPHPSizeRec
    simp only [repairedPHPSizeRecAux, hnot, ↓reduceIte]
    rw [repairedPHPSizeRecAux_stable _ k' _ (by omega) (le_refl _),
      repairedPHPSizeRecAux_stable _ k' _ (by omega) (le_refl _)]

/-- Exponential upper bound `repairedPHPSizeRec k ≤ 2 ^ (5 * k - 4)` for all `1 ≤ k`. -/
theorem repairedPHPSizeRec_le_pow (k : Nat) (hk : 1 ≤ k) :
    repairedPHPSizeRec k ≤ 2 ^ (5 * k - 4) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hk1 : k ≤ 1
      · have hkeq : k = 1 := by omega
        subst hkeq
        decide
      · have hk2 : 2 ≤ k := by omega
        rw [repairedPHPSizeRec_gt_one hk2]
        let kL := (k + 1) / 2
        let kR := k / 2
        have hkL_lt : kL < k := by dsimp [kL]; omega
        have hkR_lt : kR < k := by dsimp [kR]; omega
        have hkL_pos : 1 ≤ kL := by dsimp [kL]; omega
        have hkR_pos : 1 ≤ kR := by dsimp [kR]; omega
        have ihL := ih kL hkL_lt hkL_pos
        have ihR := ih kR hkR_lt hkR_pos
        have hbL : 2 ^ (k + 1) * (2 ^ kR * repairedPHPSizeRec kL) ≤ 2 ^ (5 * k - 4) := by
          have h1 : 2 ^ (k + 1) * (2 ^ kR * repairedPHPSizeRec kL) ≤
              2 ^ (k + 1) * (2 ^ kR * 2 ^ (5 * kL - 4)) := by
            gcongr
          have hpow : 2 ^ (k + 1) * (2 ^ kR * 2 ^ (5 * kL - 4)) =
              2 ^ (k + 1 + kR + (5 * kL - 4)) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
            congr 1
            omega
          have hexp : k + 1 + kR + (5 * kL - 4) ≤ 5 * k - 4 := by
            dsimp [kL, kR]
            omega
          exact le_trans h1 (hpow ▸ Nat.pow_le_pow_right (by decide) hexp)
        have hbR : 2 ^ (k + 1) * (2 ^ kL * repairedPHPSizeRec kR) ≤ 2 ^ (5 * k - 4) := by
          have h1 : 2 ^ (k + 1) * (2 ^ kL * repairedPHPSizeRec kR) ≤
              2 ^ (k + 1) * (2 ^ kL * 2 ^ (5 * kR - 4)) := by
            gcongr
          have hpow : 2 ^ (k + 1) * (2 ^ kL * 2 ^ (5 * kR - 4)) =
              2 ^ (k + 1 + kL + (5 * kR - 4)) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
            congr 1
            omega
          have hexp : k + 1 + kL + (5 * kR - 4) ≤ 5 * k - 4 := by
            dsimp [kL, kR]
            omega
          exact le_trans h1 (hpow ▸ Nat.pow_le_pow_right (by decide) hexp)
        by_cases hcmp : 2 ^ kR * repairedPHPSizeRec kL ≤ 2 ^ kL * repairedPHPSizeRec kR
        · rw [max_eq_right hcmp]; exact hbR
        · rw [max_eq_left (le_of_not_ge hcmp)]; exact hbL

/-- Exponential upper bound `repairedPHPSizeUpperRec k ≤ 2 ^ (5 * k - 4)` for all `1 ≤ k`. -/
theorem repairedPHPSizeUpperRec_le_pow (k : Nat) (hk : 1 ≤ k) :
    repairedPHPSizeUpperRec k ≤ 2 ^ (5 * k - 4) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hk1 : k ≤ 1
      · have hkeq : k = 1 := by omega
        subst hkeq; decide
      · by_cases hk2 : k = 2
        · subst hk2; decide
        · by_cases hk3 : k = 3
          · subst hk3; decide
          · have hk4 : 4 ≤ k := by omega
            have hnot : ¬ k ≤ 1 := by omega
            rcases k with _ | k'
            · omega
            · unfold repairedPHPSizeUpperRec
              simp only [repairedPHPSizeUpperRecAux, hnot, ↓reduceIte]
              let kL := (k' + 1 + 1) / 2
              have hkL_lt : kL < k' + 1 := by dsimp [kL]; omega
              have hkL_pos : 1 ≤ kL := by dsimp [kL]; omega
              rw [repairedPHPSizeUpperRecAux_stable kL k' kL (by omega) (le_refl _)]
              have ihL := ih kL hkL_lt hkL_pos
              change 2 ^ (k' + 1 + 1 + kL) * repairedPHPSizeUpperRec kL ≤ 2 ^ (5 * (k' + 1) - 4)
              have h1 : 2 ^ (k' + 1 + 1 + kL) * repairedPHPSizeUpperRec kL ≤
                  2 ^ (k' + 1 + 1 + kL) * 2 ^ (5 * kL - 4) :=
                Nat.mul_le_mul_left _ ihL
              have hpow : 2 ^ (k' + 1 + 1 + kL) * 2 ^ (5 * kL - 4) =
                  2 ^ (k' + 1 + 1 + kL + (5 * kL - 4)) :=
                (Nat.pow_add 2 _ _).symm
              have hexp : k' + 1 + 1 + kL + (5 * kL - 4) ≤ 5 * (k' + 1) - 4 := by
                dsimp [kL]; omega
              exact le_trans h1 (hpow ▸ Nat.pow_le_pow_right (by decide) hexp)

/-- Total `PHP_n` bound: `repairedPHPSizeRec n + (2^{n + 1} - 1) ≤ 2^{5(n + 1)}` for all `n ≥ 1`. -/
theorem repairedPHPSizeRec_plus_telescope_le (n : Nat) (hn : 1 ≤ n) :
    repairedPHPSizeRec n + (2 ^ (n + 1) - 1) ≤ 2 ^ (5 * (n + 1)) := by
  have h1 := repairedPHPSizeRec_le_pow n hn
  have h2 : 2 ^ (5 * n - 4) ≤ 2 ^ (5 * n) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ (n + 1) - 1 ≤ 2 ^ (5 * n) := by
    have h4 : n + 1 ≤ 5 * n := by omega
    exact le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) h4)
  have h4 : 2 ^ (5 * n) + 2 ^ (5 * n) = 2 ^ (5 * n + 1) := by
    rw [Nat.pow_succ]; omega
  have h5 : 2 ^ (5 * n + 1) ≤ 2 ^ (5 * (n + 1)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-! ## Section 2: Constructive Divide-and-Conquer Unary `PHP_n` Weakening Builder -/

/-- Canonical index of `phpPigeonAxiom n i` inside `phpTwinAxioms n`. -/
def pigeonAxIdx (n : Nat) (i : Fin (n + 1)) : Fin (phpTwinAxioms n).length :=
  ⟨i.val, by
    simp only [phpTwinAxioms, List.length_append, List.length_map, List.length_finRange]
    omega⟩

@[simp] private theorem phpTwinAxioms_pigeonAxIdx (n : Nat) (i : Fin (n + 1)) :
    GetElem.getElem (phpTwinAxioms n) (pigeonAxIdx n i).val (pigeonAxIdx n i).isLt =
      phpPigeonAxiom n i := by
  unfold phpTwinAxioms pigeonAxIdx
  dsimp only
  have hlt : i.val < ((List.finRange (n + 1)).map (phpPigeonAxiom n)).length := by
    simp; exact Nat.lt_succ_iff.mp i.isLt
  rw [List.getElem_append_left hlt, List.getElem_map, List.getElem_finRange]
  exact congrArg (phpPigeonAxiom n) (Fin.ext rfl)

/-- Canonical index of `phpHoleAxiom n i₁ i₂ j` inside `phpTwinAxioms n` for `i₁ < i₂`. -/
noncomputable def holeAxIdx {n : Nat} {i₁ i₂ : Fin (n + 1)} (hlt : i₁.val < i₂.val) (j : Fin n) :
    {idx : Fin (phpTwinAxioms n).length //
      GetElem.getElem (phpTwinAxioms n) idx.val idx.isLt = phpHoleAxiom n i₁ i₂ j} := by
  have hmem := phpHoleAxiom_mem_phpTwinAxioms hlt j
  have hex := List.mem_iff_getElem.mp hmem
  exact ⟨⟨Classical.choose hex, (Classical.choose_spec hex).1⟩,
    (Classical.choose_spec hex).2⟩

private def findAxIdxInList {α : Type} [DecidableEq α] (target : α) :
    Nat → List α → Nat
  | k, [] => k
  | k, x :: xs => if x = target then k else findAxIdxInList target (k + 1) xs

private theorem findAxIdxInList_spec {α : Type} [DecidableEq α] (target : α) :
    ∀ (k : Nat) (ls : List α), target ∈ ls →
      ∃ (j : Nat) (hj : j < ls.length),
        findAxIdxInList target k ls = k + j ∧ ls[j]'hj = target
  | _, [], hmem => by simp at hmem
  | k, x :: xs, hmem => by
      by_cases h : x = target
      · refine ⟨0, by simp, by simp [findAxIdxInList, h], ?_⟩
        simpa using h
      · have hmem' : target ∈ xs := by
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact False.elim (h rfl)
          · exact htl
        obtain ⟨j, hj, hrec, hget⟩ := findAxIdxInList_spec target (k + 1) xs hmem'
        refine ⟨j + 1, by simpa using Nat.succ_lt_succ hj, ?_, ?_⟩
        · simp only [findAxIdxInList, h, ↓reduceIte, hrec]
          omega
        · simpa using hget

/-- Computable search for `phpHoleAxiom n i₁ i₂ j` inside `phpTwinAxioms n`, keeping all
`NSWeakeningTerm` definitions 100% structurally recursive (so `decide` works on finite `n`). -/
def findHoleAxIdx {n : Nat} (i₁ i₂ : Fin (n + 1)) (hlt : i₁.val < i₂.val) (j : Fin n) :
    Fin (phpTwinAxioms n).length :=
  ⟨findAxIdxInList (phpHoleAxiom n i₁ i₂ j) 0 (phpTwinAxioms n), by
    have ⟨idx, hidx, heq, _⟩ := findAxIdxInList_spec (phpHoleAxiom n i₁ i₂ j) 0
      (phpTwinAxioms n) (phpHoleAxiom_mem_phpTwinAxioms hlt j)
    omega⟩

/-- `findHoleAxIdx` retrieves `phpHoleAxiom n i₁ i₂ j` identically. -/
@[simp] theorem phpTwinAxioms_findHoleAxIdx {n : Nat} (i₁ i₂ : Fin (n + 1))
    (hlt : i₁.val < i₂.val) (j : Fin n) :
    GetElem.getElem (phpTwinAxioms n) (findHoleAxIdx i₁ i₂ hlt j).val
        (findHoleAxIdx i₁ i₂ hlt j).isLt =
      phpHoleAxiom n i₁ i₂ j := by
  obtain ⟨idx, hidx, heq, hget⟩ := findAxIdxInList_spec (phpHoleAxiom n i₁ i₂ j) 0
    (phpTwinAxioms n) (phpHoleAxiom_mem_phpTwinAxioms hlt j)
  have hval : (findHoleAxIdx i₁ i₂ hlt j).val = idx := by
    unfold findHoleAxIdx
    simpa using heq
  have hidx_eq : ∀ (k : Nat) (hk : k < (phpTwinAxioms n).length),
      k = idx → GetElem.getElem (phpTwinAxioms n) k hk = phpHoleAxiom n i₁ i₂ j := by
    rintro k hk rfl
    exact hget
  exact hidx_eq _ _ hval

/-- Twin monomial `\bar{u}_{p, H} = ∏_{h ∈ H} \bar{x}_{p, h}`. -/
def negHoleProd (n : Nat) (p : Fin (n + 1)) (H : List (Fin n)) :
    TwinMonomial (Fin ((n + 1) * n)) where
  pos := ∅
  neg := (H.map (phpVar n p)).toFinset

/-- Evaluates `negHoleProd n p H` on a Boolean assignment `a`. -/
@[simp] theorem negHoleProd_evalBool {n : Nat} (p : Fin (n + 1)) (H : List (Fin n))
    (a : Fin ((n + 1) * n) → Bool) :
    (negHoleProd n p H).evalBool a = H.all fun h => !(a (phpVar n p h)) := by
  apply Bool.eq_iff_iff.mpr
  rw [TwinMonomial.evalBool_eq_true_iff, List.all_eq_true]
  simp [negHoleProd]

/-- Evaluates an `Int` weakening-term list on Boolean assignment `a`. -/
def evalIntTerms {V : Type} [DecidableEq V] {axioms : List (TwinMonomial V)}
    (terms : List (NSWeakeningTerm Int axioms)) (a : V → Bool) : Int :=
  (terms.map fun t => if t.weakening.evalBool a then t.coeff else 0).sum

/-- Predicate asserting every coefficient in an `Int` weakening list is `1` or `-1`. -/
def AllUnitSign {V : Type} [DecidableEq V] {axioms : List (TwinMonomial V)}
    (terms : List (NSWeakeningTerm Int axioms)) : Prop :=
  ∀ t ∈ terms, t.coeff = 1 ∨ t.coeff = -1

/-- Multiply every term in `terms` by `(1 - \bar{u}_{p, H})` (`2×` length). -/
def mulOneSubFactor (n : Nat) (H : List (Fin n)) (p : Fin (n + 1))
    (terms : List (NSWeakeningTerm Int (phpTwinAxioms n))) :
    List (NSWeakeningTerm Int (phpTwinAxioms n)) :=
  terms.flatMap fun t => [t, ⟨-t.coeff, t.axIdx, t.mult.mul (negHoleProd n p H)⟩]

/-- Doubling length invariant for `mulOneSubFactor`. -/
theorem mulOneSubFactor_length (n : Nat) (H : List (Fin n)) (p : Fin (n + 1))
    (terms : List (NSWeakeningTerm Int (phpTwinAxioms n))) :
    (mulOneSubFactor n H p terms).length = 2 * terms.length := by
  induction terms with
  | nil => simp [mulOneSubFactor]
  | cons hd tl ih =>
      simp only [mulOneSubFactor, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega

/-- Unit-sign (`±1`) preservation under `mulOneSubFactor`. -/
theorem mulOneSubFactor_unitSign {n : Nat} {H : List (Fin n)} {p : Fin (n + 1)}
    {terms : List (NSWeakeningTerm Int (phpTwinAxioms n))} (h : AllUnitSign terms) :
    AllUnitSign (mulOneSubFactor n H p terms) := by
  intro t ht
  simp only [mulOneSubFactor, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
  obtain ⟨t₀, ht₀, rfl | rfl⟩ := ht
  · exact h t ht₀
  · rcases h t₀ ht₀ with hc | hc <;> simp [hc]

/-- Exact evaluation identity for multiplying by `(1 - \bar{u}_{p, H})`. -/
theorem mulOneSubFactor_eval (n : Nat) (H : List (Fin n)) (p : Fin (n + 1))
    (terms : List (NSWeakeningTerm Int (phpTwinAxioms n)))
    (a : Fin ((n + 1) * n) → Bool) :
    evalIntTerms (mulOneSubFactor n H p terms) a =
      (if !(negHoleProd n p H).evalBool a then (1 : Int) else 0) * evalIntTerms terms a := by
  induction terms with
  | nil => simp [mulOneSubFactor, evalIntTerms]
  | cons hd tl ih =>
      simp only [mulOneSubFactor, List.flatMap_cons, evalIntTerms, List.map_append,
        List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero] at ih ⊢
      have hweak :
          (⟨-hd.coeff, hd.axIdx, hd.mult.mul (negHoleProd n p H)⟩ :
              NSWeakeningTerm Int (phpTwinAxioms n)).weakening.evalBool a =
            ((negHoleProd n p H).evalBool a && hd.weakening.evalBool a) := by
        simp only [NSWeakeningTerm.weakening, TwinMonomial.evalBool_mul]
        let axs := phpTwinAxioms n
        cases hd.mult.evalBool a <;> cases (negHoleProd n p H).evalBool a <;>
          cases axs[hd.axIdx.val].evalBool a <;> rfl
      rw [hweak, ih]
      cases (negHoleProd n p H).evalBool a <;> cases hd.weakening.evalBool a <;> simp

/-- Multiply `terms` by `∏_{p ∈ B} (1 - \bar{u}_{p, H})`. -/
def mulOneSubList (n : Nat) (H : List (Fin n)) (B : List (Fin (n + 1)))
    (terms : List (NSWeakeningTerm Int (phpTwinAxioms n))) :
    List (NSWeakeningTerm Int (phpTwinAxioms n)) :=
  B.foldr (mulOneSubFactor n H) terms

/-- Exponential `2^|B|` length bound for `mulOneSubList`. -/
theorem mulOneSubList_length (n : Nat) (H : List (Fin n)) (B : List (Fin (n + 1)))
    (terms : List (NSWeakeningTerm Int (phpTwinAxioms n))) :
    (mulOneSubList n H B terms).length = 2 ^ B.length * terms.length := by
  induction B with
  | nil => simp [mulOneSubList]
  | cons p ps ih =>
      simp only [mulOneSubList, List.foldr_cons] at ih ⊢
      rw [mulOneSubFactor_length, ih, List.length_cons, pow_succ']
      ring

/-- Unit-sign (`±1`) preservation under `mulOneSubList`. -/
theorem mulOneSubList_unitSign {n : Nat} {H : List (Fin n)} (B : List (Fin (n + 1)))
    {terms : List (NSWeakeningTerm Int (phpTwinAxioms n))} (h : AllUnitSign terms) :
    AllUnitSign (mulOneSubList n H B terms) := by
  induction B with
  | nil => simpa [mulOneSubList] using h
  | cons p ps ih =>
      simpa [mulOneSubList, List.foldr_cons] using mulOneSubFactor_unitSign ih

/-- Exact evaluation identity for `mulOneSubList`. -/
theorem mulOneSubList_eval (n : Nat) (H : List (Fin n)) (B : List (Fin (n + 1)))
    (terms : List (NSWeakeningTerm Int (phpTwinAxioms n)))
    (a : Fin ((n + 1) * n) → Bool) :
    evalIntTerms (mulOneSubList n H B terms) a =
      (if B.all fun p => !(negHoleProd n p H).evalBool a then (1 : Int) else 0) *
        evalIntTerms terms a := by
  induction B with
  | nil => simp [mulOneSubList]
  | cons p ps ih =>
      simp only [mulOneSubList, List.foldr_cons] at ih ⊢
      rw [mulOneSubFactor_eval, ih, List.all_cons]
      cases (negHoleProd n p H).evalBool a <;>
        cases ps.all (fun q => !(negHoleProd n q H).evalBool a) <;> simp

/-- Multiply every term in `terms` by the single monomial `∏_{p ∈ C} \bar{u}_{p, H}` (`1×` length). -/
def mulNegList (n : Nat) (H : List (Fin n)) (C : List (Fin (n + 1)))
    (terms : List (NSWeakeningTerm Int (phpTwinAxioms n))) :
    List (NSWeakeningTerm Int (phpTwinAxioms n)) :=
  let m := C.foldr (fun p acc => (negHoleProd n p H).mul acc) (TwinMonomial.one _)
  terms.map fun t => ⟨t.coeff, t.axIdx, t.mult.mul m⟩

/-- Length preservation for `mulNegList`. -/
theorem mulNegList_length (n : Nat) (H : List (Fin n)) (C : List (Fin (n + 1)))
    (terms : List (NSWeakeningTerm Int (phpTwinAxioms n))) :
    (mulNegList n H C terms).length = terms.length := by
  simp [mulNegList]

/-- Unit-sign (`±1`) preservation under `mulNegList`. -/
theorem mulNegList_unitSign {n : Nat} {H : List (Fin n)} (C : List (Fin (n + 1)))
    {terms : List (NSWeakeningTerm Int (phpTwinAxioms n))} (h : AllUnitSign terms) :
    AllUnitSign (mulNegList n H C terms) := by
  intro t ht
  simp only [mulNegList, List.mem_map] at ht
  obtain ⟨t₀, ht₀, rfl⟩ := ht
  exact h t₀ ht₀

private theorem foldr_negHoleProd_evalBool (n : Nat) (H : List (Fin n)) (C : List (Fin (n + 1)))
    (a : Fin ((n + 1) * n) → Bool) :
    (C.foldr (fun p acc => (negHoleProd n p H).mul acc) (TwinMonomial.one _)).evalBool a =
      C.all fun p => (negHoleProd n p H).evalBool a := by
  induction C with
  | nil =>
      simp [TwinMonomial.evalBool, TwinMonomial.one]
  | cons p ps ih =>
      simp only [List.foldr_cons, TwinMonomial.evalBool_mul, ih, List.all_cons]

/-- Exact evaluation identity for `mulNegList`. -/
theorem mulNegList_eval (n : Nat) (H : List (Fin n)) (C : List (Fin (n + 1)))
    (terms : List (NSWeakeningTerm Int (phpTwinAxioms n)))
    (a : Fin ((n + 1) * n) → Bool) :
    evalIntTerms (mulNegList n H C terms) a =
      (if C.all fun p => (negHoleProd n p H).evalBool a then (1 : Int) else 0) *
        evalIntTerms terms a := by
  unfold mulNegList
  dsimp only
  induction terms with
  | nil => simp [evalIntTerms]
  | cons hd tl ih =>
      simp only [evalIntTerms, List.map_cons, List.sum_cons] at ih ⊢
      have hweak :
          (⟨hd.coeff, hd.axIdx,
              hd.mult.mul (C.foldr (fun p acc => (negHoleProd n p H).mul acc)
                (TwinMonomial.one _))⟩ :
              NSWeakeningTerm Int (phpTwinAxioms n)).weakening.evalBool a =
            ((C.all fun p => (negHoleProd n p H).evalBool a) && hd.weakening.evalBool a) := by
        simp only [NSWeakeningTerm.weakening, TwinMonomial.evalBool_mul,
          foldr_negHoleProd_evalBool]
        let axs := phpTwinAxioms n
        cases hd.mult.evalBool a <;>
          cases C.all (fun p => (negHoleProd n p H).evalBool a) <;>
          cases axs[hd.axIdx.val].evalBool a <;> rfl
      rw [hweak, ih]
      cases C.all (fun p => (negHoleProd n p H).evalBool a) <;>
        cases hd.weakening.evalBool a <;> simp

/-- Enumerates all `2^{|S|}` ordered partition pairs `(A, B)` of `S`. -/
def listSplits {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs =>
      (listSplits xs).map (fun p => (x :: p.1, p.2)) ++
        (listSplits xs).map (fun p => (p.1, x :: p.2))

/-- Length of `listSplits xs` equals `2^{|xs|}`. -/
theorem listSplits_length {α : Type} :
    ∀ xs : List α, (listSplits xs).length = 2 ^ xs.length
  | [] => rfl
  | x :: xs => by
      simp only [listSplits, List.length_append, List.length_map, listSplits_length xs,
        List.length_cons, pow_succ]
      omega

private theorem listSplits_mem_fst {α : Type} :
    ∀ (xs : List α) (q : List α × List α), q ∈ listSplits xs → ∀ y ∈ q.1, y ∈ xs
  | [], q, hq, y, hy => by
      simp only [listSplits, List.mem_singleton] at hq
      subst hq; simp at hy
  | z :: zs, q, hq, y, hy => by
      simp only [listSplits, List.mem_append, List.mem_map] at hq
      rcases hq with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (listSplits_mem_fst zs q' hq' y hy')
      · exact List.mem_cons_of_mem _ (listSplits_mem_fst zs q' hq' y hy)

private theorem listSplits_mem_snd {α : Type} :
    ∀ (xs : List α) (q : List α × List α), q ∈ listSplits xs → ∀ y ∈ q.2, y ∈ xs
  | [], q, hq, y, hy => by
      simp only [listSplits, List.mem_singleton] at hq
      subst hq; simp at hy
  | z :: zs, q, hq, y, hy => by
      simp only [listSplits, List.mem_append, List.mem_map] at hq
      rcases hq with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
      · exact List.mem_cons_of_mem _ (listSplits_mem_snd zs q' hq' y hy)
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (listSplits_mem_snd zs q' hq' y hy')

/-- Duplicate-freeness and total-length partition invariant for `listSplits`. -/
theorem listSplits_invariants {α : Type} :
    ∀ {xs : List α}, xs.Nodup →
      ∀ p ∈ listSplits xs,
        p.1.Nodup ∧ p.2.Nodup ∧ p.1.length + p.2.length = xs.length
  | [], _, p, hp => by
      simp only [listSplits, List.mem_singleton] at hp
      subst hp
      simp
  | x :: xs, hnd, p, hp => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      simp only [listSplits, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨hq1, hq2, hqlen⟩ := listSplits_invariants hxs_nd q hq
        refine ⟨List.nodup_cons.mpr ⟨fun h => hx_nin (listSplits_mem_fst xs q hq x h), hq1⟩,
          hq2, ?_⟩
        simp only [List.length_cons]; omega
      · obtain ⟨hq1, hq2, hqlen⟩ := listSplits_invariants hxs_nd q hq
        refine ⟨hq1, List.nodup_cons.mpr ⟨fun h => hx_nin (listSplits_mem_snd xs q hq x h), hq2⟩,
          ?_⟩
        simp only [List.length_cons]; omega

private theorem sum_map_ite_bool_mul {α : Type} (c : Bool) (ls : List α) (f : α → Bool) :
    (ls.map fun p => if c && f p then (1 : Int) else 0).sum =
      (if c then (1 : Int) else 0) * (ls.map fun p => if f p then (1 : Int) else 0).sum := by
  cases c <;> simp

/-- Boolean product-partition identity `∏ (1 - u v) = ∑_{(A,B)} (∏_{x∈A} ¬u x)(∏_{x∈B} u x ¬v x)`. -/
theorem listSplits_prod_identity {α : Type} (u v : α → Bool) :
    ∀ xs : List α,
      ((listSplits xs).map fun p =>
          if p.1.all (fun x => !u x) && p.2.all (fun x => u x && !v x) then (1 : Int) else 0).sum =
        if xs.all (fun x => !(u x && v x)) then 1 else 0
  | [] => by simp [listSplits]
  | x :: xs => by
      have ih := listSplits_prod_identity u v xs
      simp only [listSplits, List.map_append, List.sum_append, List.map_map, Function.comp_def]
      have hL_congr :
          ((listSplits xs).map fun p =>
              if ((x :: p.1, p.2).1.all fun y => !u y) &&
                  (x :: p.1, p.2).2.all fun y => u y && !v y then (1 : Int) else 0) =
            (listSplits xs).map fun p =>
              if !u x && (p.1.all (fun y => !u y) && p.2.all fun y => u y && !v y) then (1 : Int)
              else 0 :=
        List.map_congr_left fun p _ => by simp only [List.all_cons, Bool.and_assoc]
      have hR_congr :
          ((listSplits xs).map fun p =>
              if ((p.1, x :: p.2).1.all fun y => !u y) &&
                  (p.1, x :: p.2).2.all fun y => u y && !v y then (1 : Int) else 0) =
            (listSplits xs).map fun p =>
              if (u x && !v x) && (p.1.all (fun y => !u y) && p.2.all fun y => u y && !v y) then
                (1 : Int)
              else 0 :=
        List.map_congr_left fun p _ => by simp only [List.all_cons, Bool.and_left_comm]
      rw [hL_congr, hR_congr, sum_map_ite_bool_mul (!u x),
        sum_map_ite_bool_mul (u x && !v x), ih, List.all_cons]
      cases u x <;> cases v x <;> cases xs.all (fun y => !(u y && v y)) <;> simp

private theorem evalIntTerms_append {V : Type} [DecidableEq V] {axioms : List (TwinMonomial V)}
    (l₁ l₂ : List (NSWeakeningTerm Int axioms)) (a : V → Bool) :
    evalIntTerms (l₁ ++ l₂) a = evalIntTerms l₁ a + evalIntTerms l₂ a := by
  simp [evalIntTerms, List.map_append, List.sum_append]

private theorem evalIntTerms_flatMap {V α : Type} [DecidableEq V]
    {axioms : List (TwinMonomial V)} (xs : List α)
    (f : α → List (NSWeakeningTerm Int axioms)) (a : V → Bool) :
    evalIntTerms (xs.flatMap f) a = (xs.map fun x => evalIntTerms (f x) a).sum := by
  induction xs with
  | nil => simp [evalIntTerms]
  | cons hd tl ih =>
      rw [List.flatMap_cons, evalIntTerms_append, ih, List.map_cons, List.sum_cons]

private theorem allUnitSign_flatMap {V α : Type} [DecidableEq V]
    {axioms : List (TwinMonomial V)} {xs : List α}
    {f : α → List (NSWeakeningTerm Int axioms)}
    (hf : ∀ x ∈ xs, AllUnitSign (f x)) :
    AllUnitSign (xs.flatMap f) := by
  intro t ht
  obtain ⟨x, hx, htx⟩ := List.mem_flatMap.mp ht
  exact hf x hx t htx

private theorem nodup_take_of_nodup {α : Type} :
    ∀ {xs : List α}, xs.Nodup → ∀ k : Nat, (xs.take k).Nodup
  | [], _, k => by simp
  | x :: xs, hnd, 0 => by simp
  | x :: xs, hnd, k + 1 => by
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      simp only [List.take_succ_cons, List.nodup_cons]
      exact ⟨fun h => hx (List.mem_of_mem_take h), nodup_take_of_nodup hxs k⟩

private theorem nodup_drop_of_nodup {α : Type} :
    ∀ {xs : List α}, xs.Nodup → ∀ k : Nat, (xs.drop k).Nodup
  | [], _, k => by simp
  | x :: xs, hnd, 0 => hnd
  | x :: xs, hnd, k + 1 => by
      obtain ⟨_, hxs⟩ := List.nodup_cons.mp hnd
      exact nodup_drop_of_nodup hxs k

private theorem all_append_iff {α : Type} (xs ys : List α) (p : α → Bool) :
    (xs ++ ys).all p = (xs.all p && ys.all p) := by
  induction xs <;> simp [Bool.and_assoc, *]

private theorem list_take_append_drop {α : Type} (xs : List α) (k : Nat) :
    xs.take k ++ xs.drop k = xs :=
  List.take_append_drop k xs

private theorem all_and_distrib {α : Type} (xs : List α) (f g : α → Bool) :
    (xs.all fun x => f x && g x) = (xs.all f && xs.all g) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.all_cons, ih, Bool.and_assoc, Bool.and_left_comm]

/-- Structural-fuel divide-and-conquer worker for `buildPHPHoleTerms`
(`100%` kernel-reducible by `decide`). -/
def buildPHPHoleTermsAux (n : Nat) :
    Nat → List (Fin (n + 1)) → List (Fin n) →
      List (NSWeakeningTerm Int (phpTwinAxioms n))
  | 0, _, _ => []
  | fuel + 1, S, H =>
      if H.length = 1 then
        match S, H with
        | [p₀, p₁], [h₀] =>
            if hlt : p₀.val < p₁.val then
              [⟨1, findHoleAxIdx p₀ p₁ hlt h₀, TwinMonomial.one _⟩]
            else if hgt : p₁.val < p₀.val then
              [⟨1, findHoleAxIdx p₁ p₀ hgt h₀, TwinMonomial.one _⟩]
            else []
        | _, _ => []
      else
        let k := H.length
        let kL := (k + 1) / 2
        let kR := k / 2
        let H_L := H.take kL
        let H_R := H.drop kL
        (listSplits S).flatMap fun p =>
          let A := p.1
          let B := p.2
          if kL + 1 ≤ A.length then
            let A₁ := A.take (kL + 1)
            let A₂ := A.drop (kL + 1)
            let recL := buildPHPHoleTermsAux n fuel A₁ H_L
            mulNegList n H_L B (mulOneSubList n H_R B (mulOneSubList n H_L A₂ recL))
          else
            let B₁ := B.take (kR + 1)
            let B₂ := B.drop (kR + 1)
            let recR := buildPHPHoleTermsAux n fuel B₁ H_R
            mulNegList n H_L B (mulOneSubList n H_R B₂ (mulOneSubList n H_L A recR))

/-- Constructive divide-and-conquer unary (`±1`) weakening proof of
`∏_{p ∈ S} (1 - ∏_{h ∈ H} \bar{x}_{p, h}) = 0` from hole axioms (`Theorem 29`, repaired `[PZ24-E1]`). -/
def buildPHPHoleTerms (n : Nat) (S : List (Fin (n + 1))) (H : List (Fin n))
    (_hS : S.Nodup) (_hlen : S.length = H.length + 1) (_hHpos : 1 ≤ H.length) :
    List (NSWeakeningTerm Int (phpTwinAxioms n)) :=
  buildPHPHoleTermsAux n H.length S H

private theorem buildPHPHoleTermsAux_spec (n : Nat) :
    ∀ (k : Nat) (fuel : Nat) (H : List (Fin n)) (S : List (Fin (n + 1)))
      (_hHk : H.length = k) (_hfuel : k ≤ fuel) (_hS : S.Nodup)
      (_hlen : S.length = H.length + 1) (_hHpos : 1 ≤ H.length),
      AllUnitSign (buildPHPHoleTermsAux n fuel S H) ∧
      (buildPHPHoleTermsAux n fuel S H).length ≤ repairedPHPSizeRec H.length ∧
      ∀ a : Fin ((n + 1) * n) → Bool,
        evalIntTerms (buildPHPHoleTermsAux n fuel S H) a =
          if S.all fun p => !(negHoleProd n p H).evalBool a then 1 else 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro fuel H S hHk hfuel hS hlen hHpos
      rcases fuel with _ | f'
      · omega
      · subst hHk
        by_cases h1 : H.length = 1
        · rcases H with _ | ⟨h₀, _ | _⟩
          · simp at h1
          · rcases S with _ | ⟨p₀, _ | ⟨p₁, _ | _⟩⟩
            · simp at hlen
            · simp at hlen
            · have hne : p₀ ≠ p₁ := fun h => (List.nodup_cons.mp hS).1 (by simp [h])
              simp only [buildPHPHoleTermsAux, List.length_singleton, ↓reduceIte]
              split_ifs with hlt hgt
              · refine ⟨fun t ht => by simp at ht; subst ht; exact Or.inl rfl, ?_, fun a => ?_⟩
                · rw [repairedPHPSizeRec_le_one (le_refl 1)]; simp
                · simp only [evalIntTerms, List.map_singleton, List.sum_singleton,
                    NSWeakeningTerm.weakening, TwinMonomial.evalBool_mul,
                    phpTwinAxioms_findHoleAxIdx]
                  have hone : (TwinMonomial.one (Fin ((n + 1) * n))).evalBool a = true := by
                    simp [TwinMonomial.evalBool, TwinMonomial.one]
                  have hax : (phpHoleAxiom n p₀ p₁ h₀).evalBool a =
                      (a (phpVar n p₀ h₀) && a (phpVar n p₁ h₀)) := by
                    apply Bool.eq_iff_iff.mpr
                    simp [TwinMonomial.evalBool_eq_true_iff, phpHoleAxiom]
                  rw [hone, Bool.true_and, hax]
                  simp only [List.all_cons, List.all_nil, Bool.and_true, negHoleProd_evalBool]
                  cases a (phpVar n p₀ h₀) <;> cases a (phpVar n p₁ h₀) <;> rfl
              · refine ⟨fun t ht => by simp at ht; subst ht; exact Or.inl rfl, ?_, fun a => ?_⟩
                · rw [repairedPHPSizeRec_le_one (le_refl 1)]; simp
                · simp only [evalIntTerms, List.map_singleton, List.sum_singleton,
                    NSWeakeningTerm.weakening, TwinMonomial.evalBool_mul,
                    phpTwinAxioms_findHoleAxIdx]
                  have hone : (TwinMonomial.one (Fin ((n + 1) * n))).evalBool a = true := by
                    simp [TwinMonomial.evalBool, TwinMonomial.one]
                  have hax : (phpHoleAxiom n p₁ p₀ h₀).evalBool a =
                      (a (phpVar n p₁ h₀) && a (phpVar n p₀ h₀)) := by
                    apply Bool.eq_iff_iff.mpr
                    simp [TwinMonomial.evalBool_eq_true_iff, phpHoleAxiom]
                  rw [hone, Bool.true_and, hax]
                  simp only [List.all_cons, List.all_nil, Bool.and_true, negHoleProd_evalBool]
                  cases a (phpVar n p₀ h₀) <;> cases a (phpVar n p₁ h₀) <;> rfl
              · exfalso
                have hne' : p₀.val ≠ p₁.val := fun h => hne (Fin.ext h)
                omega
            · simp at hlen
          · simp at h1
        · have hk2 : 2 ≤ H.length := by omega
          let kL := (H.length + 1) / 2
          let kR := H.length / 2
          let H_L := H.take kL
          let H_R := H.drop kL
          have hkL_pos : 1 ≤ kL := by dsimp [kL]; omega
          have hkR_pos : 1 ≤ kR := by dsimp [kR]; omega
          have hkL_len : H_L.length = kL := List.length_take_of_le (by dsimp [kL]; omega)
          have hkR_len : H_R.length = kR := by
            dsimp [H_R]; rw [List.length_drop]; dsimp [kL, kR]; omega
          have hkL_lt : H_L.length < H.length := by rw [hkL_len]; dsimp [kL]; omega
          have hkR_lt : H_R.length < H.length := by rw [hkR_len]; dsimp [kR]; omega
          have hkL_le_f : H_L.length ≤ f' := by omega
          have hkR_le_f : H_R.length ≤ f' := by omega
          have hunf : buildPHPHoleTermsAux n (f' + 1) S H =
              (listSplits S).flatMap fun p =>
                if kL + 1 ≤ p.1.length then
                  mulNegList n H_L p.2
                    (mulOneSubList n H_R p.2
                      (mulOneSubList n H_L (p.1.drop (kL + 1))
                        (buildPHPHoleTermsAux n f' (p.1.take (kL + 1)) H_L)))
                else
                  mulNegList n H_L p.2
                    (mulOneSubList n H_R (p.2.drop (kR + 1))
                      (mulOneSubList n H_L p.1
                        (buildPHPHoleTermsAux n f' (p.2.take (kR + 1)) H_R))) := by
            simp only [buildPHPHoleTermsAux, h1, ↓reduceIte]
            dsimp only [kL, kR, H_L, H_R]
          rw [hunf]
          have hbranch : ∀ p ∈ listSplits S,
              let branch :=
                if kL + 1 ≤ p.1.length then
                  mulNegList n H_L p.2
                    (mulOneSubList n H_R p.2
                      (mulOneSubList n H_L (p.1.drop (kL + 1))
                        (buildPHPHoleTermsAux n f' (p.1.take (kL + 1)) H_L)))
                else
                  mulNegList n H_L p.2
                    (mulOneSubList n H_R (p.2.drop (kR + 1))
                      (mulOneSubList n H_L p.1
                        (buildPHPHoleTermsAux n f' (p.2.take (kR + 1)) H_R)))
              AllUnitSign branch ∧
              branch.length ≤ max (2 ^ kR * repairedPHPSizeRec kL)
                (2 ^ kL * repairedPHPSizeRec kR) ∧
              ∀ a : Fin ((n + 1) * n) → Bool,
                evalIntTerms branch a =
                  if p.1.all (fun q => !(negHoleProd n q H_L).evalBool a) &&
                      p.2.all (fun q => (negHoleProd n q H_L).evalBool a &&
                        !(negHoleProd n q H_R).evalBool a)
                  then 1 else 0 := by
            intro p hp
            dsimp only
            have hp_inv := listSplits_invariants hS p hp
            by_cases hA : kL + 1 ≤ p.1.length
            · simp only [hA, ↓reduceIte]
              let A₁ := p.1.take (kL + 1)
              let A₂ := p.1.drop (kL + 1)
              have hA₁_nd : A₁.Nodup := nodup_take_of_nodup hp_inv.1 (kL + 1)
              have hA₁_len : A₁.length = H_L.length + 1 := by
                dsimp [A₁]; rw [hkL_len, List.length_take_of_le hA]
              have hH_L_pos : 1 ≤ H_L.length := by rw [hkL_len]; exact hkL_pos
              obtain ⟨huL, hlenL, hevL⟩ :=
                ih H_L.length hkL_lt f' H_L A₁ rfl hkL_le_f hA₁_nd hA₁_len hH_L_pos
              refine ⟨mulNegList_unitSign _
                  (mulOneSubList_unitSign _ (mulOneSubList_unitSign _ huL)),
                ?_, fun a => ?_⟩
              · rw [mulNegList_length, mulOneSubList_length, mulOneSubList_length]
                have hsum_len : p.2.length + A₂.length = kR := by
                  have hdrop : A₂.length = p.1.length - (kL + 1) := List.length_drop
                  have htot : p.1.length + p.2.length = H.length + 1 := hp_inv.2.2.trans hlen
                  dsimp [kL, kR] at hA hdrop htot ⊢; omega
                calc 2 ^ p.2.length *
                      (2 ^ A₂.length * (buildPHPHoleTermsAux n f' A₁ H_L).length)
                    = 2 ^ (p.2.length + A₂.length) *
                        (buildPHPHoleTermsAux n f' A₁ H_L).length := by
                      rw [Nat.pow_add]; ring
                  _ = 2 ^ kR * (buildPHPHoleTermsAux n f' A₁ H_L).length := by rw [hsum_len]
                  _ ≤ 2 ^ kR * repairedPHPSizeRec H_L.length := Nat.mul_le_mul_left _ hlenL
                  _ = 2 ^ kR * repairedPHPSizeRec kL := by rw [hkL_len]
                  _ ≤ _ := le_max_left _ _
              · rw [mulNegList_eval, mulOneSubList_eval, mulOneSubList_eval, hevL a]
                have hA_split : p.1.all (fun q => !(negHoleProd n q H_L).evalBool a) =
                    (A₁.all (fun q => !(negHoleProd n q H_L).evalBool a) &&
                      A₂.all (fun q => !(negHoleProd n q H_L).evalBool a)) := by
                  rw [← all_append_iff, list_take_append_drop]
                have hB_split :
                    p.2.all (fun q => (negHoleProd n q H_L).evalBool a &&
                        !(negHoleProd n q H_R).evalBool a) =
                      (p.2.all (fun q => (negHoleProd n q H_L).evalBool a) &&
                        p.2.all (fun q => !(negHoleProd n q H_R).evalBool a)) :=
                  all_and_distrib p.2 _ _
                rw [hA_split, hB_split]
                cases A₁.all (fun q => !(negHoleProd n q H_L).evalBool a) <;>
                  cases A₂.all (fun q => !(negHoleProd n q H_L).evalBool a) <;>
                  cases p.2.all (fun q => (negHoleProd n q H_L).evalBool a) <;>
                  cases p.2.all (fun q => !(negHoleProd n q H_R).evalBool a) <;> rfl
            · simp only [hA, ↓reduceIte]
              let B₁ := p.2.take (kR + 1)
              let B₂ := p.2.drop (kR + 1)
              have hB_ge : kR + 1 ≤ p.2.length := by
                have : p.1.length + p.2.length = H.length + 1 := hp_inv.2.2.trans hlen
                dsimp [kL, kR] at hA ⊢; omega
              have hB₁_nd : B₁.Nodup := nodup_take_of_nodup hp_inv.2.1 (kR + 1)
              have hB₁_len : B₁.length = H_R.length + 1 := by
                dsimp [B₁]; rw [hkR_len, List.length_take_of_le hB_ge]
              have hH_R_pos : 1 ≤ H_R.length := by rw [hkR_len]; exact hkR_pos
              obtain ⟨huR, hlenR, hevR⟩ :=
                ih H_R.length hkR_lt f' H_R B₁ rfl hkR_le_f hB₁_nd hB₁_len hH_R_pos
              refine ⟨mulNegList_unitSign _
                  (mulOneSubList_unitSign _ (mulOneSubList_unitSign _ huR)),
                ?_, fun a => ?_⟩
              · rw [mulNegList_length, mulOneSubList_length, mulOneSubList_length]
                have hsum_len : B₂.length + p.1.length = kL := by
                  have hdrop : B₂.length = p.2.length - (kR + 1) := List.length_drop
                  have htot : p.1.length + p.2.length = H.length + 1 := hp_inv.2.2.trans hlen
                  dsimp [kL, kR] at hA hdrop htot ⊢; omega
                calc 2 ^ B₂.length *
                      (2 ^ p.1.length * (buildPHPHoleTermsAux n f' B₁ H_R).length)
                    = 2 ^ (B₂.length + p.1.length) *
                        (buildPHPHoleTermsAux n f' B₁ H_R).length := by
                      rw [Nat.pow_add]; ring
                  _ = 2 ^ kL * (buildPHPHoleTermsAux n f' B₁ H_R).length := by rw [hsum_len]
                  _ ≤ 2 ^ kL * repairedPHPSizeRec H_R.length := Nat.mul_le_mul_left _ hlenR
                  _ = 2 ^ kL * repairedPHPSizeRec kR := by rw [hkR_len]
                  _ ≤ _ := le_max_right _ _
              · rw [mulNegList_eval, mulOneSubList_eval, mulOneSubList_eval, hevR a]
                have hB_split1 : p.2.all (fun q => !(negHoleProd n q H_R).evalBool a) =
                    (B₁.all (fun q => !(negHoleProd n q H_R).evalBool a) &&
                      B₂.all (fun q => !(negHoleProd n q H_R).evalBool a)) := by
                  rw [← all_append_iff, list_take_append_drop]
                have hB_split2 :
                    p.2.all (fun q => (negHoleProd n q H_L).evalBool a &&
                        !(negHoleProd n q H_R).evalBool a) =
                      (p.2.all (fun q => (negHoleProd n q H_L).evalBool a) &&
                        p.2.all (fun q => !(negHoleProd n q H_R).evalBool a)) :=
                  all_and_distrib p.2 _ _
                rw [hB_split2, hB_split1]
                cases p.1.all (fun q => !(negHoleProd n q H_L).evalBool a) <;>
                  cases p.2.all (fun q => (negHoleProd n q H_L).evalBool a) <;>
                  cases B₁.all (fun q => !(negHoleProd n q H_R).evalBool a) <;>
                  cases B₂.all (fun q => !(negHoleProd n q H_R).evalBool a) <;> rfl
          refine ⟨allUnitSign_flatMap fun p hp => (hbranch p hp).1, ?_, fun a => ?_⟩
          · rw [repairedPHPSizeRec_gt_one hk2, List.length_flatMap]
            have hsum_le : ∀ (ls : List (List (Fin (n + 1)) × List (Fin (n + 1))))
                (f : (List (Fin (n + 1)) × List (Fin (n + 1))) → Nat) (M : Nat),
                (∀ x ∈ ls, f x ≤ M) → (ls.map f).sum ≤ ls.length * M := by
              intro ls f M hm
              induction ls with
              | nil => simp
              | cons x xs ixls =>
                  simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
                  have h1 := hm x List.mem_cons_self
                  have h2 := ixls fun y hy => hm y (List.mem_cons_of_mem _ hy)
                  omega
            have hle := hsum_le (listSplits S) _
              (max (2 ^ kR * repairedPHPSizeRec kL) (2 ^ kL * repairedPHPSizeRec kR))
              fun p hp => (hbranch p hp).2.1
            rw [listSplits_length, hlen] at hle
            exact hle
          · rw [evalIntTerms_flatMap]
            have hcongr :
                ((listSplits S).map fun p => evalIntTerms (if kL + 1 ≤ p.1.length then
                  mulNegList n H_L p.2
                    (mulOneSubList n H_R p.2
                      (mulOneSubList n H_L (p.1.drop (kL + 1))
                        (buildPHPHoleTermsAux n f' (p.1.take (kL + 1)) H_L)))
                else
                  mulNegList n H_L p.2
                    (mulOneSubList n H_R (p.2.drop (kR + 1))
                      (mulOneSubList n H_L p.1
                        (buildPHPHoleTermsAux n f' (p.2.take (kR + 1)) H_R)))) a) =
                (listSplits S).map fun p =>
                  if p.1.all (fun q => !(negHoleProd n q H_L).evalBool a) &&
                      p.2.all (fun q => (negHoleProd n q H_L).evalBool a &&
                        !(negHoleProd n q H_R).evalBool a)
                  then (1 : Int) else 0 :=
              List.map_congr_left fun p hp => (hbranch p hp).2.2 a
            rw [hcongr, listSplits_prod_identity]
            have hall_eq :
                (S.all fun p => !((negHoleProd n p H_L).evalBool a &&
                    (negHoleProd n p H_R).evalBool a)) =
                  (S.all fun p => !(negHoleProd n p H).evalBool a) := by
              congr 1; funext p; congr 1
              simp only [negHoleProd_evalBool]
              rw [← all_append_iff, list_take_append_drop]
            rw [hall_eq]

/-- Correctness, unit-sign property, and size bound of `buildPHPHoleTerms`. -/
theorem buildPHPHoleTerms_spec (n : Nat) :
    ∀ (k : Nat) (H : List (Fin n)) (S : List (Fin (n + 1)))
      (_hHk : H.length = k) (hS : S.Nodup) (hlen : S.length = H.length + 1)
      (hHpos : 1 ≤ H.length),
      AllUnitSign (buildPHPHoleTerms n S H hS hlen hHpos) ∧
      (buildPHPHoleTerms n S H hS hlen hHpos).length ≤ repairedPHPSizeRec H.length ∧
      ∀ a : Fin ((n + 1) * n) → Bool,
        evalIntTerms (buildPHPHoleTerms n S H hS hlen hHpos) a =
          if S.all fun p => !(negHoleProd n p H).evalBool a then 1 else 0 := by
  intro k H S hHk hS hlen hHpos
  exact buildPHPHoleTermsAux_spec n k H.length H S hHk (le_of_eq hHk.symm) hS hlen hHpos

/-- Pigeon-axiom telescope `∑_{j=0}^n \bar{u}_j ∏_{i < j} (1 - \bar{u}_i)` (`2^{n + 1} - 1` terms). -/
def pigeonTelescopeTerms (n : Nat) : List (NSWeakeningTerm Int (phpTwinAxioms n)) :=
  (List.finRange (n + 1)).flatMap fun j =>
    mulOneSubList n (List.finRange n) ((List.finRange (n + 1)).take j.val)
      [⟨1, pigeonAxIdx n j, TwinMonomial.one _⟩]

private theorem sum_pow_two_lt (k : Nat) :
    ((List.finRange k).map fun j : Fin k => 2 ^ j.val).sum = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k' ih =>
      rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, List.map_map]
      simp only [Function.comp_def, Fin.val_castSucc, Fin.val_last]
      rw [ih, pow_succ]
      have hpos : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
      omega

private theorem pigeonTelescope_eval_aux (n : Nat) (H : List (Fin n))
    (a : Fin ((n + 1) * n) → Bool) :
    ∀ (k : Nat) (xs : List (Fin (n + 1))) (hlen : xs.length = k),
      ((List.finRange k).map fun j : Fin k =>
          let x := xs[j.val]'(by rw [hlen]; exact j.isLt)
          let pref := xs.take j.val
          (if pref.all (fun p => !(negHoleProd n p H).evalBool a) then (1 : Int) else 0) *
            (if (negHoleProd n x H).evalBool a then 1 else 0)).sum =
        if xs.all (fun p => !(negHoleProd n p H).evalBool a) then 0 else 1 := by
  intro k
  induction k with
  | zero =>
      intro xs hlen
      have heq : xs = [] := List.eq_nil_of_length_eq_zero hlen
      subst heq
      simp
  | succ k' ih =>
      intro xs hlen
      rcases xs with _ | ⟨x, tl⟩
      · simp at hlen
      · have htllen : tl.length = k' := by simpa using hlen
        rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
        dsimp only
        have htail :
            ((List.finRange k').map ((fun j : Fin (k' + 1) =>
                (if ((x :: tl).take j.val).all (fun p => !(negHoleProd n p H).evalBool a) then
                    (1 : Int) else 0) *
                  (if (negHoleProd n (GetElem.getElem (x :: tl) j.val
                      (by rw [hlen]; exact j.isLt)) H).evalBool a then 1 else 0)) ∘
                Fin.succ)).sum =
              (if !(negHoleProd n x H).evalBool a then (1 : Int) else 0) *
                ((List.finRange k').map fun j : Fin k' =>
                  (if (tl.take j.val).all (fun p => !(negHoleProd n p H).evalBool a) then
                      (1 : Int) else 0) *
                    (if (negHoleProd n (tl[j.val]'(by rw [htllen]; exact j.isLt)) H).evalBool a
                      then 1 else 0)).sum := by
          have hcongr :
              ((List.finRange k').map ((fun j : Fin (k' + 1) =>
                  (if ((x :: tl).take j.val).all (fun p => !(negHoleProd n p H).evalBool a) then
                      (1 : Int) else 0) *
                    (if (negHoleProd n (GetElem.getElem (x :: tl) j.val
                        (by rw [hlen]; exact j.isLt)) H).evalBool a then 1 else 0)) ∘
                  Fin.succ)) =
                (List.finRange k').map fun j : Fin k' =>
                  (if !(negHoleProd n x H).evalBool a then (1 : Int) else 0) *
                    ((if (tl.take j.val).all (fun p => !(negHoleProd n p H).evalBool a) then
                        (1 : Int) else 0) *
                      (if (negHoleProd n (tl[j.val]'(by rw [htllen]; exact j.isLt)) H).evalBool a
                        then 1 else 0)) := by
            refine List.map_congr_left fun j _ => ?_
            simp only [Function.comp_def, Fin.val_succ, List.take_succ_cons, List.all_cons,
              List.getElem_cons_succ]
            have hbool : ∀ b₁ b₂ b₃ : Bool,
                ((if (!b₁ && b₂) = true then (1 : Int) else 0) *
                  if b₃ = true then 1 else 0) =
                (if (!b₁) = true then (1 : Int) else 0) *
                  ((if b₂ = true then 1 else 0) * if b₃ = true then 1 else 0) := by
              intro b₁ b₂ b₃; cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
            exact hbool _ _ _
          rw [hcongr]
          clear hcongr ih
          induction List.finRange k' with
          | nil => simp
          | cons hd tl' ihl =>
              simp only [List.map_cons, List.sum_cons, ihl]
              ring
        conv_lhs =>
          arg 1
          simp only [Fin.val_zero, List.take_zero, List.all_nil, ↓reduceIte, one_mul,
            List.getElem_cons_zero]
        rw [htail, ih tl htllen, List.all_cons]
        rcases Bool.dichotomy ((negHoleProd n x H).evalBool a) with h1 | h1 <;> simp [h1]

/-- Exact unit-sign, length `2^{n + 1} - 1`, and evaluation identity for `pigeonTelescopeTerms`. -/
theorem pigeonTelescopeTerms_spec (n : Nat) :
    AllUnitSign (pigeonTelescopeTerms n) ∧
    (pigeonTelescopeTerms n).length = 2 ^ (n + 1) - 1 ∧
    ∀ a : Fin ((n + 1) * n) → Bool,
      evalIntTerms (pigeonTelescopeTerms n) a =
        if (List.finRange (n + 1)).all (fun p => !(negHoleProd n p (List.finRange n)).evalBool a)
        then 0 else 1 := by
  refine ⟨allUnitSign_flatMap fun j _ =>
      mulOneSubList_unitSign _ (fun t ht => by simp at ht; subst ht; exact Or.inl rfl),
    ?_, fun a => ?_⟩
  · unfold pigeonTelescopeTerms
    rw [List.length_flatMap]
    have hmap : ((List.finRange (n + 1)).map fun j : Fin (n + 1) =>
        (mulOneSubList n (List.finRange n) ((List.finRange (n + 1)).take j.val)
          [⟨1, pigeonAxIdx n j, TwinMonomial.one _⟩]).length) =
        (List.finRange (n + 1)).map fun j : Fin (n + 1) => 2 ^ j.val := by
      refine List.map_congr_left fun j _ => ?_
      rw [mulOneSubList_length, List.length_singleton, Nat.mul_one, List.length_take_of_le]
      simp [j.isLt.le]
    rw [hmap, sum_pow_two_lt]
  · unfold pigeonTelescopeTerms
    rw [evalIntTerms_flatMap]
    have hmap : ((List.finRange (n + 1)).map fun j : Fin (n + 1) =>
        evalIntTerms (mulOneSubList n (List.finRange n) ((List.finRange (n + 1)).take j.val)
          [⟨1, pigeonAxIdx n j, TwinMonomial.one _⟩]) a) =
        (List.finRange (n + 1)).map fun j : Fin (n + 1) =>
          (if ((List.finRange (n + 1)).take j.val).all
              (fun p => !(negHoleProd n p (List.finRange n)).evalBool a) then (1 : Int) else 0) *
            (if (negHoleProd n (GetElem.getElem (List.finRange (n + 1)) j.val
                (by simp [j.isLt])) (List.finRange n)).evalBool a then 1 else 0) := by
      refine List.map_congr_left fun j _ => ?_
      rw [mulOneSubList_eval]
      simp only [evalIntTerms, List.map_singleton, List.sum_singleton, NSWeakeningTerm.weakening,
        TwinMonomial.evalBool_mul, phpTwinAxioms_pigeonAxIdx]
      have hone : (TwinMonomial.one (Fin ((n + 1) * n))).evalBool a = true := by
        simp [TwinMonomial.evalBool, TwinMonomial.one]
      have hidx : GetElem.getElem (List.finRange (n + 1)) j.val (by simp [j.isLt]) = j := by
        exact Fin.ext (by simp [List.getElem_finRange])
      have hax : phpPigeonAxiom n j = negHoleProd n j (List.finRange n) := by
        ext v <;> simp [phpPigeonAxiom, negHoleProd]
      rw [hone, Bool.true_and, hidx, hax]
    rw [hmap]
    exact pigeonTelescope_eval_aux n (List.finRange n) a (n + 1) (List.finRange (n + 1)) (by simp)

/-- Full unary (`±1`-coefficient) weakening list for `PHP_n` (`1 ≤ n`). -/
def phpUnaryTerms (n : Nat) (hn : 1 ≤ n) : List (NSWeakeningTerm Int (phpTwinAxioms n)) :=
  buildPHPHoleTerms n (List.finRange (n + 1)) (List.finRange n)
    (List.nodup_finRange _) (by simp) (by simpa using hn) ++
    pigeonTelescopeTerms n

/-- **`Theorem 2 / Theorem 29` (Unary Integer `NSWeakeningProof` for `PHP_n`):**
for all `n ≥ 1`, produces an explicit `NSWeakeningProof Int (phpTwinAxioms n)` whose
coefficients all belong to `{-1, 1}` and whose `totalCoeffSize ≤ 2 ^ (5 * (n + 1))`. -/
def phpUnaryNSProofInt (n : Nat) (hn : 1 ≤ n) : NSWeakeningProof Int (phpTwinAxioms n) where
  terms := phpUnaryTerms n hn
  eval_eq_one a := by
    have hH := (buildPHPHoleTerms_spec n n (List.finRange n) (List.finRange (n + 1))
      (by simp) (List.nodup_finRange _) (by simp) (by simpa using hn)).2.2 a
    have hT := (pigeonTelescopeTerms_spec n).2.2 a
    simp only [phpUnaryTerms, List.map_append, List.sum_append]
    change evalIntTerms (buildPHPHoleTerms n _ _ _ _ _) a +
      evalIntTerms (pigeonTelescopeTerms n) a = 1
    rw [hH, hT]
    cases (List.finRange (n + 1)).all (fun p => !(negHoleProd n p (List.finRange n)).evalBool a) <;>
      simp

end PNP.PZ24PHPUnaryNullstellensatzUBCore

namespace PNP.PZ24NullstellensatzCoeffLPAndDualCore

/-- Lift an `NSWeakeningProof Int axioms` to any `[CommRing R]` (such as `ℚ` or `ℝ`). -/
def NSWeakeningProof.castIntRing {R : Type} [CommRing R] {V : Type} [DecidableEq V]
    {axioms : List (TwinMonomial V)} (π : NSWeakeningProof Int axioms) :
    NSWeakeningProof R axioms where
  terms := π.terms.map fun t => ⟨(t.coeff : R), t.axIdx, t.mult⟩
  eval_eq_one a := by
    have h := π.eval_eq_one a
    have hcast :
        ((π.terms.map fun t => ⟨(t.coeff : R), t.axIdx, t.mult⟩).map
          fun t : NSWeakeningTerm R axioms => if t.weakening.evalBool a then t.coeff else 0).sum =
        ((π.terms.map fun t => if t.weakening.evalBool a then t.coeff else 0).sum : Int) := by
      induction π.terms with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, Int.cast_add] at ih ⊢
          rw [ih]
          congr 1
          have hw : (⟨(hd.coeff : R), hd.axIdx, hd.mult⟩ :
              NSWeakeningTerm R axioms).weakening = hd.weakening := rfl
          rw [hw]
          cases hd.weakening.evalBool a <;> simp
    rw [hcast, h]
    simp

end PNP.PZ24NullstellensatzCoeffLPAndDualCore

namespace PNP.PZ24PHPUnaryNullstellensatzUBCore

open PNP.PZ24NullstellensatzCoeffLPAndDualCore

/-- **`Theorem 2` (Matching `2^{\Theta(n)}` Total Coefficient Size Upper Bound for `PHP_n`):**
for all `n ≥ 1`, `phpUnaryNSProofInt n hn` cast to `ℝ` has every coefficient in `{-1, 1}` and
`totalCoeffSize ≤ 2 ^ (5 * (n + 1))`. -/
theorem theorem2_php_unary_ns_upper_bound {n : Nat} (hn : 1 ≤ n) :
    let π := (phpUnaryNSProofInt n hn).castIntRing (R := ℝ)
    (∀ t ∈ π.terms, t.coeff = 1 ∨ t.coeff = -1) ∧
    π.totalCoeffSize ≤ (2 ^ (5 * (n + 1)) : Nat) := by
  have hspec := buildPHPHoleTerms_spec n n (List.finRange n) (List.finRange (n + 1))
    (by simp) (List.nodup_finRange _) (by simp) (by simpa using hn)
  have htel := pigeonTelescopeTerms_spec n
  have hunit : AllUnitSign (phpUnaryTerms n hn) := fun t ht => by
    rcases List.mem_append.mp ht with hl | hr
    · exact hspec.1 t hl
    · exact htel.1 t hr
  have hlen : (phpUnaryTerms n hn).length ≤ 2 ^ (5 * (n + 1)) := by
    rw [phpUnaryTerms, List.length_append, htel.2.1]
    have hhole : (buildPHPHoleTerms n (List.finRange (n + 1)) (List.finRange n)
        (List.nodup_finRange _) (by simp) (by simpa using hn)).length ≤
        repairedPHPSizeRec n := by
      simpa using hspec.2.1
    exact le_trans (Nat.add_le_add_right hhole _) (repairedPHPSizeRec_plus_telescope_le n hn)
  refine ⟨fun t ht => ?_, ?_⟩
  · simp only [NSWeakeningProof.castIntRing, phpUnaryNSProofInt, List.mem_map] at ht
    obtain ⟨t₀, ht₀, rfl⟩ := ht
    rcases hunit t₀ ht₀ with hc | hc <;> [exact Or.inl (by simp [hc]); exact Or.inr (by simp [hc])]
  · unfold NSWeakeningProof.totalCoeffSize NSWeakeningProof.castIntRing phpUnaryNSProofInt
    dsimp only
    have hsum : ((phpUnaryTerms n hn).map (fun t => ⟨(t.coeff : ℝ), t.axIdx, t.mult⟩) |>.map
        fun t : NSWeakeningTerm ℝ (phpTwinAxioms n) => |t.coeff|).sum =
        ((phpUnaryTerms n hn).length : ℝ) := by
      have hconst : ∀ t ∈ phpUnaryTerms n hn, |(t.coeff : ℝ)| = 1 := fun t ht => by
        rcases hunit t ht with hc | hc <;> simp [hc]
      have hgen : ∀ ts : List (NSWeakeningTerm Int (phpTwinAxioms n)),
          (∀ t ∈ ts, |(t.coeff : ℝ)| = 1) →
          (ts.map (fun t => ⟨(t.coeff : ℝ), t.axIdx, t.mult⟩) |>.map
            fun t : NSWeakeningTerm ℝ (phpTwinAxioms n) => |t.coeff|).sum = (ts.length : ℝ) := by
        intro ts hts
        induction ts with
        | nil => simp
        | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            rw [hts hd List.mem_cons_self,
              ih (fun t ht => hts t (List.mem_cons_of_mem _ ht)), add_comm]
      exact hgen (phpUnaryTerms n hn) hconst
    rw [hsum]
    exact_mod_cast hlen

/-! ## Section 4: Concrete Finite-`n` Verification (`PHP_1`, `PHP_2`, `PHP_3`) -/

private def phpHoleLenAux (n : Nat) :
    Nat → List (Fin (n + 1)) → List (Fin n) → Nat
  | 0, _, _ => 0
  | fuel + 1, S, H =>
      if H.length = 1 then
        match S, H with
        | [p₀, p₁], [_] => if p₀.val < p₁.val then 1 else if p₁.val < p₀.val then 1 else 0
        | _, _ => 0
      else
        let k := H.length
        let kL := (k + 1) / 2
        let kR := k / 2
        let H_L := H.take kL
        let H_R := H.drop kL
        ((listSplits S).map fun p =>
          if kL + 1 ≤ p.1.length then
            2 ^ p.2.length * (2 ^ (p.1.drop (kL + 1)).length *
              phpHoleLenAux n fuel (p.1.take (kL + 1)) H_L)
          else
            2 ^ (p.2.drop (kR + 1)).length * (2 ^ p.1.length *
              phpHoleLenAux n fuel (p.2.take (kR + 1)) H_R)).sum

private theorem buildPHPHoleTermsAux_length (n : Nat) :
    ∀ (fuel : Nat) (S : List (Fin (n + 1))) (H : List (Fin n)),
      (buildPHPHoleTermsAux n fuel S H).length = phpHoleLenAux n fuel S H
  | 0, _, _ => rfl
  | fuel + 1, S, H => by
      by_cases h1 : H.length = 1
      · rcases H with _ | ⟨h₀, _ | _⟩
        · simp at h1
        · rcases S with _ | ⟨p₀, _ | ⟨p₁, _ | _⟩⟩ <;>
            simp only [buildPHPHoleTermsAux, phpHoleLenAux, List.length_singleton, ↓reduceIte] <;>
            try rfl
          split_ifs <;> rfl
        · simp [buildPHPHoleTermsAux, phpHoleLenAux, h1]
      · simp only [buildPHPHoleTermsAux, phpHoleLenAux, h1, ↓reduceIte, List.length_flatMap]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        split_ifs <;>
          simp only [mulNegList_length, mulOneSubList_length,
            buildPHPHoleTermsAux_length n fuel]

/-- Exact total coefficient counts (`4, 23, 219`) and exhaustive `decide` verification across all
Boolean assignments for `PHP_1` (`4` assignments), concrete witness `decide` checks for `PHP_2`,
and universal `eval_eq_one` verification for all `64` `PHP_2` assignments. -/
theorem pz24_php_ub_finite_checks :
    (phpUnaryTerms 1 (by decide)).length = 4 ∧
    (phpUnaryTerms 2 (by decide)).length = 23 ∧
    (phpUnaryTerms 3 (by decide)).length = 219 ∧
    repairedPHPSizeRec 1 + (2 ^ 2 - 1) = 4 ∧
    repairedPHPSizeRec 2 + (2 ^ 3 - 1) = 23 ∧
    (∀ a : Fin ((1 + 1) * 1) → Bool,
      evalIntTerms (phpUnaryTerms 1 (by decide)) a = 1) ∧
    (∀ a : Fin ((2 + 1) * 2) → Bool,
      evalIntTerms (phpUnaryTerms 2 (by decide)) a = 1) := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, ?_⟩
  · rw [phpUnaryTerms, List.length_append, (pigeonTelescopeTerms_spec 3).2.1]
    unfold buildPHPHoleTerms
    rw [buildPHPHoleTermsAux_length]
    decide
  · exact fun a => (phpUnaryNSProofInt 2 (by decide)).eval_eq_one a

end PNP.PZ24PHPUnaryNullstellensatzUBCore
