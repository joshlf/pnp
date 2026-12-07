/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Cai01SymAltAndZPPNPCore

/-!
# Cai (2001) Combinatorial Heart: Iterative Game Learning and `GF(2)` Hash Isolation

This module formalizes the combinatorial and probabilistic core of Jin-Yi Cai,
*"`S_2^P ⊆ ZPP^{NP}`"*, *FOCS '01*, pp. 620–628 (2001, `doi:10.1109/sfcs.2001.959938`),
together with its concrete `CorePolyTimeFn` `NP`-oracle schedule:

1. **Pairwise-Independent `GF(2)` Affine Hashing & Two-Sided Isolation (`Section 1`):**
   - Concrete `GF(2)` inner product `dotWord`, affine row evaluation `affineRow`, and `k`-row
     zero-kernel predicate `affineHashIsZero m k h y` over `Fin (2 ^ (k * (m + 1)))`.
   - Exact single-point uniformity (`affineHash_single_prob`, `Pr[h(y) = 0^k] = 2^{-k}`) and
     exact pairwise independence (`affineHash_pair_prob`, `Pr[h(y₁) = 0^k ∧ h(y₂) = 0^k] = 4^{-k}`
     for `y₁ ≠ y₂`).
   - Two-sided Valiant–Vazirani isolation (`valiant_vazirani_two_sided_isolation`): whenever
     `2 * S.card ≤ 2 ^ k`, every `y ∈ S` satisfies
     `2^{-k} / 2 ≤ Pr[S ∩ h^{-1}(0^k) = {y}] ≤ 2^{-k}`, giving isolation probability `≥ 1 / 8`
     at the canonical scale `k* ∈ {2, ..., m + 2}` and quasi-uniform subset bound
     `S.card * Pr[isolated ∈ B] ≤ 2 * B.card * Pr[isolated]` for every `B ⊆ S`.
2. **Descending-`k` (`b = 12`) Quasi-Uniform Sampler & Light-Column Avoidance (`Section 2`):**
   - `descendSample m S coin` scans `k = m + 2, ..., 2` with `12` independent hashes per level,
     stopping at the first isolating slot.
   - `descendSample_light_le_half`: for any `1/8`-light subset `B ⊆ S` (`8 * B.card ≤ S.card`),
     `Pr[descendSample m S coin ∈ B] ≤ 1 / 2`.
   - `multiSample_light_col_bound`: drawing `2 * m + 5` independent samples ensures the
     probability that any `1/8`-light column refutes all samples is at most `2^{-(m + 5)}`.
3. **Iterative Counterexample-Learning Game Loop (`Section 3`):**
   - Surviving-row set `Surv M Z`, zero-error certification lemmas (`surv_nonempty_of_allOneRow`,
     `no_refuter_implies_not_allZeroCol`), heavy-column shrinkage (`surv_shrink_of_heavy_col`),
     and `6 * m + 1`-step halving termination (`halving_6m1_zero`).
   - Abstract `T = 6 * m + 2`-round learner `caiLearnGame m M coins : Option Bool` proved to
     satisfy unconditional zero-error soundness (`caiLearnGame_never_lies`) and bounded
     abstention (`caiLearnGame_none_prob_le_half`, `Pr[none] ≤ 1 / 2`).
4. **Concrete `CorePolyTimeFn` `NP`-Oracle Compilation (`Section 4`):**
   - Compiles `affineHashIsZero`, the combined 4-tag `NP` oracle `caiOracle V m` (`InNP`),
     and the fixed-schedule `caiNextQuery m` / `caiDecideOut m` (`CorePolyTimeFn`), proving
     exact simulation `evalZPPNP ... = caiLearnGame ...`.
-/

set_option autoImplicit false

namespace PNP.Cai01IterativeGameLearningCore

open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord pairWord_length
  fstWord_pairWord sndWord_pairWord fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge (CorePolyWitness CorePolyTimeFn core_id core_const core_consBit
  core_headBit core_tailW core_isNil core_fst core_snd core_comp core_consBit_of core_tailW_of
  core_isNil_of core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool)
open PNP.OgiwaraWatanabePeqNPTheorem (unaryWord unaryWord_length core_loopN_bounded
  dropUnaryW dropUnaryW_eq core_dropUnaryW takeUnaryW takeUnaryW_eq core_takeUnaryW
  unaryLeW unaryLeW_eq core_unaryLeW)
open PNP.Cai01SymAltAndZPPNPCore

/-! ## Section 1: Pairwise-Independent `GF(2)` Affine Hashing & Two-Sided Isolation -/

/-- `GF(2)` inner product of two Boolean words. -/
def dotWord : Word → Word → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, y :: ys => xor (a && y) (dotWord as ys)

/-- Evaluates a single `GF(2)` affine functional `b ⊕ ⟨a, y⟩` where `row = b :: a` has length
`m + 1` (bias bit `b` at head, coefficient vector `a` in tail). -/
def affineRow (row y : Word) : Bool :=
  xor (row.headD false) (dotWord row.tail y)

/-- `k`-row `GF(2)` affine hash vanishing test `h(y) = 0^k`, where `h` consists of `k` blocks
of length `m + 1`. -/
def affineHashIsZero (m : Nat) : Nat → Word → Word → Bool
  | 0, _, _ => true
  | k + 1, h, y =>
      (!affineRow (h.take (m + 1)) y) && affineHashIsZero m k (h.drop (m + 1)) y

/-- `affineHashIsZero m k h y` depends only on the first `k * (m + 1)` bits of `h`. -/
theorem affineHashIsZero_take (m : Nat) :
    ∀ (k : Nat) (h y : Word),
      affineHashIsZero m k (h.take (k * (m + 1))) y = affineHashIsZero m k h y
  | 0, _, _ => rfl
  | k + 1, h, y => by
      have hmul : (k + 1) * (m + 1) = (m + 1) + k * (m + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have htk : (h.take ((k + 1) * (m + 1))).take (m + 1) = h.take (m + 1) := by
        rw [List.take_take, hmul, Nat.min_eq_left (Nat.le_add_right _ _)]
      have hdr : (h.take ((k + 1) * (m + 1))).drop (m + 1) =
          (h.drop (m + 1)).take (k * (m + 1)) := by
        rw [List.drop_take, hmul, Nat.add_sub_cancel_left]
      simp only [affineHashIsZero, htk, hdr, affineHashIsZero_take m k]

/-- Single-row uniformity: for any `y : Word`, a random `(m + 1)`-bit affine row vanishes on `y`
with exact probability `1 / 2`. -/
theorem affineRow_single_prob (m : Nat) (y : Word) :
    acceptFrac (fun _ h => !affineRow h y) [] (m + 1) = (1 : ℚ) / 2 := by
  have hsplit : m + 1 = 1 + m := by omega
  rw [hsplit]
  have hcongr :
      acceptFrac (fun _ h => !affineRow h y) [] (1 + m) =
      acceptFrac (fun _ h => !affineRow (h.take 1 ++ h.drop 1) y) [] (1 + m) :=
    acceptFrac_congr fun h _ => by rw [List.take_append_drop]
  rw [hcongr, acceptFrac_fubini (fun _ b a => !affineRow (b ++ a) y) [] 1 m]
  -- Swap order via `acceptFrac_fubini` on `(a, b)` or evaluate directly for `b ∈ {false, true}`:
  have hsum :
      (∑ i₁ : Fin (2 ^ 1),
        acceptFrac (fun _ a => !affineRow (wordOfFin 1 i₁ ++ a) y) [] m) = 1 := by
    have h0 : wordOfFin 1 (0 : Fin 2) = [false] := rfl
    have h1 : wordOfFin 1 (1 : Fin 2) = [true] := rfl
    change (∑ i₁ : Fin 2,
      acceptFrac (fun _ a => !affineRow (wordOfFin 1 i₁ ++ a) y) [] m) = 1
    rw [Fin.sum_univ_two]
    have h0' : acceptFrac (fun _ a => !affineRow (wordOfFin 1 0 ++ a) y) [] m =
        acceptFrac (fun _ a => !dotWord a y) [] m :=
      acceptFrac_congr fun a _ => by simp [h0, affineRow]
    have h1' : acceptFrac (fun _ a => !affineRow (wordOfFin 1 1 ++ a) y) [] m =
        acceptFrac (fun _ a => dotWord a y) [] m :=
      acceptFrac_congr fun a _ => by
        simp only [h1, List.singleton_append, affineRow, List.headD_cons, List.tail_cons]
        cases dotWord a y <;> rfl
    rw [h0', h1', acceptFrac_not]
    ring
  rw [hsum]
  norm_num

/-- Two distinct words of the same length differ at some position `i < y₁.length`. -/
private theorem exists_diff_index :
    ∀ {y₁ y₂ : Word}, y₁.length = y₂.length → y₁ ≠ y₂ →
      ∃ i : Nat, i < y₁.length ∧ y₁[i]? ≠ y₂[i]?
  | [], [], _, hne => absurd rfl hne
  | b₁ :: t₁, b₂ :: t₂, hlen, hne => by
      by_cases hb : b₁ = b₂
      · subst hb
        have htne : t₁ ≠ t₂ := fun h => hne (congrArg (b₁ :: ·) h)
        rcases exists_diff_index (Nat.succ.inj hlen) htne with ⟨i, hi, hdiff⟩
        exact ⟨i + 1, Nat.succ_lt_succ hi, by simpa using hdiff⟩
      · exact ⟨0, Nat.succ_pos _, by simpa using hb⟩

/-- Flips bit `i` of word `w`. -/
private def flipBitAt : Nat → Word → Word
  | _, [] => []
  | 0, b :: bs => (!b) :: bs
  | i + 1, b :: bs => b :: flipBitAt i bs

private theorem flipBitAt_length : ∀ (i : Nat) (w : Word), (flipBitAt i w).length = w.length
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | i + 1, _ :: bs => by simp [flipBitAt, flipBitAt_length i bs]

private theorem flipBitAt_involutive : ∀ (i : Nat) (w : Word), flipBitAt i (flipBitAt i w) = w
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, b :: bs => by simp [flipBitAt]
  | i + 1, b :: bs => by simp [flipBitAt, flipBitAt_involutive i bs]

private theorem dotWord_flipBitAt :
    ∀ (i : Nat) (a y : Word), i < a.length → i < y.length →
      dotWord (flipBitAt i a) y = xor (y[i]?.getD false) (dotWord a y)
  | _, [], _, ha, _ => by simp at ha
  | _, _, [], _, hy => by simp at hy
  | 0, a :: as, y :: ys, _, _ => by
      simp only [flipBitAt, dotWord, List.getElem?_cons_zero, Option.getD_some]
      cases a <;> cases y <;> cases dotWord as ys <;> rfl
  | i + 1, a :: as, y :: ys, ha, hy => by
      simp only [flipBitAt, dotWord, List.getElem?_cons_succ]
      rw [dotWord_flipBitAt i as ys (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hy)]
      cases (a && y) <;> cases ys[i]?.getD false <;> cases dotWord as ys <;> rfl

/-- Exact pairwise independence of a single `GF(2)` affine row: for distinct `y₁ ≠ y₂` of
length `m`, `Pr_{b, a}[h(y₁) = 0 ∧ h(y₂) = 0] = 1 / 4`. -/
theorem affineRow_pair_prob (m : Nat) {y₁ y₂ : Word}
    (h1 : y₁.length = m) (h2 : y₂.length = m) (hne : y₁ ≠ y₂) :
    acceptFrac (fun _ h => (!affineRow h y₁) && (!affineRow h y₂)) [] (m + 1) = (1 : ℚ) / 4 := by
  rcases exists_diff_index (h1.trans h2.symm) hne with ⟨i, hi1, hdiff⟩
  have him : i < m := h1 ▸ hi1
  have hi2 : i < y₂.length := h2.symm ▸ him
  -- Show `Pr_a[dotWord a y₁ = dotWord a y₂] = 1 / 2` via the involution `a ↦ flipBitAt i a`!
  have hxor_diff :
      xor (y₁[i]?.getD false) (y₂[i]?.getD false) = true := by
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hdiff ⊢
    simp only [Option.getD_some]
    cases hy1 : y₁[i] <;> cases hy2 : y₂[i] <;> simp_all
  have hflip_dot : ∀ a : Word, a.length = m →
      (dotWord (flipBitAt i a) y₁ == dotWord (flipBitAt i a) y₂) =
        !(dotWord a y₁ == dotWord a y₂) := by
    intro a ha
    rw [dotWord_flipBitAt i a y₁ (ha.symm ▸ him) hi1,
      dotWord_flipBitAt i a y₂ (ha.symm ▸ him) hi2]
    cases hd1 : y₁[i]?.getD false <;> cases hd2 : y₂[i]?.getD false <;>
      cases dotWord a y₁ <;> cases dotWord a y₂ <;> simp_all
  have heq_half :
      acceptFrac (fun _ a => dotWord a y₁ == dotWord a y₂) [] m = (1 : ℚ) / 2 := by
    have hbij :
        acceptCount (fun _ a => dotWord a y₁ == dotWord a y₂) [] m =
        acceptCount (fun _ a => !(dotWord a y₁ == dotWord a y₂)) [] m := by
      unfold acceptCount
      refine Finset.card_bij
        (fun j _ => finOfWord m (flipBitAt i (wordOfFin m j)) (by simp [flipBitAt_length]))
        ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, wordOfFin_finOfWord] at hj ⊢
        rw [hflip_dot (wordOfFin m j) (wordOfFin_length m j), hj]
        rfl
      · intro j₁ _ j₂ _ h
        have hw := congrArg (wordOfFin m) h
        simp only [wordOfFin_finOfWord] at hw
        have hw' := congrArg (flipBitAt i) hw
        rw [flipBitAt_involutive, flipBitAt_involutive] at hw'
        exact wordOfFin_inj m hw'
      · intro j hj
        refine ⟨finOfWord m (flipBitAt i (wordOfFin m j)) (by simp [flipBitAt_length]), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, wordOfFin_finOfWord] at hj ⊢
          rw [hflip_dot (wordOfFin m j) (wordOfFin_length m j)]
          cases hdj : (dotWord (wordOfFin m j) y₁ == dotWord (wordOfFin m j) y₂) with
          | true => simp [hdj] at hj
          | false => rfl
        · apply wordOfFin_inj m
          simp [flipBitAt_involutive]
    have hnot := acceptFrac_not (fun _ a => dotWord a y₁ == dotWord a y₂) [] m
    have heq_f : acceptFrac (fun _ a => dotWord a y₁ == dotWord a y₂) [] m =
        acceptFrac (fun _ a => !(dotWord a y₁ == dotWord a y₂)) [] m := by
      unfold acceptFrac; rw [hbij]
    linarith
  -- Now split `(b, a)` over `1 + m` bits: for each `a`, `b` hits both zeros iff `dot y₁ = dot y₂` and `b = dot y₁`.
  have hsplit : m + 1 = 1 + m := by omega
  rw [hsplit]
  have hcongr :
      acceptFrac (fun _ h => (!affineRow h y₁) && (!affineRow h y₂)) [] (1 + m) =
      acceptFrac (fun _ h =>
        (!affineRow (h.take 1 ++ h.drop 1) y₁) && (!affineRow (h.take 1 ++ h.drop 1) y₂)) [] (1 + m) :=
    acceptFrac_congr fun h _ => by rw [List.take_append_drop]
  rw [hcongr, acceptFrac_fubini
    (fun _ b a => (!affineRow (b ++ a) y₁) && (!affineRow (b ++ a) y₂)) [] 1 m]
  have h0 : wordOfFin 1 (0 : Fin 2) = [false] := rfl
  have h1 : wordOfFin 1 (1 : Fin 2) = [true] := rfl
  change (∑ i₁ : Fin 2,
    acceptFrac (fun _ a =>
      (!affineRow (wordOfFin 1 i₁ ++ a) y₁) && (!affineRow (wordOfFin 1 i₁ ++ a) y₂)) [] m) /
    ((2 ^ 1 : Nat) : ℚ) = (1 : ℚ) / 4
  rw [Fin.sum_univ_two]
  have hsum :
      acceptFrac (fun _ a =>
        (!affineRow (wordOfFin 1 0 ++ a) y₁) && (!affineRow (wordOfFin 1 0 ++ a) y₂)) [] m +
      acceptFrac (fun _ a =>
        (!affineRow (wordOfFin 1 1 ++ a) y₁) && (!affineRow (wordOfFin 1 1 ++ a) y₂)) [] m =
      acceptFrac (fun _ a => dotWord a y₁ == dotWord a y₂) [] m := by
    unfold acceptFrac
    rw [← add_div]
    congr 1
    exact_mod_cast (by
      unfold acceptCount
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [h0, h1, List.singleton_append, affineRow, List.headD_cons, List.tail_cons]
      have hbool : ∀ a b : Bool,
          ((if (!(false ^^ a) && !(false ^^ b)) = true then 1 else 0) +
            (if (!(true ^^ a) && !(true ^^ b)) = true then 1 else 0) : Nat) =
          if (a == b) = true then 1 else 0 := by decide
      exact hbool _ _ :
        acceptCount (fun _ a =>
          (!affineRow (wordOfFin 1 0 ++ a) y₁) && (!affineRow (wordOfFin 1 0 ++ a) y₂)) [] m +
        acceptCount (fun _ a =>
          (!affineRow (wordOfFin 1 1 ++ a) y₁) && (!affineRow (wordOfFin 1 1 ++ a) y₂)) [] m =
        acceptCount (fun _ a => dotWord a y₁ == dotWord a y₂) [] m)
  rw [hsum, heq_half]
  norm_num

/-- Exact uniformity of `k`-row `GF(2)` affine hashing: `Pr_h[h(y) = 0^k] = (1 / 2) ^ k`. -/
theorem affineHash_single_prob (m : Nat) :
    ∀ (k : Nat) (y : Word),
      acceptFrac (fun _ h => affineHashIsZero m k h y) [] (k * (m + 1)) = ((1 : ℚ) / 2) ^ k
  | 0, y => by
      rw [Nat.zero_mul, pow_zero]
      exact acceptFrac_independent_of_coin (b := true) (fun _ _ => rfl)
  | k + 1, y => by
      have hmul : (k + 1) * (m + 1) = (m + 1) + k * (m + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hmul, pow_succ']
      have hcongr :
          acceptFrac (fun _ h => affineHashIsZero m (k + 1) h y) [] ((m + 1) + k * (m + 1)) =
          acceptFrac (fun _ h =>
            (!affineRow (h.take (m + 1)) y) &&
            affineHashIsZero m k (h.drop (m + 1)) y) [] ((m + 1) + k * (m + 1)) :=
        acceptFrac_congr fun _ _ => rfl
      rw [hcongr, acceptFrac_prod_indep (fun _ r => !affineRow r y)
        (fun _ rest => affineHashIsZero m k rest y) [] (m + 1) (k * (m + 1)),
        affineRow_single_prob m y, affineHash_single_prob m k y]

/-- Exact pairwise independence of `k`-row `GF(2)` affine hashing: for distinct `y₁ ≠ y₂`
of length `m`, `Pr_h[h(y₁) = 0^k ∧ h(y₂) = 0^k] = (1 / 4) ^ k`. -/
theorem affineHash_pair_prob (m : Nat) :
    ∀ (k : Nat) {y₁ y₂ : Word}, y₁.length = m → y₂.length = m → y₁ ≠ y₂ →
      acceptFrac (fun _ h => affineHashIsZero m k h y₁ && affineHashIsZero m k h y₂)
        [] (k * (m + 1)) = ((1 : ℚ) / 4) ^ k
  | 0, _, _, _, _, _ => by
      rw [Nat.zero_mul, pow_zero]
      exact acceptFrac_independent_of_coin (b := true) (fun _ _ => rfl)
  | k + 1, y₁, y₂, h1, h2, hne => by
      have hmul : (k + 1) * (m + 1) = (m + 1) + k * (m + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hmul, pow_succ']
      have hcongr :
          acceptFrac (fun _ h => affineHashIsZero m (k + 1) h y₁ && affineHashIsZero m (k + 1) h y₂)
            [] ((m + 1) + k * (m + 1)) =
          acceptFrac (fun _ h =>
            ((!affineRow (h.take (m + 1)) y₁) && (!affineRow (h.take (m + 1)) y₂)) &&
            (affineHashIsZero m k (h.drop (m + 1)) y₁ && affineHashIsZero m k (h.drop (m + 1)) y₂))
            [] ((m + 1) + k * (m + 1)) :=
        acceptFrac_congr fun h _ => by
          simp only [affineHashIsZero]
          cases affineRow (h.take (m + 1)) y₁ <;> cases affineRow (h.take (m + 1)) y₂ <;>
            cases affineHashIsZero m k (h.drop (m + 1)) y₁ <;>
            cases affineHashIsZero m k (h.drop (m + 1)) y₂ <;> rfl
      rw [hcongr, acceptFrac_prod_indep
        (fun _ r => (!affineRow r y₁) && (!affineRow r y₂))
        (fun _ rest => affineHashIsZero m k rest y₁ && affineHashIsZero m k rest y₂)
        [] (m + 1) (k * (m + 1)),
        affineRow_pair_prob m h1 h2 hne, affineHash_pair_prob m k h1 h2 hne]

/-- Predicate that hash `h` uniquely isolates element `y` inside `S ⊆ Fin (2 ^ m)`. -/
def isolatesAt (m k : Nat) (S : Finset (Fin (2 ^ m))) (y : Fin (2 ^ m)) (h : Word) : Bool :=
  decide (y ∈ S ∧ affineHashIsZero m k h (wordOfFin m y) = true ∧
    ∀ y' ∈ S, y' ≠ y → affineHashIsZero m k h (wordOfFin m y') = false)

/-- Predicate that hash `h` isolates a unique element of `S` lying in `B ⊆ S`. -/
def isolatesIn (m k : Nat) (S B : Finset (Fin (2 ^ m))) (h : Word) : Bool :=
  decide (∃ y ∈ B, isolatesAt m k S y h = true)

/-- Predicate that hash `h` isolates some unique element of `S`. -/
def isolatesSome (m k : Nat) (S : Finset (Fin (2 ^ m))) (h : Word) : Bool :=
  isolatesIn m k S S h

/-- Mutual exclusion: a hash `h` cannot isolate two distinct elements `y₁ ≠ y₂` of `S`. -/
theorem isolatesAt_unique {m k : Nat} {S : Finset (Fin (2 ^ m))} {y₁ y₂ : Fin (2 ^ m)} {h : Word}
    (h1 : isolatesAt m k S y₁ h = true) (h2 : isolatesAt m k S y₂ h = true) : y₁ = y₂ := by
  simp only [isolatesAt, decide_eq_true_eq] at h1 h2
  by_contra hne
  have hf := h1.2.2 y₂ h2.1 (Ne.symm hne)
  rw [h2.2.1] at hf; cases hf

/-- Exact disjoint-sum decomposition `Pr[isolatesIn S B] = ∑ y ∈ B, Pr[isolatesAt S y]`. -/
theorem acceptFrac_isolatesIn_sum (m k : Nat) (S B : Finset (Fin (2 ^ m))) :
    acceptFrac (fun _ h => isolatesIn m k S B h) [] (k * (m + 1)) =
      ∑ y ∈ B, acceptFrac (fun _ h => isolatesAt m k S y h) [] (k * (m + 1)) := by
  unfold acceptFrac
  rw [← Finset.sum_div]
  congr 1
  exact_mod_cast (by
    unfold acceptCount
    have hEq :
        (Finset.univ.filter fun i : Fin (2 ^ (k * (m + 1))) =>
          isolatesIn m k S B (wordOfFin (k * (m + 1)) i) = true) =
        B.biUnion (fun y =>
          Finset.univ.filter fun i : Fin (2 ^ (k * (m + 1))) =>
            isolatesAt m k S y (wordOfFin (k * (m + 1)) i) = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, isolatesIn,
        decide_eq_true_eq]
    rw [hEq, Finset.card_biUnion]
    intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact hne (isolatesAt_unique h1 h2) :
      acceptCount (fun _ h => isolatesIn m k S B h) [] (k * (m + 1)) =
        ∑ y ∈ B, acceptCount (fun _ h => isolatesAt m k S y h) [] (k * (m + 1)))

/-- **Two-Sided Valiant–Vazirani Isolation Theorem:** For any `S ⊆ Fin (2 ^ m)` and any `k` with
`2 * S.card ≤ 2 ^ k`, every `y ∈ S` has isolation probability sandwiched between
`(1 / 2) * (1 / 2)^k` and `(1 / 2)^k`. -/
theorem valiant_vazirani_two_sided_isolation (m k : Nat) (S : Finset (Fin (2 ^ m)))
    (hk : 2 * S.card ≤ 2 ^ k) {y : Fin (2 ^ m)} (hy : y ∈ S) :
    ((1 : ℚ) / 2) * ((1 : ℚ) / 2) ^ k ≤
      acceptFrac (fun _ h => isolatesAt m k S y h) [] (k * (m + 1)) ∧
    acceptFrac (fun _ h => isolatesAt m k S y h) [] (k * (m + 1)) ≤
      ((1 : ℚ) / 2) ^ k := by
  constructor
  · -- Lower bound via union bound over collisions `y' ∈ S.erase y`:
    let coll : {y' // y' ∈ S.erase y} → Word → Word → Bool := fun y' _ h =>
      affineHashIsZero m k h (wordOfFin m y) && affineHashIsZero m k h (wordOfFin m y'.1)
    let hitY : Word → Word → Bool := fun _ h => affineHashIsZero m k h (wordOfFin m y)
    have hsplit :
        acceptFrac hitY [] (k * (m + 1)) ≤
          acceptFrac (fun _ h => isolatesAt m k S y h) [] (k * (m + 1)) +
          ∑ y' : {y' // y' ∈ S.erase y}, acceptFrac (coll y') [] (k * (m + 1)) := by
      let ev : Option {y' // y' ∈ S.erase y} → Word → Word → Bool
        | none => fun _ h => isolatesAt m k S y h
        | some y' => coll y'
      have hu := acceptFrac_union_bound ev hitY [] (k * (m + 1)) fun h _ hhit => by
        by_cases hall : ∀ y' ∈ S, y' ≠ y → affineHashIsZero m k h (wordOfFin m y') = false
        · refine ⟨none, ?_⟩
          simp only [ev, isolatesAt, decide_eq_true_eq]
          exact ⟨hy, hhit, hall⟩
        · push Not at hall
          rcases hall with ⟨y', hy'S, hne, hnotf⟩
          have htrue : affineHashIsZero m k h (wordOfFin m y') = true := by
            cases hv : affineHashIsZero m k h (wordOfFin m y') <;> simp_all
          refine ⟨some ⟨y', Finset.mem_erase.mpr ⟨hne, hy'S⟩⟩, ?_⟩
          simp only [ev, coll, Bool.and_eq_true]
          exact ⟨hhit, htrue⟩
      rw [Fintype.sum_option] at hu
      exact hu
    have hhit_eq : acceptFrac hitY [] (k * (m + 1)) = ((1 : ℚ) / 2) ^ k :=
      affineHash_single_prob m k (wordOfFin m y)
    have hcoll_eq : ∀ y' : {y' // y' ∈ S.erase y},
        acceptFrac (coll y') [] (k * (m + 1)) = ((1 : ℚ) / 4) ^ k := by
      intro y'
      have hne : y'.1 ≠ y := (Finset.mem_erase.mp y'.2).1
      have hwne : wordOfFin m y ≠ wordOfFin m y'.1 := fun h => hne (wordOfFin_inj m h).symm
      exact affineHash_pair_prob m k (wordOfFin_length m y) (wordOfFin_length m y'.1) hwne
    have hsum_coll :
        (∑ y' : {y' // y' ∈ S.erase y}, acceptFrac (coll y') [] (k * (m + 1))) ≤
          (S.card : ℚ) * ((1 : ℚ) / 4) ^ k := by
      rw [Finset.sum_congr rfl fun y' _ => hcoll_eq y']
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hle : ((S.erase y).card : ℚ) ≤ (S.card : ℚ) := by
        exact_mod_cast Finset.card_erase_le
      exact mul_le_mul_of_nonneg_right hle (by positivity)
    have h2S : (S.card : ℚ) * ((1 : ℚ) / 4) ^ k ≤ ((1 : ℚ) / 2) * ((1 : ℚ) / 2) ^ k := by
      have hkq : (2 : ℚ) * (S.card : ℚ) ≤ ((2 ^ k : Nat) : ℚ) := by exact_mod_cast hk
      have h4 : ((1 : ℚ) / 4) ^ k = ((1 : ℚ) / 2) ^ k * ((1 : ℚ) / 2) ^ k := by
        rw [← mul_pow]; norm_num
      have h2inv : ((1 : ℚ) / 2) ^ k = 1 / ((2 ^ k : Nat) : ℚ) := by
        rw [one_div, inv_pow, one_div]; push_cast; rfl
      have hpos := two_pow_rat_pos k
      have hS_le : (S.card : ℚ) * ((1 : ℚ) / 2) ^ k ≤ (1 : ℚ) / 2 := by
        rw [h2inv, mul_one_div, div_le_iff₀ hpos]
        linarith
      rw [h4, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hS_le (by positivity)
    linarith
  · -- Upper bound: isolating `y` implies `h(y) = 0^k`.
    rw [← affineHash_single_prob m k (wordOfFin m y)]
    refine acceptFrac_mono fun h _ hiso => ?_
    simp only [isolatesAt, decide_eq_true_eq] at hiso
    exact hiso.2.1

/-- Quasi-uniform subset bound: whenever `2 * S.card ≤ 2 ^ k` and `B ⊆ S`,
`S.card * Pr[isolatesIn S B] ≤ 2 * B.card * Pr[isolatesSome S]`. -/
theorem isolated_in_subset_bound (m k : Nat) (S B : Finset (Fin (2 ^ m)))
    (hBS : B ⊆ S) (hk : 2 * S.card ≤ 2 ^ k) :
    (S.card : ℚ) * acceptFrac (fun _ h => isolatesIn m k S B h) [] (k * (m + 1)) ≤
      2 * (B.card : ℚ) * acceptFrac (fun _ h => isolatesSome m k S h) [] (k * (m + 1)) := by
  have hB_le : acceptFrac (fun _ h => isolatesIn m k S B h) [] (k * (m + 1)) ≤
      (B.card : ℚ) * ((1 : ℚ) / 2) ^ k := by
    rw [acceptFrac_isolatesIn_sum]
    calc
      _ ≤ ∑ _y ∈ B, ((1 : ℚ) / 2) ^ k :=
        Finset.sum_le_sum fun y hy => (valiant_vazirani_two_sided_isolation m k S hk (hBS hy)).2
      _ = (B.card : ℚ) * ((1 : ℚ) / 2) ^ k := by simp
  have hS_ge : (S.card : ℚ) * (((1 : ℚ) / 2) * ((1 : ℚ) / 2) ^ k) ≤
      acceptFrac (fun _ h => isolatesSome m k S h) [] (k * (m + 1)) := by
    unfold isolatesSome
    rw [acceptFrac_isolatesIn_sum]
    calc
      (S.card : ℚ) * (((1 : ℚ) / 2) * ((1 : ℚ) / 2) ^ k)
          = ∑ _y ∈ S, ((1 : ℚ) / 2) * ((1 : ℚ) / 2) ^ k := by simp
      _ ≤ _ := Finset.sum_le_sum fun y hy => (valiant_vazirani_two_sided_isolation m k S hk hy).1
  have hS0 : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
  have hB0 : (0 : ℚ) ≤ (B.card : ℚ) := Nat.cast_nonneg _
  nlinarith

/-- For any `1/8`-light subset `B ⊆ S` (`8 * B.card ≤ S.card`) and any scale `k` with
`2 * S.card ≤ 2 ^ k`, `Pr[isolatesIn S B] ≤ (1 / 4) * Pr[isolatesSome S]`. -/
theorem isolated_light_quarter_bound (m k : Nat) (S B : Finset (Fin (2 ^ m)))
    (hBS : B ⊆ S) (hS_pos : 0 < S.card) (hk : 2 * S.card ≤ 2 ^ k) (hlight : 8 * B.card ≤ S.card) :
    acceptFrac (fun _ h => isolatesIn m k S B h) [] (k * (m + 1)) ≤
      ((1 : ℚ) / 4) * acceptFrac (fun _ h => isolatesSome m k S h) [] (k * (m + 1)) := by
  have hsub := isolated_in_subset_bound m k S B hBS hk
  have hSpos : (0 : ℚ) < (S.card : ℚ) := by exact_mod_cast hS_pos
  have hlq : (8 : ℚ) * (B.card : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hlight
  have hp0 : 0 ≤ acceptFrac (fun _ h => isolatesSome m k S h) [] (k * (m + 1)) :=
    acceptFrac_nonneg _ _ _
  nlinarith

/-- Existence of the canonical isolation scale `k* ∈ {2, ..., m + 2}` satisfying
`2 ^ (k* - 2) ≤ S.card` and `2 * S.card ≤ 2 ^ k*` for every nonempty `S ⊆ Fin (2 ^ m)`. -/
theorem exists_isolation_scale (m : Nat) (S : Finset (Fin (2 ^ m))) (hne : S.Nonempty) :
    ∃ k : Nat, 2 ≤ k ∧ k ≤ m + 2 ∧ 2 ^ (k - 2) ≤ S.card ∧ 2 * S.card ≤ 2 ^ k := by
  have hS_pos : 1 ≤ S.card := Finset.Nonempty.card_pos hne
  have hS_le : S.card ≤ 2 ^ m := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin (2 ^ m))).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ m := by simp
  -- Take `k = Nat.log 2 S.card + 2`!
  let l := Nat.log 2 S.card
  have hpow_le : 2 ^ l ≤ S.card := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : S.card < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by omega) S.card
  have hl_le : l ≤ m := by
    by_contra hgt
    have hm1 : m + 1 ≤ l := by omega
    have hbig : 2 ^ (m + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) hm1
    have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ']
    omega
  refine ⟨l + 2, by omega, by omega, by simpa using hpow_le, ?_⟩
  have h2pow : 2 ^ (l + 2) = 2 * 2 ^ (l + 1) := by rw [Nat.pow_succ']
  omega

/-- At the canonical scale `k*`, a random `k*`-row `GF(2)` affine hash isolates a unique element
of `S` with probability `≥ 1 / 8`. -/
theorem isolation_prob_ge_eighth (m k : Nat) (S : Finset (Fin (2 ^ m)))
    (hk_ge : 2 ≤ k) (hlow : 2 ^ (k - 2) ≤ S.card) (hhigh : 2 * S.card ≤ 2 ^ k) :
    (1 : ℚ) / 8 ≤ acceptFrac (fun _ h => isolatesSome m k S h) [] (k * (m + 1)) := by
  unfold isolatesSome
  rw [acceptFrac_isolatesIn_sum]
  have hge : (S.card : ℚ) * (((1 : ℚ) / 2) * ((1 : ℚ) / 2) ^ k) ≤
      ∑ y ∈ S, acceptFrac (fun _ h => isolatesAt m k S y h) [] (k * (m + 1)) := by
    calc
      (S.card : ℚ) * (((1 : ℚ) / 2) * ((1 : ℚ) / 2) ^ k)
          = ∑ _y ∈ S, ((1 : ℚ) / 2) * ((1 : ℚ) / 2) ^ k := by simp
      _ ≤ _ := Finset.sum_le_sum fun y hy => (valiant_vazirani_two_sided_isolation m k S hhigh hy).1
  have hpow : 4 * 2 ^ (k - 2) = 2 ^ k := by
    have hk2 : k = (k - 2) + 2 := by omega
    conv_rhs => rw [hk2, Nat.pow_add]
    ring
  have h4S : ((2 ^ k : Nat) : ℚ) ≤ 4 * (S.card : ℚ) := by
    have : 2 ^ k ≤ 4 * S.card := by omega
    exact_mod_cast this
  have h2inv : ((1 : ℚ) / 2) ^ k = 1 / ((2 ^ k : Nat) : ℚ) := by
    rw [one_div, inv_pow, one_div]; push_cast; rfl
  have hpos := two_pow_rat_pos k
  have h18 : (1 : ℚ) / 8 ≤ (S.card : ℚ) * (((1 : ℚ) / 2) * ((1 : ℚ) / 2) ^ k) := by
    rw [h2inv]
    have hmul : (S.card : ℚ) * ((1 : ℚ) / 2 * (1 / ((2 ^ k : Nat) : ℚ))) =
        (S.card : ℚ) / (2 * ((2 ^ k : Nat) : ℚ)) := by ring
    rw [hmul, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  linarith

/-! ## Section 2: Descending-`k` (`b = 12`) Sampler & `2m + 5`-Sample Light-Column Union Bound -/

/-- Number of coin bits per affine hash slot: `(m + 2) * (m + 1)`. -/
def slotBits (m : Nat) : Nat := (m + 2) * (m + 1)

/-- Number of hash slots per descending-`k` sample: `12 * (m + 1)` (`12` trials at each
`k ∈ {m + 2, m + 1, ..., 2}`). -/
def sampleSlots (m : Nat) : Nat := 12 * (m + 1)

/-- Total coin bits per descending-`k` sample: `sampleSlots m * slotBits m`. -/
def sampleCoins (m : Nat) : Nat := sampleSlots m * slotBits m

/-- Scale `k` assigned to slot index `slot < 12 * (m + 1)`: `k = m + 2 - slot / 12`. -/
def slotScale (m slot : Nat) : Nat := m + 2 - slot / 12

/-- Extracts the `slot`-th hash chunk of length `slotBits m` from `coin`. -/
def getSlotChunk (m slot : Nat) (coin : Word) : Word :=
  (coin.drop (slot * slotBits m)).take (slotBits m)

/-- Extracts the first `k * (m + 1)` bits of `getSlotChunk m slot coin` for `k = slotScale m slot`. -/
def getSlotHash (m slot : Nat) (coin : Word) : Word :=
  (getSlotChunk m slot coin).take (slotScale m slot * (m + 1))

/-- First isolating slot index in `{0, ..., sampleSlots m - 1}`, or `none` if no slot isolates. -/
def firstIsolatingSlot (m : Nat) (S : Finset (Fin (2 ^ m))) (coin : Word) : Option Nat :=
  (List.range (sampleSlots m)).find? fun slot =>
    isolatesSome m (slotScale m slot) S (getSlotHash m slot coin)

/-- Bit-by-bit `true`-first prefix extraction of a `len`-bit word from a prefix-existence oracle
`hasExt : Word → Bool`. -/
def extractBits (hasExt : Word → Bool) : Nat → Word → Word
  | 0, pref => pref
  | k + 1, pref =>
      if hasExt (pref ++ [true]) then extractBits hasExt k (pref ++ [true])
      else extractBits hasExt k (pref ++ [false])

/-- Exact length of `extractBits hasExt k pref`. -/
@[simp]
theorem extractBits_length (hasExt : Word → Bool) :
    ∀ (k : Nat) (pref : Word), (extractBits hasExt k pref).length = pref.length + k
  | 0, pref => by simp [extractBits]
  | k + 1, pref => by
      simp only [extractBits]
      split_ifs <;> (rw [extractBits_length]; simp; omega)

/-- Correctness of `extractBits`: if `hasExt` decides prefix extendability into a predicate `P`
on `m`-bit words and some `m`-bit word satisfies `P`, then `extractBits hasExt m []` satisfies `P`. -/
theorem extractBits_spec {m : Nat} {P : Word → Bool} {hasExt : Word → Bool}
    (hExt : ∀ pref : Word, pref.length ≤ m →
      (hasExt pref = true ↔ ∃ w : Word, w.length = m ∧ w.take pref.length = pref ∧ P w = true))
    (hex : ∃ w : Word, w.length = m ∧ P w = true) :
    P (extractBits hasExt m []) = true := by
  have hinv : ∀ (k : Nat) (pref : Word), pref.length + k = m →
      (∃ w : Word, w.length = m ∧ w.take pref.length = pref ∧ P w = true) →
      P (extractBits hasExt k pref) = true := by
    intro k
    induction k with
    | zero =>
        intro pref hlen ⟨w, hwlen, htk, hPw⟩
        have hpref : pref.length = m := by omega
        have heq : pref = w := by
          rw [← htk, hpref, ← hwlen, List.take_length]
        simpa [extractBits, heq] using hPw
    | succ k ih =>
        intro pref hlen ⟨w, hwlen, htk, hPw⟩
        simp only [extractBits]
        have hlt : pref.length < m := by omega
        by_cases ht : hasExt (pref ++ [true]) = true
        · simp only [ht, ↓reduceIte]
          have h1 := (hExt (pref ++ [true]) (by simp; omega)).mp ht
          exact ih (pref ++ [true]) (by simp; omega) h1
        · simp only [ht]
          have hpref_bit : w[pref.length]'(by omega) = false := by
            cases hb : w[pref.length]'(by omega) with
            | false => rfl
            | true =>
                exfalso
                apply ht
                refine (hExt (pref ++ [true]) (by simp; omega)).mpr ⟨w, hwlen, ?_, hPw⟩
                rw [List.length_append, List.length_singleton,
                  List.take_succ_eq_append_getElem (by omega), htk, hb]
          refine ih (pref ++ [false]) (by simp; omega) ⟨w, hwlen, ?_, hPw⟩
          rw [List.length_append, List.length_singleton,
            List.take_succ_eq_append_getElem (by omega), htk, hpref_bit]
  exact hinv m [] (by simp) (by
    rcases hex with ⟨w, hwlen, hPw⟩
    exact ⟨w, hwlen, by simp, hPw⟩)

/-- Uniqueness corollary: if `y` is the unique `m`-bit word satisfying `P`, then
`extractBits hasExt m [] = y`. -/
theorem extractBits_unique {m : Nat} {P : Word → Bool} {hasExt : Word → Bool}
    (hExt : ∀ pref : Word, pref.length ≤ m →
      (hasExt pref = true ↔ ∃ w : Word, w.length = m ∧ w.take pref.length = pref ∧ P w = true))
    {y : Word} (hylen : y.length = m) (hPy : P y = true)
    (huniq : ∀ w : Word, w.length = m → P w = true → w = y) :
    extractBits hasExt m [] = y :=
  huniq _ (by rw [extractBits_length]; simp) (extractBits_spec hExt ⟨y, hylen, hPy⟩)

/-- Descending-`k` (`b = 12`) isolated sample from `S ⊆ Fin (2 ^ m)` using `sampleCoins m`
random bits, matching exact bit-by-bit `NP`-oracle extraction on the first isolating slot
(defaulting to slot `0` extraction if no slot isolates). -/
def descendSample (m : Nat) (S : Finset (Fin (2 ^ m))) (coin : Word) : Fin (2 ^ m) :=
  let slot := (firstIsolatingSlot m S coin).getD 0
  let k := slotScale m slot
  let h := getSlotHash m slot coin
  let w := extractBits
    (fun pref => decide (∃ y ∈ S, (wordOfFin m y).take pref.length = pref ∧
      affineHashIsZero m k h (wordOfFin m y) = true)) m []
  finOfWord m w (by rw [extractBits_length]; simp)

/-- If slot `slot` isolates a unique `y ∈ S`, then `descendSample` on that first isolating slot
returns `y` exactly. -/
theorem descendSample_eq_isolated {m : Nat} {S : Finset (Fin (2 ^ m))} {coin : Word}
    {slot : Nat} {y : Fin (2 ^ m)}
    (hfirst : firstIsolatingSlot m S coin = some slot)
    (hiso : isolatesAt m (slotScale m slot) S y (getSlotHash m slot coin) = true) :
    descendSample m S coin = y := by
  simp only [descendSample, hfirst, Option.getD_some]
  have hiso' := hiso
  simp only [isolatesAt, decide_eq_true_eq] at hiso'
  let k := slotScale m slot
  let h := getSlotHash m slot coin
  let P : Word → Bool := fun w =>
    decide (∃ z ∈ S, wordOfFin m z = w ∧ affineHashIsZero m k h w = true)
  have hExt : ∀ pref : Word, pref.length ≤ m →
      (decide (∃ z ∈ S, (wordOfFin m z).take pref.length = pref ∧
        affineHashIsZero m k h (wordOfFin m z) = true) = true ↔
        ∃ w : Word, w.length = m ∧ w.take pref.length = pref ∧ P w = true) := by
    intro pref _
    simp only [decide_eq_true_eq, P]
    constructor
    · rintro ⟨z, hzS, htk, hhz⟩
      exact ⟨wordOfFin m z, wordOfFin_length m z, htk, z, hzS, rfl, hhz⟩
    · rintro ⟨w, _, htk, z, hzS, rfl, hhz⟩
      exact ⟨z, hzS, htk, hhz⟩
  have heq : extractBits
      (fun pref => decide (∃ z ∈ S, (wordOfFin m z).take pref.length = pref ∧
        affineHashIsZero m k h (wordOfFin m z) = true)) m [] = wordOfFin m y := by
    refine extractBits_unique hExt (wordOfFin_length m y)
      (by simp only [P, decide_eq_true_eq]; exact ⟨y, hiso'.1, rfl, hiso'.2.1⟩) ?_
    intro w hwlen hPw
    simp only [P, decide_eq_true_eq] at hPw
    rcases hPw with ⟨z, hzS, rfl, hhz⟩
    by_contra hne
    have hzne : z ≠ y := fun h => hne (congrArg (wordOfFin m) h)
    have hf := hiso'.2.2 z hzS hzne
    rw [hhz] at hf; cases hf
  apply wordOfFin_inj m
  rw [wordOfFin_finOfWord, heq]

/-- Probability of an event depending on a single hash slot `slot < sampleSlots m` equals its
probability over `k * (m + 1)` bits (`k = slotScale m slot`). -/
private theorem acceptFrac_single_slot (m slot : Nat) (hslot : slot < sampleSlots m)
    (P : Word → Bool) :
    acceptFrac (fun _ c => P (getSlotHash m slot c)) [] (sampleCoins m) =
      acceptFrac (fun _ h => P h) [] (slotScale m slot * (m + 1)) := by
  have hk_le : slotScale m slot ≤ m + 2 := by unfold slotScale; omega
  have hbits_le : slotScale m slot * (m + 1) ≤ slotBits m :=
    Nat.mul_le_mul_right (m + 1) hk_le
  have hpref : slot * slotBits m + slotBits m ≤ sampleCoins m := by
    unfold sampleCoins
    calc
      slot * slotBits m + slotBits m = (slot + 1) * slotBits m := by ring
      _ ≤ sampleSlots m * slotBits m := Nat.mul_le_mul_right _ hslot
  -- Split `sampleCoins m = (slot * slotBits m) + (slotBits m + rem)`.
  have hsplit1 : sampleCoins m = slot * slotBits m + (sampleCoins m - slot * slotBits m) := by
    omega
  rw [hsplit1]
  have hdrop :
      acceptFrac (fun _ c => P (getSlotHash m slot c)) []
        (slot * slotBits m + (sampleCoins m - slot * slotBits m)) =
      acceptFrac (fun _ c =>
        true && P (((c.drop (slot * slotBits m)).take (slotBits m)).take (slotScale m slot * (m + 1))))
        [] (slot * slotBits m + (sampleCoins m - slot * slotBits m)) :=
    acceptFrac_congr fun _ _ => by simp [getSlotHash, getSlotChunk]
  rw [hdrop, acceptFrac_prod_indep (fun _ _ => true)
    (fun _ d => P ((d.take (slotBits m)).take (slotScale m slot * (m + 1))))
    [] (slot * slotBits m) (sampleCoins m - slot * slotBits m)]
  rw [acceptFrac_independent_of_coin (b := true) (fun _ _ => rfl)]
  simp only [↓reduceIte, one_mul]
  have htake :
      acceptFrac (fun _ d => P ((d.take (slotBits m)).take (slotScale m slot * (m + 1))))
        [] (sampleCoins m - slot * slotBits m) =
      acceptFrac (fun _ d => P (d.take (slotScale m slot * (m + 1))))
        [] (sampleCoins m - slot * slotBits m) :=
    acceptFrac_congr fun d _ => by
      rw [List.take_take, Nat.min_eq_left hbits_le]
  rw [htake]
  exact acceptFrac_take_prefix (fun _ h => P h) [] (by omega)

/-- Exact product independence of `t` consecutive hash slots starting at `base`
(`base + t ≤ sampleSlots m`). -/
private theorem acceptFrac_consec_slots_all_fail (m base : Nat) (P : Word → Bool) :
    ∀ t : Nat, base + t ≤ sampleSlots m →
      acceptFrac (fun _ c =>
        decide (∀ j : Fin t, P (getSlotHash m (base + j.val) c) = false)) [] (sampleCoins m) =
      ∏ j : Fin t, acceptFrac (fun _ h => !P h) [] (slotScale m (base + j.val) * (m + 1)) := by
  intro t
  induction t generalizing base with
  | zero =>
      intro _
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact acceptFrac_independent_of_coin (b := true) (fun _ _ => by simp)
  | succ t ih =>
      intro hbt
      have hsplit : sampleCoins m =
          (base * slotBits m + slotBits m) + (sampleCoins m - (base * slotBits m + slotBits m)) := by
        have h1 : (base + 1) * slotBits m ≤ sampleSlots m * slotBits m :=
          Nat.mul_le_mul_right _ (by omega)
        unfold sampleCoins
        have h2 : base * slotBits m + slotBits m = (base + 1) * slotBits m := by ring
        omega
      -- Split at `(base + 1) * slotBits m` so slot `base` is in left half and `base+1..base+t` in right.
      have hcongr :
          acceptFrac (fun _ c =>
            decide (∀ j : Fin (t + 1), P (getSlotHash m (base + j.val) c) = false)) [] (sampleCoins m) =
          acceptFrac (fun _ c =>
            (!P (getSlotHash m base (c.take (base * slotBits m + slotBits m)))) &&
            decide (∀ j : Fin t,
              P ((((c.drop (base * slotBits m + slotBits m)).drop (j.val * slotBits m)).take
                (slotBits m)).take (slotScale m (base + 1 + j.val) * (m + 1))) = false))
            [] ((base * slotBits m + slotBits m) + (sampleCoins m - (base * slotBits m + slotBits m))) := by
        rw [← hsplit]
        refine acceptFrac_congr fun c _ => ?_
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
        have hleft : getSlotHash m base (c.take (base * slotBits m + slotBits m)) =
            getSlotHash m base c := by
          simp only [getSlotHash, getSlotChunk, List.drop_take, Nat.add_sub_cancel_left,
            List.take_take, Nat.min_self]
        constructor
        · intro hall
          refine ⟨by rw [hleft]; simpa using hall 0, fun j => ?_⟩
          have hj := hall j.succ
          have hoff : base * slotBits m + slotBits m + j.val * slotBits m =
              (base + j.succ.val) * slotBits m := by
            simp only [Fin.val_succ]; ring
          have hsc : base + 1 + j.val = base + j.succ.val := by simp [Fin.val_succ]; omega
          simpa only [getSlotHash, getSlotChunk, List.drop_drop, hoff, hsc] using hj
        · rintro ⟨h0, htl⟩ j
          refine Fin.cases ?_ (fun j' => ?_) j
          · rw [hleft] at h0; simpa using h0
          · have hj := htl j'
            have hoff : base * slotBits m + slotBits m + j'.val * slotBits m =
                (base + j'.succ.val) * slotBits m := by
              simp only [Fin.val_succ]; ring
            have hsc : base + 1 + j'.val = base + j'.succ.val := by simp [Fin.val_succ]; omega
            simpa only [getSlotHash, getSlotChunk, List.drop_drop, hoff, hsc] using hj
      rw [hcongr, acceptFrac_prod_indep
        (fun _ c₁ => !P (getSlotHash m base c₁))
        (fun _ c₂ => decide (∀ j : Fin t,
          P (((c₂.drop (j.val * slotBits m)).take (slotBits m)).take
            (slotScale m (base + 1 + j.val) * (m + 1))) = false))
        [] (base * slotBits m + slotBits m) (sampleCoins m - (base * slotBits m + slotBits m))]
      -- Left factor equals single-slot prob at `base`:
      have hL :
          acceptFrac (fun _ c₁ => !P (getSlotHash m base c₁)) [] (base * slotBits m + slotBits m) =
          acceptFrac (fun _ h => !P h) [] (slotScale m base * (m + 1)) := by
        have htk := acceptFrac_take_prefix (fun _ c₁ => !P (getSlotHash m base c₁)) []
          (r₁ := base * slotBits m + slotBits m) (r₂ := sampleCoins m) (by
            have h1 : (base + 1) * slotBits m ≤ sampleCoins m :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : base * slotBits m + slotBits m = (base + 1) * slotBits m := by ring
            omega)
        have hcon :
            acceptFrac (fun _ c => !P (getSlotHash m base (c.take (base * slotBits m + slotBits m))))
              [] (sampleCoins m) =
            acceptFrac (fun _ c => !P (getSlotHash m base c)) [] (sampleCoins m) :=
          acceptFrac_congr fun c _ => by
            simp only [getSlotHash, getSlotChunk, List.drop_take, Nat.add_sub_cancel_left,
              List.take_take, Nat.min_self]
        rw [← htk, hcon, acceptFrac_single_slot m base (by omega) (fun h => !P h)]
      -- Right factor equals `ih (base + 1)`:
      have hR :
          acceptFrac (fun _ c₂ => decide (∀ j : Fin t,
            P (((c₂.drop (j.val * slotBits m)).take (slotBits m)).take
              (slotScale m (base + 1 + j.val) * (m + 1))) = false))
            [] (sampleCoins m - (base * slotBits m + slotBits m)) =
          ∏ j : Fin t, acceptFrac (fun _ h => !P h) [] (slotScale m (base + 1 + j.val) * (m + 1)) := by
        rw [← ih (base + 1) (by omega)]
        rw [hsplit]
        have hconR :
            acceptFrac (fun _ c =>
              decide (∀ j : Fin t, P (getSlotHash m (base + 1 + j.val) c) = false))
              [] ((base * slotBits m + slotBits m) + (sampleCoins m - (base * slotBits m + slotBits m))) =
            acceptFrac (fun _ c =>
              true && decide (∀ j : Fin t,
                P ((((c.drop (base * slotBits m + slotBits m)).drop (j.val * slotBits m)).take
                  (slotBits m)).take (slotScale m (base + 1 + j.val) * (m + 1))) = false))
              [] ((base * slotBits m + slotBits m) + (sampleCoins m - (base * slotBits m + slotBits m))) :=
          acceptFrac_congr fun c _ => by
            rw [Bool.true_and, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
            refine forall_congr' fun j => ?_
            have hoff : (base * slotBits m + slotBits m) + j.val * slotBits m =
                (base + 1 + j.val) * slotBits m := by ring
            simp only [getSlotHash, getSlotChunk, List.drop_drop]
            rw [hoff]
        rw [hconR]
        have hprod := acceptFrac_prod_indep (fun _ _ => true)
          (fun _ c₂ => decide (∀ j : Fin t,
            P (((c₂.drop (j.val * slotBits m)).take (slotBits m)).take
              (slotScale m (base + 1 + j.val) * (m + 1))) = false))
          [] (base * slotBits m + slotBits m) (sampleCoins m - (base * slotBits m + slotBits m))
        rw [hprod, acceptFrac_independent_of_coin (R := fun _ _ => true) (b := true) (fun _ _ => rfl)]
        simp only [↓reduceIte, one_mul, Nat.add_sub_cancel_left]
      rw [hL, hR, Fin.prod_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have hidx : base + 1 + j.val = base + (j.val + 1) := by omega
      rw [hidx]

/-- Exact independence factorization of a prefix event on slots `0..slot-1` and an event on
`slot` itself. -/
private theorem acceptFrac_prefix_and_slot (m slot : Nat) (hslot : slot < sampleSlots m)
    (Pref : Word → Bool) (Curr : Word → Bool) :
    acceptFrac (fun _ c =>
      Pref (c.take (slot * slotBits m)) && Curr (getSlotHash m slot c)) [] (sampleCoins m) =
    acceptFrac (fun _ c₁ => Pref c₁) [] (slot * slotBits m) *
      acceptFrac (fun _ h => Curr h) [] (slotScale m slot * (m + 1)) := by
  have hk_le : slotScale m slot ≤ m + 2 := by unfold slotScale; omega
  have hbits_le : slotScale m slot * (m + 1) ≤ slotBits m :=
    Nat.mul_le_mul_right (m + 1) hk_le
  have hrem_ge : slotBits m ≤ sampleCoins m - slot * slotBits m := by
    have h1 : (slot + 1) * slotBits m ≤ sampleSlots m * slotBits m :=
      Nat.mul_le_mul_right _ hslot
    have hsc : sampleCoins m = sampleSlots m * slotBits m := rfl
    have h2 : slot * slotBits m + slotBits m = (slot + 1) * slotBits m := by ring
    omega
  have hsplit : sampleCoins m = slot * slotBits m + (sampleCoins m - slot * slotBits m) := by
    have h1 : slot * slotBits m ≤ sampleCoins m :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hslot)
    omega
  rw [hsplit]
  have hcongr :
      acceptFrac (fun _ c =>
        Pref (c.take (slot * slotBits m)) && Curr (getSlotHash m slot c))
        [] (slot * slotBits m + (sampleCoins m - slot * slotBits m)) =
      acceptFrac (fun _ c =>
        Pref (c.take (slot * slotBits m)) &&
        Curr (((c.drop (slot * slotBits m)).take (slotBits m)).take (slotScale m slot * (m + 1))))
        [] (slot * slotBits m + (sampleCoins m - slot * slotBits m)) :=
    acceptFrac_congr fun _ _ => rfl
  rw [hcongr, acceptFrac_prod_indep (fun _ c₁ => Pref c₁)
    (fun _ d => Curr ((d.take (slotBits m)).take (slotScale m slot * (m + 1))))
    [] (slot * slotBits m) (sampleCoins m - slot * slotBits m)]
  congr 1
  have htk :
      acceptFrac (fun _ d => Curr ((d.take (slotBits m)).take (slotScale m slot * (m + 1))))
        [] (sampleCoins m - slot * slotBits m) =
      acceptFrac (fun _ d => Curr (d.take (slotScale m slot * (m + 1))))
        [] (sampleCoins m - slot * slotBits m) :=
    acceptFrac_congr fun d _ => by rw [List.take_take, Nat.min_eq_left hbits_le]
  rw [htk]
  exact acceptFrac_take_prefix (fun _ h => Curr h) [] (by omega)

/-- If `(List.range n).find? p = some slot`, then `p i = false` for every `i < slot`. -/
private theorem find?_range_lt_false {n slot i : Nat} {p : Nat → Bool}
    (hf : (List.range n).find? p = some slot) (hi : i < slot) : p i = false := by
  have hmem := List.mem_of_find?_eq_some hf
  rw [List.mem_range] at hmem
  rcases List.find?_eq_some_iff_getElem.mp hf with ⟨_, k, hk_len, hk_eq, hk_prev⟩
  rw [List.getElem_range] at hk_eq
  subst hk_eq
  have hi_len : i < (List.range n).length := by rw [List.length_range]; omega
  have hprev := hk_prev i hi
  rw [List.getElem_range] at hprev
  simpa using hprev

/-- **Key Quasi-Uniform Sampling Lemma (General Predicate Form):** For any nonempty
`S ⊆ Fin (2 ^ m)` and any Boolean predicate `Q : Fin (2 ^ m) → Bool` whose restriction to `S`
is `1/8`-light (`8 * (S.filter fun y => Q y = true).card ≤ S.card`), the descending-`k` (`b = 12`)
sampler satisfies `Q (descendSample m S c) = true` with probability at most `1 / 2`. -/
theorem descendSample_pred_le_half (m : Nat) (S : Finset (Fin (2 ^ m)))
    (Q : Fin (2 ^ m) → Bool) (hne : S.Nonempty)
    (hlight : 8 * (S.filter fun y => Q y = true).card ≤ S.card) :
    acceptFrac (fun _ c => Q (descendSample m S c)) [] (sampleCoins m) ≤ (1 : ℚ) / 2 := by
  let B : Finset (Fin (2 ^ m)) := S.filter fun y => Q y = true
  have hBS : B ⊆ S := Finset.filter_subset _ _
  rcases exists_isolation_scale m S hne with ⟨kStar, hkStar_ge, hkStar_le, hlow, hhigh⟩
  -- Slot cutoff: all slots `< cut` have `slotScale m slot ≥ kStar`!
  let lvlStar : Nat := m + 2 - kStar
  let cut : Nat := 12 * (lvlStar + 1)
  have hcut_le : cut ≤ sampleSlots m := by
    simp only [cut, lvlStar, sampleSlots]; omega
  have hscale_ge : ∀ slot < cut, kStar ≤ slotScale m slot := by
    intro slot hlt
    have hdiv : slot / 12 ≤ lvlStar := by
      have : slot < 12 * (lvlStar + 1) := hlt
      omega
    simp only [slotScale, lvlStar] at hdiv ⊢
    omega
  have hscale_eq : ∀ j : Fin 12, slotScale m (12 * lvlStar + j.val) = kStar := by
    intro j
    have hdiv : (12 * lvlStar + j.val) / 12 = lvlStar := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    simp only [slotScale, hdiv, lvlStar]; omega
  -- Helper: `slot` is the first isolating slot iff slots `0..slot-1` all fail and `slot` isolates.
  let prefFail : Nat → Word → Bool := fun slot c₁ =>
    decide (∀ s : Fin slot,
      isolatesSome m (slotScale m s.val) S (getSlotHash m s.val c₁) = false)
  have hpref_take : ∀ (slot : Nat) (c : Word),
      prefFail slot (c.take (slot * slotBits m)) =
        decide (∀ s : Fin slot,
          isolatesSome m (slotScale m s.val) S (getSlotHash m s.val c) = false) := by
    intro slot c
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    refine forall_congr' fun s => ?_
    have hle : s.val * slotBits m + slotBits m ≤ slot * slotBits m := by
      calc
        s.val * slotBits m + slotBits m = (s.val + 1) * slotBits m := by ring
        _ ≤ slot * slotBits m := Nat.mul_le_mul_right _ s.isLt
    have hchk : getSlotChunk m s.val (c.take (slot * slotBits m)) = getSlotChunk m s.val c := by
      simp only [getSlotChunk, List.drop_take, List.take_take]
      have : min (slotBits m) (slot * slotBits m - s.val * slotBits m) = slotBits m := by omega
      rw [this]
    simp only [getSlotHash, hchk]
  -- Event `hitAt slot`: `firstIsolatingSlot m S c = some slot`.
  let hitAt : Fin cut → Word → Word → Bool := fun s _ c =>
    prefFail s.val (c.take (s.val * slotBits m)) &&
      isolatesSome m (slotScale m s.val) S (getSlotHash m s.val c)
  let hitInB : Fin cut → Word → Word → Bool := fun s _ c =>
    prefFail s.val (c.take (s.val * slotBits m)) &&
      isolatesIn m (slotScale m s.val) S B (getSlotHash m s.val c)
  -- Event `missAll`: all `12` slots at level `lvlStar` (`k = kStar`) fail to isolate!
  let missStar : Word → Word → Bool := fun _ c =>
    decide (∀ j : Fin 12,
      isolatesSome m (slotScale m (12 * lvlStar + j.val)) S
        (getSlotHash m (12 * lvlStar + j.val) c) = false)
  -- Cover `Q (descendSample m S c) = true` by `(⋃ s : Fin cut, hitInB s) ∪ missStar`!
  let ev : Option (Fin cut) → Word → Word → Bool
    | none => missStar
    | some s => hitInB s
  have hcover : ∀ c : Word, c.length = sampleCoins m →
      Q (descendSample m S c) = true →
      ∃ a : Option (Fin cut), ev a [] c = true := by
    intro c _ hQ
    cases hfind : firstIsolatingSlot m S c with
    | none =>
        refine ⟨none, ?_⟩
        simp only [ev, missStar, decide_eq_true_eq]
        intro j
        have hmem : 12 * lvlStar + j.val ∈ List.range (sampleSlots m) := by
          rw [List.mem_range]; have := j.isLt; omega
        have hno := List.find?_eq_none.mp hfind _ hmem
        cases hv : isolatesSome m (slotScale m (12 * lvlStar + j.val)) S
            (getSlotHash m (12 * lvlStar + j.val) c) <;> simp_all
    | some slot =>
        by_cases hlt : slot < cut
        · refine ⟨some ⟨slot, hlt⟩, ?_⟩
          have hiso := List.find?_some hfind
          have hprev : ∀ s : Fin slot,
              isolatesSome m (slotScale m s.val) S (getSlotHash m s.val c) = false :=
            fun s => find?_range_lt_false hfind s.isLt
          simp only [ev, hitInB, Bool.and_eq_true, hpref_take, decide_eq_true_eq]
          refine ⟨hprev, ?_⟩
          simp only [isolatesSome, isolatesIn, decide_eq_true_eq] at hiso ⊢
          rcases hiso with ⟨y, hyS, hyIso⟩
          have hyEq := descendSample_eq_isolated hfind hyIso
          refine ⟨y, Finset.mem_filter.mpr ⟨hyS, ?_⟩, hyIso⟩
          rw [← hyEq]; exact hQ
        · refine ⟨none, ?_⟩
          simp only [ev, missStar, decide_eq_true_eq]
          intro j
          have hj_lt : 12 * lvlStar + j.val < slot := by
            have := j.isLt; simp only [cut] at hlt; omega
          exact find?_range_lt_false hfind hj_lt
  have hunion := acceptFrac_union_bound ev
    (fun _ c => Q (descendSample m S c)) [] (sampleCoins m) hcover
  rw [Fintype.sum_option] at hunion
  have hslot_le : ∀ s : Fin cut,
      acceptFrac (hitInB s) [] (sampleCoins m) ≤
        ((1 : ℚ) / 4) * acceptFrac (hitAt s) [] (sampleCoins m) := by
    intro s
    have hs_lt : s.val < sampleSlots m := lt_of_lt_of_le s.isLt hcut_le
    rw [acceptFrac_prefix_and_slot m s.val hs_lt (prefFail s.val)
          (fun h => isolatesIn m (slotScale m s.val) S B h),
        acceptFrac_prefix_and_slot m s.val hs_lt (prefFail s.val)
          (fun h => isolatesSome m (slotScale m s.val) S h)]
    have hk_s : 2 * S.card ≤ 2 ^ slotScale m s.val :=
      le_trans hhigh (Nat.pow_le_pow_right (by omega) (hscale_ge s.val s.isLt))
    have hq := isolated_light_quarter_bound m (slotScale m s.val) S B hBS
      (Finset.Nonempty.card_pos hne) hk_s hlight
    have hpref0 : 0 ≤ acceptFrac (fun _ c₁ => prefFail s.val c₁) [] (s.val * slotBits m) :=
      acceptFrac_nonneg _ _ _
    nlinarith
  have hsum_hitAt_le_one : (∑ s : Fin cut, acceptFrac (hitAt s) [] (sampleCoins m)) ≤ 1 := by
    unfold acceptFrac
    rw [← Finset.sum_div, div_le_one (two_pow_rat_pos (sampleCoins m))]
    have hcard :
        (∑ s : Fin cut, acceptCount (hitAt s) [] (sampleCoins m)) ≤ 2 ^ sampleCoins m := by
      unfold acceptCount
      rw [← Finset.card_biUnion]
      · calc
          _ ≤ (Finset.univ : Finset (Fin (2 ^ sampleCoins m))).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = 2 ^ sampleCoins m := by simp
      · intro s₁ _ s₂ _ hne_s
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro i _ h1 h2
        simp only [hitAt, Bool.and_eq_true, hpref_take, decide_eq_true_eq] at h1 h2
        rcases lt_trichotomy s₁.val s₂.val with hlt | heq | hgt
        · have hf := h2.1 ⟨s₁.val, hlt⟩
          rw [h1.2] at hf; cases hf
        · exact hne_s (Fin.ext heq)
        · have hf := h1.1 ⟨s₂.val, hgt⟩
          rw [h2.2] at hf; cases hf
    exact_mod_cast hcard
  have hmiss_le : acceptFrac missStar [] (sampleCoins m) ≤ (1 : ℚ) / 4 := by
    have hprod :
        acceptFrac missStar [] (sampleCoins m) =
        ∏ j : Fin 12,
          acceptFrac (fun _ h => !isolatesSome m (slotScale m (12 * lvlStar + j.val)) S h)
            [] (slotScale m (12 * lvlStar + j.val) * (m + 1)) := by
      have hcon :
          acceptFrac missStar [] (sampleCoins m) =
          acceptFrac (fun _ c =>
            decide (∀ j : Fin 12,
              isolatesSome m kStar S (getSlotHash m (12 * lvlStar + j.val) c) = false))
            [] (sampleCoins m) :=
        acceptFrac_congr fun c _ => by
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          exact forall_congr' fun j => by rw [hscale_eq j]
      rw [hcon, acceptFrac_consec_slots_all_fail m (12 * lvlStar) (isolatesSome m kStar S) 12
        (by simp only [sampleSlots, lvlStar]; omega)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hscale_eq j]
    rw [hprod]
    have hterm : ∀ j : Fin 12,
        acceptFrac (fun _ h => !isolatesSome m (slotScale m (12 * lvlStar + j.val)) S h)
          [] (slotScale m (12 * lvlStar + j.val) * (m + 1)) ≤ (7 : ℚ) / 8 := by
      intro j
      rw [hscale_eq j, acceptFrac_not]
      have h18 := isolation_prob_ge_eighth m kStar S hkStar_ge hlow hhigh
      linarith
    have hprod_le :
        (∏ j : Fin 12,
          acceptFrac (fun _ h => !isolatesSome m (slotScale m (12 * lvlStar + j.val)) S h)
            [] (slotScale m (12 * lvlStar + j.val) * (m + 1))) ≤ ((7 : ℚ) / 8) ^ 12 := by
      have hgen : ∀ (s : Finset (Fin 12)),
          (∏ j ∈ s, acceptFrac (fun _ h => !isolatesSome m (slotScale m (12 * lvlStar + j.val)) S h)
            [] (slotScale m (12 * lvlStar + j.val) * (m + 1))) ≤ ((7 : ℚ) / 8) ^ s.card := by
        intro s
        refine Finset.induction_on s (by simp) fun a s ha ih => ?_
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact mul_le_mul (hterm a) ih (Finset.prod_nonneg fun j _ => acceptFrac_nonneg _ _ _)
          (by norm_num)
      simpa using hgen Finset.univ
    have hnum : ((7 : ℚ) / 8) ^ 12 ≤ (1 : ℚ) / 4 := by norm_num
    linarith
  have hsum_hitInB :
      (∑ s : Fin cut, acceptFrac (hitInB s) [] (sampleCoins m)) ≤ (1 : ℚ) / 4 := by
    calc
      _ ≤ ∑ s : Fin cut, ((1 : ℚ) / 4) * acceptFrac (hitAt s) [] (sampleCoins m) :=
        Finset.sum_le_sum fun s _ => hslot_le s
      _ = ((1 : ℚ) / 4) * ∑ s : Fin cut, acceptFrac (hitAt s) [] (sampleCoins m) := by
        rw [← Finset.mul_sum]
      _ ≤ ((1 : ℚ) / 4) * 1 := by nlinarith
      _ = (1 : ℚ) / 4 := by ring
  linarith

/-- Subset specialization of `descendSample_pred_le_half`. -/
theorem descendSample_light_le_half (m : Nat) (S B : Finset (Fin (2 ^ m)))
    (hne : S.Nonempty) (hBS : B ⊆ S) (hlight : 8 * B.card ≤ S.card) :
    acceptFrac (fun _ c => decide (descendSample m S c ∈ B)) [] (sampleCoins m) ≤ (1 : ℚ) / 2 := by
  have hfil : S.filter (fun y => decide (y ∈ B) = true) = B := by
    ext y
    simp only [Finset.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hy => ⟨hBS hy, hy⟩⟩
  exact descendSample_pred_le_half m S (fun y => decide (y ∈ B)) hne (by rw [hfil]; exact hlight)

/-- Number of independent descending-`k` samples drawn per round: `2 * m + 5`. -/
def samplesPerRound (m : Nat) : Nat := 2 * m + 5

/-- Total coin bits consumed by one round: `(2 * m + 5) * sampleCoins m`. -/
def roundCoins (m : Nat) : Nat := samplesPerRound m * sampleCoins m

/-- Extracts the `u`-th sample's coin chunk of length `sampleCoins m` from a round's coin string. -/
def getSampleCoins (m u : Nat) (rc : Word) : Word :=
  (rc.drop (u * sampleCoins m)).take (sampleCoins m)

/-- List of `2 * m + 5` samples drawn from `S` in one round. -/
def roundSamples (m : Nat) (S : Finset (Fin (2 ^ m))) (rc : Word) : List (Fin (2 ^ m)) :=
  (List.range (samplesPerRound m)).map fun u => descendSample m S (getSampleCoins m u rc)

/-- Exact product independence across `t` independent samples satisfying predicate `Q`. -/
private theorem acceptFrac_multi_sample_pred (m : Nat) (S : Finset (Fin (2 ^ m)))
    (Q : Fin (2 ^ m) → Bool) :
    ∀ t : Nat,
      acceptFrac (fun _ rc =>
        decide (∀ u : Fin t, Q (descendSample m S (getSampleCoins m u.val rc)) = true))
        [] (t * sampleCoins m) =
      (acceptFrac (fun _ c => Q (descendSample m S c)) [] (sampleCoins m)) ^ t
  | 0 => by
      rw [Nat.zero_mul, pow_zero]
      exact acceptFrac_independent_of_coin (b := true) (fun _ _ => by simp)
  | t + 1 => by
      have hmul : (t + 1) * sampleCoins m = sampleCoins m + t * sampleCoins m := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hmul, pow_succ']
      have hcongr :
          acceptFrac (fun _ rc =>
            decide (∀ u : Fin (t + 1), Q (descendSample m S (getSampleCoins m u.val rc)) = true))
            [] (sampleCoins m + t * sampleCoins m) =
          acceptFrac (fun _ rc =>
            Q (descendSample m S (rc.take (sampleCoins m))) &&
            decide (∀ u : Fin t,
              Q (descendSample m S (getSampleCoins m u.val (rc.drop (sampleCoins m)))) = true))
            [] (sampleCoins m + t * sampleCoins m) := by
        refine acceptFrac_congr fun rc _ => ?_
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Bool.and_eq_true]
        constructor
        · intro hall
          refine ⟨by simpa [getSampleCoins] using hall 0, fun u => ?_⟩
          have hu := hall u.succ
          have hoff : sampleCoins m + u.val * sampleCoins m = u.succ.val * sampleCoins m := by
            simp only [Fin.val_succ]; ring
          simpa [getSampleCoins, List.drop_drop, hoff] using hu
        · rintro ⟨h0, htl⟩ u
          refine Fin.cases ?_ (fun u' => ?_) u
          · simpa [getSampleCoins] using h0
          · have hu := htl u'
            have hoff : sampleCoins m + u'.val * sampleCoins m = u'.succ.val * sampleCoins m := by
              simp only [Fin.val_succ]; ring
            simpa [getSampleCoins, List.drop_drop, hoff] using hu
      rw [hcongr, acceptFrac_prod_indep
        (fun _ c => Q (descendSample m S c))
        (fun _ rest => decide (∀ u : Fin t, Q (descendSample m S (getSampleCoins m u.val rest)) = true))
        [] (sampleCoins m) (t * sampleCoins m),
        acceptFrac_multi_sample_pred m S Q t]

/-- Set of rows in `S` refuted by column `z` (`M y z = false`). -/
def refutedRows {m : Nat} (M : BoolMatrix (2 ^ m)) (S : Finset (Fin (2 ^ m)))
    (z : Fin (2 ^ m)) : Finset (Fin (2 ^ m)) :=
  S.filter fun y => M y z = false

/-- A column `z` is `1/8`-light for `S` if it refutes at most `S.card / 8` rows of `S`. -/
abbrev IsLightCol {m : Nat} (M : BoolMatrix (2 ^ m)) (S : Finset (Fin (2 ^ m)))
    (z : Fin (2 ^ m)) : Prop :=
  8 * (refutedRows M S z).card ≤ S.card

/-- **Multi-Sample Light-Column Union Bound:** For any nonempty `S ⊆ Fin (2 ^ m)`, the
probability over one round's `roundCoins m` bits that ANY `1/8`-light column `z` refutes all
`2 * m + 5` samples drawn from `S` is at most `(1 / 2) ^ (m + 5)`. -/
theorem multiSample_light_col_bound (m : Nat) (M : BoolMatrix (2 ^ m))
    (S : Finset (Fin (2 ^ m))) (hne : S.Nonempty) :
    acceptFrac (fun _ rc =>
      decide (∃ z : Fin (2 ^ m), IsLightCol M S z ∧
        ∀ y ∈ roundSamples m S rc, M y z = false)) [] (roundCoins m) ≤
      ((1 : ℚ) / 2) ^ (m + 5) := by
  let evZ : Fin (2 ^ m) → Word → Word → Bool := fun z _ rc =>
    decide (IsLightCol M S z ∧ ∀ y ∈ roundSamples m S rc, M y z = false)
  have hu := acceptFrac_union_bound evZ
    (fun _ rc => decide (∃ z : Fin (2 ^ m), IsLightCol M S z ∧
      ∀ y ∈ roundSamples m S rc, M y z = false)) [] (roundCoins m) fun rc _ h => by
    simpa [evZ, decide_eq_true_eq] using h
  have hsingle : ∀ z : Fin (2 ^ m),
      acceptFrac (evZ z) [] (roundCoins m) ≤ ((1 : ℚ) / 2) ^ (2 * m + 5) := by
    intro z
    by_cases hlight : IsLightCol M S z
    · have hfil : S.filter (fun y => (!M y z) = true) = refutedRows M S z := by
        ext y
        simp only [refutedRows, Finset.mem_filter, Bool.not_eq_true']
      have h1 : acceptFrac (fun _ c => !M (descendSample m S c) z) [] (sampleCoins m) ≤ (1 : ℚ) / 2 :=
        descendSample_pred_le_half m S (fun y => !M y z) hne (by rw [hfil]; exact hlight)
      have hmono :
          acceptFrac (evZ z) [] (roundCoins m) ≤
          acceptFrac (fun _ rc =>
            decide (∀ u : Fin (samplesPerRound m),
              (!M (descendSample m S (getSampleCoins m u.val rc)) z) = true))
            [] (samplesPerRound m * sampleCoins m) := by
        refine acceptFrac_mono fun rc _ h => ?_
        simp only [evZ, decide_eq_true_eq, Bool.not_eq_true'] at h ⊢
        intro u
        apply h.2
        simp only [roundSamples, List.mem_map, List.mem_range]
        exact ⟨u.val, u.isLt, rfl⟩
      rw [acceptFrac_multi_sample_pred m S (fun y => !M y z) (samplesPerRound m)] at hmono
      have hpow :
          (acceptFrac (fun _ c => !M (descendSample m S c) z) [] (sampleCoins m)) ^ samplesPerRound m ≤
            ((1 : ℚ) / 2) ^ (2 * m + 5) :=
        pow_le_pow_left₀ (acceptFrac_nonneg _ _ _) h1 (2 * m + 5)
      exact le_trans hmono hpow
    · have h0 : acceptFrac (evZ z) [] (roundCoins m) = 0 :=
        acceptFrac_independent_of_coin (b := false) fun rc _ => by simp [evZ, hlight]
      rw [h0]; positivity
  have hsum :
      (∑ z : Fin (2 ^ m), acceptFrac (evZ z) [] (roundCoins m)) ≤
        ((2 ^ m : Nat) : ℚ) * ((1 : ℚ) / 2) ^ (2 * m + 5) := by
    calc
      _ ≤ ∑ _z : Fin (2 ^ m), ((1 : ℚ) / 2) ^ (2 * m + 5) :=
        Finset.sum_le_sum fun z _ => hsingle z
      _ = ((2 ^ m : Nat) : ℚ) * ((1 : ℚ) / 2) ^ (2 * m + 5) := by simp
  have hpowEq : ((2 ^ m : Nat) : ℚ) * ((1 : ℚ) / 2) ^ (2 * m + 5) = ((1 : ℚ) / 2) ^ (m + 5) := by
    have hsplit : 2 * m + 5 = m + (m + 5) := by omega
    rw [hsplit, pow_add, ← mul_assoc]
    have hcancel : ((2 ^ m : Nat) : ℚ) * ((1 : ℚ) / 2) ^ m = 1 := by
      have hpos := ne_of_gt (two_pow_rat_pos m)
      have hinv : ((1 : ℚ) / 2) ^ m = 1 / ((2 ^ m : Nat) : ℚ) := by
        rw [one_div, inv_pow, one_div]; push_cast; rfl
      rw [hinv, mul_one_div, div_self hpos]
    rw [hcancel, one_mul]
  linarith

/-! ## Section 3: Iterative Counterexample-Learning Loop (`6m + 2` Rounds) -/

/-- Surviving rows beating every column in `Z`. -/
def Surv {m : Nat} (M : BoolMatrix (2 ^ m)) (Z : List (Fin (2 ^ m))) : Finset (Fin (2 ^ m)) :=
  Finset.univ.filter fun y => ∀ z ∈ Z, M y z = true

/-- If `M` has an all-`1` row `y*`, then `y* ∈ Surv M Z` for EVERY column list `Z`. -/
theorem surv_nonempty_of_allOneRow {m : Nat} {M : BoolMatrix (2 ^ m)}
    (h1 : HasAllOneRow M) (Z : List (Fin (2 ^ m))) : (Surv M Z).Nonempty := by
  rcases h1 with ⟨yStar, hyStar⟩
  exact ⟨yStar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z _ => hyStar z⟩⟩

/-- Zero-error NO certification: if `Surv M Z = ∅`, then `M` cannot have an all-`1` row (hence
under `Sym2GamePromise M`, `HasAllZeroCol M`). -/
theorem surv_empty_implies_allZeroCol {m : Nat} {M : BoolMatrix (2 ^ m)}
    (hprom : Sym2GamePromise M) {Z : List (Fin (2 ^ m))} (hempty : Surv M Z = ∅) :
    HasAllZeroCol M := by
  rcases hprom with h1 | h0
  · rcases surv_nonempty_of_allOneRow h1 Z with ⟨y, hy⟩
    rw [hempty] at hy; exact absurd hy (Finset.notMem_empty _)
  · exact h0

/-- Zero-error YES certification: if no column `z` refutes all rows in `U`, then `M` cannot have
an all-`0` column (hence under `Sym2GamePromise M`, `HasAllOneRow M`). -/
theorem no_refuter_implies_allOneRow {m : Nat} {M : BoolMatrix (2 ^ m)}
    (hprom : Sym2GamePromise M) {U : List (Fin (2 ^ m))}
    (hno : ¬∃ z : Fin (2 ^ m), ∀ y ∈ U, M y z = false) :
    HasAllOneRow M := by
  rcases hprom with h1 | h0
  · exact h1
  · exfalso
    rcases h0 with ⟨zStar, hzStar⟩
    exact hno ⟨zStar, fun y _ => hzStar y⟩

/-- Adding a non-light (`> 1/8`-heavy) column `z` to `Z` shrinks `|Surv M Z|` by at least `7/8`:
`8 * |Surv M (z :: Z)| ≤ 7 * |Surv M Z|`. -/
theorem surv_shrink_of_heavy_col {m : Nat} {M : BoolMatrix (2 ^ m)}
    {Z : List (Fin (2 ^ m))} {z : Fin (2 ^ m)}
    (hheavy : ¬IsLightCol M (Surv M Z) z) :
    8 * (Surv M (z :: Z)).card ≤ 7 * (Surv M Z).card := by
  unfold IsLightCol at hheavy
  have hgt : (Surv M Z).card < 8 * (refutedRows M (Surv M Z) z).card := Nat.lt_of_not_ge hheavy
  have hpart : (Surv M (z :: Z)).card + (refutedRows M (Surv M Z) z).card = (Surv M Z).card := by
    have hdisj : Disjoint (Surv M (z :: Z)) (refutedRows M (Surv M Z) z) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Surv, refutedRows, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_cons] at hy1 hy2
      have ht := hy1 z (Or.inl rfl)
      rw [ht] at hy2; cases hy2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext y
    simp only [Finset.mem_union, Surv, refutedRows, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_cons]
    constructor
    · rintro (h1 | ⟨h2, _⟩)
      · intro w hw; exact h1 w (Or.inr hw)
      · exact h2
    · intro hS
      cases hMz : M y z with
      | true =>
          left; intro w hw
          rcases hw with rfl | hw'
          · exact hMz
          · exact hS w hw'
      | false =>
          right; exact ⟨hS, rfl⟩
  omega

/-- Arithmetic termination bound: `(2 * 7^6)^m * 7 < 8^(6*m + 1)` for all `m : Nat`, so `6 * m + 1`
consecutive `7/8`-shrinking steps from `|S_0| ≤ 2^m` force `|S_{6m+1}| = 0`. -/
theorem halving_6m1_zero (m k : Nat) (h : 8 ^ (6 * m + 1) * k ≤ 7 ^ (6 * m + 1) * 2 ^ m) :
    k = 0 := by
  have hstrict : 7 ^ (6 * m + 1) * 2 ^ m < 8 ^ (6 * m + 1) := by
    have hbase : 7 ^ 6 * 2 ≤ 8 ^ 6 := by decide
    have hpow : (7 ^ 6 * 2) ^ m ≤ (8 ^ 6) ^ m := Nat.pow_le_pow_left hbase m
    have hlhs : 7 ^ (6 * m + 1) * 2 ^ m = 7 * (7 ^ 6 * 2) ^ m := by
      rw [Nat.pow_succ, Nat.mul_pow, ← Nat.pow_mul]; ring
    have hrhs : 8 ^ (6 * m + 1) = 8 * (8 ^ 6) ^ m := by
      rw [Nat.pow_succ, ← Nat.pow_mul]; ring
    have hpos : 0 < (8 ^ 6) ^ m := Nat.pow_pos (by decide)
    rw [hlhs, hrhs]
    omega
  by_contra hne
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hne
  have hge : 8 ^ (6 * m + 1) ≤ 8 ^ (6 * m + 1) * k := Nat.le_mul_of_pos_right _ hk1
  omega

/-- Arithmetic union-bound inequality: `6 * m + 1 ≤ 2 ^ (m + 4)` for all `m : Nat`. -/
theorem rounds_le_two_pow (m : Nat) : 6 * m + 1 ≤ 2 ^ (m + 4) := by
  induction m with
  | zero => decide
  | succ m ih =>
      have hpow : 2 ^ (m + 1 + 4) = 2 * 2 ^ (m + 4) := by
        rw [show m + 1 + 4 = (m + 4) + 1 by omega, Nat.pow_succ']
      have h16 : 2 ^ 4 ≤ 2 ^ (m + 4) :=
        Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ m + 4)
      have h24 : 2 ^ 4 = 16 := rfl
      rw [hpow]
      omega

/-- Deterministic `true`-first bit-by-bit refuter extraction matching `NP` prefix search. -/
def lexFirstRefuter (m : Nat) (M : BoolMatrix (2 ^ m)) (U : List (Fin (2 ^ m))) : Fin (2 ^ m) :=
  let w := extractBits
    (fun pref => decide (∃ z : Fin (2 ^ m), (wordOfFin m z).take pref.length = pref ∧
      ∀ y ∈ U, M y z = false)) m []
  finOfWord m w (by rw [extractBits_length]; simp)

/-- Whenever any column refutes all rows in `U`, `lexFirstRefuter m M U` genuinely refutes all
rows in `U`. -/
theorem lexFirstRefuter_spec {m : Nat} {M : BoolMatrix (2 ^ m)} {U : List (Fin (2 ^ m))}
    (hex : ∃ z : Fin (2 ^ m), ∀ y ∈ U, M y z = false) :
    ∀ y ∈ U, M y (lexFirstRefuter m M U) = false := by
  let P : Word → Bool := fun w =>
    decide (∃ z : Fin (2 ^ m), wordOfFin m z = w ∧ ∀ y ∈ U, M y z = false)
  have hExt : ∀ pref : Word, pref.length ≤ m →
      (decide (∃ z : Fin (2 ^ m), (wordOfFin m z).take pref.length = pref ∧
        ∀ y ∈ U, M y z = false) = true ↔
        ∃ w : Word, w.length = m ∧ w.take pref.length = pref ∧ P w = true) := by
    intro pref _
    simp only [decide_eq_true_eq, P]
    constructor
    · rintro ⟨z, htk, hz⟩
      exact ⟨wordOfFin m z, wordOfFin_length m z, htk, z, rfl, hz⟩
    · rintro ⟨w, _, htk, z, rfl, hz⟩
      exact ⟨z, htk, hz⟩
  have hexW : ∃ w : Word, w.length = m ∧ P w = true := by
    rcases hex with ⟨z, hz⟩
    refine ⟨wordOfFin m z, wordOfFin_length m z, ?_⟩
    simp only [P, decide_eq_true_eq]
    exact ⟨z, rfl, hz⟩
  have hPw := extractBits_spec hExt hexW
  simp only [P, decide_eq_true_eq] at hPw
  rcases hPw with ⟨z, hzEq, hz⟩
  have hfin : lexFirstRefuter m M U = z := by
    apply wordOfFin_inj m
    simp only [lexFirstRefuter, wordOfFin_finOfWord, hzEq]
  rw [hfin]
  exact hz

/-- Total number of rounds executed by Cai's iterative learner: `6 * m + 2`
(`6 * m + 1` halving rounds plus `1` final emptiness-check round). -/
def totalRounds (m : Nat) : Nat := 6 * m + 2

/-- Total coin bits consumed by Cai's learner: `(6 * m + 2) * roundCoins m`. -/
def caiCoins (m : Nat) : Nat := totalRounds m * roundCoins m

/-- Extracts the `s`-th round's coin block of length `roundCoins m`. -/
def getRoundCoins (m s : Nat) (coins : Word) : Word :=
  (coins.drop (s * roundCoins m)).take (roundCoins m)

/-- State evolved by Cai's iterative game learner after `s` rounds: `(Z_s, out_s)` where
`Z_s` is the learned refuting-column list and `out_s : Option Bool` records the first zero-error
certificate obtained (if any). -/
def caiLearnStep (m : Nat) (M : BoolMatrix (2 ^ m)) (coins : Word) :
    Nat → List (Fin (2 ^ m)) × Option Bool
  | 0 => ([], none)
  | s + 1 =>
      let (Z, out) := caiLearnStep m M coins s
      let rc := getRoundCoins m s coins
      let S := Surv M Z
      let U := roundSamples m S rc
      let zNext := lexFirstRefuter m M U
      let roundOut : Option Bool :=
        if S = ∅ then some false
        else if ¬∃ z : Fin (2 ^ m), ∀ y ∈ U, M y z = false then some true
        else none
      let out' := match out with | some b => some b | none => roundOut
      (zNext :: Z, out')

/-- Output of Cai's `6 * m + 2`-round iterative game learner on `2^m × 2^m` matrix `M`. -/
def caiLearnGame (m : Nat) (M : BoolMatrix (2 ^ m)) (coins : Word) : Option Bool :=
  (caiLearnStep m M coins (totalRounds m)).2

/-- `caiLearnStep` after `s` rounds depends ONLY on the prefix `coins.take (s * roundCoins m)`. -/
theorem caiLearnStep_take_prefix (m : Nat) (M : BoolMatrix (2 ^ m)) :
    ∀ (s : Nat) (coins : Word),
      caiLearnStep m M (coins.take (s * roundCoins m)) s = caiLearnStep m M coins s
  | 0, _ => rfl
  | s + 1, coins => by
      have hle : s * roundCoins m ≤ (s + 1) * roundCoins m :=
        Nat.mul_le_mul_right _ (Nat.le_succ s)
      have htk_prev : (coins.take ((s + 1) * roundCoins m)).take (s * roundCoins m) =
          coins.take (s * roundCoins m) := by
        rw [List.take_take, Nat.min_eq_left hle]
      have hrc : getRoundCoins m s (coins.take ((s + 1) * roundCoins m)) =
          getRoundCoins m s coins := by
        have hmul : (s + 1) * roundCoins m = s * roundCoins m + roundCoins m := by ring
        simp only [getRoundCoins, hmul, List.drop_take, Nat.add_sub_cancel_left,
          List.take_take, Nat.min_self]
      have ih_eq : caiLearnStep m M (coins.take ((s + 1) * roundCoins m)) s =
          caiLearnStep m M coins s := by
        rw [← caiLearnStep_take_prefix m M s (coins.take ((s + 1) * roundCoins m)), htk_prev,
          caiLearnStep_take_prefix m M s coins]
      rw [caiLearnStep, caiLearnStep, ih_eq, hrc]

/-- **Unconditional Zero-Error Soundness (`caiLearnGame_never_lies`):** Under `Sym2GamePromise M`,
whenever `caiLearnGame m M coins = some b`, `b = true` iff `M` has an all-`1` row and `b = false`
iff `M` has an all-`0` column. -/
theorem caiLearnGame_never_lies {m : Nat} {M : BoolMatrix (2 ^ m)}
    (hprom : Sym2GamePromise M) (coins : Word) {b : Bool}
    (h : caiLearnGame m M coins = some b) :
    (b = true ↔ HasAllOneRow M) ∧ (b = false ↔ HasAllZeroCol M) := by
  have hstep : ∀ s : Nat, ∀ b' : Bool,
      (caiLearnStep m M coins s).2 = some b' →
      (b' = true → HasAllOneRow M) ∧ (b' = false → HasAllZeroCol M) := by
    intro s
    induction s with
    | zero => intro b' hb; simp [caiLearnStep] at hb
    | succ s ih =>
        intro b' hb
        simp only [caiLearnStep] at hb
        cases hout : (caiLearnStep m M coins s).2 with
        | some b0 =>
            simp only [hout] at hb
            cases hb
            exact ih b' hout
        | none =>
            simp only [hout] at hb
            by_cases hempty : Surv M (caiLearnStep m M coins s).1 = ∅
            · simp only [hempty, ↓reduceIte] at hb
              cases hb
              exact ⟨(fun ht => by cases ht), fun _ => surv_empty_implies_allZeroCol hprom hempty⟩
            · simp only [hempty, ↓reduceIte] at hb
              by_cases hno : ¬∃ z : Fin (2 ^ m),
                  ∀ y ∈ roundSamples m (Surv M (caiLearnStep m M coins s).1)
                    (getRoundCoins m s coins), M y z = false
              · simp only [hno] at hb
                cases hb
                exact ⟨fun _ => no_refuter_implies_allOneRow hprom hno, (fun hf => by cases hf)⟩
              · simp only [hno] at hb
                cases hb
  have hres := hstep (totalRounds m) b h
  constructor
  · refine ⟨hres.1, fun h1 => ?_⟩
    cases b with
    | true => rfl
    | false => exact absurd ⟨h1, hres.2 rfl⟩ (not_allOneRow_and_allZeroCol M)
  · refine ⟨hres.2, fun h0 => ?_⟩
    cases b with
    | false => rfl
    | true => exact absurd ⟨hres.1 rfl, h0⟩ (not_allOneRow_and_allZeroCol M)

/-- **Bounded Abstention Theorem (`caiLearnGame_none_prob_le_half`):** For EVERY `2^m × 2^m`
Boolean game matrix `M` (even unconditionally, without needing `Sym2GamePromise M`!), the
`6 * m + 2`-round iterative learner outputs `none` with probability at most `1 / 2`. -/
theorem caiLearnGame_none_prob_le_half (m : Nat) (M : BoolMatrix (2 ^ m)) :
    acceptFrac (fun _ coins => (caiLearnGame m M coins).isNone) [] (caiCoins m) ≤ (1 : ℚ) / 2 := by
  let roundBad : Fin (6 * m + 1) → Word → Word → Bool := fun s _ coins =>
    let S := Surv M (caiLearnStep m M coins s.val).1
    let rc := getRoundCoins m s.val coins
    decide (S.Nonempty ∧ ∃ z : Fin (2 ^ m), IsLightCol M S z ∧
      ∀ y ∈ roundSamples m S rc, M y z = false)
  -- Cover `caiLearnGame m M coins = none` by `⋃ s : Fin (6*m + 1), roundBad s`!
  have hcover : ∀ coins : Word, coins.length = caiCoins m →
      (caiLearnGame m M coins).isNone = true →
      ∃ s : Fin (6 * m + 1), roundBad s [] coins = true := by
    intro coins _ hnone
    by_contra hnoneBad
    push Not at hnoneBad
    -- Every round `s < totalRounds m` must have `(caiLearnStep m M coins s).2 = none` and `roundOut = none`.
    have hstep_none : ∀ s ≤ totalRounds m, (caiLearnStep m M coins s).2 = none := by
      intro s hs
      have hmono : ∀ t : Nat, (caiLearnStep m M coins t).2 ≠ none →
          (caiLearnStep m M coins (t + 1)).2 ≠ none := by
        intro t ht
        simp only [caiLearnStep]
        cases h : (caiLearnStep m M coins t).2 with
        | none => exact absurd h ht
        | some b => simp
      by_contra hne
      have hlift : ∀ d : Nat, (caiLearnStep m M coins (s + d)).2 ≠ none := by
        intro d
        induction d with
        | zero => simpa using hne
        | succ d ih =>
            rw [show s + (d + 1) = (s + d) + 1 by omega]
            exact hmono (s + d) ih
      have htot := hlift (totalRounds m - s)
      rw [show s + (totalRounds m - s) = totalRounds m by omega] at htot
      have hfin : (caiLearnStep m M coins (totalRounds m)).2 = none := by
        simpa [caiLearnGame, Option.isNone_iff_eq_none] using hnone
      exact htot hfin
    -- Inductively prove `8 ^ t * |Surv M Z_t| ≤ 7 ^ t * 2 ^ m` for all `t ≤ 6 * m + 1`!
    have hshrink : ∀ t : Nat, t ≤ 6 * m + 1 →
        8 ^ t * (Surv M (caiLearnStep m M coins t).1).card ≤ 7 ^ t * 2 ^ m := by
      intro t
      induction t with
      | zero =>
          intro _
          simp only [pow_zero, one_mul, caiLearnStep]
          calc
            (Surv M []).card ≤ (Finset.univ : Finset (Fin (2 ^ m))).card :=
              Finset.card_le_card (Finset.subset_univ _)
            _ = 2 ^ m := by simp
      | succ t ih =>
          intro ht
          have hprev := ih (by omega)
          have hst_t : (caiLearnStep m M coins t).2 = none := hstep_none t (by unfold totalRounds; omega)
          have hst_t1 : (caiLearnStep m M coins (t + 1)).2 = none :=
            hstep_none (t + 1) (by unfold totalRounds; omega)
          simp only [caiLearnStep, hst_t] at hst_t1
          have hneS : (Surv M (caiLearnStep m M coins t).1).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            simp only [hempty, ↓reduceIte] at hst_t1
            cases hst_t1
          have hnotEmpty : Surv M (caiLearnStep m M coins t).1 ≠ ∅ :=
            Finset.nonempty_iff_ne_empty.mp hneS
          simp only [hnotEmpty, ↓reduceIte] at hst_t1
          have hexRef : ∃ z : Fin (2 ^ m),
              ∀ y ∈ roundSamples m (Surv M (caiLearnStep m M coins t).1)
                (getRoundCoins m t coins), M y z = false := by
            by_contra hnoRef
            simp only [hnoRef] at hst_t1
            cases hst_t1
          let U := roundSamples m (Surv M (caiLearnStep m M coins t).1) (getRoundCoins m t coins)
          let zNext := lexFirstRefuter m M U
          have hzRef : ∀ y ∈ U, M y zNext = false := lexFirstRefuter_spec hexRef
          have hnotLight : ¬IsLightCol M (Surv M (caiLearnStep m M coins t).1) zNext := by
            intro hlight
            have hb := hnoneBad ⟨t, by omega⟩
            have hbt : roundBad ⟨t, by omega⟩ [] coins = true := by
              dsimp only [roundBad]
              rw [decide_eq_true_eq]
              exact ⟨hneS, zNext, hlight, hzRef⟩
            exact hb hbt
          have h1step := surv_shrink_of_heavy_col hnotLight
          have hZ_eq : (caiLearnStep m M coins (t + 1)).1 =
              zNext :: (caiLearnStep m M coins t).1 := rfl
          rw [hZ_eq, Nat.pow_succ, Nat.pow_succ]
          calc
            8 ^ t * 8 * (Surv M (zNext :: (caiLearnStep m M coins t).1)).card
                = 8 ^ t * (8 * (Surv M (zNext :: (caiLearnStep m M coins t).1)).card) := by ring
            _ ≤ 8 ^ t * (7 * (Surv M (caiLearnStep m M coins t).1).card) :=
                Nat.mul_le_mul_left _ h1step
            _ = 7 * (8 ^ t * (Surv M (caiLearnStep m M coins t).1).card) := by ring
            _ ≤ 7 * (7 ^ t * 2 ^ m) := Nat.mul_le_mul_left 7 hprev
            _ = 7 ^ t * 7 * 2 ^ m := by ring
    -- At `t = 6 * m + 1`, `|Surv M Z_{6m+1}| = 0`, contradicting `out_{6m+2} = none`!
    have hzero : (Surv M (caiLearnStep m M coins (6 * m + 1)).1).card = 0 :=
      halving_6m1_zero m _ (hshrink (6 * m + 1) le_rfl)
    have hempty : Surv M (caiLearnStep m M coins (6 * m + 1)).1 = ∅ :=
      Finset.card_eq_zero.mp hzero
    have hst1 : (caiLearnStep m M coins (6 * m + 1)).2 = none :=
      hstep_none (6 * m + 1) (by unfold totalRounds; omega)
    have hst2 : (caiLearnStep m M coins (totalRounds m)).2 = none :=
      hstep_none (totalRounds m) le_rfl
    have htot_eq : totalRounds m = (6 * m + 1) + 1 := rfl
    rw [htot_eq, caiLearnStep] at hst2
    dsimp only at hst2
    rw [hst1, hempty] at hst2
    simp at hst2
  have hunion := acceptFrac_union_bound roundBad
    (fun _ coins => (caiLearnGame m M coins).isNone) [] (caiCoins m) hcover
  -- Bound each `Pr[roundBad s] ≤ (1 / 2) ^ (m + 5)` via Fubini over rounds `0..s-1` and round `s`!
  have hround_le : ∀ s : Fin (6 * m + 1),
      acceptFrac (roundBad s) [] (caiCoins m) ≤ ((1 : ℚ) / 2) ^ (m + 5) := by
    intro s
    -- First project `caiCoins m` to `(s + 1) * roundCoins m` bits (rounds `0..s`).
    have hle_tot : (s.val + 1) * roundCoins m ≤ caiCoins m := by
      unfold caiCoins totalRounds
      exact Nat.mul_le_mul_right _ (by omega)
    have hmul_s : (s.val + 1) * roundCoins m = s.val * roundCoins m + roundCoins m := by ring
    have htk :
        acceptFrac (roundBad s) [] (caiCoins m) =
        acceptFrac (fun _ pref =>
          let c0 := pref.take (s.val * roundCoins m)
          let rc := pref.drop (s.val * roundCoins m)
          let S := Surv M (caiLearnStep m M c0 s.val).1
          decide (S.Nonempty ∧ ∃ z : Fin (2 ^ m), IsLightCol M S z ∧
            ∀ y ∈ roundSamples m S rc, M y z = false))
          [] (s.val * roundCoins m + roundCoins m) := by
      rw [← hmul_s, ← acceptFrac_take_prefix _ [] hle_tot]
      refine acceptFrac_congr fun coins _ => ?_
      have htk0 : (coins.take ((s.val + 1) * roundCoins m)).take (s.val * roundCoins m) =
          coins.take (s.val * roundCoins m) := by
        rw [List.take_take, Nat.min_eq_left (Nat.mul_le_mul_right _ (Nat.le_succ _))]
      have hrc0 : (coins.take ((s.val + 1) * roundCoins m)).drop (s.val * roundCoins m) =
          getRoundCoins m s.val coins := by
        simp only [getRoundCoins, hmul_s, List.drop_take, Nat.add_sub_cancel_left]
      simp only [roundBad, htk0, hrc0, caiLearnStep_take_prefix]
    rw [htk, acceptFrac_fubini
      (fun _ c0 rc =>
        let S := Surv M (caiLearnStep m M c0 s.val).1
        decide (S.Nonempty ∧ ∃ z : Fin (2 ^ m), IsLightCol M S z ∧
          ∀ y ∈ roundSamples m S rc, M y z = false))
      [] (s.val * roundCoins m) (roundCoins m)]
    have hinner : ∀ i₁ : Fin (2 ^ (s.val * roundCoins m)),
        acceptFrac (fun _ rc =>
          let S := Surv M (caiLearnStep m M (wordOfFin (s.val * roundCoins m) i₁) s.val).1
          decide (S.Nonempty ∧ ∃ z : Fin (2 ^ m), IsLightCol M S z ∧
            ∀ y ∈ roundSamples m S rc, M y z = false)) [] (roundCoins m) ≤
          ((1 : ℚ) / 2) ^ (m + 5) := by
      intro i₁
      set S := Surv M (caiLearnStep m M (wordOfFin (s.val * roundCoins m) i₁) s.val).1
      by_cases hneS : S.Nonempty
      · have hcon :
            acceptFrac (fun _ rc =>
              decide (S.Nonempty ∧ ∃ z : Fin (2 ^ m), IsLightCol M S z ∧
                ∀ y ∈ roundSamples m S rc, M y z = false)) [] (roundCoins m) =
            acceptFrac (fun _ rc =>
              decide (∃ z : Fin (2 ^ m), IsLightCol M S z ∧
                ∀ y ∈ roundSamples m S rc, M y z = false)) [] (roundCoins m) :=
          acceptFrac_congr fun rc _ => by simp [hneS]
        rw [hcon]
        exact multiSample_light_col_bound m M S hneS
      · have h0 :
            acceptFrac (fun _ rc =>
              decide (S.Nonempty ∧ ∃ z : Fin (2 ^ m), IsLightCol M S z ∧
                ∀ y ∈ roundSamples m S rc, M y z = false)) [] (roundCoins m) = 0 :=
          acceptFrac_independent_of_coin (b := false) fun rc _ => by simp [hneS]
        rw [h0]; positivity
    have havg :
        (∑ i₁ : Fin (2 ^ (s.val * roundCoins m)),
          acceptFrac (fun _ rc =>
            let S := Surv M (caiLearnStep m M (wordOfFin (s.val * roundCoins m) i₁) s.val).1
            decide (S.Nonempty ∧ ∃ z : Fin (2 ^ m), IsLightCol M S z ∧
              ∀ y ∈ roundSamples m S rc, M y z = false)) [] (roundCoins m)) /
          ((2 ^ (s.val * roundCoins m) : Nat) : ℚ) ≤
        ((1 : ℚ) / 2) ^ (m + 5) := by
      have hpos := two_pow_rat_pos (s.val * roundCoins m)
      rw [div_le_iff₀ hpos]
      calc
        _ ≤ ∑ _i₁ : Fin (2 ^ (s.val * roundCoins m)), ((1 : ℚ) / 2) ^ (m + 5) :=
          Finset.sum_le_sum fun i₁ _ => hinner i₁
        _ = ((2 ^ (s.val * roundCoins m) : Nat) : ℚ) * ((1 : ℚ) / 2) ^ (m + 5) := by simp
        _ = ((1 : ℚ) / 2) ^ (m + 5) * ((2 ^ (s.val * roundCoins m) : Nat) : ℚ) := by ring
    exact havg
  -- Combine all `6 * m + 1` rounds: `(6 * m + 1) * (1 / 2) ^ (m + 5) ≤ 1 / 2`!
  have htot_sum :
      (∑ s : Fin (6 * m + 1), acceptFrac (roundBad s) [] (caiCoins m)) ≤ (1 : ℚ) / 2 := by
    calc
      _ ≤ ∑ _s : Fin (6 * m + 1), ((1 : ℚ) / 2) ^ (m + 5) :=
        Finset.sum_le_sum fun s _ => hround_le s
      _ = ((6 * m + 1 : Nat) : ℚ) * ((1 : ℚ) / 2) ^ (m + 5) := by simp
      _ ≤ ((2 ^ (m + 4) : Nat) : ℚ) * ((1 : ℚ) / 2) ^ (m + 5) := by
        have hle : ((6 * m + 1 : Nat) : ℚ) ≤ ((2 ^ (m + 4) : Nat) : ℚ) := by
          exact_mod_cast rounds_le_two_pow m
        exact mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (1 : ℚ) / 2 := by
        have hpow : ((1 : ℚ) / 2) ^ (m + 5) = ((1 : ℚ) / 2) ^ (m + 4) * ((1 : ℚ) / 2) := by
          rw [show m + 5 = (m + 4) + 1 by omega, pow_succ]
        have hinv : ((1 : ℚ) / 2) ^ (m + 4) = 1 / ((2 ^ (m + 4) : Nat) : ℚ) := by
          rw [one_div, inv_pow, one_div]; push_cast; rfl
        have hpos := ne_of_gt (two_pow_rat_pos (m + 4))
        rw [hpow, hinv]
        field_simp [hpos]
  linarith

/-! ## Section 4: Concrete `CorePolyTimeFn` `NP`-Oracle Compilation and Simulation -/

/-- Exact universal characterization of `affineHashIsZero m k h y` as checking every row `r < k`. -/
theorem affineHashIsZero_iff_forall (m : Nat) :
    ∀ (k : Nat) (h y : Word),
      affineHashIsZero m k h y =
        decide (∀ r : Fin k, (!affineRow ((h.drop (r.val * (m + 1))).take (m + 1)) y) = true)
  | 0, _, _ => by simp [affineHashIsZero]
  | k + 1, h, y => by
      rw [affineHashIsZero, affineHashIsZero_iff_forall m k, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h0, htl⟩ r
        refine Fin.cases ?_ (fun r' => ?_) r
        · simpa using h0
        · have hr := htl r'
          have hoff : m + 1 + r'.val * (m + 1) = r'.succ.val * (m + 1) := by
            simp only [Fin.val_succ]; ring
          simpa [List.drop_drop, hoff] using hr
      · intro hall
        refine ⟨by simpa using hall 0, fun r' => ?_⟩
        have hr := hall r'.succ
        have hoff : m + 1 + r'.val * (m + 1) = r'.succ.val * (m + 1) := by
          simp only [Fin.val_succ]; ring
        simpa [List.drop_drop, hoff] using hr

private def dotLoopStep (st : Word) : Word :=
  let a := fstWord st
  let rest := sndWord st
  let y := fstWord rest
  let acc := sndWord rest
  if a.isEmpty || y.isEmpty then st
  else pairWord a.tail (pairWord y.tail [xor (a.headD false && y.headD false) (acc.headD false)])

private theorem repeat_dotLoopStep :
    ∀ (n : Nat) (a y : Word) (acc : Bool),
      a.length = n →
      (sndWord (sndWord (Nat.repeat dotLoopStep n (pairWord a (pairWord y [acc]))))).headD false =
        xor (dotWord a y) acc
  | 0, [], _, acc, _ => by simp [dotWord, Nat.repeat, sndWord_pairWord]
  | 0, _ :: _, _, _, h => by simp at h
  | _ + 1, [], _, _, h => by simp at h
  | n + 1, a :: as, [], acc, h => by
      have hstep : dotLoopStep (pairWord (a :: as) (pairWord [] [acc])) =
          pairWord (a :: as) (pairWord [] [acc]) := by
        simp [dotLoopStep, fstWord_pairWord, sndWord_pairWord]
      have hfix : ∀ k : Nat, Nat.repeat dotLoopStep k (pairWord (a :: as) (pairWord [] [acc])) =
          pairWord (a :: as) (pairWord [] [acc]) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
            have hrep : Nat.repeat dotLoopStep (k + 1) (pairWord (a :: as) (pairWord [] [acc])) =
                Nat.repeat dotLoopStep k (dotLoopStep (pairWord (a :: as) (pairWord [] [acc]))) := by
              clear ih; induction k with
              | zero => rfl
              | succ j ihj => exact congrArg dotLoopStep ihj
            rw [hrep, hstep, ih]
      rw [hfix, sndWord_pairWord, sndWord_pairWord]
      simp [dotWord]
  | n + 1, a :: as, y :: ys, acc, h => by
      have hrep : Nat.repeat dotLoopStep (n + 1) (pairWord (a :: as) (pairWord (y :: ys) [acc])) =
          Nat.repeat dotLoopStep n (dotLoopStep (pairWord (a :: as) (pairWord (y :: ys) [acc]))) := by
        clear h; induction n with
        | zero => rfl
        | succ j ihj => exact congrArg dotLoopStep ihj
      have hstep : dotLoopStep (pairWord (a :: as) (pairWord (y :: ys) [acc])) =
          pairWord as (pairWord ys [xor (a && y) acc]) := by
        simp [dotLoopStep, fstWord_pairWord, sndWord_pairWord]
      rw [hrep, hstep, repeat_dotLoopStep n as ys (xor (a && y) acc) (Nat.succ.inj h)]
      simp only [dotWord]
      cases (a && y) <;> cases dotWord as ys <;> cases acc <;> rfl

/-- `GF(2)` inner product `dotWord` is computable in `CorePolyTimeFn`. -/
theorem core_dotWord {aFn yFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hy : CorePolyTimeFn yFn) :
    CorePolyTimeFn (fun u => [dotWord (aFn u) (yFn u)]) := by
  rcases ha with ⟨wa⟩
  rcases hy with ⟨wy⟩
  have hst := core_fst_of core_snd
  have ha' := core_fst_of hst
  have hrest := core_snd_of hst
  have hy' := core_fst_of hrest
  have hacc := core_snd_of hrest
  have hdone := core_orBool (core_isNil_of ha') (core_isNil_of hy')
  have hbit := core_xorBool (core_andBool (core_headDefFalse ha') (core_headDefFalse hy'))
    (core_headDefFalse hacc)
  have hstep : CorePolyTimeFn (fun p => dotLoopStep (fstWord (sndWord p))) :=
    (core_iteBool hdone hst (core_pair (core_tailW_of ha') (core_pair (core_tailW_of hy') hbit))).of_eq
      fun p => by
        simp [dotLoopStep]
  let D := max wa.deg wy.deg
  let C := 2 * wa.coeff + 2 * wy.coeff + 3
  have hloop := @core_loopN_bounded aFn (fun u => pairWord (aFn u) (pairWord (yFn u) [false]))
    (fun st _ => dotLoopStep st)
    ⟨wa⟩ (core_pair ⟨wa⟩ (core_pair ⟨wy⟩ (core_const [false]))) hstep
    (fun u st => ∃ a y acc, st = pairWord a (pairWord y [acc]) ∧
      a.length ≤ (aFn u).length ∧ y.length ≤ (yFn u).length)
    C D
    (fun u => ⟨aFn u, yFn u, false, rfl, le_rfl, le_rfl⟩)
    (fun u st ⟨a, y, acc, hst_eq, ha_le, hy_le⟩ => by
      subst hst_eq
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos (Nat.succ_pos u.length)
      have hpa : (u.length + 1) ^ wa.deg ≤ (u.length + 1) ^ D :=
        Nat.pow_le_pow_right (Nat.succ_pos u.length) (le_max_left _ _)
      have hpy : (u.length + 1) ^ wy.deg ≤ (u.length + 1) ^ D :=
        Nat.pow_le_pow_right (Nat.succ_pos u.length) (le_max_right _ _)
      have ha_bd : a.length ≤ wa.coeff * (u.length + 1) ^ D :=
        le_trans ha_le (le_trans (wa.len_le u) (Nat.mul_le_mul_left _ hpa))
      have hy_bd : y.length ≤ wy.coeff * (u.length + 1) ^ D :=
        le_trans hy_le (le_trans (wy.len_le u) (Nat.mul_le_mul_left _ hpy))
      have hbd : (pairWord a (pairWord y [acc])).length ≤ C * (u.length + 1) ^ D := by
        rw [pairWord_length, pairWord_length, List.length_singleton]
        have hsum : 2 * a.length + (2 * y.length + 1 + 1) + 1 ≤
            2 * (wa.coeff * (u.length + 1) ^ D) + 2 * (wy.coeff * (u.length + 1) ^ D) +
            3 * (u.length + 1) ^ D := by omega
        calc
          _ ≤ 2 * (wa.coeff * (u.length + 1) ^ D) + 2 * (wy.coeff * (u.length + 1) ^ D) +
              3 * (u.length + 1) ^ D := hsum
          _ = C * (u.length + 1) ^ D := by dsimp [C]; ring
      refine ⟨hbd, ?_⟩
      cases a with
      | nil => exact ⟨[], y, acc, by simp [dotLoopStep, fstWord_pairWord], ha_le, hy_le⟩
      | cons b bs =>
          cases y with
          | nil => exact ⟨b :: bs, [], acc,
              by simp [dotLoopStep, fstWord_pairWord, sndWord_pairWord], ha_le, hy_le⟩
          | cons c cs =>
              refine ⟨bs, cs, xor (b && c) acc,
                by simp [dotLoopStep, fstWord_pairWord, sndWord_pairWord], ?_, ?_⟩
              · simp only [List.length_cons] at ha_le; omega
              · simp only [List.length_cons] at hy_le; omega)
  exact (core_headDefFalse (core_snd_of (core_snd_of hloop))).of_eq fun u => by
    congr 1
    rw [repeat_dotLoopStep (aFn u).length (aFn u) (yFn u) false rfl]
    simp

/-- `affineRow` is computable in `CorePolyTimeFn`. -/
theorem core_affineRow {rFn yFn : Word → Word}
    (hr : CorePolyTimeFn rFn) (hy : CorePolyTimeFn yFn) :
    CorePolyTimeFn (fun u => [affineRow (rFn u) (yFn u)]) :=
  (core_xorBool (core_headDefFalse hr) (core_dotWord (core_tailW_of hr) hy)).of_eq fun _ => rfl

/-- `affineHashIsZero` is computable in `CorePolyTimeFn`. -/
theorem core_affineHashIsZero {mFn kFn hFn yFn : Word → Word}
    (hm : CorePolyTimeFn mFn) (hk : CorePolyTimeFn kFn)
    (hh : CorePolyTimeFn hFn) (hy : CorePolyTimeFn yFn) :
    CorePolyTimeFn (fun u => [affineHashIsZero (mFn u).length (kFn u).length (hFn u) (yFn u)]) := by
  have hrU := core_fst
  have hu := core_snd
  have hm1 := core_consBit_of (core_comp hm hu) true
  have hrow := core_sliceChunk (core_comp hh hu) (core_unaryMul hrU hm1) hm1
  let pred : Word → Word → Bool := fun rU u =>
    !affineRow (((hFn u).drop (rU.length * ((mFn u).length + 1))).take ((mFn u).length + 1)) (yFn u)
  have hpred : CorePolyTimeFn (fun p => [pred (fstWord p) (sndWord p)]) :=
    (core_notBool (core_affineRow hrow (core_comp hy hu))).of_eq fun p => by
      simp [pred, unaryWord_length]
  exact (core_forallLoop hk hpred).of_eq fun u => by
    congr 1
    rw [affineHashIsZero_iff_forall]
    simp [pred, unaryWord_length]

/-- Combined 4-tag `NP` oracle for Cai's iterative learning algorithm on verifier `V : Lang`
and witness length `m : PolyExpr`:
- `tag = []`: `Surv(Z) ≠ ∅`
- `tag = [true]`: `∃ y ∈ Surv(Z), pref <+: y ∧ affineHashIsZero m k h y = true`
- `tag = [false]`: `∃ y₁ ≠ y₂ ∈ Surv(Z), affineHashIsZero m k h y₁ ∧ affineHashIsZero m k h y₂`
- `tag = [true, true]`: `∃ z, pref <+: z ∧ ∀ y ∈ U, V(x, y, z) = false` -/
def caiOracle (V : Lang) (m : PolyExpr) : Lang := fun q =>
  let x := fstWord q
  let rest := sndWord q
  let tag := fstWord rest
  let payload := sndWord rest
  let mN := m.eval x.length
  if tag == [] then
    let sU := fstWord payload
    let zFlat := sndWord payload
    decide (∃ y : Fin (2 ^ mN),
      ∀ r : Fin sU.length, V (pairWord (pairWord x (wordOfFin mN y))
        ((zFlat.drop (r.val * mN)).take mN)) = true)
  else if tag == [true] then
    let sz := fstWord payload
    let sU := fstWord sz
    let zFlat := sndWord sz
    let khp := sndWord payload
    let kU := fstWord khp
    let hp := sndWord khp
    let h := fstWord hp
    let pref := sndWord hp
    decide (∃ y : Fin (2 ^ mN),
      (wordOfFin mN y).take pref.length = pref ∧
      (∀ r : Fin sU.length, V (pairWord (pairWord x (wordOfFin mN y))
        ((zFlat.drop (r.val * mN)).take mN)) = true) ∧
      affineHashIsZero mN kU.length h (wordOfFin mN y) = true)
  else if tag == [false] then
    let sz := fstWord payload
    let sU := fstWord sz
    let zFlat := sndWord sz
    let kh := sndWord payload
    let kU := fstWord kh
    let h := sndWord kh
    decide (∃ y₁ y₂ : Fin (2 ^ mN),
      y₁ ≠ y₂ ∧
      (∀ r : Fin sU.length, V (pairWord (pairWord x (wordOfFin mN y₁))
        ((zFlat.drop (r.val * mN)).take mN)) = true) ∧
      (∀ r : Fin sU.length, V (pairWord (pairWord x (wordOfFin mN y₂))
        ((zFlat.drop (r.val * mN)).take mN)) = true) ∧
      affineHashIsZero mN kU.length h (wordOfFin mN y₁) = true ∧
      affineHashIsZero mN kU.length h (wordOfFin mN y₂) = true)
  else if tag == [true, true] then
    let uSpec := fstWord payload
    let uCnt := fstWord uSpec
    let uFlat := sndWord uSpec
    let pref := sndWord payload
    decide (∃ z : Fin (2 ^ mN),
      (wordOfFin mN z).take pref.length = pref ∧
      ∀ u : Fin uCnt.length, V (pairWord (pairWord x ((uFlat.drop (u.val * mN)).take mN))
        (wordOfFin mN z)) = false)
  else false

/-- The combined 4-tag oracle `caiOracle V m` belongs to concrete `InNP` whenever `V ∈ InP`. -/
theorem caiOracle_inNP {V : Lang} (hV : InP V) (m : PolyExpr) :
    InNP (caiOracle V m) := by
  let witP : PolyExpr := .mul (.const 2) m
  let checkQ : Word → Word → Bool := fun q w =>
    let x := fstWord q; let rest := sndWord q; let tag := fstWord rest; let payload := sndWord rest
    let mN := m.eval x.length; let y₁ := w.take mN; let y₂ := (w.drop mN).take mN
    if tag == [] then
      decide (∀ r : Fin (fstWord payload).length,
        V (pairWord (pairWord x y₁) (((sndWord payload).drop (r.val * mN)).take mN)) = true)
    else if tag == [true] then
      let sz := fstWord payload; let khp := sndWord payload; let hp := sndWord khp
      (y₁.take (sndWord hp).length == sndWord hp) &&
      decide (∀ r : Fin (fstWord sz).length,
        V (pairWord (pairWord x y₁) (((sndWord sz).drop (r.val * mN)).take mN)) = true) &&
      affineHashIsZero mN (fstWord khp).length (fstWord hp) y₁
    else if tag == [false] then
      let sz := fstWord payload; let kh := sndWord payload
      (!(y₁ == y₂)) &&
      decide (∀ r : Fin (fstWord sz).length,
        V (pairWord (pairWord x y₁) (((sndWord sz).drop (r.val * mN)).take mN)) = true) &&
      decide (∀ r : Fin (fstWord sz).length,
        V (pairWord (pairWord x y₂) (((sndWord sz).drop (r.val * mN)).take mN)) = true) &&
      affineHashIsZero mN (fstWord kh).length (sndWord kh) y₁ &&
      affineHashIsZero mN (fstWord kh).length (sndWord kh) y₂
    else if tag == [true, true] then
      let uSpec := fstWord payload; let pref := sndWord payload
      (y₁.take pref.length == pref) &&
      decide (∀ u : Fin (fstWord uSpec).length,
        V (pairWord (pairWord x (((sndWord uSpec).drop (u.val * mN)).take mN)) y₁) = false)
    else false
  let check : Lang := fun qw => checkQ (fstWord qw) (sndWord qw)
  have hcheck : InP check := by
    have hq := core_fst
    have hw := core_snd
    have hx := core_fst_of hq
    have hrest := core_snd_of hq
    have htag := core_fst_of hrest
    have hpay := core_snd_of hrest
    have hmU := core_comp (core_polyExpr_unary m) hx
    have hy1 := core_takeUnaryW hmU hw
    have hy2 := core_takeUnaryW hmU (core_dropUnaryW hmU hw)
    -- Helper: `∀ r < cnt, V (pairWord (pairWord x y) ((flat.drop (r*m)).take m)) = true`
    have hSurvCheck : ∀ {sFn zFn yFn : Word → Word},
        CorePolyTimeFn sFn → CorePolyTimeFn zFn → CorePolyTimeFn yFn →
        CorePolyTimeFn (fun qw =>
          [decide (∀ r : Fin (sFn qw).length,
            V (pairWord (pairWord (fstWord (fstWord qw)) (yFn qw))
              (((zFn qw).drop (r.val * m.eval (fstWord (fstWord qw)).length)).take
                (m.eval (fstWord (fstWord qw)).length))) = true)]) := by
      intro sFn zFn yFn hs hz hy'
      have hrU := core_fst
      have hqw := core_snd
      have hx' := core_fst_of (core_fst_of hqw)
      have hmU' := core_comp (core_polyExpr_unary m) hx'
      have hzChunk := core_sliceChunk (core_comp hz hqw) (core_unaryMul hrU hmU') hmU'
      let pred : Word → Word → Bool := fun rU qw =>
        V (pairWord (pairWord (fstWord (fstWord qw)) (yFn qw))
          (((zFn qw).drop (rU.length * m.eval (fstWord (fstWord qw)).length)).take
            (m.eval (fstWord (fstWord qw)).length)))
      have hstep : CorePolyTimeFn (fun p => [pred (fstWord p) (sndWord p)]) :=
        (inP_comp hV (core_pair (core_pair hx' (core_comp hy' hqw)) hzChunk)).of_eq fun p => by
          simp [pred, unaryWord_length]
      exact (core_forallLoop hs hstep).of_eq fun qw => by
        simp [pred, unaryWord_length]
    -- Tag 0 check:
    have hT0 := hSurvCheck (core_fst_of hpay) (core_snd_of hpay) hy1
    -- Tag 1 check:
    have hsz := core_fst_of hpay
    have hkhp := core_snd_of hpay
    have hkU1 := core_fst_of hkhp
    have hhp := core_snd_of hkhp
    have hh1 := core_fst_of hhp
    have hpref1 := core_snd_of hhp
    have hT1 := core_andBool
      (core_andBool
        (core_eq (core_takeUnaryW hpref1 hy1) hpref1)
        (hSurvCheck (core_fst_of hsz) (core_snd_of hsz) hy1))
      (core_affineHashIsZero hmU hkU1 hh1 hy1)
    -- Tag 2 check:
    have hkh := core_snd_of hpay
    have hkU2 := core_fst_of hkh
    have hh2 := core_snd_of hkh
    have hT2 := core_andBool
      (core_andBool
        (core_andBool
          (core_andBool (core_notBool (core_eq hy1 hy2))
            (hSurvCheck (core_fst_of hsz) (core_snd_of hsz) hy1))
          (hSurvCheck (core_fst_of hsz) (core_snd_of hsz) hy2))
        (core_affineHashIsZero hmU hkU2 hh2 hy1))
      (core_affineHashIsZero hmU hkU2 hh2 hy2)
    -- Tag 3 check:
    have huSpec := core_fst_of hpay
    have huCnt := core_fst_of huSpec
    have huFlat := core_snd_of huSpec
    have hpref3 := core_snd_of hpay
    let refPred : Word → Word → Bool := fun uU qw =>
      !V (pairWord (pairWord (fstWord (fstWord qw))
        (((sndWord (fstWord (sndWord (sndWord (fstWord qw))))).drop
          (uU.length * m.eval (fstWord (fstWord qw)).length)).take
          (m.eval (fstWord (fstWord qw)).length)))
        ((sndWord qw).take (m.eval (fstWord (fstWord qw)).length)))
    have hRefStep : CorePolyTimeFn (fun p => [refPred (fstWord p) (sndWord p)]) := by
      have huU := core_fst
      have hqw := core_snd
      have hx' := core_fst_of (core_fst_of hqw)
      have hmU' := core_comp (core_polyExpr_unary m) hx'
      have huChunk := core_sliceChunk (core_comp huFlat hqw) (core_unaryMul huU hmU') hmU'
      have hz' := core_comp hy1 hqw
      exact (core_notBool (inP_comp hV (core_pair (core_pair hx' huChunk) hz'))).of_eq fun p => by
        simp [refPred, takeUnaryW_eq, unaryWord_length]
    have hRefAll : CorePolyTimeFn (fun qw =>
        [decide (∀ u : Fin (fstWord (fstWord (sndWord (sndWord (fstWord qw))))).length,
          V (pairWord (pairWord (fstWord (fstWord qw))
            (((sndWord (fstWord (sndWord (sndWord (fstWord qw))))).drop
              (u.val * m.eval (fstWord (fstWord qw)).length)).take
              (m.eval (fstWord (fstWord qw)).length)))
            ((sndWord qw).take (m.eval (fstWord (fstWord qw)).length))) = false)]) :=
      (core_forallLoop huCnt hRefStep).of_eq fun qw => by
        congr 1; rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        exact forall_congr' fun u => by simp [refPred, unaryWord_length]
    have hT3 := core_andBool (core_eq (core_takeUnaryW hpref3 hy1) hpref3) hRefAll
    -- Combine all 4 branches:
    exact (core_iteBool (core_eq htag (core_const [])) hT0
      (core_iteBool (core_eq htag (core_const [true])) hT1
        (core_iteBool (core_eq htag (core_const [false])) hT2
          (core_iteBool (core_eq htag (core_const [true, true])) hT3
            (core_const [false]))))).of_eq fun qw => by
      dsimp only [check, checkQ]
      simp only [takeUnaryW_eq, dropUnaryW_eq, unaryWord_length]
      split_ifs <;> rfl
  refine ⟨witP, check, hcheck, fun q => ?_⟩
  have hx_le : (fstWord q).length ≤ q.length := fstWord_length_le q
  have hm_le : m.eval (fstWord q).length ≤ m.eval q.length := m.eval_mono hx_le
  let mN := m.eval (fstWord q).length
  have h2m_le : 2 * mN ≤ witP.eval q.length := by
    simp only [witP, PolyExpr.eval, mN]; omega
  have hpack : ∀ (y₁ y₂ : Fin (2 ^ mN)), ∃ w : Word, w.length = witP.eval q.length ∧
      w.take mN = wordOfFin mN y₁ ∧ (w.drop mN).take mN = wordOfFin mN y₂ := by
    intro y₁ y₂
    let pad := List.replicate (witP.eval q.length - 2 * mN) false
    refine ⟨wordOfFin mN y₁ ++ wordOfFin mN y₂ ++ pad, ?_, ?_, ?_⟩
    · simp only [pad, List.length_append, wordOfFin_length, List.length_replicate]; omega
    · rw [List.append_assoc, List.take_left' (wordOfFin_length mN y₁)]
    · rw [List.append_assoc, List.drop_left' (wordOfFin_length mN y₁),
        List.take_left' (wordOfFin_length mN y₂)]
  have hunpack : ∀ (w : Word), w.length = witP.eval q.length →
      (w.take mN).length = mN ∧ ((w.drop mN).take mN).length = mN := by
    intro w hw; simp only [List.length_take, List.length_drop, hw]; omega
  have hcheck_eq : ∀ w : Word, check (pairWord q w) = checkQ q w := fun w => by
    dsimp only [check]; rw [fstWord_pairWord, sndWord_pairWord]
  simp only [hcheck_eq]
  dsimp only [caiOracle, checkQ]
  split_ifs with h0 h1 h2 h3
  · simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨y, hy⟩; rcases hpack y y with ⟨w, hw, htk1, _⟩
      exact ⟨w, hw, by simpa [htk1, mN] using hy⟩
    · rintro ⟨w, hw, hchk⟩; have h1len := (hunpack w hw).1
      exact ⟨finOfWord mN (w.take mN) h1len, by simpa [wordOfFin_finOfWord, mN] using hchk⟩
  · simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨y, hpref, hsurv, hhash⟩; rcases hpack y y with ⟨w, hw, htk1, _⟩
      exact ⟨w, hw, ⟨⟨by simpa [htk1, mN] using hpref, by simpa [htk1, mN] using hsurv⟩,
        by simpa [htk1, mN] using hhash⟩⟩
    · rintro ⟨w, hw, ⟨⟨hpref, hsurv⟩, hhash⟩⟩; have h1len := (hunpack w hw).1
      exact ⟨finOfWord mN (w.take mN) h1len, by simpa [wordOfFin_finOfWord, mN] using hpref,
        by simpa [wordOfFin_finOfWord, mN] using hsurv,
        by simpa [wordOfFin_finOfWord, mN] using hhash⟩
  · simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
    constructor
    · rintro ⟨y₁, y₂, hne, hs1, hs2, hh1, hh2⟩; rcases hpack y₁ y₂ with ⟨w, hw, htk1, htk2⟩
      exact ⟨w, hw, ⟨⟨⟨⟨by rw [htk1, htk2]; exact fun h => hne (wordOfFin_inj mN h),
        by simpa [htk1, mN] using hs1⟩, by simpa [htk2, mN] using hs2⟩,
        by simpa [htk1, mN] using hh1⟩, by simpa [htk2, mN] using hh2⟩⟩
    · rintro ⟨w, hw, ⟨⟨⟨⟨hne, hs1⟩, hs2⟩, hh1⟩, hh2⟩⟩; have ⟨h1len, h2len⟩ := hunpack w hw
      refine ⟨finOfWord mN (w.take mN) h1len, finOfWord mN ((w.drop mN).take mN) h2len,
        ?_, by simpa [wordOfFin_finOfWord, mN] using hs1,
        by simpa [wordOfFin_finOfWord, mN] using hs2,
        by simpa [wordOfFin_finOfWord, mN] using hh1,
        by simpa [wordOfFin_finOfWord, mN] using hh2⟩
      intro heq; have hwEq := congrArg (wordOfFin mN) heq
      simp only [wordOfFin_finOfWord] at hwEq; exact hne hwEq
  · simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨z, hpref, href⟩; rcases hpack z z with ⟨w, hw, htk1, _⟩
      exact ⟨w, hw, by simpa [htk1, mN] using hpref, by simpa [htk1, mN] using href⟩
    · rintro ⟨w, hw, hpref, href⟩; have h1len := (hunpack w hw).1
      exact ⟨finOfWord mN (w.take mN) h1len, by simpa [wordOfFin_finOfWord, mN] using hpref,
        by simpa [wordOfFin_finOfWord, mN] using href⟩
  · simp only [false_iff, not_exists, not_and]
    intro _ _ h; cases h

/-- Polynomial expression for `slotBits (m.eval n)`. -/
def slotBitsPoly (m : PolyExpr) : PolyExpr := .mul (.add m (.const 2)) (.add m (.const 1))
/-- Polynomial expression for `sampleSlots (m.eval n)`. -/
def sampleSlotsPoly (m : PolyExpr) : PolyExpr := .mul (.const 12) (.add m (.const 1))
/-- Polynomial expression for `sampleCoins (m.eval n)`. -/
def sampleCoinsPoly (m : PolyExpr) : PolyExpr := .mul (sampleSlotsPoly m) (slotBitsPoly m)
/-- Polynomial expression for `samplesPerRound (m.eval n)`. -/
def samplesPerRoundPoly (m : PolyExpr) : PolyExpr := .add (.mul (.const 2) m) (.const 5)
/-- Polynomial expression for `roundCoins (m.eval n)`. -/
def roundCoinsPoly (m : PolyExpr) : PolyExpr := .mul (samplesPerRoundPoly m) (sampleCoinsPoly m)
/-- Polynomial expression for `totalRounds (m.eval n)`. -/
def totalRoundsPoly (m : PolyExpr) : PolyExpr := .add (.mul (.const 6) m) (.const 2)
/-- Polynomial expression for `caiCoins (m.eval n)`. -/
def caiCoinsPoly (m : PolyExpr) : PolyExpr := .mul (totalRoundsPoly m) (roundCoinsPoly m)
/-- Adaptive `NP`-oracle queries consumed by one descending-`k` sample: `2 * sampleSlots m + m`. -/
def qSamp (m : Nat) : Nat := 2 * sampleSlots m + m
/-- Adaptive `NP`-oracle queries consumed by one round: `1 + samplesPerRound m * qSamp m + 1 + m`. -/
def qRound (m : Nat) : Nat := 1 + samplesPerRound m * qSamp m + 1 + m
/-- Total adaptive `NP`-oracle queries across all `totalRounds m` rounds. -/
def qTotal (m : Nat) : Nat := totalRounds m * qRound m
/-- Polynomial expression for `qSamp (m.eval n)`. -/
def qSampPoly (m : PolyExpr) : PolyExpr := .add (.mul (.const 2) (sampleSlotsPoly m)) m
/-- Polynomial expression for `qRound (m.eval n)`. -/
def qRoundPoly (m : PolyExpr) : PolyExpr :=
  .add (.add (.add (.const 1) (.mul (samplesPerRoundPoly m) (qSampPoly m))) (.const 1)) m
/-- Polynomial expression for `qTotal (m.eval n)`. -/
def qTotalPoly (m : PolyExpr) : PolyExpr := .mul (totalRoundsPoly m) (qRoundPoly m)

/-- Exact evaluation of `slotBitsPoly`. -/
@[simp] theorem slotBitsPoly_eval (m : PolyExpr) (n : Nat) :
    (slotBitsPoly m).eval n = slotBits (m.eval n) := by simp [slotBitsPoly, slotBits, PolyExpr.eval]
/-- Exact evaluation of `sampleSlotsPoly`. -/
@[simp] theorem sampleSlotsPoly_eval (m : PolyExpr) (n : Nat) :
    (sampleSlotsPoly m).eval n = sampleSlots (m.eval n) := by
  simp [sampleSlotsPoly, sampleSlots, PolyExpr.eval]
/-- Exact evaluation of `sampleCoinsPoly`. -/
@[simp] theorem sampleCoinsPoly_eval (m : PolyExpr) (n : Nat) :
    (sampleCoinsPoly m).eval n = sampleCoins (m.eval n) := by
  simp [sampleCoinsPoly, sampleCoins, PolyExpr.eval]
/-- Exact evaluation of `samplesPerRoundPoly`. -/
@[simp] theorem samplesPerRoundPoly_eval (m : PolyExpr) (n : Nat) :
    (samplesPerRoundPoly m).eval n = samplesPerRound (m.eval n) := by
  simp [samplesPerRoundPoly, samplesPerRound, PolyExpr.eval]
/-- Exact evaluation of `roundCoinsPoly`. -/
@[simp] theorem roundCoinsPoly_eval (m : PolyExpr) (n : Nat) :
    (roundCoinsPoly m).eval n = roundCoins (m.eval n) := by
  simp [roundCoinsPoly, roundCoins, PolyExpr.eval]
/-- Exact evaluation of `totalRoundsPoly`. -/
@[simp] theorem totalRoundsPoly_eval (m : PolyExpr) (n : Nat) :
    (totalRoundsPoly m).eval n = totalRounds (m.eval n) := by
  simp [totalRoundsPoly, totalRounds, PolyExpr.eval]
/-- Exact evaluation of `caiCoinsPoly`. -/
@[simp] theorem caiCoinsPoly_eval (m : PolyExpr) (n : Nat) :
    (caiCoinsPoly m).eval n = caiCoins (m.eval n) := by simp [caiCoinsPoly, caiCoins, PolyExpr.eval]
/-- Exact evaluation of `qSampPoly`. -/
@[simp] theorem qSampPoly_eval (m : PolyExpr) (n : Nat) :
    (qSampPoly m).eval n = qSamp (m.eval n) := by simp [qSampPoly, qSamp, PolyExpr.eval]
/-- Exact evaluation of `qRoundPoly`. -/
@[simp] theorem qRoundPoly_eval (m : PolyExpr) (n : Nat) :
    (qRoundPoly m).eval n = qRound (m.eval n) := by simp [qRoundPoly, qRound, PolyExpr.eval]
/-- Exact evaluation of `qTotalPoly`. -/
@[simp] theorem qTotalPoly_eval (m : PolyExpr) (n : Nat) :
    (qTotalPoly m).eval n = qTotal (m.eval n) := by simp [qTotalPoly, qTotal, PolyExpr.eval]

private theorem qSamp_pos (m : Nat) : 0 < qSamp m := by unfold qSamp sampleSlots; omega
private theorem qRound_pos (m : Nat) : 0 < qRound m := by unfold qRound; omega

/-- Concatenates `cnt` strided slices `(w.drop (base + j * step)).take len` for `j = 0 .. cnt - 1`. -/
def gatherChunks (w : Word) (base step len : Nat) : Nat → Word
  | 0 => []
  | j + 1 => gatherChunks w base step len j ++ (w.drop (base + j * step)).take len

private theorem gatherChunks_length (w : Word) (base step len : Nat) :
    ∀ cnt : Nat, (∀ j < cnt, base + j * step + len ≤ w.length) →
      (gatherChunks w base step len cnt).length = cnt * len
  | 0, _ => by simp [gatherChunks]
  | cnt + 1, hbd => by
      simp only [gatherChunks, List.length_append, List.length_take, List.length_drop]
      rw [gatherChunks_length w base step len cnt (fun j hj => hbd j (Nat.lt_succ_of_lt hj))]
      have hlast := hbd cnt (Nat.lt_succ_self cnt)
      have hmin : min len (w.length - (base + cnt * step)) = len := by omega
      rw [hmin, Nat.succ_mul]

private theorem gatherChunks_slice (w : Word) (base step len : Nat) :
    ∀ (cnt j : Nat), j < cnt → (∀ r < cnt, base + r * step + len ≤ w.length) →
      ((gatherChunks w base step len cnt).drop (j * len)).take len =
        (w.drop (base + j * step)).take len
  | 0, _, hj, _ => by omega
  | cnt + 1, j, hj, hbd => by
      simp only [gatherChunks]
      have hlen : (gatherChunks w base step len cnt).length = cnt * len :=
        gatherChunks_length w base step len cnt (fun r hr => hbd r (Nat.lt_succ_of_lt hr))
      by_cases hlt : j < cnt
      · have hjle : j * len + len ≤ cnt * len := by
          have : (j + 1) * len ≤ cnt * len := Nat.mul_le_mul_right len hlt
          linarith
        rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by
          rw [List.length_drop, hlen]; omega)]
        exact gatherChunks_slice w base step len cnt j hlt (fun r hr => hbd r (Nat.lt_succ_of_lt hr))
      · have hjeq : j = cnt := by omega
        subst hjeq
        rw [← hlen, List.drop_left, List.take_take, Nat.min_self]

private def gatherStep (wFn baseFn stepFn lenFn : Word → Word) (st u : Word) : Word :=
  let rem := fstWord st
  let rest := sndWord st
  let idx := fstWord rest
  let acc := sndWord rest
  if rem.isEmpty then st
  else
    let off := (baseFn u).length + idx.length * (stepFn u).length
    pairWord rem.tail (pairWord (true :: idx) (acc ++ ((wFn u).drop off).take (lenFn u).length))

private theorem repeat_succ_left' {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), Nat.repeat f (n + 1) x = Nat.repeat f n (f x)
  | 0, _ => rfl
  | n + 1, x => congrArg f (repeat_succ_left' f n x)

private theorem gatherChunks_append_shift (w : Word) (base step len : Nat) :
    ∀ (k idx : Nat) (acc : Word),
      Nat.repeat (fun st => gatherStep (fun _ => w) (fun _ => unaryWord base)
        (fun _ => unaryWord step) (fun _ => unaryWord len) st []) k
        (pairWord (unaryWord k) (pairWord (unaryWord idx) acc)) =
      pairWord [] (pairWord (unaryWord (idx + k))
        (acc ++ gatherChunks w (base + idx * step) step len k))
  | 0, idx, acc => by simp [Nat.repeat, gatherChunks, unaryWord]
  | k + 1, idx, acc => by
      rw [repeat_succ_left']
      have hstep : gatherStep (fun _ => w) (fun _ => unaryWord base)
          (fun _ => unaryWord step) (fun _ => unaryWord len)
          (pairWord (unaryWord (k + 1)) (pairWord (unaryWord idx) acc)) [] =
          pairWord (unaryWord k) (pairWord (unaryWord (idx + 1))
            (acc ++ (w.drop (base + idx * step)).take len)) := by
        simp [gatherStep, unaryWord, List.replicate_succ, fstWord_pairWord, sndWord_pairWord]
      rw [hstep, gatherChunks_append_shift w base step len k (idx + 1)]
      congr 1; congr 1
      · congr 1; omega
      · rw [List.append_assoc]
        congr 1
        clear acc hstep
        induction k with
        | zero => simp [gatherChunks]
        | succ k ih =>
            simp only [gatherChunks]
            rw [← List.append_assoc, ih]
            congr 1
            have hoff : base + (idx + 1) * step + k * step =
                base + idx * step + (k + 1) * step := by ring
            rw [hoff]

/-- Strided chunk concatenation `gatherChunks` is computable in `CorePolyTimeFn`. -/
theorem core_gatherChunks {wFn baseFn stepFn lenFn cntFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hbase : CorePolyTimeFn baseFn)
    (hstep : CorePolyTimeFn stepFn) (hlen : CorePolyTimeFn lenFn)
    (hcnt : CorePolyTimeFn cntFn) :
    CorePolyTimeFn (fun u =>
      gatherChunks (wFn u) (baseFn u).length (stepFn u).length (lenFn u).length (cntFn u).length) := by
  rcases hlen with ⟨wl⟩
  rcases hcnt with ⟨wc⟩
  have hst := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hrem := core_fst_of hst
  have hrest := core_snd_of hst
  have hidx := core_fst_of hrest
  have hacc := core_snd_of hrest
  have hoff := core_unaryAdd (core_comp hbase hu) (core_unaryMul hidx (core_comp hstep hu))
  have hchk := core_sliceChunk (core_comp hw hu) hoff (core_comp ⟨wl⟩ hu)
  have hbody : CorePolyTimeFn (fun p =>
      gatherStep wFn baseFn stepFn lenFn (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_pair (core_tailW_of hrem) (core_pair (core_consBit_of hidx true)
        (core_append hacc hchk)))).of_eq fun p => by
      simp [gatherStep, unaryWord_length]
  let D := wc.deg + wl.deg
  let C := 4 * wc.coeff + wc.coeff * wl.coeff + 2
  have hinit : CorePolyTimeFn (fun u => pairWord (unaryWord (cntFn u).length) (pairWord [] [])) :=
    (core_pair (core_unaryMul ⟨wc⟩ (core_const [true])) (core_const (pairWord [] []))).of_eq fun u => by
      simp [unaryWord]
  have hloop := @core_loopN_bounded cntFn
    (fun u => pairWord (unaryWord (cntFn u).length) (pairWord [] []))
    (fun st u => gatherStep wFn baseFn stepFn lenFn st u)
    ⟨wc⟩ hinit hbody
    (fun u st => ∃ rem idx acc, st = pairWord rem (pairWord idx acc) ∧
      rem.length + idx.length = (cntFn u).length ∧ acc.length ≤ idx.length * (lenFn u).length)
    C D
    (fun u => ⟨unaryWord (cntFn u).length, [], [], rfl, by simp [unaryWord_length], by simp⟩)
    (fun u st ⟨rem, idx, acc, hst_eq, hsum, hacc_le⟩ => by
      subst hst_eq
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos (Nat.succ_pos u.length)
      have hpc : (u.length + 1) ^ wc.deg ≤ (u.length + 1) ^ D :=
        Nat.pow_le_pow_right (Nat.succ_pos u.length) (Nat.le_add_right _ _)
      have hc_le : (cntFn u).length ≤ wc.coeff * (u.length + 1) ^ wc.deg := wc.len_le u
      have hl_le : (lenFn u).length ≤ wl.coeff * (u.length + 1) ^ wl.deg := wl.len_le u
      have hrem_bd : rem.length ≤ wc.coeff * (u.length + 1) ^ D :=
        le_trans (by omega) (le_trans hc_le (Nat.mul_le_mul_left _ hpc))
      have hidx_bd : idx.length ≤ wc.coeff * (u.length + 1) ^ D :=
        le_trans (by omega) (le_trans hc_le (Nat.mul_le_mul_left _ hpc))
      have hacc_bd : acc.length ≤ wc.coeff * wl.coeff * (u.length + 1) ^ D := by
        calc
          acc.length ≤ idx.length * (lenFn u).length := hacc_le
          _ ≤ (cntFn u).length * (lenFn u).length := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (wc.coeff * (u.length + 1) ^ wc.deg) * (wl.coeff * (u.length + 1) ^ wl.deg) :=
            Nat.mul_le_mul hc_le hl_le
          _ = wc.coeff * wl.coeff * (u.length + 1) ^ D := by
            rw [show D = wc.deg + wl.deg from rfl, Nat.pow_add]; ring
      have hbd : (pairWord rem (pairWord idx acc)).length ≤ C * (u.length + 1) ^ D := by
        rw [pairWord_length, pairWord_length]
        have hsum2 : 2 * rem.length + (2 * idx.length + acc.length + 1) + 1 ≤
            4 * (wc.coeff * (u.length + 1) ^ D) +
            wc.coeff * wl.coeff * (u.length + 1) ^ D + 2 * (u.length + 1) ^ D := by omega
        calc
          _ ≤ 4 * (wc.coeff * (u.length + 1) ^ D) +
              wc.coeff * wl.coeff * (u.length + 1) ^ D + 2 * (u.length + 1) ^ D := hsum2
          _ = C * (u.length + 1) ^ D := by dsimp [C]; ring
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], idx, acc, by simp [gatherStep, fstWord_pairWord], hsum, hacc_le⟩
      | cons b bs =>
          refine ⟨bs, true :: idx,
            acc ++ (((wFn u).drop ((baseFn u).length + idx.length * (stepFn u).length)).take
              (lenFn u).length),
            by simp [gatherStep, fstWord_pairWord, sndWord_pairWord], ?_, ?_⟩
          · simp only [List.length_cons] at hsum ⊢; omega
          · rw [List.length_append, List.length_cons, Nat.succ_mul]
            have htk : (((wFn u).drop ((baseFn u).length + idx.length * (stepFn u).length)).take
                (lenFn u).length).length ≤ (lenFn u).length := List.length_take_le _ _
            omega)
  exact (core_snd_of (core_snd_of hloop)).of_eq fun u => by
    have hstepEq : (fun st => gatherStep wFn baseFn stepFn lenFn st u) =
        (fun st => gatherStep (fun _ => wFn u) (fun _ => unaryWord (baseFn u).length)
          (fun _ => unaryWord (stepFn u).length) (fun _ => unaryWord (lenFn u).length) st []) := by
      funext st; simp [gatherStep, unaryWord_length]
    rw [hstepEq]
    have h := gatherChunks_append_shift (wFn u) (baseFn u).length (stepFn u).length
      (lenFn u).length (cntFn u).length 0 []
    simpa [unaryWord, sndWord_pairWord] using congrArg (fun z => sndWord (sndWord z)) h

/-- Linear search over `0 .. n - 1` returning `(true, i)` for the least `i < n` with `pred i = true`,
or `(false, 0)` if none exists. -/
def findFirstNat (pred : Nat → Bool) : Nat → Bool × Nat
  | 0 => (false, 0)
  | n + 1 =>
      let (found, best) := findFirstNat pred n
      if found then (true, best)
      else if pred n then (true, n)
      else (false, 0)

/-- Exact characterization of `findFirstNat` in terms of `(List.range n).find? pred`. -/
theorem findFirstNat_eq_find? (pred : Nat → Bool) :
    ∀ n : Nat,
      findFirstNat pred n =
        match (List.range n).find? pred with
        | some i => (true, i)
        | none => (false, 0)
  | 0 => rfl
  | n + 1 => by
      rw [findFirstNat, findFirstNat_eq_find? pred n, List.range_succ, List.find?_append]
      cases h : (List.range n).find? pred with
      | some i => simp
      | none =>
          simp only [Option.none_or, List.find?_cons, List.find?_nil]
          cases pred n <;> rfl

private def findFirstStep (pred : Word → Word → Bool) (st u : Word) : Word :=
  let rem := fstWord st
  let rest := sndWord st
  let idx := fstWord rest
  let fb := sndWord rest
  let found := fstWord fb
  let best := sndWord fb
  if rem.isEmpty then st
  else if found == [true] then pairWord rem.tail (pairWord (true :: idx) (pairWord [true] best))
  else if pred idx u then pairWord rem.tail (pairWord (true :: idx) (pairWord [true] idx))
  else pairWord rem.tail (pairWord (true :: idx) (pairWord [false] []))

private theorem repeat_findFirstStep_true (pred : Word → Word → Bool) (u : Word) :
    ∀ (k : Nat) (idx best : Word),
      Nat.repeat (fun st => findFirstStep pred st u) k
        (pairWord (unaryWord k) (pairWord idx (pairWord [true] best))) =
      pairWord [] (pairWord (unaryWord k ++ idx) (pairWord [true] best))
  | 0, idx, best => by simp [Nat.repeat, unaryWord]
  | k + 1, idx, best => by
      rw [repeat_succ_left']
      have hstep : findFirstStep pred
          (pairWord (unaryWord (k + 1)) (pairWord idx (pairWord [true] best))) u =
          pairWord (unaryWord k) (pairWord (true :: idx) (pairWord [true] best)) := by
        simp [findFirstStep, unaryWord, List.replicate_succ, fstWord_pairWord, sndWord_pairWord]
      rw [hstep, repeat_findFirstStep_true pred u k (true :: idx) best]
      simp [unaryWord, List.replicate_succ', List.append_assoc]

private theorem repeat_findFirstStep_false (pred : Word → Word → Bool) (u : Word) :
    ∀ (k idx : Nat),
      let r := findFirstNat (fun j => pred (unaryWord (idx + j)) u) k
      Nat.repeat (fun st => findFirstStep pred st u) k
        (pairWord (unaryWord k) (pairWord (unaryWord idx) (pairWord [false] []))) =
      pairWord [] (pairWord (unaryWord (idx + k))
        (pairWord [r.1] (if r.1 then unaryWord (idx + r.2) else [])))
  | 0, idx => by simp [Nat.repeat, findFirstNat, unaryWord]
  | k + 1, idx => by
      rw [repeat_succ_left']
      cases hp : pred (unaryWord idx) u with
      | true =>
          have hstep : findFirstStep pred
              (pairWord (unaryWord (k + 1)) (pairWord (unaryWord idx) (pairWord [false] []))) u =
              pairWord (unaryWord k)
                (pairWord (unaryWord (idx + 1)) (pairWord [true] (unaryWord idx))) := by
            simp only [findFirstStep, fstWord_pairWord, sndWord_pairWord, hp]
            simp [unaryWord, List.replicate_succ]
          rw [hstep, repeat_findFirstStep_true pred u k (unaryWord (idx + 1)) (unaryWord idx)]
          have hfind : findFirstNat (fun j => pred (unaryWord (idx + j)) u) (k + 1) = (true, 0) := by
            rw [findFirstNat_eq_find?]
            have h0 : (List.range (k + 1)).find? (fun j => pred (unaryWord (idx + j)) u) = some 0 := by
              rw [List.range_succ_eq_map, List.find?_cons]
              simp [hp]
            rw [h0]
          dsimp only
          rw [hfind]
          simp only [↓reduceIte, Nat.add_zero]
          congr 1; congr 1
          simp only [unaryWord]; rw [← List.replicate_add]; congr 1; omega
      | false =>
          have hstep : findFirstStep pred
              (pairWord (unaryWord (k + 1)) (pairWord (unaryWord idx) (pairWord [false] []))) u =
              pairWord (unaryWord k)
                (pairWord (unaryWord (idx + 1)) (pairWord [false] [])) := by
            simp only [findFirstStep, fstWord_pairWord, sndWord_pairWord, hp]
            simp [unaryWord, List.replicate_succ]
          rw [hstep, repeat_findFirstStep_false pred u k (idx + 1)]
          have hfind :
              findFirstNat (fun j => pred (unaryWord (idx + j)) u) (k + 1) =
                let r := findFirstNat (fun j => pred (unaryWord (idx + 1 + j)) u) k
                if r.1 then (true, r.2 + 1) else (false, 0) := by
            rw [findFirstNat_eq_find?, findFirstNat_eq_find?, List.range_succ_eq_map,
              List.find?_cons]
            have hp0 : pred (unaryWord (idx + 0)) u = false := by simpa using hp
            rw [hp0, List.find?_map]
            have hcomp : ((fun j => pred (unaryWord (idx + j)) u) ∘ Nat.succ) =
                (fun j => pred (unaryWord (idx + 1 + j)) u) := by
              funext j; dsimp only [Function.comp_apply]; congr 1; congr 1; omega
            rw [hcomp]
            cases (List.range k).find? (fun j => pred (unaryWord (idx + 1 + j)) u) with
            | none => rfl
            | some j => simp
          dsimp only
          rw [hfind]
          cases hrec : findFirstNat (fun j => pred (unaryWord (idx + 1 + j)) u) k with
          | mk flg b =>
              cases flg with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  congr 1; congr 1; congr 1; omega
              | true =>
                  simp only [↓reduceIte]
                  congr 1; congr 1
                  · congr 1; omega
                  · congr 1; congr 1; omega

/-- Linear search `findFirstNat` returning `pairWord [found] (unaryWord best)` is computable in
`CorePolyTimeFn`. -/
theorem core_findFirst {nFn : Word → Word} {pred : Word → Word → Bool}
    (hn : CorePolyTimeFn nFn)
    (hpred : CorePolyTimeFn (fun p => [pred (fstWord p) (sndWord p)])) :
    CorePolyTimeFn (fun u =>
      let r := findFirstNat (fun j => pred (unaryWord j) u) (nFn u).length
      pairWord [r.1] (unaryWord r.2)) := by
  rcases hn with ⟨wn⟩
  have hst := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hrem := core_fst_of hst
  have hrest := core_snd_of hst
  have hidx := core_fst_of hrest
  have hfb := core_snd_of hrest
  have hfound := core_fst_of hfb
  have hbest := core_snd_of hfb
  have hp := core_comp hpred (core_pair hidx hu)
  have hbody : CorePolyTimeFn (fun p =>
      findFirstStep pred (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_iteBool (core_eq hfound (core_const [true]))
        (core_pair (core_tailW_of hrem) (core_pair (core_consBit_of hidx true)
          (core_pair (core_const [true]) hbest)))
        (core_iteBool hp
          (core_pair (core_tailW_of hrem) (core_pair (core_consBit_of hidx true)
            (core_pair (core_const [true]) hidx)))
          (core_pair (core_tailW_of hrem) (core_pair (core_consBit_of hidx true)
            (core_pair (core_const [false]) (core_const []))))))).of_eq fun p => by
      simp [findFirstStep]
  have hinit : CorePolyTimeFn (fun u =>
      pairWord (unaryWord (nFn u).length) (pairWord [] (pairWord [false] []))) :=
    (core_pair (core_unaryMul ⟨wn⟩ (core_const [true]))
      (core_const (pairWord [] (pairWord [false] [])))).of_eq fun u => by
      simp [unaryWord]
  have hloop := @core_loopN_bounded nFn
    (fun u => pairWord (unaryWord (nFn u).length) (pairWord [] (pairWord [false] [])))
    (fun st u => findFirstStep pred st u)
    ⟨wn⟩ hinit hbody
    (fun u st => ∃ rem idx flg best,
      st = pairWord rem (pairWord idx (pairWord [flg] best)) ∧
      rem.length + idx.length = (nFn u).length ∧ best.length ≤ idx.length)
    (5 * wn.coeff + 5) wn.deg
    (fun u => ⟨unaryWord (nFn u).length, [], false, [], rfl, by simp [unaryWord_length], Nat.zero_le _⟩)
    (fun u st ⟨rem, idx, flg, best, hst_eq, hsum, hbest_le⟩ => by
      subst hst_eq
      have h1 : 1 ≤ (u.length + 1) ^ wn.deg := Nat.pow_pos (Nat.succ_pos u.length)
      have hn_le := wn.len_le u
      have hbd : (pairWord rem (pairWord idx (pairWord [flg] best))).length ≤
          (5 * wn.coeff + 5) * (u.length + 1) ^ wn.deg := by
        rw [pairWord_length, pairWord_length, pairWord_length, List.length_singleton]
        have htot : 2 * rem.length + (2 * idx.length + (2 * 1 + best.length + 1) + 1) + 1 ≤
            5 * (wn.coeff * (u.length + 1) ^ wn.deg) + 5 * (u.length + 1) ^ wn.deg := by omega
        calc
          _ ≤ 5 * (wn.coeff * (u.length + 1) ^ wn.deg) + 5 * (u.length + 1) ^ wn.deg := htot
          _ = (5 * wn.coeff + 5) * (u.length + 1) ^ wn.deg := by ring
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], idx, flg, best, by simp [findFirstStep, fstWord_pairWord], hsum, hbest_le⟩
      | cons b bs =>
          cases flg with
          | true =>
              refine ⟨bs, true :: idx, true, best,
                by simp [findFirstStep, fstWord_pairWord, sndWord_pairWord], ?_, ?_⟩
              · simp only [List.length_cons] at hsum ⊢; omega
              · simp only [List.length_cons]; omega
          | false =>
              cases hp : pred idx u with
              | true =>
                  refine ⟨bs, true :: idx, true, idx,
                    by simp [findFirstStep, fstWord_pairWord, sndWord_pairWord, hp], ?_, ?_⟩
                  · simp only [List.length_cons] at hsum ⊢; omega
                  · simp only [List.length_cons]; omega
              | false =>
                  refine ⟨bs, true :: idx, false, [],
                    by simp [findFirstStep, fstWord_pairWord, sndWord_pairWord, hp], ?_, ?_⟩
                  · simp only [List.length_cons] at hsum ⊢; omega
                  · simp)
  exact (core_snd_of (core_snd_of hloop)).of_eq fun u => by
    have h := repeat_findFirstStep_false pred u (nFn u).length 0
    simp only [Nat.zero_add] at h
    have h2 : sndWord (sndWord (Nat.repeat (fun st => findFirstStep pred st u) (nFn u).length
        (pairWord (unaryWord (nFn u).length) (pairWord [] (pairWord [false] []))))) =
        pairWord [(findFirstNat (fun j => pred (unaryWord j) u) (nFn u).length).1]
          (if (findFirstNat (fun j => pred (unaryWord j) u) (nFn u).length).1
            then unaryWord (findFirstNat (fun j => pred (unaryWord j) u) (nFn u).length).2
            else []) := by
      simpa [unaryWord] using congrArg (fun z => sndWord (sndWord z)) h
    rw [h2]
    have hfalse0 : ∀ p n, (findFirstNat p n).1 = false → (findFirstNat p n).2 = 0 := by
      intro p n hfl
      rw [findFirstNat_eq_find?] at hfl ⊢
      cases hf : (List.range n).find? p with
      | some _ => simp [hf] at hfl
      | none => simp
    cases hfl : (findFirstNat (fun j => pred (unaryWord j) u) (nFn u).length).1 with
    | true => simp [hfl]
    | false =>
        have h0 := hfalse0 _ _ hfl
        dsimp only
        rw [hfl, h0]
        rfl

/-- Fixed-schedule adaptive next-query generator for Cai's `ZPP^{NP}` simulation of
`caiLearnGame`, taking `pairWord (pairWord x c) hist`. -/
def caiNextQuery (m : PolyExpr) : Word → Word := fun p =>
  let xc := fstWord p
  let hist := sndWord p
  let x := fstWord xc
  let c := sndWord xc
  let chron := hist.reverse
  let mN := m.eval x.length
  let qS := qSamp mN
  let qR := qRound mN
  let s := hist.length / qR
  let off := hist.length % qR
  let sU := unaryWord s
  let zBase := 1 + samplesPerRound mN * qS + 1
  let zFlat := gatherChunks chron zBase qR mN s
  if off == 0 then pairWord x (pairWord [] (pairWord sU zFlat))
  else if off < 1 + samplesPerRound mN * qS then
    let off1 := off - 1; let u := off1 / qS; let loc := off1 % qS
    let sc := getSampleCoins mN u (getRoundCoins mN s c)
    if loc < 2 * sampleSlots mN then
      let slot := loc / 2; let k := slotScale mN slot; let h := getSlotHash mN slot sc
      if loc % 2 == 0 then
        pairWord x (pairWord [true] (pairWord (pairWord sU zFlat) (pairWord (unaryWord k) (pairWord h []))))
      else
        pairWord x (pairWord [false] (pairWord (pairWord sU zFlat) (pairWord (unaryWord k) h)))
    else
      let bit := loc - 2 * sampleSlots mN; let sampBase := s * qR + 1 + u * qS
      let slotStar := (findFirstNat (fun sl =>
        (chron.drop (sampBase + 2 * sl)).headD false &&
        !((chron.drop (sampBase + 2 * sl + 1)).headD false)) (sampleSlots mN)).2
      let k := slotScale mN slotStar; let h := getSlotHash mN slotStar sc
      let pref := (chron.drop (sampBase + 2 * sampleSlots mN)).take bit ++ [true]
      pairWord x (pairWord [true] (pairWord (pairWord sU zFlat) (pairWord (unaryWord k) (pairWord h pref))))
  else
    let tail := off - (1 + samplesPerRound mN * qS); let uBase := s * qR + 1 + 2 * sampleSlots mN
    let uFlat := gatherChunks chron uBase qS mN (samplesPerRound mN)
    if tail == 0 then
      pairWord x (pairWord [true, true] (pairWord (pairWord (unaryWord (samplesPerRound mN)) uFlat) []))
    else
      let bit := tail - 1; let refBase := s * qR + 1 + samplesPerRound mN * qS
      let pref := (chron.drop (refBase + 1)).take bit ++ [true]
      pairWord x (pairWord [true, true] (pairWord (pairWord (unaryWord (samplesPerRound mN)) uFlat) pref))

/-- `caiNextQuery m` is computable in `CorePolyTimeFn`. -/
theorem caiNextQuery_core (m : PolyExpr) : CorePolyTimeFn (caiNextQuery m) := by
  have hxc := core_fst; have hhist := core_snd
  have hx := core_fst_of hxc; have hc := core_snd_of hxc; have hchron := core_revWord hhist
  have hmU := core_comp (core_polyExpr_unary m) hx
  have hslotBitsU := core_comp (core_polyExpr_unary (slotBitsPoly m)) hx
  have hslotsU := core_comp (core_polyExpr_unary (sampleSlotsPoly m)) hx
  have h2slotsU := core_unaryMul (core_const (unaryWord 2)) hslotsU
  have hsampCoinsU := core_comp (core_polyExpr_unary (sampleCoinsPoly m)) hx
  have hsprU := core_comp (core_polyExpr_unary (samplesPerRoundPoly m)) hx
  have hroundCoinsU := core_comp (core_polyExpr_unary (roundCoinsPoly m)) hx
  have hqSU := core_comp (core_polyExpr_unary (qSampPoly m)) hx
  have hqRU := core_comp (core_polyExpr_unary (qRoundPoly m)) hx
  have hdivR := core_unaryDivMod hhist hqRU (fun p => by simp [unaryWord_length, qRound_pos])
  have hsU := core_fst_of hdivR; have hoffU := core_snd_of hdivR
  have hphase2LimU := core_consBit_of (core_unaryMul hsprU hqSU) true
  have hzBaseU := core_consBit_of hphase2LimU true
  have hzFlat := core_gatherChunks hchron hzBaseU hqRU hmU hsU
  have hbr0 := core_pair hx (core_pair (core_const []) (core_pair hsU hzFlat))
  have hoff1U := core_tailW_of hoffU
  have hdivS := core_unaryDivMod hoff1U hqSU (fun p => by simp [unaryWord_length, qSamp_pos])
  have huU := core_fst_of hdivS
  have hlocU := core_snd_of hdivS
  have hrc := core_sliceChunk hc (core_unaryMul hsU hroundCoinsU) hroundCoinsU
  have hsc := core_sliceChunk hrc (core_unaryMul huU hsampCoinsU) hsampCoinsU
  -- Helper: compute `(unaryWord (slotScale mN sl), getSlotHash mN sl sc)` from `slU`.
  have hslotScaleAndHash : ∀ {slFn : Word → Word}, CorePolyTimeFn slFn →
      CorePolyTimeFn (fun p =>
        let mN := m.eval (fstWord (fstWord p)).length
        let s := (sndWord p).length / qRound mN
        let u := ((sndWord p).length % qRound mN - 1) / qSamp mN
        let sc := getSampleCoins mN u (getRoundCoins mN s (sndWord (fstWord p)))
        let sl := (slFn p).length
        let k := slotScale mN sl
        pairWord (unaryWord k) (getSlotHash mN sl sc)) := by
    intro slFn hsl
    have hdiv12 := core_unaryDivMod hsl (core_const (unaryWord 12)) (fun _ => by decide)
    have hm2U := core_consBit_of (core_consBit_of hmU true) true
    have hkU := core_dropUnaryW (core_fst_of hdiv12) hm2U
    have hm1U := core_consBit_of hmU true
    have hkLenU := core_unaryMul hkU hm1U
    have hchk := core_sliceChunk hsc (core_unaryMul hsl hslotBitsU) hslotBitsU
    have hhash := core_takeUnaryW hkLenU hchk
    exact (core_pair hkU hhash).of_eq fun p => by
      have hdrop_u : (true :: true :: unaryWord (m.eval (fstWord (fstWord p)).length)).drop
          ((slFn p).length / 12) =
          unaryWord (m.eval (fstWord (fstWord p)).length + 2 - (slFn p).length / 12) := by
        simp [unaryWord, ← List.replicate_succ, List.drop_replicate]
      simp only [fstWord_pairWord, sndWord_pairWord, unaryWord_length, dropUnaryW_eq, takeUnaryW_eq,
        List.length_tail, getSlotHash, getSlotChunk, getSampleCoins, getRoundCoins, slotScale,
        slotBitsPoly_eval, sampleCoinsPoly_eval, roundCoinsPoly_eval, qSampPoly_eval,
        qRoundPoly_eval]
      rw [hdrop_u]
      simp [unaryWord_length]
  -- Subcase 2a (`loc < 2 * sampleSlots`):
  have hdiv2 := core_unaryDivMod hlocU (core_const (unaryWord 2)) (fun _ => by decide)
  have hslot2aU := core_fst_of hdiv2
  have hpar2aU := core_snd_of hdiv2
  have hkh2a := hslotScaleAndHash hslot2aU
  have hbr2a_raw := core_iteBool (core_isNil_of hpar2aU)
    (core_pair hx (core_pair (core_const [true])
      (core_pair (core_pair hsU hzFlat)
        (core_pair (core_fst_of hkh2a) (core_pair (core_snd_of hkh2a) (core_const []))))))
    (core_pair hx (core_pair (core_const [false]) (core_pair (core_pair hsU hzFlat) hkh2a)))
  -- Subcase 2b (`loc ≥ 2 * sampleSlots`):
  have hsampBaseU := core_unaryAdd (core_consBit_of (core_unaryMul hsU hqRU) true) (core_unaryMul huU hqSU)
  let isoPred : Word → Word → Bool := fun slU p =>
    let mN := m.eval (fstWord (fstWord p)).length
    let qR := qRound mN
    let qS := qSamp mN
    let s := (sndWord p).length / qR
    let u := ((sndWord p).length % qR - 1) / qS
    let sampBase := s * qR + 1 + u * qS
    let chron := (sndWord p).reverse
    (chron.drop (sampBase + 2 * slU.length)).headD false &&
    !((chron.drop (sampBase + 2 * slU.length + 1)).headD false)
  have hisoPred : CorePolyTimeFn (fun q => [isoPred (fstWord q) (sndWord q)]) := by
    have hsl := core_fst
    have hp := core_snd
    have hbase' := core_comp hsampBaseU hp
    have hchron' := core_comp hchron hp
    have h2sl := core_unaryMul (core_const (unaryWord 2)) hsl
    have hoff0 := core_unaryAdd hbase' h2sl
    have hoff1 := core_consBit_of hoff0 true
    exact (core_andBool (core_headDefFalse (core_dropUnaryW hoff0 hchron'))
      (core_notBool (core_headDefFalse (core_dropUnaryW hoff1 hchron')))).of_eq fun q => by
      simp [isoPred, dropUnaryW_eq, unaryWord_length, List.length_tail, qRoundPoly_eval, qSampPoly_eval]
  have hslotStarU := core_snd_of (core_findFirst hslotsU hisoPred)
  have hkh2b := hslotScaleAndHash hslotStarU
  have hbit2bU := core_dropUnaryW h2slotsU hlocU
  have hpref2b := core_append (core_sliceChunk hchron (core_unaryAdd hsampBaseU h2slotsU) hbit2bU)
    (core_const [true])
  have hbr2b_raw := core_pair hx (core_pair (core_const [true])
    (core_pair (core_pair hsU hzFlat)
      (core_pair (core_fst_of hkh2b) (core_pair (core_snd_of hkh2b) hpref2b))))
  have hbr2 := core_iteBool (core_unaryLeW (core_consBit_of hlocU true) h2slotsU) hbr2a_raw hbr2b_raw
  -- Phase 3 (`off ≥ 1 + samplesPerRound * qSamp`):
  have htailU := core_dropUnaryW hphase2LimU hoffU
  have huBaseU := core_unaryAdd (core_consBit_of (core_unaryMul hsU hqRU) true) h2slotsU
  have huFlat := core_gatherChunks hchron huBaseU hqSU hmU hsprU
  have hrefBaseU := core_unaryAdd (core_unaryMul hsU hqRU) hphase2LimU
  have hbit3U := core_tailW_of htailU
  have hpref3 := core_append (core_sliceChunk hchron (core_consBit_of hrefBaseU true) hbit3U)
    (core_const [true])
  have hbr3 := core_iteBool (core_isNil_of htailU)
    (core_pair hx (core_pair (core_const [true, true]) (core_pair (core_pair hsprU huFlat) (core_const []))))
    (core_pair hx (core_pair (core_const [true, true]) (core_pair (core_pair hsprU huFlat) hpref3)))
  exact (core_iteBool (core_isNil_of hoffU) hbr0
    (core_iteBool (core_unaryLeW (core_consBit_of hoffU true) hphase2LimU) hbr2 hbr3)).of_eq fun p => by
    have hlt_iff : ∀ a b : Nat, decide (a + 1 ≤ b) = decide (a < b) := fun a b => by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; omega
    have hnil_iff : ∀ a : Nat, (unaryWord a).isEmpty = (a == 0) := fun a => by cases a <;> rfl
    have h1add : ∀ a : Nat, a + 1 = 1 + a := fun a => Nat.add_comm a 1
    dsimp only [caiNextQuery]
    simp only [fstWord_pairWord, sndWord_pairWord, unaryWord_length, unaryLeW_eq, dropUnaryW_eq,
      List.length_cons, List.length_tail, hnil_iff, hlt_iff, sampleSlotsPoly_eval,
      samplesPerRoundPoly_eval, qSampPoly_eval, qRoundPoly_eval]
    have hcomm1 : (samplesPerRound (m.eval (fstWord (fstWord p)).length) *
        qSamp (m.eval (fstWord (fstWord p)).length) + 1) =
        1 + samplesPerRound (m.eval (fstWord (fstWord p)).length) *
        qSamp (m.eval (fstWord (fstWord p)).length) := Nat.add_comm _ 1
    rw [hcomm1]
    by_cases h0 : ((sndWord p).length % qRound (m.eval (fstWord (fstWord p)).length) == 0) = true
    · simp only [h0, ↓reduceIte]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (sndWord p).length % qRound (m.eval (fstWord (fstWord p)).length) <
          1 + samplesPerRound (m.eval (fstWord (fstWord p)).length) *
            qSamp (m.eval (fstWord (fstWord p)).length)
      · simp only [h2, decide_true, ↓reduceIte]
        by_cases h2a : ((sndWord p).length % qRound (m.eval (fstWord (fstWord p)).length) - 1) %
            qSamp (m.eval (fstWord (fstWord p)).length) <
            2 * sampleSlots (m.eval (fstWord (fstWord p)).length)
        · simp only [h2a, decide_true, ↓reduceIte]
        · simp only [h2a, decide_false, Bool.false_eq_true, ↓reduceIte, isoPred,
            List.length_drop, unaryWord_length]
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        have htail_nil :
            (((unaryWord ((sndWord p).length % qRound (m.eval (fstWord (fstWord p)).length))).drop
              (1 + samplesPerRound (m.eval (fstWord (fstWord p)).length) *
                qSamp (m.eval (fstWord (fstWord p)).length))).isEmpty) =
            ((sndWord p).length % qRound (m.eval (fstWord (fstWord p)).length) -
              (1 + samplesPerRound (m.eval (fstWord (fstWord p)).length) *
                qSamp (m.eval (fstWord (fstWord p)).length)) == 0) := by
          simp only [unaryWord, List.drop_replicate]
          cases ((sndWord p).length % qRound (m.eval (fstWord (fstWord p)).length) -
              (1 + samplesPerRound (m.eval (fstWord (fstWord p)).length) *
                qSamp (m.eval (fstWord (fstWord p)).length))) <;> rfl
        rw [htail_nil]
        by_cases ht0 : ((sndWord p).length % qRound (m.eval (fstWord (fstWord p)).length) -
            (1 + samplesPerRound (m.eval (fstWord (fstWord p)).length) *
              qSamp (m.eval (fstWord (fstWord p)).length)) == 0) = true
        · simp only [ht0, ↓reduceIte]
        · simp only [ht0, Bool.false_eq_true, ↓reduceIte, List.length_drop, unaryWord_length,
            Nat.add_assoc]

/-- Fixed-schedule final output decoder for Cai's `ZPP^{NP}` machine, scanning the `totalRounds m`
rounds in `hist.reverse` for the first stopping round (`a_empty = false` yields `[false]`, else
`a_ref = false` yields `[true]`; if no round stops, yields `[]`). -/
def caiDecideOut (m : PolyExpr) : Word → Word := fun p =>
  let x := fstWord (fstWord p)
  let hist := sndWord p
  let chron := hist.reverse
  let mN := m.eval x.length
  let qR := qRound mN
  let refOff := 1 + samplesPerRound mN * qSamp mN
  let res := findFirstNat (fun s =>
    !((chron.drop (s * qR)).headD false) ||
    !((chron.drop (s * qR + refOff)).headD false)) (totalRounds mN)
  if !res.1 then []
  else if !((chron.drop (res.2 * qR)).headD false) then [false]
  else [true]

/-- `caiDecideOut m` is computable in `CorePolyTimeFn`. -/
theorem caiDecideOut_core (m : PolyExpr) : CorePolyTimeFn (caiDecideOut m) := by
  have hx := core_fst_of core_fst
  have hchron := core_revWord core_snd
  have hqRU := core_comp (core_polyExpr_unary (qRoundPoly m)) hx
  have hsprU := core_comp (core_polyExpr_unary (samplesPerRoundPoly m)) hx
  have hqSU := core_comp (core_polyExpr_unary (qSampPoly m)) hx
  have htotU := core_comp (core_polyExpr_unary (totalRoundsPoly m)) hx
  have hrefOffU := core_consBit_of (core_unaryMul hsprU hqSU) true
  let stopPred : Word → Word → Bool := fun sU p =>
    let mN := m.eval (fstWord (fstWord p)).length
    let qR := qRound mN
    let refOff := 1 + samplesPerRound mN * qSamp mN
    let chron := (sndWord p).reverse
    !((chron.drop (sU.length * qR)).headD false) ||
    !((chron.drop (sU.length * qR + refOff)).headD false)
  have hstopPred : CorePolyTimeFn (fun q => [stopPred (fstWord q) (sndWord q)]) := by
    have hs := core_fst
    have hp := core_snd
    have hbase := core_unaryMul hs (core_comp hqRU hp)
    have href := core_unaryAdd hbase (core_comp hrefOffU hp)
    have hch := core_comp hchron hp
    exact (core_orBool (core_notBool (core_headDefFalse (core_dropUnaryW hbase hch)))
      (core_notBool (core_headDefFalse (core_dropUnaryW href hch)))).of_eq fun q => by
      have hc : samplesPerRound (m.eval (fstWord (fstWord (sndWord q))).length) *
          qSamp (m.eval (fstWord (fstWord (sndWord q))).length) + 1 =
          1 + samplesPerRound (m.eval (fstWord (fstWord (sndWord q))).length) *
          qSamp (m.eval (fstWord (fstWord (sndWord q))).length) := Nat.add_comm _ 1
      simp only [stopPred, dropUnaryW_eq, unaryWord_length, List.length_cons, qRoundPoly_eval,
        samplesPerRoundPoly_eval, qSampPoly_eval, hc]
  have hres := core_findFirst htotU hstopPred
  have hfound := core_fst_of hres
  have hsStar := core_snd_of hres
  have haEmpty := core_headDefFalse (core_dropUnaryW (core_unaryMul hsStar hqRU) hchron)
  exact (core_iteBool (core_notBool hfound) (core_const [])
    (core_iteBool (core_notBool haEmpty) (core_const [false]) (core_const [true]))).of_eq fun p => by
    dsimp only [caiDecideOut]
    simp only [sndWord_pairWord, dropUnaryW_eq, unaryWord_length,
      totalRoundsPoly_eval, qRoundPoly_eval, stopPred]

private theorem runOracleHist_reverse_succ (O : Lang) (nextQ : Word → Word) (x c : Word) (t : Nat) :
    (runOracleHist O nextQ x c (t + 1)).reverse =
      (runOracleHist O nextQ x c t).reverse ++
        [O (nextQ (pairWord (pairWord x c) (runOracleHist O nextQ x c t)))] := by
  simp [runOracleHist, List.reverse_cons]

private theorem runOracleHist_reverse_take (O : Lang) (nextQ : Word → Word) (x c : Word) :
    ∀ {t₁ t₂ : Nat}, t₁ ≤ t₂ →
      ((runOracleHist O nextQ x c t₂).reverse).take t₁ = (runOracleHist O nextQ x c t₁).reverse := by
  intro t₁ t₂ hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simp
  | succ d ih =>
      rw [show t₁ + (d + 1) = (t₁ + d) + 1 by omega, runOracleHist_reverse_succ,
        List.take_append_of_le_length (by simp [runOracleHist_length])]
      exact ih

private theorem chron_bit_at (O : Lang) (nextQ : Word → Word) (x c : Word) {i t : Nat} (hi : i < t) :
    (((runOracleHist O nextQ x c t).reverse).drop i).headD false =
      O (nextQ (pairWord (pairWord x c) (runOracleHist O nextQ x c i))) := by
  have htk : ((runOracleHist O nextQ x c t).reverse).take (i + 1) =
      (runOracleHist O nextQ x c i).reverse ++
        [O (nextQ (pairWord (pairWord x c) (runOracleHist O nextQ x c i)))] := by
    rw [runOracleHist_reverse_take O nextQ x c hi, runOracleHist_reverse_succ]
  have hlen : ((runOracleHist O nextQ x c i).reverse).length = i := by simp
  have hdrop : ((((runOracleHist O nextQ x c t).reverse).take (i + 1)).drop i) =
      [O (nextQ (pairWord (pairWord x c) (runOracleHist O nextQ x c i)))] := by
    rw [htk]
    exact List.drop_left' hlen
  have hlen_t : ((runOracleHist O nextQ x c t).reverse).length = t := by simp
  have hhead : (((runOracleHist O nextQ x c t).reverse).drop i).headD false =
      ((((runOracleHist O nextQ x c t).reverse).take (i + 1)).drop i).headD false := by
    have h1 : (((runOracleHist O nextQ x c t).reverse).drop i).take 1 =
        (((runOracleHist O nextQ x c t).reverse).take (i + 1)).drop i := by
      rw [List.drop_take]
      have : i + 1 - i = 1 := by omega
      rw [this]
    cases hd : ((runOracleHist O nextQ x c t).reverse).drop i with
    | nil =>
        have hlen_d : (((runOracleHist O nextQ x c t).reverse).drop i).length = 0 := by rw [hd]; rfl
        rw [List.length_drop, hlen_t] at hlen_d; omega
    | cons b bs =>
        rw [← h1, hd]; rfl
  rw [hhead, hdrop]; rfl

private theorem chron_extractBits_slice (O : Lang) (nextQ : Word → Word) (x c : Word)
    (start m : Nat) (hasExt : Word → Bool)
    (hstep : ∀ bit < m,
      O (nextQ (pairWord (pairWord x c) (runOracleHist O nextQ x c (start + bit)))) =
        hasExt ((((runOracleHist O nextQ x c (start + bit)).reverse).drop start).take bit ++ [true])) :
    (((runOracleHist O nextQ x c (start + m)).reverse).drop start).take m =
      extractBits hasExt m [] := by
  have hgen : ∀ k ≤ m,
      extractBits hasExt (m - k)
        ((((runOracleHist O nextQ x c (start + k)).reverse).drop start).take k) =
      extractBits hasExt m [] := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        rw [← hprev]
        have hsub : m - k = (m - (k + 1)) + 1 := by omega
        rw [hsub, extractBits]
        let pref := (((runOracleHist O nextQ x c (start + k)).reverse).drop start).take k
        have hpref_eq : (((runOracleHist O nextQ x c (start + (k + 1))).reverse).drop start).take (k + 1) =
            pref ++ [hasExt (pref ++ [true])] := by
          have h1 : start + (k + 1) = (start + k) + 1 := by omega
          rw [h1, runOracleHist_reverse_succ]
          have hlen_k : ((runOracleHist O nextQ x c (start + k)).reverse).length = start + k := by simp
          rw [List.drop_append_of_le_length (by omega)]
          have hdrop_len : (((runOracleHist O nextQ x c (start + k)).reverse).drop start).length = k := by
            rw [List.length_drop, hlen_k]; omega
          have htk_k : (((runOracleHist O nextQ x c (start + k)).reverse).drop start).take k =
              ((runOracleHist O nextQ x c (start + k)).reverse).drop start :=
            List.take_of_length_le (le_of_eq hdrop_len)
          have htk_all : ((((runOracleHist O nextQ x c (start + k)).reverse).drop start) ++
              [O (nextQ (pairWord (pairWord x c) (runOracleHist O nextQ x c (start + k))))]).take (k + 1) =
              (((runOracleHist O nextQ x c (start + k)).reverse).drop start) ++
              [O (nextQ (pairWord (pairWord x c) (runOracleHist O nextQ x c (start + k))))] :=
            List.take_of_length_le (by simp [hdrop_len])
          rw [htk_all, hstep k (by omega)]
          simp only [pref, htk_k]
        rw [hpref_eq]
        cases hasExt (pref ++ [true]) <;> rfl
  have hm := hgen m le_rfl
  simpa [Nat.sub_self, extractBits] using hm

private theorem caiOracle_tag0 (V : Lang) (m : PolyExpr) (x : Word) (s : Nat) (zFlat : Word) :
    caiOracle V m (pairWord x (pairWord [] (pairWord (unaryWord s) zFlat))) =
      decide (∃ y : Fin (2 ^ m.eval x.length), ∀ r : Fin s,
        V (pairWord (pairWord x (wordOfFin (m.eval x.length) y))
          ((zFlat.drop (r.val * m.eval x.length)).take (m.eval x.length))) = true) := by
  dsimp only [caiOracle]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [fstWord_pairWord, sndWord_pairWord, unaryWord_length]

private theorem caiOracle_tag1 (V : Lang) (m : PolyExpr) (x : Word) (s k : Nat)
    (zFlat h pref : Word) :
    caiOracle V m (pairWord x (pairWord [true]
      (pairWord (pairWord (unaryWord s) zFlat) (pairWord (unaryWord k) (pairWord h pref))))) =
      decide (∃ y : Fin (2 ^ m.eval x.length),
        (wordOfFin (m.eval x.length) y).take pref.length = pref ∧
        (∀ r : Fin s, V (pairWord (pairWord x (wordOfFin (m.eval x.length) y))
          ((zFlat.drop (r.val * m.eval x.length)).take (m.eval x.length))) = true) ∧
        affineHashIsZero (m.eval x.length) k h (wordOfFin (m.eval x.length) y) = true) := by
  dsimp only [caiOracle]
  have ht0 : (([true] : Word) == []) = false := rfl
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  simp only [ht0, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    unaryWord_length, unaryWord_length]

private theorem caiOracle_tag2 (V : Lang) (m : PolyExpr) (x : Word) (s k : Nat)
    (zFlat h : Word) :
    caiOracle V m (pairWord x (pairWord [false]
      (pairWord (pairWord (unaryWord s) zFlat) (pairWord (unaryWord k) h)))) =
      decide (∃ y₁ y₂ : Fin (2 ^ m.eval x.length), y₁ ≠ y₂ ∧
        (∀ r : Fin s, V (pairWord (pairWord x (wordOfFin (m.eval x.length) y₁))
          ((zFlat.drop (r.val * m.eval x.length)).take (m.eval x.length))) = true) ∧
        (∀ r : Fin s, V (pairWord (pairWord x (wordOfFin (m.eval x.length) y₂))
          ((zFlat.drop (r.val * m.eval x.length)).take (m.eval x.length))) = true) ∧
        affineHashIsZero (m.eval x.length) k h (wordOfFin (m.eval x.length) y₁) = true ∧
        affineHashIsZero (m.eval x.length) k h (wordOfFin (m.eval x.length) y₂) = true) := by
  dsimp only [caiOracle]
  have ht0 : (([false] : Word) == []) = false := rfl
  have ht1 : (([false] : Word) == [true]) = false := rfl
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  simp only [ht0, ht1, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord, unaryWord_length, unaryWord_length]

private theorem caiOracle_tag3 (V : Lang) (m : PolyExpr) (x : Word) (uCnt : Nat)
    (uFlat pref : Word) :
    caiOracle V m (pairWord x (pairWord [true, true]
      (pairWord (pairWord (unaryWord uCnt) uFlat) pref))) =
      decide (∃ z : Fin (2 ^ m.eval x.length),
        (wordOfFin (m.eval x.length) z).take pref.length = pref ∧
        ∀ u : Fin uCnt, V (pairWord (pairWord x
          ((uFlat.drop (u.val * m.eval x.length)).take (m.eval x.length)))
          (wordOfFin (m.eval x.length) z)) = false) := by
  dsimp only [caiOracle]
  have ht0 : (([true, true] : Word) == []) = false := rfl
  have ht1 : (([true, true] : Word) == [true]) = false := rfl
  have ht2 : (([true, true] : Word) == [false]) = false := rfl
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  simp only [ht0, ht1, ht2, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, unaryWord_length]

private theorem div_mod_block {a b d : Nat} (hlt : b < d) :
    (a * d + b) / d = a ∧ (a * d + b) % d = b :=
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le b) hlt
  ⟨by rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, Nat.add_zero],
   by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]⟩

private theorem caiNextQuery_phase0 (m : PolyExpr) (x c hist : Word) (s : Nat)
    (hlen : hist.length = s * qRound (m.eval x.length)) :
    let mN := m.eval x.length
    caiNextQuery m (pairWord (pairWord x c) hist) =
      pairWord x (pairWord [] (pairWord (unaryWord s)
        (gatherChunks hist.reverse (1 + samplesPerRound mN * qSamp mN + 1) (qRound mN) mN s))) := by
  dsimp only [caiNextQuery]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, hlen,
    Nat.mul_div_cancel s (qRound_pos _), Nat.mul_mod_left s _]
  simp

private theorem caiNextQuery_phase2a_even (m : PolyExpr) (x c hist : Word) (s u sl : Nat)
    (hu : u < samplesPerRound (m.eval x.length)) (hsl : sl < sampleSlots (m.eval x.length))
    (hlen : hist.length = s * qRound (m.eval x.length) + 1 + u * qSamp (m.eval x.length) + 2 * sl) :
    let mN := m.eval x.length
    let sc := getSampleCoins mN u (getRoundCoins mN s c)
    caiNextQuery m (pairWord (pairWord x c) hist) =
      pairWord x (pairWord [true] (pairWord (pairWord (unaryWord s)
        (gatherChunks hist.reverse (1 + samplesPerRound mN * qSamp mN + 1) (qRound mN) mN s))
        (pairWord (unaryWord (slotScale mN sl)) (pairWord (getSlotHash mN sl sc) [])))) := by
  have h1u : (u + 1) * qSamp (m.eval x.length) ≤
      samplesPerRound (m.eval x.length) * qSamp (m.eval x.length) := Nat.mul_le_mul_right _ hu
  have h2sl : 2 * sl < qSamp (m.eval x.length) := by unfold qSamp; omega
  have hoff : 1 + u * qSamp (m.eval x.length) + 2 * sl < qRound (m.eval x.length) := by
    unfold qRound; nlinarith
  have hdm := div_mod_block (a := s) hoff; have hdmS := div_mod_block (a := u) h2sl
  have heqA : s * qRound (m.eval x.length) + 1 + u * qSamp (m.eval x.length) + 2 * sl =
      s * qRound (m.eval x.length) + (1 + u * qSamp (m.eval x.length) + 2 * sl) := by omega
  have hne0 : (1 + u * qSamp (m.eval x.length) + 2 * sl == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  have hltP2 : 1 + u * qSamp (m.eval x.length) + 2 * sl <
      1 + samplesPerRound (m.eval x.length) * qSamp (m.eval x.length) := by nlinarith
  have hsub1 : 1 + u * qSamp (m.eval x.length) + 2 * sl - 1 =
      u * qSamp (m.eval x.length) + 2 * sl := by omega
  dsimp only [caiNextQuery]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, hlen]
  simp only [heqA, hdm.1, hdm.2, hne0, Bool.false_eq_true, ↓reduceIte, hltP2, hsub1,
    hdmS.1, hdmS.2, (by omega : 2 * sl < 2 * sampleSlots (m.eval x.length)),
    (by omega : (2 * sl) % 2 = 0), (by omega : (2 * sl) / 2 = sl), beq_self_eq_true]

private theorem caiNextQuery_phase2a_odd (m : PolyExpr) (x c hist : Word) (s u sl : Nat)
    (hu : u < samplesPerRound (m.eval x.length)) (hsl : sl < sampleSlots (m.eval x.length))
    (hlen : hist.length = s * qRound (m.eval x.length) + 1 + u * qSamp (m.eval x.length) + 2 * sl + 1) :
    let mN := m.eval x.length
    let sc := getSampleCoins mN u (getRoundCoins mN s c)
    caiNextQuery m (pairWord (pairWord x c) hist) =
      pairWord x (pairWord [false] (pairWord (pairWord (unaryWord s)
        (gatherChunks hist.reverse (1 + samplesPerRound mN * qSamp mN + 1) (qRound mN) mN s))
        (pairWord (unaryWord (slotScale mN sl)) (getSlotHash mN sl sc)))) := by
  have h1u : (u + 1) * qSamp (m.eval x.length) ≤
      samplesPerRound (m.eval x.length) * qSamp (m.eval x.length) := Nat.mul_le_mul_right _ hu
  have h2sl : 2 * sl + 1 < qSamp (m.eval x.length) := by unfold qSamp; omega
  have hoff : 1 + u * qSamp (m.eval x.length) + (2 * sl + 1) < qRound (m.eval x.length) := by
    unfold qRound; nlinarith
  have hdm := div_mod_block (a := s) hoff; have hdmS := div_mod_block (a := u) h2sl
  have heqA : s * qRound (m.eval x.length) + 1 + u * qSamp (m.eval x.length) + 2 * sl + 1 =
      s * qRound (m.eval x.length) + (1 + u * qSamp (m.eval x.length) + (2 * sl + 1)) := by omega
  have hne0 : (1 + u * qSamp (m.eval x.length) + (2 * sl + 1) == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  have hltP2 : 1 + u * qSamp (m.eval x.length) + (2 * sl + 1) <
      1 + samplesPerRound (m.eval x.length) * qSamp (m.eval x.length) := by nlinarith
  have hsub1 : 1 + u * qSamp (m.eval x.length) + (2 * sl + 1) - 1 =
      u * qSamp (m.eval x.length) + (2 * sl + 1) := by omega
  have hpar1 : ((2 * sl + 1) % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  dsimp only [caiNextQuery]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, hlen]
  simp only [heqA, hdm.1, hdm.2, hne0, Bool.false_eq_true, ↓reduceIte, hltP2, hsub1,
    hdmS.1, hdmS.2, (by omega : 2 * sl + 1 < 2 * sampleSlots (m.eval x.length)),
    hpar1, (by omega : (2 * sl + 1) / 2 = sl)]

private theorem caiNextQuery_phase2b (m : PolyExpr) (x c hist : Word) (s u bit : Nat)
    (hu : u < samplesPerRound (m.eval x.length)) (hbit : bit < m.eval x.length)
    (hlen : hist.length = s * qRound (m.eval x.length) + 1 + u * qSamp (m.eval x.length) +
        2 * sampleSlots (m.eval x.length) + bit) :
    let mN := m.eval x.length
    let sampBase := s * qRound mN + 1 + u * qSamp mN
    let sc := getSampleCoins mN u (getRoundCoins mN s c)
    let slotStar := (findFirstNat (fun sl =>
      (hist.reverse.drop (sampBase + 2 * sl)).headD false &&
      !((hist.reverse.drop (sampBase + 2 * sl + 1)).headD false)) (sampleSlots mN)).2
    caiNextQuery m (pairWord (pairWord x c) hist) =
      pairWord x (pairWord [true] (pairWord (pairWord (unaryWord s)
        (gatherChunks hist.reverse (1 + samplesPerRound mN * qSamp mN + 1) (qRound mN) mN s))
        (pairWord (unaryWord (slotScale mN slotStar)) (pairWord (getSlotHash mN slotStar sc)
          ((hist.reverse.drop (sampBase + 2 * sampleSlots mN)).take bit ++ [true]))))) := by
  have h1u : (u + 1) * qSamp (m.eval x.length) ≤
      samplesPerRound (m.eval x.length) * qSamp (m.eval x.length) := Nat.mul_le_mul_right _ hu
  have hloc : 2 * sampleSlots (m.eval x.length) + bit < qSamp (m.eval x.length) := by
    unfold qSamp; omega
  have hdm := div_mod_block (a := s) (by unfold qRound; nlinarith :
    1 + u * qSamp (m.eval x.length) + (2 * sampleSlots (m.eval x.length) + bit) < qRound (m.eval x.length))
  have hdmS := div_mod_block (a := u) hloc
  have heqA : s * qRound (m.eval x.length) + 1 + u * qSamp (m.eval x.length) +
      2 * sampleSlots (m.eval x.length) + bit =
      s * qRound (m.eval x.length) + (1 + u * qSamp (m.eval x.length) +
        (2 * sampleSlots (m.eval x.length) + bit)) := by omega
  have hne0 : (1 + u * qSamp (m.eval x.length) +
      (2 * sampleSlots (m.eval x.length) + bit) == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  have hltP2 : 1 + u * qSamp (m.eval x.length) + (2 * sampleSlots (m.eval x.length) + bit) <
      1 + samplesPerRound (m.eval x.length) * qSamp (m.eval x.length) := by nlinarith
  have hsub1 : 1 + u * qSamp (m.eval x.length) + (2 * sampleSlots (m.eval x.length) + bit) - 1 =
      u * qSamp (m.eval x.length) + (2 * sampleSlots (m.eval x.length) + bit) := by omega
  have hnotlt : ¬(2 * sampleSlots (m.eval x.length) + bit < 2 * sampleSlots (m.eval x.length)) := by omega
  have hsub : 2 * sampleSlots (m.eval x.length) + bit - 2 * sampleSlots (m.eval x.length) = bit := by omega
  dsimp only [caiNextQuery]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, hlen]
  simp only [heqA, hdm.1, hdm.2, hne0, Bool.false_eq_true, ↓reduceIte, hltP2, hsub1, hdmS.1, hdmS.2,
    hnotlt, hsub]

private theorem caiNextQuery_phase3_0 (m : PolyExpr) (x c hist : Word) (s : Nat)
    (hlen : hist.length = s * qRound (m.eval x.length) + 1 +
      samplesPerRound (m.eval x.length) * qSamp (m.eval x.length)) :
    let mN := m.eval x.length
    let uBase := s * qRound mN + 1 + 2 * sampleSlots mN
    caiNextQuery m (pairWord (pairWord x c) hist) =
      pairWord x (pairWord [true, true] (pairWord (pairWord (unaryWord (samplesPerRound mN))
        (gatherChunks hist.reverse uBase (qSamp mN) mN (samplesPerRound mN))) [])) := by
  have hdm := div_mod_block (a := s) (by unfold qRound; omega :
    1 + samplesPerRound (m.eval x.length) * qSamp (m.eval x.length) < qRound (m.eval x.length))
  have heqA : s * qRound (m.eval x.length) + 1 +
      samplesPerRound (m.eval x.length) * qSamp (m.eval x.length) =
      s * qRound (m.eval x.length) + (1 + samplesPerRound (m.eval x.length) * qSamp (m.eval x.length)) := by omega
  have hne0 : (1 + samplesPerRound (m.eval x.length) * qSamp (m.eval x.length) == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  dsimp only [caiNextQuery]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, hlen]
  simp only [heqA, hdm.1, hdm.2, hne0, Bool.false_eq_true, ↓reduceIte, lt_irrefl, Nat.sub_self,
    beq_self_eq_true]

private theorem caiNextQuery_phase3_bit (m : PolyExpr) (x c hist : Word) (s bit : Nat)
    (hbit : bit < m.eval x.length)
    (hlen : hist.length = s * qRound (m.eval x.length) + 1 +
      samplesPerRound (m.eval x.length) * qSamp (m.eval x.length) + 1 + bit) :
    let mN := m.eval x.length
    let uBase := s * qRound mN + 1 + 2 * sampleSlots mN
    let refBase := s * qRound mN + 1 + samplesPerRound mN * qSamp mN
    caiNextQuery m (pairWord (pairWord x c) hist) =
      pairWord x (pairWord [true, true] (pairWord (pairWord (unaryWord (samplesPerRound mN))
        (gatherChunks hist.reverse uBase (qSamp mN) mN (samplesPerRound mN)))
        ((hist.reverse.drop (refBase + 1)).take bit ++ [true]))) := by
  have hdm := div_mod_block (a := s) (by unfold qRound; omega :
    1 + samplesPerRound (m.eval x.length) * qSamp (m.eval x.length) + (bit + 1) < qRound (m.eval x.length))
  have heqA : s * qRound (m.eval x.length) + 1 +
      samplesPerRound (m.eval x.length) * qSamp (m.eval x.length) + 1 + bit =
      s * qRound (m.eval x.length) +
        (1 + samplesPerRound (m.eval x.length) * qSamp (m.eval x.length) + (bit + 1)) := by omega
  have hne0 : (1 + samplesPerRound (m.eval x.length) * qSamp (m.eval x.length) + (bit + 1) == 0) =
      false := by rw [beq_eq_false_iff_ne]; omega
  have hnotlt : ¬(1 + samplesPerRound (m.eval x.length) * qSamp (m.eval x.length) + (bit + 1) <
      1 + samplesPerRound (m.eval x.length) * qSamp (m.eval x.length)) := by omega
  have hsub : 1 + samplesPerRound (m.eval x.length) * qSamp (m.eval x.length) + (bit + 1) -
      (1 + samplesPerRound (m.eval x.length) * qSamp (m.eval x.length)) = bit + 1 := by omega
  have hneT : (bit + 1 == 0) = false := rfl
  dsimp only [caiNextQuery]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, hlen]
  simp only [heqA, hdm.1, hdm.2, hne0, Bool.false_eq_true, ↓reduceIte, hnotlt, hsub, hneT,
    Nat.add_sub_cancel]

/-- **Exact `ZPP^{NP}` Simulation Theorem (`cai_zppnp_simulates_learnGame`):** The concrete
adaptive `NP`-oracle machine `(caiOracle V m, caiNextQuery m, caiDecideOut m, qTotalPoly m)`
produces the EXACT same `Option Bool` output as
`caiLearnGame (m.eval x.length) (gameMatrix V x (m.eval x.length)) c` on every `(x, c)`. -/
theorem cai_zppnp_simulates_learnGame (V : Lang) (m : PolyExpr) (x c : Word) :
    evalZPPNP (caiOracle V m) (caiNextQuery m) (caiDecideOut m) (qTotalPoly m) x c =
      caiLearnGame (m.eval x.length) (gameMatrix V x (m.eval x.length)) c := by
  let mN := m.eval x.length
  let M := gameMatrix V x mN
  let qS := qSamp mN
  let qR := qRound mN
  let chron : Nat → Word := fun t => (runOracleHist (caiOracle V m) (caiNextQuery m) x c t).reverse
  have hchron_len : ∀ t, (chron t).length = t := fun t => by simp [chron]
  have hchron_take : ∀ {t₁ t₂}, t₁ ≤ t₂ → (chron t₂).take t₁ = chron t₁ :=
    fun h => runOracleHist_reverse_take (caiOracle V m) (caiNextQuery m) x c h
  have hchron_slice : ∀ {a len t₁ t₂}, a + len ≤ t₁ → t₁ ≤ t₂ →
      ((chron t₂).drop a).take len = ((chron t₁).drop a).take len := by
    intro a len t₁ t₂ h1 h2
    have hmin : min len (t₁ - a) = len := Nat.min_eq_left (by omega)
    calc ((chron t₂).drop a).take len = (((chron t₂).take t₁).drop a).take len := by
          rw [List.drop_take, List.take_take, hmin]
      _ = ((chron t₁).drop a).take len := by rw [hchron_take h2]
  have hchron_head : ∀ {i t₁ t₂}, i < t₁ → t₁ ≤ t₂ →
      ((chron t₂).drop i).headD false = ((chron t₁).drop i).headD false := by
    intro i t₁ t₂ hi h12
    have h1 := hchron_slice (a := i) (len := 1) (by omega) h12
    cases hd2 : (chron t₂).drop i with
    | nil => have h := congrArg List.length hd2; simp [List.length_drop, hchron_len] at h; omega
    | cons b2 bs2 =>
        cases hd1 : (chron t₁).drop i with
        | nil => have h := congrArg List.length hd1; simp [List.length_drop, hchron_len] at h; omega
        | cons b1 bs1 =>
            rw [hd2, hd1] at h1
            simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at h1
            simp [h1]
  let zBase := 1 + samplesPerRound mN * qS + 1
  let RoundInv (s : Nat) : Prop :=
    (∀ r < s, ∃ z : Fin (2 ^ mN), z ∈ (caiLearnStep mN M c s).1 ∧
      ((chron (s * qR)).drop (zBase + r * qR)).take mN = wordOfFin mN z) ∧
    (∀ z ∈ (caiLearnStep mN M c s).1, ∃ r < s,
      ((chron (s * qR)).drop (zBase + r * qR)).take mN = wordOfFin mN z) ∧
    (∀ r < s,
      ((chron (s * qR)).drop (r * qR)).headD false =
        decide ((Surv M (caiLearnStep mN M c r).1).Nonempty) ∧
      ((chron (s * qR)).drop (r * qR + (1 + samplesPerRound mN * qS))).headD false =
        decide (∃ z : Fin (2 ^ mN),
          ∀ y ∈ roundSamples mN (Surv M (caiLearnStep mN M c r).1) (getRoundCoins mN r c),
            M y z = false))
  have hRoundInv : ∀ s : Nat, RoundInv s := by
    intro s
    induction s with
    | zero => exact ⟨fun _ hr => by omega, fun _ hz => by simp [caiLearnStep] at hz, fun _ hr => by omega⟩
    | succ s ih =>
        rcases ih with ⟨ih_in, ih_out, ih_flags⟩
        let Zs := (caiLearnStep mN M c s).1
        let Ss := Surv M Zs
        let rc := getRoundCoins mN s c
        have hzFlat_surv : ∀ (t : Nat) (ht : s * qR ≤ t) (y : Fin (2 ^ mN)),
            (∀ r : Fin s, V (pairWord (pairWord x (wordOfFin mN y))
              (((gatherChunks (chron t) zBase qR mN s).drop (r.val * mN)).take mN)) = true) ↔
            y ∈ Ss := by
          intro t ht y
          have hbd_r : ∀ r < s, zBase + r * qR + mN ≤ (chron t).length := by
            intro r hr; rw [hchron_len]
            have h1 : (r + 1) * qR ≤ s * qR := Nat.mul_le_mul_right qR hr
            have h2 : zBase + r * qR + mN = (r + 1) * qR := by simp only [zBase, qR, qRound]; ring
            omega
          have hslice_eq : ∀ r : Fin s,
              ((gatherChunks (chron t) zBase qR mN s).drop (r.val * mN)).take mN =
                ((chron (s * qR)).drop (zBase + r.val * qR)).take mN := by
            intro r
            rw [gatherChunks_slice (chron t) zBase qR mN s r.val r.isLt hbd_r]
            have h1 : (r.val + 1) * qR ≤ s * qR := Nat.mul_le_mul_right qR r.isLt
            have h2 : zBase + r.val * qR + mN = (r.val + 1) * qR := by simp only [zBase, qR, qRound]; ring
            exact hchron_slice (by omega) ht
          simp only [Ss, Surv, Finset.mem_filter, Finset.mem_univ, true_and, M, gameMatrix]
          exact ⟨fun hall z hz => let ⟨r, hr, heq⟩ := ih_out z hz; by simpa [hslice_eq ⟨r, hr⟩, heq] using hall ⟨r, hr⟩,
            fun hall r => let ⟨z, hz, heq⟩ := ih_in r.val r.isLt; by simpa [hslice_eq r, heq] using hall z hz⟩
        have haEmpty_s :
            caiOracle V m (caiNextQuery m (pairWord (pairWord x c)
              (runOracleHist (caiOracle V m) (caiNextQuery m) x c (s * qR)))) =
              decide Ss.Nonempty := by
          rw [caiNextQuery_phase0 m x c _ s (runOracleHist_length _ _ x c (s * qR)), caiOracle_tag0,
            Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          exact ⟨fun ⟨y, hy⟩ => ⟨y, (hzFlat_surv (s * qR) le_rfl y).mp hy⟩,
            fun ⟨y, hy⟩ => ⟨y, (hzFlat_surv (s * qR) le_rfl y).mpr hy⟩⟩
        have hsample_eq : ∀ u < samplesPerRound mN,
            let sampBase := s * qR + 1 + u * qS
            ((chron (sampBase + qS)).drop (sampBase + 2 * sampleSlots mN)).take mN =
              wordOfFin mN (descendSample mN Ss (getSampleCoins mN u rc)) := by
          intro u hu
          let sampBase := s * qR + 1 + u * qS
          let sc := getSampleCoins mN u rc
          have hslot_iso : ∀ sl < sampleSlots mN,
              (((chron (sampBase + 2 * sampleSlots mN)).drop (sampBase + 2 * sl)).headD false &&
                !(((chron (sampBase + 2 * sampleSlots mN)).drop (sampBase + 2 * sl + 1)).headD false)) =
              isolatesSome mN (slotScale mN sl) Ss (getSlotHash mN sl sc) := by
            intro sl hsl
            rw [chron_bit_at _ _ x c (by omega : sampBase + 2 * sl < sampBase + 2 * sampleSlots mN),
              chron_bit_at _ _ x c (by omega : sampBase + 2 * sl + 1 < sampBase + 2 * sampleSlots mN)]
            have hhit : caiOracle V m (caiNextQuery m (pairWord (pairWord x c)
                (runOracleHist (caiOracle V m) (caiNextQuery m) x c (sampBase + 2 * sl)))) =
                decide (∃ y ∈ Ss,
                  affineHashIsZero mN (slotScale mN sl) (getSlotHash mN sl sc) (wordOfFin mN y) = true) := by
              rw [caiNextQuery_phase2a_even m x c _ s u sl hu hsl (runOracleHist_length _ _ x c _),
                caiOracle_tag1, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
              exact ⟨fun ⟨y, _, hsurv, hhash⟩ =>
                  ⟨y, (hzFlat_surv (sampBase + 2 * sl) (by omega) y).mp hsurv, hhash⟩,
                fun ⟨y, hyS, hhash⟩ =>
                  ⟨y, by simp, (hzFlat_surv (sampBase + 2 * sl) (by omega) y).mpr hyS, hhash⟩⟩
            have htwo : caiOracle V m (caiNextQuery m (pairWord (pairWord x c)
                (runOracleHist (caiOracle V m) (caiNextQuery m) x c (sampBase + 2 * sl + 1)))) =
                decide (∃ y₁ y₂ : Fin (2 ^ mN), y₁ ≠ y₂ ∧ y₁ ∈ Ss ∧ y₂ ∈ Ss ∧
                  affineHashIsZero mN (slotScale mN sl) (getSlotHash mN sl sc) (wordOfFin mN y₁) = true ∧
                  affineHashIsZero mN (slotScale mN sl) (getSlotHash mN sl sc) (wordOfFin mN y₂) = true) := by
              rw [caiNextQuery_phase2a_odd m x c _ s u sl hu hsl (runOracleHist_length _ _ x c _),
                caiOracle_tag2, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
              exact ⟨fun ⟨y₁, y₂, hne, hs1, hs2, hh1, hh2⟩ =>
                  ⟨y₁, y₂, hne, (hzFlat_surv (sampBase + 2 * sl + 1) (by omega) y₁).mp hs1,
                    (hzFlat_surv (sampBase + 2 * sl + 1) (by omega) y₂).mp hs2, hh1, hh2⟩,
                fun ⟨y₁, y₂, hne, hs1, hs2, hh1, hh2⟩ =>
                  ⟨y₁, y₂, hne, (hzFlat_surv (sampBase + 2 * sl + 1) (by omega) y₁).mpr hs1,
                    (hzFlat_surv (sampBase + 2 * sl + 1) (by omega) y₂).mpr hs2, hh1, hh2⟩⟩
            rw [hhit, htwo, Bool.eq_iff_iff]
            simp only [isolatesSome, isolatesIn, isolatesAt, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_true_eq, decide_eq_false_iff_not]
            constructor
            · rintro ⟨⟨y, hyS, hhy⟩, hnot2⟩
              refine ⟨y, hyS, ⟨hyS, hhy, fun y' hy' hne => ?_⟩⟩
              cases hhy' : affineHashIsZero mN (slotScale mN sl) (getSlotHash mN sl sc) (wordOfFin mN y') with
              | false => rfl
              | true => exact absurd ⟨y', y, hne, hy', hyS, hhy', hhy⟩ hnot2
            · rintro ⟨y, _, ⟨hyS, hhy, huniq⟩⟩
              refine ⟨⟨y, hyS, hhy⟩, fun ⟨y₁, y₂, hne, hs1, hs2, hh1, hh2⟩ => ?_⟩
              by_cases h1 : y₁ = y
              · subst h1; have hf := huniq y₂ hs2 (Ne.symm hne); rw [hh2] at hf; cases hf
              · have hf := huniq y₁ hs1 h1; rw [hh1] at hf; cases hf
          let slotStar := (firstIsolatingSlot mN Ss sc).getD 0
          have hslotStar_eq : ∀ bit < mN,
              (findFirstNat (fun sl =>
                ((chron (sampBase + 2 * sampleSlots mN + bit)).drop (sampBase + 2 * sl)).headD false &&
                !(((chron (sampBase + 2 * sampleSlots mN + bit)).drop (sampBase + 2 * sl + 1)).headD false))
                (sampleSlots mN)).2 = slotStar := by
            intro bit _
            rw [findFirstNat_eq_find?]
            have hpred_eq :
                (List.range (sampleSlots mN)).find? (fun sl =>
                  ((chron (sampBase + 2 * sampleSlots mN + bit)).drop (sampBase + 2 * sl)).headD false &&
                  !(((chron (sampBase + 2 * sampleSlots mN + bit)).drop (sampBase + 2 * sl + 1)).headD false)) =
                firstIsolatingSlot mN Ss sc := by
              unfold firstIsolatingSlot
              have hcongr : ∀ sl ∈ List.range (sampleSlots mN),
                  (((chron (sampBase + 2 * sampleSlots mN + bit)).drop (sampBase + 2 * sl)).headD false &&
                    !(((chron (sampBase + 2 * sampleSlots mN + bit)).drop (sampBase + 2 * sl + 1)).headD false)) =
                  isolatesSome mN (slotScale mN sl) Ss (getSlotHash mN sl sc) := by
                intro sl hsl; rw [List.mem_range] at hsl
                rw [hchron_head (i := sampBase + 2 * sl) (t₁ := sampBase + 2 * sampleSlots mN)
                      (by omega) (by omega),
                  hchron_head (i := sampBase + 2 * sl + 1) (t₁ := sampBase + 2 * sampleSlots mN)
                      (by omega) (by omega)]
                exact hslot_iso sl hsl
              generalize List.range (sampleSlots mN) = L at hcongr ⊢
              induction L with
              | nil => rfl
              | cons a as ihL =>
                  simp only [List.find?_cons, hcongr a (by simp)]
                  cases isolatesSome mN (slotScale mN a) Ss (getSlotHash mN a sc) with
                  | true => rfl
                  | false => exact ihL (fun sl hsl => hcongr sl (by simp [hsl]))
            rw [hpred_eq]
            cases hfs : firstIsolatingSlot mN Ss sc <;> simp [slotStar, hfs]
          have hqS_eq : sampBase + qS = (sampBase + 2 * sampleSlots mN) + mN := by
            simp only [qS, qSamp]; omega
          dsimp only
          change ((chron (sampBase + qS)).drop (sampBase + 2 * sampleSlots mN)).take mN = _
          rw [hqS_eq]
          let hasExtY : Word → Bool := fun pref =>
            decide (∃ y ∈ Ss, (wordOfFin mN y).take pref.length = pref ∧
              affineHashIsZero mN (slotScale mN slotStar) (getSlotHash mN slotStar sc) (wordOfFin mN y) = true)
          have hbits :
              (((chron ((sampBase + 2 * sampleSlots mN) + mN)).drop (sampBase + 2 * sampleSlots mN)).take mN) =
                extractBits hasExtY mN [] := by
            refine chron_extractBits_slice _ _ x c (sampBase + 2 * sampleSlots mN) mN hasExtY fun bit hbit => ?_
            rw [caiNextQuery_phase2b m x c _ s u bit hu hbit (runOracleHist_length _ _ x c _), caiOracle_tag1]
            have hstar := hslotStar_eq bit hbit
            simp only [chron, sampBase] at hstar
            rw [hstar, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
            exact ⟨fun ⟨y, hpref, hsurv, hhash⟩ =>
                ⟨y, (hzFlat_surv (sampBase + 2 * sampleSlots mN + bit) (by omega) y).mp hsurv, hpref, hhash⟩,
              fun ⟨y, hyS, hpref, hhash⟩ =>
                ⟨y, hpref, (hzFlat_surv (sampBase + 2 * sampleSlots mN + bit) (by omega) y).mpr hyS, hhash⟩⟩
          rw [hbits]; symm; exact wordOfFin_finOfWord mN _ (by rw [extractBits_length]; simp)
        let refBase := s * qR + 1 + samplesPerRound mN * qS
        let uBase := s * qR + 1 + 2 * sampleSlots mN
        let Us := roundSamples mN Ss rc
        have huFlat_spec : ∀ (t : Nat) (ht : refBase ≤ t) (z : Fin (2 ^ mN)),
            (∀ u : Fin (samplesPerRound mN),
              V (pairWord (pairWord x (((gatherChunks (chron t) uBase qS mN (samplesPerRound mN)).drop
                (u.val * mN)).take mN)) (wordOfFin mN z)) = false) ↔
            ∀ y ∈ Us, M y z = false := by
          intro t ht z
          have hbd_u : ∀ u < samplesPerRound mN, uBase + u * qS + mN ≤ (chron t).length := by
            intro u hu; rw [hchron_len]
            have h1 : (u + 1) * qS ≤ samplesPerRound mN * qS := Nat.mul_le_mul_right qS hu
            have h2 : uBase + u * qS + mN = s * qR + 1 + (u + 1) * qS := by simp only [uBase, qS, qSamp]; ring
            omega
          have hslice_u : ∀ u : Fin (samplesPerRound mN),
              ((gatherChunks (chron t) uBase qS mN (samplesPerRound mN)).drop (u.val * mN)).take mN =
                wordOfFin mN (descendSample mN Ss (getSampleCoins mN u.val rc)) := by
            intro u
            rw [gatherChunks_slice (chron t) uBase qS mN (samplesPerRound mN) u.val u.isLt hbd_u]
            have h1 : (u.val + 1) * qS ≤ samplesPerRound mN * qS := Nat.mul_le_mul_right qS u.isLt
            have h2 : uBase + u.val * qS + mN = (s * qR + 1 + u.val * qS) + qS := by
              simp only [uBase, qS, qSamp]; ring
            have h3 : uBase + u.val * qS = (s * qR + 1 + u.val * qS) + 2 * sampleSlots mN := by
              simp only [uBase]; ring
            have h4 : (s * qR + 1 + u.val * qS) + qS ≤ t := by
              have hrb : refBase = s * qR + 1 + samplesPerRound mN * qS := rfl; nlinarith
            rw [hchron_slice (t₁ := (s * qR + 1 + u.val * qS) + qS) (by omega) h4, h3]
            exact hsample_eq u.val u.isLt
          simp only [Us, roundSamples, List.mem_map, List.mem_range, M, gameMatrix]
          exact ⟨fun hall y ⟨u, hu, heq⟩ => by rw [← heq]; simpa [hslice_u ⟨u, hu⟩] using hall ⟨u, hu⟩,
            fun hall u => by rw [hslice_u u]; exact hall _ ⟨u.val, u.isLt, rfl⟩⟩
        have haRef_s :
            caiOracle V m (caiNextQuery m (pairWord (pairWord x c)
              (runOracleHist (caiOracle V m) (caiNextQuery m) x c refBase))) =
              decide (∃ z : Fin (2 ^ mN), ∀ y ∈ Us, M y z = false) := by
          rw [caiNextQuery_phase3_0 m x c _ s (runOracleHist_length _ _ x c refBase), caiOracle_tag3,
            Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          exact ⟨fun ⟨z, _, href⟩ => ⟨z, (huFlat_spec refBase le_rfl z).mp href⟩,
            fun ⟨z, href⟩ => ⟨z, by simp, (huFlat_spec refBase le_rfl z).mpr href⟩⟩
        have hzNext_eq :
            ((chron ((s + 1) * qR)).drop (zBase + s * qR)).take mN =
              wordOfFin mN (lexFirstRefuter mN M Us) := by
          have hstart : zBase + s * qR = refBase + 1 := by simp only [zBase, refBase]; ring
          have hend : (s + 1) * qR = (refBase + 1) + mN := by simp only [refBase, qR, qRound]; ring
          rw [hstart, hend]
          let hasExtZ : Word → Bool := fun pref =>
            decide (∃ z : Fin (2 ^ mN), (wordOfFin mN z).take pref.length = pref ∧
              ∀ y ∈ Us, M y z = false)
          have hbits :
              (((chron ((refBase + 1) + mN)).drop (refBase + 1)).take mN) =
                extractBits hasExtZ mN [] := by
            refine chron_extractBits_slice _ _ x c (refBase + 1) mN hasExtZ fun bit hbit => ?_
            rw [caiNextQuery_phase3_bit m x c _ s bit hbit (runOracleHist_length _ _ x c _),
              caiOracle_tag3, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
            exact ⟨fun ⟨z, hpref, href⟩ => ⟨z, hpref, (huFlat_spec (refBase + 1 + bit) (by omega) z).mp href⟩,
              fun ⟨z, hpref, href⟩ => ⟨z, hpref, (huFlat_spec (refBase + 1 + bit) (by omega) z).mpr href⟩⟩
          rw [hbits]; symm; exact wordOfFin_finOfWord mN _ (by rw [extractBits_length]; simp)
        have hs_le : s * qR ≤ (s + 1) * qR := Nat.mul_le_mul_right qR (Nat.le_succ s)
        refine ⟨?_, ?_, ?_⟩
        · intro r hr
          by_cases hlt : r < s
          · rcases ih_in r hlt with ⟨z, hz, heq⟩
            have h1 : (r + 1) * qR ≤ s * qR := Nat.mul_le_mul_right qR hlt
            have h2 : zBase + r * qR + mN = (r + 1) * qR := by simp only [zBase, qR, qRound]; ring
            exact ⟨z, List.mem_cons_of_mem _ hz, by rw [hchron_slice (by omega) hs_le, heq]⟩
          · have hreq : r = s := by omega
            subst r; exact ⟨lexFirstRefuter mN M Us, List.mem_cons_self, hzNext_eq⟩
        · intro z hz
          simp only [caiLearnStep, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact ⟨s, Nat.lt_succ_self s, hzNext_eq⟩
          · rcases ih_out z hz' with ⟨r, hr, heq⟩
            have h1 : (r + 1) * qR ≤ s * qR := Nat.mul_le_mul_right qR hr
            have h2 : zBase + r * qR + mN = (r + 1) * qR := by simp only [zBase, qR, qRound]; ring
            exact ⟨r, Nat.lt_succ_of_lt hr, by rw [hchron_slice (by omega) hs_le, heq]⟩
        · intro r hr
          by_cases hlt : r < s
          · rcases ih_flags r hlt with ⟨h1, h2⟩
            have hle : (r + 1) * qR ≤ s * qR := Nat.mul_le_mul_right qR hlt
            have hqpos : 0 < qR := qRound_pos mN
            have hlt1 : 1 + samplesPerRound mN * qS < qR := by simp only [qR, qRound, qS]; omega
            exact ⟨by rw [hchron_head (by nlinarith) hs_le, h1],
              by rw [hchron_head (by nlinarith) hs_le, h2]⟩
          · have hreq : r = s := by omega
            subst r
            have hlt0 : s * qR < (s + 1) * qR := by have := qRound_pos mN; nlinarith
            have hlt1 : refBase < (s + 1) * qR := by
              have hrb : refBase = s * qR + 1 + samplesPerRound mN * qS := rfl
              have hqr : qR = 1 + samplesPerRound mN * qS + 1 + mN := rfl; nlinarith
            exact ⟨by rw [chron_bit_at _ _ x c hlt0, haEmpty_s],
              by rw [show s * qR + (1 + samplesPerRound mN * qS) = refBase by simp only [refBase]; omega,
                chron_bit_at _ _ x c hlt1, haRef_s]⟩
  have hflags := (hRoundInv (totalRounds mN)).2.2
  have hlearn_eq : ∀ k ≤ totalRounds mN,
      let ch := chron (totalRounds mN * qR)
      let refOff := 1 + samplesPerRound mN * qS
      let res := findFirstNat (fun s =>
        !((ch.drop (s * qR)).headD false) || !((ch.drop (s * qR + refOff)).headD false)) k
      decodeOptBool (if !res.1 then []
        else if !((ch.drop (res.2 * qR)).headD false) then [false] else [true]) =
      (caiLearnStep mN M c k).2 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        simp only [findFirstNat, caiLearnStep]
        cases hprevF : (findFirstNat (fun s =>
            !(((chron (totalRounds mN * qR)).drop (s * qR)).headD false) ||
            !(((chron (totalRounds mN * qR)).drop (s * qR + (1 + samplesPerRound mN * qS))).headD false)) k) with
        | mk flg best =>
            cases flg with
            | true =>
                simp only [hprevF, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hprev ⊢
                rw [← hprev]
                cases ((chron (totalRounds mN * qR)).drop (best * qR)).headD false <;> rfl
            | false =>
                simp only [hprevF, ↓reduceIte, Bool.not_false, Bool.false_eq_true] at hprev ⊢
                rw [← hprev]
                rcases hflags k (by omega) with ⟨hemp, href⟩
                by_cases hE : Surv M (caiLearnStep mN M c k).1 = ∅
                · have h1 : ((chron (totalRounds mN * qR)).drop (k * qR)).headD false = false :=
                    hemp.trans (decide_eq_false (by rw [Finset.not_nonempty_iff_eq_empty]; exact hE))
                  simp only [h1, Bool.not_false, Bool.true_or, ↓reduceIte, Bool.not_true,
                    Bool.false_eq_true, hE, decodeOptBool]
                · have h1 : ((chron (totalRounds mN * qR)).drop (k * qR)).headD false = true :=
                    hemp.trans (decide_eq_true (Finset.nonempty_iff_ne_empty.mpr hE))
                  by_cases hR : ∃ z : Fin (2 ^ mN),
                      ∀ y ∈ roundSamples mN (Surv M (caiLearnStep mN M c k).1) (getRoundCoins mN k c),
                        M y z = false
                  · have h2 : ((chron (totalRounds mN * qR)).drop
                        (k * qR + (1 + samplesPerRound mN * qS))).headD false = true :=
                      href.trans (decide_eq_true hR)
                    simp only [h1, h2, Bool.not_true, Bool.not_false, Bool.false_or,
                      Bool.false_eq_true, ↓reduceIte, hE, hR, not_true_eq_false, decodeOptBool]
                  · have h2 : ((chron (totalRounds mN * qR)).drop
                        (k * qR + (1 + samplesPerRound mN * qS))).headD false = false :=
                      href.trans (decide_eq_false hR)
                    simp only [h1, h2, Bool.not_true, Bool.not_false, Bool.false_or,
                      Bool.false_eq_true, ↓reduceIte, hE, hR, not_false_eq_true, decodeOptBool]
  have hfin := hlearn_eq (totalRounds mN) le_rfl
  simpa [evalZPPNP, caiDecideOut, caiLearnGame, qTotalPoly_eval, qTotal, chron, mN, M, qR, qS,
    fstWord_pairWord, sndWord_pairWord] using hfin

end PNP.Cai01IterativeGameLearningCore
