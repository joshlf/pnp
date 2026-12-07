/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.BKS95FrequencyAndVerboseCore
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Card

/-!
# Trakhtenbrot Majority Dichotomy and Unconditional `PF(n - 1, n) \ P` Separation (BKS 1995)

This module proves the two foundational computability and complexity separation theorems underlying
Richard Beigel, Martin Kummer, and Frank Stephan (1995), *"Approximable Sets"*, *Information and
Computation* **120**(2):304–314 (`doi:10.1006/inco.1995.1115`; conference version in *Proc. 9th
IEEE Structure in Complexity Theory Conference (SCT '94)*, pp. 12–23,
`doi:10.1109/sct.1994.315822`), together with the classical Trakhtenbrot (1963) majority-threshold
decidability theorem:

1. **Exact `2 * m > n` Hamming-Diameter Bound (`bks95_hamming_diameter_le_2e`):** Whenever
   `2 * m > n` and `m ≤ n`, any two languages `v, w : Word → Bool` consistent with the same
   `(m, n)`-frequency approximator `f` disagree on at most `2 * (n - m)` strings across all of
   `Word`. By finite-diameter isolation in Cantor space (`cantor_finite_diameter_isolates_point`)
   and König's Lemma on the consistency tree, every language in `PF(m, n)` with `2 * m > n` is
   computable (`bks95_majority_freq_recursive`).
2. **Exact `2 * m ≤ n` Undecidable Converse (`bks95_half_freq_undecidable`):** Every left cut
   `leftCut α` of an infinite binary sequence `α : Nat → Bool` is `P`-selective (via polynomial-time
   lexicographic comparison `lexLe`), belongs to `PF(m, n)` for all `2 * m ≤ n`, and maps
   `α ↦ leftCut α` injectively. An explicit diagonalization over `Nat.Partrec.Code` exhibits an
   undecidable left cut in `PF(m, n)` for every `2 * m ≤ n`, establishing `m / n = 1 / 2` as the
   exact computability phase transition (`bks95_trakhtenbrot_phase_transition`).
3. **Unconditional `P ⊊ PF(n - 1, n)` Tower-Padding Separation
   (`bks95_freq_n_minus_1_strictly_contains_P`):** Constructs a single tower-padded diagonal language
   `towerDiagLang` using the repository's physical universal clocked `BinaryMachine` simulator
   `evalBMCodeBounded` (`PNP.HeytingFPBinaryBridge`), proving unconditionally that
   `¬ InP towerDiagLang` while `InPFreq (n - 1) n towerDiagLang` holds for every `n ≥ 2`. In
   particular, for every `n ≥ 3` (where `2 * (n - 1) > n`), Trakhtenbrot decidability holds yet
   `PF(n - 1, n)` strictly contains `P`.
-/

set_option autoImplicit false

namespace PNP.BKS95TrakhtenbrotDichotomyAndCollapseCore

open PNP.BKS95FrequencyAndVerboseCore
open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord unpairWord_pairWord
  pairWord_inj fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_id core_const core_consBit core_headBit
  core_tailW core_isNil core_fst core_snd core_comp core_consBit_of core_tailW_of core_isNil_of
  core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool
  core_loopBits_bounded corePolyTimeFn_iff_bmPolyTimeFn encBMProg evalBMCodeBounded
  evalBMCodeBounded_eq core_evalBMCodeBounded evalTransducer haltWordOutput isHaltConfig
  tapeWord)

/-! ## Section 1: Exact `2 * m > n` Hamming-Diameter Bound and Cantor Isolation -/

/-- Helper: Hamming distance between two equal-length words bounds below the count of indices where
two `Fin n`-indexed bit-vectors differ. -/
private theorem listHammingDist_ofFn_eq_card {n : Nat} (a b : Fin n → Bool) :
    listHammingDist (List.ofFn a) (List.ofFn b) =
      (Finset.univ.filter (fun i : Fin n => a i ≠ b i)).card := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      simp only [List.ofFn_succ, listHammingDist]
      rw [ih (fun i => a i.succ) (fun i => b i.succ)]
      have hcard : (Finset.univ.filter (fun i : Fin (n + 1) => a i ≠ b i)).card =
          (if a 0 = b 0 then 0 else 1) +
            (Finset.univ.filter (fun i : Fin n => a i.succ ≠ b i.succ)).card := by
        have hsplit : Finset.univ.filter (fun i : Fin (n + 1) => a i ≠ b i) =
            (if a 0 ≠ b 0 then {(0 : Fin (n + 1))} else ∅) ∪
              (Finset.univ.filter (fun i : Fin n => a i.succ ≠ b i.succ)).map
                ⟨Fin.succ, Fin.succ_injective n⟩ := by
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · by_cases h0 : a 0 = b 0 <;> simp [h0]
          · by_cases h0 : a 0 = b 0 <;> simp [h0]
        rw [hsplit, Finset.card_union_of_disjoint]
        · rw [Finset.card_map]
          by_cases h0 : a 0 = b 0 <;> simp [h0]
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          by_cases h0 : a 0 = b 0
          · simp [h0] at hx1
          · have hx0 : x = 0 := by
              have hne : a 0 ≠ b 0 := h0
              simpa [hne] using hx1
            subst hx0
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk] at hx2
            rcases hx2 with ⟨j, _, hj⟩
            exact Fin.succ_ne_zero j hj
      exact hcard.symm

/-- Helper: every list of exact length `n` equals `List.ofFn (fun i : Fin n => out[i])`. -/
private theorem eq_ofFn_get {n : Nat} {out : Word} (hout : out.length = n) :
    out = List.ofFn (fun i : Fin n => out[i.val]'(by omega)) := by
  apply List.ext_getElem (by simp [hout])
  intro i hi1 _
  simp

/-- **Flagship Theorem 1a (`bks95_hamming_diameter_le_2e`):**
Whenever `2 * m > n` and `m ≤ n`, any two languages `v, w : Word → Bool` that are both consistent
with the same `(m, n)`-frequency approximator `f` disagree on at most `2 * (n - m)` binary words
across all of `Word`. -/
theorem bks95_hamming_diameter_le_2e {f : Word → Word} {m n : Nat}
    (hmn : m ≤ n) (hmaj : n < 2 * m) {v w : Word → Bool}
    (hv : FreqConsistent f m n v) (hw : FreqConsistent f m n w) :
    ∃ F : Finset Word, F.card ≤ 2 * (n - m) ∧ ∀ x : Word, v x ≠ w x → x ∈ F := by
  set e := n - m
  have h2e_lt : 2 * e < n := by omega
  have hno_big : ∀ S : Finset Word, (∀ x ∈ S, v x ≠ w x) → S.card ≤ 2 * e := by
    intro S hS
    by_contra hgt
    have hge : 2 * e + 1 ≤ S.card := by omega
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hge
    let tList : List Word := T.toList
    have htLen : tList.length = 2 * e + 1 := by simp [tList, hTcard]
    have htNodup : tList.Nodup := T.nodup_toList
    let baseLen : Nat := (tList.foldl (fun acc u => max acc u.length) 0) + 1
    let xs : Fin n → Word := fun i =>
      if hi : i.val < 2 * e + 1 then
        tList[i.val]'(by omega)
      else
        List.replicate (baseLen + i.val) false
    have hmem_le : ∀ (j : Nat) (hj : j < tList.length), tList[j].length < baseLen := by
      intro j hj
      have hmem : tList[j] ∈ tList := List.getElem_mem hj
      have hpad : tList[j].length < (freshWord tList).length := freshWord_length_gt hmem
      simpa [freshWord, baseLen] using hpad
    have hdist : PairwiseDistinct xs := by
      intro i j hij
      by_cases hi : i.val < 2 * e + 1 <;> by_cases hj : j.val < 2 * e + 1
      · simp only [xs, hi, hj, ↓reduceDIte] at hij
        have heq_idx := (List.Nodup.getElem_inj_iff htNodup).mp hij
        exact Fin.ext heq_idx
      · exfalso
        simp only [xs, hi, hj, ↓reduceDIte] at hij
        have hlen := congrArg List.length hij
        have hlt := hmem_le i.val (by omega)
        simp only [List.length_replicate] at hlen
        omega
      · exfalso
        simp only [xs, hi, hj, ↓reduceDIte] at hij
        have hlen := congrArg List.length hij
        have hlt := hmem_le j.val (by omega)
        simp only [List.length_replicate] at hlen
        omega
      · simp only [xs, hi, hj, ↓reduceDIte] at hij
        have hlen := congrArg List.length hij
        simp only [List.length_replicate] at hlen
        exact Fin.ext (by omega)
    have hfv := hv xs hdist
    have hfw := hw xs hdist
    set out := f (encodeTuple (List.ofFn xs))
    have hout_len : out.length = n := hfv.1
    have hdv : listHammingDist out (charVec v xs) ≤ e := by
      have hsum := listHammingDist_add_agree (u := out) (v := charVec v xs) (by simp [hout_len])
      have hagree := hfv.2
      omega
    have hdw : listHammingDist out (charVec w xs) ≤ e := by
      have hsum := listHammingDist_add_agree (u := out) (v := charVec w xs) (by simp [hout_len])
      have hagree := hfw.2
      omega
    have htri := listHammingDist_triangle (u := charVec v xs) (v := out) (w := charVec w xs)
      (by simp [hout_len]) (by simp [hout_len])
    rw [listHammingDist_symm (charVec v xs) out] at htri
    have hdist_vw : listHammingDist (charVec v xs) (charVec w xs) ≥ 2 * e + 1 := by
      unfold charVec
      rw [listHammingDist_ofFn_eq_card]
      let sub : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < 2 * e + 1)
      have hsub_le : sub ⊆ Finset.univ.filter (fun i : Fin n => v (xs i) ≠ w (xs i)) := by
        intro i hi
        simp only [sub, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simp only [xs, hi, ↓reduceDIte]
        have hmemT : tList[i.val]'(by omega) ∈ T :=
          Finset.mem_toList.mp (List.getElem_mem (by rw [htLen]; omega))
        exact hS _ (hTS hmemT)
      have hsub_card : sub.card = 2 * e + 1 := by
        let emb : Fin (2 * e + 1) ↪ Fin n :=
          ⟨fun k => ⟨k.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hsub_eq : sub = Finset.univ.map emb := by
          ext i
          simp only [sub, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
          constructor
          · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
          · rintro ⟨k, rfl⟩; exact k.isLt
        rw [hsub_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hle := Finset.card_le_card hsub_le
      omega
    omega
  -- Since every finite subset of `{x | v x ≠ w x}` has size `≤ 2 * e`, pick a maximal one!
  have hex_max : ∃ k ≤ 2 * e,
      (∃ F : Finset Word, F.card = k ∧ ∀ x ∈ F, v x ≠ w x) ∧
      (∀ k', k < k' → ¬ ∃ F : Finset Word, F.card = k' ∧ ∀ x ∈ F, v x ≠ w x) := by
    let P : Nat → Prop := fun k => ∃ F : Finset Word, F.card = k ∧ ∀ x ∈ F, v x ≠ w x
    have hP0 : P 0 := ⟨∅, rfl, fun _ h => by cases h⟩
    have hbound : ∀ k, P k → k ≤ 2 * e := by
      rintro k ⟨F, rfl, hF⟩
      exact hno_big F hF
    -- Find largest `k ≤ 2 * e` satisfying `P k` by downward induction.
    suffices ∀ B : Nat, (∃ k ≤ B, P k) → (∀ k, P k → k ≤ B) →
        ∃ k ≤ B, P k ∧ ∀ k', k < k' → ¬ P k' from
      this (2 * e) ⟨0, Nat.zero_le _, hP0⟩ hbound
    intro B
    induction B with
    | zero =>
        rintro ⟨k, hk, hPk⟩ hmax
        refine ⟨0, Nat.le_refl 0, ?_, fun k' hk' hPk' => by have := hmax k' hPk'; omega⟩
        have : k = 0 := Nat.eq_zero_of_le_zero hk
        rwa [← this]
    | succ B ih =>
        intro hex hmax
        by_cases hPB : P (B + 1)
        · exact ⟨B + 1, Nat.le_refl _, hPB, fun k' hk' hPk' => by have := hmax k' hPk'; omega⟩
        · have hmax' : ∀ k, P k → k ≤ B := by
            intro k hPk
            have hle := hmax k hPk
            by_cases heq : k = B + 1
            · subst heq; exact absurd hPk hPB
            · omega
          rcases hex with ⟨k, hk, hPk⟩
          have hk' : k ≤ B := hmax' k hPk
          rcases ih ⟨k, hk', hPk⟩ hmax' with ⟨mStar, hmStar, hPm, hnone⟩
          exact ⟨mStar, Nat.le_trans hmStar (Nat.le_succ B), hPm, hnone⟩
  rcases hex_max with ⟨k, hk, ⟨F, hFcard, hFsub⟩, hmax⟩
  refine ⟨F, by omega, fun x hx => ?_⟩
  by_contra hnot
  have hcard' : (insert x F).card = k + 1 := by
    rw [Finset.card_insert_of_notMem hnot, hFcard]
  have hsub' : ∀ y ∈ insert x F, v y ≠ w y := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyF
    · exact hx
    · exact hFsub y hyF
  exact hmax (k + 1) (Nat.lt_succ_self k) ⟨insert x F, hcard', hsub'⟩

/-- **Cantor-Space Finite-Diameter Isolation Lemma (`cantor_finite_diameter_isolates_point`):**
Every nonempty subset `V ⊆ (Nat → Bool)` whose pairwise Hamming distance is uniformly bounded by
`D` contains a point `w₀ ∈ V` that is uniquely isolated inside `V` by a single finite prefix of
length `L`. -/
theorem cantor_finite_diameter_isolates_point {V : Set (Nat → Bool)} {D : Nat}
    (hne : V.Nonempty)
    (hdiam : ∀ v ∈ V, ∀ w ∈ V, ∃ F : Finset Nat, F.card ≤ D ∧ ∀ i, v i ≠ w i → i ∈ F) :
    ∃ w₀ ∈ V, ∃ L : Nat, ∀ v ∈ V, (∀ i < L, v i = w₀ i) → v = w₀ := by
  rcases hne with ⟨v₀, hv₀⟩
  -- Define `P k` := there exists `w ∈ V` disagreeing with `v₀` on at least `k` coordinates.
  let P : Nat → Prop := fun k =>
    ∃ w ∈ V, ∃ S : Finset Nat, S.card = k ∧ ∀ i ∈ S, v₀ i ≠ w i
  have hP0 : P 0 := ⟨v₀, hv₀, ∅, rfl, fun _ h => by cases h⟩
  have hbound : ∀ k, P k → k ≤ D := by
    rintro k ⟨w, hw, S, rfl, hS⟩
    rcases hdiam v₀ hv₀ w hw with ⟨F, hFcard, hF⟩
    have hsub : S ⊆ F := fun i hi => hF i (hS i hi)
    exact Nat.le_trans (Finset.card_le_card hsub) hFcard
  have hex_max : ∃ k ≤ D, P k ∧ ∀ k', k < k' → ¬ P k' := by
    suffices ∀ B : Nat, (∃ k ≤ B, P k) → (∀ k, P k → k ≤ B) →
        ∃ k ≤ B, P k ∧ ∀ k', k < k' → ¬ P k' from
      this D ⟨0, Nat.zero_le _, hP0⟩ hbound
    intro B
    induction B with
    | zero =>
        rintro ⟨k, hk, hPk⟩ hmax
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0
        exact ⟨0, Nat.le_refl 0, hPk, fun k' hk' hPk' => by have := hmax k' hPk'; omega⟩
    | succ B ih =>
        intro hex hmax
        by_cases hPB : P (B + 1)
        · exact ⟨B + 1, Nat.le_refl _, hPB, fun k' hk' hPk' => by have := hmax k' hPk'; omega⟩
        · have hmax' : ∀ k, P k → k ≤ B := by
            intro k hPk
            have hle := hmax k hPk
            by_cases heq : k = B + 1
            · subst heq; exact absurd hPk hPB
            · omega
          rcases hex with ⟨k, _, hPk⟩
          rcases ih ⟨k, hmax' k hPk, hPk⟩ hmax' with ⟨mStar, hmStar, hPm, hnone⟩
          exact ⟨mStar, Nat.le_trans hmStar (Nat.le_succ B), hPm, hnone⟩
  rcases hex_max with ⟨k, _, ⟨w₀, hw₀, S, hScard, hS⟩, hmax⟩
  let L : Nat := S.sup id + 1
  refine ⟨w₀, hw₀, L, fun v hv hpref => ?_⟩
  funext j
  by_contra hne_j
  by_cases hjS : j ∈ S
  · have hjlt : j < L := by
      have hle : j ≤ S.sup id := Finset.le_sup (f := id) hjS
      omega
    exact hne_j (hpref j hjlt)
  · -- First show `w₀ j = v₀ j` (otherwise `insert j S` would contradict maximality of `k`!).
    have hw0_eq_v0 : w₀ j = v₀ j := by
      by_contra hne_wv
      have hcard' : (insert j S).card = k + 1 := by
        rw [Finset.card_insert_of_notMem hjS, hScard]
      have hsub' : ∀ i ∈ insert j S, v₀ i ≠ w₀ i := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · exact Ne.symm hne_wv
        · exact hS i hiS
      exact hmax (k + 1) (Nat.lt_succ_self k) ⟨w₀, hw₀, insert j S, hcard', hsub'⟩
    -- Now `v` disagrees with `v₀` on every `i ∈ S` (since `v i = w₀ i ≠ v₀ i`) AND on `j`!
    have hcard' : (insert j S).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hjS, hScard]
    have hsub' : ∀ i ∈ insert j S, v₀ i ≠ v i := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · rw [← hw0_eq_v0]; exact Ne.symm hne_j
      · have hilt : i < L := by
          have hle : i ≤ S.sup id := Finset.le_sup (f := id) hiS
          omega
        rw [hpref i hilt]
        exact hS i hiS
    exact hmax (k + 1) (Nat.lt_succ_self k) ⟨v, hv, insert j S, hcard', hsub'⟩

/-! ## Section 2: Bijective Enumeration and Trakhtenbrot–BKS Decidability -/

/-- Bijective base-2 enumeration mapping `Word` to `Nat` (`[] ↦ 0`, `false :: w ↦ 2 * n + 1`,
`true :: w ↦ 2 * n + 2`). -/
def wordToNat : Word → Nat
  | [] => 0
  | false :: w => 2 * wordToNat w + 1
  | true :: w => 2 * wordToNat w + 2

/-- Inverse of `wordToNat`, mapping every natural number `k` to its unique binary word. -/
def natToWord (k : Nat) : Word :=
  if h0 : k = 0 then []
  else if k % 2 = 1 then
    have _ : (k - 1) / 2 < k := by omega
    false :: natToWord ((k - 1) / 2)
  else
    have _ : (k - 2) / 2 < k := by omega
    true :: natToWord ((k - 2) / 2)
termination_by k

/-- `wordToNat` is at least the length of its input word. -/
theorem length_le_wordToNat : ∀ w : Word, w.length ≤ wordToNat w
  | [] => Nat.le_refl 0
  | false :: w => by
      have ih := length_le_wordToNat w
      simp only [List.length_cons, wordToNat]
      omega
  | true :: w => by
      have ih := length_le_wordToNat w
      simp only [List.length_cons, wordToNat]
      omega

/-- `natToWord` is a left inverse to `wordToNat`. -/
@[simp] theorem natToWord_wordToNat (w : Word) : natToWord (wordToNat w) = w := by
  induction w with
  | nil =>
      rw [wordToNat, natToWord]
      simp
  | cons b ws ih =>
      cases b
      · rw [wordToNat, natToWord]
        have hmod : (2 * wordToNat ws + 1) % 2 = 1 := by omega
        simp [hmod, ih]
      · rw [wordToNat, natToWord]
        simp [ih]

/-- `wordToNat` is a left inverse to `natToWord`. -/
@[simp] theorem wordToNat_natToWord (k : Nat) : wordToNat (natToWord k) = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      rw [natToWord]
      by_cases h0 : k = 0
      · simp [h0, wordToNat]
      · by_cases hmod : k % 2 = 1
        · have hlt : (k - 1) / 2 < k := by omega
          simp only [h0, ↓reduceDIte, hmod, ↓reduceIte, wordToNat, ih _ hlt]
          omega
        · have hlt : (k - 2) / 2 < k := by omega
          simp only [h0, ↓reduceDIte, hmod, ↓reduceIte, wordToNat, ih _ hlt]
          omega

/-- `wordToNat` is injective. -/
theorem wordToNat_injective : Function.Injective wordToNat := fun _ _ h => by
  have := congrArg natToWord h
  simpa using this

/-- `natToWord` is injective. -/
theorem natToWord_injective : Function.Injective natToWord := fun _ _ h => by
  have := congrArg wordToNat h
  simpa using this

/-- `wordToNat` is primitive recursive. -/
theorem wordToNat_primrec : Primrec wordToNat := by
  have hrec : ∀ w : Word, wordToNat w =
      w.foldr (fun b acc => 2 * acc + if b then 2 else 1) 0 := by
    intro w
    induction w with
    | nil => rfl
    | cons b ws ih =>
        cases b <;> simp [wordToNat, ih]
  have hfold : Primrec (fun w : Word =>
      w.reverse.foldl (fun acc b => 2 * acc + if b = true then 2 else 1) 0) := by
    have hstep : Primrec (fun p : Word × (Nat × Bool) =>
        2 * p.2.1 + if p.2.2 = true then 2 else 1) := by
      have h2a : Primrec (fun p : Word × (Nat × Bool) => 2 * p.2.1) :=
        Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd)
      have hite : Primrec (fun p : Word × (Nat × Bool) => if p.2.2 = true then 2 else 1) :=
        Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true))
          (Primrec.const 2) (Primrec.const 1)
      exact Primrec.nat_add.comp h2a hite
    exact Primrec.list_foldl Primrec.list_reverse (Primrec.const 0) hstep.to₂
  refine hfold.of_eq (fun w => ?_)
  rw [hrec, List.foldl_reverse]

/-- Prefix lookup table `[natToWord 0, …, natToWord k]` built by primitive recursion. -/
def natToWordTable : Nat → List Word
  | 0 => [[]]
  | k + 1 =>
      let prev := natToWordTable k
      let m := k + 1
      let w := if m % 2 = 1 then false :: (prev.getD ((m - 1) / 2) [])
               else true :: (prev.getD ((m - 2) / 2) [])
      prev ++ [w]

/-- `natToWordTable k` has length `k + 1` and stores `natToWord i` at every index `i ≤ k`. -/
theorem natToWordTable_spec : ∀ k : Nat,
    (natToWordTable k).length = k + 1 ∧
    ∀ i ≤ k, (natToWordTable k).getD i [] = natToWord i := by
  intro k
  induction k with
  | zero =>
      refine ⟨rfl, fun i hi => ?_⟩
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      rw [natToWord]; simp [natToWordTable]
  | succ k ih =>
      rcases ih with ⟨hlen, hget⟩
      have hlen' : (natToWordTable (k + 1)).length = k + 2 := by
        simp [natToWordTable, hlen]
      refine ⟨hlen', fun i hi => ?_⟩
      by_cases hik : i ≤ k
      · have hlt : i < (natToWordTable k).length := by omega
        simp only [natToWordTable, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        simpa [List.getD_eq_getElem?_getD] using hget i hik
      · have heq : i = k + 1 := by omega
        subst heq
        have hge : (natToWordTable k).length ≤ k + 1 := by omega
        simp only [natToWordTable, List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
          hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [natToWord]
        have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
        by_cases hmod : (k + 1) % 2 = 1
        · have hsub : (k + 1 - 1) / 2 ≤ k := by omega
          simp only [hne, ↓reduceDIte, hmod, ↓reduceIte]
          simpa [List.getD_eq_getElem?_getD] using congrArg (List.cons false) (hget ((k + 1 - 1) / 2) hsub)
        · have hsub : (k + 1 - 2) / 2 ≤ k := by omega
          simp only [hne, ↓reduceDIte, hmod, ↓reduceIte]
          simpa [List.getD_eq_getElem?_getD] using congrArg (List.cons true) (hget ((k + 1 - 2) / 2) hsub)

/-- Helper: `List.getD l i d` is primitive recursive in `(l, i)` for fixed default `d`. -/
private theorem primrec_list_getD {α : Type} [Primcodable α] (d : α) :
    Primrec₂ (fun (l : List α) (i : Nat) => l.getD i d) := by
  have h := Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const d)
  exact h.of_eq (fun p => by simp [List.getD_eq_getElem?_getD])

/-- `natToWord` is primitive recursive. -/
theorem natToWord_primrec : Primrec natToWord := by
  have htbl : Primrec natToWordTable := by
    have hstep : Primrec (fun p : Nat × List Word =>
        let m := p.1 + 1
        let w := if m % 2 = 1 then false :: p.2.getD ((m - 1) / 2) []
                 else true :: p.2.getD ((m - 2) / 2) []
        p.2 ++ [w]) := by
      have hm : Primrec (fun p : Nat × List Word => p.1 + 1) := Primrec.succ.comp Primrec.fst
      have hmod : Primrec (fun p : Nat × List Word => (p.1 + 1) % 2) :=
        Primrec.nat_mod.comp hm (Primrec.const 2)
      have hidx1 : Primrec (fun p : Nat × List Word => (p.1 + 1 - 1) / 2) :=
        Primrec.nat_div.comp (Primrec.nat_sub.comp hm (Primrec.const 1)) (Primrec.const 2)
      have hidx2 : Primrec (fun p : Nat × List Word => (p.1 + 1 - 2) / 2) :=
        Primrec.nat_div.comp (Primrec.nat_sub.comp hm (Primrec.const 2)) (Primrec.const 2)
      have hget1 : Primrec (fun p : Nat × List Word => p.2.getD ((p.1 + 1 - 1) / 2) []) :=
        (primrec_list_getD ([] : Word)).comp Primrec.snd hidx1
      have hget2 : Primrec (fun p : Nat × List Word => p.2.getD ((p.1 + 1 - 2) / 2) []) :=
        (primrec_list_getD ([] : Word)).comp Primrec.snd hidx2
      have hw : Primrec (fun p : Nat × List Word =>
          if (p.1 + 1) % 2 = 1 then false :: p.2.getD ((p.1 + 1 - 1) / 2) []
          else true :: p.2.getD ((p.1 + 1 - 2) / 2) []) :=
        Primrec.ite (Primrec.eq.comp hmod (Primrec.const 1))
          (Primrec.list_cons.comp (Primrec.const false) hget1)
          (Primrec.list_cons.comp (Primrec.const true) hget2)
      exact Primrec.list_append.comp Primrec.snd (Primrec.list_cons.comp hw (Primrec.const []))
    refine (Primrec.nat_rec₁ ([[]] : List Word) hstep.to₂).of_eq (fun k => ?_)
    induction k with
    | zero => rfl
    | succ k ih =>
        dsimp only
        rw [ih]
        rfl
  have hgetK : Primrec (fun k : Nat => (natToWordTable k).getD k []) :=
    (primrec_list_getD ([] : Word)).comp htbl Primrec.id
  exact hgetK.of_eq (fun k => (natToWordTable_spec k).2 k (Nat.le_refl k))

/-- `natToWord` is computable. -/
theorem natToWord_computable : Computable natToWord :=
  natToWord_primrec.to_comp

/-- Helper: every `CorePolyTimeFn` is computable (in fact primitive recursive) via its equivalent
clocked `BinaryMachine` transducer. -/
theorem corePolyTimeFn_primrec {f : Word → Word} (hf : CorePolyTimeFn f) : Primrec f := by
  have hbm := (corePolyTimeFn_iff_bmPolyTimeFn f).mp hf
  rcases hbm with ⟨p, c, k, hspec⟩
  have hpow : ∀ e : Nat, Primrec (fun x : Word => (x.length + 1) ^ e) := by
    intro e
    induction e with
    | zero => exact Primrec.const 1
    | succ e ihe =>
        have hlen1 : Primrec (fun x : Word => x.length + 1) :=
          Primrec.succ.comp Primrec.list_length
        exact (Primrec.nat_mul.comp ihe hlen1).of_eq (fun x => (Nat.pow_succ _ _).symm)
  have hfuel : Primrec (fun x : Word => c * (x.length + 1) ^ k) :=
    Primrec.nat_mul.comp (Primrec.const c) (hpow k)
  have hrun : Primrec (fun x : Word =>
      (PNP.BinaryMachine.boundedRun p (c * (x.length + 1) ^ k)
        (PNP.BinaryMachine.initial x)).1) := by
    have hinit : Primrec PNP.BinaryMachine.initial := by
      unfold PNP.BinaryMachine.initial
      have hmap : Primrec (fun x : Word => x.map some) :=
        Primrec.list_map Primrec.id (Primrec.option_some.comp Primrec.snd)
      have hhd : Primrec (fun x : Word => (x.map some).head?.getD none) :=
        Primrec.option_getD.comp (Primrec.list_head?.comp hmap) (Primrec.const none)
      have htl : Primrec (fun x : Word => (x.map some).tail) :=
        Primrec.list_tail.comp hmap
      exact Primrec.pair (Primrec.const 0)
        (Primrec.pair (Primrec.const []) (Primrec.pair hhd htl))
    have hbr := PNP.BinaryMachine.boundedRun_primrec
    exact Primrec.fst.comp (hbr.comp (Primrec.pair (Primrec.const p) hinit) hfuel)
  have htw : Primrec (fun t : PNP.BinaryMachine.TapeData => tapeWord t) := by
    have hread : Primrec (fun ss : List PNP.BinaryMachine.Symbol =>
        (ss.foldr (fun s acc => match s with | none => [] | some b => b :: acc) [])) := by
      have hstep : Primrec (fun q : List PNP.BinaryMachine.Symbol × (Word × PNP.BinaryMachine.Symbol) =>
          match q.2.2 with | none => ([] : Word) | some b => b :: q.2.1) :=
        (Primrec.option_casesOn (Primrec.snd.comp Primrec.snd)
          (Primrec.const ([] : Word))
          (Primrec.list_cons.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).to₂).of_eq
          (fun q => by cases q.2.2 <;> rfl)
      have hfold := Primrec.list_foldl Primrec.list_reverse (Primrec.const ([] : Word)) hstep.to₂
      refine hfold.of_eq (fun ss => ?_)
      rw [List.foldl_reverse]
    refine (hread.comp (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))).of_eq (fun t => ?_)
    rcases t with ⟨l, h, r⟩
    have haux : ∀ ss : List PNP.BinaryMachine.Symbol,
        ss.foldr (fun s acc => match s with | none => [] | some b => b :: acc) [] =
          PNP.HeytingFPBinaryBridge.readTapePrefix ss := by
      intro ss
      induction ss with
      | nil => rfl
      | cons s ss ih =>
          cases s with
          | none => rfl
          | some b => simp [PNP.HeytingFPBinaryBridge.readTapePrefix, ih]
    simpa [tapeWord] using haux (h :: r)
  have hout : Primrec (fun cfg : PNP.BinaryMachine.Config =>
      (haltWordOutput p cfg).getD []) := by
    have hlookup : Primrec (fun cfg : PNP.BinaryMachine.Config =>
        PNP.BinaryMachine.lookup p cfg.1 cfg.2.2.1) :=
      PNP.BinaryMachine.lookup_primrec.comp
        (Primrec.pair (Primrec.const p)
          (Primrec.pair Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
    have hisHalt : Primrec (fun cfg : PNP.BinaryMachine.Config => isHaltConfig p cfg) := by
      have hopt : Primrec (fun o : Option PNP.BinaryMachine.Instruction =>
          match o with | none => false | some ins => if ins.2 = 0 then true else false) :=
        (Primrec.option_casesOn Primrec.id (Primrec.const false)
          (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
            (Primrec.const true) (Primrec.const false)).to₂).of_eq
          (fun o => by cases o <;> rfl)
      refine (hopt.comp hlookup).of_eq (fun cfg => ?_)
      unfold isHaltConfig
      cases PNP.BinaryMachine.lookup p cfg.1 cfg.2.2.1 with
      | none => rfl
      | some ins => by_cases h0 : ins.2 = 0 <;> simp [h0]
    have hite := Primrec.ite (Primrec.eq.comp hisHalt (Primrec.const true))
      (htw.comp Primrec.snd) (Primrec.const [])
    refine hite.of_eq (fun cfg => ?_)
    unfold haltWordOutput
    cases isHaltConfig p cfg <;> simp
  refine (hout.comp hrun).of_eq (fun x => ?_)
  have hx := hspec x
  unfold evalTransducer at hx
  simp [hx]

/-- Enumerates all `n`-tuples of pairwise-distinct natural numbers strictly below `M`. -/
def allDistinctTuples : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, M =>
      (List.range M).flatMap fun a =>
        ((allDistinctTuples n M).filter (fun ts => decide (a ∉ ts))).map (a :: ·)

/-- Every tuple returned by `allDistinctTuples n M` has exact length `n`, entries `< M`, and no
duplicates. -/
theorem mem_allDistinctTuples_iff (n M : Nat) (ts : List Nat) :
    ts ∈ allDistinctTuples n M ↔ ts.length = n ∧ (∀ x ∈ ts, x < M) ∧ ts.Nodup := by
  induction n generalizing ts with
  | zero =>
      simp only [allDistinctTuples, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, (fun _ h => by cases h), List.nodup_nil⟩
      · rintro ⟨hlen, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ n ih =>
      simp only [allDistinctTuples, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨a, haM, rest, ⟨hrest, haNot⟩, rfl⟩
        rcases (ih rest).mp hrest with ⟨hlen, hlt, hnd⟩
        refine ⟨by simp [hlen], ?_, List.nodup_cons.mpr ⟨haNot, hnd⟩⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact haM
        · exact hlt x hx'
      · rintro ⟨hlen, hlt, hnd⟩
        cases ts with
        | nil => simp at hlen
        | cons a rest =>
            rcases List.nodup_cons.mp hnd with ⟨haNot, hndRest⟩
            refine ⟨a, hlt a (by simp), rest, ⟨(ih rest).mpr ⟨by simpa using hlen,
              fun x hx => hlt x (by simp [hx]), hndRest⟩, haNot⟩, rfl⟩

/-- Checks whether a finite truth-table prefix `tbl : List Bool` (assigning `tbl[i]` to
`natToWord i` for `i < tbl.length`) is consistent with `(m, n)`-frequency approximator `f` on all
pairwise-distinct `n`-tuples drawn from `{0, …, tbl.length - 1}`. -/
def tableConsistent (f : Word → Word) (m n : Nat) (tbl : List Bool) : Bool :=
  (allDistinctTuples n tbl.length).all fun ts =>
    let out := f (encodeTuple (ts.map natToWord))
    decide (out.length = n ∧ m ≤ listHammingAgree out (ts.map (fun i => tbl.getD i false)))

/-- Every finite prefix of a `FreqConsistent` language passes `tableConsistent`. -/
theorem tableConsistent_of_freqConsistent {f : Word → Word} {m n : Nat} {v : Word → Bool}
    (hv : FreqConsistent f m n v) (M : Nat) :
    tableConsistent f m n (List.ofFn (fun i : Fin M => v (natToWord i.val))) = true := by
  unfold tableConsistent
  rw [List.all_eq_true]
  intro ts hts
  simp only [List.length_ofFn] at hts
  rcases (mem_allDistinctTuples_iff n M ts).mp hts with ⟨hlen, hlt, hnd⟩
  let xs : Fin n → Word := fun i => natToWord (ts[i.val]'(by omega))
  have hdist : PairwiseDistinct xs := by
    intro i j hij
    have hidx : ts[i.val]'(by omega) = ts[j.val]'(by omega) := natToWord_injective hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hidx)
  have hmap : ts.map natToWord = List.ofFn xs := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 _
    simp [xs]
  have hcv : ts.map (fun i => (List.ofFn (fun j : Fin M => v (natToWord j.val))).getD i false) =
      charVec v xs := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 _
    have hi_lt : i < ts.length := by simpa using hi1
    have htsi : ts[i] < M := hlt ts[i] (List.getElem_mem hi_lt)
    simp only [List.getElem_map, charVec, List.getElem_ofFn, xs, List.getD_eq_getElem?_getD]
    let tbl := List.ofFn (fun j : Fin M => v (natToWord j.val))
    have hget : tbl[ts[i]]? = some (v (natToWord ts[i])) := by
      rw [List.getElem?_eq_getElem (by simp [tbl, htsi])]
      simp [tbl]
    exact congrArg (fun o => Option.getD o false) hget
  rw [hmap, hcv, decide_eq_true_eq]
  exact hv xs hdist

/-- Helper: if a length-`M` prefix of `v` passes `tableConsistent` for all `M`, then `v` is
`FreqConsistent f m n`. -/
theorem freqConsistent_of_tableConsistent {f : Word → Word} {m n : Nat} {v : Word → Bool}
    (hall : ∀ M : Nat,
      tableConsistent f m n (List.ofFn (fun i : Fin M => v (natToWord i.val))) = true) :
    FreqConsistent f m n v := by
  intro xs hdist
  let idxs : List Nat := List.ofFn (fun i : Fin n => wordToNat (xs i))
  let M : Nat := idxs.foldl max 0 + 1
  have hM : ∀ x ∈ idxs, x < M := by
    intro x hx
    have hge : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a := by
      intro l
      induction l with
      | nil => intro a; exact Nat.le_refl a
      | cons y ys ih => intro a; exact Nat.le_trans (Nat.le_max_left a y) (ih (max a y))
    have hmem : ∀ (l : List Nat) (a : Nat), x ∈ l → x ≤ l.foldl max a := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons y ys ih =>
          intro a hxy
          rcases List.mem_cons.mp hxy with rfl | hy
          · exact Nat.le_trans (Nat.le_max_right a x) (hge ys _)
          · exact ih (max a y) hy
    exact Nat.lt_succ_of_le (hmem idxs 0 hx)
  have hnd : idxs.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < n := by simpa [idxs] using i.isLt
    have hj : j.val < n := by simpa [idxs] using j.isLt
    have hij' : wordToNat (xs ⟨i.val, hi⟩) = wordToNat (xs ⟨j.val, hj⟩) := by
      simpa [idxs] using hij
    have heq := hdist (wordToNat_injective hij')
    have hval : i.val = j.val := by simpa using congrArg Fin.val heq
    exact Fin.ext hval
  have hts : idxs ∈ allDistinctTuples n M :=
    (mem_allDistinctTuples_iff n M idxs).mpr ⟨by simp [idxs], hM, hnd⟩
  have htbl := hall M
  unfold tableConsistent at htbl
  rw [List.all_eq_true] at htbl
  have hspec := htbl idxs (by simpa [List.length_ofFn] using hts)
  rw [decide_eq_true_eq] at hspec
  have hmap : idxs.map natToWord = List.ofFn xs := by
    apply List.ext_getElem (by simp [idxs])
    intro i hi1 _
    simp [idxs]
  have hcv : idxs.map (fun i => (List.ofFn (fun j : Fin M => v (natToWord j.val))).getD i false) =
      charVec v xs := by
    apply List.ext_getElem (by simp [idxs])
    intro i hi1 _
    have hi_lt : i < idxs.length := by simpa using hi1
    have hxi : idxs[i] < M := hM idxs[i] (List.getElem_mem hi_lt)
    simp only [List.getElem_map, charVec, List.getElem_ofFn, List.getD_eq_getElem?_getD]
    let tbl := List.ofFn (fun j : Fin M => v (natToWord j.val))
    have hget : tbl[idxs[i]]? = some (v (natToWord idxs[i])) := by
      rw [List.getElem?_eq_getElem (by simp only [tbl, List.length_ofFn]; exact hxi)]
      simp only [tbl, List.getElem_ofFn]
    have hnw : natToWord idxs[i] = xs ⟨i, by simpa [idxs] using hi_lt⟩ := by
      simp [idxs]
    change (tbl[idxs[i]]?).getD false = v (xs ⟨i, by simpa [idxs] using hi_lt⟩)
    rw [hget, Option.getD_some, hnw]
  rw [hmap, hcv] at hspec
  exact hspec

/-- Helper: downward closure of `tableConsistent` under taking a prefix `tbl.take M'`. -/
theorem tableConsistent_take {f : Word → Word} {m n : Nat} {tbl : List Bool} {M' : Nat}
    (hle : M' ≤ tbl.length) (h : tableConsistent f m n tbl = true) :
    tableConsistent f m n (tbl.take M') = true := by
  unfold tableConsistent at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro ts hts
  have hlenTake : (tbl.take M').length = M' := List.length_take_of_le hle
  rw [hlenTake] at hts
  rcases (mem_allDistinctTuples_iff n M' ts).mp hts with ⟨htlen, htlt, htnd⟩
  have htsBig : ts ∈ allDistinctTuples n tbl.length :=
    (mem_allDistinctTuples_iff n tbl.length ts).mpr
      ⟨htlen, fun x hx => Nat.lt_of_lt_of_le (htlt x hx) hle, htnd⟩
  have hspec := h ts htsBig
  have hmapEq : ts.map (fun i => (tbl.take M').getD i false) =
      ts.map (fun i => tbl.getD i false) := by
    refine List.map_congr_left (fun x hx => ?_)
    have hxM' : x < M' := htlt x hx
    have hxT : x < tbl.length := Nat.lt_of_lt_of_le hxM' hle
    let sub := tbl.take M'
    have hsubLen : sub.length = M' := hlenTake
    have h1 : sub.getD x false = sub[x]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : x < sub.length)]
    have h2 : tbl.getD x false = tbl[x]'hxT := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxT]
    change sub.getD x false = tbl.getD x false
    rw [h1, h2]
    exact List.getElem_take
  rw [hmapEq]
  exact hspec

/-- König's Lemma on the consistency tree: if a prefix `pref` of length `L` has arbitrarily long
`tableConsistent` extensions that assign bit `b` at index `k`, then there exists an infinite
`FreqConsistent` language `v` extending `pref` with `v (natToWord k) = b`. -/
theorem konig_freqConsistent_extension {f : Word → Word} {m n : Nat}
    (pref : List Bool) (k : Nat) (b : Bool)
    (hinf : ∀ M : Nat, max pref.length (k + 1) ≤ M →
      ∃ tbl : List Bool, tbl.length = M ∧ tbl.take pref.length = pref ∧
        tbl.getD k false = b ∧ tableConsistent f m n tbl = true) :
    ∃ v : Word → Bool, FreqConsistent f m n v ∧
      (∀ i < pref.length, v (natToWord i) = pref.getD i false) ∧
      v (natToWord k) = b := by
  let HasInf (p : List Bool) : Prop :=
    ∀ M : Nat, max (max p.length pref.length) (k + 1) ≤ M →
      ∃ tbl : List Bool, tbl.length = M ∧ tbl.take p.length = p ∧
        tbl.take pref.length = pref ∧ tbl.getD k false = b ∧
        tableConsistent f m n tbl = true
  have hHasInf_nil : HasInf [] := by
    intro M hM
    rcases hinf M (by simp at hM; omega) with ⟨tbl, hlen, hpref, hbk, hcons⟩
    exact ⟨tbl, hlen, rfl, hpref, hbk, hcons⟩
  have hHasInf_step : ∀ p : List Bool, HasInf p →
      HasInf (p ++ [false]) ∨ HasInf (p ++ [true]) := by
    intro p hp
    by_contra hboth
    rw [not_or] at hboth
    rcases hboth with ⟨hf, ht⟩
    unfold HasInf at hf ht
    push Not at hf ht
    rcases hf with ⟨M₁, hM₁, hnoF⟩
    rcases ht with ⟨M₂, hM₂, hnoT⟩
    let M := max M₁ M₂
    have hMp : max (max p.length pref.length) (k + 1) ≤ M := by
      simp only [List.length_append, List.length_singleton] at hM₁ hM₂
      omega
    rcases hp M hMp with ⟨tbl, hlen, htakeP, htakePref, hbk, hcons⟩
    have hltM : p.length < M := by
      simp only [List.length_append, List.length_singleton] at hM₁
      omega
    have htake_succ : tbl.take (p.length + 1) = p ++ [tbl[p.length]'(by omega)] := by
      rw [List.take_add_one, htakeP, List.getElem?_eq_getElem (by omega)]
      simp
    cases hbit : tbl[p.length]'(by omega) with
    | false =>
        have hM₁_le : M₁ ≤ M := Nat.le_max_left _ _
        let tbl₁ := tbl.take M₁
        have hlen₁ : tbl₁.length = M₁ := List.length_take_of_le (by omega)
        have htakeP₁ : tbl₁.take (p ++ [false]).length = p ++ [false] := by
          simp only [tbl₁, List.take_take, List.length_append, List.length_singleton]
          rw [Nat.min_eq_left (by simp only [List.length_append, List.length_singleton] at hM₁; omega),
            htake_succ, hbit]
        have htakePref₁ : tbl₁.take pref.length = pref := by
          simp only [tbl₁, List.take_take]
          rw [Nat.min_eq_left (by omega), htakePref]
        have hbk₁ : tbl₁.getD k false = b := by
          have hkM₁ : k < M₁ := by omega
          have hkTbl : k < tbl.length := by omega
          have h1 : tbl₁.getD k false = tbl₁[k]'(by rw [hlen₁]; exact hkM₁) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen₁]; exact hkM₁)]
          have h2 : tbl.getD k false = tbl[k]'hkTbl := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkTbl]
          rw [h1, ← hbk, h2]
          exact List.getElem_take
        exact hnoF tbl₁ hlen₁ htakeP₁ htakePref₁ hbk₁
          (tableConsistent_take (by omega) hcons)
    | true =>
        have hM₂_le : M₂ ≤ M := Nat.le_max_right _ _
        let tbl₂ := tbl.take M₂
        have hlen₂ : tbl₂.length = M₂ := List.length_take_of_le (by omega)
        have htakeP₂ : tbl₂.take (p ++ [true]).length = p ++ [true] := by
          simp only [tbl₂, List.take_take, List.length_append, List.length_singleton]
          rw [Nat.min_eq_left (by simp only [List.length_append, List.length_singleton] at hM₂; omega),
            htake_succ, hbit]
        have htakePref₂ : tbl₂.take pref.length = pref := by
          simp only [tbl₂, List.take_take]
          rw [Nat.min_eq_left (by omega), htakePref]
        have hbk₂ : tbl₂.getD k false = b := by
          have hkM₂ : k < M₂ := by omega
          have hkTbl : k < tbl.length := by omega
          have h1 : tbl₂.getD k false = tbl₂[k]'(by rw [hlen₂]; exact hkM₂) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen₂]; exact hkM₂)]
          have h2 : tbl.getD k false = tbl[k]'hkTbl := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkTbl]
          rw [h1, ← hbk, h2]
          exact List.getElem_take
        exact hnoT tbl₂ hlen₂ htakeP₂ htakePref₂ hbk₂
          (tableConsistent_take (by omega) hcons)
  -- Construct the infinite path `path : Nat → List Bool` by classical choice.
  let stepPath : List Bool → List Bool := fun p =>
    if Classical.dec (HasInf (p ++ [false])) |>.decide then p ++ [false] else p ++ [true]
  let path : Nat → List Bool := fun r => Nat.rec [] (fun _ p => stepPath p) r
  have hpath_props : ∀ r : Nat, (path r).length = r ∧ HasInf (path r) := by
    intro r
    induction r with
    | zero => exact ⟨rfl, hHasInf_nil⟩
    | succ r ih =>
        rcases ih with ⟨hlen, hinf_r⟩
        change (stepPath (path r)).length = r + 1 ∧ HasInf (stepPath (path r))
        unfold stepPath
        by_cases hF : HasInf (path r ++ [false])
        · simp [hF, hlen]
        · have hT : HasInf (path r ++ [true]) := (hHasInf_step (path r) hinf_r).resolve_left hF
          simp [hF, hT, hlen]
  have hpath_take : ∀ r₁ r₂ : Nat, r₁ ≤ r₂ → (path r₂).take r₁ = path r₁ := by
    intro r₁ r₂ hle
    induction hle with
    | refl =>
        have hlen := (hpath_props r₁).1
        exact List.take_of_length_le (Nat.le_of_eq hlen)
    | @step m hle ih =>
        have hsucc : path (m + 1) =
            path m ++ [if (Classical.dec (HasInf (path m ++ [false]))).decide then false else true] := by
          change stepPath (path m) = _
          unfold stepPath
          split_ifs <;> rfl
        rw [hsucc, List.take_append_of_le_length (by rw [(hpath_props m).1]; exact hle), ih]
  let v : Word → Bool := fun w =>
    let idx := wordToNat w
    (path (idx + 1)).getD idx false
  have hv_prefix : ∀ r : Nat, List.ofFn (fun i : Fin r => v (natToWord i.val)) = path r := by
    intro r
    apply List.ext_getElem (by simp [(hpath_props r).1])
    intro i hi1 hi2
    have hir : i < r := by simpa using hi1
    simp only [List.getElem_ofFn, v, wordToNat_natToWord]
    have htake : (path r).take (i + 1) = path (i + 1) := hpath_take (i + 1) r (by omega)
    have hlen_i1 : (path (i + 1)).length = i + 1 := (hpath_props (i + 1)).1
    let p1 := path (i + 1)
    let pr := path r
    let prTake := pr.take (i + 1)
    have hlen_p1 : p1.length = i + 1 := hlen_i1
    have htake' : prTake = p1 := htake
    have hlen_prTake : prTake.length = i + 1 := by rw [htake', hlen_p1]
    have hgetD : p1.getD i false = p1[i]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < p1.length)]
    change p1.getD i false = pr[i]'hi2
    rw [hgetD]
    have h1 : prTake[i]'(by omega) = pr[i]'hi2 := List.getElem_take
    rw [← h1]
    congr 1
    exact htake'.symm
  refine ⟨v, ?_, ?_, ?_⟩
  · apply freqConsistent_of_tableConsistent
    intro M
    rw [hv_prefix M]
    let M' := max (max M pref.length) (k + 1)
    rcases (hpath_props M).2 M' (by rw [(hpath_props M).1]) with
      ⟨tbl, hlen, htakeP, _, _, hcons⟩
    rw [(hpath_props M).1] at htakeP
    rw [← htakeP]
    exact tableConsistent_take (by omega) hcons
  · intro i hi
    let M := max (max (i + 1) pref.length) (k + 1)
    rcases (hpath_props (i + 1)).2 M (by rw [(hpath_props (i + 1)).1]) with
      ⟨tbl, hlen, htakeP, htakePref, _, _⟩
    rw [(hpath_props (i + 1)).1] at htakeP
    simp only [v, wordToNat_natToWord]
    have hiTbl : i < tbl.length := by omega
    have h1 : (path (i + 1)).getD i false = tbl[i]'hiTbl := by
      rw [← htakeP]
      let sub := tbl.take (i + 1)
      have hsubLen : sub.length = i + 1 := List.length_take_of_le (by omega)
      have hg : sub.getD i false = sub[i]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < sub.length)]
      exact hg.trans List.getElem_take
    have h2 : pref.getD i false = tbl[i]'hiTbl := by
      rw [← htakePref]
      let sub := tbl.take pref.length
      have hsubLen : sub.length = pref.length := List.length_take_of_le (by omega)
      have hg : sub.getD i false = sub[i]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < sub.length)]
      exact hg.trans List.getElem_take
    rw [h1, h2]
  · let M := max (max (k + 1) pref.length) (k + 1)
    rcases (hpath_props (k + 1)).2 M (by rw [(hpath_props (k + 1)).1]) with
      ⟨tbl, hlen, htakeP, _, hbk, _⟩
    rw [(hpath_props (k + 1)).1] at htakeP
    simp only [v, wordToNat_natToWord]
    have hkTbl : k < tbl.length := by omega
    rw [← htakeP]
    let sub := tbl.take (k + 1)
    have hsubLen : sub.length = k + 1 := List.length_take_of_le (by omega)
    have hg : sub.getD k false = sub[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < sub.length)]
    have hget : tbl.getD k false = tbl[k]'hkTbl := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkTbl]
    change sub.getD k false = b
    rw [hg, List.getElem_take, ← hget, hbk]

/-- Helper: `allBitVecs` is primitive recursive. -/
private theorem allBitVecs_primrec : Primrec allBitVecs := by
  have hstep : Primrec (fun p : Nat × List Word =>
      p.2.map (false :: ·) ++ p.2.map (true :: ·)) := by
    have hmF : Primrec (fun p : Nat × List Word => p.2.map (false :: ·)) :=
      Primrec.list_map Primrec.snd (Primrec.list_cons.comp (Primrec.const false) Primrec.snd)
    have hmT : Primrec (fun p : Nat × List Word => p.2.map (true :: ·)) :=
      Primrec.list_map Primrec.snd (Primrec.list_cons.comp (Primrec.const true) Primrec.snd)
    exact Primrec.list_append.comp hmF hmT
  refine (Primrec.nat_rec₁ ([[]] : List Word) hstep.to₂).of_eq (fun m => ?_)
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only
      rw [ih]; rfl

/-- Helper: membership in a `List Nat` is primitive recursive. -/
private theorem listMemNat_primrec : Primrec₂ (fun (a : Nat) (ts : List Nat) => decide (a ∈ ts)) := by
  have hstep : Primrec (fun p : (Nat × List Nat) × (Bool × Nat) =>
      p.2.1 || if p.1.1 = p.2.2 then true else false) :=
    Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
        (Primrec.const true) (Primrec.const false))
  have hfold := Primrec.list_foldl Primrec.snd (Primrec.const false) hstep.to₂
  refine hfold.of_eq (fun p => ?_)
  rcases p with ⟨a, ts⟩
  have haux : ∀ (l : List Nat) (acc : Bool),
      l.foldl (fun b x => b || if a = x then true else false) acc = (acc || decide (a ∈ l)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.mem_cons]
        by_cases hax : a = x <;> by_cases hmem : a ∈ xs <;> cases acc <;> simp [hax, hmem]
  simpa using haux ts false

/-- Helper: `allDistinctTuples r` is primitive recursive for every fixed `r : Nat`. -/
private theorem allDistinctTuples_primrec : ∀ r : Nat, Primrec (allDistinctTuples r) := by
  intro r
  induction r with
  | zero => exact Primrec.const [[]]
  | succ r ih =>
      have hrange : Primrec List.range := by
        have hstep : Primrec (fun p : Nat × List Nat => p.2 ++ [p.1]) :=
          Primrec.list_append.comp Primrec.snd
            (Primrec.list_cons.comp Primrec.fst (Primrec.const []))
        refine (Primrec.nat_rec₁ ([] : List Nat) hstep.to₂).of_eq (fun m => ?_)
        induction m with
        | zero => rfl
        | succ m ihm => dsimp only; rw [ihm, List.range_succ]
      have hfilt : Primrec (fun p : Nat × Nat =>
          (allDistinctTuples r p.1).filter (fun ts => decide (p.2 ∉ ts))) := by
        have hstepF : Primrec (fun q : (Nat × Nat) × (List (List Nat) × List Nat) =>
            if decide (q.1.2 ∈ q.2.2) = true then q.2.1 else q.2.1 ++ [q.2.2]) :=
          Primrec.ite (Primrec.eq.comp (listMemNat_primrec.comp (Primrec.snd.comp Primrec.fst)
              (Primrec.snd.comp Primrec.snd)) (Primrec.const true))
            (Primrec.fst.comp Primrec.snd)
            (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
              (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])))
        have hfoldF := Primrec.list_foldl (ih.comp Primrec.fst) (Primrec.const []) hstepF.to₂
        refine hfoldF.of_eq (fun p => ?_)
        rcases p with ⟨M, a⟩
        have haux : ∀ (ls : List (List Nat)) (acc : List (List Nat)),
            ls.foldl (fun out ts => if decide (a ∈ ts) = true then out else out ++ [ts]) acc =
              acc ++ ls.filter (fun ts => decide (a ∉ ts)) := by
          intro ls
          induction ls with
          | nil => intro acc; simp
          | cons ts rest ihr =>
              intro acc
              rw [List.foldl_cons, List.filter_cons]
              by_cases hmem : a ∈ ts
              · simp only [hmem, decide_true, ↓reduceIte, not_true_eq_false, decide_false]
                exact ihr acc
              · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte, not_false_eq_true,
                  decide_true]
                rw [ihr (acc ++ [ts]), List.append_assoc]
                rfl
        simpa using haux (allDistinctTuples r M) []
      have hinner : Primrec (fun p : Nat × Nat =>
          ((allDistinctTuples r p.1).filter (fun ts => decide (p.2 ∉ ts))).map (p.2 :: ·)) :=
        Primrec.list_map hfilt
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      have hflatStep : Primrec (fun q : Nat × (List (List Nat) × Nat) =>
          q.2.1 ++ ((allDistinctTuples r q.1).filter (fun ts => decide (q.2.2 ∉ ts))).map
            (q.2.2 :: ·)) :=
        Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
          (hinner.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)))
      have hflat := Primrec.list_foldl hrange (Primrec.const []) hflatStep.to₂
      refine hflat.of_eq (fun M => ?_)
      have haux : ∀ (as : List Nat) (acc : List (List Nat)),
          as.foldl (fun out a =>
            out ++ ((allDistinctTuples r M).filter (fun ts => decide (a ∉ ts))).map (a :: ·)) acc =
            acc ++ as.flatMap (fun a =>
              ((allDistinctTuples r M).filter (fun ts => decide (a ∉ ts))).map (a :: ·)) := by
        intro as
        induction as with
        | nil => intro acc; simp
        | cons a rest iha =>
            intro acc
            rw [List.foldl_cons, List.flatMap_cons, iha, List.append_assoc]
      simpa [allDistinctTuples] using haux (List.range M) []

/-- Helper: `pairWord` is primitive recursive. -/
private theorem pairWord_primrec : Primrec₂ pairWord := by
  have hunary : Primrec PNP.SATCertificate.unary := by
    have hrep : Primrec (fun k : Nat => List.replicate k true) := by
      have hstep : Primrec (fun p : Nat × Word => true :: p.2) :=
        Primrec.list_cons.comp (Primrec.const true) Primrec.snd
      refine (Primrec.nat_rec₁ ([] : Word) hstep.to₂).of_eq (fun k => ?_)
      induction k with
      | zero => rfl
      | succ k ihk => dsimp only; rw [ihk, List.replicate_succ]
    exact Primrec.list_append.comp hrep (Primrec.const [false])
  exact Primrec.list_append.comp
    (Primrec.list_append.comp (hunary.comp (Primrec.list_length.comp Primrec.fst)) Primrec.fst)
    Primrec.snd

/-- Helper: `encodeTuple` is primitive recursive. -/
private theorem encodeTuple_primrec : Primrec encodeTuple := by
  have hstep : Primrec (fun p : List Word × (Word × Word) => pairWord p.2.2 p.2.1) :=
    pairWord_primrec.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
  have hfold := Primrec.list_foldl Primrec.list_reverse (Primrec.const ([] : Word)) hstep.to₂
  refine hfold.of_eq (fun ws => ?_)
  have hrev : ∀ l : List Word, l.foldr pairWord [] = encodeTuple l := by
    intro l
    induction l with
    | nil => rfl
    | cons w ws ih => simp [encodeTuple, ih]
  rw [List.foldl_reverse, hrev]

/-- Helper: `listHammingAgree` is primitive recursive. -/
private theorem listHammingAgree_primrec : Primrec₂ listHammingAgree := by
  have hminLen : Primrec (fun p : Word × Word => min p.1.length p.2.length) :=
    Primrec.ite (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd))
      (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd)
  have hstep : Primrec (fun p : (Word × Word) × (Nat × Nat) =>
      p.2.2 + if p.1.1.getD p.2.1 false = p.1.2.getD p.2.1 false then 1 else 0) := by
    have hg1 : Primrec (fun p : (Word × Word) × (Nat × Nat) => p.1.1.getD p.2.1 false) :=
      (primrec_list_getD false).comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
    have hg2 : Primrec (fun p : (Word × Word) × (Nat × Nat) => p.1.2.getD p.2.1 false) :=
      (primrec_list_getD false).comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
    exact Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.ite (Primrec.eq.comp hg1 hg2) (Primrec.const 1) (Primrec.const 0))
  have hrec := Primrec.nat_rec' hminLen (Primrec.const 0) hstep.to₂
  refine hrec.of_eq (fun p => ?_)
  rcases p with ⟨u, v⟩
  have haux : ∀ k : Nat, k ≤ min u.length v.length →
      Nat.rec (motive := fun _ => Nat) 0
        (fun i acc => acc + if u.getD i false = v.getD i false then 1 else 0) k =
      listHammingAgree (u.take k) (v.take k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        have hku : k < u.length := by omega
        have hkv : k < v.length := by omega
        dsimp only
        rw [ih (by omega), List.take_add_one, List.take_add_one,
          List.getElem?_eq_getElem hku, List.getElem?_eq_getElem hkv]
        simp only [Option.toList_some]
        rw [listHammingAgree_append (by simp [List.length_take_of_le (Nat.le_of_lt hku),
          List.length_take_of_le (Nat.le_of_lt hkv)])]
        have huD : u.getD k false = u[k]'hku := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hku]
        have hvD : v.getD k false = v[k]'hkv := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkv]
        rw [huD, hvD]
        simp [listHammingAgree]
  have hfull := haux (min u.length v.length) (Nat.le_refl _)
  have hmin_eq : listHammingAgree (u.take (min u.length v.length)) (v.take (min u.length v.length)) =
      listHammingAgree u v := by
    clear hfull haux
    induction u generalizing v with
    | nil => simp [listHammingAgree]
    | cons a us ihu =>
        cases v with
        | nil => simp [listHammingAgree]
        | cons b vs =>
            have hsucc : min (us.length + 1) (vs.length + 1) = min us.length vs.length + 1 := by omega
            simp only [List.length_cons, hsucc, List.take_succ_cons, listHammingAgree, ihu vs]
  rw [hfull, hmin_eq]

/-- Helper: `tableConsistent f m n` is primitive recursive whenever `f` is primitive recursive. -/
private theorem tableConsistent_primrec {f : Word → Word} (hf : Primrec f) (m n : Nat) :
    Primrec (tableConsistent f m n) := by
  have hmapWord : Primrec (fun ts : List Nat => ts.map natToWord) :=
    Primrec.list_map Primrec.id (natToWord_primrec.comp Primrec.snd)
  have hmapTbl : Primrec (fun p : List Bool × List Nat =>
      p.2.map (fun i => p.1.getD i false)) :=
    Primrec.list_map Primrec.snd
      ((primrec_list_getD false).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hcheckOne : Primrec (fun p : List Bool × List Nat =>
      let out := f (encodeTuple (p.2.map natToWord))
      decide (out.length = n ∧ m ≤ listHammingAgree out (p.2.map (fun i => p.1.getD i false)))) := by
    have hout : Primrec (fun p : List Bool × List Nat => f (encodeTuple (p.2.map natToWord))) :=
      hf.comp (encodeTuple_primrec.comp (hmapWord.comp Primrec.snd))
    have hlenEq : Primrec (fun p : List Bool × List Nat =>
        if (f (encodeTuple (p.2.map natToWord))).length = n then true else false) :=
      Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp hout) (Primrec.const n))
        (Primrec.const true) (Primrec.const false)
    have hagrGe : Primrec (fun p : List Bool × List Nat =>
        if m ≤ listHammingAgree (f (encodeTuple (p.2.map natToWord)))
          (p.2.map (fun i => p.1.getD i false)) then true else false) :=
      Primrec.ite (Primrec.nat_le.comp (Primrec.const m) (listHammingAgree_primrec.comp hout hmapTbl))
        (Primrec.const true) (Primrec.const false)
    have hand := Primrec.and.comp hlenEq hagrGe
    refine hand.of_eq (fun p => ?_)
    by_cases h1 : (f (encodeTuple (p.2.map natToWord))).length = n
    · by_cases h2 : m ≤ listHammingAgree (f (encodeTuple (p.2.map natToWord)))
          (p.2.map (fun i => p.1.getD i false))
      · simp only [h1, h2, ↓reduceIte, decide_true, Bool.and_self, and_self]
      · simp only [h1, h2, ↓reduceIte, decide_false, Bool.true_and, and_false]
    · simp only [h1, ↓reduceIte, decide_false, Bool.false_and, false_and]
  have hallStep : Primrec (fun q : List Bool × (Bool × List Nat) =>
      q.2.1 &&
        let out := f (encodeTuple (q.2.2.map natToWord))
        decide (out.length = n ∧ m ≤ listHammingAgree out (q.2.2.map (fun i => q.1.getD i false)))) :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hcheckOne.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)))
  have hfold := Primrec.list_foldl ((allDistinctTuples_primrec n).comp Primrec.list_length)
    (Primrec.const true) hallStep.to₂
  refine hfold.of_eq (fun tbl => ?_)
  have haux : ∀ (l : List (List Nat)) (acc : Bool),
      l.foldl (fun b ts => b &&
        let out := f (encodeTuple (ts.map natToWord))
        decide (out.length = n ∧ m ≤ listHammingAgree out (ts.map (fun i => tbl.getD i false)))) acc =
      (acc && l.all (fun ts =>
        let out := f (encodeTuple (ts.map natToWord))
        decide (out.length = n ∧ m ≤ listHammingAgree out (ts.map (fun i => tbl.getD i false))))) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons ts rest ihr =>
        intro acc
        simp only [List.foldl_cons, List.all_cons, ihr, Bool.and_assoc]
  simpa [tableConsistent] using haux (allDistinctTuples n tbl.length) true

/-- Helper: `fun tbl => tbl.take L` is primitive recursive for fixed `L : Nat`. -/
private theorem listTake_primrec (L : Nat) : Primrec (fun tbl : List Bool => tbl.take L) := by
  have hstep : Primrec (fun p : List Bool × (Nat × List Bool) =>
      match p.1[p.2.1]? with
      | none => p.2.2
      | some b => p.2.2 ++ [b]) :=
    (Primrec.option_casesOn
      (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to₂).of_eq
      (fun p => by cases p.1[p.2.1]? <;> rfl)
  have hrec := Primrec.nat_rec' (Primrec.const L) (Primrec.const ([] : List Bool)) hstep.to₂
  refine hrec.of_eq (fun tbl => ?_)
  have haux : ∀ r : Nat,
      Nat.rec (motive := fun _ => List Bool) []
        (fun i acc => match tbl[i]? with | none => acc | some b => acc ++ [b]) r =
      tbl.take r := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
        dsimp only
        rw [ihr, List.take_add_one]
        cases tbl[r]? <;> simp
  exact haux L

/-- Helper: filtering `allBitVecs M` for `tableConsistent` extensions of `pref` is primitive recursive. -/
private theorem allConsistentExt_primrec {f : Word → Word} (hf : Primrec f) (m n L : Nat)
    (pref : List Bool) :
    Primrec (fun M : Nat =>
      (allBitVecs M).filter (fun tbl =>
        decide (tbl.take L = pref) && tableConsistent f m n tbl)) := by
  have hpredExt : Primrec (fun tbl : List Bool =>
      decide (tbl.take L = pref) && tableConsistent f m n tbl) :=
    Primrec.and.comp
      ((Primrec.ite (Primrec.eq.comp (listTake_primrec L) (Primrec.const pref))
        (Primrec.const true) (Primrec.const false)).of_eq (fun tbl => by
        by_cases h : tbl.take L = pref <;> simp [h]))
      (tableConsistent_primrec hf m n)
  have hfiltStep : Primrec (fun q : Nat × (List (List Bool) × List Bool) =>
      if (decide (q.2.2.take L = pref) && tableConsistent f m n q.2.2) = true then
        q.2.1 ++ [q.2.2]
      else q.2.1) :=
    Primrec.ite (Primrec.eq.comp (hpredExt.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const true))
      (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])))
      (Primrec.fst.comp Primrec.snd)
  have hfold := Primrec.list_foldl allBitVecs_primrec (Primrec.const []) hfiltStep.to₂
  refine hfold.of_eq (fun M => ?_)
  have haux : ∀ (ls : List (List Bool)) (acc : List (List Bool)),
      ls.foldl (fun out tbl =>
        if (decide (tbl.take L = pref) && tableConsistent f m n tbl) = true then
          out ++ [tbl]
        else out) acc =
      acc ++ ls.filter (fun tbl => decide (tbl.take L = pref) && tableConsistent f m n tbl) := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons tbl rest ihr =>
        intro acc
        rw [List.foldl_cons, List.filter_cons]
        cases hc : decide (tbl.take L = pref) && tableConsistent f m n tbl
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ihr acc
        · simp only [↓reduceIte]
          rw [ihr (acc ++ [tbl]), List.append_assoc]
          rfl
  simpa using haux (allBitVecs M) []

/-- **Flagship Theorem 1b (Trakhtenbrot–BKS Decidability, `bks95_majority_freq_recursive`):**
Every language `A ∈ PF(m, n)` with `2 * m > n` and `m ≤ n` is computable (`Computable` on the
bijective word enumeration `natToWord`). -/
theorem bks95_majority_freq_recursive {m n : Nat} (hmn : m ≤ n) (hmaj : n < 2 * m)
    {A : Word → Bool} (hA : InPFreq m n A) :
    Computable (fun k : Nat => A (natToWord k)) := by
  rcases hA with ⟨f, hf, hconsA⟩
  have hf_prim : Primrec f := corePolyTimeFn_primrec hf
  let V : Set (Nat → Bool) := {g | FreqConsistent f m n (fun w => g (wordToNat w))}
  have hA_mem : (fun k => A (natToWord k)) ∈ V := by
    show FreqConsistent f m n (fun w => A (natToWord (wordToNat w)))
    simpa [natToWord_wordToNat] using hconsA
  have hdiam : ∀ g₁ ∈ V, ∀ g₂ ∈ V,
      ∃ F : Finset Nat, F.card ≤ 2 * (n - m) ∧ ∀ i, g₁ i ≠ g₂ i → i ∈ F := by
    intro g₁ hg₁ g₂ hg₂
    rcases bks95_hamming_diameter_le_2e hmn hmaj hg₁ hg₂ with ⟨Fw, hFw_card, hFw⟩
    refine ⟨Fw.image wordToNat, Nat.le_trans Finset.card_image_le hFw_card, fun i hi => ?_⟩
    have hne : g₁ (wordToNat (natToWord i)) ≠ g₂ (wordToNat (natToWord i)) := by
      simpa [wordToNat_natToWord] using hi
    have hmemW := hFw (natToWord i) hne
    have : wordToNat (natToWord i) ∈ Fw.image wordToNat := Finset.mem_image_of_mem _ hmemW
    simpa [wordToNat_natToWord] using this
  rcases cantor_finite_diameter_isolates_point ⟨_, hA_mem⟩ hdiam with ⟨g₀, hg₀, L, hisol⟩
  let pref : List Bool := List.ofFn (fun i : Fin L => g₀ i.val)
  let allConsistentExt (M : Nat) : List (List Bool) :=
    (allBitVecs M).filter (fun tbl =>
      decide (tbl.take L = pref) && tableConsistent f m n tbl)
  have hallExt_prim : Primrec allConsistentExt := allConsistentExt_primrec hf_prim m n L pref
  have hall_agree_exists : ∀ k : Nat, ∃ M : Nat,
      max L (k + 1) ≤ M ∧
      (allConsistentExt M).all (fun tbl => tbl.getD k false == g₀ k) = true := by
    intro k
    by_contra hno
    push Not at hno
    have hinf : ∀ M : Nat, max pref.length (k + 1) ≤ M →
        ∃ tbl : List Bool, tbl.length = M ∧ tbl.take pref.length = pref ∧
          tbl.getD k false = !g₀ k ∧ tableConsistent f m n tbl = true := by
      intro M hM
      have hM' : max L (k + 1) ≤ M := by simpa [pref] using hM
      have hnotAll := hno M hM'
      have hex : ∃ tbl ∈ allConsistentExt M, (tbl.getD k false == g₀ k) = false := by
        by_contra hnone
        push Not at hnone
        have hall : (allConsistentExt M).all (fun tbl => tbl.getD k false == g₀ k) = true := by
          rw [List.all_eq_true]
          intro tbl htbl
          cases hb : (tbl.getD k false == g₀ k) with
          | true => rfl
          | false => exact absurd hb (hnone tbl htbl)
        exact hnotAll hall
      rcases hex with ⟨tbl, htbl, hne⟩
      simp only [allConsistentExt, List.mem_filter, mem_allBitVecs_iff, Bool.and_eq_true,
        decide_eq_true_eq] at htbl
      refine ⟨tbl, htbl.1, by simpa [pref] using htbl.2.1, ?_, htbl.2.2⟩
      cases h1 : tbl.getD k false <;> cases h2 : g₀ k
      · rw [h1, h2] at hne; cases hne
      · rfl
      · rfl
      · rw [h1, h2] at hne; cases hne
    rcases konig_freqConsistent_extension pref k (!g₀ k) hinf with ⟨v, hvCons, hvPref, hvk⟩
    let gv : Nat → Bool := fun i => v (natToWord i)
    have hgv_mem : gv ∈ V := by
      show FreqConsistent f m n (fun w => v (natToWord (wordToNat w)))
      simpa [natToWord_wordToNat] using hvCons
    have hgv_pref : ∀ i < L, gv i = g₀ i := by
      intro i hi
      have h1 := hvPref i (by simpa [pref] using hi)
      have h2 : pref.getD i false = g₀ i := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [pref] using hi)]
        simp [pref]
      exact h1.trans h2
    have hgv_eq : gv = g₀ := hisol gv hgv_mem hgv_pref
    have hcontra : v (natToWord k) = g₀ k := congrFun hgv_eq k
    rw [hvk] at hcontra
    cases h : g₀ k <;> simp [h] at hcontra
  let headBit (k M : Nat) : Bool :=
    ((allConsistentExt M).getD 0 []).getD k false
  let consensusAt (k M : Nat) : Bool :=
    decide (L ≤ M) && decide (k + 1 ≤ M) &&
    decide ((allConsistentExt M).length ≠ 0) &&
    (allConsistentExt M).all (fun tbl => tbl.getD k false == headBit k M)
  have hheadBit_prim : Primrec₂ headBit := by
    have hhead : Primrec (fun p : Nat × Nat => (allConsistentExt p.2).getD 0 []) :=
      (primrec_list_getD ([] : List Bool)).comp (hallExt_prim.comp Primrec.snd) (Primrec.const 0)
    exact (primrec_list_getD false).comp hhead Primrec.fst
  have hconsensus_prim : Primrec₂ consensusAt := by
    have hgeL : Primrec (fun p : Nat × Nat => if L ≤ p.2 then true else false) :=
      Primrec.ite (Primrec.nat_le.comp (Primrec.const L) Primrec.snd)
        (Primrec.const true) (Primrec.const false)
    have hgeK : Primrec (fun p : Nat × Nat => if p.1 + 1 ≤ p.2 then true else false) :=
      Primrec.ite (Primrec.nat_le.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
        (Primrec.const true) (Primrec.const false)
    have hne0 : Primrec (fun p : Nat × Nat =>
        !(if (allConsistentExt p.2).length = 0 then true else false)) :=
      Primrec.not.comp (Primrec.ite
        (Primrec.eq.comp (Primrec.list_length.comp (hallExt_prim.comp Primrec.snd)) (Primrec.const 0))
        (Primrec.const true) (Primrec.const false))
    have hallStep : Primrec (fun q : (Nat × Nat) × (Bool × List Bool) =>
        q.2.1 && (q.2.2.getD q.1.1 false == headBit q.1.1 q.1.2)) := by
      have hbit : Primrec (fun q : (Nat × Nat) × (Bool × List Bool) =>
          q.2.2.getD q.1.1 false) :=
        (primrec_list_getD false).comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
      have heqB : Primrec (fun q : (Nat × Nat) × (Bool × List Bool) =>
          if q.2.2.getD q.1.1 false = headBit q.1.1 q.1.2 then true else false) :=
        Primrec.ite (Primrec.eq.comp hbit (hheadBit_prim.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.snd.comp Primrec.fst)))
          (Primrec.const true) (Primrec.const false)
      exact (Primrec.and.comp (Primrec.fst.comp Primrec.snd) heqB).of_eq (fun q => by
        cases q.2.2.getD q.1.1 false <;> cases headBit q.1.1 q.1.2 <;> simp)
    have hall : Primrec (fun p : Nat × Nat =>
        (allConsistentExt p.2).all (fun tbl => tbl.getD p.1 false == headBit p.1 p.2)) := by
      have hfold := Primrec.list_foldl (hallExt_prim.comp Primrec.snd) (Primrec.const true) hallStep.to₂
      refine hfold.of_eq (fun p => ?_)
      have haux : ∀ (ls : List (List Bool)) (acc : Bool),
          ls.foldl (fun b tbl => b && (tbl.getD p.1 false == headBit p.1 p.2)) acc =
          (acc && ls.all (fun tbl => tbl.getD p.1 false == headBit p.1 p.2)) := by
        intro ls
        induction ls with
        | nil => intro acc; simp
        | cons tbl rest ihr =>
            intro acc
            simp only [List.foldl_cons, List.all_cons, ihr, Bool.and_assoc]
      simpa using haux (allConsistentExt p.2) true
    exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hgeL hgeK) hne0) hall).of_eq
      (fun p => by
        dsimp only [consensusAt]
        by_cases h1 : L ≤ p.2 <;> by_cases h2 : p.1 + 1 ≤ p.2 <;>
          by_cases h3 : (allConsistentExt p.2).length = 0 <;>
          simp only [h1, h2, h3, decide_true, decide_false, ↓reduceIte, Bool.not_true, Bool.not_false,
            Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, not_true_eq_false,
            not_false_eq_true, ne_eq])
  have hg0_mem_ext : ∀ M : Nat, L ≤ M →
      List.ofFn (fun i : Fin M => g₀ i.val) ∈ allConsistentExt M := by
    intro M hLM
    simp only [allConsistentExt, List.mem_filter, mem_allBitVecs_iff, List.length_ofFn, true_and,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · apply List.ext_getElem (by simp [pref, hLM])
      intro i hi1 _
      have hiL : i < L := by simpa [hLM] using hi1
      simp only [pref, List.getElem_take, List.getElem_ofFn]
    · have hg0_cons := tableConsistent_of_freqConsistent hg₀ M
      simpa [wordToNat_natToWord] using hg0_cons
  have hdom : ∀ k : Nat, (Nat.rfind (fun M => Part.some (consensusAt k M))).Dom := by
    intro k
    apply Nat.rfind_dom.mpr
    rcases hall_agree_exists k with ⟨M, hM, hall⟩
    have hLM : L ≤ M := le_trans (le_max_left _ _) hM
    have hKM : k + 1 ≤ M := le_trans (le_max_right _ _) hM
    have hmem0 := hg0_mem_ext M hLM
    have hlenPos : (allConsistentExt M).length ≠ 0 :=
      Nat.ne_of_gt (List.length_pos_of_mem hmem0)
    have hhead_mem : (allConsistentExt M).getD 0 [] ∈ allConsistentExt M := by
      have hpos : 0 < (allConsistentExt M).length := Nat.pos_of_ne_zero hlenPos
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
      exact List.getElem_mem hpos
    have hhead_eq : headBit k M = g₀ k := by
      have h1 := List.all_eq_true.mp hall _ hhead_mem
      simpa [headBit] using h1
    refine ⟨M, ?_, fun {_} _ => trivial⟩
    have hpart : (Part.some (consensusAt k M)) = Part.some true := by
      congr 1
      simp only [consensusAt, decide_eq_true hLM, decide_eq_true hKM, decide_eq_true hlenPos,
        Bool.and_self, Bool.true_and, hhead_eq]
      exact hall
    simp [hpart]
  have hrfind : Partrec (fun k : Nat => Nat.rfind (fun M => Part.some (consensusAt k M))) :=
    Partrec.rfind hconsensus_prim.to_comp.partrec
  have hMk_comp : Computable (fun k : Nat =>
      (Nat.rfind (fun M => Part.some (consensusAt k M))).get (hdom k)) := by
    rw [Computable]
    refine hrfind.of_eq (fun k => ?_)
    exact (Part.some_get (hdom k)).symm
  have hg0_comp : Computable g₀ := by
    have hcomp : Computable (fun k : Nat =>
        headBit k ((Nat.rfind (fun M => Part.some (consensusAt k M))).get (hdom k))) :=
      hheadBit_prim.to_comp.comp Computable.id hMk_comp
    refine hcomp.of_eq (fun k => ?_)
    set M := (Nat.rfind (fun M => Part.some (consensusAt k M))).get (hdom k)
    have hspec : consensusAt k M = true := by
      have hmem := Nat.rfind_spec (Part.get_mem (hdom k))
      simpa using hmem
    simp only [consensusAt, Bool.and_eq_true, decide_eq_true_eq] at hspec
    have hLM : L ≤ M := hspec.1.1.1
    have hKM : k + 1 ≤ M := hspec.1.1.2
    have hall := List.all_eq_true.mp hspec.2
    have hmem0 := hg0_mem_ext M hLM
    have hagree := hall _ hmem0
    have hget0 : (List.ofFn (fun i : Fin M => g₀ i.val)).getD k false = g₀ k := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
      simp
    rw [hget0, beq_iff_eq] at hagree
    exact hagree.symm
  rcases hdiam (fun k => A (natToWord k)) hA_mem g₀ hg₀ with ⟨F, _, hF⟩
  let diffList : List Nat := (F.filter (fun i => A (natToWord i) ≠ g₀ i)).toList
  have hmemDiff_prim : Primrec (fun k : Nat => decide (k ∈ diffList)) :=
    listMemNat_primrec.comp Primrec.id (Primrec.const diffList)
  have hpatched : Computable (fun k : Nat => bif decide (k ∈ diffList) then !g₀ k else g₀ k) :=
    Computable.cond hmemDiff_prim.to_comp (Primrec.not.to_comp.comp hg0_comp) hg0_comp
  refine hpatched.of_eq (fun k => ?_)
  by_cases heq : A (natToWord k) = g₀ k
  · have hnot : k ∉ diffList := by
      simp [diffList, heq]
    simp [hnot, heq]
  · have hmem : k ∈ diffList := by
      simp only [diffList, Finset.mem_toList, Finset.mem_filter]
      exact ⟨hF k heq, heq⟩
    simp only [hmem, decide_true, Bool.cond_true]
    cases h1 : A (natToWord k) <;> cases h2 : g₀ k <;> simp [h1, h2] at heq ⊢

/-! ## Section 3: Sharp `2 * m ≤ n` Converse (`leftCut` and Undecidability) -/

/-- Total lexicographic order on binary words (`[] ≤ w`, `false :: _ < true :: _`). -/
def lexLe : Word → Word → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a = b then lexLe xs ys else !a

/-- Reflexivity of `lexLe`. -/
@[simp] theorem lexLe_refl : ∀ w : Word, lexLe w w = true
  | [] => rfl
  | _ :: xs => by simp [lexLe, lexLe_refl xs]

/-- Totality of `lexLe`: for any two words `x, y`, either `lexLe x y = true` or `lexLe y x = true`. -/
theorem lexLe_total : ∀ x y : Word, lexLe x y = true ∨ lexLe y x = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | a :: xs, b :: ys => by
      by_cases hab : a = b
      · subst hab; simp [lexLe, lexLe_total xs ys]
      · cases a <;> cases b <;> simp [lexLe] at hab ⊢

/-- Left cut of an infinite binary sequence `α : Nat → Bool`: `leftCut α x = true` iff
`x ≤_lex [α 0, …, α (x.length - 1)]`. -/
def leftCut (α : Nat → Bool) (x : Word) : Bool :=
  lexLe x (List.ofFn (fun i : Fin x.length => α i.val))

/-- Downward closure of `leftCut α` under `lexLe`. -/
theorem leftCut_downward (α : Nat → Bool) :
    ∀ x y : Word, lexLe x y = true → leftCut α y = true → leftCut α x = true := by
  intro x
  induction x generalizing α with
  | nil =>
      intro _ _ _
      rfl
  | cons a xs ih =>
      intro y hxy hy
      cases y with
      | nil => simp [lexLe] at hxy
      | cons b ys =>
          simp only [leftCut, List.length_cons, List.ofFn_succ, Fin.val_zero, Fin.val_succ,
            lexLe] at hy ⊢
          by_cases hab : a = b
          · subst hab
            simp only [lexLe, ↓reduceIte] at hxy
            by_cases ha : a = α 0
            · simp only [ha, ↓reduceIte] at hy ⊢
              exact ih (fun i => α (i + 1)) ys hxy hy
            · simp only [ha, ↓reduceIte] at hy ⊢
              exact hy
          · simp only [lexLe, hab, ↓reduceIte] at hxy
            have haF : a = false := by cases a <;> simp at hxy; rfl
            have hbT : b = true := by cases b <;> simp [haF] at hab ⊢
            subst haF; subst hbT
            have hα0 : α 0 = true := by
              cases h0 : α 0
              · simp [h0] at hy
              · rfl
            simp [hα0]

/-- Injectivity of `α ↦ leftCut α`: distinct binary sequences induce distinct left-cut languages. -/
theorem leftCut_injective : Function.Injective leftCut := by
  have hlex_append : ∀ (p : Word) (a b : Bool), lexLe (p ++ [a]) (p ++ [b]) = (!a || b) := by
    intro p a b
    induction p with
    | nil => cases a <;> cases b <;> rfl
    | cons c cs ih => simp [lexLe, ih]
  intro α β h
  funext k
  by_contra hne
  have hex : ∃ m : Nat, α m ≠ β m := ⟨k, hne⟩
  let m := Nat.find hex
  have hm_ne : α m ≠ β m := Nat.find_spec hex
  have hm_lt : ∀ i < m, α i = β i := fun i hi => by
    by_contra hne_i
    exact Nat.find_min hex hi hne_i
  let prefM : Word := List.ofFn (fun i : Fin m => α i.val)
  let w : Word := prefM ++ [true]
  have hval : ∀ γ : Nat → Bool, (∀ i < m, γ i = α i) → leftCut γ w = γ m := by
    intro γ hγ
    have hlen : w.length = m + 1 := by simp [w, prefM]
    have hpref : List.ofFn (fun i : Fin w.length => γ i.val) = prefM ++ [γ m] := by
      apply List.ext_getElem (by simp [prefM, hlen])
      intro i hi1 _
      have hi1' : i < m + 1 := by simpa [hlen] using hi1
      by_cases hlt : i < m
      · rw [List.getElem_append_left (by simp [prefM, hlt])]
        simp only [List.getElem_ofFn, prefM]
        exact hγ i hlt
      · have heq : i = m := by omega
        subst i
        rw [List.getElem_append_right (by simp [prefM])]
        simp [prefM]
    unfold leftCut
    rw [hpref]
    change lexLe (prefM ++ [true]) (prefM ++ [γ m]) = γ m
    rw [hlex_append]
    cases γ m <;> rfl
  have hα := hval α (fun _ _ => rfl)
  have hβ := hval β (fun i hi => (hm_lt i hi).symm)
  have heq_w : leftCut α w = leftCut β w := congrFun h w
  rw [hα, hβ] at heq_w
  exact hm_ne heq_w

/-- Lexicographic comparison `lexLe (fstWord z) (sndWord z)` is computable in `CorePolyTimeFn`. -/
theorem core_lexLe : CorePolyTimeFn (fun z : Word => [lexLe (fstWord z) (sndWord z)]) := by
  -- State: `pairWord (pairWord xRem yRem) decided` where `decided` is `[]` (undecided),
  -- `[true]`, or `[false]`.
  let stepFn : Bool → Word → Word → Word := fun _ st _ =>
    let xy := fstWord st
    let x := fstWord xy
    let y := sndWord xy
    let dec := sndWord st
    if !dec.isEmpty then st
    else if x.isEmpty then pairWord (pairWord [] []) [true]
    else if y.isEmpty then pairWord (pairWord [] []) [false]
    else if x.headD false = y.headD false then
      pairWord (pairWord x.tail y.tail) []
    else
      pairWord (pairWord [] []) [!(x.headD false)]
  have hstep : CorePolyTimeFn (fun p : Word =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hst := core_fst_of core_snd
    have hxy := core_fst_of hst
    have hx := core_fst_of hxy
    have hy := core_snd_of hxy
    have hdec := core_snd_of hst
    have hxHead := core_comp core_headBit hx
    have hyHead := core_comp core_headBit hy
    have hnotXHead : CorePolyTimeFn (fun p => [!(fstWord (fstWord (fstWord (sndWord p)))).headD false]) := by
      have hite := core_ite (core_eq hxHead (core_const [true]))
        (core_const [false]) (core_const [true])
      refine CorePolyTimeFn.of_eq hite (fun p => ?_)
      cases fstWord (fstWord (fstWord (sndWord p))) with
      | nil => simp
      | cons b _ => cases b <;> simp
    have hbody :=
      core_ite (core_isNil_of hdec)
        (core_ite (core_isNil_of hx) (core_const (pairWord (pairWord [] []) [true]))
          (core_ite (core_isNil_of hy) (core_const (pairWord (pairWord [] []) [false]))
            (core_ite (core_eq hxHead hyHead)
              (core_pair (core_pair (core_tailW_of hx) (core_tailW_of hy)) (core_const []))
              (core_pair (core_const (pairWord [] [])) hnotXHead))))
        hst
    refine CorePolyTimeFn.of_eq hbody (fun p => ?_)
    dsimp only [stepFn]
    cases hd : (sndWord (fstWord (sndWord p))).isEmpty with
    | false => simp
    | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hx' : fstWord (fstWord (fstWord (sndWord p))) with
        | nil => simp
        | cons a xs =>
            cases hy' : sndWord (fstWord (fstWord (sndWord p))) with
            | nil => simp
            | cons b ys =>
                by_cases hab : a = b <;> simp [hab]
  let xsFn : Word → Word := fun z => true :: fstWord z
  have hxs : CorePolyTimeFn xsFn := core_consBit_of core_fst true
  let initFn : Word → Word := fun z => pairWord (pairWord (fstWord z) (sndWord z)) []
  have hinit : CorePolyTimeFn initFn :=
    core_pair (core_pair core_fst core_snd) (core_const [])
  have hloop := core_loopBits_bounded hxs hinit hstep
    (fun z st => ∃ x y dec, st = pairWord (pairWord x y) dec ∧
      x.length ≤ z.length ∧ y.length ≤ z.length ∧ dec.length ≤ 1)
    10 1
    (fun z => ⟨fstWord z, sndWord z, [], rfl, fstWord_length_le z, sndWord_length_le z, Nat.zero_le 1⟩)
    (fun z _ st ⟨x, y, dec, hst, hxle, hyle, hdle⟩ => by
      subst hst
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length]
        simp only [Nat.pow_one]
        omega
      · dsimp only [stepFn]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        split_ifs with h1 h2 h3 h4
        · exact ⟨x, y, dec, rfl, hxle, hyle, hdle⟩
        · exact ⟨[], [], [true], rfl, Nat.zero_le _, Nat.zero_le _, Nat.le_refl 1⟩
        · exact ⟨[], [], [false], rfl, Nat.zero_le _, Nat.zero_le _, Nat.le_refl 1⟩
        · exact ⟨x.tail, y.tail, [], rfl, Nat.le_trans (by simp) hxle,
            Nat.le_trans (by simp) hyle, Nat.zero_le 1⟩
        · exact ⟨[], [], [!(x.headD false)], rfl, Nat.zero_le _, Nat.zero_le _, Nat.le_refl 1⟩)
  refine CorePolyTimeFn.of_eq (core_snd_of hloop) (fun z => ?_)
  have hfold_dec : ∀ (bs : Word) (x y : Word) (b : Bool),
      sndWord (bs.foldl (fun a c => stepFn c a z) (pairWord (pairWord x y) [b])) = [b] := by
    intro bs
    induction bs with
    | nil => intro x y b; simp
    | cons c bs ih =>
        intro x y b
        rw [List.foldl_cons]
        have h1 : stepFn c (pairWord (pairWord x y) [b]) z = pairWord (pairWord x y) [b] := by
          simp [stepFn]
        rw [h1]
        exact ih x y b
  have hfold_main : ∀ (bs x y : Word), x.length < bs.length →
      sndWord (bs.foldl (fun a c => stepFn c a z) (pairWord (pairWord x y) [])) = [lexLe x y] := by
    intro bs
    induction bs with
    | nil => intro x y hlt; simp at hlt
    | cons c bs ih =>
        intro x y hlt
        rw [List.foldl_cons]
        cases x with
        | nil =>
            have h1 : stepFn c (pairWord (pairWord [] y) []) z = pairWord (pairWord [] []) [true] := by
              simp [stepFn]
            rw [h1]
            exact hfold_dec bs [] [] true
        | cons a xs =>
            cases y with
            | nil =>
                have h1 : stepFn c (pairWord (pairWord (a :: xs) []) []) z =
                    pairWord (pairWord [] []) [false] := by
                  simp [stepFn]
                rw [h1]
                exact hfold_dec bs [] [] false
            | cons b ys =>
                by_cases hab : a = b
                · have h1 : stepFn c (pairWord (pairWord (a :: xs) (b :: ys)) []) z =
                      pairWord (pairWord xs ys) [] := by
                    simp [stepFn, hab]
                  rw [h1]
                  simpa [lexLe, hab] using ih xs ys (by simp at hlt; omega)
                · have h1 : stepFn c (pairWord (pairWord (a :: xs) (b :: ys)) []) z =
                      pairWord (pairWord [] []) [!a] := by
                    simp [stepFn, hab]
                  rw [h1]
                  simpa [lexLe, hab] using hfold_dec bs [] [] (!a)
  exact hfold_main (true :: fstWord z) (fstWord z) (sndWord z) (by simp)

/-- Every left cut `leftCut α` is `P`-selective (via the fixed selector `minLex`). -/
theorem leftCut_inPSelective (α : Nat → Bool) : InPSelective (leftCut α) := by
  let sel : Word → Word := fun z => if lexLe (fstWord z) (sndWord z) then fstWord z else sndWord z
  have hsel : CorePolyTimeFn sel := by
    have hite := core_ite core_lexLe core_fst core_snd
    refine CorePolyTimeFn.of_eq hite (fun z => ?_)
    cases h : lexLe (fstWord z) (sndWord z) <;> simp [sel, h]
  refine ⟨sel, hsel, fun x y => ?_⟩
  simp only [sel, fstWord_pairWord, sndWord_pairWord]
  cases h : lexLe x y with
  | true =>
      refine ⟨Or.inl rfl, fun hor => ?_⟩
      rcases hor with hx | hy
      · exact hx
      · exact leftCut_downward α x y h hy
  | false =>
      have hyx : lexLe y x = true := (lexLe_total x y).resolve_left (by simp [h])
      refine ⟨Or.inr rfl, fun hor => ?_⟩
      rcases hor with hx | hy
      · exact leftCut_downward α y x hyx hx
      · exact hy

/-- Every left cut `leftCut α` belongs to `PF(m, 2 * m)` for every `m : Nat` (by pairing the
`2 * m` inputs into `m` disjoint pairs and applying the `PF(1, 2)` selector to each pair). -/
theorem leftCut_inPFreq_double (m : Nat) (α : Nat → Bool) :
    InPFreq m (2 * m) (leftCut α) := by
  have h12 : InPFreq 1 2 (leftCut α) := inPSelective_implies_inPFreq_one_two (leftCut_inPSelective α)
  rcases h12 with ⟨f2, hf2, hcons2⟩
  let pairAt (j : Nat) (z : Word) : Word :=
    encodeTuple [nthTupleWord (2 * j) z, nthTupleWord (2 * j + 1) z]
  have hpairAt : ∀ j : Nat, CorePolyTimeFn (pairAt j) := fun j =>
    core_pair (core_nthTupleWord (2 * j))
      (core_pair (core_nthTupleWord (2 * j + 1)) (core_const []))
  -- Build concatenated output of `m` pairs recursively in `CorePolyTimeFn`.
  have hbuild : ∀ r : Nat, ∃ fr : Word → Word, CorePolyTimeFn fr ∧
      ∀ z : Word, fr z = (List.ofFn (fun j : Fin r => f2 (pairAt j.val z))).flatten := by
    intro r
    induction r with
    | zero =>
        exact ⟨fun _ => [], core_const [], fun _ => rfl⟩
    | succ r ih =>
        rcases ih with ⟨fr, hfr, hfr_eq⟩
        let fr' : Word → Word := fun z => fr z ++ f2 (pairAt r z)
        have hfr' : CorePolyTimeFn fr' := core_append hfr (core_comp hf2 (hpairAt r))
        refine ⟨fr', hfr', fun z => ?_⟩
        rw [show fr' z = fr z ++ f2 (pairAt r z) from rfl, hfr_eq z]
        have hsnoc : List.ofFn (fun j : Fin (r + 1) => f2 (pairAt j.val z)) =
            List.ofFn (fun j : Fin r => f2 (pairAt j.val z)) ++ [f2 (pairAt r z)] := by
          apply List.ext_getElem (by simp)
          intro i hi1 _
          have hi1' : i < r + 1 := by simpa using hi1
          by_cases hlt : i < r
          · rw [List.getElem_append_left (by simp [hlt])]
            simp only [List.getElem_ofFn]
          · have heq : i = r := by omega
            subst i
            rw [List.getElem_append_right (by simp)]
            simp only [List.getElem_ofFn, List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
        rw [hsnoc, List.flatten_append, List.flatten_singleton]
  rcases hbuild m with ⟨fm, hfm, hfm_eq⟩
  refine ⟨fm, hfm, fun xs hdist => ?_⟩
  set z := encodeTuple (List.ofFn xs)
  have hpair_spec : ∀ (j : Fin m),
      let pxs : Fin 2 → Word := ![xs ⟨2 * j.val, by omega⟩, xs ⟨2 * j.val + 1, by omega⟩]
      (f2 (pairAt j.val z)).length = 2 ∧
      1 ≤ listHammingAgree (f2 (pairAt j.val z)) [leftCut α (pxs 0), leftCut α (pxs 1)] := by
    intro j
    let pxs : Fin 2 → Word := ![xs ⟨2 * j.val, by omega⟩, xs ⟨2 * j.val + 1, by omega⟩]
    have hdp : PairwiseDistinct pxs := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exfalso
        have hfin := hdist hab
        have hv := congrArg Fin.val hfin
        dsimp at hv
        omega
      · exfalso
        have hfin := hdist hab
        have hv := congrArg Fin.val hfin
        dsimp at hv
        omega
      · rfl
    have hp_eq : pairAt j.val z = encodeTuple (List.ofFn pxs) := by
      have h0 : nthTupleWord (2 * j.val) z = xs ⟨2 * j.val, by omega⟩ :=
        nthTupleWord_ofFn xs ⟨2 * j.val, by omega⟩
      have h1 : nthTupleWord (2 * j.val + 1) z = xs ⟨2 * j.val + 1, by omega⟩ :=
        nthTupleWord_ofFn xs ⟨2 * j.val + 1, by omega⟩
      simp [pairAt, h0, h1, pxs, List.ofFn_succ, encodeTuple]
    have hcv : charVec (leftCut α) pxs = [leftCut α (pxs 0), leftCut α (pxs 1)] := by
      simp [charVec, List.ofFn_succ]
    have hsp := hcons2 pxs hdp
    rw [← hp_eq, hcv] at hsp
    exact hsp
  have hind : ∀ r : Nat, (hr : r ≤ m) →
      let outR := (List.ofFn (fun j : Fin r => f2 (pairAt j.val z))).flatten
      let cvR := List.ofFn (fun i : Fin (2 * r) => leftCut α (xs ⟨i.val, by omega⟩))
      outR.length = 2 * r ∧ r ≤ listHammingAgree outR cvR := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
        rcases ih (by omega) with ⟨hlenR, hagrR⟩
        have hps := hpair_spec ⟨r, by omega⟩
        have hout_eq : (List.ofFn (fun j : Fin (r + 1) => f2 (pairAt j.val z))).flatten =
            (List.ofFn (fun j : Fin r => f2 (pairAt j.val z))).flatten ++ f2 (pairAt r z) := by
          have hsnoc : List.ofFn (fun j : Fin (r + 1) => f2 (pairAt j.val z)) =
              List.ofFn (fun j : Fin r => f2 (pairAt j.val z)) ++ [f2 (pairAt r z)] := by
            apply List.ext_getElem (by simp)
            intro i hi1 _
            have hi1' : i < r + 1 := by simpa using hi1
            by_cases hlt : i < r
            · rw [List.getElem_append_left (by simp [hlt])]
              simp only [List.getElem_ofFn]
            · have heq : i = r := by omega
              subst i
              rw [List.getElem_append_right (by simp)]
              simp only [List.getElem_ofFn, List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
          rw [hsnoc, List.flatten_append, List.flatten_singleton]
        have hcv_eq : List.ofFn (fun i : Fin (2 * (r + 1)) => leftCut α (xs ⟨i.val, by omega⟩)) =
            List.ofFn (fun i : Fin (2 * r) => leftCut α (xs ⟨i.val, by omega⟩)) ++
              [leftCut α (xs ⟨2 * r, by omega⟩), leftCut α (xs ⟨2 * r + 1, by omega⟩)] := by
          apply List.ext_getElem (by simp)
          intro i hi1 _
          have hi1' : i < 2 * (r + 1) := by simp only [List.length_ofFn] at hi1; exact hi1
          by_cases hlt : i < 2 * r
          · rw [List.getElem_append_left (by simp [hlt])]
            simp only [List.getElem_ofFn]
          · have hge : (List.ofFn (fun i : Fin (2 * r) => leftCut α (xs ⟨i.val, by omega⟩))).length ≤ i := by
              simp; omega
            rw [List.getElem_append_right hge]
            simp only [List.length_ofFn]
            by_cases h0 : i = 2 * r
            · subst i
              simp only [List.getElem_ofFn, Nat.sub_self, List.getElem_cons_zero]
            · have h1 : i = 2 * r + 1 := by omega
              subst i
              simp only [List.getElem_ofFn, Nat.add_sub_cancel_left, List.getElem_cons_succ,
                List.getElem_cons_zero]
        refine ⟨?_, ?_⟩
        · rw [hout_eq, List.length_append, hlenR, hps.1]; omega
        · rw [hout_eq, hcv_eq, listHammingAgree_append (by simp [hlenR])]
          have h1 : 1 ≤ listHammingAgree (f2 (pairAt r z))
              [leftCut α (xs ⟨2 * r, by omega⟩), leftCut α (xs ⟨2 * r + 1, by omega⟩)] := hps.2
          omega
  rcases hind m (Nat.le_refl m) with ⟨hlenM, hagrM⟩
  have hcvM : List.ofFn (fun i : Fin (2 * m) => leftCut α (xs ⟨i.val, by omega⟩)) =
      charVec (leftCut α) xs := by
    simp [charVec]
  rw [hfm_eq z, ← hcvM]
  exact ⟨hlenM, hagrM⟩

/-- Every left cut `leftCut α` belongs to `PF(m, n)` whenever `2 * m ≤ n`. -/
theorem leftCut_inPFreq_half {m n : Nat} (h : 2 * m ≤ n) (α : Nat → Bool) :
    InPFreq m n (leftCut α) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * m + k := ⟨n - 2 * m, by omega⟩
  induction k with
  | zero => simpa using leftCut_inPFreq_double m α
  | succ k ih => exact inPFreq_mono_n_right (ih (by omega))

/-- Explicit Cantor-diagonalized binary prefix `diagPrefix k` whose induced sequence `diagSeq` has
an undecidable left cut. -/
noncomputable def diagPrefix : Nat → Word
  | 0 => []
  | k + 1 =>
      let pref := diagPrefix k
      let w := pref ++ [true]
      let bit : Bool :=
        if Classical.dec (∃ c : Nat.Partrec.Code, Encodable.decode k = some c ∧
            (1 : Nat) ∈ c.eval (wordToNat w)) |>.decide then false else true
      pref ++ [bit]

/-- `diagPrefix k` has exact length `k`. -/
@[simp] theorem diagPrefix_length : ∀ k : Nat, (diagPrefix k).length = k
  | 0 => rfl
  | k + 1 => by simp [diagPrefix, diagPrefix_length k]

/-- The `k`-th bit of the Cantor-diagonalized binary sequence `diagSeq`. -/
noncomputable def diagSeq (k : Nat) : Bool :=
  (diagPrefix (k + 1)).getD k false

/-- Prefix agreement: `List.ofFn (fun i : Fin k => diagSeq i.val) = diagPrefix k`. -/
theorem diagSeq_prefix : ∀ k : Nat, List.ofFn (fun i : Fin k => diagSeq i.val) = diagPrefix k := by
  have htake : ∀ r₁ r₂ : Nat, r₁ ≤ r₂ → (diagPrefix r₂).take r₁ = diagPrefix r₁ := by
    intro r₁ r₂ hle
    induction hle with
    | refl =>
        exact List.take_of_length_le (Nat.le_of_eq (diagPrefix_length r₁))
    | @step m hle ih =>
        dsimp only [diagPrefix]
        rw [List.take_append_of_le_length (by rw [diagPrefix_length]; exact hle), ih]
  intro k
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  have hik : i < k := by simpa using hi1
  simp only [List.getElem_ofFn, diagSeq]
  have htk := htake (i + 1) k (by omega)
  let p1 := diagPrefix (i + 1)
  let pk := diagPrefix k
  let pkTake := pk.take (i + 1)
  have hlen1 : p1.length = i + 1 := diagPrefix_length (i + 1)
  have htk' : pkTake = p1 := htk
  have hlenTake : pkTake.length = i + 1 := by rw [htk', hlen1]
  have hgetD : p1.getD i false = p1[i]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < p1.length)]
  change p1.getD i false = pk[i]'hi2
  rw [hgetD]
  have h1 : pkTake[i]'(by omega) = pk[i]'hi2 := List.getElem_take
  rw [← h1]
  congr 1
  exact htk'.symm

/-- Evaluation of `leftCut diagSeq` on the `k`-th probe word `diagPrefix k ++ [true]` equals
`diagSeq k`. -/
theorem leftCut_diagSeq_probe (k : Nat) :
    leftCut diagSeq (diagPrefix k ++ [true]) = diagSeq k := by
  unfold leftCut
  have hlen : (diagPrefix k ++ [true]).length = k + 1 := by simp
  have hpref : List.ofFn (fun i : Fin (diagPrefix k ++ [true]).length => diagSeq i.val) =
      diagPrefix k ++ [diagSeq k] := by
    have h1 := diagSeq_prefix (k + 1)
    have h2 : diagPrefix (k + 1) = diagPrefix k ++ [diagSeq k] := by
      have hlen' : (diagPrefix (k + 1)).length = k + 1 := diagPrefix_length (k + 1)
      apply List.ext_getElem (by simp [hlen'])
      intro i hi1 hi2
      have hik : i < k + 1 := by simpa [hlen'] using hi1
      by_cases hlt : i < k
      · rw [List.getElem_append_left (by simp [hlt])]
        have htk : (diagPrefix (k + 1)).take k = diagPrefix k := by
          dsimp only [diagPrefix]
          rw [List.take_append_of_le_length (by simp)]
          exact List.take_of_length_le (Nat.le_of_eq (diagPrefix_length k))
        let p := diagPrefix (k + 1)
        let q := diagPrefix k
        let pTake := p.take k
        have htk' : pTake = q := htk
        have hlenTake : pTake.length = k := by rw [htk', diagPrefix_length]
        have hget : pTake[i]'(by omega) = p[i]'hi1 := List.getElem_take
        change p[i]'hi1 = q[i]'(by rw [diagPrefix_length]; exact hlt)
        rw [← hget]
        congr 1
      · have heq : i = k := by omega
        subst i
        rw [List.getElem_append_right (by simp)]
        simp [diagSeq, List.getD_eq_getElem?_getD]
    rw [← h2, ← h1]
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    simp
  rw [hpref]
  have hlex_append : ∀ (p : Word) (a b : Bool), lexLe (p ++ [a]) (p ++ [b]) = (!a || b) := by
    intro p a b
    induction p with
    | nil => cases a <;> cases b <;> rfl
    | cons c cs ih => simp [lexLe, ih]
  rw [hlex_append]
  cases diagSeq k <;> rfl

/-- `leftCut diagSeq` is undecidable (`¬ Computable (fun k => leftCut diagSeq (natToWord k))`). -/
theorem leftCut_diagSeq_not_computable :
    ¬ Computable (fun k : Nat => leftCut diagSeq (natToWord k)) := by
  intro hcomp
  have hnat : Computable (fun k : Nat => bif leftCut diagSeq (natToWord k) then (1 : Nat) else 0) :=
    Computable.cond hcomp (Computable.const 1) (Computable.const 0)
  have hpart : Nat.Partrec (fun k : Nat => Part.some (if leftCut diagSeq (natToWord k) then 1 else 0)) := by
    have h1 : Nat.Partrec (fun k : Nat => Part.some (bif leftCut diagSeq (natToWord k) then (1 : Nat) else 0)) :=
      Partrec.nat_iff.mp hnat.partrec
    have h2 : (fun k : Nat => Part.some (bif leftCut diagSeq (natToWord k) then (1 : Nat) else 0)) =
        (fun k : Nat => Part.some (if leftCut diagSeq (natToWord k) = true then 1 else 0)) := by
      funext k; cases leftCut diagSeq (natToWord k) <;> rfl
    exact h2 ▸ h1
  rcases Nat.Partrec.Code.exists_code.mp hpart with ⟨c, hc⟩
  let k := Encodable.encode c
  let w := diagPrefix k ++ [true]
  have heval : c.eval (wordToNat w) = Part.some (if leftCut diagSeq w then 1 else 0) := by
    have h := congrFun hc (wordToNat w)
    simpa [natToWord_wordToNat] using h
  have hprobe := leftCut_diagSeq_probe k
  have hdiag_def : diagSeq k =
      if (Classical.dec (∃ c' : Nat.Partrec.Code, Encodable.decode k = some c' ∧
          (1 : Nat) ∈ c'.eval (wordToNat w))).decide then false else true := by
    unfold diagSeq
    dsimp only [diagPrefix]
    let b : Bool :=
      if (Classical.dec (∃ c' : Nat.Partrec.Code, Encodable.decode k = some c' ∧
          (1 : Nat) ∈ c'.eval (wordToNat w))).decide then false else true
    have hlen : (diagPrefix k).length = k := diagPrefix_length k
    have hlt : k < (diagPrefix k ++ [b]).length := by simp [hlen]
    change (diagPrefix k ++ [b]).getD k false = b
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_append_right (by omega)]
    simp [hlen]
  by_cases hmem : (1 : Nat) ∈ c.eval (wordToNat w)
  · have hex : ∃ c' : Nat.Partrec.Code, Encodable.decode k = some c' ∧
        (1 : Nat) ∈ c'.eval (wordToNat w) := ⟨c, Encodable.encodek c, hmem⟩
    have hF : diagSeq k = false := by
      rw [hdiag_def]
      have hd : (Classical.dec (∃ c' : Nat.Partrec.Code, Encodable.decode k = some c' ∧
          (1 : Nat) ∈ c'.eval (wordToNat w))).decide = true := by
        cases hdec : (Classical.dec (∃ c' : Nat.Partrec.Code, Encodable.decode k = some c' ∧
            (1 : Nat) ∈ c'.eval (wordToNat w))) with
        | isFalse hnot => exact absurd hex hnot
        | isTrue _ => rfl
      rw [hd]; rfl
    rw [hprobe, hF] at heval
    rw [heval] at hmem
    simp at hmem
  · have hno : ¬ ∃ c' : Nat.Partrec.Code, Encodable.decode k = some c' ∧
        (1 : Nat) ∈ c'.eval (wordToNat w) := by
      rintro ⟨c', hc', h1⟩
      rw [Encodable.encodek c] at hc'
      cases hc'
      exact hmem h1
    have hT : diagSeq k = true := by
      rw [hdiag_def]
      have hd : (Classical.dec (∃ c' : Nat.Partrec.Code, Encodable.decode k = some c' ∧
          (1 : Nat) ∈ c'.eval (wordToNat w))).decide = false := by
        cases hdec : (Classical.dec (∃ c' : Nat.Partrec.Code, Encodable.decode k = some c' ∧
            (1 : Nat) ∈ c'.eval (wordToNat w))) with
        | isFalse _ => rfl
        | isTrue ht => exact absurd ht hno
      rw [hd]; rfl
    rw [hprobe, hT] at heval
    have h1 : (1 : Nat) ∈ c.eval (wordToNat w) := by simp [heval]
    exact hmem h1

/-- **Sharp `2 * m ≤ n` Undecidability Theorem (`bks95_half_freq_undecidable`):**
Whenever `2 * m ≤ n`, there exists an undecidable language in `PF(m, n)`. -/
theorem bks95_half_freq_undecidable {m n : Nat} (h : 2 * m ≤ n) :
    ∃ A : Word → Bool, InPFreq m n A ∧ ¬ Computable (fun k : Nat => A (natToWord k)) :=
  ⟨leftCut diagSeq, leftCut_inPFreq_half h diagSeq, leftCut_diagSeq_not_computable⟩

/-- **Trakhtenbrot–BKS Exact `m / n = 1 / 2` Computability Phase Transition:**
Every language in `PF(m, n)` is computable when `2 * m > n` (and `m ≤ n`), whereas every pair
`(m, n)` with `2 * m ≤ n` contains an undecidable language in `PF(m, n)`. -/
theorem bks95_trakhtenbrot_phase_transition (m n : Nat) (hmn : m ≤ n) :
    (n < 2 * m → ∀ A : Word → Bool, InPFreq m n A → Computable (fun k => A (natToWord k))) ∧
    (2 * m ≤ n → ∃ A : Word → Bool, InPFreq m n A ∧ ¬ Computable (fun k => A (natToWord k))) :=
  ⟨fun hmaj _ hA => bks95_majority_freq_recursive hmn hmaj hA,
   fun hle => bks95_half_freq_undecidable hle⟩

/-! ## Section 4: Unconditional `P ⊊ PF(n - 1, n)` Tower-Padding Separation -/

/-- Super-exponentially growing tower length sequence ensuring `towerLen (k + 1)` dominates
polynomial runtimes `(k + 1) * (towerLen k + 2 * k + 4) ^ (k + 1)` at stage `k`. -/
def towerLen : Nat → Nat
  | 0 => 4
  | k + 1 => (towerLen k + 2 * k + 4) ^ (k + 2)

/-- `towerLen k` is always at least `4`. -/
theorem towerLen_ge_four : ∀ k : Nat, 4 ≤ towerLen k
  | 0 => Nat.le_refl 4
  | k + 1 => by
      have ih := towerLen_ge_four k
      have hbase : 4 ≤ towerLen k + 2 * k + 4 := by omega
      have hpow : 4 ^ 1 ≤ (towerLen k + 2 * k + 4) ^ (k + 2) :=
        Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ k + 2))
          (Nat.pow_le_pow_left hbase (k + 2))
      simpa [towerLen] using hpow

/-- `towerLen` grows strictly faster than `towerLen k + 2 * k + 4`. -/
theorem towerLen_succ_gt (k : Nat) : towerLen k + 2 * k + 4 < towerLen (k + 1) := by
  have hbase : 4 ≤ towerLen k + 2 * k + 4 := by have := towerLen_ge_four k; omega
  have h1 : (towerLen k + 2 * k + 4) * 2 ≤ (towerLen k + 2 * k + 4) ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_left _ (by omega)
  have h2 : (towerLen k + 2 * k + 4) ^ 2 ≤ (towerLen k + 2 * k + 4) ^ (k + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  change towerLen k + 2 * k + 4 < (towerLen k + 2 * k + 4) ^ (k + 2)
  omega

/-- Strict monotonicity of `towerLen`. -/
theorem towerLen_strictMono : StrictMono towerLen :=
  strictMono_nat_of_lt_succ fun k => by
    have h := towerLen_succ_gt k
    omega

/-- `k < towerLen k` for every `k : Nat`. -/
theorem lt_towerLen : ∀ k : Nat, k < towerLen k
  | 0 => by decide
  | k + 1 => by
      have ih := lt_towerLen k
      have h := towerLen_succ_gt k
      omega

/-- Canonical tower string at tag `tag : Word`: pairs `tag` with `towerLen (wordToNat tag)` ones. -/
def towerStr (tag : Word) : Word :=
  pairWord tag (List.replicate (towerLen (wordToNat tag)) true)

/-- Exact bit-length of `towerStr tag`. -/
theorem towerStr_length (tag : Word) :
    (towerStr tag).length = 2 * tag.length + 1 + towerLen (wordToNat tag) := by
  simp only [towerStr, pairWord_length, List.length_replicate]
  omega

/-- `towerStr` is strictly length-increasing in `wordToNat tag`. -/
theorem towerStr_length_lt_of_wordToNat_lt {t₁ t₂ : Word} (h : wordToNat t₁ < wordToNat t₂) :
    (towerStr t₁).length < (towerStr t₂).length := by
  have hlen1 : t₁.length ≤ wordToNat t₁ := length_le_wordToNat t₁
  have hsucc : towerLen (wordToNat t₁) + 2 * wordToNat t₁ + 4 < towerLen (wordToNat t₁ + 1) :=
    towerLen_succ_gt (wordToNat t₁)
  have hmono : towerLen (wordToNat t₁ + 1) ≤ towerLen (wordToNat t₂) :=
    towerLen_strictMono.monotone (by omega)
  rw [towerStr_length t₁, towerStr_length t₂]
  omega

/-- `towerStr` has strictly monotone length: equal lengths of two tower strings force equal tags. -/
theorem towerStr_eq_of_length_eq {t₁ t₂ : Word} (h : (towerStr t₁).length = (towerStr t₂).length) :
    t₁ = t₂ := by
  rcases Nat.lt_trichotomy (wordToNat t₁) (wordToNat t₂) with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (towerStr_length_lt_of_wordToNat_lt hlt))
  · exact wordToNat_injective heq
  · exact absurd h.symm (Nat.ne_of_lt (towerStr_length_lt_of_wordToNat_lt hgt))

/-- If `|towerStr t₁| < |towerStr t₂|`, then `towerLen (wordToNat t₁ + 1) ≤ (towerStr t₂).length`. -/
theorem towerLen_succ_le_of_towerStr_lt {t₁ t₂ : Word}
    (h : (towerStr t₁).length < (towerStr t₂).length) :
    towerLen (wordToNat t₁ + 1) ≤ (towerStr t₂).length := by
  have hlt : wordToNat t₁ < wordToNat t₂ := by
    by_contra hge
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
    · have ht := wordToNat_injective heq
      subst ht; exact Nat.lt_irrefl _ h
    · exact Nat.lt_asymm h (towerStr_length_lt_of_wordToNat_lt hgt)
  have hmono : towerLen (wordToNat t₁ + 1) ≤ towerLen (wordToNat t₂) :=
    towerLen_strictMono.monotone (by omega)
  rw [towerStr_length t₂]
  omega

/-- Universal tower-padded diagonal language `towerDiagLang`: accepts `x = towerStr tag` iff the
physical universal simulator `evalBMCodeBounded` on program `fstWord tag` and input `x` with budget
`towerLen (wordToNat tag + 1)` does not output a word starting with `true`. -/
def towerDiagLang (x : Word) : Bool :=
  if x = towerStr (fstWord x) then
    let tag := fstWord x
    let k := wordToNat tag
    !((evalBMCodeBounded (towerLen (k + 1)) 0 (fstWord tag) x).headD false)
  else
    false

/-- Helper: whenever `BinaryMachine.evaluate p x T = some b` and `T ≤ T' + 1`, the physical
universal simulator `evalBMCodeBounded T' 0 (encBMProg p) x` outputs a word starting with `b`. -/
theorem evalBMCodeBounded_headD_of_evaluate {p : PNP.BinaryMachine.Program} {x : Word}
    {T T' : Nat} {b : Bool} (heval : PNP.BinaryMachine.evaluate p x T = some b)
    (hle : T ≤ T' + 1) :
    (evalBMCodeBounded T' 0 (encBMProg p) x).headD false = b := by
  rw [evalBMCodeBounded_eq]
  simp only [Nat.pow_zero, Nat.mul_one]
  rcases (PNP.BinaryMachine.evaluate_spec p x T b).mp heval with ⟨t, ht, final, hexec, hhalt⟩
  have hrun : (PNP.BinaryMachine.boundedRun p (T' + 1) (PNP.BinaryMachine.initial x)).1 = final := by
    rw [PNP.BinaryMachine.boundedRun_eq]
    exact congrArg Prod.fst (PNP.ClockedSearch.run_of_executes_to_halt _ hexec
      (PNP.BinaryMachine.haltOutput_halts p final hhalt) (T' + 1) (Nat.le_trans ht hle))
  unfold evalTransducer haltWordOutput
  rw [hrun]
  unfold PNP.BinaryMachine.haltOutput at hhalt
  cases hl : PNP.BinaryMachine.lookup p final.1 final.2.2.1 with
  | none => simp [hl] at hhalt
  | some ins =>
      simp only [hl, Option.bind_some] at hhalt
      split_ifs at hhalt with ho
      have hisHalt : isHaltConfig p final = true := by
        unfold isHaltConfig
        simp [hl, ho]
      have hhead : final.2.2.1 = some b := hhalt
      simp [hisHalt, tapeWord, hhead, PNP.HeytingFPBinaryBridge.readTapePrefix]

/-- **Unconditional Diagonal Lower Bound (`towerDiagLang_not_inP`):**
`towerDiagLang` does not belong to `InP`. -/
theorem towerDiagLang_not_inP : ¬ InP towerDiagLang := by
  rintro ⟨p, c, d, hp⟩
  let progW := encBMProg p
  let tag := pairWord progW (List.replicate (c + d + 2) true)
  let x := towerStr tag
  let k := wordToNat tag
  have hfst_x : fstWord x = tag := fstWord_pairWord tag _
  have hfst_tag : fstWord tag = progW := fstWord_pairWord progW _
  have hx_eq : x = towerStr (fstWord x) := by rw [hfst_x]
  have htag_len : c + d + 2 ≤ tag.length := by
    simp only [tag, pairWord_length, List.length_replicate]
    omega
  have hk_ge : c + d + 2 ≤ k := Nat.le_trans htag_len (length_le_wordToNat tag)
  have hlen_x : x.length + 1 ≤ towerLen k + 2 * k + 4 := by
    change (towerStr tag).length + 1 ≤ towerLen k + 2 * k + 4
    rw [towerStr_length tag]
    have htl := length_le_wordToNat tag
    change 2 * tag.length + 1 + towerLen k + 1 ≤ towerLen k + 2 * k + 4
    omega
  have hbud : c * (x.length + 1) ^ d ≤ towerLen (k + 1) := by
    have hc_le : c ≤ towerLen k + 2 * k + 4 := by have := towerLen_ge_four k; omega
    have hbase_pos : 1 ≤ towerLen k + 2 * k + 4 := by have := towerLen_ge_four k; omega
    have h1 : (x.length + 1) ^ d ≤ (towerLen k + 2 * k + 4) ^ d := Nat.pow_le_pow_left hlen_x d
    have h2 : c * (x.length + 1) ^ d ≤ (towerLen k + 2 * k + 4) * (towerLen k + 2 * k + 4) ^ d :=
      Nat.mul_le_mul hc_le h1
    have h3 : (towerLen k + 2 * k + 4) * (towerLen k + 2 * k + 4) ^ d =
        (towerLen k + 2 * k + 4) ^ (d + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h4 : (towerLen k + 2 * k + 4) ^ (d + 1) ≤ (towerLen k + 2 * k + 4) ^ (k + 2) :=
      Nat.pow_le_pow_right hbase_pos (by omega)
    exact Nat.le_trans h2 (by rw [h3]; exact h4)
  have heval_p := hp x
  have hsim := evalBMCodeBounded_headD_of_evaluate heval_p (Nat.le_trans hbud (Nat.le_succ _))
  have hdiag : towerDiagLang x = !((evalBMCodeBounded (towerLen (k + 1)) 0 progW x).headD false) := by
    unfold towerDiagLang
    rw [show (if x = towerStr (fstWord x) then
        !((evalBMCodeBounded (towerLen (wordToNat (fstWord x) + 1)) 0 (fstWord (fstWord x)) x).headD false)
        else false) =
        !((evalBMCodeBounded (towerLen (wordToNat (fstWord x) + 1)) 0 (fstWord (fstWord x)) x).headD false) from
      by split_ifs; rfl]
    rw [hfst_x, hfst_tag]
  rw [hsim] at hdiag
  cases h : towerDiagLang x <;> simp [h] at hdiag

/-! ### Unary Capped Arithmetic Gadgets in `CorePolyTimeFn` for `towerDiagLang` -/

/-- Unary truncation: computes `List.replicate (min a.length cap.length) true`. -/
def unaryMin (a cap : Word) : Word :=
  List.replicate (min a.length cap.length) true

/-- `unaryMin (fstWord z) (sndWord z)` is computable in `CorePolyTimeFn`. -/
theorem core_unaryMin : CorePolyTimeFn (fun z : Word => unaryMin (fstWord z) (sndWord z)) := by
  let stepFn : Bool → Word → Word → Word := fun _ st _ =>
    let remA := fstWord st
    let rest := sndWord st
    let remC := fstWord rest
    let out := sndWord rest
    if remA.isEmpty || remC.isEmpty then st
    else pairWord remA.tail (pairWord remC.tail (true :: out))
  have hstep : CorePolyTimeFn (fun p : Word =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hst := core_fst_of core_snd
    have hremA := core_fst_of hst
    have hrest := core_snd_of hst
    have hremC := core_fst_of hrest
    have hout := core_snd_of hrest
    have hbody := core_ite (core_isNil_of hremA) hst
      (core_ite (core_isNil_of hremC) hst
        (core_pair (core_tailW_of hremA) (core_pair (core_tailW_of hremC) (core_consBit_of hout true))))
    refine CorePolyTimeFn.of_eq hbody (fun p => ?_)
    dsimp only [stepFn]
    cases (fstWord (fstWord (sndWord p))).isEmpty <;>
      cases (fstWord (sndWord (fstWord (sndWord p)))).isEmpty <;> simp
  have hinit : CorePolyTimeFn (fun z => pairWord (fstWord z) (pairWord (sndWord z) [])) :=
    core_pair core_fst (core_pair core_snd (core_const []))
  have hloop := core_loopBits_bounded core_fst hinit hstep
    (fun z st => ∃ rA rC out, st = pairWord rA (pairWord rC out) ∧
      rA.length + out.length = (fstWord z).length ∧ rC.length + out.length = (sndWord z).length)
    8 1
    (fun z => ⟨fstWord z, sndWord z, [], rfl, by simp, by simp⟩)
    (fun z _ st ⟨rA, rC, out, hst, hA, hC⟩ => by
      subst hst
      have h1 := fstWord_length_le z
      have h2 := sndWord_length_le z
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length]; simp only [Nat.pow_one]; omega
      · dsimp only [stepFn]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        cases rA with
        | nil => exact ⟨[], rC, out, rfl, hA, hC⟩
        | cons a as =>
            cases rC with
            | nil => exact ⟨a :: as, [], out, rfl, hA, hC⟩
            | cons c cs =>
                refine ⟨as, cs, true :: out, rfl, ?_, ?_⟩
                · simp at hA ⊢; omega
                · simp at hC ⊢; omega)
  refine CorePolyTimeFn.of_eq (core_snd_of (core_snd_of hloop)) (fun z => ?_)
  have hfold : ∀ (bs rA rC out : Word), rA.length ≤ bs.length →
      sndWord (sndWord (bs.foldl (fun a b => stepFn b a z) (pairWord rA (pairWord rC out)))) =
        List.replicate (min rA.length rC.length) true ++ out := by
    intro bs
    induction bs with
    | nil =>
        intro rA rC out hle
        have hrA : rA = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
        subst hrA; simp
    | cons b bs ih =>
        intro rA rC out hle
        rw [List.foldl_cons]
        cases rA with
        | nil =>
            have h1 : stepFn b (pairWord [] (pairWord rC out)) z = pairWord [] (pairWord rC out) := by
              simp [stepFn]
            rw [h1]
            simpa using ih [] rC out (Nat.zero_le _)
        | cons a as =>
            cases rC with
            | nil =>
                have hconst : ∀ (l : Word),
                    sndWord (sndWord (l.foldl (fun st c => stepFn c st z)
                      (pairWord (a :: as) (pairWord [] out)))) = out := by
                  intro l
                  induction l with
                  | nil => simp
                  | cons c ls ihl =>
                      rw [List.foldl_cons]
                      have h1 : stepFn c (pairWord (a :: as) (pairWord [] out)) z =
                          pairWord (a :: as) (pairWord [] out) := by
                        simp [stepFn]
                      rw [h1]
                      exact ihl
                have h1 : stepFn b (pairWord (a :: as) (pairWord [] out)) z =
                    pairWord (a :: as) (pairWord [] out) := by
                  simp [stepFn]
                rw [h1]
                simpa using hconst bs
            | cons c cs =>
                have h1 : stepFn b (pairWord (a :: as) (pairWord (c :: cs) out)) z =
                    pairWord as (pairWord cs (true :: out)) := by
                  simp [stepFn]
                rw [h1, ih as cs (true :: out) (by simp at hle; omega)]
                have hmin_s : min (as.length + 1) (cs.length + 1) = min as.length cs.length + 1 := by
                  omega
                simp only [List.length_cons, hmin_s]
                clear ih hle h1 hmin_s
                induction (min as.length cs.length) with
                | zero => rfl
                | succ m ihm =>
                    rw [List.replicate_succ, List.cons_append, ihm, ← List.cons_append,
                      ← List.replicate_succ]
  simpa [unaryMin] using hfold (fstWord z) (fstWord z) (sndWord z) [] (Nat.le_refl _)

/-- Unary length comparison `a.length ≤ b.length` in `CorePolyTimeFn`. -/
theorem core_lenLe : CorePolyTimeFn (fun z : Word => [decide ((fstWord z).length ≤ (sndWord z).length)]) := by
  have hmin := core_unaryMin
  have hlenA : CorePolyTimeFn (fun z : Word => List.replicate (fstWord z).length true) :=
    CorePolyTimeFn.of_eq (core_comp core_negateWord (core_comp core_zeroOfLen core_fst))
      (fun z => by simp [negateWord])
  have heq := core_eq hmin hlenA
  refine CorePolyTimeFn.of_eq heq (fun z => ?_)
  by_cases hle : (fstWord z).length ≤ (sndWord z).length
  · simp [unaryMin, hle]
  · have hlt : (sndWord z).length < (fstWord z).length := Nat.lt_of_not_le hle
    have hne : unaryMin (fstWord z) (sndWord z) ≠ List.replicate (fstWord z).length true := by
      intro heq'
      have hl := congrArg List.length heq'
      simp only [unaryMin, List.length_replicate] at hl
      omega
    simp [hle, hne]

/-- Checks whether every bit of `w` is `true` (`w = List.replicate w.length true`). -/
theorem core_allTrue : CorePolyTimeFn (fun w : Word => [decide (w = List.replicate w.length true)]) := by
  have htrues : CorePolyTimeFn (fun w : Word => List.replicate w.length true) :=
    CorePolyTimeFn.of_eq (core_comp core_negateWord core_zeroOfLen) (fun w => by simp [negateWord])
  refine CorePolyTimeFn.of_eq (core_eq core_id htrues) (fun w => ?_)
  by_cases h : w = List.replicate w.length true
  · have hbeq : (w == List.replicate w.length true) = true := beq_iff_eq.mpr h
    rw [hbeq, decide_eq_true h]
  · have hbeq : (w == List.replicate w.length true) = false :=
      Bool.eq_false_iff.mpr (fun ht => h (beq_iff_eq.mp ht))
    rw [hbeq, decide_eq_false h]

/-- Capped unary multiplication `List.replicate (min (a.length * b.length) cap.length) true`. -/
def cappedMul (a b cap : Word) : Word :=
  List.replicate (min (a.length * b.length) cap.length) true

/-- `cappedMul` is computable in `CorePolyTimeFn` on `pairWord a (pairWord b cap)`. -/
theorem core_cappedMul : CorePolyTimeFn (fun z : Word =>
    cappedMul (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))) := by
  let stepFn : Bool → Word → Word → Word := fun _ acc z =>
    unaryMin (acc ++ fstWord (sndWord z)) (sndWord (sndWord z))
  have hstep : CorePolyTimeFn (fun p : Word =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := core_fst_of core_snd
    have hz := core_snd_of core_snd
    have hb := core_fst_of (core_snd_of hz)
    have hcap := core_snd_of (core_snd_of hz)
    exact CorePolyTimeFn.of_eq (core_comp core_unaryMin (core_pair (core_append hacc hb) hcap))
      (fun p => by simp [stepFn])
  have hloop := core_loopBits_bounded core_fst (core_const []) hstep
    (fun z acc => acc.length ≤ (sndWord (sndWord z)).length)
    2 1
    (fun _ => Nat.zero_le _)
    (fun z _ acc hacc => by
      have hcap_le : (sndWord (sndWord z)).length ≤ z.length :=
        Nat.le_trans (sndWord_length_le _) (sndWord_length_le _)
      refine ⟨by simp only [Nat.pow_one]; omega, ?_⟩
      simp only [stepFn, unaryMin, List.length_replicate]
      exact Nat.min_le_right _ _)
  refine CorePolyTimeFn.of_eq hloop (fun z => ?_)
  set b := fstWord (sndWord z)
  set cap := sndWord (sndWord z)
  have hfold : ∀ (xs : Word) (n : Nat),
      xs.foldl (fun acc _ => unaryMin (acc ++ b) cap) (List.replicate (min n cap.length) true) =
        List.replicate (min (n + xs.length * b.length) cap.length) true := by
    intro xs
    induction xs with
    | nil => intro n; simp
    | cons _ xs ih =>
        intro n
        rw [List.foldl_cons]
        have hstep1 : unaryMin (List.replicate (min n cap.length) true ++ b) cap =
            List.replicate (min (n + b.length) cap.length) true := by
          simp only [unaryMin, List.length_append, List.length_replicate]
          congr 1; omega
        rw [hstep1, ih (n + b.length)]
        have harith : n + b.length + xs.length * b.length = n + (xs.length + 1) * b.length := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        simp only [List.length_cons, harith]
  have h0 := hfold (fstWord z) 0
  simpa [stepFn, cappedMul] using h0

/-- Capped unary exponentiation `List.replicate (min (base.length ^ e.length) cap.length) true`. -/
def cappedPow (base e cap : Word) : Word :=
  List.replicate (min (base.length ^ e.length) cap.length) true

/-- `cappedPow` is computable in `CorePolyTimeFn` on `pairWord base (pairWord e cap)`. -/
theorem core_cappedPow : CorePolyTimeFn (fun z : Word =>
    cappedPow (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))) := by
  let stepFn : Bool → Word → Word → Word := fun _ acc z =>
    cappedMul acc (fstWord z) (sndWord (sndWord z))
  have hstep : CorePolyTimeFn (fun p : Word =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := core_fst_of core_snd
    have hz := core_snd_of core_snd
    have hbase := core_fst_of hz
    have hcap := core_snd_of (core_snd_of hz)
    exact CorePolyTimeFn.of_eq
      (core_comp core_cappedMul (core_pair hacc (core_pair hbase hcap)))
      (fun p => by simp [stepFn])
  have hinit : CorePolyTimeFn (fun z => unaryMin [true] (sndWord (sndWord z))) :=
    CorePolyTimeFn.of_eq
      (core_comp core_unaryMin (core_pair (core_const [true]) (core_snd_of core_snd)))
      (fun z => by simp)
  have hloop := core_loopBits_bounded (core_fst_of core_snd) hinit hstep
    (fun z acc => acc.length ≤ (sndWord (sndWord z)).length)
    2 1
    (fun z => by simp [unaryMin])
    (fun z _ acc hacc => by
      have hcap_le : (sndWord (sndWord z)).length ≤ z.length :=
        Nat.le_trans (sndWord_length_le _) (sndWord_length_le _)
      refine ⟨by simp only [Nat.pow_one]; omega, ?_⟩
      simp only [stepFn, cappedMul, List.length_replicate]
      exact Nat.min_le_right _ _)
  refine CorePolyTimeFn.of_eq hloop (fun z => ?_)
  set base := fstWord z
  set cap := sndWord (sndWord z)
  have hfold : ∀ (xs : Word) (a : Nat),
      xs.foldl (fun acc _ => cappedMul acc base cap) (List.replicate (min a cap.length) true) =
        List.replicate (min (a * base.length ^ xs.length) cap.length) true := by
    intro xs
    induction xs with
    | nil => intro a; simp
    | cons _ xs ih =>
        intro a
        rw [List.foldl_cons]
        have hmin : min (min a cap.length * base.length) cap.length =
            min (a * base.length) cap.length := by
          by_cases ha : a ≤ cap.length
          · rw [Nat.min_eq_left ha]
          · have hlt : cap.length < a := Nat.lt_of_not_le ha
            rw [Nat.min_eq_right (Nat.le_of_lt hlt)]
            cases hb : base.length with
            | zero => simp
            | succ b' =>
                have h1 : cap.length ≤ cap.length * (b' + 1) :=
                  Nat.le_mul_of_pos_right _ (Nat.succ_pos b')
                have h2 : cap.length ≤ a * (b' + 1) :=
                  Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.le_of_lt hlt))
                rw [Nat.min_eq_right h1, Nat.min_eq_right h2]
        have hstep1 : cappedMul (List.replicate (min a cap.length) true) base cap =
            List.replicate (min (a * base.length) cap.length) true := by
          simp only [cappedMul, List.length_replicate, hmin]
        rw [hstep1, ih (a * base.length)]
        simp only [List.length_cons, Nat.pow_succ', ← Nat.mul_assoc]
  have h0 := hfold (fstWord (sndWord z)) 1
  simpa [stepFn, cappedPow, unaryMin] using h0

/-- Capped `wordToNat`: computes `List.replicate (min (wordToNat w) cap.length) true`. -/
def cappedWordToNat (w cap : Word) : Word :=
  List.replicate (min (wordToNat w) cap.length) true

/-- Reversing a word is computable in `CorePolyTimeFn`. -/
theorem core_reverse : CorePolyTimeFn (fun w : Word => w.reverse) := by
  let stepFn : Bool → Word → Word → Word := fun b st _ =>
    let rem := fstWord st
    let out := sndWord st
    pairWord rem.tail (if rem.isEmpty then out else b :: out)
  have hstep : CorePolyTimeFn (fun p : Word =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hst := core_fst_of core_snd
    have hrem := core_fst_of hst
    have hout := core_snd_of hst
    have hbit := core_comp core_headBit core_fst
    have hcons := core_ite (core_eq hbit (core_const [true]))
      (core_consBit_of hout true) (core_consBit_of hout false)
    have hnewOut := core_ite (core_isNil_of hrem) hout hcons
    refine CorePolyTimeFn.of_eq (core_pair (core_tailW_of hrem) hnewOut) (fun p => ?_)
    dsimp only [stepFn]
    cases (fstWord (fstWord (sndWord p))).isEmpty with
    | true => simp
    | false =>
        cases fstWord p with
        | nil => simp
        | cons b _ => cases b <;> simp
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u st => ∃ rem out, st = pairWord rem out ∧ rem.length + out.length = u.length)
    3 1
    (fun u => ⟨u, [], rfl, by simp⟩)
    (fun u b st ⟨rem, out, hst, hlen⟩ => by
      subst hst
      refine ⟨by rw [pairWord_length]; simp only [Nat.pow_one]; omega, ?_⟩
      dsimp only [stepFn]
      rw [fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], out, rfl, by simpa using hlen⟩
      | cons r rs =>
          refine ⟨rs, b :: out, rfl, ?_⟩
          simp only [List.length_cons] at hlen ⊢; omega)
  refine CorePolyTimeFn.of_eq (core_snd_of hloop) (fun u => ?_)
  have hfold : ∀ (xs rem out : Word), xs.length ≤ rem.length →
      sndWord (xs.foldl (fun a b => stepFn b a u) (pairWord rem out)) = xs.reverse ++ out := by
    intro xs
    induction xs with
    | nil => intro rem out _; simp
    | cons x xs ih =>
        intro rem out hle
        cases rem with
        | nil => simp at hle
        | cons r rs =>
            simp only [List.foldl_cons, stepFn, fstWord_pairWord, sndWord_pairWord,
              List.tail_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            rw [ih rs (x :: out) (by simp at hle; omega)]
            simp [List.reverse_cons, List.append_assoc]
  simpa using hfold u u [] (Nat.le_refl _)

/-- `cappedWordToNat (fstWord z) (sndWord z)` is computable in `CorePolyTimeFn`. -/
theorem core_cappedWordToNat :
    CorePolyTimeFn (fun z : Word => cappedWordToNat (fstWord z) (sndWord z)) := by
  let stepFn : Bool → Word → Word → Word := fun b acc z =>
    unaryMin (acc ++ acc ++ if b then [true, true] else [true]) (sndWord z)
  have hstep : CorePolyTimeFn (fun p : Word =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := core_fst_of core_snd
    have hz := core_snd_of core_snd
    have hcap := core_snd_of hz
    have hbit := core_comp core_headBit core_fst
    have hinc := core_ite (core_eq hbit (core_const [true]))
      (core_const [true, true]) (core_const [true])
    have hsum := core_append (core_append hacc hacc) hinc
    refine CorePolyTimeFn.of_eq (core_comp core_unaryMin (core_pair hsum hcap)) (fun p => ?_)
    dsimp only [stepFn]
    cases fstWord p with
    | nil => simp
    | cons b _ => cases b <;> simp
  have hloop := core_loopBits_bounded (core_comp core_reverse core_fst) (core_const []) hstep
    (fun z acc => acc.length ≤ (sndWord z).length)
    2 1
    (fun _ => Nat.zero_le _)
    (fun z _ acc hacc => by
      have hc := sndWord_length_le z
      refine ⟨by simp only [Nat.pow_one]; omega, ?_⟩
      simp only [stepFn, unaryMin, List.length_replicate]
      exact Nat.min_le_right _ _)
  refine CorePolyTimeFn.of_eq hloop (fun z => ?_)
  set cap := sndWord z
  have hfold : ∀ (w : Word),
      w.reverse.foldl (fun acc b => unaryMin (acc ++ acc ++ if b then [true, true] else [true]) cap) [] =
        List.replicate (min (wordToNat w) cap.length) true := by
    intro w
    induction w with
    | nil => simp [wordToNat]
    | cons b ws ih =>
        rw [List.reverse_cons, List.foldl_append, ih]
        simp only [List.foldl_cons, List.foldl_nil, unaryMin, List.length_append,
          List.length_replicate]
        cases b with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_singleton, wordToNat]
            congr 1; omega
        | true =>
            simp only [↓reduceIte, List.length_cons, List.length_nil, wordToNat]
            congr 1; omega
  exact hfold (fstWord z)

/-- Capped `towerLen`: computes `List.replicate (min (towerLen k.length) cap.length) true`. -/
def cappedTowerLen (k cap : Word) : Word :=
  List.replicate (min (towerLen k.length) cap.length) true

/-- `cappedTowerLen (fstWord z) (sndWord z)` is computable in `CorePolyTimeFn`. -/
theorem core_cappedTowerLen :
    CorePolyTimeFn (fun z : Word => cappedTowerLen (fstWord z) (sndWord z)) := by
  -- State: `pairWord rem (pairWord cur j)` with `rem.length + j.length = (fstWord z).length`.
  let stepFn : Bool → Word → Word → Word := fun _ st z =>
    let rem := fstWord st
    let cj := sndWord st
    let cur := fstWord cj
    let j := sndWord cj
    let cap := sndWord z
    if rem.isEmpty then st
    else
      let base := unaryMin (cur ++ j ++ j ++ [true, true, true, true]) cap
      let nxt := cappedPow base (true :: true :: j) cap
      pairWord rem.tail (pairWord nxt (true :: j))
  have hstep : CorePolyTimeFn (fun p : Word =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hst := core_fst_of core_snd
    have hrem := core_fst_of hst
    have hcj := core_snd_of hst
    have hcur := core_fst_of hcj
    have hj := core_snd_of hcj
    have hz := core_snd_of core_snd
    have hcap := core_snd_of hz
    have hbaseIn := core_append (core_append (core_append hcur hj) hj)
      (core_const [true, true, true, true])
    have hbase := core_comp core_unaryMin (core_pair hbaseIn hcap)
    have hexp := core_consBit_of (core_consBit_of hj true) true
    have hnxt := core_comp core_cappedPow (core_pair hbase (core_pair hexp hcap))
    have hbody := core_ite (core_isNil_of hrem) hst
      (core_pair (core_tailW_of hrem) (core_pair hnxt (core_consBit_of hj true)))
    refine CorePolyTimeFn.of_eq hbody (fun p => ?_)
    dsimp only [stepFn]
    cases (fstWord (fstWord (sndWord p))).isEmpty <;> simp
  have hinit : CorePolyTimeFn (fun z =>
      pairWord (fstWord z) (pairWord (unaryMin [true, true, true, true] (sndWord z)) [])) :=
    CorePolyTimeFn.of_eq
      (core_pair core_fst
        (core_pair (core_comp core_unaryMin (core_pair (core_const [true, true, true, true]) core_snd))
          (core_const [])))
      (fun z => by simp)
  have hloop := core_loopBits_bounded core_fst hinit hstep
    (fun z st => ∃ rem cur j, st = pairWord rem (pairWord cur j) ∧
      rem.length + j.length = (fstWord z).length ∧ cur.length ≤ (sndWord z).length)
    10 1
    (fun z => ⟨fstWord z, unaryMin [true, true, true, true] (sndWord z), [], rfl,
      by simp, by simp [unaryMin]⟩)
    (fun z _ st ⟨rem, cur, j, hst, hlen, hcur⟩ => by
      subst hst
      have h1 := fstWord_length_le z
      have h2 := sndWord_length_le z
      refine ⟨by rw [pairWord_length, pairWord_length]; simp only [Nat.pow_one]; omega, ?_⟩
      dsimp only [stepFn]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], cur, j, rfl, hlen, hcur⟩
      | cons r rs =>
          refine ⟨rs, _, true :: j, rfl, ?_, ?_⟩
          · simp only [List.length_cons] at hlen ⊢; omega
          · simp only [cappedPow, List.length_replicate]; exact Nat.min_le_right _ _)
  refine CorePolyTimeFn.of_eq (core_fst_of (core_snd_of hloop)) (fun z => ?_)
  set cap := sndWord z
  have hfold : ∀ (xs rem : Word) (j : Nat), xs.length ≤ rem.length →
      fstWord (sndWord (xs.foldl (fun a b => stepFn b a z)
        (pairWord rem (pairWord (List.replicate (min (towerLen j) cap.length) true)
          (List.replicate j true))))) =
        List.replicate (min (towerLen (j + xs.length)) cap.length) true := by
    intro xs
    induction xs with
    | nil =>
        intro rem j _
        simp
    | cons _ xs ih =>
        intro rem j hle
        cases rem with
        | nil => simp at hle
        | cons r rs =>
            simp only [List.foldl_cons, stepFn, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            have hbase_eq : unaryMin (List.replicate (min (towerLen j) cap.length) true ++
                List.replicate j true ++ List.replicate j true ++ [true, true, true, true]) cap =
                List.replicate (min (towerLen j + 2 * j + 4) cap.length) true := by
              simp only [unaryMin, List.length_append, List.length_replicate, List.length_cons,
                List.length_nil]
              congr 1; omega
            have hpow_eq : cappedPow (List.replicate (min (towerLen j + 2 * j + 4) cap.length) true)
                (true :: true :: List.replicate j true) cap =
                List.replicate (min (towerLen (j + 1)) cap.length) true := by
              simp only [cappedPow, List.length_replicate, List.length_cons, towerLen]
              congr 1
              by_cases hleC : towerLen j + 2 * j + 4 ≤ cap.length
              · rw [Nat.min_eq_left hleC]
              · have hltC : cap.length < towerLen j + 2 * j + 4 := Nat.lt_of_not_le hleC
                rw [Nat.min_eq_right (Nat.le_of_lt hltC)]
                cases hc : cap.length with
                | zero => simp
                | succ c' =>
                    have hc_pos : 1 ≤ c' + 1 := Nat.succ_pos c'
                    have h1 : c' + 1 ≤ (c' + 1) ^ (j + 2) :=
                      Nat.le_self_pow (by omega) (c' + 1)
                    have h2 : (c' + 1) ^ (j + 2) ≤ (towerLen j + 2 * j + 4) ^ (j + 2) :=
                      Nat.pow_le_pow_left (by omega) (j + 2)
                    rw [Nat.min_eq_right h1, Nat.min_eq_right (Nat.le_trans h1 h2)]
            have hj_eq : true :: List.replicate j true = List.replicate (j + 1) true := by
              rw [List.replicate_succ]
            rw [hbase_eq, hpow_eq, hj_eq]
            have hnext := ih rs (j + 1) (by simp at hle; omega)
            rw [show j + 1 + xs.length = j + (xs.length + 1) by omega] at hnext
            exact hnext
  have h0 := hfold (fstWord z) (fstWord z) 0 (Nat.le_refl _)
  have hinit4 : unaryMin [true, true, true, true] cap = List.replicate (min (towerLen 0) cap.length) true := rfl
  simpa [cappedTowerLen, hinit4] using h0

/-- Decides whether `x = towerStr (fstWord x)` in `CorePolyTimeFn`. -/
def isTowerStr (x : Word) : Bool :=
  decide (x = towerStr (fstWord x))

/-- `isTowerStr` is computable in `CorePolyTimeFn`. -/
theorem core_isTowerStr : CorePolyTimeFn (fun x : Word => [isTowerStr x]) := by
  let cap (x : Word) : Word := true :: List.replicate x.length true
  have hcap : CorePolyTimeFn cap :=
    core_consBit_of (CorePolyTimeFn.of_eq (core_comp core_negateWord core_zeroOfLen)
      (fun x => by simp [negateWord])) true
  let kCap (x : Word) : Word := cappedWordToNat (fstWord x) (cap x)
  have hkCap : CorePolyTimeFn kCap :=
    CorePolyTimeFn.of_eq (core_comp core_cappedWordToNat (core_pair core_fst hcap))
      (fun x => by simp [kCap])
  let tCap (x : Word) : Word := cappedTowerLen (kCap x) (cap x)
  have htCap : CorePolyTimeFn tCap :=
    CorePolyTimeFn.of_eq (core_comp core_cappedTowerLen (core_pair hkCap hcap))
      (fun x => by simp [tCap])
  let checkFn : Word → Word := fun x =>
    if x = pairWord (fstWord x) (tCap x) then [true] else [false]
  have hcheck : CorePolyTimeFn checkFn := by
    have heq := core_eq core_id (core_pair core_fst htCap)
    refine CorePolyTimeFn.of_eq heq (fun x => ?_)
    dsimp only [checkFn]
    by_cases h : x = pairWord (fstWord x) (tCap x)
    · have hbeq : (x == pairWord (fstWord x) (tCap x)) = true := beq_iff_eq.mpr h
      rw [hbeq, ite_eq_left_of_eq_true _ _ (eq_true h)]
    · have hbeq : (x == pairWord (fstWord x) (tCap x)) = false :=
        Bool.eq_false_iff.mpr (fun ht => h (beq_iff_eq.mp ht))
      rw [hbeq, ite_eq_right_of_eq_false _ _ (eq_false h)]
  refine CorePolyTimeFn.of_eq hcheck (fun x => ?_)
  have hcap_len : (cap x).length = x.length + 1 := by simp [cap]
  by_cases h : x = towerStr (fstWord x)
  · have htl_lt : towerLen (wordToNat (fstWord x)) < x.length + 1 := by
      have hlen : x.length = (towerStr (fstWord x)).length := congrArg List.length h
      rw [towerStr_length] at hlen; omega
    have hk_lt : wordToNat (fstWord x) < x.length + 1 :=
      Nat.lt_trans (lt_towerLen _) htl_lt
    have hkCap_len : (kCap x).length = wordToNat (fstWord x) := by
      simp [kCap, cappedWordToNat, hcap_len, Nat.min_eq_left (Nat.le_of_lt hk_lt)]
    have htCap_eq : tCap x = List.replicate (towerLen (wordToNat (fstWord x))) true := by
      simp [tCap, cappedTowerLen, hkCap_len, hcap_len, Nat.min_eq_left (Nat.le_of_lt htl_lt)]
    have hpair : x = pairWord (fstWord x) (tCap x) := by
      rw [htCap_eq]; exact h
    dsimp only [checkFn, isTowerStr]
    rw [decide_eq_true h, ite_eq_left_of_eq_true _ _ (eq_true hpair)]
  · have hne : x ≠ pairWord (fstWord x) (tCap x) := by
      intro heq
      have hlen_t : (tCap x).length < x.length := by
        have hlen := congrArg List.length heq
        rw [pairWord_length] at hlen; omega
      have hlt_cap : towerLen (kCap x).length < x.length + 1 := by
        simp only [tCap, cappedTowerLen, List.length_replicate, hcap_len] at hlen_t
        omega
      have hk_le : (kCap x).length < x.length + 1 :=
        Nat.lt_trans (lt_towerLen _) hlt_cap
      have hk_eq : (kCap x).length = wordToNat (fstWord x) := by
        simp only [kCap, cappedWordToNat, List.length_replicate, hcap_len] at hk_le ⊢
        omega
      rw [hk_eq] at hlt_cap
      have ht_eq : tCap x = List.replicate (towerLen (wordToNat (fstWord x))) true := by
        simp only [tCap, cappedTowerLen, hk_eq, hcap_len]
        rw [Nat.min_eq_left (by omega)]
      rw [ht_eq] at heq
      exact h heq
    dsimp only [checkFn, isTowerStr]
    rw [decide_eq_false h, ite_eq_right_of_eq_false _ _ (eq_false hne)]

/-- **Flagship Theorem 2a (`towerDiagLang_inPFreq_pred`):**
For every `n ≥ 2`, `towerDiagLang` belongs to `PF(n - 1, n)`: on any `n` pairwise-distinct words,
every non-tower word is answered `false` exactly, every tower word strictly shorter than the
longest tower word in the tuple is simulated to exact completion by `evalBMCodeBounded` within
the total input length budget, and only the at most one longest tower word is guessed as `false`. -/
theorem towerDiagLang_inPFreq_pred {n : Nat} (hn : 2 ≤ n) :
    InPFreq (n - 1) n towerDiagLang := by
  -- Compute `maxTowerLenWord z`: the longest valid tower word among `nthTupleWord 0 z, …, n - 1`
  -- (or `[]` if none is a tower word).
  let maxTowerPrefix : Nat → Word → Word := fun r z =>
    Nat.rec [] (fun i acc =>
      let wi := nthTupleWord i z
      if isTowerStr wi && acc.length < wi.length then wi else acc) r
  have hmaxTower : ∀ r : Nat, CorePolyTimeFn (maxTowerPrefix r) := by
    intro r
    induction r with
    | zero => exact core_const []
    | succ r ih =>
        have hwi := core_nthTupleWord r
        have hist := core_comp core_isTowerStr hwi
        have hlt := core_comp core_lenLe (core_pair (core_consBit_of ih true) hwi)
        have hite := core_ite hist (core_ite hlt hwi ih) ih
        refine CorePolyTimeFn.of_eq hite (fun z => ?_)
        change (if ([isTowerStr (nthTupleWord r z)].head? == some true) = true then
            if ([decide ((fstWord (pairWord (true :: maxTowerPrefix r z) (nthTupleWord r z))).length ≤
              (sndWord (pairWord (true :: maxTowerPrefix r z) (nthTupleWord r z))).length)].head? == some true) = true
            then nthTupleWord r z else maxTowerPrefix r z
          else maxTowerPrefix r z) =
          if (isTowerStr (nthTupleWord r z) &&
              decide ((maxTowerPrefix r z).length < (nthTupleWord r z).length)) = true then
            nthTupleWord r z else maxTowerPrefix r z
        rw [fstWord_pairWord, sndWord_pairWord]
        cases h1 : isTowerStr (nthTupleWord r z) <;>
          by_cases h2 : (maxTowerPrefix r z).length < (nthTupleWord r z).length <;>
          simp [h2]
  have hmaxTower_spec : ∀ (r : Nat) (z : Word),
      (maxTowerPrefix r z = [] ∨
        ∃ j < r, maxTowerPrefix r z = nthTupleWord j z ∧ isTowerStr (nthTupleWord j z) = true) ∧
      ∀ j < r, isTowerStr (nthTupleWord j z) = true →
        (nthTupleWord j z).length ≤ (maxTowerPrefix r z).length := by
    intro r z
    induction r with
    | zero => exact ⟨Or.inl rfl, fun _ hj => by omega⟩
    | succ r ih =>
        rcases ih with ⟨hor, hle⟩
        change (let wi := nthTupleWord r z;
            let nxt := if isTowerStr wi && (maxTowerPrefix r z).length < wi.length then wi else maxTowerPrefix r z;
            (nxt = [] ∨ ∃ j < r + 1, nxt = nthTupleWord j z ∧ isTowerStr (nthTupleWord j z) = true) ∧
            ∀ j < r + 1, isTowerStr (nthTupleWord j z) = true → (nthTupleWord j z).length ≤ nxt.length)
        dsimp only
        by_cases hcond : isTowerStr (nthTupleWord r z) = true ∧
            (maxTowerPrefix r z).length < (nthTupleWord r z).length
        · simp only [hcond.1, hcond.2, decide_true, Bool.and_self, ↓reduceIte]
          refine ⟨Or.inr ⟨r, Nat.lt_succ_self r, rfl, hcond.1⟩, fun j hj hjt => ?_⟩
          by_cases hjr : j < r
          · exact Nat.le_trans (hle j hjr hjt) (Nat.le_of_lt hcond.2)
          · have heq : j = r := by omega
            subst heq; exact Nat.le_refl _
        · have hcondB : (isTowerStr (nthTupleWord r z) &&
              decide ((maxTowerPrefix r z).length < (nthTupleWord r z).length)) = false := by
            cases h1 : isTowerStr (nthTupleWord r z)
            · simp
            · have h2 : ¬ (maxTowerPrefix r z).length < (nthTupleWord r z).length := fun hc =>
                hcond ⟨h1, hc⟩
              simp [h2]
          simp only [hcondB, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, fun j hj hjt => ?_⟩
          · rcases hor with hnil | ⟨j, hjr, heq, hjt⟩
            · exact Or.inl hnil
            · exact Or.inr ⟨j, Nat.lt_succ_of_lt hjr, heq, hjt⟩
          · by_cases hjr : j < r
            · exact hle j hjr hjt
            · have heq : j = r := by omega
              subst j
              have hnotlt : ¬ (maxTowerPrefix r z).length < (nthTupleWord r z).length :=
                fun hc => hcond ⟨hjt, hc⟩
              omega
  -- Coordinate predictor for slot `i : Fin n`:
  let predCoord (i : Fin n) (z : Word) : Bool :=
    let xi := nthTupleWord i.val z
    let cap := maxTowerPrefix n z
    if isTowerStr xi && decide (xi.length < cap.length) then
      let tag := fstWord xi
      let kPlus1 := true :: cappedWordToNat tag cap
      let bud := cappedTowerLen kPlus1 cap
      !((evalBMCodeBounded bud.length 0 (fstWord tag) xi).headD false)
    else false
  have hpred : ∀ i : Fin n, CorePolyTimeFn (fun z => [predCoord i z]) := fun i => by
    have hxi := core_nthTupleWord i.val
    have hcap := hmaxTower n
    have hist := core_comp core_isTowerStr hxi
    have hlt := core_comp core_lenLe (core_pair (core_consBit_of hxi true) hcap)
    have htag := core_fst_of hxi
    have hkPlus1 : CorePolyTimeFn (fun z => true :: cappedWordToNat (fstWord (nthTupleWord i.val z))
        (maxTowerPrefix n z)) :=
      core_consBit_of (CorePolyTimeFn.of_eq (core_comp core_cappedWordToNat (core_pair htag hcap))
        (fun z => by simp)) true
    have hbud : CorePolyTimeFn (fun z => cappedTowerLen (true :: cappedWordToNat
        (fstWord (nthTupleWord i.val z)) (maxTowerPrefix n z)) (maxTowerPrefix n z)) :=
      CorePolyTimeFn.of_eq (core_comp core_cappedTowerLen (core_pair hkPlus1 hcap))
        (fun z => by simp)
    have hsim := core_evalBMCodeBounded (core_fst_of htag) hxi hbud 0
    have hbit : CorePolyTimeFn (fun z =>
        [!((evalBMCodeBounded (cappedTowerLen (true :: cappedWordToNat (fstWord (nthTupleWord i.val z))
            (maxTowerPrefix n z)) (maxTowerPrefix n z)).length 0
          (fstWord (fstWord (nthTupleWord i.val z))) (nthTupleWord i.val z)).headD false)]) := by
      have hhd := core_comp core_headBit hsim
      have hite := core_ite (core_eq hhd (core_const [true]))
        (core_const [false]) (core_const [true])
      refine CorePolyTimeFn.of_eq hite (fun z => ?_)
      cases evalBMCodeBounded
        (cappedTowerLen (true :: cappedWordToNat (fstWord (nthTupleWord i.val z))
          (maxTowerPrefix n z)) (maxTowerPrefix n z)).length
        0 (fstWord (fstWord (nthTupleWord i.val z))) (nthTupleWord i.val z) with
      | nil => simp
      | cons b _ => cases b <;> simp
    have hite := core_ite hist (core_ite hlt hbit (core_const [false])) (core_const [false])
    refine CorePolyTimeFn.of_eq hite (fun z => ?_)
    dsimp only [predCoord]
    rw [fstWord_pairWord, sndWord_pairWord]
    cases h1 : isTowerStr (nthTupleWord i.val z) <;>
      by_cases h2 : (nthTupleWord i.val z).length < (maxTowerPrefix n z).length <;>
      simp [h2]
  let f : Word → Word := fun z => List.ofFn (fun i : Fin n => predCoord i z)
  have hf : CorePolyTimeFn f := core_bitVec_ofFn predCoord hpred
  refine ⟨f, hf, fun xs hdist => ?_⟩
  set z := encodeTuple (List.ofFn xs)
  refine ⟨by simp [f], ?_⟩
  have herr_exact : ∀ i : Fin n, predCoord i z ≠ towerDiagLang (xs i) →
      isTowerStr (xs i) = true ∧ (xs i).length = (maxTowerPrefix n z).length := by
    intro i herr
    have hxi : nthTupleWord i.val z = xs i := nthTupleWord_ofFn xs i
    have hspecMax := hmaxTower_spec n z
    by_cases hist : isTowerStr (xs i) = true
    · have hle_max : (xs i).length ≤ (maxTowerPrefix n z).length := by
        simpa [hxi] using hspecMax.2 i.val i.isLt (by simpa [hxi] using hist)
      by_cases hlt_max : (xs i).length < (maxTowerPrefix n z).length
      · exfalso
        have hex_j : ∃ j : Fin n, maxTowerPrefix n z = xs j ∧ isTowerStr (xs j) = true := by
          rcases hspecMax.1 with hnil | ⟨j, hj, heq, hjt⟩
          · rw [hnil] at hlt_max; simp at hlt_max
          · refine ⟨⟨j, hj⟩, ?_, ?_⟩
            · rw [heq]
              exact nthTupleWord_ofFn xs ⟨j, hj⟩
            · have hnj : nthTupleWord j z = xs ⟨j, hj⟩ := nthTupleWord_ofFn xs ⟨j, hj⟩
              rwa [hnj] at hjt
        rcases hex_j with ⟨j, hmax_eq, hjt⟩
        have hti : xs i = towerStr (fstWord (xs i)) := of_decide_eq_true hist
        have htj : xs j = towerStr (fstWord (xs j)) := of_decide_eq_true hjt
        have hlt_tower : (towerStr (fstWord (xs i))).length < (towerStr (fstWord (xs j))).length := by
          rw [← hti, ← htj, ← hmax_eq]; exact hlt_max
        have htl_succ_le : towerLen (wordToNat (fstWord (xs i)) + 1) ≤ (maxTowerPrefix n z).length := by
          rw [hmax_eq, htj]
          exact towerLen_succ_le_of_towerStr_lt hlt_tower
        have hk_le : wordToNat (fstWord (xs i)) ≤ (maxTowerPrefix n z).length := by
          have := lt_towerLen (wordToNat (fstWord (xs i)) + 1)
          omega
        have hkPlus1_len : (true :: cappedWordToNat (fstWord (xs i)) (maxTowerPrefix n z)).length =
            wordToNat (fstWord (xs i)) + 1 := by
          simp [cappedWordToNat, Nat.min_eq_left hk_le]
        have hbud_len : (cappedTowerLen (true :: cappedWordToNat (fstWord (xs i)) (maxTowerPrefix n z))
            (maxTowerPrefix n z)).length = towerLen (wordToNat (fstWord (xs i)) + 1) := by
          simp [cappedTowerLen, hkPlus1_len, Nat.min_eq_left htl_succ_le]
        have hpred_eq : predCoord i z = towerDiagLang (xs i) := by
          have hL : predCoord i z =
              !((evalBMCodeBounded (towerLen (wordToNat (fstWord (xs i)) + 1)) 0
                (fstWord (fstWord (xs i))) (xs i)).headD false) := by
            unfold predCoord
            dsimp only
            rw [hxi, hist, decide_eq_true hlt_max, Bool.and_self]
            simp only [↓reduceIte, hbud_len]
          have hR : towerDiagLang (xs i) =
              !((evalBMCodeBounded (towerLen (wordToNat (fstWord (xs i)) + 1)) 0
                (fstWord (fstWord (xs i))) (xs i)).headD false) := by
            unfold towerDiagLang
            rw [ite_eq_left_of_eq_true _ _ (eq_true hti)]
          exact hL.trans hR.symm
        exact herr hpred_eq
      · exact ⟨hist, by omega⟩
    · exfalso
      have histF : isTowerStr (xs i) = false := Bool.eq_false_iff.mpr hist
      have hneT : xs i ≠ towerStr (fstWord (xs i)) := fun heq =>
        hist (decide_eq_true heq)
      have hpF : predCoord i z = false := by simp [predCoord, hxi, histF]
      have hdF : towerDiagLang (xs i) = false := by
        unfold towerDiagLang
        split_ifs with h1
        · exact absurd h1 hneT
        · rfl
      exact herr (hpF.trans hdF.symm)
  have hdist_le1 : listHammingDist (f z) (charVec towerDiagLang xs) ≤ 1 := by
    unfold f charVec
    rw [listHammingDist_ofFn_eq_card]
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    rcases herr_exact i hi with ⟨hti, hli⟩
    rcases herr_exact j hj with ⟨htj, hlj⟩
    have hti' : xs i = towerStr (fstWord (xs i)) := of_decide_eq_true hti
    have htj' : xs j = towerStr (fstWord (xs j)) := of_decide_eq_true htj
    have hlen_eq : (towerStr (fstWord (xs i))).length = (towerStr (fstWord (xs j))).length := by
      rw [← hti', ← htj', hli, hlj]
    have htag_eq : fstWord (xs i) = fstWord (xs j) := towerStr_eq_of_length_eq hlen_eq
    have hxs_eq : xs i = xs j := by rw [hti', htj', htag_eq]
    exact hdist hxs_eq
  have hsum := listHammingDist_add_agree (u := f z) (v := charVec towerDiagLang xs) (by simp [f])
  have hlen_fz : (f z).length = n := by simp [f]
  rw [hlen_fz] at hsum
  omega

/-- **Flagship Theorem 2b (Unconditional `P ⊊ PF(n - 1, n)` Separation,
`bks95_freq_n_minus_1_strictly_contains_P`):**
For every `n ≥ 2`, there exists a language in `PF(n - 1, n)` that does not belong to `InP`.
In particular, for every `n ≥ 3` (where `2 * (n - 1) > n`), Trakhtenbrot decidability holds yet
`PF(n - 1, n)` still strictly contains `P`. -/
theorem bks95_freq_n_minus_1_strictly_contains_P (n : Nat) (hn : 2 ≤ n) :
    ∃ L : Word → Bool, InPFreq (n - 1) n L ∧ ¬ InP L :=
  ⟨towerDiagLang, towerDiagLang_inPFreq_pred hn, towerDiagLang_not_inP⟩

end PNP.BKS95TrakhtenbrotDichotomyAndCollapseCore
